/*
 * Utility routines for dealing with various things about certificates
 */

#include <CoreFoundation/CoreFoundation.h>
#include <stdlib.h>
#include <string.h>
#include <Security/Security.h>
#include <limits.h>
#include <Security/SecCertificate.h>
#include <Security/SecCertificateOIDs.h>
#include <Security/SecDigestTransform.h>

#include "certutil.h"
#include "debug.h"
#include "keychain_pkcs11.h"
#include "config.h"

/*
 * We need raw DER bytes for a few fields (issuer/subject/serial and key
 * parameters), so we use a minimal DER reader instead of SecAsn1.
 */

struct der_reader {
	const unsigned char *p;
	const unsigned char *end;
};

static bool
der_read_length(struct der_reader *r, size_t *len)
{
	unsigned char b;
	size_t n = 0;
	size_t out = 0;
	size_t i;

	if (! r || ! len || r->p >= r->end)
		return false;

	b = *r->p++;

	if (b < 0x80) {
		*len = b;
		return true;
	}

	if (b == 0x80)
		return false;

	n = (size_t) (b & 0x7f);

	if (n == 0 || n > sizeof(size_t))
		return false;

	if (r->p + n > r->end)
		return false;

	for (i = 0; i < n; i++) {
		out = (out << 8) | r->p[i];
	}

	r->p += n;
	*len = out;

	return true;
}

static bool
der_read_tlv(struct der_reader *r, unsigned char *tag,
	     const unsigned char **value, size_t *len,
	     const unsigned char **tlv, size_t *tlv_len)
{
	const unsigned char *start;
	size_t length;

	if (! r || ! tag || r->p >= r->end)
		return false;

	start = r->p;
	*tag = *r->p++;

	if (! der_read_length(r, &length))
		return false;

	if (r->p + length > r->end)
		return false;

	if (value)
		*value = r->p;
	if (len)
		*len = length;

	r->p += length;

	if (tlv)
		*tlv = start;
	if (tlv_len)
		*tlv_len = (size_t) (r->p - start);

	return true;
}

static bool
der_peek_tag(const struct der_reader *r, unsigned char *tag)
{
	if (! r || ! tag || r->p >= r->end)
		return false;

	*tag = *r->p;
	return true;
}

static bool
der_oid_matches(const unsigned char *oid, size_t oid_len,
		const unsigned char *expected, size_t expected_len)
{
	if (! oid || ! expected)
		return false;

	if (oid_len != expected_len)
		return false;

	return memcmp(oid, expected, expected_len) == 0;
}


/*
 * The encoded OID for a commonName
 */

static const unsigned char cn_oid[] = { 0x55, 0x04, 0x03 };	/* 2.5.4.3 */

/*
 * Common EC OIDs (DER-encoded OID values below).
 */

static const unsigned char oid_ecPublicKey[] =
	{ 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01 };	/* 1.2.840.10045.2.1 */

static const unsigned char oid_secp256r1[] =
	{ 0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07 }; /* 1.2.840.10045.3.1.7 */

static const unsigned char oid_secp384r1[] =
	{ 0x2B, 0x81, 0x04, 0x00, 0x22 };		/* 1.3.132.0.34 */

static const unsigned char oid_secp521r1[] =
	{ 0x2B, 0x81, 0x04, 0x00, 0x23 };		/* 1.3.132.0.35 */

static const unsigned char oid_rsaEncryption[] =
	{ 0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x01 };
	/* 1.2.840.113549.1.1.1 */

static size_t
write_der_length(unsigned char *out, size_t len)
{
	size_t n = 0;
	size_t tmp = len;
	size_t i;

	if (! out)
		return 0;

	if (len < 128) {
		out[0] = (unsigned char) len;
		return 1;
	}

	while (tmp > 0) {
		tmp >>= 8;
		n++;
	}

	if (n > 4)
		return 0;

	out[0] = 0x80 | n;

	for (i = 0; i < n; i++) {
		out[n - i] = (unsigned char) (len & 0xff);
		len >>= 8;
	}

	return 1 + n;
}

static CFDataRef
create_der_blob(unsigned char tag, const unsigned char *data, size_t len)
{
	unsigned char lenbuf[5];
	size_t lenlen;
	size_t total;
	unsigned char *buf;
	CFDataRef result;

	lenlen = write_der_length(lenbuf, len);
	if (lenlen == 0)
		return NULL;

	if (len > SIZE_MAX - (1 + lenlen))
		return NULL;

	total = 1 + lenlen + len;

	buf = malloc(total);

	if (! buf)
		return NULL;

	buf[0] = tag;
	memcpy(buf + 1, lenbuf, lenlen);
	memcpy(buf + 1 + lenlen, data, len);

	result = CFDataCreate(kCFAllocatorDefault, buf, total);
	free(buf);

	return result;
}

/*
 * Extract out the DER-encoded certificate subject
 */

bool
get_certificate_info(CFDataRef certdata, CFDataRef *serialnumber,
		     CFDataRef *issuer, CFDataRef *subject)
{
	struct der_reader r;
	struct der_reader cert_seq;
	struct der_reader tbs;
	unsigned char tag;
	const unsigned char *val;
	size_t vlen;
	const unsigned char *tlv;
	size_t tlv_len;
	const unsigned char *serial_tlv = NULL;
	size_t serial_len = 0;
	const unsigned char *issuer_tlv = NULL;
	size_t issuer_len = 0;
	const unsigned char *subject_tlv = NULL;
	size_t subject_len = 0;

	if (! certdata || ! serialnumber || ! issuer || ! subject)
		return false;

	r.p = CFDataGetBytePtr(certdata);
	r.end = r.p + CFDataGetLength(certdata);

	if (! der_read_tlv(&r, &tag, &val, &vlen, NULL, NULL) ||
	    tag != 0x30) {
		os_log_debug(logsys, "Certificate is not a SEQUENCE");
		return false;
	}

	cert_seq.p = val;
	cert_seq.end = val + vlen;

	if (! der_read_tlv(&cert_seq, &tag, &val, &vlen, NULL, NULL) ||
	    tag != 0x30) {
		os_log_debug(logsys, "TBS is not a SEQUENCE");
		return false;
	}

	tbs.p = val;
	tbs.end = val + vlen;

	if (der_peek_tag(&tbs, &tag) && tag == 0xa0) {
		if (! der_read_tlv(&tbs, &tag, &val, &vlen, NULL, NULL)) {
			os_log_debug(logsys, "Unable to skip version");
			return false;
		}
	}

	if (! der_read_tlv(&tbs, &tag, &val, &vlen, &tlv, &tlv_len) ||
	    tag != 0x02) {
		os_log_debug(logsys, "Unable to read serial number");
		return false;
	}

	serial_tlv = tlv;
	serial_len = tlv_len;

	if (! der_read_tlv(&tbs, &tag, &val, &vlen, NULL, NULL) ||
	    tag != 0x30) {
		os_log_debug(logsys, "Unable to skip signature");
		return false;
	}

	if (! der_read_tlv(&tbs, &tag, &val, &vlen, &tlv, &tlv_len) ||
	    tag != 0x30) {
		os_log_debug(logsys, "Unable to read issuer");
		return false;
	}

	issuer_tlv = tlv;
	issuer_len = tlv_len;

	if (! der_read_tlv(&tbs, &tag, &val, &vlen, NULL, NULL) ||
	    tag != 0x30) {
		os_log_debug(logsys, "Unable to skip validity");
		return false;
	}

	if (! der_read_tlv(&tbs, &tag, &val, &vlen, &tlv, &tlv_len) ||
	    tag != 0x30) {
		os_log_debug(logsys, "Unable to read subject");
		return false;
	}

	subject_tlv = tlv;
	subject_len = tlv_len;

	*serialnumber = CFDataCreate(kCFAllocatorDefault, serial_tlv, serial_len);
	*issuer = CFDataCreate(kCFAllocatorDefault, issuer_tlv, issuer_len);
	*subject = CFDataCreate(kCFAllocatorDefault, subject_tlv, subject_len);

	if (! *serialnumber || ! *issuer || ! *subject) {
		if (*serialnumber)
			CFRelease(*serialnumber);
		if (*issuer)
			CFRelease(*issuer);
		if (*subject)
			CFRelease(*subject);
		*serialnumber = NULL;
		*issuer = NULL;
		*subject = NULL;
		return false;
	}

	return true;
}

/*
 * Find the commonName out of a full DER-encoded Name
 */

char *
get_common_name(unsigned char *name, unsigned int namelen)
{
	struct der_reader r;
	struct der_reader seq;
	unsigned char tag;
	const unsigned char *val;
	size_t vlen;

	if (! name || namelen == 0)
		return strdup("Unknown Name");

	r.p = name;
	r.end = name + namelen;

	if (! der_read_tlv(&r, &tag, &val, &vlen, NULL, NULL) ||
	    tag != 0x30) {
		return strdup("Unparsable Name");
	}

	seq.p = val;
	seq.end = val + vlen;

	while (seq.p < seq.end) {
		struct der_reader rdn_set;
		struct der_reader atv_seq;
		const unsigned char *oid;
		size_t oid_len;
		const unsigned char *value;
		size_t value_len;

		if (! der_read_tlv(&seq, &tag, &val, &vlen, NULL, NULL))
			break;

		if (tag != 0x31)
			continue;

		rdn_set.p = val;
		rdn_set.end = val + vlen;

		while (rdn_set.p < rdn_set.end) {
			if (! der_read_tlv(&rdn_set, &tag, &val, &vlen, NULL, NULL))
				break;

			if (tag != 0x30)
				continue;

			atv_seq.p = val;
			atv_seq.end = val + vlen;

			if (! der_read_tlv(&atv_seq, &tag, &oid, &oid_len, NULL, NULL) ||
			    tag != 0x06)
				continue;

			if (! der_read_tlv(&atv_seq, &tag, &value, &value_len, NULL, NULL))
				continue;

			if (der_oid_matches(oid, oid_len, cn_oid, sizeof(cn_oid))) {
				char *str = malloc(value_len + 1);

				if (! str)
					return strdup("Unknown Name");

				memcpy(str, value, value_len);
				str[value_len] = '\0';
				return str;
			}
		}
	}

	return strdup("No Common Name Found");
}

static bool
parse_rsa_public_key(const unsigned char *data, size_t len,
		     const unsigned char **modulus, size_t *modulus_len,
		     const unsigned char **exponent, size_t *exponent_len)
{
	struct der_reader r;
	struct der_reader seq;
	unsigned char tag;
	const unsigned char *val;
	size_t vlen;

	r.p = data;
	r.end = data + len;

	if (! der_read_tlv(&r, &tag, &val, &vlen, NULL, NULL) ||
	    tag != 0x30)
		return false;

	seq.p = val;
	seq.end = val + vlen;

	if (! der_read_tlv(&seq, &tag, modulus, modulus_len, NULL, NULL) ||
	    tag != 0x02)
		return false;

	if (! der_read_tlv(&seq, &tag, exponent, exponent_len, NULL, NULL) ||
	    tag != 0x02)
		return false;

	return true;
}

static bool
parse_rsa_spki(const unsigned char *data, size_t len,
	       const unsigned char **modulus, size_t *modulus_len,
	       const unsigned char **exponent, size_t *exponent_len)
{
	struct der_reader r;
	struct der_reader seq;
	struct der_reader algid;
	unsigned char tag;
	const unsigned char *val;
	size_t vlen;
	const unsigned char *alg_oid;
	size_t alg_oid_len;

	r.p = data;
	r.end = data + len;

	if (! der_read_tlv(&r, &tag, &val, &vlen, NULL, NULL) ||
	    tag != 0x30)
		return false;

	seq.p = val;
	seq.end = val + vlen;

	if (! der_read_tlv(&seq, &tag, &val, &vlen, NULL, NULL) ||
	    tag != 0x30)
		return false;

	algid.p = val;
	algid.end = val + vlen;

	if (! der_read_tlv(&algid, &tag, &alg_oid, &alg_oid_len, NULL, NULL) ||
	    tag != 0x06)
		return false;

	if (! der_oid_matches(alg_oid, alg_oid_len,
			      oid_rsaEncryption, sizeof(oid_rsaEncryption)))
		return false;

	/*
	 * Optional NULL parameters may appear in AlgorithmIdentifier; ignore.
	 */
	if (algid.p < algid.end) {
		if (! der_read_tlv(&algid, &tag, &val, &vlen, NULL, NULL))
			return false;
	}

	if (! der_read_tlv(&seq, &tag, &val, &vlen, NULL, NULL) ||
	    tag != 0x03 || vlen < 1)
		return false;

	return parse_rsa_public_key(val + 1, vlen - 1,
				    modulus, modulus_len,
				    exponent, exponent_len);
}

/*
 * Extract out the modulus and public exponent from a RSAPublicKey
 */

bool
get_rsakey_info(CFDataRef pubkeydata, CFDataRef *modulus, CFDataRef *exponent)
{
	const unsigned char *modulus_val = NULL;
	size_t modulus_len = 0;
	const unsigned char *exponent_val = NULL;
	size_t exponent_len = 0;

	if (! pubkeydata || ! modulus || ! exponent)
		return false;

	if (! parse_rsa_public_key(CFDataGetBytePtr(pubkeydata),
				   (size_t) CFDataGetLength(pubkeydata),
				   &modulus_val, &modulus_len,
				   &exponent_val, &exponent_len)) {
		if (! parse_rsa_spki(CFDataGetBytePtr(pubkeydata),
				     (size_t) CFDataGetLength(pubkeydata),
				     &modulus_val, &modulus_len,
				     &exponent_val, &exponent_len)) {
			os_log_debug(logsys, "Unable to parse RSA public key");
			return false;
		}
	}

	*modulus = CFDataCreate(kCFAllocatorDefault, modulus_val, modulus_len);
	*exponent = CFDataCreate(kCFAllocatorDefault, exponent_val, exponent_len);

	if (! *modulus || ! *exponent) {
		if (*modulus)
			CFRelease(*modulus);
		if (*exponent)
			CFRelease(*exponent);
		*modulus = NULL;
		*exponent = NULL;
		return false;
	}

	return true;
}

static bool
parse_ec_spki(const unsigned char *data, size_t len,
	      const unsigned char **point, size_t *point_len,
	      const unsigned char **curve_oid_tlv, size_t *curve_oid_tlv_len)
{
	struct der_reader r;
	struct der_reader seq;
	struct der_reader algid;
	unsigned char tag;
	const unsigned char *val;
	size_t vlen;
	const unsigned char *alg_oid;
	size_t alg_oid_len;
	const unsigned char *param_oid;
	size_t param_oid_len;
	const unsigned char *param_oid_tlv;
	size_t param_oid_tlv_len;

	r.p = data;
	r.end = data + len;

	if (! der_read_tlv(&r, &tag, &val, &vlen, NULL, NULL) ||
	    tag != 0x30)
		return false;

	seq.p = val;
	seq.end = val + vlen;

	if (! der_read_tlv(&seq, &tag, &val, &vlen, NULL, NULL) ||
	    tag != 0x30)
		return false;

	algid.p = val;
	algid.end = val + vlen;

	if (! der_read_tlv(&algid, &tag, &alg_oid, &alg_oid_len, NULL, NULL) ||
	    tag != 0x06)
		return false;

	if (! der_read_tlv(&algid, &tag, &param_oid, &param_oid_len,
			   &param_oid_tlv, &param_oid_tlv_len) ||
	    tag != 0x06)
		return false;

	if (! der_oid_matches(alg_oid, alg_oid_len,
			      oid_ecPublicKey, sizeof(oid_ecPublicKey)))
		return false;

	if (! der_read_tlv(&seq, &tag, &val, &vlen, NULL, NULL) ||
	    tag != 0x03)
		return false;

	if (vlen < 1)
		return false;

	*point = val + 1;
	*point_len = vlen - 1;
	*curve_oid_tlv = param_oid_tlv;
	*curve_oid_tlv_len = param_oid_tlv_len;

	return true;
}

/*
 * Extract EC point and EC params from an encoded ECPublicKey.
 *
 * If the key data is in SPKI format, pull both values directly from the
 * ASN.1 structure.  Otherwise, treat the data as a raw ANSI X9.63 point
 * and infer the curve from the point length.
 */

bool
get_eckey_info(CFDataRef pubkeydata, CFDataRef *ecPoint, CFDataRef *ecParams)
{
	const size_t max_point_len = 200;
	const size_t max_oid_len = 32;
	const unsigned char *point_data;
	size_t point_len;
	const unsigned char *curve_oid_tlv = NULL;
	size_t curve_oid_tlv_len = 0;
	const unsigned char *curve_oid = NULL;
	size_t curve_oid_len = 0;
	bool spki_ok = false;

	if (! pubkeydata || ! ecPoint || ! ecParams)
		return false;

	point_data = CFDataGetBytePtr(pubkeydata);
	point_len = (size_t) CFDataGetLength(pubkeydata);

	spki_ok = parse_ec_spki(point_data, point_len,
				&point_data, &point_len,
				&curve_oid_tlv, &curve_oid_tlv_len);

	if (spki_ok) {
		if (point_len > 0 && point_data[0] == 0x00) {
			point_data++;
			point_len--;
		}
	}

	if (! point_data || point_len == 0) {
		os_log_debug(logsys, "Unable to determine EC point data");
		return false;
	}

	if (point_len > max_point_len) {
		os_log_debug(logsys, "EC point length too large: %lu",
			     (unsigned long) point_len);
		return false;
	}

	if (! spki_ok) {
		if (point_len == 65) {
			curve_oid = oid_secp256r1;
			curve_oid_len = sizeof(oid_secp256r1);
		} else if (point_len == 97) {
			curve_oid = oid_secp384r1;
			curve_oid_len = sizeof(oid_secp384r1);
		} else if (point_len == 133) {
			curve_oid = oid_secp521r1;
			curve_oid_len = sizeof(oid_secp521r1);
		} else {
			os_log_debug(logsys,
				     "Unknown EC point length: %lu",
				     (unsigned long) point_len);
			return false;
		}
	}

	if (spki_ok && curve_oid_tlv_len > max_oid_len) {
		os_log_debug(logsys, "EC params OID too large: %lu",
			     (unsigned long) curve_oid_tlv_len);
		return false;
	}
	if (! spki_ok && curve_oid_len > max_oid_len) {
		os_log_debug(logsys, "EC params OID too large: %lu",
			     (unsigned long) curve_oid_len);
		return false;
	}

	*ecPoint = create_der_blob(0x04, point_data, point_len);

	if (! *ecPoint) {
		os_log_debug(logsys, "Unable to allocate EC point data");
		return false;
	}

	if (spki_ok) {
		*ecParams = CFDataCreate(kCFAllocatorDefault, curve_oid_tlv,
					 curve_oid_tlv_len);
	} else {
		*ecParams = create_der_blob(0x06, curve_oid, curve_oid_len);
	}

	if (! *ecParams) {
		os_log_debug(logsys, "Unable to allocate EC params data");
		CFRelease(*ecPoint);
		*ecPoint = NULL;
		return false;
	}

	return true;
}

/*
 * Return 'true' if the given certificate is a CA.
 *
 * The following things have to be true for a cert to be a CA:
 *
 * - It has to have a Basic Constraints section (OID - 2.5.29.19)
 * - It has to have the cA boolean field set to TRUE
 *
 * Because right now we are only dealing with SecCertificateRefs, we
 * can get away with not having to parse the ASN.1 ourselves.  Just call
 * SecCertificateCopyValues() with the correct OIDs.
 */

bool
is_cert_ca(SecCertificateRef cert)
{
	CFDictionaryRef mdict = NULL, valdict;
	CFArrayRef query = NULL, valarray;
	CFErrorRef err = NULL;
	CFTypeRef result;
	bool is_ca = false;
	CFIndex i;

	/*
	 * Create a (single) array with our Basic Constraints OID.
	 */

	const void *keys[] = {
		kSecOIDBasicConstraints,
	};

	query = CFArrayCreate(kCFAllocatorDefault, keys,
			      sizeof(keys)/sizeof(keys[0]),
			      &kCFTypeArrayCallBacks);

	if (! query) {
		os_log_debug(logsys, "Unable to create cert query array");
		goto out;
	}

	mdict = SecCertificateCopyValues(cert, query, &err);

	/*
	 * The dictionary should always be returned, even if it is empty;
	 * report an error if it is not.
	 */

	if (! mdict) {
		os_log_debug(logsys, "SecCertificateCopyValues failed: "
			     "%{public}@", err);
		goto out;
	}

	/*
	 * Make sure that our key exists in the dictionary; if it does
	 * not we can exit early (NULL is not valid for this entry).
	 */

	valdict = CFDictionaryGetValue(mdict, kSecOIDBasicConstraints);

	if (! valdict)
		goto out;

	/*
	 * The TYPE should be a "section" (which should mean an array).
	 * Make sure that is correct.
	 */

	result = CFDictionaryGetValue(valdict, kSecPropertyKeyType);

	if (! result) {
		os_log_debug(logsys, "Unable to find kSecPropertyKeyType "
			     "in certificate dictionary");
		goto out;
	}

	if (! CFEqual(result, kSecPropertyTypeSection)) {
		os_log_debug(logsys, "Expected a value of TypeSection, but "
			     "instead got: %{public}@", result);
		goto out;
	}

	valarray = CFDictionaryGetValue(valdict, kSecPropertyKeyValue);

	if (! valarray) {
		os_log_debug(logsys, "Unable to retrieve value for "
			     "Basic Constraints extenstion");
		goto out;
	}

	if (CFGetTypeID(valarray) != CFArrayGetTypeID()) {
		logtype("Was expecting a CFArray for Basic Constraints, "
			"but got", valarray);
		goto out;
	}

	/*
	 * Iterate through the list of array elements until we hit one
	 * that has the label, "Certificate Authority".
	 */

	for (i = 0; i < CFArrayGetCount(valarray); i++) {
		valdict = CFArrayGetValueAtIndex(valarray, i);

		if (CFGetTypeID(valdict) != CFDictionaryGetTypeID()) {
			logtype("Was expecting CFDict for Basic Constraints "
				"element, but got", valdict);
			continue;
		}

		result = CFDictionaryGetValue(valdict, kSecPropertyKeyLabel);

		if (! result) {
			os_log_debug(logsys, "Cannot find label for Basic "
				     "Constraints array element");
			continue;
		}

		if (CFStringCompare(result, CFSTR("Certificate Authority"),
				    kCFCompareCaseInsensitive) ==
							kCFCompareEqualTo) {
			/*
			 * This is the cA Boolean field.  I guess the way
			 * this works is that if it is true, it is set to
			 * the string "Yes" ... so I guess we'll go with that?
			 * At least do a case insensitive match.
			 */

			result = CFDictionaryGetValue(valdict,
						      kSecPropertyKeyValue);

			if (! result) {
				os_log_debug(logsys, "Unable to find value "
					     "for cA boolean");
				goto out;
			}

			if (CFGetTypeID(result) != CFStringGetTypeID()) {
				logtype("Expected a CFString, but got", result);
				goto out;
			}

			if (CFStringCompare(result, CFSTR("Yes"),
					    kCFCompareCaseInsensitive) ==
							kCFCompareEqualTo) {
				is_ca = true;
			}

			break;
		}
	}

out:
	if (query)
		CFRelease(query);
	if (mdict)
		CFRelease(mdict);
	if (err)
		CFRelease(err);

	return is_ca;
}
