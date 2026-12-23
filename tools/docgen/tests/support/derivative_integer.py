# SPDX-License-Identifier: AGPL-3.0-only
"""Independent integer and rational reproduction of authored derivative goldens."""

from fractions import Fraction
import json
import sys

SIGN = 1 << 63
MAX_BITS = 0x7FEFFFFFFFFFFFFF


def finite(bits):
    raw = int(bits, 16)
    exponent = (raw >> 52) & 2047
    significand = raw & ((1 << 52) - 1)
    assert exponent != 2047, "finite binary64 input"
    if exponent:
        significand += 1 << 52
        scale = exponent - 1075
    else:
        scale = -1074
    numerator = significand * (1 if scale < 0 else 1 << scale)
    denominator = 1 << -scale if scale < 0 else 1
    return Fraction(-numerator if raw & SIGN else numerator, denominator)


def spelling(value):
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def pair(values):
    return [Fraction(item) for item in values]


def derivative(member, operand):
    if member == "square":
        return 2 * operand
    assert member == "reciprocal"
    assert operand != 0
    return -1 / (operand * operand)


def check_row(row):
    original = row["original"]
    member = original["expression"]["operation"]
    assert (member, original["profile"]) in (
        ("square", "square-host-centered-binary64"),
        ("reciprocal", "reciprocal-host-centered-binary64"),
    )
    c, radius, error = (finite(original["input"][key]) for key in ("center", "total", "error"))
    assert 0 <= error <= radius, (row["id"], "input bounds")
    total = [c - radius, c + radius]
    nominal = [c - error, c + error]
    assert pair(original["operand"]["total"]) == total, (row["id"], "total input")
    assert pair(original["operand"]["nominal"]) == nominal, (row["id"], "nominal input")
    fixed = original["operand"]["role"] == "fixed-parameter"
    if not fixed:
        assert original["coordinate"]["id"] == original["operand"]["id"]
        assert pair(original["coordinate"]["total"]) == total
        assert pair(original["coordinate"]["nominal"]) == nominal
    else:
        assert original["coordinate"]["id"] != original["operand"]["id"]
    maximum = finite(f"0x{MAX_BITS:016x}")
    overflow = member == "square" and max(abs(total[0]), abs(total[1])) ** 2 > maximum
    outcome = row["outcome"]
    if overflow:
        assert outcome == {"kind": "refusal", "reason": "finite-representation",
                           "channel": "value", "argument": {"source": "docs/design/scalar-derivative-golden-values-schema.md",
                                                        "label": "proposal:nrz:derivative-golden-routes"}}, (row["id"], "value refusal")
        return
    if member == "reciprocal" and outcome["kind"] == "refusal":
        assert outcome["argument"] == {
            "source": "docs/design/scalar-derivative-golden-values-schema.md",
            "label": "dec:nrz:derivative-golden-reciprocal-screen",
        }
        assert not any(key in outcome for key in ("range", "nominal", "native"))
        t = Fraction(1, 1 << 1074)
        if total[0] <= 0 <= total[1] or (c == t and radius == 0):
            expected = ("domain", "value")
        elif c == -t and radius == 0:
            assert 1 / abs(c) > maximum
            expected = ("finite-representation", "value")
        elif abs(c) == maximum and radius == 0:
            expected = ("finite-representation", "value")
        else:
            assert 1 / abs(c) <= maximum < 1 / (c * c)
            expected = ("finite-representation", "derivative")
        assert (outcome["reason"], outcome["channel"]) == expected, row["id"]
        return
    assert outcome["kind"] == "enclosure", (row["id"], "enclosure")
    if member == "reciprocal":
        assert total[1] < 0 or total[0] > 0, (row["id"], "nonzero domain")
        assert 1 / min(abs(total[0]), abs(total[1])) <= maximum, (row["id"], "value image")
        assert 1 / min(abs(total[0]), abs(total[1])) ** 2 <= maximum, (row["id"], "derivative image")
    extrema = [Fraction(0), Fraction(0)] if fixed else sorted(derivative(member, end) for end in total)
    nominal_image = [Fraction(0), Fraction(0)] if fixed else sorted(derivative(member, end) for end in nominal)
    range_record = outcome["range"]
    nominal_record = outcome["nominal"]
    assert pair(range_record["golden"]["infimum"]) == [extrema[0]] * 2
    assert pair(range_record["golden"]["supremum"]) == [extrema[1]] * 2
    assert pair(nominal_record["golden"]) == nominal_image
    assert nominal_record["kind"] == ("point" if nominal[0] == nominal[1] else "family")
    directed_range = range_record["routes"][1]
    directed_nominal = nominal_record["routes"][1]
    assert directed_range["route"] == directed_nominal["route"] == "integer"
    assert pair(directed_range["enclosure"]) == extrema
    assert pair(directed_range["infimum"]) == [extrema[0]] * 2
    assert pair(directed_range["supremum"]) == [extrema[1]] * 2
    assert pair(directed_nominal["interval"]) == nominal_image
    lower_operand, upper_operand = (total[1], total[0]) if member == "reciprocal" and total[1] < 0 else total
    for end, expected in (("lower", lower_operand), ("upper", upper_operand)):
        witness = directed_range["attainment"][end]
        if not fixed:
            assert Fraction(witness["operand"]) == expected
            assert Fraction(witness["coordinate"]) == expected
        else:
            assert total[0] <= Fraction(witness["operand"]) <= total[1]
            coordinate = pair(original["coordinate"]["total"])
            assert coordinate[0] <= Fraction(witness["coordinate"]) <= coordinate[1]
    assert pair(directed_range["family"]["operand"]) == total
    assert pair(directed_nominal["family"]["operand"]) == nominal
    # The derivative 2s increases everywhere; -1/s² increases for positive s
    # and decreases for negative s. A fixed parameter has zero derivative.
    assert [spelling(item) for item in extrema] == directed_range["enclosure"]
    assert [spelling(item) for item in nominal_image] == directed_nominal["interval"]


def main(path):
    with open(path, encoding="utf-8") as source:
        corpus = json.load(source)
    assert corpus["namespace"] == "org.naturrhythmuszentrum.test.golden.scalar-derivatives"
    assert corpus["version"] == [1, 1, 0]
    for row in corpus["entries"]:
        check_row(row)
    assert len(corpus["entries"]) == 18
    print("directed-rational derivative golden rows", len(corpus["entries"]))


if __name__ == "__main__":
    main(sys.argv[1])
