// SPDX-License-Identifier: AGPL-3.0-only
//! Synthetic derivative records and the authored corpus exercise admission.

use nrz_cas::{
    Rational,
    limits::{Budget, Limits as CasLimits},
};
use serde_json::{Value, json};

use super::super::{Cause, Error, Limits, PayloadFormat, read};

const WIDE_RECIPROCAL_INFIMUM: &str = "-40966672143876732145176228848043091143928566425868314369800638377010779053124493714260960149070292229477000187962034707314131344279013990700557084216067703100110397626915930050017669416781158249744236172365003101763600273594402063864722325201532144604115521818460662623935143647469165084514879475815880467163982182410113805509643338164835839186040845030529294117697218294439255325218264815180040054295920900280527835303063728875285777248462704511695944824230554347848626506942611938335291999257755662113691788246053880398723321865319809478918081631431889557552749507834196358292243660837246218506196446294893757162080795972525602568587162635206656/1323920192395070990426031256067058962345749950136407453127833806227986432865858443365416070443602202005008358248346179900674961632036003423937084498299240914319587699694341760024703746074991303757484353519062932594568619506553943494539262555386520341490042552997533405788297752791586882636304071026135793187356385858182104383005926743112567866593789193811788347120459619486759589878219176701732274757328522568857936109404636700483713629191135020277834764448557888654477530399693235311790385831808139462945958595124929683779982746333173011409652943121859009492008416762457615340257330688490399984289753764224179845575138349235463199817023616954284846032165307512390081142087059606814047266538028458828904384547619177986316875460657560812837607887998044184042040743812950832446535690431587090769170176959316926811347855037047388967129222124243404854498763619789308505908097897965968722344991655289756091987642549766028036817149356729598417770603599977616820438411068726606390541227232191580523804705493473616337388285255593600764584484564495336903924286451903352915736656557484284980985356717339593634548985101150482227001937424794387221711036332523824603314056817833836911436459132055566926301275647940759137033557010399345421743996409183513841276672436527230353409";
const WIDE_RECIPROCAL_SUPREMUM: &str = "-40966672143876732145176228848043091143928566425868314369800638377010779053124493714260960149070292229477000187962034707314131344279013990700557084216067703100110397626915930050017669416781158249744236172365003101763600273594402063864722325201532144604115521818460662623935143647469165084514879475815880467163982182410113805509643338164835839186040845030529294117697218294439255325218264815180040054295920900280527835303063728875285777248462704511695944824230554347848626506942611938335291999257755662113691788246053880398723321865319809478918081631431889557552749507834196358292243660837246218506196446294893757162080795972525602568587162635206656/1323920192395070990426031256067058962345749950136407453127833806227986432865858443365416070443602202005008358248346179900674961632036003423937084498299240914319587699694341760024703746074991303757484353519062932594568619506553943494539262555386520341490042552997533405788297752791586882636304071026135793187356385858182104383005926743112567866593789193811788347120459619486759589878219176701732274757328522568857936109404636700483713629191135020277834764448557888654477530399693235311790385831808139462945958595124929683779982746333173011409652943121859009492008416762457615340257330688490399984289753764224179845575138349235463199962566473454771106918546438995209779798581468661103162946329611540352213065254719150213219792368774676196101923076678257482575761810832378950853528875823372281973748923655401517105495117383067362225357529902582964792943153930120083309081176444420185644931465927979468262721613156556675453793137137034237251118284218376029703009954675950863459720737931895634478160866779405704543588145326467906596655122160402119715867988772649650192543132652919282535977733624657977538955107136798298603374211470620569280140223731909763632787993316527319717775216270982491736154187458227814569285837463699080343772845718978845821141528123668221132801";
const REVISION: &str = "25e42c11de95167046490564330ad4db26972f6d";
const SOURCE: &str = "docs/design/scalar-derivative-golden-values-schema.md";
const LABEL: &str = "spec:nrz:scalar-derivative-golden-values-schema";

/// One valid broad coordinate row with separately associated total and nominal families.
fn fixture() -> Value {
    let range = |route: &str| {
        json!({
            "route":route,"expression":"square","context":"ctx","coordinate":"s","operand":"s",
            "family":{"coordinate":["-1","2"],"operand":["-1","2"]},
            "enclosure":["-2","4"],"infimum":["-2","-2"],"supremum":["4","4"],
            "coverage":{"source":SOURCE,"label":LABEL},
            "attainment":{"lower":{"coordinate":"-1","operand":"-1"},
                          "upper":{"coordinate":"2","operand":"2"}}
        })
    };
    let nominal = |route: &str| {
        json!({
            "route":route,"expression":"square","context":"ctx","coordinate":"s","operand":"s",
            "family":{"coordinate":["1/4","3/4"],"operand":["1/4","3/4"]},
            "interval":["1/2","3/2"],"coverage":{"source":SOURCE,"label":LABEL}
        })
    };
    json!({
        "namespace":"org.naturrhythmuszentrum.test.golden.scalar-derivatives",
        "version":[1,1,0],"owner":"NRZ","license":"CC0-1.0",
        "sources":[SOURCE],"labels":[LABEL],
        "routes":[
            {"id":"cas","kind":"nrz-cas-enclosure","tool":"nrz-cas","revision":REVISION,
             "precision":{"kind":"bits","bits":192},"argument":{"source":SOURCE,"label":LABEL}},
            {"id":"rational","kind":"directed-rational-interval","tool":"integer-rational","revision":REVISION,
             "precision":{"kind":"exact"},"argument":{"source":SOURCE,"label":LABEL}}
        ],
        "entries":[{
            "id":"broad","original":{
                "expression":{"id":"square","operation":"square","operand":"s"},
                "context":{"id":"ctx","domain":"real"},
                "coordinate":{"id":"s","total":["-1","2"],"nominal":["1/4","3/4"]},
                "operand":{"id":"s","role":"coordinate","total":["-1","2"],"nominal":["1/4","3/4"]},
                "input":{"center":"0x3fe0000000000000","total":"0x3ff8000000000000","error":"0x3fd0000000000000"},
                "profile":"square-host-centered-binary64","law_revision":REVISION,
                "schedule_revision":REVISION,"regularity":"c1","assurance":"represented-inputs"
            },"routes":["cas","rational"],
            "outcome":{"kind":"enclosure",
                "range":{"routes":[range("cas"),range("rational")],
                    "golden":{"infimum":["-2","-2"],"supremum":["4","4"]}},
                "nominal":{"kind":"family","routes":[nominal("cas"),nominal("rational")],"golden":["1/2","3/2"]},
                "native":{"center":"0x3ff0000000000000","total":"0x4008000000000000","error":"0x3ff0000000000000"}
            }
        }]
    })
}

/// A separate rational derivation fixes both attainment orders for Reciprocal.
fn reciprocal_fixture(negative: bool) -> Value {
    let mut value = fixture();
    let (center, total, nominal, lower_witness, upper_witness) = if negative {
        (
            "0xbff8000000000000",
            ["-2", "-1"],
            ["-7/4", "-5/4"],
            "-1",
            "-2",
        )
    } else {
        ("0x3ff8000000000000", ["1", "2"], ["5/4", "7/4"], "1", "2")
    };
    let row = &mut value["entries"][0];
    row["original"]["expression"]["operation"] = json!("reciprocal");
    row["original"]["profile"] = json!("reciprocal-host-centered-binary64");
    row["original"]["input"] =
        json!({"center":center,"total":"0x3fe0000000000000","error":"0x3fd0000000000000"});
    for source in ["coordinate", "operand"] {
        row["original"][source]["total"] = json!(total);
        row["original"][source]["nominal"] = json!(nominal);
    }
    row["outcome"]["range"]["golden"] = json!({"infimum":["-1","-1"],"supremum":["-1/4","-1/4"]});
    row["outcome"]["nominal"]["golden"] = json!(["-16/25", "-16/49"]);
    row["outcome"]["native"] = json!({"center":"0x0000000000000000","total":"0x3ff0000000000000","error":"0x3ff0000000000000"});
    for route in row["outcome"]["range"]["routes"]
        .as_array_mut()
        .expect("routes")
    {
        route["family"] = json!({"coordinate":total,"operand":total});
        route["enclosure"] = json!(["-1", "-1/4"]);
        route["infimum"] = json!(["-1", "-1"]);
        route["supremum"] = json!(["-1/4", "-1/4"]);
        route["attainment"] = json!({"lower":{"coordinate":lower_witness,"operand":lower_witness},"upper":{"coordinate":upper_witness,"operand":upper_witness}});
    }
    for route in row["outcome"]["nominal"]["routes"]
        .as_array_mut()
        .expect("routes")
    {
        route["family"] = json!({"coordinate":nominal,"operand":nominal});
        route["interval"] = json!(["-16/25", "-16/49"]);
    }
    value
}

/// A subnormal radius around one makes the reciprocal extrema's denominators widest.
fn wide_reciprocal_fixture(negative: bool, center_bits: &str) -> Value {
    let mut budget = Budget::new(CasLimits {
        work: 100_000_000_000,
        literal_bytes: 4096,
        integer_exponent: 1074,
        component_bits: 4196,
        ..CasLimits::default()
    })
    .expect("finite construction budget");
    let center = super::super::derivative::bits(center_bits, false, &mut budget, "center")
        .expect("finite center");
    let radius = super::super::derivative::bits("0x0000000000000001", false, &mut budget, "radius")
        .expect("subnormal radius");
    let lower = center.sub(&radius, &mut budget).expect("lower");
    let upper = center.add(&radius, &mut budget).expect("upper");
    let derivative = |operand: &Rational, budget: &mut Budget| {
        let q = Rational::one().div(operand, budget).expect("reciprocal");
        q.mul(&q, budget)
            .expect("squared reciprocal")
            .negated(budget)
            .expect("negative partial")
    };
    let first = derivative(&lower, &mut budget);
    let last = derivative(&upper, &mut budget);
    let (infimum, supremum, lower_witness, upper_witness) = if negative {
        (last, first, &upper, &lower)
    } else {
        (first, last, &lower, &upper)
    };
    let lower = lower.exact_string(&mut budget).expect("lower spelling");
    let upper = upper.exact_string(&mut budget).expect("upper spelling");
    let infimum = infimum.exact_string(&mut budget).expect("infimum spelling");
    let supremum = supremum
        .exact_string(&mut budget)
        .expect("supremum spelling");
    let lower_witness = lower_witness
        .exact_string(&mut budget)
        .expect("lower witness");
    let upper_witness = upper_witness
        .exact_string(&mut budget)
        .expect("upper witness");
    let mut value = reciprocal_fixture(negative);
    let row = &mut value["entries"][0];
    row["original"]["input"] = json!({
        "center": center_bits,
        "total": "0x0000000000000001", "error": "0x0000000000000001"
    });
    for source in ["coordinate", "operand"] {
        row["original"][source]["total"] = json!([lower, upper]);
        row["original"][source]["nominal"] = json!([lower, upper]);
    }
    row["outcome"]["range"]["golden"] = json!({
        "infimum": [infimum, infimum], "supremum": [supremum, supremum]
    });
    row["outcome"]["nominal"]["kind"] = json!("family");
    row["outcome"]["nominal"]["golden"] = json!([infimum, supremum]);
    row["outcome"]["native"] = json!({
        "center": "0xbff0000000000000", "total": "0x3ff0000000000000",
        "error": "0x3ff0000000000000"
    });
    for route in row["outcome"]["range"]["routes"]
        .as_array_mut()
        .expect("range routes")
    {
        route["family"] = json!({"coordinate": [lower, upper], "operand": [lower, upper]});
        route["enclosure"] = json!([infimum, supremum]);
        route["infimum"] = json!([infimum, infimum]);
        route["supremum"] = json!([supremum, supremum]);
        route["attainment"] = json!({
            "lower": {"coordinate": lower_witness, "operand": lower_witness},
            "upper": {"coordinate": upper_witness, "operand": upper_witness}
        });
    }
    for route in row["outcome"]["nominal"]["routes"]
        .as_array_mut()
        .expect("nominal routes")
    {
        route["family"] = json!({
            "coordinate": [lower, upper],
            "operand": [lower, upper]
        });
        route["interval"] = json!([infimum, supremum]);
    }
    value
}

/// Fixed seeds retain the wide operand family but give it a distinct coordinate.
fn fixed_wide_reciprocal_fixture(negative: bool, center_bits: &str) -> Value {
    let mut value = wide_reciprocal_fixture(negative, center_bits);
    let row = &mut value["entries"][0];
    row["original"]["coordinate"] = json!({"id":"t","total":["0","0"],"nominal":["0","0"]});
    row["original"]["operand"]["role"] = json!("fixed-parameter");
    row["outcome"]["range"]["golden"] = json!({"infimum":["0","0"],"supremum":["0","0"]});
    row["outcome"]["nominal"]["golden"] = json!(["0", "0"]);
    row["outcome"]["native"] = json!({
        "center":"0x0000000000000000", "total":"0x0000000000000000",
        "error":"0x0000000000000000"
    });
    for route in row["outcome"]["range"]["routes"]
        .as_array_mut()
        .expect("range routes")
    {
        route["coordinate"] = json!("t");
        route["family"]["coordinate"] = json!(["0", "0"]);
        route["enclosure"] = json!(["0", "0"]);
        route["infimum"] = json!(["0", "0"]);
        route["supremum"] = json!(["0", "0"]);
        route["attainment"]["lower"]["coordinate"] = json!("0");
        route["attainment"]["upper"]["coordinate"] = json!("0");
    }
    for route in row["outcome"]["nominal"]["routes"]
        .as_array_mut()
        .expect("nominal routes")
    {
        route["coordinate"] = json!("t");
        route["family"]["coordinate"] = json!(["0", "0"]);
        route["interval"] = json!(["0", "0"]);
    }
    value
}

/// A refusal retains its exact original request and has no invented enclosure.
fn reciprocal_refusal_fixture(
    center_bits: &str,
    radius_bits: &str,
    reason: &str,
    channel: &str,
    fixed: bool,
) -> Value {
    let mut budget = budget(500_000_000);
    let center = super::super::derivative::bits(center_bits, false, &mut budget, "center")
        .expect("finite center");
    let radius = super::super::derivative::bits(radius_bits, true, &mut budget, "radius")
        .expect("finite radius");
    let lower = center.sub(&radius, &mut budget).expect("lower");
    let upper = center.add(&radius, &mut budget).expect("upper");
    let lower = lower.exact_string(&mut budget).expect("lower spelling");
    let upper = upper.exact_string(&mut budget).expect("upper spelling");
    let nominal = center.exact_string(&mut budget).expect("nominal spelling");
    let mut value = reciprocal_fixture(false);
    let row = &mut value["entries"][0];
    row["original"]["input"] = json!({
        "center": center_bits, "total": radius_bits, "error": "0x0000000000000000"
    });
    row["original"]["operand"]["total"] = json!([lower, upper]);
    row["original"]["operand"]["nominal"] = json!([nominal, nominal]);
    if fixed {
        row["original"]["coordinate"] = json!({"id":"t","total":["0","0"],"nominal":["0","0"]});
        row["original"]["operand"]["role"] = json!("fixed-parameter");
    } else {
        row["original"]["coordinate"]["total"] = json!([lower, upper]);
        row["original"]["coordinate"]["nominal"] = json!([nominal, nominal]);
    }
    row["outcome"] = json!({
        "kind": "refusal", "reason": reason, "channel": channel,
        "argument": {"source": SOURCE, "label": LABEL}
    });
    value
}

/// Both signs have the same derivative extrema and opposite attainment order.
/// # Panics
/// Panics only if the independent synthetic rows cease to be admitted.
/// ´claim:docgen:derivative-golden-reciprocal-signs´
/// ´test:unit:derivative-golden-reciprocal-signs´
#[test]
fn derivative_golden_reciprocal_signs() {
    for negative in [false, true] {
        let value = reciprocal_fixture(negative);
        let row = &value["entries"][0];
        let input_bits = row["original"]["input"]["center"]
            .as_str()
            .expect("center bits");
        let raw = u64::from_str_radix(input_bits.trim_start_matches("0x"), 16)
            .expect("binary64 center bits");
        assert_eq!(f64::from_bits(raw), if negative { -1.5 } else { 1.5 });
        for field in ["total", "error"] {
            let spelling = row["original"]["input"][field]
                .as_str()
                .expect("radius bits");
            let raw = u64::from_str_radix(spelling.trim_start_matches("0x"), 16)
                .expect("binary64 radius bits");
            assert_eq!(
                f64::from_bits(raw),
                if field == "total" { 0.5 } else { 0.25 }
            );
        }
        assert!(admits(&value).is_ok(), "{negative}: {:?}", admits(&value));
    }
}

/// A Reciprocal row must keep its law, domain, extrema, attainment and readings.
/// # Panics
/// Panics only if a mutated synthetic member record loses its typed refusal.
/// ´claim:docgen:derivative-golden-reciprocal-mutations´
/// ´test:unit:derivative-golden-reciprocal-mutations´
#[test]
fn derivative_golden_reciprocal_mutations() {
    let mut profile = reciprocal_fixture(false);
    profile["entries"][0]["original"]["profile"] = json!("square-host-centered-binary64");
    rejects(&profile, Cause::Operation);

    let mut attainment = reciprocal_fixture(true);
    attainment["entries"][0]["outcome"]["range"]["routes"][0]["attainment"]["lower"]["operand"] =
        json!("-2");
    attainment["entries"][0]["outcome"]["range"]["routes"][0]["attainment"]["lower"]["coordinate"] =
        json!("-2");
    rejects(&attainment, Cause::Derivative);

    let mut nominal = reciprocal_fixture(false);
    nominal["entries"][0]["outcome"]["nominal"]["golden"] = json!(["-1", "-1/4"]);
    rejects(&nominal, Cause::Derivative);

    for (center, box_total, box_nominal) in [
        ("0x0000000000000000", ["-1", "1"], ["-1/4", "1/4"]),
        ("0x3ff0000000000000", ["0", "2"], ["3/4", "5/4"]),
    ] {
        let mut domain = reciprocal_fixture(false);
        let original = &mut domain["entries"][0]["original"];
        original["input"]["center"] = json!(center);
        original["input"]["total"] = json!("0x3ff0000000000000");
        for source in ["coordinate", "operand"] {
            original[source]["total"] = json!(box_total);
            original[source]["nominal"] = json!(box_nominal);
        }
        rejects(&domain, Cause::Expected);
    }

    let mut native = reciprocal_fixture(false);
    native["entries"][0]["outcome"]["native"]["total"] = json!("0x0000000000000000");
    rejects(&native, Cause::Containment);
}

fn fixed_reciprocal_fixture() -> Value {
    let mut value = reciprocal_fixture(false);
    let row = &mut value["entries"][0];
    row["original"]["coordinate"] = json!({"id":"t","total":["0","0"],"nominal":["0","0"]});
    row["original"]["operand"]["role"] = json!("fixed-parameter");
    row["outcome"]["range"]["golden"] = json!({"infimum":["0","0"],"supremum":["0","0"]});
    row["outcome"]["nominal"]["golden"] = json!(["0", "0"]);
    row["outcome"]["native"] = json!({"center":"0x0000000000000000","total":"0x0000000000000000","error":"0x0000000000000000"});
    for route in row["outcome"]["range"]["routes"]
        .as_array_mut()
        .expect("routes")
    {
        route["coordinate"] = json!("t");
        route["family"]["coordinate"] = json!(["0", "0"]);
        route["infimum"] = json!(["0", "0"]);
        route["supremum"] = json!(["0", "0"]);
        route["enclosure"] = json!(["0", "0"]);
        route["attainment"]["lower"]["coordinate"] = json!("0");
        route["attainment"]["upper"]["coordinate"] = json!("0");
    }
    for route in row["outcome"]["nominal"]["routes"]
        .as_array_mut()
        .expect("routes")
    {
        route["coordinate"] = json!("t");
        route["family"]["coordinate"] = json!(["0", "0"]);
        route["interval"] = json!(["0", "0"]);
    }
    value
}

/// A fixed divisor keeps its domain obligation while its derivative is exactly zero.
/// # Panics
/// Panics only if the synthetic fixed row loses its closed association.
/// ´claim:docgen:derivative-golden-reciprocal-fixed-zero´
/// ´test:unit:derivative-golden-reciprocal-fixed-zero´
#[test]
fn derivative_golden_reciprocal_fixed_zero() {
    let value = fixed_reciprocal_fixture();
    assert!(admits(&value).is_ok(), "{:?}", admits(&value));
}

/// Neither seed role can admit an unrepresentable squared partial.
/// # Panics
/// Panics only if the exact derivative boundary or its signed twin changes.
/// ´claim:docgen:derivative-golden-reciprocal-fixed-derivative-boundary´
/// ´test:unit:derivative-golden-reciprocal-fixed-derivative-boundary´
#[test]
fn derivative_golden_reciprocal_fixed_derivative_boundary() {
    for (bad, good) in [
        ("0x1ff0000000000000", "0x1ff0000000000001"),
        ("0x9ff0000000000000", "0x9ff0000000000001"),
    ] {
        let mut invalid = fixed_reciprocal_fixture();
        invalid["entries"][0]["original"]["input"]["center"] = json!(bad);
        let mut valid = fixed_reciprocal_fixture();
        valid["entries"][0]["original"]["input"]["center"] = json!(good);
        // The helper below rebuilds the exact operand boxes for each input.
        for value in [&mut invalid, &mut valid] {
            value["entries"][0]["original"]["input"]["total"] = json!("0x0000000000000000");
            value["entries"][0]["original"]["input"]["error"] = json!("0x0000000000000000");
            value["entries"][0]["outcome"]["nominal"]["kind"] = json!("point");
            let bits = value["entries"][0]["original"]["input"]["center"]
                .as_str()
                .expect("bits");
            let mut ledger = budget(500_000_000);
            let center =
                super::super::derivative::bits(bits, false, &mut ledger, "center").expect("center");
            let spelling = center.exact_string(&mut ledger).expect("spelling");
            value["entries"][0]["original"]["operand"]["total"] = json!([spelling, spelling]);
            value["entries"][0]["original"]["operand"]["nominal"] = json!([spelling, spelling]);
            for route in value["entries"][0]["outcome"]["range"]["routes"]
                .as_array_mut()
                .expect("routes")
            {
                route["family"]["operand"] = json!([spelling, spelling]);
                route["attainment"]["lower"]["operand"] = json!(spelling);
                route["attainment"]["upper"]["operand"] = json!(spelling);
            }
            for route in value["entries"][0]["outcome"]["nominal"]["routes"]
                .as_array_mut()
                .expect("routes")
            {
                route["family"]["operand"] = json!([spelling, spelling]);
            }
        }
        rejects(&invalid, Cause::Expected);
        assert!(admits(&valid).is_ok());

        // The coordinate seed has the same exact partial boundary. A wide
        // native reading contains every representable derivative in this box.
        let negative = bad.starts_with("0x9");
        let mut coordinate_bad = wide_reciprocal_fixture(negative, bad);
        let mut coordinate_good = wide_reciprocal_fixture(negative, good);
        for value in [&mut coordinate_bad, &mut coordinate_good] {
            value["entries"][0]["outcome"]["native"] = json!({
                "center": "0xffdfffffffffffff", "total": "0x7fdfffffffffffff",
                "error": "0x7fdfffffffffffff"
            });
        }
        rejects(&coordinate_bad, Cause::Expected);
        let coordinate_bytes = serde_json::to_vec(&coordinate_good).expect("synthetic JSON");
        let coordinate_result = read(
            coordinate_bytes.as_slice(),
            Limits::default(),
            &mut budget(3_190_477_918),
        );
        assert!(coordinate_result.is_ok(), "{coordinate_result:?}");
    }
}

/// Thirteen exact boundary cases distinguish each channel and inequality.
/// # Panics
/// Panics only if a proved-false claim passes or a plausible claim is screened out.
/// ´claim:docgen:derivative-golden-reciprocal-screen-boundaries´
/// ´test:unit:derivative-golden-reciprocal-screen-boundaries´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the thirteen independent boundary claims form one table"
)]
fn derivative_golden_reciprocal_screen_boundaries() {
    let zero = "0x0000000000000000";
    let tiny = "0x0000000000000001";
    for (name, reason, channel, center, radius, rejected) in [
        (
            "derivative threshold inclusive fixed",
            "finite-representation",
            "derivative",
            "0x2000000000000000",
            zero,
            true,
        ),
        (
            "derivative threshold with radius fixed",
            "finite-representation",
            "derivative",
            "0x2000000000000000",
            tiny,
            false,
        ),
        (
            "negative value threshold inclusive",
            "finite-representation",
            "value",
            "0x8008000000000000",
            zero,
            true,
        ),
        (
            "value threshold with radius",
            "finite-representation",
            "value",
            "0x0008000000000000",
            tiny,
            false,
        ),
        (
            "domain two subnormals inclusive",
            "domain",
            "value",
            "0x0000000000000002",
            zero,
            true,
        ),
        (
            "domain two subnormals with radius",
            "domain",
            "value",
            "0x0000000000000002",
            tiny,
            false,
        ),
        (
            "derivative far upper inclusive",
            "finite-representation",
            "derivative",
            "0x7feffffffffffffe",
            zero,
            true,
        ),
        (
            "derivative negative far beyond upper",
            "finite-representation",
            "derivative",
            "0xffeffffffffffffe",
            tiny,
            false,
        ),
        (
            "value far upper inclusive",
            "finite-representation",
            "value",
            "0x7feffffffffffffe",
            zero,
            true,
        ),
        (
            "value far beyond upper",
            "finite-representation",
            "value",
            "0x7feffffffffffffe",
            tiny,
            false,
        ),
        (
            "domain has no far limit",
            "domain",
            "value",
            "0x7fefffffffffffff",
            zero,
            true,
        ),
        (
            "zero box rules out finite claim",
            "finite-representation",
            "value",
            "0x3ff0000000000000",
            "0x3ff0000000000000",
            true,
        ),
        (
            "derivative claim when value already refuses",
            "finite-representation",
            "derivative",
            "0x0004000000000000",
            zero,
            true,
        ),
    ] {
        let mut ledger = budget(100_000_000);
        let c = super::super::derivative::bits(center, false, &mut ledger, name).expect("center");
        let r = super::super::derivative::bits(radius, true, &mut ledger, name).expect("radius");
        assert_eq!(
            super::super::derivative::disproves_reciprocal_refusal(
                &c,
                &r,
                reason,
                channel,
                &mut ledger,
                name,
            )
            .expect("screen"),
            rejected,
            "{name}",
        );
        for fixed in [false, true] {
            let row = reciprocal_refusal_fixture(center, radius, reason, channel, fixed);
            if rejected {
                rejects(&row, Cause::Expected);
            } else {
                assert!(admits(&row).is_ok(), "{name} fixed={fixed}");
            }
        }
    }
    for fixed in [false, true] {
        rejects(
            &reciprocal_refusal_fixture("0x3ff8000000000000", zero, "domain", "derivative", fixed),
            Cause::Expected,
        );
    }
}

/// Admissible refusal records keep their request and one typed native reason.
/// # Panics
/// Panics only if a plausible typed row is refused or loses its Work ledger.
/// ´claim:docgen:derivative-golden-reciprocal-refusal-profile´
/// ´test:unit:derivative-golden-reciprocal-refusal-profile´
#[test]
fn derivative_golden_reciprocal_refusal_profile() {
    for (name, center, radius, reason, channel, work) in [
        (
            "zero divisor",
            "0x0000000000000001",
            "0x0000000000000000",
            "domain",
            "value",
            [5_665_504, 2_974_764],
        ),
        (
            "unbounded value",
            "0x8000000000000001",
            "0x0000000000000000",
            "finite-representation",
            "value",
            [5_828_376, 3_137_632],
        ),
        (
            "nonfinite derivative",
            "0x1a70000000000000",
            "0x0000000000000000",
            "finite-representation",
            "derivative",
            [1_587_896, 992_320],
        ),
        (
            "unbounded endpoint",
            "0x7fefffffffffffff",
            "0x0000000000000000",
            "finite-representation",
            "value",
            [5_016_024, 2_691_848],
        ),
    ] {
        for fixed in [false, true] {
            let value = reciprocal_refusal_fixture(center, radius, reason, channel, fixed);
            let bytes = serde_json::to_vec(&value).expect("refusal encoding");
            let mut ledger = Budget::new(CasLimits {
                work: 2_000_000_000,
                literal_bytes: 1913,
                integer_exponent: 1074,
                ..CasLimits::default()
            })
            .expect("finite profile");
            let result = read(bytes.as_slice(), Limits::default(), &mut ledger);
            assert!(
                result.is_ok(),
                "{name} fixed={fixed}: {:?}",
                result.as_ref().err()
            );
            let expected = work[usize::from(fixed)];
            assert_eq!(ledger.usage().work, expected, "{name} fixed={fixed}");
            let profile = |work| CasLimits {
                work,
                literal_bytes: 1913,
                integer_exponent: 1074,
                ..CasLimits::default()
            };
            let mut exact = Budget::new(profile(expected)).expect("exact budget");
            assert!(read(bytes.as_slice(), Limits::default(), &mut exact).is_ok());
            let mut below = Budget::new(profile(expected - 1)).expect("one-below budget");
            assert!(matches!(
                read(bytes.as_slice(), Limits::default(), &mut below),
                Err(Error::Arithmetic(_))
            ));
        }
    }
}

/// Member success rows measure request-derived Work on the public reader.
/// # Panics
/// Panics only if a measured valid row or its exact Work boundary changes.
/// ´claim:docgen:derivative-golden-reciprocal-success-work´
/// ´test:unit:derivative-golden-reciprocal-success-work´
#[test]
fn derivative_golden_reciprocal_success_work() {
    for (name, value, expected_work) in [
        ("positive", reciprocal_fixture(false), 165_152),
        ("negative", reciprocal_fixture(true), 165_024),
        ("fixed", fixed_reciprocal_fixture(), 140_398),
    ] {
        let bytes = serde_json::to_vec(&value).expect("synthetic encoding");
        let mut ledger = budget(1_000_000_000);
        assert!(read(bytes.as_slice(), Limits::default(), &mut ledger).is_ok());
        let used = ledger.usage().work;
        assert_eq!(used, expected_work, "{name}");
        let mut exact = budget(used);
        assert!(read(bytes.as_slice(), Limits::default(), &mut exact).is_ok());
        let mut below = budget(used - 1);
        assert!(matches!(
            read(bytes.as_slice(), Limits::default(), &mut below),
            Err(Error::Arithmetic(_))
        ));
    }
}

/// A subnormal radius around one exercises squared reciprocal denominators.
/// # Panics
/// Panics only if the synthetic wide member row is refused.
/// ´claim:docgen:derivative-golden-reciprocal-wide-profile´
/// ´test:unit:derivative-golden-reciprocal-wide-profile´
#[test]
fn derivative_golden_reciprocal_wide_profile() {
    for (negative, center, expected_work) in [
        (false, "0x7feffffffffffffd", 1_115_397_994),
        (true, "0xffeffffffffffffd", 1_115_391_026),
    ] {
        let value = wide_reciprocal_fixture(negative, center);
        let bytes = serde_json::to_vec(&value).expect("wide encoding");
        let profile = |work, literal_bytes, integer_exponent, component_bits| CasLimits {
            work,
            literal_bytes,
            integer_exponent,
            component_bits,
            ..CasLimits::default()
        };
        let check = |work, literal_bytes, integer_exponent, component_bits| {
            let mut ledger = Budget::new(profile(
                work,
                literal_bytes,
                integer_exponent,
                component_bits,
            ))
            .expect("finite profile");
            read(bytes.as_slice(), Limits::default(), &mut ledger)
        };
        assert_eq!(
            value["entries"][0]["outcome"]["range"]["golden"]["infimum"][0]
                .as_str()
                .expect("extremum")
                .len(),
            1913
        );
        assert_eq!(
            value["entries"][0]["outcome"]["range"]["golden"]["infimum"][0],
            WIDE_RECIPROCAL_INFIMUM,
        );
        assert_eq!(
            value["entries"][0]["outcome"]["range"]["golden"]["supremum"][0],
            WIDE_RECIPROCAL_SUPREMUM,
        );
        assert!(check(expected_work, 1913, 1074, 4196).is_ok());
        assert!(check(expected_work - 1, 1913, 1074, 4196).is_err());
        assert!(check(expected_work, 1912, 1074, 4196).is_err());
        assert!(check(expected_work, 1913, 1073, 4196).is_err());
        assert!(check(expected_work, 1913, 1074, 4195).is_err());
        assert!(super::super::derivative::validate_profiled(&value, Limits::default()).is_ok());
    }
}

/// A fixed seed keeps the wide input and nominal families but has zero goldens.
/// # Panics
/// Panics only if the synthetic wide member row is refused.
/// ´claim:docgen:derivative-golden-reciprocal-fixed-wide-profile´
/// ´test:unit:derivative-golden-reciprocal-fixed-wide-profile´
#[test]
fn derivative_golden_reciprocal_fixed_wide_profile() {
    for (negative, center, expected_work) in [
        (false, "0x7feffffffffffffd", 79_064_130),
        (true, "0xffeffffffffffffd", 79_080_330),
    ] {
        let value = fixed_wide_reciprocal_fixture(negative, center);
        let bytes = serde_json::to_vec(&value).expect("wide encoding");
        let profile = |work| CasLimits {
            work,
            literal_bytes: 1913,
            integer_exponent: 1074,
            component_bits: 4196,
            ..CasLimits::default()
        };
        let check = |work| {
            let mut ledger = Budget::new(profile(work)).expect("finite profile");
            read(bytes.as_slice(), Limits::default(), &mut ledger)
        };
        assert!(check(expected_work).is_ok());
        assert!(check(expected_work - 1).is_err());
    }
}

/// Finite test budget; the exact Work boundary test measures its own fixture.
/// # Panics
/// Panics only if the fixed synthetic CAS limits cannot form a budget.
fn budget(work: u64) -> Budget {
    Budget::new(CasLimits {
        work,
        literal_bytes: 4096,
        integer_exponent: 1074,
        ..CasLimits::default()
    })
    .expect("finite synthetic limits")
}

fn admits(value: &Value) -> Result<(), Error> {
    let bytes = serde_json::to_vec(value).expect("synthetic JSON");
    read(
        bytes.as_slice(),
        Limits::default(),
        &mut budget(100_000_000),
    )
    .map(|_| ())
}

fn rejects(value: &Value, cause: Cause) {
    assert!(
        matches!(admits(value), Err(Error::Invalid { cause: actual, .. }) if actual == cause),
        "expected {cause:?}: {:?}",
        admits(value)
    );
}

/// Coordinate, point, fixed seed, zero and value-channel refusal use the same closed format.
/// # Panics
/// Panics if a synthetic record is rejected or its shape changes.
/// ´claim:docgen:derivative-golden-closed-row-kinds´
/// ´test:unit:derivative-golden-closed-row-kinds´
#[test]
fn derivative_golden_closed_row_kinds() {
    let broad = fixture();
    assert!(admits(&broad).is_ok(), "{:?}", admits(&broad));
    let mut point = fixture();
    point["entries"][0]["original"]["input"]["error"] = json!("0x0000000000000000");
    for key in ["coordinate", "operand"] {
        point["entries"][0]["original"][key]["nominal"] = json!(["1/2", "1/2"]);
    }
    point["entries"][0]["outcome"]["nominal"]["kind"] = json!("point");
    point["entries"][0]["outcome"]["nominal"]["golden"] = json!(["1", "1"]);
    for route in point["entries"][0]["outcome"]["nominal"]["routes"]
        .as_array_mut()
        .expect("routes")
    {
        route["family"] = json!({"coordinate":["1/2","1/2"],"operand":["1/2","1/2"]});
        route["interval"] = json!(["1", "1"]);
    }
    assert!(admits(&point).is_ok(), "{:?}", admits(&point));
    let mut fixed = fixture();
    fixed["entries"][0]["original"]["coordinate"] =
        json!({"id":"p","total":["0","0"],"nominal":["0","0"]});
    fixed["entries"][0]["original"]["operand"]["role"] = json!("fixed-parameter");
    for route in fixed["entries"][0]["outcome"]["range"]["routes"]
        .as_array_mut()
        .expect("routes")
    {
        route["coordinate"] = json!("p");
        route["family"]["coordinate"] = json!(["0", "0"]);
        route["enclosure"] = json!(["0", "0"]);
        route["infimum"] = json!(["0", "0"]);
        route["supremum"] = json!(["0", "0"]);
        route["attainment"]["lower"]["coordinate"] = json!("0");
        route["attainment"]["upper"]["coordinate"] = json!("0");
    }
    for route in fixed["entries"][0]["outcome"]["nominal"]["routes"]
        .as_array_mut()
        .expect("routes")
    {
        route["coordinate"] = json!("p");
        route["family"]["coordinate"] = json!(["0", "0"]);
        route["interval"] = json!(["0", "0"]);
    }
    fixed["entries"][0]["outcome"]["range"]["golden"] =
        json!({"infimum":["0","0"],"supremum":["0","0"]});
    fixed["entries"][0]["outcome"]["nominal"]["golden"] = json!(["0", "0"]);
    fixed["entries"][0]["outcome"]["native"] = json!({"center":"0x0000000000000000","total":"0x0000000000000000","error":"0x0000000000000000"});
    assert!(admits(&fixed).is_ok(), "{:?}", admits(&fixed));
    for fixed in [false, true] {
        let overflow = maximum_refusal(fixed);
        assert!(admits(&overflow).is_ok(), "{:?}", admits(&overflow));
        let mut false_enclosure = overflow;
        false_enclosure["entries"][0]["outcome"] = fixture()["entries"][0]["outcome"].clone();
        rejects(&false_enclosure, Cause::Expected);
    }
    let mut zero = fixed;
    zero["entries"][0]["original"]["input"] = json!({"center":"0x0000000000000000","total":"0x0000000000000000","error":"0x0000000000000000"});
    zero["entries"][0]["original"]["operand"]["total"] = json!(["0", "0"]);
    zero["entries"][0]["original"]["operand"]["nominal"] = json!(["0", "0"]);
    for route in zero["entries"][0]["outcome"]["range"]["routes"]
        .as_array_mut()
        .expect("routes")
    {
        route["family"]["operand"] = json!(["0", "0"]);
        route["attainment"]["lower"]["operand"] = json!("0");
        route["attainment"]["upper"]["operand"] = json!("0");
    }
    for route in zero["entries"][0]["outcome"]["nominal"]["routes"]
        .as_array_mut()
        .expect("routes")
    {
        route["family"]["operand"] = json!(["0", "0"]);
    }
    zero["entries"][0]["outcome"]["nominal"]["kind"] = json!("point");
    assert!(admits(&zero).is_ok(), "{:?}", admits(&zero));
}

/// A broad finite box and both exact safe boundaries refuse in both roles.
/// # Panics
/// Panics only if the synthetic refusal's typed outcome changes.
/// ´claim:docgen:derivative-golden-refusal-plausibility´
/// ´test:unit:derivative-golden-refusal-plausibility´
#[test]
fn derivative_golden_refusal_plausibility() {
    let mut budget = budget(500_000_000);
    let maximum =
        super::super::derivative::bits("0x7fefffffffffffff", false, &mut budget, "$maximum")
            .expect("finite maximum");
    let threshold =
        super::super::derivative::bits("0x5fe6a09e667f3bcc", false, &mut budget, "$threshold")
            .expect("safe threshold");
    let successor =
        super::super::derivative::bits("0x5fe6a09e667f3bcd", false, &mut budget, "$successor")
            .expect("next represented value");
    let two = nrz_cas::Rational::from_ratio(2, 1, &mut budget).expect("two");
    let half_maximum = maximum.div(&two, &mut budget).expect("half maximum");
    assert!(
        threshold
            .mul(&threshold, &mut budget)
            .expect("threshold square")
            .compare(&half_maximum, &mut budget)
            .expect("threshold bound")
            .is_le()
    );
    assert!(
        successor
            .mul(&successor, &mut budget)
            .expect("successor square")
            .compare(&half_maximum, &mut budget)
            .expect("successor bound")
            .is_gt()
    );
    for fixed in [false, true] {
        let mut row = fixture();
        if fixed {
            row["entries"][0]["original"]["coordinate"] =
                json!({"id":"p","total":["0","0"],"nominal":["0","0"]});
            row["entries"][0]["original"]["operand"]["role"] = json!("fixed-parameter");
        }
        row["entries"][0]["outcome"] = json!({"kind":"refusal","reason":"finite-representation","channel":"value","argument":{"source":SOURCE,"label":LABEL}});
        rejects(&row, Cause::Expected);
        rejects(&refusal_at("0x5fe6a09e667f3bcc", fixed), Cause::Expected);
        rejects(&refusal_at("0xdfe6a09e667f3bcc", fixed), Cause::Expected);
        // The screen is one-sided: crossing its boundary does not claim native refusal.
        assert!(admits(&refusal_at("0x5fe6a09e667f3bcd", fixed)).is_ok());
        assert!(admits(&refusal_at("0xdfe6a09e667f3bcd", fixed)).is_ok());
        assert!(admits(&maximum_refusal(fixed)).is_ok());
    }
}

/// Closed fields, identities, arithmetic goldens and native containment refuse separately.
/// # Panics
/// Panics if a mutation changes its typed refusal.
/// ´claim:docgen:derivative-golden-mutation-refusals´
/// ´test:unit:derivative-golden-mutation-refusals´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "closed-field and evidence mutations share one typed-refusal control"
)]
fn derivative_golden_mutation_refusals() {
    for (pointer, replacement, cause) in [
        (
            "/entries/0/original/expression/operation",
            json!("product"),
            Cause::Operation,
        ),
        (
            "/entries/0/original/operand/role",
            json!("fixed-parameter"),
            Cause::Original,
        ),
        (
            "/entries/0/original/operand/total",
            json!(["-2", "2"]),
            Cause::Original,
        ),
        (
            "/entries/0/original/input/center",
            json!("0x7ff0000000000000"),
            Cause::Bits,
        ),
        (
            "/entries/0/original/input/error",
            json!("0x8000000000000000"),
            Cause::Bits,
        ),
        (
            "/entries/0/outcome/range/routes/0/coordinate",
            json!("other"),
            Cause::Association,
        ),
        (
            "/entries/0/outcome/range/routes/0/family/operand",
            json!(["-2", "2"]),
            Cause::Association,
        ),
        (
            "/entries/0/outcome/range/routes/0/attainment/lower/operand",
            json!("0"),
            Cause::Association,
        ),
        (
            "/entries/0/outcome/range/golden/infimum",
            json!(["-1", "-1"]),
            Cause::Derivative,
        ),
        (
            "/entries/0/outcome/nominal/golden",
            json!(["1", "1"]),
            Cause::Derivative,
        ),
        (
            "/entries/0/outcome/native/total",
            json!("0x3ff0000000000000"),
            Cause::Containment,
        ),
        (
            "/entries/0/outcome/native/error",
            json!("0x0000000000000000"),
            Cause::Containment,
        ),
    ] {
        let mut value = fixture();
        *value.pointer_mut(pointer).expect("mutation path") = replacement;
        rejects(&value, cause);
    }
    let mut invented = fixture();
    invented["entries"][0]["outcome"]["range"]["golden"]["infimum"] = json!(["-1", "-1"]);
    for route in invented["entries"][0]["outcome"]["range"]["routes"]
        .as_array_mut()
        .expect("routes")
    {
        route["infimum"] = json!(["-1", "-1"]);
        route["enclosure"] = json!(["-1", "4"]);
        route["attainment"]["lower"]["operand"] = json!("-1/2");
        route["attainment"]["lower"]["coordinate"] = json!("-1/2");
    }
    rejects(&invented, Cause::Derivative);
    let mut intersection = fixture();
    for route in intersection["entries"][0]["outcome"]["range"]["routes"]
        .as_array_mut()
        .expect("routes")
    {
        route["infimum"] = json!(["-3", "-2"]);
        route["enclosure"] = json!(["-3", "4"]);
    }
    rejects(&intersection, Cause::Intersection);
    let mut disjoint = fixture();
    disjoint["entries"][0]["outcome"]["range"]["routes"][1]["infimum"] = json!(["0", "0"]);
    disjoint["entries"][0]["outcome"]["range"]["routes"][1]["enclosure"] = json!(["0", "4"]);
    disjoint["entries"][0]["outcome"]["range"]["routes"][1]["attainment"]["lower"] =
        json!({"coordinate":"0","operand":"0"});
    rejects(&disjoint, Cause::EmptyIntersection);
    let mut bad = fixture();
    bad["entries"][0]["outcome"]["range"]["routes"][0]["extra"] = json!(0);
    rejects(&bad, Cause::Fields);
    let mut bad = fixture();
    bad["entries"][0]["outcome"]["extra"] = json!("x");
    rejects(&bad, Cause::Fields);
    let mut switched = maximum_refusal(false);
    let mut second = maximum_refusal(true)["entries"][0].clone();
    second["id"] = json!("fixed");
    second["original"]["expression"]["id"] = json!("square-fixed");
    switched["entries"]
        .as_array_mut()
        .expect("entries")
        .push(second);
    rejects(&switched, Cause::Original);
}

/// The two exact namespace/version pairs never trial-decode one another.
/// # Panics
/// Panics if dispatch admits an unknown pair or rejects either admitted pair.
/// ´claim:docgen:derivative-golden-explicit-dispatch´
/// ´test:unit:derivative-golden-explicit-dispatch´
#[test]
fn derivative_golden_explicit_dispatch() {
    let derivative = fixture();
    assert!(admits(&derivative).is_ok());
    let derivative_bytes = serde_json::to_vec(&derivative).expect("derivative encoding");
    assert_eq!(
        read(
            derivative_bytes.as_slice(),
            Limits::default(),
            &mut budget(100_000_000)
        )
        .expect("derivative payload")
        .format(),
        PayloadFormat::ScalarDerivatives
    );
    let prepared: Value = serde_json::from_str(include_str!(
        "../../../tests/support/prepared-binary64-golden-seven.json"
    ))
    .expect("prepared fixture");
    assert!(admits(&prepared).is_ok());
    let prepared_bytes = serde_json::to_vec(&prepared).expect("prepared encoding");
    assert_eq!(
        read(
            prepared_bytes.as_slice(),
            Limits::default(),
            &mut budget(100_000_000)
        )
        .expect("prepared payload")
        .format(),
        PayloadFormat::PreparedBinary64
    );
    let mut prepared_as_derivative = prepared;
    prepared_as_derivative["namespace"] =
        json!("org.naturrhythmuszentrum.test.golden.scalar-derivatives");
    prepared_as_derivative["version"] = json!([1, 1, 0]);
    rejects(&prepared_as_derivative, Cause::Fields);
    let mut derivative_as_prepared = derivative;
    derivative_as_prepared["namespace"] =
        json!("org.naturrhythmuszentrum.test.golden.prepared-binary64");
    derivative_as_prepared["version"] = json!([1, 1, 0]);
    rejects(&derivative_as_prepared, Cause::Fields);
    for (namespace, version, cause) in [
        (
            "org.naturrhythmuszentrum.test.golden.scalar-derivatives",
            json!([1, 0, 0]),
            Cause::Version,
        ),
        (
            "org.naturrhythmuszentrum.test.golden.prepared-binary64",
            json!([1, 0, 0]),
            Cause::Version,
        ),
        (
            "org.naturrhythmuszentrum.test.golden.unknown",
            json!([1, 0, 0]),
            Cause::Namespace,
        ),
    ] {
        let mut value = fixture();
        value["namespace"] = json!(namespace);
        value["version"] = version;
        rejects(&value, cause);
    }
}

/// Exact-limit and one-below ceilings act before tree allocation or arithmetic acceptance.
/// # Panics
/// Panics if a resource boundary moves without review.
/// ´claim:docgen:derivative-golden-resource-boundaries´
/// ´test:unit:derivative-golden-resource-boundaries´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "each finite admission boundary has its one-below twin in one control"
)]
fn derivative_golden_resource_boundaries() {
    let value = fixture();
    let bytes = serde_json::to_vec(&value).expect("encoding");
    let depth = (1..=64)
        .find(|&n| super::super::check_depth(&bytes, n).is_ok())
        .expect("finite nesting");
    let limits = Limits {
        bytes: bytes.len(),
        entries: 1,
        literal_bytes: 3,
        target_bits: 4096,
        depth,
    };
    let mut ledger = budget(100_000_000);
    assert!(read(bytes.as_slice(), limits, &mut ledger).is_ok());
    let used = ledger.usage().work;
    let extreme = extreme_refusal(false);
    let extreme_bytes = serde_json::to_vec(&extreme).expect("extreme encoding");
    let mut extreme_ledger = budget(500_000_000);
    let extreme_result = read(
        extreme_bytes.as_slice(),
        Limits::default(),
        &mut extreme_ledger,
    );
    assert!(extreme_result.is_ok());
    assert_eq!(extreme_ledger.usage().work, 39_531_848);
    let negative = extreme_refusal(true);
    let negative_bytes = serde_json::to_vec(&negative).expect("negative encoding");
    let mut negative_ledger = budget(500_000_000);
    let negative_result = read(
        negative_bytes.as_slice(),
        Limits::default(),
        &mut negative_ledger,
    );
    assert!(negative_result.is_ok());
    assert_eq!(negative_ledger.usage().work, 39_521_960);
    for (negative, fixed, point, expected_work) in [
        (false, false, false, 151_826_518),
        (true, false, false, 151_826_576),
        (false, false, true, 106_867_374),
        (true, false, true, 106_870_328),
        (false, true, false, 41_969_834),
        (true, true, false, 41_969_850),
        (false, true, true, 27_061_138),
        (true, true, true, 27_062_450),
    ] {
        let row = wide_enclosure(negative, fixed, point);
        let bytes = serde_json::to_vec(&row).expect("wide encoding");
        let mut ledger = budget(500_000_000);
        assert!(read(bytes.as_slice(), Limits::default(), &mut ledger).is_ok());
        assert_eq!(ledger.usage().work, expected_work);
        assert!(super::super::derivative::validate_profiled(&row, Limits::default()).is_ok());
    }
    for (fixed, full_positive, expected_work) in [
        (false, false, 124_133_159),
        (true, false, 231_182_707),
        (false, true, 120_402_926),
        (true, true, 222_604_029),
    ] {
        let row = non_dyadic_enclosure(fixed, full_positive);
        let bytes = serde_json::to_vec(&row).expect("non-dyadic encoding");
        let mut ledger = budget(2_000_000_000);
        let result = read(bytes.as_slice(), Limits::default(), &mut ledger);
        assert!(result.is_ok(), "{:?}", result.as_ref().err());
        assert_eq!(ledger.usage().work, expected_work);
        assert!(super::super::derivative::validate_profiled(&row, Limits::default()).is_ok());
        let profile = |work| CasLimits {
            work,
            literal_bytes: 958,
            integer_exponent: 1074,
            ..CasLimits::default()
        };
        assert!(
            super::super::derivative::validate_profiled_with(&row, Limits::default(), |_| profile(
                expected_work
            ))
            .is_ok()
        );
        assert!(matches!(
            super::super::derivative::validate_profiled_with(&row, Limits::default(), |_| profile(
                expected_work - 1
            )),
            Err(Error::Arithmetic(_))
        ));
    }
    for (fixed, expected_work) in [(false, 221_156_065), (true, 254_227_485)] {
        let row = combined_wide_enclosure(fixed);
        let bytes = serde_json::to_vec(&row).expect("combined encoding");
        let mut ledger = budget(2_000_000_000);
        let result = read(bytes.as_slice(), Limits::default(), &mut ledger);
        assert!(result.is_ok(), "{:?}", result.as_ref().err());
        assert_eq!(ledger.usage().work, expected_work);
        assert!(super::super::derivative::validate_profiled(&row, Limits::default()).is_ok());
        let profile = |work| CasLimits {
            work,
            literal_bytes: 958,
            integer_exponent: 1074,
            ..CasLimits::default()
        };
        assert!(
            super::super::derivative::validate_profiled_with(&row, Limits::default(), |_| profile(
                expected_work
            ))
            .is_ok()
        );
        assert!(matches!(
            super::super::derivative::validate_profiled_with(&row, Limits::default(), |_| {
                profile(expected_work - 1)
            }),
            Err(Error::Arithmetic(_))
        ));
    }
    assert_eq!(
        extreme["entries"][0]["original"]["operand"]["total"][0]
            .as_str()
            .expect("endpoint")
            .len(),
        957
    );
    assert_eq!(
        negative["entries"][0]["original"]["operand"]["total"][0]
            .as_str()
            .expect("signed endpoint")
            .len(),
        958
    );
    assert!(super::super::derivative::validate_profiled(&negative, Limits::default()).is_ok());
    let profile = |work, literal_bytes| CasLimits {
        work,
        literal_bytes,
        integer_exponent: 1074,
        ..CasLimits::default()
    };
    for (row, exact) in [(&extreme, 39_531_848), (&negative, 39_521_960)] {
        assert!(
            super::super::derivative::validate_profiled_with(row, Limits::default(), |_| profile(
                exact, 958
            ))
            .is_ok()
        );
        assert!(matches!(
            super::super::derivative::validate_profiled_with(row, Limits::default(), |_| profile(
                exact - 1,
                958
            )),
            Err(Error::Arithmetic(_))
        ));
    }
    assert!(matches!(
        super::super::derivative::validate_profiled_with(
            &negative,
            Limits::default(),
            |_| profile(39_521_960, 957)
        ),
        Err(Error::Arithmetic(_))
    ));
    let widest = wide_enclosure(true, false, false);
    assert!(
        super::super::derivative::validate_profiled_with(&widest, Limits::default(), |_| profile(
            151_826_576,
            958
        ))
        .is_ok()
    );
    assert!(matches!(
        super::super::derivative::validate_profiled_with(&widest, Limits::default(), |_| profile(
            151_826_575,
            958
        )),
        Err(Error::Arithmetic(_))
    ));
    assert!(
        super::super::derivative::validate_profiled(&maximum_refusal(false), Limits::default())
            .is_ok()
    );
    assert!(read(bytes.as_slice(), limits, &mut budget(used)).is_ok());
    assert!(matches!(
        read(bytes.as_slice(), limits, &mut budget(used - 1)),
        Err(Error::Arithmetic(_))
    ));
    for (short, cause) in [
        (
            Limits {
                bytes: bytes.len() - 1,
                ..limits
            },
            Cause::Bytes,
        ),
        (
            Limits {
                entries: 0,
                ..limits
            },
            Cause::Entries,
        ),
        (
            Limits {
                literal_bytes: 2,
                ..limits
            },
            Cause::Literal,
        ),
        (
            Limits {
                depth: depth - 1,
                ..limits
            },
            Cause::Depth,
        ),
    ] {
        assert!(
            matches!(read(bytes.as_slice(), short, &mut budget(100_000_000)), Err(Error::Invalid { cause: actual, .. }) if actual == cause)
        );
    }
}

/// A value-channel refusal keeps one finite represented Square source and both roles.
/// # Panics
/// Panics only if finite bit decoding or exact encoding fails in the fixture.
fn refusal_at(center_bits: &str, fixed: bool) -> Value {
    let mut value = fixture();
    let center =
        super::super::derivative::bits(center_bits, false, &mut budget(100_000_000), "$center")
            .expect("finite center")
            .exact_string(&mut budget(100_000_000))
            .expect("exact center");
    value["entries"][0]["original"]["input"] = json!({
        "center":center_bits, "total":"0x0000000000000000", "error":"0x0000000000000000"
    });
    for key in ["coordinate", "operand"] {
        value["entries"][0]["original"][key]["total"] = json!([center.clone(), center.clone()]);
        value["entries"][0]["original"][key]["nominal"] = json!([center.clone(), center.clone()]);
    }
    if fixed {
        value["entries"][0]["original"]["coordinate"]["id"] = json!("p");
        value["entries"][0]["original"]["coordinate"]["total"] = json!(["0", "0"]);
        value["entries"][0]["original"]["coordinate"]["nominal"] = json!(["0", "0"]);
        value["entries"][0]["original"]["operand"]["role"] = json!("fixed-parameter");
    }
    value["entries"][0]["outcome"] = json!({"kind":"refusal","reason":"finite-representation","channel":"value","argument":{"source":SOURCE,"label":LABEL}});
    value
}

/// The two value-channel refusals retain the largest finite Square source.
/// # Panics
/// Panics only if the finite-maximum fixture cannot be encoded.
fn maximum_refusal(fixed: bool) -> Value {
    refusal_at("0x7fefffffffffffff", fixed)
}

/// Every nested record is closed, including provenance and both evidence kinds.
/// # Panics
/// Panics if a record accepts an unversioned member or a test path disappears.
/// ´claim:docgen:derivative-golden-closed-records´
/// ´test:unit:derivative-golden-closed-records´
#[test]
fn derivative_golden_closed_records() {
    for pointer in [
        "",
        "/routes/0",
        "/routes/0/precision",
        "/routes/0/argument",
        "/entries/0",
        "/entries/0/original",
        "/entries/0/original/expression",
        "/entries/0/original/context",
        "/entries/0/original/coordinate",
        "/entries/0/original/operand",
        "/entries/0/original/input",
        "/entries/0/outcome",
        "/entries/0/outcome/range",
        "/entries/0/outcome/range/golden",
        "/entries/0/outcome/range/routes/0",
        "/entries/0/outcome/range/routes/0/family",
        "/entries/0/outcome/range/routes/0/coverage",
        "/entries/0/outcome/range/routes/0/attainment",
        "/entries/0/outcome/range/routes/0/attainment/lower",
        "/entries/0/outcome/nominal",
        "/entries/0/outcome/nominal/routes/0",
        "/entries/0/outcome/nominal/routes/0/family",
        "/entries/0/outcome/nominal/routes/0/coverage",
        "/entries/0/outcome/native",
    ] {
        let mut value = fixture();
        value.pointer_mut(pointer).expect("closed record")["extra"] = json!("unversioned");
        rejects(&value, Cause::Fields);
    }
}

/// Both admitted formats coexist under the same ordered directory admission.
/// # Panics
/// Panics if temporary files cannot be written or a valid format is refused.
/// ´claim:docgen:derivative-golden-mixed-directory´
/// ´test:unit:derivative-golden-mixed-directory´
#[test]
fn derivative_golden_mixed_directory() {
    let root = tempfile::tempdir().expect("temporary root");
    let directory = root.path().join("data/golden");
    std::fs::create_dir_all(&directory).expect("golden directory");
    let prepared = include_str!("../../../tests/support/prepared-binary64-golden-seven.json");
    std::fs::write(directory.join("prepared.json"), prepared).expect("prepared file");
    std::fs::write(
        directory.join("derivative.json"),
        serde_json::to_vec(&fixture()).expect("derivative JSON"),
    )
    .expect("derivative file");
    assert!(super::super::check_inputs(root.path()).is_ok());
}

/// Six authored rows pass the same per-entry profile as document admission.
/// # Panics
/// Panics only if the authored file, its identity or its row count changes.
/// ´claim:docgen:derivative-golden-corpus-admission´
/// ´test:unit:derivative-golden-corpus-admission´
#[test]
fn derivative_golden_corpus_admission() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    super::super::check_inputs(&root).expect("authored-data profile");
    let file = std::fs::File::open(root.join("data/golden/scalar-derivatives.json"))
        .expect("authored corpus");
    let payload =
        read(file, Limits::default(), &mut budget(2_000_000_000)).expect("bounded public reader");
    assert_eq!(
        payload.format(),
        super::super::PayloadFormat::ScalarDerivatives
    );
    assert_eq!(
        payload.value()["entries"]
            .as_array()
            .expect("entries")
            .len(),
        18
    );
}

/// Authored route, reading and refusal substitutions cannot stay admitted.
/// # Panics
/// Panics only if a mutated authored row passes bounded admission.
/// ´claim:docgen:derivative-golden-authored-route-mutations´
/// ´test:unit:derivative-golden-authored-route-mutations´
#[test]
fn derivative_golden_authored_route_mutations() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let bytes =
        std::fs::read(root.join("data/golden/scalar-derivatives.json")).expect("authored corpus");
    let payload: Value = serde_json::from_slice(&bytes).expect("closed JSON");
    let index = payload["entries"]
        .as_array()
        .expect("entries")
        .iter()
        .position(|row| row["id"] == "reciprocal-positive-family")
        .expect("positive row");
    let mut wrong_route = payload.clone();
    wrong_route["entries"][index]["outcome"]["range"]["routes"][0]["route"] = json!("foreign");
    rejects(&wrong_route, Cause::Association);
    let mut wrong_reading = payload.clone();
    wrong_reading["entries"][index]["outcome"]["native"]["total"] = json!("0x0000000000000000");
    rejects(&wrong_reading, Cause::Containment);
    let locator = payload["labels"][0].clone();
    let mut false_refusal = payload;
    false_refusal["entries"][index]["outcome"] = json!({
        "kind":"refusal", "reason":"domain", "channel":"value",
        "argument":{"source":SOURCE,"label":locator}
    });
    rejects(&false_refusal, Cause::Expected);
}

/// The preflight counts nested rational and bit spellings before constructing a JSON tree.
/// # Panics
/// Panics if the fixture encoding or preflight boundary changes.
/// ´claim:docgen:derivative-golden-preflight´
/// ´test:unit:derivative-golden-preflight´
#[test]
fn derivative_golden_preflight() {
    for (pointer, replacement, cause) in [
        (
            "/entries/0/original/input/center",
            json!("0x3fe00000000000000"),
            Cause::Bits,
        ),
        (
            "/entries/0/original/input/total",
            json!("0x3ff800000000000"),
            Cause::Bits,
        ),
        (
            "/entries/0/outcome/range/routes/0/family/operand/0",
            json!("-12345"),
            Cause::Literal,
        ),
        (
            "/entries/0/outcome/range/routes/0/attainment/lower/operand",
            json!("-12345"),
            Cause::Literal,
        ),
        (
            "/entries/0/outcome/nominal/routes/0/family/coordinate/0",
            json!("1/12345"),
            Cause::Literal,
        ),
        (
            "/entries/0/outcome/native/error",
            json!("0x3ff00000000000000"),
            Cause::Bits,
        ),
    ] {
        let mut value = fixture();
        *value.pointer_mut(pointer).expect("numeric position") = replacement;
        let bytes = serde_json::to_vec(&value).expect("encoding");
        let mut audit = super::super::json::Audit::default();
        let result = super::super::json::parse(
            &bytes,
            Limits {
                literal_bytes: 3,
                ..Limits::default()
            },
            &mut audit,
        );
        assert!(matches!(result, Err(Error::Invalid { cause: actual, .. }) if actual == cause));
        assert_eq!(audit.tree_decodes, 0);
    }
}

/// The binary64 subnormal exponent is a finite exact arithmetic capacity.
/// # Panics
/// Panics if exact bit decoding no longer meets its exponent boundary.
/// ´claim:docgen:derivative-golden-bit-exponent-boundary´
/// ´test:unit:derivative-golden-bit-exponent-boundary´
#[test]
fn derivative_golden_bit_exponent_boundary() {
    let bits = "0x0000000000000001";
    let make = |integer_exponent| {
        Budget::new(CasLimits {
            work: 100_000_000,
            integer_exponent,
            ..CasLimits::default()
        })
        .expect("finite budget")
    };
    assert!(super::super::derivative::bits(bits, false, &mut make(1074), "$bit").is_ok());
    assert!(matches!(
        super::super::derivative::bits(bits, false, &mut make(1073), "$bit"),
        Err(Error::Arithmetic(_))
    ));
}

/// The largest and smallest represented magnitudes together bound exact endpoint spellings.
/// # Panics
/// Panics only if finite fixture arithmetic or exact encoding fails.
fn extreme_refusal(negative: bool) -> Value {
    let mut budget = budget(100_000_000);
    let center_bits = if negative {
        "0xffefffffffffffff"
    } else {
        "0x7fefffffffffffff"
    };
    let center = super::super::derivative::bits(center_bits, false, &mut budget, "$center")
        .expect("finite maximum");
    let radius = super::super::derivative::bits("0x0000000000000001", true, &mut budget, "$radius")
        .expect("finite subnormal");
    let lower = center
        .sub(&radius, &mut budget)
        .expect("exact lower")
        .exact_string(&mut budget)
        .expect("lower spelling");
    let upper = center
        .add(&radius, &mut budget)
        .expect("exact upper")
        .exact_string(&mut budget)
        .expect("upper spelling");
    let mut value = maximum_refusal(false);
    value["entries"][0]["original"]["input"]["center"] = json!(center_bits);
    value["entries"][0]["original"]["input"]["total"] = json!("0x0000000000000001");
    value["entries"][0]["original"]["input"]["error"] = json!("0x0000000000000001");
    for key in ["coordinate", "operand"] {
        value["entries"][0]["original"][key]["total"] = json!([lower.clone(), upper.clone()]);
        value["entries"][0]["original"][key]["nominal"] = json!([lower.clone(), upper.clone()]);
    }
    value
}

/// A finite Square value with extreme separation between center and radius.
/// # Panics
/// Panics only if finite fixture arithmetic or exact encoding fails.
fn wide_enclosure(negative: bool, fixed: bool, point: bool) -> Value {
    let mut budget = budget(500_000_000);
    let center_bits = if negative {
        "0xdfefffffffffffff"
    } else {
        "0x5fefffffffffffff"
    };
    let center = super::super::derivative::bits(center_bits, false, &mut budget, "$center")
        .expect("wide center");
    let radius = super::super::derivative::bits("0x0000000000000001", true, &mut budget, "$radius")
        .expect("subnormal radius");
    let error = if point {
        nrz_cas::Rational::zero()
    } else {
        radius.clone()
    };
    let two = nrz_cas::Rational::from_ratio(2, 1, &mut budget).expect("two");
    let pair = |spread: &nrz_cas::Rational, budget: &mut Budget| {
        let lower = center.sub(spread, budget).expect("lower");
        let upper = center.add(spread, budget).expect("upper");
        let derivative_lower = two.mul(&lower, budget).expect("derivative lower");
        let derivative_upper = two.mul(&upper, budget).expect("derivative upper");
        (
            [
                lower.exact_string(budget).expect("lower text"),
                upper.exact_string(budget).expect("upper text"),
            ],
            [
                derivative_lower
                    .exact_string(budget)
                    .expect("derivative lower text"),
                derivative_upper
                    .exact_string(budget)
                    .expect("derivative upper text"),
            ],
        )
    };
    let (total, total_derivative) = pair(&radius, &mut budget);
    let (nominal, nominal_derivative) = pair(&error, &mut budget);
    let mut value = fixture();
    value["entries"][0]["original"]["input"] = json!({
        "center":center_bits,"total":"0x0000000000000001",
        "error":if point { "0x0000000000000000" } else { "0x0000000000000001" }
    });
    value["entries"][0]["original"]["operand"]["total"] = json!(total);
    value["entries"][0]["original"]["operand"]["nominal"] = json!(nominal);
    if fixed {
        value["entries"][0]["original"]["operand"]["role"] = json!("fixed-parameter");
        value["entries"][0]["original"]["coordinate"] =
            json!({"id":"p","total":["0","0"],"nominal":["0","0"]});
    } else {
        value["entries"][0]["original"]["coordinate"]["total"] = json!(total);
        value["entries"][0]["original"]["coordinate"]["nominal"] = json!(nominal);
    }
    let range = if fixed {
        ["0".to_owned(), "0".to_owned()]
    } else {
        total_derivative
    };
    let nominal_range = if fixed {
        ["0".to_owned(), "0".to_owned()]
    } else {
        nominal_derivative
    };
    value["entries"][0]["outcome"]["range"]["golden"] = json!({"infimum":[range[0].clone(),range[0].clone()],
               "supremum":[range[1].clone(),range[1].clone()]});
    value["entries"][0]["outcome"]["nominal"]["kind"] =
        json!(if point { "point" } else { "family" });
    value["entries"][0]["outcome"]["nominal"]["golden"] = json!(nominal_range);
    populate_wide_routes(&mut value, &total, &nominal, &range, &nominal_range, fixed);
    value["entries"][0]["outcome"]["native"] = if fixed {
        json!({"center":"0x0000000000000000","total":"0x0000000000000000","error":"0x0000000000000000"})
    } else {
        json!({"center":if negative { "0xdfffffffffffffff" } else { "0x5fffffffffffffff" },
               "total":"0x0000000000000002",
               "error":if point { "0x0000000000000000" } else { "0x0000000000000002" }})
    };
    value
}

/// A checked row with full-length, coprime non-dyadic free route literals.
/// # Panics
/// Panics only if the fixed Fibonacci construction or synthetic row shape changes.
fn non_dyadic_enclosure(fixed: bool, full_positive: bool) -> Value {
    non_dyadic_enclosure_with_size(fixed, full_positive, false)
}

/// Build the same free-field profile at either admitted literal length.
fn non_dyadic_enclosure_with_size(fixed: bool, full_positive: bool, wide: bool) -> Value {
    let (far_lower, far_upper, inner_lower, inner_upper) = non_dyadic_literals(full_positive, wide);
    let mut value = fixture();
    let (lower, upper) = if fixed {
        value["entries"][0]["original"]["operand"]["role"] = json!("fixed-parameter");
        value["entries"][0]["original"]["coordinate"] = json!({
            "id":"p", "total":[far_lower,far_upper],
            "nominal":[far_lower,far_upper]
        });
        value["entries"][0]["outcome"]["range"]["golden"] =
            json!({"infimum":["0","0"],"supremum":["0","0"]});
        value["entries"][0]["outcome"]["nominal"]["golden"] = json!(["0", "0"]);
        value["entries"][0]["outcome"]["native"] = json!({
            "center":"0x0000000000000000", "total":"0x0000000000000000",
            "error":"0x0000000000000000"
        });
        ("0", "0")
    } else {
        ("-2", "4")
    };
    for (index, route) in value["entries"][0]["outcome"]["range"]["routes"]
        .as_array_mut()
        .expect("range routes")
        .iter_mut()
        .enumerate()
    {
        route["enclosure"] = json!([far_lower, far_upper]);
        route["infimum"] = if index == 0 {
            json!([far_lower, lower])
        } else if fixed {
            json!([lower, lower])
        } else {
            json!([lower, inner_upper])
        };
        route["supremum"] = if index == 1 {
            json!([upper, far_upper])
        } else if fixed {
            json!([upper, upper])
        } else {
            json!([inner_lower, upper])
        };
        if fixed {
            route["coordinate"] = json!("p");
            route["family"]["coordinate"] = json!([far_lower, far_upper]);
            for extremum in ["lower", "upper"] {
                route["attainment"][extremum]["coordinate"] = json!(inner_lower);
                route["attainment"][extremum]["operand"] = json!(inner_lower);
            }
        } else {
            let (low_witness, high_witness) = if index == 0 {
                ("-1".to_owned(), inner_upper.clone())
            } else {
                (inner_lower.clone(), "2".to_owned())
            };
            for field in ["coordinate", "operand"] {
                route["attainment"]["lower"][field] = json!(low_witness);
                route["attainment"]["upper"][field] = json!(high_witness);
            }
        }
    }
    for (index, route) in value["entries"][0]["outcome"]["nominal"]["routes"]
        .as_array_mut()
        .expect("nominal routes")
        .iter_mut()
        .enumerate()
    {
        route["interval"] = if index == 0 {
            json!([far_lower, if fixed { "0" } else { "3/2" }])
        } else {
            json!([if fixed { "0" } else { "1/2" }, far_upper])
        };
        if fixed {
            route["coordinate"] = json!("p");
            route["family"]["coordinate"] = json!([far_lower, far_upper]);
        }
    }
    value
}

/// Build reduced, near-sized rational spellings at the literal limit.
/// # Panics
/// Panics only if the fixed Fibonacci construction fails or changes length.
fn non_dyadic_literals(full_positive: bool, wide: bool) -> (String, String, String, String) {
    let mut budget = budget(50_000_000_000);
    let mut previous = nrz_cas::Rational::zero();
    let mut current = nrz_cas::Rational::from_ratio(1, 1, &mut budget).expect("one");
    for _ in 0..if wide { 4569 } else { 2285 } {
        let next = previous.add(&current, &mut budget).expect("Fibonacci sum");
        previous = current;
        current = next;
    }
    let denominator = previous.exact_string(&mut budget).expect("denominator");
    let numerator = current.exact_string(&mut budget).expect("numerator");
    let three = nrz_cas::Rational::from_ratio(3, 1, &mut budget).expect("three");
    let eleven = nrz_cas::Rational::from_ratio(11, 1, &mut budget).expect("eleven");
    let wide_numerator = current
        .mul(&three, &mut budget)
        .expect("wide numerator")
        .exact_string(&mut budget)
        .expect("wide spelling");
    let positive_numerator = current
        .mul(&eleven, &mut budget)
        .expect("positive numerator")
        .exact_string(&mut budget)
        .expect("positive spelling");
    let next = previous
        .add(&current, &mut budget)
        .expect("next Fibonacci number");
    let after_next = current
        .add(&next, &mut budget)
        .expect("following Fibonacci number");
    let following = next
        .add(&after_next, &mut budget)
        .expect("final Fibonacci number");
    let inner_positive_numerator = after_next
        .exact_string(&mut budget)
        .expect("inner numerator");
    let inner_positive_denominator = following
        .exact_string(&mut budget)
        .expect("inner denominator");
    let far_lower = format!("-{wide_numerator}/{denominator}");
    let far_upper = if full_positive {
        format!("{positive_numerator}/{denominator}")
    } else {
        format!("{wide_numerator}/{denominator}")
    };
    let inner_lower = format!("-{denominator}/{numerator}");
    let inner_upper = if full_positive {
        format!("{inner_positive_numerator}/{inner_positive_denominator}")
    } else {
        format!("{numerator}/{denominator}")
    };
    let length = if wide { 1913 } else { 958 };
    assert_eq!(far_lower.len(), length);
    assert!(far_upper.len() <= length);
    assert!(inner_lower.len() <= length);
    assert!(inner_upper.len() <= length);

    (far_lower, far_upper, inner_lower, inner_upper)
}

/// A Reciprocal row keeps long, coprime free route bounds beside exact extrema.
fn reciprocal_non_dyadic_enclosure(fixed: bool) -> Value {
    let (far_lower, far_upper, inner_lower, _) = non_dyadic_literals(true, true);
    let mut value = if fixed {
        fixed_reciprocal_fixture()
    } else {
        reciprocal_fixture(false)
    };
    let row = &mut value["entries"][0];
    if fixed {
        row["original"]["coordinate"]["total"] = json!([far_lower, far_upper]);
        row["original"]["coordinate"]["nominal"] = json!([far_lower, far_upper]);
    }
    for (index, route) in row["outcome"]["range"]["routes"]
        .as_array_mut()
        .expect("routes")
        .iter_mut()
        .enumerate()
    {
        route["enclosure"] = json!([far_lower, far_upper]);
        route["infimum"] = if index == 0 {
            json!([far_lower, if fixed { "0" } else { "-1" }])
        } else {
            json!([
                if fixed { "0" } else { "-1" },
                if fixed { "0" } else { "-1" }
            ])
        };
        route["supremum"] = if index == 1 {
            json!([if fixed { "0" } else { "-1/4" }, far_upper])
        } else {
            json!([
                if fixed { "0" } else { "-1/4" },
                if fixed { "0" } else { "-1/4" }
            ])
        };
        if fixed {
            route["family"]["coordinate"] = json!([far_lower, far_upper]);
            for end in ["lower", "upper"] {
                route["attainment"][end]["coordinate"] = json!(inner_lower);
            }
        }
    }
    for (index, route) in row["outcome"]["nominal"]["routes"]
        .as_array_mut()
        .expect("routes")
        .iter_mut()
        .enumerate()
    {
        route["interval"] = if index == 0 {
            json!([far_lower, if fixed { "0" } else { "-16/49" }])
        } else {
            json!([if fixed { "0" } else { "-16/25" }, far_upper])
        };
        if fixed {
            route["family"]["coordinate"] = json!([far_lower, far_upper]);
        }
    }
    value
}

/// Extended literal allowance measures free fields for both admitted laws and roles.
/// # Panics
/// Panics only if a maximal free-field record is no longer admitted.
/// ´claim:docgen:derivative-golden-member-long-free-fields´
/// ´test:unit:derivative-golden-member-long-free-fields´
#[test]
fn derivative_golden_member_long_free_fields() {
    for (name, value, expected_work) in [
        (
            "square coordinate",
            non_dyadic_enclosure_with_size(false, true, true),
            859_819_153,
        ),
        (
            "square fixed",
            non_dyadic_enclosure_with_size(true, true, true),
            1_595_238_959,
        ),
        (
            "reciprocal coordinate",
            reciprocal_non_dyadic_enclosure(false),
            465_551_910,
        ),
        (
            "reciprocal fixed",
            reciprocal_non_dyadic_enclosure(true),
            1_348_652_848,
        ),
    ] {
        let bytes = serde_json::to_vec(&value).expect("closed encoding");
        let mut ledger = Budget::new(CasLimits {
            work: 100_000_000_000,
            literal_bytes: 1913,
            component_bits: 4196,
            integer_exponent: 1074,
            ..CasLimits::default()
        })
        .expect("finite profile");
        let result = read(bytes.as_slice(), Limits::default(), &mut ledger);
        assert!(result.is_ok(), "{name}: {:?}", result.err());
        assert_eq!(ledger.usage().work, expected_work, "{name}");
        for work in [expected_work, expected_work - 1] {
            let mut boundary = Budget::new(CasLimits {
                work,
                literal_bytes: 1913,
                component_bits: 4196,
                integer_exponent: 1074,
                ..CasLimits::default()
            })
            .expect("finite boundary");
            assert_eq!(
                read(bytes.as_slice(), Limits::default(), &mut boundary).is_ok(),
                work == expected_work,
                "{name} work={work}"
            );
        }
        assert!(super::super::derivative::validate_profiled(&value, Limits::default()).is_ok());
    }
}

/// Combine the wide represented input with high-step, coprime non-dyadic route evidence.
/// # Panics
/// Panics only if the fixed arithmetic construction or closed row shape changes.
#[expect(
    clippy::too_many_lines,
    reason = "the two route intersections and their distinct witnesses form one synthetic row"
)]
fn combined_wide_enclosure(fixed: bool) -> Value {
    let mut budget = budget(50_000_000_000);
    let witness_scale = nrz_cas::Rational::parse(&format!("1{}", "0".repeat(324)), &mut budget)
        .expect("witness scale");
    let mut previous = nrz_cas::Rational::zero();
    let mut current = nrz_cas::Rational::one();
    for _ in 0..360 {
        let next = previous.add(&current, &mut budget).expect("Fibonacci sum");
        previous = current;
        current = next;
    }
    let offsets: [_; 8] = std::array::from_fn(|_| {
        let denominator = witness_scale
            .mul(&current, &mut budget)
            .expect("scaled Fibonacci")
            .add(&previous, &mut budget)
            .expect("coprime denominator");
        let offset = current
            .div(&denominator, &mut budget)
            .expect("small offset");
        let next = previous.add(&current, &mut budget).expect("next Fibonacci");
        previous = current.clone();
        current = next;
        offset
    });
    for _ in 368..1920 {
        let next = previous
            .add(&current, &mut budget)
            .expect("wide Fibonacci sum");
        previous = current;
        current = next;
    }
    let wide_offset = current
        .div(&previous, &mut budget)
        .expect("coprime wide offset");
    let left = nrz_cas::Rational::parse(&format!("1{}", "0".repeat(154)), &mut budget)
        .expect("left magnitude");
    let right = nrz_cas::Rational::parse(&format!("9{}", "0".repeat(154)), &mut budget)
        .expect("right magnitude");
    let far_lower = left
        .negated(&mut budget)
        .expect("negative magnitude")
        .sub(&wide_offset, &mut budget)
        .expect("outer lower")
        .exact_string(&mut budget)
        .expect("outer lower spelling");
    let far_upper = right
        .add(&wide_offset, &mut budget)
        .expect("outer upper")
        .exact_string(&mut budget)
        .expect("outer upper spelling");
    assert_eq!(far_lower.len(), 958);
    assert_eq!(far_upper.len(), 958);
    let center =
        super::super::derivative::bits("0x5fefffffffffffff", false, &mut budget, "$center")
            .expect("wide center");
    let witnesses = std::array::from_fn::<_, 8, _>(|index| {
        let offset = &offsets[index];
        center
            .add(offset, &mut budget)
            .expect("witness")
            .exact_string(&mut budget)
            .expect("witness spelling")
    });
    for witness in &witnesses {
        assert!(witness.len() <= 958, "witness length {}", witness.len());
    }
    let two = nrz_cas::Rational::from_ratio(2, 1, &mut budget).expect("two");
    let derivative_at = |witness: &str, budget: &mut Budget| {
        two.mul(
            &nrz_cas::Rational::parse(witness, budget).expect("witness rational"),
            budget,
        )
        .expect("witness derivative")
        .exact_string(budget)
        .expect("derivative spelling")
    };
    let mut value = wide_enclosure(false, fixed, false);
    let range = &value["entries"][0]["outcome"]["range"]["golden"];
    let lower = range["infimum"][0]
        .as_str()
        .expect("lower golden")
        .to_owned();
    let upper = range["supremum"][0]
        .as_str()
        .expect("upper golden")
        .to_owned();
    let nominal = &value["entries"][0]["outcome"]["nominal"]["golden"];
    let nominal_lower = nominal[0].as_str().expect("nominal lower").to_owned();
    let nominal_upper = nominal[1].as_str().expect("nominal upper").to_owned();
    let input = &value["entries"][0]["original"]["operand"]["total"];
    let input_lower = input[0].as_str().expect("input lower").to_owned();
    let input_upper = input[1].as_str().expect("input upper").to_owned();
    if fixed {
        value["entries"][0]["original"]["coordinate"]["total"] = json!([far_lower, far_upper]);
        value["entries"][0]["original"]["coordinate"]["nominal"] = json!([far_lower, far_upper]);
    }
    for (index, route) in value["entries"][0]["outcome"]["range"]["routes"]
        .as_array_mut()
        .expect("range routes")
        .iter_mut()
        .enumerate()
    {
        route["enclosure"] = json!([far_lower, far_upper]);
        if fixed {
            if index == 0 {
                route["infimum"] = json!([far_lower, lower]);
            } else {
                route["supremum"] = json!([upper, far_upper]);
            }
            route["family"]["coordinate"] = json!([far_lower, far_upper]);
            route["attainment"]["lower"]["coordinate"] = json!(witnesses[index * 4]);
            route["attainment"]["lower"]["operand"] = json!(witnesses[index * 4 + 1]);
            route["attainment"]["upper"]["coordinate"] = json!(witnesses[index * 4 + 2]);
            route["attainment"]["upper"]["operand"] = json!(witnesses[index * 4 + 3]);
        } else if index == 0 {
            route["infimum"] = json!([lower, lower]);
            route["supremum"] = json!([derivative_at(&witnesses[4], &mut budget), far_upper]);
            route["attainment"]["lower"]["coordinate"] = json!(input_lower);
            route["attainment"]["lower"]["operand"] = json!(input_lower);
            route["attainment"]["upper"]["coordinate"] = json!(witnesses[4]);
            route["attainment"]["upper"]["operand"] = json!(witnesses[4]);
        } else {
            route["infimum"] = json!([far_lower, derivative_at(&witnesses[3], &mut budget)]);
            route["supremum"] = json!([upper, upper]);
            route["attainment"]["lower"]["coordinate"] = json!(witnesses[3]);
            route["attainment"]["lower"]["operand"] = json!(witnesses[3]);
            route["attainment"]["upper"]["coordinate"] = json!(input_upper);
            route["attainment"]["upper"]["operand"] = json!(input_upper);
        }
    }
    for (index, route) in value["entries"][0]["outcome"]["nominal"]["routes"]
        .as_array_mut()
        .expect("nominal routes")
        .iter_mut()
        .enumerate()
    {
        route["interval"] = if index == 0 {
            json!([far_lower, nominal_upper])
        } else {
            json!([nominal_lower, far_upper])
        };
        if fixed {
            route["family"]["coordinate"] = json!([far_lower, far_upper]);
        }
    }
    value
}

/// Keep route witnesses consistent with the independently constructed intervals.
/// # Panics
/// Panics only if the fixed fixture lacks its expected route arrays.
fn populate_wide_routes(
    value: &mut Value,
    total: &[String; 2],
    nominal: &[String; 2],
    range: &[String; 2],
    nominal_range: &[String; 2],
    fixed: bool,
) {
    for route in value["entries"][0]["outcome"]["range"]["routes"]
        .as_array_mut()
        .expect("range routes")
    {
        route["family"]["operand"] = json!(total);
        route["enclosure"] = json!(range);
        route["infimum"] = json!([range[0].clone(), range[0].clone()]);
        route["supremum"] = json!([range[1].clone(), range[1].clone()]);
        route["attainment"]["lower"]["operand"] = json!(total[0]);
        route["attainment"]["upper"]["operand"] = json!(total[1]);
        if fixed {
            route["coordinate"] = json!("p");
            route["family"]["coordinate"] = json!(["0", "0"]);
            route["attainment"]["lower"]["coordinate"] = json!("0");
            route["attainment"]["upper"]["coordinate"] = json!("0");
        } else {
            route["family"]["coordinate"] = json!(total);
            route["attainment"]["lower"]["coordinate"] = json!(total[0]);
            route["attainment"]["upper"]["coordinate"] = json!(total[1]);
        }
    }
    for route in value["entries"][0]["outcome"]["nominal"]["routes"]
        .as_array_mut()
        .expect("nominal routes")
    {
        route["family"]["operand"] = json!(nominal);
        route["interval"] = json!(nominal_range);
        if fixed {
            route["coordinate"] = json!("p");
            route["family"]["coordinate"] = json!(["0", "0"]);
        } else {
            route["family"]["coordinate"] = json!(nominal);
        }
    }
}
