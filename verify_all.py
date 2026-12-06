"""Replay the finite checks in a single process using only the standard library."""

import argparse
import hashlib
import json
from pathlib import Path
import platform
import resource
import sys
import time

# Isolated mode omits the script directory from the import path.
sys.path.insert(0, str(Path(__file__).resolve().parent))
import core_examples as examples
import fan_core as fan
from shore_examples import check_examples, sharp_palette


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--full-n8",
        action="store_true",
        help="also enumerate all labeled inputs of orders seven and eight",
    )
    args = parser.parse_args()
    start = time.perf_counter()
    result = dict(
        bipartite=examples.test_subcubic(),
        pseudoforest=examples.test_odd(),
        separation=[examples.separation_family(t) for t in (1, 2)],
        four_chromatic=[examples.four_chromatic_pseudoforest(t) for t in (2, 4, 8)],
        weak_extension=examples.test_weak(),
        quartic=examples.test_four_barrier(),
        sharp_vertex_palettes=[sharp_palette(m) for m in range(2, 33)],
        fan_equality=examples.fan_equality_cases(),
        tripartite=check_examples(),
        cores=fan.collect(),
        degree_eight=fan.check_eight(),
        mixed=fan.mixed_bouquet_check(),
        sylvester=fan.sylvester_certificate(7),
        repair=fan.repair_audit(),
        w6=fan.w6_check(),
        two_matchings=fan.w6_lemma_checks(),
        zero_coefficient=fan.zero_coefficient(),
        weak_four=fan.weak_four_check(),
        grafted_blocks=fan.grafted_blocks_check(),
        bridge_matching=fan.bridge_matching_check(),
        tight_seven=fan.tight_seven_group(),
        signed={
            name: fan.signed_factorizations(*fan.named_graph(name))
            for name in ("K44", "K222", "Petersen-plus-matching")
        },
    )
    assert result["sylvester"] and result["degree_eight"]["big"]
    assert sum(result["w6"]["counts"].values()) == 5965
    assert (
        result["w6"]["cases_sha256"]
        == "03ab293fcbe12f9701021afa7f1cf8ee1c0ae0d549ed0d81f618bfacf9523ed8"
    )
    assert (
        result["w6"]["witnesses_sha256"]
        == "166fb72f9cc23f2c43e3abc0bd925f3ba8e6ff225b582d38175c07324d519ab3"
    )
    if args.full_n8:
        extended = fan.w6_exhaustive_large()
        assert extended["inputs"] == {7: 58758, 8: 1061602}
        assert (
            extended["cases_sha256"]
            == "5b5e7c17df27132de8965f5765640ae7b70201cd2e62372c14fbc255e875d363"
        )
        assert (
            extended["words_sha256"]
            == "d14267efec55f8bc4ecb1e2dfa6703376d38311c754035fa44d4368d16504349"
        )
        result["census"] = extended
    digest = hashlib.sha256(
        json.dumps(result, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (
        1048576 if sys.platform == "darwin" else 1024
    )
    assert rss < (200 if args.full_n8 else 150)
    print(
        json.dumps(
            dict(
                checks=result,
                result_sha256=digest,
                python=platform.python_version(),
                elapsed_seconds=time.perf_counter() - start,
                peak_rss_mib=rss,
            ),
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
