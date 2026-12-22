"""Run all Target 1-3 PQC / ATG / Semaev reproducible experiments with assertions enabled."""

import target1_isogeny_blind_kummer_quat
import target2_minrank_uov_mayo_atg
import target3_semaev_symmetrized_orbits


def main():
    target1_isogeny_blind_kummer_quat.main()
    target2_minrank_uov_mayo_atg.main()
    target3_semaev_symmetrized_orbits.main()
    print("\nALL 3 PQC-ATG TARGET EXPERIMENTS PASSED.")


if __name__ == "__main__":
    main()
