"""Run all reproducible ECC experiments with assertions enabled."""

import assault1_semaev_koblitz
import assault2_zhang_4d
import assault3_weakening_ecc
import exp2_analytic_prony_probe
import exp3_cm_2d_blind_recovery
import exp4_cm_stage1_barriers


def main():
    assault1_semaev_koblitz.main()
    assault2_zhang_4d.main()
    assault3_weakening_ecc.main()
    exp2_analytic_prony_probe.main()
    exp3_cm_2d_blind_recovery.main()
    exp4_cm_stage1_barriers.main()
    print("\nALL 6 ECC EXPERIMENTS PASSED.")


if __name__ == "__main__":
    main()
