"""Run all reproducible ECC experiments with assertions enabled."""

import assault1_semaev_koblitz
import assault2_zhang_4d
import assault3_weakening_ecc


def main():
    assault1_semaev_koblitz.main()
    assault2_zhang_4d.main()
    assault3_weakening_ecc.main()
    print("\nALL ECC EXPERIMENTS PASSED.")


if __name__ == "__main__":
    main()
