import Book.Exact
namespace Book.Iso
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def lineTest (flag lo hi l D a v : ℕ) :=
  every lo hi fun t => decide ((flag = 0 ∧ 39 ≤ t ∧ t ≤ 61) ∨
    (D*t+a ≤ 60*proj 3 t+20000 ∧
      (l*t ≤ (l-1)*hi → D*t+v ≤ 60*proj 3 t+20000)))

theorem floor3 : every 33 297 (fun t => decide (32 ≤ proj 3 t)) = true := by decide +kernel
theorem gap4 : every 289 293 (fun m => every 39 61 fun t =>
    decide (m ≤ proj 3 t + proj 4 (m-t))) = true := by decide +kernel

theorem cert0_2_145 : lineTest 0 61 228 2 19 21664 21664 = true := by decide +kernel
theorem cert0_3_97 : lineTest 0 95 97 3 38 20192 39000 = true := by decide +kernel
theorem cert0_3_98 : lineTest 0 93 98 3 30 20960 39000 = true := by decide +kernel
theorem cert0_3_99 : lineTest 0 87 101 3 17 22200 39000 = true := by decide +kernel
theorem cert0_3_102 : lineTest 0 45 122 3 28 21080 21088 = true := by decide +kernel
theorem cert0_3_123 : lineTest 0 33 196 3 23 21152 21152 = true := by decide +kernel
theorem cert0_4_73 : lineTest 0 43 82 4 30 20960 39000 = true := by decide +kernel
theorem cert0_4_83 : lineTest 0 33 95 4 32 20800 20828 = true := by decide +kernel
theorem cert0_4_96 : lineTest 0 33 164 4 26 21044 21044 = true := by decide +kernel
theorem cert0_5_58 : lineTest 0 33 71 5 50 19680 20180 = true := by decide +kernel
theorem cert0_5_72 : lineTest 0 33 118 5 30 20900 20900 = true := by decide +kernel
theorem cert0_5_119 : lineTest 0 33 132 5 30 20750 20900 = true := by decide +kernel
theorem cert0_6_49 : lineTest 0 33 61 6 36 20684 20684 = true := by decide +kernel
theorem cert0_6_62 : lineTest 0 33 100 6 30 20900 20900 = true := by decide +kernel
theorem cert0_7_42 : lineTest 0 33 68 7 30 20900 20900 = true := by decide +kernel
theorem cert1_2_147 : lineTest 1 62 232 2 19 21664 21664 = true := by decide +kernel
theorem cert1_3_98 : lineTest 1 72 111 3 36 20300 20612 = true := by decide +kernel
theorem cert1_3_112 : lineTest 1 33 173 3 27 21008 21008 = true := by decide +kernel
theorem cert1_3_174 : lineTest 1 33 200 3 30 20300 20750 = true := by decide +kernel
theorem cert1_4_74 : lineTest 1 45 83 4 67 18000 18726 = true := by decide +kernel
theorem cert1_4_84 : lineTest 1 33 95 4 32 20800 20828 = true := by decide +kernel
theorem cert1_4_96 : lineTest 1 33 168 4 27 21008 21008 = true := by decide +kernel
theorem cert1_5_59 : lineTest 1 33 69 5 52 19552 19892 = true := by decide +kernel
theorem cert1_5_70 : lineTest 1 33 95 5 32 20800 20828 = true := by decide +kernel
theorem cert1_5_96 : lineTest 1 33 136 5 30 20750 20900 = true := by decide +kernel
theorem cert1_6_49 : lineTest 1 33 57 6 38 20576 20612 = true := by decide +kernel
theorem cert1_6_58 : lineTest 1 33 104 6 30 20900 20900 = true := by decide +kernel
theorem cert1_7_42 : lineTest 1 33 72 7 32 20828 20828 = true := by decide +kernel
theorem cert1_8_37 : lineTest 1 33 40 8 30 20900 20930 = true := by decide +kernel
end Book.Iso
