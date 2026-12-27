/-!
# Rank and dimension deductions for A062694

The geometric interpretation of s, r and h and the arithmetic estimates
are inputs proved in the accompanying mathematical argument.
-/

namespace A062694

theorem selmer_gate {r h s : Nat} (hr : r = 3) (hh : 0 < h) (hd : s = r + h) :
    4 ≤ s := by
  omega

theorem entry_cert {r h s : Nat} (hlo : 3 ≤ r) (hhi : r ≤ 3)
    (hd : s = r + h) (hs : 4 ≤ s) : r = 3 ∧ 0 < h := by
  omega

theorem listed {r h s k : Nat} (hd : s = r + h) (hlo : 3 ≤ r)
    (hs : s = 5) (hk : k = 2) (hrad : r + k ≤ s) :
    r = 3 ∧ h = 2 := by
  omega

theorem excluded {r h₂ s : Nat} (h : r < 3 ∨ 3 < r ∨ s < 4)
    (hd : s = r + h₂) : ¬ (r = 3 ∧ 0 < h₂) := by
  omega

theorem pairing_exclusions {r h s k : Nat} (hd : s = r + h)
    (hrad : r + k ≤ s)
    (cases : (s = 4 ∧ k = 2) ∨ (s = 5 ∧ k = 4) ∨ (s = 6 ∧ k = 4)) :
    ¬ (r = 3 ∧ 0 < h) := by
  exact excluded (by omega) hd

theorem dual_exclusion {r d k : Nat} (dim : d ≤ 5) (nonzero : 2 ≤ k)
    (hrad : r + 1 + k ≤ d) : r ≤ 2 := by
  omega

theorem interval_totals :
    72864 + 129332 + 72576 + 18909 = 293681 ∧
    2892 + 121 + 1 = 3014 ∧ 293681 + 3014 = 296695 ∧
    296695 + 191352 = 488047 ∧
    1031 + 91 + 1 + 27 + 7 + 2 = 1159 ∧
    1827 + 1159 + 28 = 3014 := by
  decide

theorem odd_twist_data :
    390133 = 17 * 53 * 433 ∧ 390133 % 8 = 5 ∧
    32 * 390133^2 = 4870520246048 ∧
    100^2 < 4870520246048 ∧ 4870520246048 < 2400000^2 := by
  decide

theorem even_twist_data :
    410822 = 2 * (17 * 43 * 281) ∧ 410822 % 8 = 6 ∧
    410822 = 2 * 205411 ∧ 205411 % 4 = 3 ∧
    64 * 205411^2 = 2700395450944 ∧
    100^2 < 2700395450944 ∧ 2700395450944 < 2400000^2 := by
  decide

theorem analytic_cutoff :
    400000 * 20 = 8000000 ∧ 4 * 800000 * 2^20 < 5^20 := by
  decide

theorem floor_term_lower_bound (a : Int) {m : Int} (hm : 0 < m) :
    (100000000 * a / m) * m ≤ 100000000 * a := by
  exact Int.ediv_mul_le _ (Int.ne_of_gt hm)

#print axioms selmer_gate
#print axioms entry_cert
#print axioms listed
#print axioms excluded
#print axioms pairing_exclusions
#print axioms dual_exclusion
#print axioms interval_totals
#print axioms odd_twist_data
#print axioms even_twist_data
#print axioms analytic_cutoff
#print axioms floor_term_lower_bound

end A062694
