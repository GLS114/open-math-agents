import OMAStatements.S_oeis_a001581

open OMA.S_oeis_a001581 PowerSeries

private theorem position {i x : ℕ}
    (at_bound : i + 2 ≤ (losingUpTo x).length)
    (before : ∀ m < x, (losingUpTo m).length < i + 2) : a i = x := by
  have actual := Nat.sInf_mem (s := {m : ℕ | i + 2 ≤ (losingUpTo m).length}) ⟨x, at_bound⟩
  refine le_antisymm (Nat.sInf_le at_bound) ?_
  by_contra! smaller
  exact (not_lt_of_ge actual) (before _ smaller)
/-! Taking coefficient 27 of the cross-multiplied identity reads only four
coefficients of the Fibonacci Nim series. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001581.main) := by
  intro proposed
  have denominator (S z : PowerSeries ℤ) :
      S * ((z^6 + z^5 + z^4 + z^3 + z^2 + z + 1) * (z-1)^2) =
        S - S*z^1 - S*z^7 + S*z^8 := by ring
  have numerator (z : PowerSeries ℤ) :
      2*(1+z)*(3*z^5+2*z^3+z^2+z+2) =
        C 4 + C 6*z^1 + C 4*z^2 + C 6*z^3 + C 4*z^4 + C 6*z^5 + C 6*z^6 := by
    norm_num
    ring
  rw [denominator, numerator] at proposed
  have equality := congrArg (coeff 27) proposed
  have a19 : a 19 = 102 := position (by decide +kernel) (by decide +kernel)
  have a20 : a 20 = 108 := position (by decide +kernel) (by decide +kernel)
  have a26 : a 26 = 138 := position (by decide +kernel) (by decide +kernel)
  have a27 : a 27 = 150 := position (by decide +kernel) (by decide +kernel)
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C, series, coeff_mk] at equality
  norm_num [a19, a20, a26, a27] at equality
