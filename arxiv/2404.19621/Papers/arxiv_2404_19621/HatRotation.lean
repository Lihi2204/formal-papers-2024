module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiying Dong, "Fibonacci and Lucas
   Sequences in Aperiodic Monotile Supertiles", arXiv:2404.19621,
   https://arxiv.org/abs/2404.19621. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19621.Defs
public import Papers.arxiv_2404_19621.HiddenSequence
public import Papers.arxiv_2404_19621.SupertileRecurrence

import Mathlib.Tactic.FinCases

/-!
# Hat Supertile Coordinates, Rotations, and Asymptotic Limits

Closed-form Fibonacci/Lucas and Binet expressions for the hat monotile supervectors and rotation
angles, step-angle formulas involving the hidden integer sequence `Gₙ`, Proposition 2 for the hat
supertiles, and the scaling/rotational limits in Shiying Dong, *Fibonacci and Lucas Sequences in
Aperiodic Monotile Supertiles* (`arXiv:2404.19621`).

## Main declarations

* `hatSupercomplex_eq_fib_lucas`, `hatSupercomplex_eq_binet`, `hatSupervec_eq_fib_lucas`:
  closed-form Fibonacci/Lucas and Binet representations of `hatSupercomplex n` and `hatSupervec n`.
* `hatAngle_eq_arctan_fib_div_lucas`, `hatAngle_eq_arctan_goldenRatio`: exact rotation angle
  `θₙ` measured clockwise from `V₀`.
* `tendsto_hatAngle_arccot`, `tendsto_hatAngle_arcsin`: total rotation limit
  `arccot √15 = arcsin (1 / 4)`.
* `hatAngle_succ_sub`, `hatAngle_sub_prev`, `hat_supertile_proposition`: step-angle formula
  `θₙ - θ_{n-1} = arccot (Gₙ √3)` and the full hat-tile proposition.
* `hatSupervec_norm_sq`, `hatSupervec_norm`, `tendsto_hatSupervec_norm_ratio`,
  `tan_hatAngle_succ_sub`, `tendsto_hat_tan_step_angle_ratio`: Euclidean norm and asymptotic limits
  `‖V_{n+1}‖ / ‖Vₙ‖ → φ^2` and `tan(α_{n+1}) / tan(αₙ) → φ^{-4}`.

## Source correspondence

* `rotatinghat.tex`: Sections *A Hidden Sequence* (`eqn:3`,
  `eqn:theta`, `eqn:5`, Proposition 2) and *Conclusions* (hat tile scaling and angle-tangent
  limits).
-/

namespace Papers.arxiv_2404_19621

public section

/-! ### Closed-form Fibonacci, Lucas, and Binet formulas for hat supervectors -/

/-- Closed-form expression `vₙ = F_{2n} + √3 L_{2n} i` for the complex hat supervector. -/
theorem hatSupercomplex_eq_fib_lucas (n : ℕ) :
    hatSupercomplex n =
      (Nat.fib (2 * n) : ℂ) + (Real.sqrt 3 * Nat.lucas (2 * n) : ℝ) * Complex.I := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [hatSupercomplex_def, superComplex_eq_supervec, ← hatSupervec_def, hatSupervec_zero]
    simp; ring
  | one =>
    rw [hatSupercomplex_def, superComplex_eq_supervec, ← hatSupervec_def, hatSupervec_one]
    simp; ring
  | more k ih0 ih1 =>
    cases k with
    | zero =>
      rw [hatSupercomplex_def, superComplex_eq_supervec, ← hatSupervec_def, hatSupervec_two]
      norm_num [Nat.fib_add_two, Nat.lucas_add_two]; ring
    | succ m =>
      rw [show m + 1 + 2 = m + 3 by omega, hatSupercomplex_add_three]
      rw [show m + 2 = m + 1 + 1 by omega] at ih1 ⊢
      rw [ih1, ih0]
      have hfib := fib_two_mul_cast_recurrence (R := ℂ) (m + 1)
      have hluc := lucas_two_mul_cast_recurrence (R := ℝ) (m + 1)
      rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at hfib hluc
      rw [hfib, hluc]
      push_cast
      ring

/-- Complex Binet formula for the hat supervector `vₙ`. -/
theorem hatSupercomplex_eq_binet (n : ℕ) :
    hatSupercomplex n =
      (1 / Real.sqrt 5 + Real.sqrt 3 * Complex.I) * (Real.goldenRatio : ℂ) ^ (2 * n) +
        (-(1 / Real.sqrt 5) + Real.sqrt 3 * Complex.I) *
          (Real.goldenRatio : ℂ) ^ (-(2 * n : ℤ)) := by
  rw [hatSupercomplex_eq_fib_lucas, binet_hat_complex_eq]

/-- Closed-form planar hat supervector `Vₙ = (F_{2n}, √3 L_{2n})`. -/
theorem hatSupervec_eq_fib_lucas (n : ℕ) :
    hatSupervec n = !₂[(Nat.fib (2 * n) : ℝ), Real.sqrt 3 * Nat.lucas (2 * n)] := by
  ext i
  fin_cases i
  · simp [hatSupercomplex_eq_fib_lucas]
  · simp [hatSupercomplex_eq_fib_lucas]

/-! ### Hat rotation angles, total rotation limit, and step-angle formula -/

/-- Clockwise rotation angle `θₙ = arctan (F_{2n} / (√3 L_{2n}))` of `Vₙ` from `V₀`. -/
theorem hatAngle_eq_arctan_fib_div_lucas (n : ℕ) :
    hatAngle n = Real.arctan ((Nat.fib (2 * n) : ℝ) / (Real.sqrt 3 * Nat.lucas (2 * n))) := by
  rw [hatAngle_def, superAngle_def, ← hatSupervec_def, hatSupervec_eq_fib_lucas]
  simp

/-- Golden-ratio closed form for the clockwise rotation angle `θₙ` of `Vₙ`. -/
theorem hatAngle_eq_arctan_goldenRatio (n : ℕ) :
    hatAngle n =
      Real.arctan
        ((Real.goldenRatio ^ (2 * n) - Real.goldenRatio ^ (-(2 * n : ℤ))) /
          (Real.sqrt 15 * (Real.goldenRatio ^ (2 * n) + Real.goldenRatio ^ (-(2 * n : ℤ))))) := by
  rw [hatAngle_eq_arctan_fib_div_lucas, goldenRatio_angle_ratio_eq]

/-- Total rotation limit `θₙ → arccot (√15)` as `n → ∞`. -/
theorem tendsto_hatAngle_arccot :
    Filter.Tendsto hatAngle Filter.atTop (nhds (arccot (Real.sqrt 15))) := by
  refine tendsto_arctan_fib_div_sqrt_three_lucas.congr fun n ↦ ?_
  exact (hatAngle_eq_arctan_fib_div_lucas n).symm

/-- Total rotation limit `θₙ → arcsin (1 / 4)` as `n → ∞`. -/
theorem tendsto_hatAngle_arcsin :
    Filter.Tendsto hatAngle Filter.atTop (nhds (Real.arcsin (1 / 4))) := by
  rw [← arccot_sqrt_fifteen_eq_arcsin]
  exact tendsto_hatAngle_arccot

/-- Incremental rotation angle `θ_{n+1} - θₙ = arccot (√3 G_{n+1})` for all `n : ℕ`. -/
theorem hatAngle_succ_sub (n : ℕ) :
    hatAngle (n + 1) - hatAngle n = arccot (Real.sqrt 3 * hiddenSeq (n + 1)) := by
  rw [hatAngle_eq_arctan_fib_div_lucas, hatAngle_eq_arctan_fib_div_lucas,
    arctan_fib_div_sqrt_three_lucas_sub]

/-- Incremental rotation angle `θₙ - θ_{n-1} = arccot (√3 Gₙ)` for all `n ≥ 1`. -/
theorem hatAngle_sub_prev {n : ℕ} (hn : 1 ≤ n) :
    hatAngle n - hatAngle (n - 1) = arccot (Real.sqrt 3 * hiddenSeq n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using hatAngle_succ_sub k

/-- Hat monotile supertile proposition: for every `n`, `Vₙ = (F_{2n}, √3 L_{2n})`, and for
every `n ≥ 1`, the generation-`n` supertile rotates from the previous generation by
`arccot (Gₙ √3)`. -/
theorem hat_supertile_proposition :
    (∀ n : ℕ, hatSupervec n = !₂[(Nat.fib (2 * n) : ℝ), Real.sqrt 3 * Nat.lucas (2 * n)]) ∧
      (∀ {n : ℕ}, 1 ≤ n → hatAngle n - hatAngle (n - 1) = arccot (hiddenSeq n * Real.sqrt 3)) :=
  ⟨hatSupervec_eq_fib_lucas, fun {_} hn ↦ by rw [hatAngle_sub_prev hn, mul_comm]⟩

/-! ### Hat supervector norm and asymptotic scaling limits -/

/-- Squared Euclidean norm `‖Vₙ‖^2 = F_{2n}^2 + 3 L_{2n}^2` of the hat supervector. -/
theorem hatSupervec_norm_sq (n : ℕ) :
    ‖hatSupervec n‖ ^ 2 = (Nat.fib (2 * n) : ℝ) ^ 2 + 3 * (Nat.lucas (2 * n) : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hatSupervec_eq_fib_lucas]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
    sq_abs]
  rw [mul_pow, Real.sq_sqrt (by norm_num)]

/-- Euclidean norm `‖Vₙ‖ = √(F_{2n}^2 + 3 L_{2n}^2)` of the hat supervector. -/
theorem hatSupervec_norm (n : ℕ) :
    ‖hatSupervec n‖ = Real.sqrt ((Nat.fib (2 * n) : ℝ) ^ 2 + 3 * (Nat.lucas (2 * n) : ℝ) ^ 2) := by
  rw [← hatSupervec_norm_sq n, Real.sqrt_sq (norm_nonneg _)]

private theorem tendsto_goldenRatio_neg_four_mul :
    Filter.Tendsto (fun n : ℕ ↦ Real.goldenRatio ^ (-(4 * n : ℤ))) Filter.atTop (nhds 0) := by
  have h2n : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ by omega⟩
  refine (tendsto_goldenRatio_neg_two_mul.comp h2n).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  congr 1
  push_cast
  ring

private theorem fib_div_goldenRatio_two_mul (n : ℕ) :
    (Nat.fib (2 * n) : ℝ) / Real.goldenRatio ^ (2 * n) =
      (1 - Real.goldenRatio ^ (-(4 * n : ℤ))) / Real.sqrt 5 := by
  rw [coe_fib_two_mul_eq_goldenRatio]
  have hpne : Real.goldenRatio ^ (2 * n) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have hpow :
      Real.goldenRatio ^ (-(2 * n : ℤ)) / Real.goldenRatio ^ (2 * n) =
        Real.goldenRatio ^ (-(4 * n : ℤ)) := by
    rw [← zpow_natCast Real.goldenRatio (2 * n), ← zpow_sub₀ Real.goldenRatio_ne_zero]
    congr 1
    omega
  rw [← hpow]
  field_simp [hpne]

private theorem lucas_div_goldenRatio_two_mul (n : ℕ) :
    (Nat.lucas (2 * n) : ℝ) / Real.goldenRatio ^ (2 * n) =
      1 + Real.goldenRatio ^ (-(4 * n : ℤ)) := by
  rw [coe_lucas_two_mul_eq_goldenRatio]
  have hpne : Real.goldenRatio ^ (2 * n) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have hpow :
      Real.goldenRatio ^ (-(2 * n : ℤ)) / Real.goldenRatio ^ (2 * n) =
        Real.goldenRatio ^ (-(4 * n : ℤ)) := by
    rw [← zpow_natCast Real.goldenRatio (2 * n), ← zpow_sub₀ Real.goldenRatio_ne_zero]
    congr 1
    omega
  rw [← hpow]
  field_simp [hpne]

/-- Asymptotic scaling limit `‖V_{n+1}‖ / ‖Vₙ‖ → φ^2` as `n → ∞`. -/
theorem tendsto_hatSupervec_norm_ratio :
    Filter.Tendsto (fun n : ℕ ↦ ‖hatSupervec (n + 1)‖ / ‖hatSupervec n‖)
      Filter.atTop (nhds (Real.goldenRatio ^ 2)) := by
  let g : ℕ → ℝ := fun n ↦ ‖hatSupervec n‖ / Real.goldenRatio ^ (2 * n)
  have hg_eq (n : ℕ) :
      g n =
        Real.sqrt
          (((1 - Real.goldenRatio ^ (-(4 * n : ℤ))) / Real.sqrt 5) ^ 2 +
            3 * (1 + Real.goldenRatio ^ (-(4 * n : ℤ))) ^ 2) := by
    have hpow_pos : 0 < Real.goldenRatio ^ (2 * n) := pow_pos Real.goldenRatio_pos _
    calc
      g n = Real.sqrt (‖hatSupervec n‖ ^ 2) / Real.sqrt ((Real.goldenRatio ^ (2 * n)) ^ 2) := by
        simp only [g, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hpow_pos.le]
      _ = Real.sqrt (‖hatSupervec n‖ ^ 2 / (Real.goldenRatio ^ (2 * n)) ^ 2) := by
        rw [← Real.sqrt_div (sq_nonneg _)]
      _ = Real.sqrt
          (((Nat.fib (2 * n) : ℝ) / Real.goldenRatio ^ (2 * n)) ^ 2 +
            3 * ((Nat.lucas (2 * n) : ℝ) / Real.goldenRatio ^ (2 * n)) ^ 2) := by
        rw [hatSupervec_norm_sq]
        congr 1
        ring
      _ = _ := by rw [fib_div_goldenRatio_two_mul, lucas_div_goldenRatio_two_mul]
  have hfib_lim :
      Filter.Tendsto (fun n : ℕ ↦ (1 - Real.goldenRatio ^ (-(4 * n : ℤ))) / Real.sqrt 5)
        Filter.atTop (nhds ((1 - 0) / Real.sqrt 5)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_goldenRatio_neg_four_mul).div_const
      (Real.sqrt 5)
  have hluc_lim :
      Filter.Tendsto (fun n : ℕ ↦ 1 + Real.goldenRatio ^ (-(4 * n : ℤ)))
        Filter.atTop (nhds (1 + 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_goldenRatio_neg_four_mul
  have hrad_lim :
      Filter.Tendsto
        (fun n : ℕ ↦
          ((1 - Real.goldenRatio ^ (-(4 * n : ℤ))) / Real.sqrt 5) ^ 2 +
            3 * (1 + Real.goldenRatio ^ (-(4 * n : ℤ))) ^ 2)
        Filter.atTop (nhds (((1 - 0) / Real.sqrt 5) ^ 2 + 3 * (1 + 0) ^ 2)) :=
    (hfib_lim.pow 2).add ((hluc_lim.pow 2).const_mul 3)
  let c : ℝ := Real.sqrt (((1 - 0) / Real.sqrt 5) ^ 2 + 3 * (1 + 0) ^ 2)
  have hc_pos : 0 < c := by
    refine Real.sqrt_pos.mpr ?_
    positivity
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds c) := by
    refine ((Real.continuous_sqrt.tendsto _).comp hrad_lim).congr fun n ↦ ?_
    exact (hg_eq n).symm
  have hg1_lim : Filter.Tendsto (fun n : ℕ ↦ g (n + 1)) Filter.atTop (nhds c) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hg_lim
  have hratio_lim :
      Filter.Tendsto (fun n : ℕ ↦ (g (n + 1) / g n) * Real.goldenRatio ^ 2)
        Filter.atTop (nhds ((c / c) * Real.goldenRatio ^ 2)) :=
    (hg1_lim.div hg_lim hc_pos.ne').mul_const (Real.goldenRatio ^ 2)
  rw [div_self hc_pos.ne', one_mul] at hratio_lim
  refine hratio_lim.congr fun n ↦ ?_
  have hp0 : Real.goldenRatio ^ (2 * n) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have hp1 : Real.goldenRatio ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  have hnorm_sq_pos : 0 < ‖hatSupervec n‖ ^ 2 := by
    rw [hatSupervec_norm_sq]
    have hLpos : (0 : ℝ) < Nat.lucas (2 * n) := Nat.cast_pos.mpr (Nat.lucas_pos _)
    positivity
  have hnorm_ne : ‖hatSupervec n‖ ≠ 0 := by
    intro h0
    rw [h0] at hnorm_sq_pos
    norm_num at hnorm_sq_pos
  dsimp only [g]
  have hpow_step :
      Real.goldenRatio ^ (2 * (n + 1)) = Real.goldenRatio ^ (2 * n) * Real.goldenRatio ^ 2 := by
    ring
  field_simp [hp0, hp1, hnorm_ne]
  rw [hpow_step]
  ring

/-- Tangent of the incremental rotation angle:
`tan (θ_{n+1} - θₙ) = (√3 G_{n+1})⁻¹`. -/
theorem tan_hatAngle_succ_sub (n : ℕ) :
    Real.tan (hatAngle (n + 1) - hatAngle n) = (Real.sqrt 3 * hiddenSeq (n + 1))⁻¹ := by
  have hpos : 0 < Real.sqrt 3 * (hiddenSeq (n + 1) : ℝ) := by
    have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hG : (0 : ℝ) < hiddenSeq (n + 1) := Nat.cast_pos.mpr (hiddenSeq_pos (by omega))
    exact mul_pos h3 hG
  rw [hatAngle_succ_sub, arccot_pos_eq_arctan_inv hpos, Real.tan_arctan]

/-- Asymptotic step-angle tangent ratio limit
`tan (θ_{n+2} - θ_{n+1}) / tan (θ_{n+1} - θₙ) → φ^{-4}` as `n → ∞`. -/
theorem tendsto_hat_tan_step_angle_ratio :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.tan (hatAngle (n + 2) - hatAngle (n + 1)) /
          Real.tan (hatAngle (n + 1) - hatAngle n))
      Filter.atTop (nhds (Real.goldenRatio ^ (-4 : ℤ))) := by
  have hshift :
      Filter.Tendsto (fun n : ℕ ↦ (hiddenSeq (n + 1) : ℝ) / hiddenSeq (n + 2))
        Filter.atTop (nhds (Real.goldenRatio ^ (-4 : ℤ))) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr tendsto_hiddenSeq_ratio
  refine hshift.congr fun n ↦ ?_
  rw [tan_hatAngle_succ_sub (n + 1), tan_hatAngle_succ_sub n]
  have h3ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hG1 : (hiddenSeq (n + 1) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (hiddenSeq_pos (by omega))).ne'
  have hG2 : (hiddenSeq (n + 2) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (hiddenSeq_pos (by omega))).ne'
  field_simp [h3ne, hG1, hG2]

end

end Papers.arxiv_2404_19621
