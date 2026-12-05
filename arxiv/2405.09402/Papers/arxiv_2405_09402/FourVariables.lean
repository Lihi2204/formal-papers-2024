module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Shapira, "A Generalization of
   Varnavides's Theorem", arXiv:2405.09402, https://arxiv.org/abs/2405.09402. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09402.Benchmarks
public import Papers.arxiv_2405_09402.Defs

import Papers.arxiv_2405_09402.AffineSampling

/-!
# Sparsity Implies Abundance for Four-Variable Invariant Equations

This file proves the main theorem for homogeneous invariant linear equations in four variables:
every sparse four-variable invariant equation is abundant, with the quantitative supersaturation
bound `R*_E(ε) ≥ (1 / 2) * ε ^ (8 * C)` whenever `R_E(ε) ≤ ε ^ (-C)` for sufficiently small
`ε > 0`. It also connects abundance to the generalized Varnavides property and instantiates the
results on Sidon's four-variable equation, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_09402.IsHelpfulTuple`, `Papers.arxiv_2405_09402.helpfulTupleFinset`,
  `Papers.arxiv_2405_09402.card_helpfulTupleFinset_le`: helpful `4`-tuples of pairwise distinct
  vectors in `X ⊆ ℕ^d` satisfying an equation coordinatewise, with `#(helpfulTupleFinset a X) ≤
  #X ^ 4`.
* `Papers.arxiv_2405_09402.exists_box_params_three_halves`,
  `Papers.arxiv_2405_09402.exists_box_params_two_mul`: exponential parameter choices `(t, d)`
  balancing the sphere-slice base-encoding threshold against the `#X ^ 4` fiber bound while
  absorbing the Bertrand prime factor.
* `Papers.arxiv_2405_09402.supersatConst_ge_half_mul_rpow_eight`,
  `Papers.arxiv_2405_09402.isAbundant_of_isSparse_four`,
  `Papers.arxiv_2405_09402.isSparse_iff_isAbundant_four`: quantitative and qualitative
  equivalence between sparsity and abundance for four-variable invariant equations.
* `Papers.arxiv_2405_09402.IsAbundant.satisfiesGeneralizedVarnavides`,
  `Papers.arxiv_2405_09402.satisfiesGeneralizedVarnavides_of_isSparse_four`: every abundant
  invariant equation in `k ≥ 3` variables (and hence every sparse invariant equation in `4`
  variables) satisfies the generalized Varnavides property.
* `Papers.arxiv_2405_09402.supersatConst_sidonEq_ge`,
  `Papers.arxiv_2405_09402.isAbundant_sidonEq`,
  `Papers.arxiv_2405_09402.satisfiesGeneralizedVarnavides_sidonEq`: concrete intended-domain
  instantiations on Sidon's equation `x₀ + x₁ - x₂ - x₃ = 0`.

## Source correspondence

* Section 1, Theorem 1.1 and Problem 1.2 of Asaf Shapira,
  *A Generalization of Varnavides's Theorem*, `arXiv:2405.09402`.
* Section 2.2 (Proof of Theorem 1.1) of `arXiv:2405.09402`: random `d`-dimensional affine sampling
  over `ZMod p`, Behrend sphere slices with no three collinear points, carry-free base-`A * t`
  encoding, helpful `4`-tuples, and `p ^ (d - 2)` Cramer fiber counting.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_09402

open scoped ENNReal Finset

/-! ### 1. Helpful 4-tuples -/

/-- A `4`-tuple of vectors `x : Fin 4 → Fin d → ℕ` is helpful in `X` for equation `a` if all four
vectors lie in `X`, are pairwise distinct, and satisfy `∑ j, a j * x j i = 0` in every coordinate
`i : Fin d`. -/
def IsHelpfulTuple {d : ℕ} (a : Fin 4 → ℤ) (X : Finset (Fin d → ℕ))
    (x : Fin 4 → Fin d → ℕ) : Prop :=
  (∀ j : Fin 4, x j ∈ X) ∧ Function.Injective x ∧
    ∀ i : Fin d, ∑ j : Fin 4, a j * (x j i : ℤ) = 0

/-- Unfolding equation for `IsHelpfulTuple`. -/
theorem isHelpfulTuple_def {d : ℕ} (a : Fin 4 → ℤ) (X : Finset (Fin d → ℕ))
    (x : Fin 4 → Fin d → ℕ) :
    IsHelpfulTuple a X x =
      ((∀ j : Fin 4, x j ∈ X) ∧ Function.Injective x ∧
        ∀ i : Fin d, ∑ j : Fin 4, a j * (x j i : ℤ) = 0) :=
  rfl

/-- Logical characterization of `IsHelpfulTuple`. -/
@[simp, grind =]
theorem isHelpfulTuple_iff {d : ℕ} {a : Fin 4 → ℤ} {X : Finset (Fin d → ℕ)}
    {x : Fin 4 → Fin d → ℕ} :
    IsHelpfulTuple a X x ↔
      (∀ j : Fin 4, x j ∈ X) ∧ Function.Injective x ∧
        ∀ i : Fin d, ∑ j : Fin 4, a j * (x j i : ℤ) = 0 :=
  Iff.rfl

/-- The finite set of all helpful `4`-tuples in `X^4` for a `4`-variable equation `a`. -/
def helpfulTupleFinset {d : ℕ} (a : Fin 4 → ℤ) (X : Finset (Fin d → ℕ)) :
    Finset (Fin 4 → Fin d → ℕ) :=
  let _ : DecidablePred (Function.Injective : (Fin 4 → Fin d → ℕ) → Prop) :=
    Fintype.decidableInjectiveFintype
  (Fintype.piFinset fun _ : Fin 4 ↦ X).filter fun x ↦
    Function.Injective x ∧ ∀ i : Fin d, ∑ j : Fin 4, a j * (x j i : ℤ) = 0

/-- Membership characterization for `helpfulTupleFinset`. -/
@[simp, grind =]
theorem mem_helpfulTupleFinset {d : ℕ} {a : Fin 4 → ℤ} {X : Finset (Fin d → ℕ)}
    {x : Fin 4 → Fin d → ℕ} :
    x ∈ helpfulTupleFinset a X ↔ IsHelpfulTuple a X x := by
  simp only [helpfulTupleFinset, Finset.mem_filter, Fintype.mem_piFinset, IsHelpfulTuple]

/-- The number of helpful `4`-tuples in `X` is at most `#X ^ 4`. -/
theorem card_helpfulTupleFinset_le {d : ℕ} (a : Fin 4 → ℤ) (X : Finset (Fin d → ℕ)) :
    #(helpfulTupleFinset a X) ≤ #X ^ 4 := by
  calc
    #(helpfulTupleFinset a X) ≤ #(Fintype.piFinset fun _ : Fin 4 ↦ X) :=
      Finset.card_filter_le _ _
    _ = #X ^ 4 := by simp

/-! ### 2. Box parameter selection `(t, d)` -/

/-- Strengthened box-parameter selection with exponent `(3 / 2) * C`: given `1 ≤ C` and `2 ≤ A`,
for all sufficiently small `δ > 0` there exist integers `t ≥ 2` and `d ≥ 2` satisfying
`t ^ d ≤ (1 / δ) ^ ((3 / 2) * C)`, `((2 * d * t ^ 2 * A ^ d) / δ) ^ C ≤ t ^ d`, and
`8 / δ ≤ t ^ d / (d * t ^ 2)`. -/
theorem exists_box_params_three_halves {C : ℝ} (hC : 1 ≤ C) {A : ℕ} (hA : 2 ≤ A) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ t d : ℕ, 2 ≤ t ∧ 2 ≤ d ∧
        (t : ℝ) ^ d ≤ (1 / δ) ^ ((3 / 2 : ℝ) * C) ∧
        ((2 * (d : ℝ) * (t : ℝ) ^ 2 * (A : ℝ) ^ d) / δ) ^ C ≤ (t : ℝ) ^ d ∧
        8 / δ ≤ (t : ℝ) ^ d / ((d : ℝ) * (t : ℝ) ^ 2) := by
  have hA_real : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  let U : ℝ := 12 * C + 16 + 6 * (A : ℝ) * C
  have hU_ge : 40 ≤ U := by dsimp [U]; nlinarith
  refine ⟨Real.exp (-(U ^ 2)), Real.exp_pos _, fun δ hδ0 hδ ↦ ?_⟩
  have hinv_gt : Real.exp (U ^ 2) < 1 / δ := by
    rw [lt_one_div (Real.exp_pos _) hδ0, one_div, ← Real.exp_neg]
    exact hδ
  have hU2_lt_log : U ^ 2 < Real.log (1 / δ) := by
    simpa using Real.log_lt_log (Real.exp_pos _) hinv_gt
  have hlog_nonneg : 0 ≤ Real.log (1 / δ) := (sq_nonneg U).trans hU2_lt_log.le
  let u : ℝ := Real.sqrt (Real.log (1 / δ))
  have hU_lt_u : U < u := by
    have hsqrtU : Real.sqrt (U ^ 2) = U := Real.sqrt_sq (by linarith)
    simpa [u, hsqrtU] using Real.sqrt_lt_sqrt (sq_nonneg U) hU2_lt_log
  have hu_ge_4 : 4 ≤ u := by linarith
  have hu_sq : u ^ 2 = Real.log (1 / δ) := Real.sq_sqrt hlog_nonneg
  have hexp_u_sq : Real.exp (u ^ 2) = 1 / δ := by
    rw [hu_sq, Real.exp_log (one_div_pos.mpr hδ0)]
  let t : ℕ := ⌊Real.exp u⌋₊
  let d : ℕ := ⌊(3 / 2 : ℝ) * C * u⌋₊
  have ht2 : 2 ≤ t := Nat.le_floor (by push_cast; linarith [Real.add_one_le_exp u])
  have hd2 : 2 ≤ d := Nat.le_floor (by nlinarith)
  have ht_le : (t : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_nonneg u)
  have hd_le : (d : ℝ) ≤ (3 / 2 : ℝ) * C * u := Nat.floor_le (by positivity)
  have htd_upper : (t : ℝ) ^ d ≤ (1 / δ) ^ ((3 / 2 : ℝ) * C) := by
    have hpow : (t : ℝ) ^ d ≤ Real.exp ((d : ℝ) * u) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le d
    have hexp_le : Real.exp ((d : ℝ) * u) ≤ Real.exp ((3 / 2 : ℝ) * C * u ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hd_le])
    have hrhs : (1 / δ) ^ ((3 / 2 : ℝ) * C) = Real.exp ((3 / 2 : ℝ) * C * u ^ 2) := by
      rw [Real.rpow_def_of_pos (one_div_pos.mpr hδ0), ← hu_sq]
      congr 1; ring
    rw [hrhs]
    exact hpow.trans hexp_le
  have ht_ge : Real.exp (u - 1) ≤ (t : ℝ) := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hexp_u1 : (1 : ℝ) ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    have hexp_split : Real.exp u = Real.exp (u - 1) * Real.exp 1 := by
      rw [← Real.exp_add]; ring_nf
    have hfl : Real.exp u - 1 < (t : ℝ) := Nat.sub_one_lt_floor (Real.exp u)
    nlinarith
  have hd_ge : (5 / 4 : ℝ) * C * u ≤ (d : ℝ) := by
    have hfl : (3 / 2 : ℝ) * C * u - 1 < (d : ℝ) := Nat.sub_one_lt_floor ((3 / 2 : ℝ) * C * u)
    nlinarith
  have htd_exp_lower : Real.exp ((5 / 4 : ℝ) * C * u * (u - 1)) ≤ (t : ℝ) ^ d := by
    have h1 : Real.exp ((5 / 4 : ℝ) * C * u * (u - 1)) ≤ Real.exp ((d : ℝ) * (u - 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd_ge (by linarith))
    have h2 : Real.exp ((d : ℝ) * (u - 1)) ≤ (t : ℝ) ^ d := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) ht_ge d
    exact h1.trans h2
  let M : ℝ := (2 * (d : ℝ) * (t : ℝ) ^ 2 * (A : ℝ) ^ d) / δ
  have h2d_le : 2 * (d : ℝ) ≤ Real.exp (3 * C * u) := by
    linarith [hd_le, Real.add_one_le_exp (3 * C * u)]
  have ht2_le : (t : ℝ) ^ 2 ≤ Real.exp (2 * u) := by
    have hsq : (t : ℝ) ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le 2
    have hexp2 : (Real.exp u) ^ 2 = Real.exp (2 * u) := by
      rw [sq, ← Real.exp_add]; ring_nf
    exact hsq.trans_eq hexp2
  have hAd_le : (A : ℝ) ^ d ≤ Real.exp ((3 / 2 : ℝ) * (A : ℝ) * C * u) := by
    have hA_exp : (A : ℝ) ≤ Real.exp (A : ℝ) := by linarith [Real.add_one_le_exp (A : ℝ)]
    have hpow : (A : ℝ) ^ d ≤ Real.exp ((d : ℝ) * (A : ℝ)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg A) hA_exp d
    exact hpow.trans (Real.exp_le_exp.mpr (by nlinarith [hd_le, hA_real]))
  have hM_le_exp : M ≤ Real.exp ((5 / 4 : ℝ) * u * (u - 1)) := by
    have hM_eq : M = ((2 * (d : ℝ)) * (t : ℝ) ^ 2) * ((A : ℝ) ^ d * (1 / δ)) := by
      dsimp [M]; ring
    have hprod1 : (2 * (d : ℝ)) * (t : ℝ) ^ 2 ≤ Real.exp (3 * C * u) * Real.exp (2 * u) :=
      mul_le_mul h2d_le ht2_le (by positivity) (Real.exp_nonneg _)
    have hprod2 : (A : ℝ) ^ d * (1 / δ) ≤
        Real.exp ((3 / 2 : ℝ) * (A : ℝ) * C * u) * Real.exp (u ^ 2) := by
      rw [hexp_u_sq]
      exact mul_le_mul_of_nonneg_right hAd_le (by positivity)
    have hprod : M ≤ (Real.exp (3 * C * u) * Real.exp (2 * u)) *
        (Real.exp ((3 / 2 : ℝ) * (A : ℝ) * C * u) * Real.exp (u ^ 2)) := by
      rw [hM_eq]
      exact mul_le_mul hprod1 hprod2 (by positivity) (by positivity)
    have hexp_sum : (Real.exp (3 * C * u) * Real.exp (2 * u)) *
        (Real.exp ((3 / 2 : ℝ) * (A : ℝ) * C * u) * Real.exp (u ^ 2)) =
        Real.exp (u ^ 2 + (3 * C + 2 + (3 / 2 : ℝ) * (A : ℝ) * C) * u) := by
      simp only [← Real.exp_add]; congr 1; ring
    have hexp_arg_le : u ^ 2 + (3 * C + 2 + (3 / 2 : ℝ) * (A : ℝ) * C) * u ≤
        (5 / 4 : ℝ) * u * (u - 1) := by
      have hquad : 0 ≤ u * (u - U) := mul_nonneg (by linarith) (by linarith)
      dsimp [U] at hquad
      linarith
    exact (hprod.trans_eq hexp_sum).trans (Real.exp_le_exp.mpr hexp_arg_le)
  have htd_lower : M ^ C ≤ (t : ℝ) ^ d := by
    have h1 : M ^ C ≤ (Real.exp ((5 / 4 : ℝ) * u * (u - 1))) ^ C :=
      Real.rpow_le_rpow (by positivity) hM_le_exp (by linarith)
    have h2 : (Real.exp ((5 / 4 : ℝ) * u * (u - 1))) ^ C =
        Real.exp ((5 / 4 : ℝ) * C * u * (u - 1)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1; ring
    exact (h1.trans_eq h2).trans htd_exp_lower
  have h8_le : 8 / δ ≤ (t : ℝ) ^ d / ((d : ℝ) * (t : ℝ) ^ 2) := by
    have h4_le_Ad_nat : 4 ≤ A ^ d :=
      (Nat.pow_le_pow_left hA 2).trans (Nat.pow_le_pow_right (by omega) hd2)
    have h4_le_Ad : (4 : ℝ) ≤ (A : ℝ) ^ d := by exact_mod_cast h4_le_Ad_nat
    have hδ_lt_one : δ < 1 := by
      have h1_lt : (1 : ℝ) < 1 / δ := (Real.one_le_exp (sq_nonneg U)).trans_lt hinv_gt
      linarith [(lt_div_iff₀ hδ0).mp h1_lt]
    have hdt_ge_one : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) ^ 2 := by
      have : 1 ≤ d * t ^ 2 := by nlinarith
      exact_mod_cast this
    have hM_ge_8dt : (8 / δ) * ((d : ℝ) * (t : ℝ) ^ 2) ≤ M := by
      have hrewrite : M = (2 * (A : ℝ) ^ d / δ) * ((d : ℝ) * (t : ℝ) ^ 2) := by dsimp [M]; ring
      rw [hrewrite]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_right (by linarith) hδ0.le
    have hM_ge_one : 1 ≤ M := by
      have h8_ge_one : (1 : ℝ) ≤ 8 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
      exact (by nlinarith : (1 : ℝ) ≤ (8 / δ) * ((d : ℝ) * (t : ℝ) ^ 2)).trans hM_ge_8dt
    have hM_le_td : M ≤ (t : ℝ) ^ d :=
      (Real.rpow_one M).symm.trans_le
        ((Real.rpow_le_rpow_of_exponent_le hM_ge_one hC).trans htd_lower)
    exact (le_div_iff₀ (by positivity)).mpr (hM_ge_8dt.trans hM_le_td)
  exact ⟨t, d, ht2, hd2, htd_upper, htd_lower, h8_le⟩

/-- Box-parameter selection with exponent `2 * C`: given `1 ≤ C` and `2 ≤ A`, for all sufficiently
small `ε > 0` there exist integers `t ≥ 2` and `d ≥ 2` satisfying `t ^ d ≤ (1 / ε) ^ (2 * C)`,
`((2 * d * t ^ 2 * A ^ d) / ε) ^ C ≤ t ^ d`, and `8 / ε ≤ t ^ d / (d * t ^ 2)`. -/
theorem exists_box_params_two_mul {C : ℝ} (hC : 1 ≤ C) {A : ℕ} (hA : 2 ≤ A) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ t d : ℕ, 2 ≤ t ∧ 2 ≤ d ∧
        (t : ℝ) ^ d ≤ (1 / ε) ^ (2 * C) ∧
        ((2 * (d : ℝ) * (t : ℝ) ^ 2 * (A : ℝ) ^ d) / ε) ^ C ≤ (t : ℝ) ^ d ∧
        8 / ε ≤ (t : ℝ) ^ d / ((d : ℝ) * (t : ℝ) ^ 2) := by
  obtain ⟨δ₀, hδ₀, hparams⟩ := exists_box_params_three_halves hC hA
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun ε hε0 hε ↦ ?_⟩
  obtain ⟨t, d, ht2, hd2, hup, hlow, h8⟩ :=
    hparams ε hε0 (hε.trans_le (min_le_left _ _))
  have h1_le_inv : 1 ≤ 1 / ε :=
    (one_le_div hε0).mpr (hε.trans_le (min_le_right _ _)).le
  refine ⟨t, d, ht2, hd2, hup.trans ?_, hlow, h8⟩
  exact Real.rpow_le_rpow_of_exponent_le h1_le_inv (by linarith)

/-! ### 3. Quantitative and qualitative abundance for 4-variable equations -/

/-- Quantitative supersaturation for `4`-variable invariant equations: if `a : Fin 4 → ℤ` is
invariant and `turanThreshold a ε ≤ ε ^ (-C)` for all sufficiently small `ε > 0`, then
`(1 / 2) * ε ^ (8 * C) ≤ supersatConst a ε` for all sufficiently small `ε > 0`. -/
theorem supersatConst_ge_half_mul_rpow_eight {a : Fin 4 → ℤ} (ha : IsInvariantEq a) {C : ℝ}
    (hR : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      turanThreshold a ε ≤ ENNReal.ofReal (ε ^ (-C))) :
    ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      (1 / 2 : ℝ) * ε ^ (8 * C) ≤ supersatConst a ε := by
  have hC : 1 ≤ C := one_le_of_turanThreshold_le_rpow (by decide : 2 ≤ 4) hR
  obtain ⟨ε₀, hε₀_pos, hR_bound⟩ := hR
  have hne : ∃ i : Fin 4, a i ≠ 0 := ⟨0, ha.coeff_ne_zero 0⟩
  let A : ℕ := ∑ i : Fin 4, (a i).natAbs
  have hA : 2 ≤ A := two_le_sum_natAbs_of_ne_zero hne ha.sum_eq_zero
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  obtain ⟨δ₀, hδ₀_pos, hparams⟩ := exists_box_params_three_halves hC hA
  let ε₁ : ℝ := min (min ε₀ (2 * (A : ℝ) * δ₀)) (1 / (2 * (A : ℝ)) ^ 3)
  have hε₁_pos : 0 < ε₁ :=
    lt_min (lt_min hε₀_pos (by positivity)) (by positivity)
  refine ⟨ε₁, hε₁_pos, fun ε hε0 hε ↦ ?_⟩
  have hε_lt_ε₀ : ε < ε₀ :=
    hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε_lt_2Aδ₀ : ε < 2 * (A : ℝ) * δ₀ :=
    hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε_le_cube : ε ≤ 1 / (2 * (A : ℝ)) ^ 3 :=
    (hε.trans_le (min_le_right _ _)).le
  have h2A_cube_ge_1 : (1 : ℝ) ≤ (2 * (A : ℝ)) ^ 3 := by
    have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    exact one_le_pow₀ (by linarith)
  have hε_le_one : ε ≤ 1 :=
    hε_le_cube.trans (div_le_one_of_le₀ h2A_cube_ge_1 (by positivity))
  let ε_tilde : ℝ := ε / (2 * (A : ℝ))
  have hε_tilde_pos : 0 < ε_tilde := div_pos hε0 (by positivity)
  have hε_tilde_lt : ε_tilde < δ₀ := (div_lt_iff₀' (by positivity)).mpr hε_lt_2Aδ₀
  obtain ⟨t, d, ht2, hd2, htd_upper, htd_lower, h8_raw⟩ :=
    hparams ε_tilde hε_tilde_pos hε_tilde_lt
  have ht1 : 1 ≤ t := by omega
  have hd1 : 1 ≤ d := by omega
  obtain ⟨r, _hr_mem, hr_large⟩ := exists_large_sphereSlice hd1 ht1
  let X : Finset (Fin d → ℕ) := sphereSlice d t r
  have hX_sub : X ⊆ boxFinset d t := sphereSlice_subset_boxFinset d t r
  have hX_card_le : #X ≤ t ^ d :=
    (Finset.card_le_card hX_sub).trans (card_boxFinset d t).le
  have hX_ge_eight : 8 / ε_tilde ≤ (#X : ℝ) := h8_raw.trans hr_large
  have hε_rpow_le : ε ^ (8 * C) ≤ ε_tilde ^ (6 * C) := by
    have hpoly : ε ^ 4 ≤ ε_tilde ^ 3 := by
      have hmul1 : ε * (2 * (A : ℝ)) ^ 3 ≤ 1 :=
        (le_div_iff₀ (by positivity)).mp hε_le_cube
      have hmul2 : ε ^ 4 * (2 * (A : ℝ)) ^ 3 ≤ ε ^ 3 := by
        have := mul_le_mul_of_nonneg_left hmul1 (pow_nonneg hε0.le 3)
        linarith [show ε ^ 3 * (ε * (2 * (A : ℝ)) ^ 3) = ε ^ 4 * (2 * (A : ℝ)) ^ 3 by ring]
      have hdiv : ε ^ 4 ≤ ε ^ 3 / (2 * (A : ℝ)) ^ 3 :=
        (le_div_iff₀ (by positivity)).mpr hmul2
      simpa [ε_tilde, div_pow] using hdiv
    have hrpow := Real.rpow_le_rpow (by positivity)
      (by simpa [Real.rpow_natCast] using hpoly : ε ^ (4 : ℝ) ≤ ε_tilde ^ (3 : ℝ))
      (by positivity : (0 : ℝ) ≤ 2 * C)
    rw [← Real.rpow_mul hε0.le, ← Real.rpow_mul hε_tilde_pos.le] at hrpow
    simpa [show (4 : ℝ) * (2 * C) = 8 * C by ring,
      show (3 : ℝ) * (2 * C) = 6 * C by ring] using hrpow
  refine le_supersatConst_of_eventually_ge hne hε_le_one tendsto_const_nhds (N₀ := 2 * t ^ 2)
    fun n hn S hS hS_card ↦ ?_
  have hn1 : 1 ≤ n := by nlinarith
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := exists_bertrand_prime_mul A n (by omega) hn1
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hnp : n < p := (Nat.le_mul_of_pos_left n (by omega : 0 < A)).trans_lt hp_gt
  have h2t2_lt_p : 2 * t ^ 2 < p := hn.trans_lt hnp
  have htp : t ≤ p := (by nlinarith : t ≤ 2 * t ^ 2).trans h2t2_lt_p.le
  let Sbar : Finset (ZMod p) := S.image (Nat.cast : ℕ → ZMod p)
  have hSbar_card : #Sbar = #S := card_image_natCast_of_subset_Icc hS hnp
  have hSbar_dense : ε_tilde * (p : ℝ) ≤ (#Sbar : ℝ) := by
    have hp_real_le : (p : ℝ) ≤ 2 * (A : ℝ) * (n : ℝ) := by exact_mod_cast hp_le
    calc
      ε_tilde * (p : ℝ) ≤ (ε / (2 * (A : ℝ))) * (2 * (A : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hp_real_le hε_tilde_pos.le
      _ = ε * (n : ℝ) := by field_simp [hA_pos.ne']
      _ ≤ (#S : ℝ) := hS_card
      _ = (#Sbar : ℝ) := by rw [hSbar_card]
  have hgood_two : p ^ (d + 1) ≤ 2 * #(goodAffineFinset Sbar X ε_tilde) :=
    (card_goodAffineFinset_ge_half hd1 htp (fun x hx i ↦ mem_boxFinset.mp (hX_sub hx) i)
      hε_tilde_pos hSbar_dense hX_ge_eight).2
  have hgood_helpful : ∀ b ∈ goodAffineFinset Sbar X ε_tilde,
      ∃ x ∈ helpfulTupleFinset a X, ∀ j : Fin 4, evalAffine b (x j) ∈ Sbar := by
    intro b hb
    have hb_card : (ε_tilde / 2) * (#X : ℝ) ≤ (#(affinePreimage Sbar X b) : ℝ) :=
      mem_goodAffineFinset.mp hb
    let Pb : Finset (Fin d → ℕ) := affinePreimage Sbar X b
    have hPb_X : Pb ⊆ X := fun y hy ↦ (mem_affinePreimage.mp hy).1
    have hPb_box : Pb ⊆ boxFinset d t := hPb_X.trans hX_sub
    let B : ℕ := A * t
    have htB : t ≤ B := Nat.le_mul_of_pos_left t (by omega)
    let M : ℕ := B ^ d
    let Eb : Finset ℕ := Pb.image (baseEncode B)
    have hEb_sub : Eb ⊆ Finset.Icc 1 M := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact baseEncode_mem_Icc ht1 htB (hPb_box hy)
    have hEb_card : #Eb = #Pb :=
      Finset.card_image_of_injOn ((baseEncode_injOn_boxFinset ht1 htB).mono hPb_box)
    let denom : ℝ := 2 * (d : ℝ) * (t : ℝ) ^ 2 * (A : ℝ) ^ d
    have hdenom_ge_one : 1 ≤ denom := by
      have hAd_ge_1 : (1 : ℝ) ≤ (A : ℝ) ^ d := by
        exact_mod_cast Nat.one_le_pow d A (by omega)
      have hdt_ge_1 : (1 : ℝ) ≤ (d : ℝ) * (t : ℝ) ^ 2 := by
        exact_mod_cast (by nlinarith : 1 ≤ d * t ^ 2)
      dsimp [denom]; nlinarith
    let ε' : ℝ := ε_tilde / denom
    have hε'_pos : 0 < ε' := div_pos hε_tilde_pos (by positivity)
    have hε'_lt_ε₀ : ε' < ε₀ := by
      have h1 : ε' ≤ ε_tilde := div_le_self hε_tilde_pos.le hdenom_ge_one
      have h2 : ε_tilde ≤ ε := div_le_self hε0.le (by exact_mod_cast (by omega : 1 ≤ 2 * A))
      exact (h1.trans h2).trans_lt hε_lt_ε₀
    have hEb_dense : ε' * (M : ℝ) ≤ (#Eb : ℝ) := by
      have hM_real : (M : ℝ) = (A : ℝ) ^ d * (t : ℝ) ^ d := by
        dsimp [M, B]; push_cast; ring
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have ht_ne : (t : ℝ) ≠ 0 := by positivity
      have hAd_ne : (A : ℝ) ^ d ≠ 0 := by positivity
      calc
        ε' * (M : ℝ) = (ε_tilde / 2) * ((t : ℝ) ^ d / ((d : ℝ) * (t : ℝ) ^ 2)) := by
          rw [hM_real]; dsimp [ε', denom]; field_simp [hd_ne, ht_ne, hAd_ne]
        _ ≤ (ε_tilde / 2) * (#X : ℝ) :=
          mul_le_mul_of_nonneg_left hr_large (by positivity)
        _ ≤ (#Pb : ℝ) := hb_card
        _ = (#Eb : ℝ) := by rw [hEb_card]
    have hε'_rpow_le : ε' ^ (-C) ≤ (M : ℝ) := by
      have hinv : ε' ^ (-C) = (denom / ε_tilde) ^ C := by
        rw [Real.rpow_neg hε'_pos.le, ← Real.inv_rpow hε'_pos.le]
        dsimp [ε']; rw [inv_div]
      have htd_le_M : (t : ℝ) ^ d ≤ (M : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_left htB d
      rw [hinv]
      exact htd_lower.trans htd_le_M
    have hthresh_le : turanThreshold a ε' ≤ (M : ℝ≥0∞) :=
      (hR_bound ε' hε'_pos hε'_lt_ε₀).trans <|
        (ENNReal.ofReal_le_ofReal hε'_rpow_le).trans_eq (ENNReal.ofReal_natCast M)
    have hT : IsTuranThreshold a ε' M :=
      turanThreshold_le_natCast_iff.mp hthresh_le
    obtain ⟨z, hz_mem, hz_dist⟩ :=
      hasDistinctSolution_iff.mp ((isTuranThreshold_iff.mp hT).2 M le_rfl Eb hEb_sub hEb_dense)
    obtain ⟨hz_inj, hz_sol⟩ := isDistinctSolution_iff.mp hz_dist
    rw [isSolution_iff] at hz_sol
    choose x hx_Pb hx_enc using fun j ↦ Finset.mem_image.mp (hz_mem j)
    have hx_X : ∀ j : Fin 4, x j ∈ X := fun j ↦ (mem_affinePreimage.mp (hx_Pb j)).1
    have hx_Sbar : ∀ j : Fin 4, evalAffine b (x j) ∈ Sbar :=
      fun j ↦ (mem_affinePreimage.mp (hx_Pb j)).2
    have hx_inj : Function.Injective x := fun j₁ j₂ hxeq ↦
      hz_inj (by rw [← hx_enc j₁, ← hx_enc j₂, hxeq])
    have hx_coord : ∀ i : Fin d, ∑ j : Fin 4, a j * (x j i : ℤ) = 0 := by
      refine (sum_mul_baseEncode_eq_zero_iff ha.sum_eq_zero (by omega) ht1
        (fun j ↦ hX_sub (hx_X j))).mp ?_
      have heq : ∀ j : Fin 4,
          baseEncode ((∑ k : Fin 4, (a k).natAbs) * t) (x j) = z j := fun j ↦ hx_enc j
      simpa only [heq] using hz_sol
    exact ⟨x, mem_helpfulTupleFinset.mpr (isHelpfulTuple_iff.mpr ⟨hx_X, hx_inj, hx_coord⟩),
      hx_Sbar⟩
  let ZSol : Finset (Fin 4 → ZMod p) :=
    (Fintype.piFinset fun _ : Fin 4 ↦ Sbar).filter
      fun y : Fin 4 → ZMod p ↦ ∑ j : Fin 4, (a j : ZMod p) * y j = 0
  have hZSol_card : #ZSol = solutionCount a S := by
    have hbij := (card_zmod_solutions_eq_int_solutions a hS hnp hp_gt).1
    have hsol_eq : ((Fintype.piFinset fun _ : Fin 4 ↦ S).filter
        fun x : Fin 4 → ℕ ↦ ∑ j : Fin 4, a j * (x j : ℤ) = 0) = solutionFinset a S := by
      ext x
      rw [Finset.mem_filter, Fintype.mem_piFinset, mem_solutionFinset, isSolution_iff]
    rw [solutionCount_def, ← hsol_eq]
    exact hbij
  let fiber (s : Fin 4 → ZMod p) (x : Fin 4 → Fin d → ℕ) : Finset (Fin (d + 1) → ZMod p) :=
    Finset.univ.filter fun b : Fin (d + 1) → ZMod p ↦
      evalAffine b (x 0) = s 0 ∧ evalAffine b (x 1) = s 1 ∧ evalAffine b (x 2) = s 2
  have hcover : goodAffineFinset Sbar X ε_tilde ⊆
      ZSol.biUnion fun s ↦ (helpfulTupleFinset a X).biUnion fun x ↦ fiber s x := by
    intro b hb
    obtain ⟨x, hx_help, hx_Sbar⟩ := hgood_helpful b hb
    obtain ⟨_hx_X, _hx_inj, hx_coord⟩ := isHelpfulTuple_iff.mp (mem_helpfulTupleFinset.mp hx_help)
    let s : Fin 4 → ZMod p := fun j ↦ evalAffine b (x j)
    have hs_mem : s ∈ ZSol := by
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨hx_Sbar, sum_mul_evalAffine_eq_zero ha.sum_eq_zero hx_coord b⟩
    refine Finset.mem_biUnion.mpr ⟨s, hs_mem, Finset.mem_biUnion.mpr ⟨x, hx_help, ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, rfl⟩
  have hfiber_bound : ∀ s ∈ ZSol, ∀ x ∈ helpfulTupleFinset a X,
      #(fiber s x) ≤ p ^ (d - 2) := by
    intro s _hs x hx
    obtain ⟨hx_X, hx_inj, _hx_coord⟩ := isHelpfulTuple_iff.mp (mem_helpfulTupleFinset.mp hx)
    exact card_affine_fiber_three_le hd2 (hx_X 0) (hx_X 1) (hx_X 2)
      (fun h ↦ absurd (hx_inj h) (by decide))
      (fun h ↦ absurd (hx_inj h) (by decide))
      (fun h ↦ absurd (hx_inj h) (by decide))
      h2t2_lt_p (s 0) (s 1) (s 2)
  have hgood_le_nat : #(goodAffineFinset Sbar X ε_tilde) ≤
      solutionCount a S * (#X ^ 4 * p ^ (d - 2)) := by
    calc
      #(goodAffineFinset Sbar X ε_tilde)
          ≤ #(ZSol.biUnion fun s ↦ (helpfulTupleFinset a X).biUnion fun x ↦ fiber s x) :=
        Finset.card_le_card hcover
      _ ≤ ∑ s ∈ ZSol, #((helpfulTupleFinset a X).biUnion fun x ↦ fiber s x) :=
        Finset.card_biUnion_le
      _ ≤ ∑ s ∈ ZSol, ∑ x ∈ helpfulTupleFinset a X, #(fiber s x) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ ZSol, ∑ _x ∈ helpfulTupleFinset a X, p ^ (d - 2) :=
        Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun x hx ↦ hfiber_bound s hs x hx
      _ = #ZSol * (#(helpfulTupleFinset a X) * p ^ (d - 2)) := by
        simp [Finset.sum_const, smul_eq_mul]
      _ ≤ solutionCount a S * (#X ^ 4 * p ^ (d - 2)) := by
        rw [hZSol_card]
        exact Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (card_helpfulTupleFinset_le a X))
  have hn3_le_nat : n ^ 3 ≤ 2 * solutionCount a S * #X ^ 4 := by
    have hp_pow_eq : p ^ (d + 1) = p ^ 3 * p ^ (d - 2) := by
      rw [← pow_add]; congr 1; omega
    have hmul_le : p ^ 3 * p ^ (d - 2) ≤
        (2 * solutionCount a S * #X ^ 4) * p ^ (d - 2) := by
      calc
        p ^ 3 * p ^ (d - 2) = p ^ (d + 1) := hp_pow_eq.symm
        _ ≤ 2 * #(goodAffineFinset Sbar X ε_tilde) := hgood_two
        _ ≤ 2 * (solutionCount a S * (#X ^ 4 * p ^ (d - 2))) :=
          Nat.mul_le_mul_left 2 hgood_le_nat
        _ = (2 * solutionCount a S * #X ^ 4) * p ^ (d - 2) := by ring
    exact (Nat.pow_le_pow_left hnp.le 3).trans
      (Nat.le_of_mul_le_mul_right hmul_le (pow_pos hp_prime.pos _))
  have hn3_le_real : (n : ℝ) ^ 3 ≤ 2 * (solutionCount a S : ℝ) * (#X : ℝ) ^ 4 := by
    exact_mod_cast hn3_le_nat
  have hX4_le : (#X : ℝ) ^ 4 ≤ (ε_tilde ^ (6 * C))⁻¹ := by
    have hX_le_td : (#X : ℝ) ≤ (t : ℝ) ^ d := by exact_mod_cast hX_card_le
    have hpow4 : (#X : ℝ) ^ 4 ≤ ((1 / ε_tilde) ^ ((3 / 2 : ℝ) * C)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hX_le_td.trans htd_upper) 4
    have hrhs_eq : ((1 / ε_tilde) ^ ((3 / 2 : ℝ) * C)) ^ 4 = (ε_tilde ^ (6 * C))⁻¹ := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
        show ((3 / 2 : ℝ) * C) * ((4 : ℕ) : ℝ) = 6 * C by push_cast; ring,
        one_div, Real.inv_rpow hε_tilde_pos.le]
    exact hpow4.trans_eq hrhs_eq
  have hsol_ge_tilde : (1 / 2 : ℝ) * ε_tilde ^ (6 * C) * (n : ℝ) ^ 3 ≤
      (solutionCount a S : ℝ) := by
    have h1 : (n : ℝ) ^ 3 ≤ 2 * (solutionCount a S : ℝ) * (ε_tilde ^ (6 * C))⁻¹ :=
      hn3_le_real.trans (mul_le_mul_of_nonneg_left hX4_le (by positivity))
    have h2 := mul_le_mul_of_nonneg_left h1
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ε_tilde ^ (6 * C))
    have hcancel : ((1 / 2 : ℝ) * ε_tilde ^ (6 * C)) *
        (2 * (solutionCount a S : ℝ) * (ε_tilde ^ (6 * C))⁻¹) = (solutionCount a S : ℝ) := by
      have hne_rpow : ε_tilde ^ (6 * C) ≠ 0 := (Real.rpow_pos_of_pos hε_tilde_pos _).ne'
      field_simp [hne_rpow]
    rwa [hcancel] at h2
  calc
    ((1 / 2 : ℝ) * ε ^ (8 * C) - 0) * (n : ℝ) ^ (4 - 1)
        = (1 / 2 : ℝ) * ε ^ (8 * C) * (n : ℝ) ^ 3 := by norm_num
    _ ≤ (1 / 2 : ℝ) * ε_tilde ^ (6 * C) * (n : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hε_rpow_le (by norm_num)) (by positivity)
    _ ≤ (solutionCount a S : ℝ) := hsol_ge_tilde

/-- Every sparse invariant linear equation in `4` variables is abundant. -/
theorem isAbundant_of_isSparse_four {a : Fin 4 → ℤ} (ha : IsInvariantEq a)
    (hsparse : IsSparse a) : IsAbundant a := by
  obtain ⟨C, hR⟩ := isSparse_iff.mp hsparse
  obtain ⟨ε₁, hε₁_pos, hsup⟩ := supersatConst_ge_half_mul_rpow_eight ha hR
  refine isAbundant_iff.mpr ⟨8 * C + 1, min ε₁ (1 / 2), lt_min hε₁_pos (by norm_num),
    fun ε hε0 hε ↦ ?_⟩
  have hε_lt_ε₁ : ε < ε₁ := hε.trans_le (min_le_left _ _)
  have hε_le_half : ε ≤ 1 / 2 := (hε.trans_le (min_le_right _ _)).le
  calc
    ε ^ (8 * C + 1) = ε ^ (8 * C) * ε := by rw [Real.rpow_add hε0, Real.rpow_one]
    _ ≤ ε ^ (8 * C) * (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hε_le_half (Real.rpow_nonneg hε0.le _)
    _ = (1 / 2 : ℝ) * ε ^ (8 * C) := mul_comm _ _
    _ ≤ supersatConst a ε := hsup ε hε0 hε_lt_ε₁

/-- For homogeneous invariant linear equations in `4` variables, sparsity is equivalent to
abundance. -/
theorem isSparse_iff_isAbundant_four {a : Fin 4 → ℤ} (ha : IsInvariantEq a) :
    IsSparse a ↔ IsAbundant a :=
  ⟨isAbundant_of_isSparse_four ha, fun hab ↦ hab.isSparse (by decide) ha⟩

/-! ### 4. Generalized Varnavides property and Sidon benchmarks -/

/-- Every abundant invariant equation in `k ≥ 3` variables satisfies the generalized Varnavides
property. -/
theorem IsAbundant.satisfiesGeneralizedVarnavides {k : ℕ} (hk : 3 ≤ k) {a : Fin k → ℤ}
    (ha : IsInvariantEq a) (hab : IsAbundant a) : SatisfiesGeneralizedVarnavides a := by
  obtain ⟨C, ε₁, hε₁_pos, hC⟩ := isAbundant_iff.mp hab
  obtain ⟨C_s, ε₂, hε₂_pos, hCs⟩ := isSparse_iff.mp (hab.isSparse hk ha)
  let c : ℝ := max C 1
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε₀ : ℝ := min (min ε₁ ε₂) (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min hε₁_pos hε₂_pos) (by norm_num)
  refine satisfiesGeneralizedVarnavides_iff.mpr ⟨c, hc_pos, ε₀, hε₀_pos, fun ε hε0 hε ↦ ?_⟩
  have hε_lt_ε₁ : ε < ε₁ := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε_lt_ε₂ : ε < ε₂ := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε_le_one : ε ≤ 1 := by linarith [hε.trans_le (min_le_right _ _)]
  have hεc_pos : 0 < ε ^ c := Real.rpow_pos_of_pos hε0 c
  have hεc_le_ε : ε ^ c ≤ ε :=
    (Real.rpow_le_rpow_of_exponent_ge hε0 hε_le_one (le_max_right C 1)).trans_eq
      (Real.rpow_one ε)
  have hεc_lt_ε₂ : ε ^ c < ε₂ := hεc_le_ε.trans_lt hε_lt_ε₂
  have hεc_le_one : ε ^ c ≤ 1 := hεc_le_ε.trans hε_le_one
  have hfin : turanThreshold a (ε ^ c) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCs (ε ^ c) hεc_pos hεc_lt_ε₂)
  have hne0 : turanThreshold a (ε ^ c) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_turanThreshold a (ε ^ c))).ne'
  refine ⟨hfin, ?_⟩
  have hpig : ENNReal.ofReal (1 / (ε ^ c)) ≤ turanThreshold a (ε ^ c) := by
    have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
    have hdiv : 1 / (ε ^ c) ≤ ((k - 1 : ℕ) : ℝ) / (ε ^ c) :=
      div_le_div_of_nonneg_right hk1 hεc_pos.le
    exact (ENNReal.ofReal_le_ofReal hdiv).trans
      (div_lt_turanThreshold a (by omega) hεc_pos hεc_le_one).le
  have hone_le_mul : 1 ≤ turanThreshold a (ε ^ c) * ENNReal.ofReal (ε ^ c) := by
    calc
      (1 : ℝ≥0∞) = ENNReal.ofReal ((1 / (ε ^ c)) * (ε ^ c)) := by
        rw [one_div_mul_cancel hεc_pos.ne', ENNReal.ofReal_one]
      _ = ENNReal.ofReal (1 / (ε ^ c)) * ENNReal.ofReal (ε ^ c) :=
        ENNReal.ofReal_mul (by positivity)
      _ ≤ turanThreshold a (ε ^ c) * ENNReal.ofReal (ε ^ c) :=
        mul_le_mul_of_nonneg_right hpig zero_le
  have hdiv_le : 1 / turanThreshold a (ε ^ c) ≤ ENNReal.ofReal (ε ^ c) :=
    (ENNReal.div_le_iff_le_mul (.inl hne0) (.inl hfin)).mpr (by rwa [mul_comm])
  have hεc_le_sup : ε ^ c ≤ supersatConst a ε :=
    (Real.rpow_le_rpow_of_exponent_ge hε0 hε_le_one (le_max_left C 1)).trans
      (hC ε hε0 hε_lt_ε₁)
  exact hdiv_le.trans (ENNReal.ofReal_le_ofReal hεc_le_sup)

/-- Every sparse invariant linear equation in `4` variables satisfies the generalized Varnavides
property. -/
theorem satisfiesGeneralizedVarnavides_of_isSparse_four {a : Fin 4 → ℤ} (ha : IsInvariantEq a)
    (hsparse : IsSparse a) : SatisfiesGeneralizedVarnavides a :=
  (isAbundant_of_isSparse_four ha hsparse).satisfiesGeneralizedVarnavides (by decide) ha

/-- Explicit quantitative supersaturation bound for Sidon's `4`-variable equation
`x₀ + x₁ - x₂ - x₃ = 0`: `(1 / 2) * ε ^ 24 ≤ supersatConst sidonEq ε` for all sufficiently small
`ε > 0`. -/
theorem supersatConst_sidonEq_ge :
    ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      (1 / 2 : ℝ) * ε ^ (24 : ℝ) ≤ supersatConst sidonEq ε := by
  obtain ⟨ε₁, hε₁, hbound⟩ :=
    supersatConst_ge_half_mul_rpow_eight isInvariantEq_sidonEq (C := 3)
      ⟨1 / 5, by norm_num, fun _ hε0 hε ↦ turanThreshold_sidonEq_le hε0 hε⟩
  exact ⟨ε₁, hε₁, fun ε hε0 hε ↦ by
    simpa [show (8 : ℝ) * 3 = 24 by norm_num] using hbound ε hε0 hε⟩

/-- Sidon's `4`-variable equation `x₀ + x₁ - x₂ - x₃ = 0` is abundant. -/
theorem isAbundant_sidonEq : IsAbundant sidonEq :=
  isAbundant_of_isSparse_four isInvariantEq_sidonEq isSparse_sidonEq

/-- Sidon's `4`-variable equation `x₀ + x₁ - x₂ - x₃ = 0` satisfies the generalized Varnavides
property. -/
theorem satisfiesGeneralizedVarnavides_sidonEq : SatisfiesGeneralizedVarnavides sidonEq :=
  satisfiesGeneralizedVarnavides_of_isSparse_four isInvariantEq_sidonEq isSparse_sidonEq

end Papers.arxiv_2405_09402
