module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Furusawa, Tomo Narahara, "On a
   certain identity for the cotangent zeta finite Dirichlet series and its application to the
   Berndt--Arakawa formula", arXiv:2412.05627, https://arxiv.org/abs/2412.05627. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05627.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.TotallyPositive

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Theorem
import TauCeti.NumberTheory.Height.Rat

/-!
# Convergence of Cotangent Zeta and Real Quadratic Units

This module establishes the absolute convergence of the cotangent zeta Dirichlet series
`ξ(s, α)` for real irrational algebraic `α` and `Re(s) > 1` (Section 1 of Furusawa and Narahara,
equation `\eqref{cot zeta}`), derives convergence of `ξ_k(2m - 1, α)` to `ξ(2m - 1, α)` for
`m ≥ 2` and oddness `ξ(2m - 1, -α) = -ξ(2m - 1, α)`, and proves the real quadratic field
lemmas and existence of a totally positive unit `η` and `V ∈ SL₂(ℤ)` with `c > 0` fixing
`(α, 1)ᵀ` (Theorem `\ref{ba formula}`).

## Main declarations

* `Papers.arxiv_2412_05627.summable_cotZeta_norm`: absolute convergence of `ξ(s, α)`.
* `Papers.arxiv_2412_05627.summable_cotZeta`, `summable_cotZetaOdd`,
  `tendsto_finiteCotZeta_cotZetaOdd`, `cotZetaOdd_neg`: convergence and oddness of `ξ(2m - 1, α)`.
* `Papers.arxiv_2412_05627.irrational_map_of_not_mem_range`, `isAlgebraic_map`,
  `pos_map_of_isTotallyPositive`: real embedding properties for number fields.
* `Papers.arxiv_2412_05627.exists_totallyPositiveUnit_sl2_of_realQuadratic`: existence of a
  totally positive unit `η` and matrix `V ∈ SL₂(ℤ)` with `V.1 1 0 > 0`.

## Source correspondence

* Section 1, `\eqref{cot zeta}`: `summable_cotZeta_norm`, `summable_cotZeta`.
* Subsection 1.2 & Theorem `\ref{ba formula}`: `summable_cotZetaOdd`,
  `tendsto_finiteCotZeta_cotZetaOdd`, `cotZetaOdd_neg`, `irrational_map_of_not_mem_range`,
  `isAlgebraic_map`, `pos_map_of_isTotallyPositive`,
  `exists_totallyPositiveUnit_sl2_of_realQuadratic`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped MatrixGroups Real Topology

open Filter NumberField

namespace Papers.arxiv_2412_05627

/-! ### Absolute convergence of `ξ(s, α)` via Roth's theorem -/

private noncomputable def roundRem (α : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * α - (round ((k : ℝ) * α) : ℝ)

private lemma roundRem_ne_zero {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 1 ≤ k) :
    roundRem α k ≠ 0 := by
  intro h0
  rw [roundRem, sub_eq_zero] at h0
  apply hα.ne_rat ((round ((k : ℝ) * α) : ℚ) / (k : ℚ))
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; rw [eq_div_iff hk0]; linarith

private lemma abs_cot_le_inv_two_mul_roundRem {α : ℝ} (hα : Irrational α) {k : ℕ}
    (hk : 1 ≤ k) : |Real.cot (Real.pi * (k : ℕ) * α)| ≤ 1 / (2 * |roundRem α k|) := by
  set m : ℤ := round ((k : ℝ) * α)
  set r : ℝ := roundRem α k
  have hr_pos : 0 < |r| := abs_pos.mpr (roundRem_ne_zero hα hk)
  have hr_le : |r| ≤ 1 / 2 := abs_sub_round ((k : ℝ) * α)
  have harg : Real.pi * (k : ℕ) * α = Real.pi * r + (m : ℝ) * Real.pi := by
    simp only [r, roundRem, m]; ring
  have hsin_eq : |Real.sin (Real.pi * (k : ℕ) * α)| = |Real.sin (Real.pi * r)| := by
    rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hsin_abs : |Real.sin (Real.pi * r)| = |Real.sin (Real.pi * |r|)| := by
    cases abs_choice r with
    | inl h => rw [h]
    | inr h => rw [h, mul_neg, Real.sin_neg, abs_neg]
  have hsin_lb : 2 * |r| ≤ |Real.sin (Real.pi * (k : ℕ) * α)| := by
    have h1 := Real.mul_le_sin (by positivity)
      (show Real.pi * |r| ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    have h2 : 2 / Real.pi * (Real.pi * |r|) = 2 * |r| := by field_simp
    calc 2 * |r| = 2 / Real.pi * (Real.pi * |r|) := h2.symm
      _ ≤ Real.sin (Real.pi * |r|) := h1
      _ ≤ |Real.sin (Real.pi * |r|)| := le_abs_self _
      _ = |Real.sin (Real.pi * (k : ℕ) * α)| := by rw [← hsin_abs, ← hsin_eq]
  rw [Real.cot_eq_cos_div_sin, abs_div]
  exact div_le_div₀ (by norm_num) (Real.abs_cos_le_one _) (by positivity) hsin_lb

private lemma roth_int_linear_lb {α : ℝ} (hα : Irrational α) {κ c : ℝ} (hκ : 2 < κ)
    (hc : 0 < c)
    (hroth : ∀ ξ : ℚ, (ξ : ℝ) ≠ α → c * Height.mulHeight₁ ξ ^ (-κ) ≤ |(ξ : ℝ) - α|)
    {p q : ℤ} (hq : q ≠ 0) (hdiff : |(q : ℝ) * α - (p : ℝ)| ≤ 1) :
    c * (|α| + 1) ^ (-κ) * |(q : ℝ)| ^ (1 - κ) ≤ |(q : ℝ) * α - (p : ℝ)| := by
  have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hq_abs_ge : 1 ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have hq_abs_pos : 0 < |(q : ℝ)| := by linarith
  set ξ : ℚ := (p : ℚ) / (q : ℚ)
  have hroth_ξ := hroth ξ (hα.ne_rat ξ).symm
  have hξ_diff : |(ξ : ℝ) - α| = |(q : ℝ) * α - (p : ℝ)| / |(q : ℝ)| := by
    have hcast : (ξ : ℝ) = (p : ℝ) / (q : ℝ) := by push_cast [ξ]; rfl
    rw [hcast, show (p : ℝ) / q - α = -(((q : ℝ) * α - p) / q) by field_simp; ring,
      abs_neg, abs_div]
  have hp_le : |(p : ℝ)| ≤ |(q : ℝ)| * (|α| + 1) := by
    have hp1 : |(p : ℝ)| ≤ |(q : ℝ) * α| + |(q : ℝ) * α - (p : ℝ)| := by
      calc |(p : ℝ)| = |(q : ℝ) * α - ((q : ℝ) * α - (p : ℝ))| := by ring_nf
        _ ≤ |(q : ℝ) * α| + |(q : ℝ) * α - (p : ℝ)| := abs_sub _ _
    rw [abs_mul] at hp1; nlinarith
  have hm_le : Height.mulHeight₁ ξ ≤ (|α| + 1) * |(q : ℝ)| :=
    (Rat.mulHeight₁_intCast_div_le p hq).trans
      (max_le (by linarith) (by nlinarith [abs_nonneg α]))
  have hm_pos : 0 < Height.mulHeight₁ ξ := by
    have hden : (1 : ℝ) ≤ (ξ.den : ℝ) := by exact_mod_cast ξ.pos
    linarith [Rat.den_le_mulHeight₁ ξ]
  have hrpow : (|α| + 1) ^ (-κ) * |(q : ℝ)| ^ (-κ) ≤ Height.mulHeight₁ ξ ^ (-κ) := by
    rw [← Real.mul_rpow (by positivity) hq_abs_pos.le]
    exact Real.rpow_le_rpow_of_nonpos hm_pos hm_le (by linarith)
  have hpow_eq : |(q : ℝ)| ^ (-κ) * |(q : ℝ)| = |(q : ℝ)| ^ (1 - κ) := by
    conv_lhs => rhs; rw [← Real.rpow_one |(q : ℝ)|]
    rw [← Real.rpow_add hq_abs_pos]; congr 1; ring
  calc c * (|α| + 1) ^ (-κ) * |(q : ℝ)| ^ (1 - κ)
      = c * ((|α| + 1) ^ (-κ) * |(q : ℝ)| ^ (-κ)) * |(q : ℝ)| := by rw [← hpow_eq]; ring
    _ ≤ c * Height.mulHeight₁ ξ ^ (-κ) * |(q : ℝ)| := by gcongr
    _ ≤ |(ξ : ℝ) - α| * |(q : ℝ)| := by gcongr
    _ = |(q : ℝ) * α - (p : ℝ)| := by rw [hξ_diff, div_mul_cancel₀ _ hq_abs_pos.ne']

private lemma sum_inv_le_harm {A : Finset ℕ} (hA_pos : ∀ t ∈ A, 1 ≤ t) {N : ℕ}
    (hA_card : A.card ≤ N) :
    ∑ t ∈ A, (1 : ℝ) / (t : ℝ) ≤ ∑ t ∈ Finset.Icc (1 : ℕ) N, (1 : ℝ) / (t : ℝ) := by
  set I := Finset.Icc (1 : ℕ) N
  have hsplitA : ∑ t ∈ A, (1 : ℝ) / (t : ℝ) =
      (∑ t ∈ A \ I, (1 : ℝ) / (t : ℝ)) + ∑ t ∈ A ∩ I, (1 : ℝ) / (t : ℝ) := by
    nth_rw 1 [← Finset.sdiff_union_inter A I]
    exact Finset.sum_union (Finset.disjoint_left.mpr fun t h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2)
  have hsplitI : ∑ t ∈ I, (1 : ℝ) / (t : ℝ) =
      (∑ t ∈ I \ A, (1 : ℝ) / (t : ℝ)) + ∑ t ∈ A ∩ I, (1 : ℝ) / (t : ℝ) := by
    nth_rw 1 [← Finset.sdiff_union_inter I A]
    rw [Finset.sum_union (Finset.disjoint_left.mpr fun t h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.inter_comm I A]
  rw [hsplitA, hsplitI]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hA_card), I]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcard_le : (A \ I).card ≤ (I \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A I
    have h2 := Finset.card_sdiff_add_card_inter I A
    rw [Finset.inter_comm I A] at h2
    have hI : I.card = N := by simp [I]
    omega
  have h_ub : ∑ t ∈ A \ I, (1 : ℝ) / (t : ℝ) ≤ ((A \ I).card : ℝ) * ((1 : ℝ) / N) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun t ht => ?_
    rw [Finset.mem_sdiff] at ht
    have ht_gt : N < t := by
      by_contra hle; exact ht.2 (Finset.mem_Icc.mpr ⟨hA_pos t ht.1, Nat.le_of_not_lt hle⟩)
    exact one_div_le_one_div_of_le hN_pos (by exact_mod_cast ht_gt.le)
  have h_lb : ((I \ A).card : ℝ) * ((1 : ℝ) / N) ≤ ∑ t ∈ I \ A, (1 : ℝ) / (t : ℝ) := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun t ht => by
      rw [Finset.mem_sdiff, Finset.mem_Icc] at ht
      exact one_div_le_one_div_of_le (by exact_mod_cast ht.1.1) (by exact_mod_cast ht.1.2)
  have hmid : ((A \ I).card : ℝ) * ((1 : ℝ) / N) ≤ ((I \ A).card : ℝ) * ((1 : ℝ) / N) := by
    gcongr
  linarith

private lemma sum_Icc_one_pow_two_inv_le (j : ℕ) :
    ∑ t ∈ Finset.Icc (1 : ℕ) (2 ^ j), (1 : ℝ) / (t : ℝ) ≤ (j : ℝ) + 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    set a : ℕ := 2 ^ j
    set b : ℕ := 2 ^ (j + 1)
    have hab_le : a ≤ b := by
      dsimp [a, b]; rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by norm_num)
    have hsplit : Finset.Icc (1 : ℕ) b = Finset.Icc (1 : ℕ) a ∪ Finset.Ioc a b := by
      ext t; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) a) (Finset.Ioc a b) :=
      Finset.disjoint_left.mpr fun t h1 h2 => by
        rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hcard : (Finset.Ioc a b).card = a := by
      rw [Nat.card_Ioc]; dsimp [a, b]; rw [pow_succ]; omega
    have hpos : (0 : ℝ) < (a : ℝ) := by positivity
    have hblock : ∑ t ∈ Finset.Ioc a b, (1 : ℝ) / (t : ℝ) ≤ 1 := by
      calc ∑ t ∈ Finset.Ioc a b, (1 : ℝ) / (t : ℝ)
          ≤ (Finset.Ioc a b).card • ((1 : ℝ) / (a : ℝ)) :=
            Finset.sum_le_card_nsmul _ _ _ fun t ht =>
              one_div_le_one_div_of_le hpos (by exact_mod_cast (Finset.mem_Ioc.mp ht).1.le)
        _ = 1 := by rw [hcard, nsmul_eq_mul, mul_one_div_cancel hpos.ne']
    push_cast; linarith

private lemma sum_sign_block_inv_roundRem_le {α κ c : ℝ} {j : ℕ} (hc : 0 < c)
    (hroth_single : ∀ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      c * (|α| + 1) ^ (-κ) * ((2 : ℝ) ^ (j + 1)) ^ (1 - κ) ≤ |roundRem α k|)
    (hroth_pair : ∀ k₁ ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      ∀ k₂ ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), k₁ ≠ k₂ →
        c * (|α| + 1) ^ (-κ) * ((2 : ℝ) ^ j) ^ (1 - κ) ≤ |roundRem α k₁ - roundRem α k₂|)
    {T : Finset ℕ} (hT_sub : T ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1))) {sgn : ℝ}
    (hsgn_abs : |sgn| = 1) (hsgn_pos : ∀ k ∈ T, 0 < sgn * roundRem α k) :
    ∑ k ∈ T, 1 / |roundRem α k| ≤
      (2 ^ (κ - 1) + (j : ℝ) + 1) / (c * (|α| + 1) ^ (-κ) * ((2 : ℝ) ^ j) ^ (1 - κ)) := by
  set c' : ℝ := c * (|α| + 1) ^ (-κ)
  have hc' : 0 < c' := by positivity
  set δ : ℝ := c' * ((2 : ℝ) ^ j) ^ (1 - κ)
  have hδ : 0 < δ := by positivity
  let idx : ℕ → ℕ := fun k => Nat.floor (sgn * roundRem α k / δ)
  have hidx_inj : Set.InjOn idx (T : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    have hsep := hroth_pair k₁ (hT_sub hk₁) k₂ (hT_sub hk₂) hne
    have hgap : 1 ≤ |sgn * roundRem α k₁ / δ - sgn * roundRem α k₂ / δ| := by
      rw [show sgn * roundRem α k₁ / δ - sgn * roundRem α k₂ / δ =
          sgn * (roundRem α k₁ - roundRem α k₂) / δ by ring,
        abs_div, abs_mul, hsgn_abs, one_mul, abs_of_pos hδ]
      exact (le_div_iff₀ hδ).mpr (by simpa [c', δ] using hsep)
    have ha1 := Nat.floor_le (div_nonneg (hsgn_pos k₁ hk₁).le hδ.le)
    have ha2 := Nat.lt_floor_add_one (sgn * roundRem α k₁ / δ)
    have hb1 := Nat.floor_le (div_nonneg (hsgn_pos k₂ hk₂).le hδ.le)
    have hb2 := Nat.lt_floor_add_one (sgn * roundRem α k₂ / δ)
    dsimp [idx] at heq; rw [← heq] at hb1 hb2
    have hlt1 : sgn * roundRem α k₁ / δ - sgn * roundRem α k₂ / δ < 1 := by linarith
    have hlt2 : -(sgn * roundRem α k₁ / δ - sgn * roundRem α k₂ / δ) < 1 := by linarith
    exact absurd hgap (not_le_of_gt (abs_lt.mpr ⟨by linarith, hlt1⟩))
  set T₀ := T.filter (fun k => idx k = 0)
  set T₁ := T.filter (fun k => 1 ≤ idx k)
  have hsplit : ∑ k ∈ T, 1 / |roundRem α k| =
      (∑ k ∈ T₀, 1 / |roundRem α k|) + ∑ k ∈ T₁, 1 / |roundRem α k| := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun k => idx k = 0)]
    congr 1; exact Finset.sum_congr (by ext k; simp [T₁]; omega) (fun _ _ => rfl)
  have hT₀_card : T₀.card ≤ 1 := Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ =>
    hidx_inj (Finset.mem_filter.mp hk₁).1 (Finset.mem_filter.mp hk₂).1
      (by rw [(Finset.mem_filter.mp hk₁).2, (Finset.mem_filter.mp hk₂).2])
  have hT₀_sum : ∑ k ∈ T₀, 1 / |roundRem α k| ≤ 2 ^ (κ - 1) / δ := by
    have hsingle : ∀ k ∈ T₀, 1 / |roundRem α k| ≤ 2 ^ (κ - 1) / δ := fun k hk => by
      have hk_lb := hroth_single k (hT_sub (Finset.mem_filter.mp hk).1)
      have hδ_eq : c' * ((2 : ℝ) ^ (j + 1)) ^ (1 - κ) = δ / 2 ^ (κ - 1) := by
        calc c' * ((2 : ℝ) ^ (j + 1)) ^ (1 - κ)
            = δ * (2 : ℝ) ^ (1 - κ) := by
              dsimp [δ]; rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity)]; ring
          _ = δ * (2 : ℝ) ^ (-(κ - 1)) := by congr 2; ring
          _ = δ / 2 ^ (κ - 1) := by rw [Real.rpow_neg (by norm_num), div_eq_mul_inv]
      calc 1 / |roundRem α k| ≤ 1 / (δ / 2 ^ (κ - 1)) :=
            one_div_le_one_div_of_le (by positivity) (by simpa [c', hδ_eq] using hk_lb)
        _ = 2 ^ (κ - 1) / δ := by rw [one_div, inv_div]
    calc ∑ k ∈ T₀, 1 / |roundRem α k| ≤ T₀.card • (2 ^ (κ - 1) / δ) :=
          Finset.sum_le_card_nsmul _ _ _ hsingle
      _ ≤ 1 • (2 ^ (κ - 1) / δ) := by rw [nsmul_eq_mul, nsmul_eq_mul]; gcongr
      _ = 2 ^ (κ - 1) / δ := by simp
  have hT₁_sum : ∑ k ∈ T₁, 1 / |roundRem α k| ≤ ((j : ℝ) + 1) / δ := by
    have hterm : ∀ k ∈ T₁, 1 / |roundRem α k| ≤ (1 / δ) * ((1 : ℝ) / (idx k : ℝ)) := by
      intro k hk
      have hpos_r := hsgn_pos k (Finset.mem_filter.mp hk).1
      have habs_eq : |roundRem α k| = sgn * roundRem α k := by
        rw [← one_mul |roundRem α k|, ← hsgn_abs, ← abs_mul, abs_of_pos hpos_r]
      have hfl : (idx k : ℝ) ≤ |roundRem α k| / δ :=
        habs_eq ▸ Nat.floor_le (div_nonneg hpos_r.le hδ.le)
      have hidx_pos : (0 : ℝ) < idx k := by exact_mod_cast (Finset.mem_filter.mp hk).2
      calc 1 / |roundRem α k| ≤ 1 / ((idx k : ℝ) * δ) :=
            one_div_le_one_div_of_le (mul_pos hidx_pos hδ) ((le_div_iff₀ hδ).mp hfl)
        _ = (1 / δ) * ((1 : ℝ) / (idx k : ℝ)) := by ring
    have hcard_T₁ : (T₁.image idx).card ≤ 2 ^ j :=
      Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans
        ((Finset.card_le_card hT_sub).trans (by rw [Nat.card_Ico, pow_succ]; omega)))
    have himg : ∑ k ∈ T₁, (1 : ℝ) / (idx k : ℝ) = ∑ t ∈ T₁.image idx, (1 : ℝ) / (t : ℝ) :=
      (Finset.sum_image (f := fun t : ℕ => (1 : ℝ) / (t : ℝ)) fun k₁ hk₁ k₂ hk₂ heq =>
        hidx_inj (Finset.filter_subset _ _ hk₁) (Finset.filter_subset _ _ hk₂) heq).symm
    have hpos_img : ∀ t ∈ T₁.image idx, 1 ≤ t := fun t ht => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht; exact (Finset.mem_filter.mp hk).2
    calc ∑ k ∈ T₁, 1 / |roundRem α k|
        ≤ (1 / δ) * ∑ k ∈ T₁, (1 : ℝ) / (idx k : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ = (1 / δ) * ∑ t ∈ T₁.image idx, (1 : ℝ) / (t : ℝ) := by rw [himg]
      _ ≤ (1 / δ) * ∑ t ∈ Finset.Icc (1 : ℕ) (2 ^ j), (1 : ℝ) / (t : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_inv_le_harm hpos_img hcard_T₁) (by positivity)
      _ ≤ (1 / δ) * ((j : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_pow_two_inv_le j) (by positivity)
      _ = ((j : ℝ) + 1) / δ := by ring
  rw [hsplit]
  calc (∑ k ∈ T₀, 1 / |roundRem α k|) + ∑ k ∈ T₁, 1 / |roundRem α k|
      ≤ 2 ^ (κ - 1) / δ + ((j : ℝ) + 1) / δ := add_le_add hT₀_sum hT₁_sum
    _ = (2 ^ (κ - 1) + (j : ℝ) + 1) / δ := by ring

private lemma sum_Ico_pow_two_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico 1 (2 ^ N), f k =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
    have h2 : 2 ^ N ≤ 2 ^ (N + 1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by norm_num)
    rw [← Finset.Ico_union_Ico_eq_Ico h1 h2,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (2 ^ N) (2 ^ (N + 1))),
      ih, Finset.sum_range_succ]

private lemma add_one_le_two_pow (N : ℕ) : N + 1 ≤ 2 ^ N := by
  induction N with | zero => norm_num | succ N ih => rw [pow_succ]; omega

/-- Absolute convergence of the cotangent zeta Dirichlet series `\eqref{cot zeta}` for
real irrational algebraic `α` and `Re(s) > 1`. -/
theorem summable_cotZeta_norm {α : ℝ} (hα_irr : Irrational α) (hα_alg : IsAlgebraic ℚ α)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      ‖(Real.cot (Real.pi * (n + 1 : ℕ) * α) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s‖) := by
  set σ : ℝ := s.re
  set κ : ℝ := 2 + (σ - 1) / 2
  have hκ : 2 < κ := by dsimp [κ]; linarith
  obtain ⟨c, hc, hroth⟩ := IsAlgebraic.exists_pos_mul_mulHeight₁_rpow_neg_le_abs_sub hα_alg hκ
  set c' : ℝ := c * (|α| + 1) ^ (-κ)
  have hc' : 0 < c' := by positivity
  let term : ℕ → ℝ := fun k => ‖(Real.cot (Real.pi * k * α) : ℂ) / (k : ℂ) ^ s‖
  set q₀ : ℝ := (2 : ℝ) ^ (κ - 1 - σ)
  have hq₀_pos : 0 < q₀ := by positivity
  have hq₀_norm : ‖q₀‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq₀_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by dsimp [κ]; linarith)
  let U : ℕ → ℝ := fun j => c'⁻¹ * (j : ℝ) * q₀ ^ j + c'⁻¹ * (2 ^ (κ - 1) + 1) * q₀ ^ j
  have hU_nonneg : ∀ j, 0 ≤ U j := fun j => by dsimp [U]; positivity
  have hU_sum : Summable U :=
    (((summable_pow_mul_geometric_of_norm_lt_one 1 hq₀_norm).mul_left c'⁻¹).add
      ((summable_pow_mul_geometric_of_norm_lt_one 0 hq₀_norm).mul_left
        (c'⁻¹ * (2 ^ (κ - 1) + 1)))).congr fun j => by simp [U, mul_assoc]
  have hblock : ∀ j : ℕ, ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), term k ≤ U j := fun j => by
    set S := Finset.Ico (2 ^ j) (2 ^ (j + 1))
    have hk_bound : ∀ k ∈ S, term k ≤ ((2 : ℝ) ^ j) ^ (-σ) / 2 * (1 / |roundRem α k|) := by
      intro k hk
      have hk1 : 1 ≤ k := le_trans (Nat.one_le_pow j 2 (by norm_num)) (Finset.mem_Ico.mp hk).1
      have hterm : term k = |Real.cot (Real.pi * k * α)| / (k : ℝ) ^ σ := by
        dsimp [term]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hk1)]
      have hcot := abs_cot_le_inv_two_mul_roundRem hα_irr hk1
      have hrpow_le : (k : ℝ) ^ (-σ) ≤ ((2 : ℝ) ^ j) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (Finset.mem_Ico.mp hk).1)
          (by linarith)
      rw [hterm, div_eq_inv_mul, ← Real.rpow_neg (by positivity)]
      calc (k : ℝ) ^ (-σ) * |Real.cot (Real.pi * (k : ℕ) * α)|
          ≤ ((2 : ℝ) ^ j) ^ (-σ) * (1 / (2 * |roundRem α k|)) := by gcongr
        _ = ((2 : ℝ) ^ j) ^ (-σ) / 2 * (1 / |roundRem α k|) := by ring
    have hroth_single : ∀ k ∈ S,
        c * (|α| + 1) ^ (-κ) * ((2 : ℝ) ^ (j + 1)) ^ (1 - κ) ≤ |roundRem α k| := by
      intro k hk
      have hk1 : 1 ≤ k := le_trans (Nat.one_le_pow j 2 (by norm_num)) (Finset.mem_Ico.mp hk).1
      have h1 := roth_int_linear_lb hα_irr hκ hc hroth (p := round ((k : ℝ) * α)) (q := k)
        (Int.natCast_ne_zero.mpr (by omega))
        (by simpa [roundRem] using (abs_sub_round ((k : ℝ) * α)).trans (by norm_num))
      have h2 : ((2 : ℝ) ^ (j + 1)) ^ (1 - κ) ≤ |(k : ℝ)| ^ (1 - κ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg k)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast (Finset.mem_Ico.mp hk).2.le) (by linarith)
      calc c * (|α| + 1) ^ (-κ) * ((2 : ℝ) ^ (j + 1)) ^ (1 - κ)
          ≤ c * (|α| + 1) ^ (-κ) * |((k : ℤ) : ℝ)| ^ (1 - κ) := by push_cast; gcongr
        _ ≤ |roundRem α k| := by simpa [roundRem] using h1
    have hroth_pair : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ ≠ k₂ →
        c * (|α| + 1) ^ (-κ) * ((2 : ℝ) ^ j) ^ (1 - κ) ≤
          |roundRem α k₁ - roundRem α k₂| := by
      intro k₁ hk₁ k₂ hk₂ hne
      rw [Finset.mem_Ico] at hk₁ hk₂
      set q : ℤ := (k₁ : ℤ) - (k₂ : ℤ)
      set p : ℤ := round ((k₁ : ℝ) * α) - round ((k₂ : ℝ) * α)
      have hdiff_eq : (q : ℝ) * α - (p : ℝ) = roundRem α k₁ - roundRem α k₂ := by
        simp only [q, p, roundRem]; push_cast; ring
      have hdiff_le : |(q : ℝ) * α - (p : ℝ)| ≤ 1 := by
        rw [hdiff_eq]
        calc |roundRem α k₁ - roundRem α k₂| ≤ |roundRem α k₁| + |roundRem α k₂| := abs_sub _ _
          _ ≤ 1 / 2 + 1 / 2 :=
              add_le_add (abs_sub_round ((k₁ : ℝ) * α)) (abs_sub_round ((k₂ : ℝ) * α))
          _ = 1 := by norm_num
      have h1 := roth_int_linear_lb hα_irr hκ hc hroth (by omega : q ≠ 0) hdiff_le
      have hq_le : |(q : ℝ)| ≤ (2 : ℝ) ^ j := by
        have hk1' : 2 ^ j ≤ k₁ ∧ k₁ < 2 * 2 ^ j := by simpa [pow_succ'] using hk₁
        have hk2' : 2 ^ j ≤ k₂ ∧ k₂ < 2 * 2 ^ j := by simpa [pow_succ'] using hk₂
        have hqZ : |q| ≤ ((2 ^ j : ℕ) : ℤ) := by
          rw [← Int.natCast_natAbs q]; exact_mod_cast (by dsimp [q]; omega : q.natAbs ≤ 2 ^ j)
        exact_mod_cast hqZ
      have h2 : ((2 : ℝ) ^ j) ^ (1 - κ) ≤ |(q : ℝ)| ^ (1 - κ) :=
        Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (Int.cast_ne_zero.mpr (by omega)))
          hq_le (by linarith)
      calc c * (|α| + 1) ^ (-κ) * ((2 : ℝ) ^ j) ^ (1 - κ)
          ≤ c * (|α| + 1) ^ (-κ) * |(q : ℝ)| ^ (1 - κ) := by gcongr
        _ ≤ |(q : ℝ) * α - (p : ℝ)| := h1
        _ = |roundRem α k₁ - roundRem α k₂| := by rw [hdiff_eq]
    set S_pos := S.filter (fun k => 0 < roundRem α k)
    set S_neg := S.filter (fun k => roundRem α k < 0)
    have hS_split : ∑ k ∈ S, 1 / |roundRem α k| =
        (∑ k ∈ S_pos, 1 / |roundRem α k|) + ∑ k ∈ S_neg, 1 / |roundRem α k| := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun k => 0 < roundRem α k)]
      congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k; simp only [Finset.mem_filter, S_neg]
      exact ⟨fun ⟨hkS, hle⟩ => ⟨hkS, lt_of_le_of_ne (not_lt.mp hle)
        (roundRem_ne_zero hα_irr (le_trans (Nat.one_le_pow j 2 (by norm_num))
          (Finset.mem_Ico.mp hkS).1))⟩, fun ⟨hkS, hlt⟩ => ⟨hkS, not_lt.mpr hlt.le⟩⟩
    have hpos_sum := sum_sign_block_inv_roundRem_le hc hroth_single hroth_pair
      (Finset.filter_subset (fun k => 0 < roundRem α k) S) (sgn := 1) (by norm_num)
      fun k hk => by simpa using (Finset.mem_filter.mp hk).2
    have hneg_sum := sum_sign_block_inv_roundRem_le hc hroth_single hroth_pair
      (Finset.filter_subset (fun k => roundRem α k < 0) S) (sgn := -1) (by norm_num)
      fun k hk => by have := (Finset.mem_filter.mp hk).2; linarith
    have hpow_q : ((2 : ℝ) ^ j) ^ (-σ) / ((2 : ℝ) ^ j) ^ (1 - κ) = q₀ ^ j := by
      rw [← Real.rpow_sub (by positivity), show -σ - (1 - κ) = κ - 1 - σ by ring,
        ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast q₀ j]
      dsimp [q₀]; rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
    calc ∑ k ∈ S, term k
        ≤ ((2 : ℝ) ^ j) ^ (-σ) / 2 * ∑ k ∈ S, 1 / |roundRem α k| := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hk_bound
      _ ≤ ((2 : ℝ) ^ j) ^ (-σ) / 2 *
            (2 * ((2 ^ (κ - 1) + (j : ℝ) + 1) / (c' * ((2 : ℝ) ^ j) ^ (1 - κ)))) := by
          rw [hS_split]; gcongr; linarith
      _ = c'⁻¹ * (((2 : ℝ) ^ j) ^ (-σ) / ((2 : ℝ) ^ j) ^ (1 - κ)) *
            (2 ^ (κ - 1) + (j : ℝ) + 1) := by ring
      _ = U j := by rw [hpow_q]; dsimp [U]; ring
  refine summable_of_sum_range_le (c := ∑' j : ℕ, U j) (fun n => norm_nonneg _) (fun N => ?_)
  have hshift :
      ∑ n ∈ Finset.range N,
          ‖(Real.cot (Real.pi * (n + 1 : ℕ) * α) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s‖ =
        ∑ k ∈ Finset.Ico 1 (N + 1), term k := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      conv_rhs =>
        rw [Nat.Ico_succ_right_eq_insert_Ico (by omega : 1 ≤ N + 1),
          Finset.sum_insert Finset.right_notMem_Ico]
      rw [add_comm]
  rw [hshift]
  calc ∑ k ∈ Finset.Ico 1 (N + 1), term k
      ≤ ∑ k ∈ Finset.Ico 1 (2 ^ N), term k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (add_one_le_two_pow N))
          (fun _ _ _ => norm_nonneg _)
    _ = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), term k :=
        sum_Ico_pow_two_eq N term
    _ ≤ ∑ j ∈ Finset.range N, U j := Finset.sum_le_sum (fun j _ => hblock j)
    _ ≤ ∑' j : ℕ, U j := hU_sum.sum_le_tsum (Finset.range N) (fun j _ => hU_nonneg j)

/-- Convergence of the cotangent zeta series `ξ(s, α)` for real irrational algebraic `α` and
`Re(s) > 1`. -/
theorem summable_cotZeta {α : ℝ} (hα_irr : Irrational α) (hα_alg : IsAlgebraic ℚ α)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      (Real.cot (Real.pi * (n + 1 : ℕ) * α) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) :=
  Summable.of_norm (summable_cotZeta_norm hα_irr hα_alg hs)

/-- Convergence of the odd-integer cotangent zeta series `ξ(2m - 1, α)` for `m ≥ 2` and real
irrational algebraic `α`. -/
theorem summable_cotZetaOdd {α : ℝ} (hα_irr : Irrational α) (hα_alg : IsAlgebraic ℚ α)
    {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun n : ℕ =>
      Real.cot (Real.pi * (n + 1 : ℕ) * α) / ((n + 1 : ℕ) : ℝ) ^ (2 * m - 1)) := by
  have hs : 1 < ((2 * m - 1 : ℕ) : ℂ).re := by
    rw [show ((2 * m - 1 : ℕ) : ℂ).re = ((2 * m - 1 : ℕ) : ℝ) by simp]
    exact_mod_cast (by omega : 1 < 2 * m - 1)
  rw [← Complex.summable_ofReal]
  exact (summable_cotZeta hα_irr hα_alg hs).congr fun n => by simp

/-- The finite cotangent partial sums `ξ_k(2m - 1, α)` converge to `ξ(2m - 1, α)` as `k → ∞`
for `m ≥ 2` and real irrational algebraic `α`. -/
theorem tendsto_finiteCotZeta_cotZetaOdd {α : ℝ} (hα_irr : Irrational α)
    (hα_alg : IsAlgebraic ℚ α) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun k : ℕ => finiteCotZeta k m α) atTop (𝓝 (cotZetaOdd m α)) := by
  have hfun : (fun k : ℕ => finiteCotZeta k m α) =
      fun k : ℕ => ∑ n ∈ Finset.range k,
        Real.cot (Real.pi * (n + 1 : ℕ) * α) / ((n + 1 : ℕ) : ℝ) ^ (2 * m - 1) := by
    ext k; exact finiteCotZeta_eq_sum_range k m α
  rw [hfun, cotZetaOdd_def]
  exact (summable_cotZetaOdd hα_irr hα_alg hm).hasSum.tendsto_sum_nat

/-- Oddness of `ξ(2m - 1, α)` with respect to `α`: `ξ(2m - 1, -α) = -ξ(2m - 1, α)`. -/
theorem cotZetaOdd_neg (m : ℕ) (α : ℝ) : cotZetaOdd m (-α) = -cotZetaOdd m α := by
  simp only [cotZetaOdd_def]
  have hcot : ∀ x : ℝ, Real.cot (-x) = -Real.cot x := fun x => by
    rw [Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg, Real.cot_eq_cos_div_sin]
  rw [show (fun n : ℕ =>
      Real.cot (Real.pi * (n + 1 : ℕ) * (-α)) / ((n + 1 : ℕ) : ℝ) ^ (2 * m - 1)) =
      fun n : ℕ =>
        -(Real.cot (Real.pi * (n + 1 : ℕ) * α) / ((n + 1 : ℕ) : ℝ) ^ (2 * m - 1)) from
    funext fun n => by rw [mul_neg, hcot, neg_div], tsum_neg]

/-! ### Real quadratic fields and existence of totally positive unit + `SL₂(ℤ)` matrix -/

/-- The image of `α ∉ ℚ` under any embedding `σ : F →+* ℝ` is irrational. -/
theorem irrational_map_of_not_mem_range {F : Type*} [Field F] [CharZero F] (σ : F →+* ℝ)
    {α : F} (hα : α ∉ Set.range (algebraMap ℚ F)) : Irrational (σ α) := by
  rw [irrational_iff_ne_rational]
  intro p q _ hσ
  apply hα
  refine ⟨(p : ℚ) / (q : ℚ), σ.injective ?_⟩
  rw [map_div₀, map_intCast, map_intCast, map_div₀, map_intCast, map_intCast, hσ]

/-- Every element of a number field is algebraic over `ℚ` under any real embedding
`σ : F →+* ℝ`. -/
theorem isAlgebraic_map {F : Type*} [Field F] [NumberField F] (σ : F →+* ℝ) (x : F) :
    IsAlgebraic ℚ (σ x) := by
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
  refine ⟨p, hp0, ?_⟩
  have hcomp : σ.comp (algebraMap ℚ F) = algebraMap ℚ ℝ := Subsingleton.elim _ _
  have hσ := congrArg σ hp
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp, map_zero] at hσ
  simpa [Polynomial.aeval_def] using hσ

/-- Any real embedding `σ : F →+* ℝ` sends a totally positive element of `F` to a positive
real number. -/
theorem pos_map_of_isTotallyPositive {F : Type*} [Field F] (σ : F →+* ℝ)
    {x : F} (hx : NumberField.IsTotallyPositive x) : 0 < σ x := by
  set φ : F →+* ℂ := Complex.ofRealHom.comp σ
  have hφ_real : ComplexEmbedding.IsReal φ := by
    rw [ComplexEmbedding.isReal_iff]; ext y; simp [φ, ComplexEmbedding.conjugate]
  set w : InfinitePlace F := InfinitePlace.mk φ
  have hw : w.IsReal := InfinitePlace.isReal_mk_iff.mpr hφ_real
  have hpos := (NumberField.isTotallyPositive_iff.mp hx) w hw
  have hemb : (InfinitePlace.embedding_of_isReal hw x : ℂ) = (σ x : ℂ) := by
    rw [InfinitePlace.embedding_of_isReal_apply]
    have hw_emb := InfinitePlace.embedding_mk_eq_of_isReal hφ_real
    simp only [w] at hw_emb ⊢; rw [hw_emb]; rfl
  rwa [Complex.ofReal_inj.mp hemb] at hpos

private lemma linearIndependent_pair_one {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : α ∉ Set.range (algebraMap ℚ F)) : LinearIndependent ℚ ![α, (1 : F)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Algebra.smul_def, mul_one] at hg
  have hg0 : g 0 = 0 := by
    by_contra h0; apply hα; refine ⟨-g 1 / g 0, ?_⟩
    rw [map_div₀, map_neg, div_eq_iff (by simpa using h0)]; linear_combination -hg
  have hg1 : g 1 = 0 := by
    rw [hg0, map_zero, zero_mul, zero_add] at hg
    exact (RingHom.injective (algebraMap ℚ F)) (by simpa using hg)
  fin_cases i <;> assumption

private lemma pair_int_unique {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : α ∉ Set.range (algebraMap ℚ F)) {a₁ b₁ a₂ b₂ : ℤ}
    (h : (a₁ : F) * α + (b₁ : F) = (a₂ : F) * α + (b₂ : F)) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne; apply hα; refine ⟨((b₂ - b₁ : ℤ) : ℚ) / ((a₁ - a₂ : ℤ) : ℚ), ?_⟩
    have hden : ((a₁ - a₂ : ℤ) : F) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    rw [map_div₀, map_intCast, map_intCast, div_eq_iff hden]; push_cast; linear_combination -h
  exact ⟨ha, by rw [ha] at h; exact_mod_cast add_left_cancel h⟩

private lemma exists_denom_clear_realQuadratic {F : Type*} [Field F] [NumberField F]
    {α : F} (b : Module.Basis (Fin 2) ℚ F) (hb0 : b 0 = α) (hb1 : b 1 = 1) :
    ∃ M : ℤ, 0 < M ∧ ∀ y : 𝓞 F,
      (∃ p q : ℤ, (M : F) * algebraMap (𝓞 F) F y = (p : F) * α + (q : F)) ∧
      (∃ p q : ℤ, (M : F) * (α * algebraMap (𝓞 F) F y) = (p : F) * α + (q : F)) := by
  let bO := NumberField.RingOfIntegers.basis F
  let fM : Module.Free.ChooseBasisIndex ℤ (𝓞 F) → Fin 2 → ℤ := fun j i =>
    ((b.repr (algebraMap (𝓞 F) F (bO j)) i).den : ℤ) *
      ((b.repr (α * algebraMap (𝓞 F) F (bO j)) i).den : ℤ)
  refine ⟨∏ j, ∏ i : Fin 2, fM j i, Finset.prod_pos fun j _ => Finset.prod_pos fun i _ =>
    mul_pos (by exact_mod_cast (b.repr _ i).pos) (by exact_mod_cast (b.repr _ i).pos), ?_⟩
  set M : ℤ := ∏ j, ∏ i : Fin 2, fM j i
  have hfM_dvd : ∀ j i, fM j i ∣ M := fun j i =>
    dvd_trans (Finset.dvd_prod_of_mem (fM j) (Finset.mem_univ i))
      (Finset.dvd_prod_of_mem (fun j => ∏ i : Fin 2, fM j i) (Finset.mem_univ j))
  have hM_scale : ∀ z : F,
      (∀ j (i : Fin 2), ((b.repr (z * algebraMap (𝓞 F) F (bO j)) i).den : ℤ) ∣ M) →
      ∀ y : 𝓞 F, ∃ p q : ℤ, (M : F) * (z * algebraMap (𝓞 F) F y) = (p : F) * α + (q : F) := by
    intro z hz y
    have h_clear : ∀ j, ∃ p q : ℤ,
        (M : F) * (z * algebraMap (𝓞 F) F (bO j)) = (p : F) * α + (q : F) := fun j => by
      set x := z * algebraMap (𝓞 F) F (bO j)
      have hmul_int : ∀ i : Fin 2, ∃ w : ℤ, (M : ℚ) * b.repr x i = (w : ℚ) := fun i => by
        obtain ⟨k, hk⟩ := hz j i
        refine ⟨k * (b.repr x i).num, ?_⟩
        have hden0 : ((b.repr x i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (b.repr x i).den_nz
        calc (M : ℚ) * b.repr x i = (k : ℚ) * ((b.repr x i).den : ℚ) * b.repr x i := by
              rw [hk]; push_cast; ring
          _ = (k : ℚ) * ((b.repr x i).den : ℚ) * ((b.repr x i).num / (b.repr x i).den) := by
              rw [Rat.num_div_den]
          _ = ((k * (b.repr x i).num : ℤ) : ℚ) := by field_simp; push_cast; rfl
      obtain ⟨p, hp⟩ := hmul_int 0; obtain ⟨q, hq⟩ := hmul_int 1
      refine ⟨p, q, ?_⟩
      have hx_sum : x = (b.repr x 0) • α + (b.repr x 1) • 1 := by
        have := (b.sum_repr x).symm; rw [Fin.sum_univ_two, hb0, hb1] at this; exact this
      calc (M : F) * x = (M : F) * ((b.repr x 0) • α + (b.repr x 1) • 1) := by
            conv_lhs => rw [hx_sum]
        _ = (algebraMap ℚ F ((M : ℚ) * b.repr x 0)) * α +
              algebraMap ℚ F ((M : ℚ) * b.repr x 1) := by
            simp only [Algebra.smul_def, map_mul, map_intCast]; ring
        _ = (p : F) * α + (q : F) := by rw [hp, hq]; simp
    choose p_j q_j hpq_j using h_clear
    refine ⟨∑ j, bO.repr y j * p_j j, ∑ j, bO.repr y j * q_j j, ?_⟩
    have hy_sum : y = ∑ j, bO.repr y j • bO j := (bO.sum_repr y).symm
    calc (M : F) * (z * algebraMap (𝓞 F) F y)
        = (M : F) * (z * algebraMap (𝓞 F) F (∑ j, bO.repr y j • bO j)) := by
          conv_lhs => rw [hy_sum]
      _ = ∑ j, ((bO.repr y j : ℤ) : F) * ((M : F) * (z * algebraMap (𝓞 F) F (bO j))) := by
          simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, ((bO.repr y j : ℤ) : F) * ((p_j j : F) * α + (q_j j : F)) :=
          Finset.sum_congr rfl fun j _ => by rw [hpq_j j]
      _ = ((∑ j, bO.repr y j * p_j j : ℤ) : F) * α + ((∑ j, bO.repr y j * q_j j : ℤ) : F) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
            Int.cast_sum, Int.cast_mul]
  exact fun y => ⟨by simpa using hM_scale 1 (fun j i => by
    simpa [fM] using dvd_trans (dvd_mul_right _ _) (hfM_dvd j i)) y,
    hM_scale α (fun j i => dvd_trans (dvd_mul_left _ _) (hfM_dvd j i)) y⟩

/-- For any real quadratic field `F` and `α ∈ F \ ℚ`, there exist a totally positive integer unit
`η` and a matrix `V ∈ SL₂(ℤ)` with `V.1 1 0 > 0` such that `η α = a α + b` and `η = c α + d`. -/
theorem exists_totallyPositiveUnit_sl2_of_realQuadratic
    {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hdeg : Module.finrank ℚ F = 2) {α : F} (hα : α ∉ Set.range (algebraMap ℚ F)) :
    ∃ (η : (𝓞 F)ˣ) (V : Matrix.SpecialLinearGroup (Fin 2) ℤ),
      η ∈ NumberField.totallyPositiveIntegerUnits (K := F) ∧
      0 < V.1 1 0 ∧
      (algebraMap (𝓞 F) F (η : 𝓞 F)) * α = (V.1 0 0 : F) * α + (V.1 0 1 : F) ∧
      (algebraMap (𝓞 F) F (η : 𝓞 F)) = (V.1 1 0 : F) * α + (V.1 1 1 : F) := by
  have hrank : Units.rank F = 1 := by
    have := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces F
    have := IsTotallyReal.nrComplexPlaces_eq_zero F
    have := IsTotallyReal.finrank F
    change Fintype.card (InfinitePlace F) - 1 = 1; omega
  let i₀ : Fin (Units.rank F) := ⟨0, by omega⟩
  let u : (𝓞 F)ˣ := Units.fundSystem F i₀
  have hu_not_torsion : u ∉ Units.torsion F := fun hu =>
    (Units.basisUnitLattice F).ne_zero i₀ (Subtype.ext <| by
      simpa [u, Units.logEmbedding_fundSystem] using
        Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff.mpr hu)
  let u₀ : (𝓞 F)ˣ := u ^ 2
  have hu₀_tp : u₀ ∈ NumberField.totallyPositiveIntegerUnits (K := F) :=
    NumberField.sq_mem_totallyPositiveIntegerUnits u
  have hu₀_pow_ne_one : ∀ k : ℕ, 1 ≤ k → u₀ ^ k ≠ 1 := fun k hk hpow => by
    apply hu_not_torsion; rw [Units.mem_torsion]; intro w
    have hpow2 : u ^ (2 * k) = 1 := by simpa [u₀, pow_mul] using hpow
    have hw_pow : w (u : F) ^ (2 * k) = 1 := by
      rw [← map_pow, ← Units.coe_pow, hpow2, Units.coe_one, map_one]
    exact (pow_eq_one_iff_of_nonneg (apply_nonneg w (u : F)) (by omega)).mp hw_pow
  let b : Module.Basis (Fin 2) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pair_one hα) (by simp [hdeg])
  have hb0 : b 0 = α := by dsimp [b]; rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  have hb1 : b 1 = 1 := by dsimp [b]; rw [coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  obtain ⟨M, hM_pos, hM_clear⟩ := exists_denom_clear_realQuadratic b hb0 hb1
  let I : Ideal (𝓞 F) := Ideal.span {(M : 𝓞 F)}
  have hI_ne : I ≠ ⊥ := fun hbot => hM_pos.ne' (by
    have hM0 : (M : 𝓞 F) = 0 := by
      rw [← Ideal.mem_bot, ← hbot]; exact Ideal.subset_span (Set.mem_singleton _)
    simpa using congrArg (algebraMap (𝓞 F) F) hM0)
  have hfq : Ring.HasFiniteQuotients (𝓞 F) := Ring.HasFiniteQuotients.of_module_finite ℤ (𝓞 F)
  have hfin_quot : Finite (𝓞 F ⧸ I) := hfq.finiteQuotient hI_ne
  have hfin_units : Finite (𝓞 F ⧸ I)ˣ := Finite.of_injective Units.val Units.val_injective
  let φ : (𝓞 F)ˣ →* (𝓞 F ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom
  let k : ℕ := orderOf (φ u₀)
  have hk_pos : 1 ≤ k := orderOf_pos (φ u₀)
  let η : (𝓞 F)ˣ := u₀ ^ k
  have hη_tp : η ∈ NumberField.totallyPositiveIntegerUnits (K := F) := pow_mem hu₀_tp k
  have hη_ne_one : η ≠ 1 := hu₀_pow_ne_one k hk_pos
  have hφ_η : φ η = 1 := by dsimp [η, k]; rw [map_pow, pow_orderOf_eq_one]
  have hφ_ηinv : φ η⁻¹ = 1 := by rw [map_inv, hφ_η, inv_one]
  have hcong_eq : ∀ z : (𝓞 F)ˣ, φ z = 1 →
      ∃ p q r s : ℤ,
        algebraMap (𝓞 F) F (z : 𝓞 F) * α = (p : F) * α + (q : F) ∧
        algebraMap (𝓞 F) F (z : 𝓞 F) = (r : F) * α + (s : F) := fun z hz => by
    have hq : Ideal.Quotient.mk I (z : 𝓞 F) = Ideal.Quotient.mk I 1 := by
      simpa [φ] using congrArg Units.val hz
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq)
    have hz_eq : algebraMap (𝓞 F) F (z : 𝓞 F) = 1 + (M : F) * algebraMap (𝓞 F) F y := by
      simpa using congrArg (algebraMap (𝓞 F) F) (show (z : 𝓞 F) = 1 + (M : 𝓞 F) * y by
        linear_combination hy)
    obtain ⟨⟨p₂, q₂, hpq₂⟩, ⟨p₁, q₁, hpq₁⟩⟩ := hM_clear y
    refine ⟨1 + p₁, q₁, p₂, 1 + q₂, ?_, ?_⟩
    · calc algebraMap (𝓞 F) F (z : 𝓞 F) * α
          = α + (M : F) * (α * algebraMap (𝓞 F) F y) := by rw [hz_eq]; ring
        _ = ((1 + p₁ : ℤ) : F) * α + (q₁ : F) := by rw [hpq₁]; push_cast; ring
    · calc algebraMap (𝓞 F) F (z : 𝓞 F) = 1 + (M : F) * algebraMap (𝓞 F) F y := hz_eq
        _ = (p₂ : F) * α + ((1 + q₂ : ℤ) : F) := by rw [hpq₂]; push_cast; ring
  let ηF : F := algebraMap (𝓞 F) F (η : 𝓞 F)
  let ηinvF : F := algebraMap (𝓞 F) F ((η⁻¹ : (𝓞 F)ˣ) : 𝓞 F)
  have hηF_mul : ηF * ηinvF = 1 := by
    dsimp [ηF, ηinvF]; rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hηinvF_mul : ηinvF * ηF = 1 := by rw [mul_comm, hηF_mul]
  obtain ⟨a, b₁, c, d, hab, hcd⟩ := hcong_eq η hφ_η
  obtain ⟨a', b', c', d', hab', hcd'⟩ := hcong_eq η⁻¹ hφ_ηinv
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![a, b₁; c, d]
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![a', b'; c', d']
  have hAB : A * B = 1 := by
    have hrow0 : ((a * a' + b₁ * c' : ℤ) : F) * α + ((a * b' + b₁ * d' : ℤ) : F) =
        ((1 : ℤ) : F) * α + ((0 : ℤ) : F) := by
      calc ((a * a' + b₁ * c' : ℤ) : F) * α + ((a * b' + b₁ * d' : ℤ) : F)
          = (a : F) * (ηinvF * α) + (b₁ : F) * ηinvF := by
            dsimp [ηinvF]; rw [hab', hcd']; push_cast; ring
        _ = ηinvF * (ηF * α) := by dsimp [ηF]; rw [hab]; ring
        _ = ((1 : ℤ) : F) * α + ((0 : ℤ) : F) := by rw [← mul_assoc, hηinvF_mul, one_mul]; simp
    have hrow1 : ((c * a' + d * c' : ℤ) : F) * α + ((c * b' + d * d' : ℤ) : F) =
        ((0 : ℤ) : F) * α + ((1 : ℤ) : F) := by
      calc ((c * a' + d * c' : ℤ) : F) * α + ((c * b' + d * d' : ℤ) : F)
          = (c : F) * (ηinvF * α) + (d : F) * ηinvF := by
            dsimp [ηinvF]; rw [hab', hcd']; push_cast; ring
        _ = ηinvF * ηF := by dsimp [ηF]; rw [hcd]; ring
        _ = ((0 : ℤ) : F) * α + ((1 : ℤ) : F) := by rw [hηinvF_mul]; simp
    obtain ⟨h00, h01⟩ := pair_int_unique hα hrow0
    obtain ⟨h10, h11⟩ := pair_int_unique hα hrow1
    ext i j; fin_cases i <;> fin_cases j
    · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two] using h00
    · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two] using h01
    · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two] using h10
    · simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two] using h11
  have hdet_pm : A.det = 1 ∨ A.det = -1 :=
    (Int.mul_eq_one_iff_eq_one_or_neg_one.mp
      (by rw [← Matrix.det_mul, hAB, Matrix.det_one])).imp (·.1) (·.1)
  have hnorm_eq : Algebra.norm ℚ ηF = (A.det : ℚ) := by
    rw [Algebra.norm_eq_matrix_det b ηF]
    have hleft : Algebra.leftMulMatrix b ηF = (A.map (Int.castRingHom ℚ)).transpose := by
      ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.transpose_apply, Matrix.map_apply]
      fin_cases j
      · dsimp
        have h0 : ηF * b 0 = (a : ℚ) • b 0 + (b₁ : ℚ) • b 1 := by
          rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, mul_one, map_intCast, map_intCast]
          exact hab
        rw [h0, map_add, map_smul, map_smul, b.repr_self, b.repr_self]; fin_cases i <;> simp [A]
      · dsimp
        have h1 : ηF * b 1 = (c : ℚ) • b 0 + (d : ℚ) • b 1 := by
          rw [hb0, hb1, mul_one, Algebra.smul_def, Algebra.smul_def, mul_one, map_intCast,
            map_intCast]; exact hcd
        rw [h1, map_add, map_smul, map_smul, b.repr_self, b.repr_self]; fin_cases i <;> simp [A]
    rw [hleft, Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have hnorm_pos : 0 < Algebra.norm ℚ ηF :=
    NumberField.norm_pos_of_isTotallyPositive (Units.coe_ne_zero η)
      (NumberField.mem_totallyPositiveIntegerUnits.mp hη_tp)
  have hdet_one : A.det = 1 := by
    have hdet_pos : (0 : ℚ) < A.det := hnorm_eq ▸ hnorm_pos
    rcases hdet_pm with h1 | hm1
    · exact h1
    · exfalso; linarith [show (A.det : ℚ) = -1 by exact_mod_cast hm1]
  let V₀ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨A, hdet_one⟩
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hη_rat : ηF = algebraMap ℚ F (d : ℚ) := by simpa [hc0] using hcd
    have hd_sq : d ^ 2 = 1 := by
      exact_mod_cast (show (d : ℚ) ^ 2 = 1 by
        rw [← hdeg, ← Algebra.norm_algebraMap (S := F) (d : ℚ), ← hη_rat, hnorm_eq, hdet_one]
        norm_num)
    rcases sq_eq_one_iff.mp hd_sq with rfl | rfl
    · exact hη_ne_one (by simpa [ηF] using hη_rat)
    · obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
      have hw : w.IsReal := IsTotallyReal.isReal w
      have hpos := (NumberField.isTotallyPositive_iff.mp
        (NumberField.mem_totallyPositiveIntegerUnits.mp hη_tp)) w hw
      have hneg : InfinitePlace.embedding_of_isReal hw ηF = -1 := by
        rw [show ηF = -1 by simpa using hη_rat, map_neg, map_one]
      linarith
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · have hinv : (V₀⁻¹).1 = !![d, -b₁; -c, a] := by
      rw [Matrix.SpecialLinearGroup.coe_inv]; simp [V₀, A, Matrix.adjugate_fin_two_of]
    have hdet_eq : a * d - b₁ * c = 1 := by simpa [A, Matrix.det_fin_two] using hdet_one
    have hηF_ne : ηF ≠ 0 := Units.coe_ne_zero η
    refine ⟨η⁻¹, V₀⁻¹, inv_mem hη_tp, by rw [hinv]; simpa using hc_neg, ?_, ?_⟩
    · rw [hinv]; apply mul_left_cancel₀ hηF_ne
      calc ηF * (ηinvF * α) = ((a * d - b₁ * c : ℤ) : F) * α := by
            rw [← mul_assoc, hηF_mul, one_mul, hdet_eq]; simp
        _ = (d : F) * (ηF * α) - (b₁ : F) * ηF := by dsimp [ηF]; rw [hab, hcd]; push_cast; ring
        _ = ηF * (((!![d, -b₁; -c, a] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : F) * α +
              ((!![d, -b₁; -c, a] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : F)) := by simp; ring
    · rw [hinv]; apply mul_left_cancel₀ hηF_ne
      calc ηF * ηinvF = ((a * d - b₁ * c : ℤ) : F) := by rw [hηF_mul, hdet_eq]; simp
        _ = -(c : F) * (ηF * α) + (a : F) * ηF := by dsimp [ηF]; rw [hab, hcd]; push_cast; ring
        _ = ηF * (((!![d, -b₁; -c, a] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : F) * α +
              ((!![d, -b₁; -c, a] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : F)) := by simp; ring
  · exact ⟨η, V₀, hη_tp, by simpa [V₀, A] using hc_pos,
      by simpa [V₀, A, ηF] using hab, by simpa [V₀, A, ηF] using hcd⟩

end Papers.arxiv_2412_05627
