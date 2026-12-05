module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Jaber, Shachar Lovett, Anthony
   Ostuni, "Strong Bounds for Skew-Corner-Free Sets", arXiv:2404.07380,
   https://arxiv.org/abs/2404.07380. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.BohrConvolution
public import Papers.arxiv_2404_07380.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact Dependent Random Choice Sifting and General Robust Witness Lemma

Formalizes exact dependent random choice sifting (`lem:sifting`, Bloom–Sisask 2023 Lemma 8,
`ostuni_2025.tex:535-544`) and the general localized robust witness lemma
(`lem:robust_witness_gen`, `ostuni_2025.tex:551-600`) for `arXiv:2404.07380`.
All results use only standard Lean axioms.
-/

public section

open Finset AddChar
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07380

/-! ### Exact Dependent Random Choice Sifting (`lem:sifting`) -/

section ExactSifting

private lemma one_sub_pow_le_of_log {t r : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hr0 : 0 < r)
    {n : ℕ} (hn : Real.log r⁻¹ / t ≤ n) : (1 - t) ^ n ≤ r := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-t)
  have hpow : (1 - t) ^ n ≤ Real.exp (-(n * t)) :=
    calc (1 - t) ^ n ≤ Real.exp (-t) ^ n := pow_le_pow_left₀ (by linarith) h1 n
      _ = Real.exp (-t) ^ (n : ℝ) := (Real.rpow_natCast _ n).symm
      _ = Real.exp ((-t) * n) := (Real.exp_mul (-t) n).symm
      _ = Real.exp (-(n * t)) := by congr 1; ring
  calc (1 - t) ^ n ≤ Real.exp (-(n * t)) := hpow
    _ ≤ Real.exp (-Real.log r⁻¹) := Real.exp_le_exp.mpr (neg_le_neg ((div_le_iff₀ ht0).mp hn))
    _ = (Real.exp (Real.log r⁻¹))⁻¹ := Real.exp_neg _
    _ = r := by rw [Real.exp_log (inv_pos.mpr hr0), inv_inv]

private lemma expectLpNormWeighted_pow_eq {G : Type*} [Fintype G] {ν f : G → ℝ}
    (hν : ∀ x, 0 ≤ ν x) (hf : ∀ x, 0 ≤ f x) {p : ℕ} (hp : 1 ≤ p) :
    expectLpNormWeighted ν p f ^ p = 𝔼 x : G, ν x * f x ^ p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hnn : 0 ≤ 𝔼 x : G, ν x * |f x| ^ p :=
    Finset.expect_nonneg fun x _ ↦ mul_nonneg (hν x) (by positivity)
  rw [expectLpNormWeighted_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn,
    inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  exact Finset.expect_congr rfl fun x _ ↦ by rw [abs_of_nonneg (hf x)]

private lemma expect_pi_prod_const {G : Type*} [Fintype G] (k : ℕ) (g : G → ℝ) :
    𝔼 t : Fin k → G, ∏ i : Fin k, g (t i) = (𝔼 z : G, g z) ^ k := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow]
  congr 1
  rw [← Fintype.prod_sum (fun (_ : Fin k) (z : G) ↦ g z), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma expect_diffConv_normalizedIndicator_mul {G : Type*} [AddCommGroup G] [Fintype G]
    {B₁ B₂ : Finset G} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (g : G → ℝ) :
    𝔼 x : G, diffConv (normalizedIndicator B₁) (normalizedIndicator B₂) x * g x =
      (∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, g (b₂ - b₁)) / ((#B₁ : ℝ) * (#B₂ : ℝ)) := by
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero G _ ⟨0⟩)
  have hB₁_ne : (#B₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB₁.card_pos.ne'
  have hB₂_ne : (#B₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB₂.card_pos.ne'
  rw [Fintype.expect_eq_sum_div_card]
  have h1 : ∑ x : G, diffConv (normalizedIndicator B₁) (normalizedIndicator B₂) x * g x =
      (∑ y : G, normalizedIndicator B₁ y * ∑ x : G, normalizedIndicator B₂ (x + y) * g x) /
        (Fintype.card G : ℝ) := by
    calc ∑ x : G, diffConv (normalizedIndicator B₁) (normalizedIndicator B₂) x * g x
        = ∑ x : G, (∑ y : G, normalizedIndicator B₁ y * normalizedIndicator B₂ (x + y) * g x) /
            (Fintype.card G : ℝ) := Finset.sum_congr rfl fun x _ ↦ by
          rw [diffConv_apply, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, Finset.sum_mul]
      _ = (∑ y : G, normalizedIndicator B₁ y * ∑ x : G, normalizedIndicator B₂ (x + y) * g x) /
            (Fintype.card G : ℝ) := by
          rw [← Finset.sum_div, Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  have h2 : ∑ y : G, normalizedIndicator B₁ y * ∑ x : G, normalizedIndicator B₂ (x + y) * g x =
      ((Fintype.card G : ℝ) ^ 2 / ((#B₁ : ℝ) * (#B₂ : ℝ))) *
        ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, g (b₂ - b₁) := by
    rw [← Finset.sum_subset (Finset.subset_univ B₁) (fun b₁ _ hb₁ ↦ by
      rw [normalizedIndicator_eq_zero_of_notMem hb₁, zero_mul])]
    have hinner : ∀ b₁ ∈ B₁,
        normalizedIndicator B₁ b₁ * ∑ x : G, normalizedIndicator B₂ (x + b₁) * g x =
          ((Fintype.card G : ℝ) / (#B₁ : ℝ)) *
            (((Fintype.card G : ℝ) / (#B₂ : ℝ)) * ∑ b₂ ∈ B₂, g (b₂ - b₁)) := fun b₁ hb₁ ↦ by
      rw [normalizedIndicator_eq_of_mem hb₁]; congr 1
      have hshift : ∑ x : G, normalizedIndicator B₂ (x + b₁) * g x =
          ∑ b₂ : G, normalizedIndicator B₂ b₂ * g (b₂ - b₁) :=
        Fintype.sum_equiv (Equiv.addRight b₁) _ _ fun x ↦ by
          change normalizedIndicator B₂ (x + b₁) * g x =
            normalizedIndicator B₂ (x + b₁) * g ((x + b₁) - b₁)
          rw [add_sub_cancel_right]
      rw [hshift, ← Finset.sum_subset (Finset.subset_univ B₂) (fun b₂ _ hb₂ ↦ by
        rw [normalizedIndicator_eq_zero_of_notMem hb₂, zero_mul]), Finset.mul_sum]
      exact Finset.sum_congr rfl fun b₂ hb₂ ↦ by rw [normalizedIndicator_eq_of_mem hb₂]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Finset.mul_sum,
      ← mul_assoc, div_mul_div_comm, ← sq]
  rw [h1, h2]; field_simp [hG_ne, hB₁_ne, hB₂_ne]

private lemma prod_indicatorFun_eq_ite {G : Type*} [AddCommGroup G] (A : Finset G) (k : ℕ)
    (b : G) (t : Fin k → G) [Decidable (∀ i : Fin k, b + t i ∈ A)] :
    ∏ i : Fin k, indicatorFun A (b + t i) =
      if ∀ i : Fin k, b + t i ∈ A then (1 : ℝ) else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ ↦ indicatorFun_eq_one_of_mem (h i)
  · push Not at h; obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicatorFun_eq_zero_of_notMem hi)

private lemma expect_indicatorFun_mul_shift {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} (hA : A.Nonempty) (b₁ b₂ : G) :
    𝔼 z : G, indicatorFun A (b₁ + z) * indicatorFun A (b₂ + z) =
      (𝔼 x : G, indicatorFun A x) ^ 2 *
        diffConv (normalizedIndicator A) (normalizedIndicator A) (b₂ - b₁) := by
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (@Fintype.card_pos G _ ⟨0⟩)
  have hα_ne : (𝔼 x : G, indicatorFun A x) ≠ 0 := by
    rw [expect_indicatorFun]; exact div_ne_zero (Nat.cast_ne_zero.mpr hA.card_pos.ne') hG_pos.ne'
  have hshift : 𝔼 z : G, indicatorFun A (b₁ + z) * indicatorFun A (b₂ + z) =
      𝔼 u : G, indicatorFun A u * indicatorFun A ((b₂ - b₁) + u) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]; congr 1
    refine Fintype.sum_equiv (Equiv.addLeft b₁) _ _ fun z ↦ ?_
    change indicatorFun A (b₁ + z) * indicatorFun A (b₂ + z) =
      indicatorFun A (b₁ + z) * indicatorFun A ((b₂ - b₁) + (b₁ + z))
    rw [show b₂ + z = (b₂ - b₁) + (b₁ + z) by abel]
  rw [hshift, diffConv_apply, Finset.mul_expect]
  refine Finset.expect_congr rfl fun u _ ↦ ?_
  rw [normalizedIndicator_apply, normalizedIndicator_apply, ← expect_indicatorFun]
  field_simp [hα_ne]

private lemma mul_le_ratio_add_of_le {x y γ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hγ : 0 < γ) (h : x ≤ γ ∨ y ≤ γ) :
    (1 + γ) * (x * y) ≤ γ * (x + y) := by
  rcases h with hx | hy
  · nlinarith [mul_nonneg (mul_nonneg hγ.le hx0) (sub_nonneg.mpr hy1),
      mul_nonneg hy0 (sub_nonneg.mpr hx)]
  · nlinarith [mul_nonneg (mul_nonneg hγ.le hy0) (sub_nonneg.mpr hx1),
      mul_nonneg hx0 (sub_nonneg.mpr hy)]

private lemma sifting_coef_pos {ε δ μ c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ0 : 0 < μ) (hμ1 : μ < 1 - ε * δ)
    (hc : c ≤ ε ^ 2 * δ ^ 2 / 16) :
    0 ≤ 1 - c ∧ 0 < (1 - c) * μ - 2 * μ ^ 2 / (1 + μ ^ 2) := by
  have h1γ_pos : 0 < 1 + μ ^ 2 := by positivity
  have hμ_le : μ ≤ 1 := by nlinarith
  have h1γ_le : 1 + μ ^ 2 ≤ 2 := by nlinarith
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hεδ2 : ε ^ 2 * δ ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hδ2 (sq_nonneg ε)).trans (by linarith)
  refine ⟨by linarith, ?_⟩
  have hlt : c < (1 - μ) ^ 2 / (1 + μ ^ 2) := by
    rw [lt_div_iff₀ h1γ_pos]
    have hsq : ε ^ 2 * δ ^ 2 < (1 - μ) ^ 2 := by
      rw [← mul_pow]
      exact pow_lt_pow_left₀ (by linarith) (mul_nonneg hε0.le hδ0.le) (by norm_num)
    have hεδ2_pos : 0 < ε ^ 2 * δ ^ 2 := mul_pos (sq_pos_of_pos hε0) (sq_pos_of_pos hδ0)
    calc c * (1 + μ ^ 2) ≤ (ε ^ 2 * δ ^ 2 / 16) * (1 + μ ^ 2) :=
          mul_le_mul_of_nonneg_right hc h1γ_pos.le
      _ ≤ (ε ^ 2 * δ ^ 2 / 16) * 2 := mul_le_mul_of_nonneg_left h1γ_le (by positivity)
      _ < ε ^ 2 * δ ^ 2 := by linarith
      _ < (1 - μ) ^ 2 := hsq
  have halg : (1 - c) * μ - 2 * μ ^ 2 / (1 + μ ^ 2) =
      μ * ((1 - μ) ^ 2 / (1 + μ ^ 2) - c) := by
    field_simp [h1γ_pos.ne']; ring
  rw [halg]
  exact mul_pos hμ0 (sub_pos.mpr hlt)

private lemma expect_indicatorFun_mul_diffConv_le_one
    {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset G} (hA : A.Nonempty) (x : G) :
    (𝔼 y : G, indicatorFun A y) *
      diffConv (normalizedIndicator A) (normalizedIndicator A) x ≤ 1 := by
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (@Fintype.card_pos G _ ⟨0⟩)
  have hα_pos : 0 < 𝔼 y : G, indicatorFun A y := by
    rw [expect_indicatorFun]
    exact div_pos (Nat.cast_pos.mpr hA.card_pos) hG_pos
  have hfx_le : diffConv (normalizedIndicator A) (normalizedIndicator A) x ≤
      (Fintype.card G : ℝ) / (#A : ℝ) := by
    rw [diffConv_apply]
    calc 𝔼 y : G, normalizedIndicator A y * normalizedIndicator A (x + y)
        ≤ 𝔼 y : G, normalizedIndicator A y * ((Fintype.card G : ℝ) / (#A : ℝ)) :=
          Finset.expect_le_expect fun y _ ↦ mul_le_mul_of_nonneg_left
            (normalizedIndicator_le_div (x + y)) (normalizedIndicator_nonneg A y)
      _ = (𝔼 y : G, normalizedIndicator A y) * ((Fintype.card G : ℝ) / (#A : ℝ)) :=
          (Finset.expect_mul _ _ _).symm
      _ = (Fintype.card G : ℝ) / (#A : ℝ) := by
          rw [expect_normalizedIndicator_eq_one hA, one_mul]
  calc (𝔼 y : G, indicatorFun A y) *
        diffConv (normalizedIndicator A) (normalizedIndicator A) x
      ≤ (𝔼 y : G, indicatorFun A y) * ((Fintype.card G : ℝ) / (#A : ℝ)) :=
        mul_le_mul_of_nonneg_left hfx_le hα_pos.le
    _ = 1 := by
      rw [expect_indicatorFun]
      field_simp [hG_pos.ne', (Nat.cast_pos.mpr hA.card_pos).ne']

private lemma expect_indicatorFun_mul_expectLpNormWeighted_le_one
    {G : Type*} [AddCommGroup G] [Fintype G] {B₁ B₂ A : Finset G}
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (hA : A.Nonempty) {p : ℕ} (hp : 1 ≤ p) :
    (𝔼 x : G, indicatorFun A x) *
      expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
        (diffConv (normalizedIndicator A) (normalizedIndicator A)) ≤ 1 := by
  have hν_prob : IsProbDist (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) :=
    isProbDist_diffConv (isProbDist_normalizedIndicator hB₁) (isProbDist_normalizedIndicator hB₂)
  have hα_nn : 0 ≤ 𝔼 x : G, indicatorFun A x :=
    Finset.expect_nonneg fun x _ ↦ indicatorFun_nonneg A x
  rw [← expectLpNormWeighted_smul_of_nonneg _ ((isProbDist_def _).mp hν_prob).1 hp hα_nn]
  exact expectLpNormWeighted_le_of_forall_le hν_prob hp zero_le_one fun x _ ↦ by
    rw [abs_of_nonneg (mul_nonneg hα_nn
      (diffConv_nonneg (normalizedIndicator_nonneg A) (normalizedIndicator_nonneg A) x))]
    exact expect_indicatorFun_mul_diffConv_le_one hA x

/-- **Exact dependent random choice sifting** (`lem:sifting`, Bloom–Sisask 2023 Lemma 8,
`ostuni_2025.tex:535-544`), with exponent `2p + C`. -/
theorem exists_sifted_subsets_exact.{u} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ {G : Type u} [AddCommGroup G] [Fintype G]
      {B₁ B₂ : Finset G}, B₁.Nonempty → B₂.Nonempty →
      ∀ {A : Finset G} {p : ℕ}, 1 ≤ p →
      0 < expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
        (diffConv (normalizedIndicator A) (normalizedIndicator A)) →
      ∃ M₁ ⊆ B₁, ∃ M₂ ⊆ B₂, M₁.Nonempty ∧ M₂.Nonempty ∧
        1 - δ ≤ expectInner
          (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
          (indicatorFun (Finset.univ.filter fun x : G ↦
            (1 - ε) * expectLpNormWeighted
              (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
              (diffConv (normalizedIndicator A) (normalizedIndicator A)) <
              diffConv (normalizedIndicator A) (normalizedIndicator A) x)) ∧
        ((𝔼 x : G, indicatorFun A x) * expectLpNormWeighted
            (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
            (diffConv (normalizedIndicator A) (normalizedIndicator A))) ^ (2 * p + C) ≤
          min ((#M₁ : ℝ) / (#B₁ : ℝ)) ((#M₂ : ℝ) / (#B₂ : ℝ)) := by
  classical
  let m : ℕ := ⌈Real.log (16 / (ε ^ 2 * δ ^ 3)) / ε⌉₊ + 1
  refine ⟨2 * m, by omega, ?_⟩
  have hm : (1 - ε) ^ m ≤ ε ^ 2 * δ ^ 3 / 16 := by
    refine one_sub_pow_le_of_log hε0 hε1 (by positivity) ?_
    rw [show (ε ^ 2 * δ ^ 3 / 16)⁻¹ = 16 / (ε ^ 2 * δ ^ 3) by field_simp [hε0.ne', hδ0.ne']]
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  intro G _ _ B₁ B₂ hB₁ hB₂ A p hp hL_pos
  have hG_ne : Nonempty G := ⟨0⟩
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  set α : ℝ := 𝔼 x : G, indicatorFun A x
  set ν : G → ℝ := diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)
  set f : G → ℝ := diffConv (normalizedIndicator A) (normalizedIndicator A)
  set L : ℝ := expectLpNormWeighted ν p f
  set S : Finset G := Finset.univ.filter fun x : G ↦ (1 - ε) * L < f x
  have hν_prob : IsProbDist ν :=
    isProbDist_diffConv (isProbDist_normalizedIndicator hB₁) (isProbDist_normalizedIndicator hB₂)
  have hν_nn : ∀ x, 0 ≤ ν x := ((isProbDist_def ν).mp hν_prob).1
  have hν_exp : 𝔼 x : G, ν x = 1 := ((isProbDist_def ν).mp hν_prob).2
  have hf_nn : ∀ x : G, 0 ≤ f x :=
    diffConv_nonneg (normalizedIndicator_nonneg A) (normalizedIndicator_nonneg A)
  have hA_ne : A.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hf0 : f = 0 := by
      ext x; dsimp only [f]; rw [Pi.zero_apply, diffConv_apply]
      have hni : ∀ y : G, normalizedIndicator A y = 0 := fun y ↦
        normalizedIndicator_eq_zero_of_notMem (by simp [h0])
      simp_rw [hni, mul_zero]; exact Fintype.expect_const (0 : ℝ)
    apply hL_pos.ne'; dsimp only [L]; rw [hf0, expectLpNormWeighted_def]
    simp only [Pi.zero_apply, abs_zero, zero_pow (Nat.ne_of_gt hp), mul_zero,
      Fintype.expect_const (0 : ℝ)]
    exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)))
  have hα_pos : 0 < α := by
    rw [show α = (#A : ℝ) / Fintype.card G from expect_indicatorFun A]
    exact div_pos (Nat.cast_pos.mpr hA_ne.card_pos) hG_pos
  have hαf_nn : ∀ x : G, 0 ≤ α * f x := fun x ↦ mul_nonneg hα_pos.le (hf_nn x)
  have hαf_le : ∀ x : G, α * f x ≤ 1 := fun x ↦ expect_indicatorFun_mul_diffConv_le_one hA_ne x
  have hαL_pos : 0 < α * L := mul_pos hα_pos hL_pos
  have hαL_le : α * L ≤ 1 :=
    expect_indicatorFun_mul_expectLpNormWeighted_le_one hB₁ hB₂ hA_ne hp
  set k : ℕ := p + m
  set μ : ℝ := (α * L) ^ k
  have hμ_pos : 0 < μ := pow_pos hαL_pos k
  by_cases hbig : 1 - ε * δ ≤ μ
  · refine ⟨B₁, Finset.Subset.refl _, B₂, Finset.Subset.refl _, hB₁, hB₂, ?_, ?_⟩
    · have hbig_p : 1 - ε * δ ≤ (α * L) ^ p :=
        hbig.trans (pow_le_pow_of_le_one hαL_pos.le hαL_le (Nat.le_add_right p m))
      have hαLp : (α * L) ^ p = 𝔼 x : G, ν x * (α * f x) ^ p := by
        rw [mul_pow, expectLpNormWeighted_pow_eq hν_nn hf_nn hp, Finset.mul_expect]
        exact Finset.expect_congr rfl fun x _ ↦ by rw [mul_pow]; ring
      have hmean : 1 - ε * δ ≤ 𝔼 x : G, ν x * (α * f x) :=
        calc 1 - ε * δ ≤ (α * L) ^ p := hbig_p
          _ = 𝔼 x : G, ν x * (α * f x) ^ p := hαLp
          _ ≤ 𝔼 x : G, ν x * (α * f x) := Finset.expect_le_expect fun x _ ↦
            mul_le_mul_of_nonneg_left (pow_le_of_le_one (hαf_nn x) (hαf_le x) (by omega)) (hν_nn x)
      have hpt : ∀ x : G, ε * (1 - indicatorFun S x) ≤ 1 - α * f x := fun x ↦ by
        by_cases hx : x ∈ S
        · rw [indicatorFun_eq_one_of_mem hx, sub_self, mul_zero]; linarith [hαf_le x]
        · rw [indicatorFun_eq_zero_of_notMem hx, sub_zero, mul_one]
          have hfx : f x ≤ (1 - ε) * L := by simpa [S, Finset.mem_filter] using hx
          have hαfx : α * f x ≤ (1 - ε) * (α * L) :=
            (mul_le_mul_of_nonneg_left hfx hα_pos.le).trans_eq (by ring)
          nlinarith
      have hε_le : ε * (1 - expectInner ν (indicatorFun S)) ≤ ε * δ :=
        calc ε * (1 - expectInner ν (indicatorFun S))
            = 𝔼 x : G, ν x * (ε * (1 - indicatorFun S x)) := by
              rw [expectInner_def]; conv_lhs => rw [← hν_exp]
              rw [← Finset.expect_sub_distrib, Finset.mul_expect]
              exact Finset.expect_congr rfl fun x _ ↦ by ring
          _ ≤ 𝔼 x : G, ν x * (1 - α * f x) :=
              Finset.expect_le_expect fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (hν_nn x)
          _ = 1 - 𝔼 x : G, ν x * (α * f x) := by
              conv_rhs => rw [← hν_exp]
              rw [← Finset.expect_sub_distrib]
              exact Finset.expect_congr rfl fun x _ ↦ by ring
          _ ≤ ε * δ := by linarith
      nlinarith
    · rw [div_self (Nat.cast_ne_zero.mpr hB₁.card_pos.ne'),
        div_self (Nat.cast_ne_zero.mpr hB₂.card_pos.ne'), min_self]
      exact pow_le_one₀ hαL_pos.le hαL_le
  · have hsmall : μ < 1 - ε * δ := lt_of_not_ge hbig
    have hB₁_pos : (0 : ℝ) < #B₁ := Nat.cast_pos.mpr hB₁.card_pos
    have hB₂_pos : (0 : ℝ) < #B₂ := Nat.cast_pos.mpr hB₂.card_pos
    let M₁ : (Fin k → G) → Finset G := fun t ↦ B₁.filter fun b ↦ ∀ i : Fin k, b + t i ∈ A
    let M₂ : (Fin k → G) → Finset G := fun t ↦ B₂.filter fun b ↦ ∀ i : Fin k, b + t i ∈ A
    let u₁ : (Fin k → G) → ℝ := fun t ↦ (#(M₁ t) : ℝ) / (#B₁ : ℝ)
    let u₂ : (Fin k → G) → ℝ := fun t ↦ (#(M₂ t) : ℝ) / (#B₂ : ℝ)
    let bad : (Fin k → G) → ℝ := fun t ↦
      (∑ b₁ ∈ M₁ t, ∑ b₂ ∈ M₂ t, (1 - indicatorFun S (b₂ - b₁))) / ((#B₁ : ℝ) * (#B₂ : ℝ))
    have hu_exp : ∀ {B : Finset G}, B.Nonempty →
        𝔼 t : Fin k → G, (#(B.filter fun b ↦ ∀ i : Fin k, b + t i ∈ A) : ℝ) / (#B : ℝ) = α ^ k := by
      intro B hB
      have hB_ne : (#B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
      have hcard : ∀ t : Fin k → G, (#(B.filter fun b ↦ ∀ i : Fin k, b + t i ∈ A) : ℝ) =
          ∑ b ∈ B, ∏ i : Fin k, indicatorFun A (b + t i) := fun t ↦ by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [prod_indicatorFun_eq_ite]; split_ifs <;> simp
      simp_rw [hcard]
      rw [← Finset.expect_div, Fintype.expect_eq_sum_div_card, Finset.sum_comm, Finset.sum_div]
      have hinner : ∀ b ∈ B, (∑ t : Fin k → G, ∏ i : Fin k, indicatorFun A (b + t i)) /
            (Fintype.card (Fin k → G) : ℝ) = α ^ k := fun b _ ↦ by
        rw [← Fintype.expect_eq_sum_div_card, expect_pi_prod_const k (fun z ↦ indicatorFun A (b +
          z))]
        congr 1; dsimp only [α]
        rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]; congr 1
        exact Fintype.sum_equiv (Equiv.addLeft b) _ _ fun _ ↦ rfl
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hB_ne]
    have hpair_exp : ∀ h : G → ℝ,
        𝔼 t : Fin k → G, (∑ b₁ ∈ M₁ t, ∑ b₂ ∈ M₂ t, h (b₂ - b₁)) / ((#B₁ : ℝ) * (#B₂ : ℝ)) =
          𝔼 x : G, ν x * (h x * (α ^ 2 * f x) ^ k) := fun h ↦ by
      have hterm : ∀ t : Fin k → G, ∑ b₁ ∈ M₁ t, ∑ b₂ ∈ M₂ t, h (b₂ - b₁) =
          ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, h (b₂ - b₁) *
            ∏ i : Fin k, (indicatorFun A (b₁ + t i) * indicatorFun A (b₂ + t i)) := fun t ↦ by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun b₁ _ ↦ ?_; split_ifs with h1
        · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
          rw [Finset.prod_mul_distrib, prod_indicatorFun_eq_ite, prod_indicatorFun_eq_ite]
          by_cases h2 : ∀ i : Fin k, b₂ + t i ∈ A
          · simp [h1, h2]
          · simp [h2]
        · symm; refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
          rw [Finset.prod_mul_distrib, prod_indicatorFun_eq_ite]; simp [h1]
      simp_rw [hterm]
      rw [← Finset.expect_div, Fintype.expect_eq_sum_div_card, Finset.sum_comm, Finset.sum_div]
      have houter : ∑ b₁ ∈ B₁, (∑ t : Fin k → G, ∑ b₂ ∈ B₂, h (b₂ - b₁) *
            ∏ i : Fin k, (indicatorFun A (b₁ + t i) * indicatorFun A (b₂ + t i))) /
            (Fintype.card (Fin k → G) : ℝ) =
          ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, h (b₂ - b₁) * (α ^ 2 * f (b₂ - b₁)) ^ k := by
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_; rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        rw [← Finset.mul_sum, mul_div_assoc, ← Fintype.expect_eq_sum_div_card,
          expect_pi_prod_const k (fun z ↦ indicatorFun A (b₁ + z) * indicatorFun A (b₂ + z)),
          expect_indicatorFun_mul_shift hA_ne b₁ b₂]
      rw [houter,
        ← expect_diffConv_normalizedIndicator_mul hB₁ hB₂ (fun x ↦ h x * (α ^ 2 * f x) ^ k)]
    set W : ℝ := 𝔼 t : Fin k → G, u₁ t * u₂ t
    have hW_eq : W = 𝔼 x : G, ν x * (α ^ 2 * f x) ^ k := by
      have hprod : ∀ t : Fin k → G,
          u₁ t * u₂ t = (∑ b₁ ∈ M₁ t, ∑ b₂ ∈ M₂ t, (1 : ℝ)) / ((#B₁ : ℝ) * (#B₂ : ℝ)) := fun t ↦ by
        dsimp only [u₁, u₂]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [div_mul_div_comm]
      simp_rw [W, hprod]; simpa only [one_mul] using hpair_exp (fun _ ↦ (1 : ℝ))
    have hW_ge : α ^ (2 * k) * L ^ k ≤ W := by
      have hLk : L ≤ expectLpNormWeighted ν k f :=
        expectLpNormWeighted_mono hν_prob hp (Nat.le_add_right p m) f
      have hW_norm : W = α ^ (2 * k) * expectLpNormWeighted ν k f ^ k := by
        rw [hW_eq, expectLpNormWeighted_pow_eq hν_nn hf_nn (by omega), Finset.mul_expect]
        exact Finset.expect_congr rfl fun x _ ↦ by rw [mul_pow, ← pow_mul]; ring
      rw [hW_norm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_pos.le hLk k)
        (by positivity)
    have hbad_le : 𝔼 t : Fin k → G, bad t ≤ (1 - ε) ^ k * W := by
      have hpt : ∀ x : G, (1 - indicatorFun S x) * (α ^ 2 * f x) ^ k ≤
          (1 - ε) ^ k * (α ^ (2 * k) * L ^ k) := fun x ↦ by
        by_cases hx : x ∈ S
        · rw [indicatorFun_eq_one_of_mem hx, sub_self, zero_mul]
          exact mul_nonneg (pow_nonneg (by linarith) k) (by positivity)
        · rw [indicatorFun_eq_zero_of_notMem hx, sub_zero, one_mul]
          have hfx : f x ≤ (1 - ε) * L := by simpa [S, Finset.mem_filter] using hx
          exact (pow_le_pow_left₀ (mul_nonneg (sq_nonneg α) (hf_nn x))
            (mul_le_mul_of_nonneg_left hfx (sq_nonneg α)) k).trans_eq
              (by rw [mul_pow, mul_pow, ← pow_mul]; ring)
      have h1 : 𝔼 t : Fin k → G, bad t ≤ (1 - ε) ^ k * (α ^ (2 * k) * L ^ k) := by
        rw [hpair_exp (fun x ↦ 1 - indicatorFun S x)]
        calc 𝔼 x : G, ν x * ((1 - indicatorFun S x) * (α ^ 2 * f x) ^ k)
            ≤ 𝔼 x : G, ν x * ((1 - ε) ^ k * (α ^ (2 * k) * L ^ k)) :=
              Finset.expect_le_expect fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (hν_nn x)
          _ = (𝔼 x : G, ν x) * ((1 - ε) ^ k * (α ^ (2 * k) * L ^ k)) :=
            (Finset.expect_mul _ _ _).symm
          _ = (1 - ε) ^ k * (α ^ (2 * k) * L ^ k) := by rw [hν_exp, one_mul]
      exact h1.trans (mul_le_mul_of_nonneg_left hW_ge (pow_nonneg (by linarith) k))
    set γ : ℝ := μ ^ 2
    have hγ_pos : 0 < γ := sq_pos_of_pos hμ_pos
    have h1γ_pos : 0 < 1 + γ := by positivity
    have hk_le : (1 - ε) ^ k ≤ ε ^ 2 * δ ^ 3 / 16 :=
      (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_add_left m p)).trans hm
    have hδk_le : δ⁻¹ * (1 - ε) ^ k ≤ ε ^ 2 * δ ^ 2 / 16 :=
      (mul_le_mul_of_nonneg_left hk_le (inv_nonneg.mpr hδ0.le)).trans_eq (by field_simp [hδ0.ne'])
    obtain ⟨h1sub_nn, hcoef_pos⟩ :=
      sifting_coef_pos hε0 hε1 hδ0 hδ1 hμ_pos hsmall hδk_le
    have hmain_pos : 0 < 𝔼 t : Fin k → G,
        (u₁ t * u₂ t - δ⁻¹ * bad t - (γ / (1 + γ)) * (u₁ t + u₂ t)) := by
      have hlin : 𝔼 t : Fin k → G,
            (u₁ t * u₂ t - δ⁻¹ * bad t - (γ / (1 + γ)) * (u₁ t + u₂ t)) =
          W - δ⁻¹ * (𝔼 t : Fin k → G, bad t) -
            (γ / (1 + γ)) * ((𝔼 t : Fin k → G, u₁ t) + (𝔼 t : Fin k → G, u₂ t)) := by
        simp_rw [Finset.expect_sub_distrib, ← Finset.mul_expect, Finset.expect_add_distrib]; rfl
      have hδbad : δ⁻¹ * (𝔼 t : Fin k → G, bad t) ≤ δ⁻¹ * (1 - ε) ^ k * W :=
        (mul_le_mul_of_nonneg_left hbad_le (inv_nonneg.mpr hδ0.le)).trans_eq (by ring)
      have hαkμ : α ^ k * μ = α ^ (2 * k) * L ^ k := by
        dsimp only [μ]; rw [mul_pow, two_mul, pow_add]; ring
      have hW_mul : (1 - δ⁻¹ * (1 - ε) ^ k) * (α ^ k * μ) ≤ (1 - δ⁻¹ * (1 - ε) ^ k) * W :=
        mul_le_mul_of_nonneg_left (hαkμ.symm ▸ hW_ge) h1sub_nn
      have hW_sub : (1 - δ⁻¹ * (1 - ε) ^ k) * W ≤ W - δ⁻¹ * (𝔼 t : Fin k → G, bad t) := by
        rw [sub_mul, one_mul]; exact sub_le_sub_left hδbad W
      rw [hlin, hu_exp hB₁, hu_exp hB₂]
      calc 0 < ((1 - δ⁻¹ * (1 - ε) ^ k) * μ - 2 * γ / (1 + γ)) * α ^ k :=
            mul_pos hcoef_pos (pow_pos hα_pos k)
        _ = (1 - δ⁻¹ * (1 - ε) ^ k) * (α ^ k * μ) - (γ / (1 + γ)) * (α ^ k + α ^ k) := by ring
        _ ≤ (1 - δ⁻¹ * (1 - ε) ^ k) * W - (γ / (1 + γ)) * (α ^ k + α ^ k) :=
            sub_le_sub_right hW_mul _
        _ ≤ W - δ⁻¹ * (𝔼 t : Fin k → G, bad t) - (γ / (1 + γ)) * (α ^ k + α ^ k) :=
            sub_le_sub_right hW_sub _
    obtain ⟨t₀, ht₀⟩ : ∃ t : Fin k → G,
        0 < u₁ t * u₂ t - δ⁻¹ * bad t - (γ / (1 + γ)) * (u₁ t + u₂ t) := by
      by_contra hall; push Not at hall
      have hle := (Finset.expect_le_expect fun t _ ↦ hall t).trans_eq (Fintype.expect_const (0 : ℝ))
      exact not_le_of_gt hmain_pos hle
    have hu₁_nn : 0 ≤ u₁ t₀ := div_nonneg (Nat.cast_nonneg _) hB₁_pos.le
    have hu₂_nn : 0 ≤ u₂ t₀ := div_nonneg (Nat.cast_nonneg _) hB₂_pos.le
    have hu₁_le : u₁ t₀ ≤ 1 :=
      (div_le_one hB₁_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
    have hu₂_le : u₂ t₀ ≤ 1 :=
      (div_le_one hB₂_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
    have hbad_nn : 0 ≤ bad t₀ := div_nonneg (Finset.sum_nonneg fun b₁ _ ↦
      Finset.sum_nonneg fun b₂ _ ↦ sub_nonneg.mpr (indicatorFun_le_one S (b₂ - b₁)))
      (mul_nonneg hB₁_pos.le hB₂_pos.le)
    have h1_nn : 0 ≤ δ⁻¹ * bad t₀ := mul_nonneg (inv_nonneg.mpr hδ0.le) hbad_nn
    have hratio_lt : γ * (u₁ t₀ + u₂ t₀) < (1 + γ) * (u₁ t₀ * u₂ t₀) := by
      have hlt : (γ / (1 + γ)) * (u₁ t₀ + u₂ t₀) < u₁ t₀ * u₂ t₀ :=
        sub_pos.mp (lt_of_lt_of_le ht₀ (sub_le_sub_right (sub_le_self _ h1_nn) _))
      have hmul := mul_lt_mul_of_pos_left hlt h1γ_pos
      rwa [← mul_assoc, mul_div_cancel₀ _ h1γ_pos.ne'] at hmul
    have hu₁_gt : γ < u₁ t₀ := by
      by_contra hle; push Not at hle
      exact not_le_of_gt hratio_lt
        (mul_le_ratio_add_of_le hu₁_nn hu₁_le hu₂_nn hu₂_le hγ_pos (Or.inl hle))
    have hu₂_gt : γ < u₂ t₀ := by
      by_contra hle; push Not at hle
      exact not_le_of_gt hratio_lt
        (mul_le_ratio_add_of_le hu₁_nn hu₁_le hu₂_nn hu₂_le hγ_pos (Or.inr hle))
    have hu₁_pos : 0 < u₁ t₀ := hγ_pos.trans hu₁_gt
    have hu₂_pos : 0 < u₂ t₀ := hγ_pos.trans hu₂_gt
    have hprod_pos : 0 < u₁ t₀ * u₂ t₀ := mul_pos hu₁_pos hu₂_pos
    have hM₁_ne : (M₁ t₀).Nonempty :=
      Finset.card_pos.mp (Nat.cast_pos.mp ((div_pos_iff_of_pos_right hB₁_pos).mp hu₁_pos))
    have hM₂_ne : (M₂ t₀).Nonempty :=
      Finset.card_pos.mp (Nat.cast_pos.mp ((div_pos_iff_of_pos_right hB₂_pos).mp hu₂_pos))
    refine ⟨M₁ t₀, Finset.filter_subset _ _, M₂ t₀, Finset.filter_subset _ _, hM₁_ne, hM₂_ne, ?_,
      ?_⟩
    · set ρ : G → ℝ := diffConv (normalizedIndicator (M₁ t₀)) (normalizedIndicator (M₂ t₀))
      have hρ_exp : 𝔼 x : G, ρ x = 1 := ((isProbDist_def ρ).mp
        (isProbDist_diffConv (isProbDist_normalizedIndicator hM₁_ne)
          (isProbDist_normalizedIndicator hM₂_ne))).2
      have hbad_eq : bad t₀ = (u₁ t₀ * u₂ t₀) * (1 - expectInner ρ (indicatorFun S)) := by
        have hsub : 1 - expectInner ρ (indicatorFun S) = 𝔼 x : G, ρ x * (1 - indicatorFun S x) := by
          rw [expectInner_def]; conv_lhs => rw [← hρ_exp]
          rw [← Finset.expect_sub_distrib]
          exact Finset.expect_congr rfl fun x _ ↦ by ring
        rw [hsub, expect_diffConv_normalizedIndicator_mul hM₁_ne hM₂_ne]
        dsimp only [bad, u₁, u₂]
        have hM₁_ne0 : (#(M₁ t₀) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁_ne.card_pos.ne'
        have hM₂_ne0 : (#(M₂ t₀) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₂_ne.card_pos.ne'
        field_simp [hB₁_pos.ne', hB₂_pos.ne', hM₁_ne0, hM₂_ne0]
      have hratio_nn : 0 ≤ (γ / (1 + γ)) * (u₁ t₀ + u₂ t₀) := by positivity
      have hδbad_lt : δ⁻¹ * bad t₀ < u₁ t₀ * u₂ t₀ :=
        sub_pos.mp (lt_of_lt_of_le ht₀ (sub_le_self _ hratio_nn))
      have hbad_lt : bad t₀ < (u₁ t₀ * u₂ t₀) * δ :=
        calc bad t₀ = δ * (δ⁻¹ * bad t₀) := by field_simp [hδ0.ne']
          _ < δ * (u₁ t₀ * u₂ t₀) := mul_lt_mul_of_pos_left hδbad_lt hδ0
          _ = (u₁ t₀ * u₂ t₀) * δ := mul_comm _ _
      rw [hbad_eq] at hbad_lt
      exact (sub_lt_comm.mp (lt_of_mul_lt_mul_left hbad_lt hprod_pos.le)).le
    · have hγ_eq : (α * L) ^ (2 * p + 2 * m) = γ := by
        dsimp only [γ, μ, k]
        rw [← pow_mul]; congr 1; omega
      rw [hγ_eq]
      exact le_min hu₁_gt.le hu₂_gt.le

end ExactSifting

/-! ### General Localized Robust Witness Lemma (`lem:robust_witness_gen`) -/

section RobustWitnessGen

private lemma exists_prod_zero_finset {G : Type*} [AddCommGroup G] (B : Finset G) :
    ∃ B' : Finset (G × G), (∀ a b : G, (a, b) ∈ B' ↔ a = 0 ∧ b ∈ B) ∧ #B' = #B := by
  classical
  refine ⟨B.image fun b ↦ ((0 : G), b), fun a b ↦ ?_,
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2⟩
  simp only [Finset.mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨_, hb, h1, h2⟩ ↦ ⟨h1.symm, h2 ▸ hb⟩, fun ⟨h1, hb⟩ ↦ ⟨b, hb, h1.symm, rfl⟩⟩

private lemma exists_biUnion_prod_finset {G : Type*}
    (C_idx : Finset G) (col : G → Finset G) :
    ∃ A : Finset (G × G), (∀ a b : G, (a, b) ∈ A ↔ a ∈ C_idx ∧ b ∈ col a) ∧
      #A = ∑ g ∈ C_idx, #(col g) := by
  classical
  refine ⟨C_idx.biUnion fun g ↦ (col g).image fun y ↦ (g, y), fun a b ↦ ?_, ?_⟩
  · simp only [Finset.mem_biUnion, Finset.mem_image]
    exact ⟨fun ⟨g, hg, z, hz, heq⟩ ↦ by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hg, hz⟩,
      fun ⟨ha, hb⟩ ↦ ⟨a, ha, b, hb, rfl⟩⟩
  · rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun g _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦
        (Prod.mk.inj h).2
    · intro g₁ _ g₂ _ hne; refine Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ ?_
      rcases Finset.mem_image.mp hq₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨_, _, h2⟩; exact hne (Prod.mk.inj h2).1.symm

private lemma exists_proj_snd_prod_zero {G : Type*} [AddCommGroup G]
    {M' : Finset (G × G)} {B : Finset G} (hM' : M'.Nonempty)
    (hB : ∀ a b : G, (a, b) ∈ M' → a = 0 ∧ b ∈ B) :
    ∃ M : Finset G, M ⊆ B ∧ M.Nonempty ∧
      (∀ a b : G, (a, b) ∈ M' ↔ a = 0 ∧ b ∈ M) ∧ #M' = #M := by
  classical
  let M : Finset G := M'.image Prod.snd
  have hM : ∀ b : G, b ∈ M ↔ (0, b) ∈ M' := fun b ↦
    ⟨fun hb ↦ by rcases Finset.mem_image.mp hb with ⟨⟨a, c⟩, hq, rfl⟩
                 rw [(hB a c hq).1] at hq; exact hq,
     fun h0 ↦ Finset.mem_image.mpr ⟨(0, b), h0, rfl⟩⟩
  refine ⟨M, fun y hy ↦ (hB 0 y ((hM y).mp hy)).2, hM'.image _,
    fun a b ↦ ⟨fun hab ↦ ⟨(hB a b hab).1, (hM b).mpr ((hB a b hab).1 ▸ hab)⟩,
      fun ⟨ha, hb⟩ ↦ ha ▸ (hM b).mp hb⟩, Finset.card_bij (fun q _ ↦ q.2)
    (fun ⟨a, b⟩ hq ↦ (hM b).mpr ((hB a b hq).1 ▸ hq))
    (fun q₁ h₁ q₂ h₂ hb ↦ Prod.ext ((hB q₁.1 q₁.2 h₁).1.trans (hB q₂.1 q₂.2 h₂).1.symm) hb)
    (fun b hb ↦ ⟨(0, b), (hM b).mp hb, rfl⟩)⟩

private lemma diffConv_normalizedIndicator_prod_zero
    {G : Type*} [AddCommGroup G] [Fintype G] {B₁' B₂' : Finset (G × G)} {B₁ B₂ : Finset G}
    (h₁ : ∀ a b : G, (a, b) ∈ B₁' ↔ a = 0 ∧ b ∈ B₁) (hc₁ : #B₁' = #B₁)
    (h₂ : ∀ a b : G, (a, b) ∈ B₂' ↔ a = 0 ∧ b ∈ B₂) (hc₂ : #B₂' = #B₂) :
    (∀ y : G, diffConv (normalizedIndicator B₁') (normalizedIndicator B₂') (0, y) =
      (Fintype.card G : ℝ) * diffConv (normalizedIndicator B₁) (normalizedIndicator B₂) y) ∧
    (∀ g : G, g ≠ 0 → ∀ y : G,
      diffConv (normalizedIndicator B₁') (normalizedIndicator B₂') (g, y) = 0) := by
  classical
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero G _ ⟨0⟩)
  have hni : ∀ {B' : Finset (G × G)} {B : Finset G}, (∀ a b, (a, b) ∈ B' ↔ a = 0 ∧ b ∈ B) →
      #B' = #B → ∀ b, normalizedIndicator B' (0, b) =
        (Fintype.card G : ℝ) * normalizedIndicator B b :=
    fun {B' B} hB hc b ↦ by
      by_cases hb : b ∈ B
      · rw [normalizedIndicator_eq_of_mem ((hB 0 b).mpr ⟨rfl, hb⟩),
        normalizedIndicator_eq_of_mem hb,
          Fintype.card_prod, hc]; push_cast; field_simp [hG_ne]
      · rw [normalizedIndicator_eq_zero_of_notMem (fun h ↦ hb ((hB 0 b).mp h).2),
          normalizedIndicator_eq_zero_of_notMem hb, mul_zero]
  have hne₁ : ∀ {a : G}, a ≠ 0 → ∀ b, normalizedIndicator B₁' (a, b) = 0 := fun ha b ↦
    normalizedIndicator_eq_zero_of_notMem (fun h ↦ ha ((h₁ _ _).mp h).1)
  have hne₂ : ∀ {a : G}, a ≠ 0 → ∀ b, normalizedIndicator B₂' (a, b) = 0 := fun ha b ↦
    normalizedIndicator_eq_zero_of_notMem (fun h ↦ ha ((h₂ _ _).mp h).1)
  have hzero : ∀ g y : G, diffConv (normalizedIndicator B₁') (normalizedIndicator B₂') (g, y) =
      (∑ b : G, normalizedIndicator B₁' (0, b) * normalizedIndicator B₂' ((g, y) + (0, b))) /
        ((Fintype.card G : ℝ) * Fintype.card G) := fun g y ↦ by
    rw [diffConv_apply, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
      Finset.sum_eq_single_of_mem (0 : G) (Finset.mem_univ 0) fun a _ ha ↦
        Finset.sum_eq_zero fun b _ ↦ by rw [hne₁ ha b, zero_mul]]
    push_cast; rfl
  refine ⟨fun y ↦ ?_, fun g hg y ↦ ?_⟩
  · rw [hzero 0 y]
    have hsum : ∑ b : G, normalizedIndicator B₁' (0, b) *
          normalizedIndicator B₂' ((0, y) + (0, b)) = (Fintype.card G : ℝ) ^ 2 *
          ∑ b : G, normalizedIndicator B₁ b * normalizedIndicator B₂ (y + b) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      change normalizedIndicator B₁' (0, b) * normalizedIndicator B₂' (0 + 0, y + b) = _
      rw [zero_add, hni h₁ hc₁ b, hni h₂ hc₂ (y + b)]; ring
    rw [hsum, diffConv_apply, Fintype.expect_eq_sum_div_card]; field_simp [hG_ne]
  · rw [hzero g y, Finset.sum_eq_zero (fun b _ ↦ by
      change normalizedIndicator B₁' (0, b) * normalizedIndicator B₂' (g + 0, y + b) = 0
      rw [add_zero, hne₂ hg (y + b), mul_zero]), zero_div]

private lemma diffConv_normalizedIndicator_biUnion_zero
    {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset (G × G)}
    (C_idx : Finset G) (col : G → Finset G)
    (hmemA : ∀ a b : G, (a, b) ∈ A ↔ a ∈ C_idx ∧ b ∈ col a) (y : G) :
    diffConv (normalizedIndicator A) (normalizedIndicator A) (0, y) =
      ((Fintype.card G : ℝ) ^ 3 / (#A : ℝ) ^ 2) * diagConvSum col C_idx y := by
  classical
  set gcard : ℝ := (Fintype.card G : ℝ)
  have hG_ne : gcard ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero G _ ⟨0⟩)
  have hnormA : ∀ a b : G, normalizedIndicator A (a, b) =
      if a ∈ C_idx then (gcard ^ 2 / (#A : ℝ)) * indicatorFun (col a) b else 0 := fun a b ↦ by
    by_cases ha : a ∈ C_idx
    · simp only [ha, ↓reduceIte]; by_cases hb : b ∈ col a
      · rw [normalizedIndicator_eq_of_mem ((hmemA a b).mpr ⟨ha, hb⟩),
          indicatorFun_eq_one_of_mem hb, mul_one, Fintype.card_prod]
        dsimp only [gcard]; push_cast; rw [sq]
      · rw [normalizedIndicator_eq_zero_of_notMem (fun h ↦ hb ((hmemA a b).mp h).2),
          indicatorFun_eq_zero_of_notMem hb, mul_zero]
    · simp only [ha, ↓reduceIte]
      exact normalizedIndicator_eq_zero_of_notMem (fun h ↦ ha ((hmemA a b).mp h).1)
  rw [diffConv_apply, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod]
  have hsum : ∑ a : G, ∑ b : G, normalizedIndicator A (a, b) *
        normalizedIndicator A ((0, y) + (a, b)) = ∑ a ∈ C_idx, (gcard ^ 2 / (#A : ℝ)) ^ 2 *
        ∑ b : G, indicatorFun (col a) b * indicatorFun (col a) (y + b) := by
    rw [← Finset.sum_subset (Finset.subset_univ C_idx)]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change normalizedIndicator A (a, b) * normalizedIndicator A (0 + a, y + b) = _
      rw [zero_add, hnormA a b, hnormA a (y + b)]; simp only [ha, ↓reduceIte]; ring
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by
        rw [hnormA a b]; simp only [ha, ↓reduceIte, zero_mul]
  rw [hsum, diagConvSum_apply]; simp_rw [diffConv_apply, Fintype.expect_eq_sum_div_card]
  rw [← Finset.mul_sum, ← Finset.sum_div]; dsimp only [gcard]; push_cast; field_simp [hG_ne]

private lemma expect_prod_zero_mul {G : Type*} [AddCommGroup G] [Fintype G]
    (ν' : G × G → ℝ) (ν : G → ℝ) (hν0 : ∀ y : G, ν' (0, y) = (Fintype.card G : ℝ) * ν y)
    (hν_ne : ∀ g : G, g ≠ 0 → ∀ y : G, ν' (g, y) = 0) (F : G × G → ℝ) :
    𝔼 q : G × G, ν' q * F q = 𝔼 y : G, ν y * F (0, y) := by
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero G _ ⟨0⟩)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type,
    Fintype.card_prod, Finset.sum_eq_single_of_mem (0 : G) (Finset.mem_univ 0) fun g _ hg ↦
      Finset.sum_eq_zero fun y _ ↦ by rw [hν_ne g hg y, zero_mul]]
  have hsum : ∑ y : G, ν' (0, y) * F (0, y) = (Fintype.card G : ℝ) * ∑ y : G, ν y * F (0, y) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by rw [hν0 y, mul_assoc]
  rw [hsum]; push_cast; field_simp [hG_ne]

/-- **General localized robust witness** (`lem:robust_witness_gen`, `ostuni_2025.tex:551-600`). -/
theorem exists_sifted_subsets_diagConvSum.{u}
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ {G : Type u} [AddCommGroup G] [Fintype G]
      {B₁ B₂ C_idx : Finset G} {col : G → Finset G} {d : ℝ},
      B₁.Nonempty → B₂.Nonempty →
      (2 : ℝ) ^ (-d) * (Fintype.card G : ℝ) * (#C_idx : ℝ) ≤ ∑ g ∈ C_idx, (#(col g) : ℝ) →
      ∀ {p : ℕ}, 1 ≤ p →
      0 < expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
        (normalizedDensity (diagConvSum col C_idx)) →
      ∃ M₁ ⊆ B₁, ∃ M₂ ⊆ B₂, M₁.Nonempty ∧ M₂.Nonempty ∧
        1 - δ ≤ expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
          (indicatorFun (Finset.univ.filter fun x : G ↦
            (1 - ε) * expectLpNormWeighted
              (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
              (normalizedDensity (diagConvSum col C_idx)) <
              normalizedDensity (diagConvSum col C_idx) x)) ∧
        ((2 : ℝ) ^ (-d) * expectLpNormWeighted
            (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
            (normalizedDensity (diagConvSum col C_idx))) ^ (C * p) ≤
          min ((#M₁ : ℝ) / (#B₁ : ℝ)) ((#M₂ : ℝ) / (#B₂ : ℝ)) := by
  classical
  obtain ⟨C₀, _, hSift⟩ := exists_sifted_subsets_exact.{u} hε0 hε1 hδ0 hδ1
  refine ⟨C₀ + 2, by omega, ?_⟩
  intro G _ _ B₁ B₂ C_idx col d hB₁ hB₂ hcol p hp hLp_pos
  have hG_ne : Nonempty G := ⟨0⟩
  set gcard : ℝ := (Fintype.card G : ℝ)
  have hG_pos : 0 < gcard := Nat.cast_pos.mpr Fintype.card_pos
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let f : G → ℝ := diagConvSum col C_idx
  set Lf : ℝ := expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
    (normalizedDensity f)
  change 0 < Lf at hLp_pos
  have hf_ne_zero : ∃ x : G, f x ≠ 0 := by
    by_contra h0; push Not at h0
    have hnd : normalizedDensity f = 0 := by ext x; simp [normalizedDensity_apply, h0 x]
    apply hLp_pos.ne'; dsimp only [Lf]; rw [hnd, expectLpNormWeighted_def]
    simp only [Pi.zero_apply, abs_zero, zero_pow (Nat.ne_of_gt hp), mul_zero,
      Fintype.expect_const (0 : ℝ)]
    exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)))
  have hC_ne : C_idx.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    obtain ⟨x, hx⟩ := hf_ne_zero; exact hx (by dsimp only [f]; simp [diagConvSum_apply, h0])
  have hC_pos : (0 : ℝ) < #C_idx := Nat.cast_pos.mpr hC_ne.card_pos
  obtain ⟨B₁', hmemB₁, hcB₁⟩ := exists_prod_zero_finset B₁
  obtain ⟨B₂', hmemB₂, hcB₂⟩ := exists_prod_zero_finset B₂
  obtain ⟨A, hmemA, hA_card⟩ := exists_biUnion_prod_finset C_idx col
  have hA_pos : (0 : ℝ) < #A := by
    by_contra hle; push Not at hle
    have h0 : #A = 0 := Nat.le_zero.mp (by exact_mod_cast hle)
    rw [hA_card, Finset.sum_eq_zero_iff] at h0
    obtain ⟨x, hx⟩ := hf_ne_zero; apply hx; dsimp only [f]; rw [diagConvSum_apply]
    exact Finset.sum_eq_zero fun g hg ↦ by
      simp [Finset.card_eq_zero.mp (h0 g hg), diffConv_apply, indicatorFun_apply]
  set sumSq : ℝ := ∑ g ∈ C_idx, (#(col g) : ℝ) ^ 2
  have hEf_eq : 𝔼 y : G, f y = sumSq / gcard ^ 2 := by
    dsimp only [f, gcard, sumSq]; rw [expect_diagConvSum]; simp_rw [div_pow, ← Finset.sum_div]
  have hA_sum : (#A : ℝ) = ∑ g ∈ C_idx, (#(col g) : ℝ) := by exact_mod_cast hA_card
  have hcs : (#A : ℝ) ^ 2 ≤ (#C_idx : ℝ) * sumSq := by
    rw [hA_sum]; exact sq_sum_le_card_mul_sum_sq (s := C_idx) (f := fun g ↦ (#(col g) : ℝ))
  have hsumSq_pos : 0 < sumSq :=
    pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos hA_pos) hcs) hC_pos.le
  let ζ : ℝ := gcard * sumSq / (#A : ℝ) ^ 2
  have hζ_pos : 0 < ζ := div_pos (mul_pos hG_pos hsumSq_pos) (sq_pos_of_pos hA_pos)
  have hζ_ge : gcard / (#C_idx : ℝ) ≤ ζ := by
    rw [div_le_div_iff₀ hC_pos (sq_pos_of_pos hA_pos)]
    exact (mul_le_mul_of_nonneg_left hcs hG_pos.le).trans_eq (by ring)
  have hΦ_zero : ∀ y : G, diffConv (normalizedIndicator A) (normalizedIndicator A) (0, y) =
      ζ * normalizedDensity f y := fun y ↦ by
    have hconv := diffConv_normalizedIndicator_biUnion_zero C_idx col hmemA y
    rw [hconv, normalizedDensity_apply, hEf_eq]; dsimp only [ζ, gcard, f]
    field_simp [hG_pos.ne', hA_pos.ne', hsumSq_pos.ne']
  obtain ⟨hB'_0, hB'_ne⟩ := diffConv_normalizedIndicator_prod_zero hmemB₁ hcB₁ hmemB₂ hcB₂
  have hLA_eq :
      expectLpNormWeighted (diffConv (normalizedIndicator B₁') (normalizedIndicator B₂')) p
        (diffConv (normalizedIndicator A) (normalizedIndicator A)) = ζ * Lf := by
    have hexp : 𝔼 q : G × G, diffConv (normalizedIndicator B₁') (normalizedIndicator B₂') q *
          |diffConv (normalizedIndicator A) (normalizedIndicator A) q| ^ p =
        ζ ^ p * 𝔼 y : G, diffConv (normalizedIndicator B₁) (normalizedIndicator B₂) y *
          |normalizedDensity f y| ^ p := by
      rw [expect_prod_zero_mul _ _ hB'_0 hB'_ne, Finset.mul_expect]
      refine Finset.expect_congr rfl fun y _ ↦ ?_
      rw [hΦ_zero y, abs_mul, abs_of_nonneg hζ_pos.le, mul_pow]; ring
    have hnn : 0 ≤ 𝔼 y : G, diffConv (normalizedIndicator B₁) (normalizedIndicator B₂) y *
        |normalizedDensity f y| ^ p := Finset.expect_nonneg fun y _ ↦ mul_nonneg
      (diffConv_nonneg (normalizedIndicator_nonneg _) (normalizedIndicator_nonneg _) y)
        (by positivity)
    dsimp only [Lf]
    rw [expectLpNormWeighted_def, expectLpNormWeighted_def, hexp,
      Real.mul_rpow (pow_nonneg hζ_pos.le p) hnn, ← Real.rpow_natCast ζ p,
      ← Real.rpow_mul hζ_pos.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
  obtain ⟨M₁', hM₁'_sub, M₂', hM₂'_sub, hM₁'_ne, hM₂'_ne, hSift_in, hSift_dens⟩ := hSift
    ⟨(0, hB₁.choose), (hmemB₁ _ _).mpr ⟨rfl, hB₁.choose_spec⟩⟩
    ⟨(0, hB₂.choose), (hmemB₂ _ _).mpr ⟨rfl, hB₂.choose_spec⟩⟩
    hp (by rw [hLA_eq]; exact mul_pos hζ_pos hLp_pos)
  obtain ⟨M₁, hM₁_sub, hM₁_ne, hmemM₁, hcM₁⟩ :=
    exists_proj_snd_prod_zero hM₁'_ne (fun a b h ↦ (hmemB₁ a b).mp (hM₁'_sub h))
  obtain ⟨M₂, hM₂_sub, hM₂_ne, hmemM₂, hcM₂⟩ :=
    exists_proj_snd_prod_zero hM₂'_ne (fun a b h ↦ (hmemB₂ a b).mp (hM₂'_sub h))
  refine ⟨M₁, hM₁_sub, M₂, hM₂_sub, hM₁_ne, hM₂_ne, ?_, ?_⟩
  · obtain ⟨hM'_0, hM'_ne⟩ := diffConv_normalizedIndicator_prod_zero hmemM₁ hcM₁ hmemM₂ hcM₂
    refine hSift_in.trans_eq ?_
    rw [expectInner_def, expectInner_def, expect_prod_zero_mul _ _ hM'_0 hM'_ne]
    refine Finset.expect_congr rfl fun y _ ↦ ?_; congr 1
    have hmem : (0, y) ∈ Finset.univ.filter (fun q : G × G ↦ (1 - ε) *
          expectLpNormWeighted (diffConv (normalizedIndicator B₁') (normalizedIndicator B₂')) p
            (diffConv (normalizedIndicator A) (normalizedIndicator A)) <
          diffConv (normalizedIndicator A) (normalizedIndicator A) q) ↔
        y ∈ Finset.univ.filter (fun x : G ↦ (1 - ε) * Lf < normalizedDensity f x) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hΦ_zero y, hLA_eq]
      rw [mul_left_comm (1 - ε) ζ Lf]
      exact ⟨fun h ↦ lt_of_mul_lt_mul_left h hζ_pos.le, fun h ↦ mul_lt_mul_of_pos_left h hζ_pos⟩
    by_cases hy : y ∈ Finset.univ.filter fun x : G ↦ (1 - ε) * Lf < normalizedDensity f x
    · rw [indicatorFun_eq_one_of_mem (hmem.mpr hy), indicatorFun_eq_one_of_mem hy]
    · rw [indicatorFun_eq_zero_of_notMem (fun h ↦ hy (hmem.mp h)),
        indicatorFun_eq_zero_of_notMem hy]
  · have hA_dens : (2 : ℝ) ^ (-d) ≤ (#A : ℝ) / (gcard * (#C_idx : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hG_pos hC_pos), hA_sum, ← mul_assoc]; exact hcol
    have hE_A : 𝔼 q : G × G, indicatorFun A q = (#A : ℝ) / gcard ^ 2 := by
      rw [expect_indicatorFun, Fintype.card_prod]; dsimp only [gcard]; push_cast; rw [sq]
    have hfac : (#A : ℝ) / (gcard * (#C_idx : ℝ)) ≤ ((#A : ℝ) / gcard ^ 2) * ζ := by
      have h1 := mul_le_mul_of_nonneg_left hζ_ge (show 0 ≤ (#A : ℝ) / gcard ^ 2 by positivity)
      refine le_trans (le_of_eq ?_) h1; field_simp [hC_pos.ne', hG_pos.ne']
    have hprod_le : (2 : ℝ) ^ (-d) * Lf ≤
        (𝔼 q : G × G, indicatorFun A q) *
          expectLpNormWeighted (diffConv (normalizedIndicator B₁') (normalizedIndicator B₂')) p
            (diffConv (normalizedIndicator A) (normalizedIndicator A)) := by
      rw [hE_A, hLA_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hA_dens.trans hfac) hLp_pos.le
    have hLA_prod_le : (𝔼 q : G × G, indicatorFun A q) *
        expectLpNormWeighted (diffConv (normalizedIndicator B₁') (normalizedIndicator B₂')) p
          (diffConv (normalizedIndicator A) (normalizedIndicator A)) ≤ 1 :=
      expect_indicatorFun_mul_expectLpNormWeighted_le_one
        ⟨(0, hB₁.choose), (hmemB₁ _ _).mpr ⟨rfl, hB₁.choose_spec⟩⟩
        ⟨(0, hB₂.choose), (hmemB₂ _ _).mpr ⟨rfl, hB₂.choose_spec⟩⟩
        (Finset.card_pos.mp (Nat.cast_pos.mp hA_pos)) hp
    have hbase_nn : 0 ≤ (2 : ℝ) ^ (-d) * Lf := mul_nonneg (by positivity) hLp_pos.le
    have hbase_le : (2 : ℝ) ^ (-d) * Lf ≤ 1 := hprod_le.trans hLA_prod_le
    have hexp_le : 2 * p + C₀ ≤ (C₀ + 2) * p := by
      have : C₀ ≤ C₀ * p := Nat.le_mul_of_pos_right C₀ hp
      nlinarith
    rw [hcM₁, hcM₂, hcB₁, hcB₂] at hSift_dens
    calc ((2 : ℝ) ^ (-d) * Lf) ^ ((C₀ + 2) * p)
        ≤ ((2 : ℝ) ^ (-d) * Lf) ^ (2 * p + C₀) :=
          pow_le_pow_of_le_one hbase_nn hbase_le hexp_le
      _ ≤ ((𝔼 q : G × G, indicatorFun A q) *
            expectLpNormWeighted (diffConv (normalizedIndicator B₁') (normalizedIndicator B₂')) p
              (diffConv (normalizedIndicator A) (normalizedIndicator A))) ^ (2 * p + C₀) :=
          pow_le_pow_left₀ hbase_nn hprod_le _
      _ ≤ min ((#M₁ : ℝ) / (#B₁ : ℝ)) ((#M₂ : ℝ) / (#B₂ : ℝ)) := hSift_dens

end RobustWitnessGen

end Papers.arxiv_2404_07380
