module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janani Sundaresan, "Optimal Communication
   Complexity of Chained Index", arXiv:2404.07026, https://arxiv.org/abs/2404.07026. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hierarchical Weighted-Coverage Objective for Streaming Submodular Maximization (Section 4.2)

This module constructs the hierarchical product-measure weighted-coverage family `covObj sel`
(on top of `Cslib.Algorithms.Lean.Submodular.weightedCoverage`) used in the Feldman–Norouzi-Fard–
Svensson–Zenklusen reduction (`prop:chain-submod-maxim`), proving monotonicity, submodularity,
prefix-visibility, completeness (`covObj sel S* = 1`), and the `1 / 2 + (2 + log ℓ) / √ℓ` soundness
upper bound for subsets avoiding the planted `ℓ`-element solution.

## Main definitions

* `Papers.arxiv_2404_07026.SubmodElem`: ground universe `(Fin ℓ × Fin n) ⊕ (Fin ℓ × Fin n)`.
* `Papers.arxiv_2404_07026.covObj`: hierarchical weighted-coverage objective `f_σ`.

## Main results

* `Papers.arxiv_2404_07026.covObj_planted_eq_one`: planted solution achieves value `1`.
* `Papers.arxiv_2404_07026.covObj_avoid_planted_le`: any `≤ ℓ` subset avoiding the planted
  elements has coverage at most `1 / 2 + (2 + log ℓ) / √ℓ`.
* `Papers.arxiv_2404_07026.submod_gap_le_half_eps`: threshold `ℓ₀ = max 2 ⌈(12 / ε)^4⌉`.
-/

public section

namespace Papers.arxiv_2404_07026

open Cslib.Probability.PMF
open Cslib.Algorithms.Lean.Submodular (IsSubmodular weightedCoverage weightedCoverage_empty
  monotone_weightedCoverage isSubmodular_weightedCoverage)
open scoped ENNReal unitInterval

/-- Ground universe for the hierarchical coverage reduction of `chain_{n, ℓ}`:
`Sum.inl (i, j)` is the `j`-th active element of layer `i`; `Sum.inr (i, t)` is a zero-coverage
dummy element of layer `i`. -/
abbrev SubmodElem (n ℓ : ℕ) : Type := (Fin ℓ × Fin n) ⊕ (Fin ℓ × Fin n)

/-- Layer index of an element of `SubmodElem n ℓ`. -/
def elemLayer {n ℓ : ℕ} : SubmodElem n ℓ → Fin ℓ
  | Sum.inl (i, _) => i
  | Sum.inr (i, _) => i

@[simp] theorem elemLayer_inl {n ℓ : ℕ} (i : Fin ℓ) (j : Fin n) :
    elemLayer (Sum.inl (i, j) : SubmodElem n ℓ) = i := by rfl

@[simp] theorem elemLayer_inr {n ℓ : ℕ} (i : Fin ℓ) (j : Fin n) :
    elemLayer (Sum.inr (i, j) : SubmodElem n ℓ) = i := by rfl

/-- Survival curve `S_t = √(1 - t / ℓ)` for `0 ≤ t ≤ ℓ`. -/
private noncomputable def survVal (ℓ t : ℕ) : ℝ :=
  Real.sqrt (1 - (t : ℝ) / (ℓ : ℝ))

private theorem survVal_zero {ℓ : ℕ} : survVal ℓ 0 = 1 := by
  simp [survVal]

private theorem survVal_self {ℓ : ℕ} (hℓ : 0 < ℓ) : survVal ℓ ℓ = 0 := by
  have hℓ' : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  simp [survVal, div_self hℓ']

private theorem survVal_pos {ℓ t : ℕ} (ht : t < ℓ) : 0 < survVal ℓ t := by
  apply Real.sqrt_pos.mpr
  have hlt : (t : ℝ) / (ℓ : ℝ) < 1 :=
    (div_lt_one (by exact_mod_cast (Nat.zero_le t |>.trans_lt ht))).mpr (by exact_mod_cast ht)
  linarith

private theorem survVal_le_one {ℓ t : ℕ} : survVal ℓ t ≤ 1 := by
  rw [← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  have : (0 : ℝ) ≤ (t : ℝ) / (ℓ : ℝ) := by positivity
  linarith

private theorem survVal_antitone {ℓ t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : survVal ℓ t₂ ≤ survVal ℓ t₁ := by
  apply Real.sqrt_le_sqrt
  have : (t₁ : ℝ) / (ℓ : ℝ) ≤ (t₂ : ℝ) / (ℓ : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg ℓ)
  linarith

private theorem survVal_sq {ℓ t : ℕ} (ht : t ≤ ℓ) :
    survVal ℓ t ^ 2 = 1 - (t : ℝ) / (ℓ : ℝ) := by
  apply Real.sq_sqrt
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp
  · have hle : (t : ℝ) / (ℓ : ℝ) ≤ 1 :=
      (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hℓ)).mpr (Nat.cast_le.mpr ht)
    linarith

/-- Per-layer Bernoulli probability `p_i = 1 - S_{i+1} / S_i ∈ [0, 1]`. -/
private noncomputable def layerProb (ℓ : ℕ) (i : Fin ℓ) : I :=
  ⟨1 - survVal ℓ (i.1 + 1) / survVal ℓ i.1,
    by
      have hpos : 0 < survVal ℓ i.1 := survVal_pos i.2
      have hle : survVal ℓ (i.1 + 1) ≤ survVal ℓ i.1 := survVal_antitone (Nat.le_succ _)
      have : survVal ℓ (i.1 + 1) / survVal ℓ i.1 ≤ 1 := (div_le_one hpos).mpr hle
      linarith,
    by
      have : 0 ≤ survVal ℓ (i.1 + 1) / survVal ℓ i.1 :=
        div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      linarith⟩

private theorem one_sub_layerProb (ℓ : ℕ) (i : Fin ℓ) :
    1 - (layerProb ℓ i : ℝ) = survVal ℓ (i.1 + 1) / survVal ℓ i.1 := by
  simp [layerProb]

private theorem layerProb_last {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (layerProb ℓ ⟨ℓ - 1, Nat.sub_lt hℓ one_pos⟩ : ℝ) = 1 := by
  dsimp only [layerProb]
  have hsub : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ
  rw [hsub, survVal_self hℓ, zero_div, sub_zero]

/-- Product probability measure `μ` on `Fin ℓ → Fin n → Bool` with independent coordinates
`u i j ~ Bernoulli(p_i)`. -/
private noncomputable def covMeasure (n ℓ : ℕ) : PMF (Fin ℓ → Fin n → Bool) :=
  pi fun i : Fin ℓ => pi fun _ : Fin n => coin (layerProb ℓ i)

/-- Coverage set of each element in `SubmodElem n ℓ` under hidden indices `sel : Fin ℓ → Fin n`. -/
private def covSet {n ℓ : ℕ} (sel : Fin ℓ → Fin n) :
    SubmodElem n ℓ → Finset (Fin ℓ → Fin n → Bool)
  | Sum.inr _ => ∅
  | Sum.inl (i, j) =>
      Finset.univ.filter fun u : Fin ℓ → Fin n → Bool =>
        (∀ r : Fin ℓ, r < i → u r (sel r) = false) ∧ u i j = true

/-- Monotone submodular weighted-coverage objective `f_σ` (`Cslib.Algorithms.Lean.Submodular`). -/
noncomputable def covObj {n ℓ : ℕ} (sel : Fin ℓ → Fin n) (S : Finset (SubmodElem n ℓ)) : ℝ :=
  weightedCoverage (covSet sel) (fun u => (covMeasure n ℓ u).toReal) S

theorem covObj_empty {n ℓ : ℕ} (sel : Fin ℓ → Fin n) : covObj sel ∅ = 0 :=
  weightedCoverage_empty _ _

theorem covObj_monotone {n ℓ : ℕ} (sel : Fin ℓ → Fin n) : Monotone (covObj sel) :=
  monotone_weightedCoverage _ fun _ => ENNReal.toReal_nonneg

theorem covObj_submodular {n ℓ : ℕ} (sel : Fin ℓ → Fin n) : IsSubmodular (covObj sel) :=
  isSubmodular_weightedCoverage _ fun _ => ENNReal.toReal_nonneg

theorem covObj_nonneg {n ℓ : ℕ} (sel : Fin ℓ → Fin n) (S : Finset (SubmodElem n ℓ)) :
    0 ≤ covObj sel S := by
  rw [← covObj_empty sel]
  exact covObj_monotone sel (Finset.empty_subset S)

theorem covObj_le_one {n ℓ : ℕ} (sel : Fin ℓ → Fin n) (S : Finset (SubmodElem n ℓ)) :
    covObj sel S ≤ 1 := by
  unfold covObj weightedCoverage
  calc
    ∑ u ∈ S.biUnion (covSet sel), (covMeasure n ℓ u).toReal
      ≤ ∑ u : Fin ℓ → Fin n → Bool, (covMeasure n ℓ u).toReal :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    _ = 1 := sum_toReal (covMeasure n ℓ)

/-- Visibility property: `covObj sel S` depends ONLY on `sel r` for layers `r` strictly preceding
the maximum layer appearing in `S`. -/
theorem covObj_congr_prefix {n ℓ : ℕ} {σ₁ σ₂ : Fin ℓ → Fin n} (i : Fin ℓ)
    (hσ : ∀ r : Fin ℓ, r < i → σ₁ r = σ₂ r)
    {S : Finset (SubmodElem n ℓ)} (hS : ∀ e ∈ S, elemLayer e ≤ i) :
    covObj σ₁ S = covObj σ₂ S := by
  unfold covObj weightedCoverage
  congr 1
  refine Finset.biUnion_congr rfl fun e he => ?_
  cases e with
  | inr p => rfl
  | inl p =>
    have hp : p.1 ≤ i := hS (Sum.inl p) he
    ext u
    simp only [covSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr ?_ Iff.rfl
    exact forall_congr' fun r => imp_congr_right fun hr => by rw [hσ r (lt_of_lt_of_le hr hp)]

/-- Product formula for the `covMeasure`-weight of any coordinate-wise Boolean rectangle. -/
private theorem sum_covMeasure_rect {n ℓ : ℕ} (allow : Fin ℓ → Fin n → Finset Bool) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin ℓ → Fin n → Bool => ∀ r j, u r j ∈ allow r j),
      (covMeasure n ℓ u).toReal =
    ∏ r : Fin ℓ, ∏ j : Fin n, ∑ b ∈ allow r j, (coin (layerProb ℓ r) b).toReal := by
  have hsum :
      ∑ u ∈ Finset.univ.filter (fun u : Fin ℓ → Fin n → Bool => ∀ r j, u r j ∈ allow r j),
        (covMeasure n ℓ u).toReal =
      ∑ u : Fin ℓ → Fin n → Bool,
        ∏ r : Fin ℓ, ∏ j : Fin n,
          if u r j ∈ allow r j then (coin (layerProb ℓ r) (u r j)).toReal else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : ∀ r j, u r j ∈ allow r j
    · simp only [h, implies_true, ↓reduceIte, covMeasure, pi_apply, ENNReal.toReal_prod]
    · simp only [h, ↓reduceIte]
      push Not at h
      rcases h with ⟨r₀, j₀, hnot⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ r₀)
        (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hnot]))
  rw [hsum]
  rw [← Fintype.prod_sum (fun r (row : Fin n → Bool) =>
    ∏ j : Fin n, if row j ∈ allow r j then (coin (layerProb ℓ r) (row j)).toReal else 0)]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [← Fintype.prod_sum (fun j (b : Bool) =>
    if b ∈ allow r j then (coin (layerProb ℓ r) b).toReal else 0)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  congr 1; ext b; simp

/-- When `z = true`, the planted set `S* = {Sum.inl (i, sel i) | i : Fin ℓ}` has size `ℓ` and
achieves `covObj sel S* = 1`. -/
theorem covObj_planted_eq_one {n ℓ : ℕ} (hℓ : 0 < ℓ) (sel : Fin ℓ → Fin n) :
    covObj sel (Finset.univ.image fun i : Fin ℓ => Sum.inl (i, sel i)) = 1 := by
  classical
  unfold covObj weightedCoverage
  rw [← sum_toReal (covMeasure n ℓ)]
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
  -- Every `u` NOT covered by `S*` must have `u r (sel r) = false` for ALL `r : Fin ℓ`.
  have hall : ∀ r : Fin ℓ, u r (sel r) = false := by
    by_contra hnot
    push Not at hnot
    have hex : ∃ m : ℕ, ∃ hm : m < ℓ, u ⟨m, hm⟩ (sel ⟨m, hm⟩) = true := by
      rcases hnot with ⟨r, hr⟩
      exact ⟨r.1, r.2, Bool.eq_true_of_not_eq_false hr⟩
    let m₀ := Nat.find hex
    obtain ⟨hm₀, hu₀⟩ := Nat.find_spec hex
    apply hu
    rw [Finset.mem_biUnion]
    refine ⟨Sum.inl (⟨m₀, hm₀⟩, sel ⟨m₀, hm₀⟩),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    simp only [covSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun r hr => ?_, hu₀⟩
    by_contra hne
    exact Nat.find_min hex hr ⟨r.2, Bool.eq_true_of_not_eq_false hne⟩
  -- Since `layerProb ℓ (ℓ - 1) = 1`, `coin 1 false = 0`, hence `covMeasure n ℓ u = 0`.
  have hzero : covMeasure n ℓ u = 0 := by
    simp only [covMeasure, pi_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨ℓ - 1, Nat.sub_lt hℓ one_pos⟩) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ (sel ⟨ℓ - 1, Nat.sub_lt hℓ one_pos⟩)) ?_
    rw [hall ⟨ℓ - 1, Nat.sub_lt hℓ one_pos⟩, coin_apply, layerProb_last hℓ]
    simp
  simp [hzero]

/-- Product of `(1 - p_r)` for `r < t` telescopes to `survVal ℓ t`. -/
private theorem prod_one_sub_layerProb_lt {ℓ : ℕ} (t : Fin ℓ) :
    ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ => r < t), (1 - (layerProb ℓ r : ℝ)) =
      survVal ℓ t.1 := by
  have hbij :
      ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ => r < t), (1 - (layerProb ℓ r : ℝ)) =
      ∏ k ∈ Finset.range t.1, (survVal ℓ (k + 1) / survVal ℓ k) := by
    refine Finset.prod_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
    · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro k hk
      have hkt : k < t.1 := Finset.mem_range.mp hk
      exact ⟨⟨k, hkt.trans t.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkt⟩, rfl⟩
    · intro r _; exact one_sub_layerProb ℓ r
  rw [hbij]
  have htele : ∀ m : ℕ, m < ℓ →
      ∏ k ∈ Finset.range m, (survVal ℓ (k + 1) / survVal ℓ k) = survVal ℓ m := by
    intro m
    induction m with
    | zero => intro _; simp [survVal_zero]
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, ih (by omega),
        mul_div_cancel₀ _ (survVal_pos (by omega)).ne']
  exact htele t.1 t.2

/-- Elementary MVT bound on `(b - a) * a * log a` vs. the antiderivative
`F(s) = s² log s / 2 - s² / 4`: for `0 < a ≤ b ≤ 1`,
`(b - a) * (a * log a) ≤ (F b - F a) + (b - a)² * (-log a)`. -/
private theorem step_mul_log_le_antideriv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (b - a) * (a * Real.log a) ≤
      (((b ^ 2 / 2) * Real.log b - b ^ 2 / 4) - ((a ^ 2 / 2) * Real.log a - a ^ 2 / 4)) +
        (b - a) ^ 2 * (-Real.log a) := by
  by_cases heq : a = b
  · subst heq; simp
  have hlt : a < b := lt_of_le_of_ne hab heq
  let F : ℝ → ℝ := fun x => (x ^ 2 / 2) * Real.log x - x ^ 2 / 4
  have hF_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt F (x * Real.log x) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const 2
      simpa using this
    have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (x / 2) x := by
      have := (hasDerivAt_pow 2 x).div_const 4
      convert this using 1; ring
    have hprod := (h1.mul h2).sub h3
    convert hprod using 1
    field_simp; ring
  have hF_cont : ContinuousOn F (Set.Icc a b) := fun x hx =>
    (hF_deriv x hx).continuousAt.continuousWithinAt
  have hF_diff : DifferentiableOn ℝ F (Set.Ioo a b) := fun x hx =>
    (hF_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope F hlt hF_cont hF_diff
  have hFc : deriv F c = c * Real.log c := (hF_deriv c ⟨hc.1.le, hc.2.le⟩).deriv
  rw [hFc, eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
  -- Now bound `a * log a - c * log c ≤ (b - a) * (-log a)` via MVT on `φ(x) = x * log x`.
  let φ : ℝ → ℝ := fun x => x * Real.log x
  have hφ_deriv : ∀ x ∈ Set.Icc a c, HasDerivAt φ (Real.log x + 1) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx_pos.ne')
    have hfun : (id * Real.log : ℝ → ℝ) = φ := rfl
    rw [hfun, id_eq, one_mul, mul_inv_cancel₀ hx_pos.ne'] at h
    exact h
  have hφ_cont : ContinuousOn φ (Set.Icc a c) := fun x hx =>
    (hφ_deriv x hx).continuousAt.continuousWithinAt
  have hφ_diff : DifferentiableOn ℝ φ (Set.Ioo a c) := fun x hx =>
    (hφ_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨d, hd, hslope2⟩ := exists_deriv_eq_slope φ hc.1 hφ_cont hφ_diff
  have hφd : deriv φ d = Real.log d + 1 := (hφ_deriv d ⟨hd.1.le, hd.2.le⟩).deriv
  rw [hφd, eq_div_iff (sub_pos.mpr hc.1).ne'] at hslope2
  have hd_ge_a : a ≤ d := hd.1.le
  have hlog_le : Real.log a ≤ Real.log d := Real.log_le_log ha hd_ge_a
  have hneg_log_nonneg : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha.le (hab.trans hb1))
  have hdiff_le : a * Real.log a - c * Real.log c ≤ (b - a) * (-Real.log a) := by
    have h1 : a * Real.log a - c * Real.log c = -(Real.log d + 1) * (c - a) := by
      dsimp only [φ] at hslope2; linarith
    have h2 : -(Real.log d + 1) ≤ -Real.log a := by linarith
    have h3 : -(Real.log d + 1) * (c - a) ≤ (-Real.log a) * (c - a) :=
      mul_le_mul_of_nonneg_right h2 (sub_pos.mpr hc.1).le
    have h4 : (-Real.log a) * (c - a) ≤ (-Real.log a) * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [hc.2]) hneg_log_nonneg
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff_le (sub_pos.mpr hlt).le
  dsimp only [F] at hslope
  nlinarith

/-- Soundness upper bound when `z = false`: if `S : Finset (SubmodElem n ℓ)` avoids all planted
elements `Sum.inl (i, sel i)` and has `S.card ≤ ℓ` (`ℓ ≥ 2`), then
`covObj sel S ≤ 1 / 2 + (2 + Real.log ℓ) / Real.sqrt ℓ`. -/
theorem covObj_avoid_planted_le {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) (sel : Fin ℓ → Fin n)
    {S : Finset (SubmodElem n ℓ)} (havoid : ∀ i : Fin ℓ, Sum.inl (i, sel i) ∉ S)
    (hcard : S.card ≤ ℓ) :
    covObj sel S ≤ 1 / 2 + (2 + Real.log ℓ) / Real.sqrt ℓ := by
  classical
  have hℓ0 : 0 < ℓ := by omega
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0
  let mLayer (r : Fin ℓ) : ℕ := (Finset.univ.filter fun j : Fin n => Sum.inl (r, j) ∈ S).card
  have hsum_m : ∑ r : Fin ℓ, mLayer r ≤ ℓ := by
    have hle : ∑ r : Fin ℓ, mLayer r ≤ S.card := by
      let act := S.filter fun e => match e with | Sum.inl _ => true | Sum.inr _ => false
      have hpart := Finset.card_eq_sum_card_fiberwise (f := elemLayer) (s := act)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      have hact_le : act.card ≤ S.card := Finset.card_filter_le _ _
      refine le_trans ?_ hact_le
      rw [hpart]
      refine Finset.sum_le_sum fun r _ => ?_
      refine le_of_eq ?_
      refine Finset.card_bij (fun j _ => Sum.inl (r, j)) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [act, elemLayer, hj]
      · intro j₁ _ j₂ _ h; exact (Prod.mk.inj (Sum.inl.inj h)).2
      · intro e he
        simp only [Finset.mem_filter, act] at he
        cases e with
        | inr _ => simp at he
        | inl p =>
          have hpr : p.1 = r := he.2
          subst hpr
          exact ⟨p.2, by simp [he.1.1], rfl⟩
    exact hle.trans hcard
  -- Partition `⋃_{e ∈ S} covSet sel e` across the `ℓ` disjoint events `E_t`.
  let eventE (t : Fin ℓ) : Finset (Fin ℓ → Fin n → Bool) :=
    Finset.univ.filter fun u => (∀ r : Fin ℓ, r < t → u r (sel r) = false) ∧ u t (sel t) = true
  have hE_disj : ∀ t₁ t₂ : Fin ℓ, t₁ ≠ t₂ → Disjoint (eventE t₁) (eventE t₂) := by
    intro t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [eventE, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h2.1 t₁ hlt; rw [h1.2] at this; exact Bool.noConfusion this
    · have := h1.1 t₂ hgt; rw [h2.2] at this; exact Bool.noConfusion this
  -- Evaluate `covObj sel S` as `∑ t : Fin ℓ, ∑ u ∈ eventE t ∩ ⋃ covSet, (μ u).toReal`.
  let Ucov := S.biUnion (covSet sel)
  have hcov_split :
      covObj sel S = ∑ t : Fin ℓ, ∑ u ∈ eventE t ∩ Ucov, (covMeasure n ℓ u).toReal := by
    unfold covObj weightedCoverage
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ))
        (fun t => eventE t ∩ Ucov) :=
      fun t₁ _ t₂ _ hne =>
        (hE_disj t₁ t₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.sum_biUnion hdisj]
    symm
    refine Finset.sum_subset (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
      fun u hu hnot => ?_
    -- Any `u` outside `⋃_t eventE t` has `u r (sel r) = false` for all `r`, so `covMeasure = 0`.
    have hall : ∀ r : Fin ℓ, u r (sel r) = false := by
      by_contra h
      push Not at h
      have hex : ∃ m : ℕ, ∃ hm : m < ℓ, u ⟨m, hm⟩ (sel ⟨m, hm⟩) = true := by
        rcases h with ⟨r, hr⟩; exact ⟨r.1, r.2, Bool.eq_true_of_not_eq_false hr⟩
      let m₀ := Nat.find hex
      obtain ⟨hm₀, hu₀⟩ := Nat.find_spec hex
      apply hnot
      rw [Finset.mem_biUnion]
      refine ⟨⟨m₀, hm₀⟩, Finset.mem_univ _, Finset.mem_inter.mpr ⟨?_, hu⟩⟩
      simp only [eventE, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun r hr => ?_, hu₀⟩
      by_contra hne
      exact Nat.find_min hex hr ⟨r.2, Bool.eq_true_of_not_eq_false hne⟩
    have hzero : covMeasure n ℓ u = 0 := by
      simp only [covMeasure, pi_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨ℓ - 1, Nat.sub_lt hℓ0 one_pos⟩) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ (sel ⟨ℓ - 1, Nat.sub_lt hℓ0 one_pos⟩)) ?_
      rw [hall ⟨ℓ - 1, Nat.sub_lt hℓ0 one_pos⟩, coin_apply, layerProb_last hℓ0]
      simp
    simp [hzero]
  -- Measure of `eventE t` is `w_t = S_t - S_{t+1}`.
  let wVal (t : Fin ℓ) : ℝ := survVal ℓ t.1 - survVal ℓ (t.1 + 1)
  have hw_nonneg (t : Fin ℓ) : 0 ≤ wVal t := sub_nonneg.mpr (survVal_antitone (Nat.le_succ _))
  have hE_mass (t : Fin ℓ) :
      ∑ u ∈ eventE t, (covMeasure n ℓ u).toReal = wVal t := by
    let allow (r : Fin ℓ) (j : Fin n) : Finset Bool :=
      if r < t ∧ j = sel r then {false}
      else if r = t ∧ j = sel r then {true}
      else Finset.univ
    have hfilt : eventE t =
        Finset.univ.filter fun u : Fin ℓ → Fin n → Bool => ∀ r j, u r j ∈ allow r j := by
      ext u
      simp only [eventE, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hlt, heq⟩ r j
        dsimp only [allow]
        split_ifs with h1 h2
        · simp [h1.2, hlt r h1.1]
        · simp [h2.1, h2.2, heq]
        · exact Finset.mem_univ _
      · intro h
        refine ⟨fun r hr => ?_, ?_⟩
        · have h1 := h r (sel r)
          simp only [allow, hr, and_self, ↓reduceIte, Finset.mem_singleton] at h1
          exact h1
        · have h2 := h t (sel t)
          simp only [allow, lt_irrefl, false_and, ↓reduceIte, and_self, Finset.mem_singleton] at h2
          exact h2
    rw [hfilt, sum_covMeasure_rect]
    have hrow (r : Fin ℓ) :
        ∏ j : Fin n, ∑ b ∈ allow r j, (coin (layerProb ℓ r) b).toReal =
        if r < t then 1 - (layerProb ℓ r : ℝ)
        else if r = t then (layerProb ℓ r : ℝ)
        else 1 := by
      have hcoord (j : Fin n) :
          ∑ b ∈ allow r j, (coin (layerProb ℓ r) b).toReal =
          if j = sel r then
            if r < t then 1 - (layerProb ℓ r : ℝ)
            else if r = t then (layerProb ℓ r : ℝ)
            else 1
          else 1 := by
        dsimp only [allow]
        by_cases hj : j = sel r
        · simp only [hj, and_true, ↓reduceIte]
          split_ifs
          · simp [coin_apply_toReal]
          · simp [coin_apply_toReal]
          · exact sum_toReal (coin (layerProb ℓ r))
        · simp only [hj, and_false, ↓reduceIte]
          exact sum_toReal (coin (layerProb ℓ r))
      simp_rw [hcoord]
      rw [Finset.prod_ite_eq']
      simp
    simp_rw [hrow]
    have hprod_split :
        ∏ r : Fin ℓ, (if r < t then 1 - (layerProb ℓ r : ℝ)
          else if r = t then (layerProb ℓ r : ℝ) else 1) =
        (∏ r ∈ Finset.univ.filter (fun r : Fin ℓ => r < t), (1 - (layerProb ℓ r : ℝ))) *
          (layerProb ℓ t : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
      simp only [lt_irrefl, ↓reduceIte]
      rw [mul_comm]
      congr 1
      have h1 : ∀ r ∈ Finset.univ.erase t,
          (if r < t then 1 - (layerProb ℓ r : ℝ)
            else if r = t then (layerProb ℓ r : ℝ) else 1) =
          if r < t then 1 - (layerProb ℓ r : ℝ) else 1 := fun r hr => by
        have hne : r ≠ t := Finset.ne_of_mem_erase hr
        simp [hne]
      rw [Finset.prod_congr rfl h1, Finset.prod_ite, Finset.prod_const_one, mul_one]
      congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        true_and]
      exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
    rw [hprod_split, prod_one_sub_layerProb_lt t]
    simp only [layerProb, wVal]
    have hpos : survVal ℓ t.1 ≠ 0 := (survVal_pos t.2).ne'
    field_simp
  -- For `t < ℓ - 1`, exact product formula on `eventE t ∩ Ucov`:
  have hterm_eq (t : Fin ℓ) :
      ∑ u ∈ eventE t ∩ Ucov, (covMeasure n ℓ u).toReal =
        wVal t * (1 - ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ => r ≤ t),
          (1 - (layerProb ℓ r : ℝ)) ^ mLayer r) := by
    have hcompl :
        ∑ u ∈ eventE t ∩ Ucov, (covMeasure n ℓ u).toReal +
        ∑ u ∈ eventE t \ Ucov, (covMeasure n ℓ u).toReal =
        ∑ u ∈ eventE t, (covMeasure n ℓ u).toReal := by
      have hdisj' : Disjoint (eventE t ∩ Ucov) (eventE t \ Ucov) :=
        Finset.disjoint_left.mpr fun _ h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hunion : eventE t ∩ Ucov ∪ eventE t \ Ucov = eventE t := by
        ext u; by_cases hu : u ∈ Ucov <;> simp
      rw [← Finset.sum_union hdisj', hunion]
    -- Characterize `eventE t \ Ucov` as a coordinate rectangle!
    let allow (r : Fin ℓ) (j : Fin n) : Finset Bool :=
      if r < t ∧ j = sel r then {false}
      else if r = t ∧ j = sel r then {true}
      else if r ≤ t ∧ Sum.inl (r, j) ∈ S then {false}
      else Finset.univ
    have hdiff_eq : eventE t \ Ucov =
        Finset.univ.filter fun u : Fin ℓ → Fin n → Bool => ∀ r j, u r j ∈ allow r j := by
      ext u
      simp only [Finset.mem_sdiff, eventE, Ucov, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion]
      constructor
      · intro ⟨⟨hlt, heq⟩, hnot⟩ r j
        dsimp only [allow]
        split_ifs with h1 h2 h3
        · simp [h1.2, hlt r h1.1]
        · simp [h2.1, h2.2, heq]
        · simp only [Finset.mem_singleton]
          by_contra hne
          apply hnot
          refine ⟨Sum.inl (r, j), h3.2, ?_⟩
          simp only [covSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun r' hr' => hlt r' (lt_of_lt_of_le hr' h3.1),
            Bool.eq_true_of_not_eq_false hne⟩
        · exact Finset.mem_univ _
      · intro h
        have hlt : ∀ r : Fin ℓ, r < t → u r (sel r) = false := fun r hr => by
          have := h r (sel r)
          simp only [allow, hr, and_self, ↓reduceIte, Finset.mem_singleton] at this
          exact this
        have heq : u t (sel t) = true := by
          have := h t (sel t)
          simp only [allow, lt_irrefl, false_and, ↓reduceIte, and_self,
            Finset.mem_singleton] at this
          exact this
        refine ⟨⟨hlt, heq⟩, ?_⟩
        rintro ⟨e, heS, hu_cov⟩
        cases e with
        | inr p => simp [covSet] at hu_cov
        | inl p =>
          simp only [covSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu_cov
          by_cases hle : p.1 ≤ t
          · have hjne : p.2 ≠ sel p.1 := fun hj => havoid p.1 (hj ▸ heS)
            have hp := h p.1 p.2
            simp only [allow, hjne, and_false, ↓reduceIte, hle, heS, and_self,
              Finset.mem_singleton] at hp
            rw [hu_cov.2] at hp
            exact Bool.noConfusion hp
          · have hgt : t < p.1 := not_le.mp hle
            have hfalse := hu_cov.1 t hgt
            rw [heq] at hfalse
            exact Bool.noConfusion hfalse
    have hdiff_mass :
        ∑ u ∈ eventE t \ Ucov, (covMeasure n ℓ u).toReal =
        wVal t * ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ => r ≤ t),
          (1 - (layerProb ℓ r : ℝ)) ^ mLayer r := by
      rw [hdiff_eq, sum_covMeasure_rect]
      have hrow (r : Fin ℓ) :
          ∏ j : Fin n, ∑ b ∈ allow r j, (coin (layerProb ℓ r) b).toReal =
          (if r < t then 1 - (layerProb ℓ r : ℝ)
            else if r = t then (layerProb ℓ r : ℝ) else 1) *
          (if r ≤ t then (1 - (layerProb ℓ r : ℝ)) ^ mLayer r else 1) := by
        -- Split off `j = sel r` (which is never in `{j | Sum.inl (r, j) ∈ S}` by `havoid`).
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (sel r))]
        congr 1
        · dsimp only [allow]
          by_cases hlt : r < t
          · simp [hlt, coin_apply_toReal]
          · by_cases heq : r = t
            · simp [heq, coin_apply_toReal]
            · simp only [hlt, heq, false_and, ↓reduceIte, havoid r, and_false]
              exact sum_toReal (coin (layerProb ℓ r))
        · have hother : ∀ j ∈ Finset.univ.erase (sel r),
              ∑ b ∈ allow r j, (coin (layerProb ℓ r) b).toReal =
              if r ≤ t ∧ Sum.inl (r, j) ∈ S then 1 - (layerProb ℓ r : ℝ) else 1 := by
            intro j hj
            have hne : j ≠ sel r := Finset.ne_of_mem_erase hj
            dsimp only [allow]
            simp only [hne, and_false, ↓reduceIte]
            split_ifs
            · simp [coin_apply_toReal]
            · exact sum_toReal (coin (layerProb ℓ r))
          rw [Finset.prod_congr rfl hother]
          by_cases hle : r ≤ t
          · simp only [hle, true_and, ↓reduceIte, Finset.prod_ite, Finset.prod_const_one, mul_one,
              Finset.prod_const]
            congr 2
            ext j
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            exact ⟨fun h => h.2, fun h => ⟨fun (heq : j = sel r) => havoid r (heq ▸ h), h⟩⟩
          · simp [hle]
      simp_rw [hrow, Finset.prod_mul_distrib]
      congr 1
      · -- First factor equals `wVal t` (same product as `hE_mass`).
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
        simp only [lt_irrefl, ↓reduceIte]
        rw [mul_comm]
        have h1 : ∏ r ∈ Finset.univ.erase t,
            (if r < t then 1 - (layerProb ℓ r : ℝ)
              else if r = t then (layerProb ℓ r : ℝ) else 1) =
            ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ => r < t), (1 - (layerProb ℓ r : ℝ)) := by
          have h2 : ∀ r ∈ Finset.univ.erase t,
              (if r < t then 1 - (layerProb ℓ r : ℝ)
                else if r = t then (layerProb ℓ r : ℝ) else 1) =
              if r < t then 1 - (layerProb ℓ r : ℝ) else 1 := fun r hr => by
            simp [Finset.ne_of_mem_erase hr]
          rw [Finset.prod_congr rfl h2, Finset.prod_ite, Finset.prod_const_one, mul_one]
          congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
            and_true, true_and]
          exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
        rw [h1, prod_one_sub_layerProb_lt t]
        simp only [layerProb, wVal]
        have hpos : survVal ℓ t.1 ≠ 0 := (survVal_pos t.2).ne'
        field_simp
      · rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    rw [hE_mass t, hdiff_mass] at hcompl
    linarith
  -- Bound each term `t < ℓ - 1` by tangent at `S_{t+1}`, and term `t = ℓ - 1` by `wVal (ℓ - 1)`.
  let lastT : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ0 one_pos⟩
  let initTs : Finset (Fin ℓ) := Finset.univ.erase lastT
  have hw_le_last (t : Fin ℓ) : wVal t ≤ 1 / Real.sqrt ℓ := by
    have hdiff_sq : survVal ℓ t.1 ^ 2 - survVal ℓ (t.1 + 1) ^ 2 = 1 / (ℓ : ℝ) := by
      rw [survVal_sq t.2.le, survVal_sq t.2]; push_cast; field_simp; ring
    have hsum_ge : 1 / Real.sqrt ℓ ≤ survVal ℓ t.1 + survVal ℓ (t.1 + 1) := by
      have hge1 : survVal ℓ (ℓ - 1) ≤ survVal ℓ t.1 := survVal_antitone (by omega)
      have hval : survVal ℓ (ℓ - 1) = 1 / Real.sqrt ℓ := by
        rw [survVal, Nat.cast_sub hℓ0, Nat.cast_one]
        have : 1 - ((ℓ : ℝ) - 1) / (ℓ : ℝ) = 1 / (ℓ : ℝ) := by field_simp; ring
        rw [this, Real.sqrt_div zero_le_one, Real.sqrt_one]
      have : 0 ≤ survVal ℓ (t.1 + 1) := Real.sqrt_nonneg _
      linarith
    have hpos_sum : 0 < survVal ℓ t.1 + survVal ℓ (t.1 + 1) :=
      lt_of_lt_of_le (by positivity) hsum_ge
    have hweq : wVal t = (1 / (ℓ : ℝ)) / (survVal ℓ t.1 + survVal ℓ (t.1 + 1)) := by
      rw [eq_div_iff hpos_sum.ne']
      dsimp only [wVal]; nlinarith [hdiff_sq]
    rw [hweq]
    calc
      (1 / (ℓ : ℝ)) / (survVal ℓ t.1 + survVal ℓ (t.1 + 1))
        ≤ (1 / (ℓ : ℝ)) / (1 / Real.sqrt ℓ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsum_ge
      _ = 1 / Real.sqrt ℓ := by
          have hsq : Real.sqrt ℓ * Real.sqrt ℓ = (ℓ : ℝ) := Real.mul_self_sqrt hℓ_pos.le
          have hs_ne : Real.sqrt ℓ ≠ 0 := (Real.sqrt_pos.mpr hℓ_pos).ne'
          field_simp; linarith
  -- Tangent bound for `t ∈ initTs` (`t.1 + 1 < ℓ`).
  have htan (t : Fin ℓ) (ht : t ∈ initTs) :
      let x : ℝ := ∑ r ∈ Finset.univ.filter (fun r : Fin ℓ => r ≤ t),
        (mLayer r : ℝ) * (-Real.log (1 - (layerProb ℓ r : ℝ)))
      wVal t * (1 - ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ => r ≤ t),
          (1 - (layerProb ℓ r : ℝ)) ^ mLayer r) ≤
        wVal t * (1 - survVal ℓ (t.1 + 1)) +
        wVal t * (survVal ℓ (t.1 + 1) * Real.log (survVal ℓ (t.1 + 1))) +
        wVal t * survVal ℓ (t.1 + 1) * x := by
    intro x
    have ht_lt : t.1 + 1 < ℓ := by
      have hne : t ≠ lastT := Finset.ne_of_mem_erase ht
      have h1 : t.1 ≠ ℓ - 1 := fun h => hne (Fin.ext h)
      omega
    have hS1_pos : 0 < survVal ℓ (t.1 + 1) := survVal_pos ht_lt
    have hprod_eq :
        ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ => r ≤ t), (1 - (layerProb ℓ r : ℝ)) ^ mLayer r =
        Real.exp (-x) := by
      have hpos_r : ∀ r ∈ Finset.univ.filter (fun r : Fin ℓ => r ≤ t),
          0 < 1 - (layerProb ℓ r : ℝ) := by
        intro r hr
        have hr_le : r ≤ t := (Finset.mem_filter.mp hr).2
        rw [one_sub_layerProb]
        exact div_pos (survVal_pos (lt_of_le_of_lt (Nat.succ_le_succ hr_le) ht_lt))
          (survVal_pos r.2)
      rw [← Real.exp_log (Finset.prod_pos fun r hr => pow_pos (hpos_r r hr) _),
        Real.log_prod fun r hr => (pow_pos (hpos_r r hr) _).ne']
      congr 1
      dsimp only [x]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Real.log_pow]; ring
    rw [hprod_eq]
    have hexp := Real.add_one_le_exp (-x - Real.log (survVal ℓ (t.1 + 1)))
    have hexp_mul := mul_le_mul_of_nonneg_left hexp hS1_pos.le
    have hrew : survVal ℓ (t.1 + 1) * Real.exp (-x - Real.log (survVal ℓ (t.1 + 1))) =
        Real.exp (-x) := by
      rw [Real.exp_sub, Real.exp_log hS1_pos]
      field_simp
    rw [hrew] at hexp_mul
    have h1m : 1 - Real.exp (-x) ≤
        (1 - survVal ℓ (t.1 + 1)) + survVal ℓ (t.1 + 1) * Real.log (survVal ℓ (t.1 + 1)) +
        survVal ℓ (t.1 + 1) * x := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1m (hw_nonneg t)
    linarith
  -- Sum the 3 pieces!
  -- Piece 1: `∑ t : Fin ℓ, wVal t * (1 - S_{t+1}) ≤ 1 / 2 + 1 / (2 √ℓ)`.
  have hsum_w : ∑ t : Fin ℓ, wVal t = 1 := by
    have htele : ∀ m : ℕ, m ≤ ℓ →
        ∑ k ∈ Finset.range m, (survVal ℓ k - survVal ℓ (k + 1)) = 1 - survVal ℓ m := by
      intro m
      induction m with
      | zero => intro _; simp [survVal_zero]
      | succ m ih =>
        intro hm; rw [Finset.sum_range_succ, ih (by omega)]; ring
    have hbij : ∑ t : Fin ℓ, wVal t = ∑ k ∈ Finset.range ℓ, (survVal ℓ k - survVal ℓ (k + 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => survVal ℓ k - survVal ℓ (k + 1)) ℓ]
    rw [hbij, htele ℓ le_rfl, survVal_self hℓ0, sub_zero]
  have hsum_wsq : ∑ t : Fin ℓ, wVal t ^ 2 ≤ 1 / Real.sqrt ℓ := by
    calc
      ∑ t : Fin ℓ, wVal t ^ 2
        ≤ ∑ t : Fin ℓ, wVal t * (1 / Real.sqrt ℓ) := Finset.sum_le_sum fun t _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_left (hw_le_last t) (hw_nonneg t)
      _ = (∑ t : Fin ℓ, wVal t) * (1 / Real.sqrt ℓ) := (Finset.sum_mul ..).symm
      _ = 1 / Real.sqrt ℓ := by rw [hsum_w, one_mul]
  have hpiece1 :
      ∑ t : Fin ℓ, wVal t * (1 - survVal ℓ (t.1 + 1)) ≤ 1 / 2 + 1 / (2 * Real.sqrt ℓ) := by
    have hsq_sum : ∑ t : Fin ℓ, (survVal ℓ t.1 ^ 2 - survVal ℓ (t.1 + 1) ^ 2) = 1 := by
      have hterm_sq (t : Fin ℓ) : survVal ℓ t.1 ^ 2 - survVal ℓ (t.1 + 1) ^ 2 = 1 / (ℓ : ℝ) := by
        rw [survVal_sq t.2.le, survVal_sq t.2]; push_cast; field_simp; ring
      simp_rw [hterm_sq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hid (t : Fin ℓ) :
        wVal t * (1 - survVal ℓ (t.1 + 1)) =
        wVal t - (survVal ℓ t.1 ^ 2 - survVal ℓ (t.1 + 1) ^ 2) / 2 + wVal t ^ 2 / 2 := by
      dsimp only [wVal]; ring
    simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hsum_w,
      hsq_sum]
    have : (∑ t : Fin ℓ, wVal t ^ 2) / 2 ≤ 1 / (2 * Real.sqrt ℓ) := by
      have := div_le_div_of_nonneg_right hsum_wsq (by norm_num : (0 : ℝ) ≤ 2)
      rwa [div_div, mul_comm (Real.sqrt ℓ) 2] at this
    linarith
  -- Piece 2: `∑ t ∈ initTs, wVal t * (S_{t+1} * log S_{t+1}) ≤ -1/4 + (1 + 2 log ℓ) / (2 √ℓ)`.
  have hpiece2 :
      ∑ t ∈ initTs, wVal t * (survVal ℓ (t.1 + 1) * Real.log (survVal ℓ (t.1 + 1))) ≤
        -(1 / 4 : ℝ) + (1 + 2 * Real.log ℓ) / (2 * Real.sqrt ℓ) := by
    let F : ℝ → ℝ := fun x => (x ^ 2 / 2) * Real.log x - x ^ 2 / 4
    have hstep (t : Fin ℓ) (ht : t ∈ initTs) :
        wVal t * (survVal ℓ (t.1 + 1) * Real.log (survVal ℓ (t.1 + 1))) ≤
        (F (survVal ℓ t.1) - F (survVal ℓ (t.1 + 1))) +
          wVal t ^ 2 * ((1 / 2) * Real.log ℓ) := by
      have ht_lt : t.1 + 1 < ℓ := by
        have hne : t ≠ lastT := Finset.ne_of_mem_erase ht
        have : t.1 ≠ ℓ - 1 := fun h => hne (Fin.ext h)
        omega
      have ha_pos : 0 < survVal ℓ (t.1 + 1) := survVal_pos ht_lt
      have hab : survVal ℓ (t.1 + 1) ≤ survVal ℓ t.1 := survVal_antitone (Nat.le_succ _)
      have hmv := step_mul_log_le_antideriv ha_pos hab survVal_le_one
      have hneg_log : -Real.log (survVal ℓ (t.1 + 1)) ≤ (1 / 2) * Real.log ℓ := by
        have hge : 1 / Real.sqrt ℓ ≤ survVal ℓ (t.1 + 1) := by
          have h1 : survVal ℓ (ℓ - 1) ≤ survVal ℓ (t.1 + 1) := survVal_antitone (by omega)
          have hval : survVal ℓ (ℓ - 1) = 1 / Real.sqrt ℓ := by
            rw [survVal, Nat.cast_sub hℓ0, Nat.cast_one]
            have : 1 - ((ℓ : ℝ) - 1) / (ℓ : ℝ) = 1 / (ℓ : ℝ) := by field_simp; ring
            rw [this, Real.sqrt_div zero_le_one, Real.sqrt_one]
          linarith
        have hlog := Real.log_le_log (by positivity) hge
        rw [one_div, Real.log_inv, Real.log_sqrt hℓ_pos.le] at hlog
        linarith
      have hsq_mul := mul_le_mul_of_nonneg_left hneg_log (sq_nonneg (wVal t))
      dsimp only [F, wVal] at hmv hsq_mul ⊢
      linarith
    have hsum1 := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum1
    have htele : ∑ t ∈ initTs, (F (survVal ℓ t.1) - F (survVal ℓ (t.1 + 1))) =
        F (survVal ℓ 0) - F (survVal ℓ (ℓ - 1)) := by
      have hbij : ∑ t ∈ initTs, (F (survVal ℓ t.1) - F (survVal ℓ (t.1 + 1))) =
          ∑ k ∈ Finset.range (ℓ - 1), (F (survVal ℓ k) - F (survVal ℓ (k + 1))) := by
        refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
        · intro t ht
          have hne : t ≠ lastT := Finset.ne_of_mem_erase ht
          have : t.1 ≠ ℓ - 1 := fun h => hne (Fin.ext h)
          exact Finset.mem_range.mpr (by omega)
        · intro t₁ _ t₂ _ h; exact Fin.ext h
        · intro k hk
          have hk' : k < ℓ - 1 := Finset.mem_range.mp hk
          refine ⟨⟨k, by omega⟩, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩, rfl⟩
          have := congrArg Fin.val h; dsimp only [lastT] at this; omega
        · intro _ _; rfl
      rw [hbij]
      have haux : ∀ m : ℕ, ∑ k ∈ Finset.range m, (F (survVal ℓ k) - F (survVal ℓ (k + 1))) =
          F (survVal ℓ 0) - F (survVal ℓ m) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      exact haux (ℓ - 1)
    have hF0 : F (survVal ℓ 0) = -(1 / 4 : ℝ) := by
      simp [F, survVal_zero]
    have hFlast : -F (survVal ℓ (ℓ - 1)) = (Real.log ℓ + 1) / (4 * (ℓ : ℝ)) := by
      have hval : survVal ℓ (ℓ - 1) = 1 / Real.sqrt ℓ := by
        rw [survVal, Nat.cast_sub hℓ0, Nat.cast_one]
        have : 1 - ((ℓ : ℝ) - 1) / (ℓ : ℝ) = 1 / (ℓ : ℝ) := by field_simp; ring
        rw [this, Real.sqrt_div zero_le_one, Real.sqrt_one]
      simp only [F, hval, one_div, inv_pow, Real.sq_sqrt hℓ_pos.le, Real.log_inv,
        Real.log_sqrt hℓ_pos.le]
      field_simp; ring
    have hlog_nonneg : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ))
    have hwsq_init : ∑ t ∈ initTs, wVal t ^ 2 ≤ 1 / Real.sqrt ℓ :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun _ _ _ => sq_nonneg _).trans hsum_wsq
    have h2 : (∑ t ∈ initTs, wVal t ^ 2) * ((1 / 2) * Real.log ℓ) ≤
        Real.log ℓ / (2 * Real.sqrt ℓ) := by
      have := mul_le_mul_of_nonneg_right hwsq_init (by positivity : 0 ≤ (1 / 2) * Real.log ℓ)
      have hr : (1 / Real.sqrt ℓ) * ((1 / 2) * Real.log ℓ) = Real.log ℓ / (2 * Real.sqrt ℓ) := by
        ring
      linarith
    have h1_le : (Real.log ℓ + 1) / (4 * (ℓ : ℝ)) ≤ (1 + Real.log ℓ) / (2 * Real.sqrt ℓ) := by
      have hsqrt_le : Real.sqrt ℓ ≤ 2 * (ℓ : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt ℓ := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ ℓ))
        nlinarith [Real.sq_sqrt hℓ_pos.le]
      exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by nlinarith)
    have hcomb : (1 + Real.log ℓ) / (2 * Real.sqrt ℓ) + Real.log ℓ / (2 * Real.sqrt ℓ) =
        (1 + 2 * Real.log ℓ) / (2 * Real.sqrt ℓ) := by ring
    rw [htele, hF0] at hsum1
    linarith
  -- Piece 3: `∑ t ∈ initTs, wVal t * S_{t+1} * x_t ≤ 1 / 4`.
  have hpiece3 :
      ∑ t ∈ initTs, wVal t * survVal ℓ (t.1 + 1) *
        (∑ r ∈ Finset.univ.filter (fun r : Fin ℓ => r ≤ t),
          (mLayer r : ℝ) * (-Real.log (1 - (layerProb ℓ r : ℝ)))) ≤ 1 / 4 := by
    have hswap :
        ∑ t ∈ initTs, wVal t * survVal ℓ (t.1 + 1) *
          (∑ r ∈ Finset.univ.filter (fun r : Fin ℓ => r ≤ t),
            (mLayer r : ℝ) * (-Real.log (1 - (layerProb ℓ r : ℝ)))) =
        ∑ r ∈ initTs, (mLayer r : ℝ) * (-Real.log (1 - (layerProb ℓ r : ℝ))) *
          ∑ t ∈ initTs.filter (fun t => r ≤ t), wVal t * survVal ℓ (t.1 + 1) := by
      have h1 : ∀ t ∈ initTs,
          wVal t * survVal ℓ (t.1 + 1) *
            (∑ r ∈ Finset.univ.filter (fun r : Fin ℓ => r ≤ t),
              (mLayer r : ℝ) * (-Real.log (1 - (layerProb ℓ r : ℝ)))) =
          ∑ r ∈ initTs, if r ≤ t then
            wVal t * survVal ℓ (t.1 + 1) *
              ((mLayer r : ℝ) * (-Real.log (1 - (layerProb ℓ r : ℝ)))) else 0 := by
        intro t ht
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, initTs, Finset.mem_erase]
        constructor
        · intro hrle
          have htne : t ≠ lastT := Finset.ne_of_mem_erase ht
          have hrne : r ≠ lastT := by
            intro h; subst h
            have hle : ℓ - 1 ≤ t.1 := hrle
            have : t.1 = ℓ - 1 := by omega
            exact htne (Fin.ext this)
          exact ⟨⟨hrne, trivial⟩, hrle⟩
        · exact fun h => h.2
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hswap]
    have hr_bound (r : Fin ℓ) (hr : r ∈ initTs) :
        (mLayer r : ℝ) * (-Real.log (1 - (layerProb ℓ r : ℝ))) *
          ∑ t ∈ initTs.filter (fun t => r ≤ t), wVal t * survVal ℓ (t.1 + 1) ≤
        (mLayer r : ℝ) / (4 * (ℓ : ℝ)) := by
      have hr_lt : r.1 + 1 < ℓ := by
        have hne : r ≠ lastT := Finset.ne_of_mem_erase hr
        have : r.1 ≠ ℓ - 1 := fun h => hne (Fin.ext h)
        omega
      -- `wVal t * S_{t+1} ≤ (S_t^2 - S_{t+1}^2) / 2 = 1 / (2 ℓ)`.
      have hwS (t : Fin ℓ) : wVal t * survVal ℓ (t.1 + 1) ≤ 1 / (2 * (ℓ : ℝ)) := by
        have hle : survVal ℓ (t.1 + 1) ≤ survVal ℓ t.1 := survVal_antitone (Nat.le_succ _)
        have hsq : survVal ℓ t.1 ^ 2 - survVal ℓ (t.1 + 1) ^ 2 = 1 / (ℓ : ℝ) := by
          rw [survVal_sq t.2.le, survVal_sq t.2]; push_cast; field_simp; ring
        dsimp only [wVal]
        have h1 : 2 * ((survVal ℓ t.1 - survVal ℓ (t.1 + 1)) * survVal ℓ (t.1 + 1)) ≤
            survVal ℓ t.1 ^ 2 - survVal ℓ (t.1 + 1) ^ 2 := by nlinarith
        have hdiv : (1 / (ℓ : ℝ)) / 2 = 1 / (2 * (ℓ : ℝ)) := by ring
        linarith
      have hcard_t : (initTs.filter fun t => r ≤ t).card ≤ ℓ - 1 - r.1 := by
        have hinj : (initTs.filter fun t => r ≤ t).card ≤
            (Finset.Ico r.1 (ℓ - 1)).card := by
          refine Finset.card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ h => Fin.ext h)
          intro t ht
          simp only [Finset.mem_coe, Finset.mem_filter, initTs, Finset.mem_erase,
            Finset.mem_univ, and_true] at ht
          have hne : t.1 ≠ ℓ - 1 := fun h => ht.1 (Fin.ext h)
          exact Finset.mem_Ico.mpr ⟨ht.2, by omega⟩
        simpa [Nat.card_Ico] using hinj
      have hsum_t :
          ∑ t ∈ initTs.filter (fun t => r ≤ t), wVal t * survVal ℓ (t.1 + 1) ≤
            ((ℓ - 1 - r.1 : ℕ) : ℝ) / (2 * (ℓ : ℝ)) := by
        calc
          ∑ t ∈ initTs.filter (fun t => r ≤ t), wVal t * survVal ℓ (t.1 + 1)
            ≤ ∑ _t ∈ initTs.filter (fun t => r ≤ t), (1 / (2 * (ℓ : ℝ))) :=
              Finset.sum_le_sum fun t _ => hwS t
          _ = ((initTs.filter fun t => r ≤ t).card : ℝ) * (1 / (2 * (ℓ : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((ℓ - 1 - r.1 : ℕ) : ℝ) / (2 * (ℓ : ℝ)) := by
              rw [one_div, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_t) (by positivity)
      -- `-log(1 - p_r) = (1/2) log((ℓ - r) / (ℓ - 1 - r)) ≤ 1 / (2 * (ℓ - 1 - r))`.
      have hlog_ub : -Real.log (1 - (layerProb ℓ r : ℝ)) ≤
          1 / (2 * ((ℓ - 1 - r.1 : ℕ) : ℝ)) := by
        have hd_pos : (0 : ℝ) < (ℓ - 1 - r.1 : ℕ) := by exact_mod_cast (by omega : 0 < ℓ - 1 - r.1)
        have hn_pos : (0 : ℝ) < (ℓ - r.1 : ℕ) := by exact_mod_cast (by omega : 0 < ℓ - r.1)
        have hratio : 1 - (layerProb ℓ r : ℝ) =
            Real.sqrt (((ℓ - 1 - r.1 : ℕ) : ℝ) / ((ℓ - r.1 : ℕ) : ℝ)) := by
          rw [one_sub_layerProb, survVal, survVal, ← Real.sqrt_div (by
            have : ((r.1 + 1 : ℕ) : ℝ) / (ℓ : ℝ) ≤ 1 :=
              (div_le_one hℓ_pos).mpr (by exact_mod_cast hr_lt.le)
            linarith)]
          congr 1
          rw [Nat.cast_sub (by omega : r.1 ≤ ℓ - 1),
            Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_sub r.2.le]
          push_cast; field_simp; ring
        have hneg : -Real.log (1 - (layerProb ℓ r : ℝ)) =
            (1 / 2) * Real.log (((ℓ - r.1 : ℕ) : ℝ) / ((ℓ - 1 - r.1 : ℕ) : ℝ)) := by
          rw [hratio, Real.log_sqrt (by positivity), Real.log_div hd_pos.ne' hn_pos.ne',
            Real.log_div hn_pos.ne' hd_pos.ne']
          ring
        rw [hneg]
        have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hd_pos)
        have hsub : ((ℓ - r.1 : ℕ) : ℝ) / ((ℓ - 1 - r.1 : ℕ) : ℝ) - 1 =
            1 / ((ℓ - 1 - r.1 : ℕ) : ℝ) := by
          have hcast : ((ℓ - r.1 : ℕ) : ℝ) = ((ℓ - 1 - r.1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show ℓ - r.1 = (ℓ - 1 - r.1) + 1 by omega)
          rw [hcast]; field_simp; ring
        rw [hsub] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hhalf : (1 / 2 : ℝ) * (1 / ((ℓ - 1 - r.1 : ℕ) : ℝ)) =
            1 / (2 * ((ℓ - 1 - r.1 : ℕ) : ℝ)) := by ring
        linarith
      have hlog_nn : 0 ≤ -Real.log (1 - (layerProb ℓ r : ℝ)) := by
        rw [one_sub_layerProb]
        have hpos : 0 < survVal ℓ (r.1 + 1) / survVal ℓ r.1 :=
          div_pos (survVal_pos hr_lt) (survVal_pos r.2)
        have hle1 : survVal ℓ (r.1 + 1) / survVal ℓ r.1 ≤ 1 :=
          (div_le_one (survVal_pos r.2)).mpr (survVal_antitone (Nat.le_succ _))
        exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)
      have hsum_nn : 0 ≤ ∑ t ∈ initTs.filter (fun t => r ≤ t), wVal t * survVal ℓ (t.1 + 1) :=
        Finset.sum_nonneg fun t _ => mul_nonneg (hw_nonneg t) (Real.sqrt_nonneg _)
      have hd_ne : ((ℓ - 1 - r.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ - 1 - r.1 ≠ 0)
      have hprod_le :
          (-Real.log (1 - (layerProb ℓ r : ℝ))) *
            (∑ t ∈ initTs.filter (fun t => r ≤ t), wVal t * survVal ℓ (t.1 + 1)) ≤
          1 / (4 * (ℓ : ℝ)) := by
        calc
          _ ≤ (1 / (2 * ((ℓ - 1 - r.1 : ℕ) : ℝ))) *
                (((ℓ - 1 - r.1 : ℕ) : ℝ) / (2 * (ℓ : ℝ))) :=
            mul_le_mul hlog_ub hsum_t hsum_nn (by positivity)
          _ = 1 / (4 * (ℓ : ℝ)) := by field_simp; ring
      rw [mul_assoc]
      calc
        (mLayer r : ℝ) * ((-Real.log (1 - (layerProb ℓ r : ℝ))) *
            ∑ t ∈ initTs.filter (fun t => r ≤ t), wVal t * survVal ℓ (t.1 + 1))
          ≤ (mLayer r : ℝ) * (1 / (4 * (ℓ : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
        _ = (mLayer r : ℝ) / (4 * (ℓ : ℝ)) := by ring
    calc
      ∑ r ∈ initTs, (mLayer r : ℝ) * (-Real.log (1 - (layerProb ℓ r : ℝ))) *
          ∑ t ∈ initTs.filter (fun t => r ≤ t), wVal t * survVal ℓ (t.1 + 1)
        ≤ ∑ r ∈ initTs, (mLayer r : ℝ) / (4 * (ℓ : ℝ)) := Finset.sum_le_sum hr_bound
      _ = (∑ r ∈ initTs, (mLayer r : ℝ)) / (4 * (ℓ : ℝ)) := (Finset.sum_div ..).symm
      _ ≤ (∑ r : Fin ℓ, (mLayer r : ℝ)) / (4 * (ℓ : ℝ)) := by
          gcongr
          exact Finset.erase_subset _ _
      _ ≤ (ℓ : ℝ) / (4 * (ℓ : ℝ)) := by
          gcongr; exact_mod_cast hsum_m
      _ = 1 / 4 := by field_simp
  -- Combine `hcov_split`, `hterm_eq`, `htan`, and the 3 pieces!
  rw [hcov_split, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastT)]
  have hlast_le :
      ∑ u ∈ eventE lastT ∩ Ucov, (covMeasure n ℓ u).toReal ≤
        wVal lastT * (1 - survVal ℓ (lastT.1 + 1)) := by
    have hS_last : survVal ℓ (lastT.1 + 1) = 0 := by
      have hsub : lastT.1 + 1 = ℓ := Nat.sub_add_cancel hℓ0
      rw [hsub, survVal_self hℓ0]
    rw [hS_last, sub_zero, mul_one, ← hE_mass lastT]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ =>
      ENNReal.toReal_nonneg
  have hinit_le :
      ∑ t ∈ initTs, ∑ u ∈ eventE t ∩ Ucov, (covMeasure n ℓ u).toReal ≤
        ∑ t ∈ initTs, wVal t * (1 - survVal ℓ (t.1 + 1)) +
        ∑ t ∈ initTs, wVal t * (survVal ℓ (t.1 + 1) * Real.log (survVal ℓ (t.1 + 1))) +
        ∑ t ∈ initTs, wVal t * survVal ℓ (t.1 + 1) *
          (∑ r ∈ Finset.univ.filter (fun r : Fin ℓ => r ≤ t),
            (mLayer r : ℝ) * (-Real.log (1 - (layerProb ℓ r : ℝ)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [hterm_eq t]
    exact htan t ht
  have hpiece1_split :
      wVal lastT * (1 - survVal ℓ (lastT.1 + 1)) +
        ∑ t ∈ initTs, wVal t * (1 - survVal ℓ (t.1 + 1)) =
      ∑ t : Fin ℓ, wVal t * (1 - survVal ℓ (t.1 + 1)) :=
    Finset.add_sum_erase Finset.univ (fun t => wVal t * (1 - survVal ℓ (t.1 + 1)))
      (Finset.mem_univ lastT)
  have hfinal_alg :
      1 / 2 + 1 / (2 * Real.sqrt ℓ) + (-(1 / 4 : ℝ) + (1 + 2 * Real.log ℓ) / (2 * Real.sqrt ℓ)) +
        1 / 4 ≤ 1 / 2 + (2 + Real.log ℓ) / Real.sqrt ℓ := by
    have hrew :
        1 / 2 + 1 / (2 * Real.sqrt ℓ) + (-(1 / 4 : ℝ) + (1 + 2 * Real.log ℓ) / (2 * Real.sqrt ℓ)) +
          1 / 4 = 1 / 2 + (1 + Real.log ℓ) / Real.sqrt ℓ := by
      have hs : Real.sqrt ℓ ≠ 0 := (Real.sqrt_pos.mpr hℓ_pos).ne'
      field_simp; ring
    rw [hrew]
    have : (1 + Real.log ℓ) / Real.sqrt ℓ ≤ (2 + Real.log ℓ) / Real.sqrt ℓ :=
      div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith
  linarith

/-- Explicit threshold: for `ε > 0` and `ℓ ≥ max 2 ⌈(12 / ε)^4⌉`, `(2 + log ℓ) / √ℓ ≤ ε / 2`. -/
theorem submod_gap_le_half_eps {ε : ℝ} (hε : 0 < ε) {ℓ : ℕ}
    (hℓ : max 2 (Nat.ceil ((12 / ε) ^ 4)) ≤ ℓ) :
    (2 + Real.log ℓ) / Real.sqrt ℓ ≤ ε / 2 := by
  have hℓ2 : 2 ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ_ceil : ((12 / ε) ^ 4 : ℝ) ≤ ℓ :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hℓ)
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  let u : ℝ := Real.sqrt (Real.sqrt ℓ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hℓ_pos)
  have hu_ge1 : 1 ≤ u := by
    rw [show (1 : ℝ) = Real.sqrt (Real.sqrt 1) by simp]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ ℓ)))
  have hu2 : u ^ 2 = Real.sqrt ℓ := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = (ℓ : ℝ) := by
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = Real.sqrt ℓ ^ 2 := by rw [hu2]
      _ = (ℓ : ℝ) := Real.sq_sqrt hℓ_pos.le
  have hu_ge : 12 / ε ≤ u := by
    by_contra hlt
    push Not at hlt
    have h1 : u ^ 4 < (12 / ε) ^ 4 := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num)
    linarith
  have hlog_le : Real.log ℓ ≤ 4 * u := by
    rw [← hu4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hu_pos
    push_cast; linarith
  calc
    (2 + Real.log ℓ) / Real.sqrt ℓ
      ≤ (6 * u) / u ^ 2 := by
        rw [← hu2]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg u)
    _ = 6 / u := by field_simp
    _ ≤ 6 / (12 / ε) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hu_ge
    _ = ε / 2 := by field_simp; ring


end Papers.arxiv_2404_07026
