module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.Model
public import Papers.arxiv_2405_06123.KolmogorovKernel
public import Papers.arxiv_2405_06123.CanonicalProcess
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bivariate Probability Generating Function and Transport PDE (`arXiv:2405.06123v1`)

This module formalizes Section 3.1 of Di Crescenzo and Paraggio (`arXiv:2405.06123v1`) under
standard Lean axioms:

1. **PGF Series Representations & Initial Condition**:
   Double-sum representation `\label{prob-genfun}` of `bivariatePGF` over `reachableStateSpace j`,
   initial condition `G_j(z₁, z₂, 0) = z₁^j`, normalization `G_j(1, 1, t) = 1`, and reduction
   to the 1D spreader generating function at `z₂ = 1`.
2. **Term-by-Term Differentiation & Transport PDE (`\label{PDE-G}`, `\label{PDE-G-X}`)**:
   Uniform polynomial moment decay derived from `uniform_moment_bound_stateProb`, partial
   derivatives with respect to `z₁`, `z₂`, and `t` on `[-1, 1] × [-1, 1] × [0, ∞)`, Proposition
   `\label{PDE-G}`, and Remark `\label{PDE-G-X}`.

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 3 (`\label{Section3}`):
  - Eq. `\label{prob-genfun}`: `bivariatePGF_eq_tsum`, `bivariatePGF_eq_tsum_tsum_reachable`.
  - Proposition `\label{PDE-G}`: `bivariatePGF_zero_time`, `hasDerivWithinAt_bivariatePGF_pde`,
    `hasDerivAt_bivariatePGF_pde`.
  - Remark `\label{PDE-G-X}`: `hasDerivWithinAt_bivariatePGF_pde_z2_one`,
    `hasDerivAt_bivariatePGF_pde_z2_one`.

## Formalization notes

None in Section 3.
-/

public section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2405_06123

section DecayAndSeriesDeriv

private lemma summable_inv_cube_prod :
    Summable (fun p : ℕ × ℕ ↦ (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by
  let e : (Σ m : ℕ, {p : ℕ × ℕ // p.1 + p.2 = m}) ≃ ℕ × ℕ :=
    Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 + p.2)
  rw [← e.summable_iff]
  have hfiber : ∀ m : ℕ,
      Summable (fun q : {p : ℕ × ℕ // p.1 + p.2 = m} ↦
        (((q.1.1 + q.1.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) := fun m ↦ by
    have : Finite {p : ℕ × ℕ // p.1 + p.2 = m} := by
      refine Finite.of_injective (fun q ↦ (⟨q.1.1, by omega⟩ : Fin (m + 1))) ?_
      intro q₁ q₂ hq
      have h1 : q₁.1.1 = q₂.1.1 := congrArg Fin.val hq
      exact Subtype.ext (Prod.ext h1 (by have := q₁.2; have := q₂.2; omega))
    exact Summable.of_finite
  refine (summable_sigma_of_nonneg
    (fun _ ↦ inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))).mpr ⟨hfiber, ?_⟩
  have hsum_fiber : ∀ m : ℕ,
      (∑' q : {p : ℕ × ℕ // p.1 + p.2 = m}, (((q.1.1 + q.1.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) =
        (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun m ↦ by
    have hconst : ∀ q : {p : ℕ × ℕ // p.1 + p.2 = m},
        (((q.1.1 + q.1.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ = (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹ := fun q ↦ by
      rw [q.2]
    let eFin : Fin (m + 1) ≃ {p : ℕ × ℕ // p.1 + p.2 = m} :=
      ⟨fun i ↦ ⟨(i.1, m - i.1), by omega⟩, fun q ↦ ⟨q.1.1, by omega⟩,
        fun i ↦ Fin.ext rfl,
        fun q ↦ Subtype.ext (Prod.ext rfl (by have hq := q.2; dsimp only at *; omega))⟩
    rw [← eFin.tsum_eq]
    simp_rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp
  simp_rw [show ∀ x (y : {p : ℕ × ℕ // p.1 + p.2 = x}), e ⟨x, y⟩ = y.1 from fun _ _ ↦ rfl,
    hsum_fiber]
  have h2 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  exact (summable_nat_add_iff 1).mpr h2

private lemma pow_mul_stateProb_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (r : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ p : ℕ × ℕ,
      ((p.1 + p.2 : ℕ) : ℝ) ^ r * stateProb P X Y t p.1 p.2 ≤ C := by
  obtain ⟨C, hC, hmom⟩ := uniform_moment_bound_stateProb P X Y hlam hmu hlam_nn hmu_nn j r hT
  refine ⟨C, hC, fun t ht p ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hmom t ht
  have hterm : ((p.1 + p.2 : ℕ) : ℝ) ^ r * stateProb P X Y t p.1 p.2 ≤
      ∑' q : ℕ × ℕ, ((q.1 + q.2 : ℕ) : ℝ) ^ r * stateProb P X Y t q.1 q.2 :=
    hsum.le_tsum p fun q _ ↦
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) r) (stateProb_nonneg P X Y t q.1 q.2)
  exact hterm.trans hle

private lemma hasDerivWithinAt_tsum_Icc {α : Type*} {a b : ℝ}
    {g g' : α → ℝ → ℝ} {u : α → ℝ} (hu : Summable u)
    (hg : ∀ i x, x ∈ Set.Icc a b → HasDerivWithinAt (g i) (g' i x) (Set.Icc a b) x)
    (hg' : ∀ i x, x ∈ Set.Icc a b → ‖g' i x‖ ≤ u i)
    (hsum : ∀ x ∈ Set.Icc a b, Summable (fun i ↦ g i x))
    {y : ℝ} (hy : y ∈ Set.Icc a b) :
    HasDerivWithinAt (fun x ↦ ∑' i, g i x) (∑' i, g' i y) (Set.Icc a b) y := by
  classical
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ (norm_nonneg (g' i y)).trans (hg' i y hy)
  have hsum_g' : Summable (fun i ↦ g' i y) :=
    Summable.of_norm_bounded hu fun i ↦ hg' i y hy
  have hF_rem : ∀ ε > 0, ∃ F₀ : Finset α, ∑' i : ↑(F₀ : Set α)ᶜ, u i.1 < ε / 8 := fun ε hε ↦ by
    have hball :=
      Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hu.hasSum (ε / 8) (by positivity))
    obtain ⟨F₁, hF₁⟩ := hball
    refine ⟨F₁, ?_⟩
    have hval : (∑' i : ↑(F₁ : Set α)ᶜ, u i.1) = (∑' i, u i) - ∑ i ∈ F₁, u i := by
      have h1 := hu.sum_add_tsum_compl (s := F₁)
      linarith
    have hdist := hF₁ F₁ le_rfl
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hu.sum_le_tsum F₁ fun i _ ↦ hu_nn i))] at hdist
    linarith
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨F₀, hF₀⟩ := hF_rem ε hε
  have hfin_deriv : HasDerivWithinAt (fun x ↦ ∑ i ∈ F₀, g i x) (∑ i ∈ F₀, g' i y)
      (Set.Icc a b) y :=
    HasDerivWithinAt.fun_sum fun i _ ↦ hg i y hy
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds] at hfin_deriv
  obtain ⟨δ, hδ, hfin_ball⟩ := hfin_deriv (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun x hx hxy ↦ ?_⟩
  by_cases hxy0 : x = y
  · subst hxy0; simpa using hε
  have hxy_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy0)
  have hfin_bound :
      |((∑ i ∈ F₀, g i x) - (∑ i ∈ F₀, g i y)) - (x - y) * (∑ i ∈ F₀, g' i y)| <
        (ε / 2) * |x - y| := by
    have hb := hfin_ball hx hxy
    rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_abs, abs_abs, smul_eq_mul, inv_mul_lt_iff₀ hxy_pos] at hb
    linarith
  have hmvt : ∀ i, |g i x - g i y - (x - y) * g' i y| ≤ (2 * u i) * |x - y| := fun i ↦ by
    have hdiff := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ hg i z hz) (fun z hz ↦ hg' i z hz) hy hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hdiff
    calc |g i x - g i y - (x - y) * g' i y|
        ≤ |g i x - g i y| + |(x - y) * g' i y| := abs_sub _ _
      _ ≤ u i * |x - y| + |x - y| * u i := by
          gcongr
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hg' i y hy) (abs_nonneg _)
      _ = (2 * u i) * |x - y| := by ring
  have hrem_x := (hsum x hx).sum_add_tsum_compl (s := F₀)
  have hrem_y := (hsum y hy).sum_add_tsum_compl (s := F₀)
  have hrem_g' := hsum_g'.sum_add_tsum_compl (s := F₀)
  have hsx : Summable (fun i : ↑(F₀ : Set α)ᶜ ↦ g i.1 x) := (hsum x hx).subtype _
  have hsy : Summable (fun i : ↑(F₀ : Set α)ᶜ ↦ g i.1 y) := (hsum y hy).subtype _
  have hsg' : Summable (fun i : ↑(F₀ : Set α)ᶜ ↦ (x - y) * g' i.1 y) :=
    (hsum_g'.subtype _).mul_left (x - y)
  have hrem_diff :
      ((∑' i, g i x) - (∑' i, g i y)) - (x - y) * (∑' i, g' i y) =
        (((∑ i ∈ F₀, g i x) - (∑ i ∈ F₀, g i y)) - (x - y) * (∑ i ∈ F₀, g' i y)) +
          ∑' i : ↑(F₀ : Set α)ᶜ, (g i.1 x - g i.1 y - (x - y) * g' i.1 y) := by
    have hsplit :
        (∑' i : ↑(F₀ : Set α)ᶜ, (g i.1 x - g i.1 y - (x - y) * g' i.1 y)) =
          (∑' i : ↑(F₀ : Set α)ᶜ, g i.1 x) - (∑' i : ↑(F₀ : Set α)ᶜ, g i.1 y) -
            (x - y) * (∑' i : ↑(F₀ : Set α)ᶜ, g' i.1 y) := by
      rw [(hsx.sub hsy).tsum_sub hsg', hsx.tsum_sub hsy, tsum_mul_left]
    rw [hsplit, ← hrem_x, ← hrem_y, ← hrem_g']
    ring
  have hrem_bound :
      |∑' i : ↑(F₀ : Set α)ᶜ, (g i.1 x - g i.1 y - (x - y) * g' i.1 y)| ≤
        (ε / 4) * |x - y| := by
    have hsum_maj : Summable (fun i : ↑(F₀ : Set α)ᶜ ↦ (2 * u i.1) * |x - y|) :=
      ((hu.subtype _).mul_left 2).mul_right |x - y|
    have hsum_abs :
        Summable (fun i : ↑(F₀ : Set α)ᶜ ↦ |g i.1 x - g i.1 y - (x - y) * g' i.1 y|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ hmvt i.1) hsum_maj
    have hnorm :
        Summable (fun i : ↑(F₀ : Set α)ᶜ ↦ ‖g i.1 x - g i.1 y - (x - y) * g' i.1 y‖) :=
      hsum_abs.congr fun i ↦ (Real.norm_eq_abs _).symm
    have hle_norm :
        ‖∑' i : ↑(F₀ : Set α)ᶜ, (g i.1 x - g i.1 y - (x - y) * g' i.1 y)‖ ≤
          ∑' i : ↑(F₀ : Set α)ᶜ, ‖g i.1 x - g i.1 y - (x - y) * g' i.1 y‖ :=
      norm_tsum_le_tsum_norm hnorm
    simp only [Real.norm_eq_abs] at hle_norm
    calc |∑' i : ↑(F₀ : Set α)ᶜ, (g i.1 x - g i.1 y - (x - y) * g' i.1 y)|
        ≤ ∑' i : ↑(F₀ : Set α)ᶜ, |g i.1 x - g i.1 y - (x - y) * g' i.1 y| := hle_norm
      _ ≤ ∑' i : ↑(F₀ : Set α)ᶜ, (2 * u i.1) * |x - y| :=
          hsum_abs.tsum_le_tsum (fun i ↦ hmvt i.1) hsum_maj
      _ = (2 * ∑' i : ↑(F₀ : Set α)ᶜ, u i.1) * |x - y| := by
          rw [tsum_mul_right, tsum_mul_left]
      _ ≤ (ε / 4) * |x - y| :=
          mul_le_mul_of_nonneg_right (by linarith [hF₀]) (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_abs, abs_abs, smul_eq_mul, inv_mul_lt_iff₀ hxy_pos]
  calc |((∑' i, g i x) - (∑' i, g i y)) - (x - y) * (∑' i, g' i y)|
      ≤ |((∑ i ∈ F₀, g i x) - (∑ i ∈ F₀, g i y)) - (x - y) * (∑ i ∈ F₀, g' i y)| +
          |∑' i : ↑(F₀ : Set α)ᶜ, (g i.1 x - g i.1 y - (x - y) * g' i.1 y)| := by
        rw [hrem_diff]; exact abs_add_le _ _
    _ < (ε / 2) * |x - y| + (ε / 4) * |x - y| :=
        add_lt_add_of_lt_of_le hfin_bound hrem_bound
    _ < |x - y| * ε := by nlinarith

private lemma stateProb_mul_dom {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (d : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ p : ℕ × ℕ,
      ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d * stateProb P X Y t p.1 p.2 ≤
        M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
  obtain ⟨C, _, hbd⟩ := pow_mul_stateProb_le P X Y hlam hmu hlam_nn hmu_nn j (d + 3) hT
  let M : ℝ := max (C * 2 ^ (d + 3)) ((2 : ℝ) ^ (d + 3))
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_right _ _)
  refine ⟨M, hM, fun t ht p ↦ ?_⟩
  have hpos : (0 : ℝ) < ((p.1 + p.2 + 1 : ℕ) : ℝ) := by positivity
  rw [le_mul_inv_iff₀ (pow_pos hpos 3)]
  have hmul : ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d * stateProb P X Y t p.1 p.2 *
      ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3 =
      ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (d + 3) * stateProb P X Y t p.1 p.2 := by
    rw [pow_add]; ring
  rw [hmul]
  rcases Nat.eq_zero_or_pos (p.1 + p.2) with h0 | hpos_nat
  · have hp0 : p.1 + p.2 + 1 = 1 := by omega
    rw [hp0]; simp only [Nat.cast_one, one_pow, one_mul]
    have hsp1 : stateProb P X Y t p.1 p.2 ≤ 1 := by
      rw [stateProb_def]; exact measureReal_le_one
    exact hsp1.trans (le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (le_max_right _ _))
  · have hle : p.1 + p.2 + 1 ≤ 2 * (p.1 + p.2) := by omega
    have hcast : ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ 2 * ((p.1 + p.2 : ℕ) : ℝ) := by exact_mod_cast hle
    calc ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ (d + 3) * stateProb P X Y t p.1 p.2
        ≤ (2 * ((p.1 + p.2 : ℕ) : ℝ)) ^ (d + 3) * stateProb P X Y t p.1 p.2 := by
          gcongr; exact stateProb_nonneg P X Y t p.1 p.2
      _ = 2 ^ (d + 3) * (((p.1 + p.2 : ℕ) : ℝ) ^ (d + 3) * stateProb P X Y t p.1 p.2) := by
          rw [mul_pow]; ring
      _ ≤ 2 ^ (d + 3) * C := by gcongr; exact hbd t ht p
      _ = C * 2 ^ (d + 3) := mul_comm _ _
      _ ≤ M := le_max_left _ _

private lemma stateProb_mul_pow_le_add_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : ℝ → Ω → ℕ)
    (t : ℝ) (p : ℕ × ℕ) (c : ℕ) (hc : c ≤ p.1 + p.2 + 1) {a b : ℝ} (ha : |a| ≤ 1)
    (hb : |b| ≤ 1) (i k : ℕ) :
    stateProb P X Y t p.1 p.2 * ((c : ℝ) * |a| ^ i) * |b| ^ k ≤
      ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 1 * stateProb P X Y t p.1 p.2 := by
  have h1 : |a| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg _) ha
  have h2 : |b| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hb
  have hc_le : (c : ℝ) ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) := by exact_mod_cast hc
  have hprod : ((c : ℝ) * |a| ^ i) * |b| ^ k ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) := by
    have hca : (c : ℝ) * |a| ^ i ≤ (c : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg c)
    have hcb : (c : ℝ) * |a| ^ i * |b| ^ k ≤ ((c : ℝ) * 1) * 1 :=
      mul_le_mul hca h2 (pow_nonneg (abs_nonneg _) k) (by positivity)
    linarith
  rw [pow_one, mul_assoc, mul_comm ((p.1 + p.2 + 1 : ℕ) : ℝ)]
  exact mul_le_mul_of_nonneg_left hprod (stateProb_nonneg P X Y t p.1 p.2)

end DecayAndSeriesDeriv

section PGFSeriesAndProperties

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Series representation of `bivariatePGF` over `ℕ × ℕ` (`\label{prob-genfun}`). -/
theorem bivariatePGF_eq_tsum (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {z₁ z₂ t : ℝ} (ht : 0 ≤ t) (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    bivariatePGF P X Y z₁ z₂ t =
      ∑' p : ℕ × ℕ, stateProb P X Y t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2 := by
  have hX := IsTwoDimBirthDeathProcess.measurable_X (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht
  have hY := IsTwoDimBirthDeathProcess.measurable_Y (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht
  rw [bivariatePGF_def]
  have hsum := ProbabilityTheory.hasSum_jointPgf_prod (μ := P)
    hX.aemeasurable hY.aemeasurable hz₁ hz₂
  simpa only [stateProb_def] using hsum.tsum_eq.symm

/-- Iterated sum representation of `bivariatePGF` over `n : ℕ` and `k ≥ max(0, j - n)`
(`\label{prob-genfun}`). -/
theorem bivariatePGF_eq_tsum_tsum_reachable (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ} (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {z₁ z₂ t : ℝ} (ht : 0 ≤ t) (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    bivariatePGF P X Y z₁ z₂ t =
      ∑' n : ℕ, ∑' k : ℕ,
        if j ≤ n + k then stateProb P X Y t n k * z₁ ^ n * z₂ ^ k else 0 := by
  have hX := IsTwoDimBirthDeathProcess.measurable_X (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht
  have hY := IsTwoDimBirthDeathProcess.measurable_Y (P := P) (X := X) (Y := Y)
    (lam := lam) (mu := mu) (j := j) t ht
  rw [bivariatePGF_def, ProbabilityTheory.jointPgf_eq_tsum_tsum (μ := P)
    hX.aemeasurable hY.aemeasurable hz₁ hz₂]
  refine tsum_congr fun n ↦ tsum_congr fun k ↦ ?_
  split_ifs with hjk
  · rw [← stateProb_def]
  · rw [← stateProb_def, stateProb_eq_zero_of_lt lam mu j ht (by omega)]
    simp

/-- Initial condition `G_j(z₁, z₂, 0) = z₁^j` (`\label{PDE-G}`). -/
theorem bivariatePGF_zero_time (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j] (z₁ z₂ : ℝ) :
    bivariatePGF P X Y z₁ z₂ 0 = z₁ ^ j := by
  rw [bivariatePGF_def, ProbabilityTheory.jointPgf_def]
  have hcongr : (fun ω ↦ z₁ ^ X 0 ω * z₂ ^ Y 0 ω) =ᵐ[P] fun _ ↦ z₁ ^ j := by
    filter_upwards [IsTwoDimBirthDeathProcess.init_X (P := P) (X := X) (Y := Y)
        (lam := lam) (mu := mu) (j := j),
      IsTwoDimBirthDeathProcess.init_Y (P := P) (X := X) (Y := Y)
        (lam := lam) (mu := mu) (j := j)] with ω hX hY
    simp [hX, hY]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

/-- Normalization `G_j(1, 1, t) = 1`. -/
@[simp]
theorem bivariatePGF_one_one (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    (t : ℝ) : bivariatePGF P X Y 1 1 t = 1 := by
  rw [bivariatePGF_def, ProbabilityTheory.jointPgf_one_one_of_isProbabilityMeasure]

/-- Specialization `G_j(z₁, 1, t)` equals the 1D spreader generating function `pgf (X t) P z₁`
(`\label{PDE-G-X}`). -/
theorem bivariatePGF_one_right (P : Measure Ω) (X Y : ℝ → Ω → ℕ) (z₁ t : ℝ) :
    bivariatePGF P X Y z₁ 1 t = TauCeti.Probability.pgf (X t) P z₁ := by
  rw [bivariatePGF_def, ProbabilityTheory.jointPgf_one_right]

end PGFSeriesAndProperties

section PartialDerivativesAndPDE

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Summability of `((n + k + 1)^d) * stateProb P X Y t n k` for every `d : ℕ` and `t ≥ 0`. -/
theorem summable_stateProb_mul_pow_add {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → ℕ} {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun p : ℕ × ℕ ↦ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ d * stateProb P X Y t p.1 p.2) := by
  obtain ⟨M, _, hM⟩ := stateProb_mul_dom P X Y hlam hmu hlam_nn hmu_nn j d ht
  refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) d)
    (stateProb_nonneg P X Y t p.1 p.2)) (fun p ↦ hM t ⟨ht, le_rfl⟩ p)
    (summable_inv_cube_prod.mul_left M)

/-- Summability of the termwise `z₁`-derivative series of `bivariatePGF` on `[-1, 1] × [-1, 1]`. -/
theorem summable_deriv_z1_term (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) {z₁ z₂ : ℝ} (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    Summable (fun p : ℕ × ℕ ↦
      stateProb P X Y t p.1 p.2 * ((p.1 : ℝ) * z₁ ^ (p.1 - 1)) * z₂ ^ p.2) := by
  have hdom := summable_stateProb_mul_pow_add (P := P) (X := X) (Y := Y)
    hlam hmu hlam_nn hmu_nn j 1 ht
  refine Summable.of_norm_bounded hdom fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (stateProb_nonneg P X Y t p.1 p.2),
    Nat.abs_cast p.1, abs_pow, abs_pow]
  exact stateProb_mul_pow_le_add_one P X Y t p p.1 (by omega) hz₁ hz₂ (p.1 - 1) p.2

/-- Summability of the termwise `z₂`-derivative series of `bivariatePGF` on `[-1, 1] × [-1, 1]`. -/
theorem summable_deriv_z2_term (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {lam mu : ℝ → ℝ} (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) {z₁ z₂ : ℝ} (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    Summable (fun p : ℕ × ℕ ↦
      stateProb P X Y t p.1 p.2 * z₁ ^ p.1 * ((p.2 : ℝ) * z₂ ^ (p.2 - 1))) := by
  have hdom := summable_stateProb_mul_pow_add (P := P) (X := X) (Y := Y)
    hlam hmu hlam_nn hmu_nn j 1 ht
  refine Summable.of_norm_bounded hdom fun p ↦ ?_
  simp only [Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (stateProb_nonneg P X Y t p.1 p.2),
    Nat.abs_cast p.2]
  have heq : stateProb P X Y t p.1 p.2 * |z₁| ^ p.1 * ((p.2 : ℝ) * |z₂| ^ (p.2 - 1)) =
      stateProb P X Y t p.1 p.2 * ((p.2 : ℝ) * |z₂| ^ (p.2 - 1)) * |z₁| ^ p.1 := by ring
  rw [heq]
  exact stateProb_mul_pow_le_add_one P X Y t p p.2 (by omega) hz₂ hz₁ (p.2 - 1) p.1

/-- Within-`[-1, 1]` derivative of `z₁ ↦ bivariatePGF P X Y z₁ z₂ t` at every `z₁, z₂ ∈ [-1, 1]`. -/
theorem hasDerivWithinAt_bivariatePGF_z1 (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1)
    (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun u ↦ bivariatePGF P X Y u z₂ t)
      (∑' p : ℕ × ℕ, stateProb P X Y t p.1 p.2 * ((p.1 : ℝ) * z₁ ^ (p.1 - 1)) * z₂ ^ p.2)
      (Set.Icc (-1) 1) z₁ := by
  have hz₂' : |z₂| ≤ 1 := abs_le.mpr hz₂
  obtain ⟨M, _, hdom⟩ := stateProb_mul_dom P X Y hlam hmu hlam_nn hmu_nn j 1 ht
  have hd_term : ∀ p : ℕ × ℕ, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun x ↦ stateProb P X Y t p.1 p.2 * x ^ p.1 * z₂ ^ p.2)
        (stateProb P X Y t p.1 p.2 * ((p.1 : ℝ) * u ^ (p.1 - 1)) * z₂ ^ p.2)
        (Set.Icc (-1) 1) u := fun p u _ ↦ by
    have hp := (hasDerivAt_pow p.1 u).hasDerivWithinAt (s := Set.Icc (-1) 1)
    exact ((hp.const_mul _).mul_const _).congr_deriv (by ring)
  have hbd_term : ∀ p : ℕ × ℕ, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      ‖stateProb P X Y t p.1 p.2 * ((p.1 : ℝ) * u ^ (p.1 - 1)) * z₂ ^ p.2‖ ≤
        M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := fun p u hu ↦ by
    have hu' : |u| ≤ 1 := abs_le.mpr hu
    simp only [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (stateProb_nonneg P X Y t p.1 p.2),
      Nat.abs_cast p.1]
    exact (stateProb_mul_pow_le_add_one P X Y t p p.1 (by omega) hu' hz₂' (p.1 - 1) p.2).trans
      (hdom t ⟨ht, le_rfl⟩ p)
  have hsum_term : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      Summable (fun p : ℕ × ℕ ↦ stateProb P X Y t p.1 p.2 * u ^ p.1 * z₂ ^ p.2) := fun u hu ↦ by
    have hX := IsTwoDimBirthDeathProcess.measurable_X (P := P) (X := X) (Y := Y)
      (lam := lam) (mu := mu) (j := j) t ht
    have hY := IsTwoDimBirthDeathProcess.measurable_Y (P := P) (X := X) (Y := Y)
      (lam := lam) (mu := mu) (j := j) t ht
    have h := (ProbabilityTheory.hasSum_jointPgf_prod (μ := P) hX.aemeasurable hY.aemeasurable
      (abs_le.mpr hu) hz₂').summable
    simpa only [stateProb_def] using h
  have hd_tsum := hasDerivWithinAt_tsum_Icc (summable_inv_cube_prod.mul_left M) hd_term hbd_term
    hsum_term hz₁
  refine hd_tsum.congr (fun u hu ↦ ?_) ?_
  · exact bivariatePGF_eq_tsum (lam := lam) (mu := mu) P X Y j ht (abs_le.mpr hu) hz₂'
  · exact bivariatePGF_eq_tsum (lam := lam) (mu := mu) P X Y j ht (abs_le.mpr hz₁) hz₂'

/-- Open-disk `z₁`-derivative of `bivariatePGF` for `z₁ ∈ (-1, 1)` and `z₂ ∈ [-1, 1]`. -/
theorem hasDerivAt_bivariatePGF_z1 (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Ioo (-1 : ℝ) 1)
    (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (fun u ↦ bivariatePGF P X Y u z₂ t)
      (∑' p : ℕ × ℕ, stateProb P X Y t p.1 p.2 * ((p.1 : ℝ) * z₁ ^ (p.1 - 1)) * z₂ ^ p.2) z₁ :=
  (hasDerivWithinAt_bivariatePGF_z1 P X Y hlam hmu hlam_nn hmu_nn j ht
    (Set.Ioo_subset_Icc_self hz₁) hz₂).hasDerivAt (Icc_mem_nhds hz₁.1 hz₁.2)

/-- Formula for `derivWithin (fun u ↦ bivariatePGF P X Y u z₂ t) (Set.Icc (-1) 1) z₁`. -/
theorem derivWithin_bivariatePGF_z1 (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1)
    (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1) :
    derivWithin (fun u ↦ bivariatePGF P X Y u z₂ t) (Set.Icc (-1) 1) z₁ =
      ∑' p : ℕ × ℕ, stateProb P X Y t p.1 p.2 * ((p.1 : ℝ) * z₁ ^ (p.1 - 1)) * z₂ ^ p.2 :=
  (hasDerivWithinAt_bivariatePGF_z1 P X Y hlam hmu hlam_nn hmu_nn j ht hz₁ hz₂).derivWithin
    ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) z₁ hz₁)

/-- Formula for `deriv (fun u ↦ bivariatePGF P X Y u z₂ t) z₁` when `z₁ ∈ (-1, 1)`. -/
theorem deriv_bivariatePGF_z1 (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Ioo (-1 : ℝ) 1)
    (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1) :
    deriv (fun u ↦ bivariatePGF P X Y u z₂ t) z₁ =
      ∑' p : ℕ × ℕ, stateProb P X Y t p.1 p.2 * ((p.1 : ℝ) * z₁ ^ (p.1 - 1)) * z₂ ^ p.2 :=
  (hasDerivAt_bivariatePGF_z1 P X Y hlam hmu hlam_nn hmu_nn j ht hz₁ hz₂).deriv

/-- Within-`[-1, 1]` derivative of `z₂ ↦ bivariatePGF P X Y z₁ z₂ t` at every `z₁, z₂ ∈ [-1, 1]`. -/
theorem hasDerivWithinAt_bivariatePGF_z2 (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1)
    (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun v ↦ bivariatePGF P X Y z₁ v t)
      (∑' p : ℕ × ℕ, stateProb P X Y t p.1 p.2 * z₁ ^ p.1 * ((p.2 : ℝ) * z₂ ^ (p.2 - 1)))
      (Set.Icc (-1) 1) z₂ := by
  have hz₁' : |z₁| ≤ 1 := abs_le.mpr hz₁
  obtain ⟨M, _, hdom⟩ := stateProb_mul_dom P X Y hlam hmu hlam_nn hmu_nn j 1 ht
  have hd_term : ∀ p : ℕ × ℕ, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun x ↦ stateProb P X Y t p.1 p.2 * z₁ ^ p.1 * x ^ p.2)
        (stateProb P X Y t p.1 p.2 * z₁ ^ p.1 * ((p.2 : ℝ) * v ^ (p.2 - 1)))
        (Set.Icc (-1) 1) v := fun p v _ ↦ by
    have hp := (hasDerivAt_pow p.2 v).hasDerivWithinAt (s := Set.Icc (-1) 1)
    exact (hp.const_mul _).congr_deriv (by ring)
  have hbd_term : ∀ p : ℕ × ℕ, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      ‖stateProb P X Y t p.1 p.2 * z₁ ^ p.1 * ((p.2 : ℝ) * v ^ (p.2 - 1))‖ ≤
        M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := fun p v hv ↦ by
    have hv' : |v| ≤ 1 := abs_le.mpr hv
    simp only [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (stateProb_nonneg P X Y t p.1 p.2),
      Nat.abs_cast p.2]
    have heq : stateProb P X Y t p.1 p.2 * |z₁| ^ p.1 * ((p.2 : ℝ) * |v| ^ (p.2 - 1)) =
        stateProb P X Y t p.1 p.2 * ((p.2 : ℝ) * |v| ^ (p.2 - 1)) * |z₁| ^ p.1 := by ring
    rw [heq]
    exact (stateProb_mul_pow_le_add_one P X Y t p p.2 (by omega) hv' hz₁' (p.2 - 1) p.1).trans
      (hdom t ⟨ht, le_rfl⟩ p)
  have hsum_term : ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      Summable (fun p : ℕ × ℕ ↦ stateProb P X Y t p.1 p.2 * z₁ ^ p.1 * v ^ p.2) := fun v hv ↦ by
    have hX := IsTwoDimBirthDeathProcess.measurable_X (P := P) (X := X) (Y := Y)
      (lam := lam) (mu := mu) (j := j) t ht
    have hY := IsTwoDimBirthDeathProcess.measurable_Y (P := P) (X := X) (Y := Y)
      (lam := lam) (mu := mu) (j := j) t ht
    have h := (ProbabilityTheory.hasSum_jointPgf_prod (μ := P) hX.aemeasurable hY.aemeasurable
      hz₁' (abs_le.mpr hv)).summable
    simpa only [stateProb_def] using h
  have hd_tsum := hasDerivWithinAt_tsum_Icc (summable_inv_cube_prod.mul_left M) hd_term hbd_term
    hsum_term hz₂
  refine hd_tsum.congr (fun v hv ↦ ?_) ?_
  · exact bivariatePGF_eq_tsum (lam := lam) (mu := mu) P X Y j ht hz₁' (abs_le.mpr hv)
  · exact bivariatePGF_eq_tsum (lam := lam) (mu := mu) P X Y j ht hz₁' (abs_le.mpr hz₂)

/-- Open-disk `z₂`-derivative of `bivariatePGF` for `z₁ ∈ [-1, 1]` and `z₂ ∈ (-1, 1)`. -/
theorem hasDerivAt_bivariatePGF_z2 (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t : ℝ} (ht : 0 ≤ t) {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1)
    (hz₂ : z₂ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun v ↦ bivariatePGF P X Y z₁ v t)
      (∑' p : ℕ × ℕ, stateProb P X Y t p.1 p.2 * z₁ ^ p.1 * ((p.2 : ℝ) * z₂ ^ (p.2 - 1))) z₂ :=
  (hasDerivWithinAt_bivariatePGF_z2 P X Y hlam hmu hlam_nn hmu_nn j ht
    hz₁ (Set.Ioo_subset_Icc_self hz₂)).hasDerivAt (Icc_mem_nhds hz₂.1 hz₂.2)

private noncomputable def kolmogorovBirthTerm {P : Measure Ω} (X Y : ℝ → Ω → ℕ)
    (lam : ℝ → ℝ) (t : ℝ) (n k : ℕ) : ℝ :=
  if 1 ≤ n then ((n - 1 : ℕ) : ℝ) * lam t * stateProb P X Y t (n - 1) k else 0

private noncomputable def kolmogorovInactTerm {P : Measure Ω} (X Y : ℝ → Ω → ℕ)
    (mu : ℝ → ℝ) (t : ℝ) (n k : ℕ) : ℝ :=
  if 1 ≤ k then ((n + 1 : ℕ) : ℝ) * mu t * stateProb P X Y t (n + 1) (k - 1) else 0

private noncomputable def kolmogorovDiagTerm {P : Measure Ω} (X Y : ℝ → Ω → ℕ)
    (lam mu : ℝ → ℝ) (t : ℝ) (n k : ℕ) : ℝ :=
  (n : ℝ) * (lam t + mu t) * stateProb P X Y t n k

private noncomputable def kolmogorovRHS {P : Measure Ω} (X Y : ℝ → Ω → ℕ)
    (lam mu : ℝ → ℝ) (t : ℝ) (n k : ℕ) : ℝ :=
  kolmogorovBirthTerm X Y lam (P := P) t n k +
    kolmogorovInactTerm X Y mu (P := P) t n k -
    kolmogorovDiagTerm X Y lam mu (P := P) t n k

private lemma kolmogorovRHS_bound_on_Icc {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → ℕ} {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ K ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ p : ℕ × ℕ,
      |kolmogorovBirthTerm X Y lam (P := P) t p.1 p.2| ≤
        K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ ∧
      |kolmogorovInactTerm X Y mu (P := P) t p.1 p.2| ≤
        K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ ∧
      |kolmogorovDiagTerm X Y lam mu (P := P) t p.1 p.2| ≤
        K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
  obtain ⟨tL, _, htL⟩ := isCompact_Icc.exists_isMaxOn hne (hlam.mono Set.Icc_subset_Ici_self)
  obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn hne (hmu.mono Set.Icc_subset_Ici_self)
  let B : ℝ := max (lam tL) 0 + max (mu tM) 0
  have hB : 0 ≤ B := add_nonneg (le_max_right _ _) (le_max_right _ _)
  obtain ⟨M, hM, hdom⟩ := stateProb_mul_dom P X Y hlam hmu hlam_nn hmu_nn j 1 hT
  refine ⟨8 * B * M, by positivity, fun t ht p ↦ ?_⟩
  have hlam_t : lam t ≤ B :=
    (htL ht).trans (le_trans (le_max_left _ _) (le_add_of_nonneg_right (le_max_right _ _)))
  have hmu_t : mu t ≤ B :=
    (htM ht).trans (le_trans (le_max_left _ _) (le_add_of_nonneg_left (le_max_right _ _)))
  have hlam_p : 0 ≤ lam t := hlam_nn t ht.1
  have hmu_p : 0 ≤ mu t := hmu_nn t ht.1
  refine ⟨?_, ?_, ?_⟩
  · simp only [kolmogorovBirthTerm]
    split_ifs with hn
    · have hnn : 0 ≤ ((p.1 - 1 : ℕ) : ℝ) * lam t * stateProb P X Y t (p.1 - 1) p.2 :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hlam_p) (stateProb_nonneg P X Y t _ _)
      rw [abs_of_nonneg hnn]
      have hdom' := hdom t ht (p.1 - 1, p.2)
      have hsub_eq : p.1 - 1 + p.2 + 1 = p.1 + p.2 := by omega
      have hinv : (((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤
          8 * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
        rw [hsub_eq]
        have hpos1 : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) ^ 3 :=
          pow_pos (by exact_mod_cast (by omega : 0 < p.1 + p.2)) 3
        have h2 : ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * ((p.1 + p.2 : ℕ) : ℝ) ^ 3 := by
          calc ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3
              ≤ (2 * ((p.1 + p.2 : ℕ) : ℝ)) ^ 3 := by
                gcongr; exact_mod_cast (by omega : p.1 + p.2 + 1 ≤ 2 * (p.1 + p.2))
            _ = 8 * ((p.1 + p.2 : ℕ) : ℝ) ^ 3 := by ring
        calc (((p.1 + p.2 : ℕ) : ℝ) ^ 3)⁻¹
            = 8 * (8 * ((p.1 + p.2 : ℕ) : ℝ) ^ 3)⁻¹ := by ring
          _ ≤ 8 * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) (by norm_num)
      have hmid : ((p.1 - 1 : ℕ) : ℝ) * stateProb P X Y t (p.1 - 1) p.2 ≤
          M * (((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
        have hcast : ((p.1 - 1 : ℕ) : ℝ) ≤ ((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ 1 := by
          rw [pow_one]; exact_mod_cast (by omega : p.1 - 1 ≤ p.1 - 1 + p.2 + 1)
        exact (mul_le_mul_of_nonneg_right hcast (stateProb_nonneg P X Y t _ _)).trans hdom'
      have h1 : lam t * (((p.1 - 1 : ℕ) : ℝ) * stateProb P X Y t (p.1 - 1) p.2) ≤
          B * (M * (((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
        mul_le_mul hlam_t hmid (mul_nonneg (Nat.cast_nonneg _) (stateProb_nonneg P X Y t _ _)) hB
      have h2 : B * (M * (((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) ≤
          B * (M * (8 * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hM) hB
      linarith [show ((p.1 - 1 : ℕ) : ℝ) * lam t * stateProb P X Y t (p.1 - 1) p.2 =
          lam t * (((p.1 - 1 : ℕ) : ℝ) * stateProb P X Y t (p.1 - 1) p.2) by ring,
        show B * (M * (8 * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹)) =
          (8 * B * M) * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ by ring]
    · rw [abs_zero]; positivity
  · simp only [kolmogorovInactTerm]
    split_ifs with hk
    · have hnn : 0 ≤ ((p.1 + 1 : ℕ) : ℝ) * mu t * stateProb P X Y t (p.1 + 1) (p.2 - 1) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hmu_p) (stateProb_nonneg P X Y t _ _)
      rw [abs_of_nonneg hnn]
      have hdom' := hdom t ht (p.1 + 1, p.2 - 1)
      have hsub_eq : p.1 + 1 + (p.2 - 1) + 1 = p.1 + p.2 + 1 := by omega
      rw [hsub_eq] at hdom'
      have hcast : ((p.1 + 1 : ℕ) : ℝ) ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 1 := by
        rw [pow_one]; exact_mod_cast (by omega : p.1 + 1 ≤ p.1 + p.2 + 1)
      have hmid : ((p.1 + 1 : ℕ) : ℝ) * stateProb P X Y t (p.1 + 1) (p.2 - 1) ≤
          M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ :=
        (mul_le_mul_of_nonneg_right hcast (stateProb_nonneg P X Y t _ _)).trans hdom'
      have h1 : mu t * (((p.1 + 1 : ℕ) : ℝ) * stateProb P X Y t (p.1 + 1) (p.2 - 1)) ≤
          B * (M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
        mul_le_mul hmu_t hmid (mul_nonneg (Nat.cast_nonneg _) (stateProb_nonneg P X Y t _ _)) hB
      have h18 : (1 : ℝ) ≤ 8 := by norm_num
      have hBM : 0 ≤ B * (M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by positivity
      linarith [mul_le_mul_of_nonneg_right h18 hBM,
        show ((p.1 + 1 : ℕ) : ℝ) * mu t * stateProb P X Y t (p.1 + 1) (p.2 - 1) =
          mu t * (((p.1 + 1 : ℕ) : ℝ) * stateProb P X Y t (p.1 + 1) (p.2 - 1)) by ring]
    · rw [abs_zero]; positivity
  · simp only [kolmogorovDiagTerm]
    have hnn : 0 ≤ (p.1 : ℝ) * (lam t + mu t) * stateProb P X Y t p.1 p.2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hlam_p hmu_p))
        (stateProb_nonneg P X Y t _ _)
    rw [abs_of_nonneg hnn]
    have hdom' := hdom t ht p
    have hcast : (p.1 : ℝ) ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 1 := by
      rw [pow_one]; exact_mod_cast (by omega : p.1 ≤ p.1 + p.2 + 1)
    have hmid : (p.1 : ℝ) * stateProb P X Y t p.1 p.2 ≤
        M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ :=
      (mul_le_mul_of_nonneg_right hcast (stateProb_nonneg P X Y t _ _)).trans hdom'
    have h1 : (lam t + mu t) * ((p.1 : ℝ) * stateProb P X Y t p.1 p.2) ≤
        (B + B) * (M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
      mul_le_mul (add_le_add hlam_t hmu_t) hmid
        (mul_nonneg (Nat.cast_nonneg _) (stateProb_nonneg P X Y t _ _)) (by linarith)
    have h28 : B + B ≤ 8 * B := by linarith
    have hMM : 0 ≤ M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by positivity
    have h2 : (B + B) * (M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) ≤
        (8 * B * M) * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
      calc (B + B) * (M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹)
          ≤ (8 * B) * (M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
            mul_le_mul_of_nonneg_right h28 hMM
        _ = (8 * B * M) * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by ring
    linarith [show (p.1 : ℝ) * (lam t + mu t) * stateProb P X Y t p.1 p.2 =
        (lam t + mu t) * ((p.1 : ℝ) * stateProb P X Y t p.1 p.2) by ring]

private lemma hasDerivWithinAt_bivariatePGF_time (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {z₁ z₂ t : ℝ} (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ bivariatePGF P X Y z₁ z₂ s)
      (∑' p : ℕ × ℕ, kolmogorovRHS X Y lam mu (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2)
      (Set.Ici 0) t := by
  let T : ℝ := t + 1
  have hT : 0 ≤ T := by linarith
  obtain ⟨K, hK, hbd⟩ := kolmogorovRHS_bound_on_Icc (P := P) (X := X) (Y := Y)
    hlam hmu hlam_nn hmu_nn j hT
  let u : ℕ × ℕ → ℝ := fun p ↦ (3 * K) * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹
  have hu : Summable u := summable_inv_cube_prod.mul_left (3 * K)
  have hd_term : ∀ p : ℕ × ℕ, ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun τ ↦ stateProb P X Y τ p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2)
        (kolmogorovRHS X Y lam mu (P := P) s p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2)
        (Set.Icc 0 T) s := fun p s hs ↦ by
    have hd := (IsTwoDimBirthDeathProcess.kolmogorov_forward (P := P) (X := X) (Y := Y)
      (lam := lam) (mu := mu) (j := j) s hs.1 p.1 p.2).mono (Set.Icc_subset_Ici_self (a := T))
    exact ((hd.mul_const (z₁ ^ p.1)).mul_const (z₂ ^ p.2)).congr_deriv (by
      simp only [kolmogorovRHS, kolmogorovBirthTerm, kolmogorovInactTerm, kolmogorovDiagTerm])
  have hbd_term : ∀ p : ℕ × ℕ, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ‖kolmogorovRHS X Y lam mu (P := P) s p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2‖ ≤ u p := fun p s hs ↦ by
    obtain ⟨hb1, hb2, hb3⟩ := hbd s hs p
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
    have hpow : |z₁| ^ p.1 * |z₂| ^ p.2 ≤ 1 := by
      have h1 : |z₁| ^ p.1 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₁
      have h2 : |z₂| ^ p.2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₂
      nlinarith [pow_nonneg (abs_nonneg z₂) p.2]
    have htri : |kolmogorovRHS X Y lam mu (P := P) s p.1 p.2| ≤
        3 * (K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by
      simp only [kolmogorovRHS]
      calc |kolmogorovBirthTerm X Y lam (P := P) s p.1 p.2 +
              kolmogorovInactTerm X Y mu (P := P) s p.1 p.2 -
              kolmogorovDiagTerm X Y lam mu (P := P) s p.1 p.2|
          ≤ |kolmogorovBirthTerm X Y lam (P := P) s p.1 p.2 +
              kolmogorovInactTerm X Y mu (P := P) s p.1 p.2| +
              |kolmogorovDiagTerm X Y lam mu (P := P) s p.1 p.2| := abs_sub _ _
        _ ≤ |kolmogorovBirthTerm X Y lam (P := P) s p.1 p.2| +
              |kolmogorovInactTerm X Y mu (P := P) s p.1 p.2| +
              |kolmogorovDiagTerm X Y lam mu (P := P) s p.1 p.2| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ 3 * (K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by linarith
    calc |kolmogorovRHS X Y lam mu (P := P) s p.1 p.2| * |z₁| ^ p.1 * |z₂| ^ p.2
        = |kolmogorovRHS X Y lam mu (P := P) s p.1 p.2| * (|z₁| ^ p.1 * |z₂| ^ p.2) := by ring
      _ ≤ (3 * (K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹)) * 1 :=
          mul_le_mul htri hpow (by positivity) (by positivity)
      _ = u p := by simp only [u]; ring
  have hsum_term : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Summable (fun p : ℕ × ℕ ↦ stateProb P X Y s p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2) := fun s hs ↦ by
    have hX := IsTwoDimBirthDeathProcess.measurable_X (P := P) (X := X) (Y := Y)
      (lam := lam) (mu := mu) (j := j) s hs.1
    have hY := IsTwoDimBirthDeathProcess.measurable_Y (P := P) (X := X) (Y := Y)
      (lam := lam) (mu := mu) (j := j) s hs.1
    have h := (ProbabilityTheory.hasSum_jointPgf_prod (μ := P) hX.aemeasurable hY.aemeasurable
      hz₁ hz₂).summable
    simpa only [stateProb_def] using h
  have hd_icc := (hasDerivWithinAt_tsum_Icc hu hd_term hbd_term hsum_term
    (show t ∈ Set.Icc 0 T from ⟨ht, by linarith⟩)).congr
    (fun s hs ↦ bivariatePGF_eq_tsum (lam := lam) (mu := mu) P X Y j hs.1 hz₁ hz₂)
    (bivariatePGF_eq_tsum (lam := lam) (mu := mu) P X Y j ht hz₁ hz₂)
  have hmem : Set.Icc (0 : ℝ) T ∈ 𝓝[Set.Ici (0 : ℝ)] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, by simp [T],
      fun x ⟨hx1, hx0⟩ ↦ ⟨hx0, le_of_lt hx1⟩⟩
  exact hd_icc.mono_of_mem_nhdsWithin hmem

private lemma tsum_kolmogorovRHS_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → ℕ} {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {t z₁ z₂ : ℝ} (ht : 0 ≤ t) (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    (∑' p : ℕ × ℕ, kolmogorovRHS X Y lam mu (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2) =
      (-z₁ * lam t * (1 - z₁) + mu t * (z₂ - z₁)) *
        ∑' q : ℕ × ℕ, stateProb P X Y t q.1 q.2 * ((q.1 : ℝ) * z₁ ^ (q.1 - 1)) * z₂ ^ q.2 := by
  obtain ⟨K, _, hbd⟩ := kolmogorovRHS_bound_on_Icc (P := P) (X := X) (Y := Y)
    hlam hmu hlam_nn hmu_nn j ht
  have hb_sum : Summable (fun p : ℕ × ℕ ↦
      kolmogorovBirthTerm X Y lam (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2) := by
    refine Summable.of_norm_bounded (summable_inv_cube_prod.mul_left K) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
    have h1 : |z₁| ^ p.1 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₁
    have h2 : |z₂| ^ p.2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₂
    have hmul12 : |z₁| ^ p.1 * |z₂| ^ p.2 ≤ 1 := by nlinarith [pow_nonneg (abs_nonneg z₂) p.2]
    rw [mul_assoc (|kolmogorovBirthTerm X Y lam (P := P) t p.1 p.2|)]
    exact (mul_le_mul (hbd t ⟨ht, le_rfl⟩ p).1 hmul12 (by positivity) (by positivity)).trans_eq
      (mul_one _)
  have hi_sum : Summable (fun p : ℕ × ℕ ↦
      kolmogorovInactTerm X Y mu (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2) := by
    refine Summable.of_norm_bounded (summable_inv_cube_prod.mul_left K) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
    have h1 : |z₁| ^ p.1 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₁
    have h2 : |z₂| ^ p.2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₂
    have hmul12 : |z₁| ^ p.1 * |z₂| ^ p.2 ≤ 1 := by nlinarith [pow_nonneg (abs_nonneg z₂) p.2]
    rw [mul_assoc (|kolmogorovInactTerm X Y mu (P := P) t p.1 p.2|)]
    exact (mul_le_mul (hbd t ⟨ht, le_rfl⟩ p).2.1 hmul12 (by positivity) (by positivity)).trans_eq
      (mul_one _)
  have hd_sum : Summable (fun p : ℕ × ℕ ↦
      kolmogorovDiagTerm X Y lam mu (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2) := by
    refine Summable.of_norm_bounded (summable_inv_cube_prod.mul_left K) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
    have h1 : |z₁| ^ p.1 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₁
    have h2 : |z₂| ^ p.2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hz₂
    have hmul12 : |z₁| ^ p.1 * |z₂| ^ p.2 ≤ 1 := by nlinarith [pow_nonneg (abs_nonneg z₂) p.2]
    rw [mul_assoc (|kolmogorovDiagTerm X Y lam mu (P := P) t p.1 p.2|)]
    exact (mul_le_mul (hbd t ⟨ht, le_rfl⟩ p).2.2 hmul12 (by positivity) (by positivity)).trans_eq
      (mul_one _)
  have hsplit :
      (∑' p : ℕ × ℕ, kolmogorovRHS X Y lam mu (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2) =
        (∑' p : ℕ × ℕ, kolmogorovBirthTerm X Y lam (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2) +
        (∑' p : ℕ × ℕ, kolmogorovInactTerm X Y mu (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2) -
        (∑' p : ℕ × ℕ, kolmogorovDiagTerm X Y lam mu (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2) := by
    have hfun :
        (fun p : ℕ × ℕ ↦ kolmogorovRHS X Y lam mu (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2) =
        fun p : ℕ × ℕ ↦
          kolmogorovBirthTerm X Y lam (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2 +
          kolmogorovInactTerm X Y mu (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2 -
          kolmogorovDiagTerm X Y lam mu (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2 := by
      ext p; simp only [kolmogorovRHS]; ring
    rw [hfun, (hb_sum.add hi_sum).tsum_sub hd_sum, hb_sum.tsum_add hi_sum]
  let S : ℝ := ∑' q : ℕ × ℕ, stateProb P X Y t q.1 q.2 * ((q.1 : ℝ) * z₁ ^ (q.1 - 1)) * z₂ ^ q.2
  have hbirth_eq :
      (∑' p : ℕ × ℕ, kolmogorovBirthTerm X Y lam (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2) =
        z₁ ^ 2 * lam t * S := by
    let eB : ↑{p : ℕ × ℕ | 1 ≤ p.1} ≃ ℕ × ℕ :=
      ⟨fun p ↦ (p.1.1 - 1, p.1.2), fun q ↦ ⟨(q.1 + 1, q.2), by simp⟩,
        fun ⟨⟨n, k⟩, hn⟩ ↦ Subtype.ext (Prod.ext (Nat.sub_add_cancel hn) rfl),
        fun ⟨n, k⟩ ↦ Prod.ext (Nat.add_sub_cancel n 1) rfl⟩
    let fb : ℕ × ℕ → ℝ := fun p ↦
      kolmogorovBirthTerm X Y lam (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2
    have hsub :
        (∑' p : ℕ × ℕ, fb p) = ∑' p : ↑{p : ℕ × ℕ | 1 ≤ p.1}, fb p.1 := by
      symm
      refine tsum_subtype_eq_of_support_subset
        (f := fb) (s := {p : ℕ × ℕ | 1 ≤ p.1}) fun p hp ↦ ?_
      simp only [Function.mem_support, ne_eq, fb, kolmogorovBirthTerm] at hp
      by_contra hnot
      simp only [Set.mem_ofPred_eq] at hnot
      simp [hnot] at hp
    change (∑' p : ℕ × ℕ, fb p) = z₁ ^ 2 * lam t * S
    rw [hsub, ← eB.symm.tsum_eq (fun p : ↑{p : ℕ × ℕ | 1 ≤ p.1} ↦ fb p.1)]
    have hterm : ∀ q : ℕ × ℕ,
        fb (eB.symm q).1 =
          (z₁ ^ 2 * lam t) *
            (stateProb P X Y t q.1 q.2 * ((q.1 : ℝ) * z₁ ^ (q.1 - 1)) * z₂ ^ q.2) := fun q ↦ by
      simp only [fb, eB, Equiv.coe_fn_symm_mk, kolmogorovBirthTerm, show 1 ≤ q.1 + 1 by omega,
        ↓reduceIte, Nat.add_sub_cancel]
      rcases q.1 with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]
        ring
    simp_rw [hterm, tsum_mul_left]
    rfl
  have hinact_eq :
      (∑' p : ℕ × ℕ, kolmogorovInactTerm X Y mu (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2) =
        z₂ * mu t * S := by
    let eI : ↑{p : ℕ × ℕ | 1 ≤ p.2} ≃ ↑{q : ℕ × ℕ | 1 ≤ q.1} :=
      ⟨fun p ↦ ⟨(p.1.1 + 1, p.1.2 - 1), by simp⟩,
        fun q ↦ ⟨(q.1.1 - 1, q.1.2 + 1), by simp⟩,
        fun ⟨⟨n, k⟩, hk⟩ ↦
          Subtype.ext (Prod.ext (Nat.add_sub_cancel n 1) (Nat.sub_add_cancel hk)),
        fun ⟨⟨n, k⟩, hn⟩ ↦
          Subtype.ext (Prod.ext (Nat.sub_add_cancel hn) (Nat.add_sub_cancel k 1))⟩
    let fi : ℕ × ℕ → ℝ := fun p ↦
      kolmogorovInactTerm X Y mu (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2
    let gi : ℕ × ℕ → ℝ := fun q ↦
      (z₂ * mu t) * (stateProb P X Y t q.1 q.2 * ((q.1 : ℝ) * z₁ ^ (q.1 - 1)) * z₂ ^ q.2)
    have hsub1 : (∑' p : ℕ × ℕ, fi p) = ∑' p : ↑{p : ℕ × ℕ | 1 ≤ p.2}, fi p.1 := by
      symm
      refine tsum_subtype_eq_of_support_subset
        (f := fi) (s := {p : ℕ × ℕ | 1 ≤ p.2}) fun p hp ↦ ?_
      simp only [Function.mem_support, ne_eq, fi, kolmogorovInactTerm] at hp
      by_contra hnot
      simp only [Set.mem_ofPred_eq] at hnot
      simp [hnot] at hp
    have hsub2 : (∑' q : ↑{q : ℕ × ℕ | 1 ≤ q.1}, gi q.1) = ∑' q : ℕ × ℕ, gi q := by
      refine tsum_subtype_eq_of_support_subset (f := gi) (s := {q : ℕ × ℕ | 1 ≤ q.1}) fun q hq ↦ ?_
      simp only [Function.mem_support, ne_eq, gi] at hq
      by_contra hnot
      simp only [Set.mem_ofPred_eq] at hnot
      have hq0 : q.1 = 0 := by omega
      simp [hq0] at hq
    change (∑' p : ℕ × ℕ, fi p) = z₂ * mu t * S
    rw [hsub1, ← eI.symm.tsum_eq (fun p : ↑{p : ℕ × ℕ | 1 ≤ p.2} ↦ fi p.1)]
    have hterm : ∀ q : ↑{q : ℕ × ℕ | 1 ≤ q.1}, fi (eI.symm q).1 = gi q.1 := by
      rintro ⟨⟨n, k⟩, hn⟩
      simp only [Set.mem_ofPred_eq] at hn
      simp only [fi, gi, eI, Equiv.coe_fn_symm_mk, kolmogorovInactTerm, show 1 ≤ k + 1 by omega,
        ↓reduceIte, Nat.add_sub_cancel, Nat.sub_add_cancel hn]
      rw [pow_succ z₂ k]
      ring
    simp_rw [hterm]
    rw [hsub2]
    simp only [gi, tsum_mul_left]
    rfl
  have hdiag_eq :
      (∑' p : ℕ × ℕ, kolmogorovDiagTerm X Y lam mu (P := P) t p.1 p.2 * z₁ ^ p.1 * z₂ ^ p.2) =
        (lam t + mu t) * z₁ * S := by
    have hterm : ∀ q : ℕ × ℕ,
        kolmogorovDiagTerm X Y lam mu (P := P) t q.1 q.2 * z₁ ^ q.1 * z₂ ^ q.2 =
          ((lam t + mu t) * z₁) *
            (stateProb P X Y t q.1 q.2 * ((q.1 : ℝ) * z₁ ^ (q.1 - 1)) * z₂ ^ q.2) := fun q ↦ by
      simp only [kolmogorovDiagTerm]
      rcases q.1 with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]
        ring
    simp_rw [hterm, tsum_mul_left]
    rfl
  rw [hsplit, hbirth_eq, hinact_eq, hdiag_eq]
  ring

/-- **Proposition (`\label{PDE-G}`) on `[-1, 1] × [-1, 1] × [0, ∞)`**: `bivariatePGF` satisfies the
transport PDE `∂_t G_j = (-z₁ λ(t) (1 - z₁) + μ(t) (z₂ - z₁)) ∂_{z₁} G_j` on `[0, ∞)` with
initial value `G_j(z₁, z₂, 0) = z₁^j`. -/
theorem hasDerivWithinAt_bivariatePGF_pde (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {z₁ z₂ t : ℝ} (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1)
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ bivariatePGF P X Y z₁ z₂ s)
      ((-z₁ * lam t * (1 - z₁) + mu t * (z₂ - z₁)) *
        derivWithin (fun u ↦ bivariatePGF P X Y u z₂ t) (Set.Icc (-1) 1) z₁)
      (Set.Ici 0) t := by
  have h1 := hasDerivWithinAt_bivariatePGF_time P X Y hlam hmu hlam_nn hmu_nn j
    (abs_le.mpr hz₁) (abs_le.mpr hz₂) ht
  rw [tsum_kolmogorovRHS_eq hlam hmu hlam_nn hmu_nn j ht (abs_le.mpr hz₁) (abs_le.mpr hz₂),
    ← derivWithin_bivariatePGF_z1 P X Y hlam hmu hlam_nn hmu_nn j ht hz₁ hz₂] at h1
  exact h1

/-- **Proposition (`\label{PDE-G}`) on `(-1, 1) × [-1, 1] × (0, ∞)`**: open-domain `HasDerivAt`
form of the bivariate PGF transport PDE. -/
theorem hasDerivAt_bivariatePGF_pde (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {z₁ z₂ t : ℝ} (hz₁ : z₁ ∈ Set.Ioo (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1)
    (ht : 0 < t) :
    HasDerivAt (fun s ↦ bivariatePGF P X Y z₁ z₂ s)
      ((-z₁ * lam t * (1 - z₁) + mu t * (z₂ - z₁)) *
        deriv (fun u ↦ bivariatePGF P X Y u z₂ t) z₁) t := by
  have h1 := (hasDerivWithinAt_bivariatePGF_time P X Y hlam hmu hlam_nn hmu_nn j
    (abs_le.mpr (Set.Ioo_subset_Icc_self hz₁)) (abs_le.mpr hz₂) ht.le).hasDerivAt
    (Ici_mem_nhds ht)
  rw [tsum_kolmogorovRHS_eq hlam hmu hlam_nn hmu_nn j ht.le
      (abs_le.mpr (Set.Ioo_subset_Icc_self hz₁)) (abs_le.mpr hz₂),
    ← deriv_bivariatePGF_z1 P X Y hlam hmu hlam_nn hmu_nn j ht.le hz₁ hz₂] at h1
  exact h1

/-- **Remark (`\label{PDE-G-X}`) on `[-1, 1] × [0, ∞)`**: at `z₂ = 1`, `G_j(z₁, 1, t)` solves the
classical 1D linear birth-death generating-function PDE
`∂_t G_j(z₁, 1, t) = (1 - z₁) (μ(t) - z₁ λ(t)) ∂_{z₁} G_j(z₁, 1, t)`. -/
theorem hasDerivWithinAt_bivariatePGF_pde_z2_one (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {z₁ t : ℝ} (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ bivariatePGF P X Y z₁ 1 s)
      ((1 - z₁) * (mu t - z₁ * lam t) *
        derivWithin (fun u ↦ bivariatePGF P X Y u 1 t) (Set.Icc (-1) 1) z₁)
      (Set.Ici 0) t := by
  have h := hasDerivWithinAt_bivariatePGF_pde P X Y hlam hmu hlam_nn hmu_nn j hz₁
    ⟨by norm_num, le_rfl⟩ ht
  convert h using 1
  ring

/-- **Remark (`\label{PDE-G-X}`)** open-domain `HasDerivAt` version for `z₁ ∈ (-1, 1)`, `t > 0`. -/
theorem hasDerivAt_bivariatePGF_pde_z2_one (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Set.Ici 0)) (hmu : ContinuousOn mu (Set.Ici 0))
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y lam mu j]
    {z₁ t : ℝ} (hz₁ : z₁ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 < t) :
    HasDerivAt (fun s ↦ bivariatePGF P X Y z₁ 1 s)
      ((1 - z₁) * (mu t - z₁ * lam t) *
        deriv (fun u ↦ bivariatePGF P X Y u 1 t) z₁) t := by
  have h := hasDerivAt_bivariatePGF_pde P X Y hlam hmu hlam_nn hmu_nn j hz₁
    ⟨by norm_num, le_rfl⟩ ht
  convert h using 1
  ring

end PartialDerivativesAndPDE

end Papers.arxiv_2405_06123
