module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Zhang, Ercai Chen, Xiaoyao Zhou,
   "Multifractal level sets and metric mean dimension with potential", arXiv:2407.15027,
   https://arxiv.org/abs/2407.15027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import PaperLib.Dynamics.TopologicalEntropy.MetricMeanDimension
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Bowen Metric Mean Dimension with Potential and Pressure Distribution Principle

This module formalizes under standard Lean axioms the core definitions, constant-shift covariance,
countable-union stability, zero-potential specialization, and generalized pressure distribution
principle for Bowen Carathéodory metric mean dimension with potential on subsets of pseudometric
spaces.

## Main declarations

- `Papers.arxiv_2407_15027.potentialOsc`, `Papers.arxiv_2407_15027.tendsto_potentialOsc_zero`,
  `Papers.arxiv_2407_15027.hasSpecification_iff_interval_bowenDist`,
  `Papers.arxiv_2407_15027.hasSpecification_iff_strict_interval_bowenDist`: modulus of
  oscillation $\mathrm{Var}(\psi, \varepsilon)$ and interval Bowen-distance equivalences for
  `Dynamics.HasSpecification`.
- `Papers.arxiv_2407_15027.potWeight`, `Papers.arxiv_2407_15027.bowenPotPremeasure`,
  `Papers.arxiv_2407_15027.bowenPotMeasure`, `Papers.arxiv_2407_15027.bowenPotCrit`,
  `Papers.arxiv_2407_15027.bowenUpperMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.bowenLowerMetricMeanDimPot`: Bowen Carathéodory premeasure, outer
  measure, critical threshold, and upper/lower metric mean dimensions with potential.
- `Papers.arxiv_2407_15027.bowenUpperMetricMeanDimPot_add_const`,
  `Papers.arxiv_2407_15027.bowenLowerMetricMeanDimPot_add_const`,
  `Papers.arxiv_2407_15027.bowenPotCrit_iUnion`: constant-shift covariance and countable-union
  stability.
- `Papers.arxiv_2407_15027.le_bowenPotCrit_of_limsup_measure_bowenBall_le`,
  `Papers.arxiv_2407_15027.le_bowenPotCrit_of_limsup_measure_bowenBall_le_five`: generalized
  pressure distribution principle (both general `log (2 / ε)` and non-negative-potential
  `log (1 / (5 * ε))` formulations).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15027v1`):
- §2, §2.1 (`main.tex` lines 156–171): `potentialOsc`, `hasSpecification_iff_interval_bowenDist`,
  `hasSpecification_iff_strict_interval_bowenDist`.
- §2.2, Propositions 2.1 & 2.2 / `\label{lem:2.1}` (`main.tex` lines 179–238): `potWeight`,
  `bowenPotPremeasure`, `bowenPotMeasure`, `bowenPotCrit`, `bowenUpperMetricMeanDimPot`,
  `bowenLowerMetricMeanDimPot`, `bowenUpperMetricMeanDimPot_add_const`,
  `bowenLowerMetricMeanDimPot_add_const`, `bowenPotCrit_iUnion`.
- §3, `\label{lem 3.21}` (`main.tex` lines 1091–1106):
  `le_bowenPotCrit_of_limsup_measure_bowenBall_le`,
  `le_bowenPotCrit_of_limsup_measure_bowenBall_le_five`.

## Formalization Notes

None (note that `\label{lem 3.21}` uses the Section 2.2 standing non-negative potential reduction
$\psi \ge 0$ from `main.tex` line 214 when comparing $\log(2 / \varepsilon)$ with
$\log(1 / (5\varepsilon))$, formalized explicitly via `(hψ : ∀ x, 0 ≤ ψ x)` in
`le_bowenPotCrit_of_limsup_measure_bowenBall_le_five` alongside the unrestricted
`le_bowenPotCrit_of_limsup_measure_bowenBall_le`).
-/

public section

namespace Papers.arxiv_2407_15027

open Set Filter Topology Bornology ENNReal MeasureTheory
open scoped NNReal ENNReal MeasureTheory Topology Uniformity

/-! ## Private `EReal` and Logarithmic Rescaling Helpers -/

section PrivateHelpers

private noncomputable def addRealOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun a := a + (c : EReal)
  invFun a := a - (c : EReal)
  left_inv a := EReal.add_sub_cancel_right
  right_inv a := EReal.sub_add_cancel
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp [← EReal.coe_add]

private lemma orderIso_sInf_image {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (e : α ≃o β) (S : Set α) : sInf (e '' S) = e (sInf S) :=
  sInf_image.trans (e.map_sInf S).symm

private lemma limsup_add_real {α : Type*} {l : Filter α} (u : α → EReal) (c : ℝ) :
    limsup (fun x ↦ u x + (c : EReal)) l = limsup u l + (c : EReal) :=
  ((addRealOrderIso c).limsup_apply).symm

private lemma liminf_add_real {α : Type*} {l : Filter α} (u : α → EReal) (c : ℝ) :
    liminf (fun x ↦ u x + (c : EReal)) l = liminf u l + (c : EReal) :=
  ((addRealOrderIso c).liminf_apply).symm

private lemma ereal_add_div_pos (a : EReal) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    (a + ((c * d : ℝ) : EReal)) / (d : EReal) = a / (d : EReal) + (c : EReal) := by
  have hd_er : (0 : EReal) < (d : EReal) := EReal.coe_pos.mpr hd
  have hd_top : (d : EReal) ≠ ⊤ := EReal.coe_ne_top d
  cases a with
  | bot =>
    rw [EReal.bot_add, EReal.bot_div_of_pos_ne_top hd_er hd_top, EReal.bot_add]
  | top =>
    rw [EReal.top_add_coe, EReal.top_div_of_pos_ne_top hd_er hd_top, EReal.top_add_coe]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_add]
    congr 1; rw [add_div, mul_div_cancel_right₀ c hd.ne']

private lemma log_one_div_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 0 < Real.log (1 / ε) := by
  rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg h0 h1)

private lemma limsup_div_log_add_const (M G : ℝ → EReal) (c : ℝ)
    (hG : ∀ ε ∈ Ioo (0 : ℝ) 1, G ε = M ε + ((c * Real.log (1 / ε) : ℝ) : EReal)) :
    limsup (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) =
      limsup (fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) + (c : EReal) := by
  have hev : (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal) + (c : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [hG ε hε, ereal_add_div_pos (M ε) c (log_one_div_pos hε.1 hε.2)]
  rw [limsup_congr hev, limsup_add_real]

private lemma liminf_div_log_add_const (M G : ℝ → EReal) (c : ℝ)
    (hG : ∀ ε ∈ Ioo (0 : ℝ) 1, G ε = M ε + ((c * Real.log (1 / ε) : ℝ) : EReal)) :
    liminf (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) =
      liminf (fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) + (c : EReal) := by
  have hev : (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal) + (c : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [hG ε hε, ereal_add_div_pos (M ε) c (log_one_div_pos hε.1 hε.2)]
  rw [liminf_congr hev, liminf_add_real]

private lemma limsup_coe_ennreal_eq {α : Type*} {l : Filter α} [l.NeBot] (u : α → ℝ≥0∞) :
    limsup (fun x ↦ (u x : EReal)) l = ((limsup u l : ℝ≥0∞) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    rcases eq_top_or_lt_top y with rfl | _
    · exact le_top
    have hy_eq : (y.toENNReal : EReal) = y :=
      EReal.coe_toENNReal ((EReal.coe_ennreal_nonneg _).trans hy.le)
    rw [← hy_eq, EReal.coe_ennreal_lt_coe_ennreal_iff] at hy
    exact limsup_le_of_le (by isBoundedDefault) ((eventually_lt_of_limsup_lt hy).mono fun x hx ↦
      hy_eq ▸ EReal.coe_ennreal_le_coe_ennreal_iff.mpr hx.le)
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    rcases eq_top_or_lt_top y with rfl | _
    · exact le_top
    have h0_le : (0 : EReal) ≤ limsup (fun x ↦ (u x : EReal)) l := by
      rw [← limsup_const (f := l) (0 : EReal)]
      exact limsup_le_limsup (Eventually.of_forall fun x ↦ EReal.coe_ennreal_nonneg (u x))
    have hy_eq : (y.toENNReal : EReal) = y := EReal.coe_toENNReal (h0_le.trans hy.le)
    rw [← hy_eq, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact limsup_le_of_le (by isBoundedDefault) ((eventually_lt_of_limsup_lt hy).mono fun x hx ↦
      EReal.coe_ennreal_le_coe_ennreal_iff.mp (hy_eq.symm ▸ hx.le))

private lemma liminf_coe_ennreal_eq {α : Type*} {l : Filter α} [l.NeBot] (u : α → ℝ≥0∞) :
    liminf (fun x ↦ (u x : EReal)) l = ((liminf u l : ℝ≥0∞) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    rcases le_or_gt y 0 with hy0 | hy_pos
    · exact hy0.trans (EReal.coe_ennreal_nonneg _)
    · have hy_eq : (y.toENNReal : EReal) = y := EReal.coe_toENNReal hy_pos.le
      rw [← hy_eq, EReal.coe_ennreal_le_coe_ennreal_iff]
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_lt_of_lt_liminf hy] with x hx
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mp (hy_eq.symm ▸ hx.le)
  · refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    rcases le_or_gt y 0 with hy0 | hy_pos
    · refine hy0.trans ?_
      rw [← liminf_const (f := l) (0 : EReal)]
      exact liminf_le_liminf (Eventually.of_forall fun x ↦ EReal.coe_ennreal_nonneg (u x))
    · have hy_eq : (y.toENNReal : EReal) = y := EReal.coe_toENNReal hy_pos.le
      rw [← hy_eq, EReal.coe_ennreal_lt_coe_ennreal_iff] at hy
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_lt_of_lt_liminf hy] with x hx
      exact hy_eq ▸ EReal.coe_ennreal_le_coe_ennreal_iff.mpr hx.le

private lemma crit_eq_sSup_top {g : ℝ → ℝ≥0∞}
    (hjump : ∀ ⦃s₁ s₂ : ℝ⦄, s₁ < s₂ → g s₁ < ⊤ → g s₂ = 0) :
    sInf {(s : EReal) | (s : ℝ) (_ : g s = 0)} = sSup {(s : EReal) | (s : ℝ) (_ : g s = ⊤)} := by
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    rcases eq_top_or_lt_top y with rfl | hy_lt_top
    · exact le_top
    obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hy
    by_cases h0 : g r = 0
    · exact (sInf_le (s := {(s : EReal) | (s : ℝ) (_ : g s = 0)}) ⟨r, h0, rfl⟩).trans hr_lt.le
    · exfalso
      obtain ⟨r', hr_gt', hr_r'⟩ := EReal.exists_between_coe_real hr_gt
      have htop : g r' = ⊤ := by
        by_contra hne
        exact h0 (hjump (EReal.coe_lt_coe_iff.mp hr_r') (lt_top_iff_ne_top.mpr hne))
      exact hr_gt'.not_ge (le_sSup (s := {(s : EReal) | (s : ℝ) (_ : g s = ⊤)}) ⟨r', htop, rfl⟩)
  · refine sSup_le ?_
    rintro _ ⟨s, hs_top, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨t, ht0, rfl⟩
    rw [EReal.coe_le_coe_iff]
    by_contra! hlt
    have h0 : g s = 0 := hjump hlt (ht0.symm ▸ ENNReal.zero_lt_top)
    rw [hs_top] at h0
    exact top_ne_zero h0

private lemma tsum_half_pow_mul (δ : ℝ≥0∞) :
    (∑' n : ℕ, δ / 2 ^ (n + 1)) = δ := by
  have hgeom : (∑' n : ℕ, δ / 2 ^ (n + 1)) = δ * ∑' n : ℕ, ((1 : ℝ≥0∞) / 2) ^ (n + 1) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [one_div, ← ENNReal.inv_pow, div_eq_mul_inv]
  rw [hgeom, ENNReal.tsum_geometric_add_one, show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 by norm_num,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

end PrivateHelpers

/-! ## Section 1: Modulus of Oscillation and Specification Equivalence -/

section OscillationAndSpecification

variable {X : Type*} [PseudoMetricSpace X]

/-- Modulus of oscillation $\mathrm{Var}(\psi, \varepsilon) = \sup \{|\psi(x) - \psi(y)| :
d(x, y) < \varepsilon\}$ of a real-valued potential $\psi : X \to \mathbb{R}$ at scale
$\varepsilon \in \mathbb{R}$. -/
noncomputable def potentialOsc (ψ : X → ℝ) (ε : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : X, dist x y < ε ∧ r = |ψ x - ψ y|}

/-- Definitional unfolding of `potentialOsc`. -/
lemma potentialOsc_def (ψ : X → ℝ) (ε : ℝ) :
    potentialOsc ψ ε = sSup {r : ℝ | ∃ x y : X, dist x y < ε ∧ r = |ψ x - ψ y|} := by rfl

private lemma bddAbove_potentialOsc_set [CompactSpace X] {ψ : X → ℝ} (hψ : Continuous ψ) (ε : ℝ) :
    BddAbove {r : ℝ | ∃ x y : X, dist x y < ε ∧ r = |ψ x - ψ y|} := by
  rcases isEmpty_or_nonempty X with _ | _
  · refine ⟨0, ?_⟩; rintro _ ⟨x, _, _, _⟩; exact isEmptyElim x
  · obtain ⟨C, hC⟩ := (isCompact_univ.image hψ).isBounded.exists_norm_le
    refine ⟨2 * C, ?_⟩
    rintro r ⟨x, y, _, rfl⟩
    have hx : |ψ x| ≤ C := by simpa [Real.norm_eq_abs] using hC (ψ x) ⟨x, mem_univ x, rfl⟩
    have hy : |ψ y| ≤ C := by simpa [Real.norm_eq_abs] using hC (ψ y) ⟨y, mem_univ y, rfl⟩
    linarith [abs_sub (ψ x) (ψ y)]

/-- `potentialOsc ψ ε` is nonnegative for every potential `ψ : X → ℝ` and scale `ε : ℝ`. -/
theorem potentialOsc_nonneg (ψ : X → ℝ) (ε : ℝ) : 0 ≤ potentialOsc ψ ε := by
  apply Real.sSup_nonneg; rintro _ ⟨_, _, _, rfl⟩; exact abs_nonneg _

/-- Monotonicity of `potentialOsc ψ` in the scale parameter `ε` on a compact space. -/
theorem potentialOsc_mono [CompactSpace X] {ψ : X → ℝ} (hψ : Continuous ψ)
    {ε₁ ε₂ : ℝ} (h12 : ε₁ ≤ ε₂) : potentialOsc ψ ε₁ ≤ potentialOsc ψ ε₂ := by
  rw [potentialOsc_def]
  rcases isEmpty_or_nonempty X with _ | hNE
  · have hemp : {r : ℝ | ∃ x y : X, dist x y < ε₁ ∧ r = |ψ x - ψ y|} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨x, _⟩; exact isEmptyElim x
    rw [hemp, Real.sSup_empty]; exact potentialOsc_nonneg ψ ε₂
  · obtain ⟨x₀⟩ := hNE
    by_cases hε₁ : 0 < ε₁
    · refine csSup_le ⟨0, x₀, x₀, by simp [hε₁], by simp⟩ ?_
      rintro r ⟨x, y, hxy, rfl⟩
      exact le_csSup (bddAbove_potentialOsc_set hψ ε₂) ⟨x, y, hxy.trans_le h12, rfl⟩
    · have hemp : {r : ℝ | ∃ x y : X, dist x y < ε₁ ∧ r = |ψ x - ψ y|} = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨x, y, hxy, _⟩; linarith [dist_nonneg (x := x) (y := y)]
      rw [hemp, Real.sSup_empty]; exact potentialOsc_nonneg ψ ε₂

/-- On a compact pseudometric space, any continuous potential $\psi$ satisfies
$|\psi(x) - \psi(y)| \le \mathrm{Var}(\psi, \varepsilon)$ whenever $d(x, y) < \varepsilon$. -/
theorem abs_sub_le_potentialOsc [CompactSpace X] {ψ : X → ℝ} (hψ : Continuous ψ)
    {x y : X} {ε : ℝ} (hxy : dist x y < ε) :
    |ψ x - ψ y| ≤ potentialOsc ψ ε :=
  le_csSup (bddAbove_potentialOsc_set hψ ε) ⟨x, y, hxy, rfl⟩

/-- Along an open Bowen ball $B_n(x, \varepsilon)$ on a compact pseudometric space, the Birkhoff
sums of a continuous potential $\psi$ vary by at most $n \cdot \mathrm{Var}(\psi, \varepsilon)$. -/
theorem abs_birkhoffSum_sub_le_potentialOsc [CompactSpace X] {f : X → X} {ψ : X → ℝ}
    (hψ : Continuous ψ) {n : ℕ} {x y : X} {ε : ℝ} (hy : y ∈ Dynamics.bowenBall f n x ε) :
    |birkhoffSum f ψ n y - birkhoffSum f ψ n x| ≤ (n : ℝ) * potentialOsc ψ ε := by
  rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range n, |ψ (f^[k] y) - ψ (f^[k] x)|
      ≤ ∑ _k ∈ Finset.range n, potentialOsc ψ ε :=
        Finset.sum_le_sum fun k hk ↦
          abs_sub_le_potentialOsc hψ (Dynamics.mem_bowenBall_iff.mp hy k (Finset.mem_range.mp hk))
    _ = (n : ℝ) * potentialOsc ψ ε := by simp

/-- On a compact pseudometric space, $\mathrm{Var}(\psi, \varepsilon) \to 0$ as
$\varepsilon \to 0^+$ for every continuous potential $\psi : X \to \mathbb{R}$. -/
theorem tendsto_potentialOsc_zero [CompactSpace X] {ψ : X → ℝ} (hψ : Continuous ψ) :
    Tendsto (potentialOsc ψ) (𝓝[>] 0) (𝓝 0) := by
  have huc : UniformContinuous ψ := CompactSpace.uniformContinuous_of_continuous hψ
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc (η / 2) (half_pos hη)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hle : potentialOsc ψ ε ≤ η / 2 := by
    rw [potentialOsc_def]
    rcases isEmpty_or_nonempty X with _ | hNE
    · have hemp : {r : ℝ | ∃ x y : X, dist x y < ε ∧ r = |ψ x - ψ y|} = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨x, _⟩; exact isEmptyElim x
      rw [hemp, Real.sSup_empty]; linarith
    · obtain ⟨x₀⟩ := hNE
      refine csSup_le ⟨0, x₀, x₀, by simp [hε.1], by simp⟩ ?_
      rintro r ⟨x, y, hxy, rfl⟩
      exact (hδ_uc (hxy.trans hε.2)).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (potentialOsc_nonneg ψ ε)]
  linarith

/-- Equivalence between `Dynamics.HasSpecification` and the interval Bowen-distance formulation
requiring `bowenDist f (b j - a j) (f^[a j] y) (x j) < ε` for intervals `a j ≤ b j` separated by
at least `M`. -/
theorem hasSpecification_iff_interval_bowenDist {f : X → X} :
    Dynamics.HasSpecification f ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (a b : Fin k → ℕ),
        (∀ j : Fin k, a j ≤ b j) →
        (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) →
        ∃ y : X, ∀ j : Fin k, Dynamics.bowenDist f (b j - a j) (f^[a j] y) (x j) < ε := by
  rw [Dynamics.hasSpecification_iff_exists_gap]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨M, hM⟩ := h ε hε
    refine ⟨M, fun k hk x a b hab hgap ↦ ?_⟩
    obtain ⟨y, hy⟩ := hM k hk x a b hab hgap
    refine ⟨y, fun j ↦ ?_⟩
    rcases Nat.eq_zero_or_pos (b j - a j) with h0 | hpos
    · rw [h0, Dynamics.bowenDist_zero]; exact hε
    · rw [← Dynamics.mem_bowenBall_iff_bowenDist_lt hpos, Dynamics.mem_bowenBall_iff]
      intro r hr
      have hstep := hy j (a j + r) (Nat.le_add_right _ _) (by have := hab j; omega)
      have hsub : a j + r - a j = r := by omega
      rwa [hsub, add_comm (a j) r, Function.iterate_add_apply] at hstep
  · obtain ⟨M, hM⟩ := h ε hε
    refine ⟨M + 1, fun k hk x a b hab hgap ↦ ?_⟩
    let b' : Fin k → ℕ := fun j ↦ b j + 1
    obtain ⟨y, hy⟩ := hM k hk x a b' (fun j ↦ by have := hab j; dsimp only [b']; omega)
      (fun j hj ↦ by have := hgap j hj; dsimp only [b']; omega)
    refine ⟨y, fun j i hi1 hi2 ↦ ?_⟩
    have hpos : 1 ≤ b' j - a j := by have := hab j; dsimp only [b']; omega
    have hmem := (Dynamics.mem_bowenBall_iff_bowenDist_lt hpos).mpr (hy j)
    have hstep := Dynamics.mem_bowenBall_iff.mp hmem (i - a j) (by dsimp only [b']; omega)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hi1] at hstep

/-- Equivalence between `Dynamics.HasSpecification` and the strict-interval Bowen-distance
formulation (`a j < b j` for all `j : Fin k`). -/
theorem hasSpecification_iff_strict_interval_bowenDist {f : X → X} :
    Dynamics.HasSpecification f ↔
      ∀ ε > 0, ∃ M : ℕ, ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (a b : Fin k → ℕ),
        (∀ j : Fin k, a j < b j) →
        (∀ (j : ℕ) (hj : j + 1 < k), b ⟨j, Nat.lt_of_succ_lt hj⟩ + M ≤ a ⟨j + 1, hj⟩) →
        ∃ y : X, ∀ j : Fin k, Dynamics.bowenDist f (b j - a j) (f^[a j] y) (x j) < ε := by
  rw [Dynamics.hasSpecification_iff_exists_gap]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨M, hM⟩ := h ε hε
    refine ⟨M, fun k hk x a b hab hgap ↦ ?_⟩
    obtain ⟨y, hy⟩ := hM k hk x a b (fun j ↦ (hab j).le) hgap
    refine ⟨y, fun j ↦ ?_⟩
    have hpos : 1 ≤ b j - a j := by have := hab j; omega
    rw [← Dynamics.mem_bowenBall_iff_bowenDist_lt hpos, Dynamics.mem_bowenBall_iff]
    intro r hr
    have hstep := hy j (a j + r) (Nat.le_add_right _ _) (by have := hab j; omega)
    have hsub : a j + r - a j = r := by omega
    rwa [hsub, add_comm (a j) r, Function.iterate_add_apply] at hstep
  · obtain ⟨M, hM⟩ := h ε hε
    refine ⟨M + 1, fun k hk x a b hab hgap ↦ ?_⟩
    let b' : Fin k → ℕ := fun j ↦ b j + 1
    obtain ⟨y, hy⟩ := hM k hk x a b' (fun j ↦ by have := hab j; dsimp only [b']; omega)
      (fun j hj ↦ by have := hgap j hj; dsimp only [b']; omega)
    refine ⟨y, fun j i hi1 hi2 ↦ ?_⟩
    have hpos : 1 ≤ b' j - a j := by have := hab j; dsimp only [b']; omega
    have hmem := (Dynamics.mem_bowenBall_iff_bowenDist_lt hpos).mpr (hy j)
    have hstep := Dynamics.mem_bowenBall_iff.mp hmem (i - a j) (by dsimp only [b']; omega)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hi1] at hstep

end OscillationAndSpecification

/-! ## Section 2: Bowen Metric Mean Dimension with Potential -/

section PotWeight

variable {X : Type*}

/-- Exponential Carathéodory–Pesin potential weight
$\exp(-s n + S_n \psi(x) \log(1 / \varepsilon))$ in `ℝ≥0∞`. -/
noncomputable def potWeight (f : X → X) (ε s : ℝ) (ψ : X → ℝ) (x : X) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-s * (n : ℝ) + birkhoffSum f ψ n x * Real.log (1 / ε)))

/-- Definitional unfolding of `potWeight`. -/
lemma potWeight_def (f : X → X) (ε s : ℝ) (ψ : X → ℝ) (x : X) (n : ℕ) :
    potWeight f ε s ψ x n =
      ENNReal.ofReal (Real.exp (-s * (n : ℝ) + birkhoffSum f ψ n x * Real.log (1 / ε))) := by rfl

/-- Multiplicative parameter shift identity for `potWeight`. -/
theorem potWeight_mul_factor (f : X → X) (ε s₁ s₂ : ℝ) (ψ : X → ℝ) (x : X) (n : ℕ) :
    potWeight f ε s₂ ψ x n =
      ENNReal.ofReal (Real.exp (-(s₂ - s₁) * (n : ℝ))) * potWeight f ε s₁ ψ x n := by
  simp only [potWeight, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2; ring

/-- Antitonicity of `potWeight` in `s`. -/
theorem potWeight_anti_exp (f : X → X) (ε : ℝ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (ψ : X → ℝ)
    (x : X) (n : ℕ) : potWeight f ε s₂ ψ x n ≤ potWeight f ε s₁ ψ x n := by
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hmul : -s₂ * (n : ℝ) ≤ -s₁ * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (neg_le_neg hs) n.cast_nonneg
  linarith

/-- Constant-shift identity for `potWeight`. -/
theorem potWeight_add_const (f : X → X) (ε s : ℝ) (ψ : X → ℝ) (c : ℝ) (x : X) (n : ℕ) :
    potWeight f ε s (fun y ↦ ψ y + c) x n =
      potWeight f ε (s - c * Real.log (1 / ε)) ψ x n := by
  have hsum : birkhoffSum f (fun y ↦ ψ y + c) n x = birkhoffSum f ψ n x + (n : ℝ) * c := by
    simp [birkhoffSum, Finset.sum_add_distrib]
  rw [potWeight_def, potWeight_def, hsum]
  congr 2; ring

end PotWeight

section BowenPotential

variable {X : Type*} [PseudoMetricSpace X]

private lemma tendsto_exp_neg_mul_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-δ * (n : ℝ)))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  exact (ENNReal.continuous_ofReal.tendsto 0).comp <| Real.tendsto_exp_atBot.comp <|
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_natCast_atTop_atTop

/-- Bowen Carathéodory premeasure with potential $m_{N, \varepsilon}(f, Z, s, d, \psi)$: infimum
over countable covers $\{(x_i, n_i)\}_{i \in I}$ of $Z$ by $(n_i, \varepsilon)$-Bowen balls with
$n_i \ge N$ of $\sum_{(x_i, n_i) \in I} \exp(-s n_i + S_{n_i}\psi(x_i) \log(1/\varepsilon))$. -/
noncomputable def bowenPotPremeasure (f : X → X) (Z : Set X) (N : ℕ) (ε s : ℝ)
    (ψ : X → ℝ) : ℝ≥0∞ :=
  ⨅ (I : Set (X × ℕ)) (_ : I.Countable) (_ : ∀ p ∈ I, N ≤ p.2)
    (_ : Z ⊆ ⋃ p ∈ I, Dynamics.bowenBall f p.2 p.1 ε),
      ∑' p : I, potWeight f ε s ψ p.1.1 p.1.2

/-- Definitional unfolding of `bowenPotPremeasure`. -/
lemma bowenPotPremeasure_def (f : X → X) (Z : Set X) (N : ℕ) (ε s : ℝ) (ψ : X → ℝ) :
    bowenPotPremeasure f Z N ε s ψ =
      ⨅ (I : Set (X × ℕ)) (_ : I.Countable) (_ : ∀ p ∈ I, N ≤ p.2)
        (_ : Z ⊆ ⋃ p ∈ I, Dynamics.bowenBall f p.2 p.1 ε),
          ∑' p : I, potWeight f ε s ψ p.1.1 p.1.2 := by rfl

/-- Upper bound on `bowenPotPremeasure` from any countable admissible cover. -/
theorem bowenPotPremeasure_le_tsum {f : X → X} {Z : Set X} {N : ℕ} {ε s : ℝ} {ψ : X → ℝ}
    {I : Set (X × ℕ)} (hI : I.Countable) (hN : ∀ p ∈ I, N ≤ p.2)
    (hcov : Z ⊆ ⋃ p ∈ I, Dynamics.bowenBall f p.2 p.1 ε) :
    bowenPotPremeasure f Z N ε s ψ ≤ ∑' p : I, potWeight f ε s ψ p.1.1 p.1.2 :=
  iInf_le_of_le I (iInf_le_of_le hI (iInf₂_le hN hcov))

/-- Bowen Carathéodory outer-type measure with potential
$m_\varepsilon(f, Z, s, d, \psi) = \sup_{N \in \mathbb{N}} m_{N+1, \varepsilon}(f, Z, s, d, \psi)$.
-/
noncomputable def bowenPotMeasure (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, bowenPotPremeasure f Z (N + 1) ε s ψ

/-- Definitional unfolding of `bowenPotMeasure`. -/
lemma bowenPotMeasure_def (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) :
    bowenPotMeasure f Z ε s ψ = ⨆ N : ℕ, bowenPotPremeasure f Z (N + 1) ε s ψ := by rfl

/-- Monotonicity of `N ↦ bowenPotPremeasure f Z N ε s ψ` in the horizon `N`. -/
theorem bowenPotPremeasure_monotone (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) :
    Monotone fun N ↦ bowenPotPremeasure f Z N ε s ψ := fun _ _ hMN ↦
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hN ↦ ⟨fun p hp ↦ hMN.trans (hN p hp), le_rfl⟩

/-- `bowenPotMeasure` equals the unrestricted supremum `⨆ N : ℕ, bowenPotPremeasure f Z N ε s ψ`. -/
theorem bowenPotMeasure_eq_iSup (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) :
    bowenPotMeasure f Z ε s ψ = ⨆ N : ℕ, bowenPotPremeasure f Z N ε s ψ := by
  refine le_antisymm (iSup_le fun N ↦ le_iSup (fun M ↦ bowenPotPremeasure f Z M ε s ψ) (N + 1)) ?_
  refine iSup_le fun N ↦ (bowenPotPremeasure_monotone f Z ε s ψ (Nat.le_succ N)).trans
    (le_iSup (fun M ↦ bowenPotPremeasure f Z (M + 1) ε s ψ) N)

/-- Convergence $\lim_{N \to \infty} m_{N, \varepsilon}(f, Z, s, d, \psi) =
m_\varepsilon(f, Z, s, d, \psi)$. -/
theorem tendsto_bowenPotPremeasure (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) :
    Tendsto (fun N ↦ bowenPotPremeasure f Z N ε s ψ) atTop (𝓝 (bowenPotMeasure f Z ε s ψ)) := by
  rw [bowenPotMeasure_eq_iSup]
  exact tendsto_atTop_iSup (bowenPotPremeasure_monotone f Z ε s ψ)

/-- Subset monotonicity of `bowenPotPremeasure`. -/
theorem bowenPotPremeasure_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (N : ℕ) (ε s : ℝ) (ψ : X → ℝ) :
    bowenPotPremeasure f Z₁ N ε s ψ ≤ bowenPotPremeasure f Z₂ N ε s ψ :=
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono' fun hc ↦ ⟨hZ.trans hc, le_rfl⟩

/-- Subset monotonicity of `bowenPotMeasure`. -/
theorem bowenPotMeasure_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (ε s : ℝ) (ψ : X → ℝ) :
    bowenPotMeasure f Z₁ ε s ψ ≤ bowenPotMeasure f Z₂ ε s ψ :=
  iSup_mono fun N ↦ bowenPotPremeasure_mono_subset hZ (N + 1) ε s ψ

/-- Antitonicity of `bowenPotPremeasure` in the parameter `s`. -/
theorem bowenPotPremeasure_anti_exp (f : X → X) (Z : Set X) (N : ℕ) (ε : ℝ) (ψ : X → ℝ) :
    Antitone fun s ↦ bowenPotPremeasure f Z N ε s ψ := fun _ _ hs ↦
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    tsum_le_tsum fun p ↦ potWeight_anti_exp f ε hs ψ p.1.1 p.1.2

/-- Antitonicity of `bowenPotMeasure` in the parameter `s`. -/
theorem bowenPotMeasure_anti_exp (f : X → X) (Z : Set X) (ε : ℝ) (ψ : X → ℝ) :
    Antitone fun s ↦ bowenPotMeasure f Z ε s ψ := fun _ _ hs ↦
  iSup_mono fun N ↦ bowenPotPremeasure_anti_exp f Z (N + 1) ε ψ hs

/-- On the empty set, `bowenPotPremeasure` vanishes identically. -/
@[simp] theorem bowenPotPremeasure_empty (f : X → X) (N : ℕ) (ε s : ℝ) (ψ : X → ℝ) :
    bowenPotPremeasure f ∅ N ε s ψ = 0 :=
  nonpos_iff_eq_zero.mp <|
    (bowenPotPremeasure_le_tsum (I := ∅) countable_empty (by simp) (empty_subset _)).trans_eq
      (by simp)

/-- On the empty set, `bowenPotMeasure` vanishes identically. -/
@[simp] theorem bowenPotMeasure_empty (f : X → X) (ε s : ℝ) (ψ : X → ℝ) :
    bowenPotMeasure f ∅ ε s ψ = 0 := by simp [bowenPotMeasure_def]

/-- Carathéodory jump property for `bowenPotMeasure`: if `s₁ < s₂` and
`bowenPotMeasure f Z ε s₁ ψ < ⊤`, then `bowenPotMeasure f Z ε s₂ ψ = 0`. -/
theorem bowenPotMeasure_eq_zero_of_lt_top {f : X → X} {Z : Set X} {ε s₁ s₂ : ℝ} {ψ : X → ℝ}
    (hs : s₁ < s₂) (hfin : bowenPotMeasure f Z ε s₁ ψ < ⊤) :
    bowenPotMeasure f Z ε s₂ ψ = 0 := by
  have hbound : ∀ N : ℕ, bowenPotPremeasure f Z (N + 1) ε s₂ ψ ≤
      ENNReal.ofReal (Real.exp (-(s₂ - s₁) * ((N + 1 : ℕ) : ℝ))) *
        bowenPotMeasure f Z ε s₁ ψ := fun N ↦ by
    let cN : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(s₂ - s₁) * ((N + 1 : ℕ) : ℝ)))
    have hc0 : cN ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hpre : bowenPotPremeasure f Z (N + 1) ε s₂ ψ ≤
        cN * bowenPotPremeasure f Z (N + 1) ε s₁ ψ := by
      rw [mul_comm, ← ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top]
      refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hN ↦ le_iInf fun hcov ↦ ?_
      rw [ENNReal.div_le_iff hc0 ENNReal.ofReal_ne_top, mul_comm, ← ENNReal.tsum_mul_left]
      refine (bowenPotPremeasure_le_tsum hI hN hcov).trans (tsum_le_tsum fun p ↦ ?_)
      rw [potWeight_mul_factor f ε s₁ s₂ ψ p.1.1 p.1.2]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (hN p.1 p.2))
          (neg_nonpos.mpr (sub_pos.mpr hs).le)))) _
    exact hpre.trans (mul_le_mul_right (le_iSup (fun n ↦ bowenPotPremeasure f Z (n + 1) ε s₁ ψ) N)
      _)
  have hlim : Tendsto (fun N : ℕ ↦
      ENNReal.ofReal (Real.exp (-(s₂ - s₁) * ((N + 1 : ℕ) : ℝ))) * bowenPotMeasure f Z ε s₁ ψ)
      atTop (𝓝 0) := by
    have hexp := (tendsto_exp_neg_mul_zero (sub_pos.mpr hs)).comp (tendsto_add_atTop_nat 1)
    simpa [zero_mul] using ENNReal.Tendsto.mul_const hexp (Or.inr hfin.ne)
  exact nonpos_iff_eq_zero.mp <| le_of_tendsto_of_tendsto
    (tendsto_atTop_iSup (fun m n hmn ↦ bowenPotPremeasure_monotone f Z ε s₂ ψ
      (Nat.add_le_add_right hmn 1))) hlim (Eventually.of_forall hbound)

/-- Critical Carathéodory parameter $M_\varepsilon(f, Z, d, \psi) =
\inf \{s \in \mathbb{R} : m_\varepsilon(f, Z, s, d, \psi) = 0\} \in \overline{\mathbb{R}}$. -/
noncomputable def bowenPotCrit (f : X → X) (Z : Set X) (ε : ℝ) (ψ : X → ℝ) : EReal :=
  sInf {(s : EReal) | (s : ℝ) (_ : bowenPotMeasure f Z ε s ψ = 0)}

/-- Definitional unfolding of `bowenPotCrit`. -/
lemma bowenPotCrit_def (f : X → X) (Z : Set X) (ε : ℝ) (ψ : X → ℝ) :
    bowenPotCrit f Z ε ψ =
      sInf {(s : EReal) | (s : ℝ) (_ : bowenPotMeasure f Z ε s ψ = 0)} := by rfl

/-- Unconditional equivalence $M_\varepsilon(f, Z, d, \psi) =
\sup \{s \in \mathbb{R} : m_\varepsilon(f, Z, s, d, \psi) = \infty\}$ for all $Z \subseteq X$. -/
theorem bowenPotCrit_eq_sSup_top (f : X → X) (Z : Set X) (ε : ℝ) (ψ : X → ℝ) :
    bowenPotCrit f Z ε ψ = sSup {(s : EReal) | (s : ℝ) (_ : bowenPotMeasure f Z ε s ψ = ⊤)} :=
  crit_eq_sSup_top fun _ _ hs hfin ↦ bowenPotMeasure_eq_zero_of_lt_top hs hfin

/-- Subset monotonicity of `bowenPotCrit`. -/
theorem bowenPotCrit_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (ε : ℝ) (ψ : X → ℝ) : bowenPotCrit f Z₁ ε ψ ≤ bowenPotCrit f Z₂ ε ψ := by
  refine sInf_le_sInf ?_
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, nonpos_iff_eq_zero.mp ((bowenPotMeasure_mono_subset hZ ε s ψ).trans_eq hs), rfl⟩

/-- Above the critical threshold `bowenPotCrit f Z ε ψ < s`, `bowenPotMeasure` vanishes. -/
theorem bowenPotMeasure_eq_zero_of_gt {f : X → X} {Z : Set X} {ε s : ℝ} {ψ : X → ℝ}
    (hs : bowenPotCrit f Z ε ψ < (s : EReal)) : bowenPotMeasure f Z ε s ψ = 0 := by
  rw [bowenPotCrit_def, sInf_lt_iff] at hs
  obtain ⟨_, ⟨t, ht0, rfl⟩, hts⟩ := hs
  exact nonpos_iff_eq_zero.mp
    ((bowenPotMeasure_anti_exp f Z ε ψ (EReal.coe_lt_coe_iff.mp hts).le).trans_eq ht0)

/-- Below the critical threshold `s < bowenPotCrit f Z ε ψ`, `bowenPotMeasure` is `⊤`. -/
theorem bowenPotMeasure_eq_top_of_lt {f : X → X} {Z : Set X} {ε s : ℝ} {ψ : X → ℝ}
    (hs : (s : EReal) < bowenPotCrit f Z ε ψ) : bowenPotMeasure f Z ε s ψ = ⊤ := by
  rw [bowenPotCrit_eq_sSup_top, lt_sSup_iff] at hs
  obtain ⟨_, ⟨t, ht_top, rfl⟩, hst⟩ := hs
  exact top_unique (ht_top ▸ bowenPotMeasure_anti_exp f Z ε ψ (EReal.coe_lt_coe_iff.mp hst).le)

/-- Whenever `bowenPotMeasure f Z ε s ψ ≠ 0`, `(s : EReal) ≤ bowenPotCrit f Z ε ψ`. -/
theorem le_bowenPotCrit_of_ne_zero {f : X → X} {Z : Set X} {ε s : ℝ} {ψ : X → ℝ}
    (hne : bowenPotMeasure f Z ε s ψ ≠ 0) : (s : EReal) ≤ bowenPotCrit f Z ε ψ := by
  by_contra! hlt
  exact hne (bowenPotMeasure_eq_zero_of_gt hlt)

/-- On the empty set, `bowenPotCrit` equals `⊥`. -/
@[simp] theorem bowenPotCrit_empty (f : X → X) (ε : ℝ) (ψ : X → ℝ) :
    bowenPotCrit f ∅ ε ψ = ⊥ := by rw [bowenPotCrit_eq_sSup_top]; simp

/-- Bowen upper metric mean dimension with potential
$\overline{\mathrm{mdim}}_M^B(f, Z, d, \psi) =
\limsup_{\varepsilon \to 0^+} M_\varepsilon(f, Z, d, \psi) / \log(1 / \varepsilon)$. -/
noncomputable def bowenUpperMetricMeanDimPot (f : X → X) (Z : Set X) (ψ : X → ℝ) : EReal :=
  limsup (fun ε : ℝ ↦ bowenPotCrit f Z ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0)

/-- Definitional unfolding of `bowenUpperMetricMeanDimPot`. -/
lemma bowenUpperMetricMeanDimPot_def (f : X → X) (Z : Set X) (ψ : X → ℝ) :
    bowenUpperMetricMeanDimPot f Z ψ =
      limsup (fun ε : ℝ ↦ bowenPotCrit f Z ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by rfl

/-- Bowen lower metric mean dimension with potential
$\underline{\mathrm{mdim}}_M^B(f, Z, d, \psi) =
\liminf_{\varepsilon \to 0^+} M_\varepsilon(f, Z, d, \psi) / \log(1 / \varepsilon)$. -/
noncomputable def bowenLowerMetricMeanDimPot (f : X → X) (Z : Set X) (ψ : X → ℝ) : EReal :=
  liminf (fun ε : ℝ ↦ bowenPotCrit f Z ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0)

/-- Definitional unfolding of `bowenLowerMetricMeanDimPot`. -/
lemma bowenLowerMetricMeanDimPot_def (f : X → X) (Z : Set X) (ψ : X → ℝ) :
    bowenLowerMetricMeanDimPot f Z ψ =
      liminf (fun ε : ℝ ↦ bowenPotCrit f Z ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by rfl

/-- Subset monotonicity of `bowenUpperMetricMeanDimPot`. -/
theorem bowenUpperMetricMeanDimPot_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (ψ : X → ℝ) : bowenUpperMetricMeanDimPot f Z₁ ψ ≤ bowenUpperMetricMeanDimPot f Z₂ ψ := by
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (log_one_div_pos hε.1 hε.2).le)
    (bowenPotCrit_mono_subset hZ ε ψ)

/-- Subset monotonicity of `bowenLowerMetricMeanDimPot`. -/
theorem bowenLowerMetricMeanDimPot_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (ψ : X → ℝ) : bowenLowerMetricMeanDimPot f Z₁ ψ ≤ bowenLowerMetricMeanDimPot f Z₂ ψ := by
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (log_one_div_pos hε.1 hε.2).le)
    (bowenPotCrit_mono_subset hZ ε ψ)

/-- `bowenLowerMetricMeanDimPot f Z ψ ≤ bowenUpperMetricMeanDimPot f Z ψ` for all `Z` and `ψ`. -/
theorem bowenLowerMetricMeanDimPot_le_bowenUpperMetricMeanDimPot (f : X → X) (Z : Set X)
    (ψ : X → ℝ) : bowenLowerMetricMeanDimPot f Z ψ ≤ bowenUpperMetricMeanDimPot f Z ψ :=
  liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)

private lemma bowenPotMeasure_zero_eq (f : X → X) (Z : Set X) (ε s : ℝ) :
    bowenPotMeasure f Z ε s 0 = Dynamics.bowenCarathMeasure f Z s ε := by
  rw [bowenPotMeasure_eq_iSup, Dynamics.bowenCarathMeasure_def]
  congr 1 with N
  have hw : ∀ x n, potWeight f ε s 0 x n = ENNReal.ofReal (Real.exp (-s * (n : ℝ))) := fun x n ↦ by
    have hb : birkhoffSum f (0 : X → ℝ) n x = 0 := by simp [birkhoffSum]
    rw [potWeight_def, hb, zero_mul, add_zero]
  simp only [bowenPotPremeasure_def, Dynamics.bowenCarathPremeasure_def, hw]

/-- When $Z \neq \emptyset$ and $\psi = 0$, `bowenPotCrit f Z ε 0` equals
`Dynamics.bowenCarathScaleEntropy f Z ε` coerced to `EReal`. -/
theorem bowenPotCrit_zero_eq_of_nonempty (f : X → X) {Z : Set X} (hZ : Z.Nonempty) (ε : ℝ) :
    bowenPotCrit f Z ε 0 = (Dynamics.bowenCarathScaleEntropy f Z ε : EReal) := by
  rw [bowenPotCrit_def, Dynamics.bowenCarathScaleEntropy_def]
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    rcases eq_top_or_lt_top y with rfl | _
    · exact le_top
    have hy_nn : (0 : EReal) ≤ y := (EReal.coe_ennreal_nonneg _).trans hy.le
    have hy_eq : (y.toENNReal : EReal) = y := EReal.coe_toENNReal hy_nn
    rw [← hy_eq, EReal.coe_ennreal_lt_coe_ennreal_iff, iInf_lt_iff] at hy
    obtain ⟨s, hs⟩ := hy
    rw [iInf_lt_iff] at hs
    obtain ⟨hs0, hsy⟩ := hs
    have hm0 : bowenPotMeasure f Z ε (s : ℝ) 0 = 0 := by rwa [bowenPotMeasure_zero_eq]
    have hle1 : sInf {(t : EReal) | (t : ℝ) (_ : bowenPotMeasure f Z ε t 0 = 0)} ≤
        ((s : ℝ) : EReal) := sInf_le ⟨(s : ℝ), hm0, rfl⟩
    have hle2 : ((s : ℝ) : EReal) ≤ y := by
      rw [← hy_eq, ← EReal.coe_nnreal_eq_coe_real]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsy.le
    exact hle1.trans hle2
  · refine le_sInf ?_
    rintro _ ⟨s, hs0, rfl⟩
    rw [bowenPotMeasure_zero_eq] at hs0
    have hs_nonneg : 0 ≤ s := by
      by_contra! hs_neg
      have htop := Dynamics.bowenCarathMeasure_eq_top_of_neg (f := f) hZ hs_neg ε
      rw [hs0] at htop; exact zero_ne_top htop
    lift s to ℝ≥0 using hs_nonneg
    rw [← EReal.coe_nnreal_eq_coe_real]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf₂_le s hs0)

private lemma coe_div_log_eq (a : ℝ≥0∞) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    (a : EReal) / (Real.log (1 / ε) : EReal) =
      ((a / ENNReal.ofReal (-Real.log ε) : ℝ≥0∞) : EReal) := by
  have hd : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg h0 h1)
  have hlog : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  rw [hlog]
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, EReal.coe_ennreal_top,
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hd) (EReal.coe_ne_top _)]
  · rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_div_of_pos hd,
      EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
      EReal.coe_ennreal_ofReal, max_eq_left (div_nonneg ENNReal.toReal_nonneg hd.le),
      EReal.coe_div]

/-- When $Z \neq \emptyset$ and $\psi = 0$, `bowenUpperMetricMeanDimPot f Z 0` coincides with
`Dynamics.bowenUpperMetricMeanDim f Z` coerced to `EReal`. -/
theorem bowenUpperMetricMeanDimPot_zero {f : X → X} {Z : Set X} (hZ : Z.Nonempty) :
    bowenUpperMetricMeanDimPot f Z 0 = (Dynamics.bowenUpperMetricMeanDim f Z : EReal) := by
  rw [bowenUpperMetricMeanDimPot_def, Dynamics.bowenUpperMetricMeanDim_def,
    ← limsup_coe_ennreal_eq]
  refine limsup_congr ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [bowenPotCrit_zero_eq_of_nonempty f hZ ε, coe_div_log_eq _ hε.1 hε.2]

/-- When $Z \neq \emptyset$ and $\psi = 0$, `bowenLowerMetricMeanDimPot f Z 0` coincides with
`Dynamics.bowenLowerMetricMeanDim f Z` coerced to `EReal`. -/
theorem bowenLowerMetricMeanDimPot_zero {f : X → X} {Z : Set X} (hZ : Z.Nonempty) :
    bowenLowerMetricMeanDimPot f Z 0 = (Dynamics.bowenLowerMetricMeanDim f Z : EReal) := by
  rw [bowenLowerMetricMeanDimPot_def, Dynamics.bowenLowerMetricMeanDim_def,
    ← liminf_coe_ennreal_eq]
  refine liminf_congr ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [bowenPotCrit_zero_eq_of_nonempty f hZ ε, coe_div_log_eq _ hε.1 hε.2]

/-- Constant-shift identity for `bowenPotPremeasure`. -/
theorem bowenPotPremeasure_add_const (f : X → X) (Z : Set X) (N : ℕ) (ε s : ℝ)
    (ψ : X → ℝ) (c : ℝ) :
    bowenPotPremeasure f Z N ε s (fun x ↦ ψ x + c) =
      bowenPotPremeasure f Z N ε (s - c * Real.log (1 / ε)) ψ := by
  simp only [bowenPotPremeasure_def, potWeight_add_const]

/-- Constant-shift identity for `bowenPotMeasure`. -/
theorem bowenPotMeasure_add_const (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) (c : ℝ) :
    bowenPotMeasure f Z ε s (fun x ↦ ψ x + c) =
      bowenPotMeasure f Z ε (s - c * Real.log (1 / ε)) ψ := by
  simp only [bowenPotMeasure_def, bowenPotPremeasure_add_const]

/-- Constant-shift identity for `bowenPotCrit` on any subset $Z \subseteq X$. -/
theorem bowenPotCrit_add_const (f : X → X) (Z : Set X) (ε : ℝ) (ψ : X → ℝ) (c : ℝ) :
    bowenPotCrit f Z ε (fun x ↦ ψ x + c) =
      bowenPotCrit f Z ε ψ + ((c * Real.log (1 / ε) : ℝ) : EReal) := by
  let k : ℝ := c * Real.log (1 / ε)
  let S₁ := {(s : EReal) | (s : ℝ) (_ : bowenPotMeasure f Z ε s (fun x ↦ ψ x + c) = 0)}
  let S₂ := {(s' : EReal) | (s' : ℝ) (_ : bowenPotMeasure f Z ε s' ψ = 0)}
  change sInf S₁ = addRealOrderIso k (sInf S₂)
  rw [← orderIso_sInf_image]
  congr 1; ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [bowenPotMeasure_add_const] at hs
    refine ⟨((s - k : ℝ) : EReal), ⟨s - k, hs, rfl⟩, ?_⟩
    change ((s - k : ℝ) : EReal) + (k : EReal) = (s : EReal)
    rw [← EReal.coe_add, sub_add_cancel]
  · rintro ⟨_, ⟨s', hs', rfl⟩, rfl⟩
    refine ⟨s' + k, ?_, EReal.coe_add s' k⟩
    rw [bowenPotMeasure_add_const]; simpa [k, add_sub_cancel_right] using hs'

/-- Constant-shift covariance of `bowenUpperMetricMeanDimPot`: adding a real constant `c` to the
potential shifts the Bowen upper metric mean dimension with potential by `(c : EReal)`. -/
theorem bowenUpperMetricMeanDimPot_add_const (f : X → X) (Z : Set X) (ψ : X → ℝ) (c : ℝ) :
    bowenUpperMetricMeanDimPot f Z (fun x ↦ ψ x + c) =
      bowenUpperMetricMeanDimPot f Z ψ + (c : EReal) :=
  limsup_div_log_add_const (fun ε ↦ bowenPotCrit f Z ε ψ)
    (fun ε ↦ bowenPotCrit f Z ε (fun x ↦ ψ x + c)) c
    (fun ε _ ↦ bowenPotCrit_add_const f Z ε ψ c)

/-- Constant-shift covariance of `bowenLowerMetricMeanDimPot`: adding a real constant `c` to the
potential shifts the Bowen lower metric mean dimension with potential by `(c : EReal)`. -/
theorem bowenLowerMetricMeanDimPot_add_const (f : X → X) (Z : Set X) (ψ : X → ℝ) (c : ℝ) :
    bowenLowerMetricMeanDimPot f Z (fun x ↦ ψ x + c) =
      bowenLowerMetricMeanDimPot f Z ψ + (c : EReal) :=
  liminf_div_log_add_const (fun ε ↦ bowenPotCrit f Z ε ψ)
    (fun ε ↦ bowenPotCrit f Z ε (fun x ↦ ψ x + c)) c
    (fun ε _ ↦ bowenPotCrit_add_const f Z ε ψ c)

/-- Countable subadditivity of `bowenPotPremeasure` on `⋃ n : ℕ, A n`. -/
theorem bowenPotPremeasure_iUnion_le (f : X → X) (A : ℕ → Set X) (N : ℕ) (ε s : ℝ) (ψ : X → ℝ) :
    bowenPotPremeasure f (⋃ n : ℕ, A n) N ε s ψ ≤
      ∑' n : ℕ, bowenPotPremeasure f (A n) N ε s ψ := by
  by_cases htop : (∑' n : ℕ, bowenPotPremeasure f (A n) N ε s ψ) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hex : ∀ n : ℕ, ∃ I : Set (X × ℕ), I.Countable ∧ (∀ p ∈ I, N ≤ p.2) ∧
      A n ⊆ ⋃ p ∈ I, Dynamics.bowenBall f p.2 p.1 ε ∧
      (∑' p : I, potWeight f ε s ψ p.1.1 p.1.2) ≤
        bowenPotPremeasure f (A n) N ε s ψ + (δ : ℝ≥0∞) / 2 ^ (n + 1) := fun n ↦ by
    have hpos_n : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) / 2 ^ (n + 1) :=
      ENNReal.div_pos (ENNReal.coe_pos.mpr hδ).ne' (ENNReal.pow_ne_top (by norm_num))
    have hpre_ne_top : bowenPotPremeasure f (A n) N ε s ψ ≠ ⊤ :=
      ne_top_of_le_ne_top htop (le_tsum (fun m ↦ bowenPotPremeasure f (A m) N ε s ψ) n)
    have hlt := ENNReal.lt_add_right hpre_ne_top hpos_n.ne'
    rw [bowenPotPremeasure_def] at hlt; simp only [iInf_lt_iff] at hlt
    obtain ⟨I, hI, hIN, hIcov, hsum⟩ := hlt
    exact ⟨I, hI, hIN, hIcov, hsum.le⟩
  choose I hI_cnt hI_N hI_cov hI_sum using hex
  let J : Set (X × ℕ) := ⋃ n : ℕ, I n
  let w : X × ℕ → ℝ≥0∞ := fun q ↦ potWeight f ε s ψ q.1 q.2
  have hJ_cov : (⋃ n : ℕ, A n) ⊆ ⋃ p ∈ J, Dynamics.bowenBall f p.2 p.1 ε :=
    iUnion_subset fun n _ hz ↦ let ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (hI_cov n hz)
      mem_iUnion₂.mpr ⟨p, mem_iUnion.mpr ⟨n, hp⟩, hzp⟩
  calc bowenPotPremeasure f (⋃ n : ℕ, A n) N ε s ψ
      ≤ ∑' p : J, w p.1 :=
        bowenPotPremeasure_le_tsum (countable_iUnion hI_cnt)
          (fun p hp ↦ let ⟨n, hpn⟩ := mem_iUnion.mp hp; hI_N n p hpn) hJ_cov
    _ ≤ ∑' p : X × ℕ, ∑' m : ℕ, (I m).indicator w p := by
        rw [tsum_subtype J w]
        refine tsum_le_tsum fun p ↦ ?_
        by_cases hp : p ∈ J
        · obtain ⟨n, hpn⟩ := mem_iUnion.mp hp
          rw [indicator_of_mem hp]
          exact (le_of_eq (indicator_of_mem hpn w).symm).trans
            (le_tsum (fun m ↦ (I m).indicator w p) n)
        · simp [hp]
    _ = ∑' n : ℕ, ∑' p : I n, w p.1 := by
        rw [tsum_comm]
        exact tsum_congr fun n ↦ (tsum_subtype (I n) w).symm
    _ ≤ ∑' n : ℕ, (bowenPotPremeasure f (A n) N ε s ψ + (δ : ℝ≥0∞) / 2 ^ (n + 1)) :=
        tsum_le_tsum hI_sum
    _ = (∑' n : ℕ, bowenPotPremeasure f (A n) N ε s ψ) + (δ : ℝ≥0∞) := by
        rw [tsum_add, tsum_half_pow_mul]

/-- Countable subadditivity of `bowenPotMeasure` on `⋃ n : ℕ, A n`. -/
theorem bowenPotMeasure_iUnion_le (f : X → X) (A : ℕ → Set X) (ε s : ℝ) (ψ : X → ℝ) :
    bowenPotMeasure f (⋃ n : ℕ, A n) ε s ψ ≤ ∑' n : ℕ, bowenPotMeasure f (A n) ε s ψ :=
  iSup_le fun N ↦ (bowenPotPremeasure_iUnion_le f A (N + 1) ε s ψ).trans
    (tsum_le_tsum fun n ↦ le_iSup (fun M ↦ bowenPotPremeasure f (A n) (M + 1) ε s ψ) N)

/-- Countable-union stability of the critical Bowen Carathéodory parameter:
$M_\varepsilon(f, \bigcup_{n \in \mathbb{N}} A_n, d, \psi) =
\sup_{n \in \mathbb{N}} M_\varepsilon(f, A_n, d, \psi)$. -/
theorem bowenPotCrit_iUnion (f : X → X) (A : ℕ → Set X) (ε : ℝ) (ψ : X → ℝ) :
    bowenPotCrit f (⋃ n : ℕ, A n) ε ψ = ⨆ n : ℕ, bowenPotCrit f (A n) ε ψ := by
  refine le_antisymm ?_ (iSup_le fun n ↦ bowenPotCrit_mono_subset (subset_iUnion A n) ε ψ)
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  rcases eq_top_or_lt_top y with rfl | _
  · exact le_top
  obtain ⟨t, ht_gt, ht_lt⟩ := EReal.exists_between_coe_real hy
  have hm0 : ∀ n : ℕ, bowenPotMeasure f (A n) ε t ψ = 0 := fun n ↦
    bowenPotMeasure_eq_zero_of_gt ((le_iSup (fun k ↦ bowenPotCrit f (A k) ε ψ) n).trans_lt ht_gt)
  have hunion0 : bowenPotMeasure f (⋃ n : ℕ, A n) ε t ψ = 0 :=
    nonpos_iff_eq_zero.mp ((bowenPotMeasure_iUnion_le f A ε t ψ).trans_eq (by simp [hm0]))
  have hle : bowenPotCrit f (⋃ n : ℕ, A n) ε ψ ≤ (t : EReal) :=
    sInf_le (s := {(s : EReal) | (s : ℝ) (_ : bowenPotMeasure f (⋃ n : ℕ, A n) ε s ψ = 0)})
      ⟨t, hunion0, rfl⟩
  exact hle.trans ht_lt.le

end BowenPotential

/-! ## Section 3: Generalized Pressure Distribution Principle -/

section OpenBowenBall

private lemma isOpen_bowenBall_of_continuous {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hf : Continuous f) (n : ℕ) (x : X) (r : ℝ) : IsOpen (Dynamics.bowenBall f n x r) := by
  have heq : Dynamics.bowenBall f n x r =
      ⋂ k ∈ Finset.range n, f^[k] ⁻¹' Metric.ball (f^[k] x) r := by
    ext y; simp [Dynamics.mem_bowenBall_iff, Metric.mem_ball]
  rw [heq]
  exact isOpen_biInter_finset fun k _ ↦ (hf.iterate k).isOpen_preimage _ Metric.isOpen_ball

end OpenBowenBall

section PressureDistributionPrinciple

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Generalized Pressure Distribution Principle** (exact scale `ε / 2` version):
if `f : X → X` is continuous, `μs : ℕ → ProbabilityMeasure X` has a weak* cluster point `ν`
assigning positive outer measure `0 < (ν : Measure X) Z` to `Z ⊆ X`, and there exist `C > 0` and
`N : ℕ` such that for every `n ≥ N` and `x : X` with `(bowenBall f n x (ε / 2) ∩ Z).Nonempty`,
`limsup (fun k ↦ (μs k : Measure X) (bowenBall f n x (ε / 2))) atTop` is at most
`C * potWeight f (ε / 2) s ψ x n`, then `(s : EReal) ≤ bowenPotCrit f Z (ε / 2) ψ`. -/
theorem le_bowenPotCrit_of_limsup_measure_bowenBall_le {f : X → X} (hf : Continuous f)
    {Z : Set X} {ε s C : ℝ} (hC : 0 < C) {ψ : X → ℝ}
    {μs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hcluster : MapClusterPt ν atTop μs) (hνZ : 0 < (ν : Measure X) Z)
    {N : ℕ}
    (hball : ∀ n ≥ N, ∀ x : X, (Dynamics.bowenBall f n x (ε / 2) ∩ Z).Nonempty →
      limsup (fun k ↦ (μs k : Measure X) (Dynamics.bowenBall f n x (ε / 2))) atTop ≤
        ENNReal.ofReal C * potWeight f (ε / 2) s ψ x n) :
    (s : EReal) ≤ bowenPotCrit f Z (ε / 2) ψ := by
  obtain ⟨ℱ, hℱ_le, hℱ_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hpre_pos : ENNReal.ofReal C⁻¹ * (ν : Measure X) Z ≤
      bowenPotPremeasure f Z (N + 1) (ε / 2) s ψ := by
    refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hIN ↦ le_iInf fun hcov ↦ ?_
    let J : Set (X × ℕ) := {p ∈ I | (Dynamics.bowenBall f p.2 p.1 (ε / 2) ∩ Z).Nonempty}
    let w : X × ℕ → ℝ≥0∞ := fun q ↦ potWeight f (ε / 2) s ψ q.1 q.2
    have hJI : J ⊆ I := fun _ hp ↦ hp.1
    have hJ_cnt : J.Countable := hI.mono hJI
    have hJ_cov : Z ⊆ ⋃ p ∈ J, Dynamics.bowenBall f p.2 p.1 (ε / 2) := fun z hz ↦ by
      obtain ⟨p, hpI, hzp⟩ := mem_iUnion₂.mp (hcov hz)
      exact mem_iUnion₂.mpr ⟨p, ⟨hpI, ⟨z, hzp, hz⟩⟩, hzp⟩
    let _ : Encodable J := hJ_cnt.toEncodable
    have hν_le : (ν : Measure X) Z ≤
        ∑' p : J, (ν : Measure X) (Dynamics.bowenBall f p.1.2 p.1.1 (ε / 2)) := by
      have hcov' : Z ⊆ ⋃ p : J, Dynamics.bowenBall f p.1.2 p.1.1 (ε / 2) := by
        simpa [iUnion_subtype] using hJ_cov
      exact (measure_mono hcov').trans (measure_iUnion_le _)
    have hport : ∀ p : J, (ν : Measure X) (Dynamics.bowenBall f p.1.2 p.1.1 (ε / 2)) ≤
        ENNReal.ofReal C * w p.1 := fun p ↦ by
      have hop := isOpen_bowenBall_of_continuous hf p.1.2 p.1.1 (ε / 2)
      have h1 : (ν : Measure X) (Dynamics.bowenBall f p.1.2 p.1.1 (ε / 2)) ≤
          (ℱ : Filter ℕ).liminf fun k ↦
            (μs k : Measure X) (Dynamics.bowenBall f p.1.2 p.1.1 (ε / 2)) :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto hℱ_lim hop
      have h2 : ((ℱ : Filter ℕ).liminf fun k ↦
            (μs k : Measure X) (Dynamics.bowenBall f p.1.2 p.1.1 (ε / 2))) ≤
          (ℱ : Filter ℕ).limsup fun k ↦
            (μs k : Measure X) (Dynamics.bowenBall f p.1.2 p.1.1 (ε / 2)) :=
        liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
      have h3 : ((ℱ : Filter ℕ).limsup fun k ↦
            (μs k : Measure X) (Dynamics.bowenBall f p.1.2 p.1.1 (ε / 2))) ≤
          atTop.limsup fun k ↦
            (μs k : Measure X) (Dynamics.bowenBall f p.1.2 p.1.1 (ε / 2)) :=
        limsup_le_limsup_of_le hℱ_le (by isBoundedDefault) (by isBoundedDefault)
      exact ((h1.trans h2).trans h3).trans
        (hball p.1.2 (Nat.le_of_succ_le (hIN p.1 p.2.1)) p.1.1 p.2.2)
    have hsum_J : (∑' p : J, w p.1) ≤ ∑' p : I, w p.1 := by
      rw [tsum_subtype J w, tsum_subtype I w]
      exact tsum_le_tsum fun q ↦ indicator_le_indicator_of_subset hJI (fun _ ↦ bot_le) q
    calc ENNReal.ofReal C⁻¹ * (ν : Measure X) Z
        ≤ ENNReal.ofReal C⁻¹ *
            ∑' p : J, (ν : Measure X) (Dynamics.bowenBall f p.1.2 p.1.1 (ε / 2)) := by
          gcongr
      _ ≤ ENNReal.ofReal C⁻¹ * ∑' p : J, ENNReal.ofReal C * w p.1 := by
          gcongr with p; exact hport p
      _ = (ENNReal.ofReal C⁻¹ * ENNReal.ofReal C) * ∑' p : J, w p.1 := by
          rw [ENNReal.tsum_mul_left, ← mul_assoc]
      _ = ∑' p : J, w p.1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le), inv_mul_cancel₀ hC.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ∑' p : I, w p.1 := hsum_J
  have hpos_meas : 0 < bowenPotMeasure f Z (ε / 2) s ψ := by
    have hpos_lhs : 0 < ENNReal.ofReal C⁻¹ * (ν : Measure X) Z :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hC)).ne' hνZ.ne'
    exact hpos_lhs.trans_le
      (hpre_pos.trans (le_iSup (fun M ↦ bowenPotPremeasure f Z (M + 1) (ε / 2) s ψ) N))
  exact le_bowenPotCrit_of_ne_zero hpos_meas.ne'

/-- **Generalized Pressure Distribution Principle** (`\label{lem 3.21}` non-negative-potential
`5 * ε` formulation): under the Section 2.2 standing non-negativity condition `∀ x, 0 ≤ ψ x` and
`0 < ε`, bounding `limsup (μs k (bowenBall f n x (ε / 2)))` by
`C * exp(-s n + S_n ψ(x) log(1 / (5 * ε)))` yields `(s : EReal) ≤ bowenPotCrit f Z (ε / 2) ψ`. -/
theorem le_bowenPotCrit_of_limsup_measure_bowenBall_le_five {f : X → X} (hf : Continuous f)
    {Z : Set X} {ε : ℝ} (hε : 0 < ε) {s C : ℝ} (hC : 0 < C) {ψ : X → ℝ} (hψ : ∀ x, 0 ≤ ψ x)
    {μs : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hcluster : MapClusterPt ν atTop μs) (hνZ : 0 < (ν : Measure X) Z)
    {N : ℕ}
    (hball : ∀ n ≥ N, ∀ x : X, (Dynamics.bowenBall f n x (ε / 2) ∩ Z).Nonempty →
      limsup (fun k ↦ (μs k : Measure X) (Dynamics.bowenBall f n x (ε / 2))) atTop ≤
        ENNReal.ofReal C * potWeight f (5 * ε) s ψ x n) :
    (s : EReal) ≤ bowenPotCrit f Z (ε / 2) ψ := by
  refine le_bowenPotCrit_of_limsup_measure_bowenBall_le hf hC hcluster hνZ fun n hn x hx ↦
    (hball n hn x hx).trans ?_
  have hw_le : potWeight f (5 * ε) s ψ x n ≤ potWeight f (ε / 2) s ψ x n := by
    rw [potWeight_def, potWeight_def]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hbirk_nn : 0 ≤ birkhoffSum f ψ n x :=
      Finset.sum_nonneg fun k _ ↦ hψ (f^[k] x)
    have hlog_le : Real.log (1 / (5 * ε)) ≤ Real.log (1 / (ε / 2)) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le (half_pos hε) (by linarith))
    exact add_le_add_right (mul_le_mul_of_nonneg_left hlog_le hbirk_nn) _
  gcongr

end PressureDistributionPrinciple

end Papers.arxiv_2407_15027
