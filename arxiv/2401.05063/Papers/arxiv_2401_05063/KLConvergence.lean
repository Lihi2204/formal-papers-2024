module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Necoara, "Higher-order tensor methods
   for minimizing difference of convex functions", arXiv:2401.05063,
   https://arxiv.org/abs/2401.05063. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05063.GlobalConvergence
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Kurdyka–Łojasiewicz Convergence and Rates for Algorithm HO-DC

Formalization of Definition 2 (Eqs. (7)–(8)) and Section 5
(Lemma 1, Eqs. (22)–(28)) of Ion
Necoara, *"Higher-order tensor methods for minimizing difference of convex functions"*
(`arXiv:2401.05063v1`) under standard Lean axioms:

1. **Kurdyka–Łojasiewicz Predicates and Bridges** (Definition 2, Eq. (7),
   Eq. (8)): `SatisfiesPaperKLOn`, `SatisfiesSemiAlgebraicKLOn`,
   `satisfiesPaperKLOn_of_satisfiesSemiAlgebraicKLOn`, and
   `satisfiesPaperKLOn_of_uniform_subdiffKL`.
2. **Cluster Set Properties and Ostrowski Connectedness**:
   `lemma1_clusterSet_properties`.
3. **Finite Length and Whole-Sequence Convergence** (Theorem 5.1,
   Eqs. (22)–(27)): `theorem3_finite_length_and_convergence`.
4. **Sublinear and Linear Convergence Rates under Semi-Algebraic KL** (Theorem 5.2,
   Eq. (28)): `theorem4_convergence_and_rates` and `theorem4_of_isSemialgebraicEReal`.

## Main declarations

- `SatisfiesPaperKLOn`, `satisfiesPaperKLOn_def`, `satisfiesPaperKLOn_iff`.
- `SatisfiesSemiAlgebraicKLOn`, `satisfiesSemiAlgebraicKLOn_def`,
  `satisfiesSemiAlgebraicKLOn_iff`, `satisfiesPaperKLOn_of_satisfiesSemiAlgebraicKLOn`.
- `satisfiesPaperKLOn_of_uniform_subdiffKL`.
- `lemma1_clusterSet_properties`.
- `theorem3_finite_length_and_convergence`.
- `theorem4_convergence_and_rates`, `theorem4_of_isSemialgebraicEReal`.

## Source correspondence

`higherorderDC_0.tex` (`arXiv:2401.05063v1`):
- Section 2 (Definition 2, Eq. (7), Eq. (8), lines 193–209):
  `SatisfiesPaperKLOn`, `SatisfiesSemiAlgebraicKLOn`,
  `satisfiesPaperKLOn_of_satisfiesSemiAlgebraicKLOn`, `satisfiesPaperKLOn_of_uniform_subdiffKL`.
- Section 5 (Lemma 1, lines 433–445): `lemma1_clusterSet_properties`.
- Section 5 (Theorem 5.1, lines 448–497): `theorem3_finite_length_and_convergence`.
- Section 5 (Theorem 5.2, lines 501–541): `theorem4_convergence_and_rates`,
  `theorem4_of_isSemialgebraicEReal`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2401_05063

/-! ### Kurdyka–Łojasiewicz Predicates and Bridges -/

section KLDefinitions

/-- Kurdyka–Łojasiewicz property of `φ : E → EReal` on `Ω` at level `φ_star` with neighborhood
radius `δ`, value window `ε`, and concave desingularizing function `κ : ℝ → ℝ`:
`1 ≤ deriv κ ((φ x).toReal - φ_star) * stationarityResidual φ x` whenever `Metric.infDist x Ω ≤ δ`,
`∂φ(x)` is nonempty, and `(φ x).toReal ∈ Set.Ioo φ_star (φ_star + ε)`. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesPaperKLOn {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) (Ω : Set E) (φ_star δ ε : ℝ) (κ : ℝ → ℝ) : Prop :=
  0 < δ ∧ 0 < ε ∧ ConcaveOn ℝ (Set.Icc 0 ε) κ ∧ κ 0 = 0 ∧
    (∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ κ t ∧ 0 < deriv κ t) ∧
    ∀ x : E, Metric.infDist x Ω ≤ δ →
      (VariationalAnalysis.limitingSubdiff φ x).Nonempty → φ x ≠ ⊥ → φ x ≠ ⊤ →
      φ_star < (φ x).toReal → (φ x).toReal < φ_star + ε →
      1 ≤ deriv κ ((φ x).toReal - φ_star) * stationarityResidual φ x

/-- Definitional unfolding of `SatisfiesPaperKLOn`. -/
theorem satisfiesPaperKLOn_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) (Ω : Set E) (φ_star δ ε : ℝ) (κ : ℝ → ℝ) :
    SatisfiesPaperKLOn φ Ω φ_star δ ε κ =
      (0 < δ ∧ 0 < ε ∧ ConcaveOn ℝ (Set.Icc 0 ε) κ ∧ κ 0 = 0 ∧
        (∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ κ t ∧ 0 < deriv κ t) ∧
        ∀ x : E, Metric.infDist x Ω ≤ δ →
          (VariationalAnalysis.limitingSubdiff φ x).Nonempty → φ x ≠ ⊥ → φ x ≠ ⊤ →
          φ_star < (φ x).toReal → (φ x).toReal < φ_star + ε →
          1 ≤ deriv κ ((φ x).toReal - φ_star) * stationarityResidual φ x) := rfl

/-- Simplification equivalence for `SatisfiesPaperKLOn`. -/
@[simp, grind =]
theorem satisfiesPaperKLOn_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {Ω : Set E} {φ_star δ ε : ℝ} {κ : ℝ → ℝ} :
    SatisfiesPaperKLOn φ Ω φ_star δ ε κ ↔
      0 < δ ∧ 0 < ε ∧ ConcaveOn ℝ (Set.Icc 0 ε) κ ∧ κ 0 = 0 ∧
        (∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ κ t ∧ 0 < deriv κ t) ∧
        ∀ x : E, Metric.infDist x Ω ≤ δ →
          (VariationalAnalysis.limitingSubdiff φ x).Nonempty → φ x ≠ ⊥ → φ x ≠ ⊤ →
          φ_star < (φ x).toReal → (φ x).toReal < φ_star + ε →
          1 ≤ deriv κ ((φ x).toReal - φ_star) * stationarityResidual φ x := Iff.rfl

/-- Semi-algebraic Kurdyka–Łojasiewicz inequality of `φ : E → EReal` on `Ω` at level `φ_star`:
`(φ x).toReal - φ_star ≤ σ_r * stationarityResidual φ x ^ r` with `1 < r` and `0 < σ_r` whenever
`∂φ(x)` is nonempty. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesSemiAlgebraicKLOn {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) (Ω : Set E) (φ_star r σ_r δ ε : ℝ) : Prop :=
  1 < r ∧ 0 < σ_r ∧ 0 < δ ∧ 0 < ε ∧
    ∀ x : E, Metric.infDist x Ω ≤ δ →
      (VariationalAnalysis.limitingSubdiff φ x).Nonempty → φ x ≠ ⊥ → φ x ≠ ⊤ →
      φ_star < (φ x).toReal → (φ x).toReal < φ_star + ε →
      (φ x).toReal - φ_star ≤ σ_r * stationarityResidual φ x ^ r

/-- Definitional unfolding of `SatisfiesSemiAlgebraicKLOn`. -/
theorem satisfiesSemiAlgebraicKLOn_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → EReal) (Ω : Set E) (φ_star r σ_r δ ε : ℝ) :
    SatisfiesSemiAlgebraicKLOn φ Ω φ_star r σ_r δ ε =
      (1 < r ∧ 0 < σ_r ∧ 0 < δ ∧ 0 < ε ∧
        ∀ x : E, Metric.infDist x Ω ≤ δ →
          (VariationalAnalysis.limitingSubdiff φ x).Nonempty → φ x ≠ ⊥ → φ x ≠ ⊤ →
          φ_star < (φ x).toReal → (φ x).toReal < φ_star + ε →
          (φ x).toReal - φ_star ≤ σ_r * stationarityResidual φ x ^ r) := rfl

/-- Simplification equivalence for `SatisfiesSemiAlgebraicKLOn`. -/
@[simp, grind =]
theorem satisfiesSemiAlgebraicKLOn_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {Ω : Set E} {φ_star r σ_r δ ε : ℝ} :
    SatisfiesSemiAlgebraicKLOn φ Ω φ_star r σ_r δ ε ↔
      1 < r ∧ 0 < σ_r ∧ 0 < δ ∧ 0 < ε ∧
        ∀ x : E, Metric.infDist x Ω ≤ δ →
          (VariationalAnalysis.limitingSubdiff φ x).Nonempty → φ x ≠ ⊥ → φ x ≠ ⊤ →
          φ_star < (φ x).toReal → (φ x).toReal < φ_star + ε →
          (φ x).toReal - φ_star ≤ σ_r * stationarityResidual φ x ^ r := Iff.rfl

private lemma hasDerivAt_paperPowerDesing {r σ_r t : ℝ} (hr : 1 < r) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ σ_r ^ (1 / r) * (r / (r - 1)) * s ^ ((r - 1) / r))
      (σ_r ^ (1 / r) * t ^ (-1 / r)) t := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr
  have hd :=
    (Real.hasDerivAt_rpow_const (x := t) (p := (r - 1) / r) (Or.inl ht.ne')).const_mul
      (σ_r ^ (1 / r) * (r / (r - 1)))
  convert hd using 1
  have hcoeff : σ_r ^ (1 / r) * (r / (r - 1)) * ((r - 1) / r) = σ_r ^ (1 / r) := by
    field_simp [hr_pos.ne', hr1_pos.ne']
  have hexp : (r - 1) / r - 1 = -1 / r := by field_simp [hr_pos.ne']; ring
  rw [← mul_assoc, hcoeff, hexp]

private lemma paperPowerDesing_props {r σ_r ε : ℝ} (hr : 1 < r) (hσ : 0 < σ_r) :
    let κ : ℝ → ℝ := fun t ↦ σ_r ^ (1 / r) * (r / (r - 1)) * t ^ ((r - 1) / r)
    ConcaveOn ℝ (Set.Icc 0 ε) κ ∧ κ 0 = 0 ∧
      (∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ κ t ∧ 0 < deriv κ t) ∧
      ∀ t S : ℝ, 0 < t → 0 ≤ S → t ≤ σ_r * S ^ r → 1 ≤ deriv κ t * S := by
  intro κ
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr
  have hα_pos : 0 < (r - 1) / r := div_pos hr1_pos hr_pos
  have hα_le_one : (r - 1) / r ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
  have hC_pos : 0 < σ_r ^ (1 / r) * (r / (r - 1)) :=
    mul_pos (Real.rpow_pos_of_pos hσ _) (div_pos hr_pos hr1_pos)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [κ, mul_assoc] using
      ((Real.concaveOn_rpow hα_pos.le hα_le_one).smul hC_pos.le).subset
        Set.Icc_subset_Ici_self (convex_Icc 0 ε)
  · simp [κ, Real.zero_rpow hα_pos.ne']
  · intro t ht
    have hd := hasDerivAt_paperPowerDesing (σ_r := σ_r) hr ht.1
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    exact mul_pos (Real.rpow_pos_of_pos hσ _) (Real.rpow_pos_of_pos ht.1 _)
  · intro t S ht_pos hS_nonneg hineq
    have hrpow_le : t ^ (1 / r) ≤ σ_r ^ (1 / r) * S := by
      calc t ^ (1 / r) ≤ (σ_r * S ^ r) ^ (1 / r) :=
            Real.rpow_le_rpow ht_pos.le hineq (div_nonneg zero_le_one hr_pos.le)
        _ = σ_r ^ (1 / r) * (S ^ r) ^ (1 / r) :=
            Real.mul_rpow hσ.le (Real.rpow_nonneg hS_nonneg _)
        _ = σ_r ^ (1 / r) * S := by
            rw [← Real.rpow_mul hS_nonneg, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    rw [(hasDerivAt_paperPowerDesing (σ_r := σ_r) hr ht_pos).deriv]
    have hmul := mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_pos_of_pos ht_pos (-1 / r)).le
    have hlhs : t ^ (-1 / r) * t ^ (1 / r) = 1 := by
      rw [← Real.rpow_add ht_pos, show (-1 / r + 1 / r : ℝ) = 0 by ring, Real.rpow_zero]
    linarith

/-- A semi-algebraic Kurdyka–Łojasiewicz inequality implies `SatisfiesPaperKLOn` with the power
desingularizing function `κ t = σ_r ^ (1 / r) * (r / (r - 1)) * t ^ ((r - 1) / r)`. -/
theorem satisfiesPaperKLOn_of_satisfiesSemiAlgebraicKLOn {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {Ω : Set E} {φ_star r σ_r δ ε : ℝ}
    (h : SatisfiesSemiAlgebraicKLOn φ Ω φ_star r σ_r δ ε) :
    SatisfiesPaperKLOn φ Ω φ_star δ ε
      (fun t ↦ σ_r ^ (1 / r) * (r / (r - 1)) * t ^ ((r - 1) / r)) := by
  rcases h with ⟨hr, hσ, hδ, hε, hkl⟩
  obtain ⟨hconc, h0, hdiff, hpoint⟩ := paperPowerDesing_props (ε := ε) hr hσ
  exact ⟨hδ, hε, hconc, h0, hdiff, fun x hx hne hbot htop hgt hlt ↦
    hpoint _ _ (sub_pos.mpr hgt) (stationarityResidual_nonneg φ x)
      (hkl x hx hne hbot htop hgt hlt)⟩

/-- Bridge from `VariationalAnalysis.SatisfiesSubdiffKLOn` on `{x | Metric.infDist x Ω ≤ δ}` to
`SatisfiesPaperKLOn` on `(φ_star, φ_star + ε / 2)`. -/
theorem satisfiesPaperKLOn_of_uniform_subdiffKL {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {Ω : Set E} {φ_star δ ε : ℝ} {κ : ℝ → ℝ}
    (hδ : 0 < δ)
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn φ
      {x : E | Metric.infDist x Ω ≤ δ} φ_star ε κ) :
    SatisfiesPaperKLOn φ Ω φ_star δ (ε / 2) κ := by
  have hε2 : 0 < ε / 2 := half_pos hkl.1.eta_pos
  have hsub_ico : Set.Icc 0 (ε / 2) ⊆ Set.Ico 0 ε :=
    Set.Icc_subset_Ico_right (half_lt_self hkl.1.eta_pos)
  have hsub_ioo : Set.Ioo 0 (ε / 2) ⊆ Set.Ioo 0 ε :=
    Set.Ioo_subset_Ioo_right (half_lt_self hkl.1.eta_pos).le
  refine ⟨hδ, hε2, hkl.1.concaveOn.subset hsub_ico (convex_Icc 0 (ε / 2)), hkl.1.map_zero,
    fun t ht ↦ ⟨hkl.1.differentiableAt (hsub_ioo ht), hkl.1.deriv_pos (hsub_ioo ht)⟩,
    fun x hx hne hbot htop hgt hlt ↦ ?_⟩
  have ht_mem : (φ x).toReal - φ_star ∈ Set.Ioo 0 ε :=
    ⟨sub_pos.mpr hgt, by linarith [hkl.1.eta_pos]⟩
  rw [stationarityResidual_def,
    ← VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le
      hne (hkl.1.deriv_pos ht_mem).le]
  exact hkl.2 x hx hbot htop ⟨hgt, by linarith [hkl.1.eta_pos]⟩

end KLDefinitions

/-! ### Cluster Set Properties and Ostrowski Connectedness -/

section ClusterSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

omit [InnerProductSpace ℝ E] [ProperSpace E] in
private lemma isClosed_clusterSet (x : ℕ → E) :
    IsClosed {y : E | MapClusterPt y atTop x} := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  rw [mem_ofPred_eq, mapClusterPt_iff_frequently]
  intro U hU
  obtain ⟨V, hVU, hV_open, hyV⟩ := mem_nhds_iff.mp hU
  obtain ⟨z, hzV, hzΩ⟩ := mem_closure_iff.mp hy V hV_open hyV
  rw [mem_ofPred_eq, mapClusterPt_iff_frequently] at hzΩ
  exact (hzΩ V (hV_open.mem_nhds hzV)).mono fun _ hk ↦ hVU hk

omit [InnerProductSpace ℝ E] in
private lemma tendsto_infDist_clusterSet {x : ℕ → E}
    (hbdd : Bornology.IsBounded (Set.range x)) :
    Tendsto (fun k ↦ Metric.infDist (x k) {y : E | MapClusterPt y atTop x}) atTop (𝓝 0) := by
  let Ω : Set E := {y : E | MapClusterPt y atTop x}
  let K : Set E := closure (Set.range x)
  have hK_comp : IsCompact K := hbdd.isCompact_closure
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hnot
  have hstep : ∀ n : ℕ, ∃ m > n, ε ≤ Metric.infDist (x m) Ω := by
    intro n
    obtain ⟨m, hm_ge, hm_dist⟩ := hnot (n + 1)
    refine ⟨m, by omega, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hm_dist
    exact hm_dist
  choose next hnext_gt hnext_ge using hstep
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next prev)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ hnext_gt (φ j)
  have hφ_ge : ∀ j : ℕ, ε ≤ Metric.infDist (x (φ j)) Ω := by
    intro j
    cases j with
    | zero => exact hnext_ge 0
    | succ j => exact hnext_ge (φ j)
  obtain ⟨y, _, ψ, hψ_mono, hψ_lim⟩ :=
    hK_comp.tendsto_subseq fun j ↦ subset_closure (Set.mem_range_self (φ j))
  have hyΩ : y ∈ Ω := by
    rw [mem_ofPred_eq, mapClusterPt_iff_frequently]
    intro U hU
    refine Filter.frequently_atTop.mpr fun N ↦ ?_
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hψ_lim.eventually hU)
    let j := max M N
    have hj_ge : N ≤ φ (ψ j) := (le_max_right M N).trans ((hφ_mono.comp hψ_mono).id_le j)
    exact ⟨φ (ψ j), hj_ge, hM j (le_max_left M N)⟩
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hψ_lim ε hε
  have h1 := hφ_ge (ψ J)
  have h2 : Metric.infDist (x (φ (ψ J))) Ω ≤ dist (x (φ (ψ J))) y :=
    Metric.infDist_le_dist_of_mem hyΩ
  have h3 := hJ J le_rfl
  dsimp only [Function.comp_apply] at h3
  linarith

omit [InnerProductSpace ℝ E] [ProperSpace E] in
private lemma isConnected_clusterSet {x : ℕ → E}
    (hΩ_ne : ({y : E | MapClusterPt y atTop x}).Nonempty)
    (hΩ_comp : IsCompact {y : E | MapClusterPt y atTop x})
    (hinf : Tendsto (fun k ↦ Metric.infDist (x k) {y : E | MapClusterPt y atTop x}) atTop (𝓝 0))
    (hstep : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0)) :
    IsConnected {y : E | MapClusterPt y atTop x} := by
  let Ω : Set E := {y : E | MapClusterPt y atTop x}
  refine ⟨hΩ_ne, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hΩ_comp.isClosed]
  intro U V hU hV hΩUV hdisj
  by_cases hA_empty : (Ω ∩ U).Nonempty
  · by_cases hB_empty : (Ω ∩ V).Nonempty
    · exfalso
      let A : Set E := Ω ∩ U
      let B : Set E := Ω ∩ V
      have hA_ne : A.Nonempty := hA_empty
      have hB_ne : B.Nonempty := hB_empty
      have hA_comp : IsCompact A := hΩ_comp.inter_right hU
      have hB_closed : IsClosed B := hΩ_comp.isClosed.inter hV
      have hAB_disj : Disjoint A B := by
        rw [Set.disjoint_left]
        intro z hzA hzB
        exact Set.disjoint_left.mp hdisj hzA.2 hzB.2
      obtain ⟨a₀, ha₀A, ha₀_min⟩ :=
        hA_comp.exists_isMinOn hA_ne (Metric.continuous_infDist_pt B).continuousOn
      let d : ℝ := Metric.infDist a₀ B
      have hd_pos : 0 < d := by
        have hnotB : a₀ ∉ B := Set.disjoint_left.mp hAB_disj ha₀A
        have hne0 : Metric.infDist a₀ B ≠ 0 := by
          rwa [ne_eq, ← hB_closed.mem_iff_infDist_zero hB_ne]
        exact lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne0)
      have hd_le : ∀ a ∈ A, ∀ b ∈ B, d ≤ dist a b := fun a ha b hb ↦
        (ha₀_min ha).trans (Metric.infDist_le_dist_of_mem hb)
      let r : ℝ := d / 3
      have hr_pos : 0 < r := by dsimp [r]; linarith
      have hor : ∀ z : E, Metric.infDist z Ω < r →
          Metric.infDist z A < r ∨ Metric.infDist z B < r := by
        intro z hzΩ
        obtain ⟨y, hyΩ, hzy⟩ := (Metric.infDist_lt_iff hΩ_ne).mp hzΩ
        rcases hΩUV hyΩ with hyU | hyV
        · exact Or.inl ((Metric.infDist_le_dist_of_mem (s := A) ⟨hyΩ, hyU⟩).trans_lt hzy)
        · exact Or.inr ((Metric.infDist_le_dist_of_mem (s := B) ⟨hyΩ, hyV⟩).trans_lt hzy)
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hinf r hr_pos
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hstep r hr_pos
      let N : ℕ := max N₁ N₂
      have hk_Ω : ∀ k ≥ N, Metric.infDist (x k) Ω < r := fun k hk ↦ by
        have h := hN₁ k ((le_max_left N₁ N₂).trans hk)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h
      have hk_step : ∀ k ≥ N, dist (x (k + 1)) (x k) < r := fun k hk ↦ by
        have h := hN₂ k ((le_max_right N₁ N₂).trans hk)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← dist_eq_norm] at h
      have htrap : ∀ (S T : Set E), S.Nonempty → T.Nonempty →
          (∀ a ∈ S, ∀ b ∈ T, d ≤ dist a b) →
          (∀ z : E, Metric.infDist z Ω < r → Metric.infDist z S < r ∨ Metric.infDist z T < r) →
          ∀ t₀ ∈ T, t₀ ∈ Ω → Metric.infDist (x N) S < r → False := by
        intro S T hS_ne hT_ne hST_d hST_or t₀ ht₀T ht₀Ω hNS
        have hallS : ∀ m : ℕ, Metric.infDist (x (N + m)) S < r := by
          intro m
          induction m with
          | zero => simpa using hNS
          | succ m ih =>
            have h2r : Metric.infDist (x (N + m + 1)) S < 2 * r := by
              obtain ⟨s, hsS, hms⟩ := (Metric.infDist_lt_iff hS_ne).mp ih
              have htri : dist (x (N + m + 1)) s ≤
                  dist (x (N + m + 1)) (x (N + m)) + dist (x (N + m)) s := dist_triangle _ _ _
              have hstep_m := hk_step (N + m) (Nat.le_add_right N m)
              exact (Metric.infDist_le_dist_of_mem hsS).trans_lt (by linarith)
            have hnotT : ¬ Metric.infDist (x (N + m + 1)) T < r := by
              intro hltT
              obtain ⟨s, hsS, hms⟩ := (Metric.infDist_lt_iff hS_ne).mp h2r
              obtain ⟨t, htT, hmt⟩ := (Metric.infDist_lt_iff hT_ne).mp hltT
              have h1 := hST_d s hsS t htT
              have h2 : dist s t ≤ dist (x (N + m + 1)) s + dist (x (N + m + 1)) t := by
                rw [dist_comm (x (N + m + 1)) s]
                exact dist_triangle s (x (N + m + 1)) t
              dsimp [r] at hms hmt
              linarith
            rcases hST_or (x (N + m + 1)) (hk_Ω (N + m + 1) (by omega)) with hS' | hT'
            · exact hS'
            · exact False.elim (hnotT hT')
        have ht₀_freq : MapClusterPt t₀ atTop x := ht₀Ω
        rw [mapClusterPt_iff_frequently] at ht₀_freq
        obtain ⟨k, hk_ge, hk_ball⟩ := Filter.frequently_atTop.mp
          (ht₀_freq (Metric.ball t₀ r) (Metric.ball_mem_nhds t₀ hr_pos)) N
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
        have hltT : Metric.infDist (x (N + m)) T < r :=
          (Metric.infDist_le_dist_of_mem ht₀T).trans_lt (Metric.mem_ball.mp hk_ball)
        obtain ⟨s, hsS, hms⟩ := (Metric.infDist_lt_iff hS_ne).mp (hallS m)
        obtain ⟨t, htT, hmt⟩ := (Metric.infDist_lt_iff hT_ne).mp hltT
        have h1 := hST_d s hsS t htT
        have h2 : dist s t ≤ dist (x (N + m)) s + dist (x (N + m)) t := by
          rw [dist_comm (x (N + m)) s]
          exact dist_triangle s (x (N + m)) t
        dsimp [r] at hms hmt
        linarith
      rcases hor (x N) (hk_Ω N le_rfl) with hNA | hNB
      · exact False.elim (htrap A B hA_ne hB_ne hd_le hor hB_ne.choose hB_ne.choose_spec
          hB_ne.choose_spec.1 hNA)
      · exact False.elim (htrap B A hB_ne hA_ne
          (fun b hb a ha ↦ by rw [dist_comm]; exact hd_le a ha b hb)
          (fun z hz ↦ (hor z hz).symm) hA_ne.choose hA_ne.choose_spec
          hA_ne.choose_spec.1 hNB)
    · left
      intro y hy
      rcases hΩUV hy with hyU | hyV
      · exact hyU
      · exact False.elim (hB_empty ⟨y, hy, hyV⟩)
  · right
    intro y hy
    rcases hΩUV hy with hyU | hyV
    · exact False.elim (hA_empty ⟨y, hy, hyU⟩)
    · exact hyV

omit [InnerProductSpace ℝ E] [ProperSpace E] in
private lemma exists_strictMono_succ_of_mapClusterPt
    {x : ℕ → E} {xbar : E} (hxbar : MapClusterPt xbar atTop x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ x (φ j + 1)) atTop (𝓝 xbar) := by
  rw [mapClusterPt_iff_frequently] at hxbar
  have hstep : ∀ (n : ℕ) (r : ℝ), 0 < r → ∃ m > n, dist (x (m + 1)) xbar < r := by
    intro n r hr
    obtain ⟨k, hk_gt, hk_ball⟩ :=
      Filter.frequently_atTop.mp (hxbar (Metric.ball xbar r) (Metric.ball_mem_nhds xbar hr)) (n + 2)
    refine ⟨k - 1, by omega, ?_⟩
    have hk_eq : (k - 1) + 1 = k := by omega
    rw [hk_eq]
    exact Metric.mem_ball.mp hk_ball
  choose next hnext_gt hnext_dist using fun p : ℕ × ℕ ↦
    hstep p.1 (1 / ((p.2 : ℝ) + 1)) (by positivity)
  let φ : ℕ → ℕ := Nat.rec (next (0, 0)) (fun j prev ↦ next (prev, j + 1))
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun j ↦ hnext_gt (φ j, j + 1)
  have hφ_dist : ∀ j : ℕ, dist (x (φ j + 1)) xbar < 1 / ((j : ℝ) + 1) := by
    intro j
    cases j with
    | zero => exact hnext_dist (0, 0)
    | succ j => exact hnext_dist (φ j, j + 1)
  refine ⟨φ, hφ_strict, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun j hj ↦ (hφ_dist j).trans_le (le_trans ?_ hN.le)⟩
  gcongr

omit [ProperSpace E] in
private lemma clusterSet_const_and_tendsto {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q : ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x) :
    ∃ F_star : ℝ,
      (∀ y ∈ {y : E | MapClusterPt y atTop x}, (dcObj f ψ g y).toReal = F_star) ∧
      Tendsto (fun k ↦ (dcObj f ψ g (x k)).toReal) atTop (𝓝 F_star) := by
  let a : ℕ → ℝ := fun k ↦ (dcObj f ψ g (x k)).toReal
  have ha_anti : Antitone a := theorem1_antitone_dcObj h hMp hMq hx
  obtain ⟨F_lb, hF_lb⟩ := h.exists_lowerBound
  have ha_bdd : BddBelow (Set.range a) := ⟨F_lb, by
    rintro _ ⟨k, rfl⟩
    exact hF_lb (x k) (hx.psi_ne_top k)⟩
  let F_star : ℝ := ⨅ k, a k
  have ha_lim : Tendsto a atTop (𝓝 F_star) := tendsto_atTop_ciInf ha_anti ha_bdd
  refine ⟨F_star, fun y hy ↦ ?_, ha_lim⟩
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_succ_of_mapClusterPt hy
  have hψy_ne_top : ψ y ≠ ⊤ :=
    h.hψ_dom_closed.mem_of_tendsto hφ_lim
      (Filter.Eventually.of_forall fun j ↦ hx.psi_ne_top (φ j + 1))
  have hψy_ne_bot : ψ y ≠ ⊥ := h.hψ_ne_bot y
  have hsub_lim : Tendsto (fun j ↦ a (φ j + 1)) atTop (𝓝 F_star) :=
    ha_lim.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
  have hle_Fstar : (dcObj f ψ g y).toReal ≤ F_star := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt_ψ : (((ψ y).toReal - ε / 2 : ℝ) : EReal) < ψ y := by
      conv_rhs => rw [← EReal.coe_toReal hψy_ne_top hψy_ne_bot]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have hev_lsc : ∀ᶠ j in atTop,
        (ψ y).toReal - ε / 2 < (ψ (x (φ j + 1))).toReal := by
      filter_upwards [hφ_lim.eventually (h.hψ_lsc y _ hlt_ψ)] with j hj
      rw [← EReal.coe_toReal (hx.psi_ne_top (φ j + 1)) (h.hψ_ne_bot _)] at hj
      exact EReal.coe_lt_coe_iff.mp hj
    have hfg_lim : Tendsto (fun j ↦ f (x (φ j + 1)) - g (x (φ j + 1))) atTop
        (𝓝 (f y - g y)) :=
      ((h.hf_contDiff.continuous.sub h.hg_contDiff.continuous).tendsto y).comp hφ_lim
    have hev_fg : ∀ᶠ j in atTop,
        (f y - g y) - ε / 2 < f (x (φ j + 1)) - g (x (φ j + 1)) :=
      hfg_lim.eventually (Ioi_mem_nhds (by linarith))
    have hev_tot : ∀ᶠ j in atTop, (dcObj f ψ g y).toReal - ε ≤ a (φ j + 1) := by
      filter_upwards [hev_lsc, hev_fg] with j h1 h2
      dsimp [a]
      rw [toReal_dcObj hψy_ne_bot hψy_ne_top,
        toReal_dcObj (h.hψ_ne_bot _) (hx.psi_ne_top (φ j + 1))]
      linarith
    have hlim_le := ge_of_tendsto hsub_lim hev_tot
    linarith
  have hge_Fstar : F_star ≤ (dcObj f ψ g y).toReal := by
    have hstep := (theorem1_summable_and_tendsto h hMp hMq hx).2
    have hφ_step_zero : Tendsto (fun j ↦ x (φ j + 1) - x (φ j)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hstep.comp hφ_mono.tendsto_atTop)
    have hφ_prev_lim : Tendsto (fun j ↦ x (φ j)) atTop (𝓝 y) := by
      simpa using hφ_lim.sub hφ_step_zero
    let ξ : ℕ → E →L[ℝ] ℝ :=
      fun j ↦ -fderiv ℝ (hoDcSmoothModel f g p q M_p M_q (x (φ j))) (x (φ j + 1))
    have hξ_mem : ∀ j, ξ j ∈ VariationalAnalysis.limitingSubdiff ψ (x (φ j + 1)) := fun j ↦ by
      have hm_fun : hoDcModel f ψ g p q M_p M_q (x (φ j)) =
          fun z ↦ ψ z + ((hoDcSmoothModel f g p q M_p M_q (x (φ j)) z : ℝ) : EReal) :=
        funext fun z ↦ by rw [hoDcModel_def, add_comm]
      have hm_cd : ContDiffAt ℝ 1 (hoDcSmoothModel f g p q M_p M_q (x (φ j))) (x (φ j + 1)) :=
        (contDiff_hoDcSmoothModel f g h.hp h.hq M_p M_q (x (φ j))).contDiffAt
      have hst := hx.2.1 (φ j)
      rw [isStationaryPoint_iff, hm_fun,
        VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hm_cd, zero_sub] at hst
      exact hst
    have hineq : ∀ j : ℕ,
        a (φ j + 1) + ξ j (y - x (φ j + 1)) ≤
          f (x (φ j + 1)) - g (x (φ j + 1)) + (ψ y).toReal := fun j ↦ by
      have hmem_sub : ξ j ∈
          TauCeti.subdifferential (VariationalAnalysis.evalPairing E) ψ (x (φ j + 1)) := by
        rw [← VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph h.hψ_convex]
        exact hξ_mem j
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
        (VariationalAnalysis.evalPairing E) hmem_sub hψy_ne_top
      simp only [VariationalAnalysis.evalPairing_apply] at hsub
      dsimp [a]
      rw [toReal_dcObj (h.hψ_ne_bot _) (hx.psi_ne_top (φ j + 1))]
      linarith
    have hξ_lim :
        Tendsto ξ atTop (𝓝 (-fderiv ℝ (hoDcSmoothModel f g p q M_p M_q y) y)) := by
      have hcont := continuous_fderiv_hoDcSmoothModel_uncurry h.hp h.hq M_p M_q
        h.hf_contDiff h.hg_contDiff
      have hpair : Tendsto (fun j ↦ (x (φ j + 1), x (φ j))) atTop (𝓝 (y, y)) :=
        hφ_lim.prodMk_nhds hφ_prev_lim
      exact ((hcont.tendsto (y, y)).comp hpair).neg
    have hpair_lim : Tendsto (fun j ↦ ξ j (y - x (φ j + 1))) atTop (𝓝 0) := by
      have hnorm : Tendsto (fun j ↦ ‖ξ j‖ * ‖y - x (φ j + 1)‖) atTop (𝓝 0) := by
        simpa using hξ_lim.norm.mul ((tendsto_const_nhds (x := y)).sub hφ_lim).norm
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (ξ j).le_opNorm _) hnorm)
    have hlhs_lim :
        Tendsto (fun j ↦ a (φ j + 1) + ξ j (y - x (φ j + 1))) atTop (𝓝 F_star) := by
      simpa using hsub_lim.add hpair_lim
    have hrhs_lim :
        Tendsto (fun j ↦ f (x (φ j + 1)) - g (x (φ j + 1)) + (ψ y).toReal) atTop
          (𝓝 (dcObj f ψ g y).toReal) := by
      have hfg : Tendsto (fun j ↦ f (x (φ j + 1)) - g (x (φ j + 1))) atTop (𝓝 (f y - g y)) :=
        ((h.hf_contDiff.continuous.sub h.hg_contDiff.continuous).tendsto y).comp hφ_lim
      rw [toReal_dcObj hψy_ne_bot hψy_ne_top]
      exact hfg.add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Filter.Eventually.of_forall hineq)
  exact le_antisymm hle_Fstar hge_Fstar

/-- Properties of the cluster set `Ω = {y : E | MapClusterPt y atTop x}` of a bounded HO-DC
sequence:
(1) `Ω` is nonempty, compact, connected, consists of stationary points of `dcObj f ψ g`, and
satisfies `Metric.infDist (x k) Ω → 0`;
(2) if `dcObj f ψ g` is continuous on `dom ψ` or each `x (k + 1)` globally minimizes the
subproblem model `hoDcModel`, then `dcObj f ψ g` takes a constant finite value `F_star` on `Ω`
and `(dcObj f ψ g (x k)).toReal → F_star`. -/
theorem lemma1_clusterSet_properties {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q : ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hbdd : Bornology.IsBounded (Set.range x)) :
    let Ω : Set E := {y : E | MapClusterPt y atTop x}
    (Ω.Nonempty ∧ IsCompact Ω ∧ IsConnected Ω ∧
      Ω ⊆ {y : E | IsStationaryPoint (dcObj f ψ g) y} ∧
      Tendsto (fun k ↦ Metric.infDist (x k) Ω) atTop (𝓝 0)) ∧
    ((ContinuousOn (fun y ↦ (dcObj f ψ g y).toReal) {y | ψ y ≠ ⊤} ∨
        ∀ k y, hoDcModel f ψ g p q M_p M_q (x k) (x (k + 1)) ≤
          hoDcModel f ψ g p q M_p M_q (x k) y) →
      ∃ F_star : ℝ, (∀ y ∈ Ω, (dcObj f ψ g y).toReal = F_star) ∧
        Tendsto (fun k ↦ (dcObj f ψ g (x k)).toReal) atTop (𝓝 F_star)) := by
  intro Ω
  let K : Set E := closure (Set.range x)
  have hK_comp : IsCompact K := hbdd.isCompact_closure
  have hΩ_sub_K : Ω ⊆ K := by
    intro y hy
    rw [mem_ofPred_eq, mapClusterPt_iff_frequently] at hy
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨k, hk⟩ := (hy U hU).exists
    exact ⟨x k, hk, Set.mem_range_self k⟩
  have hΩ_comp : IsCompact Ω := hK_comp.of_isClosed_subset (isClosed_clusterSet x) hΩ_sub_K
  obtain ⟨xbar, φ₀, hφ₀_mono, hφ₀_lim, _⟩ :=
    theorem2_exists_subseq_converges_of_isBounded h hMp hMq hx hbdd
  have hΩ_ne : Ω.Nonempty := by
    refine ⟨xbar, ?_⟩
    rw [mem_ofPred_eq, mapClusterPt_iff_frequently]
    intro U hU
    refine Filter.frequently_atTop.mpr fun N ↦ ?_
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hφ₀_lim.eventually hU)
    let j := max M N
    exact ⟨φ₀ j, (le_max_right M N).trans (hφ₀_mono.id_le j), hM j (le_max_left M N)⟩
  have hinf := tendsto_infDist_clusterSet hbdd
  have hstep := (theorem1_summable_and_tendsto h hMp hMq hx).2
  have hΩ_conn : IsConnected Ω := isConnected_clusterSet hΩ_ne hΩ_comp hinf hstep
  have hΩ_stat : Ω ⊆ {y : E | IsStationaryPoint (dcObj f ψ g) y} := fun y hy ↦
    theorem2_limit_point_stationary h hMp hMq hx hy
  exact ⟨⟨hΩ_ne, hΩ_comp, hΩ_conn, hΩ_stat, hinf⟩,
    fun _ ↦ clusterSet_const_and_tendsto h hMp hMq hx⟩

end ClusterSet

/-! ### Finite-Length and Whole-Sequence Convergence -/

section Theorem3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

private lemma concaveOn_Icc_mul_sub_le_sub {ε : ℝ} {κ : ℝ → ℝ}
    (hκ_conc : ConcaveOn ℝ (Set.Icc 0 ε) κ)
    (hκ_diff : ∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ κ t ∧ 0 < deriv κ t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < ε) (hb0 : 0 < b) :
    deriv κ b * (b - a) ≤ κ b - κ a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hslope := ConvexOn.slope_le_deriv hκ_conc.neg ⟨ha, (hlt.trans hb).le⟩ ⟨hb0.le, hb.le⟩ hlt
      (hκ_diff b ⟨hb0, hb⟩).1.neg
    rw [slope_def_field, Pi.neg_apply, Pi.neg_apply, deriv.neg,
      div_le_iff₀ (sub_pos.mpr hlt)] at hslope
    linarith

private lemma concaveOn_Icc_nonneg {ε : ℝ} {κ : ℝ → ℝ}
    (hκ_conc : ConcaveOn ℝ (Set.Icc 0 ε) κ) (hκ0 : κ 0 = 0)
    (hκ_diff : ∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ κ t ∧ 0 < deriv κ t)
    {t : ℝ} (ht0 : 0 ≤ t) (htε : t < ε) : 0 ≤ κ t := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · exact hκ0.ge
  · have h1 := concaveOn_Icc_mul_sub_le_sub hκ_conc hκ_diff le_rfl hpos.le htε hpos
    rw [sub_zero, hκ0, sub_zero] at h1
    exact (mul_pos (hκ_diff t ⟨hpos, htε⟩).2 hpos).le.trans h1

omit [ProperSpace E] in
private lemma step_rpow_min_succ_le_sub {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q : ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x) (k : ℕ) :
    let m : ℕ := min p q
    let A_m : ℝ := if p ≤ q then (M_p - L_p) / ((p + 1).factorial : ℝ)
      else (M_q - L_q) / ((q + 1).factorial : ℝ)
    A_m * ‖x (k + 1) - x k‖ ^ (m + 1) ≤
      (dcObj f ψ g (x k)).toReal - (dcObj f ψ g (x (k + 1))).toReal := by
  intro m A_m
  have h2 := (theorem1_two_term_descent h hMp hMq hx k).2
  have ha_nn : 0 ≤ ((M_p - L_p) / ((p + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (p + 1) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hMp.le) (Nat.cast_nonneg _))
      (pow_nonneg (norm_nonneg _) _)
  have hb_nn : 0 ≤ ((M_q - L_q) / ((q + 1).factorial : ℝ)) * ‖x (k + 1) - x k‖ ^ (q + 1) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hMq.le) (Nat.cast_nonneg _))
      (pow_nonneg (norm_nonneg _) _)
  by_cases hpq : p ≤ q
  · have hm : m = p := min_eq_left hpq
    have hAm : A_m = (M_p - L_p) / ((p + 1).factorial : ℝ) :=
      ite_eq_left_iff.mpr fun hn ↦ absurd hpq hn
    rw [hm, hAm]; linarith
  · have hqp : q ≤ p := le_of_not_ge hpq
    have hm : m = q := min_eq_right hqp
    have hAm : A_m = (M_q - L_q) / ((q + 1).factorial : ℝ) :=
      ite_eq_right_iff.mpr fun hp ↦ absurd hp hpq
    rw [hm, hAm]; linarith

omit [ProperSpace E] in
private lemma tail_sum_bound_of_kl_core {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q F_star ε : ℝ} {κ : ℝ → ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hκ_conc : ConcaveOn ℝ (Set.Icc 0 ε) κ) (hκ0 : κ 0 = 0)
    (hκ_diff : ∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ κ t ∧ 0 < deriv κ t)
    (hstrict : ∀ k, F_star < (dcObj f ψ g (x k)).toReal)
    (k₀ : ℕ) (hkl_seq : ∀ k ≥ k₀ + 1,
      (dcObj f ψ g (x k)).toReal - F_star < ε ∧
      1 ≤ deriv κ ((dcObj f ψ g (x k)).toReal - F_star) *
        stationarityResidual (dcObj f ψ g) (x k)) :
    ∃ C > (0 : ℝ), ∀ k ≥ k₀ + 1, ∀ N : ℕ,
      ∑ j ∈ Finset.range N, ‖x (k + j + 1) - x (k + j)‖ ≤
        C * κ ((dcObj f ψ g (x k)).toReal - F_star) +
          ((min p q : ℕ) : ℝ) * ‖x k - x (k - 1)‖ := by
  obtain ⟨C_x, hCx_pos, hCx⟩ := theorem1_exists_step_bound h hMp hMq hx
  let C_pq : ℝ := hoDcGradConst p q L_p L_q M_p M_q C_x
  have hC_pq_pos : 0 < C_pq := hoDcGradConst_pos h.hf_lip.nonneg h.hg_lip.nonneg hMp hMq hCx_pos
  let m : ℕ := min p q
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast lt_min (Nat.succ_le_iff.mp h.hp) (Nat.succ_le_iff.mp h.hq)
  let A_m : ℝ := if p ≤ q then (M_p - L_p) / ((p + 1).factorial : ℝ)
    else (M_q - L_q) / ((q + 1).factorial : ℝ)
  have hAm_pos : 0 < A_m := by
    dsimp [A_m]
    split_ifs
    · exact div_pos (sub_pos.mpr hMp) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    · exact div_pos (sub_pos.mpr hMq) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  let C : ℝ := C_pq / A_m
  have hC_pos : 0 < C := div_pos hC_pq_pos hAm_pos
  refine ⟨C, hC_pos, fun k hk N ↦ ?_⟩
  let F : ℕ → ℝ := fun n ↦ (dcObj f ψ g (x n)).toReal
  let Δ : ℕ → ℝ := fun n ↦ κ (F n - F_star) - κ (F (n + 1) - F_star)
  have hstep_ineq : ∀ n ≥ k₀ + 1,
      ‖x (n + 1) - x n‖ ≤
        C * Δ n + (m : ℝ) * (‖x n - x (n - 1)‖ - ‖x (n + 1) - x n‖) := by
    intro n hn
    obtain ⟨hn_lt_ε, hn_kl⟩ := hkl_seq n hn
    have hn_pos : 0 < F n - F_star := sub_pos.mpr (hstrict n)
    have hn1_pos : 0 < F (n + 1) - F_star := sub_pos.mpr (hstrict (n + 1))
    have hn_anti : F (n + 1) ≤ F n := (theorem1_antitone_dcObj h hMp hMq hx) (Nat.le_succ n)
    have hgrad_n : stationarityResidual (dcObj f ψ g) (x n) ≤
        C_pq * ‖x n - x (n - 1)‖ ^ m := by
      have heq : (n - 1) + 1 = n := by omega
      have hb := theorem2_subgradient_bound h hMp hMq hx hCx (n - 1)
      rwa [heq] at hb
    have hdκ_pos : 0 < deriv κ (F n - F_star) := (hκ_diff (F n - F_star) ⟨hn_pos, hn_lt_ε⟩).2
    have hkl3 : 1 ≤ deriv κ (F n - F_star) * C_pq * ‖x n - x (n - 1)‖ ^ m := by
      calc (1 : ℝ) ≤ deriv κ (F n - F_star) * stationarityResidual (dcObj f ψ g) (x n) := hn_kl
        _ ≤ deriv κ (F n - F_star) * (C_pq * ‖x n - x (n - 1)‖ ^ m) :=
            mul_le_mul_of_nonneg_left hgrad_n hdκ_pos.le
        _ = deriv κ (F n - F_star) * C_pq * ‖x n - x (n - 1)‖ ^ m := by ring
    have hconc : deriv κ (F n - F_star) * (F n - F (n + 1)) ≤ Δ n := by
      have hsub_eq : (F n - F_star) - (F (n + 1) - F_star) = F n - F (n + 1) := by ring
      rw [← hsub_eq]
      exact concaveOn_Icc_mul_sub_le_sub hκ_conc hκ_diff hn1_pos.le (by linarith) hn_lt_ε hn_pos
    have hdesc_n : A_m * ‖x (n + 1) - x n‖ ^ (m + 1) ≤ F n - F (n + 1) :=
      step_rpow_min_succ_le_sub h hMp hMq hx n
    have hpow_bound : ‖x (n + 1) - x n‖ ^ (m + 1) ≤ (C * Δ n) * ‖x n - x (n - 1)‖ ^ m := by
      have hmul : A_m * ‖x (n + 1) - x n‖ ^ (m + 1) ≤
          (C_pq * ‖x n - x (n - 1)‖ ^ m) * Δ n := by
        calc A_m * ‖x (n + 1) - x n‖ ^ (m + 1)
            ≤ F n - F (n + 1) := hdesc_n
          _ = 1 * (F n - F (n + 1)) := (one_mul _).symm
          _ ≤ (deriv κ (F n - F_star) * C_pq * ‖x n - x (n - 1)‖ ^ m) * (F n - F (n + 1)) :=
              mul_le_mul_of_nonneg_right hkl3 (sub_nonneg.mpr hn_anti)
          _ = (C_pq * ‖x n - x (n - 1)‖ ^ m) * (deriv κ (F n - F_star) * (F n - F (n + 1))) := by
              ring
          _ ≤ (C_pq * ‖x n - x (n - 1)‖ ^ m) * Δ n :=
              mul_le_mul_of_nonneg_left hconc
                (mul_nonneg hC_pq_pos.le (pow_nonneg (norm_nonneg _) _))
      dsimp [C]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hAm_pos]
      linarith
    have hΔ_nonneg : 0 ≤ Δ n :=
      (mul_nonneg hdκ_pos.le (sub_nonneg.mpr hn_anti)).trans hconc
    let w₁ : ℝ := 1 / ((m : ℝ) + 1)
    let w₂ : ℝ := (m : ℝ) / ((m : ℝ) + 1)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hw₁ : 0 ≤ w₁ := div_nonneg zero_le_one hm1_pos.le
    have hw₂ : 0 ≤ w₂ := div_nonneg hm_pos.le hm1_pos.le
    have hw12 : w₁ + w₂ = 1 := by
      dsimp [w₁, w₂]
      field_simp [hm1_pos.ne']
      ring
    have hrpow_w₁ := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hpow_bound hw₁
    have hlhs_w₁ : (‖x (n + 1) - x n‖ ^ (m + 1)) ^ w₁ = ‖x (n + 1) - x n‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      have hexp : (((m + 1 : ℕ) : ℝ)) * w₁ = 1 := by
        dsimp [w₁]
        push_cast
        field_simp [hm1_pos.ne']
      rw [hexp, Real.rpow_one]
    have hrhs_w₁ : ((C * Δ n) * ‖x n - x (n - 1)‖ ^ m) ^ w₁ =
        (C * Δ n) ^ w₁ * ‖x n - x (n - 1)‖ ^ w₂ := by
      rw [Real.mul_rpow (mul_nonneg hC_pos.le hΔ_nonneg) (pow_nonneg (norm_nonneg _) _),
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 2
      dsimp [w₁, w₂]
      ring
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
      (mul_nonneg hC_pos.le hΔ_nonneg) (norm_nonneg (x n - x (n - 1))) hw12
    have hlin : ‖x (n + 1) - x n‖ ≤ w₁ * (C * Δ n) + w₂ * ‖x n - x (n - 1)‖ := by
      rw [hlhs_w₁, hrhs_w₁] at hrpow_w₁
      exact hrpow_w₁.trans hamgm
    have hmul_m1 := mul_le_mul_of_nonneg_left hlin hm1_pos.le
    have h1 : ((m : ℝ) + 1) * (w₁ * (C * Δ n) + w₂ * ‖x n - x (n - 1)‖) =
        C * Δ n + (m : ℝ) * ‖x n - x (n - 1)‖ := by
      dsimp [w₁, w₂]
      field_simp [hm1_pos.ne']
    linarith
  have hsum : ∑ j ∈ Finset.range N, ‖x (k + j + 1) - x (k + j)‖ ≤
      ∑ j ∈ Finset.range N,
        (C * Δ (k + j) + (m : ℝ) * (‖x (k + j) - x (k + j - 1)‖ - ‖x (k + j + 1) - x (k + j)‖)) :=
    Finset.sum_le_sum fun j _ ↦ hstep_ineq (k + j) (by omega)
  have htel_Δ : ∑ j ∈ Finset.range N, Δ (k + j) =
      κ (F k - F_star) - κ (F (k + N) - F_star) := by
    have h := Finset.sum_range_sub' (fun j ↦ κ (F (k + j) - F_star)) N
    simpa [Δ, Nat.add_assoc] using h
  have htel_x : ∑ j ∈ Finset.range N,
      (‖x (k + j) - x (k + j - 1)‖ - ‖x (k + j + 1) - x (k + j)‖) =
      ‖x k - x (k - 1)‖ - ‖x (k + N) - x (k + N - 1)‖ := by
    have h := Finset.sum_range_sub' (fun j ↦ ‖x (k + j) - x (k + j - 1)‖) N
    simpa [Nat.add_assoc] using h
  have hκN_nonneg : 0 ≤ κ (F (k + N) - F_star) :=
    concaveOn_Icc_nonneg hκ_conc hκ0 hκ_diff (sub_nonneg.mpr (hstrict (k + N)).le)
      (hkl_seq (k + N) (by omega)).1
  have hxN_nonneg : 0 ≤ ‖x (k + N) - x (k + N - 1)‖ := norm_nonneg _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htel_Δ, htel_x] at hsum
  nlinarith [mul_nonneg hC_pos.le hκN_nonneg, mul_nonneg hm_pos.le hxN_nonneg]

omit [ProperSpace E] in
private lemma step_norm_eq_zero_of_dcObj_eq {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q F_star : ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hF_ge : ∀ m, F_star ≤ (dcObj f ψ g (x m)).toReal)
    {k₀ k : ℕ} (hk₀ : (dcObj f ψ g (x k₀)).toReal = F_star) (hk : k₀ ≤ k) :
    ‖x (k + 1) - x k‖ = 0 := by
  have hanti := theorem1_antitone_dcObj h hMp hMq hx
  have hFk : (dcObj f ψ g (x k)).toReal = F_star :=
    le_antisymm ((hanti hk).trans hk₀.le) (hF_ge k)
  have hFk1 : (dcObj f ψ g (x (k + 1))).toReal = F_star :=
    le_antisymm ((hanti (Nat.le_succ_of_le hk)).trans hk₀.le) (hF_ge (k + 1))
  have hdec := theorem1_descent h hMp hMq hx k
  let c : ℝ := 2 * Real.sqrt (((M_p - L_p) / ((p + 1).factorial : ℝ)) *
    ((M_q - L_q) / ((q + 1).factorial : ℝ)))
  have hc_pos : 0 < c := by
    dsimp [c]
    have h1 := div_pos (sub_pos.mpr hMp) (Nat.cast_pos.mpr (Nat.factorial_pos (p + 1)))
    have h2 := div_pos (sub_pos.mpr hMq) (Nat.cast_pos.mpr (Nat.factorial_pos (q + 1)))
    positivity
  have hle0 : c * ‖x (k + 1) - x k‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2) ≤ 0 := by dsimp [c]; linarith
  have hpow0 : ‖x (k + 1) - x k‖ ^ (((p + q + 2 : ℕ) : ℝ) / 2) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle0 hc_pos) (Real.rpow_nonneg (norm_nonneg _) _)
  exact (Real.rpow_eq_zero (norm_nonneg _) (by positivity)).mp hpow0

private lemma theorem3_core {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q F_star δ ε : ℝ} {κ : ℝ → ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hbdd : Bornology.IsBounded (Set.range x))
    (hconst : ∀ y ∈ {y : E | MapClusterPt y atTop x}, (dcObj f ψ g y).toReal = F_star)
    (hδ : 0 < δ) (hε : 0 < ε) (hκ_conc : ConcaveOn ℝ (Set.Icc 0 ε) κ) (hκ0 : κ 0 = 0)
    (hκ_diff : ∀ t ∈ Set.Ioo 0 ε, DifferentiableAt ℝ κ t ∧ 0 < deriv κ t)
    (hkl_seq : ∀ k ≥ 1, Metric.infDist (x k) {y : E | MapClusterPt y atTop x} ≤ δ →
      (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x k)).Nonempty →
      dcObj f ψ g (x k) ≠ ⊥ → dcObj f ψ g (x k) ≠ ⊤ →
      F_star < (dcObj f ψ g (x k)).toReal → (dcObj f ψ g (x k)).toReal < F_star + ε →
      1 ≤ deriv κ ((dcObj f ψ g (x k)).toReal - F_star) *
        stationarityResidual (dcObj f ψ g) (x k)) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ∃ x_star : E, Tendsto x atTop (𝓝 x_star) ∧ IsStationaryPoint (dcObj f ψ g) x_star := by
  let Ω : Set E := {y : E | MapClusterPt y atTop x}
  obtain ⟨⟨hΩ_ne, _, _, _, hinf⟩, _⟩ := lemma1_clusterSet_properties h hMp hMq hx hbdd
  obtain ⟨F_lim, hF_lim_const, hF_lim_tendsto⟩ := clusterSet_const_and_tendsto h hMp hMq hx
  obtain ⟨y₀, hy₀⟩ := hΩ_ne
  rw [(hF_lim_const y₀ hy₀).symm.trans (hconst y₀ hy₀)] at hF_lim_tendsto
  let F : ℕ → ℝ := fun k ↦ (dcObj f ψ g (x k)).toReal
  have hF_ge : ∀ k, F_star ≤ F k := fun k ↦
    (theorem1_antitone_dcObj h hMp hMq hx).le_of_tendsto hF_lim_tendsto k
  have hfinish : Summable (fun k ↦ ‖x (k + 1) - x k‖) →
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
        ∃ x_star : E, Tendsto x atTop (𝓝 x_star) ∧ IsStationaryPoint (dcObj f ψ g) x_star := by
    intro hsum
    obtain ⟨x_star, hx_lim⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_summable_dist (f := x)
        (hsum.congr fun n ↦ by rw [dist_eq_norm, norm_sub_rev]))
    have hx_clust : MapClusterPt x_star atTop x := by
      rw [mapClusterPt_iff_frequently]
      intro U hU
      refine Filter.frequently_atTop.mpr fun N ↦ ?_
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hx_lim.eventually hU)
      exact ⟨max M N, le_max_right M N, hM _ (le_max_left M N)⟩
    exact ⟨hsum, x_star, hx_lim, theorem2_limit_point_stationary h hMp hMq hx hx_clust⟩
  by_cases hex_eq : ∃ k₀ : ℕ, F k₀ = F_star
  · obtain ⟨k₀, hk₀⟩ := hex_eq
    have hsum_shift : Summable (fun j ↦ ‖x (k₀ + j + 1) - x (k₀ + j)‖) :=
      summable_of_sum_range_le (fun _ ↦ norm_nonneg _) fun N ↦ by
        rw [Finset.sum_eq_zero fun j _ ↦ step_norm_eq_zero_of_dcObj_eq h hMp hMq hx hF_ge hk₀
          (Nat.le_add_right k₀ j)]
    exact hfinish ((summable_nat_add_iff k₀).mp
      (by simpa [Nat.add_assoc, Nat.add_comm] using hsum_shift))
  · push Not at hex_eq
    have hstrict : ∀ k, F_star < F k := fun k ↦ lt_of_le_of_ne (hF_ge k) (Ne.symm (hex_eq k))
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hinf δ hδ
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hF_lim_tendsto.eventually (Iio_mem_nhds (lt_add_of_pos_right F_star hε)))
    let k₀ : ℕ := max N₁ N₂
    obtain ⟨C, _, hbound⟩ := tail_sum_bound_of_kl_core h hMp hMq hx hκ_conc hκ0
      hκ_diff hstrict k₀ fun k hk ↦ by
        have hd := hN₁ k ((le_max_left N₁ N₂).trans (by omega))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hd
        have hlt_ε : F k < F_star + ε := hN₂ k ((le_max_right N₁ N₂).trans (by omega))
        have heq_k : (k - 1) + 1 = k := by omega
        have hne_k : (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x k)).Nonempty := by
          rw [← heq_k]
          exact hx.nonempty_limitingSubdiff_dcObj_succ h.hp h.hq h.hf_contDiff h.hg_contDiff
            (k - 1)
        refine ⟨by linarith, hkl_seq k (by omega) hd.le hne_k (dcObj_ne_bot (h.hψ_ne_bot _))
          ((dcObj_ne_top_iff _ _ _ _).mpr (hx.psi_ne_top k)) (hstrict k) hlt_ε⟩
    have hsum_shift : Summable (fun j ↦ ‖x ((k₀ + 1) + j + 1) - x ((k₀ + 1) + j)‖) :=
      summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (hbound (k₀ + 1) le_rfl)
    exact hfinish ((summable_nat_add_iff (k₀ + 1)).mp
      (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsum_shift))

/-- Finite-length property and whole-sequence convergence of Algorithm HO-DC under the
Kurdyka–Łojasiewicz inequality (Theorem 5.1, Eqs. (22)–(27)), handling
both `p ≤ q` and `q < p`. -/
theorem theorem3_finite_length_and_convergence {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ}
    {L_p L_q M_p M_q F_star δ ε : ℝ} {κ : ℝ → ℝ} {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hbdd : Bornology.IsBounded (Set.range x))
    (hconst : ∀ y ∈ {y : E | MapClusterPt y atTop x}, (dcObj f ψ g y).toReal = F_star)
    (hkl : SatisfiesPaperKLOn (dcObj f ψ g)
      {y : E | MapClusterPt y atTop x} F_star δ ε κ) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ∃ x_star : E, Tendsto x atTop (𝓝 x_star) ∧ IsStationaryPoint (dcObj f ψ g) x_star := by
  rcases hkl with ⟨hδ, hε, hκ_conc, hκ0, hκ_diff, hkl_pt⟩
  exact theorem3_core h hMp hMq hx hbdd hconst hδ hε hκ_conc hκ0 hκ_diff
    fun k _ ↦ hkl_pt (x k)

end Theorem3

/-! ### Sublinear and Linear Convergence Rates under Semi-Algebraic KL -/

section Theorem4

private lemma sublinear_rate_of_rpow_recurrence {ζ : ℕ → ℝ} {α C₁ : ℝ} {K₁ : ℕ}
    (hα_pos : 0 < α) (hα_lt : α < 1) (hC₁_pos : 0 < C₁)
    (hζ_pos : ∀ k, 0 < ζ k) (hζ_anti : Antitone ζ)
    (hrec : ∀ k ≥ K₁, ζ k ≤ C₁ * (ζ (k - 1) - ζ k) ^ α) :
    ∃ c₁ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ζ k ≤ c₁ / (k : ℝ) ^ (α / (1 - α)) := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  let γ : ℝ := (1 - α) / α
  have hγ_pos : 0 < γ := div_pos h1α_pos hα_pos
  let μ₁ : ℝ := γ * (2 * C₁) ^ (-1 / α)
  let μ₂ : ℝ := (2 ^ γ - 1) * ζ K₁ ^ (-γ)
  have h2γ_gt : 1 < (2 : ℝ) ^ γ := Real.one_lt_rpow one_lt_two hγ_pos
  have hμ₁_pos : 0 < μ₁ := mul_pos hγ_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hμ₂_pos : 0 < μ₂ :=
    mul_pos (sub_pos.mpr h2γ_gt) (Real.rpow_pos_of_pos (hζ_pos K₁) _)
  let μ : ℝ := min μ₁ μ₂
  have hμ_pos : 0 < μ := lt_min hμ₁_pos hμ₂_pos
  have hinc : ∀ k ≥ K₁ + 1, μ ≤ ζ k ^ (-γ) - ζ (k - 1) ^ (-γ) := by
    intro k hk
    have hk_le : ζ k ≤ ζ (k - 1) := hζ_anti (Nat.sub_le k 1)
    have hk_lt : ζ k < ζ (k - 1) := by
      refine lt_of_le_of_ne hk_le fun heq ↦ ?_
      have h0 := hrec k (by omega)
      rw [heq, sub_self, Real.zero_rpow hα_pos.ne', mul_zero] at h0
      linarith [hζ_pos (k - 1)]
    by_cases hdouble : ζ (k - 1) ≤ 2 * ζ k
    · have hderiv : ∀ t ∈ Set.Icc (ζ k) (ζ (k - 1)),
          HasDerivAt (fun s : ℝ ↦ s ^ (-γ)) ((-γ) * t ^ (-1 / α)) t := by
        intro t ht
        have ht_pos : 0 < t := (hζ_pos k).trans_le ht.1
        have hd := Real.hasDerivAt_rpow_const (x := t) (p := -γ) (Or.inl ht_pos.ne')
        convert hd using 2
        dsimp [γ]
        field_simp [hα_pos.ne']
        ring_nf
      have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (-γ)) (Set.Icc (ζ k) (ζ (k - 1))) := fun t ht ↦
        (hderiv t ht).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (-γ))
        (fun s ↦ (-γ) * s ^ (-1 / α)) hk_lt hcont (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
      have hdiff_eq : ζ k ^ (-γ) - ζ (k - 1) ^ (-γ) =
          γ * ξ ^ (-1 / α) * (ζ (k - 1) - ζ k) := by
        rw [eq_div_iff (sub_ne_zero.mpr hk_lt.ne')] at hξ_eq
        linarith
      have hξ_pos : 0 < ξ := (hζ_pos k).trans hξ_mem.1
      have hξ_pow : (2 * ζ k) ^ (-1 / α) ≤ ξ ^ (-1 / α) :=
        Real.rpow_le_rpow_of_nonpos hξ_pos (hξ_mem.2.le.trans hdouble)
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα_pos.le)
      have hstep_rpow : (ζ k / C₁) ^ (1 / α) ≤ ζ (k - 1) - ζ k := by
        have h1 : ζ k / C₁ ≤ (ζ (k - 1) - ζ k) ^ α := by
          rw [div_le_iff₀ hC₁_pos]
          linarith [hrec k (by omega)]
        have h2 := Real.rpow_le_rpow (div_nonneg (hζ_pos k).le hC₁_pos.le) h1
          (div_nonneg zero_le_one hα_pos.le)
        rwa [← Real.rpow_mul (sub_nonneg.mpr hk_le), mul_one_div_cancel hα_pos.ne',
          Real.rpow_one] at h2
      have hprod_eq : (2 * ζ k) ^ (-1 / α) * (ζ k / C₁) ^ (1 / α) = (2 * C₁) ^ (-1 / α) := by
        have hζk_pos := hζ_pos k
        rw [Real.mul_rpow two_pos.le hζk_pos.le, Real.div_rpow hζk_pos.le hC₁_pos.le]
        have hcancel : ζ k ^ (-1 / α) * ζ k ^ (1 / α) = 1 := by
          rw [← Real.rpow_add hζk_pos, show (-1 / α + 1 / α : ℝ) = 0 by ring, Real.rpow_zero]
        have hC₁_eq : (C₁ ^ (1 / α))⁻¹ = C₁ ^ (-1 / α) := by
          rw [← Real.rpow_neg hC₁_pos.le, neg_div]
        calc (2 : ℝ) ^ (-1 / α) * ζ k ^ (-1 / α) * (ζ k ^ (1 / α) / C₁ ^ (1 / α))
            = (2 : ℝ) ^ (-1 / α) * (ζ k ^ (-1 / α) * ζ k ^ (1 / α)) * (C₁ ^ (1 / α))⁻¹ := by
              rw [div_eq_mul_inv]; ring
          _ = (2 * C₁) ^ (-1 / α) := by
              rw [hcancel, mul_one, hC₁_eq, ← Real.mul_rpow two_pos.le hC₁_pos.le]
      refine (min_le_left μ₁ μ₂).trans ?_
      rw [hdiff_eq, show μ₁ = γ * ((2 * C₁) ^ (-1 / α)) from rfl, ← hprod_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hξ_pow hstep_rpow
        (Real.rpow_nonneg (div_nonneg (hζ_pos k).le hC₁_pos.le) _)
        (Real.rpow_nonneg (by positivity) _)) hγ_pos.le
    · push Not at hdouble
      have h1 : ζ (k - 1) ^ (-γ) ≤ (2 * ζ k) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos two_pos (hζ_pos k)) hdouble.le
          (neg_nonpos.mpr hγ_pos.le)
      have h2 : (2 * ζ k) ^ (-γ) = (2 : ℝ) ^ (-γ) * ζ k ^ (-γ) :=
        Real.mul_rpow (by norm_num) (hζ_pos k).le
      have h3 : (2 : ℝ) ^ γ * ζ (k - 1) ^ (-γ) ≤ ζ k ^ (-γ) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos two_pos γ).le
        rw [h2, ← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero,
          one_mul] at hmul
        exact hmul
      have h4 : ζ K₁ ^ (-γ) ≤ ζ (k - 1) ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos (hζ_pos (k - 1)) (hζ_anti (by omega))
          (neg_nonpos.mpr hγ_pos.le)
      refine (min_le_right μ₁ μ₂).trans ?_
      dsimp [μ₂]
      nlinarith [sub_pos.mpr h2γ_gt]
  have htel : ∀ j : ℕ, (j : ℝ) * μ ≤ ζ (K₁ + j) ^ (-γ) := by
    intro j
    induction j with
    | zero => simp [Real.rpow_nonneg (hζ_pos K₁).le]
    | succ j ih =>
      have hstep := hinc (K₁ + j + 1) (by omega)
      have hsub : K₁ + j + 1 - 1 = K₁ + j := by omega
      rw [hsub] at hstep
      have hassoc : K₁ + (j + 1) = K₁ + j + 1 := by omega
      rw [hassoc, Nat.cast_add, Nat.cast_one]
      linarith
  let K₀ : ℕ := max (K₁ + 1) (2 * K₁)
  let c₁ : ℝ := (μ / 2) ^ (-α / (1 - α))
  refine ⟨c₁, Real.rpow_pos_of_pos (half_pos hμ_pos) _, K₀, fun k hk ↦ ?_⟩
  have hk_ge_K₁ : K₁ ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2j : (k : ℝ) ≤ 2 * ((k - K₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - K₁))
  have hlow : (μ / 2) * (k : ℝ) ≤ ζ k ^ (-γ) := by
    have h1 := htel (k - K₁)
    rw [Nat.add_sub_of_le hk_ge_K₁] at h1
    nlinarith [hμ_pos]
  have hrpow := Real.rpow_le_rpow_of_nonpos (mul_pos (half_pos hμ_pos) hk_pos) hlow
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα_pos.le) h1α_pos.le)
  have hlhs_eq : ((μ / 2) * (k : ℝ)) ^ (-α / (1 - α)) = c₁ / (k : ℝ) ^ (α / (1 - α)) := by
    dsimp [c₁]
    rw [Real.mul_rpow (half_pos hμ_pos).le hk_pos.le,
      show -α / (1 - α) = -(α / (1 - α)) by ring, Real.rpow_neg hk_pos.le, ← div_eq_mul_inv]
  have hrhs_eq : (ζ k ^ (-γ)) ^ (-α / (1 - α)) = ζ k := by
    rw [← Real.rpow_mul (hζ_pos k).le]
    have hexp : (-γ) * (-α / (1 - α)) = 1 := by
      dsimp [γ]; field_simp [hα_pos.ne', h1α_pos.ne']
    rw [hexp, Real.rpow_one]
  linarith

private lemma linear_rate_of_recurrence {ζ : ℕ → ℝ} {C₂ : ℝ} {K₁ : ℕ}
    (hC₂_pos : 0 < C₂) (hζ_nonneg : ∀ k, 0 ≤ ζ k)
    (hrec : ∀ k ≥ K₁, ζ k ≤ C₂ * (ζ (k - 1) - ζ k)) :
    ∃ c₀ > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ζ k ≤ c₀ * ρ ^ k := by
  let ρ : ℝ := C₂ / (1 + C₂)
  have h1C_pos : 0 < 1 + C₂ := by linarith
  have hρ_pos : 0 < ρ := div_pos hC₂_pos h1C_pos
  have hρ_lt_one : ρ < 1 := (div_lt_one h1C_pos).mpr (by linarith)
  have hstep : ∀ k ≥ K₁, ζ k ≤ ρ * ζ (k - 1) := by
    intro k hk
    have h1 := hrec k hk
    dsimp [ρ]; rw [div_mul_eq_mul_div, le_div_iff₀ h1C_pos]; linarith
  have hpow : ∀ j : ℕ, ζ (K₁ + j) ≤ ρ ^ j * ζ K₁ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hstep (K₁ + j + 1) (by omega)
      have hsub : K₁ + j + 1 - 1 = K₁ + j := by omega
      rw [hsub] at h1
      calc ζ (K₁ + (j + 1)) = ζ (K₁ + j + 1) := by ring_nf
        _ ≤ ρ * ζ (K₁ + j) := h1
        _ ≤ ρ * (ρ ^ j * ζ K₁) := mul_le_mul_of_nonneg_left ih hρ_pos.le
        _ = ρ ^ (j + 1) * ζ K₁ := by rw [pow_succ]; ring
  let c₀ : ℝ := (ζ K₁ + 1) * ρ⁻¹ ^ K₁
  have hc₀_pos : 0 < c₀ := mul_pos (by linarith [hζ_nonneg K₁]) (pow_pos (inv_pos.mpr hρ_pos) _)
  refine ⟨c₀, hc₀_pos, ρ, ⟨hρ_pos, hρ_lt_one⟩, K₁, fun k hk ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have heq : ρ⁻¹ ^ K₁ * ρ ^ (K₁ + j) = ρ ^ j := by
    rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ_pos.ne', one_pow, one_mul]
  calc ζ (K₁ + j) ≤ ρ ^ j * ζ K₁ := hpow j
    _ ≤ ρ ^ j * (ζ K₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρ_pos.le _)
    _ = c₀ * ρ ^ (K₁ + j) := by dsimp [c₀]; rw [← heq]; ring

private noncomputable def tailStepNorm {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) (k : ℕ) : ℝ :=
  ∑' j : ℕ, ‖x (k + j + 1) - x (k + j)‖

private lemma summable_shift_step {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E}
    (hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖)) (k : ℕ) :
    Summable (fun j : ℕ ↦ ‖x (k + j + 1) - x (k + j)‖) :=
  ((summable_nat_add_iff k).mpr hsum).congr fun j ↦ by simp [Nat.add_comm]

private lemma tailStepNorm_nonneg {E : Type*} [SeminormedAddCommGroup E]
    (x : ℕ → E) (k : ℕ) : 0 ≤ tailStepNorm x k :=
  tsum_nonneg fun _ ↦ norm_nonneg _

private lemma tailStepNorm_sub_succ {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E}
    (hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖)) (k : ℕ) :
    tailStepNorm x k - tailStepNorm x (k + 1) = ‖x (k + 1) - x k‖ := by
  have hts := (summable_shift_step hsum k).tsum_eq_zero_add
  simp only [Nat.add_zero] at hts
  have hshift :
      (∑' j : ℕ, ‖x (k + (j + 1) + 1) - x (k + (j + 1))‖) = tailStepNorm x (k + 1) := by
    dsimp [tailStepNorm]; congr 1; ext j; ring_nf
  rw [hshift] at hts
  change tailStepNorm x k = ‖x (k + 1) - x k‖ + tailStepNorm x (k + 1) at hts
  linarith

private lemma tailStepNorm_antitone {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E}
    (hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖)) :
    Antitone (tailStepNorm x) :=
  antitone_nat_of_succ_le fun k ↦ by
    have := tailStepNorm_sub_succ hsum k
    linarith [norm_nonneg (x (k + 1) - x k)]

private lemma dist_le_tailStepNorm {E : Type*} [NormedAddCommGroup E] {x : ℕ → E} {x_star : E}
    (hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖))
    (hx_lim : Tendsto x atTop (𝓝 x_star)) (k : ℕ) :
    ‖x k - x_star‖ ≤ tailStepNorm x k := by
  have hsum_k := summable_shift_step hsum k
  have hfin : ∀ N : ℕ, ‖x k - x (k + N)‖ ≤ tailStepNorm x k := by
    intro N
    have htri : ‖x k - x (k + N)‖ ≤ ∑ j ∈ Finset.range N, ‖x (k + j + 1) - x (k + j)‖ := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have heq : x k - x (k + (N + 1)) =
            (x k - x (k + N)) - (x (k + N + 1) - x (k + N)) := by abel
        linarith [norm_sub_le (x k - x (k + N)) (x (k + N + 1) - x (k + N)), congrArg norm heq]
    exact htri.trans (hsum_k.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _)
  have hx_shift : Tendsto (fun N ↦ x (k + N)) atTop (𝓝 x_star) :=
    (hx_lim.comp (tendsto_add_atTop_nat k)).congr fun N ↦ by simp [Nat.add_comm]
  have hlim_k : Tendsto (fun N ↦ ‖x k - x (k + N)‖) atTop (𝓝 ‖x k - x_star‖) :=
    ((tendsto_const_nhds (x := x k)).sub hx_shift).norm
  exact le_of_tendsto hlim_k (Filter.Eventually.of_forall hfin)

private lemma tendsto_tailStepNorm_zero {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E}
    (hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖)) :
    Tendsto (tailStepNorm x) atTop (𝓝 0) := by
  have h2 : Tendsto (fun k ↦ (∑' i : ℕ, ‖x (i + 1) - x i‖) -
      ∑ i ∈ Finset.range k, ‖x (i + 1) - x i‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∑' i : ℕ, ‖x (i + 1) - x i‖)).sub
      hsum.hasSum.tendsto_sum_nat
  refine h2.congr fun k ↦ ?_
  have hsplit := hsum.sum_add_tsum_nat_add k
  have hshift : (∑' i : ℕ, ‖x (i + k + 1) - x (i + k)‖) = tailStepNorm x k := by
    dsimp [tailStepNorm]; congr 1; ext j; ring_nf
  rw [hshift] at hsplit
  linarith

private lemma theorem4_core {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p M_q F_star r σ_r δ ε : ℝ}
    {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hbdd : Bornology.IsBounded (Set.range x))
    (hconst : ∀ y ∈ {y : E | MapClusterPt y atTop x}, (dcObj f ψ g y).toReal = F_star)
    (hr : 1 < r) (hσ : 0 < σ_r) (hδ : 0 < δ) (hε : 0 < ε)
    (hkl_pt : ∀ x_pt : E, Metric.infDist x_pt {y : E | MapClusterPt y atTop x} ≤ δ →
      (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) x_pt).Nonempty →
      dcObj f ψ g x_pt ≠ ⊥ → dcObj f ψ g x_pt ≠ ⊤ →
      F_star < (dcObj f ψ g x_pt).toReal → (dcObj f ψ g x_pt).toReal < F_star + ε →
      (dcObj f ψ g x_pt).toReal - F_star ≤ σ_r * stationarityResidual (dcObj f ψ g) x_pt ^ r) :
    ∃ x_star : E, Tendsto x atTop (𝓝 x_star) ∧ IsStationaryPoint (dcObj f ψ g) x_star ∧
      (((r - 1) * (Nat.min p q : ℝ) < 1 →
          ∃ c₁ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀,
            ‖x k - x_star‖ ≤
              c₁ / (k : ℝ) ^ (((r - 1) * (Nat.min p q : ℝ)) /
                (1 - (r - 1) * (Nat.min p q : ℝ)))) ∧
        (1 ≤ (r - 1) * (Nat.min p q : ℝ) →
          ∃ c₀ > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ K₀ : ℕ, ∀ k ≥ K₀,
            ‖x k - x_star‖ ≤ c₀ * ρ ^ k)) := by
  let Ω : Set E := {y : E | MapClusterPt y atTop x}
  let κ : ℝ → ℝ := fun t ↦ σ_r ^ (1 / r) * (r / (r - 1)) * t ^ ((r - 1) / r)
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr
  have hα_exp_pos : 0 < (r - 1) / r := div_pos hr1_pos hr_pos
  obtain ⟨hκ_conc, hκ0, hκ_diff, hκ_point⟩ := paperPowerDesing_props (ε := ε) hr hσ
  have hkl_seq_pt : ∀ k : ℕ, Metric.infDist (x (k + 1)) Ω ≤ δ →
      dcObj f ψ g (x (k + 1)) ≠ ⊥ → dcObj f ψ g (x (k + 1)) ≠ ⊤ →
      F_star < (dcObj f ψ g (x (k + 1))).toReal →
      (dcObj f ψ g (x (k + 1))).toReal < F_star + ε →
      1 ≤ deriv κ ((dcObj f ψ g (x (k + 1))).toReal - F_star) *
        stationarityResidual (dcObj f ψ g) (x (k + 1)) := by
    intro k hdist hbot htop hgt hlt
    have hne := hx.nonempty_limitingSubdiff_dcObj_succ h.hp h.hq h.hf_contDiff h.hg_contDiff k
    exact hκ_point _ _ (sub_pos.mpr hgt) (stationarityResidual_nonneg _ _)
      (hkl_pt (x (k + 1)) hdist hne hbot htop hgt hlt)
  obtain ⟨⟨hΩ_ne, _, _, _, hinf⟩, _⟩ := lemma1_clusterSet_properties h hMp hMq hx hbdd
  obtain ⟨F_lim, hF_lim_const, hF_lim_tendsto⟩ := clusterSet_const_and_tendsto h hMp hMq hx
  obtain ⟨y₀, hy₀⟩ := hΩ_ne
  have hF_eq : F_lim = F_star := (hF_lim_const y₀ hy₀).symm.trans (hconst y₀ hy₀)
  rw [hF_eq] at hF_lim_tendsto
  obtain ⟨hsum, x_star, hx_lim, hx_stat⟩ := theorem3_core h hMp hMq hx hbdd hconst
    hδ hε hκ_conc hκ0 hκ_diff fun k _ hdist _ hbot htop hgt hlt ↦ by
      have heq : (k - 1) + 1 = k := by omega
      rw [← heq] at hdist hbot htop hgt hlt ⊢
      exact hkl_seq_pt (k - 1) hdist hbot htop hgt hlt
  refine ⟨x_star, hx_lim, hx_stat, ?_⟩
  let ζ : ℕ → ℝ := tailStepNorm x
  have hζ_nonneg : ∀ k, 0 ≤ ζ k := tailStepNorm_nonneg x
  have hζ_sub : ∀ k, ζ k - ζ (k + 1) = ‖x (k + 1) - x k‖ := tailStepNorm_sub_succ hsum
  have hζ_anti : Antitone ζ := tailStepNorm_antitone hsum
  have hdist_le_ζ : ∀ k, ‖x k - x_star‖ ≤ ζ k := dist_le_tailStepNorm hsum hx_lim
  let m : ℕ := Nat.min p q
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast lt_min (Nat.succ_le_iff.mp h.hp) (Nat.succ_le_iff.mp h.hq)
  let α : ℝ := (r - 1) * (m : ℝ)
  have hα_pos : 0 < α := mul_pos hr1_pos hm_pos
  by_cases hex_ζ0 : ∃ k₀ : ℕ, ζ k₀ = 0
  · obtain ⟨k₀, hk₀⟩ := hex_ζ0
    have hζ_zero : ∀ k ≥ k₀, ‖x k - x_star‖ ≤ 0 := fun k hk ↦
      (hdist_le_ζ k).trans (le_antisymm ((hζ_anti hk).trans hk₀.le) (hζ_nonneg k)).le
    refine ⟨fun _ ↦ ⟨1, zero_lt_one, max k₀ 1, fun k hk ↦
        (hζ_zero k (by omega)).trans (by positivity)⟩,
      fun _ ↦ ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, k₀, fun k hk ↦
        (hζ_zero k hk).trans (by positivity)⟩⟩
  · push Not at hex_ζ0
    have hζ_pos : ∀ k, 0 < ζ k := fun k ↦ lt_of_le_of_ne (hζ_nonneg k) (Ne.symm (hex_ζ0 k))
    let F : ℕ → ℝ := fun k ↦ (dcObj f ψ g (x k)).toReal
    have hF_ge : ∀ k, F_star ≤ F k := fun k ↦
      (theorem1_antitone_dcObj h hMp hMq hx).le_of_tendsto hF_lim_tendsto k
    have hstrict : ∀ k, F_star < F k := fun k ↦ lt_of_le_of_ne (hF_ge k) fun heq ↦ by
      have hall0 : ∀ j : ℕ, ‖x (k + j + 1) - x (k + j)‖ = 0 := fun j ↦
        step_norm_eq_zero_of_dcObj_eq h hMp hMq hx hF_ge heq.symm (Nat.le_add_right k j)
      have hζk0 : ζ k = 0 := by dsimp [ζ, tailStepNorm]; simp_rw [hall0]; exact tsum_zero
      linarith [hζ_pos k]
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hinf δ hδ
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hF_lim_tendsto.eventually (Iio_mem_nhds (lt_add_of_pos_right F_star hε)))
    let k₀ : ℕ := max N₁ N₂
    have hdist_k : ∀ k ≥ k₀ + 1, Metric.infDist (x k) Ω ≤ δ := fun k hk ↦ by
      have hd := hN₁ k ((le_max_left N₁ N₂).trans (by omega))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hd
      exact hd.le
    have hlt_ε_k : ∀ k ≥ k₀ + 1, F k < F_star + ε := fun k hk ↦
      hN₂ k ((le_max_right N₁ N₂).trans (by omega))
    obtain ⟨C, hC_pos, htail_bound⟩ := tail_sum_bound_of_kl_core h hMp hMq hx
      hκ_conc hκ0 hκ_diff hstrict k₀ fun k hk ↦ by
        have hdist := hdist_k k hk
        have hlt_ε := hlt_ε_k k hk
        have heq : (k - 1) + 1 = k := by omega
        refine ⟨by linarith, ?_⟩
        rw [← heq] at hdist hlt_ε ⊢
        exact hkl_seq_pt (k - 1) hdist (dcObj_ne_bot (h.hψ_ne_bot _))
          ((dcObj_ne_top_iff _ _ _ _).mpr (hx.psi_ne_top _)) (hstrict _) hlt_ε
    obtain ⟨C_x, hCx_pos, hCx⟩ := theorem1_exists_step_bound h hMp hMq hx
    let C_pq : ℝ := hoDcGradConst p q L_p L_q M_p M_q C_x
    have hC_pq_pos : 0 < C_pq := hoDcGradConst_pos h.hf_lip.nonneg h.hg_lip.nonneg hMp hMq hCx_pos
    let C_bar : ℝ := C * σ_r * (r / (r - 1)) * C_pq ^ (r - 1)
    have hCbar_pos : 0 < C_bar := mul_pos (by positivity) (Real.rpow_pos_of_pos hC_pq_pos _)
    have hζ_rec : ∀ k ≥ k₀ + 1,
        ζ k ≤ C_bar * (ζ (k - 1) - ζ k) ^ α + (m : ℝ) * (ζ (k - 1) - ζ k) := by
      intro k hk
      have hζ_le : ζ k ≤ C * κ (F k - F_star) + (m : ℝ) * ‖x k - x (k - 1)‖ :=
        (summable_shift_step hsum k).tsum_le_of_sum_range_le (htail_bound k hk)
      have heq : (k - 1) + 1 = k := by omega
      have hstep_eq : ‖x k - x (k - 1)‖ = ζ (k - 1) - ζ k := by
        have hs := hζ_sub (k - 1); rw [heq] at hs; exact hs.symm
      have hne_k : (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) (x k)).Nonempty := by
        rw [← heq]
        exact hx.nonempty_limitingSubdiff_dcObj_succ h.hp h.hq h.hf_contDiff h.hg_contDiff (k - 1)
      have hkl_k : F k - F_star ≤ σ_r * stationarityResidual (dcObj f ψ g) (x k) ^ r :=
        hkl_pt (x k) (hdist_k k hk) hne_k (dcObj_ne_bot (h.hψ_ne_bot _))
          ((dcObj_ne_top_iff _ _ _ _).mpr (hx.psi_ne_top k)) (hstrict k) (hlt_ε_k k hk)
      have hgrad_k : stationarityResidual (dcObj f ψ g) (x k) ≤
          C_pq * ‖x k - x (k - 1)‖ ^ m := by
        have hb := theorem2_subgradient_bound h hMp hMq hx hCx (k - 1); rwa [heq] at hb
      have hS_nn : 0 ≤ stationarityResidual (dcObj f ψ g) (x k) := stationarityResidual_nonneg _ _
      have hrpow1 : (F k - F_star) ^ ((r - 1) / r) ≤
          σ_r ^ ((r - 1) / r) * stationarityResidual (dcObj f ψ g) (x k) ^ (r - 1) := by
        calc (F k - F_star) ^ ((r - 1) / r)
            ≤ (σ_r * stationarityResidual (dcObj f ψ g) (x k) ^ r) ^ ((r - 1) / r) :=
              Real.rpow_le_rpow (sub_nonneg.mpr (hstrict k).le) hkl_k hα_exp_pos.le
          _ = σ_r ^ ((r - 1) / r) *
              (stationarityResidual (dcObj f ψ g) (x k) ^ r) ^ ((r - 1) / r) :=
              Real.mul_rpow hσ.le (Real.rpow_nonneg hS_nn _)
          _ = σ_r ^ ((r - 1) / r) * stationarityResidual (dcObj f ψ g) (x k) ^ (r - 1) := by
              rw [← Real.rpow_mul hS_nn]; congr 2; field_simp [hr_pos.ne']
      have hrpow2 : stationarityResidual (dcObj f ψ g) (x k) ^ (r - 1) ≤
          C_pq ^ (r - 1) * ‖x k - x (k - 1)‖ ^ α := by
        calc stationarityResidual (dcObj f ψ g) (x k) ^ (r - 1)
            ≤ (C_pq * ‖x k - x (k - 1)‖ ^ m) ^ (r - 1) :=
              Real.rpow_le_rpow hS_nn hgrad_k hr1_pos.le
          _ = C_pq ^ (r - 1) * (‖x k - x (k - 1)‖ ^ m) ^ (r - 1) :=
              Real.mul_rpow hC_pq_pos.le (pow_nonneg (norm_nonneg _) _)
          _ = C_pq ^ (r - 1) * ‖x k - x (k - 1)‖ ^ α := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 2; dsimp [α]; ring
      have hσ_mul : σ_r ^ (1 / r) * σ_r ^ ((r - 1) / r) = σ_r := by
        rw [← Real.rpow_add hσ, show 1 / r + (r - 1) / r = 1 by field_simp [hr_pos.ne']; ring,
          Real.rpow_one]
      have hκ_le : C * κ (F k - F_star) ≤ C_bar * (ζ (k - 1) - ζ k) ^ α := by
        dsimp [κ, C_bar]; rw [← hstep_eq]
        calc C * (σ_r ^ (1 / r) * (r / (r - 1)) * (F k - F_star) ^ ((r - 1) / r))
            ≤ C * (σ_r ^ (1 / r) * (r / (r - 1)) *
                (σ_r ^ ((r - 1) / r) * stationarityResidual (dcObj f ψ g) (x k) ^ (r - 1))) := by
              gcongr
          _ ≤ C * (σ_r ^ (1 / r) * (r / (r - 1)) *
                (σ_r ^ ((r - 1) / r) * (C_pq ^ (r - 1) * ‖x k - x (k - 1)‖ ^ α))) := by
              gcongr
          _ = C * (σ_r ^ (1 / r) * σ_r ^ ((r - 1) / r)) * (r / (r - 1)) *
                C_pq ^ (r - 1) * ‖x k - x (k - 1)‖ ^ α := by ring
          _ = C * σ_r * (r / (r - 1)) * C_pq ^ (r - 1) * ‖x k - x (k - 1)‖ ^ α := by rw [hσ_mul]
      rw [hstep_eq] at hζ_le; linarith
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp (tendsto_tailStepNorm_zero hsum) 1 zero_lt_one
    let K₁ : ℕ := max (k₀ + 1) (N₃ + 1)
    have hdiff_le1 : ∀ k ≥ K₁, ζ (k - 1) - ζ k ≤ 1 := fun k hk ↦ by
      have h1 := hN₃ (k - 1) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hζ_nonneg (k - 1))] at h1
      linarith [hζ_nonneg k]
    have hpow_cmp : ∀ {u a b : ℝ}, 0 ≤ u → u ≤ 1 → 0 < a → a ≤ b → u ^ b ≤ u ^ a := by
      intro u a b hu0 hu1 ha hab
      rcases eq_or_lt_of_le hu0 with rfl | hpos
      · rw [Real.zero_rpow (ha.trans_le hab).ne', Real.zero_rpow ha.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hu1 hab
    refine ⟨fun hα_lt ↦ ?_, fun hα_ge ↦ ?_⟩
    · obtain ⟨c₁, hc₁_pos, K₀, hrate⟩ := sublinear_rate_of_rpow_recurrence hα_pos hα_lt
        (add_pos hCbar_pos hm_pos) hζ_pos hζ_anti fun k hk ↦ by
          have hlin : ζ (k - 1) - ζ k ≤ (ζ (k - 1) - ζ k) ^ α := by
            have h1 := hpow_cmp (sub_nonneg.mpr (hζ_anti (Nat.sub_le k 1)))
              (hdiff_le1 k hk) hα_pos hα_lt.le
            rwa [Real.rpow_one] at h1
          have h1 := hζ_rec k (by omega)
          nlinarith [hm_pos]
      exact ⟨c₁, hc₁_pos, K₀, fun k hk ↦ (hdist_le_ζ k).trans (hrate k hk)⟩
    · obtain ⟨c₀, hc₀_pos, ρ, hρ_mem, K₀, hrate⟩ := linear_rate_of_recurrence
        (add_pos hCbar_pos hm_pos) hζ_nonneg fun k hk ↦ by
          have hrpow : (ζ (k - 1) - ζ k) ^ α ≤ ζ (k - 1) - ζ k := by
            have h1 := hpow_cmp (sub_nonneg.mpr (hζ_anti (Nat.sub_le k 1)))
              (hdiff_le1 k hk) zero_lt_one hα_ge
            rwa [Real.rpow_one] at h1
          have h1 := hζ_rec k (by omega)
          nlinarith [hCbar_pos]
      exact ⟨c₀, hc₀_pos, ρ, hρ_mem, K₀, fun k hk ↦ (hdist_le_ζ k).trans (hrate k hk)⟩

/-- Whole-sequence convergence with explicit sublinear (`(r - 1) min(p, q) < 1`) and linear
(`(r - 1) min(p, q) ≥ 1`) convergence rates under the semi-algebraic Kurdyka–Łojasiewicz
inequality. -/
theorem theorem4_convergence_and_rates {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {f g : E → ℝ} {ψ : E → EReal} {p q : ℕ} {L_p L_q M_p M_q F_star r σ_r δ ε : ℝ}
    {x : ℕ → E}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hbdd : Bornology.IsBounded (Set.range x))
    (hconst : ∀ y ∈ {y : E | MapClusterPt y atTop x}, (dcObj f ψ g y).toReal = F_star)
    (hkl : SatisfiesSemiAlgebraicKLOn (dcObj f ψ g)
      {y : E | MapClusterPt y atTop x} F_star r σ_r δ ε) :
    ∃ x_star : E, Tendsto x atTop (𝓝 x_star) ∧ IsStationaryPoint (dcObj f ψ g) x_star ∧
      (((r - 1) * (Nat.min p q : ℝ) < 1 →
          ∃ c₁ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀,
            ‖x k - x_star‖ ≤
              c₁ / (k : ℝ) ^ (((r - 1) * (Nat.min p q : ℝ)) /
                (1 - (r - 1) * (Nat.min p q : ℝ)))) ∧
        (1 ≤ (r - 1) * (Nat.min p q : ℝ) →
          ∃ c₀ > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ K₀ : ℕ, ∀ k ≥ K₀,
            ‖x k - x_star‖ ≤ c₀ * ρ ^ k)) := by
  rcases hkl with ⟨hr, hσ, hδ, hε, hkl_pt⟩
  exact theorem4_core h hMp hMq hx hbdd hconst hr hσ hδ hε hkl_pt

/-- Unconditional whole-sequence convergence and explicit sublinear/linear convergence rates on
`EuclideanSpace ℝ (Fin n)` when the composite DC objective is semialgebraic, deduced via the
Bolte–Daniilidis–Lewis nonsmooth semialgebraic Kurdyka–Łojasiewicz theorem. -/
theorem theorem4_of_isSemialgebraicEReal {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {ψ : EuclideanSpace ℝ (Fin n) → EReal}
    {p q : ℕ} {L_p L_q M_p M_q : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (h : Assumption1 f ψ g p q L_p L_q) (hMp : L_p < M_p) (hMq : L_q < M_q)
    (hx : IsHODCSequence f ψ g p q M_p M_q x)
    (hbdd : Bornology.IsBounded (Set.range x))
    (hsa : VariationalAnalysis.IsSemialgebraicEReal
      (fun z : Fin n → ℝ ↦ dcObj f ψ g (WithLp.toLp 2 z))) :
    ∃ x_star : EuclideanSpace ℝ (Fin n),
      Tendsto x atTop (𝓝 x_star) ∧ IsStationaryPoint (dcObj f ψ g) x_star ∧
      ∃ F_star r σ_r δ ε : ℝ,
        (∀ y ∈ {y : EuclideanSpace ℝ (Fin n) | MapClusterPt y atTop x},
          (dcObj f ψ g y).toReal = F_star) ∧
        SatisfiesSemiAlgebraicKLOn (dcObj f ψ g)
          {y : EuclideanSpace ℝ (Fin n) | MapClusterPt y atTop x} F_star r σ_r δ ε ∧
        (((r - 1) * (Nat.min p q : ℝ) < 1 →
            ∃ c₁ > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀,
              ‖x k - x_star‖ ≤
                c₁ / (k : ℝ) ^ (((r - 1) * (Nat.min p q : ℝ)) /
                  (1 - (r - 1) * (Nat.min p q : ℝ)))) ∧
          (1 ≤ (r - 1) * (Nat.min p q : ℝ) →
            ∃ c₀ > (0 : ℝ), ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ K₀ : ℕ, ∀ k ≥ K₀,
              ‖x k - x_star‖ ≤ c₀ * ρ ^ k)) := by
  let Ω : Set (EuclideanSpace ℝ (Fin n)) := {y | MapClusterPt y atTop x}
  obtain ⟨⟨hΩ_ne, hΩ_comp, _, _, _⟩, _⟩ := lemma1_clusterSet_properties h hMp hMq hx hbdd
  obtain ⟨F_star, hconst, _⟩ := clusterSet_const_and_tendsto h hMp hMq hx
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv
  have hsa_comp : VariationalAnalysis.IsSemialgebraicEReal (dcObj f ψ g ∘ e) := hsa
  let C_e : ℝ := ‖(e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ + 1
  have hCe_pos : 0 < C_e := by positivity
  have hex_loc : ∀ y : Ω, ∃ (rad η c θ : ℝ),
      0 < rad ∧ 0 < η ∧ 0 < c ∧ θ ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ z ∈ Metric.ball y.1 rad, dcObj f ψ g z ≠ ⊥ → dcObj f ψ g z ≠ ⊤ →
        (dcObj f ψ g z).toReal ∈ Set.Ioo F_star (F_star + η) →
        ∀ ξ ∈ VariationalAnalysis.limitingSubdiff (dcObj f ψ g) z,
          1 ≤ (c * C_e) * ((dcObj f ψ g z).toReal - F_star) ^ (-θ) * ‖ξ‖ := by
    intro y
    obtain ⟨V, hV, η, c, θ, hc, hθ, hdes, hkl_V⟩ :=
      VariationalAnalysis.exists_lojasiewiczProfile_subdiffKL_of_isSemialgebraicEReal
        hsa_comp (e.symm y.1)
    obtain ⟨rad, hrad, hball⟩ :=
      Metric.mem_nhds_iff.mp ((e.symm.continuous.continuousAt).preimage_mem_nhds hV)
    have hval_eq : ((dcObj f ψ g ∘ e) (e.symm y.1)).toReal = F_star := by
      simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
      exact hconst y.1 y.2
    rw [hval_eq] at hkl_V
    refine ⟨rad, η, c, θ, hrad, hdes.eta_pos, hc, hθ, fun z hz hbot htop hval ξ hξ ↦ ?_⟩
    set ζ : (Fin n → ℝ) →L[ℝ] ℝ := ξ.comp (e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))
    have hζ_mem : ζ ∈ VariationalAnalysis.limitingSubdiff (dcObj f ψ g ∘ e) (e.symm z) := by
      have heq_z : e (e.symm z) = z := e.apply_symm_apply z
      rw [← heq_z] at hξ
      exact (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e).mpr hξ
    have hcomp_z : ((dcObj f ψ g ∘ e) (e.symm z)).toReal = (dcObj f ψ g z).toReal := by
      simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    have h1 := hkl_V (e.symm z) (hball hz) (by simpa [hcomp_z] using hbot)
      (by simpa [hcomp_z] using htop) (by simpa [hcomp_z] using hval) ζ hζ_mem
    rw [hcomp_z, TauCeti.deriv_lojasiewiczProfile hθ.2 (sub_pos.mpr hval.1)] at h1
    have hnorm_ζ : ‖ζ‖ ≤ C_e * ‖ξ‖ := by
      calc ‖ζ‖ ≤ ‖ξ‖ * ‖(e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ := ξ.opNorm_comp_le _
        _ = ‖(e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖ξ‖ := mul_comm _ _
        _ ≤ C_e * ‖ξ‖ := mul_le_mul_of_nonneg_right (by dsimp [C_e]; linarith) (norm_nonneg ξ)
    have hmul := mul_le_mul_of_nonneg_left hnorm_ζ
      (mul_nonneg hc.le (Real.rpow_nonneg (sub_nonneg.mpr hval.1.le) (-θ)))
    linarith
  choose rad η c θ hrad_pos hη_pos hc_pos hθ_mem hloc_bound using hex_loc
  obtain ⟨s, hs_cover⟩ := hΩ_comp.elim_finite_subcover
    (fun y : Ω ↦ Metric.ball y.1 (rad y / 2)) (fun _ ↦ Metric.isOpen_ball) fun y hy ↦
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hrad_pos ⟨y, hy⟩))⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨w, hw⟩ := hΩ_ne
    obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (hs_cover hw)
    exact ⟨y, hy⟩
  let δ : ℝ := s.inf' hs_ne fun y ↦ rad y / 4
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun y _ ↦ div_pos (hrad_pos y) (by norm_num)
  let ε : ℝ := min 1 (s.inf' hs_ne fun y ↦ η y)
  have hε_pos : 0 < ε := lt_min zero_lt_one ((Finset.lt_inf'_iff hs_ne).mpr fun y _ ↦ hη_pos y)
  let c_max : ℝ := s.sup' hs_ne fun y ↦ c y * C_e
  have hcmax_pos : 0 < c_max := by
    obtain ⟨y, hy⟩ := hs_ne
    exact (mul_pos (hc_pos y) hCe_pos).trans_le (Finset.le_sup' (fun z ↦ c z * C_e) hy)
  let θ_max : ℝ := s.sup' hs_ne fun y ↦ θ y
  have hθmax_lt : θ_max < 1 := (Finset.sup'_lt_iff hs_ne).mpr fun y _ ↦ (hθ_mem y).2
  let θ₀ : ℝ := max θ_max (1 / 2)
  have hθ₀_pos : 0 < θ₀ := lt_max_of_lt_right (by norm_num)
  have hθ₀_lt : θ₀ < 1 := max_lt hθmax_lt (by norm_num)
  let r : ℝ := θ₀⁻¹
  have hr_gt_one : 1 < r := (one_lt_inv₀ hθ₀_pos).mpr hθ₀_lt
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  let σ_r : ℝ := c_max ^ r
  have hσ_pos : 0 < σ_r := Real.rpow_pos_of_pos hcmax_pos _
  have hkl_pt : ∀ z : EuclideanSpace ℝ (Fin n), Metric.infDist z Ω ≤ δ →
      (VariationalAnalysis.limitingSubdiff (dcObj f ψ g) z).Nonempty →
      dcObj f ψ g z ≠ ⊥ → dcObj f ψ g z ≠ ⊤ →
      F_star < (dcObj f ψ g z).toReal → (dcObj f ψ g z).toReal < F_star + ε →
      (dcObj f ψ g z).toReal - F_star ≤ σ_r * stationarityResidual (dcObj f ψ g) z ^ r := by
    intro z hdist hne hbot htop hgt hlt
    obtain ⟨y_Ω, hy_Ω, hzy_dist⟩ :=
      (Metric.infDist_lt_iff hΩ_ne).mp (hdist.trans_lt (lt_add_of_pos_right δ hδ_pos))
    obtain ⟨y_s, hy_s, hy_ball⟩ := Set.mem_iUnion₂.mp (hs_cover hy_Ω)
    have hz_ball : z ∈ Metric.ball y_s.1 (rad y_s) := by
      rw [Metric.mem_ball] at hy_ball ⊢
      have hle : δ ≤ rad y_s / 4 := Finset.inf'_le (fun u ↦ rad u / 4) hy_s
      calc dist z y_s.1 ≤ dist z y_Ω + dist y_Ω y_s.1 := dist_triangle _ _ _
        _ < (δ + δ) + rad y_s / 2 := add_lt_add hzy_dist hy_ball
        _ ≤ rad y_s := by linarith
    have hε_le : ε ≤ η y_s := (min_le_right _ _).trans (Finset.inf'_le η hy_s)
    have hz_val : (dcObj f ψ g z).toReal ∈ Set.Ioo F_star (F_star + η y_s) := ⟨hgt, by linarith⟩
    set t : ℝ := (dcObj f ψ g z).toReal - F_star
    have ht_pos : 0 < t := sub_pos.mpr hgt
    have ht_le1 : t ≤ 1 := by linarith [min_le_left (1 : ℝ) (s.inf' hs_ne fun y ↦ η y)]
    have hθs_le : θ y_s ≤ θ₀ := (Finset.le_sup' θ hy_s).trans (le_max_left _ _)
    have hcs_le : c y_s * C_e ≤ c_max := Finset.le_sup' (fun u ↦ c u * C_e) hy_s
    have h_all_ξ : ∀ ξ ∈ VariationalAnalysis.limitingSubdiff (dcObj f ψ g) z,
        1 ≤ (c_max * t ^ (-θ₀)) * ‖ξ‖ := fun ξ hξ ↦ by
      have h1 := hloc_bound y_s z hz_ball hbot htop hz_val ξ hξ
      have hpow_le := Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 (neg_le_neg hθs_le)
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hcs_le hpow_le (Real.rpow_nonneg ht_pos.le _) hcmax_pos.le) (norm_nonneg ξ))
    have hcmax_t_pos : 0 < c_max * t ^ (-θ₀) := mul_pos hcmax_pos (Real.rpow_pos_of_pos ht_pos _)
    have h_infDist : 1 ≤ (c_max * t ^ (-θ₀)) * stationarityResidual (dcObj f ψ g) z := by
      rw [stationarityResidual_def,
        ← VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le hne hcmax_t_pos.le]
      exact h_all_ξ
    set S : ℝ := stationarityResidual (dcObj f ψ g) z
    have ht_theta : t ^ θ₀ ≤ c_max * S := by
      have hmul := mul_le_mul_of_nonneg_left h_infDist (Real.rpow_pos_of_pos ht_pos θ₀).le
      have h1 : t ^ θ₀ * t ^ (-θ₀) = 1 := by
        rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
      have hcancel : t ^ θ₀ * (c_max * t ^ (-θ₀) * S) = c_max * S := by
        calc t ^ θ₀ * (c_max * t ^ (-θ₀) * S) = c_max * (t ^ θ₀ * t ^ (-θ₀)) * S := by ring
          _ = c_max * S := by rw [h1]; ring
      linarith
    have hrpow_r := Real.rpow_le_rpow (Real.rpow_nonneg ht_pos.le _) ht_theta hr_pos.le
    rwa [← Real.rpow_mul ht_pos.le, mul_inv_cancel₀ hθ₀_pos.ne', Real.rpow_one,
      Real.mul_rpow hcmax_pos.le (stationarityResidual_nonneg _ _)] at hrpow_r
  obtain ⟨x_star, hx_lim, hx_stat, hrate⟩ := theorem4_core h hMp hMq hx hbdd hconst
    hr_gt_one hσ_pos hδ_pos hε_pos hkl_pt
  exact ⟨x_star, hx_lim, hx_stat, F_star, r, σ_r, δ, ε, hconst,
    ⟨hr_gt_one, hσ_pos, hδ_pos, hε_pos, hkl_pt⟩, hrate⟩

end Theorem4
end Papers.arxiv_2401_05063
