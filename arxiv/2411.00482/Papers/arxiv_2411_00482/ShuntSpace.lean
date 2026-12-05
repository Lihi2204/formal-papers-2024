module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Brojatsch, Bastian Harrach, "On the
   required number of electrodes for uniqueness and convex reformulation in an inverse
   coefficient problem", arXiv:2411.00482, https://arxiv.org/abs/2411.00482, DOI:
   https://doi.org/10.1088/1361-6420/ae1055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Shunt Electrode Sobolev Space, Boundary Forms, and Peetre Coercivity

Domain geometry, electrode configuration, shunt Sobolev subspace $H_\square^1(\Omega)$, boundary
trace operators, weighted conductivity and Robin transmission bilinear forms, and Peetre
compact-error coercivity estimates for the variational shunt electrode problem (`arXiv:2411.00482`).

## Main declarations

* Domain, electrode, and boundary partition predicates:
  `IsShuntDomain`, `IsShuntDomain.dim_pos`, `IsShuntDomain.outer_nonempty`,
  `IsShuntDomain.isPreconnected_outer`, `IsShuntDomain.volume_outer_lt_top`,
  `IsShuntDomain.surfaceMeasure_frontier_inner_pos`, `IsElectrodeConfiguration`,
  `IsSeparatedElectrodes`, `IsFrontierPartition`, `integral_frontier_eq_sum_partition`.
* Shunt Sobolev subspace and electrode functionals:
  `electrodeOscL`, `shuntSubmodule`, `mem_shuntSubmodule_iff_osc`, `mem_shuntSubmodule_iff`,
  `isClosed_shuntSubmodule`, `completeSpace_shuntSubmodule`, `electrodeVoltageL`,
  `partialBoundaryTraceL_eq_const_electrodeVoltageL`, `currentForcingL`,
  `exists_dual_basis_of_isSeparatedElectrodes`,
  `linearIndependent_electrodeVoltageL_of_isSeparatedElectrodes`,
  `eq_zero_of_linearIndependent_of_currentForcingL_eq_zero`,
  `shuntSubmodule_coe_zero`, `shuntSubmodule_coe_add`,
  `shuntSubmodule_coe_smul`, `shuntSubmodule_coe_sum`.
* Robin trace, bilinear forms, and Peetre coercivity:
  `weightedL2Form`, `robinTraceL`, `robinTraceL_constW1p_ae`, `conductivityWeight`,
  `conductivityForm`, `conductivityForm_symm`, `conductivityForm_self_ge`, `boundaryRobinForm`,
  `boundaryRobinForm_symm`, `boundaryRobinForm_self_nonneg`, `sum_boundaryRobinForm_eq_norm_sq`,
  `shuntMeasBilinearForm`, `shuntMeasBilinearForm_symm`, `isCoercive_shuntMeasBilinearForm`,
  `conductivityOnShunt`, `boundaryRobinOnShunt`, `shuntBilinearForm`, `shuntBilinearForm_symm`,
  `isCoercive_shuntBilinearForm`.

## Source correspondence

`requirednumberofelectrodes.tex` (`arXiv:2411.00482`), lines 209–234:
* Lines 209–223: `IsShuntDomain`, `IsElectrodeConfiguration`, `conductivityWeight`.
* Lines 227–234: `shuntSubmodule`, `electrodeVoltageL`, `currentForcingL`, `shuntMeasBilinearForm`,
  `isCoercive_shuntMeasBilinearForm`, `IsFrontierPartition`, `shuntBilinearForm`,
  `isCoercive_shuntBilinearForm`.

## Formalization Notes

* Line 229 omits the conductivity factor $\sigma$ from the volume integral in $b(u, v)$; we
  include `conductivityWeight` $\sigma = \sigma_1 \chi_{\Omega_1} + \sigma_2 \chi_{\Omega_2}$ per
  lines 211, 215, and 556.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_00482

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### Section 1: Shunt Domain, Electrode Configurations, and Boundary Partitions -/

section DomainAndElectrodes

variable {d : ℕ}

section ShuntDomainDef

variable (Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d)))

/-- Admissible shunt-electrode domain pair `(Ω, Ω₁)` in `ℝ^d`: both `Ω` and `Ω₁` are bounded
Lipschitz open sets, `Ω₁` is nonempty with `Ω₁ ≤ Ω` and `frontier Ω₁ ⊆ Ω`, and the outer shell
`Ω \ Ω₁` is preconnected. -/
def IsShuntDomain : Prop :=
  IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
    IsBoundedLipschitzDomain (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) ∧
    (Ω₁ : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ Ω₁ ≤ Ω ∧
    frontier (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
    IsPreconnected ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ (Ω₁ : Set (EuclideanSpace ℝ (Fin d))))
theorem isShuntDomain_def :
    IsShuntDomain Ω Ω₁ =
      (IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
        IsBoundedLipschitzDomain (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) ∧
        (Ω₁ : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ Ω₁ ≤ Ω ∧
        frontier (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
        IsPreconnected ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
          (Ω₁ : Set (EuclideanSpace ℝ (Fin d))))) := by rfl
@[simp, grind =]
theorem isShuntDomain_iff :
    IsShuntDomain Ω Ω₁ ↔
      IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
        IsBoundedLipschitzDomain (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) ∧
        (Ω₁ : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ Ω₁ ≤ Ω ∧
        frontier (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
        IsPreconnected ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
          (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) := by exact Iff.rfl
end ShuntDomainDef

section ShuntDomainProjections

variable {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))}

/-- The outer open set `Ω` of a shunt domain pair is a bounded Lipschitz domain. -/
theorem IsShuntDomain.isBoundedLipschitzDomain_outer (h : IsShuntDomain Ω Ω₁) :
    IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) := h.1
/-- The inner open set `Ω₁` of a shunt domain pair is a bounded Lipschitz domain. -/
theorem IsShuntDomain.isBoundedLipschitzDomain_inner (h : IsShuntDomain Ω Ω₁) :
    IsBoundedLipschitzDomain (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) := h.2.1
/-- Every shunt domain pair lies in positive ambient dimension `0 < d`. -/
theorem IsShuntDomain.dim_pos (h : IsShuntDomain Ω Ω₁) : 0 < d := by
  rcases isBoundedLipschitzDomain_iff.mp h.isBoundedLipschitzDomain_outer with ⟨_, _, _, hL⟩
  exact (hasLipschitzBoundary_iff.mp hL).1
/-- The inner open set `Ω₁` of a shunt domain pair is nonempty. -/
theorem IsShuntDomain.inner_nonempty (h : IsShuntDomain Ω Ω₁) :
    (Ω₁ : Set (EuclideanSpace ℝ (Fin d))).Nonempty := h.2.2.1
/-- Inclusion `Ω₁ ≤ Ω` of the inner domain inside the outer domain. -/
theorem IsShuntDomain.inner_le_outer (h : IsShuntDomain Ω Ω₁) : Ω₁ ≤ Ω := h.2.2.2.1
/-- The interior boundary `∂Ω₁` is strictly contained in the outer open domain `Ω`. -/
theorem IsShuntDomain.frontier_inner_subset_outer (h : IsShuntDomain Ω Ω₁) :
    frontier (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  h.2.2.2.2.1
/-- Preconnectedness of the outer shell `Ω \ Ω₁` in a shunt domain pair. -/
theorem IsShuntDomain.isPreconnected_annulus (h : IsShuntDomain Ω Ω₁) :
    IsPreconnected ((Ω : Set (EuclideanSpace ℝ (Fin d))) \
      (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) := h.2.2.2.2.2
/-- The outer open set `Ω` of a shunt domain pair is nonempty. -/
theorem IsShuntDomain.outer_nonempty (h : IsShuntDomain Ω Ω₁) :
    (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty := h.inner_nonempty.mono h.inner_le_outer
private lemma frontier_nonempty_of_isBounded_isOpen_nonempty (hd : 0 < d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded S) (hopen : IsOpen S)
    (hne : S.Nonempty) : (frontier S).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hclosed : IsClosed S := by
    rw [← frontier_subset_iff_isClosed, hempty]; exact empty_subset S
  rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with rfl | rfl
  · exact hne.ne_empty rfl
  · obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (max R 0 + 1)
    have hmem := mem_closedBall_zero_iff.mp (hR (mem_univ e0))
    have hnorm : ‖e0‖ = max R 0 + 1 := by simp [e0, abs_of_pos (by positivity : 0 < max R 0 + 1)]
    linarith [le_max_left R 0]
private lemma false_of_inter_subset_inner (hd : 0 < d)
    (hΩ₁_bdd : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) (hsub : Ω₁ ≤ Ω)
    (hfr : frontier (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {U V : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ U ∪ V)
    (hdisj : ¬ ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ (U ∩ V)).Nonempty)
    (hneU : ((Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ U).Nonempty)
    (hsub1 : (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ U ⊆ (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) :
    False := by
  have hS_open : IsOpen ((Ω : Set _) ∩ U) := Ω.isOpen.inter hU
  obtain ⟨z, hz_fr⟩ :=
    frontier_nonempty_of_isBounded_isOpen_nonempty hd (hΩ₁_bdd.subset hsub1) hS_open hneU
  have hz_not : z ∉ (Ω : Set _) ∩ U := by
    have hnot : z ∉ interior ((Ω : Set _) ∩ U) := hz_fr.2; rwa [hS_open.interior_eq] at hnot
  have hzΩ : z ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    by_cases hz₁ : z ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))
    · exact hsub hz₁
    · exact hfr ⟨closure_mono hsub1 (frontier_subset_closure hz_fr), by rwa [Ω₁.isOpen.interior_eq]⟩
  rcases hcov hzΩ with hzU | hzV
  · exact hz_not ⟨hzΩ, hzU⟩
  · obtain ⟨w, hwV, hwS⟩ := mem_closure_iff.mp (frontier_subset_closure hz_fr) V hV hzV
    exact hdisj ⟨w, hwS.1, hwS.2, hwV⟩
/-- The outer domain `Ω` of a shunt domain pair is preconnected whenever `Ω \ Ω₁` is
preconnected and `∂Ω₁ ⊆ Ω`. -/
theorem IsShuntDomain.isPreconnected_outer (h : IsShuntDomain Ω Ω₁) :
    IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  intro U V hU hV hcov hneU hneV; by_contra hdisj
  have hΩ₁_bdd := (isBoundedLipschitzDomain_iff.mp h.isBoundedLipschitzDomain_inner).1
  by_cases hU2 : (((Ω : Set _) \ (Ω₁ : Set _)) ∩ U).Nonempty
  · by_cases hV2 : (((Ω : Set _) \ (Ω₁ : Set _)) ∩ V).Nonempty
    · obtain ⟨w, hw2, hwU, hwV⟩ :=
        h.isPreconnected_annulus U V hU hV (sdiff_subset.trans hcov) hU2 hV2
      exact hdisj ⟨w, hw2.1, hwU, hwV⟩
    · refine false_of_inter_subset_inner h.dim_pos hΩ₁_bdd h.inner_le_outer
        h.frontier_inner_subset_outer hV hU (union_comm U V ▸ hcov)
        (fun ⟨w, hwΩ, hwV, hwU⟩ ↦ hdisj ⟨w, hwΩ, hwU, hwV⟩) hneV fun x ⟨hxΩ, hxV⟩ ↦ ?_
      by_contra hx₁; exact hV2 ⟨x, ⟨hxΩ, hx₁⟩, hxV⟩
  · refine false_of_inter_subset_inner h.dim_pos hΩ₁_bdd h.inner_le_outer
      h.frontier_inner_subset_outer hU hV hcov hdisj hneU fun x ⟨hxΩ, hxU⟩ ↦ ?_
    by_contra hx₁; exact hU2 ⟨x, ⟨hxΩ, hx₁⟩, hxU⟩
/-- Finite Lebesgue volume of the outer bounded Lipschitz domain `Ω`. -/
theorem IsShuntDomain.volume_outer_lt_top (h : IsShuntDomain Ω Ω₁) :
    volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
  (isBoundedLipschitzDomain_iff.mp h.isBoundedLipschitzDomain_outer).1.measure_lt_top
/-- The inner interface `Γ = ∂Ω₁` of a shunt domain pair has strictly positive Euclidean surface
measure. -/
theorem IsShuntDomain.surfaceMeasure_frontier_inner_pos (h : IsShuntDomain Ω Ω₁) :
    0 < euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))
      (frontier (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) :=
  euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    h.isBoundedLipschitzDomain_inner h.inner_nonempty
end ShuntDomainProjections

section Predicates

variable (Ω : Opens (EuclideanSpace ℝ (Fin d))) {m : ℕ}
  (E : Fin m → Set (EuclideanSpace ℝ (Fin d)))

/-- Admissible finite electrode configuration `(E₁, ..., E_m)` on `∂Ω`: each electrode `E k` is
measurable, contained in `∂Ω`, and has strictly positive Euclidean boundary surface measure. -/
def IsElectrodeConfiguration : Prop :=
  (∀ k, MeasurableSet (E k)) ∧ (∀ k, E k ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∀ k, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (E k))
theorem isElectrodeConfiguration_def :
    IsElectrodeConfiguration Ω E =
      ((∀ k, MeasurableSet (E k)) ∧ (∀ k, E k ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (∀ k, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (E k))) := by rfl
@[simp, grind =]
theorem isElectrodeConfiguration_iff :
    IsElectrodeConfiguration Ω E ↔
      (∀ k, MeasurableSet (E k)) ∧ (∀ k, E k ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (∀ k, 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (E k)) :=
  by exact Iff.rfl
/-- Pairwise topological separation of electrodes: `closure (E j)` and `closure (E k)` are
disjoint whenever `j ≠ k`. -/
def IsSeparatedElectrodes : Prop := Pairwise fun j k ↦ Disjoint (closure (E j)) (closure (E k))
theorem isSeparatedElectrodes_def :
    IsSeparatedElectrodes E = Pairwise fun j k ↦ Disjoint (closure (E j)) (closure (E k)) := by rfl
@[simp, grind =]
theorem isSeparatedElectrodes_iff :
    IsSeparatedElectrodes E ↔ Pairwise fun j k ↦ Disjoint (closure (E j)) (closure (E k)) :=
  by exact Iff.rfl
end Predicates
section FrontierPart
variable (Ω₁ : Opens (EuclideanSpace ℝ (Fin d))) {n : ℕ}
  (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d)))
/-- Measurable pairwise-disjoint partition `(Γ₁, ..., Γ_n)` of the interior boundary `∂Ω₁`. -/
def IsFrontierPartition : Prop :=
  (∀ j, MeasurableSet (Γ j)) ∧ Pairwise (fun i j ↦ Disjoint (Γ i) (Γ j)) ∧
    (⋃ j, Γ j) = frontier (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))
theorem isFrontierPartition_def :
    IsFrontierPartition Ω₁ Γ =
      ((∀ j, MeasurableSet (Γ j)) ∧ Pairwise (fun i j ↦ Disjoint (Γ i) (Γ j)) ∧
        (⋃ j, Γ j) = frontier (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) := by rfl
@[simp, grind =]
theorem isFrontierPartition_iff :
    IsFrontierPartition Ω₁ Γ ↔
      (∀ j, MeasurableSet (Γ j)) ∧ Pairwise (fun i j ↦ Disjoint (Γ i) (Γ j)) ∧
        (⋃ j, Γ j) = frontier (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) := by exact Iff.rfl
end FrontierPart

/-- A partition of a frontier of positive surface measure has a nonempty index set `Fin n`. -/
theorem IsFrontierPartition.nonempty_index {n : ℕ}
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin d))} {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFrontierPartition Ω₁ Γ)
    (hpos : 0 < euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))
      (frontier (Ω₁ : Set (EuclideanSpace ℝ (Fin d))))) :
    Nonempty (Fin n) := by
  by_contra hempty
  have : IsEmpty (Fin n) := not_nonempty_iff.mp hempty
  have hfr : frontier (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by
    rw [← hΓ.2.2, iUnion_of_empty]
  rw [hfr, measure_empty] at hpos
  exact lt_irrefl 0 hpos

/-- Splits the boundary surface integral over `∂Ω₁` into the sum of integrals over the pieces of
a measurable partition `Γ`. -/
theorem integral_frontier_eq_sum_partition {n : ℕ}
    {Ω₁ : Opens (EuclideanSpace ℝ (Fin d))} {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFrontierPartition Ω₁ Γ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f (euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d))))) :
    ∫ x, f x ∂(euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) =
      ∑ j : Fin n, ∫ x, f x ∂((euclideanSurfaceMeasure
        (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))).restrict (Γ j)) := by
  have hmeas : (euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))).restrict
      (frontier (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) =
      euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict isClosed_frontier.measurableSet,
      inter_self]
  conv_lhs => rw [← hmeas, ← hΓ.2.2]
  exact integral_iUnion_fintype hΓ.1 hΓ.2.1 (fun _ ↦ hf.restrict)

end DomainAndElectrodes

/-! ### Section 2: Shunt Subspace `H¹_□(Ω)`, Electrode Voltages, and Separated Dual Basis -/

section ShuntSubspace
variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
section OscOps
variable (Ek : Set (EuclideanSpace ℝ (Fin d)))
/-- Electrode trace-oscillation operator `u ↦ γ_{E_k}(u) - mean_{E_k}(u) · 1` measuring
deviation of `u` from a constant on electrode `E_k`. -/
def electrodeOscL :
    W1p volume Ω 2 →L[ℝ]
      Lp ℝ 2 ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Ek) :=
  have : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  partialBoundaryTraceL hd hΩ Ek - (boundaryMeanL hd hΩ Ek).smulRight (Lp.const 2 _ (1 : ℝ))
theorem electrodeOscL_def :
    electrodeOscL hd hΩ Ek =
      have : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
      partialBoundaryTraceL hd hΩ Ek -
        (boundaryMeanL hd hΩ Ek).smulRight (Lp.const 2 _ (1 : ℝ)) := by rfl
@[simp, grind =]
theorem electrodeOscL_apply (u : W1p volume Ω 2) :
    electrodeOscL hd hΩ Ek u =
      have : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
      partialBoundaryTraceL hd hΩ Ek u - boundaryMeanL hd hΩ Ek u • Lp.const 2 _ (1 : ℝ) := by rfl
end OscOps
section ShuntElecAPI
variable {m : ℕ} (E : Fin m → Set (EuclideanSpace ℝ (Fin d)))
/-- Shunt Sobolev subspace `H¹_□(Ω)` of functions in `W^{1,2}(Ω)` whose boundary trace is
constant on each electrode `E k`. -/
def shuntSubmodule : Submodule ℝ (W1p volume Ω 2) := ⨅ k : Fin m, (electrodeOscL hd hΩ (E k)).ker
theorem shuntSubmodule_def :
    shuntSubmodule hd hΩ E = ⨅ k : Fin m, (electrodeOscL hd hΩ (E k)).ker := by rfl
theorem mem_shuntSubmodule_iff_osc (u : W1p volume Ω 2) :
    u ∈ shuntSubmodule hd hΩ E ↔ ∀ k : Fin m, electrodeOscL hd hΩ (E k) u = 0 := by
  simp [shuntSubmodule_def]

/-- `shuntSubmodule hd hΩ E` is norm-closed in `W^{1,2}(Ω)`. -/
instance isClosed_shuntSubmodule : IsClosed (shuntSubmodule hd hΩ E : Set (W1p volume Ω 2)) := by
  have hset : (shuntSubmodule hd hΩ E : Set (W1p volume Ω 2)) =
      ⋂ k : Fin m, ((electrodeOscL hd hΩ (E k)).ker : Set (W1p volume Ω 2)) := by
    ext u; simp [shuntSubmodule_def]
  exact hset ▸ isClosed_iInter fun k ↦ (electrodeOscL hd hΩ (E k)).isClosed_ker
/-- `shuntSubmodule hd hΩ E` is a complete real Hilbert space. -/
instance completeSpace_shuntSubmodule : CompleteSpace (shuntSubmodule hd hΩ E) :=
  (isClosed_shuntSubmodule hd hΩ E).completeSpace_coe

/-- Continuous linear electrode voltage functional `u ↦ U_k = mean_{E_k}(u)` on `H¹_□(Ω)`. -/
def electrodeVoltageL (k : Fin m) : shuntSubmodule hd hΩ E →L[ℝ] ℝ :=
  (boundaryMeanL hd hΩ (E k)).comp (shuntSubmodule hd hΩ E).subtypeL
theorem electrodeVoltageL_def (k : Fin m) :
    electrodeVoltageL hd hΩ E k =
      (boundaryMeanL hd hΩ (E k)).comp (shuntSubmodule hd hΩ E).subtypeL := by rfl
@[simp, grind =]
theorem electrodeVoltageL_apply (k : Fin m) (u : shuntSubmodule hd hΩ E) :
    electrodeVoltageL hd hΩ E k u = boundaryMeanL hd hΩ (E k) (u : W1p volume Ω 2) := by rfl

/-- On each electrode `E k`, the trace of `u ∈ H¹_□(Ω)` agrees almost everywhere with the constant
`electrodeVoltageL hd hΩ E k u`. -/
theorem partialBoundaryTraceL_eq_const_electrodeVoltageL (k : Fin m)
    (u : shuntSubmodule hd hΩ E) :
    (partialBoundaryTraceL hd hΩ (E k) (u : W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (E k)]
      fun _ ↦ electrodeVoltageL hd hΩ E k u := by
  have : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hosc := (mem_shuntSubmodule_iff_osc hd hΩ E u).mp u.2 k
  rw [electrodeOscL_apply, sub_eq_zero] at hosc
  filter_upwards [Lp.coeFn_smul (boundaryMeanL hd hΩ (E k) (u : W1p volume Ω 2))
      (Lp.const 2 ((euclideanSurfaceMeasure (Ω : Set _)).restrict (E k)) (1 : ℝ)),
    Lp.coeFn_const 2 ((euclideanSurfaceMeasure (Ω : Set _)).restrict (E k)) (1 : ℝ)]
    with x h1 h2
  rw [electrodeVoltageL_apply, hosc, h1, Pi.smul_apply, h2, Function.const_apply, smul_eq_mul,
    mul_one]

/-- Applied-current variational functional `v ↦ ∑ k, I k * U_k(v)` on `H¹_□(Ω)`. -/
def currentForcingL (I : Fin m → ℝ) : StrongDual ℝ (shuntSubmodule hd hΩ E) :=
  ∑ k : Fin m, I k • electrodeVoltageL hd hΩ E k
theorem currentForcingL_def (I : Fin m → ℝ) :
    currentForcingL hd hΩ E I = ∑ k : Fin m, I k • electrodeVoltageL hd hΩ E k := by rfl
@[simp, grind =]
theorem currentForcingL_apply (I : Fin m → ℝ) (v : shuntSubmodule hd hΩ E) :
    currentForcingL hd hΩ E I v = ∑ k : Fin m, I k * electrodeVoltageL hd hΩ E k v := by
  simp [currentForcingL_def]
theorem currentForcingL_add (I J : Fin m → ℝ) :
    currentForcingL hd hΩ E (I + J) = currentForcingL hd hΩ E I + currentForcingL hd hΩ E J := by
  ext v; simp [add_mul, Finset.sum_add_distrib]
theorem currentForcingL_smul (c : ℝ) (I : Fin m → ℝ) :
    currentForcingL hd hΩ E (c • I) = c • currentForcingL hd hΩ E I := by
  ext v; simp [mul_assoc, Finset.mul_sum]
theorem currentForcingL_eq_sum_single (I : Fin m → ℝ) :
    currentForcingL hd hΩ E I = ∑ k : Fin m, I k • currentForcingL hd hΩ E (Pi.single k 1) := by
  classical
  ext v
  simp only [currentForcingL_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsingle : (∑ j : Fin m, Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) j *
      electrodeVoltageL hd hΩ E j v) = electrodeVoltageL hd hΩ E k v := by simp [Pi.single_apply]
  rw [hsingle]
end ShuntElecAPI

/-- Characterization of `shuntSubmodule` via constant-trace conditions on all electrodes. -/
theorem mem_shuntSubmodule_iff {m : ℕ} {E : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hE : IsElectrodeConfiguration Ω E) (u : W1p volume Ω 2) :
    u ∈ shuntSubmodule hd hΩ E ↔
      ∀ k : Fin m, ∃ c : ℝ,
        (partialBoundaryTraceL hd hΩ (E k) u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (E k)]
          fun _ ↦ c := by
  have : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  rw [mem_shuntSubmodule_iff_osc]
  refine forall_congr' fun k ↦ ⟨fun hk ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [electrodeOscL_apply, sub_eq_zero] at hk; refine ⟨boundaryMeanL hd hΩ (E k) u, ?_⟩
    filter_upwards [Lp.coeFn_smul (boundaryMeanL hd hΩ (E k) u)
        (Lp.const 2 ((euclideanSurfaceMeasure (Ω : Set _)).restrict (E k)) (1 : ℝ)),
      Lp.coeFn_const 2 ((euclideanSurfaceMeasure (Ω : Set _)).restrict (E k)) (1 : ℝ)]
      with x hx1 hx2
    rw [hk, hx1, Pi.smul_apply, hx2, Function.const_apply, smul_eq_mul, mul_one]
  · have hpos : 0 < (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (E k)).toReal :=
      ENNReal.toReal_pos (hE.2.2 k).ne' (measure_lt_top _ _).ne
    have hmean : boundaryMeanL hd hΩ (E k) u = c := by
      rw [boundaryMeanL_apply, integral_congr_ae hc, integral_const, Measure.real_def,
        Measure.restrict_apply_univ, smul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
    rw [electrodeOscL_apply, sub_eq_zero, hmean]; refine Lp.ext ?_
    filter_upwards [hc,
      Lp.coeFn_smul c (Lp.const 2 ((euclideanSurfaceMeasure (Ω : Set _)).restrict (E k)) (1 : ℝ)),
      Lp.coeFn_const 2 ((euclideanSurfaceMeasure (Ω : Set _)).restrict (E k)) (1 : ℝ)]
      with x hx h1 h2; rw [hx, h1, Pi.smul_apply, h2, Function.const_apply, smul_eq_mul, mul_one]

/-- Under `IsSeparatedElectrodes`, for each electrode index `k` there exists `u ∈ H¹_□(Ω)` taking
voltage `1` on `E k` and `0` on all other electrodes `E j` (`j ≠ k`). -/
theorem exists_dual_basis_of_isSeparatedElectrodes {m : ℕ}
    {E : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hE : IsElectrodeConfiguration Ω E)
    (hsep : IsSeparatedElectrodes E) (k : Fin m) :
    ∃ u : shuntSubmodule hd hΩ E, ∀ j : Fin m,
      electrodeVoltageL hd hΩ E j u = if j = k then 1 else 0 := by
  classical
  have hbdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ := hbdd.measure_lt_top
  have hK : IsCompact (closure (E k)) := (hbdd.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure).of_isClosed_subset isClosed_closure
      (closure_minimal (hE.2.1 k) isClosed_frontier)
  let U : Set (EuclideanSpace ℝ (Fin d)) := (⋃ j ∈ Finset.univ.erase k, closure (E j))ᶜ
  have hU : IsOpen U :=
    ((Finset.univ.erase k).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl
  have hKU : closure (E k) ⊆ U := fun x hx hmem ↦ by
    rcases mem_iUnion₂.mp hmem with ⟨j, hj, hxj⟩
    exact (hsep (Finset.mem_erase.mp hj).1.symm).le_bot ⟨hx, hxj⟩
  obtain ⟨ψ, M, hψ, _, hψ_one, _, hψ_tsupp, hM0, hψM, hgradM⟩ :=
    hK.exists_contDiff_cutoff_with_bounds hU hKU
  let w : W1p volume Ω 2 :=
    W1p.contDiffSMul ψ hψ hM0 (fun x _ ↦ hψM x) (fun x _ ↦ hgradM x) (constW1p hfin 1)
  have hw_val : W1p.value w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ψ := by
    filter_upwards [W1p.value_contDiffSMul_ae (mu := volume) (Omega := Ω) (p := 2) hψ hM0
        (fun x _ ↦ hψM x) (fun x _ ↦ hgradM x) (constW1p hfin 1),
      value_constW1p_ae hfin 1] with x hx1 hx2; rw [hx1, hx2, smul_eq_mul, mul_one]
  have hw_tr : frontierTraceEuclidL hd hΩ w =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] ψ :=
    frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ hψ.continuous.continuousOn hw_val
  have hw_part : ∀ j : Fin m,
      (partialBoundaryTraceL hd hΩ (E j) w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict (E j)]
        fun _ ↦ if j = k then (1 : ℝ) else 0 := fun j ↦ by
    filter_upwards [partialBoundaryTraceL_ae_eq hd hΩ (E j) w, ae_restrict_of_ae hw_tr,
      ae_restrict_mem (hE.1 j)] with x hx1 hx2 hxj
    rw [hx1, hx2]
    by_cases hjk : j = k
    · subst hjk; simpa using (interior_subset (hψ_one (subset_closure hxj)) : x ∈ ψ ⁻¹' {1})
    · simp only [hjk, ↓reduceIte]
      refine image_eq_zero_of_notMem_tsupport fun hxts ↦ hψ_tsupp hxts ?_
      exact mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, subset_closure hxj⟩
  refine ⟨⟨w, (mem_shuntSubmodule_iff hd hΩ hE w).mpr fun j ↦
    ⟨if j = k then 1 else 0, hw_part j⟩⟩, fun j ↦ ?_⟩
  have : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hpos : 0 < (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) (E j)).toReal :=
    ENNReal.toReal_pos (hE.2.2 j).ne' (measure_lt_top _ _).ne
  rw [electrodeVoltageL_apply, boundaryMeanL_apply, integral_congr_ae (hw_part j), integral_const,
    Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
/-- Under `IsSeparatedElectrodes`, the electrode voltage functionals `electrodeVoltageL hd hΩ E`
are linearly independent in `StrongDual ℝ (shuntSubmodule hd hΩ E)`. -/
theorem linearIndependent_electrodeVoltageL_of_isSeparatedElectrodes {m : ℕ}
    {E : Fin m → Set (EuclideanSpace ℝ (Fin d))} (hE : IsElectrodeConfiguration Ω E)
    (hsep : IsSeparatedElectrodes E) : LinearIndependent ℝ (electrodeVoltageL hd hΩ E) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_
  obtain ⟨u, hu⟩ := exists_dual_basis_of_isSeparatedElectrodes hd hΩ hE hsep k
  have hval := DFunLike.congr_fun hc u
  simp only [Finset.sum_apply, FunLike.coe_sum, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    zero_apply, hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hval
  exact hval
/-- Linear independence of `electrodeVoltageL` implies `I = 0` whenever `currentForcingL` vanishes.
-/
theorem eq_zero_of_linearIndependent_of_currentForcingL_eq_zero {m : ℕ}
    {E : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (hlin : LinearIndependent ℝ (electrodeVoltageL hd hΩ E))
    {I : Fin m → ℝ} (hI : currentForcingL hd hΩ E I = 0) : I = 0 := by
  rw [currentForcingL_def] at hI
  exact funext (Fintype.linearIndependent_iff.mp hlin I hI)
theorem shuntSubmodule_coe_zero {m : ℕ} {E : Fin m → Set (EuclideanSpace ℝ (Fin d))} :
    ((0 : shuntSubmodule hd hΩ E) : W1p volume Ω 2) = 0 := by rfl
theorem shuntSubmodule_coe_add {m : ℕ} {E : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (u v : shuntSubmodule hd hΩ E) :
    ((u + v : shuntSubmodule hd hΩ E) : W1p volume Ω 2) =
      (u : W1p volume Ω 2) + (v : W1p volume Ω 2) := by rfl
theorem shuntSubmodule_coe_smul {m : ℕ} {E : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (u : shuntSubmodule hd hΩ E) :
    ((c • u : shuntSubmodule hd hΩ E) : W1p volume Ω 2) = c • (u : W1p volume Ω 2) := by rfl
theorem shuntSubmodule_coe_sum {m ι : ℕ} {E : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    (s : Finset (Fin ι)) (f : Fin ι → shuntSubmodule hd hΩ E) :
    ((∑ i ∈ s, f i : shuntSubmodule hd hΩ E) : W1p volume Ω 2) =
      ∑ i ∈ s, (f i : W1p volume Ω 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, shuntSubmodule_coe_add, ih]
end ShuntSubspace
/-! ### Section 3: Weighted `L²` Forms, Robin Trace, Bilinear Forms, and Peetre Coercivity -/
section RobinAndCoercivity
section WeightedL2Form
variable {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (μ : Measure α) (w : α → ℝ) (C : ℝ) (hC : 0 ≤ C)
  (hw_meas : AEStronglyMeasurable w μ) (hw_bd : ∀ᵐ x ∂μ, |w x| ≤ C)
/-- Continuous bilinear weighted `L²(μ)` inner product `(f, g) ↦ ∫ w(x) ⟪f(x), g(x)⟫ dμ`
for an a.e.-bounded measurable weight `w : α → ℝ`. -/
def weightedL2Form : Lp H 2 μ →L[ℝ] Lp H 2 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ ∫ x, w x * ⟪f x, g x⟫_ℝ ∂μ
          map_add' := fun g₁ g₂ ↦ by
            rw [← integral_add ((L2.integrable_inner (𝕜 := ℝ) f g₁).bdd_mul hw_meas hw_bd)
              ((L2.integrable_inner (𝕜 := ℝ) f g₂).bdd_mul hw_meas hw_bd)]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
            rw [hx, Pi.add_apply, inner_add_right, mul_add]
          map_smul' := fun r g ↦ by
            rw [RingHom.id_apply, ← integral_smul]; refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul r g] with x hx
            rw [hx, Pi.smul_apply, inner_smul_right, smul_eq_mul, mul_left_comm] }
      map_add' := fun f₁ f₂ ↦ by
        ext g; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← integral_add ((L2.integrable_inner (𝕜 := ℝ) f₁ g).bdd_mul hw_meas hw_bd)
          ((L2.integrable_inner (𝕜 := ℝ) f₂ g).bdd_mul hw_meas hw_bd)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
        rw [hx, Pi.add_apply, inner_add_left, mul_add]
      map_smul' := fun r f ↦ by
        ext g; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [← integral_smul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r f] with x hx
        rw [hx, Pi.smul_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul, mul_left_comm] }
    C fun f g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      let fN : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp fun x ↦ ‖f x‖
      let gN : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp fun x ↦ ‖g x‖
      have hint : Integrable (fun x ↦ C * (‖f x‖ * ‖g x‖)) μ :=
        ((L2.integrable_inner (𝕜 := ℝ) fN gN).const_mul C).congr <| by
          filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp]
            with x hx1 hx2
          rw [RCLike.inner_apply, conj_trivial]; change C * (gN x * fN x) = C * (‖f x‖ * ‖g x‖)
          rw [hx1, hx2, mul_comm (‖g x‖) (‖f x‖)]
      have hle_int : |∫ x, w x * ⟪f x, g x⟫_ℝ ∂μ| ≤ ∫ x, C * (‖f x‖ * ‖g x‖) ∂μ :=
        abs_integral_le_integral_abs.trans <| integral_mono_ae
          ((L2.integrable_inner (𝕜 := ℝ) f g).bdd_mul hw_meas hw_bd).abs hint <| by
            filter_upwards [hw_bd] with x hx; rw [abs_mul]
            exact mul_le_mul hx (abs_real_inner_le_norm (f x) (g x)) (abs_nonneg _) hC
      have hinner : ∫ x, C * (‖f x‖ * ‖g x‖) ∂μ = C * ⟪fN, gN⟫_ℝ := by
        rw [integral_const_mul, L2.inner_def]; refine congrArg (C * ·) (integral_congr_ae ?_)
        filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp]
          with x hx1 hx2
        rw [RCLike.inner_apply, conj_trivial]; change ‖f x‖ * ‖g x‖ = gN x * fN x
        rw [hx1, hx2, mul_comm]
      have hnorm_eq : ∀ h : Lp H 2 μ, ‖(Lp.memLp h).norm.toLp (fun x ↦ ‖h x‖)‖ = ‖h‖ := fun h ↦ by
        rw [Lp.norm_toLp, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable h).norm
          (Lp.aestronglyMeasurable h) (Filter.Eventually.of_forall fun _ ↦ by simp), ← Lp.norm_def]
      calc |∫ x, w x * ⟪f x, g x⟫_ℝ ∂μ| ≤ C * ⟪fN, gN⟫_ℝ := hle_int.trans_eq hinner
        _ ≤ C * (‖fN‖ * ‖gN‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm fN gN) hC
        _ = C * ‖f‖ * ‖g‖ := by rw [hnorm_eq f, hnorm_eq g, mul_assoc]
@[simp, grind =]
theorem weightedL2Form_apply (f g : Lp H 2 μ) :
    weightedL2Form μ w C hC hw_meas hw_bd f g = ∫ x, w x * ⟪f x, g x⟫_ℝ ∂μ := by rfl
theorem weightedL2Form_symm (f g : Lp H 2 μ) :
    weightedL2Form μ w C hC hw_meas hw_bd f g = weightedL2Form μ w C hC hw_meas hw_bd g f := by
  simp only [weightedL2Form_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    congrArg (w x * ·) (real_inner_comm (g x) (f x)))
theorem weightedL2Form_self_ge (c₀ : ℝ) (hc₀ : ∀ᵐ x ∂μ, c₀ ≤ w x) (f : Lp H 2 μ) :
    c₀ * ‖f‖ ^ 2 ≤ weightedL2Form μ w C hC hw_meas hw_bd f f := by
  rw [weightedL2Form_apply, ← Lp.integral_norm_sq_eq_norm_sq f, ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) f f).const_mul c₀ |>.congr
      (Filter.Eventually.of_forall fun x ↦ congrArg (c₀ * ·) (real_inner_self_eq_norm_sq (f x))))
    ((L2.integrable_inner (𝕜 := ℝ) f f).bdd_mul hw_meas hw_bd) ?_
  filter_upwards [hc₀] with x hx; rw [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
end WeightedL2Form
section ConductivityOnly
variable {d : ℕ} (Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))) (σ₁ σ₂ : ℝ)
/-- Piecewise-constant conductivity `σ = σ₁ χ_{Ω₁} + σ₂ χ_{Ω₂}` on `ℝ^d`. -/
def conductivityWeight (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let _ := Classical.propDecidable (x ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin d))))
  if x ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) then σ₁ else σ₂
theorem conductivityWeight_def (x : EuclideanSpace ℝ (Fin d)) :
    conductivityWeight Ω₁ σ₁ σ₂ x =
      let _ := Classical.propDecidable (x ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin d))))
      if x ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) then σ₁ else σ₂ := by rfl

/-- Continuous symmetric bilinear weighted Dirichlet conductivity form
`(u, v) ↦ ∫_Ω σ(x) ⟪∇u(x), ∇v(x)⟫ dx` on `W^{1,2}(Ω)`. -/
def conductivityForm : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (weightedL2Form (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (conductivityWeight Ω₁ σ₁ σ₂) (max |σ₁| |σ₂|) (le_max_of_le_left (abs_nonneg σ₁))
      (by
        classical
        have hfun : conductivityWeight Ω₁ σ₁ σ₂ =
            fun x ↦ if x ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) then σ₁ else σ₂ := by
          ext x; by_cases hx : x ∈ (Ω₁ : Set _) <;> simp [conductivityWeight_def, hx]
        rw [hfun]
        exact (Measurable.ite Ω₁.isOpen.measurableSet measurable_const
          measurable_const).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ (Ω₁ : Set _) <;> simp [conductivityWeight_def, hx])).bilinearComp
    W1p.gradientL W1p.gradientL

@[simp, grind =]
theorem conductivityForm_apply (u v : W1p volume Ω 2) :
    conductivityForm Ω Ω₁ σ₁ σ₂ u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        conductivityWeight Ω₁ σ₁ σ₂ x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ := by
  rw [conductivityForm, ContinuousLinearMap.bilinearComp_apply, weightedL2Form_apply,
    W1p.gradientL_apply, W1p.gradientL_apply]
theorem conductivityForm_symm (u v : W1p volume Ω 2) :
    conductivityForm Ω Ω₁ σ₁ σ₂ u v = conductivityForm Ω Ω₁ σ₁ σ₂ v u := by
  rw [conductivityForm, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.bilinearComp_apply]; exact weightedL2Form_symm _ _ _ _ _ _ _ _
theorem conductivityForm_self_ge (u : W1p volume Ω 2) :
    min σ₁ σ₂ * ‖W1p.gradient u‖ ^ 2 ≤ conductivityForm Ω Ω₁ σ₁ σ₂ u u := by
  rw [conductivityForm, ContinuousLinearMap.bilinearComp_apply, W1p.gradientL_apply]
  exact weightedL2Form_self_ge _ _ _ _ _ _ (min σ₁ σ₂)
    (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ (Ω₁ : Set _) <;> simp [conductivityWeight_def, hx]) (W1p.gradient u)
end ConductivityOnly

section BasicRobin

variable {d : ℕ} (hd : 0 < d) {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ₁ : IsBoundedLipschitzDomain (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) (hsub : Ω₁ ≤ Ω)

/-- Canonical Robin interface trace `W^{1,2}(Ω) →L[ℝ] L²(∂Ω₁, σ_{∂Ω₁})`. -/
def robinTraceL :
    W1p volume Ω 2 →L[ℝ]
      Lp ℝ 2 (euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) :=
  (frontierTraceEuclidL hd hΩ₁).comp (W1p.restrictL hsub)
theorem robinTraceL_def :
    robinTraceL hd hΩ₁ hsub = (frontierTraceEuclidL hd hΩ₁).comp (W1p.restrictL hsub) := by rfl
@[simp, grind =]
theorem robinTraceL_apply (u : W1p volume Ω 2) :
    robinTraceL hd hΩ₁ hsub u = frontierTraceEuclidL hd hΩ₁ (W1p.restrictL hsub u) := by rfl
/-- On a domain of finite measure, `robinTraceL` maps the constant function `c` to `c` a.e. -/
theorem robinTraceL_constW1p_ae
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (c : ℝ) :
    robinTraceL hd hΩ₁ hsub (constW1p hfin c) =ᵐ[
      euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c := by
  have hfin₁ : volume (Ω₁ : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ₁).1.measure_lt_top
  have hres : W1p.restrictL hsub (constW1p hfin c) = constW1p hfin₁ c := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_restrictL_ae hsub (constW1p hfin c),
      ae_restrict_of_ae_restrict_of_subset hsub (value_constW1p_ae hfin c),
      value_constW1p_ae hfin₁ c] with x hx1 hx2 hx3; exact hx1.trans (hx2.trans hx3.symm)
  rw [robinTraceL_apply, hres]; exact frontierTraceEuclidL_constW1p_ae hd hΩ₁ hfin₁ c

/-- Continuous symmetric bilinear Robin boundary form on a subset `S ⊆ ℝ^d`:
`(u, v) ↦ ∫ u_Γ(x) v_Γ(x) d(σ_{∂Ω₁} ⌞ S)(x)`. -/
def boundaryRobinForm (S : Set (EuclideanSpace ℝ (Fin d))) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  let σ := euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))
  let R := (Lp.LpToLpOfMeasureLeSMul (μ := σ.restrict S) (ν := σ) (E := ℝ) (p := 2) (c := 1)
    ENNReal.one_ne_top (by rw [one_smul]; exact Measure.restrict_le_self)).comp
    (robinTraceL hd hΩ₁ hsub)
  (innerSL ℝ).bilinearComp R R

@[simp, grind =]
theorem boundaryRobinForm_apply (S : Set (EuclideanSpace ℝ (Fin d))) (u v : W1p volume Ω 2) :
    boundaryRobinForm hd hΩ₁ hsub S u v =
      ∫ x, robinTraceL hd hΩ₁ hsub u x * robinTraceL hd hΩ₁ hsub v x
        ∂((euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))).restrict S) := by
  let σ := euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))
  have hle : σ.restrict S ≤ (1 : ℝ≥0∞) • σ := by rw [one_smul]; exact Measure.restrict_le_self
  rw [boundaryRobinForm, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle
      (robinTraceL hd hΩ₁ hsub u),
    Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle
      (robinTraceL hd hΩ₁ hsub v)] with x hx1 hx2
  rw [RCLike.inner_apply, conj_trivial]
  change (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle (robinTraceL hd hΩ₁ hsub v)) x *
      (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle (robinTraceL hd hΩ₁ hsub u)) x =
    robinTraceL hd hΩ₁ hsub u x * robinTraceL hd hΩ₁ hsub v x
  rw [hx1, hx2, mul_comm]

theorem boundaryRobinForm_symm (S : Set (EuclideanSpace ℝ (Fin d))) (u v : W1p volume Ω 2) :
    boundaryRobinForm hd hΩ₁ hsub S u v = boundaryRobinForm hd hΩ₁ hsub S v u := by
  rw [boundaryRobinForm_apply, boundaryRobinForm_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
theorem boundaryRobinForm_self_nonneg (S : Set (EuclideanSpace ℝ (Fin d))) (u : W1p volume Ω 2) :
    0 ≤ boundaryRobinForm hd hΩ₁ hsub S u u := by
  rw [boundaryRobinForm_apply]; exact integral_nonneg fun _ ↦ mul_self_nonneg _
theorem sum_boundaryRobinForm_eq_norm_sq {n : ℕ}
    {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    (u : W1p volume Ω 2) :
    ∑ i : Fin n, boundaryRobinForm hd hΩ₁ hsub (Γ i) u u = ‖robinTraceL hd hΩ₁ hsub u‖ ^ 2 := by
  simp_rw [boundaryRobinForm_apply]
  have hint : Integrable (fun x ↦ robinTraceL hd hΩ₁ hsub u x * robinTraceL hd hΩ₁ hsub u x)
      (euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) :=
    (L2.integrable_inner (𝕜 := ℝ) (robinTraceL hd hΩ₁ hsub u)
      (robinTraceL hd hΩ₁ hsub u)).congr (Filter.Eventually.of_forall fun _ ↦ by
      simp only; rw [RCLike.inner_apply, conj_trivial])
  rw [← integral_frontier_eq_sum_partition hΓ hint,
    ← Lp.integral_norm_sq_eq_norm_sq (robinTraceL hd hΩ₁ hsub u)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp only [Real.norm_eq_abs, ← sq, sq_abs])
end BasicRobin

section RobinPoincare

variable {d : ℕ} (hd : 0 < d) {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))}

/-- Shared Peetre compact-error Poincaré estimate for `(∇, γ_Γ)` on `W^{1,2}(Ω)`. -/
theorem exists_robin_poincare_const (hshunt : IsShuntDomain Ω Ω₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : W1p volume Ω 2,
      C * ‖u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 +
        ‖robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer u‖ ^ 2 := by
  let hΩ := hshunt.isBoundedLipschitzDomain_outer
  let hΩ₁ := hshunt.isBoundedLipschitzDomain_inner
  let hsub := hshunt.inner_le_outer
  let T := (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).prod (robinTraceL hd hΩ₁ hsub)
  have hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
    isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ
  have hbound : ∀ u : W1p volume Ω 2,
      ‖u‖ ≤ 1 * ‖T u‖ + ‖W1p.valueL (mu := volume) (Omega := Ω) (p := 2) u‖ := fun u ↦ by
    have hle : ‖W1p.gradient u‖ ≤ ‖T u‖ := by
      simpa only [T, ContinuousLinearMap.prod_apply, W1p.gradientL_apply, Prod.norm_def] using
        le_max_left ‖W1p.gradient u‖ ‖robinTraceL hd hΩ₁ hsub u‖
    rw [one_mul, add_comm, W1p.valueL_apply]
    exact (W1p.norm_le_norm_value_add_norm_gradient u).trans (by gcongr)
  have hdisj : Disjoint T.ker (⊤ : Submodule ℝ (W1p volume Ω 2)) := by
    rw [Submodule.disjoint_def]; intro u hu _
    have hgrad : W1p.gradient u = 0 := by
      simpa only [T, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
        W1p.gradientL_apply, Prod.fst_zero] using congrArg Prod.fst hu
    have htr : robinTraceL hd hΩ₁ hsub u = 0 := by
      simpa only [T, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.prod_apply, Prod.snd_zero] using congrArg Prod.snd hu
    obtain ⟨c, hc⟩ :=
      W1p.exists_value_ae_eq_const_of_gradient_eq_zero hshunt.isPreconnected_outer hgrad
    have hc₁ : W1p.value (W1p.restrictL hsub u) =ᵐ[
        volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c :=
      (W1p.value_restrictL_ae hsub u).trans (ae_restrict_of_ae_restrict_of_subset hsub hc)
    have htr_c : (robinTraceL hd hΩ₁ hsub u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c := by
      rw [robinTraceL_apply]
      exact frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ₁ continuousOn_const hc₁
    have hzero_c : (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) =ᵐ[
        euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))] 0 :=
      htr_c.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp htr)
    have hc0 : c = 0 := by
      by_contra hcne
      have hpos := hshunt.surfaceMeasure_frontier_inner_pos
      rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self,
        ← euclideanSurfaceMeasure_univ] at hpos
      exact hpos.ne' (by simpa [hcne] using ae_iff.mp hzero_c)
    refine W1p.ext_value (Lp.ext ?_)
    have hval0 : W1p.value (0 : W1p volume Ω 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
    filter_upwards [hc, Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
      with x hx1 hx2; rw [hval0, hx1, hc0]; exact hx2.symm
  obtain ⟨c, hc, hlin⟩ := T.exists_pos_mul_norm_le_of_compact_estimate hK hbound isClosed_univ hdisj
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun u ↦ ?_⟩
  have h2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg u)) (hlin u Submodule.mem_top) 2
  have hmax : ‖T u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 + ‖robinTraceL hd hΩ₁ hsub u‖ ^ 2 := by
    rw [Prod.norm_def]; simp only [T, ContinuousLinearMap.prod_apply, W1p.gradientL_apply]
    rcases le_total ‖W1p.gradient u‖ ‖robinTraceL hd hΩ₁ hsub u‖ with hle | hle
    · rw [max_eq_right hle]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left hle]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hfinal := h2.trans hmax; rwa [mul_pow] at hfinal
end RobinPoincare

section ShuntBilinearForms
variable {d : ℕ} (hd : 0 < d) {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))}
section FixedDomainBilin
variable (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (hΩ₁ : IsBoundedLipschitzDomain (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) (hsub : Ω₁ ≤ Ω)
  {m : ℕ} (E : Fin m → Set (EuclideanSpace ℝ (Fin d)))
/-- Restriction of the weighted conductivity form `conductivityForm` to `H¹_□(Ω)`. -/
def conductivityOnShunt (Ω₁ : Opens (EuclideanSpace ℝ (Fin d))) (σ₁ σ₂ : ℝ) :
    shuntSubmodule hd hΩ E →L[ℝ] shuntSubmodule hd hΩ E →L[ℝ] ℝ :=
  (conductivityForm Ω Ω₁ σ₁ σ₂).bilinearComp
    (shuntSubmodule hd hΩ E).subtypeL (shuntSubmodule hd hΩ E).subtypeL
@[simp, grind =]
theorem conductivityOnShunt_apply (Ω₁ : Opens (EuclideanSpace ℝ (Fin d))) (σ₁ σ₂ : ℝ)
    (u v : shuntSubmodule hd hΩ E) :
    conductivityOnShunt hd hΩ E Ω₁ σ₁ σ₂ u v =
      conductivityForm Ω Ω₁ σ₁ σ₂ (u : W1p volume Ω 2) (v : W1p volume Ω 2) := by rfl
/-- Restriction of the boundary Robin form `boundaryRobinForm` on `S` to `H¹_□(Ω)`. -/
def boundaryRobinOnShunt (S : Set (EuclideanSpace ℝ (Fin d))) :
    shuntSubmodule hd hΩ E →L[ℝ] shuntSubmodule hd hΩ E →L[ℝ] ℝ :=
  (boundaryRobinForm hd hΩ₁ hsub S).bilinearComp
    (shuntSubmodule hd hΩ E).subtypeL (shuntSubmodule hd hΩ E).subtypeL
@[simp, grind =]
theorem boundaryRobinOnShunt_apply (S : Set (EuclideanSpace ℝ (Fin d)))
    (u v : shuntSubmodule hd hΩ E) :
    boundaryRobinOnShunt hd hΩ hΩ₁ hsub E S u v =
      boundaryRobinForm hd hΩ₁ hsub S (u : W1p volume Ω 2) (v : W1p volume Ω 2) := by rfl
section MeasBilin
variable (σ₁ σ₂ : ℝ) {γ_fn : EuclideanSpace ℝ (Fin d) → ℝ}
  (hγ_meas : Measurable γ_fn) {c₀ C₀ : ℝ}
  (hγ_bound : ∀ᵐ x ∂(euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))),
    γ_fn x ∈ Set.Icc c₀ C₀)

/-- General `L^∞_+(Γ)` variational bilinear form on `H¹_□(Ω)` for a measurable bounded Robin
transmission coefficient `γ_fn`. -/
def shuntMeasBilinearForm :
    shuntSubmodule hd hΩ E →L[ℝ] shuntSubmodule hd hΩ E →L[ℝ] ℝ :=
  conductivityOnShunt hd hΩ E Ω₁ σ₁ σ₂ +
    (weightedL2Form (euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d))))
      γ_fn (max |c₀| |C₀|) (le_max_of_le_left (abs_nonneg c₀)) hγ_meas.aestronglyMeasurable
      (hγ_bound.mono fun _ hx ↦ abs_le.mpr
        ⟨((neg_abs_le c₀).trans hx.1).trans' (neg_le_neg (le_max_left _ _)),
         hx.2.trans ((le_abs_self C₀).trans (le_max_right _ _))⟩)).bilinearComp
      ((robinTraceL hd hΩ₁ hsub).comp (shuntSubmodule hd hΩ E).subtypeL)
      ((robinTraceL hd hΩ₁ hsub).comp (shuntSubmodule hd hΩ E).subtypeL)

@[simp, grind =]
theorem shuntMeasBilinearForm_apply (u v : shuntSubmodule hd hΩ E) :
    shuntMeasBilinearForm hd hΩ hΩ₁ hsub E σ₁ σ₂ hγ_meas hγ_bound u v =
      conductivityForm Ω Ω₁ σ₁ σ₂ (u : W1p volume Ω 2) (v : W1p volume Ω 2) +
        ∫ x, γ_fn x * (robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2) x *
          robinTraceL hd hΩ₁ hsub (v : W1p volume Ω 2) x)
          ∂(euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) := by
  simp only [shuntMeasBilinearForm, add_apply, conductivityOnShunt_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, weightedL2Form_apply]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm (robinTraceL hd hΩ₁ hsub (v : W1p volume Ω 2) x)]

theorem shuntMeasBilinearForm_symm (u v : shuntSubmodule hd hΩ E) :
    shuntMeasBilinearForm hd hΩ hΩ₁ hsub E σ₁ σ₂ hγ_meas hγ_bound u v =
      shuntMeasBilinearForm hd hΩ hΩ₁ hsub E σ₁ σ₂ hγ_meas hγ_bound v u := by
  simp only [shuntMeasBilinearForm_apply]; rw [conductivityForm_symm]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
end MeasBilin

section PiecewiseBilin

variable {n : ℕ} (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ₁ σ₂ : ℝ) (γ : Fin n → ℝ)

/-- Piecewise-constant shunt Robin bilinear form on `H¹_□(Ω)` for `γ : Fin n → ℝ` on a partition
`Γ` of `∂Ω₁`. -/
def shuntBilinearForm : shuntSubmodule hd hΩ E →L[ℝ] shuntSubmodule hd hΩ E →L[ℝ] ℝ :=
  conductivityOnShunt hd hΩ E Ω₁ σ₁ σ₂ +
    ∑ i : Fin n, γ i • boundaryRobinOnShunt hd hΩ hΩ₁ hsub E (Γ i)
theorem shuntBilinearForm_def :
    shuntBilinearForm hd hΩ hΩ₁ hsub E Γ σ₁ σ₂ γ =
      conductivityOnShunt hd hΩ E Ω₁ σ₁ σ₂ +
        ∑ i : Fin n, γ i • boundaryRobinOnShunt hd hΩ hΩ₁ hsub E (Γ i) := by rfl
@[simp, grind =]
theorem shuntBilinearForm_apply (u v : shuntSubmodule hd hΩ E) :
    shuntBilinearForm hd hΩ hΩ₁ hsub E Γ σ₁ σ₂ γ u v =
      conductivityForm Ω Ω₁ σ₁ σ₂ (u : W1p volume Ω 2) (v : W1p volume Ω 2) +
        ∑ i : Fin n, γ i * boundaryRobinForm hd hΩ₁ hsub (Γ i)
          (u : W1p volume Ω 2) (v : W1p volume Ω 2) := by
  simp [shuntBilinearForm_def]
theorem shuntBilinearForm_symm (u v : shuntSubmodule hd hΩ E) :
    shuntBilinearForm hd hΩ hΩ₁ hsub E Γ σ₁ σ₂ γ u v =
      shuntBilinearForm hd hΩ hΩ₁ hsub E Γ σ₁ σ₂ γ v u := by
  simp only [shuntBilinearForm_apply]; rw [conductivityForm_symm]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [boundaryRobinForm_symm]
/-- Nonnegativity of `shuntBilinearForm` on the diagonal for nonnegative `σ₁, σ₂, γ`. -/
theorem shuntBilinearForm_self_nonneg (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hγ : ∀ i, 0 ≤ γ i)
    (u : shuntSubmodule hd hΩ E) : 0 ≤ shuntBilinearForm hd hΩ hΩ₁ hsub E Γ σ₁ σ₂ γ u u := by
  rw [shuntBilinearForm_apply]
  exact add_nonneg ((mul_nonneg (le_min hσ₁ hσ₂) (sq_nonneg _)).trans
      (conductivityForm_self_ge Ω Ω₁ σ₁ σ₂ (u : W1p volume Ω 2)))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγ i)
      (boundaryRobinForm_self_nonneg hd hΩ₁ hsub (Γ i) (u : W1p volume Ω 2)))
end PiecewiseBilin
end FixedDomainBilin

section CoercivityTheorems

variable (hshunt : IsShuntDomain Ω Ω₁) {m : ℕ} (E : Fin m → Set (EuclideanSpace ℝ (Fin d)))

private theorem isCoercive_shuntMeasBilinearForm_aux
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ₁ : IsBoundedLipschitzDomain (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) (hsub : Ω₁ ≤ Ω)
    {K : ℝ} (hK : 0 < K)
    (hpoinc : ∀ u : W1p volume Ω 2,
      K * ‖u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 + ‖robinTraceL hd hΩ₁ hsub u‖ ^ 2)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {γ_fn : EuclideanSpace ℝ (Fin d) → ℝ} (hγ_meas : Measurable γ_fn) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hγ_bound : ∀ᵐ x ∂(euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))),
      γ_fn x ∈ Set.Icc c₀ C₀) :
    IsCoercive (shuntMeasBilinearForm hd hΩ hΩ₁ hsub E σ₁ σ₂ hγ_meas hγ_bound) := by
  let α := min (min σ₁ σ₂) c₀
  have hα : 0 < α := lt_min (lt_min hσ₁ hσ₂) hc₀
  refine ⟨α * K, mul_pos hα hK, fun u ↦ ?_⟩
  have hcond := conductivityForm_self_ge Ω Ω₁ σ₁ σ₂ (u : W1p volume Ω 2)
  have hrob : c₀ * ‖robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2)‖ ^ 2 ≤
      ∫ x, γ_fn x * (robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2) x *
          robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2) x)
        ∂(euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hlow := weightedL2Form_self_ge
      (euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) γ_fn (max |c₀| |C₀|)
      (le_max_of_le_left (abs_nonneg c₀)) hγ_meas.aestronglyMeasurable
      (hγ_bound.mono fun _ hx ↦ abs_le.mpr
        ⟨((neg_abs_le c₀).trans hx.1).trans' (neg_le_neg (le_max_left _ _)),
         hx.2.trans ((le_abs_self C₀).trans (le_max_right _ _))⟩)
      c₀ (hγ_bound.mono fun _ hx ↦ hx.1) (robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2))
    rw [weightedL2Form_apply] at hlow
    refine hlow.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_))
    simp only; rw [RCLike.inner_apply, conj_trivial]
  have h1 : α * K * ‖u‖ * ‖u‖ ≤
      α * (‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 +
        ‖robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2)‖ ^ 2) := by
    rw [mul_assoc, ← sq, ← Submodule.norm_coe u, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpoinc (u : W1p volume Ω 2)) hα.le
  have h2 : α * (‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 +
      ‖robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2)‖ ^ 2) ≤
      min σ₁ σ₂ * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 +
        c₀ * ‖robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2)‖ ^ 2 := by
    rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have h3 := add_le_add hcond hrob
  rw [← shuntMeasBilinearForm_apply hd hΩ hΩ₁ hsub E σ₁ σ₂ hγ_meas hγ_bound u u] at h3
  exact h1.trans (h2.trans h3)

/-- Coercivity of the general `L^∞_+(Γ)` variational bilinear form `shuntMeasBilinearForm`. -/
theorem isCoercive_shuntMeasBilinearForm {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {γ_fn : EuclideanSpace ℝ (Fin d) → ℝ} (hγ_meas : Measurable γ_fn) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hγ_bound : ∀ᵐ x ∂(euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))),
      γ_fn x ∈ Set.Icc c₀ C₀) :
    IsCoercive (shuntMeasBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
      hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E σ₁ σ₂ hγ_meas hγ_bound) := by
  obtain ⟨K, hK, hpoinc⟩ := exists_robin_poincare_const hd hshunt
  exact isCoercive_shuntMeasBilinearForm_aux hd E hshunt.isBoundedLipschitzDomain_outer
    hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer hK hpoinc hσ₁ hσ₂ hγ_meas hc₀
    hγ_bound

private theorem isCoercive_shuntBilinearForm_aux
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ₁ : IsBoundedLipschitzDomain (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) (hsub : Ω₁ ≤ Ω)
    {K : ℝ} (hK : 0 < K)
    (hpoinc : ∀ u : W1p volume Ω 2,
      K * ‖u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 + ‖robinTraceL hd hΩ₁ hsub u‖ ^ 2)
    {n : ℕ} {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {γ : Fin n → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hγc : ∀ i, c₀ ≤ γ i) :
    IsCoercive (shuntBilinearForm hd hΩ hΩ₁ hsub E Γ σ₁ σ₂ γ) := by
  let α : ℝ := min (min σ₁ σ₂) c₀
  have hα : 0 < α := lt_min (lt_min hσ₁ hσ₂) hc₀
  refine ⟨α * K, mul_pos hα hK, fun u ↦ ?_⟩
  have hcond := conductivityForm_self_ge Ω Ω₁ σ₁ σ₂ (u : W1p volume Ω 2)
  have hrob : c₀ * ‖robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2)‖ ^ 2 ≤
      ∑ i : Fin n, γ i * boundaryRobinForm hd hΩ₁ hsub (Γ i)
        (u : W1p volume Ω 2) (u : W1p volume Ω 2) := by
    rw [← sum_boundaryRobinForm_eq_norm_sq hd hΩ₁ hsub hΓ (u : W1p volume Ω 2), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hγc i)
      (boundaryRobinForm_self_nonneg hd hΩ₁ hsub (Γ i) (u : W1p volume Ω 2))
  have h1 : α * K * ‖u‖ * ‖u‖ ≤
      α * (‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 +
        ‖robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2)‖ ^ 2) := by
    rw [mul_assoc, ← sq, ← Submodule.norm_coe u, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpoinc (u : W1p volume Ω 2)) hα.le
  have h2 : α * (‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 +
      ‖robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2)‖ ^ 2) ≤
      min σ₁ σ₂ * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 +
        c₀ * ‖robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2)‖ ^ 2 := by
    rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have h3 := add_le_add hcond hrob
  rw [← shuntBilinearForm_apply hd hΩ hΩ₁ hsub E Γ σ₁ σ₂ γ u u] at h3
  exact h1.trans (h2.trans h3)

/-- Coercivity of the piecewise-constant Robin bilinear form `shuntBilinearForm` for positive
conductivities `σ₁, σ₂ > 0` and positive piecewise-constant `γ : Fin n → ℝ`. -/
theorem isCoercive_shuntBilinearForm {n : ℕ} {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFrontierPartition Ω₁ Γ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) :
    IsCoercive (shuntBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
      hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ) := by
  have : Nonempty (Fin n) := hΓ.nonempty_index hshunt.surfaceMeasure_frontier_inner_pos
  let γmin : ℝ := Finset.univ.inf' Finset.univ_nonempty γ
  have hγmin_pos : 0 < γmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hγ i
  have hγmin_le : ∀ i, γmin ≤ γ i := fun i ↦ Finset.inf'_le γ (Finset.mem_univ i)
  obtain ⟨K, hK, hpoinc⟩ := exists_robin_poincare_const hd hshunt
  exact isCoercive_shuntBilinearForm_aux hd E hshunt.isBoundedLipschitzDomain_outer
    hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer hK hpoinc hΓ hσ₁ hσ₂
    hγmin_pos hγmin_le

end CoercivityTheorems
end ShuntBilinearForms
end RobinAndCoercivity

end Papers.arxiv_2411_00482
