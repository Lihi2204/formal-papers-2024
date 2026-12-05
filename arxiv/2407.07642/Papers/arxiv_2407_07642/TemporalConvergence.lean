module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Offen, "Machine learning of
   discrete field theories with guaranteed convergence and uncertainty quantification",
   arXiv:2407.07642, https://arxiv.org/abs/2407.07642. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, "Machine learning of discrete field theories with guaranteed convergence and
uncertainty quantification", arXiv:2407.07642, https://arxiv.org/abs/2407.07642.
Original paper copyright (c) 2024 Christian Offen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2407_07642/README.md.
-/

public import Papers.arxiv_2407_07642.DataDrivenFramework

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Alternative Convergence Statement for Temporal Discrete Lagrangians

This module formalizes Appendix B (`\label{app:DiscreteLagrangiansFromPDETheorem}`,
`Appendix.tex` lines 102–157) of Christian Offen, *Machine learning of discrete field theories
with guaranteed convergence and uncertainty quantification* (`arXiv:2407.07642v1`):

1. **Two-point $\mathcal{C}^1(\overline{\Omega})$ operators, admissible temporal stencils, and
   normalisation**:
   * Bounded linear temporal discrete Euler–Lagrange operator `c1DelTemporalCLM` and
     normalisation operator `c1NormaliseTemporalCLM` representing
     $\Phi_b(L_d) = (-\nabla_2 L_d(u_b), L_d(u_b)) \in \mathbb{R}^d \times \mathbb{R}$
     (Eq. `eq:NormalisationThmLdTemporal`, `Appendix.tex` line 130), together with exact
     interior agreement `c1DelTemporalCLM_eq_delTemporal`.
   * Admissible temporal stencil set `admissibleStencilsTemporal Ω L_ref` ($\hat{\Omega}$),
     closedness `isClosed_admissibleStencilsTemporal`, and closure inclusion
     `closure_range_subset_admissibleStencilsTemporal`
     ($\overline{\Omega_0} \subseteq \hat{\Omega}$).
2. **Nested convex optimisation in uniformly convex Banach spaces**:
   * Finite-step affine subspaces `affineSubspaceTemporal` ($A^{(j)}$) and limit affine subspace
     `affineLimitSubspaceTemporal` ($A^{(\infty)}$), closedness, convexity, antitonicity
     (`antitone_affineSubspaceTemporal`), and exact intersection identity
     `affineLimitSubspaceTemporal_eq_iInter` ($A^{(\infty)} = \bigcap_{j \in \mathbb{N}} A^{(j)}$).
   * Unique minimum-norm temporal Lagrangians `minNormLagrangianTemporal` ($L_{d,(j)}$) and
     `limitMinNormLagrangianTemporal` ($L_{d,(\infty)}$), and strong convergence in `‖·‖_B` and
     `‖·‖_{\mathcal{C}^1(\overline{\Omega})}` (`tendsto_minNormLagrangianTemporal`,
     `tendsto_map_minNormLagrangianTemporal`).
3. **Posterior Gaussian process convergence (`thm:ConvergenceThmLdTemporal`) & Lipschitz flow**:
   * Step-$j$ flattened observation functionals `obsTemporalAtStep` and targets
     `targetTemporalAtStep`, minimum-norm interpolant identification
     `minNormInterpolant_obsTemporalAtStep_eq`, conditional expectation characterization
     `condExp_obsTemporalAtStep_eq`, full convergence theorem `convergenceThmLdTemporal`, and
     dense-projection coverage `delTemporal_eq_zero_on_domain_of_dense_proj`.
   * Discrete flow map extension `flowTemporalStencil`, dense-image closure characterization
     `closure_range_flowTemporalStencil`, and deduction for globally Lipschitz flow maps
     `convergenceThmLdTemporal_of_lipschitz_flow` (`Appendix.tex` lines 151–156).
   * Concrete joint non-vacuity witness `temporalConvergence_quadRKHS_witness` on a 1D quadratic
     temporal RKHS (`L_d(u, u⁺) = ½(u⁺ - u)²` solving `u⁻ - 2u + u⁺ = 0`).

## Main declarations

* Temporal $\mathcal{C}^1(\overline{\Omega})$ operators and admissible stencils:
  `Papers.arxiv_2407_07642.c1DelTemporalCLM`, `Papers.arxiv_2407_07642.c1DelTemporalCLM_def`,
  `Papers.arxiv_2407_07642.c1DelTemporalCLM_apply`,
  `Papers.arxiv_2407_07642.c1DelTemporalCLM_eq_delTemporal`,
  `Papers.arxiv_2407_07642.c1NormaliseTemporalCLM`,
  `Papers.arxiv_2407_07642.c1NormaliseTemporalCLM_def`,
  `Papers.arxiv_2407_07642.c1NormaliseTemporalCLM_apply`,
  `Papers.arxiv_2407_07642.admissibleStencilsTemporal`,
  `Papers.arxiv_2407_07642.mem_admissibleStencilsTemporal_iff`,
  `Papers.arxiv_2407_07642.isClosed_admissibleStencilsTemporal`,
  `Papers.arxiv_2407_07642.closure_range_subset_admissibleStencilsTemporal`.
* Nested affine subspaces and Banach convergence:
  `Papers.arxiv_2407_07642.affineSubspaceTemporal`,
  `Papers.arxiv_2407_07642.mem_affineSubspaceTemporal_iff`,
  `Papers.arxiv_2407_07642.affineLimitSubspaceTemporal`,
  `Papers.arxiv_2407_07642.mem_affineLimitSubspaceTemporal_iff`,
  `Papers.arxiv_2407_07642.isClosed_affineSubspaceTemporal`,
  `Papers.arxiv_2407_07642.convex_affineSubspaceTemporal`,
  `Papers.arxiv_2407_07642.isClosed_affineLimitSubspaceTemporal`,
  `Papers.arxiv_2407_07642.convex_affineLimitSubspaceTemporal`,
  `Papers.arxiv_2407_07642.antitone_affineSubspaceTemporal`,
  `Papers.arxiv_2407_07642.affineLimitSubspaceTemporal_eq_iInter`,
  `Papers.arxiv_2407_07642.minNormLagrangianTemporal`,
  `Papers.arxiv_2407_07642.limitMinNormLagrangianTemporal`,
  `Papers.arxiv_2407_07642.tendsto_minNormLagrangianTemporal`,
  `Papers.arxiv_2407_07642.tendsto_map_minNormLagrangianTemporal`.
* Posterior GP convergence (`thm:ConvergenceThmLdTemporal`) & Lipschitz flow deduction:
  `Papers.arxiv_2407_07642.obsTemporalAtStep`,
  `Papers.arxiv_2407_07642.targetTemporalAtStep`,
  `Papers.arxiv_2407_07642.forall_obsTemporalAtStep_eq_iff`,
  `Papers.arxiv_2407_07642.minNormInterpolant_obsTemporalAtStep_eq`,
  `Papers.arxiv_2407_07642.condExp_obsTemporalAtStep_eq`,
  `Papers.arxiv_2407_07642.convergenceThmLdTemporal`,
  `Papers.arxiv_2407_07642.delTemporal_eq_zero_on_domain_of_dense_proj`,
  `Papers.arxiv_2407_07642.flowTemporalStencil`,
  `Papers.arxiv_2407_07642.closure_range_flowTemporalStencil`,
  `Papers.arxiv_2407_07642.subset_prMinusTemp_closure_range_flowTemporalStencil`,
  `Papers.arxiv_2407_07642.convergenceThmLdTemporal_of_lipschitz_flow`,
  `Papers.arxiv_2407_07642.temporalConvergence_quadRKHS_witness`.

## Source correspondence

* `Appendix.tex`, lines 108–149: `c1DelTemporalCLM`, `c1NormaliseTemporalCLM`,
  `admissibleStencilsTemporal`, `obsTemporalAtStep`, `targetTemporalAtStep`,
  `condExp_obsTemporalAtStep_eq`, `convergenceThmLdTemporal`,
  `delTemporal_eq_zero_on_domain_of_dense_proj`.
* `Appendix.tex`, lines 151–156 (Lipschitz discrete flow map deduction): `flowTemporalStencil`,
  `closure_range_flowTemporalStencil`, `subset_prMinusTemp_closure_range_flowTemporalStencil`,
  `convergenceThmLdTemporal_of_lipschitz_flow`.

## Formalization Notes

* **`Appendix.tex` line 127**: Writes $p_b \in \mathbb{R}$ as a typographical slip for
  $p_b \in \mathbb{R}^d$ (`FieldVec d`), matching $\Phi_b(L_d) = (-\nabla_2 L_d(u_b), L_d(u_b))$
  in `\eqref{eq:NormalisationThmLdTemporal}`.
* **`Appendix.tex` line 154**: Writes $(x_0^{(j)}, g(x_0^{(j)}, x_1^{(j)}))$ as shorthand for the
  three-point temporal stencil $(x_0^{(j)}, x_1^{(j)}, g(x_0^{(j)}, x_1^{(j)}))$
  (`flowTemporalStencil g (w j).1`).
-/

public noncomputable section

open Filter Finset InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace

namespace Papers.arxiv_2407_07642

/-! ### 1. Two-Point $\mathcal{C}^1(\overline{\Omega})$ Operators and Admissible Stencils -/

section TemporalC1Operators

variable {d : ℕ} {Ω : Set (TwoPtDomain d)}

/-- Continuous linear temporal discrete Euler–Lagrange operator
`DEL_s(L) = ∇₂ L(u⁻, u) + ∇₁ L(u, u⁺)` on `C1ClosureSpace Ω` (`Appendix.tex` line 119). -/
def c1DelTemporalCLM (s : TemporalStencil d) (hs_minus : prMinusTemp s ∈ closure Ω)
    (hs_plus : prPlusTemp s ∈ closure Ω) : C1ClosureSpace Ω →L[ℝ] FieldVec d :=
  (dualToGrad2Pt2 d).comp (C1ClosureSpace.evalDerivCLM ⟨prMinusTemp s, hs_minus⟩) +
    (dualToGrad2Pt1 d).comp (C1ClosureSpace.evalDerivCLM ⟨prPlusTemp s, hs_plus⟩)

theorem c1DelTemporalCLM_def (s : TemporalStencil d) (hs_minus : prMinusTemp s ∈ closure Ω)
    (hs_plus : prPlusTemp s ∈ closure Ω) :
    c1DelTemporalCLM s hs_minus hs_plus =
      (dualToGrad2Pt2 d).comp (C1ClosureSpace.evalDerivCLM ⟨prMinusTemp s, hs_minus⟩) +
        (dualToGrad2Pt1 d).comp (C1ClosureSpace.evalDerivCLM ⟨prPlusTemp s, hs_plus⟩) := by rfl

@[simp, grind =] theorem c1DelTemporalCLM_apply (s : TemporalStencil d)
    (hs_minus : prMinusTemp s ∈ closure Ω) (hs_plus : prPlusTemp s ∈ closure Ω)
    (L : C1ClosureSpace Ω) :
    c1DelTemporalCLM s hs_minus hs_plus L =
      dualToGrad2Pt2 d (L.deriv ⟨prMinusTemp s, hs_minus⟩) +
        dualToGrad2Pt1 d (L.deriv ⟨prPlusTemp s, hs_plus⟩) := by
  simp [c1DelTemporalCLM_def]

/-- On interior temporal stencils `pr₋ s ∈ Ω` and `pr₊ s ∈ Ω`, `c1DelTemporalCLM` agrees with
`delTemporal`. -/
theorem c1DelTemporalCLM_eq_delTemporal (s : TemporalStencil d)
    (h_minus : prMinusTemp s ∈ Ω) (h_plus : prPlusTemp s ∈ Ω) (L : C1ClosureSpace Ω) :
    c1DelTemporalCLM s (subset_closure h_minus) (subset_closure h_plus) L =
      delTemporal (extendZeroOnClosure Ω L.val) s := by
  rw [c1DelTemporalCLM_apply, delTemporal_def, ← L.fderiv_extendZeroOnClosure_eq _ h_minus,
    ← L.fderiv_extendZeroOnClosure_eq _ h_plus,
    dualToGrad2Pt2_fderiv (L.hasFDerivAt_open _ h_minus).differentiableAt,
    dualToGrad2Pt1_fderiv (L.hasFDerivAt_open _ h_plus).differentiableAt]

/-- Single-point temporal normalisation operator
`\Phi_b(L_d) = (-\nabla_2 L_d(u_b), L_d(u_b))` on `C1ClosureSpace Ω`
(Eq. `eq:NormalisationThmLdTemporal`, `Appendix.tex` line 130). -/
def c1NormaliseTemporalCLM (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) :
    C1ClosureSpace Ω →L[ℝ] FieldVec d × ℝ :=
  ((-(dualToGrad2Pt2 d)).comp (C1ClosureSpace.evalDerivCLM ⟨ub, hub⟩)).prod
    (C1ClosureSpace.evalValCLM ⟨ub, hub⟩)

theorem c1NormaliseTemporalCLM_def (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) :
    c1NormaliseTemporalCLM ub hub =
      ((-(dualToGrad2Pt2 d)).comp (C1ClosureSpace.evalDerivCLM ⟨ub, hub⟩)).prod
        (C1ClosureSpace.evalValCLM ⟨ub, hub⟩) := by rfl

@[simp, grind =] theorem c1NormaliseTemporalCLM_apply (ub : TwoPtDomain d) (hub : ub ∈ closure Ω)
    (L : C1ClosureSpace Ω) :
    c1NormaliseTemporalCLM ub hub L =
      (-dualToGrad2Pt2 d (L.deriv ⟨ub, hub⟩), L.val ⟨ub, hub⟩) := by
  simp [c1NormaliseTemporalCLM_def]

/-- Admissible temporal stencil set `\hat{\Omega}` for a reference Lagrangian
`L_ref : C1ClosureSpace Ω` (`Appendix.tex` line 118). -/
def admissibleStencilsTemporal (Ω : Set (TwoPtDomain d)) (L_ref : C1ClosureSpace Ω) :
    Set (TemporalStencil d) :=
  {s | ∃ (h_minus : prMinusTemp s ∈ closure Ω) (h_plus : prPlusTemp s ∈ closure Ω),
    c1DelTemporalCLM s h_minus h_plus L_ref = 0}

@[simp, grind =] theorem mem_admissibleStencilsTemporal_iff {L_ref : C1ClosureSpace Ω}
    {s : TemporalStencil d} :
    s ∈ admissibleStencilsTemporal Ω L_ref ↔
      ∃ (h_minus : prMinusTemp s ∈ closure Ω) (h_plus : prPlusTemp s ∈ closure Ω),
        c1DelTemporalCLM s h_minus h_plus L_ref = 0 := Iff.rfl

/-- `admissibleStencilsTemporal Ω L_ref` is closed in `TemporalStencil d`. -/
theorem isClosed_admissibleStencilsTemporal (L_ref : C1ClosureSpace Ω) :
    IsClosed (admissibleStencilsTemporal Ω L_ref) := by
  let S : Set (TemporalStencil d) :=
    (prMinusTemp ⁻¹' closure Ω) ∩ (prPlusTemp ⁻¹' closure Ω)
  have hS_closed : IsClosed S :=
    (isClosed_closure.preimage continuous_prMinusTemp).inter
      (isClosed_closure.preimage continuous_prPlusTemp)
  let evalDel : S → FieldVec d := fun s ↦ c1DelTemporalCLM s.1 s.2.1 s.2.2 L_ref
  have heval_cont : Continuous evalDel := by
    have hp1 : Continuous (fun s : S ↦ (⟨prMinusTemp s.1, s.2.1⟩ : closure Ω)) :=
      (continuous_prMinusTemp.comp continuous_subtype_val).subtype_mk _
    have hp2 : Continuous (fun s : S ↦ (⟨prPlusTemp s.1, s.2.2⟩ : closure Ω)) :=
      (continuous_prPlusTemp.comp continuous_subtype_val).subtype_mk _
    have hg1 : Continuous (fun s : S ↦ dualToGrad2Pt2 d (L_ref.deriv ⟨prMinusTemp s.1, s.2.1⟩)) :=
      (dualToGrad2Pt2 d).continuous.comp (L_ref.deriv.continuous.comp hp1)
    have hg2 : Continuous (fun s : S ↦ dualToGrad2Pt1 d (L_ref.deriv ⟨prPlusTemp s.1, s.2.2⟩)) :=
      (dualToGrad2Pt1 d).continuous.comp (L_ref.deriv.continuous.comp hp2)
    have hsum : Continuous (fun s : S ↦
        dualToGrad2Pt2 d (L_ref.deriv ⟨prMinusTemp s.1, s.2.1⟩) +
          dualToGrad2Pt1 d (L_ref.deriv ⟨prPlusTemp s.1, s.2.2⟩)) := hg1.add hg2
    simpa [evalDel, c1DelTemporalCLM_apply] using hsum
  have hpre : admissibleStencilsTemporal Ω L_ref = Subtype.val '' (evalDel ⁻¹' {0}) := by
    ext s
    exact ⟨fun ⟨h1, h2, hdel⟩ ↦ ⟨⟨s, ⟨h1, h2⟩⟩, hdel, rfl⟩,
      fun ⟨⟨_, ⟨h1, h2⟩⟩, hdel, rfl⟩ ↦ ⟨h1, h2, hdel⟩⟩
  rw [hpre]
  exact hS_closed.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_singleton.preimage heval_cont)

/-- Any temporal observation sequence `u_seq : ℕ → TemporalStencil d` with projections in
`closure Ω` solving `DEL(L_ref)(u_seq j) = 0` satisfies
`closure (range u_seq) ⊆ admissibleStencilsTemporal Ω L_ref`. -/
theorem closure_range_subset_admissibleStencilsTemporal {L_ref : C1ClosureSpace Ω}
    {u_seq : ℕ → TemporalStencil d}
    (hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω)
    (hdel : ∀ j, c1DelTemporalCLM (u_seq j) (hu_cl j).1 (hu_cl j).2 L_ref = 0) :
    closure (Set.range u_seq) ⊆ admissibleStencilsTemporal Ω L_ref := by
  refine (isClosed_admissibleStencilsTemporal L_ref).closure_subset_iff.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨(hu_cl j).1, (hu_cl j).2, hdel j⟩

end TemporalC1Operators

/-! ### 2. Nested Convex Optimisation in Uniformly Convex Banach Spaces -/

section TemporalBanachConvergence

variable {d : ℕ} {Ω : Set (TwoPtDomain d)} {B : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Finite-step affine subspace `A^{(j)} ⊆ B` enforcing `DEL(ι L)(u^{(i)}) = 0` for all
`i : Fin j` and `\Phi_b(ι L) = (p_b, r_b)`. -/
def affineSubspaceTemporal (ι : B →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → TemporalStencil d)
    (hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω)
    (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ) (j : ℕ) : Set B :=
  {L | (∀ i : Fin j, c1DelTemporalCLM (u_seq i.1) (hu_cl i.1).1 (hu_cl i.1).2 (ι L) = 0) ∧
    c1NormaliseTemporalCLM ub hub (ι L) = (pb, rb)}

@[simp, grind =] theorem mem_affineSubspaceTemporal_iff {ι : B →L[ℝ] C1ClosureSpace Ω}
    {u_seq : ℕ → TemporalStencil d}
    {hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω}
    {ub : TwoPtDomain d} {hub : ub ∈ closure Ω} {pb : FieldVec d} {rb : ℝ} {j : ℕ} {L : B} :
    L ∈ affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb j ↔
      (∀ i : Fin j, c1DelTemporalCLM (u_seq i.1) (hu_cl i.1).1 (hu_cl i.1).2 (ι L) = 0) ∧
      c1NormaliseTemporalCLM ub hub (ι L) = (pb, rb) := Iff.rfl

/-- Limit affine subspace `A^{(\infty)} ⊆ B` enforcing `DEL(ι L)(u) = 0` for all
`u ∈ closure (range u_seq)` and `\Phi_b(ι L) = (p_b, r_b)`. -/
def affineLimitSubspaceTemporal (ι : B →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → TemporalStencil d)
    (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ) : Set B :=
  {L | (∀ u ∈ closure (Set.range u_seq),
      ∃ (h_minus : prMinusTemp u ∈ closure Ω) (h_plus : prPlusTemp u ∈ closure Ω),
        c1DelTemporalCLM u h_minus h_plus (ι L) = 0) ∧
    c1NormaliseTemporalCLM ub hub (ι L) = (pb, rb)}

@[simp, grind =] theorem mem_affineLimitSubspaceTemporal_iff {ι : B →L[ℝ] C1ClosureSpace Ω}
    {u_seq : ℕ → TemporalStencil d} {ub : TwoPtDomain d} {hub : ub ∈ closure Ω}
    {pb : FieldVec d} {rb : ℝ} {L : B} :
    L ∈ affineLimitSubspaceTemporal ι u_seq ub hub pb rb ↔
      (∀ u ∈ closure (Set.range u_seq),
        ∃ (h_minus : prMinusTemp u ∈ closure Ω) (h_plus : prPlusTemp u ∈ closure Ω),
          c1DelTemporalCLM u h_minus h_plus (ι L) = 0) ∧
      c1NormaliseTemporalCLM ub hub (ι L) = (pb, rb) := Iff.rfl

/-- `A^{(j)}` is closed in `B`. -/
theorem isClosed_affineSubspaceTemporal (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → TemporalStencil d)
    (hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω)
    (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ) (j : ℕ) :
    IsClosed (affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb j) := by
  have heq : affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb j =
      (⋂ i : Fin j,
        ((c1DelTemporalCLM (u_seq i.1) (hu_cl i.1).1 (hu_cl i.1).2).comp ι) ⁻¹' {0}) ∩
      (((c1NormaliseTemporalCLM ub hub).comp ι) ⁻¹' {(pb, rb)}) := by
    ext L; simp [affineSubspaceTemporal]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_singleton.preimage ?_)
    (isClosed_singleton.preimage ((c1NormaliseTemporalCLM ub hub).comp ι).continuous)
  exact ((c1DelTemporalCLM (u_seq i.1) (hu_cl i.1).1 (hu_cl i.1).2).comp ι).continuous

/-- `A^{(j)}` is convex over `ℝ`. -/
theorem convex_affineSubspaceTemporal (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → TemporalStencil d)
    (hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω)
    (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ) (j : ℕ) :
    Convex ℝ (affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb j) := by
  rintro L₁ ⟨hd1, hn1⟩ L₂ ⟨hd2, hn2⟩ a b _ _ hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [map_add, map_smul, hd1 i, hd2 i, smul_zero, add_zero]
  · simp only [map_add, map_smul, hn1, hn2, ← add_smul, hab, one_smul]

/-- `A^{(\infty)}` is closed in `B`. -/
theorem isClosed_affineLimitSubspaceTemporal (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → TemporalStencil d) (ub : TwoPtDomain d) (hub : ub ∈ closure Ω)
    (pb : FieldVec d) (rb : ℝ) :
    IsClosed (affineLimitSubspaceTemporal ι u_seq ub hub pb rb) := by
  by_cases hadm : (affineLimitSubspaceTemporal ι u_seq ub hub pb rb).Nonempty
  · obtain ⟨L₀, hL₀, _⟩ := hadm
    have heq : affineLimitSubspaceTemporal ι u_seq ub hub pb rb =
        (⋂ (u : TemporalStencil d) (hu : u ∈ closure (Set.range u_seq)),
          ((c1DelTemporalCLM u (hL₀ u hu).choose (hL₀ u hu).choose_spec.choose).comp ι) ⁻¹' {0}) ∩
        (((c1NormaliseTemporalCLM ub hub).comp ι) ⁻¹' {(pb, rb)}) := by
      ext L
      simp only [mem_affineLimitSubspaceTemporal_iff, mem_inter_iff, mem_iInter, Set.mem_preimage,
        ContinuousLinearMap.comp_apply, mem_singleton_iff]
      refine and_congr_left' <| forall₂_congr fun u hu ↦ ?_
      exact ⟨fun ⟨_, _, hdel⟩ ↦ hdel,
        fun hdel ↦ ⟨(hL₀ u hu).choose, (hL₀ u hu).choose_spec.choose, hdel⟩⟩
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun u ↦ isClosed_iInter fun hu ↦ isClosed_singleton.preimage ?_)
      (isClosed_singleton.preimage ((c1NormaliseTemporalCLM ub hub).comp ι).continuous)
    exact ((c1DelTemporalCLM u (hL₀ u hu).choose (hL₀ u hu).choose_spec.choose).comp ι).continuous
  · rw [Set.not_nonempty_iff_eq_empty] at hadm
    rw [hadm]
    exact isClosed_empty

/-- `A^{(\infty)}` is convex over `ℝ`. -/
theorem convex_affineLimitSubspaceTemporal (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → TemporalStencil d) (ub : TwoPtDomain d) (hub : ub ∈ closure Ω)
    (pb : FieldVec d) (rb : ℝ) :
    Convex ℝ (affineLimitSubspaceTemporal ι u_seq ub hub pb rb) := by
  rintro L₁ ⟨hd1, hn1⟩ L₂ ⟨hd2, hn2⟩ a b _ _ hab
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, hdel1⟩ := hd1 u hu
    obtain ⟨_, _, hdel2⟩ := hd2 u hu
    refine ⟨h1, h2, ?_⟩
    simp only [map_add, map_smul, hdel1, hdel2, smul_zero, add_zero]
  · simp only [map_add, map_smul, hn1, hn2, ← add_smul, hab, one_smul]

/-- The nested family `j ↦ affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb j` is antitone. -/
theorem antitone_affineSubspaceTemporal (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → TemporalStencil d)
    (hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω)
    (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ) :
    Antitone (affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb) := by
  intro j k hjk L ⟨hdel, hnorm⟩
  exact ⟨fun i ↦ hdel (Fin.castLE hjk i), hnorm⟩

/-- Exact intersection identity `A^{(\infty)} = \bigcap_{j \in \mathbb{N}} A^{(j)}`. -/
theorem affineLimitSubspaceTemporal_eq_iInter (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → TemporalStencil d)
    (hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω)
    (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ) :
    affineLimitSubspaceTemporal ι u_seq ub hub pb rb =
      ⋂ j : ℕ, affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb j := by
  ext L
  simp only [mem_affineLimitSubspaceTemporal_iff, mem_iInter, mem_affineSubspaceTemporal_iff]
  refine ⟨fun ⟨hdel, hnorm⟩ j ↦ ⟨fun i ↦ ?_, hnorm⟩, fun hall ↦ ⟨?_, (hall 0).2⟩⟩
  · obtain ⟨_, _, hdel_i⟩ := hdel (u_seq i.1) (subset_closure (mem_range_self i.1))
    exact hdel_i
  · have hrange : ∀ m : ℕ,
        c1DelTemporalCLM (u_seq m) (hu_cl m).1 (hu_cl m).2 (ι L) = 0 := fun m ↦
      (hall (m + 1)).1 ⟨m, Nat.lt_succ_self m⟩
    intro u hu
    exact closure_range_subset_admissibleStencilsTemporal hu_cl hrange hu

section UniformlyConvexMinNorm

variable [CompleteSpace B] [UniformConvexSpace B]

/-- Unique minimum-norm temporal Lagrangian `L_{d,(j)} = argmin_{L ∈ A^{(j)}} ‖L‖_B` at step `j`.
-/
def minNormLagrangianTemporal (ι : B →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → TemporalStencil d)
    (hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω)
    (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspaceTemporal ι u_seq ub hub pb rb).Nonempty) (j : ℕ) : B :=
  minNormElem (affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb j)
    (hne.mono ((affineLimitSubspaceTemporal_eq_iInter ι u_seq hu_cl ub hub pb rb).trans_subset
      (iInter_subset _ j)))
    (isClosed_affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb j)
    (convex_affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb j)

/-- Unique limit minimum-norm temporal Lagrangian
`L_{d,(\infty)} = argmin_{L ∈ A^{(\infty)}} ‖L‖_B`. -/
def limitMinNormLagrangianTemporal (ι : B →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → TemporalStencil d)
    (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspaceTemporal ι u_seq ub hub pb rb).Nonempty) : B :=
  minNormElem (affineLimitSubspaceTemporal ι u_seq ub hub pb rb) hne
    (isClosed_affineLimitSubspaceTemporal ι u_seq ub hub pb rb)
    (convex_affineLimitSubspaceTemporal ι u_seq ub hub pb rb)

/-- Strong convergence in `‖·‖_B` of `L_{d,(j)}` to `L_{d,(\infty)}` (`Appendix.tex` line 138).
-/
theorem tendsto_minNormLagrangianTemporal (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → TemporalStencil d)
    (hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω)
    (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspaceTemporal ι u_seq ub hub pb rb).Nonempty) :
    Tendsto (fun j ↦ minNormLagrangianTemporal ι u_seq hu_cl ub hub pb rb hne j)
      atTop (𝓝 (limitMinNormLagrangianTemporal ι u_seq ub hub pb rb hne)) :=
  tendsto_minNormElem_of_antitone
    (antitone_affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb)
    (isClosed_affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb)
    (convex_affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb)
    hne
    (isClosed_affineLimitSubspaceTemporal ι u_seq ub hub pb rb)
    (convex_affineLimitSubspaceTemporal ι u_seq ub hub pb rb)
    (affineLimitSubspaceTemporal_eq_iInter ι u_seq hu_cl ub hub pb rb)

/-- Strong convergence in `‖·‖_{\mathcal{C}^1(\overline{\Omega})}` of `ι L_{d,(j)}` to
`ι L_{d,(\infty)}` (`Appendix.tex` line 138). -/
theorem tendsto_map_minNormLagrangianTemporal (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → TemporalStencil d)
    (hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω)
    (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspaceTemporal ι u_seq ub hub pb rb).Nonempty) :
    Tendsto (fun j ↦ ι (minNormLagrangianTemporal ι u_seq hu_cl ub hub pb rb hne j))
      atTop (𝓝 (ι (limitMinNormLagrangianTemporal ι u_seq ub hub pb rb hne))) :=
  (ι.continuous.tendsto _).comp
    (tendsto_minNormLagrangianTemporal ι u_seq hu_cl ub hub pb rb hne)

end UniformlyConvexMinNorm

end TemporalBanachConvergence

/-! ### 3. Posterior GP Convergence (`thm:ConvergenceThmLdTemporal`) & Lipschitz Flow -/

section PosteriorConvergenceTemporal

variable {d : ℕ} {Ω : Set (TwoPtDomain d)}

/-- Step-`j` flattened scalar observation functionals
`\Phi_b^{(j)} : Fin ((j + 1) * d + 1) → StrongDual ℝ H` on a real Hilbert space `H` with
continuous embedding `ι : H →L[ℝ] C^1(\overline{\Omega})`, combining `DEL(ι ·)(u^{(i)})`
(`i : Fin j`) with temporal normalisation `\Phi_b(ι ·) = (-\nabla_2 (ι ·)(u_b), (ι ·)(u_b))`
(`Appendix.tex` lines 130–137). -/
def obsTemporalAtStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : H →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → TemporalStencil d)
    (hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω)
    (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) (j : ℕ) :
    Fin ((j + 1) * d + 1) → StrongDual ℝ H := fun idx ↦
  match (obsIndexEquiv j d).symm idx with
  | Sum.inl (i, r) =>
      ((EuclideanSpace.proj (𝕜 := ℝ) r).comp
        ((c1DelTemporalCLM (u_seq i.1) (hu_cl i.1).1 (hu_cl i.1).2).comp ι))
  | Sum.inr (Sum.inl r) =>
      ((EuclideanSpace.proj (𝕜 := ℝ) r).comp
        (((-(dualToGrad2Pt2 d)).comp (C1ClosureSpace.evalDerivCLM ⟨ub, hub⟩)).comp ι))
  | Sum.inr (Sum.inr ()) =>
      (C1ClosureSpace.evalValCLM ⟨ub, hub⟩).comp ι

/-- Step-`j` flattened target vector `y^{(j)} = (0, ..., 0, p_b, r_b) ∈ ℝ^{(j + 1) d + 1}`
(`Appendix.tex` line 136). -/
def targetTemporalAtStep (j : ℕ) (pb : FieldVec d) (rb : ℝ) : Fin ((j + 1) * d + 1) → ℝ :=
  targetVec j pb rb

/-- Equivalence between matching all flattened step-`j` functionals `obsTemporalAtStep ... j`
against `targetTemporalAtStep j pb rb` and membership in `affineSubspaceTemporal ... j`. -/
theorem forall_obsTemporalAtStep_eq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : H →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → TemporalStencil d)
    (hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω)
    (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ) (j : ℕ) (L : H) :
    (∀ idx : Fin ((j + 1) * d + 1),
        obsTemporalAtStep ι u_seq hu_cl ub hub j idx L = targetTemporalAtStep j pb rb idx) ↔
      L ∈ affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb j := by
  simp only [mem_affineSubspaceTemporal_iff, c1NormaliseTemporalCLM_apply, Prod.mk.injEq]
  constructor
  · intro hall
    refine ⟨fun i ↦ ?_, ⟨?_, ?_⟩⟩
    · ext r
      simpa [obsTemporalAtStep, targetTemporalAtStep] using
        hall (obsIndexEquiv j d (Sum.inl (i, r)))
    · ext r
      simpa [obsTemporalAtStep, targetTemporalAtStep] using
        hall (obsIndexEquiv j d (Sum.inr (Sum.inl r)))
    · simpa [obsTemporalAtStep, targetTemporalAtStep] using
        hall (obsIndexEquiv j d (Sum.inr (Sum.inr ())))
  · rintro ⟨hdel, hmom, hev⟩ idx
    obtain ⟨s, rfl⟩ := (obsIndexEquiv j d).surjective idx
    rcases s with ⟨i, r⟩ | (r | u)
    · simpa [obsTemporalAtStep, targetTemporalAtStep] using
        congrArg (fun v : FieldVec d ↦ v r) (hdel i)
    · simpa [obsTemporalAtStep, targetTemporalAtStep] using
        congrArg (fun v : FieldVec d ↦ v r) hmom
    · cases u
      simpa [obsTemporalAtStep, targetTemporalAtStep] using hev

/-- Exact identification of `minNormInterpolant` for `obsTemporalAtStep` with
`minNormLagrangianTemporal`. -/
theorem minNormInterpolant_obsTemporalAtStep_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ι : H →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → TemporalStencil d)
    (hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω)
    (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspaceTemporal ι u_seq ub hub pb rb).Nonempty) (j : ℕ) :
    minNormInterpolant (obsTemporalAtStep ι u_seq hu_cl ub hub j)
        (targetTemporalAtStep j pb rb) =
      minNormLagrangianTemporal ι u_seq hu_cl ub hub pb rb hne j := by
  let Φ := obsTemporalAtStep ι u_seq hu_cl ub hub j
  let y := targetTemporalAtStep j pb rb
  have hsub_eq : {u : H | ∀ idx, Φ idx u = y idx} =
      affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb j := by
    ext u; exact forall_obsTemporalAtStep_eq_iff ι u_seq hu_cl ub hub pb rb j u
  have hne_j : {u : H | ∀ idx, Φ idx u = y idx}.Nonempty := by
    rw [hsub_eq]
    exact hne.mono ((affineLimitSubspaceTemporal_eq_iInter ι u_seq hu_cl ub hub pb rb).trans_subset
      (iInter_subset _ j))
  obtain ⟨hinterp, _, hpyth⟩ := minNormInterpolant_spec Φ hne_j
  have hmem_j : minNormInterpolant Φ y ∈ affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb j :=
    (forall_obsTemporalAtStep_eq_iff ι u_seq hu_cl ub hub pb rb j _).mp hinterp
  have hnorm_le : ‖minNormInterpolant Φ y‖ ≤
      ‖minNormLagrangianTemporal ι u_seq hu_cl ub hub pb rb hne j‖ := by
    have hL_obs :
        ∀ idx, Φ idx (minNormLagrangianTemporal ι u_seq hu_cl ub hub pb rb hne j) = y idx :=
      (forall_obsTemporalAtStep_eq_iff ι u_seq hu_cl ub hub pb rb j _).mpr (minNormElem_mem _ _ _ _)
    have hsq := hpyth (minNormLagrangianTemporal ι u_seq hu_cl ub hub pb rb hne j) hL_obs
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖minNormLagrangianTemporal ι u_seq hu_cl ub hub pb rb hne j -
        minNormInterpolant Φ y‖])
  exact eq_minNormElem_of_norm_le
    (hne.mono ((affineLimitSubspaceTemporal_eq_iInter ι u_seq hu_cl ub hub pb rb).trans_subset
      (iInter_subset _ j)))
    (isClosed_affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb j)
    (convex_affineSubspaceTemporal ι u_seq hu_cl ub hub pb rb j)
    hmem_j hnorm_le

/-- Conditional expectation identity for a canonical Gaussian process `ξ` over `H` conditioned on
the step-`j` temporal observations `obsTemporalAtStep ... j`. -/
theorem condExp_obsTemporalAtStep_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ι : H →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → TemporalStencil d)
    (hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω)
    (ub : TwoPtDomain d) (hub : ub ∈ closure Ω) (j : ℕ)
    {Ω_prob : Type*} {mΩ : MeasurableSpace Ω_prob} {P : Measure Ω_prob}
    {ξ : StrongDual ℝ H → Ω_prob → ℝ} (hξ : IsCanonicalGaussianProcess H P ξ)
    (ψ : StrongDual ℝ H) (hψ_meas : Measurable (ξ ψ))
    (hΦ_meas : ∀ idx, Measurable (ξ (obsTemporalAtStep ι u_seq hu_cl ub hub j idx))) :
    let Φ := obsTemporalAtStep ι u_seq hu_cl ub hub j
    (∀ᵐ ω ∂P, {u : H | ∀ idx, Φ idx u = ξ (Φ idx) ω}.Nonempty) ∧
      (P[ξ ψ | MeasurableSpace.comap (fun ω idx ↦ ξ (Φ idx) ω) inferInstance] =ᵐ[P]
        fun ω ↦ ψ (minNormInterpolant Φ (fun idx ↦ ξ (Φ idx) ω))) :=
  condExp_eval_eq_apply_minNormInterpolant hξ (obsTemporalAtStep ι u_seq hu_cl ub hub j) ψ
    hψ_meas hΦ_meas

/-- **Theorem `thm:ConvergenceThmLdTemporal` (`Appendix.tex`, lines 108–144)**:
for an open bounded domain `Ω ⊆ ℝ^d × ℝ^d`, temporal observations `u_seq` with projections in
`Ω` solving `DEL(L_d^{ref})(u^{(j)}) = 0`, normalisation point `u_b ∈ Ω` with
`\Phi_b(L_d^{ref}) = (-\nabla_2 L_d^{ref}(u_b), L_d^{ref}(u_b)) = (p_b, r_b)`, and a canonical
Gaussian process `ξ ~ \mathcal{N}(0, \mathcal{K})` over an RKHS `H` embedded via
`ι : H →L[ℝ] C^1(\overline{\Omega})`, the posterior/conditional means `L_{d,(j)}` converge
strongly in `‖·‖_H` and in `‖·‖_{C^1(\overline{\Omega})}` to the unique minimum-norm Lagrangian
`L_{d,(\infty)} ∈ H` consistent with `\Phi_b` and `DEL = 0` on `closure (range u_seq)`. -/
theorem convergenceThmLdTemporal {Ω : Set (TwoPtDomain d)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : H →L[ℝ] C1ClosureSpace Ω)
    {u_seq : ℕ → TemporalStencil d}
    (hu_mem : ∀ j, prMinusTemp (u_seq j) ∈ Ω ∧ prPlusTemp (u_seq j) ∈ Ω)
    {L_ref : C1ClosureSpace Ω}
    (hdel_ref : ∀ j, delTemporal (extendZeroOnClosure Ω L_ref.val) (u_seq j) = 0)
    {ub : TwoPtDomain d} (hub : ub ∈ Ω) (pb : FieldVec d) (rb : ℝ)
    {L_ref_H : H} (hL_ref_eq : ι L_ref_H = L_ref)
    (hnorm_ref : c1NormaliseTemporalCLM ub (subset_closure hub) L_ref = (pb, rb))
    {Ω_prob : Type*} {mΩ : MeasurableSpace Ω_prob} {P : Measure Ω_prob}
    {ξ : StrongDual ℝ H → Ω_prob → ℝ} (hξ : IsCanonicalGaussianProcess H P ξ)
    (hξ_meas : ∀ φ : StrongDual ℝ H, Measurable (ξ φ)) :
    let _ : CompleteSpace (C1ClosureSpace Ω) := C1ClosureSpace.completeSpace_of_isOpen hΩ_open
    let hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω :=
      fun j ↦ ⟨subset_closure (hu_mem j).1, subset_closure (hu_mem j).2⟩
    let L_j : ℕ → H := fun j ↦
      minNormInterpolant (obsTemporalAtStep ι u_seq hu_cl ub (subset_closure hub) j)
        (targetTemporalAtStep j pb rb)
    IsCompact (closure Ω) ∧
      (∀ (j : ℕ) (ψ : StrongDual ℝ H),
        let Φ := obsTemporalAtStep ι u_seq hu_cl ub (subset_closure hub) j
        (∀ᵐ ω ∂P, {u : H | ∀ idx, Φ idx u = ξ (Φ idx) ω}.Nonempty) ∧
          (P[ξ ψ | MeasurableSpace.comap (fun ω idx ↦ ξ (Φ idx) ω) inferInstance] =ᵐ[P]
            fun ω ↦ ψ (minNormInterpolant Φ (fun idx ↦ ξ (Φ idx) ω)))) ∧
      ∃ L_inf : H,
        Tendsto L_j atTop (𝓝 L_inf) ∧
        Tendsto (fun j ↦ ι (L_j j)) atTop (𝓝 (ι L_inf)) ∧
        c1NormaliseTemporalCLM ub (subset_closure hub) (ι L_inf) = (pb, rb) ∧
        (∀ u ∈ closure (Set.range u_seq),
          ∃ (h_minus : prMinusTemp u ∈ closure Ω) (h_plus : prPlusTemp u ∈ closure Ω),
            c1DelTemporalCLM u h_minus h_plus (ι L_inf) = 0) ∧
        (∀ L : H,
          (∀ u ∈ closure (Set.range u_seq),
            ∃ (h_minus : prMinusTemp u ∈ closure Ω) (h_plus : prPlusTemp u ∈ closure Ω),
              c1DelTemporalCLM u h_minus h_plus (ι L) = 0) →
          c1NormaliseTemporalCLM ub (subset_closure hub) (ι L) = (pb, rb) →
          ‖L_inf‖ ≤ ‖L‖) ∧
        (∀ L : H,
          (∀ u ∈ closure (Set.range u_seq),
            ∃ (h_minus : prMinusTemp u ∈ closure Ω) (h_plus : prPlusTemp u ∈ closure Ω),
              c1DelTemporalCLM u h_minus h_plus (ι L) = 0) →
          c1NormaliseTemporalCLM ub (subset_closure hub) (ι L) = (pb, rb) →
          ‖L‖ ≤ ‖L_inf‖ →
          L = L_inf) := by
  have : CompleteSpace (C1ClosureSpace Ω) := C1ClosureSpace.completeSpace_of_isOpen hΩ_open
  let hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω :=
    fun j ↦ ⟨subset_closure (hu_mem j).1, subset_closure (hu_mem j).2⟩
  have hdel_c1 : ∀ j,
      c1DelTemporalCLM (u_seq j) (hu_cl j).1 (hu_cl j).2 L_ref = 0 := fun j ↦ by
    rw [c1DelTemporalCLM_eq_delTemporal (u_seq j) (hu_mem j).1 (hu_mem j).2 L_ref]
    exact hdel_ref j
  have hne : (affineLimitSubspaceTemporal ι u_seq ub (subset_closure hub) pb rb).Nonempty := by
    refine ⟨L_ref_H, ?_, ?_⟩
    · rw [hL_ref_eq]
      exact closure_range_subset_admissibleStencilsTemporal hu_cl hdel_c1
    · rwa [hL_ref_eq]
  let L_inf := limitMinNormLagrangianTemporal ι u_seq ub (subset_closure hub) pb rb hne
  have hL_j_eq : (fun j ↦
      minNormInterpolant (obsTemporalAtStep ι u_seq hu_cl ub (subset_closure hub) j)
        (targetTemporalAtStep j pb rb)) =
      fun j ↦ minNormLagrangianTemporal ι u_seq hu_cl ub (subset_closure hub) pb rb hne j :=
    funext fun j ↦
      minNormInterpolant_obsTemporalAtStep_eq ι u_seq hu_cl ub (subset_closure hub) pb rb hne j
  obtain ⟨hinf_del, hinf_norm⟩ := minNormElem_mem
    (affineLimitSubspaceTemporal ι u_seq ub (subset_closure hub) pb rb) hne
    (isClosed_affineLimitSubspaceTemporal ι u_seq ub (subset_closure hub) pb rb)
    (convex_affineLimitSubspaceTemporal ι u_seq ub (subset_closure hub) pb rb)
  refine ⟨hΩ_bdd.isCompact_closure,
    fun j ψ ↦ condExp_obsTemporalAtStep_eq ι u_seq hu_cl ub (subset_closure hub) j hξ ψ
      (hξ_meas ψ) (fun idx ↦ hξ_meas _),
    L_inf, ?_, ?_, hinf_norm, hinf_del,
    fun L hL_del hL_norm ↦ norm_minNormElem_le hne _ _ ⟨hL_del, hL_norm⟩,
    fun L hL_del hL_norm hL_le ↦ eq_minNormElem_of_norm_le hne _ _ ⟨hL_del, hL_norm⟩ hL_le⟩
  · rw [hL_j_eq]
    exact tendsto_minNormLagrangianTemporal ι u_seq hu_cl ub (subset_closure hub) pb rb hne
  · rw [hL_j_eq]
    exact tendsto_map_minNormLagrangianTemporal ι u_seq hu_cl ub (subset_closure hub) pb rb hne

/-- **Temporal projection-coverage consequence (`Appendix.tex`, lines 125–126)**:
when `Ω ⊆ pr₋(closure (range u_seq))` and `Ω ⊆ pr₊(closure (range u_seq))`, every pair `p ∈ Ω`
appears in both `pr₋` and `pr₊` of admissible stencils in `closure (range u_seq)` solving
`DEL(L)(u) = 0`. -/
theorem delTemporal_eq_zero_on_domain_of_dense_proj {u_seq : ℕ → TemporalStencil d}
    {L : C1ClosureSpace Ω}
    (hdel : ∀ u ∈ closure (Set.range u_seq),
      ∃ (h_minus : prMinusTemp u ∈ closure Ω) (h_plus : prPlusTemp u ∈ closure Ω),
        c1DelTemporalCLM u h_minus h_plus L = 0)
    (hcov_minus : Ω ⊆ prMinusTemp '' closure (Set.range u_seq))
    (hcov_plus : Ω ⊆ prPlusTemp '' closure (Set.range u_seq))
    {p : TwoPtDomain d} (hp : p ∈ Ω) :
    (∃ u ∈ closure (Set.range u_seq), prMinusTemp u = p ∧
      ∃ (h_minus : prMinusTemp u ∈ closure Ω) (h_plus : prPlusTemp u ∈ closure Ω),
        c1DelTemporalCLM u h_minus h_plus L = 0) ∧
    (∃ u ∈ closure (Set.range u_seq), prPlusTemp u = p ∧
      ∃ (h_minus : prMinusTemp u ∈ closure Ω) (h_plus : prPlusTemp u ∈ closure Ω),
        c1DelTemporalCLM u h_minus h_plus L = 0) := by
  obtain ⟨u1, hu1, rfl⟩ := hcov_minus hp
  obtain ⟨u2, hu2, hp2⟩ := hcov_plus hp
  exact ⟨⟨u1, hu1, rfl, hdel u1 hu1⟩, ⟨u2, hu2, hp2, hdel u2 hu2⟩⟩

/-! ### 4. Lipschitz Discrete Flow Map Deduction (`Appendix.tex`, lines 151–156) -/

/-- Three-point temporal stencil `(x₀, x₁, g(x₀, x₁))` generated by a discrete flow map
`g : TwoPtDomain d → FieldVec d` (`Appendix.tex` line 154). -/
def flowTemporalStencil (g : TwoPtDomain d → FieldVec d) (p : TwoPtDomain d) :
    TemporalStencil d :=
  ![p.1, p.2, g p]

@[simp, grind =] theorem prMinusTemp_flowTemporalStencil (g : TwoPtDomain d → FieldVec d)
    (p : TwoPtDomain d) : prMinusTemp (flowTemporalStencil g p) = p := by rfl

@[simp, grind =] theorem prPlusTemp_flowTemporalStencil (g : TwoPtDomain d → FieldVec d)
    (p : TwoPtDomain d) : prPlusTemp (flowTemporalStencil g p) = (p.2, g p) := by rfl

@[fun_prop] theorem continuous_flowTemporalStencil {g : TwoPtDomain d → FieldVec d}
    (hg : Continuous g) : Continuous (flowTemporalStencil g) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd
  · exact hg

/-- For any continuous flow map `g : TwoPtDomain d → FieldVec d` and dense sequence `w : ℕ → Ω`,
the closure of `{flowTemporalStencil g (w j).1 | j : ℕ}` coincides with
`{flowTemporalStencil g p | p ∈ closure Ω}` (`Appendix.tex` lines 152–156). -/
theorem closure_range_flowTemporalStencil {g : TwoPtDomain d → FieldVec d} (hg : Continuous g)
    {w : ℕ → Ω} (hw_dense : DenseRange w) :
    closure (Set.range fun j ↦ flowTemporalStencil g (w j).1) =
      {flowTemporalStencil g p | p ∈ closure Ω} := by
  let u_seq : ℕ → TemporalStencil d := fun j ↦ flowTemporalStencil g (w j).1
  have hbase_cl : closure (Set.range fun j ↦ (w j).1) = closure Ω := by
    apply subset_antisymm
    · refine isClosed_closure.closure_subset_iff.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact subset_closure (w j).2
    · refine isClosed_closure.closure_subset_iff.mpr ?_
      intro p hp
      have hp_univ : (⟨p, hp⟩ : Ω) ∈ closure (Set.range w) := by
        rw [hw_dense.closure_range]; trivial
      have himg := image_closure_subset_closure_image continuous_subtype_val ⟨⟨p, hp⟩, hp_univ, rfl⟩
      rw [← Set.range_comp] at himg
      exact himg
  apply subset_antisymm
  · let G : Set (TemporalStencil d) :=
      (prMinusTemp ⁻¹' closure Ω) ∩ {s : TemporalStencil d | s 2 = g (prMinusTemp s)}
    have hG_closed : IsClosed G :=
      (isClosed_closure.preimage continuous_prMinusTemp).inter
        (isClosed_eq (continuous_apply 2) (hg.comp continuous_prMinusTemp))
    have hsub : closure (Set.range u_seq) ⊆ G := by
      refine hG_closed.closure_subset_iff.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨subset_closure (w j).2, rfl⟩
    intro s hs
    obtain ⟨hs_cl, hs2⟩ := hsub hs
    refine ⟨prMinusTemp s, hs_cl, ?_⟩
    refine funext fun i ↦ ?_
    fin_cases i
    · rfl
    · rfl
    · exact hs2.symm
  · rintro _ ⟨p, hp, rfl⟩
    rw [← hbase_cl] at hp
    have himg := image_closure_subset_closure_image (continuous_flowTemporalStencil hg)
      ⟨p, hp, rfl⟩
    rw [← Set.range_comp] at himg
    exact himg

/-- For any continuous flow map `g` and dense sequence `w : ℕ → Ω`, `Ω` is covered by the backward
projection `pr₋(closure (range (flowTemporalStencil g (w ·).1)))`. -/
theorem subset_prMinusTemp_closure_range_flowTemporalStencil {g : TwoPtDomain d → FieldVec d}
    (hg : Continuous g) {w : ℕ → Ω} (hw_dense : DenseRange w) :
    Ω ⊆ prMinusTemp '' closure (Set.range fun j ↦ flowTemporalStencil g (w j).1) := by
  intro p hp
  rw [closure_range_flowTemporalStencil hg hw_dense]
  exact ⟨flowTemporalStencil g p, ⟨p, subset_closure hp, rfl⟩, rfl⟩

/-- **Lipschitz discrete flow map deduction (`Appendix.tex`, lines 151–156)**:
for a globally Lipschitz continuous discrete flow map `g : TwoPtDomain d → FieldVec d` and dense
sequence `w : ℕ → Ω`, `u_seq j := flowTemporalStencil g (w j).1` satisfies
`closure (range u_seq) = {flowTemporalStencil g p | p ∈ closure Ω}`,
`Ω ⊆ pr₋(closure (range u_seq))`, and the limit Lagrangian `L_{d,(\infty)}` solves
`DEL(ι L_{d,(\infty)})(x₀, x₁, g(x₀, x₁)) = 0` for all `(x₀, x₁) ∈ closure Ω`. -/
theorem convergenceThmLdTemporal_of_lipschitz_flow {Ω : Set (TwoPtDomain d)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : H →L[ℝ] C1ClosureSpace Ω)
    {K : NNReal} {g : TwoPtDomain d → FieldVec d} (hLip : LipschitzWith K g)
    {w : ℕ → Ω} (hw_dense : DenseRange w)
    (hplus_mem : ∀ j, ((w j).1.2, g (w j).1) ∈ Ω)
    {L_ref : C1ClosureSpace Ω}
    (hdel_ref : ∀ j,
      delTemporal (extendZeroOnClosure Ω L_ref.val) (flowTemporalStencil g (w j).1) = 0)
    {ub : TwoPtDomain d} (hub : ub ∈ Ω) (pb : FieldVec d) (rb : ℝ)
    {L_ref_H : H} (hL_ref_eq : ι L_ref_H = L_ref)
    (hnorm_ref : c1NormaliseTemporalCLM ub (subset_closure hub) L_ref = (pb, rb))
    {Ω_prob : Type*} {mΩ : MeasurableSpace Ω_prob} {P : Measure Ω_prob}
    {ξ : StrongDual ℝ H → Ω_prob → ℝ} (hξ : IsCanonicalGaussianProcess H P ξ)
    (hξ_meas : ∀ φ : StrongDual ℝ H, Measurable (ξ φ)) :
    let u_seq : ℕ → TemporalStencil d := fun j ↦ flowTemporalStencil g (w j).1
    let _ : CompleteSpace (C1ClosureSpace Ω) := C1ClosureSpace.completeSpace_of_isOpen hΩ_open
    let hu_cl : ∀ j, prMinusTemp (u_seq j) ∈ closure Ω ∧ prPlusTemp (u_seq j) ∈ closure Ω :=
      fun j ↦ ⟨by simpa [u_seq] using subset_closure (w j).2,
        by simpa [u_seq] using subset_closure (hplus_mem j)⟩
    let L_j : ℕ → H := fun j ↦
      minNormInterpolant (obsTemporalAtStep ι u_seq hu_cl ub (subset_closure hub) j)
        (targetTemporalAtStep j pb rb)
    closure (Set.range u_seq) = {flowTemporalStencil g p | p ∈ closure Ω} ∧
      Ω ⊆ prMinusTemp '' closure (Set.range u_seq) ∧
      ∃ L_inf : H,
        Tendsto L_j atTop (𝓝 L_inf) ∧
        Tendsto (fun j ↦ ι (L_j j)) atTop (𝓝 (ι L_inf)) ∧
        c1NormaliseTemporalCLM ub (subset_closure hub) (ι L_inf) = (pb, rb) ∧
        (∀ p ∈ closure Ω,
          ∃ (h_minus : prMinusTemp (flowTemporalStencil g p) ∈ closure Ω)
            (h_plus : prPlusTemp (flowTemporalStencil g p) ∈ closure Ω),
            c1DelTemporalCLM (flowTemporalStencil g p) h_minus h_plus (ι L_inf) = 0) := by
  let u_seq : ℕ → TemporalStencil d := fun j ↦ flowTemporalStencil g (w j).1
  have hu_mem : ∀ j, prMinusTemp (u_seq j) ∈ Ω ∧ prPlusTemp (u_seq j) ∈ Ω := fun j ↦ by
    simp only [u_seq, prMinusTemp_flowTemporalStencil, prPlusTemp_flowTemporalStencil]
    exact ⟨(w j).2, hplus_mem j⟩
  have hcl_eq := closure_range_flowTemporalStencil hLip.continuous hw_dense
  have hcov := subset_prMinusTemp_closure_range_flowTemporalStencil hLip.continuous hw_dense
  obtain ⟨_, _, L_inf, hconv_H, hconv_C1, hinf_norm, hinf_del, _, _⟩ :=
    convergenceThmLdTemporal hΩ_open hΩ_bdd ι hu_mem hdel_ref hub pb rb hL_ref_eq hnorm_ref hξ
      hξ_meas
  refine ⟨hcl_eq, hcov, L_inf, hconv_H, hconv_C1, hinf_norm, fun p hp ↦ ?_⟩
  apply hinf_del
  rw [hcl_eq]
  exact ⟨p, hp, rfl⟩

end PosteriorConvergenceTemporal

/-! ### 5. Concrete Joint Non-Vacuity Witness on a 1D Quadratic Temporal RKHS -/

section ConcreteTemporalRKHSWitness

/-- Three-dimensional feature space `ℝ³` for the 1D quadratic temporal RKHS on
`quadBallTemp = Metric.ball 0 2 ⊆ TwoPtDomain 1`: features `(1, u⁺ - u, ½(u⁺ - u)²)`. -/
abbrev QuadFeatureTemp : Type := EuclideanSpace ℝ (Fin 3)

/-- Open bounded domain `Ω = Metric.ball 0 2 ⊆ TwoPtDomain 1` for the `d = 1` temporal witness. -/
abbrev quadBallTemp : Set (TwoPtDomain 1) := Metric.ball 0 2

/-- Feature map `φ(u, u⁺) = (1, u⁺ - u, ½(u⁺ - u)²) ∈ ℝ³` on `TwoPtDomain 1`. -/
def quadTempFeatureMap (p : TwoPtDomain 1) : QuadFeatureTemp :=
  WithLp.toLp 2 ![1, p.2 0 - p.1 0, (1 / 2 : ℝ) * (p.2 0 - p.1 0) ^ 2]

/-- Concrete real Hilbert space `QuadRKHSTemp` of quadratic temporal Lagrangians on
`quadBallTemp`. -/
abbrev QuadRKHSTemp : Type := QuadFeatureTemp

/-- Continuous linear function evaluation `QuadRKHSTemp →L[ℝ] (quadBallTemp → ℝ)`. -/
def quadTempRKHSCoeCLM : QuadRKHSTemp →L[ℝ] quadBallTemp → ℝ :=
  ContinuousLinearMap.pi fun x : quadBallTemp ↦ (toDual ℝ QuadFeatureTemp (quadTempFeatureMap x.1))

private lemma quadTempFeatureMap_span_top :
    Submodule.span ℝ (Set.range fun x : quadBallTemp ↦ quadTempFeatureMap x.1) = ⊤ := by
  rw [eq_top_iff]; intro w _
  let mkPt (a b : ℝ) : TwoPtDomain 1 := (WithLp.toLp 2 ![a], WithLp.toLp 2 ![b])
  have hmem_ball {a b : ℝ} (ha : |a| < 2) (hb : |b| < 2) : mkPt a b ∈ quadBallTemp := by
    rw [Metric.mem_ball, dist_zero_right]
    have hn (t : ℝ) : ‖(WithLp.toLp 2 ![t] : FieldVec 1)‖ = |t| := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]
    simp only [mkPt, Prod.norm_def, hn, max_lt_iff]; exact ⟨ha, hb⟩
  let x0 : quadBallTemp := ⟨mkPt 0 0, hmem_ball (by norm_num) (by norm_num)⟩
  let x1 : quadBallTemp := ⟨mkPt 0 1, hmem_ball (by norm_num) (by norm_num)⟩
  let x2 : quadBallTemp := ⟨mkPt 0 (-1), hmem_ball (by norm_num) (by norm_num)⟩
  have hmem (x : quadBallTemp) : quadTempFeatureMap x.1 ∈
      Submodule.span ℝ (Set.range fun y : quadBallTemp ↦ quadTempFeatureMap y.1) :=
    Submodule.subset_span ⟨x, rfl⟩
  have hw_eq : w = w 0 • quadTempFeatureMap x0.1 +
      ((1 / 2 : ℝ) * w 1 + w 2) • (quadTempFeatureMap x1.1 - quadTempFeatureMap x0.1) +
      (-(1 / 2 : ℝ) * w 1 + w 2) • (quadTempFeatureMap x2.1 - quadTempFeatureMap x0.1) := by
    ext i; fin_cases i <;> simp [quadTempFeatureMap, x0, x1, x2, mkPt] <;> ring
  rw [hw_eq]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (hmem x0))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem x1) (hmem x0))))
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem x2) (hmem x0)))

/-- Genuine scalar RKHS instance `[RKHS ℝ QuadRKHSTemp quadBallTemp ℝ]`. -/
instance instRKHSQuadRKHSTemp : RKHS ℝ QuadRKHSTemp quadBallTemp ℝ where
  coeCLM := quadTempRKHSCoeCLM
  coeCLM_injective := fun w₁ w₂ h ↦ by
    have horth : w₁ - w₂ ∈ (Submodule.span ℝ
        (Set.range fun x : quadBallTemp ↦ quadTempFeatureMap x.1))ᗮ := by
      rw [Submodule.mem_orthogonal]
      refine fun v hv ↦ Submodule.span_induction (fun u hu ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun c _ _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hv
      rcases hu with ⟨x, rfl⟩
      have hx : ⟪quadTempFeatureMap x.1, w₁⟫_ℝ = ⟪quadTempFeatureMap x.1, w₂⟫_ℝ := congrFun h x
      rw [inner_sub_right, hx, sub_self]
    rw [quadTempFeatureMap_span_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact sub_eq_zero.mp horth

/-- Each basis polynomial `p ↦ quadTempFeatureMap p i` is globally `C^1`. -/
theorem contDiff_quadTempBasis (i : Fin 3) :
    ContDiff ℝ 1 (fun p : TwoPtDomain 1 ↦ quadTempFeatureMap p i) := by
  let pr0 : StrongDual ℝ (FieldVec 1) := EuclideanSpace.proj (0 : Fin 1)
  have hc1 : ContDiff ℝ 1 (fun p : TwoPtDomain 1 ↦ p.1 0) := pr0.contDiff.comp contDiff_fst
  have hc2 : ContDiff ℝ 1 (fun p : TwoPtDomain 1 ↦ p.2 0) := pr0.contDiff.comp contDiff_snd
  fin_cases i
  · exact contDiff_const
  · exact hc2.sub hc1
  · exact contDiff_const.mul ((hc2.sub hc1).pow 2)

/-- Each basis polynomial `p ↦ quadTempFeatureMap p i` in `C1ClosureSpace quadBallTemp`. -/
def quadTempBasisC1 (i : Fin 3) : C1ClosureSpace quadBallTemp :=
  C1ClosureSpace.ofContDiff isOpen_ball
    ((isCompact_closedBall (0 : TwoPtDomain 1) 2).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall)
    (fun p ↦ quadTempFeatureMap p i) (contDiff_quadTempBasis i)

/-- Continuous linear embedding `ι : QuadRKHSTemp →L[ℝ] C1ClosureSpace quadBallTemp`. -/
def quadTempRKHSToC1CLM : QuadRKHSTemp →L[ℝ] C1ClosureSpace quadBallTemp :=
  ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (quadTempBasisC1 i)

private lemma quadTempBasisC1_deriv_eval (i : Fin 3) (a b : ℝ)
    (hx : (WithLp.toLp 2 ![a], WithLp.toLp 2 ![b]) ∈ closure quadBallTemp)
    (da db : ℝ) :
    (quadTempBasisC1 i).deriv ⟨(WithLp.toLp 2 ![a], WithLp.toLp 2 ![b]), hx⟩
      (WithLp.toLp 2 ![da], WithLp.toLp 2 ![db]) =
      ![0, db - da, (b - a) * (db - da)] i := by
  let v1 (t : ℝ) : FieldVec 1 := WithLp.toLp 2 ![t]
  let pr0 : StrongDual ℝ (FieldVec 1) := EuclideanSpace.proj (0 : Fin 1)
  let φ21 : StrongDual ℝ (TwoPtDomain 1) :=
    pr0.comp (ContinuousLinearMap.snd ℝ (FieldVec 1) (FieldVec 1)) -
      pr0.comp (ContinuousLinearMap.fst ℝ (FieldVec 1) (FieldVec 1))
  rw [quadTempBasisC1, C1ClosureSpace.ofContDiff_deriv_apply]
  dsimp only; fin_cases i
  · have heq : (fun p : TwoPtDomain 1 ↦ quadTempFeatureMap p ⟨0, by omega⟩) = fun _ ↦ 1 :=
      funext fun p ↦ by simp [quadTempFeatureMap]
    rw [heq, (hasFDerivAt_const (1 : ℝ) (v1 a, v1 b)).fderiv]; rfl
  · have heq : (fun p : TwoPtDomain 1 ↦ quadTempFeatureMap p ⟨1, by omega⟩) = ⇑φ21 :=
      funext fun p ↦ by simp [quadTempFeatureMap, φ21, pr0]
    rw [heq, φ21.hasFDerivAt.fderiv]; simp [φ21, pr0]
  · have heq : (fun p : TwoPtDomain 1 ↦ quadTempFeatureMap p ⟨2, by omega⟩) =
        fun p ↦ (1 / 2 : ℝ) * (φ21 p * φ21 p) :=
      funext fun p ↦ by simp [quadTempFeatureMap, φ21, pr0, sq]
    rw [heq, ((φ21.hasFDerivAt.fun_mul φ21.hasFDerivAt).const_mul (1 / 2 : ℝ)).fderiv]
    have hv : ((1 / 2 : ℝ) • (φ21 (v1 a, v1 b) • φ21 + φ21 (v1 a, v1 b) • φ21))
        (v1 da, v1 db) = 2⁻¹ * ((b - a) * (db - da)) + 2⁻¹ * ((b - a) * (db - da)) := by
      simp [φ21, pr0, v1]
    rw [hv]; change _ = (b - a) * (db - da); ring

/-- **Concrete joint non-vacuity witness for `convergenceThmLdTemporal`**:
on `QuadRKHSTemp` over `quadBallTemp ⊆ TwoPtDomain 1` (`d = 1`), the quadratic kinetic
Lagrangian `L_ref = (0, 0, 1)` (`L_d(u, u⁺) = ½(u⁺ - u)²`), temporal observation sequence
`u_seq _ = (-1, 0, 1)` (solving `u⁻ - 2u + u⁺ = 0`), normalisation point `u_b = (0, 1) ∈
quadBallTemp`, `(p_b, r_b) = (-1, 1/2)`, and canonical Gaussian process `canonicalGPLaw
QuadRKHSTemp` jointly satisfy every hypothesis of `convergenceThmLdTemporal`, and the limiting
minimum-norm Lagrangian `L_inf` is nonzero (`L_inf ≠ 0`). -/
theorem temporalConvergence_quadRKHS_witness :
    let v1 : ℝ → FieldVec 1 := fun t ↦ WithLp.toLp 2 ![t]
    let u_seq : ℕ → TemporalStencil 1 := fun _ ↦ ![v1 (-1), v1 0, v1 1]
    let ub : TwoPtDomain 1 := (v1 0, v1 1)
    let pb : FieldVec 1 := v1 (-1)
    let rb : ℝ := 1 / 2
    let L_ref_H : QuadRKHSTemp := WithLp.toLp 2 ![0, 0, 1]
    (∀ j, prMinusTemp (u_seq j) ∈ quadBallTemp ∧ prPlusTemp (u_seq j) ∈ quadBallTemp) ∧
      ∃ (hub : ub ∈ quadBallTemp),
        (∀ j,
          delTemporal (extendZeroOnClosure quadBallTemp (quadTempRKHSToC1CLM L_ref_H).val)
            (u_seq j) = 0) ∧
        c1NormaliseTemporalCLM ub (subset_closure hub) (quadTempRKHSToC1CLM L_ref_H) = (pb, rb) ∧
        IsCanonicalGaussianProcess QuadRKHSTemp (canonicalGPLaw QuadRKHSTemp) (fun Φ ω ↦ ω Φ) ∧
        (∀ φ : StrongDual ℝ QuadRKHSTemp,
          Measurable (fun ω : StrongDual ℝ QuadRKHSTemp → ℝ ↦ ω φ)) ∧
        ∃ L_inf : QuadRKHSTemp,
          L_inf ≠ 0 ∧
          c1NormaliseTemporalCLM ub (subset_closure hub) (quadTempRKHSToC1CLM L_inf) = (pb, rb) ∧
          (∀ u ∈ closure (Set.range u_seq),
            ∃ (h_minus : prMinusTemp u ∈ closure quadBallTemp)
              (h_plus : prPlusTemp u ∈ closure quadBallTemp),
              c1DelTemporalCLM u h_minus h_plus (quadTempRKHSToC1CLM L_inf) = 0) := by
  let v1 : ℝ → FieldVec 1 := fun t ↦ WithLp.toLp 2 ![t]
  have hv_norm (t : ℝ) : ‖v1 t‖ = |t| := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [v1, Real.sqrt_sq_eq_abs]
  have hball_mem {a b : ℝ} (ha : |a| < 2) (hb : |b| < 2) : (v1 a, v1 b) ∈ quadBallTemp := by
    rw [Metric.mem_ball, dist_zero_right]
    simp only [Prod.norm_def, hv_norm, max_lt_iff]; exact ⟨ha, hb⟩
  let s1 : TemporalStencil 1 := ![v1 (-1), v1 0, v1 1]
  let u_seq : ℕ → TemporalStencil 1 := fun _ ↦ s1
  let ub : TwoPtDomain 1 := (v1 0, v1 1)
  let pb : FieldVec 1 := v1 (-1)
  let rb : ℝ := 1 / 2
  let L_ref_H : QuadRKHSTemp := WithLp.toLp 2 ![0, 0, 1]
  have hm1 : |(-1 : ℝ)| < 2 := by norm_num
  have h0 : |(0 : ℝ)| < 2 := by norm_num
  have h1 : |(1 : ℝ)| < 2 := by norm_num
  have hu_mem : ∀ j, prMinusTemp (u_seq j) ∈ quadBallTemp ∧ prPlusTemp (u_seq j) ∈ quadBallTemp :=
    fun _ ↦
      ⟨by simpa [u_seq, s1, prMinusTemp_def] using hball_mem hm1 h0,
       by simpa [u_seq, s1, prPlusTemp_def] using hball_mem h0 h1⟩
  have hub : ub ∈ quadBallTemp := hball_mem h0 h1
  have hdual1 (φ : StrongDual ℝ (TwoPtDomain 1)) (i : Fin 1) :
      dualToGrad2Pt1 1 φ i = φ (v1 1, 0) := by
    fin_cases i
    simpa [v1, PiLp.inner_apply] using inner_dualToGrad2Pt1 φ (v1 1)
  have hdual2 (φ : StrongDual ℝ (TwoPtDomain 1)) (i : Fin 1) :
      dualToGrad2Pt2 1 φ i = φ (0, v1 1) := by
    fin_cases i
    simpa [v1, PiLp.inner_apply] using inner_dualToGrad2Pt2 φ (v1 1)
  have hv0 : (0 : FieldVec 1) = v1 0 := by ext j; fin_cases j; simp [v1]
  have h_del_c1 : c1DelTemporalCLM s1 (subset_closure (hu_mem 0).1)
      (subset_closure (hu_mem 0).2) (quadTempRKHSToC1CLM L_ref_H) = 0 := by
    ext i; fin_cases i
    rw [c1DelTemporalCLM_apply]
    simp only [PiLp.add_apply, hv0]
    rw [hdual2, hdual1, ← C1ClosureSpace.evalDerivCLM_apply, ← C1ClosureSpace.evalDerivCLM_apply,
      quadTempRKHSToC1CLM, sum_apply, map_sum, map_sum]
    simp only [Fin.sum_univ_three, ContinuousLinearMap.smulRight_apply, map_smul,
      EuclideanSpace.coe_proj, C1ClosureSpace.evalDerivCLM_apply, prMinusTemp_def, prPlusTemp_def,
      s1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hv0]
    simp only [add_apply, smul_apply, smul_eq_mul, v1, quadTempBasisC1_deriv_eval]
    simp [L_ref_H]
  have hdel_ref : ∀ j,
      delTemporal (extendZeroOnClosure quadBallTemp (quadTempRKHSToC1CLM L_ref_H).val)
        (u_seq j) = 0 := fun j ↦ by
    rw [← c1DelTemporalCLM_eq_delTemporal (u_seq j) (hu_mem j).1 (hu_mem j).2]
    exact h_del_c1
  have hnorm_ref :
      c1NormaliseTemporalCLM ub (subset_closure hub) (quadTempRKHSToC1CLM L_ref_H) = (pb, rb) := by
    refine Prod.ext (PiLp.ext fun i ↦ ?_) ?_
    · fin_cases i
      rw [c1NormaliseTemporalCLM_apply]
      simp only [PiLp.neg_apply]
      rw [hdual2, ← C1ClosureSpace.evalDerivCLM_apply, quadTempRKHSToC1CLM, sum_apply, map_sum]
      simp only [Fin.sum_univ_three, ContinuousLinearMap.smulRight_apply, map_smul,
        EuclideanSpace.coe_proj, C1ClosureSpace.evalDerivCLM_apply, ub]
      rw [hv0]
      simp only [add_apply, smul_apply, smul_eq_mul, v1, quadTempBasisC1_deriv_eval]
      simp [L_ref_H, pb, v1]
    · rw [c1NormaliseTemporalCLM_apply, ← C1ClosureSpace.evalValCLM_apply,
        quadTempRKHSToC1CLM, sum_apply, map_sum]
      simp only [Fin.sum_univ_three, ContinuousLinearMap.smulRight_apply, map_smul,
        EuclideanSpace.coe_proj, C1ClosureSpace.evalValCLM_apply, quadTempBasisC1,
        C1ClosureSpace.ofContDiff_val_apply, quadTempFeatureMap, ub, v1]
      simp [L_ref_H, rb]
  obtain ⟨_, _, L_inf, _, _, hinf_norm, hinf_del, _, _⟩ :=
    convergenceThmLdTemporal isOpen_ball Metric.isBounded_ball quadTempRKHSToC1CLM hu_mem hdel_ref
      hub pb rb rfl hnorm_ref (isCanonicalGaussianProcess_canonicalGPLaw QuadRKHSTemp)
      (fun φ ↦ measurable_pi_apply φ)
  have hL_inf_ne : L_inf ≠ 0 := by
    intro h0
    have hev := congrArg Prod.snd hinf_norm
    rw [h0, map_zero, c1NormaliseTemporalCLM_apply] at hev
    simp [rb] at hev
  exact ⟨hu_mem, hub, hdel_ref, hnorm_ref,
    isCanonicalGaussianProcess_canonicalGPLaw QuadRKHSTemp,
    fun φ ↦ measurable_pi_apply φ,
    L_inf, hL_inf_ne, hinf_norm, hinf_del⟩

end ConcreteTemporalRKHSWitness

end Papers.arxiv_2407_07642
