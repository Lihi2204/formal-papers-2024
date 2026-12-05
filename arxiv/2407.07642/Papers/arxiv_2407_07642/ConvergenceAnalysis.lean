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

/-!
# Convergence Analysis for Three-Point Discrete Lagrangian Identification

This module formalizes Section 5 of Christian Offen,
*Machine learning of discrete field theories with guaranteed convergence and uncertainty
quantification* (`arXiv:2407.07642v1`):

1. **Admissible stencil set $\hat{\Omega}_{\mathrm{pre}}$ and $\mathcal{C}^1(\overline{\Omega})$
   operators**:
   * `admissibleStencils3Pt Ω L_ref` and closedness `isClosed_admissibleStencils3Pt` in
     `SevenPtStencil d`, with `closure_range_subset_admissibleStencils3Pt` proving
     $\hat{\Omega} := \overline{\Omega_0} \subseteq \hat{\Omega}_{\mathrm{pre}}$.
   * Single-point normalisation operator `c1Normalise3PtCLM ub hub` representing
     $\Phi_b(L_d) = (\nabla_2 L_d(u_b), L_d(u_b)) \in \mathbb{R}^d \times \mathbb{R}$
     (Eq. `eq:NormalisationThmLd3Pt` / `eq:PhiNDiscrete3Pt`), and its relation
     `c1Normalise3PtCLM_fst_eq_mmPlus` to `c1MmPlus3PtCLM`.
2. **Nested convex optimisation problems in a uniformly convex Banach space `B`**:
   * Finite-step affine subspaces `affineSubspace3Pt` ($A^{(j)}$) and limit affine subspace
     `affineLimitSubspace3Pt` ($A^{(\infty)}$), closedness, convexity, antitonicity
     (`antitone_affineSubspace3Pt`), and exact intersection identity
     `affineLimitSubspace3Pt_eq_iInter` ($A^{(\infty)} = \bigcap_{j \in \mathbb{N}} A^{(j)}$).
   * Unique minimum-norm Lagrangians `minNormLagrangian3Pt` ($L_{d,(j)}$) and
     `limitMinNormLagrangian3Pt` ($L_{d,(\infty)}$), and **Proposition
     `prop:ConvergenceInBDiscrete3pt`** (`tendsto_minNormLagrangian3Pt`,
     `tendsto_map_minNormLagrangian3Pt`, and `tendstoUniformly_minNormLagrangian3Pt`): strong
     convergence $L_{d,(j)} \to L_{d,(\infty)}$ in `‖·‖_B` and
     `‖·‖_{\mathcal{C}^1(\overline{\Omega})}`.
3. **Main convergence theorem for posterior Gaussian process means (`thm:ConvergenceThmLd3Pt`)**:
   * Step-$j$ flattened observation functionals `obs3PtAtStep` and targets `target3PtAtStep`,
     identification of `minNormInterpolant` (and `posteriorMean` under linear independence) with
     `minNormLagrangian3Pt` (`minNormInterpolant_obs3PtAtStep_eq`), conditional expectation
     characterization `condExp_obs3PtAtStep_eq`, and full convergence theorem `convergenceThmLd3Pt`.
   * Dense-projection coverage remark (`del3Pt_eq_zero_on_domain_of_dense_proj`) and a concrete
     joint non-vacuity witness on `QuadRKHS3Pt` (`convergenceThmLd3Pt_quadRKHS_witness`).

## Main declarations

* Admissible stencils and normalisation: `Papers.arxiv_2407_07642.admissibleStencils3Pt`,
  `Papers.arxiv_2407_07642.mem_admissibleStencils3Pt_iff`,
  `Papers.arxiv_2407_07642.isClosed_admissibleStencils3Pt`,
  `Papers.arxiv_2407_07642.closure_range_subset_admissibleStencils3Pt`,
  `Papers.arxiv_2407_07642.c1Normalise3PtCLM`,
  `Papers.arxiv_2407_07642.c1Normalise3PtCLM_def`,
  `Papers.arxiv_2407_07642.c1Normalise3PtCLM_apply`,
  `Papers.arxiv_2407_07642.c1Normalise3PtCLM_fst_eq_mmPlus`.
* Affine subspaces and Banach convergence (`prop:ConvergenceInBDiscrete3pt`):
  `Papers.arxiv_2407_07642.affineSubspace3Pt`,
  `Papers.arxiv_2407_07642.mem_affineSubspace3Pt_iff`,
  `Papers.arxiv_2407_07642.affineLimitSubspace3Pt`,
  `Papers.arxiv_2407_07642.mem_affineLimitSubspace3Pt_iff`,
  `Papers.arxiv_2407_07642.isClosed_affineSubspace3Pt`,
  `Papers.arxiv_2407_07642.convex_affineSubspace3Pt`,
  `Papers.arxiv_2407_07642.isClosed_affineLimitSubspace3Pt`,
  `Papers.arxiv_2407_07642.convex_affineLimitSubspace3Pt`,
  `Papers.arxiv_2407_07642.antitone_affineSubspace3Pt`,
  `Papers.arxiv_2407_07642.affineLimitSubspace3Pt_eq_iInter`,
  `Papers.arxiv_2407_07642.minNormLagrangian3Pt`,
  `Papers.arxiv_2407_07642.limitMinNormLagrangian3Pt`,
  `Papers.arxiv_2407_07642.tendsto_minNormLagrangian3Pt`,
  `Papers.arxiv_2407_07642.tendsto_map_minNormLagrangian3Pt`,
  `Papers.arxiv_2407_07642.tendstoUniformly_minNormLagrangian3Pt`.
* Posterior GP convergence (`thm:ConvergenceThmLd3Pt`):
  `Papers.arxiv_2407_07642.obs3PtAtStep`, `Papers.arxiv_2407_07642.target3PtAtStep`,
  `Papers.arxiv_2407_07642.forall_obs3PtAtStep_eq_iff`,
  `Papers.arxiv_2407_07642.minNormInterpolant_obs3PtAtStep_eq`,
  `Papers.arxiv_2407_07642.posteriorMean_obs3PtAtStep_eq`,
  `Papers.arxiv_2407_07642.condExp_obs3PtAtStep_eq`,
  `Papers.arxiv_2407_07642.convergenceThmLd3Pt`,
  `Papers.arxiv_2407_07642.del3Pt_eq_zero_on_domain_of_dense_proj`,
  `Papers.arxiv_2407_07642.convergenceThmLd3Pt_quadRKHS_witness`.

## Source correspondence

* `ConvergenceAnalysis.tex`, lines 13–50: `c1Normalise3PtCLM`, `obs3PtAtStep`, `target3PtAtStep`,
  `condExp_obs3PtAtStep_eq`, `convergenceThmLd3Pt`.
* `ConvergenceAnalysis.tex`, lines 56–58 (dense observation remark):
  `del3Pt_eq_zero_on_domain_of_dense_proj`.
* `ConvergenceAnalysis.tex`, lines 72–85: `admissibleStencils3Pt`,
  `isClosed_admissibleStencils3Pt`, `closure_range_subset_admissibleStencils3Pt`.
* `ConvergenceAnalysis.tex`, lines 120–155: `affineSubspace3Pt`,
  `affineLimitSubspace3Pt`, `minNormLagrangian3Pt`, `limitMinNormLagrangian3Pt`.
* `ConvergenceAnalysis.tex`, lines 160–250:
  `tendsto_minNormLagrangian3Pt`, `tendsto_map_minNormLagrangian3Pt`,
  `tendstoUniformly_minNormLagrangian3Pt`.

## Formalization Notes

None. Note that `ConvergenceAnalysis.tex` line 33 writes $p_b \in \mathbb{R}$ as a typographical
slip for $p_b \in \mathbb{R}^d$ (corrected at line 120), and line 42 writes $\Phi_N(\xi)$ for
$\Phi_b(\xi)$ (matching `\label{eq:PhiNDiscrete3Pt}`).
-/

public noncomputable section

open Filter Finset InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace

namespace Papers.arxiv_2407_07642

/-! ### 1. Admissible Stencils $\hat{\Omega}_{\mathrm{pre}}$ and Single-Point Normalisation -/

section AdmissibleAndNormalisation

variable {d : ℕ} {Ω : Set (ThreePtDomain d)}

/-- Admissible three-point stencil set `\hat{\Omega}_{\mathrm{pre}}` for a reference Lagrangian
`L_ref : C1ClosureSpace Ω` (`ConvergenceAnalysis.tex` line 74): stencils `s : SevenPtStencil d`
whose three sub-triples lie in `closure Ω` and satisfy `DEL(L_ref)(s) = 0`. -/
def admissibleStencils3Pt (Ω : Set (ThreePtDomain d)) (L_ref : C1ClosureSpace Ω) :
    Set (SevenPtStencil d) :=
  {s | ∃ (h1 : pr7Pt1 s ∈ closure Ω) (h2 : pr7Pt2 s ∈ closure Ω) (h3 : pr7Pt3 s ∈ closure Ω),
    c1Del3PtCLM s h1 h2 h3 L_ref = 0}

@[simp, grind =] theorem mem_admissibleStencils3Pt_iff {L_ref : C1ClosureSpace Ω}
    {s : SevenPtStencil d} :
    s ∈ admissibleStencils3Pt Ω L_ref ↔
      ∃ (h1 : pr7Pt1 s ∈ closure Ω) (h2 : pr7Pt2 s ∈ closure Ω) (h3 : pr7Pt3 s ∈ closure Ω),
        c1Del3PtCLM s h1 h2 h3 L_ref = 0 := Iff.rfl

/-- `admissibleStencils3Pt Ω L_ref` is closed in `SevenPtStencil d` (`ConvergenceAnalysis.tex`
line 85). -/
theorem isClosed_admissibleStencils3Pt (L_ref : C1ClosureSpace Ω) :
    IsClosed (admissibleStencils3Pt Ω L_ref) := by
  let S : Set (SevenPtStencil d) :=
    (pr7Pt1 ⁻¹' closure Ω) ∩ (pr7Pt2 ⁻¹' closure Ω) ∩ (pr7Pt3 ⁻¹' closure Ω)
  have hS_closed : IsClosed S :=
    ((isClosed_closure.preimage continuous_pr7Pt1).inter
      (isClosed_closure.preimage continuous_pr7Pt2)).inter
      (isClosed_closure.preimage continuous_pr7Pt3)
  let evalDel : S → FieldVec d := fun s ↦
    c1Del3PtCLM s.1 s.2.1.1 s.2.1.2 s.2.2 L_ref
  have heval_cont : Continuous evalDel := by
    have hp1 : Continuous (fun s : S ↦ (⟨pr7Pt1 s.1, s.2.1.1⟩ : closure Ω)) :=
      (continuous_pr7Pt1.comp continuous_subtype_val).subtype_mk _
    have hp2 : Continuous (fun s : S ↦ (⟨pr7Pt2 s.1, s.2.1.2⟩ : closure Ω)) :=
      (continuous_pr7Pt2.comp continuous_subtype_val).subtype_mk _
    have hp3 : Continuous (fun s : S ↦ (⟨pr7Pt3 s.1, s.2.2⟩ : closure Ω)) :=
      (continuous_pr7Pt3.comp continuous_subtype_val).subtype_mk _
    have hg1 : Continuous (fun s : S ↦ dualToGrad3Pt1 d (L_ref.deriv ⟨pr7Pt1 s.1, s.2.1.1⟩)) :=
      (dualToGrad3Pt1 d).continuous.comp (L_ref.deriv.continuous.comp hp1)
    have hg2 : Continuous (fun s : S ↦ dualToGrad3Pt2 d (L_ref.deriv ⟨pr7Pt2 s.1, s.2.1.2⟩)) :=
      (dualToGrad3Pt2 d).continuous.comp (L_ref.deriv.continuous.comp hp2)
    have hg3 : Continuous (fun s : S ↦ dualToGrad3Pt3 d (L_ref.deriv ⟨pr7Pt3 s.1, s.2.2⟩)) :=
      (dualToGrad3Pt3 d).continuous.comp (L_ref.deriv.continuous.comp hp3)
    have hsum : Continuous (fun s : S ↦
        dualToGrad3Pt1 d (L_ref.deriv ⟨pr7Pt1 s.1, s.2.1.1⟩) +
          dualToGrad3Pt2 d (L_ref.deriv ⟨pr7Pt2 s.1, s.2.1.2⟩) +
          dualToGrad3Pt3 d (L_ref.deriv ⟨pr7Pt3 s.1, s.2.2⟩)) :=
      (hg1.add hg2).add hg3
    simpa [evalDel, c1Del3PtCLM_apply] using hsum
  have hpre : admissibleStencils3Pt Ω L_ref = Subtype.val '' (evalDel ⁻¹' {0}) := by
    ext s
    constructor
    · rintro ⟨h1, h2, h3, hdel⟩
      exact ⟨⟨s, ⟨⟨h1, h2⟩, h3⟩⟩, hdel, rfl⟩
    · rintro ⟨⟨t, ⟨⟨h1, h2⟩, h3⟩⟩, hdel, rfl⟩
      exact ⟨h1, h2, h3, hdel⟩
  rw [hpre]
  exact hS_closed.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_singleton.preimage heval_cont)

/-- Any observation sequence `u_seq : ℕ → SevenPtStencil d` whose sub-triples lie in `closure Ω`
and satisfy `DEL(L_ref)(u_seq j) = 0` has `closure (range u_seq) ⊆ admissibleStencils3Pt Ω L_ref`.
-/
theorem closure_range_subset_admissibleStencils3Pt {L_ref : C1ClosureSpace Ω}
    {u_seq : ℕ → SevenPtStencil d}
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (hdel : ∀ j, c1Del3PtCLM (u_seq j) (hu_cl j).1 (hu_cl j).2.1 (hu_cl j).2.2 L_ref = 0) :
    closure (Set.range u_seq) ⊆ admissibleStencils3Pt Ω L_ref := by
  refine (isClosed_admissibleStencils3Pt L_ref).closure_subset_iff.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨(hu_cl j).1, (hu_cl j).2.1, (hu_cl j).2.2, hdel j⟩

/-- Single-point normalisation operator `\Phi_b(L_d) = (\nabla_2 L_d(u_b), L_d(u_b))` on
`C1ClosureSpace Ω` (Eq. `eq:NormalisationThmLd3Pt` / `eq:PhiNDiscrete3Pt`). -/
@[expose] def c1Normalise3PtCLM (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) :
    C1ClosureSpace Ω →L[ℝ] FieldVec d × ℝ :=
  ((dualToGrad3Pt2 d).comp (C1ClosureSpace.evalDerivCLM ⟨ub, hub⟩)).prod
    (C1ClosureSpace.evalValCLM ⟨ub, hub⟩)

theorem c1Normalise3PtCLM_def (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) :
    c1Normalise3PtCLM ub hub =
      ((dualToGrad3Pt2 d).comp (C1ClosureSpace.evalDerivCLM ⟨ub, hub⟩)).prod
        (C1ClosureSpace.evalValCLM ⟨ub, hub⟩) := by rfl

@[simp, grind =] theorem c1Normalise3PtCLM_apply (ub : ThreePtDomain d) (hub : ub ∈ closure Ω)
    (L : C1ClosureSpace Ω) :
    c1Normalise3PtCLM ub hub L =
      (dualToGrad3Pt2 d (L.deriv ⟨ub, hub⟩), L.val ⟨ub, hub⟩) := by
  simp [c1Normalise3PtCLM_def]

/-- When `u_b = pr₂(s_b)` for a seven-point stencil `s_b`, the first component of
`c1Normalise3PtCLM` coincides with `c1MmPlus3PtCLM` (`ConvergenceAnalysis.tex` line 124). -/
theorem c1Normalise3PtCLM_fst_eq_mmPlus (sb : SevenPtStencil d) (hb2 : pr7Pt2 sb ∈ closure Ω)
    (L : C1ClosureSpace Ω) :
    (c1Normalise3PtCLM (pr7Pt2 sb) hb2 L).1 = c1MmPlus3PtCLM sb hb2 L := by
  simp [c1MmPlus3PtCLM_apply]

end AdmissibleAndNormalisation

/-! ### 2. Nested Convex Optimisation in Uniformly Convex Banach Spaces
(`prop:ConvergenceInBDiscrete3pt`) -/

section AffineSubspaces

variable {d : ℕ} {Ω : Set (ThreePtDomain d)} {B : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Finite-step affine subspace `A^{(j)} ⊆ B` enforcing `DEL(ι L)(u^{(i)}) = 0` for all
`i : Fin j` and `\Phi_b(ι L) = (p_b, r_b)` (`ConvergenceAnalysis.tex` line 144). -/
def affineSubspace3Pt (ι : B →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ) (j : ℕ) : Set B :=
  {L | (∀ i : Fin j,
      c1Del3PtCLM (u_seq i.1) (hu_cl i.1).1 (hu_cl i.1).2.1 (hu_cl i.1).2.2 (ι L) = 0) ∧
    c1Normalise3PtCLM ub hub (ι L) = (pb, rb)}

@[simp, grind =] theorem mem_affineSubspace3Pt_iff {ι : B →L[ℝ] C1ClosureSpace Ω}
    {u_seq : ℕ → SevenPtStencil d}
    {hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω}
    {ub : ThreePtDomain d} {hub : ub ∈ closure Ω} {pb : FieldVec d} {rb : ℝ} {j : ℕ} {L : B} :
    L ∈ affineSubspace3Pt ι u_seq hu_cl ub hub pb rb j ↔
      (∀ i : Fin j,
        c1Del3PtCLM (u_seq i.1) (hu_cl i.1).1 (hu_cl i.1).2.1 (hu_cl i.1).2.2 (ι L) = 0) ∧
      c1Normalise3PtCLM ub hub (ι L) = (pb, rb) := Iff.rfl

/-- Limit affine subspace `A^{(\infty)} ⊆ B` enforcing `DEL(ι L)(u) = 0` for all
`u ∈ closure (range u_seq)` and `\Phi_b(ι L) = (p_b, r_b)` (`ConvergenceAnalysis.tex` line 145).
-/
def affineLimitSubspace3Pt (ι : B →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → SevenPtStencil d)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ) : Set B :=
  {L | (∀ u ∈ closure (Set.range u_seq),
      ∃ (h1 : pr7Pt1 u ∈ closure Ω) (h2 : pr7Pt2 u ∈ closure Ω) (h3 : pr7Pt3 u ∈ closure Ω),
        c1Del3PtCLM u h1 h2 h3 (ι L) = 0) ∧
    c1Normalise3PtCLM ub hub (ι L) = (pb, rb)}

@[simp, grind =] theorem mem_affineLimitSubspace3Pt_iff {ι : B →L[ℝ] C1ClosureSpace Ω}
    {u_seq : ℕ → SevenPtStencil d} {ub : ThreePtDomain d} {hub : ub ∈ closure Ω}
    {pb : FieldVec d} {rb : ℝ} {L : B} :
    L ∈ affineLimitSubspace3Pt ι u_seq ub hub pb rb ↔
      (∀ u ∈ closure (Set.range u_seq),
        ∃ (h1 : pr7Pt1 u ∈ closure Ω) (h2 : pr7Pt2 u ∈ closure Ω) (h3 : pr7Pt3 u ∈ closure Ω),
          c1Del3PtCLM u h1 h2 h3 (ι L) = 0) ∧
      c1Normalise3PtCLM ub hub (ι L) = (pb, rb) := Iff.rfl

/-- `A^{(j)}` is closed in `B`. -/
theorem isClosed_affineSubspace3Pt (ι : B →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ) (j : ℕ) :
    IsClosed (affineSubspace3Pt ι u_seq hu_cl ub hub pb rb j) := by
  have heq : affineSubspace3Pt ι u_seq hu_cl ub hub pb rb j =
      (⋂ i : Fin j,
        ((c1Del3PtCLM (u_seq i.1) (hu_cl i.1).1 (hu_cl i.1).2.1 (hu_cl i.1).2.2).comp ι) ⁻¹' {0}) ∩
      (((c1Normalise3PtCLM ub hub).comp ι) ⁻¹' {(pb, rb)}) := by
    ext L; simp [affineSubspace3Pt]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_singleton.preimage ?_)
    (isClosed_singleton.preimage ((c1Normalise3PtCLM ub hub).comp ι).continuous)
  exact ((c1Del3PtCLM (u_seq i.1) (hu_cl i.1).1 (hu_cl i.1).2.1 (hu_cl i.1).2.2).comp ι).continuous

/-- `A^{(j)}` is convex over `ℝ`. -/
theorem convex_affineSubspace3Pt (ι : B →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ) (j : ℕ) :
    Convex ℝ (affineSubspace3Pt ι u_seq hu_cl ub hub pb rb j) := by
  rintro L₁ ⟨hd1, hn1⟩ L₂ ⟨hd2, hn2⟩ a b _ _ hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [map_add, map_smul, hd1 i, hd2 i, smul_zero, add_zero]
  · simp only [map_add, map_smul, hn1, hn2, ← add_smul, hab, one_smul]

/-- `A^{(\infty)}` is closed in `B`. -/
theorem isClosed_affineLimitSubspace3Pt (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → SevenPtStencil d) (ub : ThreePtDomain d) (hub : ub ∈ closure Ω)
    (pb : FieldVec d) (rb : ℝ) :
    IsClosed (affineLimitSubspace3Pt ι u_seq ub hub pb rb) := by
  by_cases hadm : (affineLimitSubspace3Pt ι u_seq ub hub pb rb).Nonempty
  · obtain ⟨L₀, hL₀, _⟩ := hadm
    have heq : affineLimitSubspace3Pt ι u_seq ub hub pb rb =
        (⋂ u, ⋂ (hu : u ∈ closure (Set.range u_seq)),
          ((c1Del3PtCLM u (hL₀ u hu).choose (hL₀ u hu).choose_spec.choose
            (hL₀ u hu).choose_spec.choose_spec.choose).comp ι) ⁻¹' {0}) ∩
        (((c1Normalise3PtCLM ub hub).comp ι) ⁻¹' {(pb, rb)}) := by
      ext L
      simp only [mem_inter_iff, mem_iInter, Set.mem_preimage]
      refine and_congr_left' <| forall₂_congr fun u hu ↦ ?_
      exact ⟨fun ⟨_, _, _, hdel⟩ ↦ hdel,
        fun hdel ↦ ⟨(hL₀ u hu).choose, (hL₀ u hu).choose_spec.choose,
          (hL₀ u hu).choose_spec.choose_spec.choose, hdel⟩⟩
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun u ↦ isClosed_iInter fun hu ↦ isClosed_singleton.preimage ?_)
      (isClosed_singleton.preimage ((c1Normalise3PtCLM ub hub).comp ι).continuous)
    exact ((c1Del3PtCLM u (hL₀ u hu).choose (hL₀ u hu).choose_spec.choose
      (hL₀ u hu).choose_spec.choose_spec.choose).comp ι).continuous
  · rw [Set.not_nonempty_iff_eq_empty] at hadm
    rw [hadm]
    exact isClosed_empty

/-- `A^{(\infty)}` is convex over `ℝ`. -/
theorem convex_affineLimitSubspace3Pt (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → SevenPtStencil d) (ub : ThreePtDomain d) (hub : ub ∈ closure Ω)
    (pb : FieldVec d) (rb : ℝ) :
    Convex ℝ (affineLimitSubspace3Pt ι u_seq ub hub pb rb) := by
  rintro L₁ ⟨hd1, hn1⟩ L₂ ⟨hd2, hn2⟩ a b _ _ hab
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3, hdel1⟩ := hd1 u hu
    obtain ⟨_, _, _, hdel2⟩ := hd2 u hu
    refine ⟨h1, h2, h3, ?_⟩
    simp only [map_add, map_smul, hdel1, hdel2, smul_zero, add_zero]
  · simp only [map_add, map_smul, hn1, hn2, ← add_smul, hab, one_smul]

/-- The nested family `j ↦ affineSubspace3Pt ι u_seq hu_cl ub hub pb rb j` is antitone
(`A^{(0)} ⊇ A^{(1)} ⊇ A^{(2)} ⊇ ...`). -/
theorem antitone_affineSubspace3Pt (ι : B →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ) :
    Antitone (affineSubspace3Pt ι u_seq hu_cl ub hub pb rb) := by
  intro j k hjk L ⟨hdel, hnorm⟩
  exact ⟨fun i ↦ hdel (Fin.castLE hjk i), hnorm⟩

/-- Exact intersection identity `A^{(\infty)} = \bigcap_{j \in \mathbb{N}} A^{(j)}`
(`ConvergenceAnalysis.tex` line 188). -/
theorem affineLimitSubspace3Pt_eq_iInter (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ) :
    affineLimitSubspace3Pt ι u_seq ub hub pb rb =
      ⋂ j : ℕ, affineSubspace3Pt ι u_seq hu_cl ub hub pb rb j := by
  ext L
  simp only [mem_iInter]
  refine ⟨fun ⟨hdel, hnorm⟩ j ↦ ⟨fun i ↦ ?_, hnorm⟩, fun hall ↦ ⟨?_, (hall 0).2⟩⟩
  · obtain ⟨_, _, _, hdel_i⟩ := hdel (u_seq i.1) (subset_closure (mem_range_self i.1))
    exact hdel_i
  · have hrange : ∀ m : ℕ,
        c1Del3PtCLM (u_seq m) (hu_cl m).1 (hu_cl m).2.1 (hu_cl m).2.2 (ι L) = 0 := fun m ↦
      (hall (m + 1)).1 ⟨m, Nat.lt_succ_self m⟩
    intro u hu
    exact closure_range_subset_admissibleStencils3Pt hu_cl hrange hu

end AffineSubspaces

section BanachConvergence

variable {d : ℕ} {Ω : Set (ThreePtDomain d)} {B : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [UniformConvexSpace B]

/-- Unique minimum-norm Lagrangian `L_{d,(j)} = argmin_{L ∈ A^{(j)}} ‖L‖_B` at observation step `j`
(Eq. `eq:MinProblemsDiscrete`, `ConvergenceAnalysis.tex` line 150). -/
def minNormLagrangian3Pt (ι : B →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspace3Pt ι u_seq ub hub pb rb).Nonempty) (j : ℕ) : B :=
  minNormElem (affineSubspace3Pt ι u_seq hu_cl ub hub pb rb j)
    (hne.mono ((affineLimitSubspace3Pt_eq_iInter ι u_seq hu_cl ub hub pb rb).trans_subset
      (iInter_subset _ j)))
    (isClosed_affineSubspace3Pt ι u_seq hu_cl ub hub pb rb j)
    (convex_affineSubspace3Pt ι u_seq hu_cl ub hub pb rb j)

/-- Unique limit minimum-norm Lagrangian `L_{d,(\infty)} = argmin_{L ∈ A^{(\infty)}} ‖L‖_B`
(Eq. `eq:MinProblemsDiscrete`, `ConvergenceAnalysis.tex` line 151). -/
def limitMinNormLagrangian3Pt (ι : B →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → SevenPtStencil d)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspace3Pt ι u_seq ub hub pb rb).Nonempty) : B :=
  minNormElem (affineLimitSubspace3Pt ι u_seq ub hub pb rb) hne
    (isClosed_affineLimitSubspace3Pt ι u_seq ub hub pb rb)
    (convex_affineLimitSubspace3Pt ι u_seq ub hub pb rb)

theorem minNormLagrangian3Pt_mem (ι : B →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspace3Pt ι u_seq ub hub pb rb).Nonempty) (j : ℕ) :
    minNormLagrangian3Pt ι u_seq hu_cl ub hub pb rb hne j ∈
      affineSubspace3Pt ι u_seq hu_cl ub hub pb rb j :=
  minNormElem_mem _ _ _ _

theorem limitMinNormLagrangian3Pt_mem (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → SevenPtStencil d) (ub : ThreePtDomain d) (hub : ub ∈ closure Ω)
    (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspace3Pt ι u_seq ub hub pb rb).Nonempty) :
    limitMinNormLagrangian3Pt ι u_seq ub hub pb rb hne ∈
      affineLimitSubspace3Pt ι u_seq ub hub pb rb :=
  minNormElem_mem _ _ _ _

theorem norm_limitMinNormLagrangian3Pt_le (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → SevenPtStencil d) (ub : ThreePtDomain d) (hub : ub ∈ closure Ω)
    (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspace3Pt ι u_seq ub hub pb rb).Nonempty)
    {L : B} (hL : L ∈ affineLimitSubspace3Pt ι u_seq ub hub pb rb) :
    ‖limitMinNormLagrangian3Pt ι u_seq ub hub pb rb hne‖ ≤ ‖L‖ :=
  norm_minNormElem_le hne _ _ hL

theorem eq_limitMinNormLagrangian3Pt_of_norm_le (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → SevenPtStencil d) (ub : ThreePtDomain d) (hub : ub ∈ closure Ω)
    (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspace3Pt ι u_seq ub hub pb rb).Nonempty)
    {L : B} (hL : L ∈ affineLimitSubspace3Pt ι u_seq ub hub pb rb)
    (hnorm : ‖L‖ ≤ ‖limitMinNormLagrangian3Pt ι u_seq ub hub pb rb hne‖) :
    L = limitMinNormLagrangian3Pt ι u_seq ub hub pb rb hne :=
  eq_minNormElem_of_norm_le hne _ _ hL hnorm

/-- **Proposition `prop:ConvergenceInBDiscrete3pt` (`ConvergenceAnalysis.tex`, lines 160–250),
norm convergence in `B`**: the unique minimum-norm Lagrangians `L_{d,(j)}` converge strongly in
`‖·‖_B` to `L_{d,(\infty)}`. -/
theorem tendsto_minNormLagrangian3Pt (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspace3Pt ι u_seq ub hub pb rb).Nonempty) :
    Tendsto (fun j ↦ minNormLagrangian3Pt ι u_seq hu_cl ub hub pb rb hne j)
      atTop (𝓝 (limitMinNormLagrangian3Pt ι u_seq ub hub pb rb hne)) :=
  tendsto_minNormElem_of_antitone
    (antitone_affineSubspace3Pt ι u_seq hu_cl ub hub pb rb)
    (isClosed_affineSubspace3Pt ι u_seq hu_cl ub hub pb rb)
    (convex_affineSubspace3Pt ι u_seq hu_cl ub hub pb rb)
    hne
    (isClosed_affineLimitSubspace3Pt ι u_seq ub hub pb rb)
    (convex_affineLimitSubspace3Pt ι u_seq ub hub pb rb)
    (affineLimitSubspace3Pt_eq_iInter ι u_seq hu_cl ub hub pb rb)

/-- **Proposition `prop:ConvergenceInBDiscrete3pt` (`ConvergenceAnalysis.tex`, lines 160–162),
convergence in `‖·‖_{\mathcal{C}^1(\overline{\Omega})}`**: the embedded minimum-norm Lagrangians
`ι L_{d,(j)}` converge strongly in `C1ClosureSpace Ω` to `ι L_{d,(\infty)}`. -/
theorem tendsto_map_minNormLagrangian3Pt (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspace3Pt ι u_seq ub hub pb rb).Nonempty) :
    Tendsto (fun j ↦ ι (minNormLagrangian3Pt ι u_seq hu_cl ub hub pb rb hne j))
      atTop (𝓝 (ι (limitMinNormLagrangian3Pt ι u_seq ub hub pb rb hne))) :=
  (ι.continuous.tendsto _).comp
    (tendsto_minNormLagrangian3Pt ι u_seq hu_cl ub hub pb rb hne)

/-- Simultaneous uniform convergence of values and Fréchet derivatives on `closure Ω` for
`ι L_{d,(j)} → ι L_{d,(\infty)}`. -/
theorem tendstoUniformly_minNormLagrangian3Pt (ι : B →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspace3Pt ι u_seq ub hub pb rb).Nonempty) :
    TendstoUniformly
        (fun j (x : closure Ω) ↦
          (ι (minNormLagrangian3Pt ι u_seq hu_cl ub hub pb rb hne j)).val x)
        (fun x ↦ (ι (limitMinNormLagrangian3Pt ι u_seq ub hub pb rb hne)).val x) atTop ∧
      TendstoUniformly
        (fun j (x : closure Ω) ↦
          (ι (minNormLagrangian3Pt ι u_seq hu_cl ub hub pb rb hne j)).deriv x)
        (fun x ↦ (ι (limitMinNormLagrangian3Pt ι u_seq ub hub pb rb hne)).deriv x) atTop :=
  C1ClosureSpace.tendsto_iff_tendstoUniformly.mp
    (tendsto_map_minNormLagrangian3Pt ι u_seq hu_cl ub hub pb rb hne)

end BanachConvergence

/-! ### 3. Main Convergence Theorem for Posterior Gaussian Processes (`thm:ConvergenceThmLd3Pt`) -/

section PosteriorConvergence3Pt

variable {d : ℕ} {Ω : Set (ThreePtDomain d)}

/-- Step-`j` flattened scalar observation functionals
`Φ_b^{(j)} : Fin ((j + 1) * d + 1) → StrongDual ℝ H` on a real Hilbert space `H` with continuous
embedding `ι : H →L[ℝ] C1ClosureSpace Ω`, combining `DEL(ι ·)(u^{(i)})` (`i : Fin j`) with
single-point normalisation `\Phi_b(ι ·) = (\nabla_2 (ι ·)(u_b), (ι ·)(u_b))`
(`ConvergenceAnalysis.tex` lines 116–128). -/
def obs3PtAtStep {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : H →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (j : ℕ)
    (idx : Fin ((j + 1) * d + 1)) : StrongDual ℝ H :=
  match (obsIndexEquiv j d).symm idx with
  | Sum.inl (i, r) =>
      ((EuclideanSpace.proj (𝕜 := ℝ) r).comp
        ((c1Del3PtCLM (u_seq i.1) (hu_cl i.1).1 (hu_cl i.1).2.1 (hu_cl i.1).2.2).comp ι))
  | Sum.inr (Sum.inl r) =>
      ((EuclideanSpace.proj (𝕜 := ℝ) r).comp
        (((dualToGrad3Pt2 d).comp (C1ClosureSpace.evalDerivCLM ⟨ub, hub⟩)).comp ι))
  | Sum.inr (Sum.inr ()) =>
      (C1ClosureSpace.evalValCLM ⟨ub, hub⟩).comp ι

@[simp] theorem obs3PtAtStep_del {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : H →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (j : ℕ) (i : Fin j) (r : Fin d) :
    obs3PtAtStep ι u_seq hu_cl ub hub j (obsIndexEquiv j d (Sum.inl (i, r))) =
      ((EuclideanSpace.proj (𝕜 := ℝ) r).comp
        ((c1Del3PtCLM (u_seq i.1) (hu_cl i.1).1 (hu_cl i.1).2.1 (hu_cl i.1).2.2).comp ι)) := by
  simp [obs3PtAtStep]

@[simp] theorem obs3PtAtStep_mmPlus {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : H →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (j : ℕ) (r : Fin d) :
    obs3PtAtStep ι u_seq hu_cl ub hub j (obsIndexEquiv j d (Sum.inr (Sum.inl r))) =
      ((EuclideanSpace.proj (𝕜 := ℝ) r).comp
        (((dualToGrad3Pt2 d).comp (C1ClosureSpace.evalDerivCLM ⟨ub, hub⟩)).comp ι)) := by
  simp [obs3PtAtStep]

@[simp] theorem obs3PtAtStep_ev {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : H →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (j : ℕ) :
    obs3PtAtStep ι u_seq hu_cl ub hub j (obsIndexEquiv j d (Sum.inr (Sum.inr ()))) =
      (C1ClosureSpace.evalValCLM ⟨ub, hub⟩).comp ι := by
  simp [obs3PtAtStep]

/-- Step-`j` flattened target vector `y^{(j)} = (0, ..., 0, p_b, r_b) ∈ ℝ^{(j + 1) d + 1}`
(`ConvergenceAnalysis.tex` line 130). -/
abbrev target3PtAtStep (j : ℕ) (pb : FieldVec d) (rb : ℝ) : Fin ((j + 1) * d + 1) → ℝ :=
  targetVec j pb rb

/-- Equivalence between matching all flattened step-`j` functionals `obs3PtAtStep ... j` against
`target3PtAtStep j pb rb` and membership in `affineSubspace3Pt ... j`. -/
theorem forall_obs3PtAtStep_eq_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : H →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ) (j : ℕ) (L : H) :
    (∀ idx : Fin ((j + 1) * d + 1),
        obs3PtAtStep ι u_seq hu_cl ub hub j idx L = target3PtAtStep j pb rb idx) ↔
      L ∈ affineSubspace3Pt ι u_seq hu_cl ub hub pb rb j := by
  have heq : (∀ idx : Fin ((j + 1) * d + 1),
        obs3PtAtStep ι u_seq hu_cl ub hub j idx L = target3PtAtStep j pb rb idx) ↔
      ∀ a : ObsIndex j d,
        obs3PtAtStep ι u_seq hu_cl ub hub j (obsIndexEquiv j d a) L =
          target3PtAtStep j pb rb (obsIndexEquiv j d a) :=
    ⟨fun h a ↦ h (obsIndexEquiv j d a),
      fun h idx ↦ by simpa using h ((obsIndexEquiv j d).symm idx)⟩
  rw [heq]
  simp only [mem_affineSubspace3Pt_iff, c1Normalise3PtCLM_apply, Prod.mk.injEq]
  constructor
  · intro hall
    refine ⟨fun i ↦ ?_, ⟨?_, ?_⟩⟩
    · ext r
      simpa using hall (Sum.inl (i, r))
    · ext r
      simpa using hall (Sum.inr (Sum.inl r))
    · simpa using hall (Sum.inr (Sum.inr ()))
  · rintro ⟨hdel, hmom, hev⟩ (⟨i, r⟩ | (r | u))
    · simpa using congrArg (fun v : FieldVec d ↦ v r) (hdel i)
    · simpa using congrArg (fun v : FieldVec d ↦ v r) hmom
    · rcases u with ⟨⟩; simp [obs3PtAtStep_ev, target3PtAtStep, hev]

/-- Exact identification of the minimum-norm interpolant `minNormInterpolant` for `obs3PtAtStep`
with `minNormLagrangian3Pt` (`ConvergenceAnalysis.tex` line 254). -/
theorem minNormInterpolant_obs3PtAtStep_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ι : H →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspace3Pt ι u_seq ub hub pb rb).Nonempty) (j : ℕ) :
    minNormInterpolant (obs3PtAtStep ι u_seq hu_cl ub hub j) (target3PtAtStep j pb rb) =
      minNormLagrangian3Pt ι u_seq hu_cl ub hub pb rb hne j := by
  let Φ := obs3PtAtStep ι u_seq hu_cl ub hub j
  let y := target3PtAtStep j pb rb
  have hsub_eq : {u : H | ∀ idx, Φ idx u = y idx} =
      affineSubspace3Pt ι u_seq hu_cl ub hub pb rb j := by
    ext u; exact forall_obs3PtAtStep_eq_iff ι u_seq hu_cl ub hub pb rb j u
  have hne_j : {u : H | ∀ idx, Φ idx u = y idx}.Nonempty := by
    rw [hsub_eq]
    exact hne.mono ((affineLimitSubspace3Pt_eq_iInter ι u_seq hu_cl ub hub pb rb).trans_subset
      (iInter_subset _ j))
  obtain ⟨_, _, huniq⟩ := existsUnique_min_norm_interpolant Φ hne_j
  obtain ⟨hinterp, _, hpyth⟩ := minNormInterpolant_spec Φ hne_j
  refine (huniq (minNormInterpolant Φ y) ⟨hinterp, fun u hu ↦ ?_⟩).trans
    (huniq (minNormLagrangian3Pt ι u_seq hu_cl ub hub pb rb hne j) ⟨fun idx ↦ ?_, ?_⟩).symm
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp ?_
    rw [hpyth u hu]; linarith [sq_nonneg ‖u - minNormInterpolant Φ y‖]
  · exact (forall_obs3PtAtStep_eq_iff ι u_seq hu_cl ub hub pb rb j _).mpr
      (minNormLagrangian3Pt_mem ι u_seq hu_cl ub hub pb rb hne j) idx
  · intro u hu
    exact norm_minNormElem_le _ _ _
      ((forall_obs3PtAtStep_eq_iff ι u_seq hu_cl ub hub pb rb j u).mp hu)

/-- Under `LinearIndependent ℝ (obs3PtAtStep ... j)`, the closed-form Gram-matrix posterior mean
`posteriorMean` coincides with `minNormLagrangian3Pt`. -/
theorem posteriorMean_obs3PtAtStep_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ι : H →L[ℝ] C1ClosureSpace Ω)
    (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (pb : FieldVec d) (rb : ℝ)
    (hne : (affineLimitSubspace3Pt ι u_seq ub hub pb rb).Nonempty) (j : ℕ)
    (hLI : LinearIndependent ℝ (obs3PtAtStep ι u_seq hu_cl ub hub j)) :
    posteriorMean (obs3PtAtStep ι u_seq hu_cl ub hub j) (target3PtAtStep j pb rb) =
      minNormLagrangian3Pt ι u_seq hu_cl ub hub pb rb hne j := by
  rw [← minNormInterpolant_eq_posteriorMean hLI]
  exact minNormInterpolant_obs3PtAtStep_eq ι u_seq hu_cl ub hub pb rb hne j

/-- Conditional expectation identity for a canonical Gaussian process `ξ` over `H` conditioned on
the step-`j` observations `obs3PtAtStep ... j`: for every `ψ : StrongDual ℝ H`, the conditional
expectation of `ξ ψ` given `comap (fun ω idx ↦ ξ (Φ_j idx) ω)` equals
`fun ω ↦ ψ (minNormInterpolant Φ_j (fun idx ↦ ξ (Φ_j idx) ω))` almost surely. -/
theorem condExp_obs3PtAtStep_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ι : H →L[ℝ] C1ClosureSpace Ω) (u_seq : ℕ → SevenPtStencil d)
    (hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω)
    (ub : ThreePtDomain d) (hub : ub ∈ closure Ω) (j : ℕ)
    {Ω_prob : Type*} {mΩ : MeasurableSpace Ω_prob} {P : Measure Ω_prob}
    {ξ : StrongDual ℝ H → Ω_prob → ℝ} (hξ : IsCanonicalGaussianProcess H P ξ)
    (ψ : StrongDual ℝ H) (hψ_meas : Measurable (ξ ψ))
    (hΦ_meas : ∀ idx, Measurable (ξ (obs3PtAtStep ι u_seq hu_cl ub hub j idx))) :
    let Φ := obs3PtAtStep ι u_seq hu_cl ub hub j
    (∀ᵐ ω ∂P, {u : H | ∀ idx, Φ idx u = ξ (Φ idx) ω}.Nonempty) ∧
      (P[ξ ψ | MeasurableSpace.comap (fun ω idx ↦ ξ (Φ idx) ω) inferInstance] =ᵐ[P]
        fun ω ↦ ψ (minNormInterpolant Φ (fun idx ↦ ξ (Φ idx) ω))) :=
  condExp_eval_eq_apply_minNormInterpolant hξ (obs3PtAtStep ι u_seq hu_cl ub hub j) ψ
    hψ_meas hΦ_meas

/-- **Theorem `thm:ConvergenceThmLd3Pt` (`ConvergenceAnalysis.tex`, lines 13–50)**:
Let `Ω ⊆ (ℝ^d)^3` be open and bounded, `u_seq : ℕ → SevenPtStencil d` an observation sequence
with `pr_l(u^{(j)}) ∈ Ω` (`l = 1, 2, 3`) and `DEL(L_d^{ref})(u^{(j)}) = 0` for a reference
Lagrangian `L_d^{ref} ∈ C^1(\overline{Ω})`, `u_b ∈ Ω`, `(p_b, r_b) ∈ ℝ^d × ℝ`, `H` a reproducing
kernel Hilbert space continuously embedded via `ι : H →L[ℝ] C^1(\overline{Ω})` containing
`L_d^{ref}` with `\Phi_b(L_d^{ref}) = (p_b, r_b)`, and `ξ ~ \mathcal{N}(0, \mathcal{K})` a
canonical Gaussian process over `H`.

Then:
1. At every step `j : ℕ`, the conditional expectation of any linear functional `ψ(ξ)` given the
   first `j` `DEL` observations and `\Phi_b(ξ)` is governed almost surely by the minimum-norm
   interpolant `minNormInterpolant Φ_j`.
2. Evaluated at the observed dynamics and normalisation target `y^{(j)} = (0, ..., 0, p_b, r_b)`,
   the posterior/conditional mean sequence
   `L_{d,(j)} := minNormInterpolant Φ_j y^{(j)}`
   converges strongly in `‖·‖_H` and in `‖·‖_{C^1(\overline{Ω})}` to a limit Lagrangian
   `L_{d,(\infty)} ∈ H` which:
   * is consistent with the normalisation `\Phi_b(ι L_{d,(\infty)}) = (p_b, r_b)`,
   * is consistent with the dynamics `DEL(ι L_{d,(\infty)})(u) = 0` for all
     `u ∈ closure (range u_seq)`, and
   * uniquely minimizes `‖·‖_H` among all elements of `H` satisfying both conditions. -/
theorem convergenceThmLd3Pt {Ω : Set (ThreePtDomain d)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : H →L[ℝ] C1ClosureSpace Ω)
    {u_seq : ℕ → SevenPtStencil d}
    (hu_mem : ∀ j, pr7Pt1 (u_seq j) ∈ Ω ∧ pr7Pt2 (u_seq j) ∈ Ω ∧ pr7Pt3 (u_seq j) ∈ Ω)
    {L_ref : C1ClosureSpace Ω}
    (hdel_ref : ∀ j, del3Pt (extendZeroOnClosure Ω L_ref.val) (u_seq j) = 0)
    {ub : ThreePtDomain d} (hub : ub ∈ Ω) (pb : FieldVec d) (rb : ℝ)
    {L_ref_H : H} (hL_ref_eq : ι L_ref_H = L_ref)
    (hnorm_ref : c1Normalise3PtCLM ub (subset_closure hub) L_ref = (pb, rb))
    {Ω_prob : Type*} {mΩ : MeasurableSpace Ω_prob} {P : Measure Ω_prob}
    {ξ : StrongDual ℝ H → Ω_prob → ℝ} (hξ : IsCanonicalGaussianProcess H P ξ)
    (hξ_meas : ∀ φ : StrongDual ℝ H, Measurable (ξ φ)) :
    let _ : CompleteSpace (C1ClosureSpace Ω) := C1ClosureSpace.completeSpace_of_isOpen hΩ_open
    let hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
        pr7Pt3 (u_seq j) ∈ closure Ω := fun j ↦
      ⟨subset_closure (hu_mem j).1, subset_closure (hu_mem j).2.1, subset_closure (hu_mem j).2.2⟩
    let L_j : ℕ → H := fun j ↦
      minNormInterpolant (obs3PtAtStep ι u_seq hu_cl ub (subset_closure hub) j)
        (target3PtAtStep j pb rb)
    IsCompact (closure Ω) ∧
      (∀ (j : ℕ) (ψ : StrongDual ℝ H),
        let Φ := obs3PtAtStep ι u_seq hu_cl ub (subset_closure hub) j
        (∀ᵐ ω ∂P, {u : H | ∀ idx, Φ idx u = ξ (Φ idx) ω}.Nonempty) ∧
          (P[ξ ψ | MeasurableSpace.comap (fun ω idx ↦ ξ (Φ idx) ω) inferInstance] =ᵐ[P]
            fun ω ↦ ψ (minNormInterpolant Φ (fun idx ↦ ξ (Φ idx) ω)))) ∧
      ∃ L_inf : H,
        Tendsto L_j atTop (𝓝 L_inf) ∧
        Tendsto (fun j ↦ ι (L_j j)) atTop (𝓝 (ι L_inf)) ∧
        c1Normalise3PtCLM ub (subset_closure hub) (ι L_inf) = (pb, rb) ∧
        (∀ u ∈ closure (Set.range u_seq),
          ∃ (h1 : pr7Pt1 u ∈ closure Ω) (h2 : pr7Pt2 u ∈ closure Ω) (h3 : pr7Pt3 u ∈ closure Ω),
            c1Del3PtCLM u h1 h2 h3 (ι L_inf) = 0) ∧
        (∀ L : H,
          (∀ u ∈ closure (Set.range u_seq),
            ∃ (h1 : pr7Pt1 u ∈ closure Ω) (h2 : pr7Pt2 u ∈ closure Ω) (h3 : pr7Pt3 u ∈ closure Ω),
              c1Del3PtCLM u h1 h2 h3 (ι L) = 0) →
          c1Normalise3PtCLM ub (subset_closure hub) (ι L) = (pb, rb) →
          ‖L_inf‖ ≤ ‖L‖) ∧
        (∀ L : H,
          (∀ u ∈ closure (Set.range u_seq),
            ∃ (h1 : pr7Pt1 u ∈ closure Ω) (h2 : pr7Pt2 u ∈ closure Ω) (h3 : pr7Pt3 u ∈ closure Ω),
              c1Del3PtCLM u h1 h2 h3 (ι L) = 0) →
          c1Normalise3PtCLM ub (subset_closure hub) (ι L) = (pb, rb) →
          ‖L‖ ≤ ‖L_inf‖ →
          L = L_inf) := by
  let _ : CompleteSpace (C1ClosureSpace Ω) := C1ClosureSpace.completeSpace_of_isOpen hΩ_open
  let hu_cl : ∀ j, pr7Pt1 (u_seq j) ∈ closure Ω ∧ pr7Pt2 (u_seq j) ∈ closure Ω ∧
      pr7Pt3 (u_seq j) ∈ closure Ω := fun j ↦
    ⟨subset_closure (hu_mem j).1, subset_closure (hu_mem j).2.1, subset_closure (hu_mem j).2.2⟩
  have hdel_c1 : ∀ j,
      c1Del3PtCLM (u_seq j) (hu_cl j).1 (hu_cl j).2.1 (hu_cl j).2.2 L_ref = 0 := fun j ↦ by
    rw [c1Del3PtCLM_eq_del3Pt (u_seq j) (hu_mem j).1 (hu_mem j).2.1 (hu_mem j).2.2 L_ref]
    exact hdel_ref j
  have hne : (affineLimitSubspace3Pt ι u_seq ub (subset_closure hub) pb rb).Nonempty := by
    refine ⟨L_ref_H, ?_, ?_⟩
    · rw [hL_ref_eq]
      exact closure_range_subset_admissibleStencils3Pt hu_cl hdel_c1
    · rwa [hL_ref_eq]
  let L_inf := limitMinNormLagrangian3Pt ι u_seq ub (subset_closure hub) pb rb hne
  have hL_j_eq : (fun j ↦ minNormInterpolant (obs3PtAtStep ι u_seq hu_cl ub (subset_closure hub) j)
      (target3PtAtStep j pb rb)) =
      fun j ↦ minNormLagrangian3Pt ι u_seq hu_cl ub (subset_closure hub) pb rb hne j :=
    funext fun j ↦
      minNormInterpolant_obs3PtAtStep_eq ι u_seq hu_cl ub (subset_closure hub) pb rb hne j
  obtain ⟨hinf_del, hinf_norm⟩ :=
    limitMinNormLagrangian3Pt_mem ι u_seq ub (subset_closure hub) pb rb hne
  refine ⟨hΩ_bdd.isCompact_closure,
    fun j ψ ↦ condExp_obs3PtAtStep_eq ι u_seq hu_cl ub (subset_closure hub) j hξ ψ
      (hξ_meas ψ) (fun idx ↦ hξ_meas _),
    L_inf, ?_, ?_, hinf_norm, hinf_del,
    fun L hL_del hL_norm ↦ norm_limitMinNormLagrangian3Pt_le ι u_seq ub (subset_closure hub) pb rb
      hne ⟨hL_del, hL_norm⟩,
    fun L hL_del hL_norm hL_le ↦ eq_limitMinNormLagrangian3Pt_of_norm_le ι u_seq ub
      (subset_closure hub) pb rb hne ⟨hL_del, hL_norm⟩ hL_le⟩
  · rw [hL_j_eq]
    exact tendsto_minNormLagrangian3Pt ι u_seq hu_cl ub (subset_closure hub) pb rb hne
  · rw [hL_j_eq]
    exact tendsto_map_minNormLagrangian3Pt ι u_seq hu_cl ub (subset_closure hub) pb rb hne

/-- **Dense-projection coverage remark (`ConvergenceAnalysis.tex`, lines 56–58)**:
when `Ω ⊆ pr_k(closure (range u_seq))` for `k = 1, 2, 3`, every triple `p ∈ Ω` appears in each of
the three slots `pr_1, pr_2, pr_3` of at least one admissible stencil `u ∈ closure (range u_seq)`
solving `DEL(L)(u) = 0`. -/
theorem del3Pt_eq_zero_on_domain_of_dense_proj {u_seq : ℕ → SevenPtStencil d}
    {L : C1ClosureSpace Ω}
    (hdel : ∀ u ∈ closure (Set.range u_seq),
      ∃ (h1 : pr7Pt1 u ∈ closure Ω) (h2 : pr7Pt2 u ∈ closure Ω) (h3 : pr7Pt3 u ∈ closure Ω),
        c1Del3PtCLM u h1 h2 h3 L = 0)
    (hcov1 : Ω ⊆ pr7Pt1 '' closure (Set.range u_seq))
    (hcov2 : Ω ⊆ pr7Pt2 '' closure (Set.range u_seq))
    (hcov3 : Ω ⊆ pr7Pt3 '' closure (Set.range u_seq))
    {p : ThreePtDomain d} (hp : p ∈ Ω) :
    (∃ u ∈ closure (Set.range u_seq), pr7Pt1 u = p ∧
      ∃ (h1 : pr7Pt1 u ∈ closure Ω) (h2 : pr7Pt2 u ∈ closure Ω) (h3 : pr7Pt3 u ∈ closure Ω),
        c1Del3PtCLM u h1 h2 h3 L = 0) ∧
    (∃ u ∈ closure (Set.range u_seq), pr7Pt2 u = p ∧
      ∃ (h1 : pr7Pt1 u ∈ closure Ω) (h2 : pr7Pt2 u ∈ closure Ω) (h3 : pr7Pt3 u ∈ closure Ω),
        c1Del3PtCLM u h1 h2 h3 L = 0) ∧
    (∃ u ∈ closure (Set.range u_seq), pr7Pt3 u = p ∧
      ∃ (h1 : pr7Pt1 u ∈ closure Ω) (h2 : pr7Pt2 u ∈ closure Ω) (h3 : pr7Pt3 u ∈ closure Ω),
        c1Del3PtCLM u h1 h2 h3 L = 0) := by
  obtain ⟨u1, hu1, rfl⟩ := hcov1 hp
  obtain ⟨u2, hu2, hp2⟩ := hcov2 hp
  obtain ⟨u3, hu3, hp3⟩ := hcov3 hp
  exact ⟨⟨u1, hu1, rfl, hdel u1 hu1⟩, ⟨u2, hu2, hp2, hdel u2 hu2⟩, ⟨u3, hu3, hp3, hdel u3 hu3⟩⟩

private lemma quadRKHSToC1CLM_val_apply (w : QuadRKHS3Pt) (x : closure quadBall3Pt) :
    (quadRKHSToC1CLM w).val x = ∑ i : Fin 4, w i * (quadBasisC1 i).val x := by
  rw [← C1ClosureSpace.evalValCLM_apply, quadRKHSToC1CLM_def, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [ContinuousLinearMap.smulRight_apply]

private lemma quadRKHSToC1CLM_deriv_apply (w : QuadRKHS3Pt) (x : closure quadBall3Pt) :
    (quadRKHSToC1CLM w).deriv x = ∑ i : Fin 4, w i • (quadBasisC1 i).deriv x := by
  rw [← C1ClosureSpace.evalDerivCLM_apply, quadRKHSToC1CLM_def, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [ContinuousLinearMap.smulRight_apply]

private lemma quadBasisC1_deriv_eval_pt (i : Fin 4) (a b c : ℝ)
    (hx : (WithLp.toLp 2 ![a], WithLp.toLp 2 ![b], WithLp.toLp 2 ![c]) ∈ closure quadBall3Pt)
    (da db dc : ℝ) :
    (quadBasisC1 i).deriv ⟨(WithLp.toLp 2 ![a], WithLp.toLp 2 ![b], WithLp.toLp 2 ![c]), hx⟩
      (WithLp.toLp 2 ![da], WithLp.toLp 2 ![db], WithLp.toLp 2 ![dc]) =
      ![0, db - da, (b - a) * (db - da), (c - a) * (dc - da)] i := by
  let v1 (t : ℝ) : FieldVec 1 := WithLp.toLp 2 ![t]
  let pr0 : StrongDual ℝ (FieldVec 1) := EuclideanSpace.proj (0 : Fin 1)
  let φ21 : StrongDual ℝ (ThreePtDomain 1) :=
    pr0.comp ((ContinuousLinearMap.fst ℝ (FieldVec 1) (FieldVec 1)).comp
      (ContinuousLinearMap.snd ℝ (FieldVec 1) (TwoPtDomain 1))) -
    pr0.comp (ContinuousLinearMap.fst ℝ (FieldVec 1) (TwoPtDomain 1))
  let φ31 : StrongDual ℝ (ThreePtDomain 1) :=
    pr0.comp ((ContinuousLinearMap.snd ℝ (FieldVec 1) (FieldVec 1)).comp
      (ContinuousLinearMap.snd ℝ (FieldVec 1) (TwoPtDomain 1))) -
    pr0.comp (ContinuousLinearMap.fst ℝ (FieldVec 1) (TwoPtDomain 1))
  rw [quadBasisC1_def, C1ClosureSpace.ofContDiff_deriv_apply]
  dsimp only; fin_cases i
  · have heq : (fun p : ThreePtDomain 1 ↦ quadFeatureMap p ⟨0, by omega⟩) = fun _ ↦ 1 :=
      funext fun p ↦ by simp [quadFeatureMap_def]
    rw [heq, (hasFDerivAt_const (1 : ℝ) (v1 a, v1 b, v1 c)).fderiv]; rfl
  · have heq : (fun p : ThreePtDomain 1 ↦ quadFeatureMap p ⟨1, by omega⟩) = ⇑φ21 :=
      funext fun p ↦ by simp [quadFeatureMap_def, φ21, pr0]
    rw [heq, φ21.hasFDerivAt.fderiv]; simp [φ21, pr0]
  · have heq : (fun p : ThreePtDomain 1 ↦ quadFeatureMap p ⟨2, by omega⟩) =
        fun p ↦ (1 / 2 : ℝ) * (φ21 p * φ21 p) :=
      funext fun p ↦ by simp [quadFeatureMap_def, φ21, pr0, sq]
    rw [heq, ((φ21.hasFDerivAt.fun_mul φ21.hasFDerivAt).const_mul (1 / 2 : ℝ)).fderiv]
    have hv : ((1 / 2 : ℝ) • (φ21 (v1 a, v1 b, v1 c) • φ21 + φ21 (v1 a, v1 b, v1 c) • φ21))
        (v1 da, v1 db, v1 dc) = 2⁻¹ * ((b - a) * (db - da)) + 2⁻¹ * ((b - a) * (db - da)) := by
      simp [φ21, pr0, v1]
    rw [hv]; change _ = (b - a) * (db - da); ring
  · have heq : (fun p : ThreePtDomain 1 ↦ quadFeatureMap p ⟨3, by omega⟩) =
        fun p ↦ (1 / 2 : ℝ) * (φ31 p * φ31 p) :=
      funext fun p ↦ by simp [quadFeatureMap_def, φ31, pr0, sq]
    rw [heq, ((φ31.hasFDerivAt.fun_mul φ31.hasFDerivAt).const_mul (1 / 2 : ℝ)).fderiv]
    have hv : ((1 / 2 : ℝ) • (φ31 (v1 a, v1 b, v1 c) • φ31 + φ31 (v1 a, v1 b, v1 c) • φ31))
        (v1 da, v1 db, v1 dc) = 2⁻¹ * ((c - a) * (dc - da)) + 2⁻¹ * ((c - a) * (dc - da)) := by
      simp [φ31, pr0, v1]
    rw [hv]; change _ = (c - a) * (dc - da); ring

/-- **Concrete joint non-vacuity witness for `convergenceThmLd3Pt`**:
on `QuadRKHS3Pt` over the open bounded ball `quadBall3Pt ⊆ ThreePtDomain 1` (`d = 1`), the
discrete wave Lagrangian `L_ref = (0, 1, 1, -1)` (`L_d(u, u⁺, u₊) = (u⁺ - u) + ½(u⁺ - u)² -
½(u₊ - u)²`), observation sequence `u_seq _ = (0, 1, 1, 0, 0, 0, 0)`, normalisation point
`u_b = (0, 1, 0) ∈ quadBall3Pt`, `(p_b, r_b) = (2, 3/2)`, and canonical Gaussian process
`canonicalGPLaw QuadRKHS3Pt` jointly satisfy every hypothesis of `convergenceThmLd3Pt`, and the
limiting minimum-norm Lagrangian `L_inf` is nonzero (`L_inf ≠ 0`). -/
theorem convergenceThmLd3Pt_quadRKHS_witness :
    let v1 : ℝ → FieldVec 1 := fun t ↦ WithLp.toLp 2 ![t]
    let u_seq : ℕ → SevenPtStencil 1 := fun _ ↦
      ![v1 0, v1 1, v1 1, v1 0, v1 0, v1 0, v1 0]
    let ub : ThreePtDomain 1 := (v1 0, v1 1, v1 0)
    let pb : FieldVec 1 := v1 2
    let rb : ℝ := 3 / 2
    let L_ref_H : QuadRKHS3Pt := WithLp.toLp 2 ![0, 1, 1, -1]
    (∀ j, pr7Pt1 (u_seq j) ∈ quadBall3Pt ∧ pr7Pt2 (u_seq j) ∈ quadBall3Pt ∧
        pr7Pt3 (u_seq j) ∈ quadBall3Pt) ∧
      ∃ (hub : ub ∈ quadBall3Pt),
        (∀ j,
          del3Pt (extendZeroOnClosure quadBall3Pt (quadRKHSToC1CLM L_ref_H).val) (u_seq j) = 0) ∧
        c1Normalise3PtCLM ub (subset_closure hub) (quadRKHSToC1CLM L_ref_H) = (pb, rb) ∧
        IsCanonicalGaussianProcess QuadRKHS3Pt (canonicalGPLaw QuadRKHS3Pt) (fun Φ ω ↦ ω Φ) ∧
        (∀ φ : StrongDual ℝ QuadRKHS3Pt,
          Measurable (fun ω : StrongDual ℝ QuadRKHS3Pt → ℝ ↦ ω φ)) ∧
        ∃ L_inf : QuadRKHS3Pt,
          L_inf ≠ 0 ∧
          c1Normalise3PtCLM ub (subset_closure hub) (quadRKHSToC1CLM L_inf) = (pb, rb) ∧
          (∀ u ∈ closure (Set.range u_seq),
            ∃ (h1 : pr7Pt1 u ∈ closure quadBall3Pt) (h2 : pr7Pt2 u ∈ closure quadBall3Pt)
              (h3 : pr7Pt3 u ∈ closure quadBall3Pt),
              c1Del3PtCLM u h1 h2 h3 (quadRKHSToC1CLM L_inf) = 0) := by
  let v1 : ℝ → FieldVec 1 := fun t ↦ WithLp.toLp 2 ![t]
  have hv_norm (t : ℝ) : ‖v1 t‖ = |t| := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [v1, Real.sqrt_sq_eq_abs]
  have hball_mem {a b c : ℝ} (ha : |a| < 2) (hb : |b| < 2) (hc : |c| < 2) :
      (v1 a, v1 b, v1 c) ∈ quadBall3Pt := by
    change (v1 a, v1 b, v1 c) ∈ Metric.ball (0 : ThreePtDomain 1) 2
    rw [Metric.mem_ball, dist_zero_right]
    simp only [Prod.norm_def, hv_norm, max_lt_iff]; exact ⟨ha, hb, hc⟩
  let s1 : SevenPtStencil 1 := ![v1 0, v1 1, v1 1, v1 0, v1 0, v1 0, v1 0]
  let u_seq : ℕ → SevenPtStencil 1 := fun _ ↦ s1
  let ub : ThreePtDomain 1 := (v1 0, v1 1, v1 0)
  let pb : FieldVec 1 := v1 2
  let rb : ℝ := 3 / 2
  let L_ref_H : QuadRKHS3Pt := WithLp.toLp 2 ![0, 1, 1, -1]
  have h0 : |(0 : ℝ)| < 2 := by norm_num
  have h1 : |(1 : ℝ)| < 2 := by norm_num
  have hu_mem : ∀ j, pr7Pt1 (u_seq j) ∈ quadBall3Pt ∧ pr7Pt2 (u_seq j) ∈ quadBall3Pt ∧
      pr7Pt3 (u_seq j) ∈ quadBall3Pt := fun _ ↦
    ⟨by simpa [u_seq, s1, pr7Pt1_def] using hball_mem h0 h1 h1,
     by simpa [u_seq, s1, pr7Pt2_def] using hball_mem h0 h0 h0,
     by simpa [u_seq, s1, pr7Pt3_def] using hball_mem h0 h0 h0⟩
  have hub : ub ∈ quadBall3Pt := hball_mem h0 h1 h0
  have hdual1 (φ : StrongDual ℝ (ThreePtDomain 1)) :
      dualToGrad3Pt1 1 φ 0 = φ (v1 1, 0, 0) := by
    simpa [v1, PiLp.inner_apply] using inner_dualToGrad3Pt1 φ (v1 1)
  have hdual2 (φ : StrongDual ℝ (ThreePtDomain 1)) :
      dualToGrad3Pt2 1 φ 0 = φ (0, v1 1, 0) := by
    simpa [v1, PiLp.inner_apply] using inner_dualToGrad3Pt2 φ (v1 1)
  have hdual3 (φ : StrongDual ℝ (ThreePtDomain 1)) :
      dualToGrad3Pt3 1 φ 0 = φ (0, 0, v1 1) := by
    simpa [v1, PiLp.inner_apply] using inner_dualToGrad3Pt3 φ (v1 1)
  have hv0 : (0 : FieldVec 1) = v1 0 := by ext j; fin_cases j; simp [v1]
  have h_del_c1 : c1Del3PtCLM s1 (subset_closure (hu_mem 0).1) (subset_closure (hu_mem 0).2.1)
      (subset_closure (hu_mem 0).2.2) (quadRKHSToC1CLM L_ref_H) = 0 := by
    ext i; fin_cases i
    rw [c1Del3PtCLM_apply, quadRKHSToC1CLM_deriv_apply, quadRKHSToC1CLM_deriv_apply,
      quadRKHSToC1CLM_deriv_apply, map_sum, map_sum, map_sum]
    simp only [PiLp.add_apply, map_smul, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four,
      pr7Pt1_def, pr7Pt2_def, pr7Pt3_def, s1, Fin.zero_eta, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hv0]
    rw [hdual1, hdual2, hdual3, hdual1, hdual2, hdual3, hdual1, hdual2, hdual3, hdual1, hdual2,
      hdual3]
    simp only [hv0]
    dsimp only [v1]
    simp only [quadBasisC1_deriv_eval_pt]
    dsimp only [L_ref_H]
    norm_num
  have hdel_ref : ∀ j,
      del3Pt (extendZeroOnClosure quadBall3Pt (quadRKHSToC1CLM L_ref_H).val) (u_seq j) = 0 :=
    fun j ↦ by
      rw [← c1Del3PtCLM_eq_del3Pt (u_seq j) (hu_mem j).1 (hu_mem j).2.1 (hu_mem j).2.2]
      exact h_del_c1
  have hnorm_ref :
      c1Normalise3PtCLM ub (subset_closure hub) (quadRKHSToC1CLM L_ref_H) = (pb, rb) := by
    ext
    · rename_i i; fin_cases i
      rw [c1Normalise3PtCLM_apply, quadRKHSToC1CLM_deriv_apply, map_sum]
      simp only [Fin.sum_univ_four, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ub,
        Fin.zero_eta]
      rw [hdual2, hdual2, hdual2, hdual2]
      simp only [hv0]
      dsimp only [v1]
      simp only [quadBasisC1_deriv_eval_pt]
      dsimp only [L_ref_H, pb, v1]
      norm_num
    · simp only [c1Normalise3PtCLM_apply, quadRKHSToC1CLM_val_apply, Fin.sum_univ_four,
        quadBasisC1_def, C1ClosureSpace.ofContDiff_val_apply, quadFeatureMap_def, ub, v1]
      simp [L_ref_H, rb]; ring
  obtain ⟨_, _, L_inf, _, _, hinf_norm, hinf_del, _, _⟩ :=
    convergenceThmLd3Pt isOpen_ball Metric.isBounded_ball quadRKHSToC1CLM hu_mem hdel_ref
      hub pb rb rfl hnorm_ref (isCanonicalGaussianProcess_canonicalGPLaw QuadRKHS3Pt)
      (fun φ ↦ measurable_pi_apply φ)
  have hL_inf_ne : L_inf ≠ 0 := by
    intro h0
    have hev := congrArg Prod.snd hinf_norm
    rw [h0, map_zero, c1Normalise3PtCLM_apply] at hev
    norm_num [rb] at hev
  exact ⟨hu_mem, hub, hdel_ref, hnorm_ref,
    isCanonicalGaussianProcess_canonicalGPLaw QuadRKHS3Pt,
    fun φ ↦ measurable_pi_apply φ,
    L_inf, hL_inf_ne, hinf_norm, hinf_del⟩

end PosteriorConvergence3Pt

end Papers.arxiv_2407_07642
