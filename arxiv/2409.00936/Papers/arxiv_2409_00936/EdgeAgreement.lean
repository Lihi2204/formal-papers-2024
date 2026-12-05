module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehui Lu, Shaoshuai Mou, "Distributed
   Optimization under Edge Agreement with Application in Battery Network Management",
   arXiv:2409.00936, https://arxiv.org/abs/2409.00936. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00936.Defs

import all Papers.arxiv_2409_00936.Defs
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Edge-Agreement Orthogonal Projections, Lemma 1, Lemma 2, and Compact Coercivity

Formalizes the orthogonal projection identities, the edge-agreement projection equivalence
(Lemma 1), the well-configured kernel-image equivalence, and the extended-real indicator sum
characterizations and split constraint residual equivalence (Lemma 2).

## Main declarations

- `EdgeAgreementData.projMatrix_isSymm`, `EdgeAgreementData.mat_mul_projMatrix`,
  `EdgeAgreementData.projMatrix_mul_self`, `EdgeAgreementData.mat_mulVec_projOffset`,
  `EdgeAgreementData.edgeProjCLM_idem`, `EdgeAgreementData.blockProjCLM_idem`,
  `EdgeAgreementData.inner_edgeProjCLM_left`, `EdgeAgreementData.edgeProjCLM_isSelfAdjoint`,
  `EdgeAgreementData.inner_blockProjCLM_left`, `EdgeAgreementData.blockProjCLM_isSelfAdjoint`.
- `EdgeAgreementData.edge_eq_iff_proj`, `EdgeAgreementData.blockProjCLM_eq_zero_iff`,
  `EdgeAgreementProblem.forall_edge_eq_iff_blockProj`,
  `IsConsistentEdgeAgreement.edge_eq_symm`.
- `EdgeAgreementProblem.adjoint_liftedIncidence_blockProj_eq_zero_iff`.
- `EdgeAgreementProblem.indicatorSum_ne_bot`, `EdgeAgreementProblem.indicatorSum_ne_top_iff`,
  `EdgeAgreementProblem.indicatorSum_eq_zero_iff`,
  `EdgeAgreementProblem.residual_eq_zero_iff_adjoint`,
  `EdgeAgreementProblem.isFeasible_iff_compact`, `EdgeAgreementProblem.isOptimal_iff_split`.
- `EdgeAgreementProblem.compactC_injective`, `EdgeAgreementProblem.tendsto_of_tendsto_compactC`,
  `compactD_injective`, `tendsto_of_tendsto_compactD`.
- `EdgeAgreementProblem.isAdmmXMin_unique`, `EdgeAgreementProblem.isAdmmZMin_unique`,
  `EdgeAgreementProblem.isAdmmZMin_iff_localProj`.

## Source correspondence

Anchored to `main_new.tex` (`arXiv:2409.00936`):

- `\label{assum:consistency}`: `IsConsistentEdgeAgreement.edge_eq_symm`.
- `\label{eq:mat_define}`, `\label{eq:diag_mat_define}`: `EdgeAgreementData.projMatrix_isSymm`,
  `EdgeAgreementData.mat_mul_projMatrix`, `EdgeAgreementData.projMatrix_mul_self`,
  `EdgeAgreementData.mat_mulVec_projOffset`, `EdgeAgreementData.blockProjCLM_idem`,
  `EdgeAgreementData.blockProjCLM_isSelfAdjoint`.
- `\label{eq:edge_agreement_each_after}`: `EdgeAgreementData.edge_eq_iff_proj`.
- `\label{lemma:edge_agreement}`, `\label{eq:edge_agreement_each_after1}`:
  `EdgeAgreementProblem.forall_edge_eq_iff_blockProj`.
- `\label{assump:well_configured}`, `\label{eq:well_configured}`:
  `EdgeAgreementProblem.adjoint_liftedIncidence_blockProj_eq_zero_iff`.
- `\label{lemma:convert_problem}`,
  `\label{eq:constraint_residual}`: `EdgeAgreementProblem.indicatorSum_ne_bot`,
  `EdgeAgreementProblem.indicatorSum_ne_top_iff`, `EdgeAgreementProblem.indicatorSum_eq_zero_iff`,
  `EdgeAgreementProblem.residual_eq_zero_iff_adjoint`,
  `EdgeAgreementProblem.isFeasible_iff_compact`, `EdgeAgreementProblem.isOptimal_iff_split`.
- `\label{eq:constraints_compact}`: `EdgeAgreementProblem.tendsto_of_tendsto_compactC`,
  `tendsto_of_tendsto_compactD`.
- `\label{eq:admm_original}`, `\label{eq:distributed_update_2:z}` (`main_new.tex:517-529`):
  `EdgeAgreementProblem.isAdmmXMin_unique`, `EdgeAgreementProblem.isAdmmZMin_unique`,
  `EdgeAgreementProblem.isAdmmZMin_iff_localProj`.

## Formalization notes

None.
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_00936

/-! ### Orthogonal projector properties -/

section Projectors

/-- The edge projection matrix `P_e = A_eᵀ (A_e A_eᵀ)⁻¹ A_e` is symmetric.
-/
theorem EdgeAgreementData.projMatrix_isSymm {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) : (D.projMatrix e).IsSymm := by
  rw [Matrix.IsSymm, D.projMatrix_def e, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Right multiplication of `A_e` by `P_e` leaves `A_e` invariant: `A_e P_e = A_e`. -/
theorem EdgeAgreementData.mat_mul_projMatrix {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) : D.mat e * D.projMatrix e = D.mat e := by
  rw [D.projMatrix_def e, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (D.gram_invertible e), Matrix.one_mul]

/-- Each edge projection matrix `P_e` is idempotent: `P_e * P_e = P_e`.
-/
theorem EdgeAgreementData.projMatrix_mul_self {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) : D.projMatrix e * D.projMatrix e = D.projMatrix e := by
  calc D.projMatrix e * D.projMatrix e
      = ((D.mat e)ᵀ * (D.mat e * (D.mat e)ᵀ)⁻¹ * D.mat e) * D.projMatrix e := by
        rw [D.projMatrix_def e]
    _ = (D.mat e)ᵀ * (D.mat e * (D.mat e)ᵀ)⁻¹ * (D.mat e * D.projMatrix e) := by
        rw [Matrix.mul_assoc]
    _ = (D.mat e)ᵀ * (D.mat e * (D.mat e)ᵀ)⁻¹ * D.mat e := by
        rw [D.mat_mul_projMatrix e]
    _ = D.projMatrix e := by
        rw [← D.projMatrix_def e]

/-- Multiplying the transformed offset `b̄_e` by `A_e` recovers `b_e`: `A_e b̄_e = b_e`. -/
theorem EdgeAgreementData.mat_mulVec_projOffset {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) : (D.mat e) *ᵥ (D.projOffset e).ofLp = (D.rhs e).ofLp := by
  rw [D.projOffset_def e, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (D.gram_invertible e), Matrix.one_mulVec]

/-- Each edge projection operator `edgeProjCLM e` is idempotent. -/
theorem EdgeAgreementData.edgeProjCLM_idem {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) (v : AgentVec n) :
    D.edgeProjCLM e (D.edgeProjCLM e v) = D.edgeProjCLM e v := by
  simp only [EdgeAgreementData.edgeProjCLM_apply, Matrix.mulVec_mulVec,
    D.projMatrix_mul_self e]

/-- The block-diagonal projection operator `P̄` is idempotent: `P̄ (P̄ z) = P̄ z`. -/
theorem EdgeAgreementData.blockProjCLM_idem {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (z : EdgeVec mbar n) :
    D.blockProjCLM (D.blockProjCLM z) = D.blockProjCLM z := by
  rw [← assembleEdgeVec_edgeBlockCLM mbar n (D.blockProjCLM (D.blockProjCLM z))]
  conv_rhs => rw [← assembleEdgeVec_edgeBlockCLM mbar n (D.blockProjCLM z)]
  congr 1
  ext e : 1
  rw [D.edgeBlockCLM_blockProjCLM, D.edgeBlockCLM_blockProjCLM, D.edgeProjCLM_idem]

/-- Symmetry of `D.edgeProjCLM e` with respect to the Euclidean inner product on `AgentVec n`. -/
theorem EdgeAgreementData.inner_edgeProjCLM_left {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) (u v : AgentVec n) :
    ⟪D.edgeProjCLM e u, v⟫_ℝ = ⟪u, D.edgeProjCLM e v⟫_ℝ := by
  simp only [EdgeAgreementData.edgeProjCLM_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, Matrix.dotProduct_mulVec]
  rw [← Matrix.mulVec_transpose, D.projMatrix_isSymm e]

/-- Each edge projection operator `D.edgeProjCLM e` is self-adjoint. -/
theorem EdgeAgreementData.edgeProjCLM_isSelfAdjoint {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) : IsSelfAdjoint (D.edgeProjCLM e) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, D.inner_edgeProjCLM_left e]

/-- Symmetry of the block-diagonal projection operator `P̄` with respect to the Euclidean inner
product on `EdgeVec mbar n`. -/
theorem EdgeAgreementData.inner_blockProjCLM_left {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (u v : EdgeVec mbar n) :
    ⟪D.blockProjCLM u, v⟫_ℝ = ⟪u, D.blockProjCLM v⟫_ℝ := by
  have hsplit : ∀ w₁ w₂ : EdgeVec mbar n,
      ⟪w₁, w₂⟫_ℝ = ∑ e : Fin mbar, ⟪edgeBlockCLM mbar n e w₁, edgeBlockCLM mbar n e w₂⟫_ℝ := by
    intro w₁ w₂
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fintype.sum_prod_type, edgeBlockCLM_apply]
  rw [hsplit (D.blockProjCLM u) v, hsplit u (D.blockProjCLM v)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [D.edgeBlockCLM_blockProjCLM, D.inner_edgeProjCLM_left, ← D.edgeBlockCLM_blockProjCLM]

/-- The block-diagonal projection operator `P̄` is self-adjoint. -/
theorem EdgeAgreementData.blockProjCLM_isSelfAdjoint {mbar n : ℕ} (D : EdgeAgreementData mbar n) :
    IsSelfAdjoint D.blockProjCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, D.inner_blockProjCLM_left]

end Projectors

/-! ### Edge-wise and stacked projection equivalences -/

section EdgeEquivalence

/-- Edge-wise linear agreement `A_e v = b_e` is equivalent to `P_e (v - b̄_e) = 0`. -/
theorem EdgeAgreementData.edge_eq_iff_proj {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (e : Fin mbar) (v : AgentVec n) :
    (D.mat e) *ᵥ v.ofLp = (D.rhs e).ofLp ↔ D.edgeProjCLM e (v - D.projOffset e) = 0 := by
  have hsub : (v - D.projOffset e).ofLp = v.ofLp - (D.projOffset e).ofLp := rfl
  have hdiff : (D.mat e) *ᵥ (v - D.projOffset e).ofLp =
      (D.mat e) *ᵥ v.ofLp - (D.rhs e).ofLp := by
    rw [hsub, Matrix.mulVec_sub, D.mat_mulVec_projOffset e]
  constructor
  · intro hv
    have hzero : (D.mat e) *ᵥ (v - D.projOffset e).ofLp = 0 := by
      rw [hdiff, hv, sub_self]
    ext r
    simp only [EdgeAgreementData.edgeProjCLM_apply, D.projMatrix_def e,
      ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero, Pi.zero_apply, PiLp.zero_apply]
  · intro hproj
    have hpvec : (D.projMatrix e) *ᵥ (v - D.projOffset e).ofLp = 0 := by
      have h0 := congrArg WithLp.ofLp hproj
      simpa [EdgeAgreementData.edgeProjCLM_apply] using h0
    have hzero : (D.mat e) *ᵥ (v - D.projOffset e).ofLp = 0 := by
      calc (D.mat e) *ᵥ (v - D.projOffset e).ofLp
          = (D.mat e * D.projMatrix e) *ᵥ (v - D.projOffset e).ofLp := by
            rw [D.mat_mul_projMatrix e]
        _ = (D.mat e) *ᵥ ((D.projMatrix e) *ᵥ (v - D.projOffset e).ofLp) := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by
            rw [hpvec, Matrix.mulVec_zero]
    exact sub_eq_zero.mp (hdiff.symm.trans hzero)

/-- `D.blockProjCLM w = 0` holds if and only if each edge block `D.edgeProjCLM e w_e` vanishes. -/
theorem EdgeAgreementData.blockProjCLM_eq_zero_iff {mbar n : ℕ} (D : EdgeAgreementData mbar n)
    (w : EdgeVec mbar n) :
    D.blockProjCLM w = 0 ↔ ∀ e : Fin mbar, D.edgeProjCLM e (edgeBlockCLM mbar n e w) = 0 := by
  constructor
  · intro h e
    have he := congrArg (edgeBlockCLM mbar n e) h
    simpa [D.edgeBlockCLM_blockProjCLM] using he
  · intro h
    rw [← assembleEdgeVec_edgeBlockCLM mbar n (D.blockProjCLM w)]
    ext ⟨e, r⟩
    simp only [assembleEdgeVec_apply, D.edgeBlockCLM_blockProjCLM, h e, PiLp.zero_apply]

/-- Stacked projection characterization of the edge-agreement system:
`A_e (x_{src e} - x_{dst e}) = b_e` for all `e` if and only if `P̄ (H̄ x - b̄) = 0`. -/
theorem EdgeAgreementProblem.forall_edge_eq_iff_blockProj {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x : NetworkVec m n) :
    (∀ e : Fin mbar,
      (P.edgeData.mat e) *ᵥ
        (agentBlockCLM m n (P.graph.src e) x - agentBlockCLM m n (P.graph.dst e) x).ofLp =
      (P.edgeData.rhs e).ofLp) ↔
      P.edgeData.blockProjCLM
        (P.graph.liftedIncidenceCLM n x - P.edgeData.stackedOffset) = 0 := by
  rw [P.edgeData.blockProjCLM_eq_zero_iff]
  refine forall_congr' fun e ↦ ?_
  rw [P.edgeData.edge_eq_iff_proj e]
  conv_rhs =>
    rw [map_sub, P.graph.edgeBlockCLM_liftedIncidenceCLM, P.edgeData.edgeBlockCLM_stackedOffset]

/-- Under the well-configured condition `ker H̄ᵀ ∩ image P̄ = {0}`, `H̄ᵀ P̄ w = 0 ↔ P̄ w = 0`. -/
theorem EdgeAgreementProblem.adjoint_liftedIncidence_blockProj_eq_zero_iff {m mbar n : ℕ}
    (G : OrientedGraph m mbar) (D : EdgeAgreementData mbar n)
    (hwc : LinearMap.ker (G.liftedIncidenceCLM n).adjoint.toLinearMap ⊓
      LinearMap.range D.blockProjCLM.toLinearMap = ⊥)
    (w : EdgeVec mbar n) :
    (G.liftedIncidenceCLM n).adjoint (D.blockProjCLM w) = 0 ↔ D.blockProjCLM w = 0 := by
  constructor
  · intro hadj
    have hker : D.blockProjCLM w ∈ LinearMap.ker (G.liftedIncidenceCLM n).adjoint.toLinearMap :=
      LinearMap.mem_ker.mpr hadj
    have hrng : D.blockProjCLM w ∈ LinearMap.range D.blockProjCLM.toLinearMap :=
      ⟨w, rfl⟩
    have hinf : D.blockProjCLM w ∈
        LinearMap.ker (G.liftedIncidenceCLM n).adjoint.toLinearMap ⊓
          LinearMap.range D.blockProjCLM.toLinearMap :=
      ⟨hker, hrng⟩
    rw [hwc] at hinf
    simpa using hinf
  · intro hp
    rw [hp, map_zero]

end EdgeEquivalence

/-! ### Indicator sum and compact constraint residual (Lemma 2) -/

section IndicatorAndResidual

private theorem finset_sum_charIndicator_ne_bot {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (z : NetworkVec m n) (s : Finset (Fin m)) :
    (∑ i ∈ s,
      VariationalAnalysis.charIndicator (P.localSet i) (agentBlockCLM m n i z)) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr ⟨VariationalAnalysis.charIndicator_ne_bot _ _, ih⟩

/-- The sum of local set indicators `P.indicatorSum z` never takes the value `⊥`. -/
theorem EdgeAgreementProblem.indicatorSum_ne_bot {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (z : NetworkVec m n) :
    P.indicatorSum z ≠ ⊥ := by
  rw [P.indicatorSum_def]
  exact finset_sum_charIndicator_ne_bot P z Finset.univ

/-- `P.indicatorSum z ≠ ⊤` holds if and only if `zᵢ ∈ 𝒳ᵢ` for every agent `i`. -/
theorem EdgeAgreementProblem.indicatorSum_ne_top_iff {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (z : NetworkVec m n) :
    P.indicatorSum z ≠ ⊤ ↔ ∀ i : Fin m, agentBlockCLM m n i z ∈ P.localSet i := by
  rw [P.indicatorSum_def]
  constructor
  · intro htop i
    by_contra hi
    have hterm : VariationalAnalysis.charIndicator (P.localSet i) (agentBlockCLM m n i z) = ⊤ :=
      VariationalAnalysis.charIndicator_of_notMem hi
    have hsum : (∑ j ∈ Finset.univ,
        VariationalAnalysis.charIndicator (P.localSet j) (agentBlockCLM m n j z)) = ⊤ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hterm,
        EReal.top_add_of_ne_bot (finset_sum_charIndicator_ne_bot P z (Finset.univ.erase i))]
    exact htop hsum
  · intro hmem
    have hzero : (∑ i ∈ Finset.univ,
        VariationalAnalysis.charIndicator (P.localSet i) (agentBlockCLM m n i z)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ VariationalAnalysis.charIndicator_of_mem (hmem i)
    rw [hzero]
    exact EReal.zero_ne_top

/-- `P.indicatorSum z = 0` holds if and only if `zᵢ ∈ 𝒳ᵢ` for every agent `i`. -/
theorem EdgeAgreementProblem.indicatorSum_eq_zero_iff {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (z : NetworkVec m n) :
    P.indicatorSum z = 0 ↔ ∀ i : Fin m, agentBlockCLM m n i z ∈ P.localSet i := by
  constructor
  · intro hzero
    refine (P.indicatorSum_ne_top_iff z).mp ?_
    rw [hzero]
    exact EReal.zero_ne_top
  · intro hmem
    rw [P.indicatorSum_def]
    exact Finset.sum_eq_zero fun i _ ↦ VariationalAnalysis.charIndicator_of_mem (hmem i)

/-- Vanishing of the compact constraint residual `C x + D z - E = 0` is equivalent to `x = z`
together with `H̄ᵀ P̄ (H̄ x - b̄) = 0`. -/
theorem EdgeAgreementProblem.residual_eq_zero_iff_adjoint {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (x z : NetworkVec m n) :
    P.residual x z = 0 ↔
      x = z ∧
        (P.graph.liftedIncidenceCLM n).adjoint
          (P.edgeData.blockProjCLM
            (P.graph.liftedIncidenceCLM n x - P.edgeData.stackedOffset)) = 0 := by
  have hfst : dualFstCLM m n (P.residual x z) = x - z := by
    rw [P.residual_def, map_sub, map_add, P.compactC_apply, compactD_apply, P.compactE_def,
      dualFstCLM_mkDualVec, dualFstCLM_mkDualVec, dualFstCLM_mkDualVec]
    abel
  have hsnd : dualSndCLM m n (P.residual x z) =
      (P.graph.liftedIncidenceCLM n).adjoint
        (P.edgeData.blockProjCLM
          (P.graph.liftedIncidenceCLM n x - P.edgeData.stackedOffset)) := by
    rw [P.residual_def, map_sub, map_add, P.compactC_apply, compactD_apply, P.compactE_def,
      dualSndCLM_mkDualVec, dualSndCLM_mkDualVec, dualSndCLM_mkDualVec, add_zero,
      ← map_sub, ← map_sub]
  constructor
  · intro h0
    have h1 : dualFstCLM m n (P.residual x z) = 0 := by rw [h0, map_zero]
    have h2 : dualSndCLM m n (P.residual x z) = 0 := by rw [h0, map_zero]
    rw [hfst, sub_eq_zero] at h1
    rw [hsnd] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, h2⟩
    rw [← mkDualVec_dualFst_dualSnd (P.residual x x), hfst, hsnd, sub_self, h2]
    have h0 := mkDualVec_dualFst_dualSnd (0 : DualVec m n)
    simpa only [map_zero] using h0

end IndicatorAndResidual

/-! ### Left-invertibility of compact operators `C` and `D` -/

section CompactCoercivity

/-- Left-invertibility (injectivity) of `C`. -/
theorem EdgeAgreementProblem.compactC_injective {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) : Function.Injective P.compactC := by
  intro x₁ x₂ h
  have h1 := congrArg (dualFstCLM m n) h
  simpa [P.compactC_apply] using h1

/-- Convergence of `C x_k` implies convergence of `x_k`. -/
theorem EdgeAgreementProblem.tendsto_of_tendsto_compactC {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {x : ℕ → NetworkVec m n} {y₀ : DualVec m n}
    (hlim : Tendsto (fun k ↦ P.compactC (x k)) atTop (𝓝 y₀)) :
    ∃ xTil : NetworkVec m n, Tendsto x atTop (𝓝 xTil) := by
  refine ⟨dualFstCLM m n y₀, ?_⟩
  have hcont : Tendsto (fun k ↦ dualFstCLM m n (P.compactC (x k))) atTop
      (𝓝 (dualFstCLM m n y₀)) :=
    ((dualFstCLM m n).continuous.tendsto y₀).comp hlim
  simpa [P.compactC_apply] using hcont

/-- Left-invertibility (injectivity) of `D`. -/
theorem compactD_injective (m n : ℕ) : Function.Injective (compactD m n) := by
  intro z₁ z₂ h
  have h1 := congrArg (dualFstCLM m n) h
  simpa [compactD_apply] using h1

/-- Convergence of `D z_k` implies convergence of `z_k`. -/
theorem tendsto_of_tendsto_compactD {m n : ℕ} {z : ℕ → NetworkVec m n} {y₀ : DualVec m n}
    (hlim : Tendsto (fun k ↦ compactD m n (z k)) atTop (𝓝 y₀)) :
    ∃ zTil : NetworkVec m n, Tendsto z atTop (𝓝 zTil) := by
  refine ⟨-(dualFstCLM m n y₀), ?_⟩
  have hcont : Tendsto (fun k ↦ -(dualFstCLM m n (compactD m n (z k)))) atTop
      (𝓝 (-(dualFstCLM m n y₀))) :=
    (((dualFstCLM m n).continuous.tendsto y₀).comp hlim).neg
  simpa [compactD_apply] using hcont

end CompactCoercivity

/-! ### Orientation invariance and explicit Lemma 2 split equivalences -/

section ConsistencyAndLemma2

/-- Orientation invariance of consistent edge-agreement constraints:
if edges `e₁` and `e₂` connect the same endpoints in opposite directions, then
`A_{e₁} (x_{src e₁} - x_{dst e₁}) = b_{e₁}` holds if and only if
`A_{e₂} (x_{src e₂} - x_{dst e₂}) = b_{e₂}` holds. -/
theorem IsConsistentEdgeAgreement.edge_eq_symm {m mbar n : ℕ} {G : OrientedGraph m mbar}
    {D : EdgeAgreementData mbar n} (hcons : IsConsistentEdgeAgreement G D) {e₁ e₂ : Fin mbar}
    (hsrc : G.src e₁ = G.dst e₂) (hdst : G.dst e₁ = G.src e₂) (x : NetworkVec m n) :
    (D.mat e₁) *ᵥ (agentBlockCLM m n (G.src e₁) x - agentBlockCLM m n (G.dst e₁) x).ofLp =
      (D.rhs e₁).ofLp ↔
    (D.mat e₂) *ᵥ (agentBlockCLM m n (G.src e₂) x - agentBlockCLM m n (G.dst e₂) x).ofLp =
      (D.rhs e₂).ofLp := by
  obtain ⟨hdim, hmat, hrhs⟩ := hcons e₁ e₂ hsrc hdst
  have hcast : ∀ {a b : ℕ} (h : a = b) (r' : Fin b), h ▸ (h.symm ▸ r') = r' := by
    intro a b h r'
    cases h
    rfl
  have hrow : ∀ r : Fin (D.dim e₁),
      ((D.mat e₁) *ᵥ (agentBlockCLM m n (G.src e₁) x - agentBlockCLM m n (G.dst e₁) x).ofLp) r =
        -(((D.mat e₂) *ᵥ
            (agentBlockCLM m n (G.src e₂) x -
              agentBlockCLM m n (G.dst e₂) x).ofLp) (hdim ▸ r)) := by
    intro r
    simp only [Matrix.mulVec, dotProduct, PiLp.sub_apply, hsrc, hdst]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hmat r c]
    ring
  constructor
  · intro h1
    ext r'
    have h1' := congrFun h1 (hdim.symm ▸ r')
    rw [hrow, hcast hdim r', hrhs, hcast hdim r'] at h1'
    exact neg_inj.mp h1'
  · intro h2
    ext r
    rw [hrow r, hrhs r]
    exact congrArg Neg.neg (congrFun h2 (hdim ▸ r))

/-- Primal feasibility equivalence for the split compact reformulation. -/
theorem EdgeAgreementProblem.isFeasible_iff_compact {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (hwc : IsWellConfigured P.graph P.edgeData)
    (x : NetworkVec m n) :
    P.IsFeasible x ↔ P.SatisfiesLocalSets x ∧ P.compactC x + compactD m n x = P.compactE := by
  have hadj_iff : P.SatisfiesEdgeAgreements x ↔ P.compactC x + compactD m n x = P.compactE := by
    change (∀ e : Fin mbar,
      (P.edgeData.mat e) *ᵥ
        (agentBlockCLM m n (P.graph.src e) x - agentBlockCLM m n (P.graph.dst e) x).ofLp =
      (P.edgeData.rhs e).ofLp) ↔ P.compactC x + compactD m n x = P.compactE
    rw [P.forall_edge_eq_iff_blockProj x,
      ← EdgeAgreementProblem.adjoint_liftedIncidence_blockProj_eq_zero_iff P.graph P.edgeData hwc,
      ← sub_eq_zero (a := P.compactC x + compactD m n x) (b := P.compactE),
      ← P.residual_def, P.residual_eq_zero_iff_adjoint]
    exact ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩
  exact and_congr_right fun _ ↦ hadj_iff

/-- Global primal optimality equivalence for the split compact reformulation. -/
theorem EdgeAgreementProblem.isOptimal_iff_split {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) (hwc : IsWellConfigured P.graph P.edgeData)
    (xStar : NetworkVec m n) :
    P.IsOptimal xStar ↔
      P.SatisfiesLocalSets xStar ∧ P.compactC xStar + compactD m n xStar = P.compactE ∧
        ∀ x z : NetworkVec m n,
          P.SatisfiesLocalSets z → P.compactC x + compactD m n z = P.compactE →
            P.totalObj xStar ≤ P.totalObj x := by
  constructor
  · rintro ⟨hfeasStar, hmin⟩
    obtain ⟨hlocStar, hcompStar⟩ := (P.isFeasible_iff_compact hwc xStar).mp hfeasStar
    refine ⟨hlocStar, hcompStar, fun x z hlocZ hcomp ↦ ?_⟩
    have hres : P.residual x z = 0 := by
      rw [P.residual_def, sub_eq_zero]
      exact hcomp
    have hxz : x = z := ((P.residual_eq_zero_iff_adjoint x z).mp hres).1
    subst hxz
    exact hmin x ((P.isFeasible_iff_compact hwc x).mpr ⟨hlocZ, hcomp⟩)
  · rintro ⟨hlocStar, hcompStar, hminSplit⟩
    refine ⟨(P.isFeasible_iff_compact hwc xStar).mpr ⟨hlocStar, hcompStar⟩, fun x hfeasX ↦ ?_⟩
    obtain ⟨hlocX, hcompX⟩ := (P.isFeasible_iff_compact hwc x).mp hfeasX
    exact hminSplit x x hlocX hcompX

end ConsistencyAndLemma2

/-! ### ADMM subproblem uniqueness and decentralized `z`-projection equivalence -/

section SubproblemUniquenessAndLocalProj

/-- Uniqueness of the ADMM `x`-subproblem minimizer when `0 < ρ` and `f` is convex on `ℝᵐⁿ`
(`main_new.tex:517–520`). -/
theorem EdgeAgreementProblem.isAdmmXMin_unique {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : ConvexOn ℝ Set.univ P.totalObj) (z : NetworkVec m n) (y : DualVec m n)
    {x₁ x₂ : NetworkVec m n}
    (h₁ : ADMM.IsAdmmXMin P.totalObj P.compactC (compactD m n) P.compactE ρ z y x₁)
    (h₂ : ADMM.IsAdmmXMin P.totalObj P.compactC (compactD m n) P.compactE ρ z y x₂) :
    x₁ = x₂ := by
  let half : ℝ := 1 / 2
  let xm : NetworkVec m n := half • x₁ + half • x₂
  let u₁ : DualVec m n := P.compactC x₁ + compactD m n z - P.compactE
  let u₂ : DualVec m n := P.compactC x₂ + compactD m n z - P.compactE
  have hum : P.compactC xm + compactD m n z - P.compactE = half • u₁ + half • u₂ := by
    dsimp only [xm, u₁, u₂, half]
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub, smul_add, smul_add]
    module
  have hpara :
      ‖half • u₁ + half • u₂‖ ^ 2 + ‖half • u₁ - half • u₂‖ ^ 2 =
        half * ‖u₁‖ ^ 2 + half * ‖u₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    dsimp only [half]
    ring
  have hf_mid : P.totalObj xm ≤ half * P.totalObj x₁ + half * P.totalObj x₂ := by
    simpa only [xm, half, smul_eq_mul] using
      hf_conv.2 (Set.mem_univ x₁) (Set.mem_univ x₂) (by positivity) (by positivity) (by norm_num)
  have hlin_mid :
      ⟪y, P.compactC xm⟫_ℝ = half * ⟪y, P.compactC x₁⟫_ℝ + half * ⟪y, P.compactC x₂⟫_ℝ := by
    dsimp only [xm, half]
    rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hm₁ := ADMM.isAdmmXMin_iff.mp h₁ xm
  have hm₂ := ADMM.isAdmmXMin_iff.mp h₂ xm
  have hdiff_sq : ‖half • u₁ - half • u₂‖ ^ 2 ≤ 0 := by
    have hcomb :
        (P.totalObj xm + ⟪y, P.compactC xm⟫_ℝ +
          (ρ / 2) * ‖P.compactC xm + compactD m n z - P.compactE‖ ^ 2) +
        (ρ / 2) * ‖half • u₁ - half • u₂‖ ^ 2 ≤
        half * (P.totalObj x₁ + ⟪y, P.compactC x₁⟫_ℝ + (ρ / 2) * ‖u₁‖ ^ 2) +
        half * (P.totalObj x₂ + ⟪y, P.compactC x₂⟫_ℝ + (ρ / 2) * ‖u₂‖ ^ 2) := by
      rw [hum]
      have hpen :
          (ρ / 2) * ‖half • u₁ + half • u₂‖ ^ 2 + (ρ / 2) * ‖half • u₁ - half • u₂‖ ^ 2 =
            half * ((ρ / 2) * ‖u₁‖ ^ 2) + half * ((ρ / 2) * ‖u₂‖ ^ 2) := by
        calc (ρ / 2) * ‖half • u₁ + half • u₂‖ ^ 2 + (ρ / 2) * ‖half • u₁ - half • u₂‖ ^ 2
            = (ρ / 2) * (‖half • u₁ + half • u₂‖ ^ 2 + ‖half • u₁ - half • u₂‖ ^ 2) := by ring
          _ = (ρ / 2) * (half * ‖u₁‖ ^ 2 + half * ‖u₂‖ ^ 2) := by rw [hpara]
          _ = half * ((ρ / 2) * ‖u₁‖ ^ 2) + half * ((ρ / 2) * ‖u₂‖ ^ 2) := by ring
      dsimp only [u₁, u₂, half] at *
      linarith
    have havg :
        half * (P.totalObj x₁ + ⟪y, P.compactC x₁⟫_ℝ + (ρ / 2) * ‖u₁‖ ^ 2) +
        half * (P.totalObj x₂ + ⟪y, P.compactC x₂⟫_ℝ + (ρ / 2) * ‖u₂‖ ^ 2) ≤
        P.totalObj xm + ⟪y, P.compactC xm⟫_ℝ +
          (ρ / 2) * ‖P.compactC xm + compactD m n z - P.compactE‖ ^ 2 := by
      dsimp only [u₁, u₂, half] at *
      linarith
    have hpen_le : (ρ / 2) * ‖half • u₁ - half • u₂‖ ^ 2 ≤ 0 := by linarith
    nlinarith [show 0 < ρ / 2 by positivity]
  have hdiff_zero : half • u₁ - half • u₂ = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _)))
  have hu_eq : u₁ = u₂ := by
    have h12 : half • (u₁ - u₂) = 0 := by
      rw [smul_sub]
      exact hdiff_zero
    exact sub_eq_zero.mp ((smul_eq_zero.mp h12).resolve_left (by norm_num [half]))
  have hC_eq : P.compactC x₁ = P.compactC x₂ := by
    dsimp only [u₁, u₂] at hu_eq
    exact add_right_cancel (sub_left_inj.mp hu_eq)
  exact P.compactC_injective hC_eq

/-- Uniqueness of the ADMM `z`-subproblem minimizer when `0 < ρ` and each local constraint set `𝒳ᵢ`
is nonempty and convex (`main_new.tex:522–529`). -/
theorem EdgeAgreementProblem.isAdmmZMin_unique {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hset_conv : ∀ i, Convex ℝ (P.localSet i))
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    (x : NetworkVec m n) (y : DualVec m n)
    {z₁ z₂ : NetworkVec m n}
    (h₁ : ADMM.IsAdmmZMin P.indicatorSum P.compactC (compactD m n) P.compactE ρ x y z₁)
    (h₂ : ADMM.IsAdmmZMin P.indicatorSum P.compactC (compactD m n) P.compactE ρ x y z₂) :
    z₁ = z₂ := by
  let w₀ : NetworkVec m n := assembleNetworkVec m n (fun i ↦ (hset_ne i).some)
  have hw₀_top : P.indicatorSum w₀ ≠ ⊤ := by
    rw [P.indicatorSum_ne_top_iff]
    intro i
    rw [agentBlockCLM_assembleNetworkVec]
    exact (hset_ne i).some_mem
  have hz₁_mem : ∀ i : Fin m, agentBlockCLM m n i z₁ ∈ P.localSet i :=
    (P.indicatorSum_ne_top_iff z₁).mp (h₁.ne_top_of_ne_top hw₀_top)
  have hz₂_mem : ∀ i : Fin m, agentBlockCLM m n i z₂ ∈ P.localSet i :=
    (P.indicatorSum_ne_top_iff z₂).mp (h₂.ne_top_of_ne_top hw₀_top)
  let half : ℝ := 1 / 2
  let zm : NetworkVec m n := half • z₁ + half • z₂
  have hzm_mem : ∀ i : Fin m, agentBlockCLM m n i zm ∈ P.localSet i := by
    intro i
    dsimp only [zm, half]
    rw [map_add, map_smul, map_smul]
    exact hset_conv i (hz₁_mem i) (hz₂_mem i) (by positivity) (by positivity) (by norm_num)
  have hgz₁ : P.indicatorSum z₁ = 0 := (P.indicatorSum_eq_zero_iff z₁).mpr hz₁_mem
  have hgz₂ : P.indicatorSum z₂ = 0 := (P.indicatorSum_eq_zero_iff z₂).mpr hz₂_mem
  have hgzm : P.indicatorSum zm = 0 := (P.indicatorSum_eq_zero_iff zm).mpr hzm_mem
  have hm₁ :
      ⟪y, compactD m n z₁⟫_ℝ + (ρ / 2) * ‖P.compactC x + compactD m n z₁ - P.compactE‖ ^ 2 ≤
      ⟪y, compactD m n zm⟫_ℝ + (ρ / 2) * ‖P.compactC x + compactD m n zm - P.compactE‖ ^ 2 := by
    have h := ADMM.isAdmmZMin_iff.mp h₁ zm
    rwa [hgz₁, hgzm, zero_add, zero_add, EReal.coe_le_coe_iff] at h
  have hm₂ :
      ⟪y, compactD m n z₂⟫_ℝ + (ρ / 2) * ‖P.compactC x + compactD m n z₂ - P.compactE‖ ^ 2 ≤
      ⟪y, compactD m n zm⟫_ℝ + (ρ / 2) * ‖P.compactC x + compactD m n zm - P.compactE‖ ^ 2 := by
    have h := ADMM.isAdmmZMin_iff.mp h₂ zm
    rwa [hgz₂, hgzm, zero_add, zero_add, EReal.coe_le_coe_iff] at h
  let u₁ : DualVec m n := P.compactC x + compactD m n z₁ - P.compactE
  let u₂ : DualVec m n := P.compactC x + compactD m n z₂ - P.compactE
  have hum : P.compactC x + compactD m n zm - P.compactE = half • u₁ + half • u₂ := by
    dsimp only [zm, u₁, u₂, half]
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub, smul_add, smul_add]
    module
  have hpara :
      ‖half • u₁ + half • u₂‖ ^ 2 + ‖half • u₁ - half • u₂‖ ^ 2 =
        half * ‖u₁‖ ^ 2 + half * ‖u₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    dsimp only [half]
    ring
  have hlin_mid :
      ⟪y, compactD m n zm⟫_ℝ =
        half * ⟪y, compactD m n z₁⟫_ℝ + half * ⟪y, compactD m n z₂⟫_ℝ := by
    dsimp only [zm, half]
    rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hdiff_sq : ‖half • u₁ - half • u₂‖ ^ 2 ≤ 0 := by
    have hcomb :
        (⟪y, compactD m n zm⟫_ℝ +
          (ρ / 2) * ‖P.compactC x + compactD m n zm - P.compactE‖ ^ 2) +
        (ρ / 2) * ‖half • u₁ - half • u₂‖ ^ 2 =
        half * (⟪y, compactD m n z₁⟫_ℝ + (ρ / 2) * ‖u₁‖ ^ 2) +
        half * (⟪y, compactD m n z₂⟫_ℝ + (ρ / 2) * ‖u₂‖ ^ 2) := by
      rw [hum]
      have hpen :
          (ρ / 2) * ‖half • u₁ + half • u₂‖ ^ 2 + (ρ / 2) * ‖half • u₁ - half • u₂‖ ^ 2 =
            half * ((ρ / 2) * ‖u₁‖ ^ 2) + half * ((ρ / 2) * ‖u₂‖ ^ 2) := by
        calc (ρ / 2) * ‖half • u₁ + half • u₂‖ ^ 2 + (ρ / 2) * ‖half • u₁ - half • u₂‖ ^ 2
            = (ρ / 2) * (‖half • u₁ + half • u₂‖ ^ 2 + ‖half • u₁ - half • u₂‖ ^ 2) := by ring
          _ = (ρ / 2) * (half * ‖u₁‖ ^ 2 + half * ‖u₂‖ ^ 2) := by rw [hpara]
          _ = half * ((ρ / 2) * ‖u₁‖ ^ 2) + half * ((ρ / 2) * ‖u₂‖ ^ 2) := by ring
      dsimp only [u₁, u₂, half] at *
      linarith
    have havg :
        half * (⟪y, compactD m n z₁⟫_ℝ + (ρ / 2) * ‖u₁‖ ^ 2) +
        half * (⟪y, compactD m n z₂⟫_ℝ + (ρ / 2) * ‖u₂‖ ^ 2) ≤
        ⟪y, compactD m n zm⟫_ℝ +
          (ρ / 2) * ‖P.compactC x + compactD m n zm - P.compactE‖ ^ 2 := by
      dsimp only [u₁, u₂, half] at *
      linarith
    have hpen_le : (ρ / 2) * ‖half • u₁ - half • u₂‖ ^ 2 ≤ 0 := by linarith
    nlinarith [show 0 < ρ / 2 by positivity]
  have hdiff_zero : half • u₁ - half • u₂ = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _)))
  have hu_eq : u₁ = u₂ := by
    have h12 : half • (u₁ - u₂) = 0 := by
      rw [smul_sub]
      exact hdiff_zero
    exact sub_eq_zero.mp ((smul_eq_zero.mp h12).resolve_left (by norm_num [half]))
  have hD_eq : compactD m n z₁ = compactD m n z₂ := by
    dsimp only [u₁, u₂] at hu_eq
    exact add_left_cancel (sub_left_inj.mp hu_eq)
  exact compactD_injective m n hD_eq

private theorem admmZObj_eq_sum_agent {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (x : NetworkVec m n) (y : DualVec m n) (u : NetworkVec m n) :
    ⟪y, compactD m n u⟫_ℝ + (ρ / 2) * ‖P.compactC x + compactD m n u - P.compactE‖ ^ 2 =
      (∑ i : Fin m,
        ((ρ / 2) *
          ‖agentBlockCLM m n i u -
            (agentBlockCLM m n i x + ρ⁻¹ • agentBlockCLM m n i (dualFstCLM m n y))‖ ^ 2 -
        (⟪agentBlockCLM m n i (dualFstCLM m n y), agentBlockCLM m n i x⟫_ℝ +
          (ρ / 2) * ‖ρ⁻¹ • agentBlockCLM m n i (dualFstCLM m n y)‖ ^ 2))) +
      (ρ / 2) *
        ‖(P.graph.liftedIncidenceCLM n).adjoint
            (P.edgeData.blockProjCLM (P.graph.liftedIncidenceCLM n x)) -
          (P.graph.liftedIncidenceCLM n).adjoint
            (P.edgeData.blockProjCLM P.edgeData.stackedOffset)‖ ^ 2 := by
  let lam := dualFstCLM m n y
  let mu := dualSndCLM m n y
  let c₂ :=
    (P.graph.liftedIncidenceCLM n).adjoint
      (P.edgeData.blockProjCLM (P.graph.liftedIncidenceCLM n x)) -
    (P.graph.liftedIncidenceCLM n).adjoint
      (P.edgeData.blockProjCLM P.edgeData.stackedOffset)
  have hy_eq : y = mkDualVec lam mu := (mkDualVec_dualFst_dualSnd y).symm
  have hinner_y : ⟪y, compactD m n u⟫_ℝ = -⟪lam, u⟫_ℝ := by
    rw [hy_eq, compactD_apply, mkDualVec_inner, inner_zero_right, add_zero, inner_neg_right]
  have hres_eq : P.compactC x + compactD m n u - P.compactE = mkDualVec (x - u) c₂ := by
    rw [← mkDualVec_dualFst_dualSnd (P.compactC x + compactD m n u - P.compactE)]
    congr 1
    · rw [map_sub, map_add, P.compactC_apply, compactD_apply, P.compactE_def,
        dualFstCLM_mkDualVec, dualFstCLM_mkDualVec, dualFstCLM_mkDualVec]
      abel
    · rw [map_sub, map_add, P.compactC_apply, compactD_apply, P.compactE_def,
        dualSndCLM_mkDualVec, dualSndCLM_mkDualVec, dualSndCLM_mkDualVec, add_zero]
  have hnorm_res :
      ‖P.compactC x + compactD m n u - P.compactE‖ ^ 2 = ‖x - u‖ ^ 2 + ‖c₂‖ ^ 2 := by
    rw [hres_eq]
    change ‖WithLp.toLp 2 (x - u, c₂)‖ ^ 2 = ‖x - u‖ ^ 2 + ‖c₂‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hinner_split :
      ⟪lam, u⟫_ℝ = ∑ i : Fin m, ⟪agentBlockCLM m n i lam, agentBlockCLM m n i u⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fintype.sum_prod_type, agentBlockCLM_apply]
  have hnorm_split :
      ‖x - u‖ ^ 2 = ∑ i : Fin m, ‖agentBlockCLM m n i x - agentBlockCLM m n i u‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type,
      PiLp.sub_apply, agentBlockCLM_apply]
  have hblock_sq : ∀ i : Fin m,
      -⟪agentBlockCLM m n i lam, agentBlockCLM m n i u⟫_ℝ +
        (ρ / 2) * ‖agentBlockCLM m n i x - agentBlockCLM m n i u‖ ^ 2 =
      (ρ / 2) *
        ‖agentBlockCLM m n i u -
          (agentBlockCLM m n i x + ρ⁻¹ • agentBlockCLM m n i lam)‖ ^ 2 -
      (⟪agentBlockCLM m n i lam, agentBlockCLM m n i x⟫_ℝ +
        (ρ / 2) * ‖ρ⁻¹ • agentBlockCLM m n i lam‖ ^ 2) := by
    intro i
    let ui := agentBlockCLM m n i u
    let xi := agentBlockCLM m n i x
    let lami := agentBlockCLM m n i lam
    have hdiff : ui - (xi + ρ⁻¹ • lami) = (ui - xi) - ρ⁻¹ • lami := by abel
    change -⟪lami, ui⟫_ℝ + (ρ / 2) * ‖xi - ui‖ ^ 2 =
      (ρ / 2) * ‖ui - (xi + ρ⁻¹ • lami)‖ ^ 2 -
        (⟪lami, xi⟫_ℝ + (ρ / 2) * ‖ρ⁻¹ • lami‖ ^ 2)
    rw [norm_sub_rev xi ui, hdiff, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real,
      real_inner_smul_right, inner_sub_left]
    have hinv1 : ρ * (ρ⁻¹ * ⟪ui, lami⟫_ℝ) = ⟪lami, ui⟫_ℝ := by
      rw [real_inner_comm]
      field_simp [hρ.ne']
    have hinv2 : ρ * (ρ⁻¹ * ⟪xi, lami⟫_ℝ) = ⟪lami, xi⟫_ℝ := by
      rw [real_inner_comm]
      field_simp [hρ.ne']
    linarith
  rw [hinner_y, hnorm_res, hinner_split, hnorm_split, mul_add, Finset.mul_sum,
    ← add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [lam, c₂] using hblock_sq i

/-- Equivalence between the compact ADMM `z`-subproblem and parallel agent-wise Euclidean
projections onto local constraint sets `𝒳ᵢ`. -/
theorem EdgeAgreementProblem.isAdmmZMin_iff_localProj {m mbar n : ℕ}
    (P : EdgeAgreementProblem m mbar n) {ρ : ℝ} (hρ : 0 < ρ)
    (hset_ne : ∀ i, (P.localSet i).Nonempty)
    (x : NetworkVec m n) (y : DualVec m n) (zNext : NetworkVec m n) :
    ADMM.IsAdmmZMin P.indicatorSum P.compactC (compactD m n) P.compactE ρ x y zNext ↔
      ∀ i : Fin m, agentBlockCLM m n i zNext ∈ P.localSet i ∧
        ∀ zi ∈ P.localSet i,
          ‖agentBlockCLM m n i zNext -
            (agentBlockCLM m n i x + ρ⁻¹ • agentBlockCLM m n i (dualFstCLM m n y))‖ ^ 2 ≤
          ‖zi - (agentBlockCLM m n i x + ρ⁻¹ • agentBlockCLM m n i (dualFstCLM m n y))‖ ^ 2 := by
  constructor
  · intro hmin
    let w₀ : NetworkVec m n := assembleNetworkVec m n (fun i ↦ (hset_ne i).some)
    have hw₀_top : P.indicatorSum w₀ ≠ ⊤ := by
      rw [P.indicatorSum_ne_top_iff]
      intro i
      rw [agentBlockCLM_assembleNetworkVec]
      exact (hset_ne i).some_mem
    have hzNext_mem : ∀ i : Fin m, agentBlockCLM m n i zNext ∈ P.localSet i :=
      (P.indicatorSum_ne_top_iff zNext).mp (hmin.ne_top_of_ne_top hw₀_top)
    intro i
    refine ⟨hzNext_mem i, fun zi hzi ↦ ?_⟩
    let w : NetworkVec m n :=
      assembleNetworkVec m n (Function.update (fun j ↦ agentBlockCLM m n j zNext) i zi)
    have hw_mem : ∀ j : Fin m, agentBlockCLM m n j w ∈ P.localSet j := by
      intro j
      dsimp only [w]
      rw [agentBlockCLM_assembleNetworkVec]
      by_cases hji : j = i
      · subst hji
        simpa using hzi
      · simpa [hji] using hzNext_mem j
    have hle := ADMM.isAdmmZMin_iff.mp hmin w
    rw [(P.indicatorSum_eq_zero_iff zNext).mpr hzNext_mem,
      (P.indicatorSum_eq_zero_iff w).mpr hw_mem, zero_add, zero_add, EReal.coe_le_coe_iff,
      admmZObj_eq_sum_agent P hρ x y zNext, admmZObj_eq_sum_agent P hρ x y w] at hle
    have hsum_le :
        (∑ j : Fin m,
          ((ρ / 2) *
            ‖agentBlockCLM m n j zNext -
              (agentBlockCLM m n j x + ρ⁻¹ • agentBlockCLM m n j (dualFstCLM m n y))‖ ^ 2 -
          (⟪agentBlockCLM m n j (dualFstCLM m n y), agentBlockCLM m n j x⟫_ℝ +
            (ρ / 2) * ‖ρ⁻¹ • agentBlockCLM m n j (dualFstCLM m n y)‖ ^ 2))) ≤
        (∑ j : Fin m,
          ((ρ / 2) *
            ‖agentBlockCLM m n j w -
              (agentBlockCLM m n j x + ρ⁻¹ • agentBlockCLM m n j (dualFstCLM m n y))‖ ^ 2 -
          (⟪agentBlockCLM m n j (dualFstCLM m n y), agentBlockCLM m n j x⟫_ℝ +
            (ρ / 2) * ‖ρ⁻¹ • agentBlockCLM m n j (dualFstCLM m n y)‖ ^ 2))) := by
      linarith
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hsum_le
    have herase_eq :
        (∑ j ∈ Finset.univ.erase i,
          ((ρ / 2) *
            ‖agentBlockCLM m n j zNext -
              (agentBlockCLM m n j x + ρ⁻¹ • agentBlockCLM m n j (dualFstCLM m n y))‖ ^ 2 -
          (⟪agentBlockCLM m n j (dualFstCLM m n y), agentBlockCLM m n j x⟫_ℝ +
            (ρ / 2) * ‖ρ⁻¹ • agentBlockCLM m n j (dualFstCLM m n y)‖ ^ 2))) =
        (∑ j ∈ Finset.univ.erase i,
          ((ρ / 2) *
            ‖agentBlockCLM m n j w -
              (agentBlockCLM m n j x + ρ⁻¹ • agentBlockCLM m n j (dualFstCLM m n y))‖ ^ 2 -
          (⟪agentBlockCLM m n j (dualFstCLM m n y), agentBlockCLM m n j x⟫_ℝ +
            (ρ / 2) * ‖ρ⁻¹ • agentBlockCLM m n j (dualFstCLM m n y)‖ ^ 2))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hwj : agentBlockCLM m n j w = agentBlockCLM m n j zNext := by
        dsimp only [w]
        rw [agentBlockCLM_assembleNetworkVec, Function.update_of_ne hji]
      rw [hwj]
    have hwi : agentBlockCLM m n i w = zi := by
      dsimp only [w]
      rw [agentBlockCLM_assembleNetworkVec, Function.update_self]
    rw [herase_eq, hwi] at hsum_le
    have hmul_le :
        (ρ / 2) *
          ‖agentBlockCLM m n i zNext -
            (agentBlockCLM m n i x + ρ⁻¹ • agentBlockCLM m n i (dualFstCLM m n y))‖ ^ 2 ≤
        (ρ / 2) *
          ‖zi - (agentBlockCLM m n i x + ρ⁻¹ • agentBlockCLM m n i (dualFstCLM m n y))‖ ^ 2 := by
      linarith
    nlinarith [show 0 < ρ / 2 by positivity]
  · intro hproj w
    have hzNext_mem : ∀ i : Fin m, agentBlockCLM m n i zNext ∈ P.localSet i := fun i ↦ (hproj i).1
    by_cases hw : ∀ i : Fin m, agentBlockCLM m n i w ∈ P.localSet i
    · rw [(P.indicatorSum_eq_zero_iff zNext).mpr hzNext_mem,
        (P.indicatorSum_eq_zero_iff w).mpr hw, zero_add, zero_add, EReal.coe_le_coe_iff,
        admmZObj_eq_sum_agent P hρ x y zNext, admmZObj_eq_sum_agent P hρ x y w]
      refine add_le_add ?_ le_rfl
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle_i := (hproj i).2 (agentBlockCLM m n i w) (hw i)
      have hmul_i :
          (ρ / 2) *
            ‖agentBlockCLM m n i zNext -
              (agentBlockCLM m n i x + ρ⁻¹ • agentBlockCLM m n i (dualFstCLM m n y))‖ ^ 2 ≤
          (ρ / 2) *
            ‖agentBlockCLM m n i w -
              (agentBlockCLM m n i x + ρ⁻¹ • agentBlockCLM m n i (dualFstCLM m n y))‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle_i (by positivity)
      linarith
    · have htop : P.indicatorSum w = ⊤ :=
        not_ne_iff.mp fun hne ↦ hw ((P.indicatorSum_ne_top_iff w).mp hne)
      rw [htop, EReal.top_add_coe]
      exact le_top

end SubproblemUniquenessAndLocalProj

end Papers.arxiv_2409_00936
