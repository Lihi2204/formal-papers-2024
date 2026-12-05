module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark K. Transtrum, Gus L. W. Hart, Tyler J.
   Jarvis, Jared P. Whitehead, "eGAD! double descent is explained by Generalized Aliasing
   Decomposition", arXiv:2408.08294, https://arxiv.org/abs/2408.08294. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Generalized Aliasing Decomposition: Block Operators, Geometry, and Data Insufficiency

Formalizes the Hilbert-space block decomposition of linear regression operators, the Generalized
Aliasing Decomposition (GAD) parameter-error operator, three-way parameter-space orthogonality, and
the orthogonal projection characterization and operator-norm dichotomy for data insufficiency
(`arXiv:2408.08294`, Sections 2.1–2.3.1).

## Main declarations

- `Papers.«arxiv-2408.08294».inlL`, `Papers.«arxiv-2408.08294».inrL`,
  `Papers.«arxiv-2408.08294».blockTM`, `Papers.«arxiv-2408.08294».blockTU`,
  `Papers.«arxiv-2408.08294».blockVM`, `Papers.«arxiv-2408.08294».blockVU`,
  `Papers.«arxiv-2408.08294».ofBlocks`: canonical block decomposition of bounded linear operators
  `WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)`.
- `Papers.«arxiv-2408.08294».aliasingOp`, `Papers.«arxiv-2408.08294».modelRecoveryOp`,
  `Papers.«arxiv-2408.08294».dataInsufficiencyOp`, `Papers.«arxiv-2408.08294».gadErrorOp`,
  `Papers.«arxiv-2408.08294».inferredParam`: the GAD operators `A`, `B`, `P_N`, `E_θ`, and inferred
  parameter vector `θ̂`.
- `Papers.«arxiv-2408.08294».inferredParam_fst_eq`,
  `Papers.«arxiv-2408.08294».sub_inferredParam_eq_gadErrorOp`,
  `Papers.«arxiv-2408.08294».signal_sub_inferred_eq`,
  `Papers.«arxiv-2408.08294».sq_norm_signal_sub_inferred_le`: GAD error identities and risk bound.
- `Papers.«arxiv-2408.08294».inner_dataInsufficiencyOp_aliasingOp_eq_zero`,
  `Papers.«arxiv-2408.08294».gadErrorOp_components_pairwise_orthogonal`,
  `Papers.«arxiv-2408.08294».sq_norm_gadErrorOp_apply`: three-way orthogonality in parameter space.
- `Papers.«arxiv-2408.08294».dataInsufficiencyOp_eq_starProjection_ker`,
  `Papers.«arxiv-2408.08294».norm_dataInsufficiencyOp_le_one`,
  `Papers.«arxiv-2408.08294».norm_dataInsufficiencyOp_eq_zero_of_injective`,
  `Papers.«arxiv-2408.08294».norm_dataInsufficiencyOp_eq_one_of_not_injective`,
  `Papers.«arxiv-2408.08294».norm_dataInsufficiencyOp_dichotomy`: projection characterization and
  operator-norm dichotomy for data insufficiency.
- `Papers.«arxiv-2408.08294».exists_gad_block_moorePenrose_witness`: non-degenerate finite-rank
  witness verifying joint satisfiability of the GAD Moore–Penrose hypotheses.

## Source correspondence

- `\label{eq:partition}`: `Papers.«arxiv-2408.08294».blockTM`,
  `Papers.«arxiv-2408.08294».blockTU`, `Papers.«arxiv-2408.08294».blockVM`,
  `Papers.«arxiv-2408.08294».blockVU`, `Papers.«arxiv-2408.08294».ofBlocks`.
- `\label{eq:thetahat}`, `\label{eq:thetahatvstrue1}`, `\label{eq:bbA}`, `\label{eq:GAD-risk}`,
  `\label{eq:GAD}`: `Papers.«arxiv-2408.08294».inferredParam`,
  `Papers.«arxiv-2408.08294».aliasingOp`, `Papers.«arxiv-2408.08294».modelRecoveryOp`,
  `Papers.«arxiv-2408.08294».dataInsufficiencyOp`, `Papers.«arxiv-2408.08294».gadErrorOp`,
  `Papers.«arxiv-2408.08294».inferredParam_fst_eq`,
  `Papers.«arxiv-2408.08294».sub_inferredParam_eq_gadErrorOp`,
  `Papers.«arxiv-2408.08294».signal_sub_inferred_eq`,
  `Papers.«arxiv-2408.08294».sq_norm_signal_sub_inferred_le`.
- Figure `\label{fig:GADGeometry}`:
  `Papers.«arxiv-2408.08294».inner_dataInsufficiencyOp_aliasingOp_eq_zero`,
  `Papers.«arxiv-2408.08294».gadErrorOp_components_pairwise_orthogonal`,
  `Papers.«arxiv-2408.08294».sq_norm_gadErrorOp_apply`.
- Proposition `\label{prop:DI-is-projection}` and Corollary
  (Section `\ref{sec:data_insufficiency}`):
  `Papers.«arxiv-2408.08294».dataInsufficiencyOp_eq_starProjection_ker`,
  `Papers.«arxiv-2408.08294».dataInsufficiencyOp_moorePenrose_eq_starProjection_ker`,
  `Papers.«arxiv-2408.08294».norm_dataInsufficiencyOp_le_one`,
  `Papers.«arxiv-2408.08294».norm_dataInsufficiencyOp_eq_zero_of_injective`,
  `Papers.«arxiv-2408.08294».norm_dataInsufficiencyOp_eq_one_of_not_injective`,
  `Papers.«arxiv-2408.08294».norm_dataInsufficiencyOp_dichotomy`.

## Formalization notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2408_08294

/-! ### 1. Hilbert-Space Block Embeddings and Block Decomposition -/

section BlockEmbeddings

variable (𝕜 M U : Type*) [RCLike 𝕜]
  [NormedAddCommGroup M] [InnerProductSpace 𝕜 M]
  [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]

/-- Canonical isometric embedding of the modeled space `M` into the `L²` sum `M ⊕₂ U`. -/
noncomputable def inlL : M →L[𝕜] WithLp 2 (M × U) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 M U).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl 𝕜 M U)

/-- Canonical isometric embedding of the unmodeled space `U` into the `L²` sum `M ⊕₂ U`. -/
noncomputable def inrL : U →L[𝕜] WithLp 2 (M × U) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 M U).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr 𝕜 M U)

theorem inlL_def : inlL 𝕜 M U =
    (WithLp.prodContinuousLinearEquiv 2 𝕜 M U).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl 𝕜 M U) := rfl

theorem inrL_def : inrL 𝕜 M U =
    (WithLp.prodContinuousLinearEquiv 2 𝕜 M U).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr 𝕜 M U) := rfl

@[simp, grind =]
theorem inlL_apply (x : M) : (inlL 𝕜 M U x : WithLp 2 (M × U)) = WithLp.toLp 2 (x, (0 : U)) := rfl

@[simp, grind =]
theorem inrL_apply (y : U) : (inrL 𝕜 M U y : WithLp 2 (M × U)) = WithLp.toLp 2 ((0 : M), y) := rfl

@[simp]
theorem inlL_fst (x : M) : (inlL 𝕜 M U x).fst = x := rfl

@[simp]
theorem inlL_snd (x : M) : (inlL 𝕜 M U x).snd = 0 := rfl

@[simp]
theorem inrL_fst (y : U) : (inrL 𝕜 M U y).fst = 0 := rfl

@[simp]
theorem inrL_snd (y : U) : (inrL 𝕜 M U y).snd = y := rfl

@[grind =]
theorem norm_inlL_apply (x : M) : ‖inlL 𝕜 M U x‖ = ‖x‖ := by
  have hsq : ‖inlL 𝕜 M U x‖ ^ 2 = ‖x‖ ^ 2 := by simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[grind =]
theorem norm_inrL_apply (y : U) : ‖inrL 𝕜 M U y‖ = ‖y‖ := by
  have hsq : ‖inrL 𝕜 M U y‖ ^ 2 = ‖y‖ ^ 2 := by simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end BlockEmbeddings

section BlockOperators

variable {𝕜 M U T V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup M] [InnerProductSpace 𝕜 M]
  [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [NormedAddCommGroup T] [InnerProductSpace 𝕜 T]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- Training–modeled block `M_TM : M →L[𝕜] T` of `L : M ⊕₂ U →L[𝕜] T ⊕₂ V`. -/
noncomputable def blockTM (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) : M →L[𝕜] T :=
  (WithLp.fstL 2 𝕜 T V).comp (L.comp (inlL 𝕜 M U))

/-- Training–unmodeled block `M_TU : U →L[𝕜] T` of `L : M ⊕₂ U →L[𝕜] T ⊕₂ V`. -/
noncomputable def blockTU (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) : U →L[𝕜] T :=
  (WithLp.fstL 2 𝕜 T V).comp (L.comp (inrL 𝕜 M U))

/-- Prediction–modeled block `M_PM : M →L[𝕜] V` of `L : M ⊕₂ U →L[𝕜] T ⊕₂ V`. -/
noncomputable def blockVM (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) : M →L[𝕜] V :=
  (WithLp.sndL 2 𝕜 T V).comp (L.comp (inlL 𝕜 M U))

/-- Prediction–unmodeled block `M_PU : U →L[𝕜] V` of `L : M ⊕₂ U →L[𝕜] T ⊕₂ V`. -/
noncomputable def blockVU (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) : U →L[𝕜] V :=
  (WithLp.sndL 2 𝕜 T V).comp (L.comp (inrL 𝕜 M U))

theorem blockTM_def (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) :
    blockTM L = (WithLp.fstL 2 𝕜 T V).comp (L.comp (inlL 𝕜 M U)) := rfl

theorem blockTU_def (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) :
    blockTU L = (WithLp.fstL 2 𝕜 T V).comp (L.comp (inrL 𝕜 M U)) := rfl

theorem blockVM_def (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) :
    blockVM L = (WithLp.sndL 2 𝕜 T V).comp (L.comp (inlL 𝕜 M U)) := rfl

theorem blockVU_def (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) :
    blockVU L = (WithLp.sndL 2 𝕜 T V).comp (L.comp (inrL 𝕜 M U)) := rfl

@[simp, grind =]
theorem blockTM_apply (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) (x : M) :
    blockTM L x = (L (inlL 𝕜 M U x)).fst := rfl

@[simp, grind =]
theorem blockTU_apply (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) (y : U) :
    blockTU L y = (L (inrL 𝕜 M U y)).fst := rfl

@[simp, grind =]
theorem blockVM_apply (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) (x : M) :
    blockVM L x = (L (inlL 𝕜 M U x)).snd := rfl

@[simp, grind =]
theorem blockVU_apply (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) (y : U) :
    blockVU L y = (L (inrL 𝕜 M U y)).snd := rfl

/-- Assemble a bounded block operator `M ⊕₂ U →L[𝕜] T ⊕₂ V` from its four blocks. -/
noncomputable def ofBlocks (LTM : M →L[𝕜] T) (LTU : U →L[𝕜] T) (LVM : M →L[𝕜] V)
    (LVU : U →L[𝕜] V) : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 T V).symm.toContinuousLinearMap.comp
    ((LTM.coprod LTU).prod (LVM.coprod LVU) |>.comp
      (WithLp.prodContinuousLinearEquiv 2 𝕜 M U).toContinuousLinearMap)

theorem ofBlocks_def (LTM : M →L[𝕜] T) (LTU : U →L[𝕜] T) (LVM : M →L[𝕜] V) (LVU : U →L[𝕜] V) :
    ofBlocks LTM LTU LVM LVU =
      (WithLp.prodContinuousLinearEquiv 2 𝕜 T V).symm.toContinuousLinearMap.comp
        ((LTM.coprod LTU).prod (LVM.coprod LVU) |>.comp
          (WithLp.prodContinuousLinearEquiv 2 𝕜 M U).toContinuousLinearMap) := rfl

@[simp, grind =]
theorem ofBlocks_apply_fst (LTM : M →L[𝕜] T) (LTU : U →L[𝕜] T) (LVM : M →L[𝕜] V)
    (LVU : U →L[𝕜] V) (θ : WithLp 2 (M × U)) :
    (ofBlocks LTM LTU LVM LVU θ).fst = LTM θ.fst + LTU θ.snd := rfl

@[simp, grind =]
theorem ofBlocks_apply_snd (LTM : M →L[𝕜] T) (LTU : U →L[𝕜] T) (LVM : M →L[𝕜] V)
    (LVU : U →L[𝕜] V) (θ : WithLp 2 (M × U)) :
    (ofBlocks LTM LTU LVM LVU θ).snd = LVM θ.fst + LVU θ.snd := rfl

@[simp, grind =]
theorem blockTM_ofBlocks (LTM : M →L[𝕜] T) (LTU : U →L[𝕜] T) (LVM : M →L[𝕜] V)
    (LVU : U →L[𝕜] V) : blockTM (ofBlocks LTM LTU LVM LVU) = LTM := by
  ext x; simp

@[simp, grind =]
theorem blockTU_ofBlocks (LTM : M →L[𝕜] T) (LTU : U →L[𝕜] T) (LVM : M →L[𝕜] V)
    (LVU : U →L[𝕜] V) : blockTU (ofBlocks LTM LTU LVM LVU) = LTU := by
  ext y; simp

@[simp, grind =]
theorem blockVM_ofBlocks (LTM : M →L[𝕜] T) (LTU : U →L[𝕜] T) (LVM : M →L[𝕜] V)
    (LVU : U →L[𝕜] V) : blockVM (ofBlocks LTM LTU LVM LVU) = LVM := by
  ext x; simp

@[simp, grind =]
theorem blockVU_ofBlocks (LTM : M →L[𝕜] T) (LTU : U →L[𝕜] T) (LVM : M →L[𝕜] V)
    (LVU : U →L[𝕜] V) : blockVU (ofBlocks LTM LTU LVM LVU) = LVU := by
  ext y; simp

private lemma decompose_prodL2 (θ : WithLp 2 (M × U)) :
    θ = inlL 𝕜 M U θ.fst + inrL 𝕜 M U θ.snd := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

/-- Every bounded operator `L : M ⊕₂ U →L[𝕜] T ⊕₂ V` reconstructs from its four blocks. -/
@[simp, grind =]
theorem ofBlocks_blocks (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) :
    ofBlocks (blockTM L) (blockTU L) (blockVM L) (blockVU L) = L := by
  refine ContinuousLinearMap.ext fun θ ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (ofBlocks (blockTM L) (blockTU L) (blockVM L) (blockVU L) θ).fst = (L θ).fst
    rw [ofBlocks_apply_fst]
    conv_rhs => rw [decompose_prodL2 (𝕜 := 𝕜) θ, map_add, WithLp.add_fst]
    rfl
  · change (ofBlocks (blockTM L) (blockTU L) (blockVM L) (blockVU L) θ).snd = (L θ).snd
    rw [ofBlocks_apply_snd]
    conv_rhs => rw [decompose_prodL2 (𝕜 := 𝕜) θ, map_add, WithLp.add_snd]
    rfl

/-- Training data decomposition `y_T = M_TM θ_M + M_TU θ_U`. -/
theorem block_fst_apply (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (θ : WithLp 2 (M × U)) :
    (L θ).fst = blockTM L θ.fst + blockTU L θ.snd := by
  conv_lhs => rw [decompose_prodL2 (𝕜 := 𝕜) θ, map_add, WithLp.add_fst]
  rfl

/-- Prediction data decomposition `y_P = M_PM θ_M + M_PU θ_U`. -/
theorem block_snd_apply (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (θ : WithLp 2 (M × U)) :
    (L θ).snd = blockVM L θ.fst + blockVU L θ.snd := by
  conv_lhs => rw [decompose_prodL2 (𝕜 := 𝕜) θ, map_add, WithLp.add_snd]
  rfl

end BlockOperators

/-! ### 2. GAD Operators, Error Identities, and Risk Bound -/

section GADOperators

variable {𝕜 M U T V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup M] [InnerProductSpace 𝕜 M]
  [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [NormedAddCommGroup T] [InnerProductSpace 𝕜 T]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- Generalized aliasing operator `A = M_TM⁺ ∘ M_TU : U →L[𝕜] M`. -/
noncomputable def aliasingOp (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) : U →L[𝕜] M :=
  LTM_plus.comp (blockTU L)

/-- Modeled-parameter recovery operator `B = M_TM⁺ ∘ M_TM : M →L[𝕜] M`. -/
noncomputable def modelRecoveryOp (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) : M →L[𝕜] M :=
  LTM_plus.comp (blockTM L)

/-- Data insufficiency operator `P_N = I_M - B : M →L[𝕜] M`. -/
noncomputable def dataInsufficiencyOp (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) : M →L[𝕜] M :=
  ContinuousLinearMap.id 𝕜 M - modelRecoveryOp L LTM_plus

/-- GAD parameter error operator `E_θ = [[P_N, -A], [0, I_U]] : M ⊕₂ U →L[𝕜] M ⊕₂ U`. -/
noncomputable def gadErrorOp (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) : WithLp 2 (M × U) →L[𝕜] WithLp 2 (M × U) :=
  ofBlocks (dataInsufficiencyOp L LTM_plus) (-aliasingOp L LTM_plus) 0
    (ContinuousLinearMap.id 𝕜 U)

/-- Inferred full parameter vector `θ̂ = (M_TM⁺ y_T, 0) : M ⊕₂ U`. -/
noncomputable def inferredParam (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) (θ : WithLp 2 (M × U)) : WithLp 2 (M × U) :=
  inlL 𝕜 M U (LTM_plus (L θ).fst)

theorem aliasingOp_def (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) : aliasingOp L LTM_plus = LTM_plus.comp (blockTU L) := rfl

theorem modelRecoveryOp_def (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) : modelRecoveryOp L LTM_plus = LTM_plus.comp (blockTM L) := rfl

theorem dataInsufficiencyOp_def (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) :
    dataInsufficiencyOp L LTM_plus =
      ContinuousLinearMap.id 𝕜 M - modelRecoveryOp L LTM_plus := rfl

theorem gadErrorOp_def (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) :
    gadErrorOp L LTM_plus =
      ofBlocks (dataInsufficiencyOp L LTM_plus) (-aliasingOp L LTM_plus) 0
        (ContinuousLinearMap.id 𝕜 U) := rfl

theorem inferredParam_def (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) (θ : WithLp 2 (M × U)) :
    inferredParam L LTM_plus θ = inlL 𝕜 M U (LTM_plus (L θ).fst) := rfl

@[simp, grind =]
theorem aliasingOp_apply (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) (y : U) :
    aliasingOp L LTM_plus y = LTM_plus (blockTU L y) := rfl

@[simp, grind =]
theorem modelRecoveryOp_apply (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) (x : M) :
    modelRecoveryOp L LTM_plus x = LTM_plus (blockTM L x) := rfl

@[simp, grind =]
theorem dataInsufficiencyOp_apply (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) (x : M) :
    dataInsufficiencyOp L LTM_plus x = x - LTM_plus (blockTM L x) := rfl

/-- Submultiplicative upper bound `‖A‖ ≤ ‖M_TM⁺‖ * ‖M_TU‖`. -/
theorem norm_aliasingOp_le (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) :
    ‖aliasingOp L LTM_plus‖ ≤ ‖LTM_plus‖ * ‖blockTU L‖ :=
  ContinuousLinearMap.opNorm_comp_le LTM_plus (blockTU L)

/-- Modeled inferred parameter equation `θ̂_M = B θ_M + A θ_U`. -/
theorem inferredParam_fst_eq (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) (θ : WithLp 2 (M × U)) :
    (inferredParam L LTM_plus θ).fst =
      modelRecoveryOp L LTM_plus θ.fst + aliasingOp L LTM_plus θ.snd := by
  rw [inferredParam_def, inlL_fst, block_fst_apply, map_add, modelRecoveryOp_apply,
    aliasingOp_apply]

/-- Unmodeled component of the inferred parameter vector vanishes: `θ̂_U = 0`. -/
@[simp]
theorem inferredParam_snd_eq (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) (θ : WithLp 2 (M × U)) :
    (inferredParam L LTM_plus θ).snd = 0 := rfl

/-- Fundamental GAD parameter error identity `θ - θ̂ = E_θ θ`. -/
theorem sub_inferredParam_eq_gadErrorOp (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) (θ : WithLp 2 (M × U)) :
    θ - inferredParam L LTM_plus θ = gadErrorOp L LTM_plus θ := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change θ.fst - (inferredParam L LTM_plus θ).fst = (gadErrorOp L LTM_plus θ).fst
    rw [inferredParam_fst_eq, gadErrorOp_def, ofBlocks_apply_fst, dataInsufficiencyOp_apply,
      modelRecoveryOp_apply, aliasingOp_apply, neg_apply]
    abel
  · change θ.snd - (inferredParam L LTM_plus θ).snd = (gadErrorOp L LTM_plus θ).snd
    rw [inferredParam_snd_eq, sub_zero, gadErrorOp_def, ofBlocks_apply_snd]
    simp

/-- GAD signal error identity `y - ŷ = M (E_θ θ)`. -/
theorem signal_sub_inferred_eq (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) (θ : WithLp 2 (M × U)) :
    L θ - L (inferredParam L LTM_plus θ) = L (gadErrorOp L LTM_plus θ) := by
  rw [← map_sub, sub_inferredParam_eq_gadErrorOp]

/-- GAD squared risk identity `‖y - ŷ‖² = ‖M (E_θ θ)‖²`. -/
theorem sq_norm_signal_sub_inferred_eq (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) (θ : WithLp 2 (M × U)) :
    ‖L θ - L (inferredParam L LTM_plus θ)‖ ^ 2 = ‖L (gadErrorOp L LTM_plus θ)‖ ^ 2 := by
  rw [signal_sub_inferred_eq]

/-- GAD operator-norm signal error bound `‖y - ŷ‖ ≤ ‖M‖ ‖E_θ‖ ‖θ‖`. -/
theorem norm_signal_sub_inferred_le (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) (θ : WithLp 2 (M × U)) :
    ‖L θ - L (inferredParam L LTM_plus θ)‖ ≤ ‖L‖ * ‖gadErrorOp L LTM_plus‖ * ‖θ‖ := by
  rw [signal_sub_inferred_eq]
  calc ‖L (gadErrorOp L LTM_plus θ)‖
      ≤ ‖L‖ * ‖gadErrorOp L LTM_plus θ‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (‖gadErrorOp L LTM_plus‖ * ‖θ‖) :=
        mul_le_mul_of_nonneg_left ((gadErrorOp L LTM_plus).le_opNorm θ) (norm_nonneg L)
    _ = ‖L‖ * ‖gadErrorOp L LTM_plus‖ * ‖θ‖ := by ring

/-- GAD squared risk bound `‖y - ŷ‖² ≤ ‖M‖² ‖E_θ‖² ‖θ‖²`. -/
theorem sq_norm_signal_sub_inferred_le (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) (θ : WithLp 2 (M × U)) :
    ‖L θ - L (inferredParam L LTM_plus θ)‖ ^ 2 ≤
      ‖L‖ ^ 2 * ‖gadErrorOp L LTM_plus‖ ^ 2 * ‖θ‖ ^ 2 := by
  have h := norm_signal_sub_inferred_le L LTM_plus θ
  have hsq : ‖L θ - L (inferredParam L LTM_plus θ)‖ ^ 2 ≤
      (‖L‖ * ‖gadErrorOp L LTM_plus‖ * ‖θ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  calc ‖L θ - L (inferredParam L LTM_plus θ)‖ ^ 2
      ≤ (‖L‖ * ‖gadErrorOp L LTM_plus‖ * ‖θ‖) ^ 2 := hsq
    _ = ‖L‖ ^ 2 * ‖gadErrorOp L LTM_plus‖ ^ 2 * ‖θ‖ ^ 2 := by ring

end GADOperators

/-! ### 3. Three-Way Orthogonality and Data Insufficiency Projection -/

section ProjectionAndGeometry

variable {𝕜 M U T V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup M] [InnerProductSpace 𝕜 M]
  [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  [NormedAddCommGroup T] [InnerProductSpace 𝕜 T]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- When `M_TM⁺` is a Moore–Penrose inverse of `M_TM`, `P_N x ∈ ker(M_TM)`. -/
theorem dataInsufficiencyOp_mem_ker (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    {LTM_plus : T →L[𝕜] M}
    (hmp : LinearMap.IsMoorePenroseInverse (blockTM L : M →ₗ[𝕜] T) (LTM_plus : T →ₗ[𝕜] M))
    (x : M) :
    dataInsufficiencyOp L LTM_plus x ∈ LinearMap.ker (blockTM L : M →ₗ[𝕜] T) := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, dataInsufficiencyOp_apply, map_sub]
  exact sub_eq_zero.mpr (hmp.apply_apply_apply x).symm

/-- Every `z ∈ ker(M_TM)` is fixed by `P_N`. -/
theorem dataInsufficiencyOp_eq_self_of_mem_ker (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) {x : M} (hx : x ∈ LinearMap.ker (blockTM L : M →ₗ[𝕜] T)) :
    dataInsufficiencyOp L LTM_plus x = x := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
  simp only [dataInsufficiencyOp_apply, hx, map_zero, sub_zero]

/-- When `M_TM⁺` is a Moore–Penrose inverse of `M_TM`, `range(M_TM⁺) ≤ ker(M_TM)ᗮ`. -/
theorem range_pinv_le_ker_orthogonal (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    {LTM_plus : T →L[𝕜] M}
    (hmp : LinearMap.IsMoorePenroseInverse (blockTM L : M →ₗ[𝕜] T) (LTM_plus : T →ₗ[𝕜] M)) :
    LinearMap.range (LTM_plus : T →ₗ[𝕜] M) ≤ (LinearMap.ker (blockTM L : M →ₗ[𝕜] T))ᗮ := by
  rintro _ ⟨y, rfl⟩
  rw [Submodule.mem_orthogonal]
  intro z hz
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hz
  have hy := hmp.apply_apply_apply' y
  have hsym := hmp.isSymmetric_comp' z (LTM_plus y)
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at hy hsym
  change ⟪z, LTM_plus y⟫_𝕜 = 0
  rw [← hy, ← hsym, hz, map_zero, inner_zero_left]

/-- Aliasing perturbations `A θ_U` always lie in `range(M_TM⁺)`. -/
theorem range_aliasingOp_le_range_pinv (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (LTM_plus : T →L[𝕜] M) :
    LinearMap.range (aliasingOp L LTM_plus : U →ₗ[𝕜] M) ≤ LinearMap.range (LTM_plus : T →ₗ[𝕜] M) :=
  fun _ ⟨y, hy⟩ ↦ ⟨blockTU L y, hy⟩

/-- Orthogonality between data insufficiency `P_N θ_M` and generalized aliasing `A θ_U` in `M`. -/
theorem inner_dataInsufficiencyOp_aliasingOp_eq_zero
    (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) {LTM_plus : T →L[𝕜] M}
    (hmp : LinearMap.IsMoorePenroseInverse (blockTM L : M →ₗ[𝕜] T) (LTM_plus : T →ₗ[𝕜] M))
    (x : M) (y : U) :
    ⟪dataInsufficiencyOp L LTM_plus x, aliasingOp L LTM_plus y⟫_𝕜 = 0 := by
  have hker := dataInsufficiencyOp_mem_ker L hmp x
  have horth := range_pinv_le_ker_orthogonal L hmp ⟨blockTU L y, rfl⟩
  rw [Submodule.mem_orthogonal] at horth
  exact horth (dataInsufficiencyOp L LTM_plus x) hker

/-- Three-way pairwise orthogonality of the GAD components `(P_N θ_M, 0)`, `(-A θ_U, 0)`, and
`(0, θ_U)` in `M ⊕₂ U`. -/
theorem gadErrorOp_components_pairwise_orthogonal
    (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) {LTM_plus : T →L[𝕜] M}
    (hmp : LinearMap.IsMoorePenroseInverse (blockTM L : M →ₗ[𝕜] T) (LTM_plus : T →ₗ[𝕜] M))
    (θ : WithLp 2 (M × U)) :
    ⟪inlL 𝕜 M U (dataInsufficiencyOp L LTM_plus θ.fst),
      inlL 𝕜 M U (-aliasingOp L LTM_plus θ.snd)⟫_𝕜 = 0 ∧
    ⟪inlL 𝕜 M U (dataInsufficiencyOp L LTM_plus θ.fst), inrL 𝕜 M U θ.snd⟫_𝕜 = 0 ∧
    ⟪inlL 𝕜 M U (-aliasingOp L LTM_plus θ.snd), inrL 𝕜 M U θ.snd⟫_𝕜 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [WithLp.prod_inner_apply, inlL_apply, inner_zero_right, add_zero,
      inner_neg_right, inner_dataInsufficiencyOp_aliasingOp_eq_zero L hmp, neg_zero]
  · simp [WithLp.prod_inner_apply]
  · simp [WithLp.prod_inner_apply]

/-- Pythagorean squared-norm decomposition of `E_θ θ`:
`‖E_θ θ‖² = ‖P_N θ_M‖² + ‖A θ_U‖² + ‖θ_U‖²`. -/
theorem sq_norm_gadErrorOp_apply (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    {LTM_plus : T →L[𝕜] M}
    (hmp : LinearMap.IsMoorePenroseInverse (blockTM L : M →ₗ[𝕜] T) (LTM_plus : T →ₗ[𝕜] M))
    (θ : WithLp 2 (M × U)) :
    ‖gadErrorOp L LTM_plus θ‖ ^ 2 =
      ‖dataInsufficiencyOp L LTM_plus θ.fst‖ ^ 2 +
        ‖aliasingOp L LTM_plus θ.snd‖ ^ 2 + ‖θ.snd‖ ^ 2 := by
  have horth : ⟪dataInsufficiencyOp L LTM_plus θ.fst, -aliasingOp L LTM_plus θ.snd⟫_𝕜 = 0 := by
    rw [inner_neg_right, inner_dataInsufficiencyOp_aliasingOp_eq_zero L hmp, neg_zero]
  have hfst : ‖dataInsufficiencyOp L LTM_plus θ.fst + (-aliasingOp L LTM_plus θ.snd)‖ ^ 2 =
      ‖dataInsufficiencyOp L LTM_plus θ.fst‖ ^ 2 + ‖aliasingOp L LTM_plus θ.snd‖ ^ 2 := by
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (dataInsufficiencyOp L LTM_plus θ.fst) (-aliasingOp L LTM_plus θ.snd) horth
    simpa only [sq, norm_neg] using hp
  rw [gadErrorOp_def, WithLp.prod_norm_sq_eq_of_L2, ofBlocks_apply_fst, ofBlocks_apply_snd]
  change ‖dataInsufficiencyOp L LTM_plus θ.fst + (-aliasingOp L LTM_plus θ.snd)‖ ^ 2 +
      ‖(0 : M →L[𝕜] U) θ.fst + ContinuousLinearMap.id 𝕜 U θ.snd‖ ^ 2 =
    ‖dataInsufficiencyOp L LTM_plus θ.fst‖ ^ 2 + ‖aliasingOp L LTM_plus θ.snd‖ ^ 2 + ‖θ.snd‖ ^ 2
  rw [hfst]
  simp

/-- Data insufficiency `P_N` is idempotent when `M_TM⁺` is a Moore–Penrose inverse. -/
theorem dataInsufficiencyOp_idempotent (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    {LTM_plus : T →L[𝕜] M}
    (hmp : LinearMap.IsMoorePenroseInverse (blockTM L : M →ₗ[𝕜] T) (LTM_plus : T →ₗ[𝕜] M)) :
    (dataInsufficiencyOp L LTM_plus).comp (dataInsufficiencyOp L LTM_plus) =
      dataInsufficiencyOp L LTM_plus := by
  ext x
  exact dataInsufficiencyOp_eq_self_of_mem_ker L LTM_plus (dataInsufficiencyOp_mem_ker L hmp x)

/-- Data insufficiency `P_N` is symmetric when `M_TM⁺` is a Moore–Penrose inverse. -/
theorem isSymmetric_dataInsufficiencyOp (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    {LTM_plus : T →L[𝕜] M}
    (hmp : LinearMap.IsMoorePenroseInverse (blockTM L : M →ₗ[𝕜] T) (LTM_plus : T →ₗ[𝕜] M)) :
    (dataInsufficiencyOp L LTM_plus : M →ₗ[𝕜] M).IsSymmetric := by
  intro x y
  change ⟪x - LTM_plus (blockTM L x), y⟫_𝕜 = ⟪x, y - LTM_plus (blockTM L y)⟫_𝕜
  rw [inner_sub_left, inner_sub_right]
  congr 1
  exact hmp.isSymmetric_comp' x y

/-- The range of `P_N` is precisely `ker(M_TM)`. -/
theorem range_dataInsufficiencyOp_eq_ker (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    {LTM_plus : T →L[𝕜] M}
    (hmp : LinearMap.IsMoorePenroseInverse (blockTM L : M →ₗ[𝕜] T) (LTM_plus : T →ₗ[𝕜] M)) :
    LinearMap.range (dataInsufficiencyOp L LTM_plus : M →ₗ[𝕜] M) =
      LinearMap.ker (blockTM L : M →ₗ[𝕜] T) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact dataInsufficiencyOp_mem_ker L hmp x
  · intro x hx
    exact ⟨x, dataInsufficiencyOp_eq_self_of_mem_ker L LTM_plus hx⟩

/-- When `M_TM⁺` is a Moore–Penrose pseudoinverse and `ker(M_TM)` admits an orthogonal projection,
`P_N = I_M - M_TM⁺ M_TM` is the orthogonal projection onto `ker(M_TM)`. -/
theorem dataInsufficiencyOp_eq_starProjection_ker
    (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) {LTM_plus : T →L[𝕜] M}
    (hmp : LinearMap.IsMoorePenroseInverse (blockTM L : M →ₗ[𝕜] T) (LTM_plus : T →ₗ[𝕜] M))
    [(LinearMap.ker (blockTM L : M →ₗ[𝕜] T)).HasOrthogonalProjection] :
    dataInsufficiencyOp L LTM_plus =
      (LinearMap.ker (blockTM L : M →ₗ[𝕜] T)).starProjection := by
  ext x
  have horth : x - dataInsufficiencyOp L LTM_plus x ∈
      (LinearMap.ker (blockTM L : M →ₗ[𝕜] T))ᗮ := by
    have hdiff : x - dataInsufficiencyOp L LTM_plus x = LTM_plus (blockTM L x) := by
      simp [dataInsufficiencyOp_apply]
    rw [hdiff]
    exact range_pinv_le_ker_orthogonal L hmp ⟨blockTM L x, rfl⟩
  exact (Submodule.eq_starProjection_of_mem_orthogonal
    (dataInsufficiencyOp_mem_ker L hmp x) horth).symm

/-- Canonical Hilbert-space Moore–Penrose instantiation: when `M` and `T` are complete and
`range(M_TM)` is closed, the canonical bounded Moore–Penrose inverse `(blockTM L).moorePenrose`
turns `P_N` into `ker(M_TM).starProjection`. -/
theorem dataInsufficiencyOp_moorePenrose_eq_starProjection_ker [CompleteSpace M] [CompleteSpace T]
    (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    (hclosed : IsClosed ((blockTM L).range : Set T))
    [(LinearMap.ker (blockTM L : M →ₗ[𝕜] T)).HasOrthogonalProjection] :
    dataInsufficiencyOp L ((blockTM L).moorePenrose hclosed) =
      (LinearMap.ker (blockTM L : M →ₗ[𝕜] T)).starProjection :=
  dataInsufficiencyOp_eq_starProjection_ker L
    ((blockTM L).isMoorePenroseInverse_moorePenrose hclosed)

/-- The induced operator norm of `P_N` is bounded above by `1`. -/
theorem norm_dataInsufficiencyOp_le_one (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    {LTM_plus : T →L[𝕜] M}
    (hmp : LinearMap.IsMoorePenroseInverse (blockTM L : M →ₗ[𝕜] T) (LTM_plus : T →ₗ[𝕜] M))
    [(LinearMap.ker (blockTM L : M →ₗ[𝕜] T)).HasOrthogonalProjection] :
    ‖dataInsufficiencyOp L LTM_plus‖ ≤ 1 := by
  rw [dataInsufficiencyOp_eq_starProjection_ker L hmp]
  exact Submodule.starProjection_norm_le _

/-- When `M_TM` is injective, `P_N = 0` and `‖P_N‖ = 0`. -/
theorem norm_dataInsufficiencyOp_eq_zero_of_injective
    (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) {LTM_plus : T →L[𝕜] M}
    (hmp : LinearMap.IsMoorePenroseInverse (blockTM L : M →ₗ[𝕜] T) (LTM_plus : T →ₗ[𝕜] M))
    (hinj : Function.Injective (blockTM L)) :
    dataInsufficiencyOp L LTM_plus = 0 ∧ ‖dataInsufficiencyOp L LTM_plus‖ = 0 := by
  have hzero : dataInsufficiencyOp L LTM_plus = 0 := by
    ext x
    have hmem := dataInsufficiencyOp_mem_ker L hmp x
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
    exact hinj (hmem.trans (map_zero (blockTM L)).symm)
  exact ⟨hzero, by rw [hzero, norm_zero]⟩

/-- When `M_TM` is not injective, `‖P_N‖ = 1`. -/
theorem norm_dataInsufficiencyOp_eq_one_of_not_injective
    (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)) {LTM_plus : T →L[𝕜] M}
    (hmp : LinearMap.IsMoorePenroseInverse (blockTM L : M →ₗ[𝕜] T) (LTM_plus : T →ₗ[𝕜] M))
    [(LinearMap.ker (blockTM L : M →ₗ[𝕜] T)).HasOrthogonalProjection]
    (hnot : ¬ Function.Injective (blockTM L)) :
    ‖dataInsufficiencyOp L LTM_plus‖ = 1 := by
  have hker : LinearMap.ker (blockTM L : M →ₗ[𝕜] T) ≠ ⊥ := by
    intro hbot
    exact hnot ((LinearMap.ker_eq_bot (f := (blockTM L : M →ₗ[𝕜] T))).mp hbot)
  rw [dataInsufficiencyOp_eq_starProjection_ker L hmp]
  exact Submodule.norm_starProjection _ hker

/-- Combined dichotomy for the data insufficiency operator norm: `‖P_N‖ ≤ 1`, with `P_N = 0` when
`M_TM` is injective and `‖P_N‖ = 1` otherwise. -/
theorem norm_dataInsufficiencyOp_dichotomy (L : WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V))
    {LTM_plus : T →L[𝕜] M}
    (hmp : LinearMap.IsMoorePenroseInverse (blockTM L : M →ₗ[𝕜] T) (LTM_plus : T →ₗ[𝕜] M))
    [(LinearMap.ker (blockTM L : M →ₗ[𝕜] T)).HasOrthogonalProjection] :
    ‖dataInsufficiencyOp L LTM_plus‖ ≤ 1 ∧
      (Function.Injective (blockTM L) →
        dataInsufficiencyOp L LTM_plus = 0 ∧ ‖dataInsufficiencyOp L LTM_plus‖ = 0) ∧
      (¬ Function.Injective (blockTM L) → ‖dataInsufficiencyOp L LTM_plus‖ = 1) :=
  ⟨norm_dataInsufficiencyOp_le_one L hmp,
    norm_dataInsufficiencyOp_eq_zero_of_injective L hmp,
    norm_dataInsufficiencyOp_eq_one_of_not_injective L hmp⟩

/-- Norm of the model insufficiency operator `I_U`: equals `1` if `U` is nontrivial. -/
theorem norm_modelInsufficiencyOp_eq_one {U' : Type*}
    [NormedAddCommGroup U'] [InnerProductSpace 𝕜 U'] [Nontrivial U'] :
    ‖ContinuousLinearMap.id 𝕜 U'‖ = 1 :=
  ContinuousLinearMap.norm_id

/-- Norm of the model insufficiency operator `I_U` vanishes when `U = {0}`. -/
theorem norm_modelInsufficiencyOp_eq_zero {U' : Type*}
    [NormedAddCommGroup U'] [InnerProductSpace 𝕜 U'] [Subsingleton U'] :
    ‖ContinuousLinearMap.id 𝕜 U'‖ = 0 :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x ↦ by
    simp [Subsingleton.elim x 0]) (norm_nonneg _)

end ProjectionAndGeometry

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-degenerate block operator on `ℝ² ⊕₂ ℝ¹ → ℝ¹ ⊕₂ ℝ¹` with rank-deficient design
block `M_TM(x₀, x₁) = x₀` and nonzero aliasing block `M_TU(u) = 2u`, verifying joint
satisfiability of the GAD Moore–Penrose hypotheses, nonzero data insufficiency `‖P_N‖ = 1`, and
three-way Pythagorean norm decomposition. -/
theorem exists_gad_block_moorePenrose_witness :
    ∃ (L : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (LTM_plus : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      LinearMap.IsMoorePenroseInverse
        (blockTM L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
        (LTM_plus : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
      ‖dataInsufficiencyOp L LTM_plus‖ = 1 ∧
      aliasingOp L LTM_plus ≠ 0 ∧
      ∀ θ, ‖gadErrorOp L LTM_plus θ‖ ^ 2 =
        ‖dataInsufficiencyOp L LTM_plus θ.fst‖ ^ 2 +
          ‖aliasingOp L LTM_plus θ.snd‖ ^ 2 + ‖θ.snd‖ ^ 2 := by
  let LTM_lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun _ ↦ x 0)
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective 2; ext; simp
      map_smul' := fun c x ↦ by apply WithLp.ofLp_injective 2; ext; simp }
  let LTM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toLinearMap := LTM_lin
      cont := LTM_lin.continuous_of_finiteDimensional }
  let LTU : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let L : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    ofBlocks LTM LTU 0 0
  have hclosed : IsClosed ((blockTM L).range : Set (EuclideanSpace ℝ (Fin 1))) :=
    (Submodule.isClosed_of_finiteDimensional _)
  let LTM_plus := (blockTM L).moorePenrose hclosed
  have hmp := (blockTM L).isMoorePenroseInverse_moorePenrose hclosed
  have hnot_inj : ¬ Function.Injective (blockTM L) := by
    intro hinj
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hx0 : blockTM L x = blockTM L 0 := by
      rw [blockTM_ofBlocks, map_zero]
      apply WithLp.ofLp_injective 2
      ext
      simp [LTM, LTM_lin, x]
    have hx_eq : x = 0 := hinj hx0
    have h1 : x 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrFun (congrArg WithLp.ofLp hx_eq) 1
    simp [x] at h1
  have hnorm_PN : ‖dataInsufficiencyOp L LTM_plus‖ = 1 :=
    norm_dataInsufficiencyOp_eq_one_of_not_injective L hmp hnot_inj
  have hA_ne : aliasingOp L LTM_plus ≠ 0 := by
    intro hzero
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    have hAu : aliasingOp L LTM_plus u = 0 := congrArg (fun f ↦ f u) hzero
    have hLTMu : blockTM L (aliasingOp L LTM_plus u) = 0 := by
      rw [hAu, map_zero]
    have htu : blockTU L u = LTU u := by rw [blockTU_ofBlocks]
    have hmem : blockTU L u ∈ (blockTM L).range := by
      rw [htu]
      refine ⟨WithLp.toLp 2 ![2, 0], ?_⟩
      rw [blockTM_ofBlocks]
      apply WithLp.ofLp_injective 2
      ext
      simp [LTM, LTM_lin, LTU, u]
    have hrec : blockTM L (LTM_plus (blockTU L u)) = blockTU L u :=
      (blockTM L).apply_moorePenrose_of_mem_range hclosed hmem
    rw [aliasingOp_apply] at hLTMu
    rw [hLTMu, htu] at hrec
    have hc : (0 : EuclideanSpace ℝ (Fin 1)) 0 = (LTU u) 0 :=
      congrFun (congrArg WithLp.ofLp hrec) 0
    simp [LTU, u] at hc
  exact ⟨L, LTM_plus, hmp, hnorm_PN, hA_ne, fun θ ↦ sq_norm_gadErrorOp_apply L hmp θ⟩

end NonVacuityWitness

end Papers.arxiv_2408_08294
