module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Fuentes Valenzuela, Robin Brown,
   Marco Pavone, "Decentralized Implicit Differentiation", arXiv:2403.01260 (v1),
   https://arxiv.org/abs/2403.01260. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.FiaccoSensitivity

/-!
# Separable Constraint-Coupled Optimization Problems and Canonical `ParametricNLP` Bridges

Problem formulation and canonical `Optimization.ParametricNLP` bridges for `arXiv:2403.01260v1`
(*Decentralized Implicit Differentiation*):

1. **Block Euclidean projections and embeddings**: continuous linear projections and embeddings
   connecting global primal vectors `EuclideanSpace ℝ (Sigma ιVar)`, global parameter vectors
   `EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)`, and augmented local subproblem parameter
   vectors `EuclideanSpace ℝ (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq)`.
2. **Separable constraint-coupled problem**: `SeparableCoupledNLP`, local constraint sets
   `localConstraintSet`, partially dualized `coupledLagrangian` and `subproblemObjective`,
   independent subproblem minimization equivalence, centralized `toGlobalNLP`, augmented subproblem
   `subproblemNLP`, and exact Lagrangian additivity across subproblems.

## Main declarations

- `Papers.«arxiv-2403.01260».globalPrimalProj`,
  `Papers.«arxiv-2403.01260».globalPrimalEmbed`,
  `Papers.«arxiv-2403.01260».globalPrimalAssemble`,
  `Papers.«arxiv-2403.01260».localParamProj`,
  `Papers.«arxiv-2403.01260».couplParamProj`,
  `Papers.«arxiv-2403.01260».augLocalParam`,
  `Papers.«arxiv-2403.01260».thetaToAugMatrix`.
- `Papers.«arxiv-2403.01260».SeparableCoupledNLP`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.localConstraintSet`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.subproblemObjective`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.coupledLagrangian`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.isMinOn_coupledLagrangian_iff_forall_subproblem`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.toGlobalNLP`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.subproblemNLP`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.toGlobalNLP_lagrangian_eq_sum_subproblemNLP`.

## Source correspondence

- `body/2.ProblemStatement.tex`:
  - Problem 1 (`\label{pbm:CCOP}`): `SeparableCoupledNLP`, `localConstraintSet`, `toGlobalNLP`.
  - Section II-B (`\label{sec:decentralized_diff}`), coupled Lagrangian, independent subproblem
    minimization (`\label{eq:subpb_xi}`), and augmented subproblem parameters:
    `subproblemObjective`, `coupledLagrangian`,
    `isMinOn_coupledLagrangian_iff_forall_subproblem`, `augLocalParam`, `subproblemNLP`,
    `toGlobalNLP_lagrangian_eq_sum_subproblemNLP`.
-/

@[expose] public section

namespace Papers.arxiv_2403_01260

open Filter Set Matrix Optimization
open scoped Topology BigOperators InnerProductSpace ContDiff

/-! ### 1. Block Euclidean Coordinate Projections and Embeddings -/

section BlockEuclidean

/-- Continuous linear projection extracting subproblem `i`'s primal vector from a global primal
vector in `EuclideanSpace ℝ (Sigma ιVar)`. -/
def globalPrimalProj {ιSub : Type*} {ιVar : ιSub → Type*} (i : ιSub) :
    EuclideanSpace ℝ (Sigma ιVar) →L[ℝ] EuclideanSpace ℝ (ιVar i) where
  toFun x := WithLp.toLp 2 fun k ↦ x.ofLp ⟨i, k⟩
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k ↦ PiLp.continuous_apply 2 (fun _ : Sigma ιVar ↦ ℝ) ⟨i, k⟩)

@[simp, grind =] theorem globalPrimalProj_ofLp {ιSub : Type*} {ιVar : ιSub → Type*} (i : ιSub)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (k : ιVar i) :
    (globalPrimalProj i x).ofLp k = x.ofLp ⟨i, k⟩ := rfl

/-- Continuous linear zero-extension embedding subproblem `i`'s primal vector into the global primal
space `EuclideanSpace ℝ (Sigma ιVar)`. -/
def globalPrimalEmbed {ιSub : Type*} {ιVar : ιSub → Type*} [DecidableEq ιSub] (i : ιSub) :
    EuclideanSpace ℝ (ιVar i) →L[ℝ] EuclideanSpace ℝ (Sigma ιVar) where
  toFun u := WithLp.toLp 2 fun p ↦ if h : p.1 = i then u.ofLp (h ▸ p.2) else 0
  map_add' u v := by ext ⟨i', k⟩; by_cases h : i' = i <;> simp [h]
  map_smul' c u := by ext ⟨i', k⟩; by_cases h : i' = i <;> simp [h]
  cont := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun ⟨i', k⟩ ↦ by
    by_cases h : i' = i
    · subst h; simpa using PiLp.continuous_apply 2 _ k
    · simpa [h] using continuous_const

@[simp] theorem globalPrimalEmbed_ofLp_same {ιSub : Type*} {ιVar : ιSub → Type*} [DecidableEq ιSub]
    (i : ιSub) (u : EuclideanSpace ℝ (ιVar i)) (k : ιVar i) :
    (globalPrimalEmbed i u).ofLp ⟨i, k⟩ = u.ofLp k := by
  change (if h : i = i then u.ofLp (h ▸ k) else 0) = u.ofLp k
  simp

theorem globalPrimalEmbed_ofLp_ne {ιSub : Type*} {ιVar : ιSub → Type*} [DecidableEq ιSub]
    {i i' : ιSub} (hne : i' ≠ i) (u : EuclideanSpace ℝ (ιVar i)) (k : ιVar i') :
    (globalPrimalEmbed i u).ofLp ⟨i', k⟩ = 0 := by
  change (if h : i' = i then u.ofLp (h ▸ k) else 0) = 0
  simp [hne]

@[simp] theorem globalPrimalProj_embed_same {ιSub : Type*} {ιVar : ιSub → Type*} [DecidableEq ιSub]
    (i : ιSub) (u : EuclideanSpace ℝ (ιVar i)) :
    globalPrimalProj i (globalPrimalEmbed i u) = u := by
  ext k; simp

theorem globalPrimalProj_embed_ne {ιSub : Type*} {ιVar : ιSub → Type*} [DecidableEq ιSub]
    {i i' : ιSub} (hne : i' ≠ i) (u : EuclideanSpace ℝ (ιVar i)) :
    globalPrimalProj i' (globalPrimalEmbed i u) = 0 := by
  ext k; simp [globalPrimalEmbed_ofLp_ne hne]

/-- Assemble a family of local primal vectors into a global primal vector. -/
def globalPrimalAssemble {ιSub : Type*} {ιVar : ιSub → Type*}
    (xs : ∀ i, EuclideanSpace ℝ (ιVar i)) : EuclideanSpace ℝ (Sigma ιVar) :=
  WithLp.toLp 2 fun p ↦ (xs p.1).ofLp p.2

@[simp, grind =] theorem globalPrimalAssemble_ofLp {ιSub : Type*} {ιVar : ιSub → Type*}
    (xs : ∀ i, EuclideanSpace ℝ (ιVar i)) (i : ιSub) (k : ιVar i) :
    (globalPrimalAssemble xs).ofLp ⟨i, k⟩ = (xs i).ofLp k := rfl

@[simp] theorem globalPrimalProj_assemble {ιSub : Type*} {ιVar : ιSub → Type*}
    (xs : ∀ i, EuclideanSpace ℝ (ιVar i)) (i : ιSub) :
    globalPrimalProj i (globalPrimalAssemble xs) = xs i := by
  ext k; rfl

theorem sum_globalPrimalEmbed_proj {ιSub : Type*} {ιVar : ιSub → Type*}
    [Fintype ιSub] [DecidableEq ιSub] (x : EuclideanSpace ℝ (Sigma ιVar)) :
    ∑ i : ιSub, globalPrimalEmbed i (globalPrimalProj i x) = x := by
  ext ⟨i₀, k₀⟩
  have hsum : (∑ i : ιSub, globalPrimalEmbed i (globalPrimalProj i x)).ofLp =
      ∑ i : ιSub, (globalPrimalEmbed i (globalPrimalProj i x)).ofLp :=
    map_sum (WithLp.addEquiv 2 (∀ p : Sigma ιVar, ℝ)) _ _
  rw [hsum, Finset.sum_apply, Finset.sum_eq_single i₀]
  · simp
  · intro i _ hne; exact globalPrimalEmbed_ofLp_ne hne.symm _ _
  · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

/-- Continuous linear projection extracting subproblem `i`'s local parameter vector `θ_i` from the
global parameter vector `θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)`. -/
def localParamProj {ιSub ιCouplParam : Type*} {ιParam : ιSub → Type*} (i : ιSub) :
    EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) →L[ℝ] EuclideanSpace ℝ (ιParam i) where
  toFun θ := WithLp.toLp 2 fun s ↦ θ.ofLp (Sum.inl ⟨i, s⟩)
  map_add' _ _ := by ext s; rfl
  map_smul' _ _ := by ext s; rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun s ↦
      PiLp.continuous_apply 2 (fun _ : Sigma ιParam ⊕ ιCouplParam ↦ ℝ) (Sum.inl ⟨i, s⟩))

@[simp, grind =] theorem localParamProj_ofLp {ιSub ιCouplParam : Type*} {ιParam : ιSub → Type*}
    (i : ιSub) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) (s : ιParam i) :
    (localParamProj i θ).ofLp s = θ.ofLp (Sum.inl ⟨i, s⟩) := rfl

/-- Continuous linear projection extracting the coupling parameter vector `θ_c` from the global
parameter vector `θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)`. -/
def couplParamProj {ιSub ιCouplParam : Type*} {ιParam : ιSub → Type*} :
    EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) →L[ℝ] EuclideanSpace ℝ ιCouplParam where
  toFun θ := WithLp.toLp 2 fun sc ↦ θ.ofLp (Sum.inr sc)
  map_add' _ _ := by ext sc; rfl
  map_smul' _ _ := by ext sc; rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun sc ↦ PiLp.continuous_apply 2 _ (Sum.inr sc))

@[simp, grind =] theorem couplParamProj_ofLp {ιSub ιCouplParam : Type*} {ιParam : ιSub → Type*}
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) (sc : ιCouplParam) :
    (couplParamProj θ).ofLp sc = θ.ofLp (Sum.inr sc) := rfl

/-- Assemble local parameter vectors `(θ_i)` and coupling parameter `θ_c` into a global parameter
vector `θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)`. -/
def globalParamAssemble {ιSub ιCouplParam : Type*} {ιParam : ιSub → Type*}
    (θLoc : ∀ i, EuclideanSpace ℝ (ιParam i)) (θc : EuclideanSpace ℝ ιCouplParam) :
    EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) :=
  WithLp.toLp 2 (Sum.elim (fun p ↦ (θLoc p.1).ofLp p.2) (fun sc ↦ θc.ofLp sc))

@[simp] theorem localParamProj_assemble {ιSub ιCouplParam : Type*} {ιParam : ιSub → Type*}
    (θLoc : ∀ i, EuclideanSpace ℝ (ιParam i)) (θc : EuclideanSpace ℝ ιCouplParam) (i : ιSub) :
    localParamProj i (globalParamAssemble θLoc θc) = θLoc i := by
  ext s; rfl

@[simp] theorem couplParamProj_assemble {ιSub ιCouplParam : Type*} {ιParam : ιSub → Type*}
    (θLoc : ∀ i, EuclideanSpace ℝ (ιParam i)) (θc : EuclideanSpace ℝ ιCouplParam) :
    couplParamProj (globalParamAssemble θLoc θc) = θc := by
  ext sc; rfl

/-- Continuous linear projection extracting `θ_i` from the augmented local parameter vector
`θBar_i : EuclideanSpace ℝ (ιP ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq)`. -/
def augParamLocProj {ιP ιCouplParam ιCouplEq ιCouplIneq : Type*} :
    EuclideanSpace ℝ (ιP ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq) →L[ℝ] EuclideanSpace ℝ ιP where
  toFun θb := WithLp.toLp 2 fun s ↦ θb.ofLp (Sum.inl s)
  map_add' _ _ := by ext s; rfl
  map_smul' _ _ := by ext s; rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun s ↦ PiLp.continuous_apply 2 _ (Sum.inl s))

@[simp, grind =] theorem augParamLocProj_ofLp {ιP ιCouplParam ιCouplEq ιCouplIneq : Type*}
    (θb : EuclideanSpace ℝ (ιP ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq)) (s : ιP) :
    (augParamLocProj θb).ofLp s = θb.ofLp (Sum.inl s) := rfl

/-- Continuous linear projection extracting `θ_c` from the augmented local parameter vector
`θBar_i : EuclideanSpace ℝ (ιP ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq)`. -/
def augParamCouplProj {ιP ιCouplParam ιCouplEq ιCouplIneq : Type*} :
    EuclideanSpace ℝ (ιP ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq) →L[ℝ]
      EuclideanSpace ℝ ιCouplParam where
  toFun θb := WithLp.toLp 2 fun sc ↦ θb.ofLp (Sum.inr (Sum.inl sc))
  map_add' _ _ := by ext sc; rfl
  map_smul' _ _ := by ext sc; rfl
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun sc ↦ PiLp.continuous_apply 2 _ (Sum.inr (Sum.inl sc)))

@[simp, grind =] theorem augParamCouplProj_ofLp {ιP ιCouplParam ιCouplEq ιCouplIneq : Type*}
    (θb : EuclideanSpace ℝ (ιP ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq)) (sc : ιCouplParam) :
    (augParamCouplProj θb).ofLp sc = θb.ofLp (Sum.inr (Sum.inl sc)) := rfl

/-- Continuous linear projection extracting the equality multiplier copy `ν` from `θBar_i`. -/
def augParamNuProj {ιP ιCouplParam ιCouplEq ιCouplIneq : Type*} :
    EuclideanSpace ℝ (ιP ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq) →L[ℝ] (ιCouplEq → ℝ) where
  toFun θb j := θb.ofLp (Sum.inr (Sum.inr (Sum.inl j)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (Sum.inr (Sum.inr (Sum.inl j)))

@[simp, grind =] theorem augParamNuProj_apply {ιP ιCouplParam ιCouplEq ιCouplIneq : Type*}
    (θb : EuclideanSpace ℝ (ιP ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq)) (j : ιCouplEq) :
    augParamNuProj θb j = θb.ofLp (Sum.inr (Sum.inr (Sum.inl j))) := rfl

/-- Continuous linear projection extracting the inequality multiplier copy `λ` from `θBar_i`. -/
def augParamLamProj {ιP ιCouplParam ιCouplEq ιCouplIneq : Type*} :
    EuclideanSpace ℝ (ιP ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq) →L[ℝ] (ιCouplIneq → ℝ) where
  toFun θb r := θb.ofLp (Sum.inr (Sum.inr (Sum.inr r)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun r ↦ PiLp.continuous_apply 2 _ (Sum.inr (Sum.inr (Sum.inr r)))

@[simp, grind =] theorem augParamLamProj_apply {ιP ιCouplParam ιCouplEq ιCouplIneq : Type*}
    (θb : EuclideanSpace ℝ (ιP ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq)) (r : ιCouplIneq) :
    augParamLamProj θb r = θb.ofLp (Sum.inr (Sum.inr (Sum.inr r))) := rfl

/-- Construct the augmented local parameter vector `θBar_i = [θ_i, θ_c, ν, λ]` from global parameter
`θ` and coupling dual multipliers `(ν, lam)`. -/
def augLocalParam {ιSub ιCouplParam ιCouplEq ιCouplIneq : Type*} {ιParam : ιSub → Type*}
    (i : ιSub) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    EuclideanSpace ℝ (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq) :=
  WithLp.toLp 2 (Sum.elim (fun s ↦ θ.ofLp (Sum.inl ⟨i, s⟩))
    (Sum.elim (fun sc ↦ θ.ofLp (Sum.inr sc)) (Sum.elim ν lam)))

@[simp] theorem augParamLocProj_augLocalParam {ιSub ιCouplParam ιCouplEq ιCouplIneq : Type*}
    {ιParam : ιSub → Type*} (i : ιSub) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    augParamLocProj (augLocalParam i θ ν lam) = localParamProj i θ := by
  ext s; rfl

@[simp] theorem augParamCouplProj_augLocalParam {ιSub ιCouplParam ιCouplEq ιCouplIneq : Type*}
    {ιParam : ιSub → Type*} (i : ιSub) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    augParamCouplProj (augLocalParam i θ ν lam) = couplParamProj θ := by
  ext sc; rfl

@[simp] theorem augParamNuProj_augLocalParam {ιSub ιCouplParam ιCouplEq ιCouplIneq : Type*}
    {ιParam : ιSub → Type*} (i : ιSub) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    augParamNuProj (augLocalParam i θ ν lam) = ν := rfl

@[simp] theorem augParamLamProj_augLocalParam {ιSub ιCouplParam ιCouplEq ιCouplIneq : Type*}
    {ιParam : ιSub → Type*} (i : ιSub) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    augParamLamProj (augLocalParam i θ ν lam) = lam := rfl

@[simp] theorem augLocalParam_ofLp_inl {ιSub ιCouplParam ιCouplEq ιCouplIneq : Type*}
    {ιParam : ιSub → Type*} (i : ιSub) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) (s : ιParam i) :
    (augLocalParam i θ ν lam).ofLp (Sum.inl s) = θ.ofLp (Sum.inl ⟨i, s⟩) := rfl

@[simp] theorem augLocalParam_ofLp_inr_inl {ιSub ιCouplParam ιCouplEq ιCouplIneq : Type*}
    {ιParam : ιSub → Type*} (i : ιSub) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) (sc : ιCouplParam) :
    (augLocalParam i θ ν lam).ofLp (Sum.inr (Sum.inl sc)) = θ.ofLp (Sum.inr sc) := rfl

@[simp] theorem augLocalParam_ofLp_inr_inr_inl {ιSub ιCouplParam ιCouplEq ιCouplIneq : Type*}
    {ιParam : ιSub → Type*} (i : ιSub) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) (jc : ιCouplEq) :
    (augLocalParam i θ ν lam).ofLp (Sum.inr (Sum.inr (Sum.inl jc))) = ν jc := rfl

@[simp] theorem augLocalParam_ofLp_inr_inr_inr {ιSub ιCouplParam ιCouplEq ιCouplIneq : Type*}
    {ιParam : ιSub → Type*} (i : ιSub) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) (rc : ιCouplIneq) :
    (augLocalParam i θ ν lam).ofLp (Sum.inr (Sum.inr (Sum.inr rc))) = lam rc := rfl

/-- Selection matrix mapping global parameter variations `dθ` (`Sigma ιParam ⊕ ιCouplParam`) into
the `(θ_i, θ_c, 0, 0)` block of subproblem `i`'s augmented parameter space. -/
def thetaToAugMatrix {ιSub ιCouplParam ιCouplEq ιCouplIneq : Type*} {ιParam : ιSub → Type*}
    [DecidableEq ιSub] [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam] (i : ιSub) :
    Matrix (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq) (Sigma ιParam ⊕ ιCouplParam) ℝ :=
  Matrix.of fun r c ↦ (match r, c with
    | Sum.inl s, Sum.inl ⟨i', s'⟩ => if h : i' = i then if h ▸ s' = s then 1 else 0 else 0
    | Sum.inr (Sum.inl sc), Sum.inr sc' => if sc' = sc then 1 else 0
    | _, _ => 0)

@[simp] theorem thetaToAugMatrix_mulVec {ιSub ιCouplParam ιCouplEq ιCouplIneq : Type*}
    {ιParam : ιSub → Type*} [Fintype ιSub] [DecidableEq ιSub]
    [∀ i, Fintype (ιParam i)] [∀ i, DecidableEq (ιParam i)]
    [Fintype ιCouplParam] [DecidableEq ιCouplParam]
    (i : ιSub) (v : (Sigma ιParam ⊕ ιCouplParam) → ℝ) :
    (thetaToAugMatrix (ιCouplEq := ιCouplEq) (ιCouplIneq := ιCouplIneq) i).mulVec v =
      Sum.elim (fun s ↦ v (Sum.inl ⟨i, s⟩))
        (Sum.elim (fun sc ↦ v (Sum.inr sc)) (Sum.elim 0 0)) := by
  ext (s | sc | jc | rc)
  · simp only [Matrix.mulVec, dotProduct, thetaToAugMatrix, Matrix.of_apply, Fintype.sum_sum_type,
      Fintype.sum_sigma, Sum.elim_inl]
    have h2 : (∑ x : ιCouplParam, (0 : ℝ) * v (Sum.inr x)) = 0 := by simp
    rw [h2, add_zero, Finset.sum_eq_single i]
    · simp only [↓reduceDIte]
      rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hs'; simp [hs']
      · intro hm; exact absurd (Finset.mem_univ s) hm
    · intro i' _ hi'; simp [hi']
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · simp [Matrix.mulVec, dotProduct, thetaToAugMatrix, Fintype.sum_sum_type]
  · simp [Matrix.mulVec, dotProduct, thetaToAugMatrix]
  · simp [Matrix.mulVec, dotProduct, thetaToAugMatrix]

end BlockEuclidean

/-! ### 2. Separable Constraint-Coupled Problem and Canonical `ParametricNLP` Bridges -/

/-- A separable constraint-coupled parametric nonlinear optimization problem over subproblem index
type `ιSub`: each subproblem `i : ιSub` has local primal variable `x_i : EuclideanSpace ℝ (ιVar i)`,
local parameter `θ_i : EuclideanSpace ℝ (ιParam i)`, local objective `localObj i`, local equality
and inequality constraints `localEqCon i` and `localIneqCon i` defining `C_i(θ_i)`, and separable
summands `couplEqTerm i` and `couplIneqTerm i` contributing to the global coupling constraints
`∑ i, H_i(x_i, θ_c) = 0` and `∑ i, F_i(x_i, θ_c) ≤ 0`. -/
@[ext]
structure SeparableCoupledNLP (ιSub : Type*) (ιVar ιParam : ιSub → Type*) (ιCouplParam : Type*)
    (ιLocEq ιLocIneq : ιSub → Type*) (ιCouplEq ιCouplIneq : Type*) where
  /-- Subproblem objective function `f_i^0(x_i, θ_i)`. -/
  localObj : ∀ i : ιSub, EuclideanSpace ℝ (ιVar i) → EuclideanSpace ℝ (ιParam i) → ℝ
  /-- Subproblem local equality constraints `h_{i,j}(x_i, θ_i) = 0`. -/
  localEqCon : ∀ i : ιSub, ιLocEq i → EuclideanSpace ℝ (ιVar i) → EuclideanSpace ℝ (ιParam i) → ℝ
  /-- Subproblem local inequality constraints `g_{i,r}(x_i, θ_i) ≤ 0`. -/
  localIneqCon :
    ∀ i : ιSub, ιLocIneq i → EuclideanSpace ℝ (ιVar i) → EuclideanSpace ℝ (ιParam i) → ℝ
  /-- Subproblem summands `H_{i,j}(x_i, θ_c)` of the coupling equality constraints. -/
  couplEqTerm : ∀ i : ιSub, ιCouplEq → EuclideanSpace ℝ (ιVar i) → EuclideanSpace ℝ ιCouplParam → ℝ
  /-- Subproblem summands `F_{i,r}(x_i, θ_c)` of the coupling inequality constraints. -/
  couplIneqTerm :
    ∀ i : ιSub, ιCouplIneq → EuclideanSpace ℝ (ιVar i) → EuclideanSpace ℝ ιCouplParam → ℝ

namespace SeparableCoupledNLP

section Formulations
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}

/-- Local constraint set `C_i(θ_i) = {x_i | h_i(x_i, θ_i) = 0 ∧ g_i(x_i, θ_i) ≤ 0}` of subproblem
`i` at local parameter `θi`. -/
def localConstraintSet (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq
    ιCouplEq ιCouplIneq) (i : ιSub) (θi : EuclideanSpace ℝ (ιParam i)) :
    Set (EuclideanSpace ℝ (ιVar i)) :=
  {xi | (∀ j, P.localEqCon i j xi θi = 0) ∧ (∀ r, P.localIneqCon i r xi θi ≤ 0)}

@[simp, grind =] theorem mem_localConstraintSet_iff
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    {i : ιSub} {θi : EuclideanSpace ℝ (ιParam i)} {xi : EuclideanSpace ℝ (ιVar i)} :
    xi ∈ P.localConstraintSet i θi ↔
      (∀ j, P.localEqCon i j xi θi = 0) ∧ (∀ r, P.localIneqCon i r xi θi ≤ 0) := Iff.rfl

/-- Augmented objective `f_i^0(x_i, θ_i) + νᵀ H_i(x_i, θ_c) + λᵀ F_i(x_i, θ_c)` of subproblem `i`
obtained after dualizing only the coupling constraints. -/
def subproblemObjective [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (i : ιSub) (xi : EuclideanSpace ℝ (ιVar i)) (θi : EuclideanSpace ℝ (ιParam i))
    (θc : EuclideanSpace ℝ ιCouplParam) (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) : ℝ :=
  P.localObj i xi θi + (∑ j, ν j * P.couplEqTerm i j xi θc) +
    (∑ r, lam r * P.couplIneqTerm i r xi θc)

@[simp, grind =] theorem subproblemObjective_apply [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (i : ιSub) (xi : EuclideanSpace ℝ (ιVar i)) (θi : EuclideanSpace ℝ (ιParam i))
    (θc : EuclideanSpace ℝ ιCouplParam) (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.subproblemObjective i xi θi θc ν lam = P.localObj i xi θi +
      (∑ j, ν j * P.couplEqTerm i j xi θc) + (∑ r, lam r * P.couplIneqTerm i r xi θc) := rfl

/-- Partially dualized Lagrangian `∑ i, (f_i^0(x_i, θ_i) + νᵀ H_i(x_i, θ_c) + λᵀ F_i(x_i, θ_c))`
dualizing only the coupling constraints. -/
def coupledLagrangian [Fintype ιSub] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) : ℝ :=
  ∑ i : ιSub, P.subproblemObjective i (globalPrimalProj i x) (localParamProj i θ)
    (couplParamProj θ) ν lam

@[simp, grind =] theorem coupledLagrangian_apply [Fintype ιSub] [Fintype ιCouplEq]
    [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.coupledLagrangian x θ ν lam = ∑ i : ιSub, P.subproblemObjective i
      (globalPrimalProj i x) (localParamProj i θ) (couplParamProj θ) ν lam := rfl

/-- Separable subproblem minimization equivalence: for fixed coupling multipliers `(ν, lam)`, a
product-feasible global vector `x₀` minimizes `coupledLagrangian` over
`{x | ∀ i, x_i ∈ C_i(θ_i)}` if and only if each component `x_{0,i}` independently minimizes
`subproblemObjective i` over `C_i(θ_i)`. -/
theorem isMinOn_coupledLagrangian_iff_forall_subproblem [Fintype ιSub] [Fintype ιCouplEq]
    [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hx₀ : ∀ i, globalPrimalProj i x₀ ∈ P.localConstraintSet i (localParamProj i θ))
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    IsMinOn (fun x ↦ P.coupledLagrangian x θ ν lam)
      {x | ∀ i, globalPrimalProj i x ∈ P.localConstraintSet i (localParamProj i θ)} x₀ ↔
      ∀ i, IsMinOn (fun xi ↦ P.subproblemObjective i xi (localParamProj i θ)
        (couplParamProj θ) ν lam) (P.localConstraintSet i (localParamProj i θ))
        (globalPrimalProj i x₀) := by
  classical
  refine ⟨fun hmin i xi hxi ↦ ?_, fun hsub x hx ↦ ?_⟩
  · let xAlt := globalPrimalAssemble fun i' ↦ if h : i' = i then h ▸ xi else globalPrimalProj i' x₀
    have hxAlt : ∀ i', globalPrimalProj i' xAlt ∈ P.localConstraintSet i' (localParamProj i' θ) :=
      fun i' ↦ by
        rw [globalPrimalProj_assemble]
        by_cases h : i' = i
        · subst h; simpa using hxi
        · simp [h, hx₀ i']
    have hle : P.coupledLagrangian x₀ θ ν lam ≤ P.coupledLagrangian xAlt θ ν lam := hmin hxAlt
    simp only [coupledLagrangian_apply] at hle
    have hdiff : ∀ i' ∈ Finset.univ.erase i,
        P.subproblemObjective i' (globalPrimalProj i' xAlt) (localParamProj i' θ)
          (couplParamProj θ) ν lam =
        P.subproblemObjective i' (globalPrimalProj i' x₀) (localParamProj i' θ)
          (couplParamProj θ) ν lam := fun i' hi' ↦ by
      have hne : i' ≠ i := Finset.ne_of_mem_erase hi'
      simp [xAlt, hne]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Finset.sum_congr rfl hdiff] at hle
    have hi_eq : globalPrimalProj i xAlt = xi := by simp [xAlt]
    rw [hi_eq] at hle
    exact le_of_add_le_add_right hle
  · exact Finset.sum_le_sum fun i _ ↦ hsub i (hx i)

/-- Centralized global `Optimization.ParametricNLP` representation of a `SeparableCoupledNLP`, with
decision vector `EuclideanSpace ℝ (Sigma ιVar)`, parameter vector
`EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)`, equality constraints `Sigma ιLocEq ⊕ ιCouplEq`, and
inequality constraints `Sigma ιLocIneq ⊕ ιCouplIneq`. -/
def toGlobalNLP [Fintype ιSub]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq) :
    ParametricNLP (EuclideanSpace ℝ (Sigma ιVar))
      (EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
      (Sigma ιLocEq ⊕ ιCouplEq) (Sigma ιLocIneq ⊕ ιCouplIneq) where
  obj x θ := ∑ i : ιSub, P.localObj i (globalPrimalProj i x) (localParamProj i θ)
  eqCon := Sum.elim
    (fun p x θ ↦ P.localEqCon p.1 p.2 (globalPrimalProj p.1 x) (localParamProj p.1 θ))
    (fun j x θ ↦ ∑ i : ιSub, P.couplEqTerm i j (globalPrimalProj i x) (couplParamProj θ))
  ineqCon := Sum.elim
    (fun p x θ ↦ P.localIneqCon p.1 p.2 (globalPrimalProj p.1 x) (localParamProj p.1 θ))
    (fun r x θ ↦ ∑ i : ιSub, P.couplIneqTerm i r (globalPrimalProj i x) (couplParamProj θ))

@[simp, grind =] theorem toGlobalNLP_obj [Fintype ιSub]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    P.toGlobalNLP.obj x θ = ∑ i : ιSub, P.localObj i (globalPrimalProj i x) (localParamProj i θ) :=
  rfl

@[simp, grind =] theorem toGlobalNLP_eqCon_inl [Fintype ιSub]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (p : Sigma ιLocEq) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    P.toGlobalNLP.eqCon (Sum.inl p) x θ =
      P.localEqCon p.1 p.2 (globalPrimalProj p.1 x) (localParamProj p.1 θ) := rfl

@[simp, grind =] theorem toGlobalNLP_eqCon_inr [Fintype ιSub]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (j : ιCouplEq) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    P.toGlobalNLP.eqCon (Sum.inr j) x θ =
      ∑ i : ιSub, P.couplEqTerm i j (globalPrimalProj i x) (couplParamProj θ) := rfl

@[simp, grind =] theorem toGlobalNLP_ineqCon_inl [Fintype ιSub]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (p : Sigma ιLocIneq) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    P.toGlobalNLP.ineqCon (Sum.inl p) x θ =
      P.localIneqCon p.1 p.2 (globalPrimalProj p.1 x) (localParamProj p.1 θ) := rfl

@[simp, grind =] theorem toGlobalNLP_ineqCon_inr [Fintype ιSub]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (r : ιCouplIneq) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    P.toGlobalNLP.ineqCon (Sum.inr r) x θ =
      ∑ i : ιSub, P.couplIneqTerm i r (globalPrimalProj i x) (couplParamProj θ) := rfl

/-- Augmented local subproblem `Optimization.ParametricNLP` for subproblem `i`, treating the
augmented local parameter `θBar_i = [θ_i, θ_c, ν, λ]` as independent subproblem parameters. -/
def subproblemNLP [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (i : ιSub) :
    ParametricNLP (EuclideanSpace ℝ (ιVar i))
      (EuclideanSpace ℝ (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq))
      (ιLocEq i) (ιLocIneq i) where
  obj xi θb := P.subproblemObjective i xi (augParamLocProj θb) (augParamCouplProj θb)
    (augParamNuProj θb) (augParamLamProj θb)
  eqCon j xi θb := P.localEqCon i j xi (augParamLocProj θb)
  ineqCon r xi θb := P.localIneqCon i r xi (augParamLocProj θb)

@[simp, grind =] theorem subproblemNLP_obj [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (i : ιSub) (xi : EuclideanSpace ℝ (ιVar i))
    (θb : EuclideanSpace ℝ (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq)) :
    (P.subproblemNLP i).obj xi θb = P.subproblemObjective i xi (augParamLocProj θb)
      (augParamCouplProj θb) (augParamNuProj θb) (augParamLamProj θb) := rfl

@[simp, grind =] theorem subproblemNLP_eqCon [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (i : ιSub) (j : ιLocEq i) (xi : EuclideanSpace ℝ (ιVar i))
    (θb : EuclideanSpace ℝ (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq)) :
    (P.subproblemNLP i).eqCon j xi θb = P.localEqCon i j xi (augParamLocProj θb) := rfl

@[simp, grind =] theorem subproblemNLP_ineqCon [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (i : ιSub) (r : ιLocIneq i) (xi : EuclideanSpace ℝ (ιVar i))
    (θb : EuclideanSpace ℝ (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq)) :
    (P.subproblemNLP i).ineqCon r xi θb = P.localIneqCon i r xi (augParamLocProj θb) := rfl

@[simp] theorem subproblemNLP_feasibleSet_augLocalParam [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (i : ιSub) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    (P.subproblemNLP i).feasibleSet (augLocalParam i θ ν lam) =
      P.localConstraintSet i (localParamProj i θ) := by
  ext xi; simp [ParametricNLP.mem_feasibleSet_iff]

/-- Exact Lagrangian additivity: the centralized Lagrangian of `P.toGlobalNLP` equals the sum over
all subproblems `i : ιSub` of the local Lagrangians `(P.subproblemNLP i).lagrangian` evaluated at
the augmented local parameters `augLocalParam i θ ν lam`. -/
theorem toGlobalNLP_lagrangian_eq_sum_subproblemNLP [Fintype ιSub] [∀ i, Fintype (ιLocEq i)]
    [∀ i, Fintype (ιLocIneq i)] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.toGlobalNLP.lagrangian x θ (Sum.elim (Sigma.uncurry νLoc) ν)
        (Sum.elim (Sigma.uncurry lamLoc) lam) =
      ∑ i : ιSub, (P.subproblemNLP i).lagrangian (globalPrimalProj i x)
        (augLocalParam i θ ν lam) (νLoc i) (lamLoc i) := by
  simp only [ParametricNLP.lagrangian_apply, toGlobalNLP_obj, toGlobalNLP_eqCon_inl,
    toGlobalNLP_eqCon_inr, toGlobalNLP_ineqCon_inl, toGlobalNLP_ineqCon_inr,
    subproblemNLP_obj, subproblemNLP_eqCon, subproblemNLP_ineqCon, subproblemObjective_apply,
    augParamLocProj_augLocalParam, augParamCouplProj_augLocalParam,
    augParamNuProj_augLocalParam, augParamLamProj_augLocalParam,
    Fintype.sum_sum_type, Fintype.sum_sigma, Sum.elim_inl, Sum.elim_inr]
  dsimp only [Sigma.uncurry]
  have heq_comm : (∑ jc : ιCouplEq, ν jc *
        ∑ i : ιSub, P.couplEqTerm i jc (globalPrimalProj i x) (couplParamProj θ)) =
      ∑ i : ιSub, ∑ jc : ιCouplEq,
        ν jc * P.couplEqTerm i jc (globalPrimalProj i x) (couplParamProj θ) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have hineq_comm : (∑ rc : ιCouplIneq, lam rc *
        ∑ i : ιSub, P.couplIneqTerm i rc (globalPrimalProj i x) (couplParamProj θ)) =
      ∑ i : ιSub, ∑ rc : ιCouplIneq,
        lam rc * P.couplIneqTerm i rc (globalPrimalProj i x) (couplParamProj θ) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [heq_comm, hineq_comm]
  simp only [Finset.sum_add_distrib]
  abel

end Formulations

end SeparableCoupledNLP

end Papers.arxiv_2403_01260
