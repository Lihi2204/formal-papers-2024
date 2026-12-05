module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2404_00864.FisherBartlett

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Identified Parameter Coordinates, Joint Score/Hessian, and Strict Positive Definiteness

Constructs the canonical free-entry coordinate space `ConvTParamIdx ι` for the identified
convolution-$t$ parameter $\theta = (\mu, \Xi, \nu)$ (symmetric positive definite diagonal blocks
$\Xi_{kk}$), establishes exact joint Fréchet derivatives of the log-likelihood and score
(`hasFDerivAt_convTLogLikParam`, `hasFDerivAt_scoreTheta`), proves the full Bartlett identity and
score-covariance equality for `fisherThetaMatrix`, and proves strict positive definiteness
`posDef_fisherThetaMatrix`.

## Main declarations
* `XiParamIdx`, `ConvTParamIdx`, `unpackXi`, `packXi`, `xiUnpackMat`, `paramMu`, `paramXi`,
  `paramNu`, `packConvTParam`, `IsValidConvTParam`, `isOpen_isValidConvTParam`, `convTLogLikParam`
* `scoreTheta`, `inner_scoreTheta_eq`, `hasFDerivAt_convTLogLikParam`, `hessThetaMatrix`,
  `hasFDerivAt_scoreTheta`, `continuousOn_scoreTheta`, `continuousOn_hessThetaMatrix`
* `fisherThetaMatrix`, `isSymm_fisherThetaMatrix`, `fisherXi_identified_block_eq`,
  `integrable_scoreTheta`, `integral_scoreTheta_eq_zero`, `integrable_vecMulVec_scoreTheta`,
  `integral_vecMulVec_scoreTheta_eq_fisherThetaMatrix`, `memLp_scoreTheta_two`,
  `covMatrix_map_scoreTheta_eq_fisherThetaMatrix`, `integrable_hessThetaMatrix`,
  `integral_hessThetaMatrix_eq_neg_fisherThetaMatrix`, `posDef_fisherThetaMatrix`
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Matrix Kronecker BigOperators Topology

namespace Papers.arxiv_2404_00864

/-! ### 1. Identified Parameter Coordinates (`ConvTParamIdx`) -/

section ParamCoordsBasic
variable {κ : Type*} (ι : κ → Type*)
local notation "Σι" => (k : κ) × ι k
local notation "EucΞ" => EuclideanSpace ℝ ((k : κ) × ι k)
local notation "MatΞ" => Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ

/-- Free-entry index type for an identified scale matrix $\Xi$ with symmetric diagonal blocks
$\Xi_{kk}$ and unrestricted off-diagonal blocks $\Xi_{kl}$ ($k \neq l$). -/
abbrev XiParamIdx :=
  ((k : κ) × Sym2 (ι k)) ⊕ { p : ((k : κ) × ι k) × ((k : κ) × ι k) // p.1.1 ≠ p.2.1 }

/-- Canonical free-entry index type for the identified parameter $\theta = (\mu, \Xi, \nu)$. -/
abbrev ConvTParamIdx := ((k : κ) × ι k) ⊕ XiParamIdx ι ⊕ κ

/-- Canonical `DecidableEq` witness for `ConvTParamIdx ι`, assembled in two steps so typeclass
synthesis stays within default `synthInstance.maxSize`. -/
@[instance_reducible] def decidableEqConvTParamIdx [DecidableEq κ] [∀ k, DecidableEq (ι k)] :
    DecidableEq (ConvTParamIdx ι) :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ inferInstance inferInstance)
local notation "EucParam" => EuclideanSpace ℝ (ConvTParamIdx ι)

/-- Unpack free scale coordinates `v : XiParamIdx ι → ℝ` into a matrix with symmetric diagonal
blocks. -/
def unpackXi [DecidableEq κ] (v : XiParamIdx ι → ℝ) : MatΞ := Matrix.of fun p q =>
  if h : p.1 = q.1 then v (Sum.inl ⟨p.1, s(p.2, h ▸ q.2)⟩) else v (Sum.inr ⟨(p, q), h⟩)
theorem unpackXi_def [DecidableEq κ] (v : XiParamIdx ι → ℝ) :
    unpackXi ι v = Matrix.of fun p q => if h : p.1 = q.1 then
      v (Sum.inl ⟨p.1, s(p.2, h ▸ q.2)⟩) else v (Sum.inr ⟨(p, q), h⟩) := by rfl
theorem unpackXi_apply_eq [DecidableEq κ] (v : XiParamIdx ι → ℝ) {p q : Σι} (h : p.1 = q.1) :
    unpackXi ι v p q = v (Sum.inl ⟨p.1, s(p.2, h ▸ q.2)⟩) := by
  rw [unpackXi_def, Matrix.of_apply, dite_eq_left h]
@[simp] theorem unpackXi_apply_diag [DecidableEq κ] (v : XiParamIdx ι → ℝ) (k : κ) (i j : ι k) :
    unpackXi ι v ⟨k, i⟩ ⟨k, j⟩ = v (Sum.inl ⟨k, s(i, j)⟩) := by
  simpa using unpackXi_apply_eq ι v (p := ⟨k, i⟩) (q := ⟨k, j⟩) rfl
theorem unpackXi_apply_ne [DecidableEq κ] (v : XiParamIdx ι → ℝ) {p q : Σι} (h : p.1 ≠ q.1) :
    unpackXi ι v p q = v (Sum.inr ⟨(p, q), h⟩) := by
  rw [unpackXi_def, Matrix.of_apply, dite_eq_right h]
theorem unpackXi_add [DecidableEq κ] (v w : XiParamIdx ι → ℝ) :
    unpackXi ι (v + w) = unpackXi ι v + unpackXi ι w := by
  ext p q; by_cases h : p.1 = q.1 <;> simp [unpackXi_apply_eq, unpackXi_apply_ne, h]
theorem unpackXi_smul [DecidableEq κ] (c : ℝ) (v : XiParamIdx ι → ℝ) :
    unpackXi ι (c • v) = c • unpackXi ι v := by
  ext p q; by_cases h : p.1 = q.1 <;> simp [unpackXi_apply_eq, unpackXi_apply_ne, h]
theorem unpackXi_zero [DecidableEq κ] : unpackXi ι 0 = 0 := by
  ext p q; by_cases h : p.1 = q.1 <;> simp [unpackXi_apply_eq, unpackXi_apply_ne, h]

/-- Symmetrized packing map from an arbitrary scale matrix to free coordinates
`XiParamIdx ι → ℝ`. -/
def packXi (Ξ : MatΞ) : XiParamIdx ι → ℝ
  | Sum.inl ⟨k, s⟩ =>
      Sym2.lift ⟨fun i j => (Ξ ⟨k, i⟩ ⟨k, j⟩ + Ξ ⟨k, j⟩ ⟨k, i⟩) / 2, fun i j => by ring⟩ s
  | Sum.inr ⟨(p, q), _⟩ => Ξ p q
@[simp] theorem packXi_inl (Ξ : MatΞ) (k : κ) (i j : ι k) :
    packXi ι Ξ (Sum.inl ⟨k, s(i, j)⟩) = (Ξ ⟨k, i⟩ ⟨k, j⟩ + Ξ ⟨k, j⟩ ⟨k, i⟩) / 2 := by rfl
@[simp] theorem packXi_inr (Ξ : MatΞ) (p q : Σι) (h : p.1 ≠ q.1) :
    packXi ι Ξ (Sum.inr ⟨(p, q), h⟩) = Ξ p q := by rfl
@[simp] theorem packXi_unpackXi [DecidableEq κ] (v : XiParamIdx ι → ℝ) :
    packXi ι (unpackXi ι v) = v := by
  funext idx; rcases idx with ⟨k, s⟩ | ⟨⟨p, q⟩, h⟩
  · exact Sym2.ind (fun i j => by simp only [packXi_inl, unpackXi_apply_diag, Sym2.eq_swap]; ring) s
  · rw [packXi_inr, unpackXi_apply_ne ι v h]

/-- Extract the location parameter $\mu$ from identified coordinates $\theta$. -/
def paramMu (θ : EucParam) : EucΞ := WithLp.toLp 2 fun p => θ (Sum.inl p)
theorem paramMu_def (θ : EucParam) : paramMu ι θ = WithLp.toLp 2 fun p => θ (Sum.inl p) := by rfl
@[simp] theorem paramMu_apply (θ : EucParam) (p : Σι) : paramMu ι θ p = θ (Sum.inl p) := by rfl
/-- Extract the identified scale matrix $\Xi$ (with symmetric diagonal blocks) from $\theta$. -/
def paramXi [DecidableEq κ] (θ : EucParam) : MatΞ :=
  unpackXi ι fun idx => θ (Sum.inr (Sum.inl idx))
theorem paramXi_def [DecidableEq κ] (θ : EucParam) :
    paramXi ι θ = unpackXi ι fun idx => θ (Sum.inr (Sum.inl idx)) := by rfl
/-- Extract the degrees-of-freedom vector $\nu$ from $\theta$. -/
def paramNu (θ : EucParam) : κ → ℝ := fun k => θ (Sum.inr (Sum.inr k))
theorem paramNu_def (θ : EucParam) : paramNu ι θ = fun k => θ (Sum.inr (Sum.inr k)) := by rfl
@[simp] theorem paramNu_apply (θ : EucParam) (k : κ) :
    paramNu ι θ k = θ (Sum.inr (Sum.inr k)) := by rfl
/-- Pack $(\mu, \Xi, \nu)$ into identified parameter coordinates $\theta \in \mathrm{EucParam}$. -/
def packConvTParam (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) : EucParam :=
  WithLp.toLp 2 (Sum.elim μ.ofLp (Sum.elim (packXi ι Ξ) ν))
theorem packConvTParam_def (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) :
    packConvTParam ι μ Ξ ν = WithLp.toLp 2 (Sum.elim μ.ofLp (Sum.elim (packXi ι Ξ) ν)) := by rfl
@[simp] theorem paramMu_packConvTParam (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) :
    paramMu ι (packConvTParam ι μ Ξ ν) = μ := by ext p; simp [packConvTParam_def]
@[simp] theorem paramNu_packConvTParam (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) :
    paramNu ι (packConvTParam ι μ Ξ ν) = ν := by ext k; simp [packConvTParam_def]
@[simp] theorem packConvTParam_unpack [DecidableEq κ] (θ : EucParam) :
    packConvTParam ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) = θ := by
  ext idx; rcases idx with _ | _ | _ <;> simp [packConvTParam_def, paramXi_def]

end ParamCoordsBasic

section ParamCoords
open scoped Matrix.Norms.L2Operator
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
local notation "Σι" => (k : κ) × ι k
local notation "EucΞ" => EuclideanSpace ℝ ((k : κ) × ι k)
local notation "MatΞ" => Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ
local notation "EucParam" => EuclideanSpace ℝ (ConvTParamIdx ι)

theorem isSymm_subBlock_unpackXi (v : XiParamIdx ι → ℝ) (k : κ) :
    (subBlock (unpackXi ι v) k k).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, subBlock_apply, Sym2.eq_swap]
theorem unpackXi_packXi {Ξ : MatΞ} (hsym : ∀ k, (subBlock Ξ k k).IsSymm) :
    unpackXi ι (packXi ι Ξ) = Ξ := by
  ext ⟨a, i⟩ ⟨b, j⟩; by_cases h : a = b
  · subst h
    have hij : Ξ ⟨a, j⟩ ⟨a, i⟩ = Ξ ⟨a, i⟩ ⟨a, j⟩ := by
      simpa [Matrix.transpose_apply, subBlock_apply] using congrFun (congrFun (hsym a) i) j
    rw [unpackXi_apply_diag, packXi_inl, hij]; ring
  · rw [unpackXi_apply_ne ι _ h, packXi_inr]
private def unpackXiLinear : (XiParamIdx ι → ℝ) →ₗ[ℝ] MatΞ :=
  ⟨⟨unpackXi ι, unpackXi_add ι⟩, fun c v => by simpa using unpackXi_smul ι c v⟩

/-- Constant matrix representing the linear map `v ↦ (unpackXi ι v).vec`. -/
def xiUnpackMat : Matrix (Σι × Σι) (XiParamIdx ι) ℝ :=
  Matrix.of fun u idx => (unpackXi ι (Pi.single idx 1)).vec u
omit [Fintype κ] [∀ k, Fintype (ι k)] in
theorem xiUnpackMat_def :
    xiUnpackMat ι = Matrix.of fun u idx => (unpackXi ι (Pi.single idx 1)).vec u := by rfl
theorem xiUnpackMat_mulVec (v : XiParamIdx ι → ℝ) : xiUnpackMat ι *ᵥ v = (unpackXi ι v).vec := by
  let L : (XiParamIdx ι → ℝ) →ₗ[ℝ] (Σι × Σι → ℝ) :=
    (Matrix.vecLinearEquiv ℝ Σι Σι).toLinearMap.comp (unpackXiLinear ι)
  have hv : v = ∑ idx : XiParamIdx ι, v idx • Pi.single idx (1 : ℝ) := by
    ext idx; simp [Finset.sum_apply, Pi.single_apply]
  ext u
  rw [show (unpackXi ι v).vec u = L v u by simp [L, unpackXiLinear, Matrix.coe_vecLinearEquiv]]
  conv_rhs => rw [hv, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    xiUnpackMat_def, Matrix.of_apply, L, unpackXiLinear, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.coe_vecLinearEquiv, mul_comm]
theorem xiDiagSymmProjMatrix_mul_xiUnpackMat :
    xiDiagSymmProjMatrix ι * xiUnpackMat ι = xiUnpackMat ι := by
  ext u idx
  have hfix := (xiDiagSymmProjMatrix_mulVec_eq_self_iff ι _).mpr
    ((mem_xiDiagSymmSubspace_iff ι).mpr (isSymm_subBlock_unpackXi ι (Pi.single idx 1)))
  rw [Matrix.coe_vecLinearEquiv] at hfix
  simpa only [Matrix.mul_apply, xiUnpackMat_def, Matrix.of_apply, Matrix.mulVec, dotProduct] using
    congrFun hfix u
omit [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
theorem dotProduct_vec_eq_trace (M N : MatΞ) : M.vec ⬝ᵥ N.vec = (Mᵀ * N).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, Matrix.vec, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
theorem dotProduct_xiUnpackMat_transpose_mulVec (M : MatΞ) (v : XiParamIdx ι → ℝ) :
    ((xiUnpackMat ι)ᵀ *ᵥ M.vec) ⬝ᵥ v = (Mᵀ * unpackXi ι v).trace := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
    xiUnpackMat_mulVec, dotProduct_vec_eq_trace]

/-- Continuous linear map extracting $\mu$ from $\theta$. -/
def paramMuCLM : EucParam →L[ℝ] EucΞ := LinearMap.toContinuousLinearMap
  ⟨⟨paramMu ι, fun _ _ => by ext p; simp⟩, fun _ _ => by ext p; simp⟩
omit [∀ k, DecidableEq (ι k)] in
@[simp] theorem paramMuCLM_apply (θ : EucParam) : paramMuCLM ι θ = paramMu ι θ := by rfl
theorem isSymm_subBlock_paramXi (θ : EucParam) (k : κ) :
    (subBlock (paramXi ι θ) k k).IsSymm := isSymm_subBlock_unpackXi ι _ k
/-- Continuous linear map extracting $\Xi$ from $\theta$. -/
def paramXiCLM : EucParam →L[ℝ] MatΞ := LinearMap.toContinuousLinearMap
  { toFun := paramXi ι, map_add' := fun _ _ => unpackXi_add ι _ _,
    map_smul' := fun c x => by
      rw [RingHom.id_apply, paramXi_def, paramXi_def ι x, ← unpackXi_smul]; rfl }
omit [∀ k, DecidableEq (ι k)] in
@[simp] theorem paramXiCLM_apply (θ : EucParam) : paramXiCLM ι θ = paramXi ι θ := by rfl
/-- Continuous linear map extracting $\nu$ from $\theta$. -/
def paramNuCLM : EucParam →L[ℝ] (κ → ℝ) := LinearMap.toContinuousLinearMap
  ⟨⟨paramNu ι, fun _ _ => by ext k; simp⟩, fun _ _ => by ext k; simp⟩
omit [∀ k, DecidableEq (ι k)] in
@[simp] theorem paramNuCLM_apply (θ : EucParam) : paramNuCLM ι θ = paramNu ι θ := by rfl
theorem paramXi_packConvTParam (μ : EucΞ) {Ξ : MatΞ} (hsym : ∀ k, (subBlock Ξ k k).IsSymm)
    (ν : κ → ℝ) : paramXi ι (packConvTParam ι μ Ξ ν) = Ξ := by
  simpa [paramXi_def, packConvTParam_def] using unpackXi_packXi ι hsym

/-- Predicate for a valid identified convolution-$t$ parameter: $\det \Xi \neq 0$, every diagonal
block $\Xi_{kk} \succ 0$, and every $\nu_k > 0$. -/
def IsValidConvTParam (θ : EucParam) : Prop :=
  (paramXi ι θ).det ≠ 0 ∧ (∀ k, (subBlock (paramXi ι θ) k k).PosDef) ∧ (∀ k, 0 < paramNu ι θ k)
theorem isValidConvTParam_def (θ : EucParam) :
    IsValidConvTParam ι θ = ((paramXi ι θ).det ≠ 0 ∧ (∀ k, (subBlock (paramXi ι θ) k k).PosDef) ∧
      (∀ k, 0 < paramNu ι θ k)) := by rfl
theorem isValidConvTParam_iff (θ : EucParam) :
    IsValidConvTParam ι θ ↔ (paramXi ι θ).det ≠ 0 ∧ (∀ k, (subBlock (paramXi ι θ) k k).PosDef) ∧
      (∀ k, 0 < paramNu ι θ k) := by rfl

private lemma isOpen_posDef_of_isSymm {m X : Type*} [Finite m] [TopologicalSpace X]
    {f : X → Matrix m m ℝ} (hf : Continuous f) (hsym : ∀ x, (f x).IsSymm) :
    IsOpen {x : X | (f x).PosDef} := by
  classical
  have : Fintype m := Fintype.ofFinite m
  let q : X × EuclideanSpace ℝ m → ℝ := fun p => ∑ i : m, ∑ j : m, p.2 i * f p.1 i j * p.2 j
  have hq : Continuous q := by
    have (i j : m) : Continuous fun p : X × EuclideanSpace ℝ m => p.2 i * f p.1 i j * p.2 j :=
      (((PiLp.continuous_apply 2 _ i).comp continuous_snd).mul ((continuous_apply j).comp
        ((continuous_apply i).comp (hf.comp continuous_fst)))).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_snd)
    fun_prop
  rw [isOpen_iff_eventually]; intro x₀ hx₀
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ m) 1, 0 < q (x, u) :=
    (isCompact_sphere (0 : EuclideanSpace ℝ m) 1).eventually_forall_of_forall_eventually fun u hu =>
      (hq.isOpen_preimage _ isOpen_Ioi).mem_nhds (by
        have hu_ne : u.ofLp ≠ 0 := fun h0 => by
          have : u = 0 := by ext i; exact congrFun h0 i
          simp [this] at hu
        simpa [q, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using
          (Matrix.posDef_iff_dotProduct_mulVec.mp hx₀).2 hu_ne)
  refine hev.mono fun x hx => Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsym x,
      fun {v} hv => ?_⟩
  let u : EuclideanSpace ℝ m := WithLp.toLp 2 v
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 => hv (by ext i; exact congrArg (· i) h0)
  have hpos := hx (‖u‖⁻¹ • u) (by simp [norm_smul, inv_mul_cancel₀ hu_pos.ne'])
  have hscale : q (x, ‖u‖⁻¹ • u) = (‖u‖ ^ 2)⁻¹ * (star v ⬝ᵥ f x *ᵥ v) := by
    simp only [q, PiLp.smul_apply, smul_eq_mul, star_trivial, dotProduct, Matrix.mulVec,
      Finset.mul_sum, u]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        ring
  rw [hscale] at hpos; nlinarith [inv_pos.mpr (sq_pos_of_pos hu_pos)]

theorem isOpen_isValidConvTParam : IsOpen {θ : EucParam | IsValidConvTParam ι θ} := by
  have h1 : IsOpen {θ : EucParam | (paramXi ι θ).det ≠ 0} :=
    isOpen_ne.preimage ((continuous_id.matrix_det).comp (paramXiCLM ι).continuous)
  have h2 : IsOpen {θ : EucParam | ∀ k, (subBlock (paramXi ι θ) k k).PosDef} := by
    rw [show {θ : EucParam | ∀ k, (subBlock (paramXi ι θ) k k).PosDef} =
      ⋂ k : κ, {θ | (subBlock (paramXi ι θ) k k).PosDef} by ext; simp]
    refine isOpen_iInter_of_finite fun k => isOpen_posDef_of_isSymm (continuous_pi fun i =>
      continuous_pi fun j => ((continuous_apply (⟨k, j⟩ : Σι)).comp
        ((continuous_apply (⟨k, i⟩ : Σι)).comp (paramXiCLM ι).continuous)).congr fun θ =>
          (subBlock_apply (paramXi ι θ) k k i j).symm) (fun θ => isSymm_subBlock_paramXi ι θ k)
  have h3 : IsOpen {θ : EucParam | ∀ k, 0 < paramNu ι θ k} := by
    rw [show {θ : EucParam | ∀ k, 0 < paramNu ι θ k} = ⋂ k, {θ | 0 < paramNu ι θ k} by ext; simp]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const ((continuous_apply k).comp (paramNuCLM ι).continuous)
  rw [show {θ : EucParam | IsValidConvTParam ι θ} = {θ | (paramXi ι θ).det ≠ 0} ∩
    ({θ | ∀ k, (subBlock (paramXi ι θ) k k).PosDef} ∩ {θ | ∀ k, 0 < paramNu ι θ k}) by
      ext θ; exact isValidConvTParam_iff ι θ]
  exact h1.inter (h2.inter h3)

/-- Log-likelihood as a function of the identified parameter coordinates $\theta$. -/
def convTLogLikParam (θ : EucParam) (y : EucΞ) : ℝ :=
  convTLogLik ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y
theorem convTLogLikParam_def (θ : EucParam) (y : EucΞ) :
    convTLogLikParam ι θ y = convTLogLik ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y := by rfl

/-! ### 2. Joint Score Vector, Hessian Matrix, and Exact Fréchet Derivatives -/

/-- Joint score vector $\nabla_\theta \ell(\theta; y)$ in identified coordinates
`ConvTParamIdx ι`. -/
def scoreTheta (θ : EucParam) (y : EucΞ) : EucParam :=
  WithLp.toLp 2 fun idx => match idx with
    | .inl p => scoreMu ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y p
    | .inr (.inl j) =>
        ((xiUnpackMat ι)ᵀ *ᵥ (scoreXi ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y).vec) j
    | .inr (.inr k) => scoreNu ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y k
theorem scoreTheta_def (θ : EucParam) (y : EucΞ) :
    scoreTheta ι θ y = WithLp.toLp 2 fun idx => match idx with
      | .inl p => scoreMu ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y p
      | .inr (.inl j) =>
          ((xiUnpackMat ι)ᵀ *ᵥ (scoreXi ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y).vec) j
      | .inr (.inr k) => scoreNu ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y k := by rfl
@[simp] theorem scoreTheta_inl (θ : EucParam) (y : EucΞ) (p : Σι) :
    scoreTheta ι θ y (.inl p) = scoreMu ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y p := by rfl
@[simp] theorem scoreTheta_inr_inl (θ : EucParam) (y : EucΞ) (j : XiParamIdx ι) :
    scoreTheta ι θ y (.inr (.inl j)) =
      ((xiUnpackMat ι)ᵀ *ᵥ (scoreXi ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y).vec) j := by rfl
@[simp] theorem scoreTheta_inr_inr (θ : EucParam) (y : EucΞ) (k : κ) :
    scoreTheta ι θ y (.inr (.inr k)) =
      scoreNu ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y k := by rfl
theorem inner_scoreTheta_eq (θ h : EucParam) (y : EucΞ) :
    ⟪scoreTheta ι θ y, h⟫ =
      ⟪scoreMu ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y, paramMu ι h⟫ +
        ((scoreXi ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y)ᵀ * paramXi ι h).trace +
        ∑ k : κ, scoreNu ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y k * paramNu ι h k := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  congr 1; congr 1
  · rw [paramXi_def ι h, ← dotProduct_xiUnpackMat_transpose_mulVec]
    simp only [dotProduct, RCLike.inner_apply, conj_trivial, scoreTheta_inr_inl, mul_comm]
  · exact Finset.sum_congr rfl fun k _ => by simp [RCLike.inner_apply, mul_comm]
/-- Closed-form cross-Hessian block $\nabla_{\mu\nu'}$ matching `hasDerivAt_scoreMu_nu`. -/
def hessMuNuMatrix (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) (y : EucΞ) : Matrix Σι κ ℝ :=
  Matrix.of fun p k =>
    let Xk := convTClusterResponse ι μ Ξ k y; let Wk := convTWeight ι (ν k) Xk
    ((1 / (ν k + Fintype.card (ι k))) * (Wk - Wk ^ 2)) *
      ((Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin Xk) p
theorem hessMuNuMatrix_def (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) (y : EucΞ) :
    hessMuNuMatrix ι μ Ξ ν y = Matrix.of fun p k =>
      let Xk := convTClusterResponse ι μ Ξ k y; let Wk := convTWeight ι (ν k) Xk
      ((1 / (ν k + Fintype.card (ι k))) * (Wk - Wk ^ 2)) *
        ((Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin Xk) p := by rfl
/-- Closed-form diagonal Hessian entry $\nabla_{\nu_k\nu_k}$ matching
`hasDerivAt_scoreNu_nu_same`. -/
def hessThetaNuNuDiag (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) (y : EucΞ) (k : κ) : ℝ :=
  let nk : ℝ := Fintype.card (ι k); let Wk := convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y)
  (1 / 4 : ℝ) * Real.polygamma 1 ((ν k + nk) / 2) - (1 / 4 : ℝ) * Real.polygamma 1 (ν k / 2) +
    1 / (2 * ν k) + (1 / (2 * (ν k + nk))) * (Wk ^ 2 - 2 * Wk)
theorem hessThetaNuNuDiag_def (μ : EucΞ) (Ξ : MatΞ) (ν : κ → ℝ) (y : EucΞ) (k : κ) :
    hessThetaNuNuDiag ι μ Ξ ν y k = let nk : ℝ := Fintype.card (ι k)
      let Wk := convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y)
      (1 / 4 : ℝ) * Real.polygamma 1 ((ν k + nk) / 2) - (1 / 4 : ℝ) * Real.polygamma 1 (ν k / 2) +
        1 / (2 * ν k) + (1 / (2 * (ν k + nk))) * (Wk ^ 2 - 2 * Wk) := by rfl
/-- Exact 3×3 block Hessian matrix $\nabla_{\theta\theta'} \ell(\theta; y)$ in identified
coordinates `ConvTParamIdx ι`. -/
def hessThetaMatrix (θ : EucParam) (y : EucΞ) : Matrix (ConvTParamIdx ι) (ConvTParamIdx ι) ℝ :=
  let μ := paramMu ι θ; let Ξ := paramXi ι θ; let ν := paramNu ι θ
  Matrix.of fun a b => match a, b with
    | .inl p, .inl p' => hessMuMu ι μ Ξ ν y p p'
    | .inl p, .inr (.inl j) | .inr (.inl j), .inl p =>
        (hessMuXiMatrix ι μ Ξ ν y * xiUnpackMat ι) ((), p) j
    | .inl p, .inr (.inr k) | .inr (.inr k), .inl p => hessMuNuMatrix ι μ Ξ ν y p k
    | .inr (.inl j), .inr (.inl j') =>
        ((xiUnpackMat ι)ᵀ * hessXiXiMatrix ι μ Ξ ν y * xiUnpackMat ι) j j'
    | .inr (.inl j), .inr (.inr k) | .inr (.inr k), .inr (.inl j) =>
        ((xiUnpackMat ι)ᵀ * hessXiNuMatrix ι μ Ξ ν y) j k
    | .inr (.inr k), .inr (.inr k') => Matrix.diagonal (hessThetaNuNuDiag ι μ Ξ ν y) k k'
theorem hessThetaMatrix_def (θ : EucParam) (y : EucΞ) :
    hessThetaMatrix ι θ y = let μ := paramMu ι θ; let Ξ := paramXi ι θ; let ν := paramNu ι θ
      Matrix.of fun a b => match a, b with
        | .inl p, .inl p' => hessMuMu ι μ Ξ ν y p p'
        | .inl p, .inr (.inl j) | .inr (.inl j), .inl p =>
            (hessMuXiMatrix ι μ Ξ ν y * xiUnpackMat ι) ((), p) j
        | .inl p, .inr (.inr k) | .inr (.inr k), .inl p => hessMuNuMatrix ι μ Ξ ν y p k
        | .inr (.inl j), .inr (.inl j') =>
            ((xiUnpackMat ι)ᵀ * hessXiXiMatrix ι μ Ξ ν y * xiUnpackMat ι) j j'
        | .inr (.inl j), .inr (.inr k) | .inr (.inr k), .inr (.inl j) =>
            ((xiUnpackMat ι)ᵀ * hessXiNuMatrix ι μ Ξ ν y) j k
        | .inr (.inr k), .inr (.inr k') =>
            Matrix.diagonal (hessThetaNuNuDiag ι μ Ξ ν y) k k' := by rfl
end ParamCoords

section ParamDifferentiability
open scoped Matrix.Norms.Operator
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
local notation "Σι" => (k : κ) × ι k
local notation "EucΞ" => EuclideanSpace ℝ ((k : κ) × ι k)
local notation "MatΞ" => Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ
local notation "EucParam" => EuclideanSpace ℝ (ConvTParamIdx ι)

private def paramXiOpCLM : EucParam →L[ℝ] MatΞ := LinearMap.toContinuousLinearMap
  { toFun := paramXi ι, map_add' := fun _ _ => unpackXi_add ι _ _,
    map_smul' := fun c x => by
      rw [RingHom.id_apply, paramXi_def, paramXi_def ι x, ← unpackXi_smul]; rfl }
private lemma diffAt_paramXi_inv_entry {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0) (p q : Σι) :
    DifferentiableAt ℝ (fun θ' : EucParam => (paramXi ι θ')⁻¹ p q) θ := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (paramXi ι θ)).mpr (isUnit_iff_ne_zero.mpr hΞ)
  have hinv : DifferentiableAt ℝ (Inv.inv : MatΞ → MatΞ) (paramXi ι θ) := by
    rw [show (Inv.inv : MatΞ → MatΞ) = Ring.inverse from funext Matrix.nonsing_inv_eq_ringInverse,
      ← hu]; exact (hasFDerivAt_ringInverse (𝕜 := ℝ) u).differentiableAt
  exact (LinearMap.toContinuousLinearMap (⟨⟨fun M : MatΞ => M p q, fun _ _ => rfl⟩,
    fun _ _ => rfl⟩ : MatΞ →ₗ[ℝ] ℝ)).differentiableAt.comp θ
    (hinv.comp θ (paramXiOpCLM ι).differentiableAt)
private lemma diffAt_convTResponse_entry {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (y : EucΞ) (p : Σι) : DifferentiableAt ℝ
      (fun θ' : EucParam => convTResponse ι (paramMu ι θ') (paramXi ι θ') y p) θ := by
  rw [show (fun θ' => convTResponse ι (paramMu ι θ') (paramXi ι θ') y p) =
      fun θ' => ∑ q : Σι, (paramXi ι θ')⁻¹ p q * (y q - paramMu ι θ' q) from funext fun θ' => by
    rw [convTResponse_def]; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
  exact DifferentiableAt.fun_sum fun q _ => (diffAt_paramXi_inv_entry ι hΞ p q).mul
    ((differentiableAt_const _).sub ((ContinuousLinearMap.proj (R := ℝ) q).comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Σι => ℝ)).toContinuousLinearMap.comp
        (paramMuCLM ι))).differentiableAt)
private lemma diffAt_convTClusterResponse_entry {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (k : κ) (y : EucΞ) (i : ι k) : DifferentiableAt ℝ
      (fun θ' : EucParam => convTClusterResponse ι (paramMu ι θ') (paramXi ι θ') k y i) θ := by
  rw [show (fun θ' => convTClusterResponse ι (paramMu ι θ') (paramXi ι θ') k y i) =
      fun θ' => convTResponse ι (paramMu ι θ') (paramXi ι θ') y ⟨k, i⟩ from funext fun θ' => by
    rw [convTClusterResponse_def, toEuclideanLin_transpose_eBlock]]
  exact diffAt_convTResponse_entry ι hΞ y ⟨k, i⟩
private lemma diffAt_norm_sq_cluster {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0) (k : κ)
    (y : EucΞ) : DifferentiableAt ℝ
      (fun θ' : EucParam => ‖convTClusterResponse ι (paramMu ι θ') (paramXi ι θ') k y‖ ^ 2) θ := by
  rw [show (fun θ' => ‖convTClusterResponse ι (paramMu ι θ') (paramXi ι θ') k y‖ ^ 2) =
      fun θ' => ∑ i : ι k, (convTClusterResponse ι (paramMu ι θ') (paramXi ι θ') k y i) ^ 2 from
    funext fun θ' => by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]]
  exact DifferentiableAt.fun_sum fun i _ => (diffAt_convTClusterResponse_entry ι hΞ k y i).pow 2
private lemma diffAt_convTWeight_param {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (hν : ∀ k, 0 < paramNu ι θ k) (k : κ) (y : EucΞ) : DifferentiableAt ℝ (fun θ' : EucParam =>
      convTWeight ι (paramNu ι θ' k) (convTClusterResponse ι (paramMu ι θ') (paramXi ι θ') k y))
      θ := by
  have hdν := ((ContinuousLinearMap.proj (R := ℝ) k).comp (paramNuCLM ι)).differentiableAt (x := θ)
  simp_rw [convTWeight_def, div_eq_mul_inv]
  exact (hdν.fun_add (differentiableAt_const _)).fun_mul
    ((hdν.fun_add (diffAt_norm_sq_cluster ι hΞ k y)).inv
      (ne_of_gt (add_pos_of_pos_of_nonneg (hν k) (sq_nonneg _))))
private lemma diffAt_log_cluster {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (hν : ∀ k, 0 < paramNu ι θ k) (k : κ) (y : EucΞ) : DifferentiableAt ℝ (fun θ' => Real.log
      (1 + ‖convTClusterResponse ι (paramMu ι θ') (paramXi ι θ') k y‖ ^ 2 / paramNu ι θ' k)) θ := by
  have hνk := hν k; simp_rw [div_eq_mul_inv]
  have hdν := ((ContinuousLinearMap.proj (R := ℝ) k).comp (paramNuCLM ι)).differentiableAt (x := θ)
  exact ((differentiableAt_const (1 : ℝ)).fun_add ((diffAt_norm_sq_cluster ι hΞ k y).fun_mul
    (hdν.inv hνk.ne'))).log (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hνk.le))))
private lemma diffAt_convTLogLikParam {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (hν : ∀ k, 0 < paramNu ι θ k) (y : EucΞ) :
    DifferentiableAt ℝ (fun θ' : EucParam => convTLogLikParam ι θ' y) θ := by
  simp_rw [convTLogLikParam_def, convTLogLik_def]
  have hdet_ne : (paramXi ι θ * (paramXi ι θ)ᵀ).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hΞ hΞ
  let transCLM : MatΞ →L[ℝ] MatΞ :=
    LinearMap.toContinuousLinearMap ⟨⟨Matrix.transpose, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hlogdet : DifferentiableAt ℝ
      (fun θ' => -(1 / 2 : ℝ) * Real.log (paramXi ι θ' * (paramXi ι θ')ᵀ).det) θ :=
    ((Matrix.hasFDerivAt_log_det_of_det_ne_zero hdet_ne).differentiableAt.comp θ
      ((paramXiOpCLM ι).differentiableAt.mul
        (transCLM.differentiableAt.comp θ (paramXiOpCLM ι).differentiableAt))).const_mul _
  refine hlogdet.fun_add (DifferentiableAt.fun_sum fun k _ => ?_); have hνk := hν k
  have hdν := ((ContinuousLinearMap.proj (R := ℝ) k).comp (paramNuCLM ι)).differentiableAt (x := θ)
  have hd2 : DifferentiableAt ℝ (fun θ' => (paramNu ι θ' k + (Fintype.card (ι k) : ℝ)) / 2) θ := by
    simp_rw [div_eq_mul_inv]; exact (hdν.fun_add (differentiableAt_const _)).mul_const _
  have hlogG {z : ℝ} (hz : 0 < z) : DifferentiableAt ℝ (fun r => Real.log (Real.Gamma r)) z :=
    (Real.hasDerivAt_log_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableAt
  have h1 : DifferentiableAt ℝ (fun r : ℝ => tLogConst r (Fintype.card (ι k))) (paramNu ι θ k) := by
    simp_rw [tLogConst_def]
    exact (((hlogG (by positivity)).comp _ (((differentiableAt_id).add_const _).div_const 2)
      ).fun_sub ((hlogG (by positivity)).comp _ ((differentiableAt_id).div_const 2))).fun_sub
      ((((differentiableAt_id (𝕜 := ℝ)).mul_const π).log (by positivity)).const_mul _)
  exact (h1.comp θ hdν).fun_sub (hd2.fun_mul (diffAt_log_cluster ι hΞ hν k y))
private lemma diffAt_scoreTheta {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (hν : ∀ k, 0 < paramNu ι θ k) (y : EucΞ) :
    DifferentiableAt ℝ (fun θ' : EucParam => scoreTheta ι θ' y) θ := by
  have hd_pi : DifferentiableAt ℝ (fun θ' : EucParam => (scoreTheta ι θ' y).ofLp) θ := by
    refine differentiableAt_pi.mpr fun idx => ?_; rcases idx with p | j | k
    · rw [show (fun θ' => scoreTheta ι θ' y (Sum.inl p)) = fun θ' =>
          ∑ k : κ, convTWeight ι (paramNu ι θ' k)
              (convTClusterResponse ι (paramMu ι θ') (paramXi ι θ') k y) *
            ∑ i : ι k, (paramXi ι θ')⁻¹ ⟨k, i⟩ p *
              convTClusterResponse ι (paramMu ι θ') (paramXi ι θ') k y i from funext fun θ' => by
        rw [scoreTheta_inl, scoreMu_def, WithLp.ofLp_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Matrix.mul_apply, Matrix.transpose_apply, eBlock_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]]
      exact DifferentiableAt.fun_sum fun k _ => (diffAt_convTWeight_param ι hΞ hν k y).fun_mul
        (DifferentiableAt.fun_sum fun i _ => (diffAt_paramXi_inv_entry ι hΞ ⟨k, i⟩ p).fun_mul
          (diffAt_convTClusterResponse_entry ι hΞ k y i))
    · have hd_xi_ent (p q : Σι) : DifferentiableAt ℝ
          (fun θ' => scoreXi ι (paramMu ι θ') (paramXi ι θ') (paramNu ι θ') y p q) θ := by
        rw [show (fun θ' => scoreXi ι (paramMu ι θ') (paramXi ι θ') (paramNu ι θ') y p q) =
            fun θ' => (∑ k : κ, convTWeight ι (paramNu ι θ' k)
                (convTClusterResponse ι (paramMu ι θ') (paramXi ι θ') k y) *
              ((∑ i : ι k, (paramXi ι θ')⁻¹ ⟨k, i⟩ p *
                convTClusterResponse ι (paramMu ι θ') (paramXi ι θ') k y i) *
                convTResponse ι (paramMu ι θ') (paramXi ι θ') y q)) -
              (paramXi ι θ')⁻¹ q p from funext fun θ' => by
          rw [scoreXi_def, Matrix.sub_apply, Matrix.sum_apply, Matrix.transpose_apply]; congr 1
          exact Finset.sum_congr rfl fun k _ => by
            simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
              eBlock_apply, Matrix.vecMulVec_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_assoc]]
        exact (DifferentiableAt.fun_sum fun k _ => (diffAt_convTWeight_param ι hΞ hν k y).fun_mul
          ((DifferentiableAt.fun_sum fun i _ => (diffAt_paramXi_inv_entry ι hΞ ⟨k, i⟩ p).fun_mul
            (diffAt_convTClusterResponse_entry ι hΞ k y i)).fun_mul
            (diffAt_convTResponse_entry ι hΞ y q))).fun_sub (diffAt_paramXi_inv_entry ι hΞ q p)
      rw [show (fun θ' => scoreTheta ι θ' y (Sum.inr (Sum.inl j))) = fun θ' => ∑ u : Σι × Σι,
          xiUnpackMat ι u j * scoreXi ι (paramMu ι θ') (paramXi ι θ') (paramNu ι θ') y u.2 u.1
        from funext fun θ' => by simp [scoreTheta_inr_inl, Matrix.mulVec, dotProduct, Matrix.vec]]
      exact DifferentiableAt.fun_sum fun u _ =>
        (differentiableAt_const _).fun_mul (hd_xi_ent u.2 u.1)
    · simp_rw [scoreTheta_inr_inr, scoreNu_def]; have hνk := hν k
      have hdν := ((ContinuousLinearMap.proj (R := ℝ) k).comp (paramNuCLM ι)).differentiableAt
        (x := θ)
      have hdig {z : ℝ} (hz : 0 < z) : DifferentiableAt ℝ Real.digamma z := by
        rw [← show Real.polygamma 0 = Real.digamma from funext Real.polygamma_zero]
        exact Real.differentiableAt_polygamma 0 fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hd1 : DifferentiableAt ℝ
          (fun θ' => Real.digamma ((paramNu ι θ' k + (Fintype.card (ι k) : ℝ)) / 2)) θ :=
        (hdig (by positivity)).comp θ (by
          simp_rw [div_eq_mul_inv]; exact (hdν.fun_add (differentiableAt_const _)).mul_const _)
      have hd2 : DifferentiableAt ℝ (fun θ' => Real.digamma (paramNu ι θ' k / 2)) θ :=
        (hdig (by positivity)).comp θ (by simp_rw [div_eq_mul_inv]; exact hdν.mul_const _)
      exact ((((hd1.fun_sub hd2).fun_add (differentiableAt_const _)).fun_sub
        (diffAt_convTWeight_param ι hΞ hν k y)).fun_sub
          (diffAt_log_cluster ι hΞ hν k y)).const_mul _
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : ConvTParamIdx ι => ℝ)).symm.toContinuousLinearMap.differentiableAt.comp θ hd_pi
end ParamDifferentiability

section JointFDeriv
open scoped Matrix.Norms.L2Operator
attribute [local instance] decidableEqConvTParamIdx
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
local notation "Σι" => (k : κ) × ι k
local notation "EucΞ" => EuclideanSpace ℝ ((k : κ) × ι k)
local notation "MatΞ" => Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ
local notation "EucParam" => EuclideanSpace ℝ (ConvTParamIdx ι)

omit [Fintype κ] [DecidableEq κ] [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] in
private lemma packXi_zero (j : XiParamIdx ι) : packXi ι (0 : MatΞ) j = 0 := by
  rcases j with ⟨k, s⟩ | ⟨⟨p, q⟩, _⟩; · exact Sym2.ind (fun _ _ => by simp) s
  · simp
private def injMuCLM : EucΞ →L[ℝ] EucParam := LinearMap.toContinuousLinearMap
  ⟨⟨fun μ => packConvTParam ι μ 0 0, fun _ _ => by
      ext idx; rcases idx with _ | _ | _ <;> simp [packConvTParam_def, packXi_zero]⟩,
    fun _ _ => by ext idx; rcases idx with _ | _ | _ <;> simp [packConvTParam_def, packXi_zero]⟩
private def injXiCLM : (XiParamIdx ι → ℝ) →L[ℝ] EucParam := LinearMap.toContinuousLinearMap
  ⟨⟨fun v => packConvTParam ι 0 (unpackXi ι v) 0,
      fun _ _ => by ext idx; rcases idx with _ | _ | _ <;> simp [packConvTParam_def]⟩,
    fun _ _ => by ext idx; rcases idx with _ | _ | _ <;> simp [packConvTParam_def]⟩
private def injNuCLM : (κ → ℝ) →L[ℝ] EucParam := LinearMap.toContinuousLinearMap
  ⟨⟨fun ν => packConvTParam ι 0 0 ν, fun _ _ => by
      ext idx; rcases idx with _ | _ | _ <;> simp [packConvTParam_def, packXi_zero]⟩,
    fun _ _ => by ext idx; rcases idx with _ | _ | _ <;> simp [packConvTParam_def, packXi_zero]⟩
omit [∀ k, DecidableEq (ι k)] in
private lemma param_decomp (h : EucParam) :
    h = injMuCLM ι (paramMu ι h) + injXiCLM ι (fun j => h (Sum.inr (Sum.inl j))) +
      ∑ k : κ, paramNu ι h k • injNuCLM ι (Pi.single k 1) := by
  ext idx; rcases idx with _ | _ | _ <;> simp [injMuCLM, injXiCLM, injNuCLM, packConvTParam_def,
    packXi_zero, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
omit [∀ k, DecidableEq (ι k)] in
private lemma slice_mu_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EucParam → E} {L : EucParam →L[ℝ] E} {θ : EucParam} (hf : HasFDerivAt f L θ)
    {g : EucΞ → E} (hg : ∀ m, g m = f (packConvTParam ι m (paramXi ι θ) (paramNu ι θ))) :
    HasFDerivAt g (L.comp (injMuCLM ι)) (paramMu ι θ) := by
  have h0 : θ + injMuCLM ι (paramMu ι θ - paramMu ι θ) = θ := by simp
  have hsl : HasFDerivAt (fun m : EucΞ => θ + injMuCLM ι (m - paramMu ι θ))
      (injMuCLM ι) (paramMu ι θ) :=
    ((hasFDerivAt_const θ (paramMu ι θ)).add ((injMuCLM ι).hasFDerivAt.comp (paramMu ι θ)
      ((hasFDerivAt_id (paramMu ι θ)).sub_const (paramMu ι θ)))).congr_fderiv (by ext m idx; simp)
  exact ((h0 ▸ hf).comp (paramMu ι θ) hsl).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun m => (hg m).trans (congrArg f (by ext idx; rcases idx with _ | _ | _ <;>
      simp [injMuCLM, packConvTParam_def, packXi_zero, paramXi_def])))
omit [∀ k, DecidableEq (ι k)] in
private lemma slice_xi_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EucParam → E} {L : EucParam →L[ℝ] E} {θ : EucParam} (hf : HasFDerivAt f L θ)
    {g : (XiParamIdx ι → ℝ) → E}
    (hg : ∀ w, g w = f (packConvTParam ι (paramMu ι θ) (unpackXi ι w) (paramNu ι θ))) :
    HasFDerivAt g (L.comp (injXiCLM ι)) (fun j => θ (Sum.inr (Sum.inl j))) := by
  let v₀ : XiParamIdx ι → ℝ := fun j => θ (Sum.inr (Sum.inl j))
  have h0 : θ + injXiCLM ι (v₀ - v₀) = θ := by simp
  have hsl : HasFDerivAt (fun w : XiParamIdx ι → ℝ => θ + injXiCLM ι (w - v₀)) (injXiCLM ι) v₀ :=
    ((hasFDerivAt_const θ v₀).add ((injXiCLM ι).hasFDerivAt.comp v₀
      ((hasFDerivAt_id v₀).sub_const v₀))).congr_fderiv (by ext w idx; simp)
  exact ((h0 ▸ hf).comp v₀ hsl).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w =>
    (hg w).trans (congrArg f (by ext idx; rcases idx with _ | _ | _ <;>
      simp [injXiCLM, packConvTParam_def, v₀])))
omit [∀ k, DecidableEq (ι k)] in
private lemma slice_nu_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EucParam → E} {L : EucParam →L[ℝ] E} {θ : EucParam} (hf : HasFDerivAt f L θ) (k : κ)
    {g : ℝ → E} (hg : ∀ t, g t = f (packConvTParam ι (paramMu ι θ) (paramXi ι θ)
      (Function.update (paramNu ι θ) k t))) :
    HasDerivAt g (L (injNuCLM ι (Pi.single k 1))) (paramNu ι θ k) := by
  have h0 : θ + (paramNu ι θ k - paramNu ι θ k) • injNuCLM ι (Pi.single k 1) = θ := by simp
  have hsl : HasDerivAt (fun t : ℝ => θ + (t - paramNu ι θ k) • injNuCLM ι (Pi.single k 1))
      (injNuCLM ι (Pi.single k 1)) (paramNu ι θ k) :=
    ((hasDerivAt_const (paramNu ι θ k) θ).add (((hasDerivAt_id (paramNu ι θ k)).sub_const
      (paramNu ι θ k)).smul_const (injNuCLM ι (Pi.single k 1)))).congr_deriv (by simp)
  exact ((h0 ▸ hf).comp_hasDerivAt (paramNu ι θ k) hsl).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (hg t).trans (congrArg f (by
      ext idx; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, injNuCLM,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, packConvTParam_def,
        WithLp.ofLp_toLp]
      rcases idx with _ | _ | l
      · simp [paramMu_apply]
      · simp [packXi_zero, paramXi_def]
      · by_cases hlk : l = k; · subst hlk; simp [paramNu_apply]
        · simp [paramNu_apply, hlk, Function.update_of_ne])))

theorem hasFDerivAt_convTLogLikParam {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (hν : ∀ k, 0 < paramNu ι θ k) (y : EucΞ) :
    HasFDerivAt (fun θ' => convTLogLikParam ι θ' y) (innerSL ℝ (scoreTheta ι θ y)) θ := by
  set μ := paramMu ι θ; set Ξ := paramXi ι θ; set ν := paramNu ι θ
  have hd := (diffAt_convTLogLikParam ι hΞ hν y).hasFDerivAt; refine hd.congr_fderiv ?_
  set L := fderiv ℝ (fun θ' => convTLogLikParam ι θ' y) θ
  have hpx := fun m n => paramXi_packConvTParam ι m (isSymm_subBlock_paramXi ι θ) n
  have hL_mu : L.comp (injMuCLM ι) = innerSL ℝ (scoreMu ι μ Ξ ν y) :=
    (slice_mu_comp ι hd fun m => by rw [convTLogLikParam_def, paramMu_packConvTParam, hpx,
      paramNu_packConvTParam]).unique (hasFDerivAt_convTLogLik_mu ι μ Ξ hν y)
  have hL_xi (v : XiParamIdx ι → ℝ) :
      L (injXiCLM ι v) = ((scoreXi ι μ Ξ ν y)ᵀ * unpackXi ι v).trace := by
    let v₀ : XiParamIdx ι → ℝ := fun j => θ (Sum.inr (Sum.inl j))
    have h1' := slice_xi_comp ι hd (g := fun w => convTLogLik ι μ (unpackXi ι w) ν y) fun w => by
      rw [convTLogLikParam_def, paramMu_packConvTParam,
        paramXi_packConvTParam ι _ (isSymm_subBlock_unpackXi ι w), paramNu_packConvTParam]
    simpa [unpackXiLinear, Ξ, paramXi_def] using congrArg (fun T : _ →L[ℝ] ℝ => T v)
      (h1'.unique (hasFDerivAt_convTLogLik_xi_comp ι μ (unpackXiLinear ι) (x₀ := v₀) hΞ hν y))
  have hL_nu (k : κ) : L (injNuCLM ι (Pi.single k 1)) = scoreNu ι μ Ξ ν y k :=
    (slice_nu_comp ι hd k fun t => by rw [convTLogLikParam_def, paramMu_packConvTParam, hpx,
      paramNu_packConvTParam]).unique (hasDerivAt_convTLogLik_nu ι μ Ξ hν k y)
  ext h; conv_lhs => rw [param_decomp ι h]
  have hmu : L (injMuCLM ι (paramMu ι h)) = ⟪scoreMu ι μ Ξ ν y, paramMu ι h⟫ := by
    simpa using congrArg (fun T : EucΞ →L[ℝ] ℝ => T (paramMu ι h)) hL_mu
  simp only [map_add, map_sum, map_smul, smul_eq_mul, innerSL_apply_apply, inner_scoreTheta_eq,
    hmu, hL_xi, hL_nu, paramXi_def]
  congr 1; exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem hasFDerivAt_scoreTheta {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (hν : ∀ k, 0 < paramNu ι θ k) (y : EucΞ) :
    HasFDerivAt (fun θ' => scoreTheta ι θ' y)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (hessThetaMatrix ι θ y)) θ := by
  set μ := paramMu ι θ; set Ξ := paramXi ι θ; set ν := paramNu ι θ
  have hd := (diffAt_scoreTheta ι hΞ hν y).hasFDerivAt; refine hd.congr_fderiv ?_
  set L := fderiv ℝ (fun θ' => scoreTheta ι θ' y) θ
  have hpx := fun m n => paramXi_packConvTParam ι m (isSymm_subBlock_paramXi ι θ) n
  have hL_symm (v w : EucParam) : ⟪L v, w⟫ = ⟪L w, v⟫ := by
    have hU : IsOpen {θ' : EucParam | (paramXi ι θ').det ≠ 0 ∧ ∀ k, 0 < paramNu ι θ' k} :=
      (isOpen_ne.preimage (continuous_id.matrix_det.comp (paramXiCLM ι).continuous)).inter
        (show IsOpen {θ' : EucParam | ∀ k, 0 < paramNu ι θ' k} from by
          rw [show {θ' : EucParam | ∀ k, 0 < paramNu ι θ' k} = ⋂ k, {θ' | 0 < paramNu ι θ' k}
            by ext; simp]
          exact isOpen_iInter_of_finite fun k =>
            isOpen_lt continuous_const ((continuous_apply k).comp (paramNuCLM ι).continuous))
    have hf : ∀ᶠ θ' in 𝓝 θ, HasFDerivAt (fun z => convTLogLikParam ι z y)
        (innerSL ℝ (scoreTheta ι θ' y)) θ' := Filter.mem_of_superset (hU.mem_nhds ⟨hΞ, hν⟩)
      fun θ' hθ' => hasFDerivAt_convTLogLikParam ι hθ'.1 hθ'.2 y
    change (innerSL ℝ (L v)) w = (innerSL ℝ (L w)) v
    simpa only [ContinuousLinearMap.comp_apply] using
      second_derivative_symmetric_of_eventually_of_real hf
        ((innerSL ℝ (E := EucParam)).hasFDerivAt.comp θ hd) v w
  have hd_mu := (paramMuCLM ι).hasFDerivAt.comp θ hd
  have hmu_mu (dμ : EucΞ) :
      paramMu ι (L (injMuCLM ι dμ)) = (hessMuMu ι μ Ξ ν y).toEuclideanLin dμ := by
    have h1' := slice_mu_comp ι hd_mu (g := fun m => scoreMu ι m Ξ ν y) fun m => by
      ext p; simp only [Function.comp_apply, paramMuCLM_apply, paramMu_apply, scoreTheta_inl]
      rw [paramMu_packConvTParam, hpx, paramNu_packConvTParam]
    simpa [Matrix.toEuclideanCLM_apply] using congrArg (fun T : EucΞ →L[ℝ] EucΞ => T dμ)
      (h1'.unique (hasFDerivAt_scoreMu_mu ι μ Ξ hν y))
  have hmu_xi (dv : XiParamIdx ι → ℝ) :
      paramMu ι (L (injXiCLM ι dv)) = hessMuXiApply ι μ Ξ ν y (unpackXi ι dv) := by
    let v₀ : XiParamIdx ι → ℝ := fun j => θ (Sum.inr (Sum.inl j))
    have h1' := slice_xi_comp ι hd_mu (g := fun w => scoreMu ι μ (unpackXi ι w) ν y) fun w => by
      ext p; simp only [Function.comp_apply, paramMuCLM_apply, paramMu_apply, scoreTheta_inl]
      rw [paramMu_packConvTParam, paramXi_packConvTParam ι _ (isSymm_subBlock_unpackXi ι w),
        paramNu_packConvTParam]
    simpa [unpackXiLinear, Ξ, paramXi_def] using congrArg (fun T : _ →L[ℝ] EucΞ => T dv)
      (h1'.unique (hasFDerivAt_scoreMu_xi_comp ι μ (unpackXiLinear ι) (x₀ := v₀) hΞ hν y))
  have hmu_nu (k : κ) (p : Σι) :
      L (injNuCLM ι (Pi.single k 1)) (Sum.inl p) = hessMuNuMatrix ι μ Ξ ν y p k := by
    have h1' := slice_nu_comp ι hd_mu k (g := fun t => scoreMu ι μ Ξ (Function.update ν k t) y)
      fun t => by ext q; simp only [Function.comp_apply, paramMuCLM_apply, paramMu_apply,
        scoreTheta_inl]; rw [paramMu_packConvTParam, hpx, paramNu_packConvTParam]
    simpa [hessMuNuMatrix_def] using congrArg (fun z : EucΞ => z p)
      (h1'.unique (hasDerivAt_scoreMu_nu ι μ Ξ hν k y))
  let projXi : EucParam →L[ℝ] (XiParamIdx ι → ℝ) := LinearMap.toContinuousLinearMap
    ⟨⟨fun z j => z (Sum.inr (Sum.inl j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hprojXi (z : EucParam) (j : XiParamIdx ι) : projXi z j = z (Sum.inr (Sum.inl j)) := rfl
  have hd_xi := projXi.hasFDerivAt.comp θ hd
  have hxi_xi (dv : XiParamIdx ι → ℝ) : projXi (L (injXiCLM ι dv)) =
      ((xiUnpackMat ι)ᵀ * hessXiXiMatrix ι μ Ξ ν y * xiUnpackMat ι) *ᵥ dv := by
    let v₀ : XiParamIdx ι → ℝ := fun j => θ (Sum.inr (Sum.inl j))
    have h1' := slice_xi_comp ι hd_xi
      (g := fun w => (xiUnpackMat ι)ᵀ *ᵥ (scoreXi ι μ (unpackXi ι w) ν y).vec) fun w => by
        ext j; rw [Function.comp_apply, hprojXi, scoreTheta_inr_inl, paramMu_packConvTParam,
          paramXi_packConvTParam ι _ (isSymm_subBlock_unpackXi ι w), paramNu_packConvTParam]
    have heq := congrArg (fun T : _ →L[ℝ] (XiParamIdx ι → ℝ) => T dv)
      (h1'.unique ((xiUnpackMat ι)ᵀ.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp v₀
        (hasFDerivAt_vec_scoreXi_xi_comp ι μ (unpackXiLinear ι) (x₀ := v₀) hΞ hν y)))
    have hcol := vec_hessXiXiApply_eq ι μ Ξ ν y (unpackXi ι dv)
    rw [Matrix.coe_vecLinearEquiv, ← xiUnpackMat_mulVec] at hcol
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hcol]
    ext j; simpa [Matrix.coe_vecLinearEquiv, unpackXiLinear, Ξ, paramXi_def, Matrix.mulVec,
      Matrix.vecMul, dotProduct, mul_comm] using congrFun heq j
  have hxi_nu (k : κ) (j : XiParamIdx ι) : L (injNuCLM ι (Pi.single k 1)) (.inr (.inl j)) =
      ((xiUnpackMat ι)ᵀ * hessXiNuMatrix ι μ Ξ ν y) j k := by
    let Mvec : MatΞ →L[ℝ] (XiParamIdx ι → ℝ) := (xiUnpackMat ι)ᵀ.mulVecLin.toContinuousLinearMap
      |>.comp (Matrix.vecLinearEquiv ℝ Σι Σι).toLinearMap.toContinuousLinearMap
    have h1' := slice_nu_comp ι hd_xi k (g := Mvec ∘ fun t =>
        scoreXi ι μ Ξ (Function.update ν k t) y) fun t => by
      ext j'; simp only [Function.comp_apply, hprojXi, scoreTheta_inr_inl, Mvec,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
        Matrix.coe_vecLinearEquiv, Matrix.mulVecLin_apply]
      rw [paramMu_packConvTParam, hpx, paramNu_packConvTParam]
    have heq := congrFun (h1'.unique (Mvec.hasFDerivAt.comp_hasDerivAt (ν k)
      (hasDerivAt_scoreXi_nu ι μ Ξ hν k y))) j
    simp only [hprojXi, Mvec, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_coe, Matrix.coe_vecLinearEquiv, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply] at heq
    rw [heq, Matrix.mul_apply]; exact Finset.sum_congr rfl fun u _ => by
      rw [Matrix.transpose_apply, hessXiNuMatrix_apply, hessXiNuVector_def,
        Matrix.coe_vecLinearEquiv]
  have hnu_nu (k l : κ) : L (injNuCLM ι (Pi.single l 1)) (.inr (.inr k)) =
      Matrix.diagonal (hessThetaNuNuDiag ι μ Ξ ν y) k l := by
    have h1' := slice_nu_comp ι (((ContinuousLinearMap.proj (R := ℝ) k).comp
      (paramNuCLM ι)).hasFDerivAt.comp θ hd) l
      (g := fun t => scoreNu ι μ Ξ (Function.update ν l t) y k) fun t => by
        rw [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          paramNuCLM_apply, paramNu_apply, scoreTheta_inr_inr, paramMu_packConvTParam, hpx,
          paramNu_packConvTParam]
    by_cases hkl : k = l
    · subst hkl; simpa [Matrix.diagonal_apply_eq, hessThetaNuNuDiag_def] using
        h1'.unique (hasDerivAt_scoreNu_nu_same ι μ Ξ hν k y)
    · simpa [Matrix.diagonal_apply_ne _ hkl] using
        h1'.unique (hasDerivAt_scoreNu_nu_ne ι μ Ξ ν hkl y)
  let eIdx : ConvTParamIdx ι → EucParam
    | .inl p => injMuCLM ι (EuclideanSpace.single p 1)
    | .inr (.inl j) => injXiCLM ι (Pi.single j 1)
    | .inr (.inr k) => injNuCLM ι (Pi.single k 1)
  have heIdx_apply (b a : ConvTParamIdx ι) : eIdx b a = if a = b then 1 else 0 := by
    rcases b with _ | _ | _ <;> rcases a with _ | _ | _ <;>
      simp [eIdx, injMuCLM, injXiCLM, injNuCLM, packConvTParam_def, packXi_zero,
        PiLp.single_apply, Pi.single_apply]
  have hcoord (u v : ConvTParamIdx ι) : L (eIdx v) u = L (eIdx u) v := by
    simpa [PiLp.inner_apply, heIdx_apply, RCLike.inner_apply, conj_trivial] using
      hL_symm (eIdx v) (eIdx u)
  have hmuXi_entry (p : Σι) (j : XiParamIdx ι) :
      L (eIdx (.inr (.inl j))) (.inl p) = (hessMuXiMatrix ι μ Ξ ν y * xiUnpackMat ι) ((), p) j := by
    have hcol := congrFun (vec_hessMuXiApply_eq ι μ Ξ ν y (unpackXi ι (Pi.single j 1))) ((), p)
    rw [Matrix.coe_vecLinearEquiv, ← xiUnpackMat_mulVec, Matrix.mulVec_mulVec] at hcol
    simp only [Matrix.vec, Matrix.replicateCol_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcol
    simpa [eIdx, paramMu_apply, hcol] using congrArg (fun z : EucΞ => z p) (hmu_xi (Pi.single j 1))
  have hentry (a b : ConvTParamIdx ι) : L (eIdx b) a = hessThetaMatrix ι θ y a b := by
    rcases a with p | j | k <;> rcases b with p' | j' | k'
    · simpa [eIdx, hessThetaMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        PiLp.single_apply] using congrArg (fun z : EucΞ => z p) (hmu_mu (.single p' 1))
    · simpa [hessThetaMatrix_def] using hmuXi_entry p j'
    · simpa [eIdx, hessThetaMatrix_def] using hmu_nu k' p
    · rw [hcoord (.inr (.inl j)) (.inl p')]; simpa [hessThetaMatrix_def] using hmuXi_entry p' j
    · simpa [eIdx, hprojXi, hessThetaMatrix_def, Matrix.mulVec, dotProduct, Pi.single_apply] using
        congrFun (hxi_xi (Pi.single j' 1)) j
    · simpa [eIdx, hessThetaMatrix_def] using hxi_nu k' j
    · rw [hcoord (.inr (.inr k)) (.inl p')]; simpa [hessThetaMatrix_def] using hmu_nu k p'
    · rw [hcoord (.inr (.inr k)) (.inr (.inl j'))]; simpa [hessThetaMatrix_def] using hxi_nu k j'
    · simpa [eIdx, hessThetaMatrix_def] using hnu_nu k k'
  ext h a
  have hh : h = ∑ b : ConvTParamIdx ι, h b • eIdx b := by
    ext idx; rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, heIdx_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [hh, map_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, PiLp.smul_apply, smul_eq_mul, hentry,
    Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

theorem continuousOn_scoreTheta (y : EucΞ) :
    ContinuousOn (fun θ => scoreTheta ι θ y)
      {θ : EucParam | (paramXi ι θ).det ≠ 0 ∧ ∀ k, 0 < paramNu ι θ k} :=
  fun _ hθ => (hasFDerivAt_scoreTheta ι hθ.1 hθ.2 y).continuousAt.continuousWithinAt
private lemma ca_sum {X α E : Type*} [TopologicalSpace X] [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {x : X} (s : Finset α) {f : α → X → E} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
private lemma ca_ent {X α β : Type*} [TopologicalSpace X] {x : X} {f : X → Matrix α β ℝ}
    (hf : ContinuousAt f x) (i : α) (j : β) : ContinuousAt (fun y => f y i j) x :=
  ((continuous_apply j).comp (continuous_apply i : Continuous fun M : Matrix α β ℝ => M i)
    ).continuousAt.comp hf
private lemma ca_mul {X α β γ : Type*} [TopologicalSpace X] [Fintype β] {x : X}
    {f : X → Matrix α β ℝ} {g : X → Matrix β γ ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => f y * g y) x := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
  by simp_rw [Matrix.mul_apply]; exact ca_sum _ fun r _ => (ca_ent hf i r).mul (ca_ent hg r j)
private lemma ca_tr {X α β : Type*} [TopologicalSpace X] {x : X} {f : X → Matrix α β ℝ}
    (hf : ContinuousAt f x) : ContinuousAt (fun y => (f y)ᵀ) x := continuousAt_pi.mpr fun i =>
  continuousAt_pi.mpr fun j => by simp_rw [Matrix.transpose_apply]; exact ca_ent hf j i
private lemma ca_vmv {X α β : Type*} [TopologicalSpace X] {x : X} {f : X → α → ℝ} {g : X → β → ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => Matrix.vecMulVec (f y) (g y)) x := continuousAt_pi.mpr fun i =>
  continuousAt_pi.mpr fun j => by simp_rw [Matrix.vecMulVec_apply]; exact
    ((continuous_apply i).continuousAt.comp hf).mul ((continuous_apply j).continuousAt.comp hg)
private lemma ca_kr {X α β γ δ : Type*} [TopologicalSpace X] {x : X} {f : X → Matrix α β ℝ}
    {g : X → Matrix γ δ ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => f y ⊗ₖ g y) x := continuousAt_pi.mpr fun p => continuousAt_pi.mpr
  fun q => by simp_rw [Matrix.kroneckerMap_apply]; exact (ca_ent hf p.1 q.1).mul (ca_ent hg p.2 q.2)
private lemma ca_vec {X α β : Type*} [TopologicalSpace X] {x : X} {f : X → Matrix α β ℝ}
    (hf : ContinuousAt f x) : ContinuousAt (fun y => (f y).vec) x :=
  continuousAt_pi.mpr fun p => by simp_rw [Matrix.vec]; exact ca_ent hf p.2 p.1
theorem continuousOn_hessThetaMatrix (y : EucΞ) :
    ContinuousOn (fun θ => hessThetaMatrix ι θ y)
      {θ : EucParam | (paramXi ι θ).det ≠ 0 ∧ ∀ k, 0 < paramNu ι θ k} := by
  intro θ hθ; refine ContinuousAt.continuousWithinAt ?_
  have hAinv : ContinuousAt (fun θ' : EucParam => (paramXi ι θ')⁻¹) θ :=
    continuousAt_pi.mpr fun p => continuousAt_pi.mpr fun q =>
      (diffAt_paramXi_inv_entry ι hθ.1 p q).continuousAt
  have hAinvT := ca_tr hAinv
  have hX : ContinuousAt (fun θ' => (convTResponse ι (paramMu ι θ') (paramXi ι θ') y).ofLp) θ :=
    continuousAt_pi.mpr fun p => (diffAt_convTResponse_entry ι hθ.1 y p).continuousAt
  have hXk (k : κ) : ContinuousAt
      (fun θ' => (convTClusterResponse ι (paramMu ι θ') (paramXi ι θ') k y).ofLp) θ :=
    continuousAt_pi.mpr fun i => (diffAt_convTClusterResponse_entry ι hθ.1 k y i).continuousAt
  have hWk (k : κ) := (diffAt_convTWeight_param ι hθ.1 hθ.2 k y).continuousAt
  have hν (k : κ) : ContinuousAt (fun θ' : EucParam => paramNu ι θ' k) θ :=
    ((continuous_apply k).comp (paramNuCLM ι).continuous).continuousAt
  have hAinvTe (k : κ) := ca_mul hAinvT (continuousAt_const (y := eBlock (ι := ι) k))
  have huk (k : κ) : ContinuousAt (fun θ' => (((paramXi ι θ')⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin
      (convTClusterResponse ι (paramMu ι θ') (paramXi ι θ') k y)).ofLp) θ :=
    continuousAt_pi.mpr fun p => by
      rw [show (fun θ' => (((paramXi ι θ')⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin
          (convTClusterResponse ι (paramMu ι θ') (paramXi ι θ') k y)).ofLp p) = fun θ' =>
          ∑ i : ι k, ((paramXi ι θ')⁻¹ᵀ * eBlock (ι := ι) k) p i *
            convTClusterResponse ι (paramMu ι θ') (paramXi ι θ') k y i from funext fun θ' => by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
      exact ca_sum _ fun i _ =>
        (ca_ent (hAinvTe k) p i).mul ((continuous_apply i).continuousAt.comp (hXk k))
  have hMk (k : κ) := ca_mul (hAinvTe k) (ca_vmv (hXk k) hX)
  have hAJA (k : κ) := ca_mul (ca_mul hAinvT (continuousAt_const (y := JBlock (ι := ι) k))) hAinv
  have hden (k : κ) : paramNu ι θ k + (Fintype.card (ι k) : ℝ) ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (hθ.2 k) (Nat.cast_nonneg _))
  have hcoef (k : κ) := ((continuousAt_const (y := (2 : ℝ))).mul ((hWk k).pow 2)).div
    ((hν k).add (continuousAt_const (y := (Fintype.card (ι k) : ℝ)))) (hden k)
  have hμν_c (k : κ) := ((continuousAt_const (y := (1 : ℝ))).div
    ((hν k).add (continuousAt_const (y := (Fintype.card (ι k) : ℝ)))) (hden k)).mul
    ((hWk k).sub ((hWk k).pow 2))
  have hμμ : ContinuousAt (fun θ' =>
      hessMuMu ι (paramMu ι θ') (paramXi ι θ') (paramNu ι θ') y) θ := by
    simp_rw [hessMuMu_def]
    exact ca_sum _ fun k _ => ((hcoef k).smul (ca_mul (ca_mul (ca_mul (hAinvTe k)
      (ca_vmv (hXk k) (hXk k))) (continuousAt_const (y := (eBlock (ι := ι) k)ᵀ))) hAinv)).sub
      ((hWk k).smul (hAJA k))
  have hμΞ : ContinuousAt (fun θ' =>
      hessMuXiMatrix ι (paramMu ι θ') (paramXi ι θ') (paramNu ι θ') y * xiUnpackMat ι) θ := by
    refine ca_mul ?_ continuousAt_const; simp_rw [hessMuXiMatrix_def]; refine ca_sum _ fun k _ => ?_
    have hc1 := ca_vec (continuousAt_pi.mpr fun p => continuousAt_pi.mpr fun (_ : Unit) =>
      (continuous_apply p).continuousAt.comp (huk k))
    have ht1 := ca_mul ((hWk k).neg.smul (ca_kr (ca_mul (ca_mul
      (continuousAt_pi.mpr fun (_ : Unit) => hXk k)
      (continuousAt_const (y := (eBlock (ι := ι) k)ᵀ))) hAinv) hAinvT))
      (continuousAt_const (y := Matrix.kroneckerComm ℝ Σι Σι))
    exact (ht1.add ((hcoef k).smul (ca_vmv hc1 (ca_vec (hMk k))))).sub
      ((hWk k).smul (ca_kr (continuousAt_pi.mpr fun (_ : Unit) => hX) (hAJA k)))
  have hμν : ContinuousAt (fun θ' => hessMuNuMatrix ι (paramMu ι θ') (paramXi ι θ') (paramNu ι θ')
      y) θ := continuousAt_pi.mpr fun p => continuousAt_pi.mpr fun k => by
    simp_rw [hessMuNuMatrix_def, Matrix.of_apply]
    exact (hμν_c k).mul ((continuous_apply p).continuousAt.comp (huk k))
  have hΞΞ : ContinuousAt (fun θ' => (xiUnpackMat ι)ᵀ *
      hessXiXiMatrix ι (paramMu ι θ') (paramXi ι θ') (paramNu ι θ') y * xiUnpackMat ι) θ := by
    refine ca_mul (ca_mul continuousAt_const ?_) continuousAt_const; simp_rw [hessXiXiMatrix_def]
    exact (ca_mul (ca_kr hAinv hAinvT) continuousAt_const).add (ca_sum _ fun k _ =>
      ((hcoef k).smul (ca_vmv (ca_vec (hMk k)) (ca_vec (hMk k)))).sub ((hWk k).smul
        (((ca_mul (ca_kr (ca_tr (hMk k)) hAinvT) continuousAt_const).add
          (ca_kr (ca_vmv hX hX) (hAJA k))).add
          (ca_mul (ca_kr hAinv (hMk k)) continuousAt_const))))
  have hΞν : ContinuousAt (fun θ' => (xiUnpackMat ι)ᵀ *
      hessXiNuMatrix ι (paramMu ι θ') (paramXi ι θ') (paramNu ι θ') y) θ :=
    ca_mul continuousAt_const (continuousAt_pi.mpr fun u => continuousAt_pi.mpr fun k =>
      ((hμν_c k).mul (ca_ent (hMk k) u.2 u.1)).congr (Filter.Eventually.of_forall fun θ' => by
        dsimp only; rw [hessXiNuMatrix_apply, hessXiNuVector_def, Matrix.coe_vecLinearEquiv]; rfl))
  have hνν (k : κ) : ContinuousAt
      (fun θ' => hessThetaNuNuDiag ι (paramMu ι θ') (paramXi ι θ') (paramNu ι θ') y k) θ := by
    have hνk := hθ.2 k; simp_rw [hessThetaNuNuDiag_def]
    have hp {z : ℝ} (hz : 0 < z) : ContinuousAt (Real.polygamma 1) z :=
      (Real.differentiableAt_polygamma 1 fun n => by
        linarith [Nat.cast_nonneg (α := ℝ) n]).continuousAt
    exact (((continuousAt_const.mul (ContinuousAt.comp (g := Real.polygamma 1)
      (f := fun θ' => (paramNu ι θ' k + (Fintype.card (ι k) : ℝ)) / 2) (hp (by positivity))
      (((hν k).add continuousAt_const).div_const 2))).sub (continuousAt_const.mul
      (ContinuousAt.comp (g := Real.polygamma 1) (f := fun θ' => paramNu ι θ' k / 2)
        (hp (by positivity)) ((hν k).div_const 2)))).add (continuousAt_const.div
      (continuousAt_const.mul (hν k)) (ne_of_gt (mul_pos two_pos hνk)))).add
      ((continuousAt_const.div (continuousAt_const.mul ((hν k).add continuousAt_const))
        (mul_ne_zero two_ne_zero (hden k))).mul (((hWk k).pow 2).sub
        (continuousAt_const.mul (hWk k))))
  refine continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b => ?_
  simp_rw [hessThetaMatrix_def, Matrix.of_apply]
  match a, b with
  | .inl p, .inl p' => exact ca_ent hμμ p p'
  | .inl p, .inr (.inl j) | .inr (.inl j), .inl p => exact ca_ent hμΞ ((), p) j
  | .inl p, .inr (.inr k) | .inr (.inr k), .inl p => exact ca_ent hμν p k
  | .inr (.inl j), .inr (.inl j') => exact ca_ent hΞΞ j j'
  | .inr (.inl j), .inr (.inr k) | .inr (.inr k), .inr (.inl j) => exact ca_ent hΞν j k
  | .inr (.inr k), .inr (.inr k') =>
    dsimp only; by_cases hkk' : k = k'
    · subst hkk'; simp_rw [Matrix.diagonal_apply_eq]; exact hνν k
    · simp_rw [Matrix.diagonal_apply_ne _ hkk']; exact continuousAt_const

/-! ### 3. Full Identified Fisher Matrix, Bartlett Identity, and Strict Positive Definiteness -/

/-- Full identified Fisher information matrix $\mathcal{I}_\theta$ in `ConvTParamIdx ι`. -/
def fisherThetaMatrix (θ : EucParam) : Matrix (ConvTParamIdx ι) (ConvTParamIdx ι) ℝ :=
  let Ξ := paramXi ι θ; let ν := paramNu ι θ
  Matrix.of fun a b => match a, b with
    | .inl p, .inl p' => fisherMuMatrix ι Ξ ν p p'
    | .inr (.inl j), .inr (.inl j') =>
        ((xiUnpackMat ι)ᵀ * fisherXiMatrix ι Ξ ν * xiUnpackMat ι) j j'
    | .inr (.inl j), .inr (.inr k) | .inr (.inr k), .inr (.inl j) =>
        ((xiUnpackMat ι)ᵀ * fisherXiNuMatrix ι Ξ ν) j k
    | .inr (.inr k), .inr (.inr k') => fisherNuMatrix ι ν k k'
    | _, _ => 0
theorem fisherThetaMatrix_def (θ : EucParam) :
    fisherThetaMatrix ι θ = let Ξ := paramXi ι θ; let ν := paramNu ι θ
      Matrix.of fun a b => match a, b with
        | .inl p, .inl p' => fisherMuMatrix ι Ξ ν p p'
        | .inr (.inl j), .inr (.inl j') =>
            ((xiUnpackMat ι)ᵀ * fisherXiMatrix ι Ξ ν * xiUnpackMat ι) j j'
        | .inr (.inl j), .inr (.inr k) | .inr (.inr k), .inr (.inl j) =>
            ((xiUnpackMat ι)ᵀ * fisherXiNuMatrix ι Ξ ν) j k
        | .inr (.inr k), .inr (.inr k') => fisherNuMatrix ι ν k k'
        | _, _ => 0 := by rfl

theorem isSymm_fisherThetaMatrix (θ : EucParam) : (fisherThetaMatrix ι θ).IsSymm := by
  ext a b; rw [Matrix.transpose_apply, fisherThetaMatrix_def]
  rcases a with p | j | k <;> rcases b with p' | j' | k' <;> simp only [Matrix.of_apply]
  · exact congrFun (congrFun (isSymm_fisherMuMatrix ι (paramXi ι θ) (paramNu ι θ)).eq p) p'
  · have hsym : ((xiUnpackMat ι)ᵀ * fisherXiMatrix ι (paramXi ι θ) (paramNu ι θ) *
        xiUnpackMat ι).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (isSymm_fisherXiMatrix ι _ _).eq, Matrix.mul_assoc]
    exact congrFun (congrFun hsym.eq j) j'
  · by_cases h : k = k'; · subst h; simp [fisherNuMatrix_def]
    · simp [fisherNuMatrix_def, h, Ne.symm h]
theorem fisherXi_identified_block_eq {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    (hpd : ∀ k, (subBlock Ξ k k).PosDef) {ν : κ → ℝ} (hν : ∀ k, 2 < ν k) :
    (xiUnpackMat ι)ᵀ * (((identifiedJacobianMatrix ι Ξ).pinv)ᵀ * fisherXiMatrix ι Ξ ν *
        (identifiedJacobianMatrix ι Ξ).pinv) * xiUnpackMat ι =
      (xiUnpackMat ι)ᵀ * fisherXiMatrix ι Ξ ν * xiUnpackMat ι := by
  rw [fisherXi_identified_congruence ι hΞ hpd hν]
  have hU := xiDiagSymmProjMatrix_mul_xiUnpackMat ι
  have hUT : (xiUnpackMat ι)ᵀ * xiDiagSymmProjMatrix ι = (xiUnpackMat ι)ᵀ := by
    rw [← (isSymm_xiDiagSymmProjMatrix ι).eq, ← Matrix.transpose_mul, hU]
  simp only [Matrix.mul_assoc, hU]; rw [← Matrix.mul_assoc (xiUnpackMat ι)ᵀ, hUT]
theorem integrable_scoreTheta {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (hν : ∀ k, 1 < paramNu ι θ k) : Integrable (scoreTheta ι θ)
      (convTMeasure ι (paramMu ι θ) (paramXi ι θ) fun k => (paramNu ι θ k : WithTop ℝ)) := by
  have hν0 : ∀ k, 0 < paramNu ι θ k := fun k => by linarith [hν k]
  rw [integrable_euclideanSpace_iff]; rintro (p | j | k)
  · exact integrable_euclideanSpace_iff.mp (integrable_scoreMu ι (paramMu ι θ) hΞ hν0) p
  · simp only [scoreTheta_inr_inl, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vec]
    exact integrable_finsetSum _ fun u _ =>
      (integrable_matrix_iff.mp (integrable_scoreXi ι (paramMu ι θ) hΞ hν) u.2 u.1).const_mul _
  · exact integrable_scoreNu ι (paramMu ι θ) hΞ hν0 k
theorem integral_scoreTheta_eq_zero {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (hν : ∀ k, 1 < paramNu ι θ k) : ∫ y, scoreTheta ι θ y
      ∂(convTMeasure ι (paramMu ι θ) (paramXi ι θ) fun k => (paramNu ι θ k : WithTop ℝ)) = 0 := by
  have hν0 : ∀ k, 0 < paramNu ι θ k := fun k => by linarith [hν k]
  ext idx; rw [integral_euclideanSpace_apply (integrable_scoreTheta ι hΞ hν), PiLp.zero_apply]
  rcases idx with p | j | k
  · rw [show (fun y => scoreTheta ι θ y (.inl p)) = fun y =>
        scoreMu ι (paramMu ι θ) (paramXi ι θ) (paramNu ι θ) y p from rfl,
      ← integral_euclideanSpace_apply (integrable_scoreMu ι (paramMu ι θ) hΞ hν0),
      integral_scoreMu_eq_zero ι (paramMu ι θ) hΞ hν0, PiLp.zero_apply]
  · simp only [scoreTheta_inr_inl, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vec]
    rw [integral_finsetSum _ fun u _ =>
      (integrable_matrix_iff.mp (integrable_scoreXi ι (paramMu ι θ) hΞ hν) u.2 u.1).const_mul _]
    exact Finset.sum_eq_zero fun u _ => by
      rw [integral_const_mul, ← integral_matrix_apply (integrable_scoreXi ι (paramMu ι θ) hΞ hν),
        integral_scoreXi_eq_zero ι (paramMu ι θ) hΞ hν, Matrix.zero_apply, mul_zero]
  · exact integral_scoreNu_eq_zero ι (paramMu ι θ) hΞ hν0 k

private lemma vecMulVec_scoreTheta_entry {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (hν : ∀ k, 2 < paramNu ι θ k) (a b : ConvTParamIdx ι) :
    let P := convTMeasure ι (paramMu ι θ) (paramXi ι θ) fun k => (paramNu ι θ k : WithTop ℝ)
    Integrable (fun y => scoreTheta ι θ y a * scoreTheta ι θ y b) P ∧
      ∫ y, scoreTheta ι θ y a * scoreTheta ι θ y b ∂P = fisherThetaMatrix ι θ a b := by
  intro P; set μ := paramMu ι θ; set Ξ := paramXi ι θ; set ν := paramNu ι θ; set s := scoreTheta ι θ
  have hν0 : ∀ k, 0 < ν k := fun k => by linarith [hν k]
  have hν1 : ∀ k, 1 < ν k := fun k => by linarith [hν k]
  have hμμ := integrable_vecMulVec_scoreMu ι μ hΞ hν0
  have hμΞ := integrable_vecMulVec_scoreMu_scoreXi ι μ hΞ hν1
  have hΞΞ := integral_matrix_mul_lr (xiUnpackMat ι)ᵀ (xiUnpackMat ι)
    (integrable_vecMulVec_vec_scoreXi ι μ hΞ hν)
  have hΞν := integral_matrix_mul_lr (xiUnpackMat ι)ᵀ (1 : Matrix κ κ ℝ)
    (integrable_vecMulVec_vec_scoreXi_scoreNu ι μ hΞ hν1)
  have hνν := integrable_vecMulVec_scoreNu ι μ hΞ hν0
  have hmuXi (p : Σι) (j : XiParamIdx ι) :
      Integrable (fun y => s y (.inl p) * s y (.inr (.inl j))) P ∧
      ∫ y, s y (.inl p) * s y (.inr (.inl j)) ∂P = 0 := by
    rw [show (fun y => s y (.inl p) * s y (.inr (.inl j))) = fun y => ∑ u : Σι × Σι,
        xiUnpackMat ι u j * Matrix.vecMulVec (scoreMu ι μ Ξ ν y).ofLp (scoreXi ι μ Ξ ν y).vec p u
      from funext fun y => by simp [s, μ, Ξ, ν, scoreTheta_inl, scoreTheta_inr_inl, Matrix.mulVec,
        dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_left_comm]]
    exact ⟨integrable_finsetSum _ fun u _ => (integrable_matrix_iff.mp hμΞ p u).const_mul _, by
      rw [integral_finsetSum _ fun u _ => (integrable_matrix_iff.mp hμΞ p u).const_mul _]
      exact Finset.sum_eq_zero fun u _ => by rw [integral_const_mul, ← integral_matrix_apply hμΞ,
        integral_vecMulVec_scoreMu_scoreXi_eq_zero ι μ hΞ hν1, Matrix.zero_apply, mul_zero]⟩
  have hmuNu (p : Σι) (k : κ) : Integrable (fun y => s y (.inl p) * s y (.inr (.inr k))) P ∧
      ∫ y, s y (.inl p) * s y (.inr (.inr k)) ∂P = 0 := by
    have hi := integrable_scoreNu_smul_scoreMu ι μ hΞ hν0 k
    rw [show (fun y => s y (.inl p) * s y (.inr (.inr k))) = fun y =>
        (scoreNu ι μ Ξ ν y k • scoreMu ι μ Ξ ν y) p from funext fun y => by
      simp [s, μ, Ξ, ν, scoreTheta_inl, scoreTheta_inr_inr, mul_comm]]
    exact ⟨integrable_euclideanSpace_iff.mp hi p, by rw [← integral_euclideanSpace_apply hi,
      integral_scoreNu_smul_scoreMu_eq_zero ι μ hΞ hν0 k, PiLp.zero_apply]⟩
  have hxiNu (j : XiParamIdx ι) (k : κ) :
      Integrable (fun y => s y (.inr (.inl j)) * s y (.inr (.inr k))) P ∧
      ∫ y, s y (.inr (.inl j)) * s y (.inr (.inr k)) ∂P =
        ((xiUnpackMat ι)ᵀ * fisherXiNuMatrix ι Ξ ν) j k := by
    rw [show (fun y => s y (.inr (.inl j)) * s y (.inr (.inr k))) = fun y => ((xiUnpackMat ι)ᵀ *
        Matrix.vecMulVec (scoreXi ι μ Ξ ν y).vec (scoreNu ι μ Ξ ν y) * (1 : Matrix κ κ ℝ)) j k
      from funext fun y => by simp [s, μ, Ξ, ν, scoreTheta_inr_inl, scoreTheta_inr_inr,
        Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.vecMulVec_apply]]
    exact ⟨integrable_matrix_iff.mp hΞν.1 j k, by rw [← integral_matrix_apply hΞν.1, hΞν.2,
      integral_vecMulVec_vec_scoreXi_scoreNu_eq ι μ hΞ hν1, Matrix.mul_one]⟩
  have hcomm {f g : EucΞ → ℝ} {c : ℝ} (h : Integrable (fun y => f y * g y) P ∧
      ∫ y, f y * g y ∂P = c) : Integrable (fun y => g y * f y) P ∧ ∫ y, g y * f y ∂P = c := by
    simpa only [mul_comm] using h
  rcases a with p | j | k <;> rcases b with p' | j' | k'
  · exact ⟨integrable_matrix_iff.mp hμμ p p', by rw [show (fun y => s y (.inl p) * s y (.inl p')) =
        fun y => Matrix.vecMulVec (scoreMu ι μ Ξ ν y).ofLp (scoreMu ι μ Ξ ν y).ofLp p p' from rfl,
      ← integral_matrix_apply hμμ, integral_vecMulVec_scoreMu_eq ι μ hΞ hν0]; rfl⟩
  · exact hmuXi p j'
  · exact hmuNu p k'
  · exact hcomm (hmuXi p' j)
  · rw [show (fun y => s y (.inr (.inl j)) * s y (.inr (.inl j'))) = fun y => ((xiUnpackMat ι)ᵀ *
        Matrix.vecMulVec (scoreXi ι μ Ξ ν y).vec (scoreXi ι μ Ξ ν y).vec * xiUnpackMat ι) j j'
      from funext fun y => by simp [s, μ, Ξ, ν, scoreTheta_inr_inl, Matrix.mul_vecMulVec,
        Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, Matrix.vecMulVec_apply]]
    exact ⟨integrable_matrix_iff.mp hΞΞ.1 j j', by
      rw [← integral_matrix_apply hΞΞ.1, hΞΞ.2, integral_vecMulVec_vec_scoreXi_eq ι μ hΞ hν]; rfl⟩
  · exact hxiNu j k'
  · exact hcomm (hmuNu p' k)
  · exact hcomm (hxiNu j' k)
  · exact ⟨integrable_matrix_iff.mp hνν k k', by rw [show (fun y => s y (.inr (.inr k)) *
        s y (.inr (.inr k'))) = fun y => Matrix.vecMulVec (scoreNu ι μ Ξ ν y)
        (scoreNu ι μ Ξ ν y) k k' from rfl, ← integral_matrix_apply hνν,
      integral_vecMulVec_scoreNu_eq ι μ hΞ hν0]; rfl⟩

theorem integrable_vecMulVec_scoreTheta {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (hν : ∀ k, 2 < paramNu ι θ k) :
    Integrable (fun y => Matrix.vecMulVec (scoreTheta ι θ y).ofLp (scoreTheta ι θ y).ofLp)
      (convTMeasure ι (paramMu ι θ) (paramXi ι θ) fun k => (paramNu ι θ k : WithTop ℝ)) :=
  integrable_matrix_iff.mpr fun a b => (vecMulVec_scoreTheta_entry ι hΞ hν a b).1
theorem integral_vecMulVec_scoreTheta_eq_fisherThetaMatrix {θ : EucParam}
    (hΞ : (paramXi ι θ).det ≠ 0) (hν : ∀ k, 2 < paramNu ι θ k) :
    ∫ y, Matrix.vecMulVec (scoreTheta ι θ y).ofLp (scoreTheta ι θ y).ofLp
        ∂(convTMeasure ι (paramMu ι θ) (paramXi ι θ) fun k => (paramNu ι θ k : WithTop ℝ)) =
      fisherThetaMatrix ι θ := by
  ext a b; rw [integral_matrix_apply (integrable_vecMulVec_scoreTheta ι hΞ hν)]
  exact (vecMulVec_scoreTheta_entry ι hΞ hν a b).2
theorem memLp_scoreTheta_two {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (hν : ∀ k, 2 < paramNu ι θ k) : MemLp (scoreTheta ι θ) 2
      (convTMeasure ι (paramMu ι θ) (paramXi ι θ) fun k => (paramNu ι θ k : WithTop ℝ)) := by
  rw [memLp_two_iff_integrable_sq_norm
    (integrable_scoreTheta ι hΞ (fun k => by linarith [hν k])).aestronglyMeasurable,
    show (fun y => ‖scoreTheta ι θ y‖ ^ 2) = fun y => ∑ a, scoreTheta ι θ y a * scoreTheta ι θ y a
      from funext fun y => by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq]]
  exact integrable_finsetSum _ fun a _ => (vecMulVec_scoreTheta_entry ι hΞ hν a a).1
theorem covMatrix_map_scoreTheta_eq_fisherThetaMatrix {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (hν : ∀ k, 2 < paramNu ι θ k) :
    TauCeti.covMatrix ((convTMeasure ι (paramMu ι θ) (paramXi ι θ)
        fun k => (paramNu ι θ k : WithTop ℝ)).map (scoreTheta ι θ)) =
      fisherThetaMatrix ι θ := by
  set P := convTMeasure ι (paramMu ι θ) (paramXi ι θ) fun k => (paramNu ι θ k : WithTop ℝ)
  have h1 := integrable_scoreTheta ι hΞ (fun k => by linarith [hν k])
  have hmeas : AEMeasurable (scoreTheta ι θ) P := h1.aestronglyMeasurable.aemeasurable
  ext a b; rw [TauCeti.covMatrix_apply, covariance]
  have hmean (c : ConvTParamIdx ι) : ∫ z, z c ∂(P.map (scoreTheta ι θ)) = 0 := by
    rw [integral_map hmeas (PiLp.continuous_apply 2 _ c).aestronglyMeasurable,
      ← integral_euclideanSpace_apply h1,
      integral_scoreTheta_eq_zero ι hΞ (fun k => by linarith [hν k]), PiLp.zero_apply]
  have hc : Continuous fun z : EucParam => z a * z b :=
    (PiLp.continuous_apply 2 _ a).mul (PiLp.continuous_apply 2 _ b)
  simp_rw [hmean, sub_zero]; rw [integral_map hmeas hc.aestronglyMeasurable]
  exact (vecMulVec_scoreTheta_entry ι hΞ hν a b).2

private lemma hessThetaMatrix_entry_int {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (hν : ∀ k, 2 < paramNu ι θ k) (a b : ConvTParamIdx ι) :
    let P := convTMeasure ι (paramMu ι θ) (paramXi ι θ) fun k => (paramNu ι θ k : WithTop ℝ)
    Integrable (fun y => hessThetaMatrix ι θ y a b) P ∧
      ∫ y, hessThetaMatrix ι θ y a b ∂P = -(fisherThetaMatrix ι θ a b) := by
  intro P; set μ := paramMu ι θ; set Ξ := paramXi ι θ; set ν := paramNu ι θ
  have hν0 : ∀ k, 0 < ν k := fun k => by linarith [hν k]
  have hν1 : ∀ k, 1 < ν k := fun k => by linarith [hν k]
  have hμμ := integrable_hessMuMu ι μ hΞ hν0
  let I1 : Matrix (Unit × Σι) (Unit × Σι) ℝ := 1
  have hμΞ := integral_matrix_mul_lr I1 (xiUnpackMat ι) (integrable_hessMuXiMatrix ι μ hΞ hν1)
  have hΞΞ := integral_matrix_mul_lr (xiUnpackMat ι)ᵀ (xiUnpackMat ι)
    (integrable_hessXiXiMatrix ι μ hΞ hν)
  have hΞν := integral_matrix_mul_lr (xiUnpackMat ι)ᵀ (1 : Matrix κ κ ℝ)
    (integrable_hessXiNuMatrix ι μ hΞ hν1)
  have hmuXi (p : Σι) (j : XiParamIdx ι) :
      Integrable (fun y => (hessMuXiMatrix ι μ Ξ ν y * xiUnpackMat ι) ((), p) j) P ∧
      ∫ y, (hessMuXiMatrix ι μ Ξ ν y * xiUnpackMat ι) ((), p) j ∂P = 0 := by
    rw [show (fun y => (hessMuXiMatrix ι μ Ξ ν y * xiUnpackMat ι) ((), p) j) = fun y =>
        (I1 * hessMuXiMatrix ι μ Ξ ν y * xiUnpackMat ι) ((), p) j from funext fun _ => by simp [I1]]
    exact ⟨integrable_matrix_iff.mp hμΞ.1 ((), p) j, by rw [← integral_matrix_apply hμΞ.1, hμΞ.2,
      show I1 = 1 from rfl, Matrix.one_mul,
      neg_eq_zero.mp (integral_hessMuXiMatrix_eq_zero ι μ hΞ hν1), Matrix.zero_mul,
      Matrix.zero_apply]⟩
  have hmuNu (p : Σι) (k : κ) : Integrable (fun y => hessMuNuMatrix ι μ Ξ ν y p k) P ∧
      ∫ y, hessMuNuMatrix ι μ Ξ ν y p k ∂P = 0 := by
    rw [show (fun y => hessMuNuMatrix ι μ Ξ ν y p k) = fun y =>
        deriv (fun t => scoreMu ι μ Ξ (Function.update ν k t) y) (ν k) p from funext fun y => by
      rw [(hasDerivAt_scoreMu_nu ι μ Ξ hν0 k y).deriv, hessMuNuMatrix_def]; simp]
    have hi := integrable_deriv_scoreMu_nu ι μ hΞ hν0 k
    exact ⟨integrable_euclideanSpace_iff.mp hi p, by rw [← integral_euclideanSpace_apply hi,
      neg_eq_zero.mp (integral_deriv_scoreMu_nu_eq_zero ι μ hΞ hν0 k), PiLp.zero_apply]⟩
  have hxiNu (j : XiParamIdx ι) (k : κ) :
      Integrable (fun y => ((xiUnpackMat ι)ᵀ * hessXiNuMatrix ι μ Ξ ν y) j k) P ∧
      ∫ y, ((xiUnpackMat ι)ᵀ * hessXiNuMatrix ι μ Ξ ν y) j k ∂P =
        -((xiUnpackMat ι)ᵀ * fisherXiNuMatrix ι Ξ ν) j k := by
    rw [show (fun y => ((xiUnpackMat ι)ᵀ * hessXiNuMatrix ι μ Ξ ν y) j k) = fun y =>
        ((xiUnpackMat ι)ᵀ * hessXiNuMatrix ι μ Ξ ν y * (1 : Matrix κ κ ℝ)) j k
      from funext fun _ => by rw [Matrix.mul_one]]
    exact ⟨integrable_matrix_iff.mp hΞν.1 j k, by rw [← integral_matrix_apply hΞν.1, hΞν.2,
      Matrix.mul_one, neg_eq_iff_eq_neg.mp (integral_hessXiNuMatrix_eq ι μ hΞ hν1), Matrix.mul_neg,
      Matrix.neg_apply]⟩
  simp_rw [hessThetaMatrix_def, fisherThetaMatrix_def, Matrix.of_apply]
  match a, b with
  | .inl p, .inl p' => exact ⟨integrable_matrix_iff.mp hμμ p p', by rw [← integral_matrix_apply hμμ,
      neg_eq_iff_eq_neg.mp (integral_hessMuMu_eq ι μ hΞ hν0), Matrix.neg_apply]⟩
  | .inl p, .inr (.inl j) | .inr (.inl j), .inl p => simpa using hmuXi p j
  | .inl p, .inr (.inr k) | .inr (.inr k), .inl p => simpa using hmuNu p k
  | .inr (.inl j), .inr (.inl j') => exact ⟨integrable_matrix_iff.mp hΞΞ.1 j j', by
      rw [← integral_matrix_apply hΞΞ.1, hΞΞ.2,
        neg_eq_iff_eq_neg.mp (integral_hessXiXiMatrix_eq ι μ hΞ hν), Matrix.mul_neg,
        Matrix.neg_mul, Matrix.neg_apply]⟩
  | .inr (.inl j), .inr (.inr k) | .inr (.inr k), .inr (.inl j) => exact hxiNu j k
  | .inr (.inr k), .inr (.inr k') =>
    dsimp only; by_cases hkk' : k = k'
    · subst hkk'; simp only [Matrix.diagonal_apply_eq, fisherNuMatrix_def]
      rw [show (fun y => hessThetaNuNuDiag ι μ Ξ ν y k) = fun y => deriv (fun t =>
          scoreNu ι μ Ξ (Function.update ν k t) y k) (ν k) from funext fun y => by
        rw [(hasDerivAt_scoreNu_nu_same ι μ Ξ hν0 k y).deriv, hessThetaNuNuDiag_def]]
      have heq := integral_deriv_scoreNu_nu_eq ι μ hΞ hν0 k k; simp only [↓reduceIte] at heq
      exact ⟨integrable_deriv_scoreNu_nu ι μ hΞ hν0 k k, by linarith⟩
    · simp only [Matrix.diagonal_apply_ne _ hkk', fisherNuMatrix_def, neg_zero]
      exact ⟨integrable_zero _ _ _, by simp⟩
theorem integrable_hessThetaMatrix {θ : EucParam} (hΞ : (paramXi ι θ).det ≠ 0)
    (hν : ∀ k, 2 < paramNu ι θ k) : Integrable (hessThetaMatrix ι θ)
      (convTMeasure ι (paramMu ι θ) (paramXi ι θ) fun k => (paramNu ι θ k : WithTop ℝ)) :=
  integrable_matrix_iff.mpr fun a b => (hessThetaMatrix_entry_int ι hΞ hν a b).1
theorem integral_hessThetaMatrix_eq_neg_fisherThetaMatrix {θ : EucParam}
    (hΞ : (paramXi ι θ).det ≠ 0) (hν : ∀ k, 2 < paramNu ι θ k) :
    ∫ y, hessThetaMatrix ι θ y
        ∂(convTMeasure ι (paramMu ι θ) (paramXi ι θ) fun k => (paramNu ι θ k : WithTop ℝ)) =
      -(fisherThetaMatrix ι θ) := by
  ext a b; rw [integral_matrix_apply (integrable_hessThetaMatrix ι hΞ hν), Matrix.neg_apply]
  exact (hessThetaMatrix_entry_int ι hΞ hν a b).2
private lemma continuous_scoreTheta_y {θ : EucParam} (hν : ∀ k, 0 < paramNu ι θ k) :
    Continuous (fun y : EucΞ => scoreTheta ι θ y) := by
  set μ := paramMu ι θ; set Ξ := paramXi ι θ; set ν := paramNu ι θ
  have hX : Continuous (convTResponse ι μ Ξ) :=
    (Ξ⁻¹.toEuclideanLin.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).congr fun y => (convTResponse_def ι μ Ξ y).symm
  have hXk (k : κ) : Continuous (convTClusterResponse ι μ Ξ k) :=
    ((eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp hX).congr fun y =>
      (convTClusterResponse_def ι μ Ξ k y).symm
  have hWk (k : κ) : Continuous fun y => convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) := by
    simp_rw [convTWeight_def]
    exact continuous_const.div (continuous_const.add ((hXk k).norm.pow 2))
      fun _ => ne_of_gt (add_pos_of_pos_of_nonneg (hν k) (sq_nonneg _))
  change Continuous fun y : EucΞ => WithLp.toLp 2 (fun i => scoreTheta ι θ y i)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx =>
    continuous_iff_continuousAt.mpr fun y => ?_); rcases idx with p | j | k
  · simp_rw [scoreTheta_inl, scoreMu_def, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul]
    exact ca_sum _ fun k _ => (hWk k).continuousAt.mul (((PiLp.continuous_apply 2 _ p).comp
      ((Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin.continuous_of_finiteDimensional.comp
        (hXk k))).continuousAt)
  · simp_rw [scoreTheta_inr_inl, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vec,
      scoreXi_def, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.vecMulVec_apply]
    exact ca_sum _ fun u _ => continuousAt_const.mul ((ca_sum _ fun k _ =>
      (hWk k).continuousAt.mul (ca_sum _ fun i _ => continuousAt_const.mul
        (((PiLp.continuous_apply 2 _ i).comp (hXk k)).continuousAt.mul
          ((PiLp.continuous_apply 2 _ u.1).comp hX).continuousAt))).sub continuousAt_const)
  · simp_rw [scoreTheta_inr_inr, scoreNu_def]
    exact continuousAt_const.mul ((continuousAt_const.sub (hWk k).continuousAt).sub
      ((continuousAt_const.add (((hXk k).norm.pow 2).div_const (ν k)).continuousAt).log
        (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg _) (hν k).le)))))

/-- Strict positive definiteness of the full identified Fisher information matrix
$\mathcal{I}_\theta \succ 0$ when $\det \Xi \neq 0$, every diagonal block $\Xi_{kk} \succ 0$,
$\nu_k > 2$, and every cluster $\iota(k)$ is nonempty. -/
theorem posDef_fisherThetaMatrix [∀ k, Nonempty (ι k)] {θ : EucParam}
    (hΞ : (paramXi ι θ).det ≠ 0) (hpd : ∀ k, (subBlock (paramXi ι θ) k k).PosDef)
    (hν : ∀ k, 2 < paramNu ι θ k) : (fisherThetaMatrix ι θ).PosDef := by
  set μ := paramMu ι θ; set Ξ := paramXi ι θ; set ν := paramNu ι θ
  set P := convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)
  have hν0 : ∀ k, 0 < ν k := fun k => by linarith [hν k]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact isSymm_fisherThetaMatrix ι θ, fun {v} hv => ?_⟩
  let w : EucParam := WithLp.toLp 2 v; have hint := integrable_vecMulVec_scoreTheta ι hΞ hν
  have hint_ab (a b) : Integrable (fun y => v a * (scoreTheta ι θ y a * scoreTheta ι θ y b) * v b)
      P := ((integrable_matrix_iff.mp hint a b).const_mul _).mul_const _
  have hsq_eq (y : EucΞ) : ⟪scoreTheta ι θ y, w⟫ ^ 2 =
      ∑ a, ∑ b, v a * (scoreTheta ι θ y a * scoreTheta ι θ y b) * v b := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp [w]; ring
  have hquad : v ⬝ᵥ fisherThetaMatrix ι θ *ᵥ v = ∫ y, ⟪scoreTheta ι θ y, w⟫ ^ 2 ∂P := by
    rw [← integral_vecMulVec_scoreTheta_eq_fisherThetaMatrix ι hΞ hν]; simp_rw [hsq_eq]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint_ab a b]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_; rw [integral_finsetSum _ fun b _ => hint_ab a b]
    exact Finset.sum_congr rfl fun b _ => by
      rw [integral_matrix_apply hint, integral_mul_const, integral_const_mul, mul_assoc]; rfl
  rw [star_trivial, hquad]
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h0 => hv ?_
  have hint_sq : Integrable (fun y => ⟪scoreTheta ι θ y, w⟫ ^ 2) P := by
    simp_rw [hsq_eq]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint_ab a b
  have hae : (fun y => ⟪scoreTheta ι θ y, w⟫ ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp h0.symm
  have hzero_all (y : EucΞ) : ⟪scoreTheta ι θ y, w⟫ = 0 := by
    by_contra hne; let U : Set EucΞ := {z | 0 < ⟪scoreTheta ι θ z, w⟫ ^ 2}
    have hU : IsOpen U :=
      isOpen_lt continuous_const (((continuous_scoreTheta_y ι hν0).inner continuous_const).pow 2)
    have hPU : P U = 0 := measure_mono_null (fun _ (hz : 0 < ⟪_, _⟫ ^ 2) => ne_of_gt hz) hae
    rw [show P = convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ) from rfl,
      convTMeasure_eq_withDensity ι μ hΞ (fun k => WithTop.coe_pos.mpr (hν0 k)),
      withDensity_apply _ hU.measurableSet] at hPU
    have hpdf0 := (setLIntegral_eq_zero_iff hU.measurableSet (by fun_prop : Measurable fun z =>
      ENNReal.ofReal (convTPDFReal ι μ Ξ (fun k => (ν k : WithTop ℝ)) z))).mp hPU
    refine (hU.measure_pos volume ⟨y, sq_pos_of_ne_zero hne⟩).ne' ?_
    refine measure_mono_null ?_ hpdf0; intro z hz h0z
    exact absurd (ENNReal.ofReal_eq_zero.mp (h0z hz))
      (not_le.mpr (convTPDFReal_pos ι μ hΞ (fun k => WithTop.coe_pos.mpr (hν0 k)) z))
  let e (p : Σι) : EucΞ := EuclideanSpace.single p 1
  let cl (k : κ) (x : EucΞ) := (eBlock (ι := ι) k)ᵀ.toEuclideanLin x
  let tw (k : κ) (x : EucΞ) := convTWeight ι (ν k) (cl k x)
  let nk (k : κ) : ℝ := Fintype.card (ι k)
  let g (k : κ) : ℝ := Real.digamma ((ν k + nk k) / 2) - Real.digamma (ν k / 2) + 1
  let VΞ : MatΞ := paramXi ι w; let H : MatΞ := Ξ⁻¹ * VΞ
  have hV_eq : VΞ = Ξ * H := by dsimp only [H]; rw [← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΞ), Matrix.one_mul]
  let fMu (x : EucΞ) := ∑ k, tw k x * ⟪(Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (cl k x),
    paramMu ι w⟫
  let fXi (x : EucΞ) := ((baseScoreXi ι ν x)ᵀ * H).trace
  let fNu (x : EucΞ) := ∑ k, paramNu ι w k * ((1 / 2 : ℝ) * (g k - tw k x -
    Real.log (1 + ‖cl k x‖ ^ 2 / ν k)))
  have hsum (x : EucΞ) : fMu x + fXi x + fNu x = 0 := by
    have h0 := hzero_all (convTAffineEquiv ι μ hΞ x); rw [inner_scoreTheta_eq] at h0
    rw [show ⟪scoreMu ι μ Ξ ν (convTAffineEquiv ι μ hΞ x), paramMu ι w⟫ = fMu x by
        rw [scoreMu_def, sum_inner]; exact Finset.sum_congr rfl fun k _ => by
          rw [convTClusterResponse_affineEquiv, inner_smul_left]; rfl,
      show ((scoreXi ι μ Ξ ν (convTAffineEquiv ι μ hΞ x))ᵀ * VΞ).trace = fXi x by
        rw [scoreXi_affineEquiv ι μ hΞ ν x, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc],
      show ∑ k, scoreNu ι μ Ξ ν (convTAffineEquiv ι μ hΞ x) k * paramNu ι w k = fNu x from
        Finset.sum_congr rfl fun k _ => by
          rw [scoreNu_def, convTClusterResponse_affineEquiv, mul_comm]] at h0; exact h0
  have htw_neg (k : κ) (x : EucΞ) : tw k (-x) = tw k x := by
    dsimp only [tw, cl]; rw [convTWeight_def, convTWeight_def, map_neg, norm_neg]
  have hfMu_zero (x : EucΞ) : fMu x = 0 := by
    have h1 : fMu (-x) = -fMu x := by simp only [fMu, htw_neg, cl, map_neg, inner_neg_left,
      mul_neg, Finset.sum_neg_distrib]
    have h2 : fXi (-x) = fXi x := by
      dsimp only [fXi]; rw [show baseScoreXi ι ν (-x) = baseScoreXi ι ν x by
        rw [baseScoreXi_def, baseScoreXi_def]; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        rw [show baseEk ι (-x) k = baseEk ι x k by ext p q; simp [baseEk_apply]]
        exact congrArg (· • baseEk ι x k) (htw_neg k x)]
    have h3 : fNu (-x) = fNu x := by simp only [fNu, htw_neg, cl, map_neg, norm_neg]
    linarith [hsum x, hsum (-x)]
  have hfXiNu_zero (x : EucΞ) : fXi x + fNu x = 0 := by linarith [hsum x, hfMu_zero x]
  have hcl_single (l k : κ) (i : ι k) (t : ℝ) :
      cl l (t • e ⟨k, i⟩) = if h : k = l then t • EuclideanSpace.single (h ▸ i) 1 else 0 := by
    ext j; rw [show cl l (t • e ⟨k, i⟩) j = t * (e ⟨k, i⟩) ⟨l, j⟩ by
      simp [cl, toEuclideanLin_transpose_eBlock]]
    by_cases h : k = l; · subst h; simp [e, PiLp.single_apply]
    · simp [e, h, Ne.symm h]
  have hvMu : paramMu ι w = 0 := by
    have hinv : Ξ⁻¹ *ᵥ (paramMu ι w).ofLp = 0 := by
      ext ⟨k, i⟩; have h0 := hfMu_zero (e ⟨k, i⟩)
      have hsingle (l : κ) := by simpa using hcl_single l k i 1
      rw [show fMu (e ⟨k, i⟩) = tw k (e ⟨k, i⟩) * (Ξ⁻¹ *ᵥ (paramMu ι w).ofLp) ⟨k, i⟩ by
        dsimp only [fMu]; rw [Finset.sum_eq_single k (fun l _ hlk => by
          simp [hsingle l, Ne.symm hlk]) (fun hk => (hk (Finset.mem_univ k)).elim)]
        congr 1; rw [hsingle k, dite_eq_left rfl, PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Matrix.mul_apply, Matrix.transpose_apply, eBlock_apply, PiLp.single_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]]
        at h0
      exact (mul_eq_zero.mp h0).resolve_left (convTWeight_pos ι (hν0 k) _).ne'
    have h1 := congrArg (Ξ *ᵥ ·) hinv
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΞ),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1; ext p; exact congrFun h1 p
  have hEk_trace (k : κ) (x : EucΞ) :
      ((baseEk ι x k)ᵀ * H).trace = ∑ i : ι k, ∑ q : Σι, x ⟨k, i⟩ * H ⟨k, i⟩ q * x q := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      baseEk_apply]; rw [Finset.sum_comm]
    simp_rw [show ∀ p : Σι, ∑ q : Σι, (if p.1 = k then x p * x q else 0) * H p q =
        if p.1 = k then ∑ q : Σι, x p * H p q * x q else 0 from fun p => by
      split_ifs with hp; · exact Finset.sum_congr rfl fun q _ => by ring
      · simp]
    rw [Fintype.sum_sigma, Finset.sum_eq_single k (fun l _ hlk => by simp [hlk])
      (fun hk => (hk (Finset.mem_univ k)).elim)]; simp
  have hfXi_expand (x : EucΞ) : fXi x = (∑ k, tw k x * ((baseEk ι x k)ᵀ * H).trace) - H.trace := by
    simp only [fXi, baseScoreXi_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul,
      Matrix.one_mul, Matrix.trace_sub, Matrix.transpose_sum, Matrix.sum_mul, Matrix.trace_sum,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; rfl
  have hvNu (k : κ) : paramNu ι w k = 0 := by
    obtain ⟨i₀⟩ := ‹∀ k, Nonempty (ι k)› k; by_contra hvk
    let termB (l : κ) : ℝ := |paramNu ι w l| * ((1 / 2 : ℝ) * (|g l| + (ν l + nk l) / ν l))
    let B : ℝ := (ν k + nk k) * |H ⟨k, i₀⟩ ⟨k, i₀⟩| + |H.trace| + ∑ l, termB l
    let t : ℝ := Real.sqrt (ν k * Real.exp (2 * B / |paramNu ι w k| + 1))
    have ht_sq : t ^ 2 = ν k * Real.exp (2 * B / |paramNu ι w k| + 1) :=
      Real.sq_sqrt (by have hνk := hν0 k; positivity)
    let x : EucΞ := t • e ⟨k, i₀⟩
    have hcl_k : ‖cl k x‖ ^ 2 = t ^ 2 := by
      rw [hcl_single, dite_eq_left rfl, EuclideanSpace.norm_sq_eq]
      simp [PiLp.single_apply, Real.norm_eq_abs]
    have hxi_bd : |fXi x| ≤ (ν k + nk k) * |H ⟨k, i₀⟩ ⟨k, i₀⟩| + |H.trace| := by
      rw [hfXi_expand, show ∑ l, tw l x * ((baseEk ι x l)ᵀ * H).trace =
          tw k x * t ^ 2 * H ⟨k, i₀⟩ ⟨k, i₀⟩ by
        rw [Finset.sum_eq_single k (fun l _ hlk => by
            rw [hEk_trace, Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun q _ => by
              simp [x, e, PiLp.single_apply, hlk], mul_zero])
          (fun hk => (hk (Finset.mem_univ k)).elim), hEk_trace]
        simp [x, e, PiLp.single_apply]; ring]
      have htw_mul : 0 ≤ tw k x * t ^ 2 ∧ tw k x * t ^ 2 ≤ ν k + nk k := by
        have hνk := hν0 k; have hden : 0 < ν k + t ^ 2 := by positivity
        rw [show tw k x = (ν k + nk k) / (ν k + t ^ 2) by simp [tw, convTWeight_def, hcl_k, nk]]
        exact ⟨by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ hden]
                                 nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (ι k))]⟩
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg htw_mul.1]; gcongr; exact htw_mul.2
    have hfNu_eq : fNu x = (∑ l, paramNu ι w l * ((1 / 2 : ℝ) * (g l - tw l x))) -
        paramNu ι w k * ((1 / 2 : ℝ) * Real.log (1 + t ^ 2 / ν k)) := by
      dsimp only [fNu]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase Finset.univ (fun l => paramNu ι w l * ((1 / 2 : ℝ) * (g l - tw l x)))
          (Finset.mem_univ k), hcl_k, show ∑ l ∈ Finset.univ.erase k, paramNu ι w l *
            ((1 / 2 : ℝ) * (g l - tw l x - Real.log (1 + ‖cl l x‖ ^ 2 / ν l))) =
          ∑ l ∈ Finset.univ.erase k, paramNu ι w l * ((1 / 2 : ℝ) * (g l - tw l x)) from
        Finset.sum_congr rfl fun l hl => by
          rw [hcl_single, dite_eq_right (Finset.ne_of_mem_erase hl).symm]; simp]; ring
    have hlog_bd : |paramNu ι w k| * ((1 / 2 : ℝ) * Real.log (1 + t ^ 2 / ν k)) ≤ B := by
      have hlog_nn : 0 ≤ Real.log (1 + t ^ 2 / ν k) :=
        Real.log_nonneg (by linarith [div_nonneg (sq_nonneg t) (hν0 k).le])
      have hsum_bd : ∑ l, |paramNu ι w l * ((1 / 2 : ℝ) * (g l - tw l x))| ≤ ∑ l, termB l :=
        Finset.sum_le_sum fun l _ => by
          dsimp only [termB]; rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
          gcongr; exact (abs_sub _ _).trans (by
            gcongr; rw [abs_of_pos (convTWeight_pos ι (hν0 l) _)]; exact convTWeight_le ι (hν0 l) _)
      have habs := (abs_add_le (fXi x) (∑ l, paramNu ι w l * ((1 / 2 : ℝ) * (g l - tw l x)))).trans
        (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      rw [show fXi x + ∑ l, paramNu ι w l * ((1 / 2 : ℝ) * (g l - tw l x)) =
          paramNu ι w k * ((1 / 2 : ℝ) * Real.log (1 + t ^ 2 / ν k)) by linarith [hfXiNu_zero x],
        abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hlog_nn)] at habs; linarith
    have hlog_gt : 2 * B / |paramNu ι w k| + 1 < Real.log (1 + t ^ 2 / ν k) := by
      rw [← Real.log_exp (2 * B / |paramNu ι w k| + 1)]
      exact Real.log_lt_log (Real.exp_pos _) (by rw [ht_sq, mul_div_cancel_left₀ _ (hν0 k).ne']
                                                 linarith)
    have hvk_pos : 0 < |paramNu ι w k| := abs_pos.mpr hvk
    have h1 : |paramNu ι w k| * ((1 / 2 : ℝ) * (2 * B / |paramNu ι w k| + 1)) =
        B + |paramNu ι w k| / 2 := by field_simp [hvk_pos.ne']
    nlinarith
  have hfXi_zero (x : EucΞ) : fXi x = 0 := by
    have : fNu x = 0 := Finset.sum_eq_zero fun k _ => by rw [hvNu k, zero_mul]
    linarith [hfXiNu_zero x]
  have hQ (x : EucΞ) : ∑ k, tw k x * ∑ i : ι k, ∑ q : Σι, x ⟨k, i⟩ * H ⟨k, i⟩ q * x q = 0 := by
    have htr : H.trace = 0 := by
      have h0 := hfXi_zero 0; rw [hfXi_expand, Finset.sum_eq_zero fun k _ => by
        rw [hEk_trace]; simp] at h0; linarith
    have h0 := hfXi_zero x; rw [hfXi_expand, htr, sub_zero] at h0; simpa only [hEk_trace] using h0
  have hH_diag (p : Σι) : H p p = 0 := by
    rcases p with ⟨k, i⟩; have h0 := hQ (e ⟨k, i⟩)
    rw [Finset.sum_eq_single k (fun l _ hlk => by simp [e, PiLp.single_apply, hlk])
      (fun hk => (hk (Finset.mem_univ k)).elim)] at h0
    simp only [e, PiLp.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Sigma.mk.inj_iff, true_and, heq_eq_eq] at h0
    exact (mul_eq_zero.mp h0).resolve_left (convTWeight_pos ι (hν0 k) _).ne'
  have hsum_pair (p q : Σι) (a b : ℝ) (m : κ) :
      let x : EucΞ := a • e p + b • e q
      ∑ r : ι m, ∑ s : Σι, x ⟨m, r⟩ * H ⟨m, r⟩ s * x s =
        (if p.1 = m then a * b * H p q else 0) + (if q.1 = m then b * a * H q p else 0) := by
    intro x; simp_rw [show ∀ r : ι m, ∑ s : Σι, x ⟨m, r⟩ * H ⟨m, r⟩ s * x s =
        x ⟨m, r⟩ * (a * H ⟨m, r⟩ p + b * H ⟨m, r⟩ q) from fun r => by
      simp only [x, e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_add,
        Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]; ring]
    simp only [x, e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, add_mul,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    have h1 (u v : Σι) (c d : ℝ) :
        ∑ r : ι m, (if (⟨m, r⟩ : Σι) = u then c * (c * H ⟨m, r⟩ u + d * H ⟨m, r⟩ v) else 0) =
          if u.1 = m then c * d * H u v else 0 := by
      rcases u with ⟨k, i⟩; by_cases hkm : k = m; · subst hkm; simp [hH_diag]; ring
      · simp [hkm, Ne.symm hkm]
    rw [h1 p q a b, show (∑ r : ι m, if (⟨m, r⟩ : Σι) = q then b * (a * H ⟨m, r⟩ p +
        b * H ⟨m, r⟩ q) else 0) = if q.1 = m then b * a * H q p else 0 by
      simp_rw [add_comm (a * _) (b * _)]; exact h1 q p b a]
  have hH_skew (k : κ) (i j : ι k) : H ⟨k, j⟩ ⟨k, i⟩ = -H ⟨k, i⟩ ⟨k, j⟩ := by
    have h0 := hQ ((1 : ℝ) • e ⟨k, i⟩ + (1 : ℝ) • e ⟨k, j⟩)
    simp_rw [hsum_pair ⟨k, i⟩ ⟨k, j⟩ 1 1] at h0
    rw [Finset.sum_eq_single k (fun l _ hlk => by simp [Ne.symm hlk])
      (fun hk => (hk (Finset.mem_univ k)).elim)] at h0; simp only [↓reduceIte, one_mul] at h0
    linarith [(mul_eq_zero.mp h0).resolve_left (convTWeight_pos ι (hν0 k) _).ne']
  have hH_off (k l : κ) (hkl : k ≠ l) (i : ι k) (j : ι l) : H ⟨k, i⟩ ⟨l, j⟩ = 0 := by
    have heq_t (t : ℝ) (ht : t ≠ 0) : ((ν k + nk k) / (ν k + t ^ 2)) * H ⟨k, i⟩ ⟨l, j⟩ +
        ((ν l + nk l) / (ν l + 1)) * H ⟨l, j⟩ ⟨k, i⟩ = 0 := by
      let x : EucΞ := t • e ⟨k, i⟩ + (1 : ℝ) • e ⟨l, j⟩; have h0 := hQ x
      rw [Finset.sum_congr rfl fun m _ => congrArg (tw m x * ·) (hsum_pair ⟨k, i⟩ ⟨l, j⟩ t 1 m)]
        at h0
      have hcl_k : ‖cl k x‖ ^ 2 = t ^ 2 := by
        rw [show cl k x = t • EuclideanSpace.single i 1 by
          ext r; simp [cl, x, e, toEuclideanLin_transpose_eBlock, PiLp.single_apply, hkl],
          EuclideanSpace.norm_sq_eq]; simp [PiLp.single_apply, Real.norm_eq_abs]
      have hcl_l : ‖cl l x‖ ^ 2 = 1 := by
        rw [show cl l x = EuclideanSpace.single j 1 by
          ext r; simp [cl, x, e, toEuclideanLin_transpose_eBlock, PiLp.single_apply, hkl.symm],
          EuclideanSpace.norm_sq_eq]; simp [PiLp.single_apply, Real.norm_eq_abs]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩),
        Finset.sum_eq_zero fun m hm => by
          rw [ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1.symm,
            ite_eq_right (Finset.mem_erase.mp hm).1.symm, add_zero, mul_zero], add_zero,
        ite_eq_left rfl, ite_eq_right hkl.symm, ite_eq_right hkl, ite_eq_left rfl, add_zero,
        zero_add, mul_one, one_mul,
        show tw k x = (ν k + nk k) / (ν k + t ^ 2) by simp [tw, convTWeight_def, hcl_k, nk],
        show tw l x = (ν l + nk l) / (ν l + 1) by simp [tw, convTWeight_def, hcl_l, nk]] at h0
      refine ((mul_eq_zero (a := t)).mp ?_).resolve_left ht; linarith
    have h1 := heq_t 1 one_ne_zero; have h2 := heq_t 2 two_ne_zero
    have hpos : (0 : ℝ) < (ν k + nk k) / (ν k + 1) - (ν k + nk k) / (ν k + 4) := by
      have hνk := hν0 k; rw [sub_pos]
      exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    exact (mul_eq_zero.mp (by norm_num at h1 h2; linarith)).resolve_left hpos.ne'
  have hH_diagBlock (k : κ) : subBlock H k k = 0 := by
    have hblock : subBlock VΞ k k = subBlock Ξ k k * subBlock H k k := by
      ext i j; simp only [subBlock_apply, hV_eq, Matrix.mul_apply, Fintype.sum_sigma]
      rw [Finset.sum_eq_single k (fun l _ hlk => Finset.sum_eq_zero fun r _ => by
        rw [hH_off l k hlk r j, mul_zero]) (fun hk => (hk (Finset.mem_univ k)).elim)]
    have hΞ_sym : (subBlock Ξ k k)ᵀ = subBlock Ξ k k := isSymm_subBlock_paramXi ι θ k
    have hanti : subBlock Ξ k k * subBlock H k k + subBlock H k k * subBlock Ξ k k = 0 := by
      have h1 : (subBlock Ξ k k * subBlock H k k)ᵀ = subBlock Ξ k k * subBlock H k k := by
        rw [← hblock]; exact isSymm_subBlock_paramXi ι w k
      rw [Matrix.transpose_mul, show (subBlock H k k)ᵀ = -(subBlock H k k) by
        ext i j; simp [Matrix.transpose_apply, subBlock_apply, hH_skew k j i],
        hΞ_sym, Matrix.neg_mul] at h1; rw [← h1, neg_add_cancel]
    have hHerm := (hpd k).isHermitian; let u := hHerm.eigenvectorBasis
    have hev_pos (m : ι k) : 0 < hHerm.eigenvalues m := by
      rw [hHerm.eigenvalues_eq m]; simp only [RCLike.re_to_real, star_trivial]
      refine (Matrix.posDef_iff_dotProduct_mulVec.mp (hpd k)).2 fun h0 => ?_
      have h1 := u.orthonormal.1 m
      rw [show u m = 0 from by ext i; exact congrFun h0 i, norm_zero] at h1; norm_num at h1
    have hcol (s : ι k) : (subBlock H k k).toEuclideanLin (u s) = 0 := u.repr.injective <| by
      ext r; simp only [OrthonormalBasis.repr_apply_apply, map_zero, PiLp.zero_apply]
      have h0 : (u r).ofLp ⬝ᵥ ((subBlock Ξ k k * subBlock H k k +
          subBlock H k k * subBlock Ξ k k) *ᵥ (u s).ofLp) = 0 := by
        rw [hanti, Matrix.zero_mulVec, dotProduct_zero]
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hHerm.mulVec_eigenvectorBasis s, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΞ_sym,
        hHerm.mulVec_eigenvectorBasis r, smul_dotProduct, smul_eq_mul] at h0
      have hdot : (u r).ofLp ⬝ᵥ (subBlock H k k *ᵥ (u s).ofLp) = 0 :=
        (mul_eq_zero.mp (show (hHerm.eigenvalues r + hHerm.eigenvalues s) * _ = 0 by
          linarith)).resolve_left (add_pos (hev_pos r) (hev_pos s)).ne'
      simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm] using
        hdot
    exact Matrix.toEuclideanLin.injective (u.toBasis.ext fun s => by simp [hcol s])
  have hH_zero : H = 0 := by
    ext ⟨k, i⟩ ⟨l, j⟩; by_cases hkl : k = l
    · subst hkl; simpa [subBlock_apply] using congrFun (congrFun (hH_diagBlock k) i) j
    · exact hH_off k l hkl i j
  have hVΞ_zero : VΞ = 0 := by rw [hV_eq, hH_zero, Matrix.mul_zero]
  funext idx; rcases idx with p | j | k
  · simpa [w] using congrArg (fun z : EucΞ => z p) hvMu
  · rw [← show packXi ι VΞ j = v (.inr (.inl j)) by simp [VΞ, paramXi_def, w],
      hVΞ_zero, packXi_zero]; rfl
  · exact hvNu k
end JointFDeriv
end Papers.arxiv_2404_00864
