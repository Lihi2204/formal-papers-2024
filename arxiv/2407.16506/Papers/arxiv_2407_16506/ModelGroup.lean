module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Boucetta, "Kenmotsu Lie groups",
   arXiv:2407.16506, https://arxiv.org/abs/2407.16506. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.MetricLieGroup.Milnor
public import PaperLib.Geometry.MetricLieGroup.SolvableSemidirect
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import Papers.arxiv_2407_16506.Defs
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
# The Kenmotsu Model Lie Group `G_λ`

Construction and geometric analysis of the `(2n + 1)`-dimensional simply connected solvable model
Kenmotsu Lie group `(G_λ, h₀, φ₀, ξ₀)` for any parameter vector `λ : Fin n → ℝ`, under standard
Lean axioms.

## Main declarations
- `ModelSpace`, `finrank_modelSpace`: real model vector space `ℝ × ℂⁿ` of real dimension `2n + 1`.
- `KenmotsuModelGroup`: type synonym for `ModelSpace n` carrying the group law
  `(t₁, z) * (t₂, z') = (t₁ + t₂, j ↦ z j + z' j * exp (-t₁ * (1 + i λ_j)))`, real-analytic
  Lie group structure, contractibility, and simple connectivity.
- `modelDerivCLM`, `expOp_modelDerivCLM_apply`, `modelToSemidirectDiffeomorph`,
  `modelToSemidirectDiffeomorph_mul`: smooth Lie group isomorphism from `KenmotsuModelGroup lam`
  to `TauCeti.SemidirectProdR (modelDerivCLM lam)`.
- `modelOfProd`, `modelE0`, `modelEj`, `modelFj`, `bracket_modelOfProd`,
  `bracket_modelEj_modelEj`, `bracket_modelFj_modelFj`, `bracket_modelEj_modelFj`,
  `bracket_modelE0_modelEj`, `bracket_modelE0_modelFj`: left-invariant frame and Lie brackets.
- `modelMetric`, `modelMetric_inner_apply`, `isLeftInvariantMetric_model`,
  `modelOrthonormalBasis`: left-invariant Riemannian metric `h₀ = dt² + e^{2t} can`.
- `modelAlmostContactMetric`, `isLeftInvariantAlmostContactMetric_model`,
  `isKenmotsuLieAlgebra_model`, `isKenmotsuLieGroup_model`: canonical left-invariant Kenmotsu
  structure `(φ₀, ξ₀, η₀)`.
- `metricCurvature_model`, `metricRicci_model`, `ricciTensor_model`, `isEinstein_model`: constant
  sectional curvature `-1`, Ricci curvature `Ric = -2n h₀`, and the Einstein property.

## Source correspondence
Formalizes the model Lie group construction and curvature computation in Mohamed Boucetta,
"Kenmotsu Lie groups" (`arXiv:2407.16506`, `main.tex`):
- Section 1 (Theorem `\label{main}`): model `(ℝ × ℂⁿ, h₀, φ₀, ξ₀)` and Einstein identity
  `Ric = -2n h₀`.
- Section 2 (eqs. `\label{mult}`, and following computations):
  `KenmotsuModelGroup`, left-invariant frame `e₀^ℓ, eⱼ^ℓ, fⱼ^ℓ`, metric `h₀`, structure `(φ₀, ξ₀)`,
  and Ricci/Einstein computation.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_16506

open Bundle CovariantDerivative Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

/-! ### 1. Model Tangent Space and Dimension -/

/-- The `(2n + 1)`-dimensional real model vector space `ℝ × ℂⁿ` underlying `G_λ`. -/
abbrev ModelSpace (n : ℕ) : Type := ℝ × EuclideanSpace ℂ (Fin n)

/-- The real dimension of `ModelSpace n` is `2 * n + 1`. -/
theorem finrank_modelSpace (n : ℕ) : Module.finrank ℝ (ModelSpace n) = 2 * n + 1 := by
  have hC : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
    have hmul := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n))
    rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at hmul
    exact hmul.symm
  rw [Module.finrank_prod, Module.finrank_self, hC]
  omega

/-! ### 2. Derivation Operator and Semidirect-Product Exponential -/

section ModelDeriv

variable {n : ℕ}

/-- Real-linear diagonal derivation `z j ↦ -(1 + i λ_j) * z j` on `EuclideanSpace ℂ (Fin n)`. -/
def modelDerivCLM (lam : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun j ↦ -(1 + Complex.I * (lam j : ℂ)) * u j
      map_add' := fun u v ↦ by ext j; simp only [PiLp.add_apply, mul_add]
      map_smul' := fun r u ↦ by
        ext j; simp only [PiLp.smul_apply, Complex.real_smul, RingHom.id_apply]; ring }

/-- Pointwise coordinate formula for `modelDerivCLM`. -/
@[simp, grind =]
theorem modelDerivCLM_apply (lam : Fin n → ℝ) (u : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    modelDerivCLM lam u j = -(1 + Complex.I * (lam j : ℂ)) * u j := (rfl)

private theorem hasDerivAt_expOp_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (u : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ TauCeti.SemidirectProdR.expOp A r u)
      (A (TauCeti.SemidirectProdR.expOp A s u)) s := by
  have h0 : HasDerivAt (fun h : ℝ ↦ TauCeti.SemidirectProdR.expOp A h
      (TauCeti.SemidirectProdR.expOp A s u))
      (A (TauCeti.SemidirectProdR.expOp A s u)) (s - s) := by
    rw [sub_self]
    simpa [TauCeti.SemidirectProdR.expOp_zero] using
      TauCeti.SemidirectProdR.hasDerivAt_expOp_apply A (TauCeti.SemidirectProdR.expOp A s u) 0
  have hcomp := h0.comp_sub_const s
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
  change TauCeti.SemidirectProdR.expOp A r u =
    TauCeti.SemidirectProdR.expOp A (r - s) (TauCeti.SemidirectProdR.expOp A s u)
  rw [← TauCeti.SemidirectProdR.expOp_apply_add, sub_add_cancel]

/-- Explicit coordinate formula for `exp(t • modelDerivCLM lam)`:
`(expOp (modelDerivCLM lam) t u) j = u j * exp(-t * (1 + i λ_j))`. -/
theorem expOp_modelDerivCLM_apply (lam : Fin n → ℝ) (t : ℝ)
    (u : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    TauCeti.SemidirectProdR.expOp (modelDerivCLM lam) t u j =
      u j * Complex.exp (-(t : ℂ) * (1 + Complex.I * (lam j : ℂ))) := by
  set c : ℂ := 1 + Complex.I * (lam j : ℂ)
  let pj : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ := (EuclideanSpace.proj j).restrictScalars ℝ
  let y : ℝ → ℂ := fun s ↦ pj (TauCeti.SemidirectProdR.expOp (modelDerivCLM lam) s u)
  let e : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * c)
  have hy : ∀ s : ℝ, HasDerivAt y (-c * y s) s := fun s ↦ by
    have h1 := pj.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_expOp_left (modelDerivCLM lam) u s)
    have hval : pj (modelDerivCLM lam (TauCeti.SemidirectProdR.expOp (modelDerivCLM lam) s u)) =
        -c * y s := by
      change (modelDerivCLM lam (TauCeti.SemidirectProdR.expOp (modelDerivCLM lam) s u)) j = _
      rw [modelDerivCLM_apply]
      rfl
    rw [hval] at h1
    exact h1
  have he : ∀ s : ℝ, HasDerivAt e (c * e s) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * c) c s := by
      simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const c
    simpa [e, mul_comm] using hlin.cexp
  have hprod : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ y r * e r) 0 s := fun s ↦ by
    convert (hy s).mul (he s) using 1; ring
  have hconst : y t * e t = y 0 * e 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hprod s).differentiableAt)
      (fun s ↦ (hprod s).deriv) t 0
  have hy0 : y 0 = u j := by simp [y, pj, TauCeti.SemidirectProdR.expOp_zero]
  have he0 : e 0 = 1 := by simp [e]
  rw [hy0, he0, mul_one] at hconst
  calc
    y t = (y t * e t) * Complex.exp (-(t : ℂ) * c) := by
      rw [mul_assoc, ← Complex.exp_add]
      have : (t : ℂ) * c + -(t : ℂ) * c = 0 := by ring
      rw [this, Complex.exp_zero, mul_one]
    _ = u j * Complex.exp (-(t : ℂ) * c) := by rw [hconst]

end ModelDeriv

/-! ### 3. The Kenmotsu Model Lie Group `G_λ` -/

/-- The Kenmotsu model Lie group `G_λ` on `ℝ × ℂⁿ` associated to `lam : Fin n → ℝ`,
defined as a type synonym for `ModelSpace n` carrying its own group, Lie group, and
left-invariant Riemannian metric instances. -/
def KenmotsuModelGroup {n : ℕ} (_lam : Fin n → ℝ) : Type := ModelSpace n

namespace KenmotsuModelGroup

section Carrier

variable {n : ℕ}

/-- Global coordinate equivalence `KenmotsuModelGroup lam ≃ ModelSpace n`. -/
def toProd (lam : Fin n → ℝ) : KenmotsuModelGroup lam ≃ ModelSpace n := Equiv.refl _

variable {lam : Fin n → ℝ}

/-- Construct an element of `KenmotsuModelGroup lam` from `(t, z) ∈ ℝ × ℂⁿ`. -/
def mk (t : ℝ) (z : EuclideanSpace ℂ (Fin n)) : KenmotsuModelGroup lam :=
  (toProd lam).symm (t, z)

/-- The `ℝ`-coordinate `t` of a point in `KenmotsuModelGroup lam`. -/
def coordT (p : KenmotsuModelGroup lam) : ℝ := (toProd lam p).1

/-- The `ℂⁿ`-coordinate `z` of a point in `KenmotsuModelGroup lam`. -/
def coordZ (p : KenmotsuModelGroup lam) : EuclideanSpace ℂ (Fin n) := (toProd lam p).2

theorem mk_def (t : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    mk (lam := lam) t z = (toProd lam).symm (t, z) := (rfl)
theorem coordT_def (p : KenmotsuModelGroup lam) : p.coordT = (toProd lam p).1 := (rfl)
theorem coordZ_def (p : KenmotsuModelGroup lam) : p.coordZ = (toProd lam p).2 := (rfl)
@[simp, grind =] theorem coordT_mk (t : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    (mk (lam := lam) t z).coordT = t := (rfl)
@[simp, grind =] theorem coordZ_mk (t : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    (mk (lam := lam) t z).coordZ = z := (rfl)
@[simp, grind =] theorem toProd_mk (t : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    toProd lam (mk (lam := lam) t z) = (t, z) := (rfl)
@[simp, grind =] theorem coordT_toProd_symm (x : ModelSpace n) :
    ((toProd lam).symm x).coordT = x.1 := (rfl)
@[simp, grind =] theorem coordZ_toProd_symm (x : ModelSpace n) :
    ((toProd lam).symm x).coordZ = x.2 := (rfl)

/-- Two points of `KenmotsuModelGroup lam` are equal iff their `t` and `z` coordinates coincide. -/
@[ext]
theorem ext {p q : KenmotsuModelGroup lam} (ht : p.coordT = q.coordT) (hz : p.coordZ = q.coordZ) :
    p = q := (toProd lam).injective (Prod.ext ht hz)

@[simp, grind =] theorem mk_coordT_coordZ (p : KenmotsuModelGroup lam) :
    mk p.coordT p.coordZ = p := ext rfl rfl

@[simp] theorem mk_inj {t₁ t₂ : ℝ} {z₁ z₂ : EuclideanSpace ℂ (Fin n)} :
    mk (lam := lam) t₁ z₁ = mk (lam := lam) t₂ z₂ ↔ t₁ = t₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦ ⟨congrArg coordT h, congrArg coordZ h⟩, fun ⟨ht, hz⟩ ↦ by rw [ht, hz]⟩

/-- Topology on `KenmotsuModelGroup lam` inherited from `ModelSpace n`. -/
instance instTopologicalSpace : TopologicalSpace (KenmotsuModelGroup lam) :=
  inferInstanceAs (TopologicalSpace (ModelSpace n))
/-- `KenmotsuModelGroup lam` is Hausdorff. -/
instance instT2Space : T2Space (KenmotsuModelGroup lam) := inferInstanceAs (T2Space (ModelSpace n))
/-- `KenmotsuModelGroup lam` is contractible, being homeomorphic to `ℝ × ℂⁿ`. -/
instance instContractibleSpace : ContractibleSpace (KenmotsuModelGroup lam) :=
  inferInstanceAs (ContractibleSpace (ModelSpace n))
/-- `KenmotsuModelGroup lam` is simply connected, as a contractible space. -/
instance instSimplyConnectedSpace : SimplyConnectedSpace (KenmotsuModelGroup lam) :=
  SimplyConnectedSpace.ofContractible (KenmotsuModelGroup lam)
/-- `KenmotsuModelGroup lam` is always nontrivial because its `ℝ`-factor is nontrivial. -/
instance instNontrivial : Nontrivial (KenmotsuModelGroup lam) :=
  ⟨⟨mk 0 0, mk 1 0, fun h ↦ zero_ne_one (congrArg coordT h)⟩⟩
/-- Global chart of `KenmotsuModelGroup lam` modelled on `ModelSpace n`. -/
instance instChartedSpace : ChartedSpace (ModelSpace n) (KenmotsuModelGroup lam) :=
  inferInstanceAs (ChartedSpace (ModelSpace n) (ModelSpace n))
/-- `KenmotsuModelGroup lam` is a real-analytic (and hence `C^∞`) manifold modelled on
`ModelSpace n`. -/
instance instIsManifold : IsManifold 𝓘(ℝ, ModelSpace n) ω (KenmotsuModelGroup lam) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ModelSpace n) ω (ModelSpace n))

/-- Global coordinate diffeomorphism `KenmotsuModelGroup lam ≃ₘ ModelSpace n`. -/
def toProdDiffeomorph (lam : Fin n → ℝ) :
    KenmotsuModelGroup lam ≃ₘ⟮𝓘(ℝ, ModelSpace n), 𝓘(ℝ, ModelSpace n)⟯ (ModelSpace n) where
  toEquiv := toProd lam
  contMDiff_toFun := contMDiff_id
  contMDiff_invFun := contMDiff_id

@[simp] theorem coe_toProdDiffeomorph (lam : Fin n → ℝ) :
    ⇑(toProdDiffeomorph lam) = toProd lam := (rfl)
@[simp] theorem coe_toProdDiffeomorph_symm (lam : Fin n → ℝ) :
    ⇑(toProdDiffeomorph lam).symm = (toProd lam).symm := (rfl)

@[simp] theorem mfderiv_toProdDiffeomorph (p : KenmotsuModelGroup lam)
    (v : TangentSpace 𝓘(ℝ, ModelSpace n) p) :
    mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (toProdDiffeomorph lam) p v =
      tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v := by
  change mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (id : ModelSpace n → ModelSpace n)
      (toProd lam p) (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v) = _
  rw [mfderiv_id]; rfl

end Carrier

section GroupStructure

variable {n : ℕ} {lam : Fin n → ℝ}

/-- Group multiplication on `G_λ`:
`(t₁, z) * (t₂, z') = (t₁ + t₂, j ↦ z j + z' j * exp(-t₁ * (1 + i λ_j)))`. -/
instance instMul : Mul (KenmotsuModelGroup lam) :=
  ⟨fun p q ↦ mk (p.coordT + q.coordT)
    (WithLp.toLp 2 fun j ↦
      p.coordZ j + q.coordZ j * Complex.exp (-(p.coordT : ℂ) * (1 + Complex.I * (lam j : ℂ))))⟩

/-- Identity element `(0, 0)` of `KenmotsuModelGroup lam`. -/
instance instOne : One (KenmotsuModelGroup lam) := ⟨mk 0 0⟩

/-- Inversion `(t, z)⁻¹ = (-t, j ↦ -(z j * exp(t * (1 + i λ_j))))` in `KenmotsuModelGroup lam`. -/
instance instInv : Inv (KenmotsuModelGroup lam) :=
  ⟨fun p ↦ mk (-p.coordT)
    (WithLp.toLp 2 fun j ↦
      -(p.coordZ j * Complex.exp ((p.coordT : ℂ) * (1 + Complex.I * (lam j : ℂ)))))⟩

theorem one_def : (1 : KenmotsuModelGroup lam) = mk 0 0 := (rfl)
@[simp, grind =] theorem coordT_mul (p q : KenmotsuModelGroup lam) :
    (p * q).coordT = p.coordT + q.coordT := (rfl)
@[simp, grind =] theorem coordZ_mul (p q : KenmotsuModelGroup lam) (j : Fin n) :
    (p * q).coordZ j =
      p.coordZ j + q.coordZ j * Complex.exp (-(p.coordT : ℂ) * (1 + Complex.I * (lam j : ℂ))) :=
  (rfl)
@[simp, grind =] theorem coordT_one : (1 : KenmotsuModelGroup lam).coordT = 0 := (rfl)
@[simp, grind =] theorem coordZ_one : (1 : KenmotsuModelGroup lam).coordZ = 0 := (rfl)
@[simp, grind =] theorem toProd_one : toProd lam (1 : KenmotsuModelGroup lam) = 0 := (rfl)
@[simp, grind =] theorem coordT_inv (p : KenmotsuModelGroup lam) : p⁻¹.coordT = -p.coordT := (rfl)
@[simp, grind =] theorem coordZ_inv (p : KenmotsuModelGroup lam) (j : Fin n) :
    p⁻¹.coordZ j =
      -(p.coordZ j * Complex.exp ((p.coordT : ℂ) * (1 + Complex.I * (lam j : ℂ)))) := (rfl)

/-- `KenmotsuModelGroup lam` is a group under the multiplication law of `G_λ`. -/
instance instGroup : Group (KenmotsuModelGroup lam) where
  mul_assoc p q r := by
    refine ext (by simp only [coordT_mul]; ring) (PiLp.ext fun j ↦ ?_)
    simp only [coordZ_mul, coordT_mul, Complex.ofReal_add]
    rw [add_mul, mul_assoc, ← Complex.exp_add]
    have hexp : -(q.coordT : ℂ) * (1 + Complex.I * (lam j : ℂ)) +
        -(p.coordT : ℂ) * (1 + Complex.I * (lam j : ℂ)) =
        -((p.coordT : ℂ) + (q.coordT : ℂ)) * (1 + Complex.I * (lam j : ℂ)) := by ring
    rw [hexp, add_assoc]
  one_mul p := ext (by simp) (PiLp.ext fun j ↦ by simp)
  mul_one p := ext (by simp) (PiLp.ext fun j ↦ by simp)
  inv_mul_cancel p := ext (by simp) (PiLp.ext fun j ↦ by simp)

private theorem coordZ_mul_eq_expOp (p q : KenmotsuModelGroup lam) :
    (p * q).coordZ = p.coordZ + TauCeti.SemidirectProdR.expOp (modelDerivCLM lam) p.coordT
      q.coordZ := by ext j; rw [coordZ_mul, PiLp.add_apply, expOp_modelDerivCLM_apply]

private theorem coordZ_inv_eq_expOp (p : KenmotsuModelGroup lam) :
    p⁻¹.coordZ = -(TauCeti.SemidirectProdR.expOp (modelDerivCLM lam) (-p.coordT) p.coordZ) := by
  ext j; rw [coordZ_inv, PiLp.neg_apply, expOp_modelDerivCLM_apply, Complex.ofReal_neg, neg_neg]

private theorem contDiff_mul_model (lam : Fin n → ℝ) :
    ContDiff ℝ ω (fun pq : ModelSpace n × ModelSpace n ↦
      toProd lam ((toProd lam).symm pq.1 * (toProd lam).symm pq.2)) := by
  have h : (fun pq : ModelSpace n × ModelSpace n ↦
      toProd lam ((toProd lam).symm pq.1 * (toProd lam).symm pq.2)) =
      fun pq ↦ (pq.1.1 + pq.2.1,
        pq.1.2 + TauCeti.SemidirectProdR.expOp (modelDerivCLM lam) pq.1.1 pq.2.2) :=
    funext fun pq ↦ Prod.ext rfl
      (coordZ_mul_eq_expOp ((toProd lam).symm pq.1) ((toProd lam).symm pq.2))
  rw [h]
  have hact : ContDiff ℝ ω (fun pq : ModelSpace n × ModelSpace n ↦
      TauCeti.SemidirectProdR.expOp (modelDerivCLM lam) pq.1.1 pq.2.2) :=
    ((TauCeti.SemidirectProdR.contDiff_expOp (modelDerivCLM lam)).comp
      (contDiff_fst.comp contDiff_fst)).clm_apply (contDiff_snd.comp contDiff_snd)
  exact ((contDiff_fst.comp contDiff_fst).add (contDiff_fst.comp contDiff_snd)).prodMk
    ((contDiff_snd.comp contDiff_fst).add hact)

private theorem contDiff_inv_model (lam : Fin n → ℝ) :
    ContDiff ℝ ω (fun p : ModelSpace n ↦ toProd lam ((toProd lam).symm p)⁻¹) := by
  have h : (fun p : ModelSpace n ↦ toProd lam ((toProd lam).symm p)⁻¹) =
      fun p ↦ (-p.1, -(TauCeti.SemidirectProdR.expOp (modelDerivCLM lam) (-p.1) p.2)) :=
    funext fun p ↦ Prod.ext rfl (coordZ_inv_eq_expOp ((toProd lam).symm p))
  rw [h]
  exact contDiff_fst.neg.prodMk
    (((TauCeti.SemidirectProdR.contDiff_expOp (modelDerivCLM lam)).comp
      contDiff_fst.neg).clm_apply contDiff_snd).neg

/-- `KenmotsuModelGroup lam` is a real-analytic (and hence `C^∞`) Lie group modelled on
`ModelSpace n`. -/
instance instLieGroup : LieGroup 𝓘(ℝ, ModelSpace n) ω (KenmotsuModelGroup lam) where
  contMDiff_mul := by
    change ContMDiff (ModelWithCorners.prod 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n))
      𝓘(ℝ, ModelSpace n) ω
      (fun pq : ModelSpace n × ModelSpace n ↦
        toProd lam ((toProd lam).symm pq.1 * (toProd lam).symm pq.2))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_mul_model lam).contMDiff
  contMDiff_inv := (contDiff_inv_model lam).contMDiff

end GroupStructure

end KenmotsuModelGroup

/-! ### 4. Smooth Lie Group Isomorphism to `TauCeti.SemidirectProdR` -/

section SemidirectIso

variable {n : ℕ}

private def swapDiffeomorph (n : ℕ) :
    Diffeomorph 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)
      (ModelSpace n) (EuclideanSpace ℂ (Fin n) × ℝ) ∞ where
  toEquiv := Equiv.prodComm ℝ (EuclideanSpace ℂ (Fin n))
  contMDiff_toFun :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ (EuclideanSpace ℂ (Fin n))).contDiff.contMDiff
  contMDiff_invFun :=
    (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℂ (Fin n)) ℝ).contDiff.contMDiff

private theorem swapDiffeomorph_apply (x : ModelSpace n) : swapDiffeomorph n x = (x.2, x.1) := rfl

/-- Smooth diffeomorphism `KenmotsuModelGroup lam ≃ₘ TauCeti.SemidirectProdR (modelDerivCLM lam)`
swapping the coordinates `(t, z) ↔ (z, t)`. -/
def modelToSemidirectDiffeomorph (lam : Fin n → ℝ) :
    Diffeomorph 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)
      (KenmotsuModelGroup lam) (TauCeti.SemidirectProdR (modelDerivCLM lam)) ∞ :=
  ((KenmotsuModelGroup.toProdDiffeomorph lam).trans (swapDiffeomorph n)).trans
    (TauCeti.SemidirectProdR.toProdDiffeomorph (modelDerivCLM lam)).symm

@[simp, grind =]
theorem modelToSemidirectDiffeomorph_horiz (lam : Fin n → ℝ) (p : KenmotsuModelGroup lam) :
    (modelToSemidirectDiffeomorph lam p).horiz = p.coordZ := by
  simp [modelToSemidirectDiffeomorph, swapDiffeomorph_apply, KenmotsuModelGroup.coordZ_def]

@[simp, grind =]
theorem modelToSemidirectDiffeomorph_vert (lam : Fin n → ℝ) (p : KenmotsuModelGroup lam) :
    (modelToSemidirectDiffeomorph lam p).vert = p.coordT := by
  simp [modelToSemidirectDiffeomorph, swapDiffeomorph_apply, KenmotsuModelGroup.coordT_def]

@[simp, grind =]
theorem modelToSemidirectDiffeomorph_mk (lam : Fin n → ℝ) (t : ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    modelToSemidirectDiffeomorph lam (KenmotsuModelGroup.mk t z) =
      TauCeti.SemidirectProdR.mk z t := by ext <;> simp

@[simp, grind =]
theorem modelToSemidirectDiffeomorph_symm_mk (lam : Fin n → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) (t : ℝ) :
    (modelToSemidirectDiffeomorph lam).symm (TauCeti.SemidirectProdR.mk z t) =
      KenmotsuModelGroup.mk t z := by
  apply (modelToSemidirectDiffeomorph lam).injective; simp

/-- `modelToSemidirectDiffeomorph lam` is a group isomorphism onto
`TauCeti.SemidirectProdR (modelDerivCLM lam)`. -/
theorem modelToSemidirectDiffeomorph_mul (lam : Fin n → ℝ) (p q : KenmotsuModelGroup lam) :
    modelToSemidirectDiffeomorph lam (p * q) =
      modelToSemidirectDiffeomorph lam p * modelToSemidirectDiffeomorph lam q := by
  refine TauCeti.SemidirectProdR.ext (PiLp.ext fun j ↦ ?_) (by simp)
  simp only [modelToSemidirectDiffeomorph_horiz, TauCeti.SemidirectProdR.horiz_mul,
    modelToSemidirectDiffeomorph_vert, KenmotsuModelGroup.coordZ_mul, PiLp.add_apply,
    expOp_modelDerivCLM_apply]

/-- Smooth Lie group morphism `KenmotsuModelGroup lam → TauCeti.SemidirectProdR (modelDerivCLM lam)`
underlying `modelToSemidirectDiffeomorph lam`. -/
def modelToSemidirectMonoidMorphism (lam : Fin n → ℝ) :
    ContMDiffMonoidMorphism 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) ∞
      (KenmotsuModelGroup lam) (TauCeti.SemidirectProdR (modelDerivCLM lam)) where
  toFun := modelToSemidirectDiffeomorph lam
  map_one' := by
    rw [KenmotsuModelGroup.one_def, modelToSemidirectDiffeomorph_mk,
      TauCeti.SemidirectProdR.one_def]
  map_mul' := modelToSemidirectDiffeomorph_mul lam
  contMDiff_toFun := (modelToSemidirectDiffeomorph lam).contMDiff

@[simp]
theorem coe_modelToSemidirectMonoidMorphism (lam : Fin n → ℝ) :
    ⇑(modelToSemidirectMonoidMorphism lam) = modelToSemidirectDiffeomorph lam := (rfl)

theorem tangentSpaceCastModel_mfderiv_modelToSemidirectDiffeomorph (lam : Fin n → ℝ)
    (p : KenmotsuModelGroup lam) (v : TangentSpace 𝓘(ℝ, ModelSpace n) p) :
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)
        (modelToSemidirectDiffeomorph lam p)
        (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)
          (modelToSemidirectDiffeomorph lam) p v) =
      ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).2,
        (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).1) := by
  let g₁ := KenmotsuModelGroup.toProdDiffeomorph lam
  let g₂ := swapDiffeomorph n
  let g₃ := (TauCeti.SemidirectProdR.toProdDiffeomorph (modelDerivCLM lam)).symm
  have hmf1 := mfderiv_comp (I := 𝓘(ℝ, ModelSpace n))
    (I' := 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)) (I'' := 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)) p
    (g := ⇑g₃) (f := ⇑g₂ ∘ ⇑g₁) (g₃.mdifferentiable (by simp) (g₂ (g₁ p)))
    ((g₂.mdifferentiable (by simp) (g₁ p)).comp p (g₁.mdifferentiable (by simp) p))
  have hmf2 := mfderiv_comp (I := 𝓘(ℝ, ModelSpace n))
    (I' := 𝓘(ℝ, ModelSpace n)) (I'' := 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)) p
    (g := ⇑g₂) (f := ⇑g₁) (g₂.mdifferentiable (by simp) (g₁ p)) (g₁.mdifferentiable (by simp) p)
  change tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) (g₃ (g₂ (g₁ p)))
    (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) (⇑g₃ ∘ (⇑g₂ ∘ ⇑g₁)) p v) = _
  rw [hmf1, ContinuousLinearMap.comp_apply]
  refine (TauCeti.SemidirectProdR.tangentSpaceCastModel_mfderiv_toProdDiffeomorph_symm
    (g₂ (g₁ p)) _).trans ?_
  change mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) (⇑g₂ ∘ ⇑g₁) p v = _
  rw [hmf2, ContinuousLinearMap.comp_apply, KenmotsuModelGroup.mfderiv_toProdDiffeomorph]
  let S : ModelSpace n →L[ℝ] EuclideanSpace ℂ (Fin n) × ℝ :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ (EuclideanSpace ℂ (Fin n))).toContinuousLinearMap
  have hS : HasMFDerivAt 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) (⇑g₂) (g₁ p) S :=
    S.hasFDerivAt.hasMFDerivAt
  exact congrArg (fun L ↦ L (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v)) hS.mfderiv

end SemidirectIso

/-! ### 5. Left Translation Differential, Left-Invariant Vector Fields, and Lie Brackets -/

section LieAlgebra

variable {n : ℕ}

/-- Linear part `(a, u) ↦ (a, exp(t • modelDerivCLM lam) u)` of left translation at height `t`. -/
def modelMulLeftLinearPart (lam : Fin n → ℝ) (t : ℝ) : ModelSpace n →L[ℝ] ModelSpace n :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (TauCeti.SemidirectProdR.expOp (modelDerivCLM lam) t)

@[simp, grind =]
theorem modelMulLeftLinearPart_apply (lam : Fin n → ℝ) (t : ℝ) (v : ModelSpace n) :
    modelMulLeftLinearPart lam t v =
      (v.1, TauCeti.SemidirectProdR.expOp (modelDerivCLM lam) t v.2) := (rfl)

private theorem mul_left_eq_affine {lam : Fin n → ℝ} (p : KenmotsuModelGroup lam) :
    (p * ·) =
      (KenmotsuModelGroup.toProd lam).symm ∘
        (fun r ↦ modelMulLeftLinearPart lam p.coordT r + KenmotsuModelGroup.toProd lam p) ∘
        KenmotsuModelGroup.toProd lam := by
  funext q
  refine KenmotsuModelGroup.ext (by rw [KenmotsuModelGroup.coordT_mul]; exact add_comm _ _)
    (PiLp.ext fun j ↦ ?_)
  simp only [KenmotsuModelGroup.coordZ_mul, Function.comp_apply,
    KenmotsuModelGroup.coordZ_toProd_symm, Prod.snd_add, modelMulLeftLinearPart_apply,
    PiLp.add_apply, expOp_modelDerivCLM_apply]
  exact add_comm _ _

/-- Left multiplication by `p` has manifold derivative `modelMulLeftLinearPart lam p.coordT`. -/
theorem hasMFDerivAt_mul_left_model {lam : Fin n → ℝ} (p q : KenmotsuModelGroup lam) :
    HasMFDerivAt 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (p * ·) q
      (modelMulLeftLinearPart lam p.coordT) := by
  rw [mul_left_eq_affine]
  exact ((modelMulLeftLinearPart lam p.coordT).hasFDerivAt.add_const
    (KenmotsuModelGroup.toProd lam p)).hasMFDerivAt

/-- Explicit differential of left multiplication by `p` at `q` in model coordinates. -/
theorem mfderiv_mul_left_model_apply {lam : Fin n → ℝ} (p q : KenmotsuModelGroup lam)
    (v : TangentSpace 𝓘(ℝ, ModelSpace n) q) :
    tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (p * q)
        (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (p * ·) q v) =
      ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) q v).1,
        WithLp.toLp 2 fun j ↦
          (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) q v).2 j *
            Complex.exp (-(p.coordT : ℂ) * (1 + Complex.I * (lam j : ℂ)))) := by
  have h := congrArg (fun L : TangentSpace 𝓘(ℝ, ModelSpace n) q →L[ℝ]
      TangentSpace 𝓘(ℝ, ModelSpace n) (p * q) ↦
      tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (p * q) (L v))
    (hasMFDerivAt_mul_left_model p q).mfderiv
  exact h.trans (Prod.ext rfl (PiLp.ext fun j ↦ expOp_modelDerivCLM_apply lam p.coordT
    (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) q v).2 j))

/-- Canonical continuous linear equivalence identifying `ModelSpace n` with the tangent Lie
algebra `GroupLieAlgebra 𝓘(ℝ, ModelSpace n) (KenmotsuModelGroup lam)` at `1`. -/
def modelOfProd (lam : Fin n → ℝ) :
    ModelSpace n ≃L[ℝ] GroupLieAlgebra 𝓘(ℝ, ModelSpace n) (KenmotsuModelGroup lam) :=
  (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)).symm

theorem modelOfProd_def (lam : Fin n → ℝ) :
    modelOfProd lam =
      (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)).symm := (rfl)

@[simp, grind =]
theorem tangentSpaceCastModel_modelOfProd (lam : Fin n → ℝ) (v : ModelSpace n) :
    tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) (modelOfProd lam v) = v :=
  (rfl)

/-- Explicit coordinate formula for the left-invariant vector field generated by `(a, u)` at `p`. -/
theorem tangentSpaceCastModel_mulInvariantVectorField_modelOfProd (lam : Fin n → ℝ)
    (a : ℝ) (u : EuclideanSpace ℂ (Fin n)) (p : KenmotsuModelGroup lam) :
    tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p
        (mulInvariantVectorField (modelOfProd lam (a, u)) p) =
      (a, WithLp.toLp 2 fun j ↦
        u j * Complex.exp (-(p.coordT : ℂ) * (1 + Complex.I * (lam j : ℂ)))) :=
  mfderiv_mul_left_model_apply p 1 (modelOfProd lam (a, u))

/-- Canonical `∂/∂t` generator `e₀ = (1, 0)` of the Lie algebra of `G_λ`. -/
def modelE0 (lam : Fin n → ℝ) :
    GroupLieAlgebra 𝓘(ℝ, ModelSpace n) (KenmotsuModelGroup lam) :=
  modelOfProd lam (1, 0)

/-- Real coordinate basis vector `eⱼ = (0, single j 1)` of the Lie algebra of `G_λ`. -/
def modelEj (lam : Fin n → ℝ) (j : Fin n) :
    GroupLieAlgebra 𝓘(ℝ, ModelSpace n) (KenmotsuModelGroup lam) :=
  modelOfProd lam (0, EuclideanSpace.single j 1)

/-- Imaginary coordinate basis vector `fⱼ = (0, single j i)` of the Lie algebra of `G_λ`. -/
def modelFj (lam : Fin n → ℝ) (j : Fin n) :
    GroupLieAlgebra 𝓘(ℝ, ModelSpace n) (KenmotsuModelGroup lam) :=
  modelOfProd lam (0, EuclideanSpace.single j Complex.I)

theorem modelE0_def (lam : Fin n → ℝ) : modelE0 lam = modelOfProd lam (1, 0) := (rfl)
theorem modelEj_def (lam : Fin n → ℝ) (j : Fin n) :
    modelEj lam j = modelOfProd lam (0, EuclideanSpace.single j 1) := (rfl)
theorem modelFj_def (lam : Fin n → ℝ) (j : Fin n) :
    modelFj lam j = modelOfProd lam (0, EuclideanSpace.single j Complex.I) := (rfl)

/-- The left-invariant vector field `e₀^ℓ` equals `∂/∂t = (1, 0)` everywhere. -/
@[simp]
theorem tangentSpaceCastModel_mulInvariantVectorField_modelE0 (lam : Fin n → ℝ)
    (p : KenmotsuModelGroup lam) :
    tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p (mulInvariantVectorField (modelE0 lam) p) =
      (1, 0) := by
  rw [modelE0_def, tangentSpaceCastModel_mulInvariantVectorField_modelOfProd]
  exact Prod.ext rfl (PiLp.ext fun j ↦ by simp)

private theorem complex_exp_neg_mul_one_add_I_mul (t l : ℝ) :
    Complex.exp (-(t : ℂ) * (1 + Complex.I * (l : ℂ))) =
      ((Real.exp (-t) * Real.cos (l * t) : ℝ) : ℂ) +
        Complex.I * ((-Real.exp (-t) * Real.sin (l * t) : ℝ) : ℂ) := by
  have h : -(t : ℂ) * (1 + Complex.I * (l : ℂ)) = ((-t : ℝ) : ℂ) + (-(l * t) : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
    show ((-(l * t) : ℝ) : ℂ) = -((l * t : ℝ) : ℂ) by push_cast; ring,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

/-- Explicit coordinate formula for `eⱼ^ℓ` in terms of `exp(-t) * cos(λ_j t)` and
`-exp(-t) * sin(λ_j t)`. -/
theorem tangentSpaceCastModel_mulInvariantVectorField_modelEj (lam : Fin n → ℝ) (j : Fin n)
    (p : KenmotsuModelGroup lam) :
    tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p (mulInvariantVectorField (modelEj lam j) p) =
      (0, EuclideanSpace.single j
        (((Real.exp (-p.coordT) * Real.cos (lam j * p.coordT) : ℝ) : ℂ) -
          Complex.I * ((Real.exp (-p.coordT) * Real.sin (lam j * p.coordT) : ℝ) : ℂ))) := by
  rw [modelEj_def, tangentSpaceCastModel_mulInvariantVectorField_modelOfProd]
  refine Prod.ext rfl (PiLp.ext fun k ↦ ?_)
  simp only [PiLp.single_apply]
  split_ifs with hk
  · subst hk; rw [one_mul, complex_exp_neg_mul_one_add_I_mul]; push_cast; ring
  · rw [zero_mul]

/-- Explicit coordinate formula for `fⱼ^ℓ` in terms of `exp(-t) * sin(λ_j t)` and
`exp(-t) * cos(λ_j t)`. -/
theorem tangentSpaceCastModel_mulInvariantVectorField_modelFj (lam : Fin n → ℝ) (j : Fin n)
    (p : KenmotsuModelGroup lam) :
    tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p (mulInvariantVectorField (modelFj lam j) p) =
      (0, EuclideanSpace.single j
        (((Real.exp (-p.coordT) * Real.sin (lam j * p.coordT) : ℝ) : ℂ) +
          Complex.I * ((Real.exp (-p.coordT) * Real.cos (lam j * p.coordT) : ℝ) : ℂ))) := by
  rw [modelFj_def, tangentSpaceCastModel_mulInvariantVectorField_modelOfProd]
  refine Prod.ext rfl (PiLp.ext fun k ↦ ?_)
  simp only [PiLp.single_apply]
  split_ifs with hk
  · subst hk; rw [complex_exp_neg_mul_one_add_I_mul]
    calc
      Complex.I * (((Real.exp (-p.coordT) * Real.cos (lam k * p.coordT) : ℝ) : ℂ) +
          Complex.I * ((-Real.exp (-p.coordT) * Real.sin (lam k * p.coordT) : ℝ) : ℂ))
        = Complex.I * ((Real.exp (-p.coordT) * Real.cos (lam k * p.coordT) : ℝ) : ℂ) +
          (Complex.I * Complex.I) *
            ((-Real.exp (-p.coordT) * Real.sin (lam k * p.coordT) : ℝ) : ℂ) := by ring
      _ = ((Real.exp (-p.coordT) * Real.sin (lam k * p.coordT) : ℝ) : ℂ) +
          Complex.I * ((Real.exp (-p.coordT) * Real.cos (lam k * p.coordT) : ℝ) : ℂ) := by
            rw [Complex.I_mul_I]; push_cast; ring
  · rw [zero_mul]

/-- Explicit Lie bracket on `GroupLieAlgebra 𝓘(ℝ, ModelSpace n) (KenmotsuModelGroup lam)`:
`⁅(a₁, u₁), (a₂, u₂)⁆ = (0, a₁ • D u₂ - a₂ • D u₁)` where `D = modelDerivCLM lam`. -/
theorem bracket_modelOfProd (lam : Fin n → ℝ) (a₁ a₂ : ℝ)
    (u₁ u₂ : EuclideanSpace ℂ (Fin n)) :
    ⁅modelOfProd lam (a₁, u₁), modelOfProd lam (a₂, u₂)⁆ =
      modelOfProd lam (0, a₁ • modelDerivCLM lam u₂ - a₂ • modelDerivCLM lam u₁) := by
  let Φ := modelToSemidirectMonoidMorphism lam
  have h1 : modelToSemidirectDiffeomorph lam 1 = 1 := Φ.map_one'
  have hΦmap (v : GroupLieAlgebra 𝓘(ℝ, ModelSpace n) (KenmotsuModelGroup lam)) :
      Φ.toMonoidHom.groupLieAlgebraMap 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ) v =
        TauCeti.SemidirectProdR.ofProd (modelDerivCLM lam)
          ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) v).2,
           (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) v).1) := by
    apply (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℂ (Fin n) × ℝ)
      (1 : TauCeti.SemidirectProdR (modelDerivCLM lam))).injective
    rw [Φ.toMonoidHom.groupLieAlgebraMap_apply 𝓘(ℝ, ModelSpace n) v,
      TauCeti.SemidirectProdR.tangentSpaceCastModel_ofProd]
    have hmf := tangentSpaceCastModel_mfderiv_modelToSemidirectDiffeomorph lam 1 v
    rw [← h1]
    exact hmf
  have hlie := Φ.groupLieAlgebraMap_lie (modelOfProd lam (a₁, u₁)) (modelOfProd lam (a₂, u₂))
  rw [hΦmap, hΦmap, hΦmap, tangentSpaceCastModel_modelOfProd, tangentSpaceCastModel_modelOfProd,
    TauCeti.SemidirectProdR.bracket_apply, TauCeti.SemidirectProdR.horizLie_def] at hlie
  have hinj := (TauCeti.SemidirectProdR.ofProd (modelDerivCLM lam)).injective hlie
  apply (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)).injective
  rw [tangentSpaceCastModel_modelOfProd]
  exact Prod.ext (congrArg Prod.snd hinj) (congrArg Prod.fst hinj)

/-- `[eⱼ, eₖ] = 0` in the Lie algebra of `G_λ`. -/
@[simp]
theorem bracket_modelEj_modelEj (lam : Fin n → ℝ) (j k : Fin n) :
    ⁅modelEj lam j, modelEj lam k⁆ = 0 := by
  rw [modelEj_def, modelEj_def, bracket_modelOfProd]; simp

/-- `[fⱼ, fₖ] = 0` in the Lie algebra of `G_λ`. -/
@[simp]
theorem bracket_modelFj_modelFj (lam : Fin n → ℝ) (j k : Fin n) :
    ⁅modelFj lam j, modelFj lam k⁆ = 0 := by
  rw [modelFj_def, modelFj_def, bracket_modelOfProd]; simp

/-- `[eⱼ, fₖ] = 0` in the Lie algebra of `G_λ`. -/
@[simp]
theorem bracket_modelEj_modelFj (lam : Fin n → ℝ) (j k : Fin n) :
    ⁅modelEj lam j, modelFj lam k⁆ = 0 := by
  rw [modelEj_def, modelFj_def, bracket_modelOfProd]; simp

/-- `[e₀, eⱼ] = -eⱼ - λ_j • fⱼ` in the Lie algebra of `G_λ`. -/
theorem bracket_modelE0_modelEj (lam : Fin n → ℝ) (j : Fin n) :
    ⁅modelE0 lam, modelEj lam j⁆ = -modelEj lam j - lam j • modelFj lam j := by
  rw [modelE0_def, modelEj_def, modelFj_def, bracket_modelOfProd,
    ← (modelOfProd lam).map_neg, ← (modelOfProd lam).map_smul, ← (modelOfProd lam).map_sub]
  congr 1
  refine Prod.ext (by simp) (PiLp.ext fun k ↦ ?_)
  simp only [one_smul, zero_smul, sub_zero, modelDerivCLM_apply, Prod.snd_sub, Prod.snd_neg,
    Prod.smul_snd, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.single_apply,
    Complex.real_smul]
  split_ifs with hk
  · subst hk; ring
  · ring

/-- `[e₀, fⱼ] = -fⱼ + λ_j • eⱼ` in the Lie algebra of `G_λ`. -/
theorem bracket_modelE0_modelFj (lam : Fin n → ℝ) (j : Fin n) :
    ⁅modelE0 lam, modelFj lam j⁆ = -modelFj lam j + lam j • modelEj lam j := by
  rw [modelE0_def, modelEj_def, modelFj_def, bracket_modelOfProd,
    ← (modelOfProd lam).map_neg, ← (modelOfProd lam).map_smul, ← (modelOfProd lam).map_add]
  congr 1
  refine Prod.ext (by simp) (PiLp.ext fun k ↦ ?_)
  simp only [one_smul, zero_smul, sub_zero, modelDerivCLM_apply, Prod.snd_add, Prod.snd_neg,
    Prod.smul_snd, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.single_apply,
    Complex.real_smul]
  split_ifs with hk
  · subst hk
    calc
      -(1 + Complex.I * (lam k : ℂ)) * Complex.I
        = -Complex.I - (Complex.I * Complex.I) * (lam k : ℂ) := by ring
      _ = -Complex.I + (lam k : ℂ) * 1 := by rw [Complex.I_mul_I]; ring
  · ring

end LieAlgebra

/-! ### 6. Canonical Left-Invariant Riemannian Metric `h₀ = dt² + e^{2t} can` -/

section ModelMetric

variable {n : ℕ}

/-- Real inner product on `ModelSpace n = ℝ × ℂⁿ`:
`((a₁, u₁), (a₂, u₂)) ↦ a₁ * a₂ + ∑ j, (Re(u₁ j) Re(u₂ j) + Im(u₁ j) Im(u₂ j))`. -/
def modelBaseBilin (n : ℕ) : ModelSpace n →L[ℝ] ModelSpace n →L[ℝ] ℝ :=
  let tL := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℂ (Fin n))
  let zL := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℂ (Fin n))
  let xL (j : Fin n) := Complex.reCLM.comp (((EuclideanSpace.proj j).restrictScalars ℝ).comp zL)
  let yL (j : Fin n) := Complex.imCLM.comp (((EuclideanSpace.proj j).restrictScalars ℝ).comp zL)
  tL.smulRight tL + ∑ j : Fin n, ((xL j).smulRight (xL j) + (yL j).smulRight (yL j))

@[simp, grind =]
theorem modelBaseBilin_apply (v w : ModelSpace n) :
    modelBaseBilin n v w =
      v.1 * w.1 + ∑ j : Fin n, ((v.2 j).re * (w.2 j).re + (v.2 j).im * (w.2 j).im) := by
  simp [modelBaseBilin]

private theorem modelBaseBilin_symm (v w : ModelSpace n) :
    modelBaseBilin n v w = modelBaseBilin n w v := by
  simp only [modelBaseBilin_apply]
  exact congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private theorem modelBaseBilin_pos (v : ModelSpace n) (hv : v ≠ 0) :
    0 < modelBaseBilin n v v := by
  rw [modelBaseBilin_apply]
  have h1 : 0 ≤ v.1 * v.1 := mul_self_nonneg v.1
  have h2 : 0 ≤ ∑ j : Fin n, ((v.2 j).re * (v.2 j).re + (v.2 j).im * (v.2 j).im) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  by_contra hle; push Not at hle
  have heq : v.1 * v.1 + ∑ j : Fin n, ((v.2 j).re * (v.2 j).re + (v.2 j).im * (v.2 j).im) = 0 :=
    le_antisymm hle (add_nonneg h1 h2)
  have hv1 : v.1 = 0 := mul_self_eq_zero.mp (by linarith)
  have hsum : ∑ j : Fin n, ((v.2 j).re * (v.2 j).re + (v.2 j).im * (v.2 j).im) = 0 := by linarith
  have hv2 : v.2 = 0 := PiLp.ext fun j ↦ by
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).mp hsum j (Finset.mem_univ j)
    exact Complex.ext
      (mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (v.2 j).im]))
      (mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (v.2 j).re]))
  exact hv (Prod.ext hv1 hv2)

private def modelTangentBilin (lam : Fin n → ℝ) :
    TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) →L[ℝ]
      TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) →L[ℝ] ℝ :=
  (modelOfProd lam).arrowCongr
    ((modelOfProd lam).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (modelBaseBilin n)

/-- The canonical left-invariant Riemannian metric `h₀ = dt² + e^{2t} can` on
`KenmotsuModelGroup lam`. -/
def modelMetric (lam : Fin n → ℝ) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ModelSpace n) ∞ (ModelSpace n)
      (fun p : KenmotsuModelGroup lam ↦ TangentSpace 𝓘(ℝ, ModelSpace n) p) :=
  TauCeti.leftInvariantMetric (m := ∞) (n := ω) le_top (modelTangentBilin lam)
    (fun v w ↦ modelBaseBilin_symm
      (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) v)
      (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) w))
    (fun v hv ↦ modelBaseBilin_pos
      (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) v)
      (fun h0 ↦ hv ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n)
        (1 : KenmotsuModelGroup lam)).injective (h0.trans (map_zero _).symm))))

private theorem modelMetric_inner_eq (lam : Fin n → ℝ) (p : KenmotsuModelGroup lam)
    (v w : TangentSpace 𝓘(ℝ, ModelSpace n) p) :
    (modelMetric lam).inner p v w =
      modelTangentBilin lam
        (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (p⁻¹ * ·) p v)
        (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (p⁻¹ * ·) p w) :=
  TauCeti.leftInvariantMetric_inner (m := ∞) (n := ω) le_top (modelTangentBilin lam) _ _ p v w

/-- `KenmotsuModelGroup lam` carries its canonical left-invariant Riemannian metric `h₀`. -/
instance instRiemannianBundleModel (lam : Fin n → ℝ) :
    RiemannianBundle (fun p : KenmotsuModelGroup lam ↦ TangentSpace 𝓘(ℝ, ModelSpace n) p) :=
  ⟨(modelMetric lam).toRiemannianMetric⟩

/-- The canonical left-invariant Riemannian metric `h₀` on `KenmotsuModelGroup lam` is `C^∞`. -/
instance instIsContMDiffRiemannianBundleModel (lam : Fin n → ℝ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, ModelSpace n) ∞ (ModelSpace n)
      (fun p : KenmotsuModelGroup lam ↦ TangentSpace 𝓘(ℝ, ModelSpace n) p) :=
  Bundle.instIsContMDiffRiemannianBundle (modelMetric lam)

/-- The canonical left-invariant Riemannian metric `h₀` on `KenmotsuModelGroup lam` is
continuous. -/
instance instIsContinuousRiemannianBundleModel (lam : Fin n → ℝ) :
    IsContinuousRiemannianBundle (ModelSpace n)
      (fun p : KenmotsuModelGroup lam ↦ TangentSpace 𝓘(ℝ, ModelSpace n) p) :=
  Bundle.instIsContinuousRiemannianBundle (modelMetric lam).toContinuousRiemannianMetric

/-- The Riemannian metric `h₀` on `KenmotsuModelGroup lam` is left-invariant. -/
theorem isLeftInvariantMetric_model (lam : Fin n → ℝ) :
    IsLeftInvariantMetric 𝓘(ℝ, ModelSpace n) (KenmotsuModelGroup lam) :=
  (isLeftInvariantMetric_iff 𝓘(ℝ, ModelSpace n) (KenmotsuModelGroup lam)).mpr fun p a b ↦
    TauCeti.inner_mulInvariantVectorField_leftInvariantMetric (m := ∞) (n := ω) le_top
      (modelTangentBilin lam) _ _ p a b

private theorem complex_mul_exp_inner (t l : ℝ) (z w : ℂ) :
    let α : ℂ := Complex.exp ((t : ℂ) * (1 + Complex.I * (l : ℂ)))
    (z * α).re * (w * α).re + (z * α).im * (w * α).im =
      Real.exp (2 * t) * (z.re * w.re + z.im * w.im) := by
  intro α
  have hnormSq : Complex.normSq α = Real.exp (2 * t) := by
    have hre : ((t : ℂ) * (1 + Complex.I * (l : ℂ))).re = t := by simp
    rw [show α = Complex.exp ((t : ℂ) * (1 + Complex.I * (l : ℂ))) from rfl,
      Complex.normSq_eq_norm_sq, Complex.norm_exp, hre, ← Real.exp_nat_mul]
    ring_nf
  have halg : (z * α).re * (w * α).re + (z * α).im * (w * α).im =
      Complex.normSq α * (z.re * w.re + z.im * w.im) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]; ring
  rw [halg, hnormSq]

/-- Explicit pointwise formula `h₀ = dt² + e^{2t} ∑_j (dx_j² + dy_j²)` for the inner product on
`TangentSpace 𝓘(ℝ, ModelSpace n) p`. -/
theorem modelMetric_inner_apply (lam : Fin n → ℝ) (p : KenmotsuModelGroup lam)
    (v w : TangentSpace 𝓘(ℝ, ModelSpace n) p) :
    ⟪v, w⟫ =
      (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).1 *
          (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p w).1 +
        Real.exp (2 * p.coordT) *
          ∑ j : Fin n,
            (((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).2 j).re *
                ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p w).2 j).re +
              ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).2 j).im *
                ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p w).2 j).im) := by
  change (modelMetric lam).inner p v w = _
  rw [modelMetric_inner_eq]
  have hcast (u : TangentSpace 𝓘(ℝ, ModelSpace n) p) :
      tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)
          (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (p⁻¹ * ·) p u) =
        ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p u).1,
          WithLp.toLp 2 fun j ↦
            (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p u).2 j *
              Complex.exp ((p.coordT : ℂ) * (1 + Complex.I * (lam j : ℂ)))) := by
    have hm := mfderiv_mul_left_model_apply p⁻¹ p u
    have hmul : p⁻¹ * p = 1 := inv_mul_cancel p
    have h1 : tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)
        (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (p⁻¹ * ·) p u) =
        tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (p⁻¹ * p)
          (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (p⁻¹ * ·) p u) := by
      have hc : ∀ (x y : KenmotsuModelGroup lam) (hxy : x = y)
          (z : TangentSpace 𝓘(ℝ, ModelSpace n) x),
          tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) y z =
            tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) x z := by
        rintro x y rfl z; rfl
      exact hc (p⁻¹ * p) 1 hmul _
    rw [h1, hm, KenmotsuModelGroup.coordT_inv]
    refine Prod.ext rfl (PiLp.ext fun j ↦ ?_)
    simp only [Complex.ofReal_neg, neg_neg]
  change modelBaseBilin n
    (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)
      (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (p⁻¹ * ·) p v))
    (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)
      (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (p⁻¹ * ·) p w)) = _
  rw [modelBaseBilin_apply, hcast v, hcast w]
  dsimp only
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ complex_mul_exp_inner p.coordT (lam j)
    ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).2 j)
    ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p w).2 j)

/-- Inner product formula at the identity `1 ∈ G_λ` under `modelOfProd lam`. -/
theorem inner_modelOfProd (lam : Fin n → ℝ) (v w : ModelSpace n) :
    @inner ℝ (TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)) _
      (modelOfProd lam v) (modelOfProd lam w) =
      v.1 * w.1 + ∑ j : Fin n, ((v.2 j).re * (w.2 j).re + (v.2 j).im * (w.2 j).im) := by
  simpa [KenmotsuModelGroup.coordT_one] using
    modelMetric_inner_apply lam 1 (modelOfProd lam v) (modelOfProd lam w)

theorem inner_modelE0_modelE0 (lam : Fin n → ℝ) :
    @inner ℝ (TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)) _
      (modelE0 lam) (modelE0 lam) = 1 := by
  rw [modelE0_def, inner_modelOfProd]; simp

@[simp]
theorem inner_modelE0_modelEj (lam : Fin n → ℝ) (j : Fin n) :
    @inner ℝ (TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)) _
      (modelE0 lam) (modelEj lam j) = 0 := by
  rw [modelE0_def, modelEj_def, inner_modelOfProd]; simp

@[simp]
theorem inner_modelE0_modelFj (lam : Fin n → ℝ) (j : Fin n) :
    @inner ℝ (TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)) _
      (modelE0 lam) (modelFj lam j) = 0 := by
  rw [modelE0_def, modelFj_def, inner_modelOfProd]; simp

@[simp]
theorem inner_modelEj_modelEj (lam : Fin n → ℝ) (j k : Fin n) :
    @inner ℝ (TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)) _
      (modelEj lam j) (modelEj lam k) = if j = k then 1 else 0 := by
  rw [modelEj_def, modelEj_def, inner_modelOfProd]
  simp only [mul_zero, zero_add, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true]; split_ifs with hjk
    · subst hjk; simp
    · simp
  · intro m _ hm; simp [hm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

@[simp]
theorem inner_modelFj_modelFj (lam : Fin n → ℝ) (j k : Fin n) :
    @inner ℝ (TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)) _
      (modelFj lam j) (modelFj lam k) = if j = k then 1 else 0 := by
  rw [modelFj_def, modelFj_def, inner_modelOfProd]
  simp only [mul_zero, zero_add, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true]; split_ifs with hjk
    · subst hjk; simp
    · simp
  · intro m _ hm; simp [hm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

@[simp]
theorem inner_modelEj_modelFj (lam : Fin n → ℝ) (j k : Fin n) :
    @inner ℝ (TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)) _
      (modelEj lam j) (modelFj lam k) = 0 := by
  rw [modelEj_def, modelFj_def, inner_modelOfProd]
  simp only [mul_zero, zero_add, PiLp.single_apply]
  exact Finset.sum_eq_zero fun m _ ↦ by split_ifs <;> simp

/-- Orthonormal basis `(e₀, e₁, ..., eₙ, f₁, ..., fₙ)` of
`TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)`. -/
def modelOrthonormalBasis (lam : Fin n → ℝ) :
    OrthonormalBasis (Unit ⊕ Fin n ⊕ Fin n) ℝ
      (TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)) :=
  OrthonormalBasis.mkOfOrthogonalEqBot
    (v := fun idx ↦ match idx with
      | Sum.inl () => (modelE0 lam : TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam))
      | Sum.inr (Sum.inl j) => modelEj lam j
      | Sum.inr (Sum.inr j) => modelFj lam j)
    (by
      rw [orthonormal_iff_ite]
      rintro (⟨⟩ | j | j) (⟨⟩ | k | k)
      · simpa using inner_modelE0_modelE0 lam
      all_goals simp [real_inner_comm])
    (by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [Submodule.mem_orthogonal] at hx
      set c := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) x
      have hx_eq : x = modelOfProd lam c := rfl
      have hc1 : c.1 = 0 := by
        simpa [hx_eq, modelE0_def, inner_modelOfProd] using
          hx (modelE0 lam) (Submodule.subset_span ⟨Sum.inl (), rfl⟩)
      have hc2 : c.2 = 0 := PiLp.ext fun j ↦ by
        have hre : (c.2 j).re = 0 := by
          have hj := hx (modelEj lam j) (Submodule.subset_span ⟨Sum.inr (Sum.inl j), rfl⟩)
          rw [hx_eq, modelEj_def, inner_modelOfProd] at hj
          simp only [zero_mul, zero_add, PiLp.single_apply] at hj
          rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm])
            (fun h ↦ (h (Finset.mem_univ j)).elim)] at hj
          simpa using hj
        have him : (c.2 j).im = 0 := by
          have hj := hx (modelFj lam j) (Submodule.subset_span ⟨Sum.inr (Sum.inr j), rfl⟩)
          rw [hx_eq, modelFj_def, inner_modelOfProd] at hj
          simp only [zero_mul, zero_add, PiLp.single_apply] at hj
          rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm])
            (fun h ↦ (h (Finset.mem_univ j)).elim)] at hj
          simpa using hj
        exact Complex.ext hre him
      exact (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)).injective
        ((Prod.ext hc1 hc2).trans (map_zero _).symm))

@[simp] theorem modelOrthonormalBasis_e0 (lam : Fin n → ℝ) :
    modelOrthonormalBasis lam (Sum.inl ()) = modelE0 lam := by simp [modelOrthonormalBasis]
@[simp] theorem modelOrthonormalBasis_ej (lam : Fin n → ℝ) (j : Fin n) :
    modelOrthonormalBasis lam (Sum.inr (Sum.inl j)) = modelEj lam j := by
  simp [modelOrthonormalBasis]
@[simp] theorem modelOrthonormalBasis_fj (lam : Fin n → ℝ) (j : Fin n) :
    modelOrthonormalBasis lam (Sum.inr (Sum.inr j)) = modelFj lam j := by
  simp [modelOrthonormalBasis]

end ModelMetric

/-! ### 7. Canonical Almost Contact Metric Structure `(φ₀, ξ₀, η₀)` and Kenmotsu Property -/

section AlmostContact

variable {n : ℕ}

/-- Real-linear endomorphism `(a, u) ↦ (0, i • u)` of `ModelSpace n`. -/
def modelPhiCLM (n : ℕ) : ModelSpace n →L[ℝ] ModelSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (0, Complex.I • v.2)
      map_add' := fun v w ↦ by simp only [Prod.snd_add, smul_add, Prod.mk_add_mk, add_zero]
      map_smul' := fun r v ↦ by
        simp only [Prod.smul_snd, RingHom.id_apply, Prod.smul_mk, smul_zero]
        refine Prod.ext rfl (PiLp.ext fun j ↦ ?_)
        simp only [PiLp.smul_apply, Complex.real_smul, smul_eq_mul]; ring }

@[simp, grind =]
theorem modelPhiCLM_apply (v : ModelSpace n) : modelPhiCLM n v = (0, Complex.I • v.2) := (rfl)

private def modelPhi (lam : Fin n → ℝ) (p : KenmotsuModelGroup lam) :
    TangentSpace 𝓘(ℝ, ModelSpace n) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, ModelSpace n) p :=
  ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p).symm.toContinuousLinearMap.comp
    ((modelPhiCLM n).comp
      (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p).toContinuousLinearMap)).toLinearMap

private def modelEta (lam : Fin n → ℝ) (p : KenmotsuModelGroup lam) :
    Module.Dual ℝ (TangentSpace 𝓘(ℝ, ModelSpace n) p) :=
  ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℂ (Fin n))).comp
    (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p).toContinuousLinearMap).toLinearMap

private theorem modelPhi_eq_sum_frame (lam : Fin n → ℝ) (p : KenmotsuModelGroup lam)
    (v : TangentSpace 𝓘(ℝ, ModelSpace n) p) :
    modelPhi lam p v =
      ∑ j : Fin n,
        (⟪v, mulInvariantVectorField (modelEj lam j) p⟫ •
            mulInvariantVectorField (modelFj lam j) p -
          ⟪v, mulInvariantVectorField (modelFj lam j) p⟫ •
            mulInvariantVectorField (modelEj lam j) p) := by
  obtain ⟨w₀, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  let w : TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) := w₀
  have h1 : modelPhi lam p (mulInvariantVectorField w p) =
      mulInvariantVectorField (modelPhi lam 1 w) p := by
    apply (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p).injective
    set c := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) w
    have hu : w = modelOfProd lam (c.1, c.2) := rfl
    have hφu : modelPhi lam 1 w = modelOfProd lam (0, Complex.I • c.2) := rfl
    change (0, Complex.I • (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p
      (mulInvariantVectorField w p)).2) = _
    rw [hφu, tangentSpaceCastModel_mulInvariantVectorField_modelOfProd, hu,
      tangentSpaceCastModel_mulInvariantVectorField_modelOfProd]
    exact Prod.ext rfl (PiLp.ext fun j ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  have hw : modelPhi lam 1 w =
      ∑ j : Fin n,
        (⟪w, modelEj lam j⟫ • (modelFj lam j : TangentSpace 𝓘(ℝ, ModelSpace n)
            (1 : KenmotsuModelGroup lam)) -
          ⟪w, modelFj lam j⟫ • (modelEj lam j : TangentSpace 𝓘(ℝ, ModelSpace n)
            (1 : KenmotsuModelGroup lam))) := by
    apply (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)).injective
    set c := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) w
    have hw_eq : w = modelOfProd lam c := rfl
    have hre (j : Fin n) : ⟪w, modelEj lam j⟫ = (c.2 j).re := by
      rw [hw_eq, modelEj_def, inner_modelOfProd, mul_zero, zero_add]
      simp only [PiLp.single_apply]
      rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
      simp
    have him (j : Fin n) : ⟪w, modelFj lam j⟫ = (c.2 j).im := by
      rw [hw_eq, modelFj_def, inner_modelOfProd, mul_zero, zero_add]
      simp only [PiLp.single_apply]
      rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
      simp
    change (0, Complex.I • c.2) = _
    rw [map_sum]
    refine Prod.ext (by simp [Prod.fst_sum, modelEj_def, modelFj_def]) (PiLp.ext fun k ↦ ?_)
    simp only [Prod.snd_sum, WithLp.ofLp_sum, Finset.sum_apply, map_sub, map_smul, Prod.snd_sub,
      Prod.smul_snd, PiLp.sub_apply, PiLp.smul_apply, modelEj_def, modelFj_def,
      tangentSpaceCastModel_modelOfProd, PiLp.single_apply, Complex.real_smul, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk])
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    simp only [ite_true, mul_one]; rw [← modelEj_def, ← modelFj_def, hre k, him k]
    apply Complex.ext <;> simp
  change modelPhi lam p (mulInvariantVectorField w p) = _
  rw [h1, hw]
  have hml : ∀ a b : TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam),
      mulInvariantVectorField (a - b) p =
        mulInvariantVectorField a p - mulInvariantVectorField b p := fun a b ↦ map_sub _ a b
  have hsm : ∀ (r : ℝ) (a : TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)),
      mulInvariantVectorField (r • a) p = r • mulInvariantVectorField a p := fun r a ↦
    map_smul _ r a
  change mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (p * ·) 1 _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change mulInvariantVectorField _ p = _
  rw [hml, hsm, hsm,
    (isLeftInvariantMetric_model lam).inner_mulInvariantVectorField p w (modelEj lam j),
    (isLeftInvariantMetric_model lam).inner_mulInvariantVectorField p w (modelFj lam j)]

/-- The canonical left-invariant almost contact metric structure `(φ₀, ξ₀, η₀)` on
`KenmotsuModelGroup lam`, with `ξ₀ = ∂/∂t`, `η₀ = dt`, and `φ₀(a, u) = (0, i • u)`. -/
def modelAlmostContactMetric (lam : Fin n → ℝ) :
    TauCeti.Manifold.AlmostContactMetricStructure 𝓘(ℝ, ModelSpace n) (KenmotsuModelGroup lam) where
  toAlmostContact p :=
    { φ := modelPhi lam p
      ξ := mulInvariantVectorField (modelE0 lam) p
      η := modelEta lam p
      η_ξ := by
        change (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p
          (mulInvariantVectorField (modelE0 lam) p)).1 = 1
        rw [tangentSpaceCastModel_mulInvariantVectorField_modelE0]
      φ_apply_φ v := by
        apply (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p).injective
        simp only [modelPhi, modelEta, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
          modelPhiCLM_apply, map_add, map_neg, map_smul,
          tangentSpaceCastModel_mulInvariantVectorField_modelE0,
          ContinuousLinearMap.coe_fst', Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
        refine Prod.ext (by simp) (PiLp.ext fun j ↦ ?_)
        simp only [Prod.snd_add, Prod.snd_neg, PiLp.smul_apply, smul_eq_mul,
          PiLp.neg_apply, add_zero, ← mul_assoc, Complex.I_mul_I, neg_one_mul] }
  contMDiff_ξ := contMDiff_mulInvariantVectorField_infty (modelE0 lam)
  contMDiff_φ_apply X hX := by
    have hej (j : Fin n) := contMDiff_mulInvariantVectorField_infty (modelEj lam j)
    have hfj (j : Fin n) := contMDiff_mulInvariantVectorField_infty (modelFj lam j)
    have hsum : ContMDiff 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n).tangent ∞
        (fun p ↦ TotalSpace.mk' (ModelSpace n) p
          (∑ j : Fin n,
            (⟪X p, mulInvariantVectorField (modelEj lam j) p⟫ •
                mulInvariantVectorField (modelFj lam j) p -
              ⟪X p, mulInvariantVectorField (modelFj lam j) p⟫ •
                mulInvariantVectorField (modelEj lam j) p))) :=
      ContMDiff.sum_section (I := 𝓘(ℝ, ModelSpace n)) (F := ModelSpace n)
        (V := fun p : KenmotsuModelGroup lam ↦ TangentSpace 𝓘(ℝ, ModelSpace n) p)
        (s := Finset.univ) fun j _ ↦
        ((ContMDiff.inner_bundle (IB := 𝓘(ℝ, ModelSpace n)) (F := ModelSpace n)
          (E := fun p : KenmotsuModelGroup lam ↦ TangentSpace 𝓘(ℝ, ModelSpace n) p)
          hX (hej j)).smul_section (hfj j)).sub_section
          ((ContMDiff.inner_bundle (IB := 𝓘(ℝ, ModelSpace n)) (F := ModelSpace n)
            (E := fun p : KenmotsuModelGroup lam ↦ TangentSpace 𝓘(ℝ, ModelSpace n) p)
            hX (hfj j)).smul_section (hej j))
    exact hsum.congr fun p ↦
      congrArg (TotalSpace.mk' (ModelSpace n) p) (modelPhi_eq_sum_frame lam p (X p))
  inner_φ_φ p u v := by
    rw [modelMetric_inner_apply, modelMetric_inner_apply]
    simp only [modelPhi, modelEta, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, modelPhiCLM_apply,
      ContinuousLinearMap.coe_fst', mul_zero, zero_add]
    have hsum : ∑ j : Fin n,
        (((Complex.I • (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p u).2) j).re *
            ((Complex.I • (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).2) j).re +
          ((Complex.I • (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p u).2) j).im *
            ((Complex.I • (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).2) j).im) =
        ∑ j : Fin n,
          (((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p u).2 j).re *
              ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).2 j).re +
            ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p u).2 j).im *
              ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).2 j).im) :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im]; ring
    rw [hsum]; ring

@[simp] theorem modelAlmostContactMetric_ξ (lam : Fin n → ℝ) (p : KenmotsuModelGroup lam) :
    (modelAlmostContactMetric lam).ξ p = mulInvariantVectorField (modelE0 lam) p := (rfl)
theorem tangentSpaceCastModel_modelAlmostContactMetric_ξ (lam : Fin n → ℝ)
    (p : KenmotsuModelGroup lam) :
    tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p ((modelAlmostContactMetric lam).ξ p) = (1, 0) :=
  tangentSpaceCastModel_mulInvariantVectorField_modelE0 lam p
@[simp] theorem tangentSpaceCastModel_modelAlmostContactMetric_φ (lam : Fin n → ℝ)
    (p : KenmotsuModelGroup lam) (v : TangentSpace 𝓘(ℝ, ModelSpace n) p) :
    tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p ((modelAlmostContactMetric lam).φ p v) =
      (0, Complex.I • (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).2) := (rfl)
@[simp] theorem modelAlmostContactMetric_η (lam : Fin n → ℝ)
    (p : KenmotsuModelGroup lam) (v : TangentSpace 𝓘(ℝ, ModelSpace n) p) :
    (modelAlmostContactMetric lam).η p v =
      (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).1 := (rfl)
@[simp] theorem modelAlmostContactMetric_φ_modelE0 (lam : Fin n → ℝ) :
    (modelAlmostContactMetric lam).φ 1 (modelE0 lam) = 0 := by
  apply (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)).injective
  simp [modelE0_def]
@[simp] theorem modelAlmostContactMetric_φ_modelEj (lam : Fin n → ℝ) (j : Fin n) :
    (modelAlmostContactMetric lam).φ 1 (modelEj lam j) = modelFj lam j := by
  apply (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)).injective
  simp only [tangentSpaceCastModel_modelAlmostContactMetric_φ, modelEj_def, modelFj_def,
    tangentSpaceCastModel_modelOfProd]
  exact Prod.ext rfl (PiLp.ext fun k ↦ by simp [PiLp.single_apply])
@[simp] theorem modelAlmostContactMetric_φ_modelFj (lam : Fin n → ℝ) (j : Fin n) :
    (modelAlmostContactMetric lam).φ 1 (modelFj lam j) = -modelEj lam j := by
  apply (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)).injective
  simp only [tangentSpaceCastModel_modelAlmostContactMetric_φ, modelEj_def, modelFj_def,
    map_neg, tangentSpaceCastModel_modelOfProd, Prod.neg_mk, neg_zero]
  refine Prod.ext rfl (PiLp.ext fun k ↦ ?_)
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply, PiLp.single_apply]
  split_ifs <;> simp [Complex.I_mul_I]

/-- The canonical almost contact metric structure `(φ₀, ξ₀, η₀)` on `G_λ` is left-invariant. -/
theorem isLeftInvariantAlmostContactMetric_model (lam : Fin n → ℝ) :
    IsLeftInvariantAlmostContactMetric (modelAlmostContactMetric lam) where
  metric_leftInvariant := isLeftInvariantMetric_model lam
  ξ_leftInvariant p := by
    rw [modelAlmostContactMetric_ξ, modelAlmostContactMetric_ξ, mulInvariantVectorField_one]
  φ_leftInvariant p v := by
    apply (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p).injective
    set c := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) v
    have hv : v = modelOfProd lam c := rfl
    have hφv : (modelAlmostContactMetric lam).φ 1 v = modelOfProd lam (0, Complex.I • c.2) := rfl
    rw [tangentSpaceCastModel_modelAlmostContactMetric_φ, hφv,
      tangentSpaceCastModel_mulInvariantVectorField_modelOfProd, hv,
      tangentSpaceCastModel_mulInvariantVectorField_modelOfProd]
    exact Prod.ext rfl (PiLp.ext fun j ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)

/-! ### 8. Algebraic Levi-Civita Connection, Kenmotsu Verification, and Curvature -/

section AlgebraicModel

attribute [local instance] LieAlgebra.normedLieRingTangentSpaceOne
  LieAlgebra.innerProductLieAlgebraTangentSpaceOne LieAlgebra.finiteDimensionalTangentSpaceOne

private def horizRealInner (u v : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ∑ j : Fin n, ((u j).re * (v j).re + (u j).im * (v j).im)
private def modelSkew (lam : Fin n → ℝ) (u : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ (-Complex.I * (lam j : ℂ)) * u j
private theorem inner_modelOfProd' (lam : Fin n → ℝ) (v w : ModelSpace n) :
    @inner ℝ (TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)) _
      (modelOfProd lam v) (modelOfProd lam w) = v.1 * w.1 + horizRealInner v.2 w.2 :=
  inner_modelOfProd lam v w
private theorem horizRealInner_comm (u v : EuclideanSpace ℂ (Fin n)) :
    horizRealInner u v = horizRealInner v u := Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem horizRealInner_add_left (u₁ u₂ v : EuclideanSpace ℂ (Fin n)) :
    horizRealInner (u₁ + u₂) v = horizRealInner u₁ v + horizRealInner u₂ v := by
  simp only [horizRealInner, PiLp.add_apply, Complex.add_re, Complex.add_im]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem horizRealInner_add_right (u v₁ v₂ : EuclideanSpace ℂ (Fin n)) :
    horizRealInner u (v₁ + v₂) = horizRealInner u v₁ + horizRealInner u v₂ := by
  rw [horizRealInner_comm, horizRealInner_add_left, horizRealInner_comm, horizRealInner_comm u v₂]
private theorem horizRealInner_smul_left (r : ℝ) (u v : EuclideanSpace ℂ (Fin n)) :
    horizRealInner (r • u) v = r * horizRealInner u v := by
  simp only [horizRealInner, PiLp.smul_apply, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem horizRealInner_smul_right (r : ℝ) (u v : EuclideanSpace ℂ (Fin n)) :
    horizRealInner u (r • v) = r * horizRealInner u v := by
  rw [horizRealInner_comm, horizRealInner_smul_left, horizRealInner_comm]
private theorem horizRealInner_neg_left (u v : EuclideanSpace ℂ (Fin n)) :
    horizRealInner (-u) v = -horizRealInner u v := by
  simpa using horizRealInner_smul_left (-1) u v
private theorem horizRealInner_modelSkew_add (lam : Fin n → ℝ) (u v : EuclideanSpace ℂ (Fin n)) :
    horizRealInner (modelSkew lam u) v + horizRealInner u (modelSkew lam v) = 0 := by
  simp only [horizRealInner, modelSkew]; rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
private theorem horizRealInner_modelSkew_left (lam : Fin n → ℝ) (u v : EuclideanSpace ℂ (Fin n)) :
    horizRealInner (modelSkew lam u) v = -horizRealInner u (modelSkew lam v) := by
  linarith [horizRealInner_modelSkew_add lam u v]
private theorem modelSkew_add (lam : Fin n → ℝ) (u v : EuclideanSpace ℂ (Fin n)) :
    modelSkew lam (u + v) = modelSkew lam u + modelSkew lam v := by ext j; simp [modelSkew, mul_add]
private theorem modelSkew_smul (lam : Fin n → ℝ) (r : ℝ) (u : EuclideanSpace ℂ (Fin n)) :
    modelSkew lam (r • u) = r • modelSkew lam u := by
  ext j; simp only [modelSkew, PiLp.smul_apply, Complex.real_smul]; ring
private theorem modelSkew_I_smul (lam : Fin n → ℝ) (u : EuclideanSpace ℂ (Fin n)) :
    modelSkew lam (Complex.I • u) = Complex.I • modelSkew lam u := by
  ext j; simp only [modelSkew, PiLp.smul_apply, smul_eq_mul]; ring
private theorem modelDerivCLM_eq_neg_add_modelSkew (lam : Fin n → ℝ)
    (u : EuclideanSpace ℂ (Fin n)) : modelDerivCLM lam u = -u + modelSkew lam u := by
  ext j; simp only [modelDerivCLM_apply, PiLp.add_apply, PiLp.neg_apply, modelSkew]; ring

private theorem metricLeviCivita_modelOfProd (lam : Fin n → ℝ) (a b : ℝ)
    (u v : EuclideanSpace ℂ (Fin n)) :
    LieAlgebra.metricLeviCivita
        (modelOfProd lam (a, u) : TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam))
        (modelOfProd lam (b, v)) =
      modelOfProd lam (-horizRealInner u v, b • u + a • modelSkew lam v) := by
  let U : TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) →
      TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) →
      TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) := fun X Y ↦
    let x := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) X
    let y := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) Y
    modelOfProd lam (-horizRealInner x.2 y.2, y.1 • x.2 + x.1 • modelSkew lam y.2)
  have htor : ∀ X Y, U X Y - U Y X = ⁅X, Y⁆ := fun X Y ↦ by
    set x := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) X
    set y := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) Y
    have hbr : ⁅X, Y⁆ = modelOfProd lam
        (0, x.1 • modelDerivCLM lam y.2 - y.1 • modelDerivCLM lam x.2) :=
      bracket_modelOfProd lam x.1 y.1 x.2 y.2
    rw [hbr, show U X Y = modelOfProd lam (-horizRealInner x.2 y.2,
      y.1 • x.2 + x.1 • modelSkew lam y.2) from rfl, show U Y X = modelOfProd lam
      (-horizRealInner y.2 x.2, x.1 • y.2 + y.1 • modelSkew lam x.2) from rfl, ← map_sub]
    refine congrArg (modelOfProd lam) (Prod.ext (by simp [horizRealInner_comm]) ?_)
    simp only [Prod.snd_sub, modelDerivCLM_eq_neg_add_modelSkew, smul_add, smul_neg]; abel
  have hmet : ∀ X Y Z, ⟪U X Y, Z⟫ + ⟪Y, U X Z⟫ = 0 := fun X Y Z ↦ by
    set x := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) X
    set y := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) Y
    set z := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) Z
    have h1 : ⟪U X Y, Z⟫ = -horizRealInner x.2 y.2 * z.1 +
        (y.1 * horizRealInner x.2 z.2 + x.1 * horizRealInner (modelSkew lam y.2) z.2) := by
      rw [show U X Y = modelOfProd lam (-horizRealInner x.2 y.2,
        y.1 • x.2 + x.1 • modelSkew lam y.2) from rfl, show Z = modelOfProd lam z from rfl,
        inner_modelOfProd', horizRealInner_add_left, horizRealInner_smul_left,
        horizRealInner_smul_left]
    have h2 : ⟪Y, U X Z⟫ = y.1 * (-horizRealInner x.2 z.2) +
        (z.1 * horizRealInner y.2 x.2 + x.1 * horizRealInner y.2 (modelSkew lam z.2)) := by
      rw [show Y = modelOfProd lam y from rfl, show U X Z = modelOfProd lam
        (-horizRealInner x.2 z.2, z.1 • x.2 + x.1 • modelSkew lam z.2) from rfl,
        inner_modelOfProd', horizRealInner_add_right, horizRealInner_smul_right,
        horizRealInner_smul_right]
    have hsk := horizRealInner_modelSkew_add lam y.2 z.2
    rw [h1, h2, horizRealInner_comm y.2 x.2]; linear_combination x.1 * hsk
  exact (LieAlgebra.eq_metricLeviCivita_of_torsionFree_of_metricCompatible U htor hmet
    (modelOfProd lam (a, u)) (modelOfProd lam (b, v))).symm

/-- The tangent Lie algebra of `KenmotsuModelGroup lam` with `(φ₀, ξ₀)` is a Kenmotsu Lie
algebra. -/
theorem isKenmotsuLieAlgebra_model (lam : Fin n → ℝ) :
    IsKenmotsuLieAlgebra
      ((modelAlmostContactMetric lam).φ 1) ((modelAlmostContactMetric lam).ξ 1) := by
  refine ⟨(modelAlmostContactMetric lam).inner_ξ_ξ 1, fun X ↦ ?_, fun X Y ↦ ?_, fun X Y ↦ ?_⟩
  · rw [(modelAlmostContactMetric lam).φ_apply_φ 1 X, (modelAlmostContactMetric lam).inner_ξ_right]
  · rw [(modelAlmostContactMetric lam).inner_φ_φ' 1 X Y,
      (modelAlmostContactMetric lam).inner_ξ_right, (modelAlmostContactMetric lam).inner_ξ_right]
  · set x := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) X
    set y := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) Y
    have hX : X = modelOfProd lam (x.1, x.2) := rfl
    have hY : Y = modelOfProd lam (y.1, y.2) := rfl
    have hφX : (modelAlmostContactMetric lam).φ 1 X = modelOfProd lam (0, Complex.I • x.2) := rfl
    have hφY : (modelAlmostContactMetric lam).φ 1 Y = modelOfProd lam (0, Complex.I • y.2) := rfl
    have hξ : (modelAlmostContactMetric lam).ξ 1 = modelOfProd lam (1, 0) := by
      rw [modelAlmostContactMetric_ξ, mulInvariantVectorField_one, modelE0_def]
    have h1 : LieAlgebra.metricLeviCivita X ((modelAlmostContactMetric lam).φ 1 Y) =
        modelOfProd lam (-horizRealInner x.2 (Complex.I • y.2),
          x.1 • modelSkew lam (Complex.I • y.2)) := by
      rw [hX, hφY, metricLeviCivita_modelOfProd]; simp
    have h2 : (modelAlmostContactMetric lam).φ 1 (LieAlgebra.metricLeviCivita X Y) =
        modelOfProd lam (0, Complex.I • (y.1 • x.2 + x.1 • modelSkew lam y.2)) := by
      rw [hX, hY, metricLeviCivita_modelOfProd]; rfl
    have hinner1 : ⟪(modelAlmostContactMetric lam).φ 1 X, Y⟫ =
        -horizRealInner x.2 (Complex.I • y.2) := by
      rw [hφX, hY, inner_modelOfProd', zero_mul, zero_add]
      simp only [horizRealInner, PiLp.smul_apply, smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hinner2 : ⟪Y, (modelAlmostContactMetric lam).ξ 1⟫ = y.1 := by
      rw [hY, hξ, inner_modelOfProd]; simp
    rw [h1, h2, hinner1, hinner2, hξ, hφX]
    apply (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)).injective
    simp only [map_sub, map_smul, tangentSpaceCastModel_modelOfProd, Prod.mk_sub_mk, Prod.smul_mk,
      smul_eq_mul, mul_one, smul_zero, sub_zero, zero_sub]
    refine Prod.ext (by ring) (PiLp.ext fun j ↦ ?_)
    simp only [modelSkew_I_smul, PiLp.smul_apply, PiLp.add_apply,
      Complex.real_smul, smul_eq_mul, PiLp.neg_apply, sub_eq_add_neg]; ring

/-- The model Lie group `(G_λ, h₀, φ₀, ξ₀)` is a Kenmotsu Lie group for every `lam : Fin n → ℝ`. -/
theorem isKenmotsuLieGroup_model (lam : Fin n → ℝ) :
    IsKenmotsuLieGroup (modelAlmostContactMetric lam) :=
  (isKenmotsuLieGroup_iff (modelAlmostContactMetric lam)).mpr
    ⟨isLeftInvariantAlmostContactMetric_model lam,
      (isKenmotsuLieGroup_iff_isKenmotsuLieAlgebra
        (isLeftInvariantAlmostContactMetric_model lam)).mpr (isKenmotsuLieAlgebra_model lam)⟩

/-- Closed-form algebraic Riemann curvature operator of `KenmotsuModelGroup lam`:
`R(X, Y) Z = ⟪X, Z⟫ • Y - ⟪Y, Z⟫ • X` (constant sectional curvature `-1`). -/
theorem metricCurvature_model (lam : Fin n → ℝ)
    (X Y Z : TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)) :
    LieAlgebra.metricCurvature X Y Z = ⟪X, Z⟫ • Y - ⟪Y, Z⟫ • X := by
  set x := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) X
  set y := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) Y
  set z := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam) Z
  have hX : X = modelOfProd lam (x.1, x.2) := rfl
  have hY : Y = modelOfProd lam (y.1, y.2) := rfl
  have hZ : Z = modelOfProd lam (z.1, z.2) := rfl
  have hXY : ⁅X, Y⁆ =
      modelOfProd lam (0, x.1 • modelDerivCLM lam y.2 - y.1 • modelDerivCLM lam x.2) :=
    bracket_modelOfProd lam x.1 y.1 x.2 y.2
  have hXZ : ⟪X, Z⟫ = x.1 * z.1 + horizRealInner x.2 z.2 := by rw [hX, hZ, inner_modelOfProd']
  have hYZ : ⟪Y, Z⟫ = y.1 * z.1 + horizRealInner y.2 z.2 := by rw [hY, hZ, inner_modelOfProd']
  rw [LieAlgebra.metricCurvature_def, hXY]
  conv_lhs =>
    rw [hX, hY, hZ, metricLeviCivita_modelOfProd, metricLeviCivita_modelOfProd,
      metricLeviCivita_modelOfProd, metricLeviCivita_modelOfProd, metricLeviCivita_modelOfProd]
  rw [hXZ, hYZ, hX, hY]
  apply (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)).injective
  simp only [map_sub, map_smul, tangentSpaceCastModel_modelOfProd, Prod.mk_sub_mk, Prod.smul_mk,
    smul_eq_mul]
  refine Prod.ext ?_ (PiLp.ext fun j ↦ ?_)
  · rw [horizRealInner_add_right, horizRealInner_smul_right, horizRealInner_smul_right,
      horizRealInner_add_right, horizRealInner_smul_right, horizRealInner_smul_right,
      horizRealInner_comm y.2 x.2]
    have hbr_inner :
        horizRealInner (x.1 • modelDerivCLM lam y.2 - y.1 • modelDerivCLM lam x.2) z.2 =
          x.1 * (-horizRealInner y.2 z.2 - horizRealInner y.2 (modelSkew lam z.2)) -
            y.1 * (-horizRealInner x.2 z.2 - horizRealInner x.2 (modelSkew lam z.2)) := by
      rw [sub_eq_add_neg, horizRealInner_add_left, horizRealInner_neg_left,
        horizRealInner_smul_left, horizRealInner_smul_left,
        modelDerivCLM_eq_neg_add_modelSkew, modelDerivCLM_eq_neg_add_modelSkew,
        horizRealInner_add_left, horizRealInner_add_left,
        horizRealInner_neg_left, horizRealInner_neg_left,
        horizRealInner_modelSkew_left, horizRealInner_modelSkew_left]
      ring
    rw [hbr_inner]; ring
  · simp only [zero_smul, add_zero, modelSkew_add, modelSkew_smul,
      modelDerivCLM_eq_neg_add_modelSkew, smul_sub, smul_add, smul_neg, smul_smul,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, Complex.real_smul]
    push_cast; ring

/-- The algebraic Ricci curvature on `TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)`
satisfies `Ric(u, v) = (-2n) * ⟪u, v⟫`. -/
theorem metricRicci_model (lam : Fin n → ℝ)
    (u v : TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)) :
    LieAlgebra.metricRicci u v = (-2 * (n : ℝ)) * ⟪u, v⟫ := by
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam))
  rw [LieAlgebra.metricRicci_eq_sum_inner b]
  have hterm (i : Fin (Module.finrank ℝ
      (TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)))) :
      ⟪b i, LieAlgebra.metricCurvature (b i) u v⟫ = ⟪u, b i⟫ * ⟪b i, v⟫ - ⟪u, v⟫ := by
    rw [metricCurvature_model lam (b i) u v, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one,
      real_inner_comm (b i) u]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, b.sum_inner_mul_inner u v, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ModelSpace n) (1 : KenmotsuModelGroup lam)) =
      2 * n + 1 :=
    ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n)
      (1 : KenmotsuModelGroup lam)).toLinearEquiv.finrank_eq).trans (finrank_modelSpace n)
  rw [hdim]; push_cast; ring

end AlgebraicModel

/-- The Levi-Civita Ricci tensor of `(KenmotsuModelGroup lam, h₀)` satisfies
`Ric_p(u, v) = (-2n) * ⟪u, v⟫` at every point `p`. -/
theorem ricciTensor_model (lam : Fin n → ℝ) (p : KenmotsuModelGroup lam)
    (u v : TangentSpace 𝓘(ℝ, ModelSpace n) p) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelSpace n)
        (KenmotsuModelGroup lam)).ricciTensor p u v =
      (-2 * (n : ℝ)) * ⟪u, v⟫ := by
  obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
  obtain ⟨b, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
  have hcov : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelSpace n)
      (KenmotsuModelGroup lam)).IsLeviCivitaConnection :=
    isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, ModelSpace n) (M := KenmotsuModelGroup lam)
  rw [hcov.ricciTensor_mulInvariantVectorField_eq_metricRicci
    (isLeftInvariantMetric_model lam).inner_mulInvariantVectorField a b p,
    metricRicci_model lam a b,
    (isLeftInvariantMetric_model lam).inner_mulInvariantVectorField p a b]

/-- The model Kenmotsu Lie group `(KenmotsuModelGroup lam, h₀)` is Einstein. -/
theorem isEinstein_model (lam : Fin n → ℝ) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ModelSpace n)
        (KenmotsuModelGroup lam)).IsEinstein := by
  rw [CovariantDerivative.isEinstein_iff]
  intro p
  have hdim : 1 ≤ Module.finrank ℝ (TangentSpace 𝓘(ℝ, ModelSpace n) p) := by
    rw [(tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p).toLinearEquiv.finrank_eq, finrank_modelSpace]
    omega
  rw [CovariantDerivative.isEinsteinAt_iff_exists_ricciTensor_eq_smul _ p hdim]
  refine ⟨-2 * (n : ℝ), ?_⟩
  ext u v
  simp only [LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply]
  exact ricciTensor_model lam p u v

end AlmostContact

end Papers.arxiv_2407_16506
