module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naudts, "Duality of quantum
   geometries", arXiv:2401.17908 (v1), https://arxiv.org/abs/2401.17908. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17908.VectorPotential
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Autoparallel Operator Fields and Geodesics of Quantum Connections

This module formalizes autoparallel operator fields along smooth parameter paths and geodesics of
quantum connections in Jan Naudts, *Duality of quantum geometries* (`arXiv:2401.17908v1`): the
induced covariant derivative along a path, path-domain and ambient autoparallelism, automatic
differentiability and vanishing covariant derivative of autoparallel fields under assumption (A5),
the complex subalgebra and involutive star-subalgebra structure of autoparallel fields,
product-form and alpha-family characterizations, path Hamiltonians and geodesics, constancy of the
path Hamiltonian along geodesics, evolution of the quantum vector potential and the Riemannian
geodesic equation, Heisenberg exponential evolution along geodesics, and conservation of tangent
length for self-dual quantum connections. All results are proved under standard Lean axioms.

## Main declarations

- `covDerivDir_along_path_eq`, `IsAutoparallelAlong`, `IsAutoparallel`,
  `hasDerivAt_of_isAutoparallelAlong`, `covDerivDir_eq_zero_of_isAutoparallel`.
- `autoparallelSubalgebra`, `autoparallelFieldSubalgebra`, `autoparallelStarSubalgebra`,
  `autoparallelFieldStarSubalgebra`.
- `isAutoparallelAlong_productForm_iff`, `isAutoparallel_conj_of_isProductForm`,
  `isAutoparallel_alphaConnection_iff`, `isAutoparallel_alphaConnection`.
- `pathHamiltonian`, `IsGeodesic`, `hasDerivAt_pathHamiltonian_zero_of_isGeodesic`,
  `pathHamiltonian_const_of_isGeodesic`, `geodesic_accel_add_deriv_vectorPotential_eq_zero`,
  `deriv_vectorPotential_along_path_eq`, `deriv_vectorPotential_eq_commutator_iff`,
  `geodesic_covDeriv_eq_zero`, `geodesic_eq_connCoeffUpperGram`, `geodesic_eq_connCoeffUpper`.
- `hasDerivAt_heisenbergEvolution`, `vectorPotential_along_geodesic_eq_exp`,
  `gramMatrix_quadForm_const_along_geodesic`, `metricTensor_quadForm_const_along_geodesic`.

## Source correspondence

Corresponds to `alpha_arxiv_v3.tex` (`arXiv:2401.17908v1`):
- Autoparallel operator fields: `sect:embed:auto`, `embed:geo:gen`, `embed:def:parallel`,
  `emb:paralleldef`, and the alpha-family autoparallel transport proposition.
- Geodesics and constant speed: `sect:geo`, `geo:def:geodef`, `geo:geoeq`, `geo:prop:vp`,
  `geo:formal`, `geo:prop:constant`.

## Formalization Notes

In `sect:geo`, part (b) (`geo:prop:vp`) requires `∇_{γ̇} A_p = 0` (it does not follow from
`IsGeodesic` alone; see `deriv_vectorPotential_eq_commutator_iff`), and part (c) (`geo:geoeq`)
holds unconditionally with Gram-raised coefficients `connCoeffUpperGram` and with metric-raised
coefficients `connCoeffUpper` under vanishing expectations `⟪A_p Ω, Ω⟫_ℂ = 0`. Compiling
counterexamples are in `Counterexamples.lean` and documented in `README.md#formalization-notes`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2401_17908

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ} {M : QuantumManifold H n}

private theorem adjoint_mul_eq (A B : H →L[ℂ] H) : (A * B).adjoint = B.adjoint * A.adjoint := by
  simpa only [← ContinuousLinearMap.star_eq_adjoint] using star_mul A B

omit [CompleteSpace H] in
private theorem commutator_sum_left {ι : Type*} (s : Finset ι) (f : ι → (H →L[ℂ] H))
    (B : H →L[ℂ] H) : commutator (∑ i ∈ s, f i) B = ∑ i ∈ s, commutator (f i) B := by
  simp only [commutator_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem kuboMoriInner_sum_left {ι : Type*} (θ : EuclideanSpace ℝ (Fin n)) (s : Finset ι)
    (f : ι → (H →L[ℂ] H)) (Y : H →L[ℂ] H) :
    kuboMoriInner M θ (∑ i ∈ s, f i) Y = ∑ i ∈ s, kuboMoriInner M θ (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, kuboMoriInner_add_left, ih, Finset.sum_insert ha]

private theorem kuboMoriInner_sum_right {ι : Type*} (θ : EuclideanSpace ℝ (Fin n)) (s : Finset ι)
    (X : H →L[ℂ] H) (f : ι → (H →L[ℂ] H)) :
    kuboMoriInner M θ X (∑ i ∈ s, f i) = ∑ i ∈ s, kuboMoriInner M θ X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, kuboMoriInner_add_right, ih, Finset.sum_insert ha]

private theorem eq_of_hasDerivAt_zero_on_dom {γ : ParamPath M} {f : ℝ → (H →L[ℂ] H)}
    (hf : ∀ ⦃u : ℝ⦄, u ∈ γ.dom → HasDerivAt f 0 u) {t s : ℝ} (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    f t = f s := by
  refine γ.convex_dom.is_const_of_fderivWithin_eq_zero
    (fun u hu ↦ (hf hu).differentiableAt.differentiableWithinAt) (fun u hu ↦ ?_) ht hs
  rw [fderivWithin_eq_fderiv (γ.isOpen_dom.uniqueDiffWithinAt hu) (hf hu).differentiableAt,
    (hf hu).hasFDerivAt.fderiv]
  simp

private theorem exp_neg_mul_exp (A : H →L[ℂ] H) (t : ℝ) :
    NormedSpace.exp (t • (-A)) * NormedSpace.exp (t • A) = 1 := by
  have hd : ∀ u : ℝ,
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-A)) * NormedSpace.exp (s • A)) 0 u := by
    intro u
    have h0 : NormedSpace.exp (u • (-A)) * (-A) * NormedSpace.exp (u • A) +
        NormedSpace.exp (u • (-A)) * (A * NormedSpace.exp (u • A)) = 0 := by
      simp only [mul_neg, neg_mul, mul_assoc, neg_add_cancel]
    exact h0 ▸ (hasDerivAt_exp_smul_const (-A) u).fun_mul (hasDerivAt_exp_smul_const' A u)
  have hc := is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt) (fun u ↦ (hd u).deriv) t 0
  simpa only [zero_smul, NormedSpace.exp_zero, mul_one] using hc

omit [CompleteSpace H] in
private theorem smul_I_div_pos (ℏ u : ℝ) (H₀ : H →L[ℂ] H) :
    u • ((Complex.I / (ℏ : ℂ)) • H₀) = ((Complex.I / (ℏ : ℂ)) * (u : ℂ)) • H₀ := by
  rw [← Complex.coe_smul, smul_smul, mul_comm]

omit [CompleteSpace H] in
private theorem smul_I_div_neg (ℏ u : ℝ) (H₀ : H →L[ℂ] H) :
    u • (-((Complex.I / (ℏ : ℂ)) • H₀)) = (-(Complex.I / (ℏ : ℂ)) * (u : ℂ)) • H₀ := by
  rw [← neg_smul, ← Complex.coe_smul, smul_smul, mul_comm]

/-! ### 1. Induced Covariant Derivative and Autoparallel Operator Fields -/

section Autoparallel

/-- Induced covariant derivative of a differentiable operator field `X` along a smooth path `γ`:
`∇_{γ̇(t)} X(γ t) = d/dt X(γ t) + (i / ℏ) ∑_p γ̇^p(t) [A_p(γ t), X(γ t)]`. -/
theorem covDerivDir_along_path_eq (C : QuantumConnection M) (ℏ : ℝ) (γ : ParamPath M)
    {t : ℝ} (ht : t ∈ γ.dom) {X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)}
    {X' : EuclideanSpace ℝ (Fin n) →L[ℝ] (H →L[ℂ] H)} (hX : HasFDerivAt X X' (γ t)) :
    covDerivDir C ℏ (deriv γ.toFun t) X (γ t) =
      deriv (fun u : ℝ ↦ X (γ u)) t +
        (Complex.I / ℏ) • ∑ p : Fin n,
          (deriv γ.toFun t p : ℂ) • commutator (vectorPotential C ℏ p (γ t)) (X (γ t)) := by
  rw [covDerivDir_def, (hasDerivAt_comp_paramPath hX ht).deriv]
  simp only [covDerivCoord_def, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ smul_comm _ _ _

/-- A path-domain operator field `Y : ℝ → (H →L[ℂ] H)` is autoparallel along `γ` for `C` if
`C.transport γ t s * Y s = Y t * C.transport γ t s` for all `t, s ∈ γ.dom`. -/
def IsAutoparallelAlong (C : QuantumConnection M) (γ : ParamPath M)
    (Y : ℝ → (H →L[ℂ] H)) : Prop :=
  ∀ ⦃t s : ℝ⦄, t ∈ γ.dom → s ∈ γ.dom → C.transport γ t s * Y s = Y t * C.transport γ t s
/-- Definitional characterization of `IsAutoparallelAlong`. -/
theorem isAutoparallelAlong_def (C : QuantumConnection M) (γ : ParamPath M)
    (Y : ℝ → (H →L[ℂ] H)) :
    IsAutoparallelAlong C γ Y ↔
      ∀ ⦃t s : ℝ⦄, t ∈ γ.dom → s ∈ γ.dom →
        C.transport γ t s * Y s = Y t * C.transport γ t s := Iff.rfl
/-- An ambient operator field `X : ℝⁿ → (H →L[ℂ] H)` is autoparallel along `γ` for `C` if its
restriction `t ↦ X (γ t)` is autoparallel along `γ`. -/
def IsAutoparallel (C : QuantumConnection M) (γ : ParamPath M)
    (X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)) : Prop :=
  IsAutoparallelAlong C γ (fun t ↦ X (γ t))
/-- Definitional characterization of `IsAutoparallel`. -/
theorem isAutoparallel_def (C : QuantumConnection M) (γ : ParamPath M)
    (X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)) :
    IsAutoparallel C γ X ↔ IsAutoparallelAlong C γ (fun t ↦ X (γ t)) := Iff.rfl

/-- Conjugation parallel transport carries values of an autoparallel field to the target point. -/
theorem hatTransport_eq_of_isAutoparallelAlong {C : QuantumConnection M} {γ : ParamPath M}
    {Y : ℝ → (H →L[ℂ] H)} (hY : IsAutoparallelAlong C γ Y) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) : hatTransport C γ t s (Y s) = Y t := by
  rw [hatTransport_def, hY ht hs, mul_assoc, C.transport_mul_symm γ ht hs, mul_one]
/-- A path-domain field is autoparallel along `γ` iff it is invariant under `hatTransport`. -/
theorem isAutoparallelAlong_iff_hatTransport_eq (C : QuantumConnection M) (γ : ParamPath M)
    (Y : ℝ → (H →L[ℂ] H)) :
    IsAutoparallelAlong C γ Y ↔
      ∀ ⦃t s : ℝ⦄, t ∈ γ.dom → s ∈ γ.dom → hatTransport C γ t s (Y s) = Y t := by
  refine ⟨fun h t s ht hs ↦ hatTransport_eq_of_isAutoparallelAlong h ht hs, fun h t s ht hs ↦ ?_⟩
  simpa only [hatTransport_def, mul_assoc, C.transport_mul_symm γ hs ht, mul_one] using
    congrArg (fun Z ↦ Z * C.transport γ t s) (h ht hs)

/-- Under assumption (A5), every autoparallel operator field along `γ` is automatically
differentiable on `γ.dom` with derivative `-(i / ℏ) [∑_p γ̇^p A_p(γ t), Y t]`. -/
theorem hasDerivAt_of_isAutoparallelAlong {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) {γ : ParamPath M} {Y : ℝ → (H →L[ℂ] H)}
    (hY : IsAutoparallelAlong C γ Y) {t : ℝ} (ht : t ∈ γ.dom) :
    HasDerivAt Y
      ((-(Complex.I / ℏ)) •
        commutator (∑ p : Fin n, (deriv γ.toFun t p : ℂ) • vectorPotential C ℏ p (γ t)) (Y t))
      t := by
  let Hγ : H →L[ℂ] H := ∑ p : Fin n, (deriv γ.toFun t p : ℂ) • vectorPotential C ℏ p (γ t)
  have hderiv :
      ((-(Complex.I / ℏ)) • Hγ) * Y t * C.transport γ t t +
          C.transport γ t t * Y t * ((Complex.I / ℏ) • Hγ) =
        (-(Complex.I / ℏ)) • commutator Hγ (Y t) := by
    rw [C.transport_self γ ht, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, commutator_def,
      smul_sub, neg_smul, neg_smul, sub_eq_add_neg, neg_neg, add_comm]
  refine (hderiv ▸ ((hA5 γ ht).mul_const (Y t)).fun_mul
    (hasDerivAt_transport_second_of_A5 hA5 γ ht)).congr_of_eventuallyEq ?_
  filter_upwards [γ.isOpen_dom.mem_nhds ht] with u hu
  rw [← hatTransport_def, hatTransport_eq_of_isAutoparallelAlong hY hu ht]

/-- Under assumption (A5), the directional covariant derivative of a differentiable autoparallel
ambient operator field along `γ` vanishes on `γ.dom`. -/
theorem covDerivDir_eq_zero_of_isAutoparallel {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) {γ : ParamPath M}
    {X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)} (hX : IsAutoparallel C γ X)
    {t : ℝ} (ht : t ∈ γ.dom) {X' : EuclideanSpace ℝ (Fin n) →L[ℝ] (H →L[ℂ] H)}
    (hXf : HasFDerivAt X X' (γ t)) : covDerivDir C ℏ (deriv γ.toFun t) X (γ t) = 0 := by
  have hconst : HasDerivAt (fun u : ℝ ↦ C.transport γ t u * X (γ u) * C.transport γ u t) 0 t := by
    refine (hasDerivAt_const t (X (γ t))).congr_of_eventuallyEq ?_
    filter_upwards [γ.isOpen_dom.mem_nhds ht] with u hu
    rw [← hatTransport_def, hatTransport_eq_of_isAutoparallelAlong hX ht hu]
  exact (hasDerivAt_pullback_eq_covDeriv hA5 ht hXf).unique hconst

/-! ### 2. Algebra and Involutive Star-Algebra of Autoparallel Fields -/

/-- The constant identity field is autoparallel along every smooth path. -/
theorem isAutoparallelAlong_one (C : QuantumConnection M) (γ : ParamPath M) :
    IsAutoparallelAlong C γ (fun _ ↦ 1) := fun _ _ _ _ ↦ by rw [mul_one, one_mul]
/-- The constant zero field is autoparallel along every smooth path. -/
theorem isAutoparallelAlong_zero (C : QuantumConnection M) (γ : ParamPath M) :
    IsAutoparallelAlong C γ (fun _ ↦ 0) := fun _ _ _ _ ↦ by rw [mul_zero, zero_mul]
/-- The sum of two autoparallel operator fields along `γ` is autoparallel along `γ`. -/
theorem isAutoparallelAlong_add {C : QuantumConnection M} {γ : ParamPath M}
    {Y₁ Y₂ : ℝ → (H →L[ℂ] H)} (h₁ : IsAutoparallelAlong C γ Y₁)
    (h₂ : IsAutoparallelAlong C γ Y₂) : IsAutoparallelAlong C γ (fun t ↦ Y₁ t + Y₂ t) :=
  fun _ _ ht hs ↦ by rw [mul_add, add_mul, h₁ ht hs, h₂ ht hs]
/-- Complex scalar multiples of an autoparallel operator field along `γ` are autoparallel. -/
theorem isAutoparallelAlong_smul {C : QuantumConnection M} {γ : ParamPath M}
    (c : ℂ) {Y : ℝ → (H →L[ℂ] H)} (hY : IsAutoparallelAlong C γ Y) :
    IsAutoparallelAlong C γ (fun t ↦ c • Y t) :=
  fun _ _ ht hs ↦ by rw [mul_smul_comm, smul_mul_assoc, hY ht hs]
/-- The product of two autoparallel operator fields along `γ` is autoparallel along `γ`. -/
theorem isAutoparallelAlong_mul {C : QuantumConnection M} {γ : ParamPath M}
    {Y₁ Y₂ : ℝ → (H →L[ℂ] H)} (h₁ : IsAutoparallelAlong C γ Y₁)
    (h₂ : IsAutoparallelAlong C γ Y₂) : IsAutoparallelAlong C γ (fun t ↦ Y₁ t * Y₂ t) :=
  fun _ _ ht hs ↦ by rw [← mul_assoc, h₁ ht hs, mul_assoc, h₂ ht hs, ← mul_assoc]

/-- The complex subalgebra of path-domain operator fields autoparallel along `γ`. -/
def autoparallelSubalgebra (C : QuantumConnection M) (γ : ParamPath M) :
    Subalgebra ℂ (ℝ → (H →L[ℂ] H)) where
  carrier := {Y | IsAutoparallelAlong C γ Y}
  mul_mem' h₁ h₂ := isAutoparallelAlong_mul h₁ h₂
  one_mem' := isAutoparallelAlong_one C γ
  add_mem' h₁ h₂ := isAutoparallelAlong_add h₁ h₂
  zero_mem' := isAutoparallelAlong_zero C γ
  algebraMap_mem' c := fun _ _ _ _ ↦ by
    simp only [Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul]
/-- Membership characterization for `autoparallelSubalgebra`. -/
@[simp] theorem mem_autoparallelSubalgebra (C : QuantumConnection M) (γ : ParamPath M)
    {Y : ℝ → (H →L[ℂ] H)} : Y ∈ autoparallelSubalgebra C γ ↔ IsAutoparallelAlong C γ Y := Iff.rfl

/-- The complex subalgebra of ambient operator fields autoparallel along `γ`. -/
def autoparallelFieldSubalgebra (C : QuantumConnection M) (γ : ParamPath M) :
    Subalgebra ℂ (EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)) where
  carrier := {X | IsAutoparallel C γ X}
  mul_mem' h₁ h₂ := isAutoparallelAlong_mul h₁ h₂
  one_mem' := isAutoparallelAlong_one C γ
  add_mem' h₁ h₂ := isAutoparallelAlong_add h₁ h₂
  zero_mem' := isAutoparallelAlong_zero C γ
  algebraMap_mem' c := fun _ _ _ _ ↦ by
    simp only [Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul]
/-- Membership characterization for `autoparallelFieldSubalgebra`. -/
@[simp] theorem mem_autoparallelFieldSubalgebra (C : QuantumConnection M) (γ : ParamPath M)
    {X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)} :
    X ∈ autoparallelFieldSubalgebra C γ ↔ IsAutoparallel C γ X := Iff.rfl

/-- For a unitary connection, the pointwise adjoint of an autoparallel field is autoparallel. -/
theorem isAutoparallelAlong_adjoint_of_isUnitary {C : QuantumConnection M}
    (hU : IsUnitaryConnection C) {γ : ParamPath M} {Y : ℝ → (H →L[ℂ] H)}
    (hY : IsAutoparallelAlong C γ Y) : IsAutoparallelAlong C γ (fun t ↦ (Y t).adjoint) := by
  intro t s ht hs
  have hadj := congrArg ContinuousLinearMap.adjoint (hY hs ht)
  rw [adjoint_mul_eq, adjoint_mul_eq, hU γ hs ht] at hadj; exact hadj.symm

/-- For a unitary connection, path-domain autoparallel fields form a complex star-subalgebra. -/
def autoparallelStarSubalgebra (C : QuantumConnection M) (hU : IsUnitaryConnection C)
    (γ : ParamPath M) : StarSubalgebra ℂ (ℝ → (H →L[ℂ] H)) where
  toSubalgebra := autoparallelSubalgebra C γ
  star_mem' {Y} hY := by
    change IsAutoparallelAlong C γ (fun t ↦ star (Y t))
    simpa only [ContinuousLinearMap.star_eq_adjoint] using
      isAutoparallelAlong_adjoint_of_isUnitary hU hY
/-- Membership characterization for `autoparallelStarSubalgebra`. -/
@[simp] theorem mem_autoparallelStarSubalgebra (C : QuantumConnection M)
    (hU : IsUnitaryConnection C) (γ : ParamPath M) {Y : ℝ → (H →L[ℂ] H)} :
    Y ∈ autoparallelStarSubalgebra C hU γ ↔ IsAutoparallelAlong C γ Y := Iff.rfl

/-- For a unitary connection, ambient autoparallel fields form a complex star-subalgebra. -/
def autoparallelFieldStarSubalgebra (C : QuantumConnection M) (hU : IsUnitaryConnection C)
    (γ : ParamPath M) : StarSubalgebra ℂ (EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)) where
  toSubalgebra := autoparallelFieldSubalgebra C γ
  star_mem' {X} hX := by
    change IsAutoparallelAlong C γ (fun t ↦ star (X (γ t)))
    simpa only [ContinuousLinearMap.star_eq_adjoint] using
      isAutoparallelAlong_adjoint_of_isUnitary hU hX
/-- Membership characterization for `autoparallelFieldStarSubalgebra`. -/
@[simp] theorem mem_autoparallelFieldStarSubalgebra (C : QuantumConnection M)
    (hU : IsUnitaryConnection C) (γ : ParamPath M)
    {X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)} :
    X ∈ autoparallelFieldStarSubalgebra C hU γ ↔ IsAutoparallel C γ X := Iff.rfl

/-! ### 3. Product-Form and Alpha-Family Characterizations -/

/-- For a product-form connection with field `V`, a path-domain field `Y` is autoparallel along `γ`
if and only if `V(γ t)⁻¹ * Y t * V(γ t)` is constant along `γ`. -/
theorem isAutoparallelAlong_productForm_iff {C : QuantumConnection M}
    {V : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)} (hP : IsProductForm C V)
    (γ : ParamPath M) (Y : ℝ → (H →L[ℂ] H)) :
    IsAutoparallelAlong C γ Y ↔
      ∀ ⦃t s : ℝ⦄, t ∈ γ.dom → s ∈ γ.dom →
        Ring.inverse (V (γ t)) * Y t * V (γ t) = Ring.inverse (V (γ s)) * Y s * V (γ s) := by
  let v := fun u ↦ V (γ u); let vi := fun u ↦ Ring.inverse (V (γ u))
  constructor <;> intro h t s ht hs
  · have h1 := h ht hs; rw [hP.2 γ ht hs] at h1
    have hVt : vi t * v t = 1 := Ring.inverse_mul_cancel _ (hP.1 (γ.mapsTo ht))
    have hVs : vi s * v s = 1 := Ring.inverse_mul_cancel _ (hP.1 (γ.mapsTo hs))
    calc vi t * Y t * v t = vi t * (Y t * (v t * vi s)) * v s := by
          simp only [mul_assoc, hVs, mul_one]
      _ = vi t * (v t * vi s * Y s) * v s := by rw [← h1]
      _ = vi s * Y s * v s := by simp only [← mul_assoc, hVt, one_mul]
  · have hVt : v t * vi t = 1 := Ring.mul_inverse_cancel _ (hP.1 (γ.mapsTo ht))
    have hVs : v s * vi s = 1 := Ring.mul_inverse_cancel _ (hP.1 (γ.mapsTo hs))
    rw [hP.2 γ ht hs]
    calc v t * vi s * Y s = v t * (vi s * Y s * v s) * vi s := by
          simp only [mul_assoc, hVs, mul_one]
      _ = v t * (vi t * Y t * v t) * vi s := by rw [← h ht hs]
      _ = Y t * (v t * vi s) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hVt, one_mul, mul_assoc]

/-- For a product-form connection with field `V` and any fixed operator `A`, `θ ↦ V θ * A * V θ⁻¹`
is autoparallel along every smooth path `γ`. -/
theorem isAutoparallel_conj_of_isProductForm {C : QuantumConnection M}
    {V : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)} (hP : IsProductForm C V)
    (γ : ParamPath M) (A : H →L[ℂ] H) :
    IsAutoparallel C γ (fun θ ↦ V θ * A * Ring.inverse (V θ)) := by
  rw [isAutoparallel_def, isAutoparallelAlong_productForm_iff hP]
  intro t s ht hs
  have hVt := Ring.inverse_mul_cancel _ (hP.1 (γ.mapsTo ht))
  have hVs := Ring.inverse_mul_cancel _ (hP.1 (γ.mapsTo hs))
  simp only [mul_assoc, hVt, hVs, mul_one]
  rw [← mul_assoc, hVt, one_mul, ← mul_assoc, hVs, one_mul]

/-- An operator field `X` is autoparallel along `γ` for a unitary connection `C₁` if and only if
`θ ↦ T_θ^{-(1-α)} X(θ) T_θ^{1-α}` is autoparallel along `γ` for `alphaConnection C₁ hU hmod α`. -/
theorem isAutoparallel_alphaConnection_iff (C₁ : QuantumConnection M) (hU : IsUnitaryConnection C₁)
    (hmod : ∀ ⦃θ⦄, θ ∈ M.domain → ∀ (lam : ℝ), ∀ ⦃X⦄, X ∈ M.algebra θ →
      CFC.rpow (M.metricOp θ) lam * star X * CFC.rpow (M.metricOp θ) (-lam) ∈ M.algebra θ)
    (α : ℝ) (γ : ParamPath M) (X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)) :
    IsAutoparallel (alphaConnection C₁ hU hmod α) γ
        (fun θ ↦ CFC.rpow (M.metricOp θ) (-(1 - α)) * X θ * CFC.rpow (M.metricOp θ) (1 - α)) ↔
      IsAutoparallel C₁ γ X := by
  let f := fun u ↦ CFC.rpow (M.metricOp (γ u)) (-(1 - α))
  let g := fun u ↦ CFC.rpow (M.metricOp (γ u)) (1 - α)
  have hgf : ∀ ⦃u : ℝ⦄, u ∈ γ.dom → g u * f u = 1 := fun u hu ↦ by
    have hsp := M.isStrictlyPositive_metricOp (γ.mapsTo hu)
    rw [rpow_mul_rpow hsp, add_neg_cancel, rpow_zero_eq_one hsp]
  have hL : ∀ ⦃t s : ℝ⦄, t ∈ γ.dom → s ∈ γ.dom →
      f t * C₁.transport γ t s * g s * (f s * X (γ s) * g s) =
        f t * (C₁.transport γ t s * X (γ s)) * g s := fun t s _ hs ↦ by
    simp only [mul_assoc]; rw [← mul_assoc (g s), hgf hs, one_mul]
  have hR : ∀ ⦃t s : ℝ⦄, t ∈ γ.dom → s ∈ γ.dom →
      f t * X (γ t) * g t * (f t * C₁.transport γ t s * g s) =
        f t * (X (γ t) * C₁.transport γ t s) * g s := fun t s ht _ ↦ by
    simp only [mul_assoc]; rw [← mul_assoc (g t), hgf ht, one_mul]
  constructor <;> intro hX t s ht hs
  · have h0 : f t * C₁.transport γ t s * g s * (f s * X (γ s) * g s) =
        f t * X (γ t) * g t * (f t * C₁.transport γ t s * g s) := by
      simpa only [alphaConnection_transport, alphaTransport_def] using hX ht hs
    rw [hL ht hs, hR ht hs] at h0
    have hcancel : ∀ Z, g t * (f t * Z * g s) * f s = Z := fun Z ↦ by
      simp only [mul_assoc, hgf hs, mul_one]; rw [← mul_assoc, hgf ht, one_mul]
    simpa only [hcancel] using congrArg (fun Z ↦ g t * Z * f s) h0
  · change f t * C₁.transport γ t s * g s * (f s * X (γ s) * g s) =
      f t * X (γ t) * g t * (f t * C₁.transport γ t s * g s)
    rw [hL ht hs, hR ht hs, hX ht hs]

/-- Transport of an autoparallel operator field from a unitary connection `C₁` to the
alpha-family connection `alphaConnection C₁ hU hmod α`. -/
theorem isAutoparallel_alphaConnection (C₁ : QuantumConnection M) (hU : IsUnitaryConnection C₁)
    (hmod : ∀ ⦃θ⦄, θ ∈ M.domain → ∀ (lam : ℝ), ∀ ⦃X⦄, X ∈ M.algebra θ →
      CFC.rpow (M.metricOp θ) lam * star X * CFC.rpow (M.metricOp θ) (-lam) ∈ M.algebra θ)
    (α : ℝ) {γ : ParamPath M} {X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)}
    (hX : IsAutoparallel C₁ γ X) :
    IsAutoparallel (alphaConnection C₁ hU hmod α) γ
      (fun θ ↦ CFC.rpow (M.metricOp θ) (-(1 - α)) * X θ * CFC.rpow (M.metricOp θ) (1 - α)) :=
  (isAutoparallel_alphaConnection_iff C₁ hU hmod α γ X).mpr hX

end Autoparallel

/-! ### 4. Path Hamiltonians, Geodesics, and the Riemannian Geodesic Equation -/

section Geodesics

/-- The path Hamiltonian `H_γ(t) = ∑_p γ̇^p(t) A_p(γ t)` along a smooth parameter path `γ`. -/
noncomputable def pathHamiltonian (C : QuantumConnection M) (ℏ : ℝ) (γ : ParamPath M)
    (t : ℝ) : H →L[ℂ] H :=
  ∑ p : Fin n, (deriv γ.toFun t p : ℂ) • vectorPotential C ℏ p (γ t)
/-- Definitional unfolding of `pathHamiltonian`. -/
theorem pathHamiltonian_def (C : QuantumConnection M) (ℏ : ℝ) (γ : ParamPath M) (t : ℝ) :
    pathHamiltonian C ℏ γ t =
      ∑ p : Fin n, (deriv γ.toFun t p : ℂ) • vectorPotential C ℏ p (γ t) := rfl
/-- A smooth path `γ` is a geodesic for `C` at scale `ℏ` if `pathHamiltonian C ℏ γ` is
autoparallel along `γ`. -/
def IsGeodesic (C : QuantumConnection M) (ℏ : ℝ) (γ : ParamPath M) : Prop :=
  IsAutoparallelAlong C γ (pathHamiltonian C ℏ γ)
/-- Definitional characterization of `IsGeodesic`. -/
theorem isGeodesic_def (C : QuantumConnection M) (ℏ : ℝ) (γ : ParamPath M) :
    IsGeodesic C ℏ γ ↔ IsAutoparallelAlong C γ (pathHamiltonian C ℏ γ) := Iff.rfl

/-- Under assumption (A5), the path Hamiltonian of a geodesic has zero derivative on `γ.dom`,
without additional differentiability assumptions on the vector potential. -/
theorem hasDerivAt_pathHamiltonian_zero_of_isGeodesic {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) {γ : ParamPath M} (hgeo : IsGeodesic C ℏ γ)
    {t : ℝ} (ht : t ∈ γ.dom) : HasDerivAt (pathHamiltonian C ℏ γ) 0 t := by
  simpa only [← pathHamiltonian_def, commutator_self, smul_zero] using
    hasDerivAt_of_isAutoparallelAlong hA5 hgeo ht

/-- Under assumption (A5), `pathHamiltonian C ℏ γ` is constant along every geodesic `γ`. -/
theorem pathHamiltonian_const_of_isGeodesic {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) {γ : ParamPath M} (hgeo : IsGeodesic C ℏ γ)
    {t s : ℝ} (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) :
    pathHamiltonian C ℏ γ t = pathHamiltonian C ℏ γ s :=
  eq_of_hasDerivAt_zero_on_dom
    (fun _ hu ↦ hasDerivAt_pathHamiltonian_zero_of_isGeodesic hA5 hgeo hu) ht hs

/-- Expanded derivative identity along a geodesic:
`∑_p γ̈^p(t) A_p(γ t) + ∑_p γ̇^p(t) d/dt A_p(γ t) = 0`. -/
theorem geodesic_accel_add_deriv_vectorPotential_eq_zero {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) {γ : ParamPath M} (hgeo : IsGeodesic C ℏ γ)
    {t : ℝ} (ht : t ∈ γ.dom)
    (hA : ∀ p : Fin n, DifferentiableAt ℝ (fun u : ℝ ↦ vectorPotential C ℏ p (γ u)) t) :
    ∑ p : Fin n, (deriv (deriv γ.toFun) t p : ℂ) • vectorPotential C ℏ p (γ t) +
      ∑ p : Fin n, (deriv γ.toFun t p : ℂ) •
        deriv (fun u : ℝ ↦ vectorPotential C ℏ p (γ u)) t = 0 := by
  have hdγ : HasDerivAt (deriv γ.toFun) (deriv (deriv γ.toFun) t) t :=
    (((γ.contDiffOn.deriv_of_isOpen γ.isOpen_dom (m := 1) (by simp)).differentiableOn
      (by simp)).differentiableAt (γ.isOpen_dom.mem_nhds ht)).hasDerivAt
  have hsum : HasDerivAt (pathHamiltonian C ℏ γ)
      (∑ p : Fin n, ((deriv γ.toFun t p : ℂ) • deriv (fun u : ℝ ↦ vectorPotential C ℏ p (γ u)) t +
        (deriv (deriv γ.toFun) t p : ℂ) • vectorPotential C ℏ p (γ t))) t :=
    HasDerivAt.fun_sum fun p _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt.comp_hasDerivAt t hdγ).ofReal_comp.fun_smul
        (hA p).hasDerivAt
  have hzero := hsum.unique (hasDerivAt_pathHamiltonian_zero_of_isGeodesic hA5 hgeo ht)
  rwa [Finset.sum_add_distrib, add_comm] at hzero

/-- Exact evolution identity for `A_p(γ t)` along any smooth path `γ`:
`d/dt A_p(γ t) = ∇_{γ̇(t)} A_p(γ t) + (i / ℏ) [A_p(γ t), H_γ(t)]`. -/
theorem deriv_vectorPotential_along_path_eq (C : QuantumConnection M) (ℏ : ℝ) (γ : ParamPath M)
    (p : Fin n) {t : ℝ} (ht : t ∈ γ.dom)
    {A' : EuclideanSpace ℝ (Fin n) →L[ℝ] (H →L[ℂ] H)}
    (hA : HasFDerivAt (vectorPotential C ℏ p) A' (γ t)) :
    deriv (fun u : ℝ ↦ vectorPotential C ℏ p (γ u)) t =
      covDerivDir C ℏ (deriv γ.toFun t) (vectorPotential C ℏ p) (γ t) +
        (Complex.I / ℏ) • commutator (vectorPotential C ℏ p (γ t)) (pathHamiltonian C ℏ γ t) := by
  have hcomm : ∑ q : Fin n, (deriv γ.toFun t q : ℂ) •
        commutator (vectorPotential C ℏ q (γ t)) (vectorPotential C ℏ p (γ t)) =
      -commutator (vectorPotential C ℏ p (γ t)) (pathHamiltonian C ℏ γ t) := by
    rw [commutator_antisymm, neg_neg, pathHamiltonian_def, commutator_sum_left]
    exact Finset.sum_congr rfl fun q _ ↦ (commutator_smul_left _ _ _).symm
  rw [covDerivDir_along_path_eq C ℏ γ ht hA, hcomm, smul_neg, ← sub_eq_add_neg, sub_add_cancel]

/-- Along any smooth path `γ`, `d/dt A_p(γ t) = (i / ℏ) [A_p(γ t), H_γ(t)]` holds at `t` if and
only if the directional covariant derivative `∇_{γ̇(t)} A_p(γ t)` vanishes at `t`. -/
theorem deriv_vectorPotential_eq_commutator_iff (C : QuantumConnection M) (ℏ : ℝ)
    (γ : ParamPath M) (p : Fin n) {t : ℝ} (ht : t ∈ γ.dom)
    {A' : EuclideanSpace ℝ (Fin n) →L[ℝ] (H →L[ℂ] H)}
    (hA : HasFDerivAt (vectorPotential C ℏ p) A' (γ t)) :
    deriv (fun u : ℝ ↦ vectorPotential C ℏ p (γ u)) t =
        (Complex.I / ℏ) • commutator (vectorPotential C ℏ p (γ t)) (pathHamiltonian C ℏ γ t) ↔
      covDerivDir C ℏ (deriv γ.toFun t) (vectorPotential C ℏ p) (γ t) = 0 := by
  rw [deriv_vectorPotential_along_path_eq C ℏ γ p ht hA, add_eq_right]

/-- Under assumption (A5), if `A_p` is autoparallel along `γ` and differentiable at `γ t`, then
`d/dt A_p(γ t) = (i / ℏ) [A_p(γ t), H_γ(t)]`. -/
theorem deriv_vectorPotential_eq_commutator_of_isAutoparallel {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) {γ : ParamPath M} (p : Fin n)
    (hauto : IsAutoparallel C γ (vectorPotential C ℏ p)) {t : ℝ} (ht : t ∈ γ.dom)
    {A' : EuclideanSpace ℝ (Fin n) →L[ℝ] (H →L[ℂ] H)}
    (hA : HasFDerivAt (vectorPotential C ℏ p) A' (γ t)) :
    deriv (fun u : ℝ ↦ vectorPotential C ℏ p (γ u)) t =
      (Complex.I / ℏ) • commutator (vectorPotential C ℏ p (γ t)) (pathHamiltonian C ℏ γ t) :=
  (deriv_vectorPotential_eq_commutator_iff C ℏ γ p ht hA).mpr
    (covDerivDir_eq_zero_of_isAutoparallel hA5 hauto ht hA)

/-- Operator-level geodesic identity under assumption (A5):
`∑_r γ̈^r(t) A_r(γ t) + ∑_p ∑_q (γ̇^p(t) γ̇^q(t)) ∇_p A_q(γ t) = 0`. -/
theorem geodesic_covDeriv_eq_zero {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) {γ : ParamPath M} (hgeo : IsGeodesic C ℏ γ)
    {t : ℝ} (ht : t ∈ γ.dom)
    {A' : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] (H →L[ℂ] H))}
    (hA : ∀ p : Fin n, HasFDerivAt (vectorPotential C ℏ p) (A' p) (γ t)) :
    ∑ r : Fin n, (deriv (deriv γ.toFun) t r : ℂ) • vectorPotential C ℏ r (γ t) +
      ∑ p : Fin n, ∑ q : Fin n,
        ((deriv γ.toFun t p * deriv γ.toFun t q : ℝ) : ℂ) •
          covDerivCoord C ℏ p (vectorPotential C ℏ q) (γ t) = 0 := by
  let v := deriv γ.toFun t; let Hγ := pathHamiltonian C ℏ γ t
  have hmain := geodesic_accel_add_deriv_vectorPotential_eq_zero hA5 hgeo ht
    (fun p ↦ (hasDerivAt_comp_paramPath (hA p) ht).differentiableAt)
  have hcomm_zero : ∑ p : Fin n, (v p : ℂ) •
      ((Complex.I / ℏ) • commutator (vectorPotential C ℏ p (γ t)) Hγ) = 0 := by
    have hpull : ∑ p : Fin n, (v p : ℂ) •
          ((Complex.I / ℏ) • commutator (vectorPotential C ℏ p (γ t)) Hγ) =
        (Complex.I / ℏ) • commutator Hγ Hγ := by
      rw [show Hγ = ∑ p : Fin n, (v p : ℂ) • vectorPotential C ℏ p (γ t) from rfl,
        commutator_sum_left, Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [commutator_smul_left, smul_comm]
    rw [hpull, commutator_self, smul_zero]
  have hsecond : ∑ p : Fin n, (v p : ℂ) • deriv (fun u : ℝ ↦ vectorPotential C ℏ p (γ u)) t =
      ∑ p : Fin n, ∑ q : Fin n, ((v p * v q : ℝ) : ℂ) •
        covDerivCoord C ℏ p (vectorPotential C ℏ q) (γ t) := by
    trans ∑ p : Fin n, (v p : ℂ) • covDerivDir C ℏ v (vectorPotential C ℏ p) (γ t) +
        ∑ p : Fin n, (v p : ℂ) • ((Complex.I / ℏ) • commutator (vectorPotential C ℏ p (γ t)) Hγ)
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [deriv_vectorPotential_along_path_eq C ℏ γ p ht (hA p), smul_add]
    · rw [hcomm_zero, add_zero, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [covDerivDir_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_smul, Complex.ofReal_mul, mul_comm]
  rwa [hsecond] at hmain

/-- Unconditional Gram-contracted geodesic equation using lowered connection coefficients. -/
theorem geodesic_gram_contracted_eq_zero {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) {γ : ParamPath M} (hgeo : IsGeodesic C ℏ γ)
    {t : ℝ} (ht : t ∈ γ.dom)
    {A' : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] (H →L[ℂ] H))}
    (hA : ∀ p : Fin n, HasFDerivAt (vectorPotential C ℏ p) (A' p) (γ t)) (u : Fin n) :
    ∑ r : Fin n, deriv (deriv γ.toFun) t r * gramMatrix C ℏ (γ t) r u +
      ∑ p : Fin n, ∑ q : Fin n,
        connCoeffLower C ℏ (γ t) p q u * deriv γ.toFun t p * deriv γ.toFun t q = 0 := by
  have hinner := congrArg (fun Z ↦ (kuboMoriInner M (γ t) Z (vectorPotential C ℏ u (γ t))).re)
    (geodesic_covDeriv_eq_zero hA5 hgeo ht hA)
  rw [kuboMoriInner_zero_left, Complex.zero_re, kuboMoriInner_add_left, Complex.add_re,
    kuboMoriInner_sum_left, Complex.re_sum, kuboMoriInner_sum_left, Complex.re_sum] at hinner
  have h1 : ∀ r, (kuboMoriInner M (γ t) ((deriv (deriv γ.toFun) t r : ℂ) •
        vectorPotential C ℏ r (γ t)) (vectorPotential C ℏ u (γ t))).re =
      deriv (deriv γ.toFun) t r * gramMatrix C ℏ (γ t) r u := fun r ↦ by
    rw [kuboMoriInner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, gramMatrix_apply]
  have h2 : ∀ p, (kuboMoriInner M (γ t) (∑ q : Fin n,
        ((deriv γ.toFun t p * deriv γ.toFun t q : ℝ) : ℂ) •
          covDerivCoord C ℏ p (vectorPotential C ℏ q) (γ t)) (vectorPotential C ℏ u (γ t))).re =
      ∑ q : Fin n, connCoeffLower C ℏ (γ t) p q u * deriv γ.toFun t p * deriv γ.toFun t q :=
    fun p ↦ by
      rw [kuboMoriInner_sum_left, Complex.re_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by
        rw [kuboMoriInner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
          ← connCoeffLower_def]; ring
  simpa only [h1, h2] using hinner

/-- Geodesic equation with Gram-raised connection coefficients `connCoeffUpperGram`, valid for
every geodesic where `gramMatrix` is invertible (without assuming zero expectations). -/
theorem geodesic_eq_connCoeffUpperGram {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) {γ : ParamPath M} (hgeo : IsGeodesic C ℏ γ)
    {t : ℝ} (ht : t ∈ γ.dom)
    {A' : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] (H →L[ℂ] H))}
    (hA : ∀ p : Fin n, HasFDerivAt (vectorPotential C ℏ p) (A' p) (γ t))
    (hdet : IsUnit (gramMatrix C ℏ (γ t)).det) (s : Fin n) :
    deriv (deriv γ.toFun) t s +
      ∑ p : Fin n, ∑ q : Fin n,
        connCoeffUpperGram C ℏ (γ t) s p q * deriv γ.toFun t p * deriv γ.toFun t q = 0 := by
  let G := gramMatrix C ℏ (γ t); let v := deriv γ.toFun t; let a := deriv (deriv γ.toFun) t
  have hsum : ∑ u : Fin n, G⁻¹ s u * (∑ r : Fin n, a r * G r u +
      ∑ p : Fin n, ∑ q : Fin n, connCoeffLower C ℏ (γ t) p q u * v p * v q) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by rw [geodesic_gram_contracted_eq_zero hA5 hgeo ht hA u, mul_zero]
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  have hfirst : ∑ u : Fin n, G⁻¹ s u * ∑ r : Fin n, a r * G r u = a s := by
    calc ∑ u : Fin n, G⁻¹ s u * ∑ r : Fin n, a r * G r u
        = ∑ u : Fin n, ∑ r : Fin n, a r * (G⁻¹ s u * G u r) :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
              have hG : G r u = G u r := (isSymm_gramMatrix C ℏ (γ t)).apply u r
              rw [hG]; ring
      _ = ∑ r : Fin n, a r * (G⁻¹ * G) s r := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ by
            rw [Matrix.mul_apply, Finset.mul_sum]
      _ = a s := by rw [Matrix.nonsing_inv_mul _ hdet]; simp [Matrix.one_apply]
  have hsecond : ∑ u : Fin n, G⁻¹ s u *
        ∑ p : Fin n, ∑ q : Fin n, connCoeffLower C ℏ (γ t) p q u * v p * v q =
      ∑ p : Fin n, ∑ q : Fin n, connCoeffUpperGram C ℏ (γ t) s p q * v p * v q := by
    calc ∑ u : Fin n, G⁻¹ s u * ∑ p : Fin n, ∑ q : Fin n,
          connCoeffLower C ℏ (γ t) p q u * v p * v q
        = ∑ u : Fin n, ∑ p : Fin n, ∑ q : Fin n,
            G⁻¹ s u * connCoeffLower C ℏ (γ t) p q u * v p * v q :=
          Finset.sum_congr rfl fun u _ ↦ by
            simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦
              Finset.sum_congr rfl fun q _ ↦ by ring
      _ = ∑ p : Fin n, ∑ u : Fin n, ∑ q : Fin n,
            G⁻¹ s u * connCoeffLower C ℏ (γ t) p q u * v p * v q := Finset.sum_comm
      _ = ∑ p : Fin n, ∑ q : Fin n, connCoeffUpperGram C ℏ (γ t) s p q * v p * v q :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ by
              rw [connCoeffUpperGram_def, Finset.sum_mul, Finset.sum_mul]
  rwa [hfirst, hsecond] at hsum

/-- Gram-multiplied form of the geodesic equation along a geodesic with invertible `gramMatrix`. -/
theorem geodesic_gramMatrix_mul_eq_zero {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) {γ : ParamPath M} (hgeo : IsGeodesic C ℏ γ)
    {t : ℝ} (ht : t ∈ γ.dom)
    {A' : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] (H →L[ℂ] H))}
    (hA : ∀ p : Fin n, HasFDerivAt (vectorPotential C ℏ p) (A' p) (γ t))
    (hdet : IsUnit (gramMatrix C ℏ (γ t)).det) (u : Fin n) :
    ∑ r : Fin n, (deriv (deriv γ.toFun) t r + ∑ p : Fin n, ∑ q : Fin n,
        connCoeffUpperGram C ℏ (γ t) r p q * deriv γ.toFun t p * deriv γ.toFun t q) *
      gramMatrix C ℏ (γ t) r u = 0 :=
  Finset.sum_eq_zero fun r _ ↦ by
    rw [geodesic_eq_connCoeffUpperGram hA5 hgeo ht hA hdet r, zero_mul]

/-- Riemannian geodesic equation with metric-raised connection coefficients `connCoeffUpper`,
valid under invertible `metricTensor` and vanishing quantum expectations of `A_p(γ t)`. -/
theorem geodesic_eq_connCoeffUpper {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) {γ : ParamPath M} (hgeo : IsGeodesic C ℏ γ)
    {t : ℝ} (ht : t ∈ γ.dom)
    {A' : Fin n → (EuclideanSpace ℝ (Fin n) →L[ℝ] (H →L[ℂ] H))}
    (hA : ∀ p : Fin n, HasFDerivAt (vectorPotential C ℏ p) (A' p) (γ t))
    (hdet : IsUnit (metricTensor C ℏ (γ t)).det)
    (h0 : ∀ p : Fin n, ⟪vectorPotential C ℏ p (γ t) (M.waveVec (γ t)), M.waveVec (γ t)⟫_ℂ = 0)
    (s : Fin n) :
    deriv (deriv γ.toFun) t s +
      ∑ p : Fin n, ∑ q : Fin n,
        connCoeffUpper C ℏ (γ t) s p q * deriv γ.toFun t p * deriv γ.toFun t q = 0 := by
  have hθ := γ.mapsTo ht
  rw [connCoeffUpper_eq_connCoeffUpperGram_of_zero_expectation C ℏ hθ h0]
  have hdetG : IsUnit (gramMatrix C ℏ (γ t)).det := by
    rwa [← metricTensor_eq_gramMatrix_of_zero_expectation C ℏ hθ h0]
  exact geodesic_eq_connCoeffUpperGram hA5 hgeo ht hA hdetG s

/-! ### 5. Heisenberg Exponential Evolution along Geodesics -/

/-- Forward verification that the Heisenberg conjugation flow
`t ↦ exp (-(i / ℏ) t H₀) * A₀ * exp ((i / ℏ) t H₀)` solves `dA/dt = (i / ℏ) [A(t), H₀]`. -/
theorem hasDerivAt_heisenbergEvolution (ℏ : ℝ) (H₀ A₀ : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ NormedSpace.exp ((-(Complex.I / ℏ) * u) • H₀) * A₀ *
        NormedSpace.exp (((Complex.I / ℏ) * u) • H₀))
      ((Complex.I / ℏ) • commutator (NormedSpace.exp ((-(Complex.I / ℏ) * t) • H₀) * A₀ *
        NormedSpace.exp (((Complex.I / ℏ) * t) • H₀)) H₀) t := by
  let K : H →L[ℂ] H := (Complex.I / (ℏ : ℂ)) • H₀
  have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-(Complex.I / ℏ) * u) • H₀))
      ((-K) * NormedSpace.exp ((-(Complex.I / ℏ) * t) • H₀)) t := by
    simpa only [smul_I_div_neg] using
      hasDerivAt_exp_smul_const' (-((Complex.I / (ℏ : ℂ)) • H₀)) t
  have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (((Complex.I / ℏ) * u) • H₀))
      (NormedSpace.exp (((Complex.I / ℏ) * t) • H₀) * K) t := by
    simpa only [smul_I_div_pos] using
      hasDerivAt_exp_smul_const ((Complex.I / (ℏ : ℂ)) • H₀) t
  have hval : (-K) * NormedSpace.exp ((-(Complex.I / ℏ) * t) • H₀) * A₀ *
        NormedSpace.exp (((Complex.I / ℏ) * t) • H₀) +
      NormedSpace.exp ((-(Complex.I / ℏ) * t) • H₀) * A₀ *
        (NormedSpace.exp (((Complex.I / ℏ) * t) • H₀) * K) =
      (Complex.I / ℏ) • commutator (NormedSpace.exp ((-(Complex.I / ℏ) * t) • H₀) * A₀ *
        NormedSpace.exp (((Complex.I / ℏ) * t) • H₀)) H₀ := by
    rw [commutator_def, smul_sub, sub_eq_add_neg, add_comm]
    simp only [K, neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
  exact hval ▸ (h1.mul_const A₀).fun_mul h2

/-- Uniqueness of the Heisenberg exponential formula along a geodesic: under assumption (A5), if
`A_p(γ u)` solves `d/du A_p(γ u) = (i / ℏ) [A_p(γ u), H_γ(u)]` on `γ.dom`, then `A_p(γ t)` is
given by exponential conjugation by the constant path Hamiltonian `H_γ(0)`. -/
theorem vectorPotential_along_geodesic_eq_exp {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) {γ : ParamPath M} (hgeo : IsGeodesic C ℏ γ)
    (p : Fin n) (h0 : (0 : ℝ) ∈ γ.dom)
    (hode : ∀ ⦃t : ℝ⦄, t ∈ γ.dom →
      HasDerivAt (fun u : ℝ ↦ vectorPotential C ℏ p (γ u))
        ((Complex.I / ℏ) •
          commutator (vectorPotential C ℏ p (γ t)) (pathHamiltonian C ℏ γ t)) t)
    {t : ℝ} (ht : t ∈ γ.dom) :
    vectorPotential C ℏ p (γ t) =
      NormedSpace.exp ((-(Complex.I / ℏ) * t) • pathHamiltonian C ℏ γ 0) *
        vectorPotential C ℏ p (γ 0) *
        NormedSpace.exp (((Complex.I / ℏ) * t) • pathHamiltonian C ℏ γ 0) := by
  let H₀ := pathHamiltonian C ℏ γ 0; let K := (Complex.I / (ℏ : ℂ)) • H₀
  let g := fun u : ℝ ↦
    NormedSpace.exp (u • K) * vectorPotential C ℏ p (γ u) * NormedSpace.exp (u • (-K))
  have hg_zero : ∀ ⦃u : ℝ⦄, u ∈ γ.dom → HasDerivAt g 0 u := fun u hu ↦ by
    have h2 : HasDerivAt (fun v : ℝ ↦ vectorPotential C ℏ p (γ v))
        ((Complex.I / ℏ) • commutator (vectorPotential C ℏ p (γ u)) H₀) u := by
      simpa only [pathHamiltonian_const_of_isGeodesic hA5 hgeo hu h0] using hode hu
    have hcomm : (Complex.I / ℏ) • commutator (vectorPotential C ℏ p (γ u)) H₀ =
        vectorPotential C ℏ p (γ u) * K - K * vectorPotential C ℏ p (γ u) := by
      simp only [K, commutator_def, smul_sub, smul_mul_assoc, mul_smul_comm]
    have hcancel : (NormedSpace.exp (u • K) * K * vectorPotential C ℏ p (γ u) +
          NormedSpace.exp (u • K) * ((Complex.I / ℏ) •
            commutator (vectorPotential C ℏ p (γ u)) H₀)) * NormedSpace.exp (u • (-K)) +
        NormedSpace.exp (u • K) * vectorPotential C ℏ p (γ u) *
          ((-K) * NormedSpace.exp (u • (-K))) = 0 := by
      rw [hcomm]; simp only [mul_sub, add_mul, sub_mul, neg_mul, mul_neg, mul_assoc]; abel
    exact hcancel ▸ ((hasDerivAt_exp_smul_const K u).fun_mul h2).fun_mul
      (hasDerivAt_exp_smul_const' (-K) u)
  have hgt : g t = vectorPotential C ℏ p (γ 0) := by
    rw [eq_of_hasDerivAt_zero_on_dom hg_zero ht h0]
    simp only [g, zero_smul, NormedSpace.exp_zero, one_mul, mul_one]
  have hmul := exp_neg_mul_exp K t
  have hconj := congrArg (fun Z ↦ NormedSpace.exp (t • (-K)) * Z * NormedSpace.exp (t • K)) hgt
  have hL : NormedSpace.exp (t • (-K)) * g t * NormedSpace.exp (t • K) =
      vectorPotential C ℏ p (γ t) := by
    dsimp only [g]; simp only [← mul_assoc, hmul, one_mul]; rw [mul_assoc, hmul, mul_one]
  rwa [hL, smul_I_div_pos, smul_I_div_neg] at hconj

/-! ### 6. Conservation of Tangent Length for Self-Dual Connections -/

/-- Conjugation parallel transport of a self-dual quantum connection preserves `kuboMoriInner` on
all bounded operators along every smooth path. -/
theorem kuboMoriInner_hatTransport_selfDual {C : QuantumConnection M}
    (hsd : IsDualConnection C C) (γ : ParamPath M) {t s : ℝ}
    (ht : t ∈ γ.dom) (hs : s ∈ γ.dom) (X Y : H →L[ℂ] H) :
    kuboMoriInner M (γ t) (hatTransport C γ t s X) (hatTransport C γ t s Y) =
      kuboMoriInner M (γ s) X Y := by
  rw [← kuboMoriInner_hatTransport_eq_dualTransportRaw C γ ht hs,
    ← isDualConnection_transport_eq C C hsd γ hs ht,
    ← isDualConnection_transport_eq C C hsd γ ht hs,
    ← hatTransport_def, hatTransport_symm_apply C γ ht hs Y]

/-- The real Kubo–Mori Gram quadratic form evaluated on `γ̇(t)` equals the real part of the
Kubo–Mori self-inner product of the path Hamiltonian. -/
theorem gramMatrix_quadForm_eq_re_kuboMoriInner (C : QuantumConnection M) (ℏ : ℝ)
    (γ : ParamPath M) (t : ℝ) :
    ∑ p : Fin n, ∑ q : Fin n,
        gramMatrix C ℏ (γ t) p q * deriv γ.toFun t p * deriv γ.toFun t q =
      (kuboMoriInner M (γ t) (pathHamiltonian C ℏ γ t) (pathHamiltonian C ℏ γ t)).re := by
  rw [pathHamiltonian_def, kuboMoriInner_sum_left, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [kuboMoriInner_sum_right, Complex.re_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [kuboMoriInner_smul_left, kuboMoriInner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, gramMatrix_apply]; ring

/-- The quantum metric tensor quadratic form evaluated on `γ̇(t)` equals the Kubo–Mori variance of
the path Hamiltonian. -/
theorem metricTensor_quadForm_eq_re_kuboMoriInner (C : QuantumConnection M) (ℏ : ℝ)
    (γ : ParamPath M) (t : ℝ) :
    ∑ p : Fin n, ∑ q : Fin n,
        metricTensor C ℏ (γ t) p q * deriv γ.toFun t p * deriv γ.toFun t q =
      (kuboMoriInner M (γ t) (pathHamiltonian C ℏ γ t) (pathHamiltonian C ℏ γ t) -
        kuboMoriInner M (γ t) (pathHamiltonian C ℏ γ t) 1 *
          kuboMoriInner M (γ t) 1 (pathHamiltonian C ℏ γ t)).re := by
  let v := deriv γ.toFun t; let A := fun p ↦ vectorPotential C ℏ p (γ t)
  have hexp : kuboMoriInner M (γ t) (pathHamiltonian C ℏ γ t) 1 *
        kuboMoriInner M (γ t) 1 (pathHamiltonian C ℏ γ t) =
      ∑ p : Fin n, ∑ q : Fin n, ((v p * v q : ℝ) : ℂ) *
        (kuboMoriInner M (γ t) (A p) 1 * kuboMoriInner M (γ t) 1 (A q)) := by
    rw [pathHamiltonian_def, kuboMoriInner_sum_left, kuboMoriInner_sum_right, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by
        rw [kuboMoriInner_smul_left, kuboMoriInner_smul_right, Complex.conj_ofReal,
          Complex.ofReal_mul]; ring
  have hgram : kuboMoriInner M (γ t) (pathHamiltonian C ℏ γ t) (pathHamiltonian C ℏ γ t) =
      ∑ p : Fin n, ∑ q : Fin n, ((v p * v q : ℝ) : ℂ) * kuboMoriInner M (γ t) (A p) (A q) := by
    rw [pathHamiltonian_def, kuboMoriInner_sum_left]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [kuboMoriInner_sum_right]; exact Finset.sum_congr rfl fun q _ ↦ by
        rw [kuboMoriInner_smul_left, kuboMoriInner_smul_right, Complex.conj_ofReal,
          Complex.ofReal_mul]; ring
  rw [hgram, hexp, ← Finset.sum_sub_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Complex.re_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [← mul_sub, Complex.re_ofReal_mul, metricTensor_apply]; ring

/-- Along any geodesic of a self-dual quantum connection, the Gram quadratic form
`∑_{p, q} G_{pq}(γ t) γ̇^p(t) γ̇^q(t)` is constant on `γ.dom`. -/
theorem gramMatrix_quadForm_const_along_geodesic {C : QuantumConnection M} {ℏ : ℝ}
    (hsd : IsDualConnection C C) {γ : ParamPath M} (hgeo : IsGeodesic C ℏ γ)
    {s t : ℝ} (hs : s ∈ γ.dom) (ht : t ∈ γ.dom) :
    ∑ p : Fin n, ∑ q : Fin n,
        gramMatrix C ℏ (γ s) p q * deriv γ.toFun s p * deriv γ.toFun s q =
      ∑ p : Fin n, ∑ q : Fin n,
        gramMatrix C ℏ (γ t) p q * deriv γ.toFun t p * deriv γ.toFun t q := by
  rw [gramMatrix_quadForm_eq_re_kuboMoriInner, gramMatrix_quadForm_eq_re_kuboMoriInner,
    ← kuboMoriInner_hatTransport_selfDual hsd γ ht hs,
    hatTransport_eq_of_isAutoparallelAlong hgeo ht hs]

/-- Along any geodesic of a self-dual quantum connection, the Riemannian metric-tensor squared
speed `∑_{p, q} g_{pq}(γ t) γ̇^p(t) γ̇^q(t)` is constant on `γ.dom` (even without assuming
vanishing quantum expectations, since `hatTransport` fixes the identity operator). -/
theorem metricTensor_quadForm_const_along_geodesic {C : QuantumConnection M} {ℏ : ℝ}
    (hsd : IsDualConnection C C) {γ : ParamPath M} (hgeo : IsGeodesic C ℏ γ)
    {s t : ℝ} (hs : s ∈ γ.dom) (ht : t ∈ γ.dom) :
    ∑ p : Fin n, ∑ q : Fin n,
        metricTensor C ℏ (γ s) p q * deriv γ.toFun s p * deriv γ.toFun s q =
      ∑ p : Fin n, ∑ q : Fin n,
        metricTensor C ℏ (γ t) p q * deriv γ.toFun t p * deriv γ.toFun t q := by
  rw [metricTensor_quadForm_eq_re_kuboMoriInner, metricTensor_quadForm_eq_re_kuboMoriInner,
    ← kuboMoriInner_hatTransport_selfDual hsd γ ht hs (pathHamiltonian C ℏ γ s)
      (pathHamiltonian C ℏ γ s),
    ← kuboMoriInner_hatTransport_selfDual hsd γ ht hs (pathHamiltonian C ℏ γ s) 1,
    ← kuboMoriInner_hatTransport_selfDual hsd γ ht hs 1 (pathHamiltonian C ℏ γ s),
    hatTransport_eq_of_isAutoparallelAlong hgeo ht hs, hatTransport_one C γ ht hs]

end Geodesics

end Papers.arxiv_2401_17908
