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

public import Papers.arxiv_2401_17908.Basic
public import Papers.arxiv_2401_17908.QuantumConnection
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Quantum Vector Potential, Covariant Derivatives, Metric Tensor, and U(1) Gauge Invariance

This module formalizes the quantum vector potential of a quantum connection, assumption (A5) and
the resulting Schrödinger equation along smooth parameter paths, the commutator and operator-valued
covariant derivative with its pullback-derivative justification and derivation properties,
connection coefficients, the Kubo–Mori Gram matrix and quantum metric tensor (symmetry, positive
semidefiniteness, invertibility comparison, and orthogonal projection of covariant derivatives),
and `U(1)` gauge invariance of the quantum metric tensor from Jan Naudts, *Duality of quantum
geometries* (`arXiv:2401.17908v1`). All results are proved under standard Lean axioms.

## Main declarations

- `coordDeriv`, `hasDerivAt_comp_paramPath`, `vectorPotential`,
  `vectorPotential_eq_neg_deriv_second`, `isSelfAdjoint_vectorPotential_of_isUnitary`,
  `HasLinearVectorPotential`, `schrodinger_eq_along_path`.
- `commutator`, `commutator_jacobi`, `covDerivCoord`, `covDerivDir`,
  `hasDerivAt_pullback_eq_covDeriv`, `covDerivDirLinearMap`, `covDerivCoord_add`,
  `covDerivCoord_smul_fun`.
- `connCoeffLower`, `gramMatrix`, `metricTensor`, `connCoeffUpper`, `connCoeffUpperGram`,
  `posSemidef_gramMatrix`, `posSemidef_metricTensor`, `metricTensor_eigenvalues_nonneg`,
  `isSymm_metricTensor`, `isUnit_det_gramMatrix_of_isUnit_det_metricTensor`,
  `re_kuboMoriInner_covDeriv_sub_gram_eq_zero`, `re_kuboMoriInner_covDeriv_sub_metric_eq_zero`.
- `u1GaugeTransform`, `u1GaugeManifold`, `u1GaugeConnection`, `vectorPotential_u1GaugeConnection`,
  `metricTensor_u1GaugeConnection`.

## Source correspondence

Corresponds to `alpha_arxiv_v3.tex` (`arXiv:2401.17908v1`):
- Quantum vector potential, (A5), and Schrödinger equation: `sect:vecpot`, `field:qp:def`,
  `field:qvp:lin`.
- Covariant derivatives, connection coefficients, and metric tensor: `field:qvp:defcovder`,
  `qc:concoefdef`, `covder:gdef`, `qvp:nabla_exp`.
- `U(1)` gauge invariance of `g`: `sect:discus` ("The metric tensor").

## Formalization Notes

In `qvp:nabla_exp`, raising `Γ_{qp,s} = Re(∇_q A_p, A_s)_θ` with `g⁻¹` does not yield a
`Re(·, ·)_θ`-orthogonal residual when `⟪A_r Ω_θ, Ω_θ⟫_ℂ ≠ 0`. Here
`re_kuboMoriInner_covDeriv_sub_gram_eq_zero` proves unconditional orthogonality with `G⁻¹`
(`connCoeffUpperGram`), and `re_kuboMoriInner_covDeriv_sub_metric_eq_zero` recovers `g⁻¹` under
vanishing expectations; see `Counterexamples.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2401_17908

/-! ### 1. Directional Coordinate Derivatives and Chain Rule -/

section CoordDeriv
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional derivative of `f : ℝⁿ → E` along the `p`-th coordinate axis at `θ`. -/
noncomputable def coordDeriv (f : EuclideanSpace ℝ (Fin n) → E) (p : Fin n)
    (θ : EuclideanSpace ℝ (Fin n)) : E := deriv (fun t : ℝ ↦ f (θ + t • coordVec n p)) 0
/-- Definitional unfolding of `coordDeriv`. -/
theorem coordDeriv_def (f : EuclideanSpace ℝ (Fin n) → E) (p : Fin n)
    (θ : EuclideanSpace ℝ (Fin n)) :
    coordDeriv f p θ = deriv (fun t : ℝ ↦ f (θ + t • coordVec n p)) 0 := rfl
/-- The coordinate derivative of a constant map vanishes. -/
@[simp] theorem coordDeriv_const (c : E) (p : Fin n) (θ : EuclideanSpace ℝ (Fin n)) :
    coordDeriv (fun _ ↦ c) p θ = 0 := by rw [coordDeriv_def, deriv_const]
/-- Additivity of `coordDeriv` for maps differentiable along the `p`-th axis. -/
theorem coordDeriv_add {f g : EuclideanSpace ℝ (Fin n) → E} {p : Fin n}
    {θ : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (fun t : ℝ ↦ f (θ + t • coordVec n p)) 0)
    (hg : DifferentiableAt ℝ (fun t : ℝ ↦ g (θ + t • coordVec n p)) 0) :
    coordDeriv (fun φ ↦ f φ + g φ) p θ = coordDeriv f p θ + coordDeriv g p θ :=
  (hf.hasDerivAt.fun_add hg.hasDerivAt).deriv
/-- Difference rule for `coordDeriv` along the `p`-th axis. -/
theorem coordDeriv_sub {f g : EuclideanSpace ℝ (Fin n) → E} {p : Fin n}
    {θ : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (fun t : ℝ ↦ f (θ + t • coordVec n p)) 0)
    (hg : DifferentiableAt ℝ (fun t : ℝ ↦ g (θ + t • coordVec n p)) 0) :
    coordDeriv (fun φ ↦ f φ - g φ) p θ = coordDeriv f p θ - coordDeriv g p θ :=
  (hf.hasDerivAt.fun_sub hg.hasDerivAt).deriv
/-- Constant scalar multiplication commutes with `coordDeriv`. -/
theorem coordDeriv_smul {R : Type*} [Semiring R] [Module R E] [SMulCommClass ℝ R E]
    [ContinuousConstSMul R E] (c : R) {f : EuclideanSpace ℝ (Fin n) → E} {p : Fin n}
    {θ : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (fun t : ℝ ↦ f (θ + t • coordVec n p)) 0) :
    coordDeriv (fun φ ↦ c • f φ) p θ = c • coordDeriv f p θ := (hf.hasDerivAt.const_smul c).deriv
/-- If `HasFDerivAt f f' θ`, then `coordDeriv f p θ = f' (coordVec n p)`. -/
theorem coordDeriv_eq_fderiv {f : EuclideanSpace ℝ (Fin n) → E}
    {f' : EuclideanSpace ℝ (Fin n) →L[ℝ] E} {θ : EuclideanSpace ℝ (Fin n)}
    (hf : HasFDerivAt f f' θ) (p : Fin n) : coordDeriv f p θ = f' (coordVec n p) := by
  have hl : HasDerivAt (fun t : ℝ ↦ θ + t • coordVec n p) (0 + (1 : ℝ) • coordVec n p) 0 :=
    (hasDerivAt_const (0 : ℝ) θ).add ((hasDerivAt_id (0 : ℝ)).smul_const (coordVec n p))
  rw [zero_add, one_smul] at hl
  exact ((by simpa using hf : HasFDerivAt f f' (θ + (0 : ℝ) • coordVec n p)).comp_hasDerivAt 0
    hl).deriv

section OpCoordDeriv
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Product rule for `coordDeriv` on operator-valued fields. -/
theorem coordDeriv_mul {f g : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)} {p : Fin n}
    {θ : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (fun t : ℝ ↦ f (θ + t • coordVec n p)) 0)
    (hg : DifferentiableAt ℝ (fun t : ℝ ↦ g (θ + t • coordVec n p)) 0) :
    coordDeriv (fun φ ↦ f φ * g φ) p θ = coordDeriv f p θ * g θ + f θ * coordDeriv g p θ := by
  simpa only [coordDeriv_def, zero_smul, add_zero] using (hf.hasDerivAt.fun_mul hg.hasDerivAt).deriv
/-- Leibniz rule for `coordDeriv` on a complex scalar field times an operator-valued field. -/
theorem coordDeriv_smul_field {f : EuclideanSpace ℝ (Fin n) → ℂ}
    {X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)} {p : Fin n} {θ : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (fun t : ℝ ↦ f (θ + t • coordVec n p)) 0)
    (hX : DifferentiableAt ℝ (fun t : ℝ ↦ X (θ + t • coordVec n p)) 0) :
    coordDeriv (fun φ ↦ f φ • X φ) p θ = coordDeriv f p θ • X θ + f θ • coordDeriv X p θ := by
  rw [add_comm]; simpa only [coordDeriv_def, zero_smul, add_zero] using
    (hf.hasDerivAt.fun_smul hX.hasDerivAt).deriv
/-- Chain rule along a smooth parameter path `γ` at `t ∈ γ.dom`. -/
theorem hasDerivAt_comp_paramPath {M : QuantumManifold H n}
    {X : EuclideanSpace ℝ (Fin n) → E} {X' : EuclideanSpace ℝ (Fin n) →L[ℝ] E}
    {γ : ParamPath M} {t : ℝ} (hX : HasFDerivAt X X' (γ t)) (ht : t ∈ γ.dom) :
    HasDerivAt (fun u : ℝ ↦ X (γ u)) (∑ p : Fin n, deriv γ.toFun t p • coordDeriv X p (γ t)) t := by
  have hsum : X' (deriv γ.toFun t) = ∑ p : Fin n, deriv γ.toFun t p • coordDeriv X p (γ t) := by
    have hb : deriv γ.toFun t = ∑ p : Fin n, deriv γ.toFun t p • coordVec n p := by
      ext q; simp [coordVec_apply]
    conv_lhs => rw [hb]
    rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, coordDeriv_eq_fderiv hX p]
  exact hsum ▸ hX.comp_hasDerivAt t (paramPath_hasDerivAt γ ht)
end OpCoordDeriv
end CoordDeriv

/-! ### 2. Quantum Vector Potential, Assumption A5, and Schrödinger Equation -/

section VectorPotential
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ} {M : QuantumManifold H n}

/-- Quantum vector potential `A_p(θ) = i ℏ d/dt Π(γ_p^θ)^t_0 |_{t=0}` on `M.domain`. -/
noncomputable def vectorPotential (C : QuantumConnection M) (ℏ : ℝ) (p : Fin n)
    (θ : EuclideanSpace ℝ (Fin n)) : H →L[ℂ] H :=
  @dite _ (θ ∈ M.domain) (Classical.propDecidable _)
    (fun hθ ↦ (Complex.I * ℏ) • deriv (fun t : ℝ ↦ C.transport (coordPath M hθ p) t 0) 0)
    (fun _ ↦ 0)
/-- Definitional unfolding of `vectorPotential`. -/
theorem vectorPotential_def (C : QuantumConnection M) (ℏ : ℝ) (p : Fin n)
    (θ : EuclideanSpace ℝ (Fin n)) :
    vectorPotential C ℏ p θ = @dite _ (θ ∈ M.domain) (Classical.propDecidable _)
      (fun hθ ↦ (Complex.I * ℏ) • deriv (fun t : ℝ ↦ C.transport (coordPath M hθ p) t 0) 0)
      (fun _ ↦ 0) := rfl
/-- Evaluation of `vectorPotential` at `θ ∈ M.domain`. -/
theorem vectorPotential_of_mem (C : QuantumConnection M) (ℏ : ℝ) (p : Fin n)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) : vectorPotential C ℏ p θ =
      (Complex.I * ℏ) • deriv (fun t : ℝ ↦ C.transport (coordPath M hθ p) t 0) 0 := by
  simp only [vectorPotential_def, hθ, ↓reduceDIte]

private theorem neg_I_div_mul_I_mul {ℏ : ℝ} (hℏ : ℏ ≠ 0) :
    -(Complex.I / (ℏ : ℂ)) * (Complex.I * (ℏ : ℂ)) = 1 := by
  field_simp [Complex.ofReal_ne_zero.mpr hℏ]; simp [Complex.I_sq]

/-- Differentiating reverse transport `u ↦ Π(γ)^t_u` at `t` yields `-D` via ring inversion. -/
theorem hasDerivAt_transport_second_of_first (C : QuantumConnection M) (γ : ParamPath M)
    {t : ℝ} (ht : t ∈ γ.dom) {D : H →L[ℂ] H} (h : HasDerivAt (fun u : ℝ ↦ C.transport γ u t) D t) :
    HasDerivAt (fun u : ℝ ↦ C.transport γ t u) (-D) t := by
  have hinv : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H) 1 1) (C.transport γ t t) := by
    rw [C.transport_self γ ht]; simpa using hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (H →L[ℂ] H)ˣ)
  have hval : (-ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H) 1 1) D = -D := by
    simp [ContinuousLinearMap.mulLeftRight_apply]
  refine (hval ▸ HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ ↦ C.transport γ u t)
      t hinv h).congr_of_eventuallyEq ?_
  filter_upwards [γ.isOpen_dom.mem_nhds ht] with u hu; exact (transport_ringInverse C γ hu ht).symm
/-- Derivative of forward coordinate parallel transport `t ↦ Π(γ_p^θ)^t_0` at `t = 0`. -/
theorem hasDerivAt_coordTransport_first (C : QuantumConnection M) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (p : Fin n) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ C.transport (coordPath M hθ p) t 0) 0) :
    HasDerivAt (fun t : ℝ ↦ C.transport (coordPath M hθ p) t 0)
      ((-(Complex.I / ℏ)) • vectorPotential C ℏ p θ) 0 := by
  have hs : (-(Complex.I / ℏ)) • vectorPotential C ℏ p θ =
      deriv (fun t : ℝ ↦ C.transport (coordPath M hθ p) t 0) 0 := by
    rw [vectorPotential_of_mem C ℏ p hθ, smul_smul, neg_I_div_mul_I_mul hℏ, one_smul]
  exact hs ▸ hdiff.hasDerivAt
/-- Equivalent formula for `vectorPotential` using reverse coordinate transport `Π(γ_p^θ)^0_t`. -/
theorem vectorPotential_eq_neg_deriv_second (C : QuantumConnection M) (ℏ : ℝ) (p : Fin n)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ C.transport (coordPath M hθ p) t 0) 0) :
    vectorPotential C ℏ p θ =
      -(Complex.I * ℏ) • deriv (fun t : ℝ ↦ C.transport (coordPath M hθ p) 0 t) 0 := by
  rw [vectorPotential_of_mem C ℏ p hθ, (hasDerivAt_transport_second_of_first C (coordPath M hθ p)
    (zero_mem_coordPath_dom M hθ p) hdiff.hasDerivAt).deriv, neg_smul, smul_neg, neg_neg]
/-- Derivative of reverse coordinate parallel transport `t ↦ Π(γ_p^θ)^0_t` at `t = 0`. -/
theorem hasDerivAt_coordTransport_second (C : QuantumConnection M) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (p : Fin n) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ C.transport (coordPath M hθ p) t 0) 0) :
    HasDerivAt (fun t : ℝ ↦ C.transport (coordPath M hθ p) 0 t)
      ((Complex.I / ℏ) • vectorPotential C ℏ p θ) 0 := by
  simpa only [neg_smul, neg_neg] using hasDerivAt_transport_second_of_first C (coordPath M hθ p)
    (zero_mem_coordPath_dom M hθ p) (hasDerivAt_coordTransport_first C hℏ p hθ hdiff)

/-- For a unitary quantum connection, the quantum vector potential `A_p(θ)` is self-adjoint. -/
theorem isSelfAdjoint_vectorPotential_of_isUnitary (C : QuantumConnection M)
    (hU : IsUnitaryConnection C) (ℏ : ℝ) (p : Fin n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain)
    (hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ C.transport (coordPath M hθ p) t 0) 0) :
    IsSelfAdjoint (vectorPotential C ℏ p θ) := by
  let γ := coordPath M hθ p
  have h0 : (0 : ℝ) ∈ γ.dom := zero_mem_coordPath_dom M hθ p
  have h2 := hasDerivAt_transport_second_of_first C γ h0 hdiff.hasDerivAt
  have hstar : HasDerivAt (fun t : ℝ ↦ C.transport γ 0 t)
      (star (deriv (fun t : ℝ ↦ C.transport γ t 0) 0)) 0 := by
    refine hdiff.hasDerivAt.star.congr_of_eventuallyEq ?_
    filter_upwards [γ.isOpen_dom.mem_nhds h0] with t ht
    rw [ContinuousLinearMap.star_eq_adjoint, hU γ ht h0]
  have hsc : star (Complex.I * (ℏ : ℂ)) = -(Complex.I * (ℏ : ℂ)) := by simp [mul_comm]
  rw [IsSelfAdjoint, vectorPotential_of_mem C ℏ p hθ, star_smul, hstar.unique h2, hsc,
    neg_smul, smul_neg, neg_neg]
/-- For a unitary connection, `(vectorPotential C ℏ p θ).adjoint = vectorPotential C ℏ p θ`. -/
theorem adjoint_vectorPotential_of_isUnitary (C : QuantumConnection M)
    (hU : IsUnitaryConnection C) (ℏ : ℝ) (p : Fin n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain)
    (hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ C.transport (coordPath M hθ p) t 0) 0) :
    (vectorPotential C ℏ p θ).adjoint = vectorPotential C ℏ p θ :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (isSelfAdjoint_vectorPotential_of_isUnitary C hU ℏ p hθ hdiff)

/-- Linearity assumption (A5) for the quantum vector potential along every smooth path. -/
def HasLinearVectorPotential (C : QuantumConnection M) (ℏ : ℝ) : Prop :=
  ∀ (γ : ParamPath M) ⦃t⦄, t ∈ γ.dom → HasDerivAt (fun u : ℝ ↦ C.transport γ u t)
    ((-(Complex.I / ℏ)) • ∑ p : Fin n, (deriv γ.toFun t p : ℂ) • vectorPotential C ℏ p (γ t)) t
/-- Definitional characterization of `HasLinearVectorPotential`. -/
theorem hasLinearVectorPotential_def (C : QuantumConnection M) (ℏ : ℝ) :
    HasLinearVectorPotential C ℏ ↔ ∀ (γ : ParamPath M) ⦃t⦄, t ∈ γ.dom →
      HasDerivAt (fun u : ℝ ↦ C.transport γ u t) ((-(Complex.I / ℏ)) •
        ∑ p : Fin n, (deriv γ.toFun t p : ℂ) • vectorPotential C ℏ p (γ t)) t := Iff.rfl
/-- Equation form of assumption (A5): `i ℏ d/du Π(γ)^u_t |_{u=t} = ∑_p γ̇^p A_p(γ t)`. -/
theorem mul_deriv_transport_first_of_A5 {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) (hℏ : ℏ ≠ 0) (γ : ParamPath M) {t : ℝ} (ht : t ∈ γ.dom) :
    (Complex.I * ℏ) • deriv (fun u : ℝ ↦ C.transport γ u t) t =
      ∑ p : Fin n, (deriv γ.toFun t p : ℂ) • vectorPotential C ℏ p (γ t) := by
  rw [(hA5 γ ht).deriv, smul_smul, mul_comm, neg_I_div_mul_I_mul hℏ, one_smul]
/-- Under (A5), reverse transport `u ↦ Π(γ)^t_u` has derivative `(i / ℏ) ∑_p γ̇^p A_p(γ t)`. -/
theorem hasDerivAt_transport_second_of_A5 {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) (γ : ParamPath M) {t : ℝ} (ht : t ∈ γ.dom) :
    HasDerivAt (fun u : ℝ ↦ C.transport γ t u)
      ((Complex.I / ℏ) • ∑ p : Fin n, (deriv γ.toFun t p : ℂ) • vectorPotential C ℏ p (γ t)) t := by
  simpa only [neg_smul, neg_neg] using hasDerivAt_transport_second_of_first C γ ht (hA5 γ ht)
/-- Under assumption (A5), `u ↦ M.waveVec (γ u)` satisfies the differential Schrödinger equation. -/
theorem hasDerivAt_waveVec_along_path {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) (γ : ParamPath M) {t : ℝ} (ht : t ∈ γ.dom) :
    HasDerivAt (fun u : ℝ ↦ M.waveVec (γ u))
      ((-(Complex.I / ℏ)) •
        (∑ p : Fin n, (deriv γ.toFun t p : ℂ) • vectorPotential C ℏ p (γ t)) (M.waveVec (γ t)))
      t := by
  have h0 := ((ContinuousLinearMap.apply ℂ H (M.waveVec (γ t))).restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivAt t (hA5 γ ht)
  change HasDerivAt (fun u : ℝ ↦ C.transport γ u t (M.waveVec (γ t))) (((-(Complex.I / ℏ)) •
    ∑ p : Fin n, (deriv γ.toFun t p : ℂ) • vectorPotential C ℏ p (γ t)) (M.waveVec (γ t))) t at h0
  rw [smul_apply] at h0; refine h0.congr_of_eventuallyEq ?_
  filter_upwards [γ.isOpen_dom.mem_nhds ht] with u hu; exact (C.transport_waveVec γ hu ht).symm
/-- Schrödinger equation along `γ`: `i ℏ d/du Ω_{γ u} |_{u=t} = (∑_p γ̇^p A_p(γ t)) Ω_{γ t}`. -/
theorem schrodinger_eq_along_path {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) (hℏ : ℏ ≠ 0) (γ : ParamPath M) {t : ℝ} (ht : t ∈ γ.dom) :
    (Complex.I * ℏ) • deriv (fun u : ℝ ↦ M.waveVec (γ u)) t =
      (∑ p : Fin n, (deriv γ.toFun t p : ℂ) • vectorPotential C ℏ p (γ t)) (M.waveVec (γ t)) := by
  rw [(hasDerivAt_waveVec_along_path hA5 γ ht).deriv, smul_smul, mul_comm,
    neg_I_div_mul_I_mul hℏ, one_smul]
end VectorPotential

/-! ### 3. Commutator and Operator-Valued Covariant Derivatives -/

section Commutator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator commutator `[A, B] = A * B - B * A`. -/
def commutator (A B : H →L[ℂ] H) : H →L[ℂ] H := A * B - B * A
/-- Definitional unfolding of `commutator`. -/
theorem commutator_def (A B : H →L[ℂ] H) : commutator A B = A * B - B * A := rfl
/-- Every operator commutes with itself. -/
@[simp] theorem commutator_self (A : H →L[ℂ] H) : commutator A A = 0 := sub_self _
/-- Antisymmetry of `commutator`. -/
theorem commutator_antisymm (A B : H →L[ℂ] H) : commutator A B = -commutator B A := by
  simp only [commutator_def, neg_sub]
/-- Left additivity of `commutator`. -/
theorem commutator_add_left (A₁ A₂ B : H →L[ℂ] H) :
    commutator (A₁ + A₂) B = commutator A₁ B + commutator A₂ B := by
  simp only [commutator_def, add_mul, mul_add]; abel
/-- Right additivity of `commutator`. -/
theorem commutator_add_right (A B₁ B₂ : H →L[ℂ] H) :
    commutator A (B₁ + B₂) = commutator A B₁ + commutator A B₂ := by
  simp only [commutator_def, add_mul, mul_add]; abel
/-- Left homogeneity of `commutator`. -/
theorem commutator_smul_left (c : ℂ) (A B : H →L[ℂ] H) :
    commutator (c • A) B = c • commutator A B := by
  simp only [commutator_def, smul_mul_assoc, mul_smul_comm, smul_sub]
/-- Right homogeneity of `commutator`. -/
theorem commutator_smul_right (c : ℂ) (A B : H →L[ℂ] H) :
    commutator A (c • B) = c • commutator A B := by
  simp only [commutator_def, smul_mul_assoc, mul_smul_comm, smul_sub]
/-- Jacobi identity in derivation form: `[A, [B, C]] - [B, [A, C]] = [[A, B], C]`. -/
theorem commutator_jacobi (A B C : H →L[ℂ] H) :
    commutator A (commutator B C) - commutator B (commutator A C) = commutator (commutator A B) C :=
  by simp only [commutator_def, mul_sub, sub_mul, mul_assoc]; abel
end Commutator

section CovariantDerivative
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ} {M : QuantumManifold H n}

/-- Coordinate covariant derivative `[∇_p X]_θ = ∂_p X(θ) + (i / ℏ) [A_p(θ), X(θ)]`. -/
noncomputable def covDerivCoord (C : QuantumConnection M) (ℏ : ℝ) (p : Fin n)
    (X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)) (θ : EuclideanSpace ℝ (Fin n)) : H →L[ℂ] H :=
  coordDeriv X p θ + (Complex.I / ℏ) • commutator (vectorPotential C ℏ p θ) (X θ)
/-- Definitional unfolding of `covDerivCoord`. -/
theorem covDerivCoord_def (C : QuantumConnection M) (ℏ : ℝ) (p : Fin n)
    (X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)) (θ : EuclideanSpace ℝ (Fin n)) :
    covDerivCoord C ℏ p X θ =
      coordDeriv X p θ + (Complex.I / ℏ) • commutator (vectorPotential C ℏ p θ) (X θ) := rfl
/-- Directional covariant derivative `[∇_v X]_θ = ∑_p v^p [∇_p X]_θ`. -/
noncomputable def covDerivDir (C : QuantumConnection M) (ℏ : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)) (θ : EuclideanSpace ℝ (Fin n)) : H →L[ℂ] H :=
  ∑ p : Fin n, (v p : ℂ) • covDerivCoord C ℏ p X θ
/-- Definitional unfolding of `covDerivDir`. -/
theorem covDerivDir_def (C : QuantumConnection M) (ℏ : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)) (θ : EuclideanSpace ℝ (Fin n)) :
    covDerivDir C ℏ v X θ = ∑ p : Fin n, (v p : ℂ) • covDerivCoord C ℏ p X θ := rfl
/-- Pullback-derivative justification: `d/du [Π(γ)^t_u X(γ u) Π(γ)^u_t] |_{u=t} = [∇_{γ̇(t)} X]`. -/
theorem hasDerivAt_pullback_eq_covDeriv {C : QuantumConnection M} {ℏ : ℝ}
    (hA5 : HasLinearVectorPotential C ℏ) {γ : ParamPath M} {t : ℝ} (ht : t ∈ γ.dom)
    {X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)}
    {X' : EuclideanSpace ℝ (Fin n) →L[ℝ] (H →L[ℂ] H)} (hX : HasFDerivAt X X' (γ t)) :
    HasDerivAt (fun u : ℝ ↦ C.transport γ t u * X (γ u) * C.transport γ u t)
      (covDerivDir C ℏ (deriv γ.toFun t) X (γ t)) t := by
  let A : H →L[ℂ] H := ∑ p : Fin n, (deriv γ.toFun t p : ℂ) • vectorPotential C ℏ p (γ t)
  have hprod := ((hasDerivAt_transport_second_of_A5 hA5 γ ht).fun_mul
    (hasDerivAt_comp_paramPath hX ht)).fun_mul (hA5 γ ht)
  have heq : (((Complex.I / ℏ) • A) * X (γ t) +
        C.transport γ t t * ∑ p : Fin n, deriv γ.toFun t p • coordDeriv X p (γ t)) *
      C.transport γ t t + C.transport γ t t * X (γ t) * ((-(Complex.I / ℏ)) • A) =
      covDerivDir C ℏ (deriv γ.toFun t) X (γ t) := by
    rw [C.transport_self γ ht, one_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
      neg_smul, add_right_comm, ← sub_eq_add_neg, add_comm]
    have hcomm : (Complex.I / ℏ) • (A * X (γ t)) - (Complex.I / ℏ) • (X (γ t) * A) =
        ∑ p : Fin n, (deriv γ.toFun t p : ℂ) •
          ((Complex.I / ℏ) • commutator (vectorPotential C ℏ p (γ t)) (X (γ t))) := by
      rw [← smul_sub, ← commutator_def]
      have hA : commutator A (X (γ t)) = ∑ p : Fin n, (deriv γ.toFun t p : ℂ) •
          commutator (vectorPotential C ℏ p (γ t)) (X (γ t)) := by
        simp only [A, commutator_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib,
          smul_mul_assoc, mul_smul_comm, smul_sub]
      rw [hA, Finset.smul_sum]; exact Finset.sum_congr rfl fun p _ ↦ smul_comm _ _ _
    rw [hcomm, covDerivDir_def]; simp only [covDerivCoord_def, smul_add, Finset.sum_add_distrib]
    exact congrArg (· + _) (Finset.sum_congr rfl fun p _ ↦
      (Complex.coe_smul (deriv γ.toFun t p) (coordDeriv X p (γ t))).symm)
  exact heq ▸ hprod
/-- Additivity of `covDerivDir` in the tangent direction. -/
theorem covDerivDir_add_dir (C : QuantumConnection M) (ℏ : ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) (X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H))
    (θ : EuclideanSpace ℝ (Fin n)) :
    covDerivDir C ℏ (v + w) X θ = covDerivDir C ℏ v X θ + covDerivDir C ℏ w X θ := by
  simp only [covDerivDir_def, PiLp.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
/-- Real homogeneity of `covDerivDir` in the tangent direction. -/
theorem covDerivDir_smul_dir (C : QuantumConnection M) (ℏ : ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H))
    (θ : EuclideanSpace ℝ (Fin n)) :
    covDerivDir C ℏ (c • v) X θ = c • covDerivDir C ℏ v X θ := by
  simp only [covDerivDir_def, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ (Complex.coe_smul c _).symm
/-- Directional covariant derivative bundled as an `ℝ`-linear map in the tangent direction. -/
noncomputable def covDerivDirLinearMap (C : QuantumConnection M) (ℏ : ℝ)
    (X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)) (θ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (H →L[ℂ] H) :=
  ⟨⟨fun v ↦ covDerivDir C ℏ v X θ, fun v w ↦ covDerivDir_add_dir C ℏ v w X θ⟩,
    fun c v ↦ covDerivDir_smul_dir C ℏ c v X θ⟩
/-- Additivity of `covDerivCoord` in the operator field `X`. -/
theorem covDerivCoord_add (C : QuantumConnection M) (ℏ : ℝ) (p : Fin n)
    {X Y : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)} {θ : EuclideanSpace ℝ (Fin n)}
    (hX : DifferentiableAt ℝ (fun t : ℝ ↦ X (θ + t • coordVec n p)) 0)
    (hY : DifferentiableAt ℝ (fun t : ℝ ↦ Y (θ + t • coordVec n p)) 0) :
    covDerivCoord C ℏ p (fun φ ↦ X φ + Y φ) θ =
      covDerivCoord C ℏ p X θ + covDerivCoord C ℏ p Y θ := by
  simp only [covDerivCoord_def, coordDeriv_add hX hY, commutator_add_right, smul_add]; abel
/-- Leibniz product rule for `covDerivCoord` applied to `φ ↦ f φ • X φ`. -/
theorem covDerivCoord_smul_fun (C : QuantumConnection M) (ℏ : ℝ) (p : Fin n)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} {X : EuclideanSpace ℝ (Fin n) → (H →L[ℂ] H)}
    {θ : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (fun t : ℝ ↦ f (θ + t • coordVec n p)) 0)
    (hX : DifferentiableAt ℝ (fun t : ℝ ↦ X (θ + t • coordVec n p)) 0) :
    covDerivCoord C ℏ p (fun φ ↦ f φ • X φ) θ =
      coordDeriv f p θ • X θ + f θ • covDerivCoord C ℏ p X θ := by
  simp only [covDerivCoord_def, coordDeriv_smul_field hf hX, commutator_smul_right, smul_add,
    add_assoc]; rw [smul_comm (Complex.I / (ℏ : ℂ)) (f θ)]
end CovariantDerivative

/-! ### 4. Connection Coefficients, Gram Matrix, and Quantum Metric Tensor -/

section MetricAndConnectionCoeff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ} {M : QuantumManifold H n}

/-- Lowered connection coefficients `Γ_{qp,r}(θ) = Re (∇_q A_p, A_r)_θ`. -/
noncomputable def connCoeffLower (C : QuantumConnection M) (ℏ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (q p r : Fin n) : ℝ :=
  (kuboMoriInner M θ (covDerivCoord C ℏ q (vectorPotential C ℏ p) θ) (vectorPotential C ℏ r θ)).re
/-- Definitional unfolding of `connCoeffLower`. -/
theorem connCoeffLower_def (C : QuantumConnection M) (ℏ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (q p r : Fin n) : connCoeffLower C ℏ θ q p r =
      (kuboMoriInner M θ (covDerivCoord C ℏ q (vectorPotential C ℏ p) θ)
        (vectorPotential C ℏ r θ)).re := rfl
/-- Real Kubo–Mori Gram matrix `G_{pq}(θ) = Re (A_p, A_q)_θ`. -/
noncomputable def gramMatrix (C : QuantumConnection M) (ℏ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p q ↦ (kuboMoriInner M θ (vectorPotential C ℏ p θ) (vectorPotential C ℏ q θ)).re
/-- Entrywise formula for `gramMatrix`. -/
@[simp] theorem gramMatrix_apply (C : QuantumConnection M) (ℏ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (p q : Fin n) : gramMatrix C ℏ θ p q =
      (kuboMoriInner M θ (vectorPotential C ℏ p θ) (vectorPotential C ℏ q θ)).re := rfl
/-- Quantum metric tensor `g_{pq}(θ) = Re [(A_p, A_q)_θ - (A_p, 1)_θ (1, A_q)_θ]`. -/
noncomputable def metricTensor (C : QuantumConnection M) (ℏ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p q ↦ (kuboMoriInner M θ (vectorPotential C ℏ p θ) (vectorPotential C ℏ q θ) -
    kuboMoriInner M θ (vectorPotential C ℏ p θ) 1 *
      kuboMoriInner M θ 1 (vectorPotential C ℏ q θ)).re
/-- Entrywise formula for `metricTensor`. -/
@[simp] theorem metricTensor_apply (C : QuantumConnection M) (ℏ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (p q : Fin n) : metricTensor C ℏ θ p q =
      (kuboMoriInner M θ (vectorPotential C ℏ p θ) (vectorPotential C ℏ q θ) -
        kuboMoriInner M θ (vectorPotential C ℏ p θ) 1 *
          kuboMoriInner M θ 1 (vectorPotential C ℏ q θ)).re := rfl
/-- Raised connection coefficients `Γ^r_{qp}(θ) = ∑_s (g(θ)⁻¹)_{rs} Γ_{qp,s}(θ)`. -/
noncomputable def connCoeffUpper (C : QuantumConnection M) (ℏ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (r q p : Fin n) : ℝ :=
  ∑ s : Fin n, (metricTensor C ℏ θ)⁻¹ r s * connCoeffLower C ℏ θ q p s
/-- Definitional unfolding of `connCoeffUpper`. -/
theorem connCoeffUpper_def (C : QuantumConnection M) (ℏ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (r q p : Fin n) : connCoeffUpper C ℏ θ r q p =
      ∑ s : Fin n, (metricTensor C ℏ θ)⁻¹ r s * connCoeffLower C ℏ θ q p s := rfl
/-- Gram-raised connection coefficients `Γ_G^r_{qp}(θ) = ∑_s (G(θ)⁻¹)_{rs} Γ_{qp,s}(θ)`. -/
noncomputable def connCoeffUpperGram (C : QuantumConnection M) (ℏ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (r q p : Fin n) : ℝ :=
  ∑ s : Fin n, (gramMatrix C ℏ θ)⁻¹ r s * connCoeffLower C ℏ θ q p s
/-- Definitional unfolding of `connCoeffUpperGram`. -/
theorem connCoeffUpperGram_def (C : QuantumConnection M) (ℏ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) (r q p : Fin n) : connCoeffUpperGram C ℏ θ r q p =
      ∑ s : Fin n, (gramMatrix C ℏ θ)⁻¹ r s * connCoeffLower C ℏ θ q p s := rfl

private theorem posSemidef_re_inner_matrix {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (v : Fin n → V) :
    (Matrix.of fun p q : Fin n ↦ (⟪v p, v q⟫_ℂ).re).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext p q; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    simpa only [Complex.conj_re] using congrArg Complex.re (inner_conj_symm (v p) (v q))
  · have hquad : star x ⬝ᵥ ((Matrix.of fun p q : Fin n ↦ (⟪v p, v q⟫_ℂ).re) *ᵥ x) =
        (⟪∑ p : Fin n, (x p : ℂ) • v p, ∑ q : Fin n, (x q : ℂ) • v q⟫_ℂ).re := by
      rw [sum_inner]; simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Complex.re_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← mul_assoc (x p : ℂ), ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
    rw [hquad]
    change 0 ≤ RCLike.re (⟪∑ p : Fin n, (x p : ℂ) • v p, ∑ q : Fin n, (x q : ℂ) • v q⟫_ℂ)
    rw [← norm_sq_eq_re_inner]; exact sq_nonneg _

/-- The real Kubo–Mori Gram matrix is positive semidefinite. -/
theorem posSemidef_gramMatrix (C : QuantumConnection M) (ℏ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    (gramMatrix C ℏ θ).PosSemidef := by
  have heq : gramMatrix C ℏ θ = Matrix.of fun p q ↦
      (⟪M.metricOp θ (vectorPotential C ℏ p θ (M.waveVec θ)),
        M.metricOp θ (vectorPotential C ℏ q θ (M.waveVec θ))⟫_ℂ).re := by
    ext p q; simp [gramMatrix_apply, kuboMoriInner_def]
  exact heq ▸ posSemidef_re_inner_matrix _
/-- The real Kubo–Mori Gram matrix is symmetric. -/
theorem isSymm_gramMatrix (C : QuantumConnection M) (ℏ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    (gramMatrix C ℏ θ).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posSemidef_gramMatrix C ℏ θ).isHermitian

private theorem kuboMoriInner_sub_left (θ : EuclideanSpace ℝ (Fin n)) (U V W : H →L[ℂ] H) :
    kuboMoriInner M θ (U - V) W = kuboMoriInner M θ U W - kuboMoriInner M θ V W := by
  rw [sub_eq_add_neg, kuboMoriInner_add_left, ← neg_one_smul ℂ V, kuboMoriInner_smul_left,
    map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
private theorem kuboMoriInner_sub_right (θ : EuclideanSpace ℝ (Fin n)) (U V W : H →L[ℂ] H) :
    kuboMoriInner M θ U (V - W) = kuboMoriInner M θ U V - kuboMoriInner M θ U W := by
  rw [sub_eq_add_neg, kuboMoriInner_add_right, ← neg_one_smul ℂ W, kuboMoriInner_smul_right,
    neg_one_mul, ← sub_eq_add_neg]
private theorem kuboMoriInner_sub_smul_one {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (X Y : H →L[ℂ] H) (a b : ℂ) : kuboMoriInner M θ (X - a • 1) (Y - b • 1) =
      kuboMoriInner M θ X Y - starRingEnd ℂ a * kuboMoriInner M θ 1 Y -
        b * kuboMoriInner M θ X 1 + starRingEnd ℂ a * b := by
  rw [kuboMoriInner_sub_left, kuboMoriInner_sub_right, kuboMoriInner_sub_right,
    kuboMoriInner_smul_left, kuboMoriInner_smul_right, kuboMoriInner_smul_left,
    kuboMoriInner_smul_right, kuboMoriInner_one_one M hθ]; ring

/-- On `M.domain`, the quantum metric tensor `metricTensor C ℏ θ` is positive semidefinite. -/
theorem posSemidef_metricTensor (C : QuantumConnection M) (ℏ : ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) : (metricTensor C ℏ θ).PosSemidef := by
  let v : Fin n → H := fun p ↦ M.metricOp θ ((vectorPotential C ℏ p θ -
    kuboMoriInner M θ 1 (vectorPotential C ℏ p θ) • (1 : H →L[ℂ] H)) (M.waveVec θ))
  have heq : metricTensor C ℏ θ = Matrix.of fun p q ↦ (⟪v p, v q⟫_ℂ).re := by
    ext p q; simp only [metricTensor_apply, Matrix.of_apply, v, ← kuboMoriInner_def]
    rw [kuboMoriInner_sub_smul_one hθ, kuboMoriInner_conj_symm]; ring_nf
  exact heq ▸ posSemidef_re_inner_matrix v
/-- On `M.domain`, every eigenvalue of `metricTensor C ℏ θ` is nonnegative. -/
theorem metricTensor_eigenvalues_nonneg (C : QuantumConnection M) (ℏ : ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i : Fin n) :
    0 ≤ (posSemidef_metricTensor C ℏ hθ).isHermitian.eigenvalues i :=
  (posSemidef_metricTensor C ℏ hθ).eigenvalues_nonneg i
/-- The difference `gramMatrix C ℏ θ - metricTensor C ℏ θ` is positive semidefinite. -/
theorem gramMatrix_sub_metricTensor_posSemidef (C : QuantumConnection M) (ℏ : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : (gramMatrix C ℏ θ - metricTensor C ℏ θ).PosSemidef := by
  let c : Fin n → ℂ := fun p ↦ kuboMoriInner M θ 1 (vectorPotential C ℏ p θ)
  have heq : gramMatrix C ℏ θ - metricTensor C ℏ θ = Matrix.of fun p q ↦ (⟪c p, c q⟫_ℂ).re := by
    ext p q; simp only [Matrix.sub_apply, gramMatrix_apply, metricTensor_apply, Matrix.of_apply, c,
      ← Complex.sub_re, sub_sub_cancel]
    rw [RCLike.inner_apply, mul_comm, kuboMoriInner_conj_symm]
  exact heq ▸ posSemidef_re_inner_matrix c
/-- The quantum metric tensor `metricTensor C ℏ θ` is symmetric. -/
theorem isSymm_metricTensor (C : QuantumConnection M) (ℏ : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    (metricTensor C ℏ θ).IsSymm := by
  have hs : metricTensor C ℏ θ = gramMatrix C ℏ θ - (gramMatrix C ℏ θ - metricTensor C ℏ θ) := by
    abel
  rw [hs]; exact (isSymm_gramMatrix C ℏ θ).sub
    (Matrix.isHermitian_iff_isSymm.mp (gramMatrix_sub_metricTensor_posSemidef C ℏ θ).isHermitian)
/-- Invertibility of `metricTensor C ℏ θ` on `M.domain` implies invertibility of `gramMatrix`. -/
theorem isUnit_det_gramMatrix_of_isUnit_det_metricTensor (C : QuantumConnection M) (ℏ : ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (hdet : IsUnit (metricTensor C ℏ θ).det) : IsUnit (gramMatrix C ℏ θ).det := by
  have hg := (posSemidef_metricTensor C ℏ hθ).posDef_iff_det_ne_zero.mpr hdet.ne_zero
  have hG := Matrix.PosDef.of_dotProduct_mulVec_pos
    (posSemidef_gramMatrix C ℏ θ).isHermitian fun x hx ↦ by
      have hs : gramMatrix C ℏ θ = metricTensor C ℏ θ + (gramMatrix C ℏ θ - metricTensor C ℏ θ) :=
        by abel
      rw [hs, Matrix.add_mulVec, dotProduct_add]
      exact add_pos_of_pos_of_nonneg (hg.dotProduct_mulVec_pos hx)
        ((gramMatrix_sub_metricTensor_posSemidef C ℏ θ).dotProduct_mulVec_nonneg x)
  exact isUnit_iff_ne_zero.mpr hG.det_pos.ne'
/-- When every `A_p(θ)` has zero expectation in `M.waveVec θ`, `metricTensor = gramMatrix`. -/
theorem metricTensor_eq_gramMatrix_of_zero_expectation (C : QuantumConnection M) (ℏ : ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (h0 : ∀ p : Fin n, ⟪vectorPotential C ℏ p θ (M.waveVec θ), M.waveVec θ⟫_ℂ = 0) :
    metricTensor C ℏ θ = gramMatrix C ℏ θ := by
  ext p q; simp [metricTensor_apply, gramMatrix_apply, kuboMoriInner_one_right M hθ, h0 p]
/-- Under vanishing expectations, `connCoeffUpper` coincides with `connCoeffUpperGram`. -/
theorem connCoeffUpper_eq_connCoeffUpperGram_of_zero_expectation (C : QuantumConnection M)
    (ℏ : ℝ) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (h0 : ∀ p : Fin n, ⟪vectorPotential C ℏ p θ (M.waveVec θ), M.waveVec θ⟫_ℂ = 0) :
    connCoeffUpper C ℏ θ = connCoeffUpperGram C ℏ θ := by
  ext r q p; rw [connCoeffUpper_def, connCoeffUpperGram_def,
    metricTensor_eq_gramMatrix_of_zero_expectation C ℏ hθ h0]
/-- For invertible `gramMatrix`, `∇_q A_p - ∑_r Γ_G^r_{qp} A_r` is `Re (·, ·)_θ`-orthogonal to
`A_s`. -/
theorem re_kuboMoriInner_covDeriv_sub_gram_eq_zero (C : QuantumConnection M) (ℏ : ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hdet : IsUnit (gramMatrix C ℏ θ).det) (q p s : Fin n) :
    (kuboMoriInner M θ (covDerivCoord C ℏ q (vectorPotential C ℏ p) θ -
        ∑ r : Fin n, (connCoeffUpperGram C ℏ θ r q p : ℂ) • vectorPotential C ℏ r θ)
      (vectorPotential C ℏ s θ)).re = 0 := by
  have hsumL : ∀ (t : Finset (Fin n)) (f : Fin n → (H →L[ℂ] H)) (Y : H →L[ℂ] H),
      kuboMoriInner M θ (∑ i ∈ t, f i) Y = ∑ i ∈ t, kuboMoriInner M θ (f i) Y := fun t f Y ↦ by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, kuboMoriInner_add_left, ih, Finset.sum_insert ha]
  rw [kuboMoriInner_sub_left, hsumL, Complex.sub_re, Complex.re_sum, ← connCoeffLower_def]
  have h1 : ∑ r : Fin n,
        (kuboMoriInner M θ ((connCoeffUpperGram C ℏ θ r q p : ℂ) • vectorPotential C ℏ r θ)
          (vectorPotential C ℏ s θ)).re =
      ∑ k : Fin n, (gramMatrix C ℏ θ * (gramMatrix C ℏ θ)⁻¹) s k * connCoeffLower C ℏ θ q p k := by
    have hstep : ∑ r : Fin n,
          (kuboMoriInner M θ ((connCoeffUpperGram C ℏ θ r q p : ℂ) • vectorPotential C ℏ r θ)
            (vectorPotential C ℏ s θ)).re = ∑ r : Fin n, ∑ k : Fin n,
          (gramMatrix C ℏ θ)⁻¹ r k * connCoeffLower C ℏ θ q p k * gramMatrix C ℏ θ s r :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [kuboMoriInner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, ← gramMatrix_apply,
          connCoeffUpperGram_def, ← (isSymm_gramMatrix C ℏ θ).apply r s, Finset.sum_mul]
    rw [hstep, Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [h1, Matrix.mul_nonsing_inv (gramMatrix C ℏ θ) hdet]; simp [Matrix.one_apply]
/-- Under vanishing expectations and invertible `metricTensor C ℏ θ`, `∇_q A_p - ∑_r Γ^r_{qp} A_r`
is orthogonal to every `A_s` for `Re (·, ·)_θ`. -/
theorem re_kuboMoriInner_covDeriv_sub_metric_eq_zero (C : QuantumConnection M) (ℏ : ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (h0 : ∀ r : Fin n, ⟪vectorPotential C ℏ r θ (M.waveVec θ), M.waveVec θ⟫_ℂ = 0)
    (hdet : IsUnit (metricTensor C ℏ θ).det) (q p s : Fin n) :
    (kuboMoriInner M θ (covDerivCoord C ℏ q (vectorPotential C ℏ p) θ -
        ∑ r : Fin n, (connCoeffUpper C ℏ θ r q p : ℂ) • vectorPotential C ℏ r θ)
      (vectorPotential C ℏ s θ)).re = 0 := by
  rw [connCoeffUpper_eq_connCoeffUpperGram_of_zero_expectation C ℏ hθ h0]
  have hdetG : IsUnit (gramMatrix C ℏ θ).det := by
    rwa [← metricTensor_eq_gramMatrix_of_zero_expectation C ℏ hθ h0]
  exact re_kuboMoriInner_covDeriv_sub_gram_eq_zero C ℏ hdetG q p s
end MetricAndConnectionCoeff

/-! ### 5. U(1) Gauge Transformations and Invariance of the Metric Tensor -/

section U1Gauge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ} {M : QuantumManifold H n}

/-- `U(1)` gauge transformation of parallel transport operators by a real phase field `φ`. -/
noncomputable def u1GaugeTransform (C : QuantumConnection M)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ParamPath M) (t s : ℝ) : H →L[ℂ] H :=
  Complex.exp (Complex.I * ((φ (γ t) : ℂ) - (φ (γ s) : ℂ))) • C.transport γ t s
/-- Definitional unfolding of `u1GaugeTransform`. -/
theorem u1GaugeTransform_def (C : QuantumConnection M)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ParamPath M) (t s : ℝ) : u1GaugeTransform C φ γ t s =
      Complex.exp (Complex.I * ((φ (γ t) : ℂ) - (φ (γ s) : ℂ))) • C.transport γ t s := rfl
/-- `U(1)` gauge-transformed quantum manifold with rotated wave vector `exp (i φ(θ)) • Ω_θ`. -/
noncomputable def u1GaugeManifold (M : QuantumManifold H n)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : QuantumManifold H n :=
  { domain := M.domain, isOpen_domain := M.isOpen_domain, convex_domain := M.convex_domain,
    algebra := M.algebra, waveVec := fun θ ↦ Complex.exp (Complex.I * (φ θ : ℂ)) • M.waveVec θ,
    metricOp := M.metricOp,
    norm_waveVec := fun θ hθ ↦ by
      rw [norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, M.norm_waveVec hθ]
    isStrictlyPositive_metricOp := fun _ hθ ↦ M.isStrictlyPositive_metricOp hθ
    metricOp_waveVec := fun θ hθ ↦ by rw [map_smul, M.metricOp_waveVec hθ]
    isCyclic_waveVec := fun θ hθ ↦ by
      have hcyc := M.isCyclic_waveVec hθ
      rw [VonNeumannAlgebra.isCyclicVector_iff_isSeparatingVector_commutant,
        VonNeumannAlgebra.isSeparatingVector_iff] at hcyc ⊢
      intro y hy hy0; rw [map_smul, smul_eq_zero] at hy0
      exact hcyc hy (hy0.resolve_left (Complex.exp_ne_zero _)) }
/-- View a smooth path on `u1GaugeManifold M φ` as a smooth path on `M`. -/
def u1GaugeToBasePath {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (γ : ParamPath (u1GaugeManifold M φ)) : ParamPath M :=
  ⟨γ.toFun, γ.dom, γ.isOpen_dom, γ.convex_dom, γ.nonempty_dom, γ.mapsTo, γ.contDiffOn⟩

private theorem exp_u1_cancel (a b : ℝ) :
    Complex.exp (Complex.I * ((a : ℂ) - (b : ℂ)) + Complex.I * ((b : ℂ) - (a : ℂ))) = 1 := by
  have h0 : Complex.I * ((a : ℂ) - (b : ℂ)) + Complex.I * ((b : ℂ) - (a : ℂ)) = 0 := by ring
  rw [h0, Complex.exp_zero]

/-- `U(1)` gauge-transformed quantum connection on `u1GaugeManifold M φ`. -/
noncomputable def u1GaugeConnection (C : QuantumConnection M)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : QuantumConnection (u1GaugeManifold M φ) where
  transport γ t s := u1GaugeTransform C φ (u1GaugeToBasePath γ) t s
  transport_self γ t ht := by
    rw [u1GaugeTransform_def, C.transport_self (u1GaugeToBasePath γ) ht]; simp
  transport_mul_symm γ t s ht hs := by
    rw [u1GaugeTransform_def, u1GaugeTransform_def, smul_mul_smul_comm, ← Complex.exp_add,
      exp_u1_cancel, one_smul, C.transport_mul_symm (u1GaugeToBasePath γ) ht hs]
  conj_mem_algebra γ t s ht hs X hX := by
    rw [u1GaugeTransform_def, u1GaugeTransform_def, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      smul_smul, ← Complex.exp_add, exp_u1_cancel, one_smul]
    exact C.conj_mem_algebra (u1GaugeToBasePath γ) ht hs hX
  transport_waveVec γ t s ht hs := by
    let γ' := u1GaugeToBasePath γ
    change u1GaugeTransform C φ γ' t s (Complex.exp (Complex.I * (φ (γ' s) : ℂ)) • M.waveVec (γ' s))
      = Complex.exp (Complex.I * (φ (γ' t) : ℂ)) • M.waveVec (γ' t)
    rw [u1GaugeTransform_def, smul_apply, map_smul, smul_smul, ← Complex.exp_add,
      C.transport_waveVec γ' ht hs]; congr 2; ring
  adjoint_transport_waveVec γ t s ht hs := by
    let γ' := u1GaugeToBasePath γ
    change (u1GaugeTransform C φ γ' s t).adjoint
        (Complex.exp (Complex.I * (φ (γ' s) : ℂ)) • M.waveVec (γ' s)) =
      Complex.exp (Complex.I * (φ (γ' t) : ℂ)) • M.waveVec (γ' t)
    rw [u1GaugeTransform_def, ← ContinuousLinearMap.star_eq_adjoint, star_smul,
      ContinuousLinearMap.star_eq_adjoint, smul_apply, map_smul, smul_smul, RCLike.star_def,
      ← Complex.exp_conj, C.adjoint_transport_waveVec γ' ht hs, ← Complex.exp_add]
    congr 2; simp only [map_mul, Complex.conj_I, map_sub, Complex.conj_ofReal]; ring
/-- Evaluation of `(u1GaugeConnection C φ).transport`. -/
@[simp] theorem u1GaugeConnection_transport (C : QuantumConnection M)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ParamPath (u1GaugeManifold M φ)) (t s : ℝ) :
    (u1GaugeConnection C φ).transport γ t s = u1GaugeTransform C φ (u1GaugeToBasePath γ) t s := rfl
/-- The Kubo–Mori inner product is invariant under `U(1)` phase rotation of the wave vector. -/
theorem kuboMoriInner_u1GaugeManifold (M : QuantumManifold H n)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) (X Y : H →L[ℂ] H) :
    kuboMoriInner (u1GaugeManifold M φ) θ X Y = kuboMoriInner M θ X Y := by
  change ⟪M.metricOp θ (X (Complex.exp (Complex.I * (φ θ : ℂ)) • M.waveVec θ)),
      M.metricOp θ (Y (Complex.exp (Complex.I * (φ θ : ℂ)) • M.waveVec θ))⟫_ℂ =
    kuboMoriInner M θ X Y
  rw [map_smul, map_smul, map_smul, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, ← Complex.exp_conj, ← Complex.exp_add]
  have h0 : starRingEnd ℂ (Complex.I * (φ θ : ℂ)) + Complex.I * (φ θ : ℂ) = 0 := by
    simp [Complex.conj_I]
  rw [h0, Complex.exp_zero, one_mul, kuboMoriInner_def]
/-- Differentiating `U(1)` gauge-transformed coordinate transport yields `A_p - ℏ (∂_p φ) • 1`. -/
theorem deriv_u1GaugeTransform (C : QuantumConnection M) (ℏ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (p : Fin n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain)
    (hC : DifferentiableAt ℝ (fun t : ℝ ↦ C.transport (coordPath M hθ p) t 0) 0)
    (hφ : DifferentiableAt ℝ (fun t : ℝ ↦ φ (θ + t • coordVec n p)) 0) :
    (Complex.I * ℏ) • deriv (fun t : ℝ ↦
        Complex.exp (Complex.I * ((φ (θ + t • coordVec n p) : ℂ) - (φ θ : ℂ))) •
          C.transport (coordPath M hθ p) t 0) 0 =
      vectorPotential C ℏ p θ - ((ℏ * coordDeriv φ p θ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have hφc : HasDerivAt (fun t : ℝ ↦ (φ (θ + t • coordVec n p) : ℂ))
      ((coordDeriv φ p θ : ℝ) : ℂ) 0 := hφ.hasDerivAt.ofReal_comp
  have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * ((φ (θ + t • coordVec n p) : ℂ) - (φ θ : ℂ)))
      (Complex.I * ((coordDeriv φ p θ : ℝ) : ℂ)) 0 := by
    simpa only [sub_zero] using
      (hφc.fun_sub (hasDerivAt_const (0 : ℝ) (φ θ : ℂ))).const_mul Complex.I
  have hexp : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((φ (θ + t • coordVec n p) : ℂ) - (φ θ : ℂ))))
      (Complex.I * ((coordDeriv φ p θ : ℝ) : ℂ)) 0 := by
    simpa only [zero_smul, add_zero, sub_self, mul_zero, Complex.exp_zero, one_mul] using harg.cexp
  rw [(hexp.fun_smul hC.hasDerivAt).deriv,
    C.transport_self (coordPath M hθ p) (zero_mem_coordPath_dom M hθ p)]
  simp only [zero_smul, add_zero, sub_self, mul_zero, Complex.exp_zero, one_smul, smul_add,
    smul_smul, ← vectorPotential_of_mem C ℏ p hθ]
  have hcoeff : (Complex.I * (ℏ : ℂ)) * (Complex.I * ((coordDeriv φ p θ : ℝ) : ℂ)) =
      -(((ℏ * coordDeriv φ p θ : ℝ) : ℂ)) := by
    rw [Complex.ofReal_mul, ← mul_assoc, mul_right_comm Complex.I (ℏ : ℂ), Complex.I_mul_I,
      neg_one_mul, neg_mul]
  rw [hcoeff, neg_smul, ← sub_eq_add_neg]
/-- Under a `U(1)` gauge transformation by `φ`, `vectorPotential` shifts by `-ℏ (∂_p φ(θ)) • 1`. -/
theorem vectorPotential_u1GaugeConnection (C : QuantumConnection M) (ℏ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (p : Fin n) {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain)
    (hC : DifferentiableAt ℝ (fun t : ℝ ↦ C.transport (coordPath M hθ p) t 0) 0)
    (hφ : DifferentiableAt ℝ (fun t : ℝ ↦ φ (θ + t • coordVec n p)) 0) :
    vectorPotential (u1GaugeConnection C φ) ℏ p θ =
      vectorPotential C ℏ p θ - ((ℏ * coordDeriv φ p θ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have hθ' : θ ∈ (u1GaugeManifold M φ).domain := hθ
  have hpath : u1GaugeToBasePath (coordPath (u1GaugeManifold M φ) hθ' p) = coordPath M hθ p := rfl
  rw [vectorPotential_of_mem (u1GaugeConnection C φ) ℏ p hθ']
  simp_rw [u1GaugeConnection_transport, hpath]
  simpa only [u1GaugeTransform_def, coordPath_apply, zero_smul, add_zero] using
    deriv_u1GaugeTransform C ℏ φ p hθ hC hφ
/-- Invariance of quantum metric tensor entries under real scalar shifts `A_p ↦ A_p - c_p • 1`. -/
theorem metricTensor_shift_scalar_invariance {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (A : Fin n → (H →L[ℂ] H)) (c : Fin n → ℝ) (p q : Fin n) :
    (kuboMoriInner M θ (A p - (c p : ℂ) • 1) (A q - (c q : ℂ) • 1) -
      kuboMoriInner M θ (A p - (c p : ℂ) • 1) 1 * kuboMoriInner M θ 1 (A q - (c q : ℂ) • 1)).re =
    (kuboMoriInner M θ (A p) (A q) -
      kuboMoriInner M θ (A p) 1 * kuboMoriInner M θ 1 (A q)).re := by
  congr 1; rw [kuboMoriInner_sub_smul_one hθ, kuboMoriInner_sub_left, kuboMoriInner_sub_right,
    kuboMoriInner_smul_left, kuboMoriInner_smul_right, kuboMoriInner_one_one M hθ,
    Complex.conj_ofReal]; ring
/-- The quantum metric tensor is invariant under `U(1)` gauge transformations. -/
theorem metricTensor_u1GaugeConnection (C : QuantumConnection M) (ℏ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (hC : ∀ p : Fin n, DifferentiableAt ℝ (fun t : ℝ ↦ C.transport (coordPath M hθ p) t 0) 0)
    (hφ : ∀ p : Fin n, DifferentiableAt ℝ (fun t : ℝ ↦ φ (θ + t • coordVec n p)) 0) :
    metricTensor (u1GaugeConnection C φ) ℏ θ = metricTensor C ℏ θ := by
  ext p q; simp only [metricTensor_apply, kuboMoriInner_u1GaugeManifold,
    vectorPotential_u1GaugeConnection C ℏ φ _ hθ (hC _) (hφ _)]
  exact metricTensor_shift_scalar_invariance hθ (fun r ↦ vectorPotential C ℏ r θ)
    (fun r ↦ ℏ * coordDeriv φ r θ) p q
end U1Gauge

end Papers.arxiv_2401_17908
