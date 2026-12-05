module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Hou, Zhanpeng Cui, "Quasi-triangular,
   triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation",
   arXiv:2412.20028, https://arxiv.org/abs/2412.20028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_20028/README.md.
-/

public import Papers.arxiv_2412_20028.Coboundary
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Relative Rota-Baxter Operators and the Anti-Leibniz Yang-Baxter Equation

This module formalizes Subsection 3.2 of Bo Hou and Zhanpeng Cui, *Quasi-triangular, triangular,
factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation* (`arXiv:2412.20028`),
under standard Lean axioms: relative Rota-Baxter operators and Rota-Baxter operators of weight
$0$, the operator map $r^\sharp : A^* \to A$ and nondegenerate tensors, operator characterizations
of aLYBE solutions and quasi-triangular/invariant tensors, invariant skew-symmetric bilinear forms
inducing $r_{\mathfrak{B}}$, bilinear cocycle characterizations of symmetric nondegenerate aLYBE
solutions, and the construction of triangular anti-Leibniz bialgebras on $A \ltimes M^*$ from
relative Rota-Baxter operators.

## Main declarations

- `IsRelativeRotaBaxter`, `IsRotaBaxter`, `rSharp`, `rSharp_comm`, `IsNondegenerateTensor`.
- `tau23`, `isALYBESolution_iff_rSharp_comm`,
  `isALYBESolution_iff_isRelativeRotaBaxter_of_symmetric`.
- `formEquiv`, `rForm`, `rSharp_rForm`, `isSkewSymmetricAndInvariant_form_iff_rForm`, `rotaOp`,
  `isRelativeRotaBaxter_rSharp_iff_isRotaBaxter`, `isALYBESolution_iff_isRotaBaxter_of_symmetric`.
- `isInvariantTensor_iff_rSharp`, `isInvariantTensor_sub_comm_iff`,
  `isALYBESolution_iff_rSharp_of_sub_comm_invariant`, `isALYBESolution_iff_rSharp`,
  `isALYBESolution_iff_rotaOp`, `cor_3_18_printed_eq_counterexample`.
- `bilinOfNondegenerateSymmetricTensor`, `isALYBESolution_iff_bilin_cocycle`.
- `semiDirectInl`, `semiDirectInr`, `relativeRotaTensor`, `isSymmetricTensor_relativeRotaTensor`,
  `isALYBESolution_relativeRotaTensor_iff`,
  `isTriangular_relativeRotaTensor_of_isRelativeRotaBaxter`,
  `isAntiLeibnizBialgebra_semiDirect_of_isRelativeRotaBaxter`.

## Source correspondence

- `\label{def:ooper}`, `\label{cor:r-map1}` (`antLeib.tex`,
  lines 1286–1371): `IsRelativeRotaBaxter`, `IsRotaBaxter`, `rSharp`, `IsNondegenerateTensor`,
  `isALYBESolution_iff_rSharp_comm`, `isALYBESolution_iff_isRelativeRotaBaxter_of_symmetric`.
- `\label{lem:inv-inv}`, `\label{cor:yberb1}` (`antLeib.tex`,
  lines 1373–1423): `formEquiv`, `rForm`, `isSkewSymmetricAndInvariant_form_iff_rForm`,
  `rotaOp`, `isRelativeRotaBaxter_rSharp_iff_isRotaBaxter`,
  `isALYBESolution_iff_isRotaBaxter_of_symmetric`.
- `\label{pro:inv-sol1}`, `\label{pro:ybe}` (`antLeib.tex`,
  lines 1425–1538): `isInvariantTensor_iff_rSharp`, `isInvariantTensor_sub_comm_iff`,
  `isALYBESolution_iff_rSharp_of_sub_comm_invariant`, `isALYBESolution_iff_rSharp`,
  `isALYBESolution_iff_rotaOp`, `bilinOfNondegenerateSymmetricTensor`,
  `isALYBESolution_iff_bilin_cocycle`.
- `\label{pro:O-cons}`, `\label{cor:bia-semi-dir}` (`antLeib.tex`, lines 1542–1606):
  `semiDirectInl`, `semiDirectInr`, `relativeRotaTensor`, `isALYBESolution_relativeRotaTensor_iff`,
  `isTriangular_relativeRotaTensor_of_isRelativeRotaBaxter`,
  `isAntiLeibnizBialgebra_semiDirect_of_isRelativeRotaBaxter`.

## Formalization Notes

- In `\label{cor:inv-solu}` (`arXiv:2412.20028`, `antLeib.tex`, lines 1462–1472 and 1482–1487),
  the printed equivalence writes $R_r(a_1) R_r(a_1) = R_r(R_r(a_1) a_2 + a_1 R_r(a_2) -
  a_1 R_r(a_2) + a_1 \tau(r)^\sharp(\varphi(a_2)))$, misprinting the LHS as $R_r(a_1) R_r(a_1)$
  instead of $R_r(a_1) R_r(a_2)$ and swapping the order of factors in the last two terms on the
  RHS relative to $R_r(R_r(a_1) a_2 + a_1 R_r(a_2) - R_r(a_1) a_2 + \tau(r)^\sharp(\varphi(a_1))
  a_2) = R_r(a_1 R_r(a_2) + \tau(r)^\sharp(\varphi(a_1)) a_2)$ (note also that the hypothesis
  that $r$ is invariant is stronger than the $r - \tau(r)$ invariance of `\label{pro:inv-sol1}`,
  and the repaired equivalence `isALYBESolution_iff_rotaOp` holds for every $r \in A \otimes A$).
  The printed formula is refuted by `cor_3_18_printed_eq_counterexample`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2412_20028

/-! ### Tensor duality helpers -/

section TensorDualHelpers
variable {R U V : Type*} [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

private theorem dual_evalLeft_eq (ξ : Module.Dual R U) (η : Module.Dual R V) (t : U ⊗[R] V) :
    η (evalLeft ξ t) = dualPair2 ξ η t :=
  TensorProduct.inductionOn t (fun _ _ ↦ by simp) fun _ _ hx hy ↦ by simp only [map_add, hx, hy]

private theorem dual_evalRight_eq' (ξ : Module.Dual R U) (η : Module.Dual R V) (t : U ⊗[R] V) :
    ξ (evalRight η t) = dualPair2 ξ η t :=
  TensorProduct.inductionOn t (fun _ _ ↦ by simp [mul_comm]) fun _ _ hx hy ↦ by
    simp only [map_add, hx, hy]

end TensorDualHelpers

section TensorDualFieldHelpers
variable {k U V : Type*} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

private theorem eq_zero_of_dualPair2_zero' {t : U ⊗[k] V}
    (h : ∀ (ξ : Module.Dual k U) (η : Module.Dual k V), dualPair2 ξ η t = 0) : t = 0 := by
  have heval : ∀ η : Module.Dual k V, evalRight η t = 0 := fun η ↦
    (Module.forall_dual_apply_eq_zero_iff k _).mp fun ξ ↦ by
      rw [dual_evalRight_eq']; exact h ξ η
  classical
  let b := Module.Basis.ofVectorSpace k V
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective ?_
  ext i
  have hci : ((TensorProduct.rid k U).toLinearMap ∘ₗ (b.coord i).lTensor U) t = 0 :=
    heval (b.coord i)
  simpa [TensorProduct.equivFinsuppOfBasisRight_apply] using hci

private theorem eq_zero_of_dualPair3_zero' {t : (V ⊗[k] V) ⊗[k] V}
    (h : ∀ ξ₁ ξ₂ ξ₃ : Module.Dual k V, dualPair3 ξ₁ ξ₂ ξ₃ t = 0) : t = 0 := by
  have heval : ∀ ξ₃ : Module.Dual k V, evalRight ξ₃ t = 0 := fun ξ₃ ↦
    eq_zero_of_dualPair2_zero' fun ξ₁ ξ₂ ↦ h ξ₁ ξ₂ ξ₃
  classical
  let b := Module.Basis.ofVectorSpace k V
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective ?_
  ext i
  have hci : ((TensorProduct.rid k (V ⊗[k] V)).toLinearMap ∘ₗ (b.coord i).lTensor (V ⊗[k] V)) t =
      0 := heval (b.coord i)
  simpa [TensorProduct.equivFinsuppOfBasisRight_apply] using hci

private theorem sum_basis_coord_mul' {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) (v : V)
    (ξ : Module.Dual k V) :
    ∑ i : ι, b.coord i v * ξ (b i) = ξ v := by
  conv_rhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]

private theorem sum_basis_dual_mul' {ι : Type*} [Fintype ι] (b : Module.Basis ι k V)
    (ξ : Module.Dual k V) (F : Module.Dual k (Module.Dual k V)) :
    ∑ i : ι, ξ (b i) * F (b.coord i) = F ξ := by
  classical
  have hξ : ξ = ∑ i : ι, ξ (b i) • b.coord i :=
    b.ext fun j ↦ by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
        b.repr_self, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_rhs => rw [hξ]
  simp only [map_sum, map_smul, smul_eq_mul]

end TensorDualFieldHelpers

/-! ### Relative Rota-Baxter operators and the sharp map $r^\sharp$ -/

section RotaBaxterDefs
variable {R A M : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A] [AddCommGroup M]
  [Module R M]

/-- Predicate that a linear map $P : M \to_R A$ is a relative Rota-Baxter operator of $A$
associated to $(M, \mathfrak{l}, \mathfrak{r})$:
$P(m_1) P(m_2) = P(\mathfrak{l}(P(m_1))(m_2) + \mathfrak{r}(P(m_2))(m_1))$. -/
def IsRelativeRotaBaxter (l r : A →ₗ[R] Module.End R M) (P : M →ₗ[R] A) : Prop :=
  ∀ m₁ m₂ : M, P m₁ * P m₂ = P (l (P m₁) m₂ + r (P m₂) m₁)

/-- Equational characterization of `IsRelativeRotaBaxter`. -/
@[simp, grind =] theorem isRelativeRotaBaxter_iff (l r : A →ₗ[R] Module.End R M)
    (P : M →ₗ[R] A) :
    IsRelativeRotaBaxter l r P ↔
      ∀ m₁ m₂ : M, P m₁ * P m₂ = P (l (P m₁) m₂ + r (P m₂) m₁) := Iff.rfl

/-- Predicate that $P : A \to_R A$ is a Rota-Baxter operator of weight $0$ on $A$:
$P(a_1) P(a_2) = P(P(a_1) a_2 + a_1 P(a_2))$. -/
def IsRotaBaxter [IsScalarTower R A A] [SMulCommClass R A A] (P : A →ₗ[R] A) : Prop :=
  IsRelativeRotaBaxter (leftMul R A) (rightMul R A) P

/-- Equational characterization of `IsRotaBaxter`. -/
@[simp, grind =] theorem isRotaBaxter_iff [IsScalarTower R A A] [SMulCommClass R A A]
    (P : A →ₗ[R] A) :
    IsRotaBaxter P ↔ ∀ a₁ a₂ : A, P a₁ * P a₂ = P (P a₁ * a₂ + a₁ * P a₂) := Iff.rfl

end RotaBaxterDefs

section RSharp
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Operator $r^\sharp : V^* \to_R V$ induced by a $2$-tensor $r \in V \otimes_R V$, satisfying
$\langle \xi_1 \otimes \xi_2, r \rangle = \langle \xi_2, r^\sharp(\xi_1) \rangle$. -/
def rSharp (r : V ⊗[R] V) : Module.Dual R V →ₗ[R] V where
  toFun ξ := evalLeft ξ r
  map_add' ξ₁ ξ₂ := TensorProduct.inductionOn r
    (fun x y ↦ by simp only [evalLeft_tmul, LinearMap.add_apply, add_smul])
    fun u v hu hv ↦ by simp only [map_add] at hu hv ⊢; rw [hu, hv]; abel
  map_smul' c ξ := TensorProduct.inductionOn r
    (fun x y ↦ by simp only [evalLeft_tmul, LinearMap.smul_apply, smul_eq_mul, mul_smul,
      RingHom.id_apply])
    fun u v hu hv ↦ by simp only [map_add, RingHom.id_apply, smul_add] at hu hv ⊢; rw [hu, hv]

/-- Evaluation of `rSharp` equals `evalLeft`. -/
theorem rSharp_apply (r : V ⊗[R] V) (ξ : Module.Dual R V) : rSharp r ξ = evalLeft ξ r := rfl

/-- Evaluation of `rSharp` on a pure tensor $x \otimes y$. -/
@[simp, grind =] theorem rSharp_tmul (x y : V) (ξ : Module.Dual R V) :
    rSharp (x ⊗ₜ[R] y) ξ = ξ x • y := by simp [rSharp]

/-- Pairing identity $\langle \xi_2, r^\sharp(\xi_1) \rangle = \langle \xi_1 \otimes \xi_2,
r \rangle$. -/
theorem dual_rSharp_eq (r : V ⊗[R] V) (ξ₁ ξ₂ : Module.Dual R V) :
    ξ₂ (rSharp r ξ₁) = dualPair2 ξ₁ ξ₂ r :=
  dual_evalLeft_eq ξ₁ ξ₂ r

/-- Additivity of `rSharp` in the tensor argument. -/
theorem rSharp_add (r₁ r₂ : V ⊗[R] V) : rSharp (r₁ + r₂) = rSharp r₁ + rSharp r₂ :=
  LinearMap.ext fun _ ↦ by simp only [rSharp_apply, map_add, LinearMap.add_apply]

/-- Subtraction of `rSharp` in the tensor argument. -/
theorem rSharp_sub (r₁ r₂ : V ⊗[R] V) : rSharp (r₁ - r₂) = rSharp r₁ - rSharp r₂ :=
  LinearMap.ext fun _ ↦ by simp only [rSharp_apply, map_sub, LinearMap.sub_apply]

/-- Negation of `rSharp` in the tensor argument. -/
theorem rSharp_neg (r : V ⊗[R] V) : rSharp (-r) = -rSharp r :=
  LinearMap.ext fun _ ↦ by simp only [rSharp_apply, map_neg, LinearMap.neg_apply]

/-- Scalar multiplication of `rSharp` in the tensor argument. -/
theorem rSharp_smul (c : R) (r : V ⊗[R] V) : rSharp (c • r) = c • rSharp r :=
  LinearMap.ext fun _ ↦ by simp only [rSharp_apply, map_smul, LinearMap.smul_apply]

/-- Evaluation of `rSharp (τ r)` equals `evalRight`. -/
@[simp] theorem rSharp_comm (r : V ⊗[R] V) (ξ : Module.Dual R V) :
    rSharp (TensorProduct.comm R V V r) ξ = evalRight ξ r :=
  TensorProduct.inductionOn r (fun _ _ ↦ by simp) fun u v hu hv ↦ by
    rw [map_add, rSharp_add, LinearMap.add_apply, hu, hv, map_add]

private theorem rSharp_sum {ι : Type*} (s : Finset ι) (f : ι → V ⊗[R] V)
    (ξ : Module.Dual R V) :
    rSharp (∑ i ∈ s, f i) ξ = ∑ i ∈ s, rSharp (f i) ξ := by
  classical
  refine Finset.induction_on s (by simp [rSharp]) fun i t hi ih ↦ ?_
  rw [Finset.sum_insert hi, rSharp_add, LinearMap.add_apply, ih, Finset.sum_insert hi]

/-- Nondegeneracy of a $2$-tensor $r \in V \otimes_R V$: $r^\sharp : V^* \to V$ is bijective. -/
def IsNondegenerateTensor (r : V ⊗[R] V) : Prop := Function.Bijective (rSharp r)

/-- Equational characterization of `IsNondegenerateTensor`. -/
@[simp, grind =] theorem isNondegenerateTensor_iff (r : V ⊗[R] V) :
    IsNondegenerateTensor r ↔ Function.Bijective (rSharp r) := Iff.rfl

/-- Second-third tensor slot transposition
$\mathrm{id} \otimes \tau : (V \otimes_R V) \otimes_R V \simeq_R (V \otimes_R V) \otimes_R V$. -/
def tau23 : (V ⊗[R] V) ⊗[R] V ≃ₗ[R] (V ⊗[R] V) ⊗[R] V :=
  (TensorProduct.assoc R V V V).trans
    (((TensorProduct.comm R V V).lTensor V).trans (TensorProduct.assoc R V V V).symm)

/-- Evaluation of `tau23` on pure $3$-tensors. -/
@[simp, grind =] theorem tau23_tmul (v₁ v₂ v₃ : V) :
    tau23 ((v₁ ⊗ₜ[R] v₂) ⊗ₜ[R] v₃) = (v₁ ⊗ₜ[R] v₃) ⊗ₜ[R] v₂ := by
  simp [tau23]

end RSharp

/-! ### Operator characterizations of the aLYBE and relative Rota-Baxter operators -/

section OperatorCharacterization
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private def rMapOpBil (ξ₁ ξ₂ ξ₃ : Module.Dual R A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun r₁ r₂ ↦
      ξ₃ (rSharp (TensorProduct.comm R A A r₁) ξ₁ * rSharp (TensorProduct.comm R A A r₂) ξ₂ -
        rSharp (TensorProduct.comm R A A r₂) (coregLeft R A (rSharp r₁ ξ₁) ξ₂) -
        rSharp (TensorProduct.comm R A A r₁)
          (coregRight R A (rSharp (TensorProduct.comm R A A r₂) ξ₂) ξ₁)))
    (fun r₁ r₂ u ↦ by
      simp only [map_add, rSharp_add, LinearMap.add_apply, add_mul, map_sub]
      ring)
    (fun c r₁ u ↦ by
      simp only [map_smul, rSharp_smul, LinearMap.smul_apply, smul_mul_assoc, smul_eq_mul,
        map_sub]
      ring)
    (fun r₁ u₁ u₂ ↦ by
      simp only [map_add, rSharp_add, LinearMap.add_apply, mul_add, map_sub]
      ring)
    (fun c r₁ u ↦ by
      simp only [map_smul, rSharp_smul, LinearMap.smul_apply, mul_smul_comm, smul_eq_mul,
        map_sub]
      ring)

private def rMapTensorBil (ξ₁ ξ₂ ξ₃ : Module.Dual R A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun r₁ r₂ ↦
      dualPair3 ξ₁ ξ₂ ξ₃ (tau23 ((TensorProduct.comm R A A).rTensor A (alybeBil r₁ r₂))))
    (fun r₁ r₂ u ↦ by simp only [map_add, LinearMap.add_apply])
    (fun c r₁ u ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun r₁ u₁ u₂ ↦ by simp only [map_add])
    (fun c r₁ u ↦ by simp only [map_smul, smul_eq_mul])

private theorem rMapOpBil_tmul_diag (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (x y : A) :
    rMapOpBil ξ₁ ξ₂ ξ₃ (x ⊗ₜ[R] y) (x ⊗ₜ[R] y) =
      rMapTensorBil ξ₁ ξ₂ ξ₃ (x ⊗ₜ[R] y) (x ⊗ₜ[R] y) := by
  simp only [rMapOpBil, rMapTensorBil, LinearMap.mk₂_apply, TensorProduct.comm_tmul, rSharp_tmul,
    alybeBil_tmul, map_sub, map_add, LinearEquiv.rTensor_tmul, tau23_tmul, dualPair3_tmul,
    smul_mul_assoc, mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul, coregLeft_apply,
    coregRight_apply]
  ring

private theorem rMapOpBil_tmul_symm (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (x₁ y₁ x₂ y₂ : A) :
    rMapOpBil ξ₁ ξ₂ ξ₃ (x₁ ⊗ₜ[R] y₁) (x₂ ⊗ₜ[R] y₂) +
        rMapOpBil ξ₁ ξ₂ ξ₃ (x₂ ⊗ₜ[R] y₂) (x₁ ⊗ₜ[R] y₁) =
      rMapTensorBil ξ₁ ξ₂ ξ₃ (x₁ ⊗ₜ[R] y₁) (x₂ ⊗ₜ[R] y₂) +
        rMapTensorBil ξ₁ ξ₂ ξ₃ (x₂ ⊗ₜ[R] y₂) (x₁ ⊗ₜ[R] y₁) := by
  simp only [rMapOpBil, rMapTensorBil, LinearMap.mk₂_apply, TensorProduct.comm_tmul, rSharp_tmul,
    alybeBil_tmul, map_sub, map_add, LinearEquiv.rTensor_tmul, tau23_tmul, dualPair3_tmul,
    smul_mul_assoc, mul_smul_comm, map_smul, LinearMap.smul_apply, smul_eq_mul, coregLeft_apply,
    coregRight_apply]
  ring

private theorem rMapBil_symm (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (r₁ r₂ : A ⊗[R] A) :
    rMapOpBil ξ₁ ξ₂ ξ₃ r₁ r₂ + rMapOpBil ξ₁ ξ₂ ξ₃ r₂ r₁ =
      rMapTensorBil ξ₁ ξ₂ ξ₃ r₁ r₂ + rMapTensorBil ξ₁ ξ₂ ξ₃ r₂ r₁ := by
  refine TensorProduct.inductionOn r₁ (fun x₁ y₁ ↦ ?_) fun u₁ u₂ h₁ h₂ ↦ ?_
  · refine TensorProduct.inductionOn r₂ (rMapOpBil_tmul_symm ξ₁ ξ₂ ξ₃ x₁ y₁) fun v₁ v₂ g₁ g₂ ↦ ?_
    simp only [map_add, LinearMap.add_apply] at g₁ g₂ ⊢
    linear_combination g₁ + g₂
  · simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢
    linear_combination h₁ + h₂

/-- Exact pairing identity between the sharp-operator expression and
$(\mathrm{id} \otimes \tau)((\tau \otimes \mathrm{id})([\![r, r]\!]))$. -/
theorem dualPair3_tau23_comm_alybeBracket (ξ₁ ξ₂ ξ₃ : Module.Dual R A) (r : A ⊗[R] A) :
    ξ₃ (rSharp (TensorProduct.comm R A A r) ξ₁ * rSharp (TensorProduct.comm R A A r) ξ₂ -
        rSharp (TensorProduct.comm R A A r)
          (coregLeft R A (rSharp r ξ₁) ξ₂ +
            coregRight R A (rSharp (TensorProduct.comm R A A r) ξ₂) ξ₁)) =
      dualPair3 ξ₁ ξ₂ ξ₃ (tau23 ((TensorProduct.comm R A A).rTensor A (alybeBracket r))) := by
  have h : rMapOpBil ξ₁ ξ₂ ξ₃ r r = rMapTensorBil ξ₁ ξ₂ ξ₃ r r := by
    refine TensorProduct.inductionOn r (rMapOpBil_tmul_diag ξ₁ ξ₂ ξ₃) fun s t hs ht ↦ ?_
    have hsym := rMapBil_symm ξ₁ ξ₂ ξ₃ s t
    simp only [map_add, LinearMap.add_apply]
    linear_combination hs + ht + hsym
  have h' : rMapOpBil ξ₁ ξ₂ ξ₃ r r =
      dualPair3 ξ₁ ξ₂ ξ₃ (tau23 ((TensorProduct.comm R A A).rTensor A (alybeBracket r))) := by
    simpa only [rMapTensorBil, LinearMap.mk₂_apply, alybeBracket_def] using h
  simpa only [rMapOpBil, LinearMap.mk₂_apply, map_add, sub_add_eq_sub_sub] using h'

end OperatorCharacterization

section OperatorCharacterizationField
variable {k A : Type*} [Field k] [AntiLeibnizRing A] [AntiLeibnizAlgebra k A]

/-- A $2$-tensor $r \in A \otimes_k A$ is a solution of the anti-Leibniz Yang-Baxter equation
if and only if $\tau(r)^\sharp(\xi_1)\tau(r)^\sharp(\xi_2) =
\tau(r)^\sharp(\mathbf{l}_A^*(r^\sharp(\xi_1))(\xi_2) +
(\mathbf{l}_A^* - \mathbf{r}_A^*)(\tau(r)^\sharp(\xi_2))(\xi_1))$ for all $\xi_1, \xi_2 \in A^*$. -/
theorem isALYBESolution_iff_rSharp_comm (r : A ⊗[k] A) :
    IsALYBESolution r ↔
      ∀ ξ₁ ξ₂ : Module.Dual k A,
        rSharp (TensorProduct.comm k A A r) ξ₁ * rSharp (TensorProduct.comm k A A r) ξ₂ =
          rSharp (TensorProduct.comm k A A r)
            (coregLeft k A (rSharp r ξ₁) ξ₂ +
              coregRight k A (rSharp (TensorProduct.comm k A A r) ξ₂) ξ₁) := by
  refine ⟨fun hr ξ₁ ξ₂ ↦ ?_, fun h ↦ ?_⟩
  · refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff k _).mp fun ξ₃ ↦ ?_)
    rw [dualPair3_tau23_comm_alybeBracket, hr, map_zero, map_zero, map_zero]
  · have hperm : tau23 ((TensorProduct.comm k A A).rTensor A (alybeBracket r)) = 0 :=
      eq_zero_of_dualPair3_zero' fun ξ₁ ξ₂ ξ₃ ↦ by
        rw [← dualPair3_tau23_comm_alybeBracket, h ξ₁ ξ₂, sub_self, map_zero]
    exact ((TensorProduct.comm k A A).rTensor A).injective (tau23.injective (by
      simpa only [map_zero] using hperm))

/-- If $r \in A \otimes_k A$ is symmetric, then $r$ is a solution of the anti-Leibniz
Yang-Baxter equation if and only if $r^\sharp : A^* \to A$ is a relative Rota-Baxter operator of
$(A, \cdot)$ associated to the coregular bimodule
$(A^*, \mathbf{l}_A^*, \mathbf{l}_A^* - \mathbf{r}_A^*)$. -/
theorem isALYBESolution_iff_isRelativeRotaBaxter_of_symmetric {r : A ⊗[k] A}
    (hsym : IsSymmetricTensor r) :
    IsALYBESolution r ↔ IsRelativeRotaBaxter (coregLeft k A) (coregRight k A) (rSharp r) := by
  rw [isALYBESolution_iff_rSharp_comm, (isSymmetricTensor_iff r).mp hsym, isRelativeRotaBaxter_iff]

end OperatorCharacterizationField

/-! ### Invariant forms, $r_{\mathfrak{B}}$, and Rota-Baxter operators -/

section FormCorrespondence
variable {k A : Type*} [Field k] [AntiLeibnizRing A] [AntiLeibnizAlgebra k A]

private theorem dualPair2_coboundaryComul (r : A ⊗[k] A) (a : A) (ξ₁ ξ₂ : Module.Dual k A) :
    dualPair2 ξ₁ ξ₂ (coboundaryComul r a) =
      ξ₁ (rSharp (TensorProduct.comm k A A r) ξ₂ * a -
        a * rSharp (TensorProduct.comm k A A r) ξ₂) +
      ξ₂ (rSharp r ξ₁ * a) := by
  refine TensorProduct.inductionOn r (fun x y ↦ ?_) (fun u v hu hv ↦ by
    simp only [coboundaryComul_add, LinearMap.add_apply, rSharp_add, map_add, add_mul, mul_add,
      add_sub_add_comm] at hu hv ⊢
    linear_combination hu + hv)
  simp only [coboundaryComul_tmul, map_add, dualPair2_tmul, TensorProduct.comm_tmul, rSharp_tmul,
    smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_eq_mul]
  ring

/-- Linear operator $R_r := r^\sharp \circ \varphi : A \to_k A$ associated to a bilinear form
$\mathfrak{B}$ (with induced map $\varphi : A \to A^*$) and a tensor $r \in A \otimes_k A$. -/
def rotaOp (B : A →ₗ[k] A →ₗ[k] k) (r : A ⊗[k] A) : A →ₗ[k] A := (rSharp r).comp B

/-- Evaluation of `rotaOp`. -/
@[simp, grind =] theorem rotaOp_apply (B : A →ₗ[k] A →ₗ[k] k) (r : A ⊗[k] A) (a : A) :
    rotaOp B r a = rSharp r (B a) := rfl

section FiniteDim
variable [FiniteDimensional k A]

/-- Linear isomorphism $\varphi : A \simeq_k A^*$ induced by a nondegenerate bilinear form
$\mathfrak{B}$ on a finite-dimensional anti-Leibniz algebra. -/
noncomputable def formEquiv (B : A →ₗ[k] A →ₗ[k] k) (hnd : IsNondegenerateForm B) :
    A ≃ₗ[k] Module.Dual k A :=
  LinearEquiv.ofBijective B <| by
    have hinj : Function.Injective B :=
      LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx ↦ hnd x (LinearMap.congr_fun hx))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩

@[simp] theorem formEquiv_apply (B : A →ₗ[k] A →ₗ[k] k) (hnd : IsNondegenerateForm B)
    (a₁ a₂ : A) : formEquiv B hnd a₁ a₂ = B a₁ a₂ := rfl

/-- Canonical $2$-tensor $r_{\mathfrak{B}} \in A \otimes_k A$ associated to a nondegenerate
bilinear form $\mathfrak{B}$, characterized by
$\langle \xi_1 \otimes \xi_2, r_{\mathfrak{B}} \rangle =
\langle \varphi^{-1}(\xi_1), \xi_2 \rangle$. -/
noncomputable def rForm (B : A →ₗ[k] A →ₗ[k] k) (hnd : IsNondegenerateForm B) : A ⊗[k] A :=
  TensorProduct.map LinearMap.id (formEquiv B hnd).symm.toLinearMap
    (TensorProduct.comm k (Module.Dual k A) A ((dualTensorHomEquiv k A A).symm LinearMap.id))

/-- Basis expansion of `rForm B hnd`: $\sum_i b_i \otimes \varphi^{-1}(b_i^*)$. -/
theorem rForm_eq_sum_basis (B : A →ₗ[k] A →ₗ[k] k) (hnd : IsNondegenerateForm B)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k A) :
    rForm B hnd = ∑ i : ι, b i ⊗ₜ[k] (formEquiv B hnd).symm (b.coord i) := by
  have hid : (dualTensorHomEquiv k A A).symm LinearMap.id = ∑ i : ι, b.coord i ⊗ₜ[k] b i := by
    apply (dualTensorHomEquiv k A A).injective
    rw [LinearEquiv.apply_symm_apply]
    ext x
    simp only [map_sum, LinearMap.sum_apply, dualTensorHomEquiv_tmul, LinearMap.id_apply]
    exact (b.sum_repr x).symm
  simp only [rForm, hid, map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearEquiv.coe_toLinearMap]

/-- The operator $r_{\mathfrak{B}}^\sharp : A^* \to_k A$ equals $\varphi^{-1}$. -/
@[simp] theorem rSharp_rForm (B : A →ₗ[k] A →ₗ[k] k) (hnd : IsNondegenerateForm B) :
    rSharp (rForm B hnd) = (formEquiv B hnd).symm.toLinearMap := by
  let b := Module.finBasis k A
  ext ξ
  rw [rForm_eq_sum_basis B hnd b, rSharp_sum]
  simp only [rSharp_tmul, LinearEquiv.coe_toLinearMap, ← map_smul, ← map_sum]
  refine congrArg (formEquiv B hnd).symm (b.ext fun j ↦ ?_)
  simp

/-- Pairing identity $\langle \xi_1 \otimes \xi_2, r_{\mathfrak{B}} \rangle =
\langle \xi_2, \varphi^{-1}(\xi_1) \rangle$. -/
theorem dualPair2_rForm (B : A →ₗ[k] A →ₗ[k] k) (hnd : IsNondegenerateForm B)
    (ξ₁ ξ₂ : Module.Dual k A) :
    dualPair2 ξ₁ ξ₂ (rForm B hnd) = ξ₂ ((formEquiv B hnd).symm ξ₁) := by
  rw [← dual_rSharp_eq, rSharp_rForm, LinearEquiv.coe_toLinearMap]

/-- For a nondegenerate bilinear form $\mathfrak{B}$ on a finite-dimensional anti-Leibniz
algebra $A$, $\mathfrak{B}$ is skew-symmetric and invariant if and only if $r_{\mathfrak{B}}$ is
skew-symmetric and invariant. -/
theorem isSkewSymmetricAndInvariant_form_iff_rForm (B : A →ₗ[k] A →ₗ[k] k)
    (hnd : IsNondegenerateForm B) :
    (IsSkewSymmetricForm B ∧ IsInvariantForm B) ↔
      (IsSkewSymmetricTensor (rForm B hnd) ∧ IsInvariantTensor (rForm B hnd)) := by
  have hcomm_pair : ∀ η₁ η₂ : Module.Dual k A,
      dualPair2 η₁ η₂ (TensorProduct.comm k A A (rForm B hnd)) =
        dualPair2 η₂ η₁ (rForm B hnd) := fun η₁ η₂ ↦
    TensorProduct.inductionOn (rForm B hnd) (fun x y ↦ by simp; ring)
      fun u v hu hv ↦ by simp only [map_add] at hu hv ⊢; linear_combination hu + hv
  have hskew : IsSkewSymmetricForm B ↔ IsSkewSymmetricTensor (rForm B hnd) := by
    rw [isSkewSymmetricTensor_iff]
    refine ⟨fun h ↦ sub_eq_zero.mp (eq_zero_of_dualPair2_zero' fun ξ₁ ξ₂ ↦ ?_), fun h a₁ a₂ ↦ ?_⟩
    · rw [map_sub, map_neg, sub_neg_eq_add, hcomm_pair, dualPair2_rForm, dualPair2_rForm]
      obtain ⟨a₁, rfl⟩ := (formEquiv B hnd).surjective ξ₁
      obtain ⟨a₂, rfl⟩ := (formEquiv B hnd).surjective ξ₂
      simp only [LinearEquiv.symm_apply_apply, formEquiv_apply]
      exact add_eq_zero_iff_eq_neg.mpr (h a₁ a₂)
    · have hr := congrArg (dualPair2 (formEquiv B hnd a₁) (formEquiv B hnd a₂)) h
      rw [hcomm_pair, map_neg, dualPair2_rForm, dualPair2_rForm,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at hr
      exact hr
  refine ⟨fun ⟨hs, hi⟩ ↦ ⟨hskew.mp hs, fun a ↦ eq_zero_of_dualPair2_zero' fun ξ₁ ξ₂ ↦ ?_⟩,
    fun ⟨hs, hi⟩ ↦ ?_⟩
  · have hsr := hskew.mp hs
    rw [dualPair2_coboundaryComul, (isSkewSymmetricTensor_iff _).mp hsr, rSharp_neg,
      LinearMap.neg_apply, rSharp_rForm, LinearEquiv.coe_toLinearMap]
    obtain ⟨a₁, rfl⟩ := (formEquiv B hnd).surjective ξ₁
    obtain ⟨a₂, rfl⟩ := (formEquiv B hnd).surjective ξ₂
    simp only [LinearEquiv.symm_apply_apply, formEquiv_apply]
    have h1 : B a₁ (-(a₂ * a) - -(a * a₂)) = -B a₁ (a₂ * a - a * a₂) := by
      rw [show -(a₂ * a) - -(a * a₂) = -(a₂ * a - a * a₂) by abel, map_neg]
    have h2 : B a₁ (a₂ * a - a * a₂) = -B a₁ (a * a₂ - a₂ * a) := by
      rw [show a₂ * a - a * a₂ = -(a * a₂ - a₂ * a) by abel, map_neg]
    have hneg : B a₁ (-a₂ * a - a * -a₂) = -B a₁ (a₂ * a - a * a₂) := by
      simpa only [neg_mul, mul_neg] using h1
    rw [hneg, h2, ← hi a₁ a a₂, hs a₂ (a₁ * a)]
    ring
  · have hsB := hskew.mpr hs
    refine ⟨hsB, fun a₁ a₂ a₃ ↦ ?_⟩
    have h0 := congrArg (dualPair2 (formEquiv B hnd a₁) (formEquiv B hnd a₃)) (hi a₂)
    rw [map_zero, dualPair2_coboundaryComul, (isSkewSymmetricTensor_iff _).mp hs, rSharp_neg,
      LinearMap.neg_apply, rSharp_rForm, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, formEquiv_apply,
      formEquiv_apply, neg_mul, mul_neg] at h0
    have h1 : B a₁ (-(a₃ * a₂) - -(a₂ * a₃)) = B a₁ (a₂ * a₃ - a₃ * a₂) :=
      congrArg (B a₁) (by abel)
    rw [h1, hsB a₃ (a₁ * a₂)] at h0
    linear_combination -h0

/-- For a nondegenerate skew-symmetric invariant bilinear form $\mathfrak{B}$, $r^\sharp$ is a
relative Rota-Baxter operator associated to $(A^*, \mathbf{l}_A^*,
\mathbf{l}_A^* - \mathbf{r}_A^*)$ if and only if $R_r = r^\sharp \circ \varphi$ is a Rota-Baxter
operator of weight $0$ on $(A, \cdot)$. -/
theorem isRelativeRotaBaxter_rSharp_iff_isRotaBaxter {B : A →ₗ[k] A →ₗ[k] k}
    (hnd : IsNondegenerateForm B) (hskew : IsSkewSymmetricForm B) (hinv : IsInvariantForm B)
    (r : A ⊗[k] A) :
    IsRelativeRotaBaxter (coregLeft k A) (coregRight k A) (rSharp r) ↔
      IsRotaBaxter (rotaOp B r) := by
  let φ := bimoduleEquivOfForm B hnd hskew hinv
  have hφ : ∀ a : A, φ a = B a := fun _ ↦ rfl
  refine ⟨fun h a₁ a₂ ↦ ?_, fun h ξ₁ ξ₂ ↦ ?_⟩
  · have h1 := h (B a₁) (B a₂)
    have hL : coregLeft k A (rSharp r (B a₁)) (B a₂) = B (rotaOp B r a₁ * a₂) := by
      simpa [hφ] using (φ.map_left (rSharp r (φ a₁)) a₂).symm
    have hR : coregRight k A (rSharp r (B a₂)) (B a₁) = B (a₁ * rotaOp B r a₂) := by
      simpa [hφ] using (φ.map_right (rSharp r (φ a₂)) a₁).symm
    rw [rotaOp_apply, rotaOp_apply, h1, hL, hR, ← map_add]
    rfl
  · obtain ⟨a₁, ha₁⟩ := φ.toLinearEquiv.surjective ξ₁
    obtain ⟨a₂, ha₂⟩ := φ.toLinearEquiv.surjective ξ₂
    subst ha₁ ha₂
    change rSharp r (φ a₁) * rSharp r (φ a₂) =
      rSharp r (coregLeft k A (rSharp r (φ a₁)) (φ a₂) +
        coregRight k A (rSharp r (φ a₂)) (φ a₁))
    have hL : coregLeft k A (rSharp r (φ a₁)) (φ a₂) = φ (rSharp r (φ a₁) * a₂) :=
      (φ.map_left (rSharp r (φ a₁)) a₂).symm
    have hR : coregRight k A (rSharp r (φ a₂)) (φ a₁) = φ (a₁ * rSharp r (φ a₂)) :=
      (φ.map_right (rSharp r (φ a₂)) a₁).symm
    rw [hL, hR, ← map_add, hφ, hφ, hφ]
    exact h a₁ a₂

/-- If $\mathfrak{B}$ is nondegenerate, skew-symmetric, and invariant, and $r \in A \otimes_k A$
is symmetric, then $r$ is a solution of the aLYBE if and only if $R_r = r^\sharp \circ \varphi$
is a Rota-Baxter operator on $A$. -/
theorem isALYBESolution_iff_isRotaBaxter_of_symmetric {B : A →ₗ[k] A →ₗ[k] k}
    (hnd : IsNondegenerateForm B) (hskew : IsSkewSymmetricForm B) (hinv : IsInvariantForm B)
    {r : A ⊗[k] A} (hsym : IsSymmetricTensor r) :
    IsALYBESolution r ↔ IsRotaBaxter (rotaOp B r) :=
  (isALYBESolution_iff_isRelativeRotaBaxter_of_symmetric hsym).trans
    (isRelativeRotaBaxter_rSharp_iff_isRotaBaxter hnd hskew hinv r)

end FiniteDim

end FormCorrespondence

/-! ### Quasi-triangular / invariant criteria and bilinear cocycle form -/

section InvariantSolutions
variable {k A : Type*} [Field k] [AntiLeibnizRing A] [AntiLeibnizAlgebra k A]

private theorem dualPair2_coboundaryComul' (r : A ⊗[k] A) (a : A) (ξ₁ ξ₂ : Module.Dual k A) :
    dualPair2 ξ₁ ξ₂ (coboundaryComul r a) =
      ξ₁ (rSharp (TensorProduct.comm k A A r) ξ₂ * a -
        a * rSharp (TensorProduct.comm k A A r) ξ₂) +
      ξ₂ (rSharp r ξ₁ * a) := by
  refine TensorProduct.inductionOn r (fun x y ↦ ?_) (fun u v hu hv ↦ by
    simp only [coboundaryComul_add, LinearMap.add_apply, rSharp_add, map_add, add_mul, mul_add,
      add_sub_add_comm] at hu hv ⊢
    linear_combination hu + hv)
  simp only [coboundaryComul_tmul, map_add, dualPair2_tmul, TensorProduct.comm_tmul, rSharp_tmul,
    smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_eq_mul]
  ring

private theorem dualPair2_coboundaryComul_eq_rSharp (r : A ⊗[k] A) (a : A)
    (ξ₁ ξ₂ : Module.Dual k A) :
    dualPair2 ξ₁ ξ₂ (coboundaryComul r a) =
      ξ₂ (rSharp r ξ₁ * a - rSharp r (coregRight k A a ξ₁)) := by
  refine TensorProduct.inductionOn r (fun u v ↦ ?_) fun s t hs ht ↦ by
    simp only [coboundaryComul_add, LinearMap.add_apply, rSharp_add, map_add, add_mul, map_sub]
      at hs ht ⊢
    linear_combination hs + ht
  simp only [coboundaryComul_tmul, map_add, dualPair2_tmul, rSharp_tmul, smul_mul_assoc,
    coregRight_apply, map_sub, map_smul, smul_eq_mul]
  ring

/-- Operator characterization of invariance for $r \in A \otimes_k A$: $r$ is invariant if and
only if $r^\sharp(\xi) a = r^\sharp((\mathbf{l}_A^* - \mathbf{r}_A^*)(a)(\xi))$ for all
$a \in A$ and $\xi \in A^*$. -/
theorem isInvariantTensor_iff_rSharp (r : A ⊗[k] A) :
    IsInvariantTensor r ↔
      ∀ (a : A) (ξ : Module.Dual k A), rSharp r ξ * a = rSharp r (coregRight k A a ξ) := by
  refine ⟨fun hr a ξ ↦ sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff k _).mp fun η ↦ ?_),
    fun h a ↦ eq_zero_of_dualPair2_zero' fun ξ₁ ξ₂ ↦ ?_⟩
  · rw [← dualPair2_coboundaryComul_eq_rSharp, hr a, map_zero]
  · rw [dualPair2_coboundaryComul_eq_rSharp, h a ξ₁, sub_self, map_zero]

/-- Operator characterization of invariance for the skew-symmetrized tensor $r - \tau(r)$:
$r - \tau(r)$ is invariant if and only if $\mathbf{l}_A^*((r^\sharp - \tau(r)^\sharp)(\xi_1))(\xi_2)
= (\mathbf{l}_A^* - \mathbf{r}_A^*)((r^\sharp - \tau(r)^\sharp)(\xi_2))(\xi_1)$ for all
$\xi_1, \xi_2 \in A^*$. -/
theorem isInvariantTensor_sub_comm_iff (r : A ⊗[k] A) :
    IsInvariantTensor (r - TensorProduct.comm k A A r) ↔
      ∀ ξ₁ ξ₂ : Module.Dual k A,
        coregLeft k A (rSharp (r - TensorProduct.comm k A A r) ξ₁) ξ₂ =
          coregRight k A (rSharp (r - TensorProduct.comm k A A r) ξ₂) ξ₁ := by
  let s := r - TensorProduct.comm k A A r
  have hskew : TensorProduct.comm k A A s = -s := by
    simp [s, TensorProduct.comm_comm]
  refine ⟨fun hs ξ₁ ξ₂ ↦ LinearMap.ext fun a ↦ ?_, fun h a ↦
    eq_zero_of_dualPair2_zero' fun ξ₁ ξ₂ ↦ ?_⟩
  · have h0 := congrArg (dualPair2 ξ₁ ξ₂) (hs a)
    rw [map_zero, dualPair2_coboundaryComul', hskew, rSharp_neg, LinearMap.neg_apply,
      neg_mul, mul_neg] at h0
    have hneg : -(rSharp s ξ₂ * a) - -(a * rSharp s ξ₂) =
        -(rSharp s ξ₂ * a - a * rSharp s ξ₂) := by abel
    rw [hneg, map_neg] at h0
    have hdiff : ξ₂ (rSharp s ξ₁ * a) - ξ₁ (rSharp s ξ₂ * a - a * rSharp s ξ₂) = 0 := by
      linear_combination h0
    exact sub_eq_zero.mp (by simpa [coregLeft_apply, coregRight_apply] using hdiff)
  · rw [dualPair2_coboundaryComul', hskew, rSharp_neg, LinearMap.neg_apply, neg_mul, mul_neg]
    have hneg : -(rSharp s ξ₂ * a) - -(a * rSharp s ξ₂) =
        -(rSharp s ξ₂ * a - a * rSharp s ξ₂) := by abel
    rw [hneg, map_neg]
    have h0 := LinearMap.congr_fun (h ξ₁ ξ₂) a
    simp only [coregLeft_apply, coregRight_apply] at h0
    change -ξ₁ (rSharp s ξ₂ * a - a * rSharp s ξ₂) + ξ₂ (rSharp s ξ₁ * a) = 0
    rw [h0]
    ring

/-- Operator characterization of aLYBE solutions in terms of $r^\sharp$ for any
$r \in A \otimes_k A$. -/
theorem isALYBESolution_iff_rSharp (r : A ⊗[k] A) :
    IsALYBESolution r ↔
      ∀ ξ₁ ξ₂ : Module.Dual k A,
        rSharp r ξ₁ * rSharp r ξ₂ =
          rSharp r (coregLeft k A (rSharp r ξ₁) ξ₂ + coregRight k A (rSharp r ξ₂) ξ₁ -
            coregLeft k A (rSharp (r - TensorProduct.comm k A A r) ξ₁) ξ₂) := by
  rw [isALYBESolution_comm_iff r, isALYBESolution_iff_rSharp_comm (TensorProduct.comm k A A r),
    TensorProduct.comm_comm]
  refine forall_congr' fun ξ₁ ↦ forall_congr' fun ξ₂ ↦ ?_
  have hlin : coregLeft k A (rSharp (TensorProduct.comm k A A r) ξ₁) ξ₂ =
      coregLeft k A (rSharp r ξ₁) ξ₂ -
        coregLeft k A (rSharp (r - TensorProduct.comm k A A r) ξ₁) ξ₂ :=
    LinearMap.ext fun a ↦ by
      rw [LinearMap.sub_apply, coregLeft_apply, coregLeft_apply, coregLeft_apply, rSharp_sub,
        LinearMap.sub_apply, sub_mul, map_sub]
      ring
  rw [hlin, add_sub_right_comm]

/-- When $r - \tau(r)$ is invariant, $r$ is a solution of the aLYBE if and only if
$r^\sharp(\xi_1) r^\sharp(\xi_2) = r^\sharp(\mathbf{l}_A^*(r^\sharp(\xi_1))(\xi_2) +
(\mathbf{l}_A^* - \mathbf{r}_A^*)(\tau(r)^\sharp(\xi_2))(\xi_1))$ for all
$\xi_1, \xi_2 \in A^*$. -/
theorem isALYBESolution_iff_rSharp_of_sub_comm_invariant {r : A ⊗[k] A}
    (hinv : IsInvariantTensor (r - TensorProduct.comm k A A r)) :
    IsALYBESolution r ↔
      ∀ ξ₁ ξ₂ : Module.Dual k A,
        rSharp r ξ₁ * rSharp r ξ₂ =
          rSharp r (coregLeft k A (rSharp r ξ₁) ξ₂ +
            coregRight k A (rSharp (TensorProduct.comm k A A r) ξ₂) ξ₁) := by
  rw [isALYBESolution_iff_rSharp r]
  have hi := (isInvariantTensor_sub_comm_iff r).mp hinv
  refine forall_congr' fun ξ₁ ↦ forall_congr' fun ξ₂ ↦ ?_
  have hsub : coregRight k A (rSharp r ξ₂) ξ₁ -
        coregRight k A (rSharp (r - TensorProduct.comm k A A r) ξ₂) ξ₁ =
      coregRight k A (rSharp (TensorProduct.comm k A A r) ξ₂) ξ₁ :=
    LinearMap.ext fun a ↦ by
      rw [LinearMap.sub_apply, coregRight_apply, coregRight_apply, coregRight_apply, rSharp_sub,
        LinearMap.sub_apply, sub_mul, mul_sub, map_sub, map_sub, map_sub, map_sub, map_sub]
      ring
  rw [hi ξ₁ ξ₂, add_sub_assoc, hsub]

/-- Repaired operator characterization for a finite-dimensional anti-Leibniz algebra with a
nondegenerate skew-symmetric invariant bilinear form $\mathfrak{B}$ and any $r \in A \otimes_k A$:
$r$ is a solution of the aLYBE if and only if for all $a_1, a_2 \in A$,
$R_r(a_1) R_r(a_2) = R_r(R_r(a_1) a_2 + a_1 R_r(a_2) - R_r(a_1) a_2 +
\tau(r)^\sharp(\varphi(a_1)) a_2)$ (equivalently
$R_r(a_1 R_r(a_2) + \tau(r)^\sharp(\varphi(a_1)) a_2)$). -/
theorem isALYBESolution_iff_rotaOp [FiniteDimensional k A] {B : A →ₗ[k] A →ₗ[k] k}
    (hnd : IsNondegenerateForm B) (hskew : IsSkewSymmetricForm B) (hinv : IsInvariantForm B)
    (r : A ⊗[k] A) :
    IsALYBESolution r ↔
      ∀ a₁ a₂ : A,
        rotaOp B r a₁ * rotaOp B r a₂ =
          rotaOp B r (rotaOp B r a₁ * a₂ + a₁ * rotaOp B r a₂ - rotaOp B r a₁ * a₂ +
            rSharp (TensorProduct.comm k A A r) (B a₁) * a₂) := by
  let φ := bimoduleEquivOfForm B hnd hskew hinv
  have hφ : ∀ a : A, φ a = B a := fun _ ↦ rfl
  rw [isALYBESolution_iff_rSharp r]
  have hr_eq : ∀ a₁ a₂ : A,
      coregLeft k A (rSharp r (φ a₁)) (φ a₂) + coregRight k A (rSharp r (φ a₂)) (φ a₁) -
        coregLeft k A (rSharp (r - TensorProduct.comm k A A r) (φ a₁)) (φ a₂) =
      φ (rotaOp B r a₁ * a₂ + a₁ * rotaOp B r a₂ - rotaOp B r a₁ * a₂ +
        rSharp (TensorProduct.comm k A A r) (B a₁) * a₂) := fun a₁ a₂ ↦ by
    have hL1 : coregLeft k A (rSharp r (φ a₁)) (φ a₂) = φ (rotaOp B r a₁ * a₂) := by
      rw [← φ.map_left]; rfl
    have hR : coregRight k A (rSharp r (φ a₂)) (φ a₁) = φ (a₁ * rotaOp B r a₂) := by
      rw [← φ.map_right]; rfl
    have hL2 : coregLeft k A (rSharp (r - TensorProduct.comm k A A r) (φ a₁)) (φ a₂) =
        φ (rotaOp B r a₁ * a₂ - rSharp (TensorProduct.comm k A A r) (B a₁) * a₂) := by
      rw [rSharp_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply, ← φ.map_left,
        ← φ.map_left, ← map_sub]
      simp only [hφ, rotaOp_apply, leftMul_apply]
    rw [hL1, hR, hL2, ← map_add, ← map_sub]
    exact congrArg φ (by abel)
  refine ⟨fun h a₁ a₂ ↦ ?_, fun h ξ₁ ξ₂ ↦ ?_⟩
  · have h1 := h (B a₁) (B a₂)
    rw [← hφ a₁, ← hφ a₂, hr_eq] at h1
    exact h1
  · obtain ⟨a₁, rfl⟩ := φ.toLinearEquiv.surjective ξ₁
    obtain ⟨a₂, rfl⟩ := φ.toLinearEquiv.surjective ξ₂
    have h1 := h a₁ a₂
    change rSharp r (φ a₁) * rSharp r (φ a₂) =
      rSharp r (coregLeft k A (rSharp r (φ a₁)) (φ a₂) +
        coregRight k A (rSharp r (φ a₂)) (φ a₁) -
        coregLeft k A (rSharp (r - TensorProduct.comm k A A r) (φ a₁)) (φ a₂))
    rw [hr_eq, hφ a₁, hφ a₂]
    exact h1

/-- Nondegenerate symmetric bilinear form $\omega(a_1, a_2) :=
\langle (r^\sharp)^{-1}(a_1), a_2 \rangle$ associated to a symmetric nondegenerate $2$-tensor
$r \in A \otimes_k A$. -/
noncomputable def bilinOfNondegenerateSymmetricTensor {r : A ⊗[k] A}
    (hnd : IsNondegenerateTensor r) : A →ₗ[k] A →ₗ[k] k where
  toFun a₁ := ((LinearEquiv.ofBijective (rSharp r) hnd).symm a₁).comp LinearMap.id
  map_add' x y := by simp
  map_smul' c x := by simp

@[simp] theorem bilinOfNondegenerateSymmetricTensor_apply {r : A ⊗[k] A}
    (hnd : IsNondegenerateTensor r) (a₁ a₂ : A) :
    bilinOfNondegenerateSymmetricTensor hnd a₁ a₂ =
      (LinearEquiv.ofBijective (rSharp r) hnd).symm a₁ a₂ := rfl

private theorem rSharp_bilin_symm {r : A ⊗[k] A} (hsym : IsSymmetricTensor r)
    (ξ₁ ξ₂ : Module.Dual k A) :
    ξ₂ (rSharp r ξ₁) = ξ₁ (rSharp r ξ₂) := by
  rw [dual_rSharp_eq, dual_rSharp_eq]
  have hcomm : dualPair2 ξ₁ ξ₂ (TensorProduct.comm k A A r) = dualPair2 ξ₂ ξ₁ r := by
    refine TensorProduct.inductionOn r (fun x y ↦ by simp; ring) fun u v hu hv ↦ by
      simp only [map_add] at hu hv ⊢; linear_combination hu + hv
  rw [← hcomm, (isSymmetricTensor_iff r).mp hsym]

private def cocycleBil (ξ₁ ξ₂ ξ₃ : Module.Dual k A) : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] k :=
  LinearMap.mk₂ k
    (fun r₁ r₂ ↦
      ξ₁ (rSharp (TensorProduct.comm k A A r₁) ξ₂ * rSharp (TensorProduct.comm k A A r₂) ξ₃) +
        ξ₂ (rSharp r₁ ξ₁ * rSharp (TensorProduct.comm k A A r₂) ξ₃) -
        ξ₂ (rSharp (TensorProduct.comm k A A r₁) ξ₃ * rSharp r₂ ξ₁) -
        ξ₃ (rSharp r₁ ξ₂ * rSharp r₂ ξ₁))
    (fun r₁ r₂ u ↦ by
      simp only [map_add, rSharp_add, LinearMap.add_apply, add_mul]; ring)
    (fun c r₁ u ↦ by
      simp only [map_smul, rSharp_smul, LinearMap.smul_apply, smul_mul_assoc, smul_eq_mul]; ring)
    (fun r₁ u₁ u₂ ↦ by
      simp only [map_add, rSharp_add, LinearMap.add_apply, mul_add]; ring)
    (fun c r₁ u ↦ by
      simp only [map_smul, rSharp_smul, LinearMap.smul_apply, mul_smul_comm, smul_eq_mul]; ring)

private def alybeDualBil (ξ₁ ξ₂ ξ₃ : Module.Dual k A) : (A ⊗[k] A) →ₗ[k] (A ⊗[k] A) →ₗ[k] k :=
  LinearMap.mk₂ k
    (fun r₁ r₂ ↦ dualPair3 ξ₁ ξ₂ ξ₃ (alybeBil r₁ r₂))
    (fun r₁ r₂ u ↦ by simp only [map_add, LinearMap.add_apply])
    (fun c r₁ u ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun r₁ u₁ u₂ ↦ by simp only [map_add])
    (fun c r₁ u ↦ by simp only [map_smul, smul_eq_mul])

private theorem cocycleBil_eq_alybeDualBil (ξ₁ ξ₂ ξ₃ : Module.Dual k A) (r₁ r₂ : A ⊗[k] A) :
    cocycleBil ξ₁ ξ₂ ξ₃ r₁ r₂ = alybeDualBil ξ₁ ξ₂ ξ₃ r₁ r₂ := by
  refine TensorProduct.inductionOn r₁ (fun x y ↦ ?_) fun s t hs ht ↦ by
    simp only [map_add, LinearMap.add_apply] at hs ht ⊢; linear_combination hs + ht
  refine TensorProduct.inductionOn r₂ (fun u v ↦ ?_) fun s t hs ht ↦ by
    simp only [map_add] at hs ht ⊢; linear_combination hs + ht
  simp only [cocycleBil, alybeDualBil, LinearMap.mk₂_apply, TensorProduct.comm_tmul, rSharp_tmul,
    alybeBil_tmul, smul_mul_assoc, mul_smul_comm, map_sub, map_add, map_smul, smul_eq_mul,
    dualPair3_tmul]
  ring

/-- For a symmetric nondegenerate $2$-tensor $r \in A \otimes_k A$ and
$\omega(a_1, a_2) := \langle (r^\sharp)^{-1}(a_1), a_2 \rangle$, $r$ is a solution of the aLYBE
if and only if $\omega(a_2 a_3, a_1) + \omega(a_1 a_3, a_2) - \omega(a_3 a_1, a_2) -
\omega(a_2 a_1, a_3) = 0$ for all $a_1, a_2, a_3 \in A$. -/
theorem isALYBESolution_iff_bilin_cocycle {r : A ⊗[k] A} (hsym : IsSymmetricTensor r)
    (hnd : IsNondegenerateTensor r) :
    IsALYBESolution r ↔
      ∀ a₁ a₂ a₃ : A,
        bilinOfNondegenerateSymmetricTensor hnd (a₂ * a₃) a₁ +
          bilinOfNondegenerateSymmetricTensor hnd (a₁ * a₃) a₂ -
          bilinOfNondegenerateSymmetricTensor hnd (a₃ * a₁) a₂ -
          bilinOfNondegenerateSymmetricTensor hnd (a₂ * a₁) a₃ = 0 := by
  let e := LinearEquiv.ofBijective (rSharp r) hnd
  let ω := bilinOfNondegenerateSymmetricTensor hnd
  have he_inv : ∀ ξ : Module.Dual k A, e.symm (e ξ) = ξ := e.symm_apply_apply
  have he_val : ∀ ξ : Module.Dual k A, e ξ = rSharp r ξ := fun _ ↦ rfl
  have hω_symm : ∀ a b : A, ω a b = ω b a := fun a b ↦ by
    obtain ⟨ξ₁, rfl⟩ := e.surjective a
    obtain ⟨ξ₂, rfl⟩ := e.surjective b
    change e.symm (e ξ₁) (e ξ₂) = e.symm (e ξ₂) (e ξ₁)
    rw [he_inv ξ₁, he_inv ξ₂, he_val ξ₁, he_val ξ₂]
    exact rSharp_bilin_symm hsym ξ₂ ξ₁
  have hpair : ∀ ξ₁ ξ₂ ξ₃ : Module.Dual k A,
      ω (e ξ₂ * e ξ₃) (e ξ₁) + ω (e ξ₁ * e ξ₃) (e ξ₂) -
        ω (e ξ₃ * e ξ₁) (e ξ₂) - ω (e ξ₂ * e ξ₁) (e ξ₃) =
      dualPair3 ξ₁ ξ₂ ξ₃ (alybeBracket r) := by
    intro ξ₁ ξ₂ ξ₃
    rw [hω_symm (e ξ₂ * e ξ₃) (e ξ₁), hω_symm (e ξ₁ * e ξ₃) (e ξ₂),
      hω_symm (e ξ₃ * e ξ₁) (e ξ₂), hω_symm (e ξ₂ * e ξ₁) (e ξ₃)]
    change e.symm (e ξ₁) (e ξ₂ * e ξ₃) + e.symm (e ξ₂) (e ξ₁ * e ξ₃) -
        e.symm (e ξ₂) (e ξ₃ * e ξ₁) - e.symm (e ξ₃) (e ξ₂ * e ξ₁) =
      dualPair3 ξ₁ ξ₂ ξ₃ (alybeBracket r)
    rw [he_inv ξ₁, he_inv ξ₂, he_inv ξ₃]
    have hc := cocycleBil_eq_alybeDualBil ξ₁ ξ₂ ξ₃ r r
    simp only [cocycleBil, alybeDualBil, LinearMap.mk₂_apply, (isSymmetricTensor_iff r).mp hsym]
      at hc
    exact hc
  refine ⟨fun hr a₁ a₂ a₃ ↦ ?_, fun h ↦ eq_zero_of_dualPair3_zero' fun ξ₁ ξ₂ ξ₃ ↦ ?_⟩
  · obtain ⟨ξ₁, rfl⟩ := e.surjective a₁
    obtain ⟨ξ₂, rfl⟩ := e.surjective a₂
    obtain ⟨ξ₃, rfl⟩ := e.surjective a₃
    rw [hpair, hr, map_zero]
  · rw [← hpair, h (e ξ₁) (e ξ₂) (e ξ₃)]

end InvariantSolutions

/-! ### Triangular anti-Leibniz bialgebras from relative Rota-Baxter operators -/

section RelativeRotaTriangular
variable {k A M : Type*} [Field k] [AntiLeibnizRing A] [AntiLeibnizAlgebra k A]
  [AddCommGroup M] [Module k M]

/-- Canonical embedding $A \hookrightarrow A \ltimes M^*$ into the dual semidirect product
`SemiDirectProd (dualAct l) (dualAct l - dualAct r)`. -/
def semiDirectInl (l r : A →ₗ[k] Module.End k M) :
    A →ₗ[k] SemiDirectProd (dualAct l) (dualAct l - dualAct r) :=
  (BilAlg.ofVal _).toLinearMap.comp (LinearMap.inl k A (Module.Dual k M))

/-- Canonical embedding $M^* \hookrightarrow A \ltimes M^*$ into the dual semidirect product
`SemiDirectProd (dualAct l) (dualAct l - dualAct r)`. -/
def semiDirectInr (l r : A →ₗ[k] Module.End k M) :
    Module.Dual k M →ₗ[k] SemiDirectProd (dualAct l) (dualAct l - dualAct r) :=
  (BilAlg.ofVal _).toLinearMap.comp (LinearMap.inr k A (Module.Dual k M))

@[simp] theorem semiDirectInl_mul (l r : A →ₗ[k] Module.End k M) (a₁ a₂ : A) :
    semiDirectInl l r a₁ * semiDirectInl l r a₂ = semiDirectInl l r (a₁ * a₂) := by
  apply (BilAlg.toVal _).injective
  refine Prod.ext rfl (LinearMap.ext fun m ↦ ?_)
  change (dualAct l a₁ 0 + (dualAct l a₂ 0 - dualAct r a₂ 0)) m = 0
  simp

@[simp] theorem semiDirectInr_mul (l r : A →ₗ[k] Module.End k M) (ξ₁ ξ₂ : Module.Dual k M) :
    semiDirectInr l r ξ₁ * semiDirectInr l r ξ₂ = 0 := by
  apply (BilAlg.toVal _).injective
  refine Prod.ext (zero_mul (0 : A)) (LinearMap.ext fun m ↦ ?_)
  change (dualAct l (0 : A) ξ₂ + (dualAct l (0 : A) ξ₁ - dualAct r (0 : A) ξ₁)) m = 0
  simp

@[simp] theorem semiDirectInl_mul_inr (l r : A →ₗ[k] Module.End k M) (a : A)
    (ξ : Module.Dual k M) :
    semiDirectInl l r a * semiDirectInr l r ξ = semiDirectInr l r (dualAct l a ξ) := by
  apply (BilAlg.toVal _).injective
  refine Prod.ext (mul_zero a) (LinearMap.ext fun m ↦ ?_)
  change (dualAct l a ξ + (dualAct l (0 : A) 0 - dualAct r (0 : A) 0)) m = dualAct l a ξ m
  simp

@[simp] theorem semiDirectInr_mul_inl (l r : A →ₗ[k] Module.End k M) (ξ : Module.Dual k M)
    (a : A) :
    semiDirectInr l r ξ * semiDirectInl l r a =
      semiDirectInr l r ((dualAct l - dualAct r) a ξ) := by
  apply (BilAlg.toVal _).injective
  refine Prod.ext (zero_mul a) (LinearMap.ext fun m ↦ ?_)
  change (dualAct l (0 : A) 0 + (dualAct l a ξ - dualAct r a ξ)) m =
    (dualAct l a ξ - dualAct r a ξ) m
  simp

private theorem fst_toVal_semiDirectInl (l r : A →ₗ[k] Module.End k M) (a : A) :
    (BilAlg.toVal _ (semiDirectInl l r a)).1 = a := by
  simp [semiDirectInl]

private theorem fst_toVal_semiDirectInr (l r : A →ₗ[k] Module.End k M) (ξ : Module.Dual k M) :
    (BilAlg.toVal _ (semiDirectInr l r ξ)).1 = 0 := by
  simp [semiDirectInr]

section FiniteMod
variable [FiniteDimensional k M]

/-- Symmetric $2$-tensor $r = P + P^\tau \in (A \ltimes M^*) \otimes_k (A \ltimes M^*)$
associated to a linear map $P : M \to_k A$, equal to
$\sum_i (P(e_i) \otimes e_i^* + e_i^* \otimes P(e_i))$ in any basis $\{e_i\}$ of $M$. -/
noncomputable def relativeRotaTensor (l r : A →ₗ[k] Module.End k M) (P : M →ₗ[k] A) :
    SemiDirectProd (dualAct l) (dualAct l - dualAct r) ⊗[k]
      SemiDirectProd (dualAct l) (dualAct l - dualAct r) :=
  let pTens :=
    TensorProduct.map ((semiDirectInl l r).comp P) (semiDirectInr l r)
      (TensorProduct.comm k (Module.Dual k M) M ((dualTensorHomEquiv k M M).symm LinearMap.id))
  pTens + TensorProduct.comm k _ _ pTens

/-- Basis expansion of `relativeRotaTensor l r P`. -/
theorem relativeRotaTensor_eq_sum_basis (l r : A →ₗ[k] Module.End k M) (P : M →ₗ[k] A)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k M) :
    relativeRotaTensor l r P =
      ∑ i : ι, (semiDirectInl l r (P (b i)) ⊗ₜ[k] semiDirectInr l r (b.coord i) +
        semiDirectInr l r (b.coord i) ⊗ₜ[k] semiDirectInl l r (P (b i))) := by
  have hid : (dualTensorHomEquiv k M M).symm LinearMap.id = ∑ i : ι, b.coord i ⊗ₜ[k] b i := by
    apply (dualTensorHomEquiv k M M).injective
    rw [LinearEquiv.apply_symm_apply]
    ext m
    simp only [map_sum, LinearMap.sum_apply, dualTensorHomEquiv_tmul, LinearMap.id_apply]
    exact (b.sum_repr m).symm
  simp only [relativeRotaTensor, hid, map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul,
    LinearMap.comp_apply, Finset.sum_add_distrib]

/-- Symmetry $\tau(P + P^\tau) = P + P^\tau$ of `relativeRotaTensor`. -/
theorem isSymmetricTensor_relativeRotaTensor (l r : A →ₗ[k] Module.End k M) (P : M →ₗ[k] A) :
    IsSymmetricTensor (relativeRotaTensor l r P) := by
  rw [isSymmetricTensor_iff, relativeRotaTensor, map_add, TensorProduct.comm_comm, add_comm]

private def dualCompA (l r : A →ₗ[k] Module.End k M)
    (Ψ : Module.Dual k (SemiDirectProd (dualAct l) (dualAct l - dualAct r))) :
    Module.Dual k A :=
  Ψ.comp (semiDirectInl l r)

private noncomputable def dualCompM (l r : A →ₗ[k] Module.End k M)
    (Ψ : Module.Dual k (SemiDirectProd (dualAct l) (dualAct l - dualAct r))) : M :=
  (Module.evalEquiv k M).symm (Ψ.comp (semiDirectInr l r))

private theorem dualCompM_add (l r : A →ₗ[k] Module.End k M)
    (Ψ₁ Ψ₂ : Module.Dual k (SemiDirectProd (dualAct l) (dualAct l - dualAct r))) :
    dualCompM l r (Ψ₁ + Ψ₂) = dualCompM l r Ψ₁ + dualCompM l r Ψ₂ := by
  simp [dualCompM, LinearMap.add_comp]

private theorem dualCompM_eval (l r : A →ₗ[k] Module.End k M)
    (Ψ : Module.Dual k (SemiDirectProd (dualAct l) (dualAct l - dualAct r)))
    (ξ : Module.Dual k M) :
    ξ (dualCompM l r Ψ) = Ψ (semiDirectInr l r ξ) := by
  have h : (Module.evalEquiv k M) (dualCompM l r Ψ) = Ψ.comp (semiDirectInr l r) :=
    (Module.evalEquiv k M).apply_symm_apply _
  exact LinearMap.congr_fun h ξ

private theorem rSharp_relativeRotaTensor (l r : A →ₗ[k] Module.End k M) (P : M →ₗ[k] A)
    (Ψ : Module.Dual k (SemiDirectProd (dualAct l) (dualAct l - dualAct r))) :
    rSharp (relativeRotaTensor l r P) Ψ =
      semiDirectInl l r (P (dualCompM l r Ψ)) +
        semiDirectInr l r ((dualCompA l r Ψ).comp P) := by
  let b := Module.finBasis k M
  rw [relativeRotaTensor_eq_sum_basis l r P b, rSharp_sum]
  simp only [rSharp_add, LinearMap.add_apply, rSharp_tmul, Finset.sum_add_distrib]
  have h1 : ∑ i, Ψ (semiDirectInl l r (P (b i))) • semiDirectInr l r (b.coord i) =
      semiDirectInr l r ((dualCompA l r Ψ).comp P) := by
    have hsm : ∑ i, Ψ (semiDirectInl l r (P (b i))) • semiDirectInr l r (b.coord i) =
        semiDirectInr l r (∑ i, Ψ (semiDirectInl l r (P (b i))) • b.coord i) := by
      simp only [map_sum, map_smul]
    rw [hsm]
    refine congrArg (semiDirectInr l r) (b.ext fun j ↦ ?_)
    simp [dualCompA, Finsupp.single_apply]
  have h2 : ∑ i, Ψ (semiDirectInr l r (b.coord i)) • semiDirectInl l r (P (b i)) =
      semiDirectInl l r (P (dualCompM l r Ψ)) := by
    simp only [← dualCompM_eval l r Ψ (b.coord _), ← map_smul, ← map_sum]
    refine congrArg ((semiDirectInl l r).comp P) ?_
    simp [Module.Basis.coord_apply]
  rw [h1, h2, add_comm]

private theorem dualCompM_coregLeft (l r : A →ₗ[k] Module.End k M) (P : M →ₗ[k] A)
    (Ψ₁ Ψ₂ : Module.Dual k (SemiDirectProd (dualAct l) (dualAct l - dualAct r))) :
    dualCompM l r (coregLeft k _ (rSharp (relativeRotaTensor l r P) Ψ₁) Ψ₂) =
      l (P (dualCompM l r Ψ₁)) (dualCompM l r Ψ₂) := by
  apply (Module.evalEquiv k M).injective
  ext ξ
  have hl : (Module.evalEquiv k M) (dualCompM l r
      (coregLeft k _ (rSharp (relativeRotaTensor l r P) Ψ₁) Ψ₂)) ξ =
      ξ (dualCompM l r (coregLeft k _ (rSharp (relativeRotaTensor l r P) Ψ₁) Ψ₂)) := rfl
  have hr : (Module.evalEquiv k M) (l (P (dualCompM l r Ψ₁)) (dualCompM l r Ψ₂)) ξ =
      ξ (l (P (dualCompM l r Ψ₁)) (dualCompM l r Ψ₂)) := rfl
  rw [hl, hr, dualCompM_eval]
  simp only [coregLeft_apply, rSharp_relativeRotaTensor, add_mul, semiDirectInl_mul_inr,
    semiDirectInr_mul, add_zero]
  rw [← dualCompM_eval l r Ψ₂ (dualAct l (P (dualCompM l r Ψ₁)) ξ), dualAct_apply]

private theorem dualCompM_coregRight (l r : A →ₗ[k] Module.End k M) (P : M →ₗ[k] A)
    (Ψ₁ Ψ₂ : Module.Dual k (SemiDirectProd (dualAct l) (dualAct l - dualAct r))) :
    dualCompM l r (coregRight k _ (rSharp (relativeRotaTensor l r P) Ψ₂) Ψ₁) =
      r (P (dualCompM l r Ψ₂)) (dualCompM l r Ψ₁) := by
  apply (Module.evalEquiv k M).injective
  ext ξ
  have hl : (Module.evalEquiv k M) (dualCompM l r
      (coregRight k _ (rSharp (relativeRotaTensor l r P) Ψ₂) Ψ₁)) ξ =
      ξ (dualCompM l r (coregRight k _ (rSharp (relativeRotaTensor l r P) Ψ₂) Ψ₁)) := rfl
  have hr : (Module.evalEquiv k M) (r (P (dualCompM l r Ψ₂)) (dualCompM l r Ψ₁)) ξ =
      ξ (r (P (dualCompM l r Ψ₂)) (dualCompM l r Ψ₁)) := rfl
  rw [hl, hr, dualCompM_eval]
  simp only [coregRight_apply, rSharp_relativeRotaTensor, add_mul, mul_add,
    semiDirectInl_mul_inr, semiDirectInr_mul_inl, semiDirectInr_mul, add_zero]
  rw [← map_sub, ← dualCompM_eval l r Ψ₁]
  simp [dualAct_apply]

private theorem dualCompA_coreg_eq (l r : A →ₗ[k] Module.End k M) (P : M →ₗ[k] A)
    (hP : IsRelativeRotaBaxter l r P)
    (Ψ₁ Ψ₂ : Module.Dual k (SemiDirectProd (dualAct l) (dualAct l - dualAct r))) (m : M) :
    (dualCompA l r (coregLeft k _ (rSharp (relativeRotaTensor l r P) Ψ₁) Ψ₂ +
        coregRight k _ (rSharp (relativeRotaTensor l r P) Ψ₂) Ψ₁)).comp P m =
      (dualAct l (P (dualCompM l r Ψ₁)) ((dualCompA l r Ψ₂).comp P) +
        (dualAct l - dualAct r) (P (dualCompM l r Ψ₂)) ((dualCompA l r Ψ₁).comp P)) m := by
  simp only [dualCompA, LinearMap.comp_apply, LinearMap.add_apply, coregLeft_apply,
    coregRight_apply, rSharp_relativeRotaTensor, semiDirectInl_mul,
    semiDirectInr_mul_inl, semiDirectInl_mul_inr, map_add, map_sub, ← dualCompM_eval,
    LinearMap.sub_apply, dualAct_apply]
  have hrb1 := hP (dualCompM l r Ψ₁) m
  have hrb2 := hP (dualCompM l r Ψ₂) m
  have hrb3 := hP m (dualCompM l r Ψ₂)
  change P (dualCompM l r Ψ₁) * P m =
    P (l (P (dualCompM l r Ψ₁)) m + r (P m) (dualCompM l r Ψ₁)) at hrb1
  change P (dualCompM l r Ψ₂) * P m =
    P (l (P (dualCompM l r Ψ₂)) m + r (P m) (dualCompM l r Ψ₂)) at hrb2
  change P m * P (dualCompM l r Ψ₂) =
    P (l (P m) (dualCompM l r Ψ₂) + r (P (dualCompM l r Ψ₂)) m) at hrb3
  rw [hrb1, hrb2, hrb3]
  simp only [map_add]
  ring

private theorem semiDirect_rSharp_mul (l r : A →ₗ[k] Module.End k M) (P : M →ₗ[k] A)
    (Ψ₁ Ψ₂ : Module.Dual k (SemiDirectProd (dualAct l) (dualAct l - dualAct r))) :
    rSharp (relativeRotaTensor l r P) Ψ₁ * rSharp (relativeRotaTensor l r P) Ψ₂ =
      semiDirectInl l r (P (dualCompM l r Ψ₁) * P (dualCompM l r Ψ₂)) +
        (semiDirectInr l r (dualAct l (P (dualCompM l r Ψ₁)) ((dualCompA l r Ψ₂).comp P)) +
          semiDirectInr l r
            ((dualAct l - dualAct r) (P (dualCompM l r Ψ₂)) ((dualCompA l r Ψ₁).comp P))) := by
  have hr1 := rSharp_relativeRotaTensor l r P Ψ₁
  have hr2 := rSharp_relativeRotaTensor l r P Ψ₂
  rw [hr1, hr2, add_mul, mul_add, mul_add, semiDirectInl_mul, semiDirectInl_mul_inr,
    semiDirectInr_mul_inl, semiDirectInr_mul, add_zero, add_assoc]

private theorem isRelativeRotaBaxter_of_rSharp_semiDirect (l r : A →ₗ[k] Module.End k M)
    (P : M →ₗ[k] A)
    (h : IsRelativeRotaBaxter (coregLeft k (SemiDirectProd (dualAct l) (dualAct l - dualAct r)))
      (coregRight k (SemiDirectProd (dualAct l) (dualAct l - dualAct r)))
      (rSharp (relativeRotaTensor l r P))) :
    IsRelativeRotaBaxter l r P := fun m₁ m₂ ↦ by
  let Ψ₁ : Module.Dual k (SemiDirectProd (dualAct l) (dualAct l - dualAct r)) :=
    { toFun := fun z ↦ (BilAlg.toVal _ z).2 m₁
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  let Ψ₂ : Module.Dual k (SemiDirectProd (dualAct l) (dualAct l - dualAct r)) :=
    { toFun := fun z ↦ (BilAlg.toVal _ z).2 m₂
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hm1 : dualCompM l r Ψ₁ = m₁ := by
    apply (Module.evalEquiv k M).injective
    ext ξ
    have hL : (Module.evalEquiv k M) (dualCompM l r Ψ₁) ξ = ξ (dualCompM l r Ψ₁) := rfl
    rw [hL, dualCompM_eval]
    simp [Ψ₁, semiDirectInr]
  have hm2 : dualCompM l r Ψ₂ = m₂ := by
    apply (Module.evalEquiv k M).injective
    ext ξ
    have hL : (Module.evalEquiv k M) (dualCompM l r Ψ₂) ξ = ξ (dualCompM l r Ψ₂) := rfl
    rw [hL, dualCompM_eval]
    simp [Ψ₂, semiDirectInr]
  have hfst : ∀ (a : A) (ξ : Module.Dual k M),
      (BilAlg.toVal _ (semiDirectInl l r a + semiDirectInr l r ξ)).1 = a := fun a ξ ↦ by
    rw [map_add, Prod.fst_add, fst_toVal_semiDirectInl, fst_toVal_semiDirectInr, add_zero]
  have h1 := congrArg (fun z ↦ (BilAlg.toVal _ z).1) (h Ψ₁ Ψ₂)
  have hmul := semiDirect_rSharp_mul l r P Ψ₁ Ψ₂
  have hrhs := rSharp_relativeRotaTensor l r P
    (coregLeft k _ (rSharp (relativeRotaTensor l r P) Ψ₁) Ψ₂ +
      coregRight k _ (rSharp (relativeRotaTensor l r P) Ψ₂) Ψ₁)
  rw [hmul, hrhs, ← (semiDirectInr l r).map_add, hfst, hfst, dualCompM_add,
    dualCompM_coregLeft, dualCompM_coregRight, hm1, hm2] at h1
  exact h1

private theorem isRelativeRotaBaxter_rSharp_semiDirect (l r : A →ₗ[k] Module.End k M)
    (P : M →ₗ[k] A) (h : IsRelativeRotaBaxter l r P) :
    IsRelativeRotaBaxter (coregLeft k (SemiDirectProd (dualAct l) (dualAct l - dualAct r)))
      (coregRight k (SemiDirectProd (dualAct l) (dualAct l - dualAct r)))
      (rSharp (relativeRotaTensor l r P)) := fun Ψ₁ Ψ₂ ↦ by
  let Φ : Module.Dual k (SemiDirectProd (dualAct l) (dualAct l - dualAct r)) :=
    coregLeft k (SemiDirectProd (dualAct l) (dualAct l - dualAct r))
        (rSharp (relativeRotaTensor l r P) Ψ₁) Ψ₂ +
      coregRight k (SemiDirectProd (dualAct l) (dualAct l - dualAct r))
        (rSharp (relativeRotaTensor l r P) Ψ₂) Ψ₁
  have hA : P (dualCompM l r Ψ₁) * P (dualCompM l r Ψ₂) = P (dualCompM l r Φ) := by
    dsimp only [Φ]
    rw [dualCompM_add, dualCompM_coregLeft, dualCompM_coregRight]
    exact h (dualCompM l r Ψ₁) (dualCompM l r Ψ₂)
  have hM : dualAct l (P (dualCompM l r Ψ₁)) ((dualCompA l r Ψ₂).comp P) +
        (dualAct l - dualAct r) (P (dualCompM l r Ψ₂)) ((dualCompA l r Ψ₁).comp P) =
      (dualCompA l r Φ).comp P :=
    LinearMap.ext fun m ↦ (dualCompA_coreg_eq l r P h Ψ₁ Ψ₂ m).symm
  have hinl : semiDirectInl l r (P (dualCompM l r Ψ₁) * P (dualCompM l r Ψ₂)) =
      semiDirectInl l r (P (dualCompM l r Φ)) := congrArg (semiDirectInl l r) hA
  have hinr : semiDirectInr l r (dualAct l (P (dualCompM l r Ψ₁)) ((dualCompA l r Ψ₂).comp P)) +
        semiDirectInr l r
          ((dualAct l - dualAct r) (P (dualCompM l r Ψ₂)) ((dualCompA l r Ψ₁).comp P)) =
      semiDirectInr l r ((dualCompA l r Φ).comp P) :=
    ((semiDirectInr l r).map_add _ _).symm.trans (congrArg (semiDirectInr l r) hM)
  have hsum :
      semiDirectInl l r (P (dualCompM l r Ψ₁) * P (dualCompM l r Ψ₂)) +
        (semiDirectInr l r (dualAct l (P (dualCompM l r Ψ₁)) ((dualCompA l r Ψ₂).comp P)) +
          semiDirectInr l r
            ((dualAct l - dualAct r) (P (dualCompM l r Ψ₂)) ((dualCompA l r Ψ₁).comp P))) =
      semiDirectInl l r (P (dualCompM l r Φ)) +
        semiDirectInr l r ((dualCompA l r Φ).comp P) := by
    rw [hinl, hinr]
  exact (semiDirect_rSharp_mul l r P Ψ₁ Ψ₂).trans
    (hsum.trans (rSharp_relativeRotaTensor l r P Φ).symm)

/-- For a finite-dimensional bimodule $(M, \mathfrak{l}, \mathfrak{r})$ over an anti-Leibniz
algebra $(A, \cdot)$ and a linear map $P : M \to_k A$, the symmetric $2$-tensor
$r = P + P^\tau \in (A \ltimes M^*) \otimes_k (A \ltimes M^*)$ is a solution of the aLYBE in
$A \ltimes_{(\mathfrak{l}^*, \mathfrak{l}^* - \mathfrak{r}^*)} M^*$ if and only if $P$ is a
relative Rota-Baxter operator of $(A, \cdot)$ associated to $(M, \mathfrak{l}, \mathfrak{r})$. -/
theorem isALYBESolution_relativeRotaTensor_iff (l r : A →ₗ[k] Module.End k M)
    [IsAntiLeibnizBimodule k A M l r] (P : M →ₗ[k] A) :
    IsALYBESolution (relativeRotaTensor l r P) ↔ IsRelativeRotaBaxter l r P := by
  rw [isALYBESolution_iff_isRelativeRotaBaxter_of_symmetric
    (isSymmetricTensor_relativeRotaTensor l r P)]
  exact ⟨isRelativeRotaBaxter_of_rSharp_semiDirect l r P,
    isRelativeRotaBaxter_rSharp_semiDirect l r P⟩

/-- If $P : M \to_k A$ is a relative Rota-Baxter operator, then $(A \ltimes M^*, \Delta_r)$ with
$r = P + P^\tau$ is a triangular anti-Leibniz bialgebra. -/
theorem isTriangular_relativeRotaTensor_of_isRelativeRotaBaxter
    (l r : A →ₗ[k] Module.End k M) [IsAntiLeibnizBimodule k A M l r] {P : M →ₗ[k] A}
    (hP : IsRelativeRotaBaxter l r P) :
    IsTriangular (relativeRotaTensor l r P) :=
  ⟨(isALYBESolution_relativeRotaTensor_iff l r P).mpr hP,
    isSymmetricTensor_relativeRotaTensor l r P⟩

/-- If $P : M \to_k A$ is a relative Rota-Baxter operator, then
$(A \ltimes M^*, \Delta_{P + P^\tau})$ is an anti-Leibniz bialgebra. -/
theorem isAntiLeibnizBialgebra_semiDirect_of_isRelativeRotaBaxter
    (l r : A →ₗ[k] Module.End k M) [IsAntiLeibnizBimodule k A M l r] {P : M →ₗ[k] A}
    (hP : IsRelativeRotaBaxter l r P) :
    IsAntiLeibnizBialgebra (coboundaryComul (relativeRotaTensor l r P)) :=
  (isTriangular_relativeRotaTensor_of_isRelativeRotaBaxter l r hP).isAntiLeibnizBialgebra

end FiniteMod

end RelativeRotaTriangular

/-! ### Counterexample to the printed formulas in Corollary 3.18 -/

private def cor318MulVec (u v : Fin 5 → ℚ) : Fin 5 → ℚ
  | 0 => u 4 * v 1 - u 3 * v 2
  | 1 => -(u 0 * v 4) - u 1 * v 2 - u 4 * v 0
  | 2 => u 0 * v 3 + u 1 * v 1 + u 3 * v 0
  | 3 => -(u 0 * v 2)
  | 4 => u 0 * v 1

private def cor318Bil :
    ((Fin 5 → ℚ) × (Fin 5 → ℚ)) →ₗ[ℚ]
      ((Fin 5 → ℚ) × (Fin 5 → ℚ)) →ₗ[ℚ]
      ((Fin 5 → ℚ) × (Fin 5 → ℚ)) :=
  LinearMap.mk₂ ℚ (fun x y ↦ (0, cor318MulVec x.1 y.1))
    (fun _ _ _ ↦ Prod.ext (add_zero 0).symm
      (by ext i; fin_cases i <;> simp [cor318MulVec] <;> ring))
    (fun _ _ _ ↦ Prod.ext (smul_zero _).symm
      (by ext i; fin_cases i <;> simp [cor318MulVec] <;> ring))
    (fun _ _ _ ↦ Prod.ext (add_zero 0).symm
      (by ext i; fin_cases i <;> simp [cor318MulVec] <;> ring))
    (fun _ _ _ ↦ Prod.ext (smul_zero _).symm
      (by ext i; fin_cases i <;> simp [cor318MulVec] <;> ring))

private def cor318Form : BilAlg cor318Bil →ₗ[ℚ] BilAlg cor318Bil →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ
    (fun x y ↦ ∑ i : Fin 5,
      ((BilAlg.toVal cor318Bil x).2 i * (BilAlg.toVal cor318Bil y).1 i -
       (BilAlg.toVal cor318Bil y).2 i * (BilAlg.toVal cor318Bil x).1 i))
    (fun _ _ _ ↦ by
      simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring)
    (fun _ _ _ ↦ by
      simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring)
    (fun _ _ _ ↦ by
      simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring)
    (fun _ _ _ ↦ by
      simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring)

/-- Counterexample showing that on a $10$-dimensional $2$-step nilpotent anti-Leibniz algebra
$D = \mathbb{Q}^5 \oplus (\mathbb{Q}^5)^*$ over $\mathbb{Q}$ equipped with its canonical
nondegenerate skew-symmetric invariant bilinear form `cor318Form`, the tensor
$r = -f_0 \otimes e_1 + e_3 \otimes f_1 + e_4 \otimes f_2$ satisfies **both**
`IsInvariantTensor r` and `IsALYBESolution r`, while:
1. The intermediate proof step at `antLeib.tex:1483`,
   $R_r(a_1 R_r(a_2)) = r^\sharp(\mathbf{l}_A^*(r^\sharp(\varphi(a_1)))(\varphi(a_2)))$, fails at
   $(a_1, a_2) = (e_0, e_0)$;
2. The literal printed equivalence of Corollary 3.18 (`\label{cor:inv-solu}`, `antLeib.tex`,
   lines 1468–1469),
   $R_r(a_1) R_r(a_1) = R_r(R_r(a_1) a_2 + a_1 R_r(a_2) - a_1 R_r(a_2) +
   a_1 \tau(r)^\sharp(\varphi(a_2)))$, fails at $(a_1, a_2) = (e_0, 0)$. -/
theorem cor_3_18_printed_eq_counterexample :
    ∃ (D : Type) (_ : AntiLeibnizRing D) (_ : AntiLeibnizAlgebra ℚ D) (_ : FiniteDimensional ℚ D)
      (B : D →ₗ[ℚ] D →ₗ[ℚ] ℚ),
      IsNondegenerateForm B ∧ IsSkewSymmetricForm B ∧ IsInvariantForm B ∧
      (∃ r : D ⊗[ℚ] D, IsInvariantTensor r ∧
        ∃ a₁ a₂ : D, rotaOp B r (a₁ * rotaOp B r a₂) ≠
          rSharp r (coregLeft ℚ D (rSharp r (B a₁)) (B a₂))) ∧
      (∃ r : D ⊗[ℚ] D, IsInvariantTensor r ∧ IsALYBESolution r ∧
        ∃ a₁ a₂ : D, rotaOp B r a₁ * rotaOp B r a₁ ≠
          rotaOp B r (rotaOp B r a₁ * a₂ + a₁ * rotaOp B r a₂ - a₁ * rotaOp B r a₂ +
            a₁ * rSharp (TensorProduct.comm ℚ D D r) (B a₂))) := by
  let D := BilAlg cor318Bil
  let _ : IsAntiLeibnizMul cor318Bil := ⟨fun x y z ↦ by
    have h0 : cor318Bil (cor318Bil x y) z = 0 :=
      Prod.ext rfl (by ext i; fin_cases i <;> simp [cor318Bil, cor318MulVec])
    have h1 : cor318Bil x (cor318Bil y z) = 0 :=
      Prod.ext rfl (by ext i; fin_cases i <;> simp [cor318Bil, cor318MulVec])
    have h2 : cor318Bil y (cor318Bil x z) = 0 :=
      Prod.ext rfl (by ext i; fin_cases i <;> simp [cor318Bil, cor318MulVec])
    rw [h1, h0, h2, add_zero, add_zero]⟩
  let B : D →ₗ[ℚ] D →ₗ[ℚ] ℚ := cor318Form
  let e : Fin 5 → D := fun i ↦ BilAlg.ofVal cor318Bil (Pi.single i 1, 0)
  let f : Fin 5 → D := fun i ↦ BilAlg.ofVal cor318Bil (0, Pi.single i 1)
  have hB_eval : ∀ x y : D, B x y = ∑ i : Fin 5,
      ((BilAlg.toVal cor318Bil x).2 i * (BilAlg.toVal cor318Bil y).1 i -
       (BilAlg.toVal cor318Bil y).2 i * (BilAlg.toVal cor318Bil x).1 i) := fun _ _ ↦ rfl
  have hskew : IsSkewSymmetricForm B := fun x y ↦ by
    rw [hB_eval, hB_eval, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    ring
  have hnd : IsNondegenerateForm B := fun x hx ↦ by
    apply (BilAlg.toVal cor318Bil).injective
    ext i
    · have hxi := hx (f i)
      rw [hB_eval] at hxi
      have hval : (BilAlg.toVal cor318Bil (f i)).1 = 0 := rfl
      have hval2 : (BilAlg.toVal cor318Bil (f i)).2 = Pi.single i 1 := rfl
      simp only [hval, hval2, Pi.zero_apply, mul_zero, zero_sub, Finset.sum_neg_distrib,
        neg_eq_zero, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hxi
      exact hxi
    · have hxi := hx (e i)
      rw [hB_eval] at hxi
      have hval : (BilAlg.toVal cor318Bil (e i)).1 = Pi.single i 1 := rfl
      have hval2 : (BilAlg.toVal cor318Bil (e i)).2 = 0 := rfl
      simp only [hval, hval2, Pi.zero_apply, zero_mul, sub_zero, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hxi
      exact hxi
  have hinvB : IsInvariantForm B := fun x y z ↦ by
    rw [hB_eval, hB_eval]
    have hm1 : BilAlg.toVal cor318Bil (x * y) =
        (0, cor318MulVec (BilAlg.toVal cor318Bil x).1 (BilAlg.toVal cor318Bil y).1) := rfl
    have hm2 : BilAlg.toVal cor318Bil (y * z - z * y) =
        (0, cor318MulVec (BilAlg.toVal cor318Bil y).1 (BilAlg.toVal cor318Bil z).1 -
            cor318MulVec (BilAlg.toVal cor318Bil z).1 (BilAlg.toVal cor318Bil y).1) :=
      Prod.ext (sub_zero 0) rfl
    simp only [hm1, hm2, Pi.zero_apply, mul_zero, zero_sub, Pi.sub_apply]
    simp only [Fin.sum_univ_five, cor318MulVec]
    ring
  have hx_decomp : ∀ x : D, x =
      (∑ i : Fin 5, (BilAlg.toVal cor318Bil x).1 i • e i) +
      (∑ i : Fin 5, (BilAlg.toVal cor318Bil x).2 i • f i) := fun x ↦ by
    apply (BilAlg.toVal cor318Bil).injective
    ext k <;> fin_cases k <;> simp [e, f, Fin.sum_univ_five]
  have hmul_val : ∀ x y : D, BilAlg.toVal cor318Bil (x * y) =
      (0, cor318MulVec (BilAlg.toVal cor318Bil x).1 (BilAlg.toVal cor318Bil y).1) :=
    fun _ _ ↦ rfl
  have hf_mul_left : ∀ (i : Fin 5) (y : D), f i * y = 0 := fun i y ↦
    (BilAlg.toVal cor318Bil).injective <| by
      rw [hmul_val]
      exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [f, cor318MulVec]
  have hf_mul_right : ∀ (x : D) (i : Fin 5), x * f i = 0 := fun x i ↦
    (BilAlg.toVal cor318Bil).injective <| by
      rw [hmul_val]
      exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [f, cor318MulVec]
  have he01 : e 0 * e 1 = f 4 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, f, cor318MulVec]
  have he10 : e 1 * e 0 = 0 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, cor318MulVec]
  have he11 : e 1 * e 1 = f 2 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, f, cor318MulVec]
  have he12 : e 1 * e 2 = -f 1 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, f, cor318MulVec]
  have he13 : e 1 * e 3 = 0 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, cor318MulVec]
  have he14 : e 1 * e 4 = 0 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, cor318MulVec]
  have he30 : e 3 * e 0 = f 2 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, f, cor318MulVec]
  have he03 : e 0 * e 3 = f 2 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, f, cor318MulVec]
  have he31 : e 3 * e 1 = 0 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, cor318MulVec]
  have he32 : e 3 * e 2 = -f 0 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, f, cor318MulVec]
  have he23 : e 2 * e 3 = 0 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, cor318MulVec]
  have he33 : e 3 * e 3 = 0 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, cor318MulVec]
  have he34 : e 3 * e 4 = 0 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, cor318MulVec]
  have he40 : e 4 * e 0 = -f 1 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, f, cor318MulVec]
  have he04 : e 0 * e 4 = -f 1 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, f, cor318MulVec]
  have he41 : e 4 * e 1 = f 0 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, f, cor318MulVec]
  have he42 : e 4 * e 2 = 0 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, cor318MulVec]
  have he24 : e 2 * e 4 = 0 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, cor318MulVec]
  have he43 : e 4 * e 3 = 0 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, cor318MulVec]
  have he44 : e 4 * e 4 = 0 := (BilAlg.toVal cor318Bil).injective <| by
    rw [hmul_val]; exact Prod.ext rfl <| by ext k; fin_cases k <;> simp [e, cor318MulVec]
  have hBee : ∀ i j : Fin 5, B (e i) (e j) = 0 := fun i j ↦ by
    rw [hB_eval]
    have h2i : (BilAlg.toVal cor318Bil (e i)).2 = 0 := rfl
    have h2j : (BilAlg.toVal cor318Bil (e j)).2 = 0 := rfl
    simp [h2i, h2j]
  have hBff : ∀ i j : Fin 5, B (f i) (f j) = 0 := fun i j ↦ by
    rw [hB_eval]
    have h1i : (BilAlg.toVal cor318Bil (f i)).1 = 0 := rfl
    have h1j : (BilAlg.toVal cor318Bil (f j)).1 = 0 := rfl
    simp [h1i, h1j]
  have hBef : ∀ i j : Fin 5, B (e i) (f j) = if i = j then -1 else 0 := fun i j ↦ by
    rw [hB_eval]
    have h1i : (BilAlg.toVal cor318Bil (e i)).1 = Pi.single i 1 := rfl
    have h2i : (BilAlg.toVal cor318Bil (e i)).2 = 0 := rfl
    have h1j : (BilAlg.toVal cor318Bil (f j)).1 = 0 := rfl
    have h2j : (BilAlg.toVal cor318Bil (f j)).2 = Pi.single j 1 := rfl
    simp only [h1i, h2i, h1j, h2j, Pi.zero_apply, zero_mul, zero_sub, Finset.sum_neg_distrib]
    by_cases h : i = j
    · subst h; simp [Pi.single_apply]
    · simp [Pi.single_apply, h]
  have hBfe : ∀ i j : Fin 5, B (f i) (e j) = if i = j then 1 else 0 := fun i j ↦ by
    rw [hskew (f i) (e j), hBef j i]
    by_cases h : i = j <;> simp [h, eq_comm]
  let r : D ⊗[ℚ] D := -(f 0 ⊗ₜ[ℚ] e 1) + e 3 ⊗ₜ[ℚ] f 1 + e 4 ⊗ₜ[ℚ] f 2
  have hinv_r : IsInvariantTensor r := by
    have hcom_e : ∀ j : Fin 5, coboundaryComul r (e j) = 0 := fun j ↦ by
      have hcom : coboundaryComul r (e j) =
          -(coboundaryComul (f 0 ⊗ₜ[ℚ] e 1) (e j)) +
            coboundaryComul (e 3 ⊗ₜ[ℚ] f 1) (e j) +
            coboundaryComul (e 4 ⊗ₜ[ℚ] f 2) (e j) := by
        simp only [r, coboundaryComul_add, coboundaryComul_neg, LinearMap.add_apply,
          LinearMap.neg_apply]
      rw [hcom]
      fin_cases j <;> simp [coboundaryComul_tmul, hf_mul_left, hf_mul_right,
        he10, he11, he12, he13, he14, he30, he03, he31, he32, he23, he33, he34,
        he40, he04, he41, he42, he24, he43, he44, TensorProduct.tmul_neg,
        TensorProduct.neg_tmul]
    have hcom_f : ∀ j : Fin 5, coboundaryComul r (f j) = 0 := fun j ↦ by
      simp [r, coboundaryComul_add, coboundaryComul_neg, coboundaryComul_tmul,
        hf_mul_left, hf_mul_right]
    intro x
    conv_lhs => rw [hx_decomp x]
    simp only [map_add, map_sum, map_smul, hcom_e, hcom_f, smul_zero, Finset.sum_const_zero,
      add_zero]
  have halybe_r : IsALYBESolution r := by
    change alybeBil r r = 0
    dsimp only [r]
    simp only [map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply, alybeBil_tmul,
      hf_mul_left, hf_mul_right, he11, he13, he31, he14, he41, he33, he34, he43, he44,
      sub_self, sub_zero, zero_sub, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      neg_neg, add_zero]
    abel
  have hRe0 : rotaOp B r (e 0) = e 1 := by
    simp [rotaOp_apply, r, rSharp_add, rSharp_neg, rSharp_tmul, hBee, hBef]
  have hRf4 : rotaOp B r (f 4) = f 2 := by
    simp [rotaOp_apply, r, rSharp_add, rSharp_neg, rSharp_tmul, hBff, hBfe]
  have hf2_ne : f 2 ≠ 0 := fun h ↦ by
    have hB := congrArg (fun z ↦ B z (e 2)) h
    rw [hBfe 2 2] at hB
    simp at hB
  refine ⟨D, inferInstance, inferInstance, inferInstance, B, hnd, hskew, hinvB, ?_, ?_⟩
  · refine ⟨r, hinv_r, e 0, e 0, ?_⟩
    have hL : rotaOp B r (e 0 * rotaOp B r (e 0)) = f 2 := by
      rw [hRe0, he01, hRf4]
    have hR : rSharp r (coregLeft ℚ D (rSharp r (B (e 0))) (B (e 0))) = 0 := by
      have hLmap : coregLeft ℚ D (rSharp r (B (e 0))) (B (e 0)) = B (rotaOp B r (e 0) * e 0) :=
        LinearMap.ext fun z ↦ by
          simp only [coregLeft_apply, rotaOp_apply]
          exact (hinvB.mul_swap_left hskew (rSharp r (B (e 0))) (e 0) z).symm
      rw [hLmap, hRe0, he10, map_zero, map_zero]
    rw [hL, hR]
    exact hf2_ne
  · refine ⟨r, hinv_r, halybe_r, e 0, 0, ?_⟩
    rw [hRe0, he11]
    simp only [map_zero, mul_zero, add_zero, sub_zero]
    exact hf2_ne

end Papers.arxiv_2412_20028
