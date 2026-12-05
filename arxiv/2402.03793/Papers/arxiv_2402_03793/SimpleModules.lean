module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanu Bera, Sugata Mandal, Soumendu Nandy,
   "Quantum Heisenberg Enveloping Algebra", arXiv:2402.03793, https://arxiv.org/abs/2402.03793.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2402_03793.Defs
public import Papers.arxiv_2402_03793.SimpleModuleHelpers

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# Construction of Simple $\mathcal{H}_{p,q}$-Modules of Types $\mathcal{V}_1$ and $\mathcal{V}_2$

This module formalizes Subsections 5.1 and 5.2 of Bera, Mandal, and Nandy (*Quantum Heisenberg
Enveloping Algebras at roots of unity*, `arXiv:2402.03793v1`) in Lean with standard axioms:
- Construction, $\theta$-action, dimension $\mathrm{lcm}(m, n)$, simplicity (Theorem 5.1), and
  generator torsion/torsionfreeness of $\mathcal{V}_1(\mu, \lambda, \gamma)$
  (`qhV1`).
- Construction, $\theta$-action, dimension $\mathrm{lcm}(m, n)$, simplicity (Theorem 5.2), and
  generator torsion/torsionfreeness of $\mathcal{V}_2(\mu, \lambda)$ (`qhV2`).
-/

public noncomputable section

namespace Papers.arxiv_2402_03793

/-! ### 1. Simple modules of type $\mathcal{V}_1(\mu, \lambda, \gamma)$ (Subsection 5.1) -/

section V1

/-- Right $\mathcal{H}_{p,q}$-module $\mathcal{V}_1(\mu, \lambda, \gamma)$ of dimension
$\mathrm{lcm}(m, n)$ (Subsection 5.1). -/
@[ext] structure qhV1 {k : Type*} [Field k] {p q : k} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n)
    (hpq : p * q ≠ 1) (μ lam γ : k) (hμ : μ ≠ 0) : Type _ where
  /-- Coordinate vector on `Fin (Nat.lcm m n)`. -/
  toFun : Fin (Nat.lcm m n) → k

section V1Inst
variable {k : Type*} [Field k] {p q : k} {m n : ℕ}
  {hm : 0 < m} {hn : 0 < n} {hp : IsPrimitiveRoot p m} {hq : IsPrimitiveRoot q n}
  {hpq : p * q ≠ 1} {μ lam γ : k} {hμ : μ ≠ 0}

/-- Additive commutative group structure on `qhV1`. -/
instance instAddCommGroupQhV1 : AddCommGroup (qhV1 hm hn hp hq hpq μ lam γ hμ) :=
  Equiv.addCommGroup ⟨qhV1.toFun, qhV1.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- $k$-vector space structure on `qhV1`. -/
instance instModuleBaseQhV1 : Module k (qhV1 hm hn hp hq hpq μ lam γ hμ) :=
  AddEquiv.module k (Equiv.addEquiv ⟨qhV1.toFun, qhV1.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- Coordinate $k$-linear equivalence `qhV1 ≃ₗ[k] (Fin (Nat.lcm m n) → k)`. -/
@[expose] def qhV1.equivFun (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) (μ lam γ : k) (hμ : μ ≠ 0) :
    qhV1 hm hn hp hq hpq μ lam γ hμ ≃ₗ[k] (Fin (Nat.lcm m n) → k) where
  toFun := qhV1.toFun
  invFun := qhV1.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `qhV1.equivFun`. -/
@[simp] theorem qhV1_equivFun_apply (v : qhV1 hm hn hp hq hpq μ lam γ hμ) :
    qhV1.equivFun hm hn hp hq hpq μ lam γ hμ v = v.toFun := (rfl)

/-- Standard basis vector $v_i$ in `qhV1`. -/
def qhV1.vec (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n)
    (hpq : p * q ≠ 1) (μ lam γ : k) (hμ : μ ≠ 0) (i : Fin (Nat.lcm m n)) :
    qhV1 hm hn hp hq hpq μ lam γ hμ := ⟨Pi.single i 1⟩

/-- Coordinates of `qhV1.vec`. -/
@[simp] theorem qhV1_toFun_vec (i : Fin (Nat.lcm m n)) :
    (qhV1.vec hm hn hp hq hpq μ lam γ hμ i).toFun = Pi.single i 1 := (rfl)

/-- Equivalence inverse image of `Pi.single i 1` in `qhV1` is `qhV1.vec ... i`. -/
theorem qhV1_equivFun_symm_single (i : Fin (Nat.lcm m n)) :
    (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ).symm (Pi.single i 1) =
      qhV1.vec hm hn hp hq hpq μ lam γ hμ i :=
  (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ).injective (by simp)

/-- Standard basis vector `qhV1.vec ... i` is nonzero. -/
theorem qhV1_vec_ne_zero (i : Fin (Nat.lcm m n)) :
    qhV1.vec hm hn hp hq hpq μ lam γ hμ i ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v ↦ (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ v) i) h
  rw [qhV1_equivFun_apply, qhV1_toFun_vec, Pi.single_eq_same] at h0
  rw [map_zero, Pi.zero_apply] at h0; exact one_ne_zero h0

/-- Basis $\{v_i \mid 0 \le i < \mathrm{lcm}(m, n)\}$ of `qhV1`. -/
def qhV1.basis (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n)
    (hpq : p * q ≠ 1) (μ lam γ : k) (hμ : μ ≠ 0) :
    Module.Basis (Fin (Nat.lcm m n)) k (qhV1 hm hn hp hq hpq μ lam γ hμ) :=
  (Pi.basisFun k (Fin (Nat.lcm m n))).map (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ).symm

/-- Evaluation of `qhV1.basis` on `i`. -/
@[simp] theorem qhV1_basis_apply (i : Fin (Nat.lcm m n)) :
    qhV1.basis hm hn hp hq hpq μ lam γ hμ i = qhV1.vec hm hn hp hq hpq μ lam γ hμ i := by
  simp [qhV1.basis, Pi.basisFun_apply, qhV1_equivFun_symm_single]

/-- `FiniteDimensional k (qhV1 ...)` instance. -/
instance instFiniteDimensionalQhV1 : FiniteDimensional k (qhV1 hm hn hp hq hpq μ lam γ hμ) :=
  (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ).symm.finiteDimensional

/-- `qhV1` is nontrivial. -/
instance instNontrivialQhV1 : Nontrivial (qhV1 hm hn hp hq hpq μ lam γ hμ) :=
  ⟨⟨qhV1.vec hm hn hp hq hpq μ lam γ hμ ⟨0, Nat.lcm_pos hm hn⟩, 0,
    qhV1_vec_ne_zero ⟨0, Nat.lcm_pos hm hn⟩⟩⟩

/-- Dimension $\dim_k \mathcal{V}_1(\mu, \lambda, \gamma) = \mathrm{lcm}(m, n)$. -/
theorem qhV1_finrank (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) (μ lam γ : k) (hμ : μ ≠ 0) :
    Module.finrank k (qhV1 hm hn hp hq hpq μ lam γ hμ) = Nat.lcm m n := by
  rw [(qhV1.equivFun hm hn hp hq hpq μ lam γ hμ).finrank_eq, Module.finrank_fin_fun]

/-- Scalar coefficient in the $y$-action of `qhV1`. -/
def qhV1.yCoeff (p q μ lam γ : k) (i : ℕ) : k :=
  μ⁻¹ * (q⁻¹) ^ i * ((p * q * γ - (p * q) ^ i * lam) / (p * q - 1))

/-- Right action endomorphism of $x$ on `qhV1`. -/
def qhV1.endX : Module.End k (qhV1 hm hn hp hq hpq μ lam γ hμ) :=
  qhNextEnd (Nat.lcm_pos hm hn) (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ) (fun _ ↦ μ)

/-- Right action endomorphism of $y$ on `qhV1`. -/
def qhV1.endY : Module.End k (qhV1 hm hn hp hq hpq μ lam γ hμ) :=
  qhPrevEnd (Nat.lcm_pos hm hn) (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ)
    (fun i ↦ qhV1.yCoeff p q μ lam γ i.val)

/-- Right action endomorphism of $z$ on `qhV1`. -/
def qhV1.endZ : Module.End k (qhV1 hm hn hp hq hpq μ lam γ hμ) :=
  qhDiagEnd (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ) (fun i ↦ p ^ i.val * lam)

/-- Commutation $X Z = p^{-1} Z X$ on `qhV1`. -/
theorem qhV1_endXZ :
    (qhV1.endX (hm := hm) (hn := hn) (hp := hp) (hq := hq) (hpq := hpq)
      (μ := μ) (lam := lam) (γ := γ) (hμ := hμ)) ∘ₗ qhV1.endZ =
    p⁻¹ • (qhV1.endZ ∘ₗ qhV1.endX) := by
  refine qhNextEnd_comp_qhDiagEnd (Nat.lcm_pos hm hn) _ _ _ _ fun i ↦ ?_
  have hpi : p ^ (qhFinNext (Nat.lcm_pos hm hn) i).val = p ^ (i.val + 1) :=
    pow_mod_eq_of_pow_eq_one (pow_lcm_left_eq_one n hp) (i.val + 1)
  change μ * (p ^ i.val * lam) = p⁻¹ * (p ^ (qhFinNext (Nat.lcm_pos hm hn) i).val * lam * μ)
  rw [hpi, pow_succ']; field_simp [hp.ne_zero hm.ne']

/-- Commutation $Y Z = p Z Y$ on `qhV1`. -/
theorem qhV1_endYZ :
    (qhV1.endY (hm := hm) (hn := hn) (hp := hp) (hq := hq) (hpq := hpq)
      (μ := μ) (lam := lam) (γ := γ) (hμ := hμ)) ∘ₗ qhV1.endZ =
    p • (qhV1.endZ ∘ₗ qhV1.endY) := by
  refine qhPrevEnd_comp_qhDiagEnd (Nat.lcm_pos hm hn) _ _ _ _ fun i ↦ ?_
  have hpi : p * p ^ (qhFinPrev (Nat.lcm_pos hm hn) i).val = p ^ i.val := by
    have h1 : p ^ (qhFinNext (Nat.lcm_pos hm hn) (qhFinPrev (Nat.lcm_pos hm hn) i)).val =
        p ^ ((qhFinPrev (Nat.lcm_pos hm hn) i).val + 1) :=
      pow_mod_eq_of_pow_eq_one (pow_lcm_left_eq_one n hp) _
    rw [qhFinNext_qhFinPrev] at h1; rw [h1, pow_succ']
  change _ * (p ^ i.val * lam) = p * (p ^ (qhFinPrev (Nat.lcm_pos hm hn) i).val * lam * _)
  rw [← hpi]; ring

/-- Commutation $X Y - q Y X = Z$ on `qhV1`. -/
theorem qhV1_endXY :
    (qhV1.endX (hm := hm) (hn := hn) (hp := hp) (hq := hq) (hpq := hpq)
      (μ := μ) (lam := lam) (γ := γ) (hμ := hμ)) ∘ₗ qhV1.endY -
    q • (qhV1.endY ∘ₗ qhV1.endX) = qhV1.endZ := by
  have hpql : (p * q) ^ Nat.lcm m n = 1 := by
    rw [mul_pow, pow_lcm_left_eq_one n hp, pow_lcm_right_eq_one m hq, mul_one]
  refine qhNextEnd_comm_qhPrevEnd (Nat.lcm_pos hm hn) _ _ _ _ _ fun i ↦ ?_
  have hq_s : (q⁻¹) ^ (qhFinNext (Nat.lcm_pos hm hn) i).val = (q⁻¹) ^ (i.val + 1) :=
    inv_pow_mod_eq_of_pow_eq_one (pow_lcm_right_eq_one m hq) (i.val + 1)
  have hpq_s : (p * q) ^ (qhFinNext (Nat.lcm_pos hm hn) i).val = (p * q) ^ (i.val + 1) :=
    pow_mod_eq_of_pow_eq_one hpql (i.val + 1)
  change qhV1.yCoeff p q μ lam γ i.val * μ -
      q * (μ * qhV1.yCoeff p q μ lam γ (qhFinNext (Nat.lcm_pos hm hn) i).val) = p ^ i.val * lam
  simp only [qhV1.yCoeff, hq_s, hpq_s, pow_succ', inv_pow, mul_pow]
  field_simp [hμ, hp.ne_zero hm.ne', hq.ne_zero hn.ne', sub_ne_zero.mpr hpq]; ring

/-- Right $\mathcal{H}_{p,q}$-module structure on `qhV1` via `qhRightModuleOfEnd`. -/
@[instance_reducible] instance instModuleQhV1 :
    Module (QuantumHeisenberg k p q)ᵐᵒᵖ (qhV1 hm hn hp hq hpq μ lam γ hμ) :=
  qhRightModuleOfEnd
    (qhV1.endX (hm := hm) (hn := hn) (hp := hp) (hq := hq) (hpq := hpq)
      (μ := μ) (lam := lam) (γ := γ) (hμ := hμ))
    qhV1.endY qhV1.endZ qhV1_endXZ qhV1_endYZ qhV1_endXY

/-- Scalar tower compatibility between $k$ and $\mathcal{H}_{p,q}^{\mathrm{op}}$ on `qhV1`. -/
instance instIsScalarTowerQhV1 :
    IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ (qhV1 hm hn hp hq hpq μ lam γ hμ) :=
  qhRightScalarTowerOfEnd
    (qhV1.endX (hm := hm) (hn := hn) (hp := hp) (hq := hq) (hpq := hpq)
      (μ := μ) (lam := lam) (γ := γ) (hμ := hμ))
    qhV1.endY qhV1.endZ qhV1_endXZ qhV1_endYZ qhV1_endXY

/-- Right action of `qhZ` on basis vector $v_i$ in `qhV1`: $v_i z = p^i \lambda v_i$. -/
theorem qhV1_op_qhZ (i : Fin (Nat.lcm m n)) :
    MulOpposite.op (qhZ k p q) • qhV1.vec hm hn hp hq hpq μ lam γ hμ i =
      (p ^ (i : ℕ) * lam) • qhV1.vec hm hn hp hq hpq μ lam γ hμ i := by
  rw [qhRightModuleOfEnd_op_qhZ_smul, ← qhV1_equivFun_symm_single]; exact qhDiagEnd_vec _ _ i

/-- Right action of `qhX` on basis vector $v_i$ in `qhV1`: $v_i x = \mu v_{i + 1}$. -/
theorem qhV1_op_qhX (i : Fin (Nat.lcm m n)) :
    MulOpposite.op (qhX k p q) • qhV1.vec hm hn hp hq hpq μ lam γ hμ i =
      μ • qhV1.vec hm hn hp hq hpq μ lam γ hμ (qhFinNext (Nat.lcm_pos hm hn) i) := by
  rw [qhRightModuleOfEnd_op_qhX_smul, ← qhV1_equivFun_symm_single]
  exact qhNextEnd_vec (Nat.lcm_pos hm hn) _ _ i

/-- Right action of `qhY` on basis vector $v_i$ in `qhV1`. -/
theorem qhV1_op_qhY (i : Fin (Nat.lcm m n)) :
    MulOpposite.op (qhY k p q) • qhV1.vec hm hn hp hq hpq μ lam γ hμ i =
      (μ⁻¹ * (q⁻¹) ^ (i : ℕ) * ((p * q * γ - (p * q) ^ (i : ℕ) * lam) / (p * q - 1))) •
        qhV1.vec hm hn hp hq hpq μ lam γ hμ (qhFinPrev (Nat.lcm_pos hm hn) i) := by
  rw [qhRightModuleOfEnd_op_qhY_smul, ← qhV1_equivFun_symm_single]
  exact qhPrevEnd_vec (Nat.lcm_pos hm hn) _ _ i

/-- Right action of `qhTheta` on basis vector $v_i$ in `qhV1`:
$v_i \theta = q^{-i} \gamma v_i$. -/
@[simp] theorem qhV1_op_qhTheta (i : Fin (Nat.lcm m n)) :
    MulOpposite.op (qhTheta k p q) • qhV1.vec hm hn hp hq hpq μ lam γ hμ i =
      ((q⁻¹) ^ (i : ℕ) * γ) • qhV1.vec hm hn hp hq hpq μ lam γ hμ i := by
  have hpql : (p * q) ^ Nat.lcm m n = 1 := by
    rw [mul_pow, pow_lcm_left_eq_one n hp, pow_lcm_right_eq_one m hq, mul_one]
  have hq_s : (q⁻¹) ^ (qhFinNext (Nat.lcm_pos hm hn) i).val = (q⁻¹) ^ (i.val + 1) :=
    inv_pow_mod_eq_of_pow_eq_one (pow_lcm_right_eq_one m hq) (i.val + 1)
  have hpq_s : (p * q) ^ (qhFinNext (Nat.lcm_pos hm hn) i).val = (p * q) ^ (i.val + 1) :=
    pow_mod_eq_of_pow_eq_one hpql (i.val + 1)
  rw [op_qhTheta_smul, qhV1_op_qhY, qhV1_op_qhX, qh_op_smul_smul, qh_op_smul_smul,
    qhV1_op_qhX, qhV1_op_qhY, qhFinNext_qhFinPrev, qhFinPrev_qhFinNext]
  simp only [smul_smul, ← sub_smul]; congr 1
  simp only [hq_s, hpq_s, pow_succ', inv_pow, mul_pow]
  field_simp [hμ, hp.ne_zero hm.ne', hq.ne_zero hn.ne', sub_ne_zero.mpr hpq]; ring

/-- Theorem 5.1: $\mathcal{V}_1(\mu, \lambda, \gamma)$ is a simple right
$\mathcal{H}_{p,q}$-module. -/
theorem qhV1_isSimpleModule (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {μ lam γ : k} (hμ : μ ≠ 0)
    (hlam : lam ≠ 0) (hγ : γ ≠ 0) :
    IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ (qhV1 hm hn hp hq hpq μ lam γ hμ) :=
  isSimpleModule_of_cyclicNext (Nat.lcm_pos hm hn) (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ)
    (fun i ↦ p ^ i.val * lam) (fun i ↦ (q⁻¹) ^ i.val * γ) (qhX k p q) hμ
    (fun i ↦ by rw [qhV1_equivFun_symm_single, qhV1_op_qhZ])
    (fun i ↦ by rw [qhV1_equivFun_symm_single, qhV1_op_qhTheta])
    (fun _ _ hα hβ ↦
      sep_pow_pair_lcm hm hn hp hq (mul_right_cancel₀ hlam hα) (mul_right_cancel₀ hγ hβ))
    (fun i ↦ by rw [qhV1_equivFun_symm_single]; exact qhV1_op_qhX i)

/-- `qhV1` is $x$-torsionfree. -/
theorem qhV1_x_isElemRightTorsionFree (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {μ lam γ : k} (hμ : μ ≠ 0) :
    IsElemRightTorsionFree (qhX k p q) (qhV1 hm hn hp hq hpq μ lam γ hμ) :=
  isElemRightTorsionFree_of_injective fun u v h ↦
    qhNextEnd_injective (Nat.lcm_pos hm hn) (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ)
      (fun _ ↦ μ) (fun _ ↦ hμ)
      (by simpa only [qhRightModuleOfEnd_op_qhX_smul, qhV1.endX] using h)

/-- `qhV1` is $z$-torsionfree whenever $\lambda \neq 0$. -/
theorem qhV1_z_isElemRightTorsionFree (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {μ lam γ : k} (hμ : μ ≠ 0) (hlam : lam ≠ 0) :
    IsElemRightTorsionFree (qhZ k p q) (qhV1 hm hn hp hq hpq μ lam γ hμ) :=
  qhFin_diag_torsionFree (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ)
    (fun i ↦ p ^ i.val * lam) (fun i ↦ mul_ne_zero (pow_ne_zero _ (hp.ne_zero hm.ne')) hlam)
    (fun i ↦ by rw [qhV1_equivFun_symm_single, qhV1_op_qhZ])

/-- `qhV1` is $\theta$-torsionfree whenever $\gamma \neq 0$. -/
theorem qhV1_theta_isElemRightTorsionFree (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {μ lam γ : k} (hμ : μ ≠ 0) (hγ : γ ≠ 0) :
    IsElemRightTorsionFree (qhTheta k p q) (qhV1 hm hn hp hq hpq μ lam γ hμ) :=
  qhFin_diag_torsionFree (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ)
    (fun i ↦ (q⁻¹) ^ i.val * γ)
    (fun i ↦ mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hq.ne_zero hn.ne'))) hγ)
    (fun i ↦ by rw [qhV1_equivFun_symm_single, qhV1_op_qhTheta])

/-- `qhV1` is $y$-torsionfree whenever $(pq)^i \lambda \neq pq \gamma$ for all $i < l$. -/
theorem qhV1_y_isElemRightTorsionFree (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {μ lam γ : k} (hμ : μ ≠ 0)
    (hy : ∀ i : Fin (Nat.lcm m n), (p * q) ^ (i : ℕ) * lam ≠ p * q * γ) :
    IsElemRightTorsionFree (qhY k p q) (qhV1 hm hn hp hq hpq μ lam γ hμ) :=
  isElemRightTorsionFree_of_injective fun u v h ↦
    qhPrevEnd_injective (Nat.lcm_pos hm hn) (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ)
      (fun i ↦ qhV1.yCoeff p q μ lam γ i.val)
      (fun i ↦ mul_ne_zero (mul_ne_zero (inv_ne_zero hμ)
        (pow_ne_zero _ (inv_ne_zero (hq.ne_zero hn.ne'))))
        (div_ne_zero (sub_ne_zero.mpr (Ne.symm (hy i))) (sub_ne_zero.mpr hpq)))
      (by simpa only [qhRightModuleOfEnd_op_qhY_smul, qhV1.endY] using h)

/-- Right action of $x^{\mathrm{lcm}(m,n)}$ on `qhV1` is scalar multiplication by
$\mu^{\mathrm{lcm}(m,n)}$. -/
theorem qhV1_op_qhX_pow_lcm (v : qhV1 hm hn hp hq hpq μ lam γ hμ) :
    MulOpposite.op (qhX k p q ^ Nat.lcm m n) • v = μ ^ Nat.lcm m n • v :=
  qhCyclicNext_pow_eq (Nat.lcm_pos hm hn) (qhV1.equivFun hm hn hp hq hpq μ lam γ hμ)
    (qhX k p q) μ (fun i ↦ by rw [qhV1_equivFun_symm_single]; exact qhV1_op_qhX i) v

end V1Inst
end V1

/-! ### 2. Simple modules of type $\mathcal{V}_2(\mu, \lambda)$ (Subsection 5.2) -/

section V2

/-- Right $\mathcal{H}_{p,q}$-module $\mathcal{V}_2(\mu, \lambda)$ of dimension
$\mathrm{lcm}(m, n)$ (Subsection 5.2). -/
@[ext] structure qhV2 {k : Type*} [Field k] {p q : k} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n)
    (hpq : p * q ≠ 1) (μ lam : k) (hμ : μ ≠ 0) : Type _ where
  /-- Coordinate vector on `Fin (Nat.lcm m n)`. -/
  toFun : Fin (Nat.lcm m n) → k

section V2Inst
variable {k : Type*} [Field k] {p q : k} {m n : ℕ}
  {hm : 0 < m} {hn : 0 < n} {hp : IsPrimitiveRoot p m} {hq : IsPrimitiveRoot q n}
  {hpq : p * q ≠ 1} {μ lam : k} {hμ : μ ≠ 0}

/-- Additive commutative group structure on `qhV2`. -/
instance instAddCommGroupQhV2 : AddCommGroup (qhV2 hm hn hp hq hpq μ lam hμ) :=
  Equiv.addCommGroup ⟨qhV2.toFun, qhV2.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- $k$-vector space structure on `qhV2`. -/
instance instModuleBaseQhV2 : Module k (qhV2 hm hn hp hq hpq μ lam hμ) :=
  AddEquiv.module k (Equiv.addEquiv ⟨qhV2.toFun, qhV2.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- Coordinate $k$-linear equivalence `qhV2 ≃ₗ[k] (Fin (Nat.lcm m n) → k)`. -/
@[expose] def qhV2.equivFun (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) (μ lam : k) (hμ : μ ≠ 0) :
    qhV2 hm hn hp hq hpq μ lam hμ ≃ₗ[k] (Fin (Nat.lcm m n) → k) where
  toFun := qhV2.toFun
  invFun := qhV2.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `qhV2.equivFun`. -/
@[simp] theorem qhV2_equivFun_apply (v : qhV2 hm hn hp hq hpq μ lam hμ) :
    qhV2.equivFun hm hn hp hq hpq μ lam hμ v = v.toFun := (rfl)

/-- Standard basis vector $v_i$ in `qhV2`. -/
def qhV2.vec (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n)
    (hpq : p * q ≠ 1) (μ lam : k) (hμ : μ ≠ 0) (i : Fin (Nat.lcm m n)) :
    qhV2 hm hn hp hq hpq μ lam hμ := ⟨Pi.single i 1⟩

/-- Coordinates of `qhV2.vec`. -/
@[simp] theorem qhV2_toFun_vec (i : Fin (Nat.lcm m n)) :
    (qhV2.vec hm hn hp hq hpq μ lam hμ i).toFun = Pi.single i 1 := (rfl)

/-- Equivalence inverse image of `Pi.single i 1` in `qhV2` is `qhV2.vec ... i`. -/
theorem qhV2_equivFun_symm_single (i : Fin (Nat.lcm m n)) :
    (qhV2.equivFun hm hn hp hq hpq μ lam hμ).symm (Pi.single i 1) =
      qhV2.vec hm hn hp hq hpq μ lam hμ i :=
  (qhV2.equivFun hm hn hp hq hpq μ lam hμ).injective (by simp)

/-- Standard basis vector `qhV2.vec ... i` is nonzero. -/
theorem qhV2_vec_ne_zero (i : Fin (Nat.lcm m n)) :
    qhV2.vec hm hn hp hq hpq μ lam hμ i ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v ↦ (qhV2.equivFun hm hn hp hq hpq μ lam hμ v) i) h
  rw [qhV2_equivFun_apply, qhV2_toFun_vec, Pi.single_eq_same] at h0
  rw [map_zero, Pi.zero_apply] at h0; exact one_ne_zero h0

/-- Basis $\{v_i \mid 0 \le i < \mathrm{lcm}(m, n)\}$ of `qhV2`. -/
def qhV2.basis (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n)
    (hpq : p * q ≠ 1) (μ lam : k) (hμ : μ ≠ 0) :
    Module.Basis (Fin (Nat.lcm m n)) k (qhV2 hm hn hp hq hpq μ lam hμ) :=
  (Pi.basisFun k (Fin (Nat.lcm m n))).map (qhV2.equivFun hm hn hp hq hpq μ lam hμ).symm

/-- Evaluation of `qhV2.basis` on `i`. -/
@[simp] theorem qhV2_basis_apply (i : Fin (Nat.lcm m n)) :
    qhV2.basis hm hn hp hq hpq μ lam hμ i = qhV2.vec hm hn hp hq hpq μ lam hμ i := by
  simp [qhV2.basis, Pi.basisFun_apply, qhV2_equivFun_symm_single]

/-- `FiniteDimensional k (qhV2 ...)` instance. -/
instance instFiniteDimensionalQhV2 : FiniteDimensional k (qhV2 hm hn hp hq hpq μ lam hμ) :=
  (qhV2.equivFun hm hn hp hq hpq μ lam hμ).symm.finiteDimensional

/-- `qhV2` is nontrivial. -/
instance instNontrivialQhV2 : Nontrivial (qhV2 hm hn hp hq hpq μ lam hμ) :=
  ⟨⟨qhV2.vec hm hn hp hq hpq μ lam hμ ⟨0, Nat.lcm_pos hm hn⟩, 0,
    qhV2_vec_ne_zero ⟨0, Nat.lcm_pos hm hn⟩⟩⟩

/-- Dimension $\dim_k \mathcal{V}_2(\mu, \lambda) = \mathrm{lcm}(m, n)$. -/
theorem qhV2_finrank (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) (μ lam : k) (hμ : μ ≠ 0) :
    Module.finrank k (qhV2 hm hn hp hq hpq μ lam hμ) = Nat.lcm m n := by
  rw [(qhV2.equivFun hm hn hp hq hpq μ lam hμ).finrank_eq, Module.finrank_fin_fun]

/-- Right action endomorphism of $x$ on `qhV2`. -/
def qhV2.endX : Module.End k (qhV2 hm hn hp hq hpq μ lam hμ) :=
  qhPrevEnd (Nat.lcm_pos hm hn) (qhV2.equivFun hm hn hp hq hpq μ lam hμ)
    (fun i ↦ μ⁻¹ * lam * pqNumber p q i.val)

/-- Right action endomorphism of $y$ on `qhV2`. -/
def qhV2.endY : Module.End k (qhV2 hm hn hp hq hpq μ lam hμ) :=
  qhNextEnd (Nat.lcm_pos hm hn) (qhV2.equivFun hm hn hp hq hpq μ lam hμ) (fun _ ↦ μ)

/-- Right action endomorphism of $z$ on `qhV2`. -/
def qhV2.endZ : Module.End k (qhV2 hm hn hp hq hpq μ lam hμ) :=
  qhDiagEnd (qhV2.equivFun hm hn hp hq hpq μ lam hμ) (fun i ↦ (p⁻¹) ^ i.val * lam)

/-- Commutation $X Z = p^{-1} Z X$ on `qhV2`. -/
theorem qhV2_endXZ :
    (qhV2.endX (hm := hm) (hn := hn) (hp := hp) (hq := hq) (hpq := hpq)
      (μ := μ) (lam := lam) (hμ := hμ)) ∘ₗ qhV2.endZ =
    p⁻¹ • (qhV2.endZ ∘ₗ qhV2.endX) := by
  refine qhPrevEnd_comp_qhDiagEnd (Nat.lcm_pos hm hn) _ _ _ _ fun i ↦ ?_
  have hpi : p⁻¹ * (p⁻¹) ^ (qhFinPrev (Nat.lcm_pos hm hn) i).val = (p⁻¹) ^ i.val := by
    have h1 : (p⁻¹) ^ (qhFinNext (Nat.lcm_pos hm hn) (qhFinPrev (Nat.lcm_pos hm hn) i)).val =
        (p⁻¹) ^ ((qhFinPrev (Nat.lcm_pos hm hn) i).val + 1) :=
      inv_pow_mod_eq_of_pow_eq_one (pow_lcm_left_eq_one n hp) _
    rw [qhFinNext_qhFinPrev] at h1; rw [h1, pow_succ']
  change _ * ((p⁻¹) ^ i.val * lam) = p⁻¹ * ((p⁻¹) ^ (qhFinPrev (Nat.lcm_pos hm hn) i).val * lam * _)
  rw [← hpi]; ring

/-- Commutation $Y Z = p Z Y$ on `qhV2`. -/
theorem qhV2_endYZ :
    (qhV2.endY (hm := hm) (hn := hn) (hp := hp) (hq := hq) (hpq := hpq)
      (μ := μ) (lam := lam) (hμ := hμ)) ∘ₗ qhV2.endZ =
    p • (qhV2.endZ ∘ₗ qhV2.endY) := by
  refine qhNextEnd_comp_qhDiagEnd (Nat.lcm_pos hm hn) _ _ _ _ fun i ↦ ?_
  have hpi : (p⁻¹) ^ (qhFinNext (Nat.lcm_pos hm hn) i).val = (p⁻¹) ^ (i.val + 1) :=
    inv_pow_mod_eq_of_pow_eq_one (pow_lcm_left_eq_one n hp) (i.val + 1)
  change μ * ((p⁻¹) ^ i.val * lam) = p * ((p⁻¹) ^ (qhFinNext (Nat.lcm_pos hm hn) i).val * lam * μ)
  rw [hpi, pow_succ']; field_simp [hp.ne_zero hm.ne']

/-- Commutation $X Y - q Y X = Z$ on `qhV2`. -/
theorem qhV2_endXY :
    (qhV2.endX (hm := hm) (hn := hn) (hp := hp) (hq := hq) (hpq := hpq)
      (μ := μ) (lam := lam) (hμ := hμ)) ∘ₗ qhV2.endY -
    q • (qhV2.endY ∘ₗ qhV2.endX) = qhV2.endZ := by
  refine qhPrevEnd_comm_qhNextEnd (Nat.lcm_pos hm hn) _ _ _ _ _ fun i ↦ ?_
  have hpq_s : pqNumber p q (qhFinNext (Nat.lcm_pos hm hn) i).val = pqNumber p q (i.val + 1) :=
    pqNumber_mod_eq_of_pow_eq_one (hp.ne_zero hm.ne') hpq
      (pow_lcm_left_eq_one n hp) (pow_lcm_right_eq_one m hq) (i.val + 1)
  change μ * (μ⁻¹ * lam * pqNumber p q (qhFinNext (Nat.lcm_pos hm hn) i).val) -
      q * (μ⁻¹ * lam * pqNumber p q i.val * μ) = (p⁻¹) ^ i.val * lam
  rw [hpq_s, pqNumber_succ]
  have hmul : μ * (μ⁻¹ * lam * ((p⁻¹) ^ i.val + q * pqNumber p q i.val)) -
      q * (μ⁻¹ * lam * pqNumber p q i.val * μ) = (μ * μ⁻¹) * (lam * (p⁻¹) ^ i.val) := by ring
  rw [hmul, mul_inv_cancel₀ hμ, one_mul, mul_comm]

/-- Right $\mathcal{H}_{p,q}$-module structure on `qhV2` via `qhRightModuleOfEnd`. -/
@[instance_reducible] instance instModuleQhV2 :
    Module (QuantumHeisenberg k p q)ᵐᵒᵖ (qhV2 hm hn hp hq hpq μ lam hμ) :=
  qhRightModuleOfEnd
    (qhV2.endX (hm := hm) (hn := hn) (hp := hp) (hq := hq) (hpq := hpq)
      (μ := μ) (lam := lam) (hμ := hμ))
    qhV2.endY qhV2.endZ qhV2_endXZ qhV2_endYZ qhV2_endXY

/-- Scalar tower compatibility between $k$ and $\mathcal{H}_{p,q}^{\mathrm{op}}$ on `qhV2`. -/
instance instIsScalarTowerQhV2 :
    IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ (qhV2 hm hn hp hq hpq μ lam hμ) :=
  qhRightScalarTowerOfEnd
    (qhV2.endX (hm := hm) (hn := hn) (hp := hp) (hq := hq) (hpq := hpq)
      (μ := μ) (lam := lam) (hμ := hμ))
    qhV2.endY qhV2.endZ qhV2_endXZ qhV2_endYZ qhV2_endXY

/-- Right action of `qhZ` on basis vector $v_i$ in `qhV2`: $v_i z = p^{-i} \lambda v_i$. -/
theorem qhV2_op_qhZ (i : Fin (Nat.lcm m n)) :
    MulOpposite.op (qhZ k p q) • qhV2.vec hm hn hp hq hpq μ lam hμ i =
      ((p⁻¹) ^ (i : ℕ) * lam) • qhV2.vec hm hn hp hq hpq μ lam hμ i := by
  rw [qhRightModuleOfEnd_op_qhZ_smul, ← qhV2_equivFun_symm_single]; exact qhDiagEnd_vec _ _ i

/-- Right action of `qhY` on basis vector $v_i$ in `qhV2`: $v_i y = \mu v_{i + 1}$. -/
theorem qhV2_op_qhY (i : Fin (Nat.lcm m n)) :
    MulOpposite.op (qhY k p q) • qhV2.vec hm hn hp hq hpq μ lam hμ i =
      μ • qhV2.vec hm hn hp hq hpq μ lam hμ (qhFinNext (Nat.lcm_pos hm hn) i) := by
  rw [qhRightModuleOfEnd_op_qhY_smul, ← qhV2_equivFun_symm_single]
  exact qhNextEnd_vec (Nat.lcm_pos hm hn) _ _ i

/-- Right action of `qhX` on basis vector $v_i$ in `qhV2`:
$v_i x = \mu^{-1} \lambda [i]_{p,q} v_{i - 1}$. -/
theorem qhV2_op_qhX (i : Fin (Nat.lcm m n)) :
    MulOpposite.op (qhX k p q) • qhV2.vec hm hn hp hq hpq μ lam hμ i =
      (μ⁻¹ * lam * pqNumber p q i.val) •
        qhV2.vec hm hn hp hq hpq μ lam hμ (qhFinPrev (Nat.lcm_pos hm hn) i) := by
  rw [qhRightModuleOfEnd_op_qhX_smul, ← qhV2_equivFun_symm_single]
  exact qhPrevEnd_vec (Nat.lcm_pos hm hn) _ _ i

/-- In `qhV2`, $v_0 x = 0$. -/
theorem qhV2_op_qhX_zero :
    MulOpposite.op (qhX k p q) • qhV2.vec hm hn hp hq hpq μ lam hμ ⟨0, Nat.lcm_pos hm hn⟩ = 0 := by
  rw [qhV2_op_qhX]; simp

/-- Right action of `qhTheta` on basis vector $v_i$ in `qhV2`: $v_i \theta = \lambda q^i v_i$. -/
@[simp] theorem qhV2_op_qhTheta (i : Fin (Nat.lcm m n)) :
    MulOpposite.op (qhTheta k p q) • qhV2.vec hm hn hp hq hpq μ lam hμ i =
      (q ^ (i : ℕ) * lam) • qhV2.vec hm hn hp hq hpq μ lam hμ i := by
  have hpq_s : pqNumber p q (qhFinNext (Nat.lcm_pos hm hn) i).val = pqNumber p q (i.val + 1) :=
    pqNumber_mod_eq_of_pow_eq_one (hp.ne_zero hm.ne') hpq
      (pow_lcm_left_eq_one n hp) (pow_lcm_right_eq_one m hq) (i.val + 1)
  rw [op_qhTheta_smul, qhV2_op_qhY, qhV2_op_qhX, qh_op_smul_smul, qh_op_smul_smul,
    qhV2_op_qhX, qhV2_op_qhY, qhFinPrev_qhFinNext, qhFinNext_qhFinPrev]
  simp only [smul_smul, ← sub_smul]; congr 1
  rw [hpq_s, pqNumber_succ']
  have hmul : μ * (μ⁻¹ * lam * (q ^ i.val + p⁻¹ * pqNumber p q i.val)) -
      p⁻¹ * (μ⁻¹ * lam * pqNumber p q i.val * μ) = (μ * μ⁻¹) * (q ^ i.val * lam) := by ring
  rw [hmul, mul_inv_cancel₀ hμ, one_mul]

/-- Theorem 5.2: $\mathcal{V}_2(\mu, \lambda)$ is a simple right $\mathcal{H}_{p,q}$-module. -/
theorem qhV2_isSimpleModule (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {μ lam : k} (hμ : μ ≠ 0) (hlam : lam ≠ 0) :
    IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ (qhV2 hm hn hp hq hpq μ lam hμ) :=
  isSimpleModule_of_cyclicNext (Nat.lcm_pos hm hn) (qhV2.equivFun hm hn hp hq hpq μ lam hμ)
    (fun i ↦ (p⁻¹) ^ i.val * lam) (fun i ↦ q ^ i.val * lam) (qhY k p q) hμ
    (fun i ↦ by rw [qhV2_equivFun_symm_single, qhV2_op_qhZ])
    (fun i ↦ by rw [qhV2_equivFun_symm_single, qhV2_op_qhTheta])
    (fun _ _ hα hβ ↦ sep_pow_pair_lcm hm hn hp hq
      (by simpa [inv_pow] using mul_right_cancel₀ hlam hα)
      (by simp [mul_right_cancel₀ hlam hβ]))
    (fun i ↦ by rw [qhV2_equivFun_symm_single]; exact qhV2_op_qhY i)

/-- `qhV2` is $x$-torsion. -/
theorem qhV2_x_isElemRightTorsion (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {μ lam : k} (hμ : μ ≠ 0) :
    IsElemRightTorsion (qhX k p q) (qhV2 hm hn hp hq hpq μ lam hμ) :=
  isElemRightTorsion_of_prev (Nat.lcm_pos hm hn) (qhV2.equivFun hm hn hp hq hpq μ lam hμ)
    (c := fun i ↦ μ⁻¹ * lam * pqNumber p q i.val) (by simp)
    (fun i ↦ by rw [qhV2_equivFun_symm_single]; exact qhV2_op_qhX i)

/-- `qhV2` is $y$-torsionfree. -/
theorem qhV2_y_isElemRightTorsionFree (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {μ lam : k} (hμ : μ ≠ 0) :
    IsElemRightTorsionFree (qhY k p q) (qhV2 hm hn hp hq hpq μ lam hμ) :=
  isElemRightTorsionFree_of_injective fun u v h ↦
    qhNextEnd_injective (Nat.lcm_pos hm hn) (qhV2.equivFun hm hn hp hq hpq μ lam hμ)
      (fun _ ↦ μ) (fun _ ↦ hμ)
      (by simpa only [qhRightModuleOfEnd_op_qhY_smul, qhV2.endY] using h)

/-- `qhV2` is $z$-torsionfree whenever $\lambda \neq 0$. -/
theorem qhV2_z_isElemRightTorsionFree (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {μ lam : k} (hμ : μ ≠ 0) (hlam : lam ≠ 0) :
    IsElemRightTorsionFree (qhZ k p q) (qhV2 hm hn hp hq hpq μ lam hμ) :=
  qhFin_diag_torsionFree (qhV2.equivFun hm hn hp hq hpq μ lam hμ)
    (fun i ↦ (p⁻¹) ^ i.val * lam)
    (fun i ↦ mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hp.ne_zero hm.ne'))) hlam)
    (fun i ↦ by rw [qhV2_equivFun_symm_single, qhV2_op_qhZ])

/-- `qhV2` is $\theta$-torsionfree whenever $\lambda \neq 0$. -/
theorem qhV2_theta_isElemRightTorsionFree (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hpq : p * q ≠ 1) {μ lam : k} (hμ : μ ≠ 0) (hlam : lam ≠ 0) :
    IsElemRightTorsionFree (qhTheta k p q) (qhV2 hm hn hp hq hpq μ lam hμ) :=
  qhFin_diag_torsionFree (qhV2.equivFun hm hn hp hq hpq μ lam hμ)
    (fun i ↦ q ^ i.val * lam)
    (fun i ↦ mul_ne_zero (pow_ne_zero _ (hq.ne_zero hn.ne')) hlam)
    (fun i ↦ by rw [qhV2_equivFun_symm_single, qhV2_op_qhTheta])

/-- Right action of $y^{\mathrm{lcm}(m,n)}$ on `qhV2` is scalar multiplication by
$\mu^{\mathrm{lcm}(m,n)}$. -/
theorem qhV2_op_qhY_pow_lcm (v : qhV2 hm hn hp hq hpq μ lam hμ) :
    MulOpposite.op (qhY k p q ^ Nat.lcm m n) • v = μ ^ Nat.lcm m n • v :=
  qhCyclicNext_pow_eq (Nat.lcm_pos hm hn) (qhV2.equivFun hm hn hp hq hpq μ lam hμ)
    (qhY k p q) μ (fun i ↦ by rw [qhV2_equivFun_symm_single]; exact qhV2_op_qhY i) v

end V2Inst
end V2

end Papers.arxiv_2402_03793
