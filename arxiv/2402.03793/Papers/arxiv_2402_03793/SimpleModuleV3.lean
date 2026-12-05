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
# Construction of Simple $\mathcal{H}_{p,q}$-Modules of Type $\mathcal{V}_3(\lambda)$

This module formalizes Subsection 5.3 of Bera, Mandal, and Nandy (*Quantum Heisenberg Enveloping
Algebras at roots of unity*, `arXiv:2402.03793v1`) in Lean with standard axioms:
- Construction of $\mathcal{V}_3(\lambda)$ (`qhV3`), $\theta$-action, dimension $\mathrm{ord}(pq)$
  (`qhV3_finrank`), simplicity (Theorem 5.3, `qhV3_isSimpleModule`), and $x, y$-torsion alongside
  $z, \theta$-torsionfreeness.
-/

public noncomputable section

namespace Papers.arxiv_2402_03793

/-! ### Simple modules of type $\mathcal{V}_3(\lambda)$ (Subsection 5.3) -/

section V3

/-- Right $\mathcal{H}_{p,q}$-module $\mathcal{V}_3(\lambda)$ of dimension
$\mathrm{ord}(pq)$ (Subsection 5.3). -/
@[ext] structure qhV3 {k : Type*} [Field k] {p q : k}
    (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hpq : p * q ≠ 1) (hfin : IsOfFinOrder (p * q)) (lam : k) :
    Type _ where
  /-- Coordinate vector on `Fin (orderOf (p * q))`. -/
  toFun : Fin (orderOf (p * q)) → k

section V3Inst
variable {k : Type*} [Field k] {p q : k}
  {hp₀ : p ≠ 0} {hq₀ : q ≠ 0} {hpq : p * q ≠ 1} {hfin : IsOfFinOrder (p * q)} {lam : k}

/-- Additive commutative group structure on `qhV3`. -/
instance instAddCommGroupQhV3 : AddCommGroup (qhV3 hp₀ hq₀ hpq hfin lam) :=
  Equiv.addCommGroup ⟨qhV3.toFun, qhV3.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- $k$-vector space structure on `qhV3`. -/
instance instModuleBaseQhV3 : Module k (qhV3 hp₀ hq₀ hpq hfin lam) :=
  AddEquiv.module k (Equiv.addEquiv ⟨qhV3.toFun, qhV3.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- Coordinate $k$-linear equivalence `qhV3 ≃ₗ[k] (Fin (orderOf (p * q)) → k)`. -/
@[expose] def qhV3.equivFun (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hpq : p * q ≠ 1)
    (hfin : IsOfFinOrder (p * q)) (lam : k) :
    qhV3 hp₀ hq₀ hpq hfin lam ≃ₗ[k] (Fin (orderOf (p * q)) → k) where
  toFun := qhV3.toFun
  invFun := qhV3.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `qhV3.equivFun`. -/
@[simp] theorem qhV3_equivFun_apply (v : qhV3 hp₀ hq₀ hpq hfin lam) :
    qhV3.equivFun hp₀ hq₀ hpq hfin lam v = v.toFun := (rfl)

/-- Standard basis vector $v_i$ in `qhV3`. -/
def qhV3.vec (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hpq : p * q ≠ 1) (hfin : IsOfFinOrder (p * q))
    (lam : k) (i : Fin (orderOf (p * q))) : qhV3 hp₀ hq₀ hpq hfin lam := ⟨Pi.single i 1⟩

/-- Coordinates of `qhV3.vec`. -/
@[simp] theorem qhV3_toFun_vec (i : Fin (orderOf (p * q))) :
    (qhV3.vec hp₀ hq₀ hpq hfin lam i).toFun = Pi.single i 1 := (rfl)

/-- Equivalence inverse image of `Pi.single i 1` in `qhV3` is `qhV3.vec ... i`. -/
theorem qhV3_equivFun_symm_single (i : Fin (orderOf (p * q))) :
    (qhV3.equivFun hp₀ hq₀ hpq hfin lam).symm (Pi.single i 1) =
      qhV3.vec hp₀ hq₀ hpq hfin lam i :=
  (qhV3.equivFun hp₀ hq₀ hpq hfin lam).injective (by simp)

/-- Standard basis vector `qhV3.vec ... i` is nonzero. -/
theorem qhV3_vec_ne_zero (i : Fin (orderOf (p * q))) :
    qhV3.vec hp₀ hq₀ hpq hfin lam i ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v ↦ (qhV3.equivFun hp₀ hq₀ hpq hfin lam v) i) h
  rw [qhV3_equivFun_apply, qhV3_toFun_vec, Pi.single_eq_same] at h0
  rw [map_zero, Pi.zero_apply] at h0; exact one_ne_zero h0

/-- Basis $\{v_i \mid 0 \le i < \mathrm{ord}(pq)\}$ of `qhV3`. -/
def qhV3.basis (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hpq : p * q ≠ 1) (hfin : IsOfFinOrder (p * q))
    (lam : k) : Module.Basis (Fin (orderOf (p * q))) k (qhV3 hp₀ hq₀ hpq hfin lam) :=
  (Pi.basisFun k (Fin (orderOf (p * q)))).map (qhV3.equivFun hp₀ hq₀ hpq hfin lam).symm

/-- Evaluation of `qhV3.basis` on `i`. -/
@[simp] theorem qhV3_basis_apply (i : Fin (orderOf (p * q))) :
    qhV3.basis hp₀ hq₀ hpq hfin lam i = qhV3.vec hp₀ hq₀ hpq hfin lam i := by
  simp [qhV3.basis, Pi.basisFun_apply, qhV3_equivFun_symm_single]

/-- `FiniteDimensional k (qhV3 ...)` instance. -/
instance instFiniteDimensionalQhV3 : FiniteDimensional k (qhV3 hp₀ hq₀ hpq hfin lam) :=
  (qhV3.equivFun hp₀ hq₀ hpq hfin lam).symm.finiteDimensional

/-- `qhV3` is nontrivial. -/
instance instNontrivialQhV3 : Nontrivial (qhV3 hp₀ hq₀ hpq hfin lam) :=
  ⟨⟨qhV3.vec hp₀ hq₀ hpq hfin lam ⟨0, hfin.orderOf_pos⟩, 0,
    qhV3_vec_ne_zero ⟨0, hfin.orderOf_pos⟩⟩⟩

/-- Dimension $\dim_k \mathcal{V}_3(\lambda) = \mathrm{ord}(pq)$. -/
theorem qhV3_finrank (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hpq : p * q ≠ 1)
    (hfin : IsOfFinOrder (p * q)) (lam : k) :
    Module.finrank k (qhV3 hp₀ hq₀ hpq hfin lam) = orderOf (p * q) := by
  rw [(qhV3.equivFun hp₀ hq₀ hpq hfin lam).finrank_eq, Module.finrank_fin_fun]

/-- Scalar mask in $y$-action of `qhV3`: `1` for `i + 1 < orderOf (p * q)`, `0` at top. -/
def qhV3.yCoeff (r : ℕ) (i : Fin r) : k :=
  if i.val + 1 < r then 1 else 0

/-- Right action endomorphism of $x$ on `qhV3`. -/
def qhV3.endX : Module.End k (qhV3 hp₀ hq₀ hpq hfin lam) :=
  qhPrevEnd hfin.orderOf_pos (qhV3.equivFun hp₀ hq₀ hpq hfin lam)
    (fun i ↦ lam * pqNumber p q i.val)

/-- Right action endomorphism of $y$ on `qhV3`. -/
def qhV3.endY : Module.End k (qhV3 hp₀ hq₀ hpq hfin lam) :=
  qhNextEnd hfin.orderOf_pos (qhV3.equivFun hp₀ hq₀ hpq hfin lam)
    (qhV3.yCoeff (k := k) (orderOf (p * q)))

/-- Right action endomorphism of $z$ on `qhV3`. -/
def qhV3.endZ : Module.End k (qhV3 hp₀ hq₀ hpq hfin lam) :=
  qhDiagEnd (qhV3.equivFun hp₀ hq₀ hpq hfin lam) (fun i ↦ (p⁻¹) ^ i.val * lam)

/-- Commutation $X Z = p^{-1} Z X$ on `qhV3`. -/
theorem qhV3_endXZ :
    (qhV3.endX (hp₀ := hp₀) (hq₀ := hq₀) (hpq := hpq) (hfin := hfin) (lam := lam)) ∘ₗ
      qhV3.endZ = p⁻¹ • (qhV3.endZ ∘ₗ qhV3.endX) := by
  refine qhPrevEnd_comp_qhDiagEnd hfin.orderOf_pos _ _ _ _ fun i ↦ ?_
  by_cases hi : i.val = 0
  · simp [hi]
  · rw [qhFinPrev_val_pos hfin.orderOf_pos (Nat.pos_of_ne_zero hi)]
    have hpow : (p⁻¹) ^ i.val = p⁻¹ * (p⁻¹) ^ (i.val - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
    rw [hpow]; ring

/-- Commutation $Y Z = p Z Y$ on `qhV3`. -/
theorem qhV3_endYZ :
    (qhV3.endY (hp₀ := hp₀) (hq₀ := hq₀) (hpq := hpq) (hfin := hfin) (lam := lam)) ∘ₗ
      qhV3.endZ = p • (qhV3.endZ ∘ₗ qhV3.endY) := by
  refine qhNextEnd_comp_qhDiagEnd hfin.orderOf_pos _ _ _ _ fun i ↦ ?_
  by_cases hi : i.val + 1 < orderOf (p * q)
  · simp only [qhV3.yCoeff, hi, ↓reduceIte, one_mul, mul_one, qhFinNext_val_lt _ hi, pow_succ']
    field_simp [hp₀]
  · simp [qhV3.yCoeff, hi]

private lemma qhV3_y_mul_x_step {hp₀ : p ≠ 0} {hpq : p * q ≠ 1} {hfin : IsOfFinOrder (p * q)}
    {lam : k} (i : Fin (orderOf (p * q))) :
    qhV3.yCoeff (k := k) (orderOf (p * q)) i *
      (lam * pqNumber p q (qhFinNext hfin.orderOf_pos i).val) =
      lam * pqNumber p q (i.val + 1) := by
  by_cases hi : i.val + 1 < orderOf (p * q)
  · simp [qhV3.yCoeff, hi, qhFinNext_val_lt _ hi]
  · have hid : i.val + 1 = orderOf (p * q) := by omega
    simp [qhV3.yCoeff, hid, pqNumber_orderOf_eq_zero hp₀ hpq]

private lemma qhV3_x_mul_y_step {hfin : IsOfFinOrder (p * q)} {lam : k}
    (i : Fin (orderOf (p * q))) :
    lam * pqNumber p q i.val *
      qhV3.yCoeff (k := k) (orderOf (p * q)) (qhFinPrev hfin.orderOf_pos i) =
      lam * pqNumber p q i.val := by
  by_cases hi : i.val = 0
  · simp [hi]
  · have hpv : (qhFinPrev hfin.orderOf_pos i).val + 1 < orderOf (p * q) := by
      rw [qhFinPrev_val_pos hfin.orderOf_pos (Nat.pos_of_ne_zero hi)]; omega
    simp [qhV3.yCoeff, hpv]

/-- Commutation $X Y - q Y X = Z$ on `qhV3`. -/
theorem qhV3_endXY :
    (qhV3.endX (hp₀ := hp₀) (hq₀ := hq₀) (hpq := hpq) (hfin := hfin) (lam := lam)) ∘ₗ
      qhV3.endY - q • (qhV3.endY ∘ₗ qhV3.endX) = qhV3.endZ := by
  refine qhPrevEnd_comm_qhNextEnd hfin.orderOf_pos _ _ _ _ _ fun i ↦ ?_
  rw [qhV3_y_mul_x_step (hp₀ := hp₀) (hpq := hpq) (hfin := hfin),
    qhV3_x_mul_y_step (hfin := hfin), pqNumber_succ]; ring

/-- Right $\mathcal{H}_{p,q}$-module structure on `qhV3` via `qhRightModuleOfEnd`. -/
@[instance_reducible] instance instModuleQhV3 :
    Module (QuantumHeisenberg k p q)ᵐᵒᵖ (qhV3 hp₀ hq₀ hpq hfin lam) :=
  qhRightModuleOfEnd
    (qhV3.endX (hp₀ := hp₀) (hq₀ := hq₀) (hpq := hpq) (hfin := hfin) (lam := lam))
    qhV3.endY qhV3.endZ qhV3_endXZ qhV3_endYZ qhV3_endXY

/-- Scalar tower compatibility between $k$ and $\mathcal{H}_{p,q}^{\mathrm{op}}$ on `qhV3`. -/
instance instIsScalarTowerQhV3 :
    IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ (qhV3 hp₀ hq₀ hpq hfin lam) :=
  qhRightScalarTowerOfEnd
    (qhV3.endX (hp₀ := hp₀) (hq₀ := hq₀) (hpq := hpq) (hfin := hfin) (lam := lam))
    qhV3.endY qhV3.endZ qhV3_endXZ qhV3_endYZ qhV3_endXY

/-- Right action of `qhZ` on basis vector $v_i$ in `qhV3`: $v_i z = p^{-i} \lambda v_i$. -/
theorem qhV3_op_qhZ (i : Fin (orderOf (p * q))) :
    MulOpposite.op (qhZ k p q) • qhV3.vec hp₀ hq₀ hpq hfin lam i =
      ((p⁻¹) ^ (i : ℕ) * lam) • qhV3.vec hp₀ hq₀ hpq hfin lam i := by
  rw [qhRightModuleOfEnd_op_qhZ_smul, ← qhV3_equivFun_symm_single]; exact qhDiagEnd_vec _ _ i

/-- Right action of `qhY` on basis vector $v_i$ in `qhV3`. -/
theorem qhV3_op_qhY (i : Fin (orderOf (p * q))) :
    MulOpposite.op (qhY k p q) • qhV3.vec hp₀ hq₀ hpq hfin lam i =
      qhV3.yCoeff (k := k) (orderOf (p * q)) i •
        qhV3.vec hp₀ hq₀ hpq hfin lam (qhFinNext hfin.orderOf_pos i) := by
  rw [qhRightModuleOfEnd_op_qhY_smul, ← qhV3_equivFun_symm_single]
  exact qhNextEnd_vec hfin.orderOf_pos _ _ i

/-- For $i + 1 < \mathrm{ord}(pq)$, $v_i y = v_{i + 1}$ in `qhV3`. -/
theorem qhV3_op_qhY_of_lt {i : Fin (orderOf (p * q))} (hi : i.val + 1 < orderOf (p * q)) :
    MulOpposite.op (qhY k p q) • qhV3.vec hp₀ hq₀ hpq hfin lam i =
      qhV3.vec hp₀ hq₀ hpq hfin lam ⟨i.val + 1, hi⟩ := by
  have hnext : qhFinNext hfin.orderOf_pos i = ⟨i.val + 1, hi⟩ :=
    Fin.ext (qhFinNext_val_lt hfin.orderOf_pos hi)
  rw [qhV3_op_qhY, hnext]; simp [qhV3.yCoeff, hi]

/-- At $i = \mathrm{ord}(pq) - 1$, $v_i y = 0$ in `qhV3`. -/
theorem qhV3_op_qhY_last :
    MulOpposite.op (qhY k p q) •
        qhV3.vec hp₀ hq₀ hpq hfin lam ⟨orderOf (p * q) - 1,
          Nat.sub_lt hfin.orderOf_pos Nat.one_pos⟩ = 0 := by
  have hnot : ¬ (orderOf (p * q) - 1 + 1 < orderOf (p * q)) := by
    have := hfin.orderOf_pos; omega
  rw [qhV3_op_qhY]; simp [qhV3.yCoeff, hnot]

/-- Right action of `qhX` on basis vector $v_i$ in `qhV3`:
$v_i x = \lambda [i]_{p,q} v_{i - 1}$. -/
theorem qhV3_op_qhX (i : Fin (orderOf (p * q))) :
    MulOpposite.op (qhX k p q) • qhV3.vec hp₀ hq₀ hpq hfin lam i =
      (lam * pqNumber p q i.val) •
        qhV3.vec hp₀ hq₀ hpq hfin lam (qhFinPrev hfin.orderOf_pos i) := by
  rw [qhRightModuleOfEnd_op_qhX_smul, ← qhV3_equivFun_symm_single]
  exact qhPrevEnd_vec hfin.orderOf_pos _ _ i

/-- In `qhV3`, $v_0 x = 0$. -/
theorem qhV3_op_qhX_zero :
    MulOpposite.op (qhX k p q) • qhV3.vec hp₀ hq₀ hpq hfin lam ⟨0, hfin.orderOf_pos⟩ = 0 := by
  rw [qhV3_op_qhX]; simp

/-- Right action of `qhTheta` on basis vector $v_i$ in `qhV3`: $v_i \theta = q^i \lambda v_i$. -/
@[simp] theorem qhV3_op_qhTheta (i : Fin (orderOf (p * q))) :
    MulOpposite.op (qhTheta k p q) • qhV3.vec hp₀ hq₀ hpq hfin lam i =
      (q ^ (i : ℕ) * lam) • qhV3.vec hp₀ hq₀ hpq hfin lam i := by
  rw [op_qhTheta_smul, qhV3_op_qhY, qhV3_op_qhX, qh_op_smul_smul, qh_op_smul_smul,
    qhV3_op_qhX, qhV3_op_qhY, qhFinPrev_qhFinNext, qhFinNext_qhFinPrev]
  simp only [smul_smul, ← sub_smul]; congr 1
  rw [qhV3_y_mul_x_step (hp₀ := hp₀) (hpq := hpq) (hfin := hfin),
    qhV3_x_mul_y_step (hfin := hfin), pqNumber_succ']; ring

/-- Theorem 5.3: $\mathcal{V}_3(\lambda)$ is a simple right $\mathcal{H}_{p,q}$-module. -/
theorem qhV3_isSimpleModule (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hpq : p * q ≠ 1)
    (hfin : IsOfFinOrder (p * q)) {lam : k} (hlam : lam ≠ 0) :
    IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ (qhV3 hp₀ hq₀ hpq hfin lam) := by
  refine isSimpleModule_of_basis_diag hfin.orderOf_pos
    (qhV3.equivFun hp₀ hq₀ hpq hfin lam)
    (fun i ↦ (p⁻¹) ^ i.val * lam) (fun i ↦ q ^ i.val * lam)
    (fun i ↦ by rw [qhV3_equivFun_symm_single, qhV3_op_qhZ])
    (fun i ↦ by rw [qhV3_equivFun_symm_single, qhV3_op_qhTheta])
    (fun _ _ hα hβ ↦
      sep_pow_pair_orderOf hp₀ hq₀ (mul_right_cancel₀ hlam hα) (mul_right_cancel₀ hlam hβ)) ?_
  rintro W ⟨i, hiW⟩ j
  have hiW' : qhV3.vec hp₀ hq₀ hpq hfin lam i ∈ W := (qhV3_equivFun_symm_single i) ▸ hiW
  have hup : ∀ (t : ℕ) (hlt : i.val + t < orderOf (p * q)),
      qhV3.vec hp₀ hq₀ hpq hfin lam ⟨i.val + t, hlt⟩ ∈ W := fun t ↦ by
    induction t with
    | zero => intro hlt; simpa using hiW'
    | succ t ih =>
      intro hlt; have hmem := W.smul_mem (MulOpposite.op (qhY k p q)) (ih (by omega))
      rwa [qhV3_op_qhY_of_lt hlt] at hmem
  have hdown : ∀ (t : ℕ) (hle : t ≤ i.val),
      qhV3.vec hp₀ hq₀ hpq hfin lam ⟨i.val - t, by omega⟩ ∈ W := fun t ↦ by
    induction t with
    | zero => intro _; simpa using hiW'
    | succ t ih =>
      intro hle; have hmem := W.smul_mem (MulOpposite.op (qhX k p q)) (ih (by omega))
      rw [qhV3_op_qhX] at hmem
      have hc : lam * pqNumber p q (i.val - t) ≠ 0 := mul_ne_zero hlam
        (pqNumber_ne_zero_of_lt_orderOf hp₀ hpq (by omega) (by omega))
      have hinv := W.smul_mem (algebraMap k _ (lam * pqNumber p q (i.val - t))⁻¹) hmem
      rw [algebraMap_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at hinv
      have hidx : qhFinPrev hfin.orderOf_pos ⟨i.val - t, by omega⟩ =
          ⟨i.val - (t + 1), by omega⟩ :=
        Fin.ext (by rw [qhFinPrev_val_pos hfin.orderOf_pos (by dsimp; omega)]; dsimp; omega)
      rwa [hidx] at hinv
  rw [qhV3_equivFun_symm_single]
  rcases le_total i.val j.val with hij | hji
  · exact (Fin.ext (Nat.add_sub_of_le hij) : ⟨i.val + (j.val - i.val), _⟩ = j) ▸
      hup (j.val - i.val) (by omega)
  · exact (Fin.ext (Nat.sub_sub_self hji) : ⟨i.val - (i.val - j.val), _⟩ = j) ▸
      hdown (i.val - j.val) (by omega)

/-- `qhV3` is $x$-torsion. -/
theorem qhV3_x_isElemRightTorsion (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hpq : p * q ≠ 1)
    (hfin : IsOfFinOrder (p * q)) (lam : k) :
    IsElemRightTorsion (qhX k p q) (qhV3 hp₀ hq₀ hpq hfin lam) :=
  isElemRightTorsion_of_prev hfin.orderOf_pos (qhV3.equivFun hp₀ hq₀ hpq hfin lam)
    (c := fun i ↦ lam * pqNumber p q i.val) (by simp)
    (fun i ↦ by rw [qhV3_equivFun_symm_single]; exact qhV3_op_qhX i)

/-- `qhV3` is $y$-torsion. -/
theorem qhV3_y_isElemRightTorsion (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hpq : p * q ≠ 1)
    (hfin : IsOfFinOrder (p * q)) (lam : k) :
    IsElemRightTorsion (qhY k p q) (qhV3 hp₀ hq₀ hpq hfin lam) :=
  isElemRightTorsion_of_next hfin.orderOf_pos (qhV3.equivFun hp₀ hq₀ hpq hfin lam)
    (c := qhV3.yCoeff (k := k) (orderOf (p * q)))
    (by have := hfin.orderOf_pos
        have hnot : ¬ (orderOf (p * q) - 1 + 1 < orderOf (p * q)) := by omega
        simp [qhV3.yCoeff, hnot])
    (fun i ↦ by rw [qhV3_equivFun_symm_single]; exact qhV3_op_qhY i)

/-- `qhV3` is $z$-torsionfree whenever $\lambda \neq 0$. -/
theorem qhV3_z_isElemRightTorsionFree (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hpq : p * q ≠ 1)
    (hfin : IsOfFinOrder (p * q)) {lam : k} (hlam : lam ≠ 0) :
    IsElemRightTorsionFree (qhZ k p q) (qhV3 hp₀ hq₀ hpq hfin lam) :=
  qhFin_diag_torsionFree (qhV3.equivFun hp₀ hq₀ hpq hfin lam)
    (fun i ↦ (p⁻¹) ^ i.val * lam) (fun i ↦ mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp₀)) hlam)
    (fun i ↦ by rw [qhV3_equivFun_symm_single, qhV3_op_qhZ])

/-- `qhV3` is $\theta$-torsionfree whenever $\lambda \neq 0$. -/
theorem qhV3_theta_isElemRightTorsionFree (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hpq : p * q ≠ 1)
    (hfin : IsOfFinOrder (p * q)) {lam : k} (hlam : lam ≠ 0) :
    IsElemRightTorsionFree (qhTheta k p q) (qhV3 hp₀ hq₀ hpq hfin lam) :=
  qhFin_diag_torsionFree (qhV3.equivFun hp₀ hq₀ hpq hfin lam)
    (fun i ↦ q ^ i.val * lam) (fun i ↦ mul_ne_zero (pow_ne_zero _ hq₀) hlam)
    (fun i ↦ by rw [qhV3_equivFun_symm_single, qhV3_op_qhTheta])

end V3Inst
end V3

end Papers.arxiv_2402_03793
