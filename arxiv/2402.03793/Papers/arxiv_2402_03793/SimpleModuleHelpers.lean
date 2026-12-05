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

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2402_03793.Defs

import Mathlib.LinearAlgebra.StdBasis

/-!
# Shared Module-Theory Helpers for $\mathcal{H}_{p,q}$ Simple Representations

Provides finite-index cyclic shift permutations, generator-level $\mathcal{H}_{p,q}^{\mathrm{op}}$-
linearity constructors, $(p, q)$-number root-of-unity modular helpers, cyclic/diagonal endomorphism
constructors (`qhDiagEnd`, `qhNextEnd`, `qhPrevEnd`), and shared simplicity and torsion criteria
used across Sections 5 and 7 of Bera, Mandal, and Nandy (`arXiv:2402.03793v1`) under standard Lean
axioms.
-/

public noncomputable section

namespace Papers.arxiv_2402_03793

/-! ### 1. Cyclic index shifts on `Fin d` -/

section IndexShifts

/-- Cyclic successor `i ↦ (i + 1) mod d` on `Fin d` for `0 < d`. -/
@[expose] def qhFinNext {d : ℕ} (hd : 0 < d) (i : Fin d) : Fin d :=
  ⟨(i.val + 1) % d, Nat.mod_lt _ hd⟩

/-- Cyclic predecessor `i ↦ (i - 1) mod d` on `Fin d` for `0 < d`. -/
@[expose] def qhFinPrev {d : ℕ} (hd : 0 < d) (i : Fin d) : Fin d :=
  ⟨(i.val + d - 1) % d, Nat.mod_lt _ hd⟩

/-- Cyclic successor cancels cyclic predecessor. -/
@[simp] theorem qhFinNext_qhFinPrev {d : ℕ} (hd : 0 < d) (i : Fin d) :
    qhFinNext hd (qhFinPrev hd i) = i := by
  ext; dsimp [qhFinNext, qhFinPrev]
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Cyclic predecessor cancels cyclic successor. -/
@[simp] theorem qhFinPrev_qhFinNext {d : ℕ} (hd : 0 < d) (i : Fin d) :
    qhFinPrev hd (qhFinNext hd i) = i := by
  ext; dsimp [qhFinNext, qhFinPrev]
  by_cases h : i.val + 1 < d
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + d - 1 = i.val + d by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  · have hi : i.val + 1 = d := by omega
    rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hd Nat.one_pos)]; omega

/-- Equivalence between `j = qhFinPrev hd i` and `i = qhFinNext hd j`. -/
theorem eq_qhFinPrev_iff_eq_qhNext {d : ℕ} (hd : 0 < d) (i j : Fin d) :
    j = qhFinPrev hd i ↔ i = qhFinNext hd j :=
  ⟨fun h ↦ by subst h; exact (qhFinNext_qhFinPrev hd i).symm,
   fun h ↦ by subst h; exact (qhFinPrev_qhFinNext hd j).symm⟩

/-- Coordinate value of `qhFinNext hd i`. -/
theorem qhFinNext_val {d : ℕ} (hd : 0 < d) (i : Fin d) :
    (qhFinNext hd i).val = (i.val + 1) % d := (rfl)

/-- Value of `qhFinNext hd i` when `i.val + 1 < d`. -/
theorem qhFinNext_val_lt {d : ℕ} (hd : 0 < d) {i : Fin d} (h : i.val + 1 < d) :
    (qhFinNext hd i).val = i.val + 1 := Nat.mod_eq_of_lt h

/-- When `i.val + 1 = d`, `qhFinNext hd i` wraps to `⟨0, hd⟩`. -/
theorem qhFinNext_eq_zero {d : ℕ} (hd : 0 < d) {i : Fin d} (h : i.val + 1 = d) :
    qhFinNext hd i = ⟨0, hd⟩ :=
  Fin.ext (by rw [qhFinNext_val, h, Nat.mod_self])

/-- Value of `qhFinPrev hd i` when `0 < i.val`. -/
theorem qhFinPrev_val_pos {d : ℕ} (hd : 0 < d) {i : Fin d} (h : 0 < i.val) :
    (qhFinPrev hd i).val = i.val - 1 := by
  dsimp [qhFinPrev]; rw [show i.val + d - 1 = (i.val - 1) + d by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- Value of `qhFinPrev hd i` when `i.val = 0`. -/
theorem qhFinPrev_val_zero {d : ℕ} (hd : 0 < d) {i : Fin d} (h : i.val = 0) :
    (qhFinPrev hd i).val = d - 1 := by
  dsimp [qhFinPrev]; rw [h, zero_add]; exact Nat.mod_eq_of_lt (Nat.sub_lt hd Nat.one_pos)

/-- Coordinate value after `t` iterates of `qhFinNext hd`. -/
theorem iterate_qhFinNext_val {d : ℕ} (hd : 0 < d) (t : ℕ) (i : Fin d) :
    (Nat.iterate (qhFinNext hd) t i).val = (i.val + t) % d := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih => rw [Function.iterate_succ_apply', qhFinNext]; simp [ih, add_assoc]

/-- Transitivity of iterated `qhFinNext hd` on `Fin d`. -/
theorem exists_iterate_qhFinNext {d : ℕ} (hd : 0 < d) (i j : Fin d) :
    ∃ t : ℕ, Nat.iterate (qhFinNext hd) t i = j :=
  ⟨j.val + d - i.val, Fin.ext (by
    rw [iterate_qhFinNext_val, show i.val + (j.val + d - i.val) = j.val + d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])⟩

/-- Cyclic shift permutation `qhFinNext hd` on `Fin d`. -/
@[expose] def qhFinPerm {d : ℕ} (hd : 0 < d) : Equiv.Perm (Fin d) :=
  ⟨qhFinNext hd, qhFinPrev hd, qhFinPrev_qhFinNext hd, qhFinNext_qhFinPrev hd⟩

/-- Application of `qhFinPerm hd`. -/
@[simp] theorem qhFinPerm_apply {d : ℕ} (hd : 0 < d) (i : Fin d) :
    qhFinPerm hd i = qhFinNext hd i := (rfl)

/-- Application of `(qhFinPerm hd).symm`. -/
@[simp] theorem qhFinPerm_symm_apply {d : ℕ} (hd : 0 < d) (i : Fin d) :
    (qhFinPerm hd).symm i = qhFinPrev hd i := (rfl)

/-- Value of `((qhFinPerm hd ^ j) i).val` modulo `d`. -/
theorem qhFinPerm_pow_val {d : ℕ} (hd : 0 < d) (j : ℕ) (i : Fin d) :
    ((qhFinPerm hd ^ j) i).val = (i.val + j) % d := by
  induction j with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, qhFinPerm_apply]
    simp [qhFinNext, ih, add_assoc]

/-- Commutation of `qhFinPerm hd ^ j` with `qhFinNext hd`. -/
theorem qhFinPerm_pow_next {d : ℕ} (hd : 0 < d) (j : ℕ) (i : Fin d) :
    (qhFinPerm hd ^ j) (qhFinNext hd i) = qhFinNext hd ((qhFinPerm hd ^ j) i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, qhFinPerm_apply, Equiv.Perm.mul_apply, qhFinPerm_apply, ih]

/-- Commutation of `qhFinPerm hd ^ j` with `qhFinPrev hd`. -/
theorem qhFinPerm_pow_prev {d : ℕ} (hd : 0 < d) (j : ℕ) (i : Fin d) :
    (qhFinPerm hd ^ j) (qhFinPrev hd i) = qhFinPrev hd ((qhFinPerm hd ^ j) i) :=
  (qhFinPerm hd).injective (by
    rw [qhFinPerm_apply, qhFinPerm_apply, ← qhFinPerm_pow_next, qhFinNext_qhFinPrev,
      qhFinNext_qhFinPrev])

end IndexShifts

/-! ### 2. Generator-level right $\mathcal{H}_{p,q}$-linearity -/

section LinearOfGen
variable {k : Type*} [Field k] {p q : k} {M N : Type*}
  [AddCommGroup M] [Module k M] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ M]
  [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ N]
  [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ N]

/-- Promote a $k$-linear map commuting with `qhX`, `qhY`, `qhZ` to an
$\mathcal{H}_{p,q}^{\mathrm{op}}$-linear map. -/
def qhRightLinearMapOfGenerators (f : M →ₗ[k] N)
    (hx : ∀ m, f (MulOpposite.op (qhX k p q) • m) = MulOpposite.op (qhX k p q) • f m)
    (hy : ∀ m, f (MulOpposite.op (qhY k p q) • m) = MulOpposite.op (qhY k p q) • f m)
    (hz : ∀ m, f (MulOpposite.op (qhZ k p q) • m) = MulOpposite.op (qhZ k p q) • f m) :
    M →ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] N where
  toFun := f; map_add' := f.map_add
  map_smul' r m := by
    obtain ⟨u, rfl⟩ := MulOpposite.op_surjective r; dsimp only [RingHom.id_apply]
    induction u using qhInduction generalizing m with
    | hAlg c => rw [← MulOpposite.algebraMap_apply, algebraMap_smul, algebraMap_smul, f.map_smul]
    | hX => exact hx m | hY => exact hy m | hZ => exact hz m
    | hAdd a b ha hb => rw [MulOpposite.op_add, add_smul, add_smul, f.map_add, ha m, hb m]
    | hMul a b ha hb =>
      rw [MulOpposite.op_mul, mul_smul, mul_smul, hb (MulOpposite.op a • m), ha m]

/-- Evaluation of `qhRightLinearMapOfGenerators`. -/
@[simp] theorem qhRightLinearMapOfGenerators_apply (f : M →ₗ[k] N)
    (hx : ∀ m, f (MulOpposite.op (qhX k p q) • m) = MulOpposite.op (qhX k p q) • f m)
    (hy : ∀ m, f (MulOpposite.op (qhY k p q) • m) = MulOpposite.op (qhY k p q) • f m)
    (hz : ∀ m, f (MulOpposite.op (qhZ k p q) • m) = MulOpposite.op (qhZ k p q) • f m) (m : M) :
    qhRightLinearMapOfGenerators f hx hy hz m = f m := (rfl)

/-- Promote a $k$-linear equivalence commuting with `qhX`, `qhY`, `qhZ` to an
$\mathcal{H}_{p,q}^{\mathrm{op}}$-linear equivalence. -/
def qhRightLinearEquivOfGenerators (e : M ≃ₗ[k] N)
    (hx : ∀ m, e (MulOpposite.op (qhX k p q) • m) = MulOpposite.op (qhX k p q) • e m)
    (hy : ∀ m, e (MulOpposite.op (qhY k p q) • m) = MulOpposite.op (qhY k p q) • e m)
    (hz : ∀ m, e (MulOpposite.op (qhZ k p q) • m) = MulOpposite.op (qhZ k p q) • e m) :
    M ≃ₗ[(QuantumHeisenberg k p q)ᵐᵒᵖ] N :=
  { qhRightLinearMapOfGenerators e.toLinearMap hx hy hz with
    invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv }

/-- Evaluation of `qhRightLinearEquivOfGenerators`. -/
@[simp] theorem qhRightLinearEquivOfGenerators_apply (e : M ≃ₗ[k] N)
    (hx : ∀ m, e (MulOpposite.op (qhX k p q) • m) = MulOpposite.op (qhX k p q) • e m)
    (hy : ∀ m, e (MulOpposite.op (qhY k p q) • m) = MulOpposite.op (qhY k p q) • e m)
    (hz : ∀ m, e (MulOpposite.op (qhZ k p q) • m) = MulOpposite.op (qhZ k p q) • e m) (m : M) :
    qhRightLinearEquivOfGenerators e hx hy hz m = e m := (rfl)

end LinearOfGen

/-! ### 3. Root-of-unity and $(p, q)$-number modular helpers -/

section RootHelpers

/-- If $p$ is a primitive $m$-th root of unity, then $p^{\mathrm{lcm}(m, n)} = 1$. -/
theorem pow_lcm_left_eq_one {k : Type*} [Field k] {p : k} {m : ℕ} (n : ℕ)
    (hp : IsPrimitiveRoot p m) : p ^ Nat.lcm m n = 1 :=
  (hp.pow_eq_one_iff_dvd _).mpr (Nat.dvd_lcm_left m n)

/-- If $q$ is a primitive $n$-th root of unity, then $q^{\mathrm{lcm}(m, n)} = 1$. -/
theorem pow_lcm_right_eq_one {k : Type*} [Field k] {q : k} (m : ℕ) {n : ℕ}
    (hq : IsPrimitiveRoot q n) : q ^ Nat.lcm m n = 1 :=
  (hq.pow_eq_one_iff_dvd _).mpr (Nat.dvd_lcm_right m n)

/-- For primitive roots of unity $p, q$ of positive orders $m, n$, $pq$ has finite order. -/
theorem isOfFinOrder_mul_of_isPrimitiveRoot {k : Type*} [Field k] {p q : k} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n) :
    IsOfFinOrder (p * q) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.lcm m n, Nat.lcm_pos hm hn,
    by rw [mul_pow, pow_lcm_left_eq_one n hp, pow_lcm_right_eq_one m hq, mul_one]⟩

/-- If $pq \neq 1$ has finite multiplicative order, then $1 < \mathrm{ord}(pq)$. -/
theorem one_lt_orderOf_mul {k : Type*} [Field k] {p q : k} (hpq : p * q ≠ 1)
    (hfin : IsOfFinOrder (p * q)) : 1 < orderOf (p * q) := by
  have := hfin.orderOf_pos
  have : orderOf (p * q) ≠ 1 := fun h1 ↦ hpq (by simpa [h1] using pow_orderOf_eq_one (p * q))
  omega

/-- When $p \neq 0$, $pq \neq 1$, and $0 < j < \mathrm{ord}(pq)$, $[j]_{p,q} \neq 0$. -/
theorem pqNumber_ne_zero_of_lt_orderOf {k : Type*} [Field k] {p q : k} (hp₀ : p ≠ 0)
    (hpq : p * q ≠ 1) {j : ℕ} (hj₀ : 0 < j) (hjr : j < orderOf (p * q)) :
    pqNumber p q j ≠ 0 :=
  (pqNumber_eq_zero_iff hp₀ hpq).not.mpr (pow_ne_one_of_lt_orderOf hj₀.ne' hjr)

/-- When $p \neq 0$ and $pq \neq 1$, $[\mathrm{ord}(pq)]_{p,q} = 0$. -/
theorem pqNumber_orderOf_eq_zero {k : Type*} [Field k] {p q : k} (hp₀ : p ≠ 0)
    (hpq : p * q ≠ 1) : pqNumber p q (orderOf (p * q)) = 0 :=
  (pqNumber_eq_zero_iff hp₀ hpq).mpr (pow_orderOf_eq_one (p * q))

/-- Modular power reduction $x^{t \bmod l} = x^t$ when $x^l = 1$. -/
theorem pow_mod_eq_of_pow_eq_one {k : Type*} [Field k] {x : k} {l : ℕ}
    (hx : x ^ l = 1) (t : ℕ) : x ^ (t % l) = x ^ t := by
  conv_rhs => rw [← Nat.div_add_mod t l, pow_add, pow_mul, hx, one_pow, one_mul]

/-- Modular inverse-power reduction $(x^{-1})^{t \bmod l} = (x^{-1})^t$ when $x^l = 1$. -/
theorem inv_pow_mod_eq_of_pow_eq_one {k : Type*} [Field k] {x : k} {l : ℕ}
    (hx : x ^ l = 1) (t : ℕ) : (x⁻¹) ^ (t % l) = (x⁻¹) ^ t :=
  pow_mod_eq_of_pow_eq_one (by rw [inv_pow, hx, inv_one]) t

/-- Modular $(p, q)$-number reduction when $p^l = 1$ and $q^l = 1$. -/
theorem pqNumber_mod_eq_of_pow_eq_one {k : Type*} [Field k] {p q : k} {l : ℕ}
    (hp₀ : p ≠ 0) (hpq : p * q ≠ 1) (hp : p ^ l = 1) (hq : q ^ l = 1) (t : ℕ) :
    pqNumber p q (t % l) = pqNumber p q t := by
  rw [pqNumber_eq_div hp₀ hpq, pqNumber_eq_div hp₀ hpq,
    pow_mod_eq_of_pow_eq_one hq t, inv_pow_mod_eq_of_pow_eq_one hp t]

end RootHelpers

/-! ### 4. Coordinate-basis endomorphisms, torsion, and simplicity criteria -/

section BasisAction

/-- Right scalar multiplication commutes with base-field scalar multiplication. -/
theorem qh_op_smul_smul {k : Type*} [Field k] {p q : k} {V : Type*} [AddCommGroup V]
    [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V] (c : k) (u : QuantumHeisenberg k p q)
    (v : V) : MulOpposite.op u • (c • v) = c • (MulOpposite.op u • v) := by
  rw [← algebraMap_smul (QuantumHeisenberg k p q)ᵐᵒᵖ, ← mul_smul,
    ← Algebra.commutes c (MulOpposite.op u), mul_smul, algebraMap_smul]

/-- Expansion of a vector `v : V` along `e : V ≃ₗ[k] (Fin d → k)`. -/
theorem qhFin_rep {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ}
    (e : V ≃ₗ[k] (Fin d → k)) (v : V) : v = ∑ i : Fin d, e v i • e.symm (Pi.single i 1) := by
  apply e.injective; simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- Coordinate action of a diagonal generator on `v : V`. -/
theorem qhFin_diag_coord {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {p q : k}
    [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V] [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    {d : ℕ} (e : V ≃ₗ[k] (Fin d → k)) {u : QuantumHeisenberg k p q} (γ : Fin d → k)
    (hu : ∀ i, MulOpposite.op u • e.symm (Pi.single i 1) = γ i • e.symm (Pi.single i 1))
    (v : V) (i : Fin d) : e (MulOpposite.op u • v) i = γ i * e v i := by
  conv_lhs => rw [qhFin_rep e v, Finset.smul_sum]
  simp_rw [qh_op_smul_smul, hu, smul_smul, map_sum, map_smul, LinearEquiv.apply_symm_apply]
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]

/-- Injective right action implies `IsElemRightTorsionFree`. -/
theorem isElemRightTorsionFree_of_injective {A M : Type*} [Ring A] [AddCommGroup M]
    [Module Aᵐᵒᵖ M] {a : A} (hinj : Function.Injective (fun m : M ↦ MulOpposite.op a • m)) :
    IsElemRightTorsionFree a M := by
  rw [isElemRightTorsionFree_iff]; rintro m ⟨i, hi⟩
  induction i with
  | zero => simpa using hi
  | succ i ih =>
    rw [pow_succ, MulOpposite.op_mul, mul_smul] at hi
    exact ih (hinj (hi.trans (smul_zero _).symm))

/-- Diagonal action with all nonzero eigenvalues is torsionfree. -/
theorem qhFin_diag_torsionFree {k V : Type*} [Field k] {p q : k} [AddCommGroup V]
    [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V] {d : ℕ} (e : V ≃ₗ[k] (Fin d → k))
    {u : QuantumHeisenberg k p q} (γ : Fin d → k) (hγ : ∀ i, γ i ≠ 0)
    (hu : ∀ i, MulOpposite.op u • e.symm (Pi.single i 1) = γ i • e.symm (Pi.single i 1)) :
    IsElemRightTorsionFree u V :=
  isElemRightTorsionFree_of_injective fun v₁ v₂ h ↦ e.injective <| funext fun j ↦ by
    have hj := congrArg (fun w ↦ e w j) h
    dsimp only at hj; simp_rw [qhFin_diag_coord e γ hu] at hj; exact mul_left_cancel₀ (hγ j) hj

/-- Diagonal $k$-linear endomorphism scaling coordinate `i` by `α i` via `e`. -/
def qhDiagEnd {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ}
    (e : V ≃ₗ[k] (Fin d → k)) (α : Fin d → k) : Module.End k V where
  toFun v := e.symm (fun i ↦ α i * e v i)
  map_add' u v := by apply e.injective; ext i; simp [mul_add]
  map_smul' c v := by apply e.injective; ext i; simp [mul_left_comm]

private def qhPermEnd {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ}
    (e : V ≃ₗ[k] (Fin d → k)) (σ : Equiv.Perm (Fin d)) (c : Fin d → k) : Module.End k V where
  toFun v := e.symm (fun j ↦ c (σ.symm j) * e v (σ.symm j))
  map_add' u v := by apply e.injective; ext j; simp [mul_add]
  map_smul' r v := by apply e.injective; ext j; simp [mul_left_comm]

/-- Weighted cyclic-forward endomorphism sending `v_i` to `c i • v_{i+1}` via `e`. -/
def qhNextEnd {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ} (hd : 0 < d)
    (e : V ≃ₗ[k] (Fin d → k)) (c : Fin d → k) : Module.End k V :=
  qhPermEnd e (qhFinPerm hd) c

/-- Weighted cyclic-backward endomorphism sending `v_i` to `c i • v_{i-1}` via `e`. -/
def qhPrevEnd {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ} (hd : 0 < d)
    (e : V ≃ₗ[k] (Fin d → k)) (c : Fin d → k) : Module.End k V :=
  qhPermEnd e (qhFinPerm hd).symm c

private lemma qhPermEnd_vec {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ}
    (e : V ≃ₗ[k] (Fin d → k)) (σ : Equiv.Perm (Fin d)) (c : Fin d → k) (i : Fin d) :
    qhPermEnd e σ c (e.symm (Pi.single i 1)) = c i • e.symm (Pi.single (σ i) 1) := by
  apply e.injective; ext j; simp only [qhPermEnd, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h1 : σ.symm j = i
  · have h2 : j = σ i := by rw [← h1, Equiv.apply_symm_apply]
    subst h2; simp
  · have h2 : j ≠ σ i := fun h ↦ h1 (by rw [h, Equiv.symm_apply_apply])
    simp [h1, h2]

private lemma qhPermEnd_injective {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ}
    (e : V ≃ₗ[k] (Fin d → k)) (σ : Equiv.Perm (Fin d)) (c : Fin d → k) (hc : ∀ i, c i ≠ 0) :
    Function.Injective (qhPermEnd e σ c) := fun _ _ h ↦ e.injective <| funext fun i ↦ by
  have hi := congrArg (fun w ↦ e w (σ i)) h
  simp only [qhPermEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
    Equiv.symm_apply_apply] at hi
  exact mul_left_cancel₀ (hc i) hi

private lemma qhPermEnd_comp_qhDiagEnd {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {d : ℕ} (e : V ≃ₗ[k] (Fin d → k)) (σ : Equiv.Perm (Fin d)) (c α : Fin d → k) (s : k)
    (h : ∀ i : Fin d, c i * α i = s * (α (σ i) * c i)) :
    qhPermEnd e σ c ∘ₗ qhDiagEnd e α = s • (qhDiagEnd e α ∘ₗ qhPermEnd e σ c) := by
  apply ((Pi.basisFun k (Fin d)).map e.symm).ext; intro i
  simp only [Module.Basis.map_apply, Pi.basisFun_apply, LinearMap.comp_apply,
    LinearMap.smul_apply]
  have hdiag : qhDiagEnd e α (e.symm (Pi.single i 1)) = α i • e.symm (Pi.single i 1) := by
    apply e.injective; ext j; simp only [qhDiagEnd, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hij <;> simp [hij]
  rw [hdiag, map_smul, qhPermEnd_vec, map_smul]
  have hdiag' : qhDiagEnd e α (e.symm (Pi.single (σ i) 1)) =
      α (σ i) • e.symm (Pi.single (σ i) 1) := by
    apply e.injective; ext j; simp only [qhDiagEnd, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hij <;> simp [hij]
  rw [hdiag', smul_smul, smul_smul, smul_smul]; congr 1; rw [mul_comm (α i) (c i), h i]; ring

private lemma qhPermEnd_comm {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ}
    (e : V ≃ₗ[k] (Fin d → k)) (σ : Equiv.Perm (Fin d)) (cX cY α : Fin d → k) (q : k)
    (h : ∀ i : Fin d, cY i * cX (σ.symm i) - q * (cX i * cY (σ i)) = α i) :
    qhPermEnd e σ cX ∘ₗ qhPermEnd e σ.symm cY - q • (qhPermEnd e σ.symm cY ∘ₗ qhPermEnd e σ cX) =
      qhDiagEnd e α := by
  apply ((Pi.basisFun k (Fin d)).map e.symm).ext; intro i
  simp only [Module.Basis.map_apply, Pi.basisFun_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, qhPermEnd_vec, map_smul,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply, smul_smul, ← sub_smul]
  have hdiag : qhDiagEnd e α (e.symm (Pi.single i 1)) = α i • e.symm (Pi.single i 1) := by
    apply e.injective; ext j; simp only [qhDiagEnd, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hij <;> simp [hij]
  rw [hdiag]; congr 1; exact h i

/-- Action of `qhDiagEnd e α` on basis vector `e.symm (Pi.single i 1)`. -/
theorem qhDiagEnd_vec {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ}
    (e : V ≃ₗ[k] (Fin d → k)) (α : Fin d → k) (i : Fin d) :
    qhDiagEnd e α (e.symm (Pi.single i 1)) = α i • e.symm (Pi.single i 1) := by
  apply e.injective; ext j; simp only [qhDiagEnd, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h <;> simp [h]

/-- Action of `qhNextEnd hd e c` on basis vector `e.symm (Pi.single i 1)`. -/
theorem qhNextEnd_vec {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ}
    (hd : 0 < d) (e : V ≃ₗ[k] (Fin d → k)) (c : Fin d → k) (i : Fin d) :
    qhNextEnd hd e c (e.symm (Pi.single i 1)) = c i • e.symm (Pi.single (qhFinNext hd i) 1) :=
  qhPermEnd_vec e (qhFinPerm hd) c i

/-- Action of `qhPrevEnd hd e c` on basis vector `e.symm (Pi.single i 1)`. -/
theorem qhPrevEnd_vec {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ}
    (hd : 0 < d) (e : V ≃ₗ[k] (Fin d → k)) (c : Fin d → k) (i : Fin d) :
    qhPrevEnd hd e c (e.symm (Pi.single i 1)) = c i • e.symm (Pi.single (qhFinPrev hd i) 1) :=
  qhPermEnd_vec e (qhFinPerm hd).symm c i

/-- Injectivity of `qhNextEnd hd e c` when all weights are nonzero. -/
theorem qhNextEnd_injective {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ}
    (hd : 0 < d) (e : V ≃ₗ[k] (Fin d → k)) (c : Fin d → k) (hc : ∀ i, c i ≠ 0) :
    Function.Injective (qhNextEnd hd e c) :=
  qhPermEnd_injective e (qhFinPerm hd) c hc

/-- Injectivity of `qhPrevEnd hd e c` when all weights are nonzero. -/
theorem qhPrevEnd_injective {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ}
    (hd : 0 < d) (e : V ≃ₗ[k] (Fin d → k)) (c : Fin d → k) (hc : ∀ i, c i ≠ 0) :
    Function.Injective (qhPrevEnd hd e c) :=
  qhPermEnd_injective e (qhFinPerm hd).symm c hc

/-- Skew-commutation `qhNextEnd hd e c ∘ₗ qhDiagEnd e α = s • (qhDiagEnd e α ∘ₗ qhNextEnd ...)`. -/
theorem qhNextEnd_comp_qhDiagEnd {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ}
    (hd : 0 < d) (e : V ≃ₗ[k] (Fin d → k)) (c α : Fin d → k) (s : k)
    (h : ∀ i : Fin d, c i * α i = s * (α (qhFinNext hd i) * c i)) :
    qhNextEnd hd e c ∘ₗ qhDiagEnd e α = s • (qhDiagEnd e α ∘ₗ qhNextEnd hd e c) :=
  qhPermEnd_comp_qhDiagEnd e (qhFinPerm hd) c α s h

/-- Skew-commutation `qhPrevEnd hd e c ∘ₗ qhDiagEnd e α = s • (qhDiagEnd e α ∘ₗ qhPrevEnd ...)`. -/
theorem qhPrevEnd_comp_qhDiagEnd {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ}
    (hd : 0 < d) (e : V ≃ₗ[k] (Fin d → k)) (c α : Fin d → k) (s : k)
    (h : ∀ i : Fin d, c i * α i = s * (α (qhFinPrev hd i) * c i)) :
    qhPrevEnd hd e c ∘ₗ qhDiagEnd e α = s • (qhDiagEnd e α ∘ₗ qhPrevEnd hd e c) :=
  qhPermEnd_comp_qhDiagEnd e (qhFinPerm hd).symm c α s h

/-- Quantum commutator `qhNextEnd ∘ qhPrevEnd - q • (qhPrevEnd ∘ qhNextEnd) = qhDiagEnd`. -/
theorem qhNextEnd_comm_qhPrevEnd {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ}
    (hd : 0 < d) (e : V ≃ₗ[k] (Fin d → k)) (cX cY α : Fin d → k) (q : k)
    (h : ∀ i : Fin d, cY i * cX (qhFinPrev hd i) - q * (cX i * cY (qhFinNext hd i)) = α i) :
    qhNextEnd hd e cX ∘ₗ qhPrevEnd hd e cY - q • (qhPrevEnd hd e cY ∘ₗ qhNextEnd hd e cX) =
      qhDiagEnd e α :=
  qhPermEnd_comm e (qhFinPerm hd) cX cY α q h

/-- Quantum commutator `qhPrevEnd ∘ qhNextEnd - q • (qhNextEnd ∘ qhPrevEnd) = qhDiagEnd`. -/
theorem qhPrevEnd_comm_qhNextEnd {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {d : ℕ}
    (hd : 0 < d) (e : V ≃ₗ[k] (Fin d → k)) (cX cY α : Fin d → k) (q : k)
    (h : ∀ i : Fin d, cY i * cX (qhFinNext hd i) - q * (cX i * cY (qhFinPrev hd i)) = α i) :
    qhPrevEnd hd e cX ∘ₗ qhNextEnd hd e cY - q • (qhNextEnd hd e cY ∘ₗ qhPrevEnd hd e cX) =
      qhDiagEnd e α :=
  qhPermEnd_comm e (qhFinPerm hd).symm cX cY α q h

/-- Ranked nilpotent action criterion for `IsElemRightTorsion`. -/
theorem isElemRightTorsion_of_rank {k V : Type*} [Field k] {p q : k} [AddCommGroup V]
    [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V] {d : ℕ} (e : V ≃ₗ[k] (Fin d → k))
    {a : QuantumHeisenberg k p q} (f : Fin d → Fin d) (c : Fin d → k) (rank : Fin d → ℕ)
    (h0 : ∀ i, rank i = 0 → c i = 0) (hlt : ∀ i, 0 < rank i → rank (f i) < rank i)
    (hrle : ∀ i, rank i < d)
    (ha : ∀ i, MulOpposite.op a • e.symm (Pi.single i 1) = c i • e.symm (Pi.single (f i) 1)) :
    IsElemRightTorsion a V := by
  have hpow : ∀ (t : ℕ) (i : Fin d), rank i < t →
      MulOpposite.op (a ^ t) • e.symm (Pi.single i 1) = 0 := fun t ↦ by
    induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      intro i hi; rw [pow_succ', MulOpposite.op_mul, mul_smul, ha i, qh_op_smul_smul]
      by_cases hr : rank i = 0
      · simp [h0 i hr]
      · rw [ih _ (lt_of_lt_of_le (hlt i (Nat.pos_of_ne_zero hr)) (by omega)), smul_zero]
  rw [isElemRightTorsion_iff]; intro v; refine ⟨d, ?_⟩
  conv_lhs => rw [qhFin_rep e v, Finset.smul_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [qh_op_smul_smul, hpow d i (hrle i), smul_zero]

/-- Decreasing cyclic-predecessor action annihilating `i = 0` is `IsElemRightTorsion`. -/
theorem isElemRightTorsion_of_prev {k V : Type*} [Field k] {p q : k} [AddCommGroup V]
    [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V] {d : ℕ} (hd : 0 < d)
    (e : V ≃ₗ[k] (Fin d → k)) {a : QuantumHeisenberg k p q} {c : Fin d → k}
    (hc0 : c ⟨0, hd⟩ = 0)
    (ha : ∀ i, MulOpposite.op a • e.symm (Pi.single i 1) =
      c i • e.symm (Pi.single (qhFinPrev hd i) 1)) :
    IsElemRightTorsion a V :=
  isElemRightTorsion_of_rank e (qhFinPrev hd) c (fun i ↦ i.val)
    (fun i hi ↦ by have h0 : i = ⟨0, hd⟩ := Fin.ext hi; simpa [h0] using hc0)
    (fun i hi ↦ by rw [qhFinPrev_val_pos hd hi]; omega) (fun i ↦ i.isLt) ha

/-- Increasing cyclic-successor action annihilating `i = d - 1` is `IsElemRightTorsion`. -/
theorem isElemRightTorsion_of_next {k V : Type*} [Field k] {p q : k} [AddCommGroup V]
    [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V] {d : ℕ} (hd : 0 < d)
    (e : V ≃ₗ[k] (Fin d → k)) {a : QuantumHeisenberg k p q} {c : Fin d → k}
    (hc_last : c ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = 0)
    (ha : ∀ i, MulOpposite.op a • e.symm (Pi.single i 1) =
      c i • e.symm (Pi.single (qhFinNext hd i) 1)) :
    IsElemRightTorsion a V :=
  isElemRightTorsion_of_rank e (qhFinNext hd) c (fun i ↦ d - 1 - i.val)
    (fun i hi ↦ by
      have := i.isLt
      have hlast : i = ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      simpa [hlast] using hc_last)
    (fun i hi ↦ by have := i.isLt; rw [qhFinNext_val_lt hd (by omega)]; omega)
    (fun i ↦ by omega) ha

private lemma exists_basis_mem_of_diagonal {k : Type*} [Field k] {p q : k} {V : Type*}
    [AddCommGroup V] [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V] {d : ℕ}
    (W : Submodule (QuantumHeisenberg k p q)ᵐᵒᵖ V) (hW : W ≠ ⊥) (e : V ≃ₗ[k] (Fin d → k))
    (α β : Fin d → k)
    (hz : ∀ i, MulOpposite.op (qhZ k p q) • e.symm (Pi.single i 1) =
      α i • e.symm (Pi.single i 1))
    (ht : ∀ i, MulOpposite.op (qhTheta k p q) • e.symm (Pi.single i 1) =
      β i • e.symm (Pi.single i 1))
    (hsep : ∀ i j : Fin d, α i = α j → β i = β j → i = j) :
    ∃ i : Fin d, e.symm (Pi.single i 1) ∈ W := by
  classical
  let supp : V → Finset (Fin d) := fun w ↦ Finset.univ.filter fun t ↦ e w t ≠ 0
  have hstep : ∀ {c : ℕ} {w : V} (hwW : w ∈ W) (hc : (supp w).card ≤ c + 1)
      {i j : Fin d} (hiS : i ∈ supp w) (hjS : j ∈ supp w) {u : QuantumHeisenberg k p q}
      {γ : Fin d → k}
      (hu : ∀ t, MulOpposite.op u • e.symm (Pi.single t 1) = γ t • e.symm (Pi.single t 1))
      (hγ : γ j ≠ γ i), ∃ w' ∈ W, w' ≠ 0 ∧ (supp w').card ≤ c :=
    fun {c w} hwW hc {i j} hiS hjS {u γ} hu hγ ↦ by
      have hj0 : e w j ≠ 0 := (Finset.mem_filter.mp hjS).2
      let w' := MulOpposite.op u • w - γ i • w
      have hw'W : w' ∈ W := W.sub_mem (W.smul_mem _ hwW)
        (by rw [← algebraMap_smul (QuantumHeisenberg k p q)ᵐᵒᵖ]; exact W.smul_mem _ hwW)
      have hcoord : ∀ t, e w' t = (γ t - γ i) * e w t := fun t ↦ by
        simp only [w', map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          qhFin_diag_coord e γ hu w t]; ring
      have hsub : supp w' ⊆ (supp w).erase i := fun t ht' ↦ by
        have hne : (γ t - γ i) * e w t ≠ 0 := by rw [← hcoord]; exact (Finset.mem_filter.mp ht').2
        exact Finset.mem_erase.mpr ⟨fun hti ↦ hne (by rw [hti, sub_self, zero_mul]),
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun hwt ↦ hne (by rw [hwt, mul_zero])⟩⟩
      exact ⟨w', hw'W, fun h ↦ mul_ne_zero (sub_ne_zero.mpr hγ) hj0
        (by rw [← hcoord, h, map_zero, Pi.zero_apply]),
        by have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hiS] at this; omega⟩
  have hmain : ∀ c : ℕ, ∀ w ∈ W, w ≠ 0 → (supp w).card ≤ c →
      ∃ i : Fin d, e.symm (Pi.single i 1) ∈ W := fun c ↦ by
    induction c with
    | zero =>
      intro w _ hw0 hle; refine absurd (e.injective (funext fun i ↦ ?_)) hw0
      by_contra hi
      have hmem : i ∈ supp w := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using hi⟩
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)] at hmem
      exact Finset.notMem_empty i hmem
    | succ c ih =>
      intro w hwW hw0 hle
      obtain ⟨i, hiS⟩ : (supp w).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hmt ↦ hw0
        (e.injective (funext fun i ↦ by
          by_contra hi; have hmem : i ∈ supp w :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using hi⟩
          rw [hmt] at hmem; exact Finset.notMem_empty i hmem))
      have hi0 : e w i ≠ 0 := (Finset.mem_filter.mp hiS).2
      by_cases hcard1 : (supp w).card = 1
      · have huniq : ∀ j : Fin d, j ≠ i → e w j = 0 := fun j hji ↦ by
          by_contra hj0
          have h2 : 2 ≤ (supp w).card := by
            have hsub : {i, j} ⊆ supp w := Finset.insert_subset_iff.mpr
              ⟨hiS, Finset.singleton_subset_iff.mpr
                (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)⟩
            simpa [Finset.card_pair hji.symm] using Finset.card_le_card hsub
          omega
        have hw_eq : w = e w i • e.symm (Pi.single i 1) := by
          conv_lhs => rw [qhFin_rep e w]
          exact Finset.sum_eq_single i (fun j _ hji ↦ by rw [huniq j hji, zero_smul])
            (fun h ↦ absurd (Finset.mem_univ i) h)
        refine ⟨i, ?_⟩
        have hbi : e.symm (Pi.single i 1) = (e w i)⁻¹ • w := by
          conv_rhs => arg 2; rw [hw_eq]
          rw [smul_smul, inv_mul_cancel₀ hi0, one_smul]
        rw [hbi, ← algebraMap_smul (QuantumHeisenberg k p q)ᵐᵒᵖ]; exact W.smul_mem _ hwW
      · obtain ⟨j, hjS, hji⟩ := Finset.exists_mem_ne
          (Nat.lt_of_le_of_ne (Finset.card_pos.mpr ⟨i, hiS⟩) (Ne.symm hcard1)) i
        by_cases hα : α j = α i
        · obtain ⟨w', hw'W, hw'0, hcard'⟩ :=
            hstep hwW hle hiS hjS ht (fun hβ ↦ hji (hsep j i hα hβ))
          exact ih w' hw'W hw'0 hcard'
        · obtain ⟨w', hw'W, hw'0, hcard'⟩ := hstep hwW hle hiS hjS hz hα
          exact ih w' hw'W hw'0 hcard'
  obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hW
  exact hmain d w hwW hw0 ((Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin d))

/-- Simplicity criterion via separating $(z, \theta)$-eigenvalues and cyclic basis generation. -/
theorem isSimpleModule_of_basis_diag {k : Type*} [Field k] {p q : k} {V : Type*}
    [AddCommGroup V] [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V] {d : ℕ} (hd : 0 < d)
    (e : V ≃ₗ[k] (Fin d → k)) (α β : Fin d → k)
    (hz : ∀ i, MulOpposite.op (qhZ k p q) • e.symm (Pi.single i 1) =
      α i • e.symm (Pi.single i 1))
    (ht : ∀ i, MulOpposite.op (qhTheta k p q) • e.symm (Pi.single i 1) =
      β i • e.symm (Pi.single i 1))
    (hsep : ∀ i j : Fin d, α i = α j → β i = β j → i = j)
    (hgen : ∀ (W : Submodule (QuantumHeisenberg k p q)ᵐᵒᵖ V),
      (∃ i : Fin d, e.symm (Pi.single i 1) ∈ W) → ∀ j : Fin d, e.symm (Pi.single j 1) ∈ W) :
    IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V := by
  have hb0 : e.symm (Pi.single ⟨0, hd⟩ 1) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v ↦ e v ⟨0, hd⟩) h0; simp at h1
  have hnt : Nontrivial (Submodule (QuantumHeisenberg k p q)ᵐᵒᵖ V) :=
    ⟨⟨⊥, ⊤, fun h ↦ hb0 ((Submodule.mem_bot (R := (QuantumHeisenberg k p q)ᵐᵒᵖ)).mp
      (by rw [h]; exact Submodule.mem_top))⟩⟩
  refine { toIsSimpleOrder := { exists_pair_ne := hnt.exists_pair_ne, eq_bot_or_eq_top := ?_ } }
  intro W; by_cases hW : W = ⊥
  · exact Or.inl hW
  · refine Or.inr (Submodule.eq_top_iff'.mpr fun v ↦ ?_)
    have hall := hgen W (exists_basis_mem_of_diagonal W hW e α β hz ht hsep)
    rw [qhFin_rep e v]; refine W.sum_mem fun i _ ↦ ?_
    rw [← algebraMap_smul (QuantumHeisenberg k p q)ᵐᵒᵖ]; exact W.smul_mem _ (hall i)

/-- Action of $a^d$ on a module whose basis vectors satisfy `a`-cyclic shift `v_i a = μ v_{i+1}`. -/
theorem qhCyclicNext_pow_eq {k V : Type*} [Field k] {p q : k} [AddCommGroup V] [Module k V]
    [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V] [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    {d : ℕ} (hd : 0 < d) (e : V ≃ₗ[k] (Fin d → k)) (a : QuantumHeisenberg k p q) (μ : k)
    (ha : ∀ i : Fin d, MulOpposite.op a • e.symm (Pi.single i 1) =
      μ • e.symm (Pi.single (qhFinNext hd i) 1)) (v : V) :
    MulOpposite.op (a ^ d) • v = μ ^ d • v := by
  have hbasis : ∀ (t : ℕ) (i : Fin d), MulOpposite.op (a ^ t) • e.symm (Pi.single i 1) =
      μ ^ t • e.symm (Pi.single (Nat.iterate (qhFinNext hd) t i) 1) := fun t ↦ by
    induction t with
    | zero => intro i; simp
    | succ t ih =>
      intro i; rw [pow_succ', MulOpposite.op_mul, mul_smul, ha i, qh_op_smul_smul, ih,
        Function.iterate_succ_apply, smul_smul, pow_succ']
  have hl : ∀ i : Fin d, Nat.iterate (qhFinNext hd) d i = i := fun i ↦
    Fin.ext (by rw [iterate_qhFinNext_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
  conv_lhs => rw [qhFin_rep e v, Finset.smul_sum]
  conv_rhs => rw [qhFin_rep e v, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [qh_op_smul_smul, hbasis d i, hl i, smul_smul, smul_smul, mul_comm]

/-- Simplicity criterion via separating $(z, \theta)$-eigenvalues and cyclic shift `a`. -/
theorem isSimpleModule_of_cyclicNext {k V : Type*} [Field k] {p q : k} [AddCommGroup V]
    [Module k V] [Module (QuantumHeisenberg k p q)ᵐᵒᵖ V]
    [IsScalarTower k (QuantumHeisenberg k p q)ᵐᵒᵖ V] {d : ℕ} (hd : 0 < d)
    (e : V ≃ₗ[k] (Fin d → k)) (α β : Fin d → k) (a : QuantumHeisenberg k p q) {μ : k}
    (hμ : μ ≠ 0)
    (hz : ∀ i, MulOpposite.op (qhZ k p q) • e.symm (Pi.single i 1) =
      α i • e.symm (Pi.single i 1))
    (ht : ∀ i, MulOpposite.op (qhTheta k p q) • e.symm (Pi.single i 1) =
      β i • e.symm (Pi.single i 1))
    (hsep : ∀ i j : Fin d, α i = α j → β i = β j → i = j)
    (ha : ∀ i, MulOpposite.op a • e.symm (Pi.single i 1) =
      μ • e.symm (Pi.single (qhFinNext hd i) 1)) :
    IsSimpleModule (QuantumHeisenberg k p q)ᵐᵒᵖ V := by
  refine isSimpleModule_of_basis_diag hd e α β hz ht hsep fun W ⟨i, hiW⟩ j ↦ ?_
  have hiter : ∀ t : ℕ, e.symm (Pi.single (Nat.iterate (qhFinNext hd) t i) 1) ∈ W := fun t ↦ by
    induction t with
    | zero => exact hiW
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have hmem := W.smul_mem (MulOpposite.op a) ih; rw [ha] at hmem
      have hinv := W.smul_mem (algebraMap k _ μ⁻¹) hmem
      rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul] at hinv
  obtain ⟨t, rfl⟩ := exists_iterate_qhFinNext hd i j; exact hiter t

/-- Pair separation when orders divide `d` jointly. -/
theorem sep_pow_pair {k : Type*} [Field k] {a b : k} (ha₀ : a ≠ 0) (hb₀ : b ≠ 0)
    {d : ℕ} (hdvd : ∀ t : ℕ, a ^ t = 1 → b ^ t = 1 → d ∣ t)
    {i j : Fin d} (ha_eq : a ^ (i : ℕ) = a ^ (j : ℕ)) (hb_eq : b ^ (i : ℕ) = b ^ (j : ℕ)) :
    i = j := by
  have haux : ∀ u v : Fin d, u.val ≤ v.val → a ^ u.val = a ^ v.val → b ^ u.val = b ^ v.val →
      u = v := fun u v huv hau hbu ↦ by
    have h1 : a ^ (v.val - u.val) = 1 := mul_left_cancel₀ (pow_ne_zero u.val ha₀)
      (by rw [← pow_add, Nat.add_sub_of_le huv, mul_one, hau])
    have h2 : b ^ (v.val - u.val) = 1 := mul_left_cancel₀ (pow_ne_zero u.val hb₀)
      (by rw [← pow_add, Nat.add_sub_of_le huv, mul_one, hbu])
    have hlt : v.val - u.val < d := lt_of_le_of_lt (Nat.sub_le _ _) v.isLt
    exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt (hdvd _ h1 h2) hlt; omega)
  rcases le_total i.val j.val with hij | hji
  · exact haux i j hij ha_eq hb_eq
  · exact (haux j i hji ha_eq.symm hb_eq.symm).symm

/-- Pair separation $(p^i, q^{-i})$ on `Fin (Nat.lcm m n)`. -/
theorem sep_pow_pair_lcm {k : Type*} [Field k] {p q : k} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n)
    {i j : Fin (Nat.lcm m n)} (hp_eq : p ^ (i : ℕ) = p ^ (j : ℕ))
    (hq_eq : (q⁻¹) ^ (i : ℕ) = (q⁻¹) ^ (j : ℕ)) : i = j :=
  sep_pow_pair (hp.ne_zero hm.ne') (inv_ne_zero (hq.ne_zero hn.ne'))
    (fun t h1 h2 ↦ Nat.lcm_dvd ((hp.pow_eq_one_iff_dvd t).mp h1)
      ((hq.pow_eq_one_iff_dvd t).mp (by simpa [inv_pow] using h2))) hp_eq hq_eq

/-- Pair separation $(p^{-i}, q^i)$ on `Fin (orderOf (p * q))`. -/
theorem sep_pow_pair_orderOf {k : Type*} [Field k] {p q : k} (hp₀ : p ≠ 0) (hq₀ : q ≠ 0)
    {i j : Fin (orderOf (p * q))} (hp_eq : (p⁻¹) ^ (i : ℕ) = (p⁻¹) ^ (j : ℕ))
    (hq_eq : q ^ (i : ℕ) = q ^ (j : ℕ)) : i = j :=
  sep_pow_pair (inv_ne_zero hp₀) hq₀ (fun t h1 h2 ↦ orderOf_dvd_of_pow_eq_one (by
    have hp1 : p ^ t = 1 := by simpa [inv_pow] using h1
    rw [mul_pow, hp1, h2, mul_one])) hp_eq hq_eq

end BasisAction

end Papers.arxiv_2402_03793
