module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Tactic.FinCases
public import Papers.arxiv_2405_11108.Preliminaries

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The Lie Algebras $\mathcal{W}(a, b)$ and `[FKL]` Theorem `dif`

Constructs the Lie algebra `WittAB a b` ($\mathcal{W}(a, b)$) for `a, b : ℂ` on two copies of
`AddMonoidAlgebra ℂ ℤ`, equips it with its canonical `ℤ`-grading, and gives a self-contained proof
under standard Lean axioms of the `[FKL]` classification of $\frac{1}{2}$-derivations
(`Theorem dif`, `main.tex:480-486`):

- If `b ≠ -1`, every `1/2`-derivation of `WittAB a b` is trivial (`c • LinearMap.id`).
- If `b = -1`, every `1/2`-derivation `φ` of `WittAB a (-1)` has the form
  `φ (L m) = ∑ α_t L_{m+t} + ∑ β_t I_{m+t}`, `φ (I m) = ∑ α_t I_{m+t}` for finitely supported
  families `α, β : ℤ →₀ ℂ`.

## Main declarations

- `Papers.arxiv_2405_11108.eulerDeriv`, `Papers.arxiv_2405_11108.isMulDerivation_eulerDeriv`.
- `Papers.arxiv_2405_11108.WittAB`, `WittAB.L`, `WittAB.I`, `WittAB.basis`,
  `WittAB.lie_L_L`, `WittAB.lie_L_I`, `WittAB.lie_I_L`, `WittAB.lie_I_I`,
  `WittAB.grading`, `WittAB.instGradedLieAlgebra`.
- `Papers.arxiv_2405_11108.WittAB.halfDeriv_trivial_of_ne_neg_one`,
  `Papers.arxiv_2405_11108.WittAB.halfDeriv_neg_one`.

## Source correspondence

From `main.tex`:
- Subalgebra definition (`main.tex:475-476`): `WittAB`, `WittAB.lie_L_L`, `WittAB.lie_L_I`.
- Theorem `\label{dif}` (`main.tex:480-486`): `WittAB.halfDeriv_trivial_of_ne_neg_one` (`b ≠ -1`),
  `WittAB.halfDeriv_neg_one` (`b = -1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_11108

open scoped DirectSum

section EulerDerivation

/-- Canonical Euler derivation `e_m ↦ m • e_m` on `AddMonoidAlgebra ℂ ℤ`. -/
noncomputable def eulerDeriv :
    AddMonoidAlgebra ℂ ℤ →ₗ[ℂ] AddMonoidAlgebra ℂ ℤ :=
  (AddMonoidAlgebra.basis ℤ ℂ).constr ℂ fun m ↦
    (m : ℂ) • AddMonoidAlgebra.single m 1

theorem eulerDeriv_single (m : ℤ) :
    eulerDeriv (AddMonoidAlgebra.single m 1) =
      (m : ℂ) • AddMonoidAlgebra.single m 1 := by
  conv_lhs => rw [eulerDeriv, ← AddMonoidAlgebra.basis_apply, Module.Basis.constr_basis]

/-- `eulerDeriv` is a multiplicative derivation on `AddMonoidAlgebra ℂ ℤ`. -/
theorem isMulDerivation_eulerDeriv : eulerDeriv.IsMulDerivation := by
  rw [LinearMap.isMulDerivation_iff]
  intro x y
  induction x using AddMonoidAlgebra.induction_on with
  | of m =>
    induction y using AddMonoidAlgebra.induction_on with
    | of n =>
      simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd, AddMonoidAlgebra.single_mul_single,
        one_mul, eulerDeriv_single, mul_smul_comm, Int.cast_add, add_smul]
      abel
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [mul_add, add_mul, map_add, hy₁, hy₂]
      abel
    | smul r y hy =>
      simp only [mul_smul_comm, smul_mul_assoc, map_smul, hy, smul_add]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [add_mul, mul_add, map_add, hx₁, hx₂]
    abel
  | smul r x hx =>
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, hx, smul_add]

end EulerDerivation

/-- The Lie algebra `W(a, b)` over `ℂ` (`a, b : ℂ`), realized on two copies of
`AddMonoidAlgebra ℂ ℤ` representing `{L_m, I_m | m ∈ ℤ}`. -/
@[ext]
structure WittAB (a b : ℂ) where
  /-- `L`-component in `ℂ[ℤ]`. -/
  lVal : AddMonoidAlgebra ℂ ℤ
  /-- `I`-component in `ℂ[ℤ]`. -/
  iVal : AddMonoidAlgebra ℂ ℤ

namespace WittAB

section LinearStructure

variable {a b : ℂ}

noncomputable instance instAddCommGroup : AddCommGroup (WittAB a b) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.lVal + y.lVal, x.iVal + y.iVal⟩
  neg x := ⟨-x.lVal, -x.iVal⟩
  sub x y := ⟨x.lVal - y.lVal, x.iVal - y.iVal⟩
  nsmul n x := ⟨n • x.lVal, n • x.iVal⟩
  zsmul z x := ⟨z • x.lVal, z • x.iVal⟩
  add_assoc _ _ _ := WittAB.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := WittAB.ext (zero_add _) (zero_add _)
  add_zero _ := WittAB.ext (add_zero _) (add_zero _)
  nsmul_zero x := WittAB.ext (zero_nsmul x.lVal) (zero_nsmul x.iVal)
  nsmul_succ k x := WittAB.ext (succ_nsmul x.lVal k) (succ_nsmul x.iVal k)
  zsmul_zero' x := WittAB.ext (zero_zsmul x.lVal) (zero_zsmul x.iVal)
  zsmul_succ' k x :=
    WittAB.ext (SubNegMonoid.zsmul_succ' k x.lVal) (SubNegMonoid.zsmul_succ' k x.iVal)
  zsmul_neg' k x :=
    WittAB.ext (SubNegMonoid.zsmul_neg' k x.lVal) (SubNegMonoid.zsmul_neg' k x.iVal)
  neg_add_cancel _ := WittAB.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := WittAB.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := WittAB.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

noncomputable instance instInhabited : Inhabited (WittAB a b) := ⟨0⟩

noncomputable instance instModule : Module ℂ (WittAB a b) where
  smul r x := ⟨r • x.lVal, r • x.iVal⟩
  one_smul _ := WittAB.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := WittAB.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := WittAB.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := WittAB.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := WittAB.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul x := WittAB.ext (zero_smul ℂ x.lVal) (zero_smul ℂ x.iVal)

@[simp] theorem zero_lVal : (0 : WittAB a b).lVal = 0 := rfl
@[simp] theorem zero_iVal : (0 : WittAB a b).iVal = 0 := rfl
@[simp] theorem add_lVal (x y : WittAB a b) : (x + y).lVal = x.lVal + y.lVal := rfl
@[simp] theorem add_iVal (x y : WittAB a b) : (x + y).iVal = x.iVal + y.iVal := rfl
@[simp] theorem neg_lVal (x : WittAB a b) : (-x).lVal = -x.lVal := rfl
@[simp] theorem neg_iVal (x : WittAB a b) : (-x).iVal = -x.iVal := rfl
@[simp] theorem sub_lVal (x y : WittAB a b) : (x - y).lVal = x.lVal - y.lVal := rfl
@[simp] theorem sub_iVal (x y : WittAB a b) : (x - y).iVal = x.iVal - y.iVal := rfl
@[simp] theorem smul_lVal (r : ℂ) (x : WittAB a b) : (r • x).lVal = r • x.lVal := rfl
@[simp] theorem smul_iVal (r : ℂ) (x : WittAB a b) : (r • x).iVal = r • x.iVal := rfl

variable (a b)

/-- Canonical `ℂ`-linear equivalence `(ℂ[ℤ] × ℂ[ℤ]) ≃ₗ[ℂ] WittAB a b`. -/
@[expose] noncomputable def ofProd :
    (AddMonoidAlgebra ℂ ℤ × AddMonoidAlgebra ℂ ℤ) ≃ₗ[ℂ] WittAB a b where
  toFun p := ⟨p.1, p.2⟩
  invFun x := (x.lVal, x.iVal)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Basis generator `L_m` of `W(a, b)`. -/
@[expose] noncomputable def L (m : ℤ) : WittAB a b :=
  ⟨AddMonoidAlgebra.single m 1, 0⟩

/-- Basis generator `I_m` of `W(a, b)`. -/
@[expose] noncomputable def I (m : ℤ) : WittAB a b :=
  ⟨0, AddMonoidAlgebra.single m 1⟩

@[simp] theorem L_lVal (m : ℤ) : (L a b m).lVal = AddMonoidAlgebra.single m 1 := rfl
@[simp] theorem L_iVal (m : ℤ) : (L a b m).iVal = 0 := rfl
@[simp] theorem I_lVal (m : ℤ) : (I a b m).lVal = 0 := rfl
@[simp] theorem I_iVal (m : ℤ) : (I a b m).iVal = AddMonoidAlgebra.single m 1 := rfl

/-- Canonical `ℤ ⊕ ℤ`-indexed `ℂ`-basis of `WittAB a b`. -/
noncomputable def basis : Module.Basis (ℤ ⊕ ℤ) ℂ (WittAB a b) :=
  ((AddMonoidAlgebra.basis ℤ ℂ).prod (AddMonoidAlgebra.basis ℤ ℂ)).map (ofProd a b)

@[simp] theorem basis_inl (m : ℤ) : basis a b (Sum.inl m) = L a b m := by
  simp [basis, ofProd, L]

@[simp] theorem basis_inr (m : ℤ) : basis a b (Sum.inr m) = I a b m := by
  simp [basis, ofProd, I]

@[simp] theorem basis_repr_inl (x : WittAB a b) (m : ℤ) :
    (basis a b).repr x (Sum.inl m) = x.lVal.coeff m := by
  simp [basis, ofProd, AddMonoidAlgebra.basis, AddMonoidAlgebra.coeffLinearEquiv_apply]

@[simp] theorem basis_repr_inr (x : WittAB a b) (m : ℤ) :
    (basis a b).repr x (Sum.inr m) = x.iVal.coeff m := by
  simp [basis, ofProd, AddMonoidAlgebra.basis, AddMonoidAlgebra.coeffLinearEquiv_apply]

/-- Two `ℂ`-linear maps out of `WittAB a b` agree iff they agree on all `L m` and `I m`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {φ ψ : WittAB a b →ₗ[ℂ] M}
    (hL : ∀ m : ℤ, φ (L a b m) = ψ (L a b m))
    (hI : ∀ m : ℤ, φ (I a b m) = ψ (I a b m)) : φ = ψ := by
  apply (basis a b).ext
  rintro (m | m)
  · simpa [basis_inl] using hL m
  · simpa [basis_inr] using hI m

end LinearStructure

section LieStructure

variable {a b : ℂ}

/-- Action bilinear map `M_{a,b}(f, g) = f * eulerDeriv g + b • (eulerDeriv f * g) + a • (f * g)`
on `AddMonoidAlgebra ℂ ℤ`. -/
@[expose] noncomputable def wittABAction (a b : ℂ) (f g : AddMonoidAlgebra ℂ ℤ) :
    AddMonoidAlgebra ℂ ℤ :=
  f * eulerDeriv g + b • (eulerDeriv f * g) + a • (f * g)

/-- Definitional unfolding of `WittAB.wittABAction`. -/
theorem wittABAction_def (a b : ℂ) (f g : AddMonoidAlgebra ℂ ℤ) :
    wittABAction a b f g = f * eulerDeriv g + b • (eulerDeriv f * g) + a • (f * g) := rfl

/-- Lie bracket on `WittAB a b`. -/
noncomputable instance instBracket : Bracket (WittAB a b) (WittAB a b) where
  bracket x y :=
    ⟨x.lVal * eulerDeriv y.lVal - y.lVal * eulerDeriv x.lVal,
      wittABAction a b x.lVal y.iVal - wittABAction a b y.lVal x.iVal⟩

@[simp]
theorem lie_lVal (x y : WittAB a b) :
    (⁅x, y⁆).lVal = x.lVal * eulerDeriv y.lVal - y.lVal * eulerDeriv x.lVal := rfl

@[simp]
theorem lie_iVal (x y : WittAB a b) :
    (⁅x, y⁆).iVal = wittABAction a b x.lVal y.iVal - wittABAction a b y.lVal x.iVal := rfl

private lemma wittABAction_add_left (a b : ℂ) (f₁ f₂ g : AddMonoidAlgebra ℂ ℤ) :
    wittABAction a b (f₁ + f₂) g = wittABAction a b f₁ g + wittABAction a b f₂ g := by
  simp only [wittABAction, add_mul, map_add, smul_add]
  abel

private lemma wittABAction_add_right (a b : ℂ) (f g₁ g₂ : AddMonoidAlgebra ℂ ℤ) :
    wittABAction a b f (g₁ + g₂) = wittABAction a b f g₁ + wittABAction a b f g₂ := by
  simp only [wittABAction, map_add, mul_add, smul_add]
  abel

private lemma wittABAction_smul_left (a b r : ℂ) (f g : AddMonoidAlgebra ℂ ℤ) :
    wittABAction a b (r • f) g = r • wittABAction a b f g := by
  simp only [wittABAction, smul_mul_assoc, map_smul, smul_comm _ r, smul_add]

private lemma wittABAction_smul_right (a b r : ℂ) (f g : AddMonoidAlgebra ℂ ℤ) :
    wittABAction a b f (r • g) = r • wittABAction a b f g := by
  simp only [wittABAction, map_smul, mul_smul_comm, smul_comm _ r, smul_add]

private lemma eulerDeriv_algebraMap (r : ℂ) :
    eulerDeriv (algebraMap ℂ (AddMonoidAlgebra ℂ ℤ) r) = 0 := by
  have h1 : algebraMap ℂ (AddMonoidAlgebra ℂ ℤ) r = r • AddMonoidAlgebra.single (0 : ℤ) 1 := by
    rw [Algebra.algebraMap_eq_smul_one]; rfl
  rw [h1, map_smul, eulerDeriv_single, Int.cast_zero, zero_smul, smul_zero]

noncomputable instance instLieRing : LieRing (WittAB a b) where
  add_lie _ _ _ := WittAB.ext
    (by simp only [add_lVal, lie_lVal, add_mul, map_add, mul_add]; abel)
    (by simp only [add_lVal, lie_iVal, add_iVal, wittABAction_add_left, wittABAction_add_right]
        abel)
  lie_add _ _ _ := WittAB.ext
    (by simp only [add_lVal, lie_lVal, add_mul, map_add, mul_add]; abel)
    (by simp only [add_lVal, lie_iVal, add_iVal, wittABAction_add_left, wittABAction_add_right]
        abel)
  lie_self _ := WittAB.ext (sub_self _) (sub_self _)
  leibniz_lie x y z := by
    have hD := isMulDerivation_eulerDeriv
    have hmul : ∀ u v : AddMonoidAlgebra ℂ ℤ,
        eulerDeriv (u * v) = u * eulerDeriv v + v * eulerDeriv u := fun u v ↦ by
      simpa only [smul_eq_mul, add_comm] using hD u v
    refine WittAB.ext ?_ ?_
    · simp only [lie_lVal, add_lVal, map_sub, hmul]
      ring
    · simp only [lie_iVal, add_iVal, lie_lVal, wittABAction, map_sub, map_add, hmul,
        Algebra.smul_def, eulerDeriv_algebraMap, mul_zero, add_zero]
      ring

noncomputable instance instLieAlgebra : LieAlgebra ℂ (WittAB a b) where
  lie_smul r x y := WittAB.ext
    (by simp only [smul_lVal, lie_lVal, map_smul, mul_smul_comm, smul_mul_assoc, smul_sub])
    (by simp only [smul_lVal, smul_iVal, lie_iVal, wittABAction_smul_left,
      wittABAction_smul_right, smul_sub])

@[simp]
theorem lie_L_L (m n : ℤ) :
    ⁅L a b m, L a b n⁆ = ((n : ℂ) - m) • L a b (m + n) := by
  apply WittAB.ext
  · simp only [lie_lVal, L_lVal, eulerDeriv_single, mul_smul_comm,
      AddMonoidAlgebra.single_mul_single, one_mul, add_comm n m, smul_lVal]
    rw [sub_smul]
  · simp [wittABAction]

@[simp]
theorem lie_L_I (m n : ℤ) :
    ⁅L a b m, I a b n⁆ = ((n : ℂ) + b * m + a) • I a b (m + n) := by
  apply WittAB.ext
  · simp
  · simp only [lie_iVal, L_lVal, I_iVal, I_lVal, L_iVal, wittABAction, map_zero,
      mul_zero, smul_zero, add_zero, sub_zero, eulerDeriv_single, mul_smul_comm,
      smul_mul_assoc, smul_smul, AddMonoidAlgebra.single_mul_single, one_mul, smul_iVal,
      add_assoc]
    rw [add_smul, add_smul]

@[simp]
theorem lie_I_L (m n : ℤ) :
    ⁅I a b m, L a b n⁆ = -(((m : ℂ) + b * n + a) • I a b (m + n)) := by
  rw [← lie_skew, lie_L_I, add_comm n m]

@[simp]
theorem lie_I_I (m n : ℤ) : ⁅I a b m, I a b n⁆ = 0 := by
  apply WittAB.ext <;> simp [wittABAction]

end LieStructure

section Grading

variable (a b : ℂ)

/-- Degree-`d` homogeneous subspace `W(a, b)_d = ⟨L_d, I_d⟩` (`d : ℤ`). -/
noncomputable def grading (d : ℤ) : Submodule ℂ (WittAB a b) where
  carrier := {x | ∀ m : ℤ, m ≠ d → x.lVal.coeff m = 0 ∧ x.iVal.coeff m = 0}
  zero_mem' _ _ := ⟨rfl, rfl⟩
  add_mem' hx hy m hm := ⟨by simp [(hx m hm).1, (hy m hm).1],
    by simp [(hx m hm).2, (hy m hm).2]⟩
  smul_mem' r _ hx m hm := ⟨by simp [(hx m hm).1], by simp [(hx m hm).2]⟩

@[simp]
theorem mem_grading_iff {d : ℤ} {x : WittAB a b} :
    x ∈ grading a b d ↔ ∀ m : ℤ, m ≠ d → x.lVal.coeff m = 0 ∧ x.iVal.coeff m = 0 := Iff.rfl

theorem L_mem_grading (d : ℤ) : L a b d ∈ grading a b d := fun m hm ↦ by
  simp [L_lVal, L_iVal, hm.symm]

theorem I_mem_grading (d : ℤ) : I a b d ∈ grading a b d := fun m hm ↦ by
  simp [I_lVal, I_iVal, hm.symm]

private lemma wittAB_eq_coeff_sum (x : WittAB a b) :
    x = (x.lVal.coeff.sum fun m c ↦ c • L a b m) +
        (x.iVal.coeff.sum fun m c ↦ c • I a b m) := by
  apply WittAB.ext
  · apply AddMonoidAlgebra.coeff_inj.mp
    have h0 : (x.iVal.coeff.sum fun m c ↦ c • I a b m).lVal = 0 := by
      rw [Finsupp.sum]
      have : ∀ s : Finset ℤ, ∀ f : ℤ → WittAB a b,
          (∀ m, (f m).lVal = 0) → (∑ m ∈ s, f m).lVal = 0 := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hk ih => rw [Finset.sum_insert hk, add_lVal, hf k, ih, add_zero]
      exact this _ _ fun m ↦ by simp
    rw [add_lVal, h0, add_zero]
    symm
    rw [Finsupp.sum]
    conv_rhs => rw [← Finsupp.sum_single x.lVal.coeff, Finsupp.sum]
    clear h0
    induction x.lVal.coeff.support using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, add_lVal, AddMonoidAlgebra.coeff_add, ih]
      congr 1; ext q; by_cases h : k = q <;> simp [L_lVal, h]
  · apply AddMonoidAlgebra.coeff_inj.mp
    have h0 : (x.lVal.coeff.sum fun m c ↦ c • L a b m).iVal = 0 := by
      rw [Finsupp.sum]
      have : ∀ s : Finset ℤ, ∀ f : ℤ → WittAB a b,
          (∀ m, (f m).iVal = 0) → (∑ m ∈ s, f m).iVal = 0 := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | insert k s hk ih => rw [Finset.sum_insert hk, add_iVal, hf k, ih, add_zero]
      exact this _ _ fun m ↦ by simp
    rw [add_iVal, h0, zero_add]
    symm
    rw [Finsupp.sum]
    conv_rhs => rw [← Finsupp.sum_single x.iVal.coeff, Finsupp.sum]
    clear h0
    induction x.iVal.coeff.support using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, add_iVal, AddMonoidAlgebra.coeff_add, ih]
      congr 1; ext q; by_cases h : k = q <;> simp [I_iVal, h]

private lemma wittAB_directSum_of_eq {d₁ d₂ : ℤ} (hd : d₁ = d₂) {x : WittAB a b}
    (hx₁ : x ∈ grading a b d₁) (hx₂ : x ∈ grading a b d₂) :
    DirectSum.of (fun d ↦ grading a b d) d₁ ⟨x, hx₁⟩ =
      DirectSum.of (fun d ↦ grading a b d) d₂ ⟨x, hx₂⟩ := by
  subst hd; rfl

/-- `WittAB a b` is `ℤ`-graded as a Lie algebra. -/
noncomputable instance instGradedLieAlgebra : GradedLieAlgebra (grading a b) where
  decompose' x :=
    (x.lVal.coeff.sum fun m c ↦
      DirectSum.of (fun d ↦ grading a b d) m
        ⟨c • L a b m, (grading a b m).smul_mem c (L_mem_grading a b m)⟩) +
    (x.iVal.coeff.sum fun m c ↦
      DirectSum.of (fun d ↦ grading a b d) m
        ⟨c • I a b m, (grading a b m).smul_mem c (I_mem_grading a b m)⟩)
  left_inv x := by
    dsimp only
    rw [map_add, map_finsuppSum, map_finsuppSum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact (wittAB_eq_coeff_sum a b x).symm
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero =>
      dsimp only
      rw [map_zero, zero_lVal, zero_iVal, AddMonoidAlgebra.coeff_zero,
        Finsupp.sum_zero_index, Finsupp.sum_zero_index, zero_add]
    | @of g x =>
      obtain ⟨xv, hx⟩ := x
      dsimp only
      rw [DirectSum.coeAddMonoidHom_of]
      have hl_supp : ∀ m ∈ xv.lVal.coeff.support, m = g := fun m hm ↦ by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hm (hx m hne).1
      have hi_supp : ∀ m ∈ xv.iVal.coeff.support, m = g := fun m hm ↦ by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hm (hx m hne).2
      have hmemL : ∀ s : Finset ℤ, (∀ m ∈ s, m = g) →
          (∑ m ∈ s, xv.lVal.coeff m • L a b m) ∈ grading a b g := fun s hs ↦
        Submodule.sum_mem _ fun m hm ↦ by
          rw [hs m hm]; exact (grading a b g).smul_mem _ (L_mem_grading a b g)
      have hmemI : ∀ s : Finset ℤ, (∀ m ∈ s, m = g) →
          (∑ m ∈ s, xv.iVal.coeff m • I a b m) ∈ grading a b g := fun s hs ↦
        Submodule.sum_mem _ fun m hm ↦ by
          rw [hs m hm]; exact (grading a b g).smul_mem _ (I_mem_grading a b g)
      have hsumL : ∀ (s : Finset ℤ) (hs : ∀ m ∈ s, m = g),
          ∑ m ∈ s, DirectSum.of (fun d ↦ grading a b d) m
            ⟨xv.lVal.coeff m • L a b m,
              (grading a b m).smul_mem _ (L_mem_grading a b m)⟩ =
          DirectSum.of (fun d ↦ grading a b d) g
            ⟨∑ m ∈ s, xv.lVal.coeff m • L a b m, hmemL s hs⟩ := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          simp only [Finset.sum_empty]
          have hz : (⟨(0 : WittAB a b), hmemL ∅ (by simp)⟩ : grading a b g) = 0 :=
            Subtype.ext rfl
          rw [hz, map_zero]
        | insert k s hk ih =>
          intro hs
          rw [Finset.sum_insert hk, ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)]
          have hk1 : k = g := hs k (Finset.mem_insert_self k s)
          have hk_mem : xv.lVal.coeff k • L a b k ∈ grading a b g := by
            rw [hk1]; exact (grading a b g).smul_mem _ (L_mem_grading a b g)
          rw [wittAB_directSum_of_eq a b hk1 _ hk_mem, ← map_add]
          congr 1; apply Subtype.ext
          rw [Submodule.coe_add]; exact (Finset.sum_insert hk).symm
      have hsumI : ∀ (s : Finset ℤ) (hs : ∀ m ∈ s, m = g),
          ∑ m ∈ s, DirectSum.of (fun d ↦ grading a b d) m
            ⟨xv.iVal.coeff m • I a b m,
              (grading a b m).smul_mem _ (I_mem_grading a b m)⟩ =
          DirectSum.of (fun d ↦ grading a b d) g
            ⟨∑ m ∈ s, xv.iVal.coeff m • I a b m, hmemI s hs⟩ := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          simp only [Finset.sum_empty]
          have hz : (⟨(0 : WittAB a b), hmemI ∅ (by simp)⟩ : grading a b g) = 0 :=
            Subtype.ext rfl
          rw [hz, map_zero]
        | insert k s hk ih =>
          intro hs
          rw [Finset.sum_insert hk, ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)]
          have hk1 : k = g := hs k (Finset.mem_insert_self k s)
          have hk_mem : xv.iVal.coeff k • I a b k ∈ grading a b g := by
            rw [hk1]; exact (grading a b g).smul_mem _ (I_mem_grading a b g)
          rw [wittAB_directSum_of_eq a b hk1 _ hk_mem, ← map_add]
          congr 1; apply Subtype.ext
          rw [Submodule.coe_add]; exact (Finset.sum_insert hk).symm
      rw [Finsupp.sum, hsumL xv.lVal.coeff.support hl_supp,
        Finsupp.sum, hsumI xv.iVal.coeff.support hi_supp, ← map_add]
      congr 1; apply Subtype.ext
      change (xv.lVal.coeff.sum fun m c ↦ c • L a b m) +
        (xv.iVal.coeff.sum fun m c ↦ c • I a b m) = xv
      exact (wittAB_eq_coeff_sum a b xv).symm
    | add u v hu hb =>
      have hu' := hu; have hv' := hb
      dsimp only at hu' hv' ⊢
      have hlinL : ∀ p q : WittAB a b,
          (p + q).lVal.coeff.sum (fun m c ↦ DirectSum.of (fun d ↦ grading a b d) m
            ⟨c • L a b m, (grading a b m).smul_mem c (L_mem_grading a b m)⟩) =
          p.lVal.coeff.sum (fun m c ↦ DirectSum.of (fun d ↦ grading a b d) m
            ⟨c • L a b m, (grading a b m).smul_mem c (L_mem_grading a b m)⟩) +
          q.lVal.coeff.sum (fun m c ↦ DirectSum.of (fun d ↦ grading a b d) m
            ⟨c • L a b m, (grading a b m).smul_mem c (L_mem_grading a b m)⟩) := by
        intro p q
        refine Finsupp.sum_add_index' (fun m ↦ ?_) (fun m c₁ c₂ ↦ ?_)
        · have hz : (⟨(0 : ℂ) • L a b m,
              (grading a b m).smul_mem 0 (L_mem_grading a b m)⟩ : grading a b m) = 0 :=
            Subtype.ext (zero_smul ℂ _)
          rw [hz, map_zero]
        · rw [← map_add]; congr 1; apply Subtype.ext
          rw [Submodule.coe_add]; exact add_smul c₁ c₂ _
      have hlinI : ∀ p q : WittAB a b,
          (p + q).iVal.coeff.sum (fun m c ↦ DirectSum.of (fun d ↦ grading a b d) m
            ⟨c • I a b m, (grading a b m).smul_mem c (I_mem_grading a b m)⟩) =
          p.iVal.coeff.sum (fun m c ↦ DirectSum.of (fun d ↦ grading a b d) m
            ⟨c • I a b m, (grading a b m).smul_mem c (I_mem_grading a b m)⟩) +
          q.iVal.coeff.sum (fun m c ↦ DirectSum.of (fun d ↦ grading a b d) m
            ⟨c • I a b m, (grading a b m).smul_mem c (I_mem_grading a b m)⟩) := by
        intro p q
        refine Finsupp.sum_add_index' (fun m ↦ ?_) (fun m c₁ c₂ ↦ ?_)
        · have hz : (⟨(0 : ℂ) • I a b m,
              (grading a b m).smul_mem 0 (I_mem_grading a b m)⟩ : grading a b m) = 0 :=
            Subtype.ext (zero_smul ℂ _)
          rw [hz, map_zero]
        · rw [← map_add]; congr 1; apply Subtype.ext
          rw [Submodule.coe_add]; exact add_smul c₁ c₂ _
      rw [map_add, hlinL, hlinI, add_add_add_comm, hu', hv']
  bracket_mem {d₁ d₂} x y hx hy := by
    rw [vadd_eq_add]
    rw [wittAB_eq_coeff_sum a b x, wittAB_eq_coeff_sum a b y, add_lie, lie_add, lie_add,
      Finsupp.sum, Finsupp.sum, Finsupp.sum, Finsupp.sum]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_)
    · rw [sum_lie]
      refine Submodule.sum_mem _ fun m hm ↦ ?_
      rw [lie_sum]
      refine Submodule.sum_mem _ fun n hn ↦ ?_
      have hm1 : m = d₁ := by by_contra hc; exact Finsupp.mem_support_iff.mp hm (hx m hc).1
      have hn1 : n = d₂ := by by_contra hc; exact Finsupp.mem_support_iff.mp hn (hy n hc).1
      rw [smul_lie, lie_smul, lie_L_L, hm1, hn1]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (L_mem_grading a b (d₁ + d₂))))
    · rw [sum_lie]
      refine Submodule.sum_mem _ fun m hm ↦ ?_
      rw [lie_sum]
      refine Submodule.sum_mem _ fun n hn ↦ ?_
      have hm1 : m = d₁ := by by_contra hc; exact Finsupp.mem_support_iff.mp hm (hx m hc).1
      have hn1 : n = d₂ := by by_contra hc; exact Finsupp.mem_support_iff.mp hn (hy n hc).2
      rw [smul_lie, lie_smul, lie_L_I, hm1, hn1]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (I_mem_grading a b (d₁ + d₂))))
    · rw [sum_lie]
      refine Submodule.sum_mem _ fun m hm ↦ ?_
      rw [lie_sum]
      refine Submodule.sum_mem _ fun n hn ↦ ?_
      have hm1 : m = d₁ := by by_contra hc; exact Finsupp.mem_support_iff.mp hm (hx m hc).2
      have hn1 : n = d₂ := by by_contra hc; exact Finsupp.mem_support_iff.mp hn (hy n hc).1
      rw [smul_lie, lie_smul, lie_I_L, hm1, hn1]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.neg_mem _
        (Submodule.smul_mem _ _ (I_mem_grading a b (d₁ + d₂)))))
    · rw [sum_lie]
      refine Submodule.sum_mem _ fun _ _ ↦ ?_
      rw [lie_sum]
      refine Submodule.sum_mem _ fun _ _ ↦ ?_
      rw [smul_lie, lie_smul, lie_I_I, smul_zero, smul_zero]
      exact (grading a b (d₁ + d₂)).zero_mem

end Grading

section TheoremDif

private lemma hom_decomp {a b : ℂ} {t : ℤ} {ψ : WittAB a b →ₗ[ℂ] WittAB a b}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (grading a b) ((2 : ℂ)⁻¹) t ψ)
    (m : ℤ) :
    ψ (L a b m) =
        (ψ (L a b m)).lVal.coeff (m + t) • L a b (m + t) +
          (ψ (L a b m)).iVal.coeff (m + t) • I a b (m + t) ∧
      ψ (I a b m) =
        (ψ (I a b m)).lVal.coeff (m + t) • L a b (m + t) +
          (ψ (I a b m)).iVal.coeff (m + t) • I a b (m + t) := by
  have hL : ψ (L a b m) ∈ grading a b (m + t) := by
    rw [add_comm m t]; exact hψ.map_mem (L_mem_grading a b m)
  have hI : ψ (I a b m) ∈ grading a b (m + t) := by
    rw [add_comm m t]; exact hψ.map_mem (I_mem_grading a b m)
  refine ⟨WittAB.ext ?_ ?_, WittAB.ext ?_ ?_⟩ <;>
  · apply AddMonoidAlgebra.coeff_inj.mp
    ext k
    by_cases hk : k = m + t
    · subst hk; simp
    · have hl := hL k hk
      have hi := hI k hk
      simp [Ne.symm hk, hl.1, hl.2, hi.1, hi.2]

private lemma hom_coeff_rels {a b : ℂ} {t : ℤ} {ψ : WittAB a b →ₗ[ℂ] WittAB a b}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (grading a b) ((2 : ℂ)⁻¹) t ψ) :
    let α := fun m ↦ (ψ (L a b m)).lVal.coeff (m + t)
    let β := fun m ↦ (ψ (L a b m)).iVal.coeff (m + t)
    let γ := fun m ↦ (ψ (I a b m)).lVal.coeff (m + t)
    let μ := fun m ↦ (ψ (I a b m)).iVal.coeff (m + t)
    (∀ m n : ℤ, (2 : ℂ) * ((n : ℂ) + b * m + a) * γ (m + n) = ((n : ℂ) + t - m) * γ n) ∧
    (∀ m n : ℤ, (2 : ℂ) * ((n : ℂ) - m) * α (m + n) =
      ((n : ℂ) - m - t) * α m + ((n : ℂ) - m + t) * α n) ∧
    (∀ m n : ℤ, (2 : ℂ) * ((n : ℂ) + b * m + a) * μ (m + n) =
      ((n : ℂ) + b * (m + t) + a) * α m + ((n : ℂ) + t + b * m + a) * μ n) ∧
    (∀ m n : ℤ, (2 : ℂ) * ((n : ℂ) - m) * β (m + n) =
      ((n : ℂ) + t + b * m + a) * β n - ((m : ℂ) + t + b * n + a) * β m) := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hhalf := (isHalfDerivation_iff h2).mp hψ.1
  have hLI : ∀ m n : ℤ, (2 : ℂ) • ψ ⁅L a b m, I a b n⁆ = ⁅ψ (L a b m), I a b n⁆ +
      ⁅L a b m, ψ (I a b n)⁆ := fun m n ↦ hhalf _ _
  have hLL : ∀ m n : ℤ, (2 : ℂ) • ψ ⁅L a b m, L a b n⁆ = ⁅ψ (L a b m), L a b n⁆ +
      ⁅L a b m, ψ (L a b n)⁆ := fun m n ↦ hhalf _ _
  refine ⟨fun m n ↦ ?_, fun m n ↦ ?_, fun m n ↦ ?_, fun m n ↦ ?_⟩
  · have h := congrArg (fun x : WittAB a b ↦ x.lVal.coeff (m + n + t)) (hLI m n)
    have he1 : m + (n + t) = m + n + t := by omega
    rw [lie_L_I, map_smul, (hom_decomp hψ (m + n)).2, (hom_decomp hψ m).1,
      (hom_decomp hψ n).2] at h
    simp only [smul_add, lie_add, add_lie, smul_lie, lie_smul, lie_L_I, lie_I_I, lie_L_L,
      smul_zero, add_zero, zero_add, add_lVal, smul_lVal, L_lVal, I_lVal,
      AddMonoidAlgebra.coeff_smul, he1, AddMonoidAlgebra.coeff_single, Finsupp.coe_smul,
      Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, Int.cast_add] at h
    linear_combination h
  · have h := congrArg (fun x : WittAB a b ↦ x.lVal.coeff (m + n + t)) (hLL m n)
    have he1 : m + t + n = m + n + t := by omega
    have he2 : m + (n + t) = m + n + t := by omega
    rw [lie_L_L, map_smul, (hom_decomp hψ (m + n)).1, (hom_decomp hψ m).1,
      (hom_decomp hψ n).1] at h
    simp only [smul_add, lie_add, add_lie, smul_lie, lie_smul, lie_L_L, lie_I_L, lie_L_I,
      smul_neg, add_lVal, smul_lVal, neg_lVal, L_lVal, I_lVal, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_neg, he1, he2,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero, Finsupp.coe_add,
      Finsupp.coe_smul, Finsupp.coe_neg, Finsupp.coe_zero, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, Pi.zero_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, mul_zero,
      neg_zero, add_zero, Int.cast_add] at h
    linear_combination h
  · have h := congrArg (fun x : WittAB a b ↦ x.iVal.coeff (m + n + t)) (hLI m n)
    have he1 : m + t + n = m + n + t := by omega
    have he2 : m + (n + t) = m + n + t := by omega
    rw [lie_L_I, map_smul, (hom_decomp hψ (m + n)).2, (hom_decomp hψ m).1,
      (hom_decomp hψ n).2] at h
    simp only [smul_add, lie_add, add_lie, smul_lie, lie_smul, lie_L_I, lie_I_I, lie_L_L,
      smul_zero, add_zero, zero_add, add_iVal, smul_iVal, L_iVal, I_iVal,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul, he1, he2,
      AddMonoidAlgebra.coeff_single, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, Int.cast_add] at h
    linear_combination h
  · have h := congrArg (fun x : WittAB a b ↦ x.iVal.coeff (m + n + t)) (hLL m n)
    have he1 : m + t + n = m + n + t := by omega
    have he2 : m + (n + t) = m + n + t := by omega
    rw [lie_L_L, map_smul, (hom_decomp hψ (m + n)).1, (hom_decomp hψ m).1,
      (hom_decomp hψ n).1] at h
    simp only [smul_add, lie_add, add_lie, smul_lie, lie_smul, lie_L_L, lie_I_L, lie_L_I,
      smul_neg, add_iVal, smul_iVal, neg_iVal, L_iVal, I_iVal, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_neg, he1, he2,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero, Finsupp.coe_add,
      Finsupp.coe_smul, Finsupp.coe_neg, Finsupp.coe_zero, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, Pi.zero_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, mul_zero,
      zero_add, Int.cast_add] at h
    linear_combination h

private lemma hom_gamma_eq_zero {a b : ℂ} {t : ℤ} {γ : ℤ → ℂ}
    (hγ : ∀ m n : ℤ, (2 : ℂ) * ((n : ℂ) + b * m + a) * γ (m + n) = ((n : ℂ) + t - m) * γ n)
    (n : ℤ) : γ n = 0 := by
  have hdiag : ∀ k : ℤ, ((k : ℂ) + 2 * a - t) * γ k = 0 := fun k ↦ by
    have hk := hγ 0 k
    simp only [Int.cast_zero, mul_zero, add_zero, zero_add, sub_zero] at hk
    linear_combination hk
  by_cases hnz : (n : ℂ) + 2 * a - t = 0
  · let m : ℤ := if n + t = 1 then 2 else 1
    have hm0 : (m : ℂ) ≠ 0 := by
      dsimp [m]; split_ifs <;> norm_num
    have hm1 : ((n + t - m : ℤ) : ℂ) ≠ 0 := by
      intro hc
      have hz : n + t - m = 0 := Int.cast_eq_zero.mp hc
      dsimp [m] at hz; split_ifs at hz <;> omega
    have hmn : ((m + n : ℤ) : ℂ) + 2 * a - t ≠ 0 := by
      rw [Int.cast_add]
      intro hc
      apply hm0
      linear_combination hc - hnz
    have hgmn : γ (m + n) = 0 := (mul_eq_zero.mp (hdiag (m + n))).resolve_left hmn
    have hrel := hγ m n
    rw [hgmn, mul_zero] at hrel
    have hrel' : ((n + t - m : ℤ) : ℂ) * γ n = 0 := by
      rw [Int.cast_sub, Int.cast_add]
      exact hrel.symm
    exact (mul_eq_zero.mp hrel').resolve_left hm1
  · exact (mul_eq_zero.mp (hdiag n)).resolve_left hnz

private lemma hom_alpha_eq_const {t : ℤ} {α : ℤ → ℂ}
    (hα : ∀ m n : ℤ, (2 : ℂ) * ((n : ℂ) - m) * α (m + n) =
      ((n : ℂ) - m - t) * α m + ((n : ℂ) - m + t) * α n)
    (n : ℤ) : α n = α 0 := by
  have hne : ∀ k : ℤ, k ≠ t → α k = α 0 := fun k hk ↦ by
    have h0 := hα 0 k
    simp only [Int.cast_zero, sub_zero, zero_add] at h0
    have hsub : ((k - t : ℤ) : ℂ) * (α k - α 0) = 0 := by
      rw [Int.cast_sub]
      linear_combination h0
    have hkt : ((k - t : ℤ) : ℂ) ≠ 0 := fun hc ↦ hk (sub_eq_zero.mp (Int.cast_eq_zero.mp hc))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hkt)
  by_cases hnt : n = t
  · rw [hnt]
    by_cases ht0 : t = 0
    · rw [ht0]
    · have hmt : -t ≠ t := by omega
      have h2t : 2 * t ≠ t := by omega
      have hrel := hα (-t) (2 * t)
      rw [show -t + 2 * t = t by omega, hne (-t) hmt, hne (2 * t) h2t] at hrel
      have hsub : (6 : ℂ) * (t : ℂ) * (α t - α 0) = 0 := by
        simp only [Int.cast_neg, Int.cast_mul, Int.cast_ofNat] at hrel
        linear_combination hrel
      have h6t : (6 : ℂ) * (t : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr ht0)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h6t)
  · exact hne n hnt

private lemma hom_mu_eq_neg_one {a : ℂ} {t : ℤ} {A : ℂ} {μ : ℤ → ℂ}
    (hμ : ∀ m n : ℤ, (2 : ℂ) * ((n : ℂ) + (-1 : ℂ) * m + a) * μ (m + n) =
      ((n : ℂ) + (-1 : ℂ) * (m + t) + a) * A + ((n : ℂ) + t + (-1 : ℂ) * m + a) * μ n)
    (n : ℤ) : μ n = A := by
  have hdiag : ∀ k : ℤ, ((k : ℂ) + a - t) * (μ k - A) = 0 := fun k ↦ by
    have hk := hμ 0 k
    simp only [Int.cast_zero, mul_zero, add_zero, zero_add] at hk
    linear_combination hk
  by_cases hnz : (n : ℂ) + a - t = 0
  · let m : ℤ := if 2 * t = 1 then 2 else 1
    have hm0 : (m : ℂ) ≠ 0 := by dsimp [m]; split_ifs <;> norm_num
    have h2t : ((2 * t - m : ℤ) : ℂ) ≠ 0 := by
      intro hc
      have hz := Int.cast_eq_zero.mp hc
      dsimp [m] at hz; split_ifs at hz <;> omega
    have hmn : ((m + n : ℤ) : ℂ) + a - t ≠ 0 := by
      rw [Int.cast_add]; intro hc; apply hm0; linear_combination hc - hnz
    have hμmn : μ (m + n) = A := sub_eq_zero.mp ((mul_eq_zero.mp (hdiag (m + n))).resolve_left hmn)
    have hrel := hμ m n
    rw [hμmn] at hrel
    have hsub : ((2 * t - m : ℤ) : ℂ) * (μ n - A) = 0 := by
      rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      linear_combination -hrel - (μ n - A) * hnz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h2t)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp (hdiag n)).resolve_left hnz)

private lemma exists_mem_avoiding (A : Finset ℤ) (S : Finset ℂ) (hcard : S.card < A.card) :
    ∃ k ∈ A, (k : ℂ) ∉ S := by
  by_contra h
  push Not at h
  have hsub : A.image (Int.cast : ℤ → ℂ) ⊆ S := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    exact h k hk
  have hc := (Finset.card_image_of_injective A Int.cast_injective).symm.trans_le
    (Finset.card_le_card hsub)
  omega

private lemma exists_pair_avoiding (c₁ c₂ : ℂ) :
    ∃ k : ℤ, (k : ℂ) ≠ c₁ ∧ (k : ℂ) ≠ c₂ ∧ ((k + 1 : ℤ) : ℂ) ≠ c₁ ∧ ((k + 1 : ℤ) : ℂ) ≠ c₂ := by
  let A : Finset ℤ := {0, 2, 4, 6, 8}
  let S : Finset ℂ := {c₁, c₂, c₁ - 1, c₂ - 1}
  have hS : S.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact Finset.card_le_two
  have hA : A.card = 5 := by decide
  obtain ⟨k, _, hk⟩ := exists_mem_avoiding A S (by omega)
  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  refine ⟨k, hk.1, hk.2.1, ?_, ?_⟩
  · intro hc; apply hk.2.2.1; rw [Int.cast_add, Int.cast_one] at hc; linear_combination hc
  · intro hc; apply hk.2.2.2; rw [Int.cast_add, Int.cast_one] at hc; linear_combination hc

private lemma hom_alpha_zero_of_ne_of_t_ne {a b : ℂ} (hb : b ≠ -1) {t : ℤ} (ht : t ≠ 0)
    {A : ℂ} {μ : ℤ → ℂ}
    (hμ : ∀ m n : ℤ, (2 : ℂ) * ((n : ℂ) + b * m + a) * μ (m + n) =
      ((n : ℂ) + b * (m + t) + a) * A + ((n : ℂ) + t + b * m + a) * μ n) :
    A = 0 ∧ ∀ n : ℤ, μ n = 0 := by
  have hdiag : ∀ k : ℤ, ((k : ℂ) + a - t) * μ k = ((k : ℂ) + a + b * t) * A := fun k ↦ by
    have hk := hμ 0 k
    simp only [Int.cast_zero, mul_zero, add_zero, zero_add] at hk
    linear_combination hk
  let m : ℤ := if (t : ℂ) + 1 = 0 then 2 else 1
  have hm0 : (m : ℂ) ≠ 0 := by dsimp [m]; split_ifs <;> norm_num
  have hmt : (m : ℂ) + t ≠ 0 := by
    intro hc
    dsimp [m] at hc
    split_ifs at hc with h1
    · have : (2 : ℂ) + t = 0 := hc
      exfalso
      apply (by norm_num : (2 : ℂ) ≠ 1)
      linear_combination this - h1
    · exact h1 (by linear_combination hc)
  have hb1 : b + 1 ≠ 0 := fun hc ↦ hb (eq_neg_of_add_eq_zero_left hc)
  have htC : (t : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ht
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := exists_pair_avoiding ((t : ℂ) - a) ((t : ℂ) - a - m)
  have hP : ∀ n : ℤ, (n : ℂ) ≠ (t : ℂ) - a → (n : ℂ) ≠ (t : ℂ) - a - m →
      (m : ℂ) * t * (b + 1) * ((b - 2) * (n + a) - b * (m + t)) * A = 0 := by
    intro n hn1 hn2
    have hr := hμ m n
    have hm1 := hdiag n
    have hm2 := hdiag (m + n)
    rw [Int.cast_add] at hm2
    linear_combination ((m : ℂ) + n + a - t) * ((n : ℂ) + a - t) * hr -
      2 * (n + b * m + a) * (n + a - t) * hm2 +
      ((n : ℂ) + t + b * m + a) * ((m : ℂ) + n + a - t) * hm1
  have hPk := hP k hk1 hk2
  have hPk1 := hP (k + 1) (by simpa using hk3) (by simpa using hk4)
  have hA : A = 0 := by
    by_cases hb2 : b = 2
    · subst hb2
      have hPk' : (-6 : ℂ) * m * t * (m + t) * A = 0 := by linear_combination hPk
      have hnz : (-6 : ℂ) * m * t * (m + t) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm0) htC) hmt
      exact (mul_eq_zero.mp hPk').resolve_left hnz
    · have hdiff : (m : ℂ) * t * (b + 1) * (b - 2) * A = 0 := by
        rw [Int.cast_add, Int.cast_one] at hPk1
        linear_combination hPk1 - hPk
      have hb2' : b - 2 ≠ 0 := sub_ne_zero.mpr hb2
      have hnz : (m : ℂ) * t * (b + 1) * (b - 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hm0 htC) hb1) hb2'
      exact (mul_eq_zero.mp hdiff).resolve_left hnz
  refine ⟨hA, fun n ↦ ?_⟩
  subst hA
  have hμ0 : ∀ u : ℤ, (u : ℂ) + a - t ≠ 0 → μ u = 0 := fun u hu ↦ by
    have hd := hdiag u
    rw [mul_zero] at hd
    exact (mul_eq_zero.mp hd).resolve_left hu
  by_cases hnz : (n : ℂ) + a - t = 0
  · let m' : ℤ := if b + 2 * t = 0 then 2 else 1
    have hm'0 : (m' : ℂ) ≠ 0 := by dsimp [m']; split_ifs <;> norm_num
    have hbm' : b * m' + 2 * t ≠ 0 := by
      dsimp [m']; split_ifs with hbt
      · intro hc
        have : b = 0 := by linear_combination hc - hbt
        rw [this, zero_add] at hbt
        exact htC (by linear_combination hbt / 2)
      · simpa using hbt
    have hmn' : ((m' + n : ℤ) : ℂ) + a - t ≠ 0 := by
      rw [Int.cast_add]; intro hc; apply hm'0; linear_combination hc - hnz
    have hr := hμ m' n
    rw [hμ0 (m' + n) hmn', mul_zero, mul_zero, zero_add] at hr
    have hr' : (b * m' + 2 * t) * μ n = 0 := by linear_combination -hr - μ n * hnz
    exact (mul_eq_zero.mp hr').resolve_left hbm'
  · exact hμ0 n hnz

private lemma hom_mu_eq_of_zero {a b : ℂ} {A : ℂ} {μ : ℤ → ℂ}
    (hμ : ∀ m n : ℤ, (2 : ℂ) * ((n : ℂ) + b * m + a) * μ (m + n) =
      ((n : ℂ) + b * (m + (0 : ℤ)) + a) * A + ((n : ℂ) + (0 : ℤ) + b * m + a) * μ n)
    (n : ℤ) : μ n = A := by
  have hdiag : ∀ k : ℤ, ((k : ℂ) + a) * (μ k - A) = 0 := fun k ↦ by
    have hk := hμ 0 k
    simp only [Int.cast_zero, mul_zero, add_zero, zero_add] at hk
    linear_combination hk
  by_cases hna : (n : ℂ) + a = 0
  · have hm1 : ((1 + n : ℤ) : ℂ) + a ≠ 0 := by
      rw [Int.cast_add, Int.cast_one]; intro hc
      exact one_ne_zero (by linear_combination hc - hna)
    have hmn1 : ((n - 1 : ℤ) : ℂ) + a ≠ 0 := by
      rw [Int.cast_sub, Int.cast_one]; intro hc
      exact one_ne_zero (by linear_combination hna - hc)
    have hμp : μ (1 + n) = A := sub_eq_zero.mp ((mul_eq_zero.mp (hdiag (1 + n))).resolve_left hm1)
    have hμm : μ (n - 1) = A := sub_eq_zero.mp ((mul_eq_zero.mp (hdiag (n - 1))).resolve_left hmn1)
    have hr1 := hμ 1 n
    rw [hμp] at hr1
    have hb0 : b * (μ n - A) = 0 := by
      simp only [Int.cast_zero, add_zero, Int.cast_one, mul_one] at hr1
      linear_combination -hr1 - (μ n - A) * hna
    have hr2 := hμ 1 (n - 1)
    rw [show 1 + (n - 1) = n by omega, hμm] at hr2
    have hb1 : (2 : ℂ) * (b - 1) * (μ n - A) = 0 := by
      simp only [Int.cast_zero, add_zero, Int.cast_sub, Int.cast_one, mul_one] at hr2
      linear_combination hr2 - (2 : ℂ) * (μ n - A) * hna
    by_cases hbz : b = 0
    · rw [hbz, zero_sub, mul_neg, mul_one] at hb1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hb1).resolve_left (by norm_num))
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_left hbz)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp (hdiag n)).resolve_left hna)

private lemma hom_beta_eq_neg_one {a : ℂ} {t : ℤ} {β : ℤ → ℂ}
    (hβ : ∀ m n : ℤ, (2 : ℂ) * ((n : ℂ) - m) * β (m + n) =
      ((n : ℂ) + t + (-1 : ℂ) * m + a) * β n - ((m : ℂ) + t + (-1 : ℂ) * n + a) * β m)
    (n : ℤ) : β n = β 0 := by
  have hne : ∀ u : ℤ, (u : ℂ) ≠ t + a → β u = β 0 := fun u hu ↦ by
    have h0 := hβ 0 u
    simp only [Int.cast_zero, mul_zero, add_zero, sub_zero, zero_add] at h0
    have hsub : ((u : ℂ) - (t + a)) * (β u - β 0) = 0 := by linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu))
  by_cases hnc : (n : ℂ) = t + a
  · have hk_ex : ∃ k ∈ ({1, 2, 3} : Finset ℤ), -k ≠ n ∧ n + k ≠ n ∧ n + 2 * k ≠ 0 := by
      by_contra hc
      push Not at hc
      have h1 := hc 1 (by simp); have h2 := hc 2 (by simp); have h3 := hc 3 (by simp)
      omega
    obtain ⟨k, _, hmk, hnk, h2k⟩ := hk_ex
    have hm_ne : ((-k : ℤ) : ℂ) ≠ t + a := fun hc ↦ hmk (Int.cast_injective (hc.trans hnc.symm))
    have hn_ne : ((n + k : ℤ) : ℂ) ≠ t + a :=
      fun hc ↦ hnk (Int.cast_injective (hc.trans hnc.symm))
    have hr := hβ (-k) (n + k)
    rw [show (-k : ℤ) + (n + k) = n by omega, hne (-k) hm_ne, hne (n + k) hn_ne] at hr
    have hsub : ((2 : ℂ) * ((n + 2 * k : ℤ) : ℂ)) * (β n - β 0) = 0 := by
      simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_ofNat] at hr ⊢
      linear_combination hr
    have hnz : (2 : ℂ) * ((n + 2 * k : ℤ) : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr h2k)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hnz)
  · exact hne n hnc

private lemma hom_beta_eq_zero_of_ne {a b : ℂ} (hb : b ≠ -1) {t : ℤ} {β : ℤ → ℂ}
    (hβ : ∀ m n : ℤ, (2 : ℂ) * ((n : ℂ) - m) * β (m + n) =
      ((n : ℂ) + t + b * m + a) * β n - ((m : ℂ) + t + b * n + a) * β m)
    (n : ℤ) : β n = 0 := by
  let c : ℂ := (t : ℂ) + a
  have hdiag : ∀ u : ℤ, ((u : ℂ) - c) * β u = -(b * u + c) * β 0 := fun u ↦ by
    have h0 := hβ 0 u
    simp only [Int.cast_zero, mul_zero, add_zero, sub_zero, zero_add] at h0
    dsimp [c]
    linear_combination h0
  have hb0 : β 0 = 0 := by
    by_cases hbz : b = 0
    · subst hbz
      by_cases hc0 : c = 0
      · have h1 := hdiag 1; have hm1 := hdiag (-1)
        rw [hc0, sub_zero, zero_mul, add_zero, neg_zero, zero_mul] at h1 hm1
        have hβ1 : β 1 = 0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
        have hβm1 : β (-1) = 0 := (mul_eq_zero.mp hm1).resolve_left (by norm_num)
        have hr := hβ 1 (-1)
        rw [add_neg_cancel, hβ1, hβm1] at hr
        norm_num at hr
        exact hr
      · have d1 := hdiag 1; have d2 := hdiag 2; have d3 := hdiag 3
        have hr := hβ 1 2
        rw [show (1 : ℤ) + 2 = 3 by omega] at hr
        simp only [zero_mul, zero_add, Int.cast_one, Int.cast_ofNat] at d1 d2 d3 hr
        have hrel : (-4 : ℂ) * c * β 0 = 0 := by
          linear_combination ((1 : ℂ) - c) * (2 - c) * (3 - c) * hr -
            2 * (1 - c) * (2 - c) * d3 +
            (2 + c) * (1 - c) * (3 - c) * d2 -
            (1 + c) * (2 - c) * (3 - c) * d1
        exact (mul_eq_zero.mp hrel).resolve_left (mul_ne_zero (by norm_num) hc0)
    · have hP : ∀ u : ℤ,
          ((2 : ℂ) * (u - 1) * (1 - c) * (u - c) * (-(b * (1 + u) + c)) -
            (u + b * 1 + c) * (1 + u - c) * (1 - c) * (-(b * u + c)) +
            (1 + b * u + c) * (1 + u - c) * (u - c) * (-(b * 1 + c))) * β 0 = 0 := by
        intro u
        have hr := hβ 1 u
        have d_m := hdiag 1; have d_u := hdiag u; have d_mu := hdiag (1 + u)
        rw [Int.cast_add, Int.cast_one] at d_mu
        rw [Int.cast_one] at d_m hr
        dsimp [c] at d_m d_u d_mu ⊢
        linear_combination ((1 : ℂ) - c) * ((u : ℂ) - c) * ((1 : ℂ) + u - c) * hr -
          2 * (u - 1) * (1 - c) * (u - c) * d_mu +
          (u + b * 1 + c) * (1 - c) * (1 + u - c) * d_u -
          (1 + b * u + c) * (u - c) * (1 + u - c) * d_m
      have h0 := hP 0
      have h1 := hP 1
      have h2 := hP 2
      have h3 := hP 3
      have hdiff : (-6 : ℂ) * b * (b + 1) * β 0 = 0 := by
        simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat] at h0 h1 h2 h3
        linear_combination h3 - 3 * h2 + 3 * h1 - h0
      have hb1 : b + 1 ≠ 0 := fun hc ↦ hb (eq_neg_of_add_eq_zero_left hc)
      have hnz : (-6 : ℂ) * b * (b + 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hbz) hb1
      exact (mul_eq_zero.mp hdiff).resolve_left hnz
  have hβ_ne : ∀ u : ℤ, (u : ℂ) ≠ c → β u = 0 := fun u hu ↦ by
    have hd := hdiag u
    rw [hb0, mul_zero] at hd
    exact (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hu)
  by_cases hnc : (n : ℂ) = c
  · have hk_ex : ∃ k ∈ ({1, 2, 3} : Finset ℤ), -k ≠ n ∧ n + k ≠ n ∧ n + 2 * k ≠ 0 := by
      by_contra hc; push Not at hc
      have h1 := hc 1 (by simp); have h2 := hc 2 (by simp); have h3 := hc 3 (by simp)
      omega
    obtain ⟨k, _, hmk, hnk, h2k⟩ := hk_ex
    have hm_ne : ((-k : ℤ) : ℂ) ≠ c := fun hc ↦ hmk (Int.cast_injective (hc.trans hnc.symm))
    have hn_ne : ((n + k : ℤ) : ℂ) ≠ c := fun hc ↦ hnk (Int.cast_injective (hc.trans hnc.symm))
    have hr := hβ (-k) (n + k)
    rw [show (-k : ℤ) + (n + k) = n by omega, hβ_ne (-k) hm_ne, hβ_ne (n + k) hn_ne] at hr
    simp only [mul_zero, sub_zero] at hr
    have hnz : (2 : ℂ) * ((n + 2 * k : ℤ) : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr h2k)
    have hr' : (2 : ℂ) * ((n + 2 * k : ℤ) : ℂ) * β n = 0 := by
      simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_ofNat] at hr ⊢
      linear_combination hr
    exact (mul_eq_zero.mp hr').resolve_left hnz
  · exact hβ_ne n hnc

/-- Every homogeneous `1/2`-derivation of `WittAB a b` (`b ≠ -1`) vanishes if `t ≠ 0` and is scalar
if `t = 0`. -/
theorem homogeneous_halfDeriv_ne_neg_one {a b : ℂ} (hb : b ≠ -1) {t : ℤ}
    {ψ : WittAB a b →ₗ[ℂ] WittAB a b}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (grading a b) ((2 : ℂ)⁻¹) t ψ) :
    (t ≠ 0 → ψ = 0) ∧ (t = 0 → ∃ c : ℂ, ψ = c • LinearMap.id) := by
  obtain ⟨hγ, hα, hμ, hβ⟩ := hom_coeff_rels hψ
  have hγ0 : ∀ m : ℤ, (ψ (I a b m)).lVal.coeff (m + t) = 0 := hom_gamma_eq_zero hγ
  have hαc : ∀ m : ℤ, (ψ (L a b m)).lVal.coeff (m + t) = (ψ (L a b 0)).lVal.coeff (0 + t) :=
    hom_alpha_eq_const hα
  have hβ0 : ∀ m : ℤ, (ψ (L a b m)).iVal.coeff (m + t) = 0 := hom_beta_eq_zero_of_ne hb hβ
  have hμ' : ∀ m n : ℤ, (2 : ℂ) * ((n : ℂ) + b * m + a) * (ψ (I a b (m + n))).iVal.coeff
      (m + n + t) = ((n : ℂ) + b * (m + t) + a) * (ψ (L a b 0)).lVal.coeff (0 + t) +
      ((n : ℂ) + t + b * m + a) * (ψ (I a b n)).iVal.coeff (n + t) := fun m n ↦ by
    have h := hμ m n
    dsimp only at h
    rwa [hαc m] at h
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · obtain ⟨hA, hμ0⟩ := hom_alpha_zero_of_ne_of_t_ne hb ht (A := (ψ (L a b 0)).lVal.coeff (0 + t))
      (μ := fun k ↦ (ψ (I a b k)).iVal.coeff (k + t)) hμ'
    refine linearMap_ext a b (fun m ↦ ?_) (fun m ↦ ?_)
    · rw [(hom_decomp hψ m).1, hαc m, hA, hβ0 m]; simp
    · rw [(hom_decomp hψ m).2, hγ0 m, hμ0 m]; simp
  · subst ht
    have hμA : ∀ m : ℤ, (ψ (I a b m)).iVal.coeff (m + (0 : ℤ)) =
        (ψ (L a b 0)).lVal.coeff (0 + (0 : ℤ)) := hom_mu_eq_of_zero hμ'
    refine ⟨(ψ (L a b 0)).lVal.coeff 0, linearMap_ext a b (fun m ↦ ?_) (fun m ↦ ?_)⟩
    · rw [(hom_decomp hψ m).1, hαc m, hβ0 m]; simp
    · rw [(hom_decomp hψ m).2, hγ0 m, hμA m]; simp

/-- **`[FKL]` Theorem `dif` (part 1)**: if `b ≠ -1`, every `1/2`-derivation of `WittAB a b` is
trivial (`c • LinearMap.id`). -/
theorem halfDeriv_trivial_of_ne_neg_one {a b : ℂ} (hb : b ≠ -1)
    {φ : WittAB a b →ₗ[ℂ] WittAB a b} (hφ : IsHalfDerivation φ) :
    IsTrivialHalfDerivation φ := by
  have hp0 := (homogeneous_halfDeriv_ne_neg_one hb
    (LieAlgebra.IsDeltaDerivation.isHomogeneousDeltaDerivation_gradeProj (grading a b) hφ 0)).2
    rfl
  obtain ⟨c, hc⟩ := hp0
  have hact : ∀ (m : ℤ) (x : WittAB a b), x ∈ grading a b m → φ x = c • x := fun m x hx ↦ by
    classical
    conv_lhs => rw [← DirectSum.sum_support_decompose (grading a b) (φ x)]
    have hterm : ∀ k : ℤ, k ≠ m →
        (DirectSum.decompose (grading a b) (φ x) k : WittAB a b) = 0 := fun k hk ↦ by
      have hgp := (homogeneous_halfDeriv_ne_neg_one hb
        (LieAlgebra.IsDeltaDerivation.isHomogeneousDeltaDerivation_gradeProj
          (grading a b) hφ (k - m))).1 (sub_ne_zero.mpr hk)
      have hmem := LieAlgebra.gradeProj_of_mem (grading a b) φ (k - m) hx
      rw [sub_add_cancel, hgp, LinearMap.zero_apply] at hmem
      exact hmem.symm
    have h0 : (DirectSum.decompose (grading a b) (φ x) m : WittAB a b) = c • x := by
      have hmem := LieAlgebra.gradeProj_of_mem (grading a b) φ 0 hx
      rw [zero_add, hc] at hmem
      exact hmem.symm
    by_cases hm : m ∈ (DirectSum.decompose (grading a b) (φ x)).support
    · rw [Finset.sum_eq_single m (fun k _ hk ↦ hterm k hk) (fun h ↦ absurd hm h), h0]
    · have hm0 : (DirectSum.decompose (grading a b) (φ x) m : WittAB a b) = 0 := by
        rw [DFinsupp.notMem_support_iff.mp hm]; rfl
      rw [Finset.sum_eq_zero (fun k hk ↦ hterm k (fun heq ↦ hm (heq ▸ hk))), ← h0, hm0]
  exact ⟨c, linearMap_ext a b (fun m ↦ hact m _ (L_mem_grading a b m))
    (fun m ↦ hact m _ (I_mem_grading a b m))⟩

/-- Every homogeneous `1/2`-derivation of `WittAB a (-1)` of degree `t` is given on basis elements
by two scalar constants `α, β : ℂ`. -/
theorem homogeneous_halfDeriv_neg_one {a : ℂ} {t : ℤ} {ψ : WittAB a (-1) →ₗ[ℂ] WittAB a (-1)}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (grading a (-1)) ((2 : ℂ)⁻¹) t ψ) :
    let α := (ψ (L a (-1) 0)).lVal.coeff t
    let β := (ψ (L a (-1) 0)).iVal.coeff t
    ∀ m : ℤ,
      ψ (L a (-1) m) = α • L a (-1) (m + t) + β • I a (-1) (m + t) ∧
        ψ (I a (-1) m) = α • I a (-1) (m + t) := by
  obtain ⟨hγ, hα, hμ, hβ⟩ := hom_coeff_rels hψ
  have hγ0 : ∀ m : ℤ, (ψ (I a (-1) m)).lVal.coeff (m + t) = 0 := hom_gamma_eq_zero hγ
  have hαc : ∀ m : ℤ, (ψ (L a (-1) m)).lVal.coeff (m + t) =
      (ψ (L a (-1) 0)).lVal.coeff (0 + t) := hom_alpha_eq_const hα
  have hβc : ∀ m : ℤ, (ψ (L a (-1) m)).iVal.coeff (m + t) =
      (ψ (L a (-1) 0)).iVal.coeff (0 + t) := hom_beta_eq_neg_one hβ
  have hμ' : ∀ m n : ℤ, (2 : ℂ) * ((n : ℂ) + (-1 : ℂ) * m + a) *
      (ψ (I a (-1) (m + n))).iVal.coeff (m + n + t) =
      ((n : ℂ) + (-1 : ℂ) * (m + t) + a) * (ψ (L a (-1) 0)).lVal.coeff (0 + t) +
      ((n : ℂ) + t + (-1 : ℂ) * m + a) * (ψ (I a (-1) n)).iVal.coeff (n + t) := fun m n ↦ by
    have h := hμ m n
    dsimp only at h
    rwa [hαc m] at h
  have hμc : ∀ m : ℤ, (ψ (I a (-1) m)).iVal.coeff (m + t) =
      (ψ (L a (-1) 0)).lVal.coeff (0 + t) := hom_mu_eq_neg_one hμ'
  intro α β m
  refine ⟨?_, ?_⟩
  · rw [(hom_decomp hψ m).1, hαc m, hβc m, zero_add]
  · rw [(hom_decomp hψ m).2, hγ0 m, hμc m, zero_add, zero_smul, zero_add]

private lemma decompose_lVal_coeff {a b : ℂ} (x : WittAB a b) (t : ℤ) :
    (DirectSum.decompose (grading a b) x t : WittAB a b).lVal.coeff t = x.lVal.coeff t := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose (grading a b) x]
  have hcoeff : ∀ (S : Finset ℤ) (f : ℤ → WittAB a b),
      (∑ k ∈ S, f k).lVal.coeff t = ∑ k ∈ S, (f k).lVal.coeff t := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | insert k s hk ih => simp [Finset.sum_insert hk, AddMonoidAlgebra.coeff_add, ih]
  rw [hcoeff]
  by_cases ht : t ∈ (DirectSum.decompose (grading a b) x).support
  · rw [Finset.sum_eq_single t (fun k _ hk ↦ ?_) (fun h ↦ absurd ht h)]
    exact ((DirectSum.decompose (grading a b) x k).2 t hk.symm).1
  · have ht0 : (DirectSum.decompose (grading a b) x t : WittAB a b) = 0 := by
      rw [DFinsupp.notMem_support_iff.mp ht]; rfl
    rw [ht0, zero_lVal, AddMonoidAlgebra.coeff_zero, eq_comm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkt : t ≠ k := fun heq ↦ ht (heq ▸ hk)
    exact ((DirectSum.decompose (grading a b) x k).2 t hkt).1

private lemma decompose_iVal_coeff {a b : ℂ} (x : WittAB a b) (t : ℤ) :
    (DirectSum.decompose (grading a b) x t : WittAB a b).iVal.coeff t = x.iVal.coeff t := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose (grading a b) x]
  have hcoeff : ∀ (S : Finset ℤ) (f : ℤ → WittAB a b),
      (∑ k ∈ S, f k).iVal.coeff t = ∑ k ∈ S, (f k).iVal.coeff t := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | insert k s hk ih => simp [Finset.sum_insert hk, AddMonoidAlgebra.coeff_add, ih]
  rw [hcoeff]
  by_cases ht : t ∈ (DirectSum.decompose (grading a b) x).support
  · rw [Finset.sum_eq_single t (fun k _ hk ↦ ?_) (fun h ↦ absurd ht h)]
    exact ((DirectSum.decompose (grading a b) x k).2 t hk.symm).2
  · have ht0 : (DirectSum.decompose (grading a b) x t : WittAB a b) = 0 := by
      rw [DFinsupp.notMem_support_iff.mp ht]; rfl
    rw [ht0, zero_iVal, AddMonoidAlgebra.coeff_zero, eq_comm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkt : t ≠ k := fun heq ↦ ht (heq ▸ hk)
    exact ((DirectSum.decompose (grading a b) x k).2 t hkt).2

/-- **`[FKL]` Theorem `dif` (part 2)**: every `1/2`-derivation `φ` of `WittAB a (-1)` has the
form `φ (L m) = ∑ α_t L_{m+t} + ∑ β_t I_{m+t}` and `φ (I m) = ∑ α_t I_{m+t}` for finitely
supported families `α, β : ℤ →₀ ℂ`. -/
theorem halfDeriv_neg_one {a : ℂ} {φ : WittAB a (-1) →ₗ[ℂ] WittAB a (-1)}
    (hφ : IsHalfDerivation φ) :
    ∃ α β : ℤ →₀ ℂ, ∀ m : ℤ,
      φ (L a (-1) m) =
          (α.sum fun t c ↦ c • L a (-1) (m + t)) +
            (β.sum fun t c ↦ c • I a (-1) (m + t)) ∧
        φ (I a (-1) m) = α.sum fun t c ↦ c • I a (-1) (m + t) := by
  classical
  let α : ℤ →₀ ℂ := (φ (L a (-1) 0)).lVal.coeff
  let β : ℤ →₀ ℂ := (φ (L a (-1) 0)).iVal.coeff
  refine ⟨α, β, fun m ↦ ?_⟩
  have hgp_coef : ∀ t : ℤ,
      (LieAlgebra.gradeProj (grading a (-1)) φ t (L a (-1) 0)).lVal.coeff t = α t ∧
      (LieAlgebra.gradeProj (grading a (-1)) φ t (L a (-1) 0)).iVal.coeff t = β t := fun t ↦ by
    rw [LieAlgebra.gradeProj_of_mem (grading a (-1)) φ t (L_mem_grading a (-1) 0), add_zero]
    exact ⟨decompose_lVal_coeff _ t, decompose_iVal_coeff _ t⟩
  have hgp_L : ∀ t : ℤ, LieAlgebra.gradeProj (grading a (-1)) φ t (L a (-1) m) =
      α t • L a (-1) (m + t) + β t • I a (-1) (m + t) := fun t ↦ by
    have hhom := (homogeneous_halfDeriv_neg_one
      (LieAlgebra.IsDeltaDerivation.isHomogeneousDeltaDerivation_gradeProj
        (grading a (-1)) hφ t) m).1
    rwa [(hgp_coef t).1, (hgp_coef t).2] at hhom
  have hgp_I : ∀ t : ℤ, LieAlgebra.gradeProj (grading a (-1)) φ t (I a (-1) m) =
      α t • I a (-1) (m + t) := fun t ↦ by
    have hhom := (homogeneous_halfDeriv_neg_one
      (LieAlgebra.IsDeltaDerivation.isHomogeneousDeltaDerivation_gradeProj
        (grading a (-1)) hφ t) m).2
    rwa [(hgp_coef t).1] at hhom
  refine ⟨?_, ?_⟩
  · let S := (DirectSum.decompose (grading a (-1)) (φ (L a (-1) m))).support
    let T := S.image (· - m)
    have hzero_out : ∀ t : ℤ, t ∉ T → α t = 0 ∧ β t = 0 := by
      intro t ht
      have hm_not : m + t ∉ S := fun hm ↦ ht (Finset.mem_image.mpr ⟨m + t, hm, by omega⟩)
      have h0 : LieAlgebra.gradeProj (grading a (-1)) φ t (L a (-1) m) = 0 := by
        rw [LieAlgebra.gradeProj_of_mem (grading a (-1)) φ t (L_mem_grading a (-1) m),
          add_comm t m, DFinsupp.notMem_support_iff.mp hm_not]; rfl
      rw [hgp_L t] at h0
      have hl := congrArg (fun x : WittAB a (-1) ↦ x.lVal.coeff (m + t)) h0
      have hi := congrArg (fun x : WittAB a (-1) ↦ x.iVal.coeff (m + t)) h0
      simp only [add_lVal, smul_lVal, L_lVal, I_lVal, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero,
        zero_lVal, add_iVal, smul_iVal, L_iVal, I_iVal, zero_iVal, Finsupp.coe_add,
        Finsupp.coe_smul, Finsupp.coe_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hl hi
      exact ⟨hl, hi⟩
    have ha_supp : α.support ⊆ T := fun t ht ↦ by
      by_contra hnt; exact Finsupp.mem_support_iff.mp ht (hzero_out t hnt).1
    have hb_supp : β.support ⊆ T := fun t ht ↦ by
      by_contra hnt; exact Finsupp.mem_support_iff.mp ht (hzero_out t hnt).2
    rw [Finsupp.sum_of_support_subset α ha_supp (fun t c ↦ c • L a (-1) (m + t))
        (fun _ _ ↦ zero_smul ℂ _),
      Finsupp.sum_of_support_subset β hb_supp (fun t c ↦ c • I a (-1) (m + t))
        (fun _ _ ↦ zero_smul ℂ _),
      ← Finset.sum_add_distrib]
    dsimp only [T]
    rw [Finset.sum_image (fun x _ y _ h ↦ by omega)]
    conv_lhs => rw [← DirectSum.sum_support_decompose (grading a (-1)) (φ (L a (-1) m))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hgp_L (k - m),
      LieAlgebra.gradeProj_of_mem (grading a (-1)) φ (k - m) (L_mem_grading a (-1) m),
      sub_add_cancel]
  · let S := (DirectSum.decompose (grading a (-1)) (φ (I a (-1) m))).support
    let T := S.image (· - m)
    have hzero_out : ∀ t : ℤ, t ∉ T → α t = 0 := by
      intro t ht
      have hm_not : m + t ∉ S := fun hm ↦ ht (Finset.mem_image.mpr ⟨m + t, hm, by omega⟩)
      have h0 : LieAlgebra.gradeProj (grading a (-1)) φ t (I a (-1) m) = 0 := by
        rw [LieAlgebra.gradeProj_of_mem (grading a (-1)) φ t (I_mem_grading a (-1) m),
          add_comm t m, DFinsupp.notMem_support_iff.mp hm_not]; rfl
      rw [hgp_I t] at h0
      have hi := congrArg (fun x : WittAB a (-1) ↦ x.iVal.coeff (m + t)) h0
      simp only [smul_iVal, I_iVal, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_zero, zero_iVal, Finsupp.coe_smul, Finsupp.coe_zero, Pi.smul_apply,
        Pi.zero_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hi
      exact hi
    have ha_supp : α.support ⊆ T := fun t ht ↦ by
      by_contra hnt; exact Finsupp.mem_support_iff.mp ht (hzero_out t hnt)
    rw [Finsupp.sum_of_support_subset α ha_supp (fun t c ↦ c • I a (-1) (m + t))
      (fun _ _ ↦ zero_smul ℂ _)]
    dsimp only [T]
    rw [Finset.sum_image (fun x _ y _ h ↦ by omega)]
    conv_lhs => rw [← DirectSum.sum_support_decompose (grading a (-1)) (φ (I a (-1) m))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hgp_I (k - m),
      LieAlgebra.gradeProj_of_mem (grading a (-1)) φ (k - m) (I_mem_grading a (-1) m),
      sub_add_cancel]

end TheoremDif

end WittAB

end Papers.arxiv_2405_11108
