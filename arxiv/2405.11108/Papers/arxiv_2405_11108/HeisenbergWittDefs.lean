module

public import PaperLib.Algebra.TransposedPoisson.Basic
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Analysis.Complex.Basic

/-!
# Not-Finitely Graded Heisenberg-Witt Algebras $HW_n(G)$

Constructs the Heisenberg-Witt Lie algebra `HeisenbergWitt G n` (`HW_n(G)`) for an additive
subgroup `G : AddSubgroup ℂ` and `n : ℤ`, using the derivation `hwDeriv G n` on
`AddMonoidAlgebra ℂ (G × ℤ)` on two copies (`L` and `H`), together with its canonical basis and
`G`-grading.

## Main declarations

- `Papers.arxiv_2405_11108.hwDeriv`, `isMulDerivation_hwDeriv`.
- `Papers.arxiv_2405_11108.HeisenbergWitt`, `HeisenbergWitt.L`, `HeisenbergWitt.H`,
  `HeisenbergWitt.basis`, `HeisenbergWitt.lie_L_L`, `HeisenbergWitt.lie_L_H`,
  `HeisenbergWitt.lie_H_L`, `HeisenbergWitt.lie_H_H`, `HeisenbergWitt.grading`,
  `HeisenbergWitt.instGradedLieAlgebra`.

## Source correspondence

From `main.tex` (`\section{... HW_n(G)}`, `main.tex:1056-1063`):
- Relations `(\ref{ad})`, `(\ref{cd})`, `(\ref{bd})`: `HeisenbergWitt`, `HeisenbergWitt.lie_L_L`,
  `HeisenbergWitt.lie_L_H`, `HeisenbergWitt.lie_H_H`.
- `G`-grading (`main.tex:1095-1097`): `HeisenbergWitt.grading`,
  `HeisenbergWitt.instGradedLieAlgebra`.

## Formalization Notes

None in the definition of `HW_n(G)`. See `HeisenbergWitt.lean` and `README.md#formalization-notes`
for Theorem `main3`.
-/

public section

namespace Papers.arxiv_2405_11108

open scoped DirectSum

section Derivation

variable (G : AddSubgroup ℂ) (n : ℤ)

/-- Canonical `ℂ`-derivation on `AddMonoidAlgebra ℂ (G × ℤ)` sending `single (g, i) 1` to
`g • single (g, i) 1 + i • single (g, i + n) 1`. -/
noncomputable def hwDeriv :
    AddMonoidAlgebra ℂ (G × ℤ) →ₗ[ℂ] AddMonoidAlgebra ℂ (G × ℤ) :=
  (AddMonoidAlgebra.basis (G × ℤ) ℂ).constr ℂ fun p ↦
    (p.1 : ℂ) • AddMonoidAlgebra.single p 1 +
      (p.2 : ℂ) • AddMonoidAlgebra.single (p.1, p.2 + n) 1

/-- Evaluation of `hwDeriv` on a single basis monomial. -/
@[simp]
theorem hwDeriv_single (g : G) (i : ℤ) :
    hwDeriv G n (AddMonoidAlgebra.single (g, i) 1) =
      (g : ℂ) • AddMonoidAlgebra.single (g, i) 1 +
        (i : ℂ) • AddMonoidAlgebra.single (g, i + n) 1 := by
  conv_lhs => rw [hwDeriv, ← AddMonoidAlgebra.basis_apply, Module.Basis.constr_basis]

/-- `hwDeriv G n` is a multiplicative derivation on `AddMonoidAlgebra ℂ (G × ℤ)`. -/
theorem isMulDerivation_hwDeriv : (hwDeriv G n).IsMulDerivation := by
  rw [LinearMap.isMulDerivation_iff]
  intro x y
  induction x using AddMonoidAlgebra.induction_on with
  | of p =>
    induction y using AddMonoidAlgebra.induction_on with
    | of q =>
      rcases p with ⟨g₁, i₁⟩
      rcases q with ⟨g₂, i₂⟩
      simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd, AddMonoidAlgebra.single_mul_single,
        one_mul]
      simp only [Prod.mk_add_mk, hwDeriv_single, mul_add, mul_smul_comm,
        AddMonoidAlgebra.single_mul_single, mul_one, AddSubgroup.coe_add, Int.cast_add, add_smul]
      have ha2 : i₁ + (i₂ + n) = i₁ + i₂ + n := by omega
      have ha3 : i₂ + (i₁ + n) = i₁ + i₂ + n := by omega
      rw [ha2, ha3]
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

end Derivation

/-- The not-finitely graded Heisenberg-Witt Lie algebra `HW_n(G)` over `ℂ`, realized on two
copies (`lVal`, `hVal`) of `AddMonoidAlgebra ℂ (G × ℤ)`. -/
@[ext]
structure HeisenbergWitt (G : AddSubgroup ℂ) (n : ℤ) where
  /-- `L`-component in `ℂ[G × ℤ]`. -/
  lVal : AddMonoidAlgebra ℂ (G × ℤ)
  /-- `H`-component in `ℂ[G × ℤ]`. -/
  hVal : AddMonoidAlgebra ℂ (G × ℤ)

namespace HeisenbergWitt

section LinearStructure

variable {G : AddSubgroup ℂ} {n : ℤ}

/-- Componentwise `AddCommGroup` on `HeisenbergWitt G n`. -/
noncomputable instance instAddCommGroup : AddCommGroup (HeisenbergWitt G n) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.lVal + y.lVal, x.hVal + y.hVal⟩
  neg x := ⟨-x.lVal, -x.hVal⟩
  sub x y := ⟨x.lVal - y.lVal, x.hVal - y.hVal⟩
  nsmul n x := ⟨n • x.lVal, n • x.hVal⟩
  zsmul z x := ⟨z • x.lVal, z • x.hVal⟩
  add_assoc _ _ _ := HeisenbergWitt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := HeisenbergWitt.ext (zero_add _) (zero_add _)
  add_zero _ := HeisenbergWitt.ext (add_zero _) (add_zero _)
  nsmul_zero x := HeisenbergWitt.ext (zero_nsmul x.lVal) (zero_nsmul x.hVal)
  nsmul_succ k x := HeisenbergWitt.ext (succ_nsmul x.lVal k) (succ_nsmul x.hVal k)
  zsmul_zero' x := HeisenbergWitt.ext (zero_zsmul x.lVal) (zero_zsmul x.hVal)
  zsmul_succ' k x :=
    HeisenbergWitt.ext (SubNegMonoid.zsmul_succ' k x.lVal) (SubNegMonoid.zsmul_succ' k x.hVal)
  zsmul_neg' k x :=
    HeisenbergWitt.ext (SubNegMonoid.zsmul_neg' k x.lVal) (SubNegMonoid.zsmul_neg' k x.hVal)
  neg_add_cancel _ := HeisenbergWitt.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := HeisenbergWitt.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := HeisenbergWitt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

/-- Inhabited instance on `HeisenbergWitt G n`. -/
noncomputable instance instInhabited : Inhabited (HeisenbergWitt G n) := ⟨0⟩

/-- Componentwise `ℂ`-module structure on `HeisenbergWitt G n`. -/
noncomputable instance instModule : Module ℂ (HeisenbergWitt G n) where
  smul r x := ⟨r • x.lVal, r • x.hVal⟩
  one_smul _ := HeisenbergWitt.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := HeisenbergWitt.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := HeisenbergWitt.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := HeisenbergWitt.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := HeisenbergWitt.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul x := HeisenbergWitt.ext (zero_smul ℂ x.lVal) (zero_smul ℂ x.hVal)

@[simp] theorem zero_lVal : (0 : HeisenbergWitt G n).lVal = 0 := rfl
@[simp] theorem zero_hVal : (0 : HeisenbergWitt G n).hVal = 0 := rfl
@[simp] theorem add_lVal (x y : HeisenbergWitt G n) :
    (x + y).lVal = x.lVal + y.lVal := rfl
@[simp] theorem add_hVal (x y : HeisenbergWitt G n) :
    (x + y).hVal = x.hVal + y.hVal := rfl
@[simp] theorem neg_lVal (x : HeisenbergWitt G n) : (-x).lVal = -x.lVal := rfl
@[simp] theorem neg_hVal (x : HeisenbergWitt G n) : (-x).hVal = -x.hVal := rfl
@[simp] theorem sub_lVal (x y : HeisenbergWitt G n) :
    (x - y).lVal = x.lVal - y.lVal := rfl
@[simp] theorem sub_hVal (x y : HeisenbergWitt G n) :
    (x - y).hVal = x.hVal - y.hVal := rfl
@[simp] theorem smul_lVal (r : ℂ) (x : HeisenbergWitt G n) :
    (r • x).lVal = r • x.lVal := rfl
@[simp] theorem smul_hVal (r : ℂ) (x : HeisenbergWitt G n) :
    (r • x).hVal = r • x.hVal := rfl

variable (G n)

/-- Canonical `ℂ`-linear equivalence with `AddMonoidAlgebra ℂ (G × ℤ)` squared. -/
@[expose] noncomputable def ofProd :
    (AddMonoidAlgebra ℂ (G × ℤ) × AddMonoidAlgebra ℂ (G × ℤ)) ≃ₗ[ℂ] HeisenbergWitt G n where
  toFun p := ⟨p.1, p.2⟩
  invFun x := (x.lVal, x.hVal)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Basis generator `L_{g, i}` in `HW_n(G)`. -/
@[expose] noncomputable def L (g : G) (i : ℤ) : HeisenbergWitt G n :=
  ⟨AddMonoidAlgebra.single (g, i) 1, 0⟩

/-- Basis generator `H_{g, i}` in `HW_n(G)`. -/
@[expose] noncomputable def H (g : G) (i : ℤ) : HeisenbergWitt G n :=
  ⟨0, AddMonoidAlgebra.single (g, i) 1⟩

@[simp] theorem L_lVal (g : G) (i : ℤ) :
    (L G n g i).lVal = AddMonoidAlgebra.single (g, i) 1 := rfl
@[simp] theorem L_hVal (g : G) (i : ℤ) : (L G n g i).hVal = 0 := rfl
@[simp] theorem H_lVal (g : G) (i : ℤ) : (H G n g i).lVal = 0 := rfl
@[simp] theorem H_hVal (g : G) (i : ℤ) :
    (H G n g i).hVal = AddMonoidAlgebra.single (g, i) 1 := rfl

/-- Canonical `ℂ`-basis of `HeisenbergWitt G n` indexed by `(G × ℤ) ⊕ (G × ℤ)`. -/
noncomputable def basis : Module.Basis ((G × ℤ) ⊕ (G × ℤ)) ℂ (HeisenbergWitt G n) :=
  ((AddMonoidAlgebra.basis (G × ℤ) ℂ).prod (AddMonoidAlgebra.basis (G × ℤ) ℂ)).map (ofProd G n)

@[simp]
theorem basis_inl (p : G × ℤ) : basis G n (Sum.inl p) = L G n p.1 p.2 := by
  simp [basis, ofProd, L]

@[simp]
theorem basis_inr (p : G × ℤ) : basis G n (Sum.inr p) = H G n p.1 p.2 := by
  simp [basis, ofProd, H]

@[simp]
theorem basis_repr_inl (x : HeisenbergWitt G n) (p : G × ℤ) :
    (basis G n).repr x (Sum.inl p) = x.lVal.coeff p := by
  simp [basis, ofProd, AddMonoidAlgebra.basis, AddMonoidAlgebra.coeffLinearEquiv_apply]

@[simp]
theorem basis_repr_inr (x : HeisenbergWitt G n) (p : G × ℤ) :
    (basis G n).repr x (Sum.inr p) = x.hVal.coeff p := by
  simp [basis, ofProd, AddMonoidAlgebra.basis, AddMonoidAlgebra.coeffLinearEquiv_apply]

/-- Two `ℂ`-linear maps out of `HeisenbergWitt G n` agree iff they agree on `L g i` and `H g i`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {φ ψ : HeisenbergWitt G n →ₗ[ℂ] M}
    (hL : ∀ (g : G) (i : ℤ), φ (L G n g i) = ψ (L G n g i))
    (hH : ∀ (g : G) (i : ℤ), φ (H G n g i) = ψ (H G n g i)) : φ = ψ := by
  apply (basis G n).ext
  rintro (⟨g, i⟩ | ⟨g, i⟩)
  · simpa [basis_inl] using hL g i
  · simpa [basis_inr] using hH g i

end LinearStructure

section LieStructure

variable {G : AddSubgroup ℂ} {n : ℤ}

/-- Lie bracket on `HeisenbergWitt G n`, realizing `W_n(G) ⋉ ℂ[G × ℤ]`. -/
noncomputable instance instBracket : Bracket (HeisenbergWitt G n) (HeisenbergWitt G n) where
  bracket x y :=
    ⟨x.lVal * hwDeriv G n y.lVal - y.lVal * hwDeriv G n x.lVal,
      x.lVal * hwDeriv G n y.hVal - y.lVal * hwDeriv G n x.hVal⟩

@[simp]
theorem lie_lVal (x y : HeisenbergWitt G n) :
    (⁅x, y⁆).lVal = x.lVal * hwDeriv G n y.lVal - y.lVal * hwDeriv G n x.lVal := rfl

@[simp]
theorem lie_hVal (x y : HeisenbergWitt G n) :
    (⁅x, y⁆).hVal = x.lVal * hwDeriv G n y.hVal - y.lVal * hwDeriv G n x.hVal := rfl

/-- `LieRing` instance on `HeisenbergWitt G n`. -/
noncomputable instance instLieRing : LieRing (HeisenbergWitt G n) :=
  { add_lie := fun x y z ↦ HeisenbergWitt.ext
      (by simp only [add_lVal, lie_lVal, add_mul, map_add, mul_add]; abel)
      (by simp only [add_lVal, lie_hVal, add_hVal, add_mul, map_add, mul_add]; abel)
    lie_add := fun x y z ↦ HeisenbergWitt.ext
      (by simp only [add_lVal, lie_lVal, add_mul, map_add, mul_add]; abel)
      (by simp only [add_lVal, lie_hVal, add_hVal, add_mul, map_add, mul_add]; abel)
    lie_self := fun x ↦ HeisenbergWitt.ext (by simp [sub_self]) (by simp [sub_self])
    leibniz_lie := fun x y z ↦ by
      have hD := isMulDerivation_hwDeriv G n
      have hmul : ∀ a b : AddMonoidAlgebra ℂ (G × ℤ),
          hwDeriv G n (a * b) = a * hwDeriv G n b + b * hwDeriv G n a := fun a b ↦ by
        simpa only [smul_eq_mul, add_comm] using hD a b
      refine HeisenbergWitt.ext ?_ ?_
      · simp only [lie_lVal, add_lVal, map_sub, hmul]
        ring
      · simp only [lie_lVal, lie_hVal, add_hVal, map_sub, hmul]
        ring }

/-- `LieAlgebra ℂ` instance on `HeisenbergWitt G n`. -/
noncomputable instance instLieAlgebra : LieAlgebra ℂ (HeisenbergWitt G n) where
  lie_smul r x y := HeisenbergWitt.ext
    (by simp only [smul_lVal, lie_lVal, map_smul, mul_smul_comm, smul_mul_assoc, smul_sub])
    (by simp only [smul_lVal, smul_hVal, lie_hVal, map_smul, mul_smul_comm, smul_mul_assoc,
      smul_sub])

/-- `[L_{α, i}, L_{β, j}] = (β - α) L_{α+β, i+j} + (j - i) L_{α+β, i+j+n}`. -/
@[simp]
theorem lie_L_L (α β : G) (i j : ℤ) :
    ⁅L G n α i, L G n β j⁆ =
      ((β : ℂ) - α) • L G n (α + β) (i + j) +
        ((j : ℂ) - i) • L G n (α + β) (i + j + n) := by
  apply HeisenbergWitt.ext
  · simp only [lie_lVal, L_lVal, hwDeriv_single, mul_add, mul_smul_comm,
      AddMonoidAlgebra.single_mul_single, one_mul, Prod.mk_add_mk, add_lVal, smul_lVal]
    rw [add_comm β α, add_comm j i]
    simp only [sub_smul]
    abel
  · simp

/-- `[L_{α, i}, H_{β, j}] = β H_{α+β, i+j} + j H_{α+β, i+j+n}`. -/
@[simp]
theorem lie_L_H (α β : G) (i j : ℤ) :
    ⁅L G n α i, H G n β j⁆ =
      (β : ℂ) • H G n (α + β) (i + j) +
        (j : ℂ) • H G n (α + β) (i + j + n) := by
  apply HeisenbergWitt.ext
  · simp
  · simp only [lie_hVal, L_lVal, H_hVal, H_lVal, zero_mul, sub_zero,
      hwDeriv_single, mul_add, mul_smul_comm, AddMonoidAlgebra.single_mul_single,
      one_mul, Prod.mk_add_mk, add_hVal, smul_hVal, add_assoc]

/-- `[H_{α, i}, L_{β, j}] = -(α H_{α+β, i+j} + i H_{α+β, i+j+n})`. -/
@[simp]
theorem lie_H_L (α β : G) (i j : ℤ) :
    ⁅H G n α i, L G n β j⁆ =
      -((α : ℂ) • H G n (α + β) (i + j) +
        (i : ℂ) • H G n (α + β) (i + j + n)) := by
  rw [← lie_skew, lie_L_H, add_comm β α, add_comm j i]

/-- `[H_{α, i}, H_{β, j}] = 0`. -/
@[simp]
theorem lie_H_H (α β : G) (i j : ℤ) :
    ⁅H G n α i, H G n β j⁆ = 0 := by
  apply HeisenbergWitt.ext <;> simp

end LieStructure

section Grading

variable (G : AddSubgroup ℂ) (n : ℤ)

/-- Degree-`d` homogeneous subspace `HW_n(G)_d` (`d : G`). -/
noncomputable def grading (d : G) : Submodule ℂ (HeisenbergWitt G n) where
  carrier := {x | ∀ (g : G) (i : ℤ), g ≠ d → x.lVal.coeff (g, i) = 0 ∧ x.hVal.coeff (g, i) = 0}
  zero_mem' _ _ _ := ⟨rfl, rfl⟩
  add_mem' hx hy g i hg := ⟨by simp [(hx g i hg).1, (hy g i hg).1],
    by simp [(hx g i hg).2, (hy g i hg).2]⟩
  smul_mem' r _ hx g i hg := ⟨by simp [(hx g i hg).1], by simp [(hx g i hg).2]⟩

@[simp]
theorem mem_grading_iff {d : G} {x : HeisenbergWitt G n} :
    x ∈ grading G n d ↔
      ∀ (g : G) (i : ℤ), g ≠ d → x.lVal.coeff (g, i) = 0 ∧ x.hVal.coeff (g, i) = 0 := Iff.rfl

theorem L_mem_grading (d : G) (i : ℤ) : L G n d i ∈ grading G n d := by
  intro g k hgd
  simp [L_lVal, L_hVal, AddMonoidAlgebra.coeff_single, hgd]

theorem H_mem_grading (d : G) (i : ℤ) : H G n d i ∈ grading G n d := by
  intro g k hgd
  simp [H_lVal, H_hVal, AddMonoidAlgebra.coeff_single, hgd]

private lemma hw_directSum_of_eq_of_eq {G : Type*} {L : Type*} [DecidableEq G]
    [AddCommGroup L] [Module ℂ L]
    (ℒ : G → Submodule ℂ L) {d₁ d₂ : G} (hd : d₁ = d₂) {x : L}
    (hx₁ : x ∈ ℒ d₁) (hx₂ : x ∈ ℒ d₂) :
    DirectSum.of (fun d ↦ ℒ d) d₁ ⟨x, hx₁⟩ = DirectSum.of (fun d ↦ ℒ d) d₂ ⟨x, hx₂⟩ := by
  subst hd; rfl

/-- `HeisenbergWitt G n` is `G`-graded as a Lie algebra. -/
noncomputable instance instGradedLieAlgebra : GradedLieAlgebra (grading G n) where
  decompose' x :=
    (x.lVal.coeff.sum fun p c ↦
      DirectSum.of (fun d ↦ grading G n d) p.1
        ⟨c • L G n p.1 p.2, (grading G n p.1).smul_mem c (L_mem_grading G n p.1 p.2)⟩) +
    (x.hVal.coeff.sum fun p c ↦
      DirectSum.of (fun d ↦ grading G n d) p.1
        ⟨c • H G n p.1 p.2, (grading G n p.1).smul_mem c (H_mem_grading G n p.1 p.2)⟩)
  left_inv x := by
    dsimp only
    rw [map_add, map_finsuppSum, map_finsuppSum]
    simp only [DirectSum.coeAddMonoidHom_of]
    apply HeisenbergWitt.ext
    · apply AddMonoidAlgebra.coeff_inj.mp
      have h0 : (x.hVal.coeff.sum fun p c ↦ c • H G n p.1 p.2).lVal = 0 := by
        rw [Finsupp.sum]
        have : ∀ s : Finset (G × ℤ), ∀ f : G × ℤ → HeisenbergWitt G n,
            (∀ p, (f p).lVal = 0) → (∑ p ∈ s, f p).lVal = 0 := by
          intro s f hf
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, add_lVal, hf a, ih, add_zero]
        exact this _ _ fun p ↦ by simp
      rw [add_lVal, h0, add_zero]
      change (x.lVal.coeff.sum fun p c ↦ c • L G n p.1 p.2).lVal.coeff = x.lVal.coeff
      rw [Finsupp.sum]
      conv_rhs => rw [← Finsupp.sum_single x.lVal.coeff, Finsupp.sum]
      clear h0
      induction x.lVal.coeff.support using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_lVal, AddMonoidAlgebra.coeff_add, ih]
        congr 1
        ext q
        simp [L_lVal]
    · apply AddMonoidAlgebra.coeff_inj.mp
      have h0 : (x.lVal.coeff.sum fun p c ↦ c • L G n p.1 p.2).hVal = 0 := by
        rw [Finsupp.sum]
        have : ∀ s : Finset (G × ℤ), ∀ f : G × ℤ → HeisenbergWitt G n,
            (∀ p, (f p).hVal = 0) → (∑ p ∈ s, f p).hVal = 0 := by
          intro s f hf
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, add_hVal, hf a, ih, add_zero]
        exact this _ _ fun p ↦ by simp
      rw [add_hVal, h0, zero_add]
      change (x.hVal.coeff.sum fun p c ↦ c • H G n p.1 p.2).hVal.coeff = x.hVal.coeff
      rw [Finsupp.sum]
      conv_rhs => rw [← Finsupp.sum_single x.hVal.coeff, Finsupp.sum]
      clear h0
      induction x.hVal.coeff.support using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_hVal, AddMonoidAlgebra.coeff_add, ih]
        congr 1
        ext q
        simp [H_hVal]
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero =>
      dsimp only
      rw [map_zero, zero_lVal, zero_hVal, AddMonoidAlgebra.coeff_zero,
        Finsupp.sum_zero_index, Finsupp.sum_zero_index, zero_add]
    | @of g x =>
      obtain ⟨xv, hx⟩ := x
      dsimp only
      rw [DirectSum.coeAddMonoidHom_of]
      have hl_supp : ∀ p ∈ xv.lVal.coeff.support, p.1 = g := fun ⟨p₁, p₂⟩ hp ↦ by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hp (hx p₁ p₂ hne).1
      have hh_supp : ∀ p ∈ xv.hVal.coeff.support, p.1 = g := fun ⟨p₁, p₂⟩ hp ↦ by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hp (hx p₁ p₂ hne).2
      have hmemL_s : ∀ s : Finset (G × ℤ), (∀ p ∈ s, p.1 = g) →
          (∑ p ∈ s, xv.lVal.coeff p • L G n p.1 p.2) ∈ grading G n g := fun s hs ↦
        Submodule.sum_mem _ fun p hp ↦ by
          rw [hs p hp]; exact (grading G n g).smul_mem _ (L_mem_grading G n g p.2)
      have hmemH_s : ∀ s : Finset (G × ℤ), (∀ p ∈ s, p.1 = g) →
          (∑ p ∈ s, xv.hVal.coeff p • H G n p.1 p.2) ∈ grading G n g := fun s hs ↦
        Submodule.sum_mem _ fun p hp ↦ by
          rw [hs p hp]; exact (grading G n g).smul_mem _ (H_mem_grading G n g p.2)
      have hsumL_s : ∀ (s : Finset (G × ℤ)) (hs : ∀ p ∈ s, p.1 = g),
          ∑ p ∈ s, DirectSum.of (fun d ↦ grading G n d) p.1
            ⟨xv.lVal.coeff p • L G n p.1 p.2,
              (grading G n p.1).smul_mem _ (L_mem_grading G n p.1 p.2)⟩ =
          DirectSum.of (fun d ↦ grading G n d) g
            ⟨∑ p ∈ s, xv.lVal.coeff p • L G n p.1 p.2, hmemL_s s hs⟩ := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          simp only [Finset.sum_empty]
          have hz : (⟨(0 : HeisenbergWitt G n), hmemL_s ∅ (by simp)⟩ : grading G n g) = 0 :=
            Subtype.ext rfl
          rw [hz, map_zero]
        | insert a s ha ih =>
          intro hs
          rw [Finset.sum_insert ha, ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)]
          have ha1 : a.1 = g := hs a (Finset.mem_insert_self a s)
          have ha_mem : xv.lVal.coeff a • L G n a.1 a.2 ∈ grading G n g := by
            rw [ha1]; exact (grading G n g).smul_mem _ (L_mem_grading G n g a.2)
          rw [hw_directSum_of_eq_of_eq (grading G n) ha1 _ ha_mem, ← map_add]
          congr 1; apply Subtype.ext
          rw [Submodule.coe_add]; exact (Finset.sum_insert ha).symm
      have hsumH_s : ∀ (s : Finset (G × ℤ)) (hs : ∀ p ∈ s, p.1 = g),
          ∑ p ∈ s, DirectSum.of (fun d ↦ grading G n d) p.1
            ⟨xv.hVal.coeff p • H G n p.1 p.2,
              (grading G n p.1).smul_mem _ (H_mem_grading G n p.1 p.2)⟩ =
          DirectSum.of (fun d ↦ grading G n d) g
            ⟨∑ p ∈ s, xv.hVal.coeff p • H G n p.1 p.2, hmemH_s s hs⟩ := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          simp only [Finset.sum_empty]
          have hz : (⟨(0 : HeisenbergWitt G n), hmemH_s ∅ (by simp)⟩ : grading G n g) = 0 :=
            Subtype.ext rfl
          rw [hz, map_zero]
        | insert a s ha ih =>
          intro hs
          rw [Finset.sum_insert ha, ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)]
          have ha1 : a.1 = g := hs a (Finset.mem_insert_self a s)
          have ha_mem : xv.hVal.coeff a • H G n a.1 a.2 ∈ grading G n g := by
            rw [ha1]; exact (grading G n g).smul_mem _ (H_mem_grading G n g a.2)
          rw [hw_directSum_of_eq_of_eq (grading G n) ha1 _ ha_mem, ← map_add]
          congr 1; apply Subtype.ext
          rw [Submodule.coe_add]; exact (Finset.sum_insert ha).symm
      rw [Finsupp.sum, hsumL_s xv.lVal.coeff.support hl_supp,
        Finsupp.sum, hsumH_s xv.hVal.coeff.support hh_supp, ← map_add]
      congr 1
      apply Subtype.ext
      apply HeisenbergWitt.ext
      · apply AddMonoidAlgebra.coeff_inj.mp
        rw [Submodule.coe_add]
        have h0 : (∑ p ∈ xv.hVal.coeff.support, xv.hVal.coeff p • H G n p.1 p.2).lVal = 0 := by
          have : ∀ s : Finset (G × ℤ), ∀ f : G × ℤ → HeisenbergWitt G n,
              (∀ p, (f p).lVal = 0) → (∑ p ∈ s, f p).lVal = 0 := by
            intro s f hf
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.sum_insert ha, add_lVal, hf a, ih, add_zero]
          exact this _ _ fun p ↦ by simp
        rw [add_lVal, h0, add_zero]
        change (∑ p ∈ xv.lVal.coeff.support, xv.lVal.coeff p • L G n p.1 p.2).lVal.coeff =
          xv.lVal.coeff
        conv_rhs => rw [← Finsupp.sum_single xv.lVal.coeff, Finsupp.sum]
        clear h0
        induction xv.lVal.coeff.support using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_lVal, AddMonoidAlgebra.coeff_add, ih]
          congr 1
          ext q
          simp [L_lVal]
      · apply AddMonoidAlgebra.coeff_inj.mp
        rw [Submodule.coe_add]
        have h0 : (∑ p ∈ xv.lVal.coeff.support, xv.lVal.coeff p • L G n p.1 p.2).hVal = 0 := by
          have : ∀ s : Finset (G × ℤ), ∀ f : G × ℤ → HeisenbergWitt G n,
              (∀ p, (f p).hVal = 0) → (∑ p ∈ s, f p).hVal = 0 := by
            intro s f hf
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.sum_insert ha, add_hVal, hf a, ih, add_zero]
          exact this _ _ fun p ↦ by simp
        rw [add_hVal, h0, zero_add]
        change (∑ p ∈ xv.hVal.coeff.support, xv.hVal.coeff p • H G n p.1 p.2).hVal.coeff =
          xv.hVal.coeff
        conv_rhs => rw [← Finsupp.sum_single xv.hVal.coeff, Finsupp.sum]
        clear h0
        induction xv.hVal.coeff.support using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_hVal, AddMonoidAlgebra.coeff_add, ih]
          congr 1
          ext q
          simp [H_hVal]
    | add a b ha hb =>
      have ha' := ha
      have hb' := hb
      dsimp only at ha' hb' ⊢
      have hlinL : ∀ u v : HeisenbergWitt G n,
          (u + v).lVal.coeff.sum (fun p c ↦
            DirectSum.of (fun d ↦ grading G n d) p.1
              ⟨c • L G n p.1 p.2, (grading G n p.1).smul_mem c (L_mem_grading G n p.1 p.2)⟩) =
          u.lVal.coeff.sum (fun p c ↦
            DirectSum.of (fun d ↦ grading G n d) p.1
              ⟨c • L G n p.1 p.2, (grading G n p.1).smul_mem c (L_mem_grading G n p.1 p.2)⟩) +
          v.lVal.coeff.sum (fun p c ↦
            DirectSum.of (fun d ↦ grading G n d) p.1
              ⟨c • L G n p.1 p.2, (grading G n p.1).smul_mem c (L_mem_grading G n p.1 p.2)⟩) := by
        intro u v
        refine Finsupp.sum_add_index' (fun p ↦ ?_) (fun p c₁ c₂ ↦ ?_)
        · have hz : (⟨(0 : ℂ) • L G n p.1 p.2,
              (grading G n p.1).smul_mem 0 (L_mem_grading G n p.1 p.2)⟩ :
              grading G n p.1) = 0 := Subtype.ext (zero_smul ℂ _)
          rw [hz, map_zero]
        · rw [← map_add]; congr 1; apply Subtype.ext
          rw [Submodule.coe_add]; exact add_smul c₁ c₂ _
      have hlinH : ∀ u v : HeisenbergWitt G n,
          (u + v).hVal.coeff.sum (fun p c ↦
            DirectSum.of (fun d ↦ grading G n d) p.1
              ⟨c • H G n p.1 p.2, (grading G n p.1).smul_mem c (H_mem_grading G n p.1 p.2)⟩) =
          u.hVal.coeff.sum (fun p c ↦
            DirectSum.of (fun d ↦ grading G n d) p.1
              ⟨c • H G n p.1 p.2, (grading G n p.1).smul_mem c (H_mem_grading G n p.1 p.2)⟩) +
          v.hVal.coeff.sum (fun p c ↦
            DirectSum.of (fun d ↦ grading G n d) p.1
              ⟨c • H G n p.1 p.2, (grading G n p.1).smul_mem c (H_mem_grading G n p.1 p.2)⟩) := by
        intro u v
        refine Finsupp.sum_add_index' (fun p ↦ ?_) (fun p c₁ c₂ ↦ ?_)
        · have hz : (⟨(0 : ℂ) • H G n p.1 p.2,
              (grading G n p.1).smul_mem 0 (H_mem_grading G n p.1 p.2)⟩ :
              grading G n p.1) = 0 := Subtype.ext (zero_smul ℂ _)
          rw [hz, map_zero]
        · rw [← map_add]; congr 1; apply Subtype.ext
          rw [Submodule.coe_add]; exact add_smul c₁ c₂ _
      rw [map_add, hlinL, hlinH, add_add_add_comm, ha', hb']
  bracket_mem {d₁ d₂} x y hx hy := by
    rw [vadd_eq_add]
    have hmem : ∀ a : HeisenbergWitt G n, a ∈ grading G n d₁ →
        ∀ b : HeisenbergWitt G n, b ∈ grading G n d₂ →
          ⁅a, b⁆ ∈ grading G n (d₁ + d₂) := by
      intro a ha b hb
      have hdecomp_eq : ∀ (z : HeisenbergWitt G n),
          z = (z.lVal.coeff.sum fun p c ↦ c • L G n p.1 p.2) +
              (z.hVal.coeff.sum fun p c ↦ c • H G n p.1 p.2) := fun z ↦ by
        have h1 : (DirectSum.coeAddMonoidHom (grading G n))
            ((z.lVal.coeff.sum fun p c ↦ DirectSum.of (fun d ↦ grading G n d) p.1
              ⟨c • L G n p.1 p.2,
                (grading G n p.1).smul_mem c (L_mem_grading G n p.1 p.2)⟩) +
            (z.hVal.coeff.sum fun p c ↦ DirectSum.of (fun d ↦ grading G n d) p.1
              ⟨c • H G n p.1 p.2,
                (grading G n p.1).smul_mem c (H_mem_grading G n p.1 p.2)⟩)) = z := by
          rw [map_add, map_finsuppSum, map_finsuppSum]
          simp only [DirectSum.coeAddMonoidHom_of]
          apply HeisenbergWitt.ext
          · apply AddMonoidAlgebra.coeff_inj.mp
            have h0 : (z.hVal.coeff.sum fun p c ↦ c • H G n p.1 p.2).lVal = 0 := by
              rw [Finsupp.sum]
              have : ∀ s : Finset (G × ℤ), ∀ f : G × ℤ → HeisenbergWitt G n,
                  (∀ p, (f p).lVal = 0) → (∑ p ∈ s, f p).lVal = 0 := by
                intro s f hf
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih => rw [Finset.sum_insert ha, add_lVal, hf a, ih, add_zero]
              exact this _ _ fun p ↦ by simp
            rw [add_lVal, h0, add_zero]
            change (z.lVal.coeff.sum fun p c ↦ c • L G n p.1 p.2).lVal.coeff = z.lVal.coeff
            rw [Finsupp.sum]
            conv_rhs => rw [← Finsupp.sum_single z.lVal.coeff, Finsupp.sum]
            clear h0
            induction z.lVal.coeff.support using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, add_lVal,
                AddMonoidAlgebra.coeff_add, ih]
              congr 1; ext q; simp [L_lVal]
          · apply AddMonoidAlgebra.coeff_inj.mp
            have h0 : (z.lVal.coeff.sum fun p c ↦ c • L G n p.1 p.2).hVal = 0 := by
              rw [Finsupp.sum]
              have : ∀ s : Finset (G × ℤ), ∀ f : G × ℤ → HeisenbergWitt G n,
                  (∀ p, (f p).hVal = 0) → (∑ p ∈ s, f p).hVal = 0 := by
                intro s f hf
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih => rw [Finset.sum_insert ha, add_hVal, hf a, ih, add_zero]
              exact this _ _ fun p ↦ by simp
            rw [add_hVal, h0, zero_add]
            change (z.hVal.coeff.sum fun p c ↦ c • H G n p.1 p.2).hVal.coeff = z.hVal.coeff
            rw [Finsupp.sum]
            conv_rhs => rw [← Finsupp.sum_single z.hVal.coeff, Finsupp.sum]
            clear h0
            induction z.hVal.coeff.support using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, add_hVal,
                AddMonoidAlgebra.coeff_add, ih]
              congr 1; ext q; simp [H_hVal]
        rw [map_add, map_finsuppSum, map_finsuppSum] at h1
        simp only [DirectSum.coeAddMonoidHom_of] at h1
        exact h1.symm
      rw [hdecomp_eq a, hdecomp_eq b, add_lie, lie_add, lie_add,
        Finsupp.sum, Finsupp.sum, Finsupp.sum, Finsupp.sum]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_)
      · rw [sum_lie]
        refine Submodule.sum_mem _ fun p₁ hp₁ ↦ ?_
        rw [lie_sum]
        refine Submodule.sum_mem _ fun p₂ hp₂ ↦ ?_
        have hp1 : p₁.1 = d₁ := by
          by_contra hc; exact Finsupp.mem_support_iff.mp hp₁ (ha p₁.1 p₁.2 hc).1
        have hp2 : p₂.1 = d₂ := by
          by_contra hc; exact Finsupp.mem_support_iff.mp hp₂ (hb p₂.1 p₂.2 hc).1
        rw [smul_lie, lie_smul, lie_L_L, hp1, hp2]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ (L_mem_grading G n (d₁ + d₂) _))
            (Submodule.smul_mem _ _ (L_mem_grading G n (d₁ + d₂) _))))
      · rw [sum_lie]
        refine Submodule.sum_mem _ fun p₁ hp₁ ↦ ?_
        rw [lie_sum]
        refine Submodule.sum_mem _ fun p₂ hp₂ ↦ ?_
        have hp1 : p₁.1 = d₁ := by
          by_contra hc; exact Finsupp.mem_support_iff.mp hp₁ (ha p₁.1 p₁.2 hc).1
        have hp2 : p₂.1 = d₂ := by
          by_contra hc; exact Finsupp.mem_support_iff.mp hp₂ (hb p₂.1 p₂.2 hc).2
        rw [smul_lie, lie_smul, lie_L_H, hp1, hp2]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ (H_mem_grading G n (d₁ + d₂) _))
            (Submodule.smul_mem _ _ (H_mem_grading G n (d₁ + d₂) _))))
      · rw [sum_lie]
        refine Submodule.sum_mem _ fun p₁ hp₁ ↦ ?_
        rw [lie_sum]
        refine Submodule.sum_mem _ fun p₂ hp₂ ↦ ?_
        have hp1 : p₁.1 = d₁ := by
          by_contra hc; exact Finsupp.mem_support_iff.mp hp₁ (ha p₁.1 p₁.2 hc).2
        have hp2 : p₂.1 = d₂ := by
          by_contra hc; exact Finsupp.mem_support_iff.mp hp₂ (hb p₂.1 p₂.2 hc).1
        rw [smul_lie, lie_smul, lie_H_L, hp1, hp2]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.neg_mem _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ (H_mem_grading G n (d₁ + d₂) _))
            (Submodule.smul_mem _ _ (H_mem_grading G n (d₁ + d₂) _)))))
      · rw [sum_lie]
        refine Submodule.sum_mem _ fun p₁ _ ↦ ?_
        rw [lie_sum]
        refine Submodule.sum_mem _ fun p₂ _ ↦ ?_
        rw [smul_lie, lie_smul, lie_H_H, smul_zero, smul_zero]
        exact (grading G n (d₁ + d₂)).zero_mem
    exact hmem x hx y hy

end Grading

end HeisenbergWitt

end Papers.arxiv_2405_11108
