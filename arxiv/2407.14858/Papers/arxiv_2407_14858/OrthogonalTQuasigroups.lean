module

public import Papers.arxiv_2407_14858.QuasigroupBasics
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Orthogonality Criteria for Finite Quasigroups and $T$-Quasigroups

Formalizes Theorem 1.1, Theorem 1.2, and Corollary 1.1 of Malyutina, Popov, and Shcherbacov
(`arXiv:2407.14858v1`), characterizing when a quasigroup or $T$-quasigroup is orthogonal to each
of its five proper parastrophes `(12)`, `(13)`, `(23)`, `(123)`, and `(132)`.

## Main declarations

- `orthogonal_p12_iff_finite`, `orthogonal_p13_iff_finite`, `orthogonal_p23_iff_finite`,
  `orthogonal_p123_iff_finite`, `orthogonal_p132_iff_finite`, `theorem_1_1`: equational
  orthogonality criteria for finite quasigroups (Theorem 1.1).
- `tQuasigroup_orthogonal_p12_iff`, `tQuasigroup_orthogonal_p13_iff`,
  `tQuasigroup_orthogonal_p23_iff`, `tQuasigroup_orthogonal_p123_iff`,
  `tQuasigroup_orthogonal_p132_iff`, `theorem_1_2`: automorphism-bijectivity criteria for
  orthogonality of $T$-quasigroups over arbitrary abelian groups (Theorem 1.2).
- `zmodMulAddEquiv`, `zmodPrimeTQuasigroup`, `corollary_1_1`: construction of $T$-quasigroups
  over prime fields $\mathbb{Z}_p$ orthogonal to every proper parastrophe (Corollary 1.1).

## Source correspondence

`main.tex` (`arXiv:2407.14858v1`):
- Theorem 1.1 (`main.tex:199-206`): `orthogonal_p12_iff_finite`, `orthogonal_p13_iff_finite`,
  `orthogonal_p23_iff_finite`, `orthogonal_p123_iff_finite`, `orthogonal_p132_iff_finite`,
  `theorem_1_1`.
- Theorem 1.2 (`main.tex:221-228`): `tQuasigroup_orthogonal_p12_iff`,
  `tQuasigroup_orthogonal_p13_iff`, `tQuasigroup_orthogonal_p23_iff`,
  `tQuasigroup_orthogonal_p123_iff`, `tQuasigroup_orthogonal_p132_iff`, `theorem_1_2`.
- Corollary 1.1 (`main.tex:229-232`): `zmodMulAddEquiv`, `zmodPrimeTQuasigroup`,
  `corollary_1_1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_14858

/-! ### Theorem 1.1: Orthogonality of a Finite Quasigroup to its Parastrophes -/

section FiniteQuasigroupOrthogonality

variable {Q : Type*} [Quasigroup Q] [Finite Q]

/-- Theorem 1.1 (i): a finite quasigroup `(Q, *)` is orthogonal to its `(12)`-parastrophe if
and only if `(x \ z) * x = (y \ z) * y → x = y` for all `x, y, z : Q`. -/
theorem orthogonal_p12_iff_finite :
    IsOrthogonalBinary (fun x y : Q ↦ x * y) (parastropheOp .p12) ↔
      ∀ x y z : Q, Quasigroup.ldiv x z * x = Quasigroup.ldiv y z * y → x = y := by
  rw [isOrthogonalBinary_iff_bijective, ← Finite.injective_iff_bijective]
  constructor
  · intro hinj x y z h
    have heq :
        (x * Quasigroup.ldiv x z, Quasigroup.ldiv x z * x) =
          (y * Quasigroup.ldiv y z, Quasigroup.ldiv y z * y) :=
      Prod.ext (by simp only [Quasigroup.mul_ldiv_cancel]) h
    exact congrArg Prod.fst (@hinj (x, Quasigroup.ldiv x z) (y, Quasigroup.ldiv y z) heq)
  · intro hcond ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp
    have h1 : x₁ * y₁ = x₂ * y₂ := congrArg Prod.fst hp
    have h2 : y₁ * x₁ = y₂ * x₂ := congrArg Prod.snd hp
    have hy1 : y₁ = Quasigroup.ldiv x₁ (x₁ * y₁) := (Quasigroup.ldiv_mul_cancel x₁ y₁).symm
    have hy2 : y₂ = Quasigroup.ldiv x₂ (x₁ * y₁) := by
      rw [h1]
      exact (Quasigroup.ldiv_mul_cancel x₂ y₂).symm
    have hx : x₁ = x₂ := by
      apply hcond x₁ x₂ (x₁ * y₁)
      rw [← hy1, ← hy2]
      exact h2
    subst hx
    exact Prod.ext rfl (Quasigroup.mul_left_cancel h1)

/-- Theorem 1.1 (ii): a finite quasigroup `(Q, *)` is orthogonal to its `(13)`-parastrophe if
and only if `(z * x) * x = (z * y) * y → x = y` for all `x, y, z : Q`. -/
theorem orthogonal_p13_iff_finite :
    IsOrthogonalBinary (fun x y : Q ↦ x * y) (parastropheOp .p13) ↔
      ∀ x y z : Q, (z * x) * x = (z * y) * y → x = y := by
  rw [isOrthogonalBinary_iff_bijective, ← Finite.injective_iff_bijective]
  constructor
  · intro hinj x y z h
    have heq :
        ((z * x) * x, Quasigroup.rdiv (z * x) x) = ((z * y) * y, Quasigroup.rdiv (z * y) y) :=
      Prod.ext h (by simp only [Quasigroup.mul_rdiv_cancel])
    exact congrArg Prod.snd (@hinj (z * x, x) (z * y, y) heq)
  · intro hcond ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp
    have h1 : x₁ * y₁ = x₂ * y₂ := congrArg Prod.fst hp
    have h2 : Quasigroup.rdiv x₁ y₁ = Quasigroup.rdiv x₂ y₂ := congrArg Prod.snd hp
    let z := Quasigroup.rdiv x₁ y₁
    have hx1 : z * y₁ = x₁ := Quasigroup.rdiv_mul_cancel x₁ y₁
    have hx2 : z * y₂ = x₂ := by
      dsimp only [z]
      rw [h2]
      exact Quasigroup.rdiv_mul_cancel x₂ y₂
    have hy : y₁ = y₂ := by
      apply hcond y₁ y₂ z
      rw [hx1, hx2]
      exact h1
    subst hy
    exact Prod.ext (hx1.symm.trans hx2) rfl

/-- Theorem 1.1 (iii): a finite quasigroup `(Q, *)` is orthogonal to its `(23)`-parastrophe if
and only if `x * (x * z) = y * (y * z) → x = y` for all `x, y, z : Q`. -/
theorem orthogonal_p23_iff_finite :
    IsOrthogonalBinary (fun x y : Q ↦ x * y) (parastropheOp .p23) ↔
      ∀ x y z : Q, x * (x * z) = y * (y * z) → x = y := by
  rw [isOrthogonalBinary_iff_bijective, ← Finite.injective_iff_bijective]
  constructor
  · intro hinj x y z h
    have heq :
        (x * (x * z), Quasigroup.ldiv x (x * z)) = (y * (y * z), Quasigroup.ldiv y (y * z)) :=
      Prod.ext h (by simp only [Quasigroup.ldiv_mul_cancel])
    exact congrArg Prod.fst (@hinj (x, x * z) (y, y * z) heq)
  · intro hcond ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp
    have h1 : x₁ * y₁ = x₂ * y₂ := congrArg Prod.fst hp
    have h2 : Quasigroup.ldiv x₁ y₁ = Quasigroup.ldiv x₂ y₂ := congrArg Prod.snd hp
    let z := Quasigroup.ldiv x₁ y₁
    have hy1 : x₁ * z = y₁ := Quasigroup.mul_ldiv_cancel x₁ y₁
    have hy2 : x₂ * z = y₂ := by
      dsimp only [z]
      rw [h2]
      exact Quasigroup.mul_ldiv_cancel x₂ y₂
    have hx : x₁ = x₂ := by
      apply hcond x₁ x₂ z
      rw [hy1, hy2]
      exact h1
    subst hx
    exact Prod.ext rfl (hy1.symm.trans hy2)

/-- Theorem 1.1 (iv): a finite quasigroup `(Q, *)` is orthogonal to its `(123)`-parastrophe if
and only if `x * (z * x) = y * (z * y) → x = y` for all `x, y, z : Q`. -/
theorem orthogonal_p123_iff_finite :
    IsOrthogonalBinary (fun x y : Q ↦ x * y) (parastropheOp .p123) ↔
      ∀ x y z : Q, x * (z * x) = y * (z * y) → x = y := by
  rw [isOrthogonalBinary_iff_bijective, ← Finite.injective_iff_bijective]
  constructor
  · intro hinj x y z h
    have heq :
        (x * (z * x), Quasigroup.rdiv (z * x) x) = (y * (z * y), Quasigroup.rdiv (z * y) y) :=
      Prod.ext h (by simp only [Quasigroup.mul_rdiv_cancel])
    exact congrArg Prod.fst (@hinj (x, z * x) (y, z * y) heq)
  · intro hcond ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp
    have h1 : x₁ * y₁ = x₂ * y₂ := congrArg Prod.fst hp
    have h2 : Quasigroup.rdiv y₁ x₁ = Quasigroup.rdiv y₂ x₂ := congrArg Prod.snd hp
    let z := Quasigroup.rdiv y₁ x₁
    have hy1 : z * x₁ = y₁ := Quasigroup.rdiv_mul_cancel y₁ x₁
    have hy2 : z * x₂ = y₂ := by
      dsimp only [z]
      rw [h2]
      exact Quasigroup.rdiv_mul_cancel y₂ x₂
    have hx : x₁ = x₂ := by
      apply hcond x₁ x₂ z
      rw [hy1, hy2]
      exact h1
    subst hx
    exact Prod.ext rfl (hy1.symm.trans hy2)

/-- Theorem 1.1 (v): a finite quasigroup `(Q, *)` is orthogonal to its `(132)`-parastrophe if
and only if `(x * z) * x = (y * z) * y → x = y` for all `x, y, z : Q`. -/
theorem orthogonal_p132_iff_finite :
    IsOrthogonalBinary (fun x y : Q ↦ x * y) (parastropheOp .p132) ↔
      ∀ x y z : Q, (x * z) * x = (y * z) * y → x = y := by
  rw [isOrthogonalBinary_iff_bijective, ← Finite.injective_iff_bijective]
  constructor
  · intro hinj x y z h
    have heq :
        ((x * z) * x, Quasigroup.ldiv x (x * z)) = ((y * z) * y, Quasigroup.ldiv y (y * z)) :=
      Prod.ext h (by simp only [Quasigroup.ldiv_mul_cancel])
    exact congrArg Prod.snd (@hinj (x * z, x) (y * z, y) heq)
  · intro hcond ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp
    have h1 : x₁ * y₁ = x₂ * y₂ := congrArg Prod.fst hp
    have h2 : Quasigroup.ldiv y₁ x₁ = Quasigroup.ldiv y₂ x₂ := congrArg Prod.snd hp
    let z := Quasigroup.ldiv y₁ x₁
    have hx1 : y₁ * z = x₁ := Quasigroup.mul_ldiv_cancel y₁ x₁
    have hx2 : y₂ * z = x₂ := by
      dsimp only [z]
      rw [h2]
      exact Quasigroup.mul_ldiv_cancel y₂ x₂
    have hy : y₁ = y₂ := by
      apply hcond y₁ y₂ z
      rw [hx1, hx2]
      exact h1
    subst hy
    exact Prod.ext (hx1.symm.trans hx2) rfl

/-- Bundled statement of **Theorem 1.1** (`main.tex:199-206`). -/
theorem theorem_1_1 :
    (IsOrthogonalBinary (fun x y : Q ↦ x * y) (parastropheOp .p12) ↔
      ∀ x y z : Q, Quasigroup.ldiv x z * x = Quasigroup.ldiv y z * y → x = y) ∧
    (IsOrthogonalBinary (fun x y : Q ↦ x * y) (parastropheOp .p13) ↔
      ∀ x y z : Q, (z * x) * x = (z * y) * y → x = y) ∧
    (IsOrthogonalBinary (fun x y : Q ↦ x * y) (parastropheOp .p23) ↔
      ∀ x y z : Q, x * (x * z) = y * (y * z) → x = y) ∧
    (IsOrthogonalBinary (fun x y : Q ↦ x * y) (parastropheOp .p123) ↔
      ∀ x y z : Q, x * (z * x) = y * (z * y) → x = y) ∧
    (IsOrthogonalBinary (fun x y : Q ↦ x * y) (parastropheOp .p132) ↔
      ∀ x y z : Q, (x * z) * x = (y * z) * y → x = y) :=
  ⟨orthogonal_p12_iff_finite, orthogonal_p13_iff_finite, orthogonal_p23_iff_finite,
    orthogonal_p123_iff_finite, orthogonal_p132_iff_finite⟩

end FiniteQuasigroupOrthogonality

/-! ### Theorem 1.2: Orthogonality of a $T$-Quasigroup to its Parastrophes -/

section TQuasigroupOrthogonality

variable {Q : Type*} [AddCommGroup Q] (φ ψ : Q ≃+ Q) (c : Q)

private def tqCoordEquiv :
    (TQuasigroup φ ψ c × TQuasigroup φ ψ c) ≃ (Q × Q) :=
  Equiv.prodCongr (TQuasigroup.equiv φ ψ c) (TQuasigroup.equiv φ ψ c)

private theorem tq_bijective_of_conj
    (G : TQuasigroup φ ψ c × TQuasigroup φ ψ c → TQuasigroup φ ψ c × TQuasigroup φ ψ c)
    (post : Q × Q → TQuasigroup φ ψ c × TQuasigroup φ ψ c)
    (F : Q × Q → Q × Q)
    (hpost : Function.Bijective post)
    (hconj : ∀ p, G p = post (F (tqCoordEquiv φ ψ c p))) :
    Function.Bijective G ↔ Function.Bijective F := by
  have heq : G = post ∘ F ∘ (tqCoordEquiv φ ψ c) := funext hconj
  rw [heq, hpost.of_comp_iff', (tqCoordEquiv φ ψ c).bijective.of_comp_iff]

private theorem tq_post_add_bijective (d₁ d₂ : Q) :
    Function.Bijective
      (fun q : Q × Q ↦
        (TQuasigroup.of (φ := φ) (ψ := ψ) (a := c) (q.1 + d₁),
          TQuasigroup.of (φ := φ) (ψ := ψ) (a := c) (q.2 + d₂))) := by
  refine ⟨fun q₁ q₂ h ↦ ?_, fun ⟨u, v⟩ ↦ ⟨(u.val - d₁, v.val - d₂), ?_⟩⟩
  · have h1 := congrArg (fun p ↦ p.1.val) h
    have h2 := congrArg (fun p ↦ p.2.val) h
    exact Prod.ext (add_right_cancel h1) (add_right_cancel h2)
  · ext <;> simp [sub_add_cancel]

private theorem tq_post_aut_bijective (α : Q ≃+ Q) (d₁ d₂ : Q) :
    Function.Bijective
      (fun q : Q × Q ↦
        (TQuasigroup.of (φ := φ) (ψ := ψ) (a := c) (q.1 + d₁),
          TQuasigroup.of (φ := φ) (ψ := ψ) (a := c) (α q.2 + d₂))) := by
  refine ⟨fun q₁ q₂ h ↦ ?_, fun ⟨u, v⟩ ↦ ⟨(u.val - d₁, α.symm (v.val - d₂)), ?_⟩⟩
  · have h1 := congrArg (fun p ↦ p.1.val) h
    have h2 := congrArg (fun p ↦ p.2.val) h
    exact Prod.ext (add_right_cancel h1) (α.injective (add_right_cancel h2))
  · ext <;> simp [sub_add_cancel]

/-- Theorem 1.2 (i): `TQuasigroup φ ψ c` is orthogonal to its `(12)`-parastrophe if and only
if `φ - ψ` and `φ + ψ` are bijective on `Q`. -/
theorem tQuasigroup_orthogonal_p12_iff :
    IsOrthogonalBinary (fun x y : TQuasigroup φ ψ c ↦ x * y) (parastropheOp .p12) ↔
      Function.Bijective (fun x : Q ↦ φ x - ψ x) ∧
        Function.Bijective (fun x : Q ↦ φ x + ψ x) := by
  rw [isOrthogonalBinary_iff_bijective]
  let F : Q × Q → Q × Q := fun p ↦ (φ p.1 + ψ p.2, ψ p.1 + φ p.2)
  rw [tq_bijective_of_conj φ ψ c _ _ F (tq_post_add_bijective φ ψ c c c)
    (fun ⟨x, y⟩ ↦ by
      ext
      · rfl
      · exact tQuasigroup_parastrophe_p12 φ ψ c x y)]
  constructor
  · intro hF
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro x y hxy
      dsimp only at hxy
      have hp : F (x, -x) = F (y, -y) := by
        dsimp only [F]
        simp only [map_neg]
        ext
        · simpa [sub_eq_add_neg] using hxy
        · have hneg : -(φ x - ψ x) = -(φ y - ψ y) := congrArg Neg.neg hxy
          calc ψ x + -φ x = -(φ x - ψ x) := by abel
            _ = -(φ y - ψ y) := hneg
            _ = ψ y + -φ y := by abel
      exact congrArg Prod.fst (hF.1 hp)
    · intro w
      obtain ⟨⟨x, y⟩, hxy⟩ := hF.2 (w, 0)
      refine ⟨x - y, ?_⟩
      dsimp only
      have h1 : φ x + ψ y = w := congrArg Prod.fst hxy
      have h2 : ψ x + φ y = 0 := congrArg Prod.snd hxy
      calc φ (x - y) - ψ (x - y) = (φ x + ψ y) - (ψ x + φ y) := by simp [map_sub]; abel
        _ = w - 0 := by rw [h1, h2]
        _ = w := sub_zero w
    · intro x y hxy
      dsimp only at hxy
      have hp : F (x, x) = F (y, y) := by
        dsimp only [F]
        ext
        · exact hxy
        · rw [add_comm (ψ x), add_comm (ψ y)]
          exact hxy
      exact congrArg Prod.fst (hF.1 hp)
    · intro w
      obtain ⟨⟨x, y⟩, hxy⟩ := hF.2 (w, 0)
      refine ⟨x + y, ?_⟩
      dsimp only
      have h1 : φ x + ψ y = w := congrArg Prod.fst hxy
      have h2 : ψ x + φ y = 0 := congrArg Prod.snd hxy
      calc φ (x + y) + ψ (x + y) = (φ x + ψ y) + (ψ x + φ y) := by simp [map_add]; abel
        _ = w + 0 := by rw [h1, h2]
        _ = w := add_zero w
  · rintro ⟨hsub, hadd⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp
      have h1 : φ x₁ + ψ y₁ = φ x₂ + ψ y₂ := congrArg Prod.fst hp
      have h2 : ψ x₁ + φ y₁ = ψ x₂ + φ y₂ := congrArg Prod.snd hp
      have hsum : x₁ + y₁ = x₂ + y₂ := by
        apply hadd.1
        dsimp only
        calc φ (x₁ + y₁) + ψ (x₁ + y₁) = (φ x₁ + ψ y₁) + (ψ x₁ + φ y₁) := by
              simp [map_add]; abel
          _ = (φ x₂ + ψ y₂) + (ψ x₂ + φ y₂) := by rw [h1, h2]
          _ = φ (x₂ + y₂) + ψ (x₂ + y₂) := by simp [map_add]; abel
      have hy1 : y₁ = (x₂ + y₂) - x₁ := by
        rw [← hsum]
        abel
      have hx : x₁ = x₂ := by
        apply hsub.1
        dsimp only
        have hstep : φ x₁ + ψ ((x₂ + y₂) - x₁) = φ x₂ + ψ y₂ := by
          rw [← hy1]
          exact h1
        simp only [map_sub, map_add] at hstep
        calc φ x₁ - ψ x₁ = (φ x₁ + (ψ x₂ + ψ y₂ - ψ x₁)) - (ψ x₂ + ψ y₂) := by abel
          _ = (φ x₂ + ψ y₂) - (ψ x₂ + ψ y₂) := by rw [hstep]
          _ = φ x₂ - ψ x₂ := by abel
      subst hx
      have hy : y₁ = y₂ := by
        rw [hy1]
        abel
      exact Prod.ext rfl hy
    · rintro ⟨a, b⟩
      let eAdd := Equiv.ofBijective (fun x : Q ↦ φ x + ψ x) hadd
      let eSub := Equiv.ofBijective (fun x : Q ↦ φ x - ψ x) hsub
      let u := eAdd.symm (a + b)
      have hu : φ u + ψ u = a + b := eAdd.apply_symm_apply (a + b)
      let x := eSub.symm (a - ψ u)
      have hx : φ x - ψ x = a - ψ u := eSub.apply_symm_apply (a - ψ u)
      let y := u - x
      refine ⟨(x, y), ?_⟩
      dsimp only [F, y]
      ext
      · simp only [map_sub]
        calc φ x + (ψ u - ψ x) = (φ x - ψ x) + ψ u := by abel
          _ = (a - ψ u) + ψ u := by rw [hx]
          _ = a := sub_add_cancel a (ψ u)
      · simp only [map_sub]
        calc ψ x + (φ u - φ x) = (φ u + ψ u) - ((φ x - ψ x) + ψ u) := by abel
          _ = (a + b) - ((a - ψ u) + ψ u) := by rw [hu, hx]
          _ = b := by abel

/-- Theorem 1.2 (ii): `TQuasigroup φ ψ c` is orthogonal to its `(13)`-parastrophe if and only
if `id + φ` is bijective on `Q`. -/
theorem tQuasigroup_orthogonal_p13_iff :
    IsOrthogonalBinary (fun x y : TQuasigroup φ ψ c ↦ x * y) (parastropheOp .p13) ↔
      Function.Bijective (fun x : Q ↦ x + φ x) := by
  rw [isOrthogonalBinary_iff_bijective]
  let F : Q × Q → Q × Q := fun p ↦ (φ p.1 + ψ p.2, p.1 - ψ p.2)
  rw [tq_bijective_of_conj φ ψ c _ _ F (tq_post_aut_bijective φ ψ c φ.symm c (-φ.symm c))
    (fun ⟨x, y⟩ ↦ by
      ext
      · rfl
      · change (parastropheOp .p13 x y).val = φ.symm (x.val - ψ y.val) + -φ.symm c
        rw [tQuasigroup_parastrophe_p13]
        simp only [map_sub]
        abel)]
  constructor
  · intro hF
    refine ⟨?_, ?_⟩
    · intro x y hxy
      dsimp only at hxy
      have hp : F (x, 0) = F (y, ψ.symm (y - x)) := by
        dsimp only [F]
        simp only [map_zero, add_zero, sub_zero, ψ.apply_symm_apply]
        ext
        · calc φ x = (x + φ x) - x := by abel
            _ = (y + φ y) - x := by rw [hxy]
            _ = φ y + (y - x) := by abel
        · abel
      exact congrArg Prod.fst (hF.1 hp)
    · intro w
      obtain ⟨⟨x, y⟩, hxy⟩ := hF.2 (w, 0)
      refine ⟨x, ?_⟩
      dsimp only
      have h1 : φ x + ψ y = w := congrArg Prod.fst hxy
      have h2 : x - ψ y = 0 := congrArg Prod.snd hxy
      calc x + φ x = (φ x + ψ y) + (x - ψ y) := by abel
        _ = w + 0 := by rw [h1, h2]
        _ = w := add_zero w
  · intro h
    let e := Equiv.ofBijective (fun x : Q ↦ x + φ x) h
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp
      have h1 : φ x₁ + ψ y₁ = φ x₂ + ψ y₂ := congrArg Prod.fst hp
      have h2 : x₁ - ψ y₁ = x₂ - ψ y₂ := congrArg Prod.snd hp
      have hx : x₁ = x₂ := by
        apply e.injective
        change x₁ + φ x₁ = x₂ + φ x₂
        calc x₁ + φ x₁ = (φ x₁ + ψ y₁) + (x₁ - ψ y₁) := by abel
          _ = (φ x₂ + ψ y₂) + (x₂ - ψ y₂) := by rw [h1, h2]
          _ = x₂ + φ x₂ := by abel
      subst hx
      have hy : y₁ = y₂ := ψ.injective (by
        calc ψ y₁ = (φ x₁ + ψ y₁) - φ x₁ := by abel
          _ = (φ x₁ + ψ y₂) - φ x₁ := by rw [h1]
          _ = ψ y₂ := by abel)
      exact Prod.ext rfl hy
    · rintro ⟨a, b⟩
      let x := e.symm (a + b)
      have hx : x + φ x = a + b := e.apply_symm_apply (a + b)
      let y := ψ.symm (x - b)
      refine ⟨(x, y), ?_⟩
      dsimp only [F, y]
      rw [ψ.apply_symm_apply]
      ext
      · calc φ x + (x - b) = (x + φ x) - b := by abel
          _ = (a + b) - b := by rw [hx]
          _ = a := add_sub_cancel_right a b
      · abel

/-- Theorem 1.2 (iii): `TQuasigroup φ ψ c` is orthogonal to its `(23)`-parastrophe if and only
if `id + ψ` is bijective on `Q`. -/
theorem tQuasigroup_orthogonal_p23_iff :
    IsOrthogonalBinary (fun x y : TQuasigroup φ ψ c ↦ x * y) (parastropheOp .p23) ↔
      Function.Bijective (fun x : Q ↦ x + ψ x) := by
  rw [isOrthogonalBinary_iff_bijective]
  let F : Q × Q → Q × Q := fun p ↦ (φ p.1 + ψ p.2, -φ p.1 + p.2)
  rw [tq_bijective_of_conj φ ψ c _ _ F (tq_post_aut_bijective φ ψ c ψ.symm c (-ψ.symm c))
    (fun ⟨x, y⟩ ↦ by
      ext
      · rfl
      · change (parastropheOp .p23 x y).val = ψ.symm (-φ x.val + y.val) + -ψ.symm c
        rw [tQuasigroup_parastrophe_p23]
        simp only [map_add, map_neg]
        abel)]
  constructor
  · intro hF
    refine ⟨?_, ?_⟩
    · intro x y hxy
      dsimp only at hxy
      have hp : F (0, x) = F (φ.symm (y - x), y) := by
        dsimp only [F]
        simp only [map_zero, zero_add, neg_zero, φ.apply_symm_apply]
        ext
        · calc ψ x = (x + ψ x) - x := by abel
            _ = (y + ψ y) - x := by rw [hxy]
            _ = (y - x) + ψ y := by abel
        · abel
      exact congrArg Prod.snd (hF.1 hp)
    · intro w
      obtain ⟨⟨x, y⟩, hxy⟩ := hF.2 (w, 0)
      refine ⟨y, ?_⟩
      dsimp only
      have h1 : φ x + ψ y = w := congrArg Prod.fst hxy
      have h2 : -φ x + y = 0 := congrArg Prod.snd hxy
      calc y + ψ y = (φ x + ψ y) + (-φ x + y) := by abel
        _ = w + 0 := by rw [h1, h2]
        _ = w := add_zero w
  · intro h
    let e := Equiv.ofBijective (fun y : Q ↦ y + ψ y) h
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp
      have h1 : φ x₁ + ψ y₁ = φ x₂ + ψ y₂ := congrArg Prod.fst hp
      have h2 : -φ x₁ + y₁ = -φ x₂ + y₂ := congrArg Prod.snd hp
      have hy : y₁ = y₂ := by
        apply e.injective
        change y₁ + ψ y₁ = y₂ + ψ y₂
        calc y₁ + ψ y₁ = (φ x₁ + ψ y₁) + (-φ x₁ + y₁) := by abel
          _ = (φ x₂ + ψ y₂) + (-φ x₂ + y₂) := by rw [h1, h2]
          _ = y₂ + ψ y₂ := by abel
      subst hy
      have hx : x₁ = x₂ := φ.injective (by
        calc φ x₁ = (φ x₁ + ψ y₁) - ψ y₁ := by abel
          _ = (φ x₂ + ψ y₁) - ψ y₁ := by rw [h1]
          _ = φ x₂ := by abel)
      exact Prod.ext hx rfl
    · rintro ⟨a, b⟩
      let y := e.symm (a + b)
      have hy : y + ψ y = a + b := e.apply_symm_apply (a + b)
      let x := φ.symm (y - b)
      refine ⟨(x, y), ?_⟩
      dsimp only [F, x]
      rw [φ.apply_symm_apply]
      ext
      · calc (y - b) + ψ y = (y + ψ y) - b := by abel
          _ = (a + b) - b := by rw [hy]
          _ = a := add_sub_cancel_right a b
      · abel

/-- Theorem 1.2 (iv): `TQuasigroup φ ψ c` is orthogonal to its `(123)`-parastrophe if and only
if `φ + ψ²` is bijective on `Q`. -/
theorem tQuasigroup_orthogonal_p123_iff :
    IsOrthogonalBinary (fun x y : TQuasigroup φ ψ c ↦ x * y) (parastropheOp .p123) ↔
      Function.Bijective (fun x : Q ↦ φ x + ψ (ψ x)) := by
  rw [isOrthogonalBinary_iff_bijective]
  let F : Q × Q → Q × Q := fun p ↦ (φ p.1 + ψ p.2, -ψ p.1 + p.2)
  rw [tq_bijective_of_conj φ ψ c _ _ F (tq_post_aut_bijective φ ψ c φ.symm c (-φ.symm c))
    (fun ⟨x, y⟩ ↦ by
      ext
      · rfl
      · change (parastropheOp .p123 x y).val = φ.symm (-ψ x.val + y.val) + -φ.symm c
        rw [tQuasigroup_parastrophe_p123]
        simp only [map_add, map_neg]
        abel)]
  constructor
  · intro hF
    refine ⟨?_, ?_⟩
    · intro x y hxy
      dsimp only at hxy
      have hp : F (x, ψ x) = F (y, ψ y) := by
        dsimp only [F]
        ext
        · exact hxy
        · abel
      exact congrArg Prod.fst (hF.1 hp)
    · intro w
      obtain ⟨⟨x, y⟩, hxy⟩ := hF.2 (w, 0)
      refine ⟨x, ?_⟩
      dsimp only
      have h1 : φ x + ψ y = w := congrArg Prod.fst hxy
      have h2 : -ψ x + y = 0 := congrArg Prod.snd hxy
      have hy : y = ψ x := by
        calc y = (-ψ x + y) + ψ x := by abel
          _ = 0 + ψ x := by rw [h2]
          _ = ψ x := zero_add (ψ x)
      rw [← hy]
      exact h1
  · intro h
    let e := Equiv.ofBijective (fun x : Q ↦ φ x + ψ (ψ x)) h
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp
      have h1 : φ x₁ + ψ y₁ = φ x₂ + ψ y₂ := congrArg Prod.fst hp
      have h2 : -ψ x₁ + y₁ = -ψ x₂ + y₂ := congrArg Prod.snd hp
      have hx : x₁ = x₂ := by
        apply e.injective
        change φ x₁ + ψ (ψ x₁) = φ x₂ + ψ (ψ x₂)
        have h2' : ψ (-ψ x₁ + y₁) = ψ (-ψ x₂ + y₂) := congrArg ψ h2
        simp only [map_add, map_neg] at h2'
        calc φ x₁ + ψ (ψ x₁) = (φ x₁ + ψ y₁) - (-ψ (ψ x₁) + ψ y₁) := by abel
          _ = (φ x₂ + ψ y₂) - (-ψ (ψ x₂) + ψ y₂) := by rw [h1, h2']
          _ = φ x₂ + ψ (ψ x₂) := by abel
      subst hx
      have hy : y₁ = y₂ := by
        calc y₁ = (-ψ x₁ + y₁) + ψ x₁ := by abel
          _ = (-ψ x₁ + y₂) + ψ x₁ := by rw [h2]
          _ = y₂ := by abel
      exact Prod.ext rfl hy
    · rintro ⟨a, b⟩
      let x := e.symm (a - ψ b)
      have hx : φ x + ψ (ψ x) = a - ψ b := e.apply_symm_apply (a - ψ b)
      let y := b + ψ x
      refine ⟨(x, y), ?_⟩
      dsimp only [F, y]
      simp only [map_add]
      ext
      · calc φ x + (ψ b + ψ (ψ x)) = (φ x + ψ (ψ x)) + ψ b := by abel
          _ = (a - ψ b) + ψ b := by rw [hx]
          _ = a := sub_add_cancel a (ψ b)
      · abel

/-- Theorem 1.2 (v): `TQuasigroup φ ψ c` is orthogonal to its `(132)`-parastrophe if and only
if `φ² + ψ` is bijective on `Q`. -/
theorem tQuasigroup_orthogonal_p132_iff :
    IsOrthogonalBinary (fun x y : TQuasigroup φ ψ c ↦ x * y) (parastropheOp .p132) ↔
      Function.Bijective (fun x : Q ↦ φ (φ x) + ψ x) := by
  rw [isOrthogonalBinary_iff_bijective]
  let F : Q × Q → Q × Q := fun p ↦ (φ p.1 + ψ p.2, p.1 - φ p.2)
  rw [tq_bijective_of_conj φ ψ c _ _ F (tq_post_aut_bijective φ ψ c ψ.symm c (-ψ.symm c))
    (fun ⟨x, y⟩ ↦ by
      ext
      · rfl
      · change (parastropheOp .p132 x y).val = ψ.symm (x.val - φ y.val) + -ψ.symm c
        rw [tQuasigroup_parastrophe_p132]
        simp only [map_sub]
        abel)]
  constructor
  · intro hF
    refine ⟨?_, ?_⟩
    · intro x y hxy
      dsimp only at hxy
      have hp : F (φ x, x) = F (φ y, y) := by
        dsimp only [F]
        ext
        · exact hxy
        · abel
      exact congrArg Prod.snd (hF.1 hp)
    · intro w
      obtain ⟨⟨x, y⟩, hxy⟩ := hF.2 (w, 0)
      refine ⟨y, ?_⟩
      dsimp only
      have h1 : φ x + ψ y = w := congrArg Prod.fst hxy
      have h2 : x - φ y = 0 := congrArg Prod.snd hxy
      have hx : x = φ y := sub_eq_zero.mp h2
      rw [← hx]
      exact h1
  · intro h
    let e := Equiv.ofBijective (fun y : Q ↦ φ (φ y) + ψ y) h
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp
      have h1 : φ x₁ + ψ y₁ = φ x₂ + ψ y₂ := congrArg Prod.fst hp
      have h2 : x₁ - φ y₁ = x₂ - φ y₂ := congrArg Prod.snd hp
      have hy : y₁ = y₂ := by
        apply e.injective
        change φ (φ y₁) + ψ y₁ = φ (φ y₂) + ψ y₂
        have h2' : φ (x₁ - φ y₁) = φ (x₂ - φ y₂) := congrArg φ h2
        simp only [map_sub] at h2'
        calc φ (φ y₁) + ψ y₁ = (φ x₁ + ψ y₁) - (φ x₁ - φ (φ y₁)) := by abel
          _ = (φ x₂ + ψ y₂) - (φ x₂ - φ (φ y₂)) := by rw [h1, h2']
          _ = φ (φ y₂) + ψ y₂ := by abel
      subst hy
      have hx : x₁ = x₂ := by
        calc x₁ = (x₁ - φ y₁) + φ y₁ := by abel
          _ = (x₂ - φ y₁) + φ y₁ := by rw [h2]
          _ = x₂ := by abel
      exact Prod.ext hx rfl
    · rintro ⟨a, b⟩
      let y := e.symm (a - φ b)
      have hy : φ (φ y) + ψ y = a - φ b := e.apply_symm_apply (a - φ b)
      let x := b + φ y
      refine ⟨(x, y), ?_⟩
      dsimp only [F, x]
      simp only [map_add]
      ext
      · calc (φ b + φ (φ y)) + ψ y = φ b + (φ (φ y) + ψ y) := by abel
          _ = φ b + (a - φ b) := by rw [hy]
          _ = a := by abel
      · abel

/-- Bundled statement of **Theorem 1.2** (`main.tex:221-228`). -/
theorem theorem_1_2 :
    (IsOrthogonalBinary (fun x y : TQuasigroup φ ψ c ↦ x * y) (parastropheOp .p12) ↔
      Function.Bijective (fun x : Q ↦ φ x - ψ x) ∧
        Function.Bijective (fun x : Q ↦ φ x + ψ x)) ∧
    (IsOrthogonalBinary (fun x y : TQuasigroup φ ψ c ↦ x * y) (parastropheOp .p13) ↔
      Function.Bijective (fun x : Q ↦ x + φ x)) ∧
    (IsOrthogonalBinary (fun x y : TQuasigroup φ ψ c ↦ x * y) (parastropheOp .p23) ↔
      Function.Bijective (fun x : Q ↦ x + ψ x)) ∧
    (IsOrthogonalBinary (fun x y : TQuasigroup φ ψ c ↦ x * y) (parastropheOp .p123) ↔
      Function.Bijective (fun x : Q ↦ φ x + ψ (ψ x))) ∧
    (IsOrthogonalBinary (fun x y : TQuasigroup φ ψ c ↦ x * y) (parastropheOp .p132) ↔
      Function.Bijective (fun x : Q ↦ φ (φ x) + ψ x)) :=
  ⟨tQuasigroup_orthogonal_p12_iff φ ψ c, tQuasigroup_orthogonal_p13_iff φ ψ c,
    tQuasigroup_orthogonal_p23_iff φ ψ c, tQuasigroup_orthogonal_p123_iff φ ψ c,
    tQuasigroup_orthogonal_p132_iff φ ψ c⟩

end TQuasigroupOrthogonality

/-! ### Corollary 1.1: Orthogonal $T$-Quasigroups over $\mathbb{Z}_p$ -/

section ZModPrime

/-- Left multiplication by a nonzero element `k : ZMod p` (`p` prime) as an additive
automorphism of `ZMod p`. -/
def zmodMulAddEquiv {p : ℕ} [Fact (Nat.Prime p)] (k : ZMod p) (hk : k ≠ 0) :
    ZMod p ≃+ ZMod p where
  toFun x := k * x
  invFun x := k⁻¹ * x
  left_inv x := by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  map_add' x y := mul_add k x y

@[simp]
theorem zmodMulAddEquiv_apply {p : ℕ} [Fact (Nat.Prime p)] (k : ZMod p) (hk : k ≠ 0)
    (x : ZMod p) :
    zmodMulAddEquiv k hk x = k * x :=
  rfl

@[simp]
theorem zmodMulAddEquiv_symm_apply {p : ℕ} [Fact (Nat.Prime p)] (k : ZMod p) (hk : k ≠ 0)
    (x : ZMod p) :
    (zmodMulAddEquiv k hk).symm x = k⁻¹ * x :=
  rfl

/-- The $T$-quasigroup `(Z_p, ∘)` defined by `x ∘ y = k * x + m * y + c` over a prime-order
cyclic group `ZMod p` with `k, m ≠ 0`. -/
abbrev zmodPrimeTQuasigroup {p : ℕ} [Fact (Nat.Prime p)] (k : ZMod p) (hk : k ≠ 0)
    (m : ZMod p) (hm : m ≠ 0) (c : ZMod p) : Type :=
  TQuasigroup (zmodMulAddEquiv k hk) (zmodMulAddEquiv m hm) c

private theorem zmod_mul_left_bijective {p : ℕ} [Fact (Nat.Prime p)] {a : ZMod p} (ha : a ≠ 0) :
    Function.Bijective (fun x : ZMod p ↦ a * x) :=
  (zmodMulAddEquiv a ha).bijective

/-- **Corollary 1.1** (`main.tex:229-232`): for a prime `p` and `k, m, c : ZMod p`, if
`k, m, k + m, k - m, k + 1, m + 1, k^2 + m, k + m^2` are all nonzero in `ZMod p`, then the
$T$-quasigroup `x ∘ y = k * x + m * y + c` is orthogonal to each of its five proper
parastrophes `(12)`, `(13)`, `(23)`, `(123)`, and `(132)`. -/
theorem corollary_1_1 {p : ℕ} [Fact (Nat.Prime p)] (k : ZMod p) (hk : k ≠ 0)
    (m : ZMod p) (hm : m ≠ 0) (c : ZMod p)
    (hkm_add : k + m ≠ 0) (hkm_sub : k - m ≠ 0)
    (hk1 : k + 1 ≠ 0) (hm1 : m + 1 ≠ 0)
    (hk2m : k ^ 2 + m ≠ 0) (hkm2 : k + m ^ 2 ≠ 0) :
    let _ := zmodPrimeTQuasigroup k hk m hm c
    IsOrthogonalBinary (fun x y : zmodPrimeTQuasigroup k hk m hm c ↦ x * y)
      (parastropheOp .p12) ∧
    IsOrthogonalBinary (fun x y : zmodPrimeTQuasigroup k hk m hm c ↦ x * y)
      (parastropheOp .p13) ∧
    IsOrthogonalBinary (fun x y : zmodPrimeTQuasigroup k hk m hm c ↦ x * y)
      (parastropheOp .p23) ∧
    IsOrthogonalBinary (fun x y : zmodPrimeTQuasigroup k hk m hm c ↦ x * y)
      (parastropheOp .p123) ∧
    IsOrthogonalBinary (fun x y : zmodPrimeTQuasigroup k hk m hm c ↦ x * y)
      (parastropheOp .p132) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [tQuasigroup_orthogonal_p12_iff]
    refine ⟨?_, ?_⟩
    · convert zmod_mul_left_bijective hkm_sub using 1
      ext x; simp [sub_mul]
    · convert zmod_mul_left_bijective hkm_add using 1
      ext x; simp [add_mul]
  · rw [tQuasigroup_orthogonal_p13_iff]
    have h1k : 1 + k ≠ 0 := by rwa [add_comm]
    convert zmod_mul_left_bijective h1k using 1
    ext x; simp [add_mul]
  · rw [tQuasigroup_orthogonal_p23_iff]
    have h1m : 1 + m ≠ 0 := by rwa [add_comm]
    convert zmod_mul_left_bijective h1m using 1
    ext x; simp [add_mul]
  · rw [tQuasigroup_orthogonal_p123_iff]
    convert zmod_mul_left_bijective hkm2 using 1
    ext x; simp [add_mul, sq, mul_assoc]
  · rw [tQuasigroup_orthogonal_p132_iff]
    convert zmod_mul_left_bijective hk2m using 1
    ext x; simp [add_mul, sq, mul_assoc]

end ZModPrime

end Papers.arxiv_2407_14858
