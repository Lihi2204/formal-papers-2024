module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bouzid Mosbahi, Ahmed Zahari, "An
   Algorithmic Approach to Inner Derivations of Low-Dimensional Zinbiel Algebras",
   arXiv:2412.20599, https://arxiv.org/abs/2412.20599. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20599.Nilpotency
public import Mathlib.Basic.Complex.Basic

/-!
# Explicit Low-Dimensional Complex Zinbiel Algebras

This module constructs all explicit complex Zinbiel algebras appearing in Section 4 of Mosbahi
and Zahari, *An Algorithmic Approach to Inner Derivations of Low-Dimensional Zinbiel Algebras*
(`arXiv:2412.20599`), on the canonical coordinate spaces `Fin n → ℂ`:

- Dimension 2 (Theorem 4.1, `main.tex:569-571`): `A2_0` (abelian) and `A2_1`.
- Dimension 3 (Theorem 4.3, `main.tex:665-674`): `A3_1`, `A3_2`, `A3_3`, `A3_4`, `A3_5`,
  `A3_6 lam`, and `A3_7`.
- Dimension 4 (Theorem 4.5, `main.tex:794-812`): `A4_0` (abelian), `A4_1` through `A4_16`,
  and the decomposable non-abelian algebra `A4_directSum` ($A_2^1 \oplus A_2^1$).
- Dimension 5: `cexAnnR5D`, a 5-dimensional complex Zinbiel algebra whose right annihilator is
  not closed under left multiplication (counterexample to Lemma 3.3).

Every model is verified to satisfy the Zinbiel identity, and 2-step nilpotency is proved for
all 2-step nilpotent classes.
-/

public section

namespace Papers.arxiv_2412_20599

/-- Helper constructor for a `ZinbielAlgebra ℂ (Fin n → ℂ)` from an explicit bilinear coordinate
formula. -/
def mkZinbielFin {n : ℕ}
    (f : (Fin n → ℂ) → (Fin n → ℂ) → (Fin n → ℂ))
    (hadd₁ : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hsmul₁ : ∀ (c : ℂ) x y, f (c • x) y = c • f x y)
    (hadd₂ : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ + f x y₂)
    (hsmul₂ : ∀ (c : ℂ) x y, f x (c • y) = c • f x y)
    (hzinb : ∀ x y z, f (f x y) z = f x (f y z + f z y)) :
    ZinbielAlgebra ℂ (Fin n → ℂ) :=
  ZinbielAlgebra.ofIsZinbielOp
    (LinearMap.mk₂ ℂ f hadd₁ hsmul₁ hadd₂ hsmul₂)
    hzinb

@[simp] theorem mkZinbielFin_prec_apply {n : ℕ}
    (f : (Fin n → ℂ) → (Fin n → ℂ) → (Fin n → ℂ))
    (hadd₁ : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y + f x₂ y)
    (hsmul₁ : ∀ (c : ℂ) x y, f (c • x) y = c • f x y)
    (hadd₂ : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ + f x y₂)
    (hsmul₂ : ∀ (c : ℂ) x y, f x (c • y) = c • f x y)
    (hzinb : ∀ x y z, f (f x y) z = f x (f y z + f z y))
    (x y : Fin n → ℂ) :
    (mkZinbielFin f hadd₁ hsmul₁ hadd₂ hsmul₂ hzinb).prec x y = f x y := by rfl

section Dim2

/-- The 2-dimensional abelian (zero-product) complex Zinbiel algebra $A_2^0$. -/
def A2_0 : ZinbielAlgebra ℂ (Fin 2 → ℂ) := 0

@[simp] theorem A2_0_prec (x y : Fin 2 → ℂ) : A2_0.prec x y = 0 := by rfl

theorem A2_0_prec_eq_zero : A2_0.prec = 0 := by
  ext x y
  rfl

/-- The 2-dimensional non-abelian complex Zinbiel algebra $A_2^1$: $e_1 \circ e_1 = e_2$
(Theorem 4.1, `main.tex:570`). -/
def A2_1 : ZinbielAlgebra ℂ (Fin 2 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, x 0 * y 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun c x y ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun c x y ↦ by ext i; fin_cases i <;> simp [mul_left_comm])
    (fun x y z ↦ by ext i; fin_cases i <;> simp)

@[simp] theorem A2_1_prec (x y : Fin 2 → ℂ) : A2_1.prec x y = ![0, x 0 * y 0] := by rfl

theorem isTwoStepNilpotent_A2_0 : IsTwoStepNilpotent A2_0 :=
  isTwoStepNilpotent_iff.2 ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem isTwoStepNilpotent_A2_1 : IsTwoStepNilpotent A2_1 :=
  isTwoStepNilpotent_iff.2
    ⟨fun x y z ↦ by ext i; fin_cases i <;> simp,
     fun x y z ↦ by ext i; fin_cases i <;> simp⟩

end Dim2

section Dim3

/-- $A_3^1$: 3-dimensional abelian complex Zinbiel algebra $e_i \circ e_j = 0$
(Theorem 4.3, `main.tex:667`). -/
def A3_1 : ZinbielAlgebra ℂ (Fin 3 → ℂ) := 0

@[simp] theorem A3_1_prec (x y : Fin 3 → ℂ) : A3_1.prec x y = 0 := by rfl

theorem A3_1_prec_eq_zero : A3_1.prec = 0 := by
  ext x y
  rfl

/-- $A_3^2$: $e_1 \circ e_1 = e_3$ (Theorem 4.3, `main.tex:668`). -/
def A3_2 : ZinbielAlgebra ℂ (Fin 3 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, x 0 * y 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp [add_mul])
    (fun c x y ↦ by ext i; fin_cases i <;> simp [mul_assoc])
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp [mul_add])
    (fun c x y ↦ by ext i; fin_cases i <;> simp [mul_left_comm])
    (fun x y z ↦ by ext i; fin_cases i <;> simp)

@[simp] theorem A3_2_prec (x y : Fin 3 → ℂ) : A3_2.prec x y = ![0, 0, x 0 * y 0] := by rfl

/-- $A_3^3$: $e_1 \circ e_1 = e_3,\ e_2 \circ e_2 = e_3$ (Theorem 4.3, `main.tex:669`). -/
def A3_3 : ZinbielAlgebra ℂ (Fin 3 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, x 0 * y 0 + x 1 * y 1])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> simp)

@[simp] theorem A3_3_prec (x y : Fin 3 → ℂ) :
    A3_3.prec x y = ![0, 0, x 0 * y 0 + x 1 * y 1] := by rfl

/-- $A_3^4$: $e_1 \circ e_2 = \frac{1}{2} e_3,\ e_2 \circ e_1 = -\frac{1}{2} e_3$
(Theorem 4.3, `main.tex:670`). -/
noncomputable def A3_4 : ZinbielAlgebra ℂ (Fin 3 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, (1 / 2 : ℂ) * x 0 * y 1 - (1 / 2 : ℂ) * x 1 * y 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> simp)

@[simp] theorem A3_4_prec (x y : Fin 3 → ℂ) :
    A3_4.prec x y = ![0, 0, (1 / 2 : ℂ) * x 0 * y 1 - (1 / 2 : ℂ) * x 1 * y 0] := by rfl

/-- $A_3^5$: $e_2 \circ e_1 = e_3$ (Theorem 4.3, `main.tex:671`). -/
def A3_5 : ZinbielAlgebra ℂ (Fin 3 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, x 1 * y 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> simp)

@[simp] theorem A3_5_prec (x y : Fin 3 → ℂ) : A3_5.prec x y = ![0, 0, x 1 * y 0] := by rfl

/-- $A_3^6(\lambda)$: $e_1 \circ e_1 = e_3,\ e_1 \circ e_2 = e_3,\ e_2 \circ e_2 = \lambda e_3$
(Theorem 4.3, `main.tex:672`). -/
def A3_6 (lam : ℂ) : ZinbielAlgebra ℂ (Fin 3 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, x 0 * y 0 + x 0 * y 1 + lam * x 1 * y 1])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> simp)

@[simp] theorem A3_6_prec (lam : ℂ) (x y : Fin 3 → ℂ) :
    (A3_6 lam).prec x y = ![0, 0, x 0 * y 0 + x 0 * y 1 + lam * x 1 * y 1] := by rfl

/-- $A_3^7$: $e_1 \circ e_1 = e_2,\ e_1 \circ e_2 = \frac{1}{2} e_3,\ e_2 \circ e_1 = e_3$
(Theorem 4.3, `main.tex:673`). -/
noncomputable def A3_7 : ZinbielAlgebra ℂ (Fin 3 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, x 0 * y 0, (1 / 2 : ℂ) * x 0 * y 1 + x 1 * y 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> dsimp <;> ring)

@[simp] theorem A3_7_prec (x y : Fin 3 → ℂ) :
    A3_7.prec x y = ![0, x 0 * y 0, (1 / 2 : ℂ) * x 0 * y 1 + x 1 * y 0] := by rfl

theorem isTwoStepNilpotent_A3_1 : IsTwoStepNilpotent A3_1 :=
  isTwoStepNilpotent_iff.2 ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem isTwoStepNilpotent_A3_2 : IsTwoStepNilpotent A3_2 :=
  isTwoStepNilpotent_iff.2
    ⟨fun x y z ↦ by ext i; fin_cases i <;> simp,
     fun x y z ↦ by ext i; fin_cases i <;> simp⟩

theorem isTwoStepNilpotent_A3_3 : IsTwoStepNilpotent A3_3 :=
  isTwoStepNilpotent_iff.2
    ⟨fun x y z ↦ by ext i; fin_cases i <;> simp,
     fun x y z ↦ by ext i; fin_cases i <;> simp⟩

theorem isTwoStepNilpotent_A3_4 : IsTwoStepNilpotent A3_4 :=
  isTwoStepNilpotent_iff.2
    ⟨fun x y z ↦ by ext i; fin_cases i <;> simp,
     fun x y z ↦ by ext i; fin_cases i <;> simp⟩

theorem isTwoStepNilpotent_A3_5 : IsTwoStepNilpotent A3_5 :=
  isTwoStepNilpotent_iff.2
    ⟨fun x y z ↦ by ext i; fin_cases i <;> simp,
     fun x y z ↦ by ext i; fin_cases i <;> simp⟩

theorem isTwoStepNilpotent_A3_6 (lam : ℂ) : IsTwoStepNilpotent (A3_6 lam) :=
  isTwoStepNilpotent_iff.2
    ⟨fun x y z ↦ by ext i; fin_cases i <;> simp,
     fun x y z ↦ by ext i; fin_cases i <;> simp⟩

end Dim3

section Dim4

/-- $A_4^0$: 4-dimensional abelian (zero-product) complex Zinbiel algebra. -/
def A4_0 : ZinbielAlgebra ℂ (Fin 4 → ℂ) := 0

@[simp] theorem A4_0_prec (x y : Fin 4 → ℂ) : A4_0.prec x y = 0 := by rfl

theorem A4_0_prec_eq_zero : A4_0.prec = 0 := by
  ext x y
  rfl

/-- $A_4^1$: $e_1 \circ e_1 = e_2,\ e_1 \circ e_2 = e_3,\ e_2 \circ e_1 = 2 e_3,\
e_1 \circ e_3 = e_4,\ e_2 \circ e_2 = 3 e_4,\ e_3 \circ e_1 = 3 e_4$
(Theorem 4.5, `main.tex:796`). -/
def A4_1 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, x 0 * y 0, x 0 * y 1 + 2 * x 1 * y 0,
      x 0 * y 2 + 3 * x 1 * y 1 + 3 * x 2 * y 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> dsimp <;> ring)

@[simp] theorem A4_1_prec (x y : Fin 4 → ℂ) :
    A4_1.prec x y = ![0, x 0 * y 0, x 0 * y 1 + 2 * x 1 * y 0,
      x 0 * y 2 + 3 * x 1 * y 1 + 3 * x 2 * y 0] := by rfl

/-- $A_4^2$: $e_1 \circ e_1 = e_3,\ e_1 \circ e_2 = e_4,\ e_1 \circ e_3 = e_4,\
e_3 \circ e_1 = 2 e_4$ (Theorem 4.5, `main.tex:797`). -/
def A4_2 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, x 0 * y 0, x 0 * y 1 + x 0 * y 2 + 2 * x 2 * y 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> dsimp <;> ring)

@[simp] theorem A4_2_prec (x y : Fin 4 → ℂ) :
    A4_2.prec x y = ![0, 0, x 0 * y 0, x 0 * y 1 + x 0 * y 2 + 2 * x 2 * y 0] := by rfl

/-- $A_4^3$: $e_1 \circ e_1 = e_3,\ e_1 \circ e_3 = e_4,\ e_2 \circ e_2 = e_4,\
e_3 \circ e_1 = 2 e_4$ (Theorem 4.5, `main.tex:798`). -/
def A4_3 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, x 0 * y 0, x 0 * y 2 + x 1 * y 1 + 2 * x 2 * y 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> dsimp <;> ring)

@[simp] theorem A4_3_prec (x y : Fin 4 → ℂ) :
    A4_3.prec x y = ![0, 0, x 0 * y 0, x 0 * y 2 + x 1 * y 1 + 2 * x 2 * y 0] := by rfl

/-- $A_4^4$: $e_1 \circ e_2 = e_3,\ e_1 \circ e_3 = e_4,\ e_2 \circ e_1 = -e_3$
(Theorem 4.5, `main.tex:799`). -/
def A4_4 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> dsimp <;> ring)

@[simp] theorem A4_4_prec (x y : Fin 4 → ℂ) :
    A4_4.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2] := by rfl

/-- $A_4^5$: $e_1 \circ e_2 = e_3,\ e_1 \circ e_3 = e_4,\ e_2 \circ e_1 = -e_3,\
e_2 \circ e_2 = e_4$ (Theorem 4.5, `main.tex:800`). -/
def A4_5 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2 + x 1 * y 1])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> dsimp <;> ring)

@[simp] theorem A4_5_prec (x y : Fin 4 → ℂ) :
    A4_5.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0, x 0 * y 2 + x 1 * y 1] := by rfl

/-- $A_4^6$: $e_1 \circ e_1 = e_4,\ e_1 \circ e_2 = e_3,\ e_2 \circ e_1 = -e_3,\
e_2 \circ e_2 = -2 e_3 + e_4$ (Theorem 4.5, `main.tex:801`). -/
def A4_6 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, x 0 * y 1 - x 1 * y 0 - 2 * x 1 * y 1, x 0 * y 0 + x 1 * y 1])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> simp)

@[simp] theorem A4_6_prec (x y : Fin 4 → ℂ) :
    A4_6.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 0 - 2 * x 1 * y 1, x 0 * y 0 + x 1 * y 1] := by
  rfl

/-- $A_4^7$: $e_1 \circ e_2 = e_3,\ e_2 \circ e_1 = e_4,\ e_2 \circ e_2 = -e_3$
(Theorem 4.5, `main.tex:802`). -/
def A4_7 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, x 0 * y 1 - x 1 * y 1, x 1 * y 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> simp)

@[simp] theorem A4_7_prec (x y : Fin 4 → ℂ) :
    A4_7.prec x y = ![0, 0, x 0 * y 1 - x 1 * y 1, x 1 * y 0] := by rfl

/-- $A_4^8(\alpha)$: $e_1 \circ e_1 = e_3,\ e_1 \circ e_2 = e_4,\ e_2 \circ e_1 = -\alpha e_3,\
e_2 \circ e_2 = -e_4$ (Theorem 4.5, `main.tex:803`). -/
def A4_8 (α : ℂ) : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, x 0 * y 0 - α * x 1 * y 0, x 0 * y 1 - x 1 * y 1])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> simp)

@[simp] theorem A4_8_prec (α : ℂ) (x y : Fin 4 → ℂ) :
    (A4_8 α).prec x y = ![0, 0, x 0 * y 0 - α * x 1 * y 0, x 0 * y 1 - x 1 * y 1] := by rfl

/-- $A_4^9(\alpha)$: $e_1 \circ e_1 = e_4,\ e_1 \circ e_2 = \alpha e_4,\
e_2 \circ e_1 = -\alpha e_4,\ e_2 \circ e_2 = e_4,\ e_3 \circ e_3 = e_4$
(Theorem 4.5, `main.tex:804`). -/
def A4_9 (α : ℂ) : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, 0,
      x 0 * y 0 + α * x 0 * y 1 - α * x 1 * y 0 + x 1 * y 1 + x 2 * y 2])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> simp)

@[simp] theorem A4_9_prec (α : ℂ) (x y : Fin 4 → ℂ) :
    (A4_9 α).prec x y = ![0, 0, 0,
      x 0 * y 0 + α * x 0 * y 1 - α * x 1 * y 0 + x 1 * y 1 + x 2 * y 2] := by rfl

/-- $A_4^{10}$: $e_1 \circ e_1 = e_4,\ e_1 \circ e_3 = e_4,\ e_2 \circ e_1 = -e_4,\
e_2 \circ e_2 = e_4,\ e_3 \circ e_1 = e_4$ (Theorem 4.5, `main.tex:805`). -/
def A4_10 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, 0,
      x 0 * y 0 + x 0 * y 2 - x 1 * y 0 + x 1 * y 1 + x 2 * y 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> simp)

@[simp] theorem A4_10_prec (x y : Fin 4 → ℂ) :
    A4_10.prec x y = ![0, 0, 0,
      x 0 * y 0 + x 0 * y 2 - x 1 * y 0 + x 1 * y 1 + x 2 * y 0] := by rfl

/-- $A_4^{11}$: $e_1 \circ e_1 = e_4,\ e_1 \circ e_2 = e_4,\ e_2 \circ e_1 = -e_4,\
e_3 \circ e_3 = e_4$ (Theorem 4.5, `main.tex:806`). -/
def A4_11 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, 0, x 0 * y 0 + x 0 * y 1 - x 1 * y 0 + x 2 * y 2])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> simp)

@[simp] theorem A4_11_prec (x y : Fin 4 → ℂ) :
    A4_11.prec x y = ![0, 0, 0, x 0 * y 0 + x 0 * y 1 - x 1 * y 0 + x 2 * y 2] := by rfl

/-- $A_4^{12}$: $e_1 \circ e_2 = e_3,\ e_2 \circ e_1 = e_4$ (Theorem 4.5, `main.tex:807`). -/
def A4_12 : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, x 0 * y 1, x 1 * y 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> simp)

@[simp] theorem A4_12_prec (x y : Fin 4 → ℂ) :
    A4_12.prec x y = ![0, 0, x 0 * y 1, x 1 * y 0] := by rfl

/-- Compiled definition of $A_4^{13}$ (`main.tex:808`), verbatim identical to $A_4^{12}$. -/
def A4_13 : ZinbielAlgebra ℂ (Fin 4 → ℂ) := A4_12

theorem A4_13_def : A4_13 = A4_12 := by rfl

/-- Compiled definition of $A_4^{14}$ (`main.tex:809`), verbatim identical to $A_4^{12}$. -/
def A4_14 : ZinbielAlgebra ℂ (Fin 4 → ℂ) := A4_12

theorem A4_14_def : A4_14 = A4_12 := by rfl

/-- Compiled definition of $A_4^{15}$ (`main.tex:810`), verbatim identical to $A_4^{12}$. -/
def A4_15 : ZinbielAlgebra ℂ (Fin 4 → ℂ) := A4_12

theorem A4_15_def : A4_15 = A4_12 := by rfl

/-- Compiled definition of $A_4^{16}$ (`main.tex:811`), verbatim identical to $A_4^{12}$. -/
def A4_16 : ZinbielAlgebra ℂ (Fin 4 → ℂ) := A4_12

theorem A4_16_def : A4_16 = A4_12 := by rfl

/-- The direct sum $A_2^1 \oplus A_2^1$: $e_1 \circ e_1 = e_2,\ e_3 \circ e_3 = e_4$, a
non-abelian 4-dimensional complex Zinbiel algebra omitted from Theorem 4.5. -/
def A4_directSum : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, x 0 * y 0, 0, x 2 * y 2])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> simp)

@[simp] theorem A4_directSum_prec (x y : Fin 4 → ℂ) :
    A4_directSum.prec x y = ![0, x 0 * y 0, 0, x 2 * y 2] := by rfl

theorem isTwoStepNilpotent_A4_6 : IsTwoStepNilpotent A4_6 :=
  isTwoStepNilpotent_iff.2
    ⟨fun x y z ↦ by ext i; fin_cases i <;> simp,
     fun x y z ↦ by ext i; fin_cases i <;> simp⟩

theorem isTwoStepNilpotent_A4_7 : IsTwoStepNilpotent A4_7 :=
  isTwoStepNilpotent_iff.2
    ⟨fun x y z ↦ by ext i; fin_cases i <;> simp,
     fun x y z ↦ by ext i; fin_cases i <;> simp⟩

theorem isTwoStepNilpotent_A4_8 (α : ℂ) : IsTwoStepNilpotent (A4_8 α) :=
  isTwoStepNilpotent_iff.2
    ⟨fun x y z ↦ by ext i; fin_cases i <;> simp,
     fun x y z ↦ by ext i; fin_cases i <;> simp⟩

theorem isTwoStepNilpotent_A4_9 (α : ℂ) : IsTwoStepNilpotent (A4_9 α) :=
  isTwoStepNilpotent_iff.2
    ⟨fun x y z ↦ by ext i; fin_cases i <;> simp,
     fun x y z ↦ by ext i; fin_cases i <;> simp⟩

theorem isTwoStepNilpotent_A4_10 : IsTwoStepNilpotent A4_10 :=
  isTwoStepNilpotent_iff.2
    ⟨fun x y z ↦ by ext i; fin_cases i <;> simp,
     fun x y z ↦ by ext i; fin_cases i <;> simp⟩

theorem isTwoStepNilpotent_A4_11 : IsTwoStepNilpotent A4_11 :=
  isTwoStepNilpotent_iff.2
    ⟨fun x y z ↦ by ext i; fin_cases i <;> simp,
     fun x y z ↦ by ext i; fin_cases i <;> simp⟩

theorem isTwoStepNilpotent_A4_12 : IsTwoStepNilpotent A4_12 :=
  isTwoStepNilpotent_iff.2
    ⟨fun x y z ↦ by ext i; fin_cases i <;> simp,
     fun x y z ↦ by ext i; fin_cases i <;> simp⟩

end Dim4

section Dim5

/-- A 5-dimensional complex Zinbiel algebra with nonzero basis products
$e_1 \circ e_1 = e_5,\ e_1 \circ e_2 = e_3,\ e_1 \circ e_3 = e_4,\ e_3 \circ e_1 = e_4,\
e_5 \circ e_2 = e_4$, showing that $\mathrm{Ann}_R$ need not be closed under left
multiplication (counterexample to Lemma 3.3). -/
def cexAnnR5D : ZinbielAlgebra ℂ (Fin 5 → ℂ) :=
  mkZinbielFin
    (fun x y ↦ ![0, 0, x 0 * y 1, x 0 * y 2 + x 2 * y 0 + x 4 * y 1, x 0 * y 0])
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y z ↦ by ext i; fin_cases i <;> dsimp <;> ring)

@[simp] theorem cexAnnR5D_prec (x y : Fin 5 → ℂ) :
    cexAnnR5D.prec x y = ![0, 0, x 0 * y 1, x 0 * y 2 + x 2 * y 0 + x 4 * y 1, x 0 * y 0] := by
  rfl

end Dim5

end Papers.arxiv_2412_20599
