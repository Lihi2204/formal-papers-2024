module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Foulis-Holland
   theorem for implicative-orthomodular lattices", arXiv:2403.16762v1,
   https://arxiv.org/abs/2403.16762. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2403.16762/README.md.
-/

public import PaperLib.Logic.QuantumAlgebra.QuantumMVAlgebra
public import Papers.arxiv_2403_16762.IOML

/-!
# Implicative-Orthomodular Lattice Theory and Characterizations

This module formalizes the remaining Section 3 theory of
`main.tex` (`arXiv:2403.16762v1`) under standard Lean axioms:
identities for `ImplicativeOrthomodularLattice` (Propositions 3.7–3.8 and Lemma 3.9),
characterizations via `(QW1)`, `(QW2)`, `(QW)`, and $\le_L$ (Theorems 3.10 and 3.13,
Corollaries 3.11 and 3.14, Proposition 3.12), and canonical concrete instances (`Bool` and
`ClosedSubmodule 𝕜 E`).

## Main declarations

- `ImplicativeOrthomodularLattice.cap_bCompl_imp`, `cup_bCompl_imp`, `leQ_imp`, `leQ_bCompl_imp`,
  `cap_cup_left`, `cup_cap_left`, `cup_eq_left_of_leQ`, `bCompl_leQ_bCompl`,
  `imp_leQ_imp_of_leQ_left`, `imp_leQ_imp_of_leQ_right`, `cap_leQ_cap_right`, `cup_leQ_cup_right`,
  `cap_leQ_right`, `right_leQ_cup`, `imp_imp_cap`, `leQ_trans`, `leQPartialOrder`,
  `imp_cap_right`, `cup_imp_bCompl_imp`, `cap_imp_cap_self`: Propositions 3.7 and 3.8.
- `InvolutiveBEAlgebra.eq_of_leQ_of_le_swap`: repaired Proposition 3.8(6) ($x \le_Q y$ and
  $y \le x$ imply $x = y$).
- `ImplicativeOrthomodularLattice.odot_leQ_odot_right_of_leQ`, `bCompl_imp_leQ_of_leQ`,
  `bCompl_imp_leQ_bCompl_imp`, `imp_bCompl_imp_bCompl_leQ`, `bCompl_imp_odot_leQ_bCompl_imp`:
  Lemma 3.9.
- `ImplicativeOrthomodularLattice.leQ_of_leL`, `leQ_iff_leL`,
  `ImplicativeInvolutiveBEAlgebra.ioml_tfae_leL`: Theorem 3.13 and Corollary 3.14.
- `ImplicativeOrthomodularLattice.toQuantumWajsbergAlgebra`, `cap_le_comm`, `cup_le_comm`,
  `ImplicativeInvolutiveBEAlgebra.ioml_tfae_qw`: Theorem 3.10, Corollary 3.11, and Prop. 3.12.
- `Bool.instImplicativeBEAlgebra`, `Bool.instImplicativeInvolutiveBEAlgebra`,
  `Bool.instImplicativeOrthomodularLattice`, `ClosedSubmodule.toImplicativeOrthomodularLattice`:
  canonical finite Boolean and infinite Hilbert-space instances.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.16762v1`), Section 3
(`On implicative-orthomodular lattices`, L298–407):

- `\label{ioml-40}` (Proposition 3.7): `cap_cup_left`, `cup_cap_left`, `cup_eq_left_of_leQ`,
  `bCompl_leQ_bCompl`, `imp_leQ_imp_of_leQ_left`, `imp_leQ_imp_of_leQ_right`, `cap_leQ_cap_right`,
  `cup_leQ_cup_right`.
- `\label{ioml-50}` (Proposition 3.8): `imp_cap_right`, `cup_imp_bCompl_imp`, `cap_imp_cap_self`,
  `imp_imp_cap`, `leQ_trans`, `leQPartialOrder`, `InvolutiveBEAlgebra.eq_of_leQ_of_le_swap`,
  `cap_leQ_right`, `right_leQ_cup`.
- `\label{ioml-60-10}` (Lemma 3.9): `odot_leQ_odot_right_of_leQ`, `bCompl_imp_leQ_of_leQ`,
  `bCompl_imp_leQ_bCompl_imp`, `imp_bCompl_imp_bCompl_leQ`, `bCompl_imp_odot_leQ_bCompl_imp`.
- `\label{ioml-90-10}` (Theorem 3.10) & `\label{ioml-90-20}` (Corollary 3.11):
  `ImplicativeInvolutiveBEAlgebra.ioml_tfae_qw`,
  `ImplicativeOrthomodularLattice.toQuantumWajsbergAlgebra`.
- `\label{ioml-70}` (Proposition 3.12): `cap_le_comm`, `cup_le_comm`.
- `\label{dioml-05-50}` (Theorem 3.13): `ImplicativeInvolutiveBEAlgebra.ioml_tfae_leL`.
- `\label{dioml-10-20}` (Corollary 3.14): `leQ_iff_leL`.
-/

public section

namespace Papers.arxiv_2403_16762

open _root_.BEAlgebra _root_.BoundedBEAlgebra _root_.InvolutiveBEAlgebra

/-! ### Propositions 3.7–3.8 and Lemma 3.9 -/

section IOMLIdentities

namespace ImplicativeOrthomodularLattice

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- `(IOM')` holds in every implicative-orthomodular lattice: $x \Cap (x^* \to y) = x$. -/
lemma cap_bCompl_imp (x y : X) : cap x (imp (bCompl x) y) = x :=
  (satisfiesIOM'_iff.mp ((satisfiesIOM_tfae X).out 1 2 |>.mp
    (satisfiesIOM_iff.mpr cap_imp_self))) x y

/-- `(IOM'')` holds in every implicative-orthomodular lattice: $x \Cup (x \to y)^* = x$. -/
lemma cup_bCompl_imp (x y : X) : cup x (bCompl (imp x y)) = x :=
  (satisfiesIOM''_iff.mp ((satisfiesIOM_tfae X).out 1 3 |>.mp
    (satisfiesIOM_iff.mpr cap_imp_self))) x y

/-- Fundamental `leQ` bound: $x \le_Q y \to x$. -/
lemma leQ_imp (x y : X) : leQ x (imp y x) :=
  (leQ_iff _ _).mpr (cap_imp_self x y).symm

/-- Fundamental `leQ` bound: $x \le_Q x^* \to y$. -/
lemma leQ_bCompl_imp (x y : X) : leQ x (imp (bCompl x) y) :=
  (leQ_iff _ _).mpr (cap_bCompl_imp x y).symm

/-- Left absorption in an implicative-orthomodular lattice: $x \Cap (y \Cup x) = x$. -/
@[simp, grind =]
lemma cap_cup_left (x y : X) : cap x (cup y x) = x := by
  rw [cup_def]
  exact cap_imp_self x (imp y x)

/-- Left dual absorption in an implicative-orthomodular lattice: $x \Cup (y \Cap x) = x$. -/
@[simp, grind =]
lemma cup_cap_left (x y : X) : cup x (cap y x) = x := by
  apply bCompl_injective
  rw [bCompl_cup, bCompl_cap]
  exact cap_cup_left (bCompl x) (bCompl y)

/-- In an implicative-orthomodular lattice, $x \le_Q y$ implies $y = y \Cup x$. -/
lemma cup_eq_left_of_leQ {x y : X} (h : leQ x y) : y = cup y x := by
  rw [(leQ_iff x y).1 h, cup_cap_left]

/-- Antitonicity of complementation with respect to $\le_Q$: $x \le_Q y \implies y^* \le_Q x^*$. -/
lemma bCompl_leQ_bCompl {x y : X} (h : leQ x y) : leQ (bCompl y) (bCompl x) := by
  rw [leQ_iff, ← bCompl_cup, ← cup_eq_left_of_leQ h]

/-- Antitonicity of implication in the first argument under $\le_Q$:
$x \le_Q y \implies y \to z \le_Q x \to z$. -/
lemma imp_leQ_imp_of_leQ_left {x y : X} (h : leQ x y) (z : X) : leQ (imp y z) (imp x z) := by
  rw [leQ_iff]
  calc
    imp y z = cap (imp y z) (imp (imp y x) (imp y z)) :=
      (leQ_iff _ _).1 (leQ_imp (imp y z) (imp y x))
    _ = cap (imp y z) (imp (cap x y) z) := by rw [cap_imp]
    _ = cap (imp y z) (imp x z) := by rw [← (leQ_iff x y).1 h]

/-- Monotonicity of implication in the second argument under $\le_Q$:
$x \le_Q y \implies z \to x \le_Q z \to y$. -/
lemma imp_leQ_imp_of_leQ_right {x y : X} (h : leQ x y) (z : X) : leQ (imp z x) (imp z y) := by
  rw [leQ_iff]
  calc
    imp z x = cap (imp z x) (imp (imp y x) (imp z x)) :=
      (leQ_iff _ _).1 (leQ_imp (imp z x) (imp y x))
    _ = cap (imp z x) (imp z (cup y x)) := by rw [imp_cup]
    _ = cap (imp z x) (imp z y) := by rw [← cup_eq_left_of_leQ h]

/-- Right monotonicity of $\Cap$ with respect to $\le_Q$:
$x \le_Q y \implies x \Cap z \le_Q y \Cap z$. -/
lemma cap_leQ_cap_right {x y : X} (h : leQ x y) (z : X) : leQ (cap x z) (cap y z) := by
  have h1 : leQ (bCompl y) (bCompl x) := bCompl_leQ_bCompl h
  have h2 : leQ (imp (bCompl x) (bCompl z)) (imp (bCompl y) (bCompl z)) :=
    imp_leQ_imp_of_leQ_left h1 (bCompl z)
  have h3 : leQ (cup (bCompl y) (bCompl z)) (cup (bCompl x) (bCompl z)) := by
    rw [cup_def, cup_def]
    exact imp_leQ_imp_of_leQ_left h2 (bCompl z)
  simpa only [← cap_eq_bCompl_cup_bCompl] using bCompl_leQ_bCompl h3

/-- Right monotonicity of $\Cup$ with respect to $\le_Q$:
$x \le_Q y \implies x \Cup z \le_Q y \Cup z$. -/
lemma cup_leQ_cup_right {x y : X} (h : leQ x y) (z : X) : leQ (cup x z) (cup y z) := by
  rw [cup_def, cup_def]
  exact imp_leQ_imp_of_leQ_left (imp_leQ_imp_of_leQ_left h z) z

/-- Lower bound for $\Cap$ in the $\le_Q$ order: $x \Cap y \le_Q y$. -/
lemma cap_leQ_right (x y : X) : leQ (cap x y) y := by
  have hcup : leQ (bCompl y) (cup (bCompl x) (bCompl y)) := by
    rw [cup_def]
    exact leQ_imp (bCompl y) (imp (bCompl x) (bCompl y))
  have hcomp := bCompl_leQ_bCompl hcup
  rw [bCompl_bCompl, ← cap_eq_bCompl_cup_bCompl] at hcomp
  exact hcomp

/-- Upper bound for $\Cup$ in the $\le_Q$ order: $y \le_Q x \Cup y$. -/
lemma right_leQ_cup (x y : X) : leQ y (cup x y) := by
  rw [cup_def]
  exact leQ_imp y (imp x y)

/-- Implication-meet cancellation identity in an implicative-orthomodular lattice:
$(x \to y) \to (y \Cap x) = x$. -/
lemma imp_imp_cap (x y : X) : imp (imp x y) (cap y x) = x := by
  have h : bCompl (bCompl x) =
      imp (cup (bCompl y) (bCompl x)) (bCompl (imp (bCompl y) (bCompl x))) := by
    calc
      bCompl (bCompl x) = bCompl (cap (bCompl x) (imp (bCompl y) (bCompl x))) := by
        rw [← (leQ_iff _ _).1 (leQ_imp (bCompl x) (bCompl y))]
      _ = cup (bCompl (bCompl x)) (bCompl (imp (bCompl y) (bCompl x))) := bCompl_cap _ _
      _ = imp (imp (bCompl (bCompl x)) (bCompl (imp (bCompl y) (bCompl x))))
            (bCompl (imp (bCompl y) (bCompl x))) := cup_def _ _
      _ = imp (imp (imp (bCompl y) (bCompl x)) (bCompl x))
            (bCompl (imp (bCompl y) (bCompl x))) := by rw [bCompl_imp_bCompl]
      _ = imp (cup (bCompl y) (bCompl x)) (bCompl (imp (bCompl y) (bCompl x))) := by
        rw [← cup_def]
  rw [bCompl_bCompl, bCompl_imp_bCompl, ← bCompl_cap, bCompl_imp_bCompl] at h
  exact h.symm

/-- Helper identity for transitivity of $\le_Q$:
$(x \Cap y) \Cap (y \Cap z) = (x \Cap y) \Cap z$. -/
private lemma cap_cap_cap (x y z : X) : cap (cap x y) (cap y z) = cap (cap x y) z := by
  have hu : leQ (cap x y) y := cap_leQ_right x y
  have hB : leQ (imp (bCompl (cap x y)) (bCompl z)) (imp (bCompl y) (bCompl z)) :=
    imp_leQ_imp_of_leQ_left (bCompl_leQ_bCompl hu) (bCompl z)
  apply bCompl_injective
  rw [bCompl_cap (cap x y) (cap y z), bCompl_cap y z, bCompl_cap (cap x y) z,
    cup_def (bCompl (cap x y)), cup_def (bCompl (cap x y)),
    imp_cup, imp_cup, imp_left_comm, ← cap_imp, ← (leQ_iff _ _).1 hB]

/-- Transitivity of $\le_Q$ in an implicative-orthomodular lattice. -/
lemma leQ_trans {x y z : X} (hxy : leQ x y) (hyz : leQ y z) : leQ x z := by
  rw [leQ_iff]
  have h := cap_cap_cap x y z
  rw [← (leQ_iff x y).1 hxy, ← (leQ_iff y z).1 hyz, ← (leQ_iff x y).1 hxy] at h
  exact h

/-- Canonical partial order induced by $\le_Q$ on an implicative-orthomodular lattice. -/
@[instance_reducible]
def leQPartialOrder : PartialOrder X where
  le := leQ
  le_refl := leQ_refl
  le_trans _ _ _ := leQ_trans
  le_antisymm _ _ := leQ_antisymm

end ImplicativeOrthomodularLattice

namespace InvolutiveBEAlgebra

/-- In any involutive BE algebra, $x \le_Q y$ and $y \le x$ imply $x = y$. -/
theorem eq_of_leQ_of_le_swap {X : Type*} [InvolutiveBEAlgebra X] {x y : X}
    (hq : leQ x y) (hl : y ≤ x) : x = y := by
  rw [leQ_iff, cap_eq_bCompl_imp_imp, (le_iff_imp_eq_one y x).1 hl, one_imp, bCompl_bCompl] at hq
  exact hq

end InvolutiveBEAlgebra

namespace ImplicativeOrthomodularLattice

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- Right-meet simplification inside implication: $x \to (y \Cap x) = x \to y$. -/
@[simp, grind =]
lemma imp_cap_right (x y : X) : imp x (cap y x) = imp x y := by
  have hq : leQ (bCompl x) (imp x y) := by
    simpa only [bCompl_bCompl] using leQ_bCompl_imp (bCompl x) y
  have hcup : imp x y = cup (imp x y) (bCompl x) := cup_eq_left_of_leQ hq
  rw [← bCompl_imp_bCompl (cap y x) x, cap_def, bCompl_bCompl, bCompl_imp_bCompl, ← cup_def,
    ← hcup]

/-- Implication from join to negated implication: $(x \Cup y) \to (x \to y)^* = y^*$. -/
lemma cup_imp_bCompl_imp (x y : X) : imp (cup x y) (bCompl (imp x y)) = bCompl y := by
  rw [imp_bCompl_comm, bCompl_cup, ← bCompl_imp_bCompl y x]
  exact imp_imp_cap (bCompl y) (bCompl x)

/-- Double-implication meet absorption: $x \Cap ((y \to x) \Cap (z \to x)) = x$. -/
lemma cap_imp_cap_self (x y z : X) : cap x (cap (imp y x) (imp z x)) = x := by
  have h1 : leQ (cap x (imp z x)) (cap (imp y x) (imp z x)) :=
    cap_leQ_cap_right (leQ_imp x y) (imp z x)
  rw [cap_imp_self x z] at h1
  exact ((leQ_iff _ _).1 h1).symm

/-- Monotonicity of $(x \to z^*)^*$ in $x$ with respect to $\le_Q$:
$x \le_Q y \implies (x \to z^*)^* \le_Q (y \to z^*)^*$. -/
lemma odot_leQ_odot_right_of_leQ {x y : X} (h : leQ x y) (z : X) :
    leQ (bCompl (imp x (bCompl z))) (bCompl (imp y (bCompl z))) :=
  bCompl_leQ_bCompl (imp_leQ_imp_of_leQ_left h (bCompl z))

/-- Join-like upper bound for $y^* \to z$ in $\le_Q$:
$y \le_Q x$ and $z \le_Q x$ imply $y^* \to z \le_Q x$. -/
lemma bCompl_imp_leQ_of_leQ {x y z : X} (hy : leQ y x) (hz : leQ z x) :
    leQ (imp (bCompl y) z) x := by
  have h1 : leQ (imp (bCompl y) z) (imp (bCompl x) z) :=
    imp_leQ_imp_of_leQ_left (bCompl_leQ_bCompl hy) z
  have h2 : leQ (imp (bCompl x) z) (imp (bCompl x) x) := imp_leQ_imp_of_leQ_right hz (bCompl x)
  rw [ImplicativeInvolutiveBEAlgebra.bCompl_imp_self] at h2
  exact leQ_trans h1 h2

/-- Componentwise monotonicity of $x_1^* \to x_2$ under $\le_Q$:
$x_1 \le_Q y_1$ and $x_2 \le_Q y_2$ imply $x_1^* \to x_2 \le_Q y_1^* \to y_2$. -/
lemma bCompl_imp_leQ_bCompl_imp {x₁ y₁ x₂ y₂ : X} (h₁ : leQ x₁ y₁) (h₂ : leQ x₂ y₂) :
    leQ (imp (bCompl x₁) x₂) (imp (bCompl y₁) y₂) :=
  leQ_trans (imp_leQ_imp_of_leQ_left (bCompl_leQ_bCompl h₁) x₂)
    (imp_leQ_imp_of_leQ_right h₂ (bCompl y₁))

/-- Upper bound for the commutativity right-hand side in $\le_Q$:
$(x \to y^*) \to (x \to y)^* \le_Q x$. -/
lemma imp_bCompl_imp_bCompl_leQ (x y : X) :
    leQ (imp (imp x (bCompl y)) (bCompl (imp x y))) x := by
  have h1 : leQ (bCompl (imp x (bCompl y))) x := by
    simpa only [bCompl_bCompl] using bCompl_leQ_bCompl (leQ_bCompl_imp (bCompl x) (bCompl y))
  have h2 : leQ (bCompl (imp x y)) x := by
    simpa only [bCompl_bCompl] using bCompl_leQ_bCompl (leQ_bCompl_imp (bCompl x) y)
  simpa only [bCompl_bCompl] using bCompl_imp_leQ_of_leQ h1 h2

/-- Inequality $(z \to (z \to x^*)^*)^* \le_Q z^* \to x$ in an implicative-orthomodular lattice. -/
lemma bCompl_imp_odot_leQ_bCompl_imp (x z : X) :
    leQ (bCompl (imp z (bCompl (imp z (bCompl x))))) (imp (bCompl z) x) := by
  have hcap : cap (bCompl x) z = bCompl (imp z (bCompl (imp z (bCompl x)))) := by
    rw [cap_def, bCompl_bCompl, imp_bCompl_comm x z, imp_bCompl_comm (imp z (bCompl x)) z]
  have h1 : leQ (cap (bCompl x) z) z := cap_leQ_right (bCompl x) z
  have h2 : leQ z (imp (bCompl z) x) := by
    rw [bCompl_imp_comm]
    exact leQ_imp z (bCompl x)
  rw [← hcap]
  exact leQ_trans h1 h2

end ImplicativeOrthomodularLattice

end IOMLIdentities

/-! ### Characterizations of IOMLs (Theorems 3.10 & 3.13, Corollaries 3.11 & 3.14, Prop. 3.12) -/

section Characterizations

namespace ImplicativeOrthomodularLattice

/-- In an implicative-orthomodular lattice, $x \le_L y$ implies $x \le_Q y$. -/
lemma leQ_of_leL {X : Type*} [ImplicativeOrthomodularLattice X] {x y : X} (h : leL x y) :
    leQ x y := by
  have hxy : imp y (bCompl x) = bCompl x := ((leL_iff_bCompl_eq_imp_bCompl x y).1 h).symm
  rw [leQ_iff, cap_def]
  conv_rhs =>
    rw [← hxy, imp_bCompl_comm y x, ← cup_def x (bCompl y), imp_bCompl_comm _ y, bCompl_cup,
      bCompl_bCompl, imp_cap_right, hxy, bCompl_bCompl]

/-- In every implicative-orthomodular lattice, $\le_Q$ and $\le_L$ coincide. -/
theorem leQ_iff_leL {X : Type*} [ImplicativeOrthomodularLattice X] {x y : X} :
    leQ x y ↔ leL x y :=
  ⟨ImplicativeInvolutiveBEAlgebra.leL_of_leQ, leQ_of_leL⟩

end ImplicativeOrthomodularLattice

namespace ImplicativeInvolutiveBEAlgebra

/-- An implicative involutive BE algebra is an implicative-orthomodular lattice iff $\le_L$ implies
$\le_Q$, iff $x \le_L y$ implies $y = y \Cup x$. -/
theorem ioml_tfae_leL (X : Type*) [ImplicativeInvolutiveBEAlgebra X] :
    List.TFAE
      [SatisfiesIOM X,
       ∀ x y : X, leL x y → leQ x y,
       ∀ x y : X, leL x y → y = cup y x] := by
  tfae_have 1 → 2 := fun h x y hxy ↦ by
    let inst : ImplicativeOrthomodularLattice X :=
      { cap_imp_self := satisfiesIOM_iff.mp h }
    exact @ImplicativeOrthomodularLattice.leQ_of_leL X inst x y hxy
  tfae_have 2 → 3 := fun h x y hxy ↦ by
    have hcomp : leQ (bCompl y) (bCompl x) :=
      h (bCompl y) (bCompl x) ((leL_iff_bCompl_leL_bCompl x y).1 hxy)
    apply bCompl_injective
    rw [bCompl_cup]
    exact (leQ_iff (bCompl y) (bCompl x)).1 hcomp
  tfae_have 3 → 2 := fun h x y hxy ↦ by
    have hy : bCompl x = cup (bCompl x) (bCompl y) :=
      h (bCompl y) (bCompl x) ((leL_iff_bCompl_leL_bCompl x y).1 hxy)
    rw [leQ_iff, cap_eq_bCompl_cup_bCompl, ← hy, bCompl_bCompl]
  tfae_have 2 → 1 := fun h ↦ by
    rw [satisfiesIOM_iff]
    intro x y
    have hq : leQ x (imp y x) := h x (imp y x) (leL_imp x y)
    exact ((leQ_iff x (imp y x)).1 hq).symm
  tfae_finish

end ImplicativeInvolutiveBEAlgebra

namespace ImplicativeOrthomodularLattice

/-- Every implicative-orthomodular lattice is a `QuantumWajsbergAlgebra` sharing its underlying
`InvolutiveBEAlgebra` structure. -/
@[instance_reducible]
def toQuantumWajsbergAlgebra (X : Type*) [A : ImplicativeOrthomodularLattice X] :
    QuantumWajsbergAlgebra X :=
  let C : ComplOrthomodularLattice X := toComplOrthomodularLattice X
  let Q : QuantumWajsbergAlgebra X := @ComplOrthomodularLattice.toQuantumWajsbergAlgebra X C
  have hI : Q.toInvolutiveBEAlgebra = A.toInvolutiveBEAlgebra := by
    refine InvolutiveBEAlgebra.ext ?_ ?_ fun x y ↦ ?_
    · rw [InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_one,
        @ComplOrthomodularLattice.toLeftQuantumMVAlgebra_one X C,
        @toComplOrthomodularLattice_toOrtholattice X A]
      exact @ImplicativeInvolutiveBEAlgebra.toOrtholattice_top X
        A.toImplicativeInvolutiveBEAlgebra
    · rw [InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_zero,
        @ComplOrthomodularLattice.toLeftQuantumMVAlgebra_zero X C,
        @toComplOrthomodularLattice_toOrtholattice X A]
      exact @ImplicativeInvolutiveBEAlgebra.toOrtholattice_bot X
        A.toImplicativeInvolutiveBEAlgebra
    · rw [@ComplOrthomodularLattice.toQuantumWajsbergAlgebra_imp X C,
        @toComplOrthomodularLattice_toOrtholattice X A,
        @ImplicativeInvolutiveBEAlgebra.toOrtholattice_sup X A.toImplicativeInvolutiveBEAlgebra,
        @ImplicativeInvolutiveBEAlgebra.toOrtholattice_compl X A.toImplicativeInvolutiveBEAlgebra,
        @oplus_def X A.toInvolutiveBEAlgebra, @bCompl_bCompl X A.toInvolutiveBEAlgebra]
  { toInvolutiveBEAlgebra := A.toInvolutiveBEAlgebra
    imp_cap_cap := fun x y z ↦ by
      have hq := @QuantumWajsbergAlgebra.imp_cap_cap X Q x y z
      rwa [hI] at hq }

@[simp]
lemma toQuantumWajsbergAlgebra_toInvolutiveBEAlgebra (X : Type*)
    [A : ImplicativeOrthomodularLattice X] :
    (@toQuantumWajsbergAlgebra X A).toInvolutiveBEAlgebra = A.toInvolutiveBEAlgebra := by
  rfl

/-- Meet commutativity up to implication in an implicative-orthomodular lattice:
$(x \Cap y) \to (y \Cap x) = 1$. -/
theorem cap_le_comm {X : Type*} [ImplicativeOrthomodularLattice X] (x y : X) :
    imp (cap x y) (cap y x) = 1 := by
  let Q := toQuantumWajsbergAlgebra X
  rw [← bCompl_imp_bCompl (cap y x) (cap x y)]
  conv_lhs => arg 2; rw [cap_def, bCompl_bCompl]
  rw [imp_left_comm, bCompl_imp_bCompl, bCompl_imp_bCompl (cap y x) y,
    @QuantumWajsbergAlgebra.imp_cap_left X Q, BEAlgebra.imp_self]

/-- Join commutativity up to implication in an implicative-orthomodular lattice:
$(x \Cup y) \to (y \Cup x) = 1$. -/
theorem cup_le_comm {X : Type*} [ImplicativeOrthomodularLattice X] (x y : X) :
    imp (cup x y) (cup y x) = 1 := by
  rw [cup_eq_bCompl_cap_bCompl, cup_eq_bCompl_cap_bCompl, bCompl_imp_bCompl]
  exact cap_le_comm (bCompl y) (bCompl x)

end ImplicativeOrthomodularLattice

namespace ImplicativeInvolutiveBEAlgebra

/-- In an implicative involutive BE algebra, `(IOM)`, `(QW1)`, `(QW2)`, and `(QW)` are all
equivalent. -/
theorem ioml_tfae_qw (X : Type*) [A : ImplicativeInvolutiveBEAlgebra X] :
    List.TFAE
      [SatisfiesIOM X,
       SatisfiesQW1 X,
       SatisfiesQW2 X,
       ∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)] := by
  tfae_have 1 → 4 := fun h x y z ↦ by
    let inst : ImplicativeOrthomodularLattice X :=
      { cap_imp_self := satisfiesIOM_iff.mp h }
    exact @QuantumWajsbergAlgebra.imp_cap_cap X
      (@ImplicativeOrthomodularLattice.toQuantumWajsbergAlgebra X inst) x y z
  tfae_have 4 → 2 := fun h ↦
    ((_root_.InvolutiveBEAlgebra.qw_iff_satisfiesQW1_and_satisfiesQW2).1 h).1
  tfae_have 4 → 3 := fun h ↦
    ((_root_.InvolutiveBEAlgebra.qw_iff_satisfiesQW1_and_satisfiesQW2).1 h).2
  tfae_have 2 → 1 := fun h ↦ by
    rw [satisfiesQW1_iff] at h
    rw [satisfiesIOM_iff]
    intro x y
    have hqw1 : ∀ u v : X, imp (cup u v) u = imp v u := fun u v ↦ by
      rw [← bCompl_imp_bCompl u (cup u v), bCompl_cup, h (bCompl u) (bCompl v), bCompl_imp_bCompl]
    let w := imp y x
    have hle : leL x w := leL_imp x y
    have hle' : leL (bCompl w) (bCompl x) := (leL_iff_bCompl_leL_bCompl x w).1 hle
    have hbw : imp (bCompl w) x = w := by
      simpa only [bCompl_bCompl, bCompl_imp_comm x w] using
        ((leL_iff_bCompl_eq_imp_bCompl (bCompl w) (bCompl x)).1 hle').symm
    have hcup : cup (bCompl w) x = imp w x := by
      rw [cup_def, hbw]
    have hstep := hqw1 (bCompl w) x
    rw [hcup, ← bCompl_imp_bCompl x w, ← cup_def, ← bCompl_cap,
      (leL_iff_imp_bCompl_eq x w).1 hle] at hstep
    exact bCompl_injective hstep
  tfae_have 3 → 1 := fun h ↦ by
    rw [satisfiesQW2_iff] at h
    rw [satisfiesIOM_iff]
    intro x y
    have hz := h (bCompl x) 0 (bCompl y)
    rw [zero_cap, ← bCompl_def, bCompl_bCompl, bCompl_imp_bCompl] at hz
    exact hz.symm
  tfae_finish

end ImplicativeInvolutiveBEAlgebra

end Characterizations

/-! ### Concrete Instances (`Bool` and `ClosedSubmodule`) -/

section ConcreteInstances

namespace Bool

/-- Canonical implicative BE algebra structure on `Bool`. -/
instance instImplicativeBEAlgebra : ImplicativeBEAlgebra _root_.Bool where
  imp_imp_left a b := by cases a <;> cases b <;> rfl

/-- Canonical implicative involutive BE algebra structure on `Bool`. -/
instance instImplicativeInvolutiveBEAlgebra : ImplicativeInvolutiveBEAlgebra _root_.Bool where
  __ := _root_.Bool.instInvolutiveBEAlgebra
  __ := Bool.instImplicativeBEAlgebra

/-- Canonical implicative-orthomodular lattice structure on `Bool`. -/
instance instImplicativeOrthomodularLattice : ImplicativeOrthomodularLattice _root_.Bool where
  cap_imp_self a b := by
    cases a <;> cases b <;> simp only [_root_.Bool.cap_eq, _root_.Bool.imp_eq] <;> decide

end Bool

namespace ClosedSubmodule

/-- The closed linear subspaces of any Hilbert space `E` over `RCLike 𝕜` form an
implicative-orthomodular lattice under $K \to L := K^\perp \sqcup L$. -/
@[instance_reducible]
def toImplicativeOrthomodularLattice (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    ImplicativeOrthomodularLattice (ClosedSubmodule 𝕜 E) :=
  ComplOrthomodularLattice.toImplicativeOrthomodularLattice (ClosedSubmodule 𝕜 E)

/-- Definitional equality for `ClosedSubmodule.toImplicativeOrthomodularLattice`. -/
lemma toImplicativeOrthomodularLattice_def (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    toImplicativeOrthomodularLattice 𝕜 E =
      ComplOrthomodularLattice.toImplicativeOrthomodularLattice (ClosedSubmodule 𝕜 E) := by
  rfl

end ClosedSubmodule

end ConcreteInstances

end Papers.arxiv_2403_16762
