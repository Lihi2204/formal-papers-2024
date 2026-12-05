module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Generalizations of
   quantum-Wajsberg algebras", arXiv:2401.04140, https://arxiv.org/abs/2401.04140. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_04140/README.md.
-/

public import Papers.arxiv_2401_04140.Defs
public import Mathlib.Tactic.TFAE

/-!
# Properties, Characterizations, and Separating Models for Generalizations of QW Algebras

This module formalizes Section 3 (`\ref{gqw-30}`–`\ref{gqw-200}`) of Lavinia Corina Ciungu,
*Generalizations of quantum-Wajsberg algebras* (`arXiv:2401.04140`):

- Characterizations of implicative-orthomodular (IOM) algebras via `(IOM)`, `(IOM')`, `(IOM'')`,
  and `(QW2')` (`Lemma \ref{gqw-30}`, `Proposition \ref{gqw-30-10}`, `Theorem \ref{gqw-60}`,
  `Theorem \ref{gqw-80}`).
- Arithmetic and order identities in IOM algebras (`Proposition \ref{gqw-50}`,
  `Proposition \ref{gqw-50-10}`), together with counterexamples and repaired statements for the two
  omitted complement/hypothesis slips in `Proposition \ref{gqw-30-10}(6)` and
  `Proposition \ref{gqw-50}(4)`.
- The coincidence theorem `Theorem \ref{gqw-90}`: an IOM algebra is a quantum-Wajsberg algebra if
  and only if it is a meta-Wajsberg algebra.
- Collapse results in the presence of the implicative law `(Pimpl)` (`Lemma \ref{gqw-110}`,
  `Theorem \ref{gqw-120}`, `Corollaries \ref{gqw-130}`, `\ref{gqw-130-10}`,
  `Theorem \ref{gqw-140}`, `Corollary \ref{gqw-160}`, `Remark \ref{gqw-160-10}`).
- Four 6-element separating models (`Examples \ref{gqw-170}`–`\ref{gqw-200}`) showing that
  quantum-Wajsberg, pre-Wajsberg, implicative-orthomodular, and meta-Wajsberg algebras are
  mutually distinct classes.

## Formalization Notes

- `Proposition \ref{gqw-30-10}(6)` (line 376): printed as
  `x ⊔ ((y^* → x^*)^* ⊔ (z^* → x^*)) = x` without the outer complement on `(z^* → x^*)`; false on
  `Bool` at `x = y = z = false` (`not_gqw_30_10_6_uncomplemented`). The intended identity
  `x ⊔ ((y^* → x^*)^* ⊔ (z^* → x^*)^*) = x` is proved in `cup_bCompl_imp_bCompl_cup`.
- `Proposition \ref{gqw-50}(4)` (line 448): printed as `(z → y) ⊔ (z → x) = z → y` without the
  hypothesis `x ≤_Q y`; false on `Bool` at `x = true, y = false, z = true`
  (`not_gqw_50_4_unrestricted`). The repaired statement under `x ≤_Q y` is proved in
  `ImplicativeOrthomodularAlgebra.imp_cup_imp_of_leQ`.
-/

@[expose] public section

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

namespace Papers.arxiv_2401_04140

section IOMCharacterizations

/-- `Lemma \ref{gqw-30}` (part 1): every implicative-orthomodular algebra satisfies `(IOM)`:
$x \Cap (x^* \to y) = x$. -/
theorem ImplicativeOrthomodularAlgebra.satisfiesIOM (X : Type*)
    [A : ImplicativeOrthomodularAlgebra X] : SatisfiesIOM X := by
  intro x y
  have hqw2 := A.imp_cap_cap_right (bCompl x) 0 y
  rw [zero_cap, ← bCompl_def, bCompl_bCompl] at hqw2
  exact hqw2.symm

/-- `Lemma \ref{gqw-30}` (part 2): every implicative-orthomodular algebra satisfies `(IOM')`:
$x \Cap (y \to x) = x$. -/
theorem ImplicativeOrthomodularAlgebra.satisfiesIOM' (X : Type*)
    [A : ImplicativeOrthomodularAlgebra X] : SatisfiesIOM' X := by
  intro x y
  have h := A.satisfiesIOM X x (bCompl y)
  rwa [bCompl_imp_bCompl] at h

/-- `Lemma \ref{gqw-30}` (part 3): every implicative-orthomodular algebra satisfies `(IOM'')`:
$x \Cup (x \to y)^* = x$. -/
theorem ImplicativeOrthomodularAlgebra.satisfiesIOM'' (X : Type*)
    [A : ImplicativeOrthomodularAlgebra X] : SatisfiesIOM'' X := by
  intro x y
  apply bCompl_injective
  rw [bCompl_cup, bCompl_bCompl]
  have h := A.satisfiesIOM X (bCompl x) y
  rwa [bCompl_bCompl] at h

/-- `Lemma \ref{gqw-30}`: in any involutive BE algebra, conditions `(IOM)`, `(IOM')`, and
`(IOM'')` are equivalent. -/
theorem involutiveBE_iom_tfae (X : Type*) [InvolutiveBEAlgebra X] :
    List.TFAE [SatisfiesIOM X, SatisfiesIOM' X, SatisfiesIOM'' X] := by
  tfae_have 1 → 2 := by
    intro h x y
    have h1 := h x (bCompl y)
    rwa [bCompl_imp_bCompl] at h1
  tfae_have 2 → 3 := by
    intro h x y
    apply bCompl_injective
    rw [bCompl_cup, bCompl_bCompl]
    have h1 := h (bCompl x) (bCompl y)
    rwa [bCompl_imp_bCompl y x] at h1
  tfae_have 3 → 1 := by
    intro h x y
    apply bCompl_injective
    rw [bCompl_cap]
    exact h (bCompl x) y
  tfae_finish

/-- `Proposition \ref{gqw-30-10}(1)`: under `(IOM)`, $x \Cap (y \Cup x) = x$ and
$x \Cup (y \Cap x) = x$. -/
theorem cap_cup_right_and_cup_cap_right {X : Type*} [InvolutiveBEAlgebra X]
    (h : SatisfiesIOM X) (x y : X) :
    cap x (cup y x) = x ∧ cup x (cap y x) = x := by
  have hiom' : SatisfiesIOM' X := ((involutiveBE_iom_tfae X).out 1 2).mp h
  refine ⟨?_, ?_⟩
  · rw [cup_def]
    exact hiom' x (imp y x)
  · apply bCompl_injective
    rw [bCompl_cup, bCompl_cap, cup_def]
    exact hiom' (bCompl x) (imp (bCompl y) (bCompl x))

/-- `Proposition \ref{gqw-30-10}(2)`: under `(IOM)`, $x \le_Q y$ implies $y \Cup x = y$ and
$y^* \le_Q x^*$. -/
theorem cup_eq_left_and_bCompl_leQ_of_leQ {X : Type*} [InvolutiveBEAlgebra X]
    (h : SatisfiesIOM X) {x y : X} (hxy : leQ x y) :
    cup y x = y ∧ leQ (bCompl y) (bCompl x) := by
  have hyx : cup y x = y := by
    rw [(leQ_iff x y).mp hxy]
    exact (cap_cup_right_and_cup_cap_right h y x).2
  refine ⟨hyx, ?_⟩
  rw [leQ_iff, ← bCompl_cup, hyx]

/-- `Proposition \ref{gqw-30-10}(3)`: under `(IOM)`, $x \le_Q y$ implies $y \to z \le_Q x \to z$
and $z \to x \le_Q z \to y$. -/
theorem imp_anti_left_and_mono_right_leQ {X : Type*} [InvolutiveBEAlgebra X]
    (h : SatisfiesIOM X) {x y : X} (hxy : leQ x y) (z : X) :
    leQ (imp y z) (imp x z) ∧ leQ (imp z x) (imp z y) := by
  refine ⟨?_, ?_⟩
  · rw [leQ_iff]
    symm
    calc
      cap (imp y z) (imp x z)
        = cap (imp y z) (imp (cap x y) z) := by rw [← (leQ_iff x y).mp hxy]
      _ = cap (imp y z) (imp (imp y x) (imp y z)) := by rw [cap_imp]
      _ = cap (imp y z) (imp (bCompl (imp y z)) (bCompl (imp y x))) := by rw [bCompl_imp_bCompl]
      _ = imp y z := h (imp y z) (bCompl (imp y x))
  · have hyx : y = cup y x := (cup_eq_left_and_bCompl_leQ_of_leQ h hxy).1.symm
    rw [leQ_iff]
    symm
    calc
      cap (imp z x) (imp z y)
        = cap (imp z x) (imp z (cup y x)) := by rw [← hyx]
      _ = cap (imp z x) (imp (imp y x) (imp z x)) := by rw [imp_cup]
      _ = cap (imp z x) (imp (bCompl (imp z x)) (bCompl (imp y x))) := by rw [bCompl_imp_bCompl]
      _ = imp z x := h (imp z x) (bCompl (imp y x))

/-- `Proposition \ref{gqw-30-10}(4)`: under `(IOM)`, $x \le_Q y$ implies $x \Cap z \le_Q y \Cap z$
and $x \Cup z \le_Q y \Cup z$. -/
theorem cap_mono_left_and_cup_mono_left_leQ {X : Type*} [InvolutiveBEAlgebra X]
    (h : SatisfiesIOM X) {x y : X} (hxy : leQ x y) (z : X) :
    leQ (cap x z) (cap y z) ∧ leQ (cup x z) (cup y z) := by
  have hcompl : leQ (bCompl y) (bCompl x) := (cup_eq_left_and_bCompl_leQ_of_leQ h hxy).2
  have h1 : leQ (imp (bCompl x) (bCompl z)) (imp (bCompl y) (bCompl z)) :=
    (imp_anti_left_and_mono_right_leQ h hcompl (bCompl z)).1
  have h2 : leQ (imp (imp (bCompl y) (bCompl z)) (bCompl z))
      (imp (imp (bCompl x) (bCompl z)) (bCompl z)) :=
    (imp_anti_left_and_mono_right_leQ h h1 (bCompl z)).1
  have hcap : leQ (cap x z) (cap y z) := by
    rw [cap_def, cap_def]
    exact (cup_eq_left_and_bCompl_leQ_of_leQ h h2).2
  have h3 : leQ (imp y z) (imp x z) := (imp_anti_left_and_mono_right_leQ h hxy z).1
  have hcup : leQ (cup x z) (cup y z) := by
    rw [cup_def, cup_def]
    exact (imp_anti_left_and_mono_right_leQ h h3 z).1
  exact ⟨hcap, hcup⟩

/-- `Proposition \ref{gqw-30-10}(5)`: under `(IOM)`, $x \Cap ((y \to x) \Cap (z \to x)) = x$. -/
theorem cap_imp_cap_imp_self {X : Type*} [InvolutiveBEAlgebra X]
    (h : SatisfiesIOM X) (x y z : X) :
    cap x (cap (imp y x) (imp z x)) = x := by
  have hiom' : SatisfiesIOM' X := ((involutiveBE_iom_tfae X).out 1 2).mp h
  have hxy : leQ x (imp y x) := (leQ_iff _ _).mpr (hiom' x y).symm
  have hxz : leQ x (imp z x) := (leQ_iff _ _).mpr (hiom' x z).symm
  have hmono : leQ (cap x (imp z x)) (cap (imp y x) (imp z x)) :=
    (cap_mono_left_and_cup_mono_left_leQ h hxy (imp z x)).1
  rw [← (leQ_iff x (imp z x)).mp hxz] at hmono
  exact ((leQ_iff _ _).mp hmono).symm

/-- Counterexample showing that the uncomplemented print of `Proposition \ref{gqw-30-10}(6)`
(`x ⊔ ((y^* → x^*)^* ⊔ (z^* → x^*)) = x`) fails on `Bool` (which satisfies `(IOM)`). -/
theorem not_gqw_30_10_6_uncomplemented :
    SatisfiesIOM Bool ∧
      ∃ x y z : Bool,
        cup x (cup (bCompl (imp (bCompl y) (bCompl x))) (imp (bCompl z) (bCompl x))) ≠ x := by
  refine ⟨fun x y ↦ by simp only [cap_def, bCompl_def]; revert x y; decide,
    false, false, false, ?_⟩
  simp only [cup_def, bCompl_def]
  decide

/-- `Proposition \ref{gqw-30-10}(6)` (repaired): under `(IOM)`,
$x \Cup ((y^* \to x^*)^* \Cup (z^* \to x^*)^*) = x$. -/
theorem cup_bCompl_imp_bCompl_cup {X : Type*} [InvolutiveBEAlgebra X]
    (h : SatisfiesIOM X) (x y z : X) :
    cup x (cup (bCompl (imp (bCompl y) (bCompl x))) (bCompl (imp (bCompl z) (bCompl x)))) = x := by
  apply bCompl_injective
  rw [bCompl_cup, bCompl_cup, bCompl_bCompl, bCompl_bCompl]
  exact cap_imp_cap_imp_self h (bCompl x) (bCompl y) (bCompl z)

/-- `Proposition \ref{gqw-30-10}(7)`: under `(IOM)`, $(x \Cup y) \to (x \to y)^* = y^*$. -/
theorem cup_imp_bCompl_imp {X : Type*} [InvolutiveBEAlgebra X]
    (h : SatisfiesIOM X) (x y : X) :
    imp (cup x y) (bCompl (imp x y)) = bCompl y := by
  have hiom' : SatisfiesIOM' X := ((involutiveBE_iom_tfae X).out 1 2).mp h
  have h1 := congrArg bCompl (hiom' y x)
  rw [bCompl_cap, cup_def, bCompl_imp_bCompl y (imp x y), ← cup_def x y] at h1
  exact h1

/-- `Theorem \ref{gqw-60}` (construction from `(IOM)`): an involutive BE algebra satisfying `(IOM)`
is an implicative-orthomodular algebra. -/
@[instance_reducible]
def ImplicativeOrthomodularAlgebra.ofSatisfiesIOM {X : Type*} (A : InvolutiveBEAlgebra X)
    (h : SatisfiesIOM X) : ImplicativeOrthomodularAlgebra X where
  toInvolutiveBEAlgebra := A
  imp_cap_cap_right x y z := by
    have hcz : cap z x = bCompl (imp x (bCompl (imp x z))) := by
      rw [cap_def, bCompl_imp_bCompl, imp_bCompl_comm]
    have h3 : imp x (bCompl (cup (bCompl y) (imp x (bCompl (imp x z))))) =
        imp x (bCompl (imp x (cup (bCompl (imp x y)) (bCompl (imp x z))))) := by
      have h3' := imp_odot_cup x (bCompl y) (bCompl (imp x z))
      rw [bCompl_imp_bCompl y x] at h3'
      rw [← h3']
    have hxy : bCompl (imp x y) = bCompl (imp (bCompl y) (bCompl x)) := by
      rw [bCompl_imp_bCompl]
    have hxz : bCompl (imp x z) = bCompl (imp (bCompl z) (bCompl x)) := by
      rw [bCompl_imp_bCompl]
    calc
      imp x (cap y (cap z x))
        = imp x (bCompl (cup (bCompl y) (bCompl (cap z x)))) := by
          rw [cap_eq_bCompl_cup_bCompl]
      _ = imp x (bCompl (cup (bCompl y) (imp x (bCompl (imp x z))))) := by
          rw [hcz, bCompl_bCompl]
      _ = imp x (bCompl (imp x (cup (bCompl (imp x y)) (bCompl (imp x z))))) := h3
      _ = imp (cup x (cup (bCompl (imp x y)) (bCompl (imp x z))))
            (bCompl (imp x (cup (bCompl (imp x y)) (bCompl (imp x z))))) := by
          have harg : cup x (cup (bCompl (imp x y)) (bCompl (imp x z))) = x := by
            have h4 := cup_bCompl_imp_bCompl_cup h x y z
            rwa [bCompl_imp_bCompl y x, bCompl_imp_bCompl z x] at h4
          rw [harg]
      _ = bCompl (cup (bCompl (imp x y)) (bCompl (imp x z))) :=
          cup_imp_bCompl_imp h x (cup (bCompl (imp x y)) (bCompl (imp x z)))
      _ = cap (imp x y) (imp x z) := (cap_eq_bCompl_cup_bCompl _ _).symm

/-- `Theorem \ref{gqw-60}` (construction from `(IOM')`): an involutive BE algebra satisfying
`(IOM')` is an implicative-orthomodular algebra. -/
@[instance_reducible]
def ImplicativeOrthomodularAlgebra.ofSatisfiesIOM' {X : Type*} (A : InvolutiveBEAlgebra X)
    (h : SatisfiesIOM' X) : ImplicativeOrthomodularAlgebra X :=
  ofSatisfiesIOM A (((involutiveBE_iom_tfae X).out 2 1).mp h)

/-- `Theorem \ref{gqw-60}` (construction from `(IOM'')`): an involutive BE algebra satisfying
`(IOM'')` is an implicative-orthomodular algebra. -/
@[instance_reducible]
def ImplicativeOrthomodularAlgebra.ofSatisfiesIOM'' {X : Type*} (A : InvolutiveBEAlgebra X)
    (h : SatisfiesIOM'' X) : ImplicativeOrthomodularAlgebra X :=
  ofSatisfiesIOM A (((involutiveBE_iom_tfae X).out 3 1).mp h)

/-- `Theorem \ref{gqw-60}`: an involutive BE algebra admits an implicative-orthomodular algebra
structure sharing its underlying involutive BE structure if and only if it satisfies `(IOM)`. -/
theorem iom_iff_satisfiesIOM (X : Type*) [A : InvolutiveBEAlgebra X] :
    (∃ I : ImplicativeOrthomodularAlgebra X, I.toInvolutiveBEAlgebra = A) ↔ SatisfiesIOM X := by
  refine ⟨?_, fun h ↦ ⟨ImplicativeOrthomodularAlgebra.ofSatisfiesIOM A h, rfl⟩⟩
  rintro ⟨I, rfl⟩
  exact @ImplicativeOrthomodularAlgebra.satisfiesIOM X I

end IOMCharacterizations

section IOMProperties

namespace ImplicativeOrthomodularAlgebra

variable {X : Type*} [A : ImplicativeOrthomodularAlgebra X]

/-- `Proposition \ref{gqw-50}(1)`: $(x \to y) \Cup y = x \to y$. -/
lemma imp_cup_right (x y : X) : cup (imp x y) y = imp x y := by
  have hy : leQ y (imp x y) := (leQ_iff _ _).mpr (A.satisfiesIOM' X y x).symm
  exact (cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) hy).1

/-- `Proposition \ref{gqw-50}(2)`: $(x \to y) \to (y \Cap x) = x$. -/
lemma imp_imp_cap_comm (x y : X) : imp (imp x y) (cap y x) = x := by
  have h1 : cap y x = bCompl (imp (imp x y) (bCompl x)) := cap_eq_bCompl_imp_imp y x
  calc
    imp (imp x y) (cap y x)
      = imp (imp x y) (bCompl (imp (imp x y) (bCompl x))) := by rw [h1]
    _ = imp (imp (imp x y) (bCompl x)) (bCompl (imp x y)) := imp_bCompl_comm _ _
    _ = imp (imp x (bCompl (imp x y))) (bCompl (imp x y)) := by rw [imp_bCompl_comm x (imp x y)]
    _ = cup x (bCompl (imp x y)) := (cup_def _ _).symm
    _ = x := A.satisfiesIOM'' X x y

/-- `Proposition \ref{gqw-50}(3)`: $x \to (y \Cap x) = x \to y$. -/
lemma imp_cap_right (x y : X) : imp x (cap y x) = imp x y := by
  have h := A.imp_cap_cap_right x y x
  rwa [cap_self, BEAlgebra.imp_self, cap_one] at h

/-- `Proposition \ref{gqw-50}(4)` (repaired): if $x \le_Q y$, then
$(z \to y) \Cup (z \to x) = z \to y$. -/
lemma imp_cup_imp_of_leQ {x y : X} (hxy : leQ x y) (z : X) :
    cup (imp z y) (imp z x) = imp z y := by
  have hzy : leQ (imp z x) (imp z y) :=
    (imp_anti_left_and_mono_right_leQ (A.satisfiesIOM X) hxy z).2
  exact (cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) hzy).1

/-- `Proposition \ref{gqw-50}(5)`: $(x \to y)^* \Cap x = (x \to y)^*$. -/
lemma bCompl_imp_cap_left (x y : X) : cap (bCompl (imp x y)) x = bCompl (imp x y) := by
  have h1 : leQ (bCompl x) (imp x y) := by
    rw [leQ_iff]
    have h := A.satisfiesIOM X (bCompl x) y
    rwa [bCompl_bCompl, eq_comm] at h
  have h2 := (cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) h1).2
  rw [bCompl_bCompl, leQ_iff] at h2
  exact h2.symm

/-- `Proposition \ref{gqw-50}(6)`: $x \le y \iff y \Cap x = x$. -/
lemma le_iff_cap_comm_eq (x y : X) : x ≤ y ↔ cap y x = x := by
  constructor
  · intro hxy
    rw [cap_eq_bCompl_imp_imp, (le_iff_imp_eq_one x y).mp hxy, one_imp, bCompl_bCompl]
  · intro hcap
    rw [← hcap]
    exact cap_le_left y x

/-- `Proposition \ref{gqw-50}(7)`: $x \le_Q y$ and $y \le x$ imply $x = y$. -/
lemma eq_of_leQ_of_le {x y : X} (h1 : leQ x y) (h2 : y ≤ x) : x = y := by
  have hcap : cap x y = y := (le_iff_cap_comm_eq y x).mp h2
  rw [(leQ_iff x y).mp h1, hcap]

/-- `Proposition \ref{gqw-50}(8)` / `Proposition \ref{gqw-50-10}(4)`:
$x \Cap y \le_Q y \le_Q x \Cup y$. -/
lemma cap_leQ_right_and_right_leQ_cup (x y : X) :
    leQ (cap x y) y ∧ leQ y (cup x y) := by
  have hcup : cup (cup (bCompl x) (bCompl y)) (bCompl y) = cup (bCompl x) (bCompl y) := by
    rw [cup_def (bCompl x) (bCompl y)]
    exact imp_cup_right (imp (bCompl x) (bCompl y)) (bCompl y)
  refine ⟨?_, ?_⟩
  · rw [leQ_iff]
    apply bCompl_injective
    rw [bCompl_cap (cap x y) y, bCompl_cap x y]
    exact hcup.symm
  · rw [leQ_iff]
    apply bCompl_injective
    rw [bCompl_cap, bCompl_cup]
    exact ((cap_cup_right_and_cup_cap_right (A.satisfiesIOM X) (bCompl y) (bCompl x)).2).symm

/-- `Proposition \ref{gqw-50}(9)`: $(x \Cup y) \to y = x \to y$. -/
lemma cup_imp_right (x y : X) : imp (cup x y) y = imp x y := by
  calc
    imp (cup x y) y
      = imp (bCompl y) (bCompl (cup x y)) := (bCompl_imp_bCompl _ _).symm
    _ = imp (bCompl y) (cap (bCompl x) (bCompl y)) := by rw [bCompl_cup]
    _ = imp (bCompl y) (bCompl x) := imp_cap_right (bCompl y) (bCompl x)
    _ = imp x y := bCompl_imp_bCompl _ _

/-- `Proposition \ref{gqw-50-10}(10)`: $(z \Cap x) \to (y \Cap x) = (z \Cap x) \to y$. -/
lemma cap_imp_cap_right (x y z : X) : imp (cap z x) (cap y x) = imp (cap z x) y := by
  rw [cap_imp, imp_cap_right x y, ← cap_imp]

/-- `Proposition \ref{gqw-50-10}(7)`: $\le_Q$ is transitive in an IOM algebra. -/
lemma leQ_trans {x y z : X} (hxy : leQ x y) (hyz : leQ y z) : leQ x z := by
  have hyx' : leQ (bCompl y) (bCompl x) :=
    (cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) hxy).2
  have hzy' : leQ (bCompl z) (bCompl y) :=
    (cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) hyz).2
  have h1 : leQ (cup (bCompl y) (bCompl z)) (cup (bCompl x) (bCompl z)) :=
    (cap_mono_left_and_cup_mono_left_leQ (A.satisfiesIOM X) hyx' (bCompl z)).2
  rw [(cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) hzy').1] at h1
  have h2 := (cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) h1).2
  rw [bCompl_bCompl, ← cap_eq_bCompl_cup_bCompl] at h2
  have himp : imp y (cap x z) = imp y x := by
    rw [(leQ_iff y z).mp hyz, cap_imp_cap_right z x y]
  exact (leQ_iff x z).mpr (eq_of_leQ_of_imp_eq h2 hxy himp).symm

/-- `Proposition \ref{gqw-50}(10)`: $x \Cap y \le_Q x \to y$ and $y \Cap x \le_Q x \to y$. -/
lemma cap_leQ_imp (x y : X) :
    leQ (cap x y) (imp x y) ∧ leQ (cap y x) (imp x y) := by
  have hy_imp : leQ y (imp x y) := (leQ_iff _ _).mpr (A.satisfiesIOM' X y x).symm
  have h1 : leQ (bCompl (imp x y)) (imp (imp x y) (bCompl x)) := by
    rw [leQ_iff]
    have h := A.satisfiesIOM X (bCompl (imp x y)) (bCompl x)
    rwa [bCompl_bCompl, eq_comm] at h
  have h2 := (cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) h1).2
  rw [bCompl_bCompl, ← cap_eq_bCompl_imp_imp y x] at h2
  exact ⟨leQ_trans (cap_leQ_right_and_right_leQ_cup x y).1 hy_imp, h2⟩

/-- `Proposition \ref{gqw-50-10}(1)`: $(x \Cap y) \Cap y = x \Cap y$. -/
lemma cap_cap_self_right (x y : X) : cap (cap x y) y = cap x y :=
  ((leQ_iff _ _).mp (cap_leQ_right_and_right_leQ_cup x y).1).symm

/-- `Proposition \ref{gqw-50-10}(2)`: $x \Cup (y \Cap x) = x$. -/
lemma cup_cap_right (x y : X) : cup x (cap y x) = x :=
  (cap_cup_right_and_cup_cap_right (A.satisfiesIOM X) x y).2

/-- `Proposition \ref{gqw-50-10}(3)`: $x \Cap (y \Cup x) = x$. -/
lemma cap_cup_right (x y : X) : cap x (cup y x) = x :=
  (cap_cup_right_and_cup_cap_right (A.satisfiesIOM X) x y).1

/-- Helper: in an IOM algebra, $a \le_Q u$ implies $a \Cap (u \Cap v) = a \Cap v$. -/
lemma cap_cap_eq_of_leQ {a u v : X} (hau : leQ a u) : cap a (cap u v) = cap a v := by
  have h1 : leQ (cap a (cap u v)) v :=
    leQ_trans (cap_leQ_right_and_right_leQ_cup a (cap u v)).1
      (cap_leQ_right_and_right_leQ_cup u v).1
  have h2 : leQ (cap a v) v := (cap_leQ_right_and_right_leQ_cup a v).1
  have hanti : leQ (imp v a) (imp v u) :=
    (imp_anti_left_and_mono_right_leQ (A.satisfiesIOM X) hau v).2
  have himp : imp v (cap a (cap u v)) = imp v (cap a v) := by
    rw [A.imp_cap_cap_right v a u, ← (leQ_iff (imp v a) (imp v u)).mp hanti, imp_cap_right v a]
  exact eq_of_leQ_of_imp_eq h1 h2 himp

/-- `Proposition \ref{gqw-50-10}(5)`: $(x \Cap y) \Cap (y \Cap z) = (x \Cap y) \Cap z$. -/
lemma cap_cap_cap_right (x y z : X) : cap (cap x y) (cap y z) = cap (cap x y) z :=
  cap_cap_eq_of_leQ (cap_leQ_right_and_right_leQ_cup x y).1

/-- `Proposition \ref{gqw-50-10}(6)`: $(x \Cup y) \Cup (y \Cup z) = (x \Cup y) \Cup z$. -/
lemma cup_cup_cup_right (x y z : X) : cup (cup x y) (cup y z) = cup (cup x y) z := by
  apply bCompl_injective
  rw [bCompl_cup, bCompl_cup, bCompl_cup, bCompl_cup, bCompl_cup]
  exact cap_cap_cap_right (bCompl x) (bCompl y) (bCompl z)

/-- `Proposition \ref{gqw-50-10}(8)`: $(x \to y) \Cup (x \to (z \Cap y)) = x \to y$. -/
lemma imp_cup_imp_cap (x y z : X) : cup (imp x y) (imp x (cap z y)) = imp x y :=
  imp_cup_imp_of_leQ (cap_leQ_right_and_right_leQ_cup z y).1 x

/-- `Proposition \ref{gqw-50-10}(9)`: $(x \to y) \Cup ((z \to x) \to y) = x \to y$. -/
lemma imp_cup_imp_imp (x y z : X) : cup (imp x y) (imp (imp z x) y) = imp x y := by
  have hx : leQ x (imp z x) := (leQ_iff _ _).mpr (A.satisfiesIOM' X x z).symm
  have h : leQ (imp (imp z x) y) (imp x y) :=
    (imp_anti_left_and_mono_right_leQ (A.satisfiesIOM X) hx y).1
  exact (cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) h).1

/-- `Proposition \ref{gqw-50-10}(11)`:
$z \Cap ((y^* \to z) \Cap (x^* \to y)) = z \Cap (x^* \to y)$. -/
lemma cap_bCompl_imp_cap (x y z : X) :
    cap z (cap (imp (bCompl y) z) (imp (bCompl x) y)) = cap z (imp (bCompl x) y) :=
  cap_cap_eq_of_leQ ((leQ_iff _ _).mpr (A.satisfiesIOM' X z (bCompl y)).symm)

/-- `Proposition \ref{gqw-50-10}(12)`: $x \Cup (x \to y)^* = x$. -/
lemma cup_bCompl_imp (x y : X) : cup x (bCompl (imp x y)) = x :=
  A.satisfiesIOM'' X x y

/-- `Proposition \ref{gqw-50-10}(13)`: $(z \Cup x) \to (y \Cup x) = z \to (y \Cup x)$. -/
lemma cup_imp_cup_right (x y z : X) : imp (cup z x) (cup y x) = imp z (cup y x) := by
  calc
    imp (cup z x) (cup y x)
      = imp (bCompl (cup y x)) (bCompl (cup z x)) := (bCompl_imp_bCompl _ _).symm
    _ = imp (cap (bCompl y) (bCompl x)) (cap (bCompl z) (bCompl x)) := by
        rw [bCompl_cup, bCompl_cup]
    _ = imp (cap (bCompl y) (bCompl x)) (bCompl z) :=
        cap_imp_cap_right (bCompl x) (bCompl z) (bCompl y)
    _ = imp z (bCompl (cap (bCompl y) (bCompl x))) := imp_bCompl_comm _ _
    _ = imp z (cup y x) := by rw [← cup_eq_bCompl_cap_bCompl]

end ImplicativeOrthomodularAlgebra

/-- Counterexample showing that the unrestricted print of `Proposition \ref{gqw-50}(4)`
(`(z → y) ⊔ (z → x) = z → y`) fails on `Bool` (which is an IOM algebra). -/
theorem not_gqw_50_4_unrestricted :
    ∃ x y z : Bool, cup (imp z y) (imp z x) ≠ imp z y := by
  refine ⟨true, false, true, ?_⟩
  simp only [cup_def]
  decide

end IOMProperties

section Theorems80To160

/-- `Theorem \ref{gqw-80}`: an involutive BE algebra admits an implicative-orthomodular algebra
structure sharing its underlying involutive BE structure if and only if it satisfies `(QW2')`:
$x \to (y \Cap (x \to z)^*) = (x \to y) \Cap (x \to (x \to z)^*)$. -/
theorem iom_iff_satisfiesQW2' (X : Type*) [A : InvolutiveBEAlgebra X] :
    (∃ I : ImplicativeOrthomodularAlgebra X, I.toInvolutiveBEAlgebra = A) ↔ SatisfiesQW2' X := by
  rw [iom_iff_satisfiesIOM]
  constructor
  · intro hiom
    let I : ImplicativeOrthomodularAlgebra X :=
      ImplicativeOrthomodularAlgebra.ofSatisfiesIOM A hiom
    intro x y z
    calc
      imp x (cap y (bCompl (imp x z)))
        = imp x (cap y (bCompl (imp x (cap z x)))) := by
          rw [@ImplicativeOrthomodularAlgebra.imp_cap_right X I x z]
      _ = imp x (cap y (cap (bCompl (imp x z)) x)) := by
          rw [cap_eq_bCompl_imp_imp z x, cap_eq_bCompl_imp_imp (bCompl (imp x z)) x]
          congr 3
          rw [← imp_bCompl_comm x (imp x z)]
          exact imp_bCompl_comm x (imp x (bCompl (imp x z)))
      _ = cap (imp x y) (imp x (bCompl (imp x z))) :=
          I.imp_cap_cap_right x y (bCompl (imp x z))
  · intro hqw2'
    have hstar : ∀ x y : X, imp x (cap y x) = imp x y := by
      intro x y
      have h := hqw2' x y 0
      rw [← bCompl_def, bCompl_bCompl, BEAlgebra.imp_self, cap_one] at h
      exact h
    have hqw2 : ∀ x y z : X, imp x (cap y (cap z x)) = cap (imp x y) (imp x z) := by
      intro x y z
      have hcz : cap z x = bCompl (imp x (bCompl (imp x z))) := by
        rw [cap_def, bCompl_imp_bCompl, imp_bCompl_comm]
      calc
        imp x (cap y (cap z x))
          = imp x (cap y (bCompl (imp x (bCompl (imp x z))))) := by rw [hcz]
        _ = cap (imp x y) (imp x (bCompl (imp x (bCompl (imp x z))))) :=
            hqw2' x y (bCompl (imp x z))
        _ = cap (imp x y) (imp x (cap z x)) := by rw [← hcz]
        _ = cap (imp x y) (imp x z) := by rw [hstar x z]
    let I : ImplicativeOrthomodularAlgebra X :=
      { toInvolutiveBEAlgebra := A, imp_cap_cap_right := hqw2 }
    exact @ImplicativeOrthomodularAlgebra.satisfiesIOM X I

/-- `Theorem \ref{gqw-90}` (direction 1): an implicative-orthomodular algebra satisfying `(QW3)`
(i.e., a meta-Wajsberg algebra) is a quantum-Wajsberg algebra. -/
@[instance_reducible]
def ImplicativeOrthomodularAlgebra.toQuantumWajsbergAlgebraOfMetaWajsberg {X : Type*}
    (A : ImplicativeOrthomodularAlgebra X) (h : SatisfiesQW3 X) : QuantumWajsbergAlgebra X where
  toInvolutiveBEAlgebra := A.toInvolutiveBEAlgebra
  imp_cap_cap x y z := by
    have hqw1 : imp x (cap x y) = imp x y := by
      have hqw3 : imp (cap y x) (cap x y) = 1 := h y x
      have h1 : imp (imp x y) (imp x (cap x y)) = 1 := by
        calc
          imp (imp x y) (imp x (cap x y))
            = imp (imp (bCompl y) (bCompl x)) (imp (bCompl (cap x y)) (bCompl x)) := by
              rw [← bCompl_imp_bCompl y x, ← bCompl_imp_bCompl (cap x y) x]
          _ = imp (bCompl (cap x y)) (imp (imp (bCompl y) (bCompl x)) (bCompl x)) :=
              imp_left_comm _ _ _
          _ = imp (bCompl (cap x y)) (bCompl (cap y x)) := by rw [cap_def y x, bCompl_bCompl]
          _ = imp (cap y x) (cap x y) := bCompl_imp_bCompl _ _
          _ = 1 := hqw3
      have hle1 : imp x y ≤ imp x (cap x y) := (le_iff_imp_eq_one _ _).mpr h1
      have hle2 : leQ (imp x (cap x y)) (imp x y) :=
        (imp_anti_left_and_mono_right_leQ (A.satisfiesIOM X)
          (@ImplicativeOrthomodularAlgebra.cap_leQ_right_and_right_leQ_cup X A x y).1 x).2
      exact @ImplicativeOrthomodularAlgebra.eq_of_leQ_of_le X A _ _ hle2 hle1
    rw [A.imp_cap_cap_right x (cap x y) z, hqw1]

/-- `Theorem \ref{gqw-90}`: an implicative-orthomodular algebra is a quantum-Wajsberg algebra if
and only if it is a meta-Wajsberg algebra. -/
theorem iom_qw_iff_metaWajsberg (X : Type*) [A : ImplicativeOrthomodularAlgebra X] :
    (∃ Q : QuantumWajsbergAlgebra X, Q.toInvolutiveBEAlgebra = A.toInvolutiveBEAlgebra) ↔
      SatisfiesQW3 X := by
  constructor
  · rintro ⟨Q, hQ⟩
    let M : MetaWajsbergAlgebra X := QuantumWajsbergAlgebra.toMetaWajsbergAlgebra Q
    intro x y
    have h := M.cap_imp_cap_comm x y
    have hinv : M.toInvolutiveBEAlgebra = A.toInvolutiveBEAlgebra := hQ
    change @imp X M.toBEAlgebra (@cap X M.toInvolutiveBEAlgebra x y)
      (@cap X M.toInvolutiveBEAlgebra y x) = @One.one X M.toOne at h
    rw [hinv] at h
    exact h
  · intro h
    exact ⟨ImplicativeOrthomodularAlgebra.toQuantumWajsbergAlgebraOfMetaWajsberg A h, rfl⟩

/-- `Lemma \ref{gqw-110}(1)`: in an involutive implicative BE algebra, $x^* \to x = x$ and
$x \to x^* = x^*$. -/
lemma involutive_pimpl_bCompl_imp_self {X : Type*} [InvolutiveBEAlgebra X]
    (h : SatisfiesPimpl X) (x : X) :
    imp (bCompl x) x = x ∧ imp x (bCompl x) = bCompl x := by
  have h1 : imp (bCompl x) x = x := by
    rw [bCompl_def]
    exact h x 0
  have h2 : imp (bCompl (bCompl x)) (bCompl x) = bCompl x := by
    rw [bCompl_def]
    exact h (bCompl x) 0
  rw [bCompl_bCompl] at h2
  exact ⟨h1, h2⟩

/-- `Lemma \ref{gqw-110}(2)`: in an involutive implicative BE algebra,
$x \to (x \to y) = x \to y$. -/
lemma involutive_pimpl_imp_imp {X : Type*} [InvolutiveBEAlgebra X]
    (h : SatisfiesPimpl X) (x y : X) :
    imp x (imp x y) = imp x y := by
  calc
    imp x (imp x y)
      = imp x (imp (bCompl y) (bCompl x)) := by rw [bCompl_imp_bCompl]
    _ = imp (bCompl y) (imp x (bCompl x)) := imp_left_comm _ _ _
    _ = imp (bCompl y) (bCompl x) := by rw [(involutive_pimpl_bCompl_imp_self h x).2]
    _ = imp x y := bCompl_imp_bCompl _ _

/-- `Lemma \ref{gqw-110}(3)`: in an involutive implicative BE algebra,
$x \to (y \to x)^* = x^*$. -/
lemma involutive_pimpl_imp_bCompl_imp {X : Type*} [InvolutiveBEAlgebra X]
    (h : SatisfiesPimpl X) (x y : X) :
    imp x (bCompl (imp y x)) = bCompl x := by
  rw [imp_bCompl_comm, ← bCompl_imp_bCompl x y]
  exact h (bCompl x) (bCompl y)

/-- `Lemma \ref{gqw-110}(4)`: in an involutive implicative BE algebra,
$x \to (y \to x^*) = y \to x^*$. -/
lemma involutive_pimpl_imp_imp_bCompl {X : Type*} [InvolutiveBEAlgebra X]
    (h : SatisfiesPimpl X) (x y : X) :
    imp x (imp y (bCompl x)) = imp y (bCompl x) := by
  rw [imp_left_comm, (involutive_pimpl_bCompl_imp_self h x).2]

/-- `Lemma \ref{gqw-110}(5)`: in an involutive implicative BE algebra,
$(y \to x^*) \to x = x$. -/
lemma involutive_pimpl_imp_bCompl_imp_self {X : Type*} [InvolutiveBEAlgebra X]
    (h : SatisfiesPimpl X) (x y : X) :
    imp (imp y (bCompl x)) x = x := by
  conv_lhs => rhs; rw [← bCompl_bCompl x]
  rw [imp_bCompl_comm, involutive_pimpl_imp_bCompl_imp h, bCompl_bCompl]

/-- `Theorem \ref{gqw-120}`: an implicative-orthomodular algebra satisfying `(Pimpl)` (i.e., an
implicative-orthomodular lattice) is a quantum-Wajsberg algebra. -/
@[instance_reducible]
def ImplicativeOrthomodularAlgebra.toQuantumWajsbergAlgebraOfPimpl {X : Type*}
    (A : ImplicativeOrthomodularAlgebra X) (h : SatisfiesPimpl X) : QuantumWajsbergAlgebra X where
  toInvolutiveBEAlgebra := A.toInvolutiveBEAlgebra
  imp_cap_cap x y z := by
    have hqw1_compl : ∀ u v : X, imp u (cap u (bCompl v)) = imp u (bCompl v) := by
      intro u v
      have hp1 : bCompl (imp u (bCompl (imp (bCompl u) v))) = u := by
        rw [imp_bCompl_comm u (imp (bCompl u) v), h (bCompl u) v, bCompl_bCompl]
      calc
        imp u (cap u (bCompl v))
          = imp (bCompl (imp u (bCompl (imp (bCompl u) v)))) (bCompl (cup (bCompl u) v)) := by
            rw [hp1, cap_eq_bCompl_cup_bCompl, bCompl_bCompl]
        _ = imp u (imp (imp (bCompl u) v) (bCompl (cup (bCompl u) v))) := by
            rw [bCompl_imp_imp, bCompl_bCompl]
        _ = imp u (imp (imp (imp (bCompl u) v) v) (bCompl (imp (bCompl u) v))) := by
            rw [cup_def (bCompl u) v, imp_bCompl_comm (imp (bCompl u) v) (imp (imp (bCompl u) v) v)]
        _ = imp u (imp (imp (bCompl v) (bCompl (imp (bCompl u) v)))
              (bCompl (imp (bCompl u) v))) := by
            rw [← bCompl_imp_bCompl v (imp (bCompl u) v)]
        _ = imp u (cup (bCompl v) (bCompl (imp (bCompl u) v))) := by rw [← cup_def]
        _ = imp u (bCompl (cap v (imp (bCompl u) v))) := by rw [← bCompl_cap]
        _ = imp u (bCompl v) := by rw [A.satisfiesIOM' X v (bCompl u)]
    have hqw1 : ∀ u v : X, imp u (cap u v) = imp u v := by
      intro u v
      have h2 := hqw1_compl u (bCompl v)
      rwa [bCompl_bCompl] at h2
    rw [A.imp_cap_cap_right x (cap x y) z, hqw1 x y]

/-- Transport `SatisfiesPimpl` along an equality of underlying `InvolutiveBEAlgebra` structures. -/
lemma satisfiesPimpl_of_toInvolutiveBEAlgebra_eq {X : Type*} {I₁ I₂ : InvolutiveBEAlgebra X}
    (hI : I₁ = I₂) (h : @SatisfiesPimpl X I₁.toBEAlgebra) : @SatisfiesPimpl X I₂.toBEAlgebra := by
  subst hI
  exact h

/-- `Corollary \ref{gqw-130}`: if an involutive BE algebra is implicative, then
quantum-Wajsberg algebra structures and implicative-orthomodular algebra structures coincide. -/
def equivQuantumWajsbergIOMOfPimpl (X : Type*) [InvolutiveBEAlgebra X] (h : SatisfiesPimpl X) :
    { Q : QuantumWajsbergAlgebra X //
      Q.toInvolutiveBEAlgebra = ‹InvolutiveBEAlgebra X› } ≃
    { I : ImplicativeOrthomodularAlgebra X //
      I.toInvolutiveBEAlgebra = ‹InvolutiveBEAlgebra X› } where
  toFun Q := ⟨QuantumWajsbergAlgebra.toImplicativeOrthomodularAlgebra Q.1, Q.2⟩
  invFun I :=
    ⟨@ImplicativeOrthomodularAlgebra.toQuantumWajsbergAlgebraOfPimpl X I.1
      (satisfiesPimpl_of_toInvolutiveBEAlgebra_eq I.2.symm h), I.2⟩
  left_inv _ := Subtype.ext (QuantumWajsbergAlgebra.ext rfl rfl (fun _ _ ↦ rfl))
  right_inv _ := Subtype.ext (ImplicativeOrthomodularAlgebra.ext rfl rfl (fun _ _ ↦ rfl))

/-- `Corollary \ref{gqw-130-10}`: an implicative-orthomodular algebra satisfying `(Pimpl)` is
both a pre-Wajsberg algebra and a meta-Wajsberg algebra. -/
@[instance_reducible]
def ImplicativeOrthomodularAlgebra.toPreWajsbergAlgebraOfPimpl {X : Type*}
    (A : ImplicativeOrthomodularAlgebra X) (h : SatisfiesPimpl X) : PreWajsbergAlgebra X :=
  QuantumWajsbergAlgebra.toPreWajsbergAlgebra
    (ImplicativeOrthomodularAlgebra.toQuantumWajsbergAlgebraOfPimpl A h)

/-- `Corollary \ref{gqw-130-10}` (meta-Wajsberg part). -/
@[instance_reducible]
def ImplicativeOrthomodularAlgebra.toMetaWajsbergAlgebraOfPimpl {X : Type*}
    (A : ImplicativeOrthomodularAlgebra X) (h : SatisfiesPimpl X) : MetaWajsbergAlgebra X :=
  QuantumWajsbergAlgebra.toMetaWajsbergAlgebra
    (ImplicativeOrthomodularAlgebra.toQuantumWajsbergAlgebraOfPimpl A h)

/-- `Theorem \ref{gqw-140}`: a pre-Wajsberg algebra satisfying `(Pimpl)` is an
implicative-orthomodular algebra. -/
@[instance_reducible]
def PreWajsbergAlgebra.toImplicativeOrthomodularAlgebraOfPimpl {X : Type*}
    (A : PreWajsbergAlgebra X) (h : SatisfiesPimpl X) : ImplicativeOrthomodularAlgebra X :=
  ImplicativeOrthomodularAlgebra.ofSatisfiesIOM'' A.toInvolutiveBEAlgebra (by
    have hqw1 : ∀ u v : X,
        imp u (bCompl (imp (imp (bCompl u) (bCompl v)) (bCompl v))) = imp u v := by
      intro u v
      rw [← cap_def]
      exact A.imp_cap_left u v
    have hstep1 : ∀ u v : X, imp u (bCompl (imp v (bCompl (imp v u)))) = imp u v := by
      intro u v
      have h1 := hqw1 u v
      rwa [bCompl_imp_bCompl u v, imp_bCompl_comm (imp v u) v] at h1
    have hstep2 : ∀ u v : X,
        imp u (bCompl (imp u (bCompl (imp v (bCompl u))))) = imp v (bCompl u) := by
      intro u v
      have h1 := hstep1 u (imp v (bCompl u))
      rw [involutive_pimpl_imp_bCompl_imp_self h u v,
        imp_bCompl_comm (imp v (bCompl u)) u,
        involutive_pimpl_imp_imp_bCompl h u v] at h1
      exact h1
    have hstep3 : ∀ x y : X, cup x (bCompl (imp x (bCompl y))) = x := by
      intro x y
      have h1 := hstep2 (imp x (bCompl y)) (bCompl x)
      rw [bCompl_imp_bCompl x (imp x (bCompl y)), h x (bCompl y),
        imp_bCompl_comm (imp x (bCompl y)) x,
        imp_bCompl_comm (imp x (bCompl y)) (imp x (bCompl (imp x (bCompl y)))),
        ← cup_def x (bCompl (imp x (bCompl y)))] at h1
      exact h1
    intro x y
    have h1 := hstep3 x (bCompl y)
    rwa [bCompl_bCompl] at h1)

/-- `Corollary \ref{gqw-160}`: if an involutive BE algebra is implicative, then
implicative-orthomodular algebra structures and pre-Wajsberg algebra structures coincide. -/
def equivIOMPreWajsbergOfPimpl (X : Type*) [InvolutiveBEAlgebra X] (h : SatisfiesPimpl X) :
    { I : ImplicativeOrthomodularAlgebra X //
      I.toInvolutiveBEAlgebra = ‹InvolutiveBEAlgebra X› } ≃
    { P : PreWajsbergAlgebra X //
      P.toInvolutiveBEAlgebra = ‹InvolutiveBEAlgebra X› } where
  toFun I :=
    ⟨@ImplicativeOrthomodularAlgebra.toPreWajsbergAlgebraOfPimpl X I.1
      (satisfiesPimpl_of_toInvolutiveBEAlgebra_eq I.2.symm h), I.2⟩
  invFun P :=
    ⟨@PreWajsbergAlgebra.toImplicativeOrthomodularAlgebraOfPimpl X P.1
      (satisfiesPimpl_of_toInvolutiveBEAlgebra_eq P.2.symm h), P.2⟩
  left_inv _ := Subtype.ext (ImplicativeOrthomodularAlgebra.ext rfl rfl (fun _ _ ↦ rfl))
  right_inv _ := Subtype.ext (PreWajsbergAlgebra.ext rfl rfl (fun _ _ ↦ rfl))

/-- `Remark \ref{gqw-160-10}`: every `ImplicativeOrthomodularLattice` is canonically a
`QuantumWajsbergAlgebra`, a `PreWajsbergAlgebra`, and a `MetaWajsbergAlgebra`. -/
@[instance_reducible]
def ImplicativeOrthomodularLattice.toQuantumWajsbergAlgebra {X : Type*}
    (A : ImplicativeOrthomodularLattice X) : QuantumWajsbergAlgebra X :=
  ImplicativeOrthomodularAlgebra.toQuantumWajsbergAlgebraOfPimpl
    A.toImplicativeOrthomodularAlgebra A.imp_imp_eq_self

end Theorems80To160

section SeparatingExamples

/-- Six-element carrier `{0, a, b, c, d, 1}` used in Examples 3.12–3.15 (`\ref{gqw-170}`–
`\ref{gqw-200}`). -/
inductive SixElem : Type
  | zero | a | b | c | d | one
  deriving DecidableEq, Repr

instance : Fintype SixElem where
  elems := {.zero, .a, .b, .c, .d, .one}
  complete x := by cases x <;> decide

/-- Example 3.12 (`\ref{gqw-170}`): a 6-element quantum-Wajsberg algebra. -/
structure ExampleQW where
  /-- Underlying element of `{0, a, b, c, d, 1}`. -/
  val : SixElem
  deriving DecidableEq, Repr

instance : Fintype ExampleQW :=
  Fintype.ofEquiv SixElem ⟨ExampleQW.mk, ExampleQW.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Implication table for Example 3.12 (`\ref{gqw-170}`). -/
def exampleQWImp : ExampleQW → ExampleQW → ExampleQW
  | ⟨.zero⟩, _ => ⟨.one⟩
  | ⟨.a⟩, ⟨.zero⟩ => ⟨.d⟩
  | ⟨.a⟩, ⟨.b⟩ => ⟨.c⟩
  | ⟨.a⟩, _ => ⟨.one⟩
  | ⟨.b⟩, ⟨.zero⟩ => ⟨.c⟩
  | ⟨.b⟩, _ => ⟨.one⟩
  | ⟨.c⟩, ⟨.zero⟩ => ⟨.b⟩
  | ⟨.c⟩, ⟨.b⟩ => ⟨.a⟩
  | ⟨.c⟩, ⟨.d⟩ => ⟨.c⟩
  | ⟨.c⟩, _ => ⟨.one⟩
  | ⟨.d⟩, ⟨.zero⟩ => ⟨.a⟩
  | ⟨.d⟩, _ => ⟨.one⟩
  | ⟨.one⟩, y => y

/-- `Example \ref{gqw-170}`: `ExampleQW` is a `QuantumWajsbergAlgebra`. -/
instance ExampleQW.instQuantumWajsbergAlgebra : QuantumWajsbergAlgebra ExampleQW where
  one := ⟨.one⟩
  zero := ⟨.zero⟩
  le x y := exampleQWImp x y = ⟨.one⟩
  imp := exampleQWImp
  imp_self x := by revert x; decide
  imp_one x := by revert x; decide
  one_imp x := by revert x; decide
  imp_left_comm x y z := by revert x y z; decide
  le_iff_imp_eq_one _ _ := Iff.rfl
  zero_le x := by revert x; decide
  bCompl_bCompl x := by simp only [bCompl_def]; revert x; decide
  imp_cap_cap x y z := by simp only [cap_def, bCompl_def]; revert x y z; decide

/-- Example 3.13 (`\ref{gqw-180}`): a 6-element pre-Wajsberg algebra that is not an
implicative-orthomodular algebra (and hence not a quantum-Wajsberg algebra). -/
structure ExamplePreW where
  /-- Underlying element of `{0, a, b, c, d, 1}`. -/
  val : SixElem
  deriving DecidableEq, Repr

instance : Fintype ExamplePreW :=
  Fintype.ofEquiv SixElem ⟨ExamplePreW.mk, ExamplePreW.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Implication table for Example 3.13 (`\ref{gqw-180}`). -/
def examplePreWImp : ExamplePreW → ExamplePreW → ExamplePreW
  | ⟨.zero⟩, _ => ⟨.one⟩
  | ⟨.a⟩, ⟨.zero⟩ => ⟨.d⟩
  | ⟨.a⟩, ⟨.b⟩ => ⟨.c⟩
  | ⟨.a⟩, _ => ⟨.one⟩
  | ⟨.b⟩, ⟨.zero⟩ => ⟨.c⟩
  | ⟨.b⟩, _ => ⟨.one⟩
  | ⟨.c⟩, ⟨.zero⟩ => ⟨.b⟩
  | ⟨.c⟩, ⟨.b⟩ => ⟨.c⟩
  | ⟨.c⟩, ⟨.d⟩ => ⟨.c⟩
  | ⟨.c⟩, _ => ⟨.one⟩
  | ⟨.d⟩, ⟨.zero⟩ => ⟨.a⟩
  | ⟨.d⟩, _ => ⟨.one⟩
  | ⟨.one⟩, y => y

/-- `Example \ref{gqw-180}`: `ExamplePreW` is a `PreWajsbergAlgebra`. -/
instance ExamplePreW.instPreWajsbergAlgebra : PreWajsbergAlgebra ExamplePreW where
  one := ⟨.one⟩
  zero := ⟨.zero⟩
  le x y := examplePreWImp x y = ⟨.one⟩
  imp := examplePreWImp
  imp_self x := by revert x; decide
  imp_one x := by revert x; decide
  one_imp x := by revert x; decide
  imp_left_comm x y z := by revert x y z; decide
  le_iff_imp_eq_one _ _ := Iff.rfl
  zero_le x := by revert x; decide
  bCompl_bCompl x := by simp only [bCompl_def]; revert x; decide
  imp_cap_left x y := by simp only [cap_def, bCompl_def]; revert x y; decide

/-- `Example \ref{gqw-180}`: `ExamplePreW` fails `(QW2)` at `(a, 0, b)` (`d ≠ b`). -/
theorem ExamplePreW.not_qw2 :
    imp (⟨.a⟩ : ExamplePreW) (cap ⟨.zero⟩ (cap ⟨.b⟩ ⟨.a⟩)) ≠
      cap (imp (⟨.a⟩ : ExamplePreW) ⟨.zero⟩) (imp ⟨.a⟩ ⟨.b⟩) := by
  simp only [cap_def, bCompl_def]
  decide

/-- `Example \ref{gqw-180}`: `ExamplePreW` is not an implicative-orthomodular algebra. -/
theorem ExamplePreW.not_iom :
    ¬ ∃ I : ImplicativeOrthomodularAlgebra ExamplePreW,
      I.toInvolutiveBEAlgebra = ExamplePreW.instPreWajsbergAlgebra.toInvolutiveBEAlgebra := by
  rintro ⟨I, hI⟩
  have h := I.imp_cap_cap_right ⟨.a⟩ ⟨.zero⟩ ⟨.b⟩
  change @imp ExamplePreW I.toBEAlgebra ⟨.a⟩
      (@cap ExamplePreW I.toInvolutiveBEAlgebra ⟨.zero⟩
        (@cap ExamplePreW I.toInvolutiveBEAlgebra ⟨.b⟩ ⟨.a⟩)) =
    @cap ExamplePreW I.toInvolutiveBEAlgebra (@imp ExamplePreW I.toBEAlgebra ⟨.a⟩ ⟨.zero⟩)
      (@imp ExamplePreW I.toBEAlgebra ⟨.a⟩ ⟨.b⟩) at h
  rw [hI] at h
  exact ExamplePreW.not_qw2 h

/-- Example 3.14 (`\ref{gqw-190}`): a 6-element implicative-orthomodular algebra that is neither
a pre-Wajsberg algebra nor a meta-Wajsberg algebra. -/
structure ExampleIOM where
  /-- Underlying element of `{0, a, b, c, d, 1}`. -/
  val : SixElem
  deriving DecidableEq, Repr

instance : Fintype ExampleIOM :=
  Fintype.ofEquiv SixElem ⟨ExampleIOM.mk, ExampleIOM.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Implication table for Example 3.14 (`\ref{gqw-190}`). -/
def exampleIOMImp : ExampleIOM → ExampleIOM → ExampleIOM
  | ⟨.zero⟩, _ => ⟨.one⟩
  | ⟨.a⟩, ⟨.zero⟩ => ⟨.d⟩
  | ⟨.a⟩, ⟨.d⟩ => ⟨.d⟩
  | ⟨.a⟩, _ => ⟨.one⟩
  | ⟨.b⟩, ⟨.zero⟩ => ⟨.c⟩
  | ⟨.b⟩, _ => ⟨.one⟩
  | ⟨.c⟩, ⟨.zero⟩ => ⟨.b⟩
  | ⟨.c⟩, _ => ⟨.one⟩
  | ⟨.d⟩, ⟨.zero⟩ => ⟨.a⟩
  | ⟨.d⟩, _ => ⟨.one⟩
  | ⟨.one⟩, y => y

/-- `Example \ref{gqw-190}`: `ExampleIOM` is an `ImplicativeOrthomodularAlgebra`. -/
instance ExampleIOM.instImplicativeOrthomodularAlgebra :
    ImplicativeOrthomodularAlgebra ExampleIOM where
  one := ⟨.one⟩
  zero := ⟨.zero⟩
  le x y := exampleIOMImp x y = ⟨.one⟩
  imp := exampleIOMImp
  imp_self x := by revert x; decide
  imp_one x := by revert x; decide
  one_imp x := by revert x; decide
  imp_left_comm x y z := by revert x y z; decide
  le_iff_imp_eq_one _ _ := Iff.rfl
  zero_le x := by revert x; decide
  bCompl_bCompl x := by simp only [bCompl_def]; revert x; decide
  imp_cap_cap_right x y z := by simp only [cap_def, bCompl_def]; revert x y z; decide

/-- `Example \ref{gqw-190}`: `ExampleIOM` fails `(QW1)` at `(d, a)` (`a ≠ 1`) and `(QW3)` at
`(a, d)` (`a ≠ 1`). -/
theorem ExampleIOM.not_qw1_and_not_qw3 :
    imp (⟨.d⟩ : ExampleIOM) (cap ⟨.d⟩ ⟨.a⟩) ≠ imp (⟨.d⟩ : ExampleIOM) ⟨.a⟩ ∧
      imp (cap (⟨.a⟩ : ExampleIOM) ⟨.d⟩) (cap ⟨.d⟩ ⟨.a⟩) ≠ 1 := by
  simp only [cap_def, bCompl_def]
  decide

/-- Example 3.15 (`\ref{gqw-200}`): a 6-element meta-Wajsberg algebra that is neither a
pre-Wajsberg algebra nor an implicative-orthomodular algebra. -/
structure ExampleMetaW where
  /-- Underlying element of `{0, a, b, c, d, 1}`. -/
  val : SixElem
  deriving DecidableEq, Repr

instance : Fintype ExampleMetaW :=
  Fintype.ofEquiv SixElem ⟨ExampleMetaW.mk, ExampleMetaW.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Implication table for Example 3.15 (`\ref{gqw-200}`). -/
def exampleMetaWImp : ExampleMetaW → ExampleMetaW → ExampleMetaW
  | ⟨.zero⟩, _ => ⟨.one⟩
  | ⟨.a⟩, ⟨.zero⟩ => ⟨.d⟩
  | ⟨.a⟩, ⟨.d⟩ => ⟨.d⟩
  | ⟨.a⟩, _ => ⟨.one⟩
  | ⟨.b⟩, ⟨.zero⟩ => ⟨.c⟩
  | ⟨.b⟩, _ => ⟨.one⟩
  | ⟨.c⟩, ⟨.zero⟩ => ⟨.b⟩
  | ⟨.c⟩, ⟨.b⟩ => ⟨.c⟩
  | ⟨.c⟩, _ => ⟨.one⟩
  | ⟨.d⟩, ⟨.zero⟩ => ⟨.a⟩
  | ⟨.d⟩, ⟨.a⟩ => ⟨.c⟩
  | ⟨.d⟩, _ => ⟨.one⟩
  | ⟨.one⟩, y => y

/-- `Example \ref{gqw-200}`: `ExampleMetaW` is a `MetaWajsbergAlgebra`. -/
instance ExampleMetaW.instMetaWajsbergAlgebra : MetaWajsbergAlgebra ExampleMetaW where
  one := ⟨.one⟩
  zero := ⟨.zero⟩
  le x y := exampleMetaWImp x y = ⟨.one⟩
  imp := exampleMetaWImp
  imp_self x := by revert x; decide
  imp_one x := by revert x; decide
  one_imp x := by revert x; decide
  imp_left_comm x y z := by revert x y z; decide
  le_iff_imp_eq_one _ _ := Iff.rfl
  zero_le x := by revert x; decide
  bCompl_bCompl x := by simp only [bCompl_def]; revert x; decide
  cap_imp_cap_comm x y := by simp only [cap_def, bCompl_def]; revert x y; decide

/-- `Example \ref{gqw-200}`: `ExampleMetaW` fails `(QW1)` at `(d, a)` (`a ≠ c`) and `(QW2)` at
`(d, 0, a)` (`a ≠ c`). -/
theorem ExampleMetaW.not_qw1_and_not_qw2 :
    imp (⟨.d⟩ : ExampleMetaW) (cap ⟨.d⟩ ⟨.a⟩) ≠ imp (⟨.d⟩ : ExampleMetaW) ⟨.a⟩ ∧
      imp (⟨.d⟩ : ExampleMetaW) (cap ⟨.zero⟩ (cap ⟨.a⟩ ⟨.d⟩)) ≠
        cap (imp (⟨.d⟩ : ExampleMetaW) ⟨.zero⟩) (imp ⟨.d⟩ ⟨.a⟩) := by
  simp only [cap_def, bCompl_def]
  decide

end SeparatingExamples

end Papers.arxiv_2401_04140
