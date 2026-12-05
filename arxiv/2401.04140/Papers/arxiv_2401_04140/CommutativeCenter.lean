module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Generalizations of
   quantum-Wajsberg algebras", arXiv:2401.04140, https://arxiv.org/abs/2401.04140. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_04140/README.md.
-/

public import Papers.arxiv_2401_04140.Commutative

/-!
# Commutative Center of Implicative-Orthomodular Algebras

This module formalizes Section 5 (`\ref{ciom-10}`–`\ref{ciom-140}`) of Lavinia Corina Ciungu,
*Generalizations of quantum-Wajsberg algebras* (`arXiv:2401.04140`), together with the two
auxiliary involutive BE identities (`Proposition \ref{qbe-30}(9)–(10)`) used in its proofs:

- The commutativity relation $x \mathcal{C} y \iff x \Cup y = y \Cup x$ and the commutative center
  $\mathcal{Z}(X)$ of an implicative-orthomodular algebra (`Definition \ref{ciom-10}`).
- Equivalent characterizations of commutativity (`Proposition \ref{ciom-20}`), closure of
  $\mathcal{Z}(X)$ under complementation, $\Cup$, $\Cap$, and $\to$ (`Lemma \ref{ciom-30}`,
  `Proposition \ref{ciom-50}`, `Corollaries \ref{ciom-60}`, `\ref{ciom-70}`,
  `Propositions \ref{ciom-80}`, `\ref{ciom-90}`, `Theorem \ref{ciom-100}`, `Lemma \ref{ciom-110}`,
  `Proposition \ref{ciom-120}`).
- The induced Wajsberg subalgebra structure on $\mathcal{Z}(X)$ (`Theorem \ref{ciom-130}`) and
  the criterion $\mathcal{Z}(X) = X$ characterizing when a quantum-Wajsberg algebra is a
  Wajsberg algebra (`Corollary \ref{ciom-140}`).

## Formalization Notes

None.
-/

@[expose] public section

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

namespace Papers.arxiv_2401_04140

section AuxiliaryInvolutiveIdentities

/-- `Proposition \ref{qbe-30}(9)` (complemented form): in an involutive BE algebra,
$(x \Cap (y \Cap z))^* = ((z \to x) \Cap (z \to y)) \to z^*$. -/
lemma bCompl_cap_cap {X : Type*} [InvolutiveBEAlgebra X] (x y z : X) :
    bCompl (cap x (cap y z)) = imp (cap (imp z x) (imp z y)) (bCompl z) := by
  calc
    bCompl (cap x (cap y z))
      = cup (bCompl x) (cup (bCompl y) (bCompl z)) := by rw [bCompl_cap, bCompl_cap]
    _ = imp (imp (bCompl x) (cup (bCompl y) (bCompl z))) (cup (bCompl y) (bCompl z)) :=
        cup_def _ _
    _ = imp (imp (imp (bCompl y) (bCompl z)) (imp (bCompl x) (bCompl z)))
          (imp (imp (bCompl y) (bCompl z)) (bCompl z)) := by
        rw [cup_def (bCompl y) (bCompl z),
          imp_left_comm (bCompl x) (imp (bCompl y) (bCompl z)) (bCompl z)]
    _ = imp (imp (imp z y) (imp z x)) (imp (imp z y) (bCompl z)) := by
        rw [bCompl_imp_bCompl y z, bCompl_imp_bCompl x z]
    _ = imp (cap (imp z x) (imp z y)) (bCompl z) := (cap_imp _ _ _).symm

/-- `Proposition \ref{qbe-30}(10)`: in an involutive BE algebra,
$(x \Cap y)^* \to (y \to x)^* = y \Cup (y \to x)^*$. -/
lemma bCompl_cap_imp_bCompl_imp {X : Type*} [InvolutiveBEAlgebra X] (x y : X) :
    imp (bCompl (cap x y)) (bCompl (imp y x)) = cup y (bCompl (imp y x)) := by
  calc
    imp (bCompl (cap x y)) (bCompl (imp y x))
      = imp (imp y x) (bCompl (bCompl (cap x y))) := imp_bCompl_comm _ _
    _ = imp (imp y x) (cap x y) := by rw [bCompl_bCompl]
    _ = imp (imp y x) (bCompl (imp (imp y x) (bCompl y))) := by rw [cap_eq_bCompl_imp_imp]
    _ = imp (imp (imp y x) (bCompl y)) (bCompl (imp y x)) := imp_bCompl_comm _ _
    _ = imp (imp y (bCompl (imp y x))) (bCompl (imp y x)) := by
        rw [imp_bCompl_comm y (imp y x)]
    _ = cup y (bCompl (imp y x)) := (cup_def _ _).symm

end AuxiliaryInvolutiveIdentities

section CommutativeCenter

/-- `Definition \ref{ciom-10}(1)`: elements $x, y$ in a BE algebra *commute* ($x \mathcal{C} y$)
if $x \Cup y = y \Cup x$. -/
def Commutes {X : Type*} [BEAlgebra X] (x y : X) : Prop :=
  cup x y = cup y x

/-- Definitional characterization of `Commutes`. -/
@[simp]
lemma commutes_iff {X : Type*} [BEAlgebra X] (x y : X) :
    Commutes x y ↔ cup x y = cup y x :=
  Iff.rfl

/-- Symmetry of `Commutes`. -/
lemma Commutes.symm {X : Type*} [BEAlgebra X] {x y : X} (h : Commutes x y) : Commutes y x :=
  Eq.symm h

/-- `Definition \ref{ciom-10}(2)`: the *commutative center* $\mathcal{Z}(X)$ of a BE algebra
consists of all elements commuting with every element of $X$. -/
def commutativeCenter (X : Type*) [BEAlgebra X] : Set X :=
  { x : X | ∀ y : X, Commutes x y }

/-- Membership characterization of `commutativeCenter`. -/
@[simp]
lemma mem_commutativeCenter_iff {X : Type*} [BEAlgebra X] {x : X} :
    x ∈ commutativeCenter X ↔ ∀ y : X, Commutes x y :=
  Iff.rfl

/-- `0 ∈ \mathcal{Z}(X)` in any involutive BE algebra. -/
lemma zero_mem_commutativeCenter (X : Type*) [InvolutiveBEAlgebra X] :
    (0 : X) ∈ commutativeCenter X := by
  intro y
  rw [commutes_iff, zero_cup, InvolutiveBEAlgebra.cup_zero]

/-- `1 ∈ \mathcal{Z}(X)` in any BE algebra. -/
lemma one_mem_commutativeCenter (X : Type*) [BEAlgebra X] :
    (1 : X) ∈ commutativeCenter X := by
  intro y
  rw [commutes_iff, one_cup, cup_one]

namespace ImplicativeOrthomodularAlgebra

variable {X : Type*} [A : ImplicativeOrthomodularAlgebra X]

/-- `Proposition \ref{ciom-20}`: in an implicative-orthomodular algebra, the following are
equivalent for $x, y \in X$:
(a) $x \mathcal{C} y$,
(b) $x \Cap y = y \Cap x$,
(c) $(x \to y) \to (x \Cap y) = x$. -/
theorem commutes_tfae (x y : X) :
    List.TFAE [Commutes x y, cap x y = cap y x, imp (imp x y) (cap x y) = x] := by
  tfae_have 1 → 2 := by
    intro h
    have hstar : cap (bCompl x) (bCompl y) = cap (bCompl y) (bCompl x) := by
      rw [← bCompl_cup, ← bCompl_cup, h]
    have hcup : cup (bCompl x) (bCompl y) = cup (bCompl y) (bCompl x) := by
      calc
        cup (bCompl x) (bCompl y)
          = imp (imp (bCompl x) (bCompl y)) (bCompl y) := cup_def _ _
        _ = imp (imp (bCompl x) (bCompl y))
              (imp (imp (bCompl y) (bCompl x)) (cap (bCompl x) (bCompl y))) := by
            rw [imp_imp_cap_comm (bCompl y) (bCompl x)]
        _ = imp (imp (bCompl y) (bCompl x))
              (imp (imp (bCompl x) (bCompl y)) (cap (bCompl x) (bCompl y))) :=
            imp_left_comm _ _ _
        _ = imp (imp (bCompl y) (bCompl x))
              (imp (imp (bCompl x) (bCompl y)) (cap (bCompl y) (bCompl x))) := by
            rw [hstar]
        _ = imp (imp (bCompl y) (bCompl x)) (bCompl x) := by
            rw [imp_imp_cap_comm (bCompl x) (bCompl y)]
        _ = cup (bCompl y) (bCompl x) := (cup_def _ _).symm
    apply bCompl_injective
    rw [bCompl_cap, bCompl_cap, hcup]
  tfae_have 2 → 1 := by
    intro h
    calc
      cup x y
        = imp (imp x y) y := cup_def _ _
      _ = imp (imp x y) (imp (imp y x) (cap x y)) := by rw [imp_imp_cap_comm y x]
      _ = imp (imp y x) (imp (imp x y) (cap x y)) := imp_left_comm _ _ _
      _ = imp (imp y x) (imp (imp x y) (cap y x)) := by rw [h]
      _ = imp (imp y x) x := by rw [imp_imp_cap_comm x y]
      _ = cup y x := (cup_def _ _).symm
  tfae_have 2 → 3 := by
    intro h
    rw [h, imp_imp_cap_comm x y]
  tfae_have 3 → 2 := by
    intro h
    have heq : imp (imp x y) (cap x y) = imp (imp x y) (cap y x) :=
      h.trans (imp_imp_cap_comm x y).symm
    exact eq_of_leQ_of_imp_eq (cap_leQ_imp x y).1 (cap_leQ_imp x y).2 heq
  tfae_finish

/-- `Lemma \ref{ciom-30}(1)`: if $x \mathcal{C} y$, then $x^* \mathcal{C} y^*$. -/
lemma commutes_bCompl {x y : X} (h : Commutes x y) : Commutes (bCompl x) (bCompl y) := by
  apply ((commutes_tfae (bCompl x) (bCompl y)).out 2 1).mp
  apply bCompl_injective
  rw [bCompl_cap, bCompl_cap, bCompl_bCompl, bCompl_bCompl, h]

/-- `Lemma \ref{ciom-30}(2)`: if $x \le_Q y$ or $y \le_Q x$, then $x \mathcal{C} y$. -/
lemma commutes_of_leQ {x y : X} (h : leQ x y ∨ leQ y x) : Commutes x y := by
  apply ((commutes_tfae x y).out 2 1).mp
  rcases h with hxy | hyx
  · rw [← (leQ_iff x y).mp hxy, ← (leQ_imp_cap_comm_and_cup hxy).1]
  · rw [← (leQ_iff y x).mp hyx, ← (leQ_imp_cap_comm_and_cup hyx).1]

/-- `Lemma \ref{ciom-30}(3)`: $(x \Cap y)^* \mathcal{C} (x \to y)^*$. -/
lemma commutes_bCompl_cap_bCompl_imp (x y : X) :
    Commutes (bCompl (cap x y)) (bCompl (imp x y)) := by
  have hle : leQ (bCompl (imp x y)) (bCompl (cap x y)) :=
    (cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) (cap_leQ_imp x y).1).2
  exact commutes_of_leQ (Or.inr hle)

/-- `Lemma \ref{ciom-30}(4)`: $\mathcal{Z}(X)$ is closed under complementation $^*$. -/
lemma bCompl_mem_commutativeCenter {x : X} (hx : x ∈ commutativeCenter X) :
    bCompl x ∈ commutativeCenter X := by
  intro z
  have h := commutes_bCompl (hx (bCompl z))
  rwa [bCompl_bCompl] at h

/-- `Proposition \ref{ciom-50}`: if $x \mathcal{C} y$ and $x \mathcal{C} z$, then
$(x \Cup y) \Cup z = y \Cup (x \Cup z)$. -/
lemma cup_assoc_of_commutes {x y z : X} (hxy : Commutes x y) (hxz : Commutes x z) :
    cup (cup x y) z = cup y (cup x z) := by
  calc
    cup (cup x y) z
      = cup (cup y x) z := by rw [hxy]
    _ = cup (cup y x) (cup x z) := (cup_cup_cup_right y x z).symm
    _ = imp (imp (cup y x) (cup x z)) (cup x z) := cup_def _ _
    _ = imp (imp (cup y x) (cup z x)) (cup z x) := by rw [hxz]
    _ = imp (imp y (cup z x)) (cup z x) := by rw [cup_imp_cup_right x z y]
    _ = cup y (cup z x) := (cup_def _ _).symm
    _ = cup y (cup x z) := by rw [← hxz]

/-- `Corollary \ref{ciom-60}(1)`: if $x, y, z$ pairwise commute, then $(x \Cup y) \mathcal{C} z$. -/
lemma commutes_cup_of_pairwise {x y z : X}
    (hxy : Commutes x y) (hyz : Commutes y z) (hxz : Commutes x z) :
    Commutes (cup x y) z := by
  calc
    cup (cup x y) z
      = cup y (cup x z) := cup_assoc_of_commutes hxy hxz
    _ = cup y (cup z x) := by rw [hxz]
    _ = cup (cup z y) x := (cup_assoc_of_commutes hyz.symm hxz.symm).symm
    _ = cup (cup y z) x := by rw [hyz]
    _ = cup z (cup y x) := cup_assoc_of_commutes hyz hxy.symm
    _ = cup z (cup x y) := by rw [hxy]

/-- `Corollary \ref{ciom-60}(2)`: if $x, y, z$ pairwise commute, then
$y \Cup z \le_Q y \Cup (z \Cup x)$. -/
lemma cup_leQ_cup_cup_of_pairwise {x y z : X}
    (hxy : Commutes x y) (hyz : Commutes y z) (hxz : Commutes x z) :
    leQ (cup y z) (cup y (cup z x)) := by
  have hz : leQ z (cup z x) := by
    rw [← hxz]
    exact (cap_leQ_right_and_right_leQ_cup x z).2
  have h1 : leQ (cup z y) (cup (cup z x) y) :=
    (cap_mono_left_and_cup_mono_left_leQ (A.satisfiesIOM X) hz y).2
  rw [hyz.symm, commutes_cup_of_pairwise hxz.symm hxy hyz.symm] at h1
  exact h1

/-- `Corollary \ref{ciom-70}(1)`: $\mathcal{Z}(X)$ is closed under $\Cup$. -/
lemma cup_mem_commutativeCenter {x y : X}
    (hx : x ∈ commutativeCenter X) (hy : y ∈ commutativeCenter X) :
    cup x y ∈ commutativeCenter X := by
  intro z
  exact commutes_cup_of_pairwise (hx y) (hy z) (hx z)

/-- `Corollary \ref{ciom-70}(2)`: $\mathcal{Z}(X)$ is closed under $\Cap$. -/
lemma cap_mem_commutativeCenter {x y : X}
    (hx : x ∈ commutativeCenter X) (hy : y ∈ commutativeCenter X) :
    cap x y ∈ commutativeCenter X := by
  rw [cap_eq_bCompl_cup_bCompl]
  exact bCompl_mem_commutativeCenter
    (cup_mem_commutativeCenter (bCompl_mem_commutativeCenter hx) (bCompl_mem_commutativeCenter hy))

/-- `Proposition \ref{ciom-80}`: if $y \mathcal{C} z$, then
$(y \Cup z) \to x \le_Q (y \to x) \Cap (z \to x)$. -/
lemma cup_imp_leQ_imp_cap_imp {x y z : X} (hyz : Commutes y z) :
    leQ (imp (cup y z) x) (cap (imp y x) (imp z x)) := by
  have hy_zy : leQ y (cup z y) := (cap_leQ_right_and_right_leQ_cup z y).2
  have h1 : leQ (imp (cup z y) x) (imp y x) :=
    (imp_anti_left_and_mono_right_leQ (A.satisfiesIOM X) hy_zy x).1
  have h2 : leQ (bCompl (imp y x)) (bCompl (imp (cup z y) x)) :=
    (cup_eq_left_and_bCompl_leQ_of_leQ (A.satisfiesIOM X) h1).2
  have h3 : leQ (imp (bCompl (imp (cup z y) x)) (bCompl (imp z x)))
      (imp (bCompl (imp y x)) (bCompl (imp z x))) :=
    (imp_anti_left_and_mono_right_leQ (A.satisfiesIOM X) h2 (bCompl (imp z x))).1
  have hα : cap (imp (bCompl (imp (cup z y) x)) (bCompl (imp z x)))
      (imp (bCompl (imp y x)) (bCompl (imp z x))) =
      imp (bCompl (imp (cup z y) x)) (bCompl (imp z x)) :=
    ((leQ_iff _ _).mp h3).symm
  have hz_yz : leQ z (cup y z) := (cap_leQ_right_and_right_leQ_cup y z).2
  have h4 : leQ (imp (cup y z) x) (imp z x) :=
    (imp_anti_left_and_mono_right_leQ (A.satisfiesIOM X) hz_yz x).1
  have hβ : cap (imp (cup y z) x) (imp z x) = imp (cup y z) x :=
    ((leQ_iff _ _).mp h4).symm
  rw [leQ_iff]
  calc
    imp (cup y z) x
      = cap (imp (cup y z) x) (imp z x) := hβ.symm
    _ = bCompl (imp (imp (bCompl (imp (cup y z) x)) (bCompl (imp z x)))
          (bCompl (imp z x))) := cap_def _ _
    _ = bCompl (imp (imp (bCompl (imp (cup z y) x)) (bCompl (imp z x)))
          (bCompl (imp z x))) := by rw [hyz]
    _ = bCompl (imp (cap (imp (bCompl (imp (cup z y) x)) (bCompl (imp z x)))
          (imp (bCompl (imp y x)) (bCompl (imp z x)))) (bCompl (imp z x))) := by rw [hα]
    _ = bCompl (imp (cap (imp (bCompl (imp (cup y z) x)) (bCompl (imp z x)))
          (imp (bCompl (imp y x)) (bCompl (imp z x)))) (bCompl (imp z x))) := by rw [← hyz]
    _ = bCompl (imp (cap (imp (imp z x) (imp (cup y z) x))
          (imp (imp z x) (imp y x))) (bCompl (imp z x))) := by
        rw [bCompl_imp_bCompl (imp (cup y z) x) (imp z x),
          bCompl_imp_bCompl (imp y x) (imp z x)]
    _ = bCompl (bCompl (cap (imp (cup y z) x) (cap (imp y x) (imp z x)))) := by
        rw [← bCompl_cap_cap (imp (cup y z) x) (imp y x) (imp z x)]
    _ = cap (imp (cup y z) x) (cap (imp y x) (imp z x)) := bCompl_bCompl _

/-- `Proposition \ref{ciom-90}`: if $x, y, z$ pairwise commute, then
$(y \to x) \Cap (z \to x) \le (y \Cup z) \to x$. -/
lemma imp_cap_imp_le_cup_imp {x y z : X}
    (hxy : Commutes x y) (hyz : Commutes y z) (hxz : Commutes x z) :
    cap (imp y x) (imp z x) ≤ imp (cup y z) x := by
  have hle : cup y z ≤ cup y (cup z x) :=
    le_of_leQ (cup_leQ_cup_cup_of_pairwise hxy hyz hxz)
  have h1 : imp (cup y z) (cup y (cup z x)) = 1 := (le_iff_imp_eq_one _ _).mp hle
  rw [imp_cup, imp_cup, imp_cup] at h1
  rw [le_iff_imp_eq_one]
  calc
    imp (cap (imp y x) (imp z x)) (imp (cup y z) x)
      = imp (bCompl (imp (cup y z) x)) (bCompl (cap (imp y x) (imp z x))) :=
        (bCompl_imp_bCompl _ _).symm
    _ = imp (bCompl (imp (cup y z) x)) (cup (bCompl (imp y x)) (bCompl (imp z x))) := by
        rw [bCompl_cap]
    _ = imp (bCompl (imp (cup y z) x))
          (imp (imp (bCompl (imp y x)) (bCompl (imp z x))) (bCompl (imp z x))) := by
        rw [cup_def (bCompl (imp y x)) (bCompl (imp z x))]
    _ = imp (imp (bCompl (imp y x)) (bCompl (imp z x)))
          (imp (bCompl (imp (cup y z) x)) (bCompl (imp z x))) :=
        imp_left_comm _ _ _
    _ = imp (imp (imp z x) (imp y x)) (imp (imp z x) (imp (cup y z) x)) := by
        rw [bCompl_imp_bCompl, bCompl_imp_bCompl]
    _ = 1 := h1

/-- `Theorem \ref{ciom-100}(1)`: if $x, y, z$ pairwise commute, then
$(y \Cup z) \to x = (y \to x) \Cap (z \to x)$. -/
theorem cup_imp_eq_imp_cap_imp {x y z : X}
    (hxy : Commutes x y) (hyz : Commutes y z) (hxz : Commutes x z) :
    imp (cup y z) x = cap (imp y x) (imp z x) :=
  eq_of_leQ_of_le (cup_imp_leQ_imp_cap_imp hyz) (imp_cap_imp_le_cup_imp hxy hyz hxz)

/-- `Theorem \ref{ciom-100}(2)`: if $x, y, z$ pairwise commute, then
$x \to (y \Cap z) = (x \to y) \Cap (x \to z)$. -/
theorem imp_cap_eq_imp_cap_imp {x y z : X}
    (hxy : Commutes x y) (hyz : Commutes y z) (hxz : Commutes x z) :
    imp x (cap y z) = cap (imp x y) (imp x z) := by
  calc
    imp x (cap y z)
      = imp x (bCompl (cup (bCompl y) (bCompl z))) := by rw [cap_eq_bCompl_cup_bCompl]
    _ = imp (cup (bCompl y) (bCompl z)) (bCompl x) := imp_bCompl_comm _ _
    _ = cap (imp (bCompl y) (bCompl x)) (imp (bCompl z) (bCompl x)) :=
        cup_imp_eq_imp_cap_imp (commutes_bCompl hxy) (commutes_bCompl hyz) (commutes_bCompl hxz)
    _ = cap (imp x y) (imp x z) := by rw [bCompl_imp_bCompl y x, bCompl_imp_bCompl z x]

/-- `Lemma \ref{ciom-110}(1)`: if $y \in \mathcal{Z}(X)$ and $x, z \in X$, then
$(z \Cap x)^* \to ((z \to x)^* \Cap y) =
((z \Cap x)^* \to (z \to x)^*) \Cap ((z \Cap x)^* \to y)$. -/
lemma bCompl_cap_imp_bCompl_imp_cap {x y z : X} (hy : y ∈ commutativeCenter X) :
    imp (bCompl (cap z x)) (cap (bCompl (imp z x)) y) =
      cap (imp (bCompl (cap z x)) (bCompl (imp z x))) (imp (bCompl (cap z x)) y) :=
  imp_cap_eq_imp_cap_imp (commutes_bCompl_cap_bCompl_imp z x)
    (hy (bCompl (imp z x))).symm (hy (bCompl (cap z x))).symm

/-- `Lemma \ref{ciom-110}(2)` (strengthened to arbitrary $z \in X$): if $x, y \in \mathcal{Z}(X)$
and $z \in X$, then $(z \Cap x)^* \to y = (y^* \to z) \Cap (x^* \to y)$. -/
lemma bCompl_cap_imp_eq_cap {x y : X}
    (hx : x ∈ commutativeCenter X) (hy : y ∈ commutativeCenter X) (z : X) :
    imp (bCompl (cap z x)) y = cap (imp (bCompl y) z) (imp (bCompl x) y) := by
  have hy' : bCompl y ∈ commutativeCenter X := bCompl_mem_commutativeCenter hy
  calc
    imp (bCompl (cap z x)) y
      = imp (bCompl y) (cap z x) := bCompl_imp_comm _ _
    _ = cap (imp (bCompl y) z) (imp (bCompl y) x) :=
        imp_cap_eq_imp_cap_imp (hy' z) (hx z).symm (hy' x)
    _ = cap (imp (bCompl y) z) (imp (bCompl x) y) := by rw [bCompl_imp_comm y x]

/-- `Lemma \ref{ciom-110}(3)`: if $x, y \in \mathcal{Z}(X)$ and $z \in X$, then
$z = (z \to x) \to (z \Cap x)$ and
$(z \to x)^* = ((z \to x)^* \to y) \to ((z \to x)^* \Cap y)$. -/
lemma eq_imp_cap_and_bCompl_imp_eq_imp_cap {x y : X}
    (hx : x ∈ commutativeCenter X) (hy : y ∈ commutativeCenter X) (z : X) :
    z = imp (imp z x) (cap z x) ∧
      bCompl (imp z x) = imp (imp (bCompl (imp z x)) y) (cap (bCompl (imp z x)) y) := by
  refine ⟨?_, ?_⟩
  · exact Eq.symm (((commutes_tfae z x).out 1 3).mp (hx z).symm)
  · exact Eq.symm
      (((commutes_tfae (bCompl (imp z x)) y).out 1 3).mp (hy (bCompl (imp z x))).symm)

/-- `Proposition \ref{ciom-120}`: if $x, y \in \mathcal{Z}(X)$, then
$x \to y \in \mathcal{Z}(X)$. -/
lemma imp_mem_commutativeCenter {x y : X}
    (hx : x ∈ commutativeCenter X) (hy : y ∈ commutativeCenter X) :
    imp x y ∈ commutativeCenter X := by
  have hbCompl_imp_mem : ∀ u v : X,
      u ∈ commutativeCenter X → v ∈ commutativeCenter X →
        imp (bCompl u) v ∈ commutativeCenter X := by
    intro u v hu hv z
    have hcomm_uz : cap u z = cap z u := ((commutes_tfae u z).out 1 2).mp (hu z)
    have hmain : imp (imp z (imp (bCompl u) v)) (cap z (imp (bCompl u) v)) = z := by
      calc
        imp (imp z (imp (bCompl u) v)) (cap z (imp (bCompl u) v))
          = imp (imp (bCompl (imp z u)) v) (cap z (imp (bCompl u) v)) := by
              rw [bCompl_imp_imp]
        _ = imp (imp (bCompl (imp z u)) v)
              (cap z (cap (imp (bCompl v) z) (imp (bCompl u) v))) := by
              rw [cap_bCompl_imp_cap u v z]
        _ = imp (imp (bCompl (imp z u)) v)
              (cap z (imp (bCompl (cap z u)) v)) := by
              rw [← bCompl_cap_imp_eq_cap hu hv z]
        _ = imp (imp (bCompl (imp z u)) v)
              (cap (cup z (bCompl (imp z u))) (imp (bCompl (cap z u)) v)) := by
              rw [cup_bCompl_imp]
        _ = imp (imp (bCompl (imp z u)) v)
              (cap (imp (bCompl (cap u z)) (bCompl (imp z u)))
                (imp (bCompl (cap z u)) v)) := by
              rw [← bCompl_cap_imp_bCompl_imp u z]
        _ = imp (imp (bCompl (imp z u)) v)
              (cap (imp (bCompl (cap z u)) (bCompl (imp z u)))
                (imp (bCompl (cap z u)) v)) := by
              rw [hcomm_uz]
        _ = imp (imp (bCompl (imp z u)) v)
              (imp (bCompl (cap z u)) (cap (bCompl (imp z u)) v)) := by
              rw [← bCompl_cap_imp_bCompl_imp_cap hv]
        _ = imp (imp (bCompl (imp z u)) v)
              (imp (bCompl (cap (bCompl (imp z u)) v)) (cap z u)) := by
              rw [bCompl_imp_comm (cap z u) (cap (bCompl (imp z u)) v)]
        _ = imp (bCompl (imp (imp (bCompl (imp z u)) v) (cap (bCompl (imp z u)) v)))
              (cap z u) := by
              rw [← bCompl_imp_imp (imp (bCompl (imp z u)) v) (cap (bCompl (imp z u)) v) (cap z u)]
        _ = imp (bCompl (bCompl (imp z u))) (cap z u) := by
              rw [← (eq_imp_cap_and_bCompl_imp_eq_imp_cap hu hv z).2]
        _ = imp (imp z u) (cap z u) := by rw [bCompl_bCompl]
        _ = z := (eq_imp_cap_and_bCompl_imp_eq_imp_cap hu hv z).1.symm
    exact Commutes.symm (((commutes_tfae z (imp (bCompl u) v)).out 3 1).mp hmain)
  have h1 := hbCompl_imp_mem (bCompl x) y (bCompl_mem_commutativeCenter hx) hy
  rwa [bCompl_bCompl] at h1

end ImplicativeOrthomodularAlgebra

/-- Induced bounded BE algebra structure on the commutative center $\mathcal{Z}(X)$. -/
@[instance_reducible]
def commutativeCenterBoundedBEAlgebra (X : Type*) [ImplicativeOrthomodularAlgebra X] :
    BoundedBEAlgebra (commutativeCenter X) where
  one := ⟨1, one_mem_commutativeCenter X⟩
  zero := ⟨0, zero_mem_commutativeCenter X⟩
  le x y := x.1 ≤ y.1
  imp x y :=
    ⟨imp x.1 y.1, ImplicativeOrthomodularAlgebra.imp_mem_commutativeCenter x.2 y.2⟩
  imp_self x := Subtype.ext (BEAlgebra.imp_self x.1)
  imp_one x := Subtype.ext (BEAlgebra.imp_one x.1)
  one_imp x := Subtype.ext (BEAlgebra.one_imp x.1)
  imp_left_comm x y z := Subtype.ext (imp_left_comm x.1 y.1 z.1)
  le_iff_imp_eq_one x y :=
    ⟨fun h ↦ Subtype.ext ((le_iff_imp_eq_one x.1 y.1).mp h),
     fun h ↦ (le_iff_imp_eq_one x.1 y.1).mpr (congrArg Subtype.val h)⟩
  zero_le x := BoundedBEAlgebra.zero_le x.1

/-- Induced involutive BE algebra structure on the commutative center $\mathcal{Z}(X)$ of an
implicative-orthomodular algebra. -/
@[instance_reducible]
def commutativeCenterInvolutiveBEAlgebra (X : Type*) [ImplicativeOrthomodularAlgebra X] :
    InvolutiveBEAlgebra (commutativeCenter X) where
  toBoundedBEAlgebra := commutativeCenterBoundedBEAlgebra X
  bCompl_bCompl x := by
    let : BoundedBEAlgebra (commutativeCenter X) := commutativeCenterBoundedBEAlgebra X
    apply Subtype.ext
    have hx := bCompl_bCompl x.1
    rw [bCompl_def (bCompl x), bCompl_def x]
    rw [bCompl_def (bCompl x.1), bCompl_def x.1] at hx
    exact hx

/-- `Theorem \ref{ciom-130}`: the commutative center $(\mathcal{Z}(X), \to, *, 1)$ of an
implicative-orthomodular algebra is a Wajsberg subalgebra of $X$. -/
@[instance_reducible]
def commutativeCenterWajsbergAlgebra (X : Type*) [ImplicativeOrthomodularAlgebra X] :
    WajsbergAlgebra (commutativeCenter X) := by
  let : InvolutiveBEAlgebra (commutativeCenter X) := commutativeCenterInvolutiveBEAlgebra X
  refine InvolutiveBEAlgebra.toWajsbergAlgebraOfIsSupComm (isSupComm_iff.mpr fun x y ↦ ?_)
  apply Subtype.ext
  have hxy := x.2 y.1
  rw [cup_def x y, cup_def y x]
  rw [commutes_iff, cup_def x.1 y.1, cup_def y.1 x.1] at hxy
  exact hxy

/-- `Corollary \ref{ciom-140}`: a quantum-Wajsberg algebra $X$ is join-commutative (hence induces
a Wajsberg algebra) if and only if $\mathcal{Z}(X) = Set.univ$. -/
theorem quantumWajsberg_isSupComm_iff_commutativeCenter_eq_univ (X : Type*)
    [QuantumWajsbergAlgebra X] :
    IsSupComm X ↔ commutativeCenter X = Set.univ := by
  rw [isSupComm_iff, Set.eq_univ_iff_forall]
  rfl

end CommutativeCenter

end Papers.arxiv_2401_04140
