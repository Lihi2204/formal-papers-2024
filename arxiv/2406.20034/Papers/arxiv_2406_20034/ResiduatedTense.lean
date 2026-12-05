module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, Antonio Ledda,
   Jan Paseka, Gandolfo Vergottini, "Tense logics based on posets", arXiv:2406.20034,
   https://arxiv.org/abs/2406.20034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import PaperLib.Order.Lattice.MacNeilleCompletion
public import Papers.arxiv_2406_20034.MacNeilleAndFrames

import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Heyting.Basic

/-!
# Residuated Posets, Dedekind–MacNeille Completion, and Tense Operators

This module formalizes Section 7 of *Tense logics based on posets*
(`arXiv:2406.20034`):

- Bounded commutative residuated posets `BoundedCommResiduatedPoset` (Definition 7.1), basic
  residuation inequalities (Lemma `\label{lmm:bs}`), conversions from bounded commutative residuated
  lattices, pointwise function-space constructions, and a concrete nontrivial witness on `Bool`.
- Dedekind–MacNeille completion of a bounded commutative residuated poset into a complete
  commutative residuated lattice `dmCommResiduatedLattice` (`\label{sec:cnnctvs}`,
  Eqs. `(1)`–`(2)`).
- Subset-level residuated connectives `setBoxdot` ($\boxdot$) and `setRImp` ($\Rightarrow$) on an
  MLUB-complete bounded commutative residuated poset (Definition `\label{def:lgets}`), pointwise
  function-space extensions `funBoxdot` and `funRImp`, and their adjointness and monotonicity
  properties (Theorem `\label{thm:adj}`).
- Complete-lattice tense operators `hatG`, `hatP`, `hatH`, `hatF`, their Galois connections, and
  their residuated distribution inequalities `(DR1)`–`(DR4)` (Theorem `\label{fuzzthupcomplate}`).
- Distribution laws `(DT1)`–`(DT4)` relating induced tense operators `G, P, H, F` with
  `setBoxdot` ($\boxdot$) and `setRImp` ($\Rightarrow$) (Theorem `\label{proptensers}`).

## Main declarations

- `BoundedCommResiduatedPoset`: bounded commutative residuated posets (Definition 7.1).
- `BoundedCommResiduatedPoset.le_himp_mul`, `BoundedCommResiduatedPoset.himp_mul_le`:
  Lemma `\label{lmm:bs}`.
- `dmCut`, `dmMul`, `dmOne`, `dmHImp`, `dmCommResiduatedLattice`, `dmMul_dmCut`,
  `left_dmHImp_dmCut`: Dedekind–MacNeille completion of a bounded commutative residuated poset
  and Eqs. `(1)`–`(2)`.
- `setBoxdot`, `setRImp`, `funBoxdot`, `funRImp`: Definition `\label{def:lgets}`.
- `setBoxdot_one`, `setRImp_one`, `setBoxdot_comm`, `setBoxdot_mono`,
  `setBoxdot_relAll_iff_relAll_setRImp`, `setBoxdot_lowerBounds_setRImp_relAll`,
  `relAll_setRImp_lowerBounds_setRImp`: Theorem `\label{thm:adj}`.
- `CompleteCommResiduatedLattice`, `hatG`, `hatP`, `hatH`, `hatF`, `gc_hatP_hatG`,
  `gc_hatF_hatH`, `hatG_mul_le`, `hatG_himp_le`, `hatP_mul_le`, `hatH_mul_le`, `hatH_himp_le`,
  `hatF_mul_le`: Theorem `\label{fuzzthupcomplate}` (`(DR1)`–`(DR4)`).
- `tenseG_setBoxdot_dt1`, `tenseG_setRImp_dt1`, `tenseP_setBoxdot_dt2`,
  `tenseH_setBoxdot_dt3`, `tenseH_setRImp_dt3`, `tenseF_setBoxdot_dt4`:
  Theorem `\label{proptensers}` (`(DT1)`–`(DT4)`).

## Source correspondence

- `main.tex`:
  - Definition 7.1: `BoundedCommResiduatedPoset`.
  - Lemma `\label{lmm:bs}`: `BoundedCommResiduatedPoset.le_himp_mul`,
    `BoundedCommResiduatedPoset.himp_mul_le`.
  - Eqs. `(1)`–`(2)`: `dmMul`, `dmHImp`, `dmCommResiduatedLattice`,
    `dmMul_dmCut`, `left_dmHImp_dmCut`.
  - Definition `\label{def:lgets}`: `setBoxdot`, `setRImp`, `funBoxdot`, `funRImp`.
  - Theorem `\label{thm:adj}`: `setBoxdot_one`, `setRImp_one`, `setBoxdot_comm`, `setBoxdot_mono`,
    `setBoxdot_relAll_iff_relAll_setRImp`, `setBoxdot_lowerBounds_setRImp_relAll`,
    `relAll_setRImp_lowerBounds_setRImp`.
  - Theorem `\label{fuzzthupcomplate}`: `CompleteCommResiduatedLattice`, `gc_hatP_hatG`,
    `gc_hatF_hatH`, `hatG_mul_le`, `hatG_himp_le`, `hatP_mul_le`, `hatH_mul_le`, `hatH_himp_le`,
    `hatF_mul_le`.
  - Theorem `\label{proptensers}`: `tenseG_setBoxdot_dt1`, `tenseG_setRImp_dt1`,
    `tenseP_setBoxdot_dt2`, `tenseH_setBoxdot_dt3`, `tenseH_setRImp_dt3`, `tenseF_setBoxdot_dt4`.

## Formalization Notes

None.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2406_20034

/-! ### Bounded Commutative Residuated Posets (Definition 7.1 & Lemma `\label{lmm:bs}`) -/

/-- Definition 7.1: a bounded poset $(A, \le, \odot, \to, 0, 1)$ is a *bounded commutative
residuated poset* if $(A, \odot, 1)$ is a commutative monoid and
$x \odot y \le z \iff x \le y \to z$ for all $x, y, z \in A$. -/
class BoundedCommResiduatedPoset (α : Type*) extends
    PartialOrder α, BoundedOrder α, CommMonoid α, HImp α where
  /-- Commutative residuation law: `x * y ≤ z ↔ x ≤ y ⇨ z`. -/
  mul_le_iff_le_himp {x y z : α} : x * y ≤ z ↔ x ≤ y ⇨ z

namespace BoundedCommResiduatedPoset

variable {α : Type*} [BoundedCommResiduatedPoset α]

private lemma mul_le_iff_le_himp_right {x y z : α} : x * y ≤ z ↔ y ≤ x ⇨ z := by
  rw [mul_comm, mul_le_iff_le_himp]

/-- Lemma `\label{lmm:bs}` (1): $x \le y \to (x \odot y)$. -/
theorem le_himp_mul (x y : α) : x ≤ y ⇨ (x * y) :=
  mul_le_iff_le_himp.mp le_rfl

/-- Lemma `\label{lmm:bs}` (2): $(x \to y) \odot x \le y$. -/
theorem himp_mul_le (x y : α) : (x ⇨ y) * x ≤ y :=
  mul_le_iff_le_himp.mpr le_rfl

private lemma mul_himp_le (x y : α) : x * (x ⇨ y) ≤ y := by
  rw [mul_comm]
  exact himp_mul_le x y

/-- Monotonicity of multiplication in both arguments in a bounded commutative residuated poset. -/
theorem mul_mono {w x y z : α} (hwx : w ≤ x) (hyz : y ≤ z) : w * y ≤ x * z := by
  have h1 : w * y ≤ x * y := mul_le_iff_le_himp.mpr (hwx.trans (le_himp_mul x y))
  have h2 : x * y ≤ x * z := by
    rw [mul_comm x y, mul_comm x z]
    exact mul_le_iff_le_himp.mpr (hyz.trans (le_himp_mul z x))
  exact h1.trans h2

/-- Bottom is a left absorbing element: `⊥ * x = ⊥`. -/
@[simp]
theorem bot_mul (x : α) : (⊥ : α) * x = ⊥ :=
  le_antisymm (mul_le_iff_le_himp.mpr bot_le) bot_le

/-- Bottom is a right absorbing element: `x * ⊥ = ⊥`. -/
@[simp]
theorem mul_bot (x : α) : x * (⊥ : α) = ⊥ := by
  rw [mul_comm, bot_mul]

/-- Every bounded commutative residuated lattice is a bounded commutative residuated poset. -/
@[instance_reducible]
def ofCommResiduatedLattice {L : Type*} [CommResiduatedLattice L] [BoundedOrder L] :
    BoundedCommResiduatedPoset L where
  mul_le_iff_le_himp {x y z} := by
    rw [mul_comm, CommResiduatedLattice.mul_le_iff_le_himp]

/-- Pointwise bounded commutative residuated poset structure on `T → α`. -/
@[instance_reducible]
def pi {T : Type*} : BoundedCommResiduatedPoset (T → α) where
  mul_le_iff_le_himp :=
    ⟨fun hfg t ↦ mul_le_iff_le_himp.mp (hfg t), fun hfg t ↦ mul_le_iff_le_himp.mpr (hfg t)⟩

/-- Concrete nontrivial witness of a bounded commutative residuated poset on `Bool`
with conjunction `&&` and Heyting implication `⇨`. -/
@[instance_reducible]
def boolWitness : BoundedCommResiduatedPoset Bool where
  mul := (· && ·)
  mul_assoc := Bool.and_assoc
  one := true
  one_mul := Bool.true_and
  mul_one := Bool.and_true
  mul_comm := Bool.and_comm
  mul_le_iff_le_himp {x y z} := by cases x <;> cases y <;> cases z <;> decide

end BoundedCommResiduatedPoset

/-! ### Dedekind–MacNeille Completion of a Bounded Commutative Residuated Poset -/

section DedekindMacNeilleResiduated

variable {α : Type*} [BoundedCommResiduatedPoset α]

/-- Dedekind–MacNeille cut `LU(S)` generated by a subset `S : Set α`. -/
def dmCut (S : Set α) : DedekindCut α :=
  (DedekindCut.normalCutOrderIso α).symm ⟨Order.dmClosure α S, Order.isNormalCut_dmClosure S⟩

/-- Left set of `dmCut S` is `lowerBounds (upperBounds S)`. -/
@[simp, grind =]
lemma left_dmCut (S : Set α) : (dmCut S).left = lowerBounds (upperBounds S) := rfl

/-- Right set of `dmCut S` is `upperBounds S`. -/
@[simp, grind =]
lemma right_dmCut (S : Set α) : (dmCut S).right = upperBounds S :=
  Order.upperBounds_dmClosure S

/-- Every `A : DedekindCut α` equals `dmCut A.left`. -/
lemma dmCut_left (A : DedekindCut α) : dmCut A.left = A := by
  apply DedekindCut.ext
  rw [left_dmCut, A.upperBounds_left, A.lowerBounds_right]

/-- Closed multiplication $X \mathbin{\bm{\odot}} Y := LU(\{x \odot y \mid x \in X, y \in Y\})$
on `DedekindCut α`. -/
def dmMul (X Y : DedekindCut α) : DedekindCut α :=
  dmCut (Set.image2 (· * ·) X.left Y.left)

/-- Definitional unfolding of `dmMul`. -/
lemma dmMul_def (X Y : DedekindCut α) :
    dmMul X Y = dmCut (Set.image2 (· * ·) X.left Y.left) := rfl

/-- Left set of `dmMul X Y`. -/
@[simp, grind =]
lemma left_dmMul (X Y : DedekindCut α) :
    (dmMul X Y).left = lowerBounds (upperBounds (Set.image2 (· * ·) X.left Y.left)) := rfl

/-- Right set of `dmMul X Y`. -/
@[simp, grind =]
lemma right_dmMul (X Y : DedekindCut α) :
    (dmMul X Y).right = upperBounds (Set.image2 (· * ·) X.left Y.left) :=
  right_dmCut _

/-- Multiplicative unit $\bm{1} := L(1)$ on `DedekindCut α`. -/
def dmOne : DedekindCut α :=
  DedekindCut.principal 1

/-- Left set of `dmOne` is `Set.Iic 1`. -/
@[simp, grind =]
lemma left_dmOne : (dmOne : DedekindCut α).left = Set.Iic 1 := rfl

lemma isNormalCut_himp_set (X Y : DedekindCut α) :
    Order.IsNormalCut (⋂ x ∈ X.left, ⋂ z ∈ Y.right, Set.Iic (x ⇨ z)) := by
  refine Order.isNormalCut_iff_exists_lowerBounds.mpr
    ⟨Set.image2 (· ⇨ ·) X.left Y.right, ?_⟩
  ext w
  simp only [mem_iInter, mem_Iic, mem_lowerBounds, Set.forall_mem_image2]

/-- Residual implication
$X \mathbin{\bm{\rightarrow}} Y := \bigcap \{L(x \to z) \mid x \in X, z \in U(Y)\}$
on `DedekindCut α`. -/
def dmHImp (X Y : DedekindCut α) : DedekindCut α :=
  (DedekindCut.normalCutOrderIso α).symm
    ⟨⋂ x ∈ X.left, ⋂ z ∈ Y.right, Set.Iic (x ⇨ z), isNormalCut_himp_set X Y⟩

/-- Left set of `dmHImp X Y`. -/
@[simp, grind =]
lemma left_dmHImp (X Y : DedekindCut α) :
    (dmHImp X Y).left = ⋂ x ∈ X.left, ⋂ z ∈ Y.right, Set.Iic (x ⇨ z) := rfl

/-- Characterization of membership in `(dmHImp X Y).left`. -/
lemma mem_left_dmHImp_iff {X Y : DedekindCut α} {w : α} :
    w ∈ (dmHImp X Y).left ↔ ∀ x ∈ X.left, x * w ∈ Y.left := by
  simp only [left_dmHImp, mem_iInter, mem_Iic]
  rw [← Y.lowerBounds_right]
  simp only [mem_lowerBounds]
  refine ⟨fun h x hx z hz ↦ ?_, fun h x hx z hz ↦ ?_⟩
  · rw [mul_comm, BoundedCommResiduatedPoset.mul_le_iff_le_himp]
    exact h x hx z hz
  · rw [← BoundedCommResiduatedPoset.mul_le_iff_le_himp, mul_comm]
    exact h x hx z hz

private lemma image2_mul_comm (S T : Set α) :
    Set.image2 (· * ·) S T = Set.image2 (· * ·) T S := by
  ext w
  simp only [Set.mem_image2]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, mul_comm b a ▸ h⟩,
    fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, mul_comm a b ▸ h⟩⟩

private lemma lowerBounds_upperBounds_image2_mul_left (S T : Set α) :
    lowerBounds (upperBounds (Set.image2 (· * ·) (lowerBounds (upperBounds S)) T)) =
      lowerBounds (upperBounds (Set.image2 (· * ·) S T)) := by
  refine Set.Subset.antisymm ?_
    (lowerBounds_mono_set (upperBounds_mono_set
      (Set.image2_subset_right (subset_lowerBounds_upperBounds S))))
  have hsub : Set.image2 (· * ·) (lowerBounds (upperBounds S)) T ⊆
      lowerBounds (upperBounds (Set.image2 (· * ·) S T)) := by
    simp only [Set.subset_def, Set.forall_mem_image2]
    intro a ha y hy u hu
    rw [BoundedCommResiduatedPoset.mul_le_iff_le_himp]
    refine ha fun x hx ↦ ?_
    rw [← BoundedCommResiduatedPoset.mul_le_iff_le_himp]
    exact hu (Set.mem_image2_of_mem hx hy)
  exact (lowerBounds_mono_set (upperBounds_mono_set hsub)).trans
    (lowerBounds_mono_set (subset_upperBounds_lowerBounds _))

private lemma lowerBounds_upperBounds_image2_mul_right (S T : Set α) :
    lowerBounds (upperBounds (Set.image2 (· * ·) S (lowerBounds (upperBounds T)))) =
      lowerBounds (upperBounds (Set.image2 (· * ·) S T)) := by
  rw [image2_mul_comm S _, lowerBounds_upperBounds_image2_mul_left, image2_mul_comm T S]

/-- Commutativity of `dmMul`. -/
theorem dmMul_comm (X Y : DedekindCut α) : dmMul X Y = dmMul Y X := by
  apply DedekindCut.ext
  simp only [left_dmMul, image2_mul_comm X.left Y.left]

/-- Associativity of `dmMul`. -/
theorem dmMul_assoc (X Y Z : DedekindCut α) :
    dmMul (dmMul X Y) Z = dmMul X (dmMul Y Z) := by
  apply DedekindCut.ext
  simp only [left_dmMul, lowerBounds_upperBounds_image2_mul_left,
    lowerBounds_upperBounds_image2_mul_right, Set.image2_assoc mul_assoc]

/-- Left identity of `dmMul`. -/
theorem dmOne_mul (X : DedekindCut α) : dmMul dmOne X = X := by
  apply DedekindCut.ext
  have himg : Set.image2 (· * ·) (Set.Iic (1 : α)) X.left = X.left := by
    ext z
    refine ⟨?_, fun hz ↦ ⟨1, Set.self_mem_Iic, z, hz, one_mul z⟩⟩
    rintro ⟨d, hd, a, ha, rfl⟩
    have hda : d * a ≤ a := by
      simpa using BoundedCommResiduatedPoset.mul_mono hd (le_rfl : a ≤ a)
    exact X.isLowerSet_left hda ha
  rw [left_dmMul, left_dmOne, himg, X.upperBounds_left, X.lowerBounds_right]

/-- Right identity of `dmMul`. -/
theorem dmMul_one (X : DedekindCut α) : dmMul X dmOne = X :=
  (dmMul_comm X dmOne).trans (dmOne_mul X)

/-- Residuation law for `dmMul` and `dmHImp`. -/
theorem dmMul_le_iff_le_dmHImp {X Y Z : DedekindCut α} :
    dmMul X Y ≤ Z ↔ Y ≤ dmHImp X Z := by
  rw [← DedekindCut.left_subset_left_iff, ← DedekindCut.left_subset_left_iff]
  refine ⟨fun h y hy ↦ mem_left_dmHImp_iff.mpr fun x hx ↦ ?_, fun h w hw ↦ ?_⟩
  · exact h (subset_lowerBounds_upperBounds _ (Set.mem_image2_of_mem hx hy))
  · rw [← Z.lowerBounds_right, ← Z.upperBounds_left]
    intro u hu
    refine hw fun a ha ↦ ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := ha
    have hxy : x * y ∈ Z.left := (mem_left_dmHImp_iff.mp (h hy)) x hx
    exact hu hxy

/-- The Dedekind–MacNeille completion `DedekindCut α` of a bounded commutative residuated poset
forms a complete commutative residuated lattice. -/
@[instance_reducible]
def dmCommResiduatedLattice : CommResiduatedLattice (DedekindCut α) where
  mul := dmMul
  mul_assoc := dmMul_assoc
  one := dmOne
  one_mul := dmOne_mul
  mul_one := dmMul_one
  mul_comm := dmMul_comm
  himp := dmHImp
  mul_le_iff_le_himp := dmMul_le_iff_le_dmHImp

/-- Equation `(1)`:
$LU(X) \mathbin{\bm{\odot}} LU(Y) = LU(\{x \odot y \mid x \in X, y \in Y\})$ for all
$X, Y \subseteq A$. -/
theorem dmMul_dmCut (X Y : Set α) :
    dmMul (dmCut X) (dmCut Y) = dmCut (Set.image2 (· * ·) X Y) := by
  apply DedekindCut.ext
  simp only [left_dmMul, left_dmCut, lowerBounds_upperBounds_image2_mul_left,
    lowerBounds_upperBounds_image2_mul_right]

/-- Equation `(2)`:
$LU(X) \mathbin{\bm{\rightarrow}} LU(Y) = \bigcap \{L(x \to z) \mid x \in X, z \in U(Y)\}$
for all $X, Y \subseteq A$. -/
theorem left_dmHImp_dmCut (X Y : Set α) :
    (dmHImp (dmCut X) (dmCut Y)).left = ⋂ x ∈ X, ⋂ z ∈ upperBounds Y, Set.Iic (x ⇨ z) := by
  ext w
  rw [mem_left_dmHImp_iff]
  simp only [left_dmCut, mem_iInter, mem_Iic]
  refine ⟨fun h x hx z hz ↦ ?_, fun h a ha z hz ↦ ?_⟩
  · rw [← BoundedCommResiduatedPoset.mul_le_iff_le_himp_right]
    exact h x (subset_lowerBounds_upperBounds X hx) hz
  · rw [BoundedCommResiduatedPoset.mul_le_iff_le_himp]
    refine ha fun x hx ↦ ?_
    rw [← BoundedCommResiduatedPoset.mul_le_iff_le_himp,
      BoundedCommResiduatedPoset.mul_le_iff_le_himp_right]
    exact h x hx z hz

end DedekindMacNeilleResiduated

/-! ### Extended Subset Connectives and Theorem `\label{thm:adj}` -/

section SubsetConnectives

variable {α T : Type*} [BoundedCommResiduatedPoset α]

/-- Extended subset conjunction
$B \boxdot C := \Max LU(\{b \odot c \mid b \in B \text{ and } c \in C\})$
on an MLUB-complete bounded commutative residuated poset (Definition `\label{def:lgets}`). -/
noncomputable def setBoxdot (hA : IsMLUBComplete α) (B C : NonemptySet α) : NonemptySet α where
  carrier := {a : α | Maximal (· ∈ lowerBounds (upperBounds
    (Set.image2 (· * ·) (B : Set α) (C : Set α)))) a}
  nonempty' :=
    (NonemptySet.maximalsLowerBounds hA
      (upperBounds (Set.image2 (· * ·) (B : Set α) (C : Set α)))).nonempty

/-- Coercion of `setBoxdot hA B C` to `Set α`. -/
@[simp, grind =]
lemma coe_setBoxdot (hA : IsMLUBComplete α) (B C : NonemptySet α) :
    (setBoxdot hA B C : Set α) = {a : α | Maximal (· ∈ lowerBounds (upperBounds
      (Set.image2 (· * ·) (B : Set α) (C : Set α)))) a} := rfl

/-- Membership characterization for `setBoxdot hA B C`. -/
@[simp, grind =]
lemma mem_setBoxdot_iff {hA : IsMLUBComplete α} {B C : NonemptySet α} {a : α} :
    a ∈ setBoxdot hA B C ↔ Maximal (· ∈ lowerBounds (upperBounds
      (Set.image2 (· * ·) (B : Set α) (C : Set α)))) a := Iff.rfl

/-- Extended subset implication
$B \Rightarrow C := \Min U(\bigcap \{L(b \to d) \mid b \in B, d \in U(C)\})$
on an MLUB-complete bounded commutative residuated poset (Definition `\label{def:lgets}`). -/
noncomputable def setRImp (hA : IsMLUBComplete α) (B C : NonemptySet α) : NonemptySet α where
  carrier := {a : α | Minimal (· ∈ upperBounds
    (⋂ b ∈ (B : Set α), ⋂ d ∈ upperBounds (C : Set α), Set.Iic (b ⇨ d))) a}
  nonempty' :=
    (NonemptySet.minimalsUpperBounds hA
      (⋂ b ∈ (B : Set α), ⋂ d ∈ upperBounds (C : Set α), Set.Iic (b ⇨ d))).nonempty

/-- Coercion of `setRImp hA B C` to `Set α`. -/
@[simp, grind =]
lemma coe_setRImp (hA : IsMLUBComplete α) (B C : NonemptySet α) :
    (setRImp hA B C : Set α) = {a : α | Minimal (· ∈ upperBounds
      (⋂ b ∈ (B : Set α), ⋂ d ∈ upperBounds (C : Set α), Set.Iic (b ⇨ d))) a} := rfl

/-- Membership characterization for `setRImp hA B C`. -/
@[simp, grind =]
lemma mem_setRImp_iff {hA : IsMLUBComplete α} {B C : NonemptySet α} {a : α} :
    a ∈ setRImp hA B C ↔ Minimal (· ∈ upperBounds
      (⋂ b ∈ (B : Set α), ⋂ d ∈ upperBounds (C : Set α), Set.Iic (b ⇨ d))) a := Iff.rfl

/-- Connection between `setRImp` and `dmHImp`:
$B \Rightarrow C = \Min U(LU(B) \mathbin{\bm{\rightarrow}} LU(C))$. -/
lemma setRImp_eq_minimalsUpperBounds_dmHImp (hA : IsMLUBComplete α) (B C : NonemptySet α) :
    setRImp hA B C =
      NonemptySet.minimalsUpperBounds hA (dmHImp (dmCut (B : Set α)) (dmCut (C : Set α))).left := by
  apply SetLike.coe_injective
  simp only [coe_setRImp, NonemptySet.coe_minimalsUpperBounds, left_dmHImp_dmCut]

/-- Pointwise extended conjunction $(B \boxdot C)(t) := B(t) \boxdot C(t)$ on
$(\mathcal{P}_+ A)^T$. -/
noncomputable def funBoxdot (hA : IsMLUBComplete α) (B C : T → NonemptySet α) (t : T) :
    NonemptySet α :=
  setBoxdot hA (B t) (C t)

/-- Pointwise extended implication $(B \Rightarrow C)(t) := B(t) \Rightarrow C(t)$ on
$(\mathcal{P}_+ A)^T$. -/
noncomputable def funRImp (hA : IsMLUBComplete α) (B C : T → NonemptySet α) (t : T) :
    NonemptySet α :=
  setRImp hA (B t) (C t)

/-- Evaluation of `funBoxdot` at `t : T`. -/
@[simp, grind =]
lemma funBoxdot_apply (hA : IsMLUBComplete α) (B C : T → NonemptySet α) (t : T) :
    funBoxdot hA B C t = setBoxdot hA (B t) (C t) := rfl

/-- Evaluation of `funRImp` at `t : T`. -/
@[simp, grind =]
lemma funRImp_apply (hA : IsMLUBComplete α) (B C : T → NonemptySet α) (t : T) :
    funRImp hA B C t = setRImp hA (B t) (C t) := rfl

/-- Theorem `\label{thm:adj}` (1), first part: $B \boxdot \{1\} = \Max LU(B)$. -/
theorem setBoxdot_one (hA : IsMLUBComplete α) (B : NonemptySet α) :
    setBoxdot hA B (NonemptySet.singleton 1) =
      NonemptySet.maximalsLowerBounds hA (NonemptySet.upperBoundsNonempty (B : Set α)) := by
  apply SetLike.coe_injective
  have himg : Set.image2 (· * ·) (B : Set α) (NonemptySet.singleton (1 : α) : Set α) =
      (B : Set α) := by
    ext x
    simp only [NonemptySet.coe_singleton, Set.mem_image2, mem_singleton_iff]
    exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ by subst hb hab; simpa [mul_one] using ha,
      fun hx ↦ ⟨x, hx, 1, rfl, mul_one x⟩⟩
  simp only [coe_setBoxdot, NonemptySet.coe_maximalsLowerBounds, himg]
  rfl

/-- Theorem `\label{thm:adj}` (1), second part: $\{1\} \Rightarrow B = \Min U(B)$. -/
theorem setRImp_one (hA : IsMLUBComplete α) (B : NonemptySet α) :
    setRImp hA (NonemptySet.singleton 1) B =
      NonemptySet.minimalsUpperBounds hA (B : Set α) := by
  apply SetLike.coe_injective
  have hU : upperBounds (⋂ b ∈ (NonemptySet.singleton (1 : α) : Set α),
      ⋂ d ∈ upperBounds (B : Set α), Set.Iic (b ⇨ d)) = upperBounds (B : Set α) := by
    have hI : (⋂ b ∈ (NonemptySet.singleton (1 : α) : Set α),
        ⋂ d ∈ upperBounds (B : Set α), Set.Iic (b ⇨ d)) =
        lowerBounds (upperBounds (B : Set α)) := by
      ext w
      simp only [NonemptySet.coe_singleton, mem_iInter, mem_singleton_iff, forall_eq, mem_Iic,
        mem_lowerBounds]
      refine ⟨fun h d hd ↦ ?_, fun h d hd ↦ ?_⟩
      · have h1 := h d hd
        rw [← BoundedCommResiduatedPoset.mul_le_iff_le_himp_right, one_mul] at h1
        exact h1
      · rw [← BoundedCommResiduatedPoset.mul_le_iff_le_himp_right, one_mul]
        exact h d hd
    rw [hI]
    exact Set.Subset.antisymm (upperBounds_mono_set (subset_lowerBounds_upperBounds (B : Set α)))
      (subset_upperBounds_lowerBounds (upperBounds (B : Set α)))
  simp only [coe_setRImp, NonemptySet.coe_minimalsUpperBounds, hU]

/-- Theorem `\label{thm:adj}` (2): $B \boxdot C = C \boxdot B$. -/
theorem setBoxdot_comm (hA : IsMLUBComplete α) (B C : NonemptySet α) :
    setBoxdot hA B C = setBoxdot hA C B := by
  apply SetLike.coe_injective
  simp only [coe_setBoxdot, image2_mul_comm (B : Set α) (C : Set α)]

/-- Theorem `\label{thm:adj}` (3): if $B \le U(C)$ and $D \le U(E)$, then
$B \boxdot D \le U(C \boxdot E)$. -/
theorem setBoxdot_mono (hA : IsMLUBComplete α) {B C D E : NonemptySet α}
    (hBC : relAll (B : Set α) (upperBounds (C : Set α)))
    (hDE : relAll (D : Set α) (upperBounds (E : Set α))) :
    relAll (setBoxdot hA B D : Set α) (upperBounds (setBoxdot hA C E : Set α)) := by
  have hB_sub : (B : Set α) ⊆ lowerBounds (upperBounds (C : Set α)) :=
    fun b hb u hu ↦ hBC b hb u hu
  have hD_sub : (D : Set α) ⊆ lowerBounds (upperBounds (E : Set α)) :=
    fun d hd u hu ↦ hDE d hd u hu
  have hLU : lowerBounds (upperBounds (Set.image2 (· * ·) (B : Set α) (D : Set α))) ⊆
      lowerBounds (upperBounds (Set.image2 (· * ·) (C : Set α) (E : Set α))) := by
    calc lowerBounds (upperBounds (Set.image2 (· * ·) (B : Set α) (D : Set α)))
        ⊆ lowerBounds (upperBounds (Set.image2 (· * ·)
            (lowerBounds (upperBounds (C : Set α))) (lowerBounds (upperBounds (E : Set α))))) :=
          lowerBounds_mono_set (upperBounds_mono_set (Set.image2_subset hB_sub hD_sub))
      _ = lowerBounds (upperBounds (Set.image2 (· * ·) (C : Set α) (E : Set α))) := by
          rw [lowerBounds_upperBounds_image2_mul_left, lowerBounds_upperBounds_image2_mul_right]
  intro x hx u hu
  rw [coe_setBoxdot, hA.upperBounds_maximals_lowerBounds ⟨⊤, fun _ _ ↦ le_top⟩] at hu
  exact hu (hLU hx.1)

/-- Theorem `\label{thm:adj}` (4):
$B \boxdot C \le U(D) \iff B \le C \Rightarrow D$. -/
theorem setBoxdot_relAll_iff_relAll_setRImp (hA : IsMLUBComplete α) (B C D : NonemptySet α) :
    relAll (setBoxdot hA B C : Set α) (upperBounds (D : Set α)) ↔
      relAll (B : Set α) (setRImp hA C D : Set α) := by
  let I := (dmHImp (dmCut (C : Set α)) (dmCut (D : Set α))).left
  have hI_ne : I.Nonempty := by
    refine ⟨⊥, mem_left_dmHImp_iff.mpr fun c _ u _ ↦ ?_⟩
    rw [BoundedCommResiduatedPoset.mul_bot]
    exact bot_le
  have h1 : relAll (setBoxdot hA B C : Set α) (upperBounds (D : Set α)) ↔
      dmMul (dmCut (C : Set α)) (dmCut (B : Set α)) ≤ dmCut (D : Set α) := by
    rw [dmMul_comm, ← DedekindCut.left_subset_left_iff]
    simp only [left_dmMul, left_dmCut, lowerBounds_upperBounds_image2_mul_left,
      lowerBounds_upperBounds_image2_mul_right]
    refine ⟨fun h x hx u hu ↦ ?_, fun h x hx u hu ↦ ?_⟩
    · have hu_ub : u ∈ upperBounds (setBoxdot hA B C : Set α) := by
        intro a ha
        exact h a ha u hu
      rw [coe_setBoxdot, hA.upperBounds_maximals_lowerBounds ⟨⊤, fun _ _ ↦ le_top⟩] at hu_ub
      exact hu_ub hx
    · exact h hx.1 hu
  have h2 : dmMul (dmCut (C : Set α)) (dmCut (B : Set α)) ≤ dmCut (D : Set α) ↔
      relAll (B : Set α) (setRImp hA C D : Set α) := by
    rw [dmMul_le_iff_le_dmHImp, ← DedekindCut.left_subset_left_iff, left_dmCut]
    change lowerBounds (upperBounds (B : Set α)) ⊆ I ↔
      relAll (B : Set α) (setRImp hA C D : Set α)
    have hI_norm : lowerBounds (upperBounds I) = I :=
      isNormalCut_himp_set (dmCut (C : Set α)) (dmCut (D : Set α))
    rw [setRImp_eq_minimalsUpperBounds_dmHImp, NonemptySet.coe_minimalsUpperBounds]
    change lowerBounds (upperBounds (B : Set α)) ⊆ I ↔
      relAll (B : Set α) {y | Minimal (· ∈ upperBounds I) y}
    refine ⟨fun h b hb y hy ↦ ?_, fun h x hx ↦ ?_⟩
    · have hbI : b ∈ I := h (subset_lowerBounds_upperBounds _ hb)
      exact hy.1 hbI
    · rw [← hI_norm]
      intro u hu
      obtain ⟨y₀, hy₀, hy₀u⟩ := hA.1 I hI_ne u hu
      refine hx fun b hb ↦ ?_
      exact (h b hb y₀ hy₀).trans hy₀u
  exact h1.trans h2

/-- Theorem `\label{thm:adj}` (5), first part:
$L(C \Rightarrow D) \boxdot C \le U(D)$. -/
theorem setBoxdot_lowerBounds_setRImp_relAll (hA : IsMLUBComplete α) (C D : NonemptySet α) :
    relAll (setBoxdot hA (NonemptySet.lowerBoundsNonempty (setRImp hA C D : Set α)) C : Set α)
      (upperBounds (D : Set α)) := by
  rw [setBoxdot_relAll_iff_relAll_setRImp]
  intro x hx y hy
  exact hx hy

/-- Theorem `\label{thm:adj}` (5), second part:
$C \le L(C \Rightarrow D) \Rightarrow D$. -/
theorem relAll_setRImp_lowerBounds_setRImp (hA : IsMLUBComplete α) (C D : NonemptySet α) :
    relAll (C : Set α)
      (setRImp hA (NonemptySet.lowerBoundsNonempty (setRImp hA C D : Set α)) D : Set α) := by
  rw [← setBoxdot_relAll_iff_relAll_setRImp, setBoxdot_comm]
  exact setBoxdot_lowerBounds_setRImp_relAll hA C D

end SubsetConnectives

/-! ### Complete-Lattice Tense Operators and Theorem `\label{fuzzthupcomplate}` -/

/-- A complete commutative residuated lattice $(L, \le, \vee, \wedge, \odot, \to, \bot, \top, 1)$
combines a complete lattice structure with a commutative monoid multiplication `⊙` and residual
implication `→` satisfying `x * y ≤ z ↔ y ≤ x ⇨ z`. -/
class CompleteCommResiduatedLattice (L : Type*) extends
    CompleteLattice L, CommMonoid L, HImp L where
  /-- Commutative residuation law: `x * y ≤ z ↔ y ≤ x ⇨ z`. -/
  mul_le_iff_le_himp {x y z : L} : x * y ≤ z ↔ y ≤ x ⇨ z

namespace CompleteCommResiduatedLattice

/-- View a `CompleteCommResiduatedLattice L` as a `CommResiduatedLattice L`. -/
@[instance_reducible]
def toCommResiduatedLattice {L : Type*} [CompleteCommResiduatedLattice L] :
    CommResiduatedLattice L where
  mul_le_iff_le_himp := CompleteCommResiduatedLattice.mul_le_iff_le_himp

end CompleteCommResiduatedLattice

section CompleteLatticeTense

variable {L T : Type*} [CompleteLattice L]

/-- Theorem `\label{fuzzthupcomplate}` (Galois connection, past–future):
$(\widehat{P}, \widehat{G})$ is a Galois connection on `T → L`. -/
theorem gc_hatP_hatG (F : TimeFrame T) :
    GaloisConnection (hatP F : (T → L) → (T → L)) (hatG F) := by
  intro p q
  refine ⟨fun h t ↦ le_sInf ?_, fun h s ↦ sSup_le ?_⟩
  · rintro _ ⟨s, hts, rfl⟩
    exact (le_sSup (Set.mem_ofPred.mpr ⟨t, hts, rfl⟩)).trans (h s)
  · rintro _ ⟨t, hts, rfl⟩
    exact (h t).trans (sInf_le (Set.mem_ofPred.mpr ⟨s, hts, rfl⟩))

/-- Theorem `\label{fuzzthupcomplate}` (Galois connection, future–past):
$(\widehat{F}, \widehat{H})$ is a Galois connection on `T → L`. -/
theorem gc_hatF_hatH (F : TimeFrame T) :
    GaloisConnection (hatF F : (T → L) → (T → L)) (hatH F) :=
  gc_hatP_hatG F.dual

end CompleteLatticeTense

section CompleteResiduatedTense

attribute [local instance] CompleteCommResiduatedLattice.toCommResiduatedLattice

variable {L T : Type*} [CompleteCommResiduatedLattice L]

/-- Theorem `\label{fuzzthupcomplate}` `(DR1)`, first part:
$\widehat{G}(p_1) \odot \widehat{G}(p_2) \le \widehat{G}(p_1 \odot p_2)$. -/
theorem hatG_mul_le (F : TimeFrame T) (p₁ p₂ : T → L) :
    hatG F p₁ * hatG F p₂ ≤ hatG F (p₁ * p₂) := by
  intro s
  refine le_sInf ?_
  rintro _ ⟨t, hst, rfl⟩
  exact ResiduatedLattice.mul_mono
    (sInf_le (Set.mem_ofPred.mpr ⟨t, hst, rfl⟩)) (sInf_le (Set.mem_ofPred.mpr ⟨t, hst, rfl⟩))

/-- Theorem `\label{fuzzthupcomplate}` `(DR1)`, second part:
$\widehat{G}(p_1 \to p_2) \le \widehat{G}(p_1) \to \widehat{G}(p_2)$. -/
theorem hatG_himp_le (F : TimeFrame T) (p₁ p₂ : T → L) :
    hatG F (p₁ ⇨ p₂) ≤ hatG F p₁ ⇨ hatG F p₂ := by
  intro s
  simp only [Pi.himp_apply]
  rw [← CommResiduatedLattice.mul_le_iff_le_himp]
  exact (hatG_mul_le F p₁ (p₁ ⇨ p₂) s).trans
    ((gc_hatP_hatG F).monotone_u (fun t ↦ CommResiduatedLattice.mul_himp_le (p₁ t) (p₂ t)) s)

/-- Theorem `\label{fuzzthupcomplate}` `(DR2)`:
$\widehat{P}(q_1 \odot q_2) \le \widehat{P}(q_1) \odot \widehat{P}(q_2)$. -/
theorem hatP_mul_le (F : TimeFrame T) (q₁ q₂ : T → L) :
    hatP F (q₁ * q₂) ≤ hatP F q₁ * hatP F q₂ := by
  intro s
  refine sSup_le ?_
  rintro _ ⟨t, hts, rfl⟩
  exact ResiduatedLattice.mul_mono
    (le_sSup (Set.mem_ofPred.mpr ⟨t, hts, rfl⟩)) (le_sSup (Set.mem_ofPred.mpr ⟨t, hts, rfl⟩))

/-- Theorem `\label{fuzzthupcomplate}` `(DR3)`, first part:
$\widehat{H}(q_1) \odot \widehat{H}(q_2) \le \widehat{H}(q_1 \odot q_2)$. -/
theorem hatH_mul_le (F : TimeFrame T) (q₁ q₂ : T → L) :
    hatH F q₁ * hatH F q₂ ≤ hatH F (q₁ * q₂) :=
  hatG_mul_le F.dual q₁ q₂

/-- Theorem `\label{fuzzthupcomplate}` `(DR3)`, second part:
$\widehat{H}(p_1 \to p_2) \le \widehat{H}(p_1) \to \widehat{H}(p_2)$. -/
theorem hatH_himp_le (F : TimeFrame T) (p₁ p₂ : T → L) :
    hatH F (p₁ ⇨ p₂) ≤ hatH F p₁ ⇨ hatH F p₂ :=
  hatG_himp_le F.dual p₁ p₂

/-- Theorem `\label{fuzzthupcomplate}` `(DR4)`:
$\widehat{F}(p_1 \odot p_2) \le \widehat{F}(p_1) \odot \widehat{F}(p_2)$. -/
theorem hatF_mul_le (F : TimeFrame T) (p₁ p₂ : T → L) :
    hatF F (p₁ * p₂) ≤ hatF F p₁ * hatF F p₂ :=
  hatP_mul_le F.dual p₁ p₂

end CompleteResiduatedTense

/-! ### Interaction of Tense Operators with $\boxdot$ and $\Rightarrow$ -/

section TenseResiduatedBridge

variable {α T : Type*} [BoundedCommResiduatedPoset α]

/-- Subset conjunction $C_1 \boxdot C_2$ on $\mathcal{P}_+(A^T)$ equipped with the pointwise
bounded commutative residuated poset structure on `T → α`. -/
noncomputable def piSetBoxdot (hA : IsMLUBComplete α) (C₁ C₂ : NonemptySet (T → α)) :
    NonemptySet (T → α) :=
  @setBoxdot (T → α) BoundedCommResiduatedPoset.pi (IsMLUBComplete.pi fun _ ↦ hA) C₁ C₂

/-- Subset implication $B_1 \Rightarrow B_2$ on $\mathcal{P}_+(A^T)$ equipped with the pointwise
bounded commutative residuated poset structure on `T → α`. -/
noncomputable def piSetRImp (hA : IsMLUBComplete α) (B₁ B₂ : NonemptySet (T → α)) :
    NonemptySet (T → α) :=
  @setRImp (T → α) BoundedCommResiduatedPoset.pi (IsMLUBComplete.pi fun _ ↦ hA) B₁ B₂

private lemma upperBounds_tenseG_eq (hA : IsMLUBComplete α) (F : TimeFrame T)
    (C : NonemptySet (T → α)) (s : T) :
    upperBounds (tenseG hA F C s : Set α) = upperBounds (lowerBounds (futureValues F C s)) := by
  by_cases hex : (futureValues F C s).Nonempty
  · rw [coe_tenseG]
    exact hA.upperBounds_maximals_lowerBounds hex
  · rw [Set.not_nonempty_iff_eq_empty] at hex
    ext u
    simp only [coe_tenseG, hex, lowerBounds_empty, mem_upperBounds, mem_ofPred_eq, mem_univ,
      forall_true_left]
    refine ⟨fun hu y ↦ le_top.trans (hu ⊤ ⟨trivial, fun _ _ _ ↦ le_top⟩), fun hu y _ ↦ hu y⟩

private lemma upperBounds_lowerBounds_tenseP_eq (hA : IsMLUBComplete α) (F : TimeFrame T)
    (D : NonemptySet (T → α)) (s : T) :
    upperBounds (lowerBounds (tenseP hA F D s : Set α)) = upperBounds (pastValues F D s) := by
  by_cases hex : (pastValues F D s).Nonempty
  · rw [coe_tenseP, hA.lowerBounds_minimals_upperBounds hex]
    exact (upperBounds_mono_set (subset_lowerBounds_upperBounds (pastValues F D s))).antisymm
      (subset_upperBounds_lowerBounds (upperBounds (pastValues F D s)))
  · rw [Set.not_nonempty_iff_eq_empty] at hex
    ext u
    simp only [coe_tenseP, hex, upperBounds_empty, mem_upperBounds, mem_lowerBounds,
      mem_ofPred_eq, mem_univ]
    refine ⟨fun _ ↦ trivial,
      fun _ x hx ↦ (hx ⊥ ⟨trivial, fun _ _ _ ↦ bot_le⟩).trans bot_le⟩

/-- Theorem `\label{proptensers}` `(DT1)`, first part:
$G(U(C_1)) \boxdot G(U(C_2)) \le \Min U(G(U(C_1 \boxdot C_2)))$. -/
theorem tenseG_setBoxdot_dt1 (hA : IsMLUBComplete α) (F : TimeFrame T)
    (C₁ C₂ : NonemptySet (T → α)) :
    funRelAll
      (fun s ↦ setBoxdot hA
        (tenseG hA F (NonemptySet.upperBoundsNonempty (C₁ : Set (T → α))) s)
        (tenseG hA F (NonemptySet.upperBoundsNonempty (C₂ : Set (T → α))) s))
      (fun s ↦ NonemptySet.minimalsUpperBounds hA
        (tenseG hA F (NonemptySet.upperBoundsNonempty (piSetBoxdot hA C₁ C₂ : Set (T → α))) s :
          Set α)) := by
  classical
  intro s w hw y hy
  have hy_ub : y ∈ upperBounds (lowerBounds (futureValues F
      (NonemptySet.upperBoundsNonempty (piSetBoxdot hA C₁ C₂ : Set (T → α))) s)) := by
    rw [← upperBounds_tenseG_eq hA]
    exact hy.1
  have h_prod_lb : ∀ x ∈ tenseG hA F (NonemptySet.upperBoundsNonempty (C₁ : Set (T → α))) s,
      ∀ z ∈ tenseG hA F (NonemptySet.upperBoundsNonempty (C₂ : Set (T → α))) s,
      x * z ∈ lowerBounds (futureValues F
        (NonemptySet.upperBoundsNonempty (piSetBoxdot hA C₁ C₂ : Set (T → α))) s) := by
    intro x hx z hz v hv
    obtain ⟨h, hh, t, hst, rfl⟩ := hv
    have h12 : ∀ p₁ ∈ (C₁ : Set (T → α)), ∀ p₂ ∈ (C₂ : Set (T → α)), p₁ t * p₂ t ≤ h t := by
      intro p₁ hp₁ p₂ hp₂
      have hmem : p₁ * p₂ ∈ lowerBounds (upperBounds
          (@Set.image2 (T → α) (T → α) (T → α) (· * ·) (C₁ : Set (T → α)) (C₂ : Set (T → α)))) :=
        subset_lowerBounds_upperBounds _ (Set.mem_image2_of_mem hp₁ hp₂)
      have hh' : h ∈ upperBounds {g : T → α | Maximal (· ∈ lowerBounds (upperBounds
          (@Set.image2 (T → α) (T → α) (T → α) (· * ·)
            (C₁ : Set (T → α)) (C₂ : Set (T → α))))) g} :=
        hh
      rw [(IsMLUBComplete.pi fun _ ↦ hA).upperBounds_maximals_lowerBounds
        ⟨⊤, fun _ _ ↦ le_top⟩] at hh'
      exact hh' hmem t
    have hf₂ : Function.update (fun _ ↦ (⊤ : α)) t (x ⇨ h t) ∈
        NonemptySet.upperBoundsNonempty (C₂ : Set (T → α)) := by
      intro p₂ hp₂ r
      by_cases hrt : r = t
      · subst hrt
        rw [Function.update_self, ← BoundedCommResiduatedPoset.mul_le_iff_le_himp_right]
        have hf₁ : Function.update (fun _ ↦ (⊤ : α)) r (p₂ r ⇨ h r) ∈
            NonemptySet.upperBoundsNonempty (C₁ : Set (T → α)) := by
          intro p₁ hp₁ u
          by_cases hur : u = r
          · subst hur
            rw [Function.update_self, ← BoundedCommResiduatedPoset.mul_le_iff_le_himp]
            exact h12 p₁ hp₁ p₂ hp₂
          · simp [hur]
        have hx_le := hx.1 ⟨Function.update (fun _ ↦ (⊤ : α)) r (p₂ r ⇨ h r), hf₁, r, hst, rfl⟩
        rw [Function.update_self, ← BoundedCommResiduatedPoset.mul_le_iff_le_himp] at hx_le
        exact hx_le
      · simp [hrt]
    have hz_le := hz.1 ⟨Function.update (fun _ ↦ (⊤ : α)) t (x ⇨ h t), hf₂, t, hst, rfl⟩
    rw [Function.update_self, ← BoundedCommResiduatedPoset.mul_le_iff_le_himp_right] at hz_le
    exact hz_le
  refine hw.1 ?_
  simp only [mem_upperBounds, Set.forall_mem_image2]
  intro x hx z hz
  exact hy_ub (h_prod_lb x hx z hz)

/-- Theorem `\label{proptensers}` `(DT1)`, second part:
$G(B_1 \Rightarrow B_2) \le G(U(B_1)) \Rightarrow G(U(B_2))$. -/
theorem tenseG_setRImp_dt1 (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B₁ B₂ : NonemptySet (T → α)) :
    funRelAll
      (tenseG hA F (piSetRImp hA B₁ B₂))
      (fun s ↦ setRImp hA
        (tenseG hA F (NonemptySet.upperBoundsNonempty (B₁ : Set (T → α))) s)
        (tenseG hA F (NonemptySet.upperBoundsNonempty (B₂ : Set (T → α))) s)) := by
  classical
  let K : Set (T → α) :=
    ⋂ b ∈ (B₁ : Set (T → α)), ⋂ d ∈ upperBounds (B₂ : Set (T → α)), Set.Iic (b ⇨ d)
  have hK_ne : K.Nonempty := by
    refine ⟨⊥, ?_⟩
    simp only [K, mem_iInter, mem_Iic]
    intro _ _ _ _
    exact bot_le
  intro s x hx y hy
  refine hy.1 ?_
  simp only [mem_iInter, mem_Iic]
  intro w hw u hu
  rw [upperBounds_tenseG_eq hA] at hu
  rw [← BoundedCommResiduatedPoset.mul_le_iff_le_himp]
  refine hu ?_
  rintro _ ⟨h, hh, t, hst, rfl⟩
  rw [BoundedCommResiduatedPoset.mul_le_iff_le_himp_right]
  have hf₁ : Function.update (fun _ ↦ (⊤ : α)) t (x ⇨ h t) ∈
      NonemptySet.upperBoundsNonempty (B₁ : Set (T → α)) := by
    intro p₁ hp₁ a
    by_cases hat : a = t
    · subst hat
      rw [Function.update_self, ← BoundedCommResiduatedPoset.mul_le_iff_le_himp_right,
        BoundedCommResiduatedPoset.mul_le_iff_le_himp]
      have hub : p₁ ⇨ h ∈ upperBounds K := by
        intro f hf
        simp only [K, mem_iInter, mem_Iic] at hf
        exact hf p₁ hp₁ h hh
      obtain ⟨q₀, hq₀, hq₀_le⟩ := (IsMLUBComplete.pi fun _ ↦ hA).1 K hK_ne (p₁ ⇨ h) hub
      have hx_le : x ≤ q₀ a := hx.1 ⟨q₀, hq₀, a, hst, rfl⟩
      exact hx_le.trans (hq₀_le a)
    · simp [hat]
  have hw_le := hw.1 ⟨Function.update (fun _ ↦ (⊤ : α)) t (x ⇨ h t), hf₁, t, hst, rfl⟩
  simpa using hw_le

/-- Theorem `\label{proptensers}` `(DT2)`:
$L(P(D_1 \boxdot D_2)) \le U(L(P(D_1)) \boxdot L(P(D_2)))$. -/
theorem tenseP_setBoxdot_dt2 (hA : IsMLUBComplete α) (F : TimeFrame T)
    (D₁ D₂ : NonemptySet (T → α)) :
    funRelAll
      (fun s ↦ NonemptySet.lowerBoundsNonempty (tenseP hA F (piSetBoxdot hA D₁ D₂) s : Set α))
      (fun s ↦ NonemptySet.upperBoundsNonempty
        (setBoxdot hA
          (NonemptySet.lowerBoundsNonempty (tenseP hA F D₁ s : Set α))
          (NonemptySet.lowerBoundsNonempty (tenseP hA F D₂ s : Set α)) : Set α)) := by
  classical
  intro s x hx u hu
  have hu_box : u ∈ upperBounds (setBoxdot hA
      (NonemptySet.lowerBoundsNonempty (tenseP hA F D₁ s : Set α))
      (NonemptySet.lowerBoundsNonempty (tenseP hA F D₂ s : Set α)) : Set α) := hu
  rw [coe_setBoxdot, hA.upperBounds_maximals_lowerBounds ⟨⊤, fun _ _ ↦ le_top⟩] at hu_box
  have hu' : u ∈ upperBounds (Set.image2 (· * ·)
      (lowerBounds (tenseP hA F D₁ s : Set α))
      (lowerBounds (tenseP hA F D₂ s : Set α))) :=
    upperBounds_mono_set (subset_lowerBounds_upperBounds _) hu_box
  have hu_past : u ∈ upperBounds (pastValues F (piSetBoxdot hA D₁ D₂) s) := by
    rintro _ ⟨h, hh, t, hts, rfl⟩
    have h12 : ∀ p₁ ∈ (D₁ : Set (T → α)), ∀ p₂ ∈ (D₂ : Set (T → α)), p₁ t * p₂ t ≤ u := by
      intro p₁ hp₁ p₂ hp₂
      have hp₁_ub : p₁ t ⇨ u ∈ upperBounds (pastValues F D₂ s) := by
        rintro _ ⟨q₂, hq₂, r, hrs, rfl⟩
        have hq₂_ub : q₂ r ⇨ u ∈ upperBounds (pastValues F D₁ s) := by
          rintro _ ⟨q₁, hq₁, k, hks, rfl⟩
          rw [← BoundedCommResiduatedPoset.mul_le_iff_le_himp]
          exact hu' (Set.mem_image2_of_mem
            (fun y hy ↦ hy.1 ⟨q₁, hq₁, k, hks, rfl⟩)
            (fun y hy ↦ hy.1 ⟨q₂, hq₂, r, hrs, rfl⟩))
        rw [← BoundedCommResiduatedPoset.mul_le_iff_le_himp_right,
          BoundedCommResiduatedPoset.mul_le_iff_le_himp]
        exact hq₂_ub ⟨p₁, hp₁, t, hts, rfl⟩
      rw [BoundedCommResiduatedPoset.mul_le_iff_le_himp_right]
      exact hp₁_ub ⟨p₂, hp₂, t, hts, rfl⟩
    have hfun : Function.update (fun _ ↦ (⊤ : α)) t u ∈ upperBounds
        (@Set.image2 (T → α) (T → α) (T → α) (· * ·) (D₁ : Set (T → α)) (D₂ : Set (T → α))) := by
      simp only [mem_upperBounds, Set.forall_mem_image2]
      intro p₁ hp₁ p₂ hp₂ r
      by_cases hrt : r = t
      · subst hrt
        simpa using h12 p₁ hp₁ p₂ hp₂
      · simp [hrt]
    simpa using hh.1 hfun t
  rw [← upperBounds_lowerBounds_tenseP_eq hA] at hu_past
  exact hu_past hx

/-- Theorem `\label{proptensers}` `(DT3)`, first part:
$H(U(C_1)) \boxdot H(U(C_2)) \le \Min U(H(U(C_1 \boxdot C_2)))$. -/
theorem tenseH_setBoxdot_dt3 (hA : IsMLUBComplete α) (F : TimeFrame T)
    (C₁ C₂ : NonemptySet (T → α)) :
    funRelAll
      (fun s ↦ setBoxdot hA
        (tenseH hA F (NonemptySet.upperBoundsNonempty (C₁ : Set (T → α))) s)
        (tenseH hA F (NonemptySet.upperBoundsNonempty (C₂ : Set (T → α))) s))
      (fun s ↦ NonemptySet.minimalsUpperBounds hA
        (tenseH hA F (NonemptySet.upperBoundsNonempty (piSetBoxdot hA C₁ C₂ : Set (T → α))) s :
          Set α)) :=
  tenseG_setBoxdot_dt1 hA F.dual C₁ C₂

/-- Theorem `\label{proptensers}` `(DT3)`, second part:
$H(B_1 \Rightarrow B_2) \le H(U(B_1)) \Rightarrow H(U(B_2))$. -/
theorem tenseH_setRImp_dt3 (hA : IsMLUBComplete α) (F : TimeFrame T)
    (B₁ B₂ : NonemptySet (T → α)) :
    funRelAll
      (tenseH hA F (piSetRImp hA B₁ B₂))
      (fun s ↦ setRImp hA
        (tenseH hA F (NonemptySet.upperBoundsNonempty (B₁ : Set (T → α))) s)
        (tenseH hA F (NonemptySet.upperBoundsNonempty (B₂ : Set (T → α))) s)) :=
  tenseG_setRImp_dt1 hA F.dual B₁ B₂

/-- Theorem `\label{proptensers}` `(DT4)`:
$L(F(D_1 \boxdot D_2)) \le U(L(F(D_1)) \boxdot L(F(D_2)))$. -/
theorem tenseF_setBoxdot_dt4 (hA : IsMLUBComplete α) (F : TimeFrame T)
    (D₁ D₂ : NonemptySet (T → α)) :
    funRelAll
      (fun s ↦ NonemptySet.lowerBoundsNonempty (tenseF hA F (piSetBoxdot hA D₁ D₂) s : Set α))
      (fun s ↦ NonemptySet.upperBoundsNonempty
        (setBoxdot hA
          (NonemptySet.lowerBoundsNonempty (tenseF hA F D₁ s : Set α))
          (NonemptySet.lowerBoundsNonempty (tenseF hA F D₂ s : Set α)) : Set α)) :=
  tenseP_setBoxdot_dt2 hA F.dual D₁ D₂

end TenseResiduatedBridge

end Papers.arxiv_2406_20034
