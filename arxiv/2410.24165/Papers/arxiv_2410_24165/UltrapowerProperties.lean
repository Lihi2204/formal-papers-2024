module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Ross, "Egyptian fractions on
   groups", arXiv:2410.24165, https://arxiv.org/abs/2410.24165. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.TopologicalMonad

import Mathlib.Order.Filter.FilterProduct

/-!
# Ultrapower Properties of Topological and Ordered Groups

This module formalizes Section 3 of David A. Ross,
"Egyptian fractions on groups" (`arXiv:2410.24165`), connecting the paper's notation and
properties `(S1)`–`(S3)`, `(G1)`–`(G3)`, `(A1)`, and `(T1)`–`(T4)` directly to the canonical
saturated ultrapower infrastructure in `PaperLib.ModelTheory.Saturation`.

## Main declarations

- `monadSet_disjoint_of_t2`: Hausdorff separation of monads (`\mu(a) \cap \mu(b) = \emptyset`).
- `GroupTerm`, `GroupAtom`, `GroupAtom.Holds`, `starTupleSet_groupAtom`: syntactic group
  equations and inequalities with parameters from `G`, establishing property `(A1)`
  in full generality alongside the concrete ray transfer `starSet_le_const_example`.
- `exists_saturatedUltrapower`, `saturatedUltrapower_S1_boolean`,
  `saturatedUltrapower_S2_finite`, `saturatedUltrapower_S2_infinite`,
  `saturatedUltrapower_S3_iInter`, `ultrapower_G2_injective`,
  `ultrapower_G3_pointwise`, `ultrapower_T1_T2_hom`,
  `saturatedUltrapower_T3_isOpen`, `saturatedUltrapower_T4_isCompact`:
  properties `(S1)`–`(S3)`, `(G1)`–`(G3)`, `(A1)`, and `(T1)`–`(T4)` of Theorem
  `\label{thm:properties}`.

## Source correspondence

- `main.tex` (`arXiv:2410.24165`), Section 3:
  - Hausdorff disjointness of monads (`main.tex:218-219`): `monadSet_disjoint_of_t2`.
  - Saturated ultrapower existence (`main.tex:227`): `exists_saturatedUltrapower`.
  - Properties `(S1)`–`(S3)` (`main.tex:228-238`): `saturatedUltrapower_S1_boolean`,
    `saturatedUltrapower_S2_finite`, `saturatedUltrapower_S2_infinite`,
    `saturatedUltrapower_S3_iInter`.
  - Properties `(G1)`–`(G3)` (`main.tex:239-244`): `ultrapower_G2_injective`,
    `ultrapower_G3_pointwise`.
  - Property `(A1)` and example (`main.tex:246-250, 270`): `GroupTerm`, `GroupAtom`,
    `starTupleSet_groupAtom`, `starSet_le_const_example`.
  - Properties `(T1)`–`(T4)` (`main.tex:252-258`): `ultrapower_T1_T2_hom`,
    `saturatedUltrapower_T3_isOpen`, `saturatedUltrapower_T4_isCompact`.

## Formalization Notes

None for the declarations in this module (with the standing assumption of Section 3.1 that
`G` is nonempty when invoking `(S3)` with empty index set `J = ∅` and `n > 0`).
-/

public section

namespace Papers.arxiv_2410_24165

open Filter Set Topology Ultrafilter
open scoped Pointwise

universe u v w

section HausdorffMonads

/-- In a Hausdorff topological space `G`, distinct points `a ≠ b` have disjoint monads
`μ(a) ∩ μ(b) = ∅`. -/
theorem monadSet_disjoint_of_t2 {I : Type v} (U : Ultrafilter I) {G : Type u}
    [TopologicalSpace G] [T2Space G] {a b : G} (hab : a ≠ b) :
    U.monadSet a ∩ U.monadSet b = ∅ :=
  U.monadSet_inter_monadSet_eq_empty hab

end HausdorffMonads

section GroupEquationsAndInequalities

/-- A group term in `n` free variables (`Fin n`) with arbitrary parameters from `G`,
supporting `0`, unary `-`, and binary `+` without assuming commutativity. -/
inductive GroupTerm (G : Type u) (n : ℕ) : Type u
  | var (k : Fin n)
  | const (g : G)
  | zero
  | neg (t : GroupTerm G n)
  | add (s t : GroupTerm G n)

/-- Evaluation of a `GroupTerm` in an additive group `G` at a tuple `a : Fin n → G`. -/
def GroupTerm.eval {G : Type u} [AddGroup G] {n : ℕ} :
    GroupTerm G n → (Fin n → G) → G
  | .var k, a => a k
  | .const g, _ => g
  | .zero, _ => 0
  | .neg t, a => -t.eval a
  | .add s t, a => s.eval a + t.eval a

/-- Lifting parameters of a `GroupTerm` along the diagonal embedding `G → *G`. -/
def GroupTerm.mapConst {I : Type v} (U : Ultrafilter I) {G : Type u} {n : ℕ} :
    GroupTerm G n → GroupTerm (Germ (U : Filter I) G) n
  | .var k => .var k
  | .const g => .const (g : Germ (U : Filter I) G)
  | .zero => .zero
  | .neg t => .neg (t.mapConst U)
  | .add s t => .add (s.mapConst U) (t.mapConst U)

@[simp]
lemma GroupTerm.eval_var {G : Type u} [AddGroup G] {n : ℕ}
    (k : Fin n) (a : Fin n → G) : (GroupTerm.var k : GroupTerm G n).eval a = a k := by
  rfl

@[simp]
lemma GroupTerm.eval_const {G : Type u} [AddGroup G] {n : ℕ}
    (g : G) (a : Fin n → G) : (GroupTerm.const g : GroupTerm G n).eval a = g := by
  rfl

@[simp]
lemma GroupTerm.eval_zero {G : Type u} [AddGroup G] {n : ℕ}
    (a : Fin n → G) : (GroupTerm.zero : GroupTerm G n).eval a = 0 := by
  rfl

@[simp]
lemma GroupTerm.eval_neg {G : Type u} [AddGroup G] {n : ℕ}
    (t : GroupTerm G n) (a : Fin n → G) : (GroupTerm.neg t).eval a = -t.eval a := by
  rfl

@[simp]
lemma GroupTerm.eval_add {G : Type u} [AddGroup G] {n : ℕ}
    (s t : GroupTerm G n) (a : Fin n → G) :
    (GroupTerm.add s t).eval a = s.eval a + t.eval a := by
  rfl

@[simp]
lemma GroupTerm.mapConst_var {I : Type v} (U : Ultrafilter I) {G : Type u} {n : ℕ}
    (k : Fin n) : (GroupTerm.var k : GroupTerm G n).mapConst U = .var k := by
  rfl

@[simp]
lemma GroupTerm.mapConst_const {I : Type v} (U : Ultrafilter I) {G : Type u} {n : ℕ}
    (g : G) :
    (GroupTerm.const g : GroupTerm G n).mapConst U = .const (g : Germ (U : Filter I) G) := by
  rfl

@[simp]
lemma GroupTerm.mapConst_zero {I : Type v} (U : Ultrafilter I) {G : Type u} {n : ℕ} :
    (GroupTerm.zero : GroupTerm G n).mapConst U = .zero := by
  rfl

@[simp]
lemma GroupTerm.mapConst_neg {I : Type v} (U : Ultrafilter I) {G : Type u} {n : ℕ}
    (t : GroupTerm G n) : (GroupTerm.neg t).mapConst U = .neg (t.mapConst U) := by
  rfl

@[simp]
lemma GroupTerm.mapConst_add {I : Type v} (U : Ultrafilter I) {G : Type u} {n : ℕ}
    (s t : GroupTerm G n) :
    (GroupTerm.add s t).mapConst U = .add (s.mapConst U) (t.mapConst U) := by
  rfl

/-- Evaluating a lifted `GroupTerm` on a tuple of germs equals the germ of pointwise
evaluations. -/
theorem GroupTerm.eval_mapConst_coe {I : Type v} (U : Ultrafilter I) {G : Type u}
    [AddGroup G] {n : ℕ} (t : GroupTerm G n) (f : Fin n → I → G) :
    (t.mapConst U).eval (fun k ↦ (f k : Germ (U : Filter I) G)) =
      ((fun i ↦ t.eval (fun k ↦ f k i)) : Germ (U : Filter I) G) := by
  induction t with
  | var k => rfl
  | const g => rfl
  | zero => rfl
  | neg t ih => simp [ih]; rfl
  | add s t ihs iht => simp [ihs, iht]; rfl

/-- Atomic group equations (`=`) and inequalities (`≤`, `<`) in `n` variables with
parameters from `G`. -/
inductive GroupAtom (G : Type u) (n : ℕ) : Type u
  | eq (s t : GroupTerm G n)
  | le (s t : GroupTerm G n)
  | lt (s t : GroupTerm G n)

/-- Truth of a `GroupAtom` at a tuple `a : Fin n → G`. -/
def GroupAtom.Holds {G : Type u} [AddGroup G] [LE G] [LT G] {n : ℕ} :
    GroupAtom G n → (Fin n → G) → Prop
  | .eq s t, a => s.eval a = t.eval a
  | .le s t, a => s.eval a ≤ t.eval a
  | .lt s t, a => s.eval a < t.eval a

/-- Lifting parameters of a `GroupAtom` along the diagonal embedding `G → *G`. -/
def GroupAtom.mapConst {I : Type v} (U : Ultrafilter I) {G : Type u} {n : ℕ} :
    GroupAtom G n → GroupAtom (Germ (U : Filter I) G) n
  | .eq s t => .eq (s.mapConst U) (t.mapConst U)
  | .le s t => .le (s.mapConst U) (t.mapConst U)
  | .lt s t => .lt (s.mapConst U) (t.mapConst U)

@[simp]
lemma GroupAtom.holds_eq {G : Type u} [AddGroup G] [LE G] [LT G] {n : ℕ}
    (s t : GroupTerm G n) (a : Fin n → G) :
    (GroupAtom.eq s t).Holds a ↔ s.eval a = t.eval a := by
  rfl

@[simp]
lemma GroupAtom.holds_le {G : Type u} [AddGroup G] [LE G] [LT G] {n : ℕ}
    (s t : GroupTerm G n) (a : Fin n → G) :
    (GroupAtom.le s t).Holds a ↔ s.eval a ≤ t.eval a := by
  rfl

@[simp]
lemma GroupAtom.holds_lt {G : Type u} [AddGroup G] [LE G] [LT G] {n : ℕ}
    (s t : GroupTerm G n) (a : Fin n → G) :
    (GroupAtom.lt s t).Holds a ↔ s.eval a < t.eval a := by
  rfl

@[simp]
lemma GroupAtom.mapConst_eq {I : Type v} (U : Ultrafilter I) {G : Type u} {n : ℕ}
    (s t : GroupTerm G n) :
    (GroupAtom.eq s t).mapConst U = .eq (s.mapConst U) (t.mapConst U) := by
  rfl

@[simp]
lemma GroupAtom.mapConst_le {I : Type v} (U : Ultrafilter I) {G : Type u} {n : ℕ}
    (s t : GroupTerm G n) :
    (GroupAtom.le s t).mapConst U = .le (s.mapConst U) (t.mapConst U) := by
  rfl

@[simp]
lemma GroupAtom.mapConst_lt {I : Type v} (U : Ultrafilter I) {G : Type u} {n : ℕ}
    (s t : GroupTerm G n) :
    (GroupAtom.lt s t).mapConst U = .lt (s.mapConst U) (t.mapConst U) := by
  rfl

/-- Property `(A1)`: for any group equation or inequality `φ` with parameters from `G`, the
internal star extension `*( {a ∈ G^n | φ(a)} )` coincides with the solution set of `φ` in
`(*G)^n`. -/
theorem starTupleSet_groupAtom {I : Type v} (U : Ultrafilter I) {G : Type u}
    [AddGroup G] [PartialOrder G] {n : ℕ} (φ : GroupAtom G n) :
    U.starTupleSet {a : Fin n → G | φ.Holds a} =
      {x : Fin n → Germ (U : Filter I) G | (φ.mapConst U).Holds x} := by
  ext x
  obtain ⟨f, rfl⟩ := U.exists_tuple_rep x
  cases φ with
  | eq s t =>
    simp only [coe_mem_starTupleSet, mem_ofPred_eq, GroupAtom.holds_eq, GroupAtom.mapConst_eq,
      GroupTerm.eval_mapConst_coe]
    exact Germ.coe_eq.symm
  | le s t =>
    simp only [coe_mem_starTupleSet, mem_ofPred_eq, GroupAtom.holds_le, GroupAtom.mapConst_le,
      GroupTerm.eval_mapConst_coe]
    exact Germ.coe_le.symm
  | lt s t =>
    simp only [coe_mem_starTupleSet, mem_ofPred_eq, GroupAtom.holds_lt, GroupAtom.mapConst_lt,
      GroupTerm.eval_mapConst_coe]
    exact Germ.coe_lt.symm

/-- Paper example for `(A1)`: for fixed `a ∈ G`, `*{g ∈ G | g ≤ a} = {g ∈ *G | g ≤ *a}`. -/
theorem starSet_le_const_example {I : Type v} (U : Ultrafilter I) {G : Type u}
    [Preorder G] (a : G) :
    U.starSet {g : G | g ≤ a} = {g : Germ (U : Filter I) G | g ≤ (a : Germ (U : Filter I) G)} :=
  U.starSet_Iic a

end GroupEquationsAndInequalities

section TheoremProperties

/-- For every type `G`, there exist an index set `I` and an ultrafilter `U` on `I` whose
ultrapower `*G` is saturated (satisfying `(S1)`–`(S3)` and `(G1)`–`(T4)` below). -/
theorem exists_saturatedUltrapower (G : Type u) :
    ∃ (I : Type u) (U : Ultrafilter I), U.IsSaturatedUltrapower G :=
  Ultrafilter.exists_isSaturatedUltrapower G

/-- Property `(S1)`: the star extension on `P(G^n)` preserves empty, univ, diagonal
membership, monotonicity, unions, intersections, and set differences. -/
theorem saturatedUltrapower_S1_boolean {I : Type v} (U : Ultrafilter I) (G : Type u)
    (n : ℕ) (A B : Set (Fin n → G)) :
    U.starTupleSet (∅ : Set (Fin n → G)) = ∅ ∧
      U.starTupleSet (Set.univ : Set (Fin n → G)) = Set.univ ∧
      (∀ a ∈ A, (fun k ↦ (a k : Germ (U : Filter I) G)) ∈ U.starTupleSet A) ∧
      (A ⊆ B → U.starTupleSet A ⊆ U.starTupleSet B) ∧
      U.starTupleSet (A ∪ B) = U.starTupleSet A ∪ U.starTupleSet B ∧
      U.starTupleSet (A ∩ B) = U.starTupleSet A ∩ U.starTupleSet B ∧
      U.starTupleSet (A \ B) = U.starTupleSet A \ U.starTupleSet B :=
  ⟨U.starTupleSet_empty, U.starTupleSet_univ, fun _ ha ↦ (U.const_mem_starTupleSet).mpr ha,
    U.starTupleSet_mono, U.starTupleSet_union A B, U.starTupleSet_inter A B,
    U.starTupleSet_sdiff A B⟩

/-- Property `(S2)` (finite case): if `A ⊆ G^n` is finite then `*A` equals the diagonal
image of `A`. -/
theorem saturatedUltrapower_S2_finite {I : Type v} (U : Ultrafilter I) {G : Type u}
    {n : ℕ} {A : Set (Fin n → G)} (hA : A.Finite) :
    U.starTupleSet A = (fun a k ↦ (a k : Germ (U : Filter I) G)) '' A :=
  U.starTupleSet_eq_image_of_finite hA

/-- Property `(S2)` (infinite case): in a saturated ultrapower, if `A ⊆ G^n` is infinite
then the diagonal image of `A` is a strict subset of `*A`. -/
theorem saturatedUltrapower_S2_infinite {I : Type v} {U : Ultrafilter I} {G : Type u}
    (hU : U.IsSaturatedUltrapower G) {n : ℕ} {A : Set (Fin n → G)} (hA : A.Infinite) :
    (fun a k ↦ (a k : Germ (U : Filter I) G)) '' A ⊂ U.starTupleSet A :=
  hU.image_ssubset_starTupleSet_of_infinite hA

/-- Property `(S3)`: in a saturated ultrapower, any family `{A_j}_{j ∈ J}` of subsets of
`G^n` with the finite intersection property has nonempty `⋂ j, *A_j`. -/
theorem saturatedUltrapower_S3_iInter {I : Type v} {U : Ultrafilter I} {G : Type u}
    (hU : U.IsSaturatedUltrapower G) {n : ℕ} {J : Type w} {A : J → Set (Fin n → G)}
    (hA : ∀ s : Finset J, (⋂ j ∈ s, A j).Nonempty) :
    (⋂ j : J, U.starTupleSet (A j)).Nonempty :=
  hU.iInter_starTupleSet_nonempty hA

/-- Properties `(G1)` and `(G2)`: `*G` carries the additive group structure `(G1)` with identity
`(0 : G)` and `g ↦ *g` (`Germ.constAddMonoidHom`) is an injective additive group homomorphism
`G →+ *G` `(G2)`. -/
theorem ultrapower_G2_injective {I : Type v} (U : Ultrafilter I) (G : Type u)
    [AddGroup G] :
    Function.Injective (Germ.constAddMonoidHom (U : Filter I) : G →+ Germ (U : Filter I) G) :=
  Germ.constAddMonoidHom_injective

/-- Property `(G3)`: `*(A + B) = *A + *B` and `*(-A) = -(*A)` for subsets `A, B ⊆ G`. -/
theorem ultrapower_G3_pointwise {I : Type v} (U : Ultrafilter I) {G : Type u}
    [AddGroup G] (A B : Set G) :
    U.starSet (A + B) = U.starSet A + U.starSet B ∧ U.starSet (-A) = -U.starSet A :=
  ⟨U.starSet_add A B, U.starSet_neg A⟩

/-- Properties `(T1)` and `(T2)`: in a Hausdorff topological additive group `G`, `NS(G)` is
closed under `+`, `-`, and `0` (forming an additive subgroup of `*G`) and `st` preserves `+`,
`-`, and `0` on `NS(G)` (matching `stAddMonoidHom : nearstandardSubgroup G →+ G`). -/
theorem ultrapower_T1_T2_hom {I : Type v} (U : Ultrafilter I) (G : Type u)
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] :
    (∀ x y, x ∈ U.nearstandard G → y ∈ U.nearstandard G →
        x + y ∈ U.nearstandard G ∧ U.st (x + y) = U.st x + U.st y) ∧
      (∀ x, x ∈ U.nearstandard G → -x ∈ U.nearstandard G ∧ U.st (-x) = -U.st x) ∧
      ((0 : Germ (U : Filter I) G) ∈ U.nearstandard G ∧
        U.st (0 : Germ (U : Filter I) G) = 0) :=
  ⟨fun _ _ hx hy ↦
      ⟨(U.nearstandardSubgroup G).add_mem hx hy, U.st_add hx hy⟩,
    fun _ hx ↦ ⟨(U.nearstandardSubgroup G).neg_mem hx, U.st_neg hx⟩,
    ⟨U.const_mem_nearstandard 0, U.st_zero⟩⟩

/-- Property `(T3)`: Robinson openness criterion (`IsOpen u`, `st⁻¹(u) ⊆ *u`, and
`∀ g ∈ u, μ(g) ⊆ *u` are equivalent). -/
theorem saturatedUltrapower_T3_isOpen {I : Type v} {U : Ultrafilter I} {G : Type u}
    [TopologicalSpace G] [T2Space G] (hU : U.IsSaturatedUltrapower G) (u : Set G) :
    [IsOpen u,
      {h : Germ (U : Filter I) G | h ∈ U.nearstandard G ∧ U.st h ∈ u} ⊆ U.starSet u,
      ∀ g ∈ u, U.monadSet g ⊆ U.starSet u].TFAE :=
  hU.isOpen_tfae u

/-- Property `(T4)`: Robinson compactness criterion (`IsCompact K`, `*K ⊆ st⁻¹(K)`, and
`∀ h ∈ *K, ∃ g ∈ K, h ∈ μ(g)` are equivalent). -/
theorem saturatedUltrapower_T4_isCompact {I : Type v} {U : Ultrafilter I} {G : Type u}
    [TopologicalSpace G] [T2Space G] (hU : U.IsSaturatedUltrapower G) (K : Set G) :
    [IsCompact K,
      U.starSet K ⊆ {h : Germ (U : Filter I) G | h ∈ U.nearstandard G ∧ U.st h ∈ K},
      ∀ h ∈ U.starSet K, ∃ g ∈ K, h ∈ U.monadSet g].TFAE :=
  hU.isCompact_tfae K

end TheoremProperties

end Papers.arxiv_2410_24165
