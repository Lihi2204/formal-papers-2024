module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: LeRoy B. Beasley, "Graph Cordiality --
   Extremes and Preservers", arXiv:2408.13853, https://arxiv.org/abs/2408.13853. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_13853/README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases

/-!
# Friendly Labelings and Cordial Undirected Graphs

Formalizes the vertex/edge friendliness and cordiality definitions from Section 2 of *Graph
Cordiality -- Extremes and Preservers* (`arXiv:2408.13853`), including $(\mathbb{Z}_2, +)$-cordial
and $(\mathbb{Z}_2, \times)$-cordial graphs, Remark 2.1 on subtraction / absolute-difference
equivalences and non-isolated vertex restriction ($2K_2$ vs.\ $2K_2 \sqcup K_1$), isomorphism and
embedding invariance, and edge-counting characterizations.

## Main declarations

- `labelCount`, `IsFriendly`, `IsKFriendly`, `IsBinaryFriendly`
- `inducedEdgeLabel`, `IsGraphCordial`, `IsKCordial`, `IsCordial`, `IsAddCordial`,
  `IsProdCordial`
- `isAddCordial_iff_sub`, `isAddCordial_iff_abs_sub`
- `iso_isGraphCordial_iff`, `iso_isAddCordial_iff`, `iso_isProdCordial_iff`,
  `map_isGraphCordial_iff`, `map_isAddCordial_iff`, `map_isProdCordial_iff`
- `isAddCordial_iff_counts`, `isProdCordial_iff_counts`
- `not_isAddCordial_twoK2`, `not_isAddCordial_twoK2PlusIsolated`,
  `exists_allVertsFriendly_twoK2_fin5`

## Source correspondence

- `main.tex`:
  - Section 2 (`main.tex:140-144, 152`): `IsFriendly`, `IsKFriendly`, `IsBinaryFriendly`,
    `IsGraphCordial`, `IsKCordial`, `IsCordial`, `IsAddCordial`, `IsProdCordial`.
  - Remark (`main.tex:145-146`): `isAddCordial_iff_sub`, `isAddCordial_iff_abs_sub`,
    `not_isAddCordial_twoK2`, `not_isAddCordial_twoK2PlusIsolated`,
    `exists_allVertsFriendly_twoK2_fin5`.

## Formalization Notes

None in Section 2 (the non-isolated vertex restriction in Remark 2.1 is formalized faithfully).
-/

public section

namespace Papers.arxiv_2408_13853

open Finset Function

/-! ### 1. Friendly Set Labelings -/

section Friendly

variable {Z Z' A B : Type*}

/-- Number of elements of `Z` assigned label `a : A` by `f : Z → A`. -/
noncomputable def labelCount (f : Z → A) (a : A) : ℕ := Set.ncard (f ⁻¹' {a})

/-- Definitional unfolding of `labelCount`. -/
theorem labelCount_def (f : Z → A) (a : A) :
    labelCount f a = Set.ncard (f ⁻¹' {a}) := by rfl

/-- On a finite domain with decidable target equality, `labelCount` is a `Finset.filter` card. -/
theorem labelCount_eq_card_filter [Fintype Z] [DecidableEq A] (f : Z → A) (a : A) :
    labelCount f a = #(Finset.univ.filter fun z ↦ f z = a) := by
  have hset : (f ⁻¹' {a} : Set Z) = ↑(Finset.univ.filter fun z ↦ f z = a) := by
    ext z; simp
  rw [labelCount_def, hset, Set.ncard_coe_finset]

/-- Reindexing along an equivalence preserves `labelCount`. -/
@[simp] theorem labelCount_comp_equiv (e : Z' ≃ Z) (f : Z → A) (a : A) :
    labelCount (f ∘ e) a = labelCount f a := by
  rw [labelCount_def, labelCount_def]
  change Set.ncard (e ⁻¹' (f ⁻¹' {a})) = Set.ncard (f ⁻¹' {a})
  have hImg : f ⁻¹' {a} = e '' (e ⁻¹' (f ⁻¹' {a})) := (e.image_preimage _).symm
  conv_rhs => rw [hImg]
  exact (Set.ncard_image_of_injective _ e.injective).symm

/-- Reindexing along a bijection preserves `labelCount`. -/
theorem labelCount_comp_bij {e : Z' → Z} (he : Bijective e) (f : Z → A) (a : A) :
    labelCount (f ∘ e) a = labelCount f a :=
  labelCount_comp_equiv (Equiv.ofBijective e he) f a

/-- `labelCount f a` is at most `Fintype.card Z`. -/
theorem labelCount_le_card [Fintype Z] (f : Z → A) (a : A) :
    labelCount f a ≤ Fintype.card Z := by
  classical
  rw [labelCount_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Summing `labelCount f a` over a finite label set `A` equals `Fintype.card Z`. -/
theorem sum_labelCount [Fintype Z] [Fintype A] (f : Z → A) :
    ∑ a : A, labelCount f a = Fintype.card Z := by
  classical
  simp_rw [labelCount_eq_card_filter]
  rw [← Finset.card_biUnion]
  · congr 1
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    exact ⟨f z, rfl⟩
  · intro a _ b _ hab
    change Disjoint (Finset.univ.filter fun z ↦ f z = a) (Finset.univ.filter fun z ↦ f z = b)
    rw [Finset.disjoint_left]
    intro z hza hzb
    simp only [Finset.mem_filter] at hza hzb
    exact hab (hza.2.symm.trans hzb.2)

/-- Binary `ZMod 2` fiber counts sum to `Fintype.card Z`. -/
theorem labelCount_zmod2_sum [Fintype Z] (f : Z → ZMod 2) :
    labelCount f 0 + labelCount f 1 = Fintype.card Z := by
  have h := sum_labelCount f
  rw [show (∑ a : ZMod 2, labelCount f a) = labelCount f 0 + labelCount f 1 from
    Fin.sum_univ_two _] at h
  exact h

/-- Ternary `ZMod 3` fiber counts sum to `Fintype.card Z`. -/
theorem labelCount_zmod3_sum [Fintype Z] (f : Z → ZMod 3) :
    labelCount f 0 + labelCount f 1 + labelCount f 2 = Fintype.card Z := by
  have h := sum_labelCount f
  rw [show (∑ a : ZMod 3, labelCount f a) =
      labelCount f 0 + labelCount f 1 + labelCount f 2 from Fin.sum_univ_three _] at h
  exact h

/-- A labeling `f : Z → A` is `A`-friendly if `Z` is finite and all fiber cardinalities differ
by at most `1`. -/
def IsFriendly (f : Z → A) : Prop :=
  Finite Z ∧ ∀ i j : A, Int.natAbs ((labelCount f i : ℤ) - labelCount f j) ≤ 1

/-- Definitional unfolding of `IsFriendly`. -/
theorem isFriendly_def (f : Z → A) :
    IsFriendly f = (Finite Z ∧ ∀ i j : A, Int.natAbs ((labelCount f i : ℤ) - labelCount f j) ≤ 1) :=
  by rfl

/-- Domain finiteness implied by `IsFriendly`. -/
theorem IsFriendly.finite {f : Z → A} (hf : IsFriendly f) : Finite Z := hf.1

/-- Natural-number characterization of `IsFriendly` on a finite domain. -/
@[simp] theorem isFriendly_iff [Finite Z] (f : Z → A) :
    IsFriendly f ↔ ∀ i j : A, labelCount f i ≤ labelCount f j + 1 := by
  rw [isFriendly_def]
  refine and_iff_right ‹_› |>.trans ?_
  constructor
  · intro h i j
    have hij := h i j
    omega
  · intro h i j
    have h1 := h i j
    have h2 := h j i
    omega

/-- Any labeling of an empty set is friendly. -/
theorem isFriendly_of_isEmpty [IsEmpty Z] (f : Z → A) : IsFriendly f := by
  rw [isFriendly_iff]
  intro i j
  rw [labelCount_def, Set.eq_empty_of_isEmpty (f ⁻¹' {i}), Set.ncard_empty]
  omega

/-- Binary `ZMod 2` friendliness characterization. -/
theorem isFriendly_zmod2_iff [Finite Z] (f : Z → ZMod 2) :
    IsFriendly f ↔ labelCount f 0 ≤ labelCount f 1 + 1 ∧ labelCount f 1 ≤ labelCount f 0 + 1 := by
  rw [isFriendly_iff]
  constructor
  · intro h; exact ⟨h 0 1, h 1 0⟩
  · intro ⟨h01, h10⟩ i j
    fin_cases i <;> fin_cases j <;> first | exact le_self_add | exact h01 | exact h10

/-- Upper-bound form of binary `ZMod 2` friendliness: both label counts are at most `⌈|Z|/2⌉`. -/
theorem isFriendly_zmod2_iff_le_ceil [Fintype Z] (f : Z → ZMod 2) :
    IsFriendly f ↔
      labelCount f 0 ≤ (Fintype.card Z + 1) / 2 ∧ labelCount f 1 ≤ (Fintype.card Z + 1) / 2 := by
  rw [isFriendly_zmod2_iff]
  have hsum := labelCount_zmod2_sum f
  omega

/-- Ternary `ZMod 3` friendliness characterization. -/
theorem isFriendly_zmod3_iff [Finite Z] (f : Z → ZMod 3) :
    IsFriendly f ↔
      labelCount f 0 ≤ labelCount f 1 + 1 ∧ labelCount f 1 ≤ labelCount f 0 + 1 ∧
      labelCount f 0 ≤ labelCount f 2 + 1 ∧ labelCount f 2 ≤ labelCount f 0 + 1 ∧
      labelCount f 1 ≤ labelCount f 2 + 1 ∧ labelCount f 2 ≤ labelCount f 1 + 1 := by
  rw [isFriendly_iff]
  constructor
  · intro h; exact ⟨h 0 1, h 1 0, h 0 2, h 2 0, h 1 2, h 2 1⟩
  · intro ⟨h01, h10, h02, h20, h12, h21⟩ i j
    fin_cases i <;> fin_cases j <;>
      first | exact le_self_add | exact h01 | exact h10 | exact h02 | exact h20 |
        exact h12 | exact h21

/-- Equivalence invariance of `IsFriendly`. -/
theorem isFriendly_comp_equiv_iff (e : Z' ≃ Z) (f : Z → A) :
    IsFriendly (f ∘ e) ↔ IsFriendly f := by
  rw [isFriendly_def, isFriendly_def]
  simp only [labelCount_comp_equiv]
  exact and_congr_left fun _ ↦ e.finite_iff

/-- Bijection transfer of `IsFriendly`. -/
theorem IsFriendly.comp_bij {e : Z' → Z} (he : Bijective e) {f : Z → A}
    (hf : IsFriendly f) : IsFriendly (f ∘ e) :=
  (isFriendly_comp_equiv_iff (Equiv.ofBijective e he) f).mpr hf

/-- A labeling `f : Z → ZMod k` is `k`-friendly if it is `ZMod k`-friendly. -/
def IsKFriendly (k : ℕ) (f : Z → ZMod k) : Prop := IsFriendly f

/-- Definitional unfolding of `IsKFriendly`. -/
theorem isKFriendly_def (k : ℕ) (f : Z → ZMod k) :
    IsKFriendly k f = IsFriendly f := by rfl

/-- `IsKFriendly k f` reduces to `IsFriendly f`. -/
@[simp] theorem isKFriendly_iff (k : ℕ) (f : Z → ZMod k) :
    IsKFriendly k f ↔ IsFriendly f := by rfl

/-- A labeling `f : Z → ZMod 2` is friendly (binary friendly) if it is `2`-friendly. -/
def IsBinaryFriendly (f : Z → ZMod 2) : Prop := IsKFriendly 2 f

/-- Definitional unfolding of `IsBinaryFriendly`. -/
theorem isBinaryFriendly_def (f : Z → ZMod 2) :
    IsBinaryFriendly f = IsKFriendly 2 f := by rfl

/-- `IsBinaryFriendly f` reduces to `IsFriendly f`. -/
@[simp] theorem isBinaryFriendly_iff (f : Z → ZMod 2) :
    IsBinaryFriendly f ↔ IsFriendly f := by rfl

end Friendly

/-! ### 2. Cordial Undirected Graphs -/

section GraphCordial

variable {V W A : Type*}

/-- The edge label induced by a vertex labeling `f : V → A` and a symmetric binary operation
`op : A → A → A`. -/
def inducedEdgeLabel (op : A → A → A) (hop : ∀ a b, op a b = op b a) (f : V → A)
    (e : Sym2 V) : A :=
  Sym2.lift ⟨op, hop⟩ (e.map f)

/-- Definitional unfolding of `inducedEdgeLabel`. -/
theorem inducedEdgeLabel_def (op : A → A → A) (hop : ∀ a b, op a b = op b a) (f : V → A)
    (e : Sym2 V) : inducedEdgeLabel op hop f e = Sym2.lift ⟨op, hop⟩ (e.map f) := by rfl

/-- Evaluation of `inducedEdgeLabel` on an unordered pair `s(u, v)`. -/
@[simp] theorem inducedEdgeLabel_mk (op : A → A → A) (hop : ∀ a b, op a b = op b a)
    (f : V → A) (u v : V) : inducedEdgeLabel op hop f s(u, v) = op (f u) (f v) := by rfl

/-- An undirected simple graph `G` is `(A, op)`-cordial if `V` is finite and there is a labeling
`f : V → A` that is `A`-friendly on the non-isolated vertices `G.support` and whose induced edge
labeling on `G.edgeSet` is `A`-friendly. -/
def IsGraphCordial (G : SimpleGraph V) (op : A → A → A)
    (hop : ∀ a b, op a b = op b a) : Prop :=
  Finite V ∧ ∃ f : V → A,
    IsFriendly (fun v : G.support ↦ f v.1) ∧
      IsFriendly (fun e : G.edgeSet ↦ inducedEdgeLabel op hop f e.1)

/-- Definitional unfolding of `IsGraphCordial`. -/
theorem isGraphCordial_def (G : SimpleGraph V) (op : A → A → A)
    (hop : ∀ a b, op a b = op b a) :
    IsGraphCordial G op hop =
      (Finite V ∧ ∃ f : V → A,
        IsFriendly (fun v : G.support ↦ f v.1) ∧
          IsFriendly (fun e : G.edgeSet ↦ inducedEdgeLabel op hop f e.1)) := by rfl

/-- Vertex finiteness implied by `IsGraphCordial`. -/
theorem IsGraphCordial.finite {G : SimpleGraph V} {op : A → A → A}
    {hop : ∀ a b, op a b = op b a} (h : IsGraphCordial G op hop) : Finite V := h.1

/-- A graph `G` is `(k, op)`-cordial if it is `(ZMod k, op)`-cordial. -/
def IsKCordial (k : ℕ) (G : SimpleGraph V) (op : ZMod k → ZMod k → ZMod k)
    (hop : ∀ a b, op a b = op b a) : Prop :=
  IsGraphCordial G op hop

/-- `IsKCordial k G op hop` reduces to `IsGraphCordial G op hop`. -/
@[simp] theorem isKCordial_iff (k : ℕ) (G : SimpleGraph V)
    (op : ZMod k → ZMod k → ZMod k) (hop : ∀ a b, op a b = op b a) :
    IsKCordial k G op hop ↔ IsGraphCordial G op hop := by rfl

/-- A graph `G` is `op`-cordial (`k = 2`) if it is `(ZMod 2, op)`-cordial. -/
def IsCordial (G : SimpleGraph V) (op : ZMod 2 → ZMod 2 → ZMod 2)
    (hop : ∀ a b, op a b = op b a) : Prop :=
  IsKCordial 2 G op hop

/-- `IsCordial G op hop` reduces to `IsGraphCordial G op hop`. -/
@[simp] theorem isCordial_iff (G : SimpleGraph V)
    (op : ZMod 2 → ZMod 2 → ZMod 2) (hop : ∀ a b, op a b = op b a) :
    IsCordial G op hop ↔ IsGraphCordial G op hop := by rfl

/-- A graph `G` is `(ZMod 2, +)`-cordial if it admits a friendly labeling of its non-isolated
vertices inducing a friendly edge labeling under `a + b` in `ZMod 2`. -/
def IsAddCordial (G : SimpleGraph V) : Prop :=
  IsGraphCordial (A := ZMod 2) G (· + ·) add_comm

/-- Definitional unfolding of `IsAddCordial`. -/
theorem isAddCordial_def (G : SimpleGraph V) :
    IsAddCordial G = IsGraphCordial (A := ZMod 2) G (· + ·) add_comm := by rfl

/-- A graph `G` is `(ZMod 2, ×)`-cordial (product cordial) if it admits a friendly labeling of
its non-isolated vertices inducing a friendly edge labeling under `a * b` in `ZMod 2`. -/
def IsProdCordial (G : SimpleGraph V) : Prop :=
  IsGraphCordial (A := ZMod 2) G (· * ·) mul_comm

/-- Definitional unfolding of `IsProdCordial`. -/
theorem isProdCordial_def (G : SimpleGraph V) :
    IsProdCordial G = IsGraphCordial (A := ZMod 2) G (· * ·) mul_comm := by rfl

/-- Commutativity of subtraction on `ZMod 2`. -/
theorem zmod2_sub_comm (a b : ZMod 2) : a - b = b - a := by
  fin_cases a <;> fin_cases b <;> decide

/-- Commutativity of absolute difference cast to `ZMod 2`. -/
theorem zmod2_abs_sub_comm (a b : ZMod 2) :
    (Int.natAbs ((a.val : ℤ) - b.val) : ZMod 2) =
      (Int.natAbs ((b.val : ℤ) - a.val) : ZMod 2) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Remark 2.1: `(ZMod 2, +)`-cordiality and `(ZMod 2, -)`-cordiality coincide. -/
theorem isAddCordial_iff_sub (G : SimpleGraph V) :
    IsAddCordial G ↔ IsGraphCordial (A := ZMod 2) G (· - ·) zmod2_sub_comm := by
  have hOp : (fun a b : ZMod 2 ↦ a + b) = (fun a b : ZMod 2 ↦ a - b) := by
    funext a b; fin_cases a <;> fin_cases b <;> decide
  rw [isAddCordial_def, isGraphCordial_def, isGraphCordial_def]
  refine and_congr_right fun _ ↦ exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  have heq :
      (fun e : G.edgeSet ↦ inducedEdgeLabel (· + ·) add_comm f e.1) =
        (fun e : G.edgeSet ↦ inducedEdgeLabel (· - ·) zmod2_sub_comm f e.1) := by
    funext e
    induction e.1 using Sym2.inductionOn with
    | _ u v =>
      rw [inducedEdgeLabel_mk, inducedEdgeLabel_mk]
      exact congrFun (congrFun hOp (f u)) (f v)
  rw [heq]

/-- Remark 2.1: `(ZMod 2, +)`-cordiality coincides with `|f(u) - f(v)|` edge labeling. -/
theorem isAddCordial_iff_abs_sub (G : SimpleGraph V) :
    IsAddCordial G ↔
      IsGraphCordial (A := ZMod 2) G
        (fun a b : ZMod 2 ↦ (Int.natAbs ((a.val : ℤ) - b.val) : ZMod 2))
        zmod2_abs_sub_comm := by
  have hOp :
      (fun a b : ZMod 2 ↦ a + b) =
        (fun a b : ZMod 2 ↦ (Int.natAbs ((a.val : ℤ) - b.val) : ZMod 2)) := by
    funext a b; fin_cases a <;> fin_cases b <;> decide
  rw [isAddCordial_def, isGraphCordial_def, isGraphCordial_def]
  refine and_congr_right fun _ ↦ exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  have heq :
      (fun e : G.edgeSet ↦ inducedEdgeLabel (· + ·) add_comm f e.1) =
        (fun e : G.edgeSet ↦ inducedEdgeLabel
          (fun a b : ZMod 2 ↦ (Int.natAbs ((a.val : ℤ) - b.val) : ZMod 2))
          zmod2_abs_sub_comm f e.1) := by
    funext e
    induction e.1 using Sym2.inductionOn with
    | _ u v =>
      rw [inducedEdgeLabel_mk, inducedEdgeLabel_mk]
      exact congrFun (congrFun hOp (f u)) (f v)
  rw [heq]

/-- The edgeless graph `⊥` is `(A, op)`-cordial for every nonempty label type `A`. -/
theorem isGraphCordial_bot [Finite V] [Nonempty A] (op : A → A → A)
    (hop : ∀ a b, op a b = op b a) : IsGraphCordial (⊥ : SimpleGraph V) op hop := by
  rw [isGraphCordial_def]
  refine ⟨‹_›, fun _ ↦ Classical.arbitrary A, ?_, ?_⟩
  · have : IsEmpty (⊥ : SimpleGraph V).support := by simp [SimpleGraph.support_bot]
    exact isFriendly_of_isEmpty _
  · have : IsEmpty (⊥ : SimpleGraph V).edgeSet := by simp [SimpleGraph.edgeSet_bot]
    exact isFriendly_of_isEmpty _

/-- The edgeless graph `⊥` is `(ZMod 2, +)`-cordial. -/
@[simp] theorem isAddCordial_bot [Finite V] : IsAddCordial (⊥ : SimpleGraph V) := by
  rw [isAddCordial_def]
  exact isGraphCordial_bot _ add_comm

/-- The edgeless graph `⊥` is `(ZMod 2, ×)`-cordial. -/
@[simp] theorem isProdCordial_bot [Finite V] : IsProdCordial (⊥ : SimpleGraph V) := by
  rw [isProdCordial_def]
  exact isGraphCordial_bot _ mul_comm

private theorem isGraphCordial_of_iso {G : SimpleGraph V}
    {H : SimpleGraph W} (ψ : G ≃g H) (op : A → A → A) (hop : ∀ a b, op a b = op b a)
    (hH : IsGraphCordial H op hop) : IsGraphCordial G op hop := by
  rw [isGraphCordial_def] at hH ⊢
  rcases hH with ⟨hFinW, f, hfv, hfe⟩
  refine ⟨ψ.toEquiv.finite_iff.mpr hFinW, f ∘ ψ, ?_, ?_⟩
  · let eV : G.support ≃ H.support :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨ψ x, by
          rw [SimpleGraph.mem_support] at hx ⊢
          rcases hx with ⟨y, hxy⟩
          exact ⟨ψ y, ψ.map_adj_iff.mpr hxy⟩⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨ψ.symm y, by
          rw [SimpleGraph.mem_support] at hy ⊢
          rcases hy with ⟨z, hyz⟩
          exact ⟨ψ.symm z, ψ.symm.map_adj_iff.mpr hyz⟩⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (ψ.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (ψ.apply_symm_apply y) }
    exact (isFriendly_comp_equiv_iff eV (fun y : H.support ↦ f y.1)).mpr hfv
  · let eE : G.edgeSet ≃ H.edgeSet :=
      { toFun := fun ⟨e, he⟩ ↦ ⟨e.map ψ, by
          induction e using Sym2.inductionOn with
          | _ u v => exact ψ.map_adj_iff.mpr he⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨e.map ψ.symm, by
          induction e using Sym2.inductionOn with
          | _ u v => exact ψ.symm.map_adj_iff.mpr he⟩
        left_inv := fun ⟨e, _⟩ ↦ by apply Subtype.ext; simp [Sym2.map_map]
        right_inv := fun ⟨e, _⟩ ↦ by apply Subtype.ext; simp [Sym2.map_map] }
    have hcomp :
        (fun e : G.edgeSet ↦ inducedEdgeLabel op hop (f ∘ ψ) e.1) =
          (fun e : H.edgeSet ↦ inducedEdgeLabel op hop f e.1) ∘ eE := by
      funext ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ u v => simp [eE]
    rw [hcomp]
    exact (isFriendly_comp_equiv_iff eE _).mpr hfe

/-- Graph isomorphism preserves `(A, op)`-cordiality. -/
theorem iso_isGraphCordial_iff {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (op : A → A → A) (hop : ∀ a b, op a b = op b a) :
    IsGraphCordial G op hop ↔ IsGraphCordial H op hop :=
  ⟨isGraphCordial_of_iso φ.symm op hop, isGraphCordial_of_iso φ op hop⟩

/-- Graph isomorphism preserves `(ZMod 2, +)`-cordiality. -/
theorem iso_isAddCordial_iff {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) : IsAddCordial G ↔ IsAddCordial H := by
  rw [isAddCordial_def, isAddCordial_def]
  exact iso_isGraphCordial_iff φ (· + ·) add_comm

/-- Graph isomorphism preserves `(ZMod 2, ×)`-cordiality. -/
theorem iso_isProdCordial_iff {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) : IsProdCordial G ↔ IsProdCordial H := by
  rw [isProdCordial_def, isProdCordial_def]
  exact iso_isGraphCordial_iff φ (· * ·) mul_comm

/-- Embedding a graph via `e : V ↪ W` (adding isolated vertices) preserves and reflects
`(A, op)`-cordiality for nonempty label types `A` on finite target types. -/
theorem map_isGraphCordial_iff [Finite W] [Nonempty A] (e : V ↪ W)
    (G : SimpleGraph V) (op : A → A → A) (hop : ∀ a b, op a b = op b a) :
    IsGraphCordial (G.map e) op hop ↔ IsGraphCordial G op hop := by
  classical
  have _ : Finite V := Finite.of_injective e e.injective
  let eV : G.support ≃ (G.map e).support :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, (G.support_map e).symm ▸ ⟨v, hv, rfl⟩⟩
      invFun := fun ⟨w, hw⟩ ↦
        let h : ∃ v ∈ G.support, e v = w := (G.support_map e).subset hw
        ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        dsimp only
        have h : ∃ u ∈ G.support, e u = e v :=
          (G.support_map e).subset ((G.support_map e).symm ▸ ⟨v, hv, rfl⟩)
        exact Subtype.ext (e.injective h.choose_spec.2)
      right_inv := fun ⟨w, hw⟩ ↦ by
        dsimp only
        have h : ∃ v ∈ G.support, e v = w := (G.support_map e).subset hw
        exact Subtype.ext h.choose_spec.2 }
  let eE : G.edgeSet ≃ (G.map e).edgeSet :=
    { toFun := fun ⟨s, hs⟩ ↦ ⟨s.map e, (G.edgeSet_map e).symm ▸ ⟨s, hs, rfl⟩⟩
      invFun := fun ⟨s, hs⟩ ↦
        let h : ∃ t ∈ G.edgeSet, t.map e = s := (G.edgeSet_map e).subset hs
        ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun ⟨s, hs⟩ ↦ by
        dsimp only
        have h : ∃ t ∈ G.edgeSet, t.map e = s.map e :=
          (G.edgeSet_map e).subset ((G.edgeSet_map e).symm ▸ ⟨s, hs, rfl⟩)
        exact Subtype.ext (Sym2.map.injective e.injective h.choose_spec.2)
      right_inv := fun ⟨s, hs⟩ ↦ by
        dsimp only
        have h : ∃ t ∈ G.edgeSet, t.map e = s := (G.edgeSet_map e).subset hs
        exact Subtype.ext h.choose_spec.2 }
  rw [isGraphCordial_def, isGraphCordial_def]
  constructor
  · rintro ⟨_, g, hgv, hge⟩
    refine ⟨‹_›, g ∘ e, ?_, ?_⟩
    · have hcomp :
          (fun v : G.support ↦ (g ∘ e) v.1) =
            (fun w : (G.map e).support ↦ g w.1) ∘ eV := rfl
      rw [hcomp]
      exact (isFriendly_comp_equiv_iff eV (fun w : (G.map e).support ↦ g w.1)).mpr hgv
    · have hcomp :
          (fun s : G.edgeSet ↦ inducedEdgeLabel op hop (g ∘ e) s.1) =
            (fun s : (G.map e).edgeSet ↦ inducedEdgeLabel op hop g s.1) ∘ eE := by
        funext ⟨s, hs⟩
        induction s using Sym2.inductionOn with
        | _ u v => simp [eE]
      rw [hcomp]
      exact (isFriendly_comp_equiv_iff eE
        (fun s : (G.map e).edgeSet ↦ inducedEdgeLabel op hop g s.1)).mpr hge
  · rintro ⟨_, f, hfv, hfe⟩
    let g : W → A := fun w ↦ if h : ∃ v, e v = w then f h.choose else Classical.arbitrary A
    have hge : g ∘ e = f := by
      funext v
      have hex : ∃ u, e u = e v := ⟨v, rfl⟩
      dsimp only [comp_apply, g]
      rw [dite_eq_left hex]
      exact congrArg f (e.injective hex.choose_spec)
    refine ⟨‹_›, g, ?_, ?_⟩
    · have hcomp :
          (fun w : (G.map e).support ↦ g w.1) =
            (fun v : G.support ↦ f v.1) ∘ eV.symm := by
        funext w
        have hw : (eV (eV.symm w)).1 = w.1 := congrArg Subtype.val (eV.apply_symm_apply w)
        change g w.1 = f (eV.symm w).1
        rw [← hw]
        exact congrFun hge (eV.symm w).1
      rw [hcomp]
      exact (isFriendly_comp_equiv_iff eV.symm _).mpr hfv
    · have hcomp :
          (fun s : (G.map e).edgeSet ↦ inducedEdgeLabel op hop g s.1) =
            (fun s : G.edgeSet ↦ inducedEdgeLabel op hop f s.1) ∘ eE.symm := by
        funext s
        have hs : (eE (eE.symm s)).1 = s.1 := congrArg Subtype.val (eE.apply_symm_apply s)
        change inducedEdgeLabel op hop g s.1 = inducedEdgeLabel op hop f (eE.symm s).1
        rw [← hs]
        change Sym2.lift ⟨op, hop⟩ (((eE.symm s).1.map e).map g) =
          Sym2.lift ⟨op, hop⟩ ((eE.symm s).1.map f)
        rw [Sym2.map_map, hge]
      rw [hcomp]
      exact (isFriendly_comp_equiv_iff eE.symm _).mpr hfe

/-- Embedding a graph preserves and reflects `(ZMod 2, +)`-cordiality. -/
theorem map_isAddCordial_iff [Finite W] (e : V ↪ W) (G : SimpleGraph V) :
    IsAddCordial (G.map e) ↔ IsAddCordial G := by
  rw [isAddCordial_def, isAddCordial_def]
  exact map_isGraphCordial_iff e G (· + ·) add_comm

/-- Embedding a graph preserves and reflects `(ZMod 2, ×)`-cordiality. -/
theorem map_isProdCordial_iff [Finite W] (e : V ↪ W) (G : SimpleGraph V) :
    IsProdCordial (G.map e) ↔ IsProdCordial G := by
  rw [isProdCordial_def, isProdCordial_def]
  exact map_isGraphCordial_iff e G (· * ·) mul_comm

/-- Restricting a graph to its non-isolated support preserves `(ZMod 2, +)`-cordiality. -/
theorem induce_support_isAddCordial_iff [Finite V] (G : SimpleGraph V) :
    IsAddCordial (G.induce G.support) ↔ IsAddCordial G := by
  calc
    IsAddCordial (G.induce G.support) ↔ IsAddCordial (G.induce G.support).spanningCoe :=
      (map_isAddCordial_iff (Function.Embedding.subtype _) (G.induce G.support)).symm
    _ ↔ IsAddCordial G := by rw [G.spanningCoe_induce_support]

/-- Restricting a graph to its non-isolated support preserves `(ZMod 2, ×)`-cordiality. -/
theorem induce_support_isProdCordial_iff [Finite V] (G : SimpleGraph V) :
    IsProdCordial (G.induce G.support) ↔ IsProdCordial G := by
  calc
    IsProdCordial (G.induce G.support) ↔ IsProdCordial (G.induce G.support).spanningCoe :=
      (map_isProdCordial_iff (Function.Embedding.subtype _) (G.induce G.support)).symm
    _ ↔ IsProdCordial G := by rw [G.spanningCoe_induce_support]

private lemma labelCount_edgeSet_eq_card_filter [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq A] (f : V → A) (op : A → A → A)
    (hop : ∀ a b, op a b = op b a) (c : A) :
    labelCount (fun e : G.edgeSet ↦ inducedEdgeLabel op hop f e.1) c =
      #(G.edgeFinset.filter fun e ↦ Sym2.lift ⟨op, hop⟩ (e.map f) = c) := by
  classical
  let _ : Fintype G.edgeSet := Subtype.fintype _
  rw [labelCount_eq_card_filter]
  refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ?_)
  · rw [Finset.mem_filter] at he ⊢
    exact ⟨G.mem_edgeFinset.mpr e.2, he.2⟩
  · rw [Finset.mem_filter] at he
    exact ⟨⟨e, G.mem_edgeFinset.mp he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩

/-- Edge-counting characterization of `IsAddCordial G`. -/
theorem isAddCordial_iff_counts [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsAddCordial G ↔
      ∃ f : V → ZMod 2,
        IsFriendly (fun v : G.support ↦ f v.1) ∧
          let c0 := #(G.edgeFinset.filter fun e ↦
            Sym2.lift ⟨(· + ·), add_comm⟩ (e.map f) = 0)
          let c1 := #G.edgeFinset - c0
          c0 ≤ c1 + 1 ∧ c1 ≤ c0 + 1 := by
  classical
  rw [isAddCordial_def, isGraphCordial_def, and_iff_right (inferInstance : Finite V)]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  rw [isFriendly_zmod2_iff]
  have hsum := labelCount_zmod2_sum
    (fun e : G.edgeSet ↦ inducedEdgeLabel (· + ·) add_comm f e.1)
  have hle :
      #(G.edgeFinset.filter fun e ↦ Sym2.lift ⟨(· + ·), add_comm⟩ (e.map f) = 0) ≤
        #G.edgeFinset := Finset.card_filter_le _ _
  rw [labelCount_edgeSet_eq_card_filter, labelCount_edgeSet_eq_card_filter] at hsum ⊢
  rw [G.card_edgeSet] at hsum
  dsimp only
  omega

/-- Edge-counting characterization of `IsProdCordial G`. -/
theorem isProdCordial_iff_counts [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsProdCordial G ↔
      ∃ f : V → ZMod 2,
        IsFriendly (fun v : G.support ↦ f v.1) ∧
          let c1 := #(G.edgeFinset.filter fun e ↦
            Sym2.lift ⟨(· * ·), mul_comm⟩ (e.map f) = 1)
          let c0 := #G.edgeFinset - c1
          c0 ≤ c1 + 1 ∧ c1 ≤ c0 + 1 := by
  classical
  rw [isProdCordial_def, isGraphCordial_def, and_iff_right (inferInstance : Finite V)]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  rw [isFriendly_zmod2_iff]
  have hsum := labelCount_zmod2_sum
    (fun e : G.edgeSet ↦ inducedEdgeLabel (· * ·) mul_comm f e.1)
  have hle :
      #(G.edgeFinset.filter fun e ↦ Sym2.lift ⟨(· * ·), mul_comm⟩ (e.map f) = 1) ≤
        #G.edgeFinset := Finset.card_filter_le _ _
  rw [labelCount_edgeSet_eq_card_filter, labelCount_edgeSet_eq_card_filter] at hsum ⊢
  rw [G.card_edgeSet] at hsum
  dsimp only
  omega

end GraphCordial

/-! ### 3. Remark 2.1 (`2K₂` and `2K₂ ⊔ K₁`) -/

section TwoK2Remark

private lemma twoK2Graph_support : SimpleGraph.twoK2Graph.support = Set.univ := by
  ext x
  simp only [SimpleGraph.mem_support, Set.mem_univ, iff_true]
  rcases x with i | i <;> fin_cases i
  · exact ⟨.inl 1, by simp⟩
  · exact ⟨.inl 0, by simp⟩
  · exact ⟨.inr 1, by simp⟩
  · exact ⟨.inr 0, by simp⟩

private lemma fin4_twoK2_exhaust :
    ∀ a0 a1 b0 b1 : ZMod 2,
      let f : Fin 2 ⊕ Fin 2 → ZMod 2 := Sum.elim ![a0, a1] ![b0, b1]
      let c0 := #(SimpleGraph.twoK2Graph.edgeFinset.filter fun e ↦
        Sym2.lift ⟨(· + ·), add_comm⟩ (e.map f) = 0)
      let c1 := #SimpleGraph.twoK2Graph.edgeFinset - c0
      #(Finset.univ.filter fun z : Fin 2 ⊕ Fin 2 ↦ f z = 0) ≤
          #(Finset.univ.filter fun z : Fin 2 ⊕ Fin 2 ↦ f z = 1) + 1 ∧
        #(Finset.univ.filter fun z : Fin 2 ⊕ Fin 2 ↦ f z = 1) ≤
          #(Finset.univ.filter fun z : Fin 2 ⊕ Fin 2 ↦ f z = 0) + 1 →
        ¬(c0 ≤ c1 + 1 ∧ c1 ≤ c0 + 1) := by
  decide

/-- Remark 2.1: `2K₂` (`SimpleGraph.twoK2Graph`) is not `(ZMod 2, +)`-cordial. -/
theorem not_isAddCordial_twoK2 : ¬ IsAddCordial SimpleGraph.twoK2Graph := by
  rw [isAddCordial_iff_counts]
  rintro ⟨f, hfv, hfe⟩
  dsimp only at hfe
  have hf_all : IsFriendly f := by
    let eS : (Fin 2 ⊕ Fin 2) ≃ SimpleGraph.twoK2Graph.support :=
      { toFun := fun i ↦ ⟨i, (Set.ext_iff.mp twoK2Graph_support i).mpr (Set.mem_univ i)⟩
        invFun := fun v ↦ v.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact (isFriendly_comp_equiv_iff eS
      (fun v : SimpleGraph.twoK2Graph.support ↦ f v.1)).mpr hfv
  rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter] at hf_all
  have hf_eq : f = Sum.elim ![f (.inl 0), f (.inl 1)] ![f (.inr 0), f (.inr 1)] := by
    ext x
    rcases x with i | i <;> fin_cases i <;> rfl
  rw [hf_eq] at hf_all hfe
  exact fin4_twoK2_exhaust (f (.inl 0)) (f (.inl 1)) (f (.inr 0)) (f (.inr 1)) hf_all hfe

/-- Under the non-isolated vertex convention, `2K₂ ⊔ K₁` (`SimpleGraph.twoK2Graph ⊕g ⊥`) on
`5` vertices remains non-`(ZMod 2, +)`-cordial. -/
theorem not_isAddCordial_twoK2PlusIsolated :
    ¬ IsAddCordial (SimpleGraph.twoK2Graph ⊕g (⊥ : SimpleGraph (Fin 1))) := by
  have heq :
      SimpleGraph.twoK2Graph.map (Function.Embedding.inl : (Fin 2 ⊕ Fin 2) ↪ _) =
        (SimpleGraph.twoK2Graph ⊕g (⊥ : SimpleGraph (Fin 1))) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v <;> simp [SimpleGraph.map_adj]
  rw [← heq, map_isAddCordial_iff]
  exact not_isAddCordial_twoK2

/-- Remark 2.1: If friendliness were checked on all 5 vertices of `2K₂ ⊔ K₁`
(`SimpleGraph.twoK2Graph ⊕g (⊥ : SimpleGraph (Fin 1))`) rather than only non-isolated vertices,
the graph would admit a friendly labeling inducing a friendly `(ZMod 2, +)` edge labeling. -/
theorem exists_allVertsFriendly_twoK2_fin5 :
    ∃ f : (Fin 2 ⊕ Fin 2) ⊕ Fin 1 → ZMod 2,
      IsFriendly f ∧
        IsFriendly (fun e : (SimpleGraph.twoK2Graph ⊕g (⊥ : SimpleGraph (Fin 1))).edgeSet ↦
          inducedEdgeLabel (· + ·) add_comm f e.1) := by
  let f₀ : Fin 2 ⊕ Fin 2 → ZMod 2 := Sum.elim ![0, 0] ![0, 1]
  let f : (Fin 2 ⊕ Fin 2) ⊕ Fin 1 → ZMod 2 := Sum.elim f₀ ![1]
  refine ⟨f, ?_, ?_⟩
  · rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter]
    decide
  · have heq :
        SimpleGraph.twoK2Graph.map (Function.Embedding.inl : (Fin 2 ⊕ Fin 2) ↪ _) =
          (SimpleGraph.twoK2Graph ⊕g (⊥ : SimpleGraph (Fin 1))) := by
      ext u v
      rcases u with u | u <;> rcases v with v | v <;> simp [SimpleGraph.map_adj]
    have hmap :
        Sym2.map (Function.Embedding.inl : (Fin 2 ⊕ Fin 2) ↪ _) ''
            SimpleGraph.twoK2Graph.edgeSet =
          (SimpleGraph.twoK2Graph ⊕g (⊥ : SimpleGraph (Fin 1))).edgeSet := by
      rw [← heq, SimpleGraph.edgeSet_map]
      rfl
    let eCongr :
        ↑(Sym2.map (Function.Embedding.inl : (Fin 2 ⊕ Fin 2) ↪ _) ''
          SimpleGraph.twoK2Graph.edgeSet) ≃
        ↑(SimpleGraph.twoK2Graph ⊕g (⊥ : SimpleGraph (Fin 1))).edgeSet :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hmap ▸ hx⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, hmap.symm ▸ hx⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    let eE : SimpleGraph.twoK2Graph.edgeSet ≃
        (SimpleGraph.twoK2Graph ⊕g (⊥ : SimpleGraph (Fin 1))).edgeSet :=
      (Equiv.Set.image _ _ (Sym2.map.injective Sum.inl_injective)).trans eCongr
    have hcomp :
        (fun e : (SimpleGraph.twoK2Graph ⊕g (⊥ : SimpleGraph (Fin 1))).edgeSet ↦
          inducedEdgeLabel (· + ·) add_comm f e.1) ∘ eE =
        (fun e : SimpleGraph.twoK2Graph.edgeSet ↦
          inducedEdgeLabel (· + ·) add_comm f₀ e.1) := by
      funext ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ u v => rfl
    rw [← isFriendly_comp_equiv_iff eE, hcomp, isFriendly_zmod2_iff,
      labelCount_edgeSet_eq_card_filter, labelCount_edgeSet_eq_card_filter]
    decide

end TwoK2Remark

end Papers.arxiv_2408_13853
