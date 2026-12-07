module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Lambert, "A Topos-Theoretic
   Semantics of Intuitionistic Modal Logic with an Application to the Logic of Branching
   Spacetime", arXiv:2410.13078 (v1), https://arxiv.org/abs/2410.13078. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Order.Directed
public import Mathlib.Order.Zorn

/-!
# Branching Spacetime, Histories Presheaf, and Simple Branching Model

This module formalizes Section 2.4 of Michael J. Lambert's *A Topos-Theoretic Semantics of
Intuitionistic Modal Logic with an Application to the Logic of Branching Spacetime*
(`arXiv:2410.13078v1`):

- **Histories (`History W`)**: nonempty maximal directed subsets of a causal poset `(W, ≤)`
  ("our world"), downward closure, and Zorn extension (`History.exists_extension`,
  `History.exists_mem`).
- **Histories presheaf (`historiesPresheaf W`)**: the contravariant presheaf `Wᵒᵖ ⥤ Type u`
  sending each event `e` to the nonempty set `{ H : History W // e ∈ H }`.
- **Simple branching spacetime (`SimpleWorld`)**: the four-event branching poset
  `eNeg1 < e0 < e1, e2`, its two histories `simpleH1` and `simpleH2`, exact classification
  `history_eq_simpleH1_or_simpleH2`, and fiber evaluations at each point event.

## Main declarations

- `Papers.arxiv_2410_13078.History`, `Papers.arxiv_2410_13078.History.lower_closed`,
  `Papers.arxiv_2410_13078.History.exists_extension`,
  `Papers.arxiv_2410_13078.History.exists_mem`
- `Papers.arxiv_2410_13078.historiesPresheaf`,
  `Papers.arxiv_2410_13078.instNonemptyHistoriesPresheafObj`
- `Papers.arxiv_2410_13078.SimpleWorld`, `Papers.arxiv_2410_13078.SimpleWorld.simpleH1`,
  `Papers.arxiv_2410_13078.SimpleWorld.simpleH2`,
  `Papers.arxiv_2410_13078.SimpleWorld.history_eq_simpleH1_or_simpleH2`

## Source correspondence

- Compiled source `main.tex` (`arXiv:2410.13078v1`):
  - `§2.4` Definition 2.17 (`main.tex` L784–795): `History`, `History.lower_closed`,
    `History.exists_extension`, `History.exists_mem`.
  - Lemma 2.18 (`main.tex` L805–810): `historiesPresheaf`.
  - Example 2.19 (`main.tex` L816–858): `SimpleWorld`,
    `SimpleWorld.simpleH1`, `SimpleWorld.simpleH2`, fiber equivalences.

## Formalization Notes

- Definition 2.17 (`main.tex` L784–788) writes "proper maximal directed subset", whereas any
  directed poset (such as `PUnit`, `ℕ`, or a single-history Minkowski spacetime) admits no proper
  maximal directed subset (and restricting maximality to proper subsets yields `∅`, contradicting
  nonemptiness of `H_e` at `main.tex` L791; witnessed in `ErrataCounterexamples.lean`). `History`
  therefore defines a history as a nonempty maximal directed subset.
- In Example 2.19 (`main.tex` L834, L847), `h₂` and its fiber `H_{e₂}` are printed with `e₁`/`h₁`
  typos; `simpleH2` (`{eNeg1, e0, e2}`) matches `H_{e₂} = {h₂}` (`main.tex` L842) and Example 4.15
  (`main.tex` L2526).
-/

public section

universe u

namespace Papers.arxiv_2410_13078

open CategoryTheory

section Histories

/-- A history in a causal poset `(W, ≤)` ("our world") is a nonempty maximal directed subset
`carrier ⊆ W`. -/
structure History (W : Type u) [PartialOrder W] where
  /-- Underlying subset of events belonging to the history. -/
  carrier : Set W
  /-- Proof that the history contains at least one event. -/
  nonempty' : carrier.Nonempty
  /-- Proof that any two events in the history have an upper bound in the history. -/
  directed' : DirectedOn (· ≤ ·) carrier
  /-- Maximality among directed subsets of `W`. -/
  maximal' : ∀ D : Set W, DirectedOn (· ≤ ·) D → carrier ⊆ D → D = carrier

namespace History

variable {W : Type u} [PartialOrder W]

instance instSetLike : SetLike (History W) W where
  coe H := H.carrier
  coe_injective H₁ H₂ h := by cases H₁; cases H₂; congr

/-- Extensionality for histories `H₁, H₂ : History W`. -/
@[ext]
theorem ext {H₁ H₂ : History W} (h : ∀ e : W, e ∈ H₁ ↔ e ∈ H₂) : H₁ = H₂ :=
  SetLike.ext h

/-- Characterization of membership in a history via its underlying carrier set. -/
@[simp]
theorem mem_carrier {H : History W} {e : W} : e ∈ H.carrier ↔ e ∈ H := Iff.rfl

/-- Every history is nonempty. -/
theorem nonempty (H : History W) : (H : Set W).Nonempty := H.nonempty'

/-- Every history is directed. -/
theorem directed (H : History W) : DirectedOn (· ≤ ·) (H : Set W) := H.directed'

/-- Maximality of a history among directed subsets of `W`. -/
theorem eq_of_subset_directed (H : History W) {D : Set W} (hD : DirectedOn (· ≤ ·) D)
    (hsub : (H : Set W) ⊆ D) : D = H :=
  H.maximal' D hD hsub

/-- Histories are downward-closed: if `e' ∈ H` and `e ≤ e'`, then `e ∈ H`, since `insert e H`
is directed and hence equals `H` by maximality. -/
theorem lower_closed (H : History W) {e e' : W} (he' : e' ∈ H) (hle : e ≤ e') : e ∈ H := by
  let D : Set W := insert e (H : Set W)
  have hD : DirectedOn (· ≤ ·) D := by
    intro x hx y hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact ⟨e', Or.inr he', hle, hle⟩
    · obtain ⟨z, hz, he'z, hyz⟩ := H.directed e' he' y hy
      exact ⟨z, Or.inr hz, hle.trans he'z, hyz⟩
    · obtain ⟨z, hz, hxz, he'z⟩ := H.directed x hx e' he'
      exact ⟨z, Or.inr hz, hxz, hle.trans he'z⟩
    · obtain ⟨z, hz, hxz, hyz⟩ := H.directed x hx y hy
      exact ⟨z, Or.inr hz, hxz, hyz⟩
  have hsub : (H : Set W) ⊆ D := Set.subset_insert e (H : Set W)
  have heq : D = H := H.eq_of_subset_directed hD hsub
  have hmem : e ∈ (H : Set W) := heq ▸ Set.mem_insert e (H : Set W)
  exact hmem

/-- Zorn extension lemma: every nonempty directed subset `D ⊆ W` extends to a history
`H : History W` with `D ⊆ H`. -/
theorem exists_extension {D : Set W} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ∃ H : History W, D ⊆ H := by
  let S : Set (Set W) := {E | DirectedOn (· ≤ ·) E}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch _
    refine ⟨⋃₀ c, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    intro x ⟨sx, hsx, hxsx⟩ y ⟨sy, hsy, hysy⟩
    rcases hch.total hsx hsy with hsub | hsub
    · obtain ⟨z, hz, hxz, hyz⟩ := hcS hsy x (hsub hxsx) y hysy
      exact ⟨z, Set.mem_sUnion_of_mem hz hsy, hxz, hyz⟩
    · obtain ⟨z, hz, hxz, hyz⟩ := hcS hsx x hxsx y (hsub hysy)
      exact ⟨z, Set.mem_sUnion_of_mem hz hsx, hxz, hyz⟩
  obtain ⟨M, hDM, hmax⟩ := zorn_subset_nonempty S hchain D hdir
  refine ⟨{
    carrier := M
    nonempty' := hne.mono hDM
    directed' := hmax.prop
    maximal' := fun E hE hME ↦ (hmax.eq_of_subset hE hME).symm }, hDM⟩

/-- Every point event `e : W` belongs to at least one history (`H_e` is nonempty). -/
theorem exists_mem (e : W) : ∃ H : History W, e ∈ H := by
  have hdir : DirectedOn (· ≤ ·) ({e} : Set W) := by
    intro x hx y hy
    rw [Set.mem_singleton_iff] at hx hy
    rw [hx, hy]
    exact ⟨e, rfl, le_rfl, le_rfl⟩
  obtain ⟨H, hH⟩ := exists_extension (Set.singleton_nonempty e) hdir
  exact ⟨H, hH rfl⟩

end History

/-- The assignment `e ↦ H_e` (the set of histories containing `e`) forms a contravariant presheaf
`historiesPresheaf W : Wᵒᵖ ⥤ Type u` via inclusions `H_{e₂} ⊆ H_{e₁}` for `e₁ ≤ e₂`. -/
@[expose]
def historiesPresheaf (W : Type u) [PartialOrder W] : Wᵒᵖ ⥤ Type u where
  obj e := { H : History W // e.unop ∈ H }
  map f := TypeCat.ofHom fun H ↦ ⟨H.1, H.1.lower_closed H.2 (leOfHom f.unop)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Evaluation of `(historiesPresheaf W).obj` on `e : Wᵒᵖ`. -/
theorem historiesPresheaf_obj_def (W : Type u) [PartialOrder W] (e : Wᵒᵖ) :
    (historiesPresheaf W).obj e = { H : History W // e.unop ∈ H } := rfl

/-- Underlying history of a restricted section `(historiesPresheaf W).map f h`. -/
@[simp, grind =]
theorem historiesPresheaf_map_val (W : Type u) [PartialOrder W] {e₂ e₁ : Wᵒᵖ} (f : e₂ ⟶ e₁)
    (h : (historiesPresheaf W).obj e₂) :
    ((historiesPresheaf W).map f h).1 = h.1 := rfl

/-- Every fiber `(historiesPresheaf W).obj e` is nonempty. -/
instance instNonemptyHistoriesPresheafObj (W : Type u) [PartialOrder W] (e : Wᵒᵖ) :
    Nonempty ((historiesPresheaf W).obj e) :=
  let ⟨H, hH⟩ := History.exists_mem e.unop
  ⟨⟨H, hH⟩⟩

end Histories

section SimpleSpacetime

/-- Four-event branching poset `SimpleWorld` with past root `eNeg1`, choice point `e0`, and two
incomparable future events `e1` and `e2`. -/
inductive SimpleWorld : Type where
  | eNeg1
  | e0
  | e1
  | e2
  deriving DecidableEq

namespace SimpleWorld

instance instPartialOrder : PartialOrder SimpleWorld where
  le x y := match x, y with
    | eNeg1, _ => True
    | e0, eNeg1 => False
    | e0, _ => True
    | e1, e1 => True
    | e1, _ => False
    | e2, e2 => True
    | e2, _ => False
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> trivial
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> first | rfl | contradiction

/-- Decidability of `≤` on `SimpleWorld`. -/
instance instDecidableLE : DecidableRel (· ≤ · : SimpleWorld → SimpleWorld → Prop) :=
  fun x y ↦ by
    change Decidable (match x, y with
      | eNeg1, _ => True
      | e0, eNeg1 => False
      | e0, _ => True
      | e1, e1 => True
      | e1, _ => False
      | e2, e2 => True
      | e2, _ => False)
    cases x <;> cases y <;> infer_instance

/-- Equivalence `SimpleWorld ≃ Fin 4`. -/
def finEquiv : SimpleWorld ≃ Fin 4 where
  toFun
    | eNeg1 => 0
    | e0 => 1
    | e1 => 2
    | e2 => 3
  invFun i := match i with
    | 0 => eNeg1
    | 1 => e0
    | 2 => e1
    | 3 => e2
  left_inv x := by cases x <;> rfl
  right_inv i := by
    rcases i with ⟨n, hn⟩
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

/-- First branch history `h₁ = {eNeg1, e0, e1}` in `SimpleWorld`. -/
def simpleH1 : History SimpleWorld where
  carrier := {eNeg1, e0, e1}
  nonempty' := ⟨eNeg1, by simp⟩
  directed' x hx y hy := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      exact ⟨e1, by simp, by decide, by decide⟩
  maximal' D hD hsub := by
    ext x
    refine ⟨fun hxD ↦ ?_, fun hxs ↦ hsub hxs⟩
    have he1 : e1 ∈ D := hsub (by simp)
    obtain ⟨z, hzD, hxz, he1z⟩ := hD x hxD e1 he1
    have hz_eq : z = e1 := by cases z <;> first | rfl | exact absurd he1z (by decide)
    subst hz_eq
    cases x with
    | eNeg1 => simp
    | e0 => simp
    | e1 => simp
    | e2 => exact absurd hxz (by decide)

/-- Second branch history `h₂ = {eNeg1, e0, e2}` in `SimpleWorld`. -/
def simpleH2 : History SimpleWorld where
  carrier := {eNeg1, e0, e2}
  nonempty' := ⟨eNeg1, by simp⟩
  directed' x hx y hy := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      exact ⟨e2, by simp, by decide, by decide⟩
  maximal' D hD hsub := by
    ext x
    refine ⟨fun hxD ↦ ?_, fun hxs ↦ hsub hxs⟩
    have he2 : e2 ∈ D := hsub (by simp)
    obtain ⟨z, hzD, hxz, he2z⟩ := hD x hxD e2 he2
    have hz_eq : z = e2 := by cases z <;> first | rfl | exact absurd he2z (by decide)
    subst hz_eq
    cases x with
    | eNeg1 => simp
    | e0 => simp
    | e1 => exact absurd hxz (by decide)
    | e2 => simp

/-- Membership characterization in `simpleH1`. -/
@[simp]
theorem mem_simpleH1_iff (e : SimpleWorld) :
    e ∈ simpleH1 ↔ e = eNeg1 ∨ e = e0 ∨ e = e1 := Iff.rfl

/-- Membership characterization in `simpleH2`. -/
@[simp]
theorem mem_simpleH2_iff (e : SimpleWorld) :
    e ∈ simpleH2 ↔ e = eNeg1 ∨ e = e0 ∨ e = e2 := Iff.rfl

/-- `simpleH1` and `simpleH2` are distinct histories of `SimpleWorld`. -/
theorem simpleH1_ne_simpleH2 : simpleH1 ≠ simpleH2 := by
  intro h
  have hmem : e1 ∈ simpleH2 := h ▸ (by simp : e1 ∈ simpleH1)
  simp at hmem

private lemma absurd_none_branch (H : History SimpleWorld)
    (h1 : e1 ∉ H) (h2 : e2 ∉ H) : False := by
  have hsub : (H : Set SimpleWorld) ⊆ {eNeg1, e0, e1} := by
    intro y hy
    cases y with
    | eNeg1 => simp
    | e0 => simp
    | e1 => exact absurd hy h1
    | e2 => exact absurd hy h2
  have heq := H.eq_of_subset_directed simpleH1.directed hsub
  have he1 : e1 ∈ (H : Set SimpleWorld) :=
    heq ▸ (by simp : e1 ∈ ({eNeg1, e0, e1} : Set SimpleWorld))
  exact h1 he1

/-- `SimpleWorld` has exactly two histories: `simpleH1` and `simpleH2`. -/
theorem history_eq_simpleH1_or_simpleH2 (H : History SimpleWorld) :
    H = simpleH1 ∨ H = simpleH2 := by
  by_cases h1 : e1 ∈ H
  · left
    have hsub : (simpleH1 : Set SimpleWorld) ⊆ H := by
      intro x hx
      rw [SetLike.mem_coe, mem_simpleH1_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact H.lower_closed h1 (by decide)
      · exact H.lower_closed h1 (by decide)
      · exact h1
    exact SetLike.coe_injective (simpleH1.eq_of_subset_directed H.directed hsub)
  · by_cases h2 : e2 ∈ H
    · right
      have hsub : (simpleH2 : Set SimpleWorld) ⊆ H := by
        intro x hx
        rw [SetLike.mem_coe, mem_simpleH2_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact H.lower_closed h2 (by decide)
        · exact H.lower_closed h2 (by decide)
        · exact h2
      exact SetLike.coe_injective (simpleH2.eq_of_subset_directed H.directed hsub)
    · exact False.elim (absurd_none_branch H h1 h2)

/-- Fiber evaluation of `historiesPresheaf SimpleWorld` at `eNeg1`: `H_{eNeg1} ≃ Bool`. -/
noncomputable def historiesPresheafENeg1Equiv :
    (historiesPresheaf SimpleWorld).obj (Opposite.op eNeg1) ≃ Bool where
  toFun h := by classical exact decide (h.1 = simpleH1)
  invFun b := if b then ⟨simpleH1, by simp⟩ else ⟨simpleH2, by simp⟩
  left_inv h := by
    classical
    rcases history_eq_simpleH1_or_simpleH2 h.1 with heq | heq
    · apply Subtype.ext; simp [heq]
    · apply Subtype.ext; simp [heq, simpleH1_ne_simpleH2.symm]
  right_inv b := by
    classical
    cases b <;> simp [simpleH1_ne_simpleH2.symm]

/-- Fiber evaluation of `historiesPresheaf SimpleWorld` at `e0`: `H_{e0} ≃ Bool`. -/
noncomputable def historiesPresheafE0Equiv :
    (historiesPresheaf SimpleWorld).obj (Opposite.op e0) ≃ Bool where
  toFun h := by classical exact decide (h.1 = simpleH1)
  invFun b := if b then ⟨simpleH1, by simp⟩ else ⟨simpleH2, by simp⟩
  left_inv h := by
    classical
    rcases history_eq_simpleH1_or_simpleH2 h.1 with heq | heq
    · apply Subtype.ext; simp [heq]
    · apply Subtype.ext; simp [heq, simpleH1_ne_simpleH2.symm]
  right_inv b := by
    classical
    cases b <;> simp [simpleH1_ne_simpleH2.symm]

/-- Fiber evaluation of `historiesPresheaf SimpleWorld` at `e1`: singleton `{simpleH1}`. -/
def historiesPresheafE1Equiv :
    (historiesPresheaf SimpleWorld).obj (Opposite.op e1) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨simpleH1, by simp⟩
  left_inv h := by
    rcases history_eq_simpleH1_or_simpleH2 h.1 with heq | heq
    · exact Subtype.ext heq.symm
    · exfalso; have hm := h.2; rw [heq] at hm; simp at hm
  right_inv _ := rfl

/-- Fiber evaluation of `historiesPresheaf SimpleWorld` at `e2`: singleton `{simpleH2}`. -/
def historiesPresheafE2Equiv :
    (historiesPresheaf SimpleWorld).obj (Opposite.op e2) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨simpleH2, by simp⟩
  left_inv h := by
    rcases history_eq_simpleH1_or_simpleH2 h.1 with heq | heq
    · exfalso; have hm := h.2; rw [heq] at hm; simp at hm
    · exact Subtype.ext heq.symm
  right_inv _ := rfl

end SimpleWorld

end SimpleSpacetime

end Papers.arxiv_2410_13078
