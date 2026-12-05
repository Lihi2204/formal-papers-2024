/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, Valentino Delle
   Rose, Cristóbal Rojas, "Paths, Ends and The Separation Problem for Infinite Graphs",
   arXiv:2409.03113, https://arxiv.org/abs/2409.03113, DOI:
   https://doi.org/10.1016/j.dam.2026.02.004. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Finset
public import Papers.arxiv_2409_03113.Defs

import PaperLib.Computability.Primrec.Code

/-!
# Shared Effective Coding Primitives for `Sym2 ℕ` and Finite Lists

Provides scoped `Denumerable (Sym2 ℕ)` via `sym2NatEquiv`, primitive-recursive `finsetToList`,
generic option flat-map (`listFlatMapOpt`), deduplication (`listDedup`), and finite connected
component counting (`graphClosure`, `countClasses`) reused by both simple-graph and multigraph
separation approximations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence & errata

Supports Section 3 (`arXiv:2409.03113`, `main.tex`, L242–358) and
Section 5 (`Remark`, L744–746). Errata: None.
-/

public section

open Encodable Denumerable Set
open scoped Graph

namespace Papers.arxiv_2409_03113

/-! ### 1. Denumerable Coding for `Sym2 ℕ` and `Finset` Enumeration -/

/-- Canonical bijection `Sym2 ℕ ≃ ℕ × ℕ` sending `s(a, b)` to `(min a b, max a b - min a b)`. -/
@[expose] def sym2NatEquiv : Sym2 ℕ ≃ ℕ × ℕ where
  toFun := Sym2.lift ⟨fun a b ↦ (min a b, max a b - min a b),
    fun a b ↦ by dsimp only; rw [min_comm a b, max_comm a b]⟩
  invFun p := s(p.1, p.1 + p.2)
  left_inv := Sym2.ind fun a b ↦ by
    rcases le_total a b with h | h <;> simp [h, Nat.add_sub_cancel' h, Sym2.eq_swap]
  right_inv _ := by simp

@[simp] theorem sym2NatEquiv_mk (a b : ℕ) :
    sym2NatEquiv s(a, b) = (min a b, max a b - min a b) := by simp [sym2NatEquiv]

@[simp] theorem sym2NatEquiv_symm_apply (p : ℕ × ℕ) :
    sym2NatEquiv.symm p = s(p.1, p.1 + p.2) := by dsimp [sym2NatEquiv]

theorem sym2NatEquiv_eta (e : Sym2 ℕ) :
    s((sym2NatEquiv e).1, (sym2NatEquiv e).1 + (sym2NatEquiv e).2) = e := by
  simpa only [← sym2NatEquiv_symm_apply] using sym2NatEquiv.symm_apply_apply e

theorem sym2NatEquiv_mem (e : Sym2 ℕ) :
    (sym2NatEquiv e).1 ∈ e ∧ (sym2NatEquiv e).1 + (sym2NatEquiv e).2 ∈ e := by
  induction e using Sym2.ind with
  | _ a b => rcases le_total a b with h | h <;> simp [h, Nat.add_sub_cancel' h]

/-- Scoped `Denumerable` (and hence `Primcodable`) instance on `Sym2 ℕ`. -/
scoped instance instDenumerableSym2Nat : Denumerable (Sym2 ℕ) :=
  Denumerable.ofEquiv (ℕ × ℕ) sym2NatEquiv

theorem primrec_sym2NatEquiv : Primrec sym2NatEquiv :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl)

theorem primrec_sym2Mk : Primrec₂ (fun a b : ℕ ↦ s(a, b)) :=
  have hs : Primrec sym2NatEquiv.symm := Primrec.encode_iff.mp <| Primrec.encode.of_eq fun p ↦ by
    rw [show encode (sym2NatEquiv.symm p) = encode (sym2NatEquiv (sym2NatEquiv.symm p)) from rfl,
      Equiv.apply_symm_apply]
  (hs.comp ((Primrec.nat_min.comp .fst .snd).pair (Primrec.nat_sub.comp
    (Primrec.nat_max.comp .fst .snd) (Primrec.nat_min.comp .fst .snd)))).to₂.of_eq fun _ _ ↦ by
    simpa [sym2NatEquiv] using sym2NatEquiv.left_inv s(_, _)

theorem computable_sym2Mk : Computable₂ (fun a b : ℕ ↦ s(a, b)) := primrec_sym2Mk.to_comp

private theorem finset_ofNat_eq {α : Type*} [Denumerable α] (n : ℕ) :
    Denumerable.ofNat (Finset α) n = Finset.map (Denumerable.eqv α).symm.toEmbedding
      (Denumerable.raise'Finset (Denumerable.ofNat (List ℕ) n) 0) :=
  @Denumerable.ofNat_of_decode (Finset α) Denumerable.finset n _ rfl

/-- Canonical `Nodup` list enumeration of a `Finset α` via `Denumerable.finset`. -/
def finsetToList {α : Type*} [Denumerable α] (s : Finset α) : List α :=
  (Denumerable.raise' (Denumerable.ofNat (List ℕ) (Denumerable.eqv (Finset α) s)) 0).map
    (Denumerable.eqv α).symm

theorem mem_finsetToList {α : Type*} [Denumerable α] {s : Finset α} {x : α} :
    x ∈ finsetToList s ↔ x ∈ s := by
  have heq : Finset.map (Denumerable.eqv α).symm.toEmbedding (Denumerable.raise'Finset
      (Denumerable.ofNat (List ℕ) (Denumerable.eqv (Finset α) s)) 0) = s :=
    (finset_ofNat_eq _).symm.trans ((Denumerable.eqv (Finset α)).left_inv s)
  rw [finsetToList, List.mem_map]; (conv_rhs => rw [← heq, Finset.mem_map]); rfl

section
open Primrec (fst snd const pair eq ite option_some option_bind option_map list_cons list_append
  list_length list_foldr list_foldl list_map nat_add nat_rec')

private theorem primrec₂_raise' : Primrec₂ Denumerable.raise' := by
  let st : (List ℕ × ℕ) → (ℕ × List ℕ) × ℕ → ℕ × List ℕ :=
    fun _ p ↦ (p.2 + p.1.1 + 1, p.1.2 ++ [p.2 + p.1.1])
  have hs : Primrec₂ st := (((nat_add.comp (nat_add.comp snd (fst.comp fst)) (const 1)).pair
    (list_append.comp (snd.comp fst) (list_cons.comp (nat_add.comp snd (fst.comp fst))
    (const [])))).comp snd).to₂
  refine (snd.comp (list_foldl fst (pair snd (const [])) hs)).to₂.of_eq fun l n ↦ ?_
  suffices h : ∀ (l : List ℕ) n acc,
      (l.foldl (fun p m ↦ st (l, n) (p, m)) (n, acc)).2 = acc ++ Denumerable.raise' l n by
    simpa using h l n []
  intro l; induction l with
  | nil => simp [Denumerable.raise']
  | cons m _ ih =>
    intro n acc; simpa [List.append_assoc, Denumerable.raise', st] using
      ih (m + n + 1) (acc ++ [m + n])

theorem primrec_finsetToList {α : Type*} [Denumerable α] : Primrec (finsetToList (α := α)) :=
  list_map (primrec₂_raise'.comp ((Primrec.ofNat (List ℕ)).comp
    (Primrec.encode.of_eq fun _ ↦ rfl)) (const 0)) ((Primrec.ofNat α).comp snd)

theorem computable_finsetToList {α : Type*} [Denumerable α] : Computable (finsetToList (α := α)) :=
  primrec_finsetToList.to_comp

theorem computable_singletonFinset {α : Type*} [Denumerable α] :
    Computable (fun e : α ↦ ({e} : Finset α)) := by
  refine ((Computable.ofNat (Finset α)).comp (Computable.encode.comp (Computable.list_cons.comp
    (@Computable.encode α (Primcodable.ofDenumerable _)) (Computable.const [])))).of_eq
    fun e ↦ ?_
  rw [finset_ofNat_eq, Denumerable.ofNat_encode]; ext x
  simp only [Denumerable.raise'Finset, Denumerable.raise', Finset.mem_map, Finset.mem_mk,
    Multiset.mem_coe, List.mem_singleton, Finset.mem_singleton]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ h2 ▸ h1 ▸ Denumerable.ofNat_encode e,
    fun h ↦ ⟨encode e, rfl, h ▸ Denumerable.ofNat_encode e⟩⟩

/-! ### 2. Primitive Recursive List, Guard, Deduplication, and Component Counting -/

theorem primrecRel_listMem {α : Type*} [Primcodable α] :
    PrimrecRel (fun (x : α) (l : List α) ↦ x ∈ l) :=
  ((PrimrecRel.exists_mem_list (Primrec.eq : PrimrecRel (@Eq α))).comp snd fst).of_eq
    fun ⟨_, _⟩ ↦ by simp

theorem primrec_listFilter_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {b : α → β → Bool} (hl : Primrec l) (hb : Primrec₂ b) :
    Primrec fun a ↦ (l a).filter (b a) :=
  (Primrec.listFilterMap hl <| (ite (eq.comp (hb.comp fst snd) (const true))
    (option_some.comp snd) (const none)).to₂).of_eq fun a ↦ by
    induction l a with | nil => rfl | cons x _ ih => cases h : b a x <;> simp [h, ih]

theorem primrec_listAll_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {b : α → β → Bool} (hl : Primrec l) (hb : Primrec₂ b) :
    Primrec fun a ↦ (l a).all (b a) :=
  ((PrimrecRel.forall_mem_list (R := fun (x : β) (a : α) ↦ b a x = true)
    (eq.comp (hb.comp snd fst) (const true))).comp hl Primrec.id).decide.of_eq fun _ ↦
      Bool.eq_iff_iff.mpr (by simp)

theorem primrec_listAny_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {b : α → β → Bool} (hl : Primrec l) (hb : Primrec₂ b) :
    Primrec fun a ↦ (l a).any (b a) :=
  ((PrimrecRel.exists_mem_list (R := fun (x : β) (a : α) ↦ b a x = true)
    (eq.comp (hb.comp snd fst) (const true))).comp hl Primrec.id).decide.of_eq fun _ ↦
      Bool.eq_iff_iff.mpr (by simp)

theorem primrec_guard {α β : Type*} [Primcodable α] [Primcodable β] {f : α → Option β}
    {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).bind fun b ↦ if p a b then some b else none :=
  option_bind hf
    (ite (eq.comp (hp.comp fst snd) (const true)) (option_some.comp snd) (const none)).to₂

theorem primrec_optEq {α : Type*} [Primcodable α] {f : α → Option ℕ} {g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a ↦ (f a).bind fun n ↦ if n = g a then some n else none :=
  option_bind hf (ite (eq.comp snd (hg.comp fst)) (option_some.comp snd) (const none)).to₂

/-- Sequentially apply an option-returning list function and concatenate the resulting lists. -/
def listFlatMapOpt {α β σ : Type*} (f : α → β → Option (List σ)) (a : α)
    (l : List β) : Option (List σ) :=
  l.foldr (fun x acc ↦ (f a x).bind fun zs ↦ acc.map (zs ++ ·)) (some [])

theorem primrec_listFlatMapOpt {γ α β σ : Type*} [Primcodable γ] [Primcodable α]
    [Primcodable β] [Primcodable σ] {f : α → β → Option (List σ)} {p : γ → α} {g : γ → List β}
    (hf : Primrec₂ f) (hp : Primrec p) (hg : Primrec g) :
    Primrec fun c ↦ listFlatMapOpt f (p c) (g c) :=
  list_foldr hg (const (some [])) (option_bind (hf.comp (hp.comp fst) (fst.comp snd))
    (option_map (snd.comp (snd.comp fst)) (list_append.comp (snd.comp fst) snd).to₂).to₂).to₂

theorem mem_listFlatMapOpt {α β σ : Type*} {f : α → β → Option (List σ)} {a : α}
    {l : List β} {out : List σ} (hout : listFlatMapOpt f a l = some out) :
    (∀ x ∈ l, ∃ zs, f a x = some zs) ∧
      ∀ z, z ∈ out ↔ ∃ x ∈ l, ∃ zs, f a x = some zs ∧ z ∈ zs := by
  induction l generalizing out with
  | nil =>
    simp only [listFlatMapOpt, List.foldr_nil, Option.some.injEq] at hout; subst hout; simp
  | cons x _ ih =>
    simp only [listFlatMapOpt, List.foldr_cons, Option.bind_eq_some_iff,
      Option.map_eq_some_iff] at hout
    obtain ⟨zs, hfx, _, hys, rfl⟩ := hout; obtain ⟨hxs, hm⟩ := ih hys
    refine ⟨fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ ⟨zs, hfx⟩) (hxs y), fun z ↦ ?_⟩
    simp only [List.mem_append, hm z, List.mem_cons]
    exact ⟨fun h ↦ h.elim (⟨x, .inl rfl, zs, hfx, ·⟩) fun ⟨y, hy, _, hfy, hz⟩ ↦
      ⟨y, .inr hy, _, hfy, hz⟩, fun ⟨y, hy, _, hfy, hz⟩ ↦ hy.elim (fun h ↦
      .inl ((Option.some.inj (hfx.symm.trans (h ▸ hfy))) ▸ hz)) (.inr ⟨y, ·, _, hfy, hz⟩)⟩

theorem isSome_listFlatMapOpt {α β σ : Type*} {f : α → β → Option (List σ)} {a : α}
    {l : List β} (h : ∀ x ∈ l, ∃ zs, f a x = some zs) :
    ∃ out, listFlatMapOpt f a l = some out := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨zs, hz⟩ := h x (by simp); obtain ⟨ys, hy⟩ := ih fun y hy ↦ h y (by simp [hy])
    exact ⟨zs ++ ys, by rw [listFlatMapOpt, List.foldr_cons, hz,
      show List.foldr _ (some []) xs = some ys from hy]; rfl⟩

/-- Order-preserving deduplication of a list over a decidable equality type. -/
def listDedup {α : Type*} [DecidableEq α] (l : List α) : List α :=
  l.foldl (fun acc x ↦ if x ∈ acc then acc else x :: acc) []

theorem listDedup_props {α : Type*} [DecidableEq α] (l : List α) :
    (listDedup l).Nodup ∧ ∀ x, x ∈ listDedup l ↔ x ∈ l := by
  suffices h : ∀ l acc : List α, acc.Nodup → (l.foldl (fun a x ↦ if x ∈ a then a else x :: a)
      acc).Nodup ∧ ∀ y, y ∈ l.foldl (fun a x ↦ if x ∈ a then a else x :: a) acc ↔ y ∈ acc ∨ y ∈ l
    by simpa [listDedup] using h l [] List.nodup_nil
  intro l; induction l with
  | nil => exact fun _ h ↦ ⟨h, fun _ ↦ by simp⟩
  | cons x _ ih =>
    intro acc h; simp only [List.foldl_cons]; split_ifs with hx
    · exact ⟨(ih acc h).1, fun y ↦ by rw [(ih acc h).2 y, List.mem_cons]; exact ⟨fun h1 ↦
        h1.elim .inl (.inr ∘ .inr), fun h1 ↦ h1.elim .inl (·.elim (fun e ↦ .inl (e ▸ hx)) .inr)⟩⟩
    · have h1 := List.nodup_cons.mpr ⟨hx, h⟩
      exact ⟨(ih _ h1).1, fun y ↦ by rw [(ih _ h1).2 y, List.mem_cons, List.mem_cons]; tauto⟩

theorem primrec_listDedup {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec (listDedup (α := α)) :=
  list_foldl Primrec.id (const []) <| (ite (primrecRel_listMem.comp (snd.comp snd) (fst.comp snd))
    (fst.comp snd) (list_cons.comp (snd.comp snd) (fst.comp snd))).to₂

private def closureStep {α β : Type*} [DecidableEq β]
    (adj : α → β → β → Bool) (a : α) (xs acc : List β) : List β :=
  acc ++ xs.filter fun y ↦ !decide (y ∈ acc) && acc.any fun z ↦ adj a z y || adj a y z

/-- Connected component of `x` within finite vertex list `xs` under symmetric closure of `adj a`. -/
def graphClosure {α β : Type*} [DecidableEq β]
    (adj : α → β → β → Bool) (a : α) (xs : List β) (x : β) : List β :=
  Nat.rec (motive := fun _ ↦ List β) [x] (fun _ ↦ closureStep adj a xs) (xs.length + 1)

theorem primrec_graphClosure {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {adj : α → β → β → Bool} (hadj : Primrec fun p : α × β × β ↦ adj p.1 p.2.1 p.2.2) :
    Primrec fun p : (α × List β) × β ↦ graphClosure adj p.1.1 p.1.2 p.2 :=
  have hb := (Primrec.or.comp (hadj.comp ((fst.comp (fst.comp (fst.comp fst))).pair (snd.pair
    (snd.comp fst)))) (hadj.comp ((fst.comp (fst.comp (fst.comp fst))).pair
    ((snd.comp fst).pair snd)))).to₂
  have hc := (Primrec.and.comp (Primrec.not.comp (primrecRel_listMem.comp snd
    (snd.comp fst)).decide) (primrec_listAny_bool (snd.comp fst) hb)).to₂
  (nat_rec' (Primrec.succ.comp (list_length.comp (snd.comp fst))) (list_cons.comp snd (const []))
    (list_append.comp (snd.comp snd) ((primrec_listFilter_bool (snd.comp fst) hc).comp
      ((fst.comp fst).pair (snd.comp snd)))).to₂).of_eq fun _ ↦ rfl

theorem mem_graphClosure_iff {α β : Type*} [DecidableEq β] (adj : α → β → β → Bool)
    (a : α) (xs : List β) (u : {z : β // z ∈ xs}) {y : β} :
    (y ∈ graphClosure adj a xs u.1 → y ∈ xs) ∧ (∀ hy : y ∈ xs,
      y ∈ graphClosure adj a xs u.1 ↔ Relation.EqvGen (fun p q : {z : β // z ∈ xs} ↦
        adj a p.1 q.1 = true ∨ adj a q.1 p.1 = true) u ⟨y, hy⟩) := by
  let R' : {z : β // z ∈ xs} → {z : β // z ∈ xs} → Prop :=
    fun p q ↦ adj a p.1 q.1 = true ∨ adj a q.1 p.1 = true
  let F := Nat.rec (motive := fun _ ↦ List β) [u.1] (fun _ ↦ closureStep adj a xs)
  have hkeep : ∀ {j k}, j ≤ k → ∀ {z}, z ∈ F j → z ∈ F k := fun hjk _ hz ↦ by
    induction hjk with | refl => exact hz | step _ ih => exact List.mem_append.mpr (.inl ih)
  have hsub : ∀ k z, z ∈ F k → ∃ hz : z ∈ xs, Relation.EqvGen R' u ⟨z, hz⟩ := fun k ↦ by
    induction k with
    | zero => exact fun _ hz ↦ (List.mem_singleton.mp hz) ▸ ⟨u.2, .refl u⟩
    | succ _ ih =>
      intro z hz; rcases List.mem_append.mp hz with hk | hf; · exact ih z hk
      obtain ⟨hzs, hc⟩ := List.mem_filter.mp hf; simp only [Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, List.any_eq_true, Bool.or_eq_true] at hc
      obtain ⟨_, w, hw, hR⟩ := hc; exact ⟨hzs, (ih w hw).2.trans _ _ _ (.rel _ _ hR)⟩
  refine ⟨fun h ↦ (hsub (xs.length + 1) y h).1, fun hy ↦
    ⟨fun h ↦ (hsub (xs.length + 1) y h).2, fun hrel ↦ ?_⟩⟩
  have hstab : ∃ k ≤ xs.length, (F (k + 1)).toFinset = (F k).toFinset := by
    by_contra hno; push Not at hno
    have hlt : ∀ k ≤ xs.length + 1, k ≤ (F k).toFinset.card := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        exact Nat.lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card <|
          Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ List.mem_toFinset.mpr (hkeep (Nat.le_succ k)
            (List.mem_toFinset.mp hz)), (hno k (by omega)).symm⟩)
    have := (hlt (xs.length + 1) le_rfl).trans ((Finset.card_le_card fun z hz ↦
      List.mem_toFinset.mpr (hsub (xs.length + 1) z (List.mem_toFinset.mp hz)).1).trans
      (List.toFinset_card_le xs)); omega
  obtain ⟨k₀, hk₀, hkeq⟩ := hstab
  have hstep : ∀ {p q : {z : β // z ∈ xs}}, p.1 ∈ F k₀ → R' p q → q.1 ∈ F k₀ :=
    fun {p q} hp hR ↦ by by_contra hq0; exact hq0 (List.mem_toFinset.mp (hkeq ▸
      List.mem_toFinset.mpr (List.mem_append.mpr <| .inr <| List.mem_filter.mpr ⟨q.2, by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
          Bool.or_eq_true]; exact ⟨hq0, _, hp, hR⟩⟩)))
  have hiff : ∀ {a₁ b₁}, Relation.EqvGen R' a₁ b₁ → (a₁.1 ∈ F k₀ ↔ b₁.1 ∈ F k₀) := fun h ↦ by
    induction h with
    | rel _ _ h => exact ⟨(hstep · h), (hstep · h.symm)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ i => exact i.symm
    | trans _ _ _ _ _ a b => exact a.trans b
  exact hkeep (Nat.le_succ_of_le hk₀) ((hiff hrel).mp (hkeep (Nat.zero_le k₀) (by simp [F])))

/-- Count equivalence classes on a nodup list `xs` by electing minimum-`encode` representatives. -/
def countClasses {α β : Type*} [Primcodable β] [DecidableEq β]
    (adj : α → β → β → Bool) (a : α) (xs : List β) : ℕ :=
  (xs.filter fun x ↦ (graphClosure adj a xs x).all fun y ↦ decide (encode x ≤ encode y)).length

theorem primrec₂_countClasses {α β : Type*} [Primcodable α] [Primcodable β]
    [DecidableEq β] {adj : α → β → β → Bool}
    (hadj : Primrec fun p : α × β × β ↦ adj p.1 p.2.1 p.2.2) : Primrec₂ (countClasses adj) :=
  have hle := (Primrec.nat_le.comp (Primrec.encode.comp (snd.comp fst))
    (Primrec.encode.comp snd)).decide.to₂
  (list_length.comp (primrec_listFilter_bool snd (primrec_listAll_bool
    ((primrec_graphClosure hadj).comp Primrec.id) hle).to₂)).to₂.of_eq fun _ _ ↦ rfl

theorem countClasses_eq_card_quotient {α β : Type*} [Primcodable β] [DecidableEq β]
    (adj : α → β → β → Bool) (a : α) (xs : List β) (hnd : xs.Nodup) (S : Setoid {x : β // x ∈ xs})
    (hS : ∀ u v : {x : β // x ∈ xs}, S.r u v ↔ Relation.EqvGen
      (fun p q : {x : β // x ∈ xs} ↦ adj a p.1 q.1 = true ∨ adj a q.1 p.1 = true) u v) :
    countClasses adj a xs = Nat.card (Quotient S) := by
  classical
  have _ : Finite {x : β // x ∈ xs} := xs.finite_toSet
  let _ := Fintype.ofFinite {x : β // x ∈ xs}; let _ := Fintype.ofFinite (Quotient S)
  let reps := xs.filter fun x ↦ (graphClosure adj a xs x).all fun y ↦ decide (encode x ≤ encode y)
  have hreps : ∀ {x}, x ∈ reps ↔ ∃ hx : x ∈ xs,
      ∀ y : {z // z ∈ xs}, S.r ⟨x, hx⟩ y → encode x ≤ encode y.1 := fun {x} ↦ by
    simp only [reps, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hx, hm⟩ ↦ ⟨hx, fun y hy ↦ hm y.1 (((mem_graphClosure_iff adj a xs ⟨x, hx⟩).2
      y.2).mpr ((hS _ _).mp hy))⟩, fun ⟨hx, hm⟩ ↦ ⟨hx, fun y hy ↦
      have hy' := (mem_graphClosure_iff adj a xs ⟨x, hx⟩).1 hy
      hm ⟨y, hy'⟩ ((hS _ _).mpr (((mem_graphClosure_iff adj a xs ⟨x, hx⟩).2 hy').mp hy))⟩⟩
  have hbij : Function.Bijective (fun r : {x : β // x ∈ reps} ↦
      (⟦⟨r.1, (List.mem_filter.mp r.2).1⟩⟧ : Quotient S)) :=
    ⟨fun r₁ r₂ heq ↦ Subtype.ext (encode_injective (le_antisymm ((hreps.mp r₁.2).2 _
      (Quotient.exact heq)) ((hreps.mp r₂.2).2 _ (Setoid.symm (Quotient.exact heq))))), fun q ↦ by
      obtain ⟨m, hmT, hm⟩ := (Finset.univ.filter fun u : {x : β // x ∈ xs} ↦
        Quotient.mk S u = q).exists_min_image (fun u ↦ encode u.1)
          ⟨q.out, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.out_eq⟩⟩
      exact ⟨⟨m.1, hreps.mpr ⟨m.2, fun y hy ↦ hm y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Quotient.sound hy).symm.trans (Finset.mem_filter.mp hmT).2⟩)⟩⟩,
        (Finset.mem_filter.mp hmT).2⟩⟩
  rw [Nat.card_eq_fintype_card, countClasses, show (xs.filter _).length = reps.length from rfl,
    ← List.toFinset_card_of_nodup (hnd.filter _),
    ← Fintype.card_of_subtype reps.toFinset (fun _ ↦ List.mem_toFinset)]
  exact Fintype.card_of_bijective hbij

end

theorem eqvGen_equiv_iff {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (e : α ≃ β) (hRS : ∀ a b, R a b ↔ S (e a) (e b)) {u v : α} :
    Relation.EqvGen R u v ↔ Relation.EqvGen S (e u) (e v) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel _ _ r => exact .rel _ _ ((hRS _ _).mp r) | refl _ => exact .refl _
    | symm _ _ _ i => exact i.symm | trans _ _ _ _ _ a b => exact .trans _ _ _ a b
  · generalize hx : e u = x at h; generalize hy : e v = y at h
    induction h generalizing u v with
    | rel x' y' hr => obtain ⟨a, rfl⟩ := e.surjective x'; obtain ⟨b, rfl⟩ := e.surjective y'
                      rw [e.injective hx, e.injective hy]; exact .rel _ _ ((hRS a b).mpr hr)
    | refl _ => rw [e.injective (hx.trans hy.symm)]; exact .refl _
    | symm _ _ _ ih => exact (ih hy hx).symm
    | trans _ y' _ _ _ i1 i2 =>
      obtain ⟨m, rfl⟩ := e.surjective y'; exact .trans _ _ _ (i1 hx rfl) (i2 rfl hy)

theorem eqvGen_imp_reachable {α β : Type*} {G : Graph α β} {R : α → α → Prop}
    (hR : ∀ {a b}, R a b → G.Reachable a b) {x y : α} (hx : x ∈ V(G))
    (h : Relation.EqvGen R x y) : G.Reachable x y := by
  suffices hs : ∀ {a b}, Relation.EqvGen R a b → a = b ∨ G.Reachable a b from
    (hs h).elim (fun e ↦ e ▸ .refl hx) id
  intro a b hab; induction hab with
  | rel _ _ r => exact .inr (hR r)
  | refl _ => exact .inl rfl
  | symm _ _ _ ih => exact ih.elim (fun e ↦ .inl e.symm) (.inr ·.symm)
  | trans _ _ _ _ _ i1 i2 =>
    exact i1.elim (· ▸ i2) fun h₁ ↦ i2.elim (fun e ↦ .inr (e ▸ h₁)) (.inr <| h₁.trans ·)

end Papers.arxiv_2409_03113
