module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidetada Wachi, "Decision problem on
   interactions", arXiv:2410.11292, https://arxiv.org/abs/2410.11292v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11292.Interaction
public import Mathlib.Computability.RE

import TauCeti.Computability.RE

/-!
# Constructive Decidability of Exchangeability

Constructive `ComputablePred` proof of `prop:exchangeable-is-decidable` (`main.tex:235-250`) via
finite breadth-first reachability on `(Fin n × Fin n)`.

## Main declarations

- `Papers.arxiv_2410_11292.computablePred_isExchangeable`: primitive-recursive (hence computable)
  decision procedure for `(ofArcList p.1 p.2).IsExchangeable`.
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

open Relation

private def hasArc (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (u v : ℕ × ℕ) : Bool :=
  u != v && (L.elem (u, v) || L.elem (v, u))

private lemma hasArc_eq_true_iff {L : List ((ℕ × ℕ) × (ℕ × ℕ))} {u v : ℕ × ℕ} :
    hasArc L u v = true ↔ u ≠ v ∧ ((u, v) ∈ L ∨ (v, u) ∈ L) := by
  simp [hasArc]

private def stepReach (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (cur : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  (List.range n |>.product (List.range n)).filter fun v ↦
    cur.any (fun u ↦ u == v || hasArc L u v)

private def stepReachIter (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (start : ℕ × ℕ) :
    ℕ → List (ℕ × ℕ)
  | 0 => [start]
  | k + 1 => stepReach n L (stepReachIter n L start k)

private def bfsReach (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (start : ℕ × ℕ) : List (ℕ × ℕ) :=
  stepReachIter n L start (n * n)

private def isExchangeableBool (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  (List.range n |>.product (List.range n)).all fun p ↦
    (bfsReach n L (p.1, p.2)).elem (p.2, p.1)

private lemma mem_range_product_iff {n a b : ℕ} :
    (a, b) ∈ (List.range n).product (List.range n) ↔ a < n ∧ b < n := by
  simp only [List.product, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨fun ⟨a', ha', b', hb', heq⟩ ↦ by rcases heq with ⟨rfl, rfl⟩; exact ⟨ha', hb'⟩,
    fun ⟨ha, hb⟩ ↦ ⟨a, ha, b, hb, rfl, rfl⟩⟩

private lemma mem_stepReach_iff {n : ℕ} {L : List ((ℕ × ℕ) × (ℕ × ℕ))} {cur : List (ℕ × ℕ)}
    {v : ℕ × ℕ} :
    v ∈ stepReach n L cur ↔
      v.1 < n ∧ v.2 < n ∧ (v ∈ cur ∨ ∃ u ∈ cur, u ≠ v ∧ ((u, v) ∈ L ∨ (v, u) ∈ L)) := by
  rcases v with ⟨v1, v2⟩
  simp only [stepReach, List.mem_filter, mem_range_product_iff, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq, hasArc_eq_true_iff]
  constructor
  · rintro ⟨⟨hv1, hv2⟩, u, hu, rfl | hadj⟩
    · exact ⟨hv1, hv2, Or.inl hu⟩
    · exact ⟨hv1, hv2, Or.inr ⟨u, hu, hadj⟩⟩
  · rintro ⟨hv1, hv2, hveq | ⟨u, hu, hadj⟩⟩
    · exact ⟨⟨hv1, hv2⟩, (v1, v2), hveq, Or.inl rfl⟩
    · exact ⟨⟨hv1, hv2⟩, u, hu, Or.inr hadj⟩

private lemma mem_bfsReach_iter_iff {n : ℕ} (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (s t : Fin n) (k : ℕ)
    (v : Fin n × Fin n) :
    (v.1.1, v.2.1) ∈ stepReachIter n L (s.1, t.1) k ↔
      ∃ (m : ℕ) (_ : m ≤ k) (w : Fin (m + 1) → Fin n × Fin n),
        w 0 = (s, t) ∧ w (Fin.last m) = v ∧
        ∀ i : Fin m, (ofArcList n L).phi.Adj (w i.castSucc) (w i.succ) := by
  induction k generalizing v with
  | zero =>
    simp only [stepReachIter, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨0, le_rfl, fun _ ↦ (s, t), rfl, ?_, fun i ↦ Fin.elim0 i⟩
      exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
    · rintro ⟨m, hm, w, hw0, hwlast, _⟩
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      have h0 : w 0 = w (Fin.last 0) := rfl
      rw [hw0, hwlast] at h0
      rw [← h0]
      exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [stepReachIter, mem_stepReach_iff]
    constructor
    · rintro ⟨_, _, hcur | ⟨u, hu, hne, hadj⟩⟩
      · obtain ⟨m, hm, w, hw0, hwlast, hpath⟩ := (ih v).mp hcur
        exact ⟨m, Nat.le_succ_of_le hm, w, hw0, hwlast, hpath⟩
      · have hu_bnd : u.1 < n ∧ u.2 < n := by
          cases k with
          | zero =>
            simp only [stepReachIter, List.mem_singleton] at hu
            subst hu; exact ⟨s.2, t.2⟩
          | succ k' => exact ⟨(mem_stepReach_iff.mp hu).1, (mem_stepReach_iff.mp hu).2.1⟩
        let u' : Fin n × Fin n := (⟨u.1, hu_bnd.1⟩, ⟨u.2, hu_bnd.2⟩)
        obtain ⟨m, hm, w, hw0, hwlast, hpath⟩ := (ih u').mp hu
        let w' : Fin (m + 2) → Fin n × Fin n := Fin.snoc (α := fun _ ↦ Fin n × Fin n) w v
        refine ⟨m + 1, Nat.succ_le_succ hm, w', ?_, ?_, fun i ↦ ?_⟩
        · dsimp only [w']; exact (Fin.snoc_castSucc _ _ 0).trans hw0
        · dsimp only [w']; exact Fin.snoc_last _ _
        · refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · dsimp only [w']
            rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hwlast]
            refine ⟨fun heq ↦ hne (Prod.ext (congrArg (fun p : Fin n × Fin n ↦ p.1.1) heq)
              (congrArg (fun p : Fin n × Fin n ↦ p.2.1) heq)), hadj⟩
          · dsimp only [w']
            rw [Fin.snoc_castSucc, show j.castSucc.succ = j.succ.castSucc from by ext; simp,
              Fin.snoc_castSucc]
            exact hpath j
    · rintro ⟨m, hm, w, hw0, hwlast, hpath⟩
      refine ⟨v.1.2, v.2.2, ?_⟩
      cases m with
      | zero =>
        left
        have h0 : w 0 = w (Fin.last 0) := rfl
        rw [hw0, hwlast] at h0
        rw [← h0]
        exact (ih (s, t)).mpr ⟨0, Nat.zero_le k, fun _ ↦ (s, t), rfl, rfl, fun i ↦ Fin.elim0 i⟩
      | succ m' =>
        rcases lt_or_eq_of_le hm with hlt | heqm
        · exact Or.inl ((ih v).mpr ⟨m' + 1, Nat.lt_succ_iff.mp hlt, w, hw0, hwlast, hpath⟩)
        · have hmk : m' = k := Nat.succ.inj heqm
          right
          let u := w (Fin.last m').castSucc
          have hu : (u.1.1, u.2.1) ∈ stepReachIter n L (s.1, t.1) k := by
            exact (ih u).mpr ⟨m', hmk.le, fun i ↦ w i.castSucc, hw0, rfl,
              fun i ↦ hpath i.castSucc⟩
          have hadj_uv := hpath (Fin.last m')
          rw [Fin.succ_last, hwlast] at hadj_uv
          obtain ⟨hne, hmem⟩ := (ofArcList_adj n L u v).mp hadj_uv
          refine ⟨(u.1.1, u.2.1), hu,
            fun heq ↦ hne (Prod.ext (Fin.ext (congrArg Prod.fst heq))
              (Fin.ext (congrArg Prod.snd heq))), hmem⟩

private lemma reflTransGen_bounded_len {V : Type*} [Fintype V] {R : V → V → Prop} {u v : V}
    (h : ReflTransGen R u v) :
    ∃ (m : ℕ) (_ : m ≤ Fintype.card V) (w : Fin (m + 1) → V),
      w 0 = u ∧ w (Fin.last m) = v ∧ ∀ i : Fin m, R (w i.castSucc) (w i.succ) := by
  classical
  have hchain : ∃ (m : ℕ) (w : Fin (m + 1) → V),
      w 0 = u ∧ w (Fin.last m) = v ∧ ∀ i : Fin m, R (w i.castSucc) (w i.succ) := by
    induction h with
    | refl => exact ⟨0, fun _ ↦ u, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | @tail b c _ hbc ih =>
      obtain ⟨m, w, hw0, hwl, hp⟩ := ih
      refine ⟨m + 1, Fin.snoc (α := fun _ ↦ V) w c,
        (Fin.snoc_castSucc _ _ 0).trans hw0, Fin.snoc_last _ _, fun i ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hwl]; exact hbc
      · rw [Fin.snoc_castSucc, show j.castSucc.succ = j.succ.castSucc from by ext; simp,
          Fin.snoc_castSucc]
        exact hp j
  obtain ⟨m, w, hw0, hwl, hp⟩ := hchain
  suffices hmin : ∀ m : ℕ, ∀ w : Fin (m + 1) → V, w 0 = u → w (Fin.last m) = v →
      (∀ i : Fin m, R (w i.castSucc) (w i.succ)) →
      ∃ m' ≤ m, ∃ w' : Fin (m' + 1) → V, w' 0 = u ∧ w' (Fin.last m') = v ∧
        (∀ i : Fin m', R (w' i.castSucc) (w' i.succ)) ∧ Function.Injective w' by
    obtain ⟨m', _, w', hw'0, hw'l, hp', hinj⟩ := hmin m w hw0 hwl hp
    have hle : m' + 1 ≤ Fintype.card V := by
      simpa using Fintype.card_le_of_injective w' hinj
    exact ⟨m', Nat.le_of_succ_le_succ (Nat.le_succ_of_le hle), w', hw'0, hw'l, hp'⟩
  intro m₀
  induction m₀ using Nat.strong_induction_on with
  | ind m₀ ih =>
    intro w₀ hw0 hwl hp₀
    by_cases hinj : Function.Injective w₀
    · exact ⟨m₀, le_rfl, w₀, hw0, hwl, hp₀, hinj⟩
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hij, hne⟩ := hinj
      wlog hij_lt : i < j generalizing i j
      · exact this j i hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hij_lt) (Ne.symm hne))
      have hdiff_pos : 0 < (j : ℕ) - (i : ℕ) := Nat.sub_pos_of_lt hij_lt
      have hm₀_pos : 0 < m₀ := by omega
      let m₁ := m₀ - ((j : ℕ) - (i : ℕ))
      have hm₁_lt : m₁ < m₀ := Nat.sub_lt hm₀_pos hdiff_pos
      have hj0 : (j : ℕ) ≤ m₀ := Nat.le_of_lt_succ j.2
      have hij_val : (i : ℕ) < (j : ℕ) := hij_lt
      let f : Fin (m₁ + 1) → Fin (m₀ + 1) := fun k ↦
        if hk : (k : ℕ) < (i : ℕ) then ⟨k, lt_trans hk (lt_trans hij_lt j.2)⟩
        else ⟨k + ((j : ℕ) - (i : ℕ)), by omega⟩
      have hw0' : w₀ (f 0) = u := by
        dsimp only [f]
        split_ifs with h
        · exact hw0
        · have hi0 : (i : ℕ) = 0 := by
            simp only [Fin.val_zero, not_lt, Nat.le_zero] at h
            exact h
          have hi_zero : i = 0 := Fin.ext hi0
          calc w₀ (⟨(0 : Fin (m₁ + 1)).1 + ((j : ℕ) - (i : ℕ)), _⟩)
              = w₀ j := by congr 1; ext; simp; omega
            _ = w₀ i := hij.symm
            _ = w₀ 0 := by rw [hi_zero]
            _ = u := hw0
      have hfl : f (Fin.last m₁) = Fin.last m₀ := by
        ext
        dsimp only [f]
        split_ifs with h
        · simp only [Fin.val_last, m₁] at h
          omega
        · simp only [Fin.val_last, m₁]; omega
      have hstep' : ∀ k : Fin m₁, R (w₀ (f k.castSucc)) (w₀ (f k.succ)) := by
        intro k
        have hk_lt : (k : ℕ) < m₀ - ((j : ℕ) - (i : ℕ)) := k.2
        dsimp only [f]
        split_ifs with h1 h2 h2
        · exact hp₀ ⟨k.1, by omega⟩
        · simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
          have hki : k.1 + 1 = (i : ℕ) := by omega
          have heqj : w₀ ⟨k.succ + ((j : ℕ) - (i : ℕ)), by simp [Fin.val_succ]; omega⟩ = w₀ j := by
            congr 1; ext; simp [Fin.val_succ]; omega
          rw [heqj, ← hij]
          have hstepi := hp₀ ⟨k.1, by omega⟩
          convert hstepi using 2
          · ext; simp
          · ext; exact hki.symm
        · simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
          omega
        · simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
          have hstepj := hp₀ ⟨k.1 + ((j : ℕ) - (i : ℕ)), by omega⟩
          convert hstepj using 2
          · ext; simp
          · ext; simp [Fin.val_succ]; omega
      obtain ⟨m', hm', w', h1, h2, h3, h4⟩ := ih m₁ hm₁_lt (w₀ ∘ f) hw0'
        (by simp [hfl, hwl]) hstep'
      exact ⟨m', hm'.trans (Nat.le_of_lt hm₁_lt), w', h1, h2, h3, h4⟩

private lemma isExchangeableBool_eq_true_iff (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    isExchangeableBool n L = true ↔ (ofArcList n L).IsExchangeable := by
  rw [Interaction.isExchangeable_iff]
  simp only [isExchangeableBool, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq]
  constructor
  · intro h s t
    have hmem := h (s.1, t.1) (mem_range_product_iff.mpr ⟨s.2, t.2⟩)
    rw [bfsReach, mem_bfsReach_iter_iff L s t (n * n) (t, s)] at hmem
    obtain ⟨m, _, w, hw0, hwl, hpath⟩ := hmem
    clear h
    suffices ∀ a b : Fin n × Fin n, ∀ k : ℕ, ∀ w' : Fin (k + 1) → Fin n × Fin n,
        w' 0 = a → w' (Fin.last k) = b →
        (∀ i : Fin k, (ofArcList n L).phi.Adj (w' i.castSucc) (w' i.succ)) →
        ReflTransGen (ofArcList n L).phi.Adj a b from this (s, t) (t, s) m w hw0 hwl hpath
    intro a b k w' ha hb hp'
    induction k generalizing b with
    | zero =>
      have h0 : w' 0 = w' (Fin.last 0) := rfl
      rw [ha, hb] at h0; subst h0; exact .refl
    | succ k ih =>
      refine (ih (w' (Fin.last k).castSucc) (fun i ↦ w' i.castSucc) ha rfl
        (fun i ↦ hp' i.castSucc)).tail ?_
      have := hp' (Fin.last k)
      rwa [Fin.succ_last, hb] at this
  · rintro h ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_range_product_iff.mp hab
    let s : Fin n := ⟨a, ha⟩
    let t : Fin n := ⟨b, hb⟩
    obtain ⟨m, hm, w, hw0, hwl, hpath⟩ := reflTransGen_bounded_len (h s t)
    have hcard : Fintype.card (Fin n × Fin n) = n * n := by simp
    rw [bfsReach, mem_bfsReach_iter_iff L s t (n * n) (t, s)]
    exact ⟨m, hm.trans_eq hcard, w, hw0, hwl, hpath⟩

private lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec (fun a ↦ (f a).any fun b ↦ p (a, b)) := by
  have hmap : Primrec (fun a ↦ (f a).map fun b ↦ p (a, b)) := Primrec.list_map hf hp
  have hfold : Primrec (fun bs : List Bool ↦ bs.foldl (· || ·) false) :=
    Primrec.list_foldl Primrec.id (Primrec.const false)
      (Primrec.or.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine (hfold.comp hmap).of_eq fun a ↦ ?_
  clear hmap hfold hf hp
  induction (f a) with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, Bool.false_or, List.any_cons]
    cases p (a, x)
    · simpa using ih
    · clear ih
      induction xs with
      | nil => simp
      | cons y ys ihy => simpa [List.foldl_cons] using ihy

private lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec (fun a ↦ (f a).all fun b ↦ p (a, b)) := by
  have hnot : Primrec (fun x : α × β ↦ !p x) := Primrec.not.comp hp
  refine (Primrec.not.comp (primrec_list_any hf hnot)).of_eq fun a ↦ ?_
  clear hnot hf hp
  induction (f a) <;> simp [*]

private lemma primrec_list_elem {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f : α → List β} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a ↦ (f a).elem (g a)) := by
  refine (primrec_list_any hf (Primrec.beq.comp Primrec.snd (hg.comp Primrec.fst))).of_eq fun a ↦ ?_
  induction (f a) with
  | nil => rfl
  | cons x xs ih =>
    rw [List.any_cons, List.elem_cons, ih]
    by_cases hx : x = g a
    · subst hx; simp
    · simp [beq_false_of_ne hx, beq_false_of_ne (Ne.symm hx)]

private lemma primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec (fun a ↦ (f a).filter fun b ↦ p (a, b)) := by
  have hflat : Primrec (fun a ↦ (f a).flatMap fun b ↦ if p (a, b) then [b] else []) :=
    Primrec.list_flatMap hf <|
      Primrec.ite (Primrec.eq.comp hp (Primrec.const true))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
        (Primrec.const [])
  refine hflat.of_eq fun a ↦ ?_
  clear hflat hf hp
  induction (f a) with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    cases p (a, x) <;> simp [ih]

private lemma primrec_list_product {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → List γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a ↦ (f a).product (g a)) := by
  have hflat : Primrec (fun a ↦ (f a).flatMap fun x ↦ (g a).map fun y ↦ (x, y)) := by
    refine Primrec.list_flatMap hf ?_
    exact Primrec.list_map (hg.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact hflat.of_eq fun a ↦ by simp [List.product]

private lemma primrec_hasArc :
    Primrec (fun p : List ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) × (ℕ × ℕ) ↦
      hasArc p.1 p.2.1 p.2.2) := by
  have h1 : Primrec (fun p : List ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) × (ℕ × ℕ) ↦ p.2.1 != p.2.2) :=
    Primrec.not.comp (Primrec.beq.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))
  have h2 : Primrec (fun p : List ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) × (ℕ × ℕ) ↦
      p.1.elem (p.2.1, p.2.2)) :=
    primrec_list_elem Primrec.fst
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  have h3 : Primrec (fun p : List ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) × (ℕ × ℕ) ↦
      p.1.elem (p.2.2, p.2.1)) :=
    primrec_list_elem Primrec.fst
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
  exact Primrec.and.comp h1 (Primrec.or.comp h2 h3)

private lemma primrec_stepReach :
    Primrec (fun p : (ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))) × List (ℕ × ℕ) ↦
      stepReach p.1.1 p.1.2 p.2) := by
  have hgrid : Primrec (fun p : (ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))) × List (ℕ × ℕ) ↦
      (List.range p.1.1).product (List.range p.1.1)) :=
    primrec_list_product (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
  have hany : Primrec (fun q : ((ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
      q.1.2.any fun u ↦ u == q.2 || hasArc q.1.1.2 u q.2) :=
    primrec_list_any (Primrec.snd.comp Primrec.fst) <|
      Primrec.or.comp
        (Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
        (primrec_hasArc.comp (Primrec.pair
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))))
  exact (primrec_list_filter hgrid hany).of_eq fun _ ↦ rfl

private lemma primrec_isExchangeableBool :
    Primrec (fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) ↦ isExchangeableBool p.1 p.2) := by
  have hiter : Primrec (fun q : ((ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ ↦
      stepReachIter q.1.1.1 q.1.1.2 q.1.2 q.2) := by
    refine (Primrec.nat_rec' Primrec.snd (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.const []))
      (primrec_stepReach.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun q ↦ ?_
    induction q.2 with
    | zero => rfl
    | succ k ih => simpa [stepReachIter] using congrArg (stepReach q.1.1.1 q.1.1.2) ih
  have hbfs : Primrec (fun q : (ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) ↦
      bfsReach q.1.1 q.1.2 q.2) :=
    (hiter.comp (Primrec.pair Primrec.id
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)))).of_eq
      fun _ ↦ rfl
  have hgrid : Primrec (fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) ↦
      (List.range p.1).product (List.range p.1)) :=
    primrec_list_product (Primrec.list_range.comp Primrec.fst) (Primrec.list_range.comp Primrec.fst)
  refine (primrec_list_all hgrid
    (primrec_list_elem (hbfs.comp (Primrec.pair Primrec.fst Primrec.snd))
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)))).of_eq
    fun p ↦ rfl

/-- Decidability of exchangeability (`prop:exchangeable-is-decidable`, `main.tex:235-250`):
testing whether `(S, φ)` is exchangeable is primitive recursive, hence computable. -/
theorem computablePred_isExchangeable :
    ComputablePred fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) ↦
      (ofArcList p.1 p.2).IsExchangeable := by
  classical
  refine (PrimrecPred.computablePred (p := fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) ↦
      isExchangeableBool p.1 p.2 = true) (Primrec.eq.comp primrec_isExchangeableBool
        (Primrec.const true))).of_eq fun p ↦ isExchangeableBool_eq_true_iff p.1 p.2

end Papers.arxiv_2410_11292
