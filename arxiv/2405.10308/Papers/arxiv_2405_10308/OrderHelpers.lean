module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eden Frenkel, Tej Chajed, Oded Padon,
   Sharon Shoham, "Efficient Implementation of an Abstract Domain of Quantified First-Order
   Formulas", arXiv:2405.10308, https://arxiv.org/abs/2405.10308. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Defs.LinearOrder

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-!
# Order Combinators for Bounded First-Order Formula Canonicalization

This helper module provides the lexicographic total-order combinators and finite-poset minimality
lemmas used to construct and verify Definition 3 (`def:canonicalization`) and Theorems 2–3 of
`arXiv:2405.10308`.

## Main definitions

- `AndLexLT`: strict left-to-right lexicographic order on lists where longer prefixes are smaller.
- `liftLinearOrder`, `lexProdLinearOrder`, `rlexLinearOrder`, `andLexLinearOrder`: computable
  `LinearOrder` combinators for pairs, right-to-left lists (`∨_k[L]`), and longer-prefix-first
  lists (`∧_ω[L]`).

## Main results

- `rlexLE_of_inj_le`: pigeonhole lemma showing right-to-left lexicographic order extends injective
  elementwise subsumption on sorted lists.
- `andLexLE_of_subsumes_antichain`: structural induction showing longer-prefix-first order extends
  conjunctive subsumption on strictly sorted antichains.
- `exists_min_of_finite`: every element of a finite poset lies above a minimal element.
-/

public section

namespace Papers.arxiv_2405_10308

/-- Strict left-to-right lexicographic order on lists where a longer prefix is smaller
(`a :: as < []`), used to extend `⊑_{∧_ω[L]}` on sorted antichains. -/
inductive AndLexLT {α : Type*} (lt : α → α → Prop) : List α → List α → Prop
  | cons_nil (a : α) (as : List α) : AndLexLT lt (a :: as) []
  | rel {a b : α} (as bs : List α) (h : lt a b) : AndLexLT lt (a :: as) (b :: bs)
  | cons {a : α} {as bs : List α} (h : AndLexLT lt as bs) : AndLexLT lt (a :: as) (a :: bs)

private lemma andLexLT_irrefl {α : Type*} {lt : α → α → Prop} (hirr : ∀ a, ¬ lt a a) :
    ∀ l : List α, ¬ AndLexLT lt l l
  | [], h => by cases h
  | a :: as, h => by
    cases h with
    | rel _ _ hab => exact hirr a hab
    | cons htail => exact andLexLT_irrefl hirr as htail

private lemma andLexLT_trans {α : Type*} {lt : α → α → Prop}
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) :
    ∀ {l₁ l₂ l₃ : List α}, AndLexLT lt l₁ l₂ → AndLexLT lt l₂ l₃ → AndLexLT lt l₁ l₃
  | _, _, _, .cons_nil _ _, h₂ => by cases h₂
  | _, _, _, .rel _ _ _, .cons_nil _ _ => .cons_nil _ _
  | _, _, _, .rel _ _ h₁, .rel _ _ h₂ => .rel _ _ (htrans _ _ _ h₁ h₂)
  | _, _, _, .rel _ _ h₁, .cons _ => .rel _ _ h₁
  | _, _, _, .cons _, .cons_nil _ _ => .cons_nil _ _
  | _, _, _, .cons _, .rel _ _ h₂ => .rel _ _ h₂
  | _, _, _, .cons h₁, .cons h₂ => .cons (andLexLT_trans htrans h₁ h₂)

private lemma andLexLT_trichotomous {α : Type*} {lt : α → α → Prop}
    (htri : ∀ a b, lt a b ∨ a = b ∨ lt b a) :
    ∀ l₁ l₂ : List α, AndLexLT lt l₁ l₂ ∨ l₁ = l₂ ∨ AndLexLT lt l₂ l₁
  | [], [] => Or.inr (Or.inl rfl)
  | a :: as, [] => Or.inl (.cons_nil a as)
  | [], b :: bs => Or.inr (Or.inr (.cons_nil b bs))
  | a :: as, b :: bs => by
    rcases htri a b with hab | rfl | hba
    · exact Or.inl (.rel as bs hab)
    · rcases andLexLT_trichotomous htri as bs with h | rfl | h
      · exact Or.inl (.cons h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (.cons h))
    · exact Or.inr (Or.inr (.rel bs as hba))

private def decidableAndLexLT {α : Type*} [LinearOrder α] :
    ∀ l₁ l₂ : List α, Decidable (AndLexLT (· < ·) l₁ l₂)
  | [], [] => isFalse (fun h => by cases h)
  | a :: as, [] => isTrue (.cons_nil a as)
  | [], _ :: _ => isFalse (fun h => by cases h)
  | a :: as, b :: bs =>
    if hab : a < b then
      isTrue (.rel as bs hab)
    else if heq : a = b then
      match decidableAndLexLT as bs with
      | isTrue h => isTrue (heq ▸ .cons h)
      | isFalse h => isFalse fun hlt => by
        subst heq
        cases hlt with
        | rel _ _ h' => exact hab h'
        | cons h' => exact h h'
    else
      isFalse fun hlt => by
        cases hlt with
        | rel _ _ h' => exact hab h'
        | cons _ => exact heq rfl

/-- Builds a `LinearOrder` from a strict total order with decidable equality and strict relation. -/
@[instance_reducible]
def linearOrderOfStrict {α : Type*} (lt : α → α → Prop)
    (hirr : ∀ a, ¬ lt a a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (htri : ∀ a b, lt a b ∨ a = b ∨ lt b a)
    (decEq : DecidableEq α) (decLT : DecidableRel lt) : LinearOrder α where
  le a b := a = b ∨ lt a b
  lt := lt
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (htrans a b c hab hbc)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, fun hba => ?_⟩
      rcases hba with rfl | hba
      · exact hirr b h
      · exact hirr a (htrans a b a h hba)
    · rintro ⟨rfl | h, hba⟩
      · exact absurd (Or.inl rfl) hba
      · exact h
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact absurd (htrans a b a hab hba) (hirr a)
  le_total a b := by
    rcases htri a b with h | rfl | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  toDecidableEq := decEq
  toDecidableLT := decLT
  toDecidableLE a b :=
    match decEq a b, decLT a b with
    | isTrue h, _ => isTrue (Or.inl h)
    | isFalse _, isTrue h => isTrue (Or.inr h)
    | isFalse h₁, isFalse h₂ => isFalse fun h => h.elim h₁ h₂

/-- Pulls back a `LinearOrder` along an injective function. -/
@[instance_reducible]
def liftLinearOrder {α β : Type*} (lin : LinearOrder α) (f : β → α)
    (hf : Function.Injective f) : LinearOrder β :=
  let _ := lin
  linearOrderOfStrict (fun a b => f a < f b)
    (fun a => lt_irrefl (f a))
    (fun _ _ _ h₁ h₂ => lt_trans h₁ h₂)
    (fun a b => by
      rcases lt_trichotomy (f a) (f b) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hf h))
      · exact Or.inr (Or.inr h))
    (fun a b => decidable_of_iff (f a = f b) hf.eq_iff)
    (fun _ _ => inferInstance)

/-- Lexicographic linear order on pairs `α × β`. -/
@[instance_reducible]
def lexProdLinearOrder {α β : Type*} (lin₁ : LinearOrder α) (lin₂ : LinearOrder β) :
    LinearOrder (α × β) :=
  let _ := lin₁
  let _ := lin₂
  let lt : α × β → α × β → Prop := fun p q => p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
  linearOrderOfStrict lt
    (fun p h => by
      rcases h with h | ⟨_, h⟩
      · exact lt_irrefl p.1 h
      · exact lt_irrefl p.2 h)
    (fun _ _ _ hab hbc => by
      rcases hab with h₁ | ⟨heq₁, h₂⟩
      · rcases hbc with h₁' | ⟨heq₁', _⟩
        · exact Or.inl (lt_trans h₁ h₁')
        · exact Or.inl (heq₁' ▸ h₁)
      · rcases hbc with h₁' | ⟨heq₁', h₂'⟩
        · exact Or.inl (heq₁ ▸ h₁')
        · exact Or.inr ⟨heq₁.trans heq₁', lt_trans h₂ h₂'⟩)
    (fun a b => by
      rcases lt_trichotomy a.1 b.1 with h₁ | h₁ | h₁
      · exact Or.inl (Or.inl h₁)
      · rcases lt_trichotomy a.2 b.2 with h₂ | h₂ | h₂
        · exact Or.inl (Or.inr ⟨h₁, h₂⟩)
        · exact Or.inr (Or.inl (Prod.ext h₁ h₂))
        · exact Or.inr (Or.inr (Or.inr ⟨h₁.symm, h₂⟩))
      · exact Or.inr (Or.inr (Or.inl h₁)))
    (fun _ _ => inferInstance)
    (fun _ _ => inferInstance)

private def decidableListLex {α : Type*} [LinearOrder α] :
    ∀ l₁ l₂ : List α, Decidable (List.Lex (· < ·) l₁ l₂)
  | [], [] => isFalse (fun h => by cases h)
  | [], _ :: _ => isTrue List.Lex.nil
  | _ :: _, [] => isFalse (fun h => by cases h)
  | a :: as, b :: bs =>
    if hab : a < b then
      isTrue (List.Lex.rel hab)
    else if heq : a = b then
      match decidableListLex as bs with
      | isTrue h => isTrue (heq ▸ List.Lex.cons h)
      | isFalse h => isFalse fun hlt => by
        subst heq
        cases hlt with
        | rel h' => exact hab h'
        | cons h' => exact h h'
    else
      isFalse fun hlt => by
        cases hlt with
        | rel h' => exact hab h'
        | cons _ => exact heq rfl

private lemma listLex_irrefl {α : Type*} {lt : α → α → Prop} (hirr : ∀ a, ¬ lt a a) :
    ∀ l : List α, ¬ List.Lex lt l l
  | [], h => by cases h
  | a :: as, h => by
    cases h with
    | rel hab => exact hirr a hab
    | cons htail => exact listLex_irrefl hirr as htail

private lemma listLex_trans {α : Type*} {lt : α → α → Prop}
    (htrans : ∀ a b c, lt a b → lt b c → lt a c) :
    ∀ {l₁ l₂ l₃ : List α}, List.Lex lt l₁ l₂ → List.Lex lt l₂ l₃ → List.Lex lt l₁ l₃
  | _, _, _, .nil, .rel _ => .nil
  | _, _, _, .nil, .cons _ => .nil
  | _, _, _, .rel h₁, .rel h₂ => .rel (htrans _ _ _ h₁ h₂)
  | _, _, _, .rel h₁, .cons _ => .rel h₁
  | _, _, _, .cons _, .rel h₂ => .rel h₂
  | _, _, _, .cons h₁, .cons h₂ => .cons (listLex_trans htrans h₁ h₂)

private lemma listLex_trichotomous {α : Type*} {lt : α → α → Prop}
    (htri : ∀ a b, lt a b ∨ a = b ∨ lt b a) :
    ∀ l₁ l₂ : List α, List.Lex lt l₁ l₂ ∨ l₁ = l₂ ∨ List.Lex lt l₂ l₁
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl .nil
  | _ :: _, [] => Or.inr (Or.inr .nil)
  | a :: as, b :: bs => by
    rcases htri a b with hab | rfl | hba
    · exact Or.inl (.rel hab)
    · rcases listLex_trichotomous htri as bs with h | rfl | h
      · exact Or.inl (.cons h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (.cons h))
    · exact Or.inr (Or.inr (.rel hba))

/-- Left-to-right lexicographic `LinearOrder` on `List α`. -/
@[instance_reducible]
def listLexLinearOrder {α : Type*} (lin : LinearOrder α) : LinearOrder (List α) :=
  let _ := lin
  linearOrderOfStrict (List.Lex (· < ·))
    (listLex_irrefl lt_irrefl)
    (fun _ _ _ h₁ h₂ => listLex_trans (lt := (· < ·)) (fun _ _ _ => lt_trans) h₁ h₂)
    (listLex_trichotomous lt_trichotomy)
    (fun _ _ => inferInstance)
    decidableListLex

/-- Right-to-left lexicographic `LinearOrder` on `List α` (used for `∨_k[L]`). -/
@[instance_reducible]
def rlexLinearOrder {α : Type*} (lin : LinearOrder α) : LinearOrder (List α) :=
  liftLinearOrder (listLexLinearOrder lin) List.reverse List.reverse_injective

/-- Left-to-right longer-prefix-first lexicographic `LinearOrder` on `List α` (for `∧_ω[L]`). -/
@[instance_reducible]
def andLexLinearOrder {α : Type*} (lin : LinearOrder α) : LinearOrder (List α) :=
  let _ := lin
  linearOrderOfStrict (AndLexLT (· < ·))
    (andLexLT_irrefl lt_irrefl)
    (fun _ _ _ h₁ h₂ => andLexLT_trans (lt := (· < ·)) (fun _ _ _ => lt_trans) h₁ h₂)
    (andLexLT_trichotomous lt_trichotomy)
    (fun _ _ => inferInstance)
    decidableAndLexLT

lemma liftLinearOrder_le_iff {α β : Type*} (lin : LinearOrder α) (f : β → α)
    (hf : Function.Injective f) (a b : β) :
    (liftLinearOrder lin f hf).le a b ↔ a = b ∨ lin.lt (f a) (f b) :=
  Iff.rfl

lemma liftLinearOrder_le_of_le {α β : Type*} (lin : LinearOrder α) (f : β → α)
    (hf : Function.Injective f) {a b : β} (h : lin.le (f a) (f b)) :
    (liftLinearOrder lin f hf).le a b := by
  let _ := lin
  rw [liftLinearOrder_le_iff]
  rcases lt_or_eq_of_le h with hlt | heq
  · exact Or.inr hlt
  · exact Or.inl (hf heq)

lemma lexProdLinearOrder_le_iff {α β : Type*} (lin₁ : LinearOrder α) (lin₂ : LinearOrder β)
    (a b : α × β) :
    (lexProdLinearOrder lin₁ lin₂).le a b ↔
      a = b ∨ lin₁.lt a.1 b.1 ∨ (a.1 = b.1 ∧ lin₂.lt a.2 b.2) :=
  Iff.rfl

lemma lexProdLinearOrder_le_of_le {α β : Type*} (lin₁ : LinearOrder α) (lin₂ : LinearOrder β)
    {a b : α × β} (h₁ : lin₁.le a.1 b.1) (h₂ : lin₂.le a.2 b.2) :
    (lexProdLinearOrder lin₁ lin₂).le a b := by
  let _ := lin₁
  let _ := lin₂
  rw [lexProdLinearOrder_le_iff]
  rcases lt_or_eq_of_le h₁ with hlt₁ | heq₁
  · exact Or.inr (Or.inl hlt₁)
  · rcases lt_or_eq_of_le h₂ with hlt₂ | heq₂
    · exact Or.inr (Or.inr ⟨heq₁, hlt₂⟩)
    · exact Or.inl (Prod.ext heq₁ heq₂)

lemma rlexLinearOrder_le_iff {α : Type*} (lin : LinearOrder α) (l₁ l₂ : List α) :
    (rlexLinearOrder lin).le l₁ l₂ ↔ l₁ = l₂ ∨ List.Lex lin.lt l₁.reverse l₂.reverse :=
  Iff.rfl

lemma andLexLinearOrder_le_iff {α : Type*} (lin : LinearOrder α) (l₁ l₂ : List α) :
    (andLexLinearOrder lin).le l₁ l₂ ↔ l₁ = l₂ ∨ AndLexLT lin.lt l₁ l₂ :=
  Iff.rfl

private lemma listLex_eq_or_lt_of_length_le_of_pointwise {α : Type*} [LinearOrder α] :
    ∀ {u v : List α} (hlen : u.length ≤ v.length),
      (∀ i (hi : i < u.length), u[i] ≤ v[i]'(lt_of_lt_of_le hi hlen)) →
      u = v ∨ List.Lex (· < ·) u v
  | [], [], _, _ => Or.inl rfl
  | [], _ :: _, _, _ => Or.inr List.Lex.nil
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hpw => by
    have hab : a ≤ b := hpw 0 (Nat.zero_lt_succ _)
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact Or.inr (List.Lex.rel hlt)
    · have htail := listLex_eq_or_lt_of_length_le_of_pointwise (Nat.le_of_succ_le_succ hlen)
        (fun i hi => hpw (i + 1) (Nat.succ_lt_succ hi))
      rcases htail with rfl | htail
      · exact Or.inl rfl
      · exact Or.inr (List.Lex.cons htail)

/-- Key pigeonhole lemma for `∨_k[L]`: if `l₁` and `l₂` are sorted in ascending order and there is
an injection `m` with `l₁[i] ≤ l₂[m i]`, then `l₁ ≤_rlex l₂`. -/
theorem rlexLE_of_inj_le {α : Type*} (lin : LinearOrder α) {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise lin.le) (h₂ : l₂.Pairwise lin.le)
    (m : Fin l₁.length → Fin l₂.length) (hinj : Function.Injective m)
    (hle : ∀ i : Fin l₁.length, lin.le l₁[i] l₂[m i]) :
    (rlexLinearOrder lin).le l₁ l₂ := by
  let _ := lin
  have hlen : l₁.length ≤ l₂.length := by
    have hcard := Fintype.card_le_of_injective m hinj
    simpa using hcard
  have hrev_len : l₁.reverse.length ≤ l₂.reverse.length := by simpa using hlen
  have hpw : ∀ (r : ℕ) (hr : r < l₁.reverse.length),
      l₁.reverse[r] ≤ l₂.reverse[r]'(lt_of_lt_of_le hr hrev_len) := by
    intro r hr
    have hr₁ : r < l₁.length := by simpa using hr
    have hr₂ : r < l₂.length := lt_of_lt_of_le hr₁ hlen
    let m' : Fin l₁.length → Fin l₂.length := fun i => (m i.rev).rev
    have hm'_inj : Function.Injective m' :=
      Fin.rev_injective.comp (hinj.comp Fin.rev_injective)
    let S : Finset (Fin l₁.length) := Finset.univ.filter (fun i => i.1 ≤ r)
    let T : Finset (Fin l₂.length) := Finset.univ.filter (fun j => j.1 < r)
    have hScard : S.card = r + 1 := by
      have hbij : S.card = (Finset.range (r + 1)).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
        · intro a _ b _ hab
          exact Fin.ext hab
        · intro k hk
          have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          refine ⟨⟨k, lt_of_le_of_lt hk' hr₁⟩, ?_, rfl⟩
          simp [S, hk']
      simpa using hbij
    have hTcard : T.card = r := by
      have hbij : T.card = (Finset.range r).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro a _ b _ hab
          exact Fin.ext hab
        · intro k hk
          have hk' : k < r := Finset.mem_range.mp hk
          refine ⟨⟨k, lt_trans hk' hr₂⟩, ?_, rfl⟩
          simp [T, hk']
      simpa using hbij
    have hnot_sub : ¬ S.image m' ⊆ T := by
      intro hsub
      have hle_card := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective S hm'_inj, hScard, hTcard] at hle_card
      exact Nat.not_succ_le_self r hle_card
    obtain ⟨y, hyS, hyT⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hyS
    have hi_le : i.1 ≤ r := (Finset.mem_filter.mp hiS).2
    have hr_le_mi : r ≤ (m' i).1 := by
      have hnot : ¬ (m' i).1 < r := by
        intro hlt
        exact hyT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact Nat.le_of_not_lt hnot
    have hstep1 : l₁.reverse[r] ≤ l₁.reverse[i.1] := by
      simp only [List.getElem_reverse]
      have hidx : l₁.length - 1 - r ≤ l₁.length - 1 - i.1 := by omega
      rcases lt_or_eq_of_le hidx with hlt | heq
      · exact (List.pairwise_iff_getElem.mp h₁) _ _ (by omega) (by omega) hlt
      · simp [heq]
    have hstep2 : l₁.reverse[i.1] ≤ l₂.reverse[(m' i).1] := by
      have hbase : l₁[i.rev.1] ≤ l₂[(m i.rev).1] := hle i.rev
      have hi_rev : l₁.length - 1 - i.1 = i.rev.1 := by simp [Fin.val_rev]; omega
      have hmi_rev : l₂.length - 1 - (m' i).1 = (m i.rev).1 := by
        simp [m', Fin.val_rev]; omega
      simp only [List.getElem_reverse]
      simpa only [hi_rev, hmi_rev] using hbase
    have hstep3 : l₂.reverse[(m' i).1] ≤ l₂.reverse[r]'(lt_of_lt_of_le hr hrev_len) := by
      simp only [List.getElem_reverse]
      have hidx : l₂.length - 1 - (m' i).1 ≤ l₂.length - 1 - r := by omega
      rcases lt_or_eq_of_le hidx with hlt | heq
      · exact (List.pairwise_iff_getElem.mp h₂) _ _ (by omega) (by omega) hlt
      · simp [heq]
    exact le_trans hstep1 (le_trans hstep2 hstep3)
  rw [rlexLinearOrder_le_iff]
  rcases listLex_eq_or_lt_of_length_le_of_pointwise hrev_len hpw with heq | hlt
  · exact Or.inl (List.reverse_injective heq)
  · exact Or.inr hlt

/-- Key structural-induction lemma for `∧_ω[L]`: if `l₁` and `l₂` are strictly sorted, `l₂` is an
antichain for `sub`, `sub` implies `lin.le`, and every element of `l₂` is subsumed by some element
of `l₁`, then `l₁ ≤_andLex l₂`. -/
theorem andLexLE_of_subsumes_antichain {α : Type*} (lin : LinearOrder α)
    (sub : α → α → Prop) (hsub_le : ∀ a b, sub a b → lin.le a b) :
    ∀ {l₁ l₂ : List α},
      l₁.Pairwise lin.lt → l₂.Pairwise lin.lt →
      l₂.Pairwise (fun a b => ¬ sub a b) →
      (∀ b ∈ l₂, ∃ a ∈ l₁, sub a b) →
      (andLexLinearOrder lin).le l₁ l₂
  | [], [], _, _, _, _ => Or.inl rfl
  | a :: as, [], _, _, _, _ => Or.inr (.cons_nil a as)
  | [], b :: _, _, _, _, hmap => by
    obtain ⟨_, ha, _⟩ := hmap b List.mem_cons_self
    cases ha
  | a :: as, b :: bs, hsort₁, hsort₂, hanti₂, hmap => by
    let _ := lin
    rw [andLexLinearOrder_le_iff]
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inr (.rel as bs hab)
    · have hmap' : ∀ y ∈ bs, ∃ x ∈ as, sub x y := by
        intro y hy
        obtain ⟨x, hx, hxy⟩ := hmap y (List.mem_cons_of_mem a hy)
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact absurd hxy ((List.pairwise_cons.mp hanti₂).1 y hy)
        · exact ⟨x, hxs, hxy⟩
      have htail := andLexLE_of_subsumes_antichain lin sub hsub_le
        (List.pairwise_cons.mp hsort₁).2 (List.pairwise_cons.mp hsort₂).2
        (List.pairwise_cons.mp hanti₂).2 hmap'
      rw [andLexLinearOrder_le_iff] at htail
      rcases htail with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (.cons hlt)
    · exfalso
      obtain ⟨x, hx, hxb⟩ := hmap b List.mem_cons_self
      have hle_xb : x ≤ b := hsub_le x b hxb
      have hle_ax : a ≤ x := by
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact le_refl x
        · exact le_of_lt ((List.pairwise_cons.mp hsort₁).1 x hxs)
      exact lt_irrefl b (lt_of_lt_of_le hba (le_trans hle_ax hle_xb))

/-- Every `List.Perm` yields an index bijection preserving elements. -/
theorem list_perm_exists_equiv_getElem {α : Type*} {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i] := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    let e' : Fin (x :: l₁).length ≃ Fin (x :: l₂).length :=
      { toFun := Fin.cases 0 (fun i => (e i).succ)
        invFun := Fin.cases 0 (fun j => (e.symm j).succ)
        left_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun j => by refine Fin.cases ?_ ?_ j <;> simp }
    refine ⟨e', fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro k
      simpa [e'] using he k
  | @swap x y l =>
    let z0 : Fin (y :: x :: l).length := ⟨0, Nat.zero_lt_succ _⟩
    let z1 : Fin (y :: x :: l).length := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
    let s : Equiv.Perm (Fin (y :: x :: l).length) := Equiv.swap z0 z1
    refine ⟨s, fun i => ?_⟩
    rcases i with ⟨n, hn⟩
    match n with
    | 0 =>
      have h0 : s z0 = z1 := Equiv.swap_apply_left z0 z1
      change (y :: x :: l)[0] = (x :: y :: l)[(s z0).1]
      rw [h0]
      rfl
    | 1 =>
      have h1 : s z1 = z0 := Equiv.swap_apply_right z0 z1
      change (y :: x :: l)[1] = (x :: y :: l)[(s z1).1]
      rw [h1]
      rfl
    | n + 2 =>
      have hne0 : (⟨n + 2, hn⟩ : Fin (y :: x :: l).length) ≠ z0 := by
        simp [z0, Fin.ext_iff]
      have hne1 : (⟨n + 2, hn⟩ : Fin (y :: x :: l).length) ≠ z1 := by
        simp [z1, Fin.ext_iff]
      have hfix : s ⟨n + 2, hn⟩ = ⟨n + 2, hn⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
      change (y :: x :: l)[n + 2] = (x :: y :: l)[(s ⟨n + 2, hn⟩).1]
      simp only [hfix]
      rfl
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i => (he₁ i).trans (he₂ (e₁ i))⟩

/-- If two lists have an index bijection preserving elements, they are permutations. -/
theorem list_perm_of_equiv_getElem {α : Type*} {l₁ l₂ : List α}
    (e : Fin l₁.length ≃ Fin l₂.length) (h : ∀ i, l₁[i] = l₂[e i]) : l₁.Perm l₂ := by
  classical
  rw [List.perm_iff_count]
  intro a
  have hcount : ∀ l : List α,
      l.count a = (Finset.univ.filter (fun i : Fin l.length => l[i] = a)).card := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.count_cons, ih]
      have hsplit : (Finset.univ.filter (fun i : Fin (x :: xs).length => (x :: xs)[i] = a)).card =
          (if x = a then 1 else 0) +
          (Finset.univ.filter (fun i : Fin xs.length => xs[i] = a)).card := by
        let S := Finset.univ.filter (fun i : Fin (x :: xs).length => (x :: xs)[i] = a)
        let S0 := S.filter (fun i => i = 0)
        let S1 := S.filter (fun i => i ≠ 0)
        have hdisj : Disjoint S0 S1 :=
          Finset.disjoint_filter.mpr fun _ _ h0 h1 => h1 h0
        have hunion : S0 ∪ S1 = S := by
          ext i; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; tauto
        have hcard0 : S0.card = if x = a then 1 else 0 := by
          by_cases hxa : x = a
          · have hS0 : S0 = {0} := by
              ext i
              simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · exact And.right
              · rintro rfl; exact ⟨by simpa using hxa, rfl⟩
            simp [hS0, hxa]
          · have hS0 : S0 = ∅ := by
              ext i
              simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false, not_and]
              intro hi h0
              subst h0
              exact hxa hi
            simp [hS0, hxa]
        have hcard1 : S1.card = (Finset.univ.filter (fun i : Fin xs.length => xs[i] = a)).card := by
          refine Finset.card_bij (fun i hi => i.pred (Finset.mem_filter.mp hi).2) ?_ ?_ ?_
          · intro i hi
            have hS := (Finset.mem_filter.mp hi).1
            have hne := (Finset.mem_filter.mp hi).2
            have heq : (x :: xs)[i] = a := (Finset.mem_filter.mp hS).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hsucc : Fin.succ (i.pred hne) = i := Fin.succ_pred i hne
            have heq' : (x :: xs)[Fin.succ (i.pred hne)] = a := hsucc.symm ▸ heq
            exact heq'
          · intro i hi j hj hij
            have hi' := (Finset.mem_filter.mp hi).2
            have hj' := (Finset.mem_filter.mp hj).2
            have := congrArg Fin.succ hij
            rwa [Fin.succ_pred i hi', Fin.succ_pred j hj'] at this
          · intro j hj
            have hjeq := (Finset.mem_filter.mp hj).2
            refine ⟨j.succ, ?_, Fin.pred_succ j⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Fin.succ_ne_zero j⟩
            exact hjeq
        change S.card = _
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard0, hcard1]
      rw [hsplit]
      by_cases hxa : x = a
      · simp [hxa, Nat.add_comm]
      · simp [hxa, beq_false_of_ne hxa]
  rw [hcount l₁, hcount l₂]
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    have heq := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h i).symm.trans heq⟩
  · intro i _ j _ hij
    exact e.injective hij
  · intro j hj
    have heq : l₂[j] = a := (Finset.mem_filter.mp hj).2
    refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply j⟩
    rw [h (e.symm j)]
    simpa only [Equiv.apply_symm_apply] using heq

/-- In any finite set equipped with a partial order on its elements, every element lies above some
minimal element. -/
theorem exists_min_of_finite {α : Type*} {r : α → α → Prop} {F : Set α}
    (hfin : F.Finite)
    (hrefl : ∀ a ∈ F, r a a)
    (htrans : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, r a b → r b c → r a c)
    (hantisymm : ∀ a ∈ F, ∀ b ∈ F, r a b → r b a → a = b)
    {x : α} (hx : x ∈ F) :
    ∃ m ∈ {a ∈ F | ∀ b ∈ F, b ≠ a → ¬ r b a}, r m x := by
  classical
  let s := hfin.toFinset
  have hmem : ∀ a, a ∈ s ↔ a ∈ F := fun a => hfin.mem_toFinset
  suffices h : ∀ n (y : α), y ∈ s → (s.filter (fun b => r b y)).card ≤ n →
      ∃ m ∈ {a ∈ F | ∀ b ∈ F, b ≠ a → ¬ r b a}, r m y by
    exact h s.card x ((hmem x).mpr hx) (Finset.card_filter_le s _)
  intro n
  induction n with
  | zero =>
    intro y hy hcard
    exfalso
    have hyin : y ∈ s.filter (fun b => r b y) :=
      Finset.mem_filter.mpr ⟨hy, hrefl y ((hmem y).mp hy)⟩
    have hpos : 0 < (s.filter (fun b => r b y)).card := Finset.card_pos.mpr ⟨y, hyin⟩
    omega
  | succ n ih =>
    intro y hy hcard
    by_cases hmin : ∀ b ∈ F, b ≠ y → ¬ r b y
    · exact ⟨y, ⟨(hmem y).mp hy, hmin⟩, hrefl y ((hmem y).mp hy)⟩
    · push Not at hmin
      obtain ⟨z, hzF, hzne, hzy⟩ := hmin
      have hzs : z ∈ s := (hmem z).mpr hzF
      have hssub : s.filter (fun b => r b z) ⊂ s.filter (fun b => r b y) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro b hb
          have hb' := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨hb'.1, htrans b ((hmem b).mp hb'.1) z hzF y
            ((hmem y).mp hy) hb'.2 hzy⟩
        · intro heq
          have hyin : y ∈ s.filter (fun b => r b y) :=
            Finset.mem_filter.mpr ⟨hy, hrefl y ((hmem y).mp hy)⟩
          rw [← heq] at hyin
          have hyz : r y z := (Finset.mem_filter.mp hyin).2
          exact hzne (hantisymm z hzF y ((hmem y).mp hy) hzy hyz)
      have hlt : (s.filter (fun b => r b z)).card < (s.filter (fun b => r b y)).card :=
        Finset.card_lt_card hssub
      obtain ⟨m, hm, hmz⟩ := ih z hzs (by omega)
      exact ⟨m, hm, htrans m hm.1 z hzF y ((hmem y).mp hy) hmz hzy⟩

end Papers.arxiv_2405_10308
