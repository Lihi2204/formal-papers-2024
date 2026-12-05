module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Andrews, Steffen Lempp, Alberto
   Marcone, Joseph S. Miller, Manlio Valenti, "A jump operator on the Weihrauch degrees",
   arXiv:2402.13163, https://arxiv.org/abs/2402.13163v2, DOI:
   https://doi.org/10.1177/22113568241309768. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13163.Totalization

/-!
# Type-2 Computability, Word-Machine, and First-Prefix Realizer Combinators

This module provides reusable `Computable` combinators on lists and booleans, bounded-prefix and
first-prefix Type-2 computable realizer builders, Baire-space pointwise reduction wrappers, list
and `prefixWord` lemmas, and binary power bounds used across the formalization of Andrews, Lempp,
Marcone, Miller, and Valenti, *A jump operator on the Weihrauch degrees* (`arXiv:2402.13163v2`).

## Main declarations

- `Papers.arxiv_2402_13163.computable_not`, `Papers.arxiv_2402_13163.computable_nat_add`,
  `Papers.arxiv_2402_13163.computable_nat_sub`, `Papers.arxiv_2402_13163.computable_nat_mul`,
  `Papers.arxiv_2402_13163.computable_nat_div`, `Papers.arxiv_2402_13163.computable_nat_mod`,
  `Papers.arxiv_2402_13163.computable_nat_max`,
  `Papers.arxiv_2402_13163.computable_list_range`,
  `Papers.arxiv_2402_13163.computable_list_take`,
  `Papers.arxiv_2402_13163.computable_list_drop`,
  `Papers.arxiv_2402_13163.computable_list_tail`,
  `Papers.arxiv_2402_13163.computable_option_isSome`.
- `Papers.arxiv_2402_13163.isType2Computable_mapCoord`,
  `Papers.arxiv_2402_13163.isType2Computable_constCoord`,
  `Papers.arxiv_2402_13163.isType2Computable_bounded`,
  `Papers.arxiv_2402_13163.isType2Computable_some_pair`.
- `Papers.arxiv_2402_13163.strong_baire_of_total`,
  `Papers.arxiv_2402_13163.weihrauch_baire_of_total`,
  `Papers.arxiv_2402_13163.firstPrefixStage`,
  `Papers.arxiv_2402_13163.weihrauchReducible_idBaire_of_firstPrefixStage`.
- `Papers.arxiv_2402_13163.listMaxNat`, `Papers.arxiv_2402_13163.powTwo`,
  `Papers.arxiv_2402_13163.isPrefixMonotone_filterMap_range`,
  `Papers.arxiv_2402_13163.strictMono_of_pairwise_evalWordMachine`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Sections 2–4):
  supporting Type-2 computable functional, word-machine, and prefix-encoding utilities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability

section ComputableCombinators

/-- Computability of `if p a then f a else g a` for a computable `Bool`-valued predicate `p`. -/
lemma computable_ite_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Bool} {f g : α → β} (hp : Computable p) (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ if p a then f a else g a :=
  (Computable.cond hp hf hg).of_eq fun a ↦ by cases p a <;> rfl

/-- Computability of `if p a then f a else g a` for a decidable predicate with computable
`decide`. -/
lemma computable_ite_prop {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : Computable fun a ↦ decide (p a)) (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ if p a then f a else g a :=
  (Computable.cond hp hf hg).of_eq fun a ↦ by by_cases h : p a <;> simp [h]

/-- `Bool.toNat` is computable. -/
lemma computable_bool_toNat : Computable Bool.toNat :=
  (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).to_comp.of_eq fun b ↦
    by cases b <;> rfl

/-- Boolean conjunction `Bool.and` is computable. -/
lemma computable_and : Computable₂ Bool.and :=
  (Primrec.and.comp Primrec.fst Primrec.snd).to_comp.to₂

/-- Boolean disjunction `Bool.or` is computable. -/
lemma computable_or : Computable₂ Bool.or :=
  ((Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd).to_comp.of_eq
    (g := fun p : Bool × Bool ↦ p.1 || p.2) fun ⟨a, b⟩ ↦ by cases a <;> rfl).to₂

/-- Boolean negation `Bool.not` is computable. -/
lemma computable_not : Computable Bool.not :=
  Primrec.not.to_comp

/-- Natural addition is computable. -/
lemma computable_nat_add : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
/-- Natural truncated subtraction is computable. -/
lemma computable_nat_sub : Computable₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
/-- Natural multiplication is computable. -/
lemma computable_nat_mul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
/-- Natural Euclidean division is computable. -/
lemma computable_nat_div : Computable₂ ((· / ·) : ℕ → ℕ → ℕ) := Primrec.nat_div.to_comp
/-- Natural remainder is computable. -/
lemma computable_nat_mod : Computable₂ ((· % ·) : ℕ → ℕ → ℕ) := Primrec.nat_mod.to_comp
/-- Binary maximum on `ℕ` is computable. -/
lemma computable_nat_max : Computable₂ (@max ℕ _) := Primrec.nat_max.to_comp
/-- Decidable `≤` on `ℕ` is computable. -/
lemma computable_nat_le : Computable₂ (fun a b : ℕ ↦ decide (a ≤ b)) :=
  Primrec.nat_le.decide.to_comp.to₂
/-- Decidable `<` on `ℕ` is computable. -/
lemma computable_nat_lt : Computable₂ (fun a b : ℕ ↦ decide (a < b)) :=
  Primrec.nat_lt.decide.to_comp.to₂
/-- Cantor pairing `Nat.pair` is computable. -/
lemma computable_nat_pair : Computable₂ Nat.pair := Primrec₂.natPair.to_comp
/-- `List.range` is computable. -/
lemma computable_list_range : Computable List.range := Primrec.list_range.to_comp
/-- `List.take` is computable. -/
lemma computable_list_take {α : Type*} [Primcodable α] :
    Computable₂ (List.take : ℕ → List α → List α) := Primrec.list_take.to_comp
/-- `List.drop` is computable. -/
lemma computable_list_drop {α : Type*} [Primcodable α] :
    Computable₂ (List.drop : ℕ → List α → List α) := Primrec.list_drop.to_comp
/-- `List.tail` is computable. -/
lemma computable_list_tail {α : Type*} [Primcodable α] :
    Computable (List.tail : List α → List α) := Primrec.list_tail.to_comp
/-- `List.head?` is computable. -/
lemma computable_list_head? {α : Type*} [Primcodable α] :
    Computable (List.head? : List α → Option α) := Primrec.list_head?.to_comp
/-- `List.getD · · 0` on `List ℕ` is computable. -/
lemma computable_list_getD0 : Computable₂ (fun (l : List ℕ) (i : ℕ) ↦ l.getD i 0) :=
  (Primrec.list_getD 0).to_comp
/-- `Option.isSome` is computable. -/
lemma computable_option_isSome {α : Type*} [Primcodable α] :
    Computable (@Option.isSome α) := Primrec.option_isSome.to_comp

/-- Decidable equality on any `Primcodable` type is computable. -/
lemma computable_eq {α : Type*} [Primcodable α] [DecidableEq α] :
    Computable₂ (fun a b : α ↦ decide (a = b)) := Primrec.eq.decide.to_comp.to₂

/-- Right-fold along a list with a computable binary operation is computable. -/
lemma computable_list_foldr {α β : Type*} [Primcodable α] [Primcodable β]
    {op : α → β → β} (hop : Computable₂ op) (e : β) :
    Computable (fun l : List α ↦ l.foldr op e) := by
  let step : β × List α → β × List α := fun p ↦ (p.2.head?.elim p.1 (op · p.1), p.2.tail)
  have hstep : Computable step :=
    ((Computable.option_casesOn (computable_list_head?.comp Computable.snd) Computable.fst
      (hop.comp Computable.snd (Computable.fst.comp Computable.fst)).to₂).of_eq fun p ↦ by
        cases p.2 <;> rfl).pair (computable_list_tail.comp Computable.snd)
  refine (Computable.fst.comp (Computable.nat_rec Computable.list_length
    ((Computable.const e).pair Computable.list_reverse)
    (hstep.comp (Computable.snd.comp Computable.snd)).to₂)).of_eq fun l ↦ ?_
  suffices ∀ r : List α, ∀ b : β,
      (Nat.rec (motive := fun _ ↦ β × List α) (b, r) (fun _ ↦ step) r.length).1 =
      r.foldl (fun acc a ↦ op a acc) b by simpa [List.foldl_reverse] using this l.reverse e
  intro r; induction r with
  | nil => simp
  | cons a s ih =>
    intro b
    have hcomm : ∀ n (p : β × List α),
        Nat.rec (motive := fun _ ↦ β × List α) p (fun _ ↦ step) (n + 1) =
        Nat.rec (step p) (fun _ ↦ step) n := fun n p ↦ by
      induction n with | zero => rfl | succ n ihn => exact congrArg step ihn
    rw [List.length_cons, hcomm, show step (b, a :: s) = (op a b, s) from rfl, ih]; rfl

/-- Computability of `(f a).all (g a)` from computable `f` and `g`. -/
lemma computable_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).all (g a) :=
  ((computable_list_foldr (computable_and.comp Computable.fst Computable.snd).to₂ true).comp
    (Computable.list_map hf hg)).of_eq fun a ↦ by
    induction f a with | nil => rfl | cons _ _ ih => simp [ih]

/-- Computability of `(f a).any (g a)` from computable `f` and `g`. -/
lemma computable_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).any (g a) :=
  (computable_not.comp (computable_list_all hf (computable_not.comp₂ hg))).of_eq fun a ↦ by
    induction f a with | nil => rfl | cons _ _ ih => simp [ih]

/-- Computability of `(f a).filterMap (g a)` from computable `f` and `g`. -/
lemma computable_list_filterMap {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {f : α → List β} {g : α → β → Option γ} (hf : Computable f)
    (hg : Computable₂ g) : Computable fun a ↦ (f a).filterMap (g a) :=
  ((computable_list_foldr (op := fun (o : Option γ) (acc : List γ) ↦
      Option.casesOn o acc (fun x ↦ x :: acc))
    (Computable.option_casesOn Computable.fst Computable.snd
      (Computable.list_cons.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂).to₂
    ([] : List γ)).comp
    (Computable.list_map hf hg)).of_eq fun a ↦ by
    induction f a with | nil => rfl | cons b l ih =>
      simp only [List.map_cons, List.foldr_cons, List.filterMap_cons] at ih ⊢
      cases g a b <;> simp [ih]

/-- Computability of `(f a).filter (g a)` from computable `f` and `g`. -/
lemma computable_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).filter (g a) :=
  (computable_list_filterMap hf (Computable.cond hg
    (Computable.option_some.comp Computable.snd) (Computable.const none)).to₂).of_eq fun a ↦ by
    induction f a with | nil => rfl | cons b l ih =>
      rw [List.filterMap_cons, List.filter_cons]
      cases hb : g a b <;> simpa [hb, Bool.cond_eq_ite] using ih

end ComputableCombinators

section Type2Realizers

/-- Pointwise coordinatewise application `p ↦ (i ↦ f (p i))` of a computable function is Type-2
computable. -/
lemma isType2Computable_mapCoord {f : ℕ → ℕ} (hf : Computable f) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some fun i ↦ f (p i)) :=
  (show (fun p : ℕ → ℕ ↦ Part.some fun i ↦ f ((prefixWord p (i + 1)).getD i 0)) =
      fun p ↦ Part.some fun i ↦ f (p i) from funext fun p ↦ congrArg Part.some
        (funext fun i ↦ by rw [getD_prefixWord p (Nat.lt_succ_self i) 0])) ▸
    isType2Computable_of_bounded_prefix Computable.succ
      (hf.comp (computable_list_getD0.comp Computable.fst Computable.snd)).to₂

/-- Constant stream `p ↦ (fun _ ↦ f (p c))` of a computable function at a fixed coordinate `c` is
Type-2 computable. -/
lemma isType2Computable_constCoord {f : ℕ → ℕ} (hf : Computable f) (c : ℕ) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some fun _ ↦ f (p c)) :=
  (show (fun p : ℕ → ℕ ↦ (Part.some fun _ : ℕ ↦ p c).bind fun s ↦ Part.some fun i ↦ f (s i)) =
      fun p ↦ Part.some fun _ ↦ f (p c) from funext fun _ ↦ by simp) ▸
    (isType2Computable_mapCoord hf).comp (isType2Computable_precomp (Computable.const c))

/-- Any total stream map `F` whose `i`-th value is computably given from `prefixWord p (bound i)`
is Type-2 computable. -/
lemma isType2Computable_bounded {bound : ℕ → ℕ} {g : List ℕ → ℕ → ℕ}
    {F : (ℕ → ℕ) → ℕ → ℕ} (hb : Computable bound) (hg : Computable₂ g)
    (hF : ∀ p i, g (prefixWord p (bound i)) i = F p i) :
    IsType2Computable (fun p ↦ Part.some (F p)) :=
  (show (fun p ↦ Part.some fun i ↦ g (prefixWord p (bound i)) i) =
    fun p ↦ Part.some (F p) from funext fun p ↦ congrArg Part.some (funext (hF p))) ▸
    isType2Computable_of_bounded_prefix hb hg

/-- Pairing two total Type-2 computable stream operators via `pairStream` is Type-2 computable. -/
lemma isType2Computable_some_pair {f g : (ℕ → ℕ) → (ℕ → ℕ)}
    (hf : IsType2Computable (fun p ↦ Part.some (f p)))
    (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ Part.some (pairStream (f p) (g p))) :=
  (show (fun p ↦ (Part.some (f p)).bind fun x ↦ (Part.some (g p)).map (pairStream x)) =
    fun p ↦ Part.some (pairStream (f p) (g p)) from funext fun _ ↦ by simp) ▸ hf.pair hg

/-- Witness `StrongWeihrauchReducible f g` on Baire-represented problems using total Type-2
computable functionals `Φ` and `Ψ`. -/
lemma strong_baire_of_total {f g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hfX : f.ρX = Representation.idBaire) (hfY : f.ρY = Representation.idBaire)
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire)
    {Φ Ψ : (ℕ → ℕ) → (ℕ → ℕ)} (hΦ : IsType2Computable (fun p ↦ Part.some (Φ p)))
    (hΨ : IsType2Computable (fun q ↦ Part.some (Ψ q)))
    (h : ∀ p ∈ f.dom, Φ p ∈ g.dom ∧ ∀ q ∈ g.toMultifunction (Φ p), Ψ q ∈ f.toMultifunction p) :
    StrongWeihrauchReducible f g :=
  (strongWeihrauchReducible_baire_iff hfX hfY hgX hgY).mpr
    ⟨_, _, hΦ, hΨ, fun p hp ↦ ⟨_, Part.mem_some _, (h p hp).1, fun q hq ↦
      ⟨_, Part.mem_some _, (h p hp).2 q hq⟩⟩⟩

/-- Witness `WeihrauchReducible f g` on Baire-represented problems using total Type-2 computable
functionals `Φ` and `Ψ`. -/
lemma weihrauch_baire_of_total {f g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hfX : f.ρX = Representation.idBaire) (hfY : f.ρY = Representation.idBaire)
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire)
    {Φ Ψ : (ℕ → ℕ) → (ℕ → ℕ)} (hΦ : IsType2Computable (fun p ↦ Part.some (Φ p)))
    (hΨ : IsType2Computable (fun pq ↦ Part.some (Ψ pq)))
    (h : ∀ p ∈ f.dom, Φ p ∈ g.dom ∧
      ∀ q ∈ g.toMultifunction (Φ p), Ψ (pairStream p q) ∈ f.toMultifunction p) :
    WeihrauchReducible f g :=
  (weihrauchReducible_baire_iff hfX hfY hgX hgY).mpr
    ⟨_, _, hΦ, hΨ, fun p hp ↦ ⟨_, Part.mem_some _, (h p hp).1, fun q hq ↦
      ⟨_, Part.mem_some _, (h p hp).2 q hq⟩⟩⟩

/-- Maximum element of a list of natural numbers (returning `0` on `[]`). -/
def listMaxNat (l : List ℕ) : ℕ := l.foldr max 0

/-- Definitional equality for `listMaxNat`. -/
lemma listMaxNat_def (l : List ℕ) : listMaxNat l = l.foldr max 0 := by rfl

/-- Every element of `l` is at most `listMaxNat l`. -/
lemma listMaxNat_le {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ listMaxNat l := by
  induction l with | nil => simp at hx | cons a l ih =>
    simp only [listMaxNat, List.foldr_cons] at ih ⊢
    exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ le_max_left _ _)
      fun h ↦ (ih h).trans (le_max_right _ _)

/-- Taking the first `m` entries of `prefixWord p n` for `m ≤ n` gives `prefixWord p m`. -/
lemma take_prefixWord_of_le {α : Type*} (p : ℕ → α) {m n : ℕ} (hmn : m ≤ n) :
    (prefixWord p n).take m = prefixWord p m := by
  have hp := prefixWord_isPrefix_iff (p := p).mpr hmn
  rw [List.prefix_iff_eq_take] at hp; simpa using hp.symm

/-- Indexing `prefixWord p n` at `i < n` returns `some (p i)`. -/
lemma getElem?_prefixWord {α : Type*} (p : ℕ → α) {i n : ℕ} (hi : i < n) :
    (prefixWord p n)[i]? = some (p i) := by
  rw [List.getElem?_eq_getElem (by rw [length_prefixWord]; exact hi), getElem_prefixWord]

/-- If `l₁ <+: l₂` and `x ∈ l₂` while `x ∉ l₁`, then `l₁.length < l₂.length`. -/
lemma length_lt_of_prefix_of_mem_notMem {α : Type*} {l₁ l₂ : List α} (hpre : l₁ <+: l₂)
    {x : α} (hx₂ : x ∈ l₂) (hx₁ : x ∉ l₁) : l₁.length < l₂.length := by
  rcases hpre with ⟨t, rfl⟩
  cases t with | nil => exact absurd (by simpa using hx₂) hx₁ | cons _ _ => simp

/-- Filtering `List.range N` by a `Bool` predicate yields a strictly increasing list. -/
lemma pairwise_lt_filterMap_range (N : ℕ) (P : ℕ → Bool) :
    ((List.range N).filterMap fun m ↦ bif P m then some m else none).Pairwise (· < ·) := by
  rw [List.pairwise_filterMap]; refine List.pairwise_lt_range.imp fun {a b} hab {x} hx {y} hy ↦ ?_
  cases ha : P a <;> cases hb : P b <;>
    simp only [ha, hb, Bool.cond_true, Bool.cond_false, Option.some.injEq, reduceCtorEq] at hx hy
  subst hx hy; exact hab

/-- Range-filtered word machines whose bound is prefix-monotone and predicate stabilizes on prefix
inputs are prefix-monotone. -/
lemma isPrefixMonotone_filterMap_range {f : List ℕ → ℕ} {P : List ℕ → ℕ → Bool}
    (hf : ∀ ⦃u v : List ℕ⦄, u <+: v → f u ≤ f v)
    (hP : ∀ ⦃u v : List ℕ⦄, u <+: v → ∀ m < f u, P v m = P u m) :
    IsPrefixMonotone fun w ↦
      (List.range (f w)).filterMap fun m ↦ bif P w m then some m else none := by
  rw [isPrefixMonotone_iff]; intro u v huv
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hf huv)
  rw [hd, List.range_add, List.filterMap_append,
    List.filterMap_congr (g := fun m ↦ bif P v m then some m else none)
      fun m hm ↦ by rw [hP huv m (List.mem_range.mp hm)]]
  exact List.prefix_append _ _

/-- Membership characterization for `List.range N` filtered by a boolean predicate. -/
lemma mem_filterMap_range_iff {N : ℕ} {P : ℕ → Bool} {m : ℕ} :
    m ∈ (List.range N).filterMap (fun j ↦ bif P j then some j else none) ↔
      m < N ∧ P m = true := by
  simp only [List.mem_filterMap, List.mem_range]
  refine ⟨fun ⟨a, ha, h⟩ ↦ ?_, fun ⟨hm, hP⟩ ↦ ⟨m, hm, by simp [hP]⟩⟩
  cases hd : P a <;> simp only [hd, Bool.cond_true, Bool.cond_false, Option.some.injEq,
    reduceCtorEq] at h; subst h; exact ⟨ha, hd⟩

/-- Every stream output by a prefix-monotone word machine producing strictly increasing lists is
strictly monotone. -/
lemma strictMono_of_pairwise_evalWordMachine {φ : List ℕ → List ℕ}
    (hφ : IsPrefixMonotone φ) (hp : ∀ w, (φ w).Pairwise (· < ·))
    {r s : ℕ → ℕ} (hs : s ∈ evalWordMachine φ r) : StrictMono s := by
  have hc := hφ.mem_evalWordMachine_iff_exists_getElem?.mp hs
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  obtain ⟨n₁, hn₁⟩ := hc i; obtain ⟨n₂, hn₂⟩ := hc (i + 1)
  obtain ⟨l₁, r₁⟩ := List.getElem?_eq_some_iff.mp
    (hφ.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_left n₁ n₂)) hn₁)
  obtain ⟨l₂, r₂⟩ := List.getElem?_eq_some_iff.mp
    (hφ.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right n₁ n₂)) hn₂)
  exact r₁ ▸ r₂ ▸ List.pairwise_iff_getElem.mp (hp _) i (i + 1) l₁ l₂ (Nat.lt_succ_self i)

/-- Picks the first prefix stage `< w.length` at which a computable step function `f` yields `some`
at coordinate `n`. -/
def firstPrefixStage (f : List ℕ → ℕ → Option ℕ) (w : List ℕ) (n : ℕ) : Option ℕ :=
  ((List.range w.length).filterMap fun m ↦ f (w.take m) n).head?

/-- Definitional equality for `firstPrefixStage`. -/
lemma firstPrefixStage_def (f : List ℕ → ℕ → Option ℕ) (w : List ℕ) (n : ℕ) :
    firstPrefixStage f w n = ((List.range w.length).filterMap fun m ↦ f (w.take m) n).head? := by
  rfl

/-- Reduces a Baire-represented problem `f` to `Problem.idBaire` when a computable stage search
`step` uniquely and eventually stabilizes on the coordinates of a valid solution. -/
lemma weihrauchReducible_idBaire_of_firstPrefixStage {f : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hfX : f.ρX = Representation.idBaire) (hfY : f.ρY = Representation.idBaire)
    {step : List ℕ → ℕ → Option ℕ} (hstep : Computable₂ step)
    (h : ∀ p ∈ f.dom, ∃ q ∈ f.toMultifunction p, ∀ n,
      (∀ m b, step (prefixWord p m) n = some b → b = q n) ∧
        ∃ M, step (prefixWord p M) n = some (q n)) :
    WeihrauchReducible f Problem.idBaire := by
  have hcomp : Computable₂ (firstPrefixStage step) :=
    (computable_list_head?.comp (computable_list_filterMap
      (computable_list_range.comp (Computable.list_length.comp Computable.fst))
      (hstep.comp (computable_list_take.comp Computable.snd (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst)).to₂)).to₂
  have hcons : IsPrefixConsistent (firstPrefixStage step) :=
    isPrefixConsistent_iff.mpr fun u v huv n b hb ↦ by
      rcases huv with ⟨t, rfl⟩; dsimp only [firstPrefixStage] at hb ⊢
      rw [List.length_append, List.range_add, List.filterMap_append, List.filterMap_congr
        fun m hm ↦ by rw [List.take_append_of_le_length (List.mem_range.mp hm).le]]
      obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hb; rw [htl]; rfl
  refine weihrauchReducible_idBaire_iff_exists_isPartialRealizer.mpr
    ⟨evalWordMachine (wordMachineOfStep (firstPrefixStage step)),
      IsType2Computable.of_step hcomp hcons
        (fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff),
      Problem.isPartialRealizer_iff.mpr fun p x hxp hne ↦ ?_⟩
  obtain rfl : x = p := by simpa [hfX] using hxp
  obtain ⟨q, hq, huniq⟩ := h x hne
  refine ⟨q, hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun n ↦ ?_, q, by simp [hfY], hq⟩
  obtain ⟨M, hM⟩ := (huniq n).2
  have hmem : q n ∈ (List.range (prefixWord x (M + 1)).length).filterMap
      (fun m ↦ step ((prefixWord x (M + 1)).take m) n) :=
    List.mem_filterMap.mpr ⟨M, by simp, by simp [take_prefixWord_of_le x (Nat.le_succ M), hM]⟩
  refine ⟨M + 1, ?_⟩
  cases hh : firstPrefixStage step (prefixWord x (M + 1)) n with
  | none => exact absurd (List.head?_eq_none_iff.mp hh) (List.ne_nil_of_mem hmem)
  | some b =>
    obtain ⟨m₀, hm₀, hfb⟩ := List.mem_filterMap.mp (List.mem_of_head? hh)
    rw [take_prefixWord_of_le x (by simpa using (List.mem_range.mp hm₀).le)] at hfb
    rw [(huniq n).1 m₀ b hfb]

/-- Computable binary power $2^n$. -/
def powTwo : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * powTwo n

/-- Unfolding at `0` for `powTwo`. -/
@[simp, grind =] lemma powTwo_zero : powTwo 0 = 1 := by rfl

/-- Unfolding at `n + 1` for `powTwo`. -/
@[simp, grind =] lemma powTwo_succ (n : ℕ) : powTwo (n + 1) = 2 * powTwo n := by rfl

/-- `powTwo` is computable. -/
lemma computable_powTwo : Computable powTwo :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂).to_comp.of_eq
    fun n ↦ by induction n with | zero => rfl | succ _ ih => simp [powTwo, ih]

/-- `powTwo` is monotone. -/
lemma monotone_powTwo : Monotone powTwo := fun _ b hab ↦ by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl | succ _ _ ih => rw [powTwo]; omega

/-- Strict bound `n < powTwo (n + 1)`. -/
lemma lt_powTwo_succ (n : ℕ) : n < powTwo (n + 1) := by
  induction n with | zero => simp [powTwo] | succ n ih => rw [powTwo]; omega

/-- Code bound `binaryWordEquiv.symm w < powTwo (w.length + 1)` for finite binary words. -/
lemma binaryWordEquiv_symm_lt_powTwo (w : List Bool) :
    binaryWordEquiv.symm w < powTwo (w.length + 1) := by
  suffices binaryWordEquiv.symm w + 2 ≤ powTwo (w.length + 1) by omega
  induction w with | nil => simp [powTwo] | cons b u ih =>
    have hpow : powTwo (u.length + 1 + 1) = 2 * powTwo (u.length + 1) := rfl
    cases b <;> simp only [binaryWordEquiv_symm_cons, List.length_cons,
      Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Length lower bound `w.length ≤ binaryWordEquiv.symm w`. -/
lemma length_le_binaryWordEquiv_symm (w : List Bool) :
    w.length ≤ binaryWordEquiv.symm w := by
  induction w with
  | nil => simp
  | cons b u ih => cases b <;> simp [binaryWordEquiv_symm_cons] <;> omega

/-- Prefix monotonicity `u <+: v → binaryWordEquiv.symm u ≤ binaryWordEquiv.symm v`. -/
lemma binaryWordEquiv_symm_mono_prefix {u v : List Bool} (huv : u <+: v) :
    binaryWordEquiv.symm u ≤ binaryWordEquiv.symm v := by
  induction u generalizing v with
  | nil => simp
  | cons b u' ih =>
    cases v with
    | nil => simp at huv
    | cons bv v' =>
      obtain ⟨rfl, hu'⟩ := List.cons_prefix_cons.mp huv
      have ih' := ih hu'
      cases b <;> simp [binaryWordEquiv_symm_cons] <;> omega

/-- When `l.filter P` is nonempty, `(l.filter P).head?.getD d` lies in `l` and satisfies `P`. -/
lemma mem_head?_getD_of_filter_ne_nil {α : Type*} {l : List α} {P : α → Bool}
    (d : α) (hne : l.filter P ≠ []) :
    (l.filter P).head?.getD d ∈ l ∧ P ((l.filter P).head?.getD d) := by
  rcases h : l.filter P with _ | ⟨x, _⟩
  · exact absurd h hne
  · simpa using List.mem_filter.mp (h ▸ List.mem_cons_self)

end Type2Realizers

end Papers.arxiv_2402_13163
