module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Improved FPT Approximation for Non-metric TSP", arXiv:2407.08392,
   https://arxiv.org/abs/2407.08392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08392.TourDecomp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rooted Minimum Spanning Forest and `O(|V|²)` Prim Algorithm (`arXiv:2407.08392`)

Formalizes rooted spanning forests, an `O(|V|²)` time-tracked Prim algorithm computing a
minimum-cost spanning forest rooted at a given subset `V' ⊆ V` (Lemma 1 in [zhou],
`main.tex:224-226`), together with the two key upper bounds on the bad cycle `C` and the
`t^{opt}`-MSF `F` (Lemma 3 / `\label{lemma_a}`, `main.tex:248-261`, and Lemma 5,
`main.tex:265-270`).

## Main definitions

* `Papers.arxiv_2407_08392.IsRootedSpanningForest`: spanning forest of `G[V_sub]` rooted at
  `R ⊆ V_sub` (`|F| + |R| = |V_sub|` and every vertex of `V_sub` is connected to `R`).
* `Papers.arxiv_2407_08392.IsMinRootedSpanningForest`: minimum-cost rooted spanning forest.
* `Papers.arxiv_2407_08392.primRootedMSF`: `O(|V_sub|²)` time-tracked Prim's algorithm
  starting from root set `R`.

## Main results

* `IsRootedSpanningForest.not_eqvGen_of_ne_roots`: distinct roots lie in distinct components;
  in particular, no edge of `F` connects two roots.
* `primRootedMSF_isMinRootedSpanningForest`, `primRootedMSF_time_le`: Lemma 1 in [zhou] —
  a minimum spanning forest rooted at `V'` is computed in `O(|V|²)` time.
* `cost_closing_edge_le_goodPathCost` (`lemma_a`): Lemma 3 in [zhou] —
  `c(b_e(q_i^{opt}), b_s(q_{i+1}^{opt})) ≤ c(p_i^{opt})`.
* `edgeListCost_badCycleEdges_le_opt`: `c(C) ≤ c(OPT)`.
* `cost_rootedMSF_le_opt`: Lemma 5 in [zhou] — `c(F) ≤ c(OPT)`.
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Euler

/-! ### Rooted spanning forests and component counting -/

/-- An undirected edge list `F` is a **spanning forest of `G[V_sub]` rooted at `R`** if every edge
connects two distinct vertices of `V_sub`, `|F| + |R| = |V_sub|`, and every vertex of `V_sub` is
connected by edges of `F` to some root in `R`. -/
structure IsRootedSpanningForest {n : ℕ} (V_sub R : Finset (Fin n))
    (F : List (Fin n × Fin n)) : Prop where
  /-- Every edge has distinct endpoints in `V_sub`. -/
  edges_in : ∀ e ∈ F, e.1 ∈ V_sub ∧ e.2 ∈ V_sub ∧ e.1 ≠ e.2
  /-- Exact forest edge count `|F| + |R| = |V_sub|`. -/
  length_add_card : F.length + R.card = V_sub.card
  /-- Every vertex in `V_sub` reaches a root in `R`. -/
  reaches_root : ∀ v ∈ V_sub, ∃ r ∈ R, Relation.EqvGen (fun a b => (a, b) ∈ F) v r

/-- `F` is a minimum-cost spanning forest of `G[V_sub]` rooted at `R`. -/
@[expose] def IsMinRootedSpanningForest {n : ℕ} (c : Fin n → Fin n → ℝ)
    (V_sub R : Finset (Fin n)) (F : List (Fin n × Fin n)) : Prop :=
  IsRootedSpanningForest V_sub R F ∧
    ∀ F' : List (Fin n × Fin n), IsRootedSpanningForest V_sub R F' →
      edgeListCost c F ≤ edgeListCost c F'

private theorem eqvGen_cons_cases {α : Type*} {e : α × α} {F : List (α × α)} {a b : α}
    (h : Relation.EqvGen (fun x y => (x, y) ∈ e :: F) a b) :
    Relation.EqvGen (fun x y => (x, y) ∈ F) a b ∨
    (Relation.EqvGen (fun x y => (x, y) ∈ F) a e.1 ∧
      Relation.EqvGen (fun x y => (x, y) ∈ F) e.2 b) ∨
    (Relation.EqvGen (fun x y => (x, y) ∈ F) a e.2 ∧
      Relation.EqvGen (fun x y => (x, y) ∈ F) e.1 b) := by
  induction h with
  | rel x y hxy =>
    rcases List.mem_cons.mp hxy with heq | hmem
    · have hx : x = e.1 := congrArg Prod.fst heq
      have hy : y = e.2 := congrArg Prod.snd heq
      exact Or.inr (Or.inl ⟨hx ▸ .refl _, hy ▸ .refl _⟩)
    · exact Or.inl (.rel _ _ hmem)
  | refl x => exact Or.inl (.refl x)
  | symm _ _ _ ih =>
    rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (.symm _ _ h1)
    · exact Or.inr (Or.inr ⟨.symm _ _ h2, .symm _ _ h1⟩)
    · exact Or.inr (Or.inl ⟨.symm _ _ h2, .symm _ _ h1⟩)
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
    rcases ih₂ with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact Or.inl (.trans _ _ _ h1 h2)
    · exact Or.inr (Or.inl ⟨.trans _ _ _ h1 h2a, h2b⟩)
    · exact Or.inr (Or.inr ⟨.trans _ _ _ h1 h2a, h2b⟩)
    · exact Or.inr (Or.inl ⟨h1a, .trans _ _ _ h1b h2⟩)
    · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
    · exact Or.inl (.trans _ _ _ h1a h2b)
    · exact Or.inr (Or.inr ⟨h1a, .trans _ _ _ h1b h2⟩)
    · exact Or.inl (.trans _ _ _ h1a h2b)
    · exact Or.inr (Or.inr ⟨h1a, h2b⟩)

/-- The equivalence class (connected component) of `v` in `V_sub` under edge list `F`. -/
private noncomputable def compOf {n : ℕ} (V_sub : Finset (Fin n)) (F : List (Fin n × Fin n))
    (v : Fin n) : Finset (Fin n) := by
  classical
  exact V_sub.filter fun w => Relation.EqvGen (fun a b => (a, b) ∈ F) v w

/-- The finset of connected components of `V_sub` under edge list `F`. -/
private noncomputable def compsOf {n : ℕ} (V_sub : Finset (Fin n)) (F : List (Fin n × Fin n)) :
    Finset (Finset (Fin n)) :=
  V_sub.image (compOf V_sub F)

private theorem compOf_eq_iff {n : ℕ} {V_sub : Finset (Fin n)} {F : List (Fin n × Fin n)}
    {u v : Fin n} (hv : v ∈ V_sub) :
    compOf V_sub F u = compOf V_sub F v ↔ Relation.EqvGen (fun a b => (a, b) ∈ F) u v := by
  classical
  constructor
  · intro h
    have hmem : v ∈ compOf V_sub F v := by simp [compOf, hv, Relation.EqvGen.refl]
    rw [← h] at hmem
    exact (Finset.mem_filter.mp hmem).2
  · intro huv
    ext w
    simp only [compOf, Finset.mem_filter]
    exact ⟨fun ⟨hw, huw⟩ => ⟨hw, .trans _ _ _ (.symm _ _ huv) huw⟩,
      fun ⟨hw, hvw⟩ => ⟨hw, .trans _ _ _ huv hvw⟩⟩

private theorem card_compsOf_nil {n : ℕ} (V_sub : Finset (Fin n)) :
    (compsOf V_sub []).card = V_sub.card := by
  classical
  unfold compsOf
  rw [Finset.card_image_of_injOn]
  intro u hu v hv h
  have heqv := (compOf_eq_iff hv).mp h
  clear hu hv h
  induction heqv with
  | rel _ _ hrel => simp at hrel
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Adding one edge `e` reduces the number of connected components by at most `1`. -/
private theorem card_compsOf_cons_ge {n : ℕ} (V_sub : Finset (Fin n))
    (e : Fin n × Fin n) (F : List (Fin n × Fin n)) (he2 : e.2 ∈ V_sub) :
    (compsOf V_sub F).card ≤ (compsOf V_sub (e :: F)).card + 1 := by
  classical
  have hmono : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ F) a b →
      Relation.EqvGen (fun x y => (x, y) ∈ e :: F) a b :=
    fun a b h => Relation.EqvGen.mono (fun _ _ hx => List.mem_cons_of_mem e hx) a b h
  set c2 := compOf V_sub F e.2
  have hcard_er : (compsOf V_sub F).card ≤ ((compsOf V_sub F).erase c2).card + 1 := by
    have h1 : ((compsOf V_sub F).erase c2).card + 1 = (compsOf V_sub F).card :=
      Finset.card_erase_add_one (s := compsOf V_sub F) (Finset.mem_image_of_mem _ he2)
    omega
  have hmap : ((compsOf V_sub F).erase c2).card ≤ (compsOf V_sub (e :: F)).card := by
    refine Finset.card_le_card_of_injOn
      (fun C => if h : C.Nonempty then compOf V_sub (e :: F) h.choose else ∅) ?_ ?_
    · intro C hC
      have hCmem : C ∈ compsOf V_sub F := Finset.mem_of_mem_erase hC
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hCmem
      have hne : (compOf V_sub F u).Nonempty := ⟨u, by simp [compOf, hu, Relation.EqvGen.refl]⟩
      simp only [hne, ↓reduceDIte]
      have hch : hne.choose ∈ V_sub := (Finset.mem_filter.mp hne.choose_spec).1
      exact Finset.mem_image_of_mem _ hch
    · intro C₁ hC₁ C₂ hC₂ heq
      have h1m := Finset.mem_of_mem_erase hC₁
      have h2m := Finset.mem_of_mem_erase hC₂
      have h1ne := Finset.ne_of_mem_erase hC₁
      have h2ne := Finset.ne_of_mem_erase hC₂
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp h1m
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp h2m
      have hne₁ : (compOf V_sub F u₁).Nonempty := ⟨u₁, by simp [compOf, hu₁, Relation.EqvGen.refl]⟩
      have hne₂ : (compOf V_sub F u₂).Nonempty := ⟨u₂, by simp [compOf, hu₂, Relation.EqvGen.refl]⟩
      simp only [hne₁, hne₂, ↓reduceDIte] at heq
      have hch₁ := Finset.mem_filter.mp hne₁.choose_spec
      have hch₂ := Finset.mem_filter.mp hne₂.choose_spec
      have heqv_big := (compOf_eq_iff hch₂.1).mp heq
      have heqv_u12 : Relation.EqvGen (fun x y => (x, y) ∈ e :: F) u₁ u₂ :=
        .trans _ _ _ (hmono _ _ hch₁.2) (.trans _ _ _ heqv_big (hmono _ _ (.symm _ _ hch₂.2)))
      rcases eqvGen_cons_cases heqv_u12 with h12 | ⟨_, he22⟩ | ⟨h1e2, _⟩
      · exact (compOf_eq_iff hu₂).mpr h12
      · exfalso; exact h2ne ((compOf_eq_iff he2).mpr (.symm _ _ he22))
      · exfalso; exact h1ne ((compOf_eq_iff he2).mpr h1e2)
  omega

private theorem card_compsOf_add_length_ge {n : ℕ} (V_sub : Finset (Fin n))
    (F : List (Fin n × Fin n)) (hF : ∀ e ∈ F, e.1 ∈ V_sub ∧ e.2 ∈ V_sub) :
    V_sub.card ≤ (compsOf V_sub F).card + F.length := by
  induction F with
  | nil => simp [card_compsOf_nil]
  | cons e F ih =>
    have he := hF e List.mem_cons_self
    have hih := ih fun f hf => hF f (List.mem_cons_of_mem e hf)
    have hstep := card_compsOf_cons_ge V_sub e F he.2
    simp only [List.length_cons]
    omega

/-- In a rooted spanning forest `F`, distinct roots lie in distinct connected components. -/
theorem IsRootedSpanningForest.not_eqvGen_of_ne_roots {n : ℕ} {V_sub R : Finset (Fin n)}
    {F : List (Fin n × Fin n)} (hF : IsRootedSpanningForest V_sub R F) (hRV : R ⊆ V_sub)
    {r₁ r₂ : Fin n} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (hne : r₁ ≠ r₂) :
    ¬ Relation.EqvGen (fun a b => (a, b) ∈ F) r₁ r₂ := by
  classical
  have hge := card_compsOf_add_length_ge V_sub F
    fun e he => ⟨(hF.edges_in e he).1, (hF.edges_in e he).2.1⟩
  have hlen := hF.length_add_card
  have hsub : compsOf V_sub F ⊆ R.image (compOf V_sub F) := by
    intro C hC
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨r, hr, hvr⟩ := hF.reaches_root v hv
    exact Finset.mem_image.mpr ⟨r, hr, ((compOf_eq_iff (hRV hr)).mpr hvr).symm⟩
  have hle : (compsOf V_sub F).card ≤ (R.image (compOf V_sub F)).card := Finset.card_le_card hsub
  have himg_le : (R.image (compOf V_sub F)).card ≤ R.card := Finset.card_image_le
  have hcard_eq : (R.image (compOf V_sub F)).card = R.card := by omega
  have hinj : Set.InjOn (compOf V_sub F) R := Finset.injOn_of_card_image_eq hcard_eq
  intro heqv
  exact hne (hinj hr₁ hr₂ ((compOf_eq_iff (hRV hr₂)).mpr heqv))

/-- No edge of a rooted spanning forest connects two roots. -/
theorem IsRootedSpanningForest.not_both_roots {n : ℕ} {V_sub R : Finset (Fin n)}
    {F : List (Fin n × Fin n)} (hF : IsRootedSpanningForest V_sub R F) (hRV : R ⊆ V_sub)
    {e : Fin n × Fin n} (he : e ∈ F) : ¬(e.1 ∈ R ∧ e.2 ∈ R) := by
  rintro ⟨h1, h2⟩
  exact hF.not_eqvGen_of_ne_roots hRV h1 h2 (hF.edges_in e he).2.2 (.rel _ _ he)

/-- Existence of a duplicate-free walk between two `EqvGen`-related vertices. -/
private theorem exists_nodup_walk_of_eqvGen {α : Type*}
    {F : List (α × α)} {u v : α} (h : Relation.EqvGen (fun a b => (a, b) ∈ F) u v) :
    ∃ p : List α, p.head? = some u ∧ p.getLast? = some v ∧ p.Nodup ∧
      ∀ e ∈ p.consecutivePairs, (e.1, e.2) ∈ F ∨ (e.2, e.1) ∈ F := by
  classical
  have hwalk : ∃ p : List α, p.head? = some u ∧ p.getLast? = some v ∧
      ∀ e ∈ p.consecutivePairs, (e.1, e.2) ∈ F ∨ (e.2, e.1) ∈ F := by
    induction h with
    | rel a b hab => exact ⟨[a, b], rfl, rfl, by simp [hab]⟩
    | refl a => exact ⟨[a], rfl, rfl, by simp⟩
    | symm _ _ _ ih =>
      obtain ⟨p, hp1, hp2, hpe⟩ := ih
      refine ⟨p.reverse, by simpa [List.head?_reverse] using hp2,
        by simpa [List.getLast?_reverse] using hp1, ?_⟩
      intro e he
      have hrev : ∀ l : List α, ∀ x ∈ l.reverse.consecutivePairs,
          (x.2, x.1) ∈ l.consecutivePairs := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih' =>
          cases xs with
          | nil => simp
          | cons y ys =>
            intro z hz
            have hcons : (x :: y :: ys).reverse = (y :: ys).reverse ++ [x] := by simp
            rw [hcons] at hz
            have hne : (y :: ys).reverse ≠ [] := by simp
            have hsplit : ((y :: ys).reverse ++ [x]).consecutivePairs =
                (y :: ys).reverse.consecutivePairs ++ [((y :: ys).reverse.getLast hne, x)] := by
              clear ih' hcons hz
              generalize (y :: ys).reverse = w at hne ⊢
              induction w with
              | nil => contradiction
              | cons a w ihw =>
                cases w with
                | nil => simp
                | cons b w =>
                  rw [List.cons_append, List.cons_append, List.consecutivePairs_cons_cons,
                    List.consecutivePairs_cons_cons, List.getLast_cons_cons, List.cons_append]
                  congr 1; exact ihw (List.cons_ne_nil b w)
            rw [hsplit, List.mem_append, List.mem_singleton] at hz
            rcases hz with hz | rfl
            · exact List.mem_cons_of_mem _ (ih' z hz)
            · have hlast : (y :: ys).reverse.getLast hne = y := by
                have h1 : (y :: ys).reverse.getLast? = some y := by simp
                exact Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans h1)
              rw [hlast]
              exact List.mem_cons_self
      exact (hpe _ (hrev p e he)).symm
    | trans _ b c _ _ ih₁ ih₂ =>
      obtain ⟨p₁, hp1h, hp1l, hp1e⟩ := ih₁
      obtain ⟨p₂, hp2h, hp2l, hp2e⟩ := ih₂
      obtain ⟨q₂, rfl⟩ := List.head?_eq_some_iff.mp hp2h
      refine ⟨p₁ ++ q₂, ?_, ?_, ?_⟩
      · cases p₁ with
        | nil => simp at hp1h
        | cons x xs => simpa using hp1h
      · cases q₂ with
        | nil =>
          simp only [List.append_nil]
          have hbc : b = c := Option.some.inj (by simpa using hp2l)
          exact hbc ▸ hp1l
        | cons y ys =>
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y ys)]
          simpa using hp2l
      · intro e he
        obtain ⟨q₁, rfl⟩ := List.getLast?_eq_some_iff.mp hp1l
        have hcat : (q₁ ++ [b]) ++ q₂ = q₁ ++ b :: q₂ := by simp
        rw [hcat, consecutivePairs_append_cons, List.mem_append] at he
        rcases he with h1 | h2
        · exact hp1e e h1
        · exact hp2e e h2
  obtain ⟨p, hp1, hp2, hpe⟩ := hwalk
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    by_cases hnd : p.Nodup
    · exact ⟨p, hp1, hp2, hnd, hpe⟩
    · have hdup : ∃ A B C x, p = A ++ x :: B ++ x :: C := by
        clear hp1 hp2 hpe ih hlen
        induction p with
        | nil => exact absurd List.nodup_nil hnd
        | cons a l ih' =>
          rw [List.nodup_cons] at hnd
          by_cases ha : a ∈ l
          · obtain ⟨B, C, rfl⟩ := List.append_of_mem ha
            exact ⟨[], B, C, a, by simp⟩
          · have hnd' : ¬ l.Nodup := fun hl => hnd ⟨ha, hl⟩
            obtain ⟨A, B, C, x, rfl⟩ := ih' hnd'
            exact ⟨a :: A, B, C, x, by simp⟩
      obtain ⟨A, B, C, x, rfl⟩ := hdup
      set p' := A ++ x :: C
      have hlt : p'.length < m := by
        simp only [p', List.length_append, List.length_cons] at hlen ⊢
        omega
      have hp'1 : p'.head? = some u := by
        cases A with
        | nil => simpa [p'] using hp1
        | cons a A' => simpa [p'] using hp1
      have hp'2 : p'.getLast? = some v := by
        cases C with
        | nil =>
          have h1 : (A ++ x :: B ++ [x]).getLast? = some x := by
            rw [show A ++ x :: B ++ [x] = (A ++ x :: B) ++ [x] by simp,
              List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            simp
          have hxv : x = v := Option.some.inj (h1.symm.trans hp2)
          rw [show p' = A ++ [x] from rfl,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          simp [hxv]
        | cons c C' =>
          rw [show p' = (A ++ [x]) ++ (c :: C') by simp [p'],
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c C')]
          rw [show A ++ x :: B ++ x :: c :: C' = (A ++ x :: B ++ [x]) ++ (c :: C') by simp,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c C')] at hp2
          exact hp2
      have hp'e : ∀ e ∈ p'.consecutivePairs, (e.1, e.2) ∈ F ∨ (e.2, e.1) ∈ F := by
        intro e he
        rw [show p' = A ++ x :: C from rfl, consecutivePairs_append_cons, List.mem_append] at he
        apply hpe
        rcases he with h1 | h2
        · rw [show A ++ x :: B ++ x :: C = A ++ x :: (B ++ x :: C) by simp,
            consecutivePairs_append_cons, List.mem_append]
          exact Or.inl h1
        · rw [consecutivePairs_append_cons (A ++ x :: B) x C, List.mem_append]
          exact Or.inr h2
      exact ih p'.length hlt p' hp'1 hp'2 hp'e rfl

/-- Exchange lemma for rooted spanning forests (cut property for Prim's algorithm). -/
private theorem exchange_rootedSpanningForest {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u)
    {V_sub R S : Finset (Fin n)} (hRS : R ⊆ S) (hSV : S ⊆ V_sub)
    {picked Fstar : List (Fin n × Fin n)}
    (hFstar : IsRootedSpanningForest V_sub R Fstar)
    (hpicked_sub : ∀ e ∈ picked, e ∈ Fstar)
    (hpicked_S : ∀ e ∈ picked, e.1 ∈ S ∧ e.2 ∈ S)
    (hS_reaches : ∀ u ∈ S, ∃ r ∈ R, Relation.EqvGen (fun a b => (a, b) ∈ picked) u r)
    {u0 v0 : Fin n} (hu0 : u0 ∈ S) (hv0 : v0 ∈ V_sub) (hv0_notS : v0 ∉ S)
    (hmin_cut : ∀ a ∈ S, ∀ b ∈ V_sub, b ∉ S → c u0 v0 ≤ c a b) :
    ∃ Fnew : List (Fin n × Fin n),
      IsRootedSpanningForest V_sub R Fnew ∧
      (∀ e ∈ picked, e ∈ Fnew) ∧
      (u0, v0) ∈ Fnew ∧
      edgeListCost c Fnew ≤ edgeListCost c Fstar := by
  classical
  obtain ⟨r0, hr0, hvr0⟩ := hFstar.reaches_root v0 hv0
  obtain ⟨p, hp1, hp2, hpnd, hpe⟩ := exists_nodup_walk_of_eqvGen hvr0
  have hex_S : ∃ x ∈ p, x ∈ S := ⟨r0, List.mem_of_mem_getLast? hp2, hRS hr0⟩
  have hfirst : ∃ (A B : List (Fin n)) (a b : Fin n),
      p = A ++ a :: b :: B ∧ (∀ z ∈ A ++ [a], z ∉ S) ∧ b ∈ S := by
    have hhead_notS : ∀ z, p.head? = some z → z ∉ S := by
      intro z hz; have : z = v0 := Option.some.inj (hz.symm.trans hp1); exact this ▸ hv0_notS
    clear hp1 hp2 hpnd hpe hvr0 hr0 r0
    induction p with
    | nil => obtain ⟨x, hx, _⟩ := hex_S; simp at hx
    | cons x xs ih =>
      have hx_notS : x ∉ S := hhead_notS x rfl
      cases xs with
      | nil =>
        obtain ⟨y, hy, hyS⟩ := hex_S
        rw [List.mem_singleton.mp hy] at hyS
        exact absurd hyS hx_notS
      | cons y ys =>
        by_cases hyS : y ∈ S
        · exact ⟨[], ys, x, y, rfl, by simp [hx_notS], hyS⟩
        · have hex' : ∃ z ∈ y :: ys, z ∈ S := by
            obtain ⟨z, hz, hzS⟩ := hex_S
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact absurd hzS hx_notS
            · exact ⟨z, hz', hzS⟩
          obtain ⟨A, B, a, b, hEq, hnotS, hbS⟩ := ih hex' (fun z hz => by
            have : y = z := Option.some.inj (by simpa using hz)
            exact this ▸ hyS)
          refine ⟨x :: A, B, a, b, by simp [hEq], ?_, hbS⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hx_notS
          · exact hnotS z hz'
  obtain ⟨A, B, a, b, hp_eq, hA_notS, hbS⟩ := hfirst
  have hab_pair : (a, b) ∈ p.consecutivePairs := by
    rw [hp_eq, consecutivePairs_append_cons, List.mem_append, List.consecutivePairs_cons_cons]
    exact Or.inr List.mem_cons_self
  have ha_notS : a ∉ S := hA_notS a (by simp)
  obtain ⟨e', he'_mem, he'_ends⟩ :
      ∃ e' ∈ Fstar, (e' = (a, b) ∨ e' = (b, a)) := by
    rcases hpe (a, b) hab_pair with h1 | h2
    · exact ⟨(a, b), h1, Or.inl rfl⟩
    · exact ⟨(b, a), h2, Or.inr rfl⟩
  have he'_not_picked : e' ∉ picked := by
    intro hmem
    have hS := hpicked_S e' hmem
    rcases he'_ends with rfl | rfl
    · exact ha_notS hS.1
    · exact ha_notS hS.2
  have ha_inV : a ∈ V_sub := by
    have hin := hFstar.edges_in e' he'_mem
    rcases he'_ends with rfl | rfl
    · exact hin.1
    · exact hin.2.1
  set Fer := Fstar.erase e'
  set Fnew := (u0, v0) :: Fer
  have hFer_sub : ∀ f ∈ Fer, f ∈ Fstar := fun f hf => List.mem_of_mem_erase hf
  have hpicked_Fer : ∀ f ∈ picked, f ∈ Fer := fun f hf =>
    (List.mem_erase_of_ne (fun h : f = e' => he'_not_picked (h ▸ hf))).mpr (hpicked_sub f hf)
  have hprefix_conn : Relation.EqvGen (fun x y => (x, y) ∈ Fer) v0 a := by
    have hhd : (A ++ [a]).head? = some v0 := by
      rw [hp_eq] at hp1
      cases A with
      | nil => simpa using hp1
      | cons x xs => simpa using hp1
    obtain ⟨q, hq⟩ := List.head?_eq_some_iff.mp hhd
    have hstep : ∀ e ∈ (A ++ [a]).consecutivePairs,
        Relation.EqvGen (fun x y => (x, y) ∈ Fer) e.1 e.2 := by
      intro e he
      have he_p : e ∈ p.consecutivePairs := by
        rw [hp_eq, consecutivePairs_append_cons, List.mem_append]
        exact Or.inl he
      have he_ends := mem_of_mem_consecutivePairs he
      have hne_e' : (e.1, e.2) ≠ e' ∧ (e.2, e.1) ≠ e' := by
        constructor <;> intro h <;> rcases he'_ends with rfl | rfl
        · have : e.2 = b := congrArg Prod.snd h; exact hA_notS e.2 he_ends.2 (this ▸ hbS)
        · have : e.1 = b := congrArg Prod.fst h; exact hA_notS e.1 he_ends.1 (this ▸ hbS)
        · have : e.1 = b := congrArg Prod.snd h; exact hA_notS e.1 he_ends.1 (this ▸ hbS)
        · have : e.2 = b := congrArg Prod.fst h; exact hA_notS e.2 he_ends.2 (this ▸ hbS)
      rcases hpe e he_p with h1 | h2
      · exact .rel _ _ ((List.mem_erase_of_ne hne_e'.1).mpr h1)
      · exact .symm _ _ (.rel _ _ ((List.mem_erase_of_ne hne_e'.2).mpr h2))
    rw [hq] at hstep
    exact eqvGen_of_mem_cons hstep a (by rw [← hq]; simp)
  have hsuffix_conn : Relation.EqvGen (fun x y => (x, y) ∈ Fer) b r0 := by
    have hstep : ∀ e ∈ (b :: B).consecutivePairs,
        Relation.EqvGen (fun x y => (x, y) ∈ Fer) e.1 e.2 := by
      intro e he
      have he_p : e ∈ p.consecutivePairs := by
        rw [hp_eq, consecutivePairs_append_cons, List.mem_append, List.consecutivePairs_cons_cons]
        exact Or.inr (List.mem_cons_of_mem _ he)
      have he_ends := mem_of_mem_consecutivePairs he
      have ha_not_bB : a ∉ b :: B := by
        rw [hp_eq, List.nodup_append] at hpnd
        have hnd2 := hpnd.2.1
        rw [List.nodup_cons] at hnd2
        exact hnd2.1
      have hne_e' : (e.1, e.2) ≠ e' ∧ (e.2, e.1) ≠ e' := by
        constructor <;> intro h <;> rcases he'_ends with rfl | rfl
        · have h1 : e.1 = a := congrArg Prod.fst h; exact ha_not_bB (h1 ▸ he_ends.1)
        · have h2 : e.2 = a := congrArg Prod.snd h; exact ha_not_bB (h2 ▸ he_ends.2)
        · have h1 : e.2 = a := congrArg Prod.fst h; exact ha_not_bB (h1 ▸ he_ends.2)
        · have h2 : e.1 = a := congrArg Prod.snd h; exact ha_not_bB (h2 ▸ he_ends.1)
      rcases hpe e he_p with h1 | h2
      · exact .rel _ _ ((List.mem_erase_of_ne hne_e'.1).mpr h1)
      · exact .symm _ _ (.rel _ _ ((List.mem_erase_of_ne hne_e'.2).mpr h2))
    have hr0_mem : r0 ∈ b :: B := by
      have hlast : (b :: B).getLast? = some r0 := by
        rw [hp_eq, show A ++ a :: b :: B = (A ++ [a]) ++ (b :: B) by simp,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b B)] at hp2
        exact hp2
      exact List.mem_of_mem_getLast? hlast
    exact eqvGen_of_mem_cons hstep r0 hr0_mem
  have hFer_to_Fnew : ∀ x y, Relation.EqvGen (fun s t => (s, t) ∈ Fer) x y →
      Relation.EqvGen (fun s t => (s, t) ∈ Fnew) x y :=
    fun x y h => Relation.EqvGen.mono (fun _ _ hf => List.mem_cons_of_mem _ hf) x y h
  obtain ⟨ru0, hru0, hu0_picked⟩ := hS_reaches u0 hu0
  have hu0_Fnew : Relation.EqvGen (fun x y => (x, y) ∈ Fnew) u0 ru0 :=
    hFer_to_Fnew u0 ru0 (Relation.EqvGen.mono (fun _ _ hf => hpicked_Fer _ hf) u0 ru0 hu0_picked)
  have ha_Fnew : Relation.EqvGen (fun x y => (x, y) ∈ Fnew) a ru0 :=
    .trans a v0 ru0 (hFer_to_Fnew a v0 (.symm _ _ hprefix_conn))
      (.trans v0 u0 ru0 (.symm _ _ (.rel _ _ List.mem_cons_self)) hu0_Fnew)
  have hb_Fnew : Relation.EqvGen (fun x y => (x, y) ∈ Fnew) b r0 :=
    hFer_to_Fnew b r0 hsuffix_conn
  have hFnew_reaches : ∀ w ∈ V_sub, ∃ r ∈ R, Relation.EqvGen (fun x y => (x, y) ∈ Fnew) w r := by
    intro w hw
    obtain ⟨rw_, hrw, hwr⟩ := hFstar.reaches_root w hw
    have hperm : Fstar.Perm (e' :: Fer) := List.perm_cons_erase he'_mem
    have hwr' : Relation.EqvGen (fun x y => (x, y) ∈ e' :: Fer) w rw_ :=
      Relation.EqvGen.mono (fun _ _ h => hperm.subset h) _ _ hwr
    rcases eqvGen_cons_cases hwr' with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨rw_, hrw, hFer_to_Fnew w rw_ h1⟩
    · rcases he'_ends with rfl | rfl
      · exact ⟨ru0, hru0, .trans w a ru0 (hFer_to_Fnew w a h1) ha_Fnew⟩
      · exact ⟨r0, hr0, .trans w b r0 (hFer_to_Fnew w b h1) hb_Fnew⟩
    · rcases he'_ends with rfl | rfl
      · exact ⟨r0, hr0, .trans w b r0 (hFer_to_Fnew w b h1) hb_Fnew⟩
      · exact ⟨ru0, hru0, .trans w a ru0 (hFer_to_Fnew w a h1) ha_Fnew⟩
  refine ⟨Fnew, ⟨?_, ?_, hFnew_reaches⟩, fun e he => List.mem_cons_of_mem _ (hpicked_Fer e he),
    List.mem_cons_self, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨hSV hu0, hv0, fun heq => by dsimp at heq; exact hv0_notS (heq ▸ hu0)⟩
    · exact hFstar.edges_in e (hFer_sub e he')
  · have hlen : Fer.length + 1 = Fstar.length := List.length_erase_add_one he'_mem
    have hlen2 := hFstar.length_add_card
    simp only [Fnew, List.length_cons]
    omega
  · have hperm : Fstar.Perm (e' :: Fer) := List.perm_cons_erase he'_mem
    have hcost_star : edgeListCost c Fstar = c e'.1 e'.2 + edgeListCost c Fer := by
      have h1 := edgeListCost_eq_of_perm_undirected hsymm (hperm.map undirected)
      simpa [edgeListCost_cons] using h1
    rw [edgeListCost_cons, hcost_star]
    have hle : c u0 v0 ≤ c e'.1 e'.2 := by
      rcases he'_ends with rfl | rfl
      · rw [hsymm a b]; exact hmin_cut b hbS a ha_inV ha_notS
      · exact hmin_cut b hbS a ha_inV ha_notS
    linarith

/-! ### Prim's `O(|V|²)` algorithm for rooted MSF (Lemma 1 in [zhou]) -/

/-- State of Prim's algorithm for a rooted minimum spanning forest. -/
private structure PrimState (n : ℕ) where
  /-- Vertices already attached to the forest (`S`). -/
  inS : Fin n → Bool
  /-- Closest vertex in `S` to each unattached vertex `v ∉ S`. -/
  parent : Fin n → Fin n
  /-- Distance `c (parent v) v` to the closest vertex in `S`. -/
  dist : Fin n → ℝ
  /-- Edges selected so far. -/
  edges : List (Fin n × Fin n)

/-- Scan a nonempty list of vertices `L` to find one minimizing `f`, charging `L.length` ticks. -/
private noncomputable def argminList {α : Type*} (f : α → ℝ) :
    (L : List α) → Option α → TimeM ℕ (Option α)
  | [], cur => pure cur
  | x :: xs, none => do
    TimeM.tick 1
    argminList f xs (some x)
  | x :: xs, some y => do
    TimeM.tick 1
    if f x < f y then argminList f xs (some x) else argminList f xs (some y)

private theorem argminList_time {α : Type*} (f : α → ℝ) (L : List α) (cur : Option α) :
    (argminList f L cur).time = L.length := by
  induction L generalizing cur with
  | nil => simp [argminList]
  | cons x xs ih =>
    cases cur with
    | none => simp [argminList, ih]; omega
    | some y =>
      simp only [argminList, TimeM.time_bind, TimeM.time_tick]
      split_ifs <;> simp [ih] <;> omega

private theorem argminList_spec {α : Type*} (f : α → ℝ) (L : List α) (cur : Option α) :
    match (argminList f L cur).ret with
    | none => L = [] ∧ cur = none
    | some z =>
      (z ∈ L ∨ cur = some z) ∧
      (∀ x ∈ L, f z ≤ f x) ∧
      (∀ y, cur = some y → f z ≤ f y) := by
  induction L generalizing cur with
  | nil =>
    cases cur with
    | none => simp [argminList]
    | some y => simp [argminList]
  | cons x xs ih =>
    cases cur with
    | none =>
      have h := ih (some x)
      simp only [argminList, TimeM.ret_bind]
      cases hr : (argminList f xs (some x)).ret with
      | none => rw [hr] at h; exact absurd h.2 (by simp)
      | some z =>
        rw [hr] at h
        refine ⟨?_, ?_, by simp⟩
        · rcases h.1 with hz | hz
          · exact Or.inl (List.mem_cons_of_mem x hz)
          · exact Or.inl (Option.some.inj hz ▸ List.mem_cons_self)
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact h.2.2 w rfl
          · exact h.2.1 w hw'
    | some y =>
      simp only [argminList, TimeM.ret_bind]
      split_ifs with hxy
      · have h := ih (some x)
        cases hr : (argminList f xs (some x)).ret with
        | none => rw [hr] at h; exact absurd h.2 (by simp)
        | some z =>
          rw [hr] at h
          refine ⟨?_, ?_, ?_⟩
          · rcases h.1 with hz | hz
            · exact Or.inl (List.mem_cons_of_mem x hz)
            · exact Or.inl (Option.some.inj hz ▸ List.mem_cons_self)
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact h.2.2 w rfl
            · exact h.2.1 w hw'
          · intro y' hy'
            cases hy'
            exact (h.2.2 x rfl).trans hxy.le
      · have h := ih (some y)
        cases hr : (argminList f xs (some y)).ret with
        | none => rw [hr] at h; exact absurd h.2 (by simp)
        | some z =>
          rw [hr] at h
          refine ⟨?_, ?_, ?_⟩
          · rcases h.1 with hz | hz
            · exact Or.inl (List.mem_cons_of_mem x hz)
            · exact Or.inr hz
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact (h.2.2 y rfl).trans (not_lt.mp hxy)
            · exact h.2.1 w hw'
          · intro y' hy'
            cases hy'
            exact h.2.2 y rfl

/-- Update `parent` and `dist` arrays across `V_list` after adding vertex `vstar` to `S`. -/
private noncomputable def primUpdateLoop {n : ℕ} (c : Fin n → Fin n → ℝ) (vstar : Fin n)
    (st : PrimState n) : List (Fin n) → TimeM ℕ (PrimState n)
  | [] => pure st
  | w :: ws => do
    TimeM.tick 1
    let st' :=
      if !st.inS w && c vstar w < st.dist w then
        { st with
          parent := fun x => if x = w then vstar else st.parent x
          dist := fun x => if x = w then c vstar w else st.dist x }
      else st
    primUpdateLoop c vstar st' ws

private theorem primUpdateLoop_time {n : ℕ} (c : Fin n → Fin n → ℝ) (vstar : Fin n)
    (st : PrimState n) (L : List (Fin n)) :
    (primUpdateLoop c vstar st L).time = L.length := by
  induction L generalizing st with
  | nil => simp [primUpdateLoop]
  | cons w ws ih =>
    simp only [primUpdateLoop, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

private theorem primUpdateLoop_spec {n : ℕ} (c : Fin n → Fin n → ℝ) (vstar : Fin n)
    (st : PrimState n) (L : List (Fin n)) (x : Fin n) :
    let st' := (primUpdateLoop c vstar st L).ret
    st'.inS = st.inS ∧ st'.edges = st.edges ∧
      (x ∉ L ∨ st.inS x = true → st'.parent x = st.parent x ∧ st'.dist x = st.dist x) ∧
      (x ∈ L ∧ st.inS x = false →
        (c vstar x < st.dist x ∧ st'.parent x = vstar ∧ st'.dist x = c vstar x) ∨
        (st.dist x ≤ c vstar x ∧ st'.parent x = st.parent x ∧ st'.dist x = st.dist x)) := by
  induction L generalizing st with
  | nil => simp [primUpdateLoop]
  | cons w ws ih =>
    simp only [primUpdateLoop, TimeM.ret_bind]
    set st1 : PrimState n :=
      if !st.inS w && c vstar w < st.dist w then
        { st with
          parent := fun z => if z = w then vstar else st.parent z
          dist := fun z => if z = w then c vstar w else st.dist z }
      else st
    have h1_inS : st1.inS = st.inS := by simp only [st1]; split_ifs <;> rfl
    have h1_edges : st1.edges = st.edges := by simp only [st1]; split_ifs <;> rfl
    have hih := ih st1
    rw [h1_inS, h1_edges] at hih
    refine ⟨hih.1, hih.2.1, ?_, ?_⟩
    · intro hx
      have h1x : st1.parent x = st.parent x ∧ st1.dist x = st.dist x := by
        simp only [st1]
        split_ifs with hc
        · rcases hx with hxnot | hxin
          · have hxw : x ≠ w := fun h => hxnot (h ▸ List.mem_cons_self)
            simp [hxw]
          · by_cases hxw : x = w
            · subst hxw; simp [hxin] at hc
            · simp [hxw]
        · exact ⟨rfl, rfl⟩
      have hx' : x ∉ ws ∨ st.inS x = true := by
        rcases hx with hxnot | hxin
        · exact Or.inl fun h => hxnot (List.mem_cons_of_mem w h)
        · exact Or.inr hxin
      have h2x := hih.2.2.1 hx'
      exact ⟨h2x.1.trans h1x.1, h2x.2.trans h1x.2⟩
    · rintro ⟨hxmem, hxin⟩
      rcases List.mem_cons.mp hxmem with rfl | hxws
      · have h1x : (c vstar x < st.dist x ∧ st1.parent x = vstar ∧ st1.dist x = c vstar x) ∨
            (st.dist x ≤ c vstar x ∧ st1.parent x = st.parent x ∧ st1.dist x = st.dist x) := by
          by_cases hlt : c vstar x < st.dist x
          · left; simp [st1, hxin, hlt]
          · right; simp [st1, hxin, hlt, not_lt.mp hlt]
        by_cases hxws2 : x ∈ ws
        · rcases hih.2.2.2 ⟨hxws2, hxin⟩ with ⟨hlt2, hp2, hd2⟩ | ⟨hle2, hp2, hd2⟩
          · rcases h1x with ⟨hlt1, _, hd1⟩ | ⟨hle1, _, hd1⟩
            · rw [hd1] at hlt2; exact absurd hlt2 (lt_irrefl _)
            · rw [hd1] at hlt2; exact absurd hlt2 (not_lt.mpr hle1)
          · rcases h1x with ⟨hlt1, hp1, hd1⟩ | ⟨hle1, hp1, hd1⟩
            · exact Or.inl ⟨hlt1, hp2.trans hp1, hd2.trans hd1⟩
            · exact Or.inr ⟨hle1, hp2.trans hp1, hd2.trans hd1⟩
        · have h2x := hih.2.2.1 (Or.inl hxws2)
          rcases h1x with ⟨hlt1, hp1, hd1⟩ | ⟨hle1, hp1, hd1⟩
          · exact Or.inl ⟨hlt1, h2x.1.trans hp1, h2x.2.trans hd1⟩
          · exact Or.inr ⟨hle1, h2x.1.trans hp1, h2x.2.trans hd1⟩
      · by_cases hxw : x = w
        · subst hxw
          have h1x : (c vstar x < st.dist x ∧ st1.parent x = vstar ∧ st1.dist x = c vstar x) ∨
              (st.dist x ≤ c vstar x ∧ st1.parent x = st.parent x ∧ st1.dist x = st.dist x) := by
            by_cases hlt : c vstar x < st.dist x
            · left; simp [st1, hxin, hlt]
            · right; simp [st1, hxin, hlt, not_lt.mp hlt]
          rcases hih.2.2.2 ⟨hxws, hxin⟩ with ⟨hlt2, _, _⟩ | ⟨_, hp2, hd2⟩
          · rcases h1x with ⟨_, _, hd1⟩ | ⟨hle1, _, hd1⟩
            · rw [hd1] at hlt2; exact absurd hlt2 (lt_irrefl _)
            · rw [hd1] at hlt2; exact absurd hlt2 (not_lt.mpr hle1)
          · rcases h1x with ⟨hlt1, hp1, hd1⟩ | ⟨hle1, hp1, hd1⟩
            · exact Or.inl ⟨hlt1, hp2.trans hp1, hd2.trans hd1⟩
            · exact Or.inr ⟨hle1, hp2.trans hp1, hd2.trans hd1⟩
        · have h1x : st1.parent x = st.parent x ∧ st1.dist x = st.dist x := by
            simp only [st1]; split_ifs <;> simp [hxw]
          rcases hih.2.2.2 ⟨hxws, hxin⟩ with ⟨hlt2, hp2, hd2⟩ | ⟨hle2, hp2, hd2⟩
          · exact Or.inl ⟨h1x.2 ▸ hlt2, hp2, hd2⟩
          · exact Or.inr ⟨h1x.2 ▸ hle2, hp2.trans h1x.1, hd2.trans h1x.2⟩

/-- Initialization loop of Prim's algorithm: for each `v ∈ V_list`, compute the closest root in
`R_list` (`|V_list| * |R_list|` ticks). -/
private noncomputable def primInit {n : ℕ} (c : Fin n → Fin n → ℝ) (R_list : List (Fin n))
    (isRoot : Fin n → Bool) (r0 : Fin n) : List (Fin n) → TimeM ℕ (PrimState n)
  | [] => pure ⟨isRoot, fun _ => r0, fun v => c r0 v, []⟩
  | v :: vs => do
    let st ← primInit c R_list isRoot r0 vs
    let best ← argminList (fun r => c r v) R_list none
    match best with
    | none => pure st
    | some r =>
      pure { st with
        parent := fun x => if x = v then r else st.parent x
        dist := fun x => if x = v then c r v else st.dist x }

private theorem primInit_time {n : ℕ} (c : Fin n → Fin n → ℝ) (R_list : List (Fin n))
    (isRoot : Fin n → Bool) (r0 : Fin n) (V_list : List (Fin n)) :
    (primInit c R_list isRoot r0 V_list).time = V_list.length * R_list.length := by
  induction V_list with
  | nil => simp [primInit]
  | cons v vs ih =>
    simp only [primInit, TimeM.time_bind, ih, argminList_time, List.length_cons]
    cases (argminList (fun r => c r v) R_list none).ret <;> simp <;> ring

private theorem primInit_spec {n : ℕ} (c : Fin n → Fin n → ℝ) (R_list : List (Fin n))
    (hRne : R_list ≠ []) (isRoot : Fin n → Bool) (r0 : Fin n) (V_list : List (Fin n)) :
    let st := (primInit c R_list isRoot r0 V_list).ret
    st.inS = isRoot ∧ st.edges = [] ∧
      ∀ v ∈ V_list, st.parent v ∈ R_list ∧ st.dist v = c (st.parent v) v ∧
        ∀ r ∈ R_list, st.dist v ≤ c r v := by
  induction V_list with
  | nil => simp [primInit]
  | cons v vs ih =>
    simp only [primInit, TimeM.ret_bind]
    have hbest := argminList_spec (fun r => c r v) R_list none
    cases hr : (argminList (fun r => c r v) R_list none).ret with
    | none => rw [hr] at hbest; exact absurd hbest.1 hRne
    | some rstar =>
      rw [hr] at hbest
      dsimp only at hbest
      have hrstar_mem : rstar ∈ R_list := by
        rcases hbest.1 with h | h
        · exact h
        · simp at h
      refine ⟨ih.1, ih.2.1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨by simpa using hrstar_mem, by simp, fun r hr => by simpa using hbest.2.1 r hr⟩
      · by_cases hxv : x = v
        · subst hxv
          exact ⟨by simpa using hrstar_mem, by simp, fun r hr => by simpa using hbest.2.1 r hr⟩
        · obtain ⟨hp, hd, hm⟩ := ih.2.2 x hx'
          exact ⟨by simpa [hxv] using hp, by simpa [hxv] using hd,
            fun r hr => by simpa [hxv] using hm r hr⟩

/-- Main loop of Prim's algorithm: runs `steps` iterations, each picking the cheapest unattached
vertex in `V_list` (`|V_list|` ticks) and updating distances (`|V_list|` ticks). -/
private noncomputable def primLoop {n : ℕ} (c : Fin n → Fin n → ℝ) (V_list : List (Fin n)) :
    ℕ → PrimState n → TimeM ℕ (PrimState n)
  | 0, st => pure st
  | k + 1, st => do
    let cand := V_list.filter fun v => !st.inS v
    TimeM.tick V_list.length
    let best ← argminList st.dist cand none
    match best with
    | none => pure st
    | some vstar =>
      let st1 : PrimState n :=
        { st with
          inS := fun x => st.inS x || decide (x = vstar)
          edges := (st.parent vstar, vstar) :: st.edges }
      let st2 ← primUpdateLoop c vstar st1 V_list
      primLoop c V_list k st2

private theorem primLoop_time_le {n : ℕ} (c : Fin n → Fin n → ℝ) (V_list : List (Fin n))
    (k : ℕ) (st : PrimState n) :
    (primLoop c V_list k st).time ≤ k * (3 * V_list.length) := by
  induction k generalizing st with
  | zero => simp [primLoop]
  | succ k ih =>
    simp only [primLoop, TimeM.time_bind, TimeM.time_tick, argminList_time]
    have hflt : (V_list.filter fun v => !st.inS v).length ≤ V_list.length :=
      List.length_filter_le _ _
    cases (argminList st.dist (V_list.filter fun v => !st.inS v) none).ret with
    | none => simp only [TimeM.time_pure, add_zero]; nlinarith
    | some vstar =>
      simp only [TimeM.time_bind, primUpdateLoop_time]
      have hih := ih (primUpdateLoop c vstar
        { st with
          inS := fun x => st.inS x || decide (x = vstar)
          edges := (st.parent vstar, vstar) :: st.edges } V_list).ret
      nlinarith

/-- **Prim's `O(|V|²)` algorithm for rooted minimum spanning forest** (Lemma 1 in [zhou],
`arXiv:2407.08392`, Section 3.1). Given a duplicate-free list `V_list` representing `V_sub` and
a nonempty root subset `R_list ⊆ V_list`, computes a minimum-cost spanning forest of `G[V_sub]`
rooted at `R` in at most `4 * |V_sub|² + 1` ticks. -/
noncomputable def primRootedMSF {n : ℕ} (c : Fin n → Fin n → ℝ)
    (V_list R_list : List (Fin n)) : TimeM ℕ (List (Fin n × Fin n)) :=
  match R_list with
  | [] => pure []
  | r0 :: rs => do
    let isRoot : Fin n → Bool := fun x => decide (x ∈ r0 :: rs)
    let st0 ← primInit c (r0 :: rs) isRoot r0 V_list
    let stFinal ← primLoop c V_list (V_list.length - (r0 :: rs).length) st0
    pure stFinal.edges

/-- **Time complexity of Lemma 1 in [zhou]**: `primRootedMSF` runs in `O(|V_sub|²)` time
(specifically, at most `4 * V_list.length ^ 2` ticks when `R_list.length ≤ V_list.length`). -/
theorem primRootedMSF_time_le {n : ℕ} (c : Fin n → Fin n → ℝ)
    (V_list R_list : List (Fin n)) (hRlen : R_list.length ≤ V_list.length) :
    (primRootedMSF c V_list R_list).time ≤ 4 * V_list.length ^ 2 := by
  cases R_list with
  | nil => simp [primRootedMSF]
  | cons r0 rs =>
    simp only [primRootedMSF, TimeM.time_bind, primInit_time, TimeM.time_pure, add_zero]
    have hloop := primLoop_time_le c V_list (V_list.length - (r0 :: rs).length)
      (primInit c (r0 :: rs) (fun x => decide (x ∈ r0 :: rs)) r0 V_list).ret
    have hsub : V_list.length - (r0 :: rs).length ≤ V_list.length := Nat.sub_le _ _
    have h1 : V_list.length * (r0 :: rs).length ≤ V_list.length * V_list.length :=
      Nat.mul_le_mul_left _ hRlen
    have h2 : (V_list.length - (r0 :: rs).length) * (3 * V_list.length) ≤
        V_list.length * (3 * V_list.length) := Nat.mul_le_mul_right _ hsub
    nlinarith

/-- Loop invariant for Prim's algorithm proving both rooted-spanning-forest validity and
minimum-cost optimality via the cut-property exchange lemma. -/
private def PrimInv {n : ℕ} (c : Fin n → Fin n → ℝ) (V_sub R : Finset (Fin n))
    (st : PrimState n) (rem : ℕ) : Prop :=
  let S : Finset (Fin n) := V_sub.filter fun v => st.inS v = true
  R ⊆ S ∧ S ⊆ V_sub ∧ S.card + rem = V_sub.card ∧
  (∀ v ∈ V_sub, st.inS v = false →
    st.parent v ∈ S ∧ st.dist v = c (st.parent v) v ∧ ∀ u ∈ S, st.dist v ≤ c u v) ∧
  (∀ e ∈ st.edges, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2) ∧
  st.edges.length + R.card = S.card ∧
  (∀ u ∈ S, ∃ r ∈ R, Relation.EqvGen (fun a b => (a, b) ∈ st.edges) u r) ∧
  (∀ F : List (Fin n × Fin n), IsRootedSpanningForest V_sub R F →
    ∃ Fstar : List (Fin n × Fin n), IsRootedSpanningForest V_sub R Fstar ∧
      (∀ e ∈ st.edges, e ∈ Fstar) ∧ edgeListCost c Fstar ≤ edgeListCost c F)

/-- **Correctness and optimality of Lemma 1 in [zhou]**: for symmetric `c`, `primRootedMSF`
returns a minimum-cost spanning forest of `G[V_sub]` rooted at `R`. -/
theorem primRootedMSF_isMinRootedSpanningForest {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u)
    {V_list R_list : List (Fin n)} (hVnd : V_list.Nodup) (hRnd : R_list.Nodup)
    (hRne : R_list ≠ []) (hRV : ∀ r ∈ R_list, r ∈ V_list) :
    IsMinRootedSpanningForest c V_list.toFinset R_list.toFinset
      (primRootedMSF c V_list R_list).ret := by
  classical
  set V_sub := V_list.toFinset
  set R := R_list.toFinset
  have hRV_sub : R ⊆ V_sub := fun x hx => List.mem_toFinset.mpr (hRV x (List.mem_toFinset.mp hx))
  have hVcard : V_sub.card = V_list.length := List.toFinset_card_of_nodup hVnd
  have hRcard : R.card = R_list.length := List.toFinset_card_of_nodup hRnd
  cases R_list with
  | nil => contradiction
  | cons r0 rs =>
    simp only [primRootedMSF, TimeM.ret_bind, TimeM.ret_pure]
    set isRoot : Fin n → Bool := fun x => decide (x ∈ r0 :: rs)
    set st0 := (primInit c (r0 :: rs) isRoot r0 V_list).ret
    -- Step 1: Establish `PrimInv` for `st0`.
    have hinit := primInit_spec c (r0 :: rs) (List.cons_ne_nil r0 rs) isRoot r0 V_list
    have hst0_inS : st0.inS = isRoot := hinit.1
    have hst0_edges : st0.edges = [] := hinit.2.1
    have hS0 : V_sub.filter (fun v => st0.inS v = true) = R := by
      ext x
      simp only [Finset.mem_filter, hst0_inS, isRoot, decide_eq_true_eq, R, List.mem_toFinset,
        V_sub]
      exact ⟨fun h => h.2, fun h => ⟨hRV x h, h⟩⟩
    have hInv0 : PrimInv c V_sub R st0 (V_list.length - (r0 :: rs).length) := by
      dsimp only [PrimInv]
      rw [hS0]
      refine ⟨Finset.Subset.refl R, hRV_sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hle : R.card ≤ V_sub.card := Finset.card_le_card hRV_sub
        rw [hVcard, hRcard] at hle ⊢
        omega
      · intro v hv _
        have hvL : v ∈ V_list := List.mem_toFinset.mp hv
        obtain ⟨hp_mem, hd_eq, hmin⟩ := hinit.2.2 v hvL
        exact ⟨List.mem_toFinset.mpr hp_mem, hd_eq,
          fun u hu => hmin u (List.mem_toFinset.mp hu)⟩
      · intro e he; rw [hst0_edges] at he; simp at he
      · simp [hst0_edges]
      · intro u hu; exact ⟨u, hu, .refl u⟩
      · intro F hF; exact ⟨F, hF, by simp [hst0_edges], le_rfl⟩
    -- Step 2: Preserve `PrimInv` through `primLoop`.
    have hLoop : ∀ (k : ℕ) (st : PrimState n),
        PrimInv c V_sub R st k →
        PrimInv c V_sub R (primLoop c V_list k st).ret 0 := by
      intro k
      induction k with
      | zero => intro st hst; simpa [primLoop] using hst
      | succ k ih =>
        intro st hst
        rcases hst with ⟨hRS, hSV, hcard_rem, hdist, hedges_S, hlen_S, hS_reach, hex_opt⟩
        set S : Finset (Fin n) := V_sub.filter fun v => st.inS v = true
        set cand := V_list.filter fun v => !st.inS v
        have hcand_ne : cand ≠ [] := by
          intro hemp
          have hS_eq : S = V_sub := by
            ext x
            simp only [S, Finset.mem_filter, and_iff_left_iff_imp]
            intro hxV
            have hxL : x ∈ V_list := List.mem_toFinset.mp hxV
            by_contra hf
            have hf' : st.inS x = false := Bool.eq_false_iff.mpr hf
            have hmem : x ∈ cand := List.mem_filter.mpr ⟨hxL, by simp [hf']⟩
            rw [hemp] at hmem; simp at hmem
          rw [hS_eq] at hcard_rem
          omega
        simp only [primLoop, TimeM.ret_bind]
        have hbest := argminList_spec st.dist cand none
        cases hpick : (argminList st.dist cand none).ret with
        | none => rw [hpick] at hbest; exact absurd hbest.1 hcand_ne
        | some vstar =>
          rw [hpick] at hbest
          have hvstar_cand : vstar ∈ cand := by
            rcases hbest.1 with h | h
            · exact h
            · simp at h
          have hvstar_V : vstar ∈ V_sub :=
            List.mem_toFinset.mpr (List.mem_filter.mp hvstar_cand).1
          have hvstar_false : st.inS vstar = false := by
            have := (List.mem_filter.mp hvstar_cand).2
            simpa using this
          have hvstar_notS : vstar ∉ S := by
            simp [S, hvstar_false]
          obtain ⟨hu0_S, hdist_vstar, hmin_vstar⟩ := hdist vstar hvstar_V hvstar_false
          set u0 := st.parent vstar
          have hmin_cut : ∀ a ∈ S, ∀ b ∈ V_sub, b ∉ S → c u0 vstar ≤ c a b := by
            intro a ha b hbV hbnotS
            have hb_false : st.inS b = false := by
              by_contra hbt
              exact hbnotS (Finset.mem_filter.mpr ⟨hbV, Bool.eq_true_of_not_eq_false hbt⟩)
            have hb_cand : b ∈ cand :=
              List.mem_filter.mpr ⟨List.mem_toFinset.mp hbV, by simp [hb_false]⟩
            have h1 : st.dist vstar ≤ st.dist b := hbest.2.1 b hb_cand
            have h2 : st.dist b ≤ c a b := (hdist b hbV hb_false).2.2 a ha
            linarith
          set st1 : PrimState n :=
            { st with
              inS := fun x => st.inS x || decide (x = vstar)
              edges := (u0, vstar) :: st.edges }
          set st2 := (primUpdateLoop c vstar st1 V_list).ret
          have hupd := primUpdateLoop_spec c vstar st1 V_list
          have hst2_inS : st2.inS = st1.inS := (hupd vstar).1
          have hst2_edges : st2.edges = st1.edges := (hupd vstar).2.1
          have hS2 : V_sub.filter (fun v => st2.inS v = true) = insert vstar S := by
            ext x
            simp only [Finset.mem_filter, hst2_inS, st1, Bool.or_eq_true, decide_eq_true_eq,
              Finset.mem_insert, S]
            constructor
            · rintro ⟨hxV, h1 | rfl⟩
              · exact Or.inr ⟨hxV, h1⟩
              · exact Or.inl rfl
            · rintro (rfl | ⟨hxV, h1⟩)
              · exact ⟨hvstar_V, Or.inr rfl⟩
              · exact ⟨hxV, Or.inl h1⟩
          apply ih st2
          dsimp only [PrimInv]
          rw [hS2]
          refine ⟨hRS.trans (Finset.subset_insert vstar S),
            Finset.insert_subset_iff.mpr ⟨hvstar_V, hSV⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hvstar_notS]
            omega
          · intro w hwV hw_false
            rw [hst2_inS] at hw_false
            have hst1_w : st1.inS w = false := hw_false
            have hst_w : st.inS w = false := by
              simp only [st1, Bool.or_eq_false_iff] at hst1_w; exact hst1_w.1
            have hw_L : w ∈ V_list := List.mem_toFinset.mp hwV
            obtain ⟨hpar_S, hdist_eq, hmin_S⟩ := hdist w hwV hst_w
            rcases (hupd w).2.2.2 ⟨hw_L, hst1_w⟩ with ⟨hlt, hpar2, hd2⟩ | ⟨hle, hpar2, hd2⟩
            · refine ⟨hpar2 ▸ Finset.mem_insert_self vstar S, ?_, ?_⟩
              · rw [hpar2, hd2]
              · intro u hu
                rw [hd2]
                rcases Finset.mem_insert.mp hu with rfl | huS
                · exact le_rfl
                · exact hlt.le.trans (hmin_S u huS)
            · refine ⟨hpar2 ▸ Finset.mem_insert_of_mem hpar_S, ?_, ?_⟩
              · rw [hpar2, hd2]; exact hdist_eq
              · intro u hu
                rw [hd2]
                rcases Finset.mem_insert.mp hu with rfl | huS
                · exact hle
                · exact hmin_S u huS
          · intro e he
            rw [hst2_edges] at he
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨Finset.mem_insert_of_mem hu0_S, Finset.mem_insert_self _ _,
                fun heq => by dsimp at heq; exact hvstar_notS (heq ▸ hu0_S)⟩
            · have hS := hedges_S e he'
              exact ⟨Finset.mem_insert_of_mem hS.1, Finset.mem_insert_of_mem hS.2.1, hS.2.2⟩
          · rw [hst2_edges, Finset.card_insert_of_notMem hvstar_notS]
            simp only [st1, List.length_cons]
            omega
          · intro u hu
            rw [hst2_edges]
            rcases Finset.mem_insert.mp hu with rfl | huS
            · obtain ⟨r, hr, hu0r⟩ := hS_reach u0 hu0_S
              exact ⟨r, hr, .trans u u0 r (.symm _ _ (.rel _ _ List.mem_cons_self))
                (Relation.EqvGen.mono (fun _ _ h => List.mem_cons_of_mem _ h) _ _ hu0r)⟩
            · obtain ⟨r, hr, hur⟩ := hS_reach u huS
              exact ⟨r, hr, Relation.EqvGen.mono (fun _ _ h => List.mem_cons_of_mem _ h) _ _ hur⟩
          · intro F hF
            obtain ⟨Fstar, hFstar, hsub, hcost⟩ := hex_opt F hF
            obtain ⟨Fnew, hFnew, hsub_old, hu0v_new, hcost_new⟩ :=
              exchange_rootedSpanningForest hsymm hRS hSV hFstar hsub
                (fun e he => ⟨(hedges_S e he).1, (hedges_S e he).2.1⟩)
                hS_reach hu0_S hvstar_V hvstar_notS hmin_cut
            refine ⟨Fnew, hFnew, ?_, hcost_new.trans hcost⟩
            intro e he
            rw [hst2_edges] at he
            rcases List.mem_cons.mp he with rfl | he'
            · exact hu0v_new
            · exact hsub_old e he'
    have hFinal := hLoop (V_list.length - (r0 :: rs).length) st0 hInv0
    rcases hFinal with ⟨hRS, hSV, hcard0, _, hedges_S, hlen_S, hS_reach, hex_opt⟩
    set Sfin : Finset (Fin n) := V_sub.filter fun v =>
      (primLoop c V_list (V_list.length - (r0 :: rs).length) st0).ret.inS v = true
    have hSfin_eq : Sfin = V_sub :=
      Finset.eq_of_subset_of_card_le hSV (by omega)
    rw [hSfin_eq] at hedges_S hlen_S hS_reach
    have hvalid : IsRootedSpanningForest V_sub R
        (primLoop c V_list (V_list.length - (r0 :: rs).length) st0).ret.edges :=
      ⟨hedges_S, hlen_S, hS_reach⟩
    refine ⟨hvalid, fun F hF => ?_⟩
    obtain ⟨Fstar, hFstar, hsub, hcost⟩ := hex_opt F hF
    -- Every edge of `stFinal.edges` lies in `Fstar`, and both have the same length and `stFinal`
    -- has no duplicates (as a forest), hence they are permutations.
    set E := (primLoop c V_list (V_list.length - (r0 :: rs).length) st0).ret.edges
    have hnd_edges : E.Nodup := by
      -- `E` has length `V_sub.card - R.card` and connects `V_sub` to `R`; deduplicating any
      -- repeated edge would contradict `card_compsOf_add_length_ge`.
      by_contra hdup
      have hdedup_lt : E.dedup.length < E.length := by
        have hle := (List.dedup_sublist E).length_le
        refine lt_of_le_of_ne hle fun heq => ?_
        have hEq : E.dedup = E := (List.dedup_sublist E).eq_of_length heq
        exact hdup (hEq ▸ List.nodup_dedup E)
      have hge := card_compsOf_add_length_ge V_sub E.dedup fun e he => by
        have heE := List.mem_dedup.mp he
        exact ⟨(hvalid.edges_in e heE).1, (hvalid.edges_in e heE).2.1⟩
      have hreach_dedup :
          ∀ v ∈ V_sub, ∃ r ∈ R, Relation.EqvGen (fun a b => (a, b) ∈ E.dedup) v r := by
        intro v hv
        obtain ⟨r, hr, hvr⟩ := hvalid.reaches_root v hv
        exact ⟨r, hr, Relation.EqvGen.mono (fun _ _ h => List.mem_dedup.mpr h) v r hvr⟩
      have hle_R : (compsOf V_sub E.dedup).card ≤ R.card := by
        have hsub_c : compsOf V_sub E.dedup ⊆ R.image (compOf V_sub E.dedup) := by
          intro C hC
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hC
          obtain ⟨r, hr, hvr⟩ := hreach_dedup v hv
          exact Finset.mem_image.mpr ⟨r, hr, ((compOf_eq_iff (hRV_sub hr)).mpr hvr).symm⟩
        exact (Finset.card_le_card hsub_c).trans Finset.card_image_le
      have hlen_E := hvalid.length_add_card
      omega
    have hlen_eq : E.length = Fstar.length := by
      have h1 := hvalid.length_add_card
      have h2 := hFstar.length_add_card
      omega
    have hperm : E.Perm Fstar := by
      obtain ⟨l, hlp, hlsub⟩ := List.subperm_of_subset hnd_edges hsub
      have hleq : l = Fstar := hlsub.eq_of_length (hlp.length_eq.trans hlen_eq)
      exact hlp.symm.trans (hleq ▸ List.Perm.refl _)
    have hcost_eq : edgeListCost c E = edgeListCost c Fstar :=
      edgeListCost_eq_of_perm_undirected hsymm (hperm.map undirected)
    linarith

/-! ### Lemma 3 in [zhou] (`lemma_a`) and `c(C) ≤ c(OPT)` -/

/-- Shortcutting a walk starting at a good vertex does not increase cost. -/
theorem walkCostR_le_of_good_start {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {a b : Fin n} (ha : a ∈ goodVertices c) (L : List (Fin n)) :
    c a b ≤ walkCostR c a L b := by
  induction L using List.reverseRecOn generalizing b with
  | nil => exact le_rfl
  | append_singleton M x ih =>
    rw [walkCostR_append_singleton]
    have htri : c a b ≤ c a x + c x b := triangle_ineq_of_good hnonneg hdiag (Or.inl ha)
    linarith [ih (b := x)]

/-- Shortcutting a walk ending at a good vertex does not increase cost. -/
theorem walkCostR_le_of_good_end {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {a b : Fin n} (hb : b ∈ goodVertices c) (L : List (Fin n)) :
    c a b ≤ walkCostR c a L b := by
  induction L generalizing a with
  | nil => exact le_rfl
  | cons x M ih =>
    rw [walkCostR_cons]
    have htri : c a b ≤ c a x + c x b := triangle_ineq_of_good hnonneg hdiag (Or.inr (Or.inl hb))
    linarith [ih (a := x)]

/-- Shortcutting a walk containing at least one good internal vertex does not increase cost. -/
theorem walkCostR_le_of_mem_good {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {a b : Fin n} {L : List (Fin n)} (hgood : ∃ g ∈ L, g ∈ goodVertices c) :
    c a b ≤ walkCostR c a L b := by
  obtain ⟨g, hgL, hgg⟩ := hgood
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hgL
  rw [walkCostR_append_cons]
  have h1 : c a b ≤ c a g + c g b := triangle_ineq_of_good hnonneg hdiag (Or.inr (Or.inr hgg))
  have h2 : c a g ≤ walkCostR c a L₁ g := walkCostR_le_of_good_end hnonneg hdiag hgg L₁
  have h3 : c g b ≤ walkCostR c g L₂ b := walkCostR_le_of_good_start hnonneg hdiag hgg L₂
  linarith

/-- **Lemma 3 in [zhou] (`\label{lemma_a}`, `main.tex:248-260`)**: for each block `i ∈ [t^{opt}]`,
`c(b_e(q_i^{opt}), b_s(q_{i+1}^{opt})) ≤ c(p_i^{opt})`. -/
theorem cost_closing_edge_le_goodPathCost {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {opt : List (Fin n)} (D : TourDecomp c opt) (i : Fin D.blocks.length) :
    let hmod : (i.val + 1) % D.blocks.length < D.blocks.length :=
      Nat.mod_lt _ (List.length_pos_of_ne_nil D.blocks_nonempty)
    c (D.blocks[i].1.getLast (D.bad_nonempty _ (List.getElem_mem _)))
      (D.blocks[(i.val + 1) % D.blocks.length].1.head (D.bad_nonempty _ (List.getElem_mem _))) ≤
      D.goodPathCost c i := by
  apply D.le_goodPathCost_of_walkCostR_le i
  intro a b
  have hne : D.blocks[i].2 ≠ [] := D.good_nonempty _ (List.getElem_mem _)
  obtain ⟨g, gs, hgs⟩ := List.exists_cons_of_ne_nil hne
  have hg_mem : g ∈ D.blocks[i].2 := by rw [hgs]; exact List.mem_cons_self
  exact walkCostR_le_of_mem_good hnonneg hdiag
    ⟨g, hg_mem, D.good_mem _ (List.getElem_mem _) g hg_mem⟩

/-- **Corollary of Equation (1) and Lemma 3 (`main.tex:261`)**: `c(C) ≤ c(OPT)`. -/
theorem edgeListCost_badCycleEdges_le_opt {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {opt : List (Fin n)} (D : TourDecomp c opt) :
    edgeListCost c (badCycleEdges D.badChains) ≤ tourCost c opt := by
  have hQne : D.badChains ≠ [] := D.badChains_nonempty
  have hqne : ∀ q ∈ D.badChains, q ≠ [] := fun q hq => D.badChains_ne_nil_of_mem hq
  rw [edgeListCost_badCycleEdges_eq c hQne hqne, D.tourCost_eq_sum,
    D.edgeListCost_chainClosingEdges_eq_sum c]
  have hsum :
      (∑ i : Fin D.blocks.length,
        let hmod : (i.val + 1) % D.blocks.length < D.blocks.length :=
          Nat.mod_lt _ (List.length_pos_of_ne_nil D.blocks_nonempty)
        c (D.blocks[i].1.getLast (D.bad_nonempty _ (List.getElem_mem _)))
          (D.blocks[(i.val + 1) % D.blocks.length].1.head
            (D.bad_nonempty _ (List.getElem_mem _)))) ≤
      ∑ i : Fin D.blocks.length, D.goodPathCost c i :=
    Finset.sum_le_sum fun i _ => cost_closing_edge_le_goodPathCost hnonneg hdiag D i
  linarith

/-! ### Lemma 5 in [zhou]: `c(F) ≤ c(OPT)` (`main.tex:265-270`) -/

private theorem edgeListCost_blockForest_le_goodPathCost {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (r b : Fin n) (gs : List (Fin n)) :
    edgeListCost c (r :: gs).consecutivePairs ≤ walkCostR c r gs b := by
  induction gs generalizing r with
  | nil => simp [hnonneg]
  | cons g gs ih =>
    simp only [List.consecutivePairs_cons_cons, edgeListCost_cons, walkCostR_cons]
    linarith [ih g]

private theorem length_consecutivePairs_cons {α : Type*} (a : α) (l : List α) :
    (a :: l).consecutivePairs.length = l.length := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp [List.consecutivePairs_cons_cons, ih]

/-- **Lemma 5 in [zhou] (`main.tex:265-270`)**: any `t^{opt}`-minimum spanning forest `F` of
`G[V^g ∪ R]` rooted at `R = {b_e(q_i^{opt}) | i ∈ [t^{opt}]}` satisfies `c(F) ≤ c(OPT)`. -/
theorem cost_rootedMSF_le_opt {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v)
    {opt : List (Fin n)} (hopt : IsTour n opt) (D : TourDecomp c opt)
    {F : List (Fin n × Fin n)}
    (hF : IsMinRootedSpanningForest c
      (goodVertices c ∪ (chainRoots D.badChains).toFinset)
      (chainRoots D.badChains).toFinset F) :
    edgeListCost c F ≤ tourCost c opt := by
  classical
  set R := (chainRoots D.badChains).toFinset
  set V_sub := goodVertices c ∪ R
  -- Construct the feasible rooted spanning forest `F_opt` from the paths `(b_e(q_i) :: gs_i)`.
  let blockEdges : List (Fin n) × List (Fin n) → List (Fin n × Fin n) := fun p =>
    match p.1.getLast? with
    | some r => (r :: p.2).consecutivePairs
    | none => []
  set F_opt : List (Fin n × Fin n) := D.blocks.flatMap blockEdges
  have hflat_perm : (D.blocks.flatMap fun p => p.1 ++ p.2).Perm (List.finRange n) := by
    obtain ⟨r, hr⟩ := D.exists_rotate
    exact hr ▸ (List.rotate_perm opt r).trans hopt
  have hflat_nodup : (D.blocks.flatMap fun p => p.1 ++ p.2).Nodup :=
    D.flatMap_nodup hopt
  have hR_sub_bad : R ⊆ badVertices c := by
    intro x hx
    have hx' : x ∈ chainRoots D.badChains := List.mem_toFinset.mp hx
    have hfl : x ∈ D.badChains.flatten := mem_flatten_of_mem_chainRoots hx'
    exact Finset.mem_toList.mp ((D.badChains_flatten_perm hopt).subset hfl)
  have hdisj_gR : Disjoint (goodVertices c) R :=
    Finset.disjoint_of_subset_right hR_sub_bad (disjoint_badVertices_goodVertices c).symm
  -- Verify `IsRootedSpanningForest V_sub R F_opt`.
  have hF_opt_valid : IsRootedSpanningForest V_sub R F_opt := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨p, hp, hep⟩ := List.mem_flatMap.mp he
      have hne := D.bad_nonempty p hp
      have hlast : p.1.getLast? = some (p.1.getLast hne) := List.getLast?_eq_some_getLast hne
      simp only [blockEdges, hlast] at hep
      have hends := mem_of_mem_consecutivePairs hep
      have hrR : p.1.getLast hne ∈ R := by
        rw [List.mem_toFinset]
        exact List.mem_filterMap.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, hlast⟩
      have hmemV : ∀ z ∈ p.1.getLast hne :: p.2, z ∈ V_sub := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Finset.mem_union_right _ hrR
        · exact Finset.mem_union_left _ (D.good_mem p hp z hz')
      have hp_nd : (p.1.getLast hne :: p.2).Nodup := by
        have hsub : (p.1.getLast hne :: p.2).Sublist (p.1 ++ p.2) := by
          have h1 : [p.1.getLast hne].Sublist p.1 :=
            List.singleton_sublist.mpr (List.getLast_mem hne)
          exact h1.append (List.Sublist.refl p.2)
        have hp_sub : (p.1 ++ p.2).Sublist (D.blocks.flatMap fun x => x.1 ++ x.2) := by
          obtain ⟨A, B, hAB⟩ := List.append_of_mem hp
          rw [hAB, List.flatMap_append, List.flatMap_cons]
          exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
        exact (hsub.trans hp_sub).nodup hflat_nodup
      have hne_ends : e.1 ≠ e.2 := by
        clear hmemV hrR hlast hp he
        generalize (p.1.getLast hne :: p.2) = w at hp_nd hep
        induction w with
        | nil => simp at hep
        | cons x xs ih =>
          cases xs with
          | nil => simp at hep
          | cons y ys =>
            rw [List.nodup_cons] at hp_nd
            rcases List.mem_cons.mp hep with rfl | hep'
            · intro heq; dsimp at heq; subst heq; exact hp_nd.1 List.mem_cons_self
            · exact ih hp_nd.2 hep'
      exact ⟨hmemV e.1 hends.1, hmemV e.2 hends.2, hne_ends⟩
    · -- `F_opt.length = (goodVertices c).card`, and `V_sub.card = (goodVertices c).card + R.card`.
      have hlen_Fopt : F_opt.length = (D.blocks.flatMap Prod.snd).length := by
        simp only [F_opt, List.length_flatMap]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        have hne := D.bad_nonempty p hp
        have hlast : p.1.getLast? = some (p.1.getLast hne) := List.getLast?_eq_some_getLast hne
        simp [blockEdges, hlast]
      have hgoods_perm : (D.blocks.flatMap Prod.snd).Perm (goodVertices c).toList := by
        have hsub : (D.blocks.flatMap Prod.snd).Sublist (D.blocks.flatMap fun p => p.1 ++ p.2) := by
          induction D.blocks with
          | nil => simp
          | cons p rest ih =>
            simp only [List.flatMap_cons]
            exact (List.sublist_append_right p.1 p.2).append ih
        have hnd : (D.blocks.flatMap Prod.snd).Nodup := hsub.nodup hflat_nodup
        refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).mpr fun v => ?_
        rw [Finset.mem_toList]
        constructor
        · intro hv
          obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp hv
          exact D.good_mem p hp v hvp
        · intro hv
          have hvin : v ∈ D.blocks.flatMap fun p => p.1 ++ p.2 :=
            hflat_perm.symm.subset (List.mem_finRange v)
          obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp hvin
          rcases List.mem_append.mp hvp with hv1 | hv2
          · exact absurd (D.bad_mem p hp v hv1) ((mem_goodVertices_iff c v).mp hv)
          · exact List.mem_flatMap.mpr ⟨p, hp, hv2⟩
      have hlen_g : (D.blocks.flatMap Prod.snd).length = (goodVertices c).card := by
        rw [hgoods_perm.length_eq, Finset.length_toList]
      rw [hlen_Fopt, hlen_g, Finset.card_union_of_disjoint hdisj_gR]
    · intro v hv
      rcases Finset.mem_union.mp hv with hvg | hvR
      · have hvin : v ∈ D.blocks.flatMap fun p => p.1 ++ p.2 :=
          hflat_perm.symm.subset (List.mem_finRange v)
        obtain ⟨p, hp, hvp⟩ := List.mem_flatMap.mp hvin
        rcases List.mem_append.mp hvp with hv1 | hv2
        · exact absurd (D.bad_mem p hp v hv1) ((mem_goodVertices_iff c v).mp hvg)
        · have hne := D.bad_nonempty p hp
          have hlast : p.1.getLast? = some (p.1.getLast hne) := List.getLast?_eq_some_getLast hne
          have hrR : p.1.getLast hne ∈ R := by
            rw [List.mem_toFinset]
            exact List.mem_filterMap.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, hlast⟩
          refine ⟨p.1.getLast hne, hrR, .symm _ _ ?_⟩
          have hstep : ∀ e ∈ (p.1.getLast hne :: p.2).consecutivePairs,
              Relation.EqvGen (fun a b => (a, b) ∈ F_opt) e.1 e.2 := by
            intro e he
            exact .rel _ _ (List.mem_flatMap.mpr ⟨p, hp, by simpa [blockEdges, hlast] using he⟩)
          exact eqvGen_of_mem_cons hstep v (List.mem_cons_of_mem _ hv2)
      · exact ⟨v, hvR, .refl v⟩
  -- Bound `edgeListCost c F_opt ≤ tourCost c opt`.
  have hcost_Fopt : edgeListCost c F_opt ≤ tourCost c opt := by
    rw [D.tourCost_eq_sum]
    have hchains_nonneg : 0 ≤ (D.badChains.map (chainCost c)).sum := by
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
      exact edgeListCost_nonneg hnonneg q.consecutivePairs
    have hflat_cost : edgeListCost c F_opt =
        ∑ i : Fin D.blocks.length,
          edgeListCost c (D.blocks[i].1.getLast (D.bad_nonempty _ (List.getElem_mem _)) ::
            D.blocks[i].2).consecutivePairs := by
      have haux : ∀ (L : List (List (Fin n) × List (Fin n))) (hL : ∀ p ∈ L, p.1 ≠ []),
          edgeListCost c (L.flatMap blockEdges) =
            ∑ i : Fin L.length,
              edgeListCost c
                (L[i].1.getLast (hL _ (List.getElem_mem _)) :: L[i].2).consecutivePairs := by
        intro L hL
        induction L with
        | nil => simp
        | cons p rest ih =>
          have hp := hL p List.mem_cons_self
          have hlast : p.1.getLast? = some (p.1.getLast hp) := List.getLast?_eq_some_getLast hp
          rw [List.flatMap_cons, edgeListCost_append]
          symm
          refine (Fin.sum_univ_succ (n := rest.length) (f := fun i : Fin (rest.length + 1) =>
            edgeListCost c ((p :: rest)[i].1.getLast (hL _ (List.getElem_mem _)) ::
              (p :: rest)[i].2).consecutivePairs)).trans ?_
          simp only [blockEdges, hlast]
          congr 1
          exact (ih fun q hq => hL q (List.mem_cons_of_mem p hq)).symm
      exact haux D.blocks D.bad_nonempty
    rw [hflat_cost]
    have hsum_le :
        (∑ i : Fin D.blocks.length,
          edgeListCost c (D.blocks[i].1.getLast (D.bad_nonempty _ (List.getElem_mem _)) ::
            D.blocks[i].2).consecutivePairs) ≤
        ∑ i : Fin D.blocks.length, D.goodPathCost c i := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact edgeListCost_blockForest_le_goodPathCost hnonneg _ _ _
    linarith
  exact (hF.2 F_opt hF_opt_valid).trans hcost_Fopt

end Papers.arxiv_2407_08392

