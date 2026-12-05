module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungjin Im, Ravi Kumar, Shi Li, Aditya
   Petety, Manish Purohit, "Online Load and Graph Balancing for Random Order Inputs",
   arXiv:2405.07949, https://arxiv.org/abs/2405.07949, DOI:
   https://doi.org/10.1145/3626183.3659983. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07949.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bellman Backward-Induction Product Theorem (Section 4.2 Helper)

This module proves the general finite-horizon Bellman backward-induction product bound used to
boost the single-copy reverse-Markov bound of `GenTreeAnalysis.lean` into a high-probability
bound (`≥ 1 - 1 / n`) across `K` independent interleaved copies for **Theorem 3**
(`main.tex:548-550`) of `arXiv:2405.07949`.

## Main definitions

* `Papers.arxiv_2405_07949.projHist`: projection of a global decision history onto a single copy's
  arrival slots.
* `Papers.arxiv_2405_07949.jointTail`: decision trace of a deterministic online algorithm from
  global step `t` onwards on a given stream.

## Main results

* `Papers.arxiv_2405_07949.countP_projHist_le`: filtering a full history to one copy cannot
  increase vertex in-degree counts.
* `Papers.arxiv_2405_07949.bellman_product_bound`: for `K` independent finite streams interleaved
  at fixed global time slots (with constant padding edges at unowned slots), if every single-copy
  deterministic online algorithm satisfies `7 * |Good| ≤ 6 * |Ω|`, then every joint deterministic
  online algorithm satisfies `7 ^ K * |JointGood| ≤ 6 ^ K * |Fin K → Ω|`.
-/

namespace Papers.arxiv_2405_07949

public section

/-- Single-copy outcomes `ω : Ω` consistent with the revealed edge prefix of `h`. -/
private def singleConsist {V Ω : Type*} [Fintype Ω] [DecidableEq V] {m₀ : ℕ}
    (copyEdge : Ω → Fin m₀ → Sym2 V) (h : List (Sym2 V × V)) : Finset Ω :=
  Finset.univ.filter fun ω =>
    ∀ (s : Fin m₀) (hs : s.1 < h.length), copyEdge ω s = (h[s.1]'hs).1

private theorem singleConsist_append {V Ω : Type*} [Fintype Ω] [DecidableEq V] {m₀ : ℕ}
    (copyEdge : Ω → Fin m₀ → Sym2 V) (h : List (Sym2 V × V)) (hr : h.length < m₀)
    (e : Sym2 V) (x : V) (ω : Ω) :
    ω ∈ singleConsist copyEdge (h ++ [(e, x)]) ↔
      ω ∈ singleConsist copyEdge h ∧ copyEdge ω ⟨h.length, hr⟩ = e := by
  simp only [singleConsist, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hall
    refine ⟨fun s hs => ?_, ?_⟩
    · have hs' : s.1 < (h ++ [(e, x)]).length := by simp; omega
      have h1 := hall s hs'
      rwa [List.getElem_append_left hs] at h1
    · have hs' : h.length < (h ++ [(e, x)]).length := by simp
      have h1 := hall ⟨h.length, hr⟩ hs'
      simpa using h1
  · rintro ⟨hprev, he⟩ s hs
    simp only [List.length_append, List.length_singleton] at hs
    by_cases hlt : s.1 < h.length
    · rw [List.getElem_append_left hlt]
      exact hprev s hlt
    · have hs_eq : s = ⟨h.length, hr⟩ := Fin.ext (show s.1 = h.length by omega)
      subst hs_eq
      simpa using he

section SingleCopyBellman

variable {V Ω : Type*} [Fintype V] [Fintype Ω] [DecidableEq V]

/-- Single-copy unnormalized Bellman-optimal count of outcomes achieving `8 * load < B` at all
vertices after `rem` remaining steps starting from decision history `h`. -/
private noncomputable def bellmanW {m₀ : ℕ} (copyEdge : Ω → Fin m₀ → Sym2 V) (B : ℕ) :
    ℕ → List (Sym2 V × V) → ℕ
  | 0, h =>
    if ∀ v : V, 8 * h.countP (fun p => decide (p.2 = v)) < B then
      (singleConsist copyEdge h).card
    else 0
  | rem + 1, h =>
    ∑ e : Sym2 V,
      Finset.univ.sup (fun x : V =>
        if x ∈ e then bellmanW copyEdge B rem (h ++ [(e, x)]) else 0)

/-- Optimal Bellman endpoint choice `x ∈ e` maximizing `bellmanW copyEdge B rem (h ++ [(e, x)])`. -/
private noncomputable def bellmanChoice {m₀ : ℕ} (copyEdge : Ω → Fin m₀ → Sym2 V) (B : ℕ)
    (rem : ℕ) (h : List (Sym2 V × V)) (e : Sym2 V) : V :=
  let Se : Finset V := Finset.univ.filter fun x => x ∈ e
  have hne : Se.Nonempty := by
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Sym2.mem_mk_left a b⟩⟩
  (Finset.exists_mem_eq_sup Se hne (fun x => bellmanW copyEdge B rem (h ++ [(e, x)]))).choose

private theorem bellmanChoice_mem {m₀ : ℕ} (copyEdge : Ω → Fin m₀ → Sym2 V) (B : ℕ)
    (rem : ℕ) (h : List (Sym2 V × V)) (e : Sym2 V) :
    bellmanChoice copyEdge B rem h e ∈ e := by
  let Se : Finset V := Finset.univ.filter fun x => x ∈ e
  have hne : Se.Nonempty := by
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Sym2.mem_mk_left a b⟩⟩
  have hmem := (Finset.exists_mem_eq_sup Se hne
    (fun x => bellmanW copyEdge B rem (h ++ [(e, x)]))).choose_spec.1
  exact (Finset.mem_filter.mp hmem).2

private theorem bellmanChoice_eq_sup {m₀ : ℕ} (copyEdge : Ω → Fin m₀ → Sym2 V) (B : ℕ)
    (rem : ℕ) (h : List (Sym2 V × V)) (e : Sym2 V) :
    bellmanW copyEdge B rem (h ++ [(e, bellmanChoice copyEdge B rem h e)]) =
      Finset.univ.sup (fun x : V =>
        if x ∈ e then bellmanW copyEdge B rem (h ++ [(e, x)]) else 0) := by
  let Se : Finset V := Finset.univ.filter fun x => x ∈ e
  have hne : Se.Nonempty := by
    induction e using Sym2.ind with
    | _ a b => exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, Sym2.mem_mk_left a b⟩⟩
  have hspec := (Finset.exists_mem_eq_sup Se hne
    (fun x => bellmanW copyEdge B rem (h ++ [(e, x)]))).choose_spec.2
  have hsup_eq : Se.sup (fun x => bellmanW copyEdge B rem (h ++ [(e, x)])) =
      Finset.univ.sup (fun x : V =>
        if x ∈ e then bellmanW copyEdge B rem (h ++ [(e, x)]) else 0) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun x hx => ?_
      have hxe : x ∈ e := (Finset.mem_filter.mp hx).2
      have hle := Finset.le_sup (f := fun y : V =>
        if y ∈ e then bellmanW copyEdge B rem (h ++ [(e, y)]) else 0) (Finset.mem_univ x)
      rwa [ite_eq_left hxe] at hle
    · refine Finset.sup_le fun x _ => ?_
      by_cases hxe : x ∈ e
      · rw [ite_eq_left hxe]
        exact Finset.le_sup (f := fun y => bellmanW copyEdge B rem (h ++ [(e, y)]))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxe⟩)
      · rw [ite_eq_right hxe]; exact Nat.zero_le _
  exact hspec.symm.trans hsup_eq

/-- Running `bellmanChoice` step-by-step on a revealed prefix of length `r ≤ m₀`. -/
private noncomputable def bellmanRunPrefix {m₀ : ℕ} (copyEdge : Ω → Fin m₀ → Sym2 V) (B : ℕ) :
    (r : ℕ) → (Fin r → Sym2 V) → List (Sym2 V × V)
  | 0, _ => []
  | r + 1, pref =>
    let prev := bellmanRunPrefix copyEdge B r (fun s => pref s.castSucc)
    let e := pref (Fin.last r)
    prev ++ [(e, bellmanChoice copyEdge B (m₀ - 1 - r) prev e)]

private theorem bellmanRunPrefix_length {m₀ : ℕ} (copyEdge : Ω → Fin m₀ → Sym2 V) (B : ℕ) :
    ∀ (r : ℕ) (pref : Fin r → Sym2 V), (bellmanRunPrefix copyEdge B r pref).length = r
  | 0, _ => rfl
  | r + 1, pref => by
    simp [bellmanRunPrefix, bellmanRunPrefix_length copyEdge B r]

/-- Optimal single-copy deterministic online algorithm realizing `bellmanW copyEdge B m₀ []`. -/
private noncomputable def bellmanDetAlg {m₀ : ℕ} (copyEdge : Ω → Fin m₀ → Sym2 V) (B : ℕ) :
    DetGraphAlg V m₀ where
  choose t pref :=
    let prev := bellmanRunPrefix copyEdge B t.1 (fun s => pref s.castSucc)
    bellmanChoice copyEdge B (m₀ - 1 - t.1) prev (pref (Fin.last t.1))
  choose_mem t _ := bellmanChoice_mem copyEdge B (m₀ - 1 - t.1) _ _

/-- Continuing `bellmanChoice` for `rem` steps starting from an arbitrary history `h`. -/
private noncomputable def bellmanRunFrom {m₀ : ℕ} (copyEdge : Ω → Fin m₀ → Sym2 V) (B : ℕ) :
    ℕ → List (Sym2 V × V) → Ω → List (Sym2 V × V)
  | 0, h, _ => h
  | rem + 1, h, ω =>
    if hr : h.length < m₀ then
      let e := copyEdge ω ⟨h.length, hr⟩
      bellmanRunFrom copyEdge B rem (h ++ [(e, bellmanChoice copyEdge B rem h e)]) ω
    else h

private theorem bellmanW_eq_card_runFrom [DecidableEq Ω] {m₀ : ℕ}
    (copyEdge : Ω → Fin m₀ → Sym2 V) (B : ℕ) :
    ∀ (rem : ℕ) (h : List (Sym2 V × V)), h.length + rem = m₀ →
      bellmanW copyEdge B rem h =
        (Finset.univ.filter fun ω : Ω =>
          ω ∈ singleConsist copyEdge h ∧
            ∀ v : V,
              8 * (bellmanRunFrom copyEdge B rem h ω).countP (fun p => decide (p.2 = v)) <
                B).card
  | 0, h, _ => by
    dsimp only [bellmanW]
    by_cases hgood : ∀ v : V, 8 * h.countP (fun p => decide (p.2 = v)) < B
    · rw [ite_eq_left hgood]
      congr 1; ext ω; simp [bellmanRunFrom, hgood]
    · rw [ite_eq_right hgood]
      symm
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun ω hω =>
        hgood (Finset.mem_filter.mp hω).2.2)
  | rem + 1, h, hlen => by
    have hr : h.length < m₀ := by omega
    dsimp only [bellmanW]
    have hpart : (Finset.univ.filter fun ω : Ω =>
          ω ∈ singleConsist copyEdge h ∧
            ∀ v : V, 8 * (bellmanRunFrom copyEdge B (rem + 1) h ω).countP
              (fun p => decide (p.2 = v)) < B) =
        Finset.univ.biUnion fun e : Sym2 V =>
          Finset.univ.filter fun ω : Ω =>
            ω ∈ singleConsist copyEdge (h ++ [(e, bellmanChoice copyEdge B rem h e)]) ∧
              ∀ v : V, 8 * (bellmanRunFrom copyEdge B rem
                (h ++ [(e, bellmanChoice copyEdge B rem h e)]) ω).countP
                  (fun p => decide (p.2 = v)) < B := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨hcon, hgood⟩
        refine ⟨copyEdge ω ⟨h.length, hr⟩,
          (singleConsist_append copyEdge h hr _ _ ω).mpr ⟨hcon, rfl⟩, ?_⟩
        dsimp only [bellmanRunFrom] at hgood
        rwa [dite_eq_left hr] at hgood
      · rintro ⟨e, hcon', hgood'⟩
        rcases (singleConsist_append copyEdge h hr _ _ ω).mp hcon' with ⟨hcon, he⟩
        refine ⟨hcon, ?_⟩
        dsimp only [bellmanRunFrom]
        rw [dite_eq_left hr, he]
        exact hgood'
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [← bellmanChoice_eq_sup copyEdge B rem h e]
      exact bellmanW_eq_card_runFrom copyEdge B rem
        (h ++ [(e, bellmanChoice copyEdge B rem h e)]) (by simp; omega)
    · intro e₁ _ e₂ _ hne
      refine Finset.disjoint_filter.mpr fun ω _ h1 h2 => ?_
      have he1 := ((singleConsist_append copyEdge h hr _ _ ω).mp h1.1).2
      have he2 := ((singleConsist_append copyEdge h hr _ _ ω).mp h2.1).2
      exact hne (he1.symm.trans he2)

private theorem bellmanRunFrom_prefix_eq {m₀ : ℕ} (copyEdge : Ω → Fin m₀ → Sym2 V) (B : ℕ)
    (ω : Ω) : ∀ (rem r : ℕ) (hr : r + rem = m₀),
      bellmanRunFrom copyEdge B rem
        (bellmanRunPrefix copyEdge B r (fun s => copyEdge ω ⟨s.1, by omega⟩)) ω =
        bellmanRunPrefix copyEdge B m₀ (copyEdge ω)
  | 0, r, hr => by
    have hrm : r = m₀ := by omega
    subst hrm
    rfl
  | rem + 1, r, hr => by
    have hlt : r < m₀ := by omega
    have hlen :
        (bellmanRunPrefix copyEdge B r (fun s => copyEdge ω ⟨s.1, by omega⟩)).length = r :=
      bellmanRunPrefix_length copyEdge B r _
    dsimp only [bellmanRunFrom]
    rw [dite_eq_left (by omega)]
    have hstep : bellmanRunPrefix copyEdge B r (fun s => copyEdge ω ⟨s.1, by omega⟩) ++
        [(copyEdge ω ⟨(bellmanRunPrefix copyEdge B r
            (fun s => copyEdge ω ⟨s.1, by omega⟩)).length, by omega⟩,
          bellmanChoice copyEdge B rem
            (bellmanRunPrefix copyEdge B r (fun s => copyEdge ω ⟨s.1, by omega⟩))
            (copyEdge ω ⟨(bellmanRunPrefix copyEdge B r
              (fun s => copyEdge ω ⟨s.1, by omega⟩)).length, by omega⟩))] =
        bellmanRunPrefix copyEdge B (r + 1) (fun s => copyEdge ω ⟨s.1, by omega⟩) := by
      have hsub : m₀ - 1 - r = rem := by omega
      dsimp only [bellmanRunPrefix]
      have hfin : (⟨(bellmanRunPrefix copyEdge B r
          (fun s => copyEdge ω ⟨s.1, by omega⟩)).length, by omega⟩ : Fin m₀) = ⟨r, hlt⟩ :=
        Fin.ext hlen
      rw [hfin, hsub]
      rfl
    rw [hstep]
    exact bellmanRunFrom_prefix_eq copyEdge B ω rem (r + 1) (by omega)

private theorem bellmanRunPrefix_eq_ofFn {m₀ : ℕ} (copyEdge : Ω → Fin m₀ → Sym2 V) (B : ℕ)
    (ω : Ω) : ∀ (r : ℕ) (hr : r ≤ m₀),
      bellmanRunPrefix copyEdge B r (fun s => copyEdge ω ⟨s.1, Nat.lt_of_lt_of_le s.2 hr⟩) =
        List.ofFn fun t : Fin r =>
          (copyEdge ω ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩,
           (bellmanDetAlg copyEdge B).choose ⟨t.1, Nat.lt_of_lt_of_le t.2 hr⟩
             (fun s => copyEdge ω ⟨s.1, by omega⟩))
  | 0, _ => rfl
  | r + 1, hr => by
    rw [List.ofFn_succ', List.concat_eq_append]
    dsimp only [bellmanRunPrefix]
    have hpre := bellmanRunPrefix_eq_ofFn copyEdge B ω r (Nat.le_of_succ_le hr)
    exact congrArg (· ++ _) hpre

/-- Realizability of `bellmanW copyEdge B m₀ []` by `bellmanDetAlg copyEdge B`. -/
private theorem bellmanW_top_eq_card_detAlg {m₀ : ℕ} (copyEdge : Ω → Fin m₀ → Sym2 V) (B : ℕ) :
    bellmanW copyEdge B m₀ [] =
      (Finset.univ.filter fun ω : Ω =>
        ∀ v : V, 8 * (List.ofFn fun t : Fin m₀ =>
          (copyEdge ω t, (bellmanDetAlg copyEdge B).choose t
            (fun s => copyEdge ω ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.succ_le_of_lt t.2)⟩))).countP
              (fun p => decide (p.2 = v)) < B).card := by
  classical
  rw [bellmanW_eq_card_runFrom copyEdge B m₀ [] (by simp)]
  congr 1
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcons : ω ∈ singleConsist copyEdge [] := by
    simp [singleConsist]
  have hrun : bellmanRunFrom copyEdge B m₀ [] ω =
      List.ofFn fun t : Fin m₀ =>
        (copyEdge ω t, (bellmanDetAlg copyEdge B).choose t
          (fun s => copyEdge ω ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.succ_le_of_lt t.2)⟩)) := by
    have h1 := bellmanRunFrom_prefix_eq copyEdge B ω m₀ 0 (by omega)
    have h2 := bellmanRunPrefix_eq_ofFn copyEdge B ω m₀ le_rfl
    exact h1.trans h2
  simp [hcons, hrun]

end SingleCopyBellman

/-! ### Joint stream projection and backward induction -/

/-- Generic list identity turning `filterMap (fun a => if P a then some (f a) else none)` into
`(xs.filter (fun a => decide (P a))).map f`. -/
private theorem filterMap_ite_some_eq_map_filter {α β : Type*} (xs : List α)
    (P : α → Prop) [DecidablePred P] (f : α → β) :
    xs.filterMap (fun a => if P a then some (f a) else none) =
      (xs.filter (fun a => decide (P a))).map f := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    by_cases h : P a <;> simp [h, ih]

/-- Filtering elements before mapping cannot increase `List.countP`. -/
private theorem countP_filterMap_ite_le {α β : Type*} (xs : List α)
    (P : α → Prop) [DecidablePred P] (f : α → β) (q : β → Bool) :
    (xs.filterMap (fun a => if P a then some (f a) else none)).countP q ≤
      (xs.map f).countP q := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    by_cases h : P a
    · simp only [List.filterMap_cons, List.map_cons, h, ↓reduceIte, List.countP_cons]
      omega
    · simp only [List.filterMap_cons, List.map_cons, h, ↓reduceIte, List.countP_cons]
      omega

/-- Project a global decision history `H` onto copy `i`'s arrival steps. -/
@[expose] def projHist {V : Type*} {K M : ℕ} (owner : Fin M → Option (Fin K)) (i : Fin K)
    (H : List (Sym2 V × V)) : List (Sym2 V × V) :=
  (List.finRange (min H.length M)).filterMap fun s =>
    if owner ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.min_le_right _ _)⟩ = some i then
      some (H[s.1]'(Nat.lt_of_lt_of_le s.2 (Nat.min_le_left _ _)))
    else none

/-- Projecting a length-`M` global history `H` onto copy `i` cannot increase `countP`. -/
theorem countP_projHist_le {V : Type*} {K M : ℕ} (owner : Fin M → Option (Fin K)) (i : Fin K)
    (H : List (Sym2 V × V)) (hH : H.length = M) (q : Sym2 V × V → Bool) :
    (projHist owner i H).countP q ≤ H.countP q := by
  unfold projHist
  have hlist : (List.finRange (min H.length M)).map
      (fun s : Fin (min H.length M) => H[s.1]'(Nat.lt_of_lt_of_le s.2 (Nat.min_le_left _ _))) =
      H := by
    apply List.ext_getElem
    · simp [hH]
    · intro k hk1 hk2
      simp
  calc (List.filterMap (fun s : Fin (min H.length M) =>
          if owner ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.min_le_right _ _)⟩ = some i then
            some (H[s.1]'(Nat.lt_of_lt_of_le s.2 (Nat.min_le_left _ _)))
          else none) (List.finRange (min H.length M))).countP q
      ≤ ((List.finRange (min H.length M)).map
          (fun s : Fin (min H.length M) =>
            H[s.1]'(Nat.lt_of_lt_of_le s.2 (Nat.min_le_left _ _)))).countP q :=
        countP_filterMap_ite_le _ _ _ q
    _ = H.countP q := by rw [hlist]

private theorem projHist_nil {V : Type*} {K M : ℕ} (owner : Fin M → Option (Fin K)) (i : Fin K) :
    projHist (V := V) owner i [] = [] := by
  simp [projHist]

private theorem projHist_append_eq {V : Type*} {K M : ℕ} (owner : Fin M → Option (Fin K))
    (i : Fin K) (H : List (Sym2 V × V)) (ht : H.length < M) (p : Sym2 V × V) :
    projHist owner i (H ++ [p]) =
      if owner ⟨H.length, ht⟩ = some i then projHist owner i H ++ [p]
      else projHist owner i H := by
  unfold projHist
  have hmin1 : min (H ++ [p]).length M = H.length + 1 := by simp; omega
  have hmin0 : min H.length M = H.length := Nat.min_eq_left (Nat.le_of_lt ht)
  have hrew : ∀ (n : ℕ) (hn : n = min (H ++ [p]).length M),
      (List.finRange (min (H ++ [p]).length M)).filterMap (fun s =>
        if owner ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.min_le_right _ _)⟩ = some i then
          some ((H ++ [p])[s.1]'(Nat.lt_of_lt_of_le s.2 (Nat.min_le_left _ _)))
        else none) =
      (List.finRange n).filterMap (fun s =>
        if owner ⟨s.1, by omega⟩ = some i then
          some ((H ++ [p])[s.1]'(by simp; omega))
        else none) := by
    intro n hn; subst hn; rfl
  have hrew0 : ∀ (n : ℕ) (hn : n = min H.length M),
      (List.finRange (min H.length M)).filterMap (fun s =>
        if owner ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.min_le_right _ _)⟩ = some i then
          some (H[s.1]'(Nat.lt_of_lt_of_le s.2 (Nat.min_le_left _ _)))
        else none) =
      (List.finRange n).filterMap (fun s =>
        if owner ⟨s.1, by omega⟩ = some i then
          some (H[s.1]'(by omega))
        else none) := by
    intro n hn; subst hn; rfl
  rw [hrew (H.length + 1) hmin1.symm, hrew0 H.length hmin0.symm]
  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map]
  have hpref : (List.finRange H.length).filterMap
        ((fun s : Fin (H.length + 1) =>
          if owner ⟨s.1, by omega⟩ = some i then
            some ((H ++ [p])[s.1]'(by simp; omega))
          else none) ∘ Fin.castSucc) =
      (List.finRange H.length).filterMap fun s : Fin H.length =>
        if owner ⟨s.1, by omega⟩ = some i then some (H[s.1]'(by omega)) else none := by
    refine List.filterMap_congr fun s _ => ?_
    simp only [Function.comp_apply, Fin.val_castSucc]
    by_cases ho : owner ⟨s.1, Nat.lt_trans s.2 ht⟩ = some i
    · rw [ite_eq_left ho, ite_eq_left ho, List.getElem_append_left s.2]
    · rw [ite_eq_right ho, ite_eq_right ho]
  rw [hpref]
  simp only [List.filterMap_cons, List.filterMap_nil, Fin.val_last]
  by_cases ho : owner ⟨H.length, ht⟩ = some i
  · rw [ite_eq_left ho, ite_eq_left ho]; simp
  · rw [ite_eq_right ho, ite_eq_right ho]; simp

/-- Number of copy-`i` arrival steps at indices `≥ t`. -/
private def remAt {K M : ℕ} (owner : Fin M → Option (Fin K)) (i : Fin K) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin M => t ≤ s.1 ∧ owner s = some i).card

private theorem remAt_top {K M : ℕ} (owner : Fin M → Option (Fin K)) (i : Fin K) :
    remAt owner i M = 0 := by
  simp only [remAt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _; exact fun h => absurd h.1 (not_le.mpr s.2)

private theorem remAt_step {K M : ℕ} (owner : Fin M → Option (Fin K)) (i : Fin K)
    {t : ℕ} (ht : t < M) :
    remAt owner i t =
      if owner ⟨t, ht⟩ = some i then remAt owner i (t + 1) + 1
      else remAt owner i (t + 1) := by
  unfold remAt
  by_cases ho : owner ⟨t, ht⟩ = some i
  · rw [ite_eq_left ho]
    have hEq : (Finset.univ.filter fun s : Fin M => t ≤ s.1 ∧ owner s = some i) =
        insert ⟨t, ht⟩
          (Finset.univ.filter fun s : Fin M => t + 1 ≤ s.1 ∧ owner s = some i) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hle, hs⟩
        by_cases he : s.1 = t
        · exact Or.inl he
        · exact Or.inr ⟨by omega, hs⟩
      · rintro (rfl | ⟨hle, hs⟩)
        · exact ⟨le_rfl, ho⟩
        · exact ⟨by omega, hs⟩
    have hnot : (⟨t, ht⟩ : Fin M) ∉
        Finset.univ.filter (fun s : Fin M => t + 1 ≤ s.1 ∧ owner s = some i) := by
      simp
    rw [hEq, Finset.card_insert_of_notMem hnot]
  · rw [ite_eq_right ho]
    congr 1; ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hle, hs⟩
      refine ⟨?_, hs⟩
      by_contra hlt
      have heq : s = ⟨t, ht⟩ := Fin.ext (show s.1 = t by omega)
      subst heq
      exact ho hs
    · rintro ⟨hle, hs⟩; exact ⟨by omega, hs⟩

/-- Global outcomes `ω : Fin K → Ω` consistent with the revealed edge prefix of `H`. -/
private def jointConsist {V Ω : Type*} [Fintype Ω] [DecidableEq V] {K M : ℕ}
    (globalEdge : (Fin K → Ω) → Fin M → Sym2 V) (H : List (Sym2 V × V)) : Finset (Fin K → Ω) :=
  Finset.univ.filter fun ω =>
    ∀ (s : Fin M) (hs : s.1 < H.length), globalEdge ω s = (H[s.1]'hs).1

private theorem mem_jointConsist {V Ω : Type*} [Fintype Ω] [DecidableEq V] {K M : ℕ}
    {globalEdge : (Fin K → Ω) → Fin M → Sym2 V} {H : List (Sym2 V × V)} {ω : Fin K → Ω} :
    ω ∈ jointConsist globalEdge H ↔
      ∀ (s : Fin M) (hs : s.1 < H.length), globalEdge ω s = (H[s.1]'hs).1 := by
  simp only [jointConsist, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem jointConsist_append {V Ω : Type*} [Fintype Ω] [DecidableEq V] {K M : ℕ}
    (globalEdge : (Fin K → Ω) → Fin M → Sym2 V)
    (H : List (Sym2 V × V)) (ht : H.length < M) (e : Sym2 V) (x : V) (ω : Fin K → Ω) :
    ω ∈ jointConsist globalEdge (H ++ [(e, x)]) ↔
      ω ∈ jointConsist globalEdge H ∧ globalEdge ω ⟨H.length, ht⟩ = e := by
  simp only [jointConsist, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hall
    refine ⟨fun s hs => ?_, ?_⟩
    · have hs' : s.1 < (H ++ [(e, x)]).length := by simp; omega
      have h1 := hall s hs'
      rwa [List.getElem_append_left hs] at h1
    · have hs' : H.length < (H ++ [(e, x)]).length := by simp
      have h1 := hall ⟨H.length, ht⟩ hs'
      simpa using h1
  · rintro ⟨hprev, he⟩ s hs
    simp only [List.length_append, List.length_singleton] at hs
    by_cases hlt : s.1 < H.length
    · rw [List.getElem_append_left hlt]
      exact hprev s hlt
    · have hEq : s = ⟨H.length, ht⟩ := Fin.ext (show s.1 = H.length by omega)
      subst hEq
      simpa using he

/-- Tail of `A`'s decision trace from global step `t` onwards on stream `globalEdge ω`. -/
@[expose] def jointTail {V Ω : Type*} {K M : ℕ} (globalEdge : (Fin K → Ω) → Fin M → Sym2 V)
    (A : DetGraphAlg V M) (t : ℕ) (ω : Fin K → Ω) : List (Sym2 V × V) :=
  List.ofFn fun j : Fin (M - t) =>
    let s : Fin M := ⟨t + j.1, by omega⟩
    (globalEdge ω s,
     A.choose s (fun r => globalEdge ω ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_of_lt s.2)⟩))

/-- Length of `jointTail globalEdge A t ω`. -/
theorem jointTail_length {V Ω : Type*} {K M : ℕ} (globalEdge : (Fin K → Ω) → Fin M → Sym2 V)
    (A : DetGraphAlg V M) (t : ℕ) (ω : Fin K → Ω) :
    (jointTail globalEdge A t ω).length = M - t := by
  simp [jointTail]

/-- Indexing into `jointTail globalEdge A 0 ω`. -/
theorem jointTail_zero_getElem {V Ω : Type*} {K M : ℕ}
    (globalEdge : (Fin K → Ω) → Fin M → Sym2 V) (A : DetGraphAlg V M) (ω : Fin K → Ω)
    (k : ℕ) (hk : k < (jointTail globalEdge A 0 ω).length) :
    (jointTail globalEdge A 0 ω)[k]'hk =
      let hkM : k < M := by rw [jointTail_length] at hk; omega
      let s : Fin M := ⟨k, hkM⟩
      (globalEdge ω s,
        A.choose s (fun r => globalEdge ω
          ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_of_lt hkM)⟩)) := by
  simp only [jointTail, List.getElem_ofFn]
  have hkM : k < M := by rw [jointTail_length] at hk; omega
  have hch : ∀ (s₁ s₂ : Fin M), s₁.1 = s₂.1 →
      (globalEdge ω s₁,
        A.choose s₁ (fun r => globalEdge ω
          ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_of_lt s₁.2)⟩)) =
      (globalEdge ω s₂,
        A.choose s₂ (fun r => globalEdge ω
          ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_of_lt s₂.2)⟩)) := by
    intro s₁ s₂ h; cases Fin.ext h; rfl
  exact hch _ ⟨k, hkM⟩ (Nat.zero_add k)

private theorem jointTail_eq_cons {V Ω : Type*} {K M : ℕ}
    (globalEdge : (Fin K → Ω) → Fin M → Sym2 V) (A : DetGraphAlg V M)
    {t : ℕ} (ht : t < M) (ω : Fin K → Ω) :
    jointTail globalEdge A t ω =
      (globalEdge ω ⟨t, ht⟩,
       A.choose ⟨t, ht⟩ (fun r => globalEdge ω ⟨r.1, by omega⟩)) ::
        jointTail globalEdge A (t + 1) ω := by
  apply List.ext_getElem
  · simp [jointTail]; omega
  · intro n hn1 hn2
    cases n with
    | zero => simp [jointTail]
    | succ n =>
      simp only [jointTail, List.getElem_ofFn, List.getElem_cons_succ]
      have hchoose : ∀ (s₁ s₂ : Fin M), s₁.1 = s₂.1 →
          (globalEdge ω s₁,
            A.choose s₁ (fun r => globalEdge ω
              ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_of_lt s₁.2)⟩)) =
          (globalEdge ω s₂,
            A.choose s₂ (fun r => globalEdge ω
              ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_of_lt s₂.2)⟩)) := by
        intro s₁ s₂ h
        cases Fin.ext h
        rfl
      exact hchoose _ _ (by dsimp; omega)

/-- **Bellman Backward-Induction Product Theorem**:
for `K` independent finite streams interleaved at fixed global time slots (with constant padding
edges at unowned slots), any joint deterministic online algorithm `A : DetGraphAlg V M` achieves
simultaneous per-copy `8 * load < B` on at most `∏ i, bellmanW (copyEdge i) B m₀ []` joint
outcomes; hence if every single-copy deterministic online algorithm satisfies
`7 * |Good| ≤ 6 * |Ω|`, then `7 ^ K * |JointGood| ≤ 6 ^ K * |Fin K → Ω|`. -/
theorem bellman_product_bound {V Ω : Type*} [Fintype V] [Fintype Ω] [DecidableEq V]
    {K M m₀ B : ℕ}
    (owner : Fin M → Option (Fin K))
    (slot : ∀ i : Fin K, Fin m₀ ≃o {t : Fin M // owner t = some i})
    (padEdge : ∀ t : Fin M, owner t = none → Sym2 V)
    (copyEdge : Fin K → Ω → Fin m₀ → Sym2 V)
    (A : DetGraphAlg V M)
    (hsingle : ∀ (i : Fin K) (B_alg : DetGraphAlg V m₀),
      7 * (Finset.univ.filter fun ω : Ω =>
        ∀ v : V, 8 * (List.ofFn fun r : Fin m₀ =>
          (copyEdge i ω r, B_alg.choose r
            (fun s => copyEdge i ω
              ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.succ_le_of_lt r.2)⟩))).countP
              (fun p => decide (p.2 = v)) < B).card ≤ 6 * Fintype.card Ω) :
    let globalEdge : (Fin K → Ω) → Fin M → Sym2 V := fun ω t =>
      match ho : owner t with
      | none => padEdge t ho
      | some i => copyEdge i (ω i) ((slot i).symm ⟨t, ho⟩)
    7 ^ K * (Finset.univ.filter fun ω : Fin K → Ω =>
      ∀ (i : Fin K) (v : V),
        8 * (projHist owner i (jointTail globalEdge A 0 ω)).countP
          (fun p => decide (p.2 = v)) < B).card ≤
      6 ^ K * Fintype.card (Fin K → Ω) := by
  classical
  intro globalEdge
  have hproj_consist : ∀ (H : List (Sym2 V × V)) (hM : H.length = M) (ω : Fin K → Ω),
      ω ∈ jointConsist globalEdge H →
      ∀ i : Fin K, ω i ∈ singleConsist (copyEdge i) (projHist owner i H) := by
    intro H hM ω hcon i
    have hidx_list : (List.finRange M).filter (fun s : Fin M => decide (owner s = some i)) =
        List.ofFn (fun r : Fin m₀ => (slot i r).1) := by
      have hpw1 :
          ((List.finRange M).filter (fun s : Fin M => decide (owner s = some i))).Pairwise
            (· < ·) := by
        refine List.Pairwise.filter _ ?_
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab; simp [Fin.lt_def, hab]
      have hpw2 : (List.ofFn (fun r : Fin m₀ => (slot i r).1)).Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [List.length_ofFn] at ha hb
        simp only [List.getElem_ofFn]
        exact (slot i).strictMono (show (⟨a, ha⟩ : Fin m₀) < ⟨b, hb⟩ from hab)
      have hmem : ∀ s : Fin M,
          s ∈ (List.finRange M).filter (fun s : Fin M => decide (owner s = some i)) ↔
          s ∈ List.ofFn (fun r : Fin m₀ => (slot i r).1) := by
        intro s
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_ofFn]
        constructor
        · intro ho; exact ⟨(slot i).symm ⟨s, ho⟩, by simp⟩
        · rintro ⟨r, rfl⟩; exact (slot i r).2
      have haux : ∀ (l₁ l₂ : List (Fin M)), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
          (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ _ _ hm
          cases l₂ with
          | nil => rfl
          | cons y _ => exact absurd ((hm y).mpr List.mem_cons_self) List.not_mem_nil
        | cons x xs ih =>
          intro l₂ h1 h2 hm
          cases l₂ with
          | nil => exact absurd ((hm x).mp List.mem_cons_self) List.not_mem_nil
          | cons y ys =>
            have hxy : x = y := by
              rcases List.mem_cons.mp ((hm x).mp List.mem_cons_self) with hxy | hxys
              · exact hxy
              · rcases List.mem_cons.mp ((hm y).mpr List.mem_cons_self) with hyx | hyxs
                · exact hyx.symm
                · exact absurd ((List.pairwise_cons.mp h1).1 y hyxs)
                    (not_lt.mpr ((List.pairwise_cons.mp h2).1 x hxys).le)
            subst hxy
            congr 1
            refine ih ys (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2 fun z => ?_
            have hzx : z ≠ x → (z ∈ xs ↔ z ∈ ys) := fun hne => by
              have hz := hm z
              simp only [List.mem_cons, hne, false_or] at hz
              exact hz
            by_cases hzx' : z = x
            · subst hzx'
              constructor
              · intro hz; exact absurd ((List.pairwise_cons.mp h1).1 z hz) (lt_irrefl _)
              · intro hz; exact absurd ((List.pairwise_cons.mp h2).1 z hz) (lt_irrefl _)
            · exact hzx hzx'
      exact haux _ _ hpw1 hpw2 hmem
    have hproj_eq : projHist owner i H =
        List.ofFn (fun r : Fin m₀ => H[(slot i r).1.1]'(by omega)) := by
      unfold projHist
      have hmin : min H.length M = M := by omega
      have hrew : ∀ (n : ℕ) (hn : n = min H.length M),
          (List.finRange (min H.length M)).filterMap (fun s =>
            if owner ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.min_le_right _ _)⟩ = some i then
              some (H[s.1]'(Nat.lt_of_lt_of_le s.2 (Nat.min_le_left _ _)))
            else none) =
          (List.finRange n).filterMap (fun s =>
            if owner ⟨s.1, by omega⟩ = some i then some (H[s.1]'(by omega)) else none) := by
        intro n hn; subst hn; rfl
      rw [hrew M hmin.symm]
      rw [filterMap_ite_some_eq_map_filter (List.finRange M) (fun s : Fin M => owner s = some i)
        (fun s : Fin M => H[s.1]'(by omega))]
      rw [hidx_list, List.map_ofFn]
      rfl
    simp only [singleConsist, Finset.mem_filter, Finset.mem_univ, true_and]
    intro r hr
    have hr_val : (projHist owner i H)[r.1]'hr = H[(slot i r).1.1]'(by omega) := by
      simp [hproj_eq]
    rw [hr_val]
    have hge := mem_jointConsist.mp hcon (slot i r).1 (by omega)
    have hge' : globalEdge ω (slot i r).1 = copyEdge i (ω i) r := by
      dsimp only [globalEdge]
      split
      · rename_i hnone
        exact absurd (hnone.symm.trans (slot i r).2) (by simp)
      · rename_i j hj
        rcases Option.some.inj (hj.symm.trans (slot i r).2) with rfl
        have hsub : (⟨(slot j r).1, hj⟩ : {t : Fin M // owner t = some j}) = slot j r :=
          Subtype.ext rfl
        rw [hsub, OrderIso.symm_apply_apply]
    exact hge'.symm.trans hge
  have hind : ∀ (k : ℕ) (hk : k ≤ M) (H : List (Sym2 V × V)), H.length = M - k →
      (Finset.univ.filter fun ω : Fin K → Ω =>
        ω ∈ jointConsist globalEdge H ∧
          ∀ (i : Fin K) (v : V),
            8 * (projHist owner i (H ++ jointTail globalEdge A (M - k) ω)).countP
              (fun p => decide (p.2 = v)) < B).card ≤
      ∏ i : Fin K, bellmanW (copyEdge i) B (remAt owner i (M - k)) (projHist owner i H) := by
    intro k
    induction k with
    | zero =>
      intro _ H hlen
      have hM : H.length = M := by omega
      have htail : ∀ ω, jointTail globalEdge A M ω = [] := fun ω => by
        unfold jointTail
        simp
      simp_rw [Nat.sub_zero, remAt_top, htail, List.append_nil]
      by_cases hall : ∀ (i : Fin K) (v : V),
          8 * (projHist owner i H).countP (fun p => decide (p.2 = v)) < B
      · have hprod : ∏ i : Fin K, bellmanW (copyEdge i) B 0 (projHist owner i H) =
            ∏ i : Fin K, (singleConsist (copyEdge i) (projHist owner i H)).card := by
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp only [bellmanW]
          exact ite_eq_left (hall i)
        rw [hprod, ← Fintype.card_piFinset]
        refine Finset.card_le_card fun ω hω => ?_
        rw [Fintype.mem_piFinset]
        exact hproj_consist H hM ω (Finset.mem_filter.mp hω).2.1
      · have hemp : (Finset.univ.filter fun ω : Fin K → Ω =>
            ω ∈ jointConsist globalEdge H ∧
              ∀ (i : Fin K) (v : V),
                8 * (projHist owner i H).countP (fun p => decide (p.2 = v)) < B) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ω _; exact fun hc => hall hc.2
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
    | succ k ih =>
      intro hk H hlen
      set t := M - (k + 1) with ht_def
      have ht : t < M := by omega
      have ht1 : M - k = t + 1 := by omega
      let prefH (e : Sym2 V) : Fin (t + 1) → Sym2 V := fun r =>
        if hlt : r.1 < t then (H[r.1]'(by omega)).1 else e
      let xOf (e : Sym2 V) : V := A.choose ⟨t, ht⟩ (prefH e)
      have hxOf_mem : ∀ e : Sym2 V, xOf e ∈ e := fun e => by
        have hv := A.choose_mem ⟨t, ht⟩ (prefH e)
        have hlast : prefH e ⟨t, Nat.lt_succ_self t⟩ = e := by
          dsimp only [prefH]; exact dite_eq_right (lt_irrefl t)
        rwa [hlast] at hv
      have hchoice_eq : ∀ (ω : Fin K → Ω), ω ∈ jointConsist globalEdge H →
          A.choose ⟨t, ht⟩ (fun r => globalEdge ω ⟨r.1, by omega⟩) =
            xOf (globalEdge ω ⟨t, ht⟩) := fun ω hcon => by
        dsimp only [xOf]
        congr 1
        funext r
        dsimp only [prefH]
        by_cases hlt : r.1 < t
        · rw [dite_eq_left hlt]
          exact mem_jointConsist.mp hcon ⟨r.1, by omega⟩ (show r.1 < H.length by omega)
        · rw [dite_eq_right hlt]
          congr 1; exact Fin.ext (show r.1 = t by omega)
      cases ho : owner ⟨t, ht⟩ with
      | none =>
        let ePad : Sym2 V := padEdge ⟨t, ht⟩ ho
        let H' : List (Sym2 V × V) := H ++ [(ePad, xOf ePad)]
        have hstep_sub : (Finset.univ.filter fun ω : Fin K → Ω =>
              ω ∈ jointConsist globalEdge H ∧
                ∀ (i : Fin K) (v : V),
                  8 * (projHist owner i (H ++ jointTail globalEdge A t ω)).countP
                    (fun p => decide (p.2 = v)) < B) ⊆
            Finset.univ.filter fun ω : Fin K → Ω =>
              ω ∈ jointConsist globalEdge H' ∧
                ∀ (i : Fin K) (v : V),
                  8 * (projHist owner i (H' ++ jointTail globalEdge A (M - k) ω)).countP
                    (fun p => decide (p.2 = v)) < B := by
          intro ω hω
          obtain ⟨hcon, hgood⟩ := (Finset.mem_filter.mp hω).2
          have hge : globalEdge ω ⟨t, ht⟩ = ePad := by
            dsimp only [globalEdge, ePad]
            split
            · rfl
            · rename_i i' hi'
              exact absurd (ho.symm.trans hi') (by simp)
          have hcon' : ω ∈ jointConsist globalEdge H' :=
            (jointConsist_append globalEdge H (by omega) ePad (xOf ePad) ω).mpr
              ⟨hcon, by
                have hfin : (⟨H.length, by omega⟩ : Fin M) = ⟨t, ht⟩ :=
                  Fin.ext (show H.length = t by omega)
                rw [hfin]; exact hge⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hcon', ?_⟩
          intro i v
          have hlist : H ++ jointTail globalEdge A t ω =
              H' ++ jointTail globalEdge A (M - k) ω := by
            rw [jointTail_eq_cons globalEdge A ht ω, hchoice_eq ω hcon, hge, ht1]
            simp [H']
          rw [← hlist]
          exact hgood i v
        have hih := ih (by omega) H' (by simp [H']; omega)
        refine (Finset.card_le_card hstep_sub).trans (hih.trans_eq ?_)
        refine Finset.prod_congr rfl fun i _ => ?_
        have hne : owner ⟨t, ht⟩ ≠ some i := by rw [ho]; simp
        have hrem : remAt owner i t = remAt owner i (M - k) := by
          rw [remAt_step owner i ht, ite_eq_right hne, ht1]
        have hph : projHist owner i H' = projHist owner i H := by
          dsimp only [H']
          rw [projHist_append_eq owner i H (by omega)]
          have hfin : (⟨H.length, by omega⟩ : Fin M) = ⟨t, ht⟩ :=
            Fin.ext (show H.length = t by omega)
          rw [hfin]
          exact ite_eq_right hne
        rw [hrem, hph]
      | some i₀ =>
        have hpart : (Finset.univ.filter fun ω : Fin K → Ω =>
              ω ∈ jointConsist globalEdge H ∧
                ∀ (i : Fin K) (v : V),
                  8 * (projHist owner i (H ++ jointTail globalEdge A t ω)).countP
                    (fun p => decide (p.2 = v)) < B) ⊆
            Finset.univ.biUnion fun e : Sym2 V =>
              Finset.univ.filter fun ω : Fin K → Ω =>
                ω ∈ jointConsist globalEdge (H ++ [(e, xOf e)]) ∧
                  ∀ (i : Fin K) (v : V),
                    8 * (projHist owner i
                      ((H ++ [(e, xOf e)]) ++ jointTail globalEdge A (M - k) ω)).countP
                        (fun p => decide (p.2 = v)) < B := by
          intro ω hω
          obtain ⟨hcon, hgood⟩ := (Finset.mem_filter.mp hω).2
          let e := globalEdge ω ⟨t, ht⟩
          refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e,
            Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ?_, ?_⟩⟩
          · refine (jointConsist_append globalEdge H (by omega) e (xOf e) ω).mpr ⟨hcon, ?_⟩
            dsimp only [e]
            congr 1; exact Fin.ext (show H.length = t by omega)
          · intro i v
            have hlist : H ++ jointTail globalEdge A t ω =
                (H ++ [(e, xOf e)]) ++ jointTail globalEdge A (M - k) ω := by
              rw [jointTail_eq_cons globalEdge A ht ω, hchoice_eq ω hcon, ht1]
              simp [e]
            rw [← hlist]
            exact hgood i v
        have hsum_le : (Finset.univ.filter fun ω : Fin K → Ω =>
              ω ∈ jointConsist globalEdge H ∧
                ∀ (i : Fin K) (v : V),
                  8 * (projHist owner i (H ++ jointTail globalEdge A t ω)).countP
                    (fun p => decide (p.2 = v)) < B).card ≤
            ∑ e : Sym2 V,
              ∏ i : Fin K, bellmanW (copyEdge i) B (remAt owner i (M - k))
                (projHist owner i (H ++ [(e, xOf e)])) := by
          refine (Finset.card_le_card hpart).trans (Finset.card_biUnion_le.trans ?_)
          exact Finset.sum_le_sum fun e _ => ih (by omega) (H ++ [(e, xOf e)]) (by simp; omega)
        have hrem_i0 : remAt owner i₀ t = remAt owner i₀ (M - k) + 1 := by
          rw [remAt_step owner i₀ ht, ite_eq_left ho, ht1]
        have hrem_ne : ∀ j : Fin K, j ≠ i₀ → remAt owner j t = remAt owner j (M - k) :=
          fun j hne => by
            have hne' : owner ⟨t, ht⟩ ≠ some j := by
              rw [ho]; exact fun h => hne (Option.some.inj h).symm
            rw [remAt_step owner j ht, ite_eq_right hne', ht1]
        have hfin_Ht : (⟨H.length, by omega⟩ : Fin M) = ⟨t, ht⟩ :=
          Fin.ext (show H.length = t by omega)
        have hph_i0 : ∀ e : Sym2 V,
            projHist owner i₀ (H ++ [(e, xOf e)]) = projHist owner i₀ H ++ [(e, xOf e)] :=
          fun e => by
            rw [projHist_append_eq owner i₀ H (by omega), hfin_Ht]
            exact ite_eq_left ho
        have hph_ne : ∀ (e : Sym2 V) (j : Fin K), j ≠ i₀ →
            projHist owner j (H ++ [(e, xOf e)]) = projHist owner j H :=
          fun e j hne => by
            rw [projHist_append_eq owner j H (by omega), hfin_Ht]
            have hne' : owner ⟨t, ht⟩ ≠ some j := by
              rw [ho]; exact fun h => hne (Option.some.inj h).symm
            exact ite_eq_right hne'
        let restProd : ℕ :=
          ∏ j ∈ Finset.univ.erase i₀,
            bellmanW (copyEdge j) B (remAt owner j t) (projHist owner j H)
        have hterm : ∀ e : Sym2 V,
            ∏ i : Fin K, bellmanW (copyEdge i) B (remAt owner i (M - k))
                (projHist owner i (H ++ [(e, xOf e)])) ≤
              (Finset.univ.sup fun x : V =>
                if x ∈ e then
                  bellmanW (copyEdge i₀) B (remAt owner i₀ (M - k))
                    (projHist owner i₀ H ++ [(e, x)])
                else 0) * restProd := by
          intro e
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          have herase : ∏ j ∈ Finset.univ.erase i₀,
                bellmanW (copyEdge j) B (remAt owner j (M - k))
                  (projHist owner j (H ++ [(e, xOf e)])) = restProd := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hne := (Finset.mem_erase.mp hj).1
            rw [← hrem_ne j hne, hph_ne e j hne]
          rw [herase, hph_i0 e]
          refine Nat.mul_le_mul_right restProd ?_
          have hsup := Finset.le_sup (f := fun x : V =>
            if x ∈ e then
              bellmanW (copyEdge i₀) B (remAt owner i₀ (M - k))
                (projHist owner i₀ H ++ [(e, x)])
            else 0) (Finset.mem_univ (xOf e))
          rwa [ite_eq_left (hxOf_mem e)] at hsup
        calc _ ≤ ∑ e : Sym2 V,
              (Finset.univ.sup fun x : V =>
                if x ∈ e then
                  bellmanW (copyEdge i₀) B (remAt owner i₀ (M - k))
                    (projHist owner i₀ H ++ [(e, x)])
                else 0) * restProd := hsum_le.trans (Finset.sum_le_sum fun e _ => hterm e)
          _ = bellmanW (copyEdge i₀) B (remAt owner i₀ t) (projHist owner i₀ H) * restProd := by
              rw [← Finset.sum_mul, hrem_i0]; rfl
          _ = ∏ i : Fin K, bellmanW (copyEdge i) B (remAt owner i t) (projHist owner i H) :=
              Finset.mul_prod_erase Finset.univ
                (fun i => bellmanW (copyEdge i) B (remAt owner i t) (projHist owner i H))
                (Finset.mem_univ i₀)
  have htop := hind M le_rfl [] (by simp)
  simp only [Nat.sub_self, List.nil_append, projHist_nil] at htop
  have hcons_all : ∀ ω : Fin K → Ω, ω ∈ jointConsist globalEdge [] := fun ω => by
    simp [jointConsist]
  have hfilt_eq : (Finset.univ.filter fun ω : Fin K → Ω =>
        ω ∈ jointConsist globalEdge [] ∧
          ∀ (i : Fin K) (v : V),
            8 * (projHist owner i (jointTail globalEdge A 0 ω)).countP
              (fun p => decide (p.2 = v)) < B) =
      Finset.univ.filter fun ω : Fin K → Ω =>
        ∀ (i : Fin K) (v : V),
          8 * (projHist owner i (jointTail globalEdge A 0 ω)).countP
            (fun p => decide (p.2 = v)) < B := by
    ext ω; simp [hcons_all]
  rw [hfilt_eq] at htop
  have hrem0 : ∀ i : Fin K, remAt owner i 0 = m₀ := fun i => by
    unfold remAt
    have hcard_eq : (Finset.univ.filter fun s : Fin M => 0 ≤ s.1 ∧ owner s = some i).card =
        Fintype.card {s : Fin M // owner s = some i} := by
      rw [Fintype.card_subtype]
      refine congrArg Finset.card ?_
      ext s; simp
    rw [hcard_eq, Fintype.card_congr (slot i).toEquiv.symm, Fintype.card_fin]
  have hmul : 7 ^ K * (∏ i : Fin K, bellmanW (copyEdge i) B m₀ []) ≤
      6 ^ K * Fintype.card (Fin K → Ω) := by
    have h7 : 7 ^ K = ∏ _i : Fin K, 7 := by simp
    have h6 : 6 ^ K * Fintype.card (Fin K → Ω) = ∏ _i : Fin K, (6 * Fintype.card Ω) := by
      rw [Fintype.card_fun, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        mul_pow]
    rw [h7, h6, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i _ => ?_
    rw [bellmanW_top_eq_card_detAlg (copyEdge i) B]
    exact hsingle i (bellmanDetAlg (copyEdge i) B)
  calc 7 ^ K * (Finset.univ.filter fun ω : Fin K → Ω =>
          ∀ (i : Fin K) (v : V),
            8 * (projHist owner i (jointTail globalEdge A 0 ω)).countP
              (fun p => decide (p.2 = v)) < B).card
      ≤ 7 ^ K * ∏ i : Fin K, bellmanW (copyEdge i) B (remAt owner i 0) [] :=
        Nat.mul_le_mul_left _ htop
    _ = 7 ^ K * ∏ i : Fin K, bellmanW (copyEdge i) B m₀ [] := by
        congr 1; exact Finset.prod_congr rfl fun i _ => by rw [hrem0 i]
    _ ≤ 6 ^ K * Fintype.card (Fin K → Ω) := hmul

end

end Papers.arxiv_2405_07949
