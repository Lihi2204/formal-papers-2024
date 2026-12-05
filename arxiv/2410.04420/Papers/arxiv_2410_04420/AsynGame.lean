module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Adsul, Nehul Jain,
   "Non-deterministic asynchronous automata games and their undecidability", arXiv:2410.04420,
   https://arxiv.org/abs/2410.04420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04420.ATS

import Mathlib.Order.Zorn
import Mathlib.Tactic.Basic

/-!
# Deterministic Asynchronous Automata and Asynchronous Games

Formalization of asynchronous games (`main.tex:701-731`) from Bharat Adsul and Nehul Jain,
"Non-deterministic asynchronous automata games and their undecidability" (`arXiv:2410.04420`).

## Main definitions

* `Papers.arxiv_2410_04420.DAA`: deterministic asynchronous automaton
  `B = ({S_i}_{i ∈ P}, {δ_a}_{a ∈ Σ})` with unique trace-determined states `runTrace`
  (`main.tex:703`).
* `Papers.arxiv_2410_04420.AsynGame`: asynchronous game `(B, s_0, isEnv, Win)` partitioning
  `Σ` into controllable (`Σ^sys`) and uncontrollable (`Σ^env`) actions (`main.tex:701-725`).
* `Papers.arxiv_2410_04420.AsynStrategy`: distributed strategy `{σ_i}_{i ∈ P}` mapping each
  process's `i`-view to a set of allowed local actions (`main.tex:720-725`), with trace
  consistency `IsConsistent`, conforming plays `Conforms`, and maximal plays
  `IsMaximalConforming`.
* `Papers.arxiv_2410_04420.AsynGame.stateBased` and `AsynGame.deadlockFreeSafety`: state-based
  and deadlock-free global safety winning conditions (`main.tex:734, 799`).

## Main results

* `Papers.arxiv_2410_04420.DAA.runTrace_mul_of`: deterministic trace transition law.
* `Papers.arxiv_2410_04420.FinTrace.le_mul_of_cases`: one-step Levi lemma for finite traces.
* `Papers.arxiv_2410_04420.AsynStrategy.isConsistent_down_closed`: prefix closure of
  strategy-consistent finite traces.
* `Papers.arxiv_2410_04420.AsynStrategy.exists_maximal_conforming_of_consistent`: Zorn
  extension of any consistent finite trace to a maximal conforming play.
-/

public section

namespace Papers.arxiv_2410_04420

universe u v w

/-! ### Helper Trace Lemmas (One-Step Levi Lemma) -/

section TraceHelpers

variable {P : Type u} {Act : Type v} {L : DistAlphabet P Act}

theorem count_proj_eq_count {p : P} {a : Act} (hp : p ∈ L.loc a) (t : FinTrace L)
    [DecidableEq Act] : (FinTrace.proj p t).count a = FinTrace.count a t := by
  obtain ⟨w, rfl⟩ := FinTrace.exists_ofList t
  rw [FinTrace.proj_ofList, FinTrace.count_ofList]
  induction w with
  | nil => rw [FinTrace.projList_nil]
  | cons b w ih =>
    by_cases hba : b = a
    · subst hba
      rw [FinTrace.projList_cons_mem hp, List.count_cons_self, List.count_cons_self, ih]
    · by_cases hbp : p ∈ L.loc b
      · rw [FinTrace.projList_cons_mem hbp, List.count_cons_of_ne hba,
          List.count_cons_of_ne hba, ih]
      · rw [FinTrace.projList_cons_not_mem hbp, List.count_cons_of_ne hba, ih]

private theorem list_prefix_concat_cases {α : Type*} {l₁ l₂ : List α} {a : α}
    (h : l₁ <+: l₂ ++ [a]) : l₁ <+: l₂ ∨ l₁ = l₂ ++ [a] := by
  obtain ⟨r, hr⟩ := h
  cases r using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at hr
    exact Or.inr hr
  | append_singleton r' x =>
    rw [← List.append_assoc] at hr
    have h1 := List.append_inj_left' hr rfl
    exact Or.inl ⟨r', h1⟩

private theorem list_count_le_of_prefix {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (h : l₁ <+: l₂) (a : α) : l₁.count a ≤ l₂.count a := by
  obtain ⟨r, rfl⟩ := h
  rw [List.count_append]
  exact Nat.le_add_right _ _

private theorem ofList_comm_right {a : Act} :
    ∀ {y : List Act}, (∀ b ∈ y, L.Indep a b) →
      FinTrace.of (L := L) a * FinTrace.ofList y = FinTrace.ofList y * FinTrace.of a
  | [], _ => by rw [FinTrace.ofList_nil, mul_one, one_mul]
  | b :: y, h => by
    have hab : L.Indep a b := h b List.mem_cons_self
    have ih := ofList_comm_right (a := a) (y := y) fun c hc => h c (List.mem_cons_of_mem b hc)
    rw [FinTrace.ofList_cons, ← mul_assoc, FinTrace.of_mul_of_comm hab, mul_assoc, ih, mul_assoc]

private theorem exists_mul_of_proj_ends_with {a : Act} {u : FinTrace L}
    (h : ∀ i : P, i ∈ L.loc a → ∃ l : List Act, FinTrace.proj i u = l ++ [a]) :
    ∃ u₀ : FinTrace L, u = u₀ * FinTrace.of a := by
  obtain ⟨w, rfl⟩ := FinTrace.exists_ofList u
  have hw : ∀ i : P, i ∈ L.loc a → ∃ l : List Act, FinTrace.projList L i w = l ++ [a] := by
    intro i hi
    simpa only [FinTrace.proj_ofList] using h i hi
  obtain ⟨p₀, hp₀⟩ := L.loc_nonempty a
  have ha_mem : a ∈ w := by
    obtain ⟨l, hl⟩ := hw p₀ hp₀
    have hmem : a ∈ FinTrace.projList L p₀ w := by rw [hl]; simp
    have haux : ∀ w' : List Act, a ∈ FinTrace.projList L p₀ w' → a ∈ w' := by
      intro w'
      induction w' with
      | nil => rw [FinTrace.projList_nil]; simp
      | cons b w' ih =>
        by_cases hbp : p₀ ∈ L.loc b
        · rw [FinTrace.projList_cons_mem hbp]
          intro h1
          rcases List.mem_cons.1 h1 with rfl | h2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem b (ih h2)
        · rw [FinTrace.projList_cons_not_mem hbp]
          exact fun h1 => List.mem_cons_of_mem b (ih h1)
    exact haux w hmem
  have hsplit : ∀ w' : List Act,
      (∀ i : P, i ∈ L.loc a → ∃ l : List Act, FinTrace.projList L i w' = l ++ [a]) →
      a ∈ w' → ∃ x y : List Act, w' = x ++ a :: y ∧ ∀ b ∈ y, L.Indep a b := by
    intro w'
    induction w' using List.reverseRecOn with
    | nil => intro _ h1; simp at h1
    | append_singleton w' b ih =>
      intro hproj hmem
      by_cases hba : b = a
      · subst hba
        exact ⟨w', [], rfl, fun _ hc => by simp at hc⟩
      · have hind : L.Indep a b := by
          rw [DistAlphabet.indep_iff]
          intro p hpa hpb
          obtain ⟨l, hl⟩ := hproj p hpa
          rw [FinTrace.projList_append, FinTrace.projList_cons_mem hpb,
            FinTrace.projList_nil] at hl
          have hlast := List.append_inj_right' hl rfl
          exact hba (List.cons.inj hlast).1
        have hproj' : ∀ i : P, i ∈ L.loc a →
            ∃ l : List Act, FinTrace.projList L i w' = l ++ [a] := by
          intro i hia
          have hib : i ∉ L.loc b := (L.indep_iff a b).1 hind i hia
          obtain ⟨l, hl⟩ := hproj i hia
          rw [FinTrace.projList_append, FinTrace.projList_cons_not_mem hib,
            FinTrace.projList_nil, List.append_nil] at hl
          exact ⟨l, hl⟩
        have hmem' : a ∈ w' := by
          rcases List.mem_append.1 hmem with h1 | h2
          · exact h1
          · exact absurd (List.mem_singleton.1 h2).symm hba
        obtain ⟨x, y, hx, hy⟩ := ih hproj' hmem'
        refine ⟨x, y ++ [b], ?_, ?_⟩
        · rw [hx, List.append_assoc, List.cons_append]
        · intro c hc
          rcases List.mem_append.1 hc with hcy | hcb
          · exact hy c hcy
          · rw [List.mem_singleton.1 hcb]
            exact hind
  obtain ⟨x, y, rfl, hy⟩ := hsplit w hw ha_mem
  refine ⟨FinTrace.ofList (x ++ y), ?_⟩
  rw [FinTrace.ofList_append, FinTrace.ofList_cons, FinTrace.ofList_append, mul_assoc,
    ofList_comm_right hy, ← mul_assoc]

/-- One-step Levi lemma for finite traces: any prefix `u ≤ v * a` either satisfies `u ≤ v` or
factors as `u = u₀ * a` with `u₀ ≤ v` agreeing with `v` on every process in `loc(a)`. -/
theorem FinTrace.le_mul_of_cases {u v : FinTrace L} {a : Act} (hle : u ≤ v * FinTrace.of a) :
    u ≤ v ∨ ∃ u₀ : FinTrace L,
      u = u₀ * FinTrace.of a ∧ u₀ ≤ v ∧
      ∀ i : P, i ∈ L.loc a → FinTrace.proj i u₀ = FinTrace.proj i v := by
  classical
  by_cases huv : u ≤ v
  · exact Or.inl huv
  · right
    have hproj_le : ∀ p : P, FinTrace.proj p u <+: FinTrace.proj p (v * FinTrace.of a) :=
      FinTrace.le_iff_proj.1 hle
    have hex_i₀ : ∃ i₀ : P, ¬ (FinTrace.proj i₀ u <+: FinTrace.proj i₀ v) := by
      by_contra hall
      push Not at hall
      exact huv (FinTrace.le_iff_proj.2 hall)
    obtain ⟨i₀, hi₀⟩ := hex_i₀
    have hi₀_loc : i₀ ∈ L.loc a := by
      by_contra hnot
      have h1 := hproj_le i₀
      rw [FinTrace.proj_mul, FinTrace.proj_of_not_mem hnot, List.append_nil] at h1
      exact hi₀ h1
    have hi₀_eq : FinTrace.proj i₀ u = FinTrace.proj i₀ v ++ [a] := by
      have h1 := hproj_le i₀
      rw [FinTrace.proj_mul, FinTrace.proj_of_mem hi₀_loc] at h1
      exact (list_prefix_concat_cases h1).resolve_left hi₀
    have hcount_u : FinTrace.count a u = FinTrace.count a v + 1 := by
      rw [← count_proj_eq_count hi₀_loc u, hi₀_eq, List.count_append, List.count_singleton_self,
        count_proj_eq_count hi₀_loc v]
    have hall_eq : ∀ i : P, i ∈ L.loc a → FinTrace.proj i u = FinTrace.proj i v ++ [a] := by
      intro i hi
      have h1 := hproj_le i
      rw [FinTrace.proj_mul, FinTrace.proj_of_mem hi] at h1
      rcases list_prefix_concat_cases h1 with hpref | heq
      · have hc := list_count_le_of_prefix hpref a
        rw [count_proj_eq_count hi u, count_proj_eq_count hi v, hcount_u] at hc
        omega
      · exact heq
    obtain ⟨u₀, hu₀⟩ := exists_mul_of_proj_ends_with fun i hi => ⟨FinTrace.proj i v, hall_eq i hi⟩
    refine ⟨u₀, hu₀, ?_, ?_⟩
    · rw [FinTrace.le_iff_proj]
      intro p
      by_cases hp : p ∈ L.loc a
      · have h1 := hall_eq p hp
        rw [hu₀, FinTrace.proj_mul, FinTrace.proj_of_mem hp] at h1
        rw [List.append_cancel_right h1]
      · have h1 := hproj_le p
        rw [hu₀, FinTrace.proj_mul, FinTrace.proj_of_not_mem hp, List.append_nil,
          FinTrace.proj_mul, FinTrace.proj_of_not_mem hp, List.append_nil] at h1
        exact h1
    · intro i hi
      have h1 := hall_eq i hi
      rw [hu₀, FinTrace.proj_mul, FinTrace.proj_of_mem hi] at h1
      exact List.append_cancel_right h1

end TraceHelpers

/-! ### Deterministic Asynchronous Automata (`main.tex:703`) -/

/-- A deterministic asynchronous automaton (DAA) `B = ({S_i}_{i ∈ P}, {δ_a}_{a ∈ Σ})`
(`main.tex:703`). -/
structure DAA {P : Type u} {Act : Type v} (L : DistAlphabet P Act) where
  /-- Finite nonempty local state sets `S_p`. -/
  LocalState : P → Type w
  /-- Every process has at least one local state. -/
  nonempty_local : ∀ p : P, Nonempty (LocalState p)
  /-- Partial deterministic local transition function `δ_a : S_a ⇀ S_a`. -/
  delta : (a : Act) → (∀ i : L.loc a, LocalState i.1) → Option (∀ i : L.loc a, LocalState i.1)

namespace DAA

variable {P : Type u} {Act : Type v} {L : DistAlphabet P Act} (B : DAA.{u, v, w} L)

/-- Global states `S_P` of `B`. -/
abbrev GlobalState : Type (max u w) :=
  ∀ p : P, B.LocalState p

/-- Local `a`-states `S_a` of `B`. -/
abbrev ActState (a : Act) : Type (max u w) :=
  ∀ i : L.loc a, B.LocalState i.1

/-- Restriction of a global state to `loc(a)`. -/
def restrictAct (a : Act) (s : B.GlobalState) : B.ActState a :=
  fun i => s i.1

@[simp]
theorem restrictAct_apply (a : Act) (s : B.GlobalState) (i : L.loc a) :
    B.restrictAct a s i = s i.1 := by
  rfl

/-- Global deterministic transition function `s ↦ δ̂_a(s)`. -/
noncomputable def globalStep (a : Act) (s : B.GlobalState) : Option B.GlobalState := by
  classical
  exact match B.delta a (B.restrictAct a s) with
  | none => none
  | some t' => some fun p => if hp : p ∈ L.loc a then t' ⟨p, hp⟩ else s p

theorem globalStep_eq_some_iff {a : Act} {s s' : B.GlobalState} :
    B.globalStep a s = some s' ↔
      ∃ t' : B.ActState a, B.delta a (B.restrictAct a s) = some t' ∧
        (∀ i : L.loc a, s' i.1 = t' i) ∧
        (∀ p : P, p ∉ L.loc a → s' p = s p) := by
  classical
  constructor
  · intro h
    simp only [globalStep] at h
    cases hδ : B.delta a (B.restrictAct a s) with
    | none => rw [hδ] at h; cases h
    | some t' =>
      rw [hδ] at h
      have hs' := Option.some.inj h
      subst hs'
      refine ⟨t', rfl, ?_, ?_⟩
      · intro ⟨p, hp⟩; simp only [hp, ↓reduceDIte]
      · intro p hp; simp only [hp, ↓reduceDIte]
  · rintro ⟨t', hδ, hloc, hother⟩
    simp only [globalStep, hδ]
    congr 1
    funext p
    by_cases hp : p ∈ L.loc a
    · simp only [hp, ↓reduceDIte]
      exact (hloc ⟨p, hp⟩).symm
    · simp only [hp, ↓reduceDIte]
      exact (hother p hp).symm

/-- Action `a` is enabled in `B` at global state `s`. -/
def enabled (s : B.GlobalState) (a : Act) : Prop :=
  (B.delta a (B.restrictAct a s)).isSome

theorem enabled_iff_exists_globalStep (s : B.GlobalState) (a : Act) :
    B.enabled s a ↔ ∃ s', B.globalStep a s = some s' := by
  classical
  constructor
  · intro h
    simp only [enabled, Option.isSome_iff_exists] at h
    obtain ⟨t', ht'⟩ := h
    exact ⟨fun p => if hp : p ∈ L.loc a then t' ⟨p, hp⟩ else s p,
      (globalStep_eq_some_iff B).2 ⟨t', ht', fun ⟨p, hp⟩ => by simp [hp],
        fun p hp => by simp [hp]⟩⟩
  · rintro ⟨s', hs'⟩
    obtain ⟨t', ht', _, _⟩ := (globalStep_eq_some_iff B).1 hs'
    simp only [enabled, ht', Option.isSome_some]

/-- Action `a` is locally enabled at local state `s_i` of process `i` (`main.tex:766`). -/
def locallyEnabled (i : P) (si : B.LocalState i) (a : Act) : Prop :=
  ∃ (hi : i ∈ L.loc a) (sa : B.ActState a), sa ⟨i, hi⟩ = si ∧ (B.delta a sa).isSome

theorem locallyEnabled_iff (i : P) (si : B.LocalState i) (a : Act) :
    B.locallyEnabled i si a ↔
      ∃ (hi : i ∈ L.loc a) (sa : B.ActState a), sa ⟨i, hi⟩ = si ∧ (B.delta a sa).isSome :=
  Iff.rfl

theorem locallyEnabled_of_enabled {s : B.GlobalState} {a : Act} {i : P}
    (hen : B.enabled s a) (hi : i ∈ L.loc a) : B.locallyEnabled i (s i) a :=
  ⟨hi, B.restrictAct a s, rfl, hen⟩

/-- Independent deterministic transitions commute. -/
theorem globalStep_comm {a b : Act} (hab : L.Indep a b) (s : B.GlobalState) :
    (B.globalStep a s).bind (B.globalStep b) = (B.globalStep b s).bind (B.globalStep a) := by
  classical
  cases ha : B.delta a (B.restrictAct a s) with
  | none =>
    have hga : B.globalStep a s = none := by simp only [globalStep, ha]
    rw [hga]; change none = _
    cases hb : B.delta b (B.restrictAct b s) with
    | none =>
      have hgb : B.globalStep b s = none := by simp only [globalStep, hb]
      rw [hgb]; rfl
    | some tb =>
      let sb : B.GlobalState := fun p => if hp : p ∈ L.loc b then tb ⟨p, hp⟩ else s p
      have hgb : B.globalStep b s = some sb :=
        (globalStep_eq_some_iff B).2 ⟨tb, hb, fun ⟨p, hp⟩ => by simp [sb, hp],
          fun p hp => by simp [sb, hp]⟩
      rw [hgb]; change none = B.globalStep a sb
      have hres : B.restrictAct a sb = B.restrictAct a s := by
        funext ⟨p, hp⟩
        have hnb : p ∉ L.loc b := (L.indep_iff a b).1 hab p hp
        simp [sb, hnb]
      simp only [globalStep, hres, ha]
  | some ta =>
    let sa : B.GlobalState := fun p => if hp : p ∈ L.loc a then ta ⟨p, hp⟩ else s p
    have hga : B.globalStep a s = some sa :=
      (globalStep_eq_some_iff B).2 ⟨ta, ha, fun ⟨p, hp⟩ => by simp [sa, hp],
        fun p hp => by simp [sa, hp]⟩
    rw [hga]
    have hresb : B.restrictAct b sa = B.restrictAct b s := by
      funext ⟨p, hp⟩
      have hna : p ∉ L.loc a := (L.indep_iff b a).1 (L.indep_symm hab) p hp
      simp [sa, hna]
    cases hb : B.delta b (B.restrictAct b s) with
    | none =>
      have hgb : B.globalStep b s = none := by simp only [globalStep, hb]
      rw [hgb]; change B.globalStep b sa = none
      simp only [globalStep, hresb, hb]
    | some tb =>
      let sb : B.GlobalState := fun p => if hp : p ∈ L.loc b then tb ⟨p, hp⟩ else s p
      have hgb : B.globalStep b s = some sb :=
        (globalStep_eq_some_iff B).2 ⟨tb, hb, fun ⟨p, hp⟩ => by simp [sb, hp],
          fun p hp => by simp [sb, hp]⟩
      rw [hgb]
      have hresa : B.restrictAct a sb = B.restrictAct a s := by
        funext ⟨p, hp⟩
        have hnb : p ∉ L.loc b := (L.indep_iff a b).1 hab p hp
        simp [sb, hnb]
      change B.globalStep b sa = B.globalStep a sb
      simp only [globalStep, hresb, hresa, ha, hb]
      congr 1
      funext p
      by_cases hpa : p ∈ L.loc a
      · have hpb : p ∉ L.loc b := (L.indep_iff a b).1 hab p hpa
        simp [sa, hpa, hpb]
      · by_cases hpb : p ∈ L.loc b
        · simp [sb, hpa, hpb]
        · simp [sa, sb, hpa, hpb]

/-- Execute a word of actions deterministically from global state `s₀`. -/
noncomputable def runWord (s₀ : B.GlobalState) : List Act → Option B.GlobalState
  | [] => some s₀
  | a :: w => (B.globalStep a s₀).bind (fun s₁ => runWord s₁ w)

theorem runWord_append (s₀ : B.GlobalState) (w₁ w₂ : List Act) :
    B.runWord s₀ (w₁ ++ w₂) = (B.runWord s₀ w₁).bind (fun s₁ => B.runWord s₁ w₂) := by
  induction w₁ generalizing s₀ with
  | nil => rfl
  | cons a w₁ ih =>
    simp only [List.cons_append, runWord]
    cases h : B.globalStep a s₀ with
    | none => rfl
    | some s₁ => exact ih s₁

private theorem runWord_swap (s₀ : B.GlobalState) (u v : List Act) {a b : Act}
    (hab : L.Indep a b) :
    B.runWord s₀ (u ++ a :: b :: v) = B.runWord s₀ (u ++ b :: a :: v) := by
  rw [runWord_append, runWord_append]
  cases B.runWord s₀ u with
  | none => rfl
  | some s₁ =>
    change B.runWord s₁ (a :: b :: v) = B.runWord s₁ (b :: a :: v)
    simp only [runWord, ← Option.bind_assoc]
    rw [B.globalStep_comm hab s₁]

/-- The unique global state reached by deterministic automaton `B` on a finite trace `t`
(`main.tex:703`). -/
noncomputable def runTrace (s₀ : B.GlobalState) (t : FinTrace L) : Option B.GlobalState :=
  FinTrace.liftOnSwap (B.runWord s₀) (fun u v _ _ hab => B.runWord_swap s₀ u v hab) t

@[simp]
theorem runTrace_one (s₀ : B.GlobalState) : B.runTrace s₀ 1 = some s₀ := by
  rw [← FinTrace.ofList_nil, runTrace, FinTrace.liftOnSwap_ofList]
  rfl

theorem runTrace_ofList (s₀ : B.GlobalState) (w : List Act) :
    B.runTrace s₀ (FinTrace.ofList w) = B.runWord s₀ w := by
  rw [runTrace, FinTrace.liftOnSwap_ofList]

theorem runTrace_mul (s₀ : B.GlobalState) (t₁ t₂ : FinTrace L) :
    B.runTrace s₀ (t₁ * t₂) = (B.runTrace s₀ t₁).bind (fun s₁ => B.runTrace s₁ t₂) := by
  obtain ⟨w₁, rfl⟩ := FinTrace.exists_ofList t₁
  obtain ⟨w₂, rfl⟩ := FinTrace.exists_ofList t₂
  rw [← FinTrace.ofList_append, runTrace_ofList, runTrace_ofList, B.runWord_append]
  cases B.runWord s₀ w₁ with
  | none => rfl
  | some s₁ => exact (B.runTrace_ofList s₁ w₂).symm

theorem runTrace_mul_of (s₀ : B.GlobalState) (t : FinTrace L) (a : Act) :
    B.runTrace s₀ (t * FinTrace.of a) = (B.runTrace s₀ t).bind (B.globalStep a) := by
  rw [runTrace_mul]
  cases B.runTrace s₀ t with
  | none => rfl
  | some s₁ =>
    change B.runTrace s₁ (FinTrace.of a) = B.globalStep a s₁
    rw [← FinTrace.ofList_singleton, runTrace_ofList]
    simp only [runWord]
    cases B.globalStep a s₁ <;> rfl

theorem runTrace_eq_of_proj_nil (s₀ : B.GlobalState) {i : P} {t r : FinTrace L}
    {st str : B.GlobalState}
    (ht : B.runTrace s₀ t = some st) (htr : B.runTrace s₀ (t * r) = some str)
    (hproj : FinTrace.proj i r = []) : str i = st i := by
  rw [runTrace_mul, ht] at htr
  change B.runTrace st r = some str at htr
  obtain ⟨w, rfl⟩ := FinTrace.exists_ofList r
  rw [FinTrace.proj_ofList] at hproj
  rw [runTrace_ofList] at htr
  clear ht
  induction w generalizing st with
  | nil =>
    simp only [runWord, Option.some.injEq] at htr
    rw [htr]
  | cons a w ih =>
    have ha_not : i ∉ L.loc a := by
      intro ha
      rw [FinTrace.projList_cons_mem ha] at hproj
      cases hproj
    rw [FinTrace.projList_cons_not_mem ha_not] at hproj
    simp only [runWord] at htr
    cases hstep : B.globalStep a st with
    | none => rw [hstep] at htr; cases htr
    | some s₁ =>
      rw [hstep] at htr
      change B.runWord s₁ w = some str at htr
      obtain ⟨_, _, _, hother⟩ := (B.globalStep_eq_some_iff).1 hstep
      exact (ih hproj htr).trans (hother i ha_not)

/-- If `runTrace s₀ t = some st`, then `st i` depends only on `t.view {i}`. -/
theorem runTrace_view_eq (s₀ : B.GlobalState) {t : FinTrace L} {st : B.GlobalState}
    (ht : B.runTrace s₀ t = some st) (i : P) :
    ∃ sv : B.GlobalState, B.runTrace s₀ (t.view {i}) = some sv ∧ sv i = st i := by
  obtain ⟨r, hr, hdisj⟩ := FinTrace.exists_mul_disjoint_of_view ({i} : Set P) t
  rw [← hr, runTrace_mul] at ht
  cases hv : B.runTrace s₀ (t.view {i}) with
  | none => rw [hv] at ht; cases ht
  | some sv =>
    rw [hv] at ht
    refine ⟨sv, rfl, ?_⟩
    have htr : B.runTrace s₀ (t.view {i} * r) = some st := by
      rw [runTrace_mul, hv]; exact ht
    exact (B.runTrace_eq_of_proj_nil s₀ hv htr (hdisj i (Set.mem_singleton i))).symm

end DAA

/-! ### Asynchronous Games and Strategies (`main.tex:701-731`) -/

/-- An asynchronous game `G = (B, s₀, Σ^env, Win)` over a deterministic asynchronous automaton
`B`, partitioning actions into controllable (`¬ isEnv a`) and uncontrollable (`isEnv a`)
(`main.tex:701-725, 748`). -/
structure AsynGame {P : Type u} {Act : Type v} (L : DistAlphabet P Act) where
  /-- The underlying deterministic asynchronous automaton. -/
  daa : DAA.{u, v, w} L
  /-- Initial global state `s₀`. -/
  init : daa.GlobalState
  /-- Uncontrollable (environment) actions `Σ^env ⊆ Σ`; controllable actions are `¬ isEnv a`. -/
  isEnv : Act → Prop
  /-- Winning condition on maximal consistent plays (trace ideals). -/
  Win : TraceIdeal L → Prop

/-- A distributed strategy `{σ_i}_{i ∈ P}` in an asynchronous game `G`: each process maps its
`i`-view to a set of allowed actions in `Σ_i` (`main.tex:720-725`). -/
structure AsynStrategy {P : Type u} {Act : Type v} {L : DistAlphabet P Act}
    (G : AsynGame.{u, v, w} L) where
  /-- Action set allowed by process `i` on a finite trace. -/
  choose : P → FinTrace L → Set Act
  /-- Process `i` only chooses actions in its local alphabet `Σ_i`. -/
  choose_subset : ∀ (i : P) (t : FinTrace L) (a : Act), a ∈ choose i t → i ∈ L.loc a
  /-- Causal-past locality: `choose i` depends only on the `i`-view `↓ⁱ(t)`. -/
  choose_view : ∀ (i : P) (t : FinTrace L), choose i t = choose i (t.view {i})

namespace AsynStrategy

variable {P : Type u} {Act : Type v} {L : DistAlphabet P Act} {G : AsynGame.{u, v, w} L}

/-- A finite trace is consistent with asynchronous strategy `σ` (`main.tex:720-724`): starts at
`1`, and extends along any valid step `a` that is either uncontrollable (`isEnv a`) or allowed
by every process `i ∈ loc(a)`. -/
inductive IsConsistent (σ : AsynStrategy G) : FinTrace L → Prop
  | one : IsConsistent σ 1
  | step {t : FinTrace L} {a : Act} {s s' : G.daa.GlobalState} :
      IsConsistent σ t →
      G.daa.runTrace G.init t = some s →
      G.daa.globalStep a s = some s' →
      (G.isEnv a ∨ ∀ i : P, i ∈ L.loc a → a ∈ σ.choose i (t.view {i})) →
      IsConsistent σ (t * FinTrace.of a)

theorem isConsistent_runTrace_isSome {σ : AsynStrategy G} {t : FinTrace L}
    (ht : σ.IsConsistent t) : ∃ s : G.daa.GlobalState, G.daa.runTrace G.init t = some s := by
  cases ht with
  | one => exact ⟨G.init, G.daa.runTrace_one G.init⟩
  | @step u a s s' _ hu hstep _ =>
    exact ⟨s', by rw [G.daa.runTrace_mul_of, hu]; exact hstep⟩

/-- Consistency with an asynchronous strategy is downward-closed under the trace prefix order. -/
theorem isConsistent_down_closed {σ : AsynStrategy G} {u t : FinTrace L}
    (ht : σ.IsConsistent t) (hle : u ≤ t) : σ.IsConsistent u := by
  induction ht generalizing u with
  | one =>
    have hu : u = 1 := le_antisymm hle (FinTrace.one_le u)
    rw [hu]
    exact IsConsistent.one
  | @step v a s s' hv hrunv hstep hallow ih =>
    rcases FinTrace.le_mul_of_cases hle with huv | ⟨u₀, rfl, hu₀v, hproj_eq⟩
    · exact ih huv
    · have hu₀_cons : σ.IsConsistent u₀ := ih hu₀v
      obtain ⟨r, hr⟩ := hu₀v
      have hr_proj : ∀ i : P, i ∈ L.loc a → FinTrace.proj i r = [] := by
        intro i hi
        have h1 := congrArg (FinTrace.proj i) hr
        rw [FinTrace.proj_mul, hproj_eq i hi] at h1
        exact List.append_right_eq_self.1 h1
      obtain ⟨s₀, hrun0⟩ := isConsistent_runTrace_isSome hu₀_cons
      have hstate_eq : G.daa.restrictAct a s₀ = G.daa.restrictAct a s := by
        funext ⟨i, hi⟩
        exact (G.daa.runTrace_eq_of_proj_nil G.init hrun0 (hr ▸ hrunv) (hr_proj i hi)).symm
      have hstep0 : ∃ s₀', G.daa.globalStep a s₀ = some s₀' := by
        obtain ⟨t', ht', _, _⟩ := (G.daa.globalStep_eq_some_iff).1 hstep
        rw [← hstate_eq] at ht'
        exact (G.daa.enabled_iff_exists_globalStep s₀ a).1 (by
          simp only [DAA.enabled, ht', Option.isSome_some])
      obtain ⟨s₀', hs₀'⟩ := hstep0
      have hallow0 : G.isEnv a ∨ ∀ i : P, i ∈ L.loc a → a ∈ σ.choose i (u₀.view {i}) := by
        rcases hallow with henv | hsys
        · exact Or.inl henv
        · refine Or.inr fun i hi => ?_
          have hview_eq : v.view {i} = u₀.view {i} := by
            rw [← hr]
            exact FinTrace.view_mul_of_disjoint u₀ r fun p hp => by
              rw [Set.mem_singleton_iff.1 hp]; exact hr_proj i hi
          rw [← hview_eq]
          exact hsys i hi
      exact IsConsistent.step hu₀_cons hrun0 hs₀' hallow0

private theorem isConsistent_allow_of_mul_of {σ : AsynStrategy G} {w : FinTrace L}
    (hw : σ.IsConsistent w) :
    ∀ {t : FinTrace L} {a : Act}, w = t * FinTrace.of a →
      G.isEnv a ∨ ∀ i : P, i ∈ L.loc a → a ∈ σ.choose i (t.view {i}) := by
  induction hw with
  | one =>
    intro t a h
    have hlen := congrArg FinTrace.length h
    simp only [FinTrace.length_one, FinTrace.length_mul, FinTrace.length_of] at hlen
    omega
  | @step v b sv sv' hv _ _ hallow ih =>
    intro t a h
    by_cases hba : b = a
    · subst hba
      have hvt : v = t := FinTrace.mul_right_cancel h
      subst hvt
      exact hallow
    · have hle_vt : v ≤ t * FinTrace.of a := by
        rw [← h]; exact FinTrace.le_mul_right v (FinTrace.of b)
      rcases FinTrace.le_mul_of_cases hle_vt with hvt | ⟨u, huv, hut, hproj_eq⟩
      · have hlen_eq : v.length = t.length := by
          have h1 := congrArg FinTrace.length h
          simp only [FinTrace.length_mul, FinTrace.length_of] at h1
          omega
        obtain ⟨r, hr⟩ := hvt
        have hr0 : r = 1 := FinTrace.eq_one_of_length_eq_zero (by
          have h2 := congrArg FinTrace.length hr
          rw [FinTrace.length_mul] at h2
          omega)
        rw [hr0, mul_one] at hr
        subst hr
        have hba_eq : FinTrace.of (L := L) b = FinTrace.of a := FinTrace.mul_left_cancel h
        obtain ⟨p, hp⟩ := L.loc_nonempty b
        have hp_eq := congrArg (FinTrace.proj p) hba_eq
        rw [FinTrace.proj_of_mem hp] at hp_eq
        by_cases hpa : p ∈ L.loc a
        · rw [FinTrace.proj_of_mem hpa] at hp_eq
          exact absurd (List.cons.inj hp_eq).1 hba
        · rw [FinTrace.proj_of_not_mem hpa] at hp_eq
          cases hp_eq
      · have hallow_u := ih huv
        rcases hallow_u with henv | hsys
        · exact Or.inl henv
        · refine Or.inr fun i hi => ?_
          obtain ⟨r, hr⟩ := hut
          have hr_proj : FinTrace.proj i r = [] := by
            have h1 := congrArg (FinTrace.proj i) hr
            rw [FinTrace.proj_mul, hproj_eq i hi] at h1
            exact List.append_right_eq_self.1 h1
          have hview_eq : t.view {i} = u.view {i} := by
            rw [← hr]
            exact FinTrace.view_mul_of_disjoint u r fun p hp => by
              rw [Set.mem_singleton_iff.1 hp]; exact hr_proj
          rw [hview_eq]
          exact hsys i hi

/-- Characterization of one-step consistency extension `t * a`. -/
theorem isConsistent_mul_of_iff (σ : AsynStrategy G) {t : FinTrace L}
    (ht : σ.IsConsistent t) (a : Act) :
    σ.IsConsistent (t * FinTrace.of a) ↔
      (∃ s s', G.daa.runTrace G.init t = some s ∧ G.daa.globalStep a s = some s') ∧
      (G.isEnv a ∨ ∀ i : P, i ∈ L.loc a → a ∈ σ.choose i (t.view {i})) := by
  constructor
  · intro hta
    obtain ⟨s, hruns⟩ := isConsistent_runTrace_isSome ht
    obtain ⟨s', hruns'⟩ := isConsistent_runTrace_isSome hta
    rw [G.daa.runTrace_mul_of, hruns] at hruns'
    exact ⟨⟨s, s', hruns, hruns'⟩, isConsistent_allow_of_mul_of hta rfl⟩
  · rintro ⟨⟨s, s', hruns, hstep⟩, hallow⟩
    exact IsConsistent.step ht hruns hstep hallow

/-- A play (trace ideal) `T` conforms to asynchronous strategy `σ` iff every finite configuration
in `T` is consistent with `σ`. -/
def Conforms (σ : AsynStrategy G) (T : TraceIdeal L) : Prop :=
  ∀ t ∈ T.mem, σ.IsConsistent t

theorem conforms_iff (σ : AsynStrategy G) (T : TraceIdeal L) :
    σ.Conforms T ↔ ∀ t ∈ T.mem, σ.IsConsistent t :=
  Iff.rfl

/-- A play `T` is maximal conforming for asynchronous strategy `σ` iff it is maximal under
inclusion among conforming plays. -/
def IsMaximalConforming (σ : AsynStrategy G) (T : TraceIdeal L) : Prop :=
  σ.Conforms T ∧ ∀ T' : TraceIdeal L, σ.Conforms T' → T.mem ⊆ T'.mem → T'.mem ⊆ T.mem

theorem isMaximalConforming_iff (σ : AsynStrategy G) (T : TraceIdeal L) :
    σ.IsMaximalConforming T ↔
      σ.Conforms T ∧ ∀ T' : TraceIdeal L, σ.Conforms T' → T.mem ⊆ T'.mem → T'.mem ⊆ T.mem :=
  Iff.rfl

/-- Every consistent finite trace extends to a maximal conforming play (Zorn's Lemma). -/
theorem exists_maximal_conforming_of_consistent (σ : AsynStrategy G) {t : FinTrace L}
    (ht : σ.IsConsistent t) :
    ∃ T : TraceIdeal L, σ.IsMaximalConforming T ∧ t ∈ T.mem := by
  let S : Set (Set (FinTrace L)) :=
    {s : Set (FinTrace L) | ∃ T : TraceIdeal L, T.mem = s ∧ σ.Conforms T ∧ t ∈ T.mem}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    obtain ⟨s₀', hs₀'c⟩ := hne
    obtain ⟨T₀, hT₀eq, _, htT₀⟩ := hc hs₀'c
    let T_ub : TraceIdeal L :=
      { mem := ⋃ s ∈ c, s
        one_mem := Set.mem_biUnion hs₀'c (hT₀eq ▸ T₀.one_mem)
        down_closed := fun {u v} hv huv => by
          obtain ⟨s, hsc, hvs⟩ := Set.mem_iUnion₂.1 hv
          obtain ⟨T, rfl, _, _⟩ := hc hsc
          exact Set.mem_biUnion hsc (T.down_closed hvs huv)
        directed := fun {u v} hu hv => by
          obtain ⟨s₁, hs₁c, hus₁⟩ := Set.mem_iUnion₂.1 hu
          obtain ⟨s₂, hs₂c, hvs₂⟩ := Set.mem_iUnion₂.1 hv
          rcases hch.total hs₁c hs₂c with h12 | h21
          · obtain ⟨T₂, rfl, _, _⟩ := hc hs₂c
            obtain ⟨w, hw, huw, hvw⟩ := T₂.directed (h12 hus₁) hvs₂
            exact ⟨w, Set.mem_biUnion hs₂c hw, huw, hvw⟩
          · obtain ⟨T₁, rfl, _, _⟩ := hc hs₁c
            obtain ⟨w, hw, huw, hvw⟩ := T₁.directed hus₁ (h21 hvs₂)
            exact ⟨w, Set.mem_biUnion hs₁c hw, huw, hvw⟩ }
    refine ⟨T_ub.mem, ⟨T_ub, rfl, ?_, Set.mem_biUnion hs₀'c (hT₀eq ▸ htT₀)⟩,
      fun s hsc => Set.subset_biUnion_of_mem (u := id) hsc⟩
    intro u hu
    obtain ⟨s, hsc, hus⟩ := Set.mem_iUnion₂.1 hu
    obtain ⟨T, rfl, hconf, _⟩ := hc hsc
    exact hconf u hus
  have hbase : (TraceIdeal.principal t).mem ∈ S :=
    ⟨TraceIdeal.principal t, rfl,
      fun u hu => isConsistent_down_closed ht (TraceIdeal.mem_principal_iff.1 hu),
      TraceIdeal.self_mem_principal t⟩
  obtain ⟨m, _, hmMax⟩ := zorn_subset_nonempty S hchain (TraceIdeal.principal t).mem hbase
  obtain ⟨T, rfl, hconf, htT⟩ := hmMax.prop
  refine ⟨T, ⟨hconf, fun T' hconf' hsub => ?_⟩, htT⟩
  have hT'mem : T'.mem ∈ S := ⟨T', rfl, hconf', hsub htT⟩
  exact hmMax.le_of_ge hT'mem hsub

theorem isMaximalConforming_principal_of_terminal {G : AsynGame.{u, v, w} L} (σ : AsynStrategy G)
    {t : FinTrace L} (ht : σ.IsConsistent t)
    (hterm : ∀ a : Act, ¬ σ.IsConsistent (t * FinTrace.of a)) :
    σ.IsMaximalConforming (TraceIdeal.principal t) := by
  rw [AsynStrategy.isMaximalConforming_iff]
  refine ⟨(AsynStrategy.conforms_iff σ _).2 fun u hu =>
    AsynStrategy.isConsistent_down_closed ht (TraceIdeal.mem_principal_iff.1 hu), ?_⟩
  intro T hT hsub u hu
  have htT : t ∈ T.mem := hsub (TraceIdeal.self_mem_principal t)
  obtain ⟨w, hwT, htw, huw⟩ := T.directed htT hu
  obtain ⟨r, hr⟩ := htw
  obtain ⟨w_r, rfl⟩ := FinTrace.exists_ofList r
  cases w_r with
  | nil =>
    rw [FinTrace.ofList_nil, mul_one] at hr
    subst hr
    exact TraceIdeal.mem_principal_iff.2 huw
  | cons a w_r' =>
    rw [FinTrace.ofList_cons, ← mul_assoc] at hr
    have hta_le : t * FinTrace.of a ≤ w := ⟨FinTrace.ofList w_r', hr⟩
    have hw_cons : σ.IsConsistent w := (AsynStrategy.conforms_iff σ T).1 hT w hwT
    exact absurd (AsynStrategy.isConsistent_down_closed hw_cons hta_le) (hterm a)

end AsynStrategy

namespace AsynGame

variable {P : Type u} {Act : Type v} {L : DistAlphabet P Act}

/-- Strategy `σ` is winning for asynchronous game `G` iff every maximal conforming play lies in
`G.Win` (`main.tex:729`). -/
def IsWinningStrategy (G : AsynGame.{u, v, w} L) (σ : AsynStrategy G) : Prop :=
  ∀ T : TraceIdeal L, σ.IsMaximalConforming T → G.Win T

theorem isWinningStrategy_iff (G : AsynGame.{u, v, w} L) (σ : AsynStrategy G) :
    G.IsWinningStrategy σ ↔ ∀ T : TraceIdeal L, σ.IsMaximalConforming T → G.Win T :=
  Iff.rfl

/-- Decision problem for asynchronous game `G`: existence of a winning distributed strategy
(`main.tex:729`). -/
def HasWinningStrategy (G : AsynGame.{u, v, w} L) : Prop :=
  ∃ σ : AsynStrategy G, G.IsWinningStrategy σ

theorem hasWinningStrategy_iff (G : AsynGame.{u, v, w} L) :
    G.HasWinningStrategy ↔ ∃ σ : AsynStrategy G, G.IsWinningStrategy σ :=
  Iff.rfl

/-- The set of global states visited along a play `T` of a deterministic asynchronous automaton. -/
def visitedStates (B : DAA.{u, v, w} L) (s₀ : B.GlobalState) (T : TraceIdeal L) :
    Set B.GlobalState :=
  {s : B.GlobalState | ∃ t ∈ T.mem, B.runTrace s₀ t = some s}

theorem mem_visitedStates_iff (B : DAA.{u, v, w} L) (s₀ : B.GlobalState) (T : TraceIdeal L)
    (s : B.GlobalState) :
    s ∈ visitedStates B s₀ T ↔ ∃ t ∈ T.mem, B.runTrace s₀ t = some s :=
  Iff.rfl

/-- A state-based asynchronous game whose winning condition depends solely on the set of global
states visited along a play (`main.tex:734`). -/
@[expose] def stateBased (B : DAA.{u, v, w} L) (s₀ : B.GlobalState) (isEnv : Act → Prop)
    (StateCond : Set B.GlobalState → Prop) : AsynGame.{u, v, w} L where
  daa := B
  init := s₀
  isEnv := isEnv
  Win T := StateCond (visitedStates B s₀ T)

/-- Standard deadlock-free global safety asynchronous game: a maximal play `T` wins iff every
visited state lies in `Safe` and `T` does not terminate in a strategy-induced deadlock (i.e., if
`T = principal t` is finite, no action is enabled in `B` at the final state of `t`). -/
@[expose] def deadlockFreeSafety (B : DAA.{u, v, w} L) (s₀ : B.GlobalState) (isEnv : Act → Prop)
    (Safe : Set B.GlobalState) : AsynGame.{u, v, w} L where
  daa := B
  init := s₀
  isEnv := isEnv
  Win T :=
    (∀ t ∈ T.mem, ∀ s, B.runTrace s₀ t = some s → s ∈ Safe) ∧
    (∀ t : FinTrace L, T = TraceIdeal.principal t →
      ∀ s, B.runTrace s₀ t = some s → ∀ a : Act, ¬ B.enabled s a)

end AsynGame

end Papers.arxiv_2410_04420
