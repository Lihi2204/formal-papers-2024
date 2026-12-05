module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Keerthan, B Srivathsan, R Venkatesh,
   Sagar Verma, "Deterministic Suffix-reading Automata", arXiv:2410.22761,
   https://arxiv.org/abs/2410.22761. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22761.Derivation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Minimal-DFA Refinement and Non-Uniqueness of Minimal DSAs (Section 6)

This module formalizes:

- Minimal-DFA language-distinguishability and canonical homomorphism projection
  (`DFAIsDistinguishable`, `dfa_eval_eq_of_eval_eq_of_accepts_eq`, `dfaProjectToMinimal`), used
  in both Section 6 and the Section 7 NP-hardness proof.
- Non-uniqueness of minimal DSAs (Figure 11 / `fig:no-canonical`, `main.tex:1568-1603`):
  `minimal_dsa_not_unique` proves that `fig11Lang = b* a+ b+ a` over `{a, b}` has optimal DSA
  total size `8`, realized by two non-isomorphic 3-state DSAs `fig11DSA₁` and `fig11DSA₂`.
-/

public section

namespace Papers.arxiv_2410_22761

universe u v w

/-! ### Minimal-DFA language-distinguishability and refinement -/

/-- The language accepted by a complete DFA `M` starting from state `q`. -/
def dfaAcceptsFrom {α : Type u} {σ : Type v} (M : DFA α σ) (q : σ) : Language α :=
  { w | M.evalFrom q w ∈ M.accept }

theorem mem_dfaAcceptsFrom {α : Type u} {σ : Type v} (M : DFA α σ) (q : σ) (w : List α) :
    w ∈ dfaAcceptsFrom M q ↔ M.evalFrom q w ∈ M.accept :=
  Iff.rfl

/-- A complete DFA is minimal (in the Nerode sense) if distinct states accept distinct languages. -/
def DFAIsDistinguishable {α : Type u} {σ : Type v} (M : DFA α σ) : Prop :=
  ∀ q₁ q₂ : σ, dfaAcceptsFrom M q₁ = dfaAcceptsFrom M q₂ → q₁ = q₂

theorem dfaIsDistinguishable_iff {α : Type u} {σ : Type v} {M : DFA α σ} :
    DFAIsDistinguishable M ↔ ∀ q₁ q₂ : σ, dfaAcceptsFrom M q₁ = dfaAcceptsFrom M q₂ → q₁ = q₂ :=
  Iff.rfl

/-- If `M₁` and `M₂` accept the same language and `M₂` has pairwise distinguishable states, then
words reaching the same state in `M₁` must also reach the same state in `M₂`. -/
theorem dfa_eval_eq_of_eval_eq_of_accepts_eq {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    {M₁ : DFA α σ₁} {M₂ : DFA α σ₂}
    (heq : M₁.accepts = M₂.accepts) (hmin : DFAIsDistinguishable M₂)
    {u v : List α} (huv : M₁.eval u = M₁.eval v) :
    M₂.eval u = M₂.eval v := by
  apply hmin
  ext z
  rw [mem_dfaAcceptsFrom, mem_dfaAcceptsFrom]
  have h1 : M₂.evalFrom (M₂.eval u) z ∈ M₂.accept ↔ u ++ z ∈ M₂.accepts := by
    simp [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
  have h2 : M₂.evalFrom (M₂.eval v) z ∈ M₂.accept ↔ v ++ z ∈ M₂.accepts := by
    simp [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
  rw [h1, h2, ← heq]
  simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
  change M₁.evalFrom (M₁.eval u) z ∈ M₁.accept ↔ M₁.evalFrom (M₁.eval v) z ∈ M₁.accept
  rw [huv]

/-- Reachable state space of a complete DFA `M`. -/
def dfaReachable {α : Type u} {σ : Type v} (M : DFA α σ) : Set σ :=
  { s | ∃ w : List α, M.eval w = s }

theorem mem_dfaReachable {α : Type u} {σ : Type v} {M : DFA α σ} {s : σ} :
    s ∈ dfaReachable M ↔ ∃ w : List α, M.eval w = s :=
  Iff.rfl

/-- Canonical projection from reachable states of `M₁` onto a language-equivalent minimal DFA
`M₂`. -/
noncomputable def dfaProjectToMinimal {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) (s : { s // s ∈ dfaReachable M₁ }) : σ₂ :=
  M₂.eval (mem_dfaReachable.mp s.2).choose

theorem dfaProjectToMinimal_eval {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    {M₁ : DFA α σ₁} {M₂ : DFA α σ₂}
    (heq : M₁.accepts = M₂.accepts) (hmin : DFAIsDistinguishable M₂)
    (w : List α) :
    dfaProjectToMinimal M₁ M₂ ⟨M₁.eval w, mem_dfaReachable.mpr ⟨w, rfl⟩⟩ = M₂.eval w :=
  dfa_eval_eq_of_eval_eq_of_accepts_eq heq hmin
    (mem_dfaReachable.mp (mem_dfaReachable.mpr ⟨w, rfl⟩)).choose_spec

theorem dfaProjectToMinimal_step {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    {M₁ : DFA α σ₁} {M₂ : DFA α σ₂}
    (heq : M₁.accepts = M₂.accepts) (hmin : DFAIsDistinguishable M₂)
    (s : { s // s ∈ dfaReachable M₁ }) (a : α)
    (hreach : M₁.step s.1 a ∈ dfaReachable M₁) :
    dfaProjectToMinimal M₁ M₂ ⟨M₁.step s.1 a, hreach⟩ =
      M₂.step (dfaProjectToMinimal M₁ M₂ s) a := by
  have hw : M₁.eval (mem_dfaReachable.mp s.2).choose = s.1 :=
    (mem_dfaReachable.mp s.2).choose_spec
  have h1 : M₁.eval ((mem_dfaReachable.mp s.2).choose ++ [a]) = M₁.step s.1 a := by
    change M₁.evalFrom M₁.start ((mem_dfaReachable.mp s.2).choose ++ [a]) = M₁.step s.1 a
    rw [DFA.evalFrom_append_singleton]
    exact congrArg (M₁.step · a) hw
  have hsub : (⟨M₁.eval ((mem_dfaReachable.mp s.2).choose ++ [a]),
      mem_dfaReachable.mpr ⟨_, rfl⟩⟩ : { s // s ∈ dfaReachable M₁ }) =
      ⟨M₁.step s.1 a, hreach⟩ := Subtype.ext h1
  rw [← hsub, dfaProjectToMinimal_eval heq hmin]
  change M₂.evalFrom M₂.start ((mem_dfaReachable.mp s.2).choose ++ [a]) = _
  rw [DFA.evalFrom_append_singleton]
  rfl

theorem dfaProjectToMinimal_evalFrom {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    {M₁ : DFA α σ₁} {M₂ : DFA α σ₂}
    (heq : M₁.accepts = M₂.accepts) (hmin : DFAIsDistinguishable M₂)
    (s : { s // s ∈ dfaReachable M₁ }) (w : List α)
    (hreach : M₁.evalFrom s.1 w ∈ dfaReachable M₁) :
    dfaProjectToMinimal M₁ M₂ ⟨M₁.evalFrom s.1 w, hreach⟩ =
      M₂.evalFrom (dfaProjectToMinimal M₁ M₂ s) w := by
  have hw : M₁.eval (mem_dfaReachable.mp s.2).choose = s.1 :=
    (mem_dfaReachable.mp s.2).choose_spec
  have hev : M₁.eval ((mem_dfaReachable.mp s.2).choose ++ w) = M₁.evalFrom s.1 w := by
    change M₁.evalFrom M₁.start ((mem_dfaReachable.mp s.2).choose ++ w) = M₁.evalFrom s.1 w
    rw [DFA.evalFrom_of_append]
    exact congrArg (fun r => M₁.evalFrom r w) hw
  have hsub : (⟨M₁.eval ((mem_dfaReachable.mp s.2).choose ++ w),
      mem_dfaReachable.mpr ⟨_, rfl⟩⟩ : { s // s ∈ dfaReachable M₁ }) =
      ⟨M₁.evalFrom s.1 w, hreach⟩ := Subtype.ext hev
  rw [← hsub, dfaProjectToMinimal_eval heq hmin]
  change M₂.evalFrom M₂.start ((mem_dfaReachable.mp s.2).choose ++ w) = _
  rw [DFA.evalFrom_of_append]
  rfl

theorem dfaProjectToMinimal_accept_iff {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    {M₁ : DFA α σ₁} {M₂ : DFA α σ₂}
    (heq : M₁.accepts = M₂.accepts)
    (s : { s // s ∈ dfaReachable M₁ }) :
    s.1 ∈ M₁.accept ↔ dfaProjectToMinimal M₁ M₂ s ∈ M₂.accept := by
  have hw : M₁.eval (mem_dfaReachable.mp s.2).choose = s.1 :=
    (mem_dfaReachable.mp s.2).choose_spec
  have h1 : (mem_dfaReachable.mp s.2).choose ∈ M₁.accepts ↔
      (mem_dfaReachable.mp s.2).choose ∈ M₂.accepts := by rw [heq]
  simp only [DFA.mem_accepts] at h1
  rw [← hw]
  exact h1

/-! ### Non-uniqueness of minimal DSAs (Figure 11 / `fig:no-canonical`) -/

private theorem prefix_of_proper_prefix_append_singleton {α : Type u} {u v : List α} {a : α}
    (hu : u <+: v ++ [a]) (hne : u ≠ v ++ [a]) : u <+: v := by
  obtain ⟨r, hr⟩ := hu
  have hrne : r ≠ [] := fun h => hne (by simpa [h] using hr)
  cases hrev : r.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hrne
  | cons c r' =>
    have hreq : r = r'.reverse ++ [c] := by
      have := congrArg List.reverse hrev
      simpa using this
    rw [hreq, ← List.append_assoc] at hr
    exact ⟨r'.reverse, List.append_inj_left' hr rfl⟩

/-- The language `b* a+ b+ a` over `Fin 2` (`0 = a`, `1 = b`) accepted by both minimal DSAs of
Figure 11 (`fig:no-canonical`). -/
def fig11Lang : Language (Fin 2) :=
  { w | ∃ k₁ k₂ k₃ : ℕ,
    w = List.replicate k₁ (1 : Fin 2) ++ List.replicate (k₂ + 1) 0 ++
      List.replicate (k₃ + 1) 1 ++ [0] }

/-- First minimal DSA in Figure 11: `0 --ab--> 1 --a--> 2`. -/
def fig11DSA₁ : DSA (Fin 2) (Fin 3) where
  start := 0
  accept := {2}
  transitions := {(0, [0, 1], 1), (1, [0], 2)}
  nonempty_label := by decide
  deterministic := by
    intro q l q₁ q₂ h₁ h₂
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases h₂ with ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩ <;> simp at h ⊢

/-- Second minimal DSA in Figure 11: `0 --a--> 1 --ba--> 2`. -/
def fig11DSA₂ : DSA (Fin 2) (Fin 3) where
  start := 0
  accept := {2}
  transitions := {(0, [0], 1), (1, [1, 0], 2)}
  nonempty_label := by decide
  deterministic := by
    intro q l q₁ q₂ h₁ h₂
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases h₂ with ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩ <;> simp at h ⊢

private theorem fig11DSA₁_isMove_0 (w : List (Fin 2)) :
    fig11DSA₁.IsMove 0 [0, 1] w 1 ↔ ∃ k₁ k₂ : ℕ,
      w = List.replicate k₁ 1 ++ List.replicate (k₂ + 1) 0 ++ [1] := by
  have htr : ∀ l q', (0, l, q') ∈ fig11DSA₁.transitions ↔ l = [0, 1] ∧ q' = 1 := by
    intro l q'
    simp only [fig11DSA₁, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨_, hl, hq⟩ | ⟨h0, _, _⟩)
      · exact ⟨hl, hq⟩
      · exact absurd h0 (by decide)
    · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨trivial, rfl, rfl⟩
  rw [DSA.isMove_iff]
  constructor
  · rintro ⟨_, hsuf, _, hno⟩
    induction w using List.reverseRecOn with
    | nil =>
      exact absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsuf.length_le))
        (by decide)
    | append_singleton u c _ =>
      obtain ⟨p, hp⟩ := hsuf
      have hc1 : c = 1 := by
        have hlast := congrArg List.reverse hp
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.cons.injEq] at hlast
        exact hlast.1.symm
      subst hc1
      have hpu : u = p ++ [0] := by
        have hp' : (p ++ [0]) ++ [1] = u ++ [1] := by simpa [List.append_assoc] using hp
        exact (List.append_cancel_right hp').symm
      have hno01 : ∀ x, x <+: u → ¬ [0, 1] <:+ x := fun x hx hs =>
        hno x (hx.trans (List.prefix_append u [1]))
          (fun h => by
            have h1 := congrArg List.length h
            have h2 := hx.length_le
            simp only [List.length_append, List.length_singleton] at h1
            omega)
          [0, 1] 1 ((htr [0, 1] 1).mpr ⟨rfl, rfl⟩) hs
      have hdecomp : ∀ v : List (Fin 2), (∀ x, x <+: v → ¬ [0, 1] <:+ x) →
          ∃ a b : ℕ, v = List.replicate a 1 ++ List.replicate b 0 := by
        intro v hv
        induction v with
        | nil => exact ⟨0, 0, rfl⟩
        | cons d r ihr =>
          have hr : ∀ x, x <+: r → ¬ [0, 1] <:+ x := fun x hx hs =>
            hv (d :: x) (List.cons_prefix_cons.mpr ⟨rfl, hx⟩)
              (by obtain ⟨z, hz⟩ := hs; exact ⟨d :: z, by simpa using congrArg (d :: ·) hz⟩)
          obtain ⟨a, b, rfl⟩ := ihr hr
          fin_cases d
          · cases a with
            | zero =>
              refine ⟨0, b + 1, ?_⟩
              simp [List.replicate_succ]
            | succ a' =>
              exfalso
              have hpre : [0, 1] <+: (0 : Fin 2) :: (List.replicate (a' + 1) 1 ++
                  List.replicate b 0) :=
                ⟨List.replicate a' 1 ++ List.replicate b 0, by simp [List.replicate_succ]⟩
              exact hv [0, 1] hpre (List.suffix_refl [0, 1])
          · refine ⟨a + 1, b, ?_⟩
            simp [List.replicate_succ]
      obtain ⟨k₁, k₂, hp_eq⟩ :=
        hdecomp p (fun x hx => hno01 x (hx.trans (hpu ▸ List.prefix_append p [0])))
      refine ⟨k₁, k₂, ?_⟩
      simp only [hpu, hp_eq, List.append_assoc, List.replicate_succ']
  · rintro ⟨k₁, k₂, rfl⟩
    refine ⟨(htr [0, 1] 1).mpr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · refine ⟨List.replicate k₁ 1 ++ List.replicate k₂ 0, ?_⟩
      rw [List.append_assoc, List.append_assoc]
      congr 1
      rw [List.replicate_succ', List.append_assoc]
      rfl
    · intro l' q'' ht' _
      obtain ⟨rfl, _⟩ := (htr l' q'').mp ht'
      exact le_rfl
    · intro u hu hne l' q'' ht' hsuf
      obtain ⟨rfl, rfl⟩ := (htr l' q'').mp ht'
      have hu_pre : u <+: List.replicate k₁ (1 : Fin 2) ++ List.replicate (k₂ + 1) 0 :=
        prefix_of_proper_prefix_append_singleton hu hne
      obtain ⟨z, hz⟩ := hsuf
      obtain ⟨y, hy⟩ := hu_pre
      have hfull : z ++ [0, 1] ++ y =
          List.replicate k₁ (1 : Fin 2) ++ List.replicate (k₂ + 1) 0 := by
        rw [hz, hy]
      have hlen0 : z.length <
          (List.replicate k₁ (1 : Fin 2) ++ List.replicate (k₂ + 1) 0).length := by
        have := congrArg List.length hfull
        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
        omega
      have hlen1 : z.length + 1 <
          (List.replicate k₁ (1 : Fin 2) ++ List.replicate (k₂ + 1) 0).length := by
        have := congrArg List.length hfull
        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
        omega
      have hget0 : (List.replicate k₁ (1 : Fin 2) ++ List.replicate (k₂ + 1) 0)[z.length]'hlen0 =
          0 := by
        have h := congrArg (fun l => l[z.length]?) hfull
        have hlhs : (z ++ [0, 1] ++ y)[z.length]? = some (0 : Fin 2) := by
          rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl
        rw [hlhs, List.getElem?_eq_getElem hlen0] at h
        exact Option.some.inj h.symm
      have hget1 : (List.replicate k₁ (1 : Fin 2) ++
          List.replicate (k₂ + 1) 0)[z.length + 1]'hlen1 = 1 := by
        have h := congrArg (fun l => l[z.length + 1]?) hfull
        have hlhs : (z ++ [0, 1] ++ y)[z.length + 1]? = some (1 : Fin 2) := by
          rw [List.append_assoc, List.getElem?_append_right (by omega : z.length ≤ z.length + 1)]
          have : z.length + 1 - z.length = 1 := by omega
          rw [this]
          rfl
        rw [hlhs, List.getElem?_eq_getElem hlen1] at h
        exact Option.some.inj h.symm
      by_cases hzk : z.length < k₁
      · rw [List.getElem_append_left (by simp [hzk]), List.getElem_replicate] at hget0
        exact absurd hget0 (by decide)
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate] at hget1
        exact absurd hget1 (by decide)

private theorem fig11DSA₁_isMove_1 (w : List (Fin 2)) :
    fig11DSA₁.IsMove 1 [0] w 2 ↔ ∃ k₃ : ℕ, w = List.replicate k₃ 1 ++ [0] := by
  have htr : ∀ l q', (1, l, q') ∈ fig11DSA₁.transitions ↔ l = [0] ∧ q' = 2 := by
    intro l q'
    simp only [fig11DSA₁, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨h0, _, _⟩ | ⟨_, hl, hq⟩)
      · exact absurd h0 (by decide)
      · exact ⟨hl, hq⟩
    · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨trivial, rfl, rfl⟩
  rw [DSA.isMove_iff]
  constructor
  · rintro ⟨_, hsuf, _, hno⟩
    obtain ⟨p, rfl⟩ := hsuf
    have hall1 : ∀ x ∈ p, x = (1 : Fin 2) := by
      intro x hx
      obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hx
      fin_cases x
      · exfalso
        exact hno (p₁ ++ [0]) ⟨p₂ ++ [0], by simp [List.append_assoc]⟩
          (fun h => by
            have := congrArg List.length h
            simp only [List.length_append, List.length_cons, List.length_nil] at this
            omega)
          [0] 2 ((htr [0] 2).mpr ⟨rfl, rfl⟩) (List.suffix_append p₁ [0])
      · rfl
    exact ⟨p.length, congrArg (· ++ [0]) (List.eq_replicate_iff.mpr ⟨rfl, hall1⟩)⟩
  · rintro ⟨k₃, rfl⟩
    refine ⟨(htr [0] 2).mpr ⟨rfl, rfl⟩, List.suffix_append _ [0], ?_, ?_⟩
    · intro l' q'' ht' _
      obtain ⟨rfl, _⟩ := (htr l' q'').mp ht'
      exact le_rfl
    · intro u hu hne l' q'' ht' hsuf
      obtain ⟨rfl, rfl⟩ := (htr l' q'').mp ht'
      have hu_pre : u <+: List.replicate k₃ 1 := prefix_of_proper_prefix_append_singleton hu hne
      have h0mem : (0 : Fin 2) ∈ List.replicate k₃ 1 := hu_pre.subset (hsuf.subset (by simp))
      exact absurd (List.eq_of_mem_replicate h0mem) (by decide)

theorem fig11DSA₁_accepts : fig11DSA₁.accepts = fig11Lang := by
  ext w
  rw [DSA.mem_accepts]
  change (∃ q ∈ ({2} : Set (Fin 3)), fig11DSA₁.RunFrom 0 w q []) ↔ w ∈ fig11Lang
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro h
    cases h with
    | @step _ s₁ _ l₁ w₁ w₂ _ hm₁ hrest₁ =>
      have ht₁ := hm₁.mem_transitions
      simp only [fig11DSA₁, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht₁
      rcases ht₁ with ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩
      · obtain ⟨k₁, k₂, rfl⟩ := (fig11DSA₁_isMove_0 w₁).mp hm₁
        cases hrest₁ with
        | @step _ s₂ _ l₂ w₂₁ w₂₂ _ hm₂ hrest₂ =>
          have ht₂ := hm₂.mem_transitions
          simp only [fig11DSA₁, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht₂
          rcases ht₂ with ⟨h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · exact absurd h0 (by decide)
          · obtain ⟨k₃, rfl⟩ := (fig11DSA₁_isMove_1 w₂₁).mp hm₂
            cases hrest₂ with
            | stop _ _ _ =>
              refine ⟨k₁, k₂, k₃, ?_⟩
              simp [List.replicate_succ, List.append_assoc]
            | step hm₃ _ =>
              have ht₃ := hm₃.mem_transitions
              simp only [fig11DSA₁, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht₃
              rcases ht₃ with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
  · rintro ⟨k₁, k₂, k₃, rfl⟩
    have hw : List.replicate k₁ (1 : Fin 2) ++ List.replicate (k₂ + 1) 0 ++
        List.replicate (k₃ + 1) 1 ++ [0] =
        (List.replicate k₁ 1 ++ List.replicate (k₂ + 1) 0 ++ [1]) ++
          (List.replicate k₃ 1 ++ [0]) := by
      simp [List.replicate_succ, List.append_assoc]
    rw [hw]
    refine DSA.RunFrom.step ((fig11DSA₁_isMove_0 _).mpr ⟨k₁, k₂, rfl⟩) ?_
    simpa only [List.append_nil] using
      DSA.RunFrom.step ((fig11DSA₁_isMove_1 _).mpr ⟨k₃, rfl⟩)
        (DSA.RunFrom.stop 2 [] (fig11DSA₁.noMovePrefix_nil 2))

private theorem fig11DSA₂_isMove_0 (w : List (Fin 2)) :
    fig11DSA₂.IsMove 0 [0] w 1 ↔ ∃ k₁ : ℕ, w = List.replicate k₁ 1 ++ [0] := by
  have htr : ∀ l q', (0, l, q') ∈ fig11DSA₂.transitions ↔ l = [0] ∧ q' = 1 := by
    intro l q'
    simp only [fig11DSA₂, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨_, hl, hq⟩ | ⟨h0, _, _⟩)
      · exact ⟨hl, hq⟩
      · exact absurd h0 (by decide)
    · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨trivial, rfl, rfl⟩
  rw [DSA.isMove_iff]
  constructor
  · rintro ⟨_, hsuf, _, hno⟩
    obtain ⟨p, rfl⟩ := hsuf
    have hall1 : ∀ x ∈ p, x = (1 : Fin 2) := by
      intro x hx
      obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hx
      fin_cases x
      · exfalso
        exact hno (p₁ ++ [0]) ⟨p₂ ++ [0], by simp [List.append_assoc]⟩
          (fun h => by
            have := congrArg List.length h
            simp only [List.length_append, List.length_cons, List.length_nil] at this
            omega)
          [0] 1 ((htr [0] 1).mpr ⟨rfl, rfl⟩) (List.suffix_append p₁ [0])
      · rfl
    exact ⟨p.length, congrArg (· ++ [0]) (List.eq_replicate_iff.mpr ⟨rfl, hall1⟩)⟩
  · rintro ⟨k₁, rfl⟩
    refine ⟨(htr [0] 1).mpr ⟨rfl, rfl⟩, List.suffix_append _ [0], ?_, ?_⟩
    · intro l' q'' ht' _
      obtain ⟨rfl, _⟩ := (htr l' q'').mp ht'
      exact le_rfl
    · intro u hu hne l' q'' ht' hsuf
      obtain ⟨rfl, rfl⟩ := (htr l' q'').mp ht'
      have hu_pre : u <+: List.replicate k₁ 1 := prefix_of_proper_prefix_append_singleton hu hne
      have h0mem : (0 : Fin 2) ∈ List.replicate k₁ 1 := hu_pre.subset (hsuf.subset (by simp))
      exact absurd (List.eq_of_mem_replicate h0mem) (by decide)

private theorem fig11DSA₂_isMove_1 (w : List (Fin 2)) :
    fig11DSA₂.IsMove 1 [1, 0] w 2 ↔ ∃ k₂ k₃ : ℕ,
      w = List.replicate k₂ 0 ++ List.replicate (k₃ + 1) 1 ++ [0] := by
  have htr : ∀ l q', (1, l, q') ∈ fig11DSA₂.transitions ↔ l = [1, 0] ∧ q' = 2 := by
    intro l q'
    simp only [fig11DSA₂, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro (⟨h0, _, _⟩ | ⟨_, hl, hq⟩)
      · exact absurd h0 (by decide)
      · exact ⟨hl, hq⟩
    · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨trivial, rfl, rfl⟩
  rw [DSA.isMove_iff]
  constructor
  · rintro ⟨_, hsuf, _, hno⟩
    obtain ⟨p, rfl⟩ := hsuf
    have hno10 : ∀ x, x <+: p ++ [1] → ¬ [1, 0] <:+ x := fun x hx hs =>
      hno x (hx.trans ⟨[0], by simp [List.append_assoc]⟩)
        (fun h => by
          have h1 := congrArg List.length h
          have h2 := hx.length_le
          simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2
          omega)
        [1, 0] 2 ((htr [1, 0] 2).mpr ⟨rfl, rfl⟩) hs
    have hdecomp : ∀ v : List (Fin 2), (∀ x, x <+: v → ¬ [1, 0] <:+ x) →
        ∃ a b : ℕ, v = List.replicate a 0 ++ List.replicate b 1 := by
      intro v hv
      induction v with
      | nil => exact ⟨0, 0, rfl⟩
      | cons d r ihr =>
        have hr : ∀ x, x <+: r → ¬ [1, 0] <:+ x := fun x hx hs =>
          hv (d :: x) (List.cons_prefix_cons.mpr ⟨rfl, hx⟩)
            (by obtain ⟨z, hz⟩ := hs; exact ⟨d :: z, by simpa using congrArg (d :: ·) hz⟩)
        obtain ⟨a, b, rfl⟩ := ihr hr
        fin_cases d
        · refine ⟨a + 1, b, ?_⟩
          simp [List.replicate_succ]
        · cases a with
          | zero =>
            refine ⟨0, b + 1, ?_⟩
            simp [List.replicate_succ]
          | succ a' =>
            exfalso
            have hpre : [1, 0] <+: (1 : Fin 2) :: (List.replicate (a' + 1) 0 ++
                List.replicate b 1) :=
              ⟨List.replicate a' 0 ++ List.replicate b 1, by simp [List.replicate_succ]⟩
            exact hv [1, 0] hpre (List.suffix_refl [1, 0])
    obtain ⟨k₂, k₃, hp_eq⟩ := hdecomp p (fun x hx => hno10 x (hx.trans (List.prefix_append p [1])))
    refine ⟨k₂, k₃, ?_⟩
    rw [hp_eq, List.append_assoc, List.append_assoc]
    congr 1
    rw [List.replicate_succ', List.append_assoc]
    rfl
  · rintro ⟨k₂, k₃, rfl⟩
    refine ⟨(htr [1, 0] 2).mpr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · refine ⟨List.replicate k₂ 0 ++ List.replicate k₃ 1, ?_⟩
      rw [List.append_assoc, List.append_assoc]
      congr 1
      rw [List.replicate_succ', List.append_assoc]
      rfl
    · intro l' q'' ht' _
      obtain ⟨rfl, _⟩ := (htr l' q'').mp ht'
      exact le_rfl
    · intro u hu hne l' q'' ht' hsuf
      obtain ⟨rfl, rfl⟩ := (htr l' q'').mp ht'
      have hu_pre : u <+: List.replicate k₂ (0 : Fin 2) ++ List.replicate (k₃ + 1) 1 :=
        prefix_of_proper_prefix_append_singleton hu hne
      obtain ⟨z, hz⟩ := hsuf
      obtain ⟨y, hy⟩ := hu_pre
      have hfull : z ++ [1, 0] ++ y =
          List.replicate k₂ (0 : Fin 2) ++ List.replicate (k₃ + 1) 1 := by
        rw [hz, hy]
      have hlen0 : z.length <
          (List.replicate k₂ (0 : Fin 2) ++ List.replicate (k₃ + 1) 1).length := by
        have := congrArg List.length hfull
        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
        omega
      have hlen1 : z.length + 1 <
          (List.replicate k₂ (0 : Fin 2) ++ List.replicate (k₃ + 1) 1).length := by
        have := congrArg List.length hfull
        simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
        omega
      have hget0 : (List.replicate k₂ (0 : Fin 2) ++ List.replicate (k₃ + 1) 1)[z.length]'hlen0 =
          1 := by
        have h := congrArg (fun l => l[z.length]?) hfull
        have hlhs : (z ++ [1, 0] ++ y)[z.length]? = some (1 : Fin 2) := by
          rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl
        rw [hlhs, List.getElem?_eq_getElem hlen0] at h
        exact Option.some.inj h.symm
      have hget1 : (List.replicate k₂ (0 : Fin 2) ++
          List.replicate (k₃ + 1) 1)[z.length + 1]'hlen1 = 0 := by
        have h := congrArg (fun l => l[z.length + 1]?) hfull
        have hlhs : (z ++ [1, 0] ++ y)[z.length + 1]? = some (0 : Fin 2) := by
          rw [List.append_assoc, List.getElem?_append_right (by omega : z.length ≤ z.length + 1)]
          have : z.length + 1 - z.length = 1 := by omega
          rw [this]
          rfl
        rw [hlhs, List.getElem?_eq_getElem hlen1] at h
        exact Option.some.inj h.symm
      by_cases hzk : z.length < k₂
      · rw [List.getElem_append_left (by simp [hzk]), List.getElem_replicate] at hget0
        exact absurd hget0 (by decide)
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate] at hget1
        exact absurd hget1 (by decide)

theorem fig11DSA₂_accepts : fig11DSA₂.accepts = fig11Lang := by
  ext w
  rw [DSA.mem_accepts]
  change (∃ q ∈ ({2} : Set (Fin 3)), fig11DSA₂.RunFrom 0 w q []) ↔ w ∈ fig11Lang
  simp only [Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro h
    cases h with
    | @step _ s₁ _ l₁ w₁ w₂ _ hm₁ hrest₁ =>
      have ht₁ := hm₁.mem_transitions
      simp only [fig11DSA₂, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht₁
      rcases ht₁ with ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩
      · obtain ⟨k₁, rfl⟩ := (fig11DSA₂_isMove_0 w₁).mp hm₁
        cases hrest₁ with
        | @step _ s₂ _ l₂ w₂₁ w₂₂ _ hm₂ hrest₂ =>
          have ht₂ := hm₂.mem_transitions
          simp only [fig11DSA₂, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht₂
          rcases ht₂ with ⟨h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · exact absurd h0 (by decide)
          · obtain ⟨k₂, k₃, rfl⟩ := (fig11DSA₂_isMove_1 w₂₁).mp hm₂
            cases hrest₂ with
            | stop _ _ _ =>
              refine ⟨k₁, k₂, k₃, ?_⟩
              simp [List.replicate_succ, List.append_assoc]
            | step hm₃ _ =>
              have ht₃ := hm₃.mem_transitions
              simp only [fig11DSA₂, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht₃
              rcases ht₃ with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
  · rintro ⟨k₁, k₂, k₃, rfl⟩
    have hw : List.replicate k₁ (1 : Fin 2) ++ List.replicate (k₂ + 1) 0 ++
        List.replicate (k₃ + 1) 1 ++ [0] =
        (List.replicate k₁ 1 ++ [0]) ++
          (List.replicate k₂ 0 ++ List.replicate (k₃ + 1) 1 ++ [0]) := by
      simp [List.replicate_succ, List.append_assoc]
    rw [hw]
    refine DSA.RunFrom.step ((fig11DSA₂_isMove_0 _).mpr ⟨k₁, rfl⟩) ?_
    simpa only [List.append_nil] using
      DSA.RunFrom.step ((fig11DSA₂_isMove_1 _).mpr ⟨k₂, k₃, rfl⟩)
        (DSA.RunFrom.stop 2 [] (fig11DSA₂.noMovePrefix_nil 2))

theorem fig11DSA₁_size : fig11DSA₁.size = 8 := by
  rw [DSA.size_eq]
  decide

theorem fig11DSA₂_size : fig11DSA₂.size = 8 := by
  rw [DSA.size_eq]
  decide

private theorem fig11Lang_count_zero_ge_two {w : List (Fin 2)} (hw : w ∈ fig11Lang) :
    2 ≤ w.count 0 := by
  obtain ⟨k₁, k₂, k₃, rfl⟩ := hw
  simp only [List.count_append, List.count_replicate, List.count_singleton]
  have h10 : ((1 : Fin 2) == 0) = false := by decide
  have h00 : ((0 : Fin 2) == 0) = true := by decide
  simp only [h10, h00, Bool.false_eq_true, ↓reduceIte]
  omega

private theorem fig11Lang_count_one_ge_one {w : List (Fin 2)} (hw : w ∈ fig11Lang) :
    1 ≤ w.count 1 := by
  obtain ⟨k₁, k₂, k₃, rfl⟩ := hw
  simp only [List.count_append, List.count_replicate, List.count_singleton]
  have h01 : ((0 : Fin 2) == 1) = false := by decide
  have h11 : ((1 : Fin 2) == 1) = true := by decide
  simp only [h01, h11, Bool.false_eq_true, ↓reduceIte]
  omega

private theorem fig11_family_mem (k : ℕ) :
    [0] ++ List.replicate (k + 1) (1 : Fin 2) ++ [0] ∈ fig11Lang :=
  ⟨0, 0, k, by simp⟩

private theorem fig11_family_proper_prefix_not_mem (k : ℕ) {u : List (Fin 2)}
    (hu : u <+: [0] ++ List.replicate (k + 1) 1 ++ [0])
    (hne : u ≠ [0] ++ List.replicate (k + 1) 1 ++ [0]) : u ∉ fig11Lang := by
  intro hmem
  have h2 := fig11Lang_count_zero_ge_two hmem
  have hu_pre : u <+: [0] ++ List.replicate (k + 1) (1 : Fin 2) :=
    prefix_of_proper_prefix_append_singleton hu hne
  have hle : u.count 0 ≤ ([0] ++ List.replicate (k + 1) (1 : Fin 2)).count 0 :=
    hu_pre.sublist.count_le 0
  have hcnt : ([0] ++ List.replicate (k + 1) (1 : Fin 2)).count 0 = 1 := by
    simp only [List.count_append, List.count_singleton, List.count_replicate, beq_self_eq_true]
    have h10 : ((1 : Fin 2) == 0) = false := by decide
    simp [h10]
  omega

private theorem fig11_family_proper_suffix_not_mem (k : ℕ) {v : List (Fin 2)}
    (hv : v <:+ [0] ++ List.replicate (k + 1) 1 ++ [0])
    (hne : v ≠ [0] ++ List.replicate (k + 1) 1 ++ [0]) : v ∉ fig11Lang := by
  intro hmem
  have h2 := fig11Lang_count_zero_ge_two hmem
  obtain ⟨p, hp⟩ := hv
  have hpne : p ≠ [] := fun h => hne (by simpa [h] using hp)
  cases p with
  | nil => exact absurd rfl hpne
  | cons c p' =>
    have hp' : p' ++ v = List.replicate (k + 1) (1 : Fin 2) ++ [0] := by
      simp only [List.cons_append] at hp
      exact (List.cons.inj hp).2
    have hv_suf : v <:+ List.replicate (k + 1) (1 : Fin 2) ++ [0] := ⟨p', hp'⟩
    have hle : v.count 0 ≤ (List.replicate (k + 1) (1 : Fin 2) ++ [0]).count 0 :=
      hv_suf.sublist.count_le 0
    have hcnt : (List.replicate (k + 1) (1 : Fin 2) ++ [0]).count 0 = 1 := by
      simp only [List.count_append, List.count_singleton, List.count_replicate, beq_self_eq_true]
      have h10 : ((1 : Fin 2) == 0) = false := by decide
      simp [h10]
    omega

/-- Every DSA recognizing `fig11Lang` has total size at least `8`. -/
theorem fig11Lang_dsa_size_ge {σ : Type v} [Fintype σ] (B : DSA (Fin 2) σ)
    (hacc : B.accepts = fig11Lang) : 8 ≤ B.size := by
  classical
  have hmem_k : ∀ k : ℕ, ∃ qf ∈ B.accept,
      B.RunFrom B.start ([0] ++ List.replicate (k + 1) 1 ++ [0]) qf [] := fun k => by
    have hm : [0] ++ List.replicate (k + 1) 1 ++ [0] ∈ B.accepts := hacc.symm ▸ fig11_family_mem k
    exact (B.mem_accepts _).mp hm
  have hno_single_move_all : ¬ (∀ k : ℕ, ∃ qf ∈ B.accept, ∃ l,
      B.IsMove B.start l ([0] ++ List.replicate (k + 1) 1 ++ [0]) qf) := by
    intro hall
    have hmem_tr : ∀ k : ℕ, ∃ qf, (B.start, [0] ++ List.replicate (k + 1) 1 ++ [0], qf) ∈
        B.transitions := by
      intro k
      obtain ⟨qf, hqf, l, hmove⟩ := hall k
      have hl_eq : l = [0] ++ List.replicate (k + 1) 1 ++ [0] := by
        by_contra hne
        obtain ⟨p, hp⟩ := hmove.isSuffix
        have hmove_l : B.IsMove B.start l l qf := by
          refine DSA.isMove_iff.mpr ⟨hmove.mem_transitions, List.suffix_refl l, ?_, ?_⟩
          · intro l' q'' ht' hsuf'
            exact hmove.longest l' q'' ht' (hsuf'.trans hmove.isSuffix)
          · intro u hu hune l' q'' ht' hsuf'
            have hpu_pre : p ++ u <+: [0] ++ List.replicate (k + 1) 1 ++ [0] := by
              obtain ⟨y, hy⟩ := hu
              exact ⟨y, by rw [List.append_assoc, hy, hp]⟩
            have hpu_ne : p ++ u ≠ [0] ++ List.replicate (k + 1) 1 ++ [0] :=
              fun h => hune (List.append_cancel_left (h.trans hp.symm))
            exact hmove.no_proper_prefix (p ++ u) hpu_pre hpu_ne l' q'' ht'
              (hsuf'.trans (List.suffix_append p u))
        have hl_acc : l ∈ B.accepts := (B.mem_accepts l).mpr ⟨qf, hqf, by
          simpa only [List.append_nil] using
            DSA.RunFrom.step hmove_l (DSA.RunFrom.stop qf [] (B.noMovePrefix_nil qf))⟩
        rw [hacc] at hl_acc
        exact fig11_family_proper_suffix_not_mem k hmove.isSuffix hne hl_acc
      exact ⟨qf, hl_eq ▸ hmove.mem_transitions⟩
    let f : Fin (B.transitions.card + 1) → σ × List (Fin 2) × σ :=
      fun i => (B.start, [0] ++ List.replicate (i.1 + 1) 1 ++ [0], (hmem_tr i.1).choose)
    have hfinj : Function.Injective f := by
      intro i j hij
      have hl : ([0] ++ List.replicate (i.1 + 1) (1 : Fin 2) ++ [0]).length =
          ([0] ++ List.replicate (j.1 + 1) (1 : Fin 2) ++ [0]).length :=
        congrArg List.length (Prod.mk.inj (Prod.mk.inj hij).2).1
      simp only [List.length_append, List.length_replicate, List.length_singleton] at hl
      exact Fin.ext (by omega)
    have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) f
      (fun i _ => (hmem_tr i.1).choose_spec) (fun i _ j _ h => hfinj h)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hstart_not_acc : B.start ∉ B.accept := by
    intro h
    have hnil : ([] : List (Fin 2)) ∈ B.accepts :=
      (B.mem_accepts []).mpr ⟨B.start, h, DSA.RunFrom.stop B.start [] (B.noMovePrefix_nil B.start)⟩
    rw [hacc] at hnil
    have := fig11Lang_count_zero_ge_two hnil
    simp at this
  have hex_two : ∃ k q₁ qf l₁ w₁ w₂, qf ∈ B.accept ∧
      w₁ ++ w₂ = [0] ++ List.replicate (k + 1) 1 ++ [0] ∧
      B.IsMove B.start l₁ w₁ q₁ ∧ B.RunFrom q₁ w₂ qf [] ∧
      q₁ ≠ B.start ∧ q₁ ∉ B.accept ∧ w₂ ≠ [] := by
    push Not at hno_single_move_all
    obtain ⟨k, hk⟩ := hno_single_move_all
    obtain ⟨qf, hqf, hrun⟩ := hmem_k k
    generalize hw_eq : ([0] ++ List.replicate (k + 1) (1 : Fin 2) ++ [0]) = w_all at hrun
    cases hrun with
    | stop _ _ _ => exact absurd hqf hstart_not_acc
    | @step _ q₁ _ l₁ w₁ w₂ _ hm₁ hrest₁ =>
      have hw₂ne : w₂ ≠ [] := by
        intro hw₂
        subst hw₂
        have hqeq : qf = q₁ := (hrest₁.unique (DSA.RunFrom.stop q₁ [] (B.noMovePrefix_nil q₁))).1
        have h1 : w₁ = [0] ++ List.replicate (k + 1) (1 : Fin 2) ++ [0] := by
          simpa only [List.append_nil] using hw_eq.symm
        exact hk q₁ (hqeq ▸ hqf) l₁ (h1 ▸ hm₁)
      have hq₁_ne_start : q₁ ≠ B.start := by
        intro hq₁
        subst hq₁
        have hw₂_acc : w₂ ∈ B.accepts := (B.mem_accepts w₂).mpr ⟨qf, hqf, hrest₁⟩
        rw [hacc] at hw₂_acc
        have hw₂_ne_full : w₂ ≠ [0] ++ List.replicate (k + 1) 1 ++ [0] := by
          rw [hw_eq]
          intro h
          have h1 := congrArg List.length h
          have h2 := List.length_pos_of_ne_nil hm₁.word_ne_nil
          simp only [List.length_append] at h1
          omega
        exact fig11_family_proper_suffix_not_mem k (hw_eq ▸ List.suffix_append w₁ w₂)
          hw₂_ne_full hw₂_acc
      have hq₁_not_acc : q₁ ∉ B.accept := by
        intro hq₁
        have hw₁_acc : w₁ ∈ B.accepts := (B.mem_accepts w₁).mpr ⟨q₁, hq₁, by
          simpa only [List.append_nil] using
            DSA.RunFrom.step hm₁ (DSA.RunFrom.stop q₁ [] (B.noMovePrefix_nil q₁))⟩
        rw [hacc] at hw₁_acc
        have hw₁_ne_full : w₁ ≠ [0] ++ List.replicate (k + 1) 1 ++ [0] := by
          rw [hw_eq]
          intro h
          have h1 := congrArg List.length h
          have h2 := List.length_pos_of_ne_nil hw₂ne
          simp only [List.length_append] at h1
          omega
        exact fig11_family_proper_prefix_not_mem k (hw_eq ▸ List.prefix_append w₁ w₂)
          hw₁_ne_full hw₁_acc
      exact ⟨k, q₁, qf, l₁, w₁, w₂, hqf, hw_eq.symm, hm₁, hrest₁, hq₁_ne_start, hq₁_not_acc, hw₂ne⟩
  obtain ⟨k, q₁, qf, l₁, w₁, w₂, hqf, _, hm₁, hrest₁, hq₁_ne_start, hq₁_not_acc, _⟩ := hex_two
  cases hrest₁ with
  | stop _ _ _ => exact absurd hqf hq₁_not_acc
  | @step _ q₂ _ l₂ w₂₁ w₂₂ _ hm₂ hrest₂ =>
    have ht₁ : (B.start, l₁, q₁) ∈ B.transitions := hm₁.mem_transitions
    have ht₂ : (q₁, l₂, q₂) ∈ B.transitions := hm₂.mem_transitions
    have ht_ne : (B.start, l₁, q₁) ≠ (q₁, l₂, q₂) := fun h => hq₁_ne_start (Prod.mk.inj h).1.symm
    have hcard_q : 3 ≤ Fintype.card σ := by
      have h3 : ({B.start, q₁, qf} : Finset σ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]
          exact fun h => hq₁_not_acc (h ▸ hqf)
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hq₁_ne_start.symm, fun h => hstart_not_acc (h ▸ hqf)⟩
      exact h3 ▸ Finset.card_le_univ _
    have hcard_t : 2 ≤ B.transitions.card := by
      have hsub : ({(B.start, l₁, q₁), (q₁, l₂, q₂)} : Finset _) ⊆ B.transitions := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h2 : ({(B.start, l₁, q₁), (q₁, l₂, q₂)} : Finset _).card = 2 := by
        rw [Finset.card_insert_of_notMem, Finset.card_singleton]
        simpa using ht_ne
      calc 2 = ({(B.start, l₁, q₁), (q₁, l₂, q₂)} : Finset _).card := h2.symm
        _ ≤ B.transitions.card := Finset.card_le_card hsub
    have hlen_sum_ge : B.transitions.card ≤ B.transitions.sum (fun t => t.2.1.length) := by
      calc B.transitions.card = B.transitions.sum (fun _ => 1) := by simp
        _ ≤ B.transitions.sum (fun t => t.2.1.length) :=
          Finset.sum_le_sum fun t ht => List.length_pos_of_ne_nil (B.nonempty_label t ht)
    rw [DSA.size_eq]
    by_contra hlt
    push Not at hlt
    have hq_eq3 : Fintype.card σ = 3 := by omega
    have ht_eq2 : B.transitions.card = 2 := by omega
    have hsum_eq2 : B.transitions.sum (fun t => t.2.1.length) = 2 := by omega
    have htr_eq : B.transitions = {(B.start, l₁, q₁), (q₁, l₂, q₂)} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [ht_eq2, Finset.card_insert_of_notMem (by simpa using ht_ne), Finset.card_singleton]
    have hlen12 : l₁.length + l₂.length = 2 := by
      rw [htr_eq, Finset.sum_insert (by simpa using ht_ne), Finset.sum_singleton] at hsum_eq2
      exact hsum_eq2
    have hl₁_len : l₁.length = 1 := by
      have h1 : 0 < l₁.length := List.length_pos_of_ne_nil (B.nonempty_label _ ht₁)
      have h2 : 0 < l₂.length := List.length_pos_of_ne_nil (B.nonempty_label _ ht₂)
      omega
    have hl₂_len : l₂.length = 1 := by
      have h1 : 0 < l₁.length := List.length_pos_of_ne_nil (B.nonempty_label _ ht₁)
      have h2 : 0 < l₂.length := List.length_pos_of_ne_nil (B.nonempty_label _ ht₂)
      omega
    obtain ⟨a₁, rfl⟩ := List.length_eq_one_iff.mp hl₁_len
    obtain ⟨a₂, rfl⟩ := List.length_eq_one_iff.mp hl₂_len
    have hq₂_acc : q₂ ∈ B.accept := by
      have hreach_mem : ∀ s w r rem, B.RunFrom s w r rem → r = s ∨ r = q₁ ∨ r = q₂ := by
        intro s w r rem hr
        induction hr with
        | stop s _ _ => exact Or.inl rfl
        | @step s s' r l _ _ _ hm _ ih =>
          rcases ih with rfl | rfl | rfl
          · have htm := hm.mem_transitions
            rw [htr_eq] at htm
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htm
            rcases htm with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      rcases hreach_mem q₂ w₂₂ qf [] hrest₂ with rfl | hqeq | rfl
      · exact hqf
      · exact absurd (hqeq ▸ hqf) hq₁_not_acc
      · exact hqf
    have hm_a1 : B.IsMove B.start [a₁] [a₁] q₁ := by
      refine DSA.isMove_iff.mpr ⟨ht₁, List.suffix_refl [a₁], fun _ _ _ hs => hs.length_le, ?_⟩
      intro u hu hne l' q'' ht' hsuf
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by
        have := length_lt_of_isPrefix_ne hu hne
        simp only [List.length_singleton] at this
        omega)
      subst hu0
      exact B.nonempty_label _ ht'
        (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsuf.length_le))
    have hm_a2 : B.IsMove q₁ [a₂] [a₂] q₂ := by
      refine DSA.isMove_iff.mpr ⟨ht₂, List.suffix_refl [a₂], fun _ _ _ hs => hs.length_le, ?_⟩
      intro u hu hne l' q'' ht' hsuf
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by
        have := length_lt_of_isPrefix_ne hu hne
        simp only [List.length_singleton] at this
        omega)
      subst hu0
      exact B.nonempty_label _ ht'
        (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsuf.length_le))
    have hacc12 : [a₁, a₂] ∈ B.accepts := (B.mem_accepts [a₁, a₂]).mpr ⟨q₂, hq₂_acc, by
      exact DSA.RunFrom.step hm_a1 (by
        simpa only [List.append_nil] using
          DSA.RunFrom.step hm_a2 (DSA.RunFrom.stop q₂ [] (B.noMovePrefix_nil q₂)))⟩
    rw [hacc] at hacc12
    have hcnt0 := fig11Lang_count_zero_ge_two hacc12
    have hcnt1 := fig11Lang_count_one_ge_one hacc12
    have hsum_cnt : [a₁, a₂].count 0 + [a₁, a₂].count 1 ≤ 2 := by
      fin_cases a₁ <;> fin_cases a₂ <;> decide
    omega

/-- **Section 6 Observation 1 (`fig:no-canonical`, `main.tex:1568-1603`)**:
Minimal DSAs are not unique up to state-space isomorphism: `fig11DSA₁` and `fig11DSA₂` both
recognize `fig11Lang` with optimal total size `8`, yet no bijection `e : Fin 3 ≃ Fin 3` satisfies
`fig11DSA₁.reindex e = fig11DSA₂`. -/
theorem minimal_dsa_not_unique :
    fig11DSA₁.accepts = fig11Lang ∧
    fig11DSA₂.accepts = fig11Lang ∧
    fig11DSA₁.size = 8 ∧
    fig11DSA₂.size = 8 ∧
    (∀ (σ : Type) [Fintype σ] (B : DSA (Fin 2) σ), B.accepts = fig11Lang → 8 ≤ B.size) ∧
    (∀ e : Fin 3 ≃ Fin 3, fig11DSA₁.reindex e ≠ fig11DSA₂) := by
  refine ⟨fig11DSA₁_accepts, fig11DSA₂_accepts, fig11DSA₁_size, fig11DSA₂_size,
    fun _ _ B hB => fig11Lang_dsa_size_ge B hB, ?_⟩
  intro e heq
  have hst : e 0 = 0 := by
    have := congrArg DSA.start heq
    rw [DSA.reindex_start] at this
    exact this
  have htr : (e 0, [0, 1], e 1) ∈ fig11DSA₂.transitions := by
    rw [← heq]
    exact (fig11DSA₁.mem_transitions_reindex e).mpr (by simp [fig11DSA₁])
  rw [hst] at htr
  simp only [fig11DSA₂, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htr
  rcases htr with ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> simp at h

end Papers.arxiv_2410_22761
