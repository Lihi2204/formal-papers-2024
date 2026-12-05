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

public import Papers.arxiv_2410_22761.Minimality

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Canonical Minimal DFA `M*` and Derived-DSA Lower Bound (Section 6, Figure 12)

This module constructs the canonical minimal 5-state DFA `mStar` (`M*` of Figure 12 /
`fig:dfa-m-star-dsa`, `main.tex:1639-1763`) over `Fin 12` (`0 = a`, `1 = b`, and 10 other letters
`c ≥ 2`) and proves that every DSA derived from `mStar` using any suffix-tracking set has total
size at least `68`.
-/

public section

namespace Papers.arxiv_2410_22761

/-- Canonical minimal 5-state DFA `M*` of Figure 12 over `Fin 12`:
`0 = q₀`, `1 = q₁`, `2 = q₂`, `3 = q₄` (accepting), `4 = p`. -/
@[expose] def mStar : DFA (Fin 12) (Fin 5) where
  start := 0
  accept := {3}
  step q a :=
    match q.1 with
    | 0 => if a = 0 then 1 else if a = 1 then 4 else 0
    | 1 => if a = 0 then 1 else if a = 1 then 2 else 0
    | 2 => if a = 0 then 3 else 0
    | 3 => 3
    | _ => if a = 0 then 4 else if a = 1 then 3 else 0

theorem mem_mStar_accept (q : Fin 5) : q ∈ mStar.accept ↔ q = 3 :=
  Iff.rfl

theorem mStar_step_ge2 (q : Fin 5) {c : Fin 12} (hc : 2 ≤ c.1) :
    mStar.step q c = if q = 3 then 3 else 0 := by
  have hc0 : c ≠ 0 := fun h => by subst h; omega
  have hc1 : c ≠ 1 := fun h => by subst h; omega
  fin_cases q <;> simp [mStar, hc0, hc1]

/-- `M*` is a minimal DFA: all 5 states are pairwise language-distinguishable and reachable. -/
theorem mStar_isMinimal :
    DFAIsDistinguishable mStar ∧ ∀ q : Fin 5, q ∈ dfaReachable mStar := by
  constructor
  · rw [dfaIsDistinguishable_iff]
    intro q₁ q₂ h
    have hmem : ∀ w : List (Fin 12),
        mStar.evalFrom q₁ w ∈ mStar.accept ↔ mStar.evalFrom q₂ w ∈ mStar.accept := fun w => by
      have hw : w ∈ dfaAcceptsFrom mStar q₁ ↔ w ∈ dfaAcceptsFrom mStar q₂ := by rw [h]
      rw [mem_dfaAcceptsFrom, mem_dfaAcceptsFrom] at hw
      exact hw
    fin_cases q₁ <;> fin_cases q₂ <;> first
      | rfl
      | (have := hmem []; simp [mStar] at this; done)
      | (have := hmem [0]; simp [mStar] at this; done)
      | (have := hmem [1]; simp [mStar] at this; done)
      | (have := hmem [1, 0]; simp [mStar] at this)
  · intro q
    rw [mem_dfaReachable]
    fin_cases q
    · exact ⟨[], by decide⟩
    · exact ⟨[0], by decide⟩
    · exact ⟨[0, 1], by decide⟩
    · exact ⟨[1, 1], by decide⟩
    · exact ⟨[1], by decide⟩

/-- Every suffix-tracking set `S` of `M*` contains `q₀ (0)`, `q₄ (3)`, `p (4)`, and at least one
of `q₁ (1)` or `q₂ (2)`. -/
theorem mStar_suffixTracking_must_contain {S : Set (Fin 5)} (hst : IsSuffixTrackingSet mStar S) :
    (0 : Fin 5) ∈ S ∧ (3 : Fin 5) ∈ S ∧ (4 : Fin 5) ∈ S ∧
      ((1 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S) := by
  have h0 : (0 : Fin 5) ∈ S := hst.start_mem
  have h3 : (3 : Fin 5) ∈ S := hst.accept_subset (by simp [mStar])
  have h4 : (4 : Fin 5) ∈ S := by
    by_contra h4not
    have hsc := isSuffixCompatibleTransition_iff.mp
      ((allTransitionsSuffixCompatible_iff.mp hst.suffix_compatible) 4 0)
    have hstep4 : mStar.step 4 0 = 4 := by decide
    rcases hsc with h | h | h
    · exact h4not h
    · exact h4not (hstep4 ▸ h)
    · have hsim1 : IsSimpleWord mStar S 0 4 [1] := by
        simpa [mStar] using isSimpleWord_singleton mStar S 0 1
      obtain ⟨l, hl_sim, hl_suf, _⟩ := h 0 h0 [1] hsim1
      rw [hstep4] at hl_sim
      have hlpos := List.length_pos_of_ne_nil hl_sim.ne_nil
      obtain ⟨p, hp⟩ := hl_suf
      cases p with
      | nil =>
        simp only [List.nil_append] at hp
        subst hp
        have hc := hl_sim.no_cycle 1 2 (by omega) (by simp) (by decide)
        omega
      | cons _ p' =>
        cases p' with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hp
          rcases hp with ⟨_, rfl⟩
          have hev := hl_sim.evalFrom_eq
          have h01 : mStar.evalFrom 0 [0] = 1 := by decide
          rw [h01] at hev
          exact absurd hev (by decide)
        | cons _ _ =>
          have hlen := congrArg List.length hp
          simp only [List.length_cons, List.length_append, List.length_nil] at hlen
          omega
  refine ⟨h0, h3, h4, ?_⟩
  by_contra h12
  push Not at h12
  rcases h12 with ⟨h1not, h2not⟩
  have hsim_b : IsSimpleWord mStar S 0 4 [1] := by
    simpa [mStar] using isSimpleWord_singleton mStar S 0 1
  have hsim_ab : IsSimpleWord mStar S 0 2 [0, 1] := by
    refine isSimpleWord_iff.mpr ⟨by decide, by decide, ?_, ?_⟩
    · intro i hi hlt
      simp only [List.length_cons, List.length_nil] at hlt
      have hi1 : i = 1 := by omega
      subst hi1
      have : mStar.evalFrom 0 ([0, 1].take 1) = 1 := by decide
      rw [this]; exact h1not
    · intro i j hij hj heq
      simp only [List.length_cons, List.length_nil] at hj ⊢
      have hi2 : i < 2 := by omega
      interval_cases i <;> interval_cases j <;> simp [mStar] at heq
  exact (isWellFormedSet_iff.mp hst.well_formed) 0 h0 4 h4 2 h2not [1] [0, 1] hsim_b hsim_ab
    ⟨[0], rfl⟩

theorem eq_singleton_of_isSuffix_singleton {α : Type} {l : List α} {a : α}
    (hne : l ≠ []) (hs : l <:+ [a]) : l = [a] := by
  obtain ⟨u, hu⟩ := hs
  cases u with
  | nil => simpa using hu
  | cons _ _ =>
    have h1 := congrArg List.length hu
    have h2 := List.length_pos_of_ne_nil hne
    simp only [List.length_cons, List.length_append, List.length_nil] at h1
    omega

private theorem isMove_singleton_of_mem {α σ : Type} {A : DSA α σ} {s s' : σ} {a : α}
    (ht : (s, [a], s') ∈ A.transitions) : A.IsMove s [a] [a] s' := by
  refine DSA.isMove_iff.mpr ⟨ht, List.suffix_refl [a], fun _ _ _ hs => hs.length_le, ?_⟩
  intro u hu hne l' q'' ht' hsuf
  have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by
    have h1 := length_lt_of_isPrefix_ne hu hne
    simp only [List.length_singleton] at h1
    omega)
  subst hu0
  exact A.nonempty_label _ ht'
    (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsuf.length_le))

private theorem runFrom_append_nil {α σ : Type} {A : DSA α σ} {s₁ s₂ s₃ : σ} {u v : List α}
    (h1 : A.RunFrom s₁ u s₂ []) (h2 : A.RunFrom s₂ v s₃ []) : A.RunFrom s₁ (u ++ v) s₃ [] := by
  have hgen : ∀ s u r rem, rem = [] → A.RunFrom s u r rem → A.RunFrom r v s₃ [] →
      A.RunFrom s (u ++ v) s₃ [] := by
    intro s u r rem hrem hr hv
    induction hr with
    | stop _ _ _ => subst hrem; simpa using hv
    | step hm _ ih => rw [List.append_assoc]; exact DSA.RunFrom.step hm (ih hrem hv)
  exact hgen s₁ u s₂ [] rfl h1 h2

private theorem mStar_must_have_c_edge {S : Set (Fin 5)} {h0 : (0 : Fin 5) ∈ S}
    {h3 : (3 : Fin 5) ∈ S} {A : DSA (Fin 12) { q // q ∈ S }}
    (hacc : A.accepts = mStar.accepts)
    (hAst : A.start = ⟨0, h0⟩)
    (hAacc : ∀ q : { r // r ∈ S }, q ∈ A.accept ↔ q.1 = 3)
    (htr_sim : ∀ {r r' : { s // s ∈ S }} {l : List (Fin 12)},
      (r, l, r') ∈ A.transitions → IsSimpleWord mStar S r.1 r'.1 l)
    {s : { r // r ∈ S }} {u v l : List (Fin 12)} {c : Fin 12}
    (hrun_u : A.RunFrom ⟨0, h0⟩ u s [])
    (hm_v : A.IsMove s l v ⟨3, h3⟩)
    (hstepc : mStar.step s.1 c = 0)
    (hnot_acc : u ++ (c :: v) ∉ mStar.accepts)
    (hno_suf : ∀ x, x <+: v → x ≠ v → x ≠ [] →
      ∀ l' q'', (s, l', q'') ∈ A.transitions → ¬ l' <:+ c :: x) :
    (s, [c], ⟨0, h0⟩) ∈ A.transitions := by
  by_contra hnot
  have hno_c_len : ∀ l' q'', (s, l', q'') ∈ A.transitions → c :: v ≠ l' := by
    intro l' q'' ht' heq
    have hsim' := htr_sim ht'
    subst heq
    have hvne : v ≠ [] := hm_v.word_ne_nil
    have hlen : 1 < (c :: v).length := by
      simp only [List.length_cons]
      have := List.length_pos_of_ne_nil hvne
      omega
    have hmid1 := hsim'.mid_not_mem 1 (by omega) hlen
    have htake : (c :: v).take 1 = [c] := rfl
    rw [htake] at hmid1
    exact hmid1 (by simpa [hstepc] using h0)
  have hm_cv : A.IsMove s l (c :: v) ⟨3, h3⟩ := by
    refine DSA.isMove_iff.mpr ⟨hm_v.mem_transitions, hm_v.isSuffix.trans ⟨[c], rfl⟩, ?_, ?_⟩
    · intro l' q'' ht' hsuf'
      obtain ⟨p, hp⟩ := hsuf'
      cases p with
      | nil =>
        simp only [List.nil_append] at hp
        exact absurd hp.symm (hno_c_len l' q'' ht')
      | cons _ p' =>
        exact hm_v.longest l' q'' ht' ⟨p', (List.cons.inj hp).2⟩
    · intro x hx hne l' q'' ht' hsuf
      cases x with
      | nil =>
        exact A.nonempty_label _ ht'
          (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hsuf.length_le))
      | cons d x' =>
        obtain ⟨r, hr⟩ := hx
        rcases List.cons.inj hr with ⟨rfl, hr'⟩
        have hx'_pre : x' <+: v := ⟨r, hr'⟩
        have hx'_ne : x' ≠ v := fun h => hne (by rw [h])
        cases x' with
        | nil =>
          have hl' : l' = [d] := eq_singleton_of_isSuffix_singleton (A.nonempty_label _ ht') hsuf
          subst hl'
          have hq'' : q'' = ⟨0, h0⟩ := Subtype.ext (by
            have := (htr_sim ht').evalFrom_eq
            simpa [hstepc] using this.symm)
          subst hq''
          exact hnot ht'
        | cons e x'' =>
          exact hno_suf (e :: x'') hx'_pre hx'_ne (List.cons_ne_nil e x'') l' q'' ht' hsuf
  have hmem : u ++ (c :: v) ∈ A.accepts :=
    (A.mem_accepts _).mpr ⟨⟨3, h3⟩, (hAacc ⟨3, h3⟩).mpr rfl, by
      rw [hAst]
      exact runFrom_append_nil hrun_u (by
        simpa only [List.append_nil] using
          DSA.RunFrom.step hm_cv (DSA.RunFrom.stop ⟨3, h3⟩ [] (A.noMovePrefix_nil _)))⟩
  rw [hacc] at hmem
  exact hnot_acc hmem

/-- Every DSA derived from the minimal DFA `M*` (using any suffix-tracking set `S`) has total size
at least `68`. -/
theorem mStar_derived_size_ge {S : Set (Fin 5)} [Fintype { q // q ∈ S }]
    (hst : IsSuffixTrackingSet mStar S)
    {A : DSA (Fin 12) { q // q ∈ S }} (hder : IsDerivedDSA mStar S hst A) :
    68 ≤ A.size := by
  classical
  obtain ⟨h0, h3, h4, h12⟩ := mStar_suffixTracking_must_contain hst
  have hacc : A.accepts = mStar.accepts := derived_dsa_language_equivalent hder
  have hIsub : A.transitions ⊆ (inducedDSA mStar S hst.start_mem).transitions := by
    have hgen : ∀ B C : DSA (Fin 12) { q // q ∈ S },
        DSA.UselessReduction B C → C.transitions ⊆ B.transitions := by
      intro B C hred
      induction hred with
      | refl _ => exact Finset.Subset.rfl
      | step _ _ ih =>
          exact ih.trans (fun t ht => ((DSA.mem_transitions_removeTransition _).mp ht).2)
    exact hgen _ _ hder.reduction
  have hAst : A.start = ⟨0, h0⟩ := by
    have hgen : ∀ B C : DSA (Fin 12) { q // q ∈ S },
        DSA.UselessReduction B C → C.start = B.start := by
      intro B C hred
      induction hred with
      | refl _ => rfl
      | step _ _ ih => exact ih.trans (DSA.removeTransition_start _ _)
    exact (hgen _ _ hder.reduction).trans (inducedDSA_start mStar S hst.start_mem)
  have hAacc : ∀ q : { r // r ∈ S }, q ∈ A.accept ↔ q.1 = 3 := by
    have hgen : ∀ B C : DSA (Fin 12) { q // q ∈ S },
        DSA.UselessReduction B C → C.accept = B.accept := by
      intro B C hred
      induction hred with
      | refl _ => rfl
      | step _ _ ih => exact ih.trans (DSA.removeTransition_accept _ _)
    intro q; rw [hgen _ _ hder.reduction, mem_inducedDSA_accept]; simp [mStar]
  let q₀ : { r // r ∈ S } := ⟨0, h0⟩
  let q₄ : { r // r ∈ S } := ⟨3, h3⟩
  let qp : { r // r ∈ S } := ⟨4, h4⟩
  have htr_sim : ∀ {r r' : { s // s ∈ S }} {l : List (Fin 12)},
      (r, l, r') ∈ A.transitions → IsSimpleWord mStar S r.1 r'.1 l :=
    fun ht => (mem_transitions_inducedDSA mStar S hst.start_mem).mp (hIsub ht)
  -- Step 1: Analyze `[1, 1] ∈ A.accepts` to get `(q₀, [1], qp)` and `(qp, [1], q₄)`.
  have h0_1_p : (q₀, [1], qp) ∈ A.transitions ∧ (qp, [1], q₄) ∈ A.transitions := by
    have h11 : [1, 1] ∈ A.accepts := by rw [hacc]; simp [DFA.mem_accepts, DFA.eval, mStar]
    obtain ⟨r, hr, hrun⟩ := (A.mem_accepts _).mp h11
    have hr3 : r = q₄ := Subtype.ext ((hAacc r).mp hr)
    subst hr3; rw [hAst] at hrun
    generalize hw_eq : ([1, 1] : List (Fin 12)) = w_all at hrun
    generalize hqt_eq : q₄ = qt at hrun
    cases hrun with
    | stop _ _ _ =>
      have : (3 : Fin 5) = 0 := congrArg Subtype.val hqt_eq
      exact absurd this (by decide)
    | @step _ s₁ _ l₁ w₁ w₂ _ hm₁ hrest₁ =>
      subst hqt_eq
      have hsim₁ := htr_sim hm₁.mem_transitions
      have hw₁_eq : w₁ = [1] ∧ w₂ = [1] := by
        cases w₁ with
        | nil => exact absurd rfl hm₁.word_ne_nil
        | cons a u =>
          have ha : a = 1 := (List.cons.inj hw_eq.symm).1
          subst ha
          cases u with
          | nil => exact ⟨rfl, (List.cons.inj hw_eq.symm).2⟩
          | cons b u' =>
            have hb : b = 1 := (List.cons.inj (List.cons.inj hw_eq.symm).2).1
            subst hb
            have hu' : u' = [] := by
              have hlen := congrArg List.length hw_eq
              simp only [List.length_cons, List.length_append, List.length_nil] at hlen
              exact List.eq_nil_of_length_eq_zero (by omega)
            subst hu'
            exfalso
            obtain ⟨x, hx⟩ := hm₁.isSuffix
            cases x with
            | nil =>
              simp only [List.nil_append] at hx; subst hx
              exact hsim₁.mid_not_mem 1 (by omega) (by simp) (by simpa [mStar] using h4)
            | cons _ x' =>
              cases x' with
              | nil =>
                have hl1 : l₁ = [1] := by simpa using (List.cons.inj hx).2
                subst hl1
                exact hm₁.no_proper_prefix [1] ⟨[1], rfl⟩ (by decide)
                  [1] s₁ hm₁.mem_transitions (List.suffix_refl [1])
              | cons _ _ =>
                have h1 := congrArg List.length hx
                have h2 := List.length_pos_of_ne_nil hsim₁.ne_nil
                simp only [List.length_cons, List.length_append, List.length_nil] at h1
                omega
      rcases hw₁_eq with ⟨rfl, rfl⟩
      have hl₁ : l₁ = [1] := eq_singleton_of_isSuffix_singleton hsim₁.ne_nil hm₁.isSuffix
      subst hl₁
      have hs₁ : s₁ = qp := Subtype.ext (by simpa [mStar] using hsim₁.evalFrom_eq.symm)
      subst hs₁
      generalize hw₂_eq : ([1] : List (Fin 12)) = w₂_all at hrest₁
      generalize hqt₂ : q₄ = qt₂ at hrest₁
      cases hrest₁ with
      | stop _ _ _ =>
        have : (3 : Fin 5) = 4 := congrArg Subtype.val hqt₂
        exact absurd this (by decide)
      | @step _ s₂ _ l₂ w₂₁ w₂₂ _ hm₂ _ =>
        subst hqt₂
        have hw₂₁ : w₂₁ = [1] ∧ w₂₂ = [] := by
          cases w₂₁ with
          | nil => exact absurd rfl hm₂.word_ne_nil
          | cons a u =>
            have ha : a = 1 := (List.cons.inj hw₂_eq.symm).1
            have hlen := congrArg List.length hw₂_eq
            simp only [List.length_cons, List.length_append, List.length_nil] at hlen
            have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hw₂₂ : w₂₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst ha hu hw₂₂; exact ⟨rfl, rfl⟩
        rcases hw₂₁ with ⟨rfl, rfl⟩
        have hl₂ : l₂ = [1] := eq_singleton_of_isSuffix_singleton
          (A.nonempty_label _ hm₂.mem_transitions) hm₂.isSuffix
        subst hl₂
        have hs₂ : s₂ = q₄ := Subtype.ext (by
          simpa [mStar] using (htr_sim hm₂.mem_transitions).evalFrom_eq.symm)
        subst hs₂
        exact ⟨hm₁.mem_transitions, hm₂.mem_transitions⟩
  -- Step 2: All 12 transitions `(q₄, [x], q₄)` belong to `A.transitions`.
  have hq₄_tr : ∀ x : Fin 12, (q₄, [x], q₄) ∈ A.transitions := by
    intro x
    have hmem : [1, 1, x] ∈ A.accepts := by rw [hacc]; simp [DFA.mem_accepts, DFA.eval, mStar]
    obtain ⟨r, hr, hrun⟩ := (A.mem_accepts _).mp hmem
    have hr3 : r = q₄ := Subtype.ext ((hAacc r).mp hr)
    subst hr3; rw [hAst] at hrun
    obtain ⟨rf, remf, hrun_x⟩ := A.exists_runFrom q₄ [x]
    have hrun_full : A.RunFrom q₀ [1, 1, x] rf remf :=
      DSA.RunFrom.step (isMove_singleton_of_mem h0_1_p.1)
        (DSA.RunFrom.step (isMove_singleton_of_mem h0_1_p.2) hrun_x)
    have ⟨hrf, hremf⟩ := hrun_full.unique hrun
    subst hrf hremf
    generalize hwx_eq : ([x] : List (Fin 12)) = wx_all at hrun_x
    cases hrun_x with
    | stop _ _ _ => exact absurd hwx_eq (List.cons_ne_nil x [])
    | @step _ s' _ lx wx wy _ hmx _ =>
      have hwx : wx = [x] ∧ wy = [] := by
        cases wx with
        | nil => exact absurd rfl hmx.word_ne_nil
        | cons a u =>
          have ha : a = x := (List.cons.inj hwx_eq.symm).1
          have hlen := congrArg List.length hwx_eq
          simp only [List.length_cons, List.length_append, List.length_nil] at hlen
          have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hwy : wy = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ha hu hwy; exact ⟨rfl, rfl⟩
      rcases hwx with ⟨rfl, rfl⟩
      have hlx : lx = [x] := eq_singleton_of_isSuffix_singleton
        (A.nonempty_label _ hmx.mem_transitions) hmx.isSuffix
      subst hlx
      have hs' : s' = q₄ := Subtype.ext (by
        have := (htr_sim hmx.mem_transitions).evalFrom_eq
        simpa [mStar, q₄] using this.symm)
      subst hs'
      exact hmx.mem_transitions
  -- Step 3: All 10 transitions `(qp, [c], q₀)` for `c ≥ 2` belong to `A.transitions`.
  have hqp_tr : ∀ c : Fin 12, 2 ≤ c.1 → (qp, [c], q₀) ∈ A.transitions := by
    intro c hc
    have hrun_1 : A.RunFrom q₀ [1] qp [] := by
      simpa only [List.append_nil] using
        DSA.RunFrom.step (isMove_singleton_of_mem h0_1_p.1)
          (DSA.RunFrom.stop qp [] (A.noMovePrefix_nil qp))
    exact mStar_must_have_c_edge hacc hAst hAacc htr_sim hrun_1 (isMove_singleton_of_mem h0_1_p.2)
      (by simpa using mStar_step_ge2 4 hc)
      (by
        have hc0 : c ≠ 0 := fun h => by subst h; omega
        have hc1 : c ≠ 1 := fun h => by subst h; omega
        simp [DFA.mem_accepts, DFA.eval, mStar, hc0, hc1])
      (fun x hx hne hxne => by
        have h1 := length_lt_of_isPrefix_ne hx hne
        have h2 := List.length_pos_of_ne_nil hxne
        simp only [List.length_singleton] at h1
        omega)
  -- Step 4: Analyze `[0, 1, 0] ∈ A.accepts` to get an extra state `s_ex ∈ {q₁, q₂}` with all 10
  -- transitions `(s_ex, [c], q₀)` for `c ≥ 2`.
  have hqp_no_0 : ¬ A.RunFrom qp [0] q₄ [] := by
    intro hrun
    generalize hw_eq : ([0] : List (Fin 12)) = w_all at hrun
    generalize hqt : q₄ = qt at hrun
    cases hrun with
    | stop _ _ _ => exact absurd hw_eq (by decide)
    | @step _ s' _ l w₁ w₂ _ hm hrest =>
      subst hqt
      have hw₁ : w₁ = [0] ∧ w₂ = [] := by
        cases w₁ with
        | nil => exact absurd rfl hm.word_ne_nil
        | cons a u =>
          have ha : a = 0 := (List.cons.inj hw_eq.symm).1
          have hlen := congrArg List.length hw_eq
          simp only [List.length_cons, List.length_append, List.length_nil] at hlen
          have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hw₂ : w₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst ha hu hw₂; exact ⟨rfl, rfl⟩
      rcases hw₁ with ⟨rfl, rfl⟩
      have hl : l = [0] := eq_singleton_of_isSuffix_singleton
        (A.nonempty_label _ hm.mem_transitions) hm.isSuffix
      subst hl
      have hs' : s' = qp := Subtype.ext (by
        simpa [mStar] using (htr_sim hm.mem_transitions).evalFrom_eq.symm)
      subst hs'
      have hqeq : (3 : Fin 5) = 4 :=
        congrArg Subtype.val (hrest.unique (DSA.RunFrom.stop qp [] (A.noMovePrefix_nil qp))).1
      exact absurd hqeq (by decide)
  have h10_extra : ∃ s_ex : { r // r ∈ S }, s_ex ≠ q₀ ∧ s_ex ≠ q₄ ∧ s_ex ≠ qp ∧
      ∀ c : Fin 12, 2 ≤ c.1 → (s_ex, [c], q₀) ∈ A.transitions := by
    have h_aba : [0, 1, 0] ∈ A.accepts := by rw [hacc]; simp [DFA.mem_accepts, DFA.eval, mStar]
    obtain ⟨r, hr, hrun⟩ := (A.mem_accepts _).mp h_aba
    have hr3 : r = q₄ := Subtype.ext ((hAacc r).mp hr)
    subst hr3; rw [hAst] at hrun
    generalize hw_eq : ([0, 1, 0] : List (Fin 12)) = w_all at hrun
    generalize hqt : q₄ = qt at hrun
    cases hrun with
    | stop _ _ _ => exact absurd hw_eq (by decide)
    | @step _ s₁ _ l₁ w₁ w₂ _ hm₁ hrest₁ =>
      subst hqt
      have hsim₁ := htr_sim hm₁.mem_transitions
      have hw₁_ne3 : w₁ ≠ [0, 1, 0] := by
        intro hw₁; subst hw₁
        obtain ⟨x, hx⟩ := hm₁.isSuffix
        cases x with
        | nil =>
          simp only [List.nil_append] at hx; subst hx
          rcases h12 with h1 | h2
          · exact hsim₁.mid_not_mem 1 (by omega) (by simp) (by simpa [mStar] using h1)
          · exact hsim₁.mid_not_mem 2 (by omega) (by simp) (by simpa [mStar] using h2)
        | cons _ x' =>
          cases x' with
          | nil =>
            have hl1 : l₁ = [1, 0] := by simpa using (List.cons.inj hx).2
            subst hl1
            exact hsim₁.mid_not_mem 1 (by omega) (by simp) (by simpa [mStar] using h4)
          | cons _ x'' =>
            cases x'' with
            | nil =>
              have hl1 : l₁ = [0] := by simpa using (List.cons.inj (List.cons.inj hx).2).2
              subst hl1
              exact hm₁.no_proper_prefix [0] ⟨[1, 0], rfl⟩ (by decide)
                [0] s₁ hm₁.mem_transitions (List.suffix_refl [0])
            | cons _ _ =>
              have h1 := congrArg List.length hx
              have h2 := List.length_pos_of_ne_nil hsim₁.ne_nil
              simp only [List.length_cons, List.length_append, List.length_nil] at h1
              omega
      have hsplit : (w₁ = [0] ∧ w₂ = [1, 0]) ∨ (w₁ = [0, 1] ∧ w₂ = [0]) := by
        cases w₁ with
        | nil => exact absurd rfl hm₁.word_ne_nil
        | cons a u =>
          have ha : a = 0 := (List.cons.inj hw_eq.symm).1
          subst ha
          cases u with
          | nil => exact Or.inl ⟨rfl, (List.cons.inj hw_eq.symm).2⟩
          | cons b u' =>
            have hb : b = 1 := (List.cons.inj (List.cons.inj hw_eq.symm).2).1
            subst hb
            cases u' with
            | nil => exact Or.inr ⟨rfl, (List.cons.inj (List.cons.inj hw_eq.symm).2).2⟩
            | cons c u'' =>
              have hc : c = 0 := (List.cons.inj (List.cons.inj (List.cons.inj hw_eq.symm).2).2).1
              have hlen := congrArg List.length hw_eq
              simp only [List.length_cons, List.length_append, List.length_nil] at hlen
              have hu'' : u'' = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hc hu''; exact absurd rfl hw₁_ne3
      rcases hsplit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- Case `w₁ = [0], w₂ = [1, 0]`: `s₁.1 = 1`.
        have hl₁ : l₁ = [0] := eq_singleton_of_isSuffix_singleton hsim₁.ne_nil hm₁.isSuffix
        subst hl₁
        have hs₁_val : s₁.1 = 1 := by simpa [mStar] using hsim₁.evalFrom_eq.symm
        have hrun_0 : A.RunFrom q₀ [0] s₁ [] := by
          simpa only [List.append_nil] using
            DSA.RunFrom.step hm₁ (DSA.RunFrom.stop s₁ [] (A.noMovePrefix_nil s₁))
        generalize hw₂_eq : ([1, 0] : List (Fin 12)) = w₂_all at hrest₁
        generalize hqt₂ : q₄ = qt₂ at hrest₁
        cases hrest₁ with
        | stop _ _ _ => exact absurd hw₂_eq (by decide)
        | @step _ s₂ _ l₂ w₂₁ w₂₂ _ hm₂ hrest₂ =>
          subst hqt₂
          have hsim₂ := htr_sim hm₂.mem_transitions
          have hsplit₂ : (w₂₁ = [1] ∧ w₂₂ = [0]) ∨ (w₂₁ = [1, 0] ∧ w₂₂ = []) := by
            cases w₂₁ with
            | nil => exact absurd rfl hm₂.word_ne_nil
            | cons a u =>
              have ha : a = 1 := (List.cons.inj hw₂_eq.symm).1
              subst ha
              cases u with
              | nil => exact Or.inl ⟨rfl, (List.cons.inj hw₂_eq.symm).2⟩
              | cons b u' =>
                have hb : b = 0 := (List.cons.inj (List.cons.inj hw₂_eq.symm).2).1
                have hlen := congrArg List.length hw₂_eq
                simp only [List.length_cons, List.length_append, List.length_nil] at hlen
                have hu' : u' = [] := List.eq_nil_of_length_eq_zero (by omega)
                have hw₂₂ : w₂₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst hb hu' hw₂₂; exact Or.inr ⟨rfl, rfl⟩
          rcases hsplit₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · -- Subcase `s₂.1 = 2`!
            have hl₂ : l₂ = [1] := eq_singleton_of_isSuffix_singleton hsim₂.ne_nil hm₂.isSuffix
            subst hl₂
            have hs₂_val : s₂.1 = 2 := by
              have := hsim₂.evalFrom_eq; rw [hs₁_val] at this; simpa [mStar] using this.symm
            have hrun_01 : A.RunFrom q₀ [0, 1] s₂ [] := by
              refine DSA.RunFrom.step hm₁ ?_
              simpa only [List.append_nil] using
                DSA.RunFrom.step hm₂ (DSA.RunFrom.stop s₂ [] (A.noMovePrefix_nil s₂))
            generalize hw₃_eq : ([0] : List (Fin 12)) = w₃_all at hrest₂
            generalize hqt₃ : q₄ = qt₃ at hrest₂
            cases hrest₂ with
            | stop _ _ _ => exact absurd hw₃_eq (by decide)
            | @step _ s₃ _ l₃ w₃₁ w₃₂ _ hm₃ _ =>
              subst hqt₃
              have hw₃₁ : w₃₁ = [0] ∧ w₃₂ = [] := by
                cases w₃₁ with
                | nil => exact absurd rfl hm₃.word_ne_nil
                | cons a u =>
                  have ha : a = 0 := (List.cons.inj hw₃_eq.symm).1
                  have hlen := congrArg List.length hw₃_eq
                  simp only [List.length_cons, List.length_append, List.length_nil] at hlen
                  have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
                  have hw₃₂ : w₃₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
                  subst ha hu hw₃₂; exact ⟨rfl, rfl⟩
              rcases hw₃₁ with ⟨rfl, rfl⟩
              have hl₃ : l₃ = [0] := eq_singleton_of_isSuffix_singleton
                (A.nonempty_label _ hm₃.mem_transitions) hm₃.isSuffix
              subst hl₃
              have hs₃ : s₃ = q₄ := Subtype.ext (by
                have := (htr_sim hm₃.mem_transitions).evalFrom_eq
                rw [hs₂_val] at this; simpa [mStar] using this.symm)
              subst hs₃
              refine ⟨s₂,
                fun h => absurd (show (0 : Fin 5) = 2 by rw [← hs₂_val, h]) (by decide),
                fun h => absurd (show (3 : Fin 5) = 2 by rw [← hs₂_val, h]) (by decide),
                fun h => absurd (show (4 : Fin 5) = 2 by rw [← hs₂_val, h]) (by decide),
                fun c hc => ?_⟩
              exact mStar_must_have_c_edge hacc hAst hAacc htr_sim hrun_01 hm₃
                (by rw [hs₂_val]; simpa using mStar_step_ge2 2 hc)
                (by
                  have hc0 : c ≠ 0 := fun h => by subst h; omega
                  simp [DFA.mem_accepts, DFA.eval, mStar, hc0])
                (fun x hx hne hxne => by
                  have h1 := length_lt_of_isPrefix_ne hx hne
                  have h2 := List.length_pos_of_ne_nil hxne
                  simp only [List.length_singleton] at h1
                  omega)
          · -- Subcase `s₁.1 = 1` moves directly to `q₄` on `[1, 0]`!
            have hs₂_eq : s₂ = q₄ :=
              (hrest₂.unique (DSA.RunFrom.stop s₂ [] (A.noMovePrefix_nil s₂))).1.symm
            subst hs₂_eq
            have hl₂ : l₂ = [1, 0] := by
              obtain ⟨x, hx⟩ := hm₂.isSuffix
              cases x with
              | nil => simpa using hx
              | cons _ x' =>
                cases x' with
                | nil =>
                  exfalso
                  have hl2 : l₂ = [0] := by simpa using (List.cons.inj hx).2
                  subst hl2
                  have hev := hsim₂.evalFrom_eq
                  rw [hs₁_val] at hev
                  have : mStar.evalFrom 1 [0] = 1 := by decide
                  rw [this] at hev
                  exact absurd (show (1 : Fin 5) = 3 from hev) (by decide)
                | cons _ _ =>
                  have h1 := congrArg List.length hx
                  have h2 := List.length_pos_of_ne_nil hsim₂.ne_nil
                  simp only [List.length_cons, List.length_append, List.length_nil] at h1
                  omega
            subst hl₂
            have h2not : (2 : Fin 5) ∉ S := fun h2 =>
              hsim₂.mid_not_mem 1 (by omega) (by simp) (by rw [hs₁_val]; simpa [mStar] using h2)
            refine ⟨s₁,
              fun h => absurd (show (0 : Fin 5) = 1 by rw [← hs₁_val, h]) (by decide),
              fun h => absurd (show (3 : Fin 5) = 1 by rw [← hs₁_val, h]) (by decide),
              fun h => absurd (show (4 : Fin 5) = 1 by rw [← hs₁_val, h]) (by decide),
              fun c hc => ?_⟩
            exact mStar_must_have_c_edge hacc hAst hAacc htr_sim hrun_0 hm₂
              (by rw [hs₁_val]; simpa using mStar_step_ge2 1 hc)
              (by
                have hc0 : c ≠ 0 := fun h => by subst h; omega
                have hc1 : c ≠ 1 := fun h => by subst h; omega
                simp [DFA.mem_accepts, DFA.eval, mStar, hc0, hc1])
              (fun x hx hne hxne l' q'' ht' hsuf => by
                have hxlen : x.length < 2 := length_lt_of_isPrefix_ne hx hne
                cases x with
                | nil => exact absurd rfl hxne
                | cons d x' =>
                  cases x' with
                  | nil =>
                    obtain ⟨r', hr'⟩ := hx
                    have hd : d = 1 := (List.cons.inj hr').1
                    subst hd
                    have hsim' := htr_sim ht'
                    obtain ⟨z, hz⟩ := hsuf
                    cases z with
                    | nil =>
                      simp only [List.nil_append] at hz; subst hz
                      have hstepc : mStar.step 1 c = 0 := by simpa using mStar_step_ge2 1 hc
                      exact hsim'.mid_not_mem 1 (by omega) (by simp) (by
                        rw [hs₁_val]
                        simp only [List.take_succ_cons, List.take_zero, DFA.evalFrom_cons,
                          DFA.evalFrom_nil, hstepc]
                        exact h0)
                    | cons _ z' =>
                      cases z' with
                      | nil =>
                        have hl' : l' = [1] := by simpa using (List.cons.inj hz).2
                        subst hl'
                        have hev := hsim'.evalFrom_eq
                        rw [hs₁_val] at hev
                        have : mStar.evalFrom 1 [1] = 2 := by decide
                        rw [this] at hev
                        exact h2not (hev ▸ q''.2)
                      | cons _ _ =>
                        have h1 := congrArg List.length hz
                        have h2 := List.length_pos_of_ne_nil hsim'.ne_nil
                        simp only [List.length_cons, List.length_append, List.length_nil] at h1
                        omega
                  | cons _ _ => simp at hxlen; omega)
      · -- Case `w₁ = [0, 1], w₂ = [0]`: `s₁.1 = 2`.
        have hl₁ : l₁ = [0, 1] := by
          obtain ⟨x, hx⟩ := hm₁.isSuffix
          cases x with
          | nil => simpa using hx
          | cons _ x' =>
            cases x' with
            | nil =>
              exfalso
              have hl1 : l₁ = [1] := by simpa using (List.cons.inj hx).2
              subst hl1
              have hs₁ : s₁ = qp := Subtype.ext (by simpa [mStar] using hsim₁.evalFrom_eq.symm)
              subst hs₁
              exact hqp_no_0 hrest₁
            | cons _ _ =>
              have h1 := congrArg List.length hx
              have h2 := List.length_pos_of_ne_nil hsim₁.ne_nil
              simp only [List.length_cons, List.length_append, List.length_nil] at h1
              omega
        subst hl₁
        have hs₁_val : s₁.1 = 2 := by simpa [mStar] using hsim₁.evalFrom_eq.symm
        have hrun_01 : A.RunFrom q₀ [0, 1] s₁ [] := by
          simpa only [List.append_nil] using
            DSA.RunFrom.step hm₁ (DSA.RunFrom.stop s₁ [] (A.noMovePrefix_nil s₁))
        generalize hw₂_eq : ([0] : List (Fin 12)) = w₂_all at hrest₁
        generalize hqt₂ : q₄ = qt₂ at hrest₁
        cases hrest₁ with
        | stop _ _ _ => exact absurd hw₂_eq (by decide)
        | @step _ s₂ _ l₂ w₂₁ w₂₂ _ hm₂ _ =>
          subst hqt₂
          have hw₂₁ : w₂₁ = [0] ∧ w₂₂ = [] := by
            cases w₂₁ with
            | nil => exact absurd rfl hm₂.word_ne_nil
            | cons a u =>
              have ha : a = 0 := (List.cons.inj hw₂_eq.symm).1
              have hlen := congrArg List.length hw₂_eq
              simp only [List.length_cons, List.length_append, List.length_nil] at hlen
              have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
              have hw₂₂ : w₂₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst ha hu hw₂₂; exact ⟨rfl, rfl⟩
          rcases hw₂₁ with ⟨rfl, rfl⟩
          have hl₂ : l₂ = [0] := eq_singleton_of_isSuffix_singleton
            (A.nonempty_label _ hm₂.mem_transitions) hm₂.isSuffix
          subst hl₂
          have hs₂ : s₂ = q₄ := Subtype.ext (by
            have := (htr_sim hm₂.mem_transitions).evalFrom_eq
            rw [hs₁_val] at this; simpa [mStar] using this.symm)
          subst hs₂
          refine ⟨s₁,
            fun h => absurd (show (0 : Fin 5) = 2 by rw [← hs₁_val, h]) (by decide),
            fun h => absurd (show (3 : Fin 5) = 2 by rw [← hs₁_val, h]) (by decide),
            fun h => absurd (show (4 : Fin 5) = 2 by rw [← hs₁_val, h]) (by decide),
            fun c hc => ?_⟩
          exact mStar_must_have_c_edge hacc hAst hAacc htr_sim hrun_01 hm₂
            (by rw [hs₁_val]; simpa using mStar_step_ge2 2 hc)
            (by
              have hc0 : c ≠ 0 := fun h => by subst h; omega
              simp [DFA.mem_accepts, DFA.eval, mStar, hc0])
            (fun x hx hne hxne => by
              have h1 := length_lt_of_isPrefix_ne hx hne
              have h2 := List.length_pos_of_ne_nil hxne
              simp only [List.length_singleton] at h1
              omega)
  -- Step 5: Count states (`≥ 4`) and `12 + 10 + 10 = 32` disjoint length-1 transitions (`≥ 64`).
  obtain ⟨s_ex, hne0, hne4, hnep, hs_ex_tr⟩ := h10_extra
  have hcard_S : 4 ≤ Fintype.card { r // r ∈ S } := by
    have h4set : ({q₀, q₄, qp, s_ex} : Finset { r // r ∈ S }).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact hnep.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => absurd (show (3 : Fin 5) = 4 from congrArg Subtype.val h) (by decide),
          hne4.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => absurd (show (0 : Fin 5) = 3 from congrArg Subtype.val h) (by decide),
          fun h => absurd (show (0 : Fin 5) = 4 from congrArg Subtype.val h) (by decide),
          hne0.symm⟩
    calc 4 = ({q₀, q₄, qp, s_ex} : Finset { r // r ∈ S }).card := h4set.symm
      _ ≤ Fintype.card { r // r ∈ S } := Finset.card_le_univ _
  let bigC : Finset (Fin 12) := Finset.univ.filter fun c : Fin 12 => 2 ≤ c.1
  have hbigC_card : bigC.card = 10 := by decide
  let T1 := Finset.univ.image fun x : Fin 12 => (q₄, [x], q₄)
  let T2 := bigC.image fun c : Fin 12 => (qp, [c], q₀)
  let T3 := bigC.image fun c : Fin 12 => (s_ex, [c], q₀)
  have hT1_card : T1.card = 12 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      simpa using (Prod.mk.inj (Prod.mk.inj h).2).1)]
    simp
  have hT2_card : T2.card = 10 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      simpa using (Prod.mk.inj (Prod.mk.inj h).2).1), hbigC_card]
  have hT3_card : T3.card = 10 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      simpa using (Prod.mk.inj (Prod.mk.inj h).2).1), hbigC_card]
  have hdisj12 : Disjoint T1 T2 := Finset.disjoint_left.mpr fun t h1 h2 => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2
    exact absurd (show (4 : Fin 5) = 3 from congrArg Subtype.val (Prod.mk.inj he).1) (by decide)
  have hdisj123 : Disjoint (T1 ∪ T2) T3 := Finset.disjoint_left.mpr fun t h12 h3 => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h1; exact hne4 (Prod.mk.inj he).1.symm
    · obtain ⟨_, _, he⟩ := Finset.mem_image.mp h2; exact hnep (Prod.mk.inj he).1.symm
  have hTsub : T1 ∪ T2 ∪ T3 ⊆ A.transitions := by
    intro t ht
    rcases Finset.mem_union.mp ht with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1; exact hq₄_tr x
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h2
        exact hqp_tr c (Finset.mem_filter.mp hc).2
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h3
      exact hs_ex_tr c (Finset.mem_filter.mp hc).2
  have hTcard : (T1 ∪ T2 ∪ T3).card = 32 := by
    rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12,
      hT1_card, hT2_card, hT3_card]
  have htr_card : 32 ≤ A.transitions.card :=
    calc 32 = (T1 ∪ T2 ∪ T3).card := hTcard.symm
      _ ≤ A.transitions.card := Finset.card_le_card hTsub
  have hlen_sum : A.transitions.card ≤ A.transitions.sum (fun t => t.2.1.length) := by
    calc A.transitions.card = A.transitions.sum (fun _ => 1) := by simp
      _ ≤ A.transitions.sum (fun t => t.2.1.length) :=
        Finset.sum_le_sum fun t ht => List.length_pos_of_ne_nil (A.nonempty_label t ht)
  rw [DSA.size_eq]
  omega

end Papers.arxiv_2410_22761
