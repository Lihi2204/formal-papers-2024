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

public import Papers.arxiv_2410_22761.CanonicalLowerBound

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Canonical Minimal DFA Need Not Derive a Minimal DSA (Section 6, Figures 12–13)

This module constructs the language-equivalent 6-state DFA `mStarStar` (`M**` of Figure 13 /
`fig:m-star-star`, `main.tex:1696-1778`) obtained from `mStar` by splitting state `p` into two
equivalent states `p'` and `p`, proves that `mStarStarDSA` (size `63`) is derived from `mStarStar`
using `S** = {q₀, q₄, p}`, and combines this with `mStar_derived_size_ge` (`≥ 68`) to prove
`canonical_dfa_need_not_derive_minimal_dsa`.
-/

public section

namespace Papers.arxiv_2410_22761

/-- Language-equivalent 6-state DFA `M**` of Figure 13 over `Fin 12`:
`0 = q₀`, `1 = q₁`, `2 = q₂`, `3 = q₄` (accepting), `4 = p'`, `5 = p`. -/
def mStarStar : DFA (Fin 12) (Fin 6) where
  start := 0
  accept := {3}
  step q a :=
    match q.1 with
    | 0 => if a = 0 then 1 else if a = 1 then 4 else 0
    | 1 => if a = 0 then 1 else if a = 1 then 2 else 0
    | 2 => if a = 0 then 3 else 0
    | 3 => 3
    | 4 => if a = 0 then 5 else if a = 1 then 3 else 0
    | _ => if a = 0 then 4 else if a = 1 then 3 else 0

private theorem mStarStar_step_ge2 (q : Fin 6) {c : Fin 12} (hc : 2 ≤ c.1) :
    mStarStar.step q c = if q = 3 then 3 else 0 := by
  have hc0 : c ≠ 0 := fun h => by subst h; omega
  have hc1 : c ≠ 1 := fun h => by subst h; omega
  fin_cases q <;> simp [mStarStar, hc0, hc1]

private def mStarStarProj (q : Fin 6) : Fin 5 :=
  if h : q.1 < 5 then ⟨q.1, h⟩ else 4

/-- `M**` accepts the same language as `M*`. -/
theorem mStarStar_accepts_eq : mStarStar.accepts = mStar.accepts := by
  have hstep : ∀ q : Fin 6, ∀ a : Fin 12,
      mStarStarProj (mStarStar.step q a) = mStar.step (mStarStarProj q) a := by
    intro q a
    by_cases ha0 : a = 0
    · subst ha0; fin_cases q <;> decide
    · by_cases ha1 : a = 1
      · subst ha1; fin_cases q <;> decide
      · have hge2 : 2 ≤ a.1 := by
          have : a.1 ≠ 0 := fun h => ha0 (Fin.ext h)
          have : a.1 ≠ 1 := fun h => ha1 (Fin.ext h)
          omega
        rw [mStarStar_step_ge2 q hge2, mStar_step_ge2 _ hge2]
        fin_cases q <;> decide
  have heval : ∀ (q : Fin 6) (w : List (Fin 12)),
      mStarStarProj (mStarStar.evalFrom q w) = mStar.evalFrom (mStarStarProj q) w := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons a w ih => simp only [DFA.evalFrom_cons, ih, hstep]
  ext w
  simp only [DFA.mem_accepts, DFA.eval]
  have h0 : mStarStarProj mStarStar.start = mStar.start := by decide
  have hacc : ∀ q : Fin 6, q ∈ mStarStar.accept ↔ mStarStarProj q ∈ mStar.accept := by
    intro q; fin_cases q <;> simp [mStarStar, mem_mStar_accept, mStarStarProj]
  rw [hacc, heval, h0]

/-- Underlying finite set `S** = {q₀, q₄, p}` in `M**` (Figure 13). -/
def mStarStarFinset : Finset (Fin 6) := {0, 3, 5}

/-- The suffix-tracking set `S** = {q₀, q₄, p}` in `M**` (Figure 13). -/
abbrev mStarStarSet : Set (Fin 6) := (mStarStarFinset : Set (Fin 6))

private theorem mem_mStarStarSet {x : Fin 6} : x ∈ mStarStarSet ↔ x = 0 ∨ x = 3 ∨ x = 5 := by
  simp [mStarStarSet, mStarStarFinset]

private theorem mStarStar_simpleWord_cases {r : Fin 6} (hr : r ∈ mStarStarSet)
    {s : Fin 6} {w : List (Fin 12)} (hsim : IsSimpleWord mStarStar mStarStarSet r s w) :
    (r = 0 ∧ (
      (s = 1 ∧ w = [0]) ∨
      (s = 2 ∧ w = [0, 1]) ∨
      (s = 4 ∧ w = [1]) ∨
      (s = 0 ∧ ∃ c : Fin 12, 2 ≤ c.1 ∧ (w = [c] ∨ w = [0, c] ∨ w = [1, c] ∨ w = [0, 1, c])) ∨
      (s = 0 ∧ w = [0, 1, 1]) ∨
      (s = 5 ∧ w = [1, 0]) ∨
      (s = 3 ∧ (w = [1, 1] ∨ w = [0, 1, 0])))) ∨
    (r = 5 ∧ (
      (s = 4 ∧ w = [0]) ∨
      (s = 3 ∧ (w = [1] ∨ w = [0, 1])) ∨
      (s = 0 ∧ ∃ c : Fin 12, 2 ≤ c.1 ∧ (w = [c] ∨ w = [0, c])) ∨
      (s = 5 ∧ w = [0, 0]))) ∨
    (r = 3 ∧ s = 3 ∧ ∃ a : Fin 12, w = [a]) := by
  have hge2_of_ne : ∀ a : Fin 12, a ≠ 0 → a ≠ 1 → 2 ≤ a.1 := fun a h0 h1 => by
    have : a.1 ≠ 0 := fun h => h0 (Fin.ext h)
    have : a.1 ≠ 1 := fun h => h1 (Fin.ext h)
    omega
  cases w with
  | nil => exact absurd rfl hsim.ne_nil
  | cons a₁ w₁ =>
    rcases mem_mStarStarSet.mp hr with rfl | rfl | rfl
    · cases w₁ with
      | nil =>
        have hev := hsim.evalFrom_eq
        by_cases ha0 : a₁ = 0
        · subst ha0; left; exact ⟨rfl, Or.inl ⟨by simpa [mStarStar] using hev.symm, rfl⟩⟩
        · by_cases ha1 : a₁ = 1
          · subst ha1; left
            exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨by simpa [mStarStar] using hev.symm, rfl⟩))⟩
          · have hge2 := hge2_of_ne a₁ ha0 ha1
            left
            refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, a₁, hge2, Or.inl rfl⟩)))⟩
            have hs : mStarStar.step 0 a₁ = 0 := by simpa using mStarStar_step_ge2 0 hge2
            simpa [hs] using hev.symm
      | cons a₂ w₂ =>
        have h1not := hsim.mid_not_mem 1 (by omega) (by simp)
        by_cases ha0 : a₁ = 0
        · subst ha0
          cases w₂ with
          | nil =>
            have hev := hsim.evalFrom_eq
            by_cases hb0 : a₂ = 0
            · subst hb0
              have hc := hsim.no_cycle 1 2 (by omega) (by simp) (by simp [mStarStar])
              omega
            · by_cases hb1 : a₂ = 1
              · subst hb1; left
                exact ⟨rfl, Or.inr (Or.inl ⟨by simpa [mStarStar] using hev.symm, rfl⟩)⟩
              · have hge2 := hge2_of_ne a₂ hb0 hb1
                left
                refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, a₂, hge2, Or.inr (Or.inl rfl)⟩)))⟩
                have hs : mStarStar.step 1 a₂ = 0 := by simpa using mStarStar_step_ge2 1 hge2
                have h01 : mStarStar.step 0 0 = 1 := by decide
                simpa [h01, hs] using hev.symm
          | cons a₃ w₃ =>
            have h2not := hsim.mid_not_mem 2 (by omega) (by simp)
            by_cases hb0 : a₂ = 0
            · subst hb0
              have hc := hsim.no_cycle 1 2 (by omega) (by simp) (by simp [mStarStar])
              omega
            · by_cases hb1 : a₂ = 1
              · subst hb1
                cases w₃ with
                | nil =>
                  have hev := hsim.evalFrom_eq
                  by_cases hc0 : a₃ = 0
                  · subst hc0; left
                    exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      ⟨by simpa [mStarStar] using hev.symm, Or.inr rfl⟩)))))⟩
                  · by_cases hc1 : a₃ = 1
                    · subst hc1; left
                      exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                        ⟨by simpa [mStarStar] using hev.symm, rfl⟩))))⟩
                    · have hge2 := hge2_of_ne a₃ hc0 hc1
                      left
                      refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl
                        ⟨?_, a₃, hge2, Or.inr (Or.inr (Or.inr rfl))⟩)))⟩
                      have hs : mStarStar.step 2 a₃ = 0 := by simpa using mStarStar_step_ge2 2 hge2
                      have h01 : mStarStar.step 0 0 = 1 := by decide
                      have h12 : mStarStar.step 1 1 = 2 := by decide
                      simpa [h01, h12, hs] using hev.symm
                | cons _ _ =>
                  exfalso
                  have h3not := hsim.mid_not_mem 3 (by omega) (by simp)
                  have h01 : mStarStar.step 0 0 = 1 := by decide
                  have h12 : mStarStar.step 1 1 = 2 := by decide
                  have h3in : mStarStar.evalFrom 0 [0, 1, a₃] ∈ mStarStarSet := by
                    simp only [DFA.evalFrom_cons, DFA.evalFrom_nil, h01, h12, mem_mStarStarSet]
                    by_cases hc0 : a₃ = 0
                    · subst hc0; right; left; decide
                    · left; simp [mStarStar, hc0]
                  exact h3not h3in
              · exfalso
                have hge2 := hge2_of_ne a₂ hb0 hb1
                have hs : mStarStar.step 1 a₂ = 0 := by simpa using mStarStar_step_ge2 1 hge2
                have h01 : mStarStar.step 0 0 = 1 := by decide
                exact h2not (by simpa [h01, hs, mem_mStarStarSet])
        · by_cases ha1 : a₁ = 1
          · subst ha1
            cases w₂ with
            | nil =>
              have hev := hsim.evalFrom_eq
              by_cases hb0 : a₂ = 0
              · subst hb0; left
                exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨by simpa [mStarStar] using hev.symm, rfl⟩)))))⟩
              · by_cases hb1 : a₂ = 1
                · subst hb1; left
                  exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨by simpa [mStarStar] using hev.symm, Or.inl rfl⟩)))))⟩
                · have hge2 := hge2_of_ne a₂ hb0 hb1
                  left
                  refine ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨?_, a₂, hge2, Or.inr (Or.inr (Or.inl rfl))⟩)))⟩
                  have hs : mStarStar.step 4 a₂ = 0 := by simpa using mStarStar_step_ge2 4 hge2
                  have h04 : mStarStar.step 0 1 = 4 := by decide
                  simpa [h04, hs] using hev.symm
            | cons _ _ =>
              exfalso
              have h2not := hsim.mid_not_mem 2 (by omega) (by simp)
              have h04 : mStarStar.step 0 1 = 4 := by decide
              have h2in : mStarStar.evalFrom 0 [1, a₂] ∈ mStarStarSet := by
                simp only [DFA.evalFrom_cons, DFA.evalFrom_nil, h04, mem_mStarStarSet]
                by_cases hb0 : a₂ = 0
                · subst hb0; right; right; decide
                · by_cases hb1 : a₂ = 1
                  · subst hb1; right; left; decide
                  · left; simpa using mStarStar_step_ge2 4 (hge2_of_ne a₂ hb0 hb1)
              exact h2not h2in
          · exfalso
            have hs : mStarStar.step 0 a₁ = 0 := by
              simpa using mStarStar_step_ge2 0 (hge2_of_ne a₁ ha0 ha1)
            exact h1not (by simpa [hs, mem_mStarStarSet])
    · cases w₁ with
      | nil =>
        right; right
        exact ⟨rfl, by simpa [mStarStar] using hsim.evalFrom_eq.symm, a₁, rfl⟩
      | cons _ _ =>
        exfalso
        exact hsim.mid_not_mem 1 (by omega) (by simp) (by
          simp only [List.take_succ_cons, List.take_zero, DFA.evalFrom_cons, DFA.evalFrom_nil]
          exact mem_mStarStarSet.mpr (Or.inr (Or.inl (by simp [mStarStar]))))
    · cases w₁ with
      | nil =>
        have hev := hsim.evalFrom_eq
        by_cases ha0 : a₁ = 0
        · subst ha0; right; left; exact ⟨rfl, Or.inl ⟨by simpa [mStarStar] using hev.symm, rfl⟩⟩
        · by_cases ha1 : a₁ = 1
          · subst ha1; right; left
            exact ⟨rfl, Or.inr (Or.inl ⟨by simpa [mStarStar] using hev.symm, Or.inl rfl⟩)⟩
          · have hge2 := hge2_of_ne a₁ ha0 ha1
            right; left
            refine ⟨rfl, Or.inr (Or.inr (Or.inl ⟨?_, a₁, hge2, Or.inl rfl⟩))⟩
            have hs : mStarStar.step 5 a₁ = 0 := by simpa using mStarStar_step_ge2 5 hge2
            simpa [hs] using hev.symm
      | cons a₂ w₂ =>
        have h1not := hsim.mid_not_mem 1 (by omega) (by simp)
        by_cases ha0 : a₁ = 0
        · subst ha0
          cases w₂ with
          | nil =>
            have hev := hsim.evalFrom_eq
            by_cases hb0 : a₂ = 0
            · subst hb0; right; left
              exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨by simpa [mStarStar] using hev.symm, rfl⟩))⟩
            · by_cases hb1 : a₂ = 1
              · subst hb1; right; left
                exact ⟨rfl, Or.inr (Or.inl ⟨by simpa [mStarStar] using hev.symm, Or.inr rfl⟩)⟩
              · have hge2 := hge2_of_ne a₂ hb0 hb1
                right; left
                refine ⟨rfl, Or.inr (Or.inr (Or.inl ⟨?_, a₂, hge2, Or.inr rfl⟩))⟩
                have hs : mStarStar.step 4 a₂ = 0 := by simpa using mStarStar_step_ge2 4 hge2
                have h54 : mStarStar.step 5 0 = 4 := by decide
                simpa [h54, hs] using hev.symm
          | cons _ _ =>
            exfalso
            have h2not := hsim.mid_not_mem 2 (by omega) (by simp)
            have h54 : mStarStar.step 5 0 = 4 := by decide
            have h2in : mStarStar.evalFrom 5 [0, a₂] ∈ mStarStarSet := by
              simp only [DFA.evalFrom_cons, DFA.evalFrom_nil, h54, mem_mStarStarSet]
              by_cases hb0 : a₂ = 0
              · subst hb0; right; right; decide
              · by_cases hb1 : a₂ = 1
                · subst hb1; right; left; decide
                · left; simpa using mStarStar_step_ge2 4 (hge2_of_ne a₂ hb0 hb1)
            exact h2not h2in
        · exfalso
          have h1in : mStarStar.evalFrom 5 [a₁] ∈ mStarStarSet := by
            simp only [DFA.evalFrom_cons, DFA.evalFrom_nil, mem_mStarStarSet]
            by_cases ha1 : a₁ = 1
            · subst ha1; right; left; decide
            · left; simpa using mStarStar_step_ge2 5 (hge2_of_ne a₁ ha0 ha1)
          exact h1not h1in

/-- `S** = {q₀, q₄, p}` is a suffix-tracking set of `M**` (Figure 13). -/
theorem mStarStarSet_isSuffixTracking : IsSuffixTrackingSet mStarStar mStarStarSet where
  start_mem := mem_mStarStarSet.mpr (Or.inl rfl)
  accept_subset := fun q hq => by
    simp only [mStarStar, Set.mem_singleton_iff] at hq
    rw [mem_mStarStarSet]; exact Or.inr (Or.inl hq)
  suffix_compatible := by
    rw [allTransitionsSuffixCompatible_iff]
    intro q a
    rw [isSuffixCompatibleTransition_iff]
    by_cases hq : q ∈ mStarStarSet
    · exact Or.inl hq
    by_cases hqa : mStarStar.step q a ∈ mStarStarSet
    · exact Or.inr (Or.inl hqa)
    right; right
    have hq1 : q = 1 ∧ (a = 0 ∨ a = 1) := by
      by_cases ha0 : a = 0
      · subst ha0; fin_cases q <;> simp_all [mStarStar, mStarStarSet, mStarStarFinset]
      · by_cases ha1 : a = 1
        · subst ha1; fin_cases q <;> simp_all [mStarStar, mStarStarSet, mStarStarFinset]
        · exfalso
          have hge2 : 2 ≤ a.1 := by
            have : a.1 ≠ 0 := fun h => ha0 (Fin.ext h)
            have : a.1 ≠ 1 := fun h => ha1 (Fin.ext h)
            omega
          have hs := mStarStar_step_ge2 q hge2
          rw [hs] at hqa
          split_ifs at hqa <;> exact hqa (mem_mStarStarSet.mpr (by simp))
    rcases hq1 with ⟨rfl, rfl | rfl⟩
    · intro r hr s hsim
      have h0s : r = 0 ∧ s = [0] := by
        rcases mStarStar_simpleWord_cases hr hsim with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h, _⟩
        · rcases h with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact ⟨rfl, rfl⟩
          all_goals exact absurd h (by decide)
        · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
        · exact absurd h (by decide)
      rcases h0s with ⟨rfl, rfl⟩
      refine ⟨[0], by simpa [mStarStar] using isSimpleWord_singleton mStarStar mStarStarSet 0 0,
        ⟨[0], rfl⟩, fun g hg hgsuf => ?_⟩
      obtain ⟨qg, hg_sim⟩ := mem_simpleWordsFrom.mp hg
      obtain ⟨x, hx⟩ := hgsuf
      cases x with
      | nil =>
        simp only [List.nil_append] at hx; subst hx
        have hc := hg_sim.no_cycle 1 2 (by omega) (by simp) (by decide)
        omega
      | cons _ _ =>
        have hlen := congrArg List.length hx
        have hpos := List.length_pos_of_ne_nil hg_sim.ne_nil
        simp only [List.length_cons, List.length_append, List.length_nil] at hlen
        simp only [List.length_singleton]
        omega
    · intro r hr s hsim
      have h0s : r = 0 ∧ s = [0] := by
        rcases mStarStar_simpleWord_cases hr hsim with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h, _⟩
        · rcases h with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact ⟨rfl, rfl⟩
          all_goals exact absurd h (by decide)
        · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
        · exact absurd h (by decide)
      rcases h0s with ⟨rfl, rfl⟩
      refine ⟨[0, 1], ?_, List.suffix_refl [0, 1], fun g _ hs => hs.length_le⟩
      refine isSimpleWord_iff.mpr ⟨by decide, by decide, ?_, ?_⟩
      · intro i hi hlt
        simp only [List.length_cons, List.length_nil] at hlt
        have hi1 : i = 1 := by omega
        subst hi1
        simp [mStarStar, mStarStarSet, mStarStarFinset]
      · intro i j hij hj heq
        simp only [List.length_cons, List.length_nil] at hj ⊢
        have hi2 : i < 2 := by omega
        interval_cases i <;> interval_cases j <;> exact absurd heq (by decide)
  well_formed := by
    rw [isWellFormedSet_iff]
    intro r hr q hq s hsNot l b hl hb hlb
    have hl_cases := mStarStar_simpleWord_cases hr hl
    have hb_cases := mStarStar_simpleWord_cases hr hb
    have hq_mem : q = 0 ∨ q = 3 ∨ q = 5 := mem_mStarStarSet.mp hq
    have hs_mem : s ≠ 0 ∧ s ≠ 3 ∧ s ≠ 5 := by
      rw [mem_mStarStarSet, not_or, not_or] at hsNot
      exact ⟨hsNot.1, hsNot.2.1, hsNot.2.2⟩
    rcases hl_cases with ⟨rfl, hl0⟩ | ⟨rfl, hl5⟩ | ⟨rfl, _, a, rfl⟩
    · have hb_w : b = [0] ∨ b = [0, 1] ∨ b = [1] := by
        rcases hb_cases with ⟨_, hb0⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · rcases hb0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          all_goals first
            | exact absurd h hs_mem.1
            | exact absurd h hs_mem.2.1
            | exact absurd h hs_mem.2.2
        all_goals exact absurd h (by decide)
      rcases hl0 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, c, hc, hlc⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
          ⟨_, rfl | rfl⟩
      · rcases hq_mem with hq0 | hq3 | hq5 <;>
          first
          | exact absurd (h.symm.trans hq0) (by decide)
          | exact absurd (h.symm.trans hq3) (by decide)
          | exact absurd (h.symm.trans hq5) (by decide)
      · rcases hq_mem with hq0 | hq3 | hq5 <;>
          first
          | exact absurd (h.symm.trans hq0) (by decide)
          | exact absurd (h.symm.trans hq3) (by decide)
          | exact absurd (h.symm.trans hq5) (by decide)
      · rcases hq_mem with hq0 | hq3 | hq5 <;>
          first
          | exact absurd (h.symm.trans hq0) (by decide)
          | exact absurd (h.symm.trans hq3) (by decide)
          | exact absurd (h.symm.trans hq5) (by decide)
      · have hcmem : c ∈ b := by
          rcases hlc with rfl | rfl | rfl | rfl <;> exact hlb.subset (by simp)
        rcases hb_w with rfl | rfl | rfl <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hcmem;
           rcases hcmem with rfl | rfl <;> omega)
      · rcases hb_w with rfl | rfl | rfl <;> (have := hlb.length_le; simp at this)
      · rcases hb_w with rfl | rfl | rfl
        · have := hlb.length_le; simp at this
        · obtain ⟨u, hu⟩ := hlb
          cases u with
          | nil => exact absurd hu (by decide)
          | cons _ _ => have := congrArg List.length hu; simp at this
        · have := hlb.length_le; simp at this
      · rcases hb_w with rfl | rfl | rfl
        · have := hlb.length_le; simp at this
        · obtain ⟨u, hu⟩ := hlb
          cases u with
          | nil => exact absurd hu (by decide)
          | cons _ _ => have := congrArg List.length hu; simp at this
        · have := hlb.length_le; simp at this
      · rcases hb_w with rfl | rfl | rfl <;> (have := hlb.length_le; simp at this)
    · have hb_w : b = [0] := by
        rcases hb_cases with ⟨h, _⟩ | ⟨_, hb5⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · rcases hb5 with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · rfl
          · exact absurd h hs_mem.2.1
          · exact absurd h hs_mem.1
          · exact absurd h hs_mem.2.2
        · exact absurd h (by decide)
      subst hb_w
      rcases hl5 with ⟨h, _⟩ | ⟨_, rfl | rfl⟩ | ⟨_, c, hc, rfl | rfl⟩ | ⟨_, rfl⟩
      · rcases hq_mem with hq0 | hq3 | hq5 <;>
          first
          | exact absurd (h.symm.trans hq0) (by decide)
          | exact absurd (h.symm.trans hq3) (by decide)
          | exact absurd (h.symm.trans hq5) (by decide)
      · have hmem : (1 : Fin 12) ∈ ([0] : List (Fin 12)) := hlb.subset (by simp)
        simp at hmem
      · have := hlb.length_le; simp at this
      · have hmem : c ∈ ([0] : List (Fin 12)) := hlb.subset (by simp)
        simp only [List.mem_singleton] at hmem; subst hmem; omega
      · have := hlb.length_le; simp at this
      · have := hlb.length_le; simp at this
    · rcases hb_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact hs_mem.2.1 h

/-- The DSA `A**` of Figure 13 derived from `M**` using `S** = {q₀, q₄, p}`, of total size `63`. -/
def mStarStarDSA : DSA (Fin 12) { q : Fin 6 // q ∈ mStarStarSet } :=
  let q₀ : { q : Fin 6 // q ∈ mStarStarSet } := ⟨0, mem_mStarStarSet.mpr (Or.inl rfl)⟩
  let q₄ : { q : Fin 6 // q ∈ mStarStarSet } := ⟨3, mem_mStarStarSet.mpr (Or.inr (Or.inl rfl))⟩
  let qp : { q : Fin 6 // q ∈ mStarStarSet } := ⟨5, mem_mStarStarSet.mpr (Or.inr (Or.inr rfl))⟩
  let bigC : Finset (Fin 12) := Finset.univ.filter fun c : Fin 12 => 2 ≤ c.1
  let T : Finset ({ q : Fin 6 // q ∈ mStarStarSet } × List (Fin 12) ×
      { q : Fin 6 // q ∈ mStarStarSet }) :=
    {(q₀, [0, 1, 0], q₄), (q₀, [1, 1], q₄), (q₀, [1, 0], qp), (q₀, [0, 1, 1], q₀),
      (qp, [1], q₄)} ∪
    (bigC.image fun c => (qp, [c], q₀)) ∪
    (Finset.univ.image fun x => (q₄, [x], q₄))
  { start := q₀
    accept := { q | q.1 = 3 }
    transitions := T
    nonempty_label := by
      intro t ht
      simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at ht
      rcases ht with ((rfl | rfl | rfl | rfl | rfl) | ⟨c, _, rfl⟩) | ⟨x, rfl⟩ <;> simp
    deterministic := by
      intro q l q₁ q₂ h₁ h₂
      simp only [T, bigC, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq] at h₁ h₂
      rcases h₁ with ((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩) | ⟨c₁, hc₁, rfl, rfl, rfl⟩) | ⟨x₁, rfl, rfl, rfl⟩ <;>
        rcases h₂ with ((⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ |
          ⟨h1, h2, rfl⟩) | ⟨c₂, hc₂, h1, h2, rfl⟩) | ⟨x₂, h1, h2, rfl⟩
      all_goals try rfl
      all_goals try (exfalso; exact absurd (congrArg Subtype.val h1) (by decide))
      all_goals (exfalso; first | (simp at h2; done) |
        (simp only [List.cons.injEq, and_true] at h2; subst h2; omega)) }

theorem mStarStarDSA_size : mStarStarDSA.size = 63 := by
  rw [DSA.size_eq]
  have hcardS : Fintype.card { q : Fin 6 // q ∈ mStarStarSet } = 3 := by decide
  let q₀ : { q : Fin 6 // q ∈ mStarStarSet } := ⟨0, mem_mStarStarSet.mpr (Or.inl rfl)⟩
  let q₄ : { q : Fin 6 // q ∈ mStarStarSet } := ⟨3, mem_mStarStarSet.mpr (Or.inr (Or.inl rfl))⟩
  let qp : { q : Fin 6 // q ∈ mStarStarSet } := ⟨5, mem_mStarStarSet.mpr (Or.inr (Or.inr rfl))⟩
  let bigC : Finset (Fin 12) := Finset.univ.filter fun c : Fin 12 => 2 ≤ c.1
  let T0 : Finset ({ q : Fin 6 // q ∈ mStarStarSet } × List (Fin 12) ×
      { q : Fin 6 // q ∈ mStarStarSet }) :=
    {(q₀, [0, 1, 0], q₄), (q₀, [1, 1], q₄), (q₀, [1, 0], qp),
      (q₀, [0, 1, 1], q₀), (qp, [1], q₄)}
  let T1 := bigC.image fun c => (qp, [c], q₀)
  let T2 := Finset.univ.image fun x : Fin 12 => (q₄, [x], q₄)
  have hTeq : mStarStarDSA.transitions = T0 ∪ T1 ∪ T2 := rfl
  have hdisj01 : Disjoint T0 T1 := Finset.disjoint_left.mpr fun t h0 h1 => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h1
    have hc2 : 2 ≤ c.1 := (Finset.mem_filter.mp hc).2
    simp only [T0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h0
    rcases h0 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩
    · exact absurd (congrArg Subtype.val h) (by decide)
    · exact absurd (congrArg Subtype.val h) (by decide)
    · exact absurd (congrArg Subtype.val h) (by decide)
    · exact absurd (congrArg Subtype.val h) (by decide)
    · simp only [List.cons.injEq, and_true] at h; subst h; omega
  have hdisj012 : Disjoint (T0 ∪ T1) T2 := Finset.disjoint_left.mpr fun t h01 h2 => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · simp only [T0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h0
      rcases h0 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;>
        exact absurd (congrArg Subtype.val h) (by decide)
    · obtain ⟨c, _, he⟩ := Finset.mem_image.mp h1
      exact absurd (congrArg Subtype.val (Prod.mk.inj he).1) (by decide)
  have hT0_card : T0.card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp [Prod.mk.injEq, q₀, q₄, qp]
  have hT0_sum : T0.sum (fun t => t.2.1.length) = 11 := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_singleton]
    · decide
    all_goals simp [Prod.mk.injEq, q₀, q₄, qp]
  have hbigC_card : bigC.card = 10 := by decide
  have hinj1 : Function.Injective (fun c : Fin 12 => (qp, [c], q₀)) := fun a b h => by
    simpa using (Prod.mk.inj (Prod.mk.inj h).2).1
  have hinj2 : Function.Injective (fun x : Fin 12 => (q₄, [x], q₄)) := fun a b h => by
    simpa using (Prod.mk.inj (Prod.mk.inj h).2).1
  have hT1_card : T1.card = 10 := by rw [Finset.card_image_of_injective _ hinj1, hbigC_card]
  have hT1_sum : T1.sum (fun t => t.2.1.length) = 10 := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj1 h)]; simp [hbigC_card]
  have hT2_card : T2.card = 12 := by rw [Finset.card_image_of_injective _ hinj2]; simp
  have hT2_sum : T2.sum (fun t => t.2.1.length) = 12 := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj2 h)]; simp
  rw [hcardS, hTeq, Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
    Finset.sum_union hdisj012, Finset.sum_union hdisj01,
    hT0_card, hT1_card, hT2_card, hT0_sum, hT1_sum, hT2_sum]
  decide

/-- `mStarStarDSA` is derived from `M**` using `S** = {q₀, q₄, p}` (Figure 13). -/
theorem mStarStarDSA_isDerived :
    IsDerivedDSA mStarStar mStarStarSet mStarStarSet_isSuffixTracking mStarStarDSA := by
  classical
  let hst := mStarStarSet_isSuffixTracking
  let I := inducedDSA mStarStar mStarStarSet hst.start_mem
  let q₀ : { q : Fin 6 // q ∈ mStarStarSet } := ⟨0, mem_mStarStarSet.mpr (Or.inl rfl)⟩
  let q₄ : { q : Fin 6 // q ∈ mStarStarSet } := ⟨3, mem_mStarStarSet.mpr (Or.inr (Or.inl rfl))⟩
  let qp : { q : Fin 6 // q ∈ mStarStarSet } := ⟨5, mem_mStarStarSet.mpr (Or.inr (Or.inr rfl))⟩
  let bigC : Finset (Fin 12) := Finset.univ.filter fun c : Fin 12 => 2 ≤ c.1
  let selfLoops : Finset ({ q : Fin 6 // q ∈ mStarStarSet } × List (Fin 12) ×
      { q : Fin 6 // q ∈ mStarStarSet }) :=
    (bigC.image fun c => (q₀, [c], q₀)) ∪ {(qp, [0, 0], qp)}
  have hsim_all : ∀ t ∈ mStarStarDSA.transitions ∪ selfLoops, t ∈ I.transitions := by
    intro ⟨p, l, p'⟩ ht
    rw [mem_transitions_inducedDSA]
    rcases Finset.mem_union.mp ht with hA | hS
    · simp only [mStarStarDSA, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq] at hA
      rcases hA with ((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩) | ⟨c, hc, rfl, rfl, rfl⟩) | ⟨x, rfl, rfl, rfl⟩
      · refine isSimpleWord_iff.mpr ⟨by decide, by decide, ?_, ?_⟩
        · intro i hi hlt; simp only [List.length_cons, List.length_nil] at hlt; interval_cases i <;>
            simp [mStarStar, mStarStarSet, mStarStarFinset]
        · intro i j hij hj heq
          simp only [List.length_cons, List.length_nil] at hj ⊢
          have hi3 : i < 3 := by omega
          interval_cases i <;> interval_cases j <;> simp [mStarStar] at heq
      · refine isSimpleWord_iff.mpr ⟨by decide, by decide, ?_, ?_⟩
        · intro i hi hlt; simp only [List.length_cons, List.length_nil] at hlt; interval_cases i
          simp [mStarStar, mStarStarSet, mStarStarFinset]
        · intro i j hij hj heq
          simp only [List.length_cons, List.length_nil] at hj ⊢
          have hi2 : i < 2 := by omega
          interval_cases i <;> interval_cases j <;> simp [mStarStar] at heq
      · refine isSimpleWord_iff.mpr ⟨by decide, by decide, ?_, ?_⟩
        · intro i hi hlt; simp only [List.length_cons, List.length_nil] at hlt; interval_cases i
          simp [mStarStar, mStarStarSet, mStarStarFinset]
        · intro i j hij hj heq
          simp only [List.length_cons, List.length_nil] at hj ⊢
          have hi2 : i < 2 := by omega
          interval_cases i <;> interval_cases j <;> simp [mStarStar] at heq
      · refine isSimpleWord_iff.mpr ⟨by decide, by decide, ?_, ?_⟩
        · intro i hi hlt; simp only [List.length_cons, List.length_nil] at hlt; interval_cases i <;>
            simp [mStarStar, mStarStarSet, mStarStarFinset]
        · intro i j hij hj heq
          simp only [List.length_cons, List.length_nil] at hj ⊢
          have hi3 : i < 3 := by omega
          interval_cases i <;> interval_cases j <;> simp [mStarStar] at heq ⊢
      · simpa [mStarStar] using isSimpleWord_singleton mStarStar mStarStarSet 5 1
      · have hstep : mStarStar.step 5 c = 0 := by simpa using mStarStar_step_ge2 5 hc
        simpa [hstep] using isSimpleWord_singleton mStarStar mStarStarSet 5 c
      · have hstep : mStarStar.step 3 x = 3 := by simp [mStarStar]
        simpa [hstep] using isSimpleWord_singleton mStarStar mStarStarSet 3 x
    · simp only [selfLoops, bigC, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq] at hS
      rcases hS with ⟨c, hc, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hstep : mStarStar.step 0 c = 0 := by simpa using mStarStar_step_ge2 0 hc
        simpa [hstep] using isSimpleWord_singleton mStarStar mStarStarSet 0 c
      · refine isSimpleWord_iff.mpr ⟨by decide, by decide, ?_, ?_⟩
        · intro i hi hlt; simp only [List.length_cons, List.length_nil] at hlt; interval_cases i
          simp [mStarStar, mStarStarSet, mStarStarFinset]
        · intro i j hij hj heq
          simp only [List.length_cons, List.length_nil] at hj ⊢
          have hi2 : i < 2 := by omega
          interval_cases i <;> interval_cases j <;> simp [mStarStar, qp] at heq ⊢
  let M₁ : DSA (Fin 12) { q : Fin 6 // q ∈ mStarStarSet } :=
    { start := q₀
      accept := { q | q.1 = 3 }
      transitions := mStarStarDSA.transitions ∪ selfLoops
      nonempty_label := fun t ht => I.nonempty_label t (hsim_all t ht)
      deterministic := fun q l q₁ q₂ h₁ h₂ =>
        I.deterministic q l q₁ q₂ (hsim_all _ h₁) (hsim_all _ h₂) }
  -- Stage 1: remove all bigger-suffix transitions in `I \ M₁`.
  have hred1 : ∀ C : DSA (Fin 12) { q : Fin 6 // q ∈ mStarStarSet },
      C.start = M₁.start → C.accept = M₁.accept →
      M₁.transitions ⊆ C.transitions → C.transitions ⊆ I.transitions →
      DSA.UselessReduction C M₁ := by
    intro C hstC haccC hMC hCI
    induction hdiff : (C.transitions \ M₁.transitions).card using Nat.strong_induction_on
        generalizing C with
    | _ n ih =>
      by_cases h0 : C.transitions \ M₁.transitions = ∅
      · have heq : C = M₁ := by
          apply DSA.ext hstC haccC
          ext t
          exact ⟨fun ht => by
            by_contra hnot
            have : t ∈ C.transitions \ M₁.transitions := Finset.mem_sdiff.mpr ⟨ht, hnot⟩
            rw [h0] at this; exact Finset.notMem_empty _ this, fun ht => hMC ht⟩
        rw [heq]; exact DSA.UselessReduction.refl M₁
      · obtain ⟨⟨p, w, p'⟩, htdiff⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        rcases Finset.mem_sdiff.mp htdiff with ⟨htC, htnot⟩
        have hsim := (mem_transitions_inducedDSA mStarStar mStarStarSet hst.start_mem).mp (hCI htC)
        have hb_spec : ∃ b : List (Fin 12), b ≠ w ∧ (p, b, p') ∈ M₁.transitions ∧ b <:+ w ∧
            ∀ g p'', (p, g, p'') ∈ I.transitions → b <:+ g → g <:+ w → p'' = p' := by
          have hcases := mStarStar_simpleWord_cases p.2 hsim
          have hp'_mem : p'.1 = 0 ∨ p'.1 = 3 ∨ p'.1 = 5 := mem_mStarStarSet.mp p'.2
          rcases hcases with ⟨hp0, h0c⟩ | ⟨hp5, h5c⟩ | ⟨hp3, hp'3, a, rfl⟩
          · have hp_eq : p = q₀ := Subtype.ext hp0; subst hp_eq
            rcases h0c with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨hp'0, c, hc, hwc⟩ |
              ⟨hp'0, rfl⟩ | ⟨hp'5, rfl⟩ | ⟨hp'3, rfl | rfl⟩
            · rcases hp'_mem with h1 | h1 | h1 <;> exact absurd (h.symm.trans h1) (by decide)
            · rcases hp'_mem with h1 | h1 | h1 <;> exact absurd (h.symm.trans h1) (by decide)
            · rcases hp'_mem with h1 | h1 | h1 <;> exact absurd (h.symm.trans h1) (by decide)
            · have hp'_eq : p' = q₀ := Subtype.ext hp'0; subst hp'_eq
              have hbcM₁ : (q₀, [c], q₀) ∈ M₁.transitions :=
                Finset.mem_union_right _ (Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩, rfl⟩))
              have hne : [c] ≠ w := fun heq => htnot (heq ▸ hbcM₁)
              have hsuf : [c] <:+ w := by
                rcases hwc with rfl | rfl | rfl | rfl
                · exact absurd rfl hne
                · exact ⟨[0], rfl⟩
                · exact ⟨[1], rfl⟩
                · exact ⟨[0, 1], rfl⟩
              refine ⟨[c], hne, hbcM₁, hsuf, fun g p'' htg hcg _ => ?_⟩
              have hsim_g :=
                (mem_transitions_inducedDSA mStarStar mStarStarSet hst.start_mem).mp htg
              obtain ⟨u, rfl⟩ := hcg
              have hev_g := hsim_g.evalFrom_eq
              rw [DFA.evalFrom_append_singleton] at hev_g
              have hstep_g : p''.1 = 0 := by
                by_cases hu : u = []
                · subst hu
                  have hs : mStarStar.step 0 c = 0 := by simpa using mStarStar_step_ge2 0 hc
                  exact hev_g.symm.trans hs
                · have hunot : mStarStar.evalFrom 0 u ∉ mStarStarSet := by
                    have htake : (u ++ [c]).take u.length = u := by simp
                    rw [← htake]
                    exact hsim_g.mid_not_mem u.length (List.length_pos_of_ne_nil hu) (by simp)
                  have hne3 : mStarStar.evalFrom 0 u ≠ 3 := fun h =>
                    hunot (mem_mStarStarSet.mpr (Or.inr (Or.inl h)))
                  have hs := mStarStar_step_ge2 (mStarStar.evalFrom 0 u) hc
                  simp only [hne3, ↓reduceIte] at hs
                  exact hev_g.symm.trans hs
              exact Subtype.ext hstep_g
            · exfalso; have : p' = q₀ := Subtype.ext hp'0; subst this
              exact htnot (Finset.mem_union_left _ (by simp [mStarStarDSA, q₀]))
            · exfalso; have : p' = qp := Subtype.ext hp'5; subst this
              exact htnot (Finset.mem_union_left _ (by simp [mStarStarDSA, q₀, qp]))
            · exfalso; have : p' = q₄ := Subtype.ext hp'3; subst this
              exact htnot (Finset.mem_union_left _ (by simp [mStarStarDSA, q₀, q₄]))
            · exfalso; have : p' = q₄ := Subtype.ext hp'3; subst this
              exact htnot (Finset.mem_union_left _ (by simp [mStarStarDSA, q₀, q₄]))
          · have hp_eq : p = qp := Subtype.ext hp5; subst hp_eq
            rcases h5c with ⟨h, _⟩ | ⟨hp'3, rfl | rfl⟩ | ⟨hp'0, c, hc, rfl | rfl⟩ | ⟨hp'5, rfl⟩
            · rcases hp'_mem with h1 | h1 | h1 <;> exact absurd (h.symm.trans h1) (by decide)
            · exfalso; have : p' = q₄ := Subtype.ext hp'3; subst this
              exact htnot (Finset.mem_union_left _ (by simp [mStarStarDSA, qp, q₄]))
            · have hp'_eq : p' = q₄ := Subtype.ext hp'3; subst hp'_eq
              have hbM₁ : (qp, [1], q₄) ∈ M₁.transitions :=
                Finset.mem_union_left _ (by simp [mStarStarDSA, qp, q₄])
              refine ⟨[1], by decide, hbM₁, ⟨[0], rfl⟩, fun g p'' htg h1g hgw => ?_⟩
              have hsim_g :=
                (mem_transitions_inducedDSA mStarStar mStarStarSet hst.start_mem).mp htg
              obtain ⟨u, rfl⟩ := h1g
              have hev_g := hsim_g.evalFrom_eq
              rw [DFA.evalFrom_append_singleton] at hev_g
              have hulen : u.length ≤ 1 := by have := hgw.length_le; simp at this; omega
              cases u with
              | nil => exact Subtype.ext (by simpa [mStarStar, q₄] using hev_g.symm)
              | cons a u' =>
                cases u' with
                | nil =>
                  have ha0 : a = 0 := by
                    obtain ⟨x, hx⟩ := hgw
                    cases x with
                    | nil => exact (List.cons.inj hx).1
                    | cons _ _ => have := congrArg List.length hx; simp at this
                  subst ha0; exact Subtype.ext (by simpa [mStarStar, q₄] using hev_g.symm)
                | cons _ _ => simp at hulen
            · exfalso; have : p' = q₀ := Subtype.ext hp'0; subst this
              exact htnot (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩, rfl⟩))))
            · have hp'_eq : p' = q₀ := Subtype.ext hp'0; subst hp'_eq
              have hbM₁ : (qp, [c], q₀) ∈ M₁.transitions :=
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩, rfl⟩)))
              refine ⟨[c], by simp, hbM₁, ⟨[0], rfl⟩, fun g p'' htg hcg hgw => ?_⟩
              have hsim_g :=
                (mem_transitions_inducedDSA mStarStar mStarStarSet hst.start_mem).mp htg
              obtain ⟨u, rfl⟩ := hcg
              have hev_g := hsim_g.evalFrom_eq
              rw [DFA.evalFrom_append_singleton] at hev_g
              have hulen : u.length ≤ 1 := by have := hgw.length_le; simp at this; omega
              cases u with
              | nil =>
                have hs : mStarStar.step 5 c = 0 := by simpa using mStarStar_step_ge2 5 hc
                exact Subtype.ext (by simpa [hs, q₀, qp] using hev_g.symm)
              | cons a u' =>
                cases u' with
                | nil =>
                  have ha0 : a = 0 := by
                    obtain ⟨x, hx⟩ := hgw
                    cases x with
                    | nil => exact (List.cons.inj hx).1
                    | cons _ _ => have := congrArg List.length hx; simp at this
                  subst ha0
                  have h54 : mStarStar.step 5 0 = 4 := by decide
                  have hs : mStarStar.step 4 c = 0 := by simpa using mStarStar_step_ge2 4 hc
                  exact Subtype.ext (by simpa [h54, hs, q₀, qp] using hev_g.symm)
                | cons _ _ => simp at hulen
            · exfalso; have : p' = qp := Subtype.ext hp'5; subst this
              exact htnot (Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [qp])))
          · exfalso
            have hp_eq : p = q₄ := Subtype.ext hp3
            have hp'_eq : p' = q₄ := Subtype.ext hp'3
            subst hp_eq hp'_eq
            exact htnot (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)))
        obtain ⟨b, hne, hbM₁, hbw, hno⟩ := hb_spec
        have hu_big : C.IsUselessBiggerSuffixTransition p w p' :=
          DSA.isUselessBiggerSuffixTransition_iff.mpr
            ⟨htC, b, hne, hMC hbM₁, hbw, fun g p'' htg => hno g p'' (hCI htg)⟩
        let C' := C.removeTransition (p, w, p')
        have hMC' : M₁.transitions ⊆ C'.transitions := fun x hx =>
          (C.mem_transitions_removeTransition).mpr ⟨fun h => htnot (h ▸ hx), hMC hx⟩
        have hC'I : C'.transitions ⊆ I.transitions := fun x hx =>
          hCI ((C.mem_transitions_removeTransition).mp hx).2
        have hlt : (C'.transitions \ M₁.transitions).card < n := by
          rw [← hdiff]
          refine Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩)
          · rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
            exact Finset.mem_sdiff.mpr ⟨((C.mem_transitions_removeTransition).mp hx1).2, hx2⟩
          · have hmem : (p, w, p') ∈ C'.transitions \ M₁.transitions := heq ▸ htdiff
            exact ((C.mem_transitions_removeTransition).mp (Finset.mem_sdiff.mp hmem).1).1 rfl
        exact DSA.UselessReduction.step (DSA.isUselessTransition_iff.mpr (Or.inl hu_big))
          (ih _ hlt C' ((C.removeTransition_start _).trans hstC)
            ((C.removeTransition_accept _).trans haccC) hMC' hC'I rfl)
  -- Stage 2: remove all useless self-loops in `M₁ \ mStarStarDSA`.
  have hred2 : ∀ C : DSA (Fin 12) { q : Fin 6 // q ∈ mStarStarSet },
      C.start = mStarStarDSA.start → C.accept = mStarStarDSA.accept →
      mStarStarDSA.transitions ⊆ C.transitions → C.transitions ⊆ M₁.transitions →
      DSA.UselessReduction C mStarStarDSA := by
    intro C hstC haccC hAC hCM
    induction hdiff : (C.transitions \ mStarStarDSA.transitions).card using Nat.strong_induction_on
        generalizing C with
    | _ n ih =>
      by_cases h0 : C.transitions \ mStarStarDSA.transitions = ∅
      · have heq : C = mStarStarDSA := by
          apply DSA.ext hstC haccC
          ext t
          exact ⟨fun ht => by
            by_contra hnot
            have : t ∈ C.transitions \ mStarStarDSA.transitions := Finset.mem_sdiff.mpr ⟨ht, hnot⟩
            rw [h0] at this; exact Finset.notMem_empty _ this, fun ht => hAC ht⟩
        rw [heq]; exact DSA.UselessReduction.refl mStarStarDSA
      · obtain ⟨⟨p, w, p'⟩, htdiff⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        rcases Finset.mem_sdiff.mp htdiff with ⟨htC, htnot⟩
        have htS : (p, w, p') ∈ selfLoops := by
          rcases Finset.mem_union.mp (hCM htC) with hA | hS
          · exact absurd hA htnot
          · exact hS
        have hloop : p = p' ∧ C.IsUselessSelfLoop p w := by
          simp only [selfLoops, bigC, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq] at htS
          rcases htS with ⟨c, hc, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · refine ⟨rfl, DSA.isUselessSelfLoop_iff.mpr
              ⟨htC, by rw [haccC]; change (0 : Fin 6) ≠ 3; decide, ?_⟩⟩
            intro v hv hv_suf b q'' htb hne hv_pre
            have hv_eq : v = [c] := eq_singleton_of_isSuffix_singleton hv hv_suf
            subst hv_eq
            have htbM := hCM htb
            simp only [M₁, mStarStarDSA, selfLoops, bigC, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Prod.mk.injEq] at htbM
            rcases htbM with (((⟨_, hb, _⟩ | ⟨_, hb, _⟩ | ⟨_, hb, _⟩ | ⟨_, hb, _⟩ |
              ⟨h, _, _⟩) | ⟨_, _, h, _, _⟩) | ⟨_, h, _, _⟩) | (⟨c', _, hb, _⟩ | ⟨h, _, _⟩)
            all_goals try exact absurd (congrArg Subtype.val h) (by decide)
            · subst hb; obtain ⟨y, hy⟩ := hv_pre; have := (List.cons.inj hy).1; subst this; omega
            · subst hb; obtain ⟨y, hy⟩ := hv_pre; have := (List.cons.inj hy).1; subst this; omega
            · subst hb; obtain ⟨y, hy⟩ := hv_pre; have := (List.cons.inj hy).1; subst this; omega
            · subst hb; obtain ⟨y, hy⟩ := hv_pre; have := (List.cons.inj hy).1; subst this; omega
            · subst hb; obtain ⟨y, hy⟩ := hv_pre
              have hc' : c = c' := (List.cons.inj hy).1
              subst hc'; exact hne rfl
          · refine ⟨rfl, DSA.isUselessSelfLoop_iff.mpr
              ⟨htC, by rw [haccC]; change (5 : Fin 6) ≠ 3; decide, ?_⟩⟩
            intro v hv hv_suf b q'' htb hne hv_pre
            have h0pre : [0] <+: v := by
              obtain ⟨x, hx⟩ := hv_suf
              cases x with
              | nil => simp only [List.nil_append] at hx; subst hx; exact ⟨[0], rfl⟩
              | cons _ x' =>
                cases x' with
                | nil =>
                  have : v = [0] := by simpa using (List.cons.inj hx).2
                  subst this; exact List.prefix_refl [0]
                | cons _ _ =>
                  have h1 := congrArg List.length hx
                  have h2 := List.length_pos_of_ne_nil hv
                  simp only [List.length_cons, List.length_append, List.length_nil] at h1
                  omega
            have h0b : [0] <+: b := h0pre.trans hv_pre
            have htbM := hCM htb
            simp only [M₁, mStarStarDSA, selfLoops, bigC, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Prod.mk.injEq] at htbM
            rcases htbM with (((⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ |
              ⟨_, hb, _⟩) | ⟨c', hc', _, hb, _⟩) | ⟨_, h, _, _⟩) |
                (⟨_, _, h, _, _⟩ | ⟨hb, _⟩)
            all_goals try exact absurd (congrArg Subtype.val h) (by decide)
            · subst hb; obtain ⟨y, hy⟩ := h0b; exact absurd (List.cons.inj hy).1 (by decide)
            · subst hb; obtain ⟨y, hy⟩ := h0b; have := (List.cons.inj hy).1; subst this; omega
            · exact hne hb
        rcases hloop with ⟨rfl, hrem⟩
        let C' := C.removeTransition (p, w, p)
        have hAC' : mStarStarDSA.transitions ⊆ C'.transitions := fun x hx =>
          (C.mem_transitions_removeTransition).mpr ⟨fun h => htnot (h ▸ hx), hAC hx⟩
        have hC'M : C'.transitions ⊆ M₁.transitions := fun x hx =>
          hCM ((C.mem_transitions_removeTransition).mp hx).2
        have hlt : (C'.transitions \ mStarStarDSA.transitions).card < n := by
          rw [← hdiff]
          refine Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩)
          · rcases Finset.mem_sdiff.mp hx with ⟨hx1, hx2⟩
            exact Finset.mem_sdiff.mpr ⟨((C.mem_transitions_removeTransition).mp hx1).2, hx2⟩
          · have hmem : (p, w, p) ∈ C'.transitions \ mStarStarDSA.transitions := heq ▸ htdiff
            exact ((C.mem_transitions_removeTransition).mp (Finset.mem_sdiff.mp hmem).1).1 rfl
        exact DSA.UselessReduction.step (DSA.isUselessTransition_iff.mpr (Or.inr ⟨rfl, hrem⟩))
          (ih _ hlt C' ((C.removeTransition_start _).trans hstC)
            ((C.removeTransition_accept _).trans haccC) hAC' hC'M rfl)
  -- Stage 3: `mStarStarDSA` has no useless transitions.
  have hno : mStarStarDSA.HasNoUselessTransitions := by
    rw [DSA.hasNoUselessTransitions_iff]
    intro ⟨p, l, p'⟩ ht hu
    rcases DSA.isUselessTransition_iff.mp hu with hbig | ⟨hp_eq, hloop⟩
    · dsimp only at hbig
      obtain ⟨_, b, hbl, htb, hbsuf, _⟩ := DSA.isUselessBiggerSuffixTransition_iff.mp hbig
      simp only [mStarStarDSA, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at ht htb
      rcases ht with ((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩) | ⟨c, hc, rfl, rfl, rfl⟩) | ⟨x, rfl, rfl, rfl⟩ <;>
        rcases htb with ((⟨h1, rfl, h3⟩ | ⟨h1, rfl, h3⟩ | ⟨h1, rfl, h3⟩ | ⟨h1, rfl, h3⟩ |
          ⟨h1, rfl, h3⟩) | ⟨c', hc', h1, rfl, h3⟩) | ⟨x', h1, rfl, h3⟩
      all_goals try exact hbl rfl
      all_goals try exact absurd (congrArg Subtype.val h1) (by decide)
      all_goals try exact absurd (congrArg Subtype.val h3) (by decide)
      all_goals try (obtain ⟨u, hu⟩ := hbsuf; cases u with
        | nil => simp at hu
        | cons _ u' => cases u' with | nil => simp at hu | cons _ _ =>
          have := congrArg List.length hu; simp at this)
      all_goals (obtain ⟨u, hu⟩ := hbsuf; cases u with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, and_true] at hu
          subst hu
          exact hbl rfl
        | cons _ _ => have := congrArg List.length hu; simp at this)
    · dsimp only at hp_eq
      subst hp_eq
      obtain ⟨_, hnotacc, hloop'⟩ := DSA.isUselessSelfLoop_iff.mp hloop
      simp only [mStarStarDSA, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at ht
      rcases ht with ((⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, rfl, _⟩ |
        ⟨rfl, _, h⟩) | ⟨_, _, rfl, _, h⟩) | ⟨_, rfl, rfl, _⟩
      · exact absurd (congrArg Subtype.val h) (by decide)
      · exact absurd (congrArg Subtype.val h) (by decide)
      · exact absurd (congrArg Subtype.val h) (by decide)
      · exact hloop' [1] (by decide) ⟨[0, 1], rfl⟩ [1, 0] qp
          (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [qp])))
          (by decide) ⟨[0], rfl⟩
      · exact absurd (congrArg Subtype.val h) (by decide)
      · exact absurd (congrArg Subtype.val h) (by decide)
      · exact hnotacc rfl
  have hI_st : I.start = M₁.start := inducedDSA_start mStarStar mStarStarSet hst.start_mem
  have hI_acc : I.accept = M₁.accept := by
    ext q; rw [mem_inducedDSA_accept]; simp [mStarStar, M₁]
  exact isDerivedDSA_iff.mpr ⟨(hred1 I hI_st hI_acc hsim_all Finset.Subset.rfl).trans
    (hred2 M₁ rfl rfl Finset.subset_union_left Finset.Subset.rfl), hno⟩

/-- **Section 6 Observation 2 (Figures 12–13 / `fig:dfa-m-star-dsa`, `fig:m-star-star`,
`main.tex:1632-1778`)**:
The canonical minimal DFA `M*` of a regular language need not derive a minimal DSA:
every DSA derived from the minimal 5-state DFA `mStar` has total size at least `68`, whereas the
language-equivalent 6-state DFA `mStarStar` derives `mStarStarDSA` of total size `63 < 68`. -/
theorem canonical_dfa_need_not_derive_minimal_dsa :
    DFAIsDistinguishable mStar ∧
    (∀ q : Fin 5, q ∈ dfaReachable mStar) ∧
    mStarStar.accepts = mStar.accepts ∧
    mStarStarDSA.accepts = mStar.accepts ∧
    IsDerivedDSA mStarStar mStarStarSet mStarStarSet_isSuffixTracking mStarStarDSA ∧
    mStarStarDSA.size = 63 ∧
    (∀ (S : Set (Fin 5)) [Fintype { q // q ∈ S }] (hst : IsSuffixTrackingSet mStar S)
      (A : DSA (Fin 12) { q // q ∈ S }),
      IsDerivedDSA mStar S hst A → mStarStarDSA.size < A.size) := by
  refine ⟨mStar_isMinimal.1, mStar_isMinimal.2, mStarStar_accepts_eq,
    (derived_dsa_language_equivalent mStarStarDSA_isDerived).trans mStarStar_accepts_eq,
    mStarStarDSA_isDerived, mStarStarDSA_size, fun S _ hst A hder => ?_⟩
  have hge := mStar_derived_size_ge hst hder
  rw [mStarStarDSA_size]
  omega

end Papers.arxiv_2410_22761
