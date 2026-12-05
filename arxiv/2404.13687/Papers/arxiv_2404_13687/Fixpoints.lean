module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Hausmann, "Faster Game Solving by
   Fixpoint Acceleration", arXiv:2404.13687, https://arxiv.org/abs/2404.13687, DOI:
   https://doi.org/10.4204/EPTCS.435.6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.FixedPoints
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Papers.arxiv_2404_13687.Games
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import Mathlib.Tactic.Linarith

/-!
# Nested Fixpoint Expressions, Fixpoint Games, and Parity Game Characterization

This module formalizes the fixpoint semantics and game-fixpoint correspondences of Section 2
(`sec:gamesfp`) of Daniel Hausmann, *Faster Game Solving by Fixpoint Acceleration*
(`arXiv:2404.13687`), proving every result unconditionally under standard Lean axioms via
transfinite ordinal fixpoint approximants (`OrdinalApprox.lfpApprox`).

## Main definitions

* `Papers.arxiv_2404_13687.evalFixpointStep`, `Papers.arxiv_2404_13687.evalFixpoint`:
  semantics of alternating nested fixpoint expressions
  `ν X_k. μ X_{k-1}. ... μ X_1. f(X_1, ..., X_k)` via `OrderHom.lfp` and `OrderHom.gfp`.
* `Papers.arxiv_2404_13687.cpre`: controllable predecessor operator `Cpre`.
* `Papers.arxiv_2404_13687.parityFixpoint`: Walukiewicz fixpoint expression `parity_G`.
* `Papers.arxiv_2404_13687.FixpointGameNode`, `Papers.arxiv_2404_13687.fixpointGame`:
  the parity game `G_e` associated with a fixpoint expression `e`.
* `Papers.arxiv_2404_13687.ordSig`: canonical ordinal progress measure for nested fixpoints,
  reused both for positional determinacy and for universal-tree embeddings.

## Main results

* `Papers.arxiv_2404_13687.evalFixpoint_eq_winningRegion_fixpointGame`: Lemma (`BaldanKMP19`,
  `main.tex:607-609`), `e = Win_{G_e} ∩ U`, with uniform positional winning strategies.
* `Papers.arxiv_2404_13687.winningRegion_eq_parityFixpoint`: Lemma `lem:parityfp`
  (`main.tex:565-567`), `Win_G = parity_G`.
* `Papers.arxiv_2404_13687.exists_uniform_positional_winningStrategy`: uniform positional
  winning strategies and determinacy for all bounded parity games.
-/

public section

namespace Papers.arxiv_2404_13687

open Cslib Filter

universe u

/-! ### Nested Alternating Fixpoint Expressions -/

section NestedFixpoints

variable {U : Type u} {k : ℕ}

/-- Updating a single coordinate of a tuple of subsets is monotone in both the tuple and the
inserted subset. -/
private theorem update_mono {X Y : Fin k → Set U} {A B : Set U} (i : Fin k)
    (hXY : X ≤ Y) (hAB : A ≤ B) :
    Function.update X i A ≤ Function.update Y i B := by
  intro j
  by_cases hj : j = i
  · subst hj
    simpa only [Function.update_self] using hAB
  · simpa only [Function.update_of_ne hj] using hXY j

/-- Semantics `⟦e⟧_i` of the first `i` nested fixpoints of `f : (Fin k → Set U) →o Set U`,
binding coordinates `0, 1, ..., i - 1` (1-based priorities `1, ..., i`) with least fixpoint `μ`
at odd priorities (`Even m`) and greatest fixpoint `ν` at even priorities (`Odd m`). -/
noncomputable def evalFixpointStep (f : (Fin k → Set U) →o Set U) :
    (i : ℕ) → (Fin k → Set U) →o Set U
  | 0 => f
  | m + 1 =>
    if h : m < k then
      let prev := evalFixpointStep f m
      let slice (X : Fin k → Set U) : Set U →o Set U :=
        ⟨fun Y ↦ prev (Function.update X ⟨m, h⟩ Y),
          fun _ _ hY ↦ prev.monotone (update_mono ⟨m, h⟩ le_rfl hY)⟩
      if Even m then
        ⟨fun X ↦ (slice X).lfp,
          fun _ _ hXY ↦ OrderHom.lfp.monotone fun _ ↦
            prev.monotone (update_mono ⟨m, h⟩ hXY le_rfl)⟩
      else
        ⟨fun X ↦ (slice X).gfp,
          fun _ _ hXY ↦ OrderHom.gfp.monotone fun _ ↦
            prev.monotone (update_mono ⟨m, h⟩ hXY le_rfl)⟩
    else
      evalFixpointStep f m

/-- The 1-variable monotone slice obtained by freezing all coordinates of `evalFixpointStep f m`
except `⟨m, h⟩`. -/
noncomputable def evalFixpointSlice (f : (Fin k → Set U) →o Set U) (m : ℕ) (h : m < k)
    (X : Fin k → Set U) : Set U →o Set U where
  toFun Y := evalFixpointStep f m (Function.update X ⟨m, h⟩ Y)
  monotone' _ _ hY := (evalFixpointStep f m).monotone (update_mono ⟨m, h⟩ le_rfl hY)

theorem evalFixpointSlice_apply (f : (Fin k → Set U) →o Set U) (m : ℕ) (h : m < k)
    (X : Fin k → Set U) (Y : Set U) :
    evalFixpointSlice f m h X Y = evalFixpointStep f m (Function.update X ⟨m, h⟩ Y) := by rfl

theorem evalFixpointStep_zero (f : (Fin k → Set U) →o Set U) (X : Fin k → Set U) :
    evalFixpointStep f 0 X = f X := by rfl

theorem evalFixpointStep_succ_even (f : (Fin k → Set U) →o Set U) {m : ℕ} (h : m < k)
    (hm : Even m) (X : Fin k → Set U) :
    evalFixpointStep f (m + 1) X = (evalFixpointSlice f m h X).lfp := by
  simp only [evalFixpointStep, h, ↓reduceDIte, hm, ↓reduceIte]
  rfl

theorem evalFixpointStep_succ_odd (f : (Fin k → Set U) →o Set U) {m : ℕ} (h : m < k)
    (hm : Odd m) (X : Fin k → Set U) :
    evalFixpointStep f (m + 1) X = (evalFixpointSlice f m h X).gfp := by
  have hne : ¬ Even m := Nat.not_even_iff_odd.mpr hm
  simp only [evalFixpointStep, h, ↓reduceDIte, hne, ↓reduceIte]
  rfl

/-- `evalFixpointStep f i X` depends only on coordinates `j ≥ i`. -/
theorem evalFixpointStep_congr (f : (Fin k → Set U) →o Set U) (i : ℕ)
    {X Y : Fin k → Set U} (hXY : ∀ j : Fin k, i ≤ j.val → X j = Y j) :
    evalFixpointStep f i X = evalFixpointStep f i Y := by
  induction i generalizing X Y with
  | zero =>
    congr 1
    funext j
    exact hXY j (Nat.zero_le _)
  | succ m ih =>
    by_cases h : m < k
    · have hslice : evalFixpointSlice f m h X = evalFixpointSlice f m h Y := by
        ext Z u
        have hupd : ∀ j : Fin k, m ≤ j.val →
            Function.update X ⟨m, h⟩ Z j = Function.update Y ⟨m, h⟩ Z j := by
          intro j hj
          by_cases hjm : j = ⟨m, h⟩
          · subst hjm
            simp only [Function.update_self]
          · simp only [Function.update_of_ne hjm]
            have hlt : m + 1 ≤ j.val := by
              have hne : j.val ≠ m := fun heq ↦ hjm (Fin.ext heq)
              omega
            exact hXY j hlt
        change u ∈ evalFixpointStep f m (Function.update X ⟨m, h⟩ Z) ↔
          u ∈ evalFixpointStep f m (Function.update Y ⟨m, h⟩ Z)
        rw [ih hupd]
      rcases Nat.even_or_odd m with hm | hm
      · rw [evalFixpointStep_succ_even f h hm, evalFixpointStep_succ_even f h hm, hslice]
      · rw [evalFixpointStep_succ_odd f h hm, evalFixpointStep_succ_odd f h hm, hslice]
    · simp only [evalFixpointStep, h, ↓reduceDIte]
      exact ih fun j hj ↦ hXY j (by omega)

/-- The closed semantics `e = ⟦e⟧_k` of the nested fixpoint expression
`ν X_k. μ X_{k-1}. ... μ X_1. f(X_1, ..., X_k)`. -/
noncomputable def evalFixpoint (f : (Fin k → Set U) →o Set U) : Set U :=
  evalFixpointStep f k (fun _ ↦ ∅)

/-- `evalFixpointStep f k X` is independent of the dummy outer assignment `X`. -/
theorem evalFixpointStep_top (f : (Fin k → Set U) →o Set U) (X : Fin k → Set U) :
    evalFixpointStep f k X = evalFixpoint f :=
  evalFixpointStep_congr f k fun j hj ↦ absurd hj (Nat.not_le.mpr j.isLt)

/-! ### De Morgan Duality for Nested Fixpoints -/

/-- The shifted dual operator `f^∂` on `k + 1` variables: ignores slot `0` and applies De Morgan
duality `X ↦ (f (fun j ↦ (X j.succ)ᶜ))ᶜ`. Shifting by one index flips every fixpoint between
`μ` and `ν`. -/
def shiftDualOp (f : (Fin k → Set U) →o Set U) : (Fin (k + 1) → Set U) →o Set U where
  toFun X := (f (fun j : Fin k ↦ (X j.succ)ᶜ))ᶜ
  monotone' _ _ hXY := Set.compl_subset_compl.mpr <| f.monotone fun j ↦
    Set.compl_subset_compl.mpr (hXY j.succ)

theorem shiftDualOp_apply (f : (Fin k → Set U) →o Set U) (X : Fin (k + 1) → Set U) :
    shiftDualOp f X = (f (fun j : Fin k ↦ (X j.succ)ᶜ))ᶜ := by rfl

/-- Complementing an `OrderHom` on `Set U` exchanges `lfp` and `gfp`. -/
private theorem compl_lfp_eq_gfp (g : Set U →o Set U) :
    g.lfpᶜ = (OrderHom.mk (fun Y ↦ (g Yᶜ)ᶜ)
      (fun _ _ h ↦ Set.compl_subset_compl.mpr
        (g.monotone (Set.compl_subset_compl.mpr h)))).gfp := by
  let g' : Set U →o Set U := ⟨fun Y ↦ (g Yᶜ)ᶜ,
    fun _ _ h ↦ Set.compl_subset_compl.mpr (g.monotone (Set.compl_subset_compl.mpr h))⟩
  apply le_antisymm
  · apply OrderHom.le_gfp
    change g.lfpᶜ ⊆ (g (g.lfpᶜ)ᶜ)ᶜ
    rw [compl_compl, g.map_lfp]
  · rw [Set.subset_compl_comm]
    apply OrderHom.lfp_le
    change g (g'.gfpᶜ) ⊆ g'.gfpᶜ
    rw [Set.subset_compl_comm]
    exact g'.map_gfp.ge

private theorem compl_gfp_eq_lfp (g : Set U →o Set U) :
    g.gfpᶜ = (OrderHom.mk (fun Y ↦ (g Yᶜ)ᶜ)
      (fun _ _ h ↦ Set.compl_subset_compl.mpr
        (g.monotone (Set.compl_subset_compl.mpr h)))).lfp := by
  let g' : Set U →o Set U := ⟨fun Y ↦ (g Yᶜ)ᶜ,
    fun _ _ h ↦ Set.compl_subset_compl.mpr (g.monotone (Set.compl_subset_compl.mpr h))⟩
  have h1 : g'.lfpᶜ = g.gfp := by
    have h := compl_lfp_eq_gfp g'
    have hEq : OrderHom.mk (fun Y ↦ (g' Yᶜ)ᶜ)
        (fun _ _ h ↦ Set.compl_subset_compl.mpr
          (g'.monotone (Set.compl_subset_compl.mpr h))) = g := by
      ext Y u
      change u ∈ ((g Yᶜᶜ)ᶜ)ᶜ ↔ u ∈ g Y
      rw [compl_compl, compl_compl]
    rw [hEq] at h
    exact h
  rw [← h1, compl_compl]

/-- Prepending an unused slot `0` and complementing every remaining coordinate. -/
private def consCompl (X : Fin k → Set U) : Fin (k + 1) → Set U :=
  Fin.cons ∅ (fun j ↦ (X j)ᶜ)

private theorem consCompl_succ (X : Fin k → Set U) (j : Fin k) :
    consCompl X j.succ = (X j)ᶜ := by
  simp [consCompl]

/-- Complementing `evalFixpointStep f i X` equals evaluating the shifted dual operator at
level `i + 1`. -/
private theorem compl_evalFixpointStep (f : (Fin k → Set U) →o Set U) {i : ℕ} (hi : i ≤ k)
    (X : Fin k → Set U) :
    (evalFixpointStep f i X)ᶜ = evalFixpointStep (shiftDualOp f) (i + 1) (consCompl X) := by
  induction i generalizing X with
  | zero =>
    rw [evalFixpointStep_succ_even (shiftDualOp f) (Nat.zero_lt_succ k) ⟨0, rfl⟩]
    have hconst : evalFixpointSlice (shiftDualOp f) 0 (Nat.zero_lt_succ k) (consCompl X) =
        OrderHom.const (Set U) (f X)ᶜ := by
      ext Y u
      simp only [evalFixpointSlice_apply, evalFixpointStep_zero, shiftDualOp_apply,
        OrderHom.const_coe_coe]
      have harg : (fun j : Fin k ↦
          (Function.update (consCompl X) ⟨0, Nat.zero_lt_succ k⟩ Y j.succ)ᶜ) = X := by
        funext j
        have hne : j.succ ≠ ⟨0, Nat.zero_lt_succ k⟩ := Fin.succ_ne_zero j
        rw [Function.update_of_ne hne, consCompl_succ, compl_compl]
      rw [harg]
      rfl
    rw [hconst]
    apply le_antisymm
    · exact OrderHom.le_lfp _ fun b hb ↦ hb
    · exact OrderHom.lfp_le _ le_rfl
  | succ m ih =>
    have hmk : m < k := Nat.lt_of_succ_le hi
    have hms : m + 1 < k + 1 := Nat.succ_lt_succ hmk
    have hslice : OrderHom.mk
        (fun Y ↦ (evalFixpointSlice f m hmk X Yᶜ)ᶜ)
        (fun _ _ h ↦ Set.compl_subset_compl.mpr
          ((evalFixpointSlice f m hmk X).monotone (Set.compl_subset_compl.mpr h))) =
        evalFixpointSlice (shiftDualOp f) (m + 1) hms (consCompl X) := by
      ext Y u
      change u ∈ (evalFixpointStep f m (Function.update X ⟨m, hmk⟩ Yᶜ))ᶜ ↔
        u ∈ evalFixpointStep (shiftDualOp f) (m + 1) (Function.update (consCompl X) ⟨m + 1, hms⟩ Y)
      rw [ih (Nat.le_of_lt hmk)]
      have hupd : ∀ j : Fin (k + 1), m + 1 ≤ j.val →
          consCompl (Function.update X ⟨m, hmk⟩ Yᶜ) j =
            Function.update (consCompl X) ⟨m + 1, hms⟩ Y j := by
        intro j hj
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero (by
          intro h0
          have hv : j.val = 0 := congrArg Fin.val h0
          omega)
        rw [consCompl_succ]
        by_cases hjm : j' = ⟨m, hmk⟩
        · subst hjm
          have hidx : (⟨m, hmk⟩ : Fin k).succ = ⟨m + 1, hms⟩ := rfl
          rw [Function.update_self, compl_compl, hidx, Function.update_self]
        · have hidx : j'.succ ≠ ⟨m + 1, hms⟩ := by
            intro heq
            exact hjm (Fin.ext (by simpa [Fin.ext_iff] using heq))
          rw [Function.update_of_ne hjm, Function.update_of_ne hidx, consCompl_succ]
      rw [evalFixpointStep_congr (shiftDualOp f) (m + 1) hupd]
    rcases Nat.even_or_odd m with hm | hm
    · rw [evalFixpointStep_succ_even f hmk hm, evalFixpointStep_succ_odd (shiftDualOp f) hms
        (hm.add_one), compl_lfp_eq_gfp, hslice]
    · rw [evalFixpointStep_succ_odd f hmk hm, evalFixpointStep_succ_even (shiftDualOp f) hms
        (hm.add_one), compl_gfp_eq_lfp, hslice]

/-- De Morgan duality for closed nested fixpoint expressions:
`(evalFixpoint f)ᶜ = evalFixpoint (shiftDualOp f)`. -/
theorem compl_evalFixpoint (f : (Fin k → Set U) →o Set U) :
    (evalFixpoint f)ᶜ = evalFixpoint (shiftDualOp f) := by
  rw [evalFixpoint, compl_evalFixpointStep f le_rfl, evalFixpointStep_top]

/-! ### Reverse-Lexicographic Order on Ordinal Tuples -/

/-- Strict reverse-lexicographic comparison on coordinates `≥ j` of ordinal tuples
`a, b : Fin k → Ordinal` (higher index is more significant). -/
def TruncLexLt (j : Fin k) (a b : Fin k → Ordinal) : Prop :=
  ∃ r : Fin k, j ≤ r ∧ a r < b r ∧ ∀ s : Fin k, r < s → a s = b s

/-- Weak reverse-lexicographic comparison on coordinates `≥ j` of ordinal tuples. -/
def TruncLexLe (j : Fin k) (a b : Fin k → Ordinal) : Prop :=
  (∀ s : Fin k, j ≤ s → a s = b s) ∨ TruncLexLt j a b

theorem truncLexLt_iff {j : Fin k} {a b : Fin k → Ordinal} :
    TruncLexLt j a b ↔ ∃ r : Fin k, j ≤ r ∧ a r < b r ∧ ∀ s : Fin k, r < s → a s = b s :=
  Iff.rfl

theorem truncLexLe_iff {j : Fin k} {a b : Fin k → Ordinal} :
    TruncLexLe j a b ↔ (∀ s : Fin k, j ≤ s → a s = b s) ∨ TruncLexLt j a b :=
  Iff.rfl

theorem truncLexLt_imp_le {j : Fin k} {a b : Fin k → Ordinal} (h : TruncLexLt j a b) :
    TruncLexLe j a b :=
  Or.inr h

theorem truncLexLe_mono {j₁ j₂ : Fin k} {a b : Fin k → Ordinal} (hj : j₁ ≤ j₂)
    (h : TruncLexLe j₁ a b) : TruncLexLe j₂ a b := by
  rcases h with heq | ⟨r, hr, hlt, hag⟩
  · exact Or.inl fun s hs ↦ heq s (hj.trans hs)
  · by_cases h2 : j₂ ≤ r
    · exact Or.inr ⟨r, h2, hlt, hag⟩
    · refine Or.inl fun s hs ↦ hag s (lt_of_lt_of_le (not_le.mp h2) hs)

theorem truncLexLt_of_gt {j r : Fin k} {a b : Fin k → Ordinal} (hjr : j ≤ r)
    (hlt : a r < b r) (hag : ∀ s : Fin k, r < s → a s = b s) : TruncLexLt j a b :=
  ⟨r, hjr, hlt, hag⟩

/-- There is no infinite sequence of ordinal tuples `a : ℕ → Fin k → Ordinal` that is weakly
reverse-lexicographically non-increasing on coordinates `≥ j` and strictly decreases infinitely
often. -/
theorem no_infinite_truncLex_descent (j : Fin k) (a : ℕ → Fin k → Ordinal)
    (hle : ∀ t, TruncLexLe j (a (t + 1)) (a t))
    (hinf : ∃ᶠ t in atTop, TruncLexLt j (a (t + 1)) (a t)) : False := by
  have haux : ∀ d : ℕ, ∀ r : Fin k, k - r.val ≤ d →
      (∀ t, TruncLexLe r (a (t + 1)) (a t)) →
      (∃ᶠ t in atTop, TruncLexLt r (a (t + 1)) (a t)) → False := by
    intro d
    induction d with
    | zero =>
      intro r hr _ _
      have := r.isLt
      omega
    | succ d ih =>
      intro r hr hle_r hinf_r
      by_cases hlast : r.val + 1 < k
      · let r' : Fin k := ⟨r.val + 1, hlast⟩
        have hrr' : r ≤ r' := Fin.le_def.mpr (Nat.le_succ _)
        have hle_r' : ∀ t, TruncLexLe r' (a (t + 1)) (a t) :=
          fun t ↦ truncLexLe_mono hrr' (hle_r t)
        by_cases hinf_r' : ∃ᶠ t in atTop, TruncLexLt r' (a (t + 1)) (a t)
        · exact ih r' (by dsimp only [r']; omega) hle_r' hinf_r'
        · rw [Filter.not_frequently, Filter.eventually_atTop] at hinf_r'
          obtain ⟨T, hT⟩ := hinf_r'
          have hstable : ∀ t ≥ T, ∀ s : Fin k, r < s → a (t + 1) s = a t s := by
            intro t ht s hs
            have hr's : r' ≤ s := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hs))
            rcases hle_r' t with heq | hlt'
            · exact heq s hr's
            · exact absurd hlt' (hT t ht)
          have hmono : ∀ t ≥ T, a (t + 1) r ≤ a t r := by
            intro t ht
            rcases hle_r t with heq | ⟨q, hq, hlt, _⟩
            · exact (heq r le_rfl).le
            · by_cases hqr : q = r
              · subst hqr
                exact hlt.le
              · have hgt : r < q := lt_of_le_of_ne hq (Ne.symm hqr)
                exact absurd (hstable t ht q hgt) (ne_of_lt hlt)
          have hstrict : ∀ t ≥ T, TruncLexLt r (a (t + 1)) (a t) → a (t + 1) r < a t r := by
            intro t ht ⟨q, hq, hlt, _⟩
            by_cases hqr : q = r
            · subst hqr
              exact hlt
            · have hgt : r < q := lt_of_le_of_ne hq (Ne.symm hqr)
              exact absurd (hstable t ht q hgt) (ne_of_lt hlt)
          have hanti : ∀ m₁ m₂, T ≤ m₁ → m₁ ≤ m₂ → a m₂ r ≤ a m₁ r := by
            intro m₁ m₂ hm₁ h12
            induction h12 with
            | refl => exact le_rfl
            | @step m hm ih12 => exact (hmono m (hm₁.trans hm)).trans ih12
          let S : Set Ordinal := { o | ∃ t ≥ T, a t r = o }
          have hSne : S.Nonempty := ⟨a T r, T, le_rfl, rfl⟩
          obtain ⟨t₀, ht₀, hmin⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal)) S hSne
          obtain ⟨t₁, ht₁, hlt₁⟩ := Filter.frequently_atTop.mp hinf_r t₀
          have hlt_ord : a (t₁ + 1) r < a t₁ r := hstrict t₁ (ht₀.trans ht₁) hlt₁
          have hle_ord : a t₁ r ≤ a t₀ r := hanti t₀ t₁ ht₀ ht₁
          have hlt_min : a (t₁ + 1) r < WellFounded.min (wellFounded_lt (α := Ordinal)) S hSne :=
            lt_of_lt_of_le hlt_ord (hmin ▸ hle_ord)
          exact not_lt_of_ge (WellFoundedLT.min_le (s := S) (hx := ⟨t₁ + 1, by omega, rfl⟩))
            hlt_min
      · have htop : ∀ s : Fin k, ¬ r < s := by
          intro s hs
          have := s.isLt
          have := Fin.lt_def.mp hs
          omega
        have hmono : ∀ t, a (t + 1) r ≤ a t r := by
          intro t
          rcases hle_r t with heq | ⟨q, hq, hlt, _⟩
          · exact (heq r le_rfl).le
          · have hqr : q = r := le_antisymm (not_lt.mp (htop q)) hq
            subst hqr
            exact hlt.le
        have hstrict : ∀ t, TruncLexLt r (a (t + 1)) (a t) → a (t + 1) r < a t r := by
          intro t ⟨q, hq, hlt, _⟩
          have hqr : q = r := le_antisymm (not_lt.mp (htop q)) hq
          subst hqr
          exact hlt
        have hanti : ∀ m₁ m₂, m₁ ≤ m₂ → a m₂ r ≤ a m₁ r := by
          intro m₁ m₂ h12
          induction h12 with
          | refl => exact le_rfl
          | @step m _ ih12 => exact (hmono m).trans ih12
        let S : Set Ordinal := { o | ∃ t, a t r = o }
        have hSne : S.Nonempty := ⟨a 0 r, 0, rfl⟩
        obtain ⟨t₀, hmin⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal)) S hSne
        obtain ⟨t₁, ht₁, hlt₁⟩ := Filter.frequently_atTop.mp hinf_r t₀
        have hlt_min : a (t₁ + 1) r < WellFounded.min (wellFounded_lt (α := Ordinal)) S hSne :=
          lt_of_lt_of_le (hstrict t₁ hlt₁) (hmin ▸ hanti t₀ t₁ ht₁)
        exact not_lt_of_ge (WellFoundedLT.min_le (s := S) (hx := ⟨t₁ + 1, rfl⟩)) hlt_min
  exact haux k j (Nat.sub_le k j.val) hle hinf

/-! ### Canonical Ordinal Progress Measure for Nested Fixpoints -/

/-- Every element of `lfpApprox g ⊥ α` already enters `g (lfpApprox g ⊥ β)` for some `β < α`. -/
private theorem exists_lt_of_mem_lfpApprox {g : Set U →o Set U} {u : U} {α : Ordinal}
    (hu : u ∈ OrdinalApprox.lfpApprox g ⊥ α) :
    ∃ β < α, u ∈ g (OrdinalApprox.lfpApprox g ⊥ β) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [OrdinalApprox.lfpApprox_zero] at hu
    exact False.elim hu
  | add_one β _ =>
    rw [OrdinalApprox.lfpApprox_add_one g bot_le β] at hu
    exact ⟨β, Order.lt_add_one_iff.mpr le_rfl, hu⟩
  | limit γ hlim ih =>
    rw [OrdinalApprox.lfpApprox_of_isSuccLimit g hlim] at hu
    simp only [Set.iSup_eq_iUnion, Set.mem_iUnion] at hu
    obtain ⟨⟨δ, hδlt⟩, huδ⟩ := hu
    obtain ⟨β, hβδ, hβ⟩ := ih δ hδlt huδ
    exact ⟨β, hβδ.trans hδlt, hβ⟩

/-- Least ordinal `β` such that `u ∈ g (lfpApprox g ⊥ β)`, for `u ∈ g.lfp`. -/
private noncomputable def leastApproxPred (g : Set U →o Set U) (u : U) : Ordinal :=
  @dite _ (∃ β : Ordinal, u ∈ g (OrdinalApprox.lfpApprox g ⊥ β)) (Classical.propDecidable _)
    (fun h ↦ WellFoundedLT.min { β : Ordinal | u ∈ g (OrdinalApprox.lfpApprox g ⊥ β) } h)
    (fun _ ↦ 0)

private theorem leastApproxPred_mem {g : Set U →o Set U} {u : U} (hu : u ∈ g.lfp) :
    u ∈ g (OrdinalApprox.lfpApprox g ⊥ (leastApproxPred g u)) := by
  classical
  have hex : ∃ β : Ordinal, u ∈ g (OrdinalApprox.lfpApprox g ⊥ β) := by
    obtain ⟨α, hα⟩ := OrdinalApprox.lfp_mem_range_lfpApprox g
    have huα : u ∈ OrdinalApprox.lfpApprox g ⊥ α := by rwa [hα]
    obtain ⟨β, _, hβ⟩ := exists_lt_of_mem_lfpApprox huα
    exact ⟨β, hβ⟩
  unfold leastApproxPred
  simp only [hex, ↓reduceDIte]
  exact WellFounded.min_mem (wellFounded_lt (α := Ordinal))
    { β : Ordinal | u ∈ g (OrdinalApprox.lfpApprox g ⊥ β) } hex

private theorem leastApproxPred_le_of_mem {g : Set U →o Set U} {u : U} {α : Ordinal}
    (hu : u ∈ OrdinalApprox.lfpApprox g ⊥ α) :
    leastApproxPred g u + 1 ≤ α := by
  classical
  obtain ⟨β, hβα, hβ⟩ := exists_lt_of_mem_lfpApprox hu
  have hex : ∃ β' : Ordinal, u ∈ g (OrdinalApprox.lfpApprox g ⊥ β') := ⟨β, hβ⟩
  have hle : leastApproxPred g u ≤ β := by
    unfold leastApproxPred
    simp only [hex, ↓reduceDIte]
    exact WellFoundedLT.min_le (s := { β' : Ordinal | u ∈ g (OrdinalApprox.lfpApprox g ⊥ β') })
      (hx := hβ)
  exact Order.add_one_le_of_lt (lt_of_le_of_lt hle hβα)

/-- Joint recursion computing the canonical ordinal signature and witness tuple for
`evalFixpointStep f i X` at element `u`. -/
noncomputable def ordWitness (f : (Fin k → Set U) →o Set U) :
    (i : ℕ) → (Fin k → Set U) → U → (Fin k → Ordinal) × (Fin k → Set U)
  | 0, X, _ => (fun _ ↦ 0, X)
  | m + 1, X, u =>
    if h : m < k then
      let g := evalFixpointSlice f m h X
      if Even m then
        let β := leastApproxPred g u
        let X' := Function.update X ⟨m, h⟩ (OrdinalApprox.lfpApprox g ⊥ β)
        let res := ordWitness f m X' u
        (Function.update res.1 ⟨m, h⟩ (β + 1), res.2)
      else
        let X' := Function.update X ⟨m, h⟩ g.gfp
        ordWitness f m X' u
    else
      ordWitness f m X u

/-- Canonical ordinal progress measure for elements of `evalFixpoint f`, assigning an ordinal
to each coordinate `Fin k` (`0` at odd indices, corresponding to even priorities). -/
noncomputable def ordSig (f : (Fin k → Set U) →o Set U) (u : U) : Fin k → Ordinal :=
  (ordWitness f k (fun _ ↦ ∅) u).1

/-- Canonical witness tuple `Y ∈ 𝒫(U)^k` for `u ∈ evalFixpoint f`. -/
noncomputable def ordWitnessTuple (f : (Fin k → Set U) →o Set U) (u : U) : Fin k → Set U :=
  (ordWitness f k (fun _ ↦ ∅) u).2

/-- Core invariant of `ordWitness` at every level `i ≤ k`. -/
private theorem ordWitness_spec (f : (Fin k → Set U) →o Set U) {i : ℕ} (hi : i ≤ k) :
    ∀ (X : Fin k → Set U),
      (∀ u, ∀ s : Fin k, i ≤ s.val → (ordWitness f i X u).1 s = 0) ∧
      (∀ u, ∀ s : Fin k, Odd s.val → (ordWitness f i X u).1 s = 0) ∧
      ∀ u ∈ evalFixpointStep f i X,
        let sig := (ordWitness f i X u).1
        let Y := (ordWitness f i X u).2
        u ∈ f Y ∧
        (∀ j : Fin k, i ≤ j.val → Y j = X j) ∧
        (∀ j : Fin k, j.val < i → ∀ u' ∈ Y j,
          u' ∈ evalFixpointStep f i X ∧
          (Odd j.val → TruncLexLe j (ordWitness f i X u').1 sig) ∧
          (Even j.val → TruncLexLt j (ordWitness f i X u').1 sig)) := by
  induction i with
  | zero =>
    intro X
    refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun u hu ↦ ⟨hu, fun _ _ ↦ rfl, ?_⟩⟩
    intro j hj
    exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    intro X
    have hmk : m < k := Nat.lt_of_succ_le hi
    let g := evalFixpointSlice f m hmk X
    rcases Nat.even_or_odd m with hm | hm
    · -- Even m (odd priority m + 1, least fixpoint μ)
      have hzero : ∀ u, ∀ s : Fin k, m + 1 ≤ s.val → (ordWitness f (m + 1) X u).1 s = 0 := by
        intro u s hs
        have hsne : s ≠ ⟨m, hmk⟩ := fun heq ↦ by
          have : s.val = m := congrArg Fin.val heq
          omega
        simp only [ordWitness, hmk, ↓reduceDIte, hm, ↓reduceIte, Function.update_of_ne hsne]
        exact (ih (Nat.le_of_lt hmk) _).1 u s (by omega)
      have hodd0 : ∀ u, ∀ s : Fin k, Odd s.val → (ordWitness f (m + 1) X u).1 s = 0 := by
        intro u s hs
        have hsne : s ≠ ⟨m, hmk⟩ := fun heq ↦ by
          have : s.val = m := congrArg Fin.val heq
          rw [this] at hs
          exact (Nat.not_odd_iff_even.mpr hm) hs
        simp only [ordWitness, hmk, ↓reduceDIte, hm, ↓reduceIte, Function.update_of_ne hsne]
        exact (ih (Nat.le_of_lt hmk) _).2.1 u s hs
      refine ⟨hzero, hodd0, ?_⟩
      intro u hu
      have hug : u ∈ g.lfp := by rwa [evalFixpointStep_succ_even f hmk hm] at hu
      let β := leastApproxPred g u
      let X' := Function.update X ⟨m, hmk⟩ (OrdinalApprox.lfpApprox g ⊥ β)
      have hum : u ∈ evalFixpointStep f m X' := leastApproxPred_mem hug
      obtain ⟨hih0, _, hih⟩ := ih (Nat.le_of_lt hmk) X'
      obtain ⟨hfu, hYeq, hYstep⟩ := hih u hum
      have hsig_eq : (ordWitness f (m + 1) X u).1 =
          Function.update (ordWitness f m X' u).1 ⟨m, hmk⟩ (β + 1) := by
        simp only [ordWitness, hmk, ↓reduceDIte, hm, ↓reduceIte]
        rfl
      have hY_eq : (ordWitness f (m + 1) X u).2 = (ordWitness f m X' u).2 := by
        simp only [ordWitness, hmk, ↓reduceDIte, hm, ↓reduceIte]
        rfl
      refine ⟨by simpa only [hY_eq] using hfu, ?_, ?_⟩
      · intro j hj
        rw [hY_eq, hYeq j (by omega)]
        have hjne : j ≠ ⟨m, hmk⟩ := fun heq ↦ by
          have : j.val = m := congrArg Fin.val heq
          omega
        exact Function.update_of_ne hjne _ X
      · intro j hj u' hu'
        rw [hY_eq] at hu'
        by_cases hjm : j = ⟨m, hmk⟩
        · subst hjm
          rw [hYeq ⟨m, hmk⟩ le_rfl] at hu'
          dsimp only [X'] at hu'
          rw [Function.update_self] at hu'
          have hu'g : u' ∈ g.lfp :=
            OrdinalApprox.lfpApprox_le_of_mem_fixedPoints g g.isFixedPt_lfp bot_le β hu'
          have hu'ev : u' ∈ evalFixpointStep f (m + 1) X := by
            rwa [evalFixpointStep_succ_even f hmk hm]
          have hβ'lt : leastApproxPred g u' + 1 < β + 1 :=
            Order.lt_add_one_iff.mpr (leastApproxPred_le_of_mem hu')
          have hlt : TruncLexLt ⟨m, hmk⟩ (ordWitness f (m + 1) X u').1
              (ordWitness f (m + 1) X u).1 := by
            refine ⟨⟨m, hmk⟩, le_rfl, ?_, ?_⟩
            · simp only [ordWitness, hmk, ↓reduceDIte, hm, ↓reduceIte, Function.update_self]
              exact hβ'lt
            · intro s hs
              rw [hzero u' s (Fin.lt_def.mp hs), hzero u s (Fin.lt_def.mp hs)]
          exact ⟨hu'ev, fun _ ↦ truncLexLt_imp_le hlt, fun _ ↦ hlt⟩
        · have hjlt : j.val < m := by
            have hne : j.val ≠ m := fun heq ↦ hjm (Fin.ext heq)
            omega
          obtain ⟨hu'm, hle', hlt'⟩ := hYstep j hjlt u' hu'
          have hu'approx : u' ∈ OrdinalApprox.lfpApprox g ⊥ (β + 1) := by
            rw [OrdinalApprox.lfpApprox_add_one g bot_le β]
            exact hu'm
          have hu'g : u' ∈ g.lfp :=
            OrdinalApprox.lfpApprox_le_of_mem_fixedPoints g g.isFixedPt_lfp bot_le (β + 1) hu'approx
          have hu'ev : u' ∈ evalFixpointStep f (m + 1) X := by
            rwa [evalFixpointStep_succ_even f hmk hm]
          have hβ'le : leastApproxPred g u' + 1 ≤ β + 1 := leastApproxPred_le_of_mem hu'approx
          rcases lt_or_eq_of_le hβ'le with hβ'lt | hβ'eq
          · have hlt : TruncLexLt j (ordWitness f (m + 1) X u').1
                (ordWitness f (m + 1) X u).1 := by
              refine ⟨⟨m, hmk⟩, Fin.le_def.mpr (Nat.le_of_lt hjlt), ?_, ?_⟩
              · simp only [ordWitness, hmk, ↓reduceDIte, hm, ↓reduceIte, Function.update_self]
                exact hβ'lt
              · intro s hs
                rw [hzero u' s (Fin.lt_def.mp hs), hzero u s (Fin.lt_def.mp hs)]
            exact ⟨hu'ev, fun _ ↦ truncLexLt_imp_le hlt, fun _ ↦ hlt⟩
          · have hβeq : leastApproxPred g u' = β := by
              apply le_antisymm
              · exact Order.lt_add_one_iff.mp (hβ'eq ▸ Order.lt_add_one_iff.mpr le_rfl)
              · exact Order.lt_add_one_iff.mp (hβ'eq.symm ▸ Order.lt_add_one_iff.mpr le_rfl)
            have hsig'_eq : (ordWitness f (m + 1) X u').1 =
                Function.update (ordWitness f m X' u').1 ⟨m, hmk⟩ (β + 1) := by
              simp only [ordWitness, hmk, ↓reduceDIte, hm, ↓reduceIte]
              change Function.update (ordWitness f m
                (Function.update X ⟨m, hmk⟩ (OrdinalApprox.lfpApprox g ⊥ (leastApproxPred g u')))
                u').1 ⟨m, hmk⟩ (leastApproxPred g u' + 1) = _
              rw [hβeq]
            have hliftLt : TruncLexLt j (ordWitness f m X' u').1 (ordWitness f m X' u).1 →
                TruncLexLt j (ordWitness f (m + 1) X u').1 (ordWitness f (m + 1) X u).1 := by
              rintro ⟨r, hr, hlt, hag⟩
              have hrm : r.val < m := by
                by_contra hge
                push Not at hge
                rw [hih0 u' r hge, hih0 u r hge] at hlt
                exact lt_irrefl _ hlt
              have hrne : r ≠ ⟨m, hmk⟩ := fun heq ↦ by
                have : r.val = m := congrArg Fin.val heq
                omega
              refine ⟨r, hr, ?_, ?_⟩
              · rw [hsig'_eq, hsig_eq, Function.update_of_ne hrne, Function.update_of_ne hrne]
                exact hlt
              · intro s hs
                rw [hsig'_eq, hsig_eq]
                by_cases hsm : s = ⟨m, hmk⟩
                · subst hsm
                  simp only [Function.update_self]
                · rw [Function.update_of_ne hsm, Function.update_of_ne hsm]
                  exact hag s hs
            refine ⟨hu'ev, ?_, fun hj_ev ↦ hliftLt (hlt' hj_ev)⟩
            intro hj_odd
            rcases hle' hj_odd with heq | hlt
            · left
              intro s hs
              rw [hsig'_eq, hsig_eq]
              by_cases hsm : s = ⟨m, hmk⟩
              · subst hsm
                simp only [Function.update_self]
              · rw [Function.update_of_ne hsm, Function.update_of_ne hsm]
                exact heq s hs
            · exact Or.inr (hliftLt hlt)
    · -- Odd m (even priority m + 1, greatest fixpoint ν)
      have hne : ¬ Even m := Nat.not_even_iff_odd.mpr hm
      let X' := Function.update X ⟨m, hmk⟩ g.gfp
      obtain ⟨hih0, hihodd, hih⟩ := ih (Nat.le_of_lt hmk) X'
      have hord_eq : ∀ u, ordWitness f (m + 1) X u = ordWitness f m X' u := by
        intro u
        simp only [ordWitness, hmk, ↓reduceDIte, hne, ↓reduceIte]
        rfl
      refine ⟨fun u s hs ↦ by rw [hord_eq]; exact hih0 u s (by omega),
        fun u s hs ↦ by rw [hord_eq]; exact hihodd u s hs, ?_⟩
      intro u hu
      have hug : u ∈ g.gfp := by rwa [evalFixpointStep_succ_odd f hmk hm] at hu
      have hum : u ∈ evalFixpointStep f m X' := by
        change u ∈ g g.gfp
        rwa [g.map_gfp]
      obtain ⟨hfu, hYeq, hYstep⟩ := hih u hum
      refine ⟨by rw [hord_eq]; exact hfu, ?_, ?_⟩
      · intro j hj
        rw [hord_eq, hYeq j (by omega)]
        have hjne : j ≠ ⟨m, hmk⟩ := fun heq ↦ by
          have : j.val = m := congrArg Fin.val heq
          omega
        exact Function.update_of_ne hjne _ X
      · intro j hj u' hu'
        rw [hord_eq] at hu'
        by_cases hjm : j = ⟨m, hmk⟩
        · subst hjm
          rw [hYeq ⟨m, hmk⟩ le_rfl] at hu'
          dsimp only [X'] at hu'
          rw [Function.update_self] at hu'
          have hu'ev : u' ∈ evalFixpointStep f (m + 1) X := by
            rwa [evalFixpointStep_succ_odd f hmk hm]
          refine ⟨hu'ev, ?_, fun hev ↦ absurd hev hne⟩
          intro _
          left
          intro s hs
          rw [hord_eq, hord_eq, hih0 u' s hs, hih0 u s hs]
        · have hjlt : j.val < m := by
            have hne' : j.val ≠ m := fun heq ↦ hjm (Fin.ext heq)
            omega
          obtain ⟨hu'm, hle', hlt'⟩ := hYstep j hjlt u' hu'
          have hu'ev : u' ∈ evalFixpointStep f (m + 1) X := by
            rw [evalFixpointStep_succ_odd f hmk hm]
            change u' ∈ g g.gfp at hu'm
            rwa [g.map_gfp] at hu'm
          refine ⟨hu'ev, ?_, ?_⟩
          · intro hj_odd
            rw [hord_eq, hord_eq]
            exact hle' hj_odd
          · intro hj_ev
            rw [hord_eq, hord_eq]
            exact hlt' hj_ev

/-- Odd coordinates (even priorities) of `ordSig f u` are identically `0`. -/
theorem ordSig_odd_eq_zero (f : (Fin k → Set U) →o Set U) (u : U) (s : Fin k) (hs : Odd s.val) :
    ordSig f u s = 0 :=
  (ordWitness_spec f le_rfl (fun _ ↦ ∅)).2.1 u s hs

/-- Main property of the canonical ordinal signature `ordSig` and witness tuple `ordWitnessTuple`
for any `u ∈ evalFixpoint f`. -/
theorem ordSig_spec (f : (Fin k → Set U) →o Set U) {u : U} (hu : u ∈ evalFixpoint f) :
    u ∈ f (ordWitnessTuple f u) ∧
    ∀ j : Fin k, ∀ u' ∈ ordWitnessTuple f u j,
      u' ∈ evalFixpoint f ∧
      (Odd j.val → TruncLexLe j (ordSig f u') (ordSig f u)) ∧
      (Even j.val → TruncLexLt j (ordSig f u') (ordSig f u)) := by
  obtain ⟨hfu, _, hstep⟩ := (ordWitness_spec f le_rfl (fun _ ↦ ∅)).2.2 u hu
  exact ⟨hfu, fun j u' hu' ↦ hstep j j.isLt u' hu'⟩

/-- Auxiliary parity-descent lemma: if a sequence of elements `u : ℕ → U` and indices
`idx : ℕ → Fin k` satisfies `TruncLexLe (idx t) (sig (u (t+1))) (sig (u t))` at even priorities
and `TruncLexLt (idx t)` at odd priorities, then the maximal infinitely recurring priority
`idx t + 1` is even. -/
theorem parity_of_ordSig_descent {sig : U → Fin k → Ordinal} {u : ℕ → U} {idx : ℕ → Fin k}
    (hle : ∀ t, Odd (idx t).val → TruncLexLe (idx t) (sig (u (t + 1))) (sig (u t)))
    (hlt : ∀ t, Even (idx t).val → TruncLexLt (idx t) (sig (u (t + 1))) (sig (u t))) :
    ∃ p : ℕ, Even p ∧ (∃ᶠ t in atTop, (idx t).val + 1 = p) ∧
      ∀ q : ℕ, p < q → ¬ ∃ᶠ t in atTop, (idx t).val + 1 = q := by
  obtain ⟨p, hpk, hinf, hmax⟩ := exists_max_frequently_of_bdd (f := fun t ↦ (idx t).val + 1)
    (k := k) (fun t ↦ (idx t).isLt)
  refine ⟨p, ?_, hinf, hmax⟩
  rcases Nat.even_or_odd p with hev | hodd
  · exact hev
  · exfalso
    have hp1 : 1 ≤ p := by
      obtain ⟨t, _, ht⟩ := Filter.frequently_atTop.mp hinf 0
      omega
    let j : Fin k := ⟨p - 1, by omega⟩
    have hjval : j.val + 1 = p := by
      dsimp only [j]
      omega
    have hjeven : Even j.val := by
      obtain ⟨a, ha⟩ := hodd
      exact ⟨a, by dsimp only [j]; omega⟩
    have hno_gt : ∀ᶠ t in atTop, idx t ≤ j := by
      let hiSet : Finset ℕ := (Finset.range (k + 1)).filter (p < ·)
      have hall : ∀ q ∈ hiSet, ∀ᶠ t in atTop, (idx t).val + 1 ≠ q := by
        intro q hq
        rw [Finset.mem_filter] at hq
        exact Filter.not_frequently.mp (hmax q hq.2)
      filter_upwards [(Filter.eventually_all_finset hiSet).2 hall] with t ht
      by_contra hgt
      have hlt' : j < idx t := not_le.mp hgt
      have hmem : (idx t).val + 1 ∈ hiSet := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (idx t).isLt, by have := Fin.lt_def.mp hlt'; omega⟩
      exact ht ((idx t).val + 1) hmem rfl
    rw [Filter.eventually_atTop] at hno_gt
    obtain ⟨T, hT⟩ := hno_gt
    let a : ℕ → Fin k → Ordinal := fun n ↦ sig (u (n + T))
    have hle_a : ∀ n, TruncLexLe j (a (n + 1)) (a n) := by
      intro n
      have hle_t : idx (n + T) ≤ j := hT (n + T) (Nat.le_add_left T n)
      have hstep : TruncLexLe (idx (n + T)) (a (n + 1)) (a n) := by
        have hidx : n + 1 + T = n + T + 1 := by omega
        change TruncLexLe (idx (n + T)) (sig (u (n + 1 + T))) (sig (u (n + T)))
        rw [hidx]
        rcases Nat.even_or_odd (idx (n + T)).val with he | ho
        · exact truncLexLt_imp_le (hlt (n + T) he)
        · exact hle (n + T) ho
      exact truncLexLe_mono hle_t hstep
    have hinf_a : ∃ᶠ n in atTop, TruncLexLt j (a (n + 1)) (a n) := by
      have hinf_shift : ∃ᶠ n in atTop, (idx (n + T)).val + 1 = p :=
        (frequently_atTop_add_iff T).mpr hinf
      refine hinf_shift.mono fun n hn ↦ ?_
      have heq : idx (n + T) = j := Fin.ext (by omega)
      have hidx : n + 1 + T = n + T + 1 := by omega
      change TruncLexLt j (sig (u (n + 1 + T))) (sig (u (n + T)))
      rw [hidx, ← heq]
      exact hlt (n + T) (heq.symm ▸ hjeven)
    exact no_infinite_truncLex_descent j a hle_a hinf_a

/-! ### Fixpoint Games (`G_e`) and Lemma (`BaldanKMP19`, `main.tex:607-609`) -/

/-- Nodes of the fixpoint game `G_e` associated with a `k`-ary monotone operator
`f : (Fin k → Set U) →o Set U`, matching `main.tex:585-599`. -/
inductive FixpointGameNode (U : Type u) (k : ℕ) : Type u
  /-- Element node `u ∈ U`, owned by player `∃` with priority `0`. -/
  | elem (u : U)
  /-- Tuple node `X ∈ 𝒫(U)^k`, owned by player `∀` with priority `0`. -/
  | tuple (X : Fin k → Set U)
  /-- Priority-annotated node `(u, i) ∈ U × [k]`, owned by player `∀` with priority `i + 1`. -/
  | pair (u : U) (i : Fin k)

/-- The fixpoint parity game `G_e` associated with `f : (Fin k → Set U) →o Set U`,
matching the table at `main.tex:589-599`. -/
def fixpointGame (f : (Fin k → Set U) →o Set U) : ParityGame (FixpointGameNode U k) where
  arena :=
    { owner := fun
        | .elem _ => .exists
        | .tuple _ => .forall
        | .pair _ _ => .forall
      edge := fun a b ↦
        match a, b with
        | .elem u, .tuple X => u ∈ f X
        | .tuple X, .pair u i => u ∈ X i
        | .pair u _, .elem u' => u' = u
        | _, _ => False }
  prio := fun
    | .elem _ => 0
    | .tuple _ => 0
    | .pair _ i => i.val + 1

@[simp]
theorem fixpointGame_owner_elem (f : (Fin k → Set U) →o Set U) (u : U) :
    (fixpointGame f).arena.owner (.elem u) = .exists := by rfl

@[simp]
theorem fixpointGame_owner_tuple (f : (Fin k → Set U) →o Set U) (X : Fin k → Set U) :
    (fixpointGame f).arena.owner (.tuple X) = .forall := by rfl

@[simp]
theorem fixpointGame_owner_pair (f : (Fin k → Set U) →o Set U) (u : U) (i : Fin k) :
    (fixpointGame f).arena.owner (.pair u i) = .forall := by rfl

@[simp]
theorem fixpointGame_prio_elem (f : (Fin k → Set U) →o Set U) (u : U) :
    (fixpointGame f).prio (.elem u) = 0 := by rfl

@[simp]
theorem fixpointGame_prio_tuple (f : (Fin k → Set U) →o Set U) (X : Fin k → Set U) :
    (fixpointGame f).prio (.tuple X) = 0 := by rfl

@[simp]
theorem fixpointGame_prio_pair (f : (Fin k → Set U) →o Set U) (u : U) (i : Fin k) :
    (fixpointGame f).prio (.pair u i) = i.val + 1 := by rfl

theorem fixpointGame_edge_elem_tuple (f : (Fin k → Set U) →o Set U) (u : U) (X : Fin k → Set U) :
    (fixpointGame f).arena.edge (.elem u) (.tuple X) ↔ u ∈ f X := Iff.rfl

theorem fixpointGame_edge_tuple_pair (f : (Fin k → Set U) →o Set U) (X : Fin k → Set U)
    (u : U) (i : Fin k) :
    (fixpointGame f).arena.edge (.tuple X) (.pair u i) ↔ u ∈ X i := Iff.rfl

theorem fixpointGame_edge_pair_elem (f : (Fin k → Set U) →o Set U) (u u' : U) (i : Fin k) :
    (fixpointGame f).arena.edge (.pair u i) (.elem u') ↔ u' = u := Iff.rfl

theorem fixpointGame_edge_iff (f : (Fin k → Set U) →o Set U) (a b : FixpointGameNode U k) :
    (fixpointGame f).arena.edge a b ↔
      match a, b with
      | .elem u, .tuple X => u ∈ f X
      | .tuple X, .pair u i => u ∈ X i
      | .pair u _, .elem u' => u' = u
      | _, _ => False := Iff.rfl

/-- Every infinite play in `fixpointGame f` starting at `.elem u₀` strictly alternates
`elem → tuple → pair → elem` in period 3. -/
theorem fixpointGame_play_tripartite (f : (Fin k → Set U) →o Set U)
    {π : ωSequence (FixpointGameNode U k)} (hplay : (fixpointGame f).arena.IsPlay π)
    {u₀ : U} (h0 : π 0 = .elem u₀) :
    ∃ (u : ℕ → U) (X : ℕ → Fin k → Set U) (idx : ℕ → Fin k),
      u 0 = u₀ ∧
      (∀ r, π (3 * r) = .elem (u r) ∧
            π (3 * r + 1) = .tuple (X r) ∧
            π (3 * r + 2) = .pair (u (r + 1)) (idx r) ∧
            u r ∈ f (X r) ∧ u (r + 1) ∈ X r (idx r)) := by
  rw [Arena.isPlay_iff] at hplay
  have hstep : ∀ r, ∃ ur Xr ur' ir,
      π (3 * r) = .elem ur ∧ π (3 * r + 1) = .tuple Xr ∧
      π (3 * r + 2) = .pair ur' ir ∧ π (3 * (r + 1)) = .elem ur' ∧
      ur ∈ f Xr ∧ ur' ∈ Xr ir := by
    intro r
    induction r with
    | zero =>
      have h1 := hplay 0
      rw [h0] at h1
      cases hπ1 : π 1 with
      | elem _ => simp [fixpointGame, hπ1] at h1
      | pair _ _ => simp [fixpointGame, hπ1] at h1
      | tuple X0 =>
        rw [hπ1] at h1
        have h2 := hplay 1
        rw [hπ1] at h2
        cases hπ2 : π 2 with
        | elem _ => simp [fixpointGame, hπ2] at h2
        | tuple _ => simp [fixpointGame, hπ2] at h2
        | pair u1 i0 =>
          rw [hπ2] at h2
          have h3 := hplay 2
          rw [hπ2] at h3
          cases hπ3 : π 3 with
          | tuple _ => simp [fixpointGame, hπ3] at h3
          | pair _ _ => simp [fixpointGame, hπ3] at h3
          | elem u1' =>
            rw [hπ3] at h3
            have heq : u1' = u1 := h3
            subst heq
            exact ⟨u₀, X0, u1', i0, h0, rfl, rfl, rfl, h1, h2⟩
    | succ r ih =>
      obtain ⟨_, _, ur, _, _, _, _, h3r, _, _⟩ := ih
      have h1 := hplay (3 * (r + 1))
      rw [h3r] at h1
      cases hπ1 : π (3 * (r + 1) + 1) with
      | elem _ => simp [fixpointGame, hπ1] at h1
      | pair _ _ => simp [fixpointGame, hπ1] at h1
      | tuple Xr =>
        rw [hπ1] at h1
        have h2 := hplay (3 * (r + 1) + 1)
        rw [hπ1] at h2
        cases hπ2 : π (3 * (r + 1) + 2) with
        | elem _ => simp [fixpointGame, hπ2] at h2
        | tuple _ => simp [fixpointGame, hπ2] at h2
        | pair ur' ir =>
          rw [hπ2] at h2
          have h3 := hplay (3 * (r + 1) + 2)
          rw [hπ2] at h3
          have h3eq : 3 * (r + 1) + 2 + 1 = 3 * (r + 2) := by omega
          rw [h3eq] at h3
          cases hπ3 : π (3 * (r + 2)) with
          | tuple _ => simp [fixpointGame, hπ3] at h3
          | pair _ _ => simp [fixpointGame, hπ3] at h3
          | elem ur'' =>
            rw [hπ3] at h3
            have heq : ur'' = ur' := h3
            subst heq
            exact ⟨ur, Xr, ur'', ir, h3r, rfl, rfl, rfl, h1, h2⟩
  choose u X u' idx hspec using hstep
  have hu0 : u 0 = u₀ := by
    have := (hspec 0).1
    rw [h0] at this
    exact FixpointGameNode.elem.inj this.symm
  have hu'eq : ∀ r, u' r = u (r + 1) := by
    intro r
    have h1 := (hspec r).2.2.2.1
    have h2 := (hspec (r + 1)).1
    rw [h1] at h2
    exact FixpointGameNode.elem.inj h2
  refine ⟨u, X, idx, hu0, fun r ↦ ?_⟩
  obtain ⟨h1, h2, h3, _, h5, h6⟩ := hspec r
  rw [hu'eq r] at h3 h6
  exact ⟨h1, h2, h3, h5, h6⟩

/-- In a tripartite play of `fixpointGame f`, a priority `p ≥ 1` occurs infinitely often in `π`
iff `(idx r).val + 1 = p` occurs infinitely often in `r`. -/
theorem fixpointGame_frequently_prio_iff (f : (Fin k → Set U) →o Set U)
    {π : ωSequence (FixpointGameNode U k)} {u : ℕ → U} {X : ℕ → Fin k → Set U}
    {idx : ℕ → Fin k}
    (htri : ∀ r, π (3 * r) = .elem (u r) ∧ π (3 * r + 1) = .tuple (X r) ∧
      π (3 * r + 2) = .pair (u (r + 1)) (idx r))
    {p : ℕ} (hp : 1 ≤ p) :
    (∃ᶠ t in atTop, (fixpointGame f).prio (π t) = p) ↔
      (∃ᶠ r in atTop, (idx r).val + 1 = p) := by
  simp only [Filter.frequently_atTop]
  constructor
  · intro h N
    obtain ⟨t, ht, hpt⟩ := h (3 * N)
    let r := t / 3
    have hr : N ≤ r := by omega
    have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have ht_eq : t = 3 * r := by omega
      rw [ht_eq, (htri r).1, fixpointGame_prio_elem] at hpt
      omega
    · have ht_eq : t = 3 * r + 1 := by omega
      rw [ht_eq, (htri r).2.1, fixpointGame_prio_tuple] at hpt
      omega
    · have ht_eq : t = 3 * r + 2 := by omega
      rw [ht_eq, (htri r).2.2, fixpointGame_prio_pair] at hpt
      exact ⟨r, hr, hpt⟩
  · intro h N
    obtain ⟨r, hr, hpr⟩ := h N
    refine ⟨3 * r + 2, by omega, ?_⟩
    rw [(htri r).2.2, fixpointGame_prio_pair]
    exact hpr

/-- Uniform positional winning strategy for player `∃` in `fixpointGame f` on `evalFixpoint f`. -/
theorem fixpointGame_positional_winning_of_mem (f : (Fin k → Set U) →o Set U) :
    ∃ s : FixpointGameNode U k → FixpointGameNode U k,
      ∀ u ∈ evalFixpoint f,
        (fixpointGame f).arena.IsPositionalWinning .exists (fixpointGame f).objective s
          (.elem u) := by
  let s : FixpointGameNode U k → FixpointGameNode U k := fun
    | .elem u => .tuple (ordWitnessTuple f u)
    | x => x
  refine ⟨s, fun u₀ hu₀ ↦ ?_⟩
  rw [Arena.isPositionalWinning_iff, Arena.isWinningStrategy_iff, Arena.isValidFrom_iff]
  refine ⟨?_, ?_⟩
  · intro hist node hpref hown
    have hmem : ∀ h n, (fixpointGame f).arena.CompatiblePrefix .exists
        (Arena.positionalToStrategy s) (.elem u₀) h n →
        match n with
        | .elem u => u ∈ evalFixpoint f
        | .tuple X => ∃ u ∈ evalFixpoint f, X = ordWitnessTuple f u
        | .pair u _ => u ∈ evalFixpoint f := by
      intro h n hp
      induction hp with
      | start => exact hu₀
      | @step h' a b _ he hc ih =>
        cases a with
        | elem u =>
          have hbe : b = .tuple (ordWitnessTuple f u) := by
            simpa only [Arena.positionalToStrategy_apply] using hc rfl
          subst hbe
          exact ⟨u, ih, rfl⟩
        | tuple X =>
          cases b with
          | elem _ => exact False.elim he
          | tuple _ => exact False.elim he
          | pair u' i =>
            obtain ⟨u, hu, rfl⟩ := ih
            exact ((ordSig_spec f hu).2 i u' he).1
        | pair u i =>
          cases b with
          | elem u' =>
            have hEq : u' = u := he
            subst hEq
            exact ih
          | tuple _ => exact False.elim he
          | pair _ _ => exact False.elim he
    have hn := hmem hist node hpref
    cases node with
    | elem u =>
      rw [Arena.positionalToStrategy_apply]
      exact (ordSig_spec f hn).1
    | tuple _ => simp [fixpointGame] at hown
    | pair _ _ => simp [fixpointGame] at hown
  · intro π hplay h0 hcomp
    rw [Arena.isCompatible_iff] at hcomp
    obtain ⟨u, X, idx, hu0, htri⟩ := fixpointGame_play_tripartite f hplay h0
    have hinv : ∀ r, u r ∈ evalFixpoint f ∧ X r = ordWitnessTuple f (u r) := by
      intro r
      induction r with
      | zero =>
        have hX0 : X 0 = ordWitnessTuple f (u 0) := by
          have hc := hcomp 0 (by rw [(htri 0).1]; rfl)
          rw [(htri 0).1, (htri 0).2.1, Arena.positionalToStrategy_apply] at hc
          exact FixpointGameNode.tuple.inj hc
        exact ⟨hu0.symm ▸ hu₀, hX0⟩
      | succ r ih =>
        have hur1 : u (r + 1) ∈ evalFixpoint f := by
          have hmem := (htri r).2.2.2.2
          rw [ih.2] at hmem
          exact ((ordSig_spec f ih.1).2 (idx r) (u (r + 1)) hmem).1
        have hXr1 : X (r + 1) = ordWitnessTuple f (u (r + 1)) := by
          have hc := hcomp (3 * (r + 1)) (by rw [(htri (r + 1)).1]; rfl)
          rw [(htri (r + 1)).1, (htri (r + 1)).2.1, Arena.positionalToStrategy_apply] at hc
          exact FixpointGameNode.tuple.inj hc
        exact ⟨hur1, hXr1⟩
    have htri' : ∀ r, π (3 * r) = .elem (u r) ∧ π (3 * r + 1) = .tuple (X r) ∧
        π (3 * r + 2) = .pair (u (r + 1)) (idx r) :=
      fun r ↦ ⟨(htri r).1, (htri r).2.1, (htri r).2.2.1⟩
    obtain ⟨p, hev, hinf, hmax⟩ := parity_of_ordSig_descent (sig := ordSig f) (u := u) (idx := idx)
      (fun r hodd ↦ by
        have hmem := (htri r).2.2.2.2
        rw [(hinv r).2] at hmem
        exact ((ordSig_spec f (hinv r).1).2 (idx r) (u (r + 1)) hmem).2.1 hodd)
      (fun r hev ↦ by
        have hmem := (htri r).2.2.2.2
        rw [(hinv r).2] at hmem
        exact ((ordSig_spec f (hinv r).1).2 (idx r) (u (r + 1)) hmem).2.2 hev)
    have hp1 : 1 ≤ p := by
      obtain ⟨r, _, hr⟩ := Filter.frequently_atTop.mp hinf 0
      omega
    rw [ParityGame.objective_iff]
    refine ⟨p, hev, (fixpointGame_frequently_prio_iff f htri' hp1).mpr hinf, ?_⟩
    intro q hq hfq
    exact hmax q hq ((fixpointGame_frequently_prio_iff f htri' (by omega)).mp hfq)

/-- Winning strategy for player `∀` in `fixpointGame f` from any `.elem u₀` with
`u₀ ∉ evalFixpoint f`. -/
private theorem fixpointGame_forall_winning_of_not_mem (f : (Fin k → Set U) →o Set U)
    {u₀ : U} (hu₀ : u₀ ∉ evalFixpoint f) :
    FixpointGameNode.elem u₀ ∈ (fixpointGame f).winningRegionForall := by
  classical
  let f' := shiftDualOp f
  have hmem_dual : ∀ u, u ∉ evalFixpoint f ↔ u ∈ evalFixpoint f' := by
    intro u
    change u ∈ (evalFixpoint f)ᶜ ↔ _
    rw [compl_evalFixpoint f]
  have hcounter : ∀ u ∈ evalFixpoint f', ∀ X : Fin k → Set U, u ∈ f X →
      ∃ p : U × Fin k, p.1 ∈ X p.2 ∧ p.1 ∈ ordWitnessTuple f' u p.2.succ := by
    intro u hu X huX
    have hnot : u ∉ f (fun j : Fin k ↦ (ordWitnessTuple f' u j.succ)ᶜ) :=
      (ordSig_spec f' hu).1
    by_contra hall
    push Not at hall
    have hsub : X ≤ fun j : Fin k ↦ (ordWitnessTuple f' u j.succ)ᶜ := by
      intro j w hw hw'
      exact hall (w, j) hw hw'
    exact hnot (f.monotone hsub huX)
  let τ : List (FixpointGameNode U k) → FixpointGameNode U k → FixpointGameNode U k :=
    fun hist node ↦
      match node with
      | .elem u => .elem u
      | .pair u _ => .elem u
      | .tuple X =>
        match hist.getLast? with
        | some (.elem u) =>
          if h : u ∈ evalFixpoint f' ∧ u ∈ f X then
            let p := Classical.choose (hcounter u h.1 X h.2)
            .pair p.1 p.2
          else node
        | _ => node
  rw [ParityGame.mem_winningRegionForall_iff, Arena.mem_winningRegion_iff]
  refine ⟨τ, ?_⟩
  rw [Arena.isWinningStrategy_iff, Arena.isValidFrom_iff]
  refine ⟨?_, ?_⟩
  · intro hist node hpref hown
    have hinv : ∀ h n, (fixpointGame f).arena.CompatiblePrefix .forall τ (.elem u₀) h n →
        match n with
        | .elem u => u ∈ evalFixpoint f'
        | .tuple X => ∃ u ∈ evalFixpoint f', h.getLast? = some (.elem u) ∧ u ∈ f X
        | .pair u _ => u ∈ evalFixpoint f' := by
      intro h n hp
      induction hp with
      | start => exact (hmem_dual u₀).mp hu₀
      | @step h' a b _ he hc ih =>
        cases a with
        | elem u =>
          cases b with
          | tuple X => exact ⟨u, ih, by simp, he⟩
          | elem _ => exact False.elim he
          | pair _ _ => exact False.elim he
        | tuple X =>
          obtain ⟨u, hu, hlast, huX⟩ := ih
          have hbe : b = τ h' (.tuple X) := hc rfl
          have hτeq : τ h' (.tuple X) =
              .pair (Classical.choose (hcounter u hu X huX)).1
                (Classical.choose (hcounter u hu X huX)).2 := by
            simp only [τ, hlast, hu, huX, and_self, ↓reduceDIte]
          rw [hτeq] at hbe
          subst hbe
          have hspec := Classical.choose_spec (hcounter u hu X huX)
          exact ((ordSig_spec f' hu).2 _ _ hspec.2).1
        | pair u i =>
          have hbe : b = .elem u := hc rfl
          subst hbe
          exact ih
    have hn := hinv hist node hpref
    cases node with
    | elem _ => simp [fixpointGame] at hown
    | pair u i => exact rfl
    | tuple X =>
      obtain ⟨u, hu, hlast, huX⟩ := hn
      simp only [τ, hlast, hu, huX, and_self, ↓reduceDIte]
      exact (Classical.choose_spec (hcounter u hu X huX)).1
  · intro π hplay h0 hcomp
    rw [Arena.isCompatible_iff] at hcomp
    obtain ⟨u, X, idx, hu0, htri⟩ := fixpointGame_play_tripartite f hplay h0
    have hinv : ∀ r, u r ∈ evalFixpoint f' ∧
        u (r + 1) ∈ ordWitnessTuple f' (u r) (idx r).succ := by
      intro r
      induction r with
      | zero =>
        have hu0' : u 0 ∈ evalFixpoint f' := hu0.symm ▸ (hmem_dual u₀).mp hu₀
        have hc := hcomp 1 (by rw [(htri 0).2.1]; rfl)
        rw [(htri 0).2.1, (htri 0).2.2.1] at hc
        have htake1 : (π.take 1).getLast? = some (.elem (u 0)) := by
          rw [omegaSequence_take_succ]
          simp [(htri 0).1]
        set p := Classical.choose (hcounter (u 0) hu0' (X 0) (htri 0).2.2.2.1)
        have hspec : p.1 ∈ X 0 p.2 ∧ p.1 ∈ ordWitnessTuple f' (u 0) p.2.succ :=
          Classical.choose_spec (hcounter (u 0) hu0' (X 0) (htri 0).2.2.2.1)
        have hτeq : τ (π.take 1) (.tuple (X 0)) = .pair p.1 p.2 := by
          simp only [τ, htake1, hu0', (htri 0).2.2.2.1, and_self, ↓reduceDIte, p]
        rw [hτeq] at hc
        have h1 : u 1 = p.1 := by injection hc
        have h2 : idx 0 = p.2 := by injection hc
        exact ⟨hu0', by rw [h1, h2]; exact hspec.2⟩
      | succ r ih =>
        have hur1 : u (r + 1) ∈ evalFixpoint f' :=
          ((ordSig_spec f' ih.1).2 (idx r).succ (u (r + 1)) ih.2).1
        have hc := hcomp (3 * (r + 1) + 1) (by rw [(htri (r + 1)).2.1]; rfl)
        rw [(htri (r + 1)).2.1, (htri (r + 1)).2.2.1] at hc
        have htake : (π.take (3 * (r + 1) + 1)).getLast? = some (.elem (u (r + 1))) := by
          rw [omegaSequence_take_succ]
          simp [(htri (r + 1)).1]
        set p := Classical.choose
          (hcounter (u (r + 1)) hur1 (X (r + 1)) (htri (r + 1)).2.2.2.1)
        have hspec : p.1 ∈ X (r + 1) p.2 ∧ p.1 ∈ ordWitnessTuple f' (u (r + 1)) p.2.succ :=
          Classical.choose_spec
            (hcounter (u (r + 1)) hur1 (X (r + 1)) (htri (r + 1)).2.2.2.1)
        have hτeq : τ (π.take (3 * (r + 1) + 1)) (.tuple (X (r + 1))) = .pair p.1 p.2 := by
          simp only [τ, htake, hur1, (htri (r + 1)).2.2.2.1, and_self, ↓reduceDIte, p]
        rw [hτeq] at hc
        have h1 : u (r + 2) = p.1 := by injection hc
        have h2 : idx (r + 1) = p.2 := by injection hc
        exact ⟨hur1, by rw [h1, h2]; exact hspec.2⟩
    have htri' : ∀ r, π (3 * r) = .elem (u r) ∧ π (3 * r + 1) = .tuple (X r) ∧
        π (3 * r + 2) = .pair (u (r + 1)) (idx r) :=
      fun r ↦ ⟨(htri r).1, (htri r).2.1, (htri r).2.2.1⟩
    obtain ⟨p', hev', hinf', hmax'⟩ := parity_of_ordSig_descent (sig := ordSig f') (u := u)
      (idx := fun r ↦ (idx r).succ)
      (fun r hodd ↦ ((ordSig_spec f' (hinv r).1).2 (idx r).succ (u (r + 1)) (hinv r).2).2.1 hodd)
      (fun r hev ↦ ((ordSig_spec f' (hinv r).1).2 (idx r).succ (u (r + 1)) (hinv r).2).2.2 hev)
    have hp'2 : 2 ≤ p' := by
      obtain ⟨r, _, hr⟩ := Filter.frequently_atTop.mp hinf' 0
      change (idx r).val + 1 + 1 = p' at hr
      omega
    intro hobj
    rw [ParityGame.objective_iff] at hobj
    obtain ⟨p, hevp, hinfp, hmaxp⟩ := hobj
    have hp1 : 1 ≤ p := by
      by_contra hp0
      have hpz : p = 0 := by omega
      subst hpz
      have hfq : ∃ᶠ t in atTop, (fixpointGame f).prio (π t) = p' - 1 := by
        rw [fixpointGame_frequently_prio_iff f htri' (by omega)]
        exact hinf'.mono fun r hr ↦ by change (idx r).val + 1 + 1 = p' at hr; omega
      exact hmaxp (p' - 1) (by omega) hfq
    have hinf_idx : ∃ᶠ r in atTop, (idx r).val + 1 = p :=
      (fixpointGame_frequently_prio_iff f htri' hp1).mp hinfp
    have hinf_succ : ∃ᶠ r in atTop, ((idx r).succ).val + 1 = p + 1 :=
      hinf_idx.mono fun r hr ↦ by change (idx r).val + 1 + 1 = p + 1; omega
    have hle1 : p + 1 ≤ p' := by
      by_contra hgt
      exact hmax' (p + 1) (by omega) hinf_succ
    have hle2 : p' ≤ p + 1 := by
      by_contra hgt
      have hfq : ∃ᶠ t in atTop, (fixpointGame f).prio (π t) = p' - 1 := by
        rw [fixpointGame_frequently_prio_iff f htri' (by omega)]
        exact hinf'.mono fun r hr ↦ by change (idx r).val + 1 + 1 = p' at hr; omega
      exact hmaxp (p' - 1) (by omega) hfq
    have heq : p' = p + 1 := by omega
    rw [heq] at hev'
    exact (Nat.not_even_iff_odd.mpr (hevp.add_one)) hev'

/-- **Lemma (`BaldanKMP19`, `main.tex:607-609`)**: The semantics of a nested fixpoint expression
`e = ν X_k. μ X_{k-1}. ... μ X_1. f(X_1, ..., X_k)` coincides with the winning region (restricted
to `U`) of the associated fixpoint game `G_e`: `u ∈ e ↔ elem u ∈ Win_{G_e}`. -/
theorem evalFixpoint_eq_winningRegion_fixpointGame (f : (Fin k → Set U) →o Set U) (u : U) :
    u ∈ evalFixpoint f ↔ FixpointGameNode.elem u ∈ (fixpointGame f).winningRegion := by
  constructor
  · intro hu
    obtain ⟨s, hs⟩ := fixpointGame_positional_winning_of_mem f
    rw [ParityGame.mem_winningRegion_iff, Arena.mem_winningRegion_iff]
    exact ⟨Arena.positionalToStrategy s, (Arena.isPositionalWinning_iff).mp (hs u hu)⟩
  · intro hwin
    by_contra hnot
    exact Set.disjoint_left.mp (fixpointGame f).disjoint_winningRegions hwin
      (fixpointGame_forall_winning_of_not_mem f hnot)

end NestedFixpoints

/-! ### Controllable Predecessor, `lem:parityfp`, and Positional Determinacy -/

section ParityFixpoint

variable {V : Type u}

/-- Controllable predecessor `Cpre(X)` for player `∃` in arena `A`, matching `main.tex:552-553`:
all `∃`-nodes with some move into `X`, together with all `∀`-nodes whose moves all land in `X`. -/
def cpre (A : Arena V) : Set V →o Set V where
  toFun X :=
    { v : V | (A.owner v = .exists ∧ ∃ w, A.edge v w ∧ w ∈ X) ∨
              (A.owner v = .forall ∧ ∀ w, A.edge v w → w ∈ X) }
  monotone' _ _ hXY _ hv := by
    rcases hv with ⟨ho, w, he, hw⟩ | ⟨ho, hall⟩
    · exact Or.inl ⟨ho, w, he, hXY hw⟩
    · exact Or.inr ⟨ho, fun w he ↦ hXY (hall w he)⟩

theorem mem_cpre_iff (A : Arena V) (X : Set V) (v : V) :
    v ∈ cpre A X ↔
      (A.owner v = .exists ∧ ∃ w, A.edge v w ∧ w ∈ X) ∨
      (A.owner v = .forall ∧ ∀ w, A.edge v w → w ∈ X) := Iff.rfl

/-- De Morgan duality of `cpre`: `cpre A.dual X = (cpre A Xᶜ)ᶜ`. -/
theorem cpre_dual_eq_compl (A : Arena V) (X : Set V) :
    cpre A.dual X = (cpre A Xᶜ)ᶜ := by
  ext v
  simp only [Set.mem_compl_iff, mem_cpre_iff, Arena.dual_owner, Arena.dual_edge]
  cases ho : A.owner v <;> simp

/-- The one-step monotone operator `⋁_{1 ≤ i ≤ k} Ω⁻¹(i) ∧ Cpre(X_i)` of a parity game `G` with
priorities in `{1, ..., k}`, matching `main.tex:560-561`. -/
def parityStep (G : ParityGame V) (k : ℕ) : (Fin k → Set V) →o Set V where
  toFun X := { v : V | ∃ i : Fin k, G.prio v = i.val + 1 ∧ v ∈ cpre G.arena (X i) }
  monotone' _ _ hXY _ := by
    rintro ⟨i, hp, hc⟩
    exact ⟨i, hp, (cpre G.arena).monotone (hXY i) hc⟩

theorem mem_parityStep_iff (G : ParityGame V) (k : ℕ) (X : Fin k → Set V) (v : V) :
    v ∈ parityStep G k X ↔ ∃ i : Fin k, G.prio v = i.val + 1 ∧ v ∈ cpre G.arena (X i) := Iff.rfl

/-- The Walukiewicz fixpoint expression `parity_G` for a parity game `G` with priorities in
`{1, ..., k}`, matching `main.tex:560-561`. -/
noncomputable def parityFixpoint (G : ParityGame V) (k : ℕ) : Set V :=
  evalFixpoint (parityStep G k)

/-- `parityStep G.dual (k + 1)` coincides with `shiftDualOp (parityStep G k)` when all priorities
of `G` lie in `{1, ..., k}`. -/
private theorem parityStep_dual_eq_shiftDualOp (G : ParityGame V) {k : ℕ}
    (hlo : ∀ v, 1 ≤ G.prio v) (hhi : ∀ v, G.prio v ≤ k) :
    parityStep G.dual (k + 1) = shiftDualOp (parityStep G k) := by
  ext X v
  simp only [mem_parityStep_iff, shiftDualOp_apply, Set.mem_compl_iff, ParityGame.dual_arena,
    ParityGame.dual_prio, cpre_dual_eq_compl]
  have hv1 : 1 ≤ G.prio v := hlo v
  have hvk : G.prio v ≤ k := hhi v
  let i₀ : Fin k := ⟨G.prio v - 1, by omega⟩
  have hi₀ : G.prio v = i₀.val + 1 := by
    dsimp only [i₀]
    omega
  constructor
  · rintro ⟨j, hjp, hjc⟩ ⟨i, hip, hic⟩
    have hij : i.succ = j := Fin.ext (by
      change i.val + 1 = j.val
      omega)
    subst hij
    exact hjc hic
  · intro hnot
    refine ⟨i₀.succ, by change G.prio v + 1 = i₀.val + 1 + 1; omega, ?_⟩
    intro hic
    exact hnot ⟨i₀, hi₀, hic⟩

/-- Uniform positional winning strategy for player `∃` on `parityFixpoint G k`. -/
theorem parityGame_positional_winning_of_mem_parityFixpoint (G : ParityGame V) {k : ℕ} :
    ∃ s : V → V, ∀ v ∈ parityFixpoint G k,
      G.arena.IsPositionalWinning .exists G.objective s v := by
  classical
  let f := parityStep G k
  let s : V → V := fun v ↦
    if h : v ∈ parityFixpoint G k ∧ G.arena.owner v = .exists then
      let hc := (ordSig_spec f h.1).1
      let i := Classical.choose hc
      have hi : G.prio v = i.val + 1 ∧ v ∈ cpre G.arena (ordWitnessTuple f v i) :=
        Classical.choose_spec hc
      have hex : ∃ w, G.arena.edge v w ∧ w ∈ ordWitnessTuple f v i := by
        rcases hi.2 with ⟨_, hex⟩ | ⟨hfa, _⟩
        · exact hex
        · exact absurd (h.2.symm.trans hfa) (by decide)
      Classical.choose hex
    else v
  have hstep : ∀ v ∈ parityFixpoint G k, ∀ w,
      G.arena.edge v w → (G.arena.owner v = .exists → w = s v) →
      ∃ i : Fin k, G.prio v = i.val + 1 ∧ w ∈ ordWitnessTuple f v i := by
    intro v hv w he hcomp
    obtain ⟨i, hp, hc⟩ := (ordSig_spec f hv).1
    refine ⟨i, hp, ?_⟩
    cases ho : G.arena.owner v with
    | «exists» =>
      have hw : w = s v := hcomp ho
      subst hw
      dsimp only [s]
      simp only [hv, ho, and_self, ↓reduceDIte]
      have huniq : Classical.choose (ordSig_spec f hv).1 = i := by
        have hspec := (Classical.choose_spec (ordSig_spec f hv).1).1
        exact Fin.ext (by omega)
      have hspec := Classical.choose_spec (show ∃ w', G.arena.edge v w' ∧
          w' ∈ ordWitnessTuple f v (Classical.choose (ordSig_spec f hv).1) by
        rcases (Classical.choose_spec (ordSig_spec f hv).1).2 with ⟨_, hex⟩ | ⟨hfa, _⟩
        · exact hex
        · exact absurd (ho.symm.trans hfa) (by decide))
      simpa only [huniq] using hspec.2
    | «forall» =>
      rcases hc with ⟨hex, _⟩ | ⟨_, hall⟩
      · exact absurd (ho.symm.trans hex) (by decide)
      · exact hall w he
  have hvalid_step : ∀ v ∈ parityFixpoint G k, G.arena.owner v = .exists →
      G.arena.edge v (s v) := by
    intro v hv ho
    dsimp only [s]
    simp only [hv, ho, and_self, ↓reduceDIte]
    have hspec := Classical.choose_spec (show ∃ w', G.arena.edge v w' ∧
        w' ∈ ordWitnessTuple f v (Classical.choose (ordSig_spec f hv).1) by
      rcases (Classical.choose_spec (ordSig_spec f hv).1).2 with ⟨_, hex⟩ | ⟨hfa, _⟩
      · exact hex
      · exact absurd (ho.symm.trans hfa) (by decide))
    exact hspec.1
  refine ⟨s, fun v₀ hv₀ ↦ ?_⟩
  rw [Arena.isPositionalWinning_iff, Arena.isWinningStrategy_iff, Arena.isValidFrom_iff]
  refine ⟨?_, ?_⟩
  · intro hist u hpref hown
    have hmem : ∀ h n, G.arena.CompatiblePrefix .exists (Arena.positionalToStrategy s) v₀ h n →
        n ∈ parityFixpoint G k := by
      intro h n hp
      induction hp with
      | start => exact hv₀
      | step _ he hc ih =>
        obtain ⟨i, _, hw⟩ := hstep _ ih _ he (fun ho ↦ by
          simpa only [Arena.positionalToStrategy_apply] using hc ho)
        exact ((ordSig_spec f ih).2 i _ hw).1
    rw [Arena.positionalToStrategy_apply]
    exact hvalid_step u (hmem hist u hpref) hown
  · intro π hplay h0 hcomp
    rw [Arena.isPlay_iff] at hplay
    rw [Arena.isCompatible_iff] at hcomp
    have hcomp' : ∀ t, G.arena.owner (π t) = .exists → π (t + 1) = s (π t) := fun t ho ↦ by
      simpa only [Arena.positionalToStrategy_apply] using hcomp t ho
    have hmem : ∀ t, π t ∈ parityFixpoint G k := by
      intro t
      induction t with
      | zero => exact h0.symm ▸ hv₀
      | succ t ih =>
        obtain ⟨i, _, hw⟩ := hstep (π t) ih (π (t + 1)) (hplay t) (hcomp' t)
        exact ((ordSig_spec f ih).2 i (π (t + 1)) hw).1
    have hidx_ex : ∀ t, ∃ i : Fin k,
        G.prio (π t) = i.val + 1 ∧ π (t + 1) ∈ ordWitnessTuple f (π t) i :=
      fun t ↦ hstep (π t) (hmem t) (π (t + 1)) (hplay t) (hcomp' t)
    choose idx hidx using hidx_ex
    obtain ⟨p, hev, hinf, hmax⟩ := parity_of_ordSig_descent (sig := ordSig f) (u := fun t ↦ π t)
      (idx := idx)
      (fun t hodd ↦ ((ordSig_spec f (hmem t)).2 (idx t) (π (t + 1)) (hidx t).2).2.1 hodd)
      (fun t hev ↦ ((ordSig_spec f (hmem t)).2 (idx t) (π (t + 1)) (hidx t).2).2.2 hev)
    rw [ParityGame.objective_iff]
    refine ⟨p, hev, hinf.mono fun t ht ↦ (hidx t).1.trans ht, ?_⟩
    intro q hq hfq
    exact hmax q hq (hfq.mono fun t ht ↦ (hidx t).1.symm.trans ht)

/-- **Lemma `lem:parityfp` (`main.tex:565-567`)**: For any parity game `G` with priorities in
`{1, ..., k}`, the winning region of player `∃` coincides with the Walukiewicz fixpoint
expression `parity_G`: `Win_G = parity_G`. -/
theorem winningRegion_eq_parityFixpoint (G : ParityGame V) {k : ℕ}
    (hlo : ∀ v, 1 ≤ G.prio v) (hhi : ∀ v, G.prio v ≤ k) :
    G.winningRegion = parityFixpoint G k := by
  apply Set.Subset.antisymm
  · intro v hv
    by_contra hnot
    have hdual : v ∈ parityFixpoint G.dual (k + 1) := by
      unfold parityFixpoint
      rw [parityStep_dual_eq_shiftDualOp G hlo hhi, ← compl_evalFixpoint]
      exact hnot
    obtain ⟨s, hs⟩ := parityGame_positional_winning_of_mem_parityFixpoint G.dual (k := k + 1)
    have hwin_dual : v ∈ G.dual.winningRegion := by
      rw [ParityGame.mem_winningRegion_iff, Arena.mem_winningRegion_iff]
      exact ⟨Arena.positionalToStrategy s, (Arena.isPositionalWinning_iff).mp (hs v hdual)⟩
    rw [G.winningRegion_dual hhi] at hwin_dual
    exact Set.disjoint_left.mp G.disjoint_winningRegions hv hwin_dual
  · intro v hv
    obtain ⟨s, hs⟩ := parityGame_positional_winning_of_mem_parityFixpoint G (k := k)
    rw [ParityGame.mem_winningRegion_iff, Arena.mem_winningRegion_iff]
    exact ⟨Arena.positionalToStrategy s, (Arena.isPositionalWinning_iff).mp (hs v hv)⟩

/-- Uniform positional winning strategies for player `∃` on any bounded parity game
(cited at `main.tex:508`, `[DziembowskiJW97]`, proved here unconditionally under standard Lean
axioms). -/
theorem exists_uniform_positional_winningStrategy (G : ParityGame V) {k : ℕ}
    (hbdd : ∀ v, G.prio v ≤ k) :
    ∃ s : V → V, ∀ v ∈ G.winningRegion,
      G.arena.IsPositionalWinning .exists G.objective s v := by
  let G' := G.shiftPrio 2
  have hlo : ∀ v, 1 ≤ G'.prio v := fun v ↦ by simp [G']
  have hhi : ∀ v, G'.prio v ≤ k + 2 := fun v ↦ by
    simp only [G', ParityGame.shiftPrio_prio]
    have := hbdd v
    omega
  obtain ⟨s, hs⟩ := parityGame_positional_winning_of_mem_parityFixpoint G' (k := k + 2)
  refine ⟨s, fun v hv ↦ ?_⟩
  have hv' : v ∈ parityFixpoint G' (k + 2) := by
    rw [← winningRegion_eq_parityFixpoint G' hlo hhi]
    rwa [G.winningRegion_shiftPrio_even ⟨1, rfl⟩]
  have hobj : G'.objective = G.objective :=
    funext fun π ↦ propext (G.objective_shiftPrio_even ⟨1, rfl⟩ π)
  have hwin := hs v hv'
  simpa only [G', ParityGame.shiftPrio_arena, hobj] using hwin

/-- Determinacy (with uniform positional winning strategies for both players) of all bounded
parity games (`main.tex:499, 508`). -/
theorem parityGame_determined (G : ParityGame V) {k : ℕ} (hbdd : ∀ v, G.prio v ≤ k) :
    G.winningRegion ∪ G.winningRegionForall = Set.univ := by
  ext v
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  let G' := G.shiftPrio 2
  have hlo : ∀ w, 1 ≤ G'.prio w := fun w ↦ by simp [G']
  have hhi : ∀ w, G'.prio w ≤ k + 2 := fun w ↦ by
    simp only [G', ParityGame.shiftPrio_prio]
    have := hbdd w
    omega
  by_cases hv : v ∈ parityFixpoint G' (k + 2)
  · left
    rw [← G.winningRegion_shiftPrio_even ⟨1, rfl⟩, winningRegion_eq_parityFixpoint G' hlo hhi]
    exact hv
  · right
    have hdual : v ∈ parityFixpoint G'.dual (k + 3) := by
      unfold parityFixpoint
      rw [parityStep_dual_eq_shiftDualOp G' hlo hhi, ← compl_evalFixpoint]
      exact hv
    obtain ⟨s, hs⟩ := parityGame_positional_winning_of_mem_parityFixpoint G'.dual (k := k + 3)
    have hw : v ∈ G'.dual.winningRegion := by
      rw [ParityGame.mem_winningRegion_iff, Arena.mem_winningRegion_iff]
      exact ⟨Arena.positionalToStrategy s, (Arena.isPositionalWinning_iff).mp (hs v hdual)⟩
    rw [G'.winningRegion_dual hhi, G.winningRegionForall_shiftPrio_even ⟨1, rfl⟩] at hw
    exact hw

end ParityFixpoint

end Papers.arxiv_2404_13687
