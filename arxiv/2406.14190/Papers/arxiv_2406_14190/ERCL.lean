module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Buss, Jonathan Chung, Vijay Ganesh,
   Albert Oliveras, "Extended Resolution Clause Learning via Dual Implication Points",
   arXiv:2406.14190, https://arxiv.org/abs/2406.14190, DOI:
   https://doi.org/10.46298/lmcs-22(2:23)2026. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.CDCL.System
public import Papers.arxiv_2406_14190.ConflictGraph
import Mathlib.Tactic.Linarith

/-!
# Extending CDCL with Dual Implication Points (ERCL Invariants)

This module formalizes the mathematical properties of the DIP-based Extended Resolution Clause
Learning (ERCL) algorithm from Section 5.2 (`sec:DIP-CDCL`, `main.tex:994-1081`) of *Extended
Resolution Clause Learning via Dual Implication Points* (`arXiv:2406.14190`), directly on top of
the abstract CDCL transition system (`Cslib.Algorithms.Lean.CDCL.{Entry, Trail, BasicStep, State}`)
from `CslibFrontier.Algorithms.Lean.CDCL.System` and propositional resolution
(`Cslib.Logic.PL.CNF.Derives`) from `CslibFrontier.Logics.Propositional.Resolution`.

## Main definitions

* `Papers.arxiv_2406_14190.backtrackToLevel`: truncating a CDCL trail back to decision level `k`.
* `Papers.arxiv_2406_14190.IsAsserting`: predicate that clause `c` unit-propagates literal `l`
  under trail `M`.
* `Papers.arxiv_2406_14190.deleteExtVar`: removing all clauses mentioning an extended variable
  `z` (`main.tex:1067-1068`).

## Main results

* `Papers.arxiv_2406_14190.backjump_postDIP_step`: backtracking to level `ℓ_D` makes the
  post-DIP clause asserting and yields a valid `CDCL.BasicStep.backjump` setting `¬z`
  (`main.tex:1003-1004`).
* `Papers.arxiv_2406_14190.unitPropagate_preDIP_after_postDIP`: when `ℓ_C ≤ ℓ_D`, asserting `¬z`
  at level `ℓ_D` makes the pre-DIP clause asserting and yields a valid
  `CDCL.BasicStep.unitPropagate` setting `¬f` (`main.tex:1005-1007`).
* `Papers.arxiv_2406_14190.not_asserting_at_levelC_of_lt`: when `ℓ_C < ℓ_D`, backtracking to
  `ℓ_C` leaves neither the post-DIP nor the pre-DIP clause asserting (`main.tex:1009-1010`).
* `Papers.arxiv_2406_14190.both_asserting_at_max_level`: when `ℓ_D < ℓ_C`, backtracking to
  `max ℓ_C ℓ_D = ℓ_C` propagates both `¬z` and `¬f`, even though `¬z` was already asserting at
  level `ℓ_D` (`main.tex:1011-1018`).
* `Papers.arxiv_2406_14190.reused_extVar_not_true_at_prev_level` and
  `Papers.arxiv_2406_14190.reused_extVar_false_earlier_falsifies_def`: invariants when the
  extension variable `z ↔ l₁ ∧ l₂` was already introduced (`main.tex:1022-1026`).
* `Papers.arxiv_2406_14190.replace_pos_derives`, `Papers.arxiv_2406_14190.replace_pos_equiv`,
  `Papers.arxiv_2406_14190.replace_neg_derives`, `Papers.arxiv_2406_14190.replace_neg_equiv`:
  soundness and resolution derivability of replacing literals by extended variables
  (`main.tex:1033-1055`).
* `Papers.arxiv_2406_14190.deleteExtVar_equisatisfiable`: deleting an extended variable and all
  clauses containing it preserves equisatisfiability with the base formula (`main.tex:1059-1081`).
-/

public section

namespace Papers.arxiv_2406_14190

open Cslib.Logic.PL
open Cslib.Algorithms.Lean.CDCL

section BackjumpingAndAsserting

/-- Truncate a newest-first CDCL trail `M` back to decision level `k` by popping entries until
`Trail.level M ≤ k`. -/
@[expose, nolint defsWithUnderscore] def backtrackToLevel : Trail → ℕ → Trail
  | [], _ => []
  | e :: M, k => if Trail.level (e :: M) ≤ k then e :: M else backtrackToLevel M k

/-- The resulting trail after `backtrackToLevel M k` has decision level at most `k`. -/
theorem level_backtrackToLevel_le (M : Trail) (k : ℕ) :
    Trail.level (backtrackToLevel M k) ≤ k := by
  induction M with
  | nil => simp [backtrackToLevel, Trail.level]
  | cons e M ih =>
    unfold backtrackToLevel
    split_ifs with h
    · exact h
    · exact ih

/-- If `k ≤ Trail.level M`, then `backtrackToLevel M k` has decision level exactly `k`. -/
theorem level_backtrackToLevel_eq (M : Trail) (k : ℕ) (hk : k ≤ Trail.level M) :
    Trail.level (backtrackToLevel M k) = k := by
  induction M with
  | nil =>
    simp only [Trail.level, List.filter_nil, List.length_nil] at hk
    simp [backtrackToLevel, Trail.level, Nat.le_zero.mp hk]
  | cons e M ih =>
    unfold backtrackToLevel
    split_ifs with h
    · exact le_antisymm h hk
    · apply ih
      have hstep : Trail.level (e :: M) ≤ Trail.level M + 1 := by
        simp only [Trail.level, List.filter_cons]
        cases e.decision <;> simp
      omega

/-- `backtrackToLevel M k` is a suffix of `M`. -/
theorem exists_append_backtrackToLevel (M : Trail) (k : ℕ) :
    ∃ N : Trail, N ++ backtrackToLevel M k = M := by
  induction M with
  | nil => exact ⟨[], rfl⟩
  | cons e M ih =>
    unfold backtrackToLevel
    split_ifs with h
    · exact ⟨[], rfl⟩
    · obtain ⟨N, hN⟩ := ih
      exact ⟨e :: N, by simp [hN]⟩

/-- When `k < Trail.level M`, `M` splits as `N ++ ⟨d, true⟩ :: backtrackToLevel M k` for some
decision literal `d` (matching the decomposition required by `CDCL.BasicStep.backjump`). -/
theorem exists_backjump_split (M : Trail) (k : ℕ) (hk : k < Trail.level M) :
    ∃ (N : Trail) (d : Literal ℕ), N ++ ⟨d, true⟩ :: backtrackToLevel M k = M := by
  induction M with
  | nil => simp [Trail.level] at hk
  | cons e M ih =>
    have hnotle : ¬ Trail.level (e :: M) ≤ k := Nat.not_le_of_lt hk
    have hbt : backtrackToLevel (e :: M) k = backtrackToLevel M k := by
      simp only [backtrackToLevel, hnotle, ↓reduceIte]
    rw [hbt]
    by_cases hM : k < Trail.level M
    · obtain ⟨N, d, hN⟩ := ih hM
      exact ⟨e :: N, d, by simp [hN]⟩
    · have hdec : e.decision = true := by
        by_contra hf
        have hfalse : e.decision = false := Bool.eq_false_iff.mpr hf
        have hle : Trail.level (e :: M) = Trail.level M := by
          simp [Trail.level, hfalse]
        omega
      have hMle : Trail.level M ≤ k := Nat.le_of_not_lt hM
      have hbtM : backtrackToLevel M k = M := by
        cases M with
        | nil => rfl
        | cons e' M' =>
          simp only [backtrackToLevel, hMle, ↓reduceIte]
      rw [hbtM]
      refine ⟨[], e.lit, ?_⟩
      cases e with
      | mk lit dec =>
        simp only at hdec
        subst hdec
        rfl

/-- A clause `c` is **asserting** for literal `l` under trail `M` if `l ∈ c`, `l` is unassigned
in `M`, and every other literal of `c` is falsified by `M`. -/
@[expose, nolint defsWithUnderscore]
def IsAsserting (M : Trail) (c : Clause ℕ) (l : Literal ℕ) : Prop :=
  l ∈ c ∧ l.1 ∉ Trail.vars M ∧ ∀ l' ∈ c, l' ≠ l → l'.negate ∈ Trail.lits M

/-- **Backjumping to `ℓ_D` makes the post-DIP clause asserting** (`main.tex:1003-1004`):
given a conflict on `c_conf ∈ F` at trail `M`, an entailed post-DIP clause `¬z ∨ ¬D` whose
previous-level literals `D` all survive in `M_D := backtrackToLevel M ℓ_D`, and `z` unassigned in
`M_D` and occurring in `F`, the post-DIP clause is asserting for `¬z` at `M_D` and triggers a
valid `CDCL.BasicStep.backjump` transition setting `¬z` at decision level `ℓ_D`. -/
theorem backjump_postDIP_step {M : Trail} {F : CNF ℕ} {c_conf : Clause ℕ}
    {D : List (Literal ℕ)} {z ℓ_D : ℕ}
    (hc_conf : c_conf ∈ F) (hconf : Trail.Falsifies M c_conf)
    (hlevel : ℓ_D < Trail.level M)
    (hD : ∀ l ∈ D, l ∈ Trail.lits (backtrackToLevel M ℓ_D))
    (hz_undef : z ∉ Trail.vars (backtrackToLevel M ℓ_D))
    (hz_occ : z ∈ F.vars)
    (hpost_ent : ∀ σ, F.eval σ = true →
      Clause.eval σ ((z, false) :: D.map Std.Sat.Literal.negate) = true) :
    let postDIP : Clause ℕ := (z, false) :: D.map Std.Sat.Literal.negate
    let M_D := backtrackToLevel M ℓ_D
    IsAsserting M_D postDIP (z, false) ∧
    BasicStep (.run M F) (.run (⟨(z, false), false⟩ :: M_D) F) ∧
    Trail.level (⟨(z, false), false⟩ :: M_D) = ℓ_D := by
  intro postDIP M_D
  have hfalse : ∀ l' ∈ postDIP, l' ≠ (z, false) → l'.negate ∈ Trail.lits M_D := by
    intro l' hl' hne
    rcases List.mem_cons.mp hl' with rfl | hmem
    · exact absurd rfl hne
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmem
      simpa [negate_negate] using hD y hy
  have hassert : IsAsserting M_D postDIP (z, false) :=
    ⟨List.mem_cons_self, hz_undef, hfalse⟩
  obtain ⟨N, d, hsplit⟩ := exists_backjump_split M ℓ_D hlevel
  have hbj : BasicStep (.run M F) (.run (⟨(z, false), false⟩ :: M_D) F) := by
    rw [← hsplit]
    exact BasicStep.backjump hc_conf (hsplit.symm ▸ hconf) hpost_ent List.mem_cons_self
      hfalse hz_undef (Or.inl hz_occ)
  have hlev : Trail.level (⟨(z, false), false⟩ :: M_D) = ℓ_D := by
    simpa [Trail.level] using level_backtrackToLevel_eq M ℓ_D (Nat.le_of_lt hlevel)
  exact ⟨hassert, hbj, hlev⟩

/-- **Pre-DIP clause propagation when `ℓ_C ≤ ℓ_D`** (`main.tex:1005-1007`): after asserting `¬z`
at decision level `ℓ_D`, if all literals of `C` are already assigned in `M_D` and the 1UIP `f` is
unassigned in `M_D` with `f.1 ≠ z`, then the pre-DIP clause `¬f ∨ z ∨ ¬C` is asserting for `¬f`
and yields a valid `CDCL.BasicStep.unitPropagate` setting `¬f` at decision level `ℓ_D`. -/
theorem unitPropagate_preDIP_after_postDIP {M : Trail} {F : CNF ℕ}
    {C : List (Literal ℕ)} {f : Literal ℕ} {z ℓ_D : ℕ}
    (hlevel : ℓ_D ≤ Trail.level M)
    (hC : ∀ l ∈ C, l ∈ Trail.lits (backtrackToLevel M ℓ_D))
    (hf_undef : f.1 ∉ Trail.vars (backtrackToLevel M ℓ_D))
    (hfz : f.1 ≠ z)
    (hpre_mem : (f.negate :: (z, true) :: C.map Std.Sat.Literal.negate) ∈ F) :
    let preDIP : Clause ℕ := f.negate :: (z, true) :: C.map Std.Sat.Literal.negate
    let M' : Trail := ⟨(z, false), false⟩ :: backtrackToLevel M ℓ_D
    IsAsserting M' preDIP f.negate ∧
    BasicStep (.run M' F) (.run (⟨f.negate, false⟩ :: M') F) ∧
    Trail.level (⟨f.negate, false⟩ :: M') = ℓ_D := by
  intro preDIP M'
  have hf_undef' : f.negate.1 ∉ Trail.vars M' := by
    simp only [M', Trail.vars, List.map_cons, List.mem_cons, not_or, Entry.var]
    have hvar : f.negate.1 = f.1 := by cases f; rfl
    rw [hvar]
    exact ⟨hfz, hf_undef⟩
  have hfalse : ∀ l' ∈ preDIP, l' ≠ f.negate → l'.negate ∈ Trail.lits M' := by
    intro l' hl' hne
    rcases List.mem_cons.mp hl' with rfl | htail
    · exact absurd rfl hne
    · rcases List.mem_cons.mp htail with rfl | hCmem
      · exact List.mem_cons_self
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hCmem
        rw [negate_negate]
        exact List.mem_cons_of_mem _ (hC y hy)
  have hassert : IsAsserting M' preDIP f.negate :=
    ⟨List.mem_cons_self, hf_undef', hfalse⟩
  have hstep : BasicStep (.run M' F) (.run (⟨f.negate, false⟩ :: M') F) :=
    BasicStep.unitPropagate hpre_mem List.mem_cons_self hfalse hf_undef'
  have hlev : Trail.level (⟨f.negate, false⟩ :: M') = ℓ_D := by
    simpa [M', Trail.level] using level_backtrackToLevel_eq M ℓ_D hlevel
  exact ⟨hassert, hstep, hlev⟩

/-- **Backtracking to `ℓ_C` when `ℓ_C < ℓ_D` propagates neither `¬z` nor `¬f`**
(`main.tex:1009-1010`): if `d₀ ∈ D` is unassigned at `M_C := backtrackToLevel M ℓ_C` (because it
was set at level `ℓ_D > ℓ_C`), and `z` is unassigned at `M_C` (with `z ≠ d₀.1`), then neither
`postDIP` is asserting for `¬z` nor `preDIP` is asserting for `¬f` at `M_C`. -/
theorem not_asserting_at_levelC_of_lt {M_C : Trail} {C D : List (Literal ℕ)}
    {f d₀ : Literal ℕ} {z : ℕ}
    (hd₀ : d₀ ∈ D) (hd₀_undef : d₀.1 ∉ Trail.vars M_C)
    (hz_undef : z ∉ Trail.vars M_C) (hdz : d₀.1 ≠ z) (hfz : f.1 ≠ z) :
    let postDIP : Clause ℕ := (z, false) :: D.map Std.Sat.Literal.negate
    let preDIP : Clause ℕ := f.negate :: (z, true) :: C.map Std.Sat.Literal.negate
    ¬ IsAsserting M_C postDIP (z, false) ∧ ¬ IsAsserting M_C preDIP f.negate := by
  intro postDIP preDIP
  constructor
  · rintro ⟨-, -, hfalse⟩
    have hmem : d₀.negate ∈ postDIP :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem hd₀)
    have hne : d₀.negate ≠ (z, false) := fun h =>
      hdz (by simpa [Std.Sat.Literal.negate] using congrArg Prod.fst h)
    have hlit : d₀ ∈ Trail.lits M_C := by
      simpa [negate_negate] using hfalse d₀.negate hmem hne
    exact hd₀_undef (Trail.mem_vars_of_mem_lits hlit)
  · rintro ⟨-, -, hfalse⟩
    have hmem : (z, true) ∈ preDIP := List.mem_cons_of_mem _ List.mem_cons_self
    have hne : (z, true) ≠ f.negate := fun h =>
      hfz (by simpa [Std.Sat.Literal.negate] using (congrArg Prod.fst h).symm)
    have hlit : (z, false) ∈ Trail.lits M_C := hfalse (z, true) hmem hne
    exact hz_undef (Trail.mem_vars_of_mem_lits hlit)

/-- **Backtracking to `max ℓ_C ℓ_D = ℓ_C` when `ℓ_D < ℓ_C` propagates `¬z` late**
(`main.tex:1011-1018`): both `¬z` and `¬f` are propagated at level `ℓ_C`, whereas `postDIP` was
already asserting for `¬z` at the strictly lower decision level `ℓ_D < ℓ_C`. -/
theorem both_asserting_at_max_level {M : Trail} {C D : List (Literal ℕ)}
    {f : Literal ℕ} {z ℓ_C ℓ_D : ℕ}
    (hlt : ℓ_D < ℓ_C) (hC_le : ℓ_C ≤ Trail.level M)
    (hD_at_D : ∀ l ∈ D, l ∈ Trail.lits (backtrackToLevel M ℓ_D))
    (hC_at_C : ∀ l ∈ C, l ∈ Trail.lits (backtrackToLevel M ℓ_C))
    (hz_undef_C : z ∉ Trail.vars (backtrackToLevel M ℓ_C))
    (hf_undef_C : f.1 ∉ Trail.vars (backtrackToLevel M ℓ_C))
    (hfz : f.1 ≠ z) :
    let postDIP : Clause ℕ := (z, false) :: D.map Std.Sat.Literal.negate
    let preDIP : Clause ℕ := f.negate :: (z, true) :: C.map Std.Sat.Literal.negate
    let M_D := backtrackToLevel M ℓ_D
    let M_C := backtrackToLevel M ℓ_C
    IsAsserting M_C postDIP (z, false) ∧
    IsAsserting (⟨(z, false), false⟩ :: M_C) preDIP f.negate ∧
    IsAsserting M_D postDIP (z, false) ∧
    Trail.level M_C = ℓ_C ∧
    Trail.level M_D = ℓ_D := by
  intro postDIP preDIP M_D M_C
  -- Every entry of `M_D` belongs to `M_C` since `ℓ_D < ℓ_C`.
  have hsub : ∀ e ∈ M_D, e ∈ M_C := by
    have hbt_nested : ∀ (L : Trail),
        backtrackToLevel (backtrackToLevel L ℓ_C) ℓ_D = backtrackToLevel L ℓ_D := by
      intro L
      induction L with
      | nil => rfl
      | cons e L ih =>
        by_cases hC : Trail.level (e :: L) ≤ ℓ_C <;>
          by_cases hD : Trail.level (e :: L) ≤ ℓ_D
        · simp only [backtrackToLevel, hC, hD, ↓reduceIte]
        · simp only [backtrackToLevel, hC, hD, ↓reduceIte]
        · omega
        · simp only [backtrackToLevel, hC, hD, ↓reduceIte, ih]
    obtain ⟨N, hN⟩ := exists_append_backtrackToLevel M_C ℓ_D
    rw [hbt_nested M] at hN
    intro e he
    rw [← hN]
    exact List.mem_append_right N he
  have hD_at_C : ∀ l ∈ D, l ∈ Trail.lits M_C := fun l hl => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hD_at_D l hl)
    exact List.mem_map_of_mem (hsub e he)
  have hz_undef_D : z ∉ Trail.vars M_D := fun h => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact hz_undef_C (List.mem_map_of_mem (hsub e he))
  have hpost_C : IsAsserting M_C postDIP (z, false) := by
    refine ⟨List.mem_cons_self, hz_undef_C, fun l' hl' hne => ?_⟩
    rcases List.mem_cons.mp hl' with rfl | hmem
    · exact absurd rfl hne
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmem
      simpa [negate_negate] using hD_at_C y hy
  have hpost_D : IsAsserting M_D postDIP (z, false) := by
    refine ⟨List.mem_cons_self, hz_undef_D, fun l' hl' hne => ?_⟩
    rcases List.mem_cons.mp hl' with rfl | hmem
    · exact absurd rfl hne
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmem
      simpa [negate_negate] using hD_at_D y hy
  have hpre_C : IsAsserting (⟨(z, false), false⟩ :: M_C) preDIP f.negate := by
    refine ⟨List.mem_cons_self, ?_, fun l' hl' hne => ?_⟩
    · simp only [Trail.vars, List.map_cons, List.mem_cons, not_or, Entry.var]
      have hvar : f.negate.1 = f.1 := by cases f; rfl
      rw [hvar]
      exact ⟨hfz, hf_undef_C⟩
    · rcases List.mem_cons.mp hl' with rfl | htail
      · exact absurd rfl hne
      · rcases List.mem_cons.mp htail with rfl | hCmem
        · exact List.mem_cons_self
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hCmem
          rw [negate_negate]
          exact List.mem_cons_of_mem _ (hC_at_C y hy)
  exact ⟨hpost_C, hpre_C, hpost_D,
    level_backtrackToLevel_eq M ℓ_C hC_le,
    level_backtrackToLevel_eq M ℓ_D (le_of_lt (lt_of_lt_of_le hlt hC_le))⟩

/-- **Reused extension variable cannot be true at a previous decision level**
(`main.tex:1022-1024`): if `z ↔ l₁ ∧ l₂` is already in `F` and unit propagation has run to a
fixed point on a previous-level trail `M_prev` where `l₁` (or `l₂`) is still unassigned (because
`{l₁, l₂}` is a DIP at the current decision level), then `(z, true)` cannot appear in `M_prev`. -/
theorem reused_extVar_not_true_at_prev_level {M_prev : Trail} {F : CNF ℕ}
    {z : ℕ} {l₁ l₂ : Literal ℕ}
    (hext : extAndClauses z l₁ l₂ ⊆ F)
    (hup : ∀ c ∈ F, ∀ l ∈ c, (∀ l' ∈ c, l' ≠ l → l'.negate ∈ Trail.lits M_prev) →
      l.1 ∈ Trail.vars M_prev)
    (hl₁_undef : l₁.1 ∉ Trail.vars M_prev) :
    (z, true) ∉ Trail.lits M_prev := by
  intro hz_true
  have hc1 : [(z, false), l₁] ∈ F := hext (mem_extAndClauses_fst z l₁ l₂)
  have hprop := hup [(z, false), l₁] hc1 l₁ (by simp) fun l' hl' hne => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl
    · exact hz_true
    · exact absurd rfl hne
  exact hl₁_undef hprop

/-- **Reused extension variable false at a previous level yields an immediate conflict**
(`main.tex:1024-1026`): if `(z, false)` is in `M` and both DIP literals `l₁, l₂` are in `M`, then
the third definition clause `z ∨ ¬l₁ ∨ ¬l₂` is falsified by `M`. -/
theorem reused_extVar_false_earlier_falsifies_def {M : Trail} {z : ℕ} {l₁ l₂ : Literal ℕ}
    (hz_false : (z, false) ∈ Trail.lits M)
    (hl₁ : l₁ ∈ Trail.lits M) (hl₂ : l₂ ∈ Trail.lits M) :
    Trail.Falsifies M [l₁.negate, l₂.negate, (z, true)] := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · simpa [negate_negate] using hl₁
  · simpa [negate_negate] using hl₂
  · exact hz_false

end BackjumpingAndAsserting

section LiteralReplacementAndDeletion

variable {V : Type*}

/-- **Positive literal replacement via resolution** (`main.tex:1035-1039`): given `z ↔ l₁ ∨ l₂`
in `φ` and a derivable clause `l₁ ∨ l₂ ∨ C`, resolution derives a subclause of `z ∨ C`. -/
theorem replace_pos_derives [DecidableEq V] {φ : CNF V} {z : V} {l₁ l₂ : Literal V}
    {C : Clause V} (hext : extOrClauses z l₁ l₂ ⊆ φ)
    (hC : φ.Derives (l₁ :: l₂ :: C)) :
    ∃ c', φ.Derives c' ∧ ∀ l ∈ c', l ∈ (z, true) :: C := by
  have he1 : φ.Derives [l₁.negate, (z, true)] :=
    CNF.Derives.mem (hext (mem_extOrClauses_fst z l₁ l₂))
  have he2 : φ.Derives [l₂.negate, (z, true)] :=
    CNF.Derives.mem (hext (mem_extOrClauses_snd z l₁ l₂))
  refine ConflictGraph.derives_subclause_elim hC fun l hl => ?_
  rcases List.mem_cons.mp hl with hl1 | htail
  · refine Or.inr ⟨[l₁.negate, (z, true)], he1, fun x hx hne => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact absurd (congrArg Std.Sat.Literal.negate hl1.symm) hne
    · exact List.mem_cons_self
  · rcases List.mem_cons.mp htail with hl2 | hCmem
    · refine Or.inr ⟨[l₂.negate, (z, true)], he2, fun x hx hne => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact absurd (congrArg Std.Sat.Literal.negate hl2.symm) hne
      · exact List.mem_cons_self
    · exact Or.inl (List.mem_cons_of_mem _ hCmem)

/-- **Semantic equivalence of positive literal replacement** (`main.tex:1037-1039`): under any
assignment satisfying `z ↔ l₁ ∨ l₂`, `l₁ ∨ l₂ ∨ C` and `z ∨ C` have identical truth values. -/
theorem replace_pos_equiv {σ : V → Bool} {z : V} {l₁ l₂ : Literal V} {C : Clause V}
    (hσ : (extOrClauses z l₁ l₂).eval σ = true) :
    Clause.eval σ (l₁ :: l₂ :: C) = Clause.eval σ ((z, true) :: C) := by
  have hz := (eval_extOrClauses_eq_true_iff σ z l₁ l₂).mp hσ
  simp only [Clause.eval_cons, Literal.eval_mk, hz, beq_true, Bool.or_assoc]

/-- **Negative literal replacement via resolution** (`main.tex:1046-1050`): given `z ↔ l₁ ∨ l₂`
in `φ` and derivable clauses `¬l₁ ∨ C` and `¬l₂ ∨ C`, resolution derives a subclause of
`¬z ∨ C`. -/
theorem replace_neg_derives [DecidableEq V] {φ : CNF V} {z : V} {l₁ l₂ : Literal V}
    {C : Clause V} (hext : extOrClauses z l₁ l₂ ⊆ φ)
    (h1 : φ.Derives (l₁.negate :: C)) (h2 : φ.Derives (l₂.negate :: C)) :
    ∃ c', φ.Derives c' ∧ ∀ l ∈ c', l ∈ (z, false) :: C := by
  have he3 : φ.Derives [(z, false), l₁, l₂] :=
    CNF.Derives.mem (hext (mem_extOrClauses_third z l₁ l₂))
  refine ConflictGraph.derives_subclause_elim he3 fun l hl => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | hl1 | hl2
  · exact Or.inl List.mem_cons_self
  · refine Or.inr ⟨l₁.negate :: C, h1, fun x hx hne => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hC
    · exact absurd (congrArg Std.Sat.Literal.negate hl1.symm) hne
    · exact List.mem_cons_of_mem _ hC
  · refine Or.inr ⟨l₂.negate :: C, h2, fun x hx hne => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hC
    · exact absurd (congrArg Std.Sat.Literal.negate hl2.symm) hne
    · exact List.mem_cons_of_mem _ hC

/-- **Semantic equivalence of negative literal replacement** (`main.tex:1046-1050`): under any
assignment satisfying `z ↔ l₁ ∨ l₂`, `(¬l₁ ∨ C) ∧ (¬l₂ ∨ C)` is equivalent to `¬z ∨ C`. -/
theorem replace_neg_equiv {σ : V → Bool} {z : V} {l₁ l₂ : Literal V} {C : Clause V}
    (hσ : (extOrClauses z l₁ l₂).eval σ = true) :
    (Clause.eval σ (l₁.negate :: C) && Clause.eval σ (l₂.negate :: C)) =
      Clause.eval σ ((z, false) :: C) := by
  have hz := (eval_extOrClauses_eq_true_iff σ z l₁ l₂).mp hσ
  simp only [Clause.eval_cons, Literal.eval_negate, Literal.eval_mk, hz]
  cases l₁.eval σ <;> cases l₂.eval σ <;> cases Clause.eval σ C <;> decide

/-- Delete an extended variable `z` from a clause database `F` by removing all clauses containing
`z` (`main.tex:1067-1068`). -/
@[expose, nolint defsWithUnderscore]
def deleteExtVar [DecidableEq V] (F : CNF V) (z : V) : CNF V :=
  F.filter fun c => decide (∀ l ∈ c, l.1 ≠ z)

/-- **Soundness of deleting an extended variable** (`main.tex:1059-1081`): if `φ ⊆ F`, `z` does
not occur in the original formula `φ`, and `F` is equisatisfiable with `φ`, then deleting all
clauses mentioning `z` preserves equisatisfiability with `φ`. -/
theorem deleteExtVar_equisatisfiable [DecidableEq V] {φ F : CNF V} {z : V}
    (hφF : φ ⊆ F) (hz : z ∉ φ.vars) (heq : F.Satisfiable ↔ φ.Satisfiable) :
    (deleteExtVar F z).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun c hc => ?_⟩
    have hc_del : c ∈ deleteExtVar F z := by
      simp only [deleteExtVar, List.mem_filter, decide_eq_true_eq]
      refine ⟨hφF hc, fun l hl hlv => hz ?_⟩
      exact CNF.mem_vars.mpr ⟨c, hc, l.2, hlv ▸ hl⟩
    exact (CNF.eval_eq_true_iff σ (deleteExtVar F z)).mp hσ c hc_del
  · intro hsat
    obtain ⟨σ, hσ⟩ := heq.mpr hsat
    refine ⟨σ, (CNF.eval_eq_true_iff σ (deleteExtVar F z)).mpr fun c hc => ?_⟩
    exact (CNF.eval_eq_true_iff σ F).mp hσ c (List.mem_of_mem_filter hc)

end LiteralReplacementAndDeletion

end Papers.arxiv_2406_14190
