module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aard Vark, Yan X Zhang, "Folding Custom
   Gates with Verifier Input", arXiv:2401.11364, https://arxiv.org/abs/2401.11364. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# State-Restoration Bad-Challenge Soundness (`[gt, Theorem 1]`)

This module formalizes the Ghoshal–Tessaro state-restoration bad-challenge framework cited in
Appendix A (`\label{app:soundness}`, `main.tex:647-661`) of Aard Vark and Yan X Zhang,
*Folding Custom Gates with Verifier Input* (`arXiv:2401.11364`), together with formal probabilistic
counterexamples illustrating why `q`-query state-restoration rewinding requires `q * ε` and
multi-instance extraction failure union-bounds to `N * p_fail` (`main.tex:695`).

## Main definitions

* `Papers.arxiv_2401_11364.srHandler`, `Papers.arxiv_2401_11364.srStep`: state-restoration
  challenge oracle returning uniform challenges and logging every `(query, challenge)` pair,
  with its flagged bad-challenge step kernel.
* `Papers.arxiv_2401_11364.NoBadOnLog`: predicate asserting every logged `(query, challenge)`
  pair avoids `badCh`.

## Main results

* `Papers.arxiv_2401_11364.gt_theorem1_sr_soundness`: direct proof under standard Lean axioms
  of `[gt, Theorem 1]` (`main.tex:647-661`), bounding winning probability by
  `q * ε + Pr[win ∧ NoBadOnLog]`.
* `Papers.arxiv_2401_11364.sr_rewinding_exceeds_paper_eps_bound_counterexample`: concrete
  `5`-query rewinding prover over `ZMod 5` exceeding `(2 * 1 + 1) * (1 / 5)` with probability
  `2101 / 3125`.
* `Papers.arxiv_2401_11364.multi_instance_pfail_exceeds_single_counterexample`: concrete
  `Fin 3 × Fin 3` uniform `PMF` counterexample showing joint failure `5 / 9 > 1 / 3`.
-/

public section

namespace Papers.arxiv_2401_11364

open Cslib Cslib.OracleComp Cslib.ProbOracleComp Cslib.Probability
open scoped ENNReal

section StateRestoration

variable {Query Out : Type} {Chal : Query → Type}
  [∀ q, Fintype (Chal q)] [∀ q, Nonempty (Chal q)]

/-- Unflagged state-restoration challenge oracle: on query `q`, draws a fresh uniform challenge
`c : Chal q` and prepends `⟨q, c⟩` to the oracle query log. -/
noncomputable def srHandler (q : Query) : StateT (List (Sigma Chal)) PMF (Chal q) :=
  fun log => (Cslib.Probability.PMF.uniformOfFintype (Chal q)).map fun c => (c, ⟨q, c⟩ :: log)

/-- Per-step kernel for `srHandler` augmented with the bad-challenge indicator
`decide (c ∈ badCh q)`. -/
noncomputable def srStep (badCh : (q : Query) → Finset (Chal q))
    [∀ q, DecidableEq (Chal q)] (q : Query) (log : List (Sigma Chal)) :
    PMF (Chal q × (List (Sigma Chal) × Bool)) :=
  (Cslib.Probability.PMF.uniformOfFintype (Chal q)).map fun c =>
    (c, (⟨q, c⟩ :: log, decide (c ∈ badCh q)))

/-- Every `(query, challenge)` entry recorded in `log` avoids `badCh`. -/
@[expose] def NoBadOnLog (badCh : (q : Query) → Finset (Chal q))
    (log : List (Sigma Chal)) : Prop :=
  ∀ e ∈ log, e.2 ∉ badCh e.1

/-- Projecting away the Boolean bad flag from `srStep` recovers `srHandler`. -/
private lemma srStep_map_fst (badCh : (q : Query) → Finset (Chal q))
    [∀ q, DecidableEq (Chal q)] (q : Query) (log : List (Sigma Chal)) :
    (srStep badCh q log).map (Prod.map id Prod.fst) = srHandler q log := by
  simp only [srStep, srHandler, PMF.map_comp]
  rfl

/-- Helper: once the flag of `withBadFlag (srStep badCh)` is `true`, every supported output keeps
flag `true`. -/
private lemma sr_flagged_true_absorb (badCh : (q : Query) → Finset (Chal q))
    [∀ q, DecidableEq (Chal q)] :
    ∀ (p : ProbOracleComp Chal Out) (s : List (Sigma Chal))
      (x : Out × (List (Sigma Chal) × Bool)),
      x ∈ (ProbOracleComp.runWith (withBadFlag (srStep badCh)) p (s, true)).support →
      x.2.2 = true := by
  intro p
  induction p using PFunctor.FreeM.induction with
  | pure v =>
    intro s x hx
    rw [ProbOracleComp.runWith_eq_run_interpret] at hx
    simp only [OracleComp.interpret_pure, StateT.run_pure,
      Cslib.Probability.PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hx
    rw [hx]
  | lift_bind q' c' ih' =>
    intro s x hx
    rw [ProbOracleComp.runWith_eq_run_interpret] at hx
    change x ∈ ((OracleComp.interpret
      (sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
        (withBadFlag (srStep badCh)))
      (OracleComp.query q' >>= c')).run (s, true)).support at hx
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      Cslib.Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hx
    obtain ⟨⟨v, ⟨s', b'⟩⟩, hst', hc'⟩ := hx
    rw [← ProbOracleComp.runWith_eq_run_interpret] at hc'
    have hb' : b' = true := by
      cases q' with
      | inl m =>
        exact congrArg Prod.snd (Cslib.Probability.PMF.snd_eq_of_mem_support_lift hst')
      | inr q₂ =>
        exact isFlagMonotone_withBadFlag (srStep badCh) q₂ s (v, (s', b')) hst'
    subst hb'
    exact ih' v s' x hc'

/-- Reaching a state with `flag = false` under `withBadFlag (srStep badCh)` preserves
`NoBadOnLog`. -/
private lemma sr_flagged_false_imp_noBadOnLog
    (badCh : (q : Query) → Finset (Chal q)) [∀ q, DecidableEq (Chal q)] :
    ∀ (program : ProbOracleComp Chal Out) (log₀ : List (Sigma Chal)),
      NoBadOnLog badCh log₀ →
      ∀ (out : Out) (log : List (Sigma Chal)),
        (out, (log, false)) ∈
          (ProbOracleComp.runWith (withBadFlag (srStep badCh)) program (log₀, false)).support →
        NoBadOnLog badCh log := by
  intro program
  induction program using PFunctor.FreeM.induction with
  | pure a =>
    intro log₀ h₀ out log hmem
    rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
    simp only [OracleComp.interpret_pure, StateT.run_pure,
      Cslib.Probability.PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact hmem.2.1 ▸ h₀
  | lift_bind q cont ih =>
    intro log₀ h₀ out log hmem
    rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
    change (out, (log, false)) ∈
      ((OracleComp.interpret
        (sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) (withBadFlag (srStep badCh)))
        (OracleComp.query q >>= cont)).run (log₀, false)).support at hmem
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      Cslib.Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨a, ⟨log₁, b₁⟩⟩, hstep, hcont⟩ := hmem
    rw [← ProbOracleComp.runWith_eq_run_interpret] at hcont
    have hb₁ : b₁ = false := by
      cases b₁ with
      | false => rfl
      | true =>
        exact False.elim (Bool.false_ne_true
          (sr_flagged_true_absorb badCh (cont a) log₁ (out, (log, false)) hcont))
    subst hb₁
    cases q with
    | inl m =>
      have heq : (log₁, false) = (log₀, false) :=
        Cslib.Probability.PMF.snd_eq_of_mem_support_lift hstep
      have hlog : log₁ = log₀ := congrArg Prod.fst heq
      rw [hlog] at hcont
      exact ih a log₀ h₀ out log hcont
    | inr q₂ =>
      change (a, (log₁, false)) ∈ (withBadFlag (srStep badCh) q₂ (log₀, false)).support at hstep
      rw [withBadFlag_false] at hstep
      simp only [srStep, PMF.mem_support_map_iff] at hstep
      obtain ⟨c, _, hc⟩ := hstep
      rcases Prod.mk.inj hc with ⟨rfl, hst⟩
      rcases Prod.mk.inj hst with ⟨rfl, hdec⟩
      have hnotbad : c ∉ badCh q₂ := by
        simpa [decide_eq_false_iff_not] using hdec
      have h₁ : NoBadOnLog badCh (⟨q₂, c⟩ :: log₀) := by
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | htail
        · exact hnotbad
        · exact h₀ e htail
      exact ih c (⟨q₂, c⟩ :: log₀) h₁ out log hcont

/-- **Ghoshal–Tessaro Theorem 1 (`[gt, Theorem 1]`, `main.tex:647-661`)**:
for any `q`-query state-restoration prover `P` against uniform challenge oracle `srHandler` and
any bad-challenge family `badCh` with per-query density `|badCh q| / |Chal q| ≤ ε`, the
probability of any event `event` is at most `q * ε` plus the probability that `event` occurs with
every oracle query avoiding `badCh`. -/
theorem gt_theorem1_sr_soundness (badCh : (q : Query) → Finset (Chal q))
    {ε : ℝ≥0∞}
    (hbad : ∀ q, ((badCh q).card : ℝ≥0∞) * (Fintype.card (Chal q) : ℝ≥0∞)⁻¹ ≤ ε)
    (P : ProbOracleComp Chal Out) {q : ℕ} (hq : P.IsQueryBounded q)
    (event : Out × List (Sigma Chal) → Prop) :
    (ProbOracleComp.runWith srHandler P []).toOuterMeasure {x | event x} ≤
      (q : ℝ≥0∞) * ε +
      (ProbOracleComp.runWith srHandler P []).toOuterMeasure
        {x | event x ∧ NoBadOnLog badCh x.2} := by
  classical
  let μ : PMF (Out × (List (Sigma Chal) × Bool)) :=
    ProbOracleComp.runWith (withBadFlag (srStep badCh)) P ([], false)
  have hproj : μ.map (Prod.map id Prod.fst) = ProbOracleComp.runWith srHandler P [] :=
    runWith_withBadFlag_map_fst (srStep badCh) srHandler (srStep_map_fst badCh) P [] false
  have hbad_bound : μ.toOuterMeasure {y | y.2.2 = true} ≤ (q : ℝ≥0∞) * ε := by
    have hstep : ∀ (τ : Query) (st : List (Sigma Chal) × Bool), ¬ FlagBad st →
        (withBadFlag (srStep badCh) τ st).toOuterMeasure {y | FlagBad y.2} ≤
          (1 : ℕ) * ε := by
      rintro τ ⟨log, b⟩ hb
      have hbf : b = false := Bool.eq_false_iff.mpr hb
      subst hbf
      rw [withBadFlag_false, srStep, PMF.toOuterMeasure_map_apply]
      have hpre : (fun c : Chal τ => (c, (⟨τ, c⟩ :: log, decide (c ∈ badCh τ)))) ⁻¹'
          {y | FlagBad y.2} = (badCh τ : Set (Chal τ)) := by
        ext c
        simp [FlagBad]
      rw [hpre, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
      have hfilt : (Finset.univ.filter fun c : Chal τ => c ∈ (badCh τ : Set (Chal τ))) =
          badCh τ := by
        ext c; simp
      rw [hfilt, Nat.cast_one, one_mul]
      exact hbad τ
    have h := toOuterMeasure_bad_le
      (handler := withBadFlag (srStep badCh)) (bad := FlagBad) (s := ([], false))
      (fun _ => 1) (fun _ => ε) 0 hstep
      (fun _ _ _ _ _ _ => by simp) hq hq (by simp [FlagBad])
    simpa [μ] using h
  have hgood_bound :
      μ.toOuterMeasure {y | event (y.1, y.2.1) ∧ y.2.2 = false} ≤
        (ProbOracleComp.runWith srHandler P []).toOuterMeasure
          {x | event x ∧ NoBadOnLog badCh x.2} := by
    rw [← hproj, PMF.toOuterMeasure_map_apply]
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_le_tsum fun y => ?_
    by_cases hsupp : y ∈ μ.support
    · by_cases hy : y ∈ ({y : Out × (List (Sigma Chal) × Bool) |
          event (y.1, y.2.1) ∧ y.2.2 = false})
      · have hnb : NoBadOnLog badCh y.2.1 := by
          rcases y with ⟨out, ⟨log, b⟩⟩
          rcases hy with ⟨_, rfl⟩
          exact sr_flagged_false_imp_noBadOnLog badCh P [] (fun _ h => by simp at h) out log hsupp
        have hmem : y ∈ Prod.map id Prod.fst ⁻¹' {x | event x ∧ NoBadOnLog badCh x.2} :=
          ⟨hy.1, hnb⟩
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hy, mul_zero]
        exact zero_le
    · have hzero : μ y = 0 := by simpa [PMF.mem_support_iff] using hsupp
      simp [hzero]
  conv_lhs => rw [← hproj, PMF.toOuterMeasure_map_apply]
  have hsub : Prod.map id Prod.fst ⁻¹' {x | event x} ⊆
      {y : Out × (List (Sigma Chal) × Bool) | y.2.2 = true} ∪
      {y : Out × (List (Sigma Chal) × Bool) | event (y.1, y.2.1) ∧ y.2.2 = false} := by
    rintro ⟨out, ⟨log, b⟩⟩ hev
    cases b with
    | true => exact Or.inl rfl
    | false => exact Or.inr ⟨hev, rfl⟩
  have hunion :
      μ.toOuterMeasure (Prod.map id Prod.fst ⁻¹' {x | event x}) ≤
        μ.toOuterMeasure {y | y.2.2 = true} +
        μ.toOuterMeasure {y | event (y.1, y.2.1) ∧ y.2.2 = false} :=
    (MeasureTheory.measure_mono (μ := μ.toOuterMeasure) hsub).trans
      (MeasureTheory.measure_union_le _ _)
  exact hunion.trans (add_le_add hbad_bound hgood_bound)

end StateRestoration

/-! ### Source-Note Probabilistic Counterexamples (`main.tex:695`) -/

/-- A `k`-attempt rewinding prover querying a fixed `ZMod 5` challenge oracle until it hits `0`. -/
private def retryHitZeroProg : ℕ → ProbOracleComp (fun _ : Unit => ZMod 5) Bool
  | 0 => pure false
  | k + 1 => do
    let r ← ProbOracleComp.query (spec := fun _ : Unit => ZMod 5) ()
    if r = 0 then pure true else retryHitZeroProg k

private lemma isQueryBounded_retryHitZeroProg (k : ℕ) :
    (retryHitZeroProg k).IsQueryBounded k := by
  induction k with
  | zero => exact IsCostBounded.pure false 0
  | succ k ih =>
    have hq : (ProbOracleComp.query (spec := fun _ : Unit => ZMod 5) ()).IsQueryBounded 1 :=
      ProbOracleComp.IsQueryBounded.query ()
    have hcont : ∀ r : ZMod 5,
        (if r = 0 then (pure true : ProbOracleComp (fun _ : Unit => ZMod 5) Bool)
          else retryHitZeroProg k).IsQueryBounded k := by
      intro r
      split_ifs
      · exact IsCostBounded.pure true k
      · exact ih
    have hb := IsCostBounded.bind hq hcont
    simpa [retryHitZeroProg, add_comm] using hb

private lemma retryHitZeroProg_prob (k : ℕ) (log : List (Sigma fun _ : Unit => ZMod 5)) :
    (ProbOracleComp.runWith (srHandler (Chal := fun _ : Unit => ZMod 5))
        (retryHitZeroProg k) log).toOuterMeasure {x | x.1 = true} =
      1 - ((4 : ℝ≥0∞) / 5) ^ k := by
  induction k generalizing log with
  | zero =>
    rw [retryHitZeroProg, ProbOracleComp.runWith_eq_run_interpret]
    simp [OracleComp.interpret_pure, StateT.run_pure, Cslib.Probability.PMF.monad_pure_eq_pure]
  | succ k ih =>
    let H := sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
      (srHandler (Chal := fun _ : Unit => ZMod 5))
    rw [retryHitZeroProg, ProbOracleComp.runWith_eq_run_interpret]
    change ((OracleComp.interpret H
        (ProbOracleComp.query (spec := fun _ : Unit => ZMod 5) () >>=
          fun r => if r = 0 then pure true else retryHitZeroProg k)).run log).toOuterMeasure
      {x | x.1 = true} = 1 - ((4 : ℝ≥0∞) / 5) ^ (k + 1)
    rw [OracleComp.interpret_bind, StateT.run_bind, Cslib.Probability.PMF.monad_bind_eq_bind]
    have hq : (OracleComp.interpret H
        (ProbOracleComp.query (spec := fun _ : Unit => ZMod 5) ())).run log =
        (Cslib.Probability.PMF.uniformOfFintype (ZMod 5)).map
          fun r => (r, ⟨(), r⟩ :: log) := by
      simp only [H, ProbOracleComp.query, OracleComp.interpret_query, sumHandler]
      rfl
    rw [hq, PMF.bind_map, PMF.toOuterMeasure_bind_apply]
    have hunif : ∀ r : ZMod 5,
        Cslib.Probability.PMF.uniformOfFintype (ZMod 5) r = (5 : ℝ≥0∞)⁻¹ := by
      intro r
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card]
      rfl
    rw [tsum_fintype]
    simp only [hunif]
    have hterm : ∀ r : ZMod 5,
        ((OracleComp.interpret H
          (if r = 0 then pure true else retryHitZeroProg k)).run (⟨(), r⟩ :: log)).toOuterMeasure
            {x | x.1 = true} =
          if r = 0 then 1 else 1 - ((4 : ℝ≥0∞) / 5) ^ k := by
      intro r
      by_cases hr : r = 0
      · simp only [hr, ↓reduceIte, OracleComp.interpret_pure, StateT.run_pure,
          Cslib.Probability.PMF.monad_pure_eq_pure]
        simp
      · simp only [hr, ↓reduceIte]
        rw [← ProbOracleComp.runWith_eq_run_interpret]
        exact ih (⟨(), r⟩ :: log)
    simp only [Function.comp_apply]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 5))]
    have hrest :
        ∑ x ∈ Finset.univ.erase (0 : ZMod 5),
          (5 : ℝ≥0∞)⁻¹ * (if x = 0 then 1 else 1 - ((4 : ℝ≥0∞) / 5) ^ k) =
          4 * ((5 : ℝ≥0∞)⁻¹ * (1 - ((4 : ℝ≥0∞) / 5) ^ k)) := by
      have hcongr :
          ∑ x ∈ Finset.univ.erase (0 : ZMod 5),
            (5 : ℝ≥0∞)⁻¹ * (if x = 0 then 1 else 1 - ((4 : ℝ≥0∞) / 5) ^ k) =
            ∑ _x ∈ Finset.univ.erase (0 : ZMod 5),
              (5 : ℝ≥0∞)⁻¹ * (1 - ((4 : ℝ≥0∞) / 5) ^ k) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [(Finset.mem_erase.mp hx).1]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      norm_num
    simp only [↓reduceIte, mul_one, hrest]
    have h45_ne_top : (4 / 5 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have hle : ((4 : ℝ≥0∞) / 5) ^ k ≤ 1 := by
      refine pow_le_one₀ zero_le ?_
      rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
      norm_num
    have hstep : 4 * ((5 : ℝ≥0∞)⁻¹ * (1 - ((4 : ℝ≥0∞) / 5) ^ k)) =
        (4 / 5 : ℝ≥0∞) * (1 - ((4 : ℝ≥0∞) / 5) ^ k) := by
      rw [← mul_assoc, div_eq_mul_inv]
    rw [hstep, ENNReal.mul_sub (fun _ _ => h45_ne_top), mul_one, ← pow_succ']
    have hsum1 : (5 : ℝ≥0∞)⁻¹ + (4 / 5 : ℝ≥0∞) = 1 := by
      rw [div_eq_mul_inv]
      have : (5 : ℝ≥0∞)⁻¹ + 4 * (5 : ℝ≥0∞)⁻¹ = 5 * (5 : ℝ≥0∞)⁻¹ := by ring
      rw [this, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    have hpow_le : ((4 : ℝ≥0∞) / 5) ^ (k + 1) ≤ (4 / 5 : ℝ≥0∞) := by
      rw [pow_succ']
      exact mul_le_of_le_one_right zero_le hle
    refine ENNReal.eq_sub_of_add_eq (ENNReal.pow_ne_top h45_ne_top) ?_
    rw [add_assoc, tsub_add_cancel_of_le hpow_le, hsum1]

/-- **Counterexample to `(2N + 1) * ε` under rewinding (`main.tex:695`)**:
for `N = 1`, `ε = 1 / 5` (`|BadCh| = 1`, `|Ch| = 5`, `F = ZMod 5`), a `5`-query state-restoration
rewinding prover hits the bad challenge `0` with probability `1 - (4/5)^5 = 2101/3125 > 3/5 =
(2 * 1 + 1) * (1 / 5)`, showing that `q * ε` (from `[gt, Theorem 1]`) is required for `q`-query
rewinding provers with `q > 2N + 1`. -/
theorem sr_rewinding_exceeds_paper_eps_bound_counterexample :
    ∃ (P : ProbOracleComp (fun _ : Unit => ZMod 5) Bool),
      P.IsQueryBounded 5 ∧
      ((2 * 1 + 1 : ℕ) : ℝ≥0∞) * (1 / 5 : ℝ≥0∞) <
        (ProbOracleComp.runWith (srHandler (Chal := fun _ : Unit => ZMod 5)) P []).toOuterMeasure
          {x | x.1 = true} := by
  refine ⟨retryHitZeroProg 5, isQueryBounded_retryHitZeroProg 5, ?_⟩
  rw [retryHitZeroProg_prob]
  have hrat : ((3 : ℝ≥0∞) / 5) < 1 - ((4 : ℝ≥0∞) / 5) ^ 5 := by
    have hpow : ((4 : ℝ≥0∞) / 5) ^ 5 = (1024 : ℝ≥0∞) / 3125 := by
      rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
      norm_num
    have h1 : (1 - ((4 : ℝ≥0∞) / 5) ^ 5) = (2101 : ℝ≥0∞) / 3125 := by
      have hsub : (1 : ℝ≥0∞) = (3125 : ℝ≥0∞) / 3125 := by
        rw [ENNReal.div_self (by norm_num) (by norm_num)]
      have hnum : (3125 : ℝ≥0∞) - 1024 = 2101 := by
        rw [show (3125 : ℝ≥0∞) = (2101 : ℝ≥0∞) + 1024 by norm_num,
          ENNReal.add_sub_cancel_right (by norm_num)]
      rw [hpow, hsub, ← ENNReal.sub_div (fun _ _ => by norm_num), hnum]
    have h2 : (3 : ℝ≥0∞) / 5 = (1875 : ℝ≥0∞) / 3125 := by
      rw [show (1875 : ℝ≥0∞) / 3125 = ((3 : ℝ≥0∞) * 625) / ((5 : ℝ≥0∞) * 625) by norm_num,
        ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
    rw [h1, h2]
    exact ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num)
  simpa [div_eq_mul_inv] using hrat

/-- **Counterexample to single-instance `p_fail` for `N ≥ 2` (`main.tex:695`)**:
on two independent uniform draws `(x, y) ∈ Fin 3 × Fin 3` where each coordinate fails with
probability `p_fail = 1/3` (`x = 0` or `y = 0`), the joint failure event `x = 0 ∨ y = 0` has
probability `5/9 > 1/3` (while staying below the union bound `2 * (1/3) = 2/3`). -/
theorem multi_instance_pfail_exceeds_single_counterexample :
    let μ := Cslib.Probability.PMF.uniformOfFintype (Fin 3 × Fin 3)
    μ.toOuterMeasure {p | p.1 = 0} = (1 : ℝ≥0∞) / 3 ∧
    μ.toOuterMeasure {p | p.2 = 0} = (1 : ℝ≥0∞) / 3 ∧
    ((1 : ℝ≥0∞) / 3) < μ.toOuterMeasure {p | p.1 = 0 ∨ p.2 = 0} ∧
    μ.toOuterMeasure {p | p.1 = 0 ∨ p.2 = 0} ≤ 2 * ((1 : ℝ≥0∞) / 3) := by
  classical
  dsimp only
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  simp only [Set.mem_ofPred_eq]
  have h1 : (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 = 0).card = 3 := by decide
  have h2 : (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.2 = 0).card = 3 := by decide
  have h12 : (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 = 0 ∨ p.2 = 0).card = 5 := by decide
  have hc : Fintype.card (Fin 3 × Fin 3) = 9 := by decide
  rw [h1, h2, h12, hc]
  have h39 : (3 : ℝ≥0∞) * (9 : ℝ≥0∞)⁻¹ = (1 : ℝ≥0∞) / 3 := by
    rw [← div_eq_mul_inv, show (9 : ℝ≥0∞) = 3 * 3 by norm_num,
      show (3 : ℝ≥0∞) / (3 * 3) = (1 * 3) / (3 * 3) by norm_num,
      ENNReal.mul_div_mul_right _ _ (by norm_num) (by norm_num)]
  refine ⟨by simpa using h39, by simpa using h39, ?_, ?_⟩
  · rw [← h39, ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact ENNReal.div_lt_div_right (by norm_num) (by norm_num) (by norm_num)
  · rw [← h39, ← mul_assoc]
    exact mul_le_mul' (by norm_num) le_rfl

end Papers.arxiv_2401_11364
