module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Optimal e-value testing
   for properly constrained hypotheses", arXiv:2412.21125, https://arxiv.org/abs/2412.21125.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2412_21125.Defs
import Mathlib.Data.EReal.BigOperators
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Zorn

/-!
# Sequential Testing Games and Majorising / Optimal E-Classes

This module formalizes Sections 2 and 3 together with the Appendix A proofs of
Lemma 3 (`lemma:countopt`) and Proposition 2 (`prop:nonex`) from Eugenio Clerico,
*Optimal e-value testing for properly constrained hypotheses* (`arXiv:2412.21125v2`),
under standard Lean axioms:

- Supremum `atomSup H x` (`sup_{P ∈ H} P({x})`) of point-mass probabilities across `H`,
  positivity/vanishing criteria, and the pointwise bound `E(x) ≤ 1 / atomSup H x`.
- Uniform high-probability control of cumulative logarithmic rewards in an
  `Ee`-restricted sequential testing game (`prop_game`, `prop:game`) via a stopped-wealth
  Ville supermartingale bound.
- Characterisation and uniqueness of optimal e-classes via maximal e-variables
  (`lemma_maxopt`, `lemma:maxopt`) and non-existence when `atomSup H x₀ = 0` (`cor_nonex`).
- Existence of the optimal e-class on finite (`lemma_finopt`) and countable
  (`lemma_countopt`) sample spaces when `atomSup H x > 0` for all `x ∈ X`.
- Explicit counterexample on `[0, 1] ⊆ ℝ¹` (`unitIntervalEuc`, `uniformUnitProb`,
  `nonexHyp`, `prop_nonex`) showing `atomSup H x > 0` on all of `X` does not suffice on
  uncountable domains.

## Main declarations

- `Papers.«arxiv-2412.21125».atomSup`, `Papers.«arxiv-2412.21125».eVar_le_one_div_atomSup`
- `Papers.«arxiv-2412.21125».prop_game`
- `Papers.«arxiv-2412.21125».lemma_maxopt_subset`,
  `Papers.«arxiv-2412.21125».lemma_maxopt_exists_iff`,
  `Papers.«arxiv-2412.21125».lemma_maxopt_unique`, `Papers.«arxiv-2412.21125».lemma_maxopt`
- `Papers.«arxiv-2412.21125».cor_nonex`
- `Papers.«arxiv-2412.21125».lemma_finopt`, `Papers.«arxiv-2412.21125».lemma_countopt`
- `Papers.«arxiv-2412.21125».unitIntervalEuc`, `Papers.«arxiv-2412.21125».uniformUnitProb`,
  `Papers.«arxiv-2412.21125».nonexHyp`, `Papers.«arxiv-2412.21125».prop_nonex`

## Source correspondence

- Section 2 (`sec:AHT`, `main.tex:176–179`): `prop_game` (`prop:game`).
- Section 3 (`sec:majopt`, `main.tex:198–211`): `isMajorisingEClass_eVars`,
  `IsOptimalEClass.eq_sInter`, `lemma_maxopt_subset`, `lemma_maxopt_exists_iff`,
  `lemma_maxopt_unique`, `lemma_maxopt` (`lemma:maxopt`), `cor_nonex` (`cor:nonex`).
- Section 3 & Appendix A (`sec:majopt`, `app:proofs`, `main.tex:234–257, 639–669`):
  `atomSup`, `eVar_le_one_div_atomSup`, `lemma_finopt` (`lemma:finopt`),
  `lemma_countopt` (`lemma:countopt`), `unitIntervalEuc`, `uniformUnitProb`, `nonexHyp`,
  `prop_nonex` (`prop:nonex`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_21125

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Atom supremum and pointwise upper bounds on e-variables -/

/-- The supremum `sup_{P ∈ H} P({x})` of the probability mass assigned to `{x}` across `P ∈ H`. -/
noncomputable def atomSup {n : ℕ}
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) ↦
    (P : Measure (EuclideanSpace ℝ (Fin n))).real {x}) '' H)

theorem atomSup_def {n : ℕ}
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (x : EuclideanSpace ℝ (Fin n)) :
    atomSup H x =
      sSup ((fun P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) ↦
        (P : Measure (EuclideanSpace ℝ (Fin n))).real {x}) '' H) := by rfl

private lemma bddAbove_atomMass_image {n : ℕ}
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (x : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) ↦
      (P : Measure (EuclideanSpace ℝ (Fin n))).real {x}) '' H) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨P, -, rfl⟩
  have hle := measureReal_mono (μ := (P : Measure (EuclideanSpace ℝ (Fin n)))) (subset_univ {x})
  rwa [probReal_univ] at hle

/-- For every `P ∈ H`, the real singleton mass `P({x})` is bounded above by `atomSup H x`. -/
theorem measureReal_singleton_le_atomSup {n : ℕ}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hPH : P ∈ H)
    (x : EuclideanSpace ℝ (Fin n)) :
    (P : Measure (EuclideanSpace ℝ (Fin n))).real {x} ≤ atomSup H x :=
  le_csSup (bddAbove_atomMass_image H x) ⟨P, hPH, rfl⟩

/-- The atom supremum `atomSup H x` is always non-negative. -/
theorem atomSup_nonneg {n : ℕ}
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n))))
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ atomSup H x := by
  apply Real.sSup_nonneg
  rintro _ ⟨_, -, rfl⟩
  exact measureReal_nonneg

/-- On a non-empty family `H` of probability measures, `atomSup H x ≤ 1`. -/
theorem atomSup_le_one {n : ℕ}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : H.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) :
    atomSup H x ≤ 1 := by
  refine csSup_le (hH.image _) ?_
  rintro _ ⟨P, -, rfl⟩
  have hle := measureReal_mono (μ := (P : Measure (EuclideanSpace ℝ (Fin n)))) (subset_univ {x})
  rwa [probReal_univ] at hle

/-- On a non-empty family `H`, `atomSup H x = 0` iff every `P ∈ H` gives `{x}` zero mass. -/
theorem atomSup_eq_zero_iff {n : ℕ}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : H.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) :
    atomSup H x = 0 ↔
      ∀ P ∈ H, (P : Measure (EuclideanSpace ℝ (Fin n))) {x} = 0 := by
  refine ⟨fun h0 P hPH ↦ ?_, fun hall ↦ le_antisymm (csSup_le (hH.image _) ?_) (atomSup_nonneg H x)⟩
  · have hle : (P : Measure (EuclideanSpace ℝ (Fin n))).real {x} ≤ 0 :=
      h0 ▸ measureReal_singleton_le_atomSup hPH x
    exact (measureReal_eq_zero_iff).mp (le_antisymm hle measureReal_nonneg)
  · rintro _ ⟨P, hPH, rfl⟩
    dsimp only
    rw [(measureReal_eq_zero_iff).mpr (hall P hPH)]

/-- On a non-empty family `H`, `0 < atomSup H x` iff some `P ∈ H` gives `{x}` positive mass. -/
theorem atomSup_pos_iff {n : ℕ}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : H.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < atomSup H x ↔
      ∃ P ∈ H, 0 < (P : Measure (EuclideanSpace ℝ (Fin n))) {x} := by
  refine ⟨fun hpos ↦ ?_, ?_⟩
  · by_contra! hall
    exact hpos.ne' ((atomSup_eq_zero_iff hH x).mpr fun P hPH ↦ nonpos_iff_eq_zero.mp (hall P hPH))
  · rintro ⟨P, hPH, hPpos⟩
    have hreal_pos : 0 < (P : Measure (EuclideanSpace ℝ (Fin n))).real {x} :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm ((measureReal_ne_zero_iff).mpr hPpos.ne'))
    exact hreal_pos.trans_le (measureReal_singleton_le_atomSup hPH x)

/-- Every e-variable `E ∈ ℰ_H` on a closed domain `X` satisfies `E(x) ≤ 1 / atomSup H x`
at every point `x ∈ X` with `0 < atomSup H x`. -/
theorem eVar_le_one_div_atomSup {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsHypothesis X H)
    {E : X → ℝ} (hE : E ∈ eVars X H) (x : X)
    (hpos : 0 < atomSup H (x : EuclideanSpace ℝ (Fin n))) :
    E x ≤ 1 / atomSup H (x : EuclideanSpace ℝ (Fin n)) := by
  classical
  obtain ⟨hH_ne, -⟩ := isHypothesis_iff.mp hH
  obtain ⟨-, hE_nn, hE_exp⟩ := isEVariable_iff.mp (mem_eVars_iff.mp hE)
  rw [le_div_iff₀ hpos]
  by_cases hEx : E x = 0
  · simp [hEx]
  · have hEx_pos : 0 < E x := lt_of_le_of_ne (hE_nn x) (Ne.symm hEx)
    have hle : ∀ r ∈ ((fun P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) ↦
        (P : Measure (EuclideanSpace ℝ (Fin n))).real {(x : EuclideanSpace ℝ (Fin n))}) '' H),
        r ≤ 1 / E x := by
      rintro _ ⟨P, hPH, rfl⟩
      have hsing :
          ENNReal.ofReal (E x) *
              (P : Measure (EuclideanSpace ℝ (Fin n))) {(x : EuclideanSpace ℝ (Fin n))} ≤ 1 := by
        calc
          ENNReal.ofReal (E x) *
              (P : Measure (EuclideanSpace ℝ (Fin n))) {(x : EuclideanSpace ℝ (Fin n))}
            = ENNReal.ofReal (E x) * subMeasure X P {x} := by rw [subMeasure_singleton hX P x]
          _ = ∫⁻ y in (({x} : Finset X) : Set X), ENNReal.ofReal (E y) ∂(subMeasure X P) := by
                rw [lintegral_finset ({x} : Finset X)]; simp
          _ ≤ expectENN X P E := by
                rw [expectENN_apply]; exact setLIntegral_le_lintegral _ _
          _ ≤ 1 := hE_exp P hPH
      have hreal_prod :
          ENNReal.ofReal (E x * (P : Measure (EuclideanSpace ℝ (Fin n))).real
            {(x : EuclideanSpace ℝ (Fin n))}) ≤ ENNReal.ofReal 1 := by
        rw [ENNReal.ofReal_mul hEx_pos.le, ofReal_measureReal, ENNReal.ofReal_one]
        exact hsing
      exact (le_div_iff₀' hEx_pos).mpr ((ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hreal_prod)
    exact (le_div_iff₀' hEx_pos).mp (csSup_le (hH_ne.image _) hle)

/-! ### Sequential testing game and Ville's inequality (Section 2, Proposition 1) -/

private noncomputable def gameWealth {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Ee : Set (X → ℝ)} (strat : TestingStrategy X Ee) : ∀ k : ℕ, (Fin k → X) → ℝ≥0∞
  | 0, _ => 1
  | k + 1, obs =>
      gameWealth strat k (Fin.init obs) *
        ENNReal.ofReal (strat.choose k (Fin.init obs) (obs (Fin.last k)))

private noncomputable def stoppedWealth {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Ee : Set (X → ℝ)} (strat : TestingStrategy X Ee) (thr : ℝ≥0∞) :
    ∀ k : ℕ, (Fin k → X) → ℝ≥0∞
  | 0, _ => 1
  | k + 1, obs =>
      if thr ≤ stoppedWealth strat thr k (Fin.init obs) then
        stoppedWealth strat thr k (Fin.init obs)
      else
        stoppedWealth strat thr k (Fin.init obs) *
          ENNReal.ofReal (strat.choose k (Fin.init obs) (obs (Fin.last k)))

private lemma measurable_finInit {α : Type*} [MeasurableSpace α] (k : ℕ) :
    Measurable (Fin.init : (Fin (k + 1) → α) → (Fin k → α)) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castSucc j)

private lemma measurable_gameWealth {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Ee : Set (X → ℝ)} (strat : TestingStrategy X Ee) : ∀ k : ℕ, Measurable (gameWealth strat k)
  | 0 => measurable_const
  | k + 1 =>
      ((measurable_gameWealth strat k).comp (measurable_finInit k)).mul
        (ENNReal.measurable_ofReal.comp (strat.measurable_eval k))

private lemma measurable_stoppedWealth {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Ee : Set (X → ℝ)} (strat : TestingStrategy X Ee) (thr : ℝ≥0∞) :
    ∀ k : ℕ, Measurable (stoppedWealth strat thr k)
  | 0 => measurable_const
  | k + 1 => by
      have hprev := (measurable_stoppedWealth strat thr k).comp (measurable_finInit k)
      exact Measurable.ite (measurableSet_Ici.preimage hprev) hprev
        (hprev.mul (ENNReal.measurable_ofReal.comp (strat.measurable_eval k)))

private lemma lintegral_stoppedWealth_le_one {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsHypothesis X H)
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hPH : P ∈ H)
    {Ee : Set (X → ℝ)} (hEe : IsEClass X H Ee)
    (strat : TestingStrategy X Ee) (thr : ℝ≥0∞) :
    ∀ N : ℕ,
      ∫⁻ obs, stoppedWealth strat thr N obs ∂(Measure.pi fun _ : Fin N ↦ subMeasure X P) ≤ 1
  | 0 => by
      have : IsProbabilityMeasure (subMeasure X P) :=
        isProbabilityMeasure_subMeasure hX ((isHypothesis_iff.mp hH).2 hPH)
      simp [stoppedWealth]
  | k + 1 => by
      let μ : Measure X := subMeasure X P
      have hprob : IsProbabilityMeasure μ :=
        isProbabilityMeasure_subMeasure hX ((isHypothesis_iff.mp hH).2 hPH)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ X) (Fin.last k)
      have hmp : MeasurePreserving e.symm
          (μ.prod (Measure.pi fun _ : Fin k ↦ μ)) (Measure.pi fun _ : Fin (k + 1) ↦ μ) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) (Fin.last k)).symm
      rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding,
        lintegral_prod_symm' (fun a ↦ stoppedWealth strat thr (k + 1) (e.symm a))
          ((measurable_stoppedWealth strat thr (k + 1)).comp e.symm.measurable)]
      have hinner : ∀ hist : Fin k → X,
          (∫⁻ x : X, stoppedWealth strat thr (k + 1) (e.symm (x, hist)) ∂μ) ≤
            stoppedWealth strat thr k hist := by
        intro hist
        have hcongr : (fun x : X ↦ stoppedWealth strat thr (k + 1) (e.symm (x, hist))) =
            fun x : X ↦
              if thr ≤ stoppedWealth strat thr k hist then stoppedWealth strat thr k hist
              else stoppedWealth strat thr k hist * ENNReal.ofReal (strat.choose k hist x) := by
          ext x
          have hi : Fin.init (e.symm (x, hist)) = hist := by
            ext j; simp [e, MeasurableEquiv.piFinSuccAbove, Fin.init]
          have hl : e.symm (x, hist) (Fin.last k) = x := by
            simp [e, MeasurableEquiv.piFinSuccAbove]
          simp [stoppedWealth, hi, hl]
        rw [hcongr]
        split_ifs with hstop
        · simp
        · obtain ⟨hm_meas, -, hm_exp⟩ :=
            isEVariable_iff.mp (mem_eVars_iff.mp ((isEClass_iff.mp hEe) (strat.choose_mem k hist)))
          have hm_enn : Measurable fun x : X ↦ ENNReal.ofReal (strat.choose k hist x) := by
            fun_prop
          rw [lintegral_const_mul _ hm_enn, ← expectENN_apply]
          calc
            stoppedWealth strat thr k hist * expectENN X P (strat.choose k hist)
              ≤ stoppedWealth strat thr k hist * 1 := by gcongr; exact hm_exp P hPH
            _ = stoppedWealth strat thr k hist := mul_one _
      exact (lintegral_mono hinner).trans
        (lintegral_stoppedWealth_le_one hX hH hPH hEe strat thr k)

private def seqPrefix {α : Type*} (seq : ℕ → α) (k : ℕ) : Fin k → α := fun i ↦ seq (i.1 + 1)

private lemma finInit_seqPrefix {α : Type*} (seq : ℕ → α) (k : ℕ) :
    Fin.init (seqPrefix seq (k + 1)) = seqPrefix seq k := by ext; rfl

private lemma stoppedWealth_spec {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Ee : Set (X → ℝ)} (strat : TestingStrategy X Ee) (thr : ℝ≥0∞) (seq : ℕ → X) :
    ∀ N : ℕ,
      ((¬ thr ≤ stoppedWealth strat thr N (seqPrefix seq N)) →
        stoppedWealth strat thr N (seqPrefix seq N) = gameWealth strat N (seqPrefix seq N)) ∧
      ((∃ T : ℕ, 1 ≤ T ∧ T ≤ N ∧ thr ≤ gameWealth strat T (seqPrefix seq T)) →
        thr ≤ stoppedWealth strat thr N (seqPrefix seq N))
  | 0 => ⟨fun _ ↦ rfl, fun ⟨_, h1, h0, _⟩ ↦ by omega⟩
  | k + 1 => by
      obtain ⟨ih_eq, ih_ge⟩ := stoppedWealth_spec strat thr seq k
      have hinit := finInit_seqPrefix seq k
      have hlast : seqPrefix seq (k + 1) (Fin.last k) = seq (k + 1) := rfl
      by_cases hstop : thr ≤ stoppedWealth strat thr k (seqPrefix seq k)
      · have hval : stoppedWealth strat thr (k + 1) (seqPrefix seq (k + 1)) =
            stoppedWealth strat thr k (seqPrefix seq k) := by
          rw [stoppedWealth, hinit]; simp only [hstop, ↓reduceIte]
        exact ⟨fun hnot ↦ absurd (hval ▸ hstop) hnot, fun _ ↦ hval ▸ hstop⟩
      · have hval : stoppedWealth strat thr (k + 1) (seqPrefix seq (k + 1)) =
            gameWealth strat (k + 1) (seqPrefix seq (k + 1)) := by
          rw [stoppedWealth, gameWealth, hinit]
          simp only [hstop, ↓reduceIte]
          rw [ih_eq hstop, hlast]
        refine ⟨fun _ ↦ hval, fun ⟨T, h1T, hTk1, hTge⟩ ↦ ?_⟩
        by_cases hTk : T ≤ k
        · exact absurd (ih_ge ⟨T, h1T, hTk, hTge⟩) hstop
        · obtain rfl : T = k + 1 := by omega
          exact hval ▸ hTge

private lemma sum_eq_bot_iff_exists {ι : Type*} (s : Finset ι) (f : ι → EReal) :
    ∑ i ∈ s, f i = ⊥ ↔ ∃ i ∈ s, f i = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, EReal.add_eq_bot_iff, ih]
      simp only [Finset.mem_insert, exists_eq_or_imp]

private lemma gameWealth_eq_prod {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Ee : Set (X → ℝ)} (strat : TestingStrategy X Ee) (seq : ℕ → X) :
    ∀ T : ℕ, gameWealth strat T (seqPrefix seq T) =
      ∏ k ∈ Finset.range T, ENNReal.ofReal (strat.choose k (seqPrefix seq k) (seq (k + 1)))
  | 0 => by simp [gameWealth]
  | k + 1 => by
      rw [Finset.prod_range_succ, ← gameWealth_eq_prod strat seq k]
      simp [gameWealth, finInit_seqPrefix, seqPrefix]

private lemma cumulativeReward_le_log_iff_gameWealth_le {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Ee : Set (X → ℝ)} (hEe : IsEClass X H Ee)
    (strat : TestingStrategy X Ee) (seq : ℕ → X) {c : ℝ} (hc : 0 < c) (T : ℕ) :
    cumulativeReward strat seq T ≤ (Real.log c : EReal) ↔
      gameWealth strat T (seqPrefix seq T) ≤ ENNReal.ofReal c := by
  let r : ℕ → ℝ := fun k ↦ strat.choose k (seqPrefix seq k) (seq (k + 1))
  have hr_nn : ∀ k : ℕ, 0 ≤ r k := fun k ↦
    (isEVariable_iff.mp (mem_eVars_iff.mp ((isEClass_iff.mp hEe) (strat.choose_mem k _)))).2.1 _
  rw [cumulativeReward_def, gameWealth_eq_prod]
  change (∑ k ∈ Finset.range T, elog (r k) ≤ (Real.log c : EReal)) ↔
    (∏ k ∈ Finset.range T, ENNReal.ofReal (r k) ≤ ENNReal.ofReal c)
  by_cases hzero : ∃ k ∈ Finset.range T, r k = 0
  · obtain ⟨k₀, hk₀, hrk₀⟩ := hzero
    have hbot : ∑ k ∈ Finset.range T, elog (r k) = ⊥ :=
      (sum_eq_bot_iff_exists _ _).mpr ⟨k₀, hk₀, by simp [hrk₀]⟩
    have hprod : ∏ k ∈ Finset.range T, ENNReal.ofReal (r k) = 0 :=
      Finset.prod_eq_zero hk₀ (by simp [hrk₀])
    simp [hbot, hprod]
  · push Not at hzero
    have hr_pos : ∀ k ∈ Finset.range T, 0 < r k := fun k hk ↦
      lt_of_le_of_ne (hr_nn k) (Ne.symm (hzero k hk))
    have hsum : ∑ k ∈ Finset.range T, elog (r k) =
        (Real.log (∏ k ∈ Finset.range T, r k) : EReal) := by
      rw [Finset.sum_congr rfl fun k hk ↦ elog_of_pos (hr_pos k hk), ← EReal.coe_finsetSum,
        Real.log_prod fun k hk ↦ (hr_pos k hk).ne']
    rw [hsum, ← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hr_nn k, EReal.coe_le_coe_iff,
      Real.log_le_log_iff (Finset.prod_pos hr_pos) hc, ENNReal.ofReal_le_ofReal_iff hc.le]

/-- **Proposition 1** (`prop:game`): For a hypothesis `H` on a closed set `X ⊆ ℝⁿ`,
independent observations `(X_t)_{t ≥ 1}` with law `P ∈ H`, confidence parameter
`δ ∈ (0, 1)`, and any measurable strategy in an `Ee`-restricted testing game (`Ee ⊆ ℰ_H`),
the player's cumulative logarithmic reward stays at or below `log (1 / δ)` simultaneously
for all horizons `T ≥ 1` with probability at least `1 - δ`. -/
theorem prop_game {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsHypothesis X H)
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hPH : P ∈ H)
    (X_obs : ℕ → Ω → X)
    (hindep : ProbabilityTheory.iIndepFun (fun k : ℕ ↦ X_obs (k + 1)) ℙ)
    (hlaw : ∀ t : ℕ, 1 ≤ t → ProbabilityTheory.HasLaw (X_obs t) (subMeasure X P) ℙ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {Ee : Set (X → ℝ)} (hEe : IsEClass X H Ee)
    (strat : TestingStrategy X Ee) :
    1 - δ ≤ ℙ.real {ω | ∀ T : ℕ, 1 ≤ T →
      cumulativeReward strat (fun t ↦ X_obs t ω) T ≤ (Real.log (1 / δ) : EReal)} := by
  have hδ0 : 0 < δ := hδ.1
  have hinv_pos : 0 < 1 / δ := one_div_pos.mpr hδ0
  let thr : ℝ≥0∞ := ENNReal.ofReal (1 / δ)
  let μ : Measure X := subMeasure X P
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_subMeasure hX ((isHypothesis_iff.mp hH).2 hPH)
  let Y : ∀ N : ℕ, Ω → (Fin N → X) := fun N ω i ↦ X_obs (i.1 + 1) ω
  have hY_law : ∀ N : ℕ,
      ProbabilityTheory.HasLaw (Y N) (Measure.pi fun _ : Fin N ↦ μ) ℙ := fun N ↦
    (hindep.precomp Fin.val_injective).hasLaw_pi fun i ↦
      hlaw (i.1 + 1) (Nat.succ_le_succ (Nat.zero_le i.1))
  let good : Set Ω := {ω | ∀ T : ℕ, 1 ≤ T →
    cumulativeReward strat (fun t ↦ X_obs t ω) T ≤ (Real.log (1 / δ) : EReal)}
  have hgood_eq : good = ⋂ (T : ℕ) (_ : 1 ≤ T), {ω | gameWealth strat T (Y T ω) ≤ thr} := by
    ext ω
    simp only [good, mem_ofPred_eq, mem_iInter]
    exact forall_congr' fun T ↦ imp_congr_right fun _ ↦
      cumulativeReward_le_log_iff_gameWealth_le hEe strat (fun t ↦ X_obs t ω) hinv_pos T
  have hgood_null : NullMeasurableSet good ℙ := by
    rw [hgood_eq]
    refine NullMeasurableSet.iInter fun T ↦ NullMeasurableSet.iInter fun _ ↦ ?_
    exact ((measurable_gameWealth strat T).comp_aemeasurable
      (hY_law T).aemeasurable).nullMeasurableSet_preimage measurableSet_Iic
  let B : ℕ → Set Ω := fun N ↦ {ω | ∃ T : ℕ, 1 ≤ T ∧ T ≤ N ∧ ¬ gameWealth strat T (Y T ω) ≤ thr}
  have hB_mono : Monotone B := fun _ _ hNM _ ⟨T, h1, hTN, hnot⟩ ↦ ⟨T, h1, hTN.trans hNM, hnot⟩
  have hcompl_eq : goodᶜ = ⋃ N : ℕ, B N := by
    rw [hgood_eq]
    ext ω
    simp only [mem_compl_iff, mem_iInter, mem_ofPred_eq, mem_iUnion, B]
    push Not
    exact ⟨fun ⟨T, h1T, hlt⟩ ↦ ⟨T, T, h1T, le_rfl, hlt⟩,
      fun ⟨_, T, h1T, _, hlt⟩ ↦ ⟨T, h1T, hlt⟩⟩
  have hB_bound : ∀ N : ℕ, ℙ (B N) ≤ ENNReal.ofReal δ := by
    intro N
    have hsub : B N ⊆ {ω | thr ≤ stoppedWealth strat thr N (Y N ω)} := fun ω ⟨T, h1T, hTN, hnot⟩ ↦
      (stoppedWealth_spec strat thr (fun t ↦ X_obs t ω) N).2
        ⟨T, h1T, hTN, le_of_lt (lt_of_not_ge hnot)⟩
    have hae_sw : AEMeasurable (fun ω ↦ stoppedWealth strat thr N (Y N ω)) ℙ :=
      (measurable_stoppedWealth strat thr N).comp_aemeasurable (hY_law N).aemeasurable
    have hlint : ∫⁻ ω, stoppedWealth strat thr N (Y N ω) ∂ℙ ≤ 1 := by
      rw [(hY_law N).lintegral_comp (measurable_stoppedWealth strat thr N).aemeasurable]
      exact lintegral_stoppedWealth_le_one hX hH hPH hEe strat thr N
    have hmarkov : thr * ℙ (B N) ≤ 1 := by
      calc
        thr * ℙ (B N) ≤ thr * ℙ {ω | thr ≤ stoppedWealth strat thr N (Y N ω)} := by
          gcongr
        _ ≤ ∫⁻ ω, stoppedWealth strat thr N (Y N ω) ∂ℙ := mul_meas_ge_le_lintegral₀ hae_sw thr
        _ ≤ 1 := hlint
    have hmul_δ : ENNReal.ofReal δ * thr = 1 := by
      rw [← ENNReal.ofReal_mul hδ0.le, mul_one_div_cancel hδ0.ne', ENNReal.ofReal_one]
    calc
      ℙ (B N) = (ENNReal.ofReal δ * thr) * ℙ (B N) := by rw [hmul_δ, one_mul]
      _ = ENNReal.ofReal δ * (thr * ℙ (B N)) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal δ * 1 := by gcongr
      _ = ENNReal.ofReal δ := mul_one _
  have hbad_le : ℙ goodᶜ ≤ ENNReal.ofReal δ := by
    rw [hcompl_eq, hB_mono.measure_iUnion]
    exact iSup_le hB_bound
  have hbad_real : ℙ.real goodᶜ ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ0.le hbad_le
  change 1 - δ ≤ ℙ.real good
  rw [show good = (goodᶜ)ᶜ from (compl_compl good).symm,
    probReal_compl_eq_one_sub₀ hgood_null.compl]
  linarith

/-! ### Majorising, optimal, and maximal e-classes (Section 3, Lemma 1 & Corollary 1) -/

/-- The unrestricted class `ℰ_H` of all e-variables is always a majorising e-class. -/
theorem isMajorisingEClass_eVars {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :
    IsMajorisingEClass X H (eVars X H) :=
  isMajorisingEClass_iff.mpr ⟨Subset.rfl, fun E hE ↦ ⟨E, hE, le_rfl⟩⟩

/-- Any optimal e-class coincides with the intersection of all majorising e-classes. -/
theorem IsOptimalEClass.eq_sInter {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {Ee : Set (X → ℝ)}
    (hEe : IsOptimalEClass X H Ee) :
    Ee = ⋂₀ {Ee' | IsMajorisingEClass X H Ee'} := by
  obtain ⟨hmaj, hopt⟩ := isOptimalEClass_iff.mp hEe
  exact Subset.antisymm (subset_sInter fun _ hEe' ↦ hopt _ hEe') (sInter_subset_of_mem hmaj)

/-- **Lemma 1, Part 1** (`lemma:maxopt`): Every majorising e-class contains all maximal
e-variables. -/
theorem lemma_maxopt_subset {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {Ee : Set (X → ℝ)}
    (hEe : IsMajorisingEClass X H Ee) :
    maxEVars X H ⊆ Ee := by
  obtain ⟨hEe_sub, hEe_maj⟩ := isMajorisingEClass_iff.mp hEe
  intro E hE
  obtain ⟨hE_mem, hE_max⟩ := isMaximalEVar_iff.mp (mem_maxEVars_iff.mp hE)
  obtain ⟨E', hE'Ee, hle⟩ := hEe_maj E hE_mem
  by_cases heq : E = E'
  · exact heq ▸ hE'Ee
  · exact absurd ⟨E', hEe_sub hE'Ee, lt_of_le_of_ne hle heq⟩ hE_max

private lemma isOptimalEClass_subset_maxEVars {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {Ee : Set (X → ℝ)}
    (hEe : IsOptimalEClass X H Ee) :
    Ee ⊆ maxEVars X H := by
  obtain ⟨hmaj, hopt⟩ := isOptimalEClass_iff.mp hEe
  obtain ⟨hEe_sub, -⟩ := isMajorisingEClass_iff.mp hmaj
  intro E hEEe
  rw [mem_maxEVars_iff, isMaximalEVar_iff]
  refine ⟨hEe_sub hEEe, fun ⟨E₁, hE₁, hlt⟩ ↦ ?_⟩
  have hmaj' : IsMajorisingEClass X H (eVars X H \ {E}) := by
    rw [isMajorisingEClass_iff]
    refine ⟨sdiff_subset, fun F hF ↦ ?_⟩
    by_cases hFE : F = E
    · subst hFE; exact ⟨E₁, ⟨hE₁, hlt.ne'⟩, hlt.le⟩
    · exact ⟨F, ⟨hF, hFE⟩, le_rfl⟩
  exact (hopt _ hmaj' hEEe).2 rfl

/-- **Lemma 1, Part 2** (`lemma:maxopt`): An optimal e-class exists if and only if there is
a majorising e-class whose elements are all maximal e-variables. -/
theorem lemma_maxopt_exists_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} :
    (∃ Ee, IsOptimalEClass X H Ee) ↔
      ∃ Ee, IsMajorisingEClass X H Ee ∧ Ee ⊆ maxEVars X H :=
  ⟨fun ⟨Ee, hEe⟩ ↦ ⟨Ee, (isOptimalEClass_iff.mp hEe).1, isOptimalEClass_subset_maxEVars hEe⟩,
    fun ⟨Ee, hmaj, hsub⟩ ↦
      ⟨Ee, isOptimalEClass_iff.mpr ⟨hmaj, fun _ hEe' ↦ hsub.trans (lemma_maxopt_subset hEe')⟩⟩⟩

/-- **Lemma 1, Part 3** (`lemma:maxopt`): Any optimal e-class is unique and equals the set
`maxEVars X H` of all maximal e-variables. -/
theorem lemma_maxopt_unique {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {Ee : Set (X → ℝ)}
    (hEe : IsOptimalEClass X H Ee) :
    Ee = maxEVars X H :=
  Subset.antisymm (isOptimalEClass_subset_maxEVars hEe)
    (lemma_maxopt_subset (isOptimalEClass_iff.mp hEe).1)

/-- **Lemma 1** (`lemma:maxopt`): Every majorising e-class contains `maxEVars X H`; an
optimal e-class exists iff some majorising e-class consists solely of maximal e-variables;
and whenever an optimal e-class exists, it is uniquely `maxEVars X H`. -/
theorem lemma_maxopt {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} :
    (∀ Ee, IsMajorisingEClass X H Ee → maxEVars X H ⊆ Ee) ∧
    ((∃ Ee, IsOptimalEClass X H Ee) ↔
      ∃ Ee, IsMajorisingEClass X H Ee ∧ Ee ⊆ maxEVars X H) ∧
    (∀ Ee, IsOptimalEClass X H Ee → Ee = maxEVars X H) :=
  ⟨fun _ ↦ lemma_maxopt_subset, lemma_maxopt_exists_iff, fun _ ↦ lemma_maxopt_unique⟩

/-- **Corollary 1** (`cor:nonex`): If some point `x₀ ∈ X` satisfies `atomSup H x₀ = 0`,
then `H` admits no optimal e-class on `X`. -/
theorem cor_nonex {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsHypothesis X H)
    {x₀ : X} (hx₀ : atomSup H (x₀ : EuclideanSpace ℝ (Fin n)) = 0) :
    ¬ ∃ Ee, IsOptimalEClass X H Ee := by
  obtain ⟨hH_ne, hH_sub⟩ := isHypothesis_iff.mp hH
  have hall := (atomSup_eq_zero_iff hH_ne (x₀ : EuclideanSpace ℝ (Fin n))).mp hx₀
  have hno_max : maxEVars X H = ∅ := by
    ext E
    simp only [mem_maxEVars_iff, isMaximalEVar_iff, mem_empty_iff_false, iff_false, not_and,
      not_not]
    intro hE
    obtain ⟨hE_meas, hE_nn, hE_exp⟩ := isEVariable_iff.mp (mem_eVars_iff.mp hE)
    let E' : X → ℝ := fun x ↦ E x + ({x₀} : Set X).indicator (fun _ ↦ (1 : ℝ)) x
    have hE'_meas : Measurable E' :=
      hE_meas.add (measurable_const.indicator (measurableSet_singleton x₀))
    have hE'_nn : ∀ x : X, 0 ≤ E' x := fun x ↦
      add_nonneg (hE_nn x) (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    have hE'_exp : ∀ P ∈ H, expectENN X P E' ≤ 1 := by
      intro P hPH
      have hnull : subMeasure X P {x₀} = 0 := by
        rw [subMeasure_singleton hX P x₀]; exact hall P hPH
      have hae : (fun x : X ↦ ENNReal.ofReal (E' x)) =ᵐ[subMeasure X P]
          fun x : X ↦ ENNReal.ofReal (E x) := by
        rw [EventuallyEq, ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) hnull
        by_contra hx_ne
        apply hx
        dsimp [E']
        rw [indicator_of_notMem hx_ne, add_zero]
      rw [expectENN_apply, lintegral_congr_ae hae, ← expectENN_apply]
      exact hE_exp P hPH
    have hle : E ≤ E' := fun x ↦
      le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    have hlt_pt : E x₀ < E' x₀ := by simp [E']
    exact ⟨E', mem_eVars_iff.mpr (isEVariable_iff.mpr ⟨hE'_meas, hE'_nn, hE'_exp⟩),
      lt_of_le_of_ne hle fun h ↦ hlt_pt.ne (congr_fun h x₀)⟩
  rintro ⟨Ee, hEe⟩
  have hEe_empty : Ee = ∅ := (lemma_maxopt_unique hEe).trans hno_max
  have hmaj := (isMajorisingEClass_iff.mp (isOptimalEClass_iff.mp hEe).1).2
  obtain ⟨_, hmem, -⟩ := hmaj (fun _ : X ↦ (1 : ℝ)) (const_one_mem_eVars hX hH_sub)
  rw [hEe_empty] at hmem
  exact hmem

/-! ### Existence of optimal e-classes on finite and countable sample spaces (Lemmas 2 & 3) -/

/-- **Lemma 2** (`lemma:finopt`): If `X ⊆ ℝⁿ` is finite and `atomSup H x > 0` for every
`x ∈ X`, then `H` admits an optimal e-class on `X`. -/
theorem lemma_finopt {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    [Finite X] {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    (hH : IsHypothesis X H)
    (hpos : ∀ x : X, 0 < atomSup H (x : EuclideanSpace ℝ (Fin n))) :
    ∃ Ee, IsOptimalEClass X H Ee := by
  cases nonempty_fintype X
  have hH_sub := (isHypothesis_iff.mp hH).2
  let d : ℕ := Fintype.card X
  let e : Fin d ≃ X := (Fintype.equivFin X).symm
  have heVars_eq : eVars X H =
      (⋂ x : X, {E : X → ℝ | 0 ≤ E x}) ∩
        ⋂ P ∈ H, {E : X → ℝ | ∑ x : X, E x * (subMeasure X P).real {x} ≤ 1} := by
    ext E
    simp only [mem_eVars_iff, isEVariable_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨fun ⟨_, hnn, hexp⟩ ↦ ⟨hnn, fun P hPH ↦ ?_⟩,
      fun ⟨hnn, hsum⟩ ↦ ⟨Measurable.of_discrete, hnn, fun P hPH ↦ ?_⟩⟩
    · have _ : IsProbabilityMeasure (subMeasure X P) :=
        isProbabilityMeasure_subMeasure hX (hH_sub hPH)
      have hsum : ∑ x : X, ENNReal.ofReal (E x * (subMeasure X P).real {x}) ≤ 1 := by
        calc
          ∑ x : X, ENNReal.ofReal (E x * (subMeasure X P).real {x})
            = ∑ x : X, ENNReal.ofReal (E x) * subMeasure X P {x} :=
                Finset.sum_congr rfl fun x _ ↦ by
                  rw [ENNReal.ofReal_mul (hnn x), ofReal_measureReal]
          _ = expectENN X P E := by rw [expectENN_apply, lintegral_fintype]
          _ ≤ 1 := hexp P hPH
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hnn x) measureReal_nonneg,
        ← ENNReal.ofReal_one] at hsum
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hsum
    · have _ : IsProbabilityMeasure (subMeasure X P) :=
        isProbabilityMeasure_subMeasure hX (hH_sub hPH)
      rw [expectENN_apply, lintegral_fintype]
      calc
        ∑ x : X, ENNReal.ofReal (E x) * subMeasure X P {x}
          = ∑ x : X, ENNReal.ofReal (E x * (subMeasure X P).real {x}) :=
              Finset.sum_congr rfl fun x _ ↦ by
                rw [ENNReal.ofReal_mul (hnn x), ofReal_measureReal]
        _ = ENNReal.ofReal (∑ x : X, E x * (subMeasure X P).real {x}) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hnn x) measureReal_nonneg]
        _ ≤ 1 := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hsum P hPH)
  have heVars_closed : IsClosed (eVars X H) := by
    rw [heVars_eq]
    refine (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter ?_
    exact isClosed_biInter fun _ _ ↦ isClosed_le (by fun_prop) continuous_const
  have heVars_compact : IsCompact (eVars X H) := by
    have hbox : IsCompact (Set.pi univ fun x : X ↦
        Set.Icc (0 : ℝ) (1 / atomSup H (x : EuclideanSpace ℝ (Fin n)))) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hbox.of_isClosed_subset heVars_closed fun E hE x _ ↦ ?_
    exact ⟨(isEVariable_iff.mp (mem_eVars_iff.mp hE)).2.1 x,
      eVar_le_one_div_atomSup hX hH hE x (hpos x)⟩
  rw [lemma_maxopt_exists_iff]
  refine ⟨maxEVars X H, isMajorisingEClass_iff.mpr
    ⟨fun _ hE ↦ (isMaximalEVar_iff.mp (mem_maxEVars_iff.mp hE)).1, fun E₀ hE₀ ↦ ?_⟩, Subset.rfl⟩
  have hstep : ∀ k : ℕ, k ≤ d → ∃ Ek ∈ eVars X H, E₀ ≤ Ek ∧
      ∀ (j : Fin d), j.1 < k → ∀ E' ∈ eVars X H, Ek ≤ E' → E' (e j) = Ek (e j) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨E₀, hE₀, le_rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
        intro hkd
        obtain ⟨Ek, hEk, hE₀k, hfix⟩ := ih (Nat.le_of_succ_le hkd)
        let xk : X := e ⟨k, hkd⟩
        let Sk : Set (X → ℝ) := eVars X H ∩ {E | Ek ≤ E}
        have hSk_closed : IsClosed Sk := by
          refine heVars_closed.inter ?_
          have hrew : {E : X → ℝ | Ek ≤ E} = ⋂ x : X, {E : X → ℝ | Ek x ≤ E x} := by
            ext; simp [Pi.le_def]
          rw [hrew]
          exact isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)
        have hSk_compact : IsCompact Sk :=
          heVars_compact.of_isClosed_subset hSk_closed inter_subset_left
        have hEk_Sk : Ek ∈ Sk := ⟨hEk, mem_ofPred_eq.mpr le_rfl⟩
        obtain ⟨Ek1, ⟨hEk1_mem, hEk_le⟩, hmax⟩ :=
          hSk_compact.exists_isMaxOn ⟨Ek, hEk_Sk⟩ (continuous_apply xk).continuousOn
        refine ⟨Ek1, hEk1_mem, hE₀k.trans hEk_le, fun j hj E' hE' hEk1_le ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · have heq_prev := hfix j hlt E' hE' (hEk_le.trans hEk1_le)
          exact le_antisymm (heq_prev ▸ hEk_le (e j)) (hEk1_le (e j))
        · have hjeq : j = ⟨k, hkd⟩ := Fin.ext heq
          rw [hjeq]
          exact le_antisymm (hmax ⟨hE', mem_ofPred_eq.mpr (hEk_le.trans hEk1_le)⟩) (hEk1_le xk)
  obtain ⟨Ed, hEd, hE₀d, hfix_all⟩ := hstep d le_rfl
  refine ⟨Ed, mem_maxEVars_iff.mpr (isMaximalEVar_iff.mpr ⟨hEd, fun ⟨E', hE', hlt⟩ ↦ ?_⟩), hE₀d⟩
  refine hlt.ne (funext fun x ↦ ?_)
  rw [← e.apply_symm_apply x]
  exact (hfix_all (e.symm x) (e.symm x).isLt E' hE' hlt.le).symm

/-- **Lemma 3** (`lemma:countopt`): If `X ⊆ ℝⁿ` is countable and `atomSup H x > 0` for
every `x ∈ X`, then `H` admits an optimal e-class on `X`. -/
theorem lemma_countopt {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    [Countable X] {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    (hH : IsHypothesis X H)
    (hpos : ∀ x : X, 0 < atomSup H (x : EuclideanSpace ℝ (Fin n))) :
    ∃ Ee, IsOptimalEClass X H Ee := by
  classical
  have _ : Nonempty X := hH.nonempty_domain.to_subtype
  rw [lemma_maxopt_exists_iff]
  refine ⟨maxEVars X H, isMajorisingEClass_iff.mpr
    ⟨fun _ hE ↦ (isMaximalEVar_iff.mp (mem_maxEVars_iff.mp hE)).1, fun E₀ hE₀ ↦ ?_⟩, Subset.rfl⟩
  have hzorn : ∀ C ⊆ eVars X H, IsChain (· ≤ ·) C → ∀ y₀ ∈ C,
      ∃ ub ∈ eVars X H, ∀ z ∈ C, z ≤ ub := by
    intro C hC hchain y₀ hy₀
    have hC_ne : C.Nonempty := ⟨y₀, hy₀⟩
    have hbdd : ∀ x : X, BddAbove ((fun E : X → ℝ ↦ E x) '' C) := fun x ↦
      ⟨1 / atomSup H (x : EuclideanSpace ℝ (Fin n)),
        by rintro _ ⟨E, hEC, rfl⟩; exact eVar_le_one_div_atomSup hX hH (hC hEC) x (hpos x)⟩
    let ub : X → ℝ := fun x ↦ sSup ((fun E : X → ℝ ↦ E x) '' C)
    have hle_ub : ∀ z ∈ C, z ≤ ub := fun z hz x ↦ le_csSup (hbdd x) ⟨z, hz, rfl⟩
    have hub_nn : ∀ x : X, 0 ≤ ub x := fun x ↦
      ((isEVariable_iff.mp (mem_eVars_iff.mp (hC hy₀))).2.1 x).trans (hle_ub y₀ hy₀ x)
    obtain ⟨enum, henum⟩ := exists_surjective_nat (X × ℚ)
    let pick : X × ℚ → {E : X → ℝ // E ∈ C} := fun p ↦
      if h : ∃ E : {E : X → ℝ // E ∈ C}, (p.2 : ℝ) < E.1 p.1 then h.choose else ⟨y₀, hy₀⟩
    let c : ℕ → {E : X → ℝ // E ∈ C} := fun m ↦ pick (enum m)
    let g : ℕ → {E : X → ℝ // E ∈ C} :=
      Nat.rec (c 0) fun m gm ↦ if gm.1 ≤ (c (m + 1)).1 then c (m + 1) else gm
    have hg_mono : Monotone (fun m ↦ (g m).1) := by
      refine monotone_nat_of_le_succ fun m ↦ ?_
      dsimp [g]; split_ifs with hle <;> [exact hle; exact le_rfl]
    have hc_le_g : ∀ m : ℕ, (c m).1 ≤ (g m).1 := by
      intro m
      cases m with
      | zero => exact le_rfl
      | succ m =>
          dsimp [g]
          split_ifs with hle
          · exact le_rfl
          · exact (hchain.total (g m).2 (c (m + 1)).2).resolve_left hle
    have hg_sup : ∀ x : X, ⨆ m : ℕ, ENNReal.ofReal ((g m).1 x) = ENNReal.ofReal (ub x) := by
      intro x
      have hbdd_g : BddAbove (range fun m : ℕ ↦ (g m).1 x) :=
        ⟨ub x, by rintro _ ⟨m, rfl⟩; exact hle_ub (g m).1 (g m).2 x⟩
      have hL_eq : (⨆ m : ℕ, (g m).1 x) = ub x := by
        apply le_antisymm (ciSup_le fun m ↦ hle_ub (g m).1 (g m).2 x)
        refine csSup_le (hC_ne.image _) ?_
        rintro _ ⟨E, hEC, rfl⟩
        by_contra! hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        obtain ⟨m, hm⟩ := henum (x, q)
        have hex : ∃ E' : {E : X → ℝ // E ∈ C}, (q : ℝ) < E'.1 x := ⟨⟨E, hEC⟩, hq2⟩
        have hpick : (q : ℝ) < (pick (x, q)).1 x := by
          simp only [pick, hex, ↓reduceDIte]
          exact hex.choose_spec
        have hcm : (q : ℝ) < (c m).1 x := by simpa [c, hm] using hpick
        have hgm : (c m).1 x ≤ ⨆ k : ℕ, (g k).1 x := (hc_le_g m x).trans (le_ciSup hbdd_g m)
        linarith
      have htend_real : Tendsto (fun m : ℕ ↦ (g m).1 x) atTop (𝓝 (ub x)) :=
        hL_eq ▸ tendsto_atTop_ciSup (fun _ _ hm ↦ hg_mono hm x) hbdd_g
      have htend_enn :
          Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((g m).1 x)) atTop (𝓝 (ENNReal.ofReal (ub x))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
      have htend_sup :
          Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((g m).1 x)) atTop
            (𝓝 (⨆ m : ℕ, ENNReal.ofReal ((g m).1 x))) :=
        tendsto_atTop_iSup fun _ _ hm ↦ ENNReal.ofReal_le_ofReal (hg_mono hm x)
      exact tendsto_nhds_unique htend_sup htend_enn
    have hub_exp : ∀ P ∈ H, expectENN X P ub ≤ 1 := by
      intro P hPH
      rw [expectENN_apply, show (fun x : X ↦ ENNReal.ofReal (ub x)) =
        fun x : X ↦ ⨆ m : ℕ, ENNReal.ofReal ((g m).1 x) from funext fun x ↦ (hg_sup x).symm,
        lintegral_iSup (fun _ ↦ Measurable.of_discrete)
          (fun _ _ hm x ↦ ENNReal.ofReal_le_ofReal (hg_mono hm x))]
      refine iSup_le fun m ↦ ?_
      rw [← expectENN_apply]
      exact (isEVariable_iff.mp (mem_eVars_iff.mp (hC (g m).2))).2.2 P hPH
    exact ⟨ub, mem_eVars_iff.mpr (isEVariable_iff.mpr ⟨Measurable.of_discrete, hub_nn, hub_exp⟩),
      hle_ub⟩
  obtain ⟨Em, hE₀m, hmax⟩ := zorn_le_nonempty₀ (eVars X H) hzorn E₀ hE₀
  refine ⟨Em, mem_maxEVars_iff.mpr (isMaximalEVar_iff.mpr ⟨hmax.prop, ?_⟩), hE₀m⟩
  rintro ⟨E', hE', hlt⟩
  exact hlt.not_ge (hmax.le_of_ge hE' hlt.le)

/-! ### Non-existence counterexample on `[0, 1]` (Section 3 & Appendix A, Proposition 2) -/

/-- The closed unit interval `[0, 1] ⊆ ℝ¹` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalEuc : Set (EuclideanSpace ℝ (Fin 1)) :=
  {v | v 0 ∈ Set.Icc (0 : ℝ) 1}

theorem unitIntervalEuc_def :
    unitIntervalEuc = {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_unitIntervalEuc_iff {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ unitIntervalEuc ↔ v 0 ∈ Set.Icc (0 : ℝ) 1 := by rfl

private lemma isClosed_unitIntervalEuc : IsClosed unitIntervalEuc :=
  isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (0 : Fin 1))

private lemma continuous_singleZeroEuc :
    Continuous (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) := by
  rw [show (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) =
    fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) by ext t i; fin_cases i; simp]
  fun_prop

/-- The uniform Borel probability measure `U_{[0, 1]}` on `unitIntervalEuc ⊆ ℝ¹`, defined as
the pushforward of `volume.restrict (Set.Icc (0 : ℝ) 1)` along `t ↦ single 0 t`. -/
noncomputable def uniformUnitProb : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) :=
  ⟨(volume.restrict (Set.Icc (0 : ℝ) 1)).map
    (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t),
    ⟨by
      rw [Measure.map_apply continuous_singleZeroEuc.measurable MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num⟩⟩

@[simp]
theorem coe_uniformUnitProb :
    ((uniformUnitProb : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map
        (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) := by rfl

/-- The hypothesis `H = {P ∈ 𝒫_{[0, 1]} | P({0}) ≥ 1 / 2} ∪ {U_{[0, 1]}}` on
`unitIntervalEuc` from Proposition 2 (`prop:nonex`). -/
noncomputable def nonexHyp : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :=
  {P ∈ probSpace unitIntervalEuc |
    (1 / 2 : ℝ≥0∞) ≤ (P : Measure (EuclideanSpace ℝ (Fin 1))) {0}} ∪ {uniformUnitProb}

theorem nonexHyp_def :
    nonexHyp =
      {P ∈ probSpace unitIntervalEuc |
        (1 / 2 : ℝ≥0∞) ≤ (P : Measure (EuclideanSpace ℝ (Fin 1))) {0}} ∪
        {uniformUnitProb} := by rfl

@[simp, grind =]
theorem mem_nonexHyp_iff {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))} :
    P ∈ nonexHyp ↔
      (P ∈ probSpace unitIntervalEuc ∧
        (1 / 2 : ℝ≥0∞) ≤ (P : Measure (EuclideanSpace ℝ (Fin 1))) {0}) ∨
      P = uniformUnitProb := by rfl

private lemma uniformUnitProb_mem_probSpace : uniformUnitProb ∈ probSpace unitIntervalEuc := by
  rw [mem_probSpace_iff, coe_uniformUnitProb]
  apply Measure.support_subset_of_isClosed isClosed_unitIntervalEuc
  rw [mem_ae_iff, Measure.map_apply continuous_singleZeroEuc.measurable
    isClosed_unitIntervalEuc.isOpen_compl.measurableSet]
  have hpre : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) ⁻¹' unitIntervalEucᶜ =
      (Set.Icc (0 : ℝ) 1)ᶜ := by ext; simp [unitIntervalEuc]
  rw [hpre, Measure.restrict_apply isClosed_Icc.isOpen_compl.measurableSet, compl_inter_self,
    measure_empty]

private noncomputable def halfDiracSub (x y : unitIntervalEuc) :
    ProbabilityMeasure unitIntervalEuc :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac y, by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩

private noncomputable def halfDiracPair (x y : unitIntervalEuc) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) :=
  liftProbMeasure (halfDiracSub x y)

private lemma subMeasure_halfDiracPair (x y : unitIntervalEuc) :
    subMeasure unitIntervalEuc (halfDiracPair x y) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac y := by
  rw [halfDiracPair, subMeasure_liftProbMeasure isClosed_unitIntervalEuc]
  rfl

private noncomputable def clampUnitReal (t : ℝ) : unitIntervalEuc :=
  ⟨EuclideanSpace.single (0 : Fin 1) (max 0 (min 1 t)), by
    rw [mem_unitIntervalEuc_iff]
    have h0 : (EuclideanSpace.single (0 : Fin 1) (max 0 (min 1 t))) 0 = max 0 (min 1 t) := by
      simp
    rw [h0]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

private lemma continuous_clampUnitReal : Continuous clampUnitReal :=
  (continuous_singleZeroEuc.comp
    (continuous_const.max (continuous_const.min continuous_id))).subtype_mk _

private lemma expectENN_uniformUnitProb {E : unitIntervalEuc → ℝ} (hE : Measurable E) :
    expectENN unitIntervalEuc uniformUnitProb E =
      ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (E (clampUnitReal t)) ∂volume := by
  let clampEuc : EuclideanSpace ℝ (Fin 1) → unitIntervalEuc := fun v ↦ clampUnitReal (v 0)
  have hclamp : Continuous clampEuc :=
    continuous_clampUnitReal.comp (PiLp.continuous_apply 2 _ (0 : Fin 1))
  let fExt : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ :=
    unitIntervalEuc.indicator fun v ↦ ENNReal.ofReal (E (clampEuc v))
  have hfExt_meas : Measurable fExt :=
    (ENNReal.measurable_ofReal.comp
      (hE.comp hclamp.measurable)).indicator isClosed_unitIntervalEuc.measurableSet
  have hfExt_on : ∀ x : unitIntervalEuc, fExt x.1 = ENNReal.ofReal (E x) := by
    intro x
    have hcx : clampEuc x.1 = x := by
      ext i; fin_cases i
      simp [clampEuc, clampUnitReal, min_eq_right x.2.2, max_eq_right x.2.1]
    simp [fExt, x.2, hcx]
  rw [expectENN_apply, subMeasure_def,
    show (fun x : unitIntervalEuc ↦ ENNReal.ofReal (E x)) = fun x ↦ fExt x.1 from
      funext fun x ↦ (hfExt_on x).symm,
    lintegral_subtype_comap isClosed_unitIntervalEuc.measurableSet,
    ← lintegral_indicator isClosed_unitIntervalEuc.measurableSet]
  have hind : unitIntervalEuc.indicator fExt = fExt := by
    ext v; by_cases hv : v ∈ unitIntervalEuc <;> simp [fExt, hv]
  rw [hind, coe_uniformUnitProb, lintegral_map hfExt_meas continuous_singleZeroEuc.measurable]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  have hmem : EuclideanSpace.single (0 : Fin 1) t ∈ unitIntervalEuc := by simp [ht]
  have hct : clampEuc (EuclideanSpace.single (0 : Fin 1) t) = clampUnitReal t := by
    ext i; fin_cases i; simp [clampEuc, clampUnitReal]
  simp [fExt, hmem, hct]

private lemma ae_restrict_Icc_ne (c : ℝ) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∈ Set.Icc (0 : ℝ) 1 ∧ t ≠ c := by
  refine (ae_restrict_mem measurableSet_Icc).and (ae_restrict_of_ae ?_)
  rw [ae_iff]
  simp

private def unitZero : unitIntervalEuc := ⟨0, by simp⟩

private noncomputable def unitOne : unitIntervalEuc := clampUnitReal 1

private lemma halfDiracPair_mem_nonexHyp (x : unitIntervalEuc) :
    halfDiracPair unitZero x ∈ nonexHyp := by
  rw [mem_nonexHyp_iff]
  left
  refine ⟨liftProbMeasure_mem_probSpace isClosed_unitIntervalEuc _, ?_⟩
  have hx₀_coe : (unitZero : EuclideanSpace ℝ (Fin 1)) = 0 := rfl
  rw [← hx₀_coe,
    ← subMeasure_singleton isClosed_unitIntervalEuc (halfDiracPair unitZero x) unitZero,
    subMeasure_halfDiracPair]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_singleton unitZero),
    smul_eq_mul, mul_one]
  exact le_self_add

private lemma expectENN_halfDiracPair_le_one {E : unitIntervalEuc → ℝ}
    (hE : E ∈ eVars unitIntervalEuc nonexHyp) (x : unitIntervalEuc) :
    (1 / 2 : ℝ) * E unitZero + (1 / 2 : ℝ) * E x ≤ 1 := by
  obtain ⟨hEm, hEnn, hEexp⟩ := isEVariable_iff.mp (mem_eVars_iff.mp hE)
  have hEm_enn : Measurable fun z : unitIntervalEuc ↦ ENNReal.ofReal (E z) := by fun_prop
  have hexp : expectENN unitIntervalEuc (halfDiracPair unitZero x) E ≤ 1 :=
    hEexp _ (halfDiracPair_mem_nonexHyp x)
  rw [expectENN_apply, subMeasure_halfDiracPair, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' _ hEm_enn, lintegral_dirac' _ hEm_enn,
    smul_eq_mul, smul_eq_mul] at hexp
  have hrew :
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (E unitZero) + (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (E x) =
        ENNReal.ofReal ((1 / 2 : ℝ) * E unitZero + (1 / 2 : ℝ) * E x) := by
    have hhalf : ∀ r : ℝ,
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal ((1 / 2 : ℝ) * r) := by
      intro r; rw [ENNReal.ofReal_mul (by norm_num)]; simp
    rw [hhalf, hhalf, ← ENNReal.ofReal_add
      (mul_nonneg (by norm_num) (hEnn unitZero)) (mul_nonneg (by norm_num) (hEnn x))]
  rw [hrew, ← ENNReal.ofReal_one] at hexp
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hexp

private lemma nonex_eVar_le_two {E : unitIntervalEuc → ℝ}
    (hE : E ∈ eVars unitIntervalEuc nonexHyp) (x : unitIntervalEuc) : E x ≤ 2 := by
  have hnn := (isEVariable_iff.mp (mem_eVars_iff.mp hE)).2.1 unitZero
  linarith [expectENN_halfDiracPair_le_one hE x]

private lemma nonex_eVar_of_bounds {E : unitIntervalEuc → ℝ} (hEm : Measurable E)
    (hEnn : ∀ x, 0 ≤ E x) (hE2 : ∀ x, E x ≤ 2) (hE0 : E unitZero = 0)
    (hEunif : expectENN unitIntervalEuc uniformUnitProb E ≤ 1) :
    E ∈ eVars unitIntervalEuc nonexHyp := by
  rw [mem_eVars_iff, isEVariable_iff]
  refine ⟨hEm, hEnn, fun P hPH ↦ ?_⟩
  rcases mem_nonexHyp_iff.mp hPH with ⟨hPprob, hP0⟩ | rfl
  · let μ : Measure unitIntervalEuc := subMeasure unitIntervalEuc P
    have _ : IsProbabilityMeasure μ :=
      isProbabilityMeasure_subMeasure isClosed_unitIntervalEuc hPprob
    have hμ0 : (1 / 2 : ℝ≥0∞) ≤ μ {unitZero} := by
      rw [show μ {unitZero} = (P : Measure (EuclideanSpace ℝ (Fin 1))) {0} from
        subMeasure_singleton isClosed_unitIntervalEuc P unitZero]
      exact hP0
    have hcompl_add : μ {unitZero} + μ ({unitZero}ᶜ : Set unitIntervalEuc) = 1 := by
      simpa using measure_add_measure_compl (μ := μ) (measurableSet_singleton unitZero)
    have hμcompl : μ ({unitZero}ᶜ : Set unitIntervalEuc) ≤ 1 / 2 := by
      have h1 : (1 / 2 : ℝ≥0∞) + μ ({unitZero}ᶜ : Set unitIntervalEuc) ≤ 1 / 2 + 1 / 2 := by
        calc
          (1 / 2 : ℝ≥0∞) + μ ({unitZero}ᶜ : Set unitIntervalEuc)
            ≤ μ {unitZero} + μ ({unitZero}ᶜ : Set unitIntervalEuc) := by gcongr
          _ = 1 / 2 + 1 / 2 := hcompl_add.trans (ENNReal.add_halves 1).symm
      exact (ENNReal.add_le_add_iff_left (by simp)).mp h1
    have hdom : ∀ x : unitIntervalEuc, ENNReal.ofReal (E x) ≤
        ({unitZero}ᶜ : Set unitIntervalEuc).indicator (fun _ ↦ (2 : ℝ≥0∞)) x := fun x ↦ by
      by_cases hx : x = unitZero
      · subst hx; simp [hE0]
      · rw [indicator_of_mem (mem_compl_singleton_iff.mpr hx)]
        simpa using ENNReal.ofReal_le_ofReal (hE2 x)
    rw [expectENN_apply]
    calc
      ∫⁻ x, ENNReal.ofReal (E x) ∂μ
        ≤ ∫⁻ x, ({unitZero}ᶜ : Set unitIntervalEuc).indicator (fun _ ↦ (2 : ℝ≥0∞)) x ∂μ :=
          lintegral_mono hdom
      _ = 2 * μ ({unitZero}ᶜ : Set unitIntervalEuc) := by
          rw [lintegral_indicator (measurableSet_singleton unitZero).compl, setLIntegral_const]
      _ ≤ 2 * (1 / 2 : ℝ≥0∞) := by gcongr
      _ = 1 := by rw [mul_one_div, ENNReal.div_self (by norm_num) (by simp)]
  · exact hEunif

private lemma nonex_not_maxEVar_of_eval_one {E : unitIntervalEuc → ℝ}
    (hE : E ∈ eVars unitIntervalEuc nonexHyp) (hEx₁ : E unitOne = 2) :
    E ∉ maxEVars unitIntervalEuc nonexHyp := by
  classical
  obtain ⟨hEm, hEnn, hEexp⟩ := isEVariable_iff.mp (mem_eVars_iff.mp hE)
  have hEx₀ : E unitZero = 0 := by
    have hpair := expectENN_halfDiracPair_le_one hE unitOne
    linarith [hEnn unitZero]
  have hex_lt : ∃ x' : unitIntervalEuc, x' ≠ unitZero ∧ E x' < 2 := by
    by_contra! hall_ge
    have htwo_le_one : (2 : ℝ≥0∞) ≤ 1 := by
      calc
        (2 : ℝ≥0∞) = 2 * volume (Set.Ioc (0 : ℝ) 1) := by rw [Real.volume_Ioc]; norm_num
        _ = ∫⁻ _ in Set.Ioc (0 : ℝ) 1, (2 : ℝ≥0∞) ∂volume := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (E (clampUnitReal t)) ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
            have hne : clampUnitReal t ≠ unitZero := fun heq ↦ ht.1.ne' <| by
              have h0 := congr_arg (fun z : unitIntervalEuc ↦ (z : EuclideanSpace ℝ (Fin 1)) 0) heq
              simpa [clampUnitReal, unitZero, min_eq_right ht.2, max_eq_right ht.1.le] using h0
            simpa using ENNReal.ofReal_le_ofReal (hall_ge _ hne)
        _ ≤ ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (E (clampUnitReal t)) ∂volume :=
            lintegral_mono' (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) le_rfl
        _ = expectENN unitIntervalEuc uniformUnitProb E := (expectENN_uniformUnitProb hEm).symm
        _ ≤ 1 := hEexp _ (Or.inr rfl)
    norm_num at htwo_le_one
  obtain ⟨x', hx'_ne, hx'_lt⟩ := hex_lt
  let E' : unitIntervalEuc → ℝ := Function.update E x' 2
  have hE'_meas : Measurable E' := by
    rw [show E' = fun z ↦ E z + ({x'} : Set unitIntervalEuc).indicator (fun _ ↦ 2 - E x') z by
      ext z; by_cases hz : z = x' <;> simp [E', hz]]
    exact hEm.add (measurable_const.indicator (measurableSet_singleton x'))
  have hE'_nn : ∀ z : unitIntervalEuc, 0 ≤ E' z := fun z ↦ by
    by_cases hz : z = x' <;> [simp [E', hz]; simp [E', hz, hEnn z]]
  have hE'_le2 : ∀ z : unitIntervalEuc, E' z ≤ 2 := fun z ↦ by
    by_cases hz : z = x' <;> [simp [E', hz]; simp [E', hz, nonex_eVar_le_two hE z]]
  have hE'_unif : expectENN unitIntervalEuc uniformUnitProb E' ≤ 1 := by
    rw [expectENN_uniformUnitProb hE'_meas]
    have hae : (fun t : ℝ ↦ ENNReal.ofReal (E' (clampUnitReal t))) =ᵐ[
        volume.restrict (Set.Icc (0 : ℝ) 1)] fun t : ℝ ↦ ENNReal.ofReal (E (clampUnitReal t)) := by
      filter_upwards [ae_restrict_Icc_ne ((x' : EuclideanSpace ℝ (Fin 1)) 0)] with t ⟨ht, htne⟩
      have hne_x : clampUnitReal t ≠ x' := fun heq ↦ htne <| by
        have h0 := congr_arg (fun z : unitIntervalEuc ↦ (z : EuclideanSpace ℝ (Fin 1)) 0) heq
        simpa [clampUnitReal, min_eq_right ht.2, max_eq_right ht.1] using h0
      simp [E', hne_x]
    rw [lintegral_congr_ae hae, ← expectENN_uniformUnitProb hEm]
    exact hEexp _ (Or.inr rfl)
  have hE'_mem : E' ∈ eVars unitIntervalEuc nonexHyp :=
    nonex_eVar_of_bounds hE'_meas hE'_nn hE'_le2 (by simp [E', hx'_ne.symm, hEx₀]) hE'_unif
  have hle : E ≤ E' := fun z ↦ by
    by_cases hz : z = x'
    · subst hz; simp [E', hx'_lt.le]
    · simp [E', hz]
  have hlt : E < E' := lt_of_le_of_ne hle fun h ↦ hx'_lt.ne (by simpa [E'] using congr_fun h x')
  exact fun hmax ↦ (isMaximalEVar_iff.mp (mem_maxEVars_iff.mp hmax)).2 ⟨E', hE'_mem, hlt⟩

/-- **Proposition 2** (`prop:nonex`): On the closed interval `X = [0, 1] ⊆ ℝ¹`
(`unitIntervalEuc`), the family `nonexHyp` is a valid hypothesis satisfying
`atomSup nonexHyp x > 0` for every `x ∈ X`, yet `nonexHyp` admits no optimal e-class. -/
theorem prop_nonex :
    IsClosed unitIntervalEuc ∧
    IsHypothesis unitIntervalEuc nonexHyp ∧
    (∀ x : unitIntervalEuc, 0 < atomSup nonexHyp (x : EuclideanSpace ℝ (Fin 1))) ∧
    ¬ ∃ Ee, IsOptimalEClass unitIntervalEuc nonexHyp Ee := by
  classical
  have hx₀_ne_x₁ : unitZero ≠ unitOne := fun h ↦ by
    have h01 := congr_arg (fun z : unitIntervalEuc ↦ (z : EuclideanSpace ℝ (Fin 1)) 0) h
    simp [unitZero, unitOne, clampUnitReal] at h01
  have hhyp : IsHypothesis unitIntervalEuc nonexHyp := by
    rw [isHypothesis_iff]
    refine ⟨⟨halfDiracPair unitZero unitZero, halfDiracPair_mem_nonexHyp unitZero⟩, fun P hP ↦ ?_⟩
    rcases mem_nonexHyp_iff.mp hP with ⟨hprob, -⟩ | rfl
    · exact hprob
    · exact uniformUnitProb_mem_probSpace
  have hatom_pos : ∀ x : unitIntervalEuc,
      0 < atomSup nonexHyp (x : EuclideanSpace ℝ (Fin 1)) := by
    intro x
    rw [atomSup_pos_iff (isHypothesis_iff.mp hhyp).1]
    refine ⟨halfDiracPair unitZero x, halfDiracPair_mem_nonexHyp x, ?_⟩
    rw [← subMeasure_singleton isClosed_unitIntervalEuc (halfDiracPair unitZero x) x,
      subMeasure_halfDiracPair]
    simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_singleton x), smul_eq_mul,
      mul_one]
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 2) le_add_self
  refine ⟨isClosed_unitIntervalEuc, hhyp, hatom_pos, ?_⟩
  let E₁ : unitIntervalEuc → ℝ := ({unitOne} : Set unitIntervalEuc).indicator fun _ ↦ 2
  have hE₁_mem : E₁ ∈ eVars unitIntervalEuc nonexHyp := by
    have hE₁_meas : Measurable E₁ := measurable_const.indicator (measurableSet_singleton unitOne)
    refine nonex_eVar_of_bounds hE₁_meas
      (fun x ↦ indicator_nonneg (fun _ _ ↦ by norm_num) x)
      (fun x ↦ by by_cases hx : x = unitOne <;> simp [E₁, hx]) (by simp [E₁, hx₀_ne_x₁]) ?_
    rw [expectENN_uniformUnitProb hE₁_meas]
    have hae : (fun t : ℝ ↦ ENNReal.ofReal (E₁ (clampUnitReal t))) =ᵐ[
        volume.restrict (Set.Icc (0 : ℝ) 1)] fun _ ↦ 0 := by
      filter_upwards [ae_restrict_Icc_ne 1] with t ⟨ht, htne⟩
      have hne_x : clampUnitReal t ≠ unitOne := fun heq ↦ htne <| by
        have h0 := congr_arg (fun z : unitIntervalEuc ↦ (z : EuclideanSpace ℝ (Fin 1)) 0) heq
        simpa [clampUnitReal, unitOne, min_eq_right ht.2, max_eq_right ht.1] using h0
      simp [E₁, hne_x]
    rw [lintegral_congr_ae hae]
    simp
  rintro ⟨Ee, hEe⟩
  have hEe_eq : Ee = maxEVars unitIntervalEuc nonexHyp := lemma_maxopt_unique hEe
  obtain ⟨hEe_sub, hEe_maj⟩ := isMajorisingEClass_iff.mp (isOptimalEClass_iff.mp hEe).1
  obtain ⟨Em, hEmEe, hE₁_le⟩ := hEe_maj E₁ hE₁_mem
  have hEmx₁ : Em unitOne = 2 := by
    apply le_antisymm (nonex_eVar_le_two (hEe_sub hEmEe) unitOne)
    simpa [E₁] using hE₁_le unitOne
  exact nonex_not_maxEVar_of_eval_one (hEe_sub hEmEe) hEmx₁ (hEe_eq ▸ hEmEe)

end Papers.arxiv_2412_21125
