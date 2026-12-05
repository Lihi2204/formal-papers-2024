module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Sivan, Misha Tsodyks, "Information
   Theory of Meaningful Communication", arXiv:2411.12728 (v1), https://arxiv.org/abs/2411.12728v1,
   DOI: https://doi.org/10.1073/pnas.2502353122. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.WeightedPerplexity
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Autoregressive Narrative Information Model

Formalization of the clause-level autoregressive narrative information model, base-$b$ surprisal,
narrative information chain rule, conditional Shannon entropy decomposition, cumulative information
curves, and clause/character information rates.

## Main declarations

- `prefixTuple`, `narrativeCharLength`, `narrativeCharLength_zero`, `narrativeCharLength_succ`:
  finite clause sequences, strict prefixes, and total narrative character length.
- `probInfo`, `probInfo_exp_one_eq_surprisal`, `probInfo_nonneg`, `probInfo_eq_zero_iff`,
  `probInfo_mul`, `probInfo_prod`, `bitInfo`: base-$b$ logarithmic surprisal on `ℝ≥0∞` and its
  natural-log bridge to `InformationTheory.surprisal`.
- `narrativeInfo`, `autoregressiveNarrativePMF`, `autoregressiveNarrativePMF_apply`,
  `autoregressiveNarrativePMF_ne_zero_iff`, `clauseInfo`, `narrativeInfo_autoregressive_eq_sum`,
  `pmfShannonEntropyReal_autoregressiveNarrativePMF`: ensemble narrative information, inductive
  autoregressive `PMF` construction, pointwise clause-sum chain rule, and finite-alphabet
  conditional Shannon entropy chain rule.
- `cumulativeInfo`, `cumulativeInfo_zero`, `cumulativeInfo_succ`, `cumulativeInfo_self`,
  `cumulativeInfo_mono`, `avgClauseInfo`, `avgCharInfo`, `avgClauseInfo_mul_length`,
  `avgCharInfo_mul_avgClauseCharLen`: cumulative information curves and clause/character rates.
- `exists_nondegenerate_autoregressive_narrative`: explicit 2-clause non-uniform autoregressive
  narrative witness over `Fin 3` verifying positive clause informations and the chain rule.

## Source correspondence

In `info_narrative.tex` (`arXiv:2411.12728v1`, Section 2):
- Eq. (1): narrative representation `N : Fin L → Clause`, `prefixTuple`, `narrativeCharLength`.
- `\label{info_nar}` (Eq. 2): `probInfo`, `bitInfo`, `narrativeInfo`.
- `\label{eq:info_clause}` (Eq. 3): `autoregressiveNarrativePMF`, `clauseInfo`,
  `narrativeInfo_autoregressive_eq_sum`, `pmfShannonEntropyReal_autoregressiveNarrativePMF`.
- Figure 1A and Section 2 rate discussion: `cumulativeInfo`, `cumulativeInfo_succ`,
  `cumulativeInfo_self`, `cumulativeInfo_mono`, `avgClauseInfo`, `avgCharInfo`,
  `avgClauseInfo_mul_length`, `avgCharInfo_mul_avgClauseCharLen`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2411_12728

/-! ### 1. Narratives, prefixes, and character lengths -/

section NarrativesAndPrefixes

variable {Clause : Type*}

/-- Strict prefix tuple `(N 0, ..., N (i - 1))` of a length-`L` clause sequence `N` preceding
clause index `i : Fin L`. -/
def prefixTuple {L : ℕ} (N : Fin L → Clause) (i : Fin L) : Fin i.1 → Clause :=
  fun j ↦ N ⟨j.1, lt_trans j.2 i.2⟩

/-- Definitional unfolding of `prefixTuple`. -/
lemma prefixTuple_def {L : ℕ} (N : Fin L → Clause) (i : Fin L) :
    prefixTuple N i = fun j ↦ N ⟨j.1, lt_trans j.2 i.2⟩ := rfl

/-- Pointwise evaluation of `prefixTuple N i` at prefix index `j : Fin i.1`. -/
@[simp, grind =] lemma prefixTuple_apply {L : ℕ} (N : Fin L → Clause) (i : Fin L)
    (j : Fin i.1) : prefixTuple N i j = N ⟨j.1, lt_trans j.2 i.2⟩ := rfl

/-- Total character length $\sum_{i} \mathrm{charLen}(N_i)$ of a length-`L` narrative `N`. -/
def narrativeCharLength {L : ℕ} (charLen : Clause → ℕ) (N : Fin L → Clause) : ℕ :=
  ∑ i : Fin L, charLen (N i)

/-- Definitional unfolding of `narrativeCharLength`. -/
lemma narrativeCharLength_def {L : ℕ} (charLen : Clause → ℕ) (N : Fin L → Clause) :
    narrativeCharLength charLen N = ∑ i : Fin L, charLen (N i) := rfl

/-- An empty narrative (`L = 0`) has total character length `0`. -/
@[simp] lemma narrativeCharLength_zero (charLen : Clause → ℕ) (N : Fin 0 → Clause) :
    narrativeCharLength charLen N = 0 := by
  simp [narrativeCharLength_def]

/-- Character length of an `(L + 1)`-clause narrative splits into its `L`-clause prefix and its
final clause. -/
lemma narrativeCharLength_succ {L : ℕ} (charLen : Clause → ℕ) (N : Fin (L + 1) → Clause) :
    narrativeCharLength charLen N =
      narrativeCharLength charLen (fun j : Fin L ↦ N j.castSucc) + charLen (N (Fin.last L)) := by
  rw [narrativeCharLength_def, Fin.sum_univ_castSucc, narrativeCharLength_def]

end NarrativesAndPrefixes

/-! ### 2. Base-b information / surprisal -/

section BaseInfo

/-- Base-`b` information (surprisal) $-\log_b(p.\mathrm{toReal})$ of an extended nonnegative
probability mass `p : ℝ≥0∞`. Totalized to `0` at `p = 0`, `p = ⊤`, or `b ≤ 0`, `b = 1`;
quantitative lemmas explicitly guard `1 < b` and `p ≠ 0`, `p ≤ 1` (or `p ≠ ⊤`). -/
def probInfo (b : ℝ) (p : ℝ≥0∞) : ℝ :=
  -Real.logb b p.toReal

/-- Definitional unfolding of `probInfo`. -/
lemma probInfo_def (b : ℝ) (p : ℝ≥0∞) : probInfo b p = -Real.logb b p.toReal := rfl

/-- Certainty (`p = 1`) carries `0` information in every base `b`. -/
@[simp, grind =] lemma probInfo_one (b : ℝ) : probInfo b 1 = 0 := by
  simp [probInfo_def]

/-- Totalized value of `probInfo b 0` is `0`. -/
@[simp, grind =] lemma probInfo_zero (b : ℝ) : probInfo b 0 = 0 := by
  simp [probInfo_def]

/-- Base-`e` information `probInfo (Real.exp 1) p` coincides with `InformationTheory.surprisal`. -/
lemma probInfo_exp_one_eq_surprisal (p : ℝ≥0∞) :
    probInfo (Real.exp 1) p = InformationTheory.surprisal p.toReal := by
  rw [probInfo_def, InformationTheory.surprisal_def, Real.logb, Real.log_exp, div_one]

/-- Base-`b` information is nonnegative for `1 < b` and `0 < p ≤ 1`. -/
lemma probInfo_nonneg {b : ℝ} {p : ℝ≥0∞} (hb : 1 < b) (hp0 : p ≠ 0) (hp1 : p ≤ 1) :
    0 ≤ probInfo b p := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos hp0 (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)
  have hp_le : p.toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hp1
  rw [probInfo_def, neg_nonneg]
  exact Real.logb_nonpos hb hp_pos.le hp_le

/-- For `1 < b` and `0 < p ≤ 1`, `probInfo b p = 0` if and only if `p = 1`. -/
lemma probInfo_eq_zero_iff {b : ℝ} {p : ℝ≥0∞} (hb : 1 < b) (hp0 : p ≠ 0) (hp1 : p ≤ 1) :
    probInfo b p = 0 ↔ p = 1 := by
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hb_log : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  rw [probInfo_def, neg_eq_zero, Real.logb, div_eq_zero_iff, or_iff_left hb_log,
    Real.log_eq_zero]
  simp only [hp_pos.ne', show p.toReal ≠ -1 by linarith, false_or, or_false]
  exact ENNReal.toReal_eq_one_iff p

/-- Additivity of `probInfo b` on products of positive finite `ℝ≥0∞` values for `1 < b`. -/
lemma probInfo_mul {b : ℝ} {p q : ℝ≥0∞} (hb : 1 < b) (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    (hq0 : q ≠ 0) (hq_top : q ≠ ⊤) :
    probInfo b (p * q) = probInfo b p + probInfo b q := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hb_log : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  rw [probInfo_def, probInfo_def, probInfo_def, Real.logb, Real.logb, Real.logb,
    ENNReal.toReal_mul, Real.log_mul hp_pos.ne' hq_pos.ne']
  field_simp [hb_log]
  ring

/-- Additivity of `probInfo b` over finite products of positive finite `ℝ≥0∞` values for
`1 < b`. -/
lemma probInfo_prod {ι : Type*} {b : ℝ} (hb : 1 < b) (s : Finset ι) (f : ι → ℝ≥0∞)
    (hf0 : ∀ i ∈ s, f i ≠ 0) (hf_top : ∀ i ∈ s, f i ≠ ⊤) :
    probInfo b (∏ i ∈ s, f i) = ∑ i ∈ s, probInfo b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf0 a (Finset.mem_insert_self a s)
    have ha_top : f a ≠ ⊤ := hf_top a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hs_top : ∏ i ∈ s, f i ≠ ⊤ :=
      ENNReal.prod_ne_top fun i hi ↦ hf_top i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, probInfo_mul hb ha0 ha_top hs0 hs_top,
      ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf_top i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

/-- Base-`2` information in bits `probInfo 2 p`. -/
def bitInfo (p : ℝ≥0∞) : ℝ :=
  probInfo 2 p

/-- Definitional unfolding of `bitInfo` in terms of `probInfo`. -/
lemma bitInfo_def (p : ℝ≥0∞) : bitInfo p = probInfo 2 p := rfl

/-- Explicit base-`2` logarithm formula for `bitInfo`. -/
lemma bitInfo_eq_logb (p : ℝ≥0∞) : bitInfo p = -Real.logb 2 p.toReal := rfl

end BaseInfo

/-! ### 3. Ensemble narrative information and autoregressive chain rule -/

section AutoregressiveModel

variable {Clause : Type*}

/-- Base-`b` information content $I_N = -\log_b P(N)$ of a narrative `N` under ensemble `PMF`
`P`. -/
def narrativeInfo {L : ℕ} (b : ℝ) (P : PMF (Fin L → Clause)) (N : Fin L → Clause) : ℝ :=
  probInfo b (P N)

/-- Definitional unfolding of `narrativeInfo`. -/
lemma narrativeInfo_def {L : ℕ} (b : ℝ) (P : PMF (Fin L → Clause)) (N : Fin L → Clause) :
    narrativeInfo b P N = probInfo b (P N) := rfl

/-- Narrative information is nonnegative for `1 < b` whenever `P N ≠ 0`. -/
lemma narrativeInfo_nonneg {L : ℕ} {b : ℝ} {P : PMF (Fin L → Clause)} {N : Fin L → Clause}
    (hb : 1 < b) (hN : P N ≠ 0) : 0 ≤ narrativeInfo b P N :=
  probInfo_nonneg hb hN (P.coe_le_one N)

/-- Joint narrative `PMF` constructed inductively from autoregressive conditional clause kernels
`stepPMF i : (Fin i.1 → Clause) → PMF Clause`. -/
def autoregressiveNarrativePMF :
    ∀ {L : ℕ}, (∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause) → PMF (Fin L → Clause)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, stepPMF =>
    (autoregressiveNarrativePMF (fun j : Fin n ↦ stepPMF j.castSucc)).bind fun h ↦
      (stepPMF (Fin.last n) h).map (Fin.snoc h)

/-- For `L = 0`, `autoregressiveNarrativePMF` is the Dirac mass on the empty tuple `Fin.elim0`. -/
@[simp] theorem autoregressiveNarrativePMF_zero
    (stepPMF : ∀ i : Fin 0, (Fin i.1 → Clause) → PMF Clause) :
    autoregressiveNarrativePMF stepPMF = PMF.pure Fin.elim0 := rfl

/-- Exact product factorization of the autoregressive narrative `PMF`:
`autoregressiveNarrativePMF stepPMF N = ∏ i : Fin L, stepPMF i (prefixTuple N i) (N i)`. -/
@[simp, grind =] theorem autoregressiveNarrativePMF_apply {L : ℕ}
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause) (N : Fin L → Clause) :
    autoregressiveNarrativePMF stepPMF N =
      ∏ i : Fin L, stepPMF i (prefixTuple N i) (N i) := by
  induction L with
  | zero =>
    have hN : N = Fin.elim0 := Subsingleton.elim N Fin.elim0
    subst hN
    simp
  | succ n ih =>
    rw [autoregressiveNarrativePMF, PMF.bind_apply]
    let h₀ : Fin n → Clause := fun j ↦ N j.castSucc
    have hsnoc : N = Fin.snoc h₀ (N (Fin.last n)) := by
      ext i
      induction i using Fin.lastCases with
      | last => simp
      | cast j => simp [h₀]
    have hsum : (∑' h : Fin n → Clause,
        autoregressiveNarrativePMF (fun j : Fin n ↦ stepPMF j.castSucc) h *
          ((stepPMF (Fin.last n) h).map (Fin.snoc h)) N) =
        autoregressiveNarrativePMF (fun j : Fin n ↦ stepPMF j.castSucc) h₀ *
          stepPMF (Fin.last n) h₀ (N (Fin.last n)) := by
      rw [tsum_eq_single h₀]
      · rw [PMF.map_apply, tsum_eq_single (N (Fin.last n))]
        · simp [← hsnoc]
        · intro c hc
          have hne : N ≠ Fin.snoc h₀ c := fun heq ↦
            hc (by simpa using (congrFun heq (Fin.last n)).symm)
          simp [hne]
      · intro h hh
        have hmap0 : ((stepPMF (Fin.last n) h).map (Fin.snoc h)) N = 0 := by
          rw [PMF.map_apply]
          refine tsum_eq_zero_iff.mpr fun c ↦ ?_
          have hne : N ≠ Fin.snoc h c := fun heq ↦ hh (by
            ext j
            simpa [h₀] using (congrFun heq j.castSucc).symm)
          simp [hne]
        simp [hmap0]
    rw [hsum, ih (fun j : Fin n ↦ stepPMF j.castSucc) h₀, Fin.prod_univ_castSucc]
    rfl

/-- Support characterization for `autoregressiveNarrativePMF`: a narrative `N` has nonzero joint
mass iff every conditional step `stepPMF i (prefixTuple N i) (N i)` is nonzero. -/
theorem autoregressiveNarrativePMF_ne_zero_iff {L : ℕ}
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause) (N : Fin L → Clause) :
    autoregressiveNarrativePMF stepPMF N ≠ 0 ↔
      ∀ i : Fin L, stepPMF i (prefixTuple N i) (N i) ≠ 0 := by
  rw [autoregressiveNarrativePMF_apply, Finset.prod_ne_zero_iff]
  simp

/-- Conditional base-`b` information $I_i = -\log_b P(C_i \mid C_{<i})$ of clause `i` in `N`. -/
def clauseInfo {L : ℕ} (b : ℝ) (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (N : Fin L → Clause) (i : Fin L) : ℝ :=
  probInfo b (stepPMF i (prefixTuple N i) (N i))

/-- Definitional unfolding of `clauseInfo`. -/
lemma clauseInfo_def {L : ℕ} (b : ℝ) (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (N : Fin L → Clause) (i : Fin L) :
    clauseInfo b stepPMF N i = probInfo b (stepPMF i (prefixTuple N i) (N i)) := rfl

/-- Conditional clause information is nonnegative for `1 < b` when the conditional step mass is
nonzero. -/
lemma clauseInfo_nonneg {L : ℕ} {b : ℝ}
    {stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause}
    {N : Fin L → Clause} {i : Fin L} (hb : 1 < b)
    (hi : stepPMF i (prefixTuple N i) (N i) ≠ 0) :
    0 ≤ clauseInfo b stepPMF N i :=
  probInfo_nonneg hb hi ((stepPMF i (prefixTuple N i)).coe_le_one (N i))

/-- **Pointwise autoregressive chain rule**: for `1 < b` and a narrative `N` whose conditional step
probabilities are all nonzero, total narrative information equals the sum of conditional clause
informations. -/
theorem narrativeInfo_autoregressive_eq_sum {L : ℕ} {b : ℝ} (hb : 1 < b)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause) (N : Fin L → Clause)
    (hN : ∀ i : Fin L, stepPMF i (prefixTuple N i) (N i) ≠ 0) :
    narrativeInfo b (autoregressiveNarrativePMF stepPMF) N =
      ∑ i : Fin L, clauseInfo b stepPMF N i := by
  rw [narrativeInfo_def, autoregressiveNarrativePMF_apply]
  exact probInfo_prod hb Finset.univ (fun i ↦ stepPMF i (prefixTuple N i) (N i))
    (fun i _ ↦ hN i) (fun i _ ↦ (stepPMF i (prefixTuple N i)).apply_ne_top (N i))

/-- **Entropy-level autoregressive chain rule**: on a finite measurable singleton clause alphabet,
the real Shannon entropy of `autoregressiveNarrativePMF stepPMF` equals the sum over clause
positions `i : Fin L` of the conditional Shannon entropy of clause `N i` given `prefixTuple N i`. -/
theorem pmfShannonEntropyReal_autoregressiveNarrativePMF [Fintype Clause]
    [MeasurableSpace Clause] [MeasurableSingletonClass Clause] {L : ℕ}
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause) :
    InformationTheory.pmfShannonEntropyReal (autoregressiveNarrativePMF stepPMF) =
      ∑ i : Fin L, InformationTheory.condEntropyRVReal
        (fun N : Fin L → Clause ↦ N i)
        (fun N : Fin L → Clause ↦ prefixTuple N i)
        (autoregressiveNarrativePMF stepPMF).toMeasure := by
  let P : Measure (Fin L → Clause) := (autoregressiveNarrativePMF stepPMF).toMeasure
  have hpi := InformationTheory.shannonEntropyRVReal_pi_fin (P := P)
    (U := fun (i : Fin L) (N : Fin L → Clause) ↦ N i)
    (fun i ↦ (measurable_pi_apply i).aemeasurable)
  have hlhs : InformationTheory.shannonEntropyRVReal
      (fun (N : Fin L → Clause) (i : Fin L) ↦ N i) P =
      InformationTheory.pmfShannonEntropyReal (autoregressiveNarrativePMF stepPMF) := by
    rw [InformationTheory.shannonEntropyRVReal_def,
      show (fun (N : Fin L → Clause) (i : Fin L) ↦ N i) = id from rfl,
      Measure.map_id, InformationTheory.shannonEntropyReal_toMeasure]
  exact hlhs.symm.trans hpi

end AutoregressiveModel

/-! ### 4. Cumulative information curves and information rates -/

section CumulativeAndRates

variable {Clause : Type*}

/-- Cumulative conditional information $\sum_{i < k} I_i$ up to clause index `k : ℕ`. -/
def cumulativeInfo {L : ℕ} (b : ℝ) (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (N : Fin L → Clause) (k : ℕ) : ℝ :=
  ∑ i : Fin L, if i.1 < k then clauseInfo b stepPMF N i else 0

/-- Definitional unfolding of `cumulativeInfo`. -/
lemma cumulativeInfo_def {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (N : Fin L → Clause) (k : ℕ) :
    cumulativeInfo b stepPMF N k =
      ∑ i : Fin L, if i.1 < k then clauseInfo b stepPMF N i else 0 := rfl

/-- Cumulative information at `k = 0` vanishes. -/
@[simp] lemma cumulativeInfo_zero {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (N : Fin L → Clause) :
    cumulativeInfo b stepPMF N 0 = 0 := by
  simp [cumulativeInfo_def]

/-- Recurrence step for cumulative information at `k + 1` when `k < L`. -/
lemma cumulativeInfo_succ {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (N : Fin L → Clause) {k : ℕ} (hk : k < L) :
    cumulativeInfo b stepPMF N (k + 1) =
      cumulativeInfo b stepPMF N k + clauseInfo b stepPMF N ⟨k, hk⟩ := by
  rw [cumulativeInfo_def, cumulativeInfo_def,
    ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin L)),
    ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin L))]
  simp only [Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i.1 ≠ k := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
  split_ifs <;> first | rfl | omega

/-- At `k = L`, cumulative information equals the sum of all conditional clause informations. -/
@[simp] theorem cumulativeInfo_self {L : ℕ} (b : ℝ)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause)
    (N : Fin L → Clause) :
    cumulativeInfo b stepPMF N L = ∑ i : Fin L, clauseInfo b stepPMF N i := by
  rw [cumulativeInfo_def]
  exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left i.2

/-- Monotonicity of `cumulativeInfo b stepPMF N` in the clause horizon `k : ℕ` for `1 < b` when
every conditional clause mass is nonzero. -/
theorem cumulativeInfo_mono {L : ℕ} {b : ℝ} (hb : 1 < b)
    (stepPMF : ∀ i : Fin L, (Fin i.1 → Clause) → PMF Clause) (N : Fin L → Clause)
    (hN : ∀ i : Fin L, stepPMF i (prefixTuple N i) (N i) ≠ 0) :
    Monotone (cumulativeInfo b stepPMF N) := by
  intro k₁ k₂ hk
  rw [cumulativeInfo_def, cumulativeInfo_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1.trans_le hk) h2
  · exact clauseInfo_nonneg hb (hN i)
  · exact le_rfl

/-- Average information per clause $I_N / L$ of a length-`L` narrative `N` under `P`. Totalized to
`0` at `L = 0`; rate identities guard `0 < L`. -/
def avgClauseInfo {L : ℕ} (b : ℝ) (P : PMF (Fin L → Clause)) (N : Fin L → Clause) : ℝ :=
  narrativeInfo b P N / (L : ℝ)

/-- Definitional unfolding of `avgClauseInfo`. -/
lemma avgClauseInfo_def {L : ℕ} (b : ℝ) (P : PMF (Fin L → Clause)) (N : Fin L → Clause) :
    avgClauseInfo b P N = narrativeInfo b P N / (L : ℝ) := rfl

/-- Average information per character $I_N / \sum_i \mathrm{charLen}(N_i)$ of a narrative `N`
under `P`. Totalized to `0` when total character length is `0`; rate identities guard positive
character length. -/
def avgCharInfo {L : ℕ} (b : ℝ) (charLen : Clause → ℕ) (P : PMF (Fin L → Clause))
    (N : Fin L → Clause) : ℝ :=
  narrativeInfo b P N / (narrativeCharLength charLen N : ℝ)

/-- Definitional unfolding of `avgCharInfo`. -/
lemma avgCharInfo_def {L : ℕ} (b : ℝ) (charLen : Clause → ℕ) (P : PMF (Fin L → Clause))
    (N : Fin L → Clause) :
    avgCharInfo b charLen P N = narrativeInfo b P N / (narrativeCharLength charLen N : ℝ) := rfl

/-- Multiplying average per-clause information by positive narrative length `0 < L` recovers
total narrative information. -/
theorem avgClauseInfo_mul_length {L : ℕ} (hL : 0 < L) (b : ℝ) (P : PMF (Fin L → Clause))
    (N : Fin L → Clause) :
    avgClauseInfo b P N * (L : ℝ) = narrativeInfo b P N := by
  rw [avgClauseInfo_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hL.ne')]

/-- Product of per-character information rate and average clause character length equals
per-clause information rate when `0 < L` and `0 < narrativeCharLength charLen N`. -/
theorem avgCharInfo_mul_avgClauseCharLen {L : ℕ} (hL : 0 < L) (b : ℝ) (charLen : Clause → ℕ)
    (P : PMF (Fin L → Clause)) (N : Fin L → Clause)
    (hlen : 0 < narrativeCharLength charLen N) :
    avgCharInfo b charLen P N * ((narrativeCharLength charLen N : ℝ) / (L : ℝ)) =
      avgClauseInfo b P N := by
  rw [avgCharInfo_def, avgClauseInfo_def]
  have h1 : (narrativeCharLength charLen N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlen.ne'
  have h2 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  field_simp

end CumulativeAndRates

/-! ### 5. Non-degenerate intended-domain witness -/

section Witness

private def witnessInitWeights : Fin 3 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 3
  | 2 => 1 / 6

private lemma witnessInitWeights_nonneg (c : Fin 3) : 0 ≤ witnessInitWeights c := by
  fin_cases c <;> norm_num [witnessInitWeights]

private def witnessInitPMF : PMF (Fin 3) :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal (witnessInitWeights c)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ witnessInitWeights_nonneg c,
      Fin.sum_univ_three]
    norm_num [witnessInitWeights])

private def witnessStep1Weights (h : Fin 1 → Fin 3) : Fin 3 → ℝ :=
  if h 0 = 0 then
    fun c ↦ match c with
      | 0 => 1 / 4
      | 1 => 1 / 2
      | 2 => 1 / 4
  else
    fun c ↦ match c with
      | 0 => 1 / 2
      | 1 => 1 / 4
      | 2 => 1 / 4

private lemma witnessStep1Weights_nonneg (h : Fin 1 → Fin 3) (c : Fin 3) :
    0 ≤ witnessStep1Weights h c := by
  dsimp only [witnessStep1Weights]
  split_ifs <;> fin_cases c <;> norm_num

private def witnessStep1PMF (h : Fin 1 → Fin 3) : PMF (Fin 3) :=
  PMF.ofFintype (fun c ↦ ENNReal.ofReal (witnessStep1Weights h c)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ witnessStep1Weights_nonneg h c,
      Fin.sum_univ_three]
    dsimp only [witnessStep1Weights]
    split_ifs <;> norm_num)

private def witnessStepPMF : ∀ i : Fin 2, (Fin i.1 → Fin 3) → PMF (Fin 3)
  | 0, _ => witnessInitPMF
  | 1, h => witnessStep1PMF h

private def witnessNarrative : Fin 2 → Fin 3
  | 0 => 0
  | 1 => 0

/-- Explicit 2-clause (`L = 2`) autoregressive narrative model over `Fin 3` clauses with
non-uniform positive conditional probabilities, nonzero joint probability mass, strictly
positive conditional clause informations, and exact additive chain-rule decomposition. -/
theorem exists_nondegenerate_autoregressive_narrative :
    ∃ (stepPMF : ∀ i : Fin 2, (Fin i.1 → Fin 3) → PMF (Fin 3)) (N : Fin 2 → Fin 3),
      stepPMF 0 Fin.elim0 0 ≠ stepPMF 0 Fin.elim0 1 ∧
      stepPMF 1 (fun _ ↦ 0) 0 ≠ stepPMF 1 (fun _ ↦ 0) 1 ∧
      autoregressiveNarrativePMF stepPMF N ≠ 0 ∧
      (∀ i : Fin 2, 0 < clauseInfo 2 stepPMF N i) ∧
      narrativeInfo 2 (autoregressiveNarrativePMF stepPMF) N =
        ∑ i : Fin 2, clauseInfo 2 stepPMF N i := by
  refine ⟨witnessStepPMF, witnessNarrative, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hval := congrArg ENNReal.toReal heq
    simp [witnessStepPMF, witnessInitPMF, witnessInitWeights] at hval
  · intro heq
    have hval := congrArg ENNReal.toReal heq
    simp [witnessStepPMF, witnessStep1PMF, witnessStep1Weights] at hval
  · have hpos : ∀ i : Fin 2,
        witnessStepPMF i (prefixTuple witnessNarrative i) (witnessNarrative i) ≠ 0 := by
      intro i
      fin_cases i
      · simp [witnessStepPMF, witnessInitPMF, witnessInitWeights, witnessNarrative]
      · simp [witnessStepPMF, witnessStep1PMF, witnessStep1Weights, witnessNarrative, prefixTuple]
    exact (autoregressiveNarrativePMF_ne_zero_iff witnessStepPMF witnessNarrative).2 hpos
  · intro i
    fin_cases i
    · change 0 < clauseInfo 2 witnessStepPMF witnessNarrative 0
      rw [clauseInfo_def, probInfo_def]
      simp only [witnessStepPMF, witnessInitPMF, witnessInitWeights, witnessNarrative,
        PMF.ofFintype_apply, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.logb_inv,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    · change 0 < clauseInfo 2 witnessStepPMF witnessNarrative 1
      rw [clauseInfo_def, probInfo_def]
      simp only [witnessStepPMF, witnessStep1PMF, witnessStep1Weights, witnessNarrative,
        prefixTuple, ↓reduceIte, PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.logb_inv,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
  · have hpos : ∀ i : Fin 2,
        witnessStepPMF i (prefixTuple witnessNarrative i) (witnessNarrative i) ≠ 0 := by
      intro i
      fin_cases i
      · simp [witnessStepPMF, witnessInitPMF, witnessInitWeights, witnessNarrative]
      · simp [witnessStepPMF, witnessStep1PMF, witnessStep1Weights, witnessNarrative, prefixTuple]
    exact narrativeInfo_autoregressive_eq_sum (by norm_num : (1 : ℝ) < 2)
      witnessStepPMF witnessNarrative hpos

end Witness

end Papers.arxiv_2411_12728

end
