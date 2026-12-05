module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "Compact
   majority-minority districts almost never exist", arXiv:2408.05832,
   https://arxiv.org/abs/2408.05832. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2408_05832.GridGeometry

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.StochasticOrder

/-!
# Binomial Chernoff Bounds and Section 3 Asymptotics

Probabilistic concentration bounds and asymptotic parameter estimates for Alexeev-Mixon
(`arXiv:2408.05832v1`) under standard Lean axioms: two-sided Binomial Chernoff concentration,
stochastic domination of Binomial upper tails, Binomial hit-count laws and Chernoff bounds for
dilated uniform planar draws, and convergence to `0` of `section3FailureProb`.

## Main declarations

* `Papers.«arxiv-2408.05832».binomial_chernoff_two_sided`,
  `Papers.«arxiv-2408.05832».binomial_gt_prob_le_of_le_prob`,
  `Papers.«arxiv-2408.05832».binomial_dominated_chernoff_upper`.
* `Papers.«arxiv-2408.05832».hasLaw_ncard_hit_binomial`,
  `Papers.«arxiv-2408.05832».ncard_hit_gt_prob_le_exp_div_three`,
  `Papers.«arxiv-2408.05832».ncard_hit_censusBlock_gt_prob_le_exp_div_three`,
  `Papers.«arxiv-2408.05832».ncard_hit_unitPrecinct_gt_prob_le_exp_div_three`,
  `Papers.«arxiv-2408.05832».ncard_hit_lt_inner_precinct_prob_le_exp_div_three`.
* `Papers.«arxiv-2408.05832».section3PrecinctBound`,
  `Papers.«arxiv-2408.05832».section3FailureProb`,
  `Papers.«arxiv-2408.05832».tendsto_section3FailureProb_zero`.

## Source correspondence

* `main.tex` (`arXiv:2408.05832v1`): Section 3, lines 211-322.
-/

public section

namespace Papers.arxiv_2408_05832

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise Topology unitInterval

/-! ### 1. Binomial Chernoff Bounds and Stochastic Domination -/

/-- Two-sided multiplicative Chernoff bound for `Binomial(n, p)` random variables: for every
`δ ∈ (0, 1)`, `(1 - δ) n p ≤ X ≤ (1 + δ) n p` holds with probability at least
`1 - 2 exp(-δ^2 n p / 3)`. -/
theorem binomial_chernoff_two_sided {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {δ : ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.binomial n p) P)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - 2 * Real.exp (-δ ^ 2 * (n : ℝ) * (p : ℝ) / 3) ≤
      P.real {ω | (1 - δ) * ((n : ℝ) * (p : ℝ)) ≤ (X ω : ℝ) ∧
        (X ω : ℝ) ≤ (1 + δ) * ((n : ℝ) * (p : ℝ))} := by
  let E : Set ℕ := {k : ℕ | (1 - δ) * ((n : ℝ) * (p : ℝ)) ≤ (k : ℝ) ∧
    (k : ℝ) ≤ (1 + δ) * ((n : ℝ) * (p : ℝ))}
  have hmap : P.real (X ⁻¹' E) = (binomial n p).real E := by
    rw [measureReal_def, measureReal_def, ← hX.map_eq,
      Measure.map_apply_of_aemeasurable hX.aemeasurable .of_discrete]
  have hcompl : (binomial n p).real E = 1 - (binomial n p).real Eᶜ := by
    linarith [probReal_compl_eq_one_sub (μ := binomial n p) (s := E) .of_discrete]
  change 1 - 2 * Real.exp (-δ ^ 2 * (n : ℝ) * (p : ℝ) / 3) ≤ P.real (X ⁻¹' E)
  rw [hmap, hcompl]
  have hsub : Eᶜ ⊆ {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((p : ℝ) * n)} ∪
      {k : ℕ | (1 + δ) * ((p : ℝ) * n) ≤ (k : ℝ)} := fun k hk ↦ by
    change ¬ ((1 - δ) * ((n : ℝ) * (p : ℝ)) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ (1 + δ) * ((n : ℝ) * (p : ℝ))) at hk
    rw [not_and_or, not_le, not_le] at hk
    exact hk.elim (fun _ ↦ Or.inl (by change (k : ℝ) ≤ (1 - δ) * ((p : ℝ) * n); linarith))
      (fun _ ↦ Or.inr (by change (1 + δ) * ((p : ℝ) * n) ≤ (k : ℝ); linarith))
  have hunion := (measureReal_mono hsub).trans (measureReal_union_le (μ := binomial n p) _ _)
  have hnn : 0 ≤ (p : ℝ) * (n : ℝ) * δ ^ 2 :=
    mul_nonneg (mul_nonneg p.2.1 (Nat.cast_nonneg n)) (sq_nonneg δ)
  have hlo := (ProbabilityTheory.binomial_real_le_one_sub_mul_le_exp n p hδ.1.le).trans
    (Real.exp_le_exp.mpr (show -((p : ℝ) * n) * δ ^ 2 / 2 ≤ -δ ^ 2 * n * p / 3 by linarith))
  have hhi := (ProbabilityTheory.binomial_real_ge_one_add_mul_le_exp_div_three
    n p hδ.1.le hδ.2.le).trans (le_of_eq (show Real.exp (-((p : ℝ) * n) * δ ^ 2 / 3) =
      Real.exp (-δ ^ 2 * n * p / 3) by ring_nf))
  linarith

private lemma prob_gt_eq_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {r : unitInterval} (hX : HasLaw X (binomial n r) P) (x : ℝ) :
    P.real {ω | x < (X ω : ℝ)} = 1 - cdf ((binomial n r).map (Nat.cast : ℕ → ℝ)) x := by
  have hX' := (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) ((binomial n r).map (Nat.cast : ℕ → ℝ)) (binomial n r)).comp hX
  have hmap : P.real {ω | x < (X ω : ℝ)} =
      ((binomial n r).map (Nat.cast : ℕ → ℝ)).real (Ioi x) := by
    change (P ((Nat.cast ∘ X) ⁻¹' Ioi x)).toReal = _
    rw [← Measure.map_apply_of_aemeasurable hX'.aemeasurable measurableSet_Ioi, hX'.map_eq,
      measureReal_def]
  rw [hmap, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]

/-- Stochastic domination for Binomial upper tails under `p ≤ q`. -/
theorem binomial_gt_prob_le_of_le_prob {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {X : Ω → ℕ} {Y : Ω' → ℕ} {n : ℕ} {p q : unitInterval}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.binomial n p) P)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.binomial n q) Q) (hpq : p ≤ q) (x : ℝ) :
    P.real {ω | x < (X ω : ℝ)} ≤ Q.real {ω | x < (Y ω : ℝ)} := by
  rw [prob_gt_eq_one_sub_cdf hX x, prob_gt_eq_one_sub_cdf hY x]
  linarith [TauCeti.Probability.cdf_map_cast_binomial_le_of_le_prob n hpq x]

/-- Dominated upper-tail Binomial Chernoff bound for `X ~ Binomial(n, p)` with `p ≤ q`. -/
theorem binomial_dominated_chernoff_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p q : unitInterval} {δ : ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.binomial n p) P)
    (hpq : p ≤ q) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * ((n : ℝ) * (q : ℝ)) < (X ω : ℝ)} ≤
      Real.exp (-δ ^ 2 * (n : ℝ) * (q : ℝ) / 3) := by
  refine (binomial_gt_prob_le_of_le_prob hX (HasLaw.id (μ := binomial n q)) hpq
    ((1 + δ) * ((n : ℝ) * (q : ℝ)))).trans ?_
  have hsub : {k : ℕ | (1 + δ) * ((n : ℝ) * (q : ℝ)) < (k : ℝ)} ⊆
      {k : ℕ | (1 + δ) * ((q : ℝ) * n) ≤ (k : ℝ)} := fun k (hk : _ < _) ↦ by
    change (1 + δ) * ((q : ℝ) * n) ≤ (k : ℝ); linarith
  exact (measureReal_mono hsub).trans
    ((ProbabilityTheory.binomial_real_ge_one_add_mul_le_exp_div_three n q hδ0 hδ1).trans
      (le_of_eq (by ring_nf)))

/-- Upper-tail Binomial Chernoff bound against any nonnegative upper bound `μ_hi ≥ n p`. -/
theorem binomial_chernoff_upper_of_mean_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {μ_hi δ : ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.binomial n p) P)
    (hμ_nn : 0 ≤ μ_hi) (hμ_hi : (n : ℝ) * (p : ℝ) ≤ μ_hi) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * μ_hi < (X ω : ℝ)} ≤ Real.exp (-δ ^ 2 * μ_hi / 3) := by
  rcases le_or_gt (n : ℝ) μ_hi with hge | hlt
  · have hzero : P {ω | (1 + δ) * μ_hi < (X ω : ℝ)} = 0 := by
      refine measure_mono_null (fun ω (hω : (1 + δ) * μ_hi < (X ω : ℝ)) ↦ ?_)
        (ae_le_of_hasLaw_binomial hX)
      change ¬ X ω ≤ n; intro hXn; have hXr : (X ω : ℝ) ≤ n := Nat.cast_le.mpr hXn
      linarith [le_mul_of_one_le_left hμ_nn (by linarith : 1 ≤ 1 + δ)]
    simp [measureReal_def, hzero, Real.exp_nonneg]
  · have hn_real : (0 : ℝ) < n := hμ_nn.trans_lt hlt
    let q : unitInterval :=
      ⟨μ_hi / n, ⟨div_nonneg hμ_nn hn_real.le, (div_le_one hn_real).mpr hlt.le⟩⟩
    have hpq : p ≤ q := (le_div_iff₀' hn_real).mpr hμ_hi
    have hmul : (n : ℝ) * (q : ℝ) = μ_hi := mul_div_cancel₀ μ_hi hn_real.ne'
    have hstep := binomial_dominated_chernoff_upper hX hpq hδ0 hδ1
    have hexp : -δ ^ 2 * (n : ℝ) * (q : ℝ) / 3 = -δ ^ 2 * μ_hi / 3 := by
      linear_combination -(δ ^ 2 / 3) * hmul
    rwa [hmul, hexp] at hstep

/-- Lower-tail Binomial Chernoff bound against any lower bound `0 ≤ μ_lo ≤ n p`. -/
theorem binomial_chernoff_lower_of_le_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {p : unitInterval} {μ_lo δ : ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.binomial n p) P)
    (hμ_nn : 0 ≤ μ_lo) (hμ_lo : μ_lo ≤ (n : ℝ) * (p : ℝ)) (hδ0 : 0 ≤ δ) :
    P.real {ω | (X ω : ℝ) < (1 - δ) * μ_lo} ≤ Real.exp (-δ ^ 2 * μ_lo / 3) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rcases lt_or_ge δ 1 with hδ1 | hδ1
  · have hsub : {ω | (X ω : ℝ) < (1 - δ) * μ_lo} ⊆
        {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * n)} := fun ω (hω : _ < _) ↦ by
      change (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * n)
      linarith [mul_le_mul_of_nonneg_left hμ_lo (by linarith : 0 ≤ 1 - δ)]
    refine (measureReal_mono hsub).trans <|
      (ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hX hδ0).trans ?_
    have hnn : 0 ≤ δ ^ 2 * μ_lo := by positivity
    have hcmp := mul_le_mul_of_nonneg_left hμ_lo (sq_nonneg δ)
    exact Real.exp_le_exp.mpr (by linarith)
  · have hempty : {ω : Ω | (X ω : ℝ) < (1 - δ) * μ_lo} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hμ_nn).trans (Nat.cast_nonneg (X ω))
    simp [hempty, Real.exp_nonneg]

/-! ### 2. Scaled `pdf.IsUniform` Hit Laws and Concentration Bounds -/

/-- Planar Lebesgue area scales by `r ^ 2` under nonnegative dilation on `R2`. -/
theorem volume_smul_R2 {r : ℝ} (hr : 0 ≤ r) (S : Set R2) :
    volume (r • S) = ENNReal.ofReal (r ^ 2) * volume S := by
  rw [Measure.addHaar_smul_of_nonneg volume hr S, finrank_euclideanSpace_fin]

/-- Real-valued planar Lebesgue area scales by `r ^ 2` under nonnegative dilation on `R2`. -/
theorem volume_real_smul_R2 {r : ℝ} (hr : 0 ≤ r) (S : Set R2) :
    volume.real (r • S) = r ^ 2 * volume.real S := by
  rw [measureReal_def, measureReal_def, volume_smul_R2 hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg r)]

/-- Scaled intersection area ratio lies in `[0, 1]` when `0 < volume S < ∞` and `0 < r`. -/
theorem hit_prob_mem_unitInterval {S A : Set R2} {r : ℝ}
    (hS_pos : 0 < volume S) (hS_fin : volume S ≠ ∞) (hr : 0 < r) :
    volume.real (r • S ∩ A) / (r ^ 2 * volume.real S) ∈ Icc (0 : ℝ) 1 := by
  have hS_real_pos : 0 < volume.real S := ENNReal.toReal_pos hS_pos.ne' hS_fin
  have hrS_fin : volume (r • S) ≠ ∞ := by
    rw [volume_smul_R2 hr.le]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_fin
  exact ⟨by positivity, (div_le_one (by positivity)).mpr <|
    (measureReal_mono inter_subset_left hrS_fin).trans_eq (volume_real_smul_R2 hr.le S)⟩

private lemma cond_volume_real_preimage_smul {S A : Set R2} {r : ℝ}
    (hr : 0 < r) (hA : MeasurableSet A) :
    (ProbabilityTheory.cond volume S).real ((fun x : R2 ↦ r • x) ⁻¹' A) =
      volume.real (r • S ∩ A) / (r ^ 2 * volume.real S) := by
  let B : Set R2 := (fun x : R2 ↦ r • x) ⁻¹' A
  have himg : r • (S ∩ B) = r • S ∩ A := by
    ext y; exact ⟨by rintro ⟨x, ⟨hxS, hxA⟩, rfl⟩; exact ⟨⟨x, hxS, rfl⟩, hxA⟩,
      by rintro ⟨⟨x, hxS, rfl⟩, hyA⟩; exact ⟨x, ⟨hxS, hyA⟩, rfl⟩⟩
  have hcond : (ProbabilityTheory.cond volume S) B = volume (S ∩ B) / volume S := by
    rw [ProbabilityTheory.cond_apply' (hA.preimage (measurable_const_smul r)),
      ENNReal.div_eq_inv_mul]
  have hscale : volume.real (r • S ∩ A) = r ^ 2 * volume.real (S ∩ B) := by
    rw [← himg, volume_real_smul_R2 hr.le]
  rw [measureReal_def, hcond, ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, hscale,
    mul_div_mul_left _ _ (pow_ne_zero 2 hr.ne')]

private lemma sum_indicator_eq_ncard_hit {n : ℕ} (r : ℝ) (A : Set R2) (J : Set (Fin n))
    [Fintype J] (y : Fin n → R2) :
    ∑ i ∈ J.toFinset, ((fun x : R2 ↦ r • x) ⁻¹' A).indicator (1 : R2 → ℕ) (y i) =
      {i : Fin n | i ∈ J ∧ r • y i ∈ A}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole, Nat.cast_id]
  congr 1; ext i; simp

/-- Exact `Binomial(J.ncard, p_A)` law of the hit count of `J` in `A` under dilated independent
uniform draws on `S`. -/
theorem hasLaw_ncard_hit_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {S A : Set R2} {r : ℝ}
    (hS_pos : 0 < volume S) (hS_fin : volume S ≠ ∞) (hr : 0 < r) (hA : MeasurableSet A)
    {X : Fin n → Ω → R2} (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_unif : ∀ i : Fin n, MeasureTheory.pdf.IsUniform (X i) S P) (J : Set (Fin n)) :
    ProbabilityTheory.HasLaw (fun ω ↦ {i : Fin n | i ∈ J ∧ r • X i ω ∈ A}.ncard)
      (ProbabilityTheory.binomial J.ncard
        ⟨volume.real (r • S ∩ A) / (r ^ 2 * volume.real S),
          hit_prob_mem_unitInterval hS_pos hS_fin hr⟩) P := by
  classical
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume S) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hS_pos.ne' hS_fin
  let ι := {i : Fin n // i ∈ J.toFinset}
  let B : Set R2 := (fun x : R2 ↦ r • x) ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (measurable_const_smul r)
  let pA : unitInterval := ⟨volume.real (r • S ∩ A) / (r ^ 2 * volume.real S),
    hit_prob_mem_unitInterval hS_pos hS_fin hr⟩
  have hind_indep : iIndepFun (fun (j : ι) (ω : Ω) ↦ B.indicator (1 : R2 → ℕ) (X j.1 ω)) P :=
    (h_indep.precomp Subtype.val_injective).comp
      (fun _ : ι ↦ B.indicator (1 : R2 → ℕ)) (fun _ ↦ measurable_one.indicator hB)
  have hber (j : ι) : HasLaw (fun ω ↦ B.indicator (1 : R2 → ℕ) (X j.1 ω))
      (bernoulliMeasure (1 : ℕ) 0 pA) P := by
    have h1 := (hasLaw_indicator_one_bernoulliMeasure (M := ℕ)
      (P := ProbabilityTheory.cond volume S) hB.nullMeasurableSet).comp (h_unif j.1)
    have hp_eq : (⟨(ProbabilityTheory.cond volume S).real B,
        ⟨measureReal_nonneg, measureReal_le_one⟩⟩ : unitInterval) = pA :=
      Subtype.ext (cond_volume_real_preimage_smul hr hA)
    simpa [Function.comp_def, hp_eq] using h1
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind_indep hber
  rw [Fintype.card_coe J.toFinset, ← Set.ncard_eq_toFinset_card'] at hsum
  refine hsum.congr (ae_of_all P fun ω ↦ ?_)
  dsimp only; rw [← sum_indicator_eq_ncard_hit r A J (fun i ↦ X i ω)]
  exact (Finset.sum_attach J.toFinset (fun i ↦ B.indicator (1 : R2 → ℕ) (X i ω))).symm

/-- Almost-everywhere measurability of `ω ↦ {i : Fin n | i ∈ J ∧ r • X i ω ∈ A}.ncard`. -/
theorem aemeasurable_ncard_hit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {A : Set R2} (r : ℝ) (hA : MeasurableSet A)
    {X : Fin n → Ω → R2} (J : Set (Fin n)) (hX : ∀ i ∈ J, AEMeasurable (X i) P) :
    AEMeasurable (fun ω ↦ {i : Fin n | i ∈ J ∧ r • X i ω ∈ A}.ncard) P := by
  classical
  have hB : MeasurableSet ((fun x : R2 ↦ r • x) ⁻¹' A) := hA.preimage (measurable_const_smul r)
  have hsum_ae : AEMeasurable
      (fun ω ↦ ∑ i ∈ J.toFinset, ((fun x : R2 ↦ r • x) ⁻¹' A).indicator (1 : R2 → ℕ) (X i ω)) P :=
    Finset.aemeasurable_fun_sum J.toFinset fun i hi ↦
      (measurable_one.indicator hB).comp_aemeasurable (hX i (Set.mem_toFinset.mp hi))
  exact hsum_ae.congr (ae_of_all P fun ω ↦ sum_indicator_eq_ncard_hit r A J (fun i ↦ X i ω))

/-- Null-measurability of `{ω | c < ({i : Fin n | i ∈ J ∧ r • X i ω ∈ A}.ncard : ℝ)}`. -/
theorem nullMeasurableSet_ncard_hit_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {A : Set R2} (r c : ℝ) (hA : MeasurableSet A)
    {X : Fin n → Ω → R2} (J : Set (Fin n)) (hX : ∀ i ∈ J, AEMeasurable (X i) P) :
    NullMeasurableSet {ω | c < ({i : Fin n | i ∈ J ∧ r • X i ω ∈ A}.ncard : ℝ)} P :=
  (aemeasurable_ncard_hit r hA J hX).nullMeasurable
    (measurableSet_Ioi.preimage (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))))

/-- Null-measurability of `{ω | ({i : Fin n | i ∈ J ∧ r • X i ω ∈ A}.ncard : ℝ) < c}`. -/
theorem nullMeasurableSet_ncard_hit_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {A : Set R2} (r c : ℝ) (hA : MeasurableSet A)
    {X : Fin n → Ω → R2} (J : Set (Fin n)) (hX : ∀ i ∈ J, AEMeasurable (X i) P) :
    NullMeasurableSet {ω | ({i : Fin n | i ∈ J ∧ r • X i ω ∈ A}.ncard : ℝ) < c} P :=
  (aemeasurable_ncard_hit r hA J hX).nullMeasurable
    (measurableSet_Iio.preimage (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))))

/-- Dominated upper-tail hit-count Chernoff bound for finite-measure Borel sets `A : Set R2`. -/
theorem ncard_hit_gt_prob_le_exp_div_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {S A : Set R2} {r μ_hi δ : ℝ}
    (hS_pos : 0 < volume S) (hS_fin : volume S ≠ ∞) (hr : 0 < r)
    (hA : MeasurableSet A) (hA_fin : volume A ≠ ∞)
    {X : Fin n → Ω → R2} (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_unif : ∀ i : Fin n, MeasureTheory.pdf.IsUniform (X i) S P) (J : Set (Fin n))
    (hμ_nn : 0 ≤ μ_hi) (hμ_hi : (J.ncard : ℝ) * (volume.real A / (r ^ 2 * volume.real S)) ≤ μ_hi)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * μ_hi < ({i : Fin n | i ∈ J ∧ r • X i ω ∈ A}.ncard : ℝ)} ≤
      Real.exp (-δ ^ 2 * μ_hi / 3) := by
  have hdiv : volume.real (r • S ∩ A) / (r ^ 2 * volume.real S) ≤
      volume.real A / (r ^ 2 * volume.real S) :=
    div_le_div_of_nonneg_right (measureReal_mono inter_subset_right hA_fin) (by positivity)
  exact binomial_chernoff_upper_of_mean_le
    (hasLaw_ncard_hit_binomial hS_pos hS_fin hr hA h_indep h_unif J) hμ_nn
    ((mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)).trans hμ_hi) hδ0 hδ1

/-- Dominated upper-tail hit-count Chernoff bound on a `1 / k`-side `censusBlock k b` (`k > 0`). -/
theorem ncard_hit_censusBlock_gt_prob_le_exp_div_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n k : ℕ} {S : Set R2} {r μ_hi δ : ℝ}
    (hS_pos : 0 < volume S) (hS_fin : volume S ≠ ∞) (hr : 0 < r) (hk : 0 < k) (b : ℤ × ℤ)
    {X : Fin n → Ω → R2} (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_unif : ∀ i : Fin n, MeasureTheory.pdf.IsUniform (X i) S P) (J : Set (Fin n))
    (hμ_nn : 0 ≤ μ_hi)
    (hμ_hi : (J.ncard : ℝ) * (1 / ((k : ℝ) ^ 2 * r ^ 2 * volume.real S)) ≤ μ_hi)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * μ_hi <
        ({i : Fin n | i ∈ J ∧ r • X i ω ∈ censusBlock k b}.ncard : ℝ)} ≤
      Real.exp (-δ ^ 2 * μ_hi / 3) := by
  have hvol := volume_censusBlock hk b
  refine ncard_hit_gt_prob_le_exp_div_three hS_pos hS_fin hr (measurableSet_censusBlock k b)
    (hvol ▸ ENNReal.ofReal_ne_top) h_indep h_unif J hμ_nn ?_ hδ0 hδ1
  have hvreal : volume.real (censusBlock k b) = 1 / (k : ℝ) ^ 2 := by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity), inv_pow, one_div]
  rwa [hvreal, show (1 / (k : ℝ) ^ 2) / (r ^ 2 * volume.real S) =
    1 / ((k : ℝ) ^ 2 * r ^ 2 * volume.real S) by ring]

/-- Dominated upper-tail hit-count Chernoff bound on a half-open `unitPrecinct p`. -/
theorem ncard_hit_unitPrecinct_gt_prob_le_exp_div_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {S : Set R2} {r μ_hi δ : ℝ}
    (hS_pos : 0 < volume S) (hS_fin : volume S ≠ ∞) (hr : 0 < r) (p : ℤ × ℤ)
    {X : Fin n → Ω → R2} (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_unif : ∀ i : Fin n, MeasureTheory.pdf.IsUniform (X i) S P) (J : Set (Fin n))
    (hμ_nn : 0 ≤ μ_hi) (hμ_hi : (J.ncard : ℝ) * (1 / (r ^ 2 * volume.real S)) ≤ μ_hi)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * μ_hi <
        ({i : Fin n | i ∈ J ∧ r • X i ω ∈ unitPrecinct p}.ncard : ℝ)} ≤
      Real.exp (-δ ^ 2 * μ_hi / 3) := by
  have hvol := volume_unitPrecinct p
  refine ncard_hit_gt_prob_le_exp_div_three hS_pos hS_fin hr (measurableSet_unitPrecinct p)
    (hvol ▸ ENNReal.one_ne_top) h_indep h_unif J hμ_nn ?_ hδ0 hδ1
  simpa [measureReal_def, hvol] using hμ_hi

/-- Lower-tail hit-count Chernoff bound on any inner precinct (`unitPrecinctInterior p ⊆ r • S`). -/
theorem ncard_hit_lt_inner_precinct_prob_le_exp_div_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {S : Set R2} {r μ_lo δ : ℝ}
    (hS_pos : 0 < volume S) (hS_fin : volume S ≠ ∞) (hr : 0 < r)
    {p : ℤ × ℤ} (hp_inner : unitPrecinctInterior p ⊆ r • S)
    {X : Fin n → Ω → R2} (h_indep : ProbabilityTheory.iIndepFun X P)
    (h_unif : ∀ i : Fin n, MeasureTheory.pdf.IsUniform (X i) S P) (J : Set (Fin n))
    (hμ_nn : 0 ≤ μ_lo) (hμ_lo : μ_lo ≤ (J.ncard : ℝ) * (1 / (r ^ 2 * volume.real S)))
    (hδ0 : 0 ≤ δ) :
    P.real {ω | ({i : Fin n | i ∈ J ∧ r • X i ω ∈ unitPrecinct p}.ncard : ℝ) < (1 - δ) * μ_lo} ≤
      Real.exp (-δ ^ 2 * μ_lo / 3) := by
  have hlo : (1 : ℝ≥0∞) ≤ volume (r • S ∩ unitPrecinct p) :=
    (volume_unitPrecinctInterior p).symm.trans_le
      (measure_mono (subset_inter hp_inner (unitPrecinctInterior_subset_unitPrecinct p)))
  have hhi : volume (r • S ∩ unitPrecinct p) ≤ 1 :=
    (measure_mono inter_subset_right).trans_eq (volume_unitPrecinct p)
  have hvol : volume.real (r • S ∩ unitPrecinct p) = 1 := by
    rw [measureReal_def, le_antisymm hhi hlo, ENNReal.toReal_one]
  exact binomial_chernoff_lower_of_le_mean
    (hasLaw_ncard_hit_binomial hS_pos hS_fin hr (measurableSet_unitPrecinct p) h_indep h_unif J)
    hμ_nn (by simpa [hvol] using hμ_lo) hδ0

/-! ### 3. Section 3 Failure Probability, Asymptotics, and Parameter Algebra -/

/-- Precinct count upper bound `n / log^4 n + 4 √(4 π n / (κ log^4 n))` in Section 3. -/
noncomputable def section3PrecinctBound (κ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / Real.log n ^ 4 + 4 * Real.sqrt (4 * Real.pi * n / (κ * Real.log n ^ 4))

/-- Unapplied definitional equation for `section3PrecinctBound`. -/
theorem section3PrecinctBound_def (κ : ℝ) : section3PrecinctBound κ = fun n : ℕ ↦
    (n : ℝ) / Real.log n ^ 4 + 4 * Real.sqrt (4 * Real.pi * n / (κ * Real.log n ^ 4)) := by rfl

@[simp] theorem section3PrecinctBound_apply (κ : ℝ) (n : ℕ) : section3PrecinctBound κ n =
    (n : ℝ) / Real.log n ^ 4 + 4 * Real.sqrt (4 * Real.pi * n / (κ * Real.log n ^ 4)) := by rfl

/-- Explicit union-bound upper estimate for the Section 3 failure probability. -/
noncomputable def section3FailureProb (κ α : ℝ) (n : ℕ) : ℝ :=
  section3PrecinctBound κ n * (Real.log n ^ 3 / 12) * (2 / n) +
    section3PrecinctBound κ n * (2 * Real.exp (-(α / 3) * Real.log n ^ 2)) +
    ((n : ℝ) / Real.log n ^ 4) * (2 * Real.exp (-(1 / 6) * Real.log n ^ 2))

/-- Unapplied definitional equation for `section3FailureProb`. -/
theorem section3FailureProb_def (κ α : ℝ) : section3FailureProb κ α = fun n : ℕ ↦
    section3PrecinctBound κ n * (Real.log n ^ 3 / 12) * (2 / n) +
      section3PrecinctBound κ n * (2 * Real.exp (-(α / 3) * Real.log n ^ 2)) +
      ((n : ℝ) / Real.log n ^ 4) * (2 * Real.exp (-(1 / 6) * Real.log n ^ 2)) := by rfl

@[simp] theorem section3FailureProb_apply (κ α : ℝ) (n : ℕ) : section3FailureProb κ α n =
    section3PrecinctBound κ n * (Real.log n ^ 3 / 12) * (2 / n) +
      section3PrecinctBound κ n * (2 * Real.exp (-(α / 3) * Real.log n ^ 2)) +
      ((n : ℝ) / Real.log n ^ 4) * (2 * Real.exp (-(1 / 6) * Real.log n ^ 2)) := by rfl

private lemma tendsto_log_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_div_sqrt_zero :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun n : ℕ ↦ 4 * Real.exp (-(Real.log (n : ℝ) / 4)))
      Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (tendsto_log_natCast_atTop.atTop_div_const (r := 4) (by norm_num)))).const_mul 4
  refine squeeze_zero' ?_ ?_ hexp
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Real.sqrt_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set s : ℝ := Real.log (n : ℝ) / 4
    have hlog_le : Real.log (n : ℝ) ≤ 4 * Real.exp s := by
      have : Real.log (n : ℝ) = 4 * s := by dsimp [s]; ring
      linarith [Real.add_one_le_exp s]
    have hsqrt_eq : Real.sqrt (n : ℝ) = Real.exp (2 * s) := by
      have hn_eq : (n : ℝ) = (Real.exp (2 * s)) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_log hn_pos]; congr 1; dsimp [s]; ring
      rw [hn_eq, Real.sqrt_sq (Real.exp_nonneg _)]
    rw [hsqrt_eq]
    refine (div_le_div_of_nonneg_right hlog_le (Real.exp_nonneg _)).trans_eq ?_
    rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring

private lemma tendsto_le_const_mul_exp_neg_log_sq {f : ℕ → ℝ} {K c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ f n ∧ f n ≤ K * (n : ℝ) * Real.exp (-c * Real.log n ^ 2)) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hbase : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c * Real.log n ^ 2))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (1 : ℝ)))
    filter_upwards [tendsto_log_natCast_atTop.eventually_ge_atTop (max 1 (2 / c)),
      Filter.eventually_ge_atTop (1 : ℕ)] with n hlog hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one
      ((le_max_left _ _).trans hlog)
    have hc_log : 2 ≤ c * Real.log (n : ℝ) := (div_le_iff₀' hc).mp ((le_max_right _ _).trans hlog)
    have hsq : 2 * Real.log (n : ℝ) ≤ c * Real.log (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hc_log hlog_pos.le
      linarith [show c * Real.log (n : ℝ) * Real.log (n : ℝ) = c * Real.log (n : ℝ) ^ 2 by ring]
    have hexp : Real.exp (-c * Real.log (n : ℝ) ^ 2) ≤ (1 / (n : ℝ)) ^ 2 := by
      calc Real.exp (-c * Real.log (n : ℝ) ^ 2)
          ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-Real.log (n : ℝ))) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ = (1 / (n : ℝ)) ^ 2 := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
    exact (mul_le_mul_of_nonneg_left hexp hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
  have hmaj : Filter.Tendsto (fun n : ℕ ↦ K * ((n : ℝ) * Real.exp (-c * Real.log n ^ 2)))
      Filter.atTop (nhds 0) := by simpa only [mul_zero] using hbase.const_mul K
  exact squeeze_zero' (hf.mono fun _ h ↦ h.1) (hf.mono fun _ h ↦ h.2.trans_eq (mul_assoc _ _ _))
    hmaj

/-- For any fixed `κ > 0` and `α > 0`, `section3FailureProb κ α n → 0` as `n → ∞`. -/
theorem tendsto_section3FailureProb_zero {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) :
    Filter.Tendsto (section3FailureProb κ α) Filter.atTop (nhds 0) := by
  have h1a : Filter.Tendsto (fun n : ℕ ↦ (1 / 6 : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_natCast_atTop
  have hterm1 : Filter.Tendsto
      (fun n : ℕ ↦ section3PrecinctBound κ n * (Real.log n ^ 3 / 12) * (2 / n))
      Filter.atTop (nhds 0) := by
    let C : ℝ := (2 / 3) * Real.sqrt (4 * Real.pi / κ)
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ (1 / 6 : ℝ) / Real.log (n : ℝ) + C * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)))
        Filter.atTop (nhds 0) := by simpa using h1a.add (tendsto_log_div_sqrt_zero.const_mul C)
    refine hlim.congr' ?_
    filter_upwards [tendsto_log_natCast_atTop.eventually_gt_atTop 0,
      Filter.eventually_ge_atTop (1 : ℕ)] with n hlog hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hsqrt_split : Real.sqrt (4 * Real.pi * n / (κ * Real.log n ^ 4)) =
        Real.sqrt (4 * Real.pi / κ) * Real.sqrt n / Real.log n ^ 2 := by
      rw [show 4 * Real.pi * n / (κ * Real.log n ^ 4) =
          ((4 * Real.pi / κ) * n) / (Real.log n ^ 2) ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hpart1 : ((n : ℝ) / Real.log n ^ 4) * (Real.log n ^ 3 / 12) * (2 / n) =
        (1 / 6 : ℝ) / Real.log n := by field_simp [hlog.ne', hn_pos.ne']; ring
    have hpart2 : 4 * (Real.sqrt (4 * Real.pi / κ) * Real.sqrt n / Real.log n ^ 2) *
        (Real.log n ^ 3 / 12) * (2 / n) = C * (Real.log n / Real.sqrt n) := by
      dsimp [C]
      conv_lhs => rw [show (2 / (n : ℝ)) = 2 / (Real.sqrt n * Real.sqrt n) by
        rw [Real.mul_self_sqrt hn_pos.le]]
      field_simp [hlog.ne', hsqrt_ne]; ring
    rw [section3PrecinctBound_apply, add_mul, add_mul, hsqrt_split, hpart1, hpart2]
  have hpb_le : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ section3PrecinctBound κ n ∧
      section3PrecinctBound κ n ≤ (1 + 4 * Real.sqrt (4 * Real.pi / κ)) * (n : ℝ) := by
    filter_upwards [tendsto_log_natCast_atTop.eventually_ge_atTop 1,
      Filter.eventually_ge_atTop (1 : ℕ)] with n hlog hn1
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hdiv1 : (n : ℝ) / Real.log n ^ 4 ≤ n := div_le_self (by positivity) (one_le_pow₀ hlog)
    have hle1 : 4 * Real.pi * n / (κ * Real.log n ^ 4) ≤ (4 * Real.pi / κ) * n ^ 2 := by
      calc 4 * Real.pi * n / (κ * Real.log n ^ 4)
          = (4 * Real.pi / κ) * (n / Real.log n ^ 4) := by ring
        _ ≤ (4 * Real.pi / κ) * n := by gcongr
        _ ≤ (4 * Real.pi / κ) * n ^ 2 := by gcongr; nlinarith
    have hdiv2 := (Real.sqrt_le_sqrt hle1).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] :
        Real.sqrt ((4 * Real.pi / κ) * n ^ 2) = Real.sqrt (4 * Real.pi / κ) * n)
    rw [section3PrecinctBound_apply]; exact ⟨by positivity, by linarith⟩
  have hterm2 := tendsto_le_const_mul_exp_neg_log_sq
    (f := fun n ↦ section3PrecinctBound κ n * (2 * Real.exp (-(α / 3) * Real.log n ^ 2)))
    (K := 2 * (1 + 4 * Real.sqrt (4 * Real.pi / κ))) (by positivity : 0 < α / 3) <|
      hpb_le.mono fun n hn ↦ ⟨mul_nonneg hn.1 (by positivity),
        (mul_le_mul_of_nonneg_right hn.2 (by positivity)).trans_eq (by ring)⟩
  have hterm3 := tendsto_le_const_mul_exp_neg_log_sq
    (f := fun n ↦ ((n : ℝ) / Real.log n ^ 4) * (2 * Real.exp (-(1 / 6) * Real.log n ^ 2)))
    (K := 2) (by norm_num : (0 : ℝ) < 1 / 6) <|
      (tendsto_log_natCast_atTop.eventually_ge_atTop 1).mono fun n hlog ↦
        ⟨by positivity, (mul_le_mul_of_nonneg_right
          (div_le_self (by positivity) (one_le_pow₀ hlog)) (by positivity)).trans_eq (by ring)⟩
  rw [section3FailureProb_def]; simpa using (hterm1.add hterm2).add hterm3

/-- Census-block subdivision parameter `k = ⌊√(log^3 n / 12)⌋₊` from Section 3. -/
noncomputable def section3Subdivision (n : ℕ) : ℕ := ⌊Real.sqrt (Real.log n ^ 3 / 12)⌋₊

/-- Unapplied definitional equation for `section3Subdivision`. -/
theorem section3Subdivision_def :
    section3Subdivision = fun n : ℕ ↦ ⌊Real.sqrt (Real.log n ^ 3 / 12)⌋₊ := by rfl

@[simp] theorem section3Subdivision_apply (n : ℕ) :
    section3Subdivision n = ⌊Real.sqrt (Real.log n ^ 3 / 12)⌋₊ := by rfl

/-- Bounds `2 ≤ section3Subdivision n` and `log^3 n / 48 ≤ k^2 ≤ log^3 n / 12` when `4 ≤ log n`. -/
theorem section3Subdivision_bounds {n : ℕ} (hlog : 4 ≤ Real.log (n : ℝ)) :
    2 ≤ section3Subdivision n ∧ Real.log (n : ℝ) ^ 3 / 48 ≤ (section3Subdivision n : ℝ) ^ 2 ∧
      (section3Subdivision n : ℝ) ^ 2 ≤ Real.log (n : ℝ) ^ 3 / 12 := by
  set x : ℝ := Real.sqrt (Real.log (n : ℝ) ^ 3 / 12)
  have hx_sq : x ^ 2 = Real.log (n : ℝ) ^ 3 / 12 := Real.sq_sqrt (by positivity)
  have h64 := (by norm_num : (64 : ℝ) = 4 ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) hlog 3)
  have hx_ge2 : 2 ≤ x := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  rw [section3Subdivision_apply]
  have hk_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hx_half : x / 2 ≤ (⌊x⌋₊ : ℝ) := by linarith [(Nat.sub_one_lt_floor x).le]
  exact ⟨Nat.le_floor hx_ge2,
    (by linear_combination -hx_sq / 4 : Real.log (n : ℝ) ^ 3 / 48 = (x / 2) ^ 2).trans_le
      (pow_le_pow_left₀ (by positivity) hx_half 2),
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 2).trans_eq hx_sq⟩

/-- Majority-surplus algebraic identity for Section 3 (`L ≠ 0`). -/
theorem section3_majority_surplus_eq {α L : ℝ} (hL : L ≠ 0) :
    (1 - 1 / L) * (1 - α) * L ^ 4 - (1 + 1 / L) * α * L ^ 4 =
      (1 - 2 * α) * L ^ 4 - L ^ 3 := by field_simp [hL]; ring

/-- Census-block Chernoff tail bound `exp(-(1 / 2)^2 μ / 3) ≤ 2 / n` when `12 log n ≤ μ`. -/
theorem exp_censusBlock_chernoff_le_two_div {n : ℕ} {μ : ℝ} (hn : 1 ≤ n)
    (hμ : 12 * Real.log (n : ℝ) ≤ μ) :
    Real.exp (-(1 / 2 : ℝ) ^ 2 * μ / 3) ≤ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc Real.exp (-(1 / 2 : ℝ) ^ 2 * μ / 3)
      ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
    _ ≤ 2 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hn_pos.le

/-- Inner-precinct majority Chernoff tail bound when `log n ≠ 0` and `α ≤ 1 / 2`. -/
theorem exp_inner_precinct_chernoff_le {α : ℝ} {n : ℕ} (hα : α ≤ 1 / 2)
    (hlog : Real.log (n : ℝ) ≠ 0) :
    Real.exp (-(1 / Real.log (n : ℝ)) ^ 2 * ((1 - α) * Real.log (n : ℝ) ^ 4) / 3) ≤
      Real.exp (-(1 / 6 : ℝ) * Real.log (n : ℝ) ^ 2) := by
  refine Real.exp_le_exp.mpr ?_
  rw [show -(1 / Real.log (n : ℝ)) ^ 2 * ((1 - α) * Real.log (n : ℝ) ^ 4) / 3 =
    -((1 - α) / 3) * Real.log (n : ℝ) ^ 2 by field_simp [hlog]]
  nlinarith [sq_nonneg (Real.log (n : ℝ))]

end Papers.arxiv_2408_05832
