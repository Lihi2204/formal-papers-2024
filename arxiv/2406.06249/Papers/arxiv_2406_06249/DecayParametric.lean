module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Jansen, Jan Philipp Neumann,
   "Hierarchical Cubes: Gibbs Measures and Decay of Correlations", arXiv:2406.06249,
   https://arxiv.org/abs/2406.06249v1, DOI: https://doi.org/10.1007/s10955-024-03375-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06249.ParametricPhaseTransition

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Parametric Decorrelation Theorem and Stretched-Exponential Decay at Criticality

Logarithmic correlation-factor asymptotics, the parametric pair-decorrelation theorem
(`thm:decay-hom-parametric`), supremal-rate gas-phase exponential decorrelation with vanishing
prefactor `paramDecorrConst`, and critical stretched-exponential decorrelation bounds
`|Cov| ≤ C'_j exp (-J * D(B, B')^α)` with `C'_j → 1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_06249.effActivity_originCube_le_homCorrFactor`,
  `Papers.arxiv_2406_06249.homCorrFactor_paramActivity_pos`,
  `Papers.arxiv_2406_06249.tendsto_log_homCorrFactor_paramActivity`: positivity and precise
  logarithmic asymptotics of `homCorrFactor (paramActivity d μ J α) j`.
* `Papers.arxiv_2406_06249.decay_hom_parametric`: parametric homogeneous pair-decorrelation
  theorem (`thm:decay-hom-parametric`).
* `Papers.arxiv_2406_06249.paramDecorrConst`,
  `Papers.arxiv_2406_06249.abs_cov_le_paramDecorrConst_mul_exp`,
  `Papers.arxiv_2406_06249.tendsto_paramDecorrConst_zero`: supremal-rate gas-phase
  exponential decorrelation bound with vanishing prefactor.
* `Papers.arxiv_2406_06249.paramCritDecorrConst`,
  `Papers.arxiv_2406_06249.tendsto_paramCritDecorrConst_one`,
  `Papers.arxiv_2406_06249.abs_cov_le_paramCritDecorrConst_mul_exp`,
  `Papers.arxiv_2406_06249.stretched_exp_decorrelation_parametric`: critical
  stretched-exponential decay and combined gas/critical decorrelation bounds.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249v1`), Sections 2.3 (`\label{thm:decay-hom-parametric}` and
gas/critical stretched-exponential decorrelation bounds) and 3.3 (proof of
`\ref{thm:decay-hom-parametric}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section ParametricDecayAndStretchedExponential

section
variable {d : ℕ} [NeZero d]

/-- The effective activity at scale `j` never exceeds `homCorrFactor z j`. -/
theorem effActivity_originCube_le_homCorrFactor (z : HierCube d → ℝ≥0) (j : ℤ) :
    (effActivity z (originCube d j) : ℝ≥0∞) ≤ homCorrFactor z j := by
  rw [← ENNReal.add_le_add_iff_left ENNReal.one_ne_top, one_add_homCorrFactor]
  calc 1 + (effActivity z (originCube d j) : ℝ≥0∞)
      = 1 + (effActivity z (originCube d (j + (0 : ℕ))) : ℝ≥0∞) := by simp
    _ ≤ 1 + ∑' k : ℕ, (effActivity z (originCube d (j + (k : ℤ))) : ℝ≥0∞) := by
        gcongr
        exact le_tsum (fun k : ℕ ↦ (effActivity z (originCube d (j + (k : ℤ))) : ℝ≥0∞)) 0
    _ ≤ ∏' k : ℕ, (1 + (effActivity z (originCube d (j + (k : ℤ))) : ℝ≥0∞)) :=
        one_add_tsum_le_tprod_one_add _

/-- Whenever `paramActivity d μ J α` admits a Gibbs measure, `(homCorrFactor _ j).toReal` is
strictly positive for every `j : ℤ`. -/
theorem homCorrFactor_paramActivity_pos {μ J α : ℝ}
    (hG : (gibbsMeasures (paramActivity d μ J α)).Nonempty) (j : ℤ) :
    0 < (homCorrFactor (paramActivity d μ J α) j).toReal := by
  let z := paramActivity d μ J α
  have hsum : Summable (fun k : ℕ ↦ effActivity z (originCube d (k : ℤ))) :=
    ((gibbsMeasures_nonempty_iff_of_isHomogeneous (isHomogeneous_paramActivity d μ J α)).1 hG).2
  have hlt_top : homCorrFactor z j < ⊤ :=
    homCorrFactor_lt_top_of_summable (isHomogeneous_paramActivity d μ J α) hsum j
  let k : ℕ := (-j).toNat
  let m : ℤ := j + (k : ℤ)
  have hm0 : 0 ≤ m := by dsimp [m, k]; omega
  have heff_pos : (0 : ℝ) < (effActivity z (originCube d m) : ℝ) := by
    rw [effActivity_originCube_eq_mul_exp_neg_partialPressure
        (isHomogeneous_paramActivity d μ J α) (partitionFn_paramActivity_lt_top μ J α _),
      coe_paramActivity_of_nonneg μ J α (by simpa using hm0)]
    exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have heff_le_R : (effActivity z (originCube d m) : ℝ≥0∞) ≤ homCorrFactor z j := by
    rw [← ENNReal.add_le_add_iff_left ENNReal.one_ne_top, one_add_homCorrFactor]
    calc 1 + (effActivity z (originCube d m) : ℝ≥0∞)
        ≤ 1 + ∑' n : ℕ, (effActivity z (originCube d (j + (n : ℤ))) : ℝ≥0∞) := by
          gcongr
          exact le_tsum (fun n : ℕ ↦ (effActivity z (originCube d (j + (n : ℤ))) : ℝ≥0∞)) k
      _ ≤ ∏' n : ℕ, (1 + (effActivity z (originCube d (j + (n : ℤ))) : ℝ≥0∞)) :=
          one_add_tsum_le_tprod_one_add _
  have hpos_enn : 0 < homCorrFactor z j := by
    have h0 : (0 : ℝ≥0∞) < (effActivity z (originCube d m) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pos]; exact heff_pos
    exact h0.trans_le heff_le_R
  exact ENNReal.toReal_pos hpos_enn.ne' hlt_top.ne

/-- Precise logarithmic correlation-factor asymptotics for `paramActivity` with `J > 0` and
`α ∈ (0, 1)`. -/
theorem tendsto_log_homCorrFactor_paramActivity {μ J α : ℝ} {P : Measure (Set (HierCube d))}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hP : IsGibbsMeasure (paramActivity d μ J α) P) (hJ : 0 < J) :
    Filter.Tendsto
      (fun j : ℤ ↦ Real.log (homCorrFactor (paramActivity d μ J α) j).toReal +
        (2 : ℝ) ^ ((d : ℤ) * j) * (paramPressure d μ J α - μ) +
        (2 : ℝ) ^ (α * (d : ℝ) * (j : ℝ)) * J)
      Filter.atTop (nhds 0) := by
  let z := paramActivity d μ J α
  let p := paramPressure d μ J α
  have hz : IsHomogeneous z := isHomogeneous_paramActivity d μ J α
  have hG : (gibbsMeasures z).Nonempty := ⟨P, mem_gibbsMeasures.2 hP⟩
  have hsum : Summable (fun k : ℕ ↦ effActivity z (originCube d (k : ℤ))) :=
    ((gibbsMeasures_nonempty_iff_of_isHomogeneous hz).1 hG).2
  have hp_sub : 0 ≤ p - μ := sub_nonneg.2 (le_paramPressure μ J hα)
  let u : ℤ → ℝ := fun j ↦ (2 : ℝ) ^ ((d : ℤ) * j) * (p - partialPressure z (j - 1))
  have htend_u : Tendsto u atTop (nhds 0) := by
    have ht := tendsto_scale_mul_pressure_sub_partialPressure
      (summable_neg_scales_paramActivity μ J α) hsum
    rwa [← paramPressure_def (d := d) μ J α] at ht
  have htend_R : Tendsto (fun j : ℤ ↦ (homCorrFactor z j).toReal) atTop (nhds 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_homCorrFactor_zero hz hsum)
    rwa [ENNReal.toReal_zero] at ht
  let b : ℝ := (2 : ℝ) ^ (α * (d : ℝ))
  have hb : 1 < b := Real.one_lt_rpow one_lt_two (mul_pos hα.1 (Nat.cast_pos.2 (NeZero.pos d)))
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hbj_eq : ∀ j : ℤ, b ^ j = (2 : ℝ) ^ (α * (d : ℝ) * (j : ℝ)) := fun j ↦ by
    dsimp only [b]; rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]
  have heff_mul_eq : ∀ j : ℤ, 0 ≤ j →
      (effActivity z (originCube d j) : ℝ) * Real.exp ((2 : ℝ) ^ ((d : ℤ) * j) * (p - μ)) =
        Real.exp (u j - J * b ^ j) := fun j hj0 ↦ by
    rw [effActivity_originCube_eq_mul_exp_neg_partialPressure hz
        (partitionFn_paramActivity_lt_top μ J α _),
      coe_paramActivity_of_nonneg μ J α (by simpa using hj0),
      originCube_scale, mul_assoc, ← Real.exp_add, ← Real.exp_add, hbj_eq]
    congr 1; dsimp only [u]; ring
  have htend_inv : Tendsto (fun j : ℤ ↦ 1 / (J * Real.log b * b ^ j)) atTop (nhds 0) := by
    have hb_top : Tendsto (fun j : ℤ ↦ b ^ j) atTop atTop := by
      refine ((tendsto_rpow_atTop_of_base_gt_one b hb).comp tendsto_intCast_atTop_atTop).congr
        fun j ↦ ?_
      dsimp only [Function.comp_def]; rw [Real.rpow_intCast]
    exact tendsto_const_nhds.div_atTop (hb_top.const_mul_atTop (mul_pos hJ hlogb))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev_u : ∀ᶠ k : ℤ in atTop, |u k| ≤ ε / 4 := by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 htend_u (ε / 4) (by positivity)
    exact eventually_atTop.2 ⟨K, fun k hk ↦ by
      have h := hK k hk
      rw [Real.dist_eq, sub_zero] at h
      exact h.le⟩
  have hev_R : ∀ᶠ j : ℤ in atTop, Real.log (1 + (homCorrFactor z j).toReal) ≤ ε / 4 :=
    ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add htend_R)).eventually
      (Iic_mem_nhds (by rw [Real.log_one]; positivity))
  have hev_inv : ∀ᶠ j : ℤ in atTop, Real.log (1 + 1 / (J * Real.log b * b ^ j)) ≤ ε / 4 :=
    ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      (by simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add htend_inv)).eventually
      (Iic_mem_nhds (by rw [Real.log_one]; positivity))
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (0 : ℤ)).and (hev_u.and (hev_R.and hev_inv)))
  refine ⟨J₀, fun j hj ↦ ?_⟩
  obtain ⟨hj0, hu_j, hR_j, hinv_j⟩ := hJ₀ j hj
  have hR_pos : 0 < (homCorrFactor z j).toReal := homCorrFactor_paramActivity_pos hG j
  have hR_lt : homCorrFactor z j < ⊤ := homCorrFactor_lt_top_of_summable hz hsum j
  have hlow : -ε < Real.log (homCorrFactor z j).toReal +
      (2 : ℝ) ^ ((d : ℤ) * j) * (p - μ) + (2 : ℝ) ^ (α * (d : ℝ) * (j : ℝ)) * J := by
    have heff_le : (effActivity z (originCube d j) : ℝ) ≤ (homCorrFactor z j).toReal := by
      have h := ENNReal.toReal_mono hR_lt.ne (effActivity_originCube_le_homCorrFactor z j)
      simpa only [ENNReal.coe_toReal] using h
    have hmul : Real.exp (u j - J * b ^ j) ≤
        (homCorrFactor z j).toReal * Real.exp ((2 : ℝ) ^ ((d : ℤ) * j) * (p - μ)) := by
      rw [← heff_mul_eq j hj0]
      exact mul_le_mul_of_nonneg_right heff_le (Real.exp_pos _).le
    have hlog := Real.log_le_log (Real.exp_pos _) hmul
    rw [Real.log_exp, Real.log_mul hR_pos.ne' (Real.exp_pos _).ne', Real.log_exp, hbj_eq] at hlog
    have hu_low : -(ε / 4) ≤ u j := (abs_le.1 hu_j).1
    linarith
  have hhigh : Real.log (homCorrFactor z j).toReal +
      (2 : ℝ) ^ ((d : ℤ) * j) * (p - μ) + (2 : ℝ) ^ (α * (d : ℝ) * (j : ℝ)) * J < ε := by
    have htsum_fin : ∑' m : ℕ, (effActivity z (originCube d (j + (m : ℤ))) : ℝ≥0∞) ≠ ⊤ := by
      have hsn : Summable (fun m : ℕ ↦ effActivity z (originCube d (j + (m : ℤ)))) := by
        have h := (summable_blocksAbove_effActivity_iff_scale_add_of_isHomogeneous hz
          (originCube d j)).1 ((summable_blocksAbove_effActivity_iff_of_isHomogeneous hz
            (originCube d j)).2 hsum)
        simpa only [originCube_scale] using h
      exact ENNReal.tsum_coe_ne_top_iff_summable.2 hsn
    have hprod_le : (homCorrFactor z j).toReal ≤
        (1 + (homCorrFactor z j).toReal) *
          ∑' m : ℕ, (effActivity z (originCube d (j + (m : ℤ))) : ℝ) := by
      have hsub : homCorrFactor z j ≤ (1 + homCorrFactor z j) *
          ∑' m : ℕ, (effActivity z (originCube d (j + (m : ℤ))) : ℝ≥0∞) := by
        rw [one_add_homCorrFactor]; nth_rw 1 [homCorrFactor_def]
        exact tprod_one_add_sub_one_le _
      have hne_top : (1 + homCorrFactor z j) *
          ∑' m : ℕ, (effActivity z (originCube d (j + (m : ℤ))) : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hR_lt.ne⟩) htsum_fin
      have hto := ENNReal.toReal_mono hne_top hsub
      rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top hR_lt.ne, ENNReal.toReal_one,
        ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.coe_ne_top)] at hto
      simpa only [ENNReal.coe_toReal] using hto
    have hterm_le : ∀ m : ℕ,
        (effActivity z (originCube d (j + (m : ℤ))) : ℝ) *
          Real.exp ((2 : ℝ) ^ ((d : ℤ) * j) * (p - μ)) ≤
          Real.exp (ε / 4) * Real.exp (-J * b ^ (j + (m : ℤ))) := fun m ↦ by
      have hj_le : (2 : ℝ) ^ ((d : ℤ) * j) * (p - μ) ≤
          (2 : ℝ) ^ ((d : ℤ) * (j + (m : ℤ))) * (p - μ) := by
        refine mul_le_mul_of_nonneg_right ?_ hp_sub
        exact zpow_le_zpow_right₀ one_le_two (mul_le_mul_of_nonneg_left (by omega)
          (Int.natCast_nonneg d))
      have h1 : (effActivity z (originCube d (j + (m : ℤ))) : ℝ) *
          Real.exp ((2 : ℝ) ^ ((d : ℤ) * j) * (p - μ)) ≤
          Real.exp (u (j + (m : ℤ)) - J * b ^ (j + (m : ℤ))) := by
        rw [← heff_mul_eq (j + (m : ℤ)) (by omega)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hj_le) (NNReal.coe_nonneg _)
      have hu_jm : u (j + (m : ℤ)) ≤ ε / 4 :=
        (abs_le.1 (hJ₀ (j + (m : ℤ)) (by omega)).2.1).2
      have h2 : Real.exp (u (j + (m : ℤ)) - J * b ^ (j + (m : ℤ))) ≤
          Real.exp (ε / 4) * Real.exp (-J * b ^ (j + (m : ℤ))) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      exact h1.trans h2
    have hsum_dom : Summable (fun m : ℕ ↦ Real.exp (ε / 4) * Real.exp (-J * b ^ (j + (m : ℤ)))) :=
      (summable_exp_neg_mul_zpow hJ hb j).mul_left (Real.exp (ε / 4))
    have hsum_lhs : Summable (fun m : ℕ ↦
        (effActivity z (originCube d (j + (m : ℤ))) : ℝ) *
          Real.exp ((2 : ℝ) ^ ((d : ℤ) * j) * (p - μ))) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (NNReal.coe_nonneg _) (Real.exp_pos _).le)
        hterm_le hsum_dom
    have htsum_bound : (∑' m : ℕ, (effActivity z (originCube d (j + (m : ℤ))) : ℝ)) *
        Real.exp ((2 : ℝ) ^ ((d : ℤ) * j) * (p - μ)) ≤
        Real.exp (ε / 4) * (1 + 1 / (J * Real.log b * b ^ j)) * Real.exp (-J * b ^ j) := by
      rw [← tsum_mul_right]
      calc ∑' m : ℕ, (effActivity z (originCube d (j + (m : ℤ))) : ℝ) *
              Real.exp ((2 : ℝ) ^ ((d : ℤ) * j) * (p - μ))
          ≤ ∑' m : ℕ, Real.exp (ε / 4) * Real.exp (-J * b ^ (j + (m : ℤ))) :=
            hsum_lhs.tsum_le_tsum hterm_le hsum_dom
        _ = Real.exp (ε / 4) * ∑' m : ℕ, Real.exp (-J * b ^ (j + (m : ℤ))) := tsum_mul_left
        _ ≤ Real.exp (ε / 4) * (Real.exp (-J * b ^ j) * (1 + 1 / (J * Real.log b * b ^ j))) :=
            mul_le_mul_of_nonneg_left (tsum_exp_neg_mul_zpow_le hJ hb j) (Real.exp_pos _).le
        _ = Real.exp (ε / 4) * (1 + 1 / (J * Real.log b * b ^ j)) * Real.exp (-J * b ^ j) := by ring
    have hcomb : (homCorrFactor z j).toReal * Real.exp ((2 : ℝ) ^ ((d : ℤ) * j) * (p - μ)) ≤
        (1 + (homCorrFactor z j).toReal) * Real.exp (ε / 4) *
          (1 + 1 / (J * Real.log b * b ^ j)) * Real.exp (-J * b ^ j) := by
      calc (homCorrFactor z j).toReal * Real.exp ((2 : ℝ) ^ ((d : ℤ) * j) * (p - μ))
          ≤ ((1 + (homCorrFactor z j).toReal) *
              ∑' m : ℕ, (effActivity z (originCube d (j + (m : ℤ))) : ℝ)) *
                Real.exp ((2 : ℝ) ^ ((d : ℤ) * j) * (p - μ)) :=
            mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
        _ = (1 + (homCorrFactor z j).toReal) *
              ((∑' m : ℕ, (effActivity z (originCube d (j + (m : ℤ))) : ℝ)) *
                Real.exp ((2 : ℝ) ^ ((d : ℤ) * j) * (p - μ))) := by ring
        _ ≤ (1 + (homCorrFactor z j).toReal) *
              (Real.exp (ε / 4) * (1 + 1 / (J * Real.log b * b ^ j)) * Real.exp (-J * b ^ j)) :=
            mul_le_mul_of_nonneg_left htsum_bound (by positivity)
        _ = _ := by ring
    have hlog := Real.log_le_log (mul_pos hR_pos (Real.exp_pos _)) hcomb
    have h1R_pos : 0 < 1 + (homCorrFactor z j).toReal := by positivity
    have hinv_pos : 0 < 1 + 1 / (J * Real.log b * b ^ j) := by
      have : 0 < J * Real.log b * b ^ j := by positivity
      positivity
    rw [Real.log_mul hR_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (mul_pos (mul_pos h1R_pos (Real.exp_pos _)) hinv_pos).ne' (Real.exp_pos _).ne',
      Real.log_mul (mul_pos h1R_pos (Real.exp_pos _)).ne' hinv_pos.ne',
      Real.log_mul h1R_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
    have hneg_eq : -J * b ^ j = -((2 : ℝ) ^ (α * (d : ℝ) * (j : ℝ)) * J) := by
      rw [hbj_eq]; ring
    rw [hneg_eq] at hlog
    linarith
  rw [Real.dist_eq, sub_zero]
  exact abs_lt.2 ⟨hlow, hhigh⟩

/-- Theorem 2.9 (`thm:decay-hom-parametric`): for `α ∈ (0, 1)`, `(μ : EReal) ≤ critPotential d J α`,
and a Gibbs measure `P` for `paramActivity d μ J α`, all homogeneous pair-decorrelation conclusions
hold with `θ* = μ` and `p = paramPressure d μ J α`, and if `0 < J` then
`log (R_j) + 2^{d j} (p - μ) + 2^{α d j} J → 0` as `j → ∞`. -/
theorem decay_hom_parametric {μ J α : ℝ} {P : Measure (Set (HierCube d))}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hμ : (μ : EReal) ≤ critPotential d J α)
    (hP : IsGibbsMeasure (paramActivity d μ J α) P) :
    (stabilityThreshold (paramActivity d μ J α) ≤ pressure (paramActivity d μ J α) ∧
        pressure (paramActivity d μ J α) < ⊤) ∧
      (∀ B B' : HierCube d, Disjoint B.toSet B'.toSet →
        (P {ω | ({B, B'} : Set (HierCube d)) ⊆ ω}).toReal -
          (P {ω | B ∈ ω}).toReal * (P {ω | B' ∈ ω}).toReal =
          (P {ω | B ∈ ω}).toReal * (P {ω | B' ∈ ω}).toReal *
            (homCorrFactor (paramActivity d μ J α) (lsc B B')).toReal) ∧
      Antitone (fun j : ℤ ↦ (homCorrFactor (paramActivity d μ J α) j).toReal) ∧
      Filter.Tendsto (fun j : ℤ ↦ (homCorrFactor (paramActivity d μ J α) j).toReal)
        Filter.atTop (nhds 0) ∧
      Filter.limsup
        (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
          ENNReal.log (homCorrFactor (paramActivity d μ J α) j))
        Filter.atTop = ((μ - paramPressure d μ J α : ℝ) : EReal) ∧
      Filter.limsup
        (fun j : ℤ ↦ (((2 : ℝ) ^ (-(d : ℤ) * j) : ℝ) : EReal) *
          ENNReal.log (effActivity (paramActivity d μ J α) (originCube d j) : ℝ≥0∞))
        Filter.atTop = ((μ - paramPressure d μ J α : ℝ) : EReal) ∧
      (0 < J →
        Filter.Tendsto
          (fun j : ℤ ↦ Real.log (homCorrFactor (paramActivity d μ J α) j).toReal +
            (2 : ℝ) ^ ((d : ℤ) * j) * (paramPressure d μ J α - μ) +
            (2 : ℝ) ^ (α * (d : ℝ) * (j : ℝ)) * J)
          Filter.atTop (nhds 0)) := by
  let z := paramActivity d μ J α
  have hz : IsHomogeneous z := isHomogeneous_paramActivity d μ J α
  have hsum : Summable (fun j : ℕ ↦ effActivity z (originCube d (j : ℤ))) :=
    ((gibbsMeasures_nonempty_iff_of_isHomogeneous hz).1 ⟨P, mem_gibbsMeasures.2 hP⟩).2
  have hp_lt_top : pressure z < ⊤ := by
    rw [pressure_paramActivity μ J hα]; exact EReal.coe_lt_top _
  have hstab_le : stabilityThreshold z ≤ pressure z := by
    rw [stabilityThreshold_paramActivity μ J hα, pressure_paramActivity μ J hα,
      EReal.coe_le_coe_iff]
    rcases hμ.lt_or_eq with hlt | heq
    · exact (lt_critPotential_iff (d := d) μ J hα).1 hlt |>.le
    · exact (paramPressure_eq_of_eq_critPotential (d := d) hα heq.symm).2.ge
  have hsub_eq : stabilityThreshold z - pressure z = ((μ - paramPressure d μ J α : ℝ) : EReal) := by
    rw [stabilityThreshold_paramActivity μ J hα, pressure_paramActivity μ J hα, ← EReal.coe_sub]
  refine ⟨⟨hstab_le, hp_lt_top⟩, fun B B' hdisj ↦ ?_, fun i j hij ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hne : B ≠ B' := fun h ↦ by
      subst h; exact B.toSet_nonempty.ne_empty (disjoint_self.1 hdisj)
    have hno : IsNonOverlap ({B, B'} : Set (HierCube d)) := isNonOverlap_pair.2 (Or.inr hdisj)
    have hpair := hP.measure_pair_subset hne
    rw [ite_eq_left_iff.2 fun h ↦ absurd hno h, disjoint_strictJoinCube_eq_sup hdisj,
      corrFactor_def, tprod_blocksAbove_eq_homCorrFactor hz,
      ENNReal.add_sub_cancel_left ENNReal.one_ne_top, ← lsc_def] at hpair
    have hR_ne : homCorrFactor z (lsc B B') ≠ ⊤ :=
      (homCorrFactor_lt_top_of_summable hz hsum (lsc B B')).ne
    have hto := congrArg ENNReal.toReal hpair
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top hR_ne,
      ENNReal.toReal_one] at hto
    rw [hto]; ring
  · exact ENNReal.toReal_mono (homCorrFactor_lt_top_of_summable hz hsum i).ne
      (homCorrFactor_antitone z hij)
  · have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_homCorrFactor_zero hz hsum)
    rwa [ENNReal.toReal_zero] at ht
  · rw [limsup_log_homCorrFactor_eq_limsup_log_effActivity hz hsum,
      limsup_log_effActivity_eq_sub hz (summable_neg_scales_paramActivity μ J α) hsum, hsub_eq]
  · rw [limsup_log_effActivity_eq_sub hz (summable_neg_scales_paramActivity μ J α) hsum, hsub_eq]
  · exact tendsto_log_homCorrFactor_paramActivity hα hP

end

/-- Gas-phase supremal-rate decorrelation prefactor `C_j(θ*) = R_j * exp (2^{d j} (p - μ))`. -/
noncomputable def paramDecorrConst (d : ℕ) [NeZero d] (μ J α : ℝ) (j : ℤ) : ℝ :=
  (homCorrFactor (paramActivity d μ J α) j).toReal *
    Real.exp ((2 : ℝ) ^ ((d : ℤ) * j) * (paramPressure d μ J α - μ))

theorem paramDecorrConst_def (d : ℕ) [NeZero d] (μ J α : ℝ) (j : ℤ) :
    paramDecorrConst d μ J α j = (homCorrFactor (paramActivity d μ J α) j).toReal *
      Real.exp ((2 : ℝ) ^ ((d : ℤ) * j) * (paramPressure d μ J α - μ)) := by
  rw [paramDecorrConst]

section
variable {d : ℕ} [NeZero d]

theorem paramDecorrConst_nonneg (μ J α : ℝ) (j : ℤ) : 0 ≤ paramDecorrConst d μ J α j := by
  rw [paramDecorrConst_def]; exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le

/-- Gas-phase exponential decorrelation bound at the supremal rate `p - θ* = p - μ`. -/
theorem abs_cov_le_paramDecorrConst_mul_exp {μ J α : ℝ} {P : Measure (Set (HierCube d))}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hμ : (μ : EReal) ≤ critPotential d J α)
    (hP : IsGibbsMeasure (paramActivity d μ J α) P) {B B' : HierCube d}
    (hdisj : Disjoint B.toSet B'.toSet) :
    |(P {ω | ({B, B'} : Set (HierCube d)) ⊆ ω}).toReal -
        (P {ω | B ∈ ω}).toReal * (P {ω | B' ∈ ω}).toReal| ≤
      paramDecorrConst d μ J α (lsc B B') *
        Real.exp (-(paramPressure d μ J α - μ) * hierDist B B') := by
  have := hP.isProbabilityMeasure
  have hne : B ≠ B' := fun h ↦ by
    subst h; exact B.toSet_nonempty.ne_empty (disjoint_self.1 hdisj)
  have hD : hierDist B B' = (2 : ℝ) ^ ((d : ℤ) * lsc B B') := by
    rw [hierDist_def, ite_eq_right_iff.2 fun h ↦ absurd h hne]
  have hcancel : paramDecorrConst d μ J α (lsc B B') *
      Real.exp (-(paramPressure d μ J α - μ) * hierDist B B') =
      (homCorrFactor (paramActivity d μ J α) (lsc B B')).toReal := by
    rw [paramDecorrConst_def, hD, mul_assoc, ← Real.exp_add]
    have hz0 : (2 : ℝ) ^ ((d : ℤ) * lsc B B') * (paramPressure d μ J α - μ) +
        -(paramPressure d μ J α - μ) * (2 : ℝ) ^ ((d : ℤ) * lsc B B') = 0 := by ring
    rw [hz0, Real.exp_zero, mul_one]
  rw [hcancel, (decay_hom_parametric hα hμ hP).2.1 B B' hdisj]
  have hp1_le : (P {ω | B ∈ ω}).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa only [ENNReal.ofReal_one] using prob_le_one (μ := P))
  have hp2_le : (P {ω | B' ∈ ω}).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa only [ENNReal.ofReal_one] using prob_le_one (μ := P))
  have hR0 : 0 ≤ (homCorrFactor (paramActivity d μ J α) (lsc B B')).toReal := ENNReal.toReal_nonneg
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hR0)]
  exact mul_le_of_le_one_left hR0
    ((mul_le_of_le_one_left ENNReal.toReal_nonneg hp1_le).trans hp2_le)

/-- In the gas phase `(μ : EReal) < critPotential d J α` with `0 < J`, the supremal-rate
prefactor `paramDecorrConst d μ J α j` vanishes as `j → ∞`. -/
theorem tendsto_paramDecorrConst_zero {μ J α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hJ : 0 < J)
    (hμ : (μ : EReal) < critPotential d J α) :
    Filter.Tendsto (paramDecorrConst d μ J α) Filter.atTop (nhds 0) := by
  obtain ⟨P, hP⟩ := (gibbsMeasures_paramActivity_of_lt_critPotential (d := d) hα hμ).1
  have hP_g : IsGibbsMeasure (paramActivity d μ J α) P := mem_gibbsMeasures.1 hP
  have hG : (gibbsMeasures (paramActivity d μ J α)).Nonempty := ⟨P, hP⟩
  have ht := tendsto_log_homCorrFactor_paramActivity hα hP_g hJ
  have heq : ∀ j : ℤ,
      Real.log (paramDecorrConst d μ J α j) =
        Real.log (homCorrFactor (paramActivity d μ J α) j).toReal +
          (2 : ℝ) ^ ((d : ℤ) * j) * (paramPressure d μ J α - μ) := fun j ↦ by
    rw [paramDecorrConst_def,
      Real.log_mul (homCorrFactor_paramActivity_pos hG j).ne' (Real.exp_pos _).ne', Real.log_exp]
  have htop : Tendsto (fun j : ℤ ↦ (2 : ℝ) ^ (α * (d : ℝ) * (j : ℝ)) * J) atTop atTop := by
    have h1 : Tendsto (fun j : ℤ ↦ α * (d : ℝ) * (j : ℝ)) atTop atTop :=
      tendsto_intCast_atTop_atTop.const_mul_atTop (mul_pos hα.1 (Nat.cast_pos.2 (NeZero.pos d)))
    exact ((tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp h1).atTop_mul_const hJ
  have hbot : Tendsto (fun j : ℤ ↦ Real.log (paramDecorrConst d μ J α j)) atTop atBot := by
    rw [tendsto_atBot]
    intro M
    rw [eventually_atTop]
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 ht 1 one_pos
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (tendsto_atTop.1 htop (1 - M))
    refine ⟨max N₁ N₂, fun j hj ↦ ?_⟩
    have h1 : Real.log (homCorrFactor (paramActivity d μ J α) j).toReal +
        (2 : ℝ) ^ ((d : ℤ) * j) * (paramPressure d μ J α - μ) +
        (2 : ℝ) ^ (α * (d : ℝ) * (j : ℝ)) * J < 1 :=
      (abs_lt.1 (by simpa [Real.dist_eq] using hN₁ j ((le_max_left N₁ N₂).trans hj))).2
    have h2 : 1 - M ≤ (2 : ℝ) ^ (α * (d : ℝ) * (j : ℝ)) * J :=
      hN₂ j ((le_max_right N₁ N₂).trans hj)
    rw [heq]; linarith
  have hexp0 : Tendsto (fun j : ℤ ↦ Real.exp (Real.log (paramDecorrConst d μ J α j)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hbot
  refine hexp0.congr fun j ↦ Real.exp_log ?_
  rw [paramDecorrConst_def]
  exact mul_pos (homCorrFactor_paramActivity_pos hG j) (Real.exp_pos _)

end

/-- Critical stretched-exponential decorrelation prefactor `C'_j = R_j * exp (2^{α d j} J)`. -/
noncomputable def paramCritDecorrConst (d : ℕ) [NeZero d] (μ J α : ℝ) (j : ℤ) : ℝ :=
  (homCorrFactor (paramActivity d μ J α) j).toReal *
    Real.exp ((2 : ℝ) ^ (α * (d : ℝ) * (j : ℝ)) * J)

theorem paramCritDecorrConst_def (d : ℕ) [NeZero d] (μ J α : ℝ) (j : ℤ) :
    paramCritDecorrConst d μ J α j = (homCorrFactor (paramActivity d μ J α) j).toReal *
      Real.exp ((2 : ℝ) ^ (α * (d : ℝ) * (j : ℝ)) * J) := by
  rw [paramCritDecorrConst]

section
variable {d : ℕ} [NeZero d]

theorem paramCritDecorrConst_nonneg (μ J α : ℝ) (j : ℤ) :
    0 ≤ paramCritDecorrConst d μ J α j := by
  rw [paramCritDecorrConst_def]; exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le

/-- At criticality `critPotential d J α = (μ : EReal)` with a Gibbs measure, the critical
prefactor `paramCritDecorrConst d μ J α j` converges to `1` as `j → ∞`. -/
theorem tendsto_paramCritDecorrConst_one {μ J α : ℝ} {P : Measure (Set (HierCube d))}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hμ : critPotential d J α = (μ : EReal))
    (hP : IsGibbsMeasure (paramActivity d μ J α) P) :
    Filter.Tendsto (paramCritDecorrConst d μ J α) Filter.atTop (nhds 1) := by
  have hJ : 0 < J := by
    by_contra hle; rw [not_lt] at hle
    exact EReal.coe_ne_top μ (hμ.symm.trans (critPotential_eq_top_of_nonpos hα hle))
  have hp_eq := (paramPressure_eq_of_eq_critPotential (d := d) hα hμ).2
  have ht := tendsto_log_homCorrFactor_paramActivity hα hP hJ
  simp_rw [hp_eq, sub_self, mul_zero, add_zero] at ht
  have hG : (gibbsMeasures (paramActivity d μ J α)).Nonempty := ⟨P, mem_gibbsMeasures.2 hP⟩
  have ht_log : Tendsto (fun j : ℤ ↦ Real.log (paramCritDecorrConst d μ J α j)) atTop (nhds 0) :=
    ht.congr fun j ↦ by
      rw [paramCritDecorrConst_def,
        Real.log_mul (homCorrFactor_paramActivity_pos hG j).ne' (Real.exp_pos _).ne',
        Real.log_exp]
  have hexp1 := (Real.continuous_exp.tendsto 0).comp ht_log
  rw [Real.exp_zero] at hexp1
  refine hexp1.congr fun j ↦ Real.exp_log ?_
  rw [paramCritDecorrConst_def]
  exact mul_pos (homCorrFactor_paramActivity_pos hG j) (Real.exp_pos _)

/-- Stretched-exponential decorrelation bound `|Cov| ≤ C'_{lsc B B'} exp (-J * D(B, B')^α)`. -/
theorem abs_cov_le_paramCritDecorrConst_mul_exp {μ J α : ℝ} {P : Measure (Set (HierCube d))}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hμ : (μ : EReal) ≤ critPotential d J α)
    (hP : IsGibbsMeasure (paramActivity d μ J α) P) {B B' : HierCube d}
    (hdisj : Disjoint B.toSet B'.toSet) :
    |(P {ω | ({B, B'} : Set (HierCube d)) ⊆ ω}).toReal -
        (P {ω | B ∈ ω}).toReal * (P {ω | B' ∈ ω}).toReal| ≤
      paramCritDecorrConst d μ J α (lsc B B') *
        Real.exp (-J * (hierDist B B') ^ α) := by
  have := hP.isProbabilityMeasure
  have hne : B ≠ B' := fun h ↦ by
    subst h; exact B.toSet_nonempty.ne_empty (disjoint_self.1 hdisj)
  have hD : hierDist B B' = (2 : ℝ) ^ ((d : ℤ) * lsc B B') := by
    rw [hierDist_def, ite_eq_right_iff.2 fun h ↦ absurd h hne]
  have hrpow_D : (hierDist B B') ^ α = (2 : ℝ) ^ (α * (d : ℝ) * (lsc B B' : ℝ)) := by
    rw [hD, ← Real.rpow_intCast 2 ((d : ℤ) * lsc B B'), ← Real.rpow_mul zero_le_two]
    congr 1; push_cast; ring
  have hcancel : paramCritDecorrConst d μ J α (lsc B B') *
      Real.exp (-J * (hierDist B B') ^ α) =
      (homCorrFactor (paramActivity d μ J α) (lsc B B')).toReal := by
    rw [paramCritDecorrConst_def, hrpow_D, mul_assoc, ← Real.exp_add]
    have hz0 : (2 : ℝ) ^ (α * (d : ℝ) * (lsc B B' : ℝ)) * J +
        -J * (2 : ℝ) ^ (α * (d : ℝ) * (lsc B B' : ℝ)) = 0 := by ring
    rw [hz0, Real.exp_zero, mul_one]
  rw [hcancel, (decay_hom_parametric hα hμ hP).2.1 B B' hdisj]
  have hp1_le : (P {ω | B ∈ ω}).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa only [ENNReal.ofReal_one] using prob_le_one (μ := P))
  have hp2_le : (P {ω | B' ∈ ω}).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa only [ENNReal.ofReal_one] using prob_le_one (μ := P))
  have hR0 : 0 ≤ (homCorrFactor (paramActivity d μ J α) (lsc B B')).toReal := ENNReal.toReal_nonneg
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hR0)]
  exact mul_le_of_le_one_left hR0
    ((mul_le_of_le_one_left ENNReal.toReal_nonneg hp1_le).trans hp2_le)

/-- Combined gas-phase exponential and critical stretched-exponential decorrelation bounds when
`0 < J` and `critPotential d J α < ⊤`, with `C_j(θ*) → 0` and `C'_j → 1`. -/
theorem stretched_exp_decorrelation_parametric {μ J α : ℝ} {P : Measure (Set (HierCube d))}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hJ : 0 < J) (hμ : (μ : EReal) ≤ critPotential d J α)
    (hP : IsGibbsMeasure (paramActivity d μ J α) P) :
    ((μ : EReal) < critPotential d J α →
        Filter.Tendsto (paramDecorrConst d μ J α) Filter.atTop (nhds 0) ∧
          ∀ B B' : HierCube d, Disjoint B.toSet B'.toSet →
            |(P {ω | ({B, B'} : Set (HierCube d)) ⊆ ω}).toReal -
                (P {ω | B ∈ ω}).toReal * (P {ω | B' ∈ ω}).toReal| ≤
              paramDecorrConst d μ J α (lsc B B') *
                Real.exp (-(paramPressure d μ J α - μ) * hierDist B B')) ∧
      (critPotential d J α = (μ : EReal) →
        Filter.Tendsto (paramCritDecorrConst d μ J α) Filter.atTop (nhds 1) ∧
          ∀ B B' : HierCube d, Disjoint B.toSet B'.toSet →
            |(P {ω | ({B, B'} : Set (HierCube d)) ⊆ ω}).toReal -
                (P {ω | B ∈ ω}).toReal * (P {ω | B' ∈ ω}).toReal| ≤
              paramCritDecorrConst d μ J α (lsc B B') *
                Real.exp (-J * (hierDist B B') ^ α)) :=
  ⟨fun hlt ↦ ⟨tendsto_paramDecorrConst_zero hα hJ hlt,
      fun _ _ hdisj ↦ abs_cov_le_paramDecorrConst_mul_exp hα hμ hP hdisj⟩,
    fun heq ↦ ⟨tendsto_paramCritDecorrConst_one hα heq hP,
      fun _ _ hdisj ↦ abs_cov_le_paramCritDecorrConst_mul_exp hα hμ hP hdisj⟩⟩

end

end ParametricDecayAndStretchedExponential

end Papers.arxiv_2406_06249
