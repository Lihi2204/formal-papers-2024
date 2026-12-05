module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v8),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_00422.YoungMeasures

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Prohorov Precompactness for $L^\infty$ and $L^1$ Young Measures

This module establishes narrow precompactness (Prohorov's theorem)
for uniformly $L^\infty$-bounded Young measures and uniformly $L^1$-bounded sequences of measurable
and step graph functions, corresponding to Lemma `\label{prohorov's theorem}` in
Zhang--Scott--Du--Porter (*Ginzburg--Landau Functionals in the Large-Graph Limit*,
`arXiv:2408.00422v8`).

## Main declarations

- `Papers.arxiv_2408_00422.sqzMap`, `Papers.arxiv_2408_00422.unsqzMap`,
  `Papers.arxiv_2408_00422.tailHatBCF`: homeomorphism `ℝ ≃ (-1, 1)` and continuous tail cutoff.
- `Papers.arxiv_2408_00422.exists_subseq_tendstoNarrowly_of_Linf_bdd`: every uniformly bounded
  sequence in `BoundedYoungMeasure α μ R` has a narrowly convergent subsequence.
- `Papers.arxiv_2408_00422.exists_subseq_tendstoNarrowly_of_L1_bdd`: Prohorov's theorem for
  $L^1$-bounded measurable sequences.
- `Papers.arxiv_2408_00422.exists_subseq_tendsto_youngMeasureSpace_of_L1_bdd`: topological
  convergence in `YoungMeasureSpace α μ`.
- `Papers.arxiv_2408_00422.exists_subseq_tendstoNarrowly_stepGraphFunction_of_L1_bdd`:
  specialization to sequences of step graph functions `stepGraphFunction (m n) (u n)`.

## Source correspondence

Corresponds to `GL-reformatted-v8-clean-arXiv.tex`
(`arXiv:2408.00422v8`), Section 4.4, Lemma `\label{prohorov's theorem}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2408_00422

section SqueezeMaps

/-- Smooth monotone bijection `t ↦ t / (1 + |t|)` squeezing `ℝ` onto `(-1, 1)`. -/
noncomputable def sqzMap (t : ℝ) : ℝ := t / (1 + |t|)

/-- Definitional formula for `sqzMap`. -/
theorem sqzMap_def (t : ℝ) : sqzMap t = t / (1 + |t|) := rfl

/-- `sqzMap` is continuous on `ℝ`. -/
theorem continuous_sqzMap : Continuous sqzMap :=
  continuous_id.div (continuous_const.add continuous_abs) fun t ↦
    ne_of_gt (by linarith [abs_nonneg t])

/-- `sqzMap` is Borel measurable. -/
theorem measurable_sqzMap : Measurable sqzMap := continuous_sqzMap.measurable

/-- `|sqzMap t| < 1` for all `t : ℝ`. -/
theorem abs_sqzMap_lt_one (t : ℝ) : |sqzMap t| < 1 := by
  rw [sqzMap_def, abs_div, abs_of_pos (show (0 : ℝ) < 1 + |t| by positivity),
    div_lt_one (by positivity)]
  linarith

/-- `|sqzMap t| ≤ 1` for all `t : ℝ`. -/
theorem abs_sqzMap_le_one (t : ℝ) : |sqzMap t| ≤ 1 := (abs_sqzMap_lt_one t).le

/-- Inverse map `z ↦ z / (1 - |z|)` on `(-1, 1)`, extended by `0` outside. -/
noncomputable def unsqzMap (z : ℝ) : ℝ :=
  if |z| < 1 then z / (1 - |z|) else 0

/-- Definitional formula for `unsqzMap`. -/
theorem unsqzMap_def (z : ℝ) : unsqzMap z = if |z| < 1 then z / (1 - |z|) else 0 := rfl

/-- On `(-1, 1)`, `unsqzMap z = z / (1 - |z|)`. -/
theorem unsqzMap_of_abs_lt {z : ℝ} (hz : |z| < 1) : unsqzMap z = z / (1 - |z|) := by
  rw [unsqzMap_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hz h

/-- `unsqzMap` is a left inverse of `sqzMap` on `ℝ`. -/
theorem unsqzMap_sqzMap (t : ℝ) : unsqzMap (sqzMap t) = t := by
  rw [unsqzMap_of_abs_lt (abs_sqzMap_lt_one t), sqzMap_def]
  have h1 : 0 < 1 + |t| := by positivity
  have h2 : |t / (1 + |t|)| = |t| / (1 + |t|) := by
    rw [abs_div, abs_of_pos h1]
  rw [h2]
  field_simp [h1.ne']
  ring

/-- On the open interval `(-1, 1)`, `unsqzMap` is continuous at every point. -/
theorem continuousAt_unsqzMap {z : ℝ} (hz : |z| < 1) : ContinuousAt unsqzMap z := by
  have hopen : IsOpen {w : ℝ | |w| < 1} := isOpen_lt continuous_abs continuous_const
  have hcont : ContinuousAt (fun w : ℝ ↦ w / (1 - |w|)) z :=
    continuousAt_id.div (continuousAt_const.sub continuous_abs.continuousAt)
      (sub_pos.mpr hz).ne'
  refine hcont.congr ?_
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact (unsqzMap_of_abs_lt hw).symm

/-- `unsqzMap` is Borel measurable on `ℝ`. -/
theorem measurable_unsqzMap : Measurable unsqzMap :=
  Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    (measurable_id.div (measurable_const.sub continuous_abs.measurable)) measurable_const

/-- Continuous tail-indicator function on `[-1, 1]`, equal to `0` for `|z| ≤ K / (K + 1)` and `1`
for `|z| ≥ (K + 1) / (K + 2)`. -/
noncomputable def tailHatBCF (K : ℕ) : ℝ →ᵇ ℝ :=
  let a : ℝ := (K : ℝ) / ((K : ℝ) + 1)
  let b : ℝ := ((K : ℝ) + 1) / ((K : ℝ) + 2)
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ max (0 : ℝ) (min 1 ((|z| - a) / (b - a))))
    (continuous_const.max (continuous_const.min
      ((continuous_abs.sub continuous_const).div_const _)))
    1 fun z ↦ by
      have h0 : (0 : ℝ) ≤ max 0 (min 1 ((|z| - a) / (b - a))) := le_max_left _ _
      have h1 : max (0 : ℝ) (min 1 ((|z| - a) / (b - a))) ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1

/-- Pointwise formula for `tailHatBCF`. -/
theorem tailHatBCF_apply (K : ℕ) (z : ℝ) :
    tailHatBCF K z =
      max (0 : ℝ) (min 1 ((|z| - (K : ℝ) / ((K : ℝ) + 1)) /
        (((K : ℝ) + 1) / ((K : ℝ) + 2) - (K : ℝ) / ((K : ℝ) + 1)))) := rfl

private lemma tailHatBCF_nonneg (K : ℕ) (z : ℝ) : 0 ≤ tailHatBCF K z := by
  rw [tailHatBCF_apply]
  exact le_max_left _ _

private lemma tailHatBCF_le_one (K : ℕ) (z : ℝ) : tailHatBCF K z ≤ 1 := by
  rw [tailHatBCF_apply]
  exact max_le zero_le_one (min_le_left _ _)

private lemma tailHatBCF_eq_one_of_abs_eq_one (K : ℕ) {z : ℝ} (hz : |z| = 1) :
    tailHatBCF K z = 1 := by
  rw [tailHatBCF_apply, hz]
  have hpos1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
  have hba : (0 : ℝ) < ((K : ℝ) + 1) / ((K : ℝ) + 2) - (K : ℝ) / ((K : ℝ) + 1) := by
    rw [sub_pos, div_lt_div_iff₀ hpos1 hpos2]
    nlinarith
  have hge1 : 1 ≤ (1 - (K : ℝ) / ((K : ℝ) + 1)) /
      (((K : ℝ) + 1) / ((K : ℝ) + 2) - (K : ℝ) / ((K : ℝ) + 1)) := by
    rw [one_le_div hba]
    have hle : ((K : ℝ) + 1) / ((K : ℝ) + 2) ≤ 1 := (div_le_one hpos2).2 (by linarith)
    linarith
  rw [min_eq_left hge1, max_eq_right zero_le_one]

private lemma tailHatBCF_sqzMap_le {K : ℕ} (hK : 1 ≤ K) (t : ℝ) :
    tailHatBCF K (sqzMap t) ≤ |t| / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  by_cases ht : |t| ≤ (K : ℝ)
  · have hsqz_le : |sqzMap t| ≤ (K : ℝ) / ((K : ℝ) + 1) := by
      rw [sqzMap_def, abs_div, abs_of_pos (show (0 : ℝ) < 1 + |t| by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hpos1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
    have hba : (0 : ℝ) < ((K : ℝ) + 1) / ((K : ℝ) + 2) - (K : ℝ) / ((K : ℝ) + 1) := by
      rw [sub_pos, div_lt_div_iff₀ hpos1 hpos2]
      nlinarith
    have hle0 : min (1 : ℝ) ((|sqzMap t| - (K : ℝ) / ((K : ℝ) + 1)) /
        (((K : ℝ) + 1) / ((K : ℝ) + 2) - (K : ℝ) / ((K : ℝ) + 1))) ≤ 0 :=
      (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hsqz_le) hba.le)
    have h0 : tailHatBCF K (sqzMap t) = 0 := by
      rw [tailHatBCF_apply]
      exact max_eq_left hle0
    rw [h0]
    positivity
  · push Not at ht
    have h1 : (1 : ℝ) ≤ |t| / (K : ℝ) := (one_le_div hK_pos).2 ht.le
    exact (tailHatBCF_le_one K _).trans h1

/-- Continuous test function on `[-1, 1]` corresponding via `unsqzMap` to `f * plateauBCF K`. -/
private noncomputable def squeezeTestBCF (f : ℝ →ᵇ ℝ) (K : ℕ) : ℝ →ᵇ ℝ :=
  let b : ℝ := ((K : ℝ) + 1) / ((K : ℝ) + 2)
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ if |z| < 1 then (f * plateauBCF (K : ℝ)) (unsqzMap z) else 0)
    (continuous_iff_continuousAt.mpr fun z₀ ↦ by
      by_cases hz : |z₀| < 1
      · have hopen : IsOpen {w : ℝ | |w| < 1} := isOpen_lt continuous_abs continuous_const
        have hcomp : ContinuousAt (fun w ↦ (f * plateauBCF (K : ℝ)) (unsqzMap w)) z₀ :=
          ((f * plateauBCF (K : ℝ)).continuous.continuousAt).comp (continuousAt_unsqzMap hz)
        exact hcomp.congr (by filter_upwards [hopen.mem_nhds hz] with w hw; simp [hw])
      · have hlt : b < |z₀| := by
          have hb_lt : b < 1 := (div_lt_one (by positivity : (0 : ℝ) < (K : ℝ) + 2)).2 (by linarith)
          exact hb_lt.trans_le (not_lt.mp hz)
        have hopen : IsOpen {w : ℝ | b < |w|} := isOpen_lt continuous_const continuous_abs
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hopen.mem_nhds hlt] with w hw
        by_cases hw1 : |w| < 1
        · have hge : (K : ℝ) + 1 ≤ |unsqzMap w| := by
            rw [unsqzMap_of_abs_lt hw1, abs_div, abs_of_pos (sub_pos.mpr hw1),
              le_div_iff₀ (sub_pos.mpr hw1)]
            have hK2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
            have hw' : ((K : ℝ) + 1) / ((K : ℝ) + 2) < |w| := hw
            rw [div_lt_iff₀ hK2] at hw'
            nlinarith
          have hp0 : plateauBCF (K : ℝ) (unsqzMap w) = 0 := plateauBCF_eq_zero_of_abs_ge hge
          simp [hw1, hp0]
        · simp [hw1])
    ‖f‖ fun z ↦ by
      split_ifs with hz
      · have hfq : |f (unsqzMap z)| ≤ ‖f‖ := by
          simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (unsqzMap z)
        rw [FunLike.coe_mul, Pi.mul_apply, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (plateauBCF_nonneg _ _)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (plateauBCF_le_one _ _)).trans hfq
      · rw [norm_zero]
        exact norm_nonneg f

private lemma squeezeTestBCF_sqzMap (f : ℝ →ᵇ ℝ) (K : ℕ) (t : ℝ) :
    squeezeTestBCF f K (sqzMap t) = f t * plateauBCF (K : ℝ) t := by
  change (if |sqzMap t| < 1 then (f * plateauBCF (K : ℝ)) (unsqzMap (sqzMap t)) else 0) = _
  simp only [abs_sqzMap_lt_one t, ↓reduceIte, unsqzMap_sqzMap, FunLike.coe_mul, Pi.mul_apply]

end SqueezeMaps

section ProhorovHelpers

private lemma ae_sqz_open_of_L1_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {u : ℕ → α → ℝ} (hu_meas : ∀ n, Measurable (u n))
    (hu_int : ∀ n, Integrable (u n) μ) {M : ℝ} (hu_bdd : ∀ n, ∫ x, |u n x| ∂μ ≤ M)
    {φ : ℕ → ℕ} {η : α → Measure ℝ} (hη : IsBoundedYoungMeasure μ η 1)
    (hlim : ∀ (p : ℝ → ℝ), Continuous p → ∀ h : α → ℝ, Integrable h μ →
      Tendsto (fun k ↦ ∫ x, youngPairing (Measure.dirac (sqzMap (u (φ k) x))) p * h x ∂μ)
        atTop (𝓝 (∫ x, youngPairing (η x) p * h x ∂μ))) :
    ∀ᵐ x ∂μ, η x (Set.Ioo (-1 : ℝ) 1)ᶜ = 0 := by
  have hv_meas : ∀ n, Measurable (fun x ↦ sqzMap (u n x)) := fun n ↦
    measurable_sqzMap.comp (hu_meas n)
  have hmeas_bd : Measurable (fun x ↦ (η x ({-1, 1} : Set ℝ)).toReal) :=
    (hη.isYoungMeasure.measurable_apply (by measurability)).ennreal_toReal
  have hint_bd : Integrable (fun x ↦ (η x ({-1, 1} : Set ℝ)).toReal) μ :=
    Integrable.of_bound hmeas_bd.aestronglyMeasurable 1 (.of_forall fun x ↦ by
      have := hη.isYoungMeasure.isProbabilityMeasure x
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have hle1 : η x ({-1, 1} : Set ℝ) ≤ 1 :=
        (measure_mono (Set.subset_univ ({-1, 1} : Set ℝ))).trans_eq measure_univ
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hle1).trans_eq ENNReal.toReal_one)
  have hbound_tail : ∀ {K : ℕ}, 1 ≤ K →
      ∫ x, (η x ({-1, 1} : Set ℝ)).toReal ∂μ ≤ M / (K : ℝ) := fun {K} hK ↦ by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hbound_k : ∀ k : ℕ, ∫ x, tailHatBCF K (sqzMap (u (φ k) x)) * (1 : ℝ) ∂μ ≤
        M / (K : ℝ) := fun k ↦ by
      have hint_lhs : Integrable (fun x ↦ tailHatBCF K (sqzMap (u (φ k) x)) * (1 : ℝ)) μ :=
        Integrable.of_bound
          ((((tailHatBCF K).continuous.measurable.comp
            (hv_meas (φ k))).mul_const (1 : ℝ))).aestronglyMeasurable
          1 (.of_forall fun x ↦ by
            rw [mul_one, Real.norm_eq_abs, abs_of_nonneg (tailHatBCF_nonneg _ _)]
            exact tailHatBCF_le_one _ _)
      have hint_rhs : Integrable (fun x ↦ |u (φ k) x| / (K : ℝ)) μ :=
        (hu_int (φ k)).abs.div_const (K : ℝ)
      have hmono : ∫ x, tailHatBCF K (sqzMap (u (φ k) x)) * (1 : ℝ) ∂μ ≤
          ∫ x, |u (φ k) x| / (K : ℝ) ∂μ :=
        integral_mono hint_lhs hint_rhs fun x ↦ by
          rw [mul_one]
          exact tailHatBCF_sqzMap_le hK (u (φ k) x)
      refine hmono.trans ?_
      rw [integral_div]
      exact div_le_div_of_nonneg_right (hu_bdd (φ k)) hK_pos.le
    have hlim_tail : Tendsto (fun k ↦ ∫ x, tailHatBCF K (sqzMap (u (φ k) x)) * (1 : ℝ) ∂μ)
        atTop (𝓝 (∫ x, youngPairing (η x) (tailHatBCF K) * (1 : ℝ) ∂μ)) := by
      have ht := hlim (tailHatBCF K) (tailHatBCF K).continuous (fun _ ↦ 1) (integrable_const 1)
      simpa only [youngPairing_dirac] using ht
    have hlim_le : ∫ x, youngPairing (η x) (tailHatBCF K) * (1 : ℝ) ∂μ ≤ M / (K : ℝ) :=
      le_of_tendsto hlim_tail (Eventually.of_forall hbound_k)
    have hint_pair : Integrable (fun x ↦ youngPairing (η x) (tailHatBCF K) * (1 : ℝ)) μ :=
      (hη.ae_memLp_top_youngPairing (tailHatBCF K).continuous).2.1.integrable_mul
        (memLp_one_iff_integrable.2 (integrable_const 1))
    have hmono_eta : ∫ x, (η x ({-1, 1} : Set ℝ)).toReal ∂μ ≤
        ∫ x, youngPairing (η x) (tailHatBCF K) * (1 : ℝ) ∂μ := by
      refine integral_mono_ae hint_bd hint_pair (.of_forall fun x ↦ ?_)
      dsimp only
      rw [mul_one, youngPairing_apply]
      have := hη.isYoungMeasure.isProbabilityMeasure x
      have hset : ({-1, 1} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) ≤ tailHatBCF K := fun z ↦ by
        by_cases hz : z ∈ ({-1, 1} : Set ℝ)
        · have habs : |z| = 1 := by rcases hz with rfl | rfl <;> simp
          rw [Set.indicator_of_mem hz, tailHatBCF_eq_one_of_abs_eq_one K habs]
        · rw [Set.indicator_of_notMem hz]
          exact tailHatBCF_nonneg K z
      have hle_int := integral_mono ((integrable_indicator_iff (by measurability)).2
          (integrableOn_const (hs := measure_ne_top (η x) _)))
        ((tailHatBCF K).integrable _) hset
      simpa only [integral_indicator (by measurability : MeasurableSet ({-1, 1} : Set ℝ)),
        setIntegral_const, smul_eq_mul, mul_one, measureReal_def] using hle_int
    exact hmono_eta.trans hlim_le
  have hae_bd : ∀ᵐ x ∂μ, η x ({-1, 1} : Set ℝ) = 0 := by
    have hnonneg : 0 ≤ ∫ x, (η x ({-1, 1} : Set ℝ)).toReal ∂μ :=
      integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
    have hlim0 : Tendsto (fun K : ℕ ↦ M / ((K : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M
      simpa only [one_div, mul_zero, ← div_eq_mul_inv] using h1
    have hle0 : ∫ x, (η x ({-1, 1} : Set ℝ)).toReal ∂μ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 (Eventually.of_forall fun K ↦ by
        simpa [Nat.cast_succ] using hbound_tail (K := K + 1) (Nat.succ_pos K))
    have heq0 : ∫ x, (η x ({-1, 1} : Set ℝ)).toReal ∂μ = 0 := le_antisymm hle0 hnonneg
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hint_bd).mp heq0
    refine hae0.mono fun x hx ↦ ?_
    have := hη.isYoungMeasure.isProbabilityMeasure x
    exact (ENNReal.toReal_eq_zero_iff (η x ({-1, 1} : Set ℝ))).mp hx |>.resolve_right
      (measure_ne_top _ _)
  filter_upwards [hη.ae_measure_compl_Icc_eq_zero, hae_bd] with x hIcc hbd
  have hsub : (Set.Ioo (-1 : ℝ) 1)ᶜ ⊆ (Set.Icc (-1 : ℝ) 1)ᶜ ∪ ({-1, 1} : Set ℝ) := fun z hz ↦ by
    by_cases hzIcc : z ∈ Set.Icc (-1 : ℝ) 1
    · right
      rcases lt_or_eq_of_le hzIcc.1 with hlt1 | heq1
      · rcases lt_or_eq_of_le hzIcc.2 with hlt2 | heq2
        · exact absurd ⟨hlt1, hlt2⟩ hz
        · exact Or.inr heq2
      · exact Or.inl heq1.symm
    · exact Or.inl hzIcc
  exact measure_mono_null hsub (measure_union_null hIcc hbd)

private lemma abs_integral_dirac_sub_squeeze_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (f : ℝ →ᵇ ℝ) {u : α → ℝ} (hu_meas : Measurable u)
    (hu_int : Integrable u μ) {gB : α → ℝ} (hgB_int : Integrable gB μ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hgB_le : ∀ x, |gB x| ≤ B) {K : ℕ} (hK : 1 ≤ K) :
    |∫ x, youngPairing (Measure.dirac (u x)) f * gB x ∂μ -
        ∫ x, squeezeTestBCF f K (sqzMap (u x)) * gB x ∂μ| ≤
      ‖f‖ * B * ((∫ x, |u x| ∂μ) / (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have heq : ∫ x, squeezeTestBCF f K (sqzMap (u x)) * gB x ∂μ =
      ∫ x, (f (u x) * plateauBCF (K : ℝ) (u x)) * gB x ∂μ := by
    congr 1 with x
    rw [squeezeTestBCF_sqzMap]
  rw [heq]
  have hint1 : Integrable (fun x ↦ youngPairing (Measure.dirac (u x)) f * gB x) μ := by
    refine Integrable.of_bound
      (((isYoungMeasure_dirac hu_meas).stronglyMeasurable_youngPairing
        f.continuous.stronglyMeasurable).aestronglyMeasurable.mul hgB_int.aestronglyMeasurable)
      (‖f‖ * B) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, youngPairing_dirac]
    exact mul_le_mul (f.norm_coe_le_norm _) (hgB_le x) (abs_nonneg _) (norm_nonneg f)
  have hint2 : Integrable (fun x ↦ (f (u x) * plateauBCF (K : ℝ) (u x)) * gB x) μ := by
    refine Integrable.of_bound
      ((((f * plateauBCF (K : ℝ)).continuous.measurable.comp
        hu_meas).aestronglyMeasurable).mul hgB_int.aestronglyMeasurable)
      (‖f‖ * B) (.of_forall fun x ↦ ?_)
    have hfx : |f (u x)| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (u x)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (plateauBCF_nonneg _ _)]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (plateauBCF_le_one _ _)).trans hfx)
      (hgB_le x) (abs_nonneg _) (norm_nonneg f)
  rw [← integral_sub hint1 hint2]
  refine abs_integral_le_integral_abs.trans ?_
  have hint_rhs : Integrable (fun x ↦ ‖f‖ * B * (|u x| / (K : ℝ))) μ :=
    (hu_int.abs.div_const (K : ℝ)).const_mul (‖f‖ * B)
  have hmono : ∫ x, |youngPairing (Measure.dirac (u x)) f * gB x -
        (f (u x) * plateauBCF (K : ℝ) (u x)) * gB x| ∂μ ≤
      ∫ x, ‖f‖ * B * (|u x| / (K : ℝ)) ∂μ := by
    refine integral_mono (hint1.sub hint2).abs hint_rhs fun x ↦ ?_
    rw [youngPairing_dirac]
    have hsub : f (u x) * gB x - f (u x) * plateauBCF (K : ℝ) (u x) * gB x =
        f (u x) * gB x * (1 - plateauBCF (K : ℝ) (u x)) := by ring
    rw [hsub, abs_mul, abs_mul]
    have hplat_le : |1 - plateauBCF (K : ℝ) (u x)| ≤ |u x| / (K : ℝ) := by
      have hnn : 0 ≤ 1 - plateauBCF (K : ℝ) (u x) := by linarith [plateauBCF_le_one (K : ℝ) (u x)]
      rw [abs_of_nonneg hnn]
      by_cases ht : |u x| ≤ (K : ℝ)
      · rw [plateauBCF_eq_one_of_mem_Icc (abs_le.mp ht), sub_self]
        positivity
      · push Not at ht
        have h1 : (1 : ℝ) ≤ |u x| / (K : ℝ) := (one_le_div hK_pos).2 ht.le
        have h2 : 1 - plateauBCF (K : ℝ) (u x) ≤ 1 := by linarith [plateauBCF_nonneg (K : ℝ) (u x)]
        exact h2.trans h1
    exact mul_le_mul
      (mul_le_mul (f.norm_coe_le_norm _) (hgB_le x) (abs_nonneg _) (norm_nonneg f))
      hplat_le (abs_nonneg _) (mul_nonneg (norm_nonneg f) hB_nn)
  exact hmono.trans_eq (by rw [integral_const_mul, integral_div])

private lemma abs_integral_unsqz_sub_squeeze_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (f : ℝ →ᵇ ℝ) {η : α → Measure ℝ}
    (hae_open : ∀ᵐ x ∂μ, η x (Set.Ioo (-1 : ℝ) 1)ᶜ = 0)
    {νRaw : α → Measure ℝ} (hνRaw_eq : νRaw = fun x ↦ (η x).map unsqzMap)
    (hνRaw_ym : IsYoungMeasure νRaw) {gB : α → ℝ} (hgB_int : Integrable gB μ)
    {B : ℝ} (hB_nn : 0 ≤ B) (hgB_le : ∀ x, |gB x| ≤ B) (K : ℕ) :
    |∫ x, youngPairing (νRaw x) f * gB x ∂μ -
        ∫ x, youngPairing (η x) (squeezeTestBCF f K) * gB x ∂μ| ≤
      ‖f‖ * B * ∫ x, (1 - youngPairing (νRaw x) (plateauBCF (K : ℝ))) ∂μ := by
  have hη_K_eq : ∫ x, youngPairing (η x) (squeezeTestBCF f K) * gB x ∂μ =
      ∫ x, youngPairing (νRaw x) ((f * plateauBCF (K : ℝ) : ℝ →ᵇ ℝ)) * gB x ∂μ := by
    refine integral_congr_ae (hae_open.mono fun x hx ↦ ?_)
    dsimp only
    congr 1
    rw [hνRaw_eq]
    dsimp only
    have him : ∫ z, ((f * plateauBCF (K : ℝ) : ℝ →ᵇ ℝ) : ℝ → ℝ) z ∂((η x).map unsqzMap) =
        ∫ z, ((f * plateauBCF (K : ℝ) : ℝ →ᵇ ℝ) : ℝ → ℝ) (unsqzMap z) ∂(η x) :=
      integral_map measurable_unsqzMap.aemeasurable
        (f * plateauBCF (K : ℝ)).continuous.aestronglyMeasurable
    rw [youngPairing_apply, youngPairing_apply, him]
    refine integral_congr_ae ?_
    have hIoo : ∀ᵐ z ∂(η x), z ∈ Set.Ioo (-1 : ℝ) 1 := by rwa [ae_iff]
    filter_upwards [hIoo] with z hz
    change (if |z| < 1 then (f * plateauBCF (K : ℝ)) (unsqzMap z) else 0) = _
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (abs_lt.mpr hz) hnot]
  rw [hη_K_eq]
  have hint1 : Integrable (fun x ↦ youngPairing (νRaw x) f * gB x) μ := by
    refine Integrable.of_bound
      ((hνRaw_ym.stronglyMeasurable_youngPairing
        f.continuous.stronglyMeasurable).aestronglyMeasurable.mul hgB_int.aestronglyMeasurable)
      (‖f‖ * B) (.of_forall fun x ↦ ?_)
    have := hνRaw_ym.isProbabilityMeasure x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_youngPairing_boundedContinuousFunction_le _ f) (hgB_le x)
      (abs_nonneg _) (norm_nonneg f)
  have hint2 : Integrable (fun x ↦ youngPairing (νRaw x) ((f * plateauBCF (K : ℝ) : ℝ →ᵇ ℝ)) * gB x)
      μ := by
    refine Integrable.of_bound
      ((hνRaw_ym.stronglyMeasurable_youngPairing
        (f * plateauBCF (K : ℝ)).continuous.stronglyMeasurable).aestronglyMeasurable.mul
        hgB_int.aestronglyMeasurable)
      (‖f * plateauBCF (K : ℝ)‖ * B) (.of_forall fun x ↦ ?_)
    have := hνRaw_ym.isProbabilityMeasure x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_youngPairing_boundedContinuousFunction_le _ (f * plateauBCF (K : ℝ)))
      (hgB_le x) (abs_nonneg _) (norm_nonneg _)
  rw [← integral_sub hint1 hint2]
  refine abs_integral_le_integral_abs.trans ?_
  have hint_rhs : Integrable (fun x ↦ ‖f‖ * B * (1 - youngPairing (νRaw x) (plateauBCF (K : ℝ))))
      μ := by
    refine Integrable.of_bound
      (aestronglyMeasurable_const.mul (aestronglyMeasurable_const.sub
        (hνRaw_ym.stronglyMeasurable_youngPairing
          (plateauBCF (K : ℝ)).continuous.stronglyMeasurable).aestronglyMeasurable))
      (‖f‖ * B * 2) (.of_forall fun x ↦ ?_)
    have := hνRaw_ym.isProbabilityMeasure x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg f) hB_nn)]
    have h0 := zero_le_one_sub_youngPairing_plateauBCF hνRaw_ym (K : ℝ) x
    have hle : |youngPairing (νRaw x) (plateauBCF (K : ℝ))| ≤ 1 :=
      (abs_youngPairing_boundedContinuousFunction_le _ _).trans
        ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (plateauBCF_nonneg _ _)]
          exact plateauBCF_le_one _ _)
    rw [abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_le.mp hle]) (mul_nonneg (norm_nonneg f) hB_nn)
  have hmono : ∫ x, |youngPairing (νRaw x) f * gB x -
        youngPairing (νRaw x) ((f * plateauBCF (K : ℝ) : ℝ →ᵇ ℝ)) * gB x| ∂μ ≤
      ∫ x, ‖f‖ * B * (1 - youngPairing (νRaw x) (plateauBCF (K : ℝ))) ∂μ := by
    refine integral_mono (hint1.sub hint2).abs hint_rhs fun x ↦ ?_
    have := hνRaw_ym.isProbabilityMeasure x
    have hsub_eq : youngPairing (νRaw x) f * gB x -
        youngPairing (νRaw x) ((f * plateauBCF (K : ℝ) : ℝ →ᵇ ℝ)) * gB x =
        (youngPairing (νRaw x) f - youngPairing (νRaw x) ((f * plateauBCF (K : ℝ) : ℝ →ᵇ ℝ))) *
          gB x := by
      ring
    rw [hsub_eq, abs_mul, youngPairing_apply, youngPairing_apply,
      ← integral_sub (f.integrable _) ((f * plateauBCF (K : ℝ)).integrable _)]
    have hinner : |∫ t, (f t - (f * plateauBCF (K : ℝ)) t) ∂(νRaw x)| ≤
        ‖f‖ * (1 - youngPairing (νRaw x) (plateauBCF (K : ℝ))) := by
      refine abs_integral_le_integral_abs.trans ?_
      have hmono_t : ∫ t, |f t - (f * plateauBCF (K : ℝ)) t| ∂(νRaw x) ≤
          ∫ t, ‖f‖ * (1 - plateauBCF (K : ℝ) t) ∂(νRaw x) := by
        refine integral_mono ((f.integrable _).sub ((f * plateauBCF (K : ℝ)).integrable _)).abs
          (((integrable_const 1).sub ((plateauBCF (K : ℝ)).integrable _)).const_mul ‖f‖)
          fun t ↦ ?_
        rw [FunLike.coe_mul, Pi.mul_apply]
        have heq : f t - f t * plateauBCF (K : ℝ) t = f t * (1 - plateauBCF (K : ℝ) t) := by ring
        rw [heq, abs_mul,
          abs_of_nonneg (a := 1 - plateauBCF (K : ℝ) t)
            (by linarith [plateauBCF_le_one (K : ℝ) t])]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t)
          (by linarith [plateauBCF_le_one (K : ℝ) t])
      refine hmono_t.trans_eq ?_
      rw [integral_const_mul,
        integral_sub (integrable_const 1) ((plateauBCF (K : ℝ)).integrable _),
        integral_const, smul_eq_mul, probReal_univ, one_mul, youngPairing_apply]
    calc |∫ t, (f t - (f * plateauBCF (K : ℝ)) t) ∂(νRaw x)| * |gB x|
        ≤ ‖f‖ * (1 - youngPairing (νRaw x) (plateauBCF (K : ℝ))) * B :=
          mul_le_mul hinner (hgB_le x) (abs_nonneg _)
            (mul_nonneg (norm_nonneg f)
              (zero_le_one_sub_youngPairing_plateauBCF hνRaw_ym (K : ℝ) x))
      _ = ‖f‖ * B * (1 - youngPairing (νRaw x) (plateauBCF (K : ℝ))) := by ring
  exact hmono.trans_eq (integral_const_mul _ _)

end ProhorovHelpers

section Prohorov

/-- **Prohorov's theorem for $L^\infty$-bounded Young measures**: every sequence of bounded Young
measures of radius `R` on a countably generated $\sigma$-finite measure space admits a narrowly
convergent subsequence in `BoundedYoungMeasure α μ R`. -/
theorem exists_subseq_tendstoNarrowly_of_Linf_bdd {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] {μ : Measure α} [SigmaFinite μ] {R : ℝ}
    (ν : ℕ → BoundedYoungMeasure α μ R) :
    ∃ (φ : ℕ → ℕ) (ν₀ : BoundedYoungMeasure α μ R),
      StrictMono φ ∧ Tendsto φ atTop atTop ∧ Tendsto (fun k ↦ ν (φ k)) atTop (𝓝 ν₀) := by
  obtain ⟨φ, η, hφ, hη, hlim⟩ :=
    exists_subseq_tendsto_youngMeasure_of_sigmaFinite (μ := μ) (fun n ↦ (ν n).isBounded)
  refine ⟨φ, ⟨η, hη⟩, hφ, hφ.tendsto_atTop, ?_⟩
  exact BoundedYoungMeasure.tendsto_iff_tendstoNarrowly.mpr fun f g hg ↦ hlim f f.continuous g hg

/-- **Prohorov's theorem (Lemma `\label{prohorov's theorem}`)**: every $L^1(μ)$-bounded sequence of
measurable functions `u n : α → ℝ` on a countably generated finite measure space `(α, μ)` admits a
strictly increasing subsequence `φ` and a Young measure `ν₀` such that the Dirac Young measures
`x ↦ Measure.dirac (u (φ k) x)` converge narrowly to `ν₀`. -/
theorem exists_subseq_tendstoNarrowly_of_L1_bdd {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → α → ℝ} (hu_meas : ∀ n, Measurable (u n)) (hu_int : ∀ n, Integrable (u n) μ)
    {M : ℝ} (hu_bdd : ∀ n, ∫ x, |u n x| ∂μ ≤ M) :
    ∃ (φ : ℕ → ℕ) (ν₀ : YoungMeasureSpace α μ),
      StrictMono φ ∧
      TendstoNarrowly μ (fun k x ↦ Measure.dirac (u (φ k) x)) ν₀.toFun := by
  let v : ℕ → α → ℝ := fun n x ↦ sqzMap (u n x)
  have hv_meas : ∀ n, Measurable (v n) := fun n ↦ measurable_sqzMap.comp (hu_meas n)
  have hv_bdd : ∀ n, IsBoundedYoungMeasure μ (fun x ↦ Measure.dirac (v n x)) 1 := fun n ↦
    IsBoundedYoungMeasure.dirac zero_le_one (hv_meas n)
      (.of_forall fun x ↦ abs_sqzMap_le_one (u n x))
  obtain ⟨φ, η, hφ, hη, hlim⟩ :=
    exists_subseq_tendsto_youngMeasure_of_sigmaFinite (μ := μ) hv_bdd
  have hae_open := ae_sqz_open_of_L1_bdd hu_meas hu_int hu_bdd hη hlim
  let νRaw : α → Measure ℝ := fun x ↦ (η x).map unsqzMap
  have hνRaw_ym : IsYoungMeasure νRaw := by
    refine ⟨fun x ↦ ?_, fun s hs ↦ ?_⟩
    · have := hη.isYoungMeasure.isProbabilityMeasure x
      exact ⟨by rw [Measure.map_apply measurable_unsqzMap MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    · simp_rw [νRaw, Measure.map_apply measurable_unsqzMap hs]
      exact hη.isYoungMeasure.measurable_apply (measurable_unsqzMap hs)
  refine ⟨φ, ⟨νRaw, hνRaw_ym⟩, hφ, fun f g hg ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hg_clamp := tendsto_integral_abs_sub_clampVal hg
  let δ : ℝ := ε / (6 * (‖f‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨Bnat, hBnat⟩ := Metric.tendsto_atTop.1 hg_clamp δ hδ
  let B : ℝ := (Bnat : ℝ)
  have hB_nn : 0 ≤ B := Nat.cast_nonneg Bnat
  have hBg : ‖f‖ * ∫ x, |g x - clampVal B (g x)| ∂μ < ε / 6 := by
    have h1 := hBnat Bnat le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h1
    calc ‖f‖ * ∫ x, |g x - clampVal B (g x)| ∂μ ≤ ‖f‖ * δ :=
          mul_le_mul_of_nonneg_left h1.le (norm_nonneg f)
      _ < ε / 6 := by
          simp only [δ]
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)]
          nlinarith [norm_nonneg f]
  let gB : α → ℝ := fun x ↦ clampVal B (g x)
  have hgB_int : Integrable gB μ :=
    Integrable.mono' hg.abs
      ((continuous_clampVal B).comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_clampVal_le_abs hB_nn (g x))
  have hgB_le : ∀ x, |gB x| ≤ B := fun x ↦ abs_clampVal_le hB_nn (g x)
  have htail_lim : Tendsto (fun K : ℕ ↦ ∫ x, (1 - youngPairing (νRaw x) (plateauBCF (K : ℝ))) ∂μ)
      atTop (𝓝 0) :=
    tendsto_integral_one_sub_plateauBCF hνRaw_ym
  let τ : ℝ := ε / (6 * (‖f‖ + 1) * (B + 1))
  have hτ : 0 < τ := by positivity
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 htail_lim τ hτ
  let K₂ : ℕ := Nat.ceil ((M + 1) / τ) + 1
  let K : ℕ := max K₁ (max K₂ 1)
  have hK_ge1 : 1 ≤ K := le_max_right K₁ _ |>.trans' (le_max_right K₂ 1)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_ge1
  have hν_tail : ∫ x, (1 - youngPairing (νRaw x) (plateauBCF (K : ℝ))) ∂μ < τ := by
    have hk := hK₁ K (le_max_left K₁ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦
      zero_le_one_sub_youngPairing_plateauBCF hνRaw_ym (K : ℝ) x)] at hk
  have hM_div_K : M / (K : ℝ) < τ := by
    have hK₂_le : (M + 1) / τ < (K : ℝ) := by
      have hceil : (M + 1) / τ ≤ (Nat.ceil ((M + 1) / τ) : ℝ) := Nat.le_ceil _
      have hnat : Nat.ceil ((M + 1) / τ) + 1 ≤ K := (le_max_left K₂ 1).trans (le_max_right K₁ _)
      have hcast : (Nat.ceil ((M + 1) / τ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hnat
      linarith
    rw [div_lt_iff₀ hτ] at hK₂_le
    rw [div_lt_iff₀ hK_pos]
    linarith
  have h_mid : Tendsto (fun k ↦ ∫ x, (squeezeTestBCF f K) (v (φ k) x) * gB x ∂μ) atTop
      (𝓝 (∫ x, youngPairing (η x) (squeezeTestBCF f K) * gB x ∂μ)) := by
    have ht := hlim (squeezeTestBCF f K) (squeezeTestBCF f K).continuous gB hgB_int
    simpa only [youngPairing_dirac] using ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h_mid (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hdir_g : |∫ x, youngPairing (Measure.dirac (u (φ k) x)) f * g x ∂μ -
      ∫ x, youngPairing (Measure.dirac (u (φ k) x)) f * gB x ∂μ| < ε / 6 :=
    (abs_integral_youngPairing_mul_sub_clamp_le
      (isYoungMeasure_dirac (hu_meas (φ k))) f hg hB_nn).trans_lt hBg
  have hν_g : |∫ x, youngPairing (νRaw x) f * g x ∂μ -
      ∫ x, youngPairing (νRaw x) f * gB x ∂μ| < ε / 6 :=
    (abs_integral_youngPairing_mul_sub_clamp_le hνRaw_ym f hg hB_nn).trans_lt hBg
  have hfB_τ : ‖f‖ * B * τ < ε / 6 := by
    have hratio : ‖f‖ * B / ((‖f‖ + 1) * (B + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [norm_nonneg f, hB_nn]
    have heq : ‖f‖ * B * τ = (‖f‖ * B / ((‖f‖ + 1) * (B + 1))) * (ε / 6) := by
      simp only [τ]
      field_simp
    rw [heq]
    exact mul_lt_of_lt_one_left (by positivity) hratio
  have hdir_plat : |∫ x, youngPairing (Measure.dirac (u (φ k) x)) f * gB x ∂μ -
      ∫ x, (squeezeTestBCF f K) (v (φ k) x) * gB x ∂μ| < ε / 6 := by
    have hb := abs_integral_dirac_sub_squeeze_le f (hu_meas (φ k)) (hu_int (φ k))
      hgB_int hB_nn hgB_le hK_ge1
    refine hb.trans_lt ?_
    have hlt : ‖f‖ * B * ((∫ x, |u (φ k) x| ∂μ) / (K : ℝ)) ≤ ‖f‖ * B * τ := by
      gcongr
      exact (div_le_div_of_nonneg_right (hu_bdd (φ k)) hK_pos.le).trans hM_div_K.le
    exact hlt.trans_lt hfB_τ
  have hν_plat : |∫ x, youngPairing (νRaw x) f * gB x ∂μ -
      ∫ x, youngPairing (η x) (squeezeTestBCF f K) * gB x ∂μ| < ε / 6 := by
    have hb := abs_integral_unsqz_sub_squeeze_le f hae_open (rfl : νRaw = _) hνRaw_ym
      hgB_int hB_nn hgB_le K
    refine hb.trans_lt ?_
    have hle : ‖f‖ * B * ∫ x, (1 - youngPairing (νRaw x) (plateauBCF (K : ℝ))) ∂μ ≤
        ‖f‖ * B * τ := by
      gcongr
    exact hle.trans_lt hfB_τ
  have hmid_lt : |∫ x, (squeezeTestBCF f K) (v (φ k) x) * gB x ∂μ -
      ∫ x, youngPairing (η x) (squeezeTestBCF f K) * gB x ∂μ| < ε / 3 := by
    simpa only [Real.dist_eq] using hN k hk
  change dist (∫ x, youngPairing (Measure.dirac (u (φ k) x)) f * g x ∂μ)
      (∫ x, youngPairing (νRaw x) f * g x ∂μ) < ε
  rw [Real.dist_eq]
  rw [abs_sub_comm] at hν_g hν_plat
  linarith [
    abs_sub_le (∫ x, youngPairing (Measure.dirac (u (φ k) x)) f * g x ∂μ)
      (∫ x, youngPairing (Measure.dirac (u (φ k) x)) f * gB x ∂μ)
      (∫ x, youngPairing (νRaw x) f * g x ∂μ),
    abs_sub_le (∫ x, youngPairing (Measure.dirac (u (φ k) x)) f * gB x ∂μ)
      (∫ x, (squeezeTestBCF f K) (v (φ k) x) * gB x ∂μ)
      (∫ x, youngPairing (νRaw x) f * g x ∂μ),
    abs_sub_le (∫ x, (squeezeTestBCF f K) (v (φ k) x) * gB x ∂μ)
      (∫ x, youngPairing (η x) (squeezeTestBCF f K) * gB x ∂μ)
      (∫ x, youngPairing (νRaw x) f * g x ∂μ),
    abs_sub_le (∫ x, youngPairing (η x) (squeezeTestBCF f K) * gB x ∂μ)
      (∫ x, youngPairing (νRaw x) f * gB x ∂μ)
      (∫ x, youngPairing (νRaw x) f * g x ∂μ)]

/-- Topological convergence version of `exists_subseq_tendstoNarrowly_of_L1_bdd` in
`YoungMeasureSpace α μ`. -/
theorem exists_subseq_tendsto_youngMeasureSpace_of_L1_bdd {α : Type*} [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α] {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → α → ℝ} (hu_meas : ∀ n, Measurable (u n)) (hu_int : ∀ n, Integrable (u n) μ)
    {M : ℝ} (hu_bdd : ∀ n, ∫ x, |u n x| ∂μ ≤ M) :
    ∃ (φ : ℕ → ℕ) (ν₀ : YoungMeasureSpace α μ),
      StrictMono φ ∧
      Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac (u (φ k) x),
        isYoungMeasure_dirac (hu_meas (φ k))⟩ : YoungMeasureSpace α μ))
        atTop (𝓝 ν₀) := by
  obtain ⟨φ, ν₀, hφ, hlim⟩ := exists_subseq_tendstoNarrowly_of_L1_bdd hu_meas hu_int hu_bdd
  exact ⟨φ, ν₀, hφ, YoungMeasureSpace.tendsto_iff_tendstoNarrowly.mpr hlim⟩

/-- Specialization of Prohorov's theorem to sequences of discrete step graph functions
`stepGraphFunction (m n) (u n)` with uniform discrete `L¹` bound `(1 / m n) * ∑ i, |u n i| ≤ M`. -/
theorem exists_subseq_tendstoNarrowly_stepGraphFunction_of_L1_bdd {m : ℕ → ℕ}
    (hm : ∀ n, 0 < m n) (u : ∀ n, Fin (m n) → ℝ) {M : ℝ}
    (hu_bdd : ∀ n, (1 / (m n : ℝ)) * ∑ i : Fin (m n), |u n i| ≤ M) :
    ∃ (φ : ℕ → ℕ) (ν₀ : YoungMeasureSpace ℝ unitMeasure),
      StrictMono φ ∧
      TendstoNarrowly unitMeasure
        (fun k x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x)) ν₀.toFun := by
  let g : ℕ → ℝ → ℝ := fun n x ↦ stepGraphFunction (m n) (u n) x
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ measurable_stepGraphFunction (m n) (u n)
  have hg_int : ∀ n, Integrable (g n) unitMeasure := fun n ↦
    Integrable.of_bound (hg_meas n).aestronglyMeasurable
      (∑ i : Fin (m n), |u n i|) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_stepGraphFunction_le_sum (u n) x)
  have hg_bdd : ∀ n, ∫ x, |g n x| ∂unitMeasure ≤ M := fun n ↦ by
    change ∫ x, abs (stepGraphFunction (m n) (u n) x) ∂unitMeasure ≤ M
    rw [integral_comp_stepGraphFunction (hm n) (u n) abs]
    exact hu_bdd n
  obtain ⟨φ, ν₀, hφ, hlim⟩ :=
    exists_subseq_tendstoNarrowly_of_L1_bdd (α := ℝ) (μ := unitMeasure) hg_meas hg_int hg_bdd
  exact ⟨φ, ν₀, hφ, hlim⟩

end Prohorov

end Papers.arxiv_2408_00422
