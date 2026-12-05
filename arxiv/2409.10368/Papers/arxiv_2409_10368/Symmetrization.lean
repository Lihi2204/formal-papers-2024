module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryeh Kontorovich, "On the tensorization of
   the variational distance", arXiv:2409.10368, https://arxiv.org/abs/2409.10368, DOI:
   https://doi.org/10.1214/25-ecp680. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10368.Defs

import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation

/-!
# Binary Symmetrizing Kernel and Symmetrization Lemma (`arXiv:2409.10368`)

Constructs the binary symmetrizing Markov kernel `symmetrizedKernel` on `Fin 2`, verifies its
stochastic-matrix entries and coordinate pushforward laws sending
`bernoulliMeasure (1 : Fin 2) 0 p` and `bernoulliMeasure (1 : Fin 2) 0 q` to
`bernoulliMeasure (1 : Fin 2) 0 (symmetrizedUpperParam p q)` and
`bernoulliMeasure (1 : Fin 2) 0 (symmetrizedLowerParam p q)`, and proves the symmetrization
lemma reducing total-variation lower bounds for general product Bernoulli distributions to the
symmetric case `p̂ + q̂ = 1`.

## Main declarations

* `Papers.arxiv_2409_10368.symmetrizedKernel`,
  `Papers.arxiv_2409_10368.symmetrizedKernel_def`,
  `Papers.arxiv_2409_10368.instIsMarkovKernelSymmetrizedKernel`:
  binary symmetrizing Markov kernel `Fin 2 → Measure (Fin 2)` realizing the stochastic matrix
  `M_{p,q}`.
* `Papers.arxiv_2409_10368.symmetrizedKernel_real_one_one_of_lt`,
  `Papers.arxiv_2409_10368.symmetrizedKernel_real_one_zero_of_lt`,
  `Papers.arxiv_2409_10368.symmetrizedKernel_real_zero_one_of_lt`,
  `Papers.arxiv_2409_10368.symmetrizedKernel_real_zero_zero_of_lt`:
  exact stochastic-matrix transition probabilities in the regime `(q : ℝ) < p`.
* `Papers.arxiv_2409_10368.symmetrizedKernel_comp_left`,
  `Papers.arxiv_2409_10368.symmetrizedKernel_comp_right`:
  coordinate pushforward identities `symmetrizedKernel p q ∘ₘ Ber(p) = Ber(p̂)` and
  `symmetrizedKernel p q ∘ₘ Ber(q) = Ber(q̂)` for all `p, q : unitInterval`.
* `Papers.arxiv_2409_10368.half_abs_sub_le_symmetrizedGamma`,
  `Papers.arxiv_2409_10368.half_norm_marginalTvSeq_le_symmetrized`,
  `Papers.arxiv_2409_10368.probTvDist_symmetrized_bernoulliProduct_le`,
  `Papers.arxiv_2409_10368.symmetrization_bernoulliProduct`,
  `Papers.arxiv_2409_10368.exists_nontrivial_symmetrization_witness`:
  coordinatewise and Euclidean `ℓ²` symmetrization lower bounds, product total-variation
  contraction via `Kernel.parallelPi` and `probTvDist_pi_comp_le`, and an explicit asymmetric
  `Fin 2` witness exhibiting strict contraction.

## Source correspondence

In `ell2tv-arxiv.tex` (`arXiv:2409.10368`):
* `\label{eq:M}`: `symmetrizedKernel`, `symmetrizedKernel_def`,
  `instIsMarkovKernelSymmetrizedKernel`, `symmetrizedKernel_real_one_one_of_lt`,
  `symmetrizedKernel_real_one_zero_of_lt`, `symmetrizedKernel_real_zero_one_of_lt`,
  `symmetrizedKernel_real_zero_zero_of_lt`, `symmetrizedKernel_comp_left`,
  `symmetrizedKernel_comp_right`.
* `\label{eq:pqhatell1}`: `half_abs_sub_le_symmetrizedGamma`,
  `half_norm_marginalTvSeq_le_symmetrized`.
* `\label{eq:pqhattv}` and `\label{lem:sym}`: `probTvDist_symmetrized_bernoulliProduct_le`,
  `half_abs_sub_le_symmetrizedGamma`, `half_norm_marginalTvSeq_le_symmetrized`, and
  `symmetrization_bernoulliProduct`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_10368

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

/-! ### Symmetrizing binary Markov kernel -/

section SymmetrizedKernel

private lemma two_sub_add_div_le_half (p q : unitInterval) :
    (2 - (p : ℝ) - q) / (2 * (1 + |(p : ℝ) + q - 1|)) ≤ 1 / 2 := by
  have hp := p.prop
  have hq := q.prop
  have hd : 0 < 2 * (1 + |(p : ℝ) + q - 1|) := by positivity
  rw [div_le_iff₀ hd]
  rcases abs_cases ((p : ℝ) + q - 1) with ⟨habs, _⟩ | ⟨habs, _⟩
  · linarith [hp.1, hp.2, hq.1, hq.2]
  · linarith [hp.1, hp.2, hq.1, hq.2]

private lemma add_div_le_half (p q : unitInterval) :
    ((p : ℝ) + q) / (2 * (1 + |(p : ℝ) + q - 1|)) ≤ 1 / 2 := by
  have hp := p.prop
  have hq := q.prop
  have hd : 0 < 2 * (1 + |(p : ℝ) + q - 1|) := by positivity
  rw [div_le_iff₀ hd]
  rcases abs_cases ((p : ℝ) + q - 1) with ⟨habs, _⟩ | ⟨habs, _⟩
  · linarith [hp.1, hp.2, hq.1, hq.2]
  · linarith [hp.1, hp.2, hq.1, hq.2]

private noncomputable def symmetrizedPosParam (p q : unitInterval) (b : Fin 2) : unitInterval :=
  if b = 1 then
    ⟨1 / 2 + (2 - (p : ℝ) - q) / (2 * (1 + |(p : ℝ) + q - 1|)), by
      have hp := p.prop
      have hq := q.prop
      have hd : 0 < 2 * (1 + |(p : ℝ) + q - 1|) := by positivity
      have hdiv := two_sub_add_div_le_half p q
      exact ⟨add_nonneg (by norm_num) (div_nonneg (by linarith [hp.2, hq.2]) hd.le),
        by linarith⟩⟩
  else
    ⟨1 / 2 - ((p : ℝ) + q) / (2 * (1 + |(p : ℝ) + q - 1|)), by
      have hp := p.prop
      have hq := q.prop
      have hd : 0 < 2 * (1 + |(p : ℝ) + q - 1|) := by positivity
      have hdiv := add_div_le_half p q
      exact ⟨by linarith,
        (sub_le_self _ (div_nonneg (by linarith [hp.1, hq.1]) hd.le)).trans (by norm_num)⟩⟩

/-- **Symmetrizing binary Markov kernel** on `Fin 2` associated with `p, q : unitInterval`.
When `(q : ℝ) ≤ p`, input `1` transitions to `1` with probability
`1 / 2 + (2 - p - q) / (2 * (1 + |p + q - 1|))` and input `0` transitions to `1` with probability
`1 / 2 - (p + q) / (2 * (1 + |p + q - 1|))`. When `p < q`, the input bit is first complemented via
`b ↦ 1 - b` and the same kernel is applied to `(unitInterval.symm p, unitInterval.symm q)`. -/
noncomputable def symmetrizedKernel (p q : unitInterval) : Kernel (Fin 2) (Fin 2) :=
  { toFun := fun b ↦
      if (q : ℝ) ≤ p then bernoulliMeasure (1 : Fin 2) 0 (symmetrizedPosParam p q b)
      else bernoulliMeasure (1 : Fin 2) 0
        (symmetrizedPosParam (unitInterval.symm p) (unitInterval.symm q) (1 - b))
    measurable' := Measurable.of_discrete }

/-- Definitional unfolding of `symmetrizedKernel`. -/
theorem symmetrizedKernel_def (p q : unitInterval) :
    symmetrizedKernel p q =
      { toFun := fun b ↦
          if (q : ℝ) ≤ p then
            bernoulliMeasure (1 : Fin 2) 0
              (if b = 1 then
                ⟨1 / 2 + (2 - (p : ℝ) - q) / (2 * (1 + |(p : ℝ) + q - 1|)), by
                  have hp := p.prop
                  have hq := q.prop
                  have hd : 0 < 2 * (1 + |(p : ℝ) + q - 1|) := by positivity
                  have hdiv := two_sub_add_div_le_half p q
                  exact ⟨add_nonneg (by norm_num) (div_nonneg (by linarith [hp.2, hq.2]) hd.le),
                    by linarith⟩⟩
              else
                ⟨1 / 2 - ((p : ℝ) + q) / (2 * (1 + |(p : ℝ) + q - 1|)), by
                  have hp := p.prop
                  have hq := q.prop
                  have hd : 0 < 2 * (1 + |(p : ℝ) + q - 1|) := by positivity
                  have hdiv := add_div_le_half p q
                  exact ⟨by linarith,
                    (sub_le_self _ (div_nonneg (by linarith [hp.1, hq.1]) hd.le)).trans
                      (by norm_num)⟩⟩)
          else
            bernoulliMeasure (1 : Fin 2) 0
              (if 1 - b = 1 then
                ⟨1 / 2 + (2 - (unitInterval.symm p : ℝ) - unitInterval.symm q) /
                    (2 * (1 + |(unitInterval.symm p : ℝ) + unitInterval.symm q - 1|)), by
                  have hp := (unitInterval.symm p).prop
                  have hq := (unitInterval.symm q).prop
                  have hd : 0 < 2 * (1 + |(unitInterval.symm p : ℝ) +
                      unitInterval.symm q - 1|) := by positivity
                  have hdiv := two_sub_add_div_le_half (unitInterval.symm p) (unitInterval.symm q)
                  exact ⟨add_nonneg (by norm_num) (div_nonneg (by linarith [hp.2, hq.2]) hd.le),
                    by linarith⟩⟩
              else
                ⟨1 / 2 - ((unitInterval.symm p : ℝ) + unitInterval.symm q) /
                    (2 * (1 + |(unitInterval.symm p : ℝ) + unitInterval.symm q - 1|)), by
                  have hp := (unitInterval.symm p).prop
                  have hq := (unitInterval.symm q).prop
                  have hd : 0 < 2 * (1 + |(unitInterval.symm p : ℝ) +
                      unitInterval.symm q - 1|) := by positivity
                  have hdiv := add_div_le_half (unitInterval.symm p) (unitInterval.symm q)
                  exact ⟨by linarith,
                    (sub_le_self _ (div_nonneg (by linarith [hp.1, hq.1]) hd.le)).trans
                      (by norm_num)⟩⟩)
        measurable' := Measurable.of_discrete } := by
  rfl

/-- `symmetrizedKernel p q` is a Markov kernel for all `p, q : unitInterval`. -/
instance instIsMarkovKernelSymmetrizedKernel (p q : unitInterval) :
    IsMarkovKernel (symmetrizedKernel p q) :=
  ⟨fun b ↦ by
    change IsProbabilityMeasure
      (if (q : ℝ) ≤ p then bernoulliMeasure (1 : Fin 2) 0 (symmetrizedPosParam p q b)
       else bernoulliMeasure (1 : Fin 2) 0
        (symmetrizedPosParam (unitInterval.symm p) (unitInterval.symm q) (1 - b)))
    split_ifs
    · infer_instance
    · infer_instance⟩

private lemma symmetrizedKernel_apply_of_le {p q : unitInterval} (hpq : (q : ℝ) ≤ p) (b : Fin 2) :
    symmetrizedKernel p q b = bernoulliMeasure (1 : Fin 2) 0 (symmetrizedPosParam p q b) := by
  change (if (q : ℝ) ≤ p then bernoulliMeasure (1 : Fin 2) 0 (symmetrizedPosParam p q b)
    else _) = _
  simp only [hpq, ↓reduceIte]

private lemma symmetrizedKernel_apply_of_lt {p q : unitInterval} (hpq : (p : ℝ) < q) (b : Fin 2) :
    symmetrizedKernel p q b =
      bernoulliMeasure (1 : Fin 2) 0
        (symmetrizedPosParam (unitInterval.symm p) (unitInterval.symm q) (1 - b)) := by
  change (if (q : ℝ) ≤ p then _
    else bernoulliMeasure (1 : Fin 2) 0
      (symmetrizedPosParam (unitInterval.symm p) (unitInterval.symm q) (1 - b))) = _
  simp only [not_le_of_gt hpq, ↓reduceIte]

private lemma symmetrizedPosParam_one_coe (p q : unitInterval) :
    (symmetrizedPosParam p q 1 : ℝ) =
      1 / 2 + (2 - (p : ℝ) - q) / (2 * (1 + |(p : ℝ) + q - 1|)) :=
  rfl

private lemma symmetrizedPosParam_zero_coe (p q : unitInterval) :
    (symmetrizedPosParam p q 0 : ℝ) =
      1 / 2 - ((p : ℝ) + q) / (2 * (1 + |(p : ℝ) + q - 1|)) := by
  simp [symmetrizedPosParam]

/-- Exact `(1, 1)` transition entry of `symmetrizedKernel` when `(q : ℝ) < p`. -/
theorem symmetrizedKernel_real_one_one_of_lt {p q : unitInterval} (hpq : (q : ℝ) < p) :
    (symmetrizedKernel p q 1).real {1} =
      1 / 2 + ((symmetrizedGamma p q : ℝ) / ((p : ℝ) - q)) * ((2 - (p : ℝ) - q) / 2) := by
  rw [symmetrizedKernel_apply_of_le hpq.le 1, bernoulliMeasure_fin2_real_one,
    symmetrizedPosParam_one_coe, symmetrizedGamma_coe, abs_of_pos (sub_pos.mpr hpq)]
  have hne : (p : ℝ) - q ≠ 0 := sub_ne_zero.mpr hpq.ne'
  have hd : 1 + |(p : ℝ) + q - 1| ≠ 0 := by positivity
  field_simp

/-- Exact `(1, 0)` transition entry of `symmetrizedKernel` when `(q : ℝ) < p`. -/
theorem symmetrizedKernel_real_one_zero_of_lt {p q : unitInterval} (hpq : (q : ℝ) < p) :
    (symmetrizedKernel p q 1).real {0} =
      1 / 2 - ((symmetrizedGamma p q : ℝ) / ((p : ℝ) - q)) * ((2 - (p : ℝ) - q) / 2) := by
  rw [symmetrizedKernel_apply_of_le hpq.le 1, bernoulliMeasure_fin2_real_zero,
    symmetrizedPosParam_one_coe, symmetrizedGamma_coe, abs_of_pos (sub_pos.mpr hpq)]
  have hne : (p : ℝ) - q ≠ 0 := sub_ne_zero.mpr hpq.ne'
  have hd : 1 + |(p : ℝ) + q - 1| ≠ 0 := by positivity
  field_simp
  ring

/-- Exact `(0, 1)` transition entry of `symmetrizedKernel` when `(q : ℝ) < p`. -/
theorem symmetrizedKernel_real_zero_one_of_lt {p q : unitInterval} (hpq : (q : ℝ) < p) :
    (symmetrizedKernel p q 0).real {1} =
      1 / 2 - ((symmetrizedGamma p q : ℝ) / ((p : ℝ) - q)) * (((p : ℝ) + q) / 2) := by
  rw [symmetrizedKernel_apply_of_le hpq.le 0, bernoulliMeasure_fin2_real_one,
    symmetrizedPosParam_zero_coe, symmetrizedGamma_coe, abs_of_pos (sub_pos.mpr hpq)]
  have hne : (p : ℝ) - q ≠ 0 := sub_ne_zero.mpr hpq.ne'
  have hd : 1 + |(p : ℝ) + q - 1| ≠ 0 := by positivity
  field_simp

/-- Exact `(0, 0)` transition entry of `symmetrizedKernel` when `(q : ℝ) < p`. -/
theorem symmetrizedKernel_real_zero_zero_of_lt {p q : unitInterval} (hpq : (q : ℝ) < p) :
    (symmetrizedKernel p q 0).real {0} =
      1 / 2 + ((symmetrizedGamma p q : ℝ) / ((p : ℝ) - q)) * (((p : ℝ) + q) / 2) := by
  rw [symmetrizedKernel_apply_of_le hpq.le 0, bernoulliMeasure_fin2_real_zero,
    symmetrizedPosParam_zero_coe, symmetrizedGamma_coe, abs_of_pos (sub_pos.mpr hpq)]
  have hne : (p : ℝ) - q ≠ 0 := sub_ne_zero.mpr hpq.ne'
  have hd : 1 + |(p : ℝ) + q - 1| ≠ 0 := by positivity
  field_simp
  ring

end SymmetrizedKernel

/-! ### Coordinate pushforward laws -/

section CoordinatePushforward

private lemma measure_fin2_eq_bernoulli_of_real_one {μ : Measure (Fin 2)}
    [IsProbabilityMeasure μ] {r : unitInterval} (h : μ.real {1} = (r : ℝ)) :
    μ = bernoulliMeasure (1 : Fin 2) 0 r := by
  have huniv : μ.real {0} + μ.real {1} = 1 := by
    have hcompl : ({0} : Set (Fin 2)) = {1}ᶜ := by
      ext b
      fin_cases b
      · simp
      · simp
    rw [hcompl, add_comm, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top μ {1}) (measure_ne_top μ {1}ᶜ),
      measure_add_measure_compl (measurableSet_singleton (1 : Fin 2)),
      ← measureReal_def, probReal_univ]
  have hr0 : μ.real {0} = (bernoulliMeasure (1 : Fin 2) 0 r).real {0} := by
    rw [bernoulliMeasure_fin2_real_zero]
    linarith
  have hr1 : μ.real {1} = (bernoulliMeasure (1 : Fin 2) 0 r).real {1} := by
    rw [bernoulliMeasure_fin2_real_one, h]
  have h0 : μ {0} = bernoulliMeasure (1 : Fin 2) 0 r {0} := by
    rw [measureReal_def, measureReal_def] at hr0
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hr0
  have h1 : μ {1} = bernoulliMeasure (1 : Fin 2) 0 r {1} := by
    rw [measureReal_def, measureReal_def] at hr1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hr1
  ext s _
  by_cases hs0 : (0 : Fin 2) ∈ s
  · by_cases hs1 : (1 : Fin 2) ∈ s
    · have hs : s = Set.univ := by
        ext b
        fin_cases b
        · simp [hs0]
        · simp [hs1]
      rw [hs, measure_univ, measure_univ]
    · have hs : s = {0} := by
        ext b
        fin_cases b
        · simp [hs0]
        · simp [hs1]
      rw [hs, h0]
  · by_cases hs1 : (1 : Fin 2) ∈ s
    · have hs : s = {1} := by
        ext b
        fin_cases b
        · simp [hs0]
        · simp [hs1]
      rw [hs, h1]
    · have hs : s = ∅ := by
        ext b
        fin_cases b
        · simp [hs0]
        · simp [hs1]
      rw [hs, measure_empty, measure_empty]

private lemma kernel_comp_bernoulli_real_one (κ : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel κ]
    (r : unitInterval) :
    (κ ∘ₘ bernoulliMeasure (1 : Fin 2) 0 r).real {1} =
      (r : ℝ) * (κ 1).real {1} + (1 - (r : ℝ)) * (κ 0).real {1} := by
  let μ : Measure (Fin 2) := bernoulliMeasure (1 : Fin 2) 0 r
  have hbind : (κ ∘ₘ μ) {1} = ∫⁻ b, κ b {1} ∂μ :=
    Measure.bind_apply (measurableSet_singleton 1) κ.aemeasurable
  have hcompl : ({0} : Set (Fin 2))ᶜ = {1} := by
    ext b
    fin_cases b
    · simp
    · simp
  have hint : ∫⁻ b, κ b {1} ∂μ = κ 0 {1} * μ {0} + κ 1 {1} * μ {1} := by
    rw [← lintegral_add_compl (fun b ↦ κ b {1}) (measurableSet_singleton (0 : Fin 2)), hcompl]
    have h0 : ∫⁻ b in ({0} : Set (Fin 2)), κ b {1} ∂μ = κ 0 {1} * μ {0} := by
      have hc : ∫⁻ b in ({0} : Set (Fin 2)), κ b {1} ∂μ =
          ∫⁻ _ in ({0} : Set (Fin 2)), κ 0 {1} ∂μ :=
        setLIntegral_congr_fun (measurableSet_singleton (0 : Fin 2)) fun b hb ↦ by
          rw [mem_singleton_iff.mp hb]
      rw [hc, lintegral_const, Measure.restrict_apply_univ]
    have h1 : ∫⁻ b in ({1} : Set (Fin 2)), κ b {1} ∂μ = κ 1 {1} * μ {1} := by
      have hc : ∫⁻ b in ({1} : Set (Fin 2)), κ b {1} ∂μ =
          ∫⁻ _ in ({1} : Set (Fin 2)), κ 1 {1} ∂μ :=
        setLIntegral_congr_fun (measurableSet_singleton (1 : Fin 2)) fun b hb ↦ by
          rw [mem_singleton_iff.mp hb]
      rw [hc, lintegral_const, Measure.restrict_apply_univ]
    rw [h0, h1]
  rw [measureReal_def, hbind, hint, ENNReal.toReal_add
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp_rw [← measureReal_def]
  rw [bernoulliMeasure_fin2_real_zero, bernoulliMeasure_fin2_real_one]
  ring

private lemma symmetrizedPosParam_linear_comb_left {p q : unitInterval} (hpq : (q : ℝ) ≤ p) :
    (p : ℝ) * (symmetrizedPosParam p q 1 : ℝ) +
        (1 - (p : ℝ)) * (symmetrizedPosParam p q 0 : ℝ) =
      (symmetrizedUpperParam p q : ℝ) := by
  rw [symmetrizedPosParam_one_coe, symmetrizedPosParam_zero_coe, symmetrizedUpperParam_coe,
    symmetrizedGamma_coe, abs_of_nonneg (sub_nonneg.mpr hpq)]
  have hd : 1 + |(p : ℝ) + q - 1| ≠ 0 := by positivity
  field_simp
  ring

private lemma symmetrizedPosParam_linear_comb_right {p q : unitInterval} (hpq : (q : ℝ) ≤ p) :
    (q : ℝ) * (symmetrizedPosParam p q 1 : ℝ) +
        (1 - (q : ℝ)) * (symmetrizedPosParam p q 0 : ℝ) =
      (symmetrizedLowerParam p q : ℝ) := by
  rw [symmetrizedPosParam_one_coe, symmetrizedPosParam_zero_coe, symmetrizedLowerParam_coe,
    symmetrizedGamma_coe, abs_of_nonneg (sub_nonneg.mpr hpq)]
  have hd : 1 + |(p : ℝ) + q - 1| ≠ 0 := by positivity
  field_simp
  ring

/-- Left coordinate pushforward law for `symmetrizedKernel`:
`symmetrizedKernel p q ∘ₘ Ber(p) = Ber(p̂)`. -/
@[simp, grind =] theorem symmetrizedKernel_comp_left (p q : unitInterval) :
    symmetrizedKernel p q ∘ₘ bernoulliMeasure (1 : Fin 2) 0 p =
      bernoulliMeasure (1 : Fin 2) 0 (symmetrizedUpperParam p q) := by
  refine measure_fin2_eq_bernoulli_of_real_one ?_
  rw [kernel_comp_bernoulli_real_one]
  by_cases hpq : (q : ℝ) ≤ p
  · rw [symmetrizedKernel_apply_of_le hpq 1, symmetrizedKernel_apply_of_le hpq 0,
      bernoulliMeasure_fin2_real_one, bernoulliMeasure_fin2_real_one]
    exact symmetrizedPosParam_linear_comb_left hpq
  · have hlt : (p : ℝ) < q := lt_of_not_ge hpq
    have hpq' : (unitInterval.symm q : ℝ) ≤ unitInterval.symm p := by
      simp only [unitInterval.coe_symm_eq]
      linarith
    rw [symmetrizedKernel_apply_of_lt hlt 1, symmetrizedKernel_apply_of_lt hlt 0,
      show (1 : Fin 2) - 1 = 0 by decide, show (1 : Fin 2) - 0 = 1 by decide,
      bernoulliMeasure_fin2_real_one, bernoulliMeasure_fin2_real_one]
    have hswap : (p : ℝ) *
          (symmetrizedPosParam (unitInterval.symm p) (unitInterval.symm q) 0 : ℝ) +
        (1 - (p : ℝ)) *
          (symmetrizedPosParam (unitInterval.symm p) (unitInterval.symm q) 1 : ℝ) =
        (unitInterval.symm p : ℝ) *
            (symmetrizedPosParam (unitInterval.symm p) (unitInterval.symm q) 1 : ℝ) +
          (1 - (unitInterval.symm p : ℝ)) *
            (symmetrizedPosParam (unitInterval.symm p) (unitInterval.symm q) 0 : ℝ) := by
      rw [unitInterval.coe_symm_eq]
      ring
    rw [hswap, symmetrizedPosParam_linear_comb_left hpq', symmetrizedUpperParam_coe,
      symmetrizedUpperParam_coe, symmetrizedGamma_symm_symm]

/-- Right coordinate pushforward law for `symmetrizedKernel`:
`symmetrizedKernel p q ∘ₘ Ber(q) = Ber(q̂)`. -/
@[simp, grind =] theorem symmetrizedKernel_comp_right (p q : unitInterval) :
    symmetrizedKernel p q ∘ₘ bernoulliMeasure (1 : Fin 2) 0 q =
      bernoulliMeasure (1 : Fin 2) 0 (symmetrizedLowerParam p q) := by
  refine measure_fin2_eq_bernoulli_of_real_one ?_
  rw [kernel_comp_bernoulli_real_one]
  by_cases hpq : (q : ℝ) ≤ p
  · rw [symmetrizedKernel_apply_of_le hpq 1, symmetrizedKernel_apply_of_le hpq 0,
      bernoulliMeasure_fin2_real_one, bernoulliMeasure_fin2_real_one]
    exact symmetrizedPosParam_linear_comb_right hpq
  · have hlt : (p : ℝ) < q := lt_of_not_ge hpq
    have hpq' : (unitInterval.symm q : ℝ) ≤ unitInterval.symm p := by
      simp only [unitInterval.coe_symm_eq]
      linarith
    rw [symmetrizedKernel_apply_of_lt hlt 1, symmetrizedKernel_apply_of_lt hlt 0,
      show (1 : Fin 2) - 1 = 0 by decide, show (1 : Fin 2) - 0 = 1 by decide,
      bernoulliMeasure_fin2_real_one, bernoulliMeasure_fin2_real_one]
    have hswap : (q : ℝ) *
          (symmetrizedPosParam (unitInterval.symm p) (unitInterval.symm q) 0 : ℝ) +
        (1 - (q : ℝ)) *
          (symmetrizedPosParam (unitInterval.symm p) (unitInterval.symm q) 1 : ℝ) =
        (unitInterval.symm q : ℝ) *
            (symmetrizedPosParam (unitInterval.symm p) (unitInterval.symm q) 1 : ℝ) +
          (1 - (unitInterval.symm q : ℝ)) *
            (symmetrizedPosParam (unitInterval.symm p) (unitInterval.symm q) 0 : ℝ) := by
      rw [unitInterval.coe_symm_eq]
      ring
    rw [hswap, symmetrizedPosParam_linear_comb_right hpq', symmetrizedLowerParam_coe,
      symmetrizedLowerParam_coe, symmetrizedGamma_symm_symm]

end CoordinatePushforward

/-! ### Symmetrization lemma -/

section SymmetrizationLemma

/-- Coordinatewise symmetrization lower bound:
`(1 / 2 : ℝ) * |(p : ℝ) - q| ≤ |(symmetrizedUpperParam p q : ℝ) - symmetrizedLowerParam p q|`. -/
theorem half_abs_sub_le_symmetrizedGamma (p q : unitInterval) :
    (1 / 2 : ℝ) * |(p : ℝ) - q| ≤
      |(symmetrizedUpperParam p q : ℝ) - symmetrizedLowerParam p q| := by
  rw [symmetrizedUpperParam_sub_symmetrizedLowerParam,
    abs_of_nonneg (unitInterval.nonneg (symmetrizedGamma p q)), symmetrizedGamma_coe]
  have hp := p.prop
  have hq := q.prop
  have hden_pos : 0 < 1 + |(p : ℝ) + q - 1| := by positivity
  have hden_le : 1 + |(p : ℝ) + q - 1| ≤ 2 := by
    rcases abs_cases ((p : ℝ) + q - 1) with ⟨habs, _⟩ | ⟨habs, _⟩
    · linarith [hp.1, hp.2, hq.1, hq.2]
    · linarith [hp.1, hp.2, hq.1, hq.2]
  rw [le_div_iff₀ hden_pos]
  nlinarith [abs_nonneg ((p : ℝ) - q)]

/-- Euclidean `ℓ²` symmetrization lower bound:
`(1 / 2 : ℝ) * ‖marginalTvSeq (fun i ↦ Ber(p i)) (fun i ↦ Ber(q i))‖ ≤
  ‖WithLp.toLp 2 fun i ↦ (symmetrizedUpperParam (p i) (q i) : ℝ) -
    symmetrizedLowerParam (p i) (q i)‖`. -/
theorem half_norm_marginalTvSeq_le_symmetrized {ι : Type*} [Fintype ι]
    (p q : ι → unitInterval) :
    (1 / 2 : ℝ) *
        ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
          (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))‖ ≤
      ‖WithLp.toLp 2 fun i ↦
        (symmetrizedUpperParam (p i) (q i) : ℝ) - symmetrizedLowerParam (p i) (q i)‖ := by
  have hlhs_nn : 0 ≤ (1 / 2 : ℝ) *
      ‖marginalTvSeq (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i))
        (fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i))‖ := by positivity
  have hrhs_nn : 0 ≤ ‖WithLp.toLp 2 fun i ↦
      (symmetrizedUpperParam (p i) (q i) : ℝ) - symmetrizedLowerParam (p i) (q i)‖ := by
    positivity
  refine (sq_le_sq₀ hlhs_nn hrhs_nn).mp ?_
  rw [mul_pow, norm_marginalTvSeq_sq, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [probTvDist_bernoulliMeasure_fin2]
  simp only [Real.norm_eq_abs]
  have hcoord := half_abs_sub_le_symmetrizedGamma (p i) (q i)
  have hsq := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hcoord
  linarith [show ((1 / 2 : ℝ) * |(p i : ℝ) - q i|) ^ 2 =
    (1 / 2 : ℝ) ^ 2 * |(p i : ℝ) - q i| ^ 2 by ring]

/-- Product total-variation symmetrization contraction: pushing forward `bernoulliProductMeasure p`
and `bernoulliProductMeasure q` through the coordinatewise Markov product kernel
`Kernel.parallelPi fun i ↦ symmetrizedKernel (p i) (q i)` yields
`probTvDist (bernoulliProductMeasure p̂) (bernoulliProductMeasure q̂) ≤
  probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q)`. -/
theorem probTvDist_symmetrized_bernoulliProduct_le {ι : Type*} [Fintype ι]
    (p q : ι → unitInterval) :
    probTvDist (bernoulliProductMeasure fun i ↦ symmetrizedUpperParam (p i) (q i))
        (bernoulliProductMeasure fun i ↦ symmetrizedLowerParam (p i) (q i)) ≤
      probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) := by
  let κ : ∀ _ : ι, Kernel (Fin 2) (Fin 2) := fun i ↦ symmetrizedKernel (p i) (q i)
  let P : ∀ _ : ι, Measure (Fin 2) := fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (p i)
  let Q : ∀ _ : ι, Measure (Fin 2) := fun i ↦ bernoulliMeasure (1 : Fin 2) 0 (q i)
  have hP : bernoulliProductMeasure (fun i ↦ symmetrizedUpperParam (p i) (q i)) =
      Measure.pi fun i ↦ κ i ∘ₘ P i := by
    rw [bernoulliProductMeasure_def]
    refine congrArg Measure.pi (funext fun i ↦ (symmetrizedKernel_comp_left (p i) (q i)).symm)
  have hQ : bernoulliProductMeasure (fun i ↦ symmetrizedLowerParam (p i) (q i)) =
      Measure.pi fun i ↦ κ i ∘ₘ Q i := by
    rw [bernoulliProductMeasure_def]
    refine congrArg Measure.pi (funext fun i ↦ (symmetrizedKernel_comp_right (p i) (q i)).symm)
  rw [hP, hQ, bernoulliProductMeasure_def, bernoulliProductMeasure_def]
  exact probTvDist_pi_comp_le κ P Q

/-- **Product Bernoulli symmetrization lemma**: for any finite index type `ι` and parameter
families `p, q : ι → unitInterval`, the conjugate symmetrized parameters
`p̂ i = symmetrizedUpperParam (p i) (q i)` and `q̂ i = symmetrizedLowerParam (p i) (q i)` satisfy
`(1 / 2) * |p_i - q_i| ≤ |p̂_i - q̂_i|` for every coordinate `i` together with the product
total-variation bound `probTvDist (Ber(p̂)) (Ber(q̂)) ≤ probTvDist (Ber(p)) (Ber(q))`. -/
theorem symmetrization_bernoulliProduct {ι : Type*} [Fintype ι] (p q : ι → unitInterval) :
    (∀ i, (1 / 2 : ℝ) * |(p i : ℝ) - q i| ≤
        |(symmetrizedUpperParam (p i) (q i) : ℝ) - symmetrizedLowerParam (p i) (q i)|) ∧
      probTvDist (bernoulliProductMeasure fun i ↦ symmetrizedUpperParam (p i) (q i))
          (bernoulliProductMeasure fun i ↦ symmetrizedLowerParam (p i) (q i)) ≤
        probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) :=
  ⟨fun i ↦ half_abs_sub_le_symmetrizedGamma (p i) (q i),
    probTvDist_symmetrized_bernoulliProduct_le p q⟩

private def fin2PairEquiv : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun ab i := if i = 0 then ab.1 else ab.2
  invFun x := (x 0, x 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv x := funext fun i ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rfl
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      rfl

private lemma fin2PairEquiv_apply (ab : Fin 2 × Fin 2) (i : Fin 2) :
    fin2PairEquiv ab i = if i = 0 then ab.1 else ab.2 :=
  rfl

/-- Concrete asymmetric witness on `Fin 2` (`p = ![1 / 2, 1 / 2]`, `q = ![0, 0]`) demonstrating
that `symmetrization_bernoulliProduct` maps a strictly asymmetric pair `(p i : ℝ) + q i ≠ 1` to
conjugate parameters `(p̂, q̂) = (![2 / 3, 2 / 3], ![1 / 3, 1 / 3])` with strictly positive
symmetrized product TV `1 / 3` and strict contraction below the original product TV `3 / 4`. -/
theorem exists_nontrivial_symmetrization_witness :
    ∃ p q : Fin 2 → unitInterval,
      (∀ i, (p i : ℝ) + q i ≠ 1) ∧
      (∀ i, (1 / 2 : ℝ) * |(p i : ℝ) - q i| <
        |(symmetrizedUpperParam (p i) (q i) : ℝ) - symmetrizedLowerParam (p i) (q i)|) ∧
      0 < probTvDist (bernoulliProductMeasure fun i ↦ symmetrizedUpperParam (p i) (q i))
          (bernoulliProductMeasure fun i ↦ symmetrizedLowerParam (p i) (q i)) ∧
      probTvDist (bernoulliProductMeasure fun i ↦ symmetrizedUpperParam (p i) (q i))
          (bernoulliProductMeasure fun i ↦ symmetrizedLowerParam (p i) (q i)) <
        probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) := by
  let p : Fin 2 → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
  let q : Fin 2 → unitInterval := fun _ ↦ 0
  have hgamma (i : Fin 2) : (symmetrizedGamma (p i) (q i) : ℝ) = 1 / 3 := by
    rw [symmetrizedGamma_coe]
    change |(1 / 2 : ℝ) - 0| / (1 + |(1 / 2 : ℝ) + 0 - 1|) = 1 / 3
    norm_num
  have hpHat (i : Fin 2) : (symmetrizedUpperParam (p i) (q i) : ℝ) = 2 / 3 := by
    rw [symmetrizedUpperParam_coe, hgamma i]
    norm_num
  have hqHat (i : Fin 2) : (symmetrizedLowerParam (p i) (q i) : ℝ) = 1 / 3 := by
    rw [symmetrizedLowerParam_coe, hgamma i]
    norm_num
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have htv_symm :
      probTvDist (bernoulliProductMeasure fun i ↦ symmetrizedUpperParam (p i) (q i))
        (bernoulliProductMeasure fun i ↦ symmetrizedLowerParam (p i) (q i)) = 1 / 3 := by
    rw [InformationTheory.probTvDist_eq_one_sub_sum_min, ← fin2PairEquiv.sum_comp,
      Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two, bernoulliProductMeasure_real_singleton, Fin.prod_univ_two,
      fin2PairEquiv_apply]
    simp only [h10, ↓reduceIte, bernoulliMeasure_fin2_real_zero,
      bernoulliMeasure_fin2_real_one, hpHat, hqHat]
    norm_num
  have htv_orig :
      probTvDist (bernoulliProductMeasure p) (bernoulliProductMeasure q) = 3 / 4 := by
    rw [InformationTheory.probTvDist_eq_one_sub_sum_min, ← fin2PairEquiv.sum_comp,
      Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two, bernoulliProductMeasure_real_singleton, Fin.prod_univ_two,
      fin2PairEquiv_apply]
    simp only [h10, ↓reduceIte, bernoulliMeasure_fin2_real_zero,
      bernoulliMeasure_fin2_real_one]
    change 1 -
        ((min ((1 - (1 / 2 : ℝ)) * (1 - 1 / 2)) ((1 - 0) * (1 - 0)) +
            min ((1 - (1 / 2 : ℝ)) * (1 / 2)) ((1 - 0) * 0)) +
          (min ((1 / 2 : ℝ) * (1 - 1 / 2)) (0 * (1 - 0)) +
            min ((1 / 2 : ℝ) * (1 / 2)) (0 * 0))) = 3 / 4
    norm_num
  refine ⟨p, q, ?_, ?_, ?_, ?_⟩
  · intro _
    change (1 / 2 : ℝ) + 0 ≠ 1
    norm_num
  · intro i
    rw [symmetrizedUpperParam_sub_symmetrizedLowerParam, hgamma i]
    change (1 / 2 : ℝ) * |(1 / 2 : ℝ) - 0| < |(1 / 3 : ℝ)|
    norm_num
  · rw [htv_symm]
    norm_num
  · rw [htv_symm, htv_orig]
    norm_num

end SymmetrizationLemma

end Papers.arxiv_2409_10368
