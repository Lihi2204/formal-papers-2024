module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.Mixture
public import PaperLib.Probability.LogSobolev.Entropy
public import Papers.arxiv_2405_19553.BackwardLpPropagation
public import Papers.arxiv_2405_19553.SemigroupInequalities

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Mixture Variance Decomposition and Local Mixing Bounds

This module formalizes Sections 6 and 7 of Lee & Santana-Gijzen (`arXiv:2405.19553v2`):

1. **Integration and total-variance/entropy decompositions on `ProbabilityTheory.mixtureMeasure`**
   (`integral_mixtureMeasure`, `variance_mixtureMeasure_eq`, `entropy_mixtureMeasure_le`):
   Bochner linearity across finite mixtures, the law of total variance (`\eqref{e:inter-intra}`,
   `main.tex:1320`), and the entropy decomposition + `-log w*` inter-mode entropy bound
   (`\eqref{ent}`, `main.tex:1453, 1505–1511`).
2. **Intra-mode variance decay (`Lemma \ref{intra}`, `main.tex:1227`) & `Corollary \ref{Cor4}`
   (`main.tex:1324`)**: bounding `∑_i w_i Var_{π_i}(P_T f) ≤ (C* / (2 T)) Var_π(f)` from
   generator soft decomposition and component Poincaré inequalities on `S.InCore` via
   `Lemma \ref{l:markov}`, lifted to all bounded measurable `f` by `S.core_dense`.
3. **Inter-mode variance bound (`Lemma \ref{lem5}`, `main.tex:1341`)**: bounding
   `∑_i w_i (μ_{k-1}^{(i)}(P_{k-1} (\bar g f)) - μ_{k-1}(\bar g f))² ≤ (∑_i 1 / w_i) μ_k(f)²`.
4. **Single-step `L²` contraction (`Lemma \ref{l:af+b}`, `main.tex:1367`) & local mixing-time
   bound (`Corollary \ref{c:mt}`, `main.tex:1395`)**: combining `Corollary \ref{Cor4}` and
   `Lemma \ref{lem5}` to establish `‖\hat q_{k-1,k} f‖_{L²(μ_{k-1})}² ≤ λ_{k-1} ‖f‖_{L²(μ_k)}² +
   β_{k-1} μ_k(f)²`, and extending to signed bounded measurable `f` via `|\hat q f| ≤ \hat q |f|`.

Mixture hypercontractivity (`Lemma \ref{hyper}`) is formalized in
`Papers.arxiv_2405_19553.MixtureHypercontractivity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_19553

open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped ENNReal BigOperators Topology

/-! ### 1. Integration, Total Variance, and Entropy on `mixtureMeasure` -/

section MixtureIdentities

variable {E : Type*} [MeasurableSpace E]

/-- Bochner integral against `ProbabilityTheory.mixtureMeasure w ν` (`w_i ≥ 0`):
`∫ f d(∑_i w_i ν_i) = ∑_i w_i ∫ f dν_i` for bounded measurable `f`. -/
theorem integral_mixtureMeasure {M : ℕ} {w : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ν : Fin M → Measure E) [∀ i, IsFiniteMeasure (ν i)]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ x, f x ∂(mixtureMeasure w ν) = ∑ i : Fin M, w i * ∫ x, f x ∂(ν i) := by
  rw [mixtureMeasure_def, integral_finsetSum_measure]
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), smul_eq_mul]
  · intro i _
    exact Integrable.smul_measure hf.integrable_finite ENNReal.ofReal_ne_top

/-- **Law of Total Variance on `mixtureMeasure` (`\eqref{e:inter-intra}`,
`main.tex:1320, 1383–1388`)**:
for a probability mixture `π = mixtureMeasure w ν` (`w_i ≥ 0`, `∑ w_i = 1`),
`Var_π(g) = ∑_i w_i Var_{ν_i}(g) + ∑_i w_i (ν_i(g) - π(g))²`. -/
theorem variance_mixtureMeasure_eq {M : ℕ} {w : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i : Fin M, w i = 1) (ν : Fin M → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    {g : E → ℝ} (hg : IsBoundedMeasurable g) :
    variance g (mixtureMeasure w ν) =
      (∑ i : Fin M, w i * variance g (ν i)) +
        ∑ i : Fin M, w i * ((∫ x, g x ∂(ν i)) - ∫ x, g x ∂(mixtureMeasure w ν)) ^ 2 := by
  have : IsProbabilityMeasure (mixtureMeasure w ν) := isProbabilityMeasure_mixtureMeasure hw hw1 ν
  let m : ℝ := ∫ x, g x ∂(mixtureMeasure w ν)
  have hm_eq : m = ∑ i : Fin M, w i * ∫ x, g x ∂(ν i) := integral_mixtureMeasure hw ν hg
  have hvar_π : variance g (mixtureMeasure w ν) =
      ∫ x, (g x - m) ^ 2 ∂(mixtureMeasure w ν) := by
    have hmem : MemLp g 2 (mixtureMeasure w ν) := by
      simpa using memLp_of_isBoundedMeasurable (μ := mixtureMeasure w ν) 2 hg
    rw [variance_eq_integral hmem.aemeasurable]
  have hgm_bm : IsBoundedMeasurable (fun x ↦ (g x - m) ^ 2) :=
    (hg.sub (isBoundedMeasurable_const m)).pow 2
  rw [hvar_π, integral_mixtureMeasure hw ν hgm_bm,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  let mi : ℝ := ∫ x, g x ∂(ν i)
  have hmem_i : MemLp g 2 (ν i) := by
    simpa using memLp_of_isBoundedMeasurable (μ := ν i) 2 hg
  have hvar_i : variance g (ν i) = ∫ x, (g x - mi) ^ 2 ∂(ν i) :=
    variance_eq_integral hmem_i.aemeasurable
  rw [hvar_i]
  have hdecomp : ∫ x, (g x - m) ^ 2 ∂(ν i) =
      (∫ x, (g x - mi) ^ 2 ∂(ν i)) + (mi - m) ^ 2 := by
    have hpt : (fun x ↦ (g x - m) ^ 2) =
        fun x ↦ ((g x - mi) ^ 2 + 2 * (mi - m) * (g x - mi)) + (mi - m) ^ 2 := by
      ext x; ring
    have hi1 : Integrable (fun x ↦ (g x - mi) ^ 2) (ν i) :=
      ((hg.sub (isBoundedMeasurable_const mi)).pow 2).integrable_finite
    have hi2 : Integrable (fun x ↦ 2 * (mi - m) * (g x - mi)) (ν i) :=
      ((hg.sub (isBoundedMeasurable_const mi)).const_mul _).integrable_finite
    have hi12 : Integrable (fun x ↦ (g x - mi) ^ 2 + 2 * (mi - m) * (g x - mi)) (ν i) :=
      hi1.add hi2
    have hzero : ∫ x, (g x - mi) ∂(ν i) = 0 := by
      rw [integral_sub hg.integrable_finite (integrable_const mi), integral_const,
        probReal_univ, one_smul]
      dsimp only [mi]; ring
    rw [hpt, integral_add hi12 (integrable_const _),
      integral_add hi1 hi2, integral_const_mul, hzero, mul_zero, add_zero,
      integral_const, probReal_univ, one_smul]
  change w i * ∫ x, (g x - m) ^ 2 ∂(ν i) =
    w i * (∫ x, (g x - mi) ^ 2 ∂(ν i)) + w i * (mi - m) ^ 2
  rw [hdecomp]
  ring

/-- **Mixture Entropy Decomposition and `w*` Inter-Mode Bound (`\eqref{ent}`,
`main.tex:1453, 1505–1511`)**:
for a probability mixture `π = mixtureMeasure w ν` (`w_i ≥ w* > 0`, `∑ w_i = 1`) and nonnegative
bounded measurable `h : E → ℝ`,
`1. π.entropy h = ∑_i w_i (ν_i.entropy h) + ∑_i w_i ν_i(h) log(ν_i(h)) - π(h) log(π(h))`, and
`2. π.entropy h ≤ ∑_i w_i (ν_i.entropy h) - log(w*) * π(h)`. -/
theorem entropy_mixtureMeasure_le {M : ℕ} {w : Fin M → ℝ} {wStar : ℝ}
    (hw_pos : 0 < wStar) (hw_ge : ∀ i, wStar ≤ w i) (hw1 : ∑ i : Fin M, w i = 1)
    (ν : Fin M → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    {h : E → ℝ} (hh : IsBoundedMeasurable h) (hh_nn : ∀ x, 0 ≤ h x) :
    (mixtureMeasure w ν).entropy h =
        (∑ i : Fin M, w i * (ν i).entropy h) +
          ((∑ i : Fin M, w i * (∫ x, h x ∂(ν i)) * Real.log (∫ x, h x ∂(ν i))) -
            (∫ x, h x ∂(mixtureMeasure w ν)) * Real.log (∫ x, h x ∂(mixtureMeasure w ν))) ∧
      (mixtureMeasure w ν).entropy h ≤
        (∑ i : Fin M, w i * (ν i).entropy h) -
          Real.log wStar * ∫ x, h x ∂(mixtureMeasure w ν) := by
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ hw_pos.le.trans (hw_ge i)
  have : IsProbabilityMeasure (mixtureMeasure w ν) :=
    isProbabilityMeasure_mixtureMeasure hw0 hw1 ν
  obtain ⟨Mh, hMh⟩ := hh.exists_abs_le
  have hhlog_bm : IsBoundedMeasurable (fun x ↦ h x * Real.log (h x)) := by
    have hcont : Continuous (fun r : ℝ ↦ r * Real.log r) := Real.continuous_mul_log
    have hmeas : Measurable (fun x ↦ h x * Real.log (h x)) := hcont.measurable.comp hh.measurable
    let R : ℝ := max Mh 0
    have hne : (Icc 0 R).Nonempty := ⟨0, le_rfl, le_max_right _ _⟩
    obtain ⟨r0, _, hr0⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn.norm
    refine ⟨hmeas, ‖r0 * Real.log r0‖, fun x ↦ ?_⟩
    have hx_mem : h x ∈ Icc 0 R :=
      ⟨hh_nn x, (le_abs_self _).trans ((hMh x).trans (le_max_left _ _))⟩
    simpa [Real.norm_eq_abs] using hr0 hx_mem
  have hent_eq : (mixtureMeasure w ν).entropy h =
      (∑ i : Fin M, w i * (ν i).entropy h) +
        ((∑ i : Fin M, w i * (∫ x, h x ∂(ν i)) * Real.log (∫ x, h x ∂(ν i))) -
          (∫ x, h x ∂(mixtureMeasure w ν)) * Real.log (∫ x, h x ∂(mixtureMeasure w ν))) := by
    rw [Measure.entropy_def, integral_mixtureMeasure hw0 ν hhlog_bm]
    simp_rw [Measure.entropy_def, mul_sub, Finset.sum_sub_distrib, mul_assoc]
    ring
  refine ⟨hent_eq, ?_⟩
  rw [hent_eq]
  have hm_tot : ∫ x, h x ∂(mixtureMeasure w ν) = ∑ i : Fin M, w i * ∫ x, h x ∂(ν i) :=
    integral_mixtureMeasure hw0 ν hh
  have hmi_nn : ∀ i, 0 ≤ ∫ x, h x ∂(ν i) := fun i ↦ integral_nonneg hh_nn
  have hinter : (∑ i : Fin M, w i * (∫ x, h x ∂(ν i)) * Real.log (∫ x, h x ∂(ν i))) -
        (∫ x, h x ∂(mixtureMeasure w ν)) * Real.log (∫ x, h x ∂(mixtureMeasure w ν)) ≤
      -Real.log wStar * ∫ x, h x ∂(mixtureMeasure w ν) := by
    have htot_nn : 0 ≤ ∫ x, h x ∂(mixtureMeasure w ν) := integral_nonneg hh_nn
    rcases htot_nn.eq_or_lt with htot0 | htot_pos
    · have hall0 : ∀ i ∈ Finset.univ, w i * ∫ x, h x ∂(ν i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hw0 i) (hmi_nn i)).mp
          (hm_tot.symm.trans htot0.symm)
      have hmi0 : ∀ i, ∫ x, h x ∂(ν i) = 0 := fun i ↦ by
        have hw_ne : w i ≠ 0 := (hw_pos.trans_le (hw_ge i)).ne'
        exact (mul_eq_zero.mp (hall0 i (mem_univ i))).resolve_left hw_ne
      simp [← htot0, hmi0]
    · have hterm_le : ∀ i : Fin M,
          w i * (∫ x, h x ∂(ν i)) * Real.log (∫ x, h x ∂(ν i)) -
              w i * (∫ x, h x ∂(ν i)) * Real.log (∫ x, h x ∂(mixtureMeasure w ν)) ≤
            w i * (∫ x, h x ∂(ν i)) * (-Real.log wStar) := fun i ↦ by
        rcases (hmi_nn i).eq_or_lt with hmi0 | hmi_pos
        · simp [← hmi0]
        · have hwi_pos : 0 < w i := hw_pos.trans_le (hw_ge i)
          have hle_tot : w i * ∫ x, h x ∂(ν i) ≤ ∫ x, h x ∂(mixtureMeasure w ν) := by
            rw [hm_tot]
            exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw0 j) (hmi_nn j)) (mem_univ i)
          have hdiv_le : (∫ x, h x ∂(ν i)) / ∫ x, h x ∂(mixtureMeasure w ν) ≤ 1 / wStar := by
            have h1 : (∫ x, h x ∂(ν i)) / ∫ x, h x ∂(mixtureMeasure w ν) ≤ 1 / w i := by
              rw [div_le_div_iff₀ htot_pos hwi_pos]
              linarith
            exact h1.trans (one_div_le_one_div_of_le hw_pos (hw_ge i))
          have hlog_le := Real.log_le_log (div_pos hmi_pos htot_pos) hdiv_le
          rw [Real.log_div hmi_pos.ne' htot_pos.ne', one_div, Real.log_inv] at hlog_le
          have hprod := mul_le_mul_of_nonneg_left hlog_le (mul_pos hwi_pos hmi_pos).le
          linarith
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_le i
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hm_tot] at hsum
      linarith
  linarith

end MixtureIdentities

/-! ### 2. Intra-Mode and Inter-Mode Variance Bounds -/

section IntraAndInterModeBounds

variable {E : Type*} [MeasurableSpace E]

/-- `L^2(μ)` convergence of uniformly bounded measurable observables implies convergence of
variances. -/
private lemma tendsto_variance_of_tendsto_integral_sq {μ : Measure E}
    [IsProbabilityMeasure μ] {u : ℕ → E → ℝ} {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_bm : ∀ n, IsBoundedMeasurable (u n)) (hf_bm : IsBoundedMeasurable f)
    (hu_le : ∀ n x, |u n x| ≤ M) (hf_le : ∀ x, |f x| ≤ M)
    (htend : Tendsto (fun n ↦ ∫ x, (u n x - f x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ variance (u n) μ) atTop (𝓝 (variance f μ)) := by
  have hsqrt_tend : Tendsto (fun n ↦ Real.sqrt (∫ x, (u n x - f x) ^ 2 ∂μ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp htend
  have hmean_tend : Tendsto (fun n ↦ ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsqrt_tend
    rw [Real.norm_eq_abs, ← integral_sub (hu_bm n).integrable_finite hf_bm.integrable_finite]
    have h1 : (∫ x, u n x - f x ∂μ) = ∫ x, (u n x - f x) * (1 : ℝ) ∂μ := by simp
    rw [h1]
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt μ ((hu_bm n).sub hf_bm)
      (isBoundedMeasurable_const 1)
    have h1sq : ∫ _ : E, (1 : ℝ) ^ 2 ∂μ = 1 := by simp
    rw [h1sq, Real.sqrt_one, mul_one] at hcs
    exact hcs
  have hsq_tend : Tendsto (fun n ↦ ∫ x, u n x ^ 2 ∂μ) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hrhs : Tendsto (fun n ↦ Real.sqrt (∫ x, (u n x - f x) ^ 2 ∂μ) * (2 * M)) atTop (𝓝 0) :=
      by simpa using hsqrt_tend.mul_const (2 * M)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hrhs
    have hint_sub : ∫ x, u n x ^ 2 ∂μ - ∫ x, f x ^ 2 ∂μ = ∫ x, (u n x ^ 2 - f x ^ 2) ∂μ :=
      (integral_sub ((hu_bm n).pow 2).integrable_finite (hf_bm.pow 2).integrable_finite).symm
    rw [Real.norm_eq_abs, hint_sub]
    have hpt : (fun x ↦ u n x ^ 2 - f x ^ 2) = fun x ↦ (u n x - f x) * (u n x + f x) := by
      ext x; ring
    rw [hpt]
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt μ ((hu_bm n).sub hf_bm) ((hu_bm n).add hf_bm)
    have hsum_bdd : ∫ x, (u n x + f x) ^ 2 ∂μ ≤ (2 * M) ^ 2 := by
      have hpt_le : ∀ x, (u n x + f x) ^ 2 ≤ (2 * M) ^ 2 := fun x ↦ by
        rw [← sq_abs (u n x + f x)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_add_le _ _).trans (by linarith [hu_le n x, hf_le x])) 2
      have hmono := integral_mono ((((hu_bm n).add hf_bm).pow 2).integrable_finite (μ := μ))
        (integrable_const ((2 * M) ^ 2)) hpt_le
      rw [integral_const, probReal_univ, one_smul] at hmono
      exact hmono
    have hsqrt_le : Real.sqrt (∫ x, (u n x + f x) ^ 2 ∂μ) ≤ 2 * M :=
      (Real.sqrt_le_sqrt hsum_bdd).trans_eq (Real.sqrt_sq (by linarith))
    exact hcs.trans (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
  have hvar_u : ∀ n, variance (u n) μ = (∫ x, u n x ^ 2 ∂μ) - (∫ x, u n x ∂μ) ^ 2 := fun n ↦ by
    rw [variance_eq_sub (memLp_two_of_isBoundedMeasurable (hu_bm n))]
    rfl
  have hvar_f : variance f μ = (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 := by
    rw [variance_eq_sub (memLp_two_of_isBoundedMeasurable hf_bm)]
    rfl
  simp_rw [hvar_u]
  rw [hvar_f]
  exact hsq_tend.sub (hmean_tend.pow 2)

/-- Core-observable version of `Lemma \ref{intra}` (`main.tex:1227–1251`). -/
private theorem intra_mode_variance_le_core {M : ℕ} {w : Fin M → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw1 : ∑ k : Fin M, w k = 1) (ν : Fin M → Measure E) [∀ k, IsProbabilityMeasure (ν k)]
    (S : ReversibleMarkovSemigroup (mixtureMeasure w ν))
    (Lk : Fin M → (E → ℝ) → E → ℝ) {Cstar T : ℝ} (hCstar : 0 < Cstar) (hT : 0 < T)
    (hdecomp : ∀ {g : E → ℝ}, S.InCore g →
      ∫ x, g x * S.L g x ∂(mixtureMeasure w ν) ≤
        ∑ k : Fin M, w k * ∫ x, g x * Lk k g x ∂(ν k))
    (hpoincare : ∀ (k : Fin M) {g : E → ℝ}, S.InCore g →
      variance g (ν k) ≤ Cstar * (-∫ x, g x * Lk k g x ∂(ν k)))
    {f : E → ℝ} (hf : S.InCore f) :
    ∑ k : Fin M, w k * variance (markovStepOp (S.P T) f) (ν k) ≤
      (Cstar / (2 * T)) * variance f (mixtureMeasure w ν) := by
  have : IsProbabilityMeasure (mixtureMeasure w ν) := isProbabilityMeasure_mixtureMeasure hw hw1 ν
  have : IsMarkovKernel (S.P T) := S.isMarkovKernel hT.le
  have hf_bm : IsBoundedMeasurable f := S.core_bm hf
  let φ : ℝ → ℝ := fun t ↦ variance (markovStepOp (S.P t) f) (mixtureMeasure w ν)
  let φ' : ℝ → ℝ := fun t ↦
    2 * ∫ x, markovStepOp (S.P t) f x * S.L (markovStepOp (S.P t) f) x ∂(mixtureMeasure w ν)
  have hanti := S.antitoneOn_neg_two_mul_inner_generator hf
  -- Since `φ(t) - φ'(T) * t` has nonpositive derivative `φ'(t) - φ'(T) ≤ 0` on `(0, T)`,
  -- it is antitone on `[0, T]`, giving `φ(T) - φ'(T) * T ≤ φ(0) - φ'(T) * 0 = φ(0)`.
  have hmvt : φ T - φ 0 ≤ φ' T * (T - 0) := by
    let ψ : ℝ → ℝ := fun t ↦ φ t - φ' T * t
    have hψ_anti : AntitoneOn ψ (Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (f' := fun t ↦ φ' t - φ' T) ?_ ?_ ?_
      · intro t ht
        exact ((S.hasDerivWithinAt_variance_semigroup hf ht.1).continuousWithinAt.mono
          Icc_subset_Ici_self).sub (continuousWithinAt_const.mul continuousWithinAt_id)
      · intro t ht
        rw [interior_Icc] at ht
        have hdφ : HasDerivWithinAt φ (φ' t) (Icc 0 T) t :=
          (S.hasDerivWithinAt_variance_semigroup hf ht.1.le).mono Icc_subset_Ici_self
        have hdlin : HasDerivWithinAt (fun s : ℝ ↦ φ' T * s) (φ' T) (Icc 0 T) t := by
          simpa using (hasDerivWithinAt_id t (Icc 0 T)).const_mul (φ' T)
        exact (hdφ.sub hdlin).mono interior_subset
      · intro t ht
        rw [interior_Icc] at ht
        have h1 := hanti ht.1.le hT.le ht.2.le
        dsimp only [φ']
        linarith
    have hle := hψ_anti ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
    dsimp only [ψ] at hle
    linarith
  have hφ0 : φ 0 = variance f (mixtureMeasure w ν) := by
    dsimp only [φ]
    have heq : markovStepOp (S.P 0) f = f := funext fun x ↦ S.semigroup_zero hf_bm.measurable x
    rw [heq]
  have hφT_nn : 0 ≤ φ T := variance_nonneg _ _
  have hdiss : -2 * T *
        (∫ x, markovStepOp (S.P T) f x * S.L (markovStepOp (S.P T) f) x ∂(mixtureMeasure w ν)) ≤
      variance f (mixtureMeasure w ν) := by
    dsimp only [φ'] at hmvt
    linarith
  have hPT_core : S.InCore (markovStepOp (S.P T) f) := S.core_semigroup hT.le hf
  have hdecT := hdecomp hPT_core
  have hsum_pi : ∑ k : Fin M, w k * variance (markovStepOp (S.P T) f) (ν k) ≤
      Cstar * ∑ k : Fin M, w k * (-∫ x, markovStepOp (S.P T) f x *
        Lk k (markovStepOp (S.P T) f) x ∂(ν k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := mul_le_mul_of_nonneg_left (hpoincare k hPT_core) (hw k)
    linarith
  have hsum_neg : ∑ k : Fin M, w k * (-∫ x, markovStepOp (S.P T) f x *
        Lk k (markovStepOp (S.P T) f) x ∂(ν k)) ≤
      -∫ x, markovStepOp (S.P T) f x * S.L (markovStepOp (S.P T) f) x ∂(mixtureMeasure w ν) := by
    have heq : (∑ k : Fin M, w k * (-∫ x, markovStepOp (S.P T) f x *
        Lk k (markovStepOp (S.P T) f) x ∂(ν k))) =
        -(∑ k : Fin M, w k * ∫ x, markovStepOp (S.P T) f x *
          Lk k (markovStepOp (S.P T) f) x ∂(ν k)) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    linarith
  have h2T_pos : 0 < 2 * T := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h2T_pos]
  have hcomb : ∑ k : Fin M, w k * variance (markovStepOp (S.P T) f) (ν k) ≤
      Cstar * (-∫ x, markovStepOp (S.P T) f x *
        S.L (markovStepOp (S.P T) f) x ∂(mixtureMeasure w ν)) :=
    hsum_pi.trans (mul_le_mul_of_nonneg_left hsum_neg hCstar.le)
  have hmul_2T := mul_le_mul_of_nonneg_right hcomb h2T_pos.le
  have hvar_c := mul_le_mul_of_nonneg_left hdiss hCstar.le
  linarith

/-- **Intra-Mode Variance Decay (`Lemma \ref{intra}`, `main.tex:1227–1251`)**:
Suppose `S` is a reversible Markov semigroup with stationary distribution `π = mixtureMeasure w ν`,
generator soft decomposition `⟨g, L g⟩_π ≤ ∑_k w_k ⟨g, L_k g⟩_{ν_k}` on `S.InCore`, and component
Poincaré inequalities `Var_{ν_k}(g) ≤ C* · (-⟨g, L_k g⟩_{ν_k})` (`C* > 0`) on `S.InCore`. Then
for every `T > 0` and bounded measurable `f : E → ℝ`,
`∑_k w_k Var_{ν_k}(P_T f) ≤ (C* / (2 T)) Var_π(f)`. -/
theorem intra_mode_variance_le {M : ℕ} {w : Fin M → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw1 : ∑ k : Fin M, w k = 1) (ν : Fin M → Measure E) [∀ k, IsProbabilityMeasure (ν k)]
    (S : ReversibleMarkovSemigroup (mixtureMeasure w ν))
    (Lk : Fin M → (E → ℝ) → E → ℝ) {Cstar T : ℝ} (hCstar : 0 < Cstar) (hT : 0 < T)
    (hdecomp : ∀ {g : E → ℝ}, S.InCore g →
      ∫ x, g x * S.L g x ∂(mixtureMeasure w ν) ≤
        ∑ k : Fin M, w k * ∫ x, g x * Lk k g x ∂(ν k))
    (hpoincare : ∀ (k : Fin M) {g : E → ℝ}, S.InCore g →
      variance g (ν k) ≤ Cstar * (-∫ x, g x * Lk k g x ∂(ν k)))
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    ∑ k : Fin M, w k * variance (markovStepOp (S.P T) f) (ν k) ≤
      (Cstar / (2 * T)) * variance f (mixtureMeasure w ν) := by
  let π : Measure E := mixtureMeasure w ν
  have : IsProbabilityMeasure π := isProbabilityMeasure_mixtureMeasure hw hw1 ν
  have : IsMarkovKernel (S.P T) := S.isMarkovKernel hT.le
  obtain ⟨Mf, hMf⟩ := hf.exists_abs_le
  let M0 : ℝ := max Mf 0
  have hM0 : 0 ≤ M0 := le_max_right Mf 0
  have hf_le : ∀ x, |f x| ≤ M0 := fun x ↦ (hMf x).trans (le_max_left Mf 0)
  obtain ⟨s, hs_core, hs_le, hs_rest⟩ := S.core_dense hf hM0 hf_le
  have hs_tend := hs_rest.2
  have hs_bm : ∀ n, IsBoundedMeasurable (s n) := fun n ↦ S.core_bm (hs_core n)
  have hcore_le : ∀ n,
      ∑ k : Fin M, w k * variance (markovStepOp (S.P T) (s n)) (ν k) ≤
        (Cstar / (2 * T)) * variance (s n) π := fun n ↦
    intra_mode_variance_le_core hw hw1 ν S Lk hCstar hT hdecomp hpoincare (hs_core n)
  have hrhs_tend : Tendsto (fun n ↦ (Cstar / (2 * T)) * variance (s n) π) atTop
      (𝓝 ((Cstar / (2 * T)) * variance f π)) :=
    (tendsto_variance_of_tendsto_integral_sq hM0 hs_bm hf hs_le hf_le hs_tend).const_mul _
  have hlhs_tend : Tendsto
      (fun n ↦ ∑ k : Fin M, w k * variance (markovStepOp (S.P T) (s n)) (ν k)) atTop
      (𝓝 (∑ k : Fin M, w k * variance (markovStepOp (S.P T) f) (ν k))) := by
    have hterm_tend : ∀ k : Fin M, Tendsto
        (fun n ↦ w k * variance (markovStepOp (S.P T) (s n)) (ν k)) atTop
        (𝓝 (w k * variance (markovStepOp (S.P T) f) (ν k))) := by
      intro k
      by_cases hwk0 : w k = 0
      · simp [hwk0]
      · have hwk_pos : 0 < w k := lt_of_le_of_ne (hw k) (Ne.symm hwk0)
        have hsq_k : Tendsto
            (fun n ↦ ∫ x, (markovStepOp (S.P T) (s n) x - markovStepOp (S.P T) f x) ^ 2 ∂(ν k))
            atTop (𝓝 0) := by
          have hdom_tend : Tendsto (fun n ↦ (w k)⁻¹ * ∫ x, (s n x - f x) ^ 2 ∂π) atTop (𝓝 0) := by
            simpa using hs_tend.const_mul (w k)⁻¹
          refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hdom_tend
          let dn : E → ℝ := fun x ↦ s n x - f x
          have hdn_bm : IsBoundedMeasurable dn := (hs_bm n).sub hf
          have hPT_dn_bm : IsBoundedMeasurable (markovStepOp (S.P T) dn) :=
            isBoundedMeasurable_markovStepOp (S.P T) hdn_bm
          have hsub_eq : ∀ x, markovStepOp (S.P T) (s n) x - markovStepOp (S.P T) f x =
              markovStepOp (S.P T) dn x := fun x ↦
            (markovStepOp_sub (S.P T) (hs_bm n).integrable_finite hf.integrable_finite).symm
          simp_rw [hsub_eq]
          have hterm_le : w k * ∫ x, markovStepOp (S.P T) dn x ^ 2 ∂(ν k) ≤
              ∫ x, markovStepOp (S.P T) dn x ^ 2 ∂π := by
            rw [integral_mixtureMeasure hw ν (f := fun x ↦ markovStepOp (S.P T) dn x ^ 2)
              (hPT_dn_bm.pow 2)]
            exact Finset.single_le_sum
              (f := fun j ↦ w j * ∫ x, markovStepOp (S.P T) dn x ^ 2 ∂(ν j))
              (fun j _ ↦ mul_nonneg (hw j) (integral_nonneg fun _ ↦ sq_nonneg _)) (mem_univ k)
          have hcontr : ∫ x, markovStepOp (S.P T) dn x ^ 2 ∂π ≤ ∫ x, (s n x - f x) ^ 2 ∂π := by
            rw [← lpNorm_two_sq_eq_integral_sq π hPT_dn_bm, ← lpNorm_two_sq_eq_integral_sq π hdn_bm]
            have h1 := lpNorm_markovStepOp_le (S.P T) (fun h hh ↦ S.integral_semigroup hT.le hh)
              (by norm_num : (1 : ℝ) ≤ 2) hdn_bm
            exact pow_le_pow_left₀ (lpNorm_nonneg 2 π _) h1 2
          have hmul := mul_le_mul_of_nonneg_left (hterm_le.trans hcontr) (inv_nonneg.mpr (hw k))
          rwa [← mul_assoc, inv_mul_cancel₀ hwk_pos.ne', one_mul] at hmul
        exact (tendsto_variance_of_tendsto_integral_sq hM0
          (fun n ↦ isBoundedMeasurable_markovStepOp (S.P T) (hs_bm n))
          (isBoundedMeasurable_markovStepOp (S.P T) hf)
          (fun n x ↦ abs_markovStepOp_le (S.P T) (hs_le n) x)
          (fun x ↦ abs_markovStepOp_le (S.P T) hf_le x) hsq_k).const_mul (w k)
    induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        exact (hterm_tend k).add ih
  exact le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend hcore_le

/-- **One-Step Intra-Mode Variance Bound for `\hat q` (`Corollary \ref{Cor4}`,
`main.tex:1324–1339`)**:
for `P_{k-1} = S.P t` (`t > 0`), density ratio `0 ≤ gBar ≤ γ` with `∫ gBar * h dμ_{k-1} = ∫ h dμ_k`,
`∑_i w_i Var_{ν_i}(\hat q(f)) ≤ (C* · γ / (2 t)) ∫ f² dμ_k`. -/
theorem intra_mode_variance_qHatStep_le {M : ℕ} {w : Fin M → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i : Fin M, w i = 1) (ν : Fin M → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (μ_next : Measure E)
    (S : ReversibleMarkovSemigroup (mixtureMeasure w ν))
    (Lk : Fin M → (E → ℝ) → E → ℝ) {Cstar t γ : ℝ} (hCstar : 0 < Cstar) (ht : 0 < t)
    {gBar : E → ℝ} (hg_bm : IsBoundedMeasurable gBar)
    (hg_nn : ∀ x, 0 ≤ gBar x) (hg_le : ∀ x, gBar x ≤ γ)
    (hg_rn : ∀ h : E → ℝ, IsBoundedMeasurable h →
      ∫ x, gBar x * h x ∂(mixtureMeasure w ν) = ∫ x, h x ∂μ_next)
    (hdecomp : ∀ {g : E → ℝ}, S.InCore g →
      ∫ x, g x * S.L g x ∂(mixtureMeasure w ν) ≤
        ∑ i : Fin M, w i * ∫ x, g x * Lk i g x ∂(ν i))
    (hpoincare : ∀ (i : Fin M) {g : E → ℝ}, S.InCore g →
      variance g (ν i) ≤ Cstar * (-∫ x, g x * Lk i g x ∂(ν i)))
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    ∑ i : Fin M, w i * variance (qHatStep gBar (S.P t) f) (ν i) ≤
      (Cstar * γ / (2 * t)) * ∫ x, f x ^ 2 ∂μ_next := by
  have : IsProbabilityMeasure (mixtureMeasure w ν) := isProbabilityMeasure_mixtureMeasure hw hw1 ν
  have hq_eq : qHatStep gBar (S.P t) f = markovStepOp (S.P t) (gBar * f) := by
    ext x; rw [qHatStep_apply, markovStepOp_apply]; rfl
  rw [hq_eq]
  have hintra := intra_mode_variance_le hw hw1 ν S Lk hCstar ht hdecomp hpoincare (hg_bm.mul hf)
  refine hintra.trans ?_
  have hvar_le : variance (gBar * f) (mixtureMeasure w ν) ≤ γ * ∫ x, f x ^ 2 ∂μ_next := by
    have h1 := variance_le_lpNorm_two_sq (mixtureMeasure w ν) (hg_bm.mul hf)
    rw [lpNorm_two_sq_eq_integral_sq _ (hg_bm.mul hf)] at h1
    have hfsq_bm : IsBoundedMeasurable (fun x ↦ f x ^ 2) := hf.pow 2
    have h2 : ∫ x, (gBar * f) x ^ 2 ∂(mixtureMeasure w ν) ≤
        ∫ x, γ * (gBar x * f x ^ 2) ∂(mixtureMeasure w ν) := by
      refine integral_mono ((hg_bm.mul hf).pow 2).integrable_finite
        ((hg_bm.mul hfsq_bm).const_mul γ).integrable_finite fun x ↦ ?_
      dsimp only [Pi.mul_apply]
      have hgx2 : gBar x * gBar x ≤ γ * gBar x := mul_le_mul_of_nonneg_right (hg_le x) (hg_nn x)
      have hfx2 : 0 ≤ f x ^ 2 := sq_nonneg _
      nlinarith
    rw [integral_const_mul, hg_rn (fun x ↦ f x ^ 2) hfsq_bm] at h2
    exact h1.trans h2
  have hc_nn : 0 ≤ Cstar / (2 * t) := by positivity
  calc (Cstar / (2 * t)) * variance (gBar * f) (mixtureMeasure w ν)
      ≤ (Cstar / (2 * t)) * (γ * ∫ x, f x ^ 2 ∂μ_next) :=
        mul_le_mul_of_nonneg_left hvar_le hc_nn
    _ = (Cstar * γ / (2 * t)) * ∫ x, f x ^ 2 ∂μ_next := by ring

/-- **Inter-Mode Variance Bound (`Lemma \ref{lem5}`, `main.tex:1341–1362`)**:
for a probability mixture `μ_{k-1} = mixtureMeasure w ν` (`w_i > 0`, `∑ w_i = 1`), any
`μ_{k-1}`-invariant Markov kernel `P`, density ratio `gBar ≥ 0` with
`∫ gBar * h dμ_{k-1} = ∫ h dμ_k`, and nonnegative bounded measurable `f : E → ℝ`,
`∑_i w_i (ν_i(P(gBar * f)) - μ_{k-1}(gBar * f))² ≤ (∑_i 1 / w_i) (∫ f dμ_k)²`. -/
theorem inter_mode_variance_le {M : ℕ} {w : Fin M → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw1 : ∑ i : Fin M, w i = 1) (ν : Fin M → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (μ_next : Measure E) (P : Kernel E E) [IsMarkovKernel P]
    (hP_inv : P.Invariant (mixtureMeasure w ν))
    {gBar : E → ℝ} (hg_bm : IsBoundedMeasurable gBar) (hg_nn : ∀ x, 0 ≤ gBar x)
    (hg_rn : ∀ h : E → ℝ, IsBoundedMeasurable h →
      ∫ x, gBar x * h x ∂(mixtureMeasure w ν) = ∫ x, h x ∂μ_next)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    ∑ i : Fin M, w i *
        ((∫ x, markovStepOp P (gBar * f) x ∂(ν i)) -
          ∫ x, gBar x * f x ∂(mixtureMeasure w ν)) ^ 2 ≤
      (∑ i : Fin M, 1 / w i) * (∫ x, f x ∂μ_next) ^ 2 := by
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have : IsProbabilityMeasure (mixtureMeasure w ν) := isProbabilityMeasure_mixtureMeasure hw0 hw1 ν
  let h : E → ℝ := markovStepOp P (gBar * f)
  have hh_bm : IsBoundedMeasurable h := isBoundedMeasurable_markovStepOp P (hg_bm.mul hf)
  have hh_nn : ∀ x, 0 ≤ h x := markovStepOp_nonneg P fun y ↦ mul_nonneg (hg_nn y) (hf_nn y)
  have hm_eq : ∫ x, gBar x * f x ∂(mixtureMeasure w ν) = ∫ x, f x ∂μ_next := hg_rn f hf
  have hPh_eq : ∫ x, h x ∂(mixtureMeasure w ν) = ∫ x, f x ∂μ_next := by
    dsimp only [h]
    rw [← integral_bind_eq_markovStepOp (mixtureMeasure w ν) (hg_bm.mul hf), hP_inv.def]
    exact hm_eq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hwi_le1 : w i ≤ 1 := by
    rw [← hw1]
    exact Finset.single_le_sum (fun j _ ↦ hw0 j) (mem_univ i)
  -- Since `0 ≤ h`, `0 ≤ ν_i(h)` and `w_i * ν_i(h) ≤ ∑_j w_j ν_j(h) = μ_{k-1}(h) = μ_k(f)`.
  have hni_nn : 0 ≤ ∫ x, h x ∂(ν i) := integral_nonneg hh_nn
  have hni_le : w i * ∫ x, h x ∂(ν i) ≤ ∫ x, f x ∂μ_next := by
    rw [← hPh_eq, integral_mixtureMeasure hw0 ν hh_bm]
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw0 j) (integral_nonneg hh_nn)) (mem_univ i)
  have hni_div : ∫ x, h x ∂(ν i) ≤ (1 / w i) * ∫ x, f x ∂μ_next := by
    rw [one_div_mul_eq_div, le_div_iff₀ (hw_pos i), mul_comm]
    exact hni_le
  have hmk_nn : 0 ≤ ∫ x, f x ∂μ_next := by
    have := mul_nonneg (hw0 i) hni_nn
    linarith
  have h1_inv : 1 ≤ 1 / w i := one_le_one_div (hw_pos i) hwi_le1
  have habs : |(∫ x, h x ∂(ν i)) - ∫ x, gBar x * f x ∂(mixtureMeasure w ν)| ≤
      (1 / w i) * ∫ x, f x ∂μ_next := by
    rw [hm_eq, abs_le]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (1 / w i - 1) * ∫ x, f x ∂μ_next := mul_nonneg (by linarith) hmk_nn
      linarith
    · linarith
  have hsq : ((∫ x, h x ∂(ν i)) - ∫ x, gBar x * f x ∂(mixtureMeasure w ν)) ^ 2 ≤
      ((1 / w i) * ∫ x, f x ∂μ_next) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc w i * ((∫ x, h x ∂(ν i)) - ∫ x, gBar x * f x ∂(mixtureMeasure w ν)) ^ 2
      ≤ w i * ((1 / w i) * ∫ x, f x ∂μ_next) ^ 2 := mul_le_mul_of_nonneg_left hsq (hw0 i)
    _ = (1 / w i) * (∫ x, f x ∂μ_next) ^ 2 := by
        have hwi_ne : w i ≠ 0 := (hw_pos i).ne'
        field_simp [hwi_ne]

end IntraAndInterModeBounds

/-! ### 3. Local Mixing-Time Bounds (`Lemma \ref{l:af+b}` and `Corollary \ref{c:mt}`) -/

section LocalMixingBounds

variable {E : Type*} [MeasurableSpace E]

/-- **Single-Step `L²` Contraction (`Lemma \ref{l:af+b}`, `main.tex:1367–1392`)**:
under soft generator decomposition and component Poincaré constants `≤ C*`, for nonnegative
bounded measurable `f : E → ℝ`,
`‖\hat q(f)‖_{L²(μ_{k-1})}² ≤ (C* · γ / (2 t)) ‖f‖_{L²(μ_k)}² + (1 + ∑_i 1 / w_i) μ_k(f)²`. -/
theorem lpNorm_two_qHatStep_sq_le_nonneg {M : ℕ} {w : Fin M → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw1 : ∑ i : Fin M, w i = 1) (ν : Fin M → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (μ_next : Measure E) [IsProbabilityMeasure μ_next]
    (S : ReversibleMarkovSemigroup (mixtureMeasure w ν))
    (Lk : Fin M → (E → ℝ) → E → ℝ) {Cstar t γ : ℝ} (hCstar : 0 < Cstar) (ht : 0 < t)
    {gBar : E → ℝ} (hg_bm : IsBoundedMeasurable gBar)
    (hg_nn : ∀ x, 0 ≤ gBar x) (hg_le : ∀ x, gBar x ≤ γ)
    (hg_rn : ∀ h : E → ℝ, IsBoundedMeasurable h →
      ∫ x, gBar x * h x ∂(mixtureMeasure w ν) = ∫ x, h x ∂μ_next)
    (hdecomp : ∀ {g : E → ℝ}, S.InCore g →
      ∫ x, g x * S.L g x ∂(mixtureMeasure w ν) ≤
        ∑ i : Fin M, w i * ∫ x, g x * Lk i g x ∂(ν i))
    (hpoincare : ∀ (i : Fin M) {g : E → ℝ}, S.InCore g →
      variance g (ν i) ≤ Cstar * (-∫ x, g x * Lk i g x ∂(ν i)))
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (hf_nn : ∀ x, 0 ≤ f x) :
    lpNorm 2 (mixtureMeasure w ν) (qHatStep gBar (S.P t) f) ^ 2 ≤
      (Cstar * γ / (2 * t)) * lpNorm 2 μ_next f ^ 2 +
        (1 + ∑ i : Fin M, 1 / w i) * (∫ x, f x ∂μ_next) ^ 2 := by
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have : IsProbabilityMeasure (mixtureMeasure w ν) := isProbabilityMeasure_mixtureMeasure hw0 hw1 ν
  have : IsMarkovKernel (S.P t) := S.isMarkovKernel ht.le
  have hqh_bm : IsBoundedMeasurable (qHatStep gBar (S.P t) f) :=
    isBoundedMeasurable_qHatStep hg_bm (S.P t) hf
  have hmem2 : MemLp (qHatStep gBar (S.P t) f) 2 (mixtureMeasure w ν) := by
    simpa using memLp_of_isBoundedMeasurable (μ := mixtureMeasure w ν) 2 hqh_bm
  have hmean : ∫ x, qHatStep gBar (S.P t) f x ∂(mixtureMeasure w ν) = ∫ x, f x ∂μ_next := by
    have hq_eq : qHatStep gBar (S.P t) f = markovStepOp (S.P t) (gBar * f) := by
      ext x; rw [qHatStep_apply, markovStepOp_apply]; rfl
    rw [hq_eq, S.integral_semigroup ht.le (hg_bm.mul hf)]
    exact hg_rn f hf
  have hl2_decomp : lpNorm 2 (mixtureMeasure w ν) (qHatStep gBar (S.P t) f) ^ 2 =
      variance (qHatStep gBar (S.P t) f) (mixtureMeasure w ν) + (∫ x, f x ∂μ_next) ^ 2 := by
    rw [lpNorm_two_sq_eq_integral_sq _ hqh_bm, variance_eq_sub hmem2, hmean]
    simp only [Pi.pow_apply]
    ring
  rw [hl2_decomp, variance_mixtureMeasure_eq hw0 hw1 ν hqh_bm, lpNorm_two_sq_eq_integral_sq _ hf]
  have hintra := intra_mode_variance_qHatStep_le hw0 hw1 ν μ_next S Lk hCstar ht hg_bm
    hg_nn hg_le hg_rn hdecomp hpoincare hf
  have hinter : ∑ i : Fin M, w i *
        ((∫ x, qHatStep gBar (S.P t) f x ∂(ν i)) -
          ∫ x, qHatStep gBar (S.P t) f x ∂(mixtureMeasure w ν)) ^ 2 ≤
      (∑ i : Fin M, 1 / w i) * (∫ x, f x ∂μ_next) ^ 2 := by
    have hq_eq : qHatStep gBar (S.P t) f = markovStepOp (S.P t) (gBar * f) := by
      ext x; rw [qHatStep_apply, markovStepOp_apply]; rfl
    have hm_eq : ∫ x, qHatStep gBar (S.P t) f x ∂(mixtureMeasure w ν) =
        ∫ x, gBar x * f x ∂(mixtureMeasure w ν) := by
      rw [hmean, hg_rn f hf]
    rw [hm_eq]
    simp_rw [hq_eq]
    exact inter_mode_variance_le hw_pos hw1 ν μ_next (S.P t) (S.invariant ht.le)
      hg_bm hg_nn hg_rn hf hf_nn
  linarith

/-- **Local Mixing-Time Corollary (`Corollary \ref{c:mt}`, `main.tex:1395–1408`)**:
given `α ∈ (0, 1)`, if `1 + ∑_i 1 / w_{k,i} ≤ β` and `t_k ≥ C*_k · γ / (2 α)` (`C*_k > 0`,
`γ > 0`), then `λ_k = C*_k · γ / (2 t_k) ≤ α` and for every nonnegative bounded measurable `f`,
`‖\hat q_{k-1,k} f‖_{L²(μ_{k-1})}² ≤ α ‖f‖_{L²(μ_k)}² + β μ_k(f)²`
(and for general signed bounded measurable `f`, replacing `μ_k(f)²` with `μ_k(|f|)²`). -/
theorem local_mixing_time_qHatStep_le {M : ℕ} {w : Fin M → ℝ} (hw_pos : ∀ i, 0 < w i)
    (hw1 : ∑ i : Fin M, w i = 1) (ν : Fin M → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (μ_next : Measure E) [IsProbabilityMeasure μ_next]
    (S : ReversibleMarkovSemigroup (mixtureMeasure w ν))
    (Lk : Fin M → (E → ℝ) → E → ℝ) {Cstar t γ α β : ℝ}
    (hCstar : 0 < Cstar) (hγ_pos : 0 < γ) (hα_pos : 0 < α)
    (hβ : 1 + ∑ i : Fin M, 1 / w i ≤ β)
    (ht_ge : Cstar * γ / (2 * α) ≤ t)
    {gBar : E → ℝ} (hg_bm : IsBoundedMeasurable gBar)
    (hg_nn : ∀ x, 0 ≤ gBar x) (hg_le : ∀ x, gBar x ≤ γ)
    (hg_rn : ∀ h : E → ℝ, IsBoundedMeasurable h →
      ∫ x, gBar x * h x ∂(mixtureMeasure w ν) = ∫ x, h x ∂μ_next)
    (hdecomp : ∀ {g : E → ℝ}, S.InCore g →
      ∫ x, g x * S.L g x ∂(mixtureMeasure w ν) ≤
        ∑ i : Fin M, w i * ∫ x, g x * Lk i g x ∂(ν i))
    (hpoincare : ∀ (i : Fin M) {g : E → ℝ}, S.InCore g →
      variance g (ν i) ≤ Cstar * (-∫ x, g x * Lk i g x ∂(ν i))) :
    Cstar * γ / (2 * t) ≤ α ∧
      (∀ {f : E → ℝ}, IsBoundedMeasurable f → (∀ x, 0 ≤ f x) →
        lpNorm 2 (mixtureMeasure w ν) (qHatStep gBar (S.P t) f) ^ 2 ≤
          α * lpNorm 2 μ_next f ^ 2 + β * (∫ x, f x ∂μ_next) ^ 2) ∧
      (∀ {f : E → ℝ}, IsBoundedMeasurable f →
        lpNorm 2 (mixtureMeasure w ν) (qHatStep gBar (S.P t) f) ^ 2 ≤
          α * lpNorm 2 μ_next f ^ 2 + β * (∫ x, |f x| ∂μ_next) ^ 2) := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  have hlam_le : Cstar * γ / (2 * t) ≤ α := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (by positivity : 0 < 2 * α)).mp ht_ge
    linarith
  have hnn_case : ∀ {f : E → ℝ}, IsBoundedMeasurable f → (∀ x, 0 ≤ f x) →
      lpNorm 2 (mixtureMeasure w ν) (qHatStep gBar (S.P t) f) ^ 2 ≤
        α * lpNorm 2 μ_next f ^ 2 + β * (∫ x, f x ∂μ_next) ^ 2 := by
    intro f hf hf_nn
    have hstep := lpNorm_two_qHatStep_sq_le_nonneg hw_pos hw1 ν μ_next S Lk hCstar ht_pos
      hg_bm hg_nn hg_le hg_rn hdecomp hpoincare hf hf_nn
    have h1 := mul_le_mul_of_nonneg_right hlam_le (sq_nonneg (lpNorm 2 μ_next f))
    have h2 := mul_le_mul_of_nonneg_right hβ (sq_nonneg (∫ x, f x ∂μ_next))
    linarith
  refine ⟨hlam_le, hnn_case, fun {f} hf ↦ ?_⟩
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hw_pos i).le
  have : IsProbabilityMeasure (mixtureMeasure w ν) := isProbabilityMeasure_mixtureMeasure hw0 hw1 ν
  have : IsMarkovKernel (S.P t) := S.isMarkovKernel ht_pos.le
  have hf_abs : IsBoundedMeasurable (fun x ↦ |f x|) := isBoundedMeasurable_abs hf
  have hdom : lpNorm 2 (mixtureMeasure w ν) (qHatStep gBar (S.P t) f) ≤
      lpNorm 2 (mixtureMeasure w ν) (qHatStep gBar (S.P t) (fun x ↦ |f x|)) :=
    lpNorm_mono _ (isBoundedMeasurable_qHatStep hg_bm (S.P t) hf)
      (isBoundedMeasurable_qHatStep hg_bm (S.P t) hf_abs)
      fun x ↦ (abs_qHatStep_le hg_nn (S.P t) f x).trans (le_abs_self _)
  have hsq_dom := pow_le_pow_left₀ (lpNorm_nonneg 2 _ _) hdom 2
  have habs_step := hnn_case hf_abs fun _ ↦ abs_nonneg _
  rw [lpNorm_abs 2 μ_next hf] at habs_step
  exact hsq_dom.trans habs_step

end LocalMixingBounds

end Papers.arxiv_2405_19553
