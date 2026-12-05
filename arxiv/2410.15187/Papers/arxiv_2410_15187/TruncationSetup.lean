module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.AsympCov

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Innovation Truncation Setup, Moments, and Asymptotic Covariance (`arXiv:2410.15187v1`)

Implements the innovation-truncation primitives used in Section 4 (`\label{thm:lin-test}`) of
`arXiv:2410.15187v1` under standard Lean axioms:
* Symmetric cutoff `truncCut`, centered bounded innovations `truncInnov N`, remainder `truncRem N`,
  and linear processes `truncProc N` and `remProc N`;
* Uniform `L^p` bounds (`eLpNorm_truncInnov_le`, `eLpNorm_truncRem_le`) and `L^p` remainder decay
  (`tendsto_eLpNorm_truncRem_zero`);
* Convergence of diagonal cumulants (`tendsto_diagCumulant_truncInnov`) and asymptotic
  covariances (`tendsto_asympCov_truncProc`).
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section TruncationSetup

/-- Monotonicity of integer-power weighted filter summability `p ≤ q`. -/
theorem summable_int_pow_mul_abs_of_le {ψ : ℤ → ℝ} {p q : ℕ} (hpq : p ≤ q)
    (hψ : Summable fun j : ℤ ↦ |(j : ℝ)| ^ q * |ψ j|) :
    Summable fun j : ℤ ↦ |(j : ℝ)| ^ p * |ψ j| := by
  have h0 : Summable fun j : ℤ ↦ if j = 0 then |(0 : ℝ)| ^ p * |ψ 0| else (0 : ℝ) :=
    summable_of_ne_finset_zero (s := {0}) fun _ hj ↦ ite_eq_right (mt mem_singleton.mpr hj)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) (h0.add hψ)
  by_cases hj : j = 0
  · subst hj; simp only [Int.cast_zero, ↓reduceIte, abs_zero]
    exact le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_right hj, zero_add]
    have hge : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hge hpq) (abs_nonneg _)

/-- Symmetric pointwise truncation `x ↦ max (-M) (min x M)`. -/
def truncCut (M x : ℝ) : ℝ := max (-M) (min x M)
theorem truncCut_def (M x : ℝ) : truncCut M x = max (-M) (min x M) := rfl

lemma continuous_truncCut (M : ℝ) : Continuous (truncCut M) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma abs_truncCut_le_bound {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |truncCut M x| ≤ M := by
  rw [truncCut_def, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma abs_truncCut_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |truncCut M x| ≤ |x| := by
  rw [truncCut_def]
  rcases le_total x (-M) with h1 | h1
  · rw [min_eq_left (h1.trans (by linarith)), max_eq_left h1,
      abs_of_nonpos (by linarith), abs_of_nonpos (h1.trans (by linarith))]
    linarith
  · rw [max_eq_right (le_min h1 (by linarith))]
    rcases le_total x M with h2 | h2
    · rw [min_eq_left h2]
    · rw [min_eq_right h2, abs_of_nonneg hM, abs_of_nonneg (hM.trans h2)]; exact h2

lemma abs_sub_truncCut_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |x - truncCut M x| ≤ |x| := by
  rw [truncCut_def]
  rcases le_total x (-M) with h1 | h1
  · rw [min_eq_left (h1.trans (by linarith)), max_eq_left h1, sub_neg_eq_add,
      abs_of_nonpos (by linarith), abs_of_nonpos (h1.trans (by linarith))]
    linarith
  · rw [max_eq_right (le_min h1 (by linarith))]
    rcases le_total x M with h2 | h2
    · rw [min_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_right h2, abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (hM.trans h2)]
      linarith

lemma tendsto_truncCut (x : ℝ) : Tendsto (fun N : ℕ ↦ truncCut (N : ℝ) x) atTop (𝓝 x) :=
  tendsto_const_nhds.congr' <| (eventually_ge_atTop (Nat.ceil |x|)).mono fun N hN ↦ by
    have hle : |x| ≤ (N : ℝ) := (Nat.le_ceil |x|).trans (by exact_mod_cast hN)
    change x = truncCut (N : ℝ) x
    rw [truncCut_def, min_eq_left (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1]

/-- Expectation of the raw truncated innovation `E[truncCut N (ε 0)]`. -/
noncomputable def truncMean {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (ε : ℤ → Ω → ℝ)
    (P : Measure Ω) : ℝ :=
  ∫ ω, truncCut (N : ℝ) (ε 0 ω) ∂P

theorem truncMean_def {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (ε : ℤ → Ω → ℝ)
    (P : Measure Ω) : truncMean N ε P = ∫ ω, truncCut (N : ℝ) (ε 0 ω) ∂P := rfl

/-- Centered bounded innovation `truncCut N (ε t ω) - truncMean N ε P`. -/
noncomputable def truncInnov {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (ε : ℤ → Ω → ℝ)
    (P : Measure Ω) (t : ℤ) (ω : Ω) : ℝ :=
  truncCut (N : ℝ) (ε t ω) - truncMean N ε P

theorem truncInnov_def {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (ε : ℤ → Ω → ℝ)
    (P : Measure Ω) (t : ℤ) (ω : Ω) :
    truncInnov N ε P t ω = truncCut (N : ℝ) (ε t ω) - truncMean N ε P := rfl

/-- Remainder innovation `ε t ω - truncInnov N ε P t ω`. -/
noncomputable def truncRem {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (ε : ℤ → Ω → ℝ)
    (P : Measure Ω) (t : ℤ) (ω : Ω) : ℝ :=
  ε t ω - truncInnov N ε P t ω

theorem truncRem_def {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (ε : ℤ → Ω → ℝ)
    (P : Measure Ω) (t : ℤ) (ω : Ω) :
    truncRem N ε P t ω = ε t ω - truncInnov N ε P t ω := rfl

/-- Linear process driven by the truncated centered innovations `truncInnov N ε P`. -/
noncomputable def truncProc {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (ψ : ℤ → ℝ)
    (ε : ℤ → Ω → ℝ) (P : Measure Ω) : ℤ → Ω → ℝ :=
  twoSidedLinearProcess ψ (truncInnov N ε P)

theorem truncProc_def {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (ψ : ℤ → ℝ)
    (ε : ℤ → Ω → ℝ) (P : Measure Ω) :
    truncProc N ψ ε P = twoSidedLinearProcess ψ (truncInnov N ε P) := rfl

/-- Linear process driven by the truncation remainder innovations `truncRem N ε P`. -/
noncomputable def remProc {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (ψ : ℤ → ℝ)
    (ε : ℤ → Ω → ℝ) (P : Measure Ω) : ℤ → Ω → ℝ :=
  twoSidedLinearProcess ψ (truncRem N ε P)

theorem remProc_def {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (ψ : ℤ → ℝ)
    (ε : ℤ → Ω → ℝ) (P : Measure Ω) :
    remProc N ψ ε P = twoSidedLinearProcess ψ (truncRem N ε P) := rfl

lemma truncInnov_eq_comp {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (ε : ℤ → Ω → ℝ)
    (P : Measure Ω) (t : ℤ) :
    truncInnov N ε P t = (fun x ↦ truncCut (N : ℝ) x - truncMean N ε P) ∘ ε t := rfl

lemma truncRem_eq_comp {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (ε : ℤ → Ω → ℝ)
    (P : Measure Ω) (t : ℤ) :
    truncRem N ε P t = (fun x ↦ x - (truncCut (N : ℝ) x - truncMean N ε P)) ∘ ε t := rfl

lemma isTwoSidedIID_truncInnov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (N : ℕ) :
    IsTwoSidedIID (truncInnov N ε P) P :=
  hε.comp ((continuous_truncCut (N : ℝ)).sub continuous_const).measurable

lemma isTwoSidedIID_truncRem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (N : ℕ) :
    IsTwoSidedIID (truncRem N ε P) P :=
  hε.comp (continuous_id.sub ((continuous_truncCut (N : ℝ)).sub continuous_const)).measurable

lemma memLp_truncInnov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ε : ℤ → Ω → ℝ}
    (hεm : AEStronglyMeasurable (ε 0) P) (N : ℕ) (p : ℝ≥0∞) :
    MemLp (truncInnov N ε P 0) p P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ truncCut (N : ℝ) (ε 0 ω)) P :=
    (continuous_truncCut (N : ℝ)).comp_aestronglyMeasurable hεm
  have hint : Integrable (fun ω ↦ truncCut (N : ℝ) (ε 0 ω)) P :=
    Integrable.of_bound hmeas (N : ℝ) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_truncCut_le_bound (Nat.cast_nonneg N) (ε 0 ω))
  have hmean_bd : |truncMean N ε P| ≤ P.real Set.univ * (N : ℝ) := by
    rw [truncMean]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono hint.abs (integrable_const _) fun ω ↦
        abs_truncCut_le_bound (Nat.cast_nonneg N) (ε 0 ω)).trans_eq (by
          rw [integral_const, smul_eq_mul]))
  refine MemLp.of_bound (hmeas.sub aestronglyMeasurable_const) ((1 + P.real Set.univ) * (N : ℝ))
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, truncInnov]
  exact (abs_sub _ _).trans (by
    linarith [abs_truncCut_le_bound (Nat.cast_nonneg N) (ε 0 ω), hmean_bd])

lemma integral_truncInnov_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hεm : AEStronglyMeasurable (ε 0) P) (N : ℕ) :
    ∫ ω, truncInnov N ε P 0 ω ∂P = 0 := by
  have hint : Integrable (fun ω ↦ truncCut (N : ℝ) (ε 0 ω)) P :=
    Integrable.of_bound ((continuous_truncCut (N : ℝ)).comp_aestronglyMeasurable hεm) (N : ℝ)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_truncCut_le_bound (Nat.cast_nonneg N) (ε 0 ω))
  simp [truncInnov, integral_sub hint (integrable_const _), truncMean]

lemma eLpNorm_truncInnov_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hεLp : MemLp (ε 0) p P) (N : ℕ) :
    eLpNorm (truncInnov N ε P 0) p P ≤ 2 * eLpNorm (ε 0) p P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ truncCut (N : ℝ) (ε 0 ω)) P :=
    (continuous_truncCut (N : ℝ)).comp_aestronglyMeasurable hεLp.aestronglyMeasurable
  have h1 : eLpNorm (fun ω ↦ truncCut (N : ℝ) (ε 0 ω)) p P ≤ eLpNorm (ε 0) p P :=
    eLpNorm_mono_ae hmeas (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_truncCut_le (Nat.cast_nonneg N) (ε 0 ω))
  have hmean_bd : ENNReal.ofReal |truncMean N ε P| ≤ eLpNorm (ε 0) p P := by
    have hint1 : Integrable (fun ω ↦ truncCut (N : ℝ) (ε 0 ω)) P :=
      Integrable.of_bound hmeas (N : ℝ) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_truncCut_le_bound (Nat.cast_nonneg N) (ε 0 ω))
    have hint2 : Integrable (fun ω ↦ |ε 0 ω|) P := (hεLp.mono_exponent hp).integrable le_rfl |>.abs
    have hle : |truncMean N ε P| ≤ ∫ ω, |ε 0 ω| ∂P := by
      rw [truncMean]
      exact abs_integral_le_integral_abs.trans
        (integral_mono hint1.abs hint2 fun ω ↦ abs_truncCut_le (Nat.cast_nonneg N) (ε 0 ω))
    have he1 : eLpNorm (ε 0) 1 P = ENNReal.ofReal (∫ ω, |ε 0 ω| ∂P) := by
      rw [eLpNorm_one_eq_lintegral_eNorm, ofReal_integral_eq_lintegral_ofReal hint2
        (ae_of_all _ fun _ ↦ abs_nonneg _)]
      · exact lintegral_congr fun ω ↦ by simp [Real.eNorm_eq_ofReal_abs]
      · exact hεLp.aestronglyMeasurable
    exact (ENNReal.ofReal_le_ofReal hle).trans (he1 ▸ eLpNorm_le_eLpNorm_of_exponent_le hp)
  have h2 : eLpNorm (fun _ : Ω ↦ truncMean N ε P) p P ≤ eLpNorm (ε 0) p P := by
    rw [eLpNorm_const _ (lt_of_lt_of_le zero_lt_one hp).ne' (IsProbabilityMeasure.ne_zero P)]
    simpa [Real.eNorm_eq_ofReal_abs, measure_univ] using hmean_bd
  calc eLpNorm (truncInnov N ε P 0) p P
      = eLpNorm ((fun ω ↦ truncCut (N : ℝ) (ε 0 ω)) - fun _ ↦ truncMean N ε P) p P := rfl
    _ ≤ eLpNorm (fun ω ↦ truncCut (N : ℝ) (ε 0 ω)) p P +
          eLpNorm (fun _ : Ω ↦ truncMean N ε P) p P := eLpNorm_sub_le hp
    _ ≤ eLpNorm (ε 0) p P + eLpNorm (ε 0) p P := add_le_add h1 h2
    _ = 2 * eLpNorm (ε 0) p P := (two_mul _).symm

lemma eLpNorm_truncRem_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hεLp : MemLp (ε 0) p P) (N : ℕ) :
    eLpNorm (truncRem N ε P 0) p P ≤ 3 * eLpNorm (ε 0) p P := by
  calc eLpNorm (truncRem N ε P 0) p P
      = eLpNorm (ε 0 - truncInnov N ε P 0) p P := rfl
    _ ≤ eLpNorm (ε 0) p P + eLpNorm (truncInnov N ε P 0) p P := eLpNorm_sub_le hp
    _ ≤ eLpNorm (ε 0) p P + 2 * eLpNorm (ε 0) p P :=
        add_le_add le_rfl (eLpNorm_truncInnov_le hp hεLp N)
    _ = 3 * eLpNorm (ε 0) p P := by ring

lemma memLp_truncRem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} {p : ℝ≥0∞}
    (hεLp : MemLp (ε 0) p P) (N : ℕ) :
    MemLp (truncRem N ε P 0) p P :=
  hεLp.sub (memLp_truncInnov hεLp.aestronglyMeasurable N p)

lemma integral_truncRem_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hmean : ∫ ω, ε 0 ω ∂P = 0)
    (hεLp : MemLp (ε 0) 1 P) (N : ℕ) :
    ∫ ω, truncRem N ε P 0 ω ∂P = 0 := by
  have hi1 : Integrable (ε 0) P := hεLp.integrable le_rfl
  have hi2 : Integrable (truncInnov N ε P 0) P :=
    (memLp_truncInnov hεLp.aestronglyMeasurable N 1).integrable le_rfl
  rw [show truncRem N ε P 0 = fun ω ↦ ε 0 ω - truncInnov N ε P 0 ω from rfl,
    integral_sub hi1 hi2, hmean, integral_truncInnov_zero hεLp.aestronglyMeasurable N, sub_zero]

lemma tendsto_truncMean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hmean : ∫ ω, ε 0 ω ∂P = 0)
    (hεLp : MemLp (ε 0) 1 P) :
    Tendsto (fun N : ℕ ↦ truncMean N ε P) atTop (𝓝 0) := by
  have hint : Integrable (fun ω ↦ |ε 0 ω|) P := (hεLp.integrable le_rfl).abs
  have hlim : Tendsto (fun N : ℕ ↦ ∫ ω, truncCut (N : ℝ) (ε 0 ω) ∂P) atTop
      (𝓝 (∫ ω, ε 0 ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ |ε 0 ω|)
      (fun N ↦ (continuous_truncCut (N : ℝ)).comp_aestronglyMeasurable hεLp.aestronglyMeasurable)
      hint (fun N ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_truncCut_le (Nat.cast_nonneg N) (ε 0 ω))
      (ae_of_all _ fun ω ↦ tendsto_truncCut (ε 0 ω))
  simpa [truncMean, hmean] using hlim

lemma tendsto_eLpNorm_truncRem_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hmean : ∫ ω, ε 0 ω ∂P = 0)
    {p : ℕ} (hp : 1 ≤ p) (hεLp : MemLp (ε 0) (p : ℝ≥0∞) P) :
    Tendsto (fun N : ℕ ↦ eLpNorm (truncRem N ε P 0) (p : ℝ≥0∞) P) atTop (𝓝 0) := by
  have hp_ge1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  let g (N : ℕ) (ω : Ω) : ℝ := ε 0 ω - truncCut (N : ℝ) (ε 0 ω)
  have hg_meas (N : ℕ) : AEStronglyMeasurable (g N) P :=
    hεLp.aestronglyMeasurable.sub
      ((continuous_truncCut (N : ℝ)).comp_aestronglyMeasurable hεLp.aestronglyMeasurable)
  have hg_abs_pow_meas (N : ℕ) : AEStronglyMeasurable (fun ω ↦ |g N ω| ^ p) P :=
    (continuous_abs.comp_aestronglyMeasurable (hg_meas N)).pow p
  have hint_pow : Integrable (fun ω ↦ |ε 0 ω| ^ p) P := by
    have h1 := hεLp.integrable_norm_pow (Nat.cast_ne_zero.mpr (by omega))
    simpa [Real.norm_eq_abs] using h1
  have hlim_pow : Tendsto (fun N : ℕ ↦ ∫ ω, |g N ω| ^ p ∂P) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun ω ↦ |ε 0 ω| ^ p)
      hg_abs_pow_meas hint_pow
      (fun N ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) p)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_truncCut_le (Nat.cast_nonneg N) (ε 0 ω)) p)
      (ae_of_all _ fun ω ↦ by
        have h0 : Tendsto (fun N : ℕ ↦ |g N ω| ^ p) atTop (𝓝 (|ε 0 ω - ε 0 ω| ^ p)) :=
          ((tendsto_const_nhds.sub (tendsto_truncCut (ε 0 ω))).abs).pow p
        rwa [sub_self, abs_zero, zero_pow (by omega : p ≠ 0)] at h0)
    simpa using hlim
  have hg_lp (N : ℕ) : eLpNorm (g N) (p : ℝ≥0∞) P ^ p = ENNReal.ofReal (∫ ω, |g N ω| ^ p ∂P) := by
    have hint_g : Integrable (fun ω ↦ |g N ω| ^ p) P :=
      hint_pow.mono' (hg_abs_pow_meas N) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) p)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_truncCut_le (Nat.cast_nonneg N) (ε 0 ω)) p)
    rw [← TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow (by omega : p ≠ 0) (hg_meas N),
      ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) _)]
    exact lintegral_congr fun ω ↦ by
      simp only [Real.eNorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_pow (abs_nonneg _) p).symm
  have hg_zero : Tendsto (fun N : ℕ ↦ eLpNorm (g N) (p : ℝ≥0∞) P) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε₀ hε₀
    have hp_pos : (0 : ℝ≥0∞) < ε₀ ^ p := ENNReal.pow_pos hε₀ p
    have hpow_lim : Tendsto (fun N : ℕ ↦ eLpNorm (g N) (p : ℝ≥0∞) P ^ p) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (∫ ω, |g N ω| ^ p ∂P)) atTop
          (𝓝 (ENNReal.ofReal 0)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_pow
      simpa only [hg_lp, ENNReal.ofReal_zero] using hcomp
    filter_upwards [hpow_lim.eventually (gt_mem_nhds hp_pos)] with N hN
    by_contra! hlt
    exact not_le_of_gt hN (pow_le_pow_left' hlt.le p)
  have hmean_lim : Tendsto (fun N : ℕ ↦ eLpNorm (fun _ : Ω ↦ truncMean N ε P) (p : ℝ≥0∞) P)
      atTop (𝓝 0) := by
    have hne0 : (p : ℝ≥0∞) ≠ 0 := (lt_of_lt_of_le zero_lt_one hp_ge1).ne'
    simp_rw [eLpNorm_const _ hne0 (IsProbabilityMeasure.ne_zero P),
      Real.eNorm_eq_ofReal_abs, measure_univ, ENNReal.one_rpow, mul_one]
    have hcomp : Tendsto (fun N : ℕ ↦ ENNReal.ofReal |truncMean N ε P|) atTop
        (𝓝 (ENNReal.ofReal |0|)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_truncMean_zero hmean (hεLp.mono_exponent hp_ge1)).abs
    simpa only [abs_zero, ENNReal.ofReal_zero] using hcomp
  have hle (N : ℕ) : eLpNorm (truncRem N ε P 0) (p : ℝ≥0∞) P ≤
      eLpNorm (g N) (p : ℝ≥0∞) P + eLpNorm (fun _ : Ω ↦ truncMean N ε P) (p : ℝ≥0∞) P := by
    rw [show truncRem N ε P 0 = g N + fun _ ↦ truncMean N ε P by
      ext ω; simp [truncRem, truncInnov, g]; ring]
    exact eLpNorm_add_le hp_ge1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hg_zero.add hmean_lim) (fun _ ↦ bot_le) hle

lemma twoSidedLinearProcess_ae_eq_add_remProc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ψ : ℤ → ℝ} (hψ : Summable fun j : ℤ ↦ |ψ j|) {ε : ℤ → Ω → ℝ}
    (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 1 P) [IsProbabilityMeasure P] (N : ℕ)
    (t : ℤ) :
    twoSidedLinearProcess ψ ε t =ᵐ[P]
      fun ω ↦ truncProc N ψ ε P t ω + remProc N ψ ε P t ω := by
  have h1 := ae_summable_twoSidedLinearProcess le_rfl (isTwoSidedIID_truncInnov hε N)
    (memLp_truncInnov hεLp.aestronglyMeasurable N 1) hψ t
  have h2 := ae_summable_twoSidedLinearProcess le_rfl (isTwoSidedIID_truncRem hε N)
    (memLp_truncRem hεLp N) hψ t
  filter_upwards [h1, h2] with ω hω₁ hω₂
  rw [twoSidedLinearProcess_apply, truncProc, remProc, twoSidedLinearProcess_apply,
    twoSidedLinearProcess_apply, ← (hω₁.of_abs).tsum_add (hω₂.of_abs)]
  exact tsum_congr fun j ↦ by simp [truncRem]; ring

private lemma tendsto_integral_pow_truncInnov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hmean : ∫ ω, ε 0 ω ∂P = 0)
    {p : ℕ} (hp : 1 ≤ p) (hεLp : MemLp (ε 0) (p : ℝ≥0∞) P)
    {m : ℕ} (hm1 : 1 ≤ m) (hmp : m ≤ p) :
    Tendsto (fun N : ℕ ↦ ∫ ω, truncInnov N ε P 0 ω ^ m ∂P) atTop (𝓝 (∫ ω, ε 0 ω ^ m ∂P)) := by
  let f (N : ℕ) (ω : Ω) : ℂ := (truncInnov N ε P 0 ω : ℂ)
  let f₀ (ω : Ω) : ℂ := (ε 0 ω : ℂ)
  have hf_lp (N : ℕ) : MemLp (f N) (m : ℝ≥0∞) P :=
    (memLp_truncInnov hεLp.aestronglyMeasurable N m).ofReal
  have hf₀_lp : MemLp f₀ (m : ℝ≥0∞) P :=
    (hεLp.mono_exponent (Nat.cast_le.mpr hmp)).ofReal
  have hp_le : (m : ℝ≥0∞) ≤ (p : ℝ≥0∞) := Nat.cast_le.mpr hmp
  have hm_ge1 : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hm1
  have hf_diff (N : ℕ) : eLpNorm (f N - f₀) (m : ℝ≥0∞) P ≤
      eLpNorm (truncRem N ε P 0) (p : ℝ≥0∞) P := by
    have heq : eLpNorm (f N - f₀) (m : ℝ≥0∞) P = eLpNorm (truncRem N ε P 0) (m : ℝ≥0∞) P :=
      eLpNorm_congr_norm_ae ((hf_lp N).aestronglyMeasurable.sub hf₀_lp.aestronglyMeasurable)
        (memLp_truncRem (hεLp.mono_exponent hp_le) N).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          simp only [f, f₀, Pi.sub_apply, truncRem, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, abs_sub_comm])
    rw [heq]
    exact eLpNorm_le_eLpNorm_of_exponent_le hp_le
  let W (N : ℕ) (r : Fin m) (i : Fin m) (ω : Ω) : ℂ :=
    if i = r then f N ω - f₀ ω else if i.1 < r.1 then f N ω else f₀ ω
  have hW_lp (N : ℕ) (r i : Fin m) :
      MemLp (W N r i) ((Finset.univ : Finset (Fin m)).card : ℝ≥0∞) P := by
    rw [card_univ, Fintype.card_fin]
    dsimp only [W]
    split_ifs
    · exact (hf_lp N).sub hf₀_lp
    · exact hf_lp N
    · exact hf₀_lp
  have htel (N : ℕ) (ω : Ω) : f N ω ^ m - f₀ ω ^ m = ∑ r : Fin m, ∏ i : Fin m, W N r i ω := by
    let G (k : ℕ) : ℂ := ∏ i : Fin m, (if i.1 < k then f N ω else f₀ ω)
    have hstep (r : Fin m) : G (r.1 + 1) - G r.1 = ∏ i : Fin m, W N r i ω := by
      dsimp only [G]
      rw [← mul_prod_erase univ _ (mem_univ r), ← mul_prod_erase univ _ (mem_univ r),
        ← mul_prod_erase univ (fun i ↦ W N r i ω) (mem_univ r)]
      have h1 : ∏ i ∈ univ.erase r, (if i.1 < r.1 + 1 then f N ω else f₀ ω) =
          ∏ i ∈ univ.erase r, (if i.1 < r.1 then f N ω else f₀ ω) :=
        prod_congr rfl fun i hi ↦ by
          have : i.1 ≠ r.1 := fun h ↦ (ne_of_mem_erase hi) (Fin.ext h)
          by_cases hlt : i.1 < r.1 <;> simp [hlt, show i.1 < r.1 + 1 ↔ i.1 < r.1 by omega]
      have h2 : ∏ i ∈ univ.erase r, W N r i ω =
          ∏ i ∈ univ.erase r, (if i.1 < r.1 then f N ω else f₀ ω) :=
        prod_congr rfl fun i hi ↦ by simp [W, ne_of_mem_erase hi]
      rw [h1, h2]
      simp [W, sub_mul]
    have hsum_tel : ∑ r : Fin m, (G (r.1 + 1) - G r.1) = G m - G 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ G (k + 1) - G k)]
      exact Finset.sum_range_sub G m
    have hGm : G m = f N ω ^ m := by
      simp [G]
    have hG0 : G 0 = f₀ ω ^ m := by
      simp [G]
    rw [← hGm, ← hG0, ← hsum_tel]
    exact sum_congr rfl fun r _ ↦ hstep r
  have hlim_c : Tendsto (fun N : ℕ ↦ (∫ ω, f N ω ^ m ∂P) - ∫ ω, f₀ ω ^ m ∂P) atTop (𝓝 0) := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨(⟨0, hm1⟩ : Fin m), Finset.mem_univ _⟩
    have hint1 (N : ℕ) : Integrable (fun ω ↦ f N ω ^ m) P := by
      have hi := integrable_prod_of_memLp (S := univ) (fun (_ : Fin m) _ ↦ by
        rw [card_univ, Fintype.card_fin]; exact hf_lp N) (Subset.refl univ) hne
      exact hi.congr (ae_of_all _ fun ω ↦ by simp)
    have hint0 : Integrable (fun ω ↦ f₀ ω ^ m) P := by
      have hi := integrable_prod_of_memLp (S := univ) (fun (_ : Fin m) _ ↦ by
        rw [card_univ, Fintype.card_fin]; exact hf₀_lp) (Subset.refl univ) hne
      exact hi.congr (ae_of_all _ fun ω ↦ by simp)
    have hintW (N : ℕ) (r : Fin m) : Integrable (fun ω ↦ ∏ i : Fin m, W N r i ω) P :=
      integrable_prod_of_memLp (S := univ) (fun i _ ↦ hW_lp N r i) (Subset.refl univ) hne
    let M : ℝ := 2 * (eLpNorm (ε 0) (p : ℝ≥0∞) P).toReal
    have hM_nn : 0 ≤ M := by positivity
    have hfN_bd (N : ℕ) : (eLpNorm (f N) (m : ℝ≥0∞) P).toReal ≤ M := by
      have hre : eLpNorm (f N) (m : ℝ≥0∞) P ≤ 2 * eLpNorm (ε 0) (p : ℝ≥0∞) P := by
        calc eLpNorm (f N) (m : ℝ≥0∞) P
            = eLpNorm (truncInnov N ε P 0) (m : ℝ≥0∞) P :=
              eLpNorm_congr_norm_ae (hf_lp N).aestronglyMeasurable
                (memLp_truncInnov hεLp.aestronglyMeasurable N m).aestronglyMeasurable
                (ae_of_all _ fun ω ↦ by simp [f])
          _ ≤ 2 * eLpNorm (ε 0) (m : ℝ≥0∞) P :=
              eLpNorm_truncInnov_le hm_ge1 (hεLp.mono_exponent hp_le) N
          _ ≤ 2 * eLpNorm (ε 0) (p : ℝ≥0∞) P :=
              mul_le_mul_of_nonneg_left (eLpNorm_le_eLpNorm_of_exponent_le hp_le) zero_le_two
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hεLp.eLpNorm_lt_top.ne)
        hre).trans_eq (by simp [M])
    have hf₀_bd : (eLpNorm f₀ (m : ℝ≥0∞) P).toReal ≤ M := by
      have hre : eLpNorm f₀ (m : ℝ≥0∞) P ≤ eLpNorm (ε 0) (p : ℝ≥0∞) P := by
        calc eLpNorm f₀ (m : ℝ≥0∞) P = eLpNorm (ε 0) (m : ℝ≥0∞) P :=
              eLpNorm_congr_norm_ae hf₀_lp.aestronglyMeasurable hεLp.aestronglyMeasurable
                (ae_of_all _ fun ω ↦ by simp [f₀])
          _ ≤ eLpNorm (ε 0) (p : ℝ≥0∞) P := eLpNorm_le_eLpNorm_of_exponent_le hp_le
      exact (ENNReal.toReal_mono hεLp.eLpNorm_lt_top.ne hre).trans
        (le_mul_of_one_le_left ENNReal.toReal_nonneg one_le_two)
    have hr_bd (N : ℕ) (r : Fin m) : ‖∫ ω, ∏ i : Fin m, W N r i ω ∂P‖ ≤
        M ^ (m - 1) * (eLpNorm (truncRem N ε P 0) (p : ℝ≥0∞) P).toReal := by
      have hprod := norm_integral_prod_le_of_memLp (S := univ) (fun i _ ↦ hW_lp N r i)
        (Subset.refl univ) hne
      rw [card_univ, Fintype.card_fin] at hprod
      refine hprod.trans ?_
      rw [← mul_prod_erase univ _ (mem_univ r)]
      have hWrr : W N r r = f N - f₀ := funext fun ω ↦ by simp [W]
      have hr_le : (eLpNorm (W N r r) (m : ℝ≥0∞) P).toReal ≤
          (eLpNorm (truncRem N ε P 0) (p : ℝ≥0∞) P).toReal := by
        rw [hWrr]
        exact ENNReal.toReal_mono (memLp_truncRem hεLp N).eLpNorm_lt_top.ne (hf_diff N)
      have her_le : ∏ i ∈ univ.erase r, (eLpNorm (W N r i) (m : ℝ≥0∞) P).toReal ≤ M ^ (m - 1) :=
      by
        refine (prod_le_prod₀ (g := fun _ ↦ M) (fun _ _ ↦ ENNReal.toReal_nonneg)
          fun i hi ↦ ?_).trans_eq ?_
        · by_cases hlt : i.1 < r.1
          · have hW_eq : W N r i = f N := funext fun ω ↦ by
              simp [W, ne_of_mem_erase hi, show i < r from hlt]
            rw [hW_eq]; exact hfN_bd N
          · have hW_eq : W N r i = f₀ := funext fun ω ↦ by
              simp [W, ne_of_mem_erase hi, show ¬(i < r) from hlt]
            rw [hW_eq]; exact hf₀_bd
        · rw [prod_const, card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin]
      exact (mul_le_mul hr_le her_le (prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)
    have hnorm_bd (N : ℕ) : ‖(∫ ω, f N ω ^ m ∂P) - ∫ ω, f₀ ω ^ m ∂P‖ ≤
        (m : ℝ) * M ^ (m - 1) * (eLpNorm (truncRem N ε P 0) (p : ℝ≥0∞) P).toReal := by
      rw [← integral_sub (hint1 N) hint0, integral_congr_ae (ae_of_all _ (htel N)),
        integral_finsetSum _ fun r _ ↦ hintW N r]
      refine (norm_sum_le _ _).trans ((sum_le_sum fun r _ ↦ hr_bd N r).trans_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_bd ?_
    have hrem_toReal : Tendsto (fun N : ℕ ↦ (eLpNorm (truncRem N ε P 0) (p : ℝ≥0∞) P).toReal)
        atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_eLpNorm_truncRem_zero hmean hp hεLp)
    simpa using hrem_toReal.const_mul ((m : ℝ) * M ^ (m - 1))
  have hre : Tendsto (fun N : ℕ ↦ (∫ ω, truncInnov N ε P 0 ω ^ m ∂P) - ∫ ω, ε 0 ω ^ m ∂P)
      atTop (𝓝 0) := by
    have hcongr (N : ℕ) : ((∫ ω, f N ω ^ m ∂P) - ∫ ω, f₀ ω ^ m ∂P).re =
        (∫ ω, truncInnov N ε P 0 ω ^ m ∂P) - ∫ ω, ε 0 ω ^ m ∂P := by
      have heq1 : ∫ ω, f N ω ^ m ∂P = ((∫ ω, truncInnov N ε P 0 ω ^ m ∂P : ℝ) : ℂ) := by
        simp_rw [f, ← Complex.ofReal_pow]; exact integral_complex_ofReal
      have heq0 : ∫ ω, f₀ ω ^ m ∂P = ((∫ ω, ε 0 ω ^ m ∂P : ℝ) : ℂ) := by
        simp_rw [f₀, ← Complex.ofReal_pow]; exact integral_complex_ofReal
      rw [heq1, heq0, ← Complex.ofReal_sub, Complex.ofReal_re]
    have hcomp : Tendsto (fun N : ℕ ↦ ((∫ ω, f N ω ^ m ∂P) - ∫ ω, f₀ ω ^ m ∂P).re)
        atTop (𝓝 (0 : ℂ).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hlim_c
    rw [Complex.zero_re] at hcomp
    exact hcomp.congr hcongr
  simpa only [sub_add_cancel, zero_add] using hre.add_const (∫ ω, ε 0 ω ^ m ∂P)

/-- Convergence of diagonal cumulants `diagCumulant s (truncInnov N 0) → diagCumulant s (ε 0)`. -/
theorem tendsto_diagCumulant_truncInnov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hmean : ∫ ω, ε 0 ω ∂P = 0)
    {p : ℕ} (hp : 1 ≤ p) (hεLp : MemLp (ε 0) (p : ℝ≥0∞) P)
    {s : ℕ} (hsp : s ≤ p) :
    Tendsto (fun N : ℕ ↦ diagCumulant s (truncInnov N ε P 0) P) atTop
      (𝓝 (diagCumulant s (ε 0) P)) := by
  simp_rw [diagCumulant_def, jointCumulant_eq_sum_finpartition]
  refine tendsto_finsetSum _ fun P' _ ↦ Tendsto.const_mul _ <|
    tendsto_finsetProd P'.parts fun B hB ↦ ?_
  have hB1 : 1 ≤ B.card := one_le_card.mpr (P'.nonempty_of_mem_parts hB)
  have hBp : B.card ≤ p := (card_le_univ B).trans (by simpa using hsp)
  simpa only [Finset.prod_const] using tendsto_integral_pow_truncInnov hmean hp hεLp hB1 hBp

/-- Convergence of asymptotic covariances `asympCov (truncProc N) P g₁ g₂ → asympCov X P g₁ g₂`
whenever `ε 0 ∈ L^{k₁ + k₂ + 2}`. -/
theorem tendsto_asympCov_truncProc {k₁ k₂ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ψ : ℤ → ℝ} (hψ : Summable fun j : ℤ ↦ |ψ j|)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hmean : ∫ ω, ε 0 ω ∂P = 0)
    (hεLp : MemLp (ε 0) ((k₁ + k₂ + 2 : ℕ) : ℝ≥0∞) P)
    (g₁ : (Fin k₁ → ℝ) → ℂ) (g₂ : (Fin k₂ → ℝ) → ℂ) :
    Tendsto (fun N : ℕ ↦ asympCov (truncProc N ψ ε P) P g₁ g₂) atTop
      (𝓝 (asympCov (twoSidedLinearProcess ψ ε) P g₁ g₂)) := by
  simp_rw [asympCov_def]
  refine tendsto_finsetSum _ fun m _ ↦ ?_
  split_ifs with hm
  · simp_rw [asympCovLayer_def]
    refine Tendsto.const_mul _ <| tendsto_finsetSum _ fun A hA ↦ tendsto_finsetSum _ fun B hB ↦ ?_
    split_ifs with hAb
    · let κProd (η : ℤ → Ω → ℝ) : ℂ :=
        ∏ j : Fin m, (diagCumulant (pairRowBlock A B j).card (η 0) P : ℂ)
      let tfProd (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) : ℂ :=
        ∏ j : Fin m, filterTransferFun ψ (-∑ i, blockFreqVec A B j θ ω i) *
          ∏ i, filterTransferFun ψ (blockFreqVec A B j θ ω i)
      have hblock_fac {η : ℤ → Ω → ℝ} (hη : IsTwoSidedIID η P)
          (hηLp : MemLp (η 0) ((k₁ + k₂ + 2 : ℕ) : ℝ≥0∞) P) (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) :
          blockPolyspectrumProd (twoSidedLinearProcess ψ η) P A B θ ω =
            κProd η * tfProd θ ω := by
        dsimp only [κProd, tfProd]
        rw [blockPolyspectrumProd_def, ← prod_mul_distrib]
        refine prod_congr rfl fun j _ ↦ ?_
        have hpos : 1 ≤ (pairRowBlock A B j).card := by
          obtain ⟨c, hc⟩ := hAb.2.1 j
          exact one_le_card.mpr ⟨Sum.inl c, inl_mem_pairRowBlock.mpr hc⟩
        have hle : (pairRowBlock A B j).card ≤ k₁ + k₂ + 2 :=
          (card_le_univ _).trans_eq (by simp; ring)
        have hk_eq : (pairRowBlock A B j).card - 1 + 1 = (pairRowBlock A B j).card :=
          Nat.sub_add_cancel hpos
        rw [polyspectralDensity_twoSidedLinearProcess hη
          (hηLp.mono_exponent (Nat.cast_le.mpr (hk_eq ▸ hle))) hψ, hk_eq]; ring
      let I_tf : ℂ := ∫ z in torusBox (k₁ + 1 - m + k₂),
        g₁ (constrainedTheta hm hAb B z) * conj (g₂ (constrainedOmega z)) *
          tfProd (constrainedTheta hm hAb B z) (constrainedOmega z)
        ∂(torusMeasure (k₁ + 1 - m + k₂))
      have hint_eq (N : ℕ) :
          (∫ z in torusBox (k₁ + 1 - m + k₂),
            g₁ (constrainedTheta hm hAb B z) * conj (g₂ (constrainedOmega z)) *
              blockPolyspectrumProd (truncProc N ψ ε P) P A B (constrainedTheta hm hAb B z)
                (constrainedOmega z) ∂(torusMeasure (k₁ + 1 - m + k₂))) =
          κProd (truncInnov N ε P) * I_tf := by
        have heq : (fun z ↦ g₁ (constrainedTheta hm hAb B z) * conj (g₂ (constrainedOmega z)) *
            blockPolyspectrumProd (truncProc N ψ ε P) P A B (constrainedTheta hm hAb B z)
              (constrainedOmega z)) = fun z ↦ κProd (truncInnov N ε P) *
              (g₁ (constrainedTheta hm hAb B z) * conj (g₂ (constrainedOmega z)) *
                tfProd (constrainedTheta hm hAb B z) (constrainedOmega z)) := funext fun z ↦ by
          rw [truncProc, hblock_fac (isTwoSidedIID_truncInnov hε N)
            (memLp_truncInnov hεLp.aestronglyMeasurable N _)]
          ring
        rw [setIntegral_congr_fun (measurableSet_torusBox _) fun z _ ↦ congrFun heq z,
          integral_const_mul]
      have hint_lim :
          (∫ z in torusBox (k₁ + 1 - m + k₂),
            g₁ (constrainedTheta hm hAb B z) * conj (g₂ (constrainedOmega z)) *
              blockPolyspectrumProd (twoSidedLinearProcess ψ ε) P A B
                (constrainedTheta hm hAb B z) (constrainedOmega z)
            ∂(torusMeasure (k₁ + 1 - m + k₂))) = κProd ε * I_tf := by
        have heq : (fun z ↦ g₁ (constrainedTheta hm hAb B z) * conj (g₂ (constrainedOmega z)) *
            blockPolyspectrumProd (twoSidedLinearProcess ψ ε) P A B
              (constrainedTheta hm hAb B z) (constrainedOmega z)) = fun z ↦ κProd ε *
              (g₁ (constrainedTheta hm hAb B z) * conj (g₂ (constrainedOmega z)) *
                tfProd (constrainedTheta hm hAb B z) (constrainedOmega z)) := funext fun z ↦ by
          rw [hblock_fac hε hεLp]
          ring
        rw [setIntegral_congr_fun (measurableSet_torusBox _) fun z _ ↦ congrFun heq z,
          integral_const_mul]
      simp_rw [hint_eq, hint_lim]
      refine Tendsto.mul_const I_tf (tendsto_finsetProd univ fun j _ ↦ ?_)
      have hle : (pairRowBlock A B j).card ≤ k₁ + k₂ + 2 :=
        (card_le_univ _).trans_eq (by simp; ring)
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_diagCumulant_truncInnov hmean (by omega : 1 ≤ k₁ + k₂ + 2) hεLp hle)
    · exact tendsto_const_nhds
  · exact tendsto_const_nhds

end TruncationSetup

end Papers.arxiv_2410_15187
