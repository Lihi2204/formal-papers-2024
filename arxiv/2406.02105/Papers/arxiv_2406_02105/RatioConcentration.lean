module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, "Can Kernel
   Methods Explain How the Data Affects Neural Collapse?", arXiv:2406.02105 (v3),
   https://arxiv.org/abs/2406.02105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02105.GenericExpectations
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Ratio-Expectation Concentration and Fourth-Moment Sample Bounds

Provides classwise sample first and second moment bounds under uniform fourth-moment hypotheses,
fourth-moment Marcinkiewicz--Zygmund-type tail decay for independent sample averages, and
ratio-expectation convergence under decaying variances and a linear-in-$m$ ratio bound without
almost-sure boundedness assumptions, supporting both ReLU (`ReluAsymptotics`) and linear data
(`RelativeNC1`) $\mathcal{N}\mathcal{C}_1$ limit theorems in Vignesh Kothapalli and Tom Tirer,
*"Can Kernel Methods Explain How the Data Affects Neural Collapse?"* (`arXiv:2406.02105v3`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_02105.sampleMean`, `Papers.arxiv_2406_02105.sampleMeanSq`,
  `Papers.arxiv_2406_02105.sampleMean_sq_le_sampleMeanSq`,
  `Papers.arxiv_2406_02105.sampleMean_props_fourth_moment`: classwise sample first and second
  moments and $O(1/n_c)$ variance decay under uniform fourth-moment bounds.
* `Papers.arxiv_2406_02105.integral_sum_pow_four_le_of_iIndepFun`,
  `Papers.arxiv_2406_02105.tendsto_mul_measureReal_avg_sub_ge_zero_of_fourth_moment`:
  exact fourth-moment expansion for sums of independent centered random variables and $O(m^{-1})$
  Markov tail decay for `m * P(ε ≤ |avg - μ₀|)`.
* `Papers.arxiv_2406_02105.tendsto_integral_ratio_of_linear_bound_and_tail`:
  ratio-expectation convergence $\int W_m / B_m \, dP_m \to \mu_W / \mu_B$ under $L^2$ trace
  moments, decaying variances, a linear-in-$m$ ratio bound, and `m * P(B_m < μ_B / 4) → 0`.

## Source correspondence

* Appendix C (`app:general_results_nc1`, `lemma:generic_exp_nc1`):
  `tendsto_integral_ratio_of_linear_bound_and_tail` provides the rigorous ratio-expectation
  convergence theorem justifying the large-sample passage from expected traces to expected
  $\mathcal{N}\mathcal{C}_1$ ratios in Section 5.3, Appendix D, and Appendix F.
* Section 5.3 / Appendix D / Appendix F: `sampleMean`, `sampleMeanSq`,
  `sampleMean_props_fourth_moment`, and
  `tendsto_mul_measureReal_avg_sub_ge_zero_of_fourth_moment`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace Papers.arxiv_2406_02105

/-! ### Private $L^p$, Variance, and Fourth-Moment Helpers -/

private theorem memLp_two_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P) : MemLp f 2 P :=
  hf.mono_exponent (by norm_num)

private theorem integrable_pow_four_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 P) : Integrable (fun ω => f ω ^ 4) P := by
  have h := hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  have heq : (fun ω => ‖f ω‖ ^ 4) = fun ω => f ω ^ 4 := by
    funext ω
    rw [Real.norm_eq_abs, show |f ω| ^ 4 = (|f ω| ^ 2) ^ 2 by ring, sq_abs]
    ring
  rwa [heq] at h

private theorem memLp_sq_two_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 P) : MemLp (fun ω => f ω ^ 2) 2 P := by
  have hsq : MemLp (f ^ 2) 2 P := by
    rw [memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)]
    simpa only [Pi.pow_apply, show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using
      integrable_pow_four_of_memLp_four hf
  exact hsq

private theorem integrable_mul_three_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g h k : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P)
    (hh : MemLp h 4 P) (hk : MemLp k 4 P) :
    Integrable (fun ω => f ω * g ω * h ω * k ω) P := by
  have hdom : Integrable (fun ω => f ω ^ 4 + g ω ^ 4 + h ω ^ 4 + k ω ^ 4) P :=
    (((integrable_pow_four_of_memLp_four hf).add (integrable_pow_four_of_memLp_four hg)).add
      (integrable_pow_four_of_memLp_four hh)).add (integrable_pow_four_of_memLp_four hk)
  refine hdom.mono'
    (((hf.aestronglyMeasurable.mul hg.aestronglyMeasurable).mul hh.aestronglyMeasurable).mul
      hk.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  have h1 : |f ω| * |g ω| ≤ (f ω ^ 2 + g ω ^ 2) / 2 := by
    nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
  have h2 : |h ω| * |k ω| ≤ (h ω ^ 2 + k ω ^ 2) / 2 := by
    nlinarith [sq_nonneg (|h ω| - |k ω|), sq_abs (h ω), sq_abs (k ω)]
  have h3 : |f ω| * |g ω| * |h ω| * |k ω| ≤
      ((f ω ^ 2 + g ω ^ 2) / 2) * ((h ω ^ 2 + k ω ^ 2) / 2) := by
    rw [mul_assoc (|f ω| * |g ω|)]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : ((f ω ^ 2 + g ω ^ 2) / 2) * ((h ω ^ 2 + k ω ^ 2) / 2) ≤
      f ω ^ 4 + g ω ^ 4 + h ω ^ 4 + k ω ^ 4 := by
    nlinarith [sq_nonneg (f ω ^ 2 - h ω ^ 2), sq_nonneg (f ω ^ 2 - k ω ^ 2),
      sq_nonneg (g ω ^ 2 - h ω ^ 2), sq_nonneg (g ω ^ 2 - k ω ^ 2),
      sq_nonneg (f ω ^ 2), sq_nonneg (g ω ^ 2), sq_nonneg (h ω ^ 2), sq_nonneg (k ω ^ 2)]
  linarith

private theorem memLp_finset_sum_priv {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω => ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : MemLp (fun _ : Ω => (0 : ℝ)) p P := by
      simpa only [Pi.zero_def] using (MemLp.zero : MemLp (0 : Ω → ℝ) p P)
    simpa only [Finset.sum_empty] using hz
  | @insert a s ha ih =>
    have hfa : MemLp (f a) p P := hf a (Finset.mem_insert_self a s)
    have hfs : MemLp (fun ω => ∑ i ∈ s, f i ω) p P :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

private theorem integrable_finset_sum_priv {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : Integrable (fun _ : Ω => (0 : ℝ)) P := by
      simpa only [Pi.zero_def] using (integrable_zero Ω ℝ P)
    simpa only [Finset.sum_empty] using hz
  | @insert a s ha ih =>
    have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω => ∑ i ∈ s, f i ω) P :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

private theorem integral_finset_sum_priv {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hfs_int : Integrable (fun ω => ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum_priv s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [heq, integral_add hfa hfs_int, ih fun i hi => hf i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha]

private theorem abs_covariance_le_half_add_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W B : Ω → ℝ}
    (hW : MemLp W 2 P) (hB : MemLp B 2 P) :
    |covariance W B P| ≤ (variance W P + variance B P) / 2 := by
  have hW_int : Integrable (fun ω => (W ω - ∫ ω', W ω' ∂P) ^ 2) P :=
    (hW.sub (memLp_const _)).integrable_sq
  have hB_int : Integrable (fun ω => (B ω - ∫ ω', B ω' ∂P) ^ 2) P :=
    (hB.sub (memLp_const _)).integrable_sq
  have hprod_int : Integrable (fun ω => (W ω - ∫ ω', W ω' ∂P) * (B ω - ∫ ω', B ω' ∂P)) P :=
    (hW.sub (memLp_const _)).integrable_mul (hB.sub (memLp_const _))
  rw [covariance]
  calc |∫ ω, (W ω - ∫ ω', W ω' ∂P) * (B ω - ∫ ω', B ω' ∂P) ∂P|
      ≤ ∫ ω, |(W ω - ∫ ω', W ω' ∂P) * (B ω - ∫ ω', B ω' ∂P)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ((W ω - ∫ ω', W ω' ∂P) ^ 2 + (B ω - ∫ ω', B ω' ∂P) ^ 2) / 2 ∂P := by
        refine integral_mono_ae hprod_int.abs ((hW_int.add hB_int).div_const 2)
          (ae_of_all _ fun ω => ?_)
        dsimp only; rw [abs_mul]
        nlinarith [sq_nonneg (|W ω - ∫ ω', W ω' ∂P| - |B ω - ∫ ω', B ω' ∂P|),
          sq_abs (W ω - ∫ ω', W ω' ∂P), sq_abs (B ω - ∫ ω', B ω' ∂P)]
    _ = (variance W P + variance B P) / 2 := by
        rw [integral_div, integral_add hW_int hB_int,
          ← variance_eq_integral hW.aemeasurable, ← variance_eq_integral hB.aemeasurable]

private theorem variance_le_integral_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P) (a : ℝ) :
    variance Y P ≤ ∫ ω, (Y ω - a) ^ 2 ∂P := by
  set μ := ∫ ω', Y ω' ∂P
  have hY_int : Integrable Y P := hY.integrable one_le_two
  have hYc_sq : Integrable (fun ω => (Y ω - μ) ^ 2) P := (hY.sub (memLp_const _)).integrable_sq
  have hYc : Integrable (fun ω => Y ω - μ) P := hY_int.sub (integrable_const _)
  have hexp : (fun ω => (Y ω - a) ^ 2) = fun ω =>
      ((Y ω - μ) ^ 2 + 2 * (μ - a) * (Y ω - μ)) + (μ - a) ^ 2 := funext fun ω => by ring
  have h_int_sub : (∫ ω, (Y ω - a) ^ 2 ∂P) = variance Y P + (μ - a) ^ 2 := by
    rw [hexp, integral_add (f := fun ω => (Y ω - μ) ^ 2 + 2 * (μ - a) * (Y ω - μ))
        (g := fun _ => (μ - a) ^ 2) (hYc_sq.add (hYc.const_mul _)) (integrable_const _),
      integral_add (f := fun ω => (Y ω - μ) ^ 2)
        (g := fun ω => 2 * (μ - a) * (Y ω - μ)) hYc_sq (hYc.const_mul _),
      integral_const_mul, integral_sub hY_int (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self, mul_zero, add_zero,
      integral_const, probReal_univ, one_smul, ← variance_eq_integral hY.aemeasurable]
  linarith [sq_nonneg (μ - a)]

private theorem variance_add_le_two_mul_priv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    variance (fun ω => U ω + V ω) P ≤ 2 * variance U P + 2 * variance V P := by
  have h := variance_fun_add hU hV
  have hcov := abs_le.mp (abs_covariance_le_half_add_variance hU hV); linarith

private theorem variance_sub_le_two_mul_priv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    variance (fun ω => U ω - V ω) P ≤ 2 * variance U P + 2 * variance V P := by
  have h := variance_fun_sub hU hV
  have hcov := abs_le.mp (abs_covariance_le_half_add_variance hU hV); linarith

private theorem integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ ω, |f ω| ∂P) ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have hf_int : Integrable (fun ω => |f ω|) P := (hf.integrable one_le_two).abs
  have hf_sq_int : Integrable (fun ω => f ω ^ 2) P := hf.integrable_sq
  have hsq_nn : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg (f ω)
  have hvar := variance_nonneg (fun ω => |f ω|) P
  have hmem_abs : MemLp (fun ω => |f ω|) 2 P := hf.norm
  have hvar_eq := variance_eq_sub hmem_abs
  change variance (fun ω => |f ω|) P =
    (∫ ω, |f ω| ^ 2 ∂P) - (∫ ω, |f ω| ∂P) ^ 2 at hvar_eq
  simp_rw [sq_abs] at hvar_eq
  have hsq_le : (∫ ω, |f ω| ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by linarith
  have habs_nn : 0 ≤ ∫ ω, |f ω| ∂P := integral_nonneg fun ω => abs_nonneg (f ω)
  calc (∫ ω, |f ω| ∂P) = Real.sqrt ((∫ ω, |f ω| ∂P) ^ 2) := (Real.sqrt_sq habs_nn).symm
    _ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := Real.sqrt_le_sqrt hsq_le

private theorem integral_sq_sq_le_integral_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P) :
    (∫ ω, f ω ^ 2 ∂P) ^ 2 ≤ ∫ ω, f ω ^ 4 ∂P := by
  have hsq2 : MemLp (fun ω => f ω ^ 2) 2 P := memLp_sq_two_of_memLp_four hf
  have hvar := variance_nonneg (fun ω => f ω ^ 2) P
  have hvar_eq := variance_eq_sub hsq2
  change variance (fun ω => f ω ^ 2) P =
    (∫ ω, (f ω ^ 2) ^ 2 ∂P) - (∫ ω, f ω ^ 2 ∂P) ^ 2 at hvar_eq
  have h4 : (fun ω => (f ω ^ 2) ^ 2) = fun ω => f ω ^ 4 := funext fun ω => by ring
  rw [h4] at hvar_eq
  linarith

private lemma variance_avg_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (hm : 0 < m)
    {Y : Fin m → Ω → ℝ} {M : ℝ} (hmem : ∀ i, MemLp (Y i) 2 P)
    (hpair : Set.Pairwise ↑(Finset.univ : Finset (Fin m)) fun i j => Y i ⟂ᵢ[P] Y j)
    (hvar : ∀ i, variance (Y i) P ≤ M) :
    variance (fun ω => (1 / (m : ℝ)) * ∑ i : Fin m, Y i ω) P ≤ M / (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show (fun ω => (1 / (m : ℝ)) * ∑ i : Fin m, Y i ω) =
      fun ω => (1 / (m : ℝ)) * (∑ i : Fin m, Y i) ω by ext ω; simp [Finset.sum_apply],
    variance_const_mul, IndepFun.variance_sum (s := Finset.univ) (fun i _ => hmem i) hpair]
  calc (1 / (m : ℝ)) ^ 2 * ∑ i : Fin m, variance (Y i) P
      ≤ (1 / (m : ℝ)) ^ 2 * ∑ _i : Fin m, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hvar i) (sq_nonneg _)
    _ = M / (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_ne]

/-! ### Fourth-Moment Expansion for Independent Centered Sums -/

private lemma integral_mul_four_zero_of_unique_index {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {Z : Fin N → Ω → ℝ}
    (hindep : iIndepFun (fun i ω => Z i ω) P)
    (hmem : ∀ i, MemLp (Z i) 4 P) (hmean : ∀ i, (∫ ω, Z i ω ∂P) = 0)
    {i j k l : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    (∫ ω, Z i ω * Z j ω * Z k ω * Z l ω ∂P) = 0 := by
  let S : Finset (Fin N) := {j, k, l}
  have hdisj : Disjoint ({i} : Finset (Fin N)) S := by
    simp [S, hij, hik, hil]
  have hind_fin := hindep.indepFun_finset₀ ({i} : Finset (Fin N)) S hdisj
    (fun r => (hmem r).aemeasurable)
  let f1 : (({i} : Finset (Fin N)) → ℝ) → ℝ := fun v => v ⟨i, Finset.mem_singleton_self i⟩
  let f2 : (S → ℝ) → ℝ := fun v =>
    v ⟨j, by simp [S]⟩ * v ⟨k, by simp [S]⟩ * v ⟨l, by simp [S]⟩
  have hf1_meas : Measurable f1 := measurable_pi_apply _
  have hf2_meas : Measurable f2 :=
    ((measurable_pi_apply (⟨j, by simp [S]⟩ : S)).mul
      (measurable_pi_apply (⟨k, by simp [S]⟩ : S))).mul
      (measurable_pi_apply (⟨l, by simp [S]⟩ : S))
  have hind_prod :
      IndepFun (fun ω => Z i ω) (fun ω => Z j ω * Z k ω * Z l ω) P :=
    hind_fin.comp hf1_meas hf2_meas
  have hZ1_asm : AEStronglyMeasurable (fun ω => Z i ω) P := (hmem i).aestronglyMeasurable
  have hZ2_asm : AEStronglyMeasurable (fun ω => Z j ω * Z k ω * Z l ω) P :=
    (((hmem j).aestronglyMeasurable.mul (hmem k).aestronglyMeasurable).mul
      (hmem l).aestronglyMeasurable)
  have hmul := hind_prod.integral_mul_eq_mul_integral hZ1_asm hZ2_asm
  have hrew : (fun ω => Z i ω * Z j ω * Z k ω * Z l ω) =
      (fun ω => Z i ω) * (fun ω => Z j ω * Z k ω * Z l ω) := by
    funext ω; simp [Pi.mul_apply]; ring
  rw [hrew, hmul, hmean i, zero_mul]

private lemma integral_sq_mul_sq_le_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {Z : Fin N → Ω → ℝ}
    (hindep : iIndepFun (fun i ω => Z i ω) P) (hmem : ∀ i, MemLp (Z i) 4 P)
    {C₄ : ℝ} (hC₄ : 0 ≤ C₄) (hmom : ∀ i, (∫ ω, Z i ω ^ 4 ∂P) ≤ C₄)
    {a b : Fin N} (hab : a ≠ b) :
    (∫ ω, Z a ω ^ 2 * Z b ω ^ 2 ∂P) ≤ C₄ := by
  have hind : IndepFun (fun ω => Z a ω ^ 2) (fun ω => Z b ω ^ 2) P :=
    (hindep.indepFun hab).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hmul := hind.integral_mul_eq_mul_integral
    ((hmem a).aestronglyMeasurable.pow 2) ((hmem b).aestronglyMeasurable.pow 2)
  change (∫ ω, ((fun ω => Z a ω ^ 2) * (fun ω => Z b ω ^ 2)) ω ∂P) =
    (∫ ω, Z a ω ^ 2 ∂P) * (∫ ω, Z b ω ^ 2 ∂P) at hmul
  rw [show (fun ω => Z a ω ^ 2 * Z b ω ^ 2) =
      (fun ω => ((fun ω => Z a ω ^ 2) * (fun ω => Z b ω ^ 2)) ω) from rfl, hmul]
  have ha_sq : (∫ ω, Z a ω ^ 2 ∂P) ^ 2 ≤ C₄ :=
    (integral_sq_sq_le_integral_pow_four (hmem a)).trans (hmom a)
  have hb_sq : (∫ ω, Z b ω ^ 2 ∂P) ^ 2 ≤ C₄ :=
    (integral_sq_sq_le_integral_pow_four (hmem b)).trans (hmom b)
  have ha_nn : 0 ≤ ∫ ω, Z a ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hb_nn : 0 ≤ ∫ ω, Z b ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have ha_le : (∫ ω, Z a ω ^ 2 ∂P) ≤ Real.sqrt C₄ := by
    rw [← Real.sqrt_sq ha_nn]; exact Real.sqrt_le_sqrt ha_sq
  have hb_le : (∫ ω, Z b ω ^ 2 ∂P) ≤ Real.sqrt C₄ := by
    rw [← Real.sqrt_sq hb_nn]; exact Real.sqrt_le_sqrt hb_sq
  calc (∫ ω, Z a ω ^ 2 ∂P) * (∫ ω, Z b ω ^ 2 ∂P)
      ≤ Real.sqrt C₄ * Real.sqrt C₄ := mul_le_mul ha_le hb_le hb_nn (Real.sqrt_nonneg _)
    _ = C₄ := Real.mul_self_sqrt hC₄

/-- Fourth-moment bound for sums of independent centered random variables: if
$Z_1, \dots, Z_N$ are mutually independent with $\mathbb{E}[Z_i] = 0$ and
$\mathbb{E}[Z_i^4] \le C_4$, then $\mathbb{E}[(\sum_{i=1}^N Z_i)^4] \le 3 N^2 C_4$. -/
theorem integral_sum_pow_four_le_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {Z : Fin N → Ω → ℝ}
    (hindep : iIndepFun (fun i ω => Z i ω) P)
    (hmem : ∀ i, MemLp (Z i) 4 P) (hmean : ∀ i, (∫ ω, Z i ω ∂P) = 0)
    {C₄ : ℝ} (hC₄ : 0 ≤ C₄) (hmom : ∀ i, (∫ ω, Z i ω ^ 4 ∂P) ≤ C₄) :
    (∫ ω, (∑ i : Fin N, Z i ω) ^ 4 ∂P) ≤ 3 * (N : ℝ) ^ 2 * C₄ := by
  have hexp (ω : Ω) :
      (∑ i : Fin N, Z i ω) ^ 4 =
        ∑ p : Fin N × Fin N × Fin N × Fin N,
          Z p.1 ω * Z p.2.1 ω * Z p.2.2.1 ω * Z p.2.2.2 ω := by
    calc (∑ i : Fin N, Z i ω) ^ 4
        = (∑ i : Fin N, Z i ω) * ((∑ j : Fin N, Z j ω) *
            ((∑ k : Fin N, Z k ω) * (∑ l : Fin N, Z l ω))) := by ring
      _ = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            Z i ω * (Z j ω * (Z k ω * Z l ω)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ p : Fin N × Fin N × Fin N × Fin N,
            Z p.1 ω * Z p.2.1 ω * Z p.2.2.1 ω * Z p.2.2.2 ω := by
          simp only [Fintype.sum_prod_type, mul_assoc]
  simp_rw [hexp]
  rw [integral_finset_sum_priv Finset.univ fun p _ =>
    integrable_mul_three_of_memLp_four (hmem p.1) (hmem p.2.1) (hmem p.2.2.1) (hmem p.2.2.2)]
  let isPair (p : Fin N × Fin N × Fin N × Fin N) : Prop :=
    (p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2) ∨
    (p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2) ∨
    (p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1)
  have hterm (p : Fin N × Fin N × Fin N × Fin N) :
      (∫ ω, Z p.1 ω * Z p.2.1 ω * Z p.2.2.1 ω * Z p.2.2.2 ω ∂P) ≤
        if isPair p then C₄ else 0 := by
    rcases p with ⟨i, j, k, l⟩
    dsimp only [isPair]
    by_cases hp : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
    · simp only [hp, ↓reduceIte]
      rcases hp with ⟨hij, hkl⟩ | ⟨hik, hjl⟩ | ⟨hil, hjk⟩
      · subst hij; subst hkl
        have heq : (fun ω => Z i ω * Z i ω * Z k ω * Z k ω) = fun ω => Z i ω ^ 2 * Z k ω ^ 2 := by
          funext ω; ring
        rw [heq]
        by_cases hik : i = k
        · subst hik
          simpa only [show ∀ x : ℝ, x ^ 2 * x ^ 2 = x ^ 4 by intro x; ring] using hmom i
        · exact integral_sq_mul_sq_le_of_indep hindep hmem hC₄ hmom hik
      · subst hik; subst hjl
        have heq : (fun ω => Z i ω * Z j ω * Z i ω * Z j ω) = fun ω => Z i ω ^ 2 * Z j ω ^ 2 := by
          funext ω; ring
        rw [heq]
        by_cases hij : i = j
        · subst hij
          simpa only [show ∀ x : ℝ, x ^ 2 * x ^ 2 = x ^ 4 by intro x; ring] using hmom i
        · exact integral_sq_mul_sq_le_of_indep hindep hmem hC₄ hmom hij
      · subst hil; subst hjk
        have heq : (fun ω => Z i ω * Z j ω * Z j ω * Z i ω) = fun ω => Z i ω ^ 2 * Z j ω ^ 2 := by
          funext ω; ring
        rw [heq]
        by_cases hij : i = j
        · subst hij
          simpa only [show ∀ x : ℝ, x ^ 2 * x ^ 2 = x ^ 4 by intro x; ring] using hmom i
        · exact integral_sq_mul_sq_le_of_indep hindep hmem hC₄ hmom hij
    · simp only [hp, ↓reduceIte]
      have hzero : (∫ ω, Z i ω * Z j ω * Z k ω * Z l ω ∂P) = 0 := by
        by_cases hij : i = j
        · by_cases hik : i = k
          · have hil : i ≠ l := fun h => hp (Or.inl ⟨hij, hik.symm.trans h⟩)
            have heq : (fun ω => Z i ω * Z j ω * Z k ω * Z l ω) =
                fun ω => Z l ω * Z i ω * Z j ω * Z k ω := funext fun ω => by ring
            rw [heq]
            exact integral_mul_four_zero_of_unique_index hindep hmem hmean
              hil.symm (hij ▸ hil.symm) (hik ▸ hil.symm)
          · have hkl : k ≠ l := fun h => hp (Or.inl ⟨hij, h⟩)
            have heq : (fun ω => Z i ω * Z j ω * Z k ω * Z l ω) =
                fun ω => Z k ω * Z i ω * Z j ω * Z l ω := funext fun ω => by ring
            rw [heq]
            exact integral_mul_four_zero_of_unique_index hindep hmem hmean
              (Ne.symm hik) (hij ▸ Ne.symm hik) hkl
        · by_cases hik : i = k
          · have hjl : j ≠ l := fun h => hp (Or.inr (Or.inl ⟨hik, h⟩))
            have heq : (fun ω => Z i ω * Z j ω * Z k ω * Z l ω) =
                fun ω => Z j ω * Z i ω * Z k ω * Z l ω := funext fun ω => by ring
            rw [heq]
            exact integral_mul_four_zero_of_unique_index hindep hmem hmean
              (Ne.symm hij) (hik ▸ Ne.symm hij) hjl
          · by_cases hil : i = l
            · have hjk : j ≠ k := fun h => hp (Or.inr (Or.inr ⟨hil, h⟩))
              have heq : (fun ω => Z i ω * Z j ω * Z k ω * Z l ω) =
                  fun ω => Z j ω * Z i ω * Z k ω * Z l ω := funext fun ω => by ring
              rw [heq]
              exact integral_mul_four_zero_of_unique_index hindep hmem hmean
                (Ne.symm hij) hjk (hil ▸ Ne.symm hij)
            · exact integral_mul_four_zero_of_unique_index hindep hmem hmean hij hik hil
      exact hzero.le
  have hsum_le :
      (∑ p : Fin N × Fin N × Fin N × Fin N,
          ∫ ω, Z p.1 ω * Z p.2.1 ω * Z p.2.2.1 ω * Z p.2.2.2 ω ∂P) ≤
        ∑ p : Fin N × Fin N × Fin N × Fin N,
          ((if p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2 then C₄ else 0) +
           (if p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 then C₄ else 0) +
           (if p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 then C₄ else 0)) := by
    refine Finset.sum_le_sum fun p _ => (hterm p).trans ?_
    dsimp only [isPair]
    split_ifs with h0 h1 h2 h3
    all_goals first | linarith | exact absurd h0 (by tauto)
  refine hsum_le.trans_eq ?_
  simp only [Finset.sum_add_distrib, Fintype.sum_prod_type]
  have h1 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      if i = j ∧ k = l then C₄ else 0) = (N : ℝ) ^ 2 * C₄ := by
    have hinner (i j : Fin N) :
        (∑ k : Fin N, ∑ l : Fin N, if i = j ∧ k = l then C₄ else 0) =
          if i = j then (N : ℝ) * C₄ else 0 := by
      by_cases hij : i = j
      · simp [hij, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]
      · simp [hij]
    simp_rw [hinner]
    simp [Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]
    ring
  have h2 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      if i = k ∧ j = l then C₄ else 0) = (N : ℝ) ^ 2 * C₄ := by
    have hinner (i j k : Fin N) :
        (∑ l : Fin N, if i = k ∧ j = l then C₄ else 0) =
          if i = k then C₄ else 0 := by
      by_cases hik : i = k
      · simp [hik, Finset.sum_ite_eq]
      · simp [hik]
    simp_rw [hinner]
    simp [Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]
    ring
  have h3 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      if i = l ∧ j = k then C₄ else 0) = (N : ℝ) ^ 2 * C₄ := by
    have hinner (i j k : Fin N) :
        (∑ l : Fin N, if i = l ∧ j = k then C₄ else 0) =
          if j = k then C₄ else 0 := by
      by_cases hjk : j = k
      · simp [hjk, Finset.sum_ite_eq]
      · simp [hjk]
    simp_rw [hinner]
    simp [Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [h1, h2, h3]; ring

/-! ### Sample First and Second Moments under Uniform Fourth Moments -/

/-- Sample mean $\overline{X}_c$ of scalar observations in class `c`. -/
def sampleMean (n : Fin 2 → ℕ) (X : ((c : Fin 2) × Fin (n c)) → ℝ) (c : Fin 2) : ℝ :=
  (1 / (n c : ℝ)) * ∑ i : Fin (n c), X ⟨c, i⟩

theorem sampleMean_def (n : Fin 2 → ℕ) (X : ((c : Fin 2) × Fin (n c)) → ℝ) (c : Fin 2) :
    sampleMean n X c = (1 / (n c : ℝ)) * ∑ i : Fin (n c), X ⟨c, i⟩ := rfl

/-- Sample second moment $\frac{1}{n_c} \sum_{i} X_{c,i}^2$ in class `c`. -/
def sampleMeanSq (n : Fin 2 → ℕ) (X : ((c : Fin 2) × Fin (n c)) → ℝ) (c : Fin 2) : ℝ :=
  (1 / (n c : ℝ)) * ∑ i : Fin (n c), X ⟨c, i⟩ ^ 2

theorem sampleMeanSq_def (n : Fin 2 → ℕ) (X : ((c : Fin 2) × Fin (n c)) → ℝ) (c : Fin 2) :
    sampleMeanSq n X c = (1 / (n c : ℝ)) * ∑ i : Fin (n c), X ⟨c, i⟩ ^ 2 := rfl

/-- For class `c` with `0 < n c`, Cauchy--Schwarz gives
`sampleMean n X c ^ 2 ≤ sampleMeanSq n X c`. -/
theorem sampleMean_sq_le_sampleMeanSq {n : Fin 2 → ℕ}
    (X : ((c : Fin 2) × Fin (n c)) → ℝ) (c : Fin 2) (hc : 0 < n c) :
    sampleMean n X c ^ 2 ≤ sampleMeanSq n X c := by
  have hnc_pos : (0 : ℝ) < (n c : ℝ) := Nat.cast_pos.mpr hc
  have hnc_ne : (n c : ℝ) ≠ 0 := hnc_pos.ne'
  have hnonneg : 0 ≤ ∑ i : Fin (n c), (X ⟨c, i⟩ - sampleMean n X c) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsum : (∑ i : Fin (n c), X ⟨c, i⟩) = (n c : ℝ) * sampleMean n X c := by
    rw [sampleMean, ← mul_assoc, mul_one_div_cancel hnc_ne, one_mul]
  have hterm (i : Fin (n c)) :
      (X ⟨c, i⟩ - sampleMean n X c) ^ 2 =
        X ⟨c, i⟩ ^ 2 - (2 * sampleMean n X c) * X ⟨c, i⟩ + sampleMean n X c ^ 2 := by
    ring
  have hexp :
      (∑ i : Fin (n c), (X ⟨c, i⟩ - sampleMean n X c) ^ 2) =
        (∑ i : Fin (n c), X ⟨c, i⟩ ^ 2) - (n c : ℝ) * sampleMean n X c ^ 2 := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum]
    ring
  rw [hexp] at hnonneg
  rw [sampleMeanSq, div_mul_eq_mul_div, one_mul, le_div_iff₀ hnc_pos]
  linarith

/-- Under `IsSignSeparated1D` or general nonnegative entries on a `Finset`,
$\sum_{i \in s} f(i)^2 \le (\sum_{i \in s} f(i))^2$. -/
private theorem sum_sq_le_sq_sum_of_nonneg_priv {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    nlinarith [mul_nonneg ha0 hs0]

/-- When all samples in class `c` share a common sign (`IsSignSeparated1D`),
`sampleMeanSq n X c ≤ (n c : ℝ) * sampleMean n X c ^ 2`. -/
theorem sampleMeanSq_le_card_mul_sampleMean_sq_of_signSeparated_aux {n : Fin 2 → ℕ}
    {X : ((c : Fin 2) × Fin (n c)) → ℝ}
    (h0 : ∀ i : Fin (n 0), X ⟨0, i⟩ ≤ 0) (h1 : ∀ j : Fin (n 1), 0 ≤ X ⟨1, j⟩)
    (c : Fin 2) (hc : 0 < n c) :
    sampleMeanSq n X c ≤ (n c : ℝ) * sampleMean n X c ^ 2 := by
  have hnc_ne : (n c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hsum_sq : (∑ i : Fin (n c), X ⟨c, i⟩ ^ 2) ≤ (∑ i : Fin (n c), X ⟨c, i⟩) ^ 2 := by
    fin_cases c
    · change (∑ i : Fin (n 0), X ⟨0, i⟩ ^ 2) ≤ (∑ i : Fin (n 0), X ⟨0, i⟩) ^ 2
      have h := sum_sq_le_sq_sum_of_nonneg_priv Finset.univ
        (f := fun i : Fin (n 0) => -X ⟨0, i⟩) fun i _ => neg_nonneg.mpr (h0 i)
      simpa only [neg_sq, Finset.sum_neg_distrib] using h
    · change (∑ i : Fin (n 1), X ⟨1, i⟩ ^ 2) ≤ (∑ i : Fin (n 1), X ⟨1, i⟩) ^ 2
      exact sum_sq_le_sq_sum_of_nonneg_priv Finset.univ
        (f := fun i : Fin (n 1) => X ⟨1, i⟩) fun i _ => h1 i
  refine (mul_le_mul_of_nonneg_left hsum_sq (by positivity : 0 ≤ 1 / (n c : ℝ))).trans_eq ?_
  rw [sampleMean_def]; field_simp [hnc_ne]

/-- Fourth-moment deviation bound for the classwise sample mean of independent observations
with uniformly bounded fourth moments $\mathbb{E}[X_{c,i}^4] \le M_4$:
$\mathbb{E}[(\overline{X}_c - \mu_c)^4] \le 48 (M_4 + \mu_c^4) / n_c^2$. -/
theorem sampleMean_sub_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : Fin 2 → ℕ}
    {X : ((c : Fin 2) × Fin (n c)) → Ω → ℝ} {M₄ : ℝ} {μ : Fin 2 → ℝ}
    (hindep : iIndepFun (fun p ω => X p ω) P)
    (hmem4 : ∀ p, MemLp (X p) 4 P)
    (hmom4 : ∀ p, (∫ ω, X p ω ^ 4 ∂P) ≤ M₄)
    (hmean : ∀ (c : Fin 2) (i : Fin (n c)), (∫ ω, X ⟨c, i⟩ ω ∂P) = μ c)
    (c : Fin 2) (hc_pos : 0 < n c) :
    (∫ ω, (sampleMean n (fun p => X p ω) c - μ c) ^ 4 ∂P) ≤
      48 * (M₄ + μ c ^ 4) / (n c : ℝ) ^ 2 := by
  have hnc_ne : (n c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hM4_nn : 0 ≤ M₄ :=
    (integral_nonneg fun ω => by positivity : 0 ≤ ∫ ω, X ⟨c, ⟨0, hc_pos⟩⟩ ω ^ 4 ∂P).trans
      (hmom4 ⟨c, ⟨0, hc_pos⟩⟩)
  have hindep_c : iIndepFun (fun (i : Fin (n c)) ω => X ⟨c, i⟩ ω) P :=
    hindep.precomp (g := fun i : Fin (n c) => (⟨c, i⟩ : (c' : Fin 2) × Fin (n c')))
      fun i j hij => eq_of_heq (Sigma.mk.inj_iff.mp hij).2
  let Z : Fin (n c) → Ω → ℝ := fun i ω => X ⟨c, i⟩ ω - μ c
  have hZ_indep : iIndepFun (fun i ω => Z i ω) P :=
    hindep_c.comp (fun _ x => x - μ c) fun _ => measurable_id.sub measurable_const
  have hZ_mem4 (i : Fin (n c)) : MemLp (Z i) 4 P := (hmem4 ⟨c, i⟩).sub (memLp_const _)
  have hZ_mean (i : Fin (n c)) : (∫ ω, Z i ω ∂P) = 0 := by
    rw [integral_sub ((memLp_two_of_memLp_four (hmem4 ⟨c, i⟩)).integrable one_le_two)
      (integrable_const _), hmean c i, integral_const, probReal_univ, one_smul, sub_self]
  have hZ_mom4 (i : Fin (n c)) : (∫ ω, Z i ω ^ 4 ∂P) ≤ 16 * (M₄ + μ c ^ 4) := by
    have hpt (ω : Ω) : (X ⟨c, i⟩ ω - μ c) ^ 4 ≤ 8 * X ⟨c, i⟩ ω ^ 4 + 8 * μ c ^ 4 := by
      nlinarith [sq_nonneg ((X ⟨c, i⟩ ω + μ c) ^ 2),
        sq_nonneg (X ⟨c, i⟩ ω ^ 2 - μ c ^ 2), sq_nonneg (X ⟨c, i⟩ ω * μ c)]
    have hle : (∫ ω, Z i ω ^ 4 ∂P) ≤ ∫ ω, (8 * X ⟨c, i⟩ ω ^ 4 + 8 * μ c ^ 4) ∂P :=
      integral_mono_ae (integrable_pow_four_of_memLp_four (hZ_mem4 i))
        (((integrable_pow_four_of_memLp_four (hmem4 ⟨c, i⟩)).const_mul 8).add
          (integrable_const _)) (ae_of_all _ hpt)
    rw [integral_add ((integrable_pow_four_of_memLp_four (hmem4 ⟨c, i⟩)).const_mul 8)
      (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul] at hle
    have hmi := hmom4 ⟨c, i⟩
    have hmu4 : 0 ≤ μ c ^ 4 := by positivity
    linarith
  have hZ_sum4 := integral_sum_pow_four_le_of_iIndepFun hZ_indep hZ_mem4 hZ_mean
    (by positivity : 0 ≤ 16 * (M₄ + μ c ^ 4)) hZ_mom4
  have hM1_sub_eq (ω : Ω) :
      sampleMean n (fun p => X p ω) c - μ c = (1 / (n c : ℝ)) * ∑ i : Fin (n c), Z i ω := by
    simp only [sampleMean, Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnc_ne]
  have heq : (fun ω => (sampleMean n (fun p => X p ω) c - μ c) ^ 4) =
      fun ω => (1 / (n c : ℝ)) ^ 4 * (∑ i : Fin (n c), Z i ω) ^ 4 := by
    funext ω; rw [hM1_sub_eq, mul_pow]
  rw [heq, integral_const_mul]
  calc (1 / (n c : ℝ)) ^ 4 * (∫ ω, (∑ i : Fin (n c), Z i ω) ^ 4 ∂P)
      ≤ (1 / (n c : ℝ)) ^ 4 * (3 * (n c : ℝ) ^ 2 * (16 * (M₄ + μ c ^ 4))) :=
        mul_le_mul_of_nonneg_left hZ_sum4 (by positivity)
    _ = 48 * (M₄ + μ c ^ 4) / (n c : ℝ) ^ 2 := by field_simp [hnc_ne]; ring

/-- $L^2$/$L^4$ integrability and $O(1/n_c)$ variance decay rates for classwise sample first and
second moments of independent two-class scalar observations with uniformly bounded fourth moments
$\mathbb{E}[X_{c,i}^4] \le M_4$. -/
theorem sampleMean_props_fourth_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : Fin 2 → ℕ}
    {X : ((c : Fin 2) × Fin (n c)) → Ω → ℝ} {M₄ : ℝ} {μ σ : Fin 2 → ℝ}
    (hindep : iIndepFun (fun p ω => X p ω) P)
    (hmem4 : ∀ p, MemLp (X p) 4 P)
    (hmom4 : ∀ p, (∫ ω, X p ω ^ 4 ∂P) ≤ M₄)
    (hmean : ∀ (c : Fin 2) (i : Fin (n c)), (∫ ω, X ⟨c, i⟩ ω ∂P) = μ c)
    (hvar : ∀ (c : Fin 2) (i : Fin (n c)), variance (fun ω => X ⟨c, i⟩ ω) P = σ c ^ 2)
    (c : Fin 2) (hc_pos : 0 < n c) :
    MemLp (fun ω => sampleMean n (fun p => X p ω) c) 4 P ∧
      MemLp (fun ω => sampleMean n (fun p => X p ω) c ^ 2) 2 P ∧
      MemLp (fun ω => sampleMeanSq n (fun p => X p ω) c) 2 P ∧
      variance (fun ω => sampleMean n (fun p => X p ω) c) P ≤ σ c ^ 2 / (n c : ℝ) ∧
      variance (fun ω => sampleMean n (fun p => X p ω) c ^ 2) P ≤
        (96 * (M₄ + μ c ^ 4) + 8 * μ c ^ 2 * σ c ^ 2) / (n c : ℝ) ∧
      variance (fun ω => sampleMeanSq n (fun p => X p ω) c) P ≤ M₄ / (n c : ℝ) := by
  set M1 := fun ω => sampleMean n (fun p => X p ω) c
  set M2 := fun ω => sampleMeanSq n (fun p => X p ω) c
  have hnc_pos : (0 : ℝ) < (n c : ℝ) := Nat.cast_pos.mpr hc_pos
  have hnc_ge1 : (1 : ℝ) ≤ (n c : ℝ) := by exact_mod_cast hc_pos
  have hnc_ne : (n c : ℝ) ≠ 0 := hnc_pos.ne'
  have hM4_nn : 0 ≤ M₄ := by
    let i0 : Fin (n c) := ⟨0, hc_pos⟩
    exact (integral_nonneg fun ω => by positivity : 0 ≤ ∫ ω, X ⟨c, i0⟩ ω ^ 4 ∂P).trans
      (hmom4 ⟨c, i0⟩)
  have hmem_M1_4 : MemLp M1 4 P := by
    have hsum : MemLp (fun ω => ∑ i : Fin (n c), X ⟨c, i⟩ ω) 4 P := by
      simpa only [Finset.sum_apply] using
        memLp_finset_sum_priv Finset.univ fun i _ => hmem4 ⟨c, i⟩
    simpa only [M1, sampleMean] using hsum.const_mul (1 / (n c : ℝ))
  have hmem_M1_2 : MemLp M1 2 P := memLp_two_of_memLp_four hmem_M1_4
  have hmem_M1_sq : MemLp (fun ω => M1 ω ^ 2) 2 P := memLp_sq_two_of_memLp_four hmem_M1_4
  have hmem_X2 (i : Fin (n c)) : MemLp (fun ω => X ⟨c, i⟩ ω ^ 2) 2 P :=
    memLp_sq_two_of_memLp_four (hmem4 ⟨c, i⟩)
  have hmem_M2 : MemLp M2 2 P := by
    have hsum : MemLp (fun ω => ∑ i : Fin (n c), X ⟨c, i⟩ ω ^ 2) 2 P := by
      simpa only [Finset.sum_apply] using
        memLp_finset_sum_priv Finset.univ fun i _ => hmem_X2 i
    simpa only [M2, sampleMeanSq] using hsum.const_mul (1 / (n c : ℝ))
  have hindep_c : iIndepFun (fun (i : Fin (n c)) ω => X ⟨c, i⟩ ω) P :=
    hindep.precomp (g := fun i : Fin (n c) => (⟨c, i⟩ : (c' : Fin 2) × Fin (n c')))
      fun i j hij => eq_of_heq (Sigma.mk.inj_iff.mp hij).2
  have hpair1 : Set.Pairwise ↑(Finset.univ : Finset (Fin (n c)))
      fun i j => (fun ω => X ⟨c, i⟩ ω) ⟂ᵢ[P] (fun ω => X ⟨c, j⟩ ω) :=
    fun i _ j _ hij => hindep_c.indepFun hij
  have hvar1 : variance M1 P ≤ σ c ^ 2 / (n c : ℝ) :=
    variance_avg_le hc_pos (fun i => memLp_two_of_memLp_four (hmem4 ⟨c, i⟩)) hpair1
      fun i => (hvar c i).le
  have hpair2 : Set.Pairwise ↑(Finset.univ : Finset (Fin (n c)))
      fun i j => (fun ω => X ⟨c, i⟩ ω ^ 2) ⟂ᵢ[P] (fun ω => X ⟨c, j⟩ ω ^ 2) :=
    fun i _ j _ hij => (hindep_c.indepFun hij).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hvar2 : variance M2 P ≤ M₄ / (n c : ℝ) := by
    refine variance_avg_le hc_pos hmem_X2 hpair2 fun i => ?_
    calc variance (fun ω => X ⟨c, i⟩ ω ^ 2) P
        ≤ ∫ ω, (X ⟨c, i⟩ ω ^ 2) ^ 2 ∂P :=
          variance_le_expectation_sq (hmem_X2 i).aestronglyMeasurable
      _ = ∫ ω, X ⟨c, i⟩ ω ^ 4 ∂P := by congr 1; funext ω; ring
      _ ≤ M₄ := hmom4 ⟨c, i⟩
  have hvar1_sq : variance (fun ω => M1 ω ^ 2) P ≤
      (96 * (M₄ + μ c ^ 4) + 8 * μ c ^ 2 * σ c ^ 2) / (n c : ℝ) := by
    have hM1_pow4 : (∫ ω, (M1 ω - μ c) ^ 4 ∂P) ≤ 48 * (M₄ + μ c ^ 4) / (n c : ℝ) ^ 2 :=
      sampleMean_sub_pow_four_le hindep hmem4 hmom4 hmean c hc_pos
    have hM1_mean : (∫ ω, M1 ω ∂P) = μ c := by
      simp only [M1, sampleMean, integral_const_mul]
      rw [integral_finset_sum_priv Finset.univ fun i _ =>
        (memLp_two_of_memLp_four (hmem4 ⟨c, i⟩)).integrable one_le_two]
      simp_rw [hmean c]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnc_ne]
    have hM1_sq_int : (∫ ω, (M1 ω - μ c) ^ 2 ∂P) = variance M1 P := by
      rw [variance_eq_integral hmem_M1_2.aemeasurable, hM1_mean]
    have hpt2 (ω : Ω) :
        (M1 ω ^ 2 - μ c ^ 2) ^ 2 ≤ 2 * (M1 ω - μ c) ^ 4 + 8 * μ c ^ 2 * (M1 ω - μ c) ^ 2 := by
      have hid : M1 ω ^ 2 - μ c ^ 2 = (M1 ω - μ c) ^ 2 + 2 * μ c * (M1 ω - μ c) := by ring
      rw [hid]
      nlinarith [sq_nonneg ((M1 ω - μ c) ^ 2 - 2 * μ c * (M1 ω - μ c))]
    have h4_int : Integrable (fun ω => (M1 ω - μ c) ^ 4) P :=
      integrable_pow_four_of_memLp_four (hmem_M1_4.sub (memLp_const _))
    have h2_int : Integrable (fun ω => (M1 ω - μ c) ^ 2) P :=
      (hmem_M1_2.sub (memLp_const _)).integrable_sq
    calc variance (fun ω => M1 ω ^ 2) P
        ≤ ∫ ω, (M1 ω ^ 2 - μ c ^ 2) ^ 2 ∂P := variance_le_integral_sub_sq hmem_M1_sq (μ c ^ 2)
      _ ≤ ∫ ω, (2 * (M1 ω - μ c) ^ 4 + 8 * μ c ^ 2 * (M1 ω - μ c) ^ 2) ∂P :=
          integral_mono_ae ((hmem_M1_sq.sub (memLp_const _)).integrable_sq)
            ((h4_int.const_mul 2).add (h2_int.const_mul _)) (ae_of_all _ hpt2)
      _ = 2 * (∫ ω, (M1 ω - μ c) ^ 4 ∂P) + 8 * μ c ^ 2 * variance M1 P := by
          rw [integral_add (h4_int.const_mul 2) (h2_int.const_mul _),
            integral_const_mul, integral_const_mul, hM1_sq_int]
      _ ≤ 2 * (48 * (M₄ + μ c ^ 4) / (n c : ℝ) ^ 2) + 8 * μ c ^ 2 * (σ c ^ 2 / (n c : ℝ)) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hM1_pow4 zero_le_two)
            (mul_le_mul_of_nonneg_left hvar1 (by positivity))
      _ ≤ 2 * (48 * (M₄ + μ c ^ 4) / (n c : ℝ)) + 8 * μ c ^ 2 * (σ c ^ 2 / (n c : ℝ)) := by
          have hdiv : 48 * (M₄ + μ c ^ 4) / (n c : ℝ) ^ 2 ≤ 48 * (M₄ + μ c ^ 4) / (n c : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hnc_pos (by nlinarith)
          linarith
      _ = (96 * (M₄ + μ c ^ 4) + 8 * μ c ^ 2 * σ c ^ 2) / (n c : ℝ) := by ring
  exact ⟨hmem_M1_4, hmem_M1_sq, hmem_M2, hvar1, hvar1_sq, hvar2⟩

/-! ### Unbounded $L^2$/Tail Ratio Convergence and Fourth-Moment Tail Decay -/

/-- Variance of a linear combination of two `MemLp · 2` traces `a * U + b * V`. -/
theorem variance_linear_comb_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) (a b : ℝ) :
    variance (fun ω => a * U ω + b * V ω) P ≤
      2 * a ^ 2 * variance U P + 2 * b ^ 2 * variance V P := by
  have h := variance_add_le_two_mul_priv (hU.const_mul a) (hV.const_mul b)
  rw [variance_const_mul, variance_const_mul] at h
  linarith

/-- Variance of a difference `U - V` of `MemLp · 2` random variables. -/
theorem variance_diff_le_two_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    variance (fun ω => U ω - V ω) P ≤ 2 * variance U P + 2 * variance V P :=
  variance_sub_le_two_mul_priv hU hV

/-- Ratio-expectation convergence $\int W_m / B_m \, dP_m \to \mu_W / \mu_B$ under $L^2$
integrability, decaying variances (`variance → 0`), a linear-in-$m$ a.s. bound on the ratio
`|W m / B m| ≤ C_lin * m`, and `m * P(B_m < μ_B / 4) → 0` (without requiring $W_m$ or $B_m$
to be bounded). -/
theorem tendsto_integral_ratio_of_linear_bound_and_tail
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : (m : ℕ) → Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    (W B : (m : ℕ) → Ω m → ℝ)
    (hW_mem : ∀ᶠ m in atTop, MemLp (W m) 2 (P m))
    (hB_mem : ∀ᶠ m in atTop, MemLp (B m) 2 (P m))
    (hB_meas : ∀ m, AEStronglyMeasurable (B m) (P m))
    {C_lin : ℝ}
    (hratio_bd : ∀ᶠ m in atTop, ∀ᵐ ω ∂(P m), |W m ω / B m ω| ≤ C_lin * (m : ℝ))
    {μ_W μ_B : ℝ} (hμB_pos : 0 < μ_B)
    (hEW : Tendsto (fun m => ∫ ω, W m ω ∂(P m)) atTop (𝓝 μ_W))
    (hEB : Tendsto (fun m => ∫ ω, B m ω ∂(P m)) atTop (𝓝 μ_B))
    (hVW : Tendsto (fun m => variance (W m) (P m)) atTop (𝓝 0))
    (hVB : Tendsto (fun m => variance (B m) (P m)) atTop (𝓝 0))
    (htail : Tendsto (fun m : ℕ =>
      (m : ℝ) * (P m).real {ω | (hB_meas m).mk (B m) ω < μ_B / 4}) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ ω, W m ω / B m ω ∂(P m)) atTop (𝓝 (μ_W / μ_B)) := by
  let c : ℝ := μ_B / 4
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let S : (m : ℕ) → Set (Ω m) := fun m => {ω | (hB_meas m).mk (B m) ω < c}
  have hS_meas (m : ℕ) : MeasurableSet (S m) :=
    measurableSet_lt (hB_meas m).measurable_mk measurable_const
  have hP_S_zero : Tendsto (fun m : ℕ => (P m).real (S m)) atTop (𝓝 0) := by
    have hinv := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul htail
    rw [zero_mul] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_def, S, c]
    rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
  let errBound : ℕ → ℝ := fun m =>
    (4 / μ_B) * (Real.sqrt (variance (W m) (P m)) + |(∫ ω, W m ω ∂(P m)) - μ_W|) +
      (4 * |μ_W| / μ_B ^ 2) *
        (Real.sqrt (variance (B m) (P m)) + |(∫ ω, B m ω ∂(P m)) - μ_B|) +
      (C_lin * ((m : ℝ) * (P m).real (S m)) + |μ_W / μ_B| * (P m).real (S m))
  have herr_tend : Tendsto errBound atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => Real.sqrt (variance (W m) (P m))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hVW
    have h2 : Tendsto (fun m => |(∫ ω, W m ω ∂(P m)) - μ_W|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hEW.sub (tendsto_const_nhds (x := μ_W))).abs
    have h3 : Tendsto (fun m => Real.sqrt (variance (B m) (P m))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hVB
    have h4 : Tendsto (fun m => |(∫ ω, B m ω ∂(P m)) - μ_B|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hEB.sub (tendsto_const_nhds (x := μ_B))).abs
    have ht1 := (h1.add h2).const_mul (4 / μ_B)
    have ht2 := (h3.add h4).const_mul (4 * |μ_W| / μ_B ^ 2)
    have ht3 := (htail.const_mul C_lin).add (hP_S_zero.const_mul |μ_W / μ_B|)
    simpa only [errBound, add_zero, mul_zero] using (ht1.add ht2).add ht3
  have hev_bound : ∀ᶠ m in atTop,
      |(∫ ω, W m ω / B m ω ∂(P m)) - μ_W / μ_B| ≤ errBound m := by
    filter_upwards [hW_mem, hB_mem, hratio_bd] with m hm_W hm_B hm_rat
    set μW_m := ∫ ω, W m ω ∂(P m)
    set μB_m := ∫ ω, B m ω ∂(P m)
    have hWB_int : Integrable (fun ω => W m ω / B m ω) (P m) :=
      (integrable_const (C_lin * (m : ℝ))).mono'
        (hm_W.aestronglyMeasurable.div₀ (hB_meas m))
        (hm_rat.mono fun _ hω => by rw [Real.norm_eq_abs]; exact hω)
    have hW_sub_int : Integrable (fun ω => |W m ω - μ_W|) (P m) :=
      ((hm_W.integrable one_le_two).sub (integrable_const _)).abs
    have hB_sub_int : Integrable (fun ω => |B m ω - μ_B|) (P m) :=
      ((hm_B.integrable one_le_two).sub (integrable_const _)).abs
    have hW_sub_le : (∫ ω, |W m ω - μ_W| ∂(P m)) ≤
        Real.sqrt (variance (W m) (P m)) + |μW_m - μ_W| := by
      have htri (ω : Ω m) : |W m ω - μ_W| ≤ |W m ω - μW_m| + |μW_m - μ_W| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (W m ω - μW_m) (μW_m - μ_W)
      have hWc_int : Integrable (fun ω => |W m ω - μW_m|) (P m) :=
        ((hm_W.integrable one_le_two).sub (integrable_const _)).abs
      calc (∫ ω, |W m ω - μ_W| ∂(P m))
          ≤ ∫ ω, (|W m ω - μW_m| + |μW_m - μ_W|) ∂(P m) :=
            integral_mono_ae hW_sub_int (hWc_int.add (integrable_const _)) (ae_of_all _ htri)
        _ = (∫ ω, |W m ω - μW_m| ∂(P m)) + |μW_m - μ_W| := by
            rw [integral_add hWc_int (integrable_const _), integral_const, probReal_univ, one_smul]
        _ ≤ Real.sqrt (∫ ω, (W m ω - μW_m) ^ 2 ∂(P m)) + |μW_m - μ_W| :=
            add_le_add_left (integral_abs_le_sqrt_integral_sq (hm_W.sub (memLp_const _))) _
        _ = Real.sqrt (variance (W m) (P m)) + |μW_m - μ_W| := by
            rw [← variance_eq_integral hm_W.aemeasurable]
    have hB_sub_le : (∫ ω, |B m ω - μ_B| ∂(P m)) ≤
        Real.sqrt (variance (B m) (P m)) + |μB_m - μ_B| := by
      have htri (ω : Ω m) : |B m ω - μ_B| ≤ |B m ω - μB_m| + |μB_m - μ_B| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (B m ω - μB_m) (μB_m - μ_B)
      have hBc_int : Integrable (fun ω => |B m ω - μB_m|) (P m) :=
        ((hm_B.integrable one_le_two).sub (integrable_const _)).abs
      calc (∫ ω, |B m ω - μ_B| ∂(P m))
          ≤ ∫ ω, (|B m ω - μB_m| + |μB_m - μ_B|) ∂(P m) :=
            integral_mono_ae hB_sub_int (hBc_int.add (integrable_const _)) (ae_of_all _ htri)
        _ = (∫ ω, |B m ω - μB_m| ∂(P m)) + |μB_m - μ_B| := by
            rw [integral_add hBc_int (integrable_const _), integral_const, probReal_univ, one_smul]
        _ ≤ Real.sqrt (∫ ω, (B m ω - μB_m) ^ 2 ∂(P m)) + |μB_m - μ_B| :=
            add_le_add_left (integral_abs_le_sqrt_integral_sq (hm_B.sub (memLp_const _))) _
        _ = Real.sqrt (variance (B m) (P m)) + |μB_m - μ_B| := by
            rw [← variance_eq_integral hm_B.aemeasurable]
    have hconst_eq : (∫ _ω, μ_W / μ_B ∂(P m)) = μ_W / μ_B := by
      rw [integral_const, probReal_univ, one_smul]
    have hdom_int : Integrable (fun ω =>
        (4 / μ_B) * |W m ω - μ_W| + (4 * |μ_W| / μ_B ^ 2) * |B m ω - μ_B| +
          (S m).indicator (fun _ => C_lin * (m : ℝ) + |μ_W / μ_B|) ω) (P m) :=
      ((hW_sub_int.const_mul _).add (hB_sub_int.const_mul _)).add
        ((integrable_const _).indicator (hS_meas m))
    calc |(∫ ω, W m ω / B m ω ∂(P m)) - μ_W / μ_B|
        = |∫ ω, (W m ω / B m ω - μ_W / μ_B) ∂(P m)| := by
          rw [integral_sub hWB_int (integrable_const (μ_W / μ_B)), hconst_eq]
      _ ≤ ∫ ω, |W m ω / B m ω - μ_W / μ_B| ∂(P m) := abs_integral_le_integral_abs
      _ ≤ ∫ ω, ((4 / μ_B) * |W m ω - μ_W| + (4 * |μ_W| / μ_B ^ 2) * |B m ω - μ_B| +
            (S m).indicator (fun _ => C_lin * (m : ℝ) + |μ_W / μ_B|) ω) ∂(P m) := by
          refine integral_mono_ae (hWB_int.sub (integrable_const _)).abs hdom_int ?_
          filter_upwards [(hB_meas m).ae_eq_mk, hm_rat] with ω hmk hωR
          by_cases hmem : ω ∈ S m
          · rw [Set.indicator_of_mem hmem]
            have h1 : |W m ω / B m ω - μ_W / μ_B| ≤ C_lin * (m : ℝ) + |μ_W / μ_B| :=
              (abs_sub _ _).trans (add_le_add_left hωR _)
            have hnn : 0 ≤ (4 / μ_B) * |W m ω - μ_W| + (4 * |μ_W| / μ_B ^ 2) * |B m ω - μ_B| := by
              positivity
            linarith
          · rw [Set.indicator_of_notMem hmem, add_zero]
            have hB_ge : c ≤ B m ω := by
              dsimp only [S] at hmem; simp only [Set.mem_ofPred_eq, not_lt] at hmem; linarith
            have hB_pos : 0 < B m ω := lt_of_lt_of_le hc_pos hB_ge
            have hident : W m ω / B m ω - μ_W / μ_B =
                (W m ω - μ_W) / B m ω - (μ_W / (B m ω * μ_B)) * (B m ω - μ_B) := by
              field_simp [hB_pos.ne', hμB_pos.ne']; ring
            rw [hident]
            have h1 : |(W m ω - μ_W) / B m ω| ≤ (4 / μ_B) * |W m ω - μ_W| := by
              rw [abs_div, abs_of_pos hB_pos, div_eq_inv_mul]
              have hinv : (B m ω)⁻¹ ≤ 4 / μ_B := by
                rw [inv_le_comm₀ hB_pos (by positivity)]
                simpa [c, div_eq_mul_inv] using hB_ge
              exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
            have h2 : |(μ_W / (B m ω * μ_B)) * (B m ω - μ_B)| ≤
                (4 * |μ_W| / μ_B ^ 2) * |B m ω - μ_B| := by
              rw [abs_mul, abs_div, abs_of_pos (mul_pos hB_pos hμB_pos)]
              have hinv : |μ_W| / (B m ω * μ_B) ≤ 4 * |μ_W| / μ_B ^ 2 := by
                rw [div_le_div_iff₀ (mul_pos hB_pos hμB_pos) (sq_pos_of_pos hμB_pos)]
                dsimp only [c] at hB_ge
                have h4B : μ_B ≤ 4 * B m ω := by linarith
                have h4Bm : μ_B ^ 2 ≤ 4 * (B m ω * μ_B) := by nlinarith
                have habs_nn : 0 ≤ |μ_W| := abs_nonneg _
                nlinarith
              exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
            exact (abs_sub _ _).trans (add_le_add h1 h2)
      _ = (4 / μ_B) * (∫ ω, |W m ω - μ_W| ∂(P m)) +
            (4 * |μ_W| / μ_B ^ 2) * (∫ ω, |B m ω - μ_B| ∂(P m)) +
            (C_lin * ((m : ℝ) * (P m).real (S m)) + |μ_W / μ_B| * (P m).real (S m)) := by
          have h1_int : Integrable (fun ω => (4 / μ_B) * |W m ω - μ_W|) (P m) :=
            hW_sub_int.const_mul _
          have h2_int : Integrable (fun ω => (4 * |μ_W| / μ_B ^ 2) * |B m ω - μ_B|) (P m) :=
            hB_sub_int.const_mul _
          have h12_int : Integrable (fun ω =>
              (4 / μ_B) * |W m ω - μ_W| + (4 * |μ_W| / μ_B ^ 2) * |B m ω - μ_B|) (P m) :=
            h1_int.add h2_int
          have hind_int : Integrable
              (fun ω => (S m).indicator (fun _ => C_lin * (m : ℝ) + |μ_W / μ_B|) ω) (P m) :=
            (integrable_const _).indicator (hS_meas m)
          rw [integral_add h12_int hind_int, integral_add h1_int h2_int,
            integral_const_mul, integral_const_mul,
            integral_indicator_const _ (hS_meas m), smul_eq_mul]
          ring
      _ ≤ errBound m := by
          dsimp only [errBound]
          have ha := mul_le_mul_of_nonneg_left hW_sub_le (by positivity : 0 ≤ 4 / μ_B)
          have hb := mul_le_mul_of_nonneg_left hB_sub_le (by positivity : 0 ≤ 4 * |μ_W| / μ_B ^ 2)
          linarith
  have hdiff_tend : Tendsto (fun m => (∫ ω, W m ω / B m ω ∂(P m)) - μ_W / μ_B) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs] using
        squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hev_bound herr_tend)
  simpa using hdiff_tend.add (tendsto_const_nhds (x := μ_W / μ_B))

/-- Fourth-moment Markov tail decay for the sample mean of `k * m` independent observations with
uniformly bounded fourth moments $\mathbb{E}[Y_{m,i}^4] \le M_4$:
`m * P(ε ≤ |avg - μ₀|) = O(m⁻¹) → 0`. -/
theorem tendsto_mul_measureReal_avg_sub_ge_zero_of_fourth_moment
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : (m : ℕ) → Measure (Ω m)) [∀ m, IsProbabilityMeasure (P m)]
    {k : ℕ} (hk : 0 < k)
    (Y : (m : ℕ) → Fin (k * m) → Ω m → ℝ)
    {μ₀ M₄ ε : ℝ} (hε : 0 < ε)
    (hindep : ∀ m, iIndepFun (fun i ω => Y m i ω) (P m))
    (hmem4 : ∀ m i, MemLp (Y m i) 4 (P m))
    (hmom4 : ∀ m i, (∫ ω, Y m i ω ^ 4 ∂(P m)) ≤ M₄)
    (hmean : ∀ m i, (∫ ω, Y m i ω ∂(P m)) = μ₀) :
    Tendsto (fun m : ℕ =>
      (m : ℝ) *
        (P m).real {ω | ε ≤ |(1 / ((k * m : ℕ) : ℝ)) * ∑ i : Fin (k * m), Y m i ω - μ₀|})
      atTop (𝓝 0) := by
  have hM4_nn : 0 ≤ M₄ := by
    let i0 : Fin (k * 1) := ⟨0, Nat.mul_pos hk zero_lt_one⟩
    exact (integral_nonneg fun ω => by positivity : 0 ≤ ∫ ω, Y 1 i0 ω ^ 4 ∂(P 1)).trans
      (hmom4 1 i0)
  let C₄ : ℝ := 16 * (M₄ + μ₀ ^ 4)
  have hC₄_nn : 0 ≤ C₄ := by dsimp only [C₄]; positivity
  let K_bd : ℝ := 3 * C₄ / ((k : ℝ) ^ 2 * ε ^ 4)
  have hinv_tend : Tendsto (fun m : ℕ => K_bd * ((m : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul K_bd
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hinv_tend
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : 0 < m := hm
  have hN_pos : 0 < k * m := Nat.mul_pos hk hm_pos
  have hN_cast : (0 : ℝ) < ((k * m : ℕ) : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_ne : ((k * m : ℕ) : ℝ) ≠ 0 := hN_cast.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let Z : Fin (k * m) → Ω m → ℝ := fun i ω => Y m i ω - μ₀
  have hZ_indep : iIndepFun (fun i ω => Z i ω) (P m) :=
    (hindep m).comp (fun _ x => x - μ₀) fun _ => measurable_id.sub measurable_const
  have hZ_mem4 (i : Fin (k * m)) : MemLp (Z i) 4 (P m) := (hmem4 m i).sub (memLp_const _)
  have hZ_mean (i : Fin (k * m)) : (∫ ω, Z i ω ∂(P m)) = 0 := by
    rw [integral_sub ((memLp_two_of_memLp_four (hmem4 m i)).integrable one_le_two)
      (integrable_const _), hmean m i, integral_const, probReal_univ, one_smul, sub_self]
  have hZ_mom4 (i : Fin (k * m)) : (∫ ω, Z i ω ^ 4 ∂(P m)) ≤ C₄ := by
    have hpt (ω : Ω m) : (Y m i ω - μ₀) ^ 4 ≤ 8 * Y m i ω ^ 4 + 8 * μ₀ ^ 4 := by
      nlinarith [sq_nonneg ((Y m i ω + μ₀) ^ 2),
        sq_nonneg (Y m i ω ^ 2 - μ₀ ^ 2), sq_nonneg (Y m i ω * μ₀)]
    have h8_int : Integrable (fun ω => 8 * Y m i ω ^ 4) (P m) :=
      (integrable_pow_four_of_memLp_four (hmem4 m i)).const_mul 8
    have hle : (∫ ω, Z i ω ^ 4 ∂(P m)) ≤ ∫ ω, (8 * Y m i ω ^ 4 + 8 * μ₀ ^ 4) ∂(P m) :=
      integral_mono_ae (integrable_pow_four_of_memLp_four (hZ_mem4 i))
        (h8_int.add (integrable_const _)) (ae_of_all _ hpt)
    rw [integral_add h8_int (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hle
    have hmi := hmom4 m i
    have hmu4 : 0 ≤ μ₀ ^ 4 := by positivity
    dsimp only [C₄]; linarith
  have hZ_sum4 := integral_sum_pow_four_le_of_iIndepFun hZ_indep hZ_mem4 hZ_mean hC₄_nn hZ_mom4
  let D : Ω m → ℝ := fun ω => (1 / ((k * m : ℕ) : ℝ)) * ∑ i : Fin (k * m), Y m i ω - μ₀
  have hD_eq (ω : Ω m) : D ω = (1 / ((k * m : ℕ) : ℝ)) * ∑ i : Fin (k * m), Z i ω := by
    simp only [D, Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]
  have hD_mem4 : MemLp D 4 (P m) := by
    have hsum : MemLp (fun ω => ∑ i : Fin (k * m), Z i ω) 4 (P m) := by
      simpa only [Finset.sum_apply] using
        memLp_finset_sum_priv Finset.univ fun i _ => hZ_mem4 i
    simpa only [funext hD_eq] using hsum.const_mul (1 / ((k * m : ℕ) : ℝ))
  have hD_pow4_int : Integrable (fun ω => D ω ^ 4) (P m) :=
    integrable_pow_four_of_memLp_four hD_mem4
  have hD_pow4_le : (∫ ω, D ω ^ 4 ∂(P m)) ≤ 3 * C₄ / ((k * m : ℕ) : ℝ) ^ 2 := by
    have heq : (fun ω => D ω ^ 4) =
        fun ω => (1 / ((k * m : ℕ) : ℝ)) ^ 4 * (∑ i : Fin (k * m), Z i ω) ^ 4 := by
      funext ω; rw [hD_eq, mul_pow]
    rw [heq, integral_const_mul]
    calc (1 / ((k * m : ℕ) : ℝ)) ^ 4 * (∫ ω, (∑ i : Fin (k * m), Z i ω) ^ 4 ∂(P m))
        ≤ (1 / ((k * m : ℕ) : ℝ)) ^ 4 * (3 * ((k * m : ℕ) : ℝ) ^ 2 * C₄) :=
          mul_le_mul_of_nonneg_left hZ_sum4 (by positivity)
      _ = 3 * C₄ / ((k * m : ℕ) : ℝ) ^ 2 := by field_simp [hN_ne]
  have hset_sub : {ω : Ω m | ε ≤ |D ω|} ⊆ {ω : Ω m | ε ^ 4 ≤ D ω ^ 4} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [show D ω ^ 4 = |D ω| ^ 4 by rw [show |D ω| ^ 4 = (|D ω| ^ 2) ^ 2 by ring, sq_abs]; ring]
    exact pow_le_pow_left₀ hε.le hω 4
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => by positivity : 0 ≤ᵐ[P m] fun ω => D ω ^ 4) hD_pow4_int (ε ^ 4)
  have hprob_le : (P m).real {ω | ε ≤ |D ω|} ≤ 3 * C₄ / (((k * m : ℕ) : ℝ) ^ 2 * ε ^ 4) := by
    have h1 : ε ^ 4 * (P m).real {ω | ε ≤ |D ω|} ≤ 3 * C₄ / ((k * m : ℕ) : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hset_sub) (by positivity)).trans
        (hmarkov.trans hD_pow4_le)
    rw [le_div_iff₀ (by positivity)]
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < ((k * m : ℕ) : ℝ) ^ 2)).mp h1
    linarith
  calc (m : ℝ) * (P m).real {ω | ε ≤ |D ω|}
      ≤ (m : ℝ) * (3 * C₄ / (((k * m : ℕ) : ℝ) ^ 2 * ε ^ 4)) :=
        mul_le_mul_of_nonneg_left hprob_le (Nat.cast_nonneg m)
    _ = K_bd * ((m : ℝ)⁻¹) := by
        dsimp only [K_bd]
        rw [Nat.cast_mul]
        field_simp [hk_ne, hm_ne, hε.ne']

/-- Helper: if a variance sequence is eventually bounded by $C / m$, it converges to $0$. -/
theorem tendsto_variance_zero_of_le_const_mul_inv {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] (P : (m : ℕ) → Measure (Ω m))
    (Y : (m : ℕ) → Ω m → ℝ) (C : ℝ)
    (hev : ∀ᶠ m in atTop, variance (Y m) (P m) ≤ C * ((m : ℝ)⁻¹)) :
    Tendsto (fun m => variance (Y m) (P m)) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ => variance_nonneg _ _) hev
    (by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C)

end Papers.arxiv_2406_02105
