module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipanwita Thakur, Antonella Guzzo,
   Giancarlo Fortino, Sajal K. Das, "Non-Convex Optimization in Federated Learning via Variance
   Reduction and Adaptive Learning", arXiv:2412.11660, https://arxiv.org/abs/2412.11660.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11660.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 1 (Conditional Orthogonality), Product Variance, and `fedMVR` Regularity

Formalizes **Lemma 1** (`main.tex:1307-1330`) of `arXiv:2412.11660` in its
general filtration / `MeasureTheory.condExp` form on an arbitrary real Hilbert space, together
with the product-measure independent-sum variance identity and measurability / uniform
boundedness estimates along the `fedMVR` trajectory.

## Main results

* `Papers.arxiv_2412_11660.lemma1_condExp`: general conditional-expectation form of
  Lemma 1 (`main.tex:1307-1330`).
* `Papers.arxiv_2412_11660.integral_norm_sum_sq_pi`: exact variance identity for sums of
  independent zero-mean bounded random vectors on a product probability space.
* `Papers.arxiv_2412_11660.norm_fedMVR_mom_le`,
  `Papers.arxiv_2412_11660.norm_fedMVR_iter_le`,
  `Papers.arxiv_2412_11660.measurable_fedMVR`,
  `Papers.arxiv_2412_11660.integrable_of_measurable_bounded`: uniform norm bounds, measurability,
  and integrability of `fedMVR` iterates and momentum vectors under Assumption 3.
-/

public section

open MeasureTheory Finset Real
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_11660

/-! ### Lemma 1 (`main.tex:1307-1330`): Conditional-Expectation Orthogonality -/

section Lemma1CondExp

/-- Finite sum of `L^2` functions is in `L^2`. -/
private lemma memLp_finsetSum_two {Ω ι V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup V] (s : Finset ι) (f : ι → Ω → V) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert (MemLp.zero : MemLp (0 : Ω → V) 2 μ) using 1
    ext ω; exact Finset.sum_empty
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hEq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hEq]
    exact h1.add h2

/-- **Lemma 1** (`main.tex:1307-1330`):
Let `(Ω, m₀, μ)` be a probability space with sub-σ-algebra `m ≤ m₀` (the filtration `ℱ_t`),
and let `V` be a real Hilbert space. If `εPrev` and the true gradients `trueCurr n`,
`truePrev n` are `m`-measurable in `L^2`, and each stochastic mini-batch gradient is
conditionally unbiased given `m` (`μ[gCurr n r | m] =ᵐ trueCurr n` and
`μ[gPrev n r | m] =ᵐ truePrev n`), then the expected inner product of `(1 - β) • εPrev` with
the averaged STORM innovation vanishes. -/
theorem lemma1_condExp {Ω V : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N b : ℕ} (β : ℝ)
    {εPrev : Ω → V}
    (hε_meas : AEStronglyMeasurable[m] εPrev μ)
    (hε_lp : MemLp εPrev 2 μ)
    {gCurr gPrev : Fin N → Fin b → Ω → V}
    {trueCurr truePrev : Fin N → Ω → V}
    (hgCurr_lp : ∀ n r, MemLp (gCurr n r) 2 μ)
    (hgPrev_lp : ∀ n r, MemLp (gPrev n r) 2 μ)
    (htCurr_meas : ∀ n, AEStronglyMeasurable[m] (trueCurr n) μ)
    (htCurr_lp : ∀ n, MemLp (trueCurr n) 2 μ)
    (htPrev_meas : ∀ n, AEStronglyMeasurable[m] (truePrev n) μ)
    (htPrev_lp : ∀ n, MemLp (truePrev n) 2 μ)
    (hunbCurr : ∀ n r, μ[gCurr n r | m] =ᵐ[μ] trueCurr n)
    (hunbPrev : ∀ n r, μ[gPrev n r | m] =ᵐ[μ] truePrev n) :
    ∫ ω, ⟪(1 - β) • εPrev ω,
      ((N : ℝ)⁻¹) • ∑ n : Fin N, ((b : ℝ)⁻¹) • ∑ r : Fin b,
        ((gCurr n r ω - trueCurr n ω) - (1 - β) • (gPrev n r ω - truePrev n ω))⟫ ∂μ = 0 := by
  set term : Fin N → Fin b → Ω → V := fun n r ω ↦
    (gCurr n r ω - trueCurr n ω) - (1 - β) • (gPrev n r ω - truePrev n ω) with hterm_def
  set clientTerm : Fin N → Ω → V := fun n ω ↦ ((b : ℝ)⁻¹) • ∑ r : Fin b, term n r ω
    with hclient_def
  set Z : Ω → V := fun ω ↦ ((N : ℝ)⁻¹) • ∑ n : Fin N, clientTerm n ω with hZ_def
  set Eprev : Ω → V := fun ω ↦ (1 - β) • εPrev ω with hE_def
  have hterm_lp : ∀ n r, MemLp (term n r) 2 μ := fun n r ↦ by
    rw [hterm_def]
    exact ((hgCurr_lp n r).sub (htCurr_lp n)).sub
      (((hgPrev_lp n r).sub (htPrev_lp n)).const_smul (1 - β))
  have hterm_int : ∀ n r, Integrable (term n r) μ := fun n r ↦
    (hterm_lp n r).integrable one_le_two
  have hclient_lp : ∀ n, MemLp (clientTerm n) 2 μ := fun n ↦ by
    rw [hclient_def]
    exact (memLp_finsetSum_two Finset.univ (term n) fun r _ ↦ hterm_lp n r).const_smul ((b : ℝ)⁻¹)
  have hZ_lp : MemLp Z 2 μ := by
    rw [hZ_def]
    exact (memLp_finsetSum_two Finset.univ clientTerm fun n _ ↦ hclient_lp n).const_smul ((N : ℝ)⁻¹)
  have hE_lp : MemLp Eprev 2 μ := hε_lp.const_smul (1 - β)
  have hE_meas : AEStronglyMeasurable[m] Eprev μ := hε_meas.const_smul (1 - β)
  -- Step 1: Conditional expectation of each innovation summand vanishes a.e.
  have hterm_cond : ∀ n r, μ[term n r | m] =ᵐ[μ] 0 := by
    intro n r
    have h1 : μ[gCurr n r - trueCurr n | m] =ᵐ[μ] 0 := by
      have hsub := condExp_sub ((hgCurr_lp n r).integrable one_le_two)
        ((htCurr_lp n).integrable one_le_two) m
      have hself := condExp_of_aestronglyMeasurable' hm (htCurr_meas n)
        ((htCurr_lp n).integrable one_le_two)
      filter_upwards [hsub, hunbCurr n r, hself] with ω hω1 hω2 hω3
      simp only [Pi.sub_apply, Pi.zero_apply] at hω1 ⊢
      rw [hω1, hω2, hω3, sub_self]
    have h2 : μ[gPrev n r - truePrev n | m] =ᵐ[μ] 0 := by
      have hsub := condExp_sub ((hgPrev_lp n r).integrable one_le_two)
        ((htPrev_lp n).integrable one_le_two) m
      have hself := condExp_of_aestronglyMeasurable' hm (htPrev_meas n)
        ((htPrev_lp n).integrable one_le_two)
      filter_upwards [hsub, hunbPrev n r, hself] with ω hω1 hω2 hω3
      simp only [Pi.sub_apply, Pi.zero_apply] at hω1 ⊢
      rw [hω1, hω2, hω3, sub_self]
    have hsub := condExp_sub
      (((hgCurr_lp n r).sub (htCurr_lp n)).integrable one_le_two)
      ((((hgPrev_lp n r).sub (htPrev_lp n)).const_smul (1 - β)).integrable one_le_two) m
    have hsmul : μ[(1 - β) • (gPrev n r - truePrev n) | m] =ᵐ[μ]
        (1 - β) • μ[gPrev n r - truePrev n | m] :=
      condExp_smul (1 - β) (gPrev n r - truePrev n) m
    have hterm_eq : term n r = (gCurr n r - trueCurr n) - (1 - β) • (gPrev n r - truePrev n) := rfl
    rw [hterm_eq]
    filter_upwards [hsub, h1, hsmul, h2] with ω hωsub hω1 hωsmul hω2
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hωsub hω1 hωsmul hω2 ⊢
    rw [hωsub, hω1, hωsmul, hω2, smul_zero, sub_zero]
  -- Step 2: Conditional expectation of Z vanishes a.e. by linearity.
  have hclient_cond : ∀ n : Fin N, μ[clientTerm n | m] =ᵐ[μ] 0 := by
    intro n
    have hsmul : μ[((b : ℝ)⁻¹) • ∑ r : Fin b, term n r | m] =ᵐ[μ]
        ((b : ℝ)⁻¹) • μ[∑ r : Fin b, term n r | m] :=
      condExp_smul ((b : ℝ)⁻¹) (∑ r : Fin b, term n r) m
    have hsum : μ[∑ r : Fin b, term n r | m] =ᵐ[μ] ∑ r : Fin b, μ[term n r | m] :=
      condExp_finsetSum (fun r _ ↦ hterm_int n r) m
    have hsum0 : (∑ r : Fin b, μ[term n r | m]) =ᵐ[μ] 0 := by
      have hall : ∀ᵐ ω ∂μ, ∀ r : Fin b, μ[term n r | m] ω = 0 :=
        ae_all_iff.mpr fun r ↦ hterm_cond n r
      filter_upwards [hall] with ω hω
      simp [Finset.sum_apply, hω]
    have hEq : clientTerm n = ((b : ℝ)⁻¹) • ∑ r : Fin b, term n r := by
      ext ω; simp [hclient_def, Finset.sum_apply]
    rw [hEq]
    filter_upwards [hsmul, hsum, hsum0] with ω hω1 hω2 hω3
    simp only [Pi.smul_apply, Pi.zero_apply] at hω1 hω2 hω3 ⊢
    rw [hω1, hω2, hω3, smul_zero]
  have hZ_cond : μ[Z | m] =ᵐ[μ] 0 := by
    have hsmul : μ[((N : ℝ)⁻¹) • ∑ n : Fin N, clientTerm n | m] =ᵐ[μ]
        ((N : ℝ)⁻¹) • μ[∑ n : Fin N, clientTerm n | m] :=
      condExp_smul ((N : ℝ)⁻¹) (∑ n : Fin N, clientTerm n) m
    have hsum : μ[∑ n : Fin N, clientTerm n | m] =ᵐ[μ] ∑ n : Fin N, μ[clientTerm n | m] :=
      condExp_finsetSum (fun n _ ↦ (hclient_lp n).integrable one_le_two) m
    have hsum0 : (∑ n : Fin N, μ[clientTerm n | m]) =ᵐ[μ] 0 := by
      have hall : ∀ᵐ ω ∂μ, ∀ n : Fin N, μ[clientTerm n | m] ω = 0 :=
        ae_all_iff.mpr fun n ↦ hclient_cond n
      filter_upwards [hall] with ω hω
      simp [Finset.sum_apply, hω]
    have hEq : Z = ((N : ℝ)⁻¹) • ∑ n : Fin N, clientTerm n := by
      ext ω; simp [hZ_def, Finset.sum_apply]
    rw [hEq]
    filter_upwards [hsmul, hsum, hsum0] with ω hω1 hω2 hω3
    simp only [Pi.smul_apply, Pi.zero_apply] at hω1 hω2 hω3 ⊢
    rw [hω1, hω2, hω3, smul_zero]
  -- Step 3: Orthogonality in L^2(μ) via `inner_condExpL2_eq_inner_fun`.
  have hcondL2_zero : condExpL2 V ℝ hm (hZ_lp.toLp Z) = 0 := by
    have hae : (condExpL2 V ℝ hm (hZ_lp.toLp Z) : Ω → V) =ᵐ[μ] 0 :=
      (hZ_lp.condExpL2_ae_eq_condExp hm).trans hZ_cond
    apply Subtype.ext
    apply Lp.ext
    exact hae.trans (Lp.coeFn_zero V 2 μ).symm
  have hE_toLp_meas : AEStronglyMeasurable[m] (hE_lp.toLp Eprev : Ω → V) μ :=
    hE_meas.congr (hE_lp.coeFn_toLp.symm)
  have hinner_L2 : ⟪hZ_lp.toLp Z, hE_lp.toLp Eprev⟫ = 0 := by
    rw [← inner_condExpL2_eq_inner_fun hm (hZ_lp.toLp Z) (hE_lp.toLp Eprev) hE_toLp_meas,
      hcondL2_zero, ZeroMemClass.coe_zero, inner_zero_left]
  rw [L2.inner_def] at hinner_L2
  have hcongr : (fun ω ↦ ⟪(hE_lp.toLp Eprev : Ω → V) ω, (hZ_lp.toLp Z : Ω → V) ω⟫) =ᵐ[μ]
      fun ω ↦ ⟪Eprev ω, Z ω⟫ := by
    filter_upwards [hE_lp.coeFn_toLp, hZ_lp.coeFn_toLp] with ω hωE hωZ
    rw [hωE, hωZ]
  have hcomm : ∫ ω, ⟪(hE_lp.toLp Eprev : Ω → V) ω, (hZ_lp.toLp Z : Ω → V) ω⟫ ∂μ = 0 := by
    have : (fun ω ↦ ⟪(hE_lp.toLp Eprev : Ω → V) ω, (hZ_lp.toLp Z : Ω → V) ω⟫) =
        fun ω ↦ ⟪(hZ_lp.toLp Z : Ω → V) ω, (hE_lp.toLp Eprev : Ω → V) ω⟫ := by
      ext ω; exact real_inner_comm _ _
    rw [this]
    exact hinner_L2
  change ∫ ω, ⟪Eprev ω, Z ω⟫ ∂μ = 0
  rw [← integral_congr_ae hcongr]
  exact hcomm

end Lemma1CondExp

/-! ### Product-measure independent-sum variance and orthogonality -/

section ProductVariance

/-- Evaluating an integral of `f (v p)` under `Measure.pi μ` equals `∫ x, f x ∂μ p`. -/
theorem integral_eval_pi {ι W : Type*} [Fintype ι]
    {X : ι → Type*} [∀ p, MeasurableSpace (X p)]
    (μ : ∀ p, Measure (X p)) [∀ p, IsProbabilityMeasure (μ p)]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p : ι) {f : X p → W} (hf : AEStronglyMeasurable f (μ p)) :
    ∫ v, f (v p) ∂Measure.pi μ = ∫ x, f x ∂μ p := by
  have hmp := measurePreserving_eval μ p
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])]

/-- For a probability measure `D`, the second moment around the mean is bounded by the raw
second moment: `∫ ‖h x - ∫ h‖^2 ∂D ≤ ∫ ‖h x‖^2 ∂D`. -/
theorem integral_norm_sub_mean_sq_le {α V : Type*} [MeasurableSpace α] {D : Measure α}
    [IsProbabilityMeasure D]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {h : α → V} (hint : Integrable h D) (hsq : Integrable (fun x ↦ ‖h x‖ ^ 2) D) :
    ∫ x, ‖h x - ∫ y, h y ∂D‖ ^ 2 ∂D ≤ ∫ x, ‖h x‖ ^ 2 ∂D := by
  set m := ∫ y, h y ∂D
  have hexpand : (fun x ↦ ‖h x - m‖ ^ 2) =
      fun x ↦ (‖h x‖ ^ 2 - 2 * ⟪h x, m⟫) + ‖m‖ ^ 2 := by
    ext x
    rw [norm_sub_sq_real]
  have hinner_int : Integrable (fun x ↦ 2 * ⟪h x, m⟫) D := by
    have hclm : Integrable (fun x ↦ (innerSL ℝ m) (h x)) D := (innerSL ℝ m).integrable_comp hint
    have hcomm : (fun x ↦ 2 * ⟪h x, m⟫) = fun x ↦ 2 * (innerSL ℝ m) (h x) := by
      ext x
      simp only [innerSL_apply_apply, real_inner_comm]
    rw [hcomm]
    exact hclm.const_mul 2
  have hinner_eq : ∫ x, ⟪h x, m⟫ ∂D = ‖m‖ ^ 2 := by
    have hcomm : (fun x ↦ ⟪h x, m⟫) = fun x ↦ (innerSL ℝ m) (h x) := by
      ext x
      simp only [innerSL_apply_apply, real_inner_comm]
    rw [hcomm, ContinuousLinearMap.integral_comp_comm (innerSL ℝ m) hint]
    simp [innerSL_apply_apply, m]
  have hsub_int : Integrable (fun x ↦ ‖h x‖ ^ 2 - 2 * ⟪h x, m⟫) D := hsq.sub hinner_int
  rw [hexpand, integral_add hsub_int (integrable_const _),
    integral_sub hsq hinner_int, integral_const_mul, hinner_eq, integral_const,
    probReal_univ, one_smul]
  nlinarith [sq_nonneg ‖m‖]

/-- **Variance of a sum of independent zero-mean bounded random vectors on a product space**:
if each `h p : X p → V` is measurable, bounded, and has mean zero under `μ p`, then
`∫ v, ‖∑ p ∈ s, h p (v p)‖^2 ∂Measure.pi μ = ∑ p ∈ s, ∫ x, ‖h p x‖^2 ∂μ p`. -/
theorem integral_norm_sum_sq_pi {ι V : Type*} [Fintype ι]
    {X : ι → Type*} [∀ p, MeasurableSpace (X p)]
    (μ : ∀ p, Measure (X p)) [∀ p, IsProbabilityMeasure (μ p)]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (s : Finset ι) (h : ∀ p, X p → V)
    (hmeas : ∀ p, Measurable (h p))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x, ‖h p x‖ ≤ C)
    (hzero : ∀ p ∈ s, ∫ x, h p x ∂μ p = 0) :
    ∫ v, ‖∑ p ∈ s, h p (v p)‖ ^ 2 ∂Measure.pi μ =
      ∑ p ∈ s, ∫ x, ‖h p x‖ ^ 2 ∂μ p := by
  classical
  have hint_single : ∀ p, Integrable (h p) (μ p) := fun p ↦ by
    rcases hbdd p with ⟨C, hC⟩
    exact Integrable.of_bound (hmeas p).aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have hint_pair :
      ∀ p q, Integrable (fun v : ∀ j, X j ↦ ⟪h p (v p), h q (v q)⟫) (Measure.pi μ) := by
    intro p q
    rcases hbdd p with ⟨Cp, hCp⟩
    rcases hbdd q with ⟨Cq, hCq⟩
    have hm : Measurable (fun v : ∀ j, X j ↦ ⟪h p (v p), h q (v q)⟫) :=
      continuous_inner.measurable.comp
        (((hmeas p).comp (measurable_pi_apply p)).prodMk ((hmeas q).comp (measurable_pi_apply q)))
    refine Integrable.of_bound hm.aestronglyMeasurable (max Cp 0 * max Cq 0)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs]
    calc
      |⟪h p (v p), h q (v q)⟫| ≤ ‖h p (v p)‖ * ‖h q (v q)‖ := abs_real_inner_le_norm _ _
      _ ≤ max Cp 0 * max Cq 0 :=
        mul_le_mul ((hCp _).trans (le_max_left _ _)) ((hCq _).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _)
  have hexpand : ∀ v : ∀ j, X j,
      ‖∑ p ∈ s, h p (v p)‖ ^ 2 = ∑ p ∈ s, ∑ q ∈ s, ⟪h p (v p), h q (v q)⟫ := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun p _ ↦ inner_sum _ _ _
  have hcross : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      ∫ v, ⟪h p (v p), h q (v q)⟫ ∂Measure.pi μ = 0 := by
    intro p _ q hq hpq
    let Φ : (∀ j, X j) → X q → ℝ := fun v x ↦ ⟪h p (v p), h q x⟫
    have hΦ : ∀ v x, Φ (Function.update v q x) = Φ v := by
      intro v x; ext y
      simp only [Φ, Function.update_of_ne hpq]
    have heq := integral_apply_eval_eq_integral_integral (μ := μ) (i := q) (Φ := Φ) hΦ
      (by simpa [Φ] using hint_pair p q)
    simp only [Φ] at heq
    rw [heq]
    have hinner0 : ∀ v : ∀ j, X j, ∫ x, ⟪h p (v p), h q x⟫ ∂μ q = 0 := by
      intro v
      have hclm := ContinuousLinearMap.integral_comp_comm (innerSL ℝ (h p (v p))) (hint_single q)
      simpa [innerSL_apply_apply, hzero q hq] using hclm
    simp [hinner0]
  have hdiag : ∀ p ∈ s,
      ∫ v, ⟪h p (v p), h p (v p)⟫ ∂Measure.pi μ = ∫ x, ‖h p x‖ ^ 2 ∂μ p := by
    intro p _
    have hsq_meas : Measurable (fun x : X p ↦ ‖h p x‖ ^ 2) := ((hmeas p).norm).pow_const 2
    have hEq : (fun v : ∀ j, X j ↦ ⟪h p (v p), h p (v p)⟫) =
        fun v ↦ (fun x ↦ ‖h p x‖ ^ 2) (v p) := by
      ext v; exact real_inner_self_eq_norm_sq _
    rw [hEq]
    exact integral_eval_pi μ p hsq_meas.aestronglyMeasurable
  simp_rw [hexpand]
  rw [integral_finsetSum s fun p _ ↦ integrable_finsetSum s fun q _ ↦ hint_pair p q]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [integral_finsetSum s fun q _ ↦ hint_pair p q]
  rw [Finset.sum_eq_single p]
  · exact hdiag p hp
  · intro q hq hqp
    exact hcross p hp q hq hqp.symm
  · intro hnp; exact (hnp hp).elim

end ProductVariance

/-! ### Uniform norm bounds, measurability, and smoothness helpers for `fedMVR` -/

section FedMVRBounds

variable {T N b E : ℕ} {V Ξ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniform norm bound on `batchGrad` under Assumption 3 (`HasBoundedStochasticGrad`). -/
theorem norm_batchGrad_le {B m : ℕ} (hm0 : 0 < m) (hm : m ≤ B) {G : ℝ}
    {g : Fin N → V → Ξ → V} (hG : ∀ i, HasBoundedStochasticGrad G (g i))
    (i : Fin N) (x : V) (z : StepDraw N B Ξ) :
    ‖batchGrad g i m hm x z‖ ≤ G := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  rw [batchGrad_eq]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmpos.le)]
  calc
    (m : ℝ)⁻¹ * ‖∑ r : Fin m, g i x (z (i, Fin.castLE hm r))‖
        ≤ (m : ℝ)⁻¹ * ∑ r : Fin m, ‖g i x (z (i, Fin.castLE hm r))‖ := by
          gcongr; exact norm_sum_le _ _
    _ ≤ (m : ℝ)⁻¹ * ∑ _r : Fin m, G := by
          gcongr with r; exact hG i x _
    _ = G := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hmpos.ne']

/-- Uniform norm bound on `clientAvg`. -/
theorem norm_clientAvg_le (hN : 0 < N) {C : ℝ} {u : Fin N → V} (hu : ∀ i, ‖u i‖ ≤ C) :
    ‖clientAvg u‖ ≤ C := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [clientAvg_eq]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
  calc
    (N : ℝ)⁻¹ * ‖∑ i : Fin N, u i‖ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ := by
      gcongr; exact norm_sum_le _ _
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, C := by
      gcongr with i; exact hu i
    _ = C := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']

/-- Uniform norm bound on every client's momentum vector along `fedMVR`:
`‖(fedMVR ... t).mom i‖ ≤ (2 * t + 1) * G` whenever `β_s ∈ [0, 1]`. -/
theorem norm_fedMVR_mom_le (hN : 0 < N) (hb : 0 < b) (hE : 0 < E) {G : ℝ}
    {g : Fin N → V → Ξ → V} (hG : ∀ i, HasBoundedStochasticGrad G (g i))
    (η : ℕ → ℝ) {β : ℕ → ℝ} (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (x₀ : V) (ξ : SampleSpace T N (b * E) Ξ) (t : ℕ) (i : Fin N) :
    ‖(fedMVR hE g η β x₀ ξ t).mom i‖ ≤ ((2 * t + 1 : ℕ) : ℝ) * G := by
  have hG0 : 0 ≤ G :=
    le_trans (norm_nonneg _) (hG ⟨0, hN⟩ x₀ (ξ 0 (⟨0, hN⟩, ⟨0, Nat.mul_pos hb hE⟩)))
  induction t generalizing i with
  | zero =>
    rw [fedMVR_zero]
    simp only [Nat.mul_zero, zero_add, Nat.cast_one, one_mul, mom_fedMVRInit]
    exact norm_clientAvg_le hN fun j ↦ norm_batchGrad_le (Nat.mul_pos hb hE) le_rfl hG j x₀ (ξ 0)
  | succ t ih =>
    by_cases ht : t < T
    · rw [fedMVR_succ hE g η β x₀ ξ ht]
      have hstorm : ∀ (m : ℕ) (hm0 : 0 < m) (hm : m ≤ b * E) (j : Fin N) (x y : V)
          (z : StepDraw N (b * E) Ξ),
          ‖stormDirection (β t) ((fedMVR hE g η β x₀ ξ t).mom j)
            (batchGrad g j m hm x z) (batchGrad g j m hm y z)‖ ≤
              ((2 * (t + 1) + 1 : ℕ) : ℝ) * G := by
        intro m hm0 hm j x y z
        rw [stormDirection_eq]
        have h1mβ : |1 - β t| ≤ 1 := by
          rw [abs_of_nonneg (by linarith [hβ1 t])]; linarith [hβ0 t]
        have hbg1 := norm_batchGrad_le hm0 hm hG j x z
        have hbg2 := norm_batchGrad_le hm0 hm hG j y z
        have hsub : ‖(fedMVR hE g η β x₀ ξ t).mom j - batchGrad g j m hm y z‖ ≤
            ((2 * t + 1 : ℕ) : ℝ) * G + G :=
          (norm_sub_le _ _).trans (add_le_add (ih j) hbg2)
        have hsmul : ‖(1 - β t) • ((fedMVR hE g η β x₀ ξ t).mom j - batchGrad g j m hm y z)‖ ≤
            ((2 * t + 1 : ℕ) : ℝ) * G + G := by
          rw [norm_smul, Real.norm_eq_abs]
          calc
            |1 - β t| * ‖(fedMVR hE g η β x₀ ξ t).mom j - batchGrad g j m hm y z‖
                ≤ 1 * (((2 * t + 1 : ℕ) : ℝ) * G + G) :=
                  mul_le_mul h1mβ hsub (norm_nonneg _) zero_le_one
            _ = ((2 * t + 1 : ℕ) : ℝ) * G + G := one_mul _
        have htot := (norm_add_le _ _).trans (add_le_add hbg1 hsmul)
        have hcast : ((2 * (t + 1) + 1 : ℕ) : ℝ) * G = G + (((2 * t + 1 : ℕ) : ℝ) * G + G) := by
          push_cast; ring
        linarith
      by_cases hsync : (t + 1) % E = 0
      · rw [mom_fedMVRStep_sync hE g (η t) (β t) hsync]
        exact norm_clientAvg_le hN fun j ↦
          hstorm (b * E) (Nat.mul_pos hb hE) le_rfl j _ _ _
      · rw [mom_fedMVRStep_local hE g (η t) (β t) hsync]
        exact hstorm b hb (Nat.le_mul_of_pos_right b hE) i _ _ _
    · rw [fedMVR_succ_of_not_lt hE g η β x₀ ξ ht]
      have hle : ((2 * t + 1 : ℕ) : ℝ) * G ≤ ((2 * (t + 1) + 1 : ℕ) : ℝ) * G := by
        push_cast; nlinarith
      exact (ih i).trans hle

/-- Uniform norm bound on every client's iterate along `fedMVR`. -/
theorem norm_fedMVR_iter_le (hN : 0 < N) (hb : 0 < b) (hE : 0 < E) {G : ℝ}
    {g : Fin N → V → Ξ → V} (hG : ∀ i, HasBoundedStochasticGrad G (g i))
    {η β : ℕ → ℝ} (hη0 : ∀ s, 0 ≤ η s) (hβ0 : ∀ s, 0 ≤ β s) (hβ1 : ∀ s, β s ≤ 1)
    (x₀ : V) (ξ : SampleSpace T N (b * E) Ξ) (t : ℕ) (i : Fin N) :
    ‖(fedMVR hE g η β x₀ ξ t).iter i‖ ≤
      ‖x₀‖ + ∑ s ∈ Finset.range t, η s * ((2 * s + 1 : ℕ) : ℝ) * G := by
  have hG0 : 0 ≤ G :=
    le_trans (norm_nonneg _) (hG ⟨0, hN⟩ x₀ (ξ 0 (⟨0, hN⟩, ⟨0, Nat.mul_pos hb hE⟩)))
  induction t generalizing i with
  | zero =>
    simp [fedMVR_zero, iter_fedMVRInit]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    by_cases ht : t < T
    · rw [fedMVR_succ hE g η β x₀ ξ ht]
      have htilde : ∀ j : Fin N,
          ‖(fedMVR hE g η β x₀ ξ t).iter j - η t • (fedMVR hE g η β x₀ ξ t).mom j‖ ≤
            ‖x₀‖ + (∑ s ∈ Finset.range t, η s * ((2 * s + 1 : ℕ) : ℝ) * G) +
              η t * ((2 * t + 1 : ℕ) : ℝ) * G := by
        intro j
        have hstep := norm_sub_le ((fedMVR hE g η β x₀ ξ t).iter j)
          (η t • (fedMVR hE g η β x₀ ξ t).mom j)
        have hm := norm_fedMVR_mom_le hN hb hE hG η hβ0 hβ1 x₀ ξ t j
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη0 t)] at hstep
        have hmul : η t * ‖(fedMVR hE g η β x₀ ξ t).mom j‖ ≤
            η t * (((2 * t + 1 : ℕ) : ℝ) * G) :=
          mul_le_mul_of_nonneg_left hm (hη0 t)
        linarith [ih j]
      by_cases hsync : (t + 1) % E = 0
      · rw [iter_fedMVRStep_sync hE g (η t) (β t) hsync]
        have havg_eq :
            avgIter (fedMVR hE g η β x₀ ξ t) - η t • avgMom (fedMVR hE g η β x₀ ξ t) =
              clientAvg fun j ↦ (fedMVR hE g η β x₀ ξ t).iter j -
                η t • (fedMVR hE g η β x₀ ξ t).mom j := by
          rw [clientAvg_sub, clientAvg_smul, avgIter_eq, avgMom_eq]
        rw [havg_eq]
        have havg := norm_clientAvg_le hN htilde
        linarith
      · rw [iter_fedMVRStep_local hE g (η t) (β t) hsync]
        linarith [htilde i]
    · rw [fedMVR_succ_of_not_lt hE g η β x₀ ξ ht]
      have hnonneg : 0 ≤ η t * ((2 * t + 1 : ℕ) : ℝ) * G := by
        have := hη0 t; positivity
      linarith [ih i]

end FedMVRBounds

section FedMVRMeasurability

variable {T N b E : ℕ} {V Ξ : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [MeasurableSpace Ξ]

/-- Joint measurability of `batchGrad` when each `g i` is jointly measurable. -/
theorem measurable_batchGrad {B m : ℕ} (hm : m ≤ B)
    {g : Fin N → V → Ξ → V} (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (i : Fin N) {α : Type*} [MeasurableSpace α]
    {x : α → V} (hx : Measurable x) {z : α → StepDraw N B Ξ} (hz : Measurable z) :
    Measurable fun a ↦ batchGrad g i m hm (x a) (z a) := by
  simp_rw [batchGrad_eq]
  refine Measurable.const_smul ?_ _
  refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
  exact (hg i).comp (hx.prodMk ((measurable_pi_apply (i, Fin.castLE hm r)).comp hz))

/-- Joint measurability of the client iterates and momentum vectors along `fedMVR`. -/
theorem measurable_fedMVR (hE : 0 < E)
    {g : Fin N → V → Ξ → V} (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (η β : ℕ → ℝ) (x₀ : V) (t : ℕ) :
    (∀ i : Fin N, Measurable fun ξ : SampleSpace T N (b * E) Ξ ↦
        (fedMVR hE g η β x₀ ξ t).iter i) ∧
    (∀ i : Fin N, Measurable fun ξ : SampleSpace T N (b * E) Ξ ↦
        (fedMVR hE g η β x₀ ξ t).mom i) := by
  induction t with
  | zero =>
    constructor
    · intro i
      simpa only [fedMVR_zero, iter_fedMVRInit] using measurable_const
    · intro i
      simp only [fedMVR_zero, mom_fedMVRInit, clientAvg_eq]
      refine Measurable.const_smul ?_ _
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_batchGrad le_rfl hg j measurable_const (measurable_pi_apply 0)
  | succ t ih =>
    by_cases ht : t < T
    · have hz : Measurable fun ξ : SampleSpace T N (b * E) Ξ ↦ ξ ⟨t + 1, Nat.succ_lt_succ ht⟩ :=
        measurable_pi_apply _
      have hxTilde : ∀ j : Fin N,
          Measurable fun ξ : SampleSpace T N (b * E) Ξ ↦
            (fedMVR hE g η β x₀ ξ t).iter j - η t • (fedMVR hE g η β x₀ ξ t).mom j := fun j ↦
        (ih.1 j).sub ((ih.2 j).const_smul (η t))
      have hxNext : ∀ j : Fin N,
          Measurable fun ξ : SampleSpace T N (b * E) Ξ ↦
            (fedMVR hE g η β x₀ ξ (t + 1)).iter j := by
        intro j
        simp only [fedMVR_succ hE g η β x₀ _ ht]
        by_cases hsync : (t + 1) % E = 0
        · simp_rw [iter_fedMVRStep_sync hE g (η t) (β t) hsync, avgIter_eq, avgMom_eq,
            ← clientAvg_smul, ← clientAvg_sub, clientAvg_eq]
          exact (Finset.measurable_sum Finset.univ fun k _ ↦ hxTilde k).const_smul _
        · simp_rw [iter_fedMVRStep_local hE g (η t) (β t) hsync]
          exact hxTilde j
      refine ⟨hxNext, fun i ↦ ?_⟩
      simp only [fedMVR_succ hE g η β x₀ _ ht]
      by_cases hsync : (t + 1) % E = 0
      · have hd : ∀ j : Fin N,
            Measurable fun ξ : SampleSpace T N (b * E) Ξ ↦
              stormDirection (β t) ((fedMVR hE g η β x₀ ξ t).mom j)
                (batchGrad g j (b * E) le_rfl
                  ((fedMVR hE g η β x₀ ξ (t + 1)).iter j) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩))
                (batchGrad g j (b * E) le_rfl
                  ((fedMVR hE g η β x₀ ξ t).iter j) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)) := fun j ↦ by
          simp_rw [stormDirection_eq]
          exact (measurable_batchGrad le_rfl hg j (hxNext j) hz).add
            (((ih.2 j).sub (measurable_batchGrad le_rfl hg j (ih.1 j) hz)).const_smul _)
        have hEq : (fun ξ : SampleSpace T N (b * E) Ξ ↦
            (fedMVRStep hE g (η t) (β t) t (fedMVR hE g η β x₀ ξ t)
              (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)).mom i) =
            fun ξ ↦ ((N : ℝ)⁻¹) • ∑ j : Fin N,
              stormDirection (β t) ((fedMVR hE g η β x₀ ξ t).mom j)
                (batchGrad g j (b * E) le_rfl
                  ((fedMVR hE g η β x₀ ξ (t + 1)).iter j) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩))
                (batchGrad g j (b * E) le_rfl
                  ((fedMVR hE g η β x₀ ξ t).iter j) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)) := by
          ext ξ
          rw [mom_fedMVRStep_sync hE g (η t) (β t) hsync, clientAvg_eq]
          simp only [fedMVR_succ hE g η β x₀ ξ ht]
        rw [hEq]
        exact (Finset.measurable_sum Finset.univ fun j _ ↦ hd j).const_smul _
      · have hd :
            Measurable fun ξ : SampleSpace T N (b * E) Ξ ↦
              stormDirection (β t) ((fedMVR hE g η β x₀ ξ t).mom i)
                (batchGrad g i b (Nat.le_mul_of_pos_right b hE)
                  ((fedMVR hE g η β x₀ ξ (t + 1)).iter i) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩))
                (batchGrad g i b (Nat.le_mul_of_pos_right b hE)
                  ((fedMVR hE g η β x₀ ξ t).iter i) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)) := by
          simp_rw [stormDirection_eq]
          exact (measurable_batchGrad (Nat.le_mul_of_pos_right b hE) hg i (hxNext i) hz).add
            (((ih.2 i).sub (measurable_batchGrad (Nat.le_mul_of_pos_right b hE) hg i
              (ih.1 i) hz)).const_smul _)
        have hEq : (fun ξ : SampleSpace T N (b * E) Ξ ↦
            (fedMVRStep hE g (η t) (β t) t (fedMVR hE g η β x₀ ξ t)
              (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)).mom i) =
            fun ξ ↦
              stormDirection (β t) ((fedMVR hE g η β x₀ ξ t).mom i)
                (batchGrad g i b (Nat.le_mul_of_pos_right b hE)
                  ((fedMVR hE g η β x₀ ξ (t + 1)).iter i) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩))
                (batchGrad g i b (Nat.le_mul_of_pos_right b hE)
                  ((fedMVR hE g η β x₀ ξ t).iter i) (ξ ⟨t + 1, Nat.succ_lt_succ ht⟩)) := by
          ext ξ
          rw [mom_fedMVRStep_local hE g (η t) (β t) hsync]
          simp only [fedMVR_succ hE g η β x₀ ξ ht, iter_fedMVRStep_local hE g (η t) (β t) hsync]
        rw [hEq]
        exact hd
    · have hEq : ∀ ξ : SampleSpace T N (b * E) Ξ,
          fedMVR hE g η β x₀ ξ (t + 1) = fedMVR hE g η β x₀ ξ t := fun ξ ↦
        fedMVR_succ_of_not_lt hE g η β x₀ ξ ht
      simp_rw [hEq]
      exact ih

end FedMVRMeasurability

section SmoothnessRegularity

/-- Any measurable function on a probability space with a uniform norm bound is integrable. -/
theorem integrable_of_measurable_bounded {α W : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] {f : α → W} (hf : Measurable f) {C : ℝ}
    (hC : ∀ a, ‖f a‖ ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- An `L`-smooth objective `F` is continuous. -/
theorem continuous_of_isLSmooth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {L : ℝ} {F : V → ℝ} {gradF : V → V}
    (h : IsLSmooth L F gradF) : Continuous F :=
  continuous_iff_continuousAt.mpr fun x ↦ (h.hasGrad x).continuousAt

/-- The gradient `gradF` of an `L`-smooth function is continuous. -/
theorem continuous_grad_of_isLSmooth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {L : ℝ} {F : V → ℝ} {gradF : V → V}
    (h : IsLSmooth L F gradF) : Continuous gradF := by
  let β : NNReal := ⟨L, h.L_nonneg⟩
  have hβ : (β : ℝ) = L := rfl
  have hlip : LipschitzWith β gradF := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [dist_eq_norm, hβ] using h.grad_lip x y
  exact hlip.continuous

/-- An `L`-smooth function `F` satisfies `|F x - F 0| ≤ ‖gradF 0‖ ‖x‖ + 2 L ‖x‖^2`. -/
theorem abs_sub_le_of_isLSmooth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {L : ℝ} {F : V → ℝ} {gradF : V → V}
    (h : IsLSmooth L F gradF) (x : V) :
    |F x - F 0| ≤ ‖gradF 0‖ * ‖x‖ + 2 * L * ‖x‖ ^ 2 := by
  have h1 := descent_lemma_of_isLSmooth h 0 x
  have h2 := descent_lemma_of_isLSmooth h x 0
  have hlip := h.grad_lip x 0
  simp only [sub_zero, zero_sub, norm_neg] at h1 h2 hlip
  have hgx : ‖gradF x‖ ≤ ‖gradF 0‖ + L * ‖x‖ := by
    have := norm_sub_norm_le (gradF x) (gradF 0)
    linarith
  have hinner1 : ⟪gradF 0, x⟫ ≤ ‖gradF 0‖ * ‖x‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hinner2 : ⟪gradF x, -x⟫ ≤ (‖gradF 0‖ + L * ‖x‖) * ‖x‖ := by
    calc
      ⟪gradF x, -x⟫ ≤ |⟪gradF x, -x⟫| := le_abs_self _
      _ ≤ ‖gradF x‖ * ‖-x‖ := abs_real_inner_le_norm _ _
      _ = ‖gradF x‖ * ‖x‖ := by rw [norm_neg]
      _ ≤ (‖gradF 0‖ + L * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hgx (norm_nonneg x)
  rw [abs_le]
  constructor
  · nlinarith [h.L_nonneg, sq_nonneg ‖x‖]
  · nlinarith [h.L_nonneg, sq_nonneg ‖x‖]

end SmoothnessRegularity

end Papers.arxiv_2412_11660
