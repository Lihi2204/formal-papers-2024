module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Tornabene, Marco Veneroni,
   Giuseppe Savaré, "Generalized Wasserstein Barycenters", arXiv:2411.06838,
   https://arxiv.org/abs/2411.06838. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06838.WeakCompactness
import PaperLib.Probability.FunctionalLimit.SkorohodRepresentation
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Generalized Wasserstein Barycenters: Existence in Hilbert Spaces (Theorem 1.1-(i))

This module formalizes Section 4 of Tornabene, Veneroni, and Savaré,
*Generalized Wasserstein Barycenters* (`arXiv:2411.06838v2`), together with the strong-weak
stability of quadratic optimal couplings (Theorem 3.8 of Naldi–Savaré):
- `isOptimalCoupling_of_tendsto_strong_weak`: strong-weak limit points of quadratic optimal
  couplings are optimal;
- `tendsto_interactionTerm_of_tendsto_strong_weak` (Lemma 4.2, `lemma:Rcont`): continuity of the
  interaction term `interactionTerm ν μ` under strong `W₂` convergence in `ν` and weak `𝒫₂^w(H)`
  convergence in `μ`;
- `barycenterEnergy_le_liminf_of_tendsto_weakWassersteinTopology`: sequential lower
  semicontinuity of `barycenterEnergy lam` in `𝒫₂^w(H)`;
- `exists_minimizer_barycenterEnergy` (Theorem 1.1-(i), `th:newmain`): existence of a global
  minimizer of `barycenterEnergy lam` on `𝒫₂(H)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_06838

open scoped Papers.arxiv_2411_06838

private instance instFactOneLeTwoEx : Fact (1 ≤ (2 : ℝ≥0∞)) :=
  ⟨one_le_two⟩

section CouplingAndProjectionHelpers

private theorem integral_fst_norm_sq_of_coup {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    [OpensMeasurableSpace H] [SecondCountableTopology H]
    {ν μ : TauCeti.WassersteinSpace 2 H} {γ : Measure (H × H)}
    (hγ : TauCeti.IsCoupling γ ((ν : ProbabilityMeasure H) : Measure H)
      ((μ : ProbabilityMeasure H) : Measure H)) :
    ∫ z, ‖z.1‖ ^ 2 ∂γ = secondMomentSq ν := by
  rw [hγ.integral_comp_fst (f := fun x : H ↦ ‖x‖ ^ 2) (by fun_prop), secondMomentSq_def]

private theorem integral_snd_norm_sq_of_coup {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H]
    [OpensMeasurableSpace H] [SecondCountableTopology H]
    {ν μ : TauCeti.WassersteinSpace 2 H} {γ : Measure (H × H)}
    (hγ : TauCeti.IsCoupling γ ((ν : ProbabilityMeasure H) : Measure H)
      ((μ : ProbabilityMeasure H) : Measure H)) :
    ∫ z, ‖z.2‖ ^ 2 ∂γ = secondMomentSq μ := by
  rw [hγ.integral_comp_snd (f := fun y : H ↦ ‖y‖ ^ 2) (by fun_prop), secondMomentSq_def]

private theorem integral_neg_two_inner_eq_of_coup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {ν μ : TauCeti.WassersteinSpace 2 H} {γ : Measure (H × H)}
    (hγ : TauCeti.IsCoupling γ ((ν : ProbabilityMeasure H) : Measure H)
      ((μ : ProbabilityMeasure H) : Measure H)) :
    ∫ z, (-2 * ⟪z.1, z.2⟫) ∂γ =
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ - secondMomentSq ν - secondMomentSq μ := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hsub : Integrable (fun z : H × H ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment (hγ.fst_eq ▸ ν.hasFiniteMoment)
      (hγ.snd_eq ▸ μ.hasFiniteMoment)
  have h1 : Integrable (fun z : H × H ↦ ‖z.1‖ ^ 2) γ :=
    hγ.integrable_comp_fst (integrable_norm_sq ν)
  have h2 : Integrable (fun z : H × H ↦ ‖z.2‖ ^ 2) γ :=
    hγ.integrable_comp_snd (integrable_norm_sq μ)
  have hcongr :
      ∫ z, (-2 * ⟪z.1, z.2⟫) ∂γ =
        ∫ z, ((‖z.1 - z.2‖ ^ 2 - ‖z.1‖ ^ 2) - ‖z.2‖ ^ 2) ∂γ := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [norm_sub_sq_real]
    ring
  rw [hcongr, integral_sub (f := fun z ↦ ‖z.1 - z.2‖ ^ 2 - ‖z.1‖ ^ 2) (hsub.sub h1) h2,
    integral_sub (f := fun z ↦ ‖z.1 - z.2‖ ^ 2) hsub h1,
    integral_fst_norm_sq_of_coup hγ, integral_snd_norm_sq_of_coup hγ]

private theorem integral_abs_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable (fun ω ↦ f ω ^ 2) μ) (hg : Integrable (fun ω ↦ g ω ^ 2) μ)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ) :
    ∫ ω, |f ω * g ω| ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  set A : ℝ := ∫ ω, f ω ^ 2 ∂μ
  set B : ℝ := ∫ ω, g ω ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hint_prod : Integrable (fun ω ↦ |f ω * g ω|) μ := by
    refine (hf.add hg).mono' (continuous_abs.comp_aestronglyMeasurable (hfm.mul hgm))
      (.of_forall fun ω ↦ ?_)
    change ‖|f ω * g ω|‖ ≤ f ω ^ 2 + g ω ^ 2
    rw [Real.norm_eq_abs, abs_abs, abs_mul]
    nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
  rcases hA0.eq_or_lt with hAeq | hApos
  · have hfa : (fun ω ↦ f ω ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hf).1 hAeq.symm
    have hzero : (fun ω ↦ |f ω * g ω|) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hfa] with ω hω
      have hf0 : f ω = 0 := sq_eq_zero_iff.1 hω
      simp [hf0]
    rw [integral_congr_ae hzero, integral_zero, ← hAeq, Real.sqrt_zero, zero_mul]
  · rcases hB0.eq_or_lt with hBeq | hBpos
    · have hga : (fun ω ↦ g ω ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hg).1 hBeq.symm
      have hzero : (fun ω ↦ |f ω * g ω|) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hga] with ω hω
        have hg0 : g ω = 0 := sq_eq_zero_iff.1 hω
        simp [hg0]
      rw [integral_congr_ae hzero, integral_zero, ← hBeq, Real.sqrt_zero, mul_zero]
    · set a : ℝ := Real.sqrt A
      set b : ℝ := Real.sqrt B
      have ha : 0 < a := Real.sqrt_pos.2 hApos
      have hb : 0 < b := Real.sqrt_pos.2 hBpos
      have hpt (ω : Ω) : 2 * a * b * |f ω * g ω| ≤ b ^ 2 * f ω ^ 2 + a ^ 2 * g ω ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (b * |f ω| - a * |g ω|), sq_abs (f ω), sq_abs (g ω)]
      have hint_lhs : Integrable (fun ω ↦ 2 * a * b * |f ω * g ω|) μ :=
        hint_prod.const_mul (2 * a * b)
      have hint_rhs : Integrable (fun ω ↦ b ^ 2 * f ω ^ 2 + a ^ 2 * g ω ^ 2) μ :=
        (hf.const_mul (b ^ 2)).add (hg.const_mul (a ^ 2))
      have hint_le :
          ∫ ω, (2 * a * b * |f ω * g ω|) ∂μ ≤ ∫ ω, (b ^ 2 * f ω ^ 2 + a ^ 2 * g ω ^ 2) ∂μ :=
        integral_mono hint_lhs hint_rhs hpt
      rw [integral_const_mul, integral_add (hf.const_mul _) (hg.const_mul _),
        integral_const_mul, integral_const_mul] at hint_le
      have hsqa : a ^ 2 = A := Real.sq_sqrt hA0
      have hsqb : b ^ 2 = B := Real.sq_sqrt hB0
      have h1 : b ^ 2 * A + a ^ 2 * B = 2 * a ^ 2 * b ^ 2 := by
        rw [hsqa, hsqb]
        ring
      have hmul : 2 * a * b * ∫ ω, |f ω * g ω| ∂μ ≤ 2 * a * b * (a * b) := by
        linarith
      nlinarith [mul_pos ha hb]

private def hilbertProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w : Type*} (b : HilbertBasis w ℝ H) (s : Finset w) (x : H) : H :=
  ∑ i ∈ s, ⟪x, (b i : H)⟫ • (b i : H)

private def coordProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w : Type*} (b : HilbertBasis w ℝ H) (s : Finset w) (x : H) : EuclideanSpace ℝ s :=
  WithLp.toLp 2 (fun i : s ↦ ⟪x, (b i.1 : H)⟫)

private theorem continuous_hilbertProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w : Type*} (b : HilbertBasis w ℝ H) (s : Finset w) :
    Continuous (hilbertProj b s) := by
  classical
  change Continuous (fun x : H ↦ ∑ i ∈ s, ⟪x, (b i : H)⟫ • (b i : H))
  refine Finset.induction_on s continuous_const fun a s' ha ih ↦ ?_
  simp_rw [Finset.sum_insert ha]
  exact ((continuous_id.inner continuous_const).smul continuous_const).add ih

private theorem continuous_coordProj_weak {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {w : Type*} (b : HilbertBasis w ℝ H) (s : Finset w) :
    Continuous (fun z : WeakBilin (innerₗ H) ↦ coordProj b s ((toWeak H).symm z)) := by
  have hpi : Continuous (fun z : WeakBilin (innerₗ H) ↦ fun i : s ↦
      ⟪(toWeak H).symm z, (b i.1 : H)⟫) := by
    refine continuous_pi fun i ↦ ?_
    have heq : (fun z : WeakBilin (innerₗ H) ↦ ⟪(toWeak H).symm z, (b i.1 : H)⟫) =
        fun z ↦ innerₗ H z (b i.1 : H) := by
      ext z
      change innerₗ H ((toWeak H).symm z) (b i.1 : H) = innerₗ H z (b i.1 : H)
      rw [toWeak_symm_apply]
    rw [heq]
    exact WeakBilin.eval_continuous (innerₗ H) (b i.1 : H)
  exact Continuous.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : s ↦ ℝ)) hpi

private theorem continuous_coordProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w : Type*} (b : HilbertBasis w ℝ H) (s : Finset w) :
    Continuous (coordProj b s) := by
  have hcomp : coordProj b s = (fun z : WeakBilin (innerₗ H) ↦
      coordProj b s ((toWeak H).symm z)) ∘ toWeak H := by
    ext x i
    change ⟪x, (b i.1 : H)⟫ = ⟪(toWeak H).symm (toWeak H x), (b i.1 : H)⟫
    rw [LinearEquiv.symm_apply_apply]
  rw [hcomp]
  exact (continuous_coordProj_weak b s).comp continuous_toWeak

private theorem norm_hilbertProj_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w : Type*} (b : HilbertBasis w ℝ H) (s : Finset w) (x : H) :
    ‖hilbertProj b s x‖ ^ 2 = ∑ i ∈ s, ⟪x, (b i : H)⟫ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq]; nth_rw 1 [hilbertProj]; rw [sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, hilbertProj, inner_sum]
  have hsum : (∑ j ∈ s, ⟪(b i : H), ⟪x, (b j : H)⟫ • (b j : H)⟫) = ⟪x, (b i : H)⟫ := by
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    · intro j _ hji; rw [inner_smul_right, b.orthonormal.2 (Ne.symm hji), mul_zero]
    · intro hnot; exact absurd hi hnot
  rw [hsum, sq]

private theorem norm_sub_hilbertProj_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w : Type*} (b : HilbertBasis w ℝ H) (s : Finset w) (x : H) :
    ‖x - hilbertProj b s x‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ⟪x, (b i : H)⟫ ^ 2 := by
  classical
  have hinner1 : ⟪x, hilbertProj b s x⟫ = ∑ i ∈ s, ⟪x, (b i : H)⟫ ^ 2 := by
    rw [hilbertProj, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, sq]
  rw [norm_sub_sq_real, hinner1, norm_hilbertProj_sq]
  ring

private theorem inner_hilbertProj_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w : Type*} (b : HilbertBasis w ℝ H) (s : Finset w) (x y₁ y₂ : H) :
    ⟪hilbertProj b s x, y₁ - y₂⟫ = ⟪coordProj b s x, coordProj b s y₁ - coordProj b s y₂⟫ := by
  rw [hilbertProj, sum_inner, PiLp.inner_apply]
  have h1 : (∑ i ∈ s, ⟪⟪x, (b i : H)⟫ • (b i : H), y₁ - y₂⟫) =
      ∑ i : s, ⟪x, (b i.1 : H)⟫ * (⟪y₁, (b i.1 : H)⟫ - ⟪y₂, (b i.1 : H)⟫) := by
    rw [← Finset.sum_coe_sort s (fun i ↦ ⟪⟪x, (b i : H)⟫ • (b i : H), y₁ - y₂⟫)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right,
      real_inner_comm (b i.1 : H) y₁, real_inner_comm (b i.1 : H) y₂]
  have h2 : (∑ i : s, ⟪coordProj b s x i, (coordProj b s y₁ - coordProj b s y₂) i⟫) =
      ∑ i : s, ⟪x, (b i.1 : H)⟫ * (⟪y₁, (b i.1 : H)⟫ - ⟪y₂, (b i.1 : H)⟫) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪⟪x, (b i.1 : H)⟫, ⟪y₁, (b i.1 : H)⟫ - ⟪y₂, (b i.1 : H)⟫⟫ = _
    rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  exact h1.trans h2.symm

private theorem hilbertBasis_countable_exhaustion.{u} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] :
    ∃ (w : Type u) (b : HilbertBasis w ℝ H) (S : ℕ → Finset w),
      Monotone S ∧
      (∀ (s : Finset w) (x : H), ∑ i ∈ s, ⟪x, (b i : H)⟫ ^ 2 ≤ ‖x‖ ^ 2) ∧
      (∀ x : H, Tendsto (fun N ↦ ∑ i ∈ S N, ⟪x, (b i : H)⟫ ^ 2) atTop (𝓝 (‖x‖ ^ 2))) := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  have hcount : Countable w := by
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
    let hex (i : w) := hd.exists_mem_open Metric.isOpen_ball
      ⟨(b i : H), Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
    let pick : w → ℕ := fun i ↦ Nat.find (hex i)
    refine Function.Injective.countable (f := pick) fun i j hij ↦ ?_
    by_contra hne
    have hi : d (pick j) ∈ Metric.ball (b i : H) (1 / 2) := hij ▸ Nat.find_spec (hex i)
    have hj : d (pick j) ∈ Metric.ball (b j : H) (1 / 2) := Nat.find_spec (hex j)
    rw [Metric.mem_ball, dist_eq_norm] at hi hj
    have horth : ‖(b i : H) - (b j : H)‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hne]; norm_num
    have hlt : ‖(b i : H) - (b j : H)‖ < 1 := by
      calc ‖(b i : H) - (b j : H)‖
          ≤ ‖(b i : H) - d (pick j)‖ + ‖d (pick j) - (b j : H)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖d (pick j) - (b i : H)‖ + ‖d (pick j) - (b j : H)‖ := by rw [norm_sub_rev]
        _ < 1 / 2 + 1 / 2 := add_lt_add hi hj
        _ = 1 := by norm_num
    have hlt2 : ‖(b i : H) - (b j : H)‖ ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
    linarith
  let _ : Encodable w := Encodable.ofCountable w
  let S : ℕ → Finset w := fun N ↦
    (Finset.range (N + 1)).biUnion fun k ↦ (Encodable.decode (α := w) k).toFinset
  have hS_mono : Monotone S := fun a b hab ↦
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.succ_le_succ hab))
  have hhasSum (y : H) : HasSum (fun i : w ↦ ⟪y, (b i : H)⟫ ^ 2) (‖y‖ ^ 2) := by
    have h1 := b.hasSum_inner_mul_inner y y
    have heq : (fun i : w ↦ ⟪y, (b i : H)⟫ * ⟪(b i : H), y⟫) = fun i : w ↦ ⟪y, (b i : H)⟫ ^ 2 := by
      ext i; rw [real_inner_comm (b i : H) y, sq]
    rwa [heq, real_inner_self_eq_norm_sq] at h1
  have hsum_le (s : Finset w) (y : H) : ∑ i ∈ s, ⟪y, (b i : H)⟫ ^ 2 ≤ ‖y‖ ^ 2 :=
    sum_le_hasSum s (fun _ _ ↦ sq_nonneg _) (hhasSum y)
  have hsum_tendsto (y : H) :
      Tendsto (fun N ↦ ∑ i ∈ S N, ⟪y, (b i : H)⟫ ^ 2) atTop (𝓝 (‖y‖ ^ 2)) := by
    have hsum := hhasSum y
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_nhds] at hsum
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hsum ε hε)
    rw [eventually_atTop]; refine ⟨t₀.sup Encodable.encode, fun N hN ↦ ?_⟩
    have hsub : t₀ ⊆ S N := fun i hi ↦ Finset.mem_biUnion.2
      ⟨Encodable.encode i, Finset.mem_range.2 (Nat.lt_succ_of_le ((Finset.le_sup hi).trans hN)),
        by simp [Encodable.encodek]⟩
    have h1 := ht₀ (S N) hsub
    rw [Real.dist_eq, abs_sub_lt_iff] at h1 ⊢
    exact ⟨by linarith [hsum_le (S N) y], by linarith [h1.2]⟩
  exact ⟨w, b, S, hS_mono, hsum_le, hsum_tendsto⟩

private theorem tendsto_measureReal_dist_gt_of_ae_tendsto {Ω E : Type*}
    [MeasurableSpace Ω] {I : Measure Ω} [IsFiniteMeasure I]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ξ : ℕ → Ω → E} {ξ₀ : Ω → E} (hξ : ∀ n, Measurable (ξ n)) (hξ₀ : Measurable ξ₀)
    (hae : ∀ᵐ t ∂I, Tendsto (fun n ↦ ξ n t) atTop (𝓝 (ξ₀ t))) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ I.real {t : Ω | δ < dist (ξ₀ t) (ξ n t)}) atTop (𝓝 0) := by
  have hA_meas : MeasurableSet {p : E × E | δ < dist p.1 p.2} :=
    (isOpen_lt continuous_const (continuous_fst.dist continuous_snd)).measurableSet
  have hreal_eq (n : ℕ) :
      I.real {t : Ω | δ < dist (ξ₀ t) (ξ n t)} =
        ∫ t, (if δ < dist (ξ₀ t) (ξ n t) then (1 : ℝ) else 0) ∂I := by
    have hpre : MeasurableSet {t : Ω | δ < dist (ξ₀ t) (ξ n t)} :=
      hA_meas.preimage (hξ₀.prodMk (hξ n))
    rw [← integral_indicator_one hpre]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : δ < dist (ξ₀ t) (ξ n t) <;> simp [ht]
  simp_rw [hreal_eq]
  have hlim_zero :
      Tendsto (fun n ↦ ∫ t, (if δ < dist (ξ₀ t) (ξ n t) then (1 : ℝ) else 0) ∂I) atTop
        (𝓝 (∫ _ : Ω, (0 : ℝ) ∂I)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (Measurable.ite (hA_meas.preimage (hξ₀.prodMk (hξ n)))
        measurable_const measurable_const).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun t ↦ by split_ifs <;> norm_num) ?_
    filter_upwards [hae] with t ht
    have hdist_lim : Tendsto (fun n ↦ dist (ξ₀ t) (ξ n t)) atTop (𝓝 0) := by
      simpa only [dist_self] using (tendsto_const_nhds (x := ξ₀ t)).dist ht
    have hev : ∀ᶠ n in atTop, ¬ (δ < dist (ξ₀ t) (ξ n t)) :=
      (hdist_lim.eventually (gt_mem_nhds hδ)).mono fun n hn ↦ not_lt.2 hn.le
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by simp [hn])
  simpa using hlim_zero

private theorem exists_skorohod_proj_coupling_step {H E : Type*}
    [MeasurableSpace H] [StandardBorelSpace H] [MeasurableSpace E] [StandardBorelSpace E]
    (μ ν : Measure H) [IsProbabilityMeasure ν]
    (π_s : H → E) (hπ_meas : Measurable π_s)
    (β : Measure (E × E)) [IsProbabilityMeasure β]
    (hβ_fst : β.fst = μ.map π_s) (hβ_snd : β.snd = ν.map π_s) :
    ∃ τ : Measure (H × H),
      TauCeti.IsCoupling τ μ ν ∧
      τ.map (fun q : H × H ↦ (π_s q.1, π_s q.2)) = β := by
  let α_m : Measure (H × E) := μ.map (fun y ↦ (y, π_s y))
  let ω : Measure (E × H) := ν.map (fun y' ↦ (π_s y', y'))
  have hα_fst : α_m.fst = μ := by
    dsimp [α_m]; rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
    exact Measure.map_id
  have hα_snd : α_m.snd = μ.map π_s := by
    dsimp [α_m]; rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]; rfl
  have hω_fst : ω.fst = ν.map π_s := by
    dsimp [ω]; rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]; rfl
  have hω_snd : ω.snd = ν := by
    dsimp [ω]; rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
    exact Measure.map_id
  have hω_prob : IsProbabilityMeasure ω := ⟨by
    dsimp [ω]
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  obtain ⟨ρ, hρ₁, hρ₂⟩ :=
    MeasureTheory.Measure.exists_glue_of_standardBorel_right α_m β (hα_snd.trans hβ_fst.symm)
  let σ : Measure (H × E) := ρ.map (Prod.map id Prod.snd)
  have hσ_fst : σ.fst = μ := by rw [MeasureTheory.Measure.fst_map_prodMap_id_snd hρ₁, hα_fst]
  have hσ_snd : σ.snd = ω.fst := by
    rw [MeasureTheory.Measure.snd_map_prodMap_id_snd hρ₂, hβ_snd, hω_fst]
  obtain ⟨Γ, hΓ₁, hΓ₂⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right σ ω hσ_snd
  let τ : Measure (H × H) := Γ.map (Prod.map id Prod.snd)
  refine ⟨τ, ⟨?_, ?_⟩, ?_⟩
  · rw [MeasureTheory.Measure.fst_map_prodMap_id_snd hΓ₁, hσ_fst]
  · rw [MeasureTheory.Measure.snd_map_prodMap_id_snd hΓ₂, hω_snd]
  · have hρ_ae : (fun p : H × E × E ↦ (π_s p.1, p.2.2)) =ᵐ[ρ] Prod.snd := by
      have hdiag_α : ∀ᵐ q ∂α_m, π_s q.1 = q.2 := by
        have hmeas_ne : MeasurableSet {q : H × E | ¬ (π_s q.1 = q.2)} :=
          (measurableSet_eq_fun (hπ_meas.comp measurable_fst) measurable_snd).compl
        rw [ae_iff]; dsimp [α_m]; rw [Measure.map_apply (by fun_prop) hmeas_ne]; simp
      have hae_p : ∀ᵐ p ∂ρ, π_s p.1 = p.2.1 := by
        rw [← hρ₁] at hdiag_α
        exact ae_of_ae_map (measurable_id.prodMap measurable_fst).aemeasurable hdiag_α
      filter_upwards [hae_p] with p hp; ext <;> simp [hp]
    have hΓ_ae :
        (fun w : H × E × H ↦ (π_s w.1, π_s w.2.2)) =ᵐ[Γ]
          fun w : H × E × H ↦ (π_s w.1, w.2.1) := by
      have hdiag_ω : ∀ᵐ q ∂ω, q.1 = π_s q.2 := by
        have hmeas_ne : MeasurableSet {q : E × H | ¬ (q.1 = π_s q.2)} :=
          (measurableSet_eq_fun measurable_fst (hπ_meas.comp measurable_snd)).compl
        rw [ae_iff]; dsimp [ω]; rw [Measure.map_apply (by fun_prop) hmeas_ne]; simp
      have hae_w : ∀ᵐ w ∂Γ, w.2.1 = π_s w.2.2 := by
        rw [← hΓ₂] at hdiag_ω; exact ae_of_ae_map measurable_snd.aemeasurable hdiag_ω
      filter_upwards [hae_w] with w hw; ext <;> simp [hw]
    have hmap_π : Measurable (fun q : H × H ↦ (π_s q.1, π_s q.2)) :=
      (hπ_meas.comp measurable_fst).prodMk (hπ_meas.comp measurable_snd)
    have hmap_π1 : Measurable (fun q : H × E ↦ (π_s q.1, q.2)) :=
      (hπ_meas.comp measurable_fst).prodMk measurable_snd
    calc τ.map (fun q : H × H ↦ (π_s q.1, π_s q.2))
        = Γ.map (fun w : H × E × H ↦ (π_s w.1, π_s w.2.2)) := by
            dsimp [τ]; rw [Measure.map_map hmap_π (measurable_id.prodMap measurable_snd)]; rfl
      _ = Γ.map (fun w : H × E × H ↦ (π_s w.1, w.2.1)) := Measure.map_congr hΓ_ae
      _ = σ.map (fun q : H × E ↦ (π_s q.1, q.2)) := by
            rw [← hΓ₁, Measure.map_map hmap_π1 (measurable_id.prodMap measurable_fst)]; rfl
      _ = ρ.map (fun p : H × E × E ↦ (π_s p.1, p.2.2)) := by
            dsimp [σ]; rw [Measure.map_map hmap_π1 (measurable_id.prodMap measurable_snd)]; rfl
      _ = ρ.map Prod.snd := Measure.map_congr hρ_ae
      _ = β := hρ₂

private theorem exists_skorohod_proj_coupling {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {μs : ℕ → TauCeti.WassersteinSpace 2 H} {μ : TauCeti.WassersteinSpace 2 H}
    (hμ : Tendsto (fun n ↦ toWeakProbabilityMeasure (μs n)) atTop
      (𝓝 (toWeakProbabilityMeasure μ)))
    {w : Type*} (b : HilbertBasis w ℝ H) (s : Finset w) :
    ∃ τ : ℕ → Measure (H × H),
      (∀ n, TauCeti.IsCoupling (τ n) ((μ : ProbabilityMeasure H) : Measure H)
        ((μs n : ProbabilityMeasure H) : Measure H)) ∧
      (∀ δ > 0, Tendsto (fun n ↦ (τ n).real {q : H × H |
        δ < dist (coordProj b s q.1) (coordProj b s q.2)}) atTop (𝓝 0)) := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let π_s : H → EuclideanSpace ℝ s := coordProj b s
  let π_w : WeakBilin (innerₗ H) → EuclideanSpace ℝ s := fun z ↦ π_s ((toWeak H).symm z)
  have hπ_s_cont : Continuous π_s := continuous_coordProj b s
  have hπ_w_cont : Continuous π_w := continuous_coordProj_weak b s
  have hπ_comp : π_w ∘ toWeak H = π_s := by
    ext x i; change ⟪(toWeak H).symm (toWeak H x), (b i.1 : H)⟫ = ⟪x, (b i.1 : H)⟫
    rw [LinearEquiv.symm_apply_apply]
  let ηs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ s) :=
    fun n ↦ (toWeakProbabilityMeasure (μs n)).map π_w
  let η : ProbabilityMeasure (EuclideanSpace ℝ s) := (toWeakProbabilityMeasure μ).map π_w
  have hη_lim : Tendsto ηs atTop (𝓝 η) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hπ_w_cont
  have hηs_eq (n : ℕ) : (ηs n : Measure (EuclideanSpace ℝ s)) =
      ((μs n : ProbabilityMeasure H) : Measure H).map π_s := by
    change ((toWeakProbabilityMeasure (μs n)).map π_w : Measure (EuclideanSpace ℝ s)) = _
    rw [ProbabilityMeasure.toMeasure_map, toWeakProbabilityMeasure_def,
      Measure.map_map hπ_w_cont.measurable measurable_toWeak, hπ_comp]
  have hη_eq :
      (η : Measure (EuclideanSpace ℝ s)) = ((μ : ProbabilityMeasure H) : Measure H).map π_s := by
    change ((toWeakProbabilityMeasure μ).map π_w : Measure (EuclideanSpace ℝ s)) = _
    rw [ProbabilityMeasure.toMeasure_map, toWeakProbabilityMeasure_def,
      Measure.map_map hπ_w_cont.measurable measurable_toWeak, hπ_comp]
  obtain ⟨ξ, ξ₀, hξ_meas, hξ₀_meas, hξ_law, hξ₀_law, hξ_ae⟩ :=
    MeasureTheory.exists_skorohodRepresentation_unitInterval ηs η hη_lim
  let I : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hI_prob : IsProbabilityMeasure I :=
    ⟨by dsimp [I]; rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hstep (n : ℕ) :
      ∃ τn : Measure (H × H),
        TauCeti.IsCoupling τn ((μ : ProbabilityMeasure H) : Measure H)
          ((μs n : ProbabilityMeasure H) : Measure H) ∧
        τn.map (fun q : H × H ↦ (π_s q.1, π_s q.2)) = I.map (fun t ↦ (ξ₀ t, ξ n t)) := by
    let β_n : Measure (EuclideanSpace ℝ s × EuclideanSpace ℝ s) :=
      I.map (fun t ↦ (ξ₀ t, ξ n t))
    have hβ_prob : IsProbabilityMeasure β_n := ⟨by
      dsimp [β_n]
      rw [Measure.map_apply (hξ₀_meas.prodMk (hξ_meas n)) MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
    have hβ_fst : β_n.fst = ((μ : ProbabilityMeasure H) : Measure H).map π_s := by
      dsimp [β_n]; rw [Measure.fst, Measure.map_map measurable_fst (hξ₀_meas.prodMk (hξ_meas n))]
      exact hξ₀_law.trans hη_eq
    have hβ_snd : β_n.snd = ((μs n : ProbabilityMeasure H) : Measure H).map π_s := by
      dsimp [β_n]; rw [Measure.snd, Measure.map_map measurable_snd (hξ₀_meas.prodMk (hξ_meas n))]
      exact (hξ_law n).trans (hηs_eq n)
    exact exists_skorohod_proj_coupling_step ((μ : ProbabilityMeasure H) : Measure H)
      ((μs n : ProbabilityMeasure H) : Measure H) π_s hπ_s_cont.measurable β_n hβ_fst hβ_snd
  choose τ hτ_coup hτ_law using hstep
  refine ⟨τ, hτ_coup, fun δ hδ ↦ ?_⟩
  let A : Set (EuclideanSpace ℝ s × EuclideanSpace ℝ s) := {p | δ < dist p.1 p.2}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt continuous_const (continuous_fst.dist continuous_snd)).measurableSet
  have hmap_π : Measurable (fun q : H × H ↦ (π_s q.1, π_s q.2)) :=
    (hπ_s_cont.comp continuous_fst).measurable.prodMk (hπ_s_cont.comp continuous_snd).measurable
  have hreal_eq (n : ℕ) :
      (τ n).real {q : H × H | δ < dist (coordProj b s q.1) (coordProj b s q.2)} =
        I.real {t : ℝ | δ < dist (ξ₀ t) (ξ n t)} := by
    have h1 : (τ n) {q : H × H | δ < dist (π_s q.1) (π_s q.2)} =
        (τ n).map (fun q : H × H ↦ (π_s q.1, π_s q.2)) A :=
      (Measure.map_apply hmap_π hA_meas).symm
    have h2 : I {t : ℝ | δ < dist (ξ₀ t) (ξ n t)} = (I.map (fun t ↦ (ξ₀ t, ξ n t))) A :=
      (Measure.map_apply (hξ₀_meas.prodMk (hξ_meas n)) hA_meas).symm
    rw [Measure.real, Measure.real]
    change (ENNReal.toReal ((τ n) {q : H × H | δ < dist (π_s q.1) (π_s q.2)})) = _
    rw [h1, hτ_law n, ← h2]
  simp_rw [hreal_eq]
  exact tendsto_measureReal_dist_gt_of_ae_tendsto hξ_meas hξ₀_meas hξ_ae hδ

private theorem exists_fourMarginal_coupling {H : Type*} [MeasurableSpace H] [StandardBorelSpace H]
    {ν₁ ν₂ μ₁ μ₂ : Measure H} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    [IsProbabilityMeasure μ₁]
    {σ γ₀ τ : Measure (H × H)}
    (hσ : TauCeti.IsCoupling σ ν₁ ν₂) (hγ₀ : TauCeti.IsCoupling γ₀ ν₂ μ₁)
    (hτ : TauCeti.IsCoupling τ μ₁ μ₂) :
    ∃ G : Measure ((H × H) × (H × H)),
      IsProbabilityMeasure G ∧
      G.fst = σ ∧
      G.snd = τ ∧
      G.map (fun w : (H × H) × (H × H) ↦ (w.1.2, w.2.1)) = γ₀ ∧
      TauCeti.IsCoupling (G.map (fun w : (H × H) × (H × H) ↦ (w.1.1, w.2.2))) ν₁ μ₂ := by
  have : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  have : IsProbabilityMeasure γ₀ := hγ₀.isProbabilityMeasure
  have : IsProbabilityMeasure τ := hτ.isProbabilityMeasure
  obtain ⟨P, hP₁, hP₂⟩ :=
    MeasureTheory.Measure.exists_glue_of_standardBorel_right σ γ₀ (hσ.snd_eq.trans hγ₀.fst_eq.symm)
  let Q : Measure ((H × H) × H) := P.map MeasurableEquiv.prodAssoc.symm
  have hQ_fst : Q.fst = σ := by
    have h : (Prod.fst ∘ ⇑(MeasurableEquiv.prodAssoc (α := H) (β := H) (γ := H)).symm) =
        Prod.map id Prod.fst := rfl
    dsimp [Q]
    rw [Measure.fst, Measure.map_map measurable_fst MeasurableEquiv.prodAssoc.symm.measurable,
      h, hP₁]
  have hQ_snd : Q.snd = τ.fst := by
    have h : (Prod.snd ∘ ⇑(MeasurableEquiv.prodAssoc (α := H) (β := H) (γ := H)).symm) =
        Prod.snd ∘ Prod.snd := rfl
    dsimp [Q]
    rw [Measure.snd, Measure.map_map measurable_snd MeasurableEquiv.prodAssoc.symm.measurable, h,
      ← Measure.map_map measurable_snd measurable_snd]
    change P.snd.snd = τ.fst
    rw [hP₂, hγ₀.snd_eq, hτ.fst_eq]
  obtain ⟨G, hG₁, hG₂⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right Q τ hQ_snd
  have hG_prob : IsProbabilityMeasure G := ⟨by rw [← Measure.snd_univ, hG₂, measure_univ]⟩
  have hG_fst : G.fst = σ := by
    have h : (Prod.fst : (H × H) × (H × H) → H × H) = Prod.fst ∘ Prod.map id Prod.fst := rfl
    rw [Measure.fst, h, ← Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst),
      hG₁, ← Measure.fst, hQ_fst]
  have hG_mid : G.map (fun w : (H × H) × (H × H) ↦ (w.1.2, w.2.1)) = γ₀ := by
    have h1 : (fun w : (H × H) × (H × H) ↦ (w.1.2, w.2.1)) =
        (fun q : (H × H) × H ↦ (q.1.2, q.2)) ∘ Prod.map id Prod.fst := rfl
    have h2 : (fun q : (H × H) × H ↦ (q.1.2, q.2)) ∘
        ⇑(MeasurableEquiv.prodAssoc (α := H) (β := H) (γ := H)).symm = Prod.snd := rfl
    rw [h1, ← Measure.map_map (by fun_prop) (measurable_id.prodMap measurable_fst), hG₁]
    dsimp [Q]
    rw [Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.symm.measurable, h2,
      ← Measure.snd, hP₂]
  refine ⟨G, hG_prob, hG_fst, hG₂, hG_mid, ⟨?_, ?_⟩⟩
  · have h : (Prod.fst ∘ fun w : (H × H) × (H × H) ↦ (w.1.1, w.2.2)) = Prod.fst ∘ Prod.fst := rfl
    rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop), h,
      ← Measure.map_map measurable_fst measurable_fst]
    change G.fst.fst = ν₁
    rw [hG_fst, hσ.fst_eq]
  · have h : (Prod.snd ∘ fun w : (H × H) × (H × H) ↦ (w.1.1, w.2.2)) = Prod.snd ∘ Prod.snd := rfl
    rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop), h,
      ← Measure.map_map measurable_snd measurable_snd]
    change G.snd.snd = μ₂
    rw [hG₂, hτ.snd_eq]

private theorem integrable_norm_sq_of_map {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [MeasurableSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H]
    {G : Measure Ω} {f : Ω → H} (hf : Measurable f) {η : TauCeti.WassersteinSpace 2 H}
    (hmap : G.map f = ((η : ProbabilityMeasure H) : Measure H)) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) G ∧ ∫ ω, ‖f ω‖ ^ 2 ∂G = secondMomentSq η := by
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ 2) G := by
    have h := (integrable_map_measure (μ := G) (g := fun x : H ↦ ‖x‖ ^ 2) (f := f)
      (by fun_prop) hf.aemeasurable).1
    rw [hmap] at h
    exact h (integrable_norm_sq η)
  have heq : ∫ ω, ‖f ω‖ ^ 2 ∂G = secondMomentSq η := by
    have h := integral_map (μ := G) (φ := f) (f := fun x : H ↦ ‖x‖ ^ 2)
      hf.aemeasurable (by fun_prop)
    rw [hmap, ← secondMomentSq_def] at h
    exact h.symm
  exact ⟨hint, heq⟩

private theorem integrable_inner_of_norm_sq {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : Measure Ω} {f g : Ω → H}
    (hf_meas : AEStronglyMeasurable f G) (hg_meas : AEStronglyMeasurable g G)
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2) G) (hg : Integrable (fun ω ↦ ‖g ω‖ ^ 2) G) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) G := by
  refine (hf.add hg).mono' (hf_meas.inner hg_meas) (.of_forall fun ω ↦ ?_)
  change |⟪f ω, g ω⟫| ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2
  have hcs := abs_real_inner_le_norm (f ω) (g ω)
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]

private theorem integral_neg_two_inner_abs_le_sqrt_mul_sqrt {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : Measure Ω} {f g : Ω → H}
    (hf_meas : AEStronglyMeasurable f G) (hg_meas : AEStronglyMeasurable g G)
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2) G) (hg : Integrable (fun ω ↦ ‖g ω‖ ^ 2) G) :
    |∫ ω, (-2 * ⟪f ω, g ω⟫) ∂G| ≤
      2 * Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂G) * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂G) := by
  have hint := (integrable_inner_of_norm_sq hf_meas hg_meas hf hg).const_mul (-2 : ℝ)
  have hint_abs : Integrable (fun ω ↦ 2 * (‖f ω‖ * ‖g ω‖)) G := by
    refine ((hf.add hg).const_mul 2).mono' ((hf_meas.norm.mul hg_meas.norm).const_mul 2)
      (.of_forall fun ω ↦ ?_)
    change |2 * (‖f ω‖ * ‖g ω‖)| ≤ 2 * (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2)
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]
  have hcs :
      |∫ ω, (-2 * ⟪f ω, g ω⟫) ∂G| ≤ ∫ ω, 2 * |‖f ω‖ * ‖g ω‖| ∂G := by
    calc |∫ ω, (-2 * ⟪f ω, g ω⟫) ∂G|
        ≤ ∫ ω, ‖-2 * ⟪f ω, g ω⟫‖ ∂G := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ -2 * ⟪f ω, g ω⟫)
      _ ≤ ∫ ω, 2 * |‖f ω‖ * ‖g ω‖| ∂G := by
          refine integral_mono hint.norm (hint_abs.congr (.of_forall fun ω ↦ by
            simp [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])) fun ω ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_neg, Nat.abs_ofNat,
            abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
  have hcs2 := integral_abs_mul_le_sqrt_mul_sqrt (μ := G)
    (f := fun ω ↦ ‖f ω‖) (g := fun ω ↦ ‖g ω‖) hf hg hf_meas.norm hg_meas.norm
  have hmul_eq : ∫ ω, 2 * |‖f ω‖ * ‖g ω‖| ∂G = 2 * ∫ ω, |‖f ω‖ * ‖g ω‖| ∂G :=
    integral_const_mul _ _
  linarith

private theorem term3_bound_fourMarginal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {w : Type*} (b : HilbertBasis w ℝ H) (s : Finset w)
    (hsum_le : ∀ x : H, ∑ i ∈ s, ⟪x, (b i : H)⟫ ^ 2 ≤ ‖x‖ ^ 2)
    {ν₂ : TauCeti.WassersteinSpace 2 H}
    {τ : Measure (H × H)} {G : Measure ((H × H) × (H × H))} [IsProbabilityMeasure G]
    (hG_ν₂ : G.map (fun q : (H × H) × (H × H) ↦ q.1.2) = ((ν₂ : ProbabilityMeasure H) : Measure H))
    (hG_snd : G.snd = τ)
    (hdiff_int : Integrable (fun q : (H × H) × (H × H) ↦ ‖q.2.2 - q.2.1‖ ^ 2) G)
    {M₂ R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hdiff_le : ∫ q, ‖q.2.2 - q.2.1‖ ^ 2 ∂G ≤ 4 * M₂) :
    |∫ q, (-2 * ⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫) ∂G| ≤
      4 * Real.sqrt M₂ * Real.sqrt
        (∫ x in {x : H | R < ‖x‖}, ‖x‖ ^ 2 ∂((ν₂ : ProbabilityMeasure H) : Measure H)) +
      4 * R * Real.sqrt M₂ * Real.sqrt
        (τ.real {p : H × H | δ < dist (coordProj b s p.1) (coordProj b s p.2)}) +
      2 * R * δ := by
  have hproj_norm_le (x : H) : ‖hilbertProj b s x‖ ≤ ‖x‖ := by
    have hsq : ‖hilbertProj b s x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [norm_hilbertProj_sq b s x]; exact hsum_le x
    nlinarith [norm_nonneg (hilbertProj b s x), norm_nonneg x]
  have hcoord_norm_le (x : H) : ‖coordProj b s x‖ ≤ ‖x‖ := by
    have hsq : ‖coordProj b s x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hsum : (∑ i : s, ‖coordProj b s x i‖ ^ 2) = ∑ i ∈ s, ⟪x, (b i : H)⟫ ^ 2 := by
        change (∑ i : s, ‖⟪x, (b i.1 : H)⟫‖ ^ 2) = _
        simp_rw [Real.norm_eq_abs, sq_abs]
        exact Finset.sum_coe_sort s (fun i ↦ ⟪x, (b i : H)⟫ ^ 2)
      rw [hsum]; exact hsum_le x
    nlinarith [norm_nonneg (coordProj b s x), norm_nonneg x]
  have hν₂_sq := integrable_norm_sq_of_map (f := fun q : (H × H) × (H × H) ↦ q.1.2)
    (by fun_prop) hG_ν₂
  have hproj_cont : Continuous (fun q : (H × H) × (H × H) ↦ hilbertProj b s q.1.2) :=
    (continuous_hilbertProj b s).comp (continuous_snd.comp continuous_fst)
  have hproj_sq_int : Integrable (fun q : (H × H) × (H × H) ↦ ‖hilbertProj b s q.1.2‖ ^ 2) G := by
    refine hν₂_sq.1.mono' (hproj_cont.norm.pow 2).aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hproj_norm_le q.1.2) 2
  have hdiff_cont : Continuous (fun q : (H × H) × (H × H) ↦ q.2.2 - q.2.1) := by fun_prop
  have hint_integrand :
      Integrable (fun q : (H × H) × (H × H) ↦ |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫|) G :=
    (integrable_inner_of_norm_sq hproj_cont.aestronglyMeasurable hdiff_cont.aestronglyMeasurable
      hproj_sq_int hdiff_int).abs
  have hsqrt_diff : Real.sqrt (∫ q, ‖q.2.2 - q.2.1‖ ^ 2 ∂G) ≤ 2 * Real.sqrt M₂ := by
    calc Real.sqrt (∫ q, ‖q.2.2 - q.2.1‖ ^ 2 ∂G)
        ≤ Real.sqrt (4 * M₂) := Real.sqrt_le_sqrt hdiff_le
      _ = 2 * Real.sqrt M₂ := by
          rw [show (4 : ℝ) * M₂ = 2 ^ 2 * M₂ by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]
  let A₁ : Set ((H × H) × (H × H)) := {q | R < ‖q.1.2‖}
  let A₂ : Set ((H × H) × (H × H)) :=
    {q | ‖q.1.2‖ ≤ R ∧ δ < dist (coordProj b s q.2.1) (coordProj b s q.2.2)}
  let A₃ : Set ((H × H) × (H × H)) :=
    {q | ‖q.1.2‖ ≤ R ∧ dist (coordProj b s q.2.1) (coordProj b s q.2.2) ≤ δ}
  have hA₁_meas : MeasurableSet A₁ :=
    (isOpen_lt continuous_const (continuous_snd.comp continuous_fst).norm).measurableSet
  have hcd_cont : Continuous (fun q : (H × H) × (H × H) ↦
      dist (coordProj b s q.2.1) (coordProj b s q.2.2)) :=
    ((continuous_coordProj b s).comp (continuous_fst.comp continuous_snd)).dist
      ((continuous_coordProj b s).comp (continuous_snd.comp continuous_snd))
  have hA₂_meas : MeasurableSet A₂ :=
    (isClosed_le (continuous_snd.comp continuous_fst).norm continuous_const).measurableSet.inter
      (isOpen_lt continuous_const hcd_cont).measurableSet
  have hA₃_meas : MeasurableSet A₃ :=
    (isClosed_le (continuous_snd.comp continuous_fst).norm continuous_const).measurableSet.inter
      (isClosed_le hcd_cont continuous_const).measurableSet
  have hsplit_int :
      ∫ q, |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫| ∂G =
        (∫ q in A₁, |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫| ∂G) +
          (∫ q in A₁ᶜ, |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫| ∂G) :=
    (integral_add_compl hA₁_meas hint_integrand).symm
  have hA₁c_eq : A₁ᶜ = A₂ ∪ A₃ := by
    ext q; simp only [A₁, A₂, A₃, mem_compl_iff, mem_ofPred_eq, not_lt, mem_union]
    constructor
    · intro hq
      rcases le_or_gt (dist (coordProj b s q.2.1) (coordProj b s q.2.2)) δ with h | h
      · exact Or.inr ⟨hq, h⟩
      · exact Or.inl ⟨hq, h⟩
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
  have hdisj : Disjoint A₂ A₃ := Set.disjoint_left.2 fun _ h2 h3 ↦ not_lt.2 h3.2 h2.2
  have hsplit_compl :
      ∫ q in A₁ᶜ, |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫| ∂G =
        (∫ q in A₂, |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫| ∂G) +
          (∫ q in A₃, |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫| ∂G) := by
    rw [hA₁c_eq]
    exact setIntegral_union hdisj hA₃_meas hint_integrand.integrableOn hint_integrand.integrableOn
  have hbound1 :
      ∫ q in A₁, |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫| ∂G ≤
        2 * Real.sqrt M₂ * Real.sqrt
          (∫ x in {x : H | R < ‖x‖}, ‖x‖ ^ 2 ∂((ν₂ : ProbabilityMeasure H) : Measure H)) := by
    let f₁ : (H × H) × (H × H) → ℝ := A₁.indicator (fun q ↦ ‖q.1.2‖)
    have hf₁_meas : Measurable f₁ :=
      (continuous_snd.comp continuous_fst).norm.measurable.indicator hA₁_meas
    have hf₁_sq : (fun q : (H × H) × (H × H) ↦ f₁ q ^ 2) = A₁.indicator (fun q ↦ ‖q.1.2‖ ^ 2) :=
      funext fun q ↦ by by_cases hq : q ∈ A₁ <;> simp [f₁, hq]
    have hf₁_int : Integrable (fun q ↦ f₁ q ^ 2) G := by
      rw [hf₁_sq]; exact hν₂_sq.1.indicator hA₁_meas
    have hcs1 := integral_abs_mul_le_sqrt_mul_sqrt (μ := G)
      hf₁_int hdiff_int hf₁_meas.aestronglyMeasurable hdiff_cont.norm.aestronglyMeasurable
    have hle1 : ∫ q in A₁, |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫| ∂G ≤
        ∫ q, |f₁ q * ‖q.2.2 - q.2.1‖| ∂G := by
      rw [← integral_indicator hA₁_meas]
      refine integral_mono (hint_integrand.indicator hA₁_meas) ((hf₁_int.add hdiff_int).mono'
        (continuous_abs.comp_aestronglyMeasurable
          (hf₁_meas.aestronglyMeasurable.mul hdiff_cont.norm.aestronglyMeasurable))
        (.of_forall fun q ↦ by
          change ‖|f₁ q * ‖q.2.2 - q.2.1‖|‖ ≤ f₁ q ^ 2 + ‖q.2.2 - q.2.1‖ ^ 2
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          nlinarith [sq_nonneg (|f₁ q| - |‖q.2.2 - q.2.1‖|), sq_abs (f₁ q),
            sq_abs ‖q.2.2 - q.2.1‖]))
        fun q ↦ ?_
      by_cases hq : q ∈ A₁
      · rw [indicator_of_mem hq, abs_of_nonneg (mul_nonneg (by simp [f₁, hq, norm_nonneg])
          (norm_nonneg _))]
        simp only [f₁, indicator_of_mem hq]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hproj_norm_le q.1.2) (norm_nonneg _))
      · rw [indicator_of_notMem hq]; simp [f₁, hq]
    have hset_eq : ∫ q, f₁ q ^ 2 ∂G =
        ∫ x in {x : H | R < ‖x‖}, ‖x‖ ^ 2 ∂((ν₂ : ProbabilityMeasure H) : Measure H) := by
      rw [hf₁_sq, integral_indicator hA₁_meas]
      have hmeas_set : MeasurableSet {x : H | R < ‖x‖} :=
        (isOpen_lt continuous_const continuous_norm).measurableSet
      have h := setIntegral_map (μ := G) (g := fun q : (H × H) × (H × H) ↦ q.1.2)
        (f := fun x : H ↦ ‖x‖ ^ 2) hmeas_set (by fun_prop) (by fun_prop)
      rw [hG_ν₂] at h; exact h.symm
    rw [hset_eq] at hcs1
    have hle_prod := hcs1.trans (mul_le_mul_of_nonneg_left hsqrt_diff (Real.sqrt_nonneg _))
    linarith
  have hbound2 :
      ∫ q in A₂, |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫| ∂G ≤
        2 * R * Real.sqrt M₂ * Real.sqrt
          (τ.real {p : H × H | δ < dist (coordProj b s p.1) (coordProj b s p.2)}) := by
    let f₂ : (H × H) × (H × H) → ℝ := A₂.indicator (fun _ ↦ (1 : ℝ))
    have hf₂_meas : Measurable f₂ := measurable_const.indicator hA₂_meas
    have hf₂_sq : (fun q : (H × H) × (H × H) ↦ f₂ q ^ 2) = A₂.indicator (fun _ ↦ (1 : ℝ)) :=
      funext fun q ↦ by by_cases hq : q ∈ A₂ <;> simp [f₂, hq]
    have hf₂_int : Integrable (fun q ↦ f₂ q ^ 2) G := by
      rw [hf₂_sq]; exact (integrable_const (1 : ℝ)).indicator hA₂_meas
    have hcs2 := integral_abs_mul_le_sqrt_mul_sqrt (μ := G)
      hf₂_int hdiff_int hf₂_meas.aestronglyMeasurable hdiff_cont.norm.aestronglyMeasurable
    have hle2 : ∫ q in A₂, |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫| ∂G ≤
        R * ∫ q, |f₂ q * ‖q.2.2 - q.2.1‖| ∂G := by
      rw [← integral_const_mul, ← integral_indicator hA₂_meas]
      refine integral_mono (hint_integrand.indicator hA₂_meas) (((hf₂_int.add hdiff_int).mono'
        (continuous_abs.comp_aestronglyMeasurable
          (hf₂_meas.aestronglyMeasurable.mul hdiff_cont.norm.aestronglyMeasurable))
        (.of_forall fun q ↦ by
          change ‖|f₂ q * ‖q.2.2 - q.2.1‖|‖ ≤ f₂ q ^ 2 + ‖q.2.2 - q.2.1‖ ^ 2
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          nlinarith [sq_nonneg (|f₂ q| - |‖q.2.2 - q.2.1‖|), sq_abs (f₂ q),
            sq_abs ‖q.2.2 - q.2.1‖])).const_mul R) fun q ↦ ?_
      by_cases hq : q ∈ A₂
      · rw [indicator_of_mem hq, abs_of_nonneg (mul_nonneg (by simp [f₂, hq]) (norm_nonneg _))]
        simp only [f₂, indicator_of_mem hq, one_mul]
        calc |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫|
            ≤ ‖hilbertProj b s q.1.2‖ * ‖q.2.2 - q.2.1‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖q.1.2‖ * ‖q.2.2 - q.2.1‖ :=
              mul_le_mul_of_nonneg_right (hproj_norm_le q.1.2) (norm_nonneg _)
          _ ≤ R * ‖q.2.2 - q.2.1‖ := mul_le_mul_of_nonneg_right hq.1 (norm_nonneg _)
      · rw [indicator_of_notMem hq]; simp [f₂, hq]
    have hmeas_G2 : ∫ q, f₂ q ^ 2 ∂G ≤
        τ.real {p : H × H | δ < dist (coordProj b s p.1) (coordProj b s p.2)} := by
      rw [hf₂_sq, integral_indicator hA₂_meas, setIntegral_const, smul_eq_mul, mul_one]
      have hmeas_p : MeasurableSet
          {p : H × H | δ < dist (coordProj b s p.1) (coordProj b s p.2)} :=
        (isOpen_lt continuous_const (((continuous_coordProj b s).comp continuous_fst).dist
          ((continuous_coordProj b s).comp continuous_snd))).measurableSet
      calc G.real A₂
          ≤ G.real (Prod.snd ⁻¹'
              {p : H × H | δ < dist (coordProj b s p.1) (coordProj b s p.2)}) :=
            measureReal_mono fun q hq ↦ hq.2
        _ = τ.real {p : H × H | δ < dist (coordProj b s p.1) (coordProj b s p.2)} := by
            rw [Measure.real, Measure.real, ← hG_snd, Measure.snd_apply hmeas_p]
    have hprod_le := hcs2.trans (mul_le_mul (Real.sqrt_le_sqrt hmeas_G2) hsqrt_diff
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hle_mul := hle2.trans (mul_le_mul_of_nonneg_left hprod_le hR.le)
    linarith
  have hbound3 : ∫ q in A₃, |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫| ∂G ≤ R * δ := by
    have hprob_le : G.real A₃ ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq (by simp [Measure.real])
    calc ∫ q in A₃, |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫| ∂G
        ≤ ∫ _ in A₃, (R * δ) ∂G := by
          refine setIntegral_mono_on hint_integrand.integrableOn
            (integrable_const _).integrableOn hA₃_meas fun q hq ↦ ?_
          rw [inner_hilbertProj_sub]
          calc |⟪coordProj b s q.1.2, coordProj b s q.2.2 - coordProj b s q.2.1⟫|
              ≤ ‖coordProj b s q.1.2‖ * ‖coordProj b s q.2.2 - coordProj b s q.2.1‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖coordProj b s q.1.2‖ * dist (coordProj b s q.2.1) (coordProj b s q.2.2) := by
                rw [← dist_eq_norm, dist_comm]
            _ ≤ ‖q.1.2‖ * dist (coordProj b s q.2.1) (coordProj b s q.2.2) :=
                mul_le_mul_of_nonneg_right (hcoord_norm_le q.1.2) dist_nonneg
            _ ≤ R * δ := mul_le_mul hq.1 hq.2 dist_nonneg hR.le
      _ = G.real A₃ * (R * δ) := by simp [Measure.real]
      _ ≤ 1 * (R * δ) := mul_le_mul_of_nonneg_right hprob_le (by positivity)
      _ = R * δ := one_mul _
  have habs_int :
      |∫ q, (-2 * ⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫) ∂G| ≤
        2 * ∫ q, |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫| ∂G := by
    calc |∫ q, (-2 * ⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫) ∂G|
        ≤ ∫ q, ‖-2 * ⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫‖ ∂G := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun q : (H × H) × (H × H) ↦ -2 * ⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫)
      _ = ∫ q, 2 * |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫| ∂G :=
          integral_congr_ae (.of_forall fun q ↦ by
            dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_neg, Nat.abs_ofNat])
      _ = 2 * ∫ q, |⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫| ∂G := integral_const_mul _ _
  linarith

private theorem interactionTerm_sub_le_of_fourMarginal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {w : Type*} (b : HilbertBasis w ℝ H) (s : Finset w)
    (hsum_le : ∀ x : H, ∑ i ∈ s, ⟪x, (b i : H)⟫ ^ 2 ≤ ‖x‖ ^ 2)
    {ν₁ ν₂ μ₁ μ₂ : TauCeti.WassersteinSpace 2 H}
    {σ γ₀ τ : Measure (H × H)}
    (hσ : TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ)) σ
      ((ν₁ : ProbabilityMeasure H) : Measure H) ((ν₂ : ProbabilityMeasure H) : Measure H))
    (hγ₀ : TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ)) γ₀
      ((ν₂ : ProbabilityMeasure H) : Measure H) ((μ₁ : ProbabilityMeasure H) : Measure H))
    (hτ : TauCeti.IsCoupling τ ((μ₁ : ProbabilityMeasure H) : Measure H)
      ((μ₂ : ProbabilityMeasure H) : Measure H))
    {M₂ R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hμ₁ : secondMomentSq μ₁ ≤ M₂) (hμ₂ : secondMomentSq μ₂ ≤ M₂) :
    interactionTerm ν₁ μ₂ - interactionTerm ν₂ μ₁ ≤
      2 * dist ν₁ ν₂ * Real.sqrt M₂ +
      4 * Real.sqrt M₂ * Real.sqrt
        (∫ x, ‖x - hilbertProj b s x‖ ^ 2 ∂((ν₂ : ProbabilityMeasure H) : Measure H)) +
      4 * Real.sqrt M₂ * Real.sqrt
        (∫ x in {x : H | R < ‖x‖}, ‖x‖ ^ 2 ∂((ν₂ : ProbabilityMeasure H) : Measure H)) +
      4 * R * Real.sqrt M₂ * Real.sqrt
        (τ.real {p : H × H | δ < dist (coordProj b s p.1) (coordProj b s p.2)}) +
      2 * R * δ := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  obtain ⟨G, hG_prob, hG_fst, hG_snd, hG_mid, hG_outer⟩ :=
    exists_fourMarginal_coupling hσ.toIsCoupling hγ₀.toIsCoupling hτ
  have hG_ν₁ : G.map (fun w : (H × H) × (H × H) ↦ w.1.1) =
      ((ν₁ : ProbabilityMeasure H) : Measure H) := by
    rw [show (fun w : (H × H) × (H × H) ↦ w.1.1) = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst, ← Measure.fst, ← Measure.fst,
      hG_fst, hσ.toIsCoupling.fst_eq]
  have hG_ν₂ : G.map (fun w : (H × H) × (H × H) ↦ w.1.2) =
      ((ν₂ : ProbabilityMeasure H) : Measure H) := by
    rw [show (fun w : (H × H) × (H × H) ↦ w.1.2) = Prod.snd ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_snd measurable_fst, ← Measure.snd, ← Measure.fst,
      hG_fst, hσ.toIsCoupling.snd_eq]
  have hG_μ₁ : G.map (fun w : (H × H) × (H × H) ↦ w.2.1) =
      ((μ₁ : ProbabilityMeasure H) : Measure H) := by
    rw [show (fun w : (H × H) × (H × H) ↦ w.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd, ← Measure.fst, ← Measure.snd,
      hG_snd, hτ.fst_eq]
  have hG_μ₂ : G.map (fun w : (H × H) × (H × H) ↦ w.2.2) =
      ((μ₂ : ProbabilityMeasure H) : Measure H) := by
    rw [show (fun w : (H × H) × (H × H) ↦ w.2.2) = Prod.snd ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_snd measurable_snd, ← Measure.snd, ← Measure.snd,
      hG_snd, hτ.snd_eq]
  have hν₁_sq := integrable_norm_sq_of_map (f := fun q : (H × H) × (H × H) ↦ q.1.1)
    (by fun_prop) hG_ν₁
  have hν₂_sq := integrable_norm_sq_of_map (f := fun q : (H × H) × (H × H) ↦ q.1.2)
    (by fun_prop) hG_ν₂
  have hμ₁_sq := integrable_norm_sq_of_map (f := fun q : (H × H) × (H × H) ↦ q.2.1)
    (by fun_prop) hG_μ₁
  have hμ₂_sq := integrable_norm_sq_of_map (f := fun q : (H × H) × (H × H) ↦ q.2.2)
    (by fun_prop) hG_μ₂
  have hdiff1_int : Integrable (fun q : (H × H) × (H × H) ↦ ‖q.1.1 - q.1.2‖ ^ 2) G := by
    have : IsProbabilityMeasure σ := hσ.toIsCoupling.isProbabilityMeasure
    have h := (integrable_map_measure (μ := G) (g := fun z : H × H ↦ ‖z.1 - z.2‖ ^ 2)
      (f := Prod.fst) (by fun_prop) measurable_fst.aemeasurable).1
    rw [← Measure.fst, hG_fst] at h
    exact h (TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
      (hσ.toIsCoupling.fst_eq ▸ ν₁.hasFiniteMoment) (hσ.toIsCoupling.snd_eq ▸ ν₂.hasFiniteMoment))
  have hdiff1_eq : ∫ q, ‖q.1.1 - q.1.2‖ ^ 2 ∂G = dist ν₁ ν₂ ^ 2 := by
    have h := integral_map (μ := G) (φ := Prod.fst) (f := fun z : H × H ↦ ‖z.1 - z.2‖ ^ 2)
      measurable_fst.aemeasurable (by fun_prop)
    rw [← Measure.fst, hG_fst,
      ← TauCeti.WassersteinSpace.dist_sq_eq_integral (ν₀ := ν₁) (ν₁ := ν₂) hσ] at h
    exact h.symm
  have hdiff2_int : Integrable (fun q : (H × H) × (H × H) ↦ ‖q.2.2 - q.2.1‖ ^ 2) G := by
    refine ((hμ₂_sq.1.add hμ₁_sq.1).const_mul 2).mono' (by fun_prop) (.of_forall fun q ↦ ?_)
    change ‖‖q.2.2 - q.2.1‖ ^ 2‖ ≤ 2 * (‖q.2.2‖ ^ 2 + ‖q.2.1‖ ^ 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have htri := norm_sub_le q.2.2 q.2.1
    nlinarith [sq_nonneg (‖q.2.2‖ - ‖q.2.1‖), norm_nonneg (q.2.2 - q.2.1)]
  have hdiff2_le : ∫ q, ‖q.2.2 - q.2.1‖ ^ 2 ∂G ≤ 4 * M₂ := by
    have hle : ∫ q, ‖q.2.2 - q.2.1‖ ^ 2 ∂G ≤ ∫ q, 2 * (‖q.2.2‖ ^ 2 + ‖q.2.1‖ ^ 2) ∂G := by
      refine integral_mono hdiff2_int ((hμ₂_sq.1.add hμ₁_sq.1).const_mul 2) fun q ↦ ?_
      have htri := norm_sub_le q.2.2 q.2.1
      nlinarith [sq_nonneg (‖q.2.2‖ - ‖q.2.1‖), norm_nonneg (q.2.2 - q.2.1)]
    rw [integral_const_mul, integral_add hμ₂_sq.1 hμ₁_sq.1, hμ₂_sq.2, hμ₁_sq.2] at hle
    linarith
  have hproj_cont : Continuous (fun q : (H × H) × (H × H) ↦ hilbertProj b s q.1.2) :=
    (continuous_hilbertProj b s).comp (continuous_snd.comp continuous_fst)
  have hproj_sub_int :
      Integrable (fun q : (H × H) × (H × H) ↦ ‖q.1.2 - hilbertProj b s q.1.2‖ ^ 2) G := by
    refine hν₂_sq.1.mono'
      (((continuous_snd.comp continuous_fst).sub hproj_cont).norm.pow 2).aestronglyMeasurable
      (.of_forall fun q ↦ ?_)
    change ‖‖q.1.2 - hilbertProj b s q.1.2‖ ^ 2‖ ≤ ‖q.1.2‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_sub_hilbertProj_sq b s q.1.2]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ s) ↦ sq_nonneg ⟪q.1.2, (b i : H)⟫]
  have hproj_sub_eq :
      ∫ q, ‖q.1.2 - hilbertProj b s q.1.2‖ ^ 2 ∂G =
        ∫ x, ‖x - hilbertProj b s x‖ ^ 2 ∂((ν₂ : ProbabilityMeasure H) : Measure H) := by
    have h := integral_map (μ := G) (φ := fun q : (H × H) × (H × H) ↦ q.1.2)
      (f := fun x : H ↦ ‖x - hilbertProj b s x‖ ^ 2) (by fun_prop)
      (((continuous_id.sub (continuous_hilbertProj b s)).norm.pow 2).aestronglyMeasurable)
    rw [hG_ν₂] at h; exact h.symm
  have hproj_sq_int : Integrable (fun q : (H × H) × (H × H) ↦ ‖hilbertProj b s q.1.2‖ ^ 2) G := by
    refine hν₂_sq.1.mono' (hproj_cont.norm.pow 2).aestronglyMeasurable (.of_forall fun q ↦ ?_)
    change ‖‖hilbertProj b s q.1.2‖ ^ 2‖ ≤ ‖q.1.2‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_hilbertProj_sq b s q.1.2]
    exact hsum_le q.1.2
  have hterm_lhs : interactionTerm ν₁ μ₂ ≤ ∫ q, (-2 * ⟪q.1.1, q.2.2⟫) ∂G := by
    have h1 := interactionTerm_le_integral_neg_two_inner hG_outer
    rwa [integral_map (by fun_prop) (by fun_prop)] at h1
  have hterm_rhs : interactionTerm ν₂ μ₁ = ∫ q, (-2 * ⟪q.1.2, q.2.1⟫) ∂G := by
    rw [interactionTerm_eq_integral_neg_two_inner hγ₀, ← hG_mid,
      integral_map (by fun_prop) (by fun_prop)]
  have hint_12 : Integrable (fun q : (H × H) × (H × H) ↦ -2 * ⟪q.1.1, q.2.2⟫) G :=
    (integrable_inner_of_norm_sq (by fun_prop) (by fun_prop) hν₁_sq.1 hμ₂_sq.1).const_mul (-2)
  have hint_mid : Integrable (fun q : (H × H) × (H × H) ↦ -2 * ⟪q.1.2, q.2.1⟫) G :=
    (integrable_inner_of_norm_sq (by fun_prop) (by fun_prop) hν₂_sq.1 hμ₁_sq.1).const_mul (-2)
  have hint_t1 : Integrable (fun q : (H × H) × (H × H) ↦ -2 * ⟪q.1.1 - q.1.2, q.2.2⟫) G :=
    (integrable_inner_of_norm_sq (by fun_prop) (by fun_prop) hdiff1_int hμ₂_sq.1).const_mul (-2)
  have hint_t2 :
      Integrable (fun q : (H × H) × (H × H) ↦
        -2 * ⟪q.1.2 - hilbertProj b s q.1.2, q.2.2 - q.2.1⟫) G :=
    (integrable_inner_of_norm_sq
      ((continuous_snd.comp continuous_fst).sub hproj_cont).aestronglyMeasurable
      (by fun_prop) hproj_sub_int hdiff2_int).const_mul (-2)
  have hint_t3 :
      Integrable (fun q : (H × H) × (H × H) ↦ -2 * ⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫) G :=
    (integrable_inner_of_norm_sq hproj_cont.aestronglyMeasurable (by fun_prop) hproj_sq_int
      hdiff2_int).const_mul (-2)
  have hsplit_eq :
      ∫ q, (-2 * ⟪q.1.1, q.2.2⟫) ∂G - ∫ q, (-2 * ⟪q.1.2, q.2.1⟫) ∂G =
        (∫ q, (-2 * ⟪q.1.1 - q.1.2, q.2.2⟫) ∂G) +
          (∫ q, (-2 * ⟪q.1.2 - hilbertProj b s q.1.2, q.2.2 - q.2.1⟫) ∂G) +
          (∫ q, (-2 * ⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫) ∂G) := by
    have hsub := integral_sub hint_12 hint_mid
    have hsum12 := integral_add hint_t1 hint_t2
    have hsum123 := integral_add (hint_t1.add hint_t2) hint_t3
    simp only [Pi.add_apply] at hsum123
    have hcongr :
        ∫ q, (-2 * ⟪q.1.1, q.2.2⟫ - -2 * ⟪q.1.2, q.2.1⟫) ∂G =
          ∫ q, ((-2 * ⟪q.1.1 - q.1.2, q.2.2⟫ +
            -2 * ⟪q.1.2 - hilbertProj b s q.1.2, q.2.2 - q.2.1⟫) +
            -2 * ⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫) ∂G := by
      refine integral_congr_ae (.of_forall fun q ↦ ?_)
      dsimp only
      rw [inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    linarith
  have ht1_le : |∫ q, (-2 * ⟪q.1.1 - q.1.2, q.2.2⟫) ∂G| ≤ 2 * dist ν₁ ν₂ * Real.sqrt M₂ := by
    have hcs := integral_neg_two_inner_abs_le_sqrt_mul_sqrt (G := G)
      (f := fun q ↦ q.1.1 - q.1.2) (g := fun q ↦ q.2.2) (by fun_prop) (by fun_prop)
      hdiff1_int hμ₂_sq.1
    rw [hdiff1_eq, hμ₂_sq.2, Real.sqrt_sq dist_nonneg] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hμ₂) (by positivity))
  have ht2_le :
      |∫ q, (-2 * ⟪q.1.2 - hilbertProj b s q.1.2, q.2.2 - q.2.1⟫) ∂G| ≤
        4 * Real.sqrt M₂ * Real.sqrt
          (∫ x, ‖x - hilbertProj b s x‖ ^ 2 ∂((ν₂ : ProbabilityMeasure H) : Measure H)) := by
    have hcs := integral_neg_two_inner_abs_le_sqrt_mul_sqrt (G := G)
      (f := fun q ↦ q.1.2 - hilbertProj b s q.1.2) (g := fun q ↦ q.2.2 - q.2.1)
      ((continuous_snd.comp continuous_fst).sub hproj_cont).aestronglyMeasurable
      (by fun_prop) hproj_sub_int hdiff2_int
    have hsqrt_diff : Real.sqrt (∫ q, ‖q.2.2 - q.2.1‖ ^ 2 ∂G) ≤ 2 * Real.sqrt M₂ := by
      calc Real.sqrt (∫ q, ‖q.2.2 - q.2.1‖ ^ 2 ∂G)
          ≤ Real.sqrt (4 * M₂) := Real.sqrt_le_sqrt hdiff2_le
        _ = 2 * Real.sqrt M₂ := by
            rw [show (4 : ℝ) * M₂ = 2 ^ 2 * M₂ by norm_num, Real.sqrt_mul (by norm_num),
              Real.sqrt_sq (by norm_num)]
    rw [hproj_sub_eq] at hcs
    have hle := hcs.trans (mul_le_mul_of_nonneg_left hsqrt_diff (by positivity))
    linarith
  have ht3_le := term3_bound_fourMarginal b s hsum_le hG_ν₂ hG_snd hdiff2_int hR hδ hdiff2_le
  have h1 := le_abs_self (∫ q, (-2 * ⟪q.1.1 - q.1.2, q.2.2⟫) ∂G)
  have h2 := le_abs_self (∫ q, (-2 * ⟪q.1.2 - hilbertProj b s q.1.2, q.2.2 - q.2.1⟫) ∂G)
  have h3 := le_abs_self (∫ q, (-2 * ⟪hilbertProj b s q.1.2, q.2.2 - q.2.1⟫) ∂G)
  linarith

private theorem bcf_separatesPoints_prod_weakBilin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H × WeakBilin (innerₗ H)) (hne : x ≠ y) :
    ∃ f : BoundedContinuousFunction (H × WeakBilin (innerₗ H)) ℝ, f x ≠ f y := by
  by_cases hx : x.1 ≠ y.1
  · refine ⟨⟨⟨fun z ↦ min ‖z.1 - x.1‖ 1, by fun_prop⟩, 1, fun a b ↦ ?_⟩, ?_⟩
    · rw [Real.dist_eq, abs_le]
      have ha0 : 0 ≤ min ‖a.1 - x.1‖ 1 := le_min (norm_nonneg _) zero_le_one
      have hb0 : 0 ≤ min ‖b.1 - x.1‖ 1 := le_min (norm_nonneg _) zero_le_one
      constructor <;> linarith [min_le_right ‖a.1 - x.1‖ 1, min_le_right ‖b.1 - x.1‖ 1]
    · change min ‖x.1 - x.1‖ 1 ≠ min ‖y.1 - x.1‖ 1
      simp only [sub_self, norm_zero, min_eq_left zero_le_one]
      exact (lt_min (norm_pos_iff.2 (sub_ne_zero.2 hx.symm)) zero_lt_one).ne
  · push Not at hx
    obtain ⟨g, hg⟩ :=
      boundedContinuousFunction_separatesPoints_weakBilin x.2 y.2 (fun h ↦ hne (Prod.ext hx h))
    exact ⟨g.compContinuous ⟨Prod.snd, continuous_snd⟩, hg⟩

private theorem measureReal_weakClosedBall_compl_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : TauCeti.WassersteinSpace 2 H) {R : ℝ} (hR : 0 < R) :
    (toWeakProbabilityMeasure μ : Measure (WeakBilin (innerₗ H))).real
        {y : WeakBilin (innerₗ H) | ‖(toWeak H).symm y‖ ≤ R}ᶜ ≤
      secondMomentSq μ / R ^ 2 := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let B : Set (WeakBilin (innerₗ H)) := {y | ‖(toWeak H).symm y‖ ≤ R}
  let E : Set H := {x : H | R < ‖x‖}
  have hE_meas : MeasurableSet E := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hB_meas : MeasurableSet Bᶜ := (measurableSet_le
    ((continuous_norm.comp continuous_id).measurable.comp measurable_toWeak_symm)
    measurable_const).compl
  have hpreE : toWeak H ⁻¹' Bᶜ = E := by
    ext x; simp only [mem_preimage, mem_compl_iff, B, E, mem_ofPred_eq, not_le]
    rw [LinearEquiv.symm_apply_apply]
  have hreal_eq :
      (toWeakProbabilityMeasure μ : Measure (WeakBilin (innerₗ H))).real Bᶜ =
        ((μ : ProbabilityMeasure H) : Measure H).real E := by
    rw [Measure.real, Measure.real, toWeakProbabilityMeasure_def,
      Measure.map_apply measurable_toWeak hB_meas, hpreE]
  rw [hreal_eq]
  have hint_sq := integrable_norm_sq μ
  calc ((μ : ProbabilityMeasure H) : Measure H).real E
      = ∫ _ in E, (1 : ℝ) ∂((μ : ProbabilityMeasure H) : Measure H) := by simp [Measure.real]
    _ ≤ ∫ x in E, (‖x‖ ^ 2 / R ^ 2) ∂((μ : ProbabilityMeasure H) : Measure H) := by
        refine setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn
          (hint_sq.div_const _).integrableOn hE_meas fun x hx ↦ ?_
        rw [one_le_div (sq_pos_of_pos hR)]
        exact pow_le_pow_left₀ hR.le (le_of_lt hx) 2
    _ ≤ ∫ x, (‖x‖ ^ 2 / R ^ 2) ∂((μ : ProbabilityMeasure H) : Measure H) :=
        setIntegral_le_integral (hint_sq.div_const _) (.of_forall fun _ ↦ by positivity)
    _ = secondMomentSq μ / R ^ 2 := by rw [integral_div, secondMomentSq_def]

end CouplingAndProjectionHelpers

section ExistenceProofs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

/-- Stability of quadratic optimal couplings under strong `W₂` convergence in the first marginal
and weak `𝒫₂^w(H)` convergence in the second marginal together with strong-weak narrow convergence
of the couplings. -/
theorem isOptimalCoupling_of_tendsto_strong_weak
    {νs : ℕ → TauCeti.WassersteinSpace 2 H} {ν : TauCeti.WassersteinSpace 2 H}
    (hν : Tendsto νs atTop (𝓝 ν))
    {μs : ℕ → TauCeti.WassersteinSpace 2 H} {μ : TauCeti.WassersteinSpace 2 H}
    (hμ : Tendsto μs atTop (@nhds _ (weakWassersteinTopology H) μ))
    {γs : ℕ → StrongWeakCoupling H}
    (hγ_opt : ∀ n, TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ))
      (γs n).1 ((νs n : ProbabilityMeasure H) : Measure H)
      ((μs n : ProbabilityMeasure H) : Measure H))
    {γ : StrongWeakCoupling H}
    (hγ_coup : TauCeti.IsCoupling γ.1 ((ν : ProbabilityMeasure H) : Measure H)
      ((μ : ProbabilityMeasure H) : Measure H))
    (hγ_lim : Tendsto (fun n ↦ toStrongWeakProbabilityMeasure (γs n)) atTop
      (𝓝 (toStrongWeakProbabilityMeasure γ))) :
    TauCeti.IsOptimalCoupling (fun z : H × H ↦ edist z.1 z.2 ^ (2 : ℝ))
      γ.1 ((ν : ProbabilityMeasure H) : Measure H) ((μ : ProbabilityMeasure H) : Measure H) := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  obtain ⟨hμ_narrow, hμ_bdd⟩ := tendsto_weakWassersteinTopology_iff_narrow_and_bddAbove.1 hμ
  have hfst_lim :
      Tendsto (fun n ↦ ∫ z, ‖z.1‖ ^ 2 ∂(γs n).1) atTop (𝓝 (∫ z, ‖z.1‖ ^ 2 ∂γ.1)) := by
    have heq_n (n : ℕ) : ∫ z, ‖z.1‖ ^ 2 ∂(γs n).1 = dist (νs n) zeroDirac ^ 2 := by
      rw [integral_fst_norm_sq_of_coup (hγ_opt n).toIsCoupling, secondMomentSq_eq_dist_sq_dirac]
    have heq_γ : ∫ z, ‖z.1‖ ^ 2 ∂γ.1 = dist ν zeroDirac ^ 2 := by
      rw [integral_fst_norm_sq_of_coup hγ_coup, secondMomentSq_eq_dist_sq_dirac]
    simp_rw [heq_n, heq_γ]
    exact (hν.dist tendsto_const_nhds).pow 2
  have hsnd_bdd : BddAbove (Set.range fun n ↦ ∫ z, ‖z.2‖ ^ 2 ∂(γs n).1) := by
    have heq_n (n : ℕ) : ∫ z, ‖z.2‖ ^ 2 ∂(γs n).1 = secondMomentSq (μs n) :=
      integral_snd_norm_sq_of_coup (hγ_opt n).toIsCoupling
    simp_rw [heq_n]; exact hμ_bdd
  have hγ_sw : Tendsto γs atTop (@nhds _ (strongWeakCouplingTopology H) γ) :=
    tendsto_strongWeakCoupling_iff.2 ⟨hγ_lim, hfst_lim, hsnd_bdd⟩
  have hinter_lim :
      Tendsto (fun n ↦ interactionTerm (νs n) (μs n)) atTop
        (𝓝 (∫ z, (-2 * ⟪z.1, z.2⟫) ∂γ.1)) := by
    have hlim := (tendsto_strongWeakCouplingTopology_iff.1 hγ_sw)
      (fun z : H × H ↦ -2 * ⟪z.1, z.2⟫) isStrongWeakSubquadraticTest_neg_two_inner
    have heq (n : ℕ) : ∫ z, (-2 * ⟪z.1, z.2⟫) ∂(γs n).1 = interactionTerm (νs n) (μs n) :=
      (interactionTerm_eq_integral_neg_two_inner (hγ_opt n)).symm
    simpa only [heq] using hlim
  obtain ⟨γ₀, hγ₀_opt⟩ := exists_isOptimalCoupling_sq ν μ
  have hle_inter : ∫ z, (-2 * ⟪z.1, z.2⟫) ∂γ.1 ≤ interactionTerm ν μ := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨S_ub, hS_ub⟩ := hμ_bdd
    let M₂ : ℝ := max S_ub (max (secondMomentSq μ) 1)
    have hM₂_μ : secondMomentSq μ ≤ M₂ := (le_max_left _ _).trans (le_max_right _ _)
    have hM₂_μs (n : ℕ) : secondMomentSq (μs n) ≤ M₂ := (hS_ub ⟨n, rfl⟩).trans (le_max_left _ _)
    obtain ⟨w, b, S, _, hsum_le, hsum_tendsto⟩ := hilbertBasis_countable_exhaustion (H := H)
    have hproj_tendsto :
        Tendsto (fun N ↦ ∫ x, ‖x - hilbertProj b (S N) x‖ ^ 2
            ∂((ν : ProbabilityMeasure H) : Measure H)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : H, (0 : ℝ) ∂((ν : ProbabilityMeasure H) : Measure H) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖x‖ ^ 2)
        (fun N ↦
          ((continuous_id.sub (continuous_hilbertProj b (S N))).norm.pow 2).aestronglyMeasurable)
        (integrable_norm_sq ν) (fun N ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_sub_hilbertProj_sq]
        linarith [Finset.sum_nonneg fun i (_ : i ∈ S N) ↦ sq_nonneg ⟪x, (b i : H)⟫]
      · simp_rw [norm_sub_hilbertProj_sq]
        have h := (tendsto_const_nhds (x := ‖x‖ ^ 2)).sub (hsum_tendsto x)
        rwa [sub_self] at h
    have hsqrt_proj :
        Tendsto (fun N ↦ 4 * Real.sqrt M₂ * Real.sqrt
            (∫ x, ‖x - hilbertProj b (S N) x‖ ^ 2 ∂((ν : ProbabilityMeasure H) : Measure H)))
          atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using tendsto_const_nhds.mul
        ((Real.continuous_sqrt.tendsto 0).comp hproj_tendsto)
    obtain ⟨N, hN⟩ := (hsqrt_proj.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))).exists
    have htail_tendsto :
        Tendsto (fun k : ℕ ↦ ∫ x in {x : H | ((k : ℝ) + 1) < ‖x‖}, ‖x‖ ^ 2
            ∂((ν : ProbabilityMeasure H) : Measure H)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : H, (0 : ℝ) ∂((ν : ProbabilityMeasure H) : Measure H) := by simp
      rw [h0]
      simp_rw [← integral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖x‖ ^ 2)
        (fun k ↦ (by fun_prop : Measurable fun x : H ↦ ‖x‖ ^ 2).indicator
          (isOpen_lt continuous_const continuous_norm).measurableSet |>.aestronglyMeasurable)
        (integrable_norm_sq ν) (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · rw [Real.norm_eq_abs,
          abs_of_nonneg (Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _)]
        exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) x
      · obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
        have hev : ∀ᶠ k : ℕ in atTop,
            {y : H | ((k : ℝ) + 1) < ‖y‖}.indicator (fun y ↦ ‖y‖ ^ 2) x = 0 := by
          filter_upwards [eventually_ge_atTop K] with (k : ℕ) hk
          rw [indicator_of_notMem]
          simp only [Set.mem_ofPred_eq, not_lt]
          have hcast : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hev.mono fun k hk ↦ hk.symm)
    have hsqrt_tail :
        Tendsto (fun k : ℕ ↦ 4 * Real.sqrt M₂ * Real.sqrt
            (∫ x in {x : H | ((k : ℝ) + 1) < ‖x‖}, ‖x‖ ^ 2
              ∂((ν : ProbabilityMeasure H) : Measure H))) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using tendsto_const_nhds.mul
        ((Real.continuous_sqrt.tendsto 0).comp htail_tendsto)
    obtain ⟨k₀, hk₀⟩ := (hsqrt_tail.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))).exists
    let R : ℝ := (k₀ : ℝ) + 1
    have hR : 0 < R := by positivity
    let δ : ℝ := ε / (12 * R)
    have hδ : 0 < δ := by positivity
    have h2Rδ : 2 * R * δ = ε / 6 := by dsimp [δ]; field_simp [hR.ne']; ring
    obtain ⟨τ, hτ_coup, hτ_lim⟩ := exists_skorohod_proj_coupling hμ_narrow b (S N)
    have hterm1_lim : Tendsto (fun n ↦ 2 * dist (νs n) ν * Real.sqrt M₂) atTop (𝓝 0) := by
      have hdist0 : Tendsto (fun n ↦ dist (νs n) ν) atTop (𝓝 0) := by
        simpa only [dist_self] using hν.dist (tendsto_const_nhds (x := ν))
      simpa using (tendsto_const_nhds.mul hdist0).mul tendsto_const_nhds
    have hterm3b_lim :
        Tendsto (fun n ↦ 4 * R * Real.sqrt M₂ * Real.sqrt ((τ n).real
            {p : H × H | δ < dist (coordProj b (S N) p.1) (coordProj b (S N) p.2)}))
          atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using tendsto_const_nhds.mul
        ((Real.continuous_sqrt.tendsto 0).comp (hτ_lim δ hδ))
    have hev_bound :
        ∀ᶠ n in atTop, interactionTerm (νs n) (μs n) < interactionTerm ν μ + 5 * (ε / 6) := by
      filter_upwards [hterm1_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 6)),
        hterm3b_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 6))] with n hn1 hn3b
      obtain ⟨σn, hσn⟩ := exists_isOptimalCoupling_sq (νs n) ν
      have hdiff := interactionTerm_sub_le_of_fourMarginal b (S N) (hsum_le (S N))
        hσn hγ₀_opt (hτ_coup n) hR hδ hM₂_μ (hM₂_μs n)
      linarith
    have hlim_le : ∫ z, (-2 * ⟪z.1, z.2⟫) ∂γ.1 ≤ interactionTerm ν μ + 5 * (ε / 6) :=
      le_of_tendsto hinter_lim (hev_bound.mono fun _ h ↦ h.le)
    linarith
  have hle_dist : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ.1 ≤ dist ν μ ^ 2 := by
    have h1 := integral_neg_two_inner_eq_of_coup hγ_coup
    rw [interactionTerm_def] at hle_inter; linarith
  exact TauCeti.WassersteinSpace.isOptimalCoupling_of_integral_le_dist_sq hγ_coup hle_dist

/-- Sequential continuity of the Wasserstein interaction term `interactionTerm ν μ` under strong
`W₂` convergence in the first marginal `ν` and weak `𝒫₂^w(H)` convergence in the second `μ`. -/
theorem tendsto_interactionTerm_of_tendsto_strong_weak
    {νs : ℕ → TauCeti.WassersteinSpace 2 H} {ν : TauCeti.WassersteinSpace 2 H}
    (hν : Tendsto νs atTop (𝓝 ν))
    {μs : ℕ → TauCeti.WassersteinSpace 2 H} {μ : TauCeti.WassersteinSpace 2 H}
    (hμ : Tendsto μs atTop (@nhds _ (weakWassersteinTopology H) μ)) :
    Tendsto (fun n ↦ interactionTerm (νs n) (μs n)) atTop (𝓝 (interactionTerm ν μ)) := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  refine Filter.tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
  let νs' : ℕ → TauCeti.WassersteinSpace 2 H := νs ∘ ψ
  let μs' : ℕ → TauCeti.WassersteinSpace 2 H := μs ∘ ψ
  have hν' : Tendsto νs' atTop (𝓝 ν) := hν.comp hψ
  have hμ' : Tendsto μs' atTop (@nhds _ (weakWassersteinTopology H) μ) := hμ.comp hψ
  obtain ⟨hμ'_narrow, hμ'_bdd⟩ := tendsto_weakWassersteinTopology_iff_narrow_and_bddAbove.1 hμ'
  obtain ⟨S, hS⟩ := hμ'_bdd
  let M : ℝ := max S 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hμ'_le (k : ℕ) : secondMomentSq (μs' k) ≤ M := (hS ⟨k, rfl⟩).trans (le_max_left _ _)
  choose γm hγm_opt using fun k ↦ exists_isOptimalCoupling_sq (νs' k) (μs' k)
  let γs' : ℕ → StrongWeakCoupling H := fun k ↦
    ⟨γm k, (hγm_opt k).toIsCoupling.isProbabilityMeasure,
      ((hγm_opt k).toIsCoupling.integrable_comp_fst (integrable_norm_sq (νs' k))).add
        ((hγm_opt k).toIsCoupling.integrable_comp_snd (integrable_norm_sq (μs' k)))⟩
  let ps : ℕ → ProbabilityMeasure (H × WeakBilin (innerₗ H)) :=
    fun k ↦ toStrongWeakProbabilityMeasure (γs' k)
  have hν'_prob : Tendsto (fun k ↦ (νs' k : ProbabilityMeasure H)) atTop
      (𝓝 (ν : ProbabilityMeasure H)) :=
    (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto ν).comp hν'
  have htight := TauCeti.isTightMeasureSet_range_of_tendsto hν'_prob
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  have hK₀ (m : ℕ) : ∃ K₀ : Set H, IsCompact K₀ ∧ ∀ k,
      ((νs' k : ProbabilityMeasure H) : Measure H) K₀ᶜ ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    obtain ⟨K₀, hK₀_c, hK₀_m⟩ := htight (ENNReal.ofReal (1 / ((m : ℝ) + 1)))
      (ENNReal.ofReal_pos.2 (by positivity))
    exact ⟨K₀, hK₀_c, fun k ↦ hK₀_m _ ⟨k, rfl⟩⟩
  choose K₀ hK₀_comp hK₀_le using hK₀
  let K₁ : ℕ → Set H := Set.accumulate K₀
  have hK₁_comp (m : ℕ) : IsCompact (K₁ m) :=
    (Set.finite_le_nat m).isCompact_biUnion fun i _ ↦ hK₀_comp i
  let B : ℕ → Set (WeakBilin (innerₗ H)) := fun m ↦ {y | ‖(toWeak H).symm y‖ ≤ (m : ℝ) + 1}
  have hB_comp (m : ℕ) : IsCompact (B m) := isCompact_weak_closedBall ((m : ℝ) + 1)
  have hB_mono : Monotone B := fun a b hab y (hy : ‖(toWeak H).symm y‖ ≤ (a : ℝ) + 1) ↦
    hy.trans (by linarith [show (a : ℝ) ≤ (b : ℝ) from by exact_mod_cast hab])
  let K : ℕ → Set (H × WeakBilin (innerₗ H)) := fun m ↦ K₁ m ×ˢ B m
  have hK_comp (m : ℕ) : IsCompact (K m) := (hK₁_comp m).prod (hB_comp m)
  have hK_mono : Monotone K :=
    fun a b hab ↦ Set.prod_mono (Set.monotone_accumulate hab) (hB_mono hab)
  have hK_met (m : ℕ) : MetrizableSpace (K m) := by
    have : MetrizableSpace (K₁ m) := inferInstance
    have : MetrizableSpace (B m) := metrizableSpace_weak_closedBall ((m : ℝ) + 1)
    exact (Homeomorph.Set.prod (K₁ m) (B m)).isEmbedding.metrizableSpace
  let u : ℕ → ℝ≥0 := fun m ↦ ⟨1 / ((m : ℝ) + 1) + M / ((m : ℝ) + 1) ^ 2, by positivity⟩
  have hu : Tendsto u atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have hden1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hden2 := (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hden1
    change Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) + M / ((m : ℝ) + 1) ^ 2) atTop (𝓝 0)
    rw [← add_zero (0 : ℝ)]
    exact (tendsto_const_nhds.div_atTop hden1).add (tendsto_const_nhds.div_atTop hden2)
  have hps_fst (k : ℕ) : (ps k : Measure (H × WeakBilin (innerₗ H))).fst =
      ((νs' k : ProbabilityMeasure H) : Measure H) := by
    dsimp [ps]; rw [toStrongWeakProbabilityMeasure_def, Measure.fst,
      Measure.map_map measurable_fst measurable_toSW]
    exact (hγm_opt k).toIsCoupling.fst_eq
  have hps_snd (k : ℕ) : (ps k : Measure (H × WeakBilin (innerₗ H))).snd =
      (toWeakProbabilityMeasure (μs' k) : Measure (WeakBilin (innerₗ H))) := by
    dsimp [ps]; rw [toStrongWeakProbabilityMeasure_def, Measure.snd,
      Measure.map_map measurable_snd measurable_toSW, toWeakProbabilityMeasure_def]
    have hcomp : (Prod.snd ∘ fun z : H × H ↦ (z.1, toWeak H z.2)) = toWeak H ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_toWeak measurable_snd, ← Measure.snd,
      (hγm_opt k).toIsCoupling.snd_eq]
  have hps (m k : ℕ) : ps k (K m)ᶜ ≤ u m := by
    rw [← NNReal.coe_le_coe]
    change (ps k : Measure (H × WeakBilin (innerₗ H))).real (K m)ᶜ ≤
      1 / ((m : ℝ) + 1) + M / ((m : ℝ) + 1) ^ 2
    have hsub : (K m)ᶜ ⊆ ((K₁ m)ᶜ ×ˢ univ) ∪ (univ ×ˢ (B m)ᶜ) := fun z hz ↦ by
      by_cases hz1 : z.1 ∈ K₁ m
      · exact Or.inr ⟨trivial, fun hz2 ↦ hz ⟨hz1, hz2⟩⟩
      · exact Or.inl ⟨hz1, trivial⟩
    have hle1 : (ps k : Measure (H × WeakBilin (innerₗ H))).real ((K₁ m)ᶜ ×ˢ univ) ≤
        1 / ((m : ℝ) + 1) := by
      have hpre : (K₁ m)ᶜ ×ˢ (univ : Set (WeakBilin (innerₗ H))) = Prod.fst ⁻¹' (K₁ m)ᶜ := by
        ext z; simp
      rw [hpre, Measure.real, ← Measure.fst_apply (hK₁_comp m).isClosed.measurableSet.compl,
        hps_fst k]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono (compl_subset_compl.2 (Set.subset_accumulate (x := m)))).trans (hK₀_le m k))
    have hle2 : (ps k : Measure (H × WeakBilin (innerₗ H))).real (univ ×ˢ (B m)ᶜ) ≤
        M / ((m : ℝ) + 1) ^ 2 := by
      have hpre : (univ : Set H) ×ˢ (B m)ᶜ = Prod.snd ⁻¹' (B m)ᶜ := by ext z; simp
      rw [hpre, Measure.real, ← Measure.snd_apply (hB_comp m).isClosed.measurableSet.compl,
        hps_snd k, ← Measure.real]
      exact (measureReal_weakClosedBall_compl_le (μs' k) (by positivity)).trans
        (div_le_div_of_nonneg_right (hμ'_le k) (sq_nonneg _))
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (add_le_add hle1 hle2)
  obtain ⟨p, φ, hφ_mono, hφ_lim⟩ :=
    exists_subseq_tendsto_probabilityMeasure_of_tight_exhaustion bcf_separatesPoints_prod_weakBilin
      (fun _ _ h ↦ eq_of_forall_integral_boundedContinuousFunction_prod_weakBilin h)
      hu hK_comp hK_mono hK_met ps hps
  let ofSW : H × WeakBilin (innerₗ H) → H × H := fun z ↦ (z.1, (toWeak H).symm z.2)
  let γ_meas : Measure (H × H) := (p : Measure (H × WeakBilin (innerₗ H))).map ofSW
  have hγ_fst : γ_meas.fst = ((ν : ProbabilityMeasure H) : Measure H) := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hφ_lim continuous_fst
    have h2 : Tendsto (fun i ↦ (ps (φ i)).map Prod.fst) atTop
        (𝓝 (ν : ProbabilityMeasure H)) := by
      have heq (k : ℕ) : (ps k).map Prod.fst = (νs' k : ProbabilityMeasure H) := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_map, ← Measure.fst, hps_fst k]
      simp_rw [heq]; exact hν'_prob.comp hφ_mono.tendsto_atTop
    have hp_fst : p.map Prod.fst = (ν : ProbabilityMeasure H) := tendsto_nhds_unique h1 h2
    have hcomp : Prod.fst ∘ ofSW = Prod.fst := rfl
    dsimp [γ_meas]; rw [Measure.fst, Measure.map_map measurable_fst measurable_ofSW, hcomp,
      ← ProbabilityMeasure.toMeasure_map, hp_fst]
  have hγ_snd : γ_meas.snd = ((μ : ProbabilityMeasure H) : Measure H) := by
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hφ_lim continuous_snd
    have h2 : Tendsto (fun i ↦ (ps (φ i)).map Prod.snd) atTop
        (𝓝 (toWeakProbabilityMeasure μ)) := by
      have heq (k : ℕ) : (ps k).map Prod.snd = toWeakProbabilityMeasure (μs' k) := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_map, ← Measure.snd, hps_snd k]
      simp_rw [heq]; exact hμ'_narrow.comp hφ_mono.tendsto_atTop
    have hp_snd : p.map Prod.snd = toWeakProbabilityMeasure μ :=
      eq_of_forall_integral_boundedContinuousFunction_weakBilin fun f ↦ tendsto_nhds_unique
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h1) f)
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h2) f)
    have hcomp : Prod.snd ∘ ofSW = (toWeak H).symm ∘ Prod.snd := rfl
    have hid : (toWeak H).symm ∘ toWeak H = id := by
      ext x; change (toWeak H).symm (toWeak H x) = x; exact LinearEquiv.symm_apply_apply _ _
    dsimp [γ_meas]; rw [Measure.snd, Measure.map_map measurable_snd measurable_ofSW, hcomp,
      ← Measure.map_map measurable_toWeak_symm measurable_snd, ← ProbabilityMeasure.toMeasure_map,
      hp_snd, toWeakProbabilityMeasure_def,
      Measure.map_map measurable_toWeak_symm measurable_toWeak, hid, Measure.map_id]
  have hγ_coup : TauCeti.IsCoupling γ_meas ((ν : ProbabilityMeasure H) : Measure H)
      ((μ : ProbabilityMeasure H) : Measure H) := ⟨hγ_fst, hγ_snd⟩
  let γ_lim : StrongWeakCoupling H :=
    ⟨γ_meas, hγ_coup.isProbabilityMeasure,
      (hγ_coup.integrable_comp_fst (integrable_norm_sq ν)).add
        (hγ_coup.integrable_comp_snd (integrable_norm_sq μ))⟩
  have hγ_sw_eq : toStrongWeakProbabilityMeasure γ_lim = p := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [toStrongWeakProbabilityMeasure_def]
    change γ_meas.map (fun z : H × H ↦ (z.1, toWeak H z.2)) = _
    have hid : ((fun z : H × H ↦ (z.1, toWeak H z.2)) ∘ ofSW) = id := by
      ext z <;> [rfl; exact LinearEquiv.apply_symm_apply _ _]
    dsimp [γ_meas]; rw [Measure.map_map measurable_toSW measurable_ofSW, hid, Measure.map_id]
  have hγ_lim_sub : Tendsto (fun i ↦ toStrongWeakProbabilityMeasure (γs' (φ i))) atTop
      (𝓝 (toStrongWeakProbabilityMeasure γ_lim)) := by rw [hγ_sw_eq]; exact hφ_lim
  have hγ_lim_opt := isOptimalCoupling_of_tendsto_strong_weak
    (hν'.comp hφ_mono.tendsto_atTop) (hμ'.comp hφ_mono.tendsto_atTop)
    (fun i ↦ hγm_opt (φ i)) hγ_coup hγ_lim_sub
  have hfst_sub :
      Tendsto (fun i ↦ ∫ z, ‖z.1‖ ^ 2 ∂(γs' (φ i)).1) atTop (𝓝 (∫ z, ‖z.1‖ ^ 2 ∂γ_lim.1)) := by
    have heq_i (i : ℕ) : ∫ z, ‖z.1‖ ^ 2 ∂(γs' (φ i)).1 = dist (νs' (φ i)) zeroDirac ^ 2 := by
      rw [integral_fst_norm_sq_of_coup (hγm_opt (φ i)).toIsCoupling,
        secondMomentSq_eq_dist_sq_dirac]
    have heq_γ : ∫ z, ‖z.1‖ ^ 2 ∂γ_lim.1 = dist ν zeroDirac ^ 2 := by
      rw [integral_fst_norm_sq_of_coup hγ_coup, secondMomentSq_eq_dist_sq_dirac]
    simp_rw [heq_i, heq_γ]; exact ((hν'.comp hφ_mono.tendsto_atTop).dist tendsto_const_nhds).pow 2
  have hsnd_sub : BddAbove (Set.range fun i ↦ ∫ z, ‖z.2‖ ^ 2 ∂(γs' (φ i)).1) := by
    refine ⟨M, ?_⟩; rintro _ ⟨i, rfl⟩; dsimp only [γs']
    rw [integral_snd_norm_sq_of_coup (hγm_opt (φ i)).toIsCoupling]; exact hμ'_le (φ i)
  have hγ_sw := tendsto_strongWeakCoupling_iff.2 ⟨hγ_lim_sub, hfst_sub, hsnd_sub⟩
  have hinter_sub :
      Tendsto (fun i ↦ interactionTerm (νs' (φ i)) (μs' (φ i))) atTop
        (𝓝 (interactionTerm ν μ)) := by
    have hlim := (tendsto_strongWeakCouplingTopology_iff.1 hγ_sw)
      (fun z : H × H ↦ -2 * ⟪z.1, z.2⟫) isStrongWeakSubquadraticTest_neg_two_inner
    have heq_i (i : ℕ) :
        ∫ z, (-2 * ⟪z.1, z.2⟫) ∂(γs' (φ i)).1 = interactionTerm (νs' (φ i)) (μs' (φ i)) :=
      (interactionTerm_eq_integral_neg_two_inner (hγm_opt (φ i))).symm
    have heq_γ : ∫ z, (-2 * ⟪z.1, z.2⟫) ∂γ_lim.1 = interactionTerm ν μ :=
      (interactionTerm_eq_integral_neg_two_inner hγ_lim_opt).symm
    simpa only [heq_i, heq_γ] using hlim
  exact ⟨φ, hinter_sub⟩

/-- Sequential lower semicontinuity of the generalized Wasserstein barycenter energy functional
with respect to the weak Wasserstein topology `𝒫₂^w(H)` when `λ` has unit signed mass and finite
signed second moment. -/
theorem barycenterEnergy_le_liminf_of_tendsto_weakWassersteinTopology
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass : signedTotalMass lam = 1) (hlam : HasFiniteSignedSecondMoment lam)
    {μs : ℕ → TauCeti.WassersteinSpace 2 H} {μ : TauCeti.WassersteinSpace 2 H}
    (hμ : Tendsto μs atTop (@nhds _ (weakWassersteinTopology H) μ)) :
    barycenterEnergy lam μ ≤ liminf (fun n ↦ barycenterEnergy lam (μs n)) atTop := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  obtain ⟨_, hμ_bdd⟩ := tendsto_weakWassersteinTopology_iff_narrow_and_bddAbove.1 hμ
  obtain ⟨S, hS⟩ := hμ_bdd
  let M : ℝ := max S (secondMomentSq μ)
  have hM_μs (n : ℕ) : secondMomentSq (μs n) ≤ M := (hS ⟨n, rfl⟩).trans (le_max_left _ _)
  let g : TauCeti.WassersteinSpace 2 H → ℝ := fun ν ↦ 2 * secondMomentSq ν + M
  have hbound (n : ℕ) (ν : TauCeti.WassersteinSpace 2 H) :
      ‖secondMomentSq ν + interactionTerm ν (μs n)‖ ≤ g ν := by
    rw [Real.norm_eq_abs]; dsimp [g]
    have h1 := abs_interactionTerm_le ν (μs n)
    have h2 : 0 ≤ secondMomentSq ν := secondMomentSq_nonneg ν
    have h3 := hM_μs n
    calc |secondMomentSq ν + interactionTerm ν (μs n)|
        ≤ |secondMomentSq ν| + |interactionTerm ν (μs n)| := abs_add_le _ _
      _ ≤ secondMomentSq ν + (secondMomentSq ν + secondMomentSq (μs n)) := by
          rw [abs_of_nonneg h2]; exact add_le_add le_rfl h1
      _ ≤ 2 * secondMomentSq ν + M := by linarith
  have hpt (ν : TauCeti.WassersteinSpace 2 H) :
      Tendsto (fun n ↦ secondMomentSq ν + interactionTerm ν (μs n)) atTop
        (𝓝 (secondMomentSq ν + interactionTerm ν μ)) :=
    tendsto_const_nhds.add (tendsto_interactionTerm_of_tendsto_strong_weak tendsto_const_nhds hμ)
  have hpos_lim :
      Tendsto (fun n ↦ ∫ ν, (secondMomentSq ν + interactionTerm ν (μs n)) ∂posPart lam) atTop
        (𝓝 (∫ ν, (secondMomentSq ν + interactionTerm ν μ) ∂posPart lam)) :=
    tendsto_integral_of_dominated_convergence g
      (fun n ↦ (hlam.integrable_posPart.add
        (integrable_interactionTerm_posPart hlam (μs n))).aestronglyMeasurable)
      ((hlam.integrable_posPart.const_mul 2).add (integrable_const M))
      (fun n ↦ .of_forall (hbound n)) (.of_forall hpt)
  have hneg_lim :
      Tendsto (fun n ↦ ∫ ν, (secondMomentSq ν + interactionTerm ν (μs n)) ∂negPart lam) atTop
        (𝓝 (∫ ν, (secondMomentSq ν + interactionTerm ν μ) ∂negPart lam)) :=
    tendsto_integral_of_dominated_convergence g
      (fun n ↦ (hlam.integrable_negPart.add
        (integrable_interactionTerm_negPart hlam (μs n))).aestronglyMeasurable)
      ((hlam.integrable_negPart.const_mul 2).add (integrable_const M))
      (fun n ↦ .of_forall (hbound n)) (.of_forall hpt)
  let I : ℕ → ℝ := fun n ↦
    (∫ ν, (secondMomentSq ν + interactionTerm ν (μs n)) ∂posPart lam) -
      (∫ ν, (secondMomentSq ν + interactionTerm ν (μs n)) ∂negPart lam)
  let I₀ : ℝ :=
    (∫ ν, (secondMomentSq ν + interactionTerm ν μ) ∂posPart lam) -
      (∫ ν, (secondMomentSq ν + interactionTerm ν μ) ∂negPart lam)
  have hdiff_lim : Tendsto I atTop (𝓝 I₀) := hpos_lim.sub hneg_lim
  have hu1 : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ secondMomentSq (μs n)) :=
    ⟨0, eventually_map.2 (.of_forall fun n ↦ secondMomentSq_nonneg (μs n))⟩
  have hu2 : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ secondMomentSq (μs n)) :=
    ⟨M, eventually_map.2 (.of_forall hM_μs)⟩
  have hv1 : IsBoundedUnder (· ≥ ·) atTop I :=
    ⟨I₀ - 1, eventually_map.2 ((hdiff_lim.eventually (lt_mem_nhds (sub_one_lt I₀))).mono
      fun _ h ↦ h.le)⟩
  have hv2 : IsCoboundedUnder (· ≥ ·) atTop I :=
    ⟨I₀ + 1, fun a ha ↦ let ⟨_, h1, h2⟩ := ((hdiff_lim.eventually
      (gt_mem_nhds (lt_add_one I₀))).and ha).exists; h2.trans h1.le⟩
  have hadd := le_liminf_add hu1 hu2 hv1 hv2
  have hmom := secondMomentSq_le_liminf_of_tendsto_weakWassersteinTopology hμ
  rw [hdiff_lim.liminf_eq] at hadd
  have hfun_eq : (fun n ↦ barycenterEnergy lam (μs n)) = (fun n ↦ secondMomentSq (μs n)) + I :=
    funext fun n ↦ barycenterEnergy_eq_secondMomentSq_add_integral_interactionTerm hmass hlam (μs n)
  rw [barycenterEnergy_eq_secondMomentSq_add_integral_interactionTerm hmass hlam μ, hfun_eq]
  exact (add_le_add_left hmom I₀).trans (by linarith)

/-- Existence of a global minimizer of the generalized Wasserstein barycenter energy functional
on `𝒫₂(H)` for any signed measure `λ` of unit total mass and finite signed second moment. -/
theorem exists_minimizer_barycenterEnergy
    {lam : SignedMeasure (TauCeti.WassersteinSpace 2 H)}
    (hmass : signedTotalMass lam = 1) (hlam : HasFiniteSignedSecondMoment lam) :
    ∃ μ_bar : TauCeti.WassersteinSpace 2 H,
      ∀ μ, barycenterEnergy lam μ_bar ≤ barycenterEnergy lam μ := by
  have : Nonempty (TauCeti.WassersteinSpace 2 H) := ⟨zeroDirac⟩
  let C₀ : ℝ := -((1 + 2 * totalVariationMass lam) * totalVariationSecondMomentSq lam)
  have hbdd_below : BddBelow (Set.range fun μ : TauCeti.WassersteinSpace 2 H ↦
      barycenterEnergy lam μ) := by
    refine ⟨C₀, ?_⟩; rintro _ ⟨μ, rfl⟩
    have hlow := lower_bound_barycenterEnergy hmass hlam μ
    have hmom : 0 ≤ secondMomentSq μ := secondMomentSq_nonneg μ
    dsimp [C₀]; linarith
  let E_inf : ℝ := ⨅ μ : TauCeti.WassersteinSpace 2 H, barycenterEnergy lam μ
  have hex_seq (n : ℕ) :
      ∃ μ : TauCeti.WassersteinSpace 2 H, barycenterEnergy lam μ < E_inf + 1 / ((n : ℝ) + 1) := by
    by_contra hall; push Not at hall
    have hle : E_inf + 1 / ((n : ℝ) + 1) ≤ E_inf := le_ciInf hall
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose μs hμs using hex_seq
  have hmin_lim : Tendsto (fun n ↦ barycenterEnergy lam (μs n)) atTop (𝓝 E_inf) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle_low : E_inf ≤ barycenterEnergy lam (μs n) := ciInf_le hbdd_below (μs n)
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hμs n]
  have hbdd_mom : BddAbove (secondMomentSq '' Set.range μs) := by
    refine ⟨2 * (E_inf + 1 - C₀), ?_⟩; rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have hlow := lower_bound_barycenterEnergy hmass hlam (μs n)
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hlt := hμs n; dsimp [C₀] at *; linarith
  have hcomp := (isRelativelySeqCompact_weakWasserstein_iff_bddAbove (Set.range μs)).2 hbdd_mom
  obtain ⟨μ_bar, φ, hφ_mono, hφ_lim⟩ :=
    (isRelativelySeqCompact_iff _ _).1 hcomp μs fun n ↦ ⟨n, rfl⟩
  have hlsc := barycenterEnergy_le_liminf_of_tendsto_weakWassersteinTopology hmass hlam hφ_lim
  have hsub_lim : Tendsto (fun k ↦ barycenterEnergy lam (μs (φ k))) atTop (𝓝 E_inf) :=
    hmin_lim.comp hφ_mono.tendsto_atTop
  rw [Function.comp_def] at hlsc; rw [hsub_lim.liminf_eq] at hlsc
  exact ⟨μ_bar, fun μ ↦ hlsc.trans (ciInf_le hbdd_below μ)⟩

end ExistenceProofs

end Papers.arxiv_2411_06838
