module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import Papers.arxiv_2404_13429.FourierCollocation
public import Papers.arxiv_2404_13429.PeriodicDefs
public import Papers.arxiv_2404_13429.QuasiperiodicDefs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Variational Constraint Lagrangians (Propositions A.1–A.2 and Corollary A.3)

Formalizes the continuous variational constraint Lagrangians of Appendix A
(`\label{app: Adjoint Conditions and Problem Discretization}`, lines 1148–1217 of
`AhsanDankowiczKuehn.tex` in `arXiv:2404.13429v1`) under standard Lean axioms: Proposition A.1,
Proposition A.2 (`\label{prop: quasi}`), Corollary A.3 (`\label{cor:lambdaphi}`), and
unconditional transversality witnesses for the periodic and quasiperiodic phase conditions.
The Fourier-collocation discretization (Proposition A.6 and Corollary A.7) is formalized in
`Papers.«arxiv-2404.13429».DiscreteVariationalAdjoint`.

## Source correspondence
- `arXiv:2404.13429v1`, Appendix A (lines 1148–1217): Propositions A.1 and A.2; Corollary A.3;
  transversality matrix `\label{eq:transversality}`.

-/

public section

open Filter Set MeasureTheory intervalIntegral ContinuousLinearMap
open scoped Matrix Matrix.Norms.Operator Kronecker RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2404_13429

/-! ### Part 0: Parametric Integral Calculus & Torus Euler–Lagrange Equivalence -/

section VariationalHelpers

theorem IsZPeriodic.comp_sub {m : ℕ} {α : Type*} {g : (Fin m → ℝ) → α}
    (hg : IsZPeriodic g) (ρ : Fin m → ℝ) : IsZPeriodic (fun φ ↦ g (φ - ρ)) := fun k φ ↦ by
  have hk : φ + (fun i ↦ (k i : ℝ)) - ρ = (φ - ρ) + fun i ↦ (k i : ℝ) := by ext i; simp; ring
  dsimp; rw [hk, hg k (φ - ρ)]

private theorem contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) :
    ContDiff ℝ 1 (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  refine Finset.induction_on s (by simp [contDiff_const]) (fun a t ha ih hft ↦ ?_) hf
  simp_rw [Finset.prod_insert ha]
  exact (hft a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))

theorem continuous_finset_sum_fn {α : Type*} [TopologicalSpace α] {ι : Type*} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  refine Finset.induction_on s (by simp [continuous_const]) (fun a t ha ih hft ↦ ?_) hf
  simp_rw [Finset.sum_insert ha]
  exact (hft a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))

theorem torusIntegral_finset_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin m → ℝ) → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    torusIntegral (fun φ ↦ ∑ i ∈ s, f i φ) = ∑ i ∈ s, torusIntegral (f i) := by
  classical
  refine Finset.induction_on s (by simp) (fun a t ha ih hft ↦ ?_) hf
  simp_rw [Finset.sum_insert ha]
  rw [torusIntegral_add (hft a (Finset.mem_insert_self a t))
    (continuous_finset_sum_fn t fun i hi ↦ hft i (Finset.mem_insert_of_mem hi)),
    ih fun i hi ↦ hft i (Finset.mem_insert_of_mem hi)]

private theorem continuous_zero_one_integral {α : Type*} [TopologicalSpace α] (F : α → ℝ → ℝ)
    (hF : Continuous (fun p : α × ℝ ↦ F p.1 p.2)) : Continuous (fun a ↦ ∫ t in (0 : ℝ)..1, F a t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := F) hF 0 1

private theorem hasDerivAt_setIntegral_of_continuous {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} {S K : Set α} (hS_meas : MeasurableSet S) (hS_fin : μ S ≠ ⊤) (hK : IsCompact K)
    (hSK : S ⊆ K) {F F' : ℝ × α → ℝ} (hF_cont : Continuous F) (hF'_cont : Continuous F')
    (hdiff : ∀ ε a, HasDerivAt (fun r ↦ F (r, a)) (F' (ε, a)) ε) (ε₀ : ℝ) :
    HasDerivAt (fun ε ↦ ∫ a in S, F (ε, a) ∂μ) (∫ a in S, F' (ε₀, a) ∂μ) ε₀ := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall ε₀ 1).prod hK).exists_bound_of_continuousOn
    hF'_cont.continuousOn
  have hF0 : Continuous (fun a ↦ F (ε₀, a)) := hF_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hF0.continuousOn
  have hF0_int : IntegrableOn (fun a ↦ F (ε₀, a)) S μ :=
    Integrable.mono' (integrableOn_const (C := C₀) hS_fin) hF0.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem hS_meas] with a ha; exact hC₀ a (hSK ha))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun ε a ↦ F (ε, a))
    (Metric.closedBall_mem_nhds ε₀ zero_lt_one) (Eventually.of_forall fun _ ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hF0_int (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hS_meas] with a ha ε hε; exact hC (ε, a) ⟨hε, hSK ha⟩)
    (integrableOn_const (C := C) hS_fin) (Eventually.of_forall fun a ε _ ↦ hdiff ε a)).2

private theorem hasDerivAt_zero_one_integral {H H' : ℝ × ℝ → ℝ} (hH_cont : Continuous H)
    (hH'_cont : Continuous H') (hdiff : ∀ ε t, HasDerivAt (fun r ↦ H (r, t)) (H' (ε, t)) ε)
    (ε₀ : ℝ) : HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..1, H (ε, t))
      (∫ t in (0 : ℝ)..1, H' (ε₀, t)) ε₀ := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact hasDerivAt_setIntegral_of_continuous measurableSet_Ioc (by simp)
    isCompact_Icc Ioc_subset_Icc_self hH_cont hH'_cont hdiff ε₀

theorem hasDerivAt_torusIntegral {m : ℕ} {G G' : ℝ × (Fin m → ℝ) → ℝ}
    (hG_cont : Continuous G) (hG'_cont : Continuous G')
    (hdiff : ∀ ε φ, HasDerivAt (fun r ↦ G (r, φ)) (G' (ε, φ)) ε) (ε₀ : ℝ) :
    HasDerivAt (fun ε ↦ torusIntegral (fun φ ↦ G (ε, φ)))
      (torusIntegral (fun φ ↦ G' (ε₀, φ))) ε₀ := by
  simp_rw [torusIntegral_def]
  exact hasDerivAt_setIntegral_of_continuous (measurableSet_torusBox m) (by simp)
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (fun φ hφ i hi ↦ by rw [torusBox_def] at hφ; exact Ioc_subset_Icc_self (hφ i hi))
    hG_cont hG'_cont hdiff ε₀

private noncomputable def periodicScalarBump (δ : ℝ) (hδ_pos : 0 < δ) (s : ℝ) : ℝ :=
  (⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩ : ContDiffBump (1 / 2 : ℝ)) (Int.fract s)

private theorem contDiff_periodicScalarBump {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) :
    ContDiff ℝ 1 (periodicScalarBump δ hδ_pos) := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hfx : Int.fract x = 0
  · have hx_int : ((⌊x⌋ : ℤ) : ℝ) = x := by linarith [Int.floor_add_fract x]
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 8)] with y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    change b (Int.fract y) = 0; refine b.zero_of_le_dist ?_; rw [Real.dist_eq]
    by_cases hxy : x ≤ y
    · rw [Int.fract, Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩, hx_int,
        abs_of_neg (by linarith)]; linarith
    · have hfl : ⌊y⌋ = ⌊x⌋ - 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [show Int.fract y = y - x + 1 by rw [Int.fract, hfl]; push_cast; linarith,
        abs_of_pos (by linarith)]; linarith
  · have hr_pos : 0 < min (Int.fract x) (1 - Int.fract x) :=
      lt_min (lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hfx)) (sub_pos.mpr (Int.fract_lt_one x))
    refine (b.contDiff.contDiffAt.comp x (contDiffAt_id.sub
      (contDiffAt_const (c := (⌊x⌋ : ℝ))))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds x hr_pos] with y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have hr1 := min_le_left (Int.fract x) (1 - Int.fract x)
    have hr2 := min_le_right (Int.fract x) (1 - Int.fract x)
    have hfr_x : x - (⌊x⌋ : ℝ) = Int.fract x := rfl
    change b (Int.fract y) = b (y - (⌊x⌋ : ℝ))
    rw [Int.fract, Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩]

private theorem not_pos_of_forall_contDiff_torusIntegral_mul_eq_zero {m : ℕ}
    {f : (Fin m → ℝ) → ℝ} (hf_cont : Continuous f) (hf_per : IsZPeriodic f)
    (hf_zero : ∀ ψ : (Fin m → ℝ) → ℝ, ContDiff ℝ 1 ψ → IsZPeriodic ψ →
      torusIntegral (fun φ ↦ ψ φ * f φ) = 0) (φ₀ : Fin m → ℝ) : ¬ 0 < f φ₀ := fun hf0 ↦ by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := φ₀))
    (f φ₀ / 2) (half_pos hf0)
  let δ : ℝ := min δ₀ (1 / 4); have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  let ψ : (Fin m → ℝ) → ℝ := fun φ ↦ ∏ i : Fin m, periodicScalarBump δ hδ_pos (φ i - φ₀ i + 1 / 2)
  have hψ_sm : ContDiff ℝ 1 ψ := contDiff_finset_prod Finset.univ fun i _ ↦
    (contDiff_periodicScalarBump hδ_pos (min_le_right _ _)).comp
      (((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).sub contDiff_const).add contDiff_const)
  have hψ_per : IsZPeriodic ψ := fun k φ ↦ Finset.prod_congr rfl fun i _ ↦ by
    dsimp [ψ, periodicScalarBump]
    rw [show (φ i + (k i : ℝ)) - φ₀ i + 1 / 2 = (φ i - φ₀ i + 1 / 2) + (k i : ℝ) by ring,
      Int.fract_add_intCast]
  have hnn : ∀ φ, 0 ≤ ψ φ * f φ := fun φ ↦ by
    by_cases hall : ∀ i : Fin m, dist (Int.fract (φ i - φ₀ i + 1 / 2)) (1 / 2) < δ
    · let k : Fin m → ℤ := fun i ↦ ⌊φ i - φ₀ i + 1 / 2⌋
      have hdist : dist (φ - fun j ↦ (k j : ℝ)) φ₀ < δ := (dist_pi_lt_iff hδ_pos).mpr fun i ↦ by
        have hfr : (φ - fun j ↦ (k j : ℝ)) i - φ₀ i = Int.fract (φ i - φ₀ i + 1 / 2) - 1 / 2 := by
          dsimp only [Pi.sub_apply, k]; rw [Int.fract]; ring
        simpa only [Real.dist_eq, hfr] using hall i
      have hlt := hδ₀ (hdist.trans_le (min_le_left _ _))
      rw [hf_per.sub_int k φ, Real.dist_eq, abs_lt] at hlt
      exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ b.nonneg' _) (by linarith)
    · push Not at hall; obtain ⟨i, hi⟩ := hall
      have h0 : ψ φ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (b.zero_of_le_dist hi)
      rw [h0, zero_mul]
  have hz := eq_zero_of_torusIntegral_eq_zero (g := fun φ ↦ ψ φ * f φ)
    (hψ_sm.continuous.mul hf_cont) (fun k φ ↦ by dsimp; rw [hψ_per k φ, hf_per k φ]) hnn
    (hf_zero ψ hψ_sm hψ_per) φ₀
  have hψ1 : ψ φ₀ = 1 := Finset.prod_eq_one fun i _ ↦ by
    dsimp [ψ, periodicScalarBump]
    rw [sub_self, zero_add, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
    exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hδ_pos).le)
  nlinarith

private theorem eq_zero_of_forall_contDiff_torusIntegral_inner_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    {u : (Fin m → ℝ) → E} (hu_cont : Continuous u) (hu_per : IsZPeriodic u)
    (hzero : ∀ (ψ : (Fin m → ℝ) → ℝ) (v : E), ContDiff ℝ 1 ψ → IsZPeriodic ψ →
      torusIntegral (fun φ ↦ ⟪u φ, ψ φ • v⟫) = 0) : ∀ φ, u φ = 0 := fun φ₀ ↦ by
  by_contra hne
  exact not_pos_of_forall_contDiff_torusIntegral_mul_eq_zero (f := fun φ ↦ ⟪u φ, u φ₀⟫)
    (continuous_inner.comp (hu_cont.prodMk continuous_const))
    (fun k φ ↦ by have huk := hu_per k φ; dsimp; rw [huk])
    (fun ψ hψ_sm hψ_per ↦ by
      simpa only [real_inner_smul_right] using hzero ψ (u φ₀) hψ_sm hψ_per)
    φ₀ (real_inner_self_pos.mpr hne)

private theorem contDiff_uncurry_deriv_snd {α E : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : α → ℝ → E}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) : Continuous (fun p : α × ℝ ↦ deriv (g p.1) p.2) := by
  let L : ℝ →L[ℝ] α × ℝ := (0 : ℝ →L[ℝ] α).prod (ContinuousLinearMap.id ℝ ℝ)
  have hlin : ∀ (a : α) (t : ℝ), HasDerivAt (fun s : ℝ ↦ (a, s)) (0, 1) t := fun a t ↦ by
    simpa [L] using (L.hasDerivAt (x := t)).const_add (a, (0 : ℝ))
  rw [show (fun p : α × ℝ ↦ deriv (g p.1) p.2) =
      fun p ↦ fderiv ℝ (Function.uncurry g) p (0, 1) from funext fun ⟨a, t⟩ ↦
    ((hg.differentiable one_ne_zero (a, t)).hasFDerivAt.comp_hasDerivAt t (hlin a t)).deriv]
  exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem eq_zero_on_torus_Icc_of_forall_doubleIntegral_inner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    {u : (Fin m → ℝ) → ℝ → E} (hu_cont : Continuous (Function.uncurry u))
    (hu_per : ∀ t, IsZPeriodic (fun φ ↦ u φ t))
    (hzero : ∀ (ψ_φ : (Fin m → ℝ) → ℝ) (ψ_t : ℝ → ℝ) (v : E),
      ContDiff ℝ 1 ψ_φ → IsZPeriodic ψ_φ → ContDiff ℝ 1 ψ_t → ψ_t 0 = 0 → ψ_t 1 = 0 →
      torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪u φ t, (ψ_φ φ * ψ_t t) • v⟫) = 0) :
    ∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1, u φ t = 0 := fun φ₀ t₀ ht₀ ↦ by
  have hIoo : Set.Ioo (0 : ℝ) 1 ⊆ {t | u φ₀ t = 0} := fun c hc ↦ by
    by_contra hne
    let f : ℝ → ℝ := fun t ↦ ⟪u φ₀ t, u φ₀ c⟫
    have hf : Continuous f := continuous_inner.comp
      ((hu_cont.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
    have hfc : 0 < f c := real_inner_self_pos.mpr hne
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hf.continuousAt (f c / 2) (half_pos hfc)
    let m₀ : ℝ := min δ₀ (min c (1 - c))
    have hm₀_pos : 0 < m₀ := lt_min hδ₀_pos (lt_min hc.1 (sub_pos.mpr hc.2))
    let δ : ℝ := m₀ / 2; have hδ_pos : 0 < δ := half_pos hm₀_pos
    have hδ_lt : δ < δ₀ := (half_lt_self hm₀_pos).trans_le (min_le_left _ _)
    have hδ_c : δ ≤ c :=
      (half_lt_self hm₀_pos).le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_1 : δ ≤ 1 - c :=
      (half_lt_self hm₀_pos).le.trans ((min_le_right _ _).trans (min_le_right _ _))
    let b : ContDiffBump c := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
    have hb0 : b 0 = 0 := b.zero_of_le_dist (by simp [b, Real.dist_eq, abs_of_pos hc.1, hδ_c])
    have hb1 : b 1 = 0 := b.zero_of_le_dist (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.2)]; exact hδ_1)
    have hnn : ∀ t, 0 ≤ b t * f t := fun t ↦ by
      by_cases ht : dist t c < δ
      · have hlt := hδ₀ (ht.trans hδ_lt); rw [Real.dist_eq, abs_lt] at hlt
        exact mul_nonneg (b.nonneg' t) (by linarith)
      · simp [b.zero_of_le_dist (not_lt.mp ht)]
    have hbf_int : IntegrableOn (fun t ↦ b t * f t) (Set.Ioc 0 1) volume :=
      ((b.continuous.mul hf).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hsub : Set.Ioc (c - δ / 2) (c + δ / 2) ⊆ Set.Ioc (0 : ℝ) 1 := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h12 : (∫ t in Set.Ioc (c - δ / 2) (c + δ / 2), b t * f t) ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, b t * f t :=
      MeasureTheory.setIntegral_mono_set hbf_int (Eventually.of_forall hnn)
        (Eventually.of_forall fun t ht ↦ hsub ht)
    have h2 : δ * (f c / 2) ≤ ∫ t in Set.Ioc (c - δ / 2) (c + δ / 2), b t * f t := by
      have hc_int : (∫ _ : ℝ in Set.Ioc (c - δ / 2) (c + δ / 2), f c / 2) = δ * (f c / 2) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
        ring
      rw [← hc_int]
      refine MeasureTheory.setIntegral_mono_on
        ((continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
        (hbf_int.mono_set hsub) measurableSet_Ioc fun t ht ↦ ?_
      have hb_one : b t = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp [b]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hlt := hδ₀ (show dist t c < δ₀ by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      rw [Real.dist_eq, abs_lt] at hlt; rw [hb_one, one_mul]; linarith
    have htot_pos : 0 < ∫ t in (0 : ℝ)..1, b t * f t := by
      rw [intervalIntegral.integral_of_le zero_le_one]; linarith [mul_pos hδ_pos (half_pos hfc)]
    exact not_pos_of_forall_contDiff_torusIntegral_mul_eq_zero
      (f := fun φ ↦ ∫ t in (0 : ℝ)..1, b t * ⟪u φ t, u φ₀ c⟫)
      (continuous_zero_one_integral (fun φ t ↦ b t * ⟪u φ t, u φ₀ c⟫)
        ((b.continuous.comp continuous_snd).mul
          (continuous_inner.comp (hu_cont.prodMk continuous_const))))
      (fun k φ ↦ by
        dsimp; simp_rw [show ∀ t, u (φ + fun i ↦ (k i : ℝ)) t = u φ t from fun t ↦ hu_per t k φ])
      (fun ψ_φ hψ_φ hψ_per ↦ by
        simp_rw [show ∀ φ, ψ_φ φ * (∫ t in (0 : ℝ)..1, b t * ⟪u φ t, u φ₀ c⟫) =
            ∫ t in (0 : ℝ)..1, ⟪u φ t, (ψ_φ φ * b t) • u φ₀ c⟫ from fun φ ↦ by
          rw [← intervalIntegral.integral_const_mul]; simp_rw [real_inner_smul_right, mul_assoc]]
        exact hzero ψ_φ b (u φ₀ c) hψ_φ hψ_per b.contDiff hb0 hb1) φ₀ htot_pos
  rw [(closure_Ioo zero_ne_one).symm] at ht₀
  exact (isClosed_eq (hu_cont.comp (continuous_const.prodMk continuous_id))
    continuous_const).closure_subset_iff.mpr hIoo ht₀

theorem hasDerivAt_torus_bulk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {f : E → E} (hf : ContDiff ℝ 2 f) (T : ℝ)
    {γ μ δx : (Fin m → ℝ) → ℝ → E} (hγ : ContDiff ℝ 1 (Function.uncurry γ))
    (hμ : ContDiff ℝ 1 (Function.uncurry μ)) (hδx : ContDiff ℝ 1 (Function.uncurry δx)) (δS : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1,
        ⟪μ φ t, deriv (fun s ↦ γ φ s + ε • δx φ s) t - (T + ε * δS) • f (γ φ t + ε • δx φ t)⟫))
      (-δS * torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪μ φ t, f (γ φ t)⟫) +
        torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1,
          (⟪μ φ t, deriv (δx φ) t⟫ - ⟪μ φ t, T • fderiv ℝ f (γ φ t) (δx φ t)⟫))) 0 := by
  have h20 : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have hdf_cont : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := 1) (by decide)).continuous
  have hdγ_cont := contDiff_uncurry_deriv_snd hγ
  have hdδx_cont := contDiff_uncurry_deriv_snd hδx
  have hd_lin : ∀ (ε : ℝ) (φ : Fin m → ℝ) (t : ℝ),
      deriv (fun s ↦ γ φ s + ε • δx φ s) t = deriv (γ φ) t + ε • deriv (δx φ) t := fun ε φ t ↦
    ((((hγ.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
        t).hasDerivAt).fun_add
      ((((hδx.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
        t).hasDerivAt).const_smul ε)).deriv
  let g : (ℝ × (Fin m → ℝ)) × ℝ → ℝ := fun q ↦
    ⟪μ q.1.2 q.2, deriv (γ q.1.2) q.2 + q.1.1 • deriv (δx q.1.2) q.2 -
      (T + q.1.1 * δS) • f (γ q.1.2 q.2 + q.1.1 • δx q.1.2 q.2)⟫
  let g' : (ℝ × (Fin m → ℝ)) × ℝ → ℝ := fun q ↦
    ⟪μ q.1.2 q.2, deriv (δx q.1.2) q.2 - δS • f (γ q.1.2 q.2 + q.1.1 • δx q.1.2 q.2) -
      (T + q.1.1 * δS) • fderiv ℝ f (γ q.1.2 q.2 + q.1.1 • δx q.1.2 q.2) (δx q.1.2 q.2)⟫
  have hproj : Continuous (fun q : (ℝ × (Fin m → ℝ)) × ℝ ↦ (q.1.2, q.2)) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hε : Continuous (fun q : (ℝ × (Fin m → ℝ)) × ℝ ↦ q.1.1) := continuous_fst.comp continuous_fst
  have harg : Continuous (fun q : (ℝ × (Fin m → ℝ)) × ℝ ↦ γ q.1.2 q.2 + q.1.1 • δx q.1.2 q.2) :=
    (hγ.continuous.comp hproj).add (hε.smul (hδx.continuous.comp hproj))
  have hg_cont : Continuous g := continuous_inner.comp ((hμ.continuous.comp hproj).prodMk
    (((hdγ_cont.comp hproj).add (hε.smul (hdδx_cont.comp hproj))).sub
      ((continuous_const.add (hε.mul continuous_const)).smul (hf.continuous.comp harg))))
  have hg'_cont : Continuous g' := continuous_inner.comp ((hμ.continuous.comp hproj).prodMk
    (((hdδx_cont.comp hproj).sub ((continuous_const (y := δS)).smul (hf.continuous.comp harg))).sub
      ((continuous_const.add (hε.mul continuous_const)).smul
        ((hdf_cont.comp harg).clm_apply (hδx.continuous.comp hproj)))))
  have hd_Bulk := hasDerivAt_torusIntegral
    (G := fun p ↦ ∫ t in (0 : ℝ)..1, g (p, t)) (G' := fun p ↦ ∫ t in (0 : ℝ)..1, g' (p, t))
    (continuous_zero_one_integral (fun p t ↦ g (p, t)) hg_cont)
    (continuous_zero_one_integral (fun p t ↦ g' (p, t)) hg'_cont)
    (fun ε φ ↦ hasDerivAt_zero_one_integral (H := fun rt ↦ g ((rt.1, φ), rt.2))
      (H' := fun rt ↦ g' ((rt.1, φ), rt.2))
      (hg_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
      (hg'_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
      (fun r t ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ deriv (γ φ) t + s • deriv (δx φ) t) (deriv (δx φ) t) r :=
          by simpa using ((hasDerivAt_id r).smul_const (deriv (δx φ) t)).const_add (deriv (γ φ) t)
        have h2 : HasDerivAt (fun s : ℝ ↦ γ φ t + s • δx φ t) (δx φ t) r := by
          simpa using ((hasDerivAt_id r).smul_const (δx φ t)).const_add (γ φ t)
        have hS : HasDerivAt (fun s : ℝ ↦ T + s * δS) δS r := by
          simpa using ((hasDerivAt_id r).mul_const δS).const_add T
        exact ((hasDerivAt_const r (μ φ t)).inner ℝ
          (h1.sub (hS.smul ((hf.differentiable h20 _).hasFDerivAt.comp_hasDerivAt r
            h2)))).congr_deriv (by simp [g', sub_eq_add_neg, add_assoc, add_comm])) ε) 0
  simp_rw [hd_lin]; refine hd_Bulk.congr_deriv ?_
  have hc_dδx : Continuous (fun p : (Fin m → ℝ) × ℝ ↦ ⟪μ p.1 p.2, deriv (δx p.1) p.2⟫) :=
    continuous_inner.comp (hμ.continuous.prodMk hdδx_cont)
  have hc_f : Continuous (fun p : (Fin m → ℝ) × ℝ ↦ ⟪μ p.1 p.2, f (γ p.1 p.2)⟫) :=
    continuous_inner.comp (hμ.continuous.prodMk (hf.continuous.comp hγ.continuous))
  have hc_df : Continuous (fun p : (Fin m → ℝ) × ℝ ↦
      ⟪μ p.1 p.2, T • fderiv ℝ f (γ p.1 p.2) (δx p.1 p.2)⟫) :=
    continuous_inner.comp (hμ.continuous.prodMk ((continuous_const (y := T)).smul
      ((hdf_cont.comp hγ.continuous).clm_apply hδx.continuous)))
  have hpt : ∀ φ, (∫ t in (0 : ℝ)..1, g' ((0, φ), t)) =
      (-δS) * (∫ t in (0 : ℝ)..1, ⟪μ φ t, f (γ φ t)⟫) + ∫ t in (0 : ℝ)..1,
        (⟪μ φ t, deriv (δx φ) t⟫ - ⟪μ φ t, T • fderiv ℝ f (γ φ t) (δx φ t)⟫) := fun φ ↦ by
    have hslice : Continuous (fun t : ℝ ↦ (φ, t)) := continuous_const.prodMk continuous_id
    have s_f : Continuous (fun t ↦ -δS * ⟪μ φ t, f (γ φ t)⟫) :=
      continuous_const.mul (hc_f.comp hslice)
    have s_diff : Continuous
        (fun t ↦ ⟪μ φ t, deriv (δx φ) t⟫ - ⟪μ φ t, T • fderiv ℝ f (γ φ t) (δx φ t)⟫) :=
      (hc_dδx.comp hslice).sub (hc_df.comp hslice)
    simp_rw [show ∀ t, g' ((0, φ), t) = (-δS) * ⟪μ φ t, f (γ φ t)⟫ +
        (⟪μ φ t, deriv (δx φ) t⟫ - ⟪μ φ t, T • fderiv ℝ f (γ φ t) (δx φ t)⟫) from fun t ↦ by
      dsimp [g']; simp only [zero_smul, add_zero, zero_mul, inner_sub_right, real_inner_smul_right]
      ring]
    rw [intervalIntegral.integral_add (s_f.intervalIntegrable 0 1) (s_diff.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul]
  simp_rw [hpt]
  have H1 : Continuous (fun φ ↦ (-δS) * ∫ t in (0 : ℝ)..1, ⟪μ φ t, f (γ φ t)⟫) :=
    continuous_const.mul (continuous_zero_one_integral (fun φ t ↦ ⟪μ φ t, f (γ φ t)⟫) hc_f)
  have H2 : Continuous (fun φ ↦ ∫ t in (0 : ℝ)..1,
      (⟪μ φ t, deriv (δx φ) t⟫ - ⟪μ φ t, T • fderiv ℝ f (γ φ t) (δx φ t)⟫)) :=
    continuous_zero_one_integral
      (fun φ t ↦ ⟪μ φ t, deriv (δx φ) t⟫ - ⟪μ φ t, T • fderiv ℝ f (γ φ t) (δx φ t)⟫)
      (hc_dδx.sub hc_df)
  rw [torusIntegral_add H1 H2, show (fun φ ↦ (-δS) * ∫ t in (0 : ℝ)..1, ⟪μ φ t, f (γ φ t)⟫) =
      fun φ ↦ (-δS) • ∫ t in (0 : ℝ)..1, ⟪μ φ t, f (γ φ t)⟫ from rfl,
    torusIntegral_smul, smul_eq_mul]

private theorem continuous_toEuclideanCLM_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {A : (Fin m → ℝ) → ℝ → Matrix ι ι ℝ}
    (hA : Continuous (fun p : (Fin m → ℝ) × ℝ ↦ A p.1 p.2))
    {u : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ ι} (hu : Continuous (Function.uncurry u)) :
    Continuous (Function.uncurry fun φ t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A φ t)ᵀ (u φ t)) := by
  rw [show (Function.uncurry fun φ t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A φ t)ᵀ (u φ t)) =
      fun p : (Fin m → ℝ) × ℝ ↦ WithLp.toLp 2 ((A p.1 p.2)ᵀ *ᵥ (u p.1 p.2).ofLp) from
    funext fun _ ↦ by ext i; simp [Function.uncurry, Matrix.ofLp_toEuclideanCLM]]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact continuous_finset_sum_fn Finset.univ fun j _ ↦
    ((continuous_apply i).comp ((continuous_apply j).comp hA)).mul
      ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hu))

private theorem torus_adjoint_ibp_vec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {B μ δx : (Fin m → ℝ) → ℝ → E} (hB : Continuous (Function.uncurry B))
    (hμ : ContDiff ℝ 1 (Function.uncurry μ)) (hδx : ContDiff ℝ 1 (Function.uncurry δx)) :
    torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪deriv (μ φ) t + B φ t, δx φ t⟫) +
    torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, (⟪μ φ t, deriv (δx φ) t⟫ - ⟪B φ t, δx φ t⟫)) =
    torusIntegral (fun φ ↦ ⟪μ φ 1, δx φ 1⟫) - torusIntegral (fun φ ↦ ⟪μ φ 0, δx φ 0⟫) := by
  have hdμ_cont := contDiff_uncurry_deriv_snd hμ; have hdδx_cont := contDiff_uncurry_deriv_snd hδx
  have hc_dμ : Continuous (fun p : (Fin m → ℝ) × ℝ ↦ ⟪deriv (μ p.1) p.2, δx p.1 p.2⟫) :=
    continuous_inner.comp (hdμ_cont.prodMk hδx.continuous)
  have hc_dx : Continuous (fun p : (Fin m → ℝ) × ℝ ↦ ⟪μ p.1 p.2, deriv (δx p.1) p.2⟫) :=
    continuous_inner.comp (hμ.continuous.prodMk hdδx_cont)
  have hc_B : Continuous (fun p : (Fin m → ℝ) × ℝ ↦ ⟪B p.1 p.2, δx p.1 p.2⟫) :=
    continuous_inner.comp (hB.prodMk hδx.continuous)
  have hpt : ∀ φ, (∫ t in (0 : ℝ)..1, ⟪deriv (μ φ) t + B φ t, δx φ t⟫) +
      (∫ t in (0 : ℝ)..1, (⟪μ φ t, deriv (δx φ) t⟫ - ⟪B φ t, δx φ t⟫)) =
      ⟪μ φ 1, δx φ 1⟫ - ⟪μ φ 0, δx φ 0⟫ := fun φ ↦ by
    have hslice : Continuous (fun t : ℝ ↦ (φ, t)) := continuous_const.prodMk continuous_id
    have s_dx : Continuous (fun t ↦ ⟪μ φ t, deriv (δx φ) t⟫) := hc_dx.comp hslice
    have s_dμ : Continuous (fun t ↦ ⟪deriv (μ φ) t, δx φ t⟫) := hc_dμ.comp hslice
    have s_B : Continuous (fun t ↦ ⟪B φ t, δx φ t⟫) := hc_B.comp hslice
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ ⟪μ φ t, δx φ t⟫)
      (f' := fun t ↦ ⟪μ φ t, deriv (δx φ) t⟫ + ⟪deriv (μ φ) t, δx φ t⟫)
      (fun t _ ↦ (((hμ.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
        t).hasDerivAt).inner ℝ (((hδx.comp (contDiff_const.prodMk contDiff_id)).differentiable
        one_ne_zero t).hasDerivAt)) ((s_dx.add s_dμ).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_add (s_dx.intervalIntegrable 0 1)
      (s_dμ.intervalIntegrable 0 1)] at hftc
    simp_rw [inner_add_left]
    rw [intervalIntegral.integral_add (s_dμ.intervalIntegrable 0 1) (s_B.intervalIntegrable 0 1),
      intervalIntegral.integral_sub (s_dx.intervalIntegrable 0 1) (s_B.intervalIntegrable 0 1)]
    linarith
  have hc_at : ∀ s : ℝ, Continuous (fun φ ↦ ⟪μ φ s, δx φ s⟫) := fun s ↦
    continuous_inner.comp ((hμ.continuous.comp (continuous_id.prodMk continuous_const)).prodMk
      (hδx.continuous.comp (continuous_id.prodMk continuous_const)))
  rw [← torusIntegral_add (continuous_zero_one_integral (fun φ t ↦ ⟪deriv (μ φ) t + B φ t, δx φ t⟫)
      (continuous_inner.comp ((hdμ_cont.add hB).prodMk hδx.continuous)))
      (continuous_zero_one_integral (fun φ t ↦ ⟪μ φ t, deriv (δx φ) t⟫ - ⟪B φ t, δx φ t⟫)
        (hc_dx.sub hc_B)),
    ← torusIntegral_sub (hc_at 1) (hc_at 0)]
  exact congrArg torusIntegral (funext hpt)

private theorem torus_eulerLagrange_vec_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {B μ : (Fin m → ℝ) → ℝ → E}
    (hB_cont : Continuous (Function.uncurry B)) (hB_per : ∀ t, IsZPeriodic (fun φ ↦ B φ t))
    (hμ : ContDiff ℝ 1 (Function.uncurry μ)) (hμ_per : ∀ t, IsZPeriodic (fun φ ↦ μ φ t))
    {b₁ b₀ : (Fin m → ℝ) → E} (hb₁_cont : Continuous b₁) (hb₁_per : IsZPeriodic b₁)
    (hb₀_cont : Continuous b₀) (hb₀_per : IsZPeriodic b₀) :
    (∀ (δx : (Fin m → ℝ) → ℝ → E), ContDiff ℝ 1 (Function.uncurry δx) →
      (∀ t, IsZPeriodic (fun φ ↦ δx φ t)) →
      torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, (⟪μ φ t, deriv (δx φ) t⟫ - ⟪B φ t, δx φ t⟫)) +
        (torusIntegral (fun φ ↦ ⟪b₀ φ, δx φ 0⟫) - torusIntegral (fun φ ↦ ⟪b₁ φ, δx φ 1⟫)) = 0) ↔
    (∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (μ φ) (-B φ t) t) ∧
      (∀ φ, b₁ φ = μ φ 1) ∧ (∀ φ, b₀ φ = μ φ 0) := by
  let res : (Fin m → ℝ) → ℝ → E := fun φ t ↦ deriv (μ φ) t + B φ t
  have hμ_at : ∀ s : ℝ, Continuous (fun φ ↦ μ φ s) := fun s ↦
    hμ.continuous.comp (continuous_id.prodMk continuous_const)
  constructor
  · intro hstat
    have hres_cont : Continuous (Function.uncurry res) :=
      (contDiff_uncurry_deriv_snd hμ).add hB_cont
    have hres_per : ∀ t, IsZPeriodic (fun φ ↦ res φ t) := fun t k φ ↦ by
      have hμk : μ (φ + fun i ↦ (k i : ℝ)) = μ φ := funext fun s ↦ hμ_per s k φ
      have hBk : B (φ + fun i ↦ (k i : ℝ)) t = B φ t := hB_per t k φ
      dsimp [res]; rw [hμk, hBk]
    have hibp : ∀ (δx : (Fin m → ℝ) → ℝ → E), ContDiff ℝ 1 (Function.uncurry δx) →
        (∀ t, IsZPeriodic (fun φ ↦ δx φ t)) →
        torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪res φ t, δx φ t⟫) =
          torusIntegral (fun φ ↦ ⟪μ φ 1 - b₁ φ, δx φ 1⟫) +
            torusIntegral (fun φ ↦ ⟪b₀ φ - μ φ 0, δx φ 0⟫) := fun δx hδx hδx_per ↦ by
      have h0 := hstat δx hδx hδx_per; have hsum_t := torus_adjoint_ibp_vec hB_cont hμ hδx
      have hδx_at : ∀ s : ℝ, Continuous (fun φ ↦ δx φ s) := fun s ↦
        hδx.continuous.comp (continuous_id.prodMk continuous_const)
      simp_rw [inner_sub_left]
      rw [torusIntegral_sub (continuous_inner.comp ((hμ_at 1).prodMk (hδx_at 1)))
          (continuous_inner.comp (hb₁_cont.prodMk (hδx_at 1))),
        torusIntegral_sub (continuous_inner.comp (hb₀_cont.prodMk (hδx_at 0)))
          (continuous_inner.comp ((hμ_at 0).prodMk (hδx_at 0)))]; linarith
    have hres_zero : ∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1, res φ t = 0 :=
      eq_zero_on_torus_Icc_of_forall_doubleIntegral_inner hres_cont hres_per
        fun ψ_φ ψ_t v hψ_φ hψ_per hψ_t h0 h1 ↦ by
          have hz := hibp (fun φ t ↦ (ψ_φ φ * ψ_t t) • v)
            (((hψ_φ.comp contDiff_fst).mul (hψ_t.comp contDiff_snd)).smul contDiff_const)
            (fun _ k φ ↦ by dsimp; rw [hψ_per k φ])
          simpa only [h0, h1, mul_zero, zero_smul, inner_zero_right, torusIntegral_const,
            add_zero] using hz
    have hode : ∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (μ φ) (-B φ t) t :=
      fun φ t ht ↦ ((hμ.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
        t).hasDerivAt.congr_deriv (eq_neg_of_add_eq_zero_left (hres_zero φ t ht))
    have hibp0 : ∀ (δx : (Fin m → ℝ) → ℝ → E), ContDiff ℝ 1 (Function.uncurry δx) →
        (∀ t, IsZPeriodic (fun φ ↦ δx φ t)) →
        torusIntegral (fun φ ↦ ⟪μ φ 1 - b₁ φ, δx φ 1⟫) +
          torusIntegral (fun φ ↦ ⟪b₀ φ - μ φ 0, δx φ 0⟫) = 0 := fun δx hδx hδx_per ↦ by
      have h1 := (hibp δx hδx hδx_per).symm
      have hpt : ∀ φ, (∫ t in (0 : ℝ)..1, ⟪res φ t, δx φ t⟫) = 0 := fun φ ↦ by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) (fun t ht ↦ by
          rw [Set.uIcc_of_le zero_le_one] at ht; simp [hres_zero φ t ht]),
          intervalIntegral.integral_zero]
      simp_rw [hpt, torusIntegral_const] at h1; exact h1
    have hb₁_eq : ∀ φ, b₁ φ = μ φ 1 := fun φ₀ ↦ (sub_eq_zero.mp <|
      eq_zero_of_forall_contDiff_torusIntegral_inner_eq_zero ((hμ_at 1).sub hb₁_cont)
        (fun k φ ↦ by
          have hm1 := hμ_per 1 k φ; have hb1 := hb₁_per k φ
          dsimp at hm1 hb1 ⊢; rw [hm1, hb1])
        (fun ψ v hψ_sm hψ_per ↦ by
          simpa using hibp0 (fun φ t ↦ (t * ψ φ) • v)
            ((contDiff_snd.mul (hψ_sm.comp contDiff_fst)).smul contDiff_const)
            (fun _ k φ ↦ by dsimp; rw [hψ_per k φ])) φ₀).symm
    have hb₀_eq : ∀ φ, b₀ φ = μ φ 0 := fun φ₀ ↦ sub_eq_zero.mp <|
      eq_zero_of_forall_contDiff_torusIntegral_inner_eq_zero (hb₀_cont.sub (hμ_at 0))
        (fun k φ ↦ by
          have hm0 := hμ_per 0 k φ; have hb0 := hb₀_per k φ
          dsimp at hm0 hb0 ⊢; rw [hb0, hm0])
        (fun ψ v hψ_sm hψ_per ↦ by
          simpa using hibp0 (fun φ t ↦ ((1 - t) * ψ φ) • v)
            (((contDiff_const.sub contDiff_snd).mul (hψ_sm.comp contDiff_fst)).smul contDiff_const)
            (fun _ k φ ↦ by dsimp; rw [hψ_per k φ])) φ₀
    exact ⟨hode, hb₁_eq, hb₀_eq⟩
  · rintro ⟨hode, hb₁_eq, hb₀_eq⟩ δx hδx _
    have hibp := torus_adjoint_ibp_vec hB_cont hμ hδx
    have hpt : ∀ φ, (∫ t in (0 : ℝ)..1, ⟪res φ t, δx φ t⟫) = 0 := fun φ ↦ by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) (fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht; dsimp [res]; simp [(hode φ t ht).deriv]),
        intervalIntegral.integral_zero]
    have hres0 : torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪res φ t, δx φ t⟫) = 0 := by
      simp_rw [hpt, torusIntegral_const]
    simp_rw [hb₁_eq, hb₀_eq]; linarith

theorem torus_eulerLagrange_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {A : (Fin m → ℝ) → ℝ → Matrix ι ι ℝ}
    (hA_cont : Continuous (fun p : (Fin m → ℝ) × ℝ ↦ A p.1 p.2))
    (hA_per : ∀ t, IsZPeriodic (fun φ ↦ A φ t))
    {μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ ι}
    (hμ : ContDiff ℝ 1 (Function.uncurry μ)) (hμ_per : ∀ t, IsZPeriodic (fun φ ↦ μ φ t))
    {b₁ b₀ : (Fin m → ℝ) → EuclideanSpace ℝ ι} (hb₁_cont : Continuous b₁)
    (hb₁_per : IsZPeriodic b₁) (hb₀_cont : Continuous b₀) (hb₀_per : IsZPeriodic b₀) :
    (∀ (δx : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ ι),
      ContDiff ℝ 1 (Function.uncurry δx) → (∀ t, IsZPeriodic (fun φ ↦ δx φ t)) →
      torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1,
        (⟪μ φ t, deriv (δx φ) t⟫ - ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A φ t)ᵀ (μ φ t), δx φ t⟫)) +
        (torusIntegral (fun φ ↦ ⟪b₀ φ, δx φ 0⟫) - torusIntegral (fun φ ↦ ⟪b₁ φ, δx φ 1⟫)) = 0) ↔
    (∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (μ φ) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (A φ t)ᵀ (μ φ t))) t) ∧
      (∀ φ, b₁ φ = μ φ 1) ∧ (∀ φ, b₀ φ = μ φ 0) :=
  torus_eulerLagrange_vec_iff (B := fun φ t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A φ t)ᵀ (μ φ t))
    (continuous_toEuclideanCLM_transpose hA_cont hμ.continuous)
    (fun t k φ ↦ by
      have hAk := hA_per t k φ; have hμk := hμ_per t k φ
      dsimp at hAk hμk ⊢; rw [hAk, hμk])
    hμ hμ_per hb₁_cont hb₁_per hb₀_cont hb₀_per

theorem eq_at_one_of_hasDerivAt_zero {g : ℝ → ℝ}
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 s) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    g t = g 1 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ by rw [Set.uIcc_of_le ht.2] at hs; exact hg s ⟨ht.1.trans hs.1, hs.2⟩)
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (0 : ℝ)) volume t 1)
  simp only [intervalIntegral.integral_zero] at hftc; linarith

theorem isUnit_mulVec_eq_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M)
    {v : Fin m → ℝ} (hv : M *ᵥ v = 0) : v = 0 := by
  rcases hM with ⟨u, hu⟩; have hmul : (u.inv : Matrix (Fin m) (Fin m) ℝ) * M = 1 := hu ▸ u.inv_mul
  calc v = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = ((u.inv : Matrix _ _ ℝ) * M) *ᵥ v := by rw [hmul]
    _ = (u.inv : Matrix _ _ ℝ) *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

private theorem torus_bdry_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (w : (Fin m → ℝ) → E)
    (hw_cont : Continuous w) (hw_per : IsZPeriodic w)
    (u₁ u₀ : (Fin m → ℝ) → E) (hu₁_cont : Continuous u₁) (hu₀_cont : Continuous u₀)
    (hu₀_per : IsZPeriodic u₀) (ρ : Fin m → ℝ) :
    torusIntegral (fun φ ↦ ⟪w φ, u₀ (φ + ρ) - u₁ φ⟫) =
      torusIntegral (fun φ ↦ ⟪w (φ - ρ), u₀ φ⟫) - torusIntegral (fun φ ↦ ⟪w φ, u₁ φ⟫) := by
  simp_rw [inner_sub_right]
  rw [torusIntegral_sub (continuous_inner.comp (hw_cont.prodMk
      (hu₀_cont.comp (continuous_id.add continuous_const))))
    (continuous_inner.comp (hw_cont.prodMk hu₁_cont))]
  congr 1; have hw_sub : IsZPeriodic (fun φ ↦ w (φ - ρ)) := hw_per.comp_sub ρ
  simpa only [add_sub_cancel_right] using torusIntegral_add_right (g := fun φ ↦ ⟪w (φ - ρ), u₀ φ⟫)
    (continuous_inner.comp ((hw_cont.comp (continuous_id.sub continuous_const)).prodMk hu₀_cont))
    (fun k φ ↦ by
      have hw' := hw_sub k φ; have hu' := hu₀_per k φ; dsimp at hw' hu' ⊢; rw [hw', hu']) ρ

end VariationalHelpers

/-! ### Part 1: Periodic Constraint Lagrangian (Proposition A.1) -/

/-- Periodic constraint Lagrangian (eq. 1164 of `arXiv:2404.13429v1`). -/
noncomputable def periodicConstraintLagrangian {n : ℕ} (o : PeriodicOrbit n)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (κ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ) : ℝ :=
  S + (∫ t in (0 : ℝ)..1, ⟪μ t, deriv x t - S • o.f (x t)⟫) + ⟪w, x 0 - x 1⟫ + κ * h (x 0)

/-- Explicit definition of `periodicConstraintLagrangian`. -/
theorem periodicConstraintLagrangian_def {n : ℕ} (o : PeriodicOrbit n)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (κ : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ) :
    periodicConstraintLagrangian o h μ w κ x S =
      S + (∫ t in (0 : ℝ)..1, ⟪μ t, deriv x t - S • o.f (x t)⟫) +
        ⟪w, x 0 - x 1⟫ + κ * h (x 0) := by rfl

/-- Primal evaluation at `(o.γ, o.T)`: when `h (o.γ 0) = 0`, all constraint terms vanish. -/
theorem periodicConstraintLagrangian_at_orbit {n : ℕ} (o : PeriodicOrbit n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh0 : h (o.γ 0) = 0)
    (μ : ℝ → EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)) (κ : ℝ) :
    periodicConstraintLagrangian o h μ w κ o.γ o.T = o.T := by
  have hper : o.γ 1 = o.γ 0 := by simpa using o.hγ_per 0
  have hode : ∀ t, deriv o.γ t - o.T • o.f (o.γ t) = 0 := fun t ↦ by
    rw [(o.hγ_ode t).deriv, sub_self]
  simp [periodicConstraintLagrangian_def, hode, hper, hh0]

/-- Directional Gateaux stationarity of `periodicConstraintLagrangian` at `(o.γ, o.T)`. -/
def IsPeriodicLagrangianStationary {n : ℕ} (o : PeriodicOrbit n)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (κ : ℝ) : Prop :=
  ∀ (δx : ℝ → EuclideanSpace ℝ (Fin n)) (δS : ℝ), ContDiff ℝ 1 δx →
    HasDerivAt (fun ε : ℝ ↦
      periodicConstraintLagrangian o h μ w κ (fun t ↦ o.γ t + ε • δx t) (o.T + ε * δS)) 0 0

/-- Explicit definition of `IsPeriodicLagrangianStationary`. -/
theorem isPeriodicLagrangianStationary_def {n : ℕ} (o : PeriodicOrbit n)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (κ : ℝ) :
    IsPeriodicLagrangianStationary o h μ w κ ↔
      ∀ (δx : ℝ → EuclideanSpace ℝ (Fin n)) (δS : ℝ), ContDiff ℝ 1 δx →
        HasDerivAt (fun ε : ℝ ↦
          periodicConstraintLagrangian o h μ w κ (fun t ↦ o.γ t + ε • δx t) (o.T + ε * δS))
          0 0 := by rfl

/-- Directional Gateaux derivative of `periodicConstraintLagrangian` at `(o.γ, o.T)`. -/
theorem hasDerivAt_periodicConstraintLagrangian {n : ℕ} (o : PeriodicOrbit n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    {μ : ℝ → EuclideanSpace ℝ (Fin n)} (hμ : ContDiff ℝ 1 μ) (w : EuclideanSpace ℝ (Fin n)) (κ : ℝ)
    {δx : ℝ → EuclideanSpace ℝ (Fin n)} (hδx : ContDiff ℝ 1 δx) (δS : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦
        periodicConstraintLagrangian o h μ w κ (fun t ↦ o.γ t + ε • δx t) (o.T + ε * δS))
      (δS * (1 - ∫ t in (0 : ℝ)..1, ⟪μ t, o.f (o.γ t)⟫) +
        (∫ t in (0 : ℝ)..1,
          (⟪μ t, deriv δx t⟫ - ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t)ᵀ (μ t), δx t⟫)) +
        ⟪w, δx 0 - δx 1⟫ + κ * fderiv ℝ h (o.γ 0) (δx 0)) 0 := by
  have hS : HasDerivAt (fun ε : ℝ ↦ o.T + ε * δS) δS 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δS).const_add o.T
  have hbulk := hasDerivAt_torus_bulk (m := 0) o.hf o.T (γ := fun _ ↦ o.γ) (μ := fun _ ↦ μ)
    (δx := fun _ ↦ δx) (o.contDiff_γ.comp contDiff_snd) (hμ.comp contDiff_snd)
    (hδx.comp contDiff_snd) δS
  simp only [torusIntegral_zero] at hbulk
  have hbdry : HasDerivAt
      (fun ε : ℝ ↦ ⟪w, (o.γ 0 + ε • δx 0) - (o.γ 1 + ε • δx 1)⟫) ⟪w, δx 0 - δx 1⟫ 0 := by
    rw [show (fun ε : ℝ ↦ ⟪w, (o.γ 0 + ε • δx 0) - (o.γ 1 + ε • δx 1)⟫) =
        fun ε ↦ ⟪w, o.γ 0 - o.γ 1⟫ + ε * ⟪w, δx 0 - δx 1⟫ from funext fun ε ↦ by
      rw [show (o.γ 0 + ε • δx 0) - (o.γ 1 + ε • δx 1) =
        (o.γ 0 - o.γ 1) + ε • (δx 0 - δx 1) by module, inner_add_right, real_inner_smul_right]]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪w, δx 0 - δx 1⟫).const_add ⟪w, o.γ 0 - o.γ 1⟫
  have hlin : HasDerivAt (fun ε : ℝ ↦ o.γ 0 + ε • δx 0) (δx 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (δx 0)).const_add (o.γ 0)
  have hh0_d : HasFDerivAt h (fderiv ℝ h (o.γ 0)) (o.γ 0 + (0 : ℝ) • δx 0) := by
    simpa using (hh.differentiable one_ne_zero (o.γ 0)).hasFDerivAt
  refine (((hS.add hbulk).add hbdry).add ((hh0_d.comp_hasDerivAt 0 hlin).const_mul κ)).congr_deriv
    ?_
  simp_rw [show ∀ t, ⟪μ t, o.T • fderiv ℝ o.f (o.γ t) (δx t)⟫ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t)ᵀ (μ t), δx t⟫ from fun t ↦ by
    rw [inner_toEuclideanCLM_transpose, o.toEuclideanCLM_varCoeff, smul_apply]]; ring

/-- Multiplier elimination (`w = μ 1`, `κ = 0`) and adjoint BVP for
`IsPeriodicLagrangianStationary`. -/
theorem periodicLagrangianStationary_multipliers {n : ℕ} (o : PeriodicOrbit n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    (hh_trans : fderiv ℝ h (o.γ 0) (o.f (o.γ 0)) ≠ 0)
    {μ : ℝ → EuclideanSpace ℝ (Fin n)} (hμ : ContDiff ℝ 1 μ) {w : EuclideanSpace ℝ (Fin n)} {κ : ℝ}
    (hstat : IsPeriodicLagrangianStationary o h μ w κ) :
    w = μ 1 ∧ κ = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt μ (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t)ᵀ (μ t))) t) ∧
      μ 0 = μ 1 ∧ (∫ t in (0 : ℝ)..1, ⟪μ t, o.f (o.γ t)⟫) = 1 := by
  have hgateaux : ∀ (δx : ℝ → EuclideanSpace ℝ (Fin n)) (δS : ℝ), ContDiff ℝ 1 δx →
      δS * (1 - ∫ t in (0 : ℝ)..1, ⟪μ t, o.f (o.γ t)⟫) +
        (∫ t in (0 : ℝ)..1, (⟪μ t, deriv δx t⟫ -
          ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t)ᵀ (μ t), δx t⟫)) +
        ⟪w, δx 0 - δx 1⟫ + κ * fderiv ℝ h (o.γ 0) (δx 0) = 0 := fun δx δS hδx ↦
    (hasDerivAt_periodicConstraintLagrangian o hh hμ w κ hδx δS).unique (hstat δx δS hδx)
  have hint_norm : (∫ t in (0 : ℝ)..1, ⟪μ t, o.f (o.γ t)⟫) = 1 := by
    have hS := hgateaux (fun _ ↦ 0) 1 contDiff_const; simp at hS; linarith
  have hκ : κ = 0 := by
    let δx_f : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ o.f (o.γ t)
    have hδx_f_d : ∀ t, HasDerivAt δx_f
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t) (δx_f t)) t := fun t ↦
      ((o.hf.differentiable (by decide) (o.γ t)).hasFDerivAt.comp_hasDerivAt t
        (o.hγ_ode t)).congr_deriv (by rw [o.toEuclideanCLM_varCoeff, smul_apply, map_smul])
    have htest := hgateaux δx_f 0 ((o.hf.of_le (by decide)).comp o.contDiff_γ)
    have hb0 : ∀ t, ⟪μ t, deriv δx_f t⟫ -
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t)ᵀ (μ t), δx_f t⟫ = 0 := fun t ↦ by
      rw [(hδx_f_d t).deriv, inner_toEuclideanCLM_transpose, sub_self]
    have hp0 : δx_f 0 - δx_f 1 = 0 := by
      dsimp [δx_f]; rw [show o.γ 1 = o.γ 0 by simpa using o.hγ_per 0, sub_self]
    simp only [zero_mul, zero_add, hb0, intervalIntegral.integral_zero, hp0,
      inner_zero_right] at htest
    exact (mul_eq_zero.mp htest).resolve_right hh_trans
  obtain ⟨hode, hb₁, hb₀⟩ := (torus_eulerLagrange_iff (m := 0)
    (A := fun _ ↦ o.varCoeff) (o.continuous_varCoeff.comp continuous_snd) (fun _ _ _ ↦ rfl)
    (μ := fun _ ↦ μ) (hμ.comp contDiff_snd) (fun _ _ _ ↦ rfl)
    (b₁ := fun _ ↦ w) continuous_const (fun _ _ ↦ rfl)
    (b₀ := fun _ ↦ w) continuous_const (fun _ _ ↦ rfl)).mp fun δx hδx _ ↦ by
      have h0 := hgateaux (δx 0) 0 (hδx.comp (contDiff_const.prodMk contDiff_id))
      simp only [hκ, zero_mul, add_zero, zero_add, inner_sub_right] at h0
      simp only [torusIntegral_zero]; linarith
  exact ⟨hb₁ 0, hκ, hode 0, (hb₀ 0).symm.trans (hb₁ 0), hint_norm⟩

/-- **Proposition A.1** (`AhsanDankowiczKuehn.tex`, lines 1157–1174): stationarity of
`periodicConstraintLagrangian` for some `(w, κ)` iff the periodic adjoint BVP on `[0, 1]`. -/
theorem exists_periodicLagrangianStationary_iff {n : ℕ} (o : PeriodicOrbit n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    (hh_trans : fderiv ℝ h (o.γ 0) (o.f (o.γ 0)) ≠ 0)
    {μ : ℝ → EuclideanSpace ℝ (Fin n)} (hμ : ContDiff ℝ 1 μ) :
    (∃ (w : EuclideanSpace ℝ (Fin n)) (κ : ℝ), IsPeriodicLagrangianStationary o h μ w κ) ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt μ (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t)ᵀ (μ t))) t) ∧
      μ 0 = μ 1 ∧ (∫ t in (0 : ℝ)..1, ⟪μ t, o.f (o.γ t)⟫) = 1 := by
  refine ⟨fun ⟨_, _, hstat⟩ ↦
    (periodicLagrangianStationary_multipliers o hh hh_trans hμ hstat).2.2, ?_⟩
  rintro ⟨hode, hper, hint⟩
  refine ⟨μ 1, 0, fun δx δS hδx ↦
    (hasDerivAt_periodicConstraintLagrangian o hh hμ (μ 1) 0 hδx δS).congr_deriv ?_⟩
  have hel := (torus_eulerLagrange_iff (m := 0)
    (A := fun _ ↦ o.varCoeff) (o.continuous_varCoeff.comp continuous_snd) (fun _ _ _ ↦ rfl)
    (μ := fun _ ↦ μ) (hμ.comp contDiff_snd) (fun _ _ _ ↦ rfl)
    (b₁ := fun _ ↦ μ 1) continuous_const (fun _ _ ↦ rfl)
    (b₀ := fun _ ↦ μ 1) continuous_const (fun _ _ ↦ rfl)).mpr
    ⟨fun _ ↦ hode, fun _ ↦ rfl, fun _ ↦ hper.symm⟩
    (fun _ ↦ δx) (hδx.comp contDiff_snd) (fun _ _ _ ↦ rfl)
  simp only [torusIntegral_zero] at hel
  rw [hint, sub_self, mul_zero, zero_add, inner_sub_right, zero_mul, add_zero]; linarith

/-- Global-in-time corollary of **Proposition A.1** for `1`-periodic `μ ∈ C¹`. -/
theorem exists_periodicLagrangianStationary_iff_of_periodic {n : ℕ} (o : PeriodicOrbit n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    (hh_trans : fderiv ℝ h (o.γ 0) (o.f (o.γ 0)) ≠ 0)
    {μ : ℝ → EuclideanSpace ℝ (Fin n)} (hμ : ContDiff ℝ 1 μ) (hμ_per : Function.Periodic μ 1) :
    (∃ (w : EuclideanSpace ℝ (Fin n)) (κ : ℝ), IsPeriodicLagrangianStationary o h μ w κ) ↔
      (∀ t : ℝ, HasDerivAt μ (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t)ᵀ (μ t))) t) ∧
      μ 0 = μ 1 ∧ (∫ t in (0 : ℝ)..1, ⟪μ t, o.f (o.γ t)⟫) = 1 := by
  rw [exists_periodicLagrangianStationary_iff o hh hh_trans hμ]
  refine and_congr_left fun _ ↦ ⟨fun hIcc t ↦ ?_, fun hall t _ ↦ hall t⟩
  have hshift : ∀ (k : ℤ) (s : ℝ), μ (s + (k : ℝ)) = μ s := fun k s ↦ by
    simpa [mul_one] using (hμ_per.int_mul k) s
  have hshift_var : o.varCoeff (Int.fract t) = o.varCoeff t := by
    have h1 := (o.varCoeff_periodic.int_mul ⌊t⌋) (Int.fract t)
    rw [mul_one, Int.fract_add_floor] at h1; exact h1.symm
  have hμ_fr : μ (Int.fract t) = μ t := by
    have h1 := hshift ⌊t⌋ (Int.fract t); rw [Int.fract_add_floor] at h1; exact h1.symm
  have hd_at : HasDerivAt μ (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff (Int.fract t))ᵀ
      (μ (Int.fract t)))) (t - (⌊t⌋ : ℝ)) :=
    hIcc (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ s - (⌊t⌋ : ℝ)) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (⌊t⌋ : ℝ)
  have hd_comp : HasDerivAt (fun s : ℝ ↦ μ (s - (⌊t⌋ : ℝ)))
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff (Int.fract t))ᵀ (μ (Int.fract t)))) t :=
    (hd_at.scomp t hlin).congr_deriv (one_smul ℝ _)
  have heq_μ : (fun s : ℝ ↦ μ (s - (⌊t⌋ : ℝ))) = μ :=
    funext fun s ↦ by simpa [sub_eq_add_neg] using hshift (-⌊t⌋) s
  rwa [heq_μ, hshift_var, hμ_fr] at hd_comp

/-- Canonical orthogonal Poincaré phase condition `h(x) = ⟨f(γ(0)), x - γ(0)⟩`. -/
noncomputable def canonicalPeriodicPhaseCond {n : ℕ} (o : PeriodicOrbit n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪o.f (o.γ 0), x - o.γ 0⟫

/-- Explicit definition of `canonicalPeriodicPhaseCond`. -/
theorem canonicalPeriodicPhaseCond_def {n : ℕ} (o : PeriodicOrbit n)
    (x : EuclideanSpace ℝ (Fin n)) :
    canonicalPeriodicPhaseCond o x = ⟪o.f (o.γ 0), x - o.γ 0⟫ := by rfl

/-- `C¹` regularity of `canonicalPeriodicPhaseCond o`. -/
theorem contDiff_canonicalPeriodicPhaseCond {n : ℕ} (o : PeriodicOrbit n) :
    ContDiff ℝ 1 (canonicalPeriodicPhaseCond o) :=
  contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)

/-- Vanishing `canonicalPeriodicPhaseCond o (o.γ 0) = 0` at `o.γ 0`. -/
@[simp] theorem canonicalPeriodicPhaseCond_apply_zero {n : ℕ} (o : PeriodicOrbit n) :
    canonicalPeriodicPhaseCond o (o.γ 0) = 0 := by simp [canonicalPeriodicPhaseCond]

/-- Non-vanishing directional derivative `Dh(γ(0))(f(γ(0))) = ‖f(γ(0))‖² ≠ 0`. -/
theorem fderiv_canonicalPeriodicPhaseCond_ne_zero {n : ℕ} (o : PeriodicOrbit n) :
    fderiv ℝ (canonicalPeriodicPhaseCond o) (o.γ 0) (o.f (o.γ 0)) ≠ 0 := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (o.f (o.γ 0))
  have hd : HasFDerivAt (canonicalPeriodicPhaseCond o) L (o.γ 0) :=
    (L.hasFDerivAt.comp (o.γ 0)
      (((hasFDerivAt_id (o.γ 0)).sub (hasFDerivAt_const (o.γ 0) (o.γ 0))).congr_fderiv
        (sub_zero _))).congr_fderiv (ContinuousLinearMap.comp_id L)
  rw [hd.fderiv, innerSL_apply_apply]; exact inner_self_ne_zero.mpr o.hf_ne

/-! ### Part 2: Quasiperiodic Constraint Lagrangians (Proposition A.2 & Corollary A.3) -/

theorem contDiff_tangentVec {n m : ℕ} (o : QuasiperiodicTorus n m) (r : Fin (m + 1)) :
    ContDiff ℝ 1 (Function.uncurry fun φ t ↦ o.tangentVec φ t r) :=
  Fin.cases (by simpa [Function.uncurry] using o.contDiff_derivTime_uncurry)
    (fun i ↦ by simpa [Function.uncurry] using o.contDiff_derivPhase_uncurry i) r

theorem isZPeriodic_tangentVec {n m : ℕ} (o : QuasiperiodicTorus n m) (r : Fin (m + 1))
    (t : ℝ) : IsZPeriodic (fun φ ↦ o.tangentVec φ t r) :=
  Fin.cases (by simpa using o.isZPeriodic_derivTime t)
    (fun i ↦ by simpa using o.isZPeriodic_derivPhase i t) r

theorem hasDerivAt_tangentVec {n m : ℕ} (o : QuasiperiodicTorus n m) (r : Fin (m + 1))
    (φ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ o.tangentVec φ s r)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t) (o.tangentVec φ t r)) t := by
  refine Fin.cases ?_ (fun i ↦ by simpa using o.hasDerivAt_derivPhase i φ t) r
  simp only [QuasiperiodicTorus.tangentVec_zero]
  rw [show (fun s ↦ o.derivTime φ s) = fun s ↦ o.T • o.f (o.γ φ s) from
    funext (o.derivTime_eq_smul_f φ)]
  exact (((o.hf.differentiable (by decide) (o.γ φ t)).hasFDerivAt.comp_hasDerivAt t
    (o.hγ_ode φ t)).const_smul o.T).congr_deriv
    (by rw [o.toEuclideanCLM_varCoeff, smul_apply, o.derivTime_eq_smul_f])

theorem tangentVec_qper {n m : ℕ} (o : QuasiperiodicTorus n m) (r : Fin (m + 1))
    (φ : Fin m → ℝ) : o.tangentVec (φ + o.ρ) 0 r = o.tangentVec φ 1 r :=
  Fin.cases (by simpa using (o.derivTime_add_one φ 0).symm)
    (fun i ↦ by simpa using (o.derivPhase_add_one i φ 0).symm) r

/-- Phase-condition transversality matrix (eq. `\label{eq:transversality}`, lines 1185–1188). -/
noncomputable def phaseTransversalityMat {n m : ℕ} (o : QuasiperiodicTorus n m)
    (h : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun r c ↦ fderiv ℝ (h c) (o.γ 0 0) (o.tangentVec 0 0 r)

/-- Entry formula for `phaseTransversalityMat`. -/
@[simp] theorem phaseTransversalityMat_apply {n m : ℕ} (o : QuasiperiodicTorus n m)
    (h : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ) (r c : Fin (m + 1)) :
    phaseTransversalityMat o h r c = fderiv ℝ (h c) (o.γ 0 0) (o.tangentVec 0 0 r) := by rfl

/-- Quasiperiodic constraint Lagrangian (eq. 1196–1197) with objective `obj`. -/
noncomputable def quasiperiodicConstraintLagrangian {n m : ℕ} (o : QuasiperiodicTorus n m)
    (obj : ℝ → (Fin m → ℝ) → ℝ) (h : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n))
    (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (κ : Fin (m + 1) → ℝ)
    (x : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ) (ϱ : Fin m → ℝ) : ℝ :=
  obj S ϱ +
    torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪μ φ t, deriv (x φ) t - S • o.f (x φ t)⟫) +
    torusIntegral (fun φ ↦ ⟪w φ, x (φ + ϱ) 0 - x φ 1⟫) + ∑ c : Fin (m + 1), κ c * h c (x 0 0)

/-- Time-adjoint quasiperiodic constraint Lagrangian of Proposition A.2 (`\label{prop: quasi}`). -/
noncomputable def quasiperiodicTimeLagrangian {n m : ℕ} (o : QuasiperiodicTorus n m)
    (h : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n))
    (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (κ : Fin (m + 1) → ℝ)
    (x : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ) (ϱ : Fin m → ℝ) : ℝ :=
  quasiperiodicConstraintLagrangian o (fun S _ ↦ Real.log S) h μ w κ x S ϱ

/-- Phase-adjoint quasiperiodic constraint Lagrangian of Corollary A.3 (`\label{cor:lambdaphi}`). -/
noncomputable def quasiperiodicPhaseLagrangian {n m : ℕ} (o : QuasiperiodicTorus n m) (idx : Fin m)
    (h : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n))
    (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (κ : Fin (m + 1) → ℝ)
    (x : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ) (ϱ : Fin m → ℝ) : ℝ :=
  quasiperiodicConstraintLagrangian o (fun _ ϱ ↦ -ϱ idx) h μ w κ x S ϱ

/-- Explicit definition of `quasiperiodicTimeLagrangian`. -/
theorem quasiperiodicTimeLagrangian_def {n m : ℕ} (o : QuasiperiodicTorus n m)
    (h : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n))
    (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (κ : Fin (m + 1) → ℝ)
    (x : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ) (ϱ : Fin m → ℝ) :
    quasiperiodicTimeLagrangian o h μ w κ x S ϱ =
      Real.log S +
        torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪μ φ t, deriv (x φ) t - S • o.f (x φ t)⟫) +
        torusIntegral (fun φ ↦ ⟪w φ, x (φ + ϱ) 0 - x φ 1⟫) +
        ∑ c : Fin (m + 1), κ c * h c (x 0 0) := by rfl

/-- Explicit definition of `quasiperiodicPhaseLagrangian`. -/
theorem quasiperiodicPhaseLagrangian_def {n m : ℕ} (o : QuasiperiodicTorus n m) (idx : Fin m)
    (h : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n))
    (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (κ : Fin (m + 1) → ℝ)
    (x : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ) (ϱ : Fin m → ℝ) :
    quasiperiodicPhaseLagrangian o idx h μ w κ x S ϱ =
      -ϱ idx +
        torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪μ φ t, deriv (x φ) t - S • o.f (x φ t)⟫) +
        torusIntegral (fun φ ↦ ⟪w φ, x (φ + ϱ) 0 - x φ 1⟫) +
        ∑ c : Fin (m + 1), κ c * h c (x 0 0) := by rfl

/-- Directional Gateaux stationarity of `quasiperiodicConstraintLagrangian` at `(o.γ, o.T, o.ρ)`. -/
def IsQuasiperiodicLagrangianStationary {n m : ℕ} (o : QuasiperiodicTorus n m)
    (obj : ℝ → (Fin m → ℝ) → ℝ) (h : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n))
    (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (κ : Fin (m + 1) → ℝ) : Prop :=
  ∀ (δx : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)) (δS : ℝ) (δϱ : Fin m → ℝ),
    ContDiff ℝ 1 (Function.uncurry δx) → (∀ t, IsZPeriodic (fun φ ↦ δx φ t)) →
    HasDerivAt (fun ε : ℝ ↦
      quasiperiodicConstraintLagrangian o obj h μ w κ
        (fun φ t ↦ o.γ φ t + ε • δx φ t) (o.T + ε * δS) (o.ρ + ε • δϱ)) 0 0

theorem hasDerivAt_phaseCond_sum {n cDim : ℕ} (x₀ dx₀ : EuclideanSpace ℝ (Fin n))
    {h : Fin cDim → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ c, ContDiff ℝ 1 (h c))
    (κ : Fin cDim → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ ∑ c : Fin cDim, κ c * h c (x₀ + ε • dx₀))
      (∑ c : Fin cDim, κ c * fderiv ℝ (h c) x₀ dx₀) 0 :=
  HasDerivAt.fun_sum fun c _ ↦ by
    have hlin : HasDerivAt (fun ε : ℝ ↦ x₀ + ε • dx₀) dx₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dx₀).const_add x₀
    have hhc : HasFDerivAt (h c) (fderiv ℝ (h c) x₀) (x₀ + (0 : ℝ) • dx₀) := by
      simpa using ((hh c).differentiable one_ne_zero x₀).hasFDerivAt
    exact (hhc.comp_hasDerivAt 0 hlin).const_mul (κ c)

/-- Directional Gateaux derivative of `quasiperiodicConstraintLagrangian` at `(o.γ, o.T, o.ρ)`. -/
theorem hasDerivAt_quasiperiodicConstraintLagrangian {n m : ℕ} (o : QuasiperiodicTorus n m)
    {obj : ℝ → (Fin m → ℝ) → ℝ} {dObj : ℝ}
    {h : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ c, ContDiff ℝ 1 (h c))
    {μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)} (hμ : ContDiff ℝ 1 (Function.uncurry μ))
    {w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)} (hw_cont : Continuous w) (κ : Fin (m + 1) → ℝ)
    {δx : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)} (hδx : ContDiff ℝ 1 (Function.uncurry δx))
    {δS : ℝ} {δϱ : Fin m → ℝ}
    (hobj : HasDerivAt (fun ε : ℝ ↦ obj (o.T + ε * δS) (o.ρ + ε • δϱ)) dObj 0) :
    HasDerivAt
      (fun ε : ℝ ↦ quasiperiodicConstraintLagrangian o obj h μ w κ
        (fun φ t ↦ o.γ φ t + ε • δx φ t) (o.T + ε * δS) (o.ρ + ε • δϱ))
      (dObj - δS * torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪μ φ t, o.f (o.γ φ t)⟫) +
        torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1,
          (⟪μ φ t, deriv (δx φ) t⟫ -
            ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (μ φ t), δx φ t⟫)) +
        torusIntegral (fun φ ↦ ⟪w φ, δx (φ + o.ρ) 0 - δx φ 1⟫) +
        ∑ i : Fin m, δϱ i * torusIntegral (fun φ ↦ ⟪w φ, o.derivPhase i (φ + o.ρ) 0⟫) +
        ∑ c : Fin (m + 1), κ c * fderiv ℝ (h c) (o.γ 0 0) (δx 0 0)) 0 := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by decide
  have hbulk := hasDerivAt_torus_bulk o.hf o.T (o.hγ_smooth.of_le h12) hμ hδx δS
  let γ0 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) := fun ψ ↦ o.γ ψ 0
  let δx0 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) := fun ψ ↦ δx ψ 0
  have hγ0_sm : ContDiff ℝ 1 γ0 := (o.hγ_smooth.of_le h12).comp (contDiff_id.prodMk contDiff_const)
  have hδx0_sm : ContDiff ℝ 1 δx0 := hδx.comp (contDiff_id.prodMk contDiff_const)
  let B : ℝ × (Fin m → ℝ) → ℝ := fun q ↦
    ⟪w q.2, (γ0 (q.2 + (o.ρ + q.1 • δϱ)) + q.1 • δx0 (q.2 + (o.ρ + q.1 • δϱ))) -
      (o.γ q.2 1 + q.1 • δx q.2 1)⟫
  let B' : ℝ × (Fin m → ℝ) → ℝ := fun q ↦
    ⟪w q.2, (fderiv ℝ γ0 (q.2 + (o.ρ + q.1 • δϱ)) δϱ +
      (δx0 (q.2 + (o.ρ + q.1 • δϱ)) + q.1 • fderiv ℝ δx0 (q.2 + (o.ρ + q.1 • δϱ)) δϱ)) -
      δx q.2 1⟫
  have hsh : Continuous (fun q : ℝ × (Fin m → ℝ) ↦ q.2 + (o.ρ + q.1 • δϱ)) :=
    continuous_snd.add (continuous_const.add (continuous_fst.smul continuous_const))
  have hB_cont : Continuous B := continuous_inner.comp ((hw_cont.comp continuous_snd).prodMk
    (((hγ0_sm.continuous.comp hsh).add (continuous_fst.smul (hδx0_sm.continuous.comp hsh))).sub
      ((o.hγ_smooth.continuous.comp (continuous_snd.prodMk continuous_const)).add
        (continuous_fst.smul (hδx.continuous.comp (continuous_snd.prodMk continuous_const))))))
  have hB'_cont : Continuous B' := continuous_inner.comp ((hw_cont.comp continuous_snd).prodMk
    ((((((hγ0_sm.continuous_fderiv one_ne_zero).comp hsh).clm_apply continuous_const).add
      ((hδx0_sm.continuous.comp hsh).add (continuous_fst.smul
        (((hδx0_sm.continuous_fderiv one_ne_zero).comp hsh).clm_apply continuous_const)))).sub
      (hδx.continuous.comp (continuous_snd.prodMk continuous_const)))))
  have hB_diff : ∀ ε φ, HasDerivAt (fun r ↦ B (r, φ)) (B' (ε, φ)) ε := fun ε φ ↦ by
    have hp : HasDerivAt (fun r : ℝ ↦ φ + (o.ρ + r • δϱ)) δϱ ε := by
      simpa using (((hasDerivAt_id ε).smul_const δϱ).const_add o.ρ).const_add φ
    have h1 := (hγ0_sm.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε hp
    have h2 := ((hasDerivAt_id ε).smul
      ((hδx0_sm.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε hp)).congr_deriv
      (by rw [one_smul, add_comm])
    have h3 : HasDerivAt (fun r : ℝ ↦ o.γ φ 1 + r • δx φ 1) (δx φ 1) ε := by
      simpa using ((hasDerivAt_id ε).smul_const (δx φ 1)).const_add (o.γ φ 1)
    exact ((hasDerivAt_const ε (w φ)).inner ℝ ((h1.add h2).sub h3)).congr_deriv (by simp [B'])
  refine (((hobj.add hbulk).add (hasDerivAt_torusIntegral hB_cont hB'_cont hB_diff 0)).add
    (hasDerivAt_phaseCond_sum (o.γ 0 0) (δx 0 0) hh κ)).congr_deriv ?_
  have hvar_eq : ∀ φ t, ⟪μ φ t, o.T • fderiv ℝ o.f (o.γ φ t) (δx φ t)⟫ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (μ φ t), δx φ t⟫ := fun φ t ↦ by
    rw [inner_toEuclideanCLM_transpose, o.toEuclideanCLM_varCoeff, smul_apply]
  have hB0_split : torusIntegral (fun φ ↦ B' (0, φ)) =
      torusIntegral (fun φ ↦ ⟪w φ, δx (φ + o.ρ) 0 - δx φ 1⟫) +
        ∑ i : Fin m, δϱ i * torusIntegral (fun φ ↦ ⟪w φ, o.derivPhase i (φ + o.ρ) 0⟫) := by
    have hδϱ_eq : δϱ = ∑ i : Fin m, δϱ i • Pi.single (M := fun _ : Fin m ↦ ℝ) i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    simp_rw [show ∀ φ, B' (0, φ) = ⟪w φ, δx (φ + o.ρ) 0 - δx φ 1⟫ +
        ∑ i : Fin m, δϱ i * ⟪w φ, o.derivPhase i (φ + o.ρ) 0⟫ from fun φ ↦ by
      change ⟪w φ, (fderiv ℝ γ0 (φ + (o.ρ + (0 : ℝ) • δϱ)) δϱ +
          (δx0 (φ + (o.ρ + (0 : ℝ) • δϱ)) +
            (0 : ℝ) • fderiv ℝ δx0 (φ + (o.ρ + (0 : ℝ) • δϱ)) δϱ)) - δx φ 1⟫ = _
      simp only [zero_smul, add_zero]
      rw [show (fderiv ℝ γ0 (φ + o.ρ) δϱ + δx0 (φ + o.ρ)) - δx φ 1 =
          (δx (φ + o.ρ) 0 - δx φ 1) + fderiv ℝ (fun ψ ↦ o.γ ψ 0) (φ + o.ρ) δϱ by
        dsimp [γ0, δx0]; abel, inner_add_right]
      congr 1; nth_rw 1 [hδϱ_eq]; rw [map_sum, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, real_inner_smul_right, o.derivPhase_def]]
    have hg1 : Continuous (fun φ ↦ ⟪w φ, δx (φ + o.ρ) 0 - δx φ 1⟫) :=
      continuous_inner.comp (hw_cont.prodMk ((hδx0_sm.continuous.comp
        (continuous_id.add continuous_const)).sub
        (hδx.continuous.comp (continuous_id.prodMk continuous_const))))
    have hg_term : ∀ i : Fin m, Continuous (fun φ ↦ δϱ i * ⟪w φ, o.derivPhase i (φ + o.ρ) 0⟫) :=
      fun i ↦ continuous_const.mul (continuous_inner.comp (hw_cont.prodMk
        ((o.contDiff_derivPhase_uncurry i).continuous.comp
          ((continuous_id.add continuous_const).prodMk continuous_const))))
    rw [torusIntegral_add hg1 (continuous_finset_sum_fn Finset.univ fun i _ ↦ hg_term i),
      torusIntegral_finset_sum Finset.univ fun i _ ↦ hg_term i]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun φ ↦ δϱ i * ⟪w φ, o.derivPhase i (φ + o.ρ) 0⟫) =
      fun φ ↦ δϱ i • ⟪w φ, o.derivPhase i (φ + o.ρ) 0⟫ from rfl, torusIntegral_smul, smul_eq_mul]
  simp_rw [hvar_eq, hB0_split]; ring

/-- Along any solution of the quasiperiodic adjoint ODE on `[0, 1]`, the pairing
`t ↦ ⟨μ(φ, t), tangentVec φ t idx⟩` is constant in `t ∈ [0, 1]`. -/
theorem inner_adjoint_tangentVec_const {n m : ℕ} (o : QuasiperiodicTorus n m)
    {μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)} {φ : Fin m → ℝ}
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (μ φ) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (μ φ t))) t)
    (idx : Fin (m + 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ⟪μ φ t, o.tangentVec φ t idx⟫ = ⟪μ φ 1, o.tangentVec φ 1 idx⟫ :=
  eq_at_one_of_hasDerivAt_zero (fun s hs ↦
    ((hode s hs).inner ℝ (hasDerivAt_tangentVec o idx φ s)).congr_deriv
      (by rw [inner_neg_left, inner_toEuclideanCLM_transpose]; ring)) ht

/-- Multiplier elimination (`w φ = μ φ 1`, `κ = 0`, without Dirac deltas) for
`IsQuasiperiodicLagrangianStationary` via testing `δx(φ, t) = o.tangentVec φ t r`. -/
theorem quasiperiodicLagrangianStationary_multipliers {n m : ℕ} (o : QuasiperiodicTorus n m)
    {obj : ℝ → (Fin m → ℝ) → ℝ} {dS : ℝ} {dϱ : Fin m → ℝ}
    (hobj : ∀ (δS : ℝ) (δϱ : Fin m → ℝ),
      HasDerivAt (fun ε : ℝ ↦ obj (o.T + ε * δS) (o.ρ + ε • δϱ))
        (dS * δS + ∑ i : Fin m, dϱ i * δϱ i) 0)
    {h : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ c, ContDiff ℝ 1 (h c))
    (hh_trans : IsUnit (phaseTransversalityMat o h))
    {μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hμ : ContDiff ℝ 1 (Function.uncurry μ)) (hμ_per : ∀ t, IsZPeriodic (fun φ ↦ μ φ t))
    {w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)} (hw_cont : Continuous w) (hw_per : IsZPeriodic w)
    {κ : Fin (m + 1) → ℝ} (hstat : IsQuasiperiodicLagrangianStationary o obj h μ w κ) :
    (∀ φ, w φ = μ φ 1) ∧ κ = 0 ∧
      (∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (μ φ) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (μ φ t))) t) ∧
      (∀ φ, μ (φ + o.ρ) 0 = μ φ 1) ∧
      torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪μ φ t, o.derivTime φ t⟫) = o.T * dS ∧
      (∀ i : Fin m, torusIntegral (fun φ ↦ ⟪μ φ 1, o.derivPhase i φ 1⟫) = -dϱ i) := by
  have hgateaux : ∀ (δx : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)) (δS : ℝ) (δϱ : Fin m → ℝ),
      ContDiff ℝ 1 (Function.uncurry δx) → (∀ t, IsZPeriodic (fun φ ↦ δx φ t)) →
      (dS * δS + ∑ i : Fin m, dϱ i * δϱ i) -
        δS * torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪μ φ t, o.f (o.γ φ t)⟫) +
        torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1,
          (⟪μ φ t, deriv (δx φ) t⟫ -
            ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (μ φ t), δx φ t⟫)) +
        torusIntegral (fun φ ↦ ⟪w φ, δx (φ + o.ρ) 0 - δx φ 1⟫) +
        ∑ i : Fin m, δϱ i * torusIntegral (fun φ ↦ ⟪w φ, o.derivPhase i (φ + o.ρ) 0⟫) +
        ∑ c : Fin (m + 1), κ c * fderiv ℝ (h c) (o.γ 0 0) (δx 0 0) = 0 :=
    fun δx δS δϱ hδx hδx_per ↦
      (hasDerivAt_quasiperiodicConstraintLagrangian o hh hμ hw_cont κ hδx
        (hobj δS δϱ)).unique (hstat δx δS δϱ hδx hδx_per)
  have hint_f : torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪μ φ t, o.f (o.γ φ t)⟫) = dS := by
    have hS := hgateaux (fun _ _ ↦ 0) 1 0 contDiff_const (fun _ _ _ ↦ rfl); simp at hS; linarith
  have hint_time : torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪μ φ t, o.derivTime φ t⟫) =
      o.T * dS := by
    simp_rw [o.derivTime_eq_smul_f, real_inner_smul_right, intervalIntegral.integral_const_mul,
      show ∀ φ, o.T * ∫ t in (0 : ℝ)..1, ⟪μ φ t, o.f (o.γ φ t)⟫ =
        o.T • (∫ t in (0 : ℝ)..1, ⟪μ φ t, o.f (o.γ φ t)⟫) from fun _ ↦ rfl,
      torusIntegral_smul, smul_eq_mul, hint_f]
  have hint_w_phase : ∀ i : Fin m,
      torusIntegral (fun φ ↦ ⟪w φ, o.derivPhase i (φ + o.ρ) 0⟫) = -dϱ i := fun i ↦ by
    have hρ := hgateaux (fun _ _ ↦ 0) 0 (Pi.single (M := fun _ : Fin m ↦ ℝ) i (1 : ℝ))
      contDiff_const (fun _ _ _ ↦ rfl)
    simp only [mul_zero, zero_add, zero_mul, sub_zero, deriv_const, inner_zero_right, sub_self,
      intervalIntegral.integral_zero, torusIntegral_const, add_zero, map_zero,
      Finset.sum_const_zero, Pi.single_apply, ite_mul, one_mul, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hρ; linarith
  have hκ : κ = 0 := isUnit_mulVec_eq_zero hh_trans <| funext fun r ↦ by
    have htest := hgateaux (fun φ t ↦ o.tangentVec φ t r) 0 0
      (contDiff_tangentVec o r) (isZPeriodic_tangentVec o r)
    have hb0 : ∀ φ t, ⟪μ φ t, deriv (fun s ↦ o.tangentVec φ s r) t⟫ -
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (μ φ t), o.tangentVec φ t r⟫ = 0 :=
      fun φ t ↦ by
        rw [(hasDerivAt_tangentVec o r φ t).deriv, inner_toEuclideanCLM_transpose, sub_self]
    have hq0 : ∀ φ, o.tangentVec (φ + o.ρ) 0 r - o.tangentVec φ 1 r = 0 := fun φ ↦ by
      rw [tangentVec_qper o r φ, sub_self]
    simp only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      sub_zero, hb0, intervalIntegral.integral_zero, torusIntegral_const, hq0,
      inner_zero_right] at htest
    simpa [Matrix.mulVec, dotProduct, mul_comm] using htest
  obtain ⟨hode, hw_eq, hqper_sub⟩ := (torus_eulerLagrange_iff
    o.contDiff_varCoeff_uncurry.continuous o.isZPeriodic_varCoeff hμ hμ_per
    (b₁ := w) hw_cont hw_per (b₀ := fun φ ↦ w (φ - o.ρ))
    (hw_cont.comp (continuous_id.sub continuous_const)) (hw_per.comp_sub o.ρ)).mp
    fun δx hδx hδx_per ↦ by
      have h0 := hgateaux δx 0 0 hδx hδx_per
      simp only [hκ, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        sub_zero] at h0
      rwa [torus_bdry_shift w hw_cont hw_per (fun φ ↦ δx φ 1) (fun φ ↦ δx φ 0)
        (hδx.continuous.comp (continuous_id.prodMk continuous_const))
        (hδx.continuous.comp (continuous_id.prodMk continuous_const)) (hδx_per 0) o.ρ] at h0
  refine ⟨hw_eq, hκ, hode, fun φ ↦ by rw [← hw_eq φ, ← hqper_sub (φ + o.ρ), add_sub_cancel_right],
    hint_time, fun i ↦ ?_⟩
  simpa only [show ∀ φ, ⟪w φ, o.derivPhase i (φ + o.ρ) 0⟫ = ⟪μ φ 1, o.derivPhase i φ 1⟫ from
    fun φ ↦ by rw [hw_eq φ, ← o.derivPhase_add_one i φ 0, zero_add]] using hint_w_phase i

/-- General equivalence for `quasiperiodicConstraintLagrangian` under `phaseTransversalityMat`. -/
theorem exists_quasiperiodicLagrangianStationary_iff {n m : ℕ} (o : QuasiperiodicTorus n m)
    {obj : ℝ → (Fin m → ℝ) → ℝ} {dS : ℝ} {dϱ : Fin m → ℝ}
    (hobj : ∀ (δS : ℝ) (δϱ : Fin m → ℝ),
      HasDerivAt (fun ε : ℝ ↦ obj (o.T + ε * δS) (o.ρ + ε • δϱ))
        (dS * δS + ∑ i : Fin m, dϱ i * δϱ i) 0)
    {h : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ c, ContDiff ℝ 1 (h c))
    (hh_trans : IsUnit (phaseTransversalityMat o h))
    {μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hμ : ContDiff ℝ 1 (Function.uncurry μ)) (hμ_per : ∀ t, IsZPeriodic (fun φ ↦ μ φ t)) :
    (∃ (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (κ : Fin (m + 1) → ℝ),
      Continuous w ∧ IsZPeriodic w ∧ IsQuasiperiodicLagrangianStationary o obj h μ w κ) ↔
      (∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (μ φ) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (μ φ t))) t) ∧
      (∀ φ, μ (φ + o.ρ) 0 = μ φ 1) ∧
      (∀ idx : Fin (m + 1),
        torusIntegral (fun φ ↦ ⟪μ φ 1, o.tangentVec φ 1 idx⟫) =
          Fin.cases (o.T * dS) (fun i ↦ -dϱ i) idx) := by
  have hconst_time : ∀ (hode : ∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (μ φ) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (μ φ t))) t) (φ),
      (∫ t in (0 : ℝ)..1, ⟪μ φ t, o.derivTime φ t⟫) = ⟪μ φ 1, o.derivTime φ 1⟫ := fun hode φ ↦ by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ ⟪μ φ 1, o.derivTime φ 1⟫) (fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      simpa using inner_adjoint_tangentVec_const o (hode φ) 0 ht),
      intervalIntegral.integral_const, sub_zero, one_smul]
  constructor
  · rintro ⟨w, κ, hw_cont, hw_per, hstat⟩
    obtain ⟨_, _, hode, hqper, hint_time, hint_phase⟩ :=
      quasiperiodicLagrangianStationary_multipliers o hobj hh hh_trans hμ hμ_per hw_cont hw_per
        hstat
    refine ⟨hode, hqper, fun idx ↦ Fin.cases ?_ (fun i ↦ by simpa using hint_phase i) idx⟩
    simpa only [QuasiperiodicTorus.tangentVec_zero, Fin.cases_zero, hconst_time hode] using
      hint_time
  · rintro ⟨hode, hqper, hnorm⟩
    have hw_cont : Continuous (fun φ ↦ μ φ 1) :=
      hμ.continuous.comp (continuous_id.prodMk continuous_const)
    refine ⟨fun φ ↦ μ φ 1, 0, hw_cont, hμ_per 1, fun δx δS δϱ hδx hδx_per ↦
      (hasDerivAt_quasiperiodicConstraintLagrangian o hh hμ hw_cont 0 hδx
        (hobj δS δϱ)).congr_deriv ?_⟩
    have hel := (torus_eulerLagrange_iff o.contDiff_varCoeff_uncurry.continuous
      o.isZPeriodic_varCoeff hμ hμ_per (b₁ := fun φ ↦ μ φ 1) hw_cont (hμ_per 1)
      (b₀ := fun φ ↦ μ (φ - o.ρ) 1) (hw_cont.comp (continuous_id.sub continuous_const))
      ((hμ_per 1).comp_sub o.ρ)).mpr
      ⟨hode, fun _ ↦ rfl, fun φ ↦ by rw [← hqper (φ - o.ρ), sub_add_cancel]⟩ δx hδx hδx_per
    have hbdry := torus_bdry_shift (fun φ ↦ μ φ 1) hw_cont (hμ_per 1)
      (fun φ ↦ δx φ 1) (fun φ ↦ δx φ 0)
      (hδx.continuous.comp (continuous_id.prodMk continuous_const))
      (hδx.continuous.comp (continuous_id.prodMk continuous_const)) (hδx_per 0) o.ρ
    have hint_f : torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪μ φ t, o.f (o.γ φ t)⟫) = dS := by
      have h0 := hnorm 0; simp only [QuasiperiodicTorus.tangentVec_zero, Fin.cases_zero] at h0
      refine mul_left_cancel₀ o.hT.ne' ?_; rw [← h0, ← funext (hconst_time hode)]
      simp_rw [o.derivTime_eq_smul_f, real_inner_smul_right, intervalIntegral.integral_const_mul,
        show ∀ φ, o.T * ∫ t in (0 : ℝ)..1, ⟪μ φ t, o.f (o.γ φ t)⟫ =
          o.T • (∫ t in (0 : ℝ)..1, ⟪μ φ t, o.f (o.γ φ t)⟫) from fun _ ↦ rfl,
        torusIntegral_smul, smul_eq_mul]
    have hphase_sum : ∑ i : Fin m, δϱ i *
        torusIntegral (fun φ ↦ ⟪μ φ 1, o.derivPhase i (φ + o.ρ) 0⟫) =
        -(∑ i : Fin m, dϱ i * δϱ i) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := hnorm i.succ; simp only [QuasiperiodicTorus.tangentVec_succ, Fin.cases_succ] at hi
      simp_rw [show ∀ φ, ⟪μ φ 1, o.derivPhase i (φ + o.ρ) 0⟫ = ⟪μ φ 1, o.derivPhase i φ 1⟫ from
        fun φ ↦ by rw [← o.derivPhase_add_one i φ 0, zero_add], hi]; ring
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hint_f, hphase_sum]
    linarith

/-- **Proposition A.2** (`\label{prop: quasi}`, lines 1181–1212): stationarity of
`quasiperiodicTimeLagrangian` for some `(w, κ)` iff the quasiperiodic time-adjoint BVP. -/
theorem exists_quasiperiodicTimeLagrangianStationary_iff {n m : ℕ} (o : QuasiperiodicTorus n m)
    {h : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ c, ContDiff ℝ 1 (h c))
    (hh_trans : IsUnit (phaseTransversalityMat o h))
    {μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hμ : ContDiff ℝ 1 (Function.uncurry μ)) (hμ_per : ∀ t, IsZPeriodic (fun φ ↦ μ φ t)) :
    (∃ (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (κ : Fin (m + 1) → ℝ),
      Continuous w ∧ IsZPeriodic w ∧
        IsQuasiperiodicLagrangianStationary o (fun S _ ↦ Real.log S) h μ w κ) ↔
      (∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (μ φ) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (μ φ t))) t) ∧
      (∀ φ, μ (φ + o.ρ) 0 = μ φ 1) ∧
      (∀ idx : Fin (m + 1),
        torusIntegral (fun φ ↦ ⟪μ φ 1, o.tangentVec φ 1 idx⟫) = if idx = 0 then 1 else 0) := by
  have hobj : ∀ (δS : ℝ) (δϱ : Fin m → ℝ),
      HasDerivAt (fun ε : ℝ ↦ Real.log (o.T + ε * δS))
        ((o.T)⁻¹ * δS + ∑ i : Fin m, (0 : ℝ) * δϱ i) 0 := fun δS _ ↦ by
    have hlin : HasDerivAt (fun ε : ℝ ↦ o.T + ε * δS) δS 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const δS).const_add o.T
    exact (hlin.log (by simpa using o.hT.ne')).congr_deriv (by simp [div_eq_inv_mul])
  rw [exists_quasiperiodicLagrangianStationary_iff o hobj hh hh_trans hμ hμ_per]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun idx ↦ ?_
  exact Fin.cases (by simp [mul_inv_cancel₀ o.hT.ne']) (fun _ ↦ by simp) idx

/-- **Corollary A.3** (`\label{cor:lambdaphi}`, lines 1213–1216): replacing `Real.log S` by `-ϱ i`
characterizes the `i`-th quasiperiodic phase-adjoint BVP. -/
theorem exists_quasiperiodicPhaseLagrangianStationary_iff {n m : ℕ} (o : QuasiperiodicTorus n m)
    (i : Fin m) {h : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ c, ContDiff ℝ 1 (h c))
    (hh_trans : IsUnit (phaseTransversalityMat o h))
    {μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hμ : ContDiff ℝ 1 (Function.uncurry μ)) (hμ_per : ∀ t, IsZPeriodic (fun φ ↦ μ φ t)) :
    (∃ (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (κ : Fin (m + 1) → ℝ),
      Continuous w ∧ IsZPeriodic w ∧
        IsQuasiperiodicLagrangianStationary o (fun _ ϱ ↦ -ϱ i) h μ w κ) ↔
      (∀ φ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (μ φ) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (μ φ t))) t) ∧
      (∀ φ, μ (φ + o.ρ) 0 = μ φ 1) ∧
      (∀ idx : Fin (m + 1),
        torusIntegral (fun φ ↦ ⟪μ φ 1, o.tangentVec φ 1 idx⟫) =
          if idx = i.succ then 1 else 0) := by
  let dϱ : Fin m → ℝ := Pi.single (M := fun _ : Fin m ↦ ℝ) i (-1 : ℝ)
  have hobj : ∀ (δS : ℝ) (δϱ : Fin m → ℝ),
      HasDerivAt (fun ε : ℝ ↦ -(o.ρ + ε • δϱ) i)
        ((0 : ℝ) * δS + ∑ j : Fin m, dϱ j * δϱ j) 0 := fun _ δϱ ↦ by
    have hsum : ∑ j : Fin m, dϱ j * δϱ j = -δϱ i := by simp [dϱ, Pi.single_apply]
    rw [show (fun ε : ℝ ↦ -(o.ρ + ε • δϱ) i) = fun ε ↦ -o.ρ i + ε * (-δϱ i) from
      funext fun _ ↦ by simp; ring, zero_mul, zero_add, hsum]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-δϱ i)).const_add (-o.ρ i)
  rw [exists_quasiperiodicLagrangianStationary_iff o hobj hh hh_trans hμ hμ_per]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun idx ↦ ?_
  refine Fin.cases (by simp [(Fin.succ_ne_zero i).symm]) (fun j ↦ ?_) idx
  by_cases hji : j = i <;> simp [dϱ, hji]

/-- Moore–Penrose dual matrix `(∇(0,0)ᵀ ∇(0,0))⁻¹ ∇(0,0)ᵀ ∈ ℝ^{(m+1) × n}` of `o.nablaMat 0 0`. -/
noncomputable def canonicalPhaseDualMat {n m : ℕ} (o : QuasiperiodicTorus n m) :
    Matrix (Fin (m + 1)) (Fin n) ℝ :=
  ((o.nablaMat 0 0)ᵀ * o.nablaMat 0 0)⁻¹ * (o.nablaMat 0 0)ᵀ

/-- Canonical affine phase conditions `h_c(x) = ((∇(0,0)ᵀ ∇(0,0))⁻¹ ∇(0,0)ᵀ (x - γ(0,0)))_c`. -/
noncomputable def canonicalPhaseCond {n m : ℕ} (o : QuasiperiodicTorus n m) (c : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (canonicalPhaseDualMat o *ᵥ (x - o.γ 0 0).ofLp) c

/-- Explicit definition of `canonicalPhaseCond`. -/
theorem canonicalPhaseCond_def {n m : ℕ} (o : QuasiperiodicTorus n m) (c : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin n)) :
    canonicalPhaseCond o c x = (canonicalPhaseDualMat o *ᵥ (x - o.γ 0 0).ofLp) c := by rfl

/-- `C¹` regularity of each `canonicalPhaseCond o c`. -/
theorem contDiff_canonicalPhaseCond {n m : ℕ} (o : QuasiperiodicTorus n m) (c : Fin (m + 1)) :
    ContDiff ℝ 1 (canonicalPhaseCond o c) := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ canonicalPhaseDualMat o c j)
  rw [show canonicalPhaseCond o c = fun x ↦ ⟪v, x - o.γ 0 0⟫ from funext fun x ↦ by
    simp [canonicalPhaseCond_def, Matrix.mulVec, dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, v, mul_comm]]
  exact contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)

/-- Vanishing `canonicalPhaseCond o c (o.γ 0 0) = 0` at `o.γ 0 0`. -/
@[simp] theorem canonicalPhaseCond_apply_zero {n m : ℕ} (o : QuasiperiodicTorus n m)
    (c : Fin (m + 1)) : canonicalPhaseCond o c (o.γ 0 0) = 0 := by simp [canonicalPhaseCond_def]

/-- Exact identity `phaseTransversalityMat o (canonicalPhaseCond o) = 1` for every torus `o`. -/
theorem phaseTransversalityMat_canonicalPhaseCond {n m : ℕ} (o : QuasiperiodicTorus n m) :
    phaseTransversalityMat o (canonicalPhaseCond o) = 1 := by
  let G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (o.nablaMat 0 0)ᵀ * o.nablaMat 0 0
  have hG_det : IsUnit G.det := by
    rw [isUnit_iff_ne_zero]; intro hdet
    obtain ⟨u, hu_ne, hu_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hquad : (o.nablaMat 0 0 *ᵥ u) ⬝ᵥ (o.nablaMat 0 0 *ᵥ u) = 0 := by
      calc (o.nablaMat 0 0 *ᵥ u) ⬝ᵥ (o.nablaMat 0 0 *ᵥ u)
          = ((o.nablaMat 0 0 *ᵥ u) ᵥ* o.nablaMat 0 0) ⬝ᵥ u := Matrix.dotProduct_mulVec _ _ _
        _ = ((o.nablaMat 0 0)ᵀ *ᵥ (o.nablaMat 0 0 *ᵥ u)) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
        _ = (G *ᵥ u) ⬝ᵥ u := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hu_zero, zero_dotProduct]
    have hnorm : ∀ j : Fin n, (o.nablaMat 0 0 *ᵥ u) j = 0 := fun j ↦ sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        (by simpa [dotProduct, sq] using hquad) j (Finset.mem_univ j)
    exact hu_ne ((o.nablaMat_mulVec_eq_zero_iff 0 0 u).mp (funext hnorm))
  have hpinv : canonicalPhaseDualMat o * o.nablaMat 0 0 = 1 := by
    rw [canonicalPhaseDualMat, Matrix.mul_assoc]; exact Matrix.nonsing_inv_mul G hG_det
  ext r c
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ canonicalPhaseDualMat o c j)
  have hd : HasFDerivAt (canonicalPhaseCond o c) (innerSL ℝ v) (o.γ 0 0) := by
    rw [show canonicalPhaseCond o c = fun x ↦ ⟪v, x - o.γ 0 0⟫ from funext fun x ↦ by
      simp [canonicalPhaseCond_def, Matrix.mulVec, dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, v, mul_comm]]
    exact ((innerSL ℝ v).hasFDerivAt.comp (o.γ 0 0)
      (((hasFDerivAt_id (o.γ 0 0)).sub (hasFDerivAt_const (o.γ 0 0) (o.γ 0 0))).congr_fderiv
        (sub_zero _))).congr_fderiv (ContinuousLinearMap.comp_id _)
  rw [phaseTransversalityMat_apply, hd.fderiv, innerSL_apply_apply]
  have hinner : ⟪v, o.tangentVec 0 0 r⟫ = (canonicalPhaseDualMat o * o.nablaMat 0 0) c r := by
    simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, mul_comm]
  rw [hinner, hpinv]; simp [Matrix.one_apply, eq_comm]

/-- Unconditional transversality witness
`IsUnit (phaseTransversalityMat o (canonicalPhaseCond o))`. -/
theorem isUnit_phaseTransversalityMat_canonicalPhaseCond {n m : ℕ} (o : QuasiperiodicTorus n m) :
    IsUnit (phaseTransversalityMat o (canonicalPhaseCond o)) := by
  rw [phaseTransversalityMat_canonicalPhaseCond o]; exact isUnit_one


end Papers.arxiv_2404_13429
