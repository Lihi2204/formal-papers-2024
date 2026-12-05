module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v1,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09498.LinearProcessCLT
public import Papers.arxiv_2409_09498.SampledCovariance

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.StrongLaw

/-!
# Self-Normalized Sums, Variance Ratios, and Finite-Mean Convergence

Formalizes the self-normalized partial sum $S_n(X, T)$, conditional-to-unconditional variance
ratio $R_n(T)$, unit-square Riemann-sum representation, and finite-mean convergence
$R_n(T) \xrightarrow{\text{a.s.}, P} 1$ of Ould-Haye and Philippe (`arXiv:2409.09498`), under
standard Lean axioms:

* `sampledLinearSelfNormalizedSum`, `sampledVarianceRatio`, `sampledVarianceRatio_ae_eq`,
  `sampledLinearSelfNormalizedSum_ae_eq_sqrt_ratio_mul`,
  `double_sum_eq_sq_mul_unitSquare_integral`, `integral_unitSquare_abs_sub_rpow`.
* `ae_tendsto_sampledVarianceRatio_finite_mean`,
  `tendstoInMeasure_sampledVarianceRatio_finite_mean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_09498

/-! ### 1. Core Definitions, Positivity, and Unit-Square Integral Identities -/

section CoreDefinitions

/-- Self-normalized (unconditional-variance normalized) sampled partial sum
$S_n(X, T) = (\mathrm{Var}(\sum_{k = 1}^n Y_k))^{-1/2} \sum_{k = 1}^n Y_k$. -/
noncomputable def sampledLinearSelfNormalizedSum {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → ℝ)
    (ε : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (P : Measure Ω) (n : ℕ) (ω : Ω) : ℝ :=
  (√(Var[sampledLinearSum a ε τ n; P]))⁻¹ * sampledLinearSum a ε τ n ω

/-- Definitional expansion of `sampledLinearSelfNormalizedSum`. -/
lemma sampledLinearSelfNormalizedSum_def {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → ℝ)
    (ε : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (P : Measure Ω) (n : ℕ) :
    sampledLinearSelfNormalizedSum a ε τ P n = fun ω ↦
      (√(Var[sampledLinearSum a ε τ n; P]))⁻¹ * sampledLinearSum a ε τ n ω := by rfl

/-- Pointwise evaluation of `sampledLinearSelfNormalizedSum`. -/
@[simp, grind =]
lemma sampledLinearSelfNormalizedSum_apply {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → ℝ)
    (ε : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (P : Measure Ω) (n : ℕ) (ω : Ω) :
    sampledLinearSelfNormalizedSum a ε τ P n ω =
      (√(Var[sampledLinearSum a ε τ n; P]))⁻¹ * sampledLinearSum a ε τ n ω := by rfl

/-- Conditional-to-unconditional variance ratio
$R_n(T) = \mathrm{Var}(\sum_{k = 1}^n Y_k \mid T) / \mathrm{Var}(\sum_{k = 1}^n Y_k)$. -/
noncomputable def sampledVarianceRatio {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → ℝ)
    (ε : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (P : Measure Ω) (n : ℕ) (ω : Ω) : ℝ :=
  (Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω /
    Var[sampledLinearSum a ε τ n; P]

/-- Definitional expansion of `sampledVarianceRatio`. -/
lemma sampledVarianceRatio_def {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → ℝ)
    (ε : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (P : Measure Ω) (n : ℕ) :
    sampledVarianceRatio a ε τ P n = fun ω ↦
      (Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω /
        Var[sampledLinearSum a ε τ n; P] := by rfl

/-- Pointwise evaluation of `sampledVarianceRatio`. -/
@[simp, grind =]
lemma sampledVarianceRatio_apply {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → ℝ)
    (ε : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (P : Measure Ω) (n : ℕ) (ω : Ω) :
    sampledVarianceRatio a ε τ P n ω =
      (Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω /
        Var[sampledLinearSum a ε τ n; P] := by rfl

/-- Renewal-$\sigma$-algebra measurability of `sampledVarianceRatio`. -/
lemma measurable_sampledVarianceRatio {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → ℝ)
    (ε : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (P : Measure Ω) (n : ℕ) :
    Measurable[renewalSigma τ] (sampledVarianceRatio a ε τ P n) := by
  rw [sampledVarianceRatio_def]
  exact stronglyMeasurable_condVar.measurable.div_const _

/-- Ambient measurability of `sampledVarianceRatio` when all interarrivals $\tau_i$ are
measurable. -/
lemma measurable_sampledVarianceRatio_of_measurable {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → ℝ)
    (ε : ℤ → Ω → ℝ) {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i)) (P : Measure Ω) (n : ℕ) :
    Measurable (sampledVarianceRatio a ε τ P n) :=
  (measurable_sampledVarianceRatio a ε τ P n).mono (renewalSigma_le hτ_meas) le_rfl

/-- Almost-sure double-sum autocovariance representation of $R_n(T)$. -/
theorem sampledVarianceRatio_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    (n : ℕ) :
    sampledVarianceRatio a ε τ P n =ᵐ[P] fun ω ↦
      (∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
        linearAutocov a σSq
          ((linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ))) /
      (∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
        sampledLinearAutocov P a σSq τ ((k : ℤ) - (k' : ℤ))) := by
  have hden := variance_sampledLinearSum_eq_sum_sampledLinearAutocov ha hε_indep hε_ident hε_meas
    hε_mem hε_mean hτ_indep hτ_ident hτ_meas hτε n
  filter_upwards [condVariance_sampledLinearSum_ae_eq_sum_autocov ha hε_indep hε_ident hε_meas
    hε_mem hε_mean hτ_meas hτε n] with ω hnum
  rw [sampledVarianceRatio_apply, hnum, hden, hε_var]

/-- Pointwise factorization $S_n(X, T) = \sqrt{R_n(T)}\, S'_n(X, T)$ whenever the conditional
variance is strictly positive. -/
lemma sampledLinearSelfNormalizedSum_eq_sqrt_ratio_mul_of_condVariance_pos {Ω : Type*}
    [MeasurableSpace Ω] (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (P : Measure Ω) (n : ℕ)
    {ω : Ω} (hcv : 0 < (Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω) :
    sampledLinearSelfNormalizedSum a ε τ P n ω =
      √(sampledVarianceRatio a ε τ P n ω) * sampledLinearNormalizedSum a ε τ P n ω := by
  rw [sampledLinearSelfNormalizedSum_apply, sampledVarianceRatio_apply,
    sampledLinearNormalizedSum_apply, Real.sqrt_div hcv.le]
  have hne := (Real.sqrt_pos.mpr hcv).ne'
  by_cases hv0 : √(Var[sampledLinearSum a ε τ n; P]) = 0 <;> [simp [hv0]; field_simp [hne, hv0]]

/-- Almost-sure factorization $S_n(X, T) = \sqrt{R_n(T)}\, S'_n(X, T)$ whenever
$0 < \mathrm{Var}(\sum_{k=1}^n Y_k)$. -/
theorem sampledLinearSelfNormalizedSum_ae_eq_sqrt_ratio_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω)
    (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    {n : ℕ} (hv : 0 < Var[sampledLinearSum a ε τ n; P]) :
    sampledLinearSelfNormalizedSum a ε τ P n =ᵐ[P] fun ω ↦
      √(sampledVarianceRatio a ε τ P n ω) * sampledLinearNormalizedSum a ε τ P n ω := by
  classical
  have hv_sum := variance_sampledLinearSum_eq_sum_sampledLinearAutocov ha hε_indep hε_ident
    hε_meas hε_mem hε_mean hτ_indep hτ_ident hτ_meas hτε n
  have hn : 1 ≤ n := by
    by_contra h0; have hn0 : n = 0 := by omega
    rw [hn0, Finset.range_zero, Finset.sum_empty] at hv_sum; rw [hn0] at hv; linarith
  have hσ_pos : 0 < Var[ε 0; P] := by
    rcases eq_or_lt_of_le (variance_nonneg (ε 0) P) with h0 | hpos
    · exfalso; rw [← h0] at hv_sum
      simp [sampledLinearAutocov_apply, linearAutocov_apply] at hv_sum; linarith
    · exact hpos
  have hne : ∃ i, a i ≠ 0 := by
    by_contra hall; push Not at hall
    simp [sampledLinearAutocov_apply, linearAutocov_apply, hall] at hv_sum; linarith
  filter_upwards [condVariance_sampledLinearSum_ae_eq_mul_weightSqSum ha hε_indep hε_ident hε_meas
    hε_mem hε_mean hτ_meas hτε n] with ω hcv
  refine sampledLinearSelfNormalizedSum_eq_sqrt_ratio_mul_of_condVariance_pos a ε τ P n ?_
  rw [hcv]
  let i₀ := Nat.find hne; let j₀ : ℤ := (linearRenewalTime τ n ω : ℤ) - i₀
  have hw_eq : sampledLinearWeight a τ n j₀ ω = a i₀ := by
    rw [sampledLinearWeight_apply, Finset.sum_eq_single (n - 1)]
    · rw [show n - 1 + 1 = n by omega,
        show (linearRenewalTime τ n ω : ℤ) - j₀ = i₀ by dsimp only [j₀]; ring, coeffAt_natCast]
    · intro k hk _
      have := linearRenewalTime_strictMono_of_pos hτ_pos
        (by rw [Finset.mem_range] at hk; omega : k + 1 < n) ω
      rcases lt_or_ge ((linearRenewalTime τ (k + 1) ω : ℤ) - j₀) 0 with hu | hu
      · exact coeffAt_of_neg a hu
      · rw [coeffAt_def, ite_eq_left_iff.mpr fun h ↦ absurd hu h]
        by_contra h0; exact Nat.find_min hne (by dsimp only [j₀] at hu ⊢; omega) h0
    · exact fun h0 ↦ absurd (Finset.mem_range.mpr (by omega : n - 1 < n)) h0
  have hsq_le : (a i₀) ^ 2 ≤ sampledLinearWeightSqSum a τ n ω := by
    rw [sampledLinearWeightSqSum_apply, ← hw_eq]
    exact (summable_detWeight_sq ha (fun k ↦ (linearRenewalTime τ (k + 1) ω : ℤ)) n).le_tsum j₀
      fun _ _ ↦ sq_nonneg _
  exact lt_of_lt_of_le (mul_pos hσ_pos (sq_pos_of_ne_zero (Nat.find_spec hne)))
    (mul_le_mul_of_nonneg_left hsq_le hσ_pos.le)

private lemma restrict_unitSquare_Ioo_eq_Icc :
    (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) : Measure (ℝ × ℝ)) =
      volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_congr_set Ioo_ae_eq_Icc,
    Measure.prod_restrict, ← Measure.volume_eq_prod]

private lemma unitInterval_integral_floor_eq {n : ℕ} (hn : 1 ≤ n) (g : ℕ → ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1, g ⌊(n : ℝ) * x⌋₊ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let cell (k : ℕ) : Set ℝ := Set.Ico ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)
  have hpart : (⋃ k ∈ Finset.range n, cell k) = Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_iUnion, Finset.mem_range, cell, Set.mem_Ico]
    exact ⟨fun ⟨k, hk, hx1, hx2⟩ ↦ ⟨(div_nonneg (Nat.cast_nonneg k) hn_pos.le).trans hx1,
        hx2.trans_le ((div_le_one hn_pos).mpr (by exact_mod_cast hk))⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨⌊(n : ℝ) * x⌋₊,
        (Nat.floor_lt (mul_nonneg hn_pos.le hx0)).mpr (by nlinarith),
        (div_le_iff₀ hn_pos).mpr
          ((Nat.floor_le (mul_nonneg hn_pos.le hx0)).trans_eq (mul_comm _ _)),
        (lt_div_iff₀ hn_pos).mpr
          (by rw [mul_comm]; push_cast; exact Nat.lt_floor_add_one ((n : ℝ) * x))⟩⟩
  have hdisj : ((Finset.range n : Set ℕ)).PairwiseDisjoint cell := fun i _ j _ hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ by
      rcases lt_or_gt_of_ne hij with h | h
      · have hle : (((i + 1 : ℕ) : ℝ) / n) ≤ (j : ℝ) / n :=
          div_le_div_of_nonneg_right (by exact_mod_cast h) hn_pos.le
        linarith [hxi.2, hxj.1]
      · have hle : (((j + 1 : ℕ) : ℝ) / n) ≤ (i : ℝ) / n :=
          div_le_div_of_nonneg_right (by exact_mod_cast h) hn_pos.le
        linarith [hxj.2, hxi.1]
  have hcell_val : ∀ k x, x ∈ cell k → ⌊(n : ℝ) * x⌋₊ = k := fun k x hx ↦
    (Nat.floor_eq_iff (mul_nonneg hn_pos.le ((div_nonneg (Nat.cast_nonneg k)
      hn_pos.le).trans hx.1))).mpr ⟨by rw [mul_comm]; exact (div_le_iff₀ hn_pos).mp hx.1,
      by rw [mul_comm]; exact_mod_cast (lt_div_iff₀ hn_pos).mp hx.2⟩
  have hint_cell : ∀ k ∈ Finset.range n,
      IntegrableOn (fun x : ℝ ↦ g ⌊(n : ℝ) * x⌋₊) (cell k) volume := fun k _ ↦
    (integrableOn_const (C := |g k|) (hs := measure_Ico_lt_top.ne)).mono'
      ((measurable_of_countable g).comp
        (Nat.measurable_floor.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ by
        rw [Real.norm_eq_abs, hcell_val k x hx])
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc, ← hpart,
    integral_biUnion_finset (Finset.range n) (fun _ _ ↦ measurableSet_Ico) hdisj hint_cell,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setIntegral_congr_fun measurableSet_Ico fun x hx ↦ congrArg g (hcell_val k x hx),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn_pos.le)]
  push_cast; field_simp [hn_pos.ne']; ring

/-- Deterministic Riemann-sum / unit-square integral identity: for any $n \ge 1$ and
$f : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$,
$\sum_{k=0}^{n-1} \sum_{k'=0}^{n-1} f(k, k') = n^2 \int_{[0, 1]^2} f(\lfloor nx \rfloor,
\lfloor ny \rfloor)\, dx\, dy$. -/
theorem double_sum_eq_sq_mul_unitSquare_integral {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, f k k' =
      (n : ℝ) ^ 2 * ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        f ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let B : ℝ := (Finset.range n ×ˢ Finset.range n).sup'
    ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn, Finset.mem_range.mpr hn⟩⟩
    fun q ↦ |f q.1 q.2|
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ f ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊) :=
    (Measurable.of_discrete (f := Function.uncurry f)).comp
      ((Nat.measurable_floor.comp (measurable_const.mul measurable_fst)).prodMk
        (Nat.measurable_floor.comp (measurable_const.mul measurable_snd)))
  have hfin : volume (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
  have hint_cc : IntegrableOn (fun p : ℝ × ℝ ↦ f ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, IntegrableOn, ← restrict_unitSquare_Ioo_eq_Icc]
    refine (integrableOn_const (C := B) (hs := hfin.ne)).mono' hmeas.aestronglyMeasurable
      ((ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun p hp ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun q : ℕ × ℕ ↦ |f q.1 q.2|) (b := (⌊(n : ℝ) * p.1⌋₊, ⌊(n : ℝ) * p.2⌋₊))
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        ((Nat.floor_lt (mul_nonneg hn_pos.le hp.1.1.le)).mpr (by nlinarith [hp.1.2])),
        Finset.mem_range.mpr
        ((Nat.floor_lt (mul_nonneg hn_pos.le hp.2.1.le)).mpr (by nlinarith [hp.2.2]))⟩)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_cc]
  simp_rw [fun x ↦ unitInterval_integral_floor_eq hn (fun k' ↦ f ⌊(n : ℝ) * x⌋₊ k'),
    integral_const_mul]
  rw [unitInterval_integral_floor_eq hn (fun k ↦ ∑ k' ∈ Finset.range n, f k k')]
  field_simp [hn_pos.ne']

/-- Clamped variant of `double_sum_eq_sq_mul_unitSquare_integral`. -/
lemma double_sum_eq_sq_mul_unitSquare_integral_min {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, f k k' =
      (n : ℝ) ^ 2 * ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        f (min (n - 1) ⌊(n : ℝ) * p.1⌋₊) (min (n - 1) ⌊(n : ℝ) * p.2⌋₊) :=
  (double_sum_eq_sq_mul_unitSquare_integral hn fun k k' ↦
      f (min (n - 1) k) (min (n - 1) k')).symm.trans
    (Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun k' hk' ↦ by
      rw [Finset.mem_range] at hk hk'
      rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]) |>.symm

private lemma integrableOn_unitSquare_abs_sub_rpow {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ r)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume := by
  simpa only [neg_neg] using integrableOn_prod_abs_sub_rpow_neg (β := -r) (by linarith)

/-- Exact unit-square beta-diagonal integral: for $d > 0$,
$\int_{[0, 1]^2} |x - y|^{2d - 1}\, dx\, dy = \frac{1}{d(2d + 1)}$. -/
theorem integral_unitSquare_abs_sub_rpow {d : ℝ} (hd : 0 < d) :
    ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, |p.1 - p.2| ^ (2 * d - 1) =
      1 / (d * (2 * d + 1)) := by
  have h := integral_prod_abs_sub_rpow_neg (β := 1 - 2 * d) (by linarith)
  rw [show -(1 - 2 * d) = 2 * d - 1 by ring,
    show (1 - (1 - 2 * d)) * (2 - (1 - 2 * d)) = 2 * (d * (2 * d + 1)) by ring] at h
  rw [h]; field_simp [hd.ne', (by linarith : 2 * d + 1 ≠ 0)]

end CoreDefinitions

/-! ### 2. Shared Renewal Helpers and Regime 1: Finite Mean $\mathbb{E}[\Delta_1] < \infty$ -/

section FiniteMeanRegime

lemma measurable_linearRenewalTime {Ω : Type*} [MeasurableSpace Ω]
    {τ : ℕ → Ω → ℕ} (hτ : ∀ i, Measurable (τ i)) (m : ℕ) : Measurable (linearRenewalTime τ m) :=
  (funext (linearRenewalTime_apply τ m)) ▸ Finset.measurable_sum _ fun i _ ↦ hτ i

lemma hasLaw_natCast_renewal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) {μ : Measure ℝ}
    (hτ_law : HasLaw (fun ω ↦ (τ 0 ω : ℝ)) μ P) :
    let Δ : ℕ → Ω → ℝ := fun j ω ↦ (τ j ω : ℝ)
    (∀ j, Measurable (Δ j)) ∧ iIndepFun Δ P ∧ (∀ j, HasLaw (Δ j) μ P) :=
  ⟨fun j ↦ Measurable.of_discrete.comp (hτ_meas j),
    hτ_indep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) fun _ ↦ Measurable.of_discrete,
    fun j ↦ ⟨(Measurable.of_discrete.comp (hτ_meas j)).aemeasurable,
      ((hτ_ident j).comp (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ))).map_eq.trans
        hτ_law.map_eq⟩⟩

lemma exists_const_bound_abs_linearAutocov {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) (σSq : ℝ) : ∃ K > 0, ∀ h : ℤ, |linearAutocov a σSq h| ≤ K :=
  let ⟨K, hK, hbd⟩ := exists_bound_abs_linearAutocov ha σSq
  ⟨K, hK, fun h ↦ (hbd h).trans (mul_le_of_le_one_right hK.le
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) h.natAbs])
      (by linarith [ha.2.1])))⟩

/-- Normalized double-sum autocovariance expression `∑_{k,k'<n} σ_X(T_{k+1} - T_{k'+1}) / a_n`. -/
@[expose] noncomputable def scaledAutocovDoubleSum {Ω : Type*} (a : ℕ → ℝ) (σSq : ℝ)
    (τ : ℕ → Ω → ℕ) (a_scale : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, linearAutocov a σSq
    ((linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ))) / a_scale n

/-- Definitional expansion of `scaledAutocovDoubleSum`. -/
lemma scaledAutocovDoubleSum_def {Ω : Type*} (a : ℕ → ℝ) (σSq : ℝ) (τ : ℕ → Ω → ℕ)
    (a_scale : ℕ → ℝ) (n : ℕ) :
    scaledAutocovDoubleSum a σSq τ a_scale n = fun ω ↦
      (∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, linearAutocov a σSq
        ((linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ))) /
        a_scale n := rfl

/-- Pointwise evaluation of `scaledAutocovDoubleSum`. -/
lemma scaledAutocovDoubleSum_apply {Ω : Type*} (a : ℕ → ℝ) (σSq : ℝ) (τ : ℕ → Ω → ℕ)
    (a_scale : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    scaledAutocovDoubleSum a σSq τ a_scale n ω =
      (∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, linearAutocov a σSq
        ((linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ))) /
        a_scale n := rfl

lemma integrable_linearAutocov_renewal_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    (σSq : ℝ) {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i)) (j k : ℕ) :
    Integrable (fun ω ↦ linearAutocov a σSq
      ((linearRenewalTime τ j ω : ℤ) - (linearRenewalTime τ k ω : ℤ))) P := by
  obtain ⟨K, _, hbd⟩ := exists_const_bound_abs_linearAutocov ha σSq
  have hT := measurable_linearRenewalTime hτ_meas
  exact Integrable.of_bound (((Measurable.of_discrete (f := fun q : ℕ × ℕ ↦
    linearAutocov a σSq ((q.1 : ℤ) - (q.2 : ℤ)))).comp ((hT j).prodMk (hT k))).aestronglyMeasurable)
    K (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hbd _)

private lemma sampledLinearAutocov_sub_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (a : ℕ → ℝ) (σSq : ℝ) {τ : ℕ → Ω → ℕ}
    (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) (k k' : ℕ) :
    sampledLinearAutocov P a σSq τ ((k : ℤ) - (k' : ℤ)) =
      ∫ ω, linearAutocov a σSq
        ((linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ)) ∂P := by
  wlog hkk : k' ≤ k generalizing k k'
  · rw [← sampledLinearAutocov_neg, neg_sub, this k' k (le_of_not_ge hkk)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [← linearAutocov_neg, neg_sub])
  have hid := identDistrib_sum_Ico_range hτ_indep hτ_ident hτ_meas (k' + 1) (k - k')
  have hdiff : (fun ω ↦ linearAutocov a σSq
      ((linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ))) =
      (fun l : ℕ ↦ linearAutocov a σSq (l : ℤ)) ∘
        fun ω ↦ ∑ i ∈ Finset.Ico (k' + 1) ((k' + 1) + (k - k')), τ i ω := by
    ext ω; simp only [Function.comp_def]; congr 1
    have := linearRenewalTime_sub_eq_sum τ (by omega : k' + 1 ≤ k + 1) ω
    have := linearRenewalTime_mono τ (by omega : k' + 1 ≤ k + 1) ω
    rw [show (k' + 1) + (k - k') = k + 1 by omega]; omega
  rw [hdiff, (hid.comp (u := fun l : ℕ ↦ linearAutocov a σSq (l : ℤ))
    Measurable.of_discrete).integral_eq]
  simp only [Function.comp_def, sampledLinearAutocov_apply, linearRenewalTime_apply,
    show ((k : ℤ) - k').natAbs = k - k' by omega]

lemma integrable_scaledAutocovDoubleSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    (σSq : ℝ) {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i)) (a_scale : ℕ → ℝ) (n : ℕ) :
    Integrable (scaledAutocovDoubleSum a σSq τ a_scale n) P :=
  (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun k' _ ↦
    integrable_linearAutocov_renewal_sub ha σSq hτ_meas (k + 1) (k' + 1)).div_const _

lemma sum_sampledLinearAutocov_div_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) (σSq : ℝ) {τ : ℕ → Ω → ℕ}
    (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) (a_scale : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
      sampledLinearAutocov P a σSq τ ((k : ℤ) - (k' : ℤ))) / a_scale n =
      ∫ ω, scaledAutocovDoubleSum a σSq τ a_scale n ω ∂P := by
  have ht := fun k k' ↦
    integrable_linearAutocov_renewal_sub (P := P) ha σSq hτ_meas (k + 1) (k' + 1)
  simp only [scaledAutocovDoubleSum, integral_div]; congr 1
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun k' _ ↦ ht k k']
  exact Finset.sum_congr rfl fun k _ ↦
    ((integral_finsetSum _ fun k' _ ↦ ht k k').trans (Finset.sum_congr rfl fun k' _ ↦
      (sampledLinearAutocov_sub_eq_integral a σSq hτ_indep hτ_ident hτ_meas k k').symm)).symm

lemma ae_unitSquare_off_diag :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)),
      p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2 := by
  rw [← restrict_unitSquare_Ioo_eq_Icc]
  have hdiag : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.volume_eq_prod,
      Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    simp [Set.preimage, measure_singleton]
  exact (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).and
    (ae_restrict_of_ae (ae_iff.mpr (by simpa only [not_not] using hdiag)))

lemma renewal_diff_ge_floor_diff {Ω : Type*} {τ : ℕ → Ω → ℕ}
    (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (j l : ℕ) (ω : Ω) :
    Int.natAbs ((j : ℤ) - l) ≤
      ((linearRenewalTime τ (j + 1) ω : ℤ) - (linearRenewalTime τ (l + 1) ω : ℤ)).natAbs := by
  wlog hlj : l ≤ j generalizing j l
  · rw [show Int.natAbs ((j : ℤ) - l) = Int.natAbs ((l : ℤ) - j) by omega,
      show ((linearRenewalTime τ (j + 1) ω : ℤ) - (linearRenewalTime τ (l + 1) ω : ℤ)).natAbs =
        ((linearRenewalTime τ (l + 1) ω : ℤ) - (linearRenewalTime τ (j + 1) ω : ℤ)).natAbs by omega]
    exact this l j (le_of_not_ge hlj)
  have hT := linearRenewalTime_sub_eq_sum τ (Nat.add_le_add_right hlj 1) ω
  have := linearRenewalTime_mono τ (Nat.add_le_add_right hlj 1) ω
  have hsum : j - l ≤ linearRenewalTime τ (j + 1) ω - linearRenewalTime τ (l + 1) ω := by
    rw [hT]; simpa [Nat.card_Ico] using Finset.sum_le_sum (s := Finset.Ico (l + 1) (j + 1))
      (f := fun _ ↦ 1) (g := fun i ↦ τ i ω) fun i _ ↦ hτ_pos i ω
  omega

lemma tendsto_floor_mul_div {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * x⌋₊ : ℝ) / n) atTop (𝓝 x) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by
      have hsub : Tendsto (fun n : ℕ ↦ x - (n : ℝ)⁻¹) atTop (𝓝 (x - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa only [sub_zero] using hsub)
    tendsto_const_nhds
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hle := div_le_div_of_nonneg_right (Nat.lt_floor_add_one ((n : ℝ) * x)).le hn_pos.le
      rw [add_div, one_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hle; linarith)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
      ((Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hx)).trans_eq (mul_comm _ _)))

/-- Normalized renewal kernel `σ_X(T_{⌊nx⌋+1} - T_{⌊ny⌋+1}) / a_n^{2d-1}` on `[0, 1]^2 × Ω`. -/
@[expose] noncomputable def renewalKernel {Ω : Type*} (a : ℕ → ℝ) (σSq d : ℝ) (τ : ℕ → Ω → ℕ)
    (a_norm : ℕ → ℝ) (n : ℕ) (p : ℝ × ℝ) (ω : Ω) : ℝ :=
  linearAutocov a σSq
    ((linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℤ) -
      (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℤ)) / (a_norm n) ^ (2 * d - 1)

/-- Definitional expansion of `renewalKernel`. -/
lemma renewalKernel_def {Ω : Type*} (a : ℕ → ℝ) (σSq d : ℝ) (τ : ℕ → Ω → ℕ)
    (a_norm : ℕ → ℝ) (n : ℕ) :
    renewalKernel a σSq d τ a_norm n = fun p ω ↦
      linearAutocov a σSq
        ((linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℤ) -
          (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℤ)) / (a_norm n) ^ (2 * d - 1) := rfl

/-- Pointwise evaluation of `renewalKernel`. -/
lemma renewalKernel_apply {Ω : Type*} (a : ℕ → ℝ) (σSq d : ℝ) (τ : ℕ → Ω → ℕ)
    (a_norm : ℕ → ℝ) (n : ℕ) (p : ℝ × ℝ) (ω : Ω) :
    renewalKernel a σSq d τ a_norm n p ω =
      linearAutocov a σSq
        ((linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℤ) -
          (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℤ)) / (a_norm n) ^ (2 * d - 1) := rfl

lemma measurable_renewalAtFloor {Ω : Type*} [MeasurableSpace Ω] {τ : ℕ → Ω → ℕ}
    (hτ_meas : ∀ i, Measurable (τ i)) (n : ℕ) (proj : ℝ × ℝ → ℝ) (hp : Measurable proj) :
    Measurable (fun z : (ℝ × ℝ) × Ω ↦ linearRenewalTime τ (⌊(n : ℝ) * proj z.1⌋₊ + 1) z.2) :=
  fun s hs ↦ by
    rw [show (fun z : (ℝ × ℝ) × Ω ↦ linearRenewalTime τ (⌊(n : ℝ) * proj z.1⌋₊ + 1) z.2) ⁻¹' s =
        ⋃ k : ℕ, ({z : (ℝ × ℝ) × Ω | ⌊(n : ℝ) * proj z.1⌋₊ = k} ∩
        {z : (ℝ × ℝ) × Ω | linearRenewalTime τ (k + 1) z.2 ∈ s}) by ext ⟨_, _⟩; simp]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.inter
      ((Nat.measurable_floor.comp (measurable_const.mul (hp.comp measurable_fst)))
        (measurableSet_singleton k))
      (((measurable_linearRenewalTime hτ_meas (k + 1)).comp measurable_snd) hs)

lemma measurable_renewalKernel {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → ℝ) (σSq d : ℝ)
    {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i)) (a_norm : ℕ → ℝ) (n : ℕ) :
    Measurable (fun z : (ℝ × ℝ) × Ω ↦ renewalKernel a σSq d τ a_norm n z.1 z.2) :=
  ((Measurable.of_discrete (f := fun q : ℕ × ℕ ↦
    linearAutocov a σSq ((q.1 : ℤ) - (q.2 : ℤ)))).comp
    ((measurable_renewalAtFloor hτ_meas n Prod.fst measurable_fst).prodMk
      (measurable_renewalAtFloor hτ_meas n Prod.snd measurable_snd))).div_const _

private lemma norm_finiteMeanKernel_le {Ω : Type*} {a : ℕ → ℝ} {d σSq K : ℝ} (hd1 : d < 1 / 2)
    (hK : 0 < K)
    (hbd_cov : ∀ h : ℤ, |linearAutocov a σSq h| ≤ K * ((h.natAbs : ℝ) + 1) ^ (2 * d - 1))
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) {p : ℝ × ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (hne : p.1 ≠ p.2) :
    ‖renewalKernel a σSq d τ Nat.cast n p ω‖ ≤ K * |p.1 - p.2| ^ (2 * d - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let h_nat := ((linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℤ) -
    (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℤ)).natAbs
  have hxy_le : |p.1 - p.2| ≤ ((h_nat : ℝ) + 1) / n := by
    have hfl := renewal_diff_ge_floor_diff hτ_pos ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊ ω
    have hnat_eq : (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊) : ℝ) =
        |(⌊(n : ℝ) * p.1⌋₊ : ℝ) - ⌊(n : ℝ) * p.2⌋₊| := by
      simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using
        Nat.cast_natAbs (α := ℝ) ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)
    have hxy_bd : (n : ℝ) * |p.1 - p.2| ≤ |(⌊(n : ℝ) * p.1⌋₊ : ℝ) - ⌊(n : ℝ) * p.2⌋₊| + 1 := by
      rw [← abs_of_pos hn_pos, ← abs_mul, mul_sub, abs_of_pos hn_pos]
      rcases le_total p.2 p.1 with h | h
      · have := Nat.floor_le (mul_nonneg hn_pos.le hp.2.1.le)
        have := Nat.lt_floor_add_one ((n : ℝ) * p.1)
        rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h hn_pos.le)),
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.floor_mono
            (mul_le_mul_of_nonneg_left h hn_pos.le))))]; linarith
      · have := Nat.floor_le (mul_nonneg hn_pos.le hp.1.1.le)
        have := Nat.lt_floor_add_one ((n : ℝ) * p.2)
        rw [abs_sub_comm ((n : ℝ) * p.1), abs_sub_comm (⌊(n : ℝ) * p.1⌋₊ : ℝ),
          abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h hn_pos.le)),
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.floor_mono
            (mul_le_mul_of_nonneg_left h hn_pos.le))))]; linarith
    rw [le_div_iff₀ hn_pos]; linarith [hxy_bd, hnat_eq, (Nat.cast_le (α := ℝ)).mpr hfl]
  rw [renewalKernel, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
  exact (div_le_div_of_nonneg_right (hbd_cov _) (Real.rpow_nonneg hn_pos.le _)).trans
    ((by rw [mul_div_assoc, ← Real.div_rpow (by positivity) hn_pos.le] :
      _ = K * (((h_nat : ℝ) + 1) / n) ^ (2 * d - 1)).trans_le (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (abs_sub_pos.mpr hne) hxy_le (by linarith)) hK.le))

private lemma tendsto_finiteMeanKernel {Ω : Type*} {a : ℕ → ℝ} {d C_d σSq μτ : ℝ}
    (ha : IsLongMemoryFilter a d C_d) (hμτ_pos : 0 < μτ) {τ : ℕ → Ω → ℕ} {ω : Ω}
    (hω : Tendsto (fun m : ℕ ↦ (linearRenewalTime τ m ω : ℝ) / m) atTop (𝓝 μτ))
    {p : ℝ × ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (hne : p.1 ≠ p.2) :
    Tendsto (fun n : ℕ ↦ renewalKernel a σSq d τ Nat.cast n p ω) atTop
      (𝓝 (surgailisCoeff σSq d C_d * μτ ^ (2 * d - 1) * |p.1 - p.2| ^ (2 * d - 1))) := by
  have hT_coord : ∀ {x : ℝ}, 0 < x →
      Tendsto (fun n : ℕ ↦ (linearRenewalTime τ (⌊(n : ℝ) * x⌋₊ + 1) ω : ℝ) / n)
        atTop (𝓝 (μτ * x)) := fun {x} hx ↦ by
    have hfl := (tendsto_add_atTop_nat 1).comp
      (tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hx))
    have hfloor1 : Tendsto (fun n : ℕ ↦ ((⌊(n : ℝ) * x⌋₊ + 1 : ℕ) : ℝ) / n) atTop (𝓝 x) := by
      have hsum : Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * x⌋₊ : ℝ) / n + (n : ℝ)⁻¹) atTop (𝓝 (x + 0)) :=
        (tendsto_floor_mul_div hx.le).add
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [add_zero] at hsum
      refine hsum.congr' (eventually_ge_atTop 1 |>.mono fun n _ ↦ ?_)
      push_cast; rw [add_div, one_div]
    refine ((hω.comp hfl).mul hfloor1).congr' (eventually_ge_atTop 1 |>.mono fun n _ ↦ ?_)
    dsimp only [Function.comp_def]
    field_simp [(by positivity : ((⌊(n : ℝ) * x⌋₊ + 1 : ℕ) : ℝ) ≠ 0)]
  let h_seq : ℕ → ℕ := fun n ↦ ((linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℤ) -
    (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℤ)).natAbs
  have hscaled : Tendsto (fun n : ℕ ↦ ((h_seq n : ℝ) + 1) / n) atTop (𝓝 (μτ * |p.1 - p.2|)) := by
    have habs : Tendsto (fun n : ℕ ↦
        |(linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℝ) / n -
          (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℝ) / n| + (n : ℝ)⁻¹)
        atTop (𝓝 (|μτ * p.1 - μτ * p.2| + 0)) :=
      (((hT_coord hp.1.1).sub (hT_coord hp.2.1)).abs).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [← mul_sub, abs_mul, abs_of_pos hμτ_pos, add_zero] at habs
    refine habs.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnat_eq : (h_seq n : ℝ) = |(linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℝ) -
        (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℝ)| := by
      simpa only [h_seq, Int.cast_abs, Int.cast_sub, Int.cast_natCast] using
        Nat.cast_natAbs (α := ℝ) ((linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℤ) -
          (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℤ))
    dsimp only; rw [hnat_eq, ← sub_div, abs_div, abs_of_pos hn_pos, add_div, one_div]
  have hh_top : Tendsto h_seq atTop atTop := by
    have hh_r : Tendsto (fun n : ℕ ↦ (h_seq n : ℝ) + 1) atTop atTop :=
      (hscaled.pos_mul_atTop (mul_pos hμτ_pos (abs_sub_pos.mpr hne))
        tendsto_natCast_atTop_atTop).congr'
        (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
          rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne'])
    rw [tendsto_atTop_atTop]; intro B
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hh_r.eventually (eventually_gt_atTop ((B : ℝ) + 1)))
    exact ⟨N, fun n hn ↦
      Nat.le_of_lt (by exact_mod_cast (by linarith [hN n hn] : (B : ℝ) < h_seq n))⟩
  have hprod := ((tendsto_linearAutocov_div_add_one_rpow ha σSq).comp hh_top).mul
    ((Real.continuousAt_rpow_const _ (2 * d - 1)
      (Or.inl (mul_pos hμτ_pos (abs_sub_pos.mpr hne)).ne')).tendsto.comp hscaled)
  rw [Real.mul_rpow hμτ_pos.le (abs_nonneg _), ← mul_assoc] at hprod
  refine hprod.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hh_pos : (0 : ℝ) < (h_seq n : ℝ) + 1 := by positivity
  dsimp only [Function.comp_def, renewalKernel]
  rw [show linearAutocov a σSq ((linearRenewalTime τ (⌊(n : ℝ) * p.1⌋₊ + 1) ω : ℤ) -
        (linearRenewalTime τ (⌊(n : ℝ) * p.2⌋₊ + 1) ω : ℤ)) = linearAutocov a σSq (h_seq n : ℤ) by
        simp only [h_seq, linearAutocov_apply, Int.natAbs_natCast],
    Real.div_rpow hh_pos.le hn_pos.le]
  field_simp [(Real.rpow_pos_of_pos hh_pos (2 * d - 1)).ne',
    (Real.rpow_pos_of_pos hn_pos (2 * d - 1)).ne']

lemma scaledAutocovDoubleSum_eq_unitSquare_renewalKernel {Ω : Type*} (a : ℕ → ℝ)
    (σSq d : ℝ) (τ : ℕ → Ω → ℕ) (a_norm : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    scaledAutocovDoubleSum a σSq τ (fun m ↦ (m : ℝ) ^ 2 * (a_norm m) ^ (2 * d - 1)) n ω =
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, renewalKernel a σSq d τ a_norm n p ω := by
  simp only [scaledAutocovDoubleSum, double_sum_eq_sq_mul_unitSquare_integral hn, renewalKernel,
    integral_div]
  rw [mul_div_mul_left _ _ (sq_pos_of_pos (Nat.cast_pos.mpr hn)).ne']

private lemma tendsto_num_finite_mean {Ω : Type*} {a : ℕ → ℝ} {d C_d σSq μτ : ℝ}
    (ha : IsLongMemoryFilter a d C_d) (hμτ_pos : 0 < μτ) {τ : ℕ → Ω → ℕ}
    (hτ_pos : ∀ i ω, 1 ≤ τ i ω) {ω : Ω}
    (hω : Tendsto (fun m : ℕ ↦ (linearRenewalTime τ m ω : ℝ) / m) atTop (𝓝 μτ)) :
    Tendsto (fun n : ℕ ↦
      scaledAutocovDoubleSum a σSq τ (fun m : ℕ ↦ (m : ℝ) ^ (2 * d + 1)) n ω) atTop
      (𝓝 (surgailisCoeff σSq d C_d * μτ ^ (2 * d - 1) * (1 / (d * (2 * d + 1))))) := by
  obtain ⟨K, hK, hbd_cov⟩ := exists_bound_abs_linearAutocov ha σSq
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ renewalKernel a σSq d τ Nat.cast n p ω)
      (volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (((Measurable.of_discrete (f := fun q : ℕ × ℕ ↦ linearAutocov a σSq
      ((linearRenewalTime τ (q.1 + 1) ω : ℤ) - (linearRenewalTime τ (q.2 + 1) ω : ℤ)))).comp
      ((Nat.measurable_floor.comp (measurable_const.mul measurable_fst)).prodMk
        (Nat.measurable_floor.comp (measurable_const.mul measurable_snd)))).div_const
      _).aestronglyMeasurable
  have hsq_lim := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (F := fun n p ↦ renewalKernel a σSq d τ Nat.cast n p ω)
    (f := fun p : ℝ × ℝ ↦ surgailisCoeff σSq d C_d * μτ ^ (2 * d - 1) * |p.1 - p.2| ^ (2 * d - 1))
    (fun p ↦ K * |p.1 - p.2| ^ (2 * d - 1)) (Eventually.of_forall hmeas)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ae_unitSquare_off_diag.mono fun p ⟨hp, hne⟩ ↦
      norm_finiteMeanKernel_le ha.2.1 hK hbd_cov hτ_pos hn ω hp hne)
    ((integrableOn_unitSquare_abs_sub_rpow (by linarith [ha.1])).const_mul K)
    (ae_unitSquare_off_diag.mono fun p ⟨hp, hne⟩ ↦
      tendsto_finiteMeanKernel (σSq := σSq) ha hμτ_pos hω hp hne)
  rw [integral_const_mul, integral_unitSquare_abs_sub_rpow ha.1] at hsq_lim
  refine hsq_lim.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hrp : (n : ℝ) ^ (2 * d + 1) = (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * d - 1) := by
    rw [show 2 * d + 1 = 2 + (2 * d - 1) by ring,
      Real.rpow_add (Nat.cast_pos.mpr hn), Real.rpow_two]
  rw [← scaledAutocovDoubleSum_eq_unitSquare_renewalKernel a σSq d τ Nat.cast hn ω]
  simp only [scaledAutocovDoubleSum, hrp]

/-- Almost-sure convergence $R_n(T) \xrightarrow{\text{a.s.}} 1$ in the finite-mean renewal regime
$\mathbb{E}[\tau_0] < \infty$. -/
theorem ae_tendsto_sampledVarianceRatio_finite_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq) (hε_var : Var[ε 0; P] = σSq)
    {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    (hτ_int : Integrable (fun ω ↦ (τ 0 ω : ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ sampledVarianceRatio a ε τ P n ω) atTop (𝓝 1) := by
  have hμτ_pos : 0 < ∫ ω, (τ 0 ω : ℝ) ∂P := zero_lt_one.trans_le
    ((by simp : (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂P).trans_le
      (integral_mono (integrable_const _) hτ_int fun ω ↦ by exact_mod_cast hτ_pos 0 ω))
  have hslln : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ (linearRenewalTime τ m ω : ℝ) / m) atTop
      (𝓝 (∫ ω', (τ 0 ω' : ℝ) ∂P)) :=
    (strong_law_ae_real (fun i ω ↦ (τ i ω : ℝ)) hτ_int
      (fun i j hij ↦ (hτ_indep.indepFun hij).comp
        (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)) Measurable.of_discrete)
      (fun i ↦ (hτ_ident i).comp (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)))).mono
      fun ω hω ↦ hω.congr fun m ↦ by simp [linearRenewalTime_apply, div_eq_inv_mul]
  let L := surgailisCoeff σSq d C_d * (∫ ω, (τ 0 ω : ℝ) ∂P) ^ (2 * d - 1) * (1 / (d * (2 * d + 1)))
  have hL_pos : 0 < L :=
    mul_pos (mul_pos (surgailisCoeff_pos hσ ha.1 ha.2.1 ha.2.2.1)
      (Real.rpow_pos_of_pos hμτ_pos _)) (one_div_pos.mpr (mul_pos ha.1 (by linarith [ha.1])))
  obtain ⟨K, hK, hbd_cov⟩ := exists_bound_abs_linearAutocov ha σSq
  let a_sc : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (2 * d + 1)
  have hdom_sq := (integrableOn_unitSquare_abs_sub_rpow (r := 2 * d - 1)
    (by linarith [ha.1])).const_mul K
  have hnum_bd : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P,
      ‖scaledAutocovDoubleSum a σSq τ a_sc n ω‖ ≤ K * (1 / (d * (2 * d + 1))) :=
    eventually_ge_atTop 1 |>.mono fun n hn ↦ ae_of_all _ fun ω ↦ by
      have hae_le := ae_unitSquare_off_diag.mono fun p ⟨hp, hne⟩ ↦
        norm_finiteMeanKernel_le ha.2.1 hK hbd_cov hτ_pos hn ω hp hne
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ renewalKernel a σSq d τ Nat.cast n p ω)
          (volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
        (((Measurable.of_discrete (f := fun q : ℕ × ℕ ↦ linearAutocov a σSq
          ((linearRenewalTime τ (q.1 + 1) ω : ℤ) - (linearRenewalTime τ (q.2 + 1) ω : ℤ)))).comp
          ((Nat.measurable_floor.comp (measurable_const.mul measurable_fst)).prodMk
            (Nat.measurable_floor.comp (measurable_const.mul measurable_snd)))).div_const
          _).aestronglyMeasurable
      have hrp : (n : ℝ) ^ (2 * d + 1) = (n : ℝ) ^ 2 * (n : ℝ) ^ (2 * d - 1) := by
        rw [show 2 * d + 1 = 2 + (2 * d - 1) by ring, Real.rpow_add (Nat.cast_pos.mpr hn),
          Real.rpow_two]
      rw [show scaledAutocovDoubleSum a σSq τ a_sc n ω = ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ
          Set.Icc (0 : ℝ) 1, renewalKernel a σSq d τ Nat.cast n p ω by
        have hsc := scaledAutocovDoubleSum_eq_unitSquare_renewalKernel a σSq d τ Nat.cast hn ω
        simp only [scaledAutocovDoubleSum, a_sc, hrp] at hsc ⊢; exact hsc]
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono_ae (hdom_sq.mono' hmeas hae_le).norm hdom_sq hae_le).trans_eq
          (by rw [integral_const_mul, integral_unitSquare_abs_sub_rpow ha.1]))
  have hden_lim : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
      sampledLinearAutocov P a σSq τ ((k : ℤ) - (k' : ℤ))) / a_sc n) atTop (𝓝 L) := by
    simp_rw [sum_sampledLinearAutocov_div_eq_integral ha σSq hτ_indep hτ_ident hτ_meas a_sc]
    simpa using tendsto_integral_filter_of_dominated_convergence (μ := P)
      (F := scaledAutocovDoubleSum a σSq τ a_sc) (f := fun _ ↦ L)
      (fun _ ↦ K * (1 / (d * (2 * d + 1))))
      (Eventually.of_forall fun n ↦
        (integrable_scaledAutocovDoubleSum ha σSq hτ_meas a_sc n).aestronglyMeasurable)
      hnum_bd (integrable_const _)
      (hslln.mono fun ω hω ↦ tendsto_num_finite_mean ha hμτ_pos hτ_pos hω)
  filter_upwards [ae_all_iff.mpr (sampledVarianceRatio_ae_eq ha.summable_sq hε_indep hε_ident
    hε_meas hε_mem hε_mean hε_var hτ_indep hτ_ident hτ_meas hτε), hslln] with ω hratio_eq hω
  have hdiv_lim := (tendsto_num_finite_mean (σSq := σSq) ha hμτ_pos hτ_pos hω).div hden_lim
    hL_pos.ne'
  rw [div_self hL_pos.ne'] at hdiv_lim
  refine hdiv_lim.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  dsimp only [Pi.div_apply, scaledAutocovDoubleSum]
  rw [hratio_eq n, div_div_div_cancel_right₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne']

/-- Convergence in probability $R_n(T) \xrightarrow{P} 1$ in the finite-mean renewal regime
$\mathbb{E}[\tau_0] < \infty$. -/
theorem tendstoInMeasure_sampledVarianceRatio_finite_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_meas : ∀ j : ℤ, Measurable (ε j))
    (hε_mem : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {σSq : ℝ} (hσ : 0 < σSq)
    (hε_var : Var[ε 0; P] = σSq) {τ : ℕ → Ω → ℕ} (hτ_pos : ∀ i ω, 1 ≤ τ i ω)
    (hτ_indep : iIndepFun τ P) (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P)
    (hτ_int : Integrable (fun ω ↦ (τ 0 ω : ℝ)) P) :
    TendstoInMeasure P (sampledVarianceRatio a ε τ P) atTop (fun _ ↦ (1 : ℝ)) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (measurable_sampledVarianceRatio_of_measurable a ε hτ_meas P n).aestronglyMeasurable)
    (ae_tendsto_sampledVarianceRatio_finite_mean ha hε_indep hε_ident hε_meas hε_mem hε_mean hσ
      hε_var hτ_pos hτ_indep hτ_ident hτ_meas hτε hτ_int)

end FiniteMeanRegime

end Papers.arxiv_2409_09498
