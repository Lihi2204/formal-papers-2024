module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valery Doobko and Elena Karachanskaya, "Indicator Random Processes and its Application for
Modeling Open Stochastic Systems", arXiv:2402.02493 (v1), https://arxiv.org/abs/2402.02493v1.
Original paper copyright (c) 2024 Valery Doobko, Elena Karachanskaya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/


public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_02493.IndicatorProcess

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Independence.Process.HasIndepIncrements

/-!
# Two-Dimensional Subspace-Switching Diffusion and Conditional Gaussian Reduction

Formalizes the stochastic differential model and conditional-Gaussian characteristic function
reduction of Subsection 4.4 (lines 504–559) of Valery Doobko and Elena Karachanskaya, *Indicator
Random Processes and its Application for Modeling Open Stochastic Systems* (`arXiv:2402.02493v1`).
(The coupled Volterra integral system, smooth regularity, and second-order ODE are formalized in
`Papers/arxiv_2402_02493/SubspaceSwitchingODE.lean`, and the delay-center specialization and
closed-form solutions in `Papers/arxiv_2402_02493/DelayCenterCharFun.lean`.)

In Subsection 4.4, the authors write $N(t)/\pi$ for a homogeneous Poisson counting process of rate
$\lambda$ so that $0.5(1 + \cos N(t)) = 0.5(1 + \cos(\pi M(t)))$ for the integer-valued Poisson
process $M(t) = N(t)/\pi$. Throughout this module, `M : ℝ≥0 → Ω → ℕ` denotes this integer-valued
counting process.

## Main declarations

- **Conditional-Gaussian Brownian Itô characteristic function**:
  `Papers.arxiv_2402_02493.constZeroFiltration`,
  `Papers.arxiv_2402_02493.measurable_uncurry_of_measurable_of_rightContinuous`,
  `Papers.arxiv_2402_02493.charFun_itoIntegral_eq_integral_exp_neg_half_itoQuadVar`.
- **Two-dimensional subspace-switching diffusion and conditional Gaussian reduction**:
  `Papers.arxiv_2402_02493.subspaceSwitchingX`,
  `Papers.arxiv_2402_02493.subspaceSwitchingY`,
  `Papers.arxiv_2402_02493.subspaceSwitchingX_add_subspaceSwitchingY_indist`,
  `Papers.arxiv_2402_02493.subspaceSwitchingCharFun`,
  `Papers.arxiv_2402_02493.subspaceSwitchingFactor`,
  `Papers.arxiv_2402_02493.subspaceSwitchingRealCharFun`,
  `Papers.arxiv_2402_02493.subspaceSwitchingFactor_pos`,
  `Papers.arxiv_2402_02493.subspaceSwitchingFactor_le_one`,
  `Papers.arxiv_2402_02493.exp_lower_le_subspaceSwitchingFactor`,
  `Papers.arxiv_2402_02493.subspaceSwitchingCharFun_eq_real`.

## Source correspondence

- `main.tex` (`arXiv:2402.02493v1`, Subsection 4.4, lines 504–559):
  - Eq. (20), lines 508–528: `Papers.arxiv_2402_02493.subspaceSwitchingX`,
    `subspaceSwitchingY`, `subspaceSwitchingCharFun`.
  - Eqs. (22)–(23), lines 541–559:
    `Papers.arxiv_2402_02493.subspaceSwitchingFactor`,
    `Papers.arxiv_2402_02493.subspaceSwitchingRealCharFun`,
    `Papers.arxiv_2402_02493.subspaceSwitchingCharFun_eq_real`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2402_02493

/-! ### Conditional-Gaussian characteristic function of Brownian Itô integrals -/

section ConditionalGaussianIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Constant filtration `t ↦ ℱ 0` carrying at every time only the initial `σ`-algebra `ℱ 0`.
Processes predictable with respect to `constZeroFiltration ℱ` depend only on `ℱ 0` and are
therefore independent of all increments of any `ℱ`-Brownian motion. -/
def constZeroFiltration (ℱ : Filtration ℝ≥0 mΩ) : Filtration ℝ≥0 mΩ where
  seq _ := ℱ 0
  mono' _ _ _ := le_rfl
  le' _ := ℱ.le 0

/-- Unfolding lemma for the time-`t` `σ`-algebra of `constZeroFiltration`. -/
theorem constZeroFiltration_def (ℱ : Filtration ℝ≥0 mΩ) :
    (constZeroFiltration ℱ : ℝ≥0 → MeasurableSpace Ω) = fun _ ↦ ℱ 0 :=
  rfl

@[simp, grind =]
theorem constZeroFiltration_apply (ℱ : Filtration ℝ≥0 mΩ) (t : ℝ≥0) :
    constZeroFiltration ℱ t = ℱ 0 :=
  rfl

private lemma prod_le_predictable_constZeroFiltration (ℱ : Filtration ℝ≥0 mΩ) :
    MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) (ℱ 0) ≤
      (constZeroFiltration ℱ).predictable := by
  refine sup_le ?_ ?_
  · exact (constZeroFiltration ℱ).measurable_fst_predictable.comap_le
  · rw [MeasurableSpace.comap_le_iff_le_map]
    intro A hA
    have heq : Prod.snd ⁻¹' A = ({(0 : ℝ≥0)} ×ˢ A) ∪ (Ioi (0 : ℝ≥0) ×ˢ A) := by
      ext ⟨t, ω⟩
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_Ioi]
      rcases eq_zero_or_pos t with rfl | ht
      · simp
      · simp [ht.ne', ht]
    change MeasurableSet[(constZeroFiltration ℱ).predictable] (Prod.snd ⁻¹' A)
    rw [heq]
    exact (measurableSet_predictable_singleton_bot_prod (𝓕 := constZeroFiltration ℱ) hA).union
      (measurableSet_predictable_Ioi_prod (𝓕 := constZeroFiltration ℱ) (i := 0) hA)

private lemma predictable_constZeroFiltration_le (ℱ : Filtration ℝ≥0 mΩ) :
    (constZeroFiltration ℱ).predictable ≤ ℱ.predictable := by
  refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) (fun s A hA ↦ ?_)
  · exact measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ) hA
  · exact measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (ℱ.mono (zero_le : 0 ≤ s) A hA)

/-- Any `m`-adapted count process `M : ℝ≥0 → Ω → ℕ` with right-continuous sample paths is jointly
measurable with respect to `(borel ℝ≥0).prod m`. -/
theorem measurable_uncurry_of_measurable_of_rightContinuous {m : MeasurableSpace Ω}
    {M : ℝ≥0 → Ω → ℕ} (hM : ∀ t, Measurable[m] (M t))
    (hrc : ∀ ω t, ContinuousWithinAt (fun s ↦ M s ω) (Ici t) t) :
    Measurable[MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) m]
      (Function.uncurry M) := by
  let mProd : MeasurableSpace (ℝ≥0 × Ω) :=
    MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) m
  let rSample (k : ℕ) (t : ℝ≥0) : ℝ≥0 := ((⌊t * (k + 1)⌋₊ + 1 : ℕ) : ℝ≥0) / (k + 1)
  have hm_approx (k : ℕ) : Measurable[mProd] (fun p : ℝ≥0 × Ω ↦ M (rSample k p.1) p.2) := by
    intro S _
    have hpre : (fun p : ℝ≥0 × Ω ↦ M (rSample k p.1) p.2) ⁻¹' S =
        ⋃ j : ℕ, {t : ℝ≥0 | ⌊t * (k + 1)⌋₊ = j} ×ˢ
          {ω : Ω | M (((j + 1 : ℕ) : ℝ≥0) / (k + 1)) ω ∈ S} := by
      ext ⟨t, ω⟩
      simp [rSample]
    rw [hpre]
    refine MeasurableSet.iUnion (m := mProd) fun j ↦ ?_
    have ht : MeasurableSet {t : ℝ≥0 | ⌊t * (k + 1)⌋₊ = j} :=
      ((measurable_id.mul measurable_const).nat_floor) (measurableSet_singleton j)
    have hω : MeasurableSet[m] {ω : Ω | M (((j + 1 : ℕ) : ℝ≥0) / (k + 1)) ω ∈ S} :=
      hM _ trivial
    exact ht.prod hω
  refine measurable_of_tendsto_metrizable' atTop hm_approx (tendsto_pi_nhds.mpr fun ⟨t, ω⟩ ↦ ?_)
  have hr_ge (k : ℕ) : t ≤ rSample k t := by
    have hk : (0 : ℝ≥0) < k + 1 := by positivity
    refine (le_div_iff₀ hk).mpr ?_
    exact_mod_cast (Nat.lt_floor_add_one (t * (k + 1))).le
  have hr_tend : Tendsto (fun k ↦ rSample k t) atTop (𝓝 t) := by
    apply NNReal.tendsto_coe.mp
    have h1 : Tendsto (fun k : ℕ ↦ (t : ℝ) + 1 / (k + 1)) atTop (𝓝 (t : ℝ)) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun k ↦ by exact_mod_cast hr_ge k) fun k ↦ ?_
    have hk : (0 : ℝ≥0) < k + 1 := by positivity
    have hle : rSample k t ≤ t + 1 / (k + 1) := by
      dsimp only [rSample]
      rw [div_le_iff₀ hk, add_mul, one_div_mul_cancel hk.ne']
      push_cast
      have hfl : (⌊t * ((k : ℝ≥0) + 1)⌋₊ : ℝ) ≤ (t * ((k : ℝ≥0) + 1) : ℝ) :=
        Nat.floor_le (NNReal.coe_nonneg _)
      exact_mod_cast (by push_cast at hfl; linarith :
        ((⌊t * ((k : ℝ≥0) + 1)⌋₊ : ℝ) + 1 : ℝ) ≤ ((t : ℝ) * (↑k + 1) + 1 : ℝ))
    exact_mod_cast hle
  exact (hrc ω t).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hr_tend, .of_forall hr_ge⟩)

private lemma charFun_simpleGains_eq_integral_exp_neg_half_itoQuadVar {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    {τ : ℕ → ℝ≥0} {n : ℕ} {a : ℕ → Ω → ℝ} (hτ : MonotoneOn τ (Set.Iic n))
    (ha₀ : ∀ j < n, StronglyMeasurable[ℱ 0] (a j)) (t : ℝ≥0) :
    ∫ ω, Complex.exp (Complex.I * (simpleGains τ n a W t ω : ℂ)) ∂P =
      ∫ ω, Complex.exp (-(1 / 2 : ℂ) * (itoQuadVar (simpleHolding τ n a) t ω : ℂ)) ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let s (j : ℕ) : ℝ≥0 := min (τ j) t
  let ΔW (j : ℕ) (ω : Ω) : ℝ := W (s (j + 1)) ω - W (s j) ω
  let Δt (j : ℕ) : ℝ≥0 := s (j + 1) - s j
  have hs_le {j : ℕ} (hj : j < n) : s j ≤ s (j + 1) :=
    min_le_min_right t (hτ (Set.mem_Iic.mpr hj.le) (Set.mem_Iic.mpr (by omega)) (Nat.le_succ j))
  let S (k : ℕ) (ω : Ω) : ℝ := ∑ j ∈ range k, a j ω * ΔW j ω
  let Q (k : ℕ) (ω : Ω) : ℝ≥0 :=
    ∑ j ∈ range n, if k ≤ j then (Real.toNNReal ((a j ω) ^ 2)) * Δt j else 0
  let Z (k : ℕ) (ω : Ω) : ℂ :=
    Complex.exp (Complex.I * (S k ω : ℂ) - (1 / 2 : ℂ) * ((Q k ω : ℝ) : ℂ))
  have hQ_split {k : ℕ} (hk : k < n) (ω : Ω) :
      (Q k ω : ℝ) = (a k ω) ^ 2 * (Δt k : ℝ) + (Q (k + 1) ω : ℝ) := by
    dsimp only [Q]
    push_cast
    have hcast (j : ℕ) : (((Real.toNNReal ((a j ω) ^ 2)) * Δt j : ℝ≥0) : ℝ) =
        (a j ω) ^ 2 * (Δt j : ℝ) := by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _)]
    simp_rw [apply_ite ((↑) : ℝ≥0 → ℝ), NNReal.coe_zero, hcast]
    rw [← Finset.add_sum_erase _ _ (mem_range.mpr hk),
      ← Finset.add_sum_erase (range n) (fun j ↦ if k + 1 ≤ j then (a j ω) ^ 2 * (Δt j : ℝ) else 0)
        (mem_range.mpr hk)]
    simp only [le_refl, ↓reduceIte, show ¬ k + 1 ≤ k by omega, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := ne_of_mem_erase hj
    have hiff : k ≤ j ↔ k + 1 ≤ j := ⟨fun h ↦ lt_of_le_of_ne h hjk.symm, fun h ↦ by omega⟩
    by_cases h : k ≤ j
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  have hstep : ∀ k ≤ n, ∫ ω, Z k ω ∂P = ∫ ω, Z 0 ω ∂P := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      rw [← ih hk_lt.le]
      let ξ : Ω → ℝ × ℝ≥0 × ℝ := fun ω ↦ (S k ω, Q (k + 1) ω, a k ω)
      have hS_meas : Measurable[ℱ (s k)] (S k) := by
        refine Finset.measurable_sum (range k) fun j hj ↦ ?_
        have hj_lt : j < k := mem_range.mp hj
        have hsj1 : s (j + 1) ≤ s k := min_le_min_right t
          (hτ (mem_Iic.mpr (by omega)) (mem_Iic.mpr hk_lt.le) (by omega))
        have hsj : s j ≤ s k := (hs_le (by omega)).trans hsj1
        exact ((ha₀ j (by omega)).measurable.mono (ℱ.mono zero_le) le_rfl).mul
          (((hW.adapted (s (j + 1))).mono (ℱ.mono hsj1) le_rfl).sub
            ((hW.adapted (s j)).mono (ℱ.mono hsj) le_rfl))
      have hQ_meas : Measurable[ℱ (s k)] (Q (k + 1)) := by
        refine Finset.measurable_sum (range n) fun j hj ↦ ?_
        by_cases hkj : k + 1 ≤ j
        · simp only [hkj, ↓reduceIte]
          have haj : Measurable[ℱ (s k)] (a j) :=
            (ha₀ j (mem_range.mp hj)).measurable.mono (ℱ.mono zero_le) le_rfl
          exact ((continuous_real_toNNReal.measurable.comp (haj.pow_const 2))).mul
            measurable_const
        · simp only [hkj, ↓reduceIte]
          exact measurable_const
      have hak_meas : Measurable[ℱ (s k)] (a k) :=
        (ha₀ k hk_lt).measurable.mono (ℱ.mono zero_le) le_rfl
      have hξ_meas : Measurable[ℱ (s k)] ξ := hS_meas.prodMk (hQ_meas.prodMk hak_meas)
      have hξ_amb : Measurable ξ := hξ_meas.mono (ℱ.le (s k)) le_rfl
      have hΔW_amb : Measurable (ΔW k) :=
        (hW.adapted (s (k + 1))).mono (ℱ.le _) le_rfl |>.sub
          ((hW.adapted (s k)).mono (ℱ.le _) le_rfl)
      have hind : IndepFun ξ (ΔW k) P :=
        ((IndepFun_iff_Indep _ _ _).mpr
          (indep_of_indep_of_le_right (hW.indep_sub (hs_le hk_lt)) hξ_meas.comap_le)).symm
      let Ψ : (ℝ × ℝ≥0 × ℝ) × ℝ → ℂ := fun z ↦
        Complex.exp (Complex.I * (z.1.1 : ℂ) - (1 / 2 : ℂ) * ((z.1.2.1 : ℝ) : ℂ)) *
          Complex.exp ((Complex.I * (z.1.2.2 : ℂ)) * (z.2 : ℂ))
      have hΨ_cont : Continuous Ψ := by fun_prop
      have hΨ_norm (z : (ℝ × ℝ≥0 × ℝ) × ℝ) : ‖Ψ z‖ ≤ 1 := by
        dsimp only [Ψ]
        rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
        have hre1 : (Complex.I * (z.1.1 : ℂ) - (1 / 2 : ℂ) * ((z.1.2.1 : ℝ) : ℂ)).re =
            -(1 / 2 : ℝ) * (z.1.2.1 : ℝ) := by simp
        have hre2 : ((Complex.I * (z.1.2.2 : ℂ)) * (z.2 : ℂ)).re = 0 := by
          rw [mul_assoc, Complex.I_mul_re]
          have him : ((z.1.2.2 : ℂ) * (z.2 : ℂ)).im = 0 := by
            rw [← Complex.ofReal_mul, Complex.ofReal_im]
          rw [him, neg_zero]
        rw [hre1, hre2, Real.exp_zero, mul_one]
        exact Real.exp_le_one_iff.mpr (by linarith [z.1.2.1.coe_nonneg])
      have hZ_succ (ω : Ω) : Z (k + 1) ω = Ψ (ξ ω, ΔW k ω) := by
        dsimp only [Z, Ψ, ξ, S]
        rw [Finset.sum_range_succ, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hΨ_int : Integrable Ψ ((P.map ξ).prod (P.map (ΔW k))) := by
        exact Integrable.of_bound hΨ_cont.aestronglyMeasurable 1 (.of_forall hΨ_norm)
      have hpair_eq : Measure.map (fun ω ↦ (ξ ω, ΔW k ω)) P = (P.map ξ).prod (P.map (ΔW k)) :=
        hind.map_prod_eq_prod_map_map hξ_amb.aemeasurable hΔW_amb.aemeasurable
      simp_rw [hZ_succ]
      rw [← integral_map (hξ_amb.prodMk hΔW_amb).aemeasurable
          (hpair_eq ▸ hΨ_int.aestronglyMeasurable),
        hpair_eq, integral_prod _ hΨ_int]
      let Φ : ℝ × ℝ≥0 × ℝ → ℂ := fun p ↦
        Complex.exp (Complex.I * (p.1 : ℂ) - (1 / 2 : ℂ) * ((p.2.1 : ℝ) : ℂ)) *
          Complex.exp (-(1 / 2 : ℂ) * ((p.2.2 ^ 2 * (Δt k : ℝ) : ℝ) : ℂ))
      have hinner (p : ℝ × ℝ≥0 × ℝ) : ∫ x : ℝ, Ψ (p, x) ∂(P.map (ΔW k)) = Φ p := by
        have hlaw := (hW.toIsPreBrownianReal.hasLaw_sub_of_le (hs_le hk_lt)).map_eq
        change ∫ x : ℝ, Ψ (p, x) ∂(P.map (W (s (k + 1)) - W (s k))) = Φ p
        rw [hlaw]
        dsimp only [Ψ, Φ]
        rw [integral_const_mul]
        congr 1
        have hmgf := complexMGF_id_gaussianReal (μ := 0) (v := Δt k) (Complex.I * (p.2.2 : ℂ))
        rw [complexMGF] at hmgf
        simp only [id_eq, mul_zero, Complex.ofReal_zero, zero_add] at hmgf
        rw [hmgf]
        congr 1
        rw [mul_pow, Complex.I_sq]
        push_cast
        ring
      simp_rw [hinner]
      have hΦ_cont : Continuous Φ := by fun_prop
      rw [integral_map hξ_amb.aemeasurable hΦ_cont.aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [Φ, ξ, Z]
      rw [← Complex.exp_add, hQ_split hk_lt ω]
      congr 1
      push_cast
      ring
  have hZn (ω : Ω) : Z n ω = Complex.exp (Complex.I * (simpleGains τ n a W t ω : ℂ)) := by
    have hQn : Q n ω = 0 := Finset.sum_eq_zero fun j hj ↦
      ite_eq_right_iff.mpr fun hnj ↦ absurd (mem_range.mp hj) (not_lt_of_ge hnj)
    simp [Z, hQn, S, simpleGains_def, ΔW, s]
  have hZ0 (ω : Ω) :
      Z 0 ω = Complex.exp (-(1 / 2 : ℂ) * (itoQuadVar (simpleHolding τ n a) t ω : ℂ)) := by
    have hQ0 : (Q 0 ω : ℝ) = itoQuadVar (simpleHolding τ n a) t ω := by
      rw [itoQuadVar_apply, nnvolume_def, setIntegral_sq_simpleHolding hτ a t ω]
      dsimp only [Q]
      push_cast
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Nat.zero_le, ↓reduceIte, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
        Δt, s, NNReal.coe_sub (hs_le (mem_range.mp hj))]
      push_cast
      rfl
    simp [Z, S, hQ0]
  simpa only [hZn, hZ0] using hstep n le_rfl

/-- **Conditional-Gaussian characteristic function of a Brownian Itô integral**: if `H` is
square-integrable and predictable with respect to `constZeroFiltration ℱ` (so `H` depends only on
`ℱ 0` and is independent of all Brownian increments), then
`E[exp(i ∫₀ᵗ H_s dW_s)] = E[exp(-(1/2) ∫_{(0,t]} H_s² ds)]`. -/
theorem charFun_itoIntegral_eq_integral_exp_neg_half_itoQuadVar {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH₀ : BrownianIntegrable (constZeroFiltration ℱ) P H) (t : ℝ≥0) :
    ∫ ω, Complex.exp (Complex.I * (hW.itoIntegral H t ω : ℂ)) ∂P =
      ((∫ ω, Real.exp (-(1 / 2 : ℝ) * itoQuadVar H t ω) ∂P : ℝ) : ℂ) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH : BrownianIntegrable ℱ P H :=
    ⟨hH₀.isStronglyPredictable.mono (predictable_constZeroFiltration_le ℱ), hH₀.memLp⟩
  obtain ⟨n, τ, a, C, -, hτ_strict, ha₀, hb, herr⟩ := hH₀.exists_seq_simpleHolding_tendsto_eLpNorm
  have hτ (m : ℕ) : MonotoneOn (τ m) (Set.Iic (n m)) := (hτ_strict m).monotoneOn
  have ha (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ m j)] (a m j) :=
    (ha₀ m j hj).mono (ℱ.mono zero_le)
  have ha₂ (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
    MemLp.of_bound ((ha₀ m j hj).mono (ℱ.le 0)).aestronglyMeasurable (C m)
      (.of_forall fun ω ↦ hb m j hj ω)
  have hG_lp : Tendsto (fun m ↦ eLpNorm (simpleGains (τ m) (n m) (a m) W t - hW.itoIntegral H t)
      2 P) atTop (𝓝 0) :=
    (hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t n τ a hτ ha ha₂ (herr t)
  have hG_inm : TendstoInMeasure P (fun m ω ↦ simpleGains (τ m) (n m) (a m) W t ω) atTop
      (hW.itoIntegral H t) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hG_lp
  obtain ⟨φ₁, hφ₁_mono, hφ₁_ae⟩ := hG_inm.exists_seq_tendsto_ae
  have hQ_inm : TendstoInMeasure P
      (fun k ω ↦ itoQuadVar (simpleHolding (τ (φ₁ k)) (n (φ₁ k)) (a (φ₁ k))) t ω) atTop
      (itoQuadVar H t) :=
    tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
      (fun k ↦ (brownianIntegrable_simpleHolding (ha (φ₁ k)) (ha₂ (φ₁ k))).memLp_timeMeasure t)
      (hH.memLp_timeMeasure t) ((herr t).comp hφ₁_mono.tendsto_atTop)
  obtain ⟨φ₂, hφ₂_mono, hφ₂_ae⟩ := hQ_inm.exists_seq_tendsto_ae
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hG_sub : ∀ᵐ ω ∂P,
      Tendsto (fun r ↦ simpleGains (τ (ψ r)) (n (ψ r)) (a (ψ r)) W t ω) atTop
        (𝓝 (hW.itoIntegral H t ω)) :=
    hφ₁_ae.mono fun ω hω ↦ hω.comp hφ₂_mono.tendsto_atTop
  have hcl_lhs : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ))) := by fun_prop
  have hlim_lhs : Tendsto
      (fun r ↦ ∫ ω, Complex.exp (Complex.I *
        (simpleGains (τ (ψ r)) (n (ψ r)) (a (ψ r)) W t ω : ℂ)) ∂P)
      atTop (𝓝 (∫ ω, Complex.exp (Complex.I * (hW.itoIntegral H t ω : ℂ)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun r ↦ hcl_lhs.comp_aestronglyMeasurable
        (hW.memLp_simpleGains (hτ (ψ r)) (ha (ψ r)) (ha₂ (ψ r)) t).aestronglyMeasurable)
      (integrable_const 1) (fun r ↦ .of_forall fun ω ↦ ?_)
      (hG_sub.mono fun ω hω ↦ (hcl_lhs.tendsto _).comp hω)
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hcl_rhs : Continuous (fun x : ℝ ↦ Complex.exp (-(1 / 2 : ℂ) * (x : ℂ))) := by fun_prop
  have hQ_meas (m : ℕ) : AEStronglyMeasurable
      (itoQuadVar (simpleHolding (τ m) (n m) (a m)) t) P :=
    (((isStronglyPredictable_itoQuadVar
      (brownianIntegrable_simpleHolding (P := P) (ha m) (ha₂ m)).isStronglyPredictable
        ).stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable
  have hlim_rhs : Tendsto
      (fun r ↦ ∫ ω, Complex.exp (-(1 / 2 : ℂ) *
        (itoQuadVar (simpleHolding (τ (ψ r)) (n (ψ r)) (a (ψ r))) t ω : ℂ)) ∂P)
      atTop (𝓝 (∫ ω, Complex.exp (-(1 / 2 : ℂ) * (itoQuadVar H t ω : ℂ)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun r ↦ hcl_rhs.comp_aestronglyMeasurable (hQ_meas (ψ r)))
      (integrable_const 1) (fun r ↦ .of_forall fun ω ↦ ?_)
      (hφ₂_ae.mono fun ω hω ↦ (hcl_rhs.tendsto _).comp hω)
    rw [Complex.norm_exp]
    have hre : (-(1 / 2 : ℂ) *
        (itoQuadVar (simpleHolding (τ (ψ r)) (n (ψ r)) (a (ψ r))) t ω : ℂ)).re =
        -(1 / 2 : ℝ) * itoQuadVar (simpleHolding (τ (ψ r)) (n (ψ r)) (a (ψ r))) t ω := by simp
    rw [hre]
    exact Real.exp_le_one_iff.mpr
      (by linarith [itoQuadVar_nonneg (simpleHolding (τ (ψ r)) (n (ψ r)) (a (ψ r))) t ω])
  have hstep_eq (r : ℕ) :
      ∫ ω, Complex.exp (Complex.I *
        (simpleGains (τ (ψ r)) (n (ψ r)) (a (ψ r)) W t ω : ℂ)) ∂P =
      ∫ ω, Complex.exp (-(1 / 2 : ℂ) *
        (itoQuadVar (simpleHolding (τ (ψ r)) (n (ψ r)) (a (ψ r))) t ω : ℂ)) ∂P :=
    charFun_simpleGains_eq_integral_exp_neg_half_itoQuadVar hW (hτ (ψ r)) (ha₀ (ψ r)) t
  have heq_lim : ∫ ω, Complex.exp (Complex.I * (hW.itoIntegral H t ω : ℂ)) ∂P =
      ∫ ω, Complex.exp (-(1 / 2 : ℂ) * (itoQuadVar H t ω : ℂ)) ∂P :=
    tendsto_nhds_unique hlim_lhs (by simpa only [hstep_eq] using hlim_rhs)
  rw [heq_lim, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

end ConditionalGaussianIto

/-! ### Two-dimensional subspace-switching diffusion and characteristic function reduction -/

section SubspaceSwitchingDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- First coordinate `x(t) = ∫₀ᵗ evenParityIndicator(M(τ)) b dW(τ)` of the two-dimensional
subspace-switching Brownian diffusion driven by `W` and parity switches of `M`. -/
def subspaceSwitchingX (hW : IsFilteredPreBrownianReal ℱ W P) (M : ℝ≥0 → Ω → ℕ) (b : ℝ) :
    ℝ≥0 → Ω → ℝ :=
  hW.itoIntegral (fun τ ω ↦ evenParityIndicator (M τ ω) * b)

/-- Unfolding lemma for `subspaceSwitchingX`. -/
theorem subspaceSwitchingX_def (hW : IsFilteredPreBrownianReal ℱ W P) (M : ℝ≥0 → Ω → ℕ) (b : ℝ) :
    subspaceSwitchingX hW M b = hW.itoIntegral (fun τ ω ↦ evenParityIndicator (M τ ω) * b) :=
  rfl

@[simp, grind =]
theorem subspaceSwitchingX_apply (hW : IsFilteredPreBrownianReal ℱ W P) (M : ℝ≥0 → Ω → ℕ) (b : ℝ)
    (t : ℝ≥0) (ω : Ω) :
    subspaceSwitchingX hW M b t ω =
      hW.itoIntegral (fun τ ω' ↦ evenParityIndicator (M τ ω') * b) t ω :=
  rfl

/-- Second coordinate `y(t) = ∫₀ᵗ oddParityIndicator(M(τ)) b dW(τ)` of the two-dimensional
subspace-switching Brownian diffusion driven by `W` and parity switches of `M`. -/
def subspaceSwitchingY (hW : IsFilteredPreBrownianReal ℱ W P) (M : ℝ≥0 → Ω → ℕ) (b : ℝ) :
    ℝ≥0 → Ω → ℝ :=
  hW.itoIntegral (fun τ ω ↦ oddParityIndicator (M τ ω) * b)

/-- Unfolding lemma for `subspaceSwitchingY`. -/
theorem subspaceSwitchingY_def (hW : IsFilteredPreBrownianReal ℱ W P) (M : ℝ≥0 → Ω → ℕ) (b : ℝ) :
    subspaceSwitchingY hW M b = hW.itoIntegral (fun τ ω ↦ oddParityIndicator (M τ ω) * b) :=
  rfl

@[simp, grind =]
theorem subspaceSwitchingY_apply (hW : IsFilteredPreBrownianReal ℱ W P) (M : ℝ≥0 → Ω → ℕ) (b : ℝ)
    (t : ℝ≥0) (ω : Ω) :
    subspaceSwitchingY hW M b t ω =
      hW.itoIntegral (fun τ ω' ↦ oddParityIndicator (M τ ω') * b) t ω :=
  rfl

/-- Joint characteristic function `J(t) = E[exp(i (α x(t) + β y(t)))]` of the two-dimensional
subspace-switching Brownian diffusion `(x(t), y(t))`. -/
def subspaceSwitchingCharFun (hW : IsFilteredPreBrownianReal ℱ W P) (M : ℝ≥0 → Ω → ℕ)
    (b α β : ℝ) (t : ℝ≥0) : ℂ :=
  ∫ ω, Complex.exp (Complex.I *
    ((α * subspaceSwitchingX hW M b t ω + β * subspaceSwitchingY hW M b t ω : ℝ) : ℂ)) ∂P

/-- Unfolding lemma for `subspaceSwitchingCharFun`. -/
theorem subspaceSwitchingCharFun_def (hW : IsFilteredPreBrownianReal ℱ W P) (M : ℝ≥0 → Ω → ℕ)
    (b α β : ℝ) :
    subspaceSwitchingCharFun hW M b α β = fun t ↦ ∫ ω, Complex.exp (Complex.I *
      ((α * subspaceSwitchingX hW M b t ω + β * subspaceSwitchingY hW M b t ω : ℝ) : ℂ)) ∂P :=
  rfl

@[simp, grind =]
theorem subspaceSwitchingCharFun_apply (hW : IsFilteredPreBrownianReal ℱ W P) (M : ℝ≥0 → Ω → ℕ)
    (b α β : ℝ) (t : ℝ≥0) :
    subspaceSwitchingCharFun hW M b α β t = ∫ ω, Complex.exp (Complex.I *
      ((α * subspaceSwitchingX hW M b t ω + β * subspaceSwitchingY hW M b t ω : ℝ) : ℂ)) ∂P :=
  rfl

end SubspaceSwitchingDefs

section SubspaceSwitchingRealDefs

/-- Pathwise conditional-Gaussian exponential factor
`f(t, ω) = exp(-α² ∫₀ᵗ (1/4)(1 + cos(π M(τ))) b² dτ - β² ∫₀ᵗ (1/4)(1 - cos(π M(τ))) b² dτ)`
obtained after integrating out the independent Brownian motion. -/
def subspaceSwitchingFactor {Ω : Type*} (M : ℝ≥0 → Ω → ℕ) (b α β : ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(α ^ 2 * ∫ τ in (0 : ℝ)..t,
      (1 / 4 : ℝ) * (1 + Real.cos (Real.pi * (M τ.toNNReal ω : ℝ))) * b ^ 2) -
    (β ^ 2 * ∫ τ in (0 : ℝ)..t,
      (1 / 4 : ℝ) * (1 - Real.cos (Real.pi * (M τ.toNNReal ω : ℝ))) * b ^ 2))

/-- Unfolding lemma for `subspaceSwitchingFactor`. -/
theorem subspaceSwitchingFactor_def {Ω : Type*} (M : ℝ≥0 → Ω → ℕ) (b α β : ℝ) :
    subspaceSwitchingFactor M b α β = fun t ω ↦
      Real.exp (-(α ^ 2 * ∫ τ in (0 : ℝ)..t,
          (1 / 4 : ℝ) * (1 + Real.cos (Real.pi * (M τ.toNNReal ω : ℝ))) * b ^ 2) -
        (β ^ 2 * ∫ τ in (0 : ℝ)..t,
          (1 / 4 : ℝ) * (1 - Real.cos (Real.pi * (M τ.toNNReal ω : ℝ))) * b ^ 2)) :=
  rfl

@[simp, grind =]
theorem subspaceSwitchingFactor_apply {Ω : Type*} (M : ℝ≥0 → Ω → ℕ) (b α β : ℝ)
    (t : ℝ) (ω : Ω) :
    subspaceSwitchingFactor M b α β t ω =
      Real.exp (-(α ^ 2 * ∫ τ in (0 : ℝ)..t,
          (1 / 4 : ℝ) * (1 + Real.cos (Real.pi * (M τ.toNNReal ω : ℝ))) * b ^ 2) -
        (β ^ 2 * ∫ τ in (0 : ℝ)..t,
          (1 / 4 : ℝ) * (1 - Real.cos (Real.pi * (M τ.toNNReal ω : ℝ))) * b ^ 2)) :=
  rfl

/-- Real expectation `E[f(t)] = ∫ ω, subspaceSwitchingFactor M b α β t ω ∂P` representing the
characteristic function of the two-dimensional subspace-switching diffusion. -/
def subspaceSwitchingRealCharFun {Ω : Type*} [MeasurableSpace Ω] (M : ℝ≥0 → Ω → ℕ)
    (P : Measure Ω) (b α β : ℝ) (t : ℝ) : ℝ :=
  ∫ ω, subspaceSwitchingFactor M b α β t ω ∂P

/-- Unfolding lemma for `subspaceSwitchingRealCharFun`. -/
theorem subspaceSwitchingRealCharFun_def {Ω : Type*} [MeasurableSpace Ω] (M : ℝ≥0 → Ω → ℕ)
    (P : Measure Ω) (b α β : ℝ) :
    subspaceSwitchingRealCharFun M P b α β = fun t ↦ ∫ ω, subspaceSwitchingFactor M b α β t ω ∂P :=
  rfl

@[simp, grind =]
theorem subspaceSwitchingRealCharFun_apply {Ω : Type*} [MeasurableSpace Ω] (M : ℝ≥0 → Ω → ℕ)
    (P : Measure Ω) (b α β : ℝ) (t : ℝ) :
    subspaceSwitchingRealCharFun M P b α β t = ∫ ω, subspaceSwitchingFactor M b α β t ω ∂P :=
  rfl

/-- `subspaceSwitchingFactor` is strictly positive at every time and sample point. -/
theorem subspaceSwitchingFactor_pos {Ω : Type*} (M : ℝ≥0 → Ω → ℕ) (b α β : ℝ) (t : ℝ) (ω : Ω) :
    0 < subspaceSwitchingFactor M b α β t ω :=
  Real.exp_pos _

/-- For `0 ≤ t`, `subspaceSwitchingFactor M b α β t ω ≤ 1` at every sample point `ω`. -/
theorem subspaceSwitchingFactor_le_one {Ω : Type*} (M : ℝ≥0 → Ω → ℕ) (b α β : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    subspaceSwitchingFactor M b α β t ω ≤ 1 := by
  rw [subspaceSwitchingFactor_apply, Real.exp_le_one_iff]
  have h1 : 0 ≤ ∫ τ in (0 : ℝ)..t,
      (1 / 4 : ℝ) * (1 + Real.cos (Real.pi * (M τ.toNNReal ω : ℝ))) * b ^ 2 := by
    refine intervalIntegral.integral_nonneg ht fun τ _ ↦ ?_
    have hc : -1 ≤ Real.cos (Real.pi * (M τ.toNNReal ω : ℝ)) := Real.neg_one_le_cos _
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg b)
  have h2 : 0 ≤ ∫ τ in (0 : ℝ)..t,
      (1 / 4 : ℝ) * (1 - Real.cos (Real.pi * (M τ.toNNReal ω : ℝ))) * b ^ 2 := by
    refine intervalIntegral.integral_nonneg ht fun τ _ ↦ ?_
    have hc : Real.cos (Real.pi * (M τ.toNNReal ω : ℝ)) ≤ 1 := Real.cos_le_one _
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg b)
  nlinarith [sq_nonneg α, sq_nonneg β]

/-- Uniform exponential lower bound
`exp(-(1/2)(α² + β²) b² t) ≤ subspaceSwitchingFactor M b α β t ω` for all `t ≥ 0`. -/
theorem exp_lower_le_subspaceSwitchingFactor {Ω : Type*} (M : ℝ≥0 → Ω → ℕ) (b α β : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    Real.exp (-(1 / 2 : ℝ) * (α ^ 2 + β ^ 2) * b ^ 2 * t) ≤
      subspaceSwitchingFactor M b α β t ω := by
  rw [subspaceSwitchingFactor_apply, Real.exp_le_exp]
  have hbound (φ : ℝ → ℝ) (hφ : ∀ τ, φ τ ≤ (1 / 2 : ℝ) * b ^ 2) :
      ∫ τ in (0 : ℝ)..t, φ τ ≤ (1 / 2 : ℝ) * b ^ 2 * t := by
    by_cases hint : IntervalIntegrable φ volume 0 t
    · calc ∫ τ in (0 : ℝ)..t, φ τ
          ≤ ∫ _ in (0 : ℝ)..t, (1 / 2 : ℝ) * b ^ 2 :=
            intervalIntegral.integral_mono_on ht hint intervalIntegrable_const fun τ _ ↦ hφ τ
        _ = (1 / 2 : ℝ) * b ^ 2 * t := by rw [intervalIntegral.integral_const]; ring
    · rw [intervalIntegral.integral_undef hint]
      positivity
  have h1 : ∫ τ in (0 : ℝ)..t,
      (1 / 4 : ℝ) * (1 + Real.cos (Real.pi * (M τ.toNNReal ω : ℝ))) * b ^ 2 ≤
      (1 / 2 : ℝ) * b ^ 2 * t :=
    hbound _ fun τ ↦ by nlinarith [Real.cos_le_one (Real.pi * (M τ.toNNReal ω : ℝ)), sq_nonneg b]
  have h2 : ∫ τ in (0 : ℝ)..t,
      (1 / 4 : ℝ) * (1 - Real.cos (Real.pi * (M τ.toNNReal ω : ℝ))) * b ^ 2 ≤
      (1 / 2 : ℝ) * b ^ 2 * t :=
    hbound _ fun τ ↦ by
      nlinarith [Real.neg_one_le_cos (Real.pi * (M τ.toNNReal ω : ℝ)), sq_nonneg b]
  nlinarith [sq_nonneg α, sq_nonneg β]

end SubspaceSwitchingRealDefs

section SubspaceSwitchingReduction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

private lemma intervalIntegral_toNNReal_eq_setIntegral_nnvolume (g : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ τ in (0 : ℝ)..(t : ℝ), g τ.toNNReal = ∫ s in Ioc 0 t, g s ∂nnvolume := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hmap : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc, he.map_comap, NNReal.range_coe,
      Measure.restrict_restrict (by simp : MeasurableSet (Set.Ici (0 : ℝ)))]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
    exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨h2.1.le, h2⟩⟩
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hmap, he.integral_map]
  simp_rw [Real.toNNReal_coe]

private lemma brownianIntegrable_constZeroFiltration_comp_nat [IsFiniteMeasure P]
    {M : ℝ≥0 → Ω → ℕ}
    (hM : Measurable[MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) (ℱ 0)]
      (Function.uncurry M))
    (g : ℕ → ℝ) {C : ℝ} (hg : ∀ n, |g n| ≤ C) :
    BrownianIntegrable (constZeroFiltration ℱ) P (fun τ ω ↦ g (M τ ω)) := by
  have hpred : IsStronglyPredictable (constZeroFiltration ℱ) (fun τ ω ↦ g (M τ ω)) :=
    ((measurable_of_countable g).comp
      (hM.mono (prod_le_predictable_constZeroFiltration ℱ) le_rfl)).stronglyMeasurable
  refine ⟨hpred, fun T ↦ ?_⟩
  exact MemLp.of_bound
    (hpred.mono (constZeroFiltration ℱ).predictable_le_prod).aestronglyMeasurable C
    (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hg (M p.1 p.2))

/-- Because `evenParityIndicator + oddParityIndicator = 1`, the sum of the two subspace-switching
coordinates `x(t) + y(t)` is indistinguishable from scaled Brownian motion `b * W(t)`. -/
theorem subspaceSwitchingX_add_subspaceSwitchingY_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {M : ℝ≥0 → Ω → ℕ} (hM : IsStronglyPredictable ℱ M)
    (b : ℝ) :
    (subspaceSwitchingX hW M b + subspaceSwitchingY hW M b) ≡ᵐ[P] fun t ω ↦ b * W t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let HX : ℝ≥0 → Ω → ℝ := fun τ ω ↦ evenParityIndicator (M τ ω) * b
  let HY : ℝ≥0 → Ω → ℝ := fun τ ω ↦ oddParityIndicator (M τ ω) * b
  have hHX_pred : IsStronglyPredictable ℱ HX :=
    ((measurable_of_countable fun n ↦ evenParityIndicator n * b).comp
      hM.measurable).stronglyMeasurable
  have hHY_pred : IsStronglyPredictable ℱ HY :=
    ((measurable_of_countable fun n ↦ oddParityIndicator n * b).comp
      hM.measurable).stronglyMeasurable
  have hHX : BrownianIntegrable ℱ P HX := ⟨hHX_pred, fun _ ↦
    MemLp.of_bound (hHX_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable |b|
      (.of_forall fun p ↦ by
        simp only [HX, Real.norm_eq_abs, abs_mul, Function.uncurry]
        exact mul_le_of_le_one_left (abs_nonneg b)
          ((isConditionallyPeriodicIndicator_evenParityIndicator.isIndicatorProcess_comp M
            ).norm_le_one p.1 p.2))⟩
  have hHY : BrownianIntegrable ℱ P HY := ⟨hHY_pred, fun _ ↦
    MemLp.of_bound (hHY_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable |b|
      (.of_forall fun p ↦ by
        simp only [HY, Real.norm_eq_abs, abs_mul, Function.uncurry]
        exact mul_le_of_le_one_left (abs_nonneg b)
          ((isConditionallyPeriodicIndicator_oddParityIndicator.isIndicatorProcess_comp M
            ).norm_le_one p.1 p.2))⟩
  have hsum_eq : HX + HY = fun _ _ ↦ b * 1 := by
    ext τ ω
    simp only [Pi.add_apply, HX, HY, oddParityIndicator_eq_one_sub_evenParityIndicator]
    ring
  have h1 : (subspaceSwitchingX hW M b + subspaceSwitchingY hW M b) ≡ᵐ[P]
      hW.itoIntegral (HX + HY) := (hW.itoIntegral_add_indist hc hHX hHY).symm
  have h2 : hW.itoIntegral (HX + HY) ≡ᵐ[P] fun t ω ↦ b * hW.itoIntegral 1 t ω := by
    rw [hsum_eq]
    exact hW.itoIntegral_const_mul_indist hc
      ((brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩) b
  refine (h1.trans h2).trans ?_
  filter_upwards [hW.itoIntegral_one_indist hc] with ω hω t
  simp [hω t]

/-- **Conditional-Gaussian reduction of the subspace-switching characteristic function**: when the
count process `M` is jointly measurable with respect to `(borel ℝ≥0).prod (ℱ 0)` (hence independent
of the Brownian increments of `W`), the complex characteristic function `subspaceSwitchingCharFun`
coincides with the real expectation `subspaceSwitchingRealCharFun`. -/
theorem subspaceSwitchingCharFun_eq_real (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {M : ℝ≥0 → Ω → ℕ}
    (hM : Measurable[MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) (ℱ 0)]
      (Function.uncurry M))
    (b α β : ℝ) (t : ℝ≥0) :
    subspaceSwitchingCharFun hW M b α β t =
      (subspaceSwitchingRealCharFun M P b α β (t : ℝ) : ℂ) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let HX : ℝ≥0 → Ω → ℝ := fun τ ω ↦ evenParityIndicator (M τ ω) * b
  let HY : ℝ≥0 → Ω → ℝ := fun τ ω ↦ oddParityIndicator (M τ ω) * b
  let H : ℝ≥0 → Ω → ℝ := fun τ ω ↦ α * HX τ ω + β * HY τ ω
  have hHX₀ : BrownianIntegrable (constZeroFiltration ℱ) P HX :=
    brownianIntegrable_constZeroFiltration_comp_nat hM (fun n ↦ evenParityIndicator n * b)
      fun n ↦ by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg b)
          ((isConditionallyPeriodicIndicator_evenParityIndicator.isIndicatorProcess_comp
            fun (_ : Unit) (k : ℕ) ↦ k).norm_le_one () n)
  have hHY₀ : BrownianIntegrable (constZeroFiltration ℱ) P HY :=
    brownianIntegrable_constZeroFiltration_comp_nat hM (fun n ↦ oddParityIndicator n * b)
      fun n ↦ by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg b)
          ((isConditionallyPeriodicIndicator_oddParityIndicator.isIndicatorProcess_comp
            fun (_ : Unit) (k : ℕ) ↦ k).norm_le_one () n)
  have hH₀ : BrownianIntegrable (constZeroFiltration ℱ) P H :=
    (hHX₀.const_mul α).add (hHY₀.const_mul β)
  have hHX : BrownianIntegrable ℱ P HX :=
    ⟨hHX₀.isStronglyPredictable.mono (predictable_constZeroFiltration_le ℱ), hHX₀.memLp⟩
  have hHY : BrownianIntegrable ℱ P HY :=
    ⟨hHY₀.isStronglyPredictable.mono (predictable_constZeroFiltration_le ℱ), hHY₀.memLp⟩
  have hlin_ae : (fun ω ↦ α * subspaceSwitchingX hW M b t ω + β * subspaceSwitchingY hW M b t ω) =ᵐ[
      P] hW.itoIntegral H t := by
    filter_upwards [(hW.itoIntegral_const_mul_indist hc hHX α).ae_eq_eval t,
      (hW.itoIntegral_const_mul_indist hc hHY β).ae_eq_eval t,
      (hW.itoIntegral_add_indist hc (hHX.const_mul α) (hHY.const_mul β)).ae_eq_eval t]
      with ω hα hβ hadd
    dsimp only [Pi.add_apply] at hadd
    rw [subspaceSwitchingX_apply, subspaceSwitchingY_apply, ← hα, ← hβ, ← hadd]
    rfl
  rw [subspaceSwitchingCharFun_apply,
    integral_congr_ae (hlin_ae.mono fun ω hω ↦ congrArg (fun x : ℝ ↦
      Complex.exp (Complex.I * (x : ℂ))) hω),
    charFun_itoIntegral_eq_integral_exp_neg_half_itoQuadVar hW hc hH₀ t,
    subspaceSwitchingRealCharFun_apply]
  congr 1
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  have hm_slice : Measurable (fun s : ℝ≥0 ↦ M s ω) := by
    have hprod : @Measurable ℝ≥0 (ℝ≥0 × Ω) inferInstance
        (MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) (ℱ 0))
        (fun s : ℝ≥0 ↦ (s, ω)) := by
      let _ : MeasurableSpace Ω := ℱ 0
      exact measurable_id.prodMk measurable_const
    exact hM.comp hprod
  have hfin_nn : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  let q₁ : ℝ≥0 → ℝ := fun s ↦ (1 / 4 : ℝ) * (1 + Real.cos (Real.pi * (M s ω : ℝ))) * b ^ 2
  let q₂ : ℝ≥0 → ℝ := fun s ↦ (1 / 4 : ℝ) * (1 - Real.cos (Real.pi * (M s ω : ℝ))) * b ^ 2
  have hq₁_int : IntegrableOn q₁ (Ioc 0 t) nnvolume := by
    refine Integrable.of_bound
      (((measurable_of_countable fun n : ℕ ↦
        (1 / 4 : ℝ) * (1 + Real.cos (Real.pi * (n : ℝ))) * b ^ 2).comp
          hm_slice).aestronglyMeasurable) ((1 / 2 : ℝ) * b ^ 2) (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      have hc := Real.neg_one_le_cos (Real.pi * (M s ω : ℝ))
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg b))]
    change (1 / 4 : ℝ) * (1 + Real.cos (Real.pi * (M s ω : ℝ))) * b ^ 2 ≤ (1 / 2 : ℝ) * b ^ 2
    nlinarith [Real.cos_le_one (Real.pi * (M s ω : ℝ)), sq_nonneg b]
  have hq₂_int : IntegrableOn q₂ (Ioc 0 t) nnvolume := by
    refine Integrable.of_bound
      (((measurable_of_countable fun n : ℕ ↦
        (1 / 4 : ℝ) * (1 - Real.cos (Real.pi * (n : ℝ))) * b ^ 2).comp
          hm_slice).aestronglyMeasurable) ((1 / 2 : ℝ) * b ^ 2) (.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      have hc := Real.cos_le_one (Real.pi * (M s ω : ℝ))
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg b))]
    change (1 / 4 : ℝ) * (1 - Real.cos (Real.pi * (M s ω : ℝ))) * b ^ 2 ≤ (1 / 2 : ℝ) * b ^ 2
    nlinarith [Real.neg_one_le_cos (Real.pi * (M s ω : ℝ)), sq_nonneg b]
  have hsq (s : ℝ≥0) :
      -(1 / 2 : ℝ) * (H s ω) ^ 2 = -(α ^ 2 * q₁ s) - β ^ 2 * q₂ s := by
    dsimp only [H, HX, HY, q₁, q₂]
    have hmul : evenParityIndicator (M s ω) * oddParityIndicator (M s ω) = 0 := by
      rw [oddParityIndicator_eq_one_sub_evenParityIndicator]
      exact (isConditionallyPeriodicIndicator_evenParityIndicator.isIndicatorProcess_comp M
        ).mul_one_sub_self s ω
    have hsq1 : (evenParityIndicator (M s ω)) ^ 2 = evenParityIndicator (M s ω) :=
      (isConditionallyPeriodicIndicator_evenParityIndicator.isIndicatorProcess_comp M
        ).sq_eq_self s ω
    have hsq2 : (oddParityIndicator (M s ω)) ^ 2 = oddParityIndicator (M s ω) :=
      (isConditionallyPeriodicIndicator_oddParityIndicator.isIndicatorProcess_comp M
        ).sq_eq_self s ω
    calc -(1 / 2 : ℝ) * (α * (evenParityIndicator (M s ω) * b) +
          β * (oddParityIndicator (M s ω) * b)) ^ 2
        = -(1 / 2 : ℝ) * (α ^ 2 * (evenParityIndicator (M s ω)) ^ 2 * b ^ 2 +
            2 * α * β * (evenParityIndicator (M s ω) * oddParityIndicator (M s ω)) * b ^ 2 +
            β ^ 2 * (oddParityIndicator (M s ω)) ^ 2 * b ^ 2) := by ring
      _ = -(1 / 2 : ℝ) * (α ^ 2 * evenParityIndicator (M s ω) * b ^ 2 +
            β ^ 2 * oddParityIndicator (M s ω) * b ^ 2) := by rw [hmul, hsq1, hsq2]; ring
      _ = -(α ^ 2 * ((1 / 4 : ℝ) * (1 + Real.cos (Real.pi * (M s ω : ℝ))) * b ^ 2)) -
            β ^ 2 * ((1 / 4 : ℝ) * (1 - Real.cos (Real.pi * (M s ω : ℝ))) * b ^ 2) := by
          rw [evenParityIndicator_def, oddParityIndicator_def]; ring
  change Real.exp (-(1 / 2 : ℝ) * itoQuadVar H t ω) = subspaceSwitchingFactor M b α β (t : ℝ) ω
  rw [itoQuadVar_apply, ← integral_const_mul, subspaceSwitchingFactor_apply,
    intervalIntegral_toNNReal_eq_setIntegral_nnvolume q₁ t,
    intervalIntegral_toNNReal_eq_setIntegral_nnvolume q₂ t]
  congr 1
  simp_rw [hsq, sub_eq_add_neg]
  rw [integral_add (f := fun s ↦ -(α ^ 2 * q₁ s)) (g := fun s ↦ -(β ^ 2 * q₂ s))
      (hq₁_int.const_mul (α ^ 2)).neg (hq₂_int.const_mul (β ^ 2)).neg,
    integral_neg, integral_neg, integral_const_mul, integral_const_mul]

end SubspaceSwitchingReduction


end Papers.arxiv_2402_02493

end
end
