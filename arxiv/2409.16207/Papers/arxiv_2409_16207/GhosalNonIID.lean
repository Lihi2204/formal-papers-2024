module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16207.GhosalTesting
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Non-I.I.D. Evidence Lower Bound and Sieve-and-Tail Posterior Contraction

This module proves from first principles under standard Lean axioms the general independent,
non-identically distributed evidence lower bound and sieve-and-tail posterior contraction theorems
invoked in the proof of Theorem 6 (`\label{lemma:jointHellinger}`, `BvM.tex` L882–962; Ghosal &
van der Vaart 2017, Lemma 8.10 and Theorems 8.19–8.20), together with their exact specialization
to the frequency-domain Whittle pseudo-likelihood model.

## Main declarations

- `Papers.«arxiv-2409.16207».densityPosterior_le_one`,
  `Papers.«arxiv-2409.16207».densityPosterior_real_bounds`,
  `Papers.«arxiv-2409.16207».measurable_densityPosterior_apply`,
  `Papers.«arxiv-2409.16207».measurable_densityPosterior_real`: basic probability bounds and joint
  measurability of `densityPosterior`.
- `Papers.«arxiv-2409.16207».measureReal_lintegral_le_of_kl_var_bound`: evidence lower bound on
  KL-variance neighborhoods (Ghosal & van der Vaart 2017, Lemma 8.10).
- `Papers.«arxiv-2409.16207».integral_densityPosterior_le_of_test`,
  `Papers.«arxiv-2409.16207».tendsto_densityPosterior_of_sieve_covers`,
  `Papers.«arxiv-2409.16207».memLp_two_log_div_multivariateGaussianPDFReal`,
  `Papers.«arxiv-2409.16207».tendsto_whittleJointPosterior_of_sieve_covers`: non-asymptotic and
  asymptotic sieve-and-tail posterior contraction theorems (Ghosal & van der Vaart 2017, Theorems
  8.19 & 8.20) and their Whittle frequency-domain specialization.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`):
  - `\label{lemma:jointHellinger}` (L882–962): evidence lower bound and posterior contraction via
    Ghosal & van der Vaart (2017, Lemma 8.10 and Theorems 8.19–8.20).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 3. Evidence Lower Bound and Sieve-and-Tail Posterior Contraction -/

/-- Any `densityPosterior` assigns measure at most `1` to every set `E`. -/
theorem densityPosterior_le_one {Θ : Type*} [MeasurableSpace Θ] (π₀ : Measure Θ)
    (L : Θ → ℝ) (E : Set Θ) : densityPosterior π₀ L E ≤ 1 := by
  rw [densityPosterior_def, smul_apply, smul_eq_mul]
  set D := ∫⁻ ϑ, ENNReal.ofReal (L ϑ) ∂π₀
  have hle : π₀.withDensity (fun ϑ ↦ ENNReal.ofReal (L ϑ)) E ≤ D :=
    (measure_mono (Set.subset_univ E)).trans_eq
      (by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ])
  by_cases hD0 : D = 0
  · rw [le_antisymm (hle.trans_eq hD0) zero_le, mul_zero]; exact zero_le_one
  · by_cases hDtop : D = ∞
    · simp [hDtop]
    · exact (mul_le_mul_of_nonneg_left hle zero_le).trans_eq (ENNReal.inv_mul_cancel hD0 hDtop)

theorem densityPosterior_real_bounds {Θ : Type*} [MeasurableSpace Θ] (π₀ : Measure Θ)
    (L : Θ → ℝ) (E : Set Θ) :
    0 ≤ (densityPosterior π₀ L).real E ∧ (densityPosterior π₀ L).real E ≤ 1 :=
  ⟨measureReal_nonneg, (ENNReal.toReal_mono ENNReal.one_ne_top
    (densityPosterior_le_one π₀ L E)).trans_eq ENNReal.toReal_one⟩

theorem measurable_densityPosterior_apply {Θ 𝓧 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝓧] (π₀ : Measure Θ) [SigmaFinite π₀] {L : Θ → 𝓧 → ℝ}
    (hL : Measurable (fun q : Θ × 𝓧 ↦ L q.1 q.2)) {E : Set Θ} (hE : MeasurableSet E) :
    Measurable (fun z : 𝓧 ↦ densityPosterior π₀ (fun ϑ ↦ L ϑ z) E) := by
  rw [show (fun z : 𝓧 ↦ densityPosterior π₀ (fun ϑ ↦ L ϑ z) E) = fun z ↦
      (∫⁻ ϑ, ENNReal.ofReal (L ϑ z) ∂π₀)⁻¹ * ∫⁻ ϑ, ENNReal.ofReal (L ϑ z) ∂(π₀.restrict E) from
    funext fun _ ↦ by rw [densityPosterior_def, smul_apply, smul_eq_mul, withDensity_apply _ hE]]
  exact (Measurable.lintegral_prod_left' (f := fun q : Θ × 𝓧 ↦ ENNReal.ofReal (L q.1 q.2))
    hL.ennreal_ofReal).inv.mul (Measurable.lintegral_prod_left'
      (f := fun q : Θ × 𝓧 ↦ ENNReal.ofReal (L q.1 q.2)) hL.ennreal_ofReal)

theorem measurable_densityPosterior_real {Θ 𝓧 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝓧] (π₀ : Measure Θ) [SigmaFinite π₀] {L : Θ → 𝓧 → ℝ}
    (hL : Measurable (fun q : Θ × 𝓧 ↦ L q.1 q.2)) {E : Set Θ} (hE : MeasurableSet E) :
    Measurable (fun z : 𝓧 ↦ (densityPosterior π₀ (fun ϑ ↦ L ϑ z)).real E) := by
  simp_rw [measureReal_def]; exact (measurable_densityPosterior_apply π₀ hL hE).ennreal_toReal

/-- **Evidence lower bound on KL-variance neighborhoods** (Ghosal & van der Vaart 2017, Lemma
8.10): if `P₀ = ν.withDensity (ENNReal.ofReal ∘ L₀)` is a probability measure and `B` is a
measurable subset with `0 < π₀.real B` on which the log-likelihood ratio `log (L₀ / L ϑ)` has mean
at most `K` and variance at most `V`, then the marginal likelihood falls below
`π₀.real B * L₀ z * exp(-(1 + c) K)` with `P₀`-probability at most `V / (c K)^2`. -/
theorem measureReal_lintegral_le_of_kl_var_bound {Θ 𝓧 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝓧] (ν : Measure 𝓧)
    {L₀ : 𝓧 → ℝ} (hL₀_m : Measurable L₀) (hL₀_nn : ∀ z, 0 ≤ L₀ z)
    {P₀ : Measure 𝓧} [IsProbabilityMeasure P₀]
    (hP₀ : P₀ = ν.withDensity (fun z ↦ ENNReal.ofReal (L₀ z)))
    (π₀ : Measure Θ) [SigmaFinite π₀]
    {B : Set Θ} (hB_m : MeasurableSet B) (hB_pos : 0 < π₀.real B)
    {L : Θ → 𝓧 → ℝ} (hL_m : Measurable (fun q : Θ × 𝓧 ↦ L q.1 q.2))
    (hL_nn : ∀ ϑ ∈ B, ∀ z, 0 ≤ L ϑ z)
    (hL_int : ∀ ϑ ∈ B, ∫⁻ z, ENNReal.ofReal (L ϑ z) ∂ν ≤ 1)
    (hL_pos : ∀ ϑ ∈ B, ∀ᵐ z ∂P₀, 0 < L ϑ z)
    {K V c : ℝ} (hK_pos : 0 < K) (hV_nn : 0 ≤ V) (hc_pos : 0 < c)
    (h_memLp : ∀ ϑ ∈ B, MemLp (fun z ↦ Real.log (L₀ z / L ϑ z)) 2 P₀)
    (h_kl : ∀ ϑ ∈ B, ∫ z, Real.log (L₀ z / L ϑ z) ∂P₀ ≤ K)
    (h_var : ∀ ϑ ∈ B, Var[fun z ↦ Real.log (L₀ z / L ϑ z); P₀] ≤ V) :
    P₀.real {z : 𝓧 | ∫⁻ ϑ, ENNReal.ofReal (L ϑ z) ∂π₀ ≤
        ENNReal.ofReal (π₀.real B * L₀ z * Real.exp (-((1 + c) * K)))} ≤
      V / (c * K) ^ 2 := by
  have hL₀_ae : ∀ᵐ z ∂P₀, 0 < L₀ z := by
    rw [ae_iff, hP₀]
    have hs : {z : 𝓧 | ¬ 0 < L₀ z} = {z : 𝓧 | 0 < L₀ z}ᶜ := rfl
    rw [hs, withDensity_apply _ (measurableSet_lt measurable_const hL₀_m).compl,
      setLIntegral_congr_fun (measurableSet_lt measurable_const hL₀_m).compl
        fun _ hz ↦ ENNReal.ofReal_eq_zero.mpr (not_lt.mp hz), lintegral_zero]
  have hB0 : π₀ B ≠ 0 := fun h ↦ by simp [measureReal_def, h] at hB_pos
  have hBtop : π₀ B ≠ ∞ := fun h ↦ by simp [measureReal_def, h] at hB_pos
  let μB : Measure Θ := (π₀ B)⁻¹ • π₀.restrict B
  have : IsProbabilityMeasure μB := ⟨by
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hB0 hBtop]⟩
  have hμB_mem : ∀ᵐ ϑ ∂μB, ϑ ∈ B := by
    rw [ae_iff, show {a : Θ | a ∉ B} = Bᶜ from rfl, smul_apply, Measure.restrict_apply hB_m.compl,
      Set.compl_inter_self, measure_empty, smul_zero]
  let g : Θ × 𝓧 → ℝ := fun q ↦ Real.log (L₀ q.2 / L q.1 q.2)
  have hg_m : Measurable g := Real.measurable_log.comp ((hL₀_m.comp measurable_snd).div hL_m)
  let m : Θ → ℝ := fun ϑ ↦ ∫ z, g (ϑ, z) ∂P₀
  have hm_m : Measurable m := (hg_m.stronglyMeasurable.integral_prod_right').measurable
  have hm_nonneg : ∀ ϑ ∈ B, 0 ≤ m ϑ := fun ϑ hϑ ↦ by
    let r : 𝓧 → ℝ := fun z ↦ L ϑ z / L₀ z
    have hr_m : Measurable r := (hL_m.comp (measurable_const.prodMk measurable_id)).div hL₀_m
    have hr_nn : ∀ z, 0 ≤ r z := fun z ↦ div_nonneg (hL_nn ϑ hϑ z) (hL₀_nn z)
    have hr_lint : ∫⁻ z, ENNReal.ofReal (r z) ∂P₀ ≤ 1 := by
      rw [hP₀, lintegral_withDensity_eq_lintegral_mul ν hL₀_m.ennreal_ofReal hr_m.ennreal_ofReal]
      refine (lintegral_mono fun z ↦ ?_).trans (hL_int ϑ hϑ); dsimp only [Pi.mul_apply]
      by_cases hz : 0 < L₀ z
      · rw [← ENNReal.ofReal_mul (hL₀_nn z), mul_div_cancel₀ _ hz.ne']
      · rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hz), zero_mul]; exact zero_le
    have hr_int : Integrable r P₀ := ⟨hr_m.aestronglyMeasurable, by
      rw [HasFiniteIntegral]; simp_rw [fun z ↦ Real.eNorm_eq_ofReal (hr_nn z)]
      exact hr_lint.trans_lt ENNReal.one_lt_top⟩
    have hr_le : ∫ z, r z ∂P₀ ≤ 1 := by
      have h1 := (ENNReal.toReal_mono ENNReal.one_ne_top hr_lint).trans_eq ENNReal.toReal_one
      rwa [← ofReal_integral_eq_lintegral_ofReal hr_int (ae_of_all _ hr_nn),
        ENNReal.toReal_ofReal (integral_nonneg hr_nn)] at h1
    have hint := integral_mono_ae ((h_memLp ϑ hϑ).integrable one_le_two).neg
      (hr_int.sub (integrable_const 1)) (by
        filter_upwards [hL₀_ae, hL_pos ϑ hϑ] with z hz₀ hzL
        dsimp [g, r]; rw [← Real.log_inv, inv_div]
        exact Real.log_le_sub_one_of_pos (div_pos hzL hz₀))
    rw [integral_neg', integral_sub' hr_int (integrable_const 1), integral_const, probReal_univ,
      one_smul] at hint
    linarith
  have hm_int : Integrable m μB := (integrable_const K).mono' hm_m.aestronglyMeasurable
    (hμB_mem.mono fun ϑ hϑ ↦ by rw [Real.norm_of_nonneg (hm_nonneg ϑ hϑ)]; exact h_kl ϑ hϑ)
  let h : Θ × 𝓧 → ℝ := fun q ↦ g q - m q.1
  have hh_m : Measurable h := hg_m.sub (hm_m.comp measurable_fst)
  have hh_sq_lint : ∫⁻ q, ENNReal.ofReal (h q ^ 2) ∂(μB.prod P₀) ≤ ENNReal.ofReal V := by
    rw [lintegral_prod _ ((hh_m.pow_const 2).ennreal_ofReal).aemeasurable]
    refine (lintegral_mono_ae (hμB_mem.mono fun ϑ hϑ ↦ ?_)).trans_eq
      (by rw [lintegral_const, measure_univ, mul_one])
    rw [show ∫⁻ z, ENNReal.ofReal (h (ϑ, z) ^ 2) ∂P₀ = eVar[fun z ↦ g (ϑ, z); P₀] by
      rw [evariance_eq_lintegral_ofReal], ← (h_memLp ϑ hϑ).ofReal_variance_eq]
    exact ENNReal.ofReal_le_ofReal (h_var ϑ hϑ)
  have hh_int : Integrable h (μB.prod P₀) := ⟨hh_m.aestronglyMeasurable, by
    rw [HasFiniteIntegral]
    calc ∫⁻ q, ‖h q‖ₑ ∂(μB.prod P₀) ≤ ∫⁻ q, (1 + ENNReal.ofReal (h q ^ 2)) ∂(μB.prod P₀) :=
          lintegral_mono fun q ↦ by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _),
              Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (|h q| - 1), sq_abs (h q)])
      _ = 1 + ∫⁻ q, ENNReal.ofReal (h q ^ 2) ∂(μB.prod P₀) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ < ∞ := ENNReal.add_lt_top.mpr
          ⟨ENNReal.one_lt_top, hh_sq_lint.trans_lt ENNReal.ofReal_lt_top⟩⟩
  have hg_int : Integrable g (μB.prod P₀) := by
    rw [show g = fun q ↦ h q + m q.1 from funext fun q ↦ by dsimp [h]; ring]
    exact hh_int.add (hm_int.comp_fst P₀)
  let Y : 𝓧 → ℝ := fun z ↦ ∫ ϑ, g (ϑ, z) ∂μB
  have hY_m : Measurable Y :=
    (hg_m.comp measurable_swap |>.stronglyMeasurable.integral_prod_right').measurable
  let M : ℝ := ∫ ϑ, m ϑ ∂μB
  have hM_le : M ≤ K := (integral_mono_ae hm_int (integrable_const K)
    (hμB_mem.mono fun ϑ hϑ ↦ h_kl ϑ hϑ)).trans_eq (by simp)
  have hvar_Y : ∫⁻ z, ENNReal.ofReal ((Y z - M) ^ 2) ∂P₀ ≤ ENNReal.ofReal V := by
    have hsymm : ∫⁻ z, (∫⁻ ϑ, ENNReal.ofReal (h (ϑ, z) ^ 2) ∂μB) ∂P₀ =
        ∫⁻ q, ENNReal.ofReal (h q ^ 2) ∂(μB.prod P₀) :=
      (lintegral_prod_symm _ ((hh_m.pow_const 2).ennreal_ofReal).aemeasurable).symm
    have hfin_ae : ∀ᵐ z ∂P₀, ∫⁻ ϑ, ENNReal.ofReal (h (ϑ, z) ^ 2) ∂μB < ∞ :=
      ae_lt_top (Measurable.lintegral_prod_left'
        (f := fun q : Θ × 𝓧 ↦ ENNReal.ofReal (h q ^ 2)) ((hh_m.pow_const 2).ennreal_ofReal))
        (hsymm.trans_le hh_sq_lint |>.trans_lt ENNReal.ofReal_lt_top).ne
    refine (lintegral_mono_ae ?_).trans (hsymm.trans_le hh_sq_lint)
    filter_upwards [hg_int.prod_left_ae, hfin_ae] with z hgz hfin
    have hhz2 : Integrable (fun ϑ ↦ h (ϑ, z) ^ 2) μB :=
      ⟨((hh_m.comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable, by
        rw [HasFiniteIntegral]; simp_rw [fun ϑ ↦ Real.eNorm_eq_ofReal (sq_nonneg (h (ϑ, z)))]
        exact hfin⟩
    set u := Y z - M
    have hquad : u ^ 2 ≤ ∫ ϑ, h (ϑ, z) ^ 2 ∂μB := by
      have h1 := (hgz.sub hm_int).const_mul (2 * u)
      have hint := integral_mono (h1.sub (integrable_const (u ^ 2))) hhz2 fun ϑ ↦ by
        dsimp only [Pi.sub_apply]; nlinarith [sq_nonneg (h (ϑ, z) - u)]
      rw [integral_sub' h1 (integrable_const (u ^ 2)), integral_const_mul,
        integral_sub' hgz hm_int, integral_const, probReal_univ, one_smul] at hint
      linarith
    exact (ENNReal.ofReal_le_ofReal hquad).trans_eq
      (ofReal_integral_eq_lintegral_ofReal hhz2 (ae_of_all _ fun _ ↦ sq_nonneg _))
  have hpos_ae : ∀ᵐ z ∂P₀, ∀ᵐ ϑ ∂μB, 0 < L ϑ z := by
    let N : Set (Θ × 𝓧) := {q | L q.1 q.2 ≤ 0}
    have hN_m : MeasurableSet N := measurableSet_le hL_m measurable_const
    have hN0 : (μB.prod P₀) N = 0 := by
      rw [Measure.prod_apply hN_m, lintegral_eq_zero_iff (measurable_measure_prodMk_left hN_m)]
      exact hμB_mem.mono fun ϑ hϑ ↦ by simpa [N] using (ae_iff.mp (hL_pos ϑ hϑ))
    have hswap : ∫⁻ z, μB {ϑ | L ϑ z ≤ 0} ∂P₀ = 0 := by
      have hp : (P₀.prod μB) (Prod.swap ⁻¹' N) = 0 := by
        rwa [← Measure.map_apply measurable_swap hN_m, Measure.prod_swap]
      rwa [Measure.prod_apply (hN_m.preimage measurable_swap)] at hp
    refine ((lintegral_eq_zero_iff
      (measurable_measure_prodMk_left (hN_m.preimage measurable_swap))).mp hswap).mono
        fun z hz ↦ ?_
    rw [ae_iff, show {ϑ : Θ | ¬ 0 < L ϑ z} = Prod.mk z ⁻¹' (Prod.swap ⁻¹' N) by ext; simp [N]]
    exact hz
  have h_jensen : ∀ᵐ z ∂P₀,
      ENNReal.ofReal (π₀.real B * L₀ z * Real.exp (-Y z)) ≤ ∫⁻ ϑ, ENNReal.ofReal (L ϑ z) ∂π₀ := by
    filter_upwards [hL₀_ae, hpos_ae, hg_int.prod_left_ae] with z hz₀ hzL hgz
    set c₀ := L₀ z * Real.exp (-Y z)
    let φ : Θ → ℝ := fun ϑ ↦ c₀ * (1 + Y z - g (ϑ, z))
    have hφ_int : Integrable φ μB := ((integrable_const (1 + Y z)).sub hgz).const_mul c₀
    have hφ_eq : ∫ ϑ, φ ϑ ∂μB = c₀ := by
      dsimp [φ]; rw [integral_const_mul, integral_sub (integrable_const _) hgz, integral_const,
        probReal_univ, one_smul]; change c₀ * (1 + Y z - Y z) = c₀; ring
    have hφ_le : φ ≤ᵐ[μB] fun ϑ ↦ L ϑ z := hzL.mono fun ϑ hϑL ↦ by
      dsimp [φ, c₀, g]
      refine (mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (Y z - Real.log (L₀ z / L ϑ z))] :
          1 + Y z - Real.log (L₀ z / L ϑ z) ≤ Real.exp (Y z - Real.log (L₀ z / L ϑ z)))
        (mul_pos hz₀ (Real.exp_pos _)).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, show -Y z + (Y z - Real.log (L₀ z / L ϑ z)) =
        -Real.log (L₀ z / L ϑ z) by ring, Real.exp_neg, Real.exp_log (div_pos hz₀ hϑL),
        inv_div, mul_div_cancel₀ _ hz₀.ne']
    have hμB_le : ENNReal.ofReal c₀ ≤ ∫⁻ ϑ, ENNReal.ofReal (L ϑ z) ∂μB := by
      calc ENNReal.ofReal c₀ = ENNReal.ofReal (∫ ϑ, φ ϑ ∂μB) := by rw [hφ_eq]
        _ ≤ ENNReal.ofReal (∫ ϑ, max (φ ϑ) 0 ∂μB) := ENNReal.ofReal_le_ofReal
            (integral_mono hφ_int (hφ_int.sup (integrable_zero _ _ _)) fun _ ↦ le_max_left _ _)
        _ = ∫⁻ ϑ, ENNReal.ofReal (max (φ ϑ) 0) ∂μB :=
            ofReal_integral_eq_lintegral_ofReal (hφ_int.sup (integrable_zero _ _ _))
              (ae_of_all _ fun _ ↦ le_max_right _ _)
        _ = ∫⁻ ϑ, ENNReal.ofReal (φ ϑ) ∂μB := lintegral_congr fun ϑ ↦ by
            rcases le_total 0 (φ ϑ) with h0 | h0
            · rw [max_eq_left h0]
            · rw [max_eq_right h0, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr h0]
        _ ≤ ∫⁻ ϑ, ENNReal.ofReal (L ϑ z) ∂μB :=
            lintegral_mono_ae (hφ_le.mono fun _ h ↦ ENNReal.ofReal_le_ofReal h)
    calc ENNReal.ofReal (π₀.real B * L₀ z * Real.exp (-Y z)) = π₀ B * ENNReal.ofReal c₀ := by
          rw [mul_assoc, ENNReal.ofReal_mul hB_pos.le, measureReal_def,
            ENNReal.ofReal_toReal hBtop]
      _ ≤ π₀ B * ∫⁻ ϑ, ENNReal.ofReal (L ϑ z) ∂μB := by gcongr
      _ = ∫⁻ ϑ in B, ENNReal.ofReal (L ϑ z) ∂π₀ := by
          rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hB0 hBtop,
            one_mul]
      _ ≤ ∫⁻ ϑ, ENNReal.ofReal (L ϑ z) ∂π₀ := lintegral_mono' Measure.restrict_le_self le_rfl
  let E_bad : Set 𝓧 := {z | ∫⁻ ϑ, ENNReal.ofReal (L ϑ z) ∂π₀ ≤
    ENNReal.ofReal (π₀.real B * L₀ z * Real.exp (-((1 + c) * K)))}
  let E_Y : Set 𝓧 := {z | c * K ≤ Y z - M}
  have hsub_ae : E_bad ≤ᵐ[P₀] E_Y := by
    filter_upwards [hL₀_ae, h_jensen] with z hz₀ hj hz_bad
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hj.trans hz_bad)
    have hexp := Real.exp_le_exp.mp (le_of_mul_le_mul_left hle (mul_pos hB_pos hz₀))
    change c * K ≤ Y z - M; linarith
  have hcheb : ENNReal.ofReal ((c * K) ^ 2) * P₀ E_bad ≤ ENNReal.ofReal V := by
    calc ENNReal.ofReal ((c * K) ^ 2) * P₀ E_bad ≤ ENNReal.ofReal ((c * K) ^ 2) * P₀ E_Y :=
          mul_le_mul_of_nonneg_left (measure_mono_ae hsub_ae) zero_le
      _ = ∫⁻ _ in E_Y, ENNReal.ofReal ((c * K) ^ 2) ∂P₀ := by simp [mul_comm]
      _ ≤ ∫⁻ z in E_Y, ENNReal.ofReal ((Y z - M) ^ 2) ∂P₀ :=
          setLIntegral_mono ((hY_m.sub measurable_const).pow_const 2).ennreal_ofReal
            fun _ hz ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hz 2)
      _ ≤ ∫⁻ z, ENNReal.ofReal ((Y z - M) ^ 2) ∂P₀ :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ ≤ ENNReal.ofReal V := hvar_Y
  have hcK_pos : 0 < (c * K) ^ 2 := by positivity
  refine (le_div_iff₀' hcK_pos).mpr ?_
  have htr := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
    (ENNReal.toReal_ofReal hV_nn)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcK_pos.le, ← measureReal_def] at htr

/-- **Non-asymptotic sieve-and-tail Bayesian posterior contraction inequality** (Ghosal & van der
Vaart 2017, Theorems 8.19–8.20). -/
theorem integral_densityPosterior_le_of_test {Θ 𝓧 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝓧] (ν : Measure 𝓧) [SigmaFinite ν]
    {L₀ : 𝓧 → ℝ} (hL₀_m : Measurable L₀) (hL₀_nn : ∀ z, 0 ≤ L₀ z)
    {P₀ : Measure 𝓧} [IsProbabilityMeasure P₀]
    (hP₀ : P₀ = ν.withDensity (fun z ↦ ENNReal.ofReal (L₀ z)))
    (π₀ : Measure Θ) [IsFiniteMeasure π₀]
    {L : Θ → 𝓧 → ℝ} (hL_m : Measurable (fun q : Θ × 𝓧 ↦ L q.1 q.2))
    (hL_int : ∀ᵐ ϑ ∂π₀, ∫⁻ z, ENNReal.ofReal (L ϑ z) ∂ν ≤ 1)
    {U A : Set Θ} (hU_m : MeasurableSet U) (hA_m : MeasurableSet A)
    {Φ : 𝓧 → ℝ} (hΦ_m : Measurable Φ) (hΦ_b : ∀ z, 0 ≤ Φ z ∧ Φ z ≤ 1)
    {γ β : ℝ} (hγ_pos : 0 < γ) (hβ_nn : 0 ≤ β)
    (hTypeII : ∀ ϑ ∈ U ∩ A,
      ∫⁻ z, ENNReal.ofReal ((1 - Φ z) * L ϑ z) ∂ν ≤ ENNReal.ofReal β) :
    ∫ z, (densityPosterior π₀ (fun ϑ ↦ L ϑ z)).real U ∂P₀ ≤
      P₀.real {z : 𝓧 | ∫⁻ ϑ, ENNReal.ofReal (L ϑ z) ∂π₀ ≤ ENNReal.ofReal (γ * L₀ z)} +
        ∫ z, Φ z ∂P₀ +
        γ⁻¹ * (π₀.real (U ∩ A) * β + π₀.real Aᶜ) := by
  let Q : 𝓧 → ℝ := fun z ↦ (densityPosterior π₀ (fun ϑ ↦ L ϑ z)).real U
  let D : 𝓧 → ℝ≥0∞ := fun z ↦ ∫⁻ ϑ, ENNReal.ofReal (L ϑ z) ∂π₀
  let E_bad : Set 𝓧 := {z : 𝓧 | D z ≤ ENNReal.ofReal (γ * L₀ z)}
  have hE_bad_m : MeasurableSet E_bad := measurableSet_le
    (Measurable.lintegral_prod_left' (f := fun q : Θ × 𝓧 ↦ ENNReal.ofReal (L q.1 q.2))
      hL_m.ennreal_ofReal) (measurable_const.mul hL₀_m).ennreal_ofReal
  let f₁ : 𝓧 → ℝ≥0∞ := E_bad.indicator (1 : 𝓧 → ℝ≥0∞)
  let f₂ : 𝓧 → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Φ z)
  let g₁ : 𝓧 → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (1 - Φ z) * densityPosterior π₀ (fun ϑ ↦ L ϑ z) (U ∩ A)
  let g₂ : 𝓧 → ℝ≥0∞ := fun z ↦ densityPosterior π₀ (fun ϑ ↦ L ϑ z) Aᶜ
  have hpt : ∀ z, ENNReal.ofReal (Q z) ≤ f₁ z + f₂ z + E_badᶜ.indicator (fun z ↦ g₁ z + g₂ z) z :=
    fun z ↦ by
      rw [show ENNReal.ofReal (Q z) = densityPosterior π₀ (fun ϑ ↦ L ϑ z) U by
        dsimp [Q]; rw [measureReal_def, ENNReal.ofReal_toReal
          ((densityPosterior_le_one π₀ _ U).trans_lt ENNReal.one_lt_top).ne]]
      dsimp [f₁, f₂, g₁, g₂]
      by_cases hz : z ∈ E_bad
      · rw [Set.indicator_of_mem hz, Pi.one_apply]
        exact (densityPosterior_le_one π₀ _ U).trans (le_add_right (le_add_right le_rfl))
      · rw [Set.indicator_of_notMem hz, zero_add, Set.indicator_of_mem (Set.mem_compl hz)]
        have hsplit : densityPosterior π₀ (fun ϑ ↦ L ϑ z) U ≤
            densityPosterior π₀ (fun ϑ ↦ L ϑ z) (U ∩ A) +
              densityPosterior π₀ (fun ϑ ↦ L ϑ z) Aᶜ :=
          (measure_mono fun ϑ hϑ ↦ by
            by_cases hA : ϑ ∈ A; exacts [Or.inl ⟨hϑ, hA⟩, Or.inr hA]).trans (measure_union_le _ _)
        have hsum1 : ENNReal.ofReal (Φ z) + ENNReal.ofReal (1 - Φ z) = 1 := by
          rw [← ENNReal.ofReal_add (hΦ_b z).1 (sub_nonneg.mpr (hΦ_b z).2), add_sub_cancel,
            ENNReal.ofReal_one]
        have h1 : densityPosterior π₀ (fun ϑ ↦ L ϑ z) (U ∩ A) ≤
            ENNReal.ofReal (Φ z) +
              ENNReal.ofReal (1 - Φ z) * densityPosterior π₀ (fun ϑ ↦ L ϑ z) (U ∩ A) := by
          calc densityPosterior π₀ (fun ϑ ↦ L ϑ z) (U ∩ A)
              = ENNReal.ofReal (Φ z) * densityPosterior π₀ (fun ϑ ↦ L ϑ z) (U ∩ A) +
                  ENNReal.ofReal (1 - Φ z) * densityPosterior π₀ (fun ϑ ↦ L ϑ z) (U ∩ A) := by
                rw [← add_mul, hsum1, one_mul]
            _ ≤ ENNReal.ofReal (Φ z) * 1 + _ := by gcongr; exact densityPosterior_le_one π₀ _ _
            _ = _ := by rw [mul_one]
        exact (hsplit.trans (add_le_add_left h1 _)).trans_eq (add_assoc _ _ _)
  have hgood_bound (E : Set Θ) (hE_m : MeasurableSet E) (w : 𝓧 → ℝ)
      (hw_m : Measurable w) (hw_nn : ∀ z, 0 ≤ w z) :
      ∫⁻ z in E_badᶜ, ENNReal.ofReal (w z) * densityPosterior π₀ (fun ϑ ↦ L ϑ z) E ∂P₀ ≤
        ENNReal.ofReal γ⁻¹ * ∫⁻ ϑ in E, (∫⁻ z, ENNReal.ofReal (w z * L ϑ z) ∂ν) ∂π₀ := by
    have hmul_m : Measurable (fun z ↦ ENNReal.ofReal (w z) *
        densityPosterior π₀ (fun ϑ ↦ L ϑ z) E) :=
      hw_m.ennreal_ofReal.mul (measurable_densityPosterior_apply π₀ hL_m hE_m)
    rw [← lintegral_indicator hE_bad_m.compl, hP₀, lintegral_withDensity_eq_lintegral_mul ν
      hL₀_m.ennreal_ofReal (hmul_m.indicator hE_bad_m.compl)]
    have hpt_w : ∀ z, ENNReal.ofReal (L₀ z) * E_badᶜ.indicator
        (fun z ↦ ENNReal.ofReal (w z) * densityPosterior π₀ (fun ϑ ↦ L ϑ z) E) z ≤
        ENNReal.ofReal γ⁻¹ * ∫⁻ ϑ in E, ENNReal.ofReal (w z * L ϑ z) ∂π₀ := fun z ↦ by
      by_cases hz : z ∈ E_badᶜ
      · rw [Set.indicator_of_mem hz, densityPosterior_def, smul_apply, smul_eq_mul,
          withDensity_apply _ hE_m]
        have hD_inv : (D z)⁻¹ * ENNReal.ofReal (L₀ z) ≤ ENNReal.ofReal γ⁻¹ := by
          by_cases hL₀0 : L₀ z = 0
          · simp [hL₀0]
          · have hL₀_pos : 0 < L₀ z := lt_of_le_of_ne (hL₀_nn z) (Ne.symm hL₀0)
            calc (D z)⁻¹ * ENNReal.ofReal (L₀ z)
                ≤ (ENNReal.ofReal (γ * L₀ z))⁻¹ * ENNReal.ofReal (L₀ z) :=
                  mul_le_mul_of_nonneg_right (ENNReal.inv_le_inv.mpr (lt_of_not_ge hz).le) zero_le
              _ = ENNReal.ofReal γ⁻¹ * ((ENNReal.ofReal (L₀ z))⁻¹ * ENNReal.ofReal (L₀ z)) := by
                  rw [ENNReal.ofReal_mul hγ_pos.le, ENNReal.mul_inv (Or.inl
                    (ENNReal.ofReal_pos.mpr hγ_pos).ne') (Or.inl ENNReal.ofReal_ne_top),
                    ENNReal.ofReal_inv_of_pos hγ_pos, mul_assoc]
              _ = ENNReal.ofReal γ⁻¹ := by
                  rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hL₀_pos).ne'
                    ENNReal.ofReal_ne_top, mul_one]
        have hLz_m : Measurable (fun ϑ : Θ ↦ ENNReal.ofReal (L ϑ z)) :=
          (hL_m.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
        calc ENNReal.ofReal (L₀ z) * (ENNReal.ofReal (w z) *
              ((D z)⁻¹ * ∫⁻ ϑ in E, ENNReal.ofReal (L ϑ z) ∂π₀))
            = ((D z)⁻¹ * ENNReal.ofReal (L₀ z)) *
                (ENNReal.ofReal (w z) * ∫⁻ ϑ in E, ENNReal.ofReal (L ϑ z) ∂π₀) := by ring
          _ ≤ ENNReal.ofReal γ⁻¹ *
                (ENNReal.ofReal (w z) * ∫⁻ ϑ in E, ENNReal.ofReal (L ϑ z) ∂π₀) := by gcongr
          _ = ENNReal.ofReal γ⁻¹ * ∫⁻ ϑ in E, ENNReal.ofReal (w z * L ϑ z) ∂π₀ := by
                congr 1; rw [← lintegral_const_mul _ hLz_m]
                exact lintegral_congr fun ϑ ↦ (ENNReal.ofReal_mul (hw_nn z)).symm
      · rw [Set.indicator_of_notMem hz, mul_zero]; exact zero_le
    have hf_m : Measurable (fun q : Θ × 𝓧 ↦ ENNReal.ofReal (w q.2 * L q.1 q.2)) :=
      ((hw_m.comp measurable_snd).mul hL_m).ennreal_ofReal
    calc ∫⁻ z, ((fun z ↦ ENNReal.ofReal (L₀ z)) * fun z ↦ E_badᶜ.indicator
          (fun z ↦ ENNReal.ofReal (w z) * densityPosterior π₀ (fun ϑ ↦ L ϑ z) E) z) z ∂ν
        ≤ ∫⁻ z, ENNReal.ofReal γ⁻¹ * ∫⁻ ϑ in E, ENNReal.ofReal (w z * L ϑ z) ∂π₀ ∂ν :=
          lintegral_mono hpt_w
      _ = ENNReal.ofReal γ⁻¹ * ∫⁻ z, (∫⁻ ϑ in E, ENNReal.ofReal (w z * L ϑ z) ∂π₀) ∂ν :=
          lintegral_const_mul _ (Measurable.lintegral_prod_left' hf_m)
      _ = ENNReal.ofReal γ⁻¹ * ∫⁻ ϑ in E, (∫⁻ z, ENNReal.ofReal (w z * L ϑ z) ∂ν) ∂π₀ := by
          congr 1
          rw [← lintegral_prod_symm _ hf_m.aemeasurable, lintegral_prod _ hf_m.aemeasurable]
  have hterm1 : ∫⁻ z in E_badᶜ, g₁ z ∂P₀ ≤ ENNReal.ofReal (γ⁻¹ * (π₀.real (U ∩ A) * β)) := by
    calc ∫⁻ z in E_badᶜ, g₁ z ∂P₀
        ≤ ENNReal.ofReal γ⁻¹ * ∫⁻ ϑ in U ∩ A, (∫⁻ z, ENNReal.ofReal ((1 - Φ z) * L ϑ z) ∂ν) ∂π₀ :=
          hgood_bound (U ∩ A) (hU_m.inter hA_m) (fun z ↦ 1 - Φ z) (measurable_const.sub hΦ_m)
            fun z ↦ sub_nonneg.mpr (hΦ_b z).2
      _ ≤ ENNReal.ofReal γ⁻¹ * ∫⁻ _ in U ∩ A, ENNReal.ofReal β ∂π₀ :=
          mul_le_mul_of_nonneg_left
            (lintegral_mono_ae (ae_restrict_of_forall_mem (hU_m.inter hA_m) hTypeII)) zero_le
      _ = ENNReal.ofReal (γ⁻¹ * (π₀.real (U ∩ A) * β)) := by
          rw [setLIntegral_const, ← ENNReal.ofReal_toReal (measure_ne_top π₀ (U ∩ A)),
            ← measureReal_def, mul_comm (ENNReal.ofReal β),
            ← ENNReal.ofReal_mul measureReal_nonneg,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hγ_pos.le)]
  have hterm2 : ∫⁻ z in E_badᶜ, g₂ z ∂P₀ ≤ ENNReal.ofReal (γ⁻¹ * π₀.real Aᶜ) := by
    have h1 := hgood_bound Aᶜ hA_m.compl (fun _ ↦ 1) measurable_const fun _ ↦ zero_le_one
    simp only [ENNReal.ofReal_one, one_mul] at h1
    calc ∫⁻ z in E_badᶜ, g₂ z ∂P₀ ≤ ENNReal.ofReal γ⁻¹ * ∫⁻ ϑ in Aᶜ,
          (∫⁻ z, ENNReal.ofReal (L ϑ z) ∂ν) ∂π₀ := h1
      _ ≤ ENNReal.ofReal γ⁻¹ * ∫⁻ _ in Aᶜ, (1 : ℝ≥0∞) ∂π₀ :=
          mul_le_mul_of_nonneg_left (lintegral_mono_ae (ae_restrict_of_ae hL_int)) zero_le
      _ = ENNReal.ofReal (γ⁻¹ * π₀.real Aᶜ) := by
          rw [setLIntegral_const, one_mul, ← ENNReal.ofReal_toReal (measure_ne_top π₀ Aᶜ),
            ← measureReal_def, ← ENNReal.ofReal_mul (inv_nonneg.mpr hγ_pos.le)]
  have hf₁_m : Measurable f₁ := measurable_const.indicator hE_bad_m
  have hf₁₂_m : Measurable (fun z ↦ f₁ z + f₂ z) := hf₁_m.add hΦ_m.ennreal_ofReal
  have hg₁_m : Measurable g₁ := (measurable_const.sub hΦ_m).ennreal_ofReal.mul
    (measurable_densityPosterior_apply π₀ hL_m (hU_m.inter hA_m))
  have hlint_Q : ∫⁻ z, ENNReal.ofReal (Q z) ∂P₀ ≤ P₀ E_bad + ∫⁻ z, ENNReal.ofReal (Φ z) ∂P₀ +
      ENNReal.ofReal (γ⁻¹ * (π₀.real (U ∩ A) * β + π₀.real Aᶜ)) := by
    calc ∫⁻ z, ENNReal.ofReal (Q z) ∂P₀
        ≤ ∫⁻ z, (f₁ z + f₂ z + E_badᶜ.indicator (fun z ↦ g₁ z + g₂ z) z) ∂P₀ := lintegral_mono hpt
      _ = (P₀ E_bad + ∫⁻ z, f₂ z ∂P₀) +
            (∫⁻ z in E_badᶜ, g₁ z ∂P₀ + ∫⁻ z in E_badᶜ, g₂ z ∂P₀) := by
          rw [lintegral_add_left hf₁₂_m, lintegral_add_left hf₁_m,
            lintegral_indicator hE_bad_m.compl, lintegral_add_left hg₁_m,
            show ∫⁻ z, f₁ z ∂P₀ = P₀ E_bad from lintegral_indicator_one hE_bad_m]
      _ ≤ P₀ E_bad + ∫⁻ z, ENNReal.ofReal (Φ z) ∂P₀ +
            (ENNReal.ofReal (γ⁻¹ * (π₀.real (U ∩ A) * β)) +
              ENNReal.ofReal (γ⁻¹ * π₀.real Aᶜ)) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hγ_pos.le)
            (mul_nonneg measureReal_nonneg hβ_nn))
            (mul_nonneg (inv_nonneg.mpr hγ_pos.le) measureReal_nonneg), ← mul_add]
  have htail_nn : 0 ≤ γ⁻¹ * (π₀.real (U ∩ A) * β + π₀.real Aᶜ) :=
    mul_nonneg (inv_nonneg.mpr hγ_pos.le)
      (add_nonneg (mul_nonneg measureReal_nonneg hβ_nn) measureReal_nonneg)
  have hhead_nn : 0 ≤ P₀.real E_bad + ∫ z, Φ z ∂P₀ :=
    add_nonneg measureReal_nonneg (integral_nonneg fun z ↦ (hΦ_b z).1)
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_of_bdd_nonneg (measurable_densityPosterior_real π₀ hL_m hU_m) 1
        fun _ ↦ densityPosterior_real_bounds π₀ _ U) (ae_of_all _ fun _ ↦ measureReal_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_bdd_nonneg hΦ_m 1 hΦ_b)
      (ae_of_all _ fun z ↦ (hΦ_b z).1),
    ← ENNReal.ofReal_toReal (measure_ne_top P₀ E_bad), ← measureReal_def,
    ← ENNReal.ofReal_add measureReal_nonneg (integral_nonneg fun z ↦ (hΦ_b z).1),
    ← ENNReal.ofReal_add hhead_nn htail_nn] at hlint_Q
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hhead_nn htail_nn)).mp hlint_Q

/-- **Asymptotic non-i.i.d. posterior contraction from sieve covers, KL prior mass, and sieve tail
decay** (Ghosal & van der Vaart 2017, Theorems 8.19–8.20). -/
theorem tendsto_densityPosterior_of_sieve_covers {Θ : Type*} [MeasurableSpace Θ]
    (p : (n : ℕ) → Θ → Fin n → ℝ → ℝ) (ϑ₀ : Θ) (π₀ : ℕ → Measure Θ)
    [∀ n, IsFiniteMeasure (π₀ n)]
    (A B : ℕ → Set Θ) (ε barε : ℕ → ℝ) (S : ℕ → Finset Θ)
    (hp_meas : ∀ n, ∀ j : Fin n, Measurable (fun q : Θ × ℝ ↦ p n q.1 j q.2))
    (h₀_pdf : ∀ᶠ n in atTop, IsCoordPDF (p n ϑ₀))
    (hπ_pdf : ∀ᶠ n in atTop, ∀ᵐ ϑ ∂π₀ n, IsCoordPDF (p n ϑ))
    (hA_m : ∀ᶠ n in atTop, MeasurableSet (A n))
    (hA_pdf : ∀ᶠ n in atTop, ∀ ϑ ∈ A n, IsCoordPDF (p n ϑ))
    (hB_m : ∀ᶠ n in atTop, MeasurableSet (B n))
    (hB_pdf : ∀ᶠ n in atTop, ∀ ϑ ∈ B n, IsCoordPDF (p n ϑ))
    (hB_pos_lik : ∀ᶠ n in atTop, ∀ ϑ ∈ B n,
      ∀ᵐ z ∂prodLaw n (p n) ϑ₀, 0 < prodDensity n (p n) ϑ z)
    (hB_memLp : ∀ᶠ n in atTop, ∀ ϑ ∈ B n,
      MemLp (fun z ↦ Real.log (prodDensity n (p n) ϑ₀ z / prodDensity n (p n) ϑ z)) 2
        (prodLaw n (p n) ϑ₀))
    (hB_kl : ∀ᶠ n in atTop, ∀ ϑ ∈ B n,
      ∫ z, Real.log (prodDensity n (p n) ϑ₀ z / prodDensity n (p n) ϑ z)
        ∂prodLaw n (p n) ϑ₀ ≤ (n : ℝ) * barε n ^ 2)
    (hB_var : ∀ᶠ n in atTop, ∀ ϑ ∈ B n,
      Var[fun z ↦ Real.log (prodDensity n (p n) ϑ₀ z / prodDensity n (p n) ϑ z);
        prodLaw n (p n) ϑ₀] ≤ (n : ℝ) * barε n ^ 2)
    (hU_m : ∀ᶠ n in atTop, MeasurableSet {ϑ : Θ | ε n ≤ avgHellingerDist n (p n) ϑ₀ ϑ})
    (hε_nn : ∀ᶠ n in atTop, 0 ≤ ε n)
    (hbar_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * barε n ^ 2)
    (hB_mass_pos : ∀ᶠ n in atTop, 0 < (π₀ n).real (B n))
    (hS_pdf : ∀ᶠ n in atTop, ∀ ϑ₁ ∈ S n, IsCoordPDF (p n ϑ₁))
    (hcover : ∀ᶠ n in atTop, ∀ ϑ ∈ A n, ε n ≤ avgHellingerDist n (p n) ϑ₀ ϑ →
      ∃ ϑ₁ ∈ S n, avgHellingerDist n (p n) ϑ ϑ₁ ≤ ε n / 25)
    (hbar_div : Tendsto (fun n : ℕ ↦ ((n : ℝ) * barε n ^ 2)⁻¹) atTop (𝓝 0))
    (hTypeI : Tendsto (fun n : ℕ ↦
      ((S n).card : ℝ) * Real.exp (-(36 / 625) * (n : ℝ) * ε n ^ 2)) atTop (𝓝 0))
    (hTypeII : Tendsto (fun n : ℕ ↦
      ((π₀ n).real (B n))⁻¹ * Real.exp (2 * (n : ℝ) * barε n ^ 2) *
        ((π₀ n).real Set.univ * Real.exp (-(36 / 625) * (n : ℝ) * ε n ^ 2))) atTop (𝓝 0))
    (hTail : Tendsto (fun n : ℕ ↦
      ((π₀ n).real (B n))⁻¹ * Real.exp (2 * (n : ℝ) * barε n ^ 2) *
        (π₀ n).real (A n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      ∫ z, (densityPosterior (π₀ n) (fun ϑ ↦ prodDensity n (p n) ϑ z)).real
        {ϑ : Θ | ε n ≤ avgHellingerDist n (p n) ϑ₀ ϑ} ∂prodLaw n (p n) ϑ₀) atTop (𝓝 0) ∧
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦
      (prodLaw n (p n) ϑ₀).real {z | δ ≤
        (densityPosterior (π₀ n) (fun ϑ ↦ prodDensity n (p n) ϑ z)).real
          {ϑ : Θ | ε n ≤ avgHellingerDist n (p n) ϑ₀ ϑ}}) atTop (𝓝 0) := by
  let U : ℕ → Set Θ := fun n ↦ {ϑ : Θ | ε n ≤ avgHellingerDist n (p n) ϑ₀ ϑ}
  let Q : (n : ℕ) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun n z ↦ (densityPosterior (π₀ n) (fun ϑ ↦ prodDensity n (p n) ϑ z)).real (U n)
  let bound : ℕ → ℝ := fun n ↦
    ((n : ℝ) * barε n ^ 2)⁻¹ + ((S n).card : ℝ) * Real.exp (-(36 / 625) * (n : ℝ) * ε n ^ 2) +
      ((π₀ n).real (B n))⁻¹ * Real.exp (2 * (n : ℝ) * barε n ^ 2) *
        ((π₀ n).real Set.univ * Real.exp (-(36 / 625) * (n : ℝ) * ε n ^ 2)) +
      ((π₀ n).real (B n))⁻¹ * Real.exp (2 * (n : ℝ) * barε n ^ 2) * (π₀ n).real (A n)ᶜ
  have hbound0 : Tendsto bound atTop (𝓝 0) := by
    simpa only [add_zero] using ((hbar_div.add hTypeI).add hTypeII).add hTail
  have hL1 : Tendsto (fun n : ℕ ↦ ∫ z, Q n z ∂prodLaw n (p n) ϑ₀) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg)
      ?_ hbound0
    filter_upwards [h₀_pdf, hπ_pdf, hA_m, hA_pdf, hB_m, hB_pdf, hB_pos_lik, hB_memLp, hB_kl,
      hB_var, hU_m, hε_nn, hbar_pos, hB_mass_pos, hS_pdf, hcover] with
      n h₀ hπ hAm hAp hBm hBp hBpos hBml hBkl hBvar hUm hεn hbn hBmass hSp hcov
    have := isProbabilityMeasure_prodLaw h₀
    obtain ⟨Φ, hΦ_m, hΦ_b, hΦ_I, hΦ_II⟩ := exists_sieve_hellinger_test n (p n) h₀ hAp hεn hSp hcov
    have h₀' := isCoordPDF_iff.mp h₀
    have hL₀_m := measurable_prodDensity fun j ↦ (h₀' j).1
    have hL₀_nn := prodDensity_nonneg (p := p n) (ϑ := ϑ₀) fun j ↦ (h₀' j).2.1
    have hP₀_eq := prodLaw_eq_withDensity (fun j ↦ (h₀' j).1) (fun j ↦ (h₀' j).2.1)
    have hL_m := measurable_prodDensity_uncurry (hp_meas n)
    have hlint_one : ∀ ϑ, IsCoordPDF (p n ϑ) →
        ∫⁻ z, ENNReal.ofReal (prodDensity n (p n) ϑ z) ∂volume = 1 := fun ϑ hϑ ↦ by
      have := isProbabilityMeasure_prodLaw hϑ
      have hϑ' := isCoordPDF_iff.mp hϑ
      have h1 : prodLaw n (p n) ϑ Set.univ = 1 := measure_univ
      rwa [prodLaw_eq_withDensity (fun j ↦ (hϑ' j).1) (fun j ↦ (hϑ' j).2.1),
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    set K := (n : ℝ) * barε n ^ 2
    set γ := (π₀ n).real (B n) * Real.exp (-((1 + 1) * K))
    have hbad := measureReal_lintegral_le_of_kl_var_bound volume hL₀_m hL₀_nn hP₀_eq (π₀ n)
      hBm hBmass hL_m
      (fun ϑ hϑ ↦ prodDensity_nonneg fun j ↦ (isCoordPDF_iff.mp (hBp ϑ hϑ) j).2.1)
      (fun ϑ hϑ ↦ (hlint_one ϑ (hBp ϑ hϑ)).le) hBpos hbn hbn.le zero_lt_one hBml hBkl hBvar
    have hbad' : (prodLaw n (p n) ϑ₀).real {z | ∫⁻ ϑ, ENNReal.ofReal (prodDensity n (p n) ϑ z)
        ∂π₀ n ≤ ENNReal.ofReal (γ * prodDensity n (p n) ϑ₀ z)} ≤ K⁻¹ :=
      (hbad.trans_eq' (congrArg _ (by ext z; dsimp [γ]; ring_nf))).trans
        (le_of_eq (by field_simp [hbn.ne']))
    have hTypeII_en : ∀ ϑ ∈ U n ∩ A n,
        ∫⁻ z, ENNReal.ofReal ((1 - Φ z) * prodDensity n (p n) ϑ z) ∂volume ≤
          ENNReal.ofReal (Real.exp (-(36 / 625) * (n : ℝ) * ε n ^ 2)) := fun ϑ ⟨hϑU, hϑA⟩ ↦ by
      have hϑ := hAp ϑ hϑA; have hϑ' := isCoordPDF_iff.mp hϑ
      have := isProbabilityMeasure_prodLaw hϑ
      have h1Φ_int : Integrable (fun z ↦ 1 - Φ z) (prodLaw n (p n) ϑ) :=
        integrable_of_bdd_nonneg (measurable_const.sub hΦ_m) 1
          fun z ↦ ⟨sub_nonneg.mpr (hΦ_b z).2, by linarith [(hΦ_b z).1]⟩
      have h1Φ_m : Measurable (fun z ↦ ENNReal.ofReal (1 - Φ z)) :=
        (measurable_const.sub hΦ_m).ennreal_ofReal
      rw [show ∫⁻ z, ENNReal.ofReal ((1 - Φ z) * prodDensity n (p n) ϑ z) ∂volume =
          ∫⁻ z, ENNReal.ofReal (1 - Φ z) ∂prodLaw n (p n) ϑ by
        rw [prodLaw_eq_withDensity (fun j ↦ (hϑ' j).1) (fun j ↦ (hϑ' j).2.1),
          lintegral_withDensity_eq_lintegral_mul volume
            (measurable_prodDensity fun j ↦ (hϑ' j).1).ennreal_ofReal h1Φ_m]
        exact lintegral_congr fun z ↦ by
          dsimp only [Pi.mul_apply]
          rw [ENNReal.ofReal_mul (sub_nonneg.mpr (hΦ_b z).2), mul_comm],
        ← ofReal_integral_eq_lintegral_ofReal h1Φ_int
          (ae_of_all _ fun z ↦ sub_nonneg.mpr (hΦ_b z).2)]
      exact ENNReal.ofReal_le_ofReal (hΦ_II ϑ hϑA hϑU)
    have hγ_pos : 0 < γ := mul_pos hBmass (Real.exp_pos _)
    have hfin := integral_densityPosterior_le_of_test volume hL₀_m hL₀_nn hP₀_eq (π₀ n) hL_m
      (hπ.mono fun ϑ hϑ ↦ (hlint_one ϑ hϑ).le) hUm hAm hΦ_m hΦ_b hγ_pos
      (Real.exp_nonneg _) hTypeII_en
    have hγ_inv : γ⁻¹ = ((π₀ n).real (B n))⁻¹ * Real.exp (2 * (n : ℝ) * barε n ^ 2) := by
      dsimp [γ, K]; rw [mul_inv, ← Real.exp_neg]; congr 1; ring_nf
    have hmul_le : γ⁻¹ * ((π₀ n).real (U n ∩ A n) * Real.exp (-(36 / 625) * (n : ℝ) * ε n ^ 2) +
        (π₀ n).real (A n)ᶜ) ≤
        ((π₀ n).real (B n))⁻¹ * Real.exp (2 * (n : ℝ) * barε n ^ 2) *
          ((π₀ n).real Set.univ * Real.exp (-(36 / 625) * (n : ℝ) * ε n ^ 2)) +
        ((π₀ n).real (B n))⁻¹ * Real.exp (2 * (n : ℝ) * barε n ^ 2) * (π₀ n).real (A n)ᶜ := by
      rw [hγ_inv, mul_add]
      have hsub : (π₀ n).real (U n ∩ A n) ≤ (π₀ n).real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      gcongr
    dsimp only [Q, bound, U, K] at hfin hbad' hmul_le ⊢
    linarith
  refine ⟨hL1, fun δ hδ ↦ squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hL1.div_const δ)⟩
  filter_upwards [h₀_pdf, hU_m] with n h₀ hUm
  have := isProbabilityMeasure_prodLaw h₀
  have hQ_int : Integrable (Q n) (prodLaw n (p n) ϑ₀) := integrable_of_bdd_nonneg
    (measurable_densityPosterior_real (π₀ n) (measurable_prodDensity_uncurry (hp_meas n)) hUm) 1
    fun _ ↦ densityPosterior_real_bounds _ _ _
  exact (le_div_iff₀' hδ).mpr
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ measureReal_nonneg) hQ_int δ)

/-- Square-integrability of the log-likelihood ratio between two positive-definite multivariate
Gaussian densities under the first Gaussian law. -/
theorem memLp_two_log_div_multivariateGaussianPDFReal {n : ℕ}
    (m₀ m : EuclideanSpace ℝ (Fin n)) {S₀ S : Matrix (Fin n) (Fin n) ℝ}
    (hS₀ : S₀.PosDef) (hS : S.PosDef) :
    MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal m₀ S₀ z /
        TauCeti.Probability.multivariateGaussianPDFReal m S z))
      2 (multivariateGaussian m₀ S₀) := by
  let P₀ := multivariateGaussian m₀ S₀
  have hId4 : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z) 4 P₀ :=
    IsGaussian.memLp_id P₀ 4 (by simp)
  have hquad_mem : ∀ (a : EuclideanSpace ℝ (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ),
      MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z - a, M.toEuclideanLin (z - a)⟫) 2 P₀ := by
    intro a M
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) M
    have h42 : (4 : ℝ≥0∞) / 2 = 2 := by
      rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) * 2 by norm_num,
        ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
    have hsq2 : MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - a‖ ^ 2) 2 P₀ := by
      simpa [h42] using (memLp_norm_rpow_iff (μ := P₀) (f := fun z ↦ z - a)
        (q := (2 : ℝ≥0∞)) (p := (4 : ℝ≥0∞)) (by fun_prop) (by simp) (by simp)).mpr
        (hId4.sub (memLp_const a))
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z - a, A (z - a)⟫) := by fun_prop
    refine (hsq2.const_mul ‖A‖).mono' hc.measurable.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    calc ‖⟪z - a, M.toEuclideanLin (z - a)⟫‖ = |⟪z - a, A (z - a)⟫| := rfl
      _ ≤ ‖z - a‖ * ‖A (z - a)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z - a‖ * (‖A‖ * ‖z - a‖) := by gcongr; exact A.le_opNorm _
      _ = ‖A‖ * ‖z - a‖ ^ 2 := by ring
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal m₀ S₀ z /
        TauCeti.Probability.multivariateGaussianPDFReal m S z)) = fun z ↦
      Real.log (S₀.det ^ (-(1 : ℝ) / 2) / S.det ^ (-(1 : ℝ) / 2)) +
        ((-(1 / 2 : ℝ)) * ⟪z - m₀, S₀⁻¹.toEuclideanLin (z - m₀)⟫ +
          (1 / 2 : ℝ) * ⟪z - m, S⁻¹.toEuclideanLin (z - m)⟫) := funext fun z ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    have hπ : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) :=
      Real.rpow_pos_of_pos Real.two_pi_pos _
    have hd₀ : 0 < S₀.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hS₀.det_pos _
    have hd : 0 < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hS.det_pos _
    rw [mul_div_mul_comm, mul_div_mul_left _ _ hπ.ne',
      Real.log_mul (div_pos hd₀ hd).ne' (div_pos (Real.exp_pos _) (Real.exp_pos _)).ne',
      Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]; ring
  rw [heq]
  exact (memLp_const _).add
    (((hquad_mem m₀ S₀⁻¹).const_mul _).add ((hquad_mem m S⁻¹).const_mul _))

/-- **Whittle frequency-domain specialization of Theorems 8.19–8.20**: links `whittleKLBall`,
`whittleSemiHellingerDist`, `whittleFreqLaw`, and `densityPosterior` on `jointTruncPrior`. -/
theorem tendsto_whittleJointPosterior_of_sieve_covers {r : ℕ}
    (X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ)
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) [IsFiniteMeasure πθ]
    (α β : ℝ → ℝ) (p : ℕ → ℝ) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (τ₁ : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin r) × SpecFun) (hq₀ : ∀ ω : SpecDom, 0 < q₀.2 ω)
    (A : ℕ → Set (EuclideanSpace ℝ (Fin r) × SpecFun))
    (ε barε : ℕ → ℝ) (S : ℕ → Finset (EuclideanSpace ℝ (Fin r) × SpecFun))
    (hA_m : ∀ᶠ n in atTop, MeasurableSet (A n))
    (hA_pos : ∀ᶠ n in atTop, ∀ q ∈ A n, ∀ j : Fin n, 0 < q.2 (whittleFreq n j))
    (hB_m : ∀ᶠ n in atTop, MeasurableSet
      (whittleKLBall (X n) (Set.univ ×ˢ specGridLowerSet n τ₀) q₀ (barε n)))
    (hε_nn : ∀ᶠ n in atTop, 0 ≤ ε n)
    (hbar_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * barε n ^ 2)
    (hB_mass_pos : ∀ᶠ n in atTop, 0 < (jointTruncPrior πθ α β p τ₀ τ₁).real
      (whittleKLBall (X n) (Set.univ ×ˢ specGridLowerSet n τ₀) q₀ (barε n)))
    (hS_pos : ∀ᶠ n in atTop, ∀ q₁ ∈ S n, ∀ j : Fin n, 0 < q₁.2 (whittleFreq n j))
    (hcover : ∀ᶠ n in atTop, ∀ q ∈ A n, ε n ≤ whittleSemiHellingerDist (X n) q₀ q →
      ∃ q₁ ∈ S n, whittleSemiHellingerDist (X n) q q₁ ≤ ε n / 25)
    (hbar_div : Tendsto (fun n : ℕ ↦ ((n : ℝ) * barε n ^ 2)⁻¹) atTop (𝓝 0))
    (hTypeI : Tendsto (fun n : ℕ ↦
      ((S n).card : ℝ) * Real.exp (-(36 / 625) * (n : ℝ) * ε n ^ 2)) atTop (𝓝 0))
    (hTypeII : Tendsto (fun n : ℕ ↦
      ((jointTruncPrior πθ α β p τ₀ τ₁).real
        (whittleKLBall (X n) (Set.univ ×ˢ specGridLowerSet n τ₀) q₀ (barε n)))⁻¹ *
      Real.exp (2 * (n : ℝ) * barε n ^ 2) *
      ((jointTruncPrior πθ α β p τ₀ τ₁).real Set.univ *
        Real.exp (-(36 / 625) * (n : ℝ) * ε n ^ 2))) atTop (𝓝 0))
    (hTail : Tendsto (fun n : ℕ ↦
      ((jointTruncPrior πθ α β p τ₀ τ₁).real
        (whittleKLBall (X n) (Set.univ ×ˢ specGridLowerSet n τ₀) q₀ (barε n)))⁻¹ *
      Real.exp (2 * (n : ℝ) * barε n ^ 2) *
      (jointTruncPrior πθ α β p τ₀ τ₁).real (A n)ᶜ) atTop (𝓝 0)) :
    let π := jointTruncPrior πθ α β p τ₀ τ₁
    Tendsto (fun n : ℕ ↦
      ∫ w, (densityPosterior π (fun q ↦ prodDensity n (whittleCoordModel (X n)) q w)).real
        {q | ε n ≤ whittleSemiHellingerDist (X n) q₀ q}
        ∂whittleFreqLaw (X n) q₀.1 q₀.2) atTop (𝓝 0) ∧
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦
      (whittleFreqLaw (X n) q₀.1 q₀.2).real {w | δ ≤
        (densityPosterior π (fun q ↦ prodDensity n (whittleCoordModel (X n)) q w)).real
          {q | ε n ≤ whittleSemiHellingerDist (X n) q₀ q}}) atTop (𝓝 0) := by
  intro π
  have : IsFiniteMeasure (truncBernsteinGammaPrior α β p τ₀ τ₁) := by
    rw [truncBernsteinGammaPrior_def]; infer_instance
  have : IsFiniteMeasure π := by dsimp [π]; rw [jointTruncPrior_def]; infer_instance
  let B : ℕ → Set (EuclideanSpace ℝ (Fin r) × SpecFun) :=
    fun n ↦ whittleKLBall (X n) (Set.univ ×ˢ specGridLowerSet n τ₀) q₀ (barε n)
  have hlaw_eq : ∀ n, prodLaw n (whittleCoordModel (X n)) q₀ = whittleFreqLaw (X n) q₀.1 q₀.2 :=
    fun n ↦ prodLaw_whittleCoordModel_eq_whittleFreqLaw (X n) fun j ↦ hq₀ (whittleFreq n j)
  have hB_grid : ∀ n, ∀ q ∈ B n, ∀ j : Fin n, 0 < q.2 (whittleFreq n j) := fun n q hq j ↦
    lt_of_lt_of_le hτ₀ (mem_specGridLowerSet_iff.mp (mem_whittleKLBall_iff.mp hq).1.2 j)
  have hlog_eq : ∀ n, ∀ q ∈ B n,
      (fun z ↦ Real.log (prodDensity n (whittleCoordModel (X n)) q₀ z /
        prodDensity n (whittleCoordModel (X n)) q z)) =
      fun z ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        ((freqDesign (X n)).toEuclideanLin q₀.1) (whittleDiag n q₀.2) z /
      TauCeti.Probability.multivariateGaussianPDFReal
        ((freqDesign (X n)).toEuclideanLin q.1) (whittleDiag n q.2) z) := fun n q hq ↦
    funext fun z ↦ by
      rw [prodDensity_whittleCoordModel_eq_multivariateGaussianPDFReal (X n)
          (fun _ ↦ (hq₀ _).le) z,
        prodDensity_whittleCoordModel_eq_multivariateGaussianPDFReal (X n)
          (fun j ↦ (hB_grid n q hq j).le) z]
  have hn_pos_of : ∀ {n : ℕ}, 0 < (n : ℝ) * barε n ^ 2 → (0 : ℝ) < n := fun {n} hbn ↦ by
    rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) n) with h0 | hp
    · rw [← h0, zero_mul] at hbn; exact (lt_irrefl _ hbn).elim
    · exact hp
  have hres := tendsto_densityPosterior_of_sieve_covers
    (fun n ↦ whittleCoordModel (X n)) q₀ (fun _ ↦ π) A B ε barε S
    (fun n ↦ measurable_whittleCoordModel_uncurry (X n))
    (Eventually.of_forall fun n ↦ isCoordPDF_whittleCoordModel (X n) fun _ ↦ hq₀ _)
    (Eventually.of_forall fun n ↦ by
      rw [ae_iff]
      exact measure_mono_null (t := (Set.univ ×ˢ specGridLowerSet n τ₀)ᶜ)
        (fun q hq hmem ↦ hq (isCoordPDF_whittleCoordModel (X n) fun j ↦
          lt_of_lt_of_le hτ₀ (mem_specGridLowerSet_iff.mp hmem.2 j)))
        (jointTruncPrior_compl_specGridLowerSet_eq_zero n πθ α β p τ₀ τ₁))
    hA_m (hA_pos.mono fun n hn q hq ↦ isCoordPDF_whittleCoordModel (X n) (hn q hq))
    hB_m (Eventually.of_forall fun n q hq ↦ isCoordPDF_whittleCoordModel (X n) (hB_grid n q hq))
    (Eventually.of_forall fun n q hq ↦ ae_of_all _ fun z ↦ by
      rw [prodDensity_whittleCoordModel_eq_multivariateGaussianPDFReal (X n)
        (fun j ↦ (hB_grid n q hq j).le) z]
      refine TauCeti.Probability.multivariateGaussianPDFReal_pos ?_ _ _
      rw [whittleDiag_def, Matrix.det_diagonal]
      exact Finset.prod_pos fun j _ ↦ mul_pos Real.two_pi_pos (hB_grid n q hq j))
    (Eventually.of_forall fun n q hq ↦ by
      rw [hlaw_eq n, hlog_eq n q hq, whittleFreqLaw_def]
      refine memLp_two_log_div_multivariateGaussianPDFReal _ _ ?_ ?_ <;>
        rw [whittleDiag_def, Matrix.posDef_diagonal_iff]
      · exact fun _ ↦ mul_pos Real.two_pi_pos (hq₀ _)
      · exact fun j ↦ mul_pos Real.two_pi_pos (hB_grid n q hq j))
    (hbar_pos.mono fun n hbn q hq ↦ by
      have hn := hn_pos_of hbn; rw [hlaw_eq n, hlog_eq n q hq]
      have hkl := (mem_whittleKLBall_iff.mp hq).2.1; rw [whittleKLDensity_def] at hkl
      have := mul_le_mul_of_nonneg_left hkl.le hn.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at this)
    (hbar_pos.mono fun n hbn q hq ↦ by
      have hn := hn_pos_of hbn; rw [hlaw_eq n, hlog_eq n q hq]
      have hvar := (mem_whittleKLBall_iff.mp hq).2.2; rw [whittleKLVar_def] at hvar
      have := mul_le_mul_of_nonneg_left hvar.le hn.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at this)
    (Eventually.of_forall fun n ↦ by
      simp_rw [avgHellingerDist_whittleCoordModel]
      exact measurableSet_le measurable_const
        (measurable_whittleSemiHellingerDist_right (X n) q₀))
    hε_nn hbar_pos hB_mass_pos
    (hS_pos.mono fun n hn q₁ hq₁ ↦ isCoordPDF_whittleCoordModel (X n) (hn q₁ hq₁))
    (hcover.mono fun n hcov q hq hsep ↦ by
      simp_rw [avgHellingerDist_whittleCoordModel] at hsep ⊢; exact hcov q hq hsep)
    hbar_div hTypeI hTypeII hTail
  simpa only [hlaw_eq, avgHellingerDist_whittleCoordModel] using hres

end Papers.arxiv_2409_16207
