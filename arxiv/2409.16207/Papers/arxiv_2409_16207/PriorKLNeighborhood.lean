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

public import Papers.arxiv_2409_16207.PriorBernstein

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2409_16207.DesignSpectral
import Papers.arxiv_2409_16207.GaussianKLBounds

/-!
# KL-Type Neighborhood Prior Mass Lower Bounds and Truncation Errata Counterexample

This module proves the Kullback–Leibler neighborhood prior-mass lower bounds on the growing joint
sieve and the ambient truncated parameter space (`\label{lemma:prior:neighb}`,
`\label{eq:priorMassThetaF}`), together with the source-errata counterexample showing that
`max_ω f₀(ω) < τ₁` alone does not guarantee `f₀ ∈ 𝒞_{τ₀,τ₁}` or zero `‖·‖_L`-distance to
`𝒞_{τ₀,τ₁}`, in Claudia Kirch, Alexander Meier, Renate Meyer, and Yifu Tang, *"Asymptotic
considerations in a Bayesian linear model with nonparametrically modelled time series
innovations"* (`arXiv:2409.16207v1`), proved under standard Lean axioms.

## Main declarations

- `eventually_prior_whittleKLBall_bvmJointSieve_ge`, `eventually_prior_whittleKLBall_ge`:
  KL-type neighborhood prior mass lower bounds on `bvmJointSieve` and `Set.univ ×ˢ specTruncSet`.
- `exists_spectralModel_max_lt_tau_one_not_mem_specTruncSet`:
  concrete `C^∞` counterexample with `τ₀ < f₀(ω) < τ₁` and `inf_{f ∈ 𝒞_{τ₀,τ₁}} ‖f - f₀‖_L ≥ 1/4`.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`):
  `\label{lemma:prior:neighb}` & `\label{eq:priorMassThetaF}` (L805–869, L892).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. KL-Type Neighborhood Prior Mass Lower Bounds -/

section KLPriorMass

private lemma norm_freqDesign_toEuclideanLin_le {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) : ‖(freqDesign X).toEuclideanLin v‖ ≤ ‖X‖ * ‖v‖ := by
  have heq : (freqDesign X).toEuclideanLin v = freqObs (X.toEuclideanLin v) := by
    rw [freqObs_apply, freqDesign_def, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply]
  rw [heq, norm_freqObs]
  simpa only [Matrix.l2_opNorm_def] using
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) X).le_opNorm v

private lemma exists_theta_prior_ball_lower_bound {r : ℕ} [NeZero r]
    {πθ : Measure (EuclideanSpace ℝ (Fin r))} {θ₀ : EuclideanSpace ℝ (Fin r)}
    (hθ : IsThetaPriorAssump πθ θ₀) :
    ∃ (δ₀ cθ : ℝ), 0 < δ₀ ∧ 0 < cθ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → cθ * δ ^ r ≤ πθ.real (Metric.closedBall θ₀ δ) := by
  obtain ⟨_, _, g, _, U, _, _, _, hπθ, hU_open, hθ₀U, hg_cont, hg_pos⟩ :=
    isThetaPriorAssump_def πθ θ₀ ▸ hθ
  obtain ⟨ε₀, hε₀, hball_sub⟩ := Metric.isOpen_iff.mp hU_open θ₀ hθ₀U
  obtain ⟨δ₁, hδ₁, hclose⟩ :=
    (Metric.continuousOn_iff.mp hg_cont θ₀ hθ₀U) (g θ₀ / 2) (half_pos (hg_pos θ₀ hθ₀U))
  set δ₀ : ℝ := min (ε₀ / 2) (δ₁ / 2)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (NeZero.pos r)
  set η : ℝ := 1 / Real.sqrt (r : ℝ); set cθ : ℝ := (g θ₀ / 2) * (2 * η) ^ r
  refine ⟨δ₀, cθ, lt_min (half_pos hε₀) (half_pos hδ₁),
    mul_pos (half_pos (hg_pos θ₀ hθ₀U)) (pow_pos (by positivity) r), fun δ hδ hδ_le ↦ ?_⟩
  set s := δ * η
  set Q : Set (EuclideanSpace ℝ (Fin r)) :=
    WithLp.ofLp ⁻¹' Set.Icc (fun i ↦ θ₀ i - s) (fun i ↦ θ₀ i + s)
  have hQ_sub : Q ⊆ Metric.closedBall θ₀ δ := fun θ hθQ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hδ.le,
      EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin r, ‖(θ - θ₀) i‖ ^ 2
        ≤ ∑ _i : Fin r, s ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : |θ i - θ₀ i| ≤ s :=
            abs_le.mpr ⟨by linarith [(hθQ.1 i)], by linarith [(hθQ.2 i)]⟩
          simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using
            pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (r : ℝ) * (δ * η) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = δ ^ 2 := by dsimp [η]; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hr_pos.le]; field_simp
  have hQ_sub_U : Q ⊆ U := hQ_sub.trans <| (Metric.closedBall_subset_ball
    (hδ_le.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)))).trans hball_sub
  have hg_lo : ∀ θ ∈ Q, g θ₀ / 2 ≤ g θ := fun θ hθQ ↦ by
    have hd := hclose θ (hQ_sub_U hθQ) ((hQ_sub hθQ).trans_lt
      (hδ_le.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁))))
    rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
  have hQ_meas : MeasurableSet Q :=
    measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin r)).measurable
  have hvol_Q : (volume : Measure (EuclideanSpace ℝ (Fin r))) Q = ENNReal.ofReal ((2 * s) ^ r) := by
    rw [show Q = WithLp.ofLp ⁻¹' Set.Icc (fun i ↦ θ₀ i - s) (fun i ↦ θ₀ i + s) by rfl,
      (PiLp.volume_preserving_ofLp (Fin r)).measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi]
    have hterm : ∀ i : Fin r, ENNReal.ofReal ((θ₀ i + s) - (θ₀ i - s)) = ENNReal.ofReal (2 * s) :=
      fun _ ↦ by congr 1; ring
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity)]
  have hQ_mass : cθ * δ ^ r ≤ πθ.real Q := by
    rw [measureReal_def, hπθ, withDensity_apply _ hQ_meas]
    have hmono : ∫⁻ _θ in Q, ENNReal.ofReal (g θ₀ / 2) ∂volume ≤
        ∫⁻ θ in Q, ENNReal.ofReal (g θ) ∂volume :=
      setLIntegral_mono' hQ_meas fun θ hθQ ↦ ENNReal.ofReal_le_ofReal (hg_lo θ hθQ)
    rw [setLIntegral_const, hvol_Q, ← ENNReal.ofReal_mul (half_pos (hg_pos θ₀ hθ₀U)).le,
      show (g θ₀ / 2) * (2 * s) ^ r = cθ * δ ^ r by dsimp [cθ, s]; rw [mul_assoc, mul_pow]; ring]
      at hmono
    have hfin : (volume.withDensity (fun θ ↦ ENNReal.ofReal (g θ))) Q ≠ ∞ :=
      hπθ ▸ measure_ne_top πθ Q
    rw [withDensity_apply _ hQ_meas] at hfin
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hmono
  exact hQ_mass.trans (measureReal_mono hQ_sub)

private lemma gammaMeasure_Icc_lower_bound {g₀ g₁ τ₁ : ℝ} (hg₀ : 0 < g₀) (hg₀₁ : g₀ ≤ g₁)
    (hτ₁ : 0 < τ₁) :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ (k : ℕ) (w δ : ℝ),
      2 ≤ k → g₁ * Real.pi ≤ (k : ℝ) → 0 ≤ w → w ≤ τ₁ / (k : ℝ) → 0 < δ → δ ≤ 1 / (k : ℝ) →
      ∀ a_j : ℝ, g₀ * (Real.pi / (k : ℝ)) ≤ a_j → a_j ≤ g₁ * (Real.pi / (k : ℝ)) →
      C_g * δ / (k : ℝ) ≤ (gammaMeasure a_j g₁).real (Set.Icc (w - δ) (w + δ)) := by
  have hg₁ : 0 < g₁ := hg₀.trans_le hg₀₁
  obtain ⟨x_max, hx_mem, hx_max⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_isMaxOn
    ⟨1, le_rfl, one_le_two⟩ (Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun _ hx ↦
      Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one hx.1))
  set G_max : ℝ := Real.Gamma x_max
  have hG_pos : 0 < G_max := Real.Gamma_pos_of_pos (lt_of_lt_of_le zero_lt_one hx_mem.1)
  set rpow_min : ℝ := min 1 ((τ₁ + 1) ^ (-1 : ℝ))
  have hrpow_pos : 0 < rpow_min := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  set C_g : ℝ := (1 / 2) * ((min 1 g₁) * (g₀ * Real.pi) / G_max * rpow_min *
    Real.exp (-(g₁ * (τ₁ + 1))))
  refine ⟨C_g, by positivity, fun k w δ hk hk_pi hw₀ hw_hi hδ₀ hδ_hi a_j ha_lo ha_hi ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have ha_pos : 0 < a_j := lt_of_lt_of_le (by positivity) ha_lo
  have ha_le1 : a_j ≤ 1 := ha_hi.trans (by rw [mul_div_assoc', div_le_one hk_pos]; exact hk_pi)
  have hGamma_a : Real.Gamma a_j ≤ G_max / a_j := by
    have h1 : Real.Gamma (a_j + 1) ≤ G_max := hx_max ⟨by linarith, by linarith⟩
    rw [Real.Gamma_add_one ha_pos.ne'] at h1; exact (le_div_iff₀ ha_pos).mpr (by linarith)
  set u : ℝ := max 0 (w - δ); set v : ℝ := w + δ
  have huv : u < v := max_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hlen : δ / 2 ≤ (v - u) / 2 := by
    dsimp [u, v]; rcases le_or_gt (w - δ) 0 with h | h <;>
      [rw [max_eq_left h]; rw [max_eq_right h.le]] <;> linarith
  have hv_le : v ≤ τ₁ + 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have h1 : w ≤ τ₁ := hw_hi.trans (div_le_self hτ₁.le hk1)
    have h2 : δ ≤ 1 := hδ_hi.trans ((div_le_one hk_pos).mpr hk1)
    dsimp [v]; linarith
  have hpow_min : rpow_min ≤ min (((u + v) / 2) ^ (a_j - 1)) (v ^ (a_j - 1)) := by
    have hle_exp : a_j - 1 ≤ 0 := sub_nonpos.mpr ha_le1
    have hv_pow : v ^ (a_j - 1) ≤ ((u + v) / 2) ^ (a_j - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [le_max_left (0 : ℝ) (w - δ)]) (by linarith [huv.le])
        hle_exp
    rw [min_eq_right hv_pow]; rcases le_or_gt v 1 with hv1 | hv1
    · exact (min_le_left _ _).trans
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) hv1 hle_exp)
    · exact (min_le_right _ _).trans ((Real.rpow_le_rpow_of_nonpos (by linarith) hv_le
        (by norm_num)).trans (Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith)))
  have hg1_pow : min 1 g₁ ≤ g₁ ^ a_j := by
    rcases le_or_gt g₁ 1 with hg1_le | hg1_gt
    · exact (min_le_right _ _).trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hg₁ hg1_le ha_le1)
    · exact (min_le_left _ _).trans (Real.one_le_rpow hg1_gt.le ha_pos.le)
  have hcoef : (min 1 g₁) * (g₀ * Real.pi / (k : ℝ)) / G_max ≤ g₁ ^ a_j / Real.Gamma a_j := by
    have hga_pos : 0 < Real.Gamma a_j := Real.Gamma_pos_of_pos ha_pos
    have haG : a_j / G_max ≤ (Real.Gamma a_j)⁻¹ := by
      have h1' : a_j * Real.Gamma a_j ≤ G_max := by linarith [(le_div_iff₀ ha_pos).mp hGamma_a]
      rw [div_le_iff₀ hG_pos, mul_comm]; exact (le_mul_inv_iff₀ hga_pos).mpr h1'
    have h_aj : g₀ * Real.pi / (k : ℝ) ≤ a_j :=
      (mul_div_assoc' g₀ Real.pi (k : ℝ)).symm.trans_le ha_lo
    exact (div_le_div_of_nonneg_right (mul_le_mul hg1_pow h_aj (by positivity)
      (Real.rpow_nonneg hg₁.le _)) hG_pos.le).trans (by
      rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left haG
        (Real.rpow_nonneg hg₁.le _)).trans_eq (div_eq_mul_inv _ _).symm)
  let : IsProbabilityMeasure (gammaMeasure a_j g₁) := isProbabilityMeasure_gammaMeasure ha_pos hg₁
  have hgm := (gammaMeasure_Icc_ge ha_pos hg₁ (le_max_left 0 (w - δ)) huv).trans
    (measureReal_mono (s₁ := Set.Icc u v) (s₂ := Set.Icc (w - δ) (w + δ))
      fun x hx ↦ ⟨(le_max_right 0 (w - δ)).trans hx.1, hx.2⟩)
  have hinner : (min 1 g₁) * (g₀ * Real.pi / (k : ℝ)) / G_max * rpow_min *
      Real.exp (-(g₁ * (τ₁ + 1))) ≤ g₁ ^ a_j / Real.Gamma a_j *
      min (((u + v) / 2) ^ (a_j - 1)) (v ^ (a_j - 1)) * Real.exp (-(g₁ * v)) :=
    mul_le_mul (mul_le_mul hcoef hpow_min hrpow_pos.le (by positivity))
      (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hv_le hg₁.le]))
      (Real.exp_pos _).le (by positivity)
  exact ((mul_le_mul hlen hinner (by positivity) (by positivity)).trans_eq'
    (by dsimp [C_g]; ring)).trans hgm

private lemma rpow_prod_eq_rpow_one_sub_two_s {s : ℝ} {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * ((n : ℝ) ^ (-s)) ^ 2 = (n : ℝ) ^ (1 - 2 * s) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← Real.rpow_natCast ((n : ℝ) ^ (-s)) 2, ← Real.rpow_mul hnR.le]
  nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hnR]; congr 1; ring

private lemma floor_rpow_div_log_tendsto {s κ : ℝ} (h2s : 2 * s < 1) (hκ : 0 < κ) :
    Tendsto (fun n : ℕ ↦ (⌊κ * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)⌋₊ : ℝ))
      atTop atTop := by
  have h1 : 0 < 1 - 2 * s := by linarith
  have hdiv := ((isLittleO_log_rpow_atTop (half_pos h1)).comp_tendsto
    tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero
  have heq : (fun n : ℕ ↦ κ * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ κ * (n : ℝ) ^ ((1 - 2 * s) / 2) *
        (Real.log (n : ℝ) / (n : ℝ) ^ ((1 - 2 * s) / 2))⁻¹ :=
    (eventually_gt_atTop 1).mono fun n _ ↦ by
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have hmul : (n : ℝ) ^ (1 - 2 * s) =
          (n : ℝ) ^ ((1 - 2 * s) / 2) * (n : ℝ) ^ ((1 - 2 * s) / 2) := by
        rw [← Real.rpow_add hn0]; congr 1; ring
      dsimp only; rw [inv_div, hmul]; ring
  have hk_tend : Tendsto (fun n : ℕ ↦ κ * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)) atTop atTop :=
    Tendsto.congr' heq.symm <| (Tendsto.const_mul_atTop hκ ((tendsto_rpow_atTop
      (half_pos h1)).comp tendsto_natCast_atTop_atTop)).atTop_mul_atTop₀ <|
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hdiv,
        (eventually_gt_atTop 1).mono fun n hn ↦
          Set.mem_Ioi.mpr (div_pos (Real.log_pos (by exact_mod_cast hn)) (by positivity))⟩)
  exact tendsto_atTop_mono' atTop (Eventually.of_forall fun n ↦
    by linarith [Nat.lt_floor_add_one (κ * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ))])
    (hk_tend.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))

private lemma eventually_theta_ball_kl_bounds {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} {θ₀ : EuclideanSpace ℝ (Fin r)}
    {πθ : Measure (EuclideanSpace ℝ (Fin r))}
    (hX : IsDesignMatrixAssump X) (hθ : IsThetaPriorAssump πθ θ₀)
    {s ρ ρ₁ cb : ℝ} (hs₀ : 0 < s) (h2s : 2 * s < 1)
    (hρ : 0 < ρ) (hρ₁ : 0 < ρ₁) (hcb : 0 < cb) :
    let ε : ℕ → ℝ := fun n ↦ ρ * (n : ℝ) ^ (-s)
    let δ_θ : ℕ → ℝ := fun n ↦ cb * ε n * Real.sqrt (n : ℝ) / max 1 ‖X n‖
    let R_n : ℕ → ℝ := fun n ↦ Real.exp (ρ₁ * (n : ℝ) * (ε n) ^ 2)
    ∀ᶠ n : ℕ in atTop,
      ‖θ₀‖ + δ_θ n < R_n n ∧
      Real.exp (-1 * (n : ℝ) * (ε n) ^ 2) ≤ πθ.real (Metric.closedBall θ₀ (δ_θ n)) ∧
      (∀ θ ∈ Metric.closedBall θ₀ (δ_θ n),
        (n : ℝ)⁻¹ * ‖(freqDesign (X n)).toEuclideanLin (θ - θ₀)‖ ^ 2 ≤ (cb * ε n) ^ 2) := by
  intro ε δ_θ R_n; have h1s : 0 < 1 - 2 * s := by linarith
  obtain ⟨δθ₀, cθ, hδθ₀, hcθ, hθ_ball⟩ := exists_theta_prior_ball_lower_bound hθ
  have hε_pos : ∀ᶠ n : ℕ in atTop, 0 < ε n := (eventually_gt_atTop 0).mono fun n hn ↦
    mul_pos hρ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_const_nhds (x := ρ)).mul
      ((tendsto_rpow_neg_atTop hs₀).comp tendsto_natCast_atTop_atTop)
  obtain ⟨c_d, hc_d, hX_lb⟩ : ∃ c_d : ℝ, 0 < c_d ∧
      ∀ᶠ n : ℕ in atTop, c_d * Real.sqrt (n : ℝ) ≤ ‖X n‖ := by
    obtain ⟨c_l, _, hc_l, _, hbd⟩ := isDesignMatrixAssump_iff_eventually_bounds.mp hX
    refine ⟨Real.sqrt c_l, Real.sqrt_pos.mpr hc_l, hbd.mono fun n hn ↦ ?_⟩
    have hsq : ‖X n‖ ^ 2 = (isHermitian_gram (X n)).maxEigenvalue := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.IsHermitian.maxEigenvalue_def] using
        Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self (X n)
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) <| by
      rw [mul_pow, Real.sq_sqrt hc_l.le, Real.sq_sqrt (Nat.cast_nonneg n), hsq]
      exact hn.2.2.2.1.trans (isHermitian_gram (X n)).minEigenvalue_le_maxEigenvalue
  have hθ_small : ∀ᶠ n : ℕ in atTop, δ_θ n ≤ δθ₀ := by
    have h_up : ∀ᶠ n : ℕ in atTop, δ_θ n ≤ (cb / c_d) * ε n := by
      filter_upwards [hX_lb, eventually_gt_atTop 0, hε_pos] with n hlb _ _
      have hsr : Real.sqrt (n : ℝ) ≠ 0 := by positivity
      calc cb * ε n * Real.sqrt (n : ℝ) / max 1 ‖X n‖
          ≤ cb * ε n * Real.sqrt (n : ℝ) / (c_d * Real.sqrt (n : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (hlb.trans (le_max_right _ _))
        _ = (cb / c_d) * ε n := by field_simp
    exact (h_up.and ((by simpa using tendsto_const_nhds.mul hε_tend :
        Tendsto (fun n ↦ (cb / c_d) * ε n) atTop (𝓝 0)).eventually (Iic_mem_nhds hδθ₀))).mono
      fun _ h ↦ h.1.trans h.2
  have hθ_norm_bd : ∀ᶠ n : ℕ in atTop, ‖θ₀‖ + δ_θ n < R_n n := by
    have hbig : (fun n : ℕ ↦ Real.log (‖θ₀‖ + cb * ρ * (n : ℝ) ^ (1 / 2 : ℝ) + 1)) =O[atTop]
        fun n : ℕ ↦ Real.log (n : ℝ) :=
      Asymptotics.IsBigO.of_bound (Real.log (‖θ₀‖ + cb * ρ + 1) + 2) <| by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1),
          eventually_gt_atTop 0] with n hexpn hn0
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := (Real.one_lt_exp_iff.mpr one_pos).le.trans hexpn
        have hlog_n : 1 ≤ Real.log (n : ℝ) := by
          simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexpn
        have hsr : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
        have hle : ‖θ₀‖ + cb * ρ * (n : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ (‖θ₀‖ + cb * ρ + 1) * (n : ℝ) := by
          have : 0 ≤ cb * ρ := mul_nonneg hcb.le hρ.le; nlinarith [norm_nonneg θ₀]
        have hlg := (Real.log_le_log (by positivity) hle).trans_eq
          (Real.log_mul (by positivity) hnR.ne')
        have hlgc : 0 ≤ Real.log (‖θ₀‖ + cb * ρ + 1) :=
          Real.log_nonneg (by linarith [norm_nonneg θ₀, mul_nonneg hcb.le hρ.le])
        rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_left (by positivity))),
          Real.norm_of_nonneg (zero_le_one.trans hlog_n)]; nlinarith
    have hlog_n := hbig.trans_isLittleO ((isLittleO_log_rpow_atTop h1s).comp_tendsto
      tendsto_natCast_atTop_atTop)
    filter_upwards [hlog_n.bound (by positivity : 0 < ρ₁ * ρ ^ 2), eventually_gt_atTop 0,
      hε_pos] with n hn hn0 _
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hsr : (n : ℝ) ^ (-s) * Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact mul_le_of_le_one_left (Real.rpow_nonneg hnR.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn0) (by linarith))
    have hδ_le : δ_θ n ≤ cb * ρ * (n : ℝ) ^ (1 / 2 : ℝ) :=
      ((div_le_self (by positivity) (le_max_left 1 ‖X n‖)).trans_eq (by
        dsimp [δ_θ, ε]; ring)).trans (mul_le_mul_of_nonneg_left hsr (by positivity))
    have hexp_eq : ρ₁ * (n : ℝ) * (ε n) ^ 2 = ρ₁ * ρ ^ 2 * (n : ℝ) ^ (1 - 2 * s) := by
      dsimp [ε]; rw [mul_pow, ← rpow_prod_eq_rpow_one_sub_two_s (s := s) hn0]; ring
    rw [Real.norm_eq_abs, show ‖((fun x : ℝ ↦ x ^ (1 - 2 * s)) ∘ Nat.cast) n‖ =
      (n : ℝ) ^ (1 - 2 * s) from Real.norm_of_nonneg (Real.rpow_nonneg hnR.le _)] at hn
    have hexp_ge : ‖θ₀‖ + cb * ρ * (n : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ R_n n := by
      dsimp [R_n]; rw [hexp_eq]
      exact (Real.exp_log (by positivity)).symm.trans_le
        (Real.exp_le_exp.mpr ((le_abs_self _).trans hn))
    linarith
  have hθ_prob_lb : ∀ᶠ n : ℕ in atTop,
      Real.exp (-1 * (n : ℝ) * (ε n) ^ 2) ≤ πθ.real (Metric.closedBall θ₀ (δ_θ n)) := by
    have hlog_X : (fun n : ℕ ↦ Real.log (max 1 ‖X n‖)) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (1 - 2 * s) := by
      have hpos : ∀ᶠ n : ℕ in atTop, 1 ≤ ‖X n‖ :=
        (hX_lb.and ((Filter.Tendsto.const_mul_atTop hc_d
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop
            1)).mono fun _ h ↦ h.2.trans h.1
      exact (isLittleO_log_opNorm_design_rpow hX h2s).congr'
        (hpos.mono fun n hn ↦ by dsimp only; rw [max_eq_right hn])
        (Eventually.of_forall fun _ ↦ rfl)
    have hlog_n := (isLittleO_log_rpow_atTop h1s).comp_tendsto tendsto_natCast_atTop_atTop
    have hsum : (fun n : ℕ ↦ (-Real.log cθ - (r : ℝ) * Real.log (cb * ρ)) +
        ((r : ℝ) * (s - 1 / 2) * Real.log (n : ℝ) + (r : ℝ) * Real.log (max 1 ‖X n‖))) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (1 - 2 * s) :=
      ((Asymptotics.isLittleO_const_id_atTop _).comp_tendsto
        ((tendsto_rpow_atTop h1s).comp tendsto_natCast_atTop_atTop)).add
        ((hlog_n.const_mul_left ((r : ℝ) * (s - 1 / 2))).add (hlog_X.const_mul_left (r : ℝ)))
    have hlog_u : (fun n : ℕ ↦ Real.log ((cθ * (δ_θ n) ^ r)⁻¹)) =o[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (1 - 2 * s) := by
      refine hsum.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [eventually_gt_atTop 0, hε_pos] with n hn0 _
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
      have hmax_pos : 0 < max 1 ‖X n‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hδ_pos : 0 < δ_θ n := by dsimp [δ_θ]; positivity
      have h_eq : δ_θ n = (cb * ρ) * ((n : ℝ) ^ (-s) * (n : ℝ) ^ (1 / 2 : ℝ)) / max 1 ‖X n‖ := by
        dsimp [δ_θ, ε]; rw [Real.sqrt_eq_rpow]; ring
      have h_prod : Real.log ((cb * ρ) * ((n : ℝ) ^ (-s) * (n : ℝ) ^ (1 / 2 : ℝ))) =
          Real.log (cb * ρ) + ((-s) * Real.log (n : ℝ) + (1 / 2 : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.log_mul (mul_pos hcb hρ).ne' (by positivity),
          Real.log_mul (Real.rpow_pos_of_pos hnR _).ne' (Real.rpow_pos_of_pos hnR _).ne',
          Real.log_rpow hnR, Real.log_rpow hnR]
      rw [Real.log_inv, Real.log_mul hcθ.ne' (pow_pos hδ_pos r).ne', Real.log_pow, h_eq,
        Real.log_div (by positivity) hmax_pos.ne', h_prod]; ring
    filter_upwards [hlog_u.bound (by positivity : 0 < ρ ^ 2), hθ_small, eventually_gt_atTop 0,
      hε_pos] with n hbd hδ_le hn0 _
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    have hδ_pos : 0 < δ_θ n := by dsimp [δ_θ]; positivity
    have hu_pos : 0 < (cθ * (δ_θ n) ^ r)⁻¹ := by positivity
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hnR.le _)] at hbd
    have hexp_eq : -1 * (n : ℝ) * (ε n) ^ 2 = -(ρ ^ 2 * (n : ℝ) ^ (1 - 2 * s)) := by
      dsimp [ε]; rw [mul_pow, ← rpow_prod_eq_rpow_one_sub_two_s (s := s) hn0]; ring
    have h_inv_le : Real.exp (-1 * (n : ℝ) * (ε n) ^ 2) ≤ ((cθ * (δ_θ n) ^ r)⁻¹)⁻¹ := by
      rw [hexp_eq, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hu_pos]
      exact (Real.exp_log hu_pos).symm.trans_le (Real.exp_le_exp.mpr ((le_abs_self _).trans hbd))
    exact (h_inv_le.trans_eq (inv_inv _)).trans (hθ_ball (δ_θ n) hδ_pos hδ_le)
  filter_upwards [hθ_norm_bd, hθ_prob_lb, eventually_gt_atTop 0, hε_pos] with n hR hlb hn0 _
  refine ⟨hR, hlb, fun θ hθ_mem ↦ ?_⟩
  have h1 : ‖(freqDesign (X n)).toEuclideanLin (θ - θ₀)‖ ≤ ‖X n‖ * δ_θ n :=
    (norm_freqDesign_toEuclideanLin_le (X n) (θ - θ₀)).trans (mul_le_mul_of_nonneg_left
      (by rwa [Metric.mem_closedBall, dist_eq_norm] at hθ_mem) (norm_nonneg _))
  have hX_le : ‖X n‖ / max 1 ‖X n‖ ≤ 1 :=
    (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr (le_max_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  calc (n : ℝ)⁻¹ * ‖(freqDesign (X n)).toEuclideanLin (θ - θ₀)‖ ^ 2
      ≤ (n : ℝ)⁻¹ * (‖X n‖ * δ_θ n) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by positivity)
    _ = (‖X n‖ / max 1 ‖X n‖) ^ 2 * (cb * ε n) ^ 2 := by
        have hmx : max 1 ‖X n‖ ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
        dsimp [δ_θ]; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
        field_simp [hn_pos.ne']
    _ ≤ (cb * ε n) ^ 2 :=
        mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hX_le)

private lemma eventually_k_n_app_small {a s ρ C_app cb κ_k : ℝ}
    (ha1 : 1 < a) (hs₁ : s < (a - 1) / (2 * a)) (hρ : 0 < ρ) (hC_app : 0 < C_app)
    (hcb : 0 < cb) (hκ_k : 0 < κ_k) :
    let k_n : ℕ → ℕ := fun n ↦ ⌊κ_k * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)⌋₊
    ∀ᶠ n : ℕ in atTop, C_app * (k_n n : ℝ) ^ (-(a - 1) / 2) ≤ cb * (ρ * (n : ℝ) ^ (-s)) / 2 := by
  intro k_n
  have h2s : 2 * s < 1 := by
    have : (a - 1) / (2 * a) < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
    linarith
  have hk_ge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ k_n n :=
    ((floor_rpow_div_log_tendsto h2s hκ_k).eventually_ge_atTop 2).mono fun _ hn ↦
      by exact_mod_cast hn
  have hgap : 0 < (1 - 2 * s) * (a - 1) / 2 - s := by
    have : (1 - 2 * s) * (a - 1) - 2 * s = 2 * a * ((a - 1) / (2 * a) - s) := by field_simp; ring
    linarith [mul_pos (by positivity : 0 < 2 * a) (sub_pos.mpr hs₁)]
  have hlo := (isLittleO_log_rpow_rpow_atTop ((a - 1) / 2) hgap).comp_tendsto
    tendsto_natCast_atTop_atTop
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      (κ_k / 2) * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ) ≤ (k_n n : ℝ) := by
    filter_upwards [hk_ge2] with n hn2
    have hlt := Nat.lt_floor_add_one (κ_k * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ))
    have hk2 : (2 : ℝ) ≤ (k_n n : ℝ) := by exact_mod_cast hn2
    linarith [show κ_k / 2 * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ) =
      (κ_k * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)) / 2 by ring]
  set C_rat : ℝ := 2 * C_app / (cb * ρ * (κ_k / 2) ^ ((a - 1) / 2))
  have hnonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ (C_app * (k_n n : ℝ) ^ (-(a - 1) / 2)) / (cb * (ρ * (n : ℝ) ^ (-s)) / 2) := by
    filter_upwards [hk_ge2, eventually_gt_atTop 0] with n hn2 _
    have hk0 : (0 : ℝ) < (k_n n : ℝ) := by exact_mod_cast (by omega : 0 < k_n n)
    positivity
  have hupper : ∀ᶠ n : ℕ in atTop,
      (C_app * (k_n n : ℝ) ^ (-(a - 1) / 2)) / (cb * (ρ * (n : ℝ) ^ (-s)) / 2) ≤
        C_rat * (Real.log (n : ℝ) ^ ((a - 1) / 2) /
          (n : ℝ) ^ ((1 - 2 * s) * (a - 1) / 2 - s)) := by
    filter_upwards [hev_lb, hk_ge2, eventually_gt_atTop 1] with n hlb _ hn1
    have hnR : (0 : ℝ) < (n : ℝ) := by positivity
    have hlg : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hpow_le := Real.rpow_le_rpow_of_nonpos
      (by positivity : 0 < (κ_k / 2) * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ))
      hlb (by linarith : -(a - 1) / 2 ≤ 0)
    have hcomb : ((κ_k / 2) * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)) ^ (-(a - 1) / 2) /
        (n : ℝ) ^ (-s) = (κ_k / 2) ^ (-((a - 1) / 2)) *
        (Real.log (n : ℝ) ^ ((a - 1) / 2) / (n : ℝ) ^ ((1 - 2 * s) * (a - 1) / 2 - s)) := by
      rw [Real.div_rpow (by positivity) hlg.le, Real.mul_rpow (by positivity) (by positivity),
        show -(a - 1) / 2 = -((a - 1) / 2) by ring, Real.rpow_neg hlg.le, div_inv_eq_mul,
        ← Real.rpow_mul hnR.le, div_eq_mul_inv, ← Real.rpow_neg hnR.le, neg_neg]
      have hexp : (n : ℝ) ^ ((1 - 2 * s) * -((a - 1) / 2)) * (n : ℝ) ^ s =
          (n : ℝ) ^ (-((1 - 2 * s) * (a - 1) / 2 - s)) := by
        rw [← Real.rpow_add hnR]; congr 1; ring
      rw [show (κ_k / 2) ^ (-((a - 1) / 2)) * (n : ℝ) ^ ((1 - 2 * s) * -((a - 1) / 2)) *
        Real.log (n : ℝ) ^ ((a - 1) / 2) * (n : ℝ) ^ s = (κ_k / 2) ^ (-((a - 1) / 2)) *
        (Real.log (n : ℝ) ^ ((a - 1) / 2) * ((n : ℝ) ^ ((1 - 2 * s) * -((a - 1) / 2)) *
        (n : ℝ) ^ s)) by ring, hexp, Real.rpow_neg hnR.le]; ring
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC_app.le)
      (by positivity)).trans_eq ?_
    rw [show C_app * ((κ_k / 2) * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)) ^ (-(a - 1) / 2) /
      (cb * (ρ * (n : ℝ) ^ (-s)) / 2) = (2 * C_app / (cb * ρ)) * (((κ_k / 2) *
      (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)) ^ (-(a - 1) / 2) / (n : ℝ) ^ (-s)) by ring,
      hcomb, show C_rat = (2 * C_app / (cb * ρ)) * (κ_k / 2) ^ (-((a - 1) / 2)) by
        dsimp [C_rat]; rw [Real.rpow_neg (by positivity)]; ring_nf]; ring
  have h_ratio := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.mul hlo.tendsto_div_nhds_zero) hnonneg hupper
  filter_upwards [h_ratio.eventually (Iio_mem_nhds zero_lt_one), eventually_gt_atTop 0] with n hn _
  exact ((div_lt_one (by positivity)).mp hn).le

private lemma spec_kantorovich_ball_pointwise_lb {f₀ : SpecFun}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ g₀ g₁ C_g A₁ κ₁ m₀ : ℝ}
    (hα : Measurable α) (hβ : Measurable β) (hg₀ : 0 < g₀) (hg₀₁ : g₀ ≤ g₁)
    (hbnd : ∀ᵐ x ∂specBaseMeasure, (g₀ ≤ α x ∧ α x ≤ g₁) ∧ (g₀ ≤ β x ∧ β x ≤ g₁))
    (hp : IsDegreePriorAssump p) (hp_nn : ∀ j, 0 ≤ p j) (hA₁ : 0 < A₁)
    (hp_bd : ∀ k : ℕ, 1 ≤ k → A₁ * Real.exp (-κ₁ * k * Real.log k) ≤ p k)
    (hτ₀ : 0 < τ₀) (hf₀_bdd : HasBoundedSpecSlope f₀) (hf₀_Icc : ∀ ω, τ₀ ≤ f₀ ω ∧ f₀ ω ≤ τ₁)
    (hm₀ : ∀ ω, m₀ ≤ f₀ ω) (hC_g : 0 < C_g)
    (hgamma_lb : ∀ (k : ℕ) (w δ : ℝ), 2 ≤ k → g₁ * Real.pi ≤ k → 0 ≤ w → w ≤ τ₁ / k →
      0 < δ → δ ≤ 1 / k → ∀ a_j, g₀ * (Real.pi / k) ≤ a_j → a_j ≤ g₁ * (Real.pi / k) →
      C_g * δ / k ≤ (gammaMeasure a_j g₁).real (Set.Icc (w - δ) (w + δ)))
    {k K : ℕ} {ε_c : ℝ} (hk2 : 2 ≤ k) (hkK : k ≤ K) (hk_pi : g₁ * Real.pi ≤ k)
    (hε_pos : 0 < ε_c) (happ : specLipNorm (kantorovichSpecCurve f₀ k - f₀) ≤ ε_c / 2)
    (hmin_c : ε_c ≤ min (m₀ - τ₀) (τ₁ - specLipNorm f₀)) (hε6 : ε_c ≤ 6) :
    let δ : ℝ := ε_c / (6 * (k : ℝ) ^ 3)
    Real.exp (-(specBaseMeasure.real Set.univ * g₁ * Real.log (g₁ / g₀))) * A₁ *
        (C_g * δ / (k : ℝ)) ^ k * Real.exp (-κ₁ * (k : ℝ) * Real.log (k : ℝ)) ≤
      (truncBernsteinGammaPrior α β p τ₀ τ₁).real
        {f ∈ bvmSpecSieve τ₀ τ₁ K |
          specLipNorm (f - f₀) ≤ ε_c ∧ ∀ ω : SpecDom, τ₀ ≤ f ω ∧ f ω ≤ τ₁} := by
  intro δ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_inv : δ ≤ 1 / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    calc δ = ε_c / (6 * (k : ℝ) ^ 2) / (k : ℝ) := by dsimp [δ]; ring
      _ ≤ 1 / (k : ℝ) := div_le_div_of_nonneg_right
        ((div_le_one (by positivity)).mpr (hε6.trans (by nlinarith))) hk_pos.le
  let w₀ : Fin k → ℝ := kantorovichWeights f₀ k
  let E_f : Set (Measure ℝ) :=
    {Φ : Measure ℝ | ∀ j : Fin k, |(Φ (bernsteinGridPart k j)).toReal - w₀ j| ≤ δ}
  let B_f : Set SpecFun := {f ∈ bvmSpecSieve τ₀ τ₁ K |
    specLipNorm (f - f₀) ≤ ε_c ∧ ∀ ω : SpecDom, τ₀ ≤ f ω ∧ f ω ≤ τ₁}
  have hsub_tr : B_f ⊆ specTruncSet τ₀ τ₁ := fun f hf ↦ (mem_bvmSpecSieve_iff.mp hf.1).2
  have hsub_pre : E_f ×ˢ ({k} : Set ℕ) ⊆
      (fun q : Measure ℝ × ℕ ↦ bernsteinGammaFunc q.1 q.2) ⁻¹' B_f := by
    rintro ⟨Φ, m⟩ ⟨hΦ, hm⟩; rw [mem_preimage, mem_singleton_iff.mp hm]
    set w : Fin k → ℝ := fun j ↦ (Φ (bernsteinGridPart k j)).toReal
    have hdiff_w : ∑ j : Fin k, |w j - w₀ j| ≤ (k : ℝ) * δ := (Finset.sum_le_sum fun j _ ↦
      hΦ j).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hbern_app : specLipNorm (bernsteinGammaFunc Φ k - f₀) ≤ ε_c := by
      rw [bernsteinGammaFunc_def]
      have h1 := specLipNorm_bernsteinSpecCurve_sub_le k w w₀
      have h3 : 3 * (k : ℝ) ^ 2 * ∑ j : Fin k, |w j - w₀ j| ≤ ε_c / 2 :=
        (mul_le_mul_of_nonneg_left hdiff_w (by positivity)).trans_eq
          (by dsimp [δ]; field_simp [hk_pos.ne']; ring)
      have hadd := specLipNorm_add_le ((isSpecC1_bernsteinSpecCurve k w).hasBoundedSpecSlope.sub
        (isSpecC1_bernsteinSpecCurve k w₀).hasBoundedSpecSlope)
        ((isSpecC1_bernsteinSpecCurve k w₀).hasBoundedSpecSlope.sub hf₀_bdd)
      rw [show (bernsteinSpecCurve k w - bernsteinSpecCurve k w₀) +
          (bernsteinSpecCurve k w₀ - f₀) = bernsteinSpecCurve k w - f₀ by abel] at hadd
      linarith [show specLipNorm (bernsteinSpecCurve k w₀ - f₀) ≤ ε_c / 2 by
        simpa only [kantorovichSpecCurve_def] using happ]
    have hlo_w : ∀ ω : SpecDom, τ₀ ≤ bernsteinGammaFunc Φ k ω := fun ω ↦ by
      have hsup : |bernsteinGammaFunc Φ k ω - f₀ ω| ≤ ε_c := by
        rw [← ContinuousMap.sub_apply, ← Real.norm_eq_abs]
        exact ((bernsteinGammaFunc Φ k - f₀).norm_coe_le_norm ω).trans
          ((norm_le_specLipNorm _).trans hbern_app)
      linarith [(abs_le.mp hsup).1, hm₀ ω, hmin_c.trans (min_le_left _ _)]
    have hlip_hi : specLipNorm (bernsteinGammaFunc Φ k) ≤ τ₁ := by
      have htr := abs_specLipNorm_sub_le
        (bernsteinGammaFunc_def Φ k ▸ (isSpecC1_bernsteinSpecCurve k w).hasBoundedSpecSlope) hf₀_bdd
      linarith [(abs_sub_le_iff.mp htr).1, hmin_c.trans (min_le_right _ _)]
    have hhi_w : ∀ ω : SpecDom, bernsteinGammaFunc Φ k ω ≤ τ₁ := fun ω ↦ (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ (bernsteinGammaFunc Φ k).norm_coe_le_norm ω).trans
        ((norm_le_specLipNorm _).trans hlip_hi))
    exact ⟨mem_bvmSpecSieve_iff.mpr ⟨⟨k, Finset.mem_Icc.mpr ⟨by omega, hkK⟩, w,
        fun _ ↦ ENNReal.toReal_nonneg, bernsteinGammaFunc_def Φ k⟩,
      mem_specTruncSet_iff.mpr ⟨bernsteinGammaFunc_def Φ k ▸ isSpecC1_bernsteinSpecCurve k w,
        hlo_w, hlip_hi⟩⟩, hbern_app, fun ω ↦ ⟨hlo_w ω, hhi_w ω⟩⟩
  have hsb_gp := (isGammaProcess_gammaProcessLaw α β specBaseMeasure).smallBall_lower_bound
    hα hβ hg₀ hg₀₁ (hbnd.mono fun _ h ↦ h.1) (hbnd.mono fun _ h ↦ h.2)
    (bernsteinGridPart_measurable k) (bernsteinGridPart_pairwise_disjoint k) w₀ δ
  have hprod_ge : (C_g * δ / (k : ℝ)) ^ k ≤ ∏ j : Fin k,
      (gammaMeasure (∫ x in bernsteinGridPart k j, α x ∂specBaseMeasure) g₁).real
        (Set.Icc (w₀ j - δ) (w₀ j + δ)) := by
    rw [show (C_g * δ / (k : ℝ)) ^ k = ∏ _j : Fin k, (C_g * δ / (k : ℝ)) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
    have hw₀ := kantorovichWeights_bounds hf₀_Icc k j
    have ha_int : IntegrableOn α (bernsteinGridPart k j) specBaseMeasure :=
      Measure.integrableOn_of_bounded (measure_ne_top _ _) hα.aestronglyMeasurable
        (ae_restrict_of_ae (hbnd.mono fun _ hx ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg₀.le.trans hx.1.1)]; exact hx.1.2))
    have ha_lo := setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top _ _))
      ha_int (ae_restrict_of_ae (hbnd.mono fun _ hx ↦ hx.1.1))
    have ha_hi := setIntegral_mono_ae_restrict ha_int
      (integrableOn_const (hs := measure_ne_top _ _))
      (ae_restrict_of_ae (hbnd.mono fun _ hx ↦ hx.1.2))
    simp only [setIntegral_const, smul_eq_mul, specBaseMeasure_real_bernsteinGridPart]
      at ha_lo ha_hi
    exact hgamma_lb k (w₀ j) δ hk2 hk_pi (hw₀.1.trans' (by positivity)) hw₀.2 hδ_pos hδ_inv _
      (by linarith) (by linarith)
  have hgp_le := (mul_le_mul_of_nonneg_left hprod_ge (Real.exp_pos _).le).trans hsb_gp
  have hdeg_ge : A₁ * Real.exp (-κ₁ * (k : ℝ) * Real.log (k : ℝ)) ≤
      (degreePriorMeasure p).real {k} := by
    rw [degreePriorMeasure_real_singleton hp_nn]; exact hp_bd k (by omega)
  let : IsProbabilityMeasure (degreePriorMeasure p) := hp.isProbabilityMeasure
  let : IsProbabilityMeasure (gammaProcessLaw α β specBaseMeasure) :=
    isProbabilityMeasure_gammaProcessLaw α β specBaseMeasure
  let : IsProbabilityMeasure (bernsteinGammaPrior α β p) :=
    isProbabilityMeasure_bernsteinGammaPrior α β hp
  set μP := (gammaProcessLaw α β specBaseMeasure).prod (degreePriorMeasure p)
  have hμ_untr : (gammaProcessLaw α β specBaseMeasure).real E_f *
      (degreePriorMeasure p).real {k} ≤ (bernsteinGammaPrior α β p).real B_f := by
    have hmap : μP.real ((fun q : Measure ℝ × ℕ ↦ bernsteinGammaFunc q.1 q.2) ⁻¹' B_f) ≤
        (bernsteinGammaPrior α β p).real B_f :=
      ENNReal.toReal_mono (measure_ne_top _ _) (bernsteinGammaPrior_def α β p ▸
        Measure.le_map_apply measurable_bernsteinGammaFunc_uncurry.aemeasurable B_f)
    have hprod_eq : μP.real (E_f ×ˢ ({k} : Set ℕ)) =
        (gammaProcessLaw α β specBaseMeasure).real E_f * (degreePriorMeasure p).real {k} := by
      rw [measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    exact hprod_eq ▸ (measureReal_mono hsub_pre).trans hmap
  have hmul := mul_le_mul hgp_le hdeg_ge (mul_nonneg hA₁.le (Real.exp_pos _).le) measureReal_nonneg
  exact (le_of_eq (by ring)).trans ((hmul.trans hμ_untr).trans
    (bernsteinGammaPrior_real_le_trunc hp hsub_tr))

private lemma eventually_spec_kantorovich_prod_lb
    {s ρ C_g cb C_pre κ₁ κ_k : ℝ} (hs₀ : 0 < s) (h2s : 2 * s < 1)
    (hρ : 0 < ρ) (hC_g : 0 < C_g) (hcb : 0 < cb) (hC_pre : 0 < C_pre)
    (hκ₁ : 0 < κ₁) (hκ_k : 0 < κ_k) (hκ_k1 : κ_k ≤ 1) :
    let ε : ℕ → ℝ := fun n ↦ ρ * (n : ℝ) ^ (-s)
    let k_n : ℕ → ℕ := fun n ↦ ⌊κ_k * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)⌋₊
    let c₂ : ℝ := (7 + κ₁) * (κ_k / ρ ^ 2)
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-c₂ * (n : ℝ) * (ε n) ^ 2) ≤
        C_pre * (C_g * (cb * ε n / (6 * (k_n n : ℝ) ^ 3)) / (k_n n : ℝ)) ^ (k_n n) *
          Real.exp (-κ₁ * (k_n n : ℝ) * Real.log (k_n n : ℝ)) := by
  intro ε k_n c₂; set C_inv : ℝ := 6 / (C_g * cb * ρ)
  filter_upwards [(floor_rpow_div_log_tendsto h2s hκ_k).eventually_ge_atTop (2 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop C_inv,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (C_pre⁻¹ + 1), eventually_gt_atTop 2] with
      n hn2_r hexpn hCinv_n hCpre_n _
  have hn2 : 2 ≤ k_n n := by exact_mod_cast hn2_r
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexpn
  have hk_pos : (0 : ℝ) < (k_n n : ℝ) := by exact_mod_cast (by omega : 0 < k_n n)
  have hk_fn : (k_n n : ℝ) ≤ κ_k * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ) :=
    Nat.floor_le (div_nonneg (mul_nonneg hκ_k.le (Real.rpow_nonneg hnR.le _)) (by linarith))
  have hk_n : (k_n n : ℝ) ≤ (n : ℝ) :=
    hk_fn.trans ((div_le_self (by positivity) hlog1).trans ((mul_le_mul hκ_k1
      ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : 1 - 2 * s ≤ 1)).trans_eq
        (Real.rpow_one _)) (by positivity) zero_le_one).trans_eq (one_mul _)))
  have hns_n : (n : ℝ) ^ s ≤ (n : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : s ≤ 1)).trans_eq (Real.rpow_one _)
  set δ_f : ℝ := cb * ε n / (6 * (k_n n : ℝ) ^ 3)
  have hinv_le : (C_g * δ_f / (k_n n : ℝ))⁻¹ ≤ (n : ℝ) ^ 6 := by
    have hne : (n : ℝ) ^ (-s) ≠ 0 := (Real.rpow_pos_of_pos hnR _).ne'
    rw [show (C_g * δ_f / (k_n n : ℝ))⁻¹ = C_inv * ((n : ℝ) ^ s * (k_n n : ℝ) ^ 4) by
      dsimp [C_inv, δ_f, ε]; rw [Real.rpow_neg hnR.le]; field_simp [hne]]
    exact (mul_le_mul hCinv_n (mul_le_mul hns_n (pow_le_pow_left₀ hk_pos.le hk_n 4)
      (by positivity) hnR.le) (by positivity) hnR.le).trans_eq (by ring)
  have h_er (m : ℕ) : Real.exp ((m : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ m := by
    rw [← Real.rpow_natCast (n : ℝ) m, Real.rpow_def_of_pos hnR, mul_comm]
  have hpow_lb : Real.exp (-6 * (k_n n : ℝ) * Real.log (n : ℝ)) ≤
      (C_g * δ_f / (k_n n : ℝ)) ^ (k_n n) := by
    have hbase_lb : Real.exp (-6 * Real.log (n : ℝ)) ≤ C_g * δ_f / (k_n n : ℝ) := by
      simpa only [neg_mul, Real.exp_neg] using inv_le_of_inv_le₀ (by dsimp [δ_f, ε]; positivity)
        (hinv_le.trans_eq (by simpa using (h_er 6).symm))
    rw [show -6 * (k_n n : ℝ) * Real.log (n : ℝ) = (k_n n : ℝ) * (-6 * Real.log (n : ℝ)) by ring,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hbase_lb (k_n n)
  have hdeg_lb : Real.exp (-κ₁ * (k_n n : ℝ) * Real.log (n : ℝ)) ≤
      Real.exp (-κ₁ * (k_n n : ℝ) * Real.log (k_n n : ℝ)) := Real.exp_le_exp.mpr (by
    have := Real.log_le_log hk_pos hk_n; nlinarith [mul_nonneg hκ₁.le hk_pos.le])
  have hpre_lb : Real.exp (-(k_n n : ℝ) * Real.log (n : ℝ)) ≤ C_pre := by
    have h1 : Real.exp (-2 * Real.log (n : ℝ)) ≤ C_pre := by
      simpa only [neg_mul, Real.exp_neg] using inv_le_of_inv_le₀ hC_pre
        ((show Real.exp (2 * Real.log (n : ℝ)) = (n : ℝ) ^ 2 by simpa using h_er 2).symm ▸
          (show C_pre⁻¹ ≤ (n : ℝ) by linarith).trans (by nlinarith))
    exact (Real.exp_le_exp.mpr (by nlinarith [hlog1, hn2_r])).trans h1
  have hprod_lb : Real.exp (-(7 + κ₁) * (k_n n : ℝ) * Real.log (n : ℝ)) ≤ C_pre *
      (C_g * δ_f / (k_n n : ℝ)) ^ (k_n n) * Real.exp (-κ₁ * (k_n n : ℝ) * Real.log (k_n n : ℝ)) :=
    (mul_le_mul (mul_le_mul hpre_lb hpow_lb (Real.exp_pos _).le hC_pre.le) hdeg_lb
      (Real.exp_pos _).le (by positivity)).trans_eq' (by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
  have hk_log_le : (k_n n : ℝ) * Real.log (n : ℝ) ≤ (κ_k / ρ ^ 2) * (n : ℝ) * (ε n) ^ 2 :=
    ((le_div_iff₀ (by linarith)).mp hk_fn).trans_eq (by
      dsimp [ε]; rw [mul_pow, show (κ_k / ρ ^ 2) * (n : ℝ) * (ρ ^ 2 * ((n : ℝ) ^ (-s)) ^ 2) =
        κ_k * ((n : ℝ) * ((n : ℝ) ^ (-s)) ^ 2) by field_simp,
        rpow_prod_eq_rpow_one_sub_two_s (by omega : 0 < n)])
  exact (Real.exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_left hk_log_le (by positivity : 0 ≤ 7 + κ₁)
    dsimp [c₂]; linarith)).trans hprod_lb

private lemma eventually_spec_ball_kl_bounds {f₀ : SpecFun} {a : ℝ}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ s ρ ρ₂ cb : ℝ}
    (hf₀ : IsSpectralModelAssump f₀ a) (hτ₀ : 0 < τ₀)
    (hf₀_lo : ∀ ω : SpecDom, τ₀ < f₀ ω) (hf₀_lip : specLipNorm f₀ < τ₁)
    (hGP : IsGammaProcessAssump α β) (hp : IsDegreePriorAssump p)
    (hs₀ : 0 < s) (hs₁ : s < (a - 1) / (2 * a)) (hρ : 0 < ρ) (hρ₂ : 0 < ρ₂) (hcb : 0 < cb) :
    let ε : ℕ → ℝ := fun n ↦ ρ * (n : ℝ) ^ (-s)
    let K_n : ℕ → ℕ := fun n ↦ ⌊ρ₂ * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)⌋₊
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (-c₂ * (n : ℝ) * (ε n) ^ 2) ≤
        (truncBernsteinGammaPrior α β p τ₀ τ₁).real
          {f ∈ bvmSpecSieve τ₀ τ₁ (K_n n) |
            specLipNorm (f - f₀) ≤ cb * ε n ∧ ∀ ω : SpecDom, τ₀ ≤ f ω ∧ f ω ≤ τ₁} := by
  intro ε K_n; obtain ⟨_, ha1, _, _⟩ := isSpectralModelAssump_iff.mp hf₀
  have h2s : 2 * s < 1 := by nlinarith [(lt_div_iff₀ (by positivity : 0 < 2 * a)).mp hs₁]
  have hf₀_Icc : ∀ ω : SpecDom, τ₀ ≤ f₀ ω ∧ f₀ ω ≤ τ₁ := fun ω ↦
    ⟨(hf₀_lo ω).le, (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ f₀.norm_coe_le_norm ω).trans
      ((norm_le_specLipNorm f₀).trans hf₀_lip.le))⟩
  have hτ₁ : 0 < τ₁ := lt_trans hτ₀ ((hf₀_lo zeroSpecDom).trans_le (hf₀_Icc zeroSpecDom).2)
  obtain ⟨ω_min, _, hω_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty f₀.continuous.continuousOn
  set m₀ : ℝ := f₀ ω_min
  obtain ⟨C_app, hC_app, hk_app⟩ := hf₀.exists_specLipNorm_kantorovichSpecCurve_sub_le
  obtain ⟨hα, hβ, _, g₀, g₁, hg₀, hg₀₁, hbnd⟩ := isGammaProcessAssump_def α β ▸ hGP
  obtain ⟨C_g, hC_g, hgamma_lb⟩ := gammaMeasure_Icc_lower_bound hg₀ hg₀₁ hτ₁
  obtain ⟨_, hp_nn, _, _, A₁, _, κ₁, _, hA₁, _, hκ₁, _, hp_bd⟩ := isDegreePriorAssump_def p ▸ hp
  set κ_k : ℝ := min 1 ρ₂; have hκ_k : 0 < κ_k := lt_min zero_lt_one hρ₂
  set k_n : ℕ → ℕ := fun n ↦ ⌊κ_k * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)⌋₊
  have hε_pos : ∀ᶠ n : ℕ in atTop, 0 < ε n := (eventually_gt_atTop 0).mono fun n hn ↦
    mul_pos hρ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hk_tend := floor_rpow_div_log_tendsto h2s hκ_k
  have hk_ge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ k_n n :=
    (hk_tend.eventually_ge_atTop 2).mono fun _ hn ↦ by exact_mod_cast hn
  have hk_le_K : ∀ᶠ n : ℕ in atTop, k_n n ≤ K_n n :=
    (eventually_gt_atTop 1).mono fun n _ ↦ Nat.floor_mono <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right 1 ρ₂) (by positivity))
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  have hf_small : ∀ᶠ n : ℕ in atTop,
      cb * ε n ≤ min (m₀ - τ₀) (τ₁ - specLipNorm f₀) ∧ cb * ε n ≤ 6 := by
    have ht_cb : Tendsto (fun n : ℕ ↦ cb * ε n) atTop (𝓝 0) := by
      simpa [ε, mul_assoc] using (tendsto_const_nhds (x := cb * ρ)).mul
        ((tendsto_rpow_neg_atTop hs₀).comp tendsto_natCast_atTop_atTop)
    exact (ht_cb.eventually (Iic_mem_nhds (lt_min (by linarith [hf₀_lo ω_min])
      (by linarith)))).and (ht_cb.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 6)))
  set C_pre : ℝ := Real.exp (-(specBaseMeasure.real Set.univ * g₁ * Real.log (g₁ / g₀))) * A₁
  have hC_pre_pos : 0 < C_pre := by positivity
  refine ⟨(7 + κ₁) * (κ_k / ρ ^ 2), by positivity, ?_⟩
  filter_upwards [hk_ge2, hk_le_K, hk_tend.eventually_ge_atTop (g₁ * Real.pi),
    eventually_k_n_app_small ha1 hs₁ hρ hC_app hcb hκ_k, hf_small, hε_pos,
    eventually_spec_kantorovich_prod_lb hs₀ h2s hρ hC_g hcb hC_pre_pos hκ₁ hκ_k
      (min_le_left 1 ρ₂)] with n hn2 hleK hge_pi happ ⟨hmin_c, hcb6⟩ hεn hprod_lb
  exact hprod_lb.trans (spec_kantorovich_ball_pointwise_lb hα hβ hg₀ hg₀₁ hbnd hp hp_nn hA₁
    (fun k hk ↦ (hp_bd k hk).1) hτ₀ hf₀.hasBoundedSpecSlope hf₀_Icc
    (fun ω ↦ hω_min (Set.mem_univ ω)) hC_g hgamma_lb hn2 hleK hge_pi (by positivity)
    ((hk_app (k_n n) hn2).trans happ) hmin_c hcb6)

/-- **KL-type neighborhood prior mass lower bound on the growing sieve `bvmJointSieve`**
(`\label{lemma:prior:neighb}`, `\label{eq:priorMassThetaF}`, `BvM.tex` L805–869 & L892):
under `HasBvMLinearModelSetup`, for any `0 < s < (a - 1) / (2 * a)` and any `ρ, ρ₁, ρ₂ > 0`,
`(jointTruncPrior πθ α β p τ₀ τ₁).real (whittleKLBall (X n) (bvmJointSieve r τ₀ τ₁ R_n K_n)
(θ₀, f₀) ε_n) ≥ exp(-c n ε_n^2)` eventually with `ε_n = ρ n^{-s}`,
`R_n = exp(ρ₁ n ε_n^2)`, and `K_n = ⌊ρ₂ n^{1 - 2s} / log n⌋₊`. -/
theorem eventually_prior_whittleKLBall_bvmJointSieve_ge {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} {θ₀ : EuclideanSpace ℝ (Fin r)}
    {f₀ : SpecFun} {a : ℝ} {πθ : Measure (EuclideanSpace ℝ (Fin r))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    {s ρ ρ₁ ρ₂ : ℝ} (hs₀ : 0 < s) (hs₁ : s < (a - 1) / (2 * a))
    (hρ : 0 < ρ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (-c * (n : ℝ) * (ρ * (n : ℝ) ^ (-s)) ^ 2) ≤
        (jointTruncPrior πθ α β p τ₀ τ₁).real
          (whittleKLBall (X n)
            (bvmJointSieve r τ₀ τ₁ (Real.exp (ρ₁ * (n : ℝ) * (ρ * (n : ℝ) ^ (-s)) ^ 2))
              ⌊ρ₂ * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)⌋₊)
            (θ₀, f₀) (ρ * (n : ℝ) ^ (-s))) := by
  have hX := hSetup.design; have hf₀ := hSetup.spectral; have hτ₀ := hSetup.tau_zero_pos
  have hf₀_lo := hSetup.tau_zero_lt_f; have hf₀_lip := hSetup.lipNorm_lt_tau_one
  have hθ := hSetup.thetaPrior; have hGP := hSetup.gammaPrior; have hp := hSetup.degreePrior
  obtain ⟨_, ha1, _, _⟩ := isSpectralModelAssump_iff.mp hf₀
  obtain ⟨hθ_prob, _, _⟩ := isThetaPriorAssump_def πθ θ₀ ▸ hθ
  have h2s : 2 * s < 1 := by nlinarith [(lt_div_iff₀ (by positivity : 0 < 2 * a)).mp hs₁]
  have hf₀_Icc : ∀ ω : SpecDom, τ₀ ≤ f₀ ω ∧ f₀ ω ≤ τ₁ := fun ω ↦
    ⟨(hf₀_lo ω).le, (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ f₀.norm_coe_le_norm ω).trans
      ((norm_le_specLipNorm f₀).trans hf₀_lip.le))⟩
  have hτ₀₁ : τ₀ < τ₁ := (hf₀_lo zeroSpecDom).trans_le (hf₀_Icc zeroSpecDom).2
  let : IsProbabilityMeasure (truncBernsteinGammaPrior α β p τ₀ τ₁) :=
    isProbabilityMeasure_truncBernsteinGammaPrior hGP hp hτ₀ hτ₀₁
  let : IsProbabilityMeasure (jointTruncPrior πθ α β p τ₀ τ₁) :=
    isProbabilityMeasure_jointTruncPrior πθ hGP hp hτ₀ hτ₀₁
  set τ₀' : ℝ := 2 * Real.pi * τ₀; set τ₁' : ℝ := 2 * Real.pi * τ₁
  set C₀ : ℝ := max (max (τ₀'⁻¹ ^ 2) ((2 * τ₀')⁻¹)) (2 * τ₁' * τ₀'⁻¹ ^ 2)
  set CW : ℝ := C₀ * max ((2 * Real.pi) ^ 2) 1
  have hCW_pos : 0 < CW :=
    (whittleKLDensity_and_whittleKLVar_le (X 0) θ₀ θ₀ hτ₀ hf₀_Icc hf₀_Icc (by simp [hτ₀.le])).1
  set cb : ℝ := Real.sqrt (1 / (3 * CW)); have hcb_pos : 0 < cb := by positivity
  have hcb_sq : CW * (2 * cb ^ 2) = 2 / 3 := by
    dsimp [cb]; rw [Real.sq_sqrt (by positivity)]; field_simp
  set ε : ℕ → ℝ := fun n ↦ ρ * (n : ℝ) ^ (-s)
  set R_n : ℕ → ℝ := fun n ↦ Real.exp (ρ₁ * (n : ℝ) * (ε n) ^ 2)
  set K_n : ℕ → ℕ := fun n ↦ ⌊ρ₂ * (n : ℝ) ^ (1 - 2 * s) / Real.log (n : ℝ)⌋₊
  set δ_θ : ℕ → ℝ := fun n ↦ cb * ε n * Real.sqrt (n : ℝ) / max 1 ‖X n‖
  have hε_pos : ∀ᶠ n : ℕ in atTop, 0 < ε n := (eventually_gt_atTop 0).mono fun n hn ↦
    mul_pos hρ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hcb_τ₀ : ∀ᶠ n : ℕ in atTop, cb * ε n ≤ τ₀ :=
    (show Tendsto (fun n : ℕ ↦ cb * ε n) atTop (𝓝 0) by
      simpa [ε, mul_assoc] using (tendsto_const_nhds (x := cb * ρ)).mul
        ((tendsto_rpow_neg_atTop hs₀).comp tendsto_natCast_atTop_atTop)).eventually
      (Iic_mem_nhds hτ₀)
  obtain ⟨c₂, _, hspec_lb⟩ := eventually_spec_ball_kl_bounds hf₀ hτ₀ hf₀_lo hf₀_lip hGP hp
    hs₀ hs₁ hρ hρ₂ hcb_pos
  refine ⟨1 + c₂, by positivity, ?_⟩
  filter_upwards [eventually_theta_ball_kl_bounds hX hθ hs₀ h2s hρ hρ₁ hcb_pos, hspec_lb, hcb_τ₀,
    hε_pos, eventually_gt_atTop 0] with n ⟨hθ_R, hθ_lb, hθ_quad⟩ hspec_n hcb_t hεn _
  set B_θ : Set (EuclideanSpace ℝ (Fin r)) := Metric.closedBall θ₀ (δ_θ n)
  set B_f : Set SpecFun := {f ∈ bvmSpecSieve τ₀ τ₁ (K_n n) |
    specLipNorm (f - f₀) ≤ cb * ε n ∧ ∀ ω : SpecDom, τ₀ ≤ f ω ∧ f ω ≤ τ₁}
  have hprod_sub : B_θ ×ˢ B_f ⊆
      whittleKLBall (X n) (bvmJointSieve r τ₀ τ₁ (R_n n) (K_n n)) (θ₀, f₀) (ε n) := by
    rintro ⟨θ, f⟩ ⟨hθ_mem, hf_mem⟩
    have hθ_norm : ‖θ‖ < R_n n := by
      have h1 : ‖θ‖ ≤ ‖θ₀‖ + ‖θ - θ₀‖ := by simpa using norm_add_le θ₀ (θ - θ₀)
      have h2 : ‖θ - θ₀‖ ≤ δ_θ n := by rwa [Metric.mem_closedBall, dist_eq_norm] at hθ_mem
      linarith
    have hf_norm : ‖f - f₀‖ ≤ cb * ε n := (norm_le_specLipNorm _).trans hf_mem.2.1
    obtain ⟨_, hKL_le, hVar_le⟩ := whittleKLDensity_and_whittleKLVar_le (X n) θ₀ θ hτ₀
      hf₀_Icc hf_mem.2.2 (hf_norm.trans hcb_t)
    have hsum_bd : CW * (‖f - f₀‖ ^ 2 +
        (n : ℝ)⁻¹ * ‖(freqDesign (X n)).toEuclideanLin (θ - θ₀)‖ ^ 2) < (ε n) ^ 2 := by
      have hcw_le := mul_le_mul_of_nonneg_left (add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) hf_norm 2) (hθ_quad θ hθ_mem)) hCW_pos.le
      have hcw_eq : CW * ((cb * ε n) ^ 2 + (cb * ε n) ^ 2) = (2 / 3 : ℝ) * (ε n) ^ 2 := by
        rw [mul_pow, show CW * (cb ^ 2 * (ε n) ^ 2 + cb ^ 2 * (ε n) ^ 2) =
          (CW * (2 * cb ^ 2)) * (ε n) ^ 2 by ring, hcb_sq]
      exact (hcw_le.trans_eq hcw_eq).trans_lt (by nlinarith [sq_pos_of_pos hεn])
    exact mem_whittleKLBall_iff.mpr
      ⟨mem_bvmJointSieve_iff.mpr ⟨mem_bvmParamSieve_iff.mpr hθ_norm, hf_mem.1⟩,
        hKL_le.trans_lt hsum_bd, hVar_le.trans_lt hsum_bd⟩
  have hprod_meas : (jointTruncPrior πθ α β p τ₀ τ₁).real (B_θ ×ˢ B_f) =
      πθ.real B_θ * (truncBernsteinGammaPrior α β p τ₀ τ₁).real B_f := by
    rw [jointTruncPrior_def, measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod,
      ENNReal.toReal_mul]
  have h1 : Real.exp (-(1 + c₂) * (n : ℝ) * (ε n) ^ 2) =
      Real.exp (-1 * (n : ℝ) * (ε n) ^ 2) * Real.exp (-c₂ * (n : ℝ) * (ε n) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  exact ((h1.le.trans (mul_le_mul hθ_lb hspec_n (Real.exp_pos _).le
    measureReal_nonneg)).trans_eq hprod_meas.symm).trans (measureReal_mono hprod_sub)

/-- **Ambient KL-type neighborhood prior mass lower bound** (`\label{lemma:prior:neighb}`,
`\label{eq:priorMassThetaF}`, `BvM.tex` L805–869): under `HasBvMLinearModelSetup`, for any
`0 < s < (a - 1) / (2 * a)` and `ρ > 0`, there exists `c > 0` such that
`(jointTruncPrior πθ α β p τ₀ τ₁).real (whittleKLBall (X n) (Set.univ ×ˢ specTruncSet τ₀ τ₁)
(θ₀, f₀) (ρ n^{-s})) ≥ exp(-c n (ρ n^{-s})^2)` eventually. -/
theorem eventually_prior_whittleKLBall_ge {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} {θ₀ : EuclideanSpace ℝ (Fin r)}
    {f₀ : SpecFun} {a : ℝ} {πθ : Measure (EuclideanSpace ℝ (Fin r))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (hSetup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    {s ρ : ℝ} (hs₀ : 0 < s) (hs₁ : s < (a - 1) / (2 * a)) (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (-c * (n : ℝ) * (ρ * (n : ℝ) ^ (-s)) ^ 2) ≤
        (jointTruncPrior πθ α β p τ₀ τ₁).real
          (whittleKLBall (X n) (Set.univ ×ˢ specTruncSet τ₀ τ₁) (θ₀, f₀)
            (ρ * (n : ℝ) ^ (-s))) := by
  have hτ₀₁ : τ₀ < τ₁ := (hSetup.tau_zero_lt_f zeroSpecDom).trans_le
    ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸ f₀.norm_coe_le_norm zeroSpecDom).trans
      ((norm_le_specLipNorm f₀).trans hSetup.lipNorm_lt_tau_one.le)))
  obtain ⟨c, hc, hev⟩ :=
    eventually_prior_whittleKLBall_bvmJointSieve_ge hSetup hs₀ hs₁ hρ one_pos one_pos
  obtain ⟨hθ_prob, _, _⟩ := isThetaPriorAssump_def πθ θ₀ ▸ hSetup.thetaPrior
  let : IsProbabilityMeasure (jointTruncPrior πθ α β p τ₀ τ₁) :=
    isProbabilityMeasure_jointTruncPrior πθ hSetup.gammaPrior hSetup.degreePrior
      hSetup.tau_zero_pos hτ₀₁
  refine ⟨c, hc, hev.mono fun n hn ↦ hn.trans (measureReal_mono ?_)⟩
  intro q hq; rw [mem_whittleKLBall_iff] at hq ⊢
  exact ⟨⟨trivial, (mem_bvmSpecSieve_iff.mp (mem_bvmJointSieve_iff.mp hq.1).2).2⟩, hq.2⟩

end KLPriorMass

section ErrataCounterexample

/-- Concrete `C^∞` counterexample to the paper's `max_ω f₀(ω) < τ₁` bound in `BvM.tex` L328 &
L842: `f₀(ω) = 1 + (1 / 2) cos ω` with `τ₀ = 1 / 4`, `τ₁ = 7 / 4`, and `a = 2` satisfies
`IsSpectralModelAssump f₀ 2`, `0 < τ₀`, and `τ₀ < f₀ ω < τ₁` for all `ω ∈ [0, π]`, yet
`f₀ ∉ specTruncSet τ₀ τ₁` and `1 / 4 ≤ specLipNorm (f - f₀)` for every
`f ∈ specTruncSet τ₀ τ₁`. -/
theorem exists_spectralModel_max_lt_tau_one_not_mem_specTruncSet :
    ∃ (f₀ : SpecFun) (τ₀ τ₁ : ℝ),
      IsSpectralModelAssump f₀ 2 ∧ 0 < τ₀ ∧
        (∀ ω : SpecDom, τ₀ < f₀ ω) ∧ (∀ ω : SpecDom, f₀ ω < τ₁) ∧
        f₀ ∉ specTruncSet τ₀ τ₁ ∧
        ∀ f ∈ specTruncSet τ₀ τ₁, (1 / 4 : ℝ) ≤ specLipNorm (f - f₀) := by
  let f₀ : SpecFun := ⟨fun ω : SpecDom ↦ 1 + (1 / 2 : ℝ) * Real.cos (ω : ℝ), by fun_prop⟩
  let f₀' : SpecFun := ⟨fun ω : SpecDom ↦ -((1 / 2 : ℝ) * Real.sin (ω : ℝ)), by fun_prop⟩
  have hderiv : ∀ ω : SpecDom, HasDerivWithinAt (Set.IccExtend Real.pi_pos.le f₀)
      (f₀' ω) (Set.Icc (0 : ℝ) Real.pi) (ω : ℝ) := fun ω ↦
    (((hasDerivAt_const (ω : ℝ) (1 : ℝ)).add ((Real.hasDerivAt_cos (ω : ℝ)).const_mul
      (1 / 2 : ℝ))).congr_deriv (by dsimp [f₀']; ring)).hasDerivWithinAt.congr
        (fun x hx ↦ by rw [Set.IccExtend_of_mem _ _ hx]; rfl) (by rw [Set.IccExtend_val]; rfl)
  obtain ⟨hf₀_bdd, hslp_eq⟩ := IsSpecC1.hasBoundedSpecSlope_and_eq_norm_deriv hderiv
  have hlip_ge : (2 : ℝ) ≤ specLipNorm f₀ := by
    have hmem : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hslp : (1 / 2 : ℝ) ≤ specLipSlope f₀ := by
      rw [hslp_eq]; exact (show (1 / 2 : ℝ) = ‖f₀' ⟨Real.pi / 2, hmem⟩‖ by
        simp [f₀', Real.sin_pi_div_two]).trans_le (f₀'.norm_coe_le_norm _)
    have hsup : (3 / 2 : ℝ) ≤ ‖f₀‖ := (show (3 / 2 : ℝ) = ‖f₀ zeroSpecDom‖ by
      simp [f₀, coe_zeroSpecDom, Real.norm_eq_abs]; norm_num).trans_le
      (f₀.norm_coe_le_norm zeroSpecDom)
    rw [specLipNorm_apply]; linarith
  refine ⟨f₀, 1 / 4, 7 / 4, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · have hbound : ∀ ω : SpecDom, (1 / 2 : ℝ) ≤ f₀ ω ∧ f₀ ω ≤ 3 / 2 := fun ω ↦ by
      have := Real.neg_one_le_cos (ω : ℝ); have := Real.cos_le_one (ω : ℝ)
      exact ⟨by dsimp [f₀]; linarith, by dsimp [f₀]; linarith⟩
    have hgamma : ∀ h : ℕ, h ≠ 0 → h ≠ 1 → specAutocov f₀ (h : ℤ) = 0 := fun h h0 h1 ↦ by
      rw [specAutocov_eq_two_mul_integral_Icc]
      have hcongr : ∫ ω in (0 : ℝ)..Real.pi,
          Set.IccExtend Real.pi_pos.le f₀ ω * Real.cos (((h : ℤ) : ℝ) * ω) =
          ∫ ω in (0 : ℝ)..Real.pi, (Real.cos ((h : ℝ) * ω) +
            (1 / 4 : ℝ) * (Real.cos (((h : ℝ) - 1) * ω) + Real.cos (((h : ℝ) + 1) * ω))) :=
        intervalIntegral.integral_congr fun ω hω ↦ by
          rw [Set.uIcc_of_le Real.pi_pos.le] at hω; rw [Set.IccExtend_of_mem _ _ hω]
          dsimp [f₀]; have hcos := Real.two_mul_cos_mul_cos ((h : ℝ) * ω) ω
          rw [show (h : ℝ) * ω - ω = ((h : ℝ) - 1) * ω by ring,
            show (h : ℝ) * ω + ω = ((h : ℝ) + 1) * ω by ring] at hcos
          push_cast; linarith
      have hint_cos : ∀ k : ℕ, k ≠ 0 → ∫ ω in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * ω) = 0 :=
        fun k hk ↦ by
          have hc := intervalIntegral.integral_comp_mul_left Real.cos (a := (0 : ℝ)) (b := Real.pi)
            (Nat.cast_ne_zero.mpr hk)
          rwa [mul_zero, smul_eq_mul, integral_cos, Real.sin_nat_mul_pi, Real.sin_zero, sub_zero,
            mul_zero] at hc
      have hic (m : ℝ) : IntervalIntegrable (fun ω ↦ Real.cos (m * ω)) volume 0 Real.pi :=
        (by fun_prop : Continuous fun ω : ℝ ↦ Real.cos (m * ω)).intervalIntegrable 0 Real.pi
      have hI2 : ∫ ω in (0 : ℝ)..Real.pi, Real.cos (((h : ℝ) - 1) * ω) = 0 := by
        simpa only [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one] using hint_cos (h - 1) (by omega)
      have hI3 : ∫ ω in (0 : ℝ)..Real.pi, Real.cos (((h : ℝ) + 1) * ω) = 0 := by
        simpa only [Nat.cast_add, Nat.cast_one] using hint_cos (h + 1) (by omega)
      have hint_sum : ∫ ω in (0 : ℝ)..Real.pi, (Real.cos ((h : ℝ) * ω) + (1 / 4 : ℝ) *
          (Real.cos (((h : ℝ) - 1) * ω) + Real.cos (((h : ℝ) + 1) * ω))) = 0 := by
        rw [intervalIntegral.integral_add (hic _) ((hic _).add (hic _) |>.const_mul _),
          hint_cos h h0, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hic _) (hic _), hI2, hI3, add_zero, mul_zero, add_zero]
      rw [hcongr, hint_sum, mul_zero]
    exact isSpectralModelAssump_iff.mpr ⟨⟨1 / 2, 3 / 2, by norm_num, hbound⟩, by norm_num, le_rfl,
      summable_of_ne_finset_zero (s := {0, 1}) fun h hh ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
        rw [hgamma h hh.1 hh.2, abs_zero, zero_mul]⟩
  · intro ω; have := Real.neg_one_le_cos (ω : ℝ); dsimp [f₀]; linarith
  · intro ω; have := Real.cos_le_one (ω : ℝ); dsimp [f₀]; linarith
  · intro hf_mem; linarith [(mem_specTruncSet_iff.mp hf_mem).2.2]
  · intro f hf; have hf_tr := mem_specTruncSet_iff.mp hf
    have hdiff := abs_specLipNorm_sub_le hf₀_bdd hf_tr.1.hasBoundedSpecSlope
    rw [show f₀ - f = -(f - f₀) by abel, specLipNorm_neg] at hdiff
    linarith [hf_tr.2.2, (abs_sub_le_iff.mp hdiff).1]

end ErrataCounterexample

end Papers.arxiv_2409_16207
