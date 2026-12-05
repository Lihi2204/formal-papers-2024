module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing
public import Papers.arxiv_2410_23285.ScoreDerivatives
public import Papers.arxiv_2410_23285.TailAndCondBounds
public import Papers.arxiv_2410_23285.PosteriorComparison

/-!
# Posterior Moment Perturbation and Score-Jacobian Difference at `yStarMid`

Formalizes the posterior expectation perturbation bound `norm_posterior_yStarMid_sub_le`
between `(tauMid t, yStarMid x)` and `(tau t, x)`, the exact covariance identities for the
rescaled score Jacobian at `yStarMid`, and Claim `eq:J-Y-star-mid-X-opnorm`
(`opNorm_alpha_rpow_tildeJacobian_yStarMid_sub_le`) in `arXiv:2410.23285v3` under standard
Lean axioms.

## Main declarations

* `norm_posterior_yStarMid_sub_le`
* `opNorm_alpha_rpow_tildeJacobian_yStarMid_sub_le`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open scoped Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

section JacobianComparison

/-- Posterior expectation difference bound between `(tauMid t, yStarMid x)` and `(tau t, x)`
for polynomially bounded continuous observables `g`. -/
theorem norm_posterior_yStarMid_sub_le {d T : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hC₂ : 1 ≤ C₂)
    (hSmall : C₁ * d * Real.log T ^ 2 / T ≤ (16 * compConst C₁ C₂)⁻¹)
    {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T)
    (k : ℕ) {g : EuclideanSpace ℝ (Fin d) → G} (hg_cont : Continuous g) {M : ℝ} (hM : 0 ≤ M)
    (hg_bd : ∀ x₀, ‖g x₀‖ ≤ M * ‖x - √(1 - tau T C₀ C₁ t) • x₀‖ ^ k) :
    let τ := tau T C₀ C₁ t
    let τm := tauMid T C₀ C₁ t
    let y := yStarMid P₀ T C₀ C₁ t x
    let q := (1 - alpha T C₀ C₁ t) / τ
    ‖(∫ x₀, g x₀ ∂(posterior P₀ τm y)) - (∫ x₀, g x₀ ∂(posterior P₀ τ x))‖ ≤
      12 * compConst C₁ C₂ * q * d * Real.log T * M *
        (∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x)) +
      4 * q * M * (2 ^ k * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2)) := by
  intro τ τm y q
  have hC₀_pos : 0 < C₀ := by linarith
  have hcc_pos := compConst_pos (by linarith : 0 ≤ C₁) (by linarith : 0 ≤ C₂)
  have hSmall4 : C₁ * d * Real.log T ^ 2 / T ≤ (4 * compConst C₁ C₂)⁻¹ :=
    hSmall.trans (by rw [inv_le_inv₀ (by positivity) (by positivity)]; linarith)
  have hStep := step_le_of_small hd hT (by linarith) (by linarith) (by norm_num) hSmall
  have hτ_pos : 0 < τ := tau_pos hT hC₀_pos hC₁ hStep t
  have hτm_pos : 0 < τm := by linarith [tauMid_ge_half_tau hT hC₀_pos hC₁ hStep ht₁]
  set Z₀ : ℝ := ∫ u, postWeight τ x u ∂P₀
  set Z₁ : ℝ := ∫ u, postWeight τm y u ∂P₀
  have hZ₀_pos : 0 < Z₀ := integral_postWeight_pos P₀ hτ_pos x
  have hZ₁_pos : 0 < Z₁ := integral_postWeight_pos P₀ hτm_pos y
  have hZ := abs_integral_postWeight_yStarMid_sub_le P₀ hd hT hC₀ hC₁ hC₂ hSmall ht₁ ht₂ hx
  have hpw := abs_postWeight_yStarMid_sub_le P₀ hd hT hC₀ hC₁ hC₂ hSmall4 ht₁ ht₂ hx
  set ε := compConst C₁ C₂ * q * d * Real.log T
  have hq_nn : 0 ≤ q := div_nonneg (sub_nonneg.mpr (alpha_le_one hT hC₀_pos hC₁ hStep t)) hτ_pos.le
  set R_G := √((8 * C₁ + 8 * C₂ + 200) * τ * d * Real.log T)
  set Gset : Set (EuclideanSpace ℝ (Fin d)) := {x₀ | ‖x - √(1 - τ) • x₀‖ ≤ R_G}
  have hG_meas : MeasurableSet Gset := measurableSet_le (by fun_prop) measurable_const
  have hint_w0v : Integrable (fun x₀ ↦ postWeight τ x x₀ * ‖x - √(1 - τ) • x₀‖ ^ k) P₀ :=
    Integrable.of_bound ((continuous_postWeight_snd τ x).mul (by fun_prop)).aestronglyMeasurable
      (1 + (Nat.factorial k : ℝ) * (2 * τ) ^ k) (ae_of_all _ fun x₀ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (postWeight_pos τ x x₀).le (by positivity)),
          postWeight_def, mul_comm]
        exact norm_pow_mul_exp_neg_sq_le hτ_pos k _)
  have hint_w0g : Integrable (fun x₀ ↦ postWeight τ x x₀ • g x₀) P₀ :=
    Integrable.of_bound ((continuous_postWeight_snd τ x).smul hg_cont).aestronglyMeasurable
      (M * (1 + (Nat.factorial k : ℝ) * (2 * τ) ^ k)) (ae_of_all _ fun x₀ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (postWeight_pos τ x x₀).le]
        refine (mul_le_mul_of_nonneg_left (hg_bd x₀) (postWeight_pos τ x x₀).le).trans ?_
        rw [show postWeight τ x x₀ * (M * ‖x - √(1 - τ) • x₀‖ ^ k) =
          M * (‖x - √(1 - τ) • x₀‖ ^ k * postWeight τ x x₀) by ring, postWeight_def]
        exact mul_le_mul_of_nonneg_left (norm_pow_mul_exp_neg_sq_le hτ_pos k _) hM)
  have hint_w1g : Integrable (fun x₀ ↦ postWeight τm y x₀ • g x₀) P₀ :=
    Integrable.of_bound ((continuous_postWeight_snd τm y).smul hg_cont).aestronglyMeasurable
      (3 * M * (1 + (Nat.factorial k : ℝ) * (2 * τ) ^ k)) (ae_of_all _ fun x₀ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (postWeight_pos τm y x₀).le]
        have hw1_le : postWeight τm y x₀ ≤ 3 * postWeight τ x x₀ := by
          linarith [(abs_le.mp (hpw.2.2 x₀)).2]
        refine (mul_le_mul hw1_le (hg_bd x₀) (norm_nonneg _)
          (mul_nonneg (by norm_num) (postWeight_pos τ x x₀).le)).trans ?_
        rw [show 3 * postWeight τ x x₀ * (M * ‖x - √(1 - τ) • x₀‖ ^ k) =
          3 * M * (‖x - √(1 - τ) • x₀‖ ^ k * postWeight τ x x₀) by ring, postWeight_def]
        exact mul_le_mul_of_nonneg_left (norm_pow_mul_exp_neg_sq_le hτ_pos k _) (by positivity))
  have hsplit : (∫ x₀, g x₀ ∂(posterior P₀ τm y)) - (∫ x₀, g x₀ ∂(posterior P₀ τ x)) =
      Z₁⁻¹ • (∫ x₀, (postWeight τm y x₀ - postWeight τ x x₀) • g x₀ ∂P₀) +
      (Z₁⁻¹ - Z₀⁻¹) • (∫ x₀, postWeight τ x x₀ • g x₀ ∂P₀) := by
    rw [integral_posterior_eq P₀ hτm_pos y g, integral_posterior_eq P₀ hτ_pos x g]
    have hsub_int : ∫ x₀, (postWeight τm y x₀ - postWeight τ x x₀) • g x₀ ∂P₀ =
        (∫ x₀, postWeight τm y x₀ • g x₀ ∂P₀) - (∫ x₀, postWeight τ x x₀ • g x₀ ∂P₀) := by
      simp_rw [sub_smul]; exact integral_sub hint_w1g hint_w0g
    rw [hsub_int, smul_sub, sub_smul]; abel
  have hpost_eq : Z₀⁻¹ * ∫ x₀, postWeight τ x x₀ * ‖x - √(1 - τ) • x₀‖ ^ k ∂P₀ =
      ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x) := by
    simpa [smul_eq_mul] using (integral_posterior_eq P₀ hτ_pos x
      (fun x₀ ↦ ‖x - √(1 - τ) • x₀‖ ^ k)).symm
  have hnorm_w0g : Z₀⁻¹ * ‖∫ x₀, postWeight τ x x₀ • g x₀ ∂P₀‖ ≤
      M * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x) := by
    have h1 : ‖∫ x₀, postWeight τ x x₀ • g x₀ ∂P₀‖ ≤
        M * ∫ x₀, postWeight τ x x₀ * ‖x - √(1 - τ) • x₀‖ ^ k ∂P₀ := by
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono hint_w0g.norm
        (hint_w0v.const_mul M) fun x₀ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (postWeight_pos τ x x₀).le,
        show M * (postWeight τ x x₀ * ‖x - √(1 - τ) • x₀‖ ^ k) =
          postWeight τ x x₀ * (M * ‖x - √(1 - τ) • x₀‖ ^ k) by ring]
      exact mul_le_mul_of_nonneg_left (hg_bd x₀) (postWeight_pos τ x x₀).le
    calc Z₀⁻¹ * ‖∫ x₀, postWeight τ x x₀ • g x₀ ∂P₀‖
        ≤ Z₀⁻¹ * (M * ∫ x₀, postWeight τ x x₀ * ‖x - √(1 - τ) • x₀‖ ^ k ∂P₀) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hZ₀_pos.le)
      _ = M * (Z₀⁻¹ * ∫ x₀, postWeight τ x x₀ * ‖x - √(1 - τ) • x₀‖ ^ k ∂P₀) := by ring
      _ = M * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x) := by rw [hpost_eq]
  have hterm2 : ‖(Z₁⁻¹ - Z₀⁻¹) • ∫ x₀, postWeight τ x x₀ • g x₀ ∂P₀‖ ≤
      8 * ε * M * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x) := by
    rw [norm_smul, Real.norm_eq_abs, show Z₁⁻¹ - Z₀⁻¹ = -((Z₁ - Z₀) / (Z₁ * Z₀)) by
      field_simp [hZ₁_pos.ne', hZ₀_pos.ne']; ring, abs_neg, abs_div,
      abs_of_pos (mul_pos hZ₁_pos hZ₀_pos)]
    have hratio : |Z₁ - Z₀| / Z₁ ≤ 8 * ε := by
      calc |Z₁ - Z₀| / Z₁ ≤ (4 * ε * Z₀) / ((1 / 2) * Z₀) :=
            div_le_div₀ (by positivity) (by simpa [ε, mul_assoc] using hZ.1) (by positivity) hZ.2
        _ = 8 * ε := by field_simp [hZ₀_pos.ne']; ring
    calc |Z₁ - Z₀| / (Z₁ * Z₀) * ‖∫ x₀, postWeight τ x x₀ • g x₀ ∂P₀‖
        = (|Z₁ - Z₀| / Z₁) * (Z₀⁻¹ * ‖∫ x₀, postWeight τ x x₀ • g x₀ ∂P₀‖) := by ring
      _ ≤ (8 * ε) * (M * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x)) :=
          mul_le_mul hratio hnorm_w0g (by positivity) (by positivity)
      _ = 8 * ε * M * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x) := by ring
  have hint_abs : Integrable (fun x₀ ↦ |postWeight τm y x₀ - postWeight τ x x₀| * ‖g x₀‖) P₀ := by
    refine ((hint_w1g.sub hint_w0g).norm).congr (ae_of_all _ fun x₀ ↦ ?_)
    change ‖postWeight τm y x₀ • g x₀ - postWeight τ x x₀ • g x₀‖ = _
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  have hG1 : ∫ x₀ in Gset, |postWeight τm y x₀ - postWeight τ x x₀| * ‖g x₀‖ ∂P₀ ≤
      2 * ε * M * Z₀ * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x) := by
    have hmono := setIntegral_mono_on hint_abs.integrableOn
      (hint_w0v.const_mul (2 * ε * M)).integrableOn hG_meas fun x₀ hx₀ ↦ by
        calc |postWeight τm y x₀ - postWeight τ x x₀| * ‖g x₀‖
            ≤ (2 * ε * postWeight τ x x₀) * (M * ‖x - √(1 - τ) • x₀‖ ^ k) :=
              mul_le_mul (hpw.2.1 x₀ hx₀) (hg_bd x₀) (norm_nonneg _)
                (mul_nonneg (by positivity) (postWeight_pos τ x x₀).le)
          _ = 2 * ε * M * (postWeight τ x x₀ * ‖x - √(1 - τ) • x₀‖ ^ k) := by ring
    refine hmono.trans ((setIntegral_le_integral (hint_w0v.const_mul (2 * ε * M))
      (ae_of_all _ fun x₀ ↦ mul_nonneg (by positivity)
        (mul_nonneg (postWeight_pos τ x x₀).le (by positivity)))).trans_eq ?_)
    rw [integral_const_mul, ← hpost_eq]; field_simp [hZ₀_pos.ne']
  have hG2 : ∫ x₀ in Gsetᶜ, |postWeight τm y x₀ - postWeight τ x x₀| * ‖g x₀‖ ∂P₀ ≤
      2 * M * Z₀ * q * (2 ^ k * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2)) := by
    have htail := tail_postWeight_moment_le P₀ hd hT hC₀ hC₁ hStep hC₂ ht₁ ht₂ hx k
    have htail_mul : ∫ x₀ in Gsetᶜ, postWeight τ x x₀ * ‖x - √(1 - τ) • x₀‖ ^ k ∂P₀ ≤
        Z₀ * (q * (2 ^ k * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2))) := by
      have h1 := mul_le_mul_of_nonneg_left htail hZ₀_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hZ₀_pos.ne', one_mul] at h1
    have hmono := setIntegral_mono_on hint_abs.integrableOn
      (hint_w0v.const_mul (2 * M)).integrableOn hG_meas.compl fun x₀ _ ↦ by
        calc |postWeight τm y x₀ - postWeight τ x x₀| * ‖g x₀‖
            ≤ (2 * postWeight τ x x₀) * (M * ‖x - √(1 - τ) • x₀‖ ^ k) :=
              mul_le_mul (hpw.2.2 x₀) (hg_bd x₀) (norm_nonneg _)
                (mul_nonneg zero_le_two (postWeight_pos τ x x₀).le)
          _ = 2 * M * (postWeight τ x x₀ * ‖x - √(1 - τ) • x₀‖ ^ k) := by ring
    refine hmono.trans ?_
    rw [integral_const_mul]
    calc 2 * M * ∫ x₀ in Gsetᶜ, postWeight τ x x₀ * ‖x - √(1 - τ) • x₀‖ ^ k ∂P₀
        ≤ 2 * M * (Z₀ * (q * (2 ^ k * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2)))) :=
          mul_le_mul_of_nonneg_left htail_mul (by positivity)
      _ = 2 * M * Z₀ * q * (2 ^ k * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2)) := by ring
  have hterm1 : ‖Z₁⁻¹ • ∫ x₀, (postWeight τm y x₀ - postWeight τ x x₀) • g x₀ ∂P₀‖ ≤
      4 * ε * M * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x) +
      4 * q * M * (2 ^ k * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2)) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZ₁_pos.le)]
    have hinv : Z₁⁻¹ ≤ 2 * Z₀⁻¹ := by
      rw [show 2 * Z₀⁻¹ = ((1 / 2) * Z₀)⁻¹ by field_simp [hZ₀_pos.ne']]
      exact (inv_le_inv₀ hZ₁_pos (by positivity)).mpr hZ.2
    have hint_le : ‖∫ x₀, (postWeight τm y x₀ - postWeight τ x x₀) • g x₀ ∂P₀‖ ≤
        ∫ x₀, |postWeight τm y x₀ - postWeight τ x x₀| * ‖g x₀‖ ∂P₀ := by
      refine (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_))
      change ‖(postWeight τm y x₀ - postWeight τ x x₀) • g x₀‖ = _
      rw [norm_smul, Real.norm_eq_abs]
    rw [← integral_add_compl hG_meas hint_abs] at hint_le
    calc Z₁⁻¹ * ‖∫ x₀, (postWeight τm y x₀ - postWeight τ x x₀) • g x₀ ∂P₀‖
        ≤ (2 * Z₀⁻¹) * (2 * ε * M * Z₀ * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x) +
            2 * M * Z₀ * q * (2 ^ k * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2))) :=
          mul_le_mul hinv (hint_le.trans (add_le_add hG1 hG2)) (norm_nonneg _) (by positivity)
      _ = 4 * ε * M * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x) +
          4 * q * M * (2 ^ k * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2)) := by
          field_simp [hZ₀_pos.ne']; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  linarith [show 12 * compConst C₁ C₂ * q * d * Real.log T * M = 12 * ε * M by dsimp only [ε]; ring]

private lemma integral_centered_V_sq_eq {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hV1 : Integrable V ν)
    (u v : EuclideanSpace ℝ (Fin d)) (hV2 : Integrable (fun x₀ ↦ ⟪u, V x₀⟫ * ⟪v, V x₀⟫) ν) :
    ∫ x₀, ⟪u, V x₀ - ∫ y₀, V y₀ ∂ν⟫ * ⟪v, V x₀ - ∫ y₀, V y₀ ∂ν⟫ ∂ν =
      (∫ x₀, ⟪u, V x₀⟫ * ⟪v, V x₀⟫ ∂ν) - ⟪u, ∫ y₀, V y₀ ∂ν⟫ * ⟪v, ∫ y₀, V y₀ ∂ν⟫ := by
  set η := ∫ y₀, V y₀ ∂ν
  have hw (w) : ⟪w, η⟫ = ∫ x₀, ⟪w, V x₀⟫ ∂ν := (integral_inner (𝕜 := ℝ) hV1 w).symm
  have h1 (c' : ℝ) (w' : EuclideanSpace ℝ (Fin d)) : Integrable (fun x₀ ↦ c' * ⟪w', V x₀⟫) ν :=
    (hV1.const_inner w').const_mul c'
  have hi1 : Integrable (fun x₀ ↦ ⟪u, V x₀⟫ * ⟪v, V x₀⟫ - ⟪u, η⟫ * ⟪v, V x₀⟫) ν :=
    hV2.sub (h1 ⟪u, η⟫ v)
  have hi2 : Integrable (fun x₀ ↦ ⟪v, η⟫ * ⟪u, V x₀⟫ - ⟪u, η⟫ * ⟪v, η⟫) ν :=
    (h1 ⟪v, η⟫ u).sub (integrable_const _)
  rw [show (fun x₀ ↦ ⟪u, V x₀ - η⟫ * ⟪v, V x₀ - η⟫) = fun x₀ ↦
      (⟪u, V x₀⟫ * ⟪v, V x₀⟫ - ⟪u, η⟫ * ⟪v, V x₀⟫) -
      (⟪v, η⟫ * ⟪u, V x₀⟫ - ⟪u, η⟫ * ⟪v, η⟫) from funext fun x₀ ↦ by
        simp only [inner_sub_right]; ring,
    integral_sub hi1 hi2, integral_sub hV2 (h1 ⟪u, η⟫ v),
    integral_sub (h1 ⟪v, η⟫ u) (integrable_const _)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, ← hw]; ring

private lemma cov_posterior_yStarMid_eq {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (x u v : EuclideanSpace ℝ (Fin d)) :
    let a := alpha T C₀ C₁ t
    let τ := tau T C₀ C₁ t
    let τm := tauMid T C₀ C₁ t
    let y := yStarMid P₀ T C₀ C₁ t x
    let V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x₀ ↦ x - √(1 - τ) • x₀
    let η₁ := ∫ x₀, V x₀ ∂(posterior P₀ τm y)
    ⟪u, (a ^ ((3 : ℝ) / 2) • tildeJacobian P₀ τm y) v⟫ =
      -(a ^ ((3 : ℝ) / 2) / τm) * ⟪u, v⟫ + (√a / τm ^ 2) *
        ((∫ x₀, ⟪u, V x₀⟫ * ⟪v, V x₀⟫ ∂(posterior P₀ τm y)) - ⟪u, η₁⟫ * ⟪v, η₁⟫) := by
  intro a τ τm y V η₁
  have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have ha_lt : a < 1 := alpha_lt_one hT hC₀ hC₁ hStep ht₂
  have hτ_pos : 0 < τ := tau_pos hT hC₀ hC₁ hStep t
  have hτ_lt : τ < 1 := tau_lt_one hT hC₀ hC₁ hStep t
  have hτm_ge : (1 / 2) * τ ≤ τm := tauMid_ge_half_tau hT hC₀ hC₁ hStep ht₁
  have hτm_pos : 0 < τm := by linarith
  have hτm : τm ∈ Set.Ioo 0 1 := ⟨hτm_pos, (tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂).trans hτ_lt⟩
  have : IsProbabilityMeasure (posterior P₀ τm y) := isProbabilityMeasure_posterior P₀ hτm y
  set w := ((1 - a) / (2 * a)) • tildeScore P₀ τ x
  have hV_eq : V = fun x₀ ↦ √a • (y - √(1 - τm) • x₀) - w := funext fun x₀ ↦ by
    have h := postWeight_yStarMid_exponent_eq P₀ hT hC₀ hC₁ hStep ht₁ x x₀
    dsimp only [V, y, a, τ, τm, w] at h ⊢
    rw [h, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr ha_pos).ne', one_smul,
      add_sub_cancel_right]
  have hV_int1 : Integrable V (posterior P₀ τm y) := by
    rw [hV_eq]; exact ((integrable_V_posterior P₀ hτm_pos y).smul √a).sub (integrable_const w)
  have hV_int2 : Integrable (fun x₀ ↦ ⟪u, V x₀⟫ * ⟪v, V x₀⟫) (posterior P₀ τm y) := by
    have hV_bd (x₀) : ‖V x₀‖ ^ 2 ≤ 2 * ‖y - √(1 - τm) • x₀‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      have hnorm : ‖V x₀‖ ≤ ‖y - √(1 - τm) • x₀‖ + ‖w‖ := by
        rw [congrFun hV_eq x₀]
        refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg a)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr ha_lt.le)
      nlinarith [sq_nonneg (‖y - √(1 - τm) • x₀‖ - ‖w‖), norm_nonneg (V x₀)]
    refine (((integrable_sub_smul_pow_posterior P₀ hτm_pos y 2).const_mul 2).add
      (integrable_const (2 * ‖w‖ ^ 2)) |>.const_mul (‖u‖ * ‖v‖)).mono'
      (by fun_prop : Continuous fun x₀ ↦ ⟪u, V x₀⟫ * ⟪v, V x₀⟫).aestronglyMeasurable
      (ae_of_all _ fun x₀ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hcs : |⟪u, V x₀⟫| * |⟪v, V x₀⟫| ≤ (‖u‖ * ‖v‖) * ‖V x₀‖ ^ 2 := by
      rw [sq]; exact (mul_le_mul (abs_real_inner_le_norm u (V x₀)) (abs_real_inner_le_norm v (V x₀))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact hcs.trans (mul_le_mul_of_nonneg_left (hV_bd x₀) (by positivity))
  have hV'_cent (x₀ : EuclideanSpace ℝ (Fin d)) :
      (y - √(1 - τm) • x₀) - ∫ y₀, (y - √(1 - τm) • y₀) ∂(posterior P₀ τm y) =
        (√a)⁻¹ • (V x₀ - η₁) := by
    have hpt : (fun y₀ ↦ y - √(1 - τm) • y₀) = fun y₀ ↦ (√a)⁻¹ • (V y₀ + w) := funext fun y₀ ↦
      postWeight_yStarMid_exponent_eq P₀ hT hC₀ hC₁ hStep ht₁ x y₀
    have hint_eq : ∫ y₀, (y - √(1 - τm) • y₀) ∂(posterior P₀ τm y) = (√a)⁻¹ • (η₁ + w) := by
      rw [hpt, integral_smul, integral_add hV_int1 (integrable_const w), integral_const,
        probReal_univ, one_smul]
    rw [hint_eq, congrFun hpt x₀, ← smul_sub, add_sub_add_right_eq_sub]
  rw [smul_apply, inner_smul_right, tildeJacobian_eq_covariance P₀ hτm y u v]
  have hcent_int : ∫ x₀, ⟪u, (y - √(1 - τm) • x₀) -
        ∫ y₀, (y - √(1 - τm) • y₀) ∂(posterior P₀ τm y)⟫ *
        ⟪v, (y - √(1 - τm) • x₀) - ∫ y₀, (y - √(1 - τm) • y₀) ∂(posterior P₀ τm y)⟫
        ∂(posterior P₀ τm y) =
      a⁻¹ * ((∫ x₀, ⟪u, V x₀⟫ * ⟪v, V x₀⟫ ∂(posterior P₀ τm y)) - ⟪u, η₁⟫ * ⟪v, η₁⟫) := by
    simp_rw [hV'_cent, inner_smul_right]
    have hmul_eq : (fun x₀ ↦ (√a)⁻¹ * ⟪u, V x₀ - η₁⟫ * ((√a)⁻¹ * ⟪v, V x₀ - η₁⟫)) =
        fun x₀ ↦ a⁻¹ * (⟪u, V x₀ - η₁⟫ * ⟪v, V x₀ - η₁⟫) := funext fun x₀ ↦ by
      rw [show (√a)⁻¹ * ⟪u, V x₀ - η₁⟫ * ((√a)⁻¹ * ⟪v, V x₀ - η₁⟫) =
        ((√a)⁻¹ ^ 2) * (⟪u, V x₀ - η₁⟫ * ⟪v, V x₀ - η₁⟫) by ring, inv_pow,
        Real.sq_sqrt ha_pos.le]
    rw [hmul_eq, integral_const_mul, integral_centered_V_sq_eq V hV_int1 u v hV_int2]
  have ha_pow : a ^ ((3 : ℝ) / 2) * a⁻¹ = √a := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add ha_pos]; norm_num
  rw [hcent_int, mul_add, inv_pow]
  calc a ^ ((3 : ℝ) / 2) * (-τm⁻¹ * ⟪u, v⟫) + a ^ ((3 : ℝ) / 2) * ((τm ^ 2)⁻¹ * (a⁻¹ *
          ((∫ x₀, ⟪u, V x₀⟫ * ⟪v, V x₀⟫ ∂(posterior P₀ τm y)) - ⟪u, η₁⟫ * ⟪v, η₁⟫)))
      = -(a ^ ((3 : ℝ) / 2) / τm) * ⟪u, v⟫ + ((a ^ ((3 : ℝ) / 2) * a⁻¹) / τm ^ 2) *
          ((∫ x₀, ⟪u, V x₀⟫ * ⟪v, V x₀⟫ ∂(posterior P₀ τm y)) - ⟪u, η₁⟫ * ⟪v, η₁⟫) := by ring
    _ = _ := by rw [ha_pow]

private lemma cov_posterior_base_eq {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x u v : EuclideanSpace ℝ (Fin d)) :
    let V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x₀ ↦ x - √(1 - τ) • x₀
    let η₀ := ∫ x₀, V x₀ ∂(posterior P₀ τ x)
    ⟪u, tildeJacobian P₀ τ x v⟫ = -τ⁻¹ * ⟪u, v⟫ + (τ ^ 2)⁻¹ *
      ((∫ x₀, ⟪u, V x₀⟫ * ⟪v, V x₀⟫ ∂(posterior P₀ τ x)) - ⟪u, η₀⟫ * ⟪v, η₀⟫) := by
  intro V η₀
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  have hV_int : Integrable V (posterior P₀ τ x) := integrable_V_posterior P₀ hτ.1 x
  have hV2 : Integrable (fun x₀ ↦ ⟪u, V x₀⟫ * ⟪v, V x₀⟫) (posterior P₀ τ x) :=
    integrable_posterior_of_poly P₀ hτ.1 (by fun_prop) (k := 2) (C := ‖u‖ * ‖v‖) x fun x₀ ↦ by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact (mul_le_mul (abs_real_inner_le_norm u (V x₀)) (abs_real_inner_le_norm v (V x₀))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [tildeJacobian_eq_covariance P₀ hτ x u v, inv_pow,
    integral_centered_V_sq_eq V hV_int u v hV2]

private lemma jac_inner_diff_bound {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (x u v : EuclideanSpace ℝ (Fin d)) {M₁ M₂ K_η K_S : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hKη : 0 ≤ K_η)
    (hmom2 : ∫ x₀, ‖x - √(1 - tau T C₀ C₁ t) • x₀‖ ^ 2 ∂(posterior P₀ (tau T C₀ C₁ t) x) ≤
      M₂ * (d * tau T C₀ C₁ t * Real.log T))
    (hη₀_bd : ‖∫ x₀, (x - √(1 - tau T C₀ C₁ t) • x₀) ∂(posterior P₀ (tau T C₀ C₁ t) x)‖ ≤
      M₁ * √(d * tau T C₀ C₁ t * Real.log T))
    (hη_diff : ‖(∫ x₀, (x - √(1 - tau T C₀ C₁ t) • x₀)
        ∂(posterior P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x))) -
      (∫ x₀, (x - √(1 - tau T C₀ C₁ t) • x₀) ∂(posterior P₀ (tau T C₀ C₁ t) x))‖ ≤
      K_η * ((1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t) *
        (d * Real.log T) ^ ((3 : ℝ) / 2) * √(tau T C₀ C₁ t))
    (hη₁_bd : ‖∫ x₀, (x - √(1 - tau T C₀ C₁ t) • x₀)
        ∂(posterior P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x))‖ ≤
      (K_η + M₁) * √(d * Real.log T) * √(tau T C₀ C₁ t))
    (hS_diff : |(∫ x₀, ⟪u, x - √(1 - tau T C₀ C₁ t) • x₀⟫ *
        ⟪v, x - √(1 - tau T C₀ C₁ t) • x₀⟫
        ∂(posterior P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x))) -
      (∫ x₀, ⟪u, x - √(1 - tau T C₀ C₁ t) • x₀⟫ *
        ⟪v, x - √(1 - tau T C₀ C₁ t) • x₀⟫ ∂(posterior P₀ (tau T C₀ C₁ t) x))| ≤
      K_S * (1 - alpha T C₀ C₁ t) * ((d : ℝ) * Real.log T) ^ 2 * (‖u‖ * ‖v‖)) :
    |⟪u, ((alpha T C₀ C₁ t ^ ((3 : ℝ) / 2) •
        tildeJacobian P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
        tildeJacobian P₀ (tau T C₀ C₁ t) x) v)⟫| ≤
      (24 + 4 * K_S + 4 * K_η * (K_η + 2 * M₁) + 24 * (M₂ + M₁ ^ 2)) *
        (1 - alpha T C₀ C₁ t) * ((d : ℝ) * Real.log T / tau T C₀ C₁ t) ^ 2 * ‖u‖ * ‖v‖ := by
  set a := alpha T C₀ C₁ t; set τ := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t
  set y := yStarMid P₀ T C₀ C₁ t x; set q := (1 - a) / τ
  set V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x₀ ↦ x - √(1 - τ) • x₀
  set η₀ := ∫ x₀, V x₀ ∂(posterior P₀ τ x); set η₁ := ∫ x₀, V x₀ ∂(posterior P₀ τm y)
  set S₁ := ∫ x₀, ⟪u, V x₀⟫ * ⟪v, V x₀⟫ ∂(posterior P₀ τm y)
  set S₀ := ∫ x₀, ⟪u, V x₀⟫ * ⟪v, V x₀⟫ ∂(posterior P₀ τ x)
  have ha_lt : a < 1 := alpha_lt_one hT hC₀ hC₁ hStep ht₂
  have hτ : τ ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀ hC₁ hStep t, tau_lt_one hT hC₀ hC₁ hStep t⟩
  have hτ_pos : 0 < τ := hτ.1
  have hτm_ge : (1 / 2) * τ ≤ τm := tauMid_ge_half_tau hT hC₀ hC₁ hStep ht₁
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hdlog_ge : (1 / 2 : ℝ) ≤ (d : ℝ) * Real.log T := by nlinarith
  have hdlog_pos : 0 < (d : ℝ) * Real.log T := by linarith
  have hqτ : q * τ = 1 - a := div_mul_cancel₀ _ hτ_pos.ne'
  have h4d : 1 ≤ 4 * ((d : ℝ) * Real.log T) ^ 2 := by nlinarith
  have hsqa_τm : √a / τm ^ 2 ≤ 4 / τ ^ 2 := by
    calc √a / τm ^ 2 ≤ 1 / ((1 / 2) * τ) ^ 2 :=
          div_le_div₀ zero_le_one (Real.sqrt_le_one.mpr ha_lt.le) (by positivity)
            (pow_le_pow_left₀ (by positivity) hτm_ge 2)
      _ = 4 / τ ^ 2 := by field_simp [hτ_pos.ne']; ring
  have hdecomp : ⟪u, ((a ^ ((3 : ℝ) / 2) • tildeJacobian P₀ τm y - tildeJacobian P₀ τ x) v)⟫ =
      -(a ^ ((3 : ℝ) / 2) / τm - τ⁻¹) * ⟪u, v⟫ +
      (√a / τm ^ 2) * (S₁ - S₀) -
      (√a / τm ^ 2) * (⟪u, η₁⟫ * ⟪v, η₁⟫ - ⟪u, η₀⟫ * ⟪v, η₀⟫) +
      (√a / τm ^ 2 - (τ ^ 2)⁻¹) * (S₀ - ⟪u, η₀⟫ * ⟪v, η₀⟫) := by
    rw [sub_apply, inner_sub_right, cov_posterior_yStarMid_eq P₀ hT hC₀ hC₁ hStep ht₁ ht₂ x u v,
      cov_posterior_base_eq P₀ hτ x u v]; ring
  have hB1 : |-(a ^ ((3 : ℝ) / 2) / τm - τ⁻¹) * ⟪u, v⟫| ≤
      24 * (1 - a) * ((d : ℝ) * Real.log T / τ) ^ 2 * ‖u‖ * ‖v‖ := by
    rw [abs_mul, abs_neg]
    have h1 := abs_alpha_rpow_div_tauMid_sub_inv_tau_le hT hC₀ hC₁ hStep ht₁ ht₂
    have hτ_le : 6 * (1 - a) / τ ^ 2 ≤ 24 * (1 - a) * ((d : ℝ) * Real.log T / τ) ^ 2 := by
      rw [div_pow, show 24 * (1 - a) * (((d : ℝ) * Real.log T) ^ 2 / τ ^ 2) =
        6 * (1 - a) * (4 * ((d : ℝ) * Real.log T) ^ 2) / τ ^ 2 by ring]
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by linarith : 0 ≤ 6 * (1 - a)) h4d) (sq_nonneg τ)
    calc |a ^ ((3 : ℝ) / 2) / τm - τ⁻¹| * |⟪u, v⟫|
        ≤ (6 * (1 - a) / τ ^ 2) * (‖u‖ * ‖v‖) :=
          mul_le_mul h1 (abs_real_inner_le_norm u v) (abs_nonneg _) (by positivity)
      _ ≤ (24 * (1 - a) * ((d : ℝ) * Real.log T / τ) ^ 2) * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_right hτ_le (by positivity)
      _ = 24 * (1 - a) * ((d : ℝ) * Real.log T / τ) ^ 2 * ‖u‖ * ‖v‖ := by ring
  have hB2 : |(√a / τm ^ 2) * (S₁ - S₀)| ≤
      4 * K_S * (1 - a) * ((d : ℝ) * Real.log T / τ) ^ 2 * ‖u‖ * ‖v‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (√a / τm ^ 2) * |S₁ - S₀|
        ≤ (4 / τ ^ 2) * (K_S * (1 - a) * ((d : ℝ) * Real.log T) ^ 2 * (‖u‖ * ‖v‖)) :=
          mul_le_mul hsqa_τm hS_diff (abs_nonneg _) (by positivity)
      _ = 4 * K_S * (1 - a) * ((d : ℝ) * Real.log T / τ) ^ 2 * ‖u‖ * ‖v‖ := by rw [div_pow]; ring
  have hB3 : |(√a / τm ^ 2) * (⟪u, η₁⟫ * ⟪v, η₁⟫ - ⟪u, η₀⟫ * ⟪v, η₀⟫)| ≤
      4 * K_η * (K_η + 2 * M₁) * (1 - a) * ((d : ℝ) * Real.log T / τ) ^ 2 * ‖u‖ * ‖v‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hη_abs : |⟪u, η₁⟫ * ⟪v, η₁⟫ - ⟪u, η₀⟫ * ⟪v, η₀⟫| ≤
        ‖u‖ * ‖v‖ * ‖η₁ - η₀‖ * (‖η₁‖ + ‖η₀‖) := by
      rw [show ⟪u, η₁⟫ * ⟪v, η₁⟫ - ⟪u, η₀⟫ * ⟪v, η₀⟫ =
        ⟪u, η₁ - η₀⟫ * ⟪v, η₁⟫ + ⟪u, η₀⟫ * ⟪v, η₁ - η₀⟫ by simp only [inner_sub_right]; ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      have h1 := mul_le_mul (abs_real_inner_le_norm u (η₁ - η₀)) (abs_real_inner_le_norm v η₁)
        (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (abs_real_inner_le_norm u η₀) (abs_real_inner_le_norm v (η₁ - η₀))
        (abs_nonneg _) (by positivity)
      linarith
    have hsqrt_split : √(d * τ * Real.log T) = √(d * Real.log T) * √τ := by
      rw [show d * τ * Real.log T = (d * Real.log T) * τ by ring, Real.sqrt_mul hdlog_pos.le]
    have hη_sum : ‖η₁‖ + ‖η₀‖ ≤ (K_η + 2 * M₁) * √(d * Real.log T) * √τ := by
      have h0 : ‖η₀‖ ≤ M₁ * √(d * Real.log T) * √τ := by
        rw [mul_assoc, ← hsqrt_split]; exact hη₀_bd
      linarith
    have hprod : ‖η₁ - η₀‖ * (‖η₁‖ + ‖η₀‖) ≤
        K_η * (K_η + 2 * M₁) * (1 - a) * ((d : ℝ) * Real.log T) ^ 2 := by
      calc ‖η₁ - η₀‖ * (‖η₁‖ + ‖η₀‖)
          ≤ (K_η * q * (d * Real.log T) ^ ((3 : ℝ) / 2) * √τ) *
              ((K_η + 2 * M₁) * √(d * Real.log T) * √τ) :=
            mul_le_mul hη_diff hη_sum (by positivity) (by positivity)
        _ = K_η * (K_η + 2 * M₁) * (q * (√τ * √τ)) *
              ((d * Real.log T) ^ ((3 : ℝ) / 2) * √(d * Real.log T)) := by ring
        _ = K_η * (K_η + 2 * M₁) * (1 - a) * ((d : ℝ) * Real.log T) ^ 2 := by
            rw [Real.mul_self_sqrt hτ_pos.le, hqτ, Real.sqrt_eq_rpow,
              ← Real.rpow_add hdlog_pos, show (3 : ℝ) / 2 + 1 / 2 = (2 : ℕ) by norm_num,
              Real.rpow_natCast]
    calc (√a / τm ^ 2) * |⟪u, η₁⟫ * ⟪v, η₁⟫ - ⟪u, η₀⟫ * ⟪v, η₀⟫|
        ≤ (4 / τ ^ 2) * (‖u‖ * ‖v‖ * (K_η * (K_η + 2 * M₁) * (1 - a) *
            ((d : ℝ) * Real.log T) ^ 2)) :=
          mul_le_mul hsqa_τm
            ((hη_abs.trans_eq (mul_assoc _ _ _)).trans
              (mul_le_mul_of_nonneg_left hprod (mul_nonneg (norm_nonneg u) (norm_nonneg v))))
            (abs_nonneg _) (by positivity)
      _ = 4 * K_η * (K_η + 2 * M₁) * (1 - a) * ((d : ℝ) * Real.log T / τ) ^ 2 * ‖u‖ * ‖v‖ := by
          rw [div_pow]; ring
  have hB4 : |(√a / τm ^ 2 - (τ ^ 2)⁻¹) * (S₀ - ⟪u, η₀⟫ * ⟪v, η₀⟫)| ≤
      24 * (M₂ + M₁ ^ 2) * (1 - a) * ((d : ℝ) * Real.log T / τ) ^ 2 * ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    have hcoef := abs_sqrt_alpha_div_tauMid_sq_sub_inv_tau_sq_le hT hC₀ hC₁ hStep ht₁ ht₂
    have hS₀_bd : |S₀| ≤ ‖u‖ * ‖v‖ * M₂ * (d * τ * Real.log T) := by
      calc |S₀| ≤ ∫ x₀, |⟪u, V x₀⟫ * ⟪v, V x₀⟫| ∂(posterior P₀ τ x) := abs_integral_le_integral_abs
        _ ≤ ∫ x₀, (‖u‖ * ‖v‖) * ‖V x₀‖ ^ 2 ∂(posterior P₀ τ x) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              ((integrable_sub_smul_pow_posterior P₀ hτ_pos x 2).const_mul (‖u‖ * ‖v‖))
              (ae_of_all _ fun x₀ ↦ ?_)
            dsimp only
            rw [abs_mul, sq]
            exact (mul_le_mul (abs_real_inner_le_norm u (V x₀)) (abs_real_inner_le_norm v (V x₀))
              (abs_nonneg _) (by positivity)).trans_eq (by ring)
        _ = (‖u‖ * ‖v‖) * ∫ x₀, ‖V x₀‖ ^ 2 ∂(posterior P₀ τ x) := integral_const_mul _ _
        _ ≤ (‖u‖ * ‖v‖) * (M₂ * (d * τ * Real.log T)) :=
            mul_le_mul_of_nonneg_left hmom2 (by positivity)
        _ = ‖u‖ * ‖v‖ * M₂ * (d * τ * Real.log T) := by ring
    have hη₀_sq : |⟪u, η₀⟫ * ⟪v, η₀⟫| ≤ ‖u‖ * ‖v‖ * M₁ ^ 2 * (d * τ * Real.log T) := by
      rw [abs_mul]
      have h1 := mul_le_mul (abs_real_inner_le_norm u η₀) (abs_real_inner_le_norm v η₀)
        (abs_nonneg _) (by positivity)
      have h2 : ‖η₀‖ * ‖η₀‖ ≤ (M₁ * √(d * τ * Real.log T)) ^ 2 := by
        rw [sq]; exact mul_le_mul hη₀_bd hη₀_bd (norm_nonneg _) (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
      calc |⟪u, η₀⟫| * |⟪v, η₀⟫| ≤ (‖u‖ * ‖v‖) * (‖η₀‖ * ‖η₀‖) := by linarith
        _ ≤ (‖u‖ * ‖v‖) * (M₁ ^ 2 * (d * τ * Real.log T)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ‖u‖ * ‖v‖ * M₁ ^ 2 * (d * τ * Real.log T) := by ring
    have hsub_bd : |S₀ - ⟪u, η₀⟫ * ⟪v, η₀⟫| ≤
        ‖u‖ * ‖v‖ * (M₂ + M₁ ^ 2) * (d * τ * Real.log T) := by
      have := abs_sub S₀ (⟪u, η₀⟫ * ⟪v, η₀⟫); linarith
    have hd_sq : (d : ℝ) * Real.log T ≤ 2 * ((d : ℝ) * Real.log T) ^ 2 := by nlinarith
    calc |√a / τm ^ 2 - (τ ^ 2)⁻¹| * |S₀ - ⟪u, η₀⟫ * ⟪v, η₀⟫|
        ≤ (12 * (1 - a) / τ ^ 3) * (‖u‖ * ‖v‖ * (M₂ + M₁ ^ 2) * (d * τ * Real.log T)) :=
          mul_le_mul hcoef hsub_bd (abs_nonneg _) (by positivity)
      _ = 12 * (M₂ + M₁ ^ 2) * (1 - a) * ((d : ℝ) * Real.log T) / τ ^ 2 * ‖u‖ * ‖v‖ := by
          field_simp [hτ_pos.ne']
      _ ≤ 12 * (M₂ + M₁ ^ 2) * (1 - a) * (2 * ((d : ℝ) * Real.log T) ^ 2) / τ ^ 2 * ‖u‖ * ‖v‖ := by
          gcongr
      _ = 24 * (M₂ + M₁ ^ 2) * (1 - a) * ((d : ℝ) * Real.log T / τ) ^ 2 * ‖u‖ * ‖v‖ := by
          rw [div_pow]; ring
  rw [hdecomp]
  have htri : ∀ x₁ x₂ x₃ x₄ : ℝ, |x₁ + x₂ - x₃ + x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| :=
    fun x₁ x₂ x₃ x₄ ↦ by
      have h1 := abs_add_le (x₁ + x₂ - x₃) x₄; have h2 := abs_sub (x₁ + x₂) x₃
      have h3 := abs_add_le x₁ x₂; linarith
  exact (htri _ _ _ _).trans (by linarith)

/-- Claim `eq:J-Y-star-mid-X-opnorm`: operator-norm bound on the rescaled Jacobian difference
`‖α_t^{3/2} J_{t-1}(Y_t^{\star,\mathrm{mid}}) - J_t(x)‖ ≤ C (1 - α_t) (d log T / (1 - ᾱ_t))²`
under `-log p̃_{τ_t}(x) ≤ C₂ d log T`. -/
theorem opNorm_alpha_rpow_tildeJacobian_yStarMid_sub_le (C₀ C₁ C₂ : ℝ)
    (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ C > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      (_hd : 1 ≤ d) (_hT : 2 ≤ T)
      (_hSmall : C₁ * d * Real.log T ^ 2 / T ≤ (16 * compConst C₁ C₂)⁻¹)
      {t : ℕ} (_ht₁ : 2 ≤ t) (_ht₂ : t ≤ T) {x : EuclideanSpace ℝ (Fin d)}
      (_hx : -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T),
      ‖(alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) •
          tildeJacobian P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x) -
          tildeJacobian P₀ (tau T C₀ C₁ t) x‖ ≤
        C * (1 - alpha T C₀ C₁ t) *
          ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 2 := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₁_nn : 0 ≤ C₁ := by linarith
  have hC₂_nn : 0 ≤ C₂ := by linarith
  set c := 2 * C₁ + 1; set cc := compConst C₁ C₂
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  set M₁ := (√(2 * c + 6) + 2 * √8) * √C₂; set M₂ := ((2 * c + 6) + 24) * C₂
  set K_η := 12 * cc * M₁ + 64; set K_S := 12 * cc * M₂ + 192
  set C : ℝ := 24 + 4 * K_S + 4 * K_η * (K_η + 2 * M₁) + 24 * (M₂ + M₁ ^ 2)
  have hcc_pos : 0 < cc := compConst_pos hC₁_nn hC₂_nn
  have hM₁_nn : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  have hKη_nn : 0 ≤ K_η := by dsimp only [K_η]; positivity
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun {d T} P₀ _ hd hT hSmall {t} ht₁ ht₂ {x} hx ↦ ?_⟩
  have hStep := step_le_of_small hd hT hC₁_nn hC₂_nn (by norm_num) hSmall
  set a := alpha T C₀ C₁ t; set τ := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t
  set y := yStarMid P₀ T C₀ C₁ t x; set q := (1 - a) / τ
  have ha_lt : a < 1 := alpha_lt_one hT hC₀_pos hC₁ hStep ht₂
  have hτ : τ ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have hτ_pos : 0 < τ := hτ.1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hdlog_ge : (1 / 2 : ℝ) ≤ (d : ℝ) * Real.log T := by nlinarith
  have hdlog_pos : 0 < (d : ℝ) * Real.log T := by linarith
  have hq_nn : 0 ≤ q := div_nonneg (sub_pos.mpr ha_lt).le hτ_pos.le
  have hqd_le : q * d * Real.log T ≤ 1 := by
    have hq_le : q ≤ C₁ * Real.log T / T := by
      dsimp only [q, τ]; rw [tau_def]
      exact one_sub_alpha_div_one_sub_alphaBar_le hT hC₀_pos hC₁ hStep ht₁
    have hcc_ge := compConst_ge_400 hC₁_nn hC₂_nn
    have h1 := mul_le_mul_of_nonneg_right hq_le hdlog_pos.le
    have h2 : C₁ * d * Real.log T ^ 2 / T ≤ 1 :=
      hSmall.trans (by rw [inv_le_one₀ (by positivity)]; linarith)
    linarith [show C₁ * Real.log T / T * (d * Real.log T) = C₁ * d * Real.log T ^ 2 / T by ring,
      show q * (d * Real.log T) = q * d * Real.log T by ring]
  have hmom1 : ∫ x₀, ‖x - √(1 - τ) • x₀‖ ∂(posterior P₀ τ x) ≤ M₁ * √(d * τ * Real.log T) := by
    have h := posterior_sub_smul_pow_le_of_neg_log_density P₀ hd hT hc_nn hC₂
      hτ (tau_rpow_lb hT hC₀ hC₁ hStep t) hx 1
    simp only [pow_one, Nat.cast_one, Nat.factorial_one, ← Real.sqrt_eq_rpow] at h
    refine h.trans_eq ?_
    rw [show C₂ * d * τ * Real.log T = C₂ * (d * τ * Real.log T) by ring,
      Real.sqrt_mul (by positivity)]; dsimp only [M₁]; ring
  have hmom2 : ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ 2 ∂(posterior P₀ τ x) ≤ M₂ * (d * τ * Real.log T) := by
    have h := posterior_sub_smul_pow_le_of_neg_log_density P₀ hd hT hc_nn hC₂
      hτ (tau_rpow_lb hT hC₀ hC₁ hStep t) hx 2
    simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Nat.factorial_two,
      Nat.cast_ofNat] at h
    refine h.trans_eq ?_; dsimp only [M₂]; ring
  set V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x₀ ↦ x - √(1 - τ) • x₀
  set η₀ := ∫ x₀, V x₀ ∂(posterior P₀ τ x)
  set η₁ := ∫ x₀, V x₀ ∂(posterior P₀ τm y)
  have hsqrt_split : √(d * τ * Real.log T) = √(d * Real.log T) * √τ := by
    rw [show d * τ * Real.log T = (d * Real.log T) * τ by ring, Real.sqrt_mul hdlog_pos.le]
  have hpow32 : (d * Real.log T) * √(d * Real.log T) = (d * Real.log T) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hdlog_pos.le (by norm_num)]; norm_num
  have hη₀_bd : ‖η₀‖ ≤ M₁ * √(d * τ * Real.log T) :=
    (norm_integral_le_integral_norm _).trans hmom1
  have hη_diff : ‖η₁ - η₀‖ ≤ K_η * q * (d * Real.log T) ^ ((3 : ℝ) / 2) * √τ := by
    have h := norm_posterior_yStarMid_sub_le P₀ hd hT hC₀ hC₁ hC₂ hSmall ht₁ ht₂ hx 1
      (g := V) (by fun_prop) (M := 1) zero_le_one (fun x₀ ↦ by dsimp only [V, τ]; simp)
    simp only [pow_one, mul_one, Nat.cast_one, Nat.factorial_one, ← Real.sqrt_eq_rpow] at h
    have h1 : 12 * cc * q * d * Real.log T * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ∂(posterior P₀ τ x) ≤
        12 * cc * M₁ * q * (d * Real.log T) ^ ((3 : ℝ) / 2) * √τ := by
      calc 12 * cc * q * d * Real.log T * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ∂(posterior P₀ τ x)
          ≤ 12 * cc * q * d * Real.log T * (M₁ * (√(d * Real.log T) * √τ)) := by
            rw [← hsqrt_split]; exact mul_le_mul_of_nonneg_left hmom1 (by positivity)
        _ = 12 * cc * M₁ * q * ((d * Real.log T) * √(d * Real.log T)) * √τ := by ring
        _ = 12 * cc * M₁ * q * (d * Real.log T) ^ ((3 : ℝ) / 2) * √τ := by rw [hpow32]
    have hge14 : (1 / 4 : ℝ) ≤ (d * Real.log T) ^ ((3 : ℝ) / 2) := by
      have h12 : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (d * Real.log T) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (by norm_num) hdlog_ge (by positivity)
      have h4 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      linarith
    have h2 : 4 * q * (2 * (1 + 1) * √τ) ≤ 64 * q * (d * Real.log T) ^ ((3 : ℝ) / 2) * √τ := by
      have h16 : 16 ≤ 64 * (d * Real.log T) ^ ((3 : ℝ) / 2) := by linarith
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h16 hq_nn) (Real.sqrt_nonneg τ)
      linarith
    exact (h.trans (add_le_add h1 h2)).trans_eq (by dsimp only [K_η]; ring)
  have hη₁_bd : ‖η₁‖ ≤ (K_η + M₁) * √(d * Real.log T) * √τ := by
    have htri : ‖η₁‖ ≤ ‖η₁ - η₀‖ + ‖η₀‖ := by simpa using norm_add_le (η₁ - η₀) η₀
    have hdiff2 : K_η * q * (d * Real.log T) ^ ((3 : ℝ) / 2) * √τ ≤
        K_η * √(d * Real.log T) * √τ := by
      rw [← hpow32, show K_η * q * (d * Real.log T * √(d * Real.log T)) * √τ =
        (q * d * Real.log T) * (K_η * √(d * Real.log T) * √τ) by ring]
      exact mul_le_of_le_one_left (by positivity) hqd_le
    have hη₀_bd' : ‖η₀‖ ≤ M₁ * √(d * τ * Real.log T) := hη₀_bd
    rw [hsqrt_split, ← mul_assoc] at hη₀_bd'
    linarith [htri, hη_diff, hη₀_bd']
  have hS_diff (u v : EuclideanSpace ℝ (Fin d)) :
      |(∫ x₀, ⟪u, V x₀⟫ * ⟪v, V x₀⟫ ∂(posterior P₀ τm y)) -
        (∫ x₀, ⟪u, V x₀⟫ * ⟪v, V x₀⟫ ∂(posterior P₀ τ x))| ≤
        K_S * (1 - a) * ((d : ℝ) * Real.log T) ^ 2 * (‖u‖ * ‖v‖) := by
    have hS := norm_posterior_yStarMid_sub_le P₀ hd hT hC₀ hC₁ hC₂ hSmall ht₁ ht₂ hx 2
      (g := fun x₀ ↦ ⟪u, V x₀⟫ * ⟪v, V x₀⟫) (by fun_prop) (M := ‖u‖ * ‖v‖) (by positivity)
      fun x₀ ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        dsimp only [V, τ]
        exact (mul_le_mul (abs_real_inner_le_norm u _) (abs_real_inner_le_norm v _)
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
    simp only [Real.norm_eq_abs, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
      Nat.factorial_two, Nat.cast_ofNat] at hS
    have hqτ : q * τ = 1 - a := div_mul_cancel₀ _ hτ_pos.ne'
    have ht1 : 12 * cc * q * d * Real.log T * (‖u‖ * ‖v‖) *
        ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ 2 ∂(posterior P₀ τ x) ≤
        12 * cc * M₂ * (1 - a) * ((d : ℝ) * Real.log T) ^ 2 * (‖u‖ * ‖v‖) := by
      calc _ ≤ 12 * cc * q * d * Real.log T * (‖u‖ * ‖v‖) * (M₂ * (d * τ * Real.log T)) :=
            mul_le_mul_of_nonneg_left hmom2 (by positivity)
        _ = 12 * cc * M₂ * (q * τ) * ((d : ℝ) * Real.log T) ^ 2 * (‖u‖ * ‖v‖) := by ring
        _ = 12 * cc * M₂ * (1 - a) * ((d : ℝ) * Real.log T) ^ 2 * (‖u‖ * ‖v‖) := by rw [hqτ]
    have ht2 : 4 * q * (‖u‖ * ‖v‖) * (2 ^ 2 * (1 + 2) * τ) ≤
        192 * (1 - a) * ((d : ℝ) * Real.log T) ^ 2 * (‖u‖ * ‖v‖) := by
      rw [show 4 * q * (‖u‖ * ‖v‖) * (2 ^ 2 * (1 + 2) * τ) =
        48 * (q * τ) * (1 * (‖u‖ * ‖v‖)) by ring, hqτ]
      have h4d : 1 ≤ 4 * ((d : ℝ) * Real.log T) ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h4d (mul_nonneg (norm_nonneg u) (norm_nonneg v)))
        (by linarith : 0 ≤ 48 * (1 - a))).trans_eq (by ring)
    exact (hS.trans (add_le_add ht1 ht2)).trans_eq (by dsimp only [K_S]; ring)
  set B := C * (1 - a) * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ 2
  have hB_nn : 0 ≤ B := by dsimp only [B]; rw [← tau_def T C₀ C₁ t]; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hB_nn fun v ↦ ?_
  set Tv := (a ^ ((3 : ℝ) / 2) • tildeJacobian P₀ τm y - tildeJacobian P₀ τ x) v
  by_cases hTv : ‖Tv‖ = 0
  · rw [hTv]; exact mul_nonneg hB_nn (norm_nonneg v)
  · have hsq : ‖Tv‖ * ‖Tv‖ ≤ (B * ‖v‖) * ‖Tv‖ := by
      have h1 := jac_inner_diff_bound P₀ hd hT hC₀_pos hC₁ hStep ht₁ ht₂ x Tv v
        hM₁_nn hM₂_nn hKη_nn hmom2 hη₀_bd hη_diff hη₁_bd (hS_diff Tv v)
      rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖Tv‖), sq] at h1
      exact h1.trans_eq (by dsimp only [B, C]; rw [← tau_def T C₀ C₁ t]; ring)
    exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTv))

end JacobianComparison

end

end Papers.arxiv_2410_23285
