module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Imoto, Tetsuo Deguchi, "Exact Bethe
   quantum numbers of the massive XXZ chain in the two down-spin sector", arXiv:2409.05362 (v1),
   https://arxiv.org/abs/2409.05362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05362.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Difference Function, Rapidities Equivalence, and Monotonicity

This module formalizes Sections 3 and 4.1 (`sec: lamb1-lamb2`,
`sec:monotonicity_of_the_height_function`) of Imoto and Deguchi (`arXiv:2409.05362v1`):

- Denominator `mu2TanDen` of the second-rapidity tangent and its non-singularity equivalence
  `mu2TanDen_ne_zero_iff`.
- Equivalence between `SatisfiesLogBAE1` and the second-rapidity formulas `generalMu2`
  (`satisfiesLogBAE1_iff_generalMu2`) and `mu2` for even $N$ (`satisfiesLogBAE1_iff_mu2`),
  together with the domain characterizations `eq:domain1` and `eq:domain2`
  (`logBAE1_domain_zero_iff`, `logBAE1_domain_one_iff`).
- Derivative and strict antitonicity of `diffP` (`phaseADeriv`, `hasDerivAt_mu2`,
  `hasDerivAt_diffP`, `deriv_diffP_neg`, `deriv_diffP_eq_paperForm`, `strictAntiOn_diffP`).
-/

public section

namespace Papers.arxiv_2409_05362

open Filter

private lemma cos_pos_Ioo {x : ℝ} (h1 : -Real.pi / 2 < x) (h2 : x < Real.pi / 2) :
    0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩

private lemma tan_pos_Ioo {x : ℝ} (h1 : 0 < x) (h2 : x < Real.pi / 2) : 0 < Real.tan x := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith))
    (cos_pos_Ioo (by linarith [Real.pi_pos]) h2)

private lemma neg_one_zpow_ne (m : ℤ) : (-1 : ℝ) ^ m ≠ 0 := zpow_ne_zero m (by norm_num)

private lemma neg_one_zpow_sq (m : ℤ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
  rw [← zpow_add₀ (by norm_num), show m + m = 2 * m by ring, zpow_mul]; norm_num

private lemma mul_neg_one_zpow_mul (m : ℤ) (a : ℝ) : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * a) = a := by
  rw [← mul_assoc, neg_one_zpow_sq, one_mul]

/-- Lower bound $-\pi/2 < \lambda_1^{*J_1}$. -/
lemma lambdaStar_gt_neg_pi_div_two (N : ℕ) (ζ J₁ : ℝ) :
    -Real.pi / 2 < lambdaStar N ζ J₁ := by
  rw [lambdaStar_def, neg_div]; exact Real.neg_pi_div_two_lt_arctan _

/-- Upper bound $\lambda_1^{*J_1} < \pi/2$. -/
lemma lambdaStar_lt_pi_div_two (N : ℕ) (ζ J₁ : ℝ) :
    lambdaStar N ζ J₁ < Real.pi / 2 := by
  rw [lambdaStar_def]; exact Real.arctan_lt_pi_div_two _

/-- Evaluating `phaseA` at $\arctan(\tanh(\zeta/2) \tan\theta)$ for $\theta \in (-\pi/2, \pi/2)$. -/
lemma phaseA_arctan_tanh_mul_tan {N : ℕ} {ζ θ : ℝ} (hζ : 0 < ζ)
    (h1 : -Real.pi / 2 < θ) (h2 : θ < Real.pi / 2) :
    phaseA N ζ (Real.arctan (Real.tanh (ζ / 2) * Real.tan θ)) = (N : ℝ) * θ := by
  rw [phaseA_def, Real.tan_arctan, mul_div_cancel_left₀ _ (tanh_half_mem_Ioo hζ).1.ne',
    Real.arctan_tan (by linarith) h2]

/-- Evaluating `phaseA` at $\lambda_1^{*J_1}$ when $\frac{\pi}{N}(J_1 + \frac{1}{2}) \in
(-\pi/2, \pi/2)$. -/
lemma phaseA_lambdaStar {N : ℕ} (hN : 0 < N) {ζ J₁ : ℝ} (hζ : 0 < ζ)
    (h1 : -Real.pi / 2 < Real.pi / N * (J₁ + 1 / 2))
    (h2 : Real.pi / N * (J₁ + 1 / 2) < Real.pi / 2) :
    phaseA N ζ (lambdaStar N ζ J₁) = Real.pi * (J₁ + 1 / 2) := by
  rw [lambdaStar_def, phaseA_arctan_tanh_mul_tan hζ h1 h2]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']

/-- Continuity of `phaseA N ζ` on $(-\pi/2, \pi/2)$. -/
lemma continuousOn_phaseA {N : ℕ} {ζ : ℝ} (hζ : 0 < ζ) :
    ContinuousOn (phaseA N ζ) (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :=
  fun _ hμ ↦ (hasDerivAt_phaseA hζ (cos_pos_Ioo hμ.1 hμ.2).ne').continuousAt.continuousWithinAt

/-! ## Section 3: Denominator, BAE1 Equivalence, and Rapidities Domains -/

/-- Denominator $\sin A - \tan\mu_1 \tanh\zeta \cos A$ of `mu2Tan`, where $A = \mathrm{phaseA}$. -/
noncomputable def mu2TanDen (N : ℕ) (ζ μ₁ : ℝ) : ℝ :=
  Real.sin (phaseA N ζ μ₁) - Real.tan μ₁ * Real.tanh ζ * Real.cos (phaseA N ζ μ₁)

/-- Definitional expansion of `mu2TanDen`. -/
lemma mu2TanDen_def (N : ℕ) (ζ μ₁ : ℝ) :
    mu2TanDen N ζ μ₁ =
      Real.sin (phaseA N ζ μ₁) - Real.tan μ₁ * Real.tanh ζ * Real.cos (phaseA N ζ μ₁) := by
  rfl

/-- Continuity of `mu2TanDen N ζ` on $(-\pi/2, \pi/2)$. -/
lemma continuousOn_mu2TanDen {N : ℕ} {ζ : ℝ} (hζ : 0 < ζ) :
    ContinuousOn (mu2TanDen N ζ) (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := by
  have hfun : mu2TanDen N ζ = fun μ ↦
      Real.sin (phaseA N ζ μ) - Real.tan μ * Real.tanh ζ * Real.cos (phaseA N ζ μ) := by
    funext μ; exact mu2TanDen_def N ζ μ
  have htan : ContinuousOn Real.tan (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :=
    Real.continuousOn_tan.mono fun _ hμ ↦ (cos_pos_Ioo hμ.1 hμ.2).ne'
  rw [hfun]
  exact (Real.continuous_sin.comp_continuousOn (continuousOn_phaseA hζ)).sub
    ((htan.mul continuousOn_const).mul
      (Real.continuous_cos.comp_continuousOn (continuousOn_phaseA hζ)))

/-- Non-vanishing of `mu2TanDen` is equivalent to the paper's non-singularity condition
$\tan\mu_1 (\tanh\zeta / \tan A) - 1 \ne 0$ whenever $\sin A \ne 0$ and $\cos A \ne 0$. -/
theorem mu2TanDen_ne_zero_iff {N : ℕ} {ζ μ₁ : ℝ} (hsin : Real.sin (phaseA N ζ μ₁) ≠ 0)
    (hcos : Real.cos (phaseA N ζ μ₁) ≠ 0) :
    mu2TanDen N ζ μ₁ ≠ 0 ↔
      Real.tan μ₁ * (Real.tanh ζ / Real.tan (phaseA N ζ μ₁)) - 1 ≠ 0 := by
  rw [mu2TanDen_def, Real.tan_eq_sin_div_cos (phaseA N ζ μ₁)]
  set s := Real.sin (phaseA N ζ μ₁)
  set c := Real.cos (phaseA N ζ μ₁)
  have hdiv : Real.tanh ζ / (s / c) = Real.tanh ζ * c / s := by field_simp [hsin, hcos]
  rw [hdiv, show Real.tan μ₁ * (Real.tanh ζ * c / s) - 1 =
      -(s - Real.tan μ₁ * Real.tanh ζ * c) / s by field_simp [hsin]; ring,
    neg_div, neg_ne_zero]
  simp [hsin]

private lemma tan_sub_eq_of_mem_Ioo {μ₁ μ₂ : ℝ}
    (h1 : μ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (h2 : μ₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hcd : Real.cos (μ₁ - μ₂) ≠ 0) :
    1 + Real.tan μ₁ * Real.tan μ₂ ≠ 0 ∧
      Real.tan (μ₁ - μ₂) = (Real.tan μ₁ - Real.tan μ₂) / (1 + Real.tan μ₁ * Real.tan μ₂) := by
  have hc1 : Real.cos μ₁ ≠ 0 := (cos_pos_Ioo h1.1 h1.2).ne'
  have hc2 : Real.cos μ₂ ≠ 0 := (cos_pos_Ioo h2.1 h2.2).ne'
  have hcos_sub : Real.cos (μ₁ - μ₂) =
      Real.cos μ₁ * Real.cos μ₂ * (1 + Real.tan μ₁ * Real.tan μ₂) := by
    rw [Real.cos_sub, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]; field_simp [hc1, hc2]
  have hden : 1 + Real.tan μ₁ * Real.tan μ₂ ≠ 0 := fun h0 ↦ hcd (by rw [hcos_sub, h0, mul_zero])
  refine ⟨hden, ?_⟩
  rw [Real.tan_eq_sin_div_cos, Real.sin_sub, hcos_sub, Real.tan_eq_sin_div_cos,
    Real.tan_eq_sin_div_cos]
  field_simp [hc1, hc2, hden]

private lemma satisfiesLogBAE1_iff_tan_theta {N : ℕ} (hN : 0 < N) {ζ J₁ μ₁ μ₂ : ℝ} :
    SatisfiesLogBAE1 N ζ J₁ μ₁ μ₂ ↔
      (-Real.pi / 2 < phaseA N ζ μ₁ - Real.pi * J₁ - Real.pi * (gaussFloor (μ₁ - μ₂) : ℝ) ∧
        phaseA N ζ μ₁ - Real.pi * J₁ - Real.pi * (gaussFloor (μ₁ - μ₂) : ℝ) < Real.pi / 2) ∧
        Real.tan (μ₁ - μ₂) / Real.tanh ζ =
          Real.tan (phaseA N ζ μ₁ - Real.pi * J₁ - Real.pi * (gaussFloor (μ₁ - μ₂) : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [satisfiesLogBAE1_iff]
  set θ := phaseA N ζ μ₁ - Real.pi * J₁ - Real.pi * (gaussFloor (μ₁ - μ₂) : ℝ)
  have hMul : 2 * Real.arctan (Real.tan μ₁ / Real.tanh (ζ / 2)) =
      2 * Real.pi / N * J₁ + 2 / (N : ℝ) * Real.arctan (Real.tan (μ₁ - μ₂) / Real.tanh ζ) +
        2 * Real.pi / N * (gaussFloor (μ₁ - μ₂) : ℝ) ↔
      Real.arctan (Real.tan (μ₁ - μ₂) / Real.tanh ζ) = θ := by
    have hA : (N : ℝ) / 2 * (2 * Real.arctan (Real.tan μ₁ / Real.tanh (ζ / 2))) =
        phaseA N ζ μ₁ := by rw [phaseA_def]; ring
    constructor <;> intro h
    · have h1 := congr_arg (fun t ↦ (N : ℝ) / 2 * t) h
      have hr : (N : ℝ) / 2 * (2 * Real.pi / N * J₁ +
          2 / (N : ℝ) * Real.arctan (Real.tan (μ₁ - μ₂) / Real.tanh ζ) +
          2 * Real.pi / N * (gaussFloor (μ₁ - μ₂) : ℝ)) =
          Real.pi * J₁ + Real.arctan (Real.tan (μ₁ - μ₂) / Real.tanh ζ) +
            Real.pi * (gaussFloor (μ₁ - μ₂) : ℝ) := by field_simp [hNne]
      linarith
    · have h1 := congr_arg (fun t ↦ 2 / (N : ℝ) * t) h
      have h2 : 2 * Real.arctan (Real.tan μ₁ / Real.tanh (ζ / 2)) =
          2 / (N : ℝ) * phaseA N ζ μ₁ := by rw [phaseA_def]; field_simp [hNne]
      have hr : 2 / (N : ℝ) * θ = 2 / (N : ℝ) * phaseA N ζ μ₁ - 2 * Real.pi / N * J₁ -
          2 * Real.pi / N * (gaussFloor (μ₁ - μ₂) : ℝ) := by dsimp [θ]; field_simp [hNne]
      linarith
  rw [hMul]
  constructor
  · intro h; rw [← h]
    exact ⟨⟨by rw [neg_div]; exact Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩,
      (Real.tan_arctan _).symm⟩
  · rintro ⟨⟨hlo, hhi⟩, htan⟩; rw [htan, Real.arctan_tan (by linarith) hhi]

/-- General-parity equivalence between `SatisfiesLogBAE1` and `generalMu2` for all $N \ge 1$. -/
theorem satisfiesLogBAE1_iff_generalMu2 {N : ℕ} (hN : 0 < N) {ζ J₁ μ₁ μ₂ : ℝ} (hζ : 0 < ζ)
    (h1 : μ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (h2 : μ₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hcd : Real.cos (μ₁ - μ₂) ≠ 0)
    (hden : Real.cos (phaseA N ζ μ₁ - Real.pi * J₁) +
      Real.tan μ₁ * Real.tanh ζ * Real.sin (phaseA N ζ μ₁ - Real.pi * J₁) ≠ 0) :
    SatisfiesLogBAE1 N ζ J₁ μ₁ μ₂ ↔
      μ₂ = generalMu2 N ζ J₁ μ₁ ∧
        -Real.pi / 2 < phaseA N ζ μ₁ - Real.pi * J₁ - Real.pi * (gaussFloor (μ₁ - μ₂) : ℝ) ∧
        phaseA N ζ μ₁ - Real.pi * J₁ - Real.pi * (gaussFloor (μ₁ - μ₂) : ℝ) < Real.pi / 2 := by
  rw [satisfiesLogBAE1_iff_tan_theta hN]
  set g : ℤ := gaussFloor (μ₁ - μ₂)
  set θ₀ : ℝ := phaseA N ζ μ₁ - Real.pi * J₁
  set θ : ℝ := θ₀ - Real.pi * (g : ℝ)
  have hθ : θ = θ₀ - (g : ℝ) * Real.pi := by dsimp [θ]; ring
  have hcos_θ : Real.cos θ = (-1 : ℝ) ^ g * Real.cos θ₀ := by rw [hθ, Real.cos_sub_int_mul_pi]
  have hsin_θ : Real.sin θ = (-1 : ℝ) ^ g * Real.sin θ₀ := by rw [hθ, Real.sin_sub_int_mul_pi]
  rcases tan_sub_eq_of_mem_Ioo h1 h2 hcd with ⟨h1t, htan_sub⟩
  have hcos₀_of : -Real.pi / 2 < θ → θ < Real.pi / 2 → Real.cos θ₀ ≠ 0 := fun hlo hhi h0 ↦ by
    have := cos_pos_Ioo hlo hhi; rw [h0, mul_zero] at hcos_θ; linarith
  have htanθ_of : -Real.pi / 2 < θ → θ < Real.pi / 2 → Real.tan θ = Real.sin θ₀ / Real.cos θ₀ :=
    fun _ _ ↦ by
      rw [Real.tan_eq_sin_div_cos, hsin_θ, hcos_θ, mul_div_mul_left _ _ (neg_one_zpow_ne g)]
  have h1tz : (1 + Real.tan μ₁ * Real.tan μ₂) * Real.tanh ζ ≠ 0 :=
    mul_ne_zero h1t (tanh_mem_Ioo hζ).1.ne'
  constructor
  · rintro ⟨⟨hlo, hhi⟩, htan⟩
    rw [htan_sub, htanθ_of hlo hhi, div_div, div_eq_div_iff h1tz (hcos₀_of hlo hhi)] at htan
    have htan2 : Real.tan μ₂ = (Real.tan μ₁ * Real.cos θ₀ - Real.tanh ζ * Real.sin θ₀) /
        (Real.cos θ₀ + Real.tan μ₁ * Real.tanh ζ * Real.sin θ₀) := by
      rw [eq_div_iff hden]; linarith
    have hmu2 : μ₂ = generalMu2 N ζ J₁ μ₁ := by
      rw [generalMu2_def]; dsimp only [θ₀] at htan2
      rw [← htan2, Real.arctan_tan (by linarith [h2.1]) h2.2]
    exact ⟨hmu2, hlo, hhi⟩
  · rintro ⟨hmu2, hlo, hhi⟩
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    have h2' := (eq_div_iff hden).mp
      (by rw [hmu2, generalMu2_def, Real.tan_arctan] : Real.tan μ₂ =
        (Real.tan μ₁ * Real.cos θ₀ - Real.tanh ζ * Real.sin θ₀) /
          (Real.cos θ₀ + Real.tan μ₁ * Real.tanh ζ * Real.sin θ₀))
    rw [htan_sub, htanθ_of hlo hhi, div_div, div_eq_div_iff h1tz (hcos₀_of hlo hhi)]; linarith

/-- For even $N$, positive $\zeta$, and valid quantum number $J_1$, the first logarithmic BAE
holds at $(\mu_1, \mu_2) \in (-\pi/2, \pi/2)^2$ (with $\cos(\mu_1 - \mu_2) \ne 0$ and
`mu2TanDen N ζ μ₁ ≠ 0`) if and only if $\mu_2 = \mu_2(\mu_1)$ and the phase difference
lies in $(-\pi/2, \pi/2)$. -/
theorem satisfiesLogBAE1_iff_mu2 {N : ℕ} (hN : 0 < N) (hNeven : Even N) {ζ J₁ μ₁ μ₂ : ℝ}
    (hζ : 0 < ζ) (hJ₁ : IsValidBQN N J₁)
    (h1 : μ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (h2 : μ₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hcd : Real.cos (μ₁ - μ₂) ≠ 0) (hden : mu2TanDen N ζ μ₁ ≠ 0) :
    SatisfiesLogBAE1 N ζ J₁ μ₁ μ₂ ↔
      μ₂ = mu2 N ζ μ₁ ∧
        -Real.pi / 2 < phaseA N ζ μ₁ - Real.pi * J₁ - Real.pi * (gaussFloor (μ₁ - μ₂) : ℝ) ∧
        phaseA N ζ μ₁ - Real.pi * J₁ - Real.pi * (gaussFloor (μ₁ - μ₂) : ℝ) < Real.pi / 2 := by
  have hden' : Real.cos (phaseA N ζ μ₁ - Real.pi * J₁) +
      Real.tan μ₁ * Real.tanh ζ * Real.sin (phaseA N ζ μ₁ - Real.pi * J₁) ≠ 0 := by
    rcases (isValidBQN_even_iff hNeven J₁).mp hJ₁ with ⟨m, rfl⟩
    rw [show phaseA N ζ μ₁ - Real.pi * ((m : ℝ) + 1 / 2) =
        (phaseA N ζ μ₁ - Real.pi / 2) - (m : ℝ) * Real.pi by ring,
      Real.cos_sub_int_mul_pi, Real.sin_sub_int_mul_pi, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two, show (-1 : ℝ) ^ m * Real.sin (phaseA N ζ μ₁) +
        Real.tan μ₁ * Real.tanh ζ * ((-1 : ℝ) ^ m * -Real.cos (phaseA N ζ μ₁)) =
        (-1 : ℝ) ^ m * mu2TanDen N ζ μ₁ by rw [mu2TanDen_def]; ring]
    exact mul_ne_zero (neg_one_zpow_ne m) hden
  rw [satisfiesLogBAE1_iff_generalMu2 hN hζ h1 h2 hcd hden', generalMu2_eq_mu2 hNeven hJ₁]

private lemma phaseA_sub_pi_mul_mem_Ioo_iff {N : ℕ} (hN : 0 < N) {ζ k μ₁ : ℝ} (hζ : 0 < ζ)
    (ha : Real.pi / N * (k - 1 / 2) ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hb : Real.pi / N * (k + 1 / 2) ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    (-Real.pi / 2 < phaseA N ζ μ₁ - Real.pi * k ∧
        phaseA N ζ μ₁ - Real.pi * k < Real.pi / 2) ↔
      Real.tanh (ζ / 2) * Real.tan (Real.pi / N * (k - 1 / 2)) < Real.tan μ₁ ∧
        Real.tan μ₁ < Real.tanh (ζ / 2) * Real.tan (Real.pi / N * (k + 1 / 2)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htpos : 0 < Real.tanh (ζ / 2) := (tanh_half_mem_Ioo hζ).1
  set u := Real.tan μ₁ / Real.tanh (ζ / 2)
  have hstep1 : (-Real.pi / 2 < phaseA N ζ μ₁ - Real.pi * k ∧
      phaseA N ζ μ₁ - Real.pi * k < Real.pi / 2) ↔
      (Real.pi / N * (k - 1 / 2) < Real.arctan u ∧ Real.arctan u < Real.pi / N * (k + 1 / 2)) := by
    have hEq1 : (N : ℝ) * (Real.pi / N * (k - 1 / 2)) = Real.pi * k - Real.pi / 2 := by
      field_simp [hNpos.ne']
    have hEq2 : (N : ℝ) * (Real.pi / N * (k + 1 / 2)) = Real.pi * k + Real.pi / 2 := by
      field_simp [hNpos.ne']
    rw [phaseA_def]
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨lt_of_mul_lt_mul_left (by linarith) hNpos.le,
        lt_of_mul_lt_mul_left (by linarith) hNpos.le⟩
    · exact ⟨by nlinarith [mul_lt_mul_of_pos_left h1 hNpos],
        by nlinarith [mul_lt_mul_of_pos_left h2 hNpos]⟩
  have harc : Real.arctan u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan u, Real.arctan_lt_pi_div_two u⟩
  have ha' : Real.pi / N * (k - 1 / 2) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    simpa [neg_div] using ha
  have hb' : Real.pi / N * (k + 1 / 2) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    simpa [neg_div] using hb
  have hstep2 : (Real.pi / N * (k - 1 / 2) < Real.arctan u ∧
      Real.arctan u < Real.pi / N * (k + 1 / 2)) ↔
      (Real.tan (Real.pi / N * (k - 1 / 2)) < u ∧ u < Real.tan (Real.pi / N * (k + 1 / 2))) := by
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨by simpa [Real.tan_arctan] using Real.strictMonoOn_tan ha' harc h1,
        by simpa [Real.tan_arctan] using Real.strictMonoOn_tan harc hb' h2⟩
    · exact ⟨by have h := Real.arctan_strictMono h1; rwa [Real.arctan_tan ha'.1 ha'.2] at h,
        by have h := Real.arctan_strictMono h2; rwa [Real.arctan_tan hb'.1 hb'.2] at h⟩
  rw [hstep1, hstep2]
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨by simpa [mul_comm] using (lt_div_iff₀ htpos).mp h1,
      by simpa [mul_comm] using (div_lt_iff₀ htpos).mp h2⟩
  · exact ⟨(lt_div_iff₀ htpos).mpr (by simpa [mul_comm] using h1),
      (div_lt_iff₀ htpos).mpr (by simpa [mul_comm] using h2)⟩

/-- Domain characterization for $\mu_1 - \mu_2 \in (-\pi/2, \pi/2)$: in this region
`gaussFloor (μ₁ - μ₂) = 0` and the phase condition holds if and only if
$\tanh(\zeta/2)\tan(\frac{\pi}{N}(J_1 - \frac{1}{2})) < \tan\mu_1
  < \tanh(\zeta/2)\tan(\frac{\pi}{N}(J_1 + \frac{1}{2}))$. -/
theorem logBAE1_domain_zero_iff {N : ℕ} (hN : 0 < N) {ζ J₁ μ₁ μ₂ : ℝ} (hζ : 0 < ζ)
    (hdiff : μ₁ - μ₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (ha : Real.pi / N * (J₁ - 1 / 2) ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hb : Real.pi / N * (J₁ + 1 / 2) ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    gaussFloor (μ₁ - μ₂) = 0 ∧
      ((-Real.pi / 2 < phaseA N ζ μ₁ - Real.pi * J₁ - Real.pi * (gaussFloor (μ₁ - μ₂) : ℝ) ∧
          phaseA N ζ μ₁ - Real.pi * J₁ - Real.pi * (gaussFloor (μ₁ - μ₂) : ℝ) < Real.pi / 2) ↔
        Real.tanh (ζ / 2) * Real.tan (Real.pi / N * (J₁ - 1 / 2)) < Real.tan μ₁ ∧
          Real.tan μ₁ < Real.tanh (ζ / 2) * Real.tan (Real.pi / N * (J₁ + 1 / 2))) := by
  have hg := gaussFloor_eq_zero hdiff.1 hdiff.2
  refine ⟨hg, ?_⟩
  rw [hg, Int.cast_zero, mul_zero, sub_zero]
  exact phaseA_sub_pi_mul_mem_Ioo_iff hN hζ ha hb

/-- Domain characterization for $\mu_1 - \mu_2 \in (\pi/2, \pi)$: in this region
`gaussFloor (μ₁ - μ₂) = 1` and the phase condition holds if and only if
$\tanh(\zeta/2)\tan(\frac{\pi}{N}(J_1 + \frac{1}{2})) < \tan\mu_1
  < \tanh(\zeta/2)\tan(\frac{\pi}{N}(J_1 + \frac{3}{2}))$. -/
theorem logBAE1_domain_one_iff {N : ℕ} (hN : 0 < N) {ζ J₁ μ₁ μ₂ : ℝ} (hζ : 0 < ζ)
    (hdiff : μ₁ - μ₂ ∈ Set.Ioo (Real.pi / 2) Real.pi)
    (ha : Real.pi / N * (J₁ + 1 / 2) ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hb : Real.pi / N * (J₁ + 3 / 2) ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    gaussFloor (μ₁ - μ₂) = 1 ∧
      ((-Real.pi / 2 < phaseA N ζ μ₁ - Real.pi * J₁ - Real.pi * (gaussFloor (μ₁ - μ₂) : ℝ) ∧
          phaseA N ζ μ₁ - Real.pi * J₁ - Real.pi * (gaussFloor (μ₁ - μ₂) : ℝ) < Real.pi / 2) ↔
        Real.tanh (ζ / 2) * Real.tan (Real.pi / N * (J₁ + 1 / 2)) < Real.tan μ₁ ∧
          Real.tan μ₁ < Real.tanh (ζ / 2) * Real.tan (Real.pi / N * (J₁ + 3 / 2))) := by
  have hg := gaussFloor_eq_one hdiff.1 (lt_trans hdiff.2 (by linarith [Real.pi_pos]))
  refine ⟨hg, ?_⟩
  rw [hg, Int.cast_one, mul_one,
    show phaseA N ζ μ₁ - Real.pi * J₁ - Real.pi = phaseA N ζ μ₁ - Real.pi * (J₁ + 1) by ring]
  have hJ1 : (J₁ + 1) - 1 / 2 = J₁ + 1 / 2 := by ring
  have hJ2 : (J₁ + 1) + 1 / 2 = J₁ + 3 / 2 := by ring
  have hres := phaseA_sub_pi_mul_mem_Ioo_iff hN hζ (by rwa [hJ1]) (by rwa [hJ2]) (μ₁ := μ₁)
  rwa [hJ1, hJ2] at hres

/-! ## Section 4.1: Derivative and Strict Monotonicity of `diffP` -/

/-- Derivative of `phaseA N ζ` at $\mu \in (-\pi/2, \pi/2)$:
$A'(N, \zeta, \mu) = N \frac{\tanh(\zeta/2)(1 + \tan^2\mu)}{\tanh^2(\zeta/2) + \tan^2\mu}$. -/
noncomputable def phaseADeriv (N : ℕ) (ζ μ : ℝ) : ℝ :=
  (N : ℝ) * (Real.tanh (ζ / 2) * (1 + Real.tan μ ^ 2) /
    (Real.tanh (ζ / 2) ^ 2 + Real.tan μ ^ 2))

/-- Definitional expansion of `phaseADeriv`. -/
lemma phaseADeriv_def (N : ℕ) (ζ μ : ℝ) :
    phaseADeriv N ζ μ =
      (N : ℝ) * (Real.tanh (ζ / 2) * (1 + Real.tan μ ^ 2) /
        (Real.tanh (ζ / 2) ^ 2 + Real.tan μ ^ 2)) := by
  rfl

/-- For $N \ge 1$ and $\zeta > 0$, `phaseADeriv N ζ μ > 0`. -/
lemma phaseADeriv_pos {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ) (μ : ℝ) :
    0 < phaseADeriv N ζ μ := by
  rw [phaseADeriv_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht : 0 < Real.tanh (ζ / 2) := (tanh_half_mem_Ioo hζ).1
  have hden : 0 < Real.tanh (ζ / 2) ^ 2 + Real.tan μ ^ 2 := by positivity
  have hnum : 0 < Real.tanh (ζ / 2) * (1 + Real.tan μ ^ 2) := by positivity
  exact mul_pos hNpos (div_pos hnum hden)

private lemma sin_sq_add_tanh_sq_mul_cos_sq_pos {ζ : ℝ} (hζ : 0 < ζ) (A : ℝ) :
    0 < Real.sin A ^ 2 + Real.tanh ζ ^ 2 * Real.cos A ^ 2 := by
  have ht : 0 < Real.tanh ζ := (tanh_mem_Ioo hζ).1
  have h1 : Real.sin A ^ 2 + Real.cos A ^ 2 = 1 := Real.sin_sq_add_cos_sq A
  by_cases hc : Real.cos A = 0
  · have hs : Real.sin A ^ 2 = 1 := by rw [hc] at h1; linarith
    have hnn : 0 ≤ Real.tanh ζ ^ 2 * Real.cos A ^ 2 := by positivity
    linarith
  · have hpos : 0 < Real.tanh ζ ^ 2 * Real.cos A ^ 2 := by positivity
    linarith [sq_nonneg (Real.sin A)]

/-- Derivative of `mu2 N ζ` wherever $\cos\mu_1 \ne 0$ and `mu2TanDen N ζ μ₁ ≠ 0`. -/
theorem hasDerivAt_mu2 {N : ℕ} {ζ μ₁ : ℝ} (hζ : 0 < ζ) (hcos : Real.cos μ₁ ≠ 0)
    (hden : mu2TanDen N ζ μ₁ ≠ 0) :
    HasDerivAt (mu2 N ζ)
      (1 - Real.tanh ζ * phaseADeriv N ζ μ₁ /
        (Real.sin (phaseA N ζ μ₁) ^ 2 + Real.tanh ζ ^ 2 * Real.cos (phaseA N ζ μ₁) ^ 2)) μ₁ := by
  set u := Real.tan μ₁
  set A := phaseA N ζ μ₁
  set s := Real.sin A
  set c := Real.cos A
  set t := Real.tanh ζ
  set A' := phaseADeriv N ζ μ₁
  have hA : HasDerivAt (phaseA N ζ) A' μ₁ := by
    simpa [A', phaseADeriv_def] using hasDerivAt_phaseA (N := N) hζ hcos
  have hu : HasDerivAt Real.tan (1 + u ^ 2) μ₁ := by
    have hsec : 1 / Real.cos μ₁ ^ 2 = 1 + u ^ 2 := by
      dsimp [u]; rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos]; linarith [Real.sin_sq_add_cos_sq μ₁]
    have h := Real.hasDerivAt_tan hcos; rwa [hsec] at h
  have hs : HasDerivAt (fun x ↦ Real.sin (phaseA N ζ x)) (c * A') μ₁ :=
    (Real.hasDerivAt_sin A).comp μ₁ hA
  have hc : HasDerivAt (fun x ↦ Real.cos (phaseA N ζ x)) (-s * A') μ₁ := by
    rw [show -s * A' = -Real.sin A * A' by ring]; exact (Real.hasDerivAt_cos A).comp μ₁ hA
  have hDne : s - u * t * c ≠ 0 := by rwa [← mu2TanDen_def N ζ μ₁]
  have hq : HasDerivAt (mu2Tan N ζ)
      ((((1 + u ^ 2) * s + u * (c * A') + t * (-s * A')) * (s - u * t * c) -
        (u * s + t * c) * (c * A' - ((1 + u ^ 2) * t * c + u * t * (-s * A')))) /
        (s - u * t * c) ^ 2) μ₁ :=
    (((hu.mul hs).add (hc.const_mul t)).div (hs.sub ((hu.mul_const t).mul hc))
      hDne).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ mu2Tan_def N ζ x)
  have harc := ((Real.hasDerivAt_arctan (mu2Tan N ζ μ₁)).comp μ₁ hq).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ mu2_def N ζ x)
  refine harc.congr_deriv ?_
  have h1u : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
  have hst : s ^ 2 + t ^ 2 * c ^ 2 ≠ 0 := (sin_sq_add_tanh_sq_mul_cos_sq_pos hζ A).ne'
  have hN_D : (u * s + t * c) ^ 2 + (s - u * t * c) ^ 2 =
      (1 + u ^ 2) * (s ^ 2 + t ^ 2 * c ^ 2) := by ring
  have hderiv_num :
      ((1 + u ^ 2) * s + u * (c * A') + t * (-s * A')) * (s - u * t * c) -
        (u * s + t * c) * (c * A' - ((1 + u ^ 2) * t * c + u * t * (-s * A'))) =
      (1 + u ^ 2) * (s ^ 2 + t ^ 2 * c ^ 2 - t * A') := by
    have h1 := Real.sin_sq_add_cos_sq A
    linear_combination -(1 + u ^ 2) * t * A' * h1
  rw [mu2Tan_def]
  have hden_eq : (1 + ((u * s + t * c) / (s - u * t * c)) ^ 2) * (s - u * t * c) ^ 2 =
      (u * s + t * c) ^ 2 + (s - u * t * c) ^ 2 := by field_simp [hDne]; ring
  rw [div_mul_div_comm, one_mul, hden_eq, hN_D, hderiv_num]
  field_simp [h1u, hst]

/-- Derivative of `diffP N ζ` wherever $\cos\mu_1 \ne 0$ and `mu2TanDen N ζ μ₁ ≠ 0`. -/
theorem hasDerivAt_diffP {N : ℕ} {ζ μ₁ : ℝ} (hζ : 0 < ζ) (hcos : Real.cos μ₁ ≠ 0)
    (hden : mu2TanDen N ζ μ₁ ≠ 0) :
    HasDerivAt (diffP N ζ)
      (-(Real.tanh ζ * phaseADeriv N ζ μ₁) /
        (Real.sin (phaseA N ζ μ₁) ^ 2 + Real.tanh ζ ^ 2 * Real.cos (phaseA N ζ μ₁) ^ 2)) μ₁ :=
  (((hasDerivAt_mu2 (N := N) hζ hcos hden).sub (hasDerivAt_id μ₁)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ diffP_def N ζ x)).congr_deriv (by ring)

/-- For $N \ge 1$ and $\zeta > 0$, the derivative expression of `diffP N ζ` is strictly negative. -/
lemma deriv_diffP_neg {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ) (μ₁ : ℝ) :
    -(Real.tanh ζ * phaseADeriv N ζ μ₁) /
      (Real.sin (phaseA N ζ μ₁) ^ 2 + Real.tanh ζ ^ 2 * Real.cos (phaseA N ζ μ₁) ^ 2) < 0 :=
  div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (tanh_mem_Ioo hζ).1 (phaseADeriv_pos hN hζ μ₁)))
    (sin_sq_add_tanh_sq_mul_cos_sq_pos hζ _)

/-- Equivalence of the `diffP` derivative with the paper's `eq:deriv_p_2` expression
$-\frac{1 + a^2}{(1 + ab)^2 + (a - b)^2} b'$ wherever $\sin A \ne 0$ and $\cos A \ne 0$. -/
theorem deriv_diffP_eq_paperForm {N : ℕ} {ζ μ₁ : ℝ} (hsin : Real.sin (phaseA N ζ μ₁) ≠ 0)
    (hcos : Real.cos (phaseA N ζ μ₁) ≠ 0) :
    -(Real.tanh ζ * phaseADeriv N ζ μ₁) /
      (Real.sin (phaseA N ζ μ₁) ^ 2 + Real.tanh ζ ^ 2 * Real.cos (phaseA N ζ μ₁) ^ 2) =
      -((1 + Real.tan μ₁ ^ 2) /
        ((1 + Real.tan μ₁ * (-Real.tanh ζ / Real.tan (phaseA N ζ μ₁))) ^ 2 +
          (Real.tan μ₁ - (-Real.tanh ζ / Real.tan (phaseA N ζ μ₁))) ^ 2)) *
        (Real.tanh ζ * phaseADeriv N ζ μ₁ / Real.sin (phaseA N ζ μ₁) ^ 2) := by
  set a := Real.tan μ₁
  set s := Real.sin (phaseA N ζ μ₁)
  set c := Real.cos (phaseA N ζ μ₁)
  set t := Real.tanh ζ
  rw [Real.tan_eq_sin_div_cos]
  have hdiv : -t / (s / c) = -t * c / s := by field_simp [hsin, hcos]
  have hden_eq : (1 + a * (-t / (s / c))) ^ 2 + (a - -t / (s / c)) ^ 2 =
      (1 + a ^ 2) * (s ^ 2 + t ^ 2 * c ^ 2) / s ^ 2 := by
    rw [hdiv]; field_simp [hsin]; ring
  rw [hden_eq]
  have h1a : (1 + a ^ 2 : ℝ) ≠ 0 := by positivity
  by_cases hst : s ^ 2 + t ^ 2 * c ^ 2 = 0
  · exact absurd (by nlinarith [sq_nonneg s, sq_nonneg (t * c)] : s = 0) hsin
  · field_simp [hsin, h1a, hst]

/-- On any open subinterval of $(-\pi/2, \pi/2)$ where `mu2TanDen N ζ` never vanishes, `diffP N ζ`
is continuous and strictly decreasing. -/
theorem strictAntiOn_diffP {N : ℕ} (hN : 0 < N) {ζ a b : ℝ} (hζ : 0 < ζ)
    (hsub : Set.Ioo a b ⊆ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hden : ∀ μ ∈ Set.Ioo a b, mu2TanDen N ζ μ ≠ 0) :
    StrictAntiOn (diffP N ζ) (Set.Ioo a b) := by
  have hderiv : ∀ μ ∈ Set.Ioo a b,
      HasDerivAt (diffP N ζ)
        (-(Real.tanh ζ * phaseADeriv N ζ μ) /
          (Real.sin (phaseA N ζ μ) ^ 2 + Real.tanh ζ ^ 2 * Real.cos (phaseA N ζ μ) ^ 2)) μ :=
    fun μ hμ ↦ hasDerivAt_diffP hζ (cos_pos_Ioo (hsub hμ).1 (hsub hμ).2).ne' (hden μ hμ)
  refine strictAntiOn_of_deriv_neg (convex_Ioo a b)
    (fun μ hμ ↦ (hderiv μ hμ).continuousAt.continuousWithinAt) fun μ hμ ↦ ?_
  rw [interior_Ioo] at hμ
  rw [(hderiv μ hμ).deriv]
  exact deriv_diffP_neg hN hζ μ

end Papers.arxiv_2409_05362
