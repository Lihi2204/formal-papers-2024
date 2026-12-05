module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hillen, Maria R. D’Orsogna, Jacob C.
   Mantooth, Alan E. Lindsay, "Mean First Passage Times for Transport Equations",
   arXiv:2404.00400v2, https://arxiv.org/abs/2404.00400v2, DOI: https://doi.org/10.1137/24m1647667.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00400.PolarRadialMFPT

import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Annular Mean First Passage Times under Polar Anisotropy

Formalizes Sections 6.1.2–6.1.4 of Hillen–D'Orsogna–Mantooth–Lindsay
(*Mean First Passage Times for Transport Equations*, arXiv:2404.00400), covering the three
annular boundary-value problems (`ρ < r < R₀`) for uniform `α ∈ (-1, 1)` together with their
radial (`α → 1⁻`), isotropic (`α → 0`), and circular (`α → -1⁺`) limits and ordering relations.

## Main declarations

- `anisotropyBeta`, `planarAnnulus`, and
  `isAnisotropicMFPTSolOn_polarDiffTensor_planarAnnulus_iff`.
- **Inner-circle exit (`T_α(ρ) = 0`, `T'_α(R₀) = 0`)**: `annulusInnerExitMFPT`,
  `annulusInnerExitRadial`, `annulusInnerExitIsotropic`,
  complete `↔` uniqueness, monotonicity/positivity, limits, and radial vs. isotropic comparison.
- **Outer-circle exit (`T'_α(ρ) = 0`, `T_α(R₀) = 0`)**: `annulusOuterExitMFPT`,
  `annulusOuterExitRadial`, `annulusOuterExitIsotropic`,
  complete `↔` uniqueness, positivity, limits (including `diskExitMFPT` as `α → -1⁺`), triple
  ordering chain, and `annulusMidpoint` crossover characterizations.
- **Both-circle exit (`T_α(ρ) = T_α(R₀) = 0`)**: `annulusBothExitMFPT`,
  `annulusBothExitRadial`, `annulusBothExitIsotropic`,
  `annulusBothExitCircLimit`, complete `↔` uniqueness, interior positivity,
  `α = 0` power-ansatz impossibility (`not_exists_annulusBothExit_power_zero`), limits/jump
  discontinuity at `r = ρ`, radial comparisons, and Figure 2 `[Nontrivial]` witnesses.

## Source correspondence

- `main.tex`: Section 6.1.2 (`\label{MFPTgeneral}`,
  `\label{radinner}`, `\label{neuinner}`, `\label{circinner}`), Section 6.1.3 (`\label{radouter}`,
  `\label{neuouter}`, `\label{circouter}`, `r_c = (ρ + R₀) / 2`), Section 6.1.4
  (`\label{radboth}`, `\label{circboth}`, unlabelled `α = 0` formula at L1389), and Figure 2
  (`\label{fig:MFPT_annulus}`).

## Formalization notes

- At `α = 0`, `\eqref{disk2}` (`-(r² / (4 D)) + H₁ + H₂ r^0`) cannot vanish at both `ρ` and `R₀`
  (`0 ≤ ρ < R₀`, `D ≠ 0`), requiring the logarithmic mode `annulusBothExitIsotropic`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_00400

open Filter InnerProductSpace Metric Set Topology

/-! ### 0. Exponent `anisotropyBeta` and Planar Annulus Domain -/
section ExponentAndAnnulus
/-- Anisotropy power exponent `β(α) = 2 α / (1 + α)` appearing in uniform-`α` radial solutions. -/
def anisotropyBeta (α : ℝ) : ℝ := 2 * α / (1 + α)
theorem anisotropyBeta_def (α : ℝ) : anisotropyBeta α = 2 * α / (1 + α) := rfl
/-- Evaluation `anisotropyBeta 0 = 0`. -/
@[simp, grind =] theorem anisotropyBeta_zero : anisotropyBeta 0 = 0 := by simp [anisotropyBeta_def]
/-- Quotient identity `anisotropyBeta α / α = 2 / (1 + α)` for `α ≠ 0`. -/
theorem anisotropyBeta_div_self {α : ℝ} (hα : α ≠ 0) :
    anisotropyBeta α / α = 2 / (1 + α) := by rw [anisotropyBeta_def]; field_simp [hα]
/-- Nonvanishing of `anisotropyBeta α` when `α ≠ 0` and `1 + α ≠ 0`. -/
theorem anisotropyBeta_ne_zero {α : ℝ} (hα0 : α ≠ 0) (hα1 : 1 + α ≠ 0) : anisotropyBeta α ≠ 0 := by
  rw [anisotropyBeta_def]; exact div_ne_zero (mul_ne_zero two_ne_zero hα0) hα1
/-- Sum identity `2 / (1 + α) + anisotropyBeta α = 2` for `1 + α ≠ 0`. -/
theorem two_div_one_add_add_anisotropyBeta {α : ℝ} (hα1 : 1 + α ≠ 0) :
    2 / (1 + α) + anisotropyBeta α = 2 := by rw [anisotropyBeta_def]; field_simp [hα1]
/-- Exponent identity `anisotropyBeta α / α + anisotropyBeta α = 2` for `α ≠ 0`, `1 + α ≠ 0`. -/
theorem anisotropyBeta_div_self_add_anisotropyBeta {α : ℝ} (hα0 : α ≠ 0) (hα1 : 1 + α ≠ 0) :
    anisotropyBeta α / α + anisotropyBeta α = 2 := by
  rw [anisotropyBeta_div_self hα0, two_div_one_add_add_anisotropyBeta hα1]
/-- Upper bound `anisotropyBeta α < 1` for `-1 < α < 1`. -/
theorem anisotropyBeta_lt_one {α : ℝ} (hα1 : 0 < 1 + α) (hαlt : α < 1) :
    anisotropyBeta α < 1 := by rw [anisotropyBeta_def, div_lt_one hα1]; linarith
/-- For `α ∈ (-1, 1)` with `0 < α`, `anisotropyBeta α ∈ (0, 1)`. -/
theorem anisotropyBeta_mem_Ioo {α : ℝ} (hα0 : 0 < α) (hα : α ∈ Ioo (-1) 1) :
    anisotropyBeta α ∈ Ioo 0 1 :=
  ⟨by rw [anisotropyBeta_def]; exact div_pos (by linarith) (by linarith [hα.1]),
    anisotropyBeta_lt_one (by linarith [hα.1]) hα.2⟩
/-- Negativity of `anisotropyBeta α` for `-1 < α < 0`. -/
theorem anisotropyBeta_neg {α : ℝ} (hα0 : α < 0) (hα1 : 0 < 1 + α) : anisotropyBeta α < 0 := by
  rw [anisotropyBeta_def]; exact div_neg_of_neg_of_pos (by linarith) hα1
/-- Strict monotonicity of `anisotropyBeta` on `(-1, ∞)`. -/
theorem strictMonoOn_anisotropyBeta : StrictMonoOn anisotropyBeta (Ioi (-1)) := by
  intro a ha b hb hab
  have ha1 : 0 < 1 + a := by linarith [mem_Ioi.mp ha]
  have hb1 : 0 < 1 + b := by linarith [mem_Ioi.mp hb]
  rw [anisotropyBeta_def, anisotropyBeta_def, ← sub_pos]
  have hsub : 2 * b / (1 + b) - 2 * a / (1 + a) = 2 * (b - a) / ((1 + a) * (1 + b)) := by
    field_simp [ha1.ne', hb1.ne']; ring
  rw [hsub]; exact div_pos (by linarith) (mul_pos ha1 hb1)
private lemma continuousAt_anisotropyBeta {α : ℝ} (hα1 : 1 + α ≠ 0) :
    ContinuousAt anisotropyBeta α := by
  rw [show anisotropyBeta = fun t ↦ 2 * t / (1 + t) from funext anisotropyBeta_def]
  exact (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id) hα1
/-- Left limit `anisotropyBeta α → 1` as `α → 1⁻`. -/
theorem tendsto_anisotropyBeta_nhdsLT_one : Tendsto anisotropyBeta (𝓝[<] 1) (𝓝 1) := by
  have h1 : anisotropyBeta 1 = 1 := by rw [anisotropyBeta_def]; norm_num
  exact (h1 ▸ (continuousAt_anisotropyBeta (by norm_num)).tendsto).mono_left nhdsWithin_le_nhds
/-- Punctured limit `anisotropyBeta α → 0` as `α → 0`. -/
theorem tendsto_anisotropyBeta_nhdsNE_zero : Tendsto anisotropyBeta (𝓝[≠] 0) (𝓝 0) :=
  (anisotropyBeta_zero ▸ (continuousAt_anisotropyBeta (by norm_num)).tendsto).mono_left
    nhdsWithin_le_nhds
private lemma tendsto_anisotropyBeta_nhdsNE_zero_within :
    Tendsto anisotropyBeta (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    tendsto_anisotropyBeta_nhdsNE_zero ?_
  have hIoo : Ioo (-1 / 2 : ℝ) (1 / 2) \ {0} ∈ 𝓝[≠] 0 :=
    sdiff_mem_nhdsWithin_compl (Ioo_mem_nhds (by norm_num) (by norm_num)) {0}
  filter_upwards [hIoo] with α hα using anisotropyBeta_ne_zero hα.2 (by linarith [hα.1.1])
/-- Divergence `anisotropyBeta α → -∞` as `α → -1⁺`. -/
theorem tendsto_anisotropyBeta_nhdsGT_neg_one : Tendsto anisotropyBeta (𝓝[>] (-1)) atBot := by
  have hadd : Tendsto (fun α : ℝ ↦ 1 + α) (𝓝[>] (-1)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun α : ℝ ↦ 1 + α) := by fun_prop
      simpa using (hc.tendsto (-1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact show 0 < 1 + α by linarith [mem_Ioi.mp hα]
  have hneg : Tendsto (fun α : ℝ ↦ -(2 * (1 + α)⁻¹)) (𝓝[>] (-1)) atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_inv_nhdsGT_zero.comp hadd).const_mul_atTop (by norm_num))
  refine ((tendsto_const_nhds (x := (2 : ℝ))).add_atBot hneg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα1 : 1 + α ≠ 0 := by linarith [mem_Ioi.mp hα]
  rw [anisotropyBeta_def]; field_simp [hα1]; ring
/-- Open planar annulus `{x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ∈ Ioo ρ R₀}`. -/
def planarAnnulus (ρ R₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ∈ Ioo ρ R₀}
theorem planarAnnulus_def (ρ R₀ : ℝ) :
    planarAnnulus ρ R₀ = {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ∈ Ioo ρ R₀} := rfl
@[simp, grind =] theorem mem_planarAnnulus_iff (ρ R₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ planarAnnulus ρ R₀ ↔ ‖x‖ ∈ Ioo ρ R₀ := by rw [planarAnnulus_def, Set.mem_ofPred_eq]
/-- Openness of `planarAnnulus ρ R₀` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_planarAnnulus (ρ R₀ : ℝ) : IsOpen (planarAnnulus ρ R₀) :=
  continuous_norm.isOpen_preimage (Ioo ρ R₀) isOpen_Ioo
/-- 2D-to-1D PDE equivalence on `planarAnnulus ρ R₀` for `0 ≤ ρ`. -/
theorem isAnisotropicMFPTSolOn_polarDiffTensor_planarAnnulus_iff {σ μ ρ R₀ : ℝ}
    (hσ : σ ≠ 0) (hμ : μ ≠ 0) (hρ : 0 ≤ ρ) (α : ℝ → ℝ) (u : ℝ → ℝ) :
    IsAnisotropicMFPTSolOn (polarDiffTensor σ μ (fun y ↦ α ‖y‖)) (planarAnnulus ρ R₀)
      (fun y ↦ u ‖y‖) ↔ IsRadialMFPTSolOn α (σ ^ 2 / (2 * μ)) (Ioo ρ R₀) u := by
  rw [planarAnnulus_def]
  exact isAnisotropicMFPTSolOn_polarDiffTensor_iff_isRadialMFPTSolOn hσ hμ α
    (fun (_ : ℝ) (hr : _ ∈ Ioo ρ R₀) ↦ lt_of_le_of_lt hρ hr.1) u
end ExponentAndAnnulus

/-! ### Private Calculus, ODE, and Limit Helpers -/
section Helpers
private lemma isAnisotropic_planar_of_radial {σ μ ρ R₀ : ℝ} (hσ : σ ≠ 0) (hμ : μ ≠ 0)
    (hρ : 0 ≤ ρ) (α : ℝ) {u : ℝ → ℝ}
    (h : IsRadialMFPTSolOn (fun _ ↦ α) (σ ^ 2 / (2 * μ)) (Ioi 0) u) :
    IsAnisotropicMFPTSolOn (polarDiffTensor σ μ (fun _ ↦ α)) (planarAnnulus ρ R₀) (fun x ↦ u ‖x‖) :=
  (isAnisotropicMFPTSolOn_polarDiffTensor_planarAnnulus_iff hσ hμ hρ (fun _ ↦ α) u).mpr
    (h.mono fun _ hr ↦ lt_of_le_of_lt hρ hr.1)
private lemma continuousOn_rpow_Icc {ρ R₀ : ℝ} (hρ : 0 < ρ) (p : ℝ) :
    ContinuousOn (fun r : ℝ ↦ r ^ p) (Icc ρ R₀) :=
  ContinuousOn.rpow_const continuousOn_id fun _ hr ↦ Or.inl (lt_of_lt_of_le hρ hr.1).ne'
private lemma continuousOn_log_div_Icc {ρ R₀ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) :
    ContinuousOn (fun r : ℝ ↦ Real.log (r / c)) (Icc ρ R₀) :=
  Real.continuousOn_log.comp (continuousOn_id.div_const c)
    fun _ hr ↦ (div_pos (lt_of_lt_of_le hρ hr.1) hc).ne'
private lemma eq_endpoints_of_continuousOn {u f : ℝ → ℝ} {ρ R₀ : ℝ} (hρR : ρ < R₀)
    (hu : ContinuousOn u (Icc ρ R₀)) (hf : ContinuousOn f (Icc ρ R₀))
    (heq : ∀ r ∈ Ioo ρ R₀, u r = f r) : f ρ = u ρ ∧ f R₀ = u R₀ := by
  have hev : ∀ c, f =ᶠ[𝓝[Ioo ρ R₀] c] u := fun _ ↦ by
    filter_upwards [self_mem_nhdsWithin] with r hr; exact (heq r hr).symm
  have pt : ∀ c ∈ Icc ρ R₀, (𝓝[Ioo ρ R₀] c).NeBot → f c = u c := fun c hc _ ↦
    tendsto_nhds_unique (((hf.continuousWithinAt hc).tendsto.mono_left
      (nhdsWithin_mono _ Ioo_subset_Icc_self)).congr' (hev c))
      ((hu.continuousWithinAt hc).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
  have hL : (𝓝[Ioo ρ R₀] ρ).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hρR]; infer_instance
  have hR : (𝓝[Ioo ρ R₀] R₀).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hρR]; infer_instance
  exact ⟨pt ρ (left_mem_Icc.mpr hρR.le) hL, pt R₀ (right_mem_Icc.mpr hρR.le) hR⟩
private lemma eq_on_Icc_of_eq_on_Ioo {ρ R₀ : ℝ} (hρR : ρ < R₀) {u f : ℝ → ℝ}
    (hu : ContinuousOn u (Icc ρ R₀)) (hf : ContinuousOn f (Icc ρ R₀))
    (heq : ∀ r ∈ Ioo ρ R₀, u r = f r) : ∀ r ∈ Icc ρ R₀, u r = f r := by
  obtain ⟨hL, hR⟩ := eq_endpoints_of_continuousOn hρR hu hf heq
  intro r hr; rcases hr.1.eq_or_lt with h1 | hr1
  · exact h1 ▸ hL.symm
  · rcases hr.2.eq_or_lt with h2 | hr2
    · exact h2.symm ▸ hR.symm
    · exact heq r ⟨hr1, hr2⟩
private lemma radialSol_congr_Icc {α : ℝ → ℝ} {D ρ R₀ : ℝ} {f u : ℝ → ℝ}
    (hsol : IsRadialMFPTSolOn α D (Ioi 0) f) (hρ : 0 < ρ)
    (heq : ∀ r ∈ Icc ρ R₀, u r = f r) : IsRadialMFPTSolOn α D (Ioo ρ R₀) u := by
  rw [isRadialMFPTSolOn_iff]
  have hIoo : ∀ r ∈ Ioo ρ R₀, u =ᶠ[𝓝 r] f := fun r hr ↦ by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs using heq s (Ioo_subset_Icc_self hs)
  refine ⟨fun r hr ↦ (hsol.1 r (lt_trans hρ hr.1)).congr_of_eventuallyEq (hIoo r hr), fun r hr ↦ ?_⟩
  have hev := hIoo r hr
  have hd2 : (fun s ↦ s * deriv u s) =ᶠ[𝓝 r] fun s ↦ s * deriv f s :=
    hev.deriv.mono fun s hs ↦ by simp [hs]
  rw [radialMFPTOp_apply, hev.deriv_eq, hd2.deriv_eq, ← radialMFPTOp_apply]
  exact hsol.2 r (lt_trans hρ hr.1)
private lemma tendsto_deriv_within_of_eq_on_Icc {ρ R₀ : ℝ} (c : ℝ) {l : Filter ℝ}
    {u f f' : ℝ → ℝ} (hl : l ≤ 𝓟 (Ioo ρ R₀)) (heq : ∀ r ∈ Icc ρ R₀, u r = f r)
    (hfd : ∀ r ∈ Ioo ρ R₀, HasDerivAt f (f' r) r) (hlim : Tendsto f' l (𝓝 (f' c)))
    (hf0 : f' c = 0) : Tendsto (deriv u) l (𝓝 0) := by
  rw [hf0] at hlim; refine hlim.congr' ?_
  filter_upwards [le_principal_iff.mp hl] with r hr
  have hev : u =ᶠ[𝓝 r] f := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs using heq s (Ioo_subset_Icc_self hs)
  rw [hev.deriv_eq, (hfd r hr).deriv]

private lemma uniform_sol_data {D ρ R₀ α : ℝ} (hD : D ≠ 0) (hρ : 0 < ρ) (hρR : ρ < R₀)
    (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) {u : ℝ → ℝ}
    (hsol : IsRadialMFPTSolOn (fun _ ↦ α) D (Ioo ρ R₀) u) (hcont : ContinuousOn u (Icc ρ R₀)) :
    ∃ H₁ H₂ : ℝ, (∀ r ∈ Ioo ρ R₀, u r = -(r ^ 2 / (4 * D)) + H₁ + H₂ * r ^ anisotropyBeta α) ∧
      -(ρ ^ 2 / (4 * D)) + H₁ + H₂ * ρ ^ anisotropyBeta α = u ρ ∧
      -(R₀ ^ 2 / (4 * D)) + H₁ + H₂ * R₀ ^ anisotropyBeta α = u R₀ ∧
      (deriv u =ᶠ[𝓝[>] ρ]
        fun r ↦ -(r / (2 * D)) + H₂ * anisotropyBeta α * r ^ (anisotropyBeta α - 1)) ∧
      (deriv u =ᶠ[𝓝[<] R₀]
        fun r ↦ -(r / (2 * D)) + H₂ * anisotropyBeta α * r ^ (anisotropyBeta α - 1)) := by
  obtain ⟨H₁, H₂, hu⟩ := (isRadialMFPTSolOn_uniform_iff isOpen_Ioo ordConnected_Ioo
    (fun _ h ↦ lt_trans hρ h.1) ⟨(ρ + R₀) / 2, by constructor <;> linarith⟩ hα1 hα0 hD u).mp hsol
  have huβ : ∀ r ∈ Ioo ρ R₀, u r = -(r ^ 2 / (4 * D)) + H₁ + H₂ * r ^ anisotropyBeta α :=
    fun r hr ↦ by simpa [anisotropyBeta_def] using hu r hr
  have hrhs_c : ContinuousOn (fun r : ℝ ↦ -(r ^ 2 / (4 * D)) + H₁ + H₂ * r ^ anisotropyBeta α)
      (Icc ρ R₀) := ((continuousOn_id.pow 2 |>.div_const (4 * D)).neg.add continuousOn_const).add
      (continuousOn_const.mul (continuousOn_rpow_Icc hρ (anisotropyBeta α)))
  have hdu : ∀ r ∈ Ioo ρ R₀, deriv u r =
      -(r / (2 * D)) + H₂ * anisotropyBeta α * r ^ (anisotropyBeta α - 1) := fun r hr ↦ by
    have hev : (fun t : ℝ ↦ -(t ^ 2 / (4 * D)) + H₁ + H₂ * t ^ anisotropyBeta α) =ᶠ[𝓝 r] u := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht; exact (huβ t ht).symm
    have hd := (((hasDerivAt_pow 2 r).div_const (4 * D)).fun_neg.add_const H₁).add
      ((Real.hasDerivAt_rpow_const (Or.inl (lt_trans hρ hr.1).ne')
        (p := anisotropyBeta α)).const_mul H₂)
    rw [← hev.deriv_eq]; convert hd.deriv using 1; ring
  obtain ⟨eqρ, eqR⟩ := eq_endpoints_of_continuousOn hρR hcont hrhs_c huβ
  exact ⟨H₁, H₂, huβ, eqρ, eqR, by filter_upwards [Ioo_mem_nhdsGT hρR] with r hr using hdu r hr,
    by filter_upwards [Ioo_mem_nhdsLT hρR] with r hr using hdu r hr⟩
private lemma uniform_H₂_of_neumann {D α c H₂ : ℝ} {u : ℝ → ℝ} {l : Filter ℝ} [NeBot l]
    (hl : l ≤ 𝓝 c) (hc : 0 < c) (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0)
    (hdu : deriv u =ᶠ[l]
      fun r ↦ -(r / (2 * D)) + H₂ * anisotropyBeta α * r ^ (anisotropyBeta α - 1))
    (hlim : Tendsto (deriv u) l (𝓝 0)) :
    H₂ = c ^ (anisotropyBeta α / α) / (2 * anisotropyBeta α * D) := by
  have hβ : anisotropyBeta α ≠ 0 := anisotropyBeta_ne_zero hα0 hα1
  have hdc : ContinuousAt
      (fun r : ℝ ↦ -(r / (2 * D)) + H₂ * anisotropyBeta α * r ^ (anisotropyBeta α - 1)) c :=
    ((continuousAt_id.div_const (2 * D)).neg).add (continuousAt_const.mul
      (Real.continuousAt_rpow_const c (anisotropyBeta α - 1) (Or.inl hc.ne')))
  have h1 : H₂ * anisotropyBeta α * c ^ (anisotropyBeta α - 1) = c / (2 * D) := by
    have heq := tendsto_nhds_unique ((hdc.tendsto.mono_left hl).congr' hdu.symm) hlim; linarith
  have hexp : (1 : ℝ) + (1 - anisotropyBeta α) = anisotropyBeta α / α := by
    linarith [anisotropyBeta_div_self_add_anisotropyBeta hα0 hα1]
  have hpow : c * c ^ (1 - anisotropyBeta α) = c ^ (anisotropyBeta α / α) := by
    rw [← hexp, Real.rpow_add hc, Real.rpow_one]
  calc H₂ = (H₂ * anisotropyBeta α * c ^ (anisotropyBeta α - 1)) *
        c ^ (1 - anisotropyBeta α) / anisotropyBeta α := by
        rw [mul_assoc (H₂ * anisotropyBeta α), ← Real.rpow_add hc]; simp; field_simp [hβ]
    _ = (c * c ^ (1 - anisotropyBeta α)) / (2 * anisotropyBeta α * D) := by rw [h1]; ring
    _ = c ^ (anisotropyBeta α / α) / (2 * anisotropyBeta α * D) := by rw [hpow]
private lemma isotropic_sol_data {D ρ R₀ : ℝ} (hD : D ≠ 0) (hρ : 0 < ρ) (hρR : ρ < R₀)
    {u : ℝ → ℝ} (hsol : IsRadialMFPTSolOn (fun _ ↦ 0) D (Ioo ρ R₀) u)
    (hcont : ContinuousOn u (Icc ρ R₀)) :
    ∃ H₁ H₂ : ℝ, (∀ r ∈ Ioo ρ R₀, u r = -(r ^ 2 / (4 * D)) + H₁ + H₂ * Real.log r) ∧
      -(ρ ^ 2 / (4 * D)) + H₁ + H₂ * Real.log ρ = u ρ ∧
      -(R₀ ^ 2 / (4 * D)) + H₁ + H₂ * Real.log R₀ = u R₀ ∧
      (deriv u =ᶠ[𝓝[>] ρ] fun r ↦ -(r / (2 * D)) + H₂ * r⁻¹) ∧
      (deriv u =ᶠ[𝓝[<] R₀] fun r ↦ -(r / (2 * D)) + H₂ * r⁻¹) := by
  obtain ⟨H₁, H₂, hu⟩ := (isRadialMFPTSolOn_isotropic_iff isOpen_Ioo ordConnected_Ioo
    (fun _ h ↦ lt_trans hρ h.1) ⟨(ρ + R₀) / 2, by constructor <;> linarith⟩ hD u).mp hsol
  have hrhs_c : ContinuousOn (fun r : ℝ ↦ -(r ^ 2 / (4 * D)) + H₁ + H₂ * Real.log r) (Icc ρ R₀) :=
    ((continuousOn_id.pow 2 |>.div_const (4 * D)).neg.add continuousOn_const).add
      (continuousOn_const.mul (Real.continuousOn_log.mono fun _ h ↦ (lt_of_lt_of_le hρ h.1).ne'))
  have hdu : ∀ r ∈ Ioo ρ R₀, deriv u r = -(r / (2 * D)) + H₂ * r⁻¹ := fun r hr ↦ by
    have hev : (fun t : ℝ ↦ -(t ^ 2 / (4 * D)) + H₁ + H₂ * Real.log t) =ᶠ[𝓝 r] u := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht; exact (hu t ht).symm
    have hd := (((hasDerivAt_pow 2 r).div_const (4 * D)).fun_neg.add_const H₁).add
      ((Real.hasDerivAt_log (lt_trans hρ hr.1).ne').const_mul H₂)
    rw [← hev.deriv_eq]; convert hd.deriv using 1; ring
  obtain ⟨eqρ, eqR⟩ := eq_endpoints_of_continuousOn hρR hcont hrhs_c hu
  exact ⟨H₁, H₂, hu, eqρ, eqR, by filter_upwards [Ioo_mem_nhdsGT hρR] with r hr using hdu r hr,
    by filter_upwards [Ioo_mem_nhdsLT hρR] with r hr using hdu r hr⟩
private lemma isotropic_H₂_of_neumann {D c H₂ : ℝ} {u : ℝ → ℝ} {l : Filter ℝ} [NeBot l]
    (hl : l ≤ 𝓝 c) (hc : 0 < c) (hdu : deriv u =ᶠ[l] fun r ↦ -(r / (2 * D)) + H₂ * r⁻¹)
    (hlim : Tendsto (deriv u) l (𝓝 0)) : H₂ = c ^ 2 / (2 * D) := by
  have hdc : ContinuousAt (fun r : ℝ ↦ -(r / (2 * D)) + H₂ * r⁻¹) c :=
    ((continuousAt_id.div_const (2 * D)).neg).add
      (continuousAt_const.mul (continuousAt_inv₀ hc.ne'))
  have hmul : H₂ * c⁻¹ = c / (2 * D) := by
    have heq := tendsto_nhds_unique ((hdc.tendsto.mono_left hl).congr' hdu.symm) hlim; linarith
  calc H₂ = (H₂ * c⁻¹) * c := by field_simp [hc.ne']
    _ = c ^ 2 / (2 * D) := by rw [hmul]; ring

private lemma strictMonoOn_Icc_of_hasDerivAt_pos {ρ R₀ : ℝ} (f f' : ℝ → ℝ)
    (hc : ContinuousOn f (Icc ρ R₀)) (hd : ∀ r ∈ Ioo ρ R₀, HasDerivAt f (f' r) r)
    (hpos : ∀ r ∈ Ioo ρ R₀, 0 < f' r) : StrictMonoOn f (Icc ρ R₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ρ R₀) hc ?_
  rw [interior_Icc]; intro r hr; rw [(hd r hr).deriv]; exact hpos r hr
private lemma strictAntiOn_Icc_of_hasDerivAt_neg {ρ R₀ : ℝ} (f f' : ℝ → ℝ)
    (hc : ContinuousOn f (Icc ρ R₀)) (hd : ∀ r ∈ Ioo ρ R₀, HasDerivAt f (f' r) r)
    (hneg : ∀ r ∈ Ioo ρ R₀, f' r < 0) : StrictAntiOn f (Icc ρ R₀) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc ρ R₀) hc ?_
  rw [interior_Icc]; intro r hr; rw [(hd r hr).deriv]; exact hneg r hr
private lemma rpow_factor_identity {a r α : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hα0 : α ≠ 0) (hα1 : 1 + α ≠ 0) :
    a ^ (anisotropyBeta α / α) * r ^ (anisotropyBeta α - 1) =
      r * (a / r) ^ (2 - anisotropyBeta α) := by
  let β := anisotropyBeta α
  have h2β : β / α = 2 - β := by linarith [anisotropyBeta_div_self_add_anisotropyBeta hα0 hα1]
  have hinv : r * (r ^ (2 - β))⁻¹ = r ^ (β - 1) := by
    calc r * (r ^ (2 - β))⁻¹ = r ^ (1 : ℝ) * r ^ (-(2 - β)) := by
          rw [Real.rpow_one, Real.rpow_neg hr.le]
      _ = r ^ (β - 1) := by rw [← Real.rpow_add hr]; ring_nf
  rw [show anisotropyBeta α / α = 2 - β from h2β, Real.div_rpow ha.le hr.le, div_eq_mul_inv,
    mul_left_comm, hinv]
private lemma tendsto_const_rpow_comp {a : ℝ} (ha : 0 < a) {l : Filter ℝ} {g : ℝ → ℝ} {b : ℝ}
    (hg : Tendsto g l (𝓝 b)) : Tendsto (fun x ↦ a ^ g x) l (𝓝 (a ^ b)) :=
  (continuousAt_const.rpow continuousAt_id (Or.inl ha.ne')).tendsto.comp hg
private lemma tendsto_rpow_sub_div_nhdsNE_zero {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    Tendsto (fun b : ℝ ↦ (r ^ b - ρ ^ b) / b) (𝓝[≠] 0) (𝓝 (Real.log (r / ρ))) := by
  have hd : HasDerivAt (fun b : ℝ ↦ r ^ b - ρ ^ b) (Real.log r - Real.log ρ) 0 := by
    simpa using ((Real.hasStrictDerivAt_const_rpow hr 0).hasDerivAt).fun_sub
      (Real.hasStrictDerivAt_const_rpow hρ 0).hasDerivAt
  rw [Real.log_div hr.ne' hρ.ne']
  refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b _; simp [slope_def_field, Real.rpow_zero]
private lemma tendsto_rpow_one_sub_div_nhdsNE_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun α : ℝ ↦ (x ^ anisotropyBeta α - 1) / anisotropyBeta α) (𝓝[≠] 0)
      (𝓝 (Real.log x)) := by
  have h : Tendsto (fun α : ℝ ↦ (x ^ anisotropyBeta α - (1 : ℝ) ^ anisotropyBeta α) /
      anisotropyBeta α) (𝓝[≠] 0) (𝓝 (Real.log (x / 1))) :=
    (tendsto_rpow_sub_div_nhdsNE_zero hx one_pos).comp tendsto_anisotropyBeta_nhdsNE_zero_within
  simpa [Real.one_rpow, div_one] using h
private lemma tendsto_rpow_atTop_div_atTop_of_one_lt {a : ℝ} (ha : 1 < a) :
    Tendsto (fun u : ℝ ↦ a ^ u / u) atTop atTop := by
  have hlog : 0 < Real.log a := Real.log_pos ha
  refine (((Real.tendsto_exp_div_pow_atTop 1).comp
    (tendsto_id.const_mul_atTop hlog)).const_mul_atTop hlog).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
  simp only [Function.comp_apply, id_eq, pow_one, Real.rpow_def_of_pos (lt_trans zero_lt_one ha)]
  field_simp [hlog.ne']
private lemma tendsto_rpow_atBot_nhds_zero_of_one_lt {a : ℝ} (ha : 1 < a) :
    Tendsto (fun u : ℝ ↦ a ^ u) atBot (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (Real.log_pos ha))).congr
    fun u ↦ (Real.rpow_def_of_pos (lt_trans zero_lt_one ha) u).symm
private lemma tendsto_rpow_atTop_nhds_zero_of_pos_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun u : ℝ ↦ a ^ u) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (Real.log_neg ha0 ha1))).congr
    fun u ↦ (Real.rpow_def_of_pos ha0 u).symm
private lemma nhdsGT_neg_one_Ioo : Ioo (-1 : ℝ) 0 ∈ 𝓝[>] (-1) := by
  rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (-1 : ℝ) < 0)]; exact self_mem_nhdsWithin
private lemma anisotropyBeta_of_mem_Ioo_neg {α : ℝ} (hα : α ∈ Ioo (-1) 0) :
    anisotropyBeta α ≠ 0 ∧ anisotropyBeta α / α = 2 - anisotropyBeta α :=
  ⟨anisotropyBeta_ne_zero hα.2.ne (by linarith [hα.1]),
    by linarith [anisotropyBeta_div_self_add_anisotropyBeta hα.2.ne (by linarith [hα.1])]⟩
private lemma rpow_ne_rpow_of_lt {ρ R₀ β : ℝ} (hρ : 0 < ρ) (hρR : ρ < R₀) (hβ : β ≠ 0) :
    R₀ ^ β ≠ ρ ^ β := by
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · exact (Real.rpow_lt_rpow_of_neg hρ hρR hneg).ne
  · exact (Real.rpow_lt_rpow hρ.le hρR hpos).ne'
private lemma pow_sq_sub_pow_sq_pos {ρ R₀ : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R₀) :
    0 < R₀ ^ 2 - ρ ^ 2 := by have h : ρ ^ 2 < R₀ ^ 2 := sq_lt_sq' (by linarith) hρR; linarith
private lemma hasDerivAt_sub_const_mul_log_div {a b c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (fun t ↦ t - a - b * Real.log (t / c)) (1 - b / r) r := by
  have hd := ((hasDerivAt_id r).sub_const a).fun_sub
    (((Real.hasDerivAt_log hr.ne').sub_const (Real.log c)).const_mul b)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by simp [div_eq_mul_inv])
  filter_upwards [Ioi_mem_nhds hr] with t ht
  simp [Real.log_div (mem_Ioi.mp ht).ne' hc.ne']

private lemma pos_of_isRadialMFPTSolOn_zero_boundary {α : ℝ → ℝ} {D ρ R₀ : ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) (hρR : ρ < R₀) (hα1 : ∀ r ∈ Ioo ρ R₀, 0 < 1 + α r)
    {u : ℝ → ℝ} (hsol : IsRadialMFPTSolOn α D (Ioo ρ R₀) u)
    (hcont : ContinuousOn u (Icc ρ R₀)) (hρ0 : u ρ = 0) (hR0 : u R₀ = 0) :
    ∀ r ∈ Ioo ρ R₀, 0 < u r := by
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨ρ, left_mem_Icc.mpr hρR.le⟩ hcont
  have hno_interior_min : ∀ s ∈ Ioo ρ R₀, ¬ IsMinOn u (Icc ρ R₀) s := by
    intro s hs hmin
    have hlocal : IsLocalMin u s := hmin.isLocalMin (Icc_mem_nhds hs.1 hs.2)
    have hC2 : ContDiffAt ℝ 2 u s := hsol.1 s hs
    have hd2 : 0 ≤ deriv (deriv u) s :=
      TauCeti.deriv_deriv_nonneg_of_isLocalMin hC2.continuousAt hlocal
    have hode := hsol.2 s hs
    rw [radialMFPTOp_eq_of_contDiffAt α (lt_trans hρ hs.1).ne' hC2, iteratedDeriv_succ,
      iteratedDeriv_one, hlocal.deriv_eq_zero, mul_zero, add_zero] at hode
    have hnonneg : 0 ≤ (1 + α s) / 2 * deriv (deriv u) s :=
      mul_nonneg (div_nonneg (hα1 s hs).le zero_le_two) hd2
    have hneg : -(1 / (2 * D)) < 0 := neg_lt_zero.mpr (by positivity)
    linarith
  have hur₀ : u r₀ = 0 := by
    rcases hr₀_mem.1.eq_or_lt with rfl | h1
    · exact hρ0
    · rcases hr₀_mem.2.eq_or_lt with rfl | h2
      · exact hR0
      · exact (hno_interior_min r₀ ⟨h1, h2⟩ hr₀_min).elim
  intro r hr; by_contra hle; rw [not_lt] at hle
  exact hno_interior_min r hr (fun x hx ↦ hle.trans (hur₀ ▸ hr₀_min hx))
end Helpers

/-! ### 1. Section 6.1.2: Exit from the Inner Circle of an Annulus -/
section InnerExit
/-- General MFPT to exit an annulus through `r = ρ` with reflecting `T'_α(R₀) = 0`. -/
def annulusInnerExitMFPT (D ρ R₀ α r : ℝ) : ℝ :=
  (ρ ^ 2 - r ^ 2) / (4 * D) + R₀ ^ (anisotropyBeta α / α) *
    (r ^ anisotropyBeta α - ρ ^ anisotropyBeta α) / (2 * anisotropyBeta α * D)
theorem annulusInnerExitMFPT_def (D ρ R₀ α r : ℝ) :
    annulusInnerExitMFPT D ρ R₀ α r = (ρ ^ 2 - r ^ 2) / (4 * D) + R₀ ^ (anisotropyBeta α / α) *
      (r ^ anisotropyBeta α - ρ ^ anisotropyBeta α) / (2 * anisotropyBeta α * D) := rfl
@[simp, grind =] theorem annulusInnerExitMFPT_apply (D ρ R₀ α r : ℝ) :
    annulusInnerExitMFPT D ρ R₀ α r = (ρ ^ 2 - r ^ 2) / (4 * D) + R₀ ^ (anisotropyBeta α / α) *
      (r ^ anisotropyBeta α - ρ ^ anisotropyBeta α) / (2 * anisotropyBeta α * D) := rfl
/-- Inner boundary vanishing `annulusInnerExitMFPT D ρ R₀ α ρ = 0`. -/
@[grind =] theorem annulusInnerExitMFPT_inner (D ρ R₀ α : ℝ) :
    annulusInnerExitMFPT D ρ R₀ α ρ = 0 := by simp
/-- Purely radial limit (`α → 1⁻`) of the inner-circle exit MFPT. -/
def annulusInnerExitRadial (D ρ R₀ r : ℝ) : ℝ :=
  (ρ ^ 2 - r ^ 2) / (4 * D) + R₀ * (r - ρ) / (2 * D)
theorem annulusInnerExitRadial_def (D ρ R₀ r : ℝ) :
    annulusInnerExitRadial D ρ R₀ r = (ρ ^ 2 - r ^ 2) / (4 * D) + R₀ * (r - ρ) / (2 * D) := rfl
@[simp, grind =] theorem annulusInnerExitRadial_apply (D ρ R₀ r : ℝ) :
    annulusInnerExitRadial D ρ R₀ r = (ρ ^ 2 - r ^ 2) / (4 * D) + R₀ * (r - ρ) / (2 * D) := rfl
/-- Inner boundary vanishing `annulusInnerExitRadial D ρ R₀ ρ = 0`. -/
@[grind =] theorem annulusInnerExitRadial_inner (D ρ R₀ : ℝ) :
    annulusInnerExitRadial D ρ R₀ ρ = 0 := by simp
/-- Isotropic limit (`α → 0`) of the inner-circle exit MFPT. -/
def annulusInnerExitIsotropic (D ρ R₀ r : ℝ) : ℝ :=
  (ρ ^ 2 - r ^ 2) / (4 * D) + R₀ ^ 2 * Real.log (r / ρ) / (2 * D)
theorem annulusInnerExitIsotropic_def (D ρ R₀ r : ℝ) : annulusInnerExitIsotropic D ρ R₀ r =
    (ρ ^ 2 - r ^ 2) / (4 * D) + R₀ ^ 2 * Real.log (r / ρ) / (2 * D) := rfl
@[simp, grind =] theorem annulusInnerExitIsotropic_apply (D ρ R₀ r : ℝ) :
    annulusInnerExitIsotropic D ρ R₀ r =
      (ρ ^ 2 - r ^ 2) / (4 * D) + R₀ ^ 2 * Real.log (r / ρ) / (2 * D) := rfl
/-- Inner boundary vanishing `annulusInnerExitIsotropic D ρ R₀ ρ = 0`. -/
@[grind =] theorem annulusInnerExitIsotropic_inner (D ρ R₀ : ℝ) :
    annulusInnerExitIsotropic D ρ R₀ ρ = 0 := by by_cases hρ : ρ = 0 <;> simp [hρ, div_self]
/-- Radial ODE validity of `annulusInnerExitMFPT` on `(0, ∞)` for `α ≠ 0`, `1 + α ≠ 0`. -/
theorem isRadialMFPTSolOn_annulusInnerExitMFPT {D ρ R₀ α : ℝ} (hD : D ≠ 0)
    (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) :
    IsRadialMFPTSolOn (fun _ ↦ α) D (Ioi 0) (annulusInnerExitMFPT D ρ R₀ α) := by
  let β := anisotropyBeta α
  refine (isRadialMFPTSolOn_uniform_iff isOpen_Ioi ordConnected_Ioi (fun _ h ↦ h)
    ⟨1, zero_lt_one⟩ hα1 hα0 hD _).mpr ⟨ρ ^ 2 / (4 * D) - R₀ ^ (β / α) * ρ ^ β / (2 * β * D),
    R₀ ^ (β / α) / (2 * β * D), fun r _ ↦ ?_⟩
  rw [annulusInnerExitMFPT_def, ← anisotropyBeta_def]
  change _ = -(r ^ 2 / (4 * D)) + (ρ ^ 2 / (4 * D) - R₀ ^ (β / α) * ρ ^ β / (2 * β * D)) +
    R₀ ^ (β / α) / (2 * β * D) * r ^ β
  ring
/-- 2D anisotropic PDE validity of `annulusInnerExitMFPT` on `planarAnnulus ρ R₀`. -/
theorem isAnisotropicMFPTSolOn_annulusInnerExitMFPT {σ μ ρ R₀ α : ℝ} (hσ : σ ≠ 0)
    (hμ : μ ≠ 0) (hρ : 0 ≤ ρ) (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) :
    IsAnisotropicMFPTSolOn (polarDiffTensor σ μ (fun _ ↦ α)) (planarAnnulus ρ R₀)
      (fun x ↦ annulusInnerExitMFPT (σ ^ 2 / (2 * μ)) ρ R₀ α ‖x‖) :=
  isAnisotropic_planar_of_radial hσ hμ hρ α (isRadialMFPTSolOn_annulusInnerExitMFPT
    (div_ne_zero (pow_ne_zero 2 hσ) (mul_ne_zero two_ne_zero hμ)) hα1 hα0)
/-- Explicit derivative formula for `annulusInnerExitMFPT` at `r > 0`. -/
theorem hasDerivAt_annulusInnerExitMFPT {D ρ R₀ α r : ℝ} (hD : D ≠ 0) (hα1 : 1 + α ≠ 0)
    (hα0 : α ≠ 0) (hr : 0 < r) :
    HasDerivAt (annulusInnerExitMFPT D ρ R₀ α)
      ((R₀ ^ (anisotropyBeta α / α) * r ^ (anisotropyBeta α - 1) - r) / (2 * D)) r := by
  let β := anisotropyBeta α; have hβ : β ≠ 0 := anisotropyBeta_ne_zero hα0 hα1
  rw [show annulusInnerExitMFPT D ρ R₀ α = fun t ↦
    (ρ ^ 2 - t ^ 2) / (4 * D) + R₀ ^ (β / α) * (t ^ β - ρ ^ β) / (2 * β * D)
    from funext (annulusInnerExitMFPT_def D ρ R₀ α)]
  have hd1 : HasDerivAt (fun t ↦ (ρ ^ 2 - t ^ 2) / (4 * D)) (-(r / (2 * D))) r := by
    convert ((hasDerivAt_pow 2 r).const_sub (ρ ^ 2)).div_const (4 * D) using 1; ring
  have hd2 : HasDerivAt (fun t ↦ R₀ ^ (β / α) * (t ^ β - ρ ^ β) / (2 * β * D))
      (R₀ ^ (β / α) * r ^ (β - 1) / (2 * D)) r := by
    convert (((Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := β)).sub_const
      (ρ ^ β)).const_mul (R₀ ^ (β / α))).div_const (2 * β * D) using 1; field_simp [hβ, hD]
  convert hd1.fun_add hd2 using 1; ring
/-- Outer Neumann condition `deriv (annulusInnerExitMFPT D ρ R₀ α) R₀ = 0` for `R₀ > 0`. -/
theorem deriv_annulusInnerExitMFPT_outer {D ρ R₀ α : ℝ} (hD : D ≠ 0) (hR₀ : 0 < R₀)
    (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) : deriv (annulusInnerExitMFPT D ρ R₀ α) R₀ = 0 := by
  rw [(hasDerivAt_annulusInnerExitMFPT hD hα1 hα0 hR₀).deriv]
  have hexp : anisotropyBeta α / α + (anisotropyBeta α - 1) = 1 := by
    linarith [anisotropyBeta_div_self_add_anisotropyBeta hα0 hα1]
  rw [← Real.rpow_add hR₀, hexp, Real.rpow_one, sub_self, zero_div]
private lemma continuousOn_annulusExitMFPT {D a b ρ R₀ α : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (annulusInnerExitMFPT D a b α) (Icc ρ R₀) := by
  rw [show annulusInnerExitMFPT D a b α = fun t ↦ (a ^ 2 - t ^ 2) / (4 * D) +
    b ^ (anisotropyBeta α / α) * (t ^ anisotropyBeta α - a ^ anisotropyBeta α) /
      (2 * anisotropyBeta α * D) from funext (annulusInnerExitMFPT_def D a b α)]
  exact ((continuousOn_const.sub (continuousOn_id.pow 2)).div_const (4 * D)).add
    ((continuousOn_const.mul ((continuousOn_rpow_Icc hρ (anisotropyBeta α)).sub
      continuousOn_const)).div_const _)
private lemma uniform_neumann_unique {D ρ R₀ α H₁ H₂ a b : ℝ} {u : ℝ → ℝ} {l : Filter ℝ}
    [NeBot l] (hl : l ≤ 𝓝 b) (hρ : 0 < ρ) (hρR : ρ < R₀) (hb : 0 < b) (hα1 : 1 + α ≠ 0)
    (hα0 : α ≠ 0) (hcont : ContinuousOn u (Icc ρ R₀))
    (huβ : ∀ r ∈ Ioo ρ R₀, u r = -(r ^ 2 / (4 * D)) + H₁ + H₂ * r ^ anisotropyBeta α)
    (eq_a : -(a ^ 2 / (4 * D)) + H₁ + H₂ * a ^ anisotropyBeta α = 0)
    (hdu : deriv u =ᶠ[l]
      fun r ↦ -(r / (2 * D)) + H₂ * anisotropyBeta α * r ^ (anisotropyBeta α - 1))
    (hlim : Tendsto (deriv u) l (𝓝 0)) :
    ∀ r ∈ Icc ρ R₀, u r = annulusInnerExitMFPT D a b α r := by
  have hH₂ := uniform_H₂_of_neumann hl hb hα1 hα0 hdu hlim
  have hH₁ : H₁ = a ^ 2 / (4 * D) -
      b ^ (anisotropyBeta α / α) * a ^ anisotropyBeta α / (2 * anisotropyBeta α * D) := by
    calc H₁ = a ^ 2 / (4 * D) - H₂ * a ^ anisotropyBeta α := by linarith
      _ = _ := by rw [hH₂]; ring
  refine eq_on_Icc_of_eq_on_Ioo hρR hcont (continuousOn_annulusExitMFPT hρ) fun r hr ↦ ?_
  rw [huβ r hr, hH₁, hH₂, annulusInnerExitMFPT_def]; ring
/-- **Complete `↔` uniqueness** for inner-circle exit (`α ≠ 0`, `1 + α ≠ 0`). -/
theorem isRadialMFPTSolOn_annulusInnerExitMFPT_iff {D ρ R₀ α : ℝ} (hD : D ≠ 0)
    (hρ : 0 < ρ) (hρR : ρ < R₀) (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) (u : ℝ → ℝ) :
    IsRadialMFPTSolOn (fun _ ↦ α) D (Ioo ρ R₀) u ∧ ContinuousOn u (Icc ρ R₀) ∧
      u ρ = 0 ∧ Tendsto (deriv u) (𝓝[<] R₀) (𝓝 0) ↔
      ∀ r ∈ Icc ρ R₀, u r = annulusInnerExitMFPT D ρ R₀ α r := by
  have hR₀ : 0 < R₀ := lt_trans hρ hρR
  constructor
  · rintro ⟨hsol, hcont, hρ0, hRlim⟩
    obtain ⟨H₁, H₂, huβ, eqρ, _, _, hdu⟩ := uniform_sol_data hD hρ hρR hα1 hα0 hsol hcont
    exact uniform_neumann_unique nhdsWithin_le_nhds hρ hρR hR₀ hα1 hα0 hcont huβ (hρ0 ▸ eqρ) hdu
      hRlim
  · intro heq
    refine ⟨radialSol_congr_Icc (isRadialMFPTSolOn_annulusInnerExitMFPT hD hα1 hα0) hρ heq,
      (continuousOn_annulusExitMFPT hρ).congr heq,
      by rw [heq ρ (left_mem_Icc.mpr hρR.le), annulusInnerExitMFPT_inner], ?_⟩
    refine tendsto_deriv_within_of_eq_on_Icc R₀ (le_principal_iff.mpr (Ioo_mem_nhdsLT hρR)) heq
      (fun r hr ↦ hasDerivAt_annulusInnerExitMFPT hD hα1 hα0 (lt_trans hρ hr.1)) ?_ ?_
    · exact (((continuousAt_const.mul (Real.continuousAt_rpow_const R₀ (anisotropyBeta α - 1)
        (Or.inl hR₀.ne'))).sub continuousAt_id).div_const (2 * D)).tendsto.mono_left
        nhdsWithin_le_nhds
    · have he := deriv_annulusInnerExitMFPT_outer (ρ := ρ) hD hR₀ hα1 hα0
      rwa [(hasDerivAt_annulusInnerExitMFPT hD hα1 hα0 hR₀).deriv] at he
/-- Radial ODE validity of `annulusInnerExitIsotropic` on `(0, ∞)` for `D ≠ 0`, `ρ > 0`. -/
theorem isRadialMFPTSolOn_annulusInnerExitIsotropic {D ρ R₀ : ℝ} (hD : D ≠ 0) (hρ : 0 < ρ) :
    IsRadialMFPTSolOn (fun _ ↦ 0) D (Ioi 0) (annulusInnerExitIsotropic D ρ R₀) := by
  refine (isRadialMFPTSolOn_isotropic_iff isOpen_Ioi ordConnected_Ioi (fun _ h ↦ h)
    ⟨1, zero_lt_one⟩ hD _).mpr ⟨ρ ^ 2 / (4 * D) - R₀ ^ 2 * Real.log ρ / (2 * D),
    R₀ ^ 2 / (2 * D), fun r hr ↦ ?_⟩
  rw [annulusInnerExitIsotropic_def, Real.log_div (mem_Ioi.mp hr).ne' hρ.ne']; ring
/-- 2D anisotropic PDE validity of `annulusInnerExitIsotropic` on `planarAnnulus ρ R₀`. -/
theorem isAnisotropicMFPTSolOn_annulusInnerExitIsotropic {σ μ ρ R₀ : ℝ} (hσ : σ ≠ 0)
    (hμ : μ ≠ 0) (hρ : 0 < ρ) :
    IsAnisotropicMFPTSolOn (polarDiffTensor σ μ (fun _ ↦ 0)) (planarAnnulus ρ R₀)
      (fun x ↦ annulusInnerExitIsotropic (σ ^ 2 / (2 * μ)) ρ R₀ ‖x‖) :=
  isAnisotropic_planar_of_radial hσ hμ hρ.le 0 (isRadialMFPTSolOn_annulusInnerExitIsotropic
    (div_ne_zero (pow_ne_zero 2 hσ) (mul_ne_zero two_ne_zero hμ)) hρ)
/-- Explicit derivative formula for `annulusInnerExitIsotropic` at `r > 0` (`ρ > 0`). -/
theorem hasDerivAt_annulusInnerExitIsotropic {D ρ R₀ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    HasDerivAt (annulusInnerExitIsotropic D ρ R₀) ((R₀ ^ 2 / r - r) / (2 * D)) r := by
  have hd1 : HasDerivAt (fun t ↦ (ρ ^ 2 - t ^ 2) / (4 * D)) (-(r / (2 * D))) r := by
    convert ((hasDerivAt_pow 2 r).const_sub (ρ ^ 2)).div_const (4 * D) using 1; ring
  have hd2 : HasDerivAt (fun t ↦ R₀ ^ 2 * (Real.log t - Real.log ρ) / (2 * D))
      (R₀ ^ 2 * r⁻¹ / (2 * D)) r :=
    (((Real.hasDerivAt_log hr.ne').sub_const (Real.log ρ)).const_mul (R₀ ^ 2)).div_const (2 * D)
  refine ((hd1.fun_add hd2).congr_of_eventuallyEq ?_).congr_deriv (by rw [div_eq_mul_inv]; ring)
  filter_upwards [Ioi_mem_nhds hr] with t ht
  rw [annulusInnerExitIsotropic_def, Real.log_div (mem_Ioi.mp ht).ne' hρ.ne']
/-- Outer Neumann condition `deriv (annulusInnerExitIsotropic D ρ R₀) R₀ = 0`. -/
theorem deriv_annulusInnerExitIsotropic_outer {D ρ R₀ : ℝ} (hρ : 0 < ρ) (hR₀ : 0 < R₀) :
    deriv (annulusInnerExitIsotropic D ρ R₀) R₀ = 0 := by
  rw [(hasDerivAt_annulusInnerExitIsotropic hρ hR₀).deriv, sq, mul_div_cancel_right₀ _ hR₀.ne',
    sub_self, zero_div]
private lemma continuousOn_annulusExitIsotropic {D a b ρ R₀ : ℝ} (hρ : 0 < ρ) (ha : 0 < a) :
    ContinuousOn (annulusInnerExitIsotropic D a b) (Icc ρ R₀) := by
  rw [show annulusInnerExitIsotropic D a b = fun t ↦
    (a ^ 2 - t ^ 2) / (4 * D) + b ^ 2 * Real.log (t / a) / (2 * D)
    from funext (annulusInnerExitIsotropic_def D a b)]
  exact ((continuousOn_const.sub (continuousOn_id.pow 2)).div_const (4 * D)).add
    ((continuousOn_const.mul (continuousOn_log_div_Icc hρ ha)).div_const (2 * D))
private lemma isotropic_neumann_unique {D ρ R₀ H₁ H₂ a b : ℝ} {u : ℝ → ℝ} {l : Filter ℝ}
    [NeBot l] (hl : l ≤ 𝓝 b) (hρ : 0 < ρ) (hρR : ρ < R₀) (ha : 0 < a) (hb : 0 < b)
    (hcont : ContinuousOn u (Icc ρ R₀)) (hu : ∀ r ∈ Ioo ρ R₀, u r = -(r ^ 2 / (4 * D)) + H₁ +
      H₂ * Real.log r) (eq_a : -(a ^ 2 / (4 * D)) + H₁ + H₂ * Real.log a = 0)
    (hdu : deriv u =ᶠ[l] fun r ↦ -(r / (2 * D)) + H₂ * r⁻¹) (hlim : Tendsto (deriv u) l (𝓝 0)) :
    ∀ r ∈ Icc ρ R₀, u r = annulusInnerExitIsotropic D a b r := by
  have hH₂ := isotropic_H₂_of_neumann hl hb hdu hlim
  have hH₁ : H₁ = a ^ 2 / (4 * D) - b ^ 2 * Real.log a / (2 * D) := by
    calc H₁ = a ^ 2 / (4 * D) - H₂ * Real.log a := by linarith
      _ = _ := by rw [hH₂]; ring
  refine eq_on_Icc_of_eq_on_Ioo hρR hcont (continuousOn_annulusExitIsotropic hρ ha) fun r hr ↦ ?_
  rw [hu r hr, hH₁, hH₂, annulusInnerExitIsotropic_def,
    Real.log_div (lt_trans hρ hr.1).ne' ha.ne']; ring
/-- **Complete `↔` uniqueness** for isotropic inner-circle exit (`α = 0`). -/
theorem isRadialMFPTSolOn_annulusInnerExitIsotropic_iff {D ρ R₀ : ℝ} (hD : D ≠ 0)
    (hρ : 0 < ρ) (hρR : ρ < R₀) (u : ℝ → ℝ) :
    IsRadialMFPTSolOn (fun _ ↦ 0) D (Ioo ρ R₀) u ∧ ContinuousOn u (Icc ρ R₀) ∧
      u ρ = 0 ∧ Tendsto (deriv u) (𝓝[<] R₀) (𝓝 0) ↔
      ∀ r ∈ Icc ρ R₀, u r = annulusInnerExitIsotropic D ρ R₀ r := by
  have hR₀ : 0 < R₀ := lt_trans hρ hρR
  constructor
  · rintro ⟨hsol, hcont, hρ0, hRlim⟩
    obtain ⟨H₁, H₂, hu, eqρ, _, _, hdu⟩ := isotropic_sol_data hD hρ hρR hsol hcont
    exact isotropic_neumann_unique nhdsWithin_le_nhds hρ hρR hρ hR₀ hcont hu (hρ0 ▸ eqρ) hdu hRlim
  · intro heq
    refine ⟨radialSol_congr_Icc (isRadialMFPTSolOn_annulusInnerExitIsotropic hD hρ) hρ heq,
      (continuousOn_annulusExitIsotropic hρ hρ).congr heq,
      by rw [heq ρ (left_mem_Icc.mpr hρR.le), annulusInnerExitIsotropic_inner], ?_⟩
    refine tendsto_deriv_within_of_eq_on_Icc R₀ (le_principal_iff.mpr (Ioo_mem_nhdsLT hρR)) heq
      (fun r hr ↦ hasDerivAt_annulusInnerExitIsotropic hρ (lt_trans hρ hr.1)) ?_ ?_
    · exact (((continuousAt_const.div continuousAt_id hR₀.ne').sub continuousAt_id).div_const
        (2 * D)).tendsto.mono_left nhdsWithin_le_nhds
    · rw [sq, mul_div_cancel_right₀ _ hR₀.ne', sub_self, zero_div]
/-- Strict monotonicity of `annulusInnerExitMFPT` on `[ρ, R₀]` for `α ∈ (-1, 1) \ {0}`. -/
theorem strictMonoOn_annulusInnerExitMFPT {D ρ R₀ α : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    (hρR : ρ < R₀) (hα : α ∈ Ioo (-1) 1) (hα0 : α ≠ 0) :
    StrictMonoOn (annulusInnerExitMFPT D ρ R₀ α) (Icc ρ R₀) := by
  have hα1pos : 0 < 1 + α := by linarith [hα.1]
  have hβlt : anisotropyBeta α < 1 := anisotropyBeta_lt_one hα1pos hα.2
  have hR₀ : 0 < R₀ := lt_trans hρ hρR
  refine strictMonoOn_Icc_of_hasDerivAt_pos (annulusInnerExitMFPT D ρ R₀ α)
    (fun r ↦ (R₀ ^ (anisotropyBeta α / α) * r ^ (anisotropyBeta α - 1) - r) / (2 * D))
    (continuousOn_annulusExitMFPT hρ)
    (fun r hr ↦ hasDerivAt_annulusInnerExitMFPT hD.ne' hα1pos.ne' hα0 (lt_trans hρ hr.1)) ?_
  intro r hr; have hrpos : 0 < r := lt_trans hρ hr.1
  have hpow : 1 < (R₀ / r) ^ (2 - anisotropyBeta α) :=
    Real.one_lt_rpow ((one_lt_div hrpos).mpr hr.2) (by linarith)
  rw [rpow_factor_identity hR₀ hrpos hα0 hα1pos.ne']; exact div_pos (by nlinarith) (by positivity)
/-- Strict positivity of `annulusInnerExitMFPT` on `(ρ, R₀]` for `α ∈ (-1, 1) \ {0}`. -/
theorem annulusInnerExitMFPT_pos {D ρ R₀ α r : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hρR : ρ < R₀)
    (hα : α ∈ Ioo (-1) 1) (hα0 : α ≠ 0) (hr : r ∈ Ioc ρ R₀) :
    0 < annulusInnerExitMFPT D ρ R₀ α r := by
  rw [← annulusInnerExitMFPT_inner D ρ R₀ α]
  exact strictMonoOn_annulusInnerExitMFPT hD hρ hρR hα hα0
    (left_mem_Icc.mpr hρR.le) ⟨hr.1.le, hr.2⟩ hr.1
/-- Strict monotonicity of `annulusInnerExitIsotropic` on `[ρ, R₀]`. -/
theorem strictMonoOn_annulusInnerExitIsotropic {D ρ R₀ : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    (hρR : ρ < R₀) : StrictMonoOn (annulusInnerExitIsotropic D ρ R₀) (Icc ρ R₀) := by
  refine strictMonoOn_Icc_of_hasDerivAt_pos (annulusInnerExitIsotropic D ρ R₀)
    (fun r ↦ (R₀ ^ 2 / r - r) / (2 * D)) (continuousOn_annulusExitIsotropic hρ hρ)
    (fun r hr ↦ hasDerivAt_annulusInnerExitIsotropic hρ (lt_trans hρ hr.1)) ?_
  intro r hr; have hrpos : 0 < r := lt_trans hρ hr.1
  have hlt : r < R₀ ^ 2 / r := by rw [lt_div_iff₀ hrpos]; nlinarith [hr.2]
  exact div_pos (sub_pos.mpr hlt) (by positivity)
/-- Strict positivity of `annulusInnerExitIsotropic` on `(ρ, R₀]`. -/
theorem annulusInnerExitIsotropic_pos {D ρ R₀ r : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hρR : ρ < R₀)
    (hr : r ∈ Ioc ρ R₀) : 0 < annulusInnerExitIsotropic D ρ R₀ r := by
  rw [← annulusInnerExitIsotropic_inner D ρ R₀]
  exact strictMonoOn_annulusInnerExitIsotropic hD hρ hρR
    (left_mem_Icc.mpr hρR.le) ⟨hr.1.le, hr.2⟩ hr.1
/-- Radial limit (`α → 1⁻`) of `annulusInnerExitMFPT`. -/
theorem tendsto_annulusInnerExitMFPT_nhdsLT_one {D ρ R₀ r : ℝ} (hD : D ≠ 0) (hρ : 0 < ρ)
    (hR₀ : 0 < R₀) (hr : 0 < r) :
    Tendsto (fun α ↦ annulusInnerExitMFPT D ρ R₀ α r) (𝓝[<] 1)
      (𝓝 (annulusInnerExitRadial D ρ R₀ r)) := by
  have hc_exp : Tendsto (fun α : ℝ ↦ 2 / (1 + α)) (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun α : ℝ ↦ 2 / (1 + α)) 1 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
    convert hc.tendsto.mono_left nhdsWithin_le_nhds; norm_num
  have hR₀p : Tendsto (fun α : ℝ ↦ R₀ ^ (2 / (1 + α))) (𝓝[<] 1) (𝓝 R₀) := by
    simpa using tendsto_const_rpow_comp hR₀ hc_exp
  have hrp : Tendsto (fun α : ℝ ↦ r ^ anisotropyBeta α) (𝓝[<] 1) (𝓝 r) := by
    simpa using tendsto_const_rpow_comp hr tendsto_anisotropyBeta_nhdsLT_one
  have hρp : Tendsto (fun α : ℝ ↦ ρ ^ anisotropyBeta α) (𝓝[<] 1) (𝓝 ρ) := by
    simpa using tendsto_const_rpow_comp hρ tendsto_anisotropyBeta_nhdsLT_one
  have hden : Tendsto (fun α : ℝ ↦ 2 * anisotropyBeta α * D) (𝓝[<] 1) (𝓝 (2 * D)) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_anisotropyBeta_nhdsLT_one).mul
      (tendsto_const_nhds (x := D))
  refine ((tendsto_const_nhds (x := (ρ ^ 2 - r ^ 2) / (4 * D))).add
    ((hR₀p.mul (hrp.sub hρp)).div hden (mul_ne_zero two_ne_zero hD))).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
  rw [annulusInnerExitMFPT_def, anisotropyBeta_div_self hα.1.ne']; rfl
/-- Isotropic limit (`α → 0`, `α ≠ 0`) of `annulusInnerExitMFPT`. -/
theorem tendsto_annulusInnerExitMFPT_nhdsNE_zero {D ρ R₀ r : ℝ} (hρ : 0 < ρ)
    (hR₀ : 0 < R₀) (hr : 0 < r) :
    Tendsto (fun α ↦ annulusInnerExitMFPT D ρ R₀ α r) (𝓝[≠] 0)
      (𝓝 (annulusInnerExitIsotropic D ρ R₀ r)) := by
  have hc_exp : Tendsto (fun α : ℝ ↦ 2 / (1 + α)) (𝓝[≠] 0) (𝓝 2) := by
    have hc : ContinuousAt (fun α : ℝ ↦ 2 / (1 + α)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
    convert hc.tendsto.mono_left nhdsWithin_le_nhds; norm_num
  have hR₀p : Tendsto (fun α : ℝ ↦ R₀ ^ (2 / (1 + α))) (𝓝[≠] 0) (𝓝 (R₀ ^ 2)) := by
    simpa [Real.rpow_two] using tendsto_const_rpow_comp hR₀ hc_exp
  have hslope : Tendsto (fun α : ℝ ↦
      (r ^ anisotropyBeta α - ρ ^ anisotropyBeta α) / anisotropyBeta α)
      (𝓝[≠] 0) (𝓝 (Real.log (r / ρ))) :=
    (tendsto_rpow_sub_div_nhdsNE_zero hr hρ).comp tendsto_anisotropyBeta_nhdsNE_zero_within
  have hlim : Tendsto (fun α : ℝ ↦ (ρ ^ 2 - r ^ 2) / (4 * D) + (R₀ ^ (2 / (1 + α)) / (2 * D)) *
        ((r ^ anisotropyBeta α - ρ ^ anisotropyBeta α) / anisotropyBeta α)) (𝓝[≠] 0)
      (𝓝 (annulusInnerExitIsotropic D ρ R₀ r)) := by
    rw [annulusInnerExitIsotropic_def, show (ρ ^ 2 - r ^ 2) / (4 * D) +
      R₀ ^ 2 * Real.log (r / ρ) / (2 * D) = (ρ ^ 2 - r ^ 2) / (4 * D) +
      R₀ ^ 2 / (2 * D) * Real.log (r / ρ) from by ring]
    exact (tendsto_const_nhds (x := (ρ ^ 2 - r ^ 2) / (4 * D))).add
      ((hR₀p.div_const (2 * D)).mul hslope)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  rw [annulusInnerExitMFPT_def, anisotropyBeta_div_self hα]; ring
private lemma inner_circ_ratio_eq {D a b r α : ℝ} (hD : D ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hα : α ∈ Ioo (-1) 0) :
    annulusInnerExitMFPT D a b α r = (a ^ 2 - r ^ 2) / (4 * D) +
      (b ^ 2 / (2 * D)) * ((b / a) ^ (-anisotropyBeta α) / (-anisotropyBeta α)) *
        (1 - (a / r) ^ (-anisotropyBeta α)) := by
  obtain ⟨hβ0, hexp⟩ := anisotropyBeta_of_mem_Ioo_neg hα
  rw [annulusInnerExitMFPT_def]; congr 1
  rw [hexp, Real.rpow_sub hb, Real.rpow_two, Real.div_rpow hb.le ha.le,
    Real.div_rpow ha.le hr.le, Real.rpow_neg ha.le, Real.rpow_neg hb.le, Real.rpow_neg hr.le]
  field_simp [hβ0, hD, (Real.rpow_pos_of_pos hb (anisotropyBeta α)).ne',
    (Real.rpow_pos_of_pos ha (anisotropyBeta α)).ne',
    (Real.rpow_pos_of_pos hr (anisotropyBeta α)).ne']
  ring
/-- Circular limit (`α → -1⁺`) for `r > ρ`: `annulusInnerExitMFPT D ρ R₀ α r → +∞`. -/
theorem tendsto_annulusInnerExitMFPT_nhdsGT_neg_one_atTop {D ρ R₀ r : ℝ} (hD : 0 < D)
    (hρ : 0 < ρ) (hρR : ρ < R₀) (hr : ρ < r) :
    Tendsto (fun α ↦ annulusInnerExitMFPT D ρ R₀ α r) (𝓝[>] (-1)) atTop := by
  have hR₀ : 0 < R₀ := lt_trans hρ hρR; have hrpos : 0 < r := lt_trans hρ hr
  have hu : Tendsto (fun α : ℝ ↦ -anisotropyBeta α) (𝓝[>] (-1)) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_anisotropyBeta_nhdsGT_neg_one
  have hgrowth := ((tendsto_rpow_atTop_div_atTop_of_one_lt ((one_lt_div hρ).mpr hρR)).comp
    hu).const_mul_atTop (div_pos (sq_pos_of_pos hR₀) (mul_pos two_pos hD))
  have h0 : Tendsto (fun α : ℝ ↦ (ρ / r) ^ (-anisotropyBeta α)) (𝓝[>] (-1)) (𝓝 0) :=
    (tendsto_rpow_atTop_nhds_zero_of_pos_lt_one (div_pos hρ hrpos) ((div_lt_one hrpos).mpr hr)).comp
      hu
  have hdecay : Tendsto (fun α : ℝ ↦ 1 - (ρ / r) ^ (-anisotropyBeta α)) (𝓝[>] (-1)) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine ((tendsto_const_nhds (x := (ρ ^ 2 - r ^ 2) / (4 * D))).add_atTop
    (hgrowth.atTop_mul_pos zero_lt_one hdecay)).congr' ?_
  filter_upwards [nhdsGT_neg_one_Ioo] with α hα
  exact (inner_circ_ratio_eq hD.ne' hρ hR₀ hrpos hα).symm
/-- Circular limit (`α → -1⁺`) of `annulusInnerExitMFPT` at `r = ρ` equals `0`. -/
theorem tendsto_annulusInnerExitMFPT_nhdsGT_neg_one_inner (D ρ R₀ : ℝ) :
    Tendsto (fun α ↦ annulusInnerExitMFPT D ρ R₀ α ρ) (𝓝[>] (-1)) (𝓝 0) := by simp
/-- Strict antitonicity of `r ↦ r - ρ - R₀ * Real.log (r / ρ)` on `[ρ, R₀]` (`ρ > 0`). -/
theorem strictAntiOn_innerExit_comparison {ρ R₀ : ℝ} (hρ : 0 < ρ) :
    StrictAntiOn (fun r ↦ r - ρ - R₀ * Real.log (r / ρ)) (Icc ρ R₀) := by
  have hc : ContinuousOn (fun r : ℝ ↦ r - ρ - R₀ * Real.log (r / ρ)) (Icc ρ R₀) :=
    (continuousOn_id.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_log_div_Icc hρ hρ))
  refine strictAntiOn_Icc_of_hasDerivAt_neg (fun r ↦ r - ρ - R₀ * Real.log (r / ρ))
    (fun r ↦ 1 - R₀ / r) hc (fun r hr ↦ hasDerivAt_sub_const_mul_log_div hρ (lt_trans hρ hr.1))
    fun r hr ↦ ?_
  have hlt : 1 < R₀ / r := (one_lt_div (lt_trans hρ hr.1)).mpr hr.2; linarith
/-- Strict negativity `r - ρ - R₀ * Real.log (r / ρ) < 0` for `r ∈ (ρ, R₀]`, `ρ > 0`. -/
theorem innerExit_comparison_neg {ρ R₀ r : ℝ} (hρ : 0 < ρ) (hr : r ∈ Ioc ρ R₀) :
    r - ρ - R₀ * Real.log (r / ρ) < 0 := by
  have h := strictAntiOn_innerExit_comparison hρ (left_mem_Icc.mpr (hr.1.trans_le hr.2).le)
    ⟨hr.1.le, hr.2⟩ hr.1
  simpa [div_self hρ.ne'] using h
/-- Radial inner-exit MFPT is strictly less than isotropic on `(ρ, R₀]`. -/
theorem annulusInnerExitRadial_lt_isotropic {D ρ R₀ r : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    (hρR : ρ < R₀) (hr : r ∈ Ioc ρ R₀) :
    annulusInnerExitRadial D ρ R₀ r < annulusInnerExitIsotropic D ρ R₀ r := by
  rw [← sub_neg, annulusInnerExitRadial_def, annulusInnerExitIsotropic_def]
  have hR₀ : 0 < R₀ := lt_trans hρ hρR
  have hdiff : (ρ ^ 2 - r ^ 2) / (4 * D) + R₀ * (r - ρ) / (2 * D) -
      ((ρ ^ 2 - r ^ 2) / (4 * D) + R₀ ^ 2 * Real.log (r / ρ) / (2 * D)) =
      (R₀ / (2 * D)) * (r - ρ - R₀ * Real.log (r / ρ)) := by ring
  rw [hdiff]; exact mul_neg_of_pos_of_neg (by positivity) (innerExit_comparison_neg hρ hr)
end InnerExit

/-! ### 2. Section 6.1.3: Exit from the Outer Circle of an Annulus -/
section OuterExit
/-- General MFPT to exit through `r = R₀` with reflecting `T'_α(ρ) = 0`. -/
def annulusOuterExitMFPT (D ρ R₀ α r : ℝ) : ℝ :=
  (R₀ ^ 2 - r ^ 2) / (4 * D) + ρ ^ (anisotropyBeta α / α) *
    (r ^ anisotropyBeta α - R₀ ^ anisotropyBeta α) / (2 * anisotropyBeta α * D)
theorem annulusOuterExitMFPT_def (D ρ R₀ α r : ℝ) :
    annulusOuterExitMFPT D ρ R₀ α r = (R₀ ^ 2 - r ^ 2) / (4 * D) + ρ ^ (anisotropyBeta α / α) *
      (r ^ anisotropyBeta α - R₀ ^ anisotropyBeta α) / (2 * anisotropyBeta α * D) := rfl
@[simp, grind =] theorem annulusOuterExitMFPT_apply (D ρ R₀ α r : ℝ) :
    annulusOuterExitMFPT D ρ R₀ α r = (R₀ ^ 2 - r ^ 2) / (4 * D) + ρ ^ (anisotropyBeta α / α) *
      (r ^ anisotropyBeta α - R₀ ^ anisotropyBeta α) / (2 * anisotropyBeta α * D) := rfl
/-- Symmetry `annulusOuterExitMFPT D ρ R₀ α r = annulusInnerExitMFPT D R₀ ρ α r`. -/
theorem annulusOuterExitMFPT_eq_inner_swap (D ρ R₀ α r : ℝ) :
    annulusOuterExitMFPT D ρ R₀ α r = annulusInnerExitMFPT D R₀ ρ α r := rfl
/-- Outer boundary vanishing `annulusOuterExitMFPT D ρ R₀ α R₀ = 0`. -/
@[grind =] theorem annulusOuterExitMFPT_outer (D ρ R₀ α : ℝ) :
    annulusOuterExitMFPT D ρ R₀ α R₀ = 0 := annulusInnerExitMFPT_inner D R₀ ρ α
/-- Purely radial limit (`α → 1⁻`) of the outer-circle exit MFPT. -/
def annulusOuterExitRadial (D ρ R₀ r : ℝ) : ℝ :=
  (R₀ ^ 2 - r ^ 2) / (4 * D) + ρ * (r - R₀) / (2 * D)
theorem annulusOuterExitRadial_def (D ρ R₀ r : ℝ) :
    annulusOuterExitRadial D ρ R₀ r = (R₀ ^ 2 - r ^ 2) / (4 * D) + ρ * (r - R₀) / (2 * D) := rfl
@[simp, grind =] theorem annulusOuterExitRadial_apply (D ρ R₀ r : ℝ) :
    annulusOuterExitRadial D ρ R₀ r = (R₀ ^ 2 - r ^ 2) / (4 * D) + ρ * (r - R₀) / (2 * D) := rfl
/-- Symmetry `annulusOuterExitRadial D ρ R₀ r = annulusInnerExitRadial D R₀ ρ r`. -/
theorem annulusOuterExitRadial_eq_inner_swap (D ρ R₀ r : ℝ) :
    annulusOuterExitRadial D ρ R₀ r = annulusInnerExitRadial D R₀ ρ r := rfl
/-- Outer boundary vanishing `annulusOuterExitRadial D ρ R₀ R₀ = 0`. -/
@[grind =] theorem annulusOuterExitRadial_outer (D ρ R₀ : ℝ) :
    annulusOuterExitRadial D ρ R₀ R₀ = 0 := by simp
/-- Isotropic limit (`α → 0`) of the outer-circle exit MFPT. -/
def annulusOuterExitIsotropic (D ρ R₀ r : ℝ) : ℝ :=
  (R₀ ^ 2 - r ^ 2) / (4 * D) + ρ ^ 2 * Real.log (r / R₀) / (2 * D)
theorem annulusOuterExitIsotropic_def (D ρ R₀ r : ℝ) : annulusOuterExitIsotropic D ρ R₀ r =
    (R₀ ^ 2 - r ^ 2) / (4 * D) + ρ ^ 2 * Real.log (r / R₀) / (2 * D) := rfl
@[simp, grind =] theorem annulusOuterExitIsotropic_apply (D ρ R₀ r : ℝ) :
    annulusOuterExitIsotropic D ρ R₀ r =
      (R₀ ^ 2 - r ^ 2) / (4 * D) + ρ ^ 2 * Real.log (r / R₀) / (2 * D) := rfl
/-- Symmetry `annulusOuterExitIsotropic D ρ R₀ r = annulusInnerExitIsotropic D R₀ ρ r`. -/
theorem annulusOuterExitIsotropic_eq_inner_swap (D ρ R₀ r : ℝ) :
    annulusOuterExitIsotropic D ρ R₀ r = annulusInnerExitIsotropic D R₀ ρ r := rfl
/-- Outer boundary vanishing `annulusOuterExitIsotropic D ρ R₀ R₀ = 0`. -/
@[grind =] theorem annulusOuterExitIsotropic_outer (D ρ R₀ : ℝ) :
    annulusOuterExitIsotropic D ρ R₀ R₀ = 0 := annulusInnerExitIsotropic_inner D R₀ ρ
/-- Radial ODE validity of `annulusOuterExitMFPT` on `(0, ∞)` for `α ≠ 0`, `1 + α ≠ 0`. -/
theorem isRadialMFPTSolOn_annulusOuterExitMFPT {D ρ R₀ α : ℝ} (hD : D ≠ 0)
    (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) :
    IsRadialMFPTSolOn (fun _ ↦ α) D (Ioi 0) (annulusOuterExitMFPT D ρ R₀ α) :=
  isRadialMFPTSolOn_annulusInnerExitMFPT hD hα1 hα0
/-- 2D anisotropic PDE validity of `annulusOuterExitMFPT` on `planarAnnulus ρ R₀`. -/
theorem isAnisotropicMFPTSolOn_annulusOuterExitMFPT {σ μ ρ R₀ α : ℝ} (hσ : σ ≠ 0)
    (hμ : μ ≠ 0) (hρ : 0 ≤ ρ) (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) :
    IsAnisotropicMFPTSolOn (polarDiffTensor σ μ (fun _ ↦ α)) (planarAnnulus ρ R₀)
      (fun x ↦ annulusOuterExitMFPT (σ ^ 2 / (2 * μ)) ρ R₀ α ‖x‖) :=
  isAnisotropic_planar_of_radial hσ hμ hρ α (isRadialMFPTSolOn_annulusOuterExitMFPT
    (div_ne_zero (pow_ne_zero 2 hσ) (mul_ne_zero two_ne_zero hμ)) hα1 hα0)
/-- Explicit derivative formula for `annulusOuterExitMFPT` at `r > 0`. -/
theorem hasDerivAt_annulusOuterExitMFPT {D ρ R₀ α r : ℝ} (hD : D ≠ 0) (hα1 : 1 + α ≠ 0)
    (hα0 : α ≠ 0) (hr : 0 < r) :
    HasDerivAt (annulusOuterExitMFPT D ρ R₀ α)
      ((ρ ^ (anisotropyBeta α / α) * r ^ (anisotropyBeta α - 1) - r) / (2 * D)) r :=
  hasDerivAt_annulusInnerExitMFPT hD hα1 hα0 hr
/-- Inner Neumann condition `deriv (annulusOuterExitMFPT D ρ R₀ α) ρ = 0` for `ρ > 0`. -/
theorem deriv_annulusOuterExitMFPT_inner {D ρ R₀ α : ℝ} (hD : D ≠ 0) (hρ : 0 < ρ)
    (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) : deriv (annulusOuterExitMFPT D ρ R₀ α) ρ = 0 :=
  deriv_annulusInnerExitMFPT_outer hD hρ hα1 hα0
/-- **Complete `↔` uniqueness for outer-circle exit (`α ≠ 0`)**. -/
theorem isRadialMFPTSolOn_annulusOuterExitMFPT_iff {D ρ R₀ α : ℝ} (hD : D ≠ 0)
    (hρ : 0 < ρ) (hρR : ρ < R₀) (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) (u : ℝ → ℝ) :
    IsRadialMFPTSolOn (fun _ ↦ α) D (Ioo ρ R₀) u ∧ ContinuousOn u (Icc ρ R₀) ∧
      Tendsto (deriv u) (𝓝[>] ρ) (𝓝 0) ∧ u R₀ = 0 ↔
      ∀ r ∈ Icc ρ R₀, u r = annulusOuterExitMFPT D ρ R₀ α r := by
  constructor
  · rintro ⟨hsol, hcont, hρlim, hR0⟩
    obtain ⟨H₁, H₂, huβ, _, eqR, hdu, _⟩ := uniform_sol_data hD hρ hρR hα1 hα0 hsol hcont
    exact uniform_neumann_unique nhdsWithin_le_nhds hρ hρR hρ hα1 hα0 hcont huβ (hR0 ▸ eqR) hdu
      hρlim
  · intro heq
    refine ⟨radialSol_congr_Icc (isRadialMFPTSolOn_annulusOuterExitMFPT hD hα1 hα0) hρ heq,
      (continuousOn_annulusExitMFPT hρ).congr heq, ?_,
      by rw [heq R₀ (right_mem_Icc.mpr hρR.le), annulusOuterExitMFPT_outer]⟩
    refine tendsto_deriv_within_of_eq_on_Icc ρ (le_principal_iff.mpr (Ioo_mem_nhdsGT hρR)) heq
      (fun r hr ↦ hasDerivAt_annulusOuterExitMFPT hD hα1 hα0 (lt_trans hρ hr.1)) ?_ ?_
    · exact (((continuousAt_const.mul (Real.continuousAt_rpow_const ρ (anisotropyBeta α - 1)
        (Or.inl hρ.ne'))).sub continuousAt_id).div_const (2 * D)).tendsto.mono_left
        nhdsWithin_le_nhds
    · have he := deriv_annulusOuterExitMFPT_inner (R₀ := R₀) hD hρ hα1 hα0
      rwa [(hasDerivAt_annulusOuterExitMFPT hD hα1 hα0 hρ).deriv] at he
/-- Radial ODE validity of `annulusOuterExitIsotropic` on `(0, ∞)` for `D ≠ 0`, `R₀ > 0`. -/
theorem isRadialMFPTSolOn_annulusOuterExitIsotropic {D ρ R₀ : ℝ} (hD : D ≠ 0) (hR₀ : 0 < R₀) :
    IsRadialMFPTSolOn (fun _ ↦ 0) D (Ioi 0) (annulusOuterExitIsotropic D ρ R₀) :=
  isRadialMFPTSolOn_annulusInnerExitIsotropic hD hR₀
/-- 2D anisotropic PDE validity of `annulusOuterExitIsotropic` on `planarAnnulus ρ R₀`. -/
theorem isAnisotropicMFPTSolOn_annulusOuterExitIsotropic {σ μ ρ R₀ : ℝ} (hσ : σ ≠ 0)
    (hμ : μ ≠ 0) (hρ : 0 ≤ ρ) (hρR : ρ < R₀) :
    IsAnisotropicMFPTSolOn (polarDiffTensor σ μ (fun _ ↦ 0)) (planarAnnulus ρ R₀)
      (fun x ↦ annulusOuterExitIsotropic (σ ^ 2 / (2 * μ)) ρ R₀ ‖x‖) :=
  isAnisotropic_planar_of_radial hσ hμ hρ 0 (isRadialMFPTSolOn_annulusOuterExitIsotropic
    (div_ne_zero (pow_ne_zero 2 hσ) (mul_ne_zero two_ne_zero hμ)) (lt_of_le_of_lt hρ hρR))
/-- Explicit derivative formula for `annulusOuterExitIsotropic` at `r > 0` (`R₀ > 0`). -/
theorem hasDerivAt_annulusOuterExitIsotropic {D ρ R₀ r : ℝ} (hR₀ : 0 < R₀) (hr : 0 < r) :
    HasDerivAt (annulusOuterExitIsotropic D ρ R₀) ((ρ ^ 2 / r - r) / (2 * D)) r :=
  hasDerivAt_annulusInnerExitIsotropic hR₀ hr
/-- Inner Neumann condition `deriv (annulusOuterExitIsotropic D ρ R₀) ρ = 0`. -/
theorem deriv_annulusOuterExitIsotropic_inner {D ρ R₀ : ℝ} (hρ : 0 < ρ) (hR₀ : 0 < R₀) :
    deriv (annulusOuterExitIsotropic D ρ R₀) ρ = 0 := deriv_annulusInnerExitIsotropic_outer hR₀ hρ
/-- **Complete `↔` uniqueness** for isotropic outer-circle exit (`α = 0`). -/
theorem isRadialMFPTSolOn_annulusOuterExitIsotropic_iff {D ρ R₀ : ℝ} (hD : D ≠ 0)
    (hρ : 0 < ρ) (hρR : ρ < R₀) (u : ℝ → ℝ) :
    IsRadialMFPTSolOn (fun _ ↦ 0) D (Ioo ρ R₀) u ∧ ContinuousOn u (Icc ρ R₀) ∧
      Tendsto (deriv u) (𝓝[>] ρ) (𝓝 0) ∧ u R₀ = 0 ↔
      ∀ r ∈ Icc ρ R₀, u r = annulusOuterExitIsotropic D ρ R₀ r := by
  have hR₀ : 0 < R₀ := lt_trans hρ hρR
  constructor
  · rintro ⟨hsol, hcont, hρlim, hR0⟩
    obtain ⟨H₁, H₂, hu, _, eqR, hdu, _⟩ := isotropic_sol_data hD hρ hρR hsol hcont
    exact isotropic_neumann_unique nhdsWithin_le_nhds hρ hρR hR₀ hρ hcont hu (hR0 ▸ eqR) hdu hρlim
  · intro heq
    refine ⟨radialSol_congr_Icc (isRadialMFPTSolOn_annulusOuterExitIsotropic hD hR₀) hρ heq,
      (continuousOn_annulusExitIsotropic hρ hR₀).congr heq, ?_,
      by rw [heq R₀ (right_mem_Icc.mpr hρR.le), annulusOuterExitIsotropic_outer]⟩
    refine tendsto_deriv_within_of_eq_on_Icc ρ (le_principal_iff.mpr (Ioo_mem_nhdsGT hρR)) heq
      (fun r hr ↦ hasDerivAt_annulusOuterExitIsotropic hR₀ (lt_trans hρ hr.1)) ?_ ?_
    · exact (((continuousAt_const.div continuousAt_id hρ.ne').sub continuousAt_id).div_const
        (2 * D)).tendsto.mono_left nhdsWithin_le_nhds
    · rw [sq, mul_div_cancel_right₀ _ hρ.ne', sub_self, zero_div]
/-- Strict antitonicity of `annulusOuterExitMFPT` on `[ρ, R₀]` for `α ∈ (-1, 1) \ {0}`. -/
theorem strictAntiOn_annulusOuterExitMFPT {D ρ R₀ α : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    (hα : α ∈ Ioo (-1) 1) (hα0 : α ≠ 0) :
    StrictAntiOn (annulusOuterExitMFPT D ρ R₀ α) (Icc ρ R₀) := by
  have hα1pos : 0 < 1 + α := by linarith [hα.1]
  have hβlt : anisotropyBeta α < 1 := anisotropyBeta_lt_one hα1pos hα.2
  refine strictAntiOn_Icc_of_hasDerivAt_neg (annulusOuterExitMFPT D ρ R₀ α)
    (fun r ↦ (ρ ^ (anisotropyBeta α / α) * r ^ (anisotropyBeta α - 1) - r) / (2 * D))
    (continuousOn_annulusExitMFPT hρ)
    (fun r hr ↦ hasDerivAt_annulusOuterExitMFPT hD.ne' hα1pos.ne' hα0 (lt_trans hρ hr.1)) ?_
  intro r hr; have hrpos : 0 < r := lt_trans hρ hr.1
  have hpow : (ρ / r) ^ (2 - anisotropyBeta α) < 1 :=
    Real.rpow_lt_one (div_pos hρ hrpos).le ((div_lt_one hrpos).mpr hr.1) (by linarith)
  rw [rpow_factor_identity hρ hrpos hα0 hα1pos.ne']
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
/-- Strict positivity of `annulusOuterExitMFPT` on `[ρ, R₀)` for `α ∈ (-1, 1) \ {0}`. -/
theorem annulusOuterExitMFPT_pos {D ρ R₀ α r : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hρR : ρ < R₀)
    (hα : α ∈ Ioo (-1) 1) (hα0 : α ≠ 0) (hr : r ∈ Ico ρ R₀) :
    0 < annulusOuterExitMFPT D ρ R₀ α r := by
  rw [← annulusOuterExitMFPT_outer D ρ R₀ α]
  exact strictAntiOn_annulusOuterExitMFPT hD hρ hα hα0 ⟨hr.1, hr.2.le⟩
    (right_mem_Icc.mpr hρR.le) hr.2
/-- Strict antitonicity of `annulusOuterExitIsotropic` on `[ρ, R₀]`. -/
theorem strictAntiOn_annulusOuterExitIsotropic {D ρ R₀ : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    (hR₀ : 0 < R₀) : StrictAntiOn (annulusOuterExitIsotropic D ρ R₀) (Icc ρ R₀) := by
  refine strictAntiOn_Icc_of_hasDerivAt_neg (annulusOuterExitIsotropic D ρ R₀)
    (fun r ↦ (ρ ^ 2 / r - r) / (2 * D)) (continuousOn_annulusExitIsotropic hρ hR₀)
    (fun r hr ↦ hasDerivAt_annulusOuterExitIsotropic hR₀ (lt_trans hρ hr.1)) ?_
  intro r hr; have hrpos : 0 < r := lt_trans hρ hr.1
  have hlt : ρ ^ 2 / r < r := by rw [div_lt_iff₀ hrpos]; nlinarith [hr.1]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (by positivity)
/-- Strict positivity of `annulusOuterExitIsotropic` on `[ρ, R₀)`. -/
theorem annulusOuterExitIsotropic_pos {D ρ R₀ r : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hρR : ρ < R₀)
    (hr : r ∈ Ico ρ R₀) : 0 < annulusOuterExitIsotropic D ρ R₀ r := by
  rw [← annulusOuterExitIsotropic_outer D ρ R₀]
  exact strictAntiOn_annulusOuterExitIsotropic hD hρ (lt_trans hρ hρR)
    ⟨hr.1, hr.2.le⟩ (right_mem_Icc.mpr hρR.le) hr.2

/-- Radial limit (`α → 1⁻`) of `annulusOuterExitMFPT`. -/
theorem tendsto_annulusOuterExitMFPT_nhdsLT_one {D ρ R₀ r : ℝ} (hD : D ≠ 0) (hρ : 0 < ρ)
    (hR₀ : 0 < R₀) (hr : 0 < r) :
    Tendsto (fun α ↦ annulusOuterExitMFPT D ρ R₀ α r) (𝓝[<] 1)
      (𝓝 (annulusOuterExitRadial D ρ R₀ r)) := tendsto_annulusInnerExitMFPT_nhdsLT_one hD hR₀ hρ hr
/-- Isotropic limit (`α → 0`, `α ≠ 0`) of `annulusOuterExitMFPT`. -/
theorem tendsto_annulusOuterExitMFPT_nhdsNE_zero {D ρ R₀ r : ℝ} (hρ : 0 < ρ)
    (hR₀ : 0 < R₀) (hr : 0 < r) :
    Tendsto (fun α ↦ annulusOuterExitMFPT D ρ R₀ α r) (𝓝[≠] 0)
      (𝓝 (annulusOuterExitIsotropic D ρ R₀ r)) := tendsto_annulusInnerExitMFPT_nhdsNE_zero hR₀ hρ hr
/-- Circular limit (`α → -1⁺`): `annulusOuterExitMFPT D ρ R₀ α r → diskExitMFPT D R₀ r`
for all `r ≥ ρ` (`0 < ρ < R₀`, `D ≠ 0`), including `r = ρ`. -/
theorem tendsto_annulusOuterExitMFPT_nhdsGT_neg_one {D ρ R₀ r : ℝ} (hD : D ≠ 0) (hρ : 0 < ρ)
    (hρR : ρ < R₀) (hr : ρ ≤ r) :
    Tendsto (fun α ↦ annulusOuterExitMFPT D ρ R₀ α r) (𝓝[>] (-1)) (𝓝 (diskExitMFPT D R₀ r)) := by
  have hR₀ : 0 < R₀ := lt_trans hρ hρR; have hrpos : 0 < r := lt_of_lt_of_le hρ hr
  have hu : Tendsto (fun α : ℝ ↦ -anisotropyBeta α) (𝓝[>] (-1)) atTop :=
    tendsto_neg_atBot_atTop.comp tendsto_anisotropyBeta_nhdsGT_neg_one
  have hR₀term : Tendsto (fun α : ℝ ↦ (ρ / R₀) ^ (-anisotropyBeta α)) (𝓝[>] (-1)) (𝓝 0) :=
    (tendsto_rpow_atTop_nhds_zero_of_pos_lt_one (div_pos hρ hR₀) ((div_lt_one hR₀).mpr hρR)).comp hu
  have hrterm : Tendsto (fun α : ℝ ↦ (ρ / r) ^ (-anisotropyBeta α)) (𝓝[>] (-1))
      (𝓝 (if r = ρ then 1 else 0)) := by
    rcases hr.eq_or_lt with rfl | hlt
    · simp [div_self hρ.ne']
    · have h0 : Tendsto (fun α : ℝ ↦ (ρ / r) ^ (-anisotropyBeta α)) (𝓝[>] (-1)) (𝓝 0) :=
        (tendsto_rpow_atTop_nhds_zero_of_pos_lt_one (div_pos hρ hrpos)
          ((div_lt_one hrpos).mpr hlt)).comp hu
      simpa [hlt.ne'] using h0
  have hlim : Tendsto (fun α ↦ (R₀ ^ 2 - r ^ 2) / (4 * D) + -(ρ ^ 2 / (2 * D)) *
      (-anisotropyBeta α)⁻¹ * ((ρ / r) ^ (-anisotropyBeta α) - (ρ / R₀) ^ (-anisotropyBeta α)))
      (𝓝[>] (-1)) (𝓝 (diskExitMFPT D R₀ r)) := by
    simpa [diskExitMFPT_def] using (tendsto_const_nhds (x := (R₀ ^ 2 - r ^ 2) / (4 * D))).add
      (((tendsto_const_nhds (x := -(ρ ^ 2 / (2 * D)))).mul (tendsto_inv_atTop_zero.comp hu)).mul
        (hrterm.sub hR₀term))
  refine hlim.congr' ?_
  filter_upwards [nhdsGT_neg_one_Ioo] with α hα
  rw [annulusOuterExitMFPT_eq_inner_swap, inner_circ_ratio_eq hD hR₀ hρ hrpos hα]
  set β := anisotropyBeta α
  rw [Real.div_rpow hρ.le hR₀.le, Real.div_rpow hρ.le hrpos.le, Real.div_rpow hR₀.le hrpos.le]
  field_simp [hD, (anisotropyBeta_of_mem_Ioo_neg hα).1, (Real.rpow_pos_of_pos hR₀ (-β)).ne',
    (Real.rpow_pos_of_pos hρ (-β)).ne', (Real.rpow_pos_of_pos hrpos (-β)).ne']
  ring

/-- Strict monotonicity of `r ↦ r - R₀ - ρ * Real.log (r / R₀)` on `[ρ, R₀]`. -/
theorem strictMonoOn_outerExit_comparison {ρ R₀ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R₀) :
    StrictMonoOn (fun r ↦ r - R₀ - ρ * Real.log (r / R₀)) (Icc ρ R₀) := by
  have hR₀ : 0 < R₀ := lt_trans hρ hρR
  have hc : ContinuousOn (fun r : ℝ ↦ r - R₀ - ρ * Real.log (r / R₀)) (Icc ρ R₀) :=
    (continuousOn_id.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_log_div_Icc hρ hR₀))
  refine strictMonoOn_Icc_of_hasDerivAt_pos (fun r ↦ r - R₀ - ρ * Real.log (r / R₀))
    (fun r ↦ 1 - ρ / r) hc (fun r hr ↦ hasDerivAt_sub_const_mul_log_div hR₀ (lt_trans hρ hr.1))
    fun r hr ↦ ?_
  have hlt : ρ / r < 1 := (div_lt_one (lt_trans hρ hr.1)).mpr hr.1; linarith
/-- Strict negativity `r - R₀ - ρ * Real.log (r / R₀) < 0` on `[ρ, R₀)`. -/
theorem outerExit_comparison_neg {ρ R₀ r : ℝ} (hρ : 0 < ρ) (hρR : ρ < R₀) (hr : r ∈ Ico ρ R₀) :
    r - R₀ - ρ * Real.log (r / R₀) < 0 := by
  have h := strictMonoOn_outerExit_comparison hρ hρR ⟨hr.1, hr.2.le⟩ (right_mem_Icc.mpr hρR.le) hr.2
  simpa [div_self (lt_trans hρ hρR).ne'] using h
/-- Radial outer-exit MFPT is strictly less than isotropic on `[ρ, R₀)`. -/
theorem annulusOuterExitRadial_lt_isotropic {D ρ R₀ r : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    (hρR : ρ < R₀) (hr : r ∈ Ico ρ R₀) :
    annulusOuterExitRadial D ρ R₀ r < annulusOuterExitIsotropic D ρ R₀ r := by
  rw [← sub_neg, annulusOuterExitRadial_def, annulusOuterExitIsotropic_def]
  have hdiff : (R₀ ^ 2 - r ^ 2) / (4 * D) + ρ * (r - R₀) / (2 * D) -
      ((R₀ ^ 2 - r ^ 2) / (4 * D) + ρ ^ 2 * Real.log (r / R₀) / (2 * D)) =
      (ρ / (2 * D)) * (r - R₀ - ρ * Real.log (r / R₀)) := by ring
  rw [hdiff]; exact mul_neg_of_pos_of_neg (by positivity) (outerExit_comparison_neg hρ hρR hr)
/-- Isotropic outer-exit MFPT is strictly less than `diskExitMFPT` on `[ρ, R₀)`. -/
theorem annulusOuterExitIsotropic_lt_diskExitMFPT {D ρ R₀ r : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    (hρR : ρ < R₀) (hr : r ∈ Ico ρ R₀) :
    annulusOuterExitIsotropic D ρ R₀ r < diskExitMFPT D R₀ r := by
  rw [← sub_neg, annulusOuterExitIsotropic_def, diskExitMFPT_def]
  have hR₀ : 0 < R₀ := lt_trans hρ hρR
  have hlog : Real.log (r / R₀) < 0 :=
    Real.log_neg (div_pos (lt_of_lt_of_le hρ hr.1) hR₀) ((div_lt_one hR₀).mpr hr.2)
  have hdiff : (R₀ ^ 2 - r ^ 2) / (4 * D) + ρ ^ 2 * Real.log (r / R₀) / (2 * D) -
      (R₀ ^ 2 - r ^ 2) / (4 * D) = (ρ ^ 2 / (2 * D)) * Real.log (r / R₀) := by ring
  rw [hdiff]; exact mul_neg_of_pos_of_neg (by positivity) hlog
/-- Strict triple ordering: `radial < isotropic < circular (= diskExitMFPT)` on `Ico ρ R₀`. -/
theorem annulusOuterExitRadial_lt_isotropic_lt_diskExit {D ρ R₀ r : ℝ} (hD : 0 < D)
    (hρ : 0 < ρ) (hρR : ρ < R₀) (hr : r ∈ Ico ρ R₀) :
    annulusOuterExitRadial D ρ R₀ r < annulusOuterExitIsotropic D ρ R₀ r ∧
      annulusOuterExitIsotropic D ρ R₀ r < diskExitMFPT D R₀ r :=
  ⟨annulusOuterExitRadial_lt_isotropic hD hρ hρR hr,
    annulusOuterExitIsotropic_lt_diskExitMFPT hD hρ hρR hr⟩

/-- Annular midpoint `r_c = (ρ + R₀) / 2` where radial inner and outer exit MFPTs coincide. -/
def annulusMidpoint (ρ R₀ : ℝ) : ℝ := (ρ + R₀) / 2
theorem annulusMidpoint_def (ρ R₀ : ℝ) : annulusMidpoint ρ R₀ = (ρ + R₀) / 2 := rfl
@[simp, grind =] theorem annulusMidpoint_apply (ρ R₀ : ℝ) :
    annulusMidpoint ρ R₀ = (ρ + R₀) / 2 := rfl
private lemma annulusInnerExitRadial_sub_outer (D ρ R₀ r : ℝ) :
    annulusInnerExitRadial D ρ R₀ r - annulusOuterExitRadial D ρ R₀ r =
      ((R₀ - ρ) / (2 * D)) * (r - annulusMidpoint ρ R₀) := by
  rw [annulusInnerExitRadial_def, annulusOuterExitRadial_def, annulusMidpoint_def]; ring
/-- Radial inner and outer exit MFPTs coincide iff `r = annulusMidpoint ρ R₀`. -/
theorem annulusInnerExitRadial_eq_outer_iff {D ρ R₀ r : ℝ} (hD : 0 < D) (hρR : ρ < R₀) :
    annulusInnerExitRadial D ρ R₀ r = annulusOuterExitRadial D ρ R₀ r ↔
      r = annulusMidpoint ρ R₀ := by
  have hc : 0 < (R₀ - ρ) / (2 * D) := div_pos (sub_pos.mpr hρR) (by positivity)
  rw [← sub_eq_zero, annulusInnerExitRadial_sub_outer, mul_eq_zero, or_iff_right hc.ne',
    sub_eq_zero]
/-- Radial outer exit is strictly faster than inner exit iff `annulusMidpoint ρ R₀ < r`. -/
theorem annulusOuterExitRadial_lt_inner_iff {D ρ R₀ r : ℝ} (hD : 0 < D) (hρR : ρ < R₀) :
    annulusOuterExitRadial D ρ R₀ r < annulusInnerExitRadial D ρ R₀ r ↔
      annulusMidpoint ρ R₀ < r := by
  have hc : 0 < (R₀ - ρ) / (2 * D) := div_pos (sub_pos.mpr hρR) (by positivity)
  rw [← sub_pos, annulusInnerExitRadial_sub_outer, mul_pos_iff_of_pos_left hc, sub_pos]
/-- Radial inner exit is strictly faster than outer exit iff `r < annulusMidpoint ρ R₀`. -/
theorem annulusInnerExitRadial_lt_outer_iff {D ρ R₀ r : ℝ} (hD : 0 < D) (hρR : ρ < R₀) :
    annulusInnerExitRadial D ρ R₀ r < annulusOuterExitRadial D ρ R₀ r ↔
      r < annulusMidpoint ρ R₀ := by
  have hc : 0 < (R₀ - ρ) / (2 * D) := div_pos (sub_pos.mpr hρR) (by positivity)
  rw [← sub_neg, annulusInnerExitRadial_sub_outer]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc (sub_neg.mpr h)⟩
end OuterExit

/-! ### 3. Section 6.1.4: Exit from Both the Inner and Outer Circles of an Annulus -/
section BothExit
/-- General MFPT to exit an annulus through either `r = ρ` or `r = R₀`. -/
def annulusBothExitMFPT (D ρ R₀ α r : ℝ) : ℝ :=
  -(r ^ 2 / (4 * D)) + ((R₀ ^ anisotropyBeta α * ρ ^ 2 - R₀ ^ 2 * ρ ^ anisotropyBeta α) /
    (R₀ ^ anisotropyBeta α - ρ ^ anisotropyBeta α)) / (4 * D) +
    (r ^ anisotropyBeta α / (4 * D)) * ((R₀ ^ 2 - ρ ^ 2) /
      (R₀ ^ anisotropyBeta α - ρ ^ anisotropyBeta α))
theorem annulusBothExitMFPT_def (D ρ R₀ α r : ℝ) :
    annulusBothExitMFPT D ρ R₀ α r = -(r ^ 2 / (4 * D)) +
      ((R₀ ^ anisotropyBeta α * ρ ^ 2 - R₀ ^ 2 * ρ ^ anisotropyBeta α) /
        (R₀ ^ anisotropyBeta α - ρ ^ anisotropyBeta α)) / (4 * D) +
      (r ^ anisotropyBeta α / (4 * D)) * ((R₀ ^ 2 - ρ ^ 2) /
        (R₀ ^ anisotropyBeta α - ρ ^ anisotropyBeta α)) := rfl
@[simp, grind =] theorem annulusBothExitMFPT_apply (D ρ R₀ α r : ℝ) :
    annulusBothExitMFPT D ρ R₀ α r = -(r ^ 2 / (4 * D)) +
      ((R₀ ^ anisotropyBeta α * ρ ^ 2 - R₀ ^ 2 * ρ ^ anisotropyBeta α) /
        (R₀ ^ anisotropyBeta α - ρ ^ anisotropyBeta α)) / (4 * D) +
      (r ^ anisotropyBeta α / (4 * D)) * ((R₀ ^ 2 - ρ ^ 2) /
        (R₀ ^ anisotropyBeta α - ρ ^ anisotropyBeta α)) := rfl
private lemma annulusBothExitMFPT_bdy_zero {D ρ R₀ α : ℝ} (hρ : 0 < ρ) (hρR : ρ < R₀)
    (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) :
    annulusBothExitMFPT D ρ R₀ α ρ = 0 ∧ annulusBothExitMFPT D ρ R₀ α R₀ = 0 := by
  have hne : R₀ ^ anisotropyBeta α - ρ ^ anisotropyBeta α ≠ 0 :=
    sub_ne_zero.mpr (rpow_ne_rpow_of_lt hρ hρR (anisotropyBeta_ne_zero hα0 hα1))
  by_cases hD : D = 0
  · subst hD; simp
  · constructor <;> { rw [annulusBothExitMFPT_def]; field_simp [hD, hne]; ring }
/-- Inner boundary vanishing `annulusBothExitMFPT D ρ R₀ α ρ = 0`. -/
theorem annulusBothExitMFPT_inner {D ρ R₀ α : ℝ} (hρ : 0 < ρ) (hρR : ρ < R₀)
    (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) : annulusBothExitMFPT D ρ R₀ α ρ = 0 :=
  (annulusBothExitMFPT_bdy_zero hρ hρR hα1 hα0).1
/-- Outer boundary vanishing `annulusBothExitMFPT D ρ R₀ α R₀ = 0`. -/
theorem annulusBothExitMFPT_outer {D ρ R₀ α : ℝ} (hρ : 0 < ρ) (hρR : ρ < R₀)
    (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) : annulusBothExitMFPT D ρ R₀ α R₀ = 0 :=
  (annulusBothExitMFPT_bdy_zero hρ hρR hα1 hα0).2

/-- Purely radial limit (`α → 1⁻`) of the both-circle exit MFPT. -/
def annulusBothExitRadial (D ρ R₀ r : ℝ) : ℝ := (ρ - r) * (r - R₀) / (4 * D)
theorem annulusBothExitRadial_def (D ρ R₀ r : ℝ) :
    annulusBothExitRadial D ρ R₀ r = (ρ - r) * (r - R₀) / (4 * D) := rfl
@[simp, grind =] theorem annulusBothExitRadial_apply (D ρ R₀ r : ℝ) :
    annulusBothExitRadial D ρ R₀ r = (ρ - r) * (r - R₀) / (4 * D) := rfl
/-- Inner boundary vanishing `annulusBothExitRadial D ρ R₀ ρ = 0`. -/
@[grind =] theorem annulusBothExitRadial_inner (D ρ R₀ : ℝ) :
    annulusBothExitRadial D ρ R₀ ρ = 0 := by simp
/-- Outer boundary vanishing `annulusBothExitRadial D ρ R₀ R₀ = 0`. -/
@[grind =] theorem annulusBothExitRadial_outer (D ρ R₀ : ℝ) :
    annulusBothExitRadial D ρ R₀ R₀ = 0 := by simp

/-- Isotropic (`α = 0`) both-circle exit MFPT. -/
def annulusBothExitIsotropic (D ρ R₀ r : ℝ) : ℝ :=
  ((R₀ ^ 2 - ρ ^ 2) * Real.log r - (r ^ 2 - ρ ^ 2) * Real.log R₀ +
    (r ^ 2 - R₀ ^ 2) * Real.log ρ) / (4 * D * (Real.log R₀ - Real.log ρ))
theorem annulusBothExitIsotropic_def (D ρ R₀ r : ℝ) : annulusBothExitIsotropic D ρ R₀ r =
    ((R₀ ^ 2 - ρ ^ 2) * Real.log r - (r ^ 2 - ρ ^ 2) * Real.log R₀ +
      (r ^ 2 - R₀ ^ 2) * Real.log ρ) / (4 * D * (Real.log R₀ - Real.log ρ)) := rfl
@[simp, grind =] theorem annulusBothExitIsotropic_apply (D ρ R₀ r : ℝ) :
    annulusBothExitIsotropic D ρ R₀ r =
      ((R₀ ^ 2 - ρ ^ 2) * Real.log r - (r ^ 2 - ρ ^ 2) * Real.log R₀ +
        (r ^ 2 - R₀ ^ 2) * Real.log ρ) / (4 * D * (Real.log R₀ - Real.log ρ)) := rfl
/-- Inner boundary vanishing `annulusBothExitIsotropic D ρ R₀ ρ = 0`. -/
@[grind =] theorem annulusBothExitIsotropic_inner (D ρ R₀ : ℝ) :
    annulusBothExitIsotropic D ρ R₀ ρ = 0 := by
  rw [annulusBothExitIsotropic_def]; simp [sub_self, show (R₀ ^ 2 - ρ ^ 2) * Real.log ρ +
    (ρ ^ 2 - R₀ ^ 2) * Real.log ρ = 0 by ring]
/-- Outer boundary vanishing `annulusBothExitIsotropic D ρ R₀ R₀ = 0`. -/
@[grind =] theorem annulusBothExitIsotropic_outer (D ρ R₀ : ℝ) :
    annulusBothExitIsotropic D ρ R₀ R₀ = 0 := by rw [annulusBothExitIsotropic_def]; simp [sub_self]

/-- Circular-limit profile for both-circle exit with jump discontinuity at `r = ρ`. -/
def annulusBothExitCircLimit (D ρ R₀ r : ℝ) : ℝ :=
  if r = ρ then 0 else diskExitMFPT D R₀ r
theorem annulusBothExitCircLimit_def (D ρ R₀ r : ℝ) :
    annulusBothExitCircLimit D ρ R₀ r = if r = ρ then 0 else diskExitMFPT D R₀ r := rfl
/-- Inner boundary value `annulusBothExitCircLimit D ρ R₀ ρ = 0`. -/
@[simp, grind =] theorem annulusBothExitCircLimit_inner (D ρ R₀ : ℝ) :
    annulusBothExitCircLimit D ρ R₀ ρ = 0 := by simp [annulusBothExitCircLimit_def]
/-- Off-boundary value `annulusBothExitCircLimit D ρ R₀ r = diskExitMFPT D R₀ r` (`r ≠ ρ`). -/
@[simp, grind =] theorem annulusBothExitCircLimit_of_ne {D ρ R₀ r : ℝ} (h : r ≠ ρ) :
    annulusBothExitCircLimit D ρ R₀ r = diskExitMFPT D R₀ r := by
  simp [annulusBothExitCircLimit_def, h]

/-- Radial ODE validity of `annulusBothExitMFPT` on `(0, ∞)` for `α ≠ 0`, `1 + α ≠ 0`. -/
theorem isRadialMFPTSolOn_annulusBothExitMFPT {D ρ R₀ α : ℝ} (hD : D ≠ 0)
    (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) :
    IsRadialMFPTSolOn (fun _ ↦ α) D (Ioi 0) (annulusBothExitMFPT D ρ R₀ α) := by
  let β := anisotropyBeta α
  refine (isRadialMFPTSolOn_uniform_iff isOpen_Ioi ordConnected_Ioi (fun _ h ↦ h)
    ⟨1, zero_lt_one⟩ hα1 hα0 hD _).mpr
    ⟨((R₀ ^ β * ρ ^ 2 - R₀ ^ 2 * ρ ^ β) / (R₀ ^ β - ρ ^ β)) / (4 * D),
    ((R₀ ^ 2 - ρ ^ 2) / (R₀ ^ β - ρ ^ β)) / (4 * D), fun r _ ↦ ?_⟩
  rw [annulusBothExitMFPT_def, ← anisotropyBeta_def]; ring
/-- 2D anisotropic PDE validity of `annulusBothExitMFPT` on `planarAnnulus ρ R₀`. -/
theorem isAnisotropicMFPTSolOn_annulusBothExitMFPT {σ μ ρ R₀ α : ℝ} (hσ : σ ≠ 0)
    (hμ : μ ≠ 0) (hρ : 0 ≤ ρ) (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) :
    IsAnisotropicMFPTSolOn (polarDiffTensor σ μ (fun _ ↦ α)) (planarAnnulus ρ R₀)
      (fun x ↦ annulusBothExitMFPT (σ ^ 2 / (2 * μ)) ρ R₀ α ‖x‖) :=
  isAnisotropic_planar_of_radial hσ hμ hρ α (isRadialMFPTSolOn_annulusBothExitMFPT
    (div_ne_zero (pow_ne_zero 2 hσ) (mul_ne_zero two_ne_zero hμ)) hα1 hα0)
private lemma continuousOn_annulusBothExitMFPT {D ρ R₀ α : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (annulusBothExitMFPT D ρ R₀ α) (Icc ρ R₀) := by
  let β := anisotropyBeta α
  rw [show annulusBothExitMFPT D ρ R₀ α = fun t ↦
    -(t ^ 2 / (4 * D)) + ((R₀ ^ β * ρ ^ 2 - R₀ ^ 2 * ρ ^ β) / (R₀ ^ β - ρ ^ β)) / (4 * D) +
      (t ^ β / (4 * D)) * ((R₀ ^ 2 - ρ ^ 2) / (R₀ ^ β - ρ ^ β))
    from funext (annulusBothExitMFPT_def D ρ R₀ α)]
  exact (((continuousOn_id.pow 2 |>.div_const (4 * D)).neg).add continuousOn_const).add
    (((continuousOn_rpow_Icc hρ β).div_const (4 * D)).mul continuousOn_const)

/-- **Complete `↔` uniqueness for both-circle exit (`α ≠ 0`)**. -/
theorem isRadialMFPTSolOn_annulusBothExitMFPT_iff {D ρ R₀ α : ℝ} (hD : D ≠ 0)
    (hρ : 0 < ρ) (hρR : ρ < R₀) (hα1 : 1 + α ≠ 0) (hα0 : α ≠ 0) (u : ℝ → ℝ) :
    IsRadialMFPTSolOn (fun _ ↦ α) D (Ioo ρ R₀) u ∧ ContinuousOn u (Icc ρ R₀) ∧ u ρ = 0 ∧ u R₀ = 0 ↔
      ∀ r ∈ Icc ρ R₀, u r = annulusBothExitMFPT D ρ R₀ α r := by
  let β := anisotropyBeta α
  have hne : R₀ ^ β - ρ ^ β ≠ 0 :=
    sub_ne_zero.mpr (rpow_ne_rpow_of_lt hρ hρR (anisotropyBeta_ne_zero hα0 hα1))
  constructor
  · rintro ⟨hsol, hcont, hρ0, hR0⟩
    obtain ⟨H₁, H₂, huβ, eqρ, eqR, _, _⟩ := uniform_sol_data hD hρ hρR hα1 hα0 hsol hcont
    have hsub : H₂ * (R₀ ^ β - ρ ^ β) = (R₀ ^ 2 - ρ ^ 2) / (4 * D) := by
      calc H₂ * (R₀ ^ β - ρ ^ β) = (-(R₀ ^ 2 / (4 * D)) + H₁ + H₂ * R₀ ^ β) -
            (-(ρ ^ 2 / (4 * D)) + H₁ + H₂ * ρ ^ β) + (R₀ ^ 2 - ρ ^ 2) / (4 * D) := by ring
        _ = (R₀ ^ 2 - ρ ^ 2) / (4 * D) := by rw [eqR, eqρ, hR0, hρ0]; ring
    have hH₂ : H₂ = ((R₀ ^ 2 - ρ ^ 2) / (R₀ ^ β - ρ ^ β)) / (4 * D) := by
      rw [div_right_comm, ← hsub]; field_simp [hne]
    have hH₁ : H₁ = ((R₀ ^ β * ρ ^ 2 - R₀ ^ 2 * ρ ^ β) / (R₀ ^ β - ρ ^ β)) / (4 * D) := by
      have hval : H₁ = ρ ^ 2 / (4 * D) - H₂ * ρ ^ β := by rw [hρ0] at eqρ; linarith
      rw [hval, hH₂]; field_simp [hD, hne]; ring
    refine eq_on_Icc_of_eq_on_Ioo hρR hcont (continuousOn_annulusBothExitMFPT hρ) fun r hr ↦ ?_
    rw [huβ r hr, hH₁, hH₂, annulusBothExitMFPT_def]; ring
  · intro heq
    exact ⟨radialSol_congr_Icc (isRadialMFPTSolOn_annulusBothExitMFPT hD hα1 hα0) hρ heq,
      (continuousOn_annulusBothExitMFPT hρ).congr heq,
      by rw [heq ρ (left_mem_Icc.mpr hρR.le), annulusBothExitMFPT_inner hρ hρR hα1 hα0],
      by rw [heq R₀ (right_mem_Icc.mpr hρR.le), annulusBothExitMFPT_outer hρ hρR hα1 hα0]⟩

/-- Radial ODE validity of `annulusBothExitIsotropic` on `(0, ∞)`. -/
theorem isRadialMFPTSolOn_annulusBothExitIsotropic {D ρ R₀ : ℝ} (hD : D ≠ 0) (hρ : 0 < ρ)
    (hρR : ρ < R₀) :
    IsRadialMFPTSolOn (fun _ ↦ 0) D (Ioi 0) (annulusBothExitIsotropic D ρ R₀) := by
  have hL : Real.log R₀ - Real.log ρ ≠ 0 := sub_ne_zero.mpr (Real.log_lt_log hρ hρR).ne'
  refine (isRadialMFPTSolOn_isotropic_iff isOpen_Ioi ordConnected_Ioi (fun _ h ↦ h)
    ⟨1, zero_lt_one⟩ hD _).mpr
    ⟨(ρ ^ 2 * Real.log R₀ - R₀ ^ 2 * Real.log ρ) / (4 * D * (Real.log R₀ - Real.log ρ)),
    (R₀ ^ 2 - ρ ^ 2) / (4 * D * (Real.log R₀ - Real.log ρ)), fun r _ ↦ ?_⟩
  rw [annulusBothExitIsotropic_def]; field_simp [hD, hL]; ring
/-- 2D anisotropic PDE validity of `annulusBothExitIsotropic` on `planarAnnulus ρ R₀`. -/
theorem isAnisotropicMFPTSolOn_annulusBothExitIsotropic {σ μ ρ R₀ : ℝ} (hσ : σ ≠ 0)
    (hμ : μ ≠ 0) (hρ : 0 < ρ) (hρR : ρ < R₀) :
    IsAnisotropicMFPTSolOn (polarDiffTensor σ μ (fun _ ↦ 0)) (planarAnnulus ρ R₀)
      (fun x ↦ annulusBothExitIsotropic (σ ^ 2 / (2 * μ)) ρ R₀ ‖x‖) :=
  isAnisotropic_planar_of_radial hσ hμ hρ.le 0 (isRadialMFPTSolOn_annulusBothExitIsotropic
    (div_ne_zero (pow_ne_zero 2 hσ) (mul_ne_zero two_ne_zero hμ)) hρ hρR)
private lemma continuousOn_annulusBothExitIsotropic {D ρ R₀ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (annulusBothExitIsotropic D ρ R₀) (Icc ρ R₀) := by
  rw [show annulusBothExitIsotropic D ρ R₀ = fun t ↦
    ((R₀ ^ 2 - ρ ^ 2) * Real.log t - (t ^ 2 - ρ ^ 2) * Real.log R₀ +
      (t ^ 2 - R₀ ^ 2) * Real.log ρ) / (4 * D * (Real.log R₀ - Real.log ρ))
    from funext (annulusBothExitIsotropic_def D ρ R₀)]
  have hlog : ContinuousOn Real.log (Icc ρ R₀) :=
    Real.continuousOn_log.mono fun _ hr ↦ (lt_of_lt_of_le hρ hr.1).ne'
  exact (((continuousOn_const.mul hlog).sub ((continuousOn_id.pow 2 |>.sub continuousOn_const).mul
    continuousOn_const)).add ((continuousOn_id.pow 2 |>.sub continuousOn_const).mul
    continuousOn_const)).div_const _

/-- **Complete `↔` uniqueness for both-circle isotropic exit (`α = 0`)**. -/
theorem isRadialMFPTSolOn_annulusBothExitIsotropic_iff {D ρ R₀ : ℝ} (hD : D ≠ 0)
    (hρ : 0 < ρ) (hρR : ρ < R₀) (u : ℝ → ℝ) :
    IsRadialMFPTSolOn (fun _ ↦ 0) D (Ioo ρ R₀) u ∧ ContinuousOn u (Icc ρ R₀) ∧ u ρ = 0 ∧ u R₀ = 0 ↔
      ∀ r ∈ Icc ρ R₀, u r = annulusBothExitIsotropic D ρ R₀ r := by
  have hL : Real.log R₀ - Real.log ρ ≠ 0 := sub_ne_zero.mpr (Real.log_lt_log hρ hρR).ne'
  have hden : 4 * D * (Real.log R₀ - Real.log ρ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hD) hL
  constructor
  · rintro ⟨hsol, hcont, hρ0, hR0⟩
    obtain ⟨H₁, H₂, hu, eqρ, eqR, _, _⟩ := isotropic_sol_data hD hρ hρR hsol hcont
    have hsub : H₂ * (Real.log R₀ - Real.log ρ) = (R₀ ^ 2 - ρ ^ 2) / (4 * D) := by
      calc H₂ * (Real.log R₀ - Real.log ρ) = (-(R₀ ^ 2 / (4 * D)) + H₁ + H₂ * Real.log R₀) -
            (-(ρ ^ 2 / (4 * D)) + H₁ + H₂ * Real.log ρ) + (R₀ ^ 2 - ρ ^ 2) / (4 * D) := by ring
        _ = (R₀ ^ 2 - ρ ^ 2) / (4 * D) := by rw [eqR, eqρ, hR0, hρ0]; ring
    have hH₂ : H₂ = (R₀ ^ 2 - ρ ^ 2) / (4 * D * (Real.log R₀ - Real.log ρ)) := by
      rw [eq_div_iff hden, show H₂ * (4 * D * (Real.log R₀ - Real.log ρ)) =
        4 * D * (H₂ * (Real.log R₀ - Real.log ρ)) by ring, hsub]; field_simp [hD]
    have hH₁ : H₁ =
        (ρ ^ 2 * Real.log R₀ - R₀ ^ 2 * Real.log ρ) / (4 * D * (Real.log R₀ - Real.log ρ)) := by
      have hval : H₁ = ρ ^ 2 / (4 * D) - H₂ * Real.log ρ := by rw [hρ0] at eqρ; linarith
      rw [hval, hH₂, eq_div_iff hden]; field_simp [hD, hL]; ring
    refine eq_on_Icc_of_eq_on_Ioo hρR hcont (continuousOn_annulusBothExitIsotropic hρ) fun r hr ↦ ?_
    rw [hu r hr, hH₁, hH₂, annulusBothExitIsotropic_def, eq_div_iff hden]
    field_simp [hD, hL]; ring
  · intro heq
    exact ⟨radialSol_congr_Icc (isRadialMFPTSolOn_annulusBothExitIsotropic hD hρ hρR) hρ heq,
      (continuousOn_annulusBothExitIsotropic hρ).congr heq,
      by rw [heq ρ (left_mem_Icc.mpr hρR.le), annulusBothExitIsotropic_inner],
      by rw [heq R₀ (right_mem_Icc.mpr hρR.le), annulusBothExitIsotropic_outer]⟩

/-- Strict positivity of `annulusBothExitMFPT` on `(ρ, R₀)` for `α ∈ (-1, 1) \ {0}`. -/
theorem annulusBothExitMFPT_pos {D ρ R₀ α r : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hρR : ρ < R₀)
    (hα : α ∈ Ioo (-1) 1) (hα0 : α ≠ 0) (hr : r ∈ Ioo ρ R₀) :
    0 < annulusBothExitMFPT D ρ R₀ α r := by
  have hα1pos : 0 < 1 + α := by linarith [hα.1]
  have hsol := (isRadialMFPTSolOn_annulusBothExitMFPT (ρ := ρ) (R₀ := R₀) hD.ne' hα1pos.ne'
    hα0).mono (fun _ h ↦ lt_trans hρ h.1 : Ioo ρ R₀ ⊆ Ioi 0)
  exact pos_of_isRadialMFPTSolOn_zero_boundary hD hρ hρR (fun _ _ ↦ hα1pos) hsol
    (continuousOn_annulusBothExitMFPT hρ) (annulusBothExitMFPT_inner hρ hρR hα1pos.ne' hα0)
    (annulusBothExitMFPT_outer hρ hρR hα1pos.ne' hα0) r hr
/-- Strict positivity of `annulusBothExitIsotropic` on `(ρ, R₀)`. -/
theorem annulusBothExitIsotropic_pos {D ρ R₀ r : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hρR : ρ < R₀)
    (hr : r ∈ Ioo ρ R₀) : 0 < annulusBothExitIsotropic D ρ R₀ r := by
  have hsol := (isRadialMFPTSolOn_annulusBothExitIsotropic hD.ne' hρ hρR).mono
    (fun _ h ↦ lt_trans hρ h.1 : Ioo ρ R₀ ⊆ Ioi 0)
  exact pos_of_isRadialMFPTSolOn_zero_boundary hD hρ hρR (fun _ _ ↦ by norm_num) hsol
    (continuousOn_annulusBothExitIsotropic hρ)
    (annulusBothExitIsotropic_inner D ρ R₀) (annulusBothExitIsotropic_outer D ρ R₀) r hr

/-- Sharpness witness at `α = 0`: the power ansatz `-(r ^ 2 / (4 * D)) + H₁ + H₂ * r ^ β(0)`
admits no constants `H₁, H₂` vanishing at both `ρ` and `R₀` (`D ≠ 0`, `0 ≤ ρ < R₀`). -/
theorem not_exists_annulusBothExit_power_zero {D ρ R₀ : ℝ} (hD : D ≠ 0) (hρ : 0 ≤ ρ)
    (hρR : ρ < R₀) :
    ¬ ∃ H₁ H₂ : ℝ, let u : ℝ → ℝ := fun r ↦ -(r ^ 2 / (4 * D)) + H₁ + H₂ * r ^ anisotropyBeta 0
      u ρ = 0 ∧ u R₀ = 0 := by
  rintro ⟨H₁, H₂, hρ0, hR0⟩
  dsimp only at hρ0 hR0; simp only [anisotropyBeta_zero, Real.rpow_zero, mul_one] at hρ0 hR0
  have hsub : (R₀ ^ 2 - ρ ^ 2) / (4 * D) = 0 := by
    calc (R₀ ^ 2 - ρ ^ 2) / (4 * D) =
          (-(ρ ^ 2 / (4 * D)) + H₁ + H₂) - (-(R₀ ^ 2 / (4 * D)) + H₁ + H₂) := by ring
      _ = 0 := by rw [hρ0, hR0, sub_zero]
  exact div_ne_zero (pow_sq_sub_pow_sq_pos hρ hρR).ne' (mul_ne_zero (by norm_num) hD) hsub

/-- Radial limit (`α → 1⁻`) of `annulusBothExitMFPT`. -/
theorem tendsto_annulusBothExitMFPT_nhdsLT_one {D ρ R₀ r : ℝ} (hD : D ≠ 0) (hρ : 0 < ρ)
    (hρR : ρ < R₀) (hr : 0 < r) :
    Tendsto (fun α ↦ annulusBothExitMFPT D ρ R₀ α r) (𝓝[<] 1)
      (𝓝 (annulusBothExitRadial D ρ R₀ r)) := by
  have hR₀p := tendsto_const_rpow_comp (lt_trans hρ hρR) tendsto_anisotropyBeta_nhdsLT_one
  have hρp := tendsto_const_rpow_comp hρ tendsto_anisotropyBeta_nhdsLT_one
  have hrp := tendsto_const_rpow_comp hr tendsto_anisotropyBeta_nhdsLT_one
  have hden_ne : R₀ - ρ ≠ 0 := sub_ne_zero.mpr hρR.ne'
  have hden : Tendsto (fun α ↦ R₀ ^ anisotropyBeta α - ρ ^ anisotropyBeta α) (𝓝[<] 1)
      (𝓝 (R₀ - ρ)) := by simpa using hR₀p.sub hρp
  have htarget : -(r ^ 2 / (4 * D)) + ((R₀ ^ (1 : ℝ) * ρ ^ 2 - R₀ ^ 2 * ρ ^ (1 : ℝ)) /
      (R₀ - ρ)) / (4 * D) + (r ^ (1 : ℝ) / (4 * D)) * ((R₀ ^ 2 - ρ ^ 2) / (R₀ - ρ)) =
      annulusBothExitRadial D ρ R₀ r := by
    rw [annulusBothExitRadial_def]; simp only [Real.rpow_one]; field_simp [hD, hden_ne]; ring
  rw [← htarget]
  exact (((tendsto_const_nhds (x := -(r ^ 2 / (4 * D)))).add
    ((((hR₀p.mul (tendsto_const_nhds (x := ρ ^ 2))).sub
      ((tendsto_const_nhds (x := R₀ ^ 2)).mul hρp)).div hden hden_ne).div_const (4 * D))).add
    ((hrp.div_const (4 * D)).mul
      ((tendsto_const_nhds (x := R₀ ^ 2 - ρ ^ 2)).div hden hden_ne))).congr
    fun α ↦ (annulusBothExitMFPT_def D ρ R₀ α r).symm
/-- Isotropic limit (`α → 0`, `α ≠ 0`) of `annulusBothExitMFPT`. -/
theorem tendsto_annulusBothExitMFPT_nhdsNE_zero {D ρ R₀ r : ℝ} (hD : D ≠ 0) (hρ : 0 < ρ)
    (hρR : ρ < R₀) (hr : 0 < r) :
    Tendsto (fun α ↦ annulusBothExitMFPT D ρ R₀ α r) (𝓝[≠] 0)
      (𝓝 (annulusBothExitIsotropic D ρ R₀ r)) := by
  have hR₀ : 0 < R₀ := lt_trans hρ hρR
  have hL : Real.log R₀ - Real.log ρ ≠ 0 := sub_ne_zero.mpr (Real.log_lt_log hρ hρR).ne'
  have hs : Tendsto (fun α : ℝ ↦
      (R₀ ^ anisotropyBeta α - ρ ^ anisotropyBeta α) / anisotropyBeta α) (𝓝[≠] 0)
      (𝓝 (Real.log (R₀ / ρ))) :=
    (tendsto_rpow_sub_div_nhdsNE_zero hR₀ hρ).comp tendsto_anisotropyBeta_nhdsNE_zero_within
  have hden : Tendsto (fun α : ℝ ↦
      4 * D * ((R₀ ^ anisotropyBeta α - ρ ^ anisotropyBeta α) / anisotropyBeta α)) (𝓝[≠] 0)
      (𝓝 (4 * D * (Real.log R₀ - Real.log ρ))) := by
    simpa [Real.log_div hR₀.ne' hρ.ne'] using (tendsto_const_nhds (x := 4 * D)).mul hs
  have hnum := (((tendsto_const_nhds (x := R₀ ^ 2 - ρ ^ 2)).mul
    (tendsto_rpow_one_sub_div_nhdsNE_zero hr)).sub ((tendsto_const_nhds (x := r ^ 2 - ρ ^ 2)).mul
      (tendsto_rpow_one_sub_div_nhdsNE_zero hR₀))).add
    ((tendsto_const_nhds (x := r ^ 2 - R₀ ^ 2)).mul (tendsto_rpow_one_sub_div_nhdsNE_zero hρ))
  have hlim : Tendsto (fun α : ℝ ↦
      ((R₀ ^ 2 - ρ ^ 2) * ((r ^ anisotropyBeta α - 1) / anisotropyBeta α) -
        (r ^ 2 - ρ ^ 2) * ((R₀ ^ anisotropyBeta α - 1) / anisotropyBeta α) +
        (r ^ 2 - R₀ ^ 2) * ((ρ ^ anisotropyBeta α - 1) / anisotropyBeta α)) /
      (4 * D * ((R₀ ^ anisotropyBeta α - ρ ^ anisotropyBeta α) / anisotropyBeta α))) (𝓝[≠] 0)
      (𝓝 (annulusBothExitIsotropic D ρ R₀ r)) := by
    rw [annulusBothExitIsotropic_def]
    exact hnum.div hden (mul_ne_zero (mul_ne_zero (by norm_num) hD) hL)
  refine hlim.congr' ?_
  have hIoo : Ioo (-1 / 2 : ℝ) (1 / 2) \ {0} ∈ 𝓝[≠] 0 :=
    sdiff_mem_nhdsWithin_compl (Ioo_mem_nhds (by norm_num) (by norm_num)) {0}
  filter_upwards [hIoo] with α hα
  have hβ0 : anisotropyBeta α ≠ 0 := anisotropyBeta_ne_zero hα.2 (by linarith [hα.1.1])
  have hne : R₀ ^ anisotropyBeta α - ρ ^ anisotropyBeta α ≠ 0 :=
    sub_ne_zero.mpr (rpow_ne_rpow_of_lt hρ hρR hβ0)
  rw [annulusBothExitMFPT_def]; field_simp [hD, hβ0, hne]; ring
/-- Circular limit (`α → -1⁺`) of `annulusBothExitMFPT` for `r > ρ`. -/
theorem tendsto_annulusBothExitMFPT_nhdsGT_neg_one_of_gt {D ρ R₀ r : ℝ} (hD : D ≠ 0)
    (hρ : 0 < ρ) (hρR : ρ < R₀) (hr : ρ < r) :
    Tendsto (fun α ↦ annulusBothExitMFPT D ρ R₀ α r) (𝓝[>] (-1)) (𝓝 (diskExitMFPT D R₀ r)) := by
  have hR₀ : 0 < R₀ := lt_trans hρ hρR; have hrpos : 0 < r := lt_trans hρ hr
  have hR_lim : Tendsto (fun α : ℝ ↦ (R₀ / ρ) ^ anisotropyBeta α) (𝓝[>] (-1)) (𝓝 0) :=
    (tendsto_rpow_atBot_nhds_zero_of_one_lt ((one_lt_div hρ).mpr hρR)).comp
      tendsto_anisotropyBeta_nhdsGT_neg_one
  have hr_lim : Tendsto (fun α : ℝ ↦ (r / ρ) ^ anisotropyBeta α) (𝓝[>] (-1)) (𝓝 0) :=
    (tendsto_rpow_atBot_nhds_zero_of_one_lt ((one_lt_div hρ).mpr hr)).comp
      tendsto_anisotropyBeta_nhdsGT_neg_one
  have hden : Tendsto (fun α : ℝ ↦ (R₀ / ρ) ^ anisotropyBeta α - 1) (𝓝[>] (-1)) (𝓝 (-1)) := by
    simpa using hR_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hc2 : Tendsto (fun α : ℝ ↦ ((r / ρ) ^ anisotropyBeta α / (4 * D)) *
      ((R₀ ^ 2 - ρ ^ 2) / ((R₀ / ρ) ^ anisotropyBeta α - 1))) (𝓝[>] (-1)) (𝓝 0) := by
    simpa using (hr_lim.div_const (4 * D)).mul
      ((tendsto_const_nhds (x := R₀ ^ 2 - ρ ^ 2)).div hden (by norm_num))
  rw [show diskExitMFPT D R₀ r = -(r ^ 2 / (4 * D)) +
    ((0 * ρ ^ 2 - R₀ ^ 2) / (-1 : ℝ)) / (4 * D) + 0 by rw [diskExitMFPT_def]; ring]
  refine (((tendsto_const_nhds (x := -(r ^ 2 / (4 * D)))).add
    ((((hR_lim.mul (tendsto_const_nhds (x := ρ ^ 2))).sub
      (tendsto_const_nhds (x := R₀ ^ 2))).div hden (by norm_num)).div_const (4 * D))).add
      hc2).congr' ?_
  filter_upwards [nhdsGT_neg_one_Ioo] with α hα
  obtain ⟨hβ0, _⟩ := anisotropyBeta_of_mem_Ioo_neg hα
  set β := anisotropyBeta α
  have hne : R₀ ^ β - ρ ^ β ≠ 0 := sub_ne_zero.mpr (rpow_ne_rpow_of_lt hρ hρR hβ0)
  have hdiv_ne : (R₀ / ρ) ^ β - 1 ≠ 0 := by
    rw [Real.div_rpow hR₀.le hρ.le, sub_ne_zero]; intro heq
    exact hne (sub_eq_zero.mpr (by
      calc R₀ ^ β = (R₀ ^ β / ρ ^ β) * ρ ^ β :=
            (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hρ β).ne').symm
        _ = ρ ^ β := by rw [heq, one_mul]))
  rw [annulusBothExitMFPT_def]
  change -(r ^ 2 / (4 * D)) + (((R₀ / ρ) ^ β * ρ ^ 2 - R₀ ^ 2) / ((R₀ / ρ) ^ β - 1)) / (4 * D) +
      ((r / ρ) ^ β / (4 * D)) * ((R₀ ^ 2 - ρ ^ 2) / ((R₀ / ρ) ^ β - 1)) =
    -(r ^ 2 / (4 * D)) + ((R₀ ^ β * ρ ^ 2 - R₀ ^ 2 * ρ ^ β) / (R₀ ^ β - ρ ^ β)) / (4 * D) +
      (r ^ β / (4 * D)) * ((R₀ ^ 2 - ρ ^ 2) / (R₀ ^ β - ρ ^ β))
  rw [Real.div_rpow hR₀.le hρ.le, Real.div_rpow hrpos.le hρ.le]
  field_simp [hD, hne, hdiv_ne, (Real.rpow_pos_of_pos hρ β).ne']
/-- Circular limit (`α → -1⁺`) of `annulusBothExitMFPT` at `r = ρ` equals `0`. -/
theorem tendsto_annulusBothExitMFPT_nhdsGT_neg_one_inner {D ρ R₀ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ < R₀) : Tendsto (fun α ↦ annulusBothExitMFPT D ρ R₀ α ρ) (𝓝[>] (-1)) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nhdsGT_neg_one_Ioo] with α hα
  exact (annulusBothExitMFPT_inner hρ hρR (by linarith [hα.1]) hα.2.ne).symm
/-- Jump discontinuity of `annulusBothExitCircLimit D ρ R₀` on `[ρ, R₀]` at `r = ρ`. -/
theorem not_continuousWithinAt_annulusBothExitCircLimit {D ρ R₀ : ℝ} (hD : D ≠ 0)
    (hρ : 0 < ρ) (hρR : ρ < R₀) :
    ¬ ContinuousWithinAt (annulusBothExitCircLimit D ρ R₀) (Icc ρ R₀) ρ := by
  intro hc
  have hd : Tendsto (annulusBothExitCircLimit D ρ R₀) (𝓝[Ioo ρ R₀] ρ)
      (𝓝 (diskExitMFPT D R₀ ρ)) := by
    have hcont : ContinuousAt (diskExitMFPT D R₀) ρ := by
      rw [show diskExitMFPT D R₀ = fun t ↦ (R₀ ^ 2 - t ^ 2) / (4 * D) from
        funext (diskExitMFPT_def D R₀)]; fun_prop
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (annulusBothExitCircLimit_of_ne hr.1.ne').symm
  have hnebot : (𝓝[Ioo ρ R₀] ρ).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hρR]; infer_instance
  have hval : (0 : ℝ) = diskExitMFPT D R₀ ρ := tendsto_nhds_unique
    (by simpa using hc.tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)) hd
  rw [diskExitMFPT_def] at hval
  exact div_ne_zero (pow_sq_sub_pow_sq_pos hρ.le hρR).ne' (mul_ne_zero (by norm_num) hD) hval.symm

/-- Radial both-exit MFPT is strictly less than inner-exit MFPT for `ρ < r`. -/
theorem annulusBothExitRadial_lt_inner {D ρ R₀ r : ℝ} (hD : 0 < D) (hρR : ρ < R₀)
    (hr : ρ < r) : annulusBothExitRadial D ρ R₀ r < annulusInnerExitRadial D ρ R₀ r := by
  rw [← sub_pos, annulusInnerExitRadial_def, annulusBothExitRadial_def]
  have hdiff : (ρ ^ 2 - r ^ 2) / (4 * D) + R₀ * (r - ρ) / (2 * D) -
      (ρ - r) * (r - R₀) / (4 * D) = (r - ρ) * (R₀ - ρ) / (4 * D) := by ring
  rw [hdiff]; exact div_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hρR)) (by positivity)
/-- Radial both-exit MFPT is strictly less than outer-exit MFPT for `r < R₀`. -/
theorem annulusBothExitRadial_lt_outer {D ρ R₀ r : ℝ} (hD : 0 < D) (hρR : ρ < R₀)
    (hr : r < R₀) : annulusBothExitRadial D ρ R₀ r < annulusOuterExitRadial D ρ R₀ r := by
  rw [← sub_pos, annulusOuterExitRadial_def, annulusBothExitRadial_def]
  have hdiff : (R₀ ^ 2 - r ^ 2) / (4 * D) + ρ * (r - R₀) / (2 * D) -
      (ρ - r) * (r - R₀) / (4 * D) = (R₀ - r) * (R₀ - ρ) / (4 * D) := by ring
  rw [hdiff]; exact div_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hρR)) (by positivity)
/-- Radial both-exit MFPT is strictly less than both single-exit MFPTs on `(ρ, R₀)`. -/
theorem annulusBothExitRadial_lt_inner_and_outer {D ρ R₀ r : ℝ} (hD : 0 < D) (hρR : ρ < R₀)
    (hr : r ∈ Ioo ρ R₀) :
    annulusBothExitRadial D ρ R₀ r < annulusInnerExitRadial D ρ R₀ r ∧
      annulusBothExitRadial D ρ R₀ r < annulusOuterExitRadial D ρ R₀ r :=
  ⟨annulusBothExitRadial_lt_inner hD hρR hr.1, annulusBothExitRadial_lt_outer hD hρR hr.2⟩
end BothExit

/-! ### 4. `[Nontrivial]` 2D Annular Witnesses (Figure 2: `ρ = 1/2`, `R₀ = 3`, `D = 1/2`) -/
section Witnesses
/-- **Concrete `[Nontrivial]` 2D witnesses** for the three annular MFPTs (`σ = 1`, `μ = 1`,
`D = 1 / 2`, `ρ = 1 / 2`, `R₀ = 3`, `α = 1 / 2`). -/
theorem exists_annulus_fig2_witnesses : ∃ (σ μ ρ R₀ α : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      σ = 1 ∧ μ = 1 ∧ ρ = 1 / 2 ∧ R₀ = 3 ∧ α = 1 / 2 ∧ x₁ = !₂[1, 0] ∧ x₂ = !₂[2, 0] ∧
      x₁ ∈ planarAnnulus ρ R₀ ∧ x₂ ∈ planarAnnulus ρ R₀ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ planarAnnulus ρ R₀ ∧
      IsAnisotropicMFPTSolOn (polarDiffTensor σ μ (fun _ ↦ α)) (planarAnnulus ρ R₀)
        (fun x ↦ annulusInnerExitMFPT (σ ^ 2 / (2 * μ)) ρ R₀ α ‖x‖) ∧
      IsAnisotropicMFPTSolOn (polarDiffTensor σ μ (fun _ ↦ α)) (planarAnnulus ρ R₀)
        (fun x ↦ annulusOuterExitMFPT (σ ^ 2 / (2 * μ)) ρ R₀ α ‖x‖) ∧
      IsAnisotropicMFPTSolOn (polarDiffTensor σ μ (fun _ ↦ α)) (planarAnnulus ρ R₀)
        (fun x ↦ annulusBothExitMFPT (σ ^ 2 / (2 * μ)) ρ R₀ α ‖x‖) ∧
      0 < annulusInnerExitMFPT (σ ^ 2 / (2 * μ)) ρ R₀ α ‖x₁‖ ∧
      0 < annulusOuterExitMFPT (σ ^ 2 / (2 * μ)) ρ R₀ α ‖x₁‖ ∧
      0 < annulusBothExitMFPT (σ ^ 2 / (2 * μ)) ρ R₀ α ‖x₁‖ ∧
      (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) ρ,
        annulusBothExitMFPT (σ ^ 2 / (2 * μ)) ρ R₀ α ‖x‖ = 0) ∧
      (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) R₀,
        annulusBothExitMFPT (σ ^ 2 / (2 * μ)) ρ R₀ α ‖x‖ = 0) ∧
      annulusInnerExitRadial (σ ^ 2 / (2 * μ)) ρ R₀ ‖x₁‖ <
        annulusOuterExitRadial (σ ^ 2 / (2 * μ)) ρ R₀ ‖x₁‖ ∧
      annulusOuterExitRadial (σ ^ 2 / (2 * μ)) ρ R₀ ‖x₂‖ <
        annulusInnerExitRadial (σ ^ 2 / (2 * μ)) ρ R₀ ‖x₂‖ ∧
      ¬ IsAnisotropicMFPTSolOn (polarDiffTensor σ μ (fun _ ↦ α)) (planarAnnulus ρ R₀) (fun _ ↦ 0) ∧
      (∃ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) ρ,
        diskExitMFPT (σ ^ 2 / (2 * μ)) R₀ ‖x‖ ≠ 0) := by
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let x₂ : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  have hx₁ : ‖x₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [x₁]
  have hx₂ : ‖x₂‖ = 2 := by rw [EuclideanSpace.norm_eq]; simp [x₂]
  refine ⟨1, 1, 1 / 2, 3, 1 / 2, x₁, x₂, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [mem_planarAnnulus_iff, hx₁]; norm_num, by rw [mem_planarAnnulus_iff, hx₂]; norm_num,
    by rw [mem_planarAnnulus_iff, norm_zero]; norm_num,
    isAnisotropicMFPTSolOn_annulusInnerExitMFPT one_ne_zero one_ne_zero (by norm_num) (by norm_num)
      (by norm_num),
    isAnisotropicMFPTSolOn_annulusOuterExitMFPT one_ne_zero one_ne_zero (by norm_num) (by norm_num)
      (by norm_num),
    isAnisotropicMFPTSolOn_annulusBothExitMFPT one_ne_zero one_ne_zero (by norm_num) (by norm_num)
      (by norm_num),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx₁]; apply annulusInnerExitMFPT_pos <;> norm_num
  · rw [hx₁]; apply annulusOuterExitMFPT_pos <;> norm_num
  · rw [hx₁]; apply annulusBothExitMFPT_pos <;> norm_num
  · intro x hx; rw [mem_sphere_zero_iff_norm.mp hx]; apply annulusBothExitMFPT_inner <;> norm_num
  · intro x hx; rw [mem_sphere_zero_iff_norm.mp hx]; apply annulusBothExitMFPT_outer <;> norm_num
  · rw [hx₁, annulusInnerExitRadial_lt_outer_iff (by norm_num) (by norm_num),
      annulusMidpoint_def]; norm_num
  · rw [hx₂, annulusOuterExitRadial_lt_inner_iff (by norm_num) (by norm_num),
      annulusMidpoint_def]; norm_num
  · intro hzero
    have hp := (isAnisotropicMFPTSolOn_iff _ _ _).mp hzero |>.2 x₁
      (by rw [mem_planarAnnulus_iff, hx₁]; norm_num)
    have h0 : anisotropicMFPTOp (polarDiffTensor 1 1 (fun _ ↦ 1 / 2)) (fun _ ↦ (0 : ℝ)) x₁ = 0 := by
      rw [anisotropicMFPTOp_apply]; simp
    linarith
  · refine ⟨(1 / 2 : ℝ) • x₁, mem_sphere_zero_iff_norm.mpr ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num), hx₁, mul_one]
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num), hx₁, mul_one, diskExitMFPT_def]; norm_num
end Witnesses
end Papers.arxiv_2404_00400
