module

public import Papers.arxiv_2406_16126.Existence

/-!
# Sequential Existence and Intended-Domain Witnesses (`arXiv:2406.16126`)

Formalizes the sequential solvability and continuous dependence results (**Theorem 2**,
`(\ref{id1m})`, `(\ref{ump})`, `(\ref{umul2nub})`, `(\ref{Fumu})`, `(\ref{umul2nbr})`,
`(\ref{umuc})`) for the nonlocal logarithmic Laplacian integro-differential equations of
Vitali Vougalter and Vitaly Volpert (`arXiv:2406.16126`), together with concrete intended-domain
non-vacuity instantiations in every positive dimension `d ≥ 1` using radial difference-of-Gaussians
(Mexican-hat) resonant-sphere kernels and smooth bounded-Lipschitz nonlinearities.

## Main Results

* `norm_integroDiffSol_sub_le`: quantitative $L^2(\mathbb{R}^d)$ stability bound
  `‖u_m - u‖_{L^2} ≤ ((2\pi)^{d/2} / ε) ‖q_m - q‖_{L^\infty} ‖F(u, \cdot)‖_{L^2}`
  (`(\ref{umul2nub})`–`(\ref{umul2nbr})`).
* `theorem2_core`, `theorem2_one`, `theorem2_high`: **Theorem 2** in dimensions `d = 1` and
  `d ≥ 2`, establishing existence, uniqueness, $L^2(\mathbb{R}^d)$ convergence `u_m → u`, and
  nontriviality of both approximate and limiting solutions.
* `mexicanHat_theorem1_witness`, `mexicanHat_theorem2_witness`: explicit intended-domain
  witnesses in every dimension `d ≥ 1` (`[NeZero d]`) and at every logarithmic spectral parameter
  `a : ℝ` proving that all hypotheses of Theorems 1 and 2 are jointly inhabited with strictly
  nonzero solutions.

## Axioms & Scope

All declarations in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2406_16126

open MeasureTheory PaperLib.MeasureTheory Real Set Filter Complex
open scoped ENNReal FourierTransform InnerProductSpace

/-! ### 1. Quantitative $L^2(\mathbb{R}^d)$ stability (`(\ref{umul2nub})`–`(\ref{umul2nbr})`) -/

section SequentialStability

private lemma eLpNorm_top_logSphereQuotient_sub_lt_top {d : ℕ} (a : ℝ) (G₁ G₂ : Eucl d → ℝ)
    (hlt₁ : eLpNorm (logSphereQuotient a G₁) ⊤ volume < ⊤)
    (hlt₂ : eLpNorm (logSphereQuotient a G₂) ⊤ volume < ⊤) :
    eLpNorm (fun p : Eucl d ↦ logSphereQuotient a G₁ p - logSphereQuotient a G₂ p) ⊤
      volume < ⊤ := by
  have htri :
      eLpNorm (fun p : Eucl d ↦ logSphereQuotient a G₁ p - logSphereQuotient a G₂ p) ⊤ volume ≤
        eLpNorm (logSphereQuotient a G₁) ⊤ volume +
          eLpNorm (logSphereQuotient a G₂) ⊤ volume := by
    refine (eLpNorm_sub_le (f := logSphereQuotient a G₁) (g := logSphereQuotient a G₂)
      (by simp)).trans_eq ?_
    rfl
  exact htri.trans_lt (ENNReal.add_lt_top.mpr ⟨hlt₁, hlt₂⟩)

/-- **Quantitative $L^2(\mathbb{R}^d)$ stability estimate (`(\ref{umul2nub})`–`(\ref{umul2nbr})`)**:
if `u_m, u ∈ L^2(\mathbb{R}^d)` solve (`(\ref{id1m})`) and (`(\ref{id1})`) with kernels `G_m, G`
satisfying `N_{a,m}, N_a < \infty` and `(2\pi)^{d/2} N_{a,m} l ≤ 1 - ε` (`ε > 0`), then
`‖u_m - u‖_{L^2} ≤ ((2\pi)^{d/2} / ε) ‖q_m - q‖_{L^\infty} ‖F(u, \cdot)‖_{L^2}`. -/
theorem norm_integroDiffSol_sub_le {d : ℕ} [NeZero d] {a k l ε : ℝ} (hε : 0 < ε)
    {G_m G : Eucl d → ℝ}
    (hGm : Integrable G_m volume) (hG : Integrable G volume)
    (hlt_m : eLpNorm (logSphereQuotient a G_m) ⊤ volume < ⊤)
    (hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤)
    {F : ℝ → Eucl d → ℝ} {h : Eucl d → ℝ}
    (hF : CaratheodoryLipschitzKernel d F k l h)
    (hcontr_m : (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G_m * l ≤ 1 - ε)
    {u_m u : Lp ℝ 2 (volume : Measure (Eucl d))}
    (hu_m : IsIntegroDiffSol a G_m hGm (nemytskiiL2 F hF) u_m)
    (hu : IsIntegroDiffSol a G hG (nemytskiiL2 F hF) u) :
    ‖u_m - u‖ ≤
      ((2 * Real.pi) ^ ((d : ℝ) / 2) / ε) *
        (eLpNorm (fun p : Eucl d ↦ logSphereQuotient a G_m p - logSphereQuotient a G p)
          ⊤ volume).toReal *
        ‖nemytskiiL2 F hF u‖ := by
  have hum_aux : IsAuxEquationSol a G_m hGm (nemytskiiL2 F hF) u_m u_m :=
    (isIntegroDiffSol_iff_isAuxEquationSol_self a G_m hGm (nemytskiiL2 F hF) u_m).mp hu_m
  have hu_aux : IsAuxEquationSol a G hG (nemytskiiL2 F hF) u u :=
    (isIntegroDiffSol_iff_isAuxEquationSol_self a G hG (nemytskiiL2 F hF) u).mp hu
  have hum_fix : u_m = auxSolMap a G_m hlt_m F hF u_m :=
    unique_isAuxEquationSol a G_m hGm (nemytskiiL2 F hF) u_m u_m _ hum_aux
      (auxSolMap_isAuxEquationSol a G_m hGm hlt_m F hF u_m)
  have hu_fix : u = auxSolMap a G hlt F hF u :=
    unique_isAuxEquationSol a G hG (nemytskiiL2 F hF) u u _ hu_aux
      (auxSolMap_isAuxEquationSol a G hG hlt F hF u)
  let qdiff : Eucl d → ℂ := fun p ↦ logSphereQuotient a G_m p - logSphereQuotient a G p
  let Δ : ℝ := (eLpNorm qdiff ⊤ volume).toReal
  let fm : Lp ℝ 2 (volume : Measure (Eucl d)) := nemytskiiL2 F hF u_m
  let f : Lp ℝ 2 (volume : Measure (Eucl d)) := nemytskiiL2 F hF u
  have hΔ_lt : eLpNorm qdiff ⊤ volume < ⊤ :=
    eLpNorm_top_logSphereQuotient_sub_lt_top a G_m G hlt_m hlt
  have hΔ_nonneg : 0 ≤ Δ := ENNReal.toReal_nonneg
  have hpi_nonneg : 0 ≤ (2 * Real.pi) ^ ((d : ℝ) / 2) := by positivity
  have hNam_nonneg : 0 ≤ resonantQuotientNorm a G_m := resonantQuotientNorm_nonneg a G_m
  let c₁ : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2) * Δ
  let c₂ : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G_m
  have hc₁_nonneg : 0 ≤ c₁ := mul_nonneg hpi_nonneg hΔ_nonneg
  have hc₂_nonneg : 0 ≤ c₂ := mul_nonneg hpi_nonneg hNam_nonneg
  let Uhat : Lp ℂ 2 (volume : Measure (Eucl d)) :=
    Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (u_m - u))
  let Fhat : Lp ℂ 2 (volume : Measure (Eucl d)) :=
    Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp f)
  let Fdhat : Lp ℂ 2 (volume : Measure (Eucl d)) :=
    Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (fm - f))
  have hae_Δ : ∀ᵐ p : Eucl d ∂volume, ‖qdiff p‖ ≤ Δ := by
    have hae_en : ∀ᵐ p : Eucl d ∂volume, ‖qdiff p‖ₑ ≤ eLpNorm qdiff ⊤ volume := by
      rw [eLpNorm_exponent_top]
      · exact ae_le_eLpNormEssSup
      · exact (MemLp.aestronglyMeasurable (memLp_iff.mpr hΔ_lt))
    filter_upwards [hae_en] with p hp
    rw [← ENNReal.ofReal_toReal hΔ_lt.ne, ← ofReal_norm] at hp
    exact (ENNReal.ofReal_le_ofReal_iff hΔ_nonneg).mp hp
  have hae_Nam : ∀ᵐ p : Eucl d ∂volume,
      ‖logSphereQuotient a G_m p‖ ≤ resonantQuotientNorm a G_m := by
    have hae_en : ∀ᵐ p : Eucl d ∂volume,
        ‖logSphereQuotient a G_m p‖ₑ ≤ eLpNorm (logSphereQuotient a G_m) ⊤ volume := by
      rw [eLpNorm_exponent_top]
      · exact ae_le_eLpNormEssSup
      · exact (MemLp.aestronglyMeasurable (memLp_iff.mpr hlt_m))
    filter_upwards [hae_en] with p hp
    rw [eLpNorm_logSphereQuotient_eq_ofReal hlt_m, ← ofReal_norm] at hp
    exact (ENNReal.ofReal_le_ofReal_iff hNam_nonneg).mp hp
  have hum_hat_ae :
      (⇑(Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u_m)) : Eucl d → ℂ) =ᵐ[volume]
        fun p : Eucl d ↦ (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          logSphereQuotient a G_m p * (Fhat p + Fdhat p) := by
    filter_upwards [Filter.EventuallyEq.of_eq
        (congrArg (fun g : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (g : Eucl d → ℂ))
          (by
            conv_lhs => rw [hum_fix] :
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u_m) =
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ
              (ofRealLp (auxSolMap a G_m hlt_m F hF u_m)))),
      coeFn_bochnerPlancherelEquiv_auxSolMap a G_m hlt_m F hF u_m,
      Filter.EventuallyEq.of_eq
        (congrArg (fun g : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (g : Eucl d → ℂ))
          (by
            have hfm : fm = f + (fm - f) := (add_sub_cancel f fm).symm
            calc Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp fm)
                = Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (f + (fm - f))) := by
                    conv_lhs => rw [hfm]
              _ = Fhat + Fdhat := by
                    dsimp only [Fhat, Fdhat]
                    have hadd_lp : ofRealLp (f + (fm - f)) = ofRealLp f + ofRealLp (fm - f) := by
                      rw [ofRealLp_def, ofRealLp_def, ofRealLp_def, map_add]
                    rw [hadd_lp, map_add])),
      Lp.coeFn_add Fhat Fdhat] with p h1 h2 h3 h4
    rw [h1, h2, h3, h4, Pi.add_apply]
  have hu_hat_ae :
      (⇑(Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u)) : Eucl d → ℂ) =ᵐ[volume]
        fun p : Eucl d ↦ (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          logSphereQuotient a G p * Fhat p := by
    filter_upwards [Filter.EventuallyEq.of_eq
        (congrArg (fun g : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (g : Eucl d → ℂ))
          (by
            conv_lhs => rw [hu_fix] :
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u) =
            Lp.bochnerPlancherelEquiv (Eucl d) ℂ
              (ofRealLp (auxSolMap a G hlt F hF u)))),
      coeFn_bochnerPlancherelEquiv_auxSolMap a G hlt F hF u] with p h1 h2
    rw [h1, h2]
  have hae_pt : ∀ᵐ p : Eucl d ∂volume,
      ‖Uhat p‖ ≤ c₁ * ‖Fhat p‖ + c₂ * ‖Fdhat p‖ := by
    filter_upwards [Filter.EventuallyEq.of_eq
        (congrArg (fun g : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (g : Eucl d → ℂ))
          (by
            dsimp only [Uhat]
            rw [ofRealLp_sub, map_sub] :
            Uhat =
              Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u_m) -
                Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u))),
      Lp.coeFn_sub
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u_m))
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u)),
      hum_hat_ae, hu_hat_ae, hae_Δ, hae_Nam] with p h1 h2 h3 h4 hΔp hNp
    rw [h1, h2, Pi.sub_apply, h3, h4]
    have hsplit :
        (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * logSphereQuotient a G_m p *
            (Fhat p + Fdhat p) -
          (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * logSphereQuotient a G p * Fhat p =
        (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * qdiff p * Fhat p +
          (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * logSphereQuotient a G_m p * Fdhat p := by
      dsimp only [qdiff]
      ring
    rw [hsplit]
    calc ‖(((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * qdiff p * Fhat p +
            (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * logSphereQuotient a G_m p * Fdhat p‖
        ≤ ‖(((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * qdiff p * Fhat p‖ +
            ‖(((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * logSphereQuotient a G_m p * Fdhat p‖ :=
          norm_add_le _ _
      _ = (2 * Real.pi) ^ ((d : ℝ) / 2) * ‖qdiff p‖ * ‖Fhat p‖ +
            (2 * Real.pi) ^ ((d : ℝ) / 2) * ‖logSphereQuotient a G_m p‖ * ‖Fdhat p‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hpi_nonneg]
      _ ≤ (2 * Real.pi) ^ ((d : ℝ) / 2) * Δ * ‖Fhat p‖ +
            (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G_m * ‖Fdhat p‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔp hpi_nonneg) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNp hpi_nonneg) (norm_nonneg _))
      _ = c₁ * ‖Fhat p‖ + c₂ * ‖Fdhat p‖ := rfl
  let NF : Lp ℝ 2 (volume : Measure (Eucl d)) :=
    (Lp.memLp Fhat).norm.toLp (fun p : Eucl d ↦ ‖Fhat p‖)
  let NFd : Lp ℝ 2 (volume : Measure (Eucl d)) :=
    (Lp.memLp Fdhat).norm.toLp (fun p : Eucl d ↦ ‖Fdhat p‖)
  let rhsLp : Lp ℝ 2 (volume : Measure (Eucl d)) := c₁ • NF + c₂ • NFd
  have hae_rhs : ∀ᵐ p : Eucl d ∂volume, ‖Uhat p‖ ≤ (rhsLp : Eucl d → ℝ) p := by
    filter_upwards [hae_pt, Lp.coeFn_add (c₁ • NF) (c₂ • NFd),
      Lp.coeFn_smul c₁ NF, Lp.coeFn_smul c₂ NFd,
      (Lp.memLp Fhat).norm.coeFn_toLp, (Lp.memLp Fdhat).norm.coeFn_toLp] with
      p hp hadd hs1 hs2 hn1 hn2
    dsimp only [rhsLp]
    rw [hadd, Pi.add_apply, hs1, Pi.smul_apply, smul_eq_mul, hn1,
      hs2, Pi.smul_apply, smul_eq_mul, hn2]
    exact hp
  have hae_rhs_norm : ∀ᵐ p : Eucl d ∂volume, ‖Uhat p‖ ≤ ‖(rhsLp : Eucl d → ℝ) p‖ :=
    hae_rhs.mono fun _ hp ↦ hp.trans (Real.le_norm_self _)
  have heLp_le : eLpNorm (⇑Uhat) 2 volume ≤ eLpNorm (⇑rhsLp) 2 volume :=
    eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae_rhs_norm
  have hreal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) heLp_le
  rw [← Lp.norm_def, ← Lp.norm_def] at hreal
  have hnorm_NF : ‖NF‖ = ‖Fhat‖ := by
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (Lp.memLp Fhat).norm.coeFn_toLp,
      eLpNorm_norm (hf := Lp.aestronglyMeasurable Fhat)]
  have hnorm_NFd : ‖NFd‖ = ‖Fdhat‖ := by
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (Lp.memLp Fdhat).norm.coeFn_toLp,
      eLpNorm_norm (hf := Lp.aestronglyMeasurable Fdhat)]
  have hrhs_le : ‖rhsLp‖ ≤ c₁ * ‖f‖ + c₂ * ‖fm - f‖ := by
    calc ‖c₁ • NF + c₂ • NFd‖
        ≤ ‖c₁ • NF‖ + ‖c₂ • NFd‖ := norm_add_le _ _
      _ = c₁ * ‖Fhat‖ + c₂ * ‖Fdhat‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁_nonneg,
            Real.norm_of_nonneg hc₂_nonneg, hnorm_NF, hnorm_NFd]
      _ = c₁ * ‖f‖ + c₂ * ‖fm - f‖ := by
          dsimp only [Fhat, Fdhat]
          rw [Lp.norm_bochnerPlancherelEquiv, norm_ofRealLp,
            Lp.norm_bochnerPlancherelEquiv, norm_ofRealLp]
  have hnorm_Uhat : ‖Uhat‖ = ‖u_m - u‖ := by
    dsimp only [Uhat]
    rw [Lp.norm_bochnerPlancherelEquiv, norm_ofRealLp]
  have hub1 : ‖u_m - u‖ ≤ c₁ * ‖f‖ + c₂ * ‖fm - f‖ :=
    (hnorm_Uhat ▸ hreal).trans hrhs_le
  have hub2 : ‖u_m - u‖ ≤ c₁ * ‖f‖ + (c₂ * l) * ‖u_m - u‖ := by
    calc ‖u_m - u‖ ≤ c₁ * ‖f‖ + c₂ * ‖fm - f‖ := hub1
      _ ≤ c₁ * ‖f‖ + c₂ * (l * ‖u_m - u‖) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (norm_nemytskiiL2_sub_le F hF u_m u)
            hc₂_nonneg) _
      _ = c₁ * ‖f‖ + (c₂ * l) * ‖u_m - u‖ := by ring
  have hcoef_le : c₂ * l ≤ 1 - ε := by
    dsimp only [c₂]
    exact hcontr_m
  have hε_mul : ε * ‖u_m - u‖ ≤ c₁ * ‖f‖ := by
    have h1 : (1 - (c₂ * l)) * ‖u_m - u‖ ≤ c₁ * ‖f‖ := by linarith
    have h2 : ε ≤ 1 - c₂ * l := by linarith
    calc ε * ‖u_m - u‖ ≤ (1 - c₂ * l) * ‖u_m - u‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ c₁ * ‖f‖ := h1
  calc ‖u_m - u‖
      ≤ (c₁ * ‖f‖) / ε := (le_div_iff₀' hε).mpr hε_mul
    _ = ((2 * Real.pi) ^ ((d : ℝ) / 2) / ε) * Δ * ‖f‖ := by
          dsimp only [c₁]
          ring

end SequentialStability

/-! ### 2. Theorem 2: Existence in the sense of sequences -/

section Theorem2

/-- Core sequential existence, uniqueness, $L^2(\mathbb{R}^d)$ convergence, and nontriviality
result for **Theorem 2** in arbitrary positive dimension `d` (`[NeZero d]`). -/
theorem theorem2_core {d : ℕ} [NeZero d] {a k l ε : ℝ} (hε : 0 < ε)
    {G_m : ℕ → Eucl d → ℝ} {G : Eucl d → ℝ}
    (hGm : ∀ m, Integrable (G_m m) volume) (hG : Integrable G volume)
    (hlt_m : ∀ m, eLpNorm (logSphereQuotient a (G_m m)) ⊤ volume < ⊤)
    (hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤)
    (hq_tendsto : Filter.Tendsto
      (fun m ↦ eLpNorm (fun p : Eucl d ↦ logSphereQuotient a (G_m m) p - logSphereQuotient a G p)
        ⊤ volume)
      Filter.atTop (nhds 0))
    {F : ℝ → Eucl d → ℝ} {h : Eucl d → ℝ}
    (hF : CaratheodoryLipschitzKernel d F k l h)
    (hcontr_m : ∀ m,
      (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a (G_m m) * l ≤ 1 - ε)
    (hcontr : (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G * l ≤ 1 - ε) :
    (∀ m : ℕ, ∃! u_m : Lp ℝ 2 (volume : Measure (Eucl d)),
        IsIntegroDiffSol a (G_m m) (hGm m) (nemytskiiL2 F hF) u_m) ∧
      (∃! u : Lp ℝ 2 (volume : Measure (Eucl d)),
        IsIntegroDiffSol a G hG (nemytskiiL2 F hF) u) ∧
      (∀ (u_m : ℕ → Lp ℝ 2 (volume : Measure (Eucl d))) (u : Lp ℝ 2 (volume : Measure (Eucl d))),
        (∀ m, IsIntegroDiffSol a (G_m m) (hGm m) (nemytskiiL2 F hF) (u_m m)) →
        IsIntegroDiffSol a G hG (nemytskiiL2 F hF) u →
        Filter.Tendsto u_m Filter.atTop (nhds u)) ∧
      (∀ (m : ℕ) (u_m : Lp ℝ 2 (volume : Measure (Eucl d))),
        IsIntegroDiffSol a (G_m m) (hGm m) (nemytskiiL2 F hF) u_m →
        (volume
          (Function.support
            (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF 0))) ∩
           Function.support (bochnerFourier (fun x : Eucl d ↦ (G_m m x : ℂ)))) ≠ 0) →
        u_m ≠ 0) ∧
      (∀ u : Lp ℝ 2 (volume : Measure (Eucl d)),
        IsIntegroDiffSol a G hG (nemytskiiL2 F hF) u →
        (volume
          (Function.support
            (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF 0))) ∩
           Function.support (bochnerFourier (fun x : Eucl d ↦ (G x : ℂ)))) ≠ 0) →
        u ≠ 0) := by
  have h1m : ∀ m : ℕ,
      (∃! u_m : Lp ℝ 2 (volume : Measure (Eucl d)),
        IsIntegroDiffSol a (G_m m) (hGm m) (nemytskiiL2 F hF) u_m) ∧
      (∀ u_m : Lp ℝ 2 (volume : Measure (Eucl d)),
        IsIntegroDiffSol a (G_m m) (hGm m) (nemytskiiL2 F hF) u_m →
        (volume
          (Function.support
            (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF 0))) ∩
           Function.support (bochnerFourier (fun x : Eucl d ↦ (G_m m x : ℂ)))) ≠ 0) →
        u_m ≠ 0) := by
    intro m
    obtain ⟨⟨um, ⟨_, hum_sol⟩, hum_uniq⟩, hum_ne⟩ :=
      theorem1_core (hGm m) (hlt_m m) hF ((hcontr_m m).trans_lt (by linarith))
    refine ⟨⟨um, hum_sol, fun w hw ↦ ?_⟩, hum_ne⟩
    dsimp only at hw
    have hw_aux : IsAuxEquationSol a (G_m m) (hGm m) (nemytskiiL2 F hF) w w :=
      (isIntegroDiffSol_iff_isAuxEquationSol_self a (G_m m) (hGm m) (nemytskiiL2 F hF) w).mp hw
    have hfix : auxSolMap a (G_m m) (hlt_m m) F hF w = w :=
      unique_isAuxEquationSol a (G_m m) (hGm m) (nemytskiiL2 F hF) w _ w
        (auxSolMap_isAuxEquationSol a (G_m m) (hGm m) (hlt_m m) F hF w) hw_aux
    exact hum_uniq w ⟨hfix, hw⟩
  have h1 :
      (∃! u : Lp ℝ 2 (volume : Measure (Eucl d)),
        IsIntegroDiffSol a G hG (nemytskiiL2 F hF) u) ∧
      (∀ u : Lp ℝ 2 (volume : Measure (Eucl d)),
        IsIntegroDiffSol a G hG (nemytskiiL2 F hF) u →
        (volume
          (Function.support
            (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF 0))) ∩
           Function.support (bochnerFourier (fun x : Eucl d ↦ (G x : ℂ)))) ≠ 0) →
        u ≠ 0) := by
    obtain ⟨⟨u, ⟨_, hu_sol⟩, hu_uniq⟩, hu_ne⟩ :=
      theorem1_core hG hlt hF (hcontr.trans_lt (by linarith))
    refine ⟨⟨u, hu_sol, fun w hw ↦ ?_⟩, hu_ne⟩
    dsimp only at hw
    have hw_aux : IsAuxEquationSol a G hG (nemytskiiL2 F hF) w w :=
      (isIntegroDiffSol_iff_isAuxEquationSol_self a G hG (nemytskiiL2 F hF) w).mp hw
    have hfix : auxSolMap a G hlt F hF w = w :=
      unique_isAuxEquationSol a G hG (nemytskiiL2 F hF) w _ w
        (auxSolMap_isAuxEquationSol a G hG hlt F hF w) hw_aux
    exact hu_uniq w ⟨hfix, hw⟩
  refine ⟨fun m ↦ (h1m m).1, h1.1, ?_, fun m ↦ (h1m m).2, h1.2⟩
  intro u_m u hum_sol hu_sol
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hq_real : Filter.Tendsto
      (fun m ↦ (eLpNorm (fun p : Eucl d ↦ logSphereQuotient a (G_m m) p - logSphereQuotient a G p)
        ⊤ volume).toReal)
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hq_tendsto
  have hbound_tendsto : Filter.Tendsto
      (fun m ↦ ((2 * Real.pi) ^ ((d : ℝ) / 2) / ε) *
        (eLpNorm (fun p : Eucl d ↦ logSphereQuotient a (G_m m) p - logSphereQuotient a G p)
          ⊤ volume).toReal *
        ‖nemytskiiL2 F hF u‖)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, zero_mul] using
      (hq_real.const_mul ((2 * Real.pi) ^ ((d : ℝ) / 2) / ε)).mul_const ‖nemytskiiL2 F hF u‖
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hbound_tendsto
  exact norm_integroDiffSol_sub_le hε (hGm m) hG (hlt_m m) hlt hF (hcontr_m m) (hum_sol m) hu_sol

/-- **Theorem 2 (`d = 1`)**: sequential existence, uniqueness, $L^2(\mathbb{R})$ convergence
`u_m → u`, and nontriviality for approximate kernels `G_m → G` in `L^1(\mathbb{R})` with
`x G_m(x) → x G(x)` in `L^1(\mathbb{R})`, resonant-sphere orthogonality `OrthogonalityCond1D a`
(`(\ref{or3})`), and uniform contraction margin `(2\pi)^{1/2} N_{a,m} l ≤ 1 - ε` (`0 < ε < 1`). -/
theorem theorem2_one {a k l ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1)
    {G_m : ℕ → Eucl 1 → ℝ} {G : Eucl 1 → ℝ}
    (hGm : ∀ m, Integrable (G_m m) volume)
    (hxGm : ∀ m, Integrable (fun x : Eucl 1 ↦ G_m m x • x) volume)
    (hconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x - G x) 1 volume)
      Filter.atTop (nhds 0))
    (hxconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x • x - G x • x) 1 volume)
      Filter.atTop (nhds 0))
    {F : ℝ → Eucl 1 → ℝ} {h : Eucl 1 → ℝ}
    (hF : CaratheodoryLipschitzKernel 1 F k l h)
    (horth : ∀ m, OrthogonalityCond1D a (G_m m))
    (hcontr_m : ∀ m,
      (2 * Real.pi) ^ ((1 : ℝ) / 2) * resonantQuotientNorm a (G_m m) * l ≤ 1 - ε) :
    ∃ (hG : Integrable G volume),
      (∀ m : ℕ, ∃! u_m : Lp ℝ 2 (volume : Measure (Eucl 1)),
          IsIntegroDiffSol a (G_m m) (hGm m) (nemytskiiL2 F hF) u_m) ∧
        (∃! u : Lp ℝ 2 (volume : Measure (Eucl 1)),
          IsIntegroDiffSol a G hG (nemytskiiL2 F hF) u) ∧
        (∀ (u_m : ℕ → Lp ℝ 2 (volume : Measure (Eucl 1))) (u : Lp ℝ 2 (volume : Measure (Eucl 1))),
          (∀ m, IsIntegroDiffSol a (G_m m) (hGm m) (nemytskiiL2 F hF) (u_m m)) →
          IsIntegroDiffSol a G hG (nemytskiiL2 F hF) u →
          Filter.Tendsto u_m Filter.atTop (nhds u)) ∧
        (∀ (m : ℕ) (u_m : Lp ℝ 2 (volume : Measure (Eucl 1))),
          IsIntegroDiffSol a (G_m m) (hGm m) (nemytskiiL2 F hF) u_m →
          (volume
            (Function.support
              (Lp.bochnerPlancherelEquiv (Eucl 1) ℂ (ofRealLp (nemytskiiL2 F hF 0))) ∩
             Function.support (bochnerFourier (fun x : Eucl 1 ↦ (G_m m x : ℂ)))) ≠ 0) →
          u_m ≠ 0) ∧
        (∀ u : Lp ℝ 2 (volume : Measure (Eucl 1)),
          IsIntegroDiffSol a G hG (nemytskiiL2 F hF) u →
          (volume
            (Function.support
              (Lp.bochnerPlancherelEquiv (Eucl 1) ℂ (ofRealLp (nemytskiiL2 F hF 0))) ∩
             Function.support (bochnerFourier (fun x : Eucl 1 ↦ (G x : ℂ)))) ≠ 0) →
          u ≠ 0) := by
  have : Nontrivial (Eucl 1) := nontrivial_eucl 1
  obtain ⟨hG, -⟩ := integrable_of_tendsto_eLpNorm_one hGm hconv
  obtain ⟨hxG, -⟩ := integrable_of_tendsto_eLpNorm_one hxGm hxconv
  have hsphere_m : ∀ m, ∀ p ∈ Metric.sphere (0 : Eucl 1) (Real.exp a),
      bochnerFourier (fun x : Eucl 1 ↦ (G_m m x : ℂ)) p = 0 := fun m ↦
    (orthogonalityCond1D_iff_sphere_zero a (G_m m)).mp (horth m)
  have hsphere : ∀ p ∈ Metric.sphere (0 : Eucl 1) (Real.exp a),
      bochnerFourier (fun x : Eucl 1 ↦ (G x : ℂ)) p = 0 :=
    bochnerFourier_eq_zero_of_tendsto_sphere hGm hconv hsphere_m
  have hlt_m : ∀ m, eLpNorm (logSphereQuotient a (G_m m)) ⊤ volume < ⊤ := fun m ↦
    (lemmaA1_one (hGm m) (hxGm m)).mpr (horth m)
  have hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤ :=
    (eLpNorm_logSphereQuotient_lt_top_iff hG hxG).mpr hsphere
  obtain ⟨hq_tendsto, _, hcontr⟩ := lemmaA2_one hGm hxGm hconv hxconv horth hcontr_m
  have hcontr_m' : ∀ m,
      (2 * Real.pi) ^ (((1 : ℕ) : ℝ) / 2) * resonantQuotientNorm a (G_m m) * l ≤ 1 - ε := by
    simpa using hcontr_m
  have hcontr' :
      (2 * Real.pi) ^ (((1 : ℕ) : ℝ) / 2) * resonantQuotientNorm a G * l ≤ 1 - ε := by
    simpa using hcontr
  exact ⟨hG, theorem2_core hε0 hGm hG hlt_m hlt hq_tendsto hF hcontr_m' hcontr'⟩

/-- **Theorem 2 (`d ≥ 2`)**: sequential existence, uniqueness, $L^2(\mathbb{R}^d)$ convergence
`u_m → u`, and nontriviality for approximate kernels `G_m → G` in `L^1(\mathbb{R}^d)` with
`x G_m(x) → x G(x)` in `L^1(\mathbb{R}^d)`, resonant-sphere orthogonality `OrthogonalityCondHD d a`
(`(\ref{or4})`), and uniform contraction margin `(2\pi)^{d/2} N_{a,m} l ≤ 1 - ε` (`0 < ε < 1`). -/
theorem theorem2_high {d : ℕ} (hd : 2 ≤ d) {a k l ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1)
    {G_m : ℕ → Eucl d → ℝ} {G : Eucl d → ℝ}
    (hGm : ∀ m, Integrable (G_m m) volume)
    (hxGm : ∀ m, Integrable (fun x : Eucl d ↦ G_m m x • x) volume)
    (hconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x - G x) 1 volume)
      Filter.atTop (nhds 0))
    (hxconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x • x - G x • x) 1 volume)
      Filter.atTop (nhds 0))
    {F : ℝ → Eucl d → ℝ} {h : Eucl d → ℝ}
    (hF : CaratheodoryLipschitzKernel d F k l h)
    (horth : ∀ m, OrthogonalityCondHD d a (G_m m))
    (hcontr_m : ∀ m,
      (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a (G_m m) * l ≤ 1 - ε) :
    ∃ (hG : Integrable G volume),
      (∀ m : ℕ, ∃! u_m : Lp ℝ 2 (volume : Measure (Eucl d)),
          IsIntegroDiffSol a (G_m m) (hGm m) (nemytskiiL2 F hF) u_m) ∧
        (∃! u : Lp ℝ 2 (volume : Measure (Eucl d)),
          IsIntegroDiffSol a G hG (nemytskiiL2 F hF) u) ∧
        (∀ (u_m : ℕ → Lp ℝ 2 (volume : Measure (Eucl d))) (u : Lp ℝ 2 (volume : Measure (Eucl d))),
          (∀ m, IsIntegroDiffSol a (G_m m) (hGm m) (nemytskiiL2 F hF) (u_m m)) →
          IsIntegroDiffSol a G hG (nemytskiiL2 F hF) u →
          Filter.Tendsto u_m Filter.atTop (nhds u)) ∧
        (∀ (m : ℕ) (u_m : Lp ℝ 2 (volume : Measure (Eucl d))),
          IsIntegroDiffSol a (G_m m) (hGm m) (nemytskiiL2 F hF) u_m →
          (volume
            (Function.support
              (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF 0))) ∩
             Function.support (bochnerFourier (fun x : Eucl d ↦ (G_m m x : ℂ)))) ≠ 0) →
          u_m ≠ 0) ∧
        (∀ u : Lp ℝ 2 (volume : Measure (Eucl d)),
          IsIntegroDiffSol a G hG (nemytskiiL2 F hF) u →
          (volume
            (Function.support
              (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp (nemytskiiL2 F hF 0))) ∩
             Function.support (bochnerFourier (fun x : Eucl d ↦ (G x : ℂ)))) ≠ 0) →
          u ≠ 0) := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Eucl d) := nontrivial_eucl d
  obtain ⟨hG, -⟩ := integrable_of_tendsto_eLpNorm_one hGm hconv
  obtain ⟨hxG, -⟩ := integrable_of_tendsto_eLpNorm_one hxGm hxconv
  have hsphere_m : ∀ m, ∀ p ∈ Metric.sphere (0 : Eucl d) (Real.exp a),
      bochnerFourier (fun x : Eucl d ↦ (G_m m x : ℂ)) p = 0 := fun m ↦
    (orthogonalityCondHD_iff_sphere_zero d a (G_m m)).mp (horth m)
  have hsphere : ∀ p ∈ Metric.sphere (0 : Eucl d) (Real.exp a),
      bochnerFourier (fun x : Eucl d ↦ (G x : ℂ)) p = 0 :=
    bochnerFourier_eq_zero_of_tendsto_sphere hGm hconv hsphere_m
  have hlt_m : ∀ m, eLpNorm (logSphereQuotient a (G_m m)) ⊤ volume < ⊤ := fun m ↦
    (lemmaA1_high hd (hGm m) (hxGm m)).mpr (horth m)
  have hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤ :=
    (eLpNorm_logSphereQuotient_lt_top_iff hG hxG).mpr hsphere
  obtain ⟨hq_tendsto, _, hcontr⟩ := lemmaA2_high hd hGm hxGm hconv hxconv horth hcontr_m
  exact ⟨hG, theorem2_core hε0 hGm hG hlt_m hlt hq_tendsto hF hcontr_m hcontr⟩

end Theorem2

/-! ### 3. Intended-Domain Non-Vacuity Witnesses (Mexican-Hat Kernel & Sine Nonlinearity) -/

section IntendedDomainWitnesses

/-- Smooth bounded-Lipschitz + Gaussian-inhomogeneous Carathéodory nonlinearity
`F_l(u, x) = l * sin u + exp (-‖x‖² / 2)` on `ℝ × Eucl d`. -/
def sineGaussianNonlinearity (d : ℕ) (l : ℝ) (u : ℝ) (x : Eucl d) : ℝ :=
  l * Real.sin u + Real.exp (-‖x‖ ^ 2 / 2)

/-- `sineGaussianNonlinearity d l` satisfies Assumption 1 (`CaratheodoryLipschitzKernel`) for
every `l > 0` with `k = l` and `h(x) = exp (-‖x‖² / 2) ∈ L^2(\mathbb{R}^d)`. -/
theorem sineGaussianNonlinearity_spec (d : ℕ) {l : ℝ} (hl : 0 < l) :
    CaratheodoryLipschitzKernel d (sineGaussianNonlinearity d l) l l
      (fun x : Eucl d ↦ Real.exp (-‖x‖ ^ 2 / 2)) where
  k_pos := hl
  l_pos := hl
  h_nonneg x := (Real.exp_pos _).le
  h_memLp := memLp_two_gaussian_innerProductSpace
  measurable_right u := by
    unfold sineGaussianNonlinearity
    fun_prop
  growth_bound u x := by
    unfold sineGaussianNonlinearity
    calc |l * Real.sin u + Real.exp (-‖x‖ ^ 2 / 2)|
        ≤ |l * Real.sin u| + |Real.exp (-‖x‖ ^ 2 / 2)| := abs_add_le _ _
      _ = l * |Real.sin u| + Real.exp (-‖x‖ ^ 2 / 2) := by
          rw [abs_mul, abs_of_pos hl, abs_of_pos (Real.exp_pos _)]
      _ ≤ l * |u| + Real.exp (-‖x‖ ^ 2 / 2) :=
          add_le_add_left (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hl.le) _
  lipschitz_bound u₁ u₂ x := by
    unfold sineGaussianNonlinearity
    have hsub :
        (l * Real.sin u₁ + Real.exp (-‖x‖ ^ 2 / 2)) -
          (l * Real.sin u₂ + Real.exp (-‖x‖ ^ 2 / 2)) =
        l * (Real.sin u₁ - Real.sin u₂) := by ring
    rw [hsub, abs_mul, abs_of_pos hl]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le u₁ u₂) hl.le

private lemma support_nemytskii_sineGaussian_inter_mexicanHat_ne_zero
    {d : ℕ} [NeZero d] (a : ℝ) {l : ℝ} (hl : 0 < l) :
    volume
      (Function.support
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ
          (ofRealLp (nemytskiiL2 (sineGaussianNonlinearity d l)
            (sineGaussianNonlinearity_spec d hl) 0))) ∩
       Function.support
        (bochnerFourier (fun x : Eucl d ↦ (mexicanHatKernel (Eucl d) a x : ℂ)))) ≠ 0 := by
  have : Nontrivial (Eucl d) := nontrivial_eucl d
  have hgC_mem : MemLp (fun x : Eucl d ↦ (Real.exp (-‖x‖ ^ 2 / 2) : ℂ)) 2 volume := by
    refine (Complex.ofRealCLM.comp_memLp
      (memLp_two_gaussian_innerProductSpace.toLp
        (fun x : Eucl d ↦ Real.exp (-‖x‖ ^ 2 / 2)))).ae_eq ?_
    filter_upwards [memLp_two_gaussian_innerProductSpace.coeFn_toLp] with x hx
    simp [hx]
  let gLp : Lp ℂ 2 (volume : Measure (Eucl d)) :=
    hgC_mem.toLp (fun x : Eucl d ↦ (Real.exp (-‖x‖ ^ 2 / 2) : ℂ))
  have hofReal_eq :
      ofRealLp (nemytskiiL2 (sineGaussianNonlinearity d l)
        (sineGaussianNonlinearity_spec d hl) 0) = gLp := by
    rw [ofRealLp_def]
    apply Lp.ext_iff.mpr
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL
        (nemytskiiL2 (sineGaussianNonlinearity d l) (sineGaussianNonlinearity_spec d hl) 0),
      coeFn_nemytskiiL2 (sineGaussianNonlinearity d l) (sineGaussianNonlinearity_spec d hl) 0,
      Lp.coeFn_zero ℝ 2 (volume : Measure (Eucl d)),
      hgC_mem.coeFn_toLp] with x hx1 hx2 hx3 hx4
    rw [hx1, Complex.ofRealCLM_apply, hx2, hx3, Pi.zero_apply, hx4]
    simp [sineGaussianNonlinearity]
  have hhat_ae :
      (⇑(Lp.bochnerPlancherelEquiv (Eucl d) ℂ
        (ofRealLp (nemytskiiL2 (sineGaussianNonlinearity d l)
          (sineGaussianNonlinearity_spec d hl) 0))) : Eucl d → ℂ) =ᵐ[volume]
      fun p : Eucl d ↦ (Real.exp (-‖p‖ ^ 2 / 2) : ℂ) := by
    filter_upwards [Filter.EventuallyEq.of_eq
        (congrArg (fun f : Lp ℂ 2 (volume : Measure (Eucl d)) ↦
            (Lp.bochnerPlancherelEquiv (Eucl d) ℂ f : Eucl d → ℂ))
          hofReal_eq),
      (Complex.ofRealCLM.integrable_comp
        integrable_gaussian_innerProductSpace).coeFn_bochnerPlancherelEquiv_toLp hgC_mem] with
      p hp1 hp2
    simp only [Complex.ofRealCLM_apply] at hp2
    rw [hp1, hp2, bochnerFourier_stdGaussian_innerProductSpace]
  have hnull_hat :
      volume
        (Function.support
            (fun p : Eucl d ↦ (Real.exp (-‖p‖ ^ 2 / 2) : ℂ)) \
          Function.support
            (Lp.bochnerPlancherelEquiv (Eucl d) ℂ
              (ofRealLp (nemytskiiL2 (sineGaussianNonlinearity d l)
                (sineGaussianNonlinearity_spec d hl) 0)))) = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hhat_ae)
    rcases hp with ⟨hp1, hp2⟩
    rw [Function.mem_support] at hp1 hp2
    rw [Set.mem_ofPred_eq]
    intro heq
    exact hp2 (heq ▸ hp1)
  have hsub :
      (Set.univ \ Metric.sphere (0 : Eucl d) (Real.exp a)) \
        (Function.support
            (fun p : Eucl d ↦ (Real.exp (-‖p‖ ^ 2 / 2) : ℂ)) \
          Function.support
            (Lp.bochnerPlancherelEquiv (Eucl d) ℂ
              (ofRealLp (nemytskiiL2 (sineGaussianNonlinearity d l)
                (sineGaussianNonlinearity_spec d hl) 0)))) ⊆
      Function.support
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ
          (ofRealLp (nemytskiiL2 (sineGaussianNonlinearity d l)
            (sineGaussianNonlinearity_spec d hl) 0))) ∩
       Function.support
        (bochnerFourier (fun x : Eucl d ↦ (mexicanHatKernel (Eucl d) a x : ℂ))) := by
    intro p hp
    rcases hp with ⟨⟨_, hps⟩, hp_not_diff⟩
    have hg_ne : ((Real.exp (-‖p‖ ^ 2 / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hF_ne :
        Lp.bochnerPlancherelEquiv (Eucl d) ℂ
          (ofRealLp (nemytskiiL2 (sineGaussianNonlinearity d l)
            (sineGaussianNonlinearity_spec d hl) 0)) p ≠ 0 := by
      by_contra h0
      exact hp_not_diff ⟨hg_ne, by simp [Function.mem_support, h0]⟩
    have hG_ne : bochnerFourier (fun x : Eucl d ↦ (mexicanHatKernel (Eucl d) a x : ℂ)) p ≠ 0 := by
      intro h0
      exact hps ((bochnerFourier_mexicanHatKernel_eq_zero_iff a p).mp h0)
    exact ⟨hF_ne, hG_ne⟩
  intro hzero
  have hleft_zero :
      volume
        ((Set.univ \ Metric.sphere (0 : Eucl d) (Real.exp a)) \
          (Function.support
              (fun p : Eucl d ↦ (Real.exp (-‖p‖ ^ 2 / 2) : ℂ)) \
            Function.support
              (Lp.bochnerPlancherelEquiv (Eucl d) ℂ
                (ofRealLp (nemytskiiL2 (sineGaussianNonlinearity d l)
                  (sineGaussianNonlinearity_spec d hl) 0))))) = 0 :=
    measure_mono_null hsub hzero
  have huniv_zero : volume (Set.univ : Set (Eucl d)) = 0 := by
    have h1 :
        volume (Set.univ \ Metric.sphere (0 : Eucl d) (Real.exp a)) = 0 := by
      rw [← MeasureTheory.measure_sdiff_null hnull_hat]
      exact hleft_zero
    have hsphere_zero : volume (Metric.sphere (0 : Eucl d) (Real.exp a)) = 0 :=
      measure_mono_null Set.subset_union_right (volume_zero_union_sphere_eq_zero (Real.exp a))
    rw [← MeasureTheory.measure_sdiff_null hsphere_zero]
    exact h1
  exact Measure.measure_univ_ne_zero.mpr (NeZero.ne _) huniv_zero

/-- **Concrete Intended-Domain Non-Vacuity Witness (Theorem 1)**: in every positive dimension `d`
(`1` or `≥ 2`) and for every logarithmic parameter `a : ℝ`, the radial Mexican-hat kernel
`mexicanHatKernel (Eucl d) a` and the nonlinear kernel `sineGaussianNonlinearity d l` satisfy
every hypothesis of **Theorem 1** (`theorem1_one` / `theorem1_high`), yielding a **strictly
nonzero** unique solution `v_a ≠ 0` in `L^2(\mathbb{R}^d)`. -/
theorem mexicanHat_theorem1_witness (d : ℕ) [NeZero d] (a : ℝ) :
    ∃ (l : ℝ) (hl : 0 < l)
      (hG : Integrable (mexicanHatKernel (Eucl d) a) volume),
      (∃! v_a : Lp ℝ 2 (volume : Measure (Eucl d)),
          IsIntegroDiffSol a (mexicanHatKernel (Eucl d) a) hG
            (nemytskiiL2 (sineGaussianNonlinearity d l)
              (sineGaussianNonlinearity_spec d hl)) v_a) ∧
        (∀ v_a : Lp ℝ 2 (volume : Measure (Eucl d)),
          IsIntegroDiffSol a (mexicanHatKernel (Eucl d) a) hG
            (nemytskiiL2 (sineGaussianNonlinearity d l)
              (sineGaussianNonlinearity_spec d hl)) v_a → v_a ≠ 0) := by
  have : Nontrivial (Eucl d) := nontrivial_eucl d
  let G := mexicanHatKernel (Eucl d) a
  have hG : Integrable G volume := integrable_mexicanHatKernel a
  have hxG : Integrable (fun x : Eucl d ↦ G x • x) volume := integrable_smul_id_mexicanHatKernel a
  have hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤ :=
    eLpNorm_logSphereQuotient_mexicanHatKernel_lt_top a
  let C : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G :=
      mul_nonneg (by positivity) (resonantQuotientNorm_nonneg a G)
    linarith
  let l : ℝ := 1 / (2 * C)
  have hl : 0 < l := by positivity
  have hcontr : (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G * l < 1 := by
    have hle1 : (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G ≤ C := by
      dsimp only [C]; linarith
    have hle2 : (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G * l ≤ C * l :=
      mul_le_mul_of_nonneg_right hle1 hl.le
    have hCl : C * l = 1 / 2 := by
      dsimp only [l]
      field_simp [hC_pos.ne']
    linarith
  obtain ⟨⟨v_a, ⟨_, hv_sol⟩, hv_uniq⟩, hv_ne⟩ :=
    theorem1_core hG hlt (sineGaussianNonlinearity_spec d hl) hcontr
  refine ⟨l, hl, hG, ⟨v_a, hv_sol, fun w hw ↦ ?_⟩, fun w hw ↦
    hv_ne w hw (support_nemytskii_sineGaussian_inter_mexicanHat_ne_zero a hl)⟩
  dsimp only at hw
  have hw_aux : IsAuxEquationSol a G hG
      (nemytskiiL2 (sineGaussianNonlinearity d l) (sineGaussianNonlinearity_spec d hl)) w w :=
    (isIntegroDiffSol_iff_isAuxEquationSol_self a G hG _ w).mp hw
  have hfix : auxSolMap a G hlt (sineGaussianNonlinearity d l)
      (sineGaussianNonlinearity_spec d hl) w = w :=
    unique_isAuxEquationSol a G hG _ w _ w
      (auxSolMap_isAuxEquationSol a G hG hlt _ _ w) hw_aux
  exact hv_uniq w ⟨hfix, hw⟩

/-- **Concrete Intended-Domain Non-Vacuity Witness (Theorem 2)**: in every positive dimension `d`
(`1` or `≥ 2`) and for every logarithmic parameter `a : ℝ`, the sequence
`G_m(x) = (1 + 1/(m + 1)) mexicanHatKernel (Eucl d) a x` converging to
`G(x) = mexicanHatKernel (Eucl d) a x` together with `sineGaussianNonlinearity d l` satisfies
every hypothesis of **Theorem 2** (`theorem2_one` / `theorem2_high`), yielding strictly nonzero
unique solutions `u_m ≠ 0`, a strictly nonzero unique limit `u ≠ 0`, and `u_m → u` in
`L^2(\mathbb{R}^d)`. -/
theorem mexicanHat_theorem2_witness (d : ℕ) [NeZero d] (a : ℝ) :
    ∃ (l : ℝ) (hl : 0 < l)
      (G_m : ℕ → Eucl d → ℝ)
      (hGm : ∀ m, Integrable (G_m m) volume)
      (hG : Integrable (mexicanHatKernel (Eucl d) a) volume),
      (∀ m : ℕ, ∃! u_m : Lp ℝ 2 (volume : Measure (Eucl d)),
          IsIntegroDiffSol a (G_m m) (hGm m)
            (nemytskiiL2 (sineGaussianNonlinearity d l)
              (sineGaussianNonlinearity_spec d hl)) u_m) ∧
        (∃! u : Lp ℝ 2 (volume : Measure (Eucl d)),
          IsIntegroDiffSol a (mexicanHatKernel (Eucl d) a) hG
            (nemytskiiL2 (sineGaussianNonlinearity d l)
              (sineGaussianNonlinearity_spec d hl)) u) ∧
        (∀ (u_m : ℕ → Lp ℝ 2 (volume : Measure (Eucl d)))
            (u : Lp ℝ 2 (volume : Measure (Eucl d))),
          (∀ m, IsIntegroDiffSol a (G_m m) (hGm m)
            (nemytskiiL2 (sineGaussianNonlinearity d l)
              (sineGaussianNonlinearity_spec d hl)) (u_m m)) →
          IsIntegroDiffSol a (mexicanHatKernel (Eucl d) a) hG
            (nemytskiiL2 (sineGaussianNonlinearity d l)
              (sineGaussianNonlinearity_spec d hl)) u →
          Filter.Tendsto u_m Filter.atTop (nhds u)) ∧
        (∀ (m : ℕ) (u_m : Lp ℝ 2 (volume : Measure (Eucl d))),
          IsIntegroDiffSol a (G_m m) (hGm m)
            (nemytskiiL2 (sineGaussianNonlinearity d l)
              (sineGaussianNonlinearity_spec d hl)) u_m → u_m ≠ 0) ∧
        (∀ u : Lp ℝ 2 (volume : Measure (Eucl d)),
          IsIntegroDiffSol a (mexicanHatKernel (Eucl d) a) hG
            (nemytskiiL2 (sineGaussianNonlinearity d l)
              (sineGaussianNonlinearity_spec d hl)) u → u ≠ 0) := by
  have : Nontrivial (Eucl d) := nontrivial_eucl d
  let G := mexicanHatKernel (Eucl d) a
  let c : ℕ → ℝ := fun m ↦ 1 + 1 / ((m : ℝ) + 1)
  let G_m : ℕ → Eucl d → ℝ := fun m x ↦ c m * G x
  have hG : Integrable G volume := integrable_mexicanHatKernel a
  have hxG : Integrable (fun x : Eucl d ↦ G x • x) volume := integrable_smul_id_mexicanHatKernel a
  have hGm : ∀ m, Integrable (G_m m) volume := fun m ↦ hG.const_mul (c m)
  have hxGm : ∀ m, Integrable (fun x : Eucl d ↦ G_m m x • x) volume := by
    intro m
    refine (hxG.smul (c m)).congr (.of_forall fun x ↦ ?_)
    dsimp only [G_m, Pi.smul_apply]
    rw [smul_smul]
  have hc_pos : ∀ m : ℕ, 0 < c m := fun m ↦ by dsimp only [c]; positivity
  have hc_le : ∀ m : ℕ, c m ≤ 2 := fun m ↦ by
    dsimp only [c]
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith
  have hsphere : ∀ p ∈ Metric.sphere (0 : Eucl d) (Real.exp a),
      bochnerFourier (fun x : Eucl d ↦ (G x : ℂ)) p = 0 := fun p hp ↦
    (bochnerFourier_mexicanHatKernel_eq_zero_iff a p).mpr hp
  have hsphere_m : ∀ m, ∀ p ∈ Metric.sphere (0 : Eucl d) (Real.exp a),
      bochnerFourier (fun x : Eucl d ↦ (G_m m x : ℂ)) p = 0 := by
    intro m p hp
    have hcast : (fun x : Eucl d ↦ (G_m m x : ℂ)) =
        (c m : ℂ) • fun x : Eucl d ↦ (G x : ℂ) := by
      ext x
      dsimp only [G_m, Pi.smul_apply]
      rw [Complex.ofReal_mul, ← Complex.real_smul, Complex.coe_smul]
    rw [hcast, bochnerFourier_const_smul, hsphere p hp, smul_zero]
  have hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤ :=
    eLpNorm_logSphereQuotient_mexicanHatKernel_lt_top a
  have hlt_m : ∀ m, eLpNorm (logSphereQuotient a (G_m m)) ⊤ volume < ⊤ := fun m ↦
    (eLpNorm_logSphereQuotient_lt_top_iff (hGm m) (hxGm m)).mpr (hsphere_m m)
  have hconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x - G x) 1 volume)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto
        (fun m : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / ((m : ℝ) + 1)) * eLpNorm G 1 volume)
        Filter.atTop (nhds 0) := by
      have hof : Filter.Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / ((m : ℝ) + 1)))
          Filter.atTop (nhds 0) := by
        simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h1
      have hne_top : eLpNorm G 1 volume ≠ ⊤ :=
        (memLp_one_iff_integrable.mpr hG).eLpNorm_lt_top.ne
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hof (Or.inr hne_top)
    refine h2.congr fun m ↦ ?_
    have heq : (fun x : Eucl d ↦ G_m m x - G x) =
        ((1 : ℝ) / ((m : ℝ) + 1)) • G := by
      ext x
      dsimp only [G_m, c, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
  have hxconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x • x - G x • x) 1 volume)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto
        (fun m : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / ((m : ℝ) + 1)) *
          eLpNorm (fun x : Eucl d ↦ G x • x) 1 volume)
        Filter.atTop (nhds 0) := by
      have hof : Filter.Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 : ℝ) / ((m : ℝ) + 1)))
          Filter.atTop (nhds 0) := by
        simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h1
      have hne_top : eLpNorm (fun x : Eucl d ↦ G x • x) 1 volume ≠ ⊤ :=
        (memLp_one_iff_integrable.mpr hxG).eLpNorm_lt_top.ne
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hof (Or.inr hne_top)
    refine h2.congr fun m ↦ ?_
    have heq : (fun x : Eucl d ↦ G_m m x • x - G x • x) =
        ((1 : ℝ) / ((m : ℝ) + 1)) • (fun x : Eucl d ↦ G x • x) := by
      ext x
      dsimp only [G_m, c, Pi.smul_apply]
      rw [add_mul, one_mul, add_smul, add_sub_cancel_left, smul_smul]
    rw [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
  have hq_tendsto := tendsto_eLpNorm_logSphereQuotient_sub hGm hxGm hconv hxconv hsphere_m
  let C : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G :=
      mul_nonneg (by positivity) (resonantQuotientNorm_nonneg a G)
    linarith
  let l : ℝ := 1 / (4 * C)
  have hl : 0 < l := by positivity
  have hNam_eq : ∀ m : ℕ, resonantQuotientNorm a (G_m m) = c m * resonantQuotientNorm a G := by
    intro m
    rw [resonantQuotientNorm_def, resonantQuotientNorm_def]
    have hq_eq : logSphereQuotient a (G_m m) = (c m : ℂ) • logSphereQuotient a G := by
      ext p
      rw [Pi.smul_apply, logSphereQuotient_def, logSphereQuotient_def]
      have hcast : (fun x : Eucl d ↦ (G_m m x : ℂ)) =
          (c m : ℂ) • fun x : Eucl d ↦ (G x : ℂ) := by
        ext x
        dsimp only [G_m, Pi.smul_apply]
        rw [Complex.ofReal_mul, ← Complex.real_smul, Complex.coe_smul]
      rw [hcast, bochnerFourier_const_smul, smul_eq_mul, mul_div_assoc, ← smul_eq_mul]
    rw [hq_eq, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (hc_pos m).le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hc_pos m).le]
  have hcontr_m : ∀ m : ℕ,
      (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a (G_m m) * l ≤ 1 - (1 / 4 : ℝ) := by
    intro m
    rw [hNam_eq m]
    have hle1 : (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G ≤ C := by
      dsimp only [C]; linarith
    have hCl : C * l = 1 / 4 := by
      dsimp only [l]
      rw [mul_one_div, div_eq_div_iff (mul_ne_zero (by norm_num) hC_pos.ne') (by norm_num)]
      ring
    calc (2 * Real.pi) ^ ((d : ℝ) / 2) * (c m * resonantQuotientNorm a G) * l
        = c m * (((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G) * l) := by ring
      _ ≤ 2 * (C * l) :=
          mul_le_mul (hc_le m) (mul_le_mul_of_nonneg_right hle1 hl.le)
            (mul_nonneg (mul_nonneg (by positivity) (resonantQuotientNorm_nonneg a G)) hl.le)
            (by norm_num)
      _ ≤ 1 - (1 / 4 : ℝ) := by rw [hCl]; norm_num
  have hcontr :
      (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G * l ≤ 1 - (1 / 4 : ℝ) := by
    have hle1 : (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G ≤ C := by
      dsimp only [C]; linarith
    have hCl : C * l = 1 / 4 := by
      dsimp only [l]
      rw [mul_one_div, div_eq_div_iff (mul_ne_zero (by norm_num) hC_pos.ne') (by norm_num)]
      ring
    calc (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G * l
        ≤ C * l := mul_le_mul_of_nonneg_right hle1 hl.le
      _ ≤ 1 - (1 / 4 : ℝ) := by rw [hCl]; norm_num
  obtain ⟨hex_m, hex, hconv_sol, hne_m, hne⟩ :=
    theorem2_core (by norm_num : (0 : ℝ) < 1 / 4) hGm hG hlt_m hlt hq_tendsto
      (sineGaussianNonlinearity_spec d hl) hcontr_m hcontr
  refine ⟨l, hl, G_m, hGm, hG, hex_m, hex, hconv_sol, ?_, ?_⟩
  · intro m u_m hu_m
    apply hne_m m u_m hu_m
    have hsupp_eq :
        Function.support (bochnerFourier (fun x : Eucl d ↦ (G_m m x : ℂ))) =
          Function.support (bochnerFourier (fun x : Eucl d ↦ (G x : ℂ))) := by
      ext p
      have hcast : (fun x : Eucl d ↦ (G_m m x : ℂ)) =
          (c m : ℂ) • fun x : Eucl d ↦ (G x : ℂ) := by
        ext x
        dsimp only [G_m, Pi.smul_apply]
        rw [Complex.ofReal_mul, ← Complex.real_smul, Complex.coe_smul]
      rw [Function.mem_support, Function.mem_support, hcast, bochnerFourier_const_smul,
        smul_eq_mul, mul_ne_zero_iff, Complex.ofReal_ne_zero]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hc_pos m).ne', h⟩⟩
    rw [hsupp_eq]
    exact support_nemytskii_sineGaussian_inter_mexicanHat_ne_zero a hl
  · intro u hu
    exact hne u hu (support_nemytskii_sineGaussian_inter_mexicanHat_ne_zero a hl)

end IntendedDomainWitnesses

end Papers.arxiv_2406_16126
