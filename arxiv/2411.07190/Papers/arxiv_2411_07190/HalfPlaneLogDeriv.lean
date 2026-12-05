module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Application of Meyer's
   theorem on quasicrystals to exponential polynomials and Dirichlet series", arXiv:2411.07190,
   https://arxiv.org/abs/2411.07190, DOI: https://doi.org/10.1007/s00013-025-02140-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07190/README.md.
-/

public import Papers.arxiv_2411_07190.Defs
public import Papers.arxiv_2411_07190.ExtremalFreq
public import Papers.arxiv_2411_07190.WienerSlice

import PaperLib.Analysis.Fourier.IdempotentMeasure.BohrCompactification
import PaperLib.Analysis.Fourier.WienerAlgebra
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Half-Plane Logarithmic-Derivative Expansions for Real-Rooted Dirichlet Series

This module proves the half-plane Dirichlet series expansions for `Q'/Q`, their uniform limits as
`Im z → ±∞`, and the uniqueness of the expansion coefficients when `Q` is an absolutely
convergent Dirichlet series with bounded real frequency support and only real zeros in
S. Yu. Favorov, *Application of Meyer's theorem on quasicrystals to exponential polynomials and
Dirichlet series* (`arXiv:2411.07190`, Remark on line 127 and lines 173–177):

1. **Half-plane Dirichlet series expansions for `Q'/Q`**:
   `DirichletSeries.exists_logDerivHalfPlaneExpansion_of_hasOnlyRealZeros`, combining the Wiener
   slice expansion (`WienerSlice`) with attainment of extremal frequencies (`ExtremalFreq`) and
   Neumann-series inversion for large `|Im z|`.
2. **Uniform asymptotic limits as `Im z → ±∞`**:
   `DirichletSeries.tendsto_logDeriv_atTop_im`, `DirichletSeries.tendsto_logDeriv_atBot_im`, and
   their vertical-line forms `DirichletSeries.tendsto_logDeriv_vertical_atTop` and
   `DirichletSeries.tendsto_logDeriv_vertical_atBot`.
3. **Uniqueness of half-plane expansion data**:
   `DirichletSeries.eqOn_of_hasLogDerivHalfPlaneExpansion`.

## Main declarations

* `Papers.arxiv_2411_07190.DirichletSeries`:
  `exists_logDerivHalfPlaneExpansion_of_hasOnlyRealZeros`, `tendsto_logDeriv_atTop_im`,
  `tendsto_logDeriv_atBot_im`, `tendsto_logDeriv_vertical_atTop`,
  `tendsto_logDeriv_vertical_atBot`, `eqOn_of_hasLogDerivHalfPlaneExpansion`

## Source correspondence

From `main.tex` (`arXiv:2411.07190`):
* Remark on line 127 and lines 173–177:
  `DirichletSeries.exists_logDerivHalfPlaneExpansion_of_hasOnlyRealZeros`,
  `DirichletSeries.tendsto_logDeriv_atTop_im`, `DirichletSeries.tendsto_logDeriv_atBot_im`,
  `DirichletSeries.eqOn_of_hasLogDerivHalfPlaneExpansion`

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2411_07190

/-! ### 1. Existence of Half-Plane Logarithmic-Derivative Expansions -/

private lemma DirichletSeries.exists_upperHalfPlane_expansion
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) :
    ∃ (H : ℝ → ℂ) (h₀Pos : ℂ),
      ∀ z : ℂ, 0 < z.im →
        Summable (fun γ : Set.Ioi (0 : ℝ) ↦
          H γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)) ∧
        deriv (Q : ℂ → ℂ) z / Q z =
          (∑' γ : Set.Ioi (0 : ℝ),
            H γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)) + h₀Pos := by
  obtain ⟨cOf, hcOf_eval, hcOf_indep⟩ := Q.exists_logDeriv_upperHalfPlane_l1_slice hreal
  let Hslice : {y : ℝ // 0 < y} → ℝ → ℂ := fun y ω ↦
    (cOf y).ofConv ω * Complex.exp (2 * Real.pi * (ω : ℂ) * (y.1 : ℂ))
  have hH_eval : ∀ (y : {y : ℝ // 0 < y}) (z : ℂ), z.im = y.1 →
      Summable (fun ω : ℝ ↦ Hslice y ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z)) ∧
      (∑' ω : ℝ, Hslice y ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z)) =
        deriv (Q : ℂ → ℂ) z / Q z := by
    intro y z hzim
    have hz_eq : z = (z.re : ℂ) + (y.1 : ℂ) * Complex.I := by
      rw [← hzim]; exact (Complex.re_add_im z).symm
    have hterm_eq : ∀ ω : ℝ,
        Hslice y ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z) =
          (cOf y).ofConv ω * (BohrReal.realToBohr z.re ω : ℂ) := by
      intro ω
      dsimp only [Hslice]
      rw [BohrReal.realToBohr_apply, fourierChar_mul_coe_eq_exp, mul_assoc, ← Complex.exp_add]
      congr 2
      conv_lhs => rw [hz_eq]
      linear_combination (2 * Real.pi * (ω : ℂ) * (y.1 : ℂ)) * Complex.I_mul_I
    simp_rw [hterm_eq]
    have hsum : Summable fun ω : ℝ ↦ (cOf y).ofConv ω * (BohrReal.realToBohr z.re ω : ℂ) :=
      Summable.of_norm <| by simpa [Circle.norm_coe] using (cOf y).summable_norm_ofConv
    refine ⟨hsum, ?_⟩
    rw [← bohrEvalAlgHom_apply, hcOf_eval y z.re, ← hz_eq]
  have hH_indep : ∀ (y₁ y₂ : {y : ℝ // 0 < y}) (ω₀ : ℝ), Hslice y₁ ω₀ = Hslice y₂ ω₀ :=
    hcOf_indep
  let yOne : {y : ℝ // 0 < y} := ⟨1, zero_lt_one⟩
  let H : ℝ → ℂ := Hslice yOne
  have hH_neg : ∀ ω : ℝ, ω < 0 → H ω = 0 := by
    intro ω hω_neg
    let ω₀ : ℝ := sInf (Function.support Q.coeff)
    have hq₀ : Q.coeff ω₀ ≠ 0 := Q.coeff_sInf_ne_zero_of_hasOnlyRealZeros hreal
    have hΩ_bdd : BddBelow (Function.support Q.coeff) :=
      (Q.isBounded_freqSet.subset Q.support_coeff_subset).bddBelow
    have hω_ge : ∀ μ : ℝ, Q.coeff μ ≠ 0 → ω₀ ≤ μ := fun μ hμ ↦ csInf_le hΩ_bdd hμ
    let tail : ℝ → ℝ := fun μ ↦ if μ = ω₀ then 0 else ‖Q.coeff μ‖
    have htail_sum : Summable tail :=
      Q.summable_norm_coeff.of_nonneg_of_le
        (fun _ ↦ by dsimp only [tail]; split_ifs <;> positivity)
        (fun μ ↦ by dsimp only [tail]; split_ifs <;> simp)
    have htail_lim :
        Tendsto (fun y : ℝ ↦ ∑' μ : ℝ, tail μ * Real.exp (-2 * Real.pi * (μ - ω₀) * y))
          atTop (𝓝 0) :=
      tendsto_tsum_mul_exp_neg_two_pi
        (fun _ ↦ by dsimp only [tail]; split_ifs <;> positivity)
        htail_sum fun μ hμ ↦ by
          dsimp only [tail] at hμ
          split_ifs at hμ with heq
          · exact False.elim (hμ rfl)
          · exact sub_pos.mpr (lt_of_le_of_ne (hω_ge μ (norm_ne_zero_iff.mp hμ)) (Ne.symm heq))
    have hq₀_pos : 0 < ‖Q.coeff ω₀‖ := norm_pos_iff.mpr hq₀
    obtain ⟨Y₀, hY₀_ge1, hY₀⟩ :=
      ((eventually_ge_atTop (1 : ℝ)).and
        (htail_lim.eventually (gt_mem_nhds (half_pos hq₀_pos)))).exists
    obtain ⟨M, _, hM⟩ := Q.exists_freq_bound
    let A : ℝ := ∑' μ : ℝ, ‖Q.coeff μ‖
    let C₀ : ℝ := (4 * Real.pi * (M + |ω₀|) * A) / ‖Q.coeff ω₀‖
    have hH_bound : ∀ y : ℝ, Y₀ ≤ y → ‖H ω‖ ≤ C₀ * Real.exp (2 * Real.pi * ω * y) := by
      intro y hy
      let ySub : {t : ℝ // 0 < t} := ⟨y, by linarith⟩
      dsimp only [H]
      rw [hH_indep yOne ySub ω]
      dsimp only [Hslice]
      have hre : (2 * Real.pi * (ω : ℂ) * (y : ℂ)).re = 2 * Real.pi * ω * y := by
        simp [Complex.mul_re]
      rw [norm_mul, Complex.norm_exp, hre]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      refine ((cOf ySub).norm_ofConv_apply_le ω).trans ?_
      let α_y : ℂ := Q.coeff ω₀ * Complex.exp (-2 * Real.pi * (ω₀ : ℂ) * (y : ℂ))
      have hα_ne : α_y ≠ 0 := mul_ne_zero hq₀ (Complex.exp_ne_zero _)
      let s_y : DiscreteConvolution.AddLpOneAlgebra ℝ :=
        DiscreteConvolution.AddLpOneAlgebra.toConv
          ⟨fun τ : ℝ ↦ if τ = 0 then 0 else
              (Q.coeff (ω₀ + τ) / Q.coeff ω₀) * Complex.exp (-2 * Real.pi * (τ : ℂ) * (y : ℂ)),
            by
              refine memℓp_gen ?_
              simp only [ENNReal.toReal_one, Real.rpow_one]
              refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_)
                ((Equiv.addLeft ω₀).summable_iff.2 (Q.summable_norm_coeff.div_const ‖Q.coeff ω₀‖))
              split_ifs with hτ0
              · simp only [norm_zero, Equiv.coe_addLeft, Function.comp_apply]
                positivity
              · by_cases hq : Q.coeff (ω₀ + τ) = 0
                · simp [hq]
                · have hτ_pos : 0 < τ := by
                    have hle := hω_ge (ω₀ + τ) hq
                    exact lt_of_le_of_ne (by linarith) (Ne.symm hτ0)
                  have hre' : (-2 * Real.pi * (τ : ℂ) * (y : ℂ)).re = -2 * Real.pi * τ * y := by
                    simp [Complex.mul_re]
                  rw [norm_mul, norm_div, Complex.norm_exp, hre']
                  simpa [Function.comp_def] using mul_le_of_le_one_right (by positivity)
                    (exp_neg_two_pi_mul_le_one hτ_pos.le (by linarith))⟩
      have htail_y_sum : ∀ t : ℝ, 0 ≤ t →
          Summable fun μ : ℝ ↦ tail μ * Real.exp (-2 * Real.pi * (μ - ω₀) * t) := by
        intro t ht
        refine htail_sum.of_nonneg_of_le
          (fun _ ↦ by dsimp only [tail]; split_ifs <;> positivity) fun μ ↦ ?_
        by_cases hμ : μ = ω₀
        · simp [tail, hμ]
        · by_cases hq : Q.coeff μ = 0
          · simp [tail, hq]
          · have hgt : 0 < μ - ω₀ := sub_pos.mpr (lt_of_le_of_ne (hω_ge μ hq) (Ne.symm hμ))
            exact mul_le_of_le_one_right (by dsimp only [tail]; split_ifs; positivity)
              (exp_neg_two_pi_mul_le_one hgt.le ht)
      have hs_norm : ‖s_y‖ ≤ 1 / 2 := by
        rw [← DiscreteConvolution.AddLpOneAlgebra.tsum_norm_ofConv]
        have hreindex : (∑' τ : ℝ, ‖s_y.ofConv τ‖) =
            (∑' μ : ℝ, tail μ * Real.exp (-2 * Real.pi * (μ - ω₀) * y)) / ‖Q.coeff ω₀‖ := by
          rw [← (Equiv.addLeft ω₀).tsum_eq
            (fun μ ↦ tail μ * Real.exp (-2 * Real.pi * (μ - ω₀) * y)), ← tsum_div_const]
          refine tsum_congr fun τ ↦ ?_
          dsimp only [s_y, tail]
          simp only [Equiv.coe_addLeft]
          by_cases hτ0 : τ = 0
          · simp [hτ0]
          · have hne : ω₀ + τ ≠ ω₀ := fun h ↦ hτ0 (add_eq_left.mp h)
            have hre' : (-2 * Real.pi * (τ : ℂ) * (y : ℂ)).re = -2 * Real.pi * τ * y := by
              simp [Complex.mul_re]
            simp only [hτ0, hne, ↓reduceIte, norm_mul, norm_div, Complex.norm_exp, hre',
              add_sub_cancel_left]
            ring
        rw [hreindex, div_le_iff₀ hq₀_pos]
        have hmono : (∑' μ : ℝ, tail μ * Real.exp (-2 * Real.pi * (μ - ω₀) * y)) ≤
            ∑' μ : ℝ, tail μ * Real.exp (-2 * Real.pi * (μ - ω₀) * Y₀) := by
          refine (htail_y_sum y (by linarith)).tsum_le_tsum (fun μ ↦ ?_)
            (htail_y_sum Y₀ (by linarith))
          by_cases hμ : μ = ω₀
          · simp [tail, hμ]
          · by_cases hq : Q.coeff μ = 0
            · simp [tail, hq]
            · have hgt : 0 < μ - ω₀ := sub_pos.mpr (lt_of_le_of_ne (hω_ge μ hq) (Ne.symm hμ))
              have hpos : 0 < Real.pi * (μ - ω₀) := mul_pos Real.pi_pos hgt
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
                (by dsimp only [tail]; split_ifs; positivity)
              nlinarith
        linarith
      obtain ⟨v, hv_eq, hv_inv_norm⟩ := isUnit_one_add_of_norm_le_half hs_norm
      have hfactor : Q.slice y =
          DiscreteConvolution.AddLpOneAlgebra.single ω₀ α_y * (1 + s_y) := by
        ext μ
        rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply,
          tsum_eq_single ω₀ (fun ν hν ↦ by
            rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_single_of_ne α_y hν, zero_mul]),
          DiscreteConvolution.AddLpOneAlgebra.ofConv_single_self,
          DiscreteConvolution.AddLpOneAlgebra.ofConv_add_apply,
          Q.ofConv_slice_apply]
        by_cases hμ : μ = ω₀
        · subst hμ
          rw [sub_self, DiscreteConvolution.AddLpOneAlgebra.ofConv_one_zero]
          dsimp only [s_y, α_y]
          simp
        · have hsub0 : μ - ω₀ ≠ 0 := sub_ne_zero.mpr hμ
          rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_one_of_ne hsub0]
          dsimp only [s_y, α_y]
          simp only [hsub0, ↓reduceIte, zero_add, add_sub_cancel]
          calc
            Q.coeff μ * Complex.exp (-2 * Real.pi * (μ : ℂ) * (y : ℂ))
                = (Q.coeff ω₀ * (Q.coeff μ / Q.coeff ω₀)) *
                    (Complex.exp (-2 * Real.pi * (ω₀ : ℂ) * (y : ℂ)) *
                      Complex.exp (-2 * Real.pi * ((μ - ω₀ : ℝ) : ℂ) * (y : ℂ))) := by
                  rw [mul_div_cancel₀ _ hq₀, ← Complex.exp_add]
                  congr 2
                  push_cast
                  ring
            _ = Q.coeff ω₀ * Complex.exp (-2 * Real.pi * (ω₀ : ℂ) * (y : ℂ)) *
                  (Q.coeff μ / Q.coeff ω₀ *
                    Complex.exp (-2 * Real.pi * ((μ - ω₀ : ℝ) : ℂ) * (y : ℂ))) := by ring
      let d_y : DiscreteConvolution.AddLpOneAlgebra ℝ :=
        Q.derivSeries.slice y * DiscreteConvolution.AddLpOneAlgebra.single (-ω₀) α_y⁻¹
      have hcOf_eq : cOf ySub = d_y * (↑v⁻¹ : DiscreteConvolution.AddLpOneAlgebra ℝ) := by
        have hc_mul : cOf ySub * Q.slice y = Q.derivSeries.slice y := by
          apply eq_of_bohrEvalAlgHom_realToBohr_eq
          intro x
          rw [map_mul, hcOf_eval ySub x, Q.bohrEvalAlgHom_realToBohr_slice,
            Q.derivSeries.bohrEvalAlgHom_realToBohr_slice, ← Q.deriv_apply]
          have hQz : Q ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
            have him := hreal _ h0; simp at him; linarith
          exact div_mul_cancel₀ _ hQz
        have h1 : DiscreteConvolution.AddLpOneAlgebra.single ω₀ α_y *
            DiscreteConvolution.AddLpOneAlgebra.single (-ω₀) α_y⁻¹ = 1 := by
          rw [DiscreteConvolution.AddLpOneAlgebra.single_mul_single, add_neg_cancel,
            mul_inv_cancel₀ hα_ne, ← DiscreteConvolution.AddLpOneAlgebra.one_def]
        have h2 : (v : DiscreteConvolution.AddLpOneAlgebra ℝ) *
            (↑v⁻¹ : DiscreteConvolution.AddLpOneAlgebra ℝ) = 1 := by simp
        calc
          cOf ySub = cOf ySub * 1 := (mul_one _).symm
          _ = cOf ySub *
                ((DiscreteConvolution.AddLpOneAlgebra.single ω₀ α_y *
                    DiscreteConvolution.AddLpOneAlgebra.single (-ω₀) α_y⁻¹) *
                  ((v : DiscreteConvolution.AddLpOneAlgebra ℝ) *
                    (↑v⁻¹ : DiscreteConvolution.AddLpOneAlgebra ℝ))) := by
                rw [h1, h2]; simp
          _ = (cOf ySub * Q.slice y) *
                (DiscreteConvolution.AddLpOneAlgebra.single (-ω₀) α_y⁻¹ *
                  (↑v⁻¹ : DiscreteConvolution.AddLpOneAlgebra ℝ)) := by
                rw [hfactor, hv_eq]; ring
          _ = d_y * (↑v⁻¹ : DiscreteConvolution.AddLpOneAlgebra ℝ) := by
                rw [hc_mul]; dsimp only [d_y]; ring
      have hd_norm : ‖d_y‖ ≤ (2 * Real.pi * (M + |ω₀|) * A) / ‖Q.coeff ω₀‖ := by
        rw [← DiscreteConvolution.AddLpOneAlgebra.tsum_norm_ofConv]
        have hterm_d : ∀ τ : ℝ,
            ‖d_y.ofConv τ‖ ≤
              (2 * Real.pi * (M + |ω₀|) / ‖Q.coeff ω₀‖) * ‖Q.coeff (ω₀ + τ)‖ := by
          intro τ
          have hcoord : d_y.ofConv τ = (Q.derivSeries.slice y).ofConv (ω₀ + τ) * α_y⁻¹ := by
            dsimp only [d_y]
            rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply,
              tsum_eq_single (ω₀ + τ) (fun ν hν ↦ by
                have hne : τ - ν ≠ -ω₀ := fun h ↦ hν (by linarith)
                rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_single_of_ne α_y⁻¹ hne, mul_zero]),
              show τ - (ω₀ + τ) = -ω₀ by ring,
              DiscreteConvolution.AddLpOneAlgebra.ofConv_single_self]
          rw [hcoord, DirichletSeries.ofConv_slice_apply, Q.derivSeries_coeff]
          by_cases hq : Q.coeff (ω₀ + τ) = 0
          · simp [hq]
          · have hτ_nonneg : 0 ≤ τ := by linarith [hω_ge (ω₀ + τ) hq]
            dsimp only [α_y]
            have hsimp : (2 * Real.pi * Complex.I * ((ω₀ + τ : ℝ) : ℂ) * Q.coeff (ω₀ + τ)) *
                Complex.exp (-2 * Real.pi * ((ω₀ + τ : ℝ) : ℂ) * (y : ℂ)) *
                (Q.coeff ω₀ * Complex.exp (-2 * Real.pi * (ω₀ : ℂ) * (y : ℂ)))⁻¹ =
                (2 * Real.pi * Complex.I * ((ω₀ + τ : ℝ) : ℂ)) *
                  (Q.coeff (ω₀ + τ) / Q.coeff ω₀) *
                  Complex.exp (-2 * Real.pi * (τ : ℂ) * (y : ℂ)) := by
              rw [mul_inv, ← Complex.exp_neg]
              have hexp_comb : Complex.exp (-2 * Real.pi * ((ω₀ + τ : ℝ) : ℂ) * (y : ℂ)) *
                  Complex.exp (-(-2 * Real.pi * (ω₀ : ℂ) * (y : ℂ))) =
                  Complex.exp (-2 * Real.pi * (τ : ℂ) * (y : ℂ)) := by
                rw [← Complex.exp_add]; congr 1; push_cast; ring
              calc
                (2 * Real.pi * Complex.I * ((ω₀ + τ : ℝ) : ℂ) * Q.coeff (ω₀ + τ)) *
                    Complex.exp (-2 * Real.pi * ((ω₀ + τ : ℝ) : ℂ) * (y : ℂ)) *
                    ((Q.coeff ω₀)⁻¹ * Complex.exp (-(-2 * Real.pi * (ω₀ : ℂ) * (y : ℂ))))
                    = (2 * Real.pi * Complex.I * ((ω₀ + τ : ℝ) : ℂ)) *
                        (Q.coeff (ω₀ + τ) * (Q.coeff ω₀)⁻¹) *
                        (Complex.exp (-2 * Real.pi * ((ω₀ + τ : ℝ) : ℂ) * (y : ℂ)) *
                          Complex.exp (-(-2 * Real.pi * (ω₀ : ℂ) * (y : ℂ)))) := by ring
                _ = (2 * Real.pi * Complex.I * ((ω₀ + τ : ℝ) : ℂ)) *
                      (Q.coeff (ω₀ + τ) / Q.coeff ω₀) *
                      Complex.exp (-2 * Real.pi * (τ : ℂ) * (y : ℂ)) := by
                      rw [hexp_comb, div_eq_mul_inv]
            rw [hsimp]
            have hre' : (-2 * Real.pi * (τ : ℂ) * (y : ℂ)).re = -2 * Real.pi * τ * y := by
              simp [Complex.mul_re]
            rw [norm_mul, norm_mul, norm_div, Complex.norm_exp, hre']
            have hnorm_pref : ‖2 * Real.pi * Complex.I * ((ω₀ + τ : ℝ) : ℂ)‖ ≤
                2 * Real.pi * (M + |ω₀|) := by
              simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs]
              have : |ω₀ + τ| ≤ M + |ω₀| :=
                (hM (ω₀ + τ) hq).trans (le_add_of_nonneg_right (abs_nonneg _))
              nlinarith [Real.pi_pos]
            calc
              ‖2 * Real.pi * Complex.I * ((ω₀ + τ : ℝ) : ℂ)‖ *
                  (‖Q.coeff (ω₀ + τ)‖ / ‖Q.coeff ω₀‖) * Real.exp (-2 * Real.pi * τ * y)
                  ≤ (2 * Real.pi * (M + |ω₀|)) * (‖Q.coeff (ω₀ + τ)‖ / ‖Q.coeff ω₀‖) * 1 := by
                    gcongr
                    exact exp_neg_two_pi_mul_le_one hτ_nonneg (by linarith)
              _ = (2 * Real.pi * (M + |ω₀|) / ‖Q.coeff ω₀‖) * ‖Q.coeff (ω₀ + τ)‖ := by ring
        have hsum_rhs : Summable fun τ : ℝ ↦
            (2 * Real.pi * (M + |ω₀|) / ‖Q.coeff ω₀‖) * ‖Q.coeff (ω₀ + τ)‖ :=
          ((Equiv.addLeft ω₀).summable_iff.2 Q.summable_norm_coeff).mul_left _
        have hsum_shift : (∑' τ : ℝ, ‖Q.coeff (ω₀ + τ)‖) = A :=
          (Equiv.addLeft ω₀).tsum_eq fun μ ↦ ‖Q.coeff μ‖
        calc
          ∑' τ : ℝ, ‖d_y.ofConv τ‖
              ≤ ∑' τ : ℝ, (2 * Real.pi * (M + |ω₀|) / ‖Q.coeff ω₀‖) * ‖Q.coeff (ω₀ + τ)‖ :=
                (hsum_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_d).tsum_le_tsum
                  hterm_d hsum_rhs
          _ = (2 * Real.pi * (M + |ω₀|) / ‖Q.coeff ω₀‖) * ∑' τ : ℝ, ‖Q.coeff (ω₀ + τ)‖ :=
                tsum_mul_left
          _ = (2 * Real.pi * (M + |ω₀|) * A) / ‖Q.coeff ω₀‖ := by rw [hsum_shift]; ring
      rw [hcOf_eq]
      calc
        ‖d_y * (↑v⁻¹ : DiscreteConvolution.AddLpOneAlgebra ℝ)‖
            ≤ ‖d_y‖ * ‖(↑v⁻¹ : DiscreteConvolution.AddLpOneAlgebra ℝ)‖ :=
              DiscreteConvolution.AddLpOneAlgebra.norm_mul_le _ _
        _ ≤ ((2 * Real.pi * (M + |ω₀|) * A) / ‖Q.coeff ω₀‖) * 2 :=
              mul_le_mul hd_norm hv_inv_norm (norm_nonneg _) (by positivity)
        _ = C₀ := by dsimp only [C₀]; ring
    have hlim_zero : Tendsto (fun y : ℝ ↦ C₀ * Real.exp (2 * Real.pi * ω * y)) atTop (𝓝 0) := by
      have hneg : Real.pi * ω < 0 := mul_neg_of_pos_of_neg Real.pi_pos hω_neg
      have hneg2 : 2 * Real.pi * ω < 0 := by
        have : 2 * Real.pi * ω = 2 * (Real.pi * ω) := by ring
        linarith
      have hmul : Tendsto (fun y : ℝ ↦ 2 * Real.pi * ω * y) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg hneg2 tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul C₀
    have hnorm0 : ‖H ω‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim_zero
      ((eventually_ge_atTop Y₀).mono hH_bound)
    exact norm_le_zero_iff.mp hnorm0
  refine ⟨H, H 0, fun z hz ↦ ?_⟩
  let ySub : {t : ℝ // 0 < t} := ⟨z.im, hz⟩
  obtain ⟨hsum_all, heval_all⟩ := hH_eval ySub z rfl
  have hH_eq : ∀ ω : ℝ, Hslice ySub ω = H ω := fun ω ↦ (hH_indep yOne ySub ω).symm
  simp_rw [hH_eq] at hsum_all heval_all
  refine ⟨hsum_all.comp_injective Subtype.val_injective, ?_⟩
  rw [← heval_all, hsum_all.tsum_eq_add_tsum_ite 0]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, add_comm (H 0)]
  congr 1
  have hsupp : Function.support
      (fun ω : ℝ ↦ if ω = 0 then 0 else
        H ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z)) ⊆ Set.Ioi (0 : ℝ) := by
    intro ω hω
    simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall, exists_prop] at hω
    rcases hω with ⟨hne, hval⟩
    rcases lt_trichotomy ω 0 with hlt | rfl | hgt
    · exact False.elim (hval (by simp [hH_neg ω hlt]))
    · exact False.elim (hne rfl)
    · exact hgt
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun γ ↦ ?_
  simp [(Set.mem_Ioi.mp γ.2).ne']

/-- Existence of the half-plane Dirichlet series expansions `\eqref{Q}` of `Q'(z)/Q(z)` in
`Im z > 0` (with `γ > 0`) and `Im z < 0` (with `γ < 0`) for every Dirichlet series `Q` with only
real zeros (Remark on line 127 and lines 173–177 of `main.tex`). -/
theorem DirichletSeries.exists_logDerivHalfPlaneExpansion_of_hasOnlyRealZeros
    {Q : DirichletSeries} (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) :
    ∃ (h : ℝ → ℂ) (h₀Pos h₀Neg : ℂ), HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg := by
  obtain ⟨HPos, h₀Pos, hpos⟩ := Q.exists_upperHalfPlane_expansion hreal
  obtain ⟨HNeg, h₀Neg, hneg⟩ :=
    Q.reflect.exists_upperHalfPlane_expansion (Q.hasOnlyRealZeros_reflect hreal)
  refine ⟨fun ω : ℝ ↦ if 0 < ω then HPos ω else -HNeg (-ω), h₀Pos, -h₀Neg, ?_, ?_⟩
  · intro z hz
    obtain ⟨hsum, heval⟩ := hpos z hz
    have hcongr : ∀ γ : Set.Ioi (0 : ℝ),
        (if 0 < (γ : ℝ) then HPos γ else -HNeg (-γ)) *
          Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z) =
        HPos γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z) := fun γ ↦ by
      simp only [Set.mem_Ioi.mp γ.2, ↓reduceIte]
    simp_rw [hcongr]
    exact ⟨hsum, heval⟩
  · intro z hz
    have hneg_im : 0 < (-z).im := by simp [hz]
    obtain ⟨hsum, heval⟩ := hneg (-z) hneg_im
    let e : Set.Iio (0 : ℝ) ≃ Set.Ioi (0 : ℝ) :=
      { toFun := fun γ ↦ ⟨-γ.1, neg_pos.mpr γ.2⟩
        invFun := fun γ ↦ ⟨-γ.1, neg_lt_zero.mpr γ.2⟩
        left_inv := fun γ ↦ Subtype.ext (neg_neg γ.1)
        right_inv := fun γ ↦ Subtype.ext (neg_neg γ.1) }
    have hterm : ∀ γ : Set.Iio (0 : ℝ),
        (if 0 < (γ : ℝ) then HPos γ else -HNeg (-γ)) *
          Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z) =
        -(HNeg (e γ) * Complex.exp (2 * Real.pi * Complex.I * ((e γ : ℝ) : ℂ) * (-z))) := by
      intro γ
      have hnot : ¬ (0 < (γ : ℝ)) := not_lt.mpr γ.2.le
      simp only [hnot, ↓reduceIte, e, Equiv.coe_fn_mk, Complex.ofReal_neg]
      rw [neg_mul]
      congr 3
      ring
    simp_rw [hterm]
    refine ⟨(e.summable_iff.2 hsum).neg, ?_⟩
    rw [tsum_neg,
      e.tsum_eq (fun γ : Set.Ioi (0 : ℝ) ↦
        HNeg γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (-z)))]
    have hderiv_refl : deriv (Q.reflect : ℂ → ℂ) (-z) = -deriv (Q : ℂ → ℂ) z := by
      have hrefl_eq : (Q.reflect : ℂ → ℂ) = fun w ↦ Q (-w) := funext Q.reflect_apply
      rw [hrefl_eq]
      have hd : HasDerivAt (fun w : ℂ ↦ Q (-w)) (deriv (Q : ℂ → ℂ) (-(-z)) * (-1)) (-z) :=
        (Q.differentiable.differentiableAt.hasDerivAt).comp (-z) (hasDerivAt_neg (-z))
      rw [neg_neg] at hd
      rw [hd.deriv]; ring
    rw [Q.reflect_apply, neg_neg, hderiv_refl] at heval
    have hdiv : deriv (Q : ℂ → ℂ) z / Q z = -(-deriv (Q : ℂ → ℂ) z / Q z) := by ring
    rw [hdiv, heval]; ring

/-! ### 2. Uniform Half-Plane Limits and Uniqueness of Expansion Coefficients -/

/-- Uniform upper-half-plane limit of `Q'/Q`: if `HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg`,
then `deriv Q z / Q z → h₀Pos` uniformly in `Re z` as `Im z → +∞` (`main.tex`, lines 176–177). -/
theorem DirichletSeries.tendsto_logDeriv_atTop_im
    {Q : DirichletSeries} {h : ℝ → ℂ} {h₀Pos h₀Neg : ℂ}
    (hexp : HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg) :
    ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, 0 < Y ∧
      ∀ z : ℂ, Y ≤ z.im → ‖deriv (Q : ℂ → ℂ) z / Q z - h₀Pos‖ < ε := by
  have hsumI := (hexp.1 Complex.I (by simp)).1
  have hnormI := summable_norm_iff.mpr hsumI
  let w : ℝ → ℝ := fun ω ↦ if 0 < ω then ‖h ω‖ * Real.exp (-2 * Real.pi * ω) else 0
  have hw_nonneg : ∀ ω : ℝ, 0 ≤ w ω := fun ω ↦ by dsimp only [w]; split_ifs <;> positivity
  have hw_sum : Summable w := by
    refine (Subtype.val_injective (p := fun ω : ℝ ↦ ω ∈ Set.Ioi (0 : ℝ))).summable_iff
      (f := w) (fun ω hω ↦ ?_) |>.mp ?_
    · by_cases hpos : 0 < ω
      · exact False.elim (hω ⟨⟨ω, hpos⟩, rfl⟩)
      · simp [w, hpos]
    · refine hnormI.congr fun γ ↦ ?_
      have hre : (2 * Real.pi * Complex.I * (γ : ℂ) * Complex.I).re = -2 * Real.pi * γ := by
        simp [Complex.mul_re]
      simp [w, Set.mem_Ioi.mp γ.2, Complex.norm_exp, hre]
  have hlim : Tendsto (fun t : ℝ ↦ ∑' ω : ℝ, w ω * Real.exp (-2 * Real.pi * ω * t))
      atTop (𝓝 0) :=
    tendsto_tsum_mul_exp_neg_two_pi hw_nonneg hw_sum fun ω hω ↦ by
      dsimp only [w] at hω
      split_ifs at hω with hpos
      · exact hpos
      · exact False.elim (hω rfl)
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max 1 (T₀ + 1), by positivity, fun z hz ↦ ?_⟩
  have hz_ge1 : 1 ≤ z.im := (le_max_left 1 (T₀ + 1)).trans hz
  have hz_pos : 0 < z.im := by linarith
  obtain ⟨hsum_z, heq_z⟩ := hexp.1 z hz_pos
  rw [heq_z, add_sub_cancel_right]
  have hnorm_le :
      ‖∑' γ : Set.Ioi (0 : ℝ), h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)‖ ≤
        ∑' γ : Set.Ioi (0 : ℝ), ‖h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)‖ :=
    norm_tsum_le_tsum_norm (summable_norm_iff.mpr hsum_z)
  have hterm_eq : ∀ γ : Set.Ioi (0 : ℝ),
      ‖h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)‖ =
        w γ * Real.exp (-2 * Real.pi * γ * (z.im - 1)) := fun γ ↦ by
    have hre : (2 * Real.pi * Complex.I * (γ : ℂ) * z).re = -2 * Real.pi * γ * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, Complex.norm_exp, hre]
    simp only [w, Set.mem_Ioi.mp γ.2, ↓reduceIte, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hsupp : Function.support (fun ω : ℝ ↦ w ω * Real.exp (-2 * Real.pi * ω * (z.im - 1))) ⊆
      Set.Ioi (0 : ℝ) := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_Ioi] at hnot
    exact Function.mem_support.mp hω (by simp [w, hnot])
  have htsum_eq :
      (∑' γ : Set.Ioi (0 : ℝ), w γ * Real.exp (-2 * Real.pi * γ * (z.im - 1))) =
        ∑' ω : ℝ, w ω * Real.exp (-2 * Real.pi * ω * (z.im - 1)) :=
    tsum_subtype_eq_of_support_subset hsupp
  calc
    ‖∑' γ : Set.Ioi (0 : ℝ), h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)‖
        ≤ ∑' γ : Set.Ioi (0 : ℝ), w γ * Real.exp (-2 * Real.pi * γ * (z.im - 1)) := by
          simpa only [hterm_eq] using hnorm_le
    _ = ∑' ω : ℝ, w ω * Real.exp (-2 * Real.pi * ω * (z.im - 1)) := htsum_eq
    _ < ε := hT₀ (z.im - 1) (by linarith [le_max_right 1 (T₀ + 1)])

/-- Uniform lower-half-plane limit of `Q'/Q`: if `HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg`,
then `deriv Q z / Q z → h₀Neg` uniformly in `Re z` as `Im z → -∞` (`main.tex`, lines 176–177). -/
theorem DirichletSeries.tendsto_logDeriv_atBot_im
    {Q : DirichletSeries} {h : ℝ → ℂ} {h₀Pos h₀Neg : ℂ}
    (hexp : HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg) :
    ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, 0 < Y ∧
      ∀ z : ℂ, z.im ≤ -Y → ‖deriv (Q : ℂ → ℂ) z / Q z - h₀Neg‖ < ε := by
  have hsumI := (hexp.2 (-Complex.I) (by simp)).1
  have hnormI := summable_norm_iff.mpr hsumI
  let w : ℝ → ℝ := fun ω ↦ if ω < 0 then ‖h ω‖ * Real.exp (2 * Real.pi * ω) else 0
  have hw_nonneg : ∀ ω : ℝ, 0 ≤ w ω := fun ω ↦ by dsimp only [w]; split_ifs <;> positivity
  have hw_sum : Summable w := by
    refine (Subtype.val_injective (p := fun ω : ℝ ↦ ω ∈ Set.Iio (0 : ℝ))).summable_iff
      (f := w) (fun ω hω ↦ ?_) |>.mp ?_
    · by_cases hneg : ω < 0
      · exact False.elim (hω ⟨⟨ω, hneg⟩, rfl⟩)
      · simp [w, hneg]
    · refine hnormI.congr fun γ ↦ ?_
      simp [w, Set.mem_Iio.mp γ.2, Complex.norm_exp]
  have hlim : Tendsto (fun t : ℝ ↦ ∑' ω : ℝ, w ω * Real.exp (-2 * Real.pi * (-ω) * t))
      atTop (𝓝 0) :=
    tendsto_tsum_mul_exp_neg_two_pi hw_nonneg hw_sum fun ω hω ↦ by
      dsimp only [w] at hω
      split_ifs at hω with hneg
      · exact neg_pos.mpr hneg
      · exact False.elim (hω rfl)
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max 1 (T₀ + 1), by positivity, fun z hz ↦ ?_⟩
  have hzim_le : z.im ≤ -1 := by linarith [le_max_left 1 (T₀ + 1)]
  have hz_neg : z.im < 0 := by linarith
  obtain ⟨hsum_z, heq_z⟩ := hexp.2 z hz_neg
  rw [heq_z, add_sub_cancel_right]
  have hnorm_le :
      ‖∑' γ : Set.Iio (0 : ℝ), h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)‖ ≤
        ∑' γ : Set.Iio (0 : ℝ), ‖h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)‖ :=
    norm_tsum_le_tsum_norm (summable_norm_iff.mpr hsum_z)
  have hterm_eq : ∀ γ : Set.Iio (0 : ℝ),
      ‖h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)‖ =
        w γ * Real.exp (-2 * Real.pi * (-γ) * (-z.im - 1)) := fun γ ↦ by
    have hre : (2 * Real.pi * Complex.I * (γ : ℂ) * z).re = -2 * Real.pi * γ * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, Complex.norm_exp, hre]
    simp only [w, Set.mem_Iio.mp γ.2, ↓reduceIte, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hsupp : Function.support
      (fun ω : ℝ ↦ w ω * Real.exp (-2 * Real.pi * (-ω) * (-z.im - 1))) ⊆ Set.Iio (0 : ℝ) := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_Iio] at hnot
    exact Function.mem_support.mp hω (by simp [w, hnot])
  have htsum_eq :
      (∑' γ : Set.Iio (0 : ℝ), w γ * Real.exp (-2 * Real.pi * (-γ) * (-z.im - 1))) =
        ∑' ω : ℝ, w ω * Real.exp (-2 * Real.pi * (-ω) * (-z.im - 1)) :=
    tsum_subtype_eq_of_support_subset hsupp
  calc
    ‖∑' γ : Set.Iio (0 : ℝ), h γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z)‖
        ≤ ∑' γ : Set.Iio (0 : ℝ), w γ * Real.exp (-2 * Real.pi * (-γ) * (-z.im - 1)) := by
          simpa only [hterm_eq] using hnorm_le
    _ = ∑' ω : ℝ, w ω * Real.exp (-2 * Real.pi * (-ω) * (-z.im - 1)) := htsum_eq
    _ < ε := hT₀ (-z.im - 1) (by linarith [le_max_right 1 (T₀ + 1)])

/-- Vertical-ray limit `deriv Q (x + y * I) / Q (x + y * I) → h₀Pos` as `y → +∞`. -/
theorem DirichletSeries.tendsto_logDeriv_vertical_atTop
    {Q : DirichletSeries} {h : ℝ → ℂ} {h₀Pos h₀Neg : ℂ}
    (hexp : HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg) (x : ℝ) :
    Tendsto (fun y : ℝ ↦
      deriv (Q : ℂ → ℂ) ((x : ℂ) + (y : ℂ) * Complex.I) /
        Q ((x : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 h₀Pos) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Y, _, hY⟩ := Q.tendsto_logDeriv_atTop_im hexp ε hε
  refine Filter.eventually_atTop.mpr ⟨Y, fun y hy ↦ ?_⟩
  rw [Complex.dist_eq]
  exact hY ((x : ℂ) + (y : ℂ) * Complex.I) (by simp [hy])

/-- Vertical-ray limit `deriv Q (x + y * I) / Q (x + y * I) → h₀Neg` as `y → -∞`. -/
theorem DirichletSeries.tendsto_logDeriv_vertical_atBot
    {Q : DirichletSeries} {h : ℝ → ℂ} {h₀Pos h₀Neg : ℂ}
    (hexp : HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg) (x : ℝ) :
    Tendsto (fun y : ℝ ↦
      deriv (Q : ℂ → ℂ) ((x : ℂ) + (y : ℂ) * Complex.I) /
        Q ((x : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 h₀Neg) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Y, _, hY⟩ := Q.tendsto_logDeriv_atBot_im hexp ε hε
  refine Filter.eventually_atBot.mpr ⟨-Y, fun y hy ↦ ?_⟩
  rw [Complex.dist_eq]
  exact hY ((x : ℂ) + (y : ℂ) * Complex.I) (by simp [hy])

/-- Uniqueness of half-plane logarithmic-derivative expansion coefficients: any two expansions
`HasLogDerivHalfPlaneExpansion Q h₁ h₀Pos₁ h₀Neg₁` and
`HasLogDerivHalfPlaneExpansion Q h₂ h₀Pos₂ h₀Neg₂` of the same `Q` share `h₀Pos₁ = h₀Pos₂`,
`h₀Neg₁ = h₀Neg₂`, and `h₁ γ = h₂ γ` for all `γ ≠ 0`. -/
theorem DirichletSeries.eqOn_of_hasLogDerivHalfPlaneExpansion
    {Q : DirichletSeries} {h₁ h₂ : ℝ → ℂ} {h₀Pos₁ h₀Pos₂ h₀Neg₁ h₀Neg₂ : ℂ}
    (hexp₁ : HasLogDerivHalfPlaneExpansion Q h₁ h₀Pos₁ h₀Neg₁)
    (hexp₂ : HasLogDerivHalfPlaneExpansion Q h₂ h₀Pos₂ h₀Neg₂) :
    h₀Pos₁ = h₀Pos₂ ∧ h₀Neg₁ = h₀Neg₂ ∧ ∀ γ : ℝ, γ ≠ 0 → h₁ γ = h₂ γ := by
  have hpos_eq : h₀Pos₁ = h₀Pos₂ := by
    by_contra hne
    let ε : ℝ := ‖h₀Pos₁ - h₀Pos₂‖ / 2
    have hε : 0 < ε := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    obtain ⟨Y₁, _, hY₁⟩ := Q.tendsto_logDeriv_atTop_im hexp₁ ε hε
    obtain ⟨Y₂, _, hY₂⟩ := Q.tendsto_logDeriv_atTop_im hexp₂ ε hε
    let z : ℂ := ((max Y₁ Y₂ : ℝ) : ℂ) * Complex.I
    have h1 := hY₁ z (by simp [z])
    have h2 := hY₂ z (by simp [z])
    have htri : ‖h₀Pos₁ - h₀Pos₂‖ ≤
        ‖deriv (Q : ℂ → ℂ) z / Q z - h₀Pos₁‖ + ‖deriv (Q : ℂ → ℂ) z / Q z - h₀Pos₂‖ := by
      simpa only [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub h₀Pos₁
        (deriv (Q : ℂ → ℂ) z / Q z) h₀Pos₂
    dsimp only [ε] at h1 h2
    linarith
  have hneg_eq : h₀Neg₁ = h₀Neg₂ := by
    by_contra hne
    let ε : ℝ := ‖h₀Neg₁ - h₀Neg₂‖ / 2
    have hε : 0 < ε := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    obtain ⟨Y₁, _, hY₁⟩ := Q.tendsto_logDeriv_atBot_im hexp₁ ε hε
    obtain ⟨Y₂, _, hY₂⟩ := Q.tendsto_logDeriv_atBot_im hexp₂ ε hε
    let z : ℂ := (-(max Y₁ Y₂ : ℝ) : ℂ) * Complex.I
    have h1 := hY₁ z (by simp [z])
    have h2 := hY₂ z (by simp [z])
    have htri : ‖h₀Neg₁ - h₀Neg₂‖ ≤
        ‖deriv (Q : ℂ → ℂ) z / Q z - h₀Neg₁‖ + ‖deriv (Q : ℂ → ℂ) z / Q z - h₀Neg₂‖ := by
      simpa only [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub h₀Neg₁
        (deriv (Q : ℂ → ℂ) z / Q z) h₀Neg₂
    dsimp only [ε] at h1 h2
    linarith
  refine ⟨hpos_eq, hneg_eq, fun γ hγ ↦ ?_⟩
  rcases lt_trichotomy γ 0 with hγ_neg | rfl | hγ_pos
  · let b : (ℝ → ℂ) → ℝ → ℂ := fun h ω ↦
      if ω < 0 then h ω * Complex.exp (2 * Real.pi * (ω : ℂ)) else 0
    have hb_sum : ∀ {h h₀Pos h₀Neg}, HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg →
        Summable fun ω : ℝ ↦ ‖b h ω‖ := by
      intro h h₀Pos h₀Neg hexp
      have hsumI := summable_norm_iff.mpr (hexp.2 (-Complex.I) (by simp)).1
      refine (Subtype.val_injective (p := fun ω : ℝ ↦ ω ∈ Set.Iio (0 : ℝ))).summable_iff
        (f := fun ω ↦ ‖b h ω‖) (fun ω hω ↦ ?_) |>.mp ?_
      · by_cases hneg : ω < 0
        · exact False.elim (hω ⟨⟨ω, hneg⟩, rfl⟩)
        · simp [b, hneg]
      · refine hsumI.congr fun ω ↦ ?_
        have harg :
            2 * Real.pi * Complex.I * (ω : ℂ) * (-Complex.I) = 2 * Real.pi * (ω : ℂ) := by
          calc
            2 * Real.pi * Complex.I * (ω : ℂ) * (-Complex.I)
                = -(2 * Real.pi * (ω : ℂ) * (Complex.I * Complex.I)) := by ring
            _ = 2 * Real.pi * (ω : ℂ) := by rw [Complex.I_mul_I]; ring
        simp [b, Set.mem_Iio.mp ω.2, harg]
    have hb_eval : ∀ {h h₀Pos h₀Neg}, HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg → ∀ x : ℝ,
        (∑' ω : ℝ, b h ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) =
          deriv (Q : ℂ → ℂ) ((x : ℂ) - Complex.I) / Q ((x : ℂ) - Complex.I) - h₀Neg := by
      intro h h₀Pos h₀Neg hexp x
      have htsum :
          (∑' ω : ℝ, b h ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) =
            ∑' ω : Set.Iio (0 : ℝ),
              b h ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) :=
        ((Subtype.val_injective (p := fun ω : ℝ ↦ ω ∈ Set.Iio (0 : ℝ))).tsum_eq fun ω hω ↦ by
          refine ⟨⟨ω, ?_⟩, rfl⟩
          by_contra hnot
          rw [Set.mem_Iio] at hnot
          exact Function.mem_support.mp hω (by simp [b, hnot])).symm
      rw [htsum, (hexp.2 ((x : ℂ) - Complex.I) (by simp)).2, add_sub_cancel_right]
      refine tsum_congr fun ω ↦ ?_
      simp only [b, Set.mem_Iio.mp ω.2, ↓reduceIte, mul_assoc, ← Complex.exp_add]
      congr 2
      linear_combination (2 * Real.pi * (ω : ℂ)) * Complex.I_sq
    have hmean₁ := bohrMeanValue_tendsto_of_l1 (b h₁) (hb_sum hexp₁) γ
    have hmean₂ := bohrMeanValue_tendsto_of_l1 (b h₂) (hb_sum hexp₂) γ
    have heq_fn : ∀ x : ℝ,
        (∑' ω : ℝ, b h₁ ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) =
        (∑' ω : ℝ, b h₂ ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) := fun x ↦ by
      rw [hb_eval hexp₁ x, hb_eval hexp₂ x, hneg_eq]
    simp_rw [heq_fn] at hmean₁
    have hbe := tendsto_nhds_unique hmean₁ hmean₂
    simp only [b, hγ_neg, ↓reduceIte] at hbe
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) hbe
  · exact False.elim (hγ rfl)
  · let a : (ℝ → ℂ) → ℝ → ℂ := fun h ω ↦
      if 0 < ω then h ω * Complex.exp (-2 * Real.pi * (ω : ℂ)) else 0
    have ha_sum : ∀ {h h₀Pos h₀Neg}, HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg →
        Summable fun ω : ℝ ↦ ‖a h ω‖ := by
      intro h h₀Pos h₀Neg hexp
      have hsumI := summable_norm_iff.mpr (hexp.1 Complex.I (by simp)).1
      refine (Subtype.val_injective (p := fun ω : ℝ ↦ ω ∈ Set.Ioi (0 : ℝ))).summable_iff
        (f := fun ω ↦ ‖a h ω‖) (fun ω hω ↦ ?_) |>.mp ?_
      · by_cases hpos : 0 < ω
        · exact False.elim (hω ⟨⟨ω, hpos⟩, rfl⟩)
        · simp [a, hpos]
      · refine hsumI.congr fun ω ↦ ?_
        have harg :
            2 * Real.pi * Complex.I * (ω : ℂ) * Complex.I = -2 * Real.pi * (ω : ℂ) := by
          calc
            2 * Real.pi * Complex.I * (ω : ℂ) * Complex.I
                = 2 * Real.pi * (ω : ℂ) * (Complex.I * Complex.I) := by ring
            _ = -2 * Real.pi * (ω : ℂ) := by rw [Complex.I_mul_I]; ring
        simp [a, Set.mem_Ioi.mp ω.2, harg]
    have ha_eval : ∀ {h h₀Pos h₀Neg}, HasLogDerivHalfPlaneExpansion Q h h₀Pos h₀Neg → ∀ x : ℝ,
        (∑' ω : ℝ, a h ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) =
          deriv (Q : ℂ → ℂ) ((x : ℂ) + Complex.I) / Q ((x : ℂ) + Complex.I) - h₀Pos := by
      intro h h₀Pos h₀Neg hexp x
      have htsum :
          (∑' ω : ℝ, a h ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) =
            ∑' ω : Set.Ioi (0 : ℝ),
              a h ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) :=
        ((Subtype.val_injective (p := fun ω : ℝ ↦ ω ∈ Set.Ioi (0 : ℝ))).tsum_eq fun ω hω ↦ by
          refine ⟨⟨ω, ?_⟩, rfl⟩
          by_contra hnot
          rw [Set.mem_Ioi] at hnot
          exact Function.mem_support.mp hω (by simp [a, hnot])).symm
      rw [htsum, (hexp.1 ((x : ℂ) + Complex.I) (by simp)).2, add_sub_cancel_right]
      refine tsum_congr fun ω ↦ ?_
      simp only [a, Set.mem_Ioi.mp ω.2, ↓reduceIte, mul_assoc, ← Complex.exp_add]
      congr 2
      linear_combination -(2 * Real.pi * (ω : ℂ)) * Complex.I_sq
    have hmean₁ := bohrMeanValue_tendsto_of_l1 (a h₁) (ha_sum hexp₁) γ
    have hmean₂ := bohrMeanValue_tendsto_of_l1 (a h₂) (ha_sum hexp₂) γ
    have heq_fn : ∀ x : ℝ,
        (∑' ω : ℝ, a h₁ ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) =
        (∑' ω : ℝ, a h₂ ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) := fun x ↦ by
      rw [ha_eval hexp₁ x, ha_eval hexp₂ x, hpos_eq]
    simp_rw [heq_fn] at hmean₁
    have hae := tendsto_nhds_unique hmean₁ hmean₂
    simp only [a, hγ_pos, ↓reduceIte] at hae
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) hae

end Papers.arxiv_2411_07190
