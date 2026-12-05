module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Zwonek, "Burns-Krantz rigidity
   in non-smooth domains", arXiv:2409.10700, https://arxiv.org/abs/2409.10700, DOI:
   https://doi.org/10.4153/S0008439525000311. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2409_10700.DiscRigidity
public import Papers.arxiv_2409_10700.PolydiscLeftInverse

import PaperLib.Analysis.Complex.AngularDerivative
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity

/-!
# Burns–Krantz Rigidity on the Polydisc

This module completes the formalization of Section 2 of Włodzimierz Zwonek's *Burns-Krantz rigidity
in non-smooth domains* (`arXiv:2409.10700`) on `Metric.ball (0 : Fin n → ℂ) 1` (`n ≥ 1`).

## Main declarations

- `polydisc_burns_krantz_smooth`: Burns–Krantz rigidity at smooth boundary points of the open unit
  polydisc (`‖p 0‖ = 1` and `‖p j‖ < 1` for `j ≠ 0`).
- `eqOn_id_of_mapsTo_ball_of_two_fixedPts`: two-fixed-point Schwarz–Pick rigidity on the unit disc.
- `polydisc_diagonal_extension_claim`: diagonal-slice coordinate extension for holomorphic maps
  from the unit polydisc into the unit disc (`n ≥ 1`).
- `theorem_burns_krantz_polydisc`: Burns–Krantz rigidity at every boundary point of the open unit
  polydisc `Metric.ball (0 : Fin n → ℂ) 1` for all `n : ℕ`.
- `bidisc_burns_krantz_witnesses`, `bidisc_leftInverse_witness`,
  `not_isBurnsKrantzAt_neg_bidisc`, `not_isLeftInverse_snd_bidisc`: positive and negative
  witnesses on the bidisc.

## Source correspondence

- `main.tex` (`arXiv:2409.10700`): Section 2 smooth-boundary case
  (Fornæss–Rong 2021), Section 2 Claim (lines 368–374), and Theorem 2.2
  (`\label{theorem:burns-krantz-polydisc}`, lines 323–380).
-/

namespace Papers.arxiv_2409_10700

@[expose] public section

open Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### Smooth boundary polydisc case -/

section SmoothBoundary

private def unitDiagCLE {n : ℕ} (u : Fin n → ℂ) (hu : ∀ j, ‖u j‖ = 1) :
    (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) where
  toFun z j := u j * z j
  invFun z j := starRingEnd ℂ (u j) * z j
  left_inv z := by ext j; dsimp; rw [← mul_assoc, Complex.conj_mul', hu j]; simp
  right_inv z := by ext j; dsimp; rw [← mul_assoc, Complex.mul_conj', hu j]; simp
  map_add' _ _ := by ext j; simp [mul_add]
  map_smul' _ _ := by ext j; simp; ring
  continuous_toFun := continuous_pi fun j ↦ continuous_const.mul (continuous_apply j)
  continuous_invFun := continuous_pi fun j ↦ continuous_const.mul (continuous_apply j)

private lemma unitDiagCLE_apply {n : ℕ} (u : Fin n → ℂ) (hu : ∀ j, ‖u j‖ = 1)
    (z : Fin n → ℂ) (j : Fin n) : unitDiagCLE u hu z j = u j * z j := rfl

private lemma unitDiagCLE_symm_apply {n : ℕ} (u : Fin n → ℂ) (hu : ∀ j, ‖u j‖ = 1)
    (z : Fin n → ℂ) (j : Fin n) : (unitDiagCLE u hu).symm z j = starRingEnd ℂ (u j) * z j := rfl

private lemma unitDiagCLE_image_ball {n : ℕ} (u : Fin n → ℂ) (hu : ∀ j, ‖u j‖ = 1) :
    unitDiagCLE u hu '' Metric.ball (0 : Fin n → ℂ) 1 = Metric.ball (0 : Fin n → ℂ) 1 := by
  ext z; simp only [Set.mem_image, mem_polydisc_iff]
  refine ⟨fun ⟨w, hw, heq⟩ j ↦ ?_, fun hz ↦ ⟨(unitDiagCLE u hu).symm z, fun j ↦ ?_,
      (unitDiagCLE u hu).apply_symm_apply z⟩⟩
  · rw [← heq, unitDiagCLE_apply, norm_mul, hu j, one_mul]; exact hw j
  · rw [unitDiagCLE_symm_apply, norm_mul, RCLike.norm_conj, hu j, one_mul]; exact hz j

private lemma polydiscMoebius_isLipschitzAtBoundaryPt {n : ℕ} {a x : Fin n → ℂ}
    (hden : ∀ j : Fin n, 1 - starRingEnd ℂ (a j) * x j ≠ 0) :
    IsLipschitzAtBoundaryPt (Metric.ball (0 : Fin n → ℂ) 1) x
      (Complex.polydiscMoebius a) (Complex.polydiscMoebius a x) := by
  let U : Set (Fin n → ℂ) := ⋂ j : Fin n, {w : Fin n → ℂ | 1 - starRingEnd ℂ (a j) * w j ≠ 0}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦
    isOpen_ne.preimage (continuous_const.sub (continuous_const.mul (continuous_apply j)))
  have hdiff : DifferentiableOn ℂ (Complex.polydiscMoebius a) U := by
    rw [differentiableOn_pi]
    intro j
    have hψ : DifferentiableOn ℂ (fun z : ℂ ↦ (z - a j) / (1 - starRingEnd ℂ (a j) * z))
        {z : ℂ | 1 - starRingEnd ℂ (a j) * z ≠ 0} :=
      (differentiableOn_id.sub (differentiableOn_const (a j))).fun_div
        ((differentiableOn_const (1 : ℂ)).sub
          ((differentiableOn_const (starRingEnd ℂ (a j))).mul differentiableOn_id))
        fun _ hz ↦ hz
    exact (hψ.comp (differentiable_apply (F' := fun _ : Fin n ↦ ℂ) j).differentiableOn
      fun w hw ↦ Set.mem_iInter.mp hw j).congr fun w _ ↦ Complex.polydiscMoebius_apply a w j
  exact IsLipschitzAtBoundaryPt.of_analyticAt (Metric.ball (0 : Fin n → ℂ) 1)
    (hdiff.analyticAt_of_finiteDimensional (hU_open.mem_nhds (Set.mem_iInter.mpr hden)))

private lemma cauchy_deriv_sub_id_le {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {R M : ℝ}
    (hR : 0 < R) (hU_cl : Metric.closedBall (0 : ℂ) R ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hbd : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖f ζ - ζ‖ ≤ M) :
    ‖deriv f 0 - 1‖ ≤ M / R := by
  have hformula := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    hU (c := 0) (w₀ := 0) hU_cl (hf.sub differentiableOn_id) (Metric.mem_ball_self hR)
  have hderiv : deriv (f - id) 0 = deriv f 0 - 1 :=
    ((hf.differentiableAt (hU.mem_nhds (hU_cl (Metric.mem_closedBall_self hR.le)))).hasDerivAt.sub
      (hasDerivAt_id 0)).deriv
  rw [hderiv] at hformula
  simp only [sub_zero, smul_eq_mul, Pi.sub_apply, id_eq] at hformula
  have hint_bd : ‖∮ ζ in C(0, R), (ζ ^ 2)⁻¹ * (f ζ - ζ)‖ ≤ 2 * Real.pi * R * (M / R ^ 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR.le fun ζ hζ ↦ ?_
    have hζ_norm : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    rw [norm_mul, norm_inv, norm_pow, hζ_norm, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hbd ζ hζ) (sq_nonneg R)
  have h2pi_norm : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [← hformula, norm_mul, h2pi_norm]
  exact (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq
    (by field_simp [Real.pi_pos.ne', hR.ne'])

/-- **Smooth boundary polydisc case**: if `m ≥ 1` and `p ∈ frontier (ball (0 : Fin m → ℂ) 1)` is a
smooth boundary point with `‖p 0‖ = 1` and `‖p j‖ < 1` for `j ≠ 0`, then
`HasBurnsKrantzRigidityAt (Metric.ball (0 : Fin m → ℂ) 1) p`. -/
theorem polydisc_burns_krantz_smooth {m : ℕ} (hm : 1 ≤ m)
    {p : Fin m → ℂ} (hp : p ∈ frontier (Metric.ball (0 : Fin m → ℂ) 1))
    (hp0 : ‖p ⟨0, hm⟩‖ = 1) (hp_lt : ∀ j : Fin m, j ≠ ⟨0, hm⟩ → ‖p j‖ < 1) :
    HasBurnsKrantzRigidityAt (Metric.ball (0 : Fin m → ℂ) 1) p := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hp_le : ∀ j : Fin m, ‖p j‖ ≤ 1 := norm_le_one_of_mem_frontier_polydisc hp
  let u : Fin m → ℂ := fun j ↦ if j = i₀ then starRingEnd ℂ (p i₀) else 1
  have hu : ∀ j, ‖u j‖ = 1 := fun j ↦ by
    by_cases hj : j = i₀
    · simpa [u, hj] using hp0
    · simp [u, hj]
  let R_rot := unitDiagCLE u hu
  rw [← hasBurnsKrantzRigidityAt_continuousLinearEquiv_iff R_rot
    (Metric.ball (0 : Fin m → ℂ) 1) p, unitDiagCLE_image_ball]
  let p' : Fin m → ℂ := R_rot p
  change HasBurnsKrantzRigidityAt (Metric.ball (0 : Fin m → ℂ) 1) p'
  have hp'_i₀ : p' i₀ = 1 := by
    dsimp only [p', R_rot]; rw [unitDiagCLE_apply]; simp only [u, ↓reduceIte]
    rw [Complex.conj_mul', hp0]; norm_num
  have hp'_lt : ∀ j : Fin m, j ≠ i₀ → ‖p' j‖ < 1 := fun j hj ↦ by
    dsimp only [p', R_rot]; rw [unitDiagCLE_apply]; simpa [u, hj] using hp_lt j hj
  have hp'_le : ∀ j : Fin m, ‖p' j‖ ≤ 1 := fun j ↦ by
    dsimp only [p', R_rot]; rw [unitDiagCLE_apply, norm_mul, hu j, one_mul]; exact hp_le j
  let e₀ : Fin m → ℂ := Pi.single i₀ 1
  have he₀_front : e₀ ∈ frontier (Metric.ball (0 : Fin m → ℂ) 1) :=
    (mem_frontier_polydisc_iff hm).mpr ⟨fun j ↦ by by_cases hj : j = i₀ <;> simp [e₀, hj],
      i₀, by simp [e₀]⟩
  let a : Fin m → ℂ := fun j ↦ if j = i₀ then 0 else p' j
  have ha_mem : a ∈ Metric.ball (0 : Fin m → ℂ) 1 := mem_polydisc_iff.mpr fun j ↦ by
    by_cases hj : j = i₀ <;> simp [a, hj, hp'_lt]
  have hna_mem : -a ∈ Metric.ball (0 : Fin m → ℂ) 1 := by simpa [norm_neg] using ha_mem
  have hMap' : Complex.polydiscMoebius a p' = e₀ := by
    ext j; by_cases hj : j = i₀ <;> simp [a, e₀, hj, hp'_i₀]
  have hMae₀ : Complex.polydiscMoebius (-a) e₀ = p' := by
    ext j; by_cases hj : j = i₀ <;> simp [a, e₀, hj, hp'_i₀]
  have hp'_front : p' ∈ frontier (Metric.ball (0 : Fin m → ℂ) 1) :=
    (mem_frontier_polydisc_iff hm).mpr ⟨hp'_le, i₀, by rw [hp'_i₀, norm_one]⟩
  refine hasBurnsKrantzRigidityAt_of_biholomorphism hp'_front he₀_front
    (Complex.differentiableOn_polydiscMoebius_ball ha_mem)
    (Complex.mapsTo_polydiscMoebius_ball ha_mem)
    (Complex.differentiableOn_polydiscMoebius_ball hna_mem)
    (Complex.mapsTo_polydiscMoebius_ball hna_mem)
    (fun _ hw ↦ Complex.polydiscMoebius_neg_apply ha_mem hw)
    (fun _ hw ↦ Complex.polydiscMoebius_apply_neg_apply ha_mem hw)
    (hMap' ▸ polydiscMoebius_isLipschitzAtBoundaryPt fun j ↦ by
      by_cases hj : j = i₀
      · simp [a, hj]
      · simpa [a, hj] using TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (hp'_le j) (hp'_lt j hj))
    (hMae₀ ▸ polydiscMoebius_isLipschitzAtBoundaryPt fun j ↦ by
      by_cases hj : j = i₀ <;> simp [a, e₀, hj]) ?_
  refine ⟨he₀_front, fun G hG w hw ↦ ?_⟩
  ext j
  by_cases hj : j = i₀
  · subst hj; exact polydisc_burns_krantz_boundary_coords hG (by simp [e₀]) w hw
  · let e_j : Fin m → ℂ := Pi.single j 1
    have hkj : i₀ ≠ j := fun h ↦ hj h.symm
    have hslice_mem : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        z₁ • e₀ + ζ • e_j ∈ Metric.ball (0 : Fin m → ℂ) 1 := fun z₁ hz₁ ζ hζ ↦
      mem_polydisc_iff.mpr fun k ↦ by
        by_cases hki : k = i₀
        · subst hki; simpa [e₀, e_j, hkj, Metric.mem_ball, dist_zero_right] using hz₁
        · by_cases hkj' : k = j
          · subst hkj'; simpa [e₀, e_j, hki, Metric.mem_ball, dist_zero_right] using hζ
          · simp [e₀, e_j, hki, hkj']
    let g : ℂ → ℂ → ℂ := fun z₁ ζ ↦ G (z₁ • e₀ + ζ • e_j) j
    have hg_diff : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1,
        DifferentiableOn ℂ (g z₁) (Metric.ball (0 : ℂ) 1) := fun z₁ hz₁ ↦
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) j).differentiable
        |>.comp_differentiableOn (hG.2.1.comp ((differentiable_const _).add
          (differentiable_id.smul_const e_j)).differentiableOn fun ζ hζ ↦
            hslice_mem z₁ hz₁ ζ hζ)
    have hg_maps : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1,
        Set.MapsTo (g z₁) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z₁ hz₁ ζ hζ ↦ by
      simpa [g, Metric.mem_ball, dist_zero_right] using
        mem_polydisc_iff.mp (hG.2.2.1 (hslice_mem z₁ hz₁ ζ hζ)) j
    let d : ℂ → ℂ := fun z₁ ↦ fderiv ℂ G (z₁ • e₀) e_j j
    have hd_eq_deriv : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, d z₁ = deriv (g z₁) 0 := fun z₁ hz₁ ↦ by
      have hz₁_mem : z₁ • e₀ ∈ Metric.ball (0 : Fin m → ℂ) 1 := by
        simpa using hslice_mem z₁ hz₁ 0 (Metric.mem_ball_self one_pos)
      have hG_at : HasFDerivAt G (fderiv ℂ G (z₁ • e₀)) (z₁ • e₀ + (0 : ℂ) • e_j) := by
        rw [zero_smul, add_zero]
        exact (hG.2.1.differentiableAt (isOpen_ball.mem_nhds hz₁_mem)).hasFDerivAt
      have harg_at : HasDerivAt (fun ζ : ℂ ↦ z₁ • e₀ + ζ • e_j) e_j 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e_j).const_add (z₁ • e₀)
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) j).hasFDerivAt
        |>.comp_hasDerivAt 0 (hG_at.comp_hasDerivAt 0 harg_at)).deriv.symm
    have hd_diff : DifferentiableOn ℂ d (Metric.ball (0 : ℂ) 1) := by
      have hG_an := hG.2.1.analyticOnNhd_of_finiteDimensional isOpen_ball
      intro z₁ hz₁
      have hz₁_mem : z₁ • e₀ ∈ Metric.ball (0 : Fin m → ℂ) 1 := by
        simpa using hslice_mem z₁ hz₁ 0 (Metric.mem_ball_self one_pos)
      let L_eval : ((Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) j).comp
          (ContinuousLinearMap.apply ℂ (Fin m → ℂ) e_j)
      have hsmul_an : AnalyticAt ℂ (fun x : ℂ ↦ x • e₀) z₁ :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight e₀).analyticAt z₁
      exact ((L_eval.analyticAt _).comp (AnalyticAt.comp (f := fun x : ℂ ↦ x • e₀)
        (hG_an (z₁ • e₀) hz₁_mem).fderiv hsmul_an)).differentiableAt.differentiableWithinAt
    have hd_sq : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ‖d z₁‖ ≤ 1 - ‖g z₁ 0‖ ^ 2 := fun z₁ hz₁ ↦ by
      have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le (hg_diff z₁ hz₁) (hg_maps z₁ hz₁)
        (Metric.mem_ball_self one_pos)
      have hg0_lt : ‖g z₁ 0‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hg_maps z₁ hz₁ (Metric.mem_ball_self one_pos)
      have hden_pos : 0 < 1 - ‖g z₁ 0‖ ^ 2 := by nlinarith [norm_nonneg (g z₁ 0)]
      simp only [← hd_eq_deriv z₁ hz₁, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero, div_one] at hsp
      rwa [div_le_one hden_pos] at hsp
    have hd_le : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ‖d z₁‖ ≤ 1 := fun z₁ hz₁ ↦ by
      linarith [hd_sq z₁ hz₁, sq_nonneg ‖g z₁ 0‖]
    have hd_o2 : (fun z₁ ↦ d z₁ - 1) =o[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun z₁ ↦ ‖z₁ - 1‖ ^ 2) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      obtain ⟨δ, hδ_pos, hδ_spec⟩ := (eventually_nhdsWithin_iff.trans Metric.eventually_nhds_iff
        |>.mp) (Asymptotics.isLittleO_iff.mp hG.2.2.2 (half_pos hc))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨min δ 1, lt_min hδ_pos one_pos, fun z₁ hz₁_dist hz₁_ball ↦ ?_⟩
      rw [dist_eq_norm] at hz₁_dist
      have hz₁_ne1 : z₁ ≠ 1 := fun h1 ↦ by
        have hlt : ‖z₁‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz₁_ball
        rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt
      let R : ℝ := ‖z₁ - 1‖ / 2
      have hR_pos : 0 < R := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz₁_ne1))
      have hR_lt1 : R < 1 := by dsimp only [R]; linarith [hz₁_dist.trans_le (min_le_right δ 1)]
      have hbd : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, ‖g z₁ ζ - ζ‖ ≤ (c / 2) * ‖z₁ - 1‖ ^ 3 :=
        fun ζ hζ ↦ by
          have hζ_norm : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
          let w_pt : Fin m → ℂ := z₁ • e₀ + ζ • e_j
          have hw_ball := hslice_mem z₁ hz₁_ball ζ (by
            rw [Metric.mem_ball, dist_zero_right, hζ_norm]; exact hR_lt1)
          have hw_dist : ‖w_pt - e₀‖ = ‖z₁ - 1‖ := le_antisymm
            ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦ by
              by_cases hki : k = i₀; · subst hki; simp [w_pt, e₀, e_j, hkj]
              · by_cases hkj' : k = j
                · subst hkj'; simp [w_pt, e₀, e_j, hki, hζ_norm, R]
                · simp [w_pt, e₀, e_j, hki, hkj'])
            (by simpa [w_pt, e₀, e_j, hkj] using norm_le_pi_norm (w_pt - e₀) i₀)
          have hG_bd := hδ_spec
            (by rw [dist_eq_norm, hw_dist]; exact hz₁_dist.trans_le (min_le_left δ 1)) hw_ball
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)] at hG_bd
          have hcoord : ‖g z₁ ζ - ζ‖ ≤ ‖G w_pt - w_pt‖ := by
            have hw_j : w_pt j = ζ := by simp [w_pt, e₀, e_j, hj]
            simpa [g, w_pt, hw_j] using norm_le_pi_norm (G w_pt - w_pt) j
          exact hcoord.trans (hG_bd.trans_eq (by rw [hw_dist]))
      have hcauchy := cauchy_deriv_sub_id_le isOpen_ball hR_pos
        (Metric.closedBall_subset_ball hR_lt1) (hg_diff z₁ hz₁_ball) hbd
      rw [← hd_eq_deriv z₁ hz₁_ball] at hcauchy
      have hrw : (c / 2 * ‖z₁ - 1‖ ^ 3) / R = c * ‖z₁ - 1‖ ^ 2 := by
        dsimp only [R]; have hnz : ‖z₁ - 1‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr hz₁_ne1)).ne'
        field_simp [hnz]
      simpa [hrw, Real.norm_of_nonneg (sq_nonneg ‖z₁ - 1‖)] using hcauchy
    have hd_one : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, d z₁ = 1 := by
      by_cases hmax : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖d z₀‖ = 1
      · obtain ⟨z₀, hz₀, hz₀_norm⟩ := hmax
        have hd_const := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
          (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hd_diff hz₀
          (fun z hz ↦ by simp [hd_le z hz, hz₀_norm])
        have hrad : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝[Metric.ball (0 : ℂ) 1] 1) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨by simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds,
              by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
                 simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real,
                   Real.norm_of_nonneg hr0.le] using hr1⟩
        have hzero : Tendsto (fun z₁ ↦ d z₁ - 1) (𝓝[Metric.ball (0 : ℂ) 1] 1) (𝓝 0) :=
          hd_o2.trans_tendsto <| by
            simpa using (((continuous_sub_right (1 : ℂ)).norm.tendsto 1).mono_left
              nhdsWithin_le_nhds).pow 2
        have hd_lim1 : Tendsto (fun r : ℝ ↦ d (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
          simpa using (hzero.comp hrad).add (tendsto_const_nhds (x := (1 : ℂ)))
        have hconst_lim : Tendsto (fun r : ℝ ↦ d (r : ℂ)) (𝓝[<] 1) (𝓝 (d z₀)) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
            exact (hd_const (by simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real,
              Real.norm_of_nonneg hr0.le] using hr1)).symm)
        exact fun z₁ hz₁ ↦ (hd_const hz₁).trans (tendsto_nhds_unique hconst_lim hd_lim1)
      · push Not at hmax
        have hd_maps : Set.MapsTo d (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
          fun z₁ hz₁ ↦ Metric.mem_ball.mpr
            (by rw [dist_zero_right]; exact (hd_le z₁ hz₁).lt_of_ne (hmax z₁ hz₁))
        have hd_o1 : (fun z₁ ↦ d z₁ - 1) =o[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun z₁ ↦ ‖z₁ - 1‖) := by
          refine hd_o2.trans_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) one_pos)] with z₁ hz₁
          have hle : ‖z₁ - 1‖ ≤ 1 := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hz₁).le
          simpa [sq, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (norm_nonneg _)] using
            mul_le_of_le_one_right (norm_nonneg (z₁ - 1)) hle
        have hang_d : Complex.HasAngularDerivAt d 1 1 0 := by
          rw [Complex.hasAngularDerivAt_iff, Complex.hasNontangentialLimit_iff]
          refine ⟨norm_one, norm_one, fun M _ ↦ ?_⟩
          have hneg : (fun z₁ : ℂ ↦ 1 - d z₁) =o[𝓝[Metric.ball (0 : ℂ) 1] 1] (fun z₁ ↦ 1 - z₁) :=
            (hd_o1.neg_left.trans_isBigO
              ((Asymptotics.isBigO_refl (fun z₁ : ℂ ↦ z₁ - 1) _).norm_left.neg_right)).congr
              (fun _ ↦ by ring) (fun _ ↦ by ring)
          exact hneg.tendsto_div_nhds_zero.mono_left
            (nhdsWithin_mono 1 (Complex.stolzRegion_subset_ball 1 M))
        exact absurd (hang_d.eq_real_of_fixedPt hd_diff hd_maps).1 (by simp)
    have hslice_id : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        g z₁ ζ = ζ := fun z₁ hz₁ ↦ by
      have hg0 : g z₁ 0 = 0 := by
        have hsq := hd_sq z₁ hz₁; rw [hd_one z₁ hz₁, norm_one] at hsq
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
      have hg_cl : Set.MapsTo (g z₁) (Metric.ball (0 : ℂ) 1) (Metric.closedBall (g z₁ 0) 1) :=
        hg0.symm ▸ fun _ hζ ↦ Metric.ball_subset_closedBall (hg_maps z₁ hz₁ hζ)
      have hderiv0 : deriv (g z₁) 0 = 1 := (hd_eq_deriv z₁ hz₁).symm.trans (hd_one z₁ hz₁)
      obtain ⟨c, _, hc⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
        (hg_diff z₁ hz₁) hg_cl ⟨0, Metric.mem_ball_self one_pos, by simp [dslope_same, hderiv0]⟩
      have hc1 : c = 1 := by
        have hd_c : HasDerivAt (g z₁) c 0 := mul_one c ▸
          ((hasDerivAt_id (0 : ℂ)).const_mul c).congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
              fun ζ hζ ↦ by have hζ' := hc hζ; simpa [hg0, mul_comm ζ c] using hζ')
        rw [← hderiv0, hd_c.deriv]
      intro ζ hζ; simpa [hg0, hc1] using hc hζ
    have hsingle : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, G (Pi.single j ζ) j = ζ := fun ζ hζ ↦ by
      have hpi : ζ • e_j = Pi.single j ζ := by ext k; by_cases hk : k = j <;> simp [e_j, hk]
      simpa [g, hpi] using hslice_id 0 (Metric.mem_ball_self one_pos) ζ hζ
    exact polydisc_eq_coord_of_eqOn_single
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) j).differentiable
        |>.comp_differentiableOn hG.2.1)
      (fun u hu ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using mem_polydisc_iff.mp (hG.2.2.1 hu) j)
      hsingle w hw

end SmoothBoundary

/-! ### Diagonal extension claim and Theorem 2.2 -/

section PolydiscTheorem

/-- **Two-fixed-point Schwarz rigidity**: a holomorphic self-map of `Metric.ball (0 : ℂ) 1`
fixing two distinct points `a ≠ b` in `Metric.ball (0 : ℂ) 1` equals the identity on
`Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_id_of_mapsTo_ball_of_two_fixedPts {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    {a b : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) (hb : b ∈ Metric.ball (0 : ℂ) 1)
    (hab : a ≠ b) (hga : g a = a) (hgb : g b = b) :
    Set.EqOn g id (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨C, _, hCeq⟩ := TauCeti.exists_norm_eq_one_forall_eq_of_pseudoHyperbolicExpr_map_eq
    hg_diff hg_maps ha hb hab (by rw [hga, hgb])
  have hb_norm : ‖b‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hb
  have hden_ne : 1 - starRingEnd ℂ b * a ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (by simpa [Metric.mem_ball, dist_zero_right] using ha : ‖a‖ < 1).le hb_norm
  have hC_at_a := hCeq a ha; rw [hga, hgb] at hC_at_a
  have hC1 : C = 1 :=
    (mul_right_cancel₀ (div_ne_zero (sub_ne_zero.mpr hab) hden_ne)
      (by simpa [one_mul] using hC_at_a)).symm
  intro ζ hζ
  have hζ_eq := hCeq ζ hζ; rw [hC1, one_mul, hgb] at hζ_eq
  exact (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hb_norm).injOn
    (hg_maps hζ) hζ hζ_eq

/-- **Diagonal-slice coordinate extension on the polydisc**: if `n ≥ 1` and
`H : (Fin n → ℂ) → ℂ` is a holomorphic map from `Metric.ball (0 : Fin n → ℂ) 1` into
`Metric.ball (0 : ℂ) 1` satisfying `H (fun j ↦ if j.1 + 1 = n then zₙ else z₁) = zₙ` for all
`z₁, zₙ ∈ Metric.ball (0 : ℂ) 1`, then `H z = z ⟨n - 1, …⟩` for all
`z ∈ Metric.ball (0 : Fin n → ℂ) 1`. -/
theorem polydisc_diagonal_extension_claim {n : ℕ} (hn : 1 ≤ n)
    {H : (Fin n → ℂ) → ℂ}
    (hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : Fin n → ℂ) 1))
    (hH_maps : Set.MapsTo H (Metric.ball (0 : Fin n → ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hdiag : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ∀ zₙ ∈ Metric.ball (0 : ℂ) 1,
      H (fun j : Fin n ↦ if j.1 + 1 = n then zₙ else z₁) = zₙ) :
    ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, H z = z ⟨n - 1, by omega⟩ := by
  intro z hz
  let iₙ : Fin n := ⟨n - 1, by omega⟩
  let zₙ : ℂ := z iₙ
  have hzₙ : zₙ ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using mem_polydisc_iff.mp hz iₙ
  have hzₙ_lt : ‖zₙ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hzₙ
  have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  let B : ℝ → ℂ → ℂ := fun r lam ↦ (lam ^ 2 - (r : ℂ) ^ 2) / (1 - (r : ℂ) ^ 2 * lam ^ 2)
  have h1zₙ2 : 1 - zₙ ^ 2 ≠ 0 := fun h0 ↦ by
    have h1 : ‖zₙ‖ ^ 2 = 1 := by rw [← norm_pow, ← sub_eq_zero.mp h0, norm_one]
    nlinarith [norm_nonneg zₙ]
  have hB_lim : Tendsto (fun r : ℝ ↦ ‖B r zₙ‖) (𝓝[<] 1) (𝓝 1) := by
    have hr : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
      simpa using (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    have hquo : Tendsto (fun r : ℝ ↦ B r zₙ) (𝓝[<] 1) (𝓝 (-1)) := by
      have hdiv := ((tendsto_const_nhds (x := zₙ ^ 2)).sub (hr.pow 2)).div
        ((tendsto_const_nhds (x := (1 : ℂ))).sub
          ((hr.pow 2).mul (tendsto_const_nhds (x := zₙ ^ 2)))) (by simpa using h1zₙ2)
      rwa [show (zₙ ^ 2 - 1 ^ 2) / (1 - 1 ^ 2 * zₙ ^ 2) = -1 by field_simp [h1zₙ2]; ring] at hdiv
    simpa using hquo.norm
  obtain ⟨r, ⟨hr_lo, hr_lt1⟩, hBzₙ_gt⟩ := (Filter.Eventually.and
    (Ioo_mem_nhdsLT (max_lt one_pos hzₙ_lt)) (hB_lim.eventually (Ioi_mem_nhds hz_lt))).exists
  have hr_pos : 0 < r := (le_max_left 0 ‖zₙ‖).trans_lt hr_lo
  have hr2_lt1 : ‖(r : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; nlinarith
  have hsq_maps : Set.MapsTo (fun lam : ℂ ↦ lam ^ 2)
      (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun lam hlam ↦ by
    have hlt : ‖lam‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hlam
    rw [Metric.mem_ball, dist_zero_right, norm_pow]; nlinarith [norm_nonneg lam]
  have hB_diff : DifferentiableOn ℂ (B r) (Metric.ball (0 : ℂ) 1) :=
    ((TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hr2_lt1).comp
      (differentiableOn_id.pow 2) hsq_maps).congr fun lam _ ↦ by simp [B, Complex.conj_ofReal]
  have hB_maps : Set.MapsTo (B r) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun lam hlam ↦ by simpa [B, Complex.conj_ofReal] using
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hr2_lt1 (hsq_maps hlam)
  have hBzₙ_pos : 0 < ‖B r zₙ‖ := (norm_nonneg z).trans_lt hBzₙ_gt
  have hBzₙ_ne : B r zₙ ≠ 0 := norm_pos_iff.mp hBzₙ_pos
  let a : Fin n → ℂ → ℂ := fun j lam ↦ if j.1 + 1 = n then lam else (z j / B r zₙ) * B r lam
  let f : ℂ → (Fin n → ℂ) := fun lam j ↦ a j lam
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_pi.mpr fun j ↦ by
      by_cases hj : j.1 + 1 = n
      · simp only [f, a, hj, ↓reduceIte]; exact differentiableOn_id
      · simp only [f, a, hj, ↓reduceIte]; exact (differentiableOn_const _).mul hB_diff
  have hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : Fin n → ℂ) 1) :=
    fun lam hlam ↦ mem_polydisc_iff.mpr fun j ↦ by
      by_cases hj : j.1 + 1 = n
      · simpa [f, a, hj, Metric.mem_ball, dist_zero_right] using hlam
      · simp only [f, a, hj, ↓reduceIte, norm_mul, norm_div]
        have hzj_le : ‖z j‖ / ‖B r zₙ‖ ≤ 1 :=
          (div_le_one hBzₙ_pos).mpr ((norm_le_pi_norm z j).trans hBzₙ_gt.le)
        have hBlam_lt : ‖B r lam‖ < 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using hB_maps hlam
        exact (mul_le_mul_of_nonneg_right hzj_le (norm_nonneg _)).trans_lt (by simpa using hBlam_lt)
  let g : ℂ → ℂ := H ∘ f
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      using hr_lt1
  have hnr_ball : (-(r : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by simpa [norm_neg] using hr_ball
  have hr_ne_nr : (r : ℂ) ≠ -(r : ℂ) := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have hgr : g (r : ℂ) = (r : ℂ) := by
    have hfr : f (r : ℂ) = fun j : Fin n ↦ if j.1 + 1 = n then (r : ℂ) else 0 := by
      ext j; by_cases hj : j.1 + 1 = n <;> simp [f, a, hj, B]
    simpa [g, hfr] using hdiag 0 (Metric.mem_ball_self one_pos) (r : ℂ) hr_ball
  have hgnr : g (-(r : ℂ)) = -(r : ℂ) := by
    have hfnr : f (-(r : ℂ)) = fun j : Fin n ↦ if j.1 + 1 = n then -(r : ℂ) else 0 := by
      ext j; by_cases hj : j.1 + 1 = n <;> simp [f, a, hj, B]
    simpa [g, hfnr] using hdiag 0 (Metric.mem_ball_self one_pos) (-(r : ℂ)) hnr_ball
  have hg_id := eqOn_id_of_mapsTo_ball_of_two_fixedPts (hH_diff.comp hf_diff hf_maps)
    (hH_maps.comp hf_maps) hr_ball hnr_ball hr_ne_nr hgr hgnr
  have hfzₙ : f zₙ = z := by
    ext j
    by_cases hj : j.1 + 1 = n
    · have hjiₙ : j = iₙ := Fin.ext (by dsimp [iₙ]; omega)
      simp only [f, a, hj, ↓reduceIte]; rw [hjiₙ]
    · simp [f, a, hj, div_mul_cancel₀ _ hBzₙ_ne]
  simpa [g, hfzₙ] using hg_id hzₙ

/-- **Theorem 2.2 (Burns–Krantz rigidity for the polydisc)**: for every `n : ℕ` and every boundary
point `p ∈ frontier (Metric.ball (0 : Fin n → ℂ) 1)` (including non-smooth boundary points),
`HasBurnsKrantzRigidityAt (Metric.ball (0 : Fin n → ℂ) 1) p`. -/
theorem theorem_burns_krantz_polydisc {n : ℕ}
    {p : Fin n → ℂ} (hp : p ∈ frontier (Metric.ball (0 : Fin n → ℂ) 1)) :
    HasBurnsKrantzRigidityAt (Metric.ball (0 : Fin n → ℂ) 1) p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : Metric.ball (0 : Fin 0 → ℂ) 1 = Set.univ := by
      ext x
      simp [Subsingleton.elim x 0]
    rw [huniv, frontier_univ] at hp
    exact False.elim hp
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ ‖p i‖ = 1
  obtain ⟨hle1, i_ex, hi_ex⟩ := (mem_frontier_polydisc_iff hn).mp hp
  have hS_ne : S.Nonempty := ⟨i_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ex⟩⟩
  let k : ℕ := S.card
  have hk_pos : 1 ≤ k := Finset.card_pos.mpr hS_ne
  have hk_le : k ≤ n := by simpa [k] using S.card_le_univ
  let Sc : Finset (Fin n) := Finset.univ \ S
  have hSc_card : Sc.card = n - k := by
    rw [show Sc = Sᶜ by ext x; simp [Sc]]
    have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; omega
  let e₁ : Fin k ≃ (S : Set (Fin n)) := (S.orderIsoOfFin rfl).toEquiv
  let e₂ : Fin (n - k) ≃ ((S : Set (Fin n))ᶜ : Set (Fin n)) :=
    ((Sc.orderIsoOfFin hSc_card).toEquiv).trans (Equiv.subtypeEquivRight fun x ↦ by simp [Sc])
  let ψ : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk_le))
  let σ : Fin n ≃ Fin n := ψ.symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl _))
  have hσ_lt : ∀ j : Fin n, (j : ℕ) < k → ‖p (σ j)‖ = 1 := fun j hj ↦ by
    have heq : ψ.symm j = Sum.inl ⟨j.1, hj⟩ := ψ.symm_apply_eq.mpr (by ext; simp [ψ])
    have hmem : σ j ∈ (S : Set (Fin n)) := by
      simp only [σ, Equiv.trans_apply, heq, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.Set.sumCompl_apply_inl]; exact (e₁ ⟨j.1, hj⟩).2
    exact (Finset.mem_filter.mp hmem).2
  have hσ_ge : ∀ j : Fin n, k ≤ (j : ℕ) → ‖p (σ j)‖ < 1 := fun j hj ↦ by
    have heq : ψ.symm j = Sum.inr ⟨j.1 - k, by omega⟩ :=
      ψ.symm_apply_eq.mpr (by ext; simp [ψ, Nat.add_sub_of_le hj])
    have hmem : σ j ∉ (S : Set (Fin n)) := by
      simp only [σ, Equiv.trans_apply, heq, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.Set.sumCompl_apply_inr]; exact (e₂ ⟨j.1 - k, by omega⟩).2
    exact (hle1 (σ j)).lt_of_ne fun h1 ↦ hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
  let L_perm : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
    (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin n ↦ ℂ) σ).symm
  have hL_perm_apply : ∀ z : Fin n → ℂ, ∀ j : Fin n, L_perm z j = z (σ j) := fun z j ↦
    Equiv.piCongrLeft_symm_apply _ σ z j
  have hL_perm_img : L_perm '' Metric.ball (0 : Fin n → ℂ) 1 = Metric.ball (0 : Fin n → ℂ) 1 := by
    ext z; simp only [Set.mem_image, mem_polydisc_iff]
    refine ⟨fun ⟨w, hw, heq⟩ j ↦ by rw [← heq, hL_perm_apply]; exact hw (σ j),
      fun hz ↦ ⟨L_perm.symm z, fun i ↦ ?_, L_perm.apply_symm_apply z⟩⟩
    have hzz : L_perm.symm z i = z (σ.symm i) := by
      simpa [hL_perm_apply] using congrFun (L_perm.apply_symm_apply z) (σ.symm i)
    rw [hzz]; exact hz (σ.symm i)
  rw [← hasBurnsKrantzRigidityAt_continuousLinearEquiv_iff L_perm
    (Metric.ball (0 : Fin n → ℂ) 1) p, hL_perm_img]
  let p' : Fin n → ℂ := L_perm p
  have hp'_lt1 : ∀ j : Fin n, (j : ℕ) < k → ‖p' j‖ = 1 := fun j hj ↦ by
    dsimp only [p']; rw [hL_perm_apply]; exact hσ_lt j hj
  have hp'_lt : ∀ j : Fin n, k ≤ (j : ℕ) → ‖p' j‖ < 1 := fun j hj ↦ by
    dsimp only [p']; rw [hL_perm_apply]; exact hσ_ge j hj
  let u : Fin n → ℂ := fun j ↦ if (j : ℕ) < k then starRingEnd ℂ (p' j) else 1
  have hu_norm : ∀ j : Fin n, ‖u j‖ = 1 := fun j ↦ by
    by_cases hj : (j : ℕ) < k <;> simp [u, hj, hp'_lt1]
  let D_rot := unitDiagCLE u hu_norm
  rw [← hasBurnsKrantzRigidityAt_continuousLinearEquiv_iff D_rot
    (Metric.ball (0 : Fin n → ℂ) 1) p', unitDiagCLE_image_ball]
  let p'' : Fin n → ℂ := D_rot p'
  have hp''_one : ∀ j : Fin n, (j : ℕ) < k → p'' j = 1 := fun j hj ↦ by
    dsimp only [p'', D_rot]; rw [unitDiagCLE_apply]
    simp only [u, hj, ↓reduceIte, Complex.conj_mul', hp'_lt1 j hj]; norm_num
  have hp''_lt : ∀ j : Fin n, k ≤ (j : ℕ) → ‖p'' j‖ < 1 := fun j hj ↦ by
    dsimp only [p'', D_rot]; rw [unitDiagCLE_apply]
    have hnot : ¬ (j : ℕ) < k := by omega
    simpa [u, hnot] using hp'_lt j hj
  have hp''_front : p'' ∈ frontier (Metric.ball (0 : Fin n → ℂ) 1) := by
    refine (mem_frontier_polydisc_iff hn).mpr ⟨fun j ↦ ?_, ⟨0, hn⟩, ?_⟩
    · by_cases hj : (j : ℕ) < k
      · rw [hp''_one j hj, norm_one]
      · exact (hp''_lt j (not_lt.mp hj)).le
    · rw [hp''_one ⟨0, hn⟩ hk_pos, norm_one]
  refine ⟨hp''_front, fun F hF z hz ↦ ?_⟩
  ext j₀
  by_cases hj₀ : (j₀ : ℕ) < k
  · dsimp only [p''] at hp''_one
    exact polydisc_burns_krantz_boundary_coords hF (by rw [hp''_one j₀ hj₀, norm_one]) z hz
  · push Not at hj₀
    have hk_lt : k < n := lt_of_le_of_lt hj₀ j₀.isLt
    let m : ℕ := n - k + 1
    have hm : 1 ≤ m := by omega
    let ι : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v j ↦ if h : (j : ℕ) < k then v ⟨0, hm⟩ else v ⟨(j : ℕ) - k + 1, by omega⟩
          map_add' := fun x y ↦ by
            ext j; by_cases hj : (j : ℕ) < k <;> simp only [hj, ↓reduceDIte, Pi.add_apply]
          map_smul' := fun c x ↦ by
            ext j; by_cases hj : (j : ℕ) < k <;>
              simp only [hj, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply] }
    let π : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w s ↦ if h : (s : ℕ) = 0 then w ⟨0, hn⟩ else w ⟨k + (s : ℕ) - 1, by omega⟩
          map_add' := fun x y ↦ by
            ext s; by_cases hs : (s : ℕ) = 0 <;> simp only [hs, ↓reduceDIte, Pi.add_apply]
          map_smul' := fun c x ↦ by
            ext s; by_cases hs : (s : ℕ) = 0 <;>
              simp only [hs, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply] }
    have hι_lt : ∀ (v : Fin m → ℂ) (j : Fin n), (j : ℕ) < k → ι v j = v ⟨0, hm⟩ :=
      fun v j hj ↦ by simp only [ι, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, hj, ↓reduceDIte]
    have hι_ge : ∀ (v : Fin m → ℂ) (j : Fin n), k ≤ (j : ℕ) →
        ι v j = v ⟨(j : ℕ) - k + 1, by omega⟩ := fun v j hj ↦ by
      have hnot : ¬ (j : ℕ) < k := by omega
      simp only [ι, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        hnot, ↓reduceDIte]
    have hπ_zero : ∀ w : Fin n → ℂ, π w ⟨0, hm⟩ = w ⟨0, hn⟩ := fun w ↦ by
      simp only [π, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        ↓reduceDIte]
    have hπ_pos : ∀ (w : Fin n → ℂ) (s : Fin m), (s : ℕ) ≠ 0 →
        π w s = w ⟨k + (s : ℕ) - 1, by omega⟩ := fun w s hs ↦ by
      simp only [π, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        hs, ↓reduceDIte]
    have hπι : ∀ v : Fin m → ℂ, π (ι v) = v := fun v ↦ by
      ext s
      by_cases hs : (s : ℕ) = 0
      · rw [show s = ⟨0, hm⟩ from Fin.ext hs, hπ_zero, hι_lt _ _ (by dsimp; exact hk_pos)]
      · rw [hπ_pos _ _ hs, hι_ge _ _ (by dsimp; omega)]
        exact congrArg v (Fin.ext (by dsimp; omega))
    have hι_maps : Set.MapsTo ι (Metric.ball (0 : Fin m → ℂ) 1) (Metric.ball (0 : Fin n → ℂ) 1) :=
      fun v hv ↦ mem_polydisc_iff.mpr fun j ↦ by
        rw [mem_polydisc_iff] at hv
        by_cases hj : (j : ℕ) < k
        · rw [hι_lt _ _ hj]; exact hv _
        · rw [hι_ge _ _ (by omega)]; exact hv _
    have hπ_maps : Set.MapsTo π (Metric.ball (0 : Fin n → ℂ) 1) (Metric.ball (0 : Fin m → ℂ) 1) :=
      fun w hw ↦ mem_polydisc_iff.mpr fun s ↦ by
        rw [mem_polydisc_iff] at hw
        by_cases hs : (s : ℕ) = 0
        · rw [show s = ⟨0, hm⟩ from Fin.ext hs, hπ_zero]; exact hw _
        · rw [hπ_pos _ _ hs]; exact hw _
    let q : Fin m → ℂ := π p''
    have hq_val0 : q ⟨0, hm⟩ = 1 := by dsimp only [q]; rw [hπ_zero, hp''_one ⟨0, hn⟩ hk_pos]
    have hιq : ι q = p'' := by
      ext j
      by_cases hj : (j : ℕ) < k
      · rw [hι_lt _ _ hj, hq_val0, hp''_one j hj]
      · rw [hι_ge _ _ (by omega)]; dsimp only [q]; rw [hπ_pos _ _ (by dsimp; omega)]
        exact congrArg p'' (Fin.ext (by dsimp; omega))
    have hq_front : q ∈ frontier (Metric.ball (0 : Fin m → ℂ) 1) := by
      refine (mem_frontier_polydisc_iff hm).mpr ⟨fun s ↦ ?_, ⟨0, hm⟩, by rw [hq_val0, norm_one]⟩
      by_cases hs : (s : ℕ) = 0
      · rw [show s = ⟨0, hm⟩ from Fin.ext hs, hq_val0, norm_one]
      · dsimp only [q]; rw [hπ_pos _ _ hs]; exact (hp''_lt _ (by dsimp; omega)).le
    have hq0 : ‖q ⟨0, hm⟩‖ = 1 := by rw [hq_val0, norm_one]
    have hq_lt : ∀ s : Fin m, s ≠ ⟨0, hm⟩ → ‖q s‖ < 1 := fun s hs ↦ by
      have hs0 : (s : ℕ) ≠ 0 := fun h ↦ hs (Fin.ext h)
      dsimp only [q]; rw [hπ_pos _ _ hs0]; exact hp''_lt _ (by dsimp; omega)
    let G : (Fin m → ℂ) → (Fin m → ℂ) := fun v ↦ π (F (ι v))
    have hG_cond : IsBurnsKrantzAt (Metric.ball (0 : Fin m → ℂ) 1) q G := by
      refine ⟨hq_front, π.differentiable.differentiableOn.comp
        (hF.2.1.comp ι.differentiable.differentiableOn hι_maps) (hF.2.2.1.comp hι_maps),
        fun v hv ↦ hπ_maps (hF.2.2.1 (hι_maps hv)), ?_⟩
      have hι_lip : IsLipschitzAtBoundaryPt (Metric.ball (0 : Fin m → ℂ) 1) q ι p'' :=
        hιq ▸ IsLipschitzAtBoundaryPt.of_continuousLinearMap (Metric.ball (0 : Fin m → ℂ) 1) q ι
      have hι_tend : Tendsto ι (𝓝[Metric.ball (0 : Fin m → ℂ) 1] q)
          (𝓝[Metric.ball (0 : Fin n → ℂ) 1] p'') := tendsto_nhdsWithin_iff.mpr
        ⟨hι_lip.tendsto, eventually_nhdsWithin_of_forall fun _ hv ↦ hι_maps hv⟩
      have hι_bigO : (fun v ↦ ‖ι v - p''‖ ^ 3) =O[𝓝[Metric.ball (0 : Fin m → ℂ) 1] q]
          (fun v ↦ ‖v - q‖ ^ 3) := by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using (hι_lip.isBigO_sub.norm_left).pow 3
      have hπ_bigO : (fun v ↦ π (F (ι v)) - π (ι v)) =O[𝓝[Metric.ball (0 : Fin m → ℂ) 1] q]
          (fun v ↦ F (ι v) - ι v) := Asymptotics.IsBigO.of_bound ‖π‖
        (Eventually.of_forall fun v ↦ by rw [← map_sub]; exact π.le_opNorm _)
      exact (hπ_bigO.trans_isLittleO ((hF.2.2.2.comp_tendsto hι_tend).trans_isBigO hι_bigO)).congr'
        (Eventually.of_forall fun v ↦ by simp [G, hπι v]) (Eventually.of_forall fun _ ↦ rfl)
    have hG_id := (polydisc_burns_krantz_smooth hm hq_front hq0 hq_lt).2 G hG_cond
    have hdiag_F : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ∀ zₙ ∈ Metric.ball (0 : ℂ) 1,
        F (fun i : Fin n ↦ if (i : ℕ) < k then z₁ else if i = j₀ then zₙ else z i) j₀ = zₙ := by
      intro z₁ hz₁ zₙ hzₙ
      let v : Fin m → ℂ := fun s ↦
        if hs : (s : ℕ) = 0 then z₁
        else if (⟨k + (s : ℕ) - 1, by omega⟩ : Fin n) = j₀ then zₙ
        else z ⟨k + (s : ℕ) - 1, by omega⟩
      have hv_mem : v ∈ Metric.ball (0 : Fin m → ℂ) 1 := mem_polydisc_iff.mpr fun s ↦ by
        by_cases hs : (s : ℕ) = 0
        · simp only [v, hs, ↓reduceDIte]; simpa [Metric.mem_ball, dist_zero_right] using hz₁
        · simp only [v, hs, ↓reduceDIte]
          by_cases hjs : (⟨k + (s : ℕ) - 1, by omega⟩ : Fin n) = j₀
          · simp only [hjs, ↓reduceIte]; simpa [Metric.mem_ball, dist_zero_right] using hzₙ
          · simp only [hjs, ↓reduceIte]; exact mem_polydisc_iff.mp hz _
      have hιv : ι v = fun i : Fin n ↦
          if (i : ℕ) < k then z₁ else if i = j₀ then zₙ else z i := by
        ext i
        by_cases hi : (i : ℕ) < k
        · rw [hι_lt _ _ hi]; simp only [v, ↓reduceDIte, hi, ↓reduceIte]
        · rw [hι_ge _ _ (by omega)]
          have hne0 : ((⟨(i : ℕ) - k + 1, by omega⟩ : Fin m) : ℕ) ≠ 0 := by dsimp; omega
          have hidx : (⟨k + ((⟨(i : ℕ) - k + 1, by omega⟩ : Fin m) : ℕ) - 1, by omega⟩ : Fin n) =
              i := Fin.ext (by dsimp; omega)
          simp only [v, hne0, ↓reduceDIte, hidx, hi, ↓reduceIte]
      let s₀ : Fin m := ⟨(j₀ : ℕ) - k + 1, by omega⟩
      have hs₀_ne0 : (s₀ : ℕ) ≠ 0 := by dsimp [s₀]; omega
      have hs₀_idx : (⟨k + (s₀ : ℕ) - 1, by omega⟩ : Fin n) = j₀ := Fin.ext (by dsimp [s₀]; omega)
      have heq_s₀ := congrFun (hG_id hv_mem) s₀
      dsimp only [G] at heq_s₀; rw [hπ_pos _ _ hs₀_ne0, hs₀_idx, hιv] at heq_s₀
      exact heq_s₀.trans (by simp only [id_eq, v, hs₀_ne0, ↓reduceDIte, hs₀_idx, ↓reduceIte])
    let τ : (Fin (k + 1) → ℂ) → (Fin n → ℂ) := fun u i ↦
      if hi : (i : ℕ) < k then u ⟨(i : ℕ), by omega⟩
      else if i = j₀ then u ⟨k, by omega⟩ else z i
    have hτ_lt : ∀ (u : Fin (k + 1) → ℂ) (i : Fin n) (hi : (i : ℕ) < k),
        τ u i = u ⟨(i : ℕ), by omega⟩ := fun u i hi ↦ by simp only [τ, hi, ↓reduceDIte]
    have hτ_j₀ : ∀ u : Fin (k + 1) → ℂ, τ u j₀ = u ⟨k, by omega⟩ := fun u ↦ by
      have hnot : ¬ (j₀ : ℕ) < k := by omega
      simp only [τ, hnot, ↓reduceDIte, ↓reduceIte]
    have hτ_other : ∀ (u : Fin (k + 1) → ℂ) (i : Fin n), k ≤ (i : ℕ) → i ≠ j₀ →
        τ u i = z i := fun u i hi hij ↦ by
      have hnot : ¬ (i : ℕ) < k := by omega
      simp only [τ, hnot, ↓reduceDIte, hij, ↓reduceIte]
    have hτ_diff : Differentiable ℂ τ := differentiable_pi.mpr fun i ↦ by
      by_cases hi : (i : ℕ) < k
      · simp only [τ, hi, ↓reduceDIte]
        exact differentiable_apply (F' := fun _ : Fin (k + 1) ↦ ℂ) _
      · by_cases hij : i = j₀
        · simp only [τ, hi, ↓reduceDIte]; simp only [hij, ↓reduceIte]
          exact differentiable_apply (F' := fun _ : Fin (k + 1) ↦ ℂ) _
        · simp only [τ, hi, ↓reduceDIte, hij, ↓reduceIte]; exact differentiable_const _
    have hτ_maps : Set.MapsTo τ (Metric.ball (0 : Fin (k + 1) → ℂ) 1)
        (Metric.ball (0 : Fin n → ℂ) 1) := fun u hu ↦ mem_polydisc_iff.mpr fun i ↦ by
      rw [mem_polydisc_iff] at hu
      by_cases hi : (i : ℕ) < k
      · rw [hτ_lt _ _ hi]; exact hu _
      · by_cases hij : i = j₀
        · subst hij; rw [hτ_j₀]; exact hu _
        · rw [hτ_other _ _ (by omega) hij]; exact mem_polydisc_iff.mp hz i
    let H : (Fin (k + 1) → ℂ) → ℂ := fun u ↦ F (τ u) j₀
    have hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : Fin (k + 1) → ℂ) 1) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j₀).differentiable
        |>.comp_differentiableOn (hF.2.1.comp hτ_diff.differentiableOn hτ_maps)
    have hH_maps : Set.MapsTo H (Metric.ball (0 : Fin (k + 1) → ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
      fun u hu ↦ by
        simpa [H, Metric.mem_ball, dist_zero_right] using
          mem_polydisc_iff.mp (hF.2.2.1 (hτ_maps hu)) j₀
    have hH_diag : ∀ z₁ ∈ Metric.ball (0 : ℂ) 1, ∀ zₙ ∈ Metric.ball (0 : ℂ) 1,
        H (fun s : Fin (k + 1) ↦ if s.1 + 1 = k + 1 then zₙ else z₁) = zₙ := by
      intro z₁ hz₁ zₙ hzₙ
      have hτ_eq : τ (fun s : Fin (k + 1) ↦ if s.1 + 1 = k + 1 then zₙ else z₁) =
          fun i : Fin n ↦ if (i : ℕ) < k then z₁ else if i = j₀ then zₙ else z i := by
        ext i
        by_cases hi : (i : ℕ) < k
        · simp only [τ, hi, ↓reduceDIte, ↓reduceIte, (by dsimp; omega : (i : ℕ) + 1 ≠ k + 1)]
        · by_cases hij : i = j₀
          · subst hij; simp only [τ, hi, ↓reduceDIte, ↓reduceIte]
          · simp only [τ, hi, ↓reduceDIte, hij, ↓reduceIte]
      dsimp only [H]; rw [hτ_eq]; exact hdiag_F z₁ hz₁ zₙ hzₙ
    have hH_eq := polydisc_diagonal_extension_claim (by omega : 1 ≤ k + 1)
      hH_diff hH_maps hH_diag
    let u_z : Fin (k + 1) → ℂ := fun s ↦ if hs : (s : ℕ) < k then z ⟨s, by omega⟩ else z j₀
    have hu_z_mem : u_z ∈ Metric.ball (0 : Fin (k + 1) → ℂ) 1 := mem_polydisc_iff.mpr fun s ↦ by
      by_cases hs : (s : ℕ) < k <;> simp only [u_z, hs, ↓reduceDIte] <;>
        exact mem_polydisc_iff.mp hz _
    have hτ_uz : τ u_z = z := by
      ext i
      by_cases hi : (i : ℕ) < k
      · rw [hτ_lt _ i hi]
        simp only [u_z, show ((⟨(i : ℕ), by omega⟩ : Fin (k + 1)) : ℕ) < k from hi, ↓reduceDIte]
      · by_cases hij : i = j₀
        · subst hij; rw [hτ_j₀]
          have hnot : ¬ ((⟨k, by omega⟩ : Fin (k + 1)) : ℕ) < k := by dsimp; omega
          simp only [u_z, hnot, ↓reduceDIte]
        · rw [hτ_other _ i (by omega) hij]
    have hres := hH_eq u_z hu_z_mem; dsimp only [H] at hres; rw [hτ_uz] at hres
    simpa [u_z, (by dsimp; omega : ¬ ((⟨k, by omega⟩ : Fin (k + 1)) : ℕ) < k)] using hres

end PolydiscTheorem

/-! ### Non-vacuity positive and negative witnesses on the bidisc -/

section Witnesses

/-- Positive witness: `Metric.ball (0 : Fin 2 → ℂ) 1` has Burns–Krantz rigidity at both the
non-smooth corner `(1, 1)` and the smooth boundary point `(1, 0)`, and `id` satisfies the
Burns–Krantz condition at `(1, 1)`. -/
theorem bidisc_burns_krantz_witnesses :
    IsBurnsKrantzAt (Metric.ball (0 : Fin 2 → ℂ) 1) (fun _ ↦ 1) id ∧
      HasBurnsKrantzRigidityAt (Metric.ball (0 : Fin 2 → ℂ) 1) (fun _ ↦ 1) ∧
      HasBurnsKrantzRigidityAt (Metric.ball (0 : Fin 2 → ℂ) 1) ![1, 0] := by
  have hp1 : (fun _ : Fin 2 ↦ (1 : ℂ)) ∈ frontier (Metric.ball (0 : Fin 2 → ℂ) 1) :=
    (mem_frontier_polydisc_iff (by norm_num)).mpr ⟨fun _ ↦ by norm_num, 0, by norm_num⟩
  have hp2 : (![1, 0] : Fin 2 → ℂ) ∈ frontier (Metric.ball (0 : Fin 2 → ℂ) 1) :=
    (mem_frontier_polydisc_iff (by norm_num)).mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
      0, by simp⟩
  exact ⟨isBurnsKrantzAt_id hp1,
    theorem_burns_krantz_polydisc hp1,
    theorem_burns_krantz_polydisc hp2⟩

/-- Positive witness: the first coordinate projection `z ↦ z 0` is a left inverse to the geodesic
`λ ↦ ![λ, λ ^ 2]` on `Metric.ball (0 : Fin 2 → ℂ) 1`. -/
theorem bidisc_leftInverse_witness :
    IsLeftInverse (Metric.ball (0 : Fin 2 → ℂ) 1) (fun lam ↦ ![lam, lam ^ 2]) (fun z ↦ z 0) :=
  ⟨(differentiable_apply (0 : Fin 2)).differentiableOn,
    fun z hz ↦ by simpa [Metric.mem_ball, dist_zero_right] using mem_polydisc_iff.mp hz 0,
    fun _ _ ↦ rfl⟩

/-- Negative witness: `z ↦ -z` does not satisfy the Burns–Krantz condition at `(1, 1)` on
`Metric.ball (0 : Fin 2 → ℂ) 1`. -/
theorem not_isBurnsKrantzAt_neg_bidisc :
    ¬ IsBurnsKrantzAt (Metric.ball (0 : Fin 2 → ℂ) 1) (fun _ ↦ 1)
      (fun z : Fin 2 → ℂ ↦ -z) := by
  intro h
  have hp1 : (fun _ : Fin 2 ↦ (1 : ℂ)) ∈ frontier (Metric.ball (0 : Fin 2 → ℂ) 1) :=
    (mem_frontier_polydisc_iff (by norm_num)).mpr ⟨fun _ ↦ by norm_num, 0, by norm_num⟩
  have hhalf : (fun _ : Fin 2 ↦ (1 / 2 : ℂ)) ∈ Metric.ball (0 : Fin 2 → ℂ) 1 :=
    mem_polydisc_iff.mpr fun _ ↦ by norm_num
  have heq := congrFun ((theorem_burns_krantz_polydisc hp1).2 _ h hhalf) 0
  norm_num at heq

/-- Negative witness: `z ↦ z ^ 2` is not biholomorphic from `Metric.ball (0 : ℂ) 1` onto itself,
and the second projection `z ↦ z 1` is not a left inverse to `λ ↦ ![λ, λ ^ 2]` on
`Metric.ball (0 : Fin 2 → ℂ) 1`. -/
theorem not_isLeftInverse_snd_bidisc :
    ¬ Complex.IsBiholomorphicOn (fun z : ℂ ↦ z ^ 2) (Metric.ball (0 : ℂ) 1)
      (Metric.ball (0 : ℂ) 1) ∧
    ¬ IsLeftInverse (Metric.ball (0 : Fin 2 → ℂ) 1) (fun lam ↦ ![lam, lam ^ 2])
      (fun z ↦ z 1) := by
  have hm : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; norm_num
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Complex.isBiholomorphicOn_iff] at h
    have hnm : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; norm_num
    exact absurd (h.2.1.injOn hm hnm (by norm_num)) (by norm_num)
  · exact absurd (h.2.2 (1 / 2 : ℂ) hm) (by norm_num)

end Witnesses

end

end Papers.arxiv_2409_10700
