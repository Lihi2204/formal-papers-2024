module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.MainEquationTheorem
public import Papers.arxiv_2402_05697.MainEquationBenchmarks
public import Papers.arxiv_2402_05697.MainEquationRemark31Limit
public import Papers.arxiv_2402_05697.MainEquationRemark31Spectral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Global Reconstruction (Algorithm 3.1), Remark 3.1 Bridge, and Non-Vacuity

This module completes the global inverse spectral solution for `JumpSturmLiouville`:
- `recover_d2_from_left_weylPhi`: exact asymptotic recovery of the right-endpoint jump
  coefficient `L.d₂` from `L.weylPhiDerivLeft (ρ^2) L.b / (L.d₁^2 * L.weylPhiLeft (ρ^2) L.b)`
  for arbitrary `L¹` potentials via Dominated Convergence on `[L.b, L.T]`;
- `algorithm_3_1_global_reconstruction`: Steps 1–6 of Algorithm 3.1 recovering `(b, a₁, a₂, d₁)`,
  uniquely solving the main equation in `BoundedSeqV` and binding Step 5 to the solution `f` on
  `[0, b]`, unscaled series and Step 5 on `[b, T]`, Step 6 Carathéodory ODE `(1.1)`–`(1.3)` across
  `[0, T]` (recovering `L.h`, `L.H`, `L.d₂`, and `q`), and global uniqueness;
- `remark_3_1_contour_and_weighted_recovery`: expanding-circle Remark 3.1 Eq. `(3.7)` residue
  series bridge (`remark31ResidueSum`, `remark31SpectralF`), ray-limit recovery
  (`remark31RayF`), and the spectral counterexample omitting `r(x)`;
- unconditional joint non-vacuity witnesses (`nonvacuity_jumpSL_package` and
  `nonvacuity_mainEquation_pair`) on `(shiftWeightJumpSL 1, zeroPotentialJumpSL)`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open scoped Papers.arxiv_2402_05697

namespace Papers.arxiv_2402_05697

open Complex Filter MeasureTheory Metric Set
open scoped Topology

public section
noncomputable section

private lemma sectorS_zero_mem_sectorSDelta {a₁ a₂ u : ℂ} {r₁ r₂ φ₁ φ₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hφ₂ : 0 ≤ φ₂) (hφ₁₂ : φ₂ < φ₁) (hφ₁ : φ₁ < Real.pi)
    (ha₁ : a₁ = (r₁ : ℂ) * Complex.exp (Complex.I * φ₁))
    (ha₂ : a₂ = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂))
    (hu : u ∈ sectorS a₁ a₂ 0) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → (t : ℂ) * u ∈ sectorSDelta φ₁ φ₂ δ 0 := by
  rw [sectorS_eq_polar hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ 0] at hu
  rcases hu with ⟨r, hr, θ, hθ, rfl⟩
  have hθ₁ : sectorTheta φ₁ φ₂ (0 : Fin 4).castSucc < θ := hθ.1
  have hθ₂ : θ < sectorTheta φ₁ φ₂ (0 : Fin 4).succ := hθ.2
  set δ := min (θ - sectorTheta φ₁ φ₂ (0 : Fin 4).castSucc)
    (sectorTheta φ₁ φ₂ (0 : Fin 4).succ - θ) / 2
  have hδ : 0 < δ := by
    have ha : 0 < θ - sectorTheta φ₁ φ₂ (0 : Fin 4).castSucc := sub_pos.mpr hθ₁
    have hb : 0 < sectorTheta φ₁ φ₂ (0 : Fin 4).succ - θ := sub_pos.mpr hθ₂
    exact div_pos (lt_min ha hb) two_pos
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [mem_sectorSDelta]
  refine ⟨t * r, mul_pos ht hr, θ, ⟨?_, ?_⟩, ?_⟩
  · have hle : δ ≤ (θ - sectorTheta φ₁ φ₂ (0 : Fin 4).castSucc) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
    linarith
  · have hle : δ ≤ (sectorTheta φ₁ φ₂ (0 : Fin 4).succ - θ) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
    linarith
  · push_cast; ring

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  simp only [pow_zero, one_mul] at h1
  exact (h1.comp (tendsto_id.const_mul_atTop hc)).congr fun t ↦ by simp [mul_comm]

private lemma tendsto_mul_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (-c * t)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hc)
  have h2 := h1.const_mul c⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun t ↦ ?_
  simp only [Function.comp_apply, id_eq, pow_one]
  have hc0 : c ≠ 0 := ne_of_gt hc
  calc c⁻¹ * (c * t * Real.exp (-(c * t))) = (c⁻¹ * c) * t * Real.exp (-c * t) := by ring
    _ = t * Real.exp (-c * t) := by rw [inv_mul_cancel₀ hc0, one_mul]

private lemma psiRight_lower_bound_on_ray (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) {u : ℂ} (hu₂ : 0 < (u * L.a₂).im) :
    ∀ᶠ t : ℝ in atTop,
      (1 / 4 : ℝ) * Real.exp (t * (u * L.a₂).im * L.l₂) ≤
        ‖L.psiRight (((t : ℂ) * u) ^ 2) L.b‖ ∧
      L.psiRight (((t : ℂ) * u) ^ 2) L.b ≠ 0 := by
  rcases psi_asymptotics_right L F with ⟨ρ₀, _, C, _, hpsi⟩
  have hu_ne : u ≠ 0 := by
    intro h0; simp [h0] at hu₂
  have hnorm_u : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have ht_norm : Tendsto (fun t : ℝ ↦ t * ‖u‖) atTop atTop :=
    tendsto_id.atTop_mul_const hnorm_u
  have h_inv_norm : Tendsto (fun t : ℝ ↦ C / (t * ‖u‖)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht_norm
  have hl₂ : 0 < L.l₂ := L.hl₂_pos
  have hexp_pos : Tendsto (fun t : ℝ ↦ Real.exp (t * (u * L.a₂).im * L.l₂)) atTop atTop := by
    have hmul : Tendsto (fun t : ℝ ↦ ((u * L.a₂).im * L.l₂) * t) atTop atTop :=
      tendsto_id.const_mul_atTop (mul_pos hu₂ hl₂)
    exact (Real.tendsto_exp_atTop.comp hmul).congr fun t ↦ by dsimp; ring_nf
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht_norm.eventually_ge_atTop ρ₀,
    h_inv_norm.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    hexp_pos.eventually_ge_atTop (5 : ℝ)] with t ht0 hρ0 hC4 hexp5
  have hρ_norm : ‖(t : ℂ) * u‖ = t * ‖u‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  rcases hpsi ((t : ℂ) * u) (by rwa [hρ_norm]) L.b (left_mem_Icc.mpr L.hb_lt.le) with
    ⟨ε₁, ε₂, _, _, hε₁, hε₂, _, _, hpsi_eq, _⟩
  rw [hρ_norm] at hε₁ hε₂
  have he1 : ‖ε₁‖ ≤ 1 / 4 := le_trans hε₁ hC4
  have he2 : ‖ε₂‖ ≤ 1 / 4 := le_trans hε₂ hC4
  have hre_pos : (Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ)).re =
      -(t * (u * L.a₂).im * L.l₂) := by
    have h1 : Complex.I * ((t : ℂ) * u) * L.a₂ * ((L.T - L.b : ℝ) : ℂ) =
        Complex.I * (((t * L.l₂ : ℝ) : ℂ) * (u * L.a₂)) := by
      simp only [JumpSturmLiouville.l₂_apply]; push_cast; ring
    rw [h1, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub,
      Complex.im_ofReal_mul]
    ring
  have hre_neg : (-Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ)).re =
      t * (u * L.a₂).im * L.l₂ := by
    have h1 : -Complex.I * ((t : ℂ) * u) * L.a₂ * ((L.T - L.b : ℝ) : ℂ) =
        -(Complex.I * (((t * L.l₂ : ℝ) : ℂ) * (u * L.a₂))) := by
      simp only [JumpSturmLiouville.l₂_apply]; push_cast; ring
    rw [h1, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub,
      Complex.im_ofReal_mul]
    ring
  have hn1 : ‖Complex.exp (Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ))‖ =
      Real.exp (-(t * (u * L.a₂).im * L.l₂)) := by
    rw [Complex.norm_exp, hre_pos]
  have hn2 : ‖Complex.exp (-Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ))‖ =
      Real.exp (t * (u * L.a₂).im * L.l₂) := by
    rw [Complex.norm_exp, hre_neg]
  have h1ε₁ : ‖1 + ε₁‖ ≤ 5 / 4 := by
    calc ‖1 + ε₁‖ ≤ ‖(1 : ℂ)‖ + ‖ε₁‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 4 := by rw [norm_one]; linarith
      _ = 5 / 4 := by norm_num
  have h1ε₂ : 3 / 4 ≤ ‖1 + ε₂‖ := by
    have htri := norm_sub_le_norm_add 1 ε₂
    rw [norm_one] at htri
    linarith
  have hexp_le_one : Real.exp (-(t * (u * L.a₂).im * L.l₂)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg ht0.le hu₂.le) hl₂.le))
  have hterm1 :
      ‖Complex.exp (Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ)) * (1 + ε₁)‖ ≤
        5 / 4 := by
    rw [norm_mul, hn1]
    exact le_trans (mul_le_mul hexp_le_one h1ε₁ (norm_nonneg _) zero_le_one) (by norm_num)
  have hterm2 :
      (3 / 4 : ℝ) * Real.exp (t * (u * L.a₂).im * L.l₂) ≤
        ‖Complex.exp (-Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ)) * (1 + ε₂)‖ := by
    rw [norm_mul, hn2, mul_comm (3 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left h1ε₂ (Real.exp_pos _).le
  have hlow : (1 / 4 : ℝ) * Real.exp (t * (u * L.a₂).im * L.l₂) ≤
      ‖L.psiRight (((t : ℂ) * u) ^ 2) L.b‖ := by
    rw [hpsi_eq, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have htri := norm_sub_le_norm_add
      (Complex.exp (-Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ)) * (1 + ε₂))
      (Complex.exp (Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ)) * (1 + ε₁))
    rw [add_comm (Complex.exp (-Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ)) * (1 + ε₂))
      (Complex.exp (Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ)) * (1 + ε₁))] at htri
    have h54 : (5 / 4 : ℝ) ≤ (1 / 4) * Real.exp (t * (u * L.a₂).im * L.l₂) := by
      linarith
    linarith
  refine ⟨hlow, ?_⟩
  intro h0
  rw [h0, norm_zero] at hlow
  have hpos : 0 < (1 / 4 : ℝ) * Real.exp (t * (u * L.a₂).im * L.l₂) := by positivity
  linarith

private lemma birkhoff_J_tendsto_zero (L : JumpSturmLiouville) {u : ℂ}
    (hu₂ : 0 < (u * L.a₂).im) :
    Tendsto (fun t : ℝ ↦
      ∫ s in L.b..L.T,
        Complex.exp (2 * Complex.I * ((t : ℂ) * u) * L.a₂ * ((s - L.b : ℝ) : ℂ)) *
          L.q s * birkhoffFactorU L.q L.a₂ L.b L.T ((t : ℂ) * u) s)
      atTop (𝓝 0) := by
  have hu_ne : u ≠ 0 := by intro h0; simp [h0] at hu₂
  have hnorm_u : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hdom : ∀ᶠ t : ℝ in atTop,
      ((t : ℂ) * u) ∈ birkhoffUpperDomain L.q L.a₂ L.b L.T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_id.atTop_mul_const hnorm_u).eventually_ge_atTop
        (birkhoffRhoMin L.q L.a₂ L.b L.T)] with t ht0 hmin
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, Complex.im_ofReal_mul]; exact (mul_pos ht0 hu₂).le
    · rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have hf_eq : (0 : ℂ) = ∫ _ in L.b..L.T, (0 : ℂ) := by simp
  rw [hf_eq]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun s ↦ (4 / 3 : ℝ) * ‖L.q s‖) ?_ ?_ ?_ ?_
  · filter_upwards [hdom] with t _
    have hcont1 : Continuous (fun s : ℝ ↦
        Complex.exp (2 * Complex.I * ((t : ℂ) * u) * L.a₂ * ((s - L.b : ℝ) : ℂ))) := by
      fun_prop
    have hcont2 : Continuous (birkhoffFactorU L.q L.a₂ L.b L.T ((t : ℂ) * u)) :=
      birkhoffFactorU_continuous L.q L.a₂ L.b L.T ((t : ℂ) * u)
    have hq_meas : AEStronglyMeasurable L.q (volume.restrict (uIoc L.b L.T)) := by
      rw [uIoc_of_le L.hb_lt.le]
      exact L.hq_int_right.aestronglyMeasurable
    exact (hcont1.aestronglyMeasurable.mul hq_meas).mul hcont2.aestronglyMeasurable
  · filter_upwards [hdom] with t ht
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le L.hb_lt.le] at hs
    have hs_icc : s ∈ Icc L.b L.T := ⟨hs.1.le, hs.2⟩
    have hbt : (t : ℂ) * u ∈ birkhoffUpperDomain L.q L.a₂ L.b L.T := ht
    have ht0 : 0 ≤ ((t : ℂ) * u * L.a₂).im := hbt.1
    have hexp : ‖Complex.exp (2 * Complex.I * ((t : ℂ) * u) * L.a₂ * ((s - L.b : ℝ) : ℂ))‖ ≤
        1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (2 * Complex.I * ((t : ℂ) * u) * L.a₂ * ((s - L.b : ℝ) : ℂ)).re =
          -2 * (((t : ℂ) * u * L.a₂).im * (s - L.b)) := by
        have h1 : 2 * Complex.I * ((t : ℂ) * u) * L.a₂ * ((s - L.b : ℝ) : ℂ) =
            Complex.I * (((2 * (s - L.b) : ℝ) : ℂ) * ((t : ℂ) * u * L.a₂)) := by
          push_cast; ring
        rw [h1, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub,
          Complex.im_ofReal_mul]
        ring
      rw [hre]
      nlinarith [sub_pos.mpr hs.1, ht0]
    have hU := (norm_birkhoffFactorU_sub_one_le L.hb_lt.le L.hq_int_right L.ha₂_ne hbt hs_icc).2
    calc
      ‖Complex.exp (2 * Complex.I * ((t : ℂ) * u) * L.a₂ * ((s - L.b : ℝ) : ℂ)) *
          L.q s * birkhoffFactorU L.q L.a₂ L.b L.T ((t : ℂ) * u) s‖
        = ‖Complex.exp (2 * Complex.I * ((t : ℂ) * u) * L.a₂ * ((s - L.b : ℝ) : ℂ))‖ *
            ‖L.q s‖ * ‖birkhoffFactorU L.q L.a₂ L.b L.T ((t : ℂ) * u) s‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ 1 * ‖L.q s‖ * (4 / 3) := by gcongr
      _ = (4 / 3 : ℝ) * ‖L.q s‖ := by ring
  · exact L.hq_int_right.norm.const_mul (4 / 3)
  · refine Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le L.hb_lt.le] at hs
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hs_icc : s ∈ Icc L.b L.T := ⟨hs.1.le, hs.2⟩
    have hc : 0 < 2 * (u * L.a₂).im * (s - L.b) :=
      mul_pos (mul_pos two_pos hu₂) (sub_pos.mpr hs.1)
    have hmaj : Tendsto
        (fun t : ℝ ↦ (4 / 3 : ℝ) * ‖L.q s‖ * Real.exp (-(2 * (u * L.a₂).im * (s - L.b)) * t))
        atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_atTop hc).const_mul ((4 / 3 : ℝ) * ‖L.q s‖)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [hdom, eventually_gt_atTop (0 : ℝ)] with t ht _
    have hU := (norm_birkhoffFactorU_sub_one_le L.hb_lt.le L.hq_int_right L.ha₂_ne ht hs_icc).2
    have hre : (2 * Complex.I * ((t : ℂ) * u) * L.a₂ * ((s - L.b : ℝ) : ℂ)).re =
        -(2 * (u * L.a₂).im * (s - L.b)) * t := by
      have h1 : 2 * Complex.I * ((t : ℂ) * u) * L.a₂ * ((s - L.b : ℝ) : ℂ) =
          Complex.I * (((2 * t * (s - L.b) : ℝ) : ℂ) * (u * L.a₂)) := by
        push_cast; ring
      rw [h1, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub,
        Complex.im_ofReal_mul]
      ring
    calc
      ‖Complex.exp (2 * Complex.I * ((t : ℂ) * u) * L.a₂ * ((s - L.b : ℝ) : ℂ)) *
          L.q s * birkhoffFactorU L.q L.a₂ L.b L.T ((t : ℂ) * u) s‖
        = ‖Complex.exp (2 * Complex.I * ((t : ℂ) * u) * L.a₂ * ((s - L.b : ℝ) : ℂ))‖ *
            ‖L.q s‖ * ‖birkhoffFactorU L.q L.a₂ L.b L.T ((t : ℂ) * u) s‖ := by
          rw [norm_mul, norm_mul]
      _ = Real.exp (-(2 * (u * L.a₂).im * (s - L.b)) * t) * ‖L.q s‖ *
            ‖birkhoffFactorU L.q L.a₂ L.b L.T ((t : ℂ) * u) s‖ := by
          rw [Complex.norm_exp, hre]
      _ ≤ Real.exp (-(2 * (u * L.a₂).im * (s - L.b)) * t) * ‖L.q s‖ * (4 / 3) := by gcongr
      _ = (4 / 3 : ℝ) * ‖L.q s‖ * Real.exp (-(2 * (u * L.a₂).im * (s - L.b)) * t) := by ring

/-- Exact asymptotic recovery of the right-endpoint jump coefficient `L.d₂` from the boundary ratio
`weylPhiDerivLeft (ρ^2) L.b / (L.d₁^2 * weylPhiLeft (ρ^2) L.b)` along any ray `ρ = t * u` in
`sectorS L.a₁ L.a₂ 0` (`Im(u * a₂) > 0`), valid for every `L¹` potential `L.q`. -/
theorem recover_d2_from_left_weylPhi (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) {u : ℂ} (hu : u ∈ sectorS L.a₁ L.a₂ 0) :
    Tendsto (fun t : ℝ ↦
      L.d₁ * (Complex.I * ((t : ℂ) * u) * L.a₂ -
        L.weylPhiDerivLeft (((t : ℂ) * u) ^ 2) L.b /
          (L.d₁ ^ 2 * L.weylPhiLeft (((t : ℂ) * u) ^ 2) L.b)))
      atTop (𝓝 L.d₂) := by
  rcases IsRegularJumpSL.exists_polar (L := L) with
    ⟨r₁, r₂, φ₁, φ₂, hr₁, hr₂, hφ₂, hφ₁₂, hφ₁, ha₁, ha₂⟩
  rcases sectorS_zero_mem_sectorSDelta hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ hu with ⟨δ, hδ, hray⟩
  rcases weylM_halfPlane_asymptotics L F hr₁ hr₂ hφ₂ hφ₁₂ hφ₁ ha₁ ha₂ hδ with
    ⟨ρ₀, _, _, _, hM_pos, _⟩
  rcases birkhoffBase_asymptotics L.hb_lt.le L.hq_int_right L.ha₂_ne with ⟨C_b, hCb, hbirk⟩
  have hu₂ : 0 < (u * L.a₂).im := by
    rw [sectorS_zero] at hu; exact hu.2
  have hu_ne : u ≠ 0 := by intro h0; simp [h0] at hu₂
  have hnorm_u : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hdom : ∀ᶠ t : ℝ in atTop,
      ((t : ℂ) * u) ∈ birkhoffUpperDomain L.q L.a₂ L.b L.T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_id.atTop_mul_const hnorm_u).eventually_ge_atTop
        (birkhoffRhoMin L.q L.a₂ L.b L.T)] with t ht0 hmin
    exact ⟨by rw [mul_assoc, Complex.im_ofReal_mul]; exact (mul_pos ht0 hu₂).le,
      by rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]⟩
  have he₁_lb : ∀ᶠ t : ℝ in atTop,
      (1 / 2 : ℝ) ≤ ‖birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b‖ ∧
      birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b ≠ 0 := by
    have hinv : Tendsto
        (fun t : ℝ ↦ (2 * ∫ s in L.b..L.T, ‖L.q s‖) / ‖L.a₂‖ / (t * ‖u‖))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hnorm_u)
    filter_upwards [hdom, eventually_gt_atTop (0 : ℝ),
      hinv.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with t ht ht0 hbd
    have hU := (norm_birkhoffFactorU_sub_one_le L.hb_lt.le L.hq_int_right L.ha₂_ne ht
      (left_mem_Icc.mpr L.hb_lt.le)).1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le] at hU
    have he₁ : birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b =
        birkhoffFactorU L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b := by
      simp [birkhoffBaseY_def]
    rw [he₁]
    have h12 : (1 / 2 : ℝ) ≤ ‖birkhoffFactorU L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b‖ := by
      have htri := norm_sub_le_norm_add 1 (birkhoffFactorU L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b - 1)
      rw [add_sub_cancel, norm_one, norm_sub_rev] at htri
      rw [norm_sub_rev] at hU
      linarith
    exact ⟨h12, fun h0 ↦ by rw [h0, norm_zero] at h12; norm_num at h12⟩
  have hwr_zero : Tendsto (fun t : ℝ ↦
      L.psiDerivRight (((t : ℂ) * u) ^ 2) L.b / L.psiRight (((t : ℂ) * u) ^ 2) L.b -
        birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b /
          birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdecay : Tendsto (fun t : ℝ ↦
        8 * ((‖L.H‖ * (1 + C_b) + (1 + C_b) * (t * ‖u‖ * ‖L.a₂‖)) *
          Real.exp (-(2 * (u * L.a₂).im * L.l₂) * t))) atTop (𝓝 0) := by
      set c_val : ℝ := 2 * (u * L.a₂).im * L.l₂
      have hc : 0 < c_val := mul_pos (mul_pos two_pos hu₂) L.hl₂_pos
      have ht1 := (tendsto_exp_neg_mul_atTop hc).const_mul (‖L.H‖ * (1 + C_b))
      have ht2 := (tendsto_mul_exp_neg_mul_atTop hc).const_mul ((1 + C_b) * (‖u‖ * ‖L.a₂‖))
      have hsum : Tendsto (fun t : ℝ ↦
          8 * ((‖L.H‖ * (1 + C_b)) * Real.exp (-c_val * t) +
            ((1 + C_b) * (‖u‖ * ‖L.a₂‖)) * (t * Real.exp (-c_val * t)))) atTop (𝓝 0) := by
        simpa using (ht1.add ht2).const_mul 8
      exact hsum.congr fun t ↦ by dsimp only [c_val]; ring
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdecay
    filter_upwards [hdom, he₁_lb, psiRight_lower_bound_on_ray L F hu₂,
      eventually_gt_atTop (0 : ℝ),
      (tendsto_id.atTop_mul_const hnorm_u).eventually_ge_atTop (1 : ℝ)]
      with t ht he₁ hpsi ht0 ht1
    have hρ_norm : ‖(t : ℂ) * u‖ = t * ‖u‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hρ1 : 1 ≤ ‖(t : ℂ) * u‖ := hρ_norm.symm ▸ ht1
    set lam : ℂ := ((t : ℂ) * u) ^ 2
    have hpsi_ne : L.psiRight lam L.b ≠ 0 := hpsi.2
    have hwr := wronskian_const_on_Icc L.hq_int_right
      (birkhoffBase_isIntervalODESol L.hb_lt.le L.hq_int_right L.ha₂_ne ht)
      (L.psi_isJumpODESol lam).2.1 (right_mem_Icc.mpr L.hb_lt.le)
    rw [wronskian_apply, wronskian_apply, L.psiRight_T, L.psiDerivRight_T] at hwr
    have hdiff_eq :
        L.psiDerivRight lam L.b / L.psiRight lam L.b -
          birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b /
            birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b =
        (birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T * (-L.H) -
          birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T * 1) /
          (birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b *
            L.psiRight lam L.b) := by
      field_simp [he₁.2, hpsi_ne]
      linear_combination hwr.symm
    have hexp_T : ‖Complex.exp (-Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ))‖ =
        Real.exp (t * (u * L.a₂).im * L.l₂) := by
      have h1 : -Complex.I * ((t : ℂ) * u) * L.a₂ * ((L.T - L.b : ℝ) : ℂ) =
          -(Complex.I * (((t * L.l₂ : ℝ) : ℂ) * (u * L.a₂))) := by
        simp only [JumpSturmLiouville.l₂_apply]; push_cast; ring
      rw [Complex.norm_exp, h1, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, zero_sub, Complex.im_ofReal_mul]
      ring
    have hexp_inv : ‖Complex.exp (Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ))‖ =
        Real.exp (-(t * (u * L.a₂).im * L.l₂)) := by
      have h1 : Complex.I * ((t : ℂ) * u) * L.a₂ * ((L.T - L.b : ℝ) : ℂ) =
          Complex.I * (((t * L.l₂ : ℝ) : ℂ) * (u * L.a₂)) := by
        simp only [JumpSturmLiouville.l₂_apply]; push_cast; ring
      rw [Complex.norm_exp, h1, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub,
        Complex.im_ofReal_mul]
      ring
    have hBT := hbirk ((t : ℂ) * u) ht L.T (right_mem_Icc.mpr L.hb_lt.le)
    have hY_bd : ‖birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T‖ ≤
        (1 + C_b) * Real.exp (-(t * (u * L.a₂).im * L.l₂)) := by
      have hzw : ‖birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T *
          Complex.exp (-Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ))‖ ≤ 1 + C_b := by
        have htri := norm_add_le (birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T *
          Complex.exp (-Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ)) - 1) 1
        rw [sub_add_cancel, norm_one] at htri
        linarith [hBT.1, div_le_self hCb hρ1]
      have hmul_eq : birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T =
          (birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T *
            Complex.exp (-Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ))) *
          Complex.exp (Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ)) := by
        rw [mul_assoc, ← Complex.exp_add]
        simp [sub_eq_add_neg]
      rw [hmul_eq, norm_mul, hexp_inv]
      exact mul_le_mul_of_nonneg_right hzw (Real.exp_pos _).le
    have hY'_bd : ‖birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T‖ ≤
        (1 + C_b) * (t * ‖u‖ * ‖L.a₂‖) * Real.exp (-(t * (u * L.a₂).im * L.l₂)) := by
      have hzw : ‖birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T /
          (Complex.I * ((t : ℂ) * u) * L.a₂) *
          Complex.exp (-Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ))‖ ≤ 1 + C_b := by
        have htri := norm_add_le (birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T /
          (Complex.I * ((t : ℂ) * u) * L.a₂) *
          Complex.exp (-Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ)) - 1) 1
        rw [sub_add_cancel, norm_one] at htri
        linarith [hBT.2, div_le_self hCb hρ1]
      have hden0 : Complex.I * ((t : ℂ) * u) * L.a₂ ≠ 0 :=
        mul_ne_zero (mul_ne_zero Complex.I_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne')
          hu_ne)) L.ha₂_ne
      have hmul_eq : birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T =
          (birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T / (Complex.I * ((t : ℂ) * u) * L.a₂) *
            Complex.exp (-Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ))) *
          (Complex.I * ((t : ℂ) * u) * L.a₂) *
          Complex.exp (Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ)) := by
        have hexp_cancel : Complex.exp (-Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ)) *
            Complex.exp (Complex.I * ((t : ℂ) * u) * L.a₂ * (L.T - L.b : ℝ)) = 1 := by
          rw [← Complex.exp_add]; simp [sub_eq_add_neg]
        calc
          birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T
            = (birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T /
                (Complex.I * ((t : ℂ) * u) * L.a₂)) * (Complex.I * ((t : ℂ) * u) * L.a₂) * 1 := by
              rw [div_mul_cancel₀ _ hden0, mul_one]
          _ = _ := by rw [← hexp_cancel]; ring
      rw [hmul_eq, norm_mul, norm_mul, hexp_inv,
        show ‖Complex.I * ((t : ℂ) * u) * L.a₂‖ = t * ‖u‖ * ‖L.a₂‖ by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hρ_norm]]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hzw (by positivity)) (Real.exp_pos _).le
    have hnum :
        ‖birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T * (-L.H) -
            birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T * 1‖ ≤
          (‖L.H‖ * (1 + C_b) + (1 + C_b) * (t * ‖u‖ * ‖L.a₂‖)) *
            Real.exp (-(t * (u * L.a₂).im * L.l₂)) := by
      calc
        ‖birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T * (-L.H) -
            birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T * 1‖
          ≤ ‖birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T * (-L.H)‖ +
              ‖birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T * 1‖ := norm_sub_le _ _
        _ = ‖birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T‖ * ‖L.H‖ +
              ‖birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T‖ := by
            rw [norm_mul, norm_neg, norm_mul, norm_one, mul_one]
        _ ≤ (1 + C_b) * Real.exp (-(t * (u * L.a₂).im * L.l₂)) * ‖L.H‖ +
              (1 + C_b) * (t * ‖u‖ * ‖L.a₂‖) * Real.exp (-(t * (u * L.a₂).im * L.l₂)) :=
            add_le_add (mul_le_mul_of_nonneg_right hY_bd (norm_nonneg _)) hY'_bd
        _ = _ := by ring
    have hden_lb : (1 / 8 : ℝ) * Real.exp (t * (u * L.a₂).im * L.l₂) ≤
        ‖birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b *
          L.psiRight (((t : ℂ) * u) ^ 2) L.b‖ := by
      rw [norm_mul]
      calc (1 / 8 : ℝ) * Real.exp (t * (u * L.a₂).im * L.l₂)
          = (1 / 2 : ℝ) * ((1 / 4 : ℝ) * Real.exp (t * (u * L.a₂).im * L.l₂)) := by ring
        _ ≤ ‖birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b‖ *
              ‖L.psiRight (((t : ℂ) * u) ^ 2) L.b‖ :=
            mul_le_mul he₁.1 hpsi.1 (by positivity) (norm_nonneg _)
    rw [hdiff_eq, norm_div]
    calc
      ‖birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T * (-L.H) -
          birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.T * 1‖ /
          ‖birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b *
            L.psiRight (((t : ℂ) * u) ^ 2) L.b‖
        ≤ ((‖L.H‖ * (1 + C_b) + (1 + C_b) * (t * ‖u‖ * ‖L.a₂‖)) *
            Real.exp (-(t * (u * L.a₂).im * L.l₂))) /
            ((1 / 8 : ℝ) * Real.exp (t * (u * L.a₂).im * L.l₂)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_lb
      _ = 8 * ((‖L.H‖ * (1 + C_b) + (1 + C_b) * (t * ‖u‖ * ‖L.a₂‖)) *
            Real.exp (-(2 * (u * L.a₂).im * L.l₂) * t)) := by
          rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg]
          have h8 : ((1 / 8 : ℝ))⁻¹ = 8 := by norm_num
          rw [h8, mul_assoc]
          have hexp2 : Real.exp (-(t * (u * L.a₂).im * L.l₂)) *
              Real.exp (-(t * (u * L.a₂).im * L.l₂)) =
              Real.exp (-(2 * (u * L.a₂).im * L.l₂) * t) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            (‖L.H‖ * (1 + C_b) + (1 + C_b) * (t * ‖u‖ * ‖L.a₂‖)) *
                (Real.exp (-(t * (u * L.a₂).im * L.l₂)) *
                  (8 * Real.exp (-(t * (u * L.a₂).im * L.l₂))))
              = 8 * ((‖L.H‖ * (1 + C_b) + (1 + C_b) * (t * ‖u‖ * ‖L.a₂‖)) *
                  (Real.exp (-(t * (u * L.a₂).im * L.l₂)) *
                    Real.exp (-(t * (u * L.a₂).im * L.l₂)))) := by ring
            _ = _ := by rw [hexp2]
  have hbirk_zero : Tendsto (fun t : ℝ ↦
      Complex.I * ((t : ℂ) * u) * L.a₂ -
        birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b /
          birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hJ := birkhoff_J_tendsto_zero L hu₂
    have hJ2 : Tendsto (fun t : ℝ ↦ 2 * ‖∫ s in L.b..L.T,
        Complex.exp (2 * Complex.I * ((t : ℂ) * u) * L.a₂ * ((s - L.b : ℝ) : ℂ)) *
          L.q s * birkhoffFactorU L.q L.a₂ L.b L.T ((t : ℂ) * u) s‖) atTop (𝓝 0) := by
      simpa using hJ.norm.const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hJ2
    filter_upwards [hdom, he₁_lb, eventually_gt_atTop (0 : ℝ)] with t ht he₁ ht0
    have hden0 : 2 * Complex.I * ((t : ℂ) * u) * L.a₂ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne') hu_ne)) L.ha₂_ne
    set J_val : ℂ := ∫ s in L.b..L.T,
      Complex.exp (2 * Complex.I * ((t : ℂ) * u) * L.a₂ * ((s - L.b : ℝ) : ℂ)) *
        L.q s * birkhoffFactorU L.q L.a₂ L.b L.T ((t : ℂ) * u) s
    have he1_eq : birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b =
        1 + (2 * Complex.I * ((t : ℂ) * u) * L.a₂)⁻¹ * J_val := by
      rw [birkhoffBaseY_def, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        birkhoffFactorU_eq L.hb_lt.le L.hq_int_right L.ha₂_ne ht (left_mem_Icc.mpr L.hb_lt.le),
        intervalIntegral.integral_same, zero_add]
    have he1'_eq : birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b =
        Complex.I * ((t : ℂ) * u) * L.a₂ *
          (1 - (2 * Complex.I * ((t : ℂ) * u) * L.a₂)⁻¹ * J_val) := by
      rw [birkhoffBaseY'_def, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        intervalIntegral.integral_same, zero_sub, mul_neg, ← sub_eq_add_neg]
    have hnum_eq :
        Complex.I * ((t : ℂ) * u) * L.a₂ * birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b -
          birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b = J_val := by
      rw [he1_eq, he1'_eq]
      calc
        Complex.I * ((t : ℂ) * u) * L.a₂ * (1 + (2 * Complex.I * ((t : ℂ) * u) * L.a₂)⁻¹ * J_val) -
            Complex.I * ((t : ℂ) * u) * L.a₂ *
              (1 - (2 * Complex.I * ((t : ℂ) * u) * L.a₂)⁻¹ * J_val)
          = (2 * Complex.I * ((t : ℂ) * u) * L.a₂) *
              ((2 * Complex.I * ((t : ℂ) * u) * L.a₂)⁻¹ * J_val) := by ring
        _ = J_val := mul_inv_cancel_left₀ hden0 J_val
    have hquot :
        Complex.I * ((t : ℂ) * u) * L.a₂ -
          birkhoffBaseY' L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b /
            birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b =
        J_val / birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b := by
      refine (eq_div_iff he₁.2).mpr ?_
      rw [sub_mul, div_mul_cancel₀ _ he₁.2]
      exact hnum_eq
    rw [hquot, norm_div]
    calc
      ‖J_val‖ / ‖birkhoffBaseY L.q L.a₂ L.b L.T ((t : ℂ) * u) L.b‖
        ≤ ‖J_val‖ / (1 / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) he₁.1
      _ = 2 * ‖J_val‖ := by ring
  have hmain_zero : Tendsto (fun t : ℝ ↦
      L.d₁ * (Complex.I * ((t : ℂ) * u) * L.a₂ -
        L.psiDerivRight (((t : ℂ) * u) ^ 2) L.b / L.psiRight (((t : ℂ) * u) ^ 2) L.b))
      atTop (𝓝 0) := by
    have hsub := (hbirk_zero.sub hwr_zero).const_mul L.d₁
    rw [sub_zero, mul_zero] at hsub
    simpa only [sub_sub_sub_cancel_right] using hsub
  have hfinal := hmain_zero.const_add L.d₂
  rw [add_zero] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_id.atTop_mul_const hnorm_u).eventually_ge_atTop ρ₀,
    psiRight_lower_bound_on_ray L F hu₂] with t ht0 hρ0 hpsi
  have hρ_mem : (t : ℂ) * u ∈ sectorSDelta φ₁ φ₂ δ 0 ∪ sectorSDelta φ₁ φ₂ δ 3 :=
    Or.inl (hray t ht0)
  have hρ_norm : ρ₀ ≤ ‖(t : ℂ) * u‖ := by
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have hΔ := (hM_pos ((t : ℂ) * u) hρ_mem hρ_norm).2.1
  set lam : ℂ := ((t : ℂ) * u) ^ 2
  have hpsi_ne : L.psiRight lam L.b ≠ 0 := hpsi.2
  have hΔ_ne : L.charDelta lam ≠ 0 := hΔ
  have hweyl := (L.weylPhi_eq_psi_div hΔ_ne).1 L.b (right_mem_Icc.mpr L.hb_pos.le)
  change L.d₂ + L.d₁ * (Complex.I * ((t : ℂ) * u) * L.a₂ -
      L.psiDerivRight lam L.b / L.psiRight lam L.b) =
    L.d₁ * (Complex.I * ((t : ℂ) * u) * L.a₂ -
      L.weylPhiDerivLeft lam L.b / (L.d₁ ^ 2 * L.weylPhiLeft lam L.b))
  rw [hweyl.1, hweyl.2, L.psiLeft_b, L.psiDerivLeft_b]
  field_simp [hΔ_ne, L.hd₁_ne, hpsi_ne]
  ring

/-- **Algorithm 3.1 (Steps 1–6)**: global reconstruction of `L` from spectral data (`weylM` and
simple eigenvalues/residues) relative to a matching simple-zero reference operator `Ltilde`,
including Step 1 parameter recovery, Steps 3–5 unique solvability in `BoundedSeqV` and
solution-bound reconstruction of `L.phiLeft` on `[0, b]`, Steps 3–5 unscaled convergence and
reconstruction of `L.phiRight` on `[b, T]`, Step 6 Carathéodory ODE `(1.1)`–`(1.3)` across
`[0, T]` (boundary recovery of `L.h`, `L.H`, jump conditions at `b`), recovery of `L.d₂`, and
global operator uniqueness on `(0, T)`. -/
theorem algorithm_3_1_global_reconstruction {L Ltilde : JumpSturmLiouville}
    [IsRegularJumpSL L] [IsRegularJumpSL Ltilde]
    (hT : L.T = Ltilde.T) (hb : L.b = Ltilde.b) (ha₁ : L.a₁ = Ltilde.a₁)
    (ha₂ : L.a₂ = Ltilde.a₂) (hd₁ : L.d₁ = Ltilde.d₁)
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0)
    (P : SpectralPairing L Ltilde) :
    (∀ {u : ℂ}, u ∈ sectorS L.a₁ L.a₂ 0 ∨ u ∈ sectorS L.a₁ L.a₂ 3 →
      Tendsto (fun t : ℝ ↦ (Complex.I * ((t : ℂ) * u) * L.weylM (((t : ℂ) * u) ^ 2))⁻¹)
        atTop (𝓝 L.a₁)) ∧
    Tendsto (fun k : ℕ ↦ -((k : ℂ) * Real.pi) / (L.a₁ * L.rhoBranch1 k)) atTop (𝓝 (L.b : ℂ)) ∧
    Tendsto (fun k : ℕ ↦ ((k : ℂ) * Real.pi) / ((L.l₂ : ℂ) * L.rhoBranch2 k)) atTop (𝓝 L.a₂) ∧
    (Tendsto (fun k : ℕ ↦ Complex.exp (2 * Complex.I * L.rhoBranch2 k * L.a₂ * (L.l₂ : ℂ)))
        atTop (𝓝 (omegaRatioA L.a₁ L.a₂ L.d₁)) ∧
      sqrtUpperHalf (L.a₁ * (omegaRatioA L.a₁ L.a₂ L.d₁ + 1) /
        (L.a₂ * (omegaRatioA L.a₁ L.a₂ L.d₁ - 1))) = L.d₁) ∧
    (∀ x : ℝ, ∀ hx : x ∈ Icc 0 L.b,
      let hx' : x ∈ Icc 0 Ltilde.b := hb ▸ hx
      (∃! f : BoundedSeqV,
        mainEqOpLeft hT hb ha₁ ha₂ hd₁ P hx' f =
          mainEqVecFLeft hT hb ha₁ ha₂ hd₁ Ltilde hb.symm ha₁.symm P hx') ∧
      (∀ f : BoundedSeqV,
        mainEqOpLeft hT hb ha₁ ha₂ hd₁ P hx' f =
          mainEqVecFLeft hT hb ha₁ ha₂ hd₁ Ltilde hb.symm ha₁.symm P hx' →
        ∀ n : ℕ,
          f (n, 1) * (P.theta n : ℂ) = L.phiLeft (P.lamt n) x ∧
          f (n, 1) * (P.theta n : ℂ) +
            f (n, 0) * ((xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta n : ℂ) * (P.theta n : ℂ)) =
              L.phiLeft (P.lam n) x)) ∧
    (∀ x : ℝ, x ∈ Icc L.b L.T →
      (∀ n : ℕ, ∀ i : Fin 2,
        Tendsto
          (fun N : ℕ ↦ ∑ k ∈ P.pairFinset N,
            (kernelBRight Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 0 x *
                phiPairRight L P.lam P.lamt k 0 x -
              kernelBRight Ltilde P.lam P.lamt P.Mseq P.Mtseq n i k 1 x *
                phiPairRight L P.lam P.lamt k 1 x))
          atTop (𝓝 (phiPairRight Ltilde P.lam P.lamt n i x -
            phiPairRight L P.lam P.lamt n i x))) ∧
      (∀ n : ℕ,
        let fR := fun u ↦ scaledFRight L P.lam P.lamt
          (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u x
        fR (n, 1) * (P.theta n : ℂ) = L.phiRight (P.lamt n) x ∧
        fR (n, 1) * (P.theta n : ℂ) +
          fR (n, 0) * ((xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta n : ℂ) * (P.theta n : ℂ)) =
            L.phiRight (P.lam n) x)) ∧
    (∀ n : ℕ,
      L.phiLeft (P.lam n) 0 = 1 ∧
      L.phiDerivLeft (P.lam n) 0 = L.h ∧
      L.boundaryU (L.phiLeft (P.lam n) 0) (L.phiDerivLeft (P.lam n) 0) = 0 ∧
      IsIntervalODESol L.q L.a₁ (P.lam n) 0 L.b
        (L.phiLeft (P.lam n)) (L.phiDerivLeft (P.lam n)) ∧
      (∀ x ∈ Icc 0 L.b, L.phiDerivLeft (P.lam n) x - L.h =
        ∫ t in (0 : ℝ)..x, (L.q t - P.lam n * L.a₁ ^ 2) * L.phiLeft (P.lam n) t) ∧
      L.phiRight (P.lam n) L.b = L.d₁ * L.phiLeft (P.lam n) L.b ∧
      L.phiDerivRight (P.lam n) L.b =
        L.phiDerivLeft (P.lam n) L.b / L.d₁ + L.d₂ * L.phiLeft (P.lam n) L.b ∧
      IsIntervalODESol L.q L.a₂ (P.lam n) L.b L.T
        (L.phiRight (P.lam n)) (L.phiDerivRight (P.lam n)) ∧
      (∀ x ∈ Icc L.b L.T, L.phiDerivRight (P.lam n) x - L.phiDerivRight (P.lam n) L.b =
        ∫ t in L.b..x, (L.q t - P.lam n * L.a₂ ^ 2) * L.phiRight (P.lam n) t) ∧
      L.phiRight (P.lam n) L.T ≠ 0 ∧
      L.boundaryV (L.phiRight (P.lam n) L.T) (L.phiDerivRight (P.lam n) L.T) = 0 ∧
      L.H = -L.phiDerivRight (P.lam n) L.T / L.phiRight (P.lam n) L.T ∧
      IsJumpODESol L (P.lamt n) (L.phiLeft (P.lamt n)) (L.phiDerivLeft (P.lamt n))
        (L.phiRight (P.lamt n)) (L.phiDerivRight (P.lamt n))) ∧
    (∀ {u : ℂ}, u ∈ sectorS L.a₁ L.a₂ 0 →
      Tendsto (fun t : ℝ ↦
        L.d₁ * (Complex.I * ((t : ℂ) * u) * L.a₂ -
          L.weylPhiDerivLeft (((t : ℂ) * u) ^ 2) L.b /
            (L.d₁ ^ 2 * L.weylPhiLeft (((t : ℂ) * u) ^ 2) L.b)))
        atTop (𝓝 L.d₂)) ∧
    (∀ L' : JumpSturmLiouville, [IsRegularJumpSL L'] → L.T = L'.T →
      (∀ z : ℂ, L'.charDelta z = 0 → deriv L'.charDelta z ≠ 0) →
      (∀ z : ℂ, L.charDelta z = 0 ↔ L'.charDelta z = 0) →
      (∀ z : ℂ, L.charDelta z = 0 → weylRes L z = weylRes L' z) →
      L.b = L'.b ∧ L.a₁ = L'.a₁ ∧ L.a₂ = L'.a₂ ∧ L.d₁ = L'.d₁ ∧
        L.h = L'.h ∧ L.H = L'.H ∧ L.d₂ = L'.d₂ ∧ L.weightR = L'.weightR ∧
        L.q =ᵐ[volume.restrict (Ioo 0 L.T)] L'.q ∧ L.q =ᵐ[volume.restrict (Icc 0 L.T)] L'.q) := by
  let F := canonicalBirkhoffSectorFSS L
  refine ⟨fun hu ↦ recover_a1_from_weylM L F hu, recover_b_from_rhoBranch1 L F,
    recover_a2_from_rhoBranch2 L F,
    ⟨recover_omegaRatioA_from_rhoBranch2 L F, recover_d1_from_omegaRatioA L⟩,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun n ↦ ?_, fun hu ↦ recover_d2_from_left_weylPhi L F hu,
    fun L' _ hTL' hsimp' hzero hres ↦
      uniqueness_of_simple_spectralData L L' hTL' hsimple hsimp' hzero hres⟩
  · have hclm := mainEq_clm_inverse_and_unique_solution hT hb ha₁ ha₂ hd₁ hsimple hsimple_tilde P hx
    refine ⟨hclm.2.2.1, fun f hf n ↦ ?_⟩
    have hf_eq := hclm.2.2.2.2 f hf
    have hlam_eq : (fun k ↦ P.rho k ^ 2) = P.lam := funext P.rho_sq
    have hlamt_eq : (fun k ↦ P.rhot k ^ 2) = P.lamt := funext P.rhot_sq
    have hpair := phiPairLeft_zero_eq_scaledFLeft L P.rho P.rhot P.Mseq P.Mtseq P.theta
      P.theta_pos n x
    dsimp only at hpair
    rw [hlam_eq, hlamt_eq] at hpair
    refine ⟨?_, ?_⟩
    · rw [hf_eq, mainEqVecFLeft_apply, ← hpair.1]
      simp only [phiPairLeft_apply, zPair_one]
    · rw [hf_eq, mainEqVecFLeft_apply, mainEqVecFLeft_apply, ← hpair.1, ← hpair.2]
      simp only [phiPairLeft_apply, zPair_zero]
  · refine ⟨fun n i ↦ (unscaled_mainEq_phi_global hT hb ha₁ ha₂ hd₁
        hsimple hsimple_tilde P).2 n i x hx,
      fun n ↦ ?_⟩
    dsimp only
    have hlam_eq : (fun k ↦ P.rho k ^ 2) = P.lam := funext P.rho_sq
    have hlamt_eq : (fun k ↦ P.rhot k ^ 2) = P.lamt := funext P.rhot_sq
    have hpair := phiPairRight_zero_eq_scaledFRight L P.rho P.rhot P.Mseq P.Mtseq P.theta
      P.theta_pos n x
    dsimp only at hpair
    rw [hlam_eq, hlamt_eq] at hpair
    refine ⟨?_, ?_⟩
    · rw [← hpair.1]
      simp only [phiPairRight_apply, zPair_one]
    · rw [← hpair.1, ← hpair.2]
      simp only [phiPairRight_apply, zPair_zero]
  · have hsol := L.phi_isJumpODESol (P.lam n)
    have hT_ne : L.phiRight (P.lam n) L.T ≠ 0 :=
      phiRight_T_ne_zero_of_charDelta_eq_zero L (P.lam_mem n)
    have hV : L.boundaryV (L.phiRight (P.lam n) L.T) (L.phiDerivRight (P.lam n) L.T) = 0 := by
      have hneg : -L.boundaryV (L.phiRight (P.lam n) L.T)
          (L.phiDerivRight (P.lam n) L.T) = 0 := by
        rw [← L.charDelta_eq_neg_boundaryV]
        exact P.lam_mem n
      exact neg_eq_zero.mp hneg
    refine ⟨L.phiLeft_zero (P.lam n), L.phiDerivLeft_zero (P.lam n), ?_, hsol.1, fun x hx ↦ ?_,
      hsol.2.2.1, hsol.2.2.2, hsol.2.1, hsol.2.1.2.2.2, hT_ne, hV, ?_,
      L.phi_isJumpODESol (P.lamt n)⟩
    · rw [L.boundaryU_apply, L.phiLeft_zero, L.phiDerivLeft_zero, mul_one, sub_self]
    · have hode := hsol.1.2.2.2 x hx
      rwa [L.phiDerivLeft_zero] at hode
    · rw [eq_div_iff hT_ne]
      rw [L.boundaryV_apply] at hV
      calc
        L.H * L.phiRight (P.lam n) L.T
          = (L.phiDerivRight (P.lam n) L.T + L.H * L.phiRight (P.lam n) L.T) -
              L.phiDerivRight (P.lam n) L.T := by ring
        _ = 0 - L.phiDerivRight (P.lam n) L.T := by rw [hV]
        _ = -L.phiDerivRight (P.lam n) L.T := by ring

/-- **Remark 3.1 Eq. `(3.7)` Bridge**: combines:
1. the finite-circle residue representation `remark31ResidueSum L Ltilde P N x =
   (2πi)⁻¹ ∮_{C(0, (P.rSeq N)²)} mapP0Left L Ltilde μ x` (`N ≥ P.N₀`),
2. expanding-circle convergence `remark31ResidueSum → -(∫_0^x (L.q - Lt.q)) / (2 a₁²)` and
   weight-corrected recovery `L.q x = Lt.q x - 2 L.weightR x * remark31SpectralF L Lt P x`
   for `(shiftWeightJumpSL c, zeroPotentialJumpSL)` on `(0, 1)`,
3. ray-limit `O(1/λ)` convergence and `remark31RayF` recovery for `constPotentialJumpSL`, and
4. the spectral-series counterexample disproving the literal unweighted formula omitting `r(x)` on
   `(shiftWeightJumpSL 1, zeroPotentialJumpSL)`. -/
theorem remark_3_1_contour_and_weighted_recovery (L Ltilde : JumpSturmLiouville)
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0)
    (P : SpectralPairing L Ltilde) {N : ℕ} (hN : P.N₀ ≤ N)
    {x : ℝ} (hx : x ∈ Icc 0 L.b) (hx' : x ∈ Icc 0 Ltilde.b) :
    (remark31ResidueSum L Ltilde P N x =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ μ in C(0, (P.rSeq N) ^ 2), mapP0Left L Ltilde μ x) ∧
    (∀ (c : ℂ) (P_sw : SpectralPairing (shiftWeightJumpSL c) zeroPotentialJumpSL)
        {x₀ : ℝ}, x₀ ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun M : ℕ ↦ remark31ResidueSum (shiftWeightJumpSL c) zeroPotentialJumpSL P_sw M x₀)
        atTop
        (𝓝 (-(∫ t in (0 : ℝ)..x₀, ((shiftWeightJumpSL c).q t - zeroPotentialJumpSL.q t)) /
          (2 * (shiftWeightJumpSL c).a₁ ^ 2))) ∧
      (shiftWeightJumpSL c).q x₀ = zeroPotentialJumpSL.q x₀ -
        2 * (shiftWeightJumpSL c).weightR x₀ *
          remark31SpectralF (shiftWeightJumpSL c) zeroPotentialJumpSL P_sw x₀) ∧
    (∀ (c ctilde : ℝ) {x₀ : ℝ}, x₀ ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun k : ℕ ↦ (((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) ^ 2) *
          mapP0Left (constPotentialJumpSL (c : ℂ)) (constPotentialJumpSL (ctilde : ℂ))
            (((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) ^ 2) x₀)
        atTop (𝓝 (-(c - ctilde : ℂ) * (x₀ : ℂ) / (2 * (constPotentialJumpSL (c : ℂ)).a₁ ^ 2))) ∧
      (constPotentialJumpSL (c : ℂ)).q x₀ = (constPotentialJumpSL (ctilde : ℂ)).q x₀ -
        2 * (constPotentialJumpSL (c : ℂ)).weightR x₀ * remark31RayF c ctilde x₀) ∧
    (∀ (P₁ : SpectralPairing (shiftWeightJumpSL 1) zeroPotentialJumpSL)
        {x₀ : ℝ}, x₀ ∈ Ioo (0 : ℝ) zeroPotentialJumpSL.b →
      let L₁ := shiftWeightJumpSL 1
      let Lt₀ := zeroPotentialJumpSL
      Tendsto (fun M : ℕ ↦ remark31ResidueSum L₁ Lt₀ P₁ M x₀) atTop (𝓝 (-(x₀ : ℂ) / 2)) ∧
      remark31SpectralF L₁ Lt₀ P₁ x₀ = (-1 / 2 : ℂ) ∧
      Lt₀.q x₀ - 2 * L₁.weightR x₀ * remark31SpectralF L₁ Lt₀ P₁ x₀ = L₁.q x₀ ∧
      Lt₀.q x₀ - 2 * remark31SpectralF L₁ Lt₀ P₁ x₀ ≠ L₁.q x₀) :=
  ⟨remark31ResidueSum_eq_contour_integral L Ltilde hsimple hsimple_tilde P hN hx hx',
   fun c P_sw {_x₀} hx₀ ↦
     ⟨shiftWeightJumpSL_remark31ResidueSum_tendsto c P_sw hx₀,
      repaired_remark_3_1_spectral_recovery c P_sw hx₀⟩,
   fun c ctilde {_x₀} hx₀ ↦
     ⟨constPotentialJumpSL_lam_mul_mapP0Left_tendsto c ctilde hx₀,
      repaired_remark_3_1_const_potential c ctilde hx₀⟩,
   fun P₁ {_x₀} hx₀ ↦ counterexample_literal_remark_3_1_missing_weight P₁ hx₀⟩

/-- Unconditional joint non-vacuity of the regular `JumpSturmLiouville` + `HasBirkhoffSectorFSS` +
`SpectralPairing` package on `L = shiftWeightJumpSL 1`, `Ltilde = zeroPotentialJumpSL`. -/
theorem nonvacuity_jumpSL_package :
    let L := shiftWeightJumpSL 1
    let Ltilde := zeroPotentialJumpSL
    L ≠ Ltilde ∧ L.q (1 / 2) = -4 ∧ Ltilde.q (1 / 2) = 0 ∧
      L.q (3 / 2) = 1 ∧ Ltilde.q (3 / 2) = 0 ∧
      L.T = Ltilde.T ∧ L.b = Ltilde.b ∧ L.a₁ = Ltilde.a₁ ∧ L.a₂ = Ltilde.a₂ ∧ L.d₁ = Ltilde.d₁ ∧
      HasUpperHalfArg L.d₁ ∧ HasUpperHalfArg Ltilde.d₁ ∧
      IsRegularJumpSL L ∧ IsRegularJumpSL Ltilde ∧
      (∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0) ∧
      (∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0) ∧
      Nonempty (HasBirkhoffSectorFSS L) ∧ Nonempty (HasBirkhoffSectorFSS Ltilde) ∧
      Nonempty (SpectralPairing L Ltilde) := by
  dsimp only
  let := instIsRegularShiftWeightJumpSL 1
  let := instIsRegularZeroPotentialJumpSL
  have hqL1 : (shiftWeightJumpSL 1).q (1 / 2) = -4 := by
    have hlt : (1 / 2 : ℝ) < zeroPotentialJumpSL.b := by rw [zeroPotentialJumpSL_b]; norm_num
    change (1 : ℂ) * zeroPotentialJumpSL.weightR (1 / 2) = -4
    rw [one_mul, zeroPotentialJumpSL.weightR_of_lt hlt, zeroPotentialJumpSL_a₁]
    ring_nf; simp [Complex.I_sq]
  have hqL2 : (shiftWeightJumpSL 1).q (3 / 2) = 1 := by
    have hgt : zeroPotentialJumpSL.b < (3 / 2 : ℝ) := by rw [zeroPotentialJumpSL_b]; norm_num
    change (1 : ℂ) * zeroPotentialJumpSL.weightR (3 / 2) = 1
    rw [one_mul, zeroPotentialJumpSL.weightR_of_gt hgt, zeroPotentialJumpSL_a₂, one_pow]
  have hne : shiftWeightJumpSL 1 ≠ zeroPotentialJumpSL := by
    intro h0
    have hq0 := congrArg (fun M : JumpSturmLiouville ↦ M.q (1 / 2)) h0
    rw [hqL1, zeroPotentialJumpSL_q] at hq0
    norm_num at hq0
  have hT : (shiftWeightJumpSL 1).T = zeroPotentialJumpSL.T := zeroPotentialJumpSL_T.symm
  have hb : (shiftWeightJumpSL 1).b = zeroPotentialJumpSL.b := zeroPotentialJumpSL_b.symm
  have ha₁ : (shiftWeightJumpSL 1).a₁ = zeroPotentialJumpSL.a₁ := zeroPotentialJumpSL_a₁.symm
  have ha₂ : (shiftWeightJumpSL 1).a₂ = zeroPotentialJumpSL.a₂ := zeroPotentialJumpSL_a₂.symm
  have hd₁ : (shiftWeightJumpSL 1).d₁ = zeroPotentialJumpSL.d₁ := zeroPotentialJumpSL_d₁.symm
  refine ⟨hne, hqL1, zeroPotentialJumpSL_q _, hqL2, zeroPotentialJumpSL_q _,
    hT, hb, ha₁, ha₂, hd₁, hasUpperHalfArg_one, hasUpperHalfArg_one,
    instIsRegularShiftWeightJumpSL 1, instIsRegularZeroPotentialJumpSL,
    shiftWeightJumpSL_simple_zeros 1, zeroPotentialJumpSL_simple_zeros,
    exists_hasBirkhoffSectorFSS (shiftWeightJumpSL 1),
    exists_hasBirkhoffSectorFSS zeroPotentialJumpSL,
    exists_spectralPairing (shiftWeightJumpSL 1) zeroPotentialJumpSL hT hb ha₁ ha₂ hd₁
      (shiftWeightJumpSL_simple_zeros 1) zeroPotentialJumpSL_simple_zeros⟩

/-- Unconditional non-vacuity of the main equation `(I + A~(x)) f(x) = f~(x)`, Theorem 3.2,
Eq. `(3.6)`, and Algorithm 3.1 global reconstruction for the distinct regular pair
`(shiftWeightJumpSL 1, zeroPotentialJumpSL)`. -/
theorem nonvacuity_mainEquation_pair :
    ∃ (P : SpectralPairing (shiftWeightJumpSL 1) zeroPotentialJumpSL),
      ∀ (x : ℝ) (hx : x ∈ Icc 0 (shiftWeightJumpSL 1).b),
        HasMainEqKernelBound (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta)
          (fun u v ↦ scaledALeft (shiftWeightJumpSL 1) P.lam P.lamt P.Mseq P.Mtseq
            (xiSeq P.rho P.rhot P.Mseq P.Mtseq P.theta) P.theta u v x) ∧
        (∃! f : BoundedSeqV,
          mainEqOpLeft zeroPotentialJumpSL_T.symm zeroPotentialJumpSL_b.symm
            zeroPotentialJumpSL_a₁.symm zeroPotentialJumpSL_a₂.symm zeroPotentialJumpSL_d₁.symm
            P (zeroPotentialJumpSL_b.symm ▸ (hx : x ∈ Icc 0 1)) f =
          mainEqVecFLeft zeroPotentialJumpSL_T.symm zeroPotentialJumpSL_b.symm
            zeroPotentialJumpSL_a₁.symm zeroPotentialJumpSL_a₂.symm zeroPotentialJumpSL_d₁.symm
            zeroPotentialJumpSL zeroPotentialJumpSL_b zeroPotentialJumpSL_a₁ P
            (zeroPotentialJumpSL_b.symm ▸ (hx : x ∈ Icc 0 1))) := by
  let := instIsRegularShiftWeightJumpSL 1
  let := instIsRegularZeroPotentialJumpSL
  have hpkg := nonvacuity_jumpSL_package
  obtain ⟨P⟩ := hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨P, fun x hx ↦ ?_⟩
  have hbd := hasMainEqKernelBound_scaledALeft zeroPotentialJumpSL_T.symm zeroPotentialJumpSL_b.symm
    zeroPotentialJumpSL_a₁.symm zeroPotentialJumpSL_a₂.symm zeroPotentialJumpSL_d₁.symm
    rfl rfl P x hx
  have hclm := mainEq_clm_inverse_and_unique_solution zeroPotentialJumpSL_T.symm
    zeroPotentialJumpSL_b.symm zeroPotentialJumpSL_a₁.symm zeroPotentialJumpSL_a₂.symm
    zeroPotentialJumpSL_d₁.symm (shiftWeightJumpSL_simple_zeros 1)
    zeroPotentialJumpSL_simple_zeros P hx
  exact ⟨hbd, hclm.2.2.1⟩

end
end

end Papers.arxiv_2402_05697
