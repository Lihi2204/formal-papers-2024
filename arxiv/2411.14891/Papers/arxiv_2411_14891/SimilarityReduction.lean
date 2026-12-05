module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitay Derei, Shmuel Balberg, Shay I.
   Heizler, Elad Steinberg, Ryan G. McClarren, Menahem Krief, "The non-equilibrium Marshak wave
   problem in non-homogeneous media", arXiv:2411.14891 (v1), https://arxiv.org/abs/2411.14891v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14891.ClosedFormPDE
public import Papers.arxiv_2411_14891.DimensionalAnalysis
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Self-Similar PDE-to-ODE Reduction, Boundary/Front Profiles, and Erratum 3

Formalizes the self-similar coordinate transformation, spatial/temporal derivative chain rules,
reduction of both the closed-form and physical two-temperature Marshak wave PDE systems to the
dimensionless similarity ODE system `(27)`–`(28)`, boundary and temperature profiles, heat-front
propagation, and Erratum 3 on `manuscript.tex:1997` for `arXiv:2411.14891v1`.

## Main declarations

- Derivatives: `simCoord_pos`, `simCoord_hasDerivAt_x`, `simCoord_hasDerivAt_x_div`,
  `simCoord_hasDerivAt_t`, `radSimAnsatz_hasDerivAt_t`, `matSimAnsatz_hasDerivAt_t`,
  `radSimAnsatz_hasDerivAt_x`, `matSimAnsatz_hasDerivAt_x`.
- Flux & scaling: `closedFlux_hasDerivAt_x`, `one_add_alpha_mul_tau_ne_zero`,
  `diffusionPrefactor_eq`, `absorptionTerm_eq`, `materialTerm_eq`.
- Equivalences: `selfSimilar_closedPDE_iff_simODE`, `selfSimilar_physicalPDE_iff_simODE`.
- Profiles & front: `radSimAnsatz_zero_eq_boundary`, `radSimAnsatz_zero_eq_boundary_iff`,
  `tempOfEnergy_radSimAnsatz`, `tempOfEnergy_matSimAnsatz`, `simCoord_heatFrontPos`,
  `heatFrontPos_le_iff_le_simCoord`, `radSimAnsatz_eq_zero_of_ge_heatFront`,
  `matSimAnsatz_eq_zero_of_ge_heatFront`.
- Erratum 3: `erratum3_appendixA_lhs_mismatch`, `erratum3_appendixA_lhs_counterexample`,
  `erratum3_appendixA_exponent_mismatch`, `erratum3_appendixA_exponent_counterexample`.
-/

namespace Papers.arxiv_2411_14891

public section

/-! ### 1. Similarity Coordinate and Ansatz Derivatives -/

/-- Positivity of the similarity coordinate `\xi(x, t)` for `x > 0`, `t > 0`, and physical `m`. -/
theorem simCoord_pos {m : MaterialModel} (hm : m.IsPhysical) (omega delta : ℝ) {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) : 0 < m.simCoord omega delta x t := by
  rw [MaterialModel.simCoord_def]
  exact div_pos hx (mul_pos (Real.rpow_pos_of_pos ht _) (MaterialModel.simScale_pos hm omega))

/-- Spatial derivative of the similarity coordinate `\partial \xi / \partial x`. -/
theorem simCoord_hasDerivAt_x (m : MaterialModel) (omega delta x t : ℝ) :
    HasDerivAt (fun z ↦ m.simCoord omega delta z t) (1 / (t ^ delta * m.simScale omega)) x := by
  simp_rw [MaterialModel.simCoord_def]
  simpa using (hasDerivAt_id x).div_const (t ^ delta * m.simScale omega)

/-- Spatial derivative of `\xi` written as `\xi / x` (`manuscript.tex:1965`) for `x ≠ 0`. -/
theorem simCoord_hasDerivAt_x_div (m : MaterialModel) (omega delta : ℝ) {x : ℝ} (hx : x ≠ 0)
    (t : ℝ) :
    HasDerivAt (fun z ↦ m.simCoord omega delta z t) (m.simCoord omega delta x t / x) x := by
  refine (simCoord_hasDerivAt_x m omega delta x t).congr_deriv ?_
  rw [MaterialModel.simCoord_def]; field_simp [hx]

/-- Temporal derivative `\partial \xi / \partial t = -\delta \xi / t` (`manuscript.tex:1971`). -/
theorem simCoord_hasDerivAt_t (m : MaterialModel) (omega delta x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ m.simCoord omega delta x s)
      (-(delta * m.simCoord omega delta x t / t)) t := by
  have heq : (fun s ↦ m.simCoord omega delta x s) =ᶠ[nhds t]
      fun s ↦ (x / m.simScale omega) * s ^ (-delta) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [MaterialModel.simCoord_def, Real.rpow_neg hs.le]; ring
  have hpow : HasDerivAt (fun s ↦ (x / m.simScale omega) * s ^ (-delta))
      ((x / m.simScale omega) * (1 * (-delta) * t ^ (-delta - 1))) t :=
    ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).const_mul _
  refine (hpow.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg ht.le, Real.rpow_neg_one,
    MaterialModel.simCoord_def]; ring

/-- Temporal derivative of the radiation self-similar ansatz (Eq. `(A11)`,
`manuscript.tex:1974`). -/
theorem radSimAnsatz_hasDerivAt_t (m : MaterialModel) (tau omega delta : ℝ) {f : ℝ → ℝ}
    {f'xi x t : ℝ} (ht : 0 < t) (hf : HasDerivAt f f'xi (m.simCoord omega delta x t)) :
    HasDerivAt (fun s ↦ m.radSimAnsatz tau omega delta f x s)
      (m.E0 * t ^ (4 * tau - 1) * (4 * tau * f (m.simCoord omega delta x t) -
        delta * m.simCoord omega delta x t * f'xi)) t := by
  rw [show (fun s ↦ m.radSimAnsatz tau omega delta f x s) =
      fun s ↦ m.E0 * (s ^ (4 * tau) * f (m.simCoord omega delta x s)) from
    funext fun s ↦ by rw [MaterialModel.radSimAnsatz_def, mul_assoc]]
  have htpow : HasDerivAt (fun s ↦ s ^ (4 * tau)) (4 * tau * t ^ (4 * tau - 1)) t :=
    ((hasDerivAt_id t).rpow_const (Or.inl ht.ne')).congr_deriv (by dsimp; ring)
  refine ((htpow.mul (hf.comp t (simCoord_hasDerivAt_t m omega delta x ht))).const_mul
    m.E0).congr_deriv ?_
  rw [show t ^ (4 * tau - 1) = t ^ (4 * tau) / t by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one, div_eq_mul_inv]]; dsimp; ring

/-- Temporal derivative of the material energy proxy self-similar ansatz. -/
theorem matSimAnsatz_hasDerivAt_t (m : MaterialModel) (tau omega delta : ℝ) {g : ℝ → ℝ}
    {g'xi x t : ℝ} (ht : 0 < t) (hg : HasDerivAt g g'xi (m.simCoord omega delta x t)) :
    HasDerivAt (fun s ↦ m.matSimAnsatz tau omega delta g x s)
      (m.E0 * t ^ (4 * tau - 1) * (4 * tau * g (m.simCoord omega delta x t) -
        delta * m.simCoord omega delta x t * g'xi)) t := by
  simp_rw [MaterialModel.matSimAnsatz_def, ← MaterialModel.radSimAnsatz_def]
  exact radSimAnsatz_hasDerivAt_t m tau omega delta ht hg

/-- Spatial derivative of the radiation self-similar ansatz `\partial E / \partial x`. -/
theorem radSimAnsatz_hasDerivAt_x (m : MaterialModel) (tau omega delta : ℝ) {f : ℝ → ℝ}
    {f'xi x t : ℝ} (hf : HasDerivAt f f'xi (m.simCoord omega delta x t)) :
    HasDerivAt (fun z ↦ m.radSimAnsatz tau omega delta f z t)
      (m.E0 * t ^ (4 * tau) / (t ^ delta * m.simScale omega) * f'xi) x := by
  simp_rw [MaterialModel.radSimAnsatz_def]
  exact ((hf.comp x (simCoord_hasDerivAt_x m omega delta x t)).const_mul
    (m.E0 * t ^ (4 * tau))).congr_deriv (by ring)

/-- Spatial derivative of the material energy self-similar ansatz `\partial U / \partial x`. -/
theorem matSimAnsatz_hasDerivAt_x (m : MaterialModel) (tau omega delta : ℝ) {g : ℝ → ℝ}
    {g'xi x t : ℝ} (hg : HasDerivAt g g'xi (m.simCoord omega delta x t)) :
    HasDerivAt (fun z ↦ m.matSimAnsatz tau omega delta g z t)
      (m.E0 * t ^ (4 * tau) / (t ^ delta * m.simScale omega) * g'xi) x := by
  simp_rw [MaterialModel.matSimAnsatz_def, ← MaterialModel.radSimAnsatz_def]
  exact radSimAnsatz_hasDerivAt_x m tau omega delta hg

/-! ### 2. Spatial Flux Chain Rule and Algebraic Scaling Identities -/

/-- Spatial chain rule for the closed-form radiation diffusion flux (Eq. `(A10)`,
`manuscript.tex:1968-1970`) applied to a self-similar ansatz. -/
theorem closedFlux_hasDerivAt_x {m : MaterialModel} (hm : m.IsPhysical) (tau omega delta : ℝ)
    {f' g : ℝ → ℝ} {Ex : ℝ → ℝ → ℝ} {f'' g' x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hg_pos : 0 < g (m.simCoord omega delta x t))
    (hf' : HasDerivAt f' f'' (m.simCoord omega delta x t))
    (hg : HasDerivAt g g' (m.simCoord omega delta x t))
    (hEx : ∀ᶠ y in nhds x, Ex y t =
      m.E0 * t ^ (4 * tau) / (t ^ delta * m.simScale omega) *
        f' (m.simCoord omega delta y t)) :
    let xi := m.simCoord omega delta x t
    let L := t ^ delta * m.simScale omega
    let C := (m.E0 * t ^ (4 * tau)) ^ (m.alpha / 4 + 1) * L ^ (omega * (1 + m.lam) - 2)
    HasDerivAt
      (fun y ↦ y ^ (omega * (1 + m.lam)) *
        (m.matSimAnsatz tau omega delta g y t) ^ (m.alpha / 4) * Ex y t)
      (C * xi ^ (omega * (1 + m.lam)) *
        ((1 / xi) * omega * (m.lam + 1) * (g xi) ^ (m.alpha / 4) * f' xi +
          (g xi) ^ (m.alpha / 4 - 1) * ((m.alpha / 4) * f' xi * g' + g xi * f'')))
      x := by
  intro xi L C
  have hA := mul_pos (MaterialModel.E0_pos hm) (Real.rpow_pos_of_pos ht (4 * tau))
  have hL : 0 < L := mul_pos (Real.rpow_pos_of_pos ht _) (MaterialModel.simScale_pos hm omega)
  have hxi : 0 < xi := simCoord_pos hm omega delta hx ht
  have hxd := simCoord_hasDerivAt_x m omega delta x t
  have hg_c : HasDerivAt (fun y ↦ g (m.simCoord omega delta y t)) (g' * (1 / L)) x :=
    hg.comp x hxd
  let K0 : ℝ := (m.E0 * t ^ (4 * tau)) ^ (m.alpha / 4) * (m.E0 * t ^ (4 * tau) / L)
  have heq :
      (fun y ↦ y ^ (omega * (1 + m.lam)) *
        (m.matSimAnsatz tau omega delta g y t) ^ (m.alpha / 4) * Ex y t) =ᶠ[nhds x]
        fun y ↦ K0 * (y ^ (omega * (1 + m.lam)) *
          ((g (m.simCoord omega delta y t)) ^ (m.alpha / 4) *
            f' (m.simCoord omega delta y t))) := by
    filter_upwards [hg_c.continuousAt.eventually (lt_mem_nhds hg_pos), hEx] with y hy hExy
    rw [MaterialModel.matSimAnsatz_def, Real.mul_rpow hA.le hy.le, hExy]; dsimp [K0]; ring
  have hprod := (((hasDerivAt_id x).rpow_const (p := omega * (1 + m.lam))
    (Or.inl hx.ne')).mul ((hg_c.rpow_const (p := m.alpha / 4) (Or.inl hg_pos.ne')).mul
      (hf'.comp x hxd))).const_mul K0
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  have hx_xiL : x = xi * L := by
    dsimp [xi, L]; rw [MaterialModel.simCoord_def]
    field_simp [(Real.rpow_pos_of_pos ht _).ne', (MaterialModel.simScale_pos hm omega).ne']
  have hx_p : x ^ (omega * (1 + m.lam)) =
      xi ^ (omega * (1 + m.lam)) * L ^ (omega * (1 + m.lam)) := by
    rw [hx_xiL, Real.mul_rpow hxi.le hL.le]
  have hx_pm1 : x ^ (omega * (1 + m.lam) - 1) =
      xi ^ (omega * (1 + m.lam)) * L ^ (omega * (1 + m.lam)) * (1 / (xi * L)) := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one, hx_p, hx_xiL]; ring
  have hg_split : (g xi) ^ (m.alpha / 4) = (g xi) ^ (m.alpha / 4 - 1) * g xi := by
    conv_lhs => rw [show m.alpha / 4 = (m.alpha / 4 - 1) + 1 by ring]
    rw [Real.rpow_add hg_pos, Real.rpow_one]
  have hKC : K0 * L ^ (omega * (1 + m.lam)) * (1 / L) = C := by
    dsimp [K0, C]
    rw [Real.rpow_add hA, Real.rpow_one, sub_eq_add_neg, Real.rpow_add hL,
      show (-2 : ℝ) = -1 + -1 by ring, Real.rpow_add hL, Real.rpow_neg_one]; field_simp [hL.ne']
  simp only [Pi.mul_apply, Function.comp_apply, id_eq]
  rw [show t ^ delta * m.simScale omega = L from rfl,
    show m.simCoord omega delta x t = xi from rfl, ← hKC, hx_pm1, hx_p, hg_split]
  field_simp [hxi.ne', hL.ne']; ring

/-- Non-vanishing of `1 + m.alpha * tau` for a physical model solving `RadCompatibilityCond`
with `2 - omega * (1 + m.lam) ≠ 0`. -/
theorem one_add_alpha_mul_tau_ne_zero {m : MaterialModel} (hm : m.IsPhysical) {omega tau : ℝ}
    (h57 : RadCompatibilityCond m omega tau) (hnd : 2 - omega * (1 + m.lam) ≠ 0) :
    1 + m.alpha * tau ≠ 0 := by
  intro hs; rw [radCompatibilityCond_iff, hs, mul_zero] at h57
  have htau_neg : tau < 0 := by
    by_contra hge; have := mul_nonneg hm.alpha_nonneg (not_lt.mp hge); linarith
  have hle := mul_nonpos_of_nonneg_of_nonpos hm.alpha'_nonneg htau_neg.le
  rcases mul_eq_zero.mp h57.symm with h0 | h0 <;> [linarith; exact hnd h0]

private lemma simTerm_factor {m : MaterialModel} (hm : m.IsPhysical) {x t gxi r k s C diff : ℝ}
    (hx : 0 < x) (ht : 0 < t) (hg : 0 < gxi)
    (hr : r / (2 - m.omega * (1 + m.lam)) = k / (m.alpha * m.tau + 1))
    (hdel : m.delta * r = k) (ht_exp : k + 4 * m.tau * s + 4 * m.tau = 4 * m.tau - 1) :
    C * x ^ r * (m.E0 * t ^ (4 * m.tau) * gxi) ^ s * (m.E0 * t ^ (4 * m.tau) * diff) =
      m.E0 * t ^ (4 * m.tau - 1) *
        (m.E0 ^ ((m.alpha / 4) * (k / (m.alpha * m.tau + 1)) + s) *
          m.diffCoeffK ^ (k / (m.alpha * m.tau + 1)) * C) *
        (m.simCoord m.omega m.delta x t) ^ r * gxi ^ s * diff := by
  have hE0 := MaterialModel.E0_pos hm; have hK := MaterialModel.diffCoeffK_pos hm
  have hxi := simCoord_pos hm m.omega m.delta hx ht
  have ht_p := Real.rpow_pos_of_pos ht m.delta; have hS_p := MaterialModel.simScale_pos hm m.omega
  set q : ℝ := k / (m.alpha * m.tau + 1)
  have hS : m.simScale m.omega ^ r = m.diffCoeffK ^ q * m.E0 ^ (m.alpha / 4 * q) := by
    rw [MaterialModel.simScale_def, ← Real.rpow_mul (mul_pos hK (Real.rpow_pos_of_pos hE0 _)).le,
      one_div_mul_eq_div, hr, Real.mul_rpow hK.le (Real.rpow_pos_of_pos hE0 _).le,
      ← Real.rpow_mul hE0.le]
  have hx_eq : x = m.simCoord m.omega m.delta x t * (t ^ m.delta * m.simScale m.omega) := by
    rw [MaterialModel.simCoord_def]; field_simp [ht_p.ne', hS_p.ne']
  have hx_pow : x ^ r = (m.simCoord m.omega m.delta x t) ^ r * t ^ k *
      m.diffCoeffK ^ q * m.E0 ^ (m.alpha / 4 * q) := by
    conv_lhs => rw [hx_eq]
    rw [Real.mul_rpow hxi.le (mul_pos ht_p hS_p).le, Real.mul_rpow ht_p.le hS_p.le,
      ← Real.rpow_mul ht.le, hdel, hS]; ring
  have hU_pow : (m.E0 * t ^ (4 * m.tau) * gxi) ^ s =
      m.E0 ^ s * t ^ (4 * m.tau * s) * gxi ^ s := by
    rw [Real.mul_rpow (mul_pos hE0 (Real.rpow_pos_of_pos ht _)).le hg.le,
      Real.mul_rpow hE0.le (Real.rpow_pos_of_pos ht _).le, ← Real.rpow_mul ht.le]
  rw [hx_pow, hU_pow,
    show C * ((m.simCoord m.omega m.delta x t) ^ r * t ^ k * m.diffCoeffK ^ q *
          m.E0 ^ (m.alpha / 4 * q)) * (m.E0 ^ s * t ^ (4 * m.tau * s) * gxi ^ s) *
          (m.E0 * t ^ (4 * m.tau) * diff) =
        m.E0 * (t ^ k * t ^ (4 * m.tau * s) * t ^ (4 * m.tau)) *
          ((m.E0 ^ (m.alpha / 4 * q) * m.E0 ^ s) * m.diffCoeffK ^ q * C) *
          (m.simCoord m.omega m.delta x t) ^ r * gxi ^ s * diff by ring,
    ← Real.rpow_add hE0, ← Real.rpow_add ht, ← Real.rpow_add ht, ht_exp]

/-- Diffusion flux prefactor identity (`manuscript.tex:1979`): multiplying `K` by the self-similar
scaling factor reduces to `E_0 t^{4\tau - 1}`. -/
theorem diffusionPrefactor_eq {m : MaterialModel} (hm : m.IsPhysical) (omega tau : ℝ) {t : ℝ}
    (ht : 0 < t) (hnd : 2 - omega * (1 + m.lam) ≠ 0) :
    let delta := (1 + m.alpha * tau) / (2 - omega * (1 + m.lam))
    let L := t ^ delta * m.simScale omega
    m.diffCoeffK * ((m.E0 * t ^ (4 * tau)) ^ (m.alpha / 4 + 1) * L ^ (omega * (1 + m.lam) - 2)) =
      m.E0 * t ^ (4 * tau - 1) := by
  intro delta L
  have hE0 := MaterialModel.E0_pos hm; have hK := MaterialModel.diffCoeffK_pos hm
  let d : ℝ := 2 - omega * (1 + m.lam)
  have hL_pow : L ^ (omega * (1 + m.lam) - 2) =
      t ^ (-(1 + m.alpha * tau)) * (m.diffCoeffK * m.E0 ^ (m.alpha / 4))⁻¹ := by
    dsimp [L]
    rw [show omega * (1 + m.lam) - 2 = -d by dsimp [d]; ring,
      Real.mul_rpow (Real.rpow_pos_of_pos ht _).le (MaterialModel.simScale_pos hm _).le,
      ← Real.rpow_mul ht.le, show delta * -d = -(1 + m.alpha * tau) by
        dsimp [delta, d]; field_simp [hnd],
      MaterialModel.simScale_def, ← Real.rpow_mul (mul_pos hK (Real.rpow_pos_of_pos hE0 _)).le,
      show (1 / d) * -d = -1 by dsimp [d]; field_simp [hnd], Real.rpow_neg_one]
  have hE0_pow : (m.E0 * t ^ (4 * tau)) ^ (m.alpha / 4 + 1) =
      (m.E0 * m.E0 ^ (m.alpha / 4)) * t ^ (4 * tau * (m.alpha / 4 + 1)) := by
    rw [Real.mul_rpow hE0.le (Real.rpow_pos_of_pos ht _).le, ← Real.rpow_mul ht.le,
      Real.rpow_add hE0, Real.rpow_one]; ring
  rw [hE0_pow, hL_pow, show m.diffCoeffK * (m.E0 * m.E0 ^ (m.alpha / 4) *
      t ^ (4 * tau * (m.alpha / 4 + 1)) * (t ^ (-(1 + m.alpha * tau)) *
        (m.diffCoeffK * m.E0 ^ (m.alpha / 4))⁻¹)) = (m.diffCoeffK * m.E0 ^ (m.alpha / 4) *
      (m.diffCoeffK * m.E0 ^ (m.alpha / 4))⁻¹) * m.E0 * (t ^ (4 * tau * (m.alpha / 4 + 1)) *
      t ^ (-(1 + m.alpha * tau))) by ring, mul_inv_cancel₀ (mul_ne_zero hK.ne'
      (Real.rpow_pos_of_pos hE0 _).ne'), one_mul, ← Real.rpow_add ht,
    show 4 * tau * (m.alpha / 4 + 1) + -(1 + m.alpha * tau) = 4 * tau - 1 by ring]

/-- Absorption coupling reduction (`manuscript.tex:1981-1990`) for closed-form Eq. `(12)`. -/
theorem absorptionTerm_eq {m : MaterialModel} (hm : m.IsPhysical) (hτ : m.tauDenom ≠ 0)
    (hω : m.omegaDenom ≠ 0) (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) {x t fxi gxi : ℝ}
    (hx : 0 < x) (ht : 0 < t) (hg : 0 < gxi) :
    let xi := m.simCoord m.omega m.delta x t
    let E := m.E0 * t ^ (4 * m.tau) * fxi
    let U := m.E0 * t ^ (4 * m.tau) * gxi
    m.absCoeffM * x ^ (-(m.omega * (1 + m.lam'))) * U ^ (-(m.alpha' / 4)) * (U - E) =
      -(m.E0 * t ^ (4 * m.tau - 1) * m.dimA * xi ^ (-(m.omega * (1 + m.lam'))) *
        gxi ^ (-(m.alpha' / 4)) * (fxi - gxi)) := by
  intro xi E U
  obtain ⟨h57, _⟩ := compatibility_of_tau_omega hτ hω
  have hs' : m.alpha * m.tau + 1 ≠ 0 := by
    rw [add_comm]; exact one_add_alpha_mul_tau_ne_zero hm h57 hnd
  have hr : -(m.omega * (1 + m.lam')) / (2 - m.omega * (1 + m.lam)) =
      (m.alpha' * m.tau - 1) / (m.alpha * m.tau + 1) := by
    rw [div_eq_div_iff hnd hs']
    linear_combination -(radCompatibilityCond_iff m m.omega m.tau).mp h57
  have hdel : m.delta * -(m.omega * (1 + m.lam')) = m.alpha' * m.tau - 1 := by
    rw [MaterialModel.delta_def, add_comm m.lam 1, div_mul_eq_mul_div, mul_div_assoc, hr]
    field_simp [hs']; ring
  rw [show U - E = m.E0 * t ^ (4 * m.tau) * -(fxi - gxi) by dsimp [E, U]; ring,
    simTerm_factor hm (s := -(m.alpha' / 4)) (C := m.absCoeffM) (diff := -(fxi - gxi))
      hx ht hg hr hdel (by ring),
    show (m.alpha / 4) * ((m.alpha' * m.tau - 1) / (m.alpha * m.tau + 1)) + (-(m.alpha' / 4)) =
      -(m.alpha + m.alpha') / (4 * (m.alpha * m.tau + 1)) by field_simp [hs']; ring,
    ← MaterialModel.dimA_def]; ring

/-- Material coupling reduction (`manuscript.tex:1997-2009`) for repaired Eq. `(13)`. -/
theorem materialTerm_eq {m : MaterialModel} (hm : m.IsPhysical) (hτ : m.tauDenom ≠ 0)
    (hω : m.omegaDenom ≠ 0) (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) {x t fxi gxi : ℝ}
    (hx : 0 < x) (ht : 0 < t) (hg : 0 < gxi) :
    let xi := m.simCoord m.omega m.delta x t
    let E := m.E0 * t ^ (4 * m.tau) * fxi
    let U := m.E0 * t ^ (4 * m.tau) * gxi
    m.matCoeffP * x ^ (-(m.omega * (m.lam' + m.mu))) *
        U ^ (1 - (m.alpha' + m.beta) / 4) * (E - U) =
      m.E0 * t ^ (4 * m.tau - 1) * m.dimB * xi ^ (-(m.omega * (m.lam' + m.mu))) *
        gxi ^ (1 - (m.alpha' + m.beta) / 4) * (fxi - gxi) := by
  intro xi E U
  obtain ⟨h57, h61⟩ := compatibility_of_tau_omega hτ hω
  have hs' : m.alpha * m.tau + 1 ≠ 0 := by
    rw [add_comm]; exact one_add_alpha_mul_tau_ne_zero hm h57 hnd
  have hr : -(m.omega * (m.lam' + m.mu)) / (2 - m.omega * (1 + m.lam)) =
      ((m.alpha' + m.beta - 4) * m.tau - 1) / (m.alpha * m.tau + 1) := by
    rw [div_eq_div_iff hnd hs']
    linear_combination (matCompatibilityCond_iff m m.omega m.tau).mp h61
  have hdel : m.delta * -(m.omega * (m.lam' + m.mu)) = (m.alpha' + m.beta - 4) * m.tau - 1 := by
    rw [MaterialModel.delta_def, add_comm m.lam 1, div_mul_eq_mul_div, mul_div_assoc, hr]
    field_simp [hs']; ring
  rw [show E - U = m.E0 * t ^ (4 * m.tau) * (fxi - gxi) by dsimp [E, U]; ring,
    simTerm_factor hm (s := 1 - (m.alpha' + m.beta) / 4) (C := m.matCoeffP) (diff := fxi - gxi)
      hx ht hg hr hdel (by ring),
    show (m.alpha / 4) * (((m.alpha' + m.beta - 4) * m.tau - 1) / (m.alpha * m.tau + 1)) +
        (1 - (m.alpha' + m.beta) / 4) =
      (4 - m.beta - m.alpha - m.alpha') / (4 * (m.alpha * m.tau + 1)) by field_simp [hs']; ring,
    ← MaterialModel.dimB_def]

/-! ### 3. Main PDE-to-Similarity-ODE Equivalence Theorems -/

/-- Pointwise equivalence between closed-form Eqs. `(12)`–`(13)` and similarity ODEs
`(27)`–`(28)` (`manuscript.tex:477-490, 1960-2011`). -/
theorem selfSimilar_closedPDE_iff_simODE {m : MaterialModel} (hm : m.IsPhysical)
    (hτ : m.tauDenom ≠ 0) (hω : m.omegaDenom ≠ 0) (hnd : 2 - m.omega * (1 + m.lam) ≠ 0)
    {f f' g : ℝ → ℝ} {f'' g' x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hg_pos : 0 < g (m.simCoord m.omega m.delta x t))
    (hf : HasDerivAt f (f' (m.simCoord m.omega m.delta x t)) (m.simCoord m.omega m.delta x t))
    (hf' : HasDerivAt f' f'' (m.simCoord m.omega m.delta x t))
    (hg : HasDerivAt g g' (m.simCoord m.omega m.delta x t)) :
    let xi := m.simCoord m.omega m.delta x t
    let L := t ^ m.delta * m.simScale m.omega
    let C := (m.E0 * t ^ (4 * m.tau)) ^ (m.alpha / 4 + 1) * L ^ (m.omega * (1 + m.lam) - 2)
    let E := m.radSimAnsatz m.tau m.omega m.delta f
    let U := m.matSimAnsatz m.tau m.omega m.delta g
    let Ex := fun y s ↦ m.E0 * s ^ (4 * m.tau) / (s ^ m.delta * m.simScale m.omega) *
      f' (m.simCoord m.omega m.delta y s)
    let Et := m.E0 * t ^ (4 * m.tau - 1) * (4 * m.tau * f xi - m.delta * xi * f' xi)
    let Fx := C * xi ^ (m.omega * (1 + m.lam)) *
      ((1 / xi) * m.omega * (m.lam + 1) * (g xi) ^ (m.alpha / 4) * f' xi +
        (g xi) ^ (m.alpha / 4 - 1) * ((m.alpha / 4) * f' xi * g' + g xi * f''))
    let Ut := m.E0 * t ^ (4 * m.tau - 1) * (4 * m.tau * g xi - m.delta * xi * g')
    SatisfiesClosedPDEAt m m.omega E U Ex Et Fx Ut x t ↔
      SatisfiesSimODEAt m m.tau m.omega m.delta m.dimA m.dimB f f' g f'' g' xi := by
  intro xi L C E U Ex Et Fx Ut
  have hpre : 0 < m.E0 * t ^ (4 * m.tau - 1) :=
    mul_pos (MaterialModel.E0_pos hm) (Real.rpow_pos_of_pos ht _)
  have hpref := diffusionPrefactor_eq hm m.omega m.tau ht hnd
  dsimp only at hpref; rw [add_comm 1 m.lam, ← MaterialModel.delta_def, add_comm m.lam 1] at hpref
  have hKFx : m.diffCoeffK * Fx = m.E0 * t ^ (4 * m.tau - 1) * (xi ^ (m.omega * (1 + m.lam)) *
      ((1 / xi) * m.omega * (m.lam + 1) * (g xi) ^ (m.alpha / 4) * f' xi +
        (g xi) ^ (m.alpha / 4 - 1) * ((m.alpha / 4) * f' xi * g' + g xi * f''))) := by
    dsimp [Fx, C, L]; rw [← mul_assoc m.diffCoeffK, ← mul_assoc m.diffCoeffK, hpref]; ring
  have habs := absorptionTerm_eq hm hτ hω hnd hx ht hg_pos (fxi := f xi)
  have hmat := materialTerm_eq hm hτ hω hnd hx ht hg_pos (fxi := f xi)
  have hFx_d := closedFlux_hasDerivAt_x hm m.tau m.omega m.delta (Ex := Ex) hx ht hg_pos hf' hg
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [satisfiesClosedPDEAt_iff, satisfiesSimODEAt_iff]
  constructor
  · rintro ⟨_, _, _, _, hE_eq, hU_eq⟩; refine ⟨hf, hf', hg, ?_, ?_⟩
    · apply mul_left_cancel₀ hpre.ne'; dsimp [E, U, Et] at hE_eq
      rw [MaterialModel.radSimAnsatz_def, MaterialModel.matSimAnsatz_def, habs, hKFx] at hE_eq
      linear_combination hE_eq
    · apply mul_left_cancel₀ hpre.ne'; dsimp [E, U, Ut] at hU_eq
      rw [MaterialModel.radSimAnsatz_def, MaterialModel.matSimAnsatz_def, hmat] at hU_eq
      linear_combination hU_eq
  · rintro ⟨_, _, _, hODE1, hODE2⟩
    refine ⟨radSimAnsatz_hasDerivAt_t m m.tau m.omega m.delta ht hf,
      radSimAnsatz_hasDerivAt_x m m.tau m.omega m.delta hf, hFx_d,
      matSimAnsatz_hasDerivAt_t m m.tau m.omega m.delta ht hg, ?_, ?_⟩
    · dsimp [E, U, Et]; rw [MaterialModel.radSimAnsatz_def, MaterialModel.matSimAnsatz_def, habs,
        hKFx]; linear_combination (m.E0 * t ^ (4 * m.tau - 1)) * hODE1
    · dsimp [E, U, Ut]; rw [MaterialModel.radSimAnsatz_def, MaterialModel.matSimAnsatz_def, hmat]
      linear_combination (m.E0 * t ^ (4 * m.tau - 1)) * hODE2

/-- Pointwise equivalence between physical two-temperature PDEs `(1)`–`(4)` and similarity ODEs
`(27)`–`(28)` for `0 < m.beta`. -/
theorem selfSimilar_physicalPDE_iff_simODE {m : MaterialModel} (hm : m.IsPhysical)
    (hbeta : 0 < m.beta) (hτ : m.tauDenom ≠ 0) (hω : m.omegaDenom ≠ 0)
    (hnd : 2 - m.omega * (1 + m.lam) ≠ 0) {f f' g : ℝ → ℝ} {f'' g' x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) (hg_pos : 0 < g (m.simCoord m.omega m.delta x t))
    (hf : HasDerivAt f (f' (m.simCoord m.omega m.delta x t)) (m.simCoord m.omega m.delta x t))
    (hf' : HasDerivAt f' f'' (m.simCoord m.omega m.delta x t))
    (hg : HasDerivAt g g' (m.simCoord m.omega m.delta x t)) :
    let xi := m.simCoord m.omega m.delta x t
    let E := m.radSimAnsatz m.tau m.omega m.delta f
    let U := m.matSimAnsatz m.tau m.omega m.delta g
    let Ex := fun y s ↦ m.E0 * s ^ (4 * m.tau) / (s ^ m.delta * m.simScale m.omega) *
      f' (m.simCoord m.omega m.delta y s)
    let Et := m.E0 * t ^ (4 * m.tau - 1) * (4 * m.tau * f xi - m.delta * xi * f' xi)
    let Fx := -(m.E0 * t ^ (4 * m.tau - 1) * xi ^ (m.omega * (1 + m.lam)) *
      ((1 / xi) * m.omega * (m.lam + 1) * (g xi) ^ (m.alpha / 4) * f' xi +
        (g xi) ^ (m.alpha / 4 - 1) * ((m.alpha / 4) * f' xi * g' + g xi * f'')))
    let Ut := m.E0 * t ^ (4 * m.tau - 1) * (4 * m.tau * g xi - m.delta * xi * g')
    let ut := ((m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
      x ^ (-(m.omega * (1 - m.mu))) * (U x t) ^ (m.beta / 4 - 1)) * Ut
    SatisfiesPhysicalPDEAt m m.omega E U Ex Et Fx ut x t ↔
      SatisfiesSimODEAt m m.tau m.omega m.delta m.dimA m.dimB f f' g f'' g' xi := by
  intro xi E U Ex Et Fx Ut ut
  have hU_pos : 0 < U x t := by
    dsimp [U]; rw [MaterialModel.matSimAnsatz_def]
    exact mul_pos (mul_pos (MaterialModel.E0_pos hm) (Real.rpow_pos_of_pos ht _)) hg_pos
  rw [satisfiesPhysicalPDEAt_iff_closed hm hbeta m.omega hx
    ((matSimAnsatz_hasDerivAt_t m m.tau m.omega m.delta ht hg).continuousAt.eventually
      (lt_mem_nhds hU_pos))
    ((matSimAnsatz_hasDerivAt_x m m.tau m.omega m.delta hg).continuousAt.eventually
      (lt_mem_nhds hU_pos))]
  have hpref := diffusionPrefactor_eq hm m.omega m.tau ht hnd
  dsimp only at hpref; rw [add_comm 1 m.lam, ← MaterialModel.delta_def, add_comm m.lam 1] at hpref
  let L := t ^ m.delta * m.simScale m.omega
  let C := (m.E0 * t ^ (4 * m.tau)) ^ (m.alpha / 4 + 1) * L ^ (m.omega * (1 + m.lam) - 2)
  have hFx_eq : -(Fx / m.diffCoeffK) = C * xi ^ (m.omega * (1 + m.lam)) *
      ((1 / xi) * m.omega * (m.lam + 1) * (g xi) ^ (m.alpha / 4) * f' xi +
        (g xi) ^ (m.alpha / 4 - 1) * ((m.alpha / 4) * f' xi * g' + g xi * f'')) := by
    dsimp [Fx, C, L]; rw [← hpref]; field_simp [(MaterialModel.diffCoeffK_pos hm).ne']
  have hpre_ne : (m.beta / 4) * m.Fmat * m.a ^ (-(m.beta / 4)) * m.rho0 ^ (1 - m.mu) *
      x ^ (-(m.omega * (1 - m.mu))) * (U x t) ^ (m.beta / 4 - 1) ≠ 0 := by
    have := hm.Fmat_pos; have := hm.a_pos; have := hm.rho0_pos; positivity
  rw [hFx_eq]; dsimp [ut]; rw [mul_div_cancel_left₀ Ut hpre_ne]
  exact selfSimilar_closedPDE_iff_simODE hm hτ hω hnd hx ht hg_pos hf hf' hg

/-! ### 4. Boundary Condition, Temperature Profiles, and Heat Front -/

/-- Evaluating `radSimAnsatz` at `x = 0` with `f 0 = 1` recovers the surface boundary energy
density `E_0 t^{4\tau}` (Eqs. `(8)`, `(29)`). -/
theorem radSimAnsatz_zero_eq_boundary (m : MaterialModel) (tau omega delta : ℝ) {f : ℝ → ℝ}
    (hf0 : f 0 = 1) (t : ℝ) :
    m.radSimAnsatz tau omega delta f 0 t = m.boundaryEnergy tau t := by
  rw [MaterialModel.radSimAnsatz_def, MaterialModel.simCoord_def, zero_div, hf0, mul_one,
    MaterialModel.boundaryEnergy_def]

/-- Bidirectional boundary characterization at `x = 0`, `0 < t`: `radSimAnsatz` agrees with
`boundaryEnergy` iff `f 0 = 1`. -/
theorem radSimAnsatz_zero_eq_boundary_iff {m : MaterialModel} (hm : m.IsPhysical)
    (tau omega delta : ℝ) {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    m.radSimAnsatz tau omega delta f 0 t = m.boundaryEnergy tau t ↔ f 0 = 1 := by
  rw [MaterialModel.radSimAnsatz_def, MaterialModel.simCoord_def, zero_div,
    MaterialModel.boundaryEnergy_def]
  have hne := (mul_pos (MaterialModel.E0_pos hm) (Real.rpow_pos_of_pos ht (4 * tau))).ne'
  exact ⟨fun h ↦ mul_left_cancel₀ hne (by simpa [mul_one] using h), fun h ↦ by rw [h, mul_one]⟩

/-- Self-similar radiation temperature profile `T_r(x, t) = T_0 t^\tau f(\xi)^{1/4}`
(Eq. `(25)`, `manuscript.tex:469`). -/
theorem tempOfEnergy_radSimAnsatz {m : MaterialModel} (hm : m.IsPhysical) (tau omega delta : ℝ)
    {f : ℝ → ℝ} {x t : ℝ} (ht : 0 < t) (hf : 0 ≤ f (m.simCoord omega delta x t)) :
    m.tempOfEnergy (m.radSimAnsatz tau omega delta f x t) =
      m.surfaceTemp tau t * (f (m.simCoord omega delta x t)) ^ ((1 : ℝ) / 4) := by
  rw [MaterialModel.tempOfEnergy_def, MaterialModel.radSimAnsatz_def, MaterialModel.E0_def,
    MaterialModel.surfaceTemp_def, mul_assoc m.a, mul_assoc m.a,
    mul_div_cancel_left₀ _ hm.a_pos.ne', Real.mul_rpow (mul_nonneg (pow_nonneg hm.T0_pos.le 4)
      (Real.rpow_nonneg ht.le _)) hf, Real.mul_rpow (pow_nonneg hm.T0_pos.le 4)
      (Real.rpow_nonneg ht.le _), ← Real.rpow_natCast, ← Real.rpow_mul hm.T0_pos.le,
    ← Real.rpow_mul ht.le, show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one,
    show 4 * tau * ((1 : ℝ) / 4) = tau by ring]

/-- Self-similar material temperature profile `T(x, t) = T_0 t^\tau g(\xi)^{1/4}`
(Eq. `(26)`, `manuscript.tex:472`). -/
theorem tempOfEnergy_matSimAnsatz {m : MaterialModel} (hm : m.IsPhysical) (tau omega delta : ℝ)
    {g : ℝ → ℝ} {x t : ℝ} (ht : 0 < t) (hg : 0 ≤ g (m.simCoord omega delta x t)) :
    m.tempOfEnergy (m.matSimAnsatz tau omega delta g x t) =
      m.surfaceTemp tau t * (g (m.simCoord omega delta x t)) ^ ((1 : ℝ) / 4) := by
  rw [MaterialModel.matSimAnsatz_def, ← MaterialModel.radSimAnsatz_def]
  exact tempOfEnergy_radSimAnsatz hm tau omega delta ht hg

/-- Similarity coordinate evaluated at the heat front `x_F(t)` equals `\xi_0` (Eq. `(30)`,
`manuscript.tex:509`). -/
theorem simCoord_heatFrontPos {m : MaterialModel} (hm : m.IsPhysical)
    (omega delta xi0 : ℝ) {t : ℝ} (ht : 0 < t) :
    m.simCoord omega delta (m.heatFrontPos omega delta xi0 t) t = xi0 := by
  rw [MaterialModel.simCoord_def, MaterialModel.heatFrontPos_def, mul_assoc]
  exact mul_div_cancel_right₀ xi0
    (mul_pos (Real.rpow_pos_of_pos ht _) (MaterialModel.simScale_pos hm omega)).ne'

/-- Equivalence between `x_F(t) ≤ x` and `\xi_0 ≤ \xi(x, t)` for `0 < t` and physical `m`. -/
theorem heatFrontPos_le_iff_le_simCoord {m : MaterialModel} (hm : m.IsPhysical)
    (omega delta xi0 x : ℝ) {t : ℝ} (ht : 0 < t) :
    m.heatFrontPos omega delta xi0 t ≤ x ↔ xi0 ≤ m.simCoord omega delta x t := by
  rw [MaterialModel.heatFrontPos_def, MaterialModel.simCoord_def, mul_assoc,
    le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos ht _) (MaterialModel.simScale_pos hm omega))]

/-- Ahead of the heat front `x ≥ x_F(t)`, the self-similar radiation energy density vanishes when
`f(\xi) = 0` for `\xi ≥ \xi_0` (`manuscript.tex:504-509`). -/
theorem radSimAnsatz_eq_zero_of_ge_heatFront {m : MaterialModel} (hm : m.IsPhysical)
    (tau omega delta xi0 : ℝ) {f : ℝ → ℝ} (hfront : ∀ xi, xi0 ≤ xi → f xi = 0)
    {x t : ℝ} (ht : 0 < t) (hx : m.heatFrontPos omega delta xi0 t ≤ x) :
    m.radSimAnsatz tau omega delta f x t = 0 := by
  rw [MaterialModel.radSimAnsatz_def,
    hfront _ ((heatFrontPos_le_iff_le_simCoord hm omega delta xi0 x ht).mp hx), mul_zero]

/-- Ahead of the heat front `x ≥ x_F(t)`, the self-similar material energy proxy vanishes when
`g(\xi) = 0` for `\xi ≥ \xi_0` (`manuscript.tex:504-509`). -/
theorem matSimAnsatz_eq_zero_of_ge_heatFront {m : MaterialModel} (hm : m.IsPhysical)
    (tau omega delta xi0 : ℝ) {g : ℝ → ℝ} (hfront : ∀ xi, xi0 ≤ xi → g xi = 0)
    {x t : ℝ} (ht : 0 < t) (hx : m.heatFrontPos omega delta xi0 t ≤ x) :
    m.matSimAnsatz tau omega delta g x t = 0 := by
  rw [MaterialModel.matSimAnsatz_def,
    hfront _ ((heatFrontPos_le_iff_le_simCoord hm omega delta xi0 x ht).mp hx), mul_zero]

/-! ### 5. Erratum 3: Disproof of Appendix A Material Equation (`manuscript.tex:1997`) -/

private lemma sampleModel_nondeg :
    samplePhysicalModel.tauDenom ≠ 0 ∧ samplePhysicalModel.omegaDenom ≠ 0 ∧
      2 - samplePhysicalModel.omega * (1 + samplePhysicalModel.lam) ≠ 0 ∧
      0 < samplePhysicalModel.beta := by
  rw [MaterialModel.tauDenom_def, MaterialModel.omegaDenom_def,
    samplePhysicalModel_isPhysical.2.2.1, samplePhysicalModel_def]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact discrepancy condition for the printed LHS typo at `manuscript.tex:1997` (`f, f'` vs.
true `g, g'`). -/
theorem erratum3_appendixA_lhs_mismatch {m : MaterialModel} (hm : m.IsPhysical)
    (tau delta xi t : ℝ) (ht : 0 < t) (f f' g g' : ℝ → ℝ) :
    m.E0 * t ^ (4 * tau - 1) * (4 * tau * f xi - delta * xi * f' xi) =
        m.E0 * t ^ (4 * tau - 1) * (4 * tau * g xi - delta * xi * g' xi) ↔
      4 * tau * (f xi - g xi) = delta * xi * (f' xi - g' xi) := by
  rw [mul_right_inj' (mul_pos (MaterialModel.E0_pos hm) (Real.rpow_pos_of_pos ht _)).ne']
  constructor <;> intro h <;> linarith

/-- Non-equilibrium counterexample for the LHS typo at `manuscript.tex:1997` on
`samplePhysicalModel` (`t = 1`, `\xi = 1`, `f(1) ≠ g(1) = 1`, `f'(1) = g'(1) = 0`). -/
theorem erratum3_appendixA_lhs_counterexample :
    ∃ (f f' g : ℝ → ℝ) (f'' g' x t : ℝ),
      0 < x ∧ 0 < t ∧
      let xi :=
        samplePhysicalModel.simCoord samplePhysicalModel.omega samplePhysicalModel.delta x t
      0 < g xi ∧ f xi ≠ g xi ∧
      SatisfiesSimODEAt samplePhysicalModel samplePhysicalModel.tau samplePhysicalModel.omega
        samplePhysicalModel.delta samplePhysicalModel.dimA samplePhysicalModel.dimB
        f f' g f'' g' xi ∧
      (∃ (Ex : ℝ → ℝ → ℝ) (Et Fx Ut : ℝ),
        SatisfiesClosedPDEAt samplePhysicalModel samplePhysicalModel.omega
          (samplePhysicalModel.radSimAnsatz samplePhysicalModel.tau samplePhysicalModel.omega
            samplePhysicalModel.delta f)
          (samplePhysicalModel.matSimAnsatz samplePhysicalModel.tau samplePhysicalModel.omega
            samplePhysicalModel.delta g)
          Ex Et Fx Ut x t) ∧
      samplePhysicalModel.E0 * t ^ (4 * samplePhysicalModel.tau - 1) *
          (4 * samplePhysicalModel.tau * f xi - samplePhysicalModel.delta * xi * f' xi) ≠
        samplePhysicalModel.E0 * t ^ (4 * samplePhysicalModel.tau - 1) *
          (4 * samplePhysicalModel.tau * g xi - samplePhysicalModel.delta * xi * g') := by
  let m := samplePhysicalModel
  have hm := samplePhysicalModel_isPhysical.1; have htau := samplePhysicalModel_isPhysical.2.1
  obtain ⟨htauD, homegaD, hnd, hbeta⟩ := sampleModel_nondeg
  let x := m.simScale m.omega; let t : ℝ := 1
  have hx := MaterialModel.simScale_pos hm m.omega
  have hxi : m.simCoord m.omega m.delta x t = 1 := by
    dsimp [x, t]; rw [MaterialModel.simCoord_def, Real.one_rpow, one_mul, div_self hx.ne']
  let f1 : ℝ := 1 + 4 * m.tau / m.dimB; let f'' : ℝ := 4 * m.tau * f1 + m.dimA * (f1 - 1)
  let f' : ℝ → ℝ := fun z ↦ f'' * (z - 1)
  let f : ℝ → ℝ := fun z ↦ f1 + (f'' / 2) * ((z - 1) * (z - 1)); let g : ℝ → ℝ := fun _ ↦ 1
  have hf_val : f 1 = f1 := by dsimp [f]; ring
  have hf1_sub : f1 - 1 = 4 * m.tau / m.dimB := by dsimp [f1]; ring
  have hsub1 : HasDerivAt (fun z : ℝ ↦ z - 1) 1 1 := (hasDerivAt_id (1 : ℝ)).sub_const 1
  have hf_d : HasDerivAt f (f' 1) 1 :=
    (((hsub1.mul hsub1).const_mul (f'' / 2)).const_add f1).congr_deriv (by dsimp [f']; ring)
  have hf'_d : HasDerivAt f' f'' 1 := (hsub1.const_mul f'').congr_deriv (by ring)
  have hdimB := MaterialModel.dimB_pos hm hbeta
  have hode : SatisfiesSimODEAt m m.tau m.omega m.delta m.dimA m.dimB f f' g f'' 0 1 := by
    rw [satisfiesSimODEAt_iff]; refine ⟨hf_d, hf'_d, hasDerivAt_const 1 1, ?_, ?_⟩
    · rw [show f' 1 = 0 by dsimp [f']; ring, hf_val]
      simp only [g, Real.one_rpow, mul_zero, sub_zero, zero_add, one_mul]; dsimp [f'']; ring
    · dsimp [g]; rw [hf_val]; simp only [Real.one_rpow, mul_zero, sub_zero, hf1_sub, mul_one]
      rw [mul_div_cancel₀ _ hdimB.ne']
  have hode_xi : SatisfiesSimODEAt m m.tau m.omega m.delta m.dimA m.dimB f f' g f'' 0
      (m.simCoord m.omega m.delta x t) := by rw [hxi]; exact hode
  have hg_pos : 0 < g (m.simCoord m.omega m.delta x t) := by dsimp [g]; norm_num
  have hpde := (selfSimilar_closedPDE_iff_simODE hm htauD homegaD hnd hx zero_lt_one (f := f)
    (f' := f') (g := g) hg_pos (by rw [hxi]; exact hf_d) (by rw [hxi]; exact hf'_d)
    (by rw [hxi]; exact hasDerivAt_const 1 1)).mpr hode_xi
  refine ⟨f, f', g, f'', 0, x, t, hx, zero_lt_one, hg_pos, ?_, hode_xi, ⟨_, _, _, _, hpde⟩, ?_⟩
  · rw [hxi, hf_val]; dsimp [g]; exact ne_of_gt (by rw [← sub_pos, hf1_sub, htau]; positivity)
  · simpa using (not_congr (erratum3_appendixA_lhs_mismatch hm m.tau m.delta _ t zero_lt_one f f'
      g (fun _ ↦ 0))).mpr (by
      rw [hxi, show f' 1 = 0 by dsimp [f']; ring, sub_zero, mul_zero, hf_val]
      dsimp [g]; rw [hf1_sub, htau]; exact ne_of_gt (by positivity))

/-- Sign-flip discrepancy for the scaling exponent at `manuscript.tex:1997`: printed `-exp`
disagrees with `+exp` (and `base ^ (-exp) ≠ base ^ exp` for `0 < base ≠ 1`) iff
`\omega(\mu + \lambda') ≠ 0`. -/
theorem erratum3_appendixA_exponent_mismatch {m : MaterialModel} (omega : ℝ)
    (hnd : 2 - omega * (1 + m.lam) ≠ 0) {base : ℝ} (hbase_pos : 0 < base) (hbase_ne : base ≠ 1) :
    let exp := omega * (m.mu + m.lam') / (2 - omega * (1 + m.lam))
    (-exp ≠ exp ↔ omega * (m.mu + m.lam') ≠ 0) ∧
      (base ^ (-exp) ≠ base ^ exp ↔ omega * (m.mu + m.lam') ≠ 0) := by
  intro exp
  have hexp_ne : exp ≠ 0 ↔ omega * (m.mu + m.lam') ≠ 0 := by simp [exp, div_eq_zero_iff, hnd]
  have hneg : -exp ≠ exp ↔ exp ≠ 0 := not_congr ⟨fun h ↦ by linarith, fun h ↦ by rw [h, neg_zero]⟩
  exact ⟨hneg.trans hexp_ne,
    ((not_congr (Real.rpow_right_inj hbase_pos hbase_ne)).trans hneg).trans hexp_ne⟩

/-- Numerical counterexample for the exponent sign error at `manuscript.tex:1997`: on
`samplePhysicalModel` at `t = 1` (`base = 100`, `exp = -5 / 19`), the printed line-1997 RHS
differs strictly from the true Eq. `(13)` RHS. -/
theorem erratum3_appendixA_exponent_counterexample :
    let m := samplePhysicalModel
    let t : ℝ := 1
    let x := m.simScale m.omega
    let xi := m.simCoord m.omega m.delta x t
    let base := 1 / (t ^ (1 + m.alpha * m.tau) * m.E0 ^ (m.alpha / 4) * m.diffCoeffK)
    let exp := m.omega * (m.mu + m.lam') / (2 - m.omega * (1 + m.lam))
    base = 100 ∧ exp = -(5 / 19 : ℝ) ∧ base ^ (-exp) ≠ base ^ exp ∧
      m.matCoeffP * xi ^ (-(m.omega * (m.mu + m.lam'))) * base ^ (-exp) *
          (m.E0 * t ^ (4 * m.tau) * 1) ^ (1 - (m.alpha' + m.beta) / 4) *
          (m.E0 * t ^ (4 * m.tau) * (2 - 1)) ≠
        m.E0 * t ^ (4 * m.tau - 1) * m.dimB * xi ^ (-(m.omega * (m.mu + m.lam'))) *
          (1 : ℝ) ^ (1 - (m.alpha' + m.beta) / 4) * (2 - 1) := by
  intro m t x xi base exp
  have hm := samplePhysicalModel_isPhysical.1; have htau := samplePhysicalModel_isPhysical.2.1
  have homega := samplePhysicalModel_isPhysical.2.2.1
  obtain ⟨_, _, hnd, hbeta⟩ := sampleModel_nondeg
  have hE0 : m.E0 = 1 := by
    dsimp [m]; rw [MaterialModel.E0_def, samplePhysicalModel_def]; norm_num
  have hK : m.diffCoeffK = 1 / 100 := by
    dsimp [m]; rw [MaterialModel.diffCoeffK_def, samplePhysicalModel_def]; norm_num
  have hbase : base = 100 := by
    dsimp [base, t]; rw [Real.one_rpow, hE0, Real.one_rpow, hK]; norm_num
  have hexp : exp = -(5 / 19 : ℝ) := by
    dsimp [exp]; dsimp [m] at homega ⊢; rw [homega, samplePhysicalModel_def]; norm_num
  have hpow_ne : base ^ (-exp) ≠ base ^ exp :=
    (erratum3_appendixA_exponent_mismatch m.omega hnd (by rw [hbase]; norm_num)
      (by rw [hbase]; norm_num)).2.mpr
      (by dsimp [m] at homega ⊢; rw [homega, samplePhysicalModel_def]; norm_num)
  have hxi : xi = 1 := by dsimp [xi, x, t]; rw [MaterialModel.simCoord_def, Real.one_rpow,
    one_mul, div_self (MaterialModel.simScale_pos hm m.omega).ne']
  have hdimB : m.dimB = m.matCoeffP * base ^ exp := by
    rw [MaterialModel.dimB_def, hE0, Real.one_rpow, one_mul, hK, hbase, hexp,
      show (100 : ℝ) ^ (-(5 / 19 : ℝ)) = (1 / 100 : ℝ) ^ (5 / 19 : ℝ) by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)],
      show (((m.alpha' + m.beta - 4) * m.tau - 1) / (m.alpha * m.tau + 1)) = (5 / 19 : ℝ) by
        dsimp [m] at htau ⊢; rw [htau, samplePhysicalModel_def]; norm_num]; ring
  refine ⟨hbase, hexp, hpow_ne, ?_⟩
  rw [hxi, hE0]; simp only [t, Real.one_rpow, mul_one, one_mul]; rw [hdimB]
  exact fun h ↦
    hpow_ne (mul_left_cancel₀ (MaterialModel.matCoeffP_pos hm hbeta).ne' (by linarith))

end

end Papers.arxiv_2411_14891
