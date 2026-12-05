module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Stempak, "Genuinely sharp
   estimates for heat kernels on some planar cones being Weyl chambers", arXiv:2401.03957,
   https://arxiv.org/abs/2401.03957, DOI: https://doi.org/10.1016/j.jde.2024.05.052. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.03957/README.md.
-/

public import PaperLib.Analysis.PDE.WeylChamber.StandardSystems
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Mixed-Boundary Heat Kernel Estimates on the Dihedral Weyl Chamber $I_2(4)$

Formalizes Section 4 (`\label{sec:dih}`), Section 4.1 (`\label{pro:N2}`, `\eqref{XY}`), and
Section 4.2 (`\label{pro:N1}`, `\eqref{N1}`) of `main.tex`
(`arXiv:2401.03957v1`) for `dihedralRootSystem 4` ($I_2(4)$) and `dihedralChamber 4`: repaired
method-of-images formulas `(1)`–`(4)`, Erratum 1 counterexamples (L390 `1/(2πt)` vs `1/(πt)`;
L555 `p_t^{(2)}` vs `4 p_t^{(2)}`), identities `(1)'` and `(2)'`, positivity, domination,
Propositions 4.1–4.2, and boundary behaviors.

## Main declarations

* `Papers.«arxiv-2401.03957».dihedralFourPsiDet`, `dihedralFourPsiN1`, `dihedralFourPsiN2`,
  `dihedralFourPsiTriv`, `weylEtaHeatKernel_dihedralFour_{det,SignN1,SignN2,triv}_eq`,
  `dihedralFour_prefactor_erratum_ne`, `cosh_sub_cosh`, `dihedralFourPsiN1_eq_sum_sinh`,
  `dihedralFourPsiDet_eq_sub_sinh`, `dihedralFourPsiN1_pos`, `dihedralFourPsiN2_pos`,
  `dihedralFourPsi_domination`, `weylEtaHeatKernel_dihedralFour_domination`,
  `dihedralFour_sinh_comparable`, `weylEtaHeatKernel_dihedralFour_scale_half`.
* `Papers.«arxiv-2401.03957».dihedralFourPhi2`,
  `isUniformlyComparableOn_weylEtaHeatKernel_dihedralFourSignN2`,
  `weylEtaHeatKernel_dihedralFourSignN2_{eq_zero_ray,pos_diag}`, `dihedralFourPhi1`,
  `isUniformlyComparableOn_weylEtaHeatKernel_dihedralFourSignN1`,
  `weylEtaHeatKernel_dihedralFourSignN1_{eq_zero_diag,pos_ray}`.
-/

public section
namespace Papers.arxiv_2401_03957
open WeylChamber
open scoped InnerProductSpace RealInnerProductSpace
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 4: Method-of-images formulas, Erratum 1, identities, and domination -/
section MethodOfImagesAndIdentities

/-- Hyperbolic factor $\Psi_{t, \det}$ in formula `(1)` for $I_2(4)$. -/
noncomputable def dihedralFourPsiDet (t : ℝ) (x y : E₂) : ℝ :=
  Real.sinh (x 0 * y 0 / (2 * t)) * Real.sinh (x 1 * y 1 / (2 * t)) -
    Real.sinh (x 1 * y 0 / (2 * t)) * Real.sinh (x 0 * y 1 / (2 * t))
theorem dihedralFourPsiDet_def (t : ℝ) (x y : E₂) : dihedralFourPsiDet t x y =
    Real.sinh (x 0 * y 0 / (2 * t)) * Real.sinh (x 1 * y 1 / (2 * t)) -
      Real.sinh (x 1 * y 0 / (2 * t)) * Real.sinh (x 0 * y 1 / (2 * t)) := by rfl
/-- Hyperbolic factor $\Psi_{t, \mathcal{N}_1}$ in formula `(2)` for $I_2(4)$. -/
noncomputable def dihedralFourPsiN1 (t : ℝ) (x y : E₂) : ℝ :=
  Real.cosh (x 0 * y 0 / (2 * t)) * Real.cosh (x 1 * y 1 / (2 * t)) -
    Real.cosh (x 1 * y 0 / (2 * t)) * Real.cosh (x 0 * y 1 / (2 * t))
theorem dihedralFourPsiN1_def (t : ℝ) (x y : E₂) : dihedralFourPsiN1 t x y =
    Real.cosh (x 0 * y 0 / (2 * t)) * Real.cosh (x 1 * y 1 / (2 * t)) -
      Real.cosh (x 1 * y 0 / (2 * t)) * Real.cosh (x 0 * y 1 / (2 * t)) := by rfl
/-- Hyperbolic factor $\Psi_{t, \mathcal{N}_2}$ in formula `(3)` for $I_2(4)$. -/
noncomputable def dihedralFourPsiN2 (t : ℝ) (x y : E₂) : ℝ :=
  Real.sinh (x 0 * y 0 / (2 * t)) * Real.sinh (x 1 * y 1 / (2 * t)) +
    Real.sinh (x 1 * y 0 / (2 * t)) * Real.sinh (x 0 * y 1 / (2 * t))
theorem dihedralFourPsiN2_def (t : ℝ) (x y : E₂) : dihedralFourPsiN2 t x y =
    Real.sinh (x 0 * y 0 / (2 * t)) * Real.sinh (x 1 * y 1 / (2 * t)) +
      Real.sinh (x 1 * y 0 / (2 * t)) * Real.sinh (x 0 * y 1 / (2 * t)) := by rfl
/-- Hyperbolic factor $\Psi_{t, \mathrm{triv}}$ in formula `(4)` for $I_2(4)$. -/
noncomputable def dihedralFourPsiTriv (t : ℝ) (x y : E₂) : ℝ :=
  Real.cosh (x 0 * y 0 / (2 * t)) * Real.cosh (x 1 * y 1 / (2 * t)) +
    Real.cosh (x 1 * y 0 / (2 * t)) * Real.cosh (x 0 * y 1 / (2 * t))
theorem dihedralFourPsiTriv_def (t : ℝ) (x y : E₂) : dihedralFourPsiTriv t x y =
    Real.cosh (x 0 * y 0 / (2 * t)) * Real.cosh (x 1 * y 1 / (2 * t)) +
      Real.cosh (x 1 * y 0 / (2 * t)) * Real.cosh (x 0 * y 1 / (2 * t)) := by rfl

private theorem fin_two_inner (x y : E₂) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
private theorem inner_toLp_two (a b : ℝ) (v : E₂) :
    ⟪WithLp.toLp 2 ![a, b], v⟫_ℝ = a * v 0 + b * v 1 := by rw [fin_two_inner]; rfl
private theorem fin_two_norm_sq (x : E₂) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin_two_inner]; ring
private theorem four_heat_exp_pos {t : ℝ} (ht : 0 < t) (x y : E₂) :
    0 < 4 * TauCeti.heatKernel t (x - y) * Real.exp (-⟪x, y⟫_ℝ / (2 * t)) :=
  mul_pos (mul_pos (by norm_num) (TauCeti.heatKernel_pos ht _)) (Real.exp_pos _)
private theorem heatKernel_fin_two_pair {t : ℝ} (ht : 0 < t) {x y : E₂} (a b : ℝ)
    (hsq : a ^ 2 + b ^ 2 = x 0 ^ 2 + x 1 ^ 2) :
    TauCeti.heatKernel t (WithLp.toLp 2 ![a, b] - y) =
      TauCeti.heatKernel t (x - y) * Real.exp (-⟪x, y⟫_ℝ / (2 * t)) *
        Real.exp (a * y 0 / (2 * t)) * Real.exp (b * y 1 / (2 * t)) := by
  have ht0 : t ≠ 0 := ht.ne'
  have hid : -‖WithLp.toLp 2 ![a, b] - y‖ ^ 2 / (4 * t) = -‖x - y‖ ^ 2 / (4 * t) +
      (-⟪x, y⟫_ℝ / (2 * t) + (a * y 0 / (2 * t) + b * y 1 / (2 * t))) := by
    rw [fin_two_norm_sq, fin_two_norm_sq, fin_two_inner]
    change -((a - y 0) ^ 2 + (b - y 1) ^ 2) / (4 * t) =
      -((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / (4 * t) +
        (-(x 0 * y 0 + x 1 * y 1) / (2 * t) + (a * y 0 / (2 * t) + b * y 1 / (2 * t)))
    field_simp; linarith [hsq]
  rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, hid, Real.exp_add, Real.exp_add,
    Real.exp_add]; ring
private theorem heatKernel_pm_pair {t : ℝ} (ht : 0 < t) {x y : E₂} (a b : ℝ)
    (hsq : a ^ 2 + b ^ 2 = x 0 ^ 2 + x 1 ^ 2) :
    (TauCeti.heatKernel t (WithLp.toLp 2 ![a, b] - y) +
      TauCeti.heatKernel t (WithLp.toLp 2 ![-a, b] - y) +
      TauCeti.heatKernel t (WithLp.toLp 2 ![a, -b] - y) +
      TauCeti.heatKernel t (WithLp.toLp 2 ![-a, -b] - y) =
      4 * TauCeti.heatKernel t (x - y) * Real.exp (-⟪x, y⟫_ℝ / (2 * t)) *
        (Real.cosh (a * y 0 / (2 * t)) * Real.cosh (b * y 1 / (2 * t)))) ∧
    ((TauCeti.heatKernel t (WithLp.toLp 2 ![a, b] - y) +
      TauCeti.heatKernel t (WithLp.toLp 2 ![-a, -b] - y)) -
    (TauCeti.heatKernel t (WithLp.toLp 2 ![-a, b] - y) +
      TauCeti.heatKernel t (WithLp.toLp 2 ![a, -b] - y)) =
      4 * TauCeti.heatKernel t (x - y) * Real.exp (-⟪x, y⟫_ℝ / (2 * t)) *
        (Real.sinh (a * y 0 / (2 * t)) * Real.sinh (b * y 1 / (2 * t)))) := by
  rw [heatKernel_fin_two_pair ht a b hsq, heatKernel_fin_two_pair ht (-a) b (by linarith),
    heatKernel_fin_two_pair ht a (-b) (by linarith),
    heatKernel_fin_two_pair ht (-a) (-b) (by linarith)]
  constructor
  · simp only [neg_mul, neg_div, Real.exp_neg, Real.cosh_eq]; field_simp; ring
  · simp only [neg_mul, neg_div, Real.exp_neg, Real.sinh_eq]; field_simp; ring

/-- Exact repaired prefactor identity: $4 p_t^{(2)}(w) = \frac{1}{\pi t} e^{-\|w\|^2/(4t)}$. -/
theorem four_mul_heatKernel_fin_two {t : ℝ} (ht : 0 < t) (w : E₂) :
    4 * TauCeti.heatKernel t w = (1 / (Real.pi * t)) * Real.exp (-‖w‖ ^ 2 / (4 * t)) := by
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
    show (-(2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have ht0 : t ≠ 0 := ht.ne'; field_simp

/-- Repaired formulas `(1)`–`(4)` connecting `weylEtaHeatKernel` on `dihedralRootSystem 4`
to `4 * TauCeti.heatKernel t (x - y) * exp(-⟪x, y⟫/(2t)) * Ψ_{t,η}(x, y)` (`t > 0`). -/
theorem weylEtaHeatKernel_dihedralFour_det_eq {t : ℝ} (ht : 0 < t) (x y : E₂) :
    weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4)) t x y =
      4 * TauCeti.heatKernel t (x - y) * Real.exp (-⟪x, y⟫_ℝ / (2 * t)) *
        dihedralFourPsiDet t x y := by
  rw [weylEtaHeatKernel_dihedral_eq_sum (by decide : 1 ≤ 4), dihedralFourPsiDet_def]
  obtain ⟨r0, r1, r2, r3⟩ := dihedralFour_rot_eval x
  obtain ⟨s0, s1, s2, s3⟩ := dihedralFour_refl_eval x
  simp only [coe_weylSignDet, det_planarRotation, det_planarReflection, one_mul, neg_one_mul,
    Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, r0, r1, r2, r3, s0, s1, s2, s3]
  linarith [(heatKernel_pm_pair ht (x 0) (x 1) (y := y) rfl).2,
    (heatKernel_pm_pair ht (x 1) (x 0) (y := y) (by ring)).2]
theorem weylEtaHeatKernel_dihedralFourSignN1_eq {t : ℝ} (ht : 0 < t) (x y : E₂) :
    weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN1 t x y =
      4 * TauCeti.heatKernel t (x - y) * Real.exp (-⟪x, y⟫_ℝ / (2 * t)) *
        dihedralFourPsiN1 t x y := by
  rw [weylEtaHeatKernel_dihedralFourSignN1, dihedralFourPsiN1_def]
  linarith [(heatKernel_pm_pair ht (x 0) (x 1) (y := y) rfl).1,
    (heatKernel_pm_pair ht (x 1) (x 0) (y := y) (by ring)).1]
theorem weylEtaHeatKernel_dihedralFourSignN2_eq {t : ℝ} (ht : 0 < t) (x y : E₂) :
    weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN2 t x y =
      4 * TauCeti.heatKernel t (x - y) * Real.exp (-⟪x, y⟫_ℝ / (2 * t)) *
        dihedralFourPsiN2 t x y := by
  rw [weylEtaHeatKernel_dihedralFourSignN2, dihedralFourPsiN2_def]
  linarith [(heatKernel_pm_pair ht (x 0) (x 1) (y := y) rfl).2,
    (heatKernel_pm_pair ht (x 1) (x 0) (y := y) (by ring)).2]
theorem weylEtaHeatKernel_dihedralFour_triv_eq {t : ℝ} (ht : 0 < t) (x y : E₂) :
    weylEtaHeatKernel (dihedralRootSystem 4) (weylSignTriv (dihedralRootSystem 4)) t x y =
      4 * TauCeti.heatKernel t (x - y) * Real.exp (-⟪x, y⟫_ℝ / (2 * t)) *
        dihedralFourPsiTriv t x y := by
  rw [weylEtaHeatKernel_dihedral_eq_sum (by decide : 1 ≤ 4), dihedralFourPsiTriv_def]
  obtain ⟨r0, r1, r2, r3⟩ := dihedralFour_rot_eval x
  obtain ⟨s0, s1, s2, s3⟩ := dihedralFour_refl_eval x
  simp only [weylSignTriv_apply, Units.val_one, Int.cast_one, one_mul, Fin.sum_univ_four,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, r0, r1, r2, r3, s0, s1, s2, s3]
  linarith [(heatKernel_pm_pair ht (x 0) (x 1) (y := y) rfl).1,
    (heatKernel_pm_pair ht (x 1) (x 0) (y := y) (by ring)).1]

/-- Erratum 1 counterexample refuting line 390's $\frac{1}{2\pi t}$ (`1/2` of `weylSignTriv`)
and line 555's $p_t^{(2)}(x - y)$ (`1/4` of `weylSignDet`) at $t = 1$, $x = y = (2, 1)$. -/
theorem dihedralFour_prefactor_erratum_ne :
    let x : E₂ := WithLp.toLp 2 ![2, 1]
    let y : E₂ := WithLp.toLp 2 ![2, 1]
    x ∈ dihedralChamber 4 ∧ y ∈ dihedralChamber 4 ∧
      (1 / (2 * Real.pi * 1)) * Real.exp (-‖x - y‖ ^ 2 / (4 * 1)) *
          Real.exp (-⟪x, y⟫_ℝ / (2 * 1)) * dihedralFourPsiTriv 1 x y =
        (1 / 2) * weylEtaHeatKernel (dihedralRootSystem 4)
          (weylSignTriv (dihedralRootSystem 4)) 1 x y ∧
      (1 / (2 * Real.pi * 1)) * Real.exp (-‖x - y‖ ^ 2 / (4 * 1)) *
          Real.exp (-⟪x, y⟫_ℝ / (2 * 1)) * dihedralFourPsiTriv 1 x y ≠
        weylEtaHeatKernel (dihedralRootSystem 4)
          (weylSignTriv (dihedralRootSystem 4)) 1 x y ∧
      Real.exp (-⟪x, y⟫_ℝ / (2 * 1)) * dihedralFourPsiDet 1 x y * TauCeti.heatKernel 1 (x - y) =
        (1 / 4) * weylEtaHeatKernel (dihedralRootSystem 4)
          (weylSignDet (dihedralRootSystem 4)) 1 x y ∧
      Real.exp (-⟪x, y⟫_ℝ / (2 * 1)) * dihedralFourPsiDet 1 x y * TauCeti.heatKernel 1 (x - y) ≠
        weylEtaHeatKernel (dihedralRootSystem 4)
          (weylSignDet (dihedralRootSystem 4)) 1 x y := by
  intro x y
  set Kt := weylEtaHeatKernel (dihedralRootSystem 4) (weylSignTriv (dihedralRootSystem 4)) 1 x y
  set Kd := weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4)) 1 x y
  have hx : x ∈ dihedralChamber 4 :=
    mem_dihedralChamber_four_iff.mpr ⟨by norm_num [x], by norm_num [x]⟩
  have htriv_pos : 0 < Kt := by
    rw [show Kt = _ from weylEtaHeatKernel_dihedralFour_triv_eq one_pos x y,
      dihedralFourPsiTriv_def]
    exact mul_pos (four_heat_exp_pos one_pos x y) (add_pos (mul_pos (Real.cosh_pos _)
      (Real.cosh_pos _)) (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)))
  have hdet_pos : 0 < Kd := by
    rw [show Kd = _ from weylEtaHeatKernel_dihedralFour_det_eq one_pos x y, dihedralFourPsiDet_def]
    refine mul_pos (four_heat_exp_pos one_pos x y) ?_
    change 0 < Real.sinh (2 * 2 / (2 * 1)) * Real.sinh (1 * 1 / (2 * 1)) -
      Real.sinh (1 * 2 / (2 * 1)) * Real.sinh (2 * 1 / (2 * 1))
    norm_num only
    have h2 := Real.sinh_two_mul (1 : ℝ); have h1 := Real.sinh_two_mul (1 / 2 : ℝ)
    norm_num only at h2 h1; rw [h2]; nth_rw 2 [h1]
    have hc := Real.cosh_strictMonoOn (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (Set.mem_Ici.mpr zero_le_one) (by norm_num)
    nlinarith [mul_pos (Real.sinh_pos_iff.mpr one_pos)
      (Real.sinh_pos_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2))]
  have htriv_eq : (1 / (2 * Real.pi * 1)) * Real.exp (-‖x - y‖ ^ 2 / (4 * 1)) *
      Real.exp (-⟪x, y⟫_ℝ / (2 * 1)) * dihedralFourPsiTriv 1 x y = (1 / 2) * Kt := by
    rw [show Kt = _ from weylEtaHeatKernel_dihedralFour_triv_eq one_pos x y,
      four_mul_heatKernel_fin_two one_pos]; have := Real.pi_ne_zero; field_simp
  have hdet_eq : Real.exp (-⟪x, y⟫_ℝ / (2 * 1)) * dihedralFourPsiDet 1 x y *
      TauCeti.heatKernel 1 (x - y) = (1 / 4) * Kd := by
    rw [show Kd = _ from weylEtaHeatKernel_dihedralFour_det_eq one_pos x y]; ring
  exact ⟨hx, hx, htriv_eq, by linarith, hdet_eq, by linarith⟩

/-- Hyperbolic difference identity `\eqref{cosh}` (`L409`) and product-to-sum identities
`(2)'` (`L413–414`) and `(1)'` (`L419–420`). -/
theorem cosh_sub_cosh (α β : ℝ) :
    Real.cosh α - Real.cosh β = 2 * Real.sinh ((α + β) / 2) * Real.sinh ((α - β) / 2) := by
  have h1 := Real.cosh_add ((α + β) / 2) ((α - β) / 2)
  have h2 := Real.cosh_sub ((α + β) / 2) ((α - β) / 2)
  rw [show (α + β) / 2 + (α - β) / 2 = α by ring] at h1
  rw [show (α + β) / 2 - (α - β) / 2 = β by ring] at h2; linarith
private theorem dihedralFourPsi_prod_to_sum (t : ℝ) (x y : E₂) :
    (dihedralFourPsiN1 t x y =
      Real.sinh ((x 0 + x 1) * (y 0 + y 1) / (4 * t)) *
        Real.sinh ((x 0 - x 1) * (y 0 - y 1) / (4 * t)) +
      Real.sinh ((x 0 + x 1) * (y 0 - y 1) / (4 * t)) *
        Real.sinh ((x 0 - x 1) * (y 0 + y 1) / (4 * t))) ∧
    (dihedralFourPsiDet t x y =
      Real.sinh ((x 0 + x 1) * (y 0 + y 1) / (4 * t)) *
        Real.sinh ((x 0 - x 1) * (y 0 - y 1) / (4 * t)) -
      Real.sinh ((x 0 + x 1) * (y 0 - y 1) / (4 * t)) *
        Real.sinh ((x 0 - x 1) * (y 0 + y 1) / (4 * t))) := by
  rw [dihedralFourPsiN1_def, dihedralFourPsiDet_def]
  have h1 := cosh_sub_cosh (x 0 * y 0 / (2 * t) + x 1 * y 1 / (2 * t))
    (x 1 * y 0 / (2 * t) + x 0 * y 1 / (2 * t))
  have h2 := cosh_sub_cosh (x 0 * y 0 / (2 * t) - x 1 * y 1 / (2 * t))
    (x 1 * y 0 / (2 * t) - x 0 * y 1 / (2 * t))
  have ha := Real.cosh_add (x 0 * y 0 / (2 * t)) (x 1 * y 1 / (2 * t))
  have hb := Real.cosh_sub (x 0 * y 0 / (2 * t)) (x 1 * y 1 / (2 * t))
  have hc := Real.cosh_add (x 1 * y 0 / (2 * t)) (x 0 * y 1 / (2 * t))
  have hd := Real.cosh_sub (x 1 * y 0 / (2 * t)) (x 0 * y 1 / (2 * t))
  ring_nf at h1 h2 ha hb hc hd ⊢; exact ⟨by linarith, by linarith⟩
theorem dihedralFourPsiN1_eq_sum_sinh (t : ℝ) (x y : E₂) :
    dihedralFourPsiN1 t x y =
      Real.sinh ((x 0 + x 1) * (y 0 + y 1) / (4 * t)) *
        Real.sinh ((x 0 - x 1) * (y 0 - y 1) / (4 * t)) +
      Real.sinh ((x 0 + x 1) * (y 0 - y 1) / (4 * t)) *
        Real.sinh ((x 0 - x 1) * (y 0 + y 1) / (4 * t)) := (dihedralFourPsi_prod_to_sum t x y).1
theorem dihedralFourPsiDet_eq_sub_sinh (t : ℝ) (x y : E₂) :
    dihedralFourPsiDet t x y =
      Real.sinh ((x 0 + x 1) * (y 0 + y 1) / (4 * t)) *
        Real.sinh ((x 0 - x 1) * (y 0 - y 1) / (4 * t)) -
      Real.sinh ((x 0 + x 1) * (y 0 - y 1) / (4 * t)) *
        Real.sinh ((x 0 - x 1) * (y 0 + y 1) / (4 * t)) := (dihedralFourPsi_prod_to_sum t x y).2

/-- Closed $I_2(4)$ Weyl chamber membership: $x \in \overline{C_+^{(4)}} \iff 0 \le x_2 \le x_1$. -/
@[grind =]
theorem mem_closure_dihedralChamber_four_iff {x : E₂} :
    x ∈ closure (dihedralChamber 4) ↔ 0 ≤ x 1 ∧ x 1 ≤ x 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have hcl : IsClosed {z : E₂ | 0 ≤ z 1 ∧ z 1 ≤ z 0} :=
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ 1) (PiLp.continuous_apply 2 _ 0))
    exact closure_minimal (fun z hz ↦ by
      rw [mem_dihedralChamber_four_iff] at hz; exact ⟨hz.1.le, hz.2.le⟩) hcl hx
  · rw [mem_closure_iff_seq_limit]; let x₀ : E₂ := WithLp.toLp 2 ![2, 1]
    refine ⟨fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) • x + ((n : ℝ) + 2)⁻¹ • x₀, fun n ↦ ?_, ?_⟩
    · rw [mem_dihedralChamber_four_iff]
      have hn0 : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
      have hn1 : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by norm_cast; omega)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change 0 < (1 - ((n : ℝ) + 2)⁻¹) * x 1 + ((n : ℝ) + 2)⁻¹ * 1 ∧
        (1 - ((n : ℝ) + 2)⁻¹) * x 1 + ((n : ℝ) + 2)⁻¹ * 1 <
          (1 - ((n : ℝ) + 2)⁻¹) * x 0 + ((n : ℝ) + 2)⁻¹ * 2
      exact ⟨by nlinarith, by nlinarith⟩
    · have ht : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ)).sub ht).smul_const x).add (ht.smul_const x₀)
private theorem add_mul_sinh_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : 0 < Real.sinh a * Real.sinh b + Real.sinh c * Real.sinh d :=
  add_pos (mul_pos (Real.sinh_pos_iff.mpr ha) (Real.sinh_pos_iff.mpr hb))
    (mul_pos (Real.sinh_pos_iff.mpr hc) (Real.sinh_pos_iff.mpr hd))

/-- Direct positivity of $\Psi_{t, \mathcal{N}_i}$ and $p_t^{\mathcal{N}_i, C_+^{(4)}}$ (`L416`). -/
theorem dihedralFourPsiN1_pos {t : ℝ} (ht : 0 < t) {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) : 0 < dihedralFourPsiN1 t x y := by
  rw [mem_dihedralChamber_four_iff] at hx hy; rw [dihedralFourPsiN1_eq_sum_sinh]
  exact add_mul_sinh_pos (div_pos (by nlinarith) (by positivity))
    (div_pos (by nlinarith) (by positivity)) (div_pos (by nlinarith) (by positivity))
    (div_pos (by nlinarith) (by positivity))
theorem dihedralFourPsiN2_pos {t : ℝ} (ht : 0 < t) {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) : 0 < dihedralFourPsiN2 t x y := by
  rw [mem_dihedralChamber_four_iff] at hx hy; rw [dihedralFourPsiN2_def]
  exact add_mul_sinh_pos (div_pos (by nlinarith) (by positivity))
    (div_pos (by nlinarith) (by positivity)) (div_pos (by nlinarith) (by positivity))
    (div_pos (by nlinarith) (by positivity))
theorem weylEtaHeatKernel_dihedralFourSignN1_pos {t : ℝ} (ht : 0 < t) {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) :
    0 < weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN1 t x y :=
  weylEtaHeatKernel_dihedralFourSignN1_eq ht x y ▸
    mul_pos (four_heat_exp_pos ht x y) (dihedralFourPsiN1_pos ht hx hy)
theorem weylEtaHeatKernel_dihedralFourSignN2_pos {t : ℝ} (ht : 0 < t) {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) :
    0 < weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN2 t x y :=
  weylEtaHeatKernel_dihedralFourSignN2_eq ht x y ▸
    mul_pos (four_heat_exp_pos ht x y) (dihedralFourPsiN2_pos ht hx hy)
private theorem sinh_le_cosh (u : ℝ) : Real.sinh u ≤ Real.cosh u := by
  linarith [Real.cosh_sub_sinh u, Real.exp_pos (-u)]
private theorem mul_sinh_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ Real.sinh a * Real.sinh b :=
  mul_nonneg (Real.sinh_nonneg_iff.mpr ha) (Real.sinh_nonneg_iff.mpr hb)

/-- Domination $\Psi_{t, \det} \le \Psi_{t, \mathcal{N}_i} \le \Psi_{t, \mathrm{triv}}$ and
$p_t^{\det} \le p_t^{\mathcal{N}_i} \le p_t^{\mathrm{triv}}$ on $\overline{C_+^{(4)}}$ (`L428`). -/
theorem dihedralFourPsi_domination {t : ℝ} (ht : 0 < t) {x y : E₂}
    (hx : x ∈ closure (dihedralChamber 4)) (hy : y ∈ closure (dihedralChamber 4)) :
    dihedralFourPsiDet t x y ≤ dihedralFourPsiN1 t x y ∧
      dihedralFourPsiN1 t x y ≤ dihedralFourPsiTriv t x y ∧
      dihedralFourPsiDet t x y ≤ dihedralFourPsiN2 t x y ∧
      dihedralFourPsiN2 t x y ≤ dihedralFourPsiTriv t x y := by
  rw [mem_closure_dihedralChamber_four_iff] at hx hy; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dihedralFourPsiDet_eq_sub_sinh, dihedralFourPsiN1_eq_sum_sinh]
    linarith [mul_sinh_nonneg (div_nonneg (by nlinarith) (by positivity) :
        0 ≤ (x 0 + x 1) * (y 0 - y 1) / (4 * t))
      (div_nonneg (by nlinarith) (by positivity) : 0 ≤ (x 0 - x 1) * (y 0 + y 1) / (4 * t))]
  · rw [dihedralFourPsiN1_def, dihedralFourPsiTriv_def]
    linarith [mul_nonneg (Real.cosh_pos (x 1 * y 0 / (2 * t))).le
      (Real.cosh_pos (x 0 * y 1 / (2 * t))).le]
  · rw [dihedralFourPsiDet_def, dihedralFourPsiN2_def]
    linarith [mul_sinh_nonneg (div_nonneg (by nlinarith) (by positivity) : 0 ≤ x 1 * y 0 / (2 * t))
      (div_nonneg (by nlinarith) (by positivity) : 0 ≤ x 0 * y 1 / (2 * t))]
  · rw [dihedralFourPsiN2_def, dihedralFourPsiTriv_def]
    exact add_le_add (mul_le_mul (sinh_le_cosh _) (sinh_le_cosh _)
        (Real.sinh_nonneg_iff.mpr (div_nonneg (mul_nonneg hx.1 hy.1) (by positivity)))
        (Real.cosh_pos _).le)
      (mul_le_mul (sinh_le_cosh _) (sinh_le_cosh _)
        (Real.sinh_nonneg_iff.mpr (div_nonneg (by nlinarith) (by positivity)))
        (Real.cosh_pos _).le)
theorem weylEtaHeatKernel_dihedralFour_domination {t : ℝ} (ht : 0 < t) {x y : E₂}
    (hx : x ∈ closure (dihedralChamber 4)) (hy : y ∈ closure (dihedralChamber 4)) :
    weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4)) t x y ≤
        weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN1 t x y ∧
      weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN1 t x y ≤
        weylEtaHeatKernel (dihedralRootSystem 4) (weylSignTriv (dihedralRootSystem 4)) t x y ∧
      weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4)) t x y ≤
        weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN2 t x y ∧
      weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN2 t x y ≤
        weylEtaHeatKernel (dihedralRootSystem 4) (weylSignTriv (dihedralRootSystem 4)) t x y := by
  obtain ⟨h1, h2, h3, h4⟩ := dihedralFourPsi_domination ht hx hy
  have hp := (four_heat_exp_pos ht x y).le
  rw [weylEtaHeatKernel_dihedralFour_det_eq ht, weylEtaHeatKernel_dihedralFourSignN1_eq ht,
    weylEtaHeatKernel_dihedralFourSignN2_eq ht, weylEtaHeatKernel_dihedralFour_triv_eq ht]
  exact ⟨mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_left h2 hp,
    mul_le_mul_of_nonneg_left h3 hp, mul_le_mul_of_nonneg_left h4 hp⟩

/-- Asymptotic `\eqref{ass}` (`L433`): $\sinh u \simeq \frac{u}{u + 1} e^u$ on $(0, \infty)$. -/
theorem dihedralFour_sinh_comparable :
    IsUniformlyComparableOn (Set.Ioi (0 : ℝ)) Real.sinh (fun u ↦ (u / (u + 1)) * Real.exp u) :=
  isUniformlyComparableOn_sinh

end MethodOfImagesAndIdentities

/-! ### Shared comparability, parabolic scaling, and simple-root coordinate helpers -/
section HomogeneityHelpers
private theorem isUniformlyComparableOn_add {α : Type*} {S : Set α} {X₁ X₂ Y₁ Y₂ : α → ℝ}
    (h₁ : IsUniformlyComparableOn S X₁ Y₁) (h₂ : IsUniformlyComparableOn S X₂ Y₂) :
    IsUniformlyComparableOn S (fun ω ↦ X₁ ω + X₂ ω) (fun ω ↦ Y₁ ω + Y₂ ω) := by
  obtain ⟨C₁, hC₁, hω₁⟩ := h₁; obtain ⟨C₂, hC₂, hω₂⟩ := h₂
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun ω hω ↦ ?_⟩
  obtain ⟨hY₁, _, _⟩ := hω₁ ω hω; obtain ⟨hY₂, _, _⟩ := hω₂ ω hω
  have h1 := inv_anti₀ (zero_lt_one.trans_le hC₁) (le_max_left C₁ C₂)
  have h2 := inv_anti₀ (zero_lt_one.trans_le hC₂) (le_max_right C₁ C₂)
  exact ⟨add_pos hY₁ hY₂, by nlinarith, by nlinarith [le_max_left C₁ C₂, le_max_right C₁ C₂]⟩
private theorem isUniformlyComparableOn_sinh_half :
    IsUniformlyComparableOn (Set.Ioi (0 : ℝ)) (fun u ↦ Real.sinh ((1 / 2) * u))
      (fun u ↦ (u / (u + 1)) * Real.exp ((1 / 2) * u)) := by
  have h1 := dihedralFour_sinh_comparable.comp_mapsTo (f := fun u : ℝ ↦ (1 / 2) * u)
    (T := Set.Ioi (0 : ℝ)) fun u hu ↦ mul_pos (by norm_num) (Set.mem_Ioi.mp hu)
  have h2' : IsUniformlyComparableOn (Set.Ioi (0 : ℝ)) (fun u ↦ ((1 / 2) * u) / ((1 / 2) * u + 1))
      (fun u ↦ u / (u + 1)) :=
    (IsUniformlyComparableOn.congr (fun u hu ↦ by
      have : (1 / 2) * u + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
      have : u + 2 * 1 ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
      field_simp) (fun _ _ ↦ rfl)).mp <|
    (isUniformlyComparableOn_div_add_const_mul (c := 2) two_pos).comp_mapsTo
      (T := Set.Ioi (0 : ℝ)) (f := fun u : ℝ ↦ (u, (1 : ℝ)))
      fun u hu ↦ ⟨Set.mem_Ioi.mp hu, zero_lt_one⟩
  exact h1.trans (h2'.mul (IsUniformlyComparableOn.refl fun u _ ↦ Real.exp_pos ((1 / 2) * u)))
private theorem rat_exp_pair_factor {a b c d e₁ e₂ e₃ e₄ e₀ E : ℝ}
    (ha : a + 1 ≠ 0) (hb : b + 1 ≠ 0) (hc : c + 1 ≠ 0) (hd : d + 1 ≠ 0)
    (hab : c * d = a * b) (h1 : e₁ * e₂ * e₀ = 1) (h2 : e₃ * e₄ * e₀ = E) :
    (a / (a + 1) * e₁ * (b / (b + 1) * e₂) + c / (c + 1) * e₃ * (d / (d + 1) * e₄)) * e₀ =
      a / (a + 1) * (b / (b + 1)) * (1 + (a + 1) / (c + 1) * ((b + 1) / (d + 1)) * E) := by
  rw [show (a / (a + 1) * e₁ * (b / (b + 1) * e₂) + c / (c + 1) * e₃ * (d / (d + 1) * e₄)) * e₀ =
      a / (a + 1) * (b / (b + 1)) * (e₁ * e₂ * e₀) + c / (c + 1) * (d / (d + 1)) * (e₃ * e₄ * e₀)
    by ring, h1, h2, mul_one]; field_simp; linear_combination E * (a + 1) * (b + 1) * hab
private theorem comparable_pair_sum_sinh {k M : ℝ} (hM : 0 ≤ M)
    (hsh : IsUniformlyComparableOn (Set.Ioi (0 : ℝ)) (fun u ↦ Real.sinh (k * u))
      (fun u ↦ (u / (u + 1)) * Real.exp (k * u))) (a b c d φ : E₂ × E₂ → ℝ)
    (hpos : ∀ x y : E₂, 0 < x 1 → x 1 < x 0 → 0 < y 1 → y 1 < y 0 →
      0 < a (x, y) ∧ 0 < b (x, y) ∧ 0 < c (x, y) ∧ 0 < d (x, y))
    (hab : ∀ q, c q * d q = a q * b q) (h1 : ∀ q, k * a q + k * b q + -⟪q.1, q.2⟫_ℝ = 0)
    (hφ_eq : ∀ q, φ q = (a q + 1) / (c q + 1) * ((b q + 1) / (d q + 1)) *
      Real.exp (k * c q + k * d q + -⟪q.1, q.2⟫_ℝ))
    (hφ_pos : ∀ q, q.1 ∈ dihedralChamber 4 → q.2 ∈ dihedralChamber 4 → 0 < φ q)
    (hφ_le : ∀ q, q.1 ∈ dihedralChamber 4 → q.2 ∈ dihedralChamber 4 → φ q ≤ M) :
    IsUniformlyComparableOn {q : E₂ × E₂ | q.1 ∈ dihedralChamber 4 ∧ q.2 ∈ dihedralChamber 4}
      (fun q ↦ Real.exp (-⟪q.1, q.2⟫_ℝ) * (Real.sinh (k * a q) * Real.sinh (k * b q) +
        Real.sinh (k * c q) * Real.sinh (k * d q)))
      (fun q ↦ (a q / (a q + 1)) * (b q / (b q + 1))) := by
  let S := {q : E₂ × E₂ | q.1 ∈ dihedralChamber 4 ∧ q.2 ∈ dihedralChamber 4}
  have hp : ∀ q ∈ S, 0 < a q ∧ 0 < b q ∧ 0 < c q ∧ 0 < d q := fun q hq ↦
    hpos q.1 q.2 (mem_dihedralChamber_four_iff.mp hq.1).1 (mem_dihedralChamber_four_iff.mp hq.1).2
      (mem_dihedralChamber_four_iff.mp hq.2).1 (mem_dihedralChamber_four_iff.mp hq.2).2
  have hleft : IsUniformlyComparableOn S
      (fun q ↦ Real.exp (-⟪q.1, q.2⟫_ℝ) * (Real.sinh (k * a q) * Real.sinh (k * b q) +
        Real.sinh (k * c q) * Real.sinh (k * d q)))
      (fun q ↦ (a q / (a q + 1)) * (b q / (b q + 1)) * (1 + φ q)) := by
    refine (IsUniformlyComparableOn.congr (fun _ _ ↦ mul_comm _ _) (fun q hq ↦ ?_)).mp <|
      (isUniformlyComparableOn_add
        ((hsh.comp_mapsTo fun q hq ↦ (hp q hq).1).mul (hsh.comp_mapsTo fun q hq ↦ (hp q hq).2.1))
        ((hsh.comp_mapsTo fun q hq ↦ (hp q hq).2.2.1).mul
          (hsh.comp_mapsTo fun q hq ↦ (hp q hq).2.2.2))).mul
        (IsUniformlyComparableOn.refl (S := S) fun q _ ↦ Real.exp_pos (-⟪q.1, q.2⟫_ℝ))
    obtain ⟨ha, hb, hc, hd⟩ := hp q hq; rw [hφ_eq q]
    exact rat_exp_pair_factor (by linarith) (by linarith) (by linarith) (by linarith) (hab q)
      (by rw [← Real.exp_add, ← Real.exp_add, h1 q, Real.exp_zero])
      (by rw [← Real.exp_add, ← Real.exp_add])
  have h1φ : IsUniformlyComparableOn S (fun q ↦ 1 + φ q) (fun _ ↦ 1) :=
    ⟨1 + M, by linarith, fun q hq ↦ ⟨zero_lt_one,
      by linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ 1 + M), hφ_pos q hq.1 hq.2],
      by linarith [hφ_le q hq.1 hq.2]⟩⟩
  have hmul := (IsUniformlyComparableOn.refl (S := S)
    (X := fun q ↦ (a q / (a q + 1)) * (b q / (b q + 1))) fun q hq ↦
      mul_pos (div_pos (hp q hq).1 (by linarith [(hp q hq).1]))
        (div_pos (hp q hq).2.1 (by linarith [(hp q hq).2.1]))).mul h1φ
  exact hleft.trans ((IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) (fun _ _ ↦ mul_one _)).mp hmul)

private theorem mul_mul_lt_of_lt_one (C : ℝ) {a b e : ℝ}
    (ha0 : 0 < a) (hb0 : 0 < b) (ha : a < C) (hb : b < 1) (he : e < 1) : a * b * e < C :=
  ((mul_lt_mul_of_pos_left he (mul_pos ha0 hb0)).trans_eq (mul_one _)).trans
    (((mul_lt_mul_of_pos_left hb ha0).trans_eq (mul_one _)).trans ha)
private theorem psi_scale_arg {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) (a b : ℝ) :
    (lam * a) * (lam * b) / (2 * (lam ^ 2 * t)) = a * b / (2 * t) := by
  have hl : lam ≠ 0 := hlam.ne'; have ht0 : t ≠ 0 := ht.ne'; field_simp
private theorem scale_mem_dihedralChamber_four {t : ℝ} (ht : 0 < t) {x : E₂}
    (hx : x ∈ dihedralChamber 4) : (Real.sqrt (2 * t))⁻¹ • x ∈ dihedralChamber 4 := by
  rw [mem_dihedralChamber_four_iff] at hx ⊢
  have hs : 0 < (Real.sqrt (2 * t))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  exact ⟨mul_pos hs hx.1, by simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith⟩

/-- Parabolic homogeneity scaling of `weylEtaHeatKernel` on `dihedralRootSystem 4` to $t = 1/2$. -/
theorem weylEtaHeatKernel_dihedralFour_scale_half
    (η : weylGroup (dihedralRootSystem 4) →* ℤˣ) {t : ℝ} (ht : 0 < t) (x y : E₂) :
    weylEtaHeatKernel (dihedralRootSystem 4) η t x y =
      (2 * t)⁻¹ * weylEtaHeatKernel (dihedralRootSystem 4) η (1 / 2)
        ((Real.sqrt (2 * t))⁻¹ • x) ((Real.sqrt (2 * t))⁻¹ • y) := by
  let lam : ℝ := Real.sqrt (2 * t); have hlam : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hsq : t = lam ^ 2 * (1 / 2) := by dsimp [lam]; rw [Real.sq_sqrt (by positivity)]; ring
  conv_lhs => rw [hsq,
    show x = lam • (lam⁻¹ • x) by rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul],
    show y = lam • (lam⁻¹ • y) by rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]]
  rw [weylEtaHeatKernel_smul η hlam (by norm_num : (0 : ℝ) < 1 / 2), finrank_euclideanSpace_fin]
  congr 1; rw [show (-(2 : ℕ) : ℝ) = -2 by norm_num, Real.rpow_neg hlam.le, Real.rpow_two]
  dsimp [lam]; rw [Real.sq_sqrt (by positivity)]

private theorem global_dihedralFour_of_half
    {K : ℝ → E₂ → E₂ → ℝ} {Ψ : ℝ → E₂ → E₂ → ℝ} (A B : E₂ → E₂ → ℝ)
    (hK : ∀ {t : ℝ}, 0 < t → ∀ x y, K t x y =
      4 * TauCeti.heatKernel t (x - y) * Real.exp (-⟪x, y⟫_ℝ / (2 * t)) * Ψ t x y)
    (hΨ : ∀ lam t : ℝ, 0 < lam → 0 < t → ∀ x y, Ψ (lam ^ 2 * t) (lam • x) (lam • y) = Ψ t x y)
    (hA_pos : ∀ {x y}, x ∈ dihedralChamber 4 → y ∈ dihedralChamber 4 → 0 < A x y)
    (hA_hom : ∀ lam : ℝ, 0 < lam → ∀ x y, A (lam • x) (lam • y) = lam ^ 2 * A x y)
    (hB_pos : ∀ {x y}, x ∈ dihedralChamber 4 → y ∈ dihedralChamber 4 → 0 < B x y)
    (hB_hom : ∀ lam : ℝ, 0 < lam → ∀ x y, B (lam • x) (lam • y) = lam ^ 2 * B x y)
    (hhalf : IsUniformlyComparableOn
      {q : E₂ × E₂ | q.1 ∈ dihedralChamber 4 ∧ q.2 ∈ dihedralChamber 4}
      (fun q ↦ Real.exp (-⟪q.1, q.2⟫_ℝ) * Ψ (1 / 2) q.1 q.2)
      (fun q ↦ (A q.1 q.2 / (A q.1 q.2 + 1)) * (B q.1 q.2 / (B q.1 q.2 + 1)))) :
    IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 4 ∧ p.2.1 ∈ dihedralChamber 4 ∧ 0 < p.2.2}
      (fun p ↦ K p.2.2 p.1 p.2.1)
      (fun p ↦ (A p.1 p.2.1 / (A p.1 p.2.1 + p.2.2)) *
        (B p.1 p.2.1 / (B p.1 p.2.1 + p.2.2)) * TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) := by
  let S := {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 4 ∧ p.2.1 ∈ dihedralChamber 4 ∧ 0 < p.2.2}
  let sc : E₂ × E₂ × ℝ → E₂ × E₂ :=
    fun p ↦ ((Real.sqrt (2 * p.2.2))⁻¹ • p.1, (Real.sqrt (2 * p.2.2))⁻¹ • p.2.1)
  have hsc (F : E₂ → E₂ → ℝ)
      (hFp : ∀ {x y}, x ∈ dihedralChamber 4 → y ∈ dihedralChamber 4 → 0 < F x y)
      (hFh : ∀ lam : ℝ, 0 < lam → ∀ x y, F (lam • x) (lam • y) = lam ^ 2 * F x y) :
      IsUniformlyComparableOn S (fun p ↦ F (sc p).1 (sc p).2 / (F (sc p).1 (sc p).2 + 1))
        (fun p ↦ F p.1 p.2.1 / (F p.1 p.2.1 + p.2.2)) := by
    refine (IsUniformlyComparableOn.congr (fun p hp ↦ ?_) (fun _ _ ↦ rfl)).mp
      ((isUniformlyComparableOn_div_add_const_mul (c := 2) two_pos).comp_mapsTo
        (f := fun p : E₂ × E₂ × ℝ ↦ (F p.1 p.2.1, p.2.2)) (T := S)
        fun p hp ↦ ⟨hFp hp.1 hp.2.1, hp.2.2⟩)
    have ht : 0 < p.2.2 := hp.2.2; have ht0 : p.2.2 ≠ 0 := ht.ne'
    dsimp only [sc]; rw [hFh _ (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) p.1 p.2.1,
      inv_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hred : IsUniformlyComparableOn S
      (fun p ↦ Real.exp (-⟪p.1, p.2.1⟫_ℝ / (2 * p.2.2)) * Ψ p.2.2 p.1 p.2.1)
      (fun p ↦ (A p.1 p.2.1 / (A p.1 p.2.1 + p.2.2)) * (B p.1 p.2.1 / (B p.1 p.2.1 + p.2.2))) := by
    refine (IsUniformlyComparableOn.congr (fun p hp ↦ ?_) (fun _ _ ↦ rfl)).mp
      ((hhalf.comp_mapsTo (f := sc) (T := S) fun p hp ↦
        ⟨scale_mem_dihedralChamber_four hp.2.2 hp.1,
          scale_mem_dihedralChamber_four hp.2.2 hp.2.1⟩).trans
        ((hsc A hA_pos hA_hom).mul (hsc B hB_pos hB_hom)))
    have ht : 0 < p.2.2 := hp.2.2; have hs := Real.sqrt_pos.mpr (by positivity : 0 < 2 * p.2.2)
    have hΨ_eq : Ψ p.2.2 p.1 p.2.1 = Ψ (1 / 2) (sc p).1 (sc p).2 := by
      conv_lhs => rw [show p.2.2 = (Real.sqrt (2 * p.2.2)) ^ 2 * (1 / 2) by
          rw [Real.sq_sqrt (by positivity)]; ring,
        show p.1 = Real.sqrt (2 * p.2.2) • (sc p).1 by
          dsimp [sc]; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul],
        show p.2.1 = Real.sqrt (2 * p.2.2) • (sc p).2 by
          dsimp [sc]; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]]
      exact hΨ _ _ hs (by norm_num) (sc p).1 (sc p).2
    rw [show -⟪(sc p).1, (sc p).2⟫_ℝ = -⟪p.1, p.2.1⟫_ℝ / (2 * p.2.2) by
      dsimp [sc]; rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv,
        ← sq, Real.sq_sqrt (by positivity)]; ring, hΨ_eq]
  exact (IsUniformlyComparableOn.congr (fun p hp ↦ by rw [hK hp.2.2]; ring) (fun _ _ ↦ rfl)).mp <|
    (hred.mul (IsUniformlyComparableOn.refl (S := S)
      fun p hp ↦ TauCeti.heatKernel_pos hp.2.2 (p.1 - p.2.1))).const_mul_left (c := 4) (by norm_num)

private theorem dihedralSimpleRoot_four_coords :
    ((dihedralSimpleRoot1 4) 0 = 0 ∧ 0 < (dihedralSimpleRoot1 4) 1) ∧
      (0 < (dihedralSimpleRoot2 4) 0 ∧ (dihedralSimpleRoot2 4) 1 = -(dihedralSimpleRoot2 4) 0) := by
  have hR := isFiniteEuclideanRootSystem_dihedralRootSystem (by decide : 1 ≤ 4)
  have hx₀ := dihedralAxisVec_notMem_weylWallUnion (by decide : 1 ≤ 4)
  have hS := weylSimpleRoots_dihedralRootSystem_of_two_le (by decide : 2 ≤ 4)
  set v₁ := dihedralSimpleRoot1 4; set v₂ := dihedralSimpleRoot2 4
  have hcl (a b : ℝ) (h1 : 0 ≤ b) (h2 : b ≤ a) :
      0 ≤ a * v₁ 0 + b * v₁ 1 ∧ 0 ≤ a * v₂ 0 + b * v₂ 1 := by
    have hm := (mem_closure_weylChamber_iff_weylSimpleRoots hR hx₀).mp ((dihedralChamber_def 4) ▸
      (mem_closure_dihedralChamber_four_iff (x := WithLp.toLp 2 ![a, b])).mpr ⟨h1, h2⟩)
    rw [hS] at hm
    exact ⟨by rw [← inner_toLp_two]; exact hm _ (Or.inl rfl),
      by rw [← inner_toLp_two]; exact hm _ (Or.inr rfl)⟩
  have hch (a b : ℝ) : (0 < b ∧ b < a) ↔ 0 < a * v₁ 0 + b * v₁ 1 ∧ 0 < a * v₂ 0 + b * v₂ 1 := by
    have h1 : (WithLp.toLp 2 ![a, b] : E₂) ∈ dihedralChamber 4 ↔ 0 < b ∧ b < a :=
      mem_dihedralChamber_four_iff
    have h2 : (WithLp.toLp 2 ![a, b] : E₂) ∈ dihedralChamber 4 ↔
        0 < ⟪WithLp.toLp 2 ![a, b], v₁⟫_ℝ ∧ 0 < ⟪WithLp.toLp 2 ![a, b], v₂⟫_ℝ := by
      rw [dihedralChamber_def, mem_weylChamber_iff_weylSimpleRoots hR hx₀, hS]
      exact ⟨fun h ↦ ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩,
        fun ⟨ha, hb⟩ α hα ↦ hα.elim (fun he ↦ he ▸ ha) fun he ↦ he ▸ hb⟩
    simpa only [inner_toLp_two] using h1.symm.trans h2
  obtain ⟨hv1_0, hv2_0⟩ := hcl 1 0 le_rfl zero_le_one
  obtain ⟨hv1_s, hv2_s⟩ := hcl 1 1 zero_le_one le_rfl
  obtain ⟨hw1, hw2⟩ := (hch 2 1).mp ⟨by norm_num, by norm_num⟩
  have hzero0 : v₁ 0 = 0 ∨ v₂ 0 = 0 := by
    by_contra! hne; have h1 := lt_of_le_of_ne' (by linarith : 0 ≤ v₁ 0) hne.1
    have h2 := lt_of_le_of_ne' (by linarith : 0 ≤ v₂ 0) hne.2
    linarith [((hch 1 0).mpr ⟨by linarith, by linarith⟩).1]
  have hzeros : v₁ 0 + v₁ 1 = 0 ∨ v₂ 0 + v₂ 1 = 0 := by
    by_contra! hne; have h1 := lt_of_le_of_ne' (by linarith : 0 ≤ v₁ 0 + v₁ 1) hne.1
    have h2 := lt_of_le_of_ne' (by linarith : 0 ≤ v₂ 0 + v₂ 1) hne.2
    linarith [((hch 1 1).mpr ⟨by linarith, by linarith⟩).2]
  have hv2_ne : v₂ 0 ≠ 0 := fun h0 ↦ by
    have hker0 := weylEtaHeatKernel_eq_zero_of_mem_weylWall dihedralSimpleRoot2_four_mem
      dihedralFourSignN1_simpleRoot2 1 (x := WithLp.toLp 2 ![1, 0])
      (by rw [mem_weylWall_iff, inner_toLp_two]; linarith) (WithLp.toLp 2 ![2, 1])
    have hpos : 0 < weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN1 1
        (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![2, 1]) := by
      rw [weylEtaHeatKernel_dihedralFourSignN1_eq one_pos, dihedralFourPsiN1_eq_sum_sinh]
      refine mul_pos (four_heat_exp_pos one_pos _ _) ?_
      change 0 < Real.sinh ((1 + 0) * (2 + 1) / (4 * 1)) * Real.sinh ((1 - 0) * (2 - 1) / (4 * 1)) +
        Real.sinh ((1 + 0) * (2 - 1) / (4 * 1)) * Real.sinh ((1 - 0) * (2 + 1) / (4 * 1))
      norm_num; positivity
    linarith
  have hv1_eq : v₁ 0 = 0 := hzero0.resolve_right hv2_ne
  have hv2_sum : v₂ 0 + v₂ 1 = 0 := hzeros.resolve_left (by linarith)
  exact ⟨⟨hv1_eq, by linarith⟩, ⟨by linarith, by linarith⟩⟩
private theorem neumann_of_facetInterior_dihedralFour {η : weylGroup (dihedralRootSystem 4) →* ℤˣ}
    {α : E₂} (hα : α ∈ dihedralRootSystem 4)
    (hη : η ⟨weylReflection α, weylReflection_mem_weylGroup hα⟩ = 1) (t : ℝ) {x : E₂}
    (hx : x ∈ weylFacetInterior (dihedralRootSystem 4) (dihedralAxisVec 4) α) (y : E₂) :
    fderiv ℝ (fun z ↦ weylEtaHeatKernel (dihedralRootSystem 4) η t z y) x α = 0 :=
  fderiv_weylEtaHeatKernel_apply_eq_zero_of_mem_weylFacet
    (isFiniteEuclideanRootSystem_dihedralRootSystem (by decide)) hα hη t
    (weylFacetInterior_subset_weylFacet (isFiniteEuclideanRootSystem_dihedralRootSystem (by decide))
      (dihedralAxisVec_notMem_weylWallUnion (by decide)) _ hx) y
end HomogeneityHelpers

/-! ### Section 4.1: Estimates and boundary behavior of $p_t^{\eta_{\mathcal{N}_2}, C_+^{(4)}}$ -/
section Proposition4_1
/-- Auxiliary function $\phi_2(x, y)$ (`L465`) in the proof of Proposition 4.1. -/
noncomputable def dihedralFourPhi2 (x y : E₂) : ℝ :=
  ((x 0 * y 0 + 1) / (x 1 * y 0 + 1)) * ((x 1 * y 1 + 1) / (x 0 * y 1 + 1)) *
    Real.exp (-((x 0 - x 1) * (y 0 - y 1)))
theorem dihedralFourPhi2_def (x y : E₂) : dihedralFourPhi2 x y =
    ((x 0 * y 0 + 1) / (x 1 * y 0 + 1)) * ((x 1 * y 1 + 1) / (x 0 * y 1 + 1)) *
      Real.exp (-((x 0 - x 1) * (y 0 - y 1))) := by rfl

/-- Positivity and 3-case uniform upper bound $\phi_2(x, y) < 4$ (`L469–485`) on $C_+^{(4)}$. -/
theorem dihedralFourPhi2_pos {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) : 0 < dihedralFourPhi2 x y := by
  rw [mem_dihedralChamber_four_iff] at hx hy; obtain ⟨hx1, hx10⟩ := hx; obtain ⟨hy1, hy10⟩ := hy
  rw [dihedralFourPhi2_def]; have hx0 := hx1.trans hx10; have hy0 := hy1.trans hy10; positivity
theorem dihedralFourPhi2_lt_four {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) : dihedralFourPhi2 x y < 4 := by
  rw [mem_dihedralChamber_four_iff] at hx hy; obtain ⟨hx1, hx10⟩ := hx; obtain ⟨hy1, hy10⟩ := hy
  have hx0 := hx1.trans hx10; have hy0 := hy1.trans hy10
  have hexp_lt := Real.exp_lt_one_iff.mpr (by nlinarith : -((x 0 - x 1) * (y 0 - y 1)) < 0)
  rw [dihedralFourPhi2_def]
  rcases le_or_gt (x 0 / 2) (x 1) with hx_half | hx_half
  · exact (mul_mul_lt_of_lt_one 2 (by positivity) (by positivity)
      ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
      ((div_lt_one (by positivity)).mpr (by nlinarith)) hexp_lt).trans (by norm_num)
  · rcases le_or_gt (y 0 / 2) (y 1) with hy_half | hy_half
    · rw [show (x 0 * y 0 + 1) / (x 1 * y 0 + 1) * ((x 1 * y 1 + 1) / (x 0 * y 1 + 1)) =
        (x 0 * y 0 + 1) / (x 0 * y 1 + 1) * ((x 1 * y 1 + 1) / (x 1 * y 0 + 1)) by ring]
      exact (mul_mul_lt_of_lt_one 2 (by positivity) (by positivity)
        ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
        ((div_lt_one (by positivity)).mpr (by nlinarith)) hexp_lt).trans (by norm_num)
    · have hp := (mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr
          (by nlinarith : x 1 * y 1 + 1 < x 0 * y 1 + 1))
        (by positivity : 0 < (x 0 * y 0 + 1) / (x 1 * y 0 + 1))).trans
        ((mul_one _).trans_lt (div_lt_self (by positivity) (by nlinarith)))
      have hexp_bd : (x 0 * y 0 + 1) * Real.exp (-(x 0 * y 0 / 4)) ≤ 4 := by
        have he := Real.add_one_lt_exp (show (x 0 * y 0 / 4 : ℝ) ≠ 0 by positivity)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; nlinarith
      exact (mul_lt_mul_of_pos_right hp (Real.exp_pos _)).trans_le
        ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)).trans
          hexp_bd)

/-- Reduced $t = 1 / 2$ comparability (`L451–453`) for $\Psi_{1/2, \mathcal{N}_2}$. -/
theorem isUniformlyComparableOn_dihedralFourPsiN2_half :
    IsUniformlyComparableOn {q : E₂ × E₂ | q.1 ∈ dihedralChamber 4 ∧ q.2 ∈ dihedralChamber 4}
      (fun q ↦ Real.exp (-⟪q.1, q.2⟫_ℝ) * dihedralFourPsiN2 (1 / 2) q.1 q.2)
      (fun q ↦ (q.1 0 * q.2 0 / (q.1 0 * q.2 0 + 1)) * (q.1 1 * q.2 1 / (q.1 1 * q.2 1 + 1))) :=
  (IsUniformlyComparableOn.congr (fun q _ ↦ by rw [dihedralFourPsiN2_def]; norm_num)
    (fun _ _ ↦ rfl)).mp <| comparable_pair_sum_sinh (k := 1) (M := 4) (by norm_num)
    (by simpa only [one_mul] using dihedralFour_sinh_comparable)
    (fun q ↦ q.1 0 * q.2 0) (fun q ↦ q.1 1 * q.2 1) (fun q ↦ q.1 1 * q.2 0) (fun q ↦ q.1 0 * q.2 1)
    (fun q ↦ dihedralFourPhi2 q.1 q.2)
    (fun _ _ _ _ _ _ ↦ ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩)
    (fun _ ↦ by ring) (fun q ↦ by rw [fin_two_inner]; ring)
    (fun q ↦ by rw [dihedralFourPhi2_def, fin_two_inner]; congr 2; ring)
    (fun _ ↦ dihedralFourPhi2_pos) (fun _ h1 h2 ↦ (dihedralFourPhi2_lt_four h1 h2).le)

/-- **Proposition 4.1** (`\label{pro:N2}`, `\eqref{XY}`): genuinely sharp global estimate for
$p_t^{\eta_{\mathcal{N}_2}, C_+^{(4)}}(x, y)$ uniformly in $x, y \in C_+^{(4)}$ and $t > 0$. -/
theorem isUniformlyComparableOn_weylEtaHeatKernel_dihedralFourSignN2 :
    IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 4 ∧ p.2.1 ∈ dihedralChamber 4 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN2 p.2.2 p.1 p.2.1)
      (fun p ↦ ((p.1 0 * p.2.1 0) / (p.1 0 * p.2.1 0 + p.2.2)) *
        ((p.1 1 * p.2.1 1) / (p.1 1 * p.2.1 1 + p.2.2)) *
        TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) :=
  global_dihedralFour_of_half (fun x y ↦ x 0 * y 0) (fun x y ↦ x 1 * y 1)
    (fun ht x y ↦ weylEtaHeatKernel_dihedralFourSignN2_eq ht x y)
    (fun _ _ hlam ht _ _ ↦ by
      simp only [dihedralFourPsiN2_def, PiLp.smul_apply, smul_eq_mul, psi_scale_arg hlam ht])
    (fun hx hy ↦ by rw [mem_dihedralChamber_four_iff] at hx hy; nlinarith [hx.1, hx.2, hy.1, hy.2])
    (fun _ _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    (fun hx hy ↦ by rw [mem_dihedralChamber_four_iff] at hx hy; exact mul_pos hx.1 hy.1)
    (fun _ _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    isUniformlyComparableOn_dihedralFourPsiN2_half

/-- Boundary rays and behavior (`L488–489`) of $p_t^{\mathcal{N}_2}$ on $\partial C_+^{(4)}$
($t > 0$). -/
theorem rayX0_mem_weylFacet_dihedralFour {s : ℝ} (hs : 0 ≤ s) :
    WithLp.toLp 2 ![s, 0] ∈
      weylFacet (dihedralRootSystem 4) (dihedralAxisVec 4) (dihedralSimpleRoot1 4) := by
  rw [mem_weylFacet_iff, ← dihedralChamber_def, mem_closure_dihedralChamber_four_iff,
    inner_toLp_two, dihedralSimpleRoot_four_coords.1.1]; exact ⟨⟨le_rfl, hs⟩, by ring⟩
theorem rayDiag_mem_weylFacetInterior_dihedralFour {s : ℝ} (hs : 0 < s) :
    WithLp.toLp 2 ![s, s] ∈
      weylFacetInterior (dihedralRootSystem 4) (dihedralAxisVec 4) (dihedralSimpleRoot2 4) := by
  rw [mem_weylFacetInterior_iff, weylSimpleRoots_dihedralRootSystem_of_two_le (by decide)]
  refine ⟨by rw [inner_toLp_two, dihedralSimpleRoot_four_coords.2.2]; ring, fun β hβ hne ↦ ?_⟩
  rcases hβ with rfl | rfl
  · rw [inner_toLp_two, dihedralSimpleRoot_four_coords.1.1, mul_zero, zero_add]
    exact mul_pos hs dihedralSimpleRoot_four_coords.1.2
  · exact absurd rfl hne
theorem weylEtaHeatKernel_dihedralFourSignN2_eq_zero_ray {s : ℝ} (_hs : 0 ≤ s) {t : ℝ} (ht : 0 < t)
    (y : E₂) :
    weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN2 t (WithLp.toLp 2 ![s, 0]) y = 0 ∧
      dihedralFourPsiN2 t (WithLp.toLp 2 ![s, 0]) y = 0 := by
  have hpsi : dihedralFourPsiN2 t (WithLp.toLp 2 ![s, 0]) y = 0 := by
    rw [dihedralFourPsiN2_def]
    change Real.sinh (s * y 0 / (2 * t)) * Real.sinh (0 * y 1 / (2 * t)) +
      Real.sinh (0 * y 0 / (2 * t)) * Real.sinh (s * y 1 / (2 * t)) = 0
    simp
  refine ⟨?_, hpsi⟩
  rw [weylEtaHeatKernel_dihedralFourSignN2_eq ht, hpsi, mul_zero]
theorem weylEtaHeatKernel_dihedralFourSignN2_pos_diag {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : E₂} (hy : y ∈ dihedralChamber 4) :
    0 < weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN2 t (WithLp.toLp 2 ![s, s]) y ∧
      fderiv ℝ (fun z ↦ weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN2 t z y)
        (WithLp.toLp 2 ![s, s]) (dihedralSimpleRoot2 4) = 0 := by
  rw [mem_dihedralChamber_four_iff] at hy; obtain ⟨hy1, hy10⟩ := hy; have hy0 := hy1.trans hy10
  refine ⟨?_, neumann_of_facetInterior_dihedralFour dihedralSimpleRoot2_four_mem
    dihedralFourSignN2_simpleRoot2 t (rayDiag_mem_weylFacetInterior_dihedralFour hs) y⟩
  rw [weylEtaHeatKernel_dihedralFourSignN2_eq ht, dihedralFourPsiN2_def]
  refine mul_pos (four_heat_exp_pos ht _ _) ?_
  change 0 < Real.sinh (s * y 0 / (2 * t)) * Real.sinh (s * y 1 / (2 * t)) +
    Real.sinh (s * y 0 / (2 * t)) * Real.sinh (s * y 1 / (2 * t))
  exact add_mul_sinh_pos (by positivity) (by positivity) (by positivity) (by positivity)
end Proposition4_1

/-! ### Section 4.2: Estimates and boundary behavior of $p_t^{\eta_{\mathcal{N}_1}, C_+^{(4)}}$ -/
section Proposition4_2
/-- Auxiliary function $\phi_1(x, y)$ (`L524`) in the proof of Proposition 4.2. -/
noncomputable def dihedralFourPhi1 (x y : E₂) : ℝ :=
  (((x 0 + x 1) * (y 0 + y 1) + 1) / ((x 0 + x 1) * (y 0 - y 1) + 1)) *
    (((x 0 - x 1) * (y 0 - y 1) + 1) / ((x 0 - x 1) * (y 0 + y 1) + 1)) *
    Real.exp (-(2 * x 1 * y 1))
theorem dihedralFourPhi1_def (x y : E₂) : dihedralFourPhi1 x y =
    (((x 0 + x 1) * (y 0 + y 1) + 1) / ((x 0 + x 1) * (y 0 - y 1) + 1)) *
      (((x 0 - x 1) * (y 0 - y 1) + 1) / ((x 0 - x 1) * (y 0 + y 1) + 1)) *
      Real.exp (-(2 * x 1 * y 1)) := by rfl

/-- Positivity and 3-case uniform upper bound $\phi_1(x, y) < 8$ (`L528–544`) on $C_+^{(4)}$. -/
theorem dihedralFourPhi1_pos {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) : 0 < dihedralFourPhi1 x y := by
  rw [mem_dihedralChamber_four_iff] at hx hy; rw [dihedralFourPhi1_def]
  exact mul_pos (mul_pos (div_pos (by nlinarith) (by nlinarith))
    (div_pos (by nlinarith) (by nlinarith))) (Real.exp_pos _)
theorem dihedralFourPhi1_lt_eight {x y : E₂}
    (hx : x ∈ dihedralChamber 4) (hy : y ∈ dihedralChamber 4) : dihedralFourPhi1 x y < 8 := by
  rw [mem_dihedralChamber_four_iff] at hx hy; obtain ⟨hx1, hx10⟩ := hx; obtain ⟨hy1, hy10⟩ := hy
  have hx0 := hx1.trans hx10; have hy0 := hy1.trans hy10
  have hexp_lt : Real.exp (-(2 * x 1 * y 1)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [dihedralFourPhi1_def]
  have hv2 : ((x 0 - x 1) * (y 0 - y 1) + 1) / ((x 0 - x 1) * (y 0 + y 1) + 1) < 1 :=
    (div_lt_one (by nlinarith)).mpr (by nlinarith)
  rcases lt_or_ge (y 1) (y 0 / 2) with hy_half | hy_half
  · exact (mul_mul_lt_of_lt_one 4 (div_pos (by nlinarith) (by nlinarith))
      (div_pos (by nlinarith) (by nlinarith))
      ((div_lt_iff₀ (by nlinarith)).mpr (by nlinarith)) hv2 hexp_lt).trans (by norm_num)
  · rcases lt_or_ge (x 1) (x 0 / 2) with hx_half | hx_half
    · rw [show ((x 0 + x 1) * (y 0 + y 1) + 1) / ((x 0 + x 1) * (y 0 - y 1) + 1) *
          (((x 0 - x 1) * (y 0 - y 1) + 1) / ((x 0 - x 1) * (y 0 + y 1) + 1)) =
          ((x 0 + x 1) * (y 0 + y 1) + 1) / ((x 0 - x 1) * (y 0 + y 1) + 1) *
          (((x 0 - x 1) * (y 0 - y 1) + 1) / ((x 0 + x 1) * (y 0 - y 1) + 1)) by ring]
      exact (mul_mul_lt_of_lt_one 4 (div_pos (by nlinarith) (by nlinarith))
        (div_pos (by nlinarith) (by nlinarith)) ((div_lt_iff₀ (by nlinarith)).mpr (by nlinarith))
        ((div_lt_one (by nlinarith)).mpr (by nlinarith)) hexp_lt).trans (by norm_num)
    · have hp := (mul_lt_mul_of_pos_left hv2
          (div_pos (by nlinarith) (by nlinarith) :
            0 < ((x 0 + x 1) * (y 0 + y 1) + 1) / ((x 0 + x 1) * (y 0 - y 1) + 1))).trans
        ((mul_one _).trans_lt ((div_lt_self (by nlinarith) (by nlinarith)).trans
          (by nlinarith : (x 0 + x 1) * (y 0 + y 1) + 1 < 4 * (x 0 * y 0 + 1))))
      have hexp_bd : 4 * (x 0 * y 0 + 1) * Real.exp (-(2 * x 1 * y 1)) ≤ 8 := by
        have he := Real.add_one_le_exp (2 * x 1 * y 1)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; nlinarith
      exact (mul_lt_mul_of_pos_right hp (Real.exp_pos _)).trans_le hexp_bd

/-- Equivalence `((x₀ + x₁)(y₀ + y₁)) / ((x₀ + x₁)(y₀ + y₁) + 1) ≃ (x₀ y₀) / (x₀ y₀ + 1)` on
$C_+^{(4)} \times C_+^{(4)}$ (`L520`). -/
theorem isUniformlyComparableOn_sum_mul_div_add_one :
    IsUniformlyComparableOn {q : E₂ × E₂ | q.1 ∈ dihedralChamber 4 ∧ q.2 ∈ dihedralChamber 4}
      (fun q ↦ ((q.1 0 + q.1 1) * (q.2 0 + q.2 1)) / ((q.1 0 + q.1 1) * (q.2 0 + q.2 1) + 1))
      (fun q ↦ (q.1 0 * q.2 0) / (q.1 0 * q.2 0 + 1)) := by
  refine isUniformlyComparableOn_div_add_of_comparable ⟨4, by norm_num, fun q hq ↦ ?_⟩
    fun _ _ ↦ zero_lt_one
  rw [Set.mem_ofPred_eq, mem_dihedralChamber_four_iff, mem_dihedralChamber_four_iff] at hq
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Reduced $t = 1 / 2$ comparability (`L504–506`) for $\Psi_{1/2, \mathcal{N}_1}$. -/
theorem isUniformlyComparableOn_dihedralFourPsiN1_half :
    IsUniformlyComparableOn {q : E₂ × E₂ | q.1 ∈ dihedralChamber 4 ∧ q.2 ∈ dihedralChamber 4}
      (fun q ↦ Real.exp (-⟪q.1, q.2⟫_ℝ) * dihedralFourPsiN1 (1 / 2) q.1 q.2)
      (fun q ↦ (q.1 0 * q.2 0 / (q.1 0 * q.2 0 + 1)) *
        ((q.1 0 - q.1 1) * (q.2 0 - q.2 1) / ((q.1 0 - q.1 1) * (q.2 0 - q.2 1) + 1))) := by
  refine ((IsUniformlyComparableOn.congr (fun q _ ↦ by
      rw [dihedralFourPsiN1_eq_sum_sinh]; congr 1; ring_nf) (fun _ _ ↦ rfl)).mp <|
    comparable_pair_sum_sinh (k := 1 / 2) (M := 8) (by norm_num) isUniformlyComparableOn_sinh_half
      (fun q ↦ (q.1 0 + q.1 1) * (q.2 0 + q.2 1)) (fun q ↦ (q.1 0 - q.1 1) * (q.2 0 - q.2 1))
      (fun q ↦ (q.1 0 + q.1 1) * (q.2 0 - q.2 1)) (fun q ↦ (q.1 0 - q.1 1) * (q.2 0 + q.2 1))
      (fun q ↦ dihedralFourPhi1 q.1 q.2)
      (fun _ _ _ _ _ _ ↦ ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩)
      (fun _ ↦ by ring) (fun q ↦ by rw [fin_two_inner]; ring)
      (fun q ↦ by rw [dihedralFourPhi1_def, fin_two_inner]; congr 2; ring)
      (fun _ ↦ dihedralFourPhi1_pos) (fun _ h1 h2 ↦ (dihedralFourPhi1_lt_eight h1 h2).le)).trans
    (isUniformlyComparableOn_sum_mul_div_add_one.mul (IsUniformlyComparableOn.refl fun q hq ↦ by
      obtain ⟨_, h2⟩ := mem_dihedralChamber_four_iff.mp hq.1
      obtain ⟨_, h4⟩ := mem_dihedralChamber_four_iff.mp hq.2
      exact div_pos (by nlinarith) (by nlinarith)))

/-- **Proposition 4.2** (`\label{pro:N1}`, `\eqref{N1}`): genuinely sharp global estimate for
$p_t^{\eta_{\mathcal{N}_1}, C_+^{(4)}}(x, y)$ uniformly in $x, y \in C_+^{(4)}$ and $t > 0$. -/
theorem isUniformlyComparableOn_weylEtaHeatKernel_dihedralFourSignN1 :
    IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 4 ∧ p.2.1 ∈ dihedralChamber 4 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN1 p.2.2 p.1 p.2.1)
      (fun p ↦ ((p.1 0 * p.2.1 0) / (p.1 0 * p.2.1 0 + p.2.2)) *
        (((p.1 0 - p.1 1) * (p.2.1 0 - p.2.1 1)) /
          ((p.1 0 - p.1 1) * (p.2.1 0 - p.2.1 1) + p.2.2)) *
        TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) :=
  global_dihedralFour_of_half (fun x y ↦ x 0 * y 0) (fun x y ↦ (x 0 - x 1) * (y 0 - y 1))
    (fun ht x y ↦ weylEtaHeatKernel_dihedralFourSignN1_eq ht x y)
    (fun _ _ hlam ht _ _ ↦ by
      simp only [dihedralFourPsiN1_def, PiLp.smul_apply, smul_eq_mul, psi_scale_arg hlam ht])
    (fun hx hy ↦ by rw [mem_dihedralChamber_four_iff] at hx hy; nlinarith [hx.1, hx.2, hy.1, hy.2])
    (fun _ _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    (fun hx hy ↦ by rw [mem_dihedralChamber_four_iff] at hx hy; nlinarith [hx.2, hy.2])
    (fun _ _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    isUniformlyComparableOn_dihedralFourPsiN1_half

/-- Boundary rays and behavior (`L547`) of $p_t^{\mathcal{N}_1}$ on $\partial C_+^{(4)}$
($t > 0$). -/
theorem rayDiag_mem_weylFacet_dihedralFour {s : ℝ} (hs : 0 ≤ s) :
    WithLp.toLp 2 ![s, s] ∈
      weylFacet (dihedralRootSystem 4) (dihedralAxisVec 4) (dihedralSimpleRoot2 4) := by
  rw [mem_weylFacet_iff, ← dihedralChamber_def, mem_closure_dihedralChamber_four_iff,
    inner_toLp_two, dihedralSimpleRoot_four_coords.2.2]; exact ⟨⟨hs, le_rfl⟩, by ring⟩
theorem rayX0_mem_weylFacetInterior_dihedralFour {s : ℝ} (hs : 0 < s) :
    WithLp.toLp 2 ![s, 0] ∈
      weylFacetInterior (dihedralRootSystem 4) (dihedralAxisVec 4) (dihedralSimpleRoot1 4) := by
  rw [mem_weylFacetInterior_iff, weylSimpleRoots_dihedralRootSystem_of_two_le (by decide)]
  refine ⟨by rw [inner_toLp_two, dihedralSimpleRoot_four_coords.1.1]; ring, fun β hβ hne ↦ ?_⟩
  rcases hβ with rfl | rfl
  · exact absurd rfl hne
  · rw [inner_toLp_two, zero_mul, add_zero]; exact mul_pos hs dihedralSimpleRoot_four_coords.2.1
theorem weylEtaHeatKernel_dihedralFourSignN1_eq_zero_diag {s : ℝ} (_hs : 0 ≤ s) {t : ℝ} (ht : 0 < t)
    (y : E₂) :
    weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN1 t (WithLp.toLp 2 ![s, s]) y = 0 ∧
      dihedralFourPsiN1 t (WithLp.toLp 2 ![s, s]) y = 0 := by
  have hpsi : dihedralFourPsiN1 t (WithLp.toLp 2 ![s, s]) y = 0 := by
    rw [dihedralFourPsiN1_def]
    change Real.cosh (s * y 0 / (2 * t)) * Real.cosh (s * y 1 / (2 * t)) -
      Real.cosh (s * y 0 / (2 * t)) * Real.cosh (s * y 1 / (2 * t)) = 0
    ring
  refine ⟨?_, hpsi⟩
  rw [weylEtaHeatKernel_dihedralFourSignN1_eq ht, hpsi, mul_zero]
theorem weylEtaHeatKernel_dihedralFourSignN1_pos_ray {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {y : E₂} (hy : y ∈ dihedralChamber 4) :
    0 < weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN1 t (WithLp.toLp 2 ![s, 0]) y ∧
      fderiv ℝ (fun z ↦ weylEtaHeatKernel (dihedralRootSystem 4) dihedralFourSignN1 t z y)
        (WithLp.toLp 2 ![s, 0]) (dihedralSimpleRoot1 4) = 0 := by
  rw [mem_dihedralChamber_four_iff] at hy; obtain ⟨hy1, hy10⟩ := hy; have hy0 := hy1.trans hy10
  refine ⟨?_, neumann_of_facetInterior_dihedralFour dihedralSimpleRoot1_four_mem
    dihedralFourSignN1_simpleRoot1 t (rayX0_mem_weylFacetInterior_dihedralFour hs) y⟩
  rw [weylEtaHeatKernel_dihedralFourSignN1_eq ht, dihedralFourPsiN1_eq_sum_sinh]
  refine mul_pos (four_heat_exp_pos ht _ _) ?_
  have h0 : (WithLp.toLp 2 ![s, 0] : E₂) 0 = s := rfl
  have h1 : (WithLp.toLp 2 ![s, 0] : E₂) 1 = 0 := rfl
  rw [h0, h1, add_zero, sub_zero]
  exact add_mul_sinh_pos (by positivity) (div_pos (mul_pos hs (sub_pos.mpr hy10)) (by positivity))
    (div_pos (mul_pos hs (sub_pos.mpr hy10)) (by positivity)) (by positivity)
end Proposition4_2
end Papers.arxiv_2401_03957
