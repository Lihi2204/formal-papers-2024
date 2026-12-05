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
public import Papers.arxiv_2401_03957.DihedralThreeLarge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Sharp Dirichlet Heat Kernel Estimate on the Dihedral Weyl Chamber $I_2(3)$

Formalizes the Section 5 assembly and Theorem 1.2 (`\label{thm:1}`, `\eqref{sgn1}`) of
`arXiv:2401.03957v1` for `dihedralRootSystem 3` ($I_2(3)$) and `dihedralChamber 3` ($C_+^{(3)}$):
the prefactor-repaired method-of-images identity, Erratum 2 counterexample at $t = 1$ and
$x = y = (2, 0)$, the coordinate transformation `dihedralThreeVars` linking the Dirichlet heat
kernel to `dihedralThreeG`, strict positivity on $C_+^{(3)}$, boundary vanishing on
$\partial C_+^{(3)}$, the reduced equivalence `\eqref{est}`, Theorem 1.2 (`\eqref{sgn1}`),
long-time $t^{-4}$ decay, and a concrete non-vacuity witness.

## Main declarations

* `Papers.«arxiv-2401.03957».dihedralThreePhiDet`, `dihedralThreePhiDet_def`,
  `weylEtaHeatKernel_dihedralThree_det_eq`, `dihedralThree_prefactor_erratum_ne`.
* `Papers.«arxiv-2401.03957».dihedralThreeVars`, `dihedralThreeVars_def`,
  `dihedralChamber_three_coords`, `dihedralThreeVars_mem_truncLayer`,
  `dihedralThreePhiDet_eq_exp_mul_smallS`, `dihedralThreePhiDet_eq_exp_mul_sinh_mul_G`,
  `weylEtaHeatKernel_dihedralThree_det_eq_mul_G`, `dihedralThreePhiDet_pos`,
  `weylEtaHeatKernel_dihedralThree_det_pos`.
* `Papers.«arxiv-2401.03957».mem_closure_dihedralChamber_three_iff`,
  `mem_frontier_dihedralChamber_three_iff`, `dihedralThreePhiDet_eq_zero_of_abs_eq_left`,
  `dihedralThreePhiDet_eq_zero_of_abs_eq_right`,
  `weylEtaHeatKernel_dihedralThree_det_eq_zero_of_mem_frontier_left`,
  `weylEtaHeatKernel_dihedralThree_det_eq_zero_of_mem_frontier_right`,
  `isUniformlyComparableOn_dihedralThree_est`.
* `Papers.«arxiv-2401.03957».isUniformlyComparableOn_weylEtaHeatKernel_dihedralThree_det`,
  `isUniformlyComparableOn_weylEtaHeatKernel_dihedralThree_det_largeTime`,
  `dihedralThree_nonempty_witness`.

## Source correspondence & errata

* `main.tex` (`arXiv:2401.03957v1`), Section 1 Theorem 1.2
  (`\label{thm:1}`, `\eqref{sgn1}`, lines 150–164) and Section 5 (`\label{sec:dih2}`,
  `\eqref{est}`, `\eqref{est3}`, lines 866–947).
* Erratum 2: line 876 prints $p_t^{\det, C_+^{(3)}}(x, y) = e^{-\langle x, y \rangle / (2t)}
  \Phi_{t, \mathrm{sgn}}(x, y) p_t^{(2)}(x - y)$, omitting the overall factor of $2$; repaired in
  `weylEtaHeatKernel_dihedralThree_det_eq` and refuted at $t = 1$, $x = y = (2, 0) \in C_+^{(3)}$
  in `dihedralThree_prefactor_erratum_ne`.
-/

public section

namespace Papers.arxiv_2401_03957

open WeylChamber
open scoped InnerProductSpace RealInnerProductSpace

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 5: Method-of-images identity and Erratum 2 -/

section MethodOfImages

/-- Hyperbolic factor $\Phi_{t, \det}(x, y)$ in the $I_2(3)$ Dirichlet heat kernel formula
(Section 5, lines 880–881). -/
@[expose] noncomputable def dihedralThreePhiDet (t : ℝ) (x y : E₂) : ℝ :=
  Real.exp (x 1 * y 1 / (2 * t)) * Real.sinh (x 0 * y 0 / (2 * t)) -
    Real.exp ((Real.sqrt 3 * x 0 - x 1) * y 1 / (4 * t)) *
      Real.sinh ((x 0 + Real.sqrt 3 * x 1) * y 0 / (4 * t)) -
    Real.exp ((-Real.sqrt 3 * x 0 - x 1) * y 1 / (4 * t)) *
      Real.sinh ((x 0 - Real.sqrt 3 * x 1) * y 0 / (4 * t))

theorem dihedralThreePhiDet_def (t : ℝ) (x y : E₂) : dihedralThreePhiDet t x y =
    Real.exp (x 1 * y 1 / (2 * t)) * Real.sinh (x 0 * y 0 / (2 * t)) -
      Real.exp ((Real.sqrt 3 * x 0 - x 1) * y 1 / (4 * t)) *
        Real.sinh ((x 0 + Real.sqrt 3 * x 1) * y 0 / (4 * t)) -
      Real.exp ((-Real.sqrt 3 * x 0 - x 1) * y 1 / (4 * t)) *
        Real.sinh ((x 0 - Real.sqrt 3 * x 1) * y 0 / (4 * t)) := rfl

private theorem fin_two_ext {x y : E₂} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption
private theorem fin_two_inner (x y : E₂) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
private theorem fin_two_norm_sq (x : E₂) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin_two_inner]; ring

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

private theorem heatKernel_sub_neg_first {t : ℝ} (ht : 0 < t) {x y : E₂} (a b : ℝ)
    (hsq : a ^ 2 + b ^ 2 = x 0 ^ 2 + x 1 ^ 2) :
    TauCeti.heatKernel t (WithLp.toLp 2 ![a, b] - y) -
        TauCeti.heatKernel t (WithLp.toLp 2 ![-a, b] - y) =
      2 * Real.exp (-⟪x, y⟫_ℝ / (2 * t)) *
        (Real.exp (b * y 1 / (2 * t)) * Real.sinh (a * y 0 / (2 * t))) *
        TauCeti.heatKernel t (x - y) := by
  rw [heatKernel_fin_two_pair ht a b hsq, heatKernel_fin_two_pair ht (-a) b (by linarith),
    Real.sinh_eq, show -a * y 0 / (2 * t) = -(a * y 0 / (2 * t)) by ring]; ring

private theorem dihedralThree_rot_eval (x : E₂) :
    planarRotation (2 * Real.pi * 0 / 3) x = WithLp.toLp 2 ![x 0, x 1] ∧
    planarRotation (2 * Real.pi * 1 / 3) x =
      WithLp.toLp 2 ![-(x 0 + Real.sqrt 3 * x 1) / 2, (Real.sqrt 3 * x 0 - x 1) / 2] ∧
    planarRotation (2 * Real.pi * 2 / 3) x =
      WithLp.toLp 2 ![-(x 0 - Real.sqrt 3 * x 1) / 2, (-Real.sqrt 3 * x 0 - x 1) / 2] := by
  have h1 : 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 := by ring
  have h2 : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
  refine ⟨by rw [show 2 * Real.pi * 0 / 3 = 0 by ring]; exact fin_two_ext (by simp) (by simp),
    fin_two_ext
      (by rw [planarRotation_apply_zero, h1]; simp [Real.cos_pi_sub, Real.sin_pi_sub]; ring)
      (by rw [planarRotation_apply_one, h1]; simp [Real.cos_pi_sub, Real.sin_pi_sub]; ring),
    fin_two_ext (by simp [h2, Real.cos_add_pi, Real.sin_add_pi]; ring)
      (by simp [h2, Real.cos_add_pi, Real.sin_add_pi]; ring)⟩

private theorem dihedralThree_refl_eval (x : E₂) :
    planarReflection (Real.pi * 0 / 3 + Real.pi / 2) x = WithLp.toLp 2 ![-x 0, x 1] ∧
    planarReflection (Real.pi * 1 / 3 + Real.pi / 2) x =
      WithLp.toLp 2 ![(x 0 - Real.sqrt 3 * x 1) / 2, (-Real.sqrt 3 * x 0 - x 1) / 2] ∧
    planarReflection (Real.pi * 2 / 3 + Real.pi / 2) x =
      WithLp.toLp 2 ![(x 0 + Real.sqrt 3 * x 1) / 2, (Real.sqrt 3 * x 0 - x 1) / 2] := by
  have h0 : 2 * (Real.pi * 0 / 3 + Real.pi / 2) = Real.pi := by ring
  have h1 : 2 * (Real.pi * 1 / 3 + Real.pi / 2) = -(Real.pi / 3) + 2 * Real.pi := by ring
  have h2 : 2 * (Real.pi * 2 / 3 + Real.pi / 2) = Real.pi / 3 + 2 * Real.pi := by ring
  refine ⟨fin_two_ext (by rw [planarReflection_apply_zero, h0]; simp)
      (by rw [planarReflection_apply_one, h0]; simp),
    fin_two_ext (by rw [planarReflection_apply_zero, h1]; simp; ring)
      (by rw [planarReflection_apply_one, h1]; simp; ring),
    fin_two_ext (by rw [planarReflection_apply_zero, h2]; simp; ring)
      (by rw [planarReflection_apply_one, h2]; simp; ring)⟩

/-- Prefactor-repaired method-of-images formula for the $I_2(3)$ Dirichlet heat kernel (`t > 0`),
restoring the missing factor of `2` in `main.tex:876`. -/
theorem weylEtaHeatKernel_dihedralThree_det_eq {t : ℝ} (ht : 0 < t) (x y : E₂) :
    weylEtaHeatKernel (dihedralRootSystem 3) (weylSignDet (dihedralRootSystem 3)) t x y =
      2 * Real.exp (-⟪x, y⟫_ℝ / (2 * t)) * dihedralThreePhiDet t x y *
        TauCeti.heatKernel t (x - y) := by
  rw [weylEtaHeatKernel_dihedral_eq_sum (by decide : 1 ≤ 3), dihedralThreePhiDet_def]
  obtain ⟨r0, r1, r2⟩ := dihedralThree_rot_eval x
  obtain ⟨s0, s1, s2⟩ := dihedralThree_refl_eval x
  simp only [coe_weylSignDet, det_planarRotation, det_planarReflection, one_mul, neg_one_mul,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, r0, r1, r2, s0, s1, s2]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp0 := heatKernel_sub_neg_first ht (x 0) (x 1) (y := y) rfl
  have hp1 := heatKernel_sub_neg_first ht ((x 0 + Real.sqrt 3 * x 1) / 2)
    ((Real.sqrt 3 * x 0 - x 1) / 2) (y := y) (by linear_combination ((x 0 ^ 2 + x 1 ^ 2) / 4) * hs3)
  have hp2 := heatKernel_sub_neg_first ht ((x 0 - Real.sqrt 3 * x 1) / 2)
    ((-Real.sqrt 3 * x 0 - x 1) / 2) (y := y)
    (by linear_combination ((x 0 ^ 2 + x 1 ^ 2) / 4) * hs3)
  rw [show -((x 0 + Real.sqrt 3 * x 1) / 2) = -(x 0 + Real.sqrt 3 * x 1) / 2 by ring,
    show (Real.sqrt 3 * x 0 - x 1) / 2 * y 1 / (2 * t) =
      (Real.sqrt 3 * x 0 - x 1) * y 1 / (4 * t) by ring,
    show (x 0 + Real.sqrt 3 * x 1) / 2 * y 0 / (2 * t) =
      (x 0 + Real.sqrt 3 * x 1) * y 0 / (4 * t) by ring] at hp1
  rw [show -((x 0 - Real.sqrt 3 * x 1) / 2) = -(x 0 - Real.sqrt 3 * x 1) / 2 by ring,
    show (-Real.sqrt 3 * x 0 - x 1) / 2 * y 1 / (2 * t) =
      (-Real.sqrt 3 * x 0 - x 1) * y 1 / (4 * t) by ring,
    show (x 0 - Real.sqrt 3 * x 1) / 2 * y 0 / (2 * t) =
      (x 0 - Real.sqrt 3 * x 1) * y 0 / (4 * t) by ring] at hp2
  linarith

/-- Erratum 2 counterexample refuting the printed prefactor at `main.tex:876` (`arXiv:2401.03957v1`)
at $t = 1$ and $x = y = (2, 0) \in C_+^{(3)}$: the printed right-hand side equals exactly half of
`weylEtaHeatKernel (dihedralRootSystem 3) (weylSignDet _) 1 x y`. -/
theorem dihedralThree_prefactor_erratum_ne :
    let x : E₂ := WithLp.toLp 2 ![2, 0]
    let y : E₂ := WithLp.toLp 2 ![2, 0]
    x ∈ dihedralChamber 3 ∧ y ∈ dihedralChamber 3 ∧
      Real.exp (-⟪x, y⟫_ℝ / (2 * 1)) * dihedralThreePhiDet 1 x y * TauCeti.heatKernel 1 (x - y) =
        (1 / 2) * weylEtaHeatKernel (dihedralRootSystem 3)
          (weylSignDet (dihedralRootSystem 3)) 1 x y ∧
      weylEtaHeatKernel (dihedralRootSystem 3) (weylSignDet (dihedralRootSystem 3)) 1 x y ≠
        Real.exp (-⟪x, y⟫_ℝ / (2 * 1)) * dihedralThreePhiDet 1 x y *
          TauCeti.heatKernel 1 (x - y) := by
  intro x y
  have hx : x ∈ dihedralChamber 3 := by
    rw [mem_dihedralChamber_three_iff]; change |(0 : ℝ)| < (Real.sqrt 3)⁻¹ * 2
    rw [abs_zero]; positivity
  have hphi_pos : 0 < dihedralThreePhiDet 1 x y := by
    rw [dihedralThreePhiDet_def]
    change 0 < Real.exp (0 * 0 / (2 * 1)) * Real.sinh (2 * 2 / (2 * 1)) -
      Real.exp ((Real.sqrt 3 * 2 - 0) * 0 / (4 * 1)) *
        Real.sinh ((2 + Real.sqrt 3 * 0) * 2 / (4 * 1)) -
      Real.exp ((-Real.sqrt 3 * 2 - 0) * 0 / (4 * 1)) *
        Real.sinh ((2 - Real.sqrt 3 * 0) * 2 / (4 * 1))
    norm_num
    rw [show (2 : ℝ) = 2 * 1 by norm_num, Real.sinh_two_mul]
    have hc : 1 < Real.cosh 1 := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_lt_exp one_ne_zero, Real.add_one_lt_exp (neg_ne_zero.mpr one_ne_zero)]
    nlinarith [Real.sinh_pos_iff.mpr one_pos]
  have hker_pos : 0 < weylEtaHeatKernel (dihedralRootSystem 3)
      (weylSignDet (dihedralRootSystem 3)) 1 x y := by
    rw [weylEtaHeatKernel_dihedralThree_det_eq one_pos]
    exact mul_pos (mul_pos (mul_pos two_pos (Real.exp_pos _)) hphi_pos)
      (TauCeti.heatKernel_pos one_pos _)
  have hhalf : Real.exp (-⟪x, y⟫_ℝ / (2 * 1)) * dihedralThreePhiDet 1 x y *
      TauCeti.heatKernel 1 (x - y) = (1 / 2) * weylEtaHeatKernel (dihedralRootSystem 3)
        (weylSignDet (dihedralRootSystem 3)) 1 x y := by
    rw [weylEtaHeatKernel_dihedralThree_det_eq one_pos]; ring
  exact ⟨hx, hx, hhalf, by linarith⟩

end MethodOfImages

/-! ### Coordinate bridge to `dihedralThreeG`, positivity, boundary vanishing, and `\eqref{est}` -/

section CoordinateBridgeAndBoundary

/-- Scaled Section 5 coordinate map $(s, X, Y) = (\sqrt{3} y_1 / y_0,\ (x_0 - \sqrt{3} x_1) y_0 /
(4t),\ (x_0 + \sqrt{3} x_1) y_0 / (4t))$, agreeing with `main.tex:915` at $t = 1/2$. -/
@[expose] noncomputable def dihedralThreeVars (t : ℝ) (x y : E₂) : ℝ × ℝ × ℝ :=
  (Real.sqrt 3 * y 1 / y 0,
    (x 0 - Real.sqrt 3 * x 1) * y 0 / (4 * t),
    (x 0 + Real.sqrt 3 * x 1) * y 0 / (4 * t))

theorem dihedralThreeVars_def (t : ℝ) (x y : E₂) : dihedralThreeVars t x y =
    (Real.sqrt 3 * y 1 / y 0,
      (x 0 - Real.sqrt 3 * x 1) * y 0 / (4 * t),
      (x 0 + Real.sqrt 3 * x 1) * y 0 / (4 * t)) := rfl

@[simp] theorem dihedralThreeVars_fst (t : ℝ) (x y : E₂) :
    (dihedralThreeVars t x y).1 = Real.sqrt 3 * y 1 / y 0 := rfl
@[simp] theorem dihedralThreeVars_snd_fst (t : ℝ) (x y : E₂) :
    (dihedralThreeVars t x y).2.1 = (x 0 - Real.sqrt 3 * x 1) * y 0 / (4 * t) := rfl
@[simp] theorem dihedralThreeVars_snd_snd (t : ℝ) (x y : E₂) :
    (dihedralThreeVars t x y).2.2 = (x 0 + Real.sqrt 3 * x 1) * y 0 / (4 * t) := rfl

/-- Coordinate positivity inequalities for points $x \in C_+^{(3)}$. -/
theorem dihedralChamber_three_coords {x : E₂} (hx : x ∈ dihedralChamber 3) :
    0 < x 0 ∧ 0 < x 0 - Real.sqrt 3 * x 1 ∧ 0 < x 0 + Real.sqrt 3 * x 1 := by
  rw [mem_dihedralChamber_three_iff] at hx
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : |Real.sqrt 3 * x 1| < x 0 := by
    rw [abs_mul, abs_of_pos hs3]; rw [inv_mul_eq_div, lt_div_iff₀ hs3] at hx; linarith
  have habs := abs_lt.mp hlt
  exact ⟨by linarith [abs_nonneg (Real.sqrt 3 * x 1)], by linarith, by linarith⟩

/-- For $x, y \in C_+^{(3)}$ and $t > 0$, `dihedralThreeVars t x y` lies in the truncated layer
$\mathcal{L}_{\mathrm{tr}} = (-1, 1) \times (0, \infty)^2$. -/
theorem dihedralThreeVars_mem_truncLayer {t : ℝ} (ht : 0 < t) {x y : E₂}
    (hx : x ∈ dihedralChamber 3) (hy : y ∈ dihedralChamber 3) :
    dihedralThreeVars t x y ∈ dihedralThreeTruncLayer := by
  obtain ⟨_, hx_sub, hx_add⟩ := dihedralChamber_three_coords hx
  obtain ⟨hy0, hy_sub, hy_add⟩ := dihedralChamber_three_coords hy
  rw [mem_dihedralThreeTruncLayer_iff]
  simp only [dihedralThreeVars_fst, dihedralThreeVars_snd_fst, dihedralThreeVars_snd_snd]
  refine ⟨?_, by positivity, by positivity⟩
  rw [abs_div, abs_of_pos hy0, div_lt_one hy0]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Algebraic identity expressing $\Phi_{t, \det}(x, y)$ via `dihedralThreeSmallS` whenever
$y_0 \ne 0$ and $t \ne 0$. -/
theorem dihedralThreePhiDet_eq_exp_mul_smallS {t : ℝ} (ht : t ≠ 0) {x y : E₂} (hy0 : y 0 ≠ 0) :
    dihedralThreePhiDet t x y =
      Real.exp (x 1 * y 1 / (2 * t)) *
        dihedralThreeSmallS (dihedralThreeVars t x y).1 (dihedralThreeVars t x y).2.1
          (dihedralThreeVars t x y).2.2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hadd : (dihedralThreeVars t x y).2.1 + (dihedralThreeVars t x y).2.2 =
      x 0 * y 0 / (2 * t) := by
    simp only [dihedralThreeVars_snd_fst, dihedralThreeVars_snd_snd]; ring
  have he1 : x 1 * y 1 / (2 * t) + (dihedralThreeVars t x y).1 * (dihedralThreeVars t x y).2.1 =
      (Real.sqrt 3 * x 0 - x 1) * y 1 / (4 * t) := by
    simp only [dihedralThreeVars_fst, dihedralThreeVars_snd_fst]
    field_simp; ring_nf; rw [hs3]; ring
  have he2 : x 1 * y 1 / (2 * t) + -((dihedralThreeVars t x y).1) * (dihedralThreeVars t x y).2.2 =
      (-Real.sqrt 3 * x 0 - x 1) * y 1 / (4 * t) := by
    simp only [dihedralThreeVars_fst, dihedralThreeVars_snd_snd]
    field_simp; ring_nf; rw [hs3]; ring
  rw [dihedralThreeSmallS_def, dihedralThreePhiDet_def, hadd, mul_sub, mul_add, ← mul_assoc,
    ← Real.exp_add, he1, ← mul_assoc, ← Real.exp_add, he2]
  simp only [dihedralThreeVars_snd_fst, dihedralThreeVars_snd_snd]; ring

/-- Algebraic factorization $\Phi_{t, \det}(x, y) = e^{x_1 y_1 / (2t)} \sinh(x_0 y_0 / (2t))
G(s, X, Y)$ whenever $x_0 \ne 0$, $y_0 \ne 0$, and $t \ne 0$. -/
theorem dihedralThreePhiDet_eq_exp_mul_sinh_mul_G {t : ℝ} (ht : t ≠ 0) {x y : E₂}
    (hx0 : x 0 ≠ 0) (hy0 : y 0 ≠ 0) :
    dihedralThreePhiDet t x y =
      Real.exp (x 1 * y 1 / (2 * t)) * Real.sinh (x 0 * y 0 / (2 * t)) *
        dihedralThreeG (dihedralThreeVars t x y).1 (dihedralThreeVars t x y).2.1
          (dihedralThreeVars t x y).2.2 := by
  have hXY : (dihedralThreeVars t x y).2.1 + (dihedralThreeVars t x y).2.2 =
      x 0 * y 0 / (2 * t) := by
    simp only [dihedralThreeVars_snd_fst, dihedralThreeVars_snd_snd]; ring
  have hXY_ne : (dihedralThreeVars t x y).2.1 + (dihedralThreeVars t x y).2.2 ≠ 0 := by
    rw [hXY]; exact div_ne_zero (mul_ne_zero hx0 hy0) (mul_ne_zero two_ne_zero ht)
  have hsinh_ne : Real.sinh (x 0 * y 0 / (2 * t)) ≠ 0 :=
    mt (fun h ↦ Real.sinh_strictMono.injective (h.trans Real.sinh_zero.symm)) (hXY ▸ hXY_ne)
  rw [dihedralThreePhiDet_eq_exp_mul_smallS ht hy0, dihedralThreeG_eq_div hXY_ne, hXY]; field_simp

/-- Exact factorization of the $I_2(3)$ Dirichlet heat kernel via `dihedralThreeG` on
$C_+^{(3)} \times C_+^{(3)} \times (0, \infty)$. -/
theorem weylEtaHeatKernel_dihedralThree_det_eq_mul_G {t : ℝ} (ht : 0 < t) {x y : E₂}
    (hx : x ∈ dihedralChamber 3) (hy : y ∈ dihedralChamber 3) :
    weylEtaHeatKernel (dihedralRootSystem 3) (weylSignDet (dihedralRootSystem 3)) t x y =
      TauCeti.heatKernel t (x - y) * (1 - Real.exp (-(x 0 * y 0) / t)) *
        dihedralThreeG (dihedralThreeVars t x y).1 (dihedralThreeVars t x y).2.1
          (dihedralThreeVars t x y).2.2 := by
  rw [weylEtaHeatKernel_dihedralThree_det_eq ht, dihedralThreePhiDet_eq_exp_mul_sinh_mul_G ht.ne'
    (dihedralChamber_three_coords hx).1.ne' (dihedralChamber_three_coords hy).1.ne',
    fin_two_inner, Real.sinh_eq]
  have h1 : Real.exp (-(x 0 * y 0 + x 1 * y 1) / (2 * t)) * Real.exp (x 1 * y 1 / (2 * t)) *
      Real.exp (x 0 * y 0 / (2 * t)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add,
      show -(x 0 * y 0 + x 1 * y 1) / (2 * t) + x 1 * y 1 / (2 * t) + x 0 * y 0 / (2 * t) = 0 by
        ring, Real.exp_zero]
  have h2 : Real.exp (-(x 0 * y 0 + x 1 * y 1) / (2 * t)) * Real.exp (x 1 * y 1 / (2 * t)) *
      Real.exp (-(x 0 * y 0 / (2 * t))) = Real.exp (-(x 0 * y 0) / t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination dihedralThreeG (dihedralThreeVars t x y).1 (dihedralThreeVars t x y).2.1
    (dihedralThreeVars t x y).2.2 * TauCeti.heatKernel t (x - y) * (h1 - h2)

/-- Strict positivity $\Phi_{t, \det}(x, y) > 0$ on $C_+^{(3)} \times C_+^{(3)} \times (0, \infty)$
(`main.tex:883–886`). -/
theorem dihedralThreePhiDet_pos {t : ℝ} (ht : 0 < t) {x y : E₂}
    (hx : x ∈ dihedralChamber 3) (hy : y ∈ dihedralChamber 3) :
    0 < dihedralThreePhiDet t x y := by
  have hx0 := (dihedralChamber_three_coords hx).1
  have hy0 := (dihedralChamber_three_coords hy).1
  rw [dihedralThreePhiDet_eq_exp_mul_sinh_mul_G ht.ne' hx0.ne' hy0.ne']
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.sinh_pos_iff.mpr (by positivity)))
    (isUniformlyComparableOn_dihedralThreeG.pos_left _ (dihedralThreeVars_mem_truncLayer ht hx hy))

/-- Strict positivity $p_t^{\det, C_+^{(3)}}(x, y) > 0$ on $C_+^{(3)} \times C_+^{(3)} \times
(0, \infty)$ (`main.tex:883–886`). -/
theorem weylEtaHeatKernel_dihedralThree_det_pos {t : ℝ} (ht : 0 < t) {x y : E₂}
    (hx : x ∈ dihedralChamber 3) (hy : y ∈ dihedralChamber 3) :
    0 < weylEtaHeatKernel (dihedralRootSystem 3) (weylSignDet (dihedralRootSystem 3)) t x y := by
  rw [weylEtaHeatKernel_dihedralThree_det_eq ht]
  exact mul_pos (mul_pos (mul_pos two_pos (Real.exp_pos _)) (dihedralThreePhiDet_pos ht hx hy))
    (TauCeti.heatKernel_pos ht _)

/-- Explicit coordinate characterization of `closure (dihedralChamber 3)`. -/
theorem mem_closure_dihedralChamber_three_iff {x : E₂} :
    x ∈ closure (dihedralChamber 3) ↔ |x 1| ≤ (Real.sqrt 3)⁻¹ * x 0 := by
  refine ⟨fun hx ↦ closure_minimal (fun z hz ↦ (mem_dihedralChamber_three_iff.mp hz).le)
    (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous)
      (continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous)) hx, fun hx ↦ ?_⟩
  rw [Metric.mem_closure_iff]; intro ε hε
  refine ⟨x + (ε / 2) • WithLp.toLp 2 ![1, 0], ?_, ?_⟩
  · rw [mem_dihedralChamber_three_iff]
    change |x 1 + ε / 2 * 0| < (Real.sqrt 3)⁻¹ * (x 0 + ε / 2 * 1)
    have hs3 : 0 < (Real.sqrt 3)⁻¹ := by positivity
    rw [mul_zero, add_zero, mul_one, mul_add]; linarith [mul_pos hs3 (half_pos hε)]
  · rw [dist_eq_norm, show x - (x + (ε / 2) • WithLp.toLp 2 ![1, 0]) =
        -(ε / 2) • WithLp.toLp 2 ![1, 0] by module, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (half_pos hε), show ‖(WithLp.toLp 2 ![1, 0] : E₂)‖ = 1 by
        rw [norm_eq_sqrt_real_inner, fin_two_inner]; norm_num, mul_one]; linarith

/-- Explicit coordinate characterization of the boundary $\partial C_+^{(3)}$. -/
theorem mem_frontier_dihedralChamber_three_iff {x : E₂} :
    x ∈ frontier (dihedralChamber 3) ↔ |x 1| = (Real.sqrt 3)⁻¹ * x 0 := by
  have hopen : IsOpen (dihedralChamber 3) :=
    isOpen_weylChamber (isFiniteEuclideanRootSystem_dihedralRootSystem (by decide : 1 ≤ 3)).finite
      (dihedralAxisVec 3)
  rw [frontier, Set.mem_sdiff, hopen.interior_eq, mem_closure_dihedralChamber_three_iff,
    mem_dihedralChamber_three_iff, not_lt]
  exact le_antisymm_iff.symm

/-- Direct vanishing of $\Phi_{t, \det}(x, y)$ when $x \in \partial C_+^{(3)}$ (`|x 1| =
(√3)⁻¹ x 0`, `main.tex:925–926`). -/
theorem dihedralThreePhiDet_eq_zero_of_abs_eq_left {t : ℝ} {x y : E₂}
    (hx : |x 1| = (Real.sqrt 3)⁻¹ * x 0) : dihedralThreePhiDet t x y = 0 := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hcases : x 0 = Real.sqrt 3 * x 1 ∨ x 0 = -(Real.sqrt 3 * x 1) := by
    rcases eq_or_eq_neg_of_abs_eq hx with h | h <;> [left; right] <;> (rw [h]; field_simp)
  rw [dihedralThreePhiDet_def]
  rcases hcases with hx0 | hx0 <;> rw [hx0]
  · rw [show (Real.sqrt 3 * (Real.sqrt 3 * x 1) - x 1) * y 1 / (4 * t) =
        x 1 * y 1 / (2 * t) by rw [← mul_assoc, hs3_sq]; ring,
      show (Real.sqrt 3 * x 1 + Real.sqrt 3 * x 1) * y 0 / (4 * t) =
        Real.sqrt 3 * x 1 * y 0 / (2 * t) by ring,
      show (Real.sqrt 3 * x 1 - Real.sqrt 3 * x 1) * y 0 / (4 * t) = 0 by ring,
      Real.sinh_zero, mul_zero]; ring
  · rw [show (-(Real.sqrt 3 * x 1) + Real.sqrt 3 * x 1) * y 0 / (4 * t) = 0 by ring,
      show (-Real.sqrt 3 * -(Real.sqrt 3 * x 1) - x 1) * y 1 / (4 * t) =
        x 1 * y 1 / (2 * t) by rw [mul_neg, neg_mul, neg_neg, ← mul_assoc, hs3_sq]; ring,
      show (-(Real.sqrt 3 * x 1) - Real.sqrt 3 * x 1) * y 0 / (4 * t) =
        -(Real.sqrt 3 * x 1) * y 0 / (2 * t) by ring,
      Real.sinh_zero, mul_zero]; ring

/-- Direct vanishing of $\Phi_{t, \det}(x, y)$ when $y \in \partial C_+^{(3)}$ (`|y 1| =
(√3)⁻¹ y 0`, `main.tex:925–926`). -/
theorem dihedralThreePhiDet_eq_zero_of_abs_eq_right {t : ℝ} {x y : E₂}
    (hy : |y 1| = (Real.sqrt 3)⁻¹ * y 0) : dihedralThreePhiDet t x y = 0 := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hcases : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ y 0 = ε * Real.sqrt 3 * y 1 := by
    rcases eq_or_eq_neg_of_abs_eq hy with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; field_simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; field_simp⟩
  obtain ⟨ε, hε, hy0⟩ := hcases
  set X := (x 0 - Real.sqrt 3 * x 1) * y 0 / (4 * t)
  set Y := (x 0 + Real.sqrt 3 * x 1) * y 0 / (4 * t)
  have hXY : X + Y = x 0 * y 0 / (2 * t) := by dsimp [X, Y]; ring
  have hS : dihedralThreeSmallS ε X Y = 0 := by
    rcases hε with rfl | rfl; exacts [dihedralThreeSmallS_one X Y, dihedralThreeSmallS_neg_one X Y]
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1 : x 1 * y 1 / (2 * t) + ε * X = (Real.sqrt 3 * x 0 - x 1) * y 1 / (4 * t) := by
    dsimp [X]; rw [hy0]
    linear_combination (Real.sqrt 3 * x 0 * y 1 / (4 * t)) * hε2 -
      (x 1 * y 1 / (4 * t)) * (ε ^ 2 * hs3_sq + 3 * hε2)
  have h2 : x 1 * y 1 / (2 * t) + -ε * Y = (-Real.sqrt 3 * x 0 - x 1) * y 1 / (4 * t) := by
    dsimp [Y]; rw [hy0]
    linear_combination -(Real.sqrt 3 * x 0 * y 1 / (4 * t)) * hε2 -
      (x 1 * y 1 / (4 * t)) * (ε ^ 2 * hs3_sq + 3 * hε2)
  rw [dihedralThreeSmallS_def, hXY] at hS
  have hmul : Real.exp (x 1 * y 1 / (2 * t)) * (Real.sinh (x 0 * y 0 / (2 * t)) -
      (Real.exp (ε * X) * Real.sinh Y + Real.exp (-ε * Y) * Real.sinh X)) = 0 := by
    rw [hS, mul_zero]
  rw [mul_sub, mul_add, ← mul_assoc, ← Real.exp_add, h1, ← mul_assoc, ← Real.exp_add, h2] at hmul
  rw [dihedralThreePhiDet_def]; linarith

/-- Boundary vanishing of the $I_2(3)$ Dirichlet heat kernel on $\partial C_+^{(3)}$ in the first
spatial variable for $t > 0$ (`main.tex:886, 925–926`). -/
theorem weylEtaHeatKernel_dihedralThree_det_eq_zero_of_mem_frontier_left {t : ℝ} (ht : 0 < t)
    {x : E₂} (hx : x ∈ frontier (dihedralChamber 3)) (y : E₂) :
    weylEtaHeatKernel (dihedralRootSystem 3) (weylSignDet (dihedralRootSystem 3)) t x y = 0 := by
  rw [weylEtaHeatKernel_dihedralThree_det_eq ht x y,
    dihedralThreePhiDet_eq_zero_of_abs_eq_left (mem_frontier_dihedralChamber_three_iff.mp hx),
    mul_zero, zero_mul]

/-- Boundary vanishing of the $I_2(3)$ Dirichlet heat kernel on $\partial C_+^{(3)}$ in the second
spatial variable for $t > 0$ (`main.tex:886, 925–926`). -/
theorem weylEtaHeatKernel_dihedralThree_det_eq_zero_of_mem_frontier_right {t : ℝ} (ht : 0 < t)
    (x : E₂) {y : E₂} (hy : y ∈ frontier (dihedralChamber 3)) :
    weylEtaHeatKernel (dihedralRootSystem 3) (weylSignDet (dihedralRootSystem 3)) t x y = 0 := by
  rw [weylEtaHeatKernel_symm]
  exact weylEtaHeatKernel_dihedralThree_det_eq_zero_of_mem_frontier_left ht hy x

private theorem isUniformlyComparableOn_dihedralThreeG_vars :
    IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 3 ∧ p.2.1 ∈ dihedralChamber 3 ∧ 0 < p.2.2}
      (fun p ↦ dihedralThreeG (dihedralThreeVars p.2.2 p.1 p.2.1).1
        (dihedralThreeVars p.2.2 p.1 p.2.1).2.1 (dihedralThreeVars p.2.2 p.1 p.2.1).2.2)
      (fun p ↦ ((p.1 0 - Real.sqrt 3 * p.1 1) * (p.2.1 0 - Real.sqrt 3 * p.2.1 1) /
          ((p.1 0 - Real.sqrt 3 * p.1 1) * (p.2.1 0 - Real.sqrt 3 * p.2.1 1) + p.2.2)) *
        ((p.1 0 + Real.sqrt 3 * p.1 1) * (p.2.1 0 + Real.sqrt 3 * p.2.1 1) /
          ((p.1 0 + Real.sqrt 3 * p.1 1) * (p.2.1 0 + Real.sqrt 3 * p.2.1 1) + p.2.2))) := by
  let S : Set (E₂ × E₂ × ℝ) :=
    {p | p.1 ∈ dihedralChamber 3 ∧ p.2.1 ∈ dihedralChamber 3 ∧ 0 < p.2.2}
  have hpull := isUniformlyComparableOn_dihedralThreeG.comp_mapsTo
    (f := fun p : E₂ × E₂ × ℝ ↦ dihedralThreeVars p.2.2 p.1 p.2.1) (T := S)
    fun p hp ↦ dihedralThreeVars_mem_truncLayer hp.2.2 hp.1 hp.2.1
  have hsc1 := (isUniformlyComparableOn_div_add_const_mul (c := 4) (by norm_num)).comp_mapsTo
    (f := fun p : E₂ × E₂ × ℝ ↦
      ((p.1 0 - Real.sqrt 3 * p.1 1) * (p.2.1 0 - Real.sqrt 3 * p.2.1 1), p.2.2)) (T := S)
    fun p hp ↦ ⟨mul_pos (dihedralChamber_three_coords hp.1).2.1
      (dihedralChamber_three_coords hp.2.1).2.1, hp.2.2⟩
  have hsc2 := (isUniformlyComparableOn_div_add_const_mul (c := 4) (by norm_num)).comp_mapsTo
    (f := fun p : E₂ × E₂ × ℝ ↦
      ((p.1 0 + Real.sqrt 3 * p.1 1) * (p.2.1 0 + Real.sqrt 3 * p.2.1 1), p.2.2)) (T := S)
    fun p hp ↦ ⟨mul_pos (dihedralChamber_three_coords hp.1).2.2
      (dihedralChamber_three_coords hp.2.1).2.2, hp.2.2⟩
  refine ((IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) fun p hp ↦ ?_).mp hpull).trans
    (hsc1.mul hsc2)
  have hy0 : p.2.1 0 ≠ 0 := (dihedralChamber_three_coords hp.2.1).1.ne'
  have ht0 : 0 < p.2.2 := hp.2.2; have ht : p.2.2 ≠ 0 := ht0.ne'
  simp only [dihedralThreeVars_fst, dihedralThreeVars_snd_fst, dihedralThreeVars_snd_snd]
  have hA_eq : (1 - Real.sqrt 3 * p.2.1 1 / p.2.1 0) *
      ((p.1 0 - Real.sqrt 3 * p.1 1) * p.2.1 0 / (4 * p.2.2)) =
      (p.1 0 - Real.sqrt 3 * p.1 1) * (p.2.1 0 - Real.sqrt 3 * p.2.1 1) / (4 * p.2.2) := by
    field_simp
  have hB_eq : (1 + Real.sqrt 3 * p.2.1 1 / p.2.1 0) *
      ((p.1 0 + Real.sqrt 3 * p.1 1) * p.2.1 0 / (4 * p.2.2)) =
      (p.1 0 + Real.sqrt 3 * p.1 1) * (p.2.1 0 + Real.sqrt 3 * p.2.1 1) / (4 * p.2.2) := by
    field_simp
  rw [hA_eq, hB_eq]
  set A := (p.1 0 - Real.sqrt 3 * p.1 1) * (p.2.1 0 - Real.sqrt 3 * p.2.1 1)
  set B := (p.1 0 + Real.sqrt 3 * p.1 1) * (p.2.1 0 + Real.sqrt 3 * p.2.1 1)
  have hA : 0 < A := mul_pos (dihedralChamber_three_coords hp.1).2.1
    (dihedralChamber_three_coords hp.2.1).2.1
  have hB : 0 < B := mul_pos (dihedralChamber_three_coords hp.1).2.2
    (dihedralChamber_three_coords hp.2.1).2.2
  have hA4 : A + 4 * p.2.2 ≠ 0 := by linarith
  have hB4 : B + 4 * p.2.2 ≠ 0 := by linarith
  have hAd : A / (4 * p.2.2) + 1 ≠ 0 := (add_pos (div_pos hA (by positivity)) one_pos).ne'
  have hBd : B / (4 * p.2.2) + 1 ≠ 0 := (add_pos (div_pos hB (by positivity)) one_pos).ne'
  field_simp

/-- Reduced uniform comparability `\eqref{est}` (`main.tex:908–912`), pulled back from
`isUniformlyComparableOn_dihedralThreeG` along `dihedralThreeVars (1 / 2)`. -/
theorem isUniformlyComparableOn_dihedralThree_est :
    IsUniformlyComparableOn {p : E₂ × E₂ | p.1 ∈ dihedralChamber 3 ∧ p.2 ∈ dihedralChamber 3}
      (fun p ↦ 1 - (Real.exp ((Real.sqrt 3 * p.1 0 - 3 * p.1 1) * p.2 1 / 2) *
          Real.sinh ((p.1 0 + Real.sqrt 3 * p.1 1) * p.2 0 / 2) +
        Real.exp (-((Real.sqrt 3 * p.1 0 + 3 * p.1 1) * p.2 1 / 2)) *
          Real.sinh ((p.1 0 - Real.sqrt 3 * p.1 1) * p.2 0 / 2)) / Real.sinh (p.1 0 * p.2 0))
      (fun p ↦ ((p.1 0 - Real.sqrt 3 * p.1 1) * (p.2 0 - Real.sqrt 3 * p.2 1) /
          ((p.1 0 - Real.sqrt 3 * p.1 1) * (p.2 0 - Real.sqrt 3 * p.2 1) + 1)) *
        ((p.1 0 + Real.sqrt 3 * p.1 1) * (p.2 0 + Real.sqrt 3 * p.2 1) /
          ((p.1 0 + Real.sqrt 3 * p.1 1) * (p.2 0 + Real.sqrt 3 * p.2 1) + 1))) := by
  let S : Set (E₂ × E₂) := {p | p.1 ∈ dihedralChamber 3 ∧ p.2 ∈ dihedralChamber 3}
  have hpull := isUniformlyComparableOn_dihedralThreeG_vars.comp_mapsTo
    (f := fun p : E₂ × E₂ ↦ (p.1, p.2, (1 / 2 : ℝ))) (T := S) fun _ hp ↦ ⟨hp.1, hp.2, by norm_num⟩
  have hsc1 := (isUniformlyComparableOn_div_add_const_mul (c := 1 / 2) (by norm_num)).comp_mapsTo
    (f := fun p : E₂ × E₂ ↦
      ((p.1 0 - Real.sqrt 3 * p.1 1) * (p.2 0 - Real.sqrt 3 * p.2 1), (1 : ℝ))) (T := S)
    fun _ hp ↦ ⟨mul_pos (dihedralChamber_three_coords hp.1).2.1
      (dihedralChamber_three_coords hp.2).2.1, one_pos⟩
  have hsc2 := (isUniformlyComparableOn_div_add_const_mul (c := 1 / 2) (by norm_num)).comp_mapsTo
    (f := fun p : E₂ × E₂ ↦
      ((p.1 0 + Real.sqrt 3 * p.1 1) * (p.2 0 + Real.sqrt 3 * p.2 1), (1 : ℝ))) (T := S)
    fun _ hp ↦ ⟨mul_pos (dihedralChamber_three_coords hp.1).2.2
      (dihedralChamber_three_coords hp.2).2.2, one_pos⟩
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ((IsUniformlyComparableOn.congr (fun p hp ↦ ?_) (fun _ _ ↦ by simp)).mp hpull).trans
    (hsc1.mul hsc2)
  have hy0 : p.2 0 ≠ 0 := (dihedralChamber_three_coords hp.2).1.ne'
  simp only [dihedralThreeG_def, dihedralThreeVars_fst, dihedralThreeVars_snd_fst,
    dihedralThreeVars_snd_snd]
  have h1 : Real.sqrt 3 * p.2 1 / p.2 0 * ((p.1 0 - Real.sqrt 3 * p.1 1) * p.2 0 /
      (4 * (1 / 2))) = (Real.sqrt 3 * p.1 0 - 3 * p.1 1) * p.2 1 / 2 := by
    field_simp; ring_nf; rw [hs3]; ring
  have h2 : -(Real.sqrt 3 * p.2 1 / p.2 0) * ((p.1 0 + Real.sqrt 3 * p.1 1) * p.2 0 /
      (4 * (1 / 2))) = -((Real.sqrt 3 * p.1 0 + 3 * p.1 1) * p.2 1 / 2) := by
    field_simp; ring_nf; rw [hs3]; ring
  rw [h1, h2,
    show (p.1 0 + Real.sqrt 3 * p.1 1) * p.2 0 / (4 * (1 / 2)) =
      (p.1 0 + Real.sqrt 3 * p.1 1) * p.2 0 / 2 by ring,
    show (p.1 0 - Real.sqrt 3 * p.1 1) * p.2 0 / (4 * (1 / 2)) =
      (p.1 0 - Real.sqrt 3 * p.1 1) * p.2 0 / 2 by ring,
    show (p.1 0 - Real.sqrt 3 * p.1 1) * p.2 0 / 2 +
      (p.1 0 + Real.sqrt 3 * p.1 1) * p.2 0 / 2 = p.1 0 * p.2 0 by ring]

end CoordinateBridgeAndBoundary

/-! ### Theorem 1.2 (`\label{thm:1}`, `\eqref{sgn1}`), long-time decay, and non-vacuity -/

section MainTheorem

/-- **Theorem 1.2** (`\label{thm:1}`, `\eqref{sgn1}`, `main.tex:156–163`, `889–892`): genuinely
sharp two-sided estimate for the Dirichlet heat kernel on the dihedral Weyl chamber $C_+^{(3)}$,
uniformly in $x, y \in C_+^{(3)}$ and $t > 0$. -/
theorem isUniformlyComparableOn_weylEtaHeatKernel_dihedralThree_det :
    IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 3 ∧ p.2.1 ∈ dihedralChamber 3 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (dihedralRootSystem 3) (weylSignDet (dihedralRootSystem 3))
        p.2.2 p.1 p.2.1)
      (fun p ↦ (p.1 0 * p.2.1 0 / (p.1 0 * p.2.1 0 + p.2.2)) *
        ((p.1 0 - Real.sqrt 3 * p.1 1) * (p.2.1 0 - Real.sqrt 3 * p.2.1 1) /
          ((p.1 0 - Real.sqrt 3 * p.1 1) * (p.2.1 0 - Real.sqrt 3 * p.2.1 1) + p.2.2)) *
        ((p.1 0 + Real.sqrt 3 * p.1 1) * (p.2.1 0 + Real.sqrt 3 * p.2.1 1) /
          ((p.1 0 + Real.sqrt 3 * p.1 1) * (p.2.1 0 + Real.sqrt 3 * p.2.1 1) + p.2.2)) *
        TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) := by
  let S : Set (E₂ × E₂ × ℝ) :=
    {p | p.1 ∈ dihedralChamber 3 ∧ p.2.1 ∈ dihedralChamber 3 ∧ 0 < p.2.2}
  have h1 : IsUniformlyComparableOn S
      (fun p ↦ 1 - Real.exp (-(p.1 0 * p.2.1 0) / p.2.2))
      (fun p ↦ p.1 0 * p.2.1 0 / (p.1 0 * p.2.1 0 + p.2.2)) := by
    have hpull := isUniformlyComparableOn_one_sub_exp_neg.comp_mapsTo
      (f := fun p : E₂ × E₂ × ℝ ↦ p.1 0 * p.2.1 0 / p.2.2) (T := S) fun p hp ↦
        div_pos (mul_pos (dihedralChamber_three_coords hp.1).1
          (dihedralChamber_three_coords hp.2.1).1) hp.2.2
    refine (IsUniformlyComparableOn.congr (fun p _ ↦ by rw [neg_div]) (fun p hp ↦ ?_)).mp hpull
    have ht : p.2.2 ≠ 0 := hp.2.2.ne'
    have hpos : 0 < p.1 0 * p.2.1 0 :=
      mul_pos (dihedralChamber_three_coords hp.1).1 (dihedralChamber_three_coords hp.2.1).1
    have hd1 : p.1 0 * p.2.1 0 + p.2.2 ≠ 0 := by linarith [hp.2.2]
    have hd2 : p.1 0 * p.2.1 0 / p.2.2 + 1 ≠ 0 := (add_pos (div_pos hpos hp.2.2) one_pos).ne'
    field_simp
  have h3 : IsUniformlyComparableOn S (fun p ↦ TauCeti.heatKernel p.2.2 (p.1 - p.2.1))
      (fun p ↦ TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) :=
    IsUniformlyComparableOn.refl fun p hp ↦ TauCeti.heatKernel_pos hp.2.2 _
  exact (IsUniformlyComparableOn.congr
    (fun p hp ↦ by rw [weylEtaHeatKernel_dihedralThree_det_eq_mul_G hp.2.2 hp.1 hp.2.1]; ring)
    (fun _ _ ↦ by ring)).mp ((h1.mul isUniformlyComparableOn_dihedralThreeG_vars).mul h3)

/-- Long-time decay on $C_+^{(3)}$: for fixed $x, y \in C_+^{(3)}$ and $t \ge 1$,
$p_t^{\det, C_+^{(3)}}(x, y) \simeq t^{-4}$. -/
theorem isUniformlyComparableOn_weylEtaHeatKernel_dihedralThree_det_largeTime {x y : E₂}
    (hx : x ∈ dihedralChamber 3) (hy : y ∈ dihedralChamber 3) :
    IsUniformlyComparableOn (Set.Ici (1 : ℝ))
      (fun t ↦ weylEtaHeatKernel (dihedralRootSystem 3) (weylSignDet (dihedralRootSystem 3)) t x y)
      (fun t ↦ t ^ (-(4 : ℝ))) := by
  have hpull := isUniformlyComparableOn_weylEtaHeatKernel_dihedralThree_det.comp_mapsTo
    (f := fun t : ℝ ↦ (x, y, t)) (T := Set.Ici (1 : ℝ))
    fun t (ht : 1 ≤ t) ↦ ⟨hx, hy, zero_lt_one.trans_le ht⟩
  have hfac : ∀ {a : ℝ}, 0 < a →
      IsUniformlyComparableOn (Set.Ici (1 : ℝ)) (fun t ↦ a / (a + t)) (fun t ↦ t⁻¹) := by
    intro a ha; rw [isUniformlyComparableOn_iff_exists_pos]
    refine ⟨a / (a + 1), a, by positivity, ha, fun t (ht : 1 ≤ t) ↦
      ⟨inv_pos.mpr (zero_lt_one.trans_le ht), ?_, ?_⟩⟩
    · rw [← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left ha.le (by positivity) (by nlinarith)
    · rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left ha.le (zero_lt_one.trans_le ht) (by linarith)
  have hgauss : IsUniformlyComparableOn (Set.Ici (1 : ℝ))
      (fun t ↦ TauCeti.heatKernel t (x - y)) (fun t ↦ t⁻¹) := by
    rw [isUniformlyComparableOn_iff_exists_pos]
    refine ⟨(4 * Real.pi)⁻¹ * Real.exp (-‖x - y‖ ^ 2 / 4), (4 * Real.pi)⁻¹,
      mul_pos (inv_pos.mpr (by positivity)) (Real.exp_pos _), inv_pos.mpr (by positivity),
      fun t (ht : 1 ≤ t) ↦ ?_⟩
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hhk : TauCeti.heatKernel t (x - y) =
        (4 * Real.pi)⁻¹ * Real.exp (-‖x - y‖ ^ 2 / (4 * t)) * t⁻¹ := by
      rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
        show (-(2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, mul_inv]; ring
    rw [hhk]
    refine ⟨inv_pos.mpr ht0, ?_, ?_⟩
    · have hexp : Real.exp (-‖x - y‖ ^ 2 / 4) ≤ Real.exp (-‖x - y‖ ^ 2 / (4 * t)) :=
        Real.exp_le_exp.mpr <| by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 4 * Real.pi)))
        (inv_nonneg.mpr ht0.le)
    · have hexp : Real.exp (-‖x - y‖ ^ 2 / (4 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity))
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 4 * Real.pi)))
        (inv_nonneg.mpr ht0.le)
  have hf1 := hfac (mul_pos (dihedralChamber_three_coords hx).1 (dihedralChamber_three_coords hy).1)
  have hf2 := hfac (mul_pos (dihedralChamber_three_coords hx).2.1
    (dihedralChamber_three_coords hy).2.1)
  have hf3 := hfac (mul_pos (dihedralChamber_three_coords hx).2.2
    (dihedralChamber_three_coords hy).2.2)
  refine (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) fun t ht ↦ ?_).mp
    (hpull.trans (((hf1.mul hf2).mul hf3).mul hgauss))
  have ht0 : 0 < t := zero_lt_one.trans_le (Set.mem_Ici.mp ht)
  rw [show t⁻¹ * t⁻¹ * t⁻¹ * t⁻¹ = (t ^ (4 : ℕ))⁻¹ by ring, ← Real.rpow_natCast,
    ← Real.rpow_neg ht0.le]; norm_num

/-- Concrete non-vacuity witness on $C_+^{(3)}$ at $x = y = (2, 0)$ and $t = 1$. -/
theorem dihedralThree_nonempty_witness :
    let x : E₂ := WithLp.toLp 2 ![2, 0]
    x ∈ dihedralChamber 3 ∧
      0 < weylEtaHeatKernel (dihedralRootSystem 3) (weylSignDet (dihedralRootSystem 3)) 1 x x := by
  intro x
  have hx : x ∈ dihedralChamber 3 := by
    rw [mem_dihedralChamber_three_iff]; change |(0 : ℝ)| < (Real.sqrt 3)⁻¹ * 2
    rw [abs_zero]; positivity
  exact ⟨hx, weylEtaHeatKernel_dihedralThree_det_pos one_pos hx hx⟩

end MainTheorem

end Papers.arxiv_2401_03957
