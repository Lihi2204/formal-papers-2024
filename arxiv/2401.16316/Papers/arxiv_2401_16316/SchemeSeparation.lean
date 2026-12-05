module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v1),
   https://arxiv.org/abs/2401.16316v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16316.SchemeConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Discrete Strict Separation and Step Increment Bounds for the Convex-Splitting Scheme

Deduces the discrete strict separation property $1 \pm \phi^m \ge \epsilon_0 / 2$ of Lemma 2.5
(Equation (2.16)) from Theorem 2.4 (`convexSplitting_convergence`) and the discrete inverse
inequality (2.17) under a linear refinement $C_L h \le \Delta t \le C_U h$, establishes the
single-step difference bounds (2.23)--(2.24) in $H_h^{-1}$, $\ell^2$, and $H_h^1$, and proves the
energy increment bound $R_k \le C_R (\Delta t^{1/2} + h^{3/2})$ of Lemma 2.6 (Equation (2.19)).

## Main declarations

- `Papers.arxiv_2401_16316.convexSplittingSeq_strict_separation`: strict separation $1 \pm
  \phi^m \ge \epsilon_0 / 2$ of the numerical solution (Lemma 2.5 / Equation (2.16)).
- `Papers.arxiv_2401_16316.convexSplittingSeq_diff_bounds`: single-step discrete difference
  bounds (2.23)--(2.24) in $H_h^{-1}$, $\ell^2$, and $H_h^1$.
- `Papers.arxiv_2401_16316.rkQuantity_bound`: energy increment estimate
  $R_k \le C_R (\Delta t^{1/2} + h^{3/2})$ (Lemma 2.6 / Equation (2.19)).

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v1), Section 2.3:
  `\label{lem:sep-num-sol}` (Equation (2.16)), `\label{lem:Rk-bound}` (Equations (2.19),
  (2.22)--(2.24)). Note: in `convexSplittingSeq_diff_bounds`, the cross terms from interpolating
  `‖\tilde{\phi}^m‖_{-1,h}^{1/2} ‖∇_h \tilde{\phi}^m‖_2^{1/2}` under `C_L h ≤ dt` are bounded
  explicitly using `M_cross := 1 + (√C_L)⁻¹ + C_L⁻¹`, preserving the exact $O(\Delta t^{3/4} +
  h^{7/4})$ order and yielding the $k, h, \Delta t$-independent constant `C_R` in Lemma 2.6.

## Formalization notes

None in the statements formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open MeasureTheory Set Filter Finset

private lemma gradNorm_err_le_sqrt_form {θ₀ ε T C_L : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hCL : 0 < C_L) {Φ Φ_t : ℝ → TorusCk 2} (hR : InRegularityClass T Φ)
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1)
    (hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t) :
    ∃ (K₀ : ℕ) (C₃ : ℝ), 0 < C₃ ∧ ∀ K ≥ K₀, ∀ {dt : ℝ}, 0 < dt →
      C_L * meshSize (2 * K + 1) ≤ dt →
      ∀ m : ℕ, (m : ℝ) * dt ≤ T →
        let N : ℕ := 2 * K + 1
        let err := gridSample (N := N) (fourierProj K 4 (Φ ((m : ℝ) * dt))) -
          convexSplittingSeq θ₀ ε dt (gridSample (N := N) (fourierProj K 4 (Φ 0))) m
        gradNorm err ≤ C₃ * (Real.sqrt dt + meshSize N * Real.sqrt (meshSize N)) := by
  obtain ⟨K₀, C₂, hC₂, hconv⟩ := convexSplitting_convergence hε hT hR hd hpde
  let C₃ : ℝ := (C₂ / ε) * max 1 (Real.sqrt C_L)⁻¹
  have hC₃_pos : 0 < C₃ := by
    have : 0 < max 1 (Real.sqrt C_L)⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  refine ⟨K₀, C₃, hC₃_pos, fun K hK dt hdt hlin m hm ↦ ?_⟩
  intro N err
  have hh_pos : 0 < meshSize N := meshSize_pos N
  cases m with
  | zero =>
    have he0 : err = 0 := by simp [err]
    have hg0 : gradNorm err = 0 := by
      rw [he0]
      have hsq : (gradNorm (0 : GridFun N)) ^ 2 = 0 := by
        rw [sq_gradNorm, edgeInner_grad_def]
        simp
      exact sq_eq_zero_iff.mp hsq
    rw [hg0]
    positivity
  | succ m' =>
    obtain ⟨hm0, hbd⟩ := hconv K hK hdt hm
    let φ := convexSplittingSeq θ₀ ε dt (gridSample (N := N) (fourierProj K 4 (Φ 0)))
    let errSeq : ℕ → GridFun N :=
      fun j ↦ gridSample (N := N) (fourierProj K 4 (Φ ((j : ℝ) * dt))) - φ j
    have hgrad_le_sum : (gradNorm err) ^ 2 ≤
        ∑ j ∈ Finset.Icc 1 (m' + 1), (gradNorm (errSeq j)) ^ 2 :=
      Finset.single_le_sum (f := fun j : ℕ ↦ (gradNorm (errSeq j)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hmul_le : ε ^ 2 * dt * (gradNorm err) ^ 2 ≤
        ε ^ 2 * dt * ∑ j ∈ Finset.Icc 1 (m' + 1), (gradNorm (errSeq j)) ^ 2 :=
      mul_le_mul_of_nonneg_left hgrad_le_sum (by positivity)
    have hsqrt_le : ε * Real.sqrt dt * gradNorm err ≤
        Real.sqrt (ε ^ 2 * dt * ∑ j ∈ Finset.Icc 1 (m' + 1), (gradNorm (errSeq j)) ^ 2) := by
      have hsq : (ε * Real.sqrt dt * gradNorm err) ^ 2 = ε ^ 2 * dt * (gradNorm err) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hdt.le]
      rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg hε.le (Real.sqrt_nonneg _))
        (gradNorm_nonneg err)), hsq]
      exact Real.sqrt_le_sqrt hmul_le
    have hlin_err : ε * Real.sqrt dt * gradNorm err ≤ C₂ * (dt + (meshSize N) ^ 2) := by
      have hh0_nn : 0 ≤ hMinusOneNorm ⟨err, (mem_meanZeroGrid_iff _).mpr hm0⟩ :=
        hMinusOneNorm_nonneg _
      linarith
    have hεrt_pos : 0 < ε * Real.sqrt dt := mul_pos hε (Real.sqrt_pos.mpr hdt)
    have hdiv : gradNorm err ≤ (C₂ / ε) * ((dt + (meshSize N) ^ 2) / Real.sqrt dt) := by
      rw [show (C₂ / ε) * ((dt + (meshSize N) ^ 2) / Real.sqrt dt) =
          (C₂ * (dt + (meshSize N) ^ 2)) / (ε * Real.sqrt dt) by ring]
      exact (le_div_iff₀' hεrt_pos).mpr hlin_err
    let h := meshSize N
    have hrt_dt_pos : 0 < Real.sqrt dt := Real.sqrt_pos.mpr hdt
    have hterm1 : dt / Real.sqrt dt = Real.sqrt dt := by
      rw [div_eq_iff hrt_dt_pos.ne', Real.mul_self_sqrt hdt.le]
    have h_le_dt : h ≤ dt / C_L := (le_div_iff₀' hCL).mpr hlin
    have hrt_h : Real.sqrt h ≤ Real.sqrt dt / Real.sqrt C_L := by
      rw [← Real.sqrt_div hdt.le C_L]
      exact Real.sqrt_le_sqrt h_le_dt
    have hterm2 : h ^ 2 / Real.sqrt dt ≤ (Real.sqrt C_L)⁻¹ * (h * Real.sqrt h) := by
      have hsq_h : h ^ 2 = (h * Real.sqrt h) * Real.sqrt h := by
        calc h ^ 2 = h * h := sq h
          _ = h * (Real.sqrt h * Real.sqrt h) := by rw [Real.mul_self_sqrt hh_pos.le]
          _ = (h * Real.sqrt h) * Real.sqrt h := by ring
      rw [hsq_h, mul_div_assoc]
      have hdiv_h : Real.sqrt h / Real.sqrt dt ≤ (Real.sqrt C_L)⁻¹ := by
        rw [div_le_iff₀ hrt_dt_pos]
        calc Real.sqrt h ≤ Real.sqrt dt / Real.sqrt C_L := hrt_h
          _ = (Real.sqrt C_L)⁻¹ * Real.sqrt dt := by ring
      calc (h * Real.sqrt h) * (Real.sqrt h / Real.sqrt dt)
          ≤ (h * Real.sqrt h) * (Real.sqrt C_L)⁻¹ :=
            mul_le_mul_of_nonneg_left hdiv_h (mul_nonneg (hh_pos.le : 0 ≤ h) (Real.sqrt_nonneg h))
        _ = (Real.sqrt C_L)⁻¹ * (h * Real.sqrt h) := by ring
    have hfrac : (dt + h ^ 2) / Real.sqrt dt ≤
        max 1 (Real.sqrt C_L)⁻¹ * (Real.sqrt dt + h * Real.sqrt h) := by
      rw [add_div, hterm1]
      have h1 : Real.sqrt dt ≤ max 1 (Real.sqrt C_L)⁻¹ * Real.sqrt dt :=
        le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_left _ _)
      have h2 : h ^ 2 / Real.sqrt dt ≤ max 1 (Real.sqrt C_L)⁻¹ * (h * Real.sqrt h) :=
        hterm2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (hh_pos.le : 0 ≤ h) (Real.sqrt_nonneg h)))
      linarith
    calc gradNorm err ≤ (C₂ / ε) * ((dt + h ^ 2) / Real.sqrt dt) := hdiv
      _ ≤ (C₂ / ε) * (max 1 (Real.sqrt C_L)⁻¹ * (Real.sqrt dt + h * Real.sqrt h)) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = C₃ * (Real.sqrt dt + h * Real.sqrt h) := by dsimp [C₃]; ring

private lemma mul_sqrt_eq_rpow {x : ℝ} (hx : 0 < x) : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
  calc x * Real.sqrt x = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = x ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hx 1 (1 / 2)).symm
    _ = x ^ (3 / 2 : ℝ) := by congr 1; norm_num

private lemma mesh_rpow_inv_le {h r : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hhr : h ≤ r ^ 3) :
    Real.sqrt h / h ^ (1 / 8 : ℝ) ≤ r ∧ (h * Real.sqrt h) / h ^ (1 / 8 : ℝ) ≤ r := by
  have h1 : Real.sqrt h / h ^ (1 / 8 : ℝ) = h ^ (3 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hh]
    congr 1; norm_num
  have h2 : (h * Real.sqrt h) / h ^ (1 / 8 : ℝ) = h ^ (11 / 8 : ℝ) := by
    rw [mul_sqrt_eq_rpow hh, ← Real.rpow_sub hh]
    congr 1; norm_num
  have hpow38 : (h ^ (3 / 8 : ℝ)) ^ 8 = h ^ 3 := by
    rw [← Real.rpow_natCast (h ^ (3 / 8 : ℝ)) 8, ← Real.rpow_mul hh.le]
    norm_num
  have hpow118 : (h ^ (11 / 8 : ℝ)) ^ 8 = h ^ 11 := by
    rw [← Real.rpow_natCast (h ^ (11 / 8 : ℝ)) 8, ← Real.rpow_mul hh.le]
    norm_num
  have h3_le : h ^ 3 ≤ r ^ 8 := by
    calc h ^ 3 ≤ (r ^ 3) ^ 3 := pow_le_pow_left₀ hh.le hhr 3
      _ = r ^ 9 := by ring
      _ = r ^ 8 * r := by ring
      _ ≤ r ^ 8 * 1 := mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr.le 8)
      _ = r ^ 8 := mul_one _
  have h11_le : h ^ 11 ≤ r ^ 8 := by
    have hpow_le : h ^ 11 ≤ h ^ 3 := by
      have : h ^ 8 ≤ 1 := pow_le_one₀ hh.le hh1
      calc h ^ 11 = h ^ 3 * h ^ 8 := by ring
        _ ≤ h ^ 3 * 1 := mul_le_mul_of_nonneg_left this (pow_nonneg hh.le 3)
        _ = h ^ 3 := mul_one _
    exact hpow_le.trans h3_le
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact le_of_pow_le_pow_left₀ (by norm_num) hr.le (hpow38.symm ▸ h3_le)
  · rw [h2]
    exact le_of_pow_le_pow_left₀ (by norm_num) hr.le (hpow118.symm ▸ h11_le)

/-- Lemma 2.5 (`\label{lem:sep-num-sol}`, Equation (2.16)): under regularity $\Phi \in \mathcal{R}$,
strict separation $1 \pm \Phi \ge \epsilon_0$, and a linear mesh-time refinement
$C_L h \le \Delta t \le C_U h$, the convex-splitting iterates satisfy
$1 \pm \phi^m \ge \epsilon_0 / 2$ for all $m \Delta t \le T$ when $h$ is sufficiently small. -/
theorem convexSplittingSeq_strict_separation {θ₀ ε T ε₀ C_L C_U : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hε₀ : 0 < ε₀) (hCL : 0 < C_L) {Φ Φ_t : ℝ → TorusCk 2} (hR : InRegularityClass T Φ)
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1)
    (hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t) (hsep : HasStrictSeparation T ε₀ Φ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ {dt : ℝ}, 0 < dt → C_L * meshSize (2 * K + 1) ≤ dt →
      dt ≤ C_U * meshSize (2 * K + 1) → ∀ m : ℕ, (m : ℝ) * dt ≤ T →
        ∀ p : GridIdx (2 * K + 1),
          ε₀ / 2 ≤ 1 + convexSplittingSeq θ₀ ε dt
            (gridSample (N := 2 * K + 1) (fourierProj K 4 (Φ 0))) m p ∧
          ε₀ / 2 ≤ 1 - convexSplittingSeq θ₀ ε dt
            (gridSample (N := 2 * K + 1) (fourierProj K 4 (Φ 0))) m p := by
  obtain ⟨K_sep, _, _, hproj_sep⟩ := fourierProj_strict_separation hT hε₀ hR hsep
  obtain ⟨K_conv, _, _, hconv⟩ := convexSplitting_convergence hε hT hR hd hpde
  obtain ⟨K_grad, C₃, hC₃, hgrad⟩ := gradNorm_err_le_sqrt_form hε hT hCL hR hd hpde
  let M_inv : ℝ := invConst (1 / 8 : ℝ)
  have hMinv : 0 < M_inv := invConst_pos (by norm_num)
  let A_cu : ℝ := Real.sqrt (max C_U 1) + 1
  have hAcu : 0 < A_cu := by positivity
  let r : ℝ := min 1 (ε₀ / (4 * M_inv * C₃ * A_cu))
  have hr_pos : 0 < r := lt_min zero_lt_one (by positivity)
  have hr_le1 : r ≤ 1 := min_le_left _ _
  obtain ⟨K_mesh, hK_mesh_lt⟩ := exists_nat_one_div_lt (show 0 < r ^ 3 by positivity)
  let K₀ : ℕ := max (max K_sep K_conv) (max K_grad K_mesh)
  refine ⟨K₀, fun K hK dt hdt hlinL hlinU m hm p ↦ ?_⟩
  have hK_sep : K ≥ K_sep := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK_conv : K ≥ K_conv := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK_grad : K ≥ K_grad := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK_mesh : K ≥ K_mesh := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  let N : ℕ := 2 * K + 1
  let h : ℝ := meshSize N
  have hh_pos : 0 < h := meshSize_pos N
  have hh_le_r3 : h ≤ r ^ 3 := by
    have hm1 : h ≤ 1 / ((K_mesh : ℝ) + 1) := by
      rw [show h = meshSize (2 * K + 1) from rfl, meshSize_eq, one_div]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast (by omega : K_mesh + 1 ≤ 2 * K + 1)
    exact hm1.trans hK_mesh_lt.le
  have hh1 : h ≤ 1 := hh_le_r3.trans (pow_le_one₀ hr_pos.le hr_le1)
  obtain ⟨hr1, hr2⟩ := mesh_rpow_inv_le hh_pos hh1 hr_pos hr_le1 hh_le_r3
  let u₀ : GridFun N := gridSample (fourierProj K 4 (Φ 0))
  let φ := convexSplittingSeq θ₀ ε dt u₀
  let err : GridFun N := gridSample (fourierProj K 4 (Φ ((m : ℝ) * dt))) - φ m
  obtain ⟨herr_mean, _⟩ := hconv K hK_conv hdt hm
  let errMZ : MeanZeroGrid N := ⟨err, (mem_meanZeroGrid_iff _).mpr herr_mean⟩
  have hlinf := linfNorm_le_inv_gradNorm (δ₀ := 1 / 8) (by norm_num) errMZ
  have hgr := hgrad K hK_grad hdt hlinL m hm
  have hdt_le : Real.sqrt dt ≤ Real.sqrt (max C_U 1) * Real.sqrt h := by
    have hCU : dt ≤ max C_U 1 * h :=
      hlinU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh_pos.le)
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hCU
  have hrt_inv : (Real.sqrt dt + h * Real.sqrt h) / h ^ (1 / 8 : ℝ) ≤ A_cu * r := by
    have hpow_pos : 0 < h ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hh_pos _
    have h1 : Real.sqrt dt / h ^ (1 / 8 : ℝ) ≤ Real.sqrt (max C_U 1) * r := by
      calc Real.sqrt dt / h ^ (1 / 8 : ℝ)
          ≤ (Real.sqrt (max C_U 1) * Real.sqrt h) / h ^ (1 / 8 : ℝ) :=
            div_le_div_of_nonneg_right hdt_le hpow_pos.le
        _ = Real.sqrt (max C_U 1) * (Real.sqrt h / h ^ (1 / 8 : ℝ)) := by ring
        _ ≤ Real.sqrt (max C_U 1) * r := mul_le_mul_of_nonneg_left hr1 (Real.sqrt_nonneg _)
    calc (Real.sqrt dt + h * Real.sqrt h) / h ^ (1 / 8 : ℝ)
        = Real.sqrt dt / h ^ (1 / 8 : ℝ) + (h * Real.sqrt h) / h ^ (1 / 8 : ℝ) := add_div _ _ _
      _ ≤ Real.sqrt (max C_U 1) * r + r := add_le_add h1 hr2
      _ = A_cu * r := by dsimp [A_cu]; ring
  have herr_linf : linfNorm err ≤ ε₀ / 4 := by
    have h1 : linfNorm err ≤
        M_inv * C₃ * ((Real.sqrt dt + h * Real.sqrt h) / h ^ (1 / 8 : ℝ)) := by
      have hpow_pos : 0 < h ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hh_pos _
      calc linfNorm err ≤ M_inv * gradNorm err / h ^ (1 / 8 : ℝ) := hlinf
        _ ≤ M_inv * (C₃ * (Real.sqrt dt + h * Real.sqrt h)) / h ^ (1 / 8 : ℝ) := by gcongr
        _ = M_inv * C₃ * ((Real.sqrt dt + h * Real.sqrt h) / h ^ (1 / 8 : ℝ)) := by ring
    have h2 : M_inv * C₃ * ((Real.sqrt dt + h * Real.sqrt h) / h ^ (1 / 8 : ℝ)) ≤
        M_inv * C₃ * (A_cu * r) :=
      mul_le_mul_of_nonneg_left hrt_inv (by positivity)
    have h3 : M_inv * C₃ * (A_cu * r) ≤ ε₀ / 4 := by
      have hr_bd : r ≤ ε₀ / (4 * M_inv * C₃ * A_cu) := min_le_right _ _
      have hden : 4 * M_inv * C₃ * A_cu ≠ 0 := by positivity
      calc M_inv * C₃ * (A_cu * r)
          ≤ M_inv * C₃ * (A_cu * (ε₀ / (4 * M_inv * C₃ * A_cu))) := by gcongr
        _ = ε₀ / 4 := by field_simp [hden]
    exact h1.trans (h2.trans h3)
  have herr_pt : |err p| ≤ ε₀ / 4 := (abs_apply_le_linfNorm err p).trans herr_linf
  have herr_abs := abs_le.mp herr_pt
  have hm_mem : (m : ℝ) * dt ∈ Icc 0 T := ⟨by positivity, hm⟩
  have hΦN_sep := (hproj_sep K hK_sep ((m : ℝ) * dt) hm_mem).1 (gridPoint N p)
  have hdiff : err p = gridSample (N := N) (fourierProj K 4 (Φ ((m : ℝ) * dt))) p - φ m p := rfl
  rw [gridSample_apply] at hdiff
  exact ⟨by linarith [hΦN_sep.1, herr_abs.2], by linarith [hΦN_sep.2, herr_abs.1]⟩

private lemma err_l2_bound_aux {N : ℕ} [NeZero N] {C₂ C₃ C_L dt h M_cross C_2p : ℝ}
    (hCL : 0 < C_L) (hdt : 0 < dt) (hh : 0 < h) (hh1 : h ≤ 1) (hlinL : C_L * h ≤ dt)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hM_eq : M_cross = 1 + (Real.sqrt C_L)⁻¹ + C_L⁻¹)
    (hC2p_eq : C_2p = Real.sqrt (C₂ * C₃ * M_cross) + Real.sqrt (C₂ * C₃))
    {e : MeanZeroGrid N} (hm1 : hMinusOneNorm e ≤ C₂ * (dt + h ^ 2))
    (hgr : gradNorm e.1 ≤ C₃ * (Real.sqrt dt + h * Real.sqrt h)) :
    l2Norm e.1 ≤ C_2p * (dt ^ (3 / 4 : ℝ) + h ^ (7 / 4 : ℝ)) := by
  have hint := l2Norm_le_sqrt_hMinusOne_mul_grad e
  have hprod_sq : (l2Norm e.1) ^ 2 ≤
      C₂ * C₃ * ((dt + h ^ 2) * (Real.sqrt dt + h * Real.sqrt h)) := by
    have hsq1 := pow_le_pow_left₀ (l2Norm_nonneg _) hint 2
    have hsq2 : (Real.sqrt (hMinusOneNorm e) * Real.sqrt (gradNorm e.1)) ^ 2 =
        hMinusOneNorm e * gradNorm e.1 := by
      rw [mul_pow, Real.sq_sqrt (hMinusOneNorm_nonneg e), Real.sq_sqrt (gradNorm_nonneg e.1)]
    have hmul := mul_le_mul hm1 hgr (gradNorm_nonneg _) (by positivity)
    calc (l2Norm e.1) ^ 2 ≤ hMinusOneNorm e * gradNorm e.1 := hsq1.trans_eq hsq2
      _ ≤ (C₂ * (dt + h ^ 2)) * (C₃ * (Real.sqrt dt + h * Real.sqrt h)) := hmul
      _ = C₂ * C₃ * ((dt + h ^ 2) * (Real.sqrt dt + h * Real.sqrt h)) := by ring
  have h_le_dt : h ≤ dt / C_L := (le_div_iff₀' hCL).mpr hlinL
  have hrt_h : Real.sqrt h ≤ Real.sqrt dt / Real.sqrt C_L := by
    rw [← Real.sqrt_div hdt.le C_L]
    exact Real.sqrt_le_sqrt h_le_dt
  have hterm_a : dt * (h * Real.sqrt h) ≤ (Real.sqrt C_L)⁻¹ * (dt * Real.sqrt dt) := by
    have h1 : h * Real.sqrt h ≤ (Real.sqrt C_L)⁻¹ * Real.sqrt dt := by
      calc h * Real.sqrt h ≤ 1 * Real.sqrt h :=
            mul_le_mul_of_nonneg_right hh1 (Real.sqrt_nonneg _)
        _ = Real.sqrt h := one_mul _
        _ ≤ Real.sqrt dt / Real.sqrt C_L := hrt_h
        _ = (Real.sqrt C_L)⁻¹ * Real.sqrt dt := by ring
    calc dt * (h * Real.sqrt h) ≤ dt * ((Real.sqrt C_L)⁻¹ * Real.sqrt dt) :=
          mul_le_mul_of_nonneg_left h1 hdt.le
      _ = (Real.sqrt C_L)⁻¹ * (dt * Real.sqrt dt) := by ring
  have hterm_b : h ^ 2 * Real.sqrt dt ≤ C_L⁻¹ * (dt * Real.sqrt dt) := by
    have h1 : h ^ 2 ≤ C_L⁻¹ * dt := by
      calc h ^ 2 = h * h := sq h
        _ ≤ 1 * (dt / C_L) := mul_le_mul hh1 h_le_dt hh.le zero_le_one
        _ = C_L⁻¹ * dt := by ring
    calc h ^ 2 * Real.sqrt dt ≤ (C_L⁻¹ * dt) * Real.sqrt dt :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = C_L⁻¹ * (dt * Real.sqrt dt) := by ring
  have hpoly : (dt + h ^ 2) * (Real.sqrt dt + h * Real.sqrt h) ≤
      M_cross * (dt * Real.sqrt dt) + h ^ 3 * Real.sqrt h := by
    have hexp : (dt + h ^ 2) * (Real.sqrt dt + h * Real.sqrt h) =
        dt * Real.sqrt dt + dt * (h * Real.sqrt h) + h ^ 2 * Real.sqrt dt +
          h ^ 3 * Real.sqrt h := by ring
    rw [hexp, hM_eq]
    linarith
  have hdt32 : dt * Real.sqrt dt = dt ^ (3 / 2 : ℝ) := mul_sqrt_eq_rpow hdt
  have hh72 : h ^ 3 * Real.sqrt h = h ^ (7 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast h 3, ← Real.rpow_add hh]
    congr 1; norm_num
  rw [hdt32, hh72] at hpoly
  have hM_nn : 0 ≤ M_cross := by rw [hM_eq]; positivity
  let a : ℝ := Real.sqrt (C₂ * C₃ * M_cross) * dt ^ (3 / 4 : ℝ)
  let b : ℝ := Real.sqrt (C₂ * C₃) * h ^ (7 / 4 : ℝ)
  have ha_nn : 0 ≤ a := by positivity
  have hb_nn : 0 ≤ b := by positivity
  have h1 : C₂ * C₃ * (M_cross * dt ^ (3 / 2 : ℝ) + h ^ (7 / 2 : ℝ)) ≤ a ^ 2 + b ^ 2 := by
    dsimp [a, b]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast (dt ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hdt.le,
      ← Real.rpow_natCast (h ^ (7 / 4 : ℝ)) 2, ← Real.rpow_mul hh.le]
    norm_num
    linarith
  have h2 : a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
    nlinarith [mul_nonneg ha_nn hb_nn]
  have hsq_final : (l2Norm e.1) ^ 2 ≤ (a + b) ^ 2 :=
    hprod_sq.trans ((mul_le_mul_of_nonneg_left hpoly (by positivity)).trans (h1.trans h2))
  have hl2_le : l2Norm e.1 ≤ a + b := by nlinarith [l2Norm_nonneg e.1]
  have h34 : a + b ≤ C_2p * (dt ^ (3 / 4 : ℝ) + h ^ (7 / 4 : ℝ)) := by
    dsimp [a, b]
    rw [hC2p_eq]
    have ha : Real.sqrt (C₂ * C₃ * M_cross) ≤
        Real.sqrt (C₂ * C₃ * M_cross) + Real.sqrt (C₂ * C₃) := by
      linarith [Real.sqrt_nonneg (C₂ * C₃)]
    have hb : Real.sqrt (C₂ * C₃) ≤
        Real.sqrt (C₂ * C₃ * M_cross) + Real.sqrt (C₂ * C₃) := by
      linarith [Real.sqrt_nonneg (C₂ * C₃ * M_cross)]
    have hp1 : 0 ≤ dt ^ (3 / 4 : ℝ) := by positivity
    have hp2 : 0 ≤ h ^ (7 / 4 : ℝ) := by positivity
    nlinarith
  exact hl2_le.trans h34

/-- Single-step discrete difference bounds (2.23)--(2.24) for $\phi^{k+1} - \phi^k$ in
$H_h^{-1}$, $\ell^2$, and $H_h^1$ along the convex-splitting trajectory under linear refinement
$C_L h \le \Delta t \le C_U h$. -/
theorem convexSplittingSeq_diff_bounds {θ₀ ε T ε₀ C_L C_U : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hε₀ : 0 < ε₀) (hCL : 0 < C_L) {Φ Φ_t : ℝ → TorusCk 2} (hR : InRegularityClass T Φ)
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1)
    (hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t) (hsep : HasStrictSeparation T ε₀ Φ) :
    ∃ (K₀ : ℕ) (C_d1 C_d2 C_d3 : ℝ), 0 ≤ C_d1 ∧ 0 ≤ C_d2 ∧ 0 ≤ C_d3 ∧
      ∀ K ≥ K₀, ∀ {dt : ℝ}, 0 < dt → C_L * meshSize (2 * K + 1) ≤ dt →
        dt ≤ C_U * meshSize (2 * K + 1) → ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) * dt ≤ T) →
          let N : ℕ := 2 * K + 1
          let φ := convexSplittingSeq θ₀ ε dt (gridSample (N := N) (fourierProj K 4 (Φ 0)))
          let diff := φ (k + 1) - φ k
          ∃ hmean : gridMean diff = 0,
            hMinusOneNorm ⟨diff, (mem_meanZeroGrid_iff _).mpr hmean⟩ ≤ C_d1 * dt ∧
            l2Norm diff ≤
              C_d2 * (dt ^ (3 / 4 : ℝ) + (meshSize N) ^ (7 / 4 : ℝ)) ∧
            gradNorm diff ≤
              C_d3 * (dt ^ (1 / 2 : ℝ) + (meshSize N) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₄, C₅, C₆, hC₄, hC₅, hC₆, htemp⟩ :=
    temporal_diff_proj_bounds hT hε₀ hR hsep hd hpde
  obtain ⟨K_conv, C₂, hC₂, hconv⟩ := convexSplitting_convergence hε hT hR hd hpde
  obtain ⟨K_grad, C₃, hC₃, hgrad⟩ := gradNorm_err_le_sqrt_form hε hT hCL hR hd hpde
  let target_h : ℝ := min 1 (1 / max C_U 1)
  have htarget_pos : 0 < target_h := by positivity
  obtain ⟨K_mesh, hK_mesh_lt⟩ := exists_nat_one_div_lt htarget_pos
  let K₀ : ℕ := max (max K_conv K_grad) K_mesh
  let M_cross : ℝ := 1 + (Real.sqrt C_L)⁻¹ + C_L⁻¹
  have hM_cross : 0 ≤ M_cross := by positivity
  let C_2p : ℝ := Real.sqrt (C₂ * C₃ * M_cross) + Real.sqrt (C₂ * C₃)
  let C_d1 : ℝ := C₄ + 2 * C₂ * (1 + C_L⁻¹)
  let C_d2 : ℝ := C₅ + 2 * C_2p
  let C_d3 : ℝ := C₆ + 2 * C₃
  refine ⟨K₀, C_d1, C_d2, C_d3, by positivity, by positivity, by positivity,
    fun K hK dt hdt hlinL hlinU k hk1 ↦ ?_⟩
  have hK_conv : K ≥ K_conv := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK_grad : K ≥ K_grad := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK_mesh : K ≥ K_mesh := (le_max_right _ _).trans hK
  intro N φ diff
  let h : ℝ := meshSize N
  have hh_pos : 0 < h := meshSize_pos N
  have hh_lt : h < target_h := by
    have hm1 : h ≤ 1 / ((K_mesh : ℝ) + 1) := by
      rw [show h = meshSize (2 * K + 1) from rfl, meshSize_eq, one_div]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast (by omega : K_mesh + 1 ≤ 2 * K + 1)
    exact hm1.trans_lt hK_mesh_lt
  have hh1 : h ≤ 1 := hh_lt.le.trans (min_le_left _ _)
  have hdt1 : dt ≤ 1 := by
    have hmax_pos : 0 < max C_U 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc dt ≤ C_U * h := hlinU
      _ ≤ max C_U 1 * h := mul_le_mul_of_nonneg_right (le_max_left _ _) hh_pos.le
      _ ≤ max C_U 1 * (1 / max C_U 1) :=
          mul_le_mul_of_nonneg_left (hh_lt.le.trans (min_le_right _ _)) hmax_pos.le
      _ = 1 := mul_one_div_cancel hmax_pos.ne'
  have hk_T : (k : ℝ) * dt ≤ T := by
    have hle : (k : ℝ) * dt ≤ ((k + 1 : ℕ) : ℝ) * dt := by
      refine mul_le_mul_of_nonneg_right ?_ hdt.le
      exact_mod_cast Nat.le_succ k
    exact hle.trans hk1
  have hmean_diff : gridMean diff = 0 := by
    dsimp [diff, φ]
    rw [gridMean_sub, convexSplittingSeq_gridMean, convexSplittingSeq_gridMean, sub_self]
  let ΦN : ℕ → GridFun N := fun m ↦ gridSample (fourierProj K 4 (Φ ((m : ℝ) * dt)))
  let err : ℕ → GridFun N := fun m ↦ ΦN m - φ m
  have hsplit : diff = (ΦN (k + 1) - ΦN k) - err (k + 1) + err k := by
    ext p
    dsimp [diff, err, ΦN]
    ring
  obtain ⟨hm_td, htd_m1, htd_l2, htd_gr⟩ := htemp K 4 (s := (k : ℝ) * dt)
    (t := ((k + 1 : ℕ) : ℝ) * dt) (by positivity) (by push_cast; linarith) hk1
  have hdt_sub : ((k + 1 : ℕ) : ℝ) * dt - (k : ℝ) * dt = dt := by push_cast; ring
  rw [hdt_sub] at htd_m1 htd_l2 htd_gr
  obtain ⟨hm_ek, hek_bd⟩ := hconv K hK_conv hdt hk_T
  obtain ⟨hm_ek1, hek1_bd⟩ := hconv K hK_conv hdt hk1
  have hgr_k : gradNorm (err k) ≤ C₃ * (Real.sqrt dt + h * Real.sqrt h) :=
    hgrad K hK_grad hdt hlinL k hk_T
  have hgr_k1 : gradNorm (err (k + 1)) ≤ C₃ * (Real.sqrt dt + h * Real.sqrt h) :=
    hgrad K hK_grad hdt hlinL (k + 1) hk1
  have hm1_k : hMinusOneNorm ⟨err k, (mem_meanZeroGrid_iff _).mpr hm_ek⟩ ≤ C₂ * (dt + h ^ 2) := by
    linarith [Real.sqrt_nonneg (ε ^ 2 * dt * ∑ m ∈ Finset.Icc 1 k, (gradNorm (err m)) ^ 2)]
  have hm1_k1 :
      hMinusOneNorm ⟨err (k + 1), (mem_meanZeroGrid_iff _).mpr hm_ek1⟩ ≤ C₂ * (dt + h ^ 2) := by
    linarith [Real.sqrt_nonneg
      (ε ^ 2 * dt * ∑ m ∈ Finset.Icc 1 (k + 1), (gradNorm (err m)) ^ 2)]
  let mzTD : MeanZeroGrid N := ⟨ΦN (k + 1) - ΦN k, (mem_meanZeroGrid_iff _).mpr hm_td⟩
  let mzEk : MeanZeroGrid N := ⟨err k, (mem_meanZeroGrid_iff _).mpr hm_ek⟩
  let mzEk1 : MeanZeroGrid N := ⟨err (k + 1), (mem_meanZeroGrid_iff _).mpr hm_ek1⟩
  have hl2_ek : l2Norm (err k) ≤ C_2p * (dt ^ (3 / 4 : ℝ) + h ^ (7 / 4 : ℝ)) :=
    err_l2_bound_aux hCL hdt hh_pos hh1 hlinL hC₂.le hC₃.le rfl rfl (e := mzEk) hm1_k hgr_k
  have hl2_ek1 : l2Norm (err (k + 1)) ≤ C_2p * (dt ^ (3 / 4 : ℝ) + h ^ (7 / 4 : ℝ)) :=
    err_l2_bound_aux hCL hdt hh_pos hh1 hlinL hC₂.le hC₃.le rfl rfl (e := mzEk1) hm1_k1 hgr_k1
  have hm1_diff : hMinusOneNorm ⟨diff, (mem_meanZeroGrid_iff _).mpr hmean_diff⟩ ≤ C_d1 * dt := by
    have hmz_eq : (⟨diff, (mem_meanZeroGrid_iff _).mpr hmean_diff⟩ : MeanZeroGrid N) =
        mzTD + (-mzEk1) + mzEk := by
      ext p
      change diff p = (ΦN (k + 1) - ΦN k) p + -(err (k + 1) p) + err k p
      rw [congrFun hsplit p]
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have htri : hMinusOneNorm ⟨diff, (mem_meanZeroGrid_iff _).mpr hmean_diff⟩ ≤
        hMinusOneNorm mzTD + hMinusOneNorm mzEk1 + hMinusOneNorm mzEk := by
      rw [hmz_eq]
      calc hMinusOneNorm (mzTD + (-mzEk1) + mzEk)
          ≤ hMinusOneNorm (mzTD + (-mzEk1)) + hMinusOneNorm mzEk := hMinusOneNorm_add_le _ _
        _ ≤ (hMinusOneNorm mzTD + hMinusOneNorm (-mzEk1)) + hMinusOneNorm mzEk :=
            add_le_add (hMinusOneNorm_add_le _ _) le_rfl
        _ = hMinusOneNorm mzTD + hMinusOneNorm mzEk1 + hMinusOneNorm mzEk := by
            rw [hMinusOneNorm_neg]
    have hh2_dt : dt + h ^ 2 ≤ (1 + C_L⁻¹) * dt := by
      have h_le_dt : h ≤ dt / C_L := (le_div_iff₀' hCL).mpr hlinL
      have hsq_le : h ^ 2 ≤ C_L⁻¹ * dt := by
        calc h ^ 2 = h * h := sq h
          _ ≤ 1 * (dt / C_L) := mul_le_mul hh1 h_le_dt hh_pos.le zero_le_one
          _ = C_L⁻¹ * dt := by ring
      linarith
    calc hMinusOneNorm ⟨diff, (mem_meanZeroGrid_iff _).mpr hmean_diff⟩
        ≤ hMinusOneNorm mzTD + hMinusOneNorm mzEk1 + hMinusOneNorm mzEk := htri
      _ ≤ C₄ * dt + C₂ * (dt + h ^ 2) + C₂ * (dt + h ^ 2) := by
          linarith [htd_m1, hm1_k, hm1_k1]
      _ ≤ C₄ * dt + 2 * C₂ * ((1 + C_L⁻¹) * dt) := by nlinarith
      _ = C_d1 * dt := by dsimp [C_d1]; ring
  have hdt_le_34 : dt ≤ dt ^ (3 / 4 : ℝ) := by
    calc dt = dt ^ (1 : ℝ) := (Real.rpow_one dt).symm
      _ ≤ dt ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hdt hdt1 (by norm_num)
  have hdt_le_12 : dt ≤ Real.sqrt dt := by
    calc dt = Real.sqrt dt * Real.sqrt dt := (Real.mul_self_sqrt hdt.le).symm
      _ ≤ 1 * Real.sqrt dt := mul_le_mul_of_nonneg_right
          ((Real.sqrt_le_one).mpr hdt1) (Real.sqrt_nonneg _)
      _ = Real.sqrt dt := one_mul _
  have hl2_diff : l2Norm diff ≤ C_d2 * (dt ^ (3 / 4 : ℝ) + h ^ (7 / 4 : ℝ)) := by
    have htri : l2Norm diff ≤
        l2Norm (ΦN (k + 1) - ΦN k) + l2Norm (err (k + 1)) + l2Norm (err k) := by
      rw [hsplit]
      calc l2Norm (ΦN (k + 1) - ΦN k + (-err (k + 1)) + err k)
          ≤ l2Norm (ΦN (k + 1) - ΦN k + (-err (k + 1))) + l2Norm (err k) := l2Norm_add_le _ _
        _ ≤ l2Norm (ΦN (k + 1) - ΦN k) + l2Norm (-err (k + 1)) + l2Norm (err k) :=
            add_le_add (l2Norm_add_le _ _) le_rfl
        _ = _ := by rw [l2Norm_neg]
    have htd_34 : l2Norm (ΦN (k + 1) - ΦN k) ≤ C₅ * (dt ^ (3 / 4 : ℝ) + h ^ (7 / 4 : ℝ)) :=
      htd_l2.trans (mul_le_mul_of_nonneg_left
        (by linarith [show 0 ≤ h ^ (7 / 4 : ℝ) by positivity]) hC₅)
    dsimp [C_d2]
    linarith
  have hgrad_diff : gradNorm diff ≤ C_d3 * (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) := by
    have htri : gradNorm diff ≤
        gradNorm (ΦN (k + 1) - ΦN k) + gradNorm (err (k + 1)) + gradNorm (err k) := by
      rw [hsplit]
      calc gradNorm (ΦN (k + 1) - ΦN k + (-err (k + 1)) + err k)
          ≤ gradNorm (ΦN (k + 1) - ΦN k + (-err (k + 1))) + gradNorm (err k) :=
            gradNorm_add_le _ _
        _ ≤ gradNorm (ΦN (k + 1) - ΦN k) + gradNorm (-err (k + 1)) + gradNorm (err k) :=
            add_le_add (gradNorm_add_le _ _) le_rfl
        _ = _ := by rw [gradNorm_neg]
    have h12 : Real.sqrt dt = dt ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow dt
    have h32 : h * Real.sqrt h = h ^ (3 / 2 : ℝ) := mul_sqrt_eq_rpow hh_pos
    rw [h12, h32] at hgr_k hgr_k1
    have htd_12 : gradNorm (ΦN (k + 1) - ΦN k) ≤ C₆ * (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) :=
      htd_gr.trans (mul_le_mul_of_nonneg_left (by
        rw [← h12]
        linarith [show 0 ≤ h ^ (3 / 2 : ℝ) by positivity]) hC₆)
    dsimp [C_d3]
    linarith
  exact ⟨hmean_diff, hm1_diff, hl2_diff, hgrad_diff⟩

/-- Lemma 2.6 (`\label{lem:Rk-bound}`, Equation (2.19)): along consecutive convex-splitting
iterates $\phi^k, \phi^{k+1}$ satisfying strict separation and linear mesh-time refinement
$C_L h \le \Delta t \le C_U h$, the energy difference $R_k$ satisfies
$R_k \le C_R (\Delta t^{1/2} + h^{3/2})$ with $C_R > 0$ independent of $k, h, \Delta t$. -/
theorem rkQuantity_bound {θ₀ ε T ε₀ C_L C_U : ℝ} (hθ₀ : 0 < θ₀) (hε : 0 < ε) (hT : 0 < T)
    (hε₀ : 0 < ε₀) (hCL : 0 < C_L) {Φ Φ_t : ℝ → TorusCk 2} (hR : InRegularityClass T Φ)
    (hd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1)
    (hpde : SatisfiesCHPDE θ₀ ε T Φ Φ_t) (hsep : HasStrictSeparation T ε₀ Φ) :
    ∃ (K₀ : ℕ) (C_R : ℝ), 0 < C_R ∧ ∀ K ≥ K₀, ∀ {dt : ℝ}, 0 < dt →
      C_L * meshSize (2 * K + 1) ≤ dt → dt ≤ C_U * meshSize (2 * K + 1) →
      ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) * dt ≤ T) →
        let φ := convexSplittingSeq θ₀ ε dt (gridSample (N := 2 * K + 1) (fourierProj K 4 (Φ 0)))
        rkQuantity θ₀ ε (φ k) (φ (k + 1)) ≤
          C_R * (dt ^ (1 / 2 : ℝ) + (meshSize (2 * K + 1)) ^ (3 / 2 : ℝ)) := by
  obtain ⟨K_unif, C₁, _, hunif⟩ :=
    convexSplittingSeq_uniform_gradNorm_bound hθ₀ hε hT hε₀ hR hsep
  obtain ⟨K_sep, hsep_seq⟩ :=
    convexSplittingSeq_strict_separation hε hT hε₀ hCL hR hd hpde hsep
  obtain ⟨K_diff, _, C_d2, C_d3, _, hC_d2, _, hdiff⟩ :=
    convexSplittingSeq_diff_bounds (C_U := C_U) hε hT hε₀ hCL hR hd hpde hsep
  let target_h : ℝ := min 1 (1 / max C_U 1)
  have htarget_pos : 0 < target_h := by positivity
  obtain ⟨K_mesh, hK_mesh_lt⟩ := exists_nat_one_div_lt htarget_pos
  let K₀ : ℕ := max (max K_unif K_sep) (max K_diff K_mesh)
  have hlog8_nn : 0 ≤ Real.log (8 * ε₀⁻¹) := by
    have hε_le2 : ε₀ ≤ 2 := by
      have := (hasStrictSeparation_iff T ε₀ Φ).mp hsep 0 ⟨le_rfl, hT.le⟩ 0
      linarith
    have hle1 : 1 ≤ 8 * ε₀⁻¹ := by
      have h2 : 4 * ε₀⁻¹ ≥ 2 := by
        rw [ge_iff_le, show (2 : ℝ) = 4 * (2 : ℝ)⁻¹ by norm_num]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hε₀ hε_le2) (by norm_num)
      linarith [inv_pos.mpr hε₀]
    exact Real.log_nonneg hle1
  let C_R : ℝ := max (ε ^ 2 * C₁ * C_d3 + (Real.log (8 * ε₀⁻¹) + θ₀) * C_d2) 1
  have hC_R_pos : 0 < C_R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K₀, C_R, hC_R_pos, fun K hK dt hdt hlinL hlinU k hk1 ↦ ?_⟩
  have hK_unif : K ≥ K_unif := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK_sep : K ≥ K_sep := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK_diff : K ≥ K_diff := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK_mesh : K ≥ K_mesh := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  intro φ
  let N : ℕ := 2 * K + 1
  let h : ℝ := meshSize N
  have hh_pos : 0 < h := meshSize_pos N
  have hh_lt : h < target_h := by
    have hm1 : h ≤ 1 / ((K_mesh : ℝ) + 1) := by
      rw [show h = meshSize (2 * K + 1) from rfl, meshSize_eq, one_div]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast (by omega : K_mesh + 1 ≤ 2 * K + 1)
    exact hm1.trans_lt hK_mesh_lt
  have hh1 : h ≤ 1 := hh_lt.le.trans (min_le_left _ _)
  have hdt1 : dt ≤ 1 := by
    have hmax_pos : 0 < max C_U 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc dt ≤ C_U * h := hlinU
      _ ≤ max C_U 1 * h := mul_le_mul_of_nonneg_right (le_max_left _ _) hh_pos.le
      _ ≤ max C_U 1 * (1 / max C_U 1) :=
          mul_le_mul_of_nonneg_left (hh_lt.le.trans (min_le_right _ _)) hmax_pos.le
      _ = 1 := mul_one_div_cancel hmax_pos.ne'
  have hk_T : (k : ℝ) * dt ≤ T := by
    have hle : (k : ℝ) * dt ≤ ((k + 1 : ℕ) : ℝ) * dt :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hdt.le
    exact hle.trans hk1
  obtain ⟨_, _, hl2_diff, hgrad_diff⟩ := hdiff K hK_diff hdt hlinL hlinU k hk1
  have hgrad_k := hunif K hK_unif hdt k
  have hgrad_k1 := hunif K hK_unif hdt (k + 1)
  have hgrad_neg : gradNorm (φ k - φ (k + 1)) = gradNorm (φ (k + 1) - φ k) := by
    rw [show φ k - φ (k + 1) = -(φ (k + 1) - φ k) from by ext p; simp, gradNorm_neg]
  have hterm1 : (ε ^ 2 / 2) * ((gradNorm (φ k)) ^ 2 - (gradNorm (φ (k + 1))) ^ 2) ≤
      ε ^ 2 * C₁ * C_d3 * (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) := by
    have hid : (gradNorm (φ k)) ^ 2 - (gradNorm (φ (k + 1))) ^ 2 =
        edgeInner (discreteGrad (φ k + φ (k + 1))) (discreteGrad (φ k - φ (k + 1))) := by
      rw [sq_gradNorm, sq_gradNorm, edgeInner_grad_add_left, edgeInner_grad_sub_right,
        edgeInner_grad_sub_right, edgeInner_grad_comm (φ (k + 1)) (φ k)]
      ring
    have hcs := (le_abs_self _).trans (abs_edgeInner_grad_le (φ k + φ (k + 1)) (φ k - φ (k + 1)))
    have hle1 : gradNorm (φ k + φ (k + 1)) ≤ 2 * C₁ :=
      (gradNorm_add_le _ _).trans (by linarith)
    have hle2 : gradNorm (φ k - φ (k + 1)) ≤ C_d3 * (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) := by
      rw [hgrad_neg]; exact hgrad_diff
    have hprod : edgeInner (discreteGrad (φ k + φ (k + 1))) (discreteGrad (φ k - φ (k + 1))) ≤
        2 * C₁ * (C_d3 * (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ))) :=
      hcs.trans (mul_le_mul hle1 hle2 (gradNorm_nonneg _) (by positivity))
    nlinarith [sq_nonneg ε]
  have hsep_k : ∀ p, ε₀ / 2 ≤ 1 + φ k p ∧ ε₀ / 2 ≤ 1 - φ k p :=
    hsep_seq K hK_sep hdt hlinL hlinU k hk_T
  have hsep_k1 : ∀ p, ε₀ / 2 ≤ 1 + φ (k + 1) p ∧ ε₀ / 2 ≤ 1 - φ (k + 1) p :=
    hsep_seq K hK_sep hdt hlinL hlinU (k + 1) hk1
  have hl2_neg : l2Norm (φ k - φ (k + 1)) = l2Norm (φ (k + 1) - φ k) := by
    rw [show φ k - φ (k + 1) = -(φ (k + 1) - φ k) from by ext p; simp, l2Norm_neg]
  have hterm2 : cellInner (fun p ↦ floryHugginsPotential (φ k p)) (fun _ ↦ 1) -
        cellInner (fun p ↦ floryHugginsPotential (φ (k + 1) p)) (fun _ ↦ 1) ≤
      Real.log (8 * ε₀⁻¹) * l2Norm (φ (k + 1) - φ k) := by
    have hpt : ∀ p, floryHugginsPotential (φ k p) - floryHugginsPotential (φ (k + 1) p) ≤
        Real.log (8 * ε₀⁻¹) * |φ k p - φ (k + 1) p| := fun p ↦ by
      have hk_lt1 : -1 < φ k p ∧ φ k p < 1 :=
        ⟨by linarith [(hsep_k p).1], by linarith [(hsep_k p).2]⟩
      have hk1_le1 : -1 ≤ φ (k + 1) p ∧ φ (k + 1) p ≤ 1 :=
        ⟨by linarith [(hsep_k1 p).1], by linarith [(hsep_k1 p).2]⟩
      have hconv := floryHugginsPotential_sub_ge hk1_le1.1 hk1_le1.2 hk_lt1.1 hk_lt1.2
      have hder := abs_floryHugginsDeriv_le_of_sep hε₀ (s := φ k p)
        (by linarith [(hsep_k p).1]) (by linarith [(hsep_k p).2])
      have h1 : floryHugginsPotential (φ k p) - floryHugginsPotential (φ (k + 1) p) ≤
          floryHugginsDeriv (φ k p) * (φ k p - φ (k + 1) p) := by linarith
      have h2 : floryHugginsDeriv (φ k p) * (φ k p - φ (k + 1) p) ≤
          |floryHugginsDeriv (φ k p)| * |φ k p - φ (k + 1) p| := by
        rw [← abs_mul]; exact le_abs_self _
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hder (abs_nonneg _)))
    have hci1 : cellInner (fun p ↦ floryHugginsPotential (φ k p)) (fun _ ↦ 1) -
          cellInner (fun p ↦ floryHugginsPotential (φ (k + 1) p)) (fun _ ↦ 1) =
        cellInner (fun p ↦ floryHugginsPotential (φ k p) - floryHugginsPotential (φ (k + 1) p))
          (fun _ ↦ 1) := (cellInner_sub_left _ _ _).symm
    have hci2 := cellInner_le_cellInner_of_nonneg (N := N) (w := fun _ ↦ 1)
      (fun _ ↦ zero_le_one) hpt
    have hci3 : cellInner (fun p ↦ Real.log (8 * ε₀⁻¹) * |φ k p - φ (k + 1) p|) (fun _ ↦ 1) =
        Real.log (8 * ε₀⁻¹) * cellInner (fun p ↦ |φ k p - φ (k + 1) p|) (fun _ ↦ 1) := by
      change cellInner (Real.log (8 * ε₀⁻¹) • fun p ↦ |φ k p - φ (k + 1) p|) (fun _ ↦ 1) = _
      exact cellInner_smul_left _ _ _
    have hcs := (le_abs_self _).trans
      (abs_cellInner_le_l2Norm (fun p ↦ |φ k p - φ (k + 1) p|) (fun _ ↦ 1))
    have hl2_abs : l2Norm (fun p ↦ |φ k p - φ (k + 1) p|) = l2Norm (φ k - φ (k + 1)) := by
      have hsq : (l2Norm (fun p ↦ |φ k p - φ (k + 1) p|)) ^ 2 = (l2Norm (φ k - φ (k + 1))) ^ 2 := by
        rw [sq_l2Norm, sq_l2Norm, cellInner_def, cellInner_def]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change |φ k p - φ (k + 1) p| * |φ k p - φ (k + 1) p| =
          (φ k p - φ (k + 1) p) * (φ k p - φ (k + 1) p)
        rw [← sq, ← sq, sq_abs]
      rw [← Real.sqrt_sq (l2Norm_nonneg _), ← Real.sqrt_sq (l2Norm_nonneg (φ k - φ (k + 1))), hsq]
    rw [hci1]
    calc cellInner (fun p ↦ floryHugginsPotential (φ k p) -
            floryHugginsPotential (φ (k + 1) p)) (fun _ ↦ 1)
        ≤ Real.log (8 * ε₀⁻¹) * cellInner (fun p ↦ |φ k p - φ (k + 1) p|) (fun _ ↦ 1) :=
          hci2.trans_eq hci3
      _ ≤ Real.log (8 * ε₀⁻¹) * (l2Norm (fun p ↦ |φ k p - φ (k + 1) p|) * 1) :=
          mul_le_mul_of_nonneg_left
            (hcs.trans_eq (by rw [l2Norm_const_one (N := N)])) hlog8_nn
      _ = Real.log (8 * ε₀⁻¹) * l2Norm (φ (k + 1) - φ k) := by
          rw [mul_one, hl2_abs, hl2_neg]
  have hterm3 : -θ₀ * cellInner (φ k) (φ k - φ (k + 1)) ≤ θ₀ * l2Norm (φ (k + 1) - φ k) := by
    have hcs : -θ₀ * cellInner (φ k) (φ k - φ (k + 1)) ≤
        θ₀ * |cellInner (φ k) (φ k - φ (k + 1))| := by
      have h1 := le_abs_self (-θ₀ * cellInner (φ k) (φ k - φ (k + 1)))
      rw [abs_mul, abs_neg, abs_of_pos hθ₀] at h1
      exact h1
    have hl2_k : l2Norm (φ k) ≤ 1 := by
      have hlinf : linfNorm (φ k) ≤ 1 := (linfNorm_le_iff _).mpr fun p ↦ by
        rw [abs_le]
        exact ⟨by linarith [(hsep_k p).1], by linarith [(hsep_k p).2]⟩
      exact (l2Norm_le_linfNorm _).trans hlinf
    have hmul : l2Norm (φ k) * l2Norm (φ k - φ (k + 1)) ≤ l2Norm (φ (k + 1) - φ k) := by
      have h := mul_le_mul hl2_k hl2_neg.le (l2Norm_nonneg _) zero_le_one
      rwa [one_mul] at h
    exact hcs.trans (mul_le_mul_of_nonneg_left ((abs_cellInner_le_l2Norm _ _).trans hmul) hθ₀.le)
  have hdt_34_12 : dt ^ (3 / 4 : ℝ) ≤ dt ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hdt hdt1 (by norm_num)
  have hh_74_32 : h ^ (7 / 4 : ℝ) ≤ h ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hh_pos hh1 (by norm_num)
  have hl2_bd : l2Norm (φ (k + 1) - φ k) ≤ C_d2 * (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) :=
    hl2_diff.trans (mul_le_mul_of_nonneg_left (add_le_add hdt_34_12 hh_74_32) hC_d2)
  rw [rkQuantity_def]
  have hcomb : (ε ^ 2 / 2) * ((gradNorm (φ k)) ^ 2 - (gradNorm (φ (k + 1))) ^ 2) +
        cellInner (fun p ↦ floryHugginsPotential (φ k p)) (fun _ ↦ 1) -
        cellInner (fun p ↦ floryHugginsPotential (φ (k + 1) p)) (fun _ ↦ 1) -
        θ₀ * cellInner (φ k) (φ k - φ (k + 1)) ≤
      (ε ^ 2 * C₁ * C_d3 + (Real.log (8 * ε₀⁻¹) + θ₀) * C_d2) *
        (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ)) := by
    have hsum23 : (Real.log (8 * ε₀⁻¹) + θ₀) * l2Norm (φ (k + 1) - φ k) ≤
        (Real.log (8 * ε₀⁻¹) + θ₀) * (C_d2 * (dt ^ (1 / 2 : ℝ) + h ^ (3 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hl2_bd (by positivity)
    linarith
  exact hcomb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end Papers.arxiv_2401_16316
