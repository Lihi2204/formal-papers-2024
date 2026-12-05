module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emeric Bouin, Jérôme Coville, Xi Zhang,
"Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect", arXiv:2412.06505 (v1), https://arxiv.org/abs/2412.06505.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2412.06505/README.md.
-/

public import PaperLib.Analysis.PDE.NonlocalPropagation.Viscosity
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2412_06505.Preliminaries

import PaperLib.Analysis.PDE.NonlocalPropagation.CauchyExistence
import PaperLib.Analysis.PDE.NonlocalPropagation.Comparison
import PaperLib.Analysis.PDE.NonlocalPropagation.HairTrigger
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Papers.arxiv_2412_06505.ExpLowerDispersal
import Papers.arxiv_2412_06505.ExpLowerODE
import Papers.arxiv_2412_06505.ExpLowerSubsol
import Papers.arxiv_2412_06505.ExpUpperODE
import Papers.arxiv_2412_06505.ExpUpperProp
import Papers.arxiv_2412_06505.Flattening

/-!
# Exponential Propagation for Algebraic-Tail Kernels (`arXiv:2412.06505v1`)

This module establishes the sharp exponential propagation rate for algebraic-tail dispersal
kernels $Z(z) = z^{-(2s + 1)}$ ($s > 0$) with logarithmic Allee reactions (Theorem `\ref{al}`)
and the extended-real `liminf` form of the linear algebraic flattening estimate from Bouin,
Coville, and Zhang, *Acceleration or finite speed propagation in integro-differential equations
with logarithmic Allee effect* (`arXiv:2412.06505v1`).

All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `Papers.«arxiv-2412.06505»`:

- `alg_flattening_liminf_ereal`: extended-real `liminf` form of the linear algebraic flattening
  estimate, $\Gamma t \le \liminf_{x \to +\infty} x^{2s} \underline{u}(t, x)$ in `EReal`.
- `exponential_propagation_upper_position`: explicit upper position bound
  $X_\lambda(t) \le C t^{1 / s} \exp((1 / (2s)) (r (\alpha + 1) t)^{1 / (\alpha + 1)})$.
- `exponential_propagation_upper`: logarithmic asymptotic upper bound
  $\ln X_\lambda(t) / ((1 / (2s)) (r (\alpha + 1) t)^{1 / (\alpha + 1)}) \le 1 + \varepsilon$
  eventually as $t \to +\infty$.
- `exponential_propagation_lower`: explicit exponential lower bound
  $C \exp((1 / (2s)) (r (\alpha + 1) t)^{1 / (\alpha + 1)}) \le X_\lambda(t)$ for all
  sufficiently large $t$.
- `theorem_exponential_propagation`: Theorem `\ref{al}`, proving
  $\ln X_\lambda(t) / ((1 / (2s)) (r (\alpha + 1) t)^{1 / (\alpha + 1)}) \to 1$ as $t \to +\infty$.
- `exists_exponential_propagation_witness`: joint non-vacuity witness instantiating
  `canonicalLogAllee`, `canonicalAlgKernel`, and `canonicalFrontInitialData` with a global
  viscosity solution satisfying `theorem_exponential_propagation`.

## Source correspondence

- Section 1, Theorem `\ref{al}` (`main-arxiv.tex`, lines 386–396):
  `theorem_exponential_propagation`.
- Section 4.1.4, proof of the upper bound (`main-arxiv.tex`, lines 2176–2188):
  `exponential_propagation_upper_position`, `exponential_propagation_upper`.
- Section 4.2.4, algebraic flattening lemma (`main-arxiv.tex`, lines 2636–2642):
  `alg_flattening_liminf_ereal`.
- Section 4.2.4, proof of the lower bound (`main-arxiv.tex`, lines 2605–2657):
  `exponential_propagation_lower`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter NonlocalPropagation Set Topology
open scoped NNReal

namespace Papers.arxiv_2412_06505

/-! ### Private Helpers: Kernel Bridges, Subadditivity, and Rate Asymptotics -/

private lemma isSymmetricLevyKernel_of_decay {J Z : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) :
    IsSymmetricLevyKernel J :=
  isSymmetricLevyKernel_iff.mpr
    ⟨hK.measurable_J, hK.nonneg_J, hK.symm_J, hK.integrableOn_sq_Icc, hK.integrableOn_outer⟩

private lemma isNontrivialSymmetricLevyKernel_of_alg {J Z : ℝ → ℝ} {s J₀ J₁ R₀ : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hZ_ge : ∀ z, 1 ≤ z → z ^ (-(2 * s + 1)) ≤ Z z) :
    IsNontrivialSymmetricLevyKernel J :=
  isNontrivialSymmetricLevyKernel_iff.mpr
    ⟨isSymmetricLevyKernel_of_decay hK,
      hK.pos_integral_min_sq_one_of_pos_Z fun z hz ↦
        (Real.rpow_pos_of_pos (zero_lt_one.trans (hK.one_lt_R₀.trans_le hz)) _).trans_le
          (hZ_ge z (hK.one_lt_R₀.le.trans hz))⟩

private lemma lipschitzOnWith_zero :
    LipschitzOnWith (0 : ℝ≥0) (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 1) := by
  intro _ _ _ _
  simp

private lemma isFrontInitialData_scaled_canonical {M b : ℝ} (hM0 : 0 < M) (hM1 : M ≤ 1) :
    IsFrontInitialData (fun x ↦ M * canonicalFrontInitialData b x) b := by
  have hc := isFrontInitialData_canonicalFrontInitialData b
  refine ⟨contDiff_const.mul hc.contDiff, fun x ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · exact ⟨mul_nonneg hM0.le (hc.nonneg x),
      (mul_le_mul_of_nonneg_left (hc.le_one x) hM0.le).trans (by linarith)⟩
  · exact ⟨M, hM0, b - 1, fun x hx ↦ by
      dsimp only; rw [canonicalFrontInitialData_eq_one_of_le hx, mul_one]⟩
  · dsimp only; rw [canonicalFrontInitialData_of_le hx, mul_zero]

private lemma antitone_scaled_canonical {M b : ℝ} (hM0 : 0 ≤ M) :
    Antitone (fun x ↦ M * canonicalFrontInitialData b x) := fun x y hxy ↦ by
  simp only [canonicalFrontInitialData_apply]
  exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) hM0

private lemma tendsto_expRate_atTop {α r s : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun t : ℝ ↦ (1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) atTop atTop := by
  have h1 : Tendsto (fun t : ℝ ↦ r * (α + 1) * t) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_id
  have h2 : Tendsto (fun t : ℝ ↦ (r * (α + 1) * t) ^ (1 / (α + 1))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1 / (α + 1))).comp h1
  exact Tendsto.const_mul_atTop (by positivity) h2

private lemma tendsto_log_div_expRate {α r s : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) :
    Tendsto
      (fun t : ℝ ↦ Real.log t / ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))))
      atTop (𝓝 0) := by
  have hθ : 0 < 1 / (α + 1) := by positivity
  have hc_pos : 0 < (1 / (2 * s)) * (r * (α + 1)) ^ (1 / (α + 1)) := by positivity
  have hlog : Tendsto (fun t : ℝ ↦ Real.log t / t ^ (1 / (α + 1))) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hθ).tendsto_div_nhds_zero
  have hscaled : Tendsto
      (fun t : ℝ ↦ (((1 / (2 * s)) * (r * (α + 1)) ^ (1 / (α + 1)))⁻¹) *
        (Real.log t / t ^ (1 / (α + 1))))
      atTop (𝓝 0) := by
    simpa using hlog.const_mul (((1 / (2 * s)) * (r * (α + 1)) ^ (1 / (α + 1)))⁻¹)
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.mul_rpow (by positivity : 0 ≤ r * (α + 1)) ht.le]
  field_simp [hc_pos.ne', (Real.rpow_pos_of_pos ht _).ne']

/-! ### Extended-Real `liminf` Form of Linear Algebraic Flattening -/

/-- Extended-real `liminf` form of the linear algebraic flattening estimate: for $s > 0$, any
kernel $J$ satisfying `IsDecayKernelHyp J Z J₀ J₁ R₀` with lower tail bound
$z^{-(2 s + 1)} \le Z(z)$ for $z \ge 1$, any front-like initial datum $u_0$, and the linear
dispersal solution $\underline{u}$, there exists $\Gamma > 0$ such that
$\Gamma t \le \liminf_{x \to +\infty} x^{2 s} \underline{u}(t, x)$ in `EReal` for every $t > 0$. -/
theorem alg_flattening_liminf_ereal {J Z u₀ : ℝ → ℝ} {u_lin : ℝ → ℝ → ℝ}
    {s J₀ J₁ R₀ a : ℝ}
    (hs : 0 < s)
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (hZ_ge : ∀ z, 1 ≤ z → z ^ (-(2 * s + 1)) ≤ Z z)
    (hu₀ : IsFrontInitialData u₀ a)
    (hu : IsGlobalNonlocalViscositySol J (fun _ ↦ 0) u₀ u_lin) :
    ∃ Γ > 0, ∀ t > 0,
      ((Γ * t : ℝ) : EReal) ≤
        Filter.liminf (fun x : ℝ ↦ ((x ^ (2 * s) * u_lin t x : ℝ) : EReal)) Filter.atTop := by
  obtain ⟨Γ, hΓ, hflat⟩ := alg_flattening_eventually hs hK hZ_ge hu₀ hu
  refine ⟨Γ, hΓ, fun t ht ↦ ?_⟩
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hflat t ht] with x hx
  exact EReal.coe_le_coe_iff.mpr hx

/-! ### Upper Bound for Exponential Propagation -/

private lemma exists_upper_barrier_bound
    {f J u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {α r K ξ₀ s J₀ J₁ R₀ a lam : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (hs : 0 < s)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hu₀ : IsFrontInitialData u₀ a)
    (hu : IsGlobalNonlocalViscositySol J f u₀ u)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    let L : ℝ := max (Real.exp 2) (Real.exp (2 * (2 * α + 1) / s))
    let p : ℝ := 1 / (α + 1)
    let q : ℝ := 2 * α + 1
    let κ : ℝ := ExpUpper.kappaBar α r s L J₀
    let h₀ : ℝ := max 0 (a - L)
    ExpUpper.IsExpUpperAdmissible α r s p q κ L ∧
      ∃ tBar > ExpUpper.tStar α r,
        ∀ t > 0, u t (ExpUpper.xLevel α r s p q κ L lam (t + tBar) + h₀) ≤ lam := by
  have hα := hf.α_pos
  have hr := hf.r_pos
  have hJ := isSymmetricLevyKernel_of_decay hK
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOnWith
  let L : ℝ := max (Real.exp 2) (Real.exp (2 * (2 * α + 1) / s))
  have hL : Real.exp 2 ≤ L := le_max_left _ _
  have hqL : 2 * (2 * α + 1) ≤ s * Real.log L := by
    have hlog : 2 * (2 * α + 1) / s ≤ Real.log L := by
      rw [← Real.log_exp (2 * (2 * α + 1) / s)]
      exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    have hmul := (div_le_iff₀ hs).mp hlog
    linarith
  let p : ℝ := 1 / (α + 1)
  let q : ℝ := 2 * α + 1
  let κ : ℝ := ExpUpper.kappaBar α r s L J₀
  have hAdm : ExpUpper.IsExpUpperAdmissible α r s p q κ L :=
    ExpUpper.isExpUpperAdmissible_kappaBar (J₀ := J₀) hα hr hs hL hqL
  obtain ⟨tBar, htBar_gt, hpde⟩ :=
    ExpUpper.exists_tBar_psiTrunc_supersol_kappaBar hf hs hK hL hqL
  have htBar_ge : ExpUpper.tStar α r ≤ tBar := htBar_gt.le
  let h₀ : ℝ := max 0 (a - L)
  have hh₀_ge : a - L ≤ h₀ := le_max_right _ _
  have h1_Ioc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := ⟨zero_lt_one, by norm_num⟩
  have hlam_Ioc : lam ∈ Set.Ioc (0 : ℝ) 2 := ⟨hlam.1, hlam.2.le.trans one_le_two⟩
  have hu_mem := hu.mem_Icc_zero_one hJ hLf hf.map_zero hf.map_one
    (fun x ↦ ⟨hu₀.nonneg x, hu₀.le_one x⟩)
  have hinit : ∀ x, u₀ (x + h₀) ≤ ExpUpper.psiTrunc α r s p q κ L tBar x := fun x ↦ by
    simpa [add_sub_cancel_right] using
      ExpUpper.psiTrunc_shift_ge_initial hu₀ hAdm htBar_ge hh₀_ge (x + h₀)
  refine ⟨hAdm, tBar, htBar_gt, fun t ht ↦ ?_⟩
  let T_cmp : ℝ := t + 1
  have hT_cmp : 0 < T_cmp := by dsimp [T_cmp]; linarith
  let Ω : Set (ℝ × ℝ) :=
    {w : ℝ × ℝ | w.1 ∈ Set.Ioc 0 T_cmp ∧ ExpUpper.xLevel α r s p q κ L 1 (w.1 + tBar) < w.2}
  have hu_shift := hu.translate_space h₀
  have hcmp := hu_shift.le_of_supersol_on (Ω := Ω) hJ hLf hT_cmp (fun _ hw ↦ ⟨hw.1, trivial⟩)
    (ExpUpper.isClosed_sdiff_psiTrunc_domain hAdm htBar_ge hT_cmp)
    (ExpUpper.isNonlocalViscositySupersolOn_psiTrunc_shift hJ hAdm htBar_ge hpde)
    (fun x ↦ by simpa [zero_add] using hinit x)
    (fun s' hs' x hnot ↦ by
      have hx_le : x ≤ ExpUpper.xLevel α r s p q κ L 1 (s' + tBar) := by
        by_contra hx; exact hnot ⟨hs', not_le.mp hx⟩
      have hs'_star : ExpUpper.tStar α r ≤ s' + tBar := by linarith [hs'.1]
      have hpsi_eq : ExpUpper.psiTrunc α r s p q κ L (s' + tBar) x = 1 := by
        rcases lt_or_eq_of_le hx_le with hlt | heq
        · exact ExpUpper.psiTrunc_of_lt hlt
        · rw [heq, ExpUpper.psiTrunc_of_ge le_rfl, ExpUpper.psi_xLevel_eq hAdm h1_Ioc hs'_star]
      rw [hpsi_eq]
      exact (hu_mem s' hs'.1.le (x + h₀)).2)
  have ht_star : ExpUpper.tStar α r ≤ t + tBar := by linarith
  let x_lam : ℝ := ExpUpper.xLevel α r s p q κ L lam (t + tBar)
  have hx1_lt : ExpUpper.xLevel α r s p q κ L 1 (t + tBar) < x_lam :=
    ExpUpper.strictAntiOn_xLevel_level hAdm ht_star hlam_Ioc h1_Ioc hlam.2
  have hle := hcmp t ⟨ht.le, by dsimp [T_cmp]; linarith⟩ x_lam
  dsimp [x_lam] at hle ⊢
  rw [ExpUpper.psiTrunc_of_ge hx1_lt.le, ExpUpper.psi_xLevel_eq hAdm hlam_Ioc ht_star] at hle
  exact hle

/-- Explicit exponential upper position bound for algebraic-tail dispersal kernels: for every
level $\lambda \in (0, 1)$, there exist $C > 0$ and $T > 0$ such that
$X_\lambda(t) \le C t^{1 / s} \exp((1 / (2s)) (r (\alpha + 1) t)^{1 / (\alpha + 1)})$
for all $t \ge T$. -/
theorem exponential_propagation_upper_position
    {f J u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {α r K ξ₀ s J₀ J₁ R₀ a lam : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (hs : 0 < s)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hu₀ : IsFrontInitialData u₀ a)
    (hu : IsGlobalNonlocalViscositySol J f u₀ u)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∃ T > 0, ∀ t ≥ T,
      frontPosition u lam t ≤
        C * t ^ (1 / s) * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) := by
  have hα := hf.α_pos
  have hr := hf.r_pos
  have hJ_nt := isNontrivialSymmetricLevyKernel_of_alg hK (fun _ _ ↦ le_rfl)
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOnWith
  obtain ⟨hAdm, tBar, htBar_gt, h_ub⟩ := exists_upper_barrier_bound hf hs hK hu₀ hu hlam
  let L : ℝ := max (Real.exp 2) (Real.exp (2 * (2 * α + 1) / s))
  let p : ℝ := 1 / (α + 1)
  let q : ℝ := 2 * α + 1
  let κ : ℝ := ExpUpper.kappaBar α r s L J₀
  let h₀ : ℝ := max 0 (a - L)
  have hh₀_nn : 0 ≤ h₀ := le_max_left _ _
  have hlam_Ioc : lam ∈ Set.Ioc (0 : ℝ) 2 := ⟨hlam.1, hlam.2.le.trans one_le_two⟩
  obtain ⟨T_inv, _, hinv⟩ := halfline_invasion hJ_nt hLf hf.map_zero hf.map_one
    (fun _ hs' ↦ hf.pos_of_mem_Ioo hs') hu (fun x ↦ ⟨hu₀.nonneg x, hu₀.le_one x⟩)
    hu₀.exists_left_lower_bound hlam 0
  obtain ⟨C₀, hC₀, h_asymp⟩ := ExpUpper.xLevel_asymp hAdm hlam_Ioc
  have hexp_eq : (1 / (2 * s)) * (p + q / (α + 1)) = 1 / s := by
    have hα1 : α + 1 ≠ 0 := by linarith
    dsimp [p, q]
    field_simp [hs.ne', hα1]
    ring
  let E_bar : ℝ := Real.exp ((1 / (2 * s)) * (r * (α + 1) * tBar) ^ (1 / (α + 1)))
  let C : ℝ := C₀⁻¹ * (2 : ℝ) ^ (1 / s) * E_bar + h₀
  have hC_pos : 0 < C := by
    have h1 : 0 < C₀⁻¹ * (2 : ℝ) ^ (1 / s) * E_bar := by
      dsimp [E_bar]; positivity
    linarith
  let T : ℝ := max (max T_inv 1) tBar
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right T_inv 1).trans (le_max_left _ _))
  refine ⟨C, hC_pos, T, hT_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := hT_pos.trans_le ht
  have ht_one : 1 ≤ t := ((le_max_right T_inv 1).trans (le_max_left _ _)).trans ht
  have ht_inv : T_inv ≤ t := ((le_max_left T_inv 1).trans (le_max_left _ _)).trans ht
  have ht_bar : tBar ≤ t := (le_max_right _ _).trans ht
  have ht_star : ExpUpper.tStar α r ≤ t + tBar := by linarith [htBar_gt]
  have hbdd : BddBelow (lowerLevelSet u lam t) :=
    bddBelow_lowerLevelSet_of_gt (b := 0) fun x hx ↦ hinv t ht_inv x hx.le
  have hfp_le : frontPosition u lam t ≤
      ExpUpper.xLevel α r s p q κ L lam (t + tBar) + h₀ :=
    frontPosition_le_of_le hbdd (h_ub t ht_pos)
  have hx_ub : ExpUpper.xLevel α r s p q κ L lam (t + tBar) ≤
      C₀⁻¹ * ((t + tBar) ^ (1 / s) *
        Real.exp ((1 / (2 * s)) * (r * (α + 1) * (t + tBar)) ^ (1 / (α + 1)))) := by
    have h0 := (h_asymp (t + tBar) ht_star).2
    rwa [hexp_eq] at h0
  have hpow_le : (t + tBar) ^ (1 / s) ≤ (2 : ℝ) ^ (1 / s) * t ^ (1 / s) := by
    rw [← Real.mul_rpow zero_le_two ht_pos.le]
    exact Real.rpow_le_rpow (by linarith [ExpUpper.tStar_pos hα hr]) (by linarith) (by positivity)
  have htBar_pos : 0 < tBar := (ExpUpper.tStar_pos hα hr).trans htBar_gt
  have hθ₀ : 0 < 1 / (α + 1) := by positivity
  have hθ₁ : 1 / (α + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hsubadd : (r * (α + 1) * (t + tBar)) ^ (1 / (α + 1)) ≤
      (r * (α + 1) * t) ^ (1 / (α + 1)) + (r * (α + 1) * tBar) ^ (1 / (α + 1)) := by
    rw [mul_add]
    exact rpow_add_le_add_rpow (by positivity) (by positivity) hθ₀.le hθ₁
  have hexp_le : Real.exp ((1 / (2 * s)) * (r * (α + 1) * (t + tBar)) ^ (1 / (α + 1))) ≤
      E_bar * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) := by
    dsimp [E_bar]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hsubadd (by positivity : 0 ≤ 1 / (2 * s))
    linarith
  have hterm1 : ExpUpper.xLevel α r s p q κ L lam (t + tBar) ≤
      (C₀⁻¹ * (2 : ℝ) ^ (1 / s) * E_bar) * t ^ (1 / s) *
        Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) := by
    calc ExpUpper.xLevel α r s p q κ L lam (t + tBar)
        ≤ C₀⁻¹ * ((t + tBar) ^ (1 / s) *
            Real.exp ((1 / (2 * s)) * (r * (α + 1) * (t + tBar)) ^ (1 / (α + 1)))) := hx_ub
      _ ≤ C₀⁻¹ * (((2 : ℝ) ^ (1 / s) * t ^ (1 / s)) *
            (E_bar * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))))) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hC₀.le)
            exact mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = (C₀⁻¹ * (2 : ℝ) ^ (1 / s) * E_bar) * t ^ (1 / s) *
            Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) := by ring
  have h1_le_prod : (1 : ℝ) ≤
      t ^ (1 / s) * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) := by
    have h1 : (1 : ℝ) ≤ t ^ (1 / s) := Real.one_le_rpow ht_one (by positivity)
    have h2 : (1 : ℝ) ≤ Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) :=
      Real.one_le_exp (by positivity)
    nlinarith
  have hterm2 : h₀ ≤ h₀ * t ^ (1 / s) *
      Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) := by
    rw [mul_assoc]
    simpa using mul_le_mul_of_nonneg_left h1_le_prod hh₀_nn
  calc frontPosition u lam t
      ≤ ExpUpper.xLevel α r s p q κ L lam (t + tBar) + h₀ := hfp_le
    _ ≤ (C₀⁻¹ * (2 : ℝ) ^ (1 / s) * E_bar) * t ^ (1 / s) *
          Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) +
        h₀ * t ^ (1 / s) * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) :=
        add_le_add hterm1 hterm2
    _ = C * t ^ (1 / s) * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) := by
        dsimp [C]; ring

/-- Logarithmic asymptotic upper bound for exponential propagation: for every level
$\lambda \in (0, 1)$ and every $\varepsilon > 0$, eventually as $t \to +\infty$,
$\ln X_\lambda(t) / ((1 / (2s)) (r (\alpha + 1) t)^{1 / (\alpha + 1)}) \le 1 + \varepsilon$. -/
theorem exponential_propagation_upper
    {f J u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {α r K ξ₀ s J₀ J₁ R₀ a lam : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (hs : 0 < s)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hu₀ : IsFrontInitialData u₀ a)
    (hu : IsGlobalNonlocalViscositySol J f u₀ u)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ ε > 0, ∀ᶠ t in atTop,
      Real.log (frontPosition u lam t) /
          ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) ≤
        1 + ε := by
  have hα := hf.α_pos
  have hr := hf.r_pos
  have hJ_nt := isNontrivialSymmetricLevyKernel_of_alg hK (fun _ _ ↦ le_rfl)
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOnWith
  obtain ⟨C, hC, T_up, hT_up, hup⟩ :=
    exponential_propagation_upper_position hf hs hK hu₀ hu hlam
  obtain ⟨_, _, _, h_ub⟩ := exists_upper_barrier_bound hf hs hK hu₀ hu hlam
  obtain ⟨T_inv, _, hinv⟩ := halfline_invasion hJ_nt hLf hf.map_zero hf.map_one
    (fun _ hs' ↦ hf.pos_of_mem_Ioo hs') hu (fun x ↦ ⟨hu₀.nonneg x, hu₀.le_one x⟩)
    hu₀.exists_left_lower_bound hlam 1
  intro ε hε
  let φ : ℝ → ℝ := fun t ↦ (1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))
  have hφ_tend : Tendsto φ atTop atTop := tendsto_expRate_atTop hα hr hs
  have hrem_tend : Tendsto (fun t ↦ (Real.log C + (1 / s) * Real.log t) / φ t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ Real.log C / φ t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hφ_tend
    have h2 : Tendsto (fun t ↦ (1 / s) * (Real.log t / φ t)) atTop (𝓝 0) := by
      simpa [φ] using (tendsto_log_div_expRate hα hr hs).const_mul (1 / s)
    have hsum : Tendsto (fun t ↦ Real.log C / φ t + (1 / s) * (Real.log t / φ t)) atTop (𝓝 0) := by
      simpa using h1.add h2
    refine hsum.congr fun t ↦ ?_
    ring
  have hev_rem : ∀ᶠ t in atTop, (Real.log C + (1 / s) * Real.log t) / φ t < ε :=
    (tendsto_order.mp hrem_tend).2 ε hε
  filter_upwards [eventually_ge_atTop (max (max T_up T_inv) 1), hev_rem] with t ht hrem
  have ht_up : T_up ≤ t := ((le_max_left T_up T_inv).trans (le_max_left _ _)).trans ht
  have ht_inv : T_inv ≤ t := ((le_max_right T_up T_inv).trans (le_max_left _ _)).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht)
  have hφ_pos : 0 < φ t := by dsimp [φ]; positivity
  have hne : (lowerLevelSet u lam t).Nonempty := ⟨_, h_ub t ht_pos⟩
  have hfp_pos : 0 < frontPosition u lam t :=
    lt_of_lt_of_le zero_lt_one (le_frontPosition_of_gt hne fun x hx ↦ hinv t ht_inv x hx.le)
  have hlog_le : Real.log (frontPosition u lam t) ≤ Real.log C + (1 / s) * Real.log t + φ t := by
    have h1 := Real.log_le_log hfp_pos (hup t ht_up)
    have h2 : Real.log (C * t ^ (1 / s) * Real.exp (φ t)) =
        Real.log C + (1 / s) * Real.log t + φ t := by
      rw [Real.log_mul (mul_pos hC (Real.rpow_pos_of_pos ht_pos _)).ne' (Real.exp_pos _).ne',
        Real.log_mul hC.ne' (Real.rpow_pos_of_pos ht_pos _).ne',
        Real.log_rpow ht_pos, Real.log_exp]
    rwa [h2] at h1
  calc Real.log (frontPosition u lam t) / φ t
      ≤ (Real.log C + (1 / s) * Real.log t + φ t) / φ t :=
        div_le_div_of_nonneg_right hlog_le hφ_pos.le
    _ = 1 + (Real.log C + (1 / s) * Real.log t) / φ t := by
        rw [add_div, div_self hφ_pos.ne', add_comm]
    _ ≤ 1 + ε := by linarith

/-! ### Lower Bound for Exponential Propagation -/

/-- Explicit exponential lower bound for algebraic-tail dispersal kernels: for every level
$\lambda \in (0, 1)$, there exist $C > 0$ and $T > 0$ such that
$C \exp((1 / (2s)) (r (\alpha + 1) t)^{1 / (\alpha + 1)}) \le X_\lambda(t)$ for all $t \ge T$. -/
theorem exponential_propagation_lower
    {f J u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {α r K ξ₀ s J₀ J₁ R₀ a lam : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (hs : 0 < s)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hu₀ : IsFrontInitialData u₀ a)
    (hu : IsGlobalNonlocalViscositySol J f u₀ u)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C > 0, ∃ T > 0, ∀ t ≥ T,
      C * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) ≤
        frontPosition u lam t := by
  have hα := hf.α_pos
  have hr := hf.r_pos
  have hJ := isSymmetricLevyKernel_of_decay hK
  have hJ_nt := isNontrivialSymmetricLevyKernel_of_alg hK (fun _ _ ↦ le_rfl)
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOnWith
  -- 1. Antitone front datum below `u₀` and corresponding solutions `u_m` and `u_lin`
  obtain ⟨M, hM, b, hb⟩ := hu₀.exists_left_lower_bound
  let M' : ℝ := min M 1
  have hM'_pos : 0 < M' := lt_min hM zero_lt_one
  have hM'_le_one : M' ≤ 1 := min_le_right M 1
  let u₀_m : ℝ → ℝ := fun x ↦ M' * canonicalFrontInitialData b x
  have hu₀_m : IsFrontInitialData u₀_m b := isFrontInitialData_scaled_canonical hM'_pos hM'_le_one
  have hu₀_m_anti : Antitone u₀_m := antitone_scaled_canonical hM'_pos.le
  have hu₀_m_le : ∀ x, u₀_m x ≤ u₀ x := fun x ↦ by
    rcases le_or_gt x b with hxb | hbx
    · calc u₀_m x ≤ M' * 1 :=
            mul_le_mul_of_nonneg_left ((isFrontInitialData_canonicalFrontInitialData b).le_one x)
              hM'_pos.le
        _ = M' := mul_one M'
        _ ≤ M := min_le_left M 1
        _ ≤ u₀ x := hb x hxb
    · rw [hu₀_m.eq_zero_of_le hbx.le]; exact hu₀.nonneg x
  obtain ⟨u_m, hu_m, _⟩ := existsUnique_isGlobalNonlocalViscositySol hJ hLf hf.map_zero hf.map_one
    hu₀_m.continuous (fun x ↦ ⟨hu₀_m.nonneg x, hu₀_m.le_one x⟩)
  obtain ⟨u_lin, hu_lin, _⟩ := existsUnique_isGlobalNonlocalViscositySol hJ lipschitzOnWith_zero
    rfl rfl hu₀_m.continuous (fun x ↦ ⟨hu₀_m.nonneg x, hu₀_m.le_one x⟩)
  have hlin_le_m : ∀ t ≥ 0, ∀ x, u_lin t x ≤ u_m t x :=
    hu_lin.le_of_init_le hJ hLf (fun _ hs' ↦ hf.nonneg hs') hu_m (fun _ ↦ le_rfl)
  have hm_le_u : ∀ t ≥ 0, ∀ x, u_m t x ≤ u t x :=
    hu_m.le_of_init_le hJ hLf (fun _ _ ↦ le_rfl) hu hu₀_m_le
  have hm_anti : ∀ t ≥ 0, Antitone (u_m t) := hu_m.antitone_x hJ hLf hu₀_m_anti
  have hu_mem := hu.mem_Icc_zero_one hJ hLf hf.map_zero hf.map_one
    (fun x ↦ ⟨hu₀.nonneg x, hu₀.le_one x⟩)
  -- 2. Choose subsolution parameters and obtain `ExpLower.subsolPhi` PDE inequality
  let p : ℝ := ExpLower.pExpLower s
  have hp : 0 < p := ExpLower.pExpLower_pos hs
  let κ : ℝ := ExpLower.kappa0 α r s p
  have hκ0 : 0 < κ := ExpLower.kappa0_pos hα hr hs hp
  obtain ⟨εBar, hεBar_pos, hεBar_le, hsub_all⟩ :=
    ExpLower.exists_epsLower_subsolPhi_pde_le hf hs hK
  let ε : ℝ := εBar / 2
  have hε_pos : 0 < ε := half_pos hεBar_pos
  have hε_lt_bar : ε < εBar := half_lt_self hεBar_pos
  have hε_lt_quarter : ε < 1 / 4 := hε_lt_bar.trans_le (hεBar_le.trans (min_le_left _ _))
  have hε_ioo_23 : ε ∈ Set.Ioo (0 : ℝ) (2 / 3) := ⟨hε_pos, by linarith⟩
  have hε_ioo_1 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, by linarith⟩
  have h32ε_ioo_1 : 3 / 2 * ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h32ε_ioc_e : 3 / 2 * ε ∈ Set.Ioc (0 : ℝ) (Real.exp 1) :=
    ⟨h32ε_ioo_1.1, h32ε_ioo_1.2.le.trans (Real.one_lt_exp_iff.mpr zero_lt_one).le⟩
  obtain ⟨T₂, hT₂_ge, hpde⟩ := hsub_all ε ⟨hε_pos, hε_lt_bar⟩
  have hT₂_t0 : ExpLower.t0 α r ≤ T₂ := (ExpLower.t0_le_tTilde s p hα hr).trans hT₂_ge
  -- 3. Combine algebraic flattening of `u_lin` and hair-trigger invasion of `u_m` at time `T₁`
  obtain ⟨Γ, hΓ_pos, hflat_all⟩ :=
    alg_flattening_eventually hs hK (fun _ _ ↦ le_rfl) hu₀_m hu_lin
  obtain ⟨c_h, hc_h_pos, T_inv, _, ξ₂, hinv_m⟩ :=
    exists_pos_speed_halfline_invasion hJ_nt hLf hf.map_zero hf.map_one
      (fun _ hs' ↦ hf.pos_of_mem_Ioo hs') hu_m (fun x ↦ ⟨hu₀_m.nonneg x, hu₀_m.le_one x⟩)
      hu₀_m.exists_left_lower_bound hε_ioo_1
  let E₂ : ℝ := Real.exp ((r * (α + 1) * T₂) ^ (1 / (α + 1)))
  let T₁ : ℝ := max (max 1 T_inv) ((E₂ + 1) / Γ)
  have hT₁_pos : 0 < T₁ :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 T_inv).trans (le_max_left _ _))
  have hT₁_ge_inv : T_inv ≤ T₁ := (le_max_right 1 T_inv).trans (le_max_left _ _)
  have hE₂_le_ΓT₁ : E₂ ≤ Γ * T₁ := by
    have h1 : (E₂ + 1) / Γ ≤ T₁ := le_max_right _ _
    have h2 : E₂ + 1 ≤ Γ * T₁ := by
      have := (div_le_iff₀ hΓ_pos).mp h1
      linarith
    linarith
  obtain ⟨X_flat, hX_flat⟩ := Filter.eventually_atTop.mp (hflat_all T₁ hT₁_pos)
  let ξ₁ : ℝ := max (max 1 X_flat)
    (max (ExpLower.xLevel α r s p κ (3 / 2 * ε) T₂)
      (ExpLower.xLevel α r s p κ (Real.exp 1) T₂))
  have htail_dom : ∀ x ≥ ξ₁, ExpLower.subsolPhi α r s p κ ε T₂ x ≤ u_m T₁ x := fun x hx ↦ by
    have hx_pos : 0 < x :=
      lt_of_lt_of_le zero_lt_one (((le_max_left 1 X_flat).trans (le_max_left _ _)).trans hx)
    have hx_flat : X_flat ≤ x := ((le_max_right 1 X_flat).trans (le_max_left _ _)).trans hx
    have hx_32 : ExpLower.xLevel α r s p κ (3 / 2 * ε) T₂ ≤ x :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hx_e : ExpLower.xLevel α r s p κ (Real.exp 1) T₂ ≤ x :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    have hxs_pos : 0 < x ^ (2 * s) := Real.rpow_pos_of_pos hx_pos (2 * s)
    have h1 : ExpLower.subsolPhi α r s p κ ε T₂ x ≤ ExpLower.phi α r s p κ T₂ x :=
      ExpLower.subsolPhi_le_phi hα hε_ioo_23 hx_32
    have h2 : ExpLower.phi α r s p κ T₂ x ≤ E₂ / x ^ (2 * s) :=
      (ExpLower.phi_bounds hα hr hs hp hκ0 le_rfl hT₂_t0 hx_e).2
    have h3 : E₂ / x ^ (2 * s) ≤ (Γ * T₁) / x ^ (2 * s) :=
      div_le_div_of_nonneg_right hE₂_le_ΓT₁ hxs_pos.le
    have h4 : (Γ * T₁) / x ^ (2 * s) ≤ u_lin T₁ x :=
      (div_le_iff₀' hxs_pos).mpr (hX_flat x hx_flat)
    exact (((h1.trans h2).trans h3).trans h4).trans (hlin_le_m T₁ hT₁_pos.le x)
  -- 4. Shift spatially by `R_star` to dominate `subsolPhi` globally at `T₁` and propagate
  let R_star : ℝ := max 0 (ξ₁ - ξ₂)
  have hR_star_nn : 0 ≤ R_star := le_max_left _ _
  have hinit_sub : ∀ x, ExpLower.subsolPhi α r s p κ ε T₂ x ≤ u_m T₁ (x - R_star) := fun x ↦ by
    rcases le_or_gt x ξ₁ with hx | hx
    · have hx_le_ξ₂ : x - R_star ≤ ξ₂ := by linarith [le_max_right 0 (ξ₁ - ξ₂)]
      have hgt := hinv_m T₁ hT₁_ge_inv (x - R_star)
        (hx_le_ξ₂.trans (by linarith [mul_nonneg hc_h_pos.le (sub_nonneg.mpr hT₁_ge_inv)]))
      exact (ExpLower.subsolPhi_le_eps hα hε_ioo_23).trans hgt.le
    · exact (htail_dom x hx.le).trans (hm_anti T₁ hT₁_pos.le (by linarith))
  have hsub_le_u : ∀ τ ≥ 0, ∀ x,
      ExpLower.subsolPhi α r s p κ ε (τ + T₂) x ≤ u (τ + T₁) (x - R_star) := by
    intro τ hτ x
    let T_cmp : ℝ := τ + 1
    have hT_cmp : 0 < T_cmp := by dsimp [T_cmp]; linarith
    have hu_shift := (hu_m.shift_time hT₁_pos.le).translate_space (-R_star)
    obtain ⟨_, _, hu_shift0, hvisc_shift⟩ := isGlobalNonlocalViscositySol_iff.mp hu_shift
    have hcmp := nonlocal_viscosity_comparison hJ hLf hT_cmp
      (isNonlocalViscositySubsol_subsolPhi_shift hJ hα hr hs hp hκ0 le_rfl hε_ioo_23 hT₂_ge hpde)
      (hvisc_shift T_cmp hT_cmp).2
      (fun z ↦ by
        rw [zero_add, hu_shift0 z]
        simpa [sub_eq_add_neg] using hinit_sub z)
    have h1 := hcmp τ ⟨hτ, by dsimp [T_cmp]; linarith⟩ x
    have h1' : ExpLower.subsolPhi α r s p κ ε (τ + T₂) x ≤ u_m (τ + T₁) (x - R_star) := by
      simpa [sub_eq_add_neg] using h1
    exact h1'.trans (hm_le_u (τ + T₁) (by linarith) (x - R_star))
  have hε_le_u : ∀ t ≥ T₁,
      ∀ y ≤ ExpLower.xLevel α r s p κ (3 / 2 * ε) (t - T₁ + T₂) - R_star,
        ε ≤ u t y := fun t ht y hy ↦ by
    have hst : 0 ≤ t - T₁ := sub_nonneg.mpr ht
    have hsub := hsub_le_u (t - T₁) hst (y + R_star)
    rw [sub_add_cancel, add_sub_cancel_right] at hsub
    have hval : ExpLower.subsolPhi α r s p κ ε (t - T₁ + T₂) (y + R_star) = ε := by
      rcases lt_or_eq_of_le (show y + R_star ≤
          ExpLower.xLevel α r s p κ (3 / 2 * ε) (t - T₁ + T₂) by linarith) with hlt | heq
      · exact ExpLower.subsolPhi_of_lt hlt
      · rw [heq, ExpLower.subsolPhi_of_ge le_rfl,
          ExpLower.phi_xLevel hα hr hs hp hκ0 le_rfl h32ε_ioc_e (by linarith),
          ExpLower.gEps_of_ge hε_pos le_rfl]
    linarith
  -- 5. Upgrade invasion level from `ε` to arbitrary `lam ∈ (0, 1)` via `halfline_invasion`
  let w₀ : ℝ → ℝ := fun x ↦ ε * canonicalFrontInitialData 0 x
  have hw₀ : IsFrontInitialData w₀ 0 := isFrontInitialData_scaled_canonical hε_pos hε_ioo_1.2.le
  obtain ⟨w, hw, _⟩ := existsUnique_isGlobalNonlocalViscositySol hJ hLf hf.map_zero hf.map_one
    hw₀.continuous (fun x ↦ ⟨hw₀.nonneg x, hw₀.le_one x⟩)
  obtain ⟨t_lam, ht_lam_nn, hinv_w⟩ := halfline_invasion hJ_nt hLf hf.map_zero hf.map_one
    (fun _ hs' ↦ hf.pos_of_mem_Ioo hs') hw (fun x ↦ ⟨hw₀.nonneg x, hw₀.le_one x⟩)
    hw₀.exists_left_lower_bound hlam 0
  have hlam_lt_u : ∀ t ≥ T₁ + t_lam,
      ∀ y ≤ ExpLower.xLevel α r s p κ (3 / 2 * ε) (t - t_lam - T₁ + T₂) - R_star,
        lam < u t y := by
    intro t ht y hy
    let t' : ℝ := t - t_lam
    have ht'_ge : T₁ ≤ t' := by dsimp [t']; linarith
    have ht'_nn : 0 ≤ t' := hT₁_pos.le.trans ht'_ge
    let X_t : ℝ := ExpLower.xLevel α r s p κ (3 / 2 * ε) (t' - T₁ + T₂) - R_star
    have hw₀_le : ∀ z, w₀ (z + (-X_t)) ≤ u t' z := fun z ↦ by
      rcases le_or_gt z X_t with hz | hz
      · have h1 : w₀ (z + (-X_t)) ≤ ε := by
          dsimp [w₀]
          simpa using mul_le_mul_of_nonneg_left
            ((isFrontInitialData_canonicalFrontInitialData 0).le_one (z + (-X_t))) hε_pos.le
        exact h1.trans (hε_le_u t' ht'_ge z hz)
      · rw [hw₀.eq_zero_of_le (by linarith)]; exact (hu_mem t' ht'_nn z).1
    have hcmp := (hw.translate_space (-X_t)).le_of_init_le hJ hLf (fun _ _ ↦ le_rfl)
      (hu.shift_time ht'_nn) hw₀_le t_lam ht_lam_nn y
    have hgt := hinv_w t_lam le_rfl (y + (-X_t)) (by dsimp [X_t, t']; linarith)
    have ht_add : t_lam + t' = t := by dsimp [t']; ring
    rw [ht_add] at hcmp
    exact hgt.trans_le hcmp
  -- 6. Convert level invasion to `frontPosition` lower bound and extract exponential rate
  obtain ⟨_, _, _, h_ub⟩ := exists_upper_barrier_bound hf hs hK hu₀ hu hlam
  obtain ⟨c₁, hc₁_pos, _, _, h_xLevel_exp⟩ :=
    ExpLower.xLevel_bounds_exp hα hr hs hp hκ0 le_rfl h32ε_ioo_1
  let δ : ℝ := max 0 (t_lam + T₁ - T₂)
  have hδ_nn : 0 ≤ δ := le_max_left _ _
  have hδ_ge : t_lam + T₁ - T₂ ≤ δ := le_max_right _ _
  have hθ₀ : 0 < 1 / (α + 1) := by positivity
  have hθ₁ : 1 / (α + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let c_shift : ℝ := Real.exp (-((1 / (2 * s)) * (r * (α + 1) * δ) ^ (1 / (α + 1))))
  have hc_shift_pos : 0 < c_shift := Real.exp_pos _
  let C : ℝ := c₁ * c_shift / 2
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hrate_tend : Tendsto
      (fun t : ℝ ↦ C * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))))
      atTop atTop :=
    Tendsto.const_mul_atTop hC_pos
      (Real.tendsto_exp_atTop.comp (tendsto_expRate_atTop hα hr hs))
  obtain ⟨T_R, hT_R⟩ := Filter.eventually_atTop.mp (hrate_tend.eventually_ge_atTop R_star)
  let T : ℝ := max (max (T₁ + t_lam) (δ + 1)) T_R
  have hT_pos : 0 < T :=
    lt_of_lt_of_le (by linarith : 0 < δ + 1) ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨C, hC_pos, T, hT_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := hT_pos.trans_le ht
  have ht_shift : T₁ + t_lam ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have ht_δ : δ + 1 ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have ht_TR : T_R ≤ t := (le_max_right _ _).trans ht
  have hτ_ge_tTilde : ExpLower.tTilde α r s p ≤ t - t_lam - T₁ + T₂ := by linarith
  have hne : (lowerLevelSet u lam t).Nonempty := ⟨_, h_ub t ht_pos⟩
  have hfp_ge : ExpLower.xLevel α r s p κ (3 / 2 * ε) (t - t_lam - T₁ + T₂) - R_star ≤
      frontPosition u lam t :=
    le_frontPosition_of_gt hne fun y hy ↦ hlam_lt_u t ht_shift y hy.le
  have htd_nn : 0 ≤ t - δ := by linarith
  have hsub_t : (r * (α + 1) * t) ^ (1 / (α + 1)) ≤
      (r * (α + 1) * (t - δ)) ^ (1 / (α + 1)) + (r * (α + 1) * δ) ^ (1 / (α + 1)) := by
    have hsplit : r * (α + 1) * t = r * (α + 1) * (t - δ) + r * (α + 1) * δ := by ring
    rw [hsplit]
    exact rpow_add_le_add_rpow (by positivity) (by positivity) hθ₀.le hθ₁
  have hmono_τ : (r * (α + 1) * (t - δ)) ^ (1 / (α + 1)) ≤
      (r * (α + 1) * (t - t_lam - T₁ + T₂)) ^ (1 / (α + 1)) :=
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hθ₀.le
  have hexp_ge : c_shift * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) ≤
      Real.exp ((1 / (2 * s)) * (r * (α + 1) * (t - t_lam - T₁ + T₂)) ^ (1 / (α + 1))) := by
    dsimp [c_shift]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsub_τ : (r * (α + 1) * t) ^ (1 / (α + 1)) ≤
        (r * (α + 1) * (t - t_lam - T₁ + T₂)) ^ (1 / (α + 1)) +
          (r * (α + 1) * δ) ^ (1 / (α + 1)) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hsub_τ (by positivity : 0 ≤ 1 / (2 * s))
    linarith
  have hx_ge : (2 * C) * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) ≤
      ExpLower.xLevel α r s p κ (3 / 2 * ε) (t - t_lam - T₁ + T₂) := by
    calc (2 * C) * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))
        = c₁ * (c_shift * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))) := by
            dsimp [C]; ring
      _ ≤ c₁ * Real.exp
            ((1 / (2 * s)) * (r * (α + 1) * (t - t_lam - T₁ + T₂)) ^ (1 / (α + 1))) :=
            mul_le_mul_of_nonneg_left hexp_ge hc₁_pos.le
      _ ≤ ExpLower.xLevel α r s p κ (3 / 2 * ε) (t - t_lam - T₁ + T₂) :=
            (h_xLevel_exp (t - t_lam - T₁ + T₂) hτ_ge_tTilde).1
  have hR_le : R_star ≤ C * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) :=
    hT_R t ht_TR
  linarith

/-! ### Sharp Exponential Propagation Theorem -/

/-- Sharp exponential propagation for algebraic-tail dispersal kernels: for $s > 0$, a logarithmic
Allee reaction $f$, a symmetric dispersal kernel $J$ with algebraic tail
$Z(z) = z^{-(2 s + 1)}$, and front-like initial data $u_0$, every level-set front position
satisfies $\ln X_\lambda(t) / ((1 / (2s)) (r (\alpha + 1) t)^{1 / (\alpha + 1)}) \to 1$ as
$t \to +\infty$. -/
theorem theorem_exponential_propagation
    {f J u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {α r K ξ₀ s J₀ J₁ R₀ a lam : ℝ}
    (hf : IsLogAlleeReaction f α r K ξ₀)
    (hs : 0 < s)
    (hK : IsDecayKernelHyp J (fun z ↦ z ^ (-(2 * s + 1))) J₀ J₁ R₀)
    (hu₀ : IsFrontInitialData u₀ a)
    (hu : IsGlobalNonlocalViscositySol J f u₀ u)
    (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun t : ℝ ↦
        Real.log (frontPosition u lam t) /
          ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))))
      atTop (𝓝 1) := by
  have hα := hf.α_pos
  have hr := hf.r_pos
  let φ : ℝ → ℝ := fun t ↦ (1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))
  have hφ_tend : Tendsto φ atTop atTop := tendsto_expRate_atTop hα hr hs
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨C, hC, T_lo, hT_lo, hlo⟩ := exponential_propagation_lower hf hs hK hu₀ hu hlam
    have hlow_tend : Tendsto (fun t ↦ 1 + Real.log C / φ t) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hφ_tend)
    filter_upwards [eventually_ge_atTop T_lo, (tendsto_order.mp hlow_tend).1 b hb] with t ht hlt
    have ht_pos : 0 < t := hT_lo.trans_le ht
    have hφ_pos : 0 < φ t := by dsimp [φ]; positivity
    have hCexp_pos : 0 < C * Real.exp (φ t) := mul_pos hC (Real.exp_pos _)
    have hlog_ge : Real.log C + φ t ≤ Real.log (frontPosition u lam t) := by
      have h1 := Real.log_le_log hCexp_pos (hlo t ht)
      rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      exact h1
    have hdiv_ge : 1 + Real.log C / φ t ≤ Real.log (frontPosition u lam t) / φ t := by
      calc 1 + Real.log C / φ t
          = (Real.log C + φ t) / φ t := by rw [add_div, div_self hφ_pos.ne', add_comm]
        _ ≤ Real.log (frontPosition u lam t) / φ t :=
            div_le_div_of_nonneg_right hlog_ge hφ_pos.le
    exact hlt.trans_le hdiv_ge
  · have hε : 0 < (b - 1) / 2 := half_pos (sub_pos.mpr hb)
    filter_upwards [exponential_propagation_upper hf hs hK hu₀ hu hlam ((b - 1) / 2) hε] with t ht
    linarith

/-! ### Non-Vacuity Witness -/

/-- Joint non-vacuity witness for exponential propagation: for any $\alpha > 0$, $r > 0$, $s > 0$,
and $a \in \mathbb{R}$, the canonical logarithmic Allee reaction, canonical algebraic-tail kernel,
and canonical front initial datum jointly satisfy all hypotheses of
`theorem_exponential_propagation` and admit a global viscosity solution with sharp exponential
propagation rate. -/
theorem exists_exponential_propagation_witness {α r s : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (a : ℝ) :
    ∃ u : ℝ → ℝ → ℝ,
      IsLogAlleeReaction (canonicalLogAllee α r) α r 1 (1 / 2) ∧
      IsDecayKernelHyp (canonicalAlgKernel s) (fun z ↦ z ^ (-(2 * s + 1))) 1 1 2 ∧
      IsFrontInitialData (canonicalFrontInitialData a) a ∧
      IsGlobalNonlocalViscositySol (canonicalAlgKernel s) (canonicalLogAllee α r)
        (canonicalFrontInitialData a) u ∧
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto
          (fun t : ℝ ↦
            Real.log (frontPosition u lam t) /
              ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))))
          atTop (𝓝 1) := by
  have hf := isLogAlleeReaction_canonicalLogAllee hα hr
  have hK : IsDecayKernelHyp (canonicalAlgKernel s) (fun z ↦ z ^ (-(2 * s + 1))) 1 1 2 := by
    simpa [add_comm] using isDecayKernelHyp_canonicalAlgKernel hs
  have hu₀ := isFrontInitialData_canonicalFrontInitialData a
  have hJ := isSymmetricLevyKernel_of_decay hK
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOnWith
  obtain ⟨u, hu, _⟩ := existsUnique_isGlobalNonlocalViscositySol hJ hLf hf.map_zero hf.map_one
    hu₀.continuous (fun x ↦ ⟨hu₀.nonneg x, hu₀.le_one x⟩)
  exact ⟨u, hf, hK, hu₀, hu, fun lam hlam ↦
    theorem_exponential_propagation hf hs hK hu₀ hu hlam⟩

end Papers.arxiv_2412_06505

end
