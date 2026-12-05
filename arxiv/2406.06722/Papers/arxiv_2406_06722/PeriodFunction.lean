module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.OrbitQuadrature
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Period Function, Complete Elliptic Integrals, and Lemma 4

Formalizes the smooth and singular period functions (`period-function`, `period-function-sing`),
their complete elliptic integral representations (Section 2, eqs. 3.141 of Gradshteyn–Ryzhik), and
Lemma 4 (`lemma-4`, `tech-eq`, `period-decreasing`, `period-increasing`, `period-speed`) of
Spencer Locke and Dmitry E. Pelinovsky, *On smooth and peaked traveling waves in a local model for
shallow water waves* (`arXiv:2406.06722`).

## Main declarations
- `Papers.arxiv_2406_06722.periodFunction`, `Papers.arxiv_2406_06722.periodFunction_def`,
  `Papers.arxiv_2406_06722.periodFunction_eq_smooth`,
  `Papers.arxiv_2406_06722.periodFunction_eq_sing`: period function $T(\mathcal{E}, c)$.
- `Papers.arxiv_2406_06722.completeEllipticK`, `Papers.arxiv_2406_06722.completeEllipticE`,
  `Papers.arxiv_2406_06722.periodFunction_eq_elliptic_smooth`,
  `Papers.arxiv_2406_06722.periodFunction_eq_elliptic_sing`: complete elliptic integral formulas.
- `Papers.arxiv_2406_06722.periodFunction_eq_trig_smooth`,
  `Papers.arxiv_2406_06722.periodFunction_eq_reg_sing`: desingularized quadrature formulas.
- `Papers.arxiv_2406_06722.lemma_4_period_properties`: monotonicity in $\mathcal{E}$ and $c$ and
  asymptotic limits ($\mathcal{E} \to 0^+$, $\mathcal{E} \to \mathcal{E}_c$,
  $\mathcal{E} \to +\infty$).

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  `period-function` (line 494), `period-function-sing` (line 499), `lemma-4` (line 505),
  `period-decreasing` (line 509), `period-increasing` (line 515), `period-speed` (line 527),
  `tech-eq` (line 540), complete elliptic integral representations (lines 610–617).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-! ### Period function and complete elliptic integral representations -/

/-- Period function $T(\mathcal{E}, c) = 2 \int_{-\sqrt{2\mathcal{E}}}^{\min(\sqrt{2\mathcal{E}},
c^2/2)} \frac{\sqrt{c^2 - 2\eta}}{\sqrt{2\mathcal{E} - \eta^2}}\,d\eta$ for $\mathcal{E} > 0$,
continuously extended at $\mathcal{E} = 0$ by $T(0, c) = 2\pi c$ (`period-function`,
`period-function-sing`). -/ @[expose] noncomputable def periodFunction (ℰ c : ℝ) : ℝ :=
  if ℰ = 0 then 2 * Real.pi * c else 2 * halfPeriodIntegral ℰ c
/-- Definitional unfolding of `periodFunction`. -/
theorem periodFunction_def (ℰ c : ℝ) :
    periodFunction ℰ c = if ℰ = 0 then 2 * Real.pi * c else 2 * halfPeriodIntegral ℰ c := rfl

/-- Complete elliptic integral of the first kind
$K(k) = \int_0^{\pi/2} \frac{d\theta}{\sqrt{1 - k^2 \sin^2\theta}}$. -/
@[expose] noncomputable def completeEllipticK (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)

/-- Definitional unfolding of `completeEllipticK`. -/
theorem completeEllipticK_def (k : ℝ) : completeEllipticK k =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := rfl

/-- Complete elliptic integral of the second kind
$E(k) = \int_0^{\pi/2} \sqrt{1 - k^2 \sin^2\theta}\,d\theta$. -/
@[expose] noncomputable def completeEllipticE (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)

/-- Definitional unfolding of `completeEllipticE`. -/
theorem completeEllipticE_def (k : ℝ) : completeEllipticE k =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) := rfl

private lemma integral_eq_sub_of_hasDerivAt_Icc {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) : ∫ x in a..b, f' x = f b - f a :=
  integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv hint
    ((hcont a ⟨le_rfl, hab.le⟩).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hab)))
    ((hcont b ⟨hab.le, le_rfl⟩).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hab)))

private lemma sin_pos_of_mem_Ioo_pi2 {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])

private lemma cos_pos_of_mem_Ioo_pi2 {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩

private lemma sin_sq_le_one (θ : ℝ) : Real.sin θ ^ 2 ≤ 1 := by
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]

private lemma sin_sq_lt_one_of_cos_pos {θ : ℝ} (hc : 0 < Real.cos θ) : Real.sin θ ^ 2 < 1 := by
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hc]

private lemma mem_Ioo_pi2_of_Ioo_zero {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩

/-- Smooth-wave formula (`period-function`) for $T(\mathcal{E}, c)$ when $\mathcal{E} \in
(0, \mathcal{E}_c)$. -/
lemma periodFunction_eq_smooth {c ℰ : ℝ} (hc : 0 < c) (hℰ0 : 0 < ℰ) (hℰ : ℰ < energyCrit c) :
    periodFunction ℰ c =
      2 * ∫ s in (-Real.sqrt (2 * ℰ))..(Real.sqrt (2 * ℰ)), halfPeriodIntegrand ℰ c s := by
  rw [periodFunction_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hℰ0.ne'), halfPeriodIntegral_def,
    min_eq_left (sqrt_two_mul_lt_half_sq hc hℰ).le]

/-- Singular-wave formula (`period-function-sing`) for $T(\mathcal{E}, c)$ when
$\mathcal{E} \ge \mathcal{E}_c$. -/
lemma periodFunction_eq_sing {c ℰ : ℝ} (hc : 0 < c) (hℰ : energyCrit c ≤ ℰ) : periodFunction ℰ c =
      2 * ∫ s in (-Real.sqrt (2 * ℰ))..(c ^ 2 / 2), halfPeriodIntegrand ℰ c s := by
  have hℰ_pos : 0 < ℰ := (energyCrit_pos hc).trans_le hℰ
  have hle : c ^ 2 / 2 ≤ Real.sqrt (2 * ℰ) :=
    Real.le_sqrt_of_sq_le (by rw [energyCrit_def] at hℰ; linarith)
  rw [periodFunction_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hℰ_pos.ne'),
    halfPeriodIntegral_def, min_eq_right hle]

/-- Positivity of `periodFunction ℰ c` for $c > 0$ and $\mathcal{E} > 0$. -/
lemma periodFunction_pos {c ℰ : ℝ} (hc : 0 < c) (hℰ : 0 < ℰ) : 0 < periodFunction ℰ c := by
  rw [periodFunction_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hℰ.ne')]
  linarith [halfPeriodIntegral_pos hc hℰ]

/-- Complete elliptic integral representation of $T(\mathcal{E}, c)$ in the smooth regime
$\mathcal{E} \in (0, \mathcal{E}_c)$ (Section 2, line 610). -/
theorem periodFunction_eq_elliptic_smooth {c ℰ : ℝ} (hc : 0 < c) (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    periodFunction ℰ c = 4 * Real.sqrt (c ^ 2 + 2 * Real.sqrt (2 * ℰ)) * completeEllipticE
          (Real.sqrt (4 * Real.sqrt (2 * ℰ) / (c ^ 2 + 2 * Real.sqrt (2 * ℰ)))) := by
  have hℰ_pos : 0 < ℰ := hℰ.1; set a := Real.sqrt (2 * ℰ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by positivity)
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  have hA_pos : 0 < c ^ 2 + 2 * a := by positivity
  set k := Real.sqrt (4 * a / (c ^ 2 + 2 * a))
  have hk_sq : k ^ 2 = 4 * a / (c ^ 2 + 2 * a) := Real.sq_sqrt (by positivity)
  obtain ⟨hF_cont, hF_deriv, _⟩ := halfPeriodAntideriv_props hc hℰ_pos
  rw [min_eq_left ha_lt.le] at hF_cont hF_deriv
  set F : ℝ → ℝ := fun s ↦ ∫ t in (-a)..s, halfPeriodIntegrand ℰ c t
  set φ : ℝ → ℝ := fun θ ↦ a * (2 * Real.sin θ ^ 2 - 1)
  have hφ_mem : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), φ θ ∈ Icc (-a) a := fun θ _ ↦ by
    dsimp only [φ]; exact ⟨by nlinarith [sq_nonneg (Real.sin θ)], by nlinarith [sin_sq_le_one θ]⟩
  have hφ_ioo : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), φ θ ∈ Ioo (-a) a := fun θ hθ ↦ by
    dsimp only [φ]; exact ⟨by nlinarith [sq_pos_of_pos (sin_pos_of_mem_Ioo_pi2 hθ)],
      by nlinarith [sin_sq_lt_one_of_cos_pos (cos_pos_of_mem_Ioo_pi2 (mem_Ioo_pi2_of_Ioo_zero hθ))]⟩
  have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ (4 * a * Real.sin θ * Real.cos θ) θ := fun θ ↦ by
    refine ((((Real.hasDerivAt_sin θ).pow 2).const_mul 2).sub_const 1 |>.const_mul a).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hftc := integral_eq_sub_of_hasDerivAt_Icc (a := 0) (b := Real.pi / 2)
    (f := fun θ ↦ F (φ θ))
    (f' := fun θ ↦ 2 * Real.sqrt (c ^ 2 + 2 * a) * Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))
    (by positivity) (hF_cont.comp (by fun_prop : Continuous φ).continuousOn hφ_mem)
    (fun θ hθ ↦ by
      refine ((hF_deriv (φ θ) (hφ_ioo θ hθ)).comp θ (hφ_deriv θ)).congr_deriv ?_
      have hsin := sin_pos_of_mem_Ioo_pi2 hθ
      have hcos := cos_pos_of_mem_Ioo_pi2 (mem_Ioo_pi2_of_Ioo_zero hθ)
      have hrad_den : 2 * ℰ - (φ θ) ^ 2 = (2 * a * Real.sin θ * Real.cos θ) ^ 2 := by
        dsimp only [φ]; rw [← ha_sq]
        linear_combination -(4 * a ^ 2 * Real.sin θ ^ 2) * Real.sin_sq_add_cos_sq θ
      have hrad_num : c ^ 2 - 2 * φ θ = (c ^ 2 + 2 * a) * (1 - k ^ 2 * Real.sin θ ^ 2) := by
        dsimp only [φ]; rw [hk_sq]; field_simp [hA_pos.ne']; ring
      rw [halfPeriodIntegrand_def, hrad_den, Real.sqrt_sq (by positivity), hrad_num,
        Real.sqrt_mul hA_pos.le]; field_simp [ha_pos.ne', hsin.ne', hcos.ne']; ring)
    ((by fun_prop : Continuous fun θ ↦ 2 * Real.sqrt (c ^ 2 + 2 * a) *
      Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)).intervalIntegrable _ _)
  have hFa : F a = halfPeriodIntegral ℰ c := by
    rw [halfPeriodIntegral_def]; dsimp only [F, a]; rw [min_eq_left ha_lt.le]
  rw [show φ (Real.pi / 2) = a by simp [φ]; ring, show φ 0 = -a by simp [φ], hFa,
    show F (-a) = 0 by simp [F], sub_zero, intervalIntegral.integral_const_mul] at hftc
  rw [periodFunction_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hℰ_pos.ne'), completeEllipticE_def]
  dsimp only [a, k] at hftc; linarith

/-- Complete elliptic integral representation of $T(\mathcal{E}, c)$ in the singular regime
$\mathcal{E} > \mathcal{E}_c$ (Section 2, lines 614–616). -/
theorem periodFunction_eq_elliptic_sing {c ℰ : ℝ} (hc : 0 < c) (hℰ : energyCrit c < ℰ) :
    periodFunction ℰ c = 4 * (2 * ℰ) ^ ((1 : ℝ) / 4) * (2 * completeEllipticE
            (Real.sqrt ((c ^ 2 + 2 * Real.sqrt (2 * ℰ)) / (4 * Real.sqrt (2 * ℰ)))) +
          (c ^ 2 / (2 * Real.sqrt (2 * ℰ)) - 1) * completeEllipticK
              (Real.sqrt ((c ^ 2 + 2 * Real.sqrt (2 * ℰ)) / (4 * Real.sqrt (2 * ℰ))))) := by
  have hℰ_pos : 0 < ℰ := (energyCrit_pos hc).trans hℰ; set a := Real.sqrt (2 * ℰ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by positivity)
  have hlt_sqrt : c ^ 2 / 2 < a := Real.lt_sqrt_of_sq_lt (by rw [energyCrit_def] at hℰ; linarith)
  have hmin_eq : min a (c ^ 2 / 2) = c ^ 2 / 2 := min_eq_right hlt_sqrt.le
  set m := Real.sqrt ((c ^ 2 + 2 * a) / (4 * a))
  have hm_sq : m ^ 2 = (c ^ 2 + 2 * a) / (4 * a) := Real.sq_sqrt (by positivity)
  have hm_lt1 : m ^ 2 < 1 := by rw [hm_sq, div_lt_one (by positivity)]; linarith
  obtain ⟨hF_cont, hF_deriv, _⟩ := halfPeriodAntideriv_props hc hℰ_pos
  rw [hmin_eq] at hF_cont hF_deriv
  set F : ℝ → ℝ := fun s ↦ ∫ t in (-a)..s, halfPeriodIntegrand ℰ c t
  set φ : ℝ → ℝ := fun θ ↦ -a + ((c ^ 2 + 2 * a) / 2) * Real.sin θ ^ 2
  have hφ_mem : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), φ θ ∈ Icc (-a) (c ^ 2 / 2) := fun θ _ ↦ by
    dsimp only [φ]; exact ⟨by nlinarith [sq_nonneg (Real.sin θ)], by nlinarith [sin_sq_le_one θ]⟩
  have hφ_ioo : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), φ θ ∈ Ioo (-a) (c ^ 2 / 2) := fun θ hθ ↦ by
    dsimp only [φ]; exact ⟨by nlinarith [sq_pos_of_pos (sin_pos_of_mem_Ioo_pi2 hθ)],
      by nlinarith [sin_sq_lt_one_of_cos_pos (cos_pos_of_mem_Ioo_pi2 (mem_Ioo_pi2_of_Ioo_zero hθ))]⟩
  have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ ((c ^ 2 + 2 * a) * Real.sin θ * Real.cos θ) θ := fun θ ↦ by
    refine ((hasDerivAt_const θ (-a)).add
      (((Real.hasDerivAt_sin θ).pow 2).const_mul ((c ^ 2 + 2 * a) / 2))).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hrad_pos : ∀ θ : ℝ, 0 < 1 - m ^ 2 * Real.sin θ ^ 2 := fun θ ↦ by
    have := sin_sq_le_one θ; nlinarith [sq_nonneg m, sq_nonneg (Real.sin θ)]
  have hg1_int : IntervalIntegrable (fun θ ↦ Real.sqrt (1 - m ^ 2 * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hg2_int : IntervalIntegrable (fun θ ↦ 1 / Real.sqrt (1 - m ^ 2 * Real.sin θ ^ 2))
      volume 0 (Real.pi / 2) :=
    (continuous_const.div (by fun_prop)
      fun θ ↦ (Real.sqrt_pos.mpr (hrad_pos θ)).ne').intervalIntegrable _ _
  have hftc := integral_eq_sub_of_hasDerivAt_Icc (a := 0) (b := Real.pi / 2)
    (f := fun θ ↦ F (φ θ))
    (f' := fun θ ↦ 2 * Real.sqrt a * (2 * Real.sqrt (1 - m ^ 2 * Real.sin θ ^ 2) +
      (c ^ 2 / (2 * a) - 1) * (1 / Real.sqrt (1 - m ^ 2 * Real.sin θ ^ 2))))
    (by positivity) (hF_cont.comp (by fun_prop : Continuous φ).continuousOn hφ_mem)
    (fun θ hθ ↦ by
      refine ((hF_deriv (φ θ) (hφ_ioo θ hθ)).comp θ (hφ_deriv θ)).congr_deriv ?_
      have hsin := sin_pos_of_mem_Ioo_pi2 hθ
      have hcos := cos_pos_of_mem_Ioo_pi2 (mem_Ioo_pi2_of_Ioo_zero hθ)
      have hnum_eq : c ^ 2 - 2 * φ θ = (Real.sqrt (c ^ 2 + 2 * a) * Real.cos θ) ^ 2 := by
        dsimp only [φ]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        linear_combination -(c ^ 2 + 2 * a) * Real.sin_sq_add_cos_sq θ
      have hden_eq : 2 * ℰ - (φ θ) ^ 2 =
          (2 * a * m * Real.sin θ * Real.sqrt (1 - m ^ 2 * Real.sin θ ^ 2)) ^ 2 := by
        dsimp only [φ]; rw [← ha_sq, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (hrad_pos θ).le, hm_sq]; field_simp [ha_pos.ne']; ring
      have hm_pos : 0 < m := Real.sqrt_pos.mpr (by positivity)
      rw [halfPeriodIntegrand_def, hnum_eq, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hcos.le),
        hden_eq, Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
      have hm_sqrt : 2 * m * Real.sqrt a = Real.sqrt (c ^ 2 + 2 * a) := by
        refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt ha_pos.le, hm_sq, Real.sq_sqrt (by positivity)]
        field_simp [ha_pos.ne']; norm_num
      have hm_rel : 4 * a * m ^ 2 = c ^ 2 + 2 * a := by rw [hm_sq]; field_simp [ha_pos.ne']
      field_simp [ha_pos.ne', hm_pos.ne', hsin.ne', (Real.sqrt_pos.mpr (hrad_pos θ)).ne']
      rw [hm_sqrt, Real.sq_sqrt (hrad_pos θ).le,
        show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
        show c ^ 2 = 4 * a * m ^ 2 - 2 * a by linarith]; ring)
    (((hg1_int.const_mul 2).add (hg2_int.const_mul (c ^ 2 / (2 * a) - 1))).const_mul
      (2 * Real.sqrt a))
  have hFc : F (c ^ 2 / 2) = halfPeriodIntegral ℰ c := by
    rw [halfPeriodIntegral_def]; dsimp only [F, a]; rw [hmin_eq]
  rw [show φ (Real.pi / 2) = c ^ 2 / 2 by simp [φ]; ring, show φ 0 = -a by simp [φ], hFc,
    show F (-a) = 0 by simp [F], sub_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hg1_int.const_mul 2) (hg2_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have ha_rpow : Real.sqrt a = (2 * ℰ) ^ ((1 : ℝ) / 4) := by
    dsimp only [a]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [periodFunction_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hℰ_pos.ne'),
    completeEllipticE_def, completeEllipticK_def]
  dsimp only [a, m] at hftc ha_rpow; rw [ha_rpow] at hftc; linarith

/-! ### Desingularized representations and parametric derivatives -/

private lemma ae_mem_Ioo_of_Ioc {a b : ℝ} : ∀ᵐ t ∂(volume.restrict (Ioc a b)), t ∈ Ioo a b := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hnull : volume (Ioc a b \ Ioo a b) = 0 := measure_mono_null (fun t ⟨ht1, ht2⟩ ↦ by
    simp only [mem_Ioo, not_and_or, not_lt] at ht2
    rcases ht2 with h1 | h2
    · linarith [ht1.1]
    · exact mem_singleton_iff.mpr (le_antisymm ht1.2 h2)) (measure_singleton b)
  have hae : ∀ᵐ t ∂volume, t ∉ Ioc a b \ Ioo a b :=
    ae_iff.mpr (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using hnull)
  filter_upwards [hae] with t ht hmem; by_contra hnot; exact ht ⟨hmem, hnot⟩

private lemma hasDerivAt_intervalIntegral_of_dominated {a b x₀ : ℝ} (hab : a ≤ b)
    {F F' : ℝ → ℝ → ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x₀) {bound : ℝ → ℝ}
    (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Ioc a b)))
    (hF_int : IntervalIntegrable (F x₀) volume a b)
    (hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ioc a b)))
    (h_bound : ∀ t ∈ Ioo a b, ∀ x ∈ s, |F' x t| ≤ bound t)
    (hbound_int : IntervalIntegrable bound volume a b)
    (h_diff : ∀ t ∈ Ioo a b, ∀ x ∈ s, HasDerivAt (F · t) (F' x t) x) :
    HasDerivAt (fun x ↦ ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀ := by
  have hae := ae_mem_Ioo_of_Ioc (a := a) (b := b)
  simpa only [intervalIntegral.integral_of_le hab] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int.1 hF'_meas
      (hae.mono fun t ht x hx ↦ by rw [Real.norm_eq_abs]; exact h_bound t ht x hx)
      hbound_int.1 (hae.mono fun t ht x hx ↦ h_diff t ht x hx)).2

private lemma tendsto_intervalIntegral_of_dominated {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {l : Filter ℝ} [l.IsCountablyGenerated]
    (bound : ℝ → ℝ) (hF_meas : ∀ᶠ x in l, AEStronglyMeasurable (F x) (volume.restrict (Ioc a b)))
    (h_bound : ∀ᶠ x in l, ∀ t ∈ Ioo a b, |F x t| ≤ bound t)
    (hbound_int : IntervalIntegrable bound volume a b)
    (h_lim : ∀ t ∈ Ioo a b, Tendsto (fun x ↦ F x t) l (𝓝 (f t))) :
    Tendsto (fun x ↦ ∫ t in a..b, F x t) l (𝓝 (∫ t in a..b, f t)) := by
  have hae := ae_mem_Ioo_of_Ioc (a := a) (b := b)
  simpa only [intervalIntegral.integral_of_le hab] using
    tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc a b)) bound hF_meas
      (h_bound.mono fun x hx ↦ hae.mono fun t ht ↦ by rw [Real.norm_eq_abs]; exact hx t ht)
      hbound_int.1 (hae.mono fun t ht ↦ h_lim t ht)

private lemma intervalIntegrable_one_div_sqrt_one_sub_sq :
    IntervalIntegrable (fun y : ℝ ↦ 1 / Real.sqrt (1 - y ^ 2)) volume 0 1 := by
  simpa only [one_pow] using (intervalIntegrable_inv_sqrt_quad (by norm_num : (0 : ℝ) < 1)).mono_set
    (uIcc_subset_uIcc_right (by norm_num : (0 : ℝ) ∈ uIcc (-1) 1))

private lemma y_sq_div_sqrt_le_one_div {y δ : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hδ : 0 ≤ δ) :
    y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ)) ≤ 1 / Real.sqrt (1 - y ^ 2) := by
  have hsq_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
  calc y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ))
        ≤ y ^ 2 / (Real.sqrt (1 - y ^ 2) * y) :=
      div_le_div_of_nonneg_left (sq_nonneg y) (mul_pos hsq_pos hy.1)
        (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by linarith)) hsq_pos.le)
    _ = y / Real.sqrt (1 - y ^ 2) := by field_simp [hy.1.ne']
    _ ≤ 1 / Real.sqrt (1 - y ^ 2) := div_le_div_of_nonneg_right hy.2.le hsq_pos.le

private lemma intervalIntegrable_y_sq_div_sqrt {δ : ℝ} (hδ : 0 ≤ δ) :
    IntervalIntegrable (fun y : ℝ ↦ y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ)))
      volume 0 1 := by
  refine intervalIntegrable_one_div_sqrt_one_sub_sq.mono_fun'
    (by measurability : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
  rw [uIoc_of_le zero_le_one] at hy; rw [Real.norm_of_nonneg (by positivity)]
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · simp
  · exact y_sq_div_sqrt_le_one_div ⟨hy.1, hlt⟩ hδ

private lemma intervalIntegrable_y_sq_div_sqrt_cube {δ : ℝ} (hδ : 0 < δ) :
    IntervalIntegrable (fun y : ℝ ↦ y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ) ^ 3))
      volume 0 1 := by
  refine (intervalIntegrable_one_div_sqrt_one_sub_sq.const_mul (1 / Real.sqrt δ ^ 3)).mono_fun'
    (by measurability : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
  rw [uIoc_of_le zero_le_one] at hy; rw [Real.norm_of_nonneg (by positivity)]
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · simp
  · have hsq_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hlt])
    calc y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ) ^ 3)
          ≤ 1 / (Real.sqrt (1 - y ^ 2) * Real.sqrt δ ^ 3) :=
        div_le_div₀ zero_le_one (by nlinarith [hy.1, hy.2]) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
            (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])) 3) hsq_pos.le)
      _ = (1 / Real.sqrt δ ^ 3) * (1 / Real.sqrt (1 - y ^ 2)) := by ring

private lemma tendsto_sub_div_nat (b d : ℝ) :
    Tendsto (fun n : ℕ ↦ b - d / (n + 2 : ℝ)) atTop (nhds b) := by
  simpa using (tendsto_const_nhds (x := b)).sub ((tendsto_const_nhds (x := d)).div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma strictAntiOn_Ioo_union_point {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (h1 : StrictAntiOn f (Ioo a b))
    (h2 : StrictAntiOn f (Ioo b c)) (hcont : ContinuousAt f b) : StrictAntiOn f (Ioo a c) := by
  have hlt_b : ∀ x ∈ Ioo a b, f b < f x := fun x hx ↦ by
    have hd : 0 < b - (x + b) / 2 := by linarith [hx.2]
    have hle : f b ≤ f ((x + b) / 2) :=
      le_of_tendsto' (hcont.tendsto.comp (tendsto_sub_div_nat b (b - (x + b) / 2))) fun n ↦ by
        have hstep : (b - (x + b) / 2) / (n + 2 : ℝ) < b - (x + b) / 2 :=
          div_lt_self hd (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hpos : 0 < (b - (x + b) / 2) / (n + 2 : ℝ) := div_pos hd (by positivity)
        exact (h1 ⟨by linarith [hx.1], by linarith⟩ ⟨by linarith [hx.1], by linarith⟩
          (by linarith)).le
    exact hle.trans_lt (h1 ⟨hx.1, hx.2⟩ ⟨by linarith [hx.1], by linarith⟩ (by linarith))
  have hb_lt : ∀ y ∈ Ioo b c, f y < f b := fun y hy ↦ by
    have hd : 0 < (b + y) / 2 - b := by linarith [hy.1]
    have hle : f ((b + y) / 2) ≤ f b :=
      ge_of_tendsto' (hcont.tendsto.comp (tendsto_sub_div_nat b (-((b + y) / 2 - b)))) fun n ↦ by
        have heq : b - (-((b + y) / 2 - b)) / (n + 2 : ℝ) =
            b + ((b + y) / 2 - b) / (n + 2 : ℝ) := by ring
        have hstep : ((b + y) / 2 - b) / (n + 2 : ℝ) < (b + y) / 2 - b :=
          div_lt_self hd (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hpos : 0 < ((b + y) / 2 - b) / (n + 2 : ℝ) := div_pos hd (by positivity)
        dsimp only [Function.comp_apply]; rw [heq]
        exact (h2 ⟨by linarith, by linarith [hy.2]⟩ ⟨by linarith, by linarith [hy.2]⟩
          (by linarith)).le
    exact (h2 ⟨by linarith [hy.1], by linarith [hy.2]⟩ ⟨hy.1, hy.2⟩ (by linarith)).trans_le hle
  intro x hx y hy hxy
  rcases lt_trichotomy x b with hxb | rfl | hbx
  · rcases lt_trichotomy y b with hyb | rfl | hby
    · exact h1 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
    · exact hlt_b x ⟨hx.1, hxb⟩
    · exact (hb_lt y ⟨hby, hy.2⟩).trans (hlt_b x ⟨hx.1, hxb⟩)
  · exact hb_lt y ⟨hxy, hy.2⟩
  · exact h2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy, hy.2⟩ hxy

private lemma strictMonoOn_Ioo_union_point {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (h1 : StrictMonoOn f (Ioo a b))
    (h2 : StrictMonoOn f (Ioo b c)) (hcont : ContinuousAt f b) : StrictMonoOn f (Ioo a c) :=
  fun _ hx _ hy hxy ↦ neg_lt_neg_iff.mp (strictAntiOn_Ioo_union_point (f := fun x ↦ -f x) hab hbc
    (fun _ hx _ hy hxy ↦ neg_lt_neg (h1 hx hy hxy))
    (fun _ hx _ hy hxy ↦ neg_lt_neg (h2 hx hy hxy)) hcont.neg hx hy hxy)

private lemma hasDerivAt_y_sq_div_sqrt_add {δ : ℝ → ℝ} {y x k : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ x) (hd : HasDerivAt δ k x) :
    HasDerivAt (fun t ↦ y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ t)))
      (-(k / 2) * (y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ x) ^ 3))) x := by
  have hyd_pos : 0 < y ^ 2 + δ x := by nlinarith [sq_pos_of_pos hy.1]
  have h1y_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
  have hd0 : HasDerivAt (fun t ↦ y ^ 2 + δ t) k x := by
    convert (hasDerivAt_const x (y ^ 2)).add hd using 1; ring
  refine ((hasDerivAt_const x (y ^ 2)).div
    (((Real.hasDerivAt_sqrt hyd_pos.ne').comp x hd0).const_mul (Real.sqrt (1 - y ^ 2)))
    (mul_ne_zero h1y_pos.ne' (Real.sqrt_pos.mpr hyd_pos).ne')).congr_deriv ?_
  rw [show Real.sqrt (y ^ 2 + δ x) ^ 3 =
    Real.sqrt (y ^ 2 + δ x) * Real.sqrt (y ^ 2 + δ x) ^ 2 by ring]
  simp only [Function.comp_apply]; field_simp [h1y_pos.ne', (Real.sqrt_pos.mpr hyd_pos).ne']; ring

private lemma hasDerivAt_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * t)) (1 / Real.sqrt (2 * x)) x := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  refine ((Real.hasDerivAt_sqrt (by positivity : 2 * x ≠ 0)).comp x hd0).congr_deriv ?_
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * x)).ne']

private lemma sqrt_two_mul_energyCrit (c : ℝ) : Real.sqrt (2 * energyCrit c) = c ^ 2 / 2 := by
  rw [energyCrit_def, show 2 * (c ^ 4 / 8) = (c ^ 2 / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- Desingularized trigonometric representation of $T(\mathcal{E}, c)$ for $c > 0$ and
$\mathcal{E} \in [0, \mathcal{E}_c]$:
$T(\mathcal{E}, c) = 2 \int_{-\pi/2}^{\pi/2} \sqrt{c^2 - 2\sqrt{2\mathcal{E}} \sin\theta}\,d\theta$.
-/ theorem periodFunction_eq_trig_smooth {c ℰ : ℝ} (hc : 0 < c) (hℰ0 : 0 ≤ ℰ)
    (hℰc : ℰ ≤ energyCrit c) :
    periodFunction ℰ c = 2 * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ) := by
  rcases eq_or_lt_of_le hℰ0 with rfl | hℰ_pos
  · rw [periodFunction_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simp [Real.sqrt_sq hc.le]; ring
  · set a := Real.sqrt (2 * ℰ); have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by positivity)
    have ha_le : a ≤ c ^ 2 / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by rw [energyCrit_def] at hℰc; linarith⟩
    have hmin_eq : min a (c ^ 2 / 2) = a := min_eq_left ha_le
    obtain ⟨hF_cont, hF_deriv, _⟩ := halfPeriodAntideriv_props hc hℰ_pos
    rw [hmin_eq] at hF_cont hF_deriv
    set F : ℝ → ℝ := fun s ↦ ∫ t in (-a)..s, halfPeriodIntegrand ℰ c t
    have hmem : ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2), a * Real.sin θ ∈ Icc (-a) a := fun θ _ ↦
      ⟨by nlinarith [Real.neg_one_le_sin θ], by nlinarith [Real.sin_le_one θ]⟩
    have hioo : ∀ θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2), a * Real.sin θ ∈ Ioo (-a) a := fun θ hθ ↦ by
      have := sin_sq_lt_one_of_cos_pos (cos_pos_of_mem_Ioo_pi2 hθ)
      constructor <;> nlinarith [Real.sin_le_one θ, Real.neg_one_le_sin θ]
    have hftc := integral_eq_sub_of_hasDerivAt_Icc (a := -Real.pi / 2) (b := Real.pi / 2)
      (f := fun θ ↦ F (a * Real.sin θ)) (f' := fun θ ↦ Real.sqrt (c ^ 2 - 2 * a * Real.sin θ))
      (by linarith [Real.pi_pos])
      (hF_cont.comp (by fun_prop : Continuous fun θ ↦ a * Real.sin θ).continuousOn hmem)
      (fun θ hθ ↦ by
        refine ((hF_deriv (a * Real.sin θ) (hioo θ hθ)).comp θ
          ((Real.hasDerivAt_sin θ).const_mul a)).congr_deriv ?_
        have hcos := cos_pos_of_mem_Ioo_pi2 hθ
        have hden : 2 * ℰ - (a * Real.sin θ) ^ 2 = (a * Real.cos θ) ^ 2 := by
          rw [← ha_sq]; linear_combination -a ^ 2 * Real.sin_sq_add_cos_sq θ
        have hrad_nn : 0 ≤ c ^ 2 - 2 * a * Real.sin θ := by nlinarith [Real.sin_le_one θ]
        rw [halfPeriodIntegrand_def, hden, Real.sqrt_sq (by positivity)]
        field_simp [ha_pos.ne', hcos.ne'])
      ((by fun_prop : Continuous fun θ ↦ Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)).intervalIntegrable
        _ _)
    have hpi2 : -Real.pi / 2 = -(Real.pi / 2) := by ring
    have hFa : F a = halfPeriodIntegral ℰ c := by
      rw [halfPeriodIntegral_def]; dsimp only [F, a]; rw [hmin_eq]
    rw [Real.sin_pi_div_two, mul_one, hpi2, Real.sin_neg, Real.sin_pi_div_two, mul_neg_one,
      ← hpi2, hFa, show F (-a) = 0 by simp [F], sub_zero] at hftc
    rw [periodFunction_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hℰ_pos.ne')]
    dsimp only [a] at hftc; linarith

/-- Regularized algebraic representation of $T(\mathcal{E}, c)$ for $c > 0$ and
$\mathcal{E} \ge \mathcal{E}_c$: $T(\mathcal{E}, c) = 4\sqrt{c^2 + 2\sqrt{2\mathcal{E}}} \int_0^1
\frac{y^2}{\sqrt{1 - y^2}\sqrt{y^2 + (2\sqrt{2\mathcal{E}} - c^2)/
(2\sqrt{2\mathcal{E}} + c^2)}}\,dy$. -/
theorem periodFunction_eq_reg_sing {c ℰ : ℝ} (hc : 0 < c) (hℰ : energyCrit c ≤ ℰ) :
    periodFunction ℰ c = 4 * Real.sqrt (c ^ 2 + 2 * Real.sqrt (2 * ℰ)) *
        ∫ y in (0 : ℝ)..1, y ^ 2 / (Real.sqrt (1 - y ^ 2) *
            Real.sqrt (y ^ 2 + (2 * Real.sqrt (2 * ℰ) - c ^ 2) /
              (2 * Real.sqrt (2 * ℰ) + c ^ 2))) := by
  have hℰ_pos : 0 < ℰ := (energyCrit_pos hc).trans_le hℰ; set a := Real.sqrt (2 * ℰ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by positivity)
  have hle_sqrt : c ^ 2 / 2 ≤ a :=
    Real.le_sqrt_of_sq_le (by rw [energyCrit_def] at hℰ; linarith)
  have hmin_eq : min a (c ^ 2 / 2) = c ^ 2 / 2 := min_eq_right hle_sqrt
  have hA_pos : 0 < c ^ 2 + 2 * a := by positivity
  set δ := (2 * a - c ^ 2) / (2 * a + c ^ 2)
  have hδ_nn : 0 ≤ δ := div_nonneg (by linarith) (by positivity)
  obtain ⟨hF_cont, hF_deriv, _⟩ := halfPeriodAntideriv_props hc hℰ_pos
  rw [hmin_eq] at hF_cont hF_deriv
  set F : ℝ → ℝ := fun s ↦ ∫ t in (-a)..s, halfPeriodIntegrand ℰ c t
  set φ : ℝ → ℝ := fun y ↦ (c ^ 2 - (c ^ 2 + 2 * a) * y ^ 2) / 2
  have hφ_mem : ∀ y ∈ Icc (0 : ℝ) 1, φ y ∈ Icc (-a) (c ^ 2 / 2) := fun y hy ↦ by
    have hy1 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    dsimp only [φ]; constructor <;> nlinarith [sq_nonneg y, hA_pos]
  have hφ_ioo : ∀ y ∈ Ioo (0 : ℝ) 1, φ y ∈ Ioo (-a) (c ^ 2 / 2) := fun y hy ↦ by
    have hy1 : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
    dsimp only [φ]; constructor <;> nlinarith [sq_pos_of_pos hy.1, hA_pos]
  have hφ_deriv : ∀ y : ℝ, HasDerivAt φ (-(c ^ 2 + 2 * a) * y) y := fun y ↦ by
    refine (((hasDerivAt_const y (c ^ 2)).sub (((hasDerivAt_id y).pow 2).const_mul
      (c ^ 2 + 2 * a))).div_const 2).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  set g : ℝ → ℝ := fun y ↦ y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ))
  have hftc := integral_eq_sub_of_hasDerivAt_Icc (a := 0) (b := 1)
    (f := fun y ↦ F (φ y)) (f' := fun y ↦ -(2 * Real.sqrt (c ^ 2 + 2 * a)) * g y) zero_lt_one
    (hF_cont.comp (by fun_prop : Continuous φ).continuousOn hφ_mem)
    (fun y hy ↦ by
      refine ((hF_deriv (φ y) (hφ_ioo y hy)).comp y (hφ_deriv y)).congr_deriv ?_
      have hnum_eq : c ^ 2 - 2 * φ y = (Real.sqrt (c ^ 2 + 2 * a) * y) ^ 2 := by
        dsimp only [φ]; rw [mul_pow, Real.sq_sqrt hA_pos.le]; ring
      have hden_eq : 2 * ℰ - (φ y) ^ 2 =
          (((c ^ 2 + 2 * a) / 2) * Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ)) ^ 2 := by
        have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have hyd : 0 < y ^ 2 + δ := by nlinarith [sq_pos_of_pos hy.1]
        dsimp only [φ]; rw [← ha_sq, mul_pow, mul_pow, Real.sq_sqrt h1y.le, Real.sq_sqrt hyd.le]
        dsimp only [δ]; field_simp [(by positivity : 2 * a + c ^ 2 ≠ 0)]; ring
      rw [halfPeriodIntegrand_def]; dsimp only [g]
      rw [hnum_eq, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hy.1.le), hden_eq,
        Real.sqrt_sq (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _))]
      field_simp [hA_pos.ne', (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2] : 0 < 1 - y ^ 2)).ne',
        (Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hy.1] : 0 < y ^ 2 + δ)).ne'])
    ((intervalIntegrable_y_sq_div_sqrt hδ_nn).const_mul _)
  have hFc : F (c ^ 2 / 2) = halfPeriodIntegral ℰ c := by
    rw [halfPeriodIntegral_def]; dsimp only [F, a]; rw [hmin_eq]
  rw [show φ 1 = -a by simp [φ]; ring, show φ 0 = c ^ 2 / 2 by simp [φ],
    show F (-a) = 0 by simp [F], hFc, zero_sub, intervalIntegral.integral_const_mul] at hftc
  rw [periodFunction_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hℰ_pos.ne')]
  dsimp only [a, δ, g] at hftc; linarith

/-- Derivative of $T(\mathcal{E}, c)$ with respect to $\mathcal{E}$ on $(0, \mathcal{E}_c)$
(`tech-eq`). -/ theorem hasDerivAt_periodFunction_energy_smooth {c ℰ : ℝ} (hc : 0 < c)
    (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    HasDerivAt (fun E ↦ periodFunction E c) (-(2 / Real.sqrt (2 * ℰ)) *
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          Real.sin θ / Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ)) ℰ := by
  have hℰ_pos : 0 < ℰ := hℰ.1; set E₁ := ℰ / 2; set E₂ := (ℰ + energyCrit c) / 2
  have hs_mem : Ioo E₁ E₂ ∈ 𝓝 ℰ := by
    dsimp only [E₁, E₂]; exact Ioo_mem_nhds (by linarith [hℰ.1]) (by linarith [hℰ.2])
  have hE₁_pos : 0 < E₁ := by dsimp only [E₁]; linarith [hℰ.1]
  have hE₂_lt : E₂ < energyCrit c := by dsimp only [E₂]; linarith [hℰ.2]
  set m_rad : ℝ := c ^ 2 - 2 * Real.sqrt (2 * E₂)
  have hm_pos : 0 < m_rad := by
    have := sqrt_two_mul_lt_half_sq hc hE₂_lt; dsimp only [m_rad]; linarith
  have hrad_lb : ∀ E ∈ Ioo E₁ E₂, ∀ θ : ℝ, m_rad ≤ c ^ 2 - 2 * Real.sqrt (2 * E) * Real.sin θ :=
    fun E hE θ ↦ by
      have := Real.sqrt_le_sqrt (by linarith [hE.2] : 2 * E ≤ 2 * E₂)
      nlinarith [Real.sin_le_one θ, Real.sqrt_nonneg (2 * E)]
  set F : ℝ → ℝ → ℝ := fun E θ ↦ Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * E) * Real.sin θ)
  set F' : ℝ → ℝ → ℝ := fun E θ ↦
    -(Real.sin θ / (Real.sqrt (2 * E) * Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * E) * Real.sin θ)))
  have hdom := hasDerivAt_intervalIntegral_of_dominated (a := -Real.pi / 2) (b := Real.pi / 2)
    (x₀ := ℰ) (by linarith [Real.pi_pos]) (F := F) (F' := F') (s := Ioo E₁ E₂) hs_mem
    (bound := fun _ ↦ 1 / (Real.sqrt (2 * E₁) * Real.sqrt m_rad))
    (Filter.Eventually.of_forall fun E ↦
      (by unfold F; fun_prop : Continuous (F E)).aestronglyMeasurable)
    ((by unfold F; fun_prop : Continuous (F ℰ)).intervalIntegrable _ _)
    ((by unfold F'; measurability : Measurable (F' ℰ)).aestronglyMeasurable)
    (fun θ _ E hE ↦ by
      have hr := hrad_lb E hE θ; dsimp only [F']
      rw [abs_neg, abs_div, abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by linarith [hE.1]))
        (Real.sqrt_pos.mpr (by linarith)))]
      calc |Real.sin θ| /
              (Real.sqrt (2 * E) * Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * E) * Real.sin θ))
            ≤ 1 / (Real.sqrt (2 * E) * Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * E) * Real.sin θ)) :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one θ) (by positivity)
        _ ≤ 1 / (Real.sqrt (2 * E₁) * Real.sqrt m_rad) := one_div_le_one_div_of_le (by positivity)
            (mul_le_mul (Real.sqrt_le_sqrt (by linarith [hE.1])) (Real.sqrt_le_sqrt hr)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    intervalIntegrable_const
    (fun θ _ E hE ↦ by
      have hr := hrad_lb E hE θ; have hE_pos : 0 < E := by linarith [hE.1]
      have hd2 : HasDerivAt (fun x : ℝ ↦ c ^ 2 - 2 * Real.sqrt (2 * x) * Real.sin θ)
          (-2 * (1 / Real.sqrt (2 * E)) * Real.sin θ) E := by
        convert (hasDerivAt_const E (c ^ 2)).sub
          (((hasDerivAt_two_mul_sqrt hE_pos).const_mul 2).mul_const (Real.sin θ)) using 1; ring
      refine ((Real.hasDerivAt_sqrt (by linarith)).comp E hd2).congr_deriv ?_
      dsimp only [F']; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * E)).ne',
        (Real.sqrt_pos.mpr (by linarith)).ne'])
  have hcongr : (fun E ↦ periodFunction E c) =ᶠ[𝓝 ℰ]
      (fun E ↦ 2 * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F E θ) := by
    filter_upwards [hs_mem] with E hE
    exact periodFunction_eq_trig_smooth hc (by linarith [hE.1]) (by linarith [hE.2])
  refine ((hdom.const_mul 2).congr_of_eventuallyEq hcongr).congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1; ext θ; dsimp only [F']; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * ℰ)).ne']

/-- Strict negativity $\partial_{\mathcal{E}} T(\mathcal{E}, c) < 0$ on $(0, \mathcal{E}_c)$
(`period-decreasing`). -/ theorem periodFunction_deriv_energy_neg_smooth {c ℰ : ℝ} (hc : 0 < c)
    (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    deriv (fun E ↦ periodFunction E c) ℰ < 0 := by
  rw [(hasDerivAt_periodFunction_energy_smooth hc hℰ).deriv]
  have hℰ_pos : 0 < ℰ := hℰ.1; set a := Real.sqrt (2 * ℰ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  set g : ℝ → ℝ := fun θ ↦ Real.sin θ / Real.sqrt (c ^ 2 - 2 * a * Real.sin θ)
  have hg_cont : Continuous g := Real.continuous_sin.div (by fun_prop) fun θ ↦
    (Real.sqrt_pos.mpr (by nlinarith [Real.sin_le_one θ, ha_pos, ha_lt])).ne'
  have hneg_cont : Continuous fun θ ↦ -(Real.sin θ / Real.sqrt (c ^ 2 + 2 * a * Real.sin θ)) :=
    (Real.continuous_sin.div (by fun_prop) fun θ ↦
      (Real.sqrt_pos.mpr (by nlinarith [Real.neg_one_le_sin θ, ha_pos, ha_lt])).ne').neg
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := -Real.pi / 2) (b := 0) (c := Real.pi / 2)
    (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have hneg_side : (∫ θ in (-Real.pi / 2)..0, g θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), -(Real.sin θ / Real.sqrt (c ^ 2 + 2 * a * Real.sin θ)) := by
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi / 2) (f := g)
    simp only [neg_zero] at h1; rw [show -(Real.pi / 2) = -Real.pi / 2 by ring] at h1; rw [← h1]
    congr 1; ext θ; dsimp only [g]
    rw [Real.sin_neg, neg_div,
      show c ^ 2 - 2 * a * -Real.sin θ = c ^ 2 + 2 * a * Real.sin θ by ring]
  rw [hneg_side, ← intervalIntegral.integral_add
    (hneg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)] at hsplit
  have hint_pos : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (-(Real.sin θ / Real.sqrt (c ^ 2 + 2 * a * Real.sin θ)) + g θ) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 (Real.pi / 2))] fun θ ↦
        -(Real.sin θ / Real.sqrt (c ^ 2 + 2 * a * Real.sin θ)) + g θ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have hsin_nn : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩
      dsimp only [g, Pi.zero_apply]
      have hle_rad : c ^ 2 - 2 * a * Real.sin θ ≤ c ^ 2 + 2 * a * Real.sin θ := by nlinarith
      have hsqrt_pos : 0 < Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) :=
        Real.sqrt_pos.mpr (by nlinarith [Real.sin_le_one θ, ha_pos, ha_lt])
      linarith [div_le_div_of_nonneg_left hsin_nn hsqrt_pos (Real.sqrt_le_sqrt hle_rad)]
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn
      ((hneg_cont.add hg_cont).intervalIntegrable _ _).1]
    have hsub : Ioo 0 (Real.pi / 2) ⊆ Function.support
          (fun θ ↦ -(Real.sin θ / Real.sqrt (c ^ 2 + 2 * a * Real.sin θ)) + g θ) ∩
            Ioc 0 (Real.pi / 2) := fun θ hθ ↦ by
      refine ⟨ne_of_gt ?_, Ioo_subset_Ioc_self hθ⟩; dsimp only [g]
      have hsin_pos := sin_pos_of_mem_Ioo_pi2 hθ
      have hnn_rad : 0 ≤ c ^ 2 - 2 * a * Real.sin θ := by
        nlinarith [Real.sin_le_one θ, ha_pos, ha_lt]
      have hsqrt_pos : 0 < Real.sqrt (c ^ 2 - 2 * a * Real.sin θ) :=
        Real.sqrt_pos.mpr (by nlinarith [Real.sin_le_one θ, ha_pos, ha_lt])
      linarith [div_lt_div_of_pos_left hsin_pos hsqrt_pos (Real.sqrt_lt_sqrt hnn_rad
        (by nlinarith : c ^ 2 - 2 * a * Real.sin θ < c ^ 2 + 2 * a * Real.sin θ))]
    exact lt_of_lt_of_le
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos]))
      (measure_mono hsub)
  rw [hsplit]; nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) ha_pos]

/-- Derivative of $T(\mathcal{E}, c)$ with respect to $c$ on $(0, \mathcal{E}_c)$
(`period-speed`). -/ theorem hasDerivAt_periodFunction_speed_smooth {c ℰ : ℝ} (hc : 0 < c)
    (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    HasDerivAt (fun s ↦ periodFunction ℰ s) (2 * c * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        1 / Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ)) c := by
  have hℰ_pos : 0 < ℰ := hℰ.1; set a := Real.sqrt (2 * ℰ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  set c₁ := Real.sqrt ((c ^ 2 + 2 * a) / 2)
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr (by positivity)
  have hc₁_lt : c₁ < c := by rw [Real.sqrt_lt' hc]; nlinarith
  have hc₁_gt_a : 2 * a < c₁ ^ 2 := by dsimp only [c₁]; rw [Real.sq_sqrt (by positivity)]; linarith
  have hs_mem : Ioo c₁ (c + 1) ∈ 𝓝 c := Ioo_mem_nhds hc₁_lt (by linarith)
  have hrad_lb : ∀ s ∈ Ioo c₁ (c + 1), ∀ θ : ℝ, c₁ ^ 2 - 2 * a ≤ s ^ 2 - 2 * a * Real.sin θ :=
    fun s hs θ ↦ by
      have hs_sq : c₁ ^ 2 ≤ s ^ 2 := by nlinarith [hs.1, hc₁_pos]
      nlinarith [Real.sin_le_one θ, ha_pos]
  set F : ℝ → ℝ → ℝ := fun s θ ↦ Real.sqrt (s ^ 2 - 2 * a * Real.sin θ)
  set F' : ℝ → ℝ → ℝ := fun s θ ↦ s / Real.sqrt (s ^ 2 - 2 * a * Real.sin θ)
  have hdom := hasDerivAt_intervalIntegral_of_dominated (a := -Real.pi / 2) (b := Real.pi / 2)
    (x₀ := c) (by linarith [Real.pi_pos]) (F := F) (F' := F') (s := Ioo c₁ (c + 1)) hs_mem
    (bound := fun _ ↦ (c + 1) / Real.sqrt (c₁ ^ 2 - 2 * a))
    (Filter.Eventually.of_forall fun s ↦
      (by unfold F; fun_prop : Continuous (F s)).aestronglyMeasurable)
    ((by unfold F; fun_prop : Continuous (F c)).intervalIntegrable _ _)
    ((by unfold F'; measurability : Measurable (F' c)).aestronglyMeasurable)
    (fun θ _ s hs ↦ by
      have hr := hrad_lb s hs θ; have hs_pos : 0 < s := hc₁_pos.trans hs.1; dsimp only [F']
      rw [abs_div, abs_of_pos hs_pos, abs_of_pos (Real.sqrt_pos.mpr (by linarith))]
      exact div_le_div₀ (by linarith [hs.2]) hs.2.le
        (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hr))
    intervalIntegrable_const
    (fun θ _ s hs ↦ by
      have hr := hrad_lb s hs θ; have hrad_pos : 0 < s ^ 2 - 2 * a * Real.sin θ := by linarith
      have hd0 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 2 * a * Real.sin θ) (2 * s) s := by
        simpa using ((hasDerivAt_id s).pow 2).sub_const (2 * a * Real.sin θ)
      refine ((Real.hasDerivAt_sqrt hrad_pos.ne').comp s hd0).congr_deriv ?_
      dsimp only [F']; field_simp [(Real.sqrt_pos.mpr hrad_pos).ne'])
  have hcongr : (fun s ↦ periodFunction ℰ s) =ᶠ[𝓝 c]
      (fun s ↦ 2 * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F s θ) := by
    filter_upwards [hs_mem] with s hs
    have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by positivity)
    have hs_sq : c₁ ^ 2 < s ^ 2 := by nlinarith [hs.1, hc₁_pos]
    exact periodFunction_eq_trig_smooth (hc₁_pos.trans hs.1) hℰ_pos.le
      (by rw [energyCrit_def]; nlinarith)
  refine ((hdom.const_mul 2).congr_of_eventuallyEq hcongr).congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1; ext θ; dsimp only [F']; ring

/-- Strict positivity $\partial_c T(\mathcal{E}, c) > 0$ on $(0, \mathcal{E}_c)$
(`period-speed`). -/ theorem periodFunction_deriv_speed_pos_smooth {c ℰ : ℝ} (hc : 0 < c)
    (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) : 0 < deriv (fun s ↦ periodFunction ℰ s) c := by
  rw [(hasDerivAt_periodFunction_speed_smooth hc hℰ).deriv]
  set a := Real.sqrt (2 * ℰ); have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  exact mul_pos (by positivity) (intervalIntegral.integral_pos (by linarith [Real.pi_pos])
    ((continuous_const.div (by fun_prop)
      fun θ ↦ (Real.sqrt_pos.mpr (by nlinarith [Real.sin_le_one θ])).ne').continuousOn)
    (fun θ _ ↦ div_nonneg zero_le_one (Real.sqrt_nonneg _))
    ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      div_pos one_pos (Real.sqrt_pos.mpr (by simp [sq_pos_of_pos hc]))⟩)

/-! ### Lemma 4: Asymptotic limits, monotonicity in energy and wave speed -/

/-- Value $T(0, c) = 2\pi c$ at zero energy (`lemma-4`). -/
theorem periodFunction_zero (c : ℝ) : periodFunction 0 c = 2 * Real.pi * c := by
  rw [periodFunction_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Small-energy limit $\lim_{\mathcal{E} \to 0^+} T(\mathcal{E}, c) = 2\pi c$ (`lemma-4`). -/
theorem tendsto_periodFunction_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ℰ ↦ periodFunction ℰ c) (nhdsWithin 0 (Ioi 0)) (nhds (2 * Real.pi * c)) := by
  have hmem : Ioo 0 (energyCrit c) ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
    Ioo_mem_nhdsGT (energyCrit_pos hc)
  have hdom := tendsto_intervalIntegral_of_dominated (a := -Real.pi / 2) (b := Real.pi / 2)
    (by linarith [Real.pi_pos])
    (F := fun ℰ θ ↦ Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ))
    (f := fun _ ↦ c) (l := nhdsWithin 0 (Ioi 0)) (bound := fun _ ↦ Real.sqrt (2 * c ^ 2))
    (Filter.Eventually.of_forall fun ℰ ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (by
      filter_upwards [hmem] with ℰ hℰ θ _
      have ha_lt := sqrt_two_mul_lt_half_sq hc hℰ.2
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.neg_one_le_sin θ, Real.sqrt_nonneg (2 * ℰ)]))
    intervalIntegrable_const
    (fun θ _ ↦ by
      have ht := ((by fun_prop : Continuous fun ℰ : ℝ ↦
        Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [show Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * 0) * Real.sin θ) = c by
        simp [Real.sqrt_sq hc.le]] at ht)
  refine (by convert hdom.const_mul 2 using 2; simp; ring :
    Tendsto (fun ℰ ↦ 2 * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.sin θ))
      (nhdsWithin 0 (Ioi 0)) (nhds (2 * Real.pi * c))).congr' ?_
  filter_upwards [hmem] with ℰ hℰ; exact (periodFunction_eq_trig_smooth hc hℰ.1.le hℰ.2.le).symm

private lemma integral_sqrt_one_sub_sin :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.sqrt (1 - Real.sin θ) = 2 * Real.sqrt 2 := by
  have hftc := integral_eq_sub_of_hasDerivAt_Icc (a := -Real.pi / 2) (b := Real.pi / 2)
    (f := fun θ ↦ 2 * Real.sqrt (1 + Real.sin θ)) (f' := fun θ ↦ Real.sqrt (1 - Real.sin θ))
    (by linarith [Real.pi_pos]) (by fun_prop)
    (fun θ hθ ↦ by
      have hcos := cos_pos_of_mem_Ioo_pi2 hθ; have := sin_sq_lt_one_of_cos_pos hcos
      have h1p : 0 < 1 + Real.sin θ := by nlinarith
      have hd0 : HasDerivAt (fun x : ℝ ↦ 1 + Real.sin x) (Real.cos θ) θ :=
        ((hasDerivAt_const θ (1 : ℝ)).add (Real.hasDerivAt_sin θ)).congr_deriv (by ring)
      refine (((Real.hasDerivAt_sqrt h1p.ne').comp θ hd0).const_mul 2).congr_deriv ?_
      have hprod_eq : Real.sqrt (1 - Real.sin θ) * Real.sqrt (1 + Real.sin θ) = Real.cos θ := by
        refine (sq_eq_sq₀ (by positivity) hcos.le).mp ?_
        rw [mul_pow, Real.sq_sqrt (by linarith [Real.sin_le_one θ]), Real.sq_sqrt h1p.le]
        linear_combination -Real.sin_sq_add_cos_sq θ
      field_simp [(Real.sqrt_pos.mpr h1p).ne']; linarith)
    ((by fun_prop : Continuous fun θ ↦ Real.sqrt (1 - Real.sin θ)).intervalIntegrable _ _)
  have hpi2 : -Real.pi / 2 = -(Real.pi / 2) := by ring
  rw [Real.sin_pi_div_two, hpi2, Real.sin_neg, Real.sin_pi_div_two, ← hpi2] at hftc
  norm_num at hftc; exact hftc

private lemma integral_id_div_sqrt_one_sub_sq :
    ∫ y in (0 : ℝ)..1, y / Real.sqrt (1 - y ^ 2) = 1 := by
  have hftc := integral_eq_sub_of_hasDerivAt_Icc (a := 0) (b := 1)
    (f := fun y ↦ -Real.sqrt (1 - y ^ 2)) (f' := fun y ↦ y / Real.sqrt (1 - y ^ 2))
    zero_lt_one (by fun_prop)
    (fun y hy ↦ by
      have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have hd0 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * y) y := by
        refine ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).pow 2)).congr_deriv ?_
        simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
      refine (((Real.hasDerivAt_sqrt h1y.ne').comp y hd0).neg).congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr h1y).ne'])
    (intervalIntegrable_one_div_sqrt_one_sub_sq.mono_fun'
      (by measurability : Measurable _).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
        rw [uIoc_of_le zero_le_one] at hy
        rw [Real.norm_of_nonneg (div_nonneg hy.1.le (Real.sqrt_nonneg _))]
        exact div_le_div_of_nonneg_right hy.2 (Real.sqrt_nonneg _)))
  norm_num at hftc; exact hftc

private lemma integral_one_div_sqrt_one_sub_sq :
    ∫ y in (0 : ℝ)..1, 1 / Real.sqrt (1 - y ^ 2) = Real.pi / 2 := by
  simpa using integral_eq_sub_of_hasDerivAt_Icc (a := 0) (b := 1)
    (f := Real.arcsin) (f' := fun y ↦ 1 / Real.sqrt (1 - y ^ 2))
    zero_lt_one Real.continuous_arcsin.continuousOn
    (fun y hy ↦ Real.hasDerivAt_arcsin (by linarith [hy.1]) (by linarith [hy.2]))
    intervalIntegrable_one_div_sqrt_one_sub_sq

/-- Critical-energy value $T(\mathcal{E}_c, c) = 4\sqrt{2} c$ (`lemma-4`). -/
theorem periodFunction_energyCrit {c : ℝ} (hc : 0 < c) :
    periodFunction (energyCrit c) c = 4 * Real.sqrt 2 * c := by
  rw [periodFunction_eq_trig_smooth hc (energyCrit_pos hc).le le_rfl, sqrt_two_mul_energyCrit]
  have hrew : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      Real.sqrt (c ^ 2 - 2 * (c ^ 2 / 2) * Real.sin θ)) =
      c * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.sqrt (1 - Real.sin θ) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ
    rw [show c ^ 2 - 2 * (c ^ 2 / 2) * Real.sin θ = c ^ 2 * (1 - Real.sin θ) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [hrew, integral_sqrt_one_sub_sin]; ring

private lemma tendsto_trig_period_crit {l : Filter ℝ} [l.IsCountablyGenerated]
    {E_fn c_fn : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hE_lim : Tendsto E_fn l (nhds (energyCrit c₀))) (hc_lim : Tendsto c_fn l (nhds c₀))
    (h_reg : ∀ᶠ x in l, 0 < c_fn x ∧ 0 ≤ E_fn x ∧ E_fn x ≤ energyCrit (c_fn x)) :
    Tendsto (fun x ↦ periodFunction (E_fn x) (c_fn x)) l (nhds (4 * Real.sqrt 2 * c₀)) := by
  have hc_ub : ∀ᶠ x in l, c_fn x < c₀ + 1 := hc_lim (Iio_mem_nhds (by linarith))
  have hdom := tendsto_intervalIntegral_of_dominated (a := -Real.pi / 2) (b := Real.pi / 2)
    (by linarith [Real.pi_pos])
    (F := fun x θ ↦ Real.sqrt (c_fn x ^ 2 - 2 * Real.sqrt (2 * E_fn x) * Real.sin θ))
    (f := fun θ ↦ Real.sqrt (c₀ ^ 2 - 2 * Real.sqrt (2 * energyCrit c₀) * Real.sin θ))
    (l := l) (bound := fun _ ↦ Real.sqrt (2 * (c₀ + 1) ^ 2))
    (Filter.Eventually.of_forall fun x ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (by
      filter_upwards [h_reg, hc_ub] with x hx hcub θ _
      have ha_le : Real.sqrt (2 * E_fn x) ≤ c_fn x ^ 2 / 2 := Real.sqrt_le_iff.mpr
        ⟨by positivity, by have h := hx.2.2; rw [energyCrit_def] at h; linarith⟩
      have hsq_le : c_fn x ^ 2 ≤ (c₀ + 1) ^ 2 := by nlinarith [hx.1, hcub]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.neg_one_le_sin θ, Real.sqrt_nonneg (2 * E_fn x)]))
    intervalIntegrable_const
    (fun θ _ ↦
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Real.sqrt (p.1 ^ 2 - 2 * Real.sqrt (2 * p.2) * Real.sin θ)).tendsto
          (c₀, energyCrit c₀)).comp (hc_lim.prodMk_nhds hE_lim))
  have hlim := hdom.const_mul 2
  rw [← periodFunction_eq_trig_smooth hc₀ (energyCrit_pos hc₀).le le_rfl,
    periodFunction_energyCrit hc₀] at hlim
  refine hlim.congr' ?_; filter_upwards [h_reg] with x hx
  exact (periodFunction_eq_trig_smooth hx.1 hx.2.1 hx.2.2).symm

private lemma tendsto_reg_period_crit {l : Filter ℝ} [l.IsCountablyGenerated]
    {E_fn c_fn : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hE_lim : Tendsto E_fn l (nhds (energyCrit c₀))) (hc_lim : Tendsto c_fn l (nhds c₀))
    (h_reg : ∀ᶠ x in l, 0 < c_fn x ∧ energyCrit (c_fn x) ≤ E_fn x) :
    Tendsto (fun x ↦ periodFunction (E_fn x) (c_fn x)) l (nhds (4 * Real.sqrt 2 * c₀)) := by
  have hdom := tendsto_intervalIntegral_of_dominated (a := 0) (b := 1) zero_le_one
    (F := fun x y ↦ y ^ 2 / (Real.sqrt (1 - y ^ 2) *
      Real.sqrt (y ^ 2 + (2 * Real.sqrt (2 * E_fn x) - c_fn x ^ 2) /
        (2 * Real.sqrt (2 * E_fn x) + c_fn x ^ 2))))
    (f := fun y ↦ y / Real.sqrt (1 - y ^ 2)) (l := l)
    (bound := fun y ↦ 1 / Real.sqrt (1 - y ^ 2))
    (Filter.Eventually.of_forall fun x ↦ (by measurability : Measurable _).aestronglyMeasurable)
    (by
      filter_upwards [h_reg] with x hx y hy
      have hle_sqrt : c_fn x ^ 2 / 2 ≤ Real.sqrt (2 * E_fn x) :=
        Real.le_sqrt_of_sq_le (by have h := hx.2; rw [energyCrit_def] at h; linarith)
      rw [abs_of_nonneg (by positivity)]
      exact y_sq_div_sqrt_le_one_div hy (div_nonneg (by linarith) (by positivity)))
    intervalIntegrable_one_div_sqrt_one_sub_sq
    (fun y hy ↦ by
      have ha₀ := sqrt_two_mul_energyCrit c₀
      have hden0 : 0 < 2 * Real.sqrt (2 * energyCrit c₀) + c₀ ^ 2 := by positivity
      have hδ₀ : (2 * Real.sqrt (2 * energyCrit c₀) - c₀ ^ 2) /
          (2 * Real.sqrt (2 * energyCrit c₀) + c₀ ^ 2) = 0 := by rw [ha₀]; ring
      have hquot := ((tendsto_const_nhds (x := y ^ 2)).add
        ((((hE_lim.const_mul 2).sqrt.const_mul 2).sub (hc_lim.pow 2)).div
          (((hE_lim.const_mul 2).sqrt.const_mul 2).add (hc_lim.pow 2)) hden0.ne')).sqrt
      rw [show Real.sqrt (y ^ 2 + (2 * Real.sqrt (2 * energyCrit c₀) - c₀ ^ 2) /
          (2 * Real.sqrt (2 * energyCrit c₀) + c₀ ^ 2)) = y by
        rw [hδ₀, add_zero, Real.sqrt_sq hy.1.le]] at hquot
      have hne0 : Real.sqrt (1 - y ^ 2) * y ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])).ne' hy.1.ne'
      convert (tendsto_const_nhds (x := y ^ 2)).div
        ((tendsto_const_nhds (x := Real.sqrt (1 - y ^ 2))).mul hquot) hne0 using 2
      field_simp [hy.1.ne'])
  have hfront : Tendsto (fun x ↦ 4 * Real.sqrt (c_fn x ^ 2 + 2 * Real.sqrt (2 * E_fn x)))
      l (nhds (4 * Real.sqrt 2 * c₀)) := by
    rw [← show 4 * Real.sqrt (c₀ ^ 2 + 2 * Real.sqrt (2 * energyCrit c₀)) =
        4 * Real.sqrt 2 * c₀ by
      rw [sqrt_two_mul_energyCrit, show c₀ ^ 2 + 2 * (c₀ ^ 2 / 2) = 2 * c₀ ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq hc₀.le]; ring]
    exact (continuousAt_const.mul (((continuousAt_fst.pow 2).add
      (continuousAt_const.mul ((continuousAt_const.mul continuousAt_snd).sqrt))).sqrt)).tendsto.comp
      (hc_lim.prodMk_nhds hE_lim)
  have hprod := hfront.mul hdom; rw [integral_id_div_sqrt_one_sub_sq, mul_one] at hprod
  refine hprod.congr' ?_; filter_upwards [h_reg] with x hx
  exact (periodFunction_eq_reg_sing hx.1 hx.2).symm

/-- Critical-energy limit $\lim_{\mathcal{E} \to \mathcal{E}_c} T(\mathcal{E}, c) = 4\sqrt{2} c$
(`lemma-4`). -/ theorem tendsto_periodFunction_energyCrit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ℰ ↦ periodFunction ℰ c) (nhdsWithin (energyCrit c) (Ioi 0))
      (nhds (4 * Real.sqrt 2 * c)) := by
  have hleft := tendsto_trig_period_crit hc (tendsto_id.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds (by
      filter_upwards [Ioc_mem_nhdsLE (energyCrit_pos hc)] with ℰ hℰ; exact ⟨hc, hℰ.1.le, hℰ.2⟩)
  have hright := tendsto_reg_period_crit hc (tendsto_id.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds (by
      filter_upwards [self_mem_nhdsWithin (s := Ici (energyCrit c))] with ℰ hℰ; exact ⟨hc, hℰ⟩)
  have hcont_crit : ContinuousAt (fun ℰ ↦ periodFunction ℰ c) (energyCrit c) := by
    rw [continuousAt_iff_continuous_left'_right']
    dsimp only [ContinuousWithinAt]; rw [periodFunction_energyCrit hc]
    exact ⟨hleft.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self),
      hright.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)⟩
  have ht := hcont_crit.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [periodFunction_energyCrit hc] at ht

/-- Large-energy divergence $\lim_{\mathcal{E} \to +\infty} T(\mathcal{E}, c) = +\infty$
(`lemma-4`). -/ theorem tendsto_periodFunction_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ℰ ↦ periodFunction ℰ c) atTop atTop := by
  refine tendsto_atTop_mono' atTop (by
    filter_upwards [eventually_ge_atTop (energyCrit c)] with ℰ hℰ
    rw [periodFunction_eq_reg_sing hc hℰ]
    set a := Real.sqrt (2 * ℰ); have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    set δ := (2 * a - c ^ 2) / (2 * a + c ^ 2)
    have hle_sqrt : c ^ 2 / 2 ≤ a :=
      Real.le_sqrt_of_sq_le (by rw [energyCrit_def] at hℰ; linarith)
    have hδ_nn : 0 ≤ δ := div_nonneg (by linarith) (by positivity)
    have hδ_le : δ ≤ 1 := by
      dsimp only [δ]; rw [div_le_one (by positivity)]; linarith [sq_pos_of_pos hc]
    refine mul_le_mul_of_nonneg_left (by
      rw [show (1 : ℝ) / (3 * Real.sqrt 2) = ∫ y in (0 : ℝ)..1, y ^ 2 / Real.sqrt 2 by
          rw [intervalIntegral.integral_div, integral_pow]; norm_num; ring,
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_mono_ae_restrict ((by fun_prop : Continuous _).integrableOn_Ioc)
        (intervalIntegrable_y_sq_div_sqrt hδ_nn).1 ?_
      filter_upwards [ae_mem_Ioo_of_Ioc] with y hy
      have h1y_le : Real.sqrt (1 - y ^ 2) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg y]⟩
      have hyd_le : Real.sqrt (y ^ 2 + δ) ≤ Real.sqrt 2 :=
        Real.sqrt_le_sqrt (by nlinarith [hy.1, hy.2])
      exact div_le_div_of_nonneg_left (sq_nonneg y)
        (mul_pos (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2]))
          (Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hy.1])))
        (by nlinarith [Real.sqrt_nonneg (1 - y ^ 2), Real.sqrt_nonneg (y ^ 2 + δ)]))
      (by positivity) :
    ∀ᶠ ℰ in atTop,
      4 * Real.sqrt (c ^ 2 + 2 * Real.sqrt (2 * ℰ)) * (1 / (3 * Real.sqrt 2)) ≤
        periodFunction ℰ c) ?_
  have h1 : Tendsto (fun ℰ : ℝ ↦ c ^ 2 + 2 * Real.sqrt (2 * ℰ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop (c ^ 2) ((Real.tendsto_sqrt_atTop.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2))
  exact ((Real.tendsto_sqrt_atTop.comp h1).const_mul_atTop
    (by norm_num : (0 : ℝ) < 4)).atTop_mul_const (by positivity : 0 < 1 / (3 * Real.sqrt 2))

private lemma hasDerivAt_four_sqrt_mul_regIntegral {U δ δ' : ℝ → ℝ} {x₀ u' U₁ d₁ M_d : ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝 x₀) (hU₁ : 0 < U₁) (hd₁ : 0 < d₁)
    (hU_lb : ∀ x ∈ s, U₁ ≤ U x) (hδ_lb : ∀ x ∈ s, d₁ ≤ δ x) (hδ'_ub : ∀ x ∈ s, |δ' x| ≤ M_d)
    (hU_deriv : HasDerivAt U u' x₀) (hδ_deriv : ∀ x ∈ s, HasDerivAt δ (δ' x) x) :
    HasDerivAt (fun x ↦ 4 * Real.sqrt (U x) *
        ∫ y in (0 : ℝ)..1, y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ x)))
      ((2 * u' / Real.sqrt (U x₀)) *
          (∫ y in (0 : ℝ)..1, y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ x₀))) -
        (2 * Real.sqrt (U x₀) * δ' x₀) *
          ∫ y in (0 : ℝ)..1, y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ x₀) ^ 3))
      x₀ := by
  have hx₀ : x₀ ∈ s := mem_of_mem_nhds hs; have hUx₀_pos : 0 < U x₀ := hU₁.trans_le (hU_lb x₀ hx₀)
  have hδx₀_pos : 0 < δ x₀ := hd₁.trans_le (hδ_lb x₀ hx₀)
  have hM_nn : 0 ≤ M_d := (abs_nonneg (δ' x₀)).trans (hδ'_ub x₀ hx₀)
  set g : ℝ → ℝ → ℝ := fun x y ↦ y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ x))
  set g' : ℝ → ℝ → ℝ := fun x y ↦
    -(δ' x / 2) * (y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ x) ^ 3))
  set C_bd := (M_d / 2) / Real.sqrt d₁ ^ 3
  have hdom := hasDerivAt_intervalIntegral_of_dominated (a := 0) (b := 1) (x₀ := x₀) zero_le_one
    (F := g) (F' := g') (s := s) hs (bound := fun y ↦ C_bd * (1 / Real.sqrt (1 - y ^ 2)))
    (Filter.Eventually.of_forall fun _ ↦
      (by dsimp only [g]; measurability : Measurable (g _)).aestronglyMeasurable)
    (intervalIntegrable_y_sq_div_sqrt hδx₀_pos.le)
    ((by dsimp only [g']; measurability : Measurable (g' x₀)).aestronglyMeasurable)
    (fun y hy x hx ↦ by
      have hyd_ge : d₁ ≤ y ^ 2 + δ x := by nlinarith [sq_pos_of_pos hy.1, hδ_lb x hx]
      have h1y_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
      have hyd_pos : 0 < Real.sqrt (y ^ 2 + δ x) := Real.sqrt_pos.mpr (by linarith)
      dsimp only [g']; rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (div_nonneg (sq_nonneg y) (mul_nonneg h1y_pos.le (pow_nonneg hyd_pos.le 3)))]
      exact (mul_le_mul (div_le_div_of_nonneg_right (hδ'_ub x hx) (by norm_num))
        (div_le_div₀ zero_le_one (by nlinarith [hy.1, hy.2]) (by positivity)
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hyd_ge) 3) h1y_pos.le))
        (by positivity) (by positivity)).trans_eq (by dsimp only [C_bd]; ring))
    (intervalIntegrable_one_div_sqrt_one_sub_sq.const_mul C_bd)
    (fun y hy x hx ↦ hasDerivAt_y_sq_div_sqrt_add hy (hd₁.trans_le (hδ_lb x hx)) (hδ_deriv x hx))
  have hfront_deriv : HasDerivAt (fun x ↦ 4 * Real.sqrt (U x)) (2 * u' / Real.sqrt (U x₀)) x₀ := by
    refine (((Real.hasDerivAt_sqrt hUx₀_pos.ne').comp x₀ hU_deriv).const_mul 4).congr_deriv ?_
    field_simp [(Real.sqrt_pos.mpr hUx₀_pos).ne']; ring
  refine (hfront_deriv.mul hdom).congr_deriv ?_
  rw [show ∫ t in (0 : ℝ)..1, g' x₀ t = -(δ' x₀ / 2) * ∫ y in (0 : ℝ)..1,
        y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ x₀) ^ 3) from
    intervalIntegral.integral_const_mul _ _]
  dsimp only [g]; ring

private lemma integral_pos_of_nonneg_Ioo_of_continuousOn_mid {f : ℝ → ℝ}
    (hint : IntervalIntegrable f volume 0 1) (hnn : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ f y)
    (hcont : ContinuousOn f (Icc (1 / 4 : ℝ) (3 / 4))) (hmid : 0 < f (1 / 2)) :
    0 < ∫ y in (0 : ℝ)..1, f y := by
  have h14 : IntervalIntegrable f volume (1 / 4) 1 :=
    hint.mono_set (uIcc_subset_uIcc_right (by norm_num : (1 / 4 : ℝ) ∈ uIcc 0 1))
  have h1 : (∫ y in (0 : ℝ)..1, f y) =
      ((∫ y in (0 : ℝ)..(1 / 4), f y) + ∫ y in (1 / 4 : ℝ)..(3 / 4), f y) +
        ∫ y in (3 / 4 : ℝ)..1, f y := by
    rw [(intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left (by norm_num : (1 / 4 : ℝ) ∈ uIcc 0 1))) h14).symm,
      (intervalIntegral.integral_add_adjacent_intervals
      (h14.mono_set (uIcc_subset_uIcc_left (by norm_num : (3 / 4 : ℝ) ∈ uIcc (1 / 4) 1)))
      (h14.mono_set (uIcc_subset_uIcc_right (by norm_num : (3 / 4 : ℝ) ∈ uIcc (1 / 4) 1)))).symm]
    ring
  have hleft : 0 ≤ ∫ y in (0 : ℝ)..(1 / 4), f y := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_nonneg_of_ae_restrict
      (ae_mem_Ioo_of_Ioc.mono fun y hy ↦ hnn y ⟨hy.1, by linarith [hy.2]⟩)
  have hright : 0 ≤ ∫ y in (3 / 4 : ℝ)..1, f y := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_nonneg_of_ae_restrict
      (ae_mem_Ioo_of_Ioc.mono fun y hy ↦ hnn y ⟨by linarith [hy.1], hy.2⟩)
  have hcenter : 0 < ∫ y in (1 / 4 : ℝ)..(3 / 4), f y :=
    intervalIntegral.integral_pos (by norm_num) hcont
      (fun y hy ↦ hnn y ⟨by linarith [hy.1], by linarith [hy.2]⟩) ⟨1 / 2, by norm_num, hmid⟩
  linarith only [h1, hleft, hright, hcenter]

/-- Derivative of $T(\mathcal{E}, c)$ with respect to $\mathcal{E}$ on $(\mathcal{E}_c, \infty)$
(`lemma-4`). -/
theorem hasDerivAt_periodFunction_energy_sing {c ℰ : ℝ} (hc : 0 < c) (hℰ : energyCrit c < ℰ) :
    HasDerivAt (fun E ↦ periodFunction E c)
      ((4 / (Real.sqrt (c ^ 2 + 2 * Real.sqrt (2 * ℰ)) * Real.sqrt (2 * ℰ))) * ∫ y in (0 : ℝ)..1,
          (y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + (2 * Real.sqrt (2 * ℰ) - c ^ 2) /
              (2 * Real.sqrt (2 * ℰ) + c ^ 2)))) *
            (((c ^ 2 + 2 * Real.sqrt (2 * ℰ)) * (1 + y ^ 2) - 4 * c ^ 2) /
              ((c ^ 2 + 2 * Real.sqrt (2 * ℰ)) * (1 + y ^ 2) - 2 * c ^ 2))) ℰ := by
  have hℰ_pos : 0 < ℰ := (energyCrit_pos hc).trans hℰ
  set E₁ := (energyCrit c + ℰ) / 2; set E₂ := ℰ + 1
  have hs_mem : Ioo E₁ E₂ ∈ 𝓝 ℰ := by
    dsimp only [E₁, E₂]; exact Ioo_mem_nhds (by linarith) (by linarith)
  have hE₁_gt : energyCrit c < E₁ := by dsimp only [E₁]; linarith
  have hE₁_pos : 0 < E₁ := (energyCrit_pos hc).trans hE₁_gt
  set A : ℝ → ℝ := fun E ↦ c ^ 2 + 2 * Real.sqrt (2 * E)
  set δ : ℝ → ℝ := fun E ↦ (2 * Real.sqrt (2 * E) - c ^ 2) / (2 * Real.sqrt (2 * E) + c ^ 2)
  set δ' : ℝ → ℝ := fun E ↦ 4 * c ^ 2 / (Real.sqrt (2 * E) * A E ^ 2)
  have hA_gt : ∀ E : ℝ, energyCrit c < E → 2 * c ^ 2 < A E := fun E hE ↦ by
    have hlt : c ^ 2 / 2 < Real.sqrt (2 * E) := by
      refine Real.lt_sqrt_of_sq_lt ?_; rw [energyCrit_def] at hE; linarith
    dsimp only [A]; linarith
  have hδ_pos : ∀ E : ℝ, energyCrit c < E → 0 < δ E := fun E hE ↦ by
    have hA := hA_gt E hE; dsimp only [δ, A] at hA ⊢; exact div_pos (by linarith) (by positivity)
  have hA_deriv : ∀ E : ℝ, 0 < E → HasDerivAt A (2 / Real.sqrt (2 * E)) E := fun E hE ↦ by
    refine ((hasDerivAt_const E (c ^ 2)).add
      ((hasDerivAt_two_mul_sqrt hE).const_mul 2)).congr_deriv ?_; ring
  have hδ_eq : ∀ E : ℝ, δ E = 1 - 2 * c ^ 2 / A E := fun E ↦ by
    dsimp only [δ, A]; field_simp [(by positivity : 2 * Real.sqrt (2 * E) + c ^ 2 ≠ 0)]; ring
  have hδ_deriv : ∀ E : ℝ, 0 < E → HasDerivAt δ (δ' E) E := fun E hE ↦ by
    have hA_pos : 0 < A E := by dsimp only [A]; positivity
    refine (((hasDerivAt_const E (1 : ℝ)).sub ((hasDerivAt_const E (2 * c ^ 2)).div
      (hA_deriv E hE) hA_pos.ne')).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Pi.sub_apply, Pi.div_apply]; exact hδ_eq x)).congr_deriv ?_
    dsimp only [δ']
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * E)).ne', hA_pos.ne']; ring
  have hA₁_pos : 0 < A E₁ := by dsimp only [A]; positivity
  have hraw := hasDerivAt_four_sqrt_mul_regIntegral hs_mem hA₁_pos (hδ_pos E₁ hE₁_gt)
    (fun E hE ↦ by dsimp only [A]; gcongr; exact hE.1.le)
    (fun E hE ↦ by
      rw [hδ_eq E₁, hδ_eq E]; have hA_le : A E₁ ≤ A E := by dsimp only [A]; gcongr; exact hE.1.le
      linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * c ^ 2) hA₁_pos hA_le])
    (fun E hE ↦ by
      have hE_pos : 0 < E := hE₁_pos.trans hE.1
      have hA_pos : 0 < A E := by dsimp only [A]; positivity
      have hA_le : A E₁ ≤ A E := by dsimp only [A]; gcongr; exact hE.1.le
      have hdenE : 0 < Real.sqrt (2 * E) * A E ^ 2 :=
        mul_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_pos hA_pos)
      have hden1 : 0 < Real.sqrt (2 * E₁) * A E₁ ^ 2 :=
        mul_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_pos hA₁_pos)
      dsimp only [δ']; rw [abs_of_pos (div_pos (by positivity) hdenE)]
      exact div_le_div_of_nonneg_left (by positivity) hden1
        (mul_le_mul (Real.sqrt_le_sqrt (by linarith [hE.1]))
          (pow_le_pow_left₀ hA₁_pos.le hA_le 2) (sq_nonneg _) (Real.sqrt_nonneg _)))
    (hA_deriv ℰ ((energyCrit_pos hc).trans hℰ)) (fun E hE ↦ hδ_deriv E (hE₁_pos.trans hE.1))
  have hcongr : (fun E ↦ periodFunction E c) =ᶠ[𝓝 ℰ] (fun E ↦ 4 * Real.sqrt (A E) *
        ∫ y in (0 : ℝ)..1, y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ E))) := by
    filter_upwards [hs_mem] with E hE; exact periodFunction_eq_reg_sing hc (hE₁_gt.trans hE.1).le
  refine (hraw.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hAℰ_pos : 0 < A ℰ := by dsimp only [A]; positivity
  rw [← intervalIntegral.integral_const_mul (2 * (2 / Real.sqrt (2 * ℰ)) / Real.sqrt (A ℰ)),
    ← intervalIntegral.integral_const_mul (2 * Real.sqrt (A ℰ) * δ' ℰ),
    ← intervalIntegral.integral_sub
      ((intervalIntegrable_y_sq_div_sqrt (hδ_pos ℰ hℰ).le).const_mul _)
      ((intervalIntegrable_y_sq_div_sqrt_cube (hδ_pos ℰ hℰ)).const_mul _),
    ← intervalIntegral.integral_const_mul]
  congr 1; ext y; have hd_pos : 0 < δ ℰ := hδ_pos ℰ hℰ
  have hAd_rel0 : A ℰ * (y ^ 2 + δ ℰ) = A ℰ * (1 + y ^ 2) - 2 * c ^ 2 := by
    rw [hδ_eq ℰ]; field_simp [hAℰ_pos.ne']; ring
  dsimp only [δ', A, δ] at hd_pos hAd_rel0 ⊢
  generalize (2 * Real.sqrt (2 * ℰ) - c ^ 2) / (2 * Real.sqrt (2 * ℰ) + c ^ 2) = d
    at hd_pos hAd_rel0 ⊢
  rcases eq_or_lt_of_le (sq_nonneg y) with hy0 | hy_pos
  · simp [sq_eq_zero_iff.mp hy0.symm]
  · by_cases h1y : Real.sqrt (1 - y ^ 2) = 0
    · simp [h1y]
    · have hyd_pos : 0 < y ^ 2 + d := by linarith [sq_nonneg y]
      have hA_ne : c ^ 2 + 2 * Real.sqrt (2 * ℰ) ≠ 0 := by positivity
      have hden2 : (c ^ 2 + 2 * Real.sqrt (2 * ℰ)) * (1 + y ^ 2) - 2 * c ^ 2 ≠ 0 := by
        rw [← hAd_rel0]; exact mul_ne_zero (by positivity) hyd_pos.ne'
      have h_inner : 1 - 2 * c ^ 2 / ((c ^ 2 + 2 * Real.sqrt (2 * ℰ)) * (y ^ 2 + d)) =
          ((c ^ 2 + 2 * Real.sqrt (2 * ℰ)) * (1 + y ^ 2) - 4 * c ^ 2) /
            ((c ^ 2 + 2 * Real.sqrt (2 * ℰ)) * (1 + y ^ 2) - 2 * c ^ 2) := by
        rw [one_sub_div (mul_ne_zero hA_ne hyd_pos.ne'),
          div_eq_div_iff (mul_ne_zero hA_ne hyd_pos.ne') hden2, hAd_rel0]; ring
      rw [show Real.sqrt (y ^ 2 + d) ^ 3 =
          Real.sqrt (y ^ 2 + d) * Real.sqrt (y ^ 2 + d) ^ 2 by ring,
        Real.sq_sqrt hyd_pos.le, ← h_inner]
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < c ^ 2 + 2 * Real.sqrt (2 * ℰ))).ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < 2 * ℰ)).ne', h1y,
        (Real.sqrt_pos.mpr hyd_pos).ne', hA_ne, hyd_pos.ne']
      rw [Real.sq_sqrt (by positivity : 0 ≤ c ^ 2 + 2 * Real.sqrt (2 * ℰ))]; ring

/-- Differentiability of $E \mapsto T(E, c)$ on $(\mathcal{E}_c, \infty)$. -/
theorem differentiableAt_periodFunction_energy_sing {c ℰ : ℝ} (hc : 0 < c)
    (hℰ : energyCrit c < ℰ) : DifferentiableAt ℝ (fun E ↦ periodFunction E c) ℰ :=
  (hasDerivAt_periodFunction_energy_sing hc hℰ).differentiableAt

private noncomputable def singEnergyDerivIntegrand (c A δ y : ℝ) : ℝ :=
  (y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ))) *
    ((A * (1 + y ^ 2) - 4 * c ^ 2) / (A * (1 + y ^ 2) - 2 * c ^ 2))

private lemma intervalIntegrable_singEnergyDerivIntegrand {c A δ : ℝ}
    (hc : 0 < c) (hA : 2 * c ^ 2 < A) (hδ : 0 ≤ δ) :
    IntervalIntegrable (singEnergyDerivIntegrand c A δ) volume 0 1 := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc; have hA_pos : 0 < A := by linarith
  refine (intervalIntegrable_one_div_sqrt_one_sub_sq.const_mul
    ((2 * A + 4 * c ^ 2) / (A - 2 * c ^ 2))).mono_fun'
    (by unfold singEnergyDerivIntegrand; measurability :
      Measurable (singEnergyDerivIntegrand c A δ)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
  rw [uIoc_of_le zero_le_one] at hy; rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · simp [singEnergyDerivIntegrand]
  · have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
    have hden_pos_y : 0 < A * (1 + y ^ 2) - 2 * c ^ 2 := by nlinarith [sq_nonneg y]
    have hAy_le : A * y ^ 2 ≤ A := by nlinarith
    have h_expand : A * (1 + y ^ 2) = A + A * y ^ 2 := by ring
    have hnum_abs : |A * (1 + y ^ 2) - 4 * c ^ 2| ≤ 2 * A + 4 * c ^ 2 := by
      rw [abs_le]; constructor <;>
        linarith [h_expand, hAy_le, hc2, show 0 ≤ A * y ^ 2 by positivity]
    unfold singEnergyDerivIntegrand
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg y) (by positivity)),
      abs_div, abs_of_pos hden_pos_y]
    calc _ ≤ (1 / Real.sqrt (1 - y ^ 2)) * ((2 * A + 4 * c ^ 2) / (A - 2 * c ^ 2)) :=
          mul_le_mul (y_sq_div_sqrt_le_one_div ⟨hy.1, hlt⟩ hδ)
            (div_le_div₀ (by linarith) hnum_abs (by linarith) (by nlinarith [sq_nonneg y]))
            (div_nonneg (abs_nonneg _) hden_pos_y.le) (by positivity)
      _ = ((2 * A + 4 * c ^ 2) / (A - 2 * c ^ 2)) * (1 / Real.sqrt (1 - y ^ 2)) := by ring

private lemma neg_near_crit_integral_neg {c α A δ : ℝ} (hc : 0 < c)
    (hα_pos : 0 < α) (hα_le2 : α ≤ 7 * c ^ 2 / 6912)
    (hA_gt : 2 * c ^ 2 < A) (hA_lt : A < 2 * c ^ 2 + α) (hδ_pos : 0 < δ) (hδ_lt_1 : δ < 1) :
    ∫ y in (0 : ℝ)..1, singEnergyDerivIntegrand c A δ y < 0 := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc; have hA_le_52 : A ≤ 5 / 2 * c ^ 2 := by linarith
  have hI_int := intervalIntegrable_singEnergyDerivIntegrand hc hA_gt hδ_pos.le
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := 0) (b := 1 / 2) (c := 1)
    (hI_int.mono_set (uIcc_subset_uIcc_left (by norm_num : (1 / 2 : ℝ) ∈ uIcc 0 1)))
    (hI_int.mono_set (uIcc_subset_uIcc_right (by norm_num : (1 / 2 : ℝ) ∈ uIcc 0 1)))).symm
  have hleft_int : ∫ y in (0 : ℝ)..(1 / 2), singEnergyDerivIntegrand c A δ y ≤
      -(7 / (216 * Real.sqrt 2)) := by
    rw [show -(7 / (216 * Real.sqrt 2)) =
        ∫ y in (0 : ℝ)..(1 / 2), -(7 / (9 * Real.sqrt 2)) * y ^ 2 by
      rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hI_int.mono_set (uIcc_subset_uIcc_left (by norm_num : (1 / 2 : ℝ) ∈ uIcc 0 1)))
      ((by fun_prop : Continuous fun y : ℝ ↦
        -(7 / (9 * Real.sqrt 2)) * y ^ 2).intervalIntegrable _ _) fun y hy ↦ ?_
    rcases eq_or_lt_of_le hy.1 with hy0 | hy_pos
    · rw [← hy0]; simp [singEnergyDerivIntegrand]
    · have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2]
      have h1y_le : Real.sqrt (1 - y ^ 2) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg y]⟩
      have hyd_le : Real.sqrt (y ^ 2 + δ) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by nlinarith)
      have hden_pos : 0 < A * (1 + y ^ 2) - 2 * c ^ 2 := by nlinarith [sq_nonneg y]
      have hquot_le : (A * (1 + y ^ 2) - 4 * c ^ 2) / (A * (1 + y ^ 2) - 2 * c ^ 2) ≤ -(7 / 9) := by
        rw [div_le_iff₀ hden_pos]; nlinarith
      have hfront_ge : y ^ 2 / Real.sqrt 2 ≤
          y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ)) :=
        div_le_div_of_nonneg_left (sq_nonneg y)
          (mul_pos (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2]))
            (Real.sqrt_pos.mpr (by positivity)))
          (by nlinarith [Real.sqrt_nonneg (1 - y ^ 2), Real.sqrt_nonneg (y ^ 2 + δ)])
      unfold singEnergyDerivIntegrand
      calc _ ≤ (y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ))) * (-(7 / 9)) :=
            mul_le_mul_of_nonneg_left hquot_le (by positivity)
        _ ≤ (y ^ 2 / Real.sqrt 2) * (-(7 / 9)) := mul_le_mul_of_nonpos_right hfront_ge (by norm_num)
        _ = -(7 / (9 * Real.sqrt 2)) * y ^ 2 := by ring
  have hright_int : ∫ y in (1 / 2 : ℝ)..1, singEnergyDerivIntegrand c A δ y ≤ 16 * α / c ^ 2 := by
    have hdom1 : IntervalIntegrable (fun y : ℝ ↦ 1 / Real.sqrt (1 - y ^ 2)) volume (1 / 2) 1 :=
      intervalIntegrable_one_div_sqrt_one_sub_sq.mono_set
        (uIcc_subset_uIcc_right (by norm_num : (1 / 2 : ℝ) ∈ uIcc 0 1))
    have hle_pt : ∫ y in (1 / 2 : ℝ)..1, singEnergyDerivIntegrand c A δ y ≤
        ∫ y in (1 / 2 : ℝ)..1, (8 * α / c ^ 2) * (1 / Real.sqrt (1 - y ^ 2)) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hI_int.mono_set (uIcc_subset_uIcc_right (by norm_num : (1 / 2 : ℝ) ∈ uIcc 0 1)))
        (hdom1.const_mul _) fun y hy ↦ ?_
      rcases eq_or_lt_of_le hy.2 with hy1 | hlt
      · rw [hy1]; simp [singEnergyDerivIntegrand]
      · have hy2_ge : 1 / 4 ≤ y ^ 2 := by nlinarith [hy.1]
        have hy2_le : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
        have h1y_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hy.1, hlt])
        have hyd_ge : 1 / 2 ≤ Real.sqrt (y ^ 2 + δ) := Real.le_sqrt_of_sq_le (by linarith)
        have hnum_le : A * (1 + y ^ 2) - 4 * c ^ 2 ≤ 2 * α := by nlinarith
        have hden_ge : 1 / 2 * c ^ 2 ≤ A * (1 + y ^ 2) - 2 * c ^ 2 := by nlinarith
        unfold singEnergyDerivIntegrand
        rcases le_total (A * (1 + y ^ 2) - 4 * c ^ 2) 0 with hnum_le0 | hnum_ge0
        · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (div_nonpos_of_nonpos_of_nonneg hnum_le0 (by linarith))).trans (by positivity)
        · have h1 : y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ)) ≤
              2 / Real.sqrt (1 - y ^ 2) :=
            (div_le_div₀ zero_le_one hy2_le (by positivity)
              (mul_le_mul_of_nonneg_left hyd_ge h1y_pos.le)).trans_eq (by ring)
          have h2 : (A * (1 + y ^ 2) - 4 * c ^ 2) / (A * (1 + y ^ 2) - 2 * c ^ 2) ≤
              4 * α / c ^ 2 := by rw [div_le_div_iff₀ (by linarith) hc2]; nlinarith
          exact (mul_le_mul h1 h2 (div_nonneg hnum_ge0 (by linarith)) (by positivity)).trans_eq
            (by ring)
    have hint_arcsin : ∫ y in (1 / 2 : ℝ)..1, 1 / Real.sqrt (1 - y ^ 2) ≤ 2 := by
      have h_split := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := 0) (b := 1 / 2) (c := 1)
        (intervalIntegrable_one_div_sqrt_one_sub_sq.mono_set
          (uIcc_subset_uIcc_left (by norm_num : (1 / 2 : ℝ) ∈ uIcc 0 1))) hdom1
      have h_nn : 0 ≤ ∫ y in (0 : ℝ)..(1 / 2), 1 / Real.sqrt (1 - y ^ 2) :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
      have h_eval := integral_one_div_sqrt_one_sub_sq; have hpi := Real.pi_le_four
      linarith only [h_split, h_nn, h_eval, hpi]
    rw [intervalIntegral.integral_const_mul] at hle_pt
    exact hle_pt.trans ((mul_le_mul_of_nonneg_left hint_arcsin (by positivity)).trans_eq (by ring))
  have hsq2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hbound_r : 16 * α / c ^ 2 ≤ 7 / 432 := by rw [div_le_iff₀ hc2]; linarith only [hα_le2]
  have hbound_l : 7 / 432 < 7 / (216 * Real.sqrt 2) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hsq2_lt]
  linarith only [hsplit, hleft_int, hright_int, hbound_r, hbound_l]

/-- Strict decrease $\partial_{\mathcal{E}} T(\mathcal{E}, c) < 0$ on $(0, \mathcal{E}_*)$ for some
$\mathcal{E}_* > \mathcal{E}_c$ (`period-decreasing`). -/
theorem periodFunction_deriv_energy_neg_near_crit {c : ℝ} (hc : 0 < c) : ∃ ℰ_star > energyCrit c,
      StrictAntiOn (fun E ↦ periodFunction E c) (Ioo 0 ℰ_star) ∧
        ∀ E ∈ Ioo 0 (energyCrit c) ∪ Ioo (energyCrit c) ℰ_star,
          deriv (fun E' ↦ periodFunction E' c) E < 0 := by
  set α : ℝ := min (c ^ 2 / 2) (7 * c ^ 2 / 6912)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le2 : α ≤ 7 * c ^ 2 / 6912 := min_le_right _ _
  set ℰ_star : ℝ := ((c ^ 2 + α) / 2) ^ 2 / 2
  have hℰ_star_gt : energyCrit c < ℰ_star := by
    rw [energyCrit_def]; dsimp only [ℰ_star]; nlinarith [sq_pos_of_pos hc]
  have hderiv_neg_sing : ∀ E ∈ Ioo (energyCrit c) ℰ_star,
      deriv (fun E' ↦ periodFunction E' c) E < 0 := fun E hE ↦ by
    rw [(hasDerivAt_periodFunction_energy_sing hc hE.1).deriv]
    have hE_pos : 0 < E := (energyCrit_pos hc).trans hE.1
    have hlt1 : c ^ 2 / 2 < Real.sqrt (2 * E) :=
      Real.lt_sqrt_of_sq_lt (by have h1 := hE.1; rw [energyCrit_def] at h1; linarith)
    have hlt2 : Real.sqrt (2 * E) < (c ^ 2 + α) / 2 := by
      rw [Real.sqrt_lt' (by positivity)]; dsimp only [ℰ_star] at hE; linarith [hE.2]
    exact mul_neg_of_pos_of_neg (by positivity) (neg_near_crit_integral_neg hc hα_pos hα_le2
      (by linarith) (by linarith) (div_pos (by linarith) (by positivity))
      (by rw [div_lt_one (by positivity)]; linarith [sq_pos_of_pos hc]))
  have hcont_crit : ContinuousAt (fun E ↦ periodFunction E c) (energyCrit c) := by
    have hlim := tendsto_periodFunction_energyCrit hc
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds (energyCrit_pos hc)),
      ← periodFunction_energyCrit hc] at hlim
  refine ⟨ℰ_star, hℰ_star_gt,
    strictAntiOn_Ioo_union_point (energyCrit_pos hc) hℰ_star_gt
      (strictAntiOn_of_deriv_neg (convex_Ioo 0 (energyCrit c))
        (fun E hE ↦ (hasDerivAt_periodFunction_energy_smooth hc
          (by simpa [interior_Ioo] using hE)).differentiableAt.continuousAt.continuousWithinAt)
        (fun E hE ↦ periodFunction_deriv_energy_neg_smooth hc (by simpa [interior_Ioo] using hE)))
      (strictAntiOn_of_deriv_neg (convex_Ioo (energyCrit c) ℰ_star)
        (fun E hE ↦ (differentiableAt_periodFunction_energy_sing hc
          (by simpa [interior_Ioo] using hE : E ∈ Ioo (energyCrit c) ℰ_star).1).continuousAt
            |>.continuousWithinAt)
        (fun E hE ↦ hderiv_neg_sing E (by simpa [interior_Ioo] using hE)))
      hcont_crit,
    fun E hE ↦ hE.elim (periodFunction_deriv_energy_neg_smooth hc) (hderiv_neg_sing E)⟩

/-- Strict increase $\partial_{\mathcal{E}} T(\mathcal{E}, c) > 0$ on $(\mathcal{E}_{**}, \infty)$
for some $\mathcal{E}_{**} > \mathcal{E}_c$ (`period-increasing`). -/
theorem periodFunction_deriv_energy_pos_large {c : ℝ} (hc : 0 < c) : ∃ ℰ_star2 > energyCrit c,
      StrictMonoOn (fun E ↦ periodFunction E c) (Ioi ℰ_star2) ∧
        ∀ E ∈ Ioi ℰ_star2, 0 < deriv (fun E' ↦ periodFunction E' c) E := by
  set ℰ_star2 : ℝ := 9 * energyCrit c
  have hℰ_star2_gt : energyCrit c < ℰ_star2 := by dsimp only [ℰ_star2]; linarith [energyCrit_pos hc]
  have hderiv_pos : ∀ E ∈ Ioi ℰ_star2, 0 < deriv (fun E' ↦ periodFunction E' c) E := by
    intro E hE; have hE_gt_crit : energyCrit c < E := hℰ_star2_gt.trans hE
    rw [(hasDerivAt_periodFunction_energy_sing hc hE_gt_crit).deriv]
    set A := c ^ 2 + 2 * Real.sqrt (2 * E)
    set δ := (2 * Real.sqrt (2 * E) - c ^ 2) / (2 * Real.sqrt (2 * E) + c ^ 2)
    have hE_pos : 0 < E := (energyCrit_pos hc).trans hE_gt_crit
    have hA_gt_4 : 4 * c ^ 2 < A := by
      have hlt : 3 / 2 * c ^ 2 < Real.sqrt (2 * E) := by
        refine Real.lt_sqrt_of_sq_lt ?_
        have h1 : 9 * energyCrit c < E := hE; rw [energyCrit_def] at h1; linarith
      dsimp only [A]; linarith
    have hδ_pos : 0 < δ := by
      dsimp only [δ, A] at hA_gt_4 ⊢; exact div_pos (by linarith [sq_pos_of_pos hc]) (by positivity)
    exact mul_pos (by positivity) (integral_pos_of_nonneg_Ioo_of_continuousOn_mid
      (intervalIntegrable_singEnergyDerivIntegrand hc (by linarith [sq_pos_of_pos hc]) hδ_pos.le)
      (fun y hy ↦ mul_nonneg (by positivity)
        (div_nonneg (by nlinarith [sq_pos_of_pos hy.1, sq_pos_of_pos hc])
          (by nlinarith [sq_pos_of_pos hy.1, sq_pos_of_pos hc])))
      (ContinuousOn.mul ((continuous_pow 2).continuousOn.div
        (((by fun_prop : Continuous fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)).mul
          (by fun_prop : Continuous fun x : ℝ ↦ Real.sqrt (x ^ 2 + δ))).continuousOn)
        fun y hy ↦ mul_ne_zero (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])).ne'
          (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg y])).ne')
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦
          (by nlinarith [sq_nonneg y, sq_pos_of_pos hc] : 0 < A * (1 + y ^ 2) - 2 * c ^ 2).ne'))
      (mul_pos (div_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr (by norm_num))
        (Real.sqrt_pos.mpr (by positivity))))
        (div_pos (by nlinarith [sq_pos_of_pos hc]) (by nlinarith [sq_pos_of_pos hc]))))
  exact ⟨ℰ_star2, hℰ_star2_gt, strictMonoOn_of_deriv_pos (convex_Ioi ℰ_star2)
    (fun E hE ↦ (differentiableAt_periodFunction_energy_sing hc
      (hℰ_star2_gt.trans hE)).continuousAt.continuousWithinAt)
    (fun E hE ↦ hderiv_pos E (by simpa [interior_Ioi] using hE)), hderiv_pos⟩

/-- Derivative of $T(\mathcal{E}, c)$ with respect to $c$ in the singular regime
$\mathcal{E} > \mathcal{E}_c$ (`period-speed`). -/
theorem hasDerivAt_periodFunction_speed_sing {c ℰ : ℝ} (hc : 0 < c) (hℰ : energyCrit c < ℰ) :
    HasDerivAt (fun s ↦ periodFunction ℰ s) ((4 * c / Real.sqrt (c ^ 2 + 2 * Real.sqrt (2 * ℰ))) *
        (∫ y in (0 : ℝ)..1, y ^ 2 / (Real.sqrt (1 - y ^ 2) *
            Real.sqrt (y ^ 2 + (2 * Real.sqrt (2 * ℰ) - c ^ 2) /
              (2 * Real.sqrt (2 * ℰ) + c ^ 2)))) +
        (16 * Real.sqrt (2 * ℰ) * c / Real.sqrt (c ^ 2 + 2 * Real.sqrt (2 * ℰ)) ^ 3) *
          ∫ y in (0 : ℝ)..1, y ^ 2 / (Real.sqrt (1 - y ^ 2) *
              Real.sqrt (y ^ 2 + (2 * Real.sqrt (2 * ℰ) - c ^ 2) /
                (2 * Real.sqrt (2 * ℰ) + c ^ 2)) ^ 3)) c := by
  have hℰ_pos : 0 < ℰ := (energyCrit_pos hc).trans hℰ; set a := Real.sqrt (2 * ℰ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hc_lt : c < Real.sqrt (2 * a) := by
    refine Real.lt_sqrt_of_sq_lt ?_; have hlt : c ^ 2 / 2 < a := by
      refine Real.lt_sqrt_of_sq_lt ?_; rw [energyCrit_def] at hℰ; linarith
    linarith
  set s₁ := c / 2; set s₂ := (c + Real.sqrt (2 * a)) / 2
  have hs_mem : Ioo s₁ s₂ ∈ 𝓝 c := by
    dsimp only [s₁, s₂]; exact Ioo_mem_nhds (by linarith) (by linarith)
  have hs₁_pos : 0 < s₁ := by dsimp only [s₁]; linarith
  have hs₂_lt : s₂ < Real.sqrt (2 * a) := by dsimp only [s₂]; linarith
  have hs_crit : ∀ s ∈ Ioo s₁ s₂, energyCrit s < ℰ := fun s hs ↦ by
    have hs_pos : 0 < s := hs₁_pos.trans hs.1
    have hs_sq_lt : s ^ 2 < 2 * a := (Real.lt_sqrt (by positivity)).mp (hs.2.trans hs₂_lt)
    rw [energyCrit_def]; have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by positivity); nlinarith
  set B : ℝ → ℝ := fun s ↦ s ^ 2 + 2 * a
  set δ : ℝ → ℝ := fun s ↦ (2 * a - s ^ 2) / (2 * a + s ^ 2)
  set δ' : ℝ → ℝ := fun s ↦ -8 * a * s / B s ^ 2
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (2 * s) s := fun s ↦ by
    refine (((hasDerivAt_id s).pow 2).add_const (2 * a)).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hδ_eq : ∀ s : ℝ, δ s = 4 * a / B s - 1 := fun s ↦ by
    dsimp only [δ, B]; field_simp [(by positivity : 2 * a + s ^ 2 ≠ 0)]; ring
  have hδ_deriv : ∀ s : ℝ, HasDerivAt δ (δ' s) s := fun s ↦ by
    have hB_pos : 0 < B s := by dsimp only [B]; positivity
    refine ((((hasDerivAt_const s (4 * a)).div (hB_deriv s) hB_pos.ne').sub_const (1 : ℝ))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Pi.sub_apply, Pi.div_apply]; exact hδ_eq x)).congr_deriv ?_
    dsimp only [δ']; field_simp [hB_pos.ne']; ring
  have hδ₂_pos : 0 < δ s₂ := by
    have hs₂_sq : s₂ ^ 2 < 2 * a := (Real.lt_sqrt (by positivity)).mp hs₂_lt
    dsimp only [δ]; exact div_pos (by linarith) (by positivity)
  have hB₁_pos : 0 < B s₁ := by dsimp only [B]; positivity
  have hraw := hasDerivAt_four_sqrt_mul_regIntegral (M_d := 8 * a * s₂ / B s₁ ^ 2)
    hs_mem hB₁_pos hδ₂_pos (fun s hs ↦ by dsimp only [B]; nlinarith [hs.1, hs₁_pos])
    (fun s hs ↦ by
      rw [hδ_eq s₂, hδ_eq s]; have hB_pos : 0 < B s := by dsimp only [B]; positivity
      have hB_le : B s ≤ B s₂ := by dsimp only [B]; nlinarith [hs.2, hs₁_pos.trans hs.1]
      linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * a) hB_pos hB_le])
    (fun s hs ↦ by
      have hs_pos : 0 < s := hs₁_pos.trans hs.1
      have hB_pos : 0 < B s := by dsimp only [B]; positivity
      have hB_le : B s₁ ≤ B s := by dsimp only [B]; nlinarith [hs.1]
      dsimp only [δ']; rw [abs_div, abs_of_pos (sq_pos_of_pos hB_pos),
        show |-8 * a * s| = 8 * a * s by
          rw [show -8 * a * s = -(8 * a * s) by ring, abs_neg, abs_of_pos (by positivity)]]
      exact div_le_div₀ (by positivity) (by nlinarith [hs.2, ha_pos])
        (sq_pos_of_pos hB₁_pos) (pow_le_pow_left₀ hB₁_pos.le hB_le 2))
    (hB_deriv c) (fun s _ ↦ hδ_deriv s)
  have hcongr : (fun s ↦ periodFunction ℰ s) =ᶠ[𝓝 c] (fun s ↦ 4 * Real.sqrt (B s) *
        ∫ y in (0 : ℝ)..1, y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ s))) := by
    filter_upwards [hs_mem] with s hs
    rw [periodFunction_eq_reg_sing (hs₁_pos.trans hs.1) (hs_crit s hs).le]
  refine (hraw.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hBc_pos : 0 < B c := by dsimp only [B]; positivity
  dsimp only [δ']; have hpref : -(2 * Real.sqrt (B c) * (-8 * a * c / B c ^ 2)) =
      16 * a * c / Real.sqrt (B c) ^ 3 := by
    rw [show Real.sqrt (B c) ^ 3 = Real.sqrt (B c) * Real.sqrt (B c) ^ 2 by ring]
    field_simp [(Real.sqrt_pos.mpr hBc_pos).ne', hBc_pos.ne']
    rw [show Real.sqrt (B c) ^ 4 = (Real.sqrt (B c) ^ 2) ^ 2 by ring, Real.sq_sqrt hBc_pos.le]; ring
  rw [sub_eq_add_neg, show -(2 * Real.sqrt (B c) * (-8 * a * c / B c ^ 2) *
      ∫ y in (0 : ℝ)..1, y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ c) ^ 3)) =
      (16 * a * c / Real.sqrt (B c) ^ 3) *
      ∫ y in (0 : ℝ)..1, y ^ 2 / (Real.sqrt (1 - y ^ 2) * Real.sqrt (y ^ 2 + δ c) ^ 3) by
    rw [← neg_mul, hpref]]
  set d := δ c; dsimp only [B, a]; ring

/-- Strict positivity $\partial_c T(\mathcal{E}, c) > 0$ in the singular regime
$\mathcal{E} > \mathcal{E}_c$ (`period-speed`). -/
theorem periodFunction_deriv_speed_pos_sing {c ℰ : ℝ} (hc : 0 < c) (hℰ : energyCrit c < ℰ) :
    0 < deriv (fun s ↦ periodFunction ℰ s) c := by
  rw [(hasDerivAt_periodFunction_speed_sing hc hℰ).deriv]
  have hℰ_pos : 0 < ℰ := (energyCrit_pos hc).trans hℰ; set a := Real.sqrt (2 * ℰ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hlt_sqrt : c ^ 2 / 2 < a := Real.lt_sqrt_of_sq_lt (by rw [energyCrit_def] at hℰ; linarith)
  set δ := (2 * a - c ^ 2) / (2 * a + c ^ 2)
  have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
  refine add_pos (mul_pos (by positivity) (integral_pos_of_nonneg_Ioo_of_continuousOn_mid
    (intervalIntegrable_y_sq_div_sqrt hδ_pos.le) (fun _ _ ↦ by positivity)
    ((continuous_pow 2).continuousOn.div
      (((by fun_prop : Continuous fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)).mul
        (by fun_prop : Continuous fun x : ℝ ↦ Real.sqrt (x ^ 2 + δ))).continuousOn)
      fun y hy ↦ mul_ne_zero (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])).ne'
        (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg y])).ne')
    (div_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr (by norm_num))
      (Real.sqrt_pos.mpr (by positivity))))))
    (mul_pos (by positivity) (integral_pos_of_nonneg_Ioo_of_continuousOn_mid
      (intervalIntegrable_y_sq_div_sqrt_cube hδ_pos) (fun _ _ ↦ by positivity)
      ((continuous_pow 2).continuousOn.div
        (((by fun_prop : Continuous fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)).mul
          ((by fun_prop : Continuous fun x : ℝ ↦ Real.sqrt (x ^ 2 + δ)).pow 3)).continuousOn)
        fun y hy ↦ mul_ne_zero (Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])).ne'
          (pow_ne_zero 3 (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg y])).ne'))
      (div_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr (by norm_num))
        (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3)))))

private lemma energyCrit_strictMonoOn : StrictMonoOn energyCrit (Ici (0 : ℝ)) :=
  fun x hx y hy hxy ↦ by
    have : x ^ 2 < y ^ 2 := by nlinarith [hx.out, hy.out]
    rw [energyCrit_def, energyCrit_def]; nlinarith [sq_nonneg x, sq_nonneg y]

private lemma continuousAt_periodFunction_speed_crit {ℰ c₀ : ℝ}
    (hℰ : 0 < ℰ) (hc₀ : 0 < c₀) (hc₀_crit : energyCrit c₀ = ℰ) :
    ContinuousAt (fun s ↦ periodFunction ℰ s) c₀ := by
  rw [continuousAt_iff_continuous_left'_right']; dsimp only [ContinuousWithinAt]
  rw [show periodFunction ℰ c₀ = 4 * Real.sqrt 2 * c₀ by
    rw [← hc₀_crit]; exact periodFunction_energyCrit hc₀]
  exact ⟨(tendsto_reg_period_crit (E_fn := fun _ ↦ ℰ) (c_fn := id) hc₀
      (by rw [hc₀_crit]; exact tendsto_const_nhds) (tendsto_id.mono_left nhdsWithin_le_nhds) (by
        filter_upwards [self_mem_nhdsWithin (s := Ioc 0 c₀)] with s hs
        exact ⟨hs.1, hc₀_crit ▸
          (energyCrit_strictMonoOn.monotoneOn hs.1.le hc₀.le hs.2)⟩)).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hc₀) Ioo_subset_Ioc_self)),
    (tendsto_trig_period_crit (E_fn := fun _ ↦ ℰ) (c_fn := id) hc₀
      (by rw [hc₀_crit]; exact tendsto_const_nhds) (tendsto_id.mono_left nhdsWithin_le_nhds) (by
        filter_upwards [self_mem_nhdsWithin (s := Ici c₀)] with s hs
        exact ⟨hc₀.trans_le hs, hℰ.le, hc₀_crit ▸
          (energyCrit_strictMonoOn.monotoneOn hc₀.le (hc₀.trans_le hs).le hs)⟩)).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)⟩

/-- Strict monotonicity $c \mapsto T(\mathcal{E}, c)$ on $(0, \infty)$ for every $\mathcal{E} > 0$
(`period-speed`). -/
theorem periodFunction_strictMono_speed {ℰ : ℝ} (hℰ : 0 < ℰ) :
    StrictMonoOn (fun s ↦ periodFunction ℰ s) (Ioi 0) := by
  set c₀ := (8 * ℰ) ^ ((1 : ℝ) / 4); have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hc₀_crit : energyCrit c₀ = ℰ := by
    rw [energyCrit_def]; dsimp only [c₀]
    rw [show ((8 * ℰ) ^ ((1 : ℝ) / 4)) ^ 4 = ((8 * ℰ) ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_mul (by positivity), show ((1 : ℝ) / 4) * 4 = 1 by norm_num, Real.rpow_one]
    ring
  have hlt_c₀ : ∀ s ∈ Ioo 0 c₀, energyCrit s < ℰ := fun s hs ↦
    hc₀_crit ▸ energyCrit_strictMonoOn hs.1.le hc₀_pos.le hs.2
  have hgt_c₀ : ∀ s ∈ Ioi c₀, ℰ < energyCrit s := fun s hs ↦
    hc₀_crit ▸ energyCrit_strictMonoOn hc₀_pos.le (hc₀_pos.trans hs).le hs
  intro s₁ hs₁ s₂ hs₂ hlt
  exact (strictMonoOn_Ioo_union_point hc₀_pos (by linarith [le_max_left c₀ s₂] :
      c₀ < max c₀ s₂ + 1)
    (strictMonoOn_of_deriv_pos (convex_Ioo 0 c₀)
      (fun s hs ↦ (hasDerivAt_periodFunction_speed_sing
        hs.1 (hlt_c₀ s hs)).differentiableAt.continuousAt.continuousWithinAt)
      (fun s hs ↦ periodFunction_deriv_speed_pos_sing
        (by simpa [interior_Ioo] using hs : s ∈ Ioo 0 c₀).1
        (hlt_c₀ s (by simpa [interior_Ioo] using hs))))
    ((strictMonoOn_of_deriv_pos (convex_Ioi c₀)
      (fun s hs ↦ (hasDerivAt_periodFunction_speed_smooth
        (hc₀_pos.trans hs) ⟨hℰ, hgt_c₀ s hs⟩).differentiableAt.continuousAt.continuousWithinAt)
      (fun s hs ↦ periodFunction_deriv_speed_pos_smooth
        (hc₀_pos.trans (by simpa [interior_Ioi] using hs : s ∈ Ioi c₀))
        ⟨hℰ, hgt_c₀ s (by simpa [interior_Ioi] using hs)⟩)).mono Ioo_subset_Ioi_self)
    (continuousAt_periodFunction_speed_crit hℰ hc₀_pos hc₀_crit))
    ⟨hs₁, hlt.trans (by linarith [le_max_right c₀ s₂])⟩
    ⟨hs₂, by linarith [le_max_right c₀ s₂]⟩ hlt

/-- **Lemma 4** (`lemma-4`, `period-decreasing`, `period-increasing`, `period-speed`): for every
$c > 0$, there exist $\mathcal{E}_*, \mathcal{E}_{**} > \mathcal{E}_c$ such that
$\partial_{\mathcal{E}} T(\mathcal{E}, c) < 0$ on $(0, \mathcal{E}_*)$,
$\partial_{\mathcal{E}} T(\mathcal{E}, c) > 0$ on $(\mathcal{E}_{**}, \infty)$,
$T(\mathcal{E}, c) \to 2\pi c$ as $\mathcal{E} \to 0^+$,
$T(\mathcal{E}, c) \to 4\sqrt{2}c$ as $\mathcal{E} \to \mathcal{E}_c$,
$T(\mathcal{E}, c) \to \infty$ as $\mathcal{E} \to \infty$, and
$\partial_c T(\mathcal{E}, c) > 0$ (with $c \mapsto T(\mathcal{E}, c)$ strictly increasing on
$(0, \infty)$) for all $\mathcal{E} > 0$. -/
theorem lemma_4_period_properties {c : ℝ} (hc : 0 < c) : (∃ ℰ_star > energyCrit c,
      StrictAntiOn (fun E ↦ periodFunction E c) (Ioo 0 ℰ_star) ∧
        ∀ E ∈ Ioo 0 (energyCrit c) ∪ Ioo (energyCrit c) ℰ_star,
          deriv (fun E' ↦ periodFunction E' c) E < 0) ∧
    (∃ ℰ_star2 > energyCrit c, StrictMonoOn (fun E ↦ periodFunction E c) (Ioi ℰ_star2) ∧
        ∀ E ∈ Ioi ℰ_star2, 0 < deriv (fun E' ↦ periodFunction E' c) E) ∧
    Tendsto (fun ℰ ↦ periodFunction ℰ c) (nhdsWithin 0 (Ioi 0)) (nhds (2 * Real.pi * c)) ∧
    Tendsto (fun ℰ ↦ periodFunction ℰ c) (nhdsWithin (energyCrit c) (Ioi 0))
      (nhds (4 * Real.sqrt 2 * c)) ∧
    Tendsto (fun ℰ ↦ periodFunction ℰ c) atTop atTop ∧
    (∀ ℰ > 0, ℰ ≠ energyCrit c → 0 < deriv (fun s ↦ periodFunction ℰ s) c) ∧
    (∀ ℰ > 0, StrictMonoOn (fun s ↦ periodFunction ℰ s) (Ioi 0)) :=
  ⟨periodFunction_deriv_energy_neg_near_crit hc, periodFunction_deriv_energy_pos_large hc,
    tendsto_periodFunction_zero hc, tendsto_periodFunction_energyCrit hc,
    tendsto_periodFunction_atTop hc,
    fun _ hℰ hne ↦ (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ periodFunction_deriv_speed_pos_smooth hc ⟨hℰ, hlt⟩)
      (periodFunction_deriv_speed_pos_sing hc),
    fun _ hℰ ↦ periodFunction_strictMono_speed hℰ⟩

end Papers.arxiv_2406_06722
