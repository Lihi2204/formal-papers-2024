module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Mukherjee, Melissa M. Stadt, Lena
   Podina, Mohammad Kohandel, Jun Liu, "Denoising Diffusion Restoration Tackles Forward and
   Inverse Problems for the Laplace Operator", arXiv:2402.08563 (v1),
   https://arxiv.org/abs/2402.08563v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2402_08563.LaplaceEigen

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 2D Green's Function, Spatial Variance Kernel, and Layer Potentials on $[0, 1]^2$

Formalizes the 2D free-space Green's function $\psi(x, y) = \frac{\ln \|(x, y)\|}{2\pi}$, its
harmonicity away from $(0, 0)$, its singularity on $\Omega = [0, 1]^2$ (refuting
$|\psi| \le \frac{\ln 2}{4\pi}$ in Appendix C), the spatial variance kernel $K(x, y)$, its strict
positivity on $[0, 1]^2$ and center bound $K(1/2, 1/2) \ge 13/640$, the Dirichlet Green's
variance kernel $K_D^{(N)}$ and its limit $K_D$, and the Newtonian and boundary layer potentials.
-/

public section

namespace Papers.arxiv_2402_08563

open Filter MeasureTheory Set Topology
open scoped Real Interval

/-! ### 1. Free-space 2D Green's function $\psi(x, y)$ -/

/-- The 2D free-space Green's function $\psi(x, y) = \frac{\ln(\sqrt{x^2 + y^2})}{2\pi}$. -/
noncomputable def greensFunction2D (p : ℝ × ℝ) : ℝ :=
  Real.log (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) / (2 * Real.pi)

theorem greensFunction2D_def (p : ℝ × ℝ) :
    greensFunction2D p = Real.log (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) / (2 * Real.pi) := by rfl

/-- Equivalent representation $\psi(x, y) = \frac{\ln(x^2 + y^2)}{4\pi}$. -/
theorem greensFunction2D_eq_log_sq_div_four_pi (p : ℝ × ℝ) :
    greensFunction2D p = Real.log (p.1 ^ 2 + p.2 ^ 2) / (4 * Real.pi) := by
  rw [greensFunction2D_def, Real.log_sqrt (by positivity)]; ring

@[simp] theorem greensFunction2D_zero : greensFunction2D (0, 0) = 0 := by
  simp [greensFunction2D_def]
@[simp] theorem greensFunction2D_neg (p : ℝ × ℝ) :
    greensFunction2D (-p.1, -p.2) = greensFunction2D p := by simp [greensFunction2D_def]
@[simp] theorem greensFunction2D_neg_fst (p : ℝ × ℝ) :
    greensFunction2D (-p.1, p.2) = greensFunction2D p := by simp [greensFunction2D_def]
@[simp] theorem greensFunction2D_neg_snd (p : ℝ × ℝ) :
    greensFunction2D (p.1, -p.2) = greensFunction2D p := by simp [greensFunction2D_def]

theorem greensFunction2D_swap (p : ℝ × ℝ) : greensFunction2D (p.2, p.1) = greensFunction2D p := by
  simp only [greensFunction2D_def, add_comm (p.2 ^ 2)]

theorem greensFunction2D_sub_comm (p q : ℝ × ℝ) :
    greensFunction2D (p.1 - q.1, p.2 - q.2) = greensFunction2D (q.1 - p.1, q.2 - p.2) := by
  rw [← greensFunction2D_neg (q.1 - p.1, q.2 - p.2)]; simp

theorem greensFunction2D_one_one : greensFunction2D (1, 1) = Real.log 2 / (4 * Real.pi) := by
  rw [greensFunction2D_eq_log_sq_div_four_pi]; norm_num

private theorem sub_sq_le_one_of_mem_Icc {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : (b - a) ^ 2 ≤ 1 := by nlinarith

/-- Squared Euclidean distance on $\Omega = [0, 1]^2$ is at most $2$. -/
theorem dist_sq_le_two_on_unitSquare {p q : ℝ × ℝ} (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) :
    (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≤ 2 := by
  rw [mem_unitSquare_iff] at hp hq
  linarith [sub_sq_le_one_of_mem_Icc hp.1.1 hp.1.2 hq.1.1 hq.1.2,
    sub_sq_le_one_of_mem_Icc hp.2.1 hp.2.2 hq.2.1 hq.2.2]

/-- Upper bound $\psi(q - p) \le \frac{\ln 2}{4\pi}$ for $p, q \in [0, 1]^2$. -/
theorem greensFunction2D_le_on_unitSquare {p q : ℝ × ℝ}
    (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) :
    greensFunction2D (q.1 - p.1, q.2 - p.2) ≤ Real.log 2 / (4 * Real.pi) := by
  rw [greensFunction2D_eq_log_sq_div_four_pi]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases (by positivity : 0 ≤ (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2).eq_or_lt with hs0 | hs_pos
  · rw [← hs0, Real.log_zero]; exact Real.log_nonneg (by norm_num)
  · exact Real.log_le_log hs_pos (dist_sq_le_two_on_unitSquare hp hq)

/-- Unboundedness of $|\psi(q - p)|$ on $[0, 1]^2$ due to the diagonal singularity $p = q$. -/
theorem greensFunction2D_unbounded_on_unitSquare :
    ∀ M : ℝ, ∃ p ∈ unitSquare, ∃ q ∈ unitSquare,
      p ≠ q ∧ M < |greensFunction2D (q.1 - p.1, q.2 - p.2)| := by
  intro M
  set B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by positivity
  set r : ℝ := Real.exp (-2 * Real.pi * B)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := by rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  refine ⟨(0, 0), by simp, (r, 0), by simp [hr_pos.le, hr_lt_one.le], ?_, ?_⟩
  · intro h; have : (0 : ℝ) = r := congrArg Prod.fst h; linarith
  · rw [sub_zero, sub_zero, greensFunction2D_def]
    have hsqrt : Real.sqrt (r ^ 2 + 0 ^ 2) = r := by
      rw [sq, zero_pow two_ne_zero, add_zero, Real.sqrt_mul_self hr_pos.le]
    rw [hsqrt, Real.log_exp,
      show (-2 * Real.pi * B) / (2 * Real.pi) = -B by field_simp [Real.pi_pos.ne'],
      abs_neg, abs_of_pos hB_pos]
    exact lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)

private theorem sq_add_sq_ne_zero_iff {p : ℝ × ℝ} : p.1 ^ 2 + p.2 ^ 2 ≠ 0 ↔ p ≠ (0, 0) :=
  ⟨fun h hp ↦ by subst hp; simp at h, fun hp hsum ↦ hp <| Prod.ext
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.2]))
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.1]))⟩

private theorem hasDerivAt_greensFunction2D_fst {x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun x' ↦ greensFunction2D (x', y)) (x / (2 * Real.pi * (x ^ 2 + y ^ 2))) x := by
  have hfun : (fun x' : ℝ ↦ greensFunction2D (x', y)) =
      fun x' : ℝ ↦ Real.log (x' ^ 2 + y ^ 2) / (4 * Real.pi) :=
    funext fun x' ↦ greensFunction2D_eq_log_sq_div_four_pi (x', y)
  rw [hfun]
  have hsq : HasDerivAt (fun x' : ℝ ↦ x' ^ 2 + y ^ 2) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).add_const (y ^ 2) using 1; ring
  convert (hsq.log hxy).div_const (4 * Real.pi) using 1; field_simp [hxy, Real.pi_pos.ne']; ring

private theorem partialXX_greensFunction2D {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≠ 0) :
    partialXX greensFunction2D p =
      (p.2 ^ 2 - p.1 ^ 2) / (2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2) ^ 2) := by
  rw [partialXX_def]
  have hev : (fun x : ℝ ↦ deriv (fun x' ↦ greensFunction2D (x', p.2)) x) =ᶠ[nhds p.1]
      fun x : ℝ ↦ x / (2 * Real.pi * (x ^ 2 + p.2 ^ 2)) := by
    filter_upwards [(isOpen_ne.preimage (by fun_prop : Continuous fun x : ℝ ↦
      x ^ 2 + p.2 ^ 2)).mem_nhds hp] with x hx
    exact (hasDerivAt_greensFunction2D_fst hx).deriv
  rw [hev.deriv_eq]
  have hnum : HasDerivAt (fun x : ℝ ↦ x) 1 p.1 := hasDerivAt_id p.1
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * (x ^ 2 + p.2 ^ 2))
      (2 * Real.pi * (2 * p.1)) p.1 := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + p.2 ^ 2) (2 * p.1) p.1 := by
      convert (hasDerivAt_pow 2 p.1).add_const (p.2 ^ 2) using 1; ring
    exact hsq.const_mul (2 * Real.pi)
  have hquot : HasDerivAt (fun x : ℝ ↦ x / (2 * Real.pi * (x ^ 2 + p.2 ^ 2)))
      ((1 * (2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2)) - p.1 * (2 * Real.pi * (2 * p.1))) /
        (2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2)) ^ 2) p.1 := hnum.div hden (by positivity)
  rw [hquot.deriv]; field_simp [hp, Real.pi_pos.ne']; ring

private theorem partialYY_greensFunction2D {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≠ 0) :
    partialYY greensFunction2D p =
      (p.1 ^ 2 - p.2 ^ 2) / (2 * Real.pi * (p.1 ^ 2 + p.2 ^ 2) ^ 2) := by
  have hswap : partialYY greensFunction2D p = partialXX greensFunction2D (p.2, p.1) := by
    rw [partialYY_def, partialXX_def]
    congr 1; ext y; congr 1; ext y'; exact greensFunction2D_swap (y', p.1)
  rw [hswap, partialXX_greensFunction2D (by rwa [add_comm])]; simp [add_comm]

/-- Harmonicity $\Delta \psi(x, y) = 0$ for $x^2 + y^2 \ne 0$. -/
theorem laplacian2D_greensFunction2D {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 ≠ 0) :
    laplacian2D greensFunction2D p = 0 := by
  rw [laplacian2D_def, partialXX_greensFunction2D hp, partialYY_greensFunction2D hp]; ring

/-- Harmonicity $\Delta \psi(x, y) = 0$ for $(x, y) \ne (0, 0)$. -/
theorem laplacian2D_greensFunction2D_of_ne_zero {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    laplacian2D greensFunction2D p = 0 :=
  laplacian2D_greensFunction2D (sq_add_sq_ne_zero_iff.mpr hp)

/-! ### 2. Spatial variance kernel $K(x, y)$ -/

/-- The spatial variance kernel $K(x, y) = \iint_\Omega (\psi(x' - x, y' - y))^2 \, dx' \, dy'$. -/
noncomputable def greensVarianceKernel (p : ℝ × ℝ) : ℝ :=
  ∫ x' in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1, (greensFunction2D (x' - p.1, y' - p.2)) ^ 2

theorem greensVarianceKernel_def (p : ℝ × ℝ) :
    greensVarianceKernel p =
      ∫ x' in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1,
        (greensFunction2D (x' - p.1, y' - p.2)) ^ 2 := by rfl

theorem greensVarianceKernel_nonneg (p : ℝ × ℝ) : 0 ≤ greensVarianceKernel p := by
  rw [greensVarianceKernel_def]
  exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _

theorem greensVarianceKernel_reflect_x (p : ℝ × ℝ) :
    greensVarianceKernel (1 - p.1, p.2) = greensVarianceKernel p := by
  rw [greensVarianceKernel_def, greensVarianceKernel_def]
  let g : ℝ → ℝ := fun x' ↦ ∫ y' in (0 : ℝ)..1, (greensFunction2D (x' - p.1, y' - p.2)) ^ 2
  have hfun : (fun x' : ℝ ↦
      ∫ y' in (0 : ℝ)..1, (greensFunction2D (x' - (1 - p.1), y' - p.2)) ^ 2) =
      fun x' : ℝ ↦ g (1 - x') := funext fun x' ↦ by
    dsimp [g]; congr 1; ext y'
    rw [show x' - (1 - p.1) = -(1 - x' - p.1) by ring,
      greensFunction2D_neg_fst (1 - x' - p.1, y' - p.2)]
  rw [hfun, intervalIntegral.integral_comp_sub_left g (1 : ℝ)]; simp [g]

theorem greensVarianceKernel_reflect_y (p : ℝ × ℝ) :
    greensVarianceKernel (p.1, 1 - p.2) = greensVarianceKernel p := by
  rw [greensVarianceKernel_def, greensVarianceKernel_def]
  congr 1; ext x'
  let h : ℝ → ℝ := fun y' ↦ (greensFunction2D (x' - p.1, y' - p.2)) ^ 2
  have hfun : (fun y' : ℝ ↦ (greensFunction2D (x' - p.1, y' - (1 - p.2))) ^ 2) =
      fun y' : ℝ ↦ h (1 - y') := funext fun y' ↦ by
    dsimp [h]; rw [show y' - (1 - p.2) = -(1 - y' - p.2) by ring,
      greensFunction2D_neg_snd (x' - p.1, 1 - y' - p.2)]
  rw [hfun, intervalIntegral.integral_comp_sub_left h (1 : ℝ)]; simp [h]

private theorem abs_log_le_four_rpow {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |Real.log t| ≤ 4 * t ^ (-(1 / 4 : ℝ)) := by
  have hlog_le := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (-(1 / 4 : ℝ)))
  rw [Real.log_rpow ht0] at hlog_le
  rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1)]; linarith

private theorem intervalIntegrable_log_sq_zero_one :
    IntervalIntegrable (fun t : ℝ ↦ (Real.log t) ^ 2) volume 0 1 := by
  refine ((intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul 16).mono_fun'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), mem_Ioc] at ht
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have hrpow : t ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add ht.1]; norm_num
  calc |Real.log t| ^ 2 ≤ (4 * t ^ (-(1 / 4 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_log_le_four_rpow ht.1 ht.2) 2
    _ = 16 * (t ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ))) := by ring
    _ = 16 * t ^ (-(1 / 2 : ℝ)) := by rw [hrpow]

private theorem intervalIntegrable_log_sq_sub {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    IntervalIntegrable (fun x : ℝ ↦ (Real.log (x - a)) ^ 2) volume 0 1 := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have s1 : Set.uIcc 0 a ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le ha0, Set.uIcc_of_le h01]; exact Icc_subset_Icc le_rfl ha1
  have h1 : IntervalIntegrable (fun x : ℝ ↦ (Real.log (x - a)) ^ 2) volume 0 a := by
    have hcomp := (intervalIntegrable_log_sq_zero_one.mono_set s1).comp_sub_left a
    have hfun : (fun x : ℝ ↦ (Real.log (a - x)) ^ 2) = fun x : ℝ ↦ (Real.log (x - a)) ^ 2 :=
      funext fun x ↦ by rw [show a - x = -(x - a) by ring, Real.log_neg_eq_log]
    rw [hfun, sub_zero, sub_self] at hcomp; exact hcomp.symm
  have s2 : Set.uIcc (a - a) (1 - a) ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le h01]
    exact Icc_subset_Icc (by linarith) (by linarith)
  have h2 : IntervalIntegrable (fun x : ℝ ↦ (Real.log (x - a)) ^ 2) volume a 1 := by
    have hcomp := (intervalIntegrable_log_sq_zero_one.mono_set s2).comp_sub_right a
    rwa [sub_add_cancel, sub_add_cancel] at hcomp
  exact h1.trans h2

private theorem continuous_greensSq_slice {x₀ y₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    Continuous (fun y : ℝ ↦ (greensFunction2D (x₀, y - y₀)) ^ 2) := by
  have hfun : (fun y : ℝ ↦ (greensFunction2D (x₀, y - y₀)) ^ 2) =
      fun y : ℝ ↦ (Real.log (x₀ ^ 2 + (y - y₀) ^ 2) / (4 * Real.pi)) ^ 2 :=
    funext fun y ↦ by rw [greensFunction2D_eq_log_sq_div_four_pi]
  rw [hfun]
  refine (Continuous.div_const (Continuous.log (by fun_prop) fun y ↦ ?_) _).pow 2
  have : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx₀; positivity

private theorem aestronglyMeasurable_subintegral_greensSq (p : ℝ × ℝ) {c d : ℝ} (hcd : c ≤ d)
    (u v : ℝ) : AEStronglyMeasurable
      (fun x' : ℝ ↦ ∫ y' in c..d, (greensFunction2D (x' - p.1, y' - p.2)) ^ 2)
      (volume.restrict (uIoc u v)) := by
  have hmeas_prod : Measurable (fun q : ℝ × ℝ ↦ (greensFunction2D (q.1 - p.1, q.2 - p.2)) ^ 2) := by
    have hfun : (fun q : ℝ × ℝ ↦ (greensFunction2D (q.1 - p.1, q.2 - p.2)) ^ 2) =
        fun q : ℝ × ℝ ↦ (Real.log ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) / (4 * Real.pi)) ^ 2 :=
      funext fun q ↦ by rw [greensFunction2D_eq_log_sq_div_four_pi]
    rw [hfun]; fun_prop
  have hrew : (fun x' : ℝ ↦ ∫ y' in c..d, (greensFunction2D (x' - p.1, y' - p.2)) ^ 2) =
      fun x' : ℝ ↦
        ∫ y', (greensFunction2D (x' - p.1, y' - p.2)) ^ 2 ∂(volume.restrict (Ioc c d)) :=
    funext fun x' ↦ intervalIntegral.integral_of_le hcd
  rw [hrew]
  exact MeasureTheory.AEStronglyMeasurable.integral_prod_right' hmeas_prod.aestronglyMeasurable

private theorem intervalIntegrable_inner_greensSq {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    IntervalIntegrable
      (fun x' : ℝ ↦ ∫ y' in (0 : ℝ)..1, (greensFunction2D (x' - p.1, y' - p.2)) ^ 2)
      volume 0 1 := by
  have hp_sq := mem_unitSquare_iff.mp hp
  let B : ℝ → ℝ := fun x' ↦ ((Real.log 2 - 2 * Real.log (x' - p.1)) / (4 * Real.pi)) ^ 2
  have hlog1 : IntervalIntegrable (fun x' : ℝ ↦ Real.log (x' - p.1)) volume 0 1 := by
    simpa using
      (intervalIntegral.intervalIntegrable_log' (a := -p.1) (b := 1 - p.1)).comp_sub_right p.1
  have hB : IntervalIntegrable B volume 0 1 := by
    have hfun : B = fun x' ↦ ((Real.log 2) ^ 2 / (16 * Real.pi ^ 2)) +
        ((-4 * Real.log 2) / (16 * Real.pi ^ 2)) * Real.log (x' - p.1) +
        (4 / (16 * Real.pi ^ 2)) * (Real.log (x' - p.1)) ^ 2 :=
      funext fun x' ↦ by dsimp [B]; ring
    rw [hfun]
    exact (intervalIntegrable_const.add (hlog1.const_mul _)).add
      ((intervalIntegrable_log_sq_sub hp_sq.1.1 hp_sq.1.2).const_mul _)
  refine hB.mono_fun'
    (aestronglyMeasurable_subintegral_greensSq p (by norm_num : (0 : ℝ) ≤ 1) 0 1) ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine (by rw [ae_iff]; simp : ∀ᵐ x' ∂volume, x' ≠ p.1).mono fun x' hxp hxIoc ↦ ?_
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hxIoc
  have hxIcc : x' ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hxIoc
  rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)]
  calc (∫ y' in (0 : ℝ)..1, (greensFunction2D (x' - p.1, y' - p.2)) ^ 2)
      ≤ ∫ _ in (0 : ℝ)..1, B x' := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((continuous_greensSq_slice (sub_ne_zero.mpr hxp)).intervalIntegrable 0 1)
          intervalIntegrable_const (fun y' hy' ↦ ?_)
        have hsq_pos : 0 < (x' - p.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxp)
        have hsum_pos : 0 < (x' - p.1) ^ 2 + (y' - p.2) ^ 2 := by positivity
        have hlog_sq_nonpos : Real.log ((x' - p.1) ^ 2) ≤ 0 :=
          Real.log_one ▸ Real.log_le_log hsq_pos
            (sub_sq_le_one_of_mem_Icc hp_sq.1.1 hp_sq.1.2 hxIcc.1 hxIcc.2)
        rw [Real.log_pow] at hlog_sq_nonpos; norm_num at hlog_sq_nonpos
        have h1 : Real.log ((x' - p.1) ^ 2) ≤ Real.log ((x' - p.1) ^ 2 + (y' - p.2) ^ 2) :=
          Real.log_le_log hsq_pos (by linarith [sq_nonneg (y' - p.2)])
        rw [Real.log_pow] at h1; norm_num at h1
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hsum_le2 := dist_sq_le_two_on_unitSquare hp
          ((mem_unitSquare_iff (p := (x', y'))).mpr ⟨hxIcc, hy'⟩)
        have habs : |Real.log ((x' - p.1) ^ 2 + (y' - p.2) ^ 2)| ≤
            Real.log 2 - 2 * Real.log (x' - p.1) :=
          abs_le.mpr ⟨by linarith, by linarith [Real.log_le_log hsum_pos hsum_le2]⟩
        rw [greensFunction2D_eq_log_sq_div_four_pi]; dsimp [B]; rw [← sq_abs]
        have hpi : 0 < 4 * Real.pi := by positivity
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by rw [abs_div, abs_of_pos hpi]; exact div_le_div_of_nonneg_right habs hpi.le) 2
    _ = B x' := by simp

private theorem integral_ge_subinterval {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hf_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (∫ x in a..b, f x) ≤ ∫ x in (0 : ℝ)..1, f x := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have s0a : Set.uIcc 0 a ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le ha0, Set.uIcc_of_le h01]; exact Icc_subset_Icc le_rfl (hab.trans hb1)
  have sab : Set.uIcc a b ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le h01]; exact Icc_subset_Icc ha0 hb1
  have sb1 : Set.uIcc b 1 ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le hb1, Set.uIcc_of_le h01]; exact Icc_subset_Icc (ha0.trans hab) le_rfl
  have h0a := hf.mono_set s0a
  have hab_i := hf.mono_set sab
  have hb1_i := hf.mono_set sb1
  have h1 := intervalIntegral.integral_nonneg (μ := volume) ha0
    (fun x hx ↦ hf_nonneg x ⟨hx.1, hx.2.trans (hab.trans hb1)⟩)
  have h2 := intervalIntegral.integral_nonneg (μ := volume) hb1
    (fun x hx ↦ hf_nonneg x ⟨(ha0.trans hab).trans hx.1, hx.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h0a.trans hab_i) hb1_i,
    ← intervalIntegral.integral_add_adjacent_intervals h0a hab_i]
  linarith

private theorem exists_good_subinterval {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ b - a = 1 / 8 ∧ b ≤ 1 ∧
      ∀ s ∈ Icc a b, 1 / 4 ≤ |s - t| ∧ |s - t| ≤ 5 / 8 := by
  by_cases h1 : t ≤ 1 / 4
  · refine ⟨1 / 2, 5 / 8, by norm_num, by norm_num, by norm_num, fun s hs ↦ ?_⟩
    rw [abs_of_nonneg (by linarith [hs.1])]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · by_cases h2 : t ≤ 1 / 2
    · refine ⟨3 / 4, 7 / 8, by norm_num, by norm_num, by norm_num, fun s hs ↦ ?_⟩
      rw [abs_of_nonneg (by linarith [hs.1])]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · by_cases h3 : t ≤ 3 / 4
      · refine ⟨1 / 8, 1 / 4, by norm_num, by norm_num, by norm_num, fun s hs ↦ ?_⟩
        rw [abs_of_nonpos (by linarith [hs.2])]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · refine ⟨3 / 8, 1 / 2, by norm_num, by norm_num, by norm_num, fun s hs ↦ ?_⟩
        rw [abs_of_nonpos (by linarith [hs.2])]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Strict positivity $K(x, y) > 0$ of the spatial variance kernel everywhere on $[0, 1]^2$. -/
theorem greensVarianceKernel_pos_of_mem_unitSquare {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    0 < greensVarianceKernel p := by
  have hp_sq := mem_unitSquare_iff.mp hp
  rcases exists_good_subinterval hp_sq.1.1 hp_sq.1.2 with ⟨a, b, ha0, hba, hb1, hab_dist⟩
  rcases exists_good_subinterval hp_sq.2.1 hp_sq.2.2 with ⟨c, d, hc0, hdc, hd1, hcd_dist⟩
  have hab : a ≤ b := by linarith
  have hcd : c ≤ d := by linarith
  set c₀ : ℝ := (Real.log (25 / 32) / (4 * Real.pi)) ^ 2
  have hc₀_pos : 0 < c₀ := sq_pos_of_ne_zero
    (div_ne_zero (Real.log_neg (by norm_num) (by norm_num)).ne (by positivity))
  let F : ℝ → ℝ := fun x' ↦ ∫ y' in (0 : ℝ)..1, (greensFunction2D (x' - p.1, y' - p.2)) ^ 2
  have hF_int := intervalIntegrable_inner_greensSq hp
  have hF_ge : ∀ x' ∈ Icc a b, (1 / 8 : ℝ) * c₀ ≤ F x' := by
    intro x' hx'
    have hx_dist := hab_dist x' hx'
    have hxp : x' ≠ p.1 := fun h ↦ by simp [h] at hx_dist; linarith [hx_dist.1]
    have hx_sq_lo : (1 / 4 : ℝ) ^ 2 ≤ (x' - p.1) ^ 2 :=
      (pow_le_pow_left₀ (by norm_num) hx_dist.1 2).trans_eq (sq_abs _)
    have hx_sq_hi : (x' - p.1) ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx_dist.2 2
    have hcont_y := continuous_greensSq_slice (y₀ := p.2) (sub_ne_zero.mpr hxp)
    have hsub_y := integral_ge_subinterval (hcont_y.intervalIntegrable 0 1)
      (fun _ _ ↦ sq_nonneg _) hc0 hcd hd1
    have hcd_le : (1 / 8 : ℝ) * c₀ ≤ ∫ y' in c..d, (greensFunction2D (x' - p.1, y' - p.2)) ^ 2 := by
      calc (1 / 8 : ℝ) * c₀ = ∫ _ in c..d, c₀ := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hdc]
        _ ≤ ∫ y' in c..d, (greensFunction2D (x' - p.1, y' - p.2)) ^ 2 := by
            refine intervalIntegral.integral_mono_on hcd intervalIntegrable_const
              (hcont_y.intervalIntegrable c d) (fun y' hy' ↦ ?_)
            have hy_dist := hcd_dist y' hy'
            have hy_sq_lo : (1 / 4 : ℝ) ^ 2 ≤ (y' - p.2) ^ 2 :=
              (pow_le_pow_left₀ (by norm_num) hy_dist.1 2).trans_eq (sq_abs _)
            have hy_sq_hi : (y' - p.2) ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy_dist.2 2
            have hlog_le : Real.log ((x' - p.1) ^ 2 + (y' - p.2) ^ 2) ≤ Real.log (25 / 32) :=
              Real.log_le_log (by linarith) (by linarith)
            have hpi : 0 < 4 * Real.pi := by positivity
            have hdiv_le := div_le_div_of_nonneg_right hlog_le hpi.le
            have hdiv_nonpos := div_nonpos_of_nonpos_of_nonneg
              (Real.log_nonpos (by norm_num : (0 : ℝ) ≤ 25 / 32) (by norm_num)) hpi.le
            rw [greensFunction2D_eq_log_sq_div_four_pi]; dsimp [c₀]; nlinarith
    linarith
  have sab : Set.uIcc a b ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc ha0 hb1
  have hab_le : (1 / 8 : ℝ) * ((1 / 8 : ℝ) * c₀) ≤ ∫ x' in a..b, F x' := by
    calc (1 / 8 : ℝ) * ((1 / 8 : ℝ) * c₀) = ∫ _ in a..b, (1 / 8 : ℝ) * c₀ := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hba]
      _ ≤ ∫ x' in a..b, F x' :=
          intervalIntegral.integral_mono_on hab intervalIntegrable_const (hF_int.mono_set sab) hF_ge
  have htot := integral_ge_subinterval hF_int
    (fun x' _ ↦ intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _) ha0 hab hb1
  rw [greensVarianceKernel_def]; linarith [show 0 < (1 / 8 : ℝ) * ((1 / 8 : ℝ) * c₀) by positivity]

private noncomputable def logSqPrim1 (t : ℝ) : ℝ :=
  t * (Real.log t) ^ 2 - 2 * t * Real.log t + 2 * t

private noncomputable def logSqPrim2 (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * t ^ 2 * (Real.log t) ^ 2 - (3 / 2 : ℝ) * t ^ 2 * Real.log t + (7 / 4 : ℝ) * t ^ 2

private theorem hasDerivAt_logSqPrim1 {t : ℝ} (ht : 0 < t) :
    HasDerivAt logSqPrim1 ((Real.log t) ^ 2) t := by
  have hlog := Real.hasDerivAt_log ht.ne'
  have hlog2 : HasDerivAt (fun s ↦ (Real.log s) ^ 2) (2 * Real.log t * t⁻¹) t := by
    convert hlog.pow 2 using 1; ring
  have hd : (1 * (Real.log t) ^ 2 + t * (2 * Real.log t * t⁻¹)) -
      ((2 * 1) * Real.log t + (2 * t) * t⁻¹) + 2 = (Real.log t) ^ 2 := by field_simp [ht.ne']; ring
  exact hd ▸ (((hasDerivAt_id t).mul hlog2).sub
    (((hasDerivAt_id t).const_mul 2).mul hlog)).add (by simpa using (hasDerivAt_id t).const_mul 2)

private theorem hasDerivAt_logSqPrim2 {t : ℝ} (ht : 0 < t) :
    HasDerivAt logSqPrim2 (logSqPrim1 t) t := by
  have hlog := Real.hasDerivAt_log ht.ne'
  have ht2 : HasDerivAt (fun s ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hlog2 : HasDerivAt (fun s ↦ (Real.log s) ^ 2) (2 * Real.log t * t⁻¹) t := by
    convert hlog.pow 2 using 1; ring
  have hd : ((1 / 2 : ℝ) * (2 * t) * (Real.log t) ^ 2 +
      ((1 / 2 : ℝ) * t ^ 2) * (2 * Real.log t * t⁻¹)) -
      (((3 / 2 : ℝ) * (2 * t)) * Real.log t + ((3 / 2 : ℝ) * t ^ 2) * t⁻¹) +
      (7 / 4 : ℝ) * (2 * t) = logSqPrim1 t := by dsimp [logSqPrim1]; field_simp [ht.ne']; ring
  exact hd ▸ (((ht2.const_mul (1 / 2 : ℝ)).mul hlog2).sub
    ((ht2.const_mul (3 / 2 : ℝ)).mul hlog)).add (ht2.const_mul (7 / 4 : ℝ))

private theorem tendsto_logSqPrim2_nhdsGT_zero : Tendsto logSqPrim2 (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlog_sq : Tendsto (fun t : ℝ ↦ t * (Real.log t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hbase := tendsto_log_mul_rpow_nhdsGT_zero (r := (1 / 2 : ℝ)) (by norm_num)
    refine (by simpa using hbase.pow 2 :
      Tendsto (fun t : ℝ ↦ (Real.log t * t ^ (1 / 2 : ℝ)) ^ 2) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hrpow : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
      rw [← Real.rpow_add (show 0 < t from ht)]; norm_num
    calc (Real.log t * t ^ (1 / 2 : ℝ)) ^ 2
        = (t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * (Real.log t) ^ 2 := by ring
      _ = t * (Real.log t) ^ 2 := by rw [hrpow]
  have h1 : Tendsto (fun t : ℝ ↦ t ^ 2 * (Real.log t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa [sq, mul_assoc] using hid.mul hlog_sq
  have h2 : Tendsto (fun t : ℝ ↦ t ^ 2 * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have hlog1 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
    simpa [sq, mul_assoc] using hid.mul hlog1
  convert ((h1.const_mul (1 / 2 : ℝ)).sub (h2.const_mul (3 / 2 : ℝ))).add
    (by simpa using (hid.pow 2).const_mul (7 / 4 : ℝ)) using 1
  · ext t; dsimp [logSqPrim2]; ring
  · norm_num

private theorem intervalIntegrable_logSqPrim1 : IntervalIntegrable logSqPrim1 volume 0 (1 / 2) := by
  refine (intervalIntegrable_const (c := (25 : ℝ))).mono_fun'
    (by fun_prop : Measurable fun t : ℝ ↦
      t * (Real.log t) ^ 2 - 2 * t * Real.log t + 2 * t).aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), mem_Ioc] at ht
  have ht1 : t ≤ 1 := by linarith [ht.2]
  have habs := abs_log_le_four_rpow ht.1 ht1
  have hrpow1 : t * (t ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ))) ≤ 1 := by
    have h1 : t ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add ht.1]; norm_num
    have h2 : t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht.1]; norm_num
    rw [h1, h2]; exact Real.rpow_le_one ht.1.le ht1 (by norm_num)
  have hrpow2 : t * t ^ (-(1 / 4 : ℝ)) ≤ 1 := by
    have h1 : t * t ^ (-(1 / 4 : ℝ)) = t ^ (3 / 4 : ℝ) := by
      nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht.1]; norm_num
    rw [h1]; exact Real.rpow_le_one ht.1.le ht1 (by norm_num)
  have hterm1 : |t * (Real.log t) ^ 2| ≤ 16 := by
    rw [abs_mul, abs_of_pos ht.1, abs_pow]
    have hsq : |Real.log t| ^ 2 ≤ 16 * (t ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ))) :=
      (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
    nlinarith [ht.1]
  have hterm2 : |2 * t * Real.log t| ≤ 8 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ht.1]; nlinarith
  rw [Real.norm_eq_abs]; dsimp [logSqPrim1]
  have h1 := abs_add_le (t * (Real.log t) ^ 2 - 2 * t * Real.log t) (2 * t)
  have h2 := abs_sub_le (t * (Real.log t) ^ 2) 0 (2 * t * Real.log t)
  rw [sub_zero, zero_sub, abs_neg] at h2
  rw [abs_of_pos (by linarith [ht.1] : 0 < 2 * t)] at h1; linarith [ht.2]

private theorem intervalIntegrable_logSqPrim1_shift :
    IntervalIntegrable (fun u : ℝ ↦ logSqPrim1 (u + 1 / 2)) volume 0 (1 / 2) := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hadd : ContinuousOn (fun u : ℝ ↦ u + 1 / 2) (Icc 0 (1 / 2)) :=
    continuousOn_id.add continuousOn_const
  have hlog : ContinuousOn (fun u : ℝ ↦ Real.log (u + 1 / 2)) (Icc 0 (1 / 2)) :=
    Real.continuousOn_log.comp hadd (fun u hu ↦ ne_of_gt (by change 0 < u + 1 / 2; linarith [hu.1]))
  exact ((hadd.mul (hlog.pow 2)).sub ((continuousOn_const.mul hadd).mul hlog)).add
    (continuousOn_const.mul hadd)

private theorem integral_log_sq_add {u : ℝ} (hu : 0 < u) :
    (∫ v in (0 : ℝ)..(1 / 2), (Real.log (u + v)) ^ 2) = logSqPrim1 (u + 1 / 2) - logSqPrim1 u := by
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun s ↦ logSqPrim1 (u + s)) ((Real.log (u + v)) ^ 2) v := by
    intro v hv; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), mem_Icc] at hv
    have hadd : HasDerivAt (fun s : ℝ ↦ u + s) 1 v := by simpa using (hasDerivAt_id v).const_add u
    simpa [Function.comp_def] using (hasDerivAt_logSqPrim1 (by linarith [hu, hv.1])).comp v hadd
  have hint : IntervalIntegrable (fun v : ℝ ↦ (Real.log (u + v)) ^ 2) volume 0 (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) ?_).pow 2
    intro v hv; exact ne_of_gt (by change 0 < u + v; linarith [hu, hv.1])
  simpa only [add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private theorem integral_logSqPrim1_diff :
    (∫ u in (0 : ℝ)..(1 / 2), (logSqPrim1 (u + 1 / 2) - logSqPrim1 u)) =
      7 / 8 - (3 / 4) * Real.log 2 - (1 / 4) * (Real.log 2) ^ 2 := by
  have h1 : (∫ u in (0 : ℝ)..(1 / 2), logSqPrim1 (u + 1 / 2)) =
      logSqPrim2 1 - logSqPrim2 (1 / 2) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun s ↦ logSqPrim2 (s + 1 / 2)) (logSqPrim1 (u + 1 / 2)) u := by
      intro u hu; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), mem_Icc] at hu
      have hadd : HasDerivAt (fun s : ℝ ↦ s + 1 / 2) 1 u := by
        simpa using (hasDerivAt_id u).add_const (1 / 2)
      simpa [Function.comp_def] using (hasDerivAt_logSqPrim2 (by linarith [hu.1])).comp u hadd
    have h :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_logSqPrim1_shift
    rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, zero_add] at h
  have h2 : (∫ u in (0 : ℝ)..(1 / 2), logSqPrim1 u) = logSqPrim2 (1 / 2) := by
    have hcont : ContinuousAt logSqPrim2 (1 / 2) := by
      have hlog : ContinuousAt Real.log (1 / 2) := Real.continuousAt_log (by norm_num)
      exact ((((continuousAt_id.pow 2).const_mul (1 / 2 : ℝ)).mul (hlog.pow 2)).sub
        (((continuousAt_id.pow 2).const_mul (3 / 2 : ℝ)).mul hlog)).add
        ((continuousAt_id.pow 2).const_mul (7 / 4 : ℝ))
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (by norm_num : (0 : ℝ) < 1 / 2) (fun u hu ↦ hasDerivAt_logSqPrim2 hu.1)
      intervalIntegrable_logSqPrim1 tendsto_logSqPrim2_nhdsGT_zero hcont.continuousWithinAt.tendsto
  rw [intervalIntegral.integral_sub intervalIntegrable_logSqPrim1_shift
    intervalIntegrable_logSqPrim1, h1, h2]
  dsimp [logSqPrim2]; rw [Real.log_one, one_div, Real.log_inv]; ring

/-- Quantitative lower bound $K(1/2, 1/2) \ge 13/640$ at the center of $\Omega = [0, 1]^2$. -/
theorem le_greensVarianceKernel_center : (13 / 640 : ℝ) ≤ greensVarianceKernel (1 / 2, 1 / 2) := by
  have hp_mem : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := by simp; norm_num
  have hF_int := intervalIntegrable_inner_greensSq hp_mem
  let F : ℝ → ℝ := fun x' ↦ ∫ y' in (0 : ℝ)..1, (greensFunction2D (x' - 1 / 2, y' - 1 / 2)) ^ 2
  have s0a : Set.uIcc (0 : ℝ) (1 / 2) ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have sa1 : Set.uIcc (1 / 2 : ℝ) 1 ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have h0a : IntervalIntegrable F volume 0 (1 / 2) := hF_int.mono_set s0a
  have ha1 : IntervalIntegrable F volume (1 / 2) 1 := hF_int.mono_set sa1
  have hsplit_x : greensVarianceKernel (1 / 2, 1 / 2) =
      (∫ x' in (0 : ℝ)..(1 / 2), F x') + (∫ x' in (1 / 2 : ℝ)..1, F x') := by
    rw [greensVarianceKernel_def]
    exact (intervalIntegral.integral_add_adjacent_intervals h0a ha1).symm
  have hsym_x : (∫ x' in (0 : ℝ)..(1 / 2), F x') = ∫ x' in (1 / 2 : ℝ)..1, F x' := by
    have hfun : (fun x' : ℝ ↦ F (1 - x')) = F := funext fun x' ↦ by
      dsimp [F]; congr 1; ext y'
      rw [show 1 - x' - 1 / 2 = -(x' - 1 / 2) by ring,
        greensFunction2D_neg_fst (x' - 1 / 2, y' - 1 / 2)]
    calc (∫ x' in (0 : ℝ)..(1 / 2), F x') = ∫ x' in (0 : ℝ)..(1 / 2), F (1 - x') := by rw [hfun]
      _ = ∫ x' in (1 - (1 / 2 : ℝ))..(1 - 0), F x' :=
        intervalIntegral.integral_comp_sub_left F (1 : ℝ)
      _ = ∫ x' in (1 / 2 : ℝ)..1, F x' := by norm_num
  have hne12 : ∀ᵐ x' ∂volume, x' ≠ (1 / 2 : ℝ) := by rw [ae_iff]; simp
  have hF_ge_ae :
      (fun x' : ℝ ↦ (logSqPrim1 x' - logSqPrim1 (x' - 1 / 2)) / (2 * Real.pi ^ 2)) ≤ᵐ[
        volume.restrict (Icc (1 / 2 : ℝ) 1)] F := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    refine hne12.mono fun x' hx12 hxIcc ↦ ?_
    have hx_gt : 1 / 2 < x' := lt_of_le_of_ne hxIcc.1 (Ne.symm hx12)
    have hcont_y := continuous_greensSq_slice (y₀ := (1 / 2 : ℝ)) (sub_ne_zero.mpr hx12)
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hcont_y.intervalIntegrable (μ := volume) 0 (1 / 2))
      (hcont_y.intervalIntegrable (μ := volume) (1 / 2) 1)
    let h : ℝ → ℝ := fun v ↦ (greensFunction2D (x' - 1 / 2, v)) ^ 2
    have hcont_v : Continuous h := by
      simpa [h] using continuous_greensSq_slice (y₀ := (0 : ℝ)) (sub_ne_zero.mpr hx12)
    have hsy : (∫ y' in (0 : ℝ)..(1 / 2), (greensFunction2D (x' - 1 / 2, y' - 1 / 2)) ^ 2) =
        ∫ v in (0 : ℝ)..(1 / 2), h v := by
      have hfun : (fun y' : ℝ ↦ (greensFunction2D (x' - 1 / 2, y' - 1 / 2)) ^ 2) =
          fun y' : ℝ ↦ h (1 / 2 - y') := funext fun y' ↦ by
        dsimp [h]; rw [show y' - 1 / 2 = -(1 / 2 - y') by ring,
          greensFunction2D_neg_snd (x' - 1 / 2, 1 / 2 - y')]
      rw [hfun, intervalIntegral.integral_comp_sub_left h (1 / 2 : ℝ)]; norm_num
    have hshift_y : (∫ y' in (1 / 2 : ℝ)..1, (greensFunction2D (x' - 1 / 2, y' - 1 / 2)) ^ 2) =
        ∫ v in (0 : ℝ)..(1 / 2), h v := by
      have hc := intervalIntegral.integral_comp_add_right
        (fun y' : ℝ ↦ h (y' - 1 / 2)) (1 / 2 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
      simp_rw [add_sub_cancel_right] at hc
      rw [zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hc
      exact hc.symm
    have hinner_int :
        IntervalIntegrable (fun v : ℝ ↦ (Real.log ((x' - 1 / 2) + v)) ^ 2 / (4 * Real.pi ^ 2))
          volume 0 (1 / 2) := by
      refine (ContinuousOn.intervalIntegrable ?_).div_const _
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) ?_).pow 2
      intro v hv; exact ne_of_gt (by change 0 < (x' - 1 / 2) + v; linarith [hx_gt, hv.1])
    have hv_le : (∫ v in (0 : ℝ)..(1 / 2), (Real.log ((x' - 1 / 2) + v)) ^ 2 / (4 * Real.pi ^ 2)) ≤
        ∫ v in (0 : ℝ)..(1 / 2), h v := by
      refine intervalIntegral.integral_mono_on (by norm_num) hinner_int
        (hcont_v.intervalIntegrable (μ := volume) 0 (1 / 2)) (fun v hv ↦ ?_)
      have huv_pos : 0 < (x' - 1 / 2) + v := by linarith [hx_gt, hv.1]
      have hsq_pos : 0 < (x' - 1 / 2) ^ 2 + v ^ 2 := by positivity
      have hlog_le : Real.log ((x' - 1 / 2) ^ 2 + v ^ 2) ≤ 2 * Real.log ((x' - 1 / 2) + v) :=
        (Real.log_le_log hsq_pos (by nlinarith [hx_gt, hv.1])).trans_eq (Real.log_pow _ 2)
      have hlog_nonpos : 2 * Real.log ((x' - 1 / 2) + v) ≤ 0 := by
        linarith [Real.log_nonpos huv_pos.le (by linarith [hxIcc.2, hv.2])]
      have hpi : 0 < 4 * Real.pi := by positivity
      have hdiv1 := div_le_div_of_nonneg_right hlog_le hpi.le
      have hdiv2 := div_nonpos_of_nonpos_of_nonneg hlog_nonpos hpi.le
      have heq : ((2 * Real.log ((x' - 1 / 2) + v)) / (4 * Real.pi)) ^ 2 =
          (Real.log ((x' - 1 / 2) + v)) ^ 2 / (4 * Real.pi ^ 2) := by
        field_simp [Real.pi_pos.ne']; ring
      dsimp [h]; rw [greensFunction2D_eq_log_sq_div_four_pi]; nlinarith
    have hlog_v :
        (∫ v in (0 : ℝ)..(1 / 2), (Real.log ((x' - 1 / 2) + v)) ^ 2 / (4 * Real.pi ^ 2)) =
          (logSqPrim1 x' - logSqPrim1 (x' - 1 / 2)) / (4 * Real.pi ^ 2) := by
      rw [intervalIntegral.integral_div, integral_log_sq_add (by linarith),
        show x' - 1 / 2 + 1 / 2 = x' by ring]
    have hF_eq : F x' = 2 * ∫ v in (0 : ℝ)..(1 / 2), h v := by
      dsimp [F]; linarith [hsp, hsy, hshift_y]
    have hdiv_eq : 2 * ((logSqPrim1 x' - logSqPrim1 (x' - 1 / 2)) / (4 * Real.pi ^ 2)) =
        (logSqPrim1 x' - logSqPrim1 (x' - 1 / 2)) / (2 * Real.pi ^ 2) := by ring
    linarith [hv_le, hlog_v, hF_eq, hdiv_eq]
  have hlow_int :
      IntervalIntegrable
        (fun x' : ℝ ↦ (logSqPrim1 x' - logSqPrim1 (x' - 1 / 2)) / (2 * Real.pi ^ 2))
        volume (1 / 2) 1 := by
    have h1 : IntervalIntegrable logSqPrim1 volume (1 / 2) 1 := by
      have h := intervalIntegrable_logSqPrim1_shift.comp_sub_right (1 / 2 : ℝ)
      rw [zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h
      simpa only [sub_add_cancel] using h
    have h2 : IntervalIntegrable (fun x : ℝ ↦ logSqPrim1 (x - 1 / 2)) volume (1 / 2) 1 := by
      have h := intervalIntegrable_logSqPrim1.comp_sub_right (1 / 2 : ℝ)
      rwa [zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h
    exact (h1.sub h2).div_const _
  have hint_half :
      (7 / 8 - (3 / 4) * Real.log 2 - (1 / 4) * (Real.log 2) ^ 2) / (2 * Real.pi ^ 2) ≤
        ∫ x' in (1 / 2 : ℝ)..1, F x' := by
    have hm := intervalIntegral.integral_mono_ae_restrict (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hlow_int ha1 hF_ge_ae
    have hc := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ logSqPrim1 (u + 1 / 2) - logSqPrim1 u) (1 / 2 : ℝ) (a := (1 / 2 : ℝ)) (b := 1)
    simp_rw [sub_add_cancel] at hc
    rw [sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hc
    rwa [intervalIntegral.integral_div, hc, integral_logSqPrim1_diff] at hm
  have hlog2_lo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hlsq : (Real.log 2) ^ 2 < (0.6931471808 : ℝ) ^ 2 := by nlinarith
  have hpsq : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith
  have hdiv_lt : (13 / 640 : ℝ) <
      2 * ((7 / 8 - (3 / 4) * Real.log 2 - (1 / 4) * (Real.log 2) ^ 2) / (2 * Real.pi ^ 2)) := by
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]; linarith
  linarith [hsplit_x, hsym_x, hint_half]

/-! ### 3. Genuine Dirichlet Green's variance kernel -/

/-- Truncated Dirichlet Green's variance kernel
$K_D^{(N)}(x, y) = \sum_{n=1}^{N} \sum_{m=1}^{N} \frac{4}{\lambda_{n,m}^2} (u_{n,m}(x, y))^2$. -/
noncomputable def dirichletGreensVarianceKernel (N : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
    (4 / (eigenvalue2D n m) ^ 2) * (eigenfunction2D n m p) ^ 2

theorem dirichletGreensVarianceKernel_def (N : ℕ) (p : ℝ × ℝ) :
    dirichletGreensVarianceKernel N p =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        (4 / (eigenvalue2D n m) ^ 2) * (eigenfunction2D n m p) ^ 2 := by rfl

theorem dirichletGreensVarianceKernel_nonneg (N : ℕ) (p : ℝ × ℝ) :
    0 ≤ dirichletGreensVarianceKernel N p := by
  rw [dirichletGreensVarianceKernel_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

theorem dirichletGreensVarianceKernel_eq_zero_on_boundary (N : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ unitSquareBoundary) : dirichletGreensVarianceKernel N p = 0 := by
  rw [dirichletGreensVarianceKernel_def]
  refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
  rw [(isDirichletZero_iff.mp (eigenfunction2D_isDirichletZero n m)) p hp]; ring

theorem dirichletGreensVarianceKernel_mono {N M : ℕ} (hNM : N ≤ M) (p : ℝ × ℝ) :
    dirichletGreensVarianceKernel N p ≤ dirichletGreensVarianceKernel M p := by
  rw [dirichletGreensVarianceKernel_def, dirichletGreensVarianceKernel_def]
  have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 M := Finset.Icc_subset_Icc_right hNM
  exact (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ ↦ by positivity).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)

private theorem sum_inv_odd_sq_le_five_fourths (M : ℕ) :
    (∑ j ∈ Finset.range M, 1 / ((2 * j + 1 : ℝ) ^ 2)) ≤ 5 / 4 := by
  have htel : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), 1 / ((2 * j + 1 : ℝ) ^ 2)) ≤
      5 / 4 - (1 / 4 : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) := by
    intro m; induction m with
    | zero => norm_num
    | succ r ihr =>
      rw [Finset.sum_range_succ, show ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
      have hr1 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
      have hdiff : (1 / 4 : ℝ) * (1 / ((r + 1 : ℕ) : ℝ) - 1 / (((r + 1 : ℕ) : ℝ) + 1)) =
          1 / (4 * ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1)) := by
        field_simp [hr1.ne', (by linarith : ((r + 1 : ℕ) : ℝ) + 1 ≠ 0)]; ring
      have hstep : 1 / ((2 * (r + 1 : ℕ) + 1 : ℝ) ^ 2) ≤
          (1 / 4 : ℝ) * (1 / ((r + 1 : ℕ) : ℝ) - 1 / (((r + 1 : ℕ) : ℝ) + 1)) := by
        rw [hdiff]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
  cases M with
  | zero => norm_num
  | succ m =>
    have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) := by positivity
    linarith [htel m]

private theorem sum_Icc_odd_le (N : ℕ) (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (heven : ∀ n, Even n → f n = 0) :
    (∑ n ∈ Finset.Icc 1 N, f n) ≤ ∑ j ∈ Finset.range N, f (2 * j + 1) := by
  have hdisj : Disjoint ((Finset.range N).image (fun j ↦ 2 * j + 1))
      ((Finset.Icc 1 N).filter Even) := by
    rw [Finset.disjoint_left]; intro n hn1 hn2
    rcases Finset.mem_image.mp hn1 with ⟨j, _, rfl⟩
    rcases (Finset.mem_filter.mp hn2).2 with ⟨k, hk⟩; omega
  have hsub : Finset.Icc 1 N ⊆ (Finset.range N).image (fun j ↦ 2 * j + 1) ∪
      (Finset.Icc 1 N).filter Even := by
    intro n hn; rw [Finset.mem_Icc] at hn
    rcases Nat.even_or_odd n with hev | ⟨j, rfl⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn, hev⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), by ring⟩)
  calc (∑ n ∈ Finset.Icc 1 N, f n)
      ≤ ∑ n ∈ (Finset.range N).image (fun j ↦ 2 * j + 1) ∪ (Finset.Icc 1 N).filter Even, f n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf0 _
    _ = ∑ j ∈ Finset.range N, f (2 * j + 1) := by
        rw [Finset.sum_union hdisj,
          Finset.sum_eq_zero fun n hn ↦ heven n (Finset.mem_filter.mp hn).2,
          add_zero, Finset.sum_image fun a _ b _ hab ↦ by omega]

/-- Uniform upper bound $K_D^{(N)}(1/2, 1/2) < 1/60$ at the center of $\Omega = [0, 1]^2$. -/
theorem dirichletGreensVarianceKernel_center_lt (N : ℕ) :
    dirichletGreensVarianceKernel N (1 / 2, 1 / 2) < 1 / 60 := by
  rw [dirichletGreensVarianceKernel_def]
  have hsin_even : ∀ k : ℕ, Real.sin (((k + k : ℕ) : ℝ) * Real.pi * (1 / 2)) = 0 := fun k ↦ by
    rw [show ((k + k : ℕ) : ℝ) * Real.pi * (1 / 2) = (k : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  have heven_zero : ∀ {n m : ℕ}, Even n ∨ Even m →
      (4 / (eigenvalue2D n m) ^ 2) * (eigenfunction2D n m (1 / 2, 1 / 2)) ^ 2 = 0 := by
    rintro n m (⟨k, rfl⟩ | ⟨k, rfl⟩) <;>
      · rw [eigenfunction2D_def]; dsimp only; rw [hsin_even k]; ring
  have houter_le :
      (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        (4 / (eigenvalue2D n m) ^ 2) * (eigenfunction2D n m (1 / 2, 1 / 2)) ^ 2) ≤
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (4 / (eigenvalue2D (2 * j + 1) (2 * k + 1)) ^ 2) *
          (eigenfunction2D (2 * j + 1) (2 * k + 1) (1 / 2, 1 / 2)) ^ 2 :=
    (Finset.sum_le_sum fun _ _ ↦ sum_Icc_odd_le N _ (fun _ ↦ by positivity)
      fun _ hm ↦ heven_zero (Or.inr hm)).trans
      (sum_Icc_odd_le N _ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
        fun _ hn ↦ Finset.sum_eq_zero fun _ _ ↦ heven_zero (Or.inl hn))
  have hsum_le :
      (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        (4 / (eigenvalue2D n m) ^ 2) * (eigenfunction2D n m (1 / 2, 1 / 2)) ^ 2) ≤
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (4 / Real.pi ^ 4) * (1 / (((2 * j + 1 : ℝ) ^ 2 + (2 * k + 1 : ℝ) ^ 2) ^ 2)) := by
    refine houter_le.trans (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_)
    have heig_sq : (eigenfunction2D (2 * j + 1) (2 * k + 1) (1 / 2, 1 / 2)) ^ 2 ≤ 1 := by
      rw [eigenfunction2D_def]
      have h1 := Real.sin_sq_le_one (((2 * j + 1 : ℕ) : ℝ) * Real.pi * (1 / 2))
      have h2 := Real.sin_sq_le_one (((2 * k + 1 : ℕ) : ℝ) * Real.pi * (1 / 2))
      nlinarith [sq_nonneg (Real.sin (((2 * j + 1 : ℕ) : ℝ) * Real.pi * (1 / 2))),
        sq_nonneg (Real.sin (((2 * k + 1 : ℕ) : ℝ) * Real.pi * (1 / 2)))]
    have hlam : 4 / (eigenvalue2D (2 * j + 1) (2 * k + 1)) ^ 2 =
        (4 / Real.pi ^ 4) * (1 / (((2 * j + 1 : ℝ) ^ 2 + (2 * k + 1 : ℝ) ^ 2) ^ 2)) := by
      rw [eigenvalue2D_eq_neg_pi_sq_mul]; push_cast
      have hden : (2 * (j : ℝ) + 1) ^ 2 + (2 * (k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      field_simp [Real.pi_pos.ne', hden]
    rw [hlam]
    have hnonneg :
        0 ≤ (4 / Real.pi ^ 4) * (1 / (((2 * j + 1 : ℝ) ^ 2 + (2 * k + 1 : ℝ) ^ 2) ^ 2)) := by
      positivity
    nlinarith
  have hprod_bound :
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        (4 / Real.pi ^ 4) * (1 / (((2 * j + 1 : ℝ) ^ 2 + (2 * k + 1 : ℝ) ^ 2) ^ 2))) ≤
      (4 / Real.pi ^ 4) * (25 / 64) := by
    calc ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (4 / Real.pi ^ 4) * (1 / (((2 * j + 1 : ℝ) ^ 2 + (2 * k + 1 : ℝ) ^ 2) ^ 2))
        ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            ((4 / Real.pi ^ 4) * (1 / 4 : ℝ)) *
              ((1 / ((2 * j + 1 : ℝ) ^ 2)) * (1 / ((2 * k + 1 : ℝ) ^ 2))) := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          rw [mul_assoc (4 / Real.pi ^ 4)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have ha : (0 : ℝ) < (2 * j + 1 : ℝ) ^ 2 := by positivity
          have hb : (0 : ℝ) < (2 * k + 1 : ℝ) ^ 2 := by positivity
          have hdiv := one_div_le_one_div_of_le (by positivity) (by
            nlinarith [sq_nonneg ((2 * j + 1 : ℝ) ^ 2 - (2 * k + 1 : ℝ) ^ 2)] :
            4 * ((2 * j + 1 : ℝ) ^ 2 * (2 * k + 1 : ℝ) ^ 2) ≤
              ((2 * j + 1 : ℝ) ^ 2 + (2 * k + 1 : ℝ) ^ 2) ^ 2)
          convert hdiv using 1; field_simp [ha.ne', hb.ne']
      _ = ((4 / Real.pi ^ 4) * (1 / 4 : ℝ)) *
            ((∑ j ∈ Finset.range N, 1 / ((2 * j + 1 : ℝ) ^ 2)) *
              (∑ k ∈ Finset.range N, 1 / ((2 * k + 1 : ℝ) ^ 2))) := by
          symm; rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, Finset.mul_sum]; simp_rw [mul_assoc]
      _ ≤ ((4 / Real.pi ^ 4) * (1 / 4 : ℝ)) * ((5 / 4 : ℝ) * (5 / 4 : ℝ)) := by
          have hs := sum_inv_odd_sq_le_five_fourths N
          exact mul_le_mul_of_nonneg_left
            (mul_self_le_mul_self (Finset.sum_nonneg fun _ _ ↦ by positivity) hs) (by positivity)
      _ = (4 / Real.pi ^ 4) * (25 / 64) := by ring
  have h1 := Real.pi_gt_d2
  have h2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi4_gt : (96 : ℝ) < Real.pi ^ 4 := by nlinarith
  have hfinal_lt : (4 / Real.pi ^ 4) * (25 / 64) < 1 / 60 := by
    rw [show (4 / Real.pi ^ 4) * (25 / 64) = 25 / (16 * Real.pi ^ 4) by ring,
      div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Strict separation $K_D^{(N)}(1/2, 1/2) < K(1/2, 1/2)$ between the Dirichlet spectral variance
kernel and the free-space Green's variance kernel at the center of $\Omega = [0, 1]^2$. -/
theorem dirichletGreensVarianceKernel_center_lt_greensVarianceKernel (N : ℕ) :
    dirichletGreensVarianceKernel N (1 / 2, 1 / 2) < greensVarianceKernel (1 / 2, 1 / 2) :=
  (dirichletGreensVarianceKernel_center_lt N).trans_le
    (le_trans (by norm_num) le_greensVarianceKernel_center)

/-- Infinite-series Dirichlet Green's variance kernel
$K_D(x, y) = \sum_{n, m \ge 1} \frac{4}{\lambda_{n,m}^2} (u_{n,m}(x, y))^2$. -/
noncomputable def dirichletGreensVarianceKernelInf (p : ℝ × ℝ) : ℝ :=
  ∑' nm : ℕ × ℕ,
    if 1 ≤ nm.1 ∧ 1 ≤ nm.2 then
      (4 / (eigenvalue2D nm.1 nm.2) ^ 2) * (eigenfunction2D nm.1 nm.2 p) ^ 2
    else 0

theorem dirichletGreensVarianceKernelInf_def (p : ℝ × ℝ) :
    dirichletGreensVarianceKernelInf p =
      ∑' nm : ℕ × ℕ,
        if 1 ≤ nm.1 ∧ 1 ≤ nm.2 then
          (4 / (eigenvalue2D nm.1 nm.2) ^ 2) * (eigenfunction2D nm.1 nm.2 p) ^ 2
        else 0 := by rfl

theorem summable_dirichletGreensVarianceKernelTerm (p : ℝ × ℝ) :
    Summable (fun nm : ℕ × ℕ ↦
      if 1 ≤ nm.1 ∧ 1 ≤ nm.2 then
        (4 / (eigenvalue2D nm.1 nm.2) ^ 2) * (eigenfunction2D nm.1 nm.2 p) ^ 2
      else 0) := by
  have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hprod : Summable (fun nm : ℕ × ℕ ↦ (1 / (nm.1 : ℝ) ^ 2) * (1 / (nm.2 : ℝ) ^ 2)) :=
    h1.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine (hprod.mul_left (4 / Real.pi ^ 4)).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun nm ↦ ?_)
  split_ifs with h
  · have hlam : 4 / (eigenvalue2D nm.1 nm.2) ^ 2 =
        (4 / Real.pi ^ 4) * (1 / (((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2) ^ 2)) := by
      rw [eigenvalue2D_eq_neg_pi_sq_mul]
      have hn : (0 : ℝ) < nm.1 := Nat.cast_pos.mpr h.1
      have hm : (0 : ℝ) < nm.2 := Nat.cast_pos.mpr h.2
      have hden : (nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [Real.pi_pos.ne', hden]
    have heig_sq : (eigenfunction2D nm.1 nm.2 p) ^ 2 ≤ 1 := by
      rw [eigenfunction2D_def]
      have hs1 := Real.sin_sq_le_one ((nm.1 : ℝ) * Real.pi * p.1)
      have hs2 := Real.sin_sq_le_one ((nm.2 : ℝ) * Real.pi * p.2)
      nlinarith [sq_nonneg (Real.sin ((nm.1 : ℝ) * Real.pi * p.1)),
        sq_nonneg (Real.sin ((nm.2 : ℝ) * Real.pi * p.2))]
    have hden_le : 1 / (((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2) ^ 2) ≤
        (1 / (nm.1 : ℝ) ^ 2) * (1 / (nm.2 : ℝ) ^ 2) := by
      have hn2 : (0 : ℝ) < (nm.1 : ℝ) ^ 2 := by
        have : (0 : ℝ) < nm.1 := Nat.cast_pos.mpr h.1; positivity
      have hm2 : (0 : ℝ) < (nm.2 : ℝ) ^ 2 := by
        have : (0 : ℝ) < nm.2 := Nat.cast_pos.mpr h.2; positivity
      have hdiv := one_div_le_one_div_of_le (by positivity)
        (by nlinarith : (nm.1 : ℝ) ^ 2 * (nm.2 : ℝ) ^ 2 ≤ ((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2) ^ 2)
      convert hdiv using 1; field_simp [hn2.ne', hm2.ne']
    rw [hlam]
    have hnonneg : 0 ≤ (4 / Real.pi ^ 4) * (1 / (((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2) ^ 2)) := by
      positivity
    calc (4 / Real.pi ^ 4) * (1 / (((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2) ^ 2)) *
          (eigenfunction2D nm.1 nm.2 p) ^ 2
        ≤ (4 / Real.pi ^ 4) * (1 / (((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left heig_sq hnonneg
      _ = (4 / Real.pi ^ 4) * (1 / (((nm.1 : ℝ) ^ 2 + (nm.2 : ℝ) ^ 2) ^ 2)) := mul_one _
      _ ≤ (4 / Real.pi ^ 4) * ((1 / (nm.1 : ℝ) ^ 2) * (1 / (nm.2 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
  · positivity

theorem tendsto_dirichletGreensVarianceKernel (p : ℝ × ℝ) :
    Tendsto (fun N ↦ dirichletGreensVarianceKernel N p) atTop
      (𝓝 (dirichletGreensVarianceKernelInf p)) := by
  have hexh : Tendsto (fun N : ℕ ↦ Finset.range (N + 1) ×ˢ Finset.range (N + 1)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    refine fun s ↦ ⟨s.sup (fun nm : ℕ × ℕ ↦ max nm.1 nm.2), fun N hN nm hnm ↦ ?_⟩
    have hle := le_trans (Finset.le_sup (f := fun xy : ℕ × ℕ ↦ max xy.1 xy.2) hnm) hN
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; exact ⟨by omega, by omega⟩
  have hcomp :
      Tendsto
        (fun N : ℕ ↦
          ∑ nm ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
            if 1 ≤ nm.1 ∧ 1 ≤ nm.2 then
              (4 / (eigenvalue2D nm.1 nm.2) ^ 2) * (eigenfunction2D nm.1 nm.2 p) ^ 2
            else 0)
        atTop (𝓝 (dirichletGreensVarianceKernelInf p)) :=
    (summable_dirichletGreensVarianceKernelTerm p).hasSum.comp hexh
  have heq :
      (fun N : ℕ ↦
        ∑ nm ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
          if 1 ≤ nm.1 ∧ 1 ≤ nm.2 then
            (4 / (eigenvalue2D nm.1 nm.2) ^ 2) * (eigenfunction2D nm.1 nm.2 p) ^ 2
          else 0) =
      fun N : ℕ ↦ dirichletGreensVarianceKernel N p := by
    ext N
    rw [dirichletGreensVarianceKernel_def, Finset.sum_product,
      show Finset.Icc 1 N = (Finset.range (N + 1)).filter (fun k ↦ 1 ≤ k) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega]
    simp_rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : 1 ≤ n
    · simp only [hn, true_and]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : 1 ≤ m <;> simp [hm]
    · simp [hn]
  rwa [heq] at hcomp

/-! ### 4. Newtonian potential and genuine outward-normal boundary potentials -/

/-- The Newtonian potential
$N[f](x, y) = \iint_\Omega \psi((x', y') - (x, y)) f(x', y') \, dx' \, dy'$
on $\Omega = [0, 1]^2$. -/
noncomputable def newtonianPotential (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ x' in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1, greensFunction2D (x' - p.1, y' - p.2) * f (x', y')

theorem newtonianPotential_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    newtonianPotential f p =
      ∫ x' in (0 : ℝ)..1, ∫ y' in (0 : ℝ)..1,
        greensFunction2D (x' - p.1, y' - p.2) * f (x', y') := by rfl

@[simp]
theorem newtonianPotential_zero (p : ℝ × ℝ) : newtonianPotential (fun _ ↦ 0) p = 0 := by
  simp [newtonianPotential_def]

@[simp]
theorem newtonianPotential_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    newtonianPotential (fun q ↦ c * f q) p = c * newtonianPotential f p := by
  rw [newtonianPotential_def, newtonianPotential_def]
  have h1 : ∀ x' y' : ℝ, greensFunction2D (x' - p.1, y' - p.2) * (c * f (x', y')) =
      c * (greensFunction2D (x' - p.1, y' - p.2) * f (x', y')) := fun _ _ ↦ by ring
  simp_rw [h1, intervalIntegral.integral_const_mul]

/-- Outward normal derivative boundary integral
$\int_{\partial\Omega} \frac{\partial g}{\partial n} \, dS$. -/
noncomputable def outwardNormalDerivIntegral (g : ℝ × ℝ → ℝ) : ℝ :=
  (∫ x' in (0 : ℝ)..1, -partialY g (x', 0)) + (∫ x' in (0 : ℝ)..1, partialY g (x', 1)) +
    (∫ y' in (0 : ℝ)..1, -partialX g (0, y')) + (∫ y' in (0 : ℝ)..1, partialX g (1, y'))

theorem outwardNormalDerivIntegral_def (g : ℝ × ℝ → ℝ) :
    outwardNormalDerivIntegral g =
      (∫ x' in (0 : ℝ)..1, -partialY g (x', 0)) + (∫ x' in (0 : ℝ)..1, partialY g (x', 1)) +
        (∫ y' in (0 : ℝ)..1, -partialX g (0, y')) +
        (∫ y' in (0 : ℝ)..1, partialX g (1, y')) := by rfl

/-- The double-layer potential
$\int_{\partial\Omega} u(q) \frac{\partial\psi}{\partial n_q}(q - p) \, dS_q$. -/
noncomputable def doubleLayerPotential (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ x' in (0 : ℝ)..1, u (x', 0) * (-partialY greensFunction2D (x' - p.1, 0 - p.2))) +
    (∫ x' in (0 : ℝ)..1, u (x', 1) * partialY greensFunction2D (x' - p.1, 1 - p.2)) +
    (∫ y' in (0 : ℝ)..1, u (0, y') * (-partialX greensFunction2D (0 - p.1, y' - p.2))) +
    (∫ y' in (0 : ℝ)..1, u (1, y') * partialX greensFunction2D (1 - p.1, y' - p.2))

theorem doubleLayerPotential_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    doubleLayerPotential u p =
      (∫ x' in (0 : ℝ)..1, u (x', 0) * (-partialY greensFunction2D (x' - p.1, 0 - p.2))) +
        (∫ x' in (0 : ℝ)..1, u (x', 1) * partialY greensFunction2D (x' - p.1, 1 - p.2)) +
        (∫ y' in (0 : ℝ)..1, u (0, y') * (-partialX greensFunction2D (0 - p.1, y' - p.2))) +
        (∫ y' in (0 : ℝ)..1, u (1, y') * partialX greensFunction2D (1 - p.1, y' - p.2)) := by rfl

/-- The single-layer potential
$\int_{\partial\Omega} \psi(q - p) \frac{\partial u}{\partial n}(q) \, dS_q$. -/
noncomputable def singleLayerPotential (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ x' in (0 : ℝ)..1, greensFunction2D (x' - p.1, 0 - p.2) * (-partialY u (x', 0))) +
    (∫ x' in (0 : ℝ)..1, greensFunction2D (x' - p.1, 1 - p.2) * partialY u (x', 1)) +
    (∫ y' in (0 : ℝ)..1, greensFunction2D (0 - p.1, y' - p.2) * (-partialX u (0, y'))) +
    (∫ y' in (0 : ℝ)..1, greensFunction2D (1 - p.1, y' - p.2) * partialX u (1, y'))

theorem singleLayerPotential_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    singleLayerPotential u p =
      (∫ x' in (0 : ℝ)..1, greensFunction2D (x' - p.1, 0 - p.2) * (-partialY u (x', 0))) +
        (∫ x' in (0 : ℝ)..1, greensFunction2D (x' - p.1, 1 - p.2) * partialY u (x', 1)) +
        (∫ y' in (0 : ℝ)..1, greensFunction2D (0 - p.1, y' - p.2) * (-partialX u (0, y'))) +
        (∫ y' in (0 : ℝ)..1, greensFunction2D (1 - p.1, y' - p.2) * partialX u (1, y')) := by rfl

private theorem intervalIntegral_zero_on_unit (f : ℝ → ℝ)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x = 0) : (∫ x in (0 : ℝ)..1, f x) = 0 := by
  calc (∫ x in (0 : ℝ)..1, f x) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun x hx ↦
          hf x (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx)
    _ = 0 := by simp

/-- Under homogeneous Dirichlet boundary conditions $u = 0$ on $\partial\Omega$, the double-layer
potential vanishes identically. -/
theorem doubleLayerPotential_eq_zero_of_isDirichletZero {u : ℝ × ℝ → ℝ}
    (hu : IsDirichletZero u) (p : ℝ × ℝ) : doubleLayerPotential u p = 0 := by
  rw [doubleLayerPotential_def]
  have hbd := isDirichletZero_iff.mp hu
  have h1 := intervalIntegral_zero_on_unit
    (fun x' ↦ u (x', 0) * (-partialY greensFunction2D (x' - p.1, 0 - p.2)))
    (fun x' hx' ↦ by rw [hbd (x', 0) (by simp [hx'.1, hx'.2]), zero_mul])
  have h2 := intervalIntegral_zero_on_unit
    (fun x' ↦ u (x', 1) * partialY greensFunction2D (x' - p.1, 1 - p.2))
    (fun x' hx' ↦ by rw [hbd (x', 1) (by simp [hx'.1, hx'.2]), zero_mul])
  have h3 := intervalIntegral_zero_on_unit
    (fun y' ↦ u (0, y') * (-partialX greensFunction2D (0 - p.1, y' - p.2)))
    (fun y' hy' ↦ by rw [hbd (0, y') (by simp [hy'.1, hy'.2]), zero_mul])
  have h4 := intervalIntegral_zero_on_unit
    (fun y' ↦ u (1, y') * partialX greensFunction2D (1 - p.1, y' - p.2))
    (fun y' hy' ↦ by rw [hbd (1, y') (by simp [hy'.1, hy'.2]), zero_mul])
  linarith

/-- Analytical solution $u(x, y) = -\frac{1}{\pi^2(n^2 + m^2)} \sin(n\pi x)\sin(m\pi y)$ to
$\Delta u = \sin(n\pi x)\sin(m\pi y)$ with $u = 0$ on $\partial\Omega$. -/
noncomputable def auxPoissonDirichletSol (n m : ℕ) (p : ℝ × ℝ) : ℝ :=
  -(1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2))) * eigenfunction2D n m p

theorem auxPoissonDirichletSol_def (n m : ℕ) (p : ℝ × ℝ) :
    auxPoissonDirichletSol n m p =
      -(1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2))) * eigenfunction2D n m p := by rfl

theorem auxPoissonDirichletSol_eq_inv_eigenvalue2D_mul (n m : ℕ) (p : ℝ × ℝ) :
    auxPoissonDirichletSol n m p = (1 / eigenvalue2D n m) * eigenfunction2D n m p := by
  rw [auxPoissonDirichletSol_def, eigenvalue2D_eq_neg_pi_sq_mul, div_neg]

theorem auxPoissonDirichletSol_isDirichletZero (n m : ℕ) :
    IsDirichletZero (auxPoissonDirichletSol n m) :=
  (eigenfunction2D_isDirichletZero n m).const_mul _

theorem laplacian2D_auxPoissonDirichletSol {n m : ℕ} (h : 0 < n ∨ 0 < m) (p : ℝ × ℝ) :
    laplacian2D (auxPoissonDirichletSol n m) p = eigenfunction2D n m p := by
  have hfun : auxPoissonDirichletSol n m =
      fun q ↦ (1 / eigenvalue2D n m) * eigenfunction2D n m q :=
    funext (auxPoissonDirichletSol_eq_inv_eigenvalue2D_mul n m)
  rw [hfun, laplacian2D_const_mul, laplacian2D_eigenfunction2D]
  have hne : eigenvalue2D n m ≠ 0 := eigenvalue2D_ne_zero h; field_simp [hne]

theorem isPoissonSolution_auxPoissonDirichletSol {n m : ℕ} (h : 0 < n ∨ 0 < m) :
    IsPoissonSolution (auxPoissonDirichletSol n m) (eigenfunction2D n m) := by
  have hfun : auxPoissonDirichletSol n m =
      fun q ↦ -(1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2))) * eigenfunction2D n m q :=
    funext (auxPoissonDirichletSol_def n m)
  have hcd : ContDiffOn ℝ 2 (auxPoissonDirichletSol n m) unitSquare := by
    rw [hfun]; exact (contDiff_const.mul ((contDiff_eigenfunction2D n m).of_le le_top)).contDiffOn
  exact isPoissonSolution_of_contDiffOn hcd (auxPoissonDirichletSol_isDirichletZero n m)
    fun p _ ↦ laplacian2D_auxPoissonDirichletSol h p

theorem doubleLayerPotential_auxPoissonDirichletSol (n m : ℕ) (p : ℝ × ℝ) :
    doubleLayerPotential (auxPoissonDirichletSol n m) p = 0 :=
  doubleLayerPotential_eq_zero_of_isDirichletZero (auxPoissonDirichletSol_isDirichletZero n m) p

theorem abs_eigenfunction2D_le_one (n m : ℕ) (p : ℝ × ℝ) : |eigenfunction2D n m p| ≤ 1 := by
  rw [eigenfunction2D_def, abs_mul]
  exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

theorem abs_auxPoissonDirichletSol_le (n m : ℕ) (p : ℝ × ℝ) :
    |auxPoissonDirichletSol n m p| ≤ 1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) := by
  rw [auxPoissonDirichletSol_def, abs_mul, abs_neg]
  have hpos : 0 ≤ 1 / (Real.pi ^ 2 * ((n : ℝ) ^ 2 + (m : ℝ) ^ 2)) := by positivity
  rw [abs_of_nonneg hpos]
  exact (mul_le_mul_of_nonneg_left (abs_eigenfunction2D_le_one n m p) hpos).trans_eq (mul_one _)

theorem singleLayerBound_product_identity (n m : ℕ) :
    (Real.log 2 / (4 * Real.pi)) * (Real.pi * ((max n m : ℕ) : ℝ)) * 4 =
      Real.log 2 * ((max n m : ℕ) : ℝ) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]

end Papers.arxiv_2402_08563
