module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Shiozaki, "A discrete formulation for
   three-dimensional winding number", arXiv:2403.05291 (v3), https://arxiv.org/abs/2403.05291,
   DOI: https://doi.org/10.21468/SciPostPhysCore.9.2.026. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05291.WilsonDiracDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Brillouin-Zone Octant Decomposition for the Wilson–Dirac Model

Formalization of the eight-octant sine-substitution decomposition and dominated-convergence shell
limit for the continuum winding number $W_3[g_0]$ from Section III (`arXiv:2403.05291v3`,
"Model calculation"):
1. Continuum winding number integral `analyticWindingG0` over $[-\pi, \pi]^3$ and its 8-octant
   folding `analyticWindingG0_eq_sum_octants` via $k_\mu \mapsto \sin k_\mu$.
2. Uniform denominator positivity `octantDenom_min_pos`, Lebesgue integrability
   `octantIntegrand_integrableOn`, Fubini reduction `octantIntegrand_triple_integral_eq`, and
   shell exhaustion `tendsto_integral_shellSet_octantIntegrand`.

All results are proven under standard Lean axioms inside `namespace Papers.arxiv_2403_05291`.
-/

public section

namespace Papers.arxiv_2403_05291

open Complex Matrix MeasureTheory Set
open scoped Real

/-- Continuum three-dimensional winding number $W_3[g_0] = \frac{1}{24\pi^2}
\int_{[-\pi, \pi]^3} \mathrm{Tr}[(g_0^{-1}\mathrm{d}g_0)^3]$ on the Brillouin zone torus
(Section III). -/
noncomputable def analyticWindingG0 (t m : ℝ) : ℝ :=
  ∫ kx in (-Real.pi)..Real.pi, ∫ ky in (-Real.pi)..Real.pi, ∫ kz in (-Real.pi)..Real.pi,
    modelG0WindingIntegrand t m kx ky kz

theorem analyticWindingG0_def (t m : ℝ) :
    analyticWindingG0 t m =
      ∫ kx in (-Real.pi)..Real.pi, ∫ ky in (-Real.pi)..Real.pi, ∫ kz in (-Real.pi)..Real.pi,
        modelG0WindingIntegrand t m kx ky kz := by rfl

/-- Octant sign $\pm 1$ indexing the eight Brillouin-zone octants. -/
def signOctant (b : Bool) : ℝ := if b then 1 else -1

theorem signOctant_def (b : Bool) : signOctant b = if b then 1 else -1 := by rfl

private noncomputable def shiftOctant (b : Bool) : ℝ := if b then 0 else Real.pi

lemma signOctant_sq (b : Bool) : signOctant b ^ 2 = 1 := by
  cases b <;> simp [signOctant]

private lemma cos_shiftOctant_add (b : Bool) (θ : ℝ) :
    Real.cos (shiftOctant b + θ) = signOctant b * Real.cos θ := by
  cases b <;> simp [shiftOctant, signOctant, add_comm, Real.cos_add_pi]

private lemma sin_shiftOctant_add (b : Bool) (θ : ℝ) :
    Real.sin (shiftOctant b + θ) = signOctant b * Real.sin θ := by
  cases b <;> simp [shiftOctant, signOctant, add_comm, Real.sin_add_pi]

private lemma modelG0WindingIntegrand_continuous {t m : ℝ}
    (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ)) :
    Continuous fun p : ℝ × ℝ × ℝ ↦ modelG0WindingIntegrand t m p.1 p.2.1 p.2.2 := by
  have hnorm : Continuous fun p : ℝ × ℝ × ℝ ↦ modelG0NormSq t m p.1 p.2.1 p.2.2 := by
    simp only [modelG0NormSq_def]; fun_prop
  have heq : (fun p : ℝ × ℝ × ℝ ↦ modelG0WindingIntegrand t m p.1 p.2.1 p.2.2) =
      fun p ↦ (t ^ 3 / (2 * Real.pi ^ 2)) *
        (m * Real.cos p.1 * Real.cos p.2.1 * Real.cos p.2.2 +
          Real.cos p.2.1 * Real.cos p.2.2 + Real.cos p.1 * Real.cos p.2.2 +
          Real.cos p.1 * Real.cos p.2.1) / (modelG0NormSq t m p.1 p.2.1 p.2.2) ^ 2 := by
    ext p; exact modelG0WindingIntegrand_def t m p.1 p.2.1 p.2.2
  rw [heq]
  exact Continuous.div (by fun_prop) (hnorm.pow 2)
    (fun p ↦ pow_ne_zero 2 (modelG0NormSq_pos ht hm p.1 p.2.1 p.2.2).ne')

private lemma integral_eq_half_pi_sum_of_periodic {f : ℝ → ℝ}
    (hf : ∀ x, f (x + 2 * Real.pi) = f x) (hcont : Continuous f) :
    (∫ x in (-Real.pi)..Real.pi, f x) =
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), f θ) +
        (∫ θ in (-Real.pi / 2)..(Real.pi / 2), f (Real.pi + θ)) := by
  have h1 : (∫ x in (-Real.pi)..Real.pi, f x) =
      (∫ x in (-Real.pi)..(-Real.pi / 2), f x) + (∫ x in (-Real.pi / 2)..Real.pi, f x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hshift : (∫ x in (-Real.pi)..(-Real.pi / 2), f x) =
      ∫ x in Real.pi..(3 * Real.pi / 2), f x := by
    have hcomp := intervalIntegral.integral_comp_add_right (a := -Real.pi) (b := -Real.pi / 2)
      f (2 * Real.pi)
    simp only [hf] at hcomp
    convert hcomp using 2 <;> ring
  have h2 : (∫ x in (-Real.pi / 2)..Real.pi, f x) + (∫ x in Real.pi..(3 * Real.pi / 2), f x) =
      ∫ x in (-Real.pi / 2)..(3 * Real.pi / 2), f x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have h3 : (∫ x in (-Real.pi / 2)..(3 * Real.pi / 2), f x) =
      (∫ x in (-Real.pi / 2)..(Real.pi / 2), f x) +
        (∫ x in (Real.pi / 2)..(3 * Real.pi / 2), f x) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hpi : (∫ θ in (-Real.pi / 2)..(Real.pi / 2), f (Real.pi + θ)) =
      ∫ x in (Real.pi / 2)..(3 * Real.pi / 2), f x := by
    have hcomp := intervalIntegral.integral_comp_add_left (a := -Real.pi / 2) (b := Real.pi / 2)
      f Real.pi
    convert hcomp using 2 <;> ring
  linarith

/-- Folded octant winding integrand on $(-1, 1)^3$ after substituting $u_\mu = \sin k_\mu$. -/
noncomputable def octantIntegrand (t m s₁ s₂ s₃ ux uy uz : ℝ) : ℝ :=
  (t ^ 3 / (2 * Real.pi ^ 2)) *
    (m + s₁ / Real.sqrt (1 - ux ^ 2) + s₂ / Real.sqrt (1 - uy ^ 2) +
      s₃ / Real.sqrt (1 - uz ^ 2)) /
    ((m + s₁ * Real.sqrt (1 - ux ^ 2) + s₂ * Real.sqrt (1 - uy ^ 2) +
        s₃ * Real.sqrt (1 - uz ^ 2)) ^ 2 +
      t ^ 2 * (ux ^ 2 + uy ^ 2 + uz ^ 2)) ^ 2

theorem octantIntegrand_def (t m s₁ s₂ s₃ ux uy uz : ℝ) :
    octantIntegrand t m s₁ s₂ s₃ ux uy uz =
      (t ^ 3 / (2 * Real.pi ^ 2)) *
        (m + s₁ / Real.sqrt (1 - ux ^ 2) + s₂ / Real.sqrt (1 - uy ^ 2) +
          s₃ / Real.sqrt (1 - uz ^ 2)) /
        ((m + s₁ * Real.sqrt (1 - ux ^ 2) + s₂ * Real.sqrt (1 - uy ^ 2) +
            s₃ * Real.sqrt (1 - uz ^ 2)) ^ 2 +
          t ^ 2 * (ux ^ 2 + uy ^ 2 + uz ^ 2)) ^ 2 := by rfl

private lemma integral_sin_subst {g : ℝ → ℝ} :
    (∫ θ in (-Real.pi / 2)..(Real.pi / 2), g (Real.sin θ) * Real.cos θ) =
      ∫ u in (-1 : ℝ)..1, g u := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := -Real.pi / 2) (b := Real.pi / 2) (f := Real.sin) (f' := Real.cos) (g := g)
    Real.continuous_sin.continuousOn
    (fun x _ ↦ Real.hasDerivAt_sin x)
    (fun x hx ↦ by
      rw [min_eq_left (by linarith [Real.pi_pos]),
        max_eq_right (by linarith [Real.pi_pos])] at hx
      exact (Real.cos_pos_of_mem_Ioo (by
        have h1 : -(Real.pi / 2) < x := by linarith [hx.1]
        exact ⟨h1, hx.2⟩)).le)
  simpa [neg_div, Real.sin_neg, Real.sin_pi_div_two] using h

private lemma integral_eq_sum_bool_half_pi {f : ℝ → ℝ}
    (hf : ∀ x, f (x + 2 * Real.pi) = f x) (hcont : Continuous f) :
    (∫ x in (-Real.pi)..Real.pi, f x) =
      ∑ b : Bool, ∫ θ in (-Real.pi / 2)..(Real.pi / 2), f (shiftOctant b + θ) := by
  rw [integral_eq_half_pi_sum_of_periodic hf hcont, Fintype.sum_bool]
  simp only [shiftOctant, ↓reduceIte, Bool.false_eq_true, zero_add]

lemma analyticWindingG0_eq_sum_octants {t m : ℝ}
    (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ)) :
    analyticWindingG0 t m =
      ∑ bx : Bool, ∑ by_ : Bool, ∑ bz : Bool,
        signOctant bx * signOctant by_ * signOctant bz *
          ∫ ux in (-1 : ℝ)..1, ∫ uy in (-1 : ℝ)..1, ∫ uz in (-1 : ℝ)..1,
            octantIntegrand t m (signOctant bx) (signOctant by_) (signOctant bz) ux uy uz := by
  have hcont := modelG0WindingIntegrand_continuous ht hm
  have hper_x (kx ky kz : ℝ) :
      modelG0WindingIntegrand t m (kx + 2 * Real.pi) ky kz =
        modelG0WindingIntegrand t m kx ky kz := by
    simp only [modelG0WindingIntegrand_def, modelG0NormSq_def,
      Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hper_y (kx ky kz : ℝ) :
      modelG0WindingIntegrand t m kx (ky + 2 * Real.pi) kz =
        modelG0WindingIntegrand t m kx ky kz := by
    simp only [modelG0WindingIntegrand_def, modelG0NormSq_def,
      Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hper_z (kx ky kz : ℝ) :
      modelG0WindingIntegrand t m kx ky (kz + 2 * Real.pi) =
        modelG0WindingIntegrand t m kx ky kz := by
    simp only [modelG0WindingIntegrand_def, modelG0NormSq_def,
      Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hcont_yz : Continuous fun p : ℝ × ℝ ↦
      ∫ kz in (-Real.pi)..Real.pi, modelG0WindingIntegrand t m p.1 p.2 kz :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) kz ↦ modelG0WindingIntegrand t m p.1 p.2 kz)
      (hcont.comp (f := fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2, q.2)) (by fun_prop))
      (-Real.pi) Real.pi
  have hcont_x : Continuous fun kx : ℝ ↦
      ∫ ky in (-Real.pi)..Real.pi, ∫ kz in (-Real.pi)..Real.pi,
        modelG0WindingIntegrand t m kx ky kz :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun kx ky ↦ ∫ kz in (-Real.pi)..Real.pi, modelG0WindingIntegrand t m kx ky kz)
      hcont_yz (-Real.pi) Real.pi
  have hcont_z_half (bx by_ bz : Bool) : Continuous fun p : ℝ × ℝ ↦
      ∫ θz in (-Real.pi / 2)..(Real.pi / 2),
        modelG0WindingIntegrand t m
          (shiftOctant bx + p.1) (shiftOctant by_ + p.2) (shiftOctant bz + θz) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) θz ↦ modelG0WindingIntegrand t m
        (shiftOctant bx + p.1) (shiftOctant by_ + p.2) (shiftOctant bz + θz))
      (hcont.comp (f := fun q : (ℝ × ℝ) × ℝ ↦
        (shiftOctant bx + q.1.1, shiftOctant by_ + q.1.2, shiftOctant bz + q.2)) (by fun_prop))
      (-Real.pi / 2) (Real.pi / 2)
  have hx_fold :
      analyticWindingG0 t m =
        ∑ bx : Bool, ∫ θx in (-Real.pi / 2)..(Real.pi / 2),
          ∫ ky in (-Real.pi)..Real.pi, ∫ kz in (-Real.pi)..Real.pi,
            modelG0WindingIntegrand t m (shiftOctant bx + θx) ky kz := by
    rw [analyticWindingG0_def]
    exact integral_eq_sum_bool_half_pi (fun kx ↦ by simp only [hper_x]) hcont_x
  have hy_fold (bx : Bool) :
      (∫ θx in (-Real.pi / 2)..(Real.pi / 2),
        ∫ ky in (-Real.pi)..Real.pi, ∫ kz in (-Real.pi)..Real.pi,
          modelG0WindingIntegrand t m (shiftOctant bx + θx) ky kz) =
      ∑ by_ : Bool, ∫ θx in (-Real.pi / 2)..(Real.pi / 2),
        ∫ θy in (-Real.pi / 2)..(Real.pi / 2), ∫ kz in (-Real.pi)..Real.pi,
          modelG0WindingIntegrand t m (shiftOctant bx + θx) (shiftOctant by_ + θy) kz := by
    have hcongr :
        (∫ θx in (-Real.pi / 2)..(Real.pi / 2),
          ∫ ky in (-Real.pi)..Real.pi, ∫ kz in (-Real.pi)..Real.pi,
            modelG0WindingIntegrand t m (shiftOctant bx + θx) ky kz) =
        ∫ θx in (-Real.pi / 2)..(Real.pi / 2),
          ∑ by_ : Bool, ∫ θy in (-Real.pi / 2)..(Real.pi / 2), ∫ kz in (-Real.pi)..Real.pi,
            modelG0WindingIntegrand t m (shiftOctant bx + θx) (shiftOctant by_ + θy) kz := by
      refine intervalIntegral.integral_congr fun θx _ ↦ ?_
      exact integral_eq_sum_bool_half_pi (fun ky ↦ by simp only [hper_y])
        (hcont_yz.comp (continuous_const.prodMk continuous_id))
    rw [hcongr]
    refine intervalIntegral.integral_finsetSum fun by_ _ ↦ ?_
    refine Continuous.intervalIntegrable ?_ _ _
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θx θy ↦ ∫ kz in (-Real.pi)..Real.pi,
        modelG0WindingIntegrand t m (shiftOctant bx + θx) (shiftOctant by_ + θy) kz)
      (hcont_yz.comp ((continuous_const.add continuous_fst).prodMk
        (continuous_const.add continuous_snd)))
      (-Real.pi / 2) (Real.pi / 2)
  have hz_fold (bx by_ : Bool) :
      (∫ θx in (-Real.pi / 2)..(Real.pi / 2),
        ∫ θy in (-Real.pi / 2)..(Real.pi / 2), ∫ kz in (-Real.pi)..Real.pi,
          modelG0WindingIntegrand t m (shiftOctant bx + θx) (shiftOctant by_ + θy) kz) =
      ∑ bz : Bool, ∫ θx in (-Real.pi / 2)..(Real.pi / 2),
        ∫ θy in (-Real.pi / 2)..(Real.pi / 2), ∫ θz in (-Real.pi / 2)..(Real.pi / 2),
          modelG0WindingIntegrand t m
            (shiftOctant bx + θx) (shiftOctant by_ + θy) (shiftOctant bz + θz) := by
    have hcongr1 :
        (∫ θx in (-Real.pi / 2)..(Real.pi / 2),
          ∫ θy in (-Real.pi / 2)..(Real.pi / 2), ∫ kz in (-Real.pi)..Real.pi,
            modelG0WindingIntegrand t m (shiftOctant bx + θx) (shiftOctant by_ + θy) kz) =
        ∫ θx in (-Real.pi / 2)..(Real.pi / 2),
          ∑ bz : Bool, ∫ θy in (-Real.pi / 2)..(Real.pi / 2),
            ∫ θz in (-Real.pi / 2)..(Real.pi / 2),
              modelG0WindingIntegrand t m
                (shiftOctant bx + θx) (shiftOctant by_ + θy) (shiftOctant bz + θz) := by
      refine intervalIntegral.integral_congr fun θx _ ↦ ?_
      have hcongr2 :
          (∫ θy in (-Real.pi / 2)..(Real.pi / 2), ∫ kz in (-Real.pi)..Real.pi,
            modelG0WindingIntegrand t m (shiftOctant bx + θx) (shiftOctant by_ + θy) kz) =
          ∫ θy in (-Real.pi / 2)..(Real.pi / 2),
            ∑ bz : Bool, ∫ θz in (-Real.pi / 2)..(Real.pi / 2),
              modelG0WindingIntegrand t m
                (shiftOctant bx + θx) (shiftOctant by_ + θy) (shiftOctant bz + θz) := by
        refine intervalIntegral.integral_congr fun θy _ ↦ ?_
        exact integral_eq_sum_bool_half_pi (fun kz ↦ hper_z _ _ kz)
          (hcont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      rw [hcongr2]
      refine intervalIntegral.integral_finsetSum fun bz _ ↦ ?_
      exact ((hcont_z_half bx by_ bz).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [hcongr1]
    refine intervalIntegral.integral_finsetSum fun bz _ ↦ ?_
    refine Continuous.intervalIntegrable ?_ _ _
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θx θy ↦ ∫ θz in (-Real.pi / 2)..(Real.pi / 2),
        modelG0WindingIntegrand t m
          (shiftOctant bx + θx) (shiftOctant by_ + θy) (shiftOctant bz + θz))
      (hcont_z_half bx by_ bz) (-Real.pi / 2) (Real.pi / 2)
  have ae_Ioo : ∀ᵐ θ ∂volume, θ ∈ uIoc (-Real.pi / 2) (Real.pi / 2) →
      θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
    rw [uIoc_of_le (by linarith [Real.pi_pos])]
    have hne : ∀ᵐ θ ∂volume, θ ≠ Real.pi / 2 := ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hne] with θ hθ hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hθ⟩
  have hoct (bx by_ bz : Bool) :
      (∫ θx in (-Real.pi / 2)..(Real.pi / 2),
        ∫ θy in (-Real.pi / 2)..(Real.pi / 2),
        ∫ θz in (-Real.pi / 2)..(Real.pi / 2),
          modelG0WindingIntegrand t m
            (shiftOctant bx + θx) (shiftOctant by_ + θy) (shiftOctant bz + θz)) =
      signOctant bx * signOctant by_ * signOctant bz *
        ∫ ux in (-1 : ℝ)..1, ∫ uy in (-1 : ℝ)..1, ∫ uz in (-1 : ℝ)..1,
          octantIntegrand t m (signOctant bx) (signOctant by_) (signOctant bz) ux uy uz := by
    have hpt (θx θy θz : ℝ)
        (hx : θx ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
        (hy : θy ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
        (hz : θz ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
        modelG0WindingIntegrand t m
          (shiftOctant bx + θx) (shiftOctant by_ + θy) (shiftOctant bz + θz) =
        (signOctant bx * signOctant by_ * signOctant bz *
          octantIntegrand t m (signOctant bx) (signOctant by_) (signOctant bz)
            (Real.sin θx) (Real.sin θy) (Real.sin θz) *
          Real.cos θz) * Real.cos θy * Real.cos θx := by
      have hx' : θx ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hx.1], hx.2⟩
      have hy' : θy ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hy.1], hy.2⟩
      have hz' : θz ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hz.1], hz.2⟩
      have hcx : Real.sqrt (1 - Real.sin θx ^ 2) = Real.cos θx := by
        rw [← Real.cos_sq', Real.sqrt_sq (Real.cos_pos_of_mem_Ioo hx').le]
      have hcy : Real.sqrt (1 - Real.sin θy ^ 2) = Real.cos θy := by
        rw [← Real.cos_sq', Real.sqrt_sq (Real.cos_pos_of_mem_Ioo hy').le]
      have hcz : Real.sqrt (1 - Real.sin θz ^ 2) = Real.cos θz := by
        rw [← Real.cos_sq', Real.sqrt_sq (Real.cos_pos_of_mem_Ioo hz').le]
      have hcx_ne : Real.cos θx ≠ 0 := (Real.cos_pos_of_mem_Ioo hx').ne'
      have hcy_ne : Real.cos θy ≠ 0 := (Real.cos_pos_of_mem_Ioo hy').ne'
      have hcz_ne : Real.cos θz ≠ 0 := (Real.cos_pos_of_mem_Ioo hz').ne'
      have hden :
          modelG0NormSq t m (shiftOctant bx + θx) (shiftOctant by_ + θy)
              (shiftOctant bz + θz) ^ 2 =
            ((m + signOctant bx * Real.cos θx + signOctant by_ * Real.cos θy +
                signOctant bz * Real.cos θz) ^ 2 +
              t ^ 2 * (Real.sin θx ^ 2 + Real.sin θy ^ 2 + Real.sin θz ^ 2)) ^ 2 := by
        simp only [modelG0NormSq_def, cos_shiftOctant_add, sin_shiftOctant_add,
          mul_pow, signOctant_sq, one_mul]
      have hnum :
          m * (signOctant bx * Real.cos θx) * (signOctant by_ * Real.cos θy) *
              (signOctant bz * Real.cos θz) +
            (signOctant by_ * Real.cos θy) * (signOctant bz * Real.cos θz) +
            (signOctant bx * Real.cos θx) * (signOctant bz * Real.cos θz) +
            (signOctant bx * Real.cos θx) * (signOctant by_ * Real.cos θy) =
          signOctant bx * signOctant by_ * signOctant bz *
            (m + signOctant bx / Real.cos θx + signOctant by_ / Real.cos θy +
              signOctant bz / Real.cos θz) * Real.cos θz * Real.cos θy * Real.cos θx := by
        have hx2 := signOctant_sq bx
        have hy2 := signOctant_sq by_
        have hz2 := signOctant_sq bz
        field_simp [hcx_ne, hcy_ne, hcz_ne]
        ring_nf
        simp only [hx2, hy2, hz2]
        ring
      calc modelG0WindingIntegrand t m
            (shiftOctant bx + θx) (shiftOctant by_ + θy) (shiftOctant bz + θz)
          = (t ^ 3 / (2 * Real.pi ^ 2)) *
              (m * (signOctant bx * Real.cos θx) * (signOctant by_ * Real.cos θy) *
                  (signOctant bz * Real.cos θz) +
                (signOctant by_ * Real.cos θy) * (signOctant bz * Real.cos θz) +
                (signOctant bx * Real.cos θx) * (signOctant bz * Real.cos θz) +
                (signOctant bx * Real.cos θx) * (signOctant by_ * Real.cos θy)) /
              modelG0NormSq t m (shiftOctant bx + θx) (shiftOctant by_ + θy)
                (shiftOctant bz + θz) ^ 2 := by
            simp only [modelG0WindingIntegrand_def, cos_shiftOctant_add]
        _ = (t ^ 3 / (2 * Real.pi ^ 2)) *
              (signOctant bx * signOctant by_ * signOctant bz *
                (m + signOctant bx / Real.cos θx + signOctant by_ / Real.cos θy +
                  signOctant bz / Real.cos θz) *
                Real.cos θz * Real.cos θy * Real.cos θx) /
              ((m + signOctant bx * Real.cos θx + signOctant by_ * Real.cos θy +
                  signOctant bz * Real.cos θz) ^ 2 +
                t ^ 2 * (Real.sin θx ^ 2 + Real.sin θy ^ 2 + Real.sin θz ^ 2)) ^ 2 := by
            rw [hnum, hden]
        _ = (signOctant bx * signOctant by_ * signOctant bz *
              octantIntegrand t m (signOctant bx) (signOctant by_) (signOctant bz)
                (Real.sin θx) (Real.sin θy) (Real.sin θz) *
              Real.cos θz) * Real.cos θy * Real.cos θx := by
            simp only [octantIntegrand_def, hcx, hcy, hcz]; ring
    have hz_step (θx θy : ℝ)
        (hx : θx ∈ Ioo (-Real.pi / 2) (Real.pi / 2))
        (hy : θy ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
        (∫ θz in (-Real.pi / 2)..(Real.pi / 2),
          modelG0WindingIntegrand t m
            (shiftOctant bx + θx) (shiftOctant by_ + θy) (shiftOctant bz + θz)) =
        (signOctant bx * signOctant by_ * signOctant bz *
          ∫ uz in (-1 : ℝ)..1,
            octantIntegrand t m (signOctant bx) (signOctant by_) (signOctant bz)
              (Real.sin θx) (Real.sin θy) uz) * Real.cos θy * Real.cos θx := by
      have hcongr :
          (∫ θz in (-Real.pi / 2)..(Real.pi / 2),
            modelG0WindingIntegrand t m
              (shiftOctant bx + θx) (shiftOctant by_ + θy) (shiftOctant bz + θz)) =
          ∫ θz in (-Real.pi / 2)..(Real.pi / 2),
            (signOctant bx * signOctant by_ * signOctant bz *
              octantIntegrand t m (signOctant bx) (signOctant by_) (signOctant bz)
                (Real.sin θx) (Real.sin θy) (Real.sin θz) * Real.cos θy * Real.cos θx) *
              Real.cos θz := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_Ioo] with θz hmem hz
        rw [hpt θx θy θz hx hy (hmem hz)]
        ring
      rw [hcongr, integral_sin_subst (g := fun uz ↦
        signOctant bx * signOctant by_ * signOctant bz *
          octantIntegrand t m (signOctant bx) (signOctant by_) (signOctant bz)
            (Real.sin θx) (Real.sin θy) uz * Real.cos θy * Real.cos θx)]
      simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    have hy_step' (θx : ℝ) (hx : θx ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
        (∫ θy in (-Real.pi / 2)..(Real.pi / 2),
          ∫ θz in (-Real.pi / 2)..(Real.pi / 2),
            modelG0WindingIntegrand t m
              (shiftOctant bx + θx) (shiftOctant by_ + θy) (shiftOctant bz + θz)) =
        (signOctant bx * signOctant by_ * signOctant bz *
          ∫ uy in (-1 : ℝ)..1, ∫ uz in (-1 : ℝ)..1,
            octantIntegrand t m (signOctant bx) (signOctant by_) (signOctant bz)
              (Real.sin θx) uy uz) * Real.cos θx := by
      have hcongr :
          (∫ θy in (-Real.pi / 2)..(Real.pi / 2),
            ∫ θz in (-Real.pi / 2)..(Real.pi / 2),
              modelG0WindingIntegrand t m
                (shiftOctant bx + θx) (shiftOctant by_ + θy) (shiftOctant bz + θz)) =
          ∫ θy in (-Real.pi / 2)..(Real.pi / 2),
            ((signOctant bx * signOctant by_ * signOctant bz *
              ∫ uz in (-1 : ℝ)..1,
                octantIntegrand t m (signOctant bx) (signOctant by_) (signOctant bz)
                  (Real.sin θx) (Real.sin θy) uz) * Real.cos θx) * Real.cos θy := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [ae_Ioo] with θy hmem hy
        rw [hz_step θx θy hx (hmem hy)]
        ring
      rw [hcongr, integral_sin_subst (g := fun uy ↦
        (signOctant bx * signOctant by_ * signOctant bz *
          ∫ uz in (-1 : ℝ)..1,
            octantIntegrand t m (signOctant bx) (signOctant by_) (signOctant bz)
              (Real.sin θx) uy uz) * Real.cos θx)]
      simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    have hx_step' :
        (∫ θx in (-Real.pi / 2)..(Real.pi / 2),
          ∫ θy in (-Real.pi / 2)..(Real.pi / 2),
          ∫ θz in (-Real.pi / 2)..(Real.pi / 2),
            modelG0WindingIntegrand t m
              (shiftOctant bx + θx) (shiftOctant by_ + θy) (shiftOctant bz + θz)) =
        ∫ θx in (-Real.pi / 2)..(Real.pi / 2),
          (signOctant bx * signOctant by_ * signOctant bz *
            ∫ uy in (-1 : ℝ)..1, ∫ uz in (-1 : ℝ)..1,
              octantIntegrand t m (signOctant bx) (signOctant by_) (signOctant bz)
                (Real.sin θx) uy uz) * Real.cos θx := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_Ioo] with θx hmem hx
      exact hy_step' θx (hmem hx)
    rw [hx_step', integral_sin_subst (g := fun ux ↦
      signOctant bx * signOctant by_ * signOctant bz *
        ∫ uy in (-1 : ℝ)..1, ∫ uz in (-1 : ℝ)..1,
          octantIntegrand t m (signOctant bx) (signOctant by_) (signOctant bz) ux uy uz),
      intervalIntegral.integral_const_mul]
  rw [hx_fold]
  simp_rw [hy_fold, hz_fold, hoct]

/-- Open-closed coordinate cube $(-b, b]^3 \subset \mathbb{R}^3$. -/
noncomputable def cubeIoc (b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioc (-b) b ×ˢ Ioc (-b) b ×ˢ Ioc (-b) b

theorem cubeIoc_def (b : ℝ) :
    cubeIoc b = Ioc (-b) b ×ˢ Ioc (-b) b ×ˢ Ioc (-b) b := by rfl

/-- Cubic shell $(-b, b]^3 \setminus (-\delta, \delta]^3$ excised around the origin. -/
noncomputable def shellSet (b δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  cubeIoc b \ cubeIoc δ

theorem shellSet_def (b δ : ℝ) :
    shellSet b δ = cubeIoc b \ cubeIoc δ := by rfl

lemma octantDenom_min_pos {t m s₁ s₂ s₃ : ℝ}
    (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ))
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ u ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      c₀ ≤ ((m + s₁ * Real.sqrt (1 - u.1 ^ 2) + s₂ * Real.sqrt (1 - u.2.1 ^ 2) +
        s₃ * Real.sqrt (1 - u.2.2 ^ 2)) ^ 2 +
        t ^ 2 * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)) ^ 2 := by
  let D : (ℝ × ℝ × ℝ) → ℝ := fun u ↦
    ((m + s₁ * Real.sqrt (1 - u.1 ^ 2) + s₂ * Real.sqrt (1 - u.2.1 ^ 2) +
      s₃ * Real.sqrt (1 - u.2.2 ^ 2)) ^ 2 + t ^ 2 * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)) ^ 2
  have hcomp : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hne : (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1).Nonempty :=
    ⟨(0, 0, 0), by simp⟩
  have hcont : Continuous D := by unfold D; fun_prop
  obtain ⟨u₀, _, hu₀⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  refine ⟨D u₀, ?_, fun u hu ↦ hu₀ hu⟩
  have hpos_inner : 0 < (m + s₁ * Real.sqrt (1 - u₀.1 ^ 2) + s₂ * Real.sqrt (1 - u₀.2.1 ^ 2) +
      s₃ * Real.sqrt (1 - u₀.2.2 ^ 2)) ^ 2 + t ^ 2 * (u₀.1 ^ 2 + u₀.2.1 ^ 2 + u₀.2.2 ^ 2) := by
    refine lt_of_le_of_ne (by positivity) fun heq ↦ hm ?_
    have hd0 : m + s₁ * Real.sqrt (1 - u₀.1 ^ 2) + s₂ * Real.sqrt (1 - u₀.2.1 ^ 2) +
        s₃ * Real.sqrt (1 - u₀.2.2 ^ 2) = 0 := by nlinarith
    have hu_sq : u₀.1 ^ 2 + u₀.2.1 ^ 2 + u₀.2.2 ^ 2 = 0 := by
      have htu : t ^ 2 * (u₀.1 ^ 2 + u₀.2.1 ^ 2 + u₀.2.2 ^ 2) = 0 := by
        rw [hd0] at heq
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at heq
        exact heq.symm
      exact (mul_eq_zero.mp htu).resolve_left (pow_ne_zero 2 ht)
    have hx0 : u₀.1 = 0 := by nlinarith [sq_nonneg u₀.1, sq_nonneg u₀.2.1, sq_nonneg u₀.2.2]
    have hy0 : u₀.2.1 = 0 := by nlinarith [sq_nonneg u₀.1, sq_nonneg u₀.2.1, sq_nonneg u₀.2.2]
    have hz0 : u₀.2.2 = 0 := by nlinarith [sq_nonneg u₀.1, sq_nonneg u₀.2.1, sq_nonneg u₀.2.2]
    rw [hx0, hy0, hz0] at hd0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.sqrt_one, mul_one] at hd0
    rcases sq_eq_one_iff.mp hs₁ with h1 | h1 <;>
      rcases sq_eq_one_iff.mp hs₂ with h2 | h2 <;>
      rcases sq_eq_one_iff.mp hs₃ with h3 | h3 <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    · left; linarith
    · right; left; linarith
    · right; left; linarith
    · right; right; left; linarith
    · right; left; linarith
    · right; right; left; linarith
    · right; right; left; linarith
    · right; right; right; linarith
  exact pow_pos hpos_inner 2

private lemma integrableOn_inv_sqrt_one_sub_sq :
    IntegrableOn (fun u : ℝ ↦ (Real.sqrt (1 - u ^ 2))⁻¹) (Icc (-1) 1) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ (Real.sqrt (1 - u ^ 2))⁻¹) (Ioc (-1) 1) := by
    have h := intervalIntegral.integrableOn_deriv_of_nonneg
      (a := -1) (b := 1) (g := Real.arcsin) (g' := fun u ↦ (Real.sqrt (1 - u ^ 2))⁻¹)
      Real.continuous_arcsin.continuousOn
      (fun u hu ↦ by simpa [one_div] using Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne)
      (fun u _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact h
  exact h1.congr_set_ae Ioc_ae_eq_Icc.symm

lemma octantIntegrand_integrableOn {t m s₁ s₂ s₃ : ℝ}
    (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ))
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) :
    IntegrableOn (fun u : ℝ × ℝ × ℝ ↦ octantIntegrand t m s₁ s₂ s₃ u.1 u.2.1 u.2.2)
      (Icc (-1) 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  let Q : Set (ℝ × ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1
  let Q₀ : Set (ℝ × ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (-1) 1 ×ˢ Ioo (-1) 1
  obtain ⟨c₀, hc₀, hmin⟩ := octantDenom_min_pos ht hm hs₁ hs₂ hs₃
  have hae1 : (Icc (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioo (-1) 1 := Ioo_ae_eq_Icc.symm
  have hae2 : (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume]
      (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 : Set (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq hae1 hae1
  have hae : Q =ᵐ[volume] Q₀ := by
    change (Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : Set (ℝ × ℝ × ℝ)) =ᵐ[volume]
      (Ioo (-1 : ℝ) 1 ×ˢ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) : Set (ℝ × ℝ × ℝ))
    rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq hae1 hae2
  have hcont : ContinuousOn
      (fun u : ℝ × ℝ × ℝ ↦ octantIntegrand t m s₁ s₂ s₃ u.1 u.2.1 u.2.2) Q₀ := by
    unfold octantIntegrand
    refine ContinuousOn.div ?_ ?_ fun u hu ↦
      (lt_of_lt_of_le hc₀ (hmin u ⟨Ioo_subset_Icc_self hu.1,
        Ioo_subset_Icc_self hu.2.1, Ioo_subset_Icc_self hu.2.2⟩)).ne'
    · refine continuousOn_const.mul (((continuousOn_const.add ?_).add ?_).add ?_)
      · refine continuousOn_const.div ?_ fun u hu ↦
          (Real.sqrt_pos.mpr (by nlinarith [hu.1.1, hu.1.2])).ne'
        fun_prop
      · refine continuousOn_const.div ?_ fun u hu ↦
          (Real.sqrt_pos.mpr (by nlinarith [hu.2.1.1, hu.2.1.2])).ne'
        fun_prop
      · refine continuousOn_const.div ?_ fun u hu ↦
          (Real.sqrt_pos.mpr (by nlinarith [hu.2.2.1, hu.2.2.2])).ne'
        fun_prop
    · fun_prop
  have haesm : AEStronglyMeasurable
      (fun u : ℝ × ℝ × ℝ ↦ octantIntegrand t m s₁ s₂ s₃ u.1 u.2.1 u.2.2) (volume.restrict Q) := by
    rw [Measure.restrict_congr_set hae]
    exact hcont.aestronglyMeasurable
      (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
  have h1d := integrableOn_inv_sqrt_one_sub_sq
  have hdom : IntegrableOn (fun u : ℝ × ℝ × ℝ ↦
      (|t| ^ 3 / (2 * Real.pi ^ 2 * c₀)) *
        (|m| + (Real.sqrt (1 - u.1 ^ 2))⁻¹ +
          (Real.sqrt (1 - u.2.1 ^ 2))⁻¹ + (Real.sqrt (1 - u.2.2 ^ 2))⁻¹)) Q := by
    have instFin : IsFiniteMeasure (volume.restrict (Icc (-1 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    have hrest : volume.restrict Q =
        (volume.restrict (Icc (-1 : ℝ) 1)).prod
          ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
      simp only [Q, Measure.volume_eq_prod, Measure.prod_restrict]
    unfold IntegrableOn
    rw [hrest]
    refine Integrable.const_mul ?_ _
    refine (((integrable_const _).add (h1d.comp_fst _)).add
      ((h1d.comp_fst (volume.restrict (Icc (-1 : ℝ) 1))).comp_snd _)).add
      ((h1d.comp_snd (volume.restrict (Icc (-1 : ℝ) 1))).comp_snd _)
  refine hdom.mono' haesm ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod
    (measurableSet_Icc.prod measurableSet_Icc))] with u hu
  have hden := hmin u hu
  have hden_pos : 0 < ((m + s₁ * Real.sqrt (1 - u.1 ^ 2) + s₂ * Real.sqrt (1 - u.2.1 ^ 2) +
      s₃ * Real.sqrt (1 - u.2.2 ^ 2)) ^ 2 +
      t ^ 2 * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)) ^ 2 := lt_of_lt_of_le hc₀ hden
  have hs1_abs : |s₁| = 1 := by rcases sq_eq_one_iff.mp hs₁ with rfl | rfl <;> norm_num
  have hs2_abs : |s₂| = 1 := by rcases sq_eq_one_iff.mp hs₂ with rfl | rfl <;> norm_num
  have hs3_abs : |s₃| = 1 := by rcases sq_eq_one_iff.mp hs₃ with rfl | rfl <;> norm_num
  rw [Real.norm_eq_abs, octantIntegrand, abs_div, abs_mul, abs_div, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi ^ 2), abs_of_pos hden_pos]
  have hnum_le :
      |m + s₁ / Real.sqrt (1 - u.1 ^ 2) + s₂ / Real.sqrt (1 - u.2.1 ^ 2) +
        s₃ / Real.sqrt (1 - u.2.2 ^ 2)| ≤
      |m| + (Real.sqrt (1 - u.1 ^ 2))⁻¹ +
        (Real.sqrt (1 - u.2.1 ^ 2))⁻¹ + (Real.sqrt (1 - u.2.2 ^ 2))⁻¹ := by
    have h123 := abs_add_le
      (m + s₁ / Real.sqrt (1 - u.1 ^ 2) + s₂ / Real.sqrt (1 - u.2.1 ^ 2))
      (s₃ / Real.sqrt (1 - u.2.2 ^ 2))
    have h12 := abs_add_le (m + s₁ / Real.sqrt (1 - u.1 ^ 2)) (s₂ / Real.sqrt (1 - u.2.1 ^ 2))
    have h1 := abs_add_le m (s₁ / Real.sqrt (1 - u.1 ^ 2))
    have habs_terms :
        |s₁ / Real.sqrt (1 - u.1 ^ 2)| + |s₂ / Real.sqrt (1 - u.2.1 ^ 2)| +
          |s₃ / Real.sqrt (1 - u.2.2 ^ 2)| =
        (Real.sqrt (1 - u.1 ^ 2))⁻¹ +
          (Real.sqrt (1 - u.2.1 ^ 2))⁻¹ + (Real.sqrt (1 - u.2.2 ^ 2))⁻¹ := by
      simp only [abs_div, hs1_abs, hs2_abs, hs3_abs, one_div,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith
  calc |t| ^ 3 / (2 * Real.pi ^ 2) *
        |m + s₁ / Real.sqrt (1 - u.1 ^ 2) + s₂ / Real.sqrt (1 - u.2.1 ^ 2) +
          s₃ / Real.sqrt (1 - u.2.2 ^ 2)| /
        ((m + s₁ * Real.sqrt (1 - u.1 ^ 2) + s₂ * Real.sqrt (1 - u.2.1 ^ 2) +
            s₃ * Real.sqrt (1 - u.2.2 ^ 2)) ^ 2 +
          t ^ 2 * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)) ^ 2
    _ ≤ |t| ^ 3 / (2 * Real.pi ^ 2) *
          (|m| + (Real.sqrt (1 - u.1 ^ 2))⁻¹ +
            (Real.sqrt (1 - u.2.1 ^ 2))⁻¹ + (Real.sqrt (1 - u.2.2 ^ 2))⁻¹) / c₀ := by
        gcongr
    _ = (|t| ^ 3 / (2 * Real.pi ^ 2 * c₀)) *
          (|m| + (Real.sqrt (1 - u.1 ^ 2))⁻¹ +
            (Real.sqrt (1 - u.2.1 ^ 2))⁻¹ + (Real.sqrt (1 - u.2.2 ^ 2))⁻¹) := by ring

/-- Outer shell exhaustion radius sequence $b_n = 1 - 1/(n+3) \to 1^-$. -/
noncomputable def bSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 3)

theorem bSeq_def (n : ℕ) : bSeq n = 1 - 1 / ((n : ℝ) + 3) := by rfl

/-- Inner shell excision radius sequence $\delta_n = 1/(n+4) \to 0^+$. -/
noncomputable def δSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 4)

lemma bSeq_bounds (n : ℕ) : 0 < δSeq n ∧ δSeq n < bSeq n ∧ bSeq n < 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold bSeq δSeq
  refine ⟨by positivity, ?_, ?_⟩
  · have h1 : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  · linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]

lemma tendsto_bSeq : Filter.Tendsto bSeq Filter.atTop (nhds 1) := by
  have h : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop _ tendsto_natCast_atTop_atTop)
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [show bSeq = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 3) from funext bSeq_def]
  simpa using hsub

lemma tendsto_δSeq : Filter.Tendsto δSeq Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right Filter.atTop _ tendsto_natCast_atTop_atTop)

lemma octantIntegrand_triple_integral_eq {t m s₁ s₂ s₃ : ℝ}
    (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ))
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) :
    (∫ u in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        octantIntegrand t m s₁ s₂ s₃ u.1 u.2.1 u.2.2) =
      ∫ ux in (-1 : ℝ)..1, ∫ uy in (-1 : ℝ)..1, ∫ uz in (-1 : ℝ)..1,
        octantIntegrand t m s₁ s₂ s₃ ux uy uz := by
  have hint := octantIntegrand_integrableOn ht hm hs₁ hs₂ hs₃
  have hrest :
      volume.restrict (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
        (volume.restrict (Icc (-1 : ℝ) 1)).prod
          ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
    simp only [Measure.volume_eq_prod, Measure.prod_restrict]
  have hint' : Integrable
      (fun u : ℝ × ℝ × ℝ ↦ octantIntegrand t m s₁ s₂ s₃ u.1 u.2.1 u.2.2)
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1)))) := by
    unfold IntegrableOn at hint
    rwa [hrest] at hint
  rw [hrest, MeasureTheory.integral_prod _ hint']
  have hint_yz : ∀ᵐ ux ∂volume.restrict (Icc (-1 : ℝ) 1),
      Integrable (fun p : ℝ × ℝ ↦ octantIntegrand t m s₁ s₂ s₃ ux p.1 p.2)
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1))) :=
    hint'.prod_right_ae
  have hcongr :
      (∫ ux in Icc (-1 : ℝ) 1,
        ∫ p : ℝ × ℝ, octantIntegrand t m s₁ s₂ s₃ ux p.1 p.2
          ∂((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1)))) =
      ∫ ux in Icc (-1 : ℝ) 1,
        ∫ uy in Icc (-1 : ℝ) 1, ∫ uz in Icc (-1 : ℝ) 1,
          octantIntegrand t m s₁ s₂ s₃ ux uy uz := by
    refine integral_congr_ae ?_
    filter_upwards [hint_yz] with ux hux
    exact MeasureTheory.integral_prod _ hux
  rw [hcongr]
  simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc]

lemma tendsto_integral_shellSet_octantIntegrand {t m s₁ s₂ s₃ : ℝ}
    (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ))
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ u in shellSet (bSeq n) (δSeq n),
        octantIntegrand t m s₁ s₂ s₃ u.1 u.2.1 u.2.2)
      Filter.atTop
      (nhds (∫ u in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        octantIntegrand t m s₁ s₂ s₃ u.1 u.2.1 u.2.2)) := by
  let Q : Set (ℝ × ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let Q₀ : Set (ℝ × ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  let f : (ℝ × ℝ × ℝ) → ℝ := fun u ↦ octantIntegrand t m s₁ s₂ s₃ u.1 u.2.1 u.2.2
  have hint : IntegrableOn f Q := octantIntegrand_integrableOn ht hm hs₁ hs₂ hs₃
  have hshell_sub (n : ℕ) : shellSet (bSeq n) (δSeq n) ⊆ Q := by
    obtain ⟨hδ0, hδb, hb1⟩ := bSeq_bounds n
    intro u hu
    rcases hu with ⟨⟨hx, hy, hz⟩, _⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  have hmeas_shell (n : ℕ) : MeasurableSet (shellSet (bSeq n) (δSeq n)) :=
    (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)).diff
      (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  have heq (n : ℕ) :
      (∫ u in shellSet (bSeq n) (δSeq n), f u) =
        ∫ u in Q, (shellSet (bSeq n) (δSeq n)).indicator f u := by
    rw [← integral_indicator (hmeas_shell n), ← integral_indicator
      (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)),
      Set.indicator_indicator, Set.inter_eq_right.mpr (hshell_sub n)]
  have hfn_eq : (fun n : ℕ ↦ ∫ u in shellSet (bSeq n) (δSeq n), f u) =
      fun n : ℕ ↦ ∫ u in Q, (shellSet (bSeq n) (δSeq n)).indicator f u := funext heq
  change Filter.Tendsto (fun n : ℕ ↦ ∫ u in shellSet (bSeq n) (δSeq n), f u)
    Filter.atTop (nhds (∫ u in Q, f u))
  rw [hfn_eq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖f u‖)
    (Filter.Eventually.of_forall fun n ↦ hint.aestronglyMeasurable.indicator (hmeas_shell n))
    (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun u ↦
      norm_indicator_le_norm_self f u)
    hint.norm ?_
  have hae_Q₀ : ∀ᵐ u ∂volume.restrict Q, u ∈ Q₀ := by
    rw [ae_restrict_iff' (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))]
    have hae1 : (Icc (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioo (-1) 1 := Ioo_ae_eq_Icc.symm
    have hae2 : (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume]
        (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 : Set (ℝ × ℝ)) := by
      rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq hae1 hae1
    have hae3 : Q =ᵐ[volume] Q₀ := by
      change (Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : Set (ℝ × ℝ × ℝ)) =ᵐ[volume]
        (Ioo (-1 : ℝ) 1 ×ˢ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) : Set (ℝ × ℝ × ℝ))
      rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq hae1 hae2
    have hdiff0 : volume (Q \ Q₀) = 0 := (ae_eq_set.mp hae3).1
    filter_upwards [compl_mem_ae_iff.mpr hdiff0] with u hu hQ
    by_contra hnot
    exact hu ⟨hQ, hnot⟩
  have hae_ne0 : ∀ᵐ u ∂volume.restrict Q, u ≠ (0, 0, 0) := by
    rw [ae_restrict_iff' (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))]
    have h0 : volume ({((0 : ℝ), (0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ × ℝ)) = 0 := by
      have hset : ({((0 : ℝ), (0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ × ℝ)) =
          ({0} : Set ℝ) ×ˢ ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) := by
        ext ⟨x, y, z⟩; simp [Prod.ext_iff]
      rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr h0] with u hu _
    simpa using hu
  filter_upwards [hae_Q₀, hae_ne0] with u hu₀ hu_ne0
  have hmax_pos : 0 < max (|u.1|) (max (|u.2.1|) (|u.2.2|)) := by
    by_contra hle
    push Not at hle
    have h1 : |u.1| ≤ 0 := le_trans (le_max_left _ _) hle
    have h2 : |u.2.1| ≤ 0 := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hle)
    have h3 : |u.2.2| ≤ 0 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hle)
    exact hu_ne0 (Prod.ext (abs_nonpos_iff.mp h1)
      (Prod.ext (abs_nonpos_iff.mp h2) (abs_nonpos_iff.mp h3)))
  have hmax_lt1 : max (|u.1|) (max (|u.2.1|) (|u.2.2|)) < 1 :=
    max_lt (abs_lt.mpr hu₀.1) (max_lt (abs_lt.mpr hu₀.2.1) (abs_lt.mpr hu₀.2.2))
  have hev_b : ∀ᶠ n in Filter.atTop, max (|u.1|) (max (|u.2.1|) (|u.2.2|)) < bSeq n :=
    tendsto_bSeq.eventually (eventually_gt_nhds hmax_lt1)
  have hev_δ : ∀ᶠ n in Filter.atTop, δSeq n < max (|u.1|) (max (|u.2.1|) (|u.2.2|)) :=
    tendsto_δSeq.eventually (eventually_lt_nhds hmax_pos)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev_b, hev_δ] with n hnb hnδ
  have hmem_shell : u ∈ shellSet (bSeq n) (δSeq n) := by
    have hxb : |u.1| < bSeq n := lt_of_le_of_lt (le_max_left _ _) hnb
    have hyb : |u.2.1| < bSeq n :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hnb
    have hzb : |u.2.2| < bSeq n :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hnb
    refine ⟨⟨⟨(abs_lt.mp hxb).1, (abs_lt.mp hxb).2.le⟩,
      ⟨(abs_lt.mp hyb).1, (abs_lt.mp hyb).2.le⟩,
      ⟨(abs_lt.mp hzb).1, (abs_lt.mp hzb).2.le⟩⟩, ?_⟩
    intro hmem_δ
    rcases hmem_δ with ⟨hxδ, hyδ, hzδ⟩
    have hx_le : |u.1| ≤ δSeq n := abs_le.mpr ⟨hxδ.1.le, hxδ.2⟩
    have hy_le : |u.2.1| ≤ δSeq n := abs_le.mpr ⟨hyδ.1.le, hyδ.2⟩
    have hz_le : |u.2.2| ≤ δSeq n := abs_le.mpr ⟨hzδ.1.le, hzδ.2⟩
    linarith [max_le hx_le (max_le hy_le hz_le)]
  exact (Set.indicator_of_mem hmem_shell f).symm

end Papers.arxiv_2403_05291
