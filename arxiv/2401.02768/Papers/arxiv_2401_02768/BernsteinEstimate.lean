module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thalia D. Jeffres, Leonardo Solanilla,
   "Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact Case", arXiv:2401.02768v1,
   https://arxiv.org/abs/2401.02768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02768.HolderFramework

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Bernstein Gradient Estimate (Section 5)

Formalizes Section 5 of Jeffres & Solanilla (`arXiv:2401.02768`):
1. The linearized Bernstein operator `bernsteinOp u φ x t = -φ_t + φ_xx / (u (1 + u_x ^ 2) ^ (3/2))`
   and the exact identities `deriv_xt_eq_of_gcf_pde` (`L307`) and `bernsteinOp_one_add_sq_eq`
   (`L309`).
2. Completing the square (`bernsteinOp_one_add_sq_ge`, `L315`) and coercive strict inequalities
   (`bernsteinOp_one_add_sq_strict_gt`, `bernsteinOp_one_add_sq_strict_gt_of_le`, `L317–321`).
3. The repaired exponential weight `bernsteinWeightedGrad m u x t = exp (-t / (2 * m ^ 3)) *
   (1 + u_x ^ 2)` (`L322`), its strict subsolution property `bernsteinOp_weightedGrad_pos`, and
   the resulting gradient bounds on `[-R, R] × [0, T]` (`finiteInterval_bernstein_grad_bound`) and
   on `ℝ × [0, T]` (`wholeSpace_bernstein_grad_bound`) via Krylov's `cosh` barrier.

## Source correspondence

* Section 5 (`main.tex` L282–337): linearized operator `\overline{P}` (`L301`), mixed derivative
  (`L307`), `\overline{P}(1 + u_x^2)` (`L309`), completing the square (`L311–321`), weighted
  gradient bound (`L322–327`).
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff

/-! ### 1. Smooth Slice Derivatives, Schwarz Symmetry, and Half-Power Helpers -/

private lemma rpow_three_halves_eq {d : ℝ} (hd : 0 ≤ d) :
    d ^ (3 / 2 : ℝ) = (d ^ (1 / 2 : ℝ)) ^ 3 := by
  rw [← Real.rpow_natCast (d ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hd]
  congr 1; norm_num

private lemma rpow_five_halves_eq {d : ℝ} (hd : 0 ≤ d) :
    d ^ (5 / 2 : ℝ) = (d ^ (1 / 2 : ℝ)) ^ 5 := by
  rw [← Real.rpow_natCast (d ^ (1 / 2 : ℝ)) 5, ← Real.rpow_mul hd]
  congr 1; norm_num

private lemma rpow_half_sq_eq {d : ℝ} (hd : 0 ≤ d) :
    (d ^ (1 / 2 : ℝ)) ^ 2 = d := by
  rw [← Real.rpow_natCast (d ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hd]
  norm_num

private lemma contDiffAt_uncurry_eventually_three {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), ContDiffAt ℝ 3 (Function.uncurry u) p :=
  hu.eventually (by simp)

private lemma deriv_x_eq_fderiv_of_contDiffAt {u : ℝ → ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) p) :
    deriv (fun y ↦ u y p.2) p.1 = fderiv ℝ (Function.uncurry u) p (1, 0) := by
  have hd : DifferentiableAt ℝ (Function.uncurry u) p := hu.differentiableAt (by norm_num)
  exact (TauCeti.hasDerivAt_slice_left (u := Function.uncurry u) (s := p.1) (b := p.2) hd).deriv

private lemma deriv_t_eq_fderiv_of_contDiffAt {u : ℝ → ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) p) :
    deriv (u p.1) p.2 = fderiv ℝ (Function.uncurry u) p (0, 1) := by
  have hd : DifferentiableAt ℝ (Function.uncurry u) p := hu.differentiableAt (by norm_num)
  exact (TauCeti.hasDerivAt_slice_right (u := Function.uncurry u) (a := p.1) (t := p.2) hd).deriv

private lemma deriv_x_eventually_eq_fderiv {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      deriv (fun y ↦ u y p.2) p.1 = fderiv ℝ (Function.uncurry u) p (1, 0) := by
  filter_upwards [contDiffAt_uncurry_eventually_three hu] with p hp
  exact deriv_x_eq_fderiv_of_contDiffAt (hp.of_le (by norm_num))

private lemma deriv_t_eventually_eq_fderiv {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      deriv (u p.1) p.2 = fderiv ℝ (Function.uncurry u) p (0, 1) := by
  filter_upwards [contDiffAt_uncurry_eventually_three hu] with p hp
  exact deriv_t_eq_fderiv_of_contDiffAt (hp.of_le (by norm_num))

private lemma contDiffAt_deriv_x {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1) (x, t) := by
  have hfd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p (1, 0)) (x, t) :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  exact hfd.congr_of_eventuallyEq (deriv_x_eventually_eq_fderiv hu)

private lemma deriv_xx_eq_fderiv2_of_contDiffAt {u : ℝ → ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) p) :
    deriv (deriv (fun y ↦ u y p.2)) p.1 =
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) p (1, 0) (1, 0) := by
  have hev_p := deriv_x_eventually_eq_fderiv hu
  have hev_x : (fun y : ℝ ↦ deriv (fun z ↦ u z p.2) y) =ᶠ[𝓝 p.1]
      (fun y : ℝ ↦ fderiv ℝ (Function.uncurry u) (y, p.2) (1, 0)) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hev_p
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) p :=
    (hu.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  rw [hev_x.deriv_eq, (TauCeti.hasDerivAt_fderiv_apply_fst hd_fderiv (1, 0)).deriv]

private lemma deriv_xx_eventually_eq_fderiv2 {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      deriv (deriv (fun y ↦ u y p.2)) p.1 =
        fderiv ℝ (fderiv ℝ (Function.uncurry u)) p (1, 0) (1, 0) := by
  filter_upwards [contDiffAt_uncurry_eventually_three hu] with p hp
  exact deriv_xx_eq_fderiv2_of_contDiffAt hp

private lemma contDiffAt_deriv_xx {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u y p.2)) p.1) (x, t) := by
  have hfd2 : ContDiffAt ℝ 1
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (Function.uncurry u)) p (1, 0) (1, 0)) (x, t) :=
    (((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  exact hfd2.congr_of_eventuallyEq (deriv_xx_eventually_eq_fderiv2 hu)

private lemma hasDerivAt_u_x_x {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y)
      (deriv (deriv (fun z ↦ u z t)) x) x := by
  have hd : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x :=
    ((contDiffAt_deriv_x hu).comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by norm_num)
  exact hd.hasDerivAt

private lemma hasDerivAt_u_x_t {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    HasDerivAt (fun s ↦ deriv (fun z ↦ u z s) x)
      (deriv (fun s ↦ deriv (fun z ↦ u z s) x) t) t := by
  have hd : DifferentiableAt ℝ (fun s ↦ deriv (fun z ↦ u z s) x) t :=
    ((contDiffAt_deriv_x hu).comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by norm_num)
  exact hd.hasDerivAt

private lemma hasDerivAt_u_xx_x {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    HasDerivAt (fun y ↦ deriv (deriv (fun z ↦ u z t)) y)
      (deriv (fun y ↦ deriv (deriv (fun z ↦ u z t)) y) x) x := by
  have hd : DifferentiableAt ℝ (fun y ↦ deriv (deriv (fun z ↦ u z t)) y) x :=
    ((contDiffAt_deriv_xx hu).comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by norm_num)
  exact hd.hasDerivAt

private lemma schwarz_xt_eq_tx {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    deriv (fun s ↦ deriv (fun z ↦ u z s) x) t = deriv (fun y ↦ deriv (u y) t) x := by
  have hd_fd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (x, t) :=
    (hu.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hev_s : (fun s ↦ deriv (fun z ↦ u z s) x) =ᶠ[𝓝 t]
      (fun s ↦ fderiv ℝ (Function.uncurry u) (x, s) (1, 0)) :=
    (continuousAt_const.prodMk continuousAt_id).eventually (deriv_x_eventually_eq_fderiv hu)
  have hev_y : (fun y ↦ deriv (u y) t) =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ (Function.uncurry u) (y, t) (0, 1)) :=
    (continuousAt_id.prodMk continuousAt_const).eventually (deriv_t_eventually_eq_fderiv hu)
  rw [hev_s.deriv_eq, (TauCeti.hasDerivAt_fderiv_apply_snd hd_fd (1, 0)).deriv,
    hev_y.deriv_eq, (TauCeti.hasDerivAt_fderiv_apply_fst hd_fd (0, 1)).deriv]
  exact (hu.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)

private lemma gcf_pde_eventually_nhds {S₁ S₂ : Set ℝ} (hS₁ : IsOpen S₁) (hS₂ : IsOpen S₂)
    {u : ℝ → ℝ → ℝ} {y s : ℝ} (hy : y ∈ S₁) (hs : s ∈ S₂)
    (hpde : ∀ a ∈ S₁, ∀ b ∈ S₂,
      -deriv (u a) b + deriv (deriv (fun z ↦ u z b)) a /
        (u a b * (1 + deriv (fun z ↦ u z b) a ^ 2) ^ (3 / 2 : ℝ)) = 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (y, s),
      -deriv (u p.1) p.2 + deriv (deriv (fun z ↦ u z p.2)) p.1 /
        (u p.1 p.2 * (1 + deriv (fun z ↦ u z p.2) p.1 ^ 2) ^ (3 / 2 : ℝ)) = 0 := by
  filter_upwards [(hS₁.prod hS₂).mem_nhds ⟨hy, hs⟩] with p hp
  exact hpde p.1 hp.1 p.2 hp.2

/-! ### 2. Bernstein Operator and Exact Identity (Section 5, `L301–321`) -/

/-- Linearized Bernstein parabolic operator
`\overline{P} φ = -φ_t + φ_xx / (u * (1 + u_x ^ 2) ^ (3 / 2))` (`L301`). -/
def bernsteinOp (u φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -deriv (φ x) t +
    (1 / (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ))) *
      deriv (deriv (fun y ↦ φ y t)) x

theorem bernsteinOp_def (u φ : ℝ → ℝ → ℝ) :
    bernsteinOp u φ = fun x t ↦
      -deriv (φ x) t +
        (1 / (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ))) *
          deriv (deriv (fun y ↦ φ y t)) x := by
  rfl

@[simp]
theorem bernsteinOp_apply (u φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    bernsteinOp u φ x t =
      -deriv (φ x) t +
        (1 / (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ))) *
          deriv (deriv (fun y ↦ φ y t)) x := by
  rfl

/-- Exact mixed partial derivative `u_{xt}` for a `C³` solution of Gauss curvature flow (`L307`). -/
theorem deriv_xt_eq_of_gcf_pde {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) (hu_pos : 0 < u x t)
    (hpde : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      -deriv (u p.1) p.2 + deriv (deriv (fun z ↦ u z p.2)) p.1 /
        (u p.1 p.2 * (1 + deriv (fun z ↦ u z p.2) p.1 ^ 2) ^ (3 / 2 : ℝ)) = 0) :
    deriv (fun s ↦ deriv (fun z ↦ u z s) x) t =
      (-deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x *
          (1 + deriv (fun y ↦ u y t) x ^ 2) -
        3 * u x t * deriv (fun y ↦ u y t) x * deriv (deriv (fun y ↦ u y t)) x ^ 2 +
        u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) *
          deriv (fun y ↦ deriv (deriv (fun z ↦ u z t)) y) x) /
        (u x t ^ 2 * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (5 / 2 : ℝ)) := by
  rw [schwarz_xt_eq_tx hu]
  have hev_x : (fun y ↦ deriv (u y) t) =ᶠ[𝓝 x]
      (fun y ↦ deriv (deriv (fun z ↦ u z t)) y /
        (u y t * (1 + deriv (fun z ↦ u z t) y ^ 2) ^ (3 / 2 : ℝ))) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hpde] with y hy
    dsimp only [id_eq] at hy
    linarith
  have hd_u : HasDerivAt (fun y ↦ u y t) (deriv (fun y ↦ u y t) x) x :=
    (TauCeti.hasDerivAt_slice_left (hu.differentiableAt (by norm_num))).deriv ▸
      TauCeti.hasDerivAt_slice_left (hu.differentiableAt (by norm_num))
  have hd_ux := hasDerivAt_u_x_x hu
  have hd_uxx := hasDerivAt_u_xx_x hu
  set ux := deriv (fun y ↦ u y t) x
  set uxx := deriv (deriv (fun y ↦ u y t)) x
  set d := 1 + ux ^ 2
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hd_d : HasDerivAt (fun y ↦ 1 + deriv (fun z ↦ u z t) y ^ 2) (2 * ux * uxx) x := by
    convert (hd_ux.fun_pow 2).const_add (1 : ℝ) using 1
    ring
  have hd_pow : HasDerivAt (fun y ↦ (1 + deriv (fun z ↦ u z t) y ^ 2) ^ (3 / 2 : ℝ))
      (2 * ux * uxx * (3 / 2 : ℝ) * d ^ ((3 / 2 : ℝ) - 1)) x :=
    hd_d.rpow_const (Or.inl hd_pos.ne')
  have hd_den : HasDerivAt
      (fun y ↦ u y t * (1 + deriv (fun z ↦ u z t) y ^ 2) ^ (3 / 2 : ℝ))
      (ux * d ^ (3 / 2 : ℝ) +
        u x t * (2 * ux * uxx * (3 / 2 : ℝ) * d ^ ((3 / 2 : ℝ) - 1))) x :=
    hd_u.mul hd_pow
  have hden_ne : u x t * d ^ (3 / 2 : ℝ) ≠ 0 :=
    (mul_pos hu_pos (Real.rpow_pos_of_pos hd_pos _)).ne'
  rw [hev_x.deriv_eq, (hd_uxx.fun_div hd_den hden_ne).deriv]
  have hexp1 : (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) := by norm_num
  rw [hexp1, rpow_three_halves_eq hd_pos.le, rpow_five_halves_eq hd_pos.le]
  generalize hs_def : d ^ (1 / 2 : ℝ) = s at *
  have hs_ne : s ≠ 0 := by rw [← hs_def]; exact (Real.rpow_pos_of_pos hd_pos _).ne'
  have hs_sq : d = s ^ 2 := by rw [← hs_def]; exact (rpow_half_sq_eq hd_pos.le).symm
  rw [hs_sq]
  field_simp [hu_pos.ne', hs_ne]
  ring

/-- Exact Bernstein identity for `v = 1 + u_x ^ 2` (`L309`). -/
theorem bernsteinOp_one_add_sq_eq {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) (hu_pos : 0 < u x t)
    (hpde : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      -deriv (u p.1) p.2 + deriv (deriv (fun z ↦ u z p.2)) p.1 /
        (u p.1 p.2 * (1 + deriv (fun z ↦ u z p.2) p.1 ^ 2) ^ (3 / 2 : ℝ)) = 0) :
    bernsteinOp u (fun y s ↦ 1 + deriv (fun z ↦ u z s) y ^ 2) x t =
      (2 / (u x t ^ 2 * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (5 / 2 : ℝ))) *
        (u x t * (1 + 4 * deriv (fun y ↦ u y t) x ^ 2) *
            deriv (deriv (fun y ↦ u y t)) x ^ 2 +
          deriv (fun y ↦ u y t) x ^ 2 * (1 + deriv (fun y ↦ u y t) x ^ 2) *
            deriv (deriv (fun y ↦ u y t)) x) := by
  have hvt : deriv (fun s ↦ 1 + deriv (fun z ↦ u z s) x ^ 2) t =
      2 * deriv (fun y ↦ u y t) x * deriv (fun s ↦ deriv (fun z ↦ u z s) x) t := by
    have hd := ((hasDerivAt_u_x_t hu).fun_pow 2).const_add (1 : ℝ)
    convert hd.deriv using 1
    ring
  have hvx_ev : deriv (fun y ↦ 1 + deriv (fun z ↦ u z t) y ^ 2) =ᶠ[𝓝 x]
      (fun y ↦ 2 * deriv (fun z ↦ u z t) y * deriv (deriv (fun z ↦ u z t)) y) := by
    have hev_cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 (Function.uncurry u) (y, t) :=
      (continuousAt_id.prodMk continuousAt_const).eventually
        (contDiffAt_uncurry_eventually_three hu)
    filter_upwards [hev_cd] with y hy
    have hd := ((hasDerivAt_u_x_x hy).fun_pow 2).const_add (1 : ℝ)
    convert hd.deriv using 1
    ring
  have hvxx : deriv (deriv (fun y ↦ 1 + deriv (fun z ↦ u z t) y ^ 2)) x =
      2 * deriv (deriv (fun y ↦ u y t)) x ^ 2 +
        2 * deriv (fun y ↦ u y t) x *
          deriv (fun y ↦ deriv (deriv (fun z ↦ u z t)) y) x := by
    rw [hvx_ev.deriv_eq]
    have hd := ((hasDerivAt_u_x_x hu).const_mul (2 : ℝ)).mul (hasDerivAt_u_xx_x hu)
    convert hd.deriv using 1
    ring
  rw [bernsteinOp_apply, hvt, hvxx, deriv_xt_eq_of_gcf_pde hu hu_pos hpde]
  set ux := deriv (fun y ↦ u y t) x
  set uxx := deriv (deriv (fun y ↦ u y t)) x
  set d := 1 + ux ^ 2
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  rw [rpow_three_halves_eq hd_pos.le, rpow_five_halves_eq hd_pos.le]
  generalize hs_def : d ^ (1 / 2 : ℝ) = s at *
  have hs_ne : s ≠ 0 := by rw [← hs_def]; exact (Real.rpow_pos_of_pos hd_pos _).ne'
  have hs_sq : s ^ 2 = 1 + ux ^ 2 := by rw [← hs_def]; exact rpow_half_sq_eq hd_pos.le
  field_simp [hu_pos.ne', hs_ne]
  rw [hs_sq]
  dsimp only [d]
  ring

/-- Lower bound from completing the square (`L315`). -/
theorem bernsteinOp_one_add_sq_ge {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) (hu_pos : 0 < u x t)
    (hpde : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      -deriv (u p.1) p.2 + deriv (deriv (fun z ↦ u z p.2)) p.1 /
        (u p.1 p.2 * (1 + deriv (fun z ↦ u z p.2) p.1 ^ 2) ^ (3 / 2 : ℝ)) = 0) :
    bernsteinOp u (fun y s ↦ 1 + deriv (fun z ↦ u z s) y ^ 2) x t ≥
      -deriv (fun y ↦ u y t) x ^ 4 /
        (2 * u x t ^ 3 * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) := by
  rw [bernsteinOp_one_add_sq_eq hu hu_pos hpde]
  set ux := deriv (fun y ↦ u y t) x
  set uxx := deriv (deriv (fun y ↦ u y t)) x
  set d := 1 + ux ^ 2
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have h14 : d ≤ 1 + 4 * ux ^ 2 := by dsimp only [d]; linarith [sq_nonneg ux]
  have hnum1 : u x t * d * uxx ^ 2 + ux ^ 2 * d * uxx ≤
      u x t * (1 + 4 * ux ^ 2) * uxx ^ 2 + ux ^ 2 * d * uxx := by
    have hmul : u x t * d * uxx ^ 2 ≤ u x t * (1 + 4 * ux ^ 2) * uxx ^ 2 := by gcongr
    linarith
  have hsq : -ux ^ 4 / (4 * u x t ^ 2) ≤ uxx ^ 2 + (ux ^ 2 / u x t) * uxx := by
    have hcomp : uxx ^ 2 + (ux ^ 2 / u x t) * uxx =
        (uxx + ux ^ 2 / (2 * u x t)) ^ 2 - ux ^ 4 / (4 * u x t ^ 2) := by
      field_simp [hu_pos.ne']
      ring
    have hsq_nn : 0 ≤ (uxx + ux ^ 2 / (2 * u x t)) ^ 2 := sq_nonneg _
    rw [neg_div]
    linarith
  have hnum3 : u x t * d * (uxx ^ 2 + (ux ^ 2 / u x t) * uxx) =
      u x t * d * uxx ^ 2 + ux ^ 2 * d * uxx := by
    field_simp [hu_pos.ne']
  have hnum2 : u x t * d * (-ux ^ 4 / (4 * u x t ^ 2)) ≤
      u x t * (1 + 4 * ux ^ 2) * uxx ^ 2 + ux ^ 2 * d * uxx :=
    (mul_le_mul_of_nonneg_left hsq (mul_pos hu_pos hd_pos).le).trans (hnum3 ▸ hnum1)
  have hpref_pos : 0 < 2 / (u x t ^ 2 * d ^ (5 / 2 : ℝ)) :=
    div_pos zero_lt_two (mul_pos (sq_pos_of_pos hu_pos) (Real.rpow_pos_of_pos hd_pos _))
  have hcombined := mul_le_mul_of_nonneg_left hnum2 hpref_pos.le
  have hleft : (2 / (u x t ^ 2 * d ^ (5 / 2 : ℝ))) * (u x t * d * (-ux ^ 4 / (4 * u x t ^ 2))) =
      -ux ^ 4 / (2 * u x t ^ 3 * d ^ (3 / 2 : ℝ)) := by
    rw [rpow_three_halves_eq hd_pos.le, rpow_five_halves_eq hd_pos.le]
    generalize hs_def : d ^ (1 / 2 : ℝ) = s
    have hs_ne : s ≠ 0 := by rw [← hs_def]; exact (Real.rpow_pos_of_pos hd_pos _).ne'
    have hs_sq : d = s ^ 2 := by rw [← hs_def]; exact (rpow_half_sq_eq hd_pos.le).symm
    rw [hs_sq]
    field_simp [hu_pos.ne', hs_ne]
    ring
  linarith

/-- Strict coercive inequality `\overline{P} v + v / (2 * u^3) > 0` (`L317–321`). -/
theorem bernsteinOp_one_add_sq_strict_gt {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) (hu_pos : 0 < u x t)
    (hpde : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      -deriv (u p.1) p.2 + deriv (deriv (fun z ↦ u z p.2)) p.1 /
        (u p.1 p.2 * (1 + deriv (fun z ↦ u z p.2) p.1 ^ 2) ^ (3 / 2 : ℝ)) = 0) :
    0 < bernsteinOp u (fun y s ↦ 1 + deriv (fun z ↦ u z s) y ^ 2) x t +
      (1 / (2 * u x t ^ 3)) * (1 + deriv (fun y ↦ u y t) x ^ 2) := by
  have hge := bernsteinOp_one_add_sq_ge hu hu_pos hpde
  set ux := deriv (fun y ↦ u y t) x
  set d := 1 + ux ^ 2
  have hd_ge_one : 1 ≤ d := by dsimp only [d]; linarith [sq_nonneg ux]
  have hd_pos : 0 < d := by linarith
  have hux4_lt : ux ^ 4 < d ^ 2 := by
    have hlt : ux ^ 2 < d := by dsimp only [d]; linarith
    nlinarith [sq_nonneg ux]
  have hden_pos : 0 < 2 * u x t ^ 3 * d ^ (3 / 2 : ℝ) :=
    mul_pos (mul_pos zero_lt_two (pow_pos hu_pos 3)) (Real.rpow_pos_of_pos hd_pos _)
  have hlt1 : -(d ^ 2 / (2 * u x t ^ 3 * d ^ (3 / 2 : ℝ))) <
      -ux ^ 4 / (2 * u x t ^ 3 * d ^ (3 / 2 : ℝ)) := by
    rw [neg_div]
    exact neg_lt_neg (div_lt_div_of_pos_right hux4_lt hden_pos)
  have hpow : d ^ 2 / (2 * u x t ^ 3 * d ^ (3 / 2 : ℝ)) =
      d ^ (1 / 2 : ℝ) / (2 * u x t ^ 3) := by
    rw [rpow_three_halves_eq hd_pos.le]
    generalize hs_def : d ^ (1 / 2 : ℝ) = s
    have hs_ne : s ≠ 0 := by rw [← hs_def]; exact (Real.rpow_pos_of_pos hd_pos _).ne'
    have hs_sq : d = s ^ 2 := by rw [← hs_def]; exact (rpow_half_sq_eq hd_pos.le).symm
    rw [hs_sq]
    field_simp [hs_ne, hu_pos.ne']
  have hd_half_le : d ^ (1 / 2 : ℝ) ≤ d := by
    calc d ^ (1 / 2 : ℝ) ≤ d ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd_ge_one (by norm_num)
      _ = d := Real.rpow_one d
  have hle2 : d ^ (1 / 2 : ℝ) / (2 * u x t ^ 3) ≤ (1 / (2 * u x t ^ 3)) * d := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hd_half_le (by positivity)
  linarith

/-- Uniform-lower-bound form of the strict coercive inequality (`L321`). -/
theorem bernsteinOp_one_add_sq_strict_gt_of_le {u : ℝ → ℝ → ℝ} {m x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) (hm : 0 < m) (hle : m ≤ u x t)
    (hpde : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      -deriv (u p.1) p.2 + deriv (deriv (fun z ↦ u z p.2)) p.1 /
        (u p.1 p.2 * (1 + deriv (fun z ↦ u z p.2) p.1 ^ 2) ^ (3 / 2 : ℝ)) = 0) :
    0 < bernsteinOp u (fun y s ↦ 1 + deriv (fun z ↦ u z s) y ^ 2) x t +
      (1 / (2 * m ^ 3)) * (1 + deriv (fun y ↦ u y t) x ^ 2) := by
  have hu_pos : 0 < u x t := lt_of_lt_of_le hm hle
  have h1 := bernsteinOp_one_add_sq_strict_gt hu hu_pos hpde
  have hpow : 2 * m ^ 3 ≤ 2 * u x t ^ 3 := by gcongr
  have hinv : 1 / (2 * u x t ^ 3) ≤ 1 / (2 * m ^ 3) :=
    one_div_le_one_div_of_le (by positivity) hpow
  have hv_nn : 0 ≤ 1 + deriv (fun y ↦ u y t) x ^ 2 := by positivity
  nlinarith

/-! ### 3. Repaired Exponential Weight and Gradient Bounds (Section 5, `L322–327`) -/

/-- Repaired weighted gradient quantity `exp (-t / (2 * m ^ 3)) * (1 + u_x ^ 2)` (`L322`). -/
def bernsteinWeightedGrad (m : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp (-t / (2 * m ^ 3)) * (1 + deriv (fun y ↦ u y t) x ^ 2)

theorem bernsteinWeightedGrad_def (m : ℝ) (u : ℝ → ℝ → ℝ) :
    bernsteinWeightedGrad m u = fun x t ↦
      Real.exp (-t / (2 * m ^ 3)) * (1 + deriv (fun y ↦ u y t) x ^ 2) := by
  rfl

@[simp]
theorem bernsteinWeightedGrad_apply (m : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    bernsteinWeightedGrad m u x t =
      Real.exp (-t / (2 * m ^ 3)) * (1 + deriv (fun y ↦ u y t) x ^ 2) := by
  rfl

private lemma hasDerivAt_neg_exp_div (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s / c)) (-(1 / c) * Real.exp (-t / c)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -s / c) (-(1 / c)) t := by
    have h := (hasDerivAt_id t).fun_neg.div_const c
    have hfun : (fun x : ℝ ↦ -id x / c) = fun s ↦ -s / c := by ext s; simp
    rw [hfun] at h
    convert h using 1
    ring
  convert hlin.exp using 1
  ring

private lemma hasDerivAt_weightedGrad_t {u : ℝ → ℝ → ℝ} {m x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    HasDerivAt (bernsteinWeightedGrad m u x)
      (-(1 / (2 * m ^ 3)) * Real.exp (-t / (2 * m ^ 3)) *
          (1 + deriv (fun z ↦ u z t) x ^ 2) +
        Real.exp (-t / (2 * m ^ 3)) *
          (2 * deriv (fun z ↦ u z t) x * deriv (fun s ↦ deriv (fun z ↦ u z s) x) t)) t := by
  have hv := ((hasDerivAt_u_x_t hu).fun_pow 2).const_add (1 : ℝ)
  have he := hasDerivAt_neg_exp_div (2 * m ^ 3) t
  have hfun : bernsteinWeightedGrad m u x =
      fun s ↦ Real.exp (-s / (2 * m ^ 3)) * (1 + deriv (fun z ↦ u z s) x ^ 2) := rfl
  rw [hfun]
  convert he.mul hv using 1
  ring

private lemma differentiableAt_weightedGrad_x {u : ℝ → ℝ → ℝ} {m x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    DifferentiableAt ℝ (fun y ↦ bernsteinWeightedGrad m u y t) x :=
  (((hasDerivAt_u_x_x hu).fun_pow 2).const_add 1 |>.const_mul _).differentiableAt

private lemma differentiableAt_deriv_weightedGrad_x {u : ℝ → ℝ → ℝ} {m x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) :
    DifferentiableAt ℝ (deriv (fun y ↦ bernsteinWeightedGrad m u y t)) x := by
  have hcd_v : ContDiffAt ℝ 2 (fun y ↦ 1 + deriv (fun z ↦ u z t) y ^ 2) x :=
    contDiffAt_const.add (((contDiffAt_deriv_x hu).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).pow 2)
  have hcd_w : ContDiffAt ℝ 2 (fun y ↦ bernsteinWeightedGrad m u y t) x :=
    contDiffAt_const.mul hcd_v
  exact (hcd_w.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.clm_apply
    (differentiableAt_const 1)

/-- Strict subsolution property `\overline{P}(bernsteinWeightedGrad m u) > 0` (`L322`). -/
theorem bernsteinOp_weightedGrad_pos {u : ℝ → ℝ → ℝ} {m x t : ℝ}
    (hu : ContDiffAt ℝ 3 (Function.uncurry u) (x, t)) (hm : 0 < m) (hle : m ≤ u x t)
    (hpde : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      -deriv (u p.1) p.2 + deriv (deriv (fun z ↦ u z p.2)) p.1 /
        (u p.1 p.2 * (1 + deriv (fun z ↦ u z p.2) p.1 ^ 2) ^ (3 / 2 : ℝ)) = 0) :
    0 < bernsteinOp u (bernsteinWeightedGrad m u) x t := by
  let v : ℝ → ℝ → ℝ := fun y s ↦ 1 + deriv (fun z ↦ u z s) y ^ 2
  let e := Real.exp (-t / (2 * m ^ 3))
  have hv_t : deriv (v x) t =
      2 * deriv (fun z ↦ u z t) x * deriv (fun s ↦ deriv (fun z ↦ u z s) x) t := by
    have hd := ((hasDerivAt_u_x_t hu).fun_pow 2).const_add (1 : ℝ)
    convert hd.deriv using 1
    ring
  have hwt : deriv (bernsteinWeightedGrad m u x) t =
      -(1 / (2 * m ^ 3)) * e * v x t + e * deriv (v x) t := by
    rw [(hasDerivAt_weightedGrad_t hu).deriv, hv_t]
  have hwxx : deriv (deriv (fun y ↦ bernsteinWeightedGrad m u y t)) x =
      e * deriv (deriv (fun y ↦ v y t)) x := by
    have hfun1 : (fun y ↦ bernsteinWeightedGrad m u y t) = fun y ↦ e * v y t := rfl
    have hfun2 : deriv (fun y ↦ e * v y t) = fun y ↦ e * deriv (fun z ↦ v z t) y := by
      ext y; exact deriv_const_mul_field e
    rw [hfun1, hfun2, deriv_const_mul_field]
  have heq : bernsteinOp u (bernsteinWeightedGrad m u) x t =
      e * (bernsteinOp u v x t + (1 / (2 * m ^ 3)) * v x t) := by
    rw [bernsteinOp_apply, hwt, hwxx, bernsteinOp_apply]
    ring
  rw [heq]
  exact mul_pos (Real.exp_pos _) (bernsteinOp_one_add_sq_strict_gt_of_le hu hm hle hpde)

/-- Finite-interval Bernstein gradient estimate on `[-R, R] × [0, T]`. -/
theorem finiteInterval_bernstein_grad_bound {R T m B₀ B_bdry : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hm : 0 < m) {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R) R ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_low : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T, m ≤ u x t)
    (hpde : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t + deriv (deriv (fun y ↦ u y t)) x /
        (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) = 0)
    (hinit : ∀ x ∈ Set.Icc (-R) R, 1 + deriv (fun y ↦ u y 0) x ^ 2 ≤ B₀)
    (hleft : ∀ t ∈ Set.Icc 0 T, 1 + deriv (fun y ↦ u y t) (-R) ^ 2 ≤ B_bdry)
    (hright : ∀ t ∈ Set.Icc 0 T, 1 + deriv (fun y ↦ u y t) R ^ 2 ≤ B_bdry) :
    ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Icc 0 T,
      1 + deriv (fun y ↦ u y t) x ^ 2 ≤ Real.exp (T / (2 * m ^ 3)) * max B₀ B_bdry := by
  set C₀ := max B₀ B_bdry
  have hC₀_pos : 0 < C₀ := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
    have h1 : (1 : ℝ) ≤ B₀ := by linarith [sq_nonneg (deriv (fun y ↦ u y 0) 0), hinit 0 h0]
    exact lt_of_lt_of_le zero_lt_one (h1.trans (le_max_left _ _))
  have hw_le_Ioo : ∀ x ∈ Set.Icc (-R) R, ∀ t ∈ Set.Ioo 0 T,
      1 + deriv (fun y ↦ u y t) x ^ 2 ≤ Real.exp (T / (2 * m ^ 3)) * C₀ := by
    intro x hx t₀ ht₀
    let w := bernsteinWeightedGrad m u
    let A : ℝ → ℝ → ℝ := fun y s ↦
      1 / (u y s * (1 + deriv (fun z ↦ u z s) y ^ 2) ^ (3 / 2 : ℝ))
    have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2)
        (Set.Icc (-R) R ×ˢ Set.Icc 0 t₀) := by
      intro p hp
      have hcd := hu_cd p ⟨hp.1, hp.2.1, hp.2.2.trans ht₀.2.le⟩
      have hux_c : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u z q.2) q.1) p :=
        (contDiffAt_deriv_x hcd).continuousAt
      have he_c : ContinuousAt (fun q : ℝ × ℝ ↦ Real.exp (-q.2 / (2 * m ^ 3))) p :=
        Real.continuous_exp.continuousAt.comp (continuousAt_snd.neg.div_const _)
      exact (he_c.mul (continuousAt_const.add (hux_c.pow 2))).continuousWithinAt
    have hmp := finiteInterval_parabolic_le_of_strict_subsolution (a := -R) (b := R) (T := t₀)
      (C₀ := C₀) (by linarith) ht₀.1 (w := w) (A := A) (B := fun _ _ ↦ 0)
      (wt := fun y s ↦ deriv (w y) s) hw_cont
      (fun y hy s hs ↦ by
        have hu_pos : 0 < u y s :=
          lt_of_lt_of_le hm (hu_low y (Set.Ioo_subset_Icc_self hy) s ⟨hs.1.le, hs.2.trans ht₀.2.le⟩)
        exact (div_pos one_pos (mul_pos hu_pos (Real.rpow_pos_of_pos (by positivity) _))).le)
      (fun y hy s hs ↦ differentiableAt_weightedGrad_x
        (hu_cd (y, s) ⟨Set.Ioo_subset_Icc_self hy, hs.1.le, hs.2.trans ht₀.2.le⟩))
      (fun y hy s hs ↦ differentiableAt_deriv_weightedGrad_x
        (hu_cd (y, s) ⟨Set.Ioo_subset_Icc_self hy, hs.1.le, hs.2.trans ht₀.2.le⟩))
      (fun y hy s hs ↦ by
        have ht := hasDerivAt_weightedGrad_t (u := u) (m := m)
          (hu_cd (y, s) ⟨Set.Ioo_subset_Icc_self hy, hs.1.le, hs.2.trans ht₀.2.le⟩)
        exact ht.differentiableAt.hasDerivAt.hasDerivWithinAt)
      (fun y hy s hs ↦ by
        have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht₀.2⟩
        have hcd := hu_cd (y, s) ⟨Set.Ioo_subset_Icc_self hy, hsT.1.le, hsT.2.le⟩
        have hpde_nhds := gcf_pde_eventually_nhds isOpen_Ioo isOpen_Ioo hy hsT hpde
        have hpos := bernsteinOp_weightedGrad_pos hcd hm
          (hu_low y (Set.Ioo_subset_Icc_self hy) s ⟨hsT.1.le, hsT.2.le⟩) hpde_nhds
        simpa [bernsteinOp_apply, w, A] using hpos)
      (fun y hy ↦ by
        simp only [w, bernsteinWeightedGrad_apply, neg_zero, zero_div, Real.exp_zero, one_mul]
        exact (hinit y hy).trans (le_max_left _ _))
      (fun s hs ↦ by
        have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht₀.2.le⟩
        have he_le : Real.exp (-s / (2 * m ^ 3)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1) (by positivity)
        have h1 : w (-R) s ≤ 1 * (1 + deriv (fun y ↦ u y s) (-R) ^ 2) :=
          mul_le_mul_of_nonneg_right he_le (by positivity)
        linarith [hleft s hs', le_max_right B₀ B_bdry])
      (fun s hs ↦ by
        have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht₀.2.le⟩
        have he_le : Real.exp (-s / (2 * m ^ 3)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1) (by positivity)
        have h1 : w R s ≤ 1 * (1 + deriv (fun y ↦ u y s) R ^ 2) :=
          mul_le_mul_of_nonneg_right he_le (by positivity)
        linarith [hright s hs', le_max_right B₀ B_bdry])
    have hw_bound := hmp x hx t₀ ⟨ht₀.1.le, le_rfl⟩
    simp only [w, bernsteinWeightedGrad_apply] at hw_bound
    have hexp_le : Real.exp (t₀ / (2 * m ^ 3)) ≤ Real.exp (T / (2 * m ^ 3)) := by
      rw [Real.exp_le_exp]
      exact div_le_div_of_nonneg_right ht₀.2.le (by positivity)
    calc 1 + deriv (fun y ↦ u y t₀) x ^ 2
        = Real.exp (t₀ / (2 * m ^ 3)) *
            (Real.exp (-t₀ / (2 * m ^ 3)) * (1 + deriv (fun y ↦ u y t₀) x ^ 2)) := by
          rw [← mul_assoc, ← Real.exp_add]
          have h0 : t₀ / (2 * m ^ 3) + -t₀ / (2 * m ^ 3) = 0 := by ring
          rw [h0, Real.exp_zero, one_mul]
      _ ≤ Real.exp (t₀ / (2 * m ^ 3)) * C₀ :=
          mul_le_mul_of_nonneg_left hw_bound (Real.exp_pos _).le
      _ ≤ Real.exp (T / (2 * m ^ 3)) * C₀ := mul_le_mul_of_nonneg_right hexp_le hC₀_pos.le
  intro x hx t ht
  rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
  · rw [← ht0]
    have hexp_ge : 1 ≤ Real.exp (T / (2 * m ^ 3)) := by
      rw [Real.one_le_exp_iff]
      positivity
    calc 1 + deriv (fun y ↦ u y 0) x ^ 2 ≤ B₀ := hinit x hx
      _ ≤ C₀ := le_max_left _ _
      _ = 1 * C₀ := (one_mul C₀).symm
      _ ≤ Real.exp (T / (2 * m ^ 3)) * C₀ := mul_le_mul_of_nonneg_right hexp_ge hC₀_pos.le
  · rcases eq_or_lt_of_le ht.2 with htT | ht_lt
    · rw [htT]
      have hcont : ContinuousWithinAt (fun s ↦ 1 + deriv (fun y ↦ u y s) x ^ 2)
          (Set.Ioo 0 T) T := by
        have hux_c : ContinuousAt (fun s ↦ deriv (fun y ↦ u y s) x) T :=
          ((contDiffAt_deriv_x (hu_cd (x, T) ⟨hx, hT.le, le_rfl⟩)).continuousAt).comp
            (continuousAt_const.prodMk continuousAt_id)
        exact (continuousAt_const.add (hux_c.pow 2)).continuousWithinAt
      have hne : (𝓝[Set.Ioo 0 T] T).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]
        exact ⟨hT.le, le_rfl⟩
      exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hw_le_Ioo x hx s hs)
    · exact hw_le_Ioo x hx t ⟨ht_pos, ht_lt⟩

/-- Whole-space Bernstein gradient estimate on `ℝ × [0, T]` via Krylov's `cosh` barrier (`L327`). -/
theorem wholeSpace_bernstein_grad_bound {T m K₁ B₀ : ℝ} (hT : 0 < T) (hm : 0 < m)
    {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) (x, t))
    (hu_low : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, m ≤ u x t)
    (hu_grad : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ K₁)
    (hpde : ∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
      -deriv (u x) t + deriv (deriv (fun y ↦ u y t)) x /
        (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) = 0)
    (hinit : ∀ x : ℝ, 1 + deriv (fun y ↦ u y 0) x ^ 2 ≤ B₀) :
    ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      1 + deriv (fun y ↦ u y t) x ^ 2 ≤ Real.exp (T / (2 * m ^ 3)) * B₀ := by
  have hB₀_pos : 0 < B₀ := by
    have h0 : (1 : ℝ) ≤ 1 + deriv (fun y ↦ u y 0) 0 ^ 2 := by
      linarith [sq_nonneg (deriv (fun y ↦ u y 0) 0)]
    linarith [hinit 0]
  have hw_le_Ioo : ∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
      1 + deriv (fun y ↦ u y t) x ^ 2 ≤ Real.exp (T / (2 * m ^ 3)) * B₀ := by
    intro x t₀ ht₀
    let lam : ℝ := 1 / m
    have hlam_nn : 0 ≤ lam := by positivity
    have hw_eps : ∀ R > |x|,
        bernsteinWeightedGrad m u x t₀ ≤
          B₀ + ((1 + K₁ ^ 2) / Real.cosh R) * Real.exp (lam * t₀) * Real.cosh x := by
      intro R hR_gt
      have hR : 0 < R := lt_of_le_of_lt (abs_nonneg x) hR_gt
      let ε : ℝ := (1 + K₁ ^ 2) / Real.cosh R
      have hε_pos : 0 < ε := div_pos (by positivity) (Real.cosh_pos R)
      let w : ℝ → ℝ → ℝ := fun y s ↦
        bernsteinWeightedGrad m u y s - ε * Real.exp (lam * s) * Real.cosh y
      let A : ℝ → ℝ → ℝ := fun y s ↦
        1 / (u y s * (1 + deriv (fun z ↦ u z s) y ^ 2) ^ (3 / 2 : ℝ))
      have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2)
          (Set.Icc (-R) R ×ˢ Set.Icc 0 t₀) := by
        intro p hp
        have hcd := hu_cd p.1 p.2 ⟨hp.2.1, hp.2.2.trans ht₀.2.le⟩
        have hux_c : ContinuousAt (fun q : ℝ × ℝ ↦ deriv (fun z ↦ u z q.2) q.1) p :=
          (contDiffAt_deriv_x hcd).continuousAt
        have he_c : ContinuousAt (fun q : ℝ × ℝ ↦ Real.exp (-q.2 / (2 * m ^ 3))) p :=
          Real.continuous_exp.continuousAt.comp (continuousAt_snd.neg.div_const _)
        have hb_c : ContinuousAt (fun q : ℝ × ℝ ↦ ε * Real.exp (lam * q.2) * Real.cosh q.1) p :=
          (continuousAt_const.mul
            (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_snd))).mul
            (Real.continuous_cosh.continuousAt.comp continuousAt_fst)
        exact ((he_c.mul (continuousAt_const.add (hux_c.pow 2))).sub hb_c).continuousWithinAt
      have hmp := finiteInterval_parabolic_le_of_strict_subsolution (a := -R) (b := R) (T := t₀)
        (C₀ := B₀) (by linarith) ht₀.1 (w := w) (A := A) (B := fun _ _ ↦ 0)
        (wt := fun y s ↦ deriv (w y) s) hw_cont
        (fun y _ s hs ↦ by
          have hu_pos : 0 < u y s := lt_of_lt_of_le hm (hu_low y s ⟨hs.1.le, hs.2.trans ht₀.2.le⟩)
          exact (div_pos one_pos (mul_pos hu_pos (Real.rpow_pos_of_pos (by positivity) _))).le)
        (fun y _ s hs ↦ by
          have hcd := hu_cd y s ⟨hs.1.le, hs.2.trans ht₀.2.le⟩
          exact (differentiableAt_weightedGrad_x hcd).sub
            ((Real.differentiable_cosh y).const_mul _))
        (fun y _ s hs ↦ by
          have hcd := hu_cd y s ⟨hs.1.le, hs.2.trans ht₀.2.le⟩
          have hcd_v : ContDiffAt ℝ 2 (fun z ↦ 1 + deriv (fun r ↦ u r s) z ^ 2) y :=
            contDiffAt_const.add (((contDiffAt_deriv_x hcd).comp y
              (contDiffAt_id.prodMk contDiffAt_const)).pow 2)
          have hcd_b : ContDiffAt ℝ 2 (fun z ↦ ε * Real.exp (lam * s) * Real.cosh z) y :=
            contDiffAt_const.mul Real.contDiff_cosh.contDiffAt
          have hcd_w : ContDiffAt ℝ 2 (fun z ↦ w z s) y :=
            (contDiffAt_const.mul hcd_v).sub hcd_b
          exact ((hcd_w.fderiv_right (m := 1) (by norm_num)).differentiableAt
            (by norm_num)).clm_apply (differentiableAt_const 1))
        (fun y _ s hs ↦ by
          have hcd := hu_cd y s ⟨hs.1.le, hs.2.trans ht₀.2.le⟩
          have hb_d : HasDerivAt (fun r ↦ ε * Real.exp (lam * r) * Real.cosh y)
              (ε * lam * Real.exp (lam * s) * Real.cosh y) s := by
            have hlin : HasDerivAt (fun r : ℝ ↦ lam * r) lam s := by
              simpa using (hasDerivAt_id s).const_mul lam
            convert ((hlin.exp.const_mul ε).mul_const (Real.cosh y)) using 1
            ring
          have hwt := (hasDerivAt_weightedGrad_t (m := m) hcd).sub hb_d
          exact hwt.differentiableAt.hasDerivAt.hasDerivWithinAt)
        (fun y _ s hs ↦ by
          have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht₀.2⟩
          have hcd := hu_cd y s ⟨hsT.1.le, hsT.2.le⟩
          have hpde_nhds := gcf_pde_eventually_nhds isOpen_univ isOpen_Ioo (y := y) trivial hsT
            fun a _ b hb ↦ hpde a b hb
          have hpos := bernsteinOp_weightedGrad_pos hcd hm
            (hu_low y s ⟨hsT.1.le, hsT.2.le⟩) hpde_nhds
          have hwt : deriv (w y) s = deriv (bernsteinWeightedGrad m u y) s -
              ε * lam * Real.exp (lam * s) * Real.cosh y := by
            have hfun : w y = fun r ↦
                bernsteinWeightedGrad m u y r - ε * Real.exp (lam * r) * Real.cosh y := rfl
            have hd_b : HasDerivAt (fun r ↦ ε * Real.exp (lam * r) * Real.cosh y)
                (ε * lam * Real.exp (lam * s) * Real.cosh y) s := by
              have hlin : HasDerivAt (fun r : ℝ ↦ lam * r) lam s := by
                simpa using (hasDerivAt_id s).const_mul lam
              convert ((hlin.exp.const_mul ε).mul_const (Real.cosh y)) using 1
              ring
            rw [hfun, deriv_fun_sub (hasDerivAt_weightedGrad_t hcd).differentiableAt
              hd_b.differentiableAt, hd_b.deriv]
          have hwxx : deriv (deriv (fun z ↦ w z s)) y =
              deriv (deriv (fun z ↦ bernsteinWeightedGrad m u z s)) y -
                ε * Real.exp (lam * s) * Real.cosh y := by
            have hfun1 : (fun z ↦ w z s) = fun z ↦
                bernsteinWeightedGrad m u z s - ε * Real.exp (lam * s) * Real.cosh z := rfl
            have hfun2 : deriv (fun z ↦ w z s) = fun z ↦
                deriv (fun r ↦ bernsteinWeightedGrad m u r s) z -
                  ε * Real.exp (lam * s) * Real.sinh z := by
              ext z
              have hcd_z := hu_cd z s ⟨hsT.1.le, hsT.2.le⟩
              have hd_bz : HasDerivAt (fun r ↦ ε * Real.exp (lam * s) * Real.cosh r)
                  (ε * Real.exp (lam * s) * Real.sinh z) z :=
                (Real.hasDerivAt_cosh z).const_mul _
              rw [hfun1, deriv_fun_sub (differentiableAt_weightedGrad_x hcd_z)
                hd_bz.differentiableAt, hd_bz.deriv]
            have hd_b2 : HasDerivAt (fun z ↦ ε * Real.exp (lam * s) * Real.sinh z)
                (ε * Real.exp (lam * s) * Real.cosh y) y :=
              (Real.hasDerivAt_sinh y).const_mul _
            rw [hfun2, deriv_fun_sub (differentiableAt_deriv_weightedGrad_x hcd)
              hd_b2.differentiableAt, hd_b2.deriv]
          have hA_le : A y s ≤ lam := by
            dsimp only [A, lam]
            have hu_ge : m ≤ u y s := hu_low y s ⟨hsT.1.le, hsT.2.le⟩
            have hd_ge : 1 ≤ (1 + deriv (fun z ↦ u z s) y ^ 2) ^ (3 / 2 : ℝ) :=
              Real.one_le_rpow (by linarith [sq_nonneg (deriv (fun z ↦ u z s) y)]) (by norm_num)
            exact one_div_le_one_div_of_le hm (by nlinarith)
          have hb_nonpos : ε * Real.exp (lam * s) * Real.cosh y * (A y s - lam) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos
              (mul_pos (mul_pos hε_pos (Real.exp_pos _)) (Real.cosh_pos y)).le
              (sub_nonpos.mpr hA_le)
          rw [hwt, hwxx, zero_mul, add_zero]
          have hsplit :
              -(deriv (bernsteinWeightedGrad m u y) s -
                  ε * lam * Real.exp (lam * s) * Real.cosh y) +
                A y s * (deriv (deriv (fun z ↦ bernsteinWeightedGrad m u z s)) y -
                  ε * Real.exp (lam * s) * Real.cosh y) =
                bernsteinOp u (bernsteinWeightedGrad m u) y s -
                  ε * Real.exp (lam * s) * Real.cosh y * (A y s - lam) := by
            rw [bernsteinOp_apply]
            dsimp only [A]
            ring
          rw [hsplit]
          linarith)
        (fun y _ ↦ by
          dsimp only [w]
          rw [bernsteinWeightedGrad_apply, neg_zero, zero_div, Real.exp_zero, one_mul, mul_zero,
            Real.exp_zero, mul_one]
          have hpos : 0 ≤ ε * Real.cosh y := mul_nonneg hε_pos.le (Real.cosh_pos y).le
          linarith [hinit y])
        (fun s hs ↦ by
          dsimp only [w]
          have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht₀.2.le⟩
          have he_le : Real.exp (-s / (2 * m ^ 3)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1) (by positivity)
          have hux_sq : deriv (fun y ↦ u y s) (-R) ^ 2 ≤ K₁ ^ 2 := by
            have h1 := hu_grad (-R) s hs'
            nlinarith [sq_abs (deriv (fun y ↦ u y s) (-R)), abs_nonneg (deriv (fun y ↦ u y s) (-R))]
          have hw1 : bernsteinWeightedGrad m u (-R) s ≤ 1 + K₁ ^ 2 := by
            rw [bernsteinWeightedGrad_apply]
            calc Real.exp (-s / (2 * m ^ 3)) * (1 + deriv (fun y ↦ u y s) (-R) ^ 2)
                ≤ 1 * (1 + K₁ ^ 2) := mul_le_mul he_le (by linarith) (by positivity) zero_le_one
              _ = 1 + K₁ ^ 2 := one_mul _
          have hexp_ge : 1 ≤ Real.exp (lam * s) := by
            rw [Real.one_le_exp_iff]
            exact mul_nonneg hlam_nn hs.1
          have hb_ge : 1 + K₁ ^ 2 ≤ ε * Real.exp (lam * s) * Real.cosh (-R) := by
            dsimp only [ε]
            rw [Real.cosh_neg]
            calc 1 + K₁ ^ 2 = ((1 + K₁ ^ 2) / Real.cosh R) * 1 * Real.cosh R := by
                  field_simp [(Real.cosh_pos R).ne']
              _ ≤ ((1 + K₁ ^ 2) / Real.cosh R) * Real.exp (lam * s) * Real.cosh R :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hexp_ge (by positivity)) (Real.cosh_pos R).le
          linarith)
        (fun s hs ↦ by
          dsimp only [w]
          have hs' : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht₀.2.le⟩
          have he_le : Real.exp (-s / (2 * m ^ 3)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1) (by positivity)
          have hux_sq : deriv (fun y ↦ u y s) R ^ 2 ≤ K₁ ^ 2 := by
            have h1 := hu_grad R s hs'
            nlinarith [sq_abs (deriv (fun y ↦ u y s) R), abs_nonneg (deriv (fun y ↦ u y s) R)]
          have hw1 : bernsteinWeightedGrad m u R s ≤ 1 + K₁ ^ 2 := by
            rw [bernsteinWeightedGrad_apply]
            calc Real.exp (-s / (2 * m ^ 3)) * (1 + deriv (fun y ↦ u y s) R ^ 2)
                ≤ 1 * (1 + K₁ ^ 2) := mul_le_mul he_le (by linarith) (by positivity) zero_le_one
              _ = 1 + K₁ ^ 2 := one_mul _
          have hexp_ge : 1 ≤ Real.exp (lam * s) := by
            rw [Real.one_le_exp_iff]
            exact mul_nonneg hlam_nn hs.1
          have hb_ge : 1 + K₁ ^ 2 ≤ ε * Real.exp (lam * s) * Real.cosh R := by
            dsimp only [ε]
            calc 1 + K₁ ^ 2 = ((1 + K₁ ^ 2) / Real.cosh R) * 1 * Real.cosh R := by
                  field_simp [(Real.cosh_pos R).ne']
              _ ≤ ((1 + K₁ ^ 2) / Real.cosh R) * Real.exp (lam * s) * Real.cosh R :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hexp_ge (by positivity)) (Real.cosh_pos R).le
          linarith)
      have hx_mem : x ∈ Set.Icc (-R) R := abs_le.mp hR_gt.le
      have hres := hmp x hx_mem t₀ ⟨ht₀.1.le, le_rfl⟩
      dsimp only [w, ε] at hres
      linarith
    have htend : Tendsto
        (fun R ↦ B₀ + ((1 + K₁ ^ 2) / Real.cosh R) * Real.exp (lam * t₀) * Real.cosh x)
        atTop (𝓝 (B₀ + 0)) := by
      have hcosh : Tendsto Real.cosh atTop atTop := by
        refine tendsto_atTop_mono (fun R ↦ ?_) (Real.tendsto_exp_atTop.atTop_div_const zero_lt_two)
        rw [Real.cosh_eq]
        linarith [Real.exp_pos (-R)]
      have hzero : Tendsto (fun R ↦ (1 + K₁ ^ 2) / Real.cosh R) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hcosh
      have hmul : Tendsto
          (fun R ↦ ((1 + K₁ ^ 2) / Real.cosh R) * Real.exp (lam * t₀) * Real.cosh x)
          atTop (𝓝 (0 * Real.exp (lam * t₀) * Real.cosh x)) :=
        (hzero.mul tendsto_const_nhds).mul tendsto_const_nhds
      simpa using tendsto_const_nhds.add hmul
    have hw_le_B₀ : bernsteinWeightedGrad m u x t₀ ≤ B₀ := by
      have hle : bernsteinWeightedGrad m u x t₀ ≤ B₀ + 0 := by
        refine ge_of_tendsto htend ?_
        filter_upwards [eventually_gt_atTop |x|] with R hR
        exact hw_eps R hR
      linarith
    rw [bernsteinWeightedGrad_apply] at hw_le_B₀
    have hexp_le : Real.exp (t₀ / (2 * m ^ 3)) ≤ Real.exp (T / (2 * m ^ 3)) := by
      rw [Real.exp_le_exp]
      exact div_le_div_of_nonneg_right ht₀.2.le (by positivity)
    calc 1 + deriv (fun y ↦ u y t₀) x ^ 2
        = Real.exp (t₀ / (2 * m ^ 3)) *
            (Real.exp (-t₀ / (2 * m ^ 3)) * (1 + deriv (fun y ↦ u y t₀) x ^ 2)) := by
          rw [← mul_assoc, ← Real.exp_add]
          have h0 : t₀ / (2 * m ^ 3) + -t₀ / (2 * m ^ 3) = 0 := by ring
          rw [h0, Real.exp_zero, one_mul]
      _ ≤ Real.exp (t₀ / (2 * m ^ 3)) * B₀ :=
          mul_le_mul_of_nonneg_left hw_le_B₀ (Real.exp_pos _).le
      _ ≤ Real.exp (T / (2 * m ^ 3)) * B₀ := mul_le_mul_of_nonneg_right hexp_le hB₀_pos.le
  intro x t ht
  rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
  · rw [← ht0]
    have hexp_ge : 1 ≤ Real.exp (T / (2 * m ^ 3)) := by
      rw [Real.one_le_exp_iff]
      positivity
    calc 1 + deriv (fun y ↦ u y 0) x ^ 2 ≤ B₀ := hinit x
      _ = 1 * B₀ := (one_mul B₀).symm
      _ ≤ Real.exp (T / (2 * m ^ 3)) * B₀ := mul_le_mul_of_nonneg_right hexp_ge hB₀_pos.le
  · rcases eq_or_lt_of_le ht.2 with htT | ht_lt
    · rw [htT]
      have hcont : ContinuousWithinAt (fun s ↦ 1 + deriv (fun y ↦ u y s) x ^ 2)
          (Set.Ioo 0 T) T := by
        have hux_c : ContinuousAt (fun s ↦ deriv (fun y ↦ u y s) x) T :=
          ((contDiffAt_deriv_x (hu_cd x T ⟨hT.le, le_rfl⟩)).continuousAt).comp
            (continuousAt_const.prodMk continuousAt_id)
        exact (continuousAt_const.add (hux_c.pow 2)).continuousWithinAt
      have hne : (𝓝[Set.Ioo 0 T] T).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]
        exact ⟨hT.le, le_rfl⟩
      exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hw_le_Ioo x s hs)
    · exact hw_le_Ioo x t ⟨ht_pos, ht_lt⟩

end

end Papers.arxiv_2401_02768
