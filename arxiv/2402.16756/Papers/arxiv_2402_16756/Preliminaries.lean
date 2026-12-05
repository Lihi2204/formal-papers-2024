module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Daniels, Nghiem V. Nguyen, "Exact
   Jacobi elliptic solutions of the $abcd$-system", arXiv:2402.16756,
   https://arxiv.org/abs/2402.16756. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Reciprocal
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Topology.Algebra.Order.Field

/-!
# Preliminaries for the Boussinesq $abcd$-System and Cnoidal Waves

This module formalizes the foundational definitions and Jacobi elliptic calculus needed for
traveling-wave cnoidal solutions of the Boussinesq $abcd$-system, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_16756.IsAbcdParams`, `IsAbcdParams.sum_eq`, `IsAbcdParams.add_nonneg`:
  the parameter admissibility relation in terms of $\theta \in [0, 1]$, together with the seven
  classical specializations (classical Boussinesq, Kaup, Bona–Smith, coupled BBM, coupled KdV,
  coupled KdV–BBM, and coupled BBM–KdV).
* `Papers.arxiv_2402_16756.IsAbcdPdeSolution`, `Papers.arxiv_2402_16756.IsAbcdOdeSolution`,
  `Papers.arxiv_2402_16756.isAbcdPdeSolution_travelingWave_iff`: the $C^3$ PDE system, the
  traveling-wave ODE system in the moving coordinate $\xi = x - \sigma t$, and their equivalence
  for traveling-wave profiles.
* `Papers.arxiv_2402_16756.cnoidalEval`, `contDiff_cnoidalEval`, `cnoidalEval_periodic`,
  `cnoidalEval_solitary`, `cnoidalEval_tendsto_solitary`: finite polynomial ansatz in
  `jacobiCnExt m (λ * ξ)`, its smoothness, periodicity for $m^2 < 1$, hyperbolic evaluation at
  $m = 1$, and solitary-wave limit as $m \to 1^-$.
* `hasDerivAt_jacobiCnExt_pow`, `hasDerivAt_deriv_jacobiCnExt_pow`,
  `hasDerivAt_deriv_deriv_jacobiCnExt_pow` (and `deriv_` corollaries): first, second, and third
  derivative identities for $u \mapsto \mathrm{cn}(\lambda u, m)^r$ for all $r \in \mathbb{N}$ and
  all real $\lambda, m, \xi$.
* `eq_zero_of_sn_dn_mul_sum_jacobiCnExt_pow_eq_zero`,
  `eq_zero_of_sum_jacobiCnExt_pow_eq_zero`, `cnoidalEval_eq_zero_iff`: linear independence of
  powers of $\mathrm{cn}(\lambda \xi, m)$ over $\mathbb{R}$, including after multiplying by
  $-\lambda\,\mathrm{sn}(\lambda \xi, m)\,\mathrm{dn}(\lambda \xi, m)$ for $m^2 \le 1$.

## Source correspondence

* Section 1 of `abcdsystem.tex`:
  - `IsAbcdPdeSolution`: the Boussinesq $abcd$-system PDE on $\mathbb{R} \times \mathbb{R}$.
  - `IsAbcdParams` and named specializations: the parameter constraints and the seven listed
    special cases.
  - `isAbcdPdeSolution_travelingWave_iff`: the traveling-wave ansatz reduction.
* Section 2 of `abcdsystem.tex`:
  - `hasDerivAt_jacobiCnExt_pow`, `hasDerivAt_deriv_jacobiCnExt_pow`,
    `hasDerivAt_deriv_deriv_jacobiCnExt_pow`: first, second, and third derivative identities for
    powers of $\mathrm{cn}(\lambda \xi, m)$.
  - `eq_zero_of_sn_dn_mul_sum_jacobiCnExt_pow_eq_zero`, `cnoidalEval_eq_zero_iff`: vanishing of
    individual polynomial coefficients in $\mathrm{cn}(\lambda \xi, m)$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_16756

open TauCeti.Real Filter Set
open scoped ContDiff Topology

/-! ### Parameter admissibility and classical systems -/

/-- Admissibility condition for the dispersion parameters `(a, b, c, d)` of the Boussinesq
$abcd$-system: there exists `θ ∈ [0, 1]` such that `a + b = (θ ^ 2 - 1 / 3) / 2` and
`c + d = (1 - θ ^ 2) / 2`. -/
def IsAbcdParams (a b c d : ℝ) : Prop :=
  ∃ θ ∈ Set.Icc (0 : ℝ) 1, a + b = (θ ^ 2 - 1 / 3) / 2 ∧ c + d = (1 - θ ^ 2) / 2

/-- Unfolding equivalence for `IsAbcdParams`. -/
theorem isAbcdParams_def (a b c d : ℝ) :
    IsAbcdParams a b c d ↔
      ∃ θ ∈ Set.Icc (0 : ℝ) 1, a + b = (θ ^ 2 - 1 / 3) / 2 ∧ c + d = (1 - θ ^ 2) / 2 :=
  Iff.rfl

/-- Any admissible tuple of `abcd`-parameters satisfies `a + b + c + d = 1 / 3`. -/
theorem IsAbcdParams.sum_eq {a b c d : ℝ} (h : IsAbcdParams a b c d) :
    a + b + c + d = 1 / 3 := by
  rcases h with ⟨θ, _, hab, hcd⟩
  linarith

/-- Any admissible tuple of `abcd`-parameters satisfies `0 ≤ c + d`. -/
theorem IsAbcdParams.add_nonneg {a b c d : ℝ} (h : IsAbcdParams a b c d) :
    0 ≤ c + d := by
  rcases h with ⟨θ, ⟨h0, h1⟩, _, hcd⟩
  rw [hcd]
  nlinarith

/-- Parameter specialization for the classical Boussinesq system `(0, 0, 0, 1 / 3)`. -/
theorem classicalBoussinesq_isAbcdParams : IsAbcdParams 0 0 0 (1 / 3) := by
  refine ⟨√(1 / 3), ⟨Real.sqrt_nonneg _, ?_⟩, ?_, ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num

/-- Parameter specialization for the Kaup system `(1 / 3, 0, 0, 0)`. -/
theorem kaup_isAbcdParams : IsAbcdParams (1 / 3) 0 0 0 :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩

/-- Parameter specialization for the Bona–Smith system
`(0, (θ ^ 2 - 1 / 3) / 2, 2 / 3 - θ ^ 2, (θ ^ 2 - 1 / 3) / 2)` for any `θ ∈ [0, 1]`. -/
theorem bonaSmith_isAbcdParams {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsAbcdParams 0 ((θ ^ 2 - 1 / 3) / 2) (2 / 3 - θ ^ 2) ((θ ^ 2 - 1 / 3) / 2) :=
  ⟨θ, hθ, by ring, by ring⟩

/-- Parameter specialization for the coupled BBM system `(0, 1 / 6, 0, 1 / 6)`. -/
theorem coupledBBM_isAbcdParams : IsAbcdParams 0 (1 / 6) 0 (1 / 6) := by
  refine ⟨√(2 / 3), ⟨Real.sqrt_nonneg _, ?_⟩, ?_, ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num

/-- Parameter specialization for the coupled KdV system `(1 / 6, 0, 1 / 6, 0)`. -/
theorem coupledKdV_isAbcdParams : IsAbcdParams (1 / 6) 0 (1 / 6) 0 := by
  refine ⟨√(2 / 3), ⟨Real.sqrt_nonneg _, ?_⟩, ?_, ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num

/-- Parameter specialization for the coupled KdV–BBM system `(1 / 6, 0, 0, 1 / 6)`. -/
theorem coupledKdVBBM_isAbcdParams : IsAbcdParams (1 / 6) 0 0 (1 / 6) := by
  refine ⟨√(2 / 3), ⟨Real.sqrt_nonneg _, ?_⟩, ?_, ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num

/-- Parameter specialization for the coupled BBM–KdV system `(0, 1 / 6, 1 / 6, 0)`. -/
theorem coupledBBMKdV_isAbcdParams : IsAbcdParams 0 (1 / 6) (1 / 6) 0 := by
  refine ⟨√(2 / 3), ⟨Real.sqrt_nonneg _, ?_⟩, ?_, ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num

/-! ### The Boussinesq `abcd`-PDE and its traveling-wave ODE -/

/-- A pair `(η, w)` of `C^3` functions on `ℝ × ℝ` is a classical solution of the Boussinesq
$abcd$-system if both equations hold pointwise for all `(x, t) : ℝ × ℝ`. -/
def IsAbcdPdeSolution (a b c d : ℝ) (η w : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 (Function.uncurry η) ∧ ContDiff ℝ 3 (Function.uncurry w) ∧ ∀ x t : ℝ,
    deriv (fun s ↦ η x s) t + deriv (fun y ↦ w y t) x +
        deriv (fun y ↦ w y t * η y t) x +
        a * deriv (deriv (deriv (fun y ↦ w y t))) x -
        b * deriv (fun s ↦ deriv (deriv (fun y ↦ η y s)) x) t = 0 ∧
      deriv (fun s ↦ w x s) t + deriv (fun y ↦ η y t) x +
        w x t * deriv (fun y ↦ w y t) x +
        c * deriv (deriv (deriv (fun y ↦ η y t))) x -
        d * deriv (fun s ↦ deriv (deriv (fun y ↦ w y s)) x) t = 0

/-- Unfolding equivalence for `IsAbcdPdeSolution`. -/
theorem isAbcdPdeSolution_def (a b c d : ℝ) (η w : ℝ → ℝ → ℝ) :
    IsAbcdPdeSolution a b c d η w ↔
      ContDiff ℝ 3 (Function.uncurry η) ∧ ContDiff ℝ 3 (Function.uncurry w) ∧ ∀ x t : ℝ,
        deriv (fun s ↦ η x s) t + deriv (fun y ↦ w y t) x +
            deriv (fun y ↦ w y t * η y t) x +
            a * deriv (deriv (deriv (fun y ↦ w y t))) x -
            b * deriv (fun s ↦ deriv (deriv (fun y ↦ η y s)) x) t = 0 ∧
          deriv (fun s ↦ w x s) t + deriv (fun y ↦ η y t) x +
            w x t * deriv (fun y ↦ w y t) x +
            c * deriv (deriv (deriv (fun y ↦ η y t))) x -
            d * deriv (fun s ↦ deriv (deriv (fun y ↦ w y s)) x) t = 0 :=
  Iff.rfl

/-- A pair `(η₀, w₀)` of `C^3` functions on `ℝ` is a traveling-wave profile solution of the
$abcd$-system at speed `σ` if the reduced third-order ODE system holds pointwise on `ℝ`. -/
def IsAbcdOdeSolution (a b c d σ : ℝ) (η₀ w₀ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 η₀ ∧ ContDiff ℝ 3 w₀ ∧ ∀ ξ : ℝ,
    -σ * deriv η₀ ξ + deriv w₀ ξ + deriv (fun u ↦ η₀ u * w₀ u) ξ +
        a * deriv (deriv (deriv w₀)) ξ + b * σ * deriv (deriv (deriv η₀)) ξ = 0 ∧
      -σ * deriv w₀ ξ + deriv η₀ ξ + w₀ ξ * deriv w₀ ξ +
        c * deriv (deriv (deriv η₀)) ξ + d * σ * deriv (deriv (deriv w₀)) ξ = 0

/-- Unfolding equivalence for `IsAbcdOdeSolution`. -/
theorem isAbcdOdeSolution_def (a b c d σ : ℝ) (η₀ w₀ : ℝ → ℝ) :
    IsAbcdOdeSolution a b c d σ η₀ w₀ ↔
      ContDiff ℝ 3 η₀ ∧ ContDiff ℝ 3 w₀ ∧ ∀ ξ : ℝ,
        -σ * deriv η₀ ξ + deriv w₀ ξ + deriv (fun u ↦ η₀ u * w₀ u) ξ +
            a * deriv (deriv (deriv w₀)) ξ + b * σ * deriv (deriv (deriv η₀)) ξ = 0 ∧
          -σ * deriv w₀ ξ + deriv η₀ ξ + w₀ ξ * deriv w₀ ξ +
            c * deriv (deriv (deriv η₀)) ξ + d * σ * deriv (deriv (deriv w₀)) ξ = 0 :=
  Iff.rfl

/-- Every constant pair `(η₀, w₀)` is a trivial solution of the Boussinesq $abcd$-PDE. -/
theorem isAbcdPdeSolution_const (a b c d η₀ w₀ : ℝ) :
    IsAbcdPdeSolution a b c d (fun _ _ ↦ η₀) (fun _ _ ↦ w₀) := by
  refine ⟨contDiff_const, contDiff_const, fun x t ↦ ?_⟩
  simp [deriv_const']

private lemma hasDerivAt_sub_mul_left (σ x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y - σ * t) 1 x := by
  simpa using (hasDerivAt_id x).sub_const (σ * t)

private lemma hasDerivAt_sub_mul_right (σ x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x - σ * s) (-σ) t := by
  simpa using ((hasDerivAt_id t).const_mul σ).const_sub x

private lemma deriv_travelingWave_x {f : ℝ → ℝ} (hf : Differentiable ℝ f) (σ t : ℝ) :
    deriv (fun y ↦ f (y - σ * t)) = fun y ↦ deriv f (y - σ * t) := by
  ext y
  exact ((hf (y - σ * t)).hasDerivAt.comp y (hasDerivAt_sub_mul_left σ y t)).deriv.trans
    (mul_one _)

private lemma deriv_travelingWave_t {f : ℝ → ℝ} (hf : Differentiable ℝ f) (σ x t : ℝ) :
    deriv (fun s ↦ f (x - σ * s)) t = -σ * deriv f (x - σ * t) := by
  have h : deriv (fun s ↦ f (x - σ * s)) t = deriv f (x - σ * t) * (-σ) :=
    ((hf (x - σ * t)).hasDerivAt.comp t (hasDerivAt_sub_mul_right σ x t)).deriv
  linarith

private lemma deriv3_travelingWave_x {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (σ x t : ℝ) :
    deriv (deriv (deriv (fun y ↦ f (y - σ * t)))) x =
      deriv (deriv (deriv f)) (x - σ * t) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hf2 : Differentiable ℝ (deriv f) := (hf.deriv' (n := 2)).differentiable (by decide)
  have hf3 : Differentiable ℝ (deriv (deriv f)) :=
    ((hf.deriv' (n := 2)).deriv' (n := 1)).differentiable (by decide)
  rw [deriv_travelingWave_x hf1, deriv_travelingWave_x hf2]
  exact ((hf3 (x - σ * t)).hasDerivAt.comp x (hasDerivAt_sub_mul_left σ x t)).deriv.trans
    (mul_one _)

private lemma deriv_xxt_travelingWave {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (σ x t : ℝ) :
    deriv (fun s ↦ deriv (deriv (fun y ↦ f (y - σ * s))) x) t =
      -σ * deriv (deriv (deriv f)) (x - σ * t) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hf2 : Differentiable ℝ (deriv f) := (hf.deriv' (n := 2)).differentiable (by decide)
  have hf3 : Differentiable ℝ (deriv (deriv f)) :=
    ((hf.deriv' (n := 2)).deriv' (n := 1)).differentiable (by decide)
  have hfun : (fun s ↦ deriv (deriv (fun y ↦ f (y - σ * s))) x) =
      fun s ↦ deriv (deriv f) (x - σ * s) := by
    ext s
    rw [deriv_travelingWave_x hf1, deriv_travelingWave_x hf2]
  rw [hfun]
  exact deriv_travelingWave_t hf3 σ x t

/-- A traveling-wave profile `(x, t) ↦ (η₀ (x - σ * t), w₀ (x - σ * t))` solves the Boussinesq
$abcd$-PDE if and only if `(η₀, w₀)` solves the traveling-wave ODE at speed `σ`. -/
theorem isAbcdPdeSolution_travelingWave_iff {a b c d σ : ℝ} {η₀ w₀ : ℝ → ℝ} :
    IsAbcdPdeSolution a b c d (fun x t ↦ η₀ (x - σ * t)) (fun x t ↦ w₀ (x - σ * t)) ↔
      IsAbcdOdeSolution a b c d σ η₀ w₀ := by
  constructor
  · rintro ⟨hη_cd, hw_cd, hpde⟩
    have hproj : ContDiff ℝ 3 (fun ξ : ℝ ↦ (ξ, (0 : ℝ))) :=
      contDiff_id.prodMk contDiff_const
    have hη : ContDiff ℝ 3 η₀ := by
      simpa [Function.comp_def] using hη_cd.comp hproj
    have hw : ContDiff ℝ 3 w₀ := by
      simpa [Function.comp_def] using hw_cd.comp hproj
    refine ⟨hη, hw, fun ξ ↦ ?_⟩
    have h1 := (hpde ξ 0).1
    have h2 := (hpde ξ 0).2
    have hη1 : Differentiable ℝ η₀ := hη.differentiable (by decide)
    have hw1 : Differentiable ℝ w₀ := hw.differentiable (by decide)
    have hη_t : deriv (fun s ↦ η₀ (ξ - σ * s)) 0 = -σ * deriv η₀ ξ := by
      simpa using deriv_travelingWave_t hη1 σ ξ 0
    have hw_t : deriv (fun s ↦ w₀ (ξ - σ * s)) 0 = -σ * deriv w₀ ξ := by
      simpa using deriv_travelingWave_t hw1 σ ξ 0
    have hw_x : deriv (fun y ↦ w₀ (y - σ * 0)) ξ = deriv w₀ ξ := by
      simp
    have hη_x : deriv (fun y ↦ η₀ (y - σ * 0)) ξ = deriv η₀ ξ := by
      simp
    have hwη_x : deriv (fun y ↦ w₀ (y - σ * 0) * η₀ (y - σ * 0)) ξ =
        deriv (fun u ↦ η₀ u * w₀ u) ξ := by
      have hmul : (fun y ↦ w₀ (y - σ * 0) * η₀ (y - σ * 0)) = fun u ↦ η₀ u * w₀ u := by
        ext u
        simp [mul_comm]
      rw [hmul]
    have hw3 : deriv (deriv (deriv (fun y ↦ w₀ (y - σ * 0)))) ξ =
        deriv (deriv (deriv w₀)) ξ := by
      simp
    have hη3 : deriv (deriv (deriv (fun y ↦ η₀ (y - σ * 0)))) ξ =
        deriv (deriv (deriv η₀)) ξ := by
      simp
    have hηxxt : deriv (fun s ↦ deriv (deriv (fun y ↦ η₀ (y - σ * s))) ξ) 0 =
        -σ * deriv (deriv (deriv η₀)) ξ := by
      simpa using deriv_xxt_travelingWave hη σ ξ 0
    have hwxxt : deriv (fun s ↦ deriv (deriv (fun y ↦ w₀ (y - σ * s))) ξ) 0 =
        -σ * deriv (deriv (deriv w₀)) ξ := by
      simpa using deriv_xxt_travelingWave hw σ ξ 0
    rw [hη_t, hw_x, hwη_x, hw3, hηxxt] at h1
    rw [hw_t, hη_x, hw_x, hη3, hwxxt] at h2
    simp only [mul_zero, sub_zero] at h2
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨hη, hw, hode⟩
    have haff : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ p.1 - σ * p.2) :=
      contDiff_fst.sub (contDiff_const.mul contDiff_snd)
    refine ⟨hη.comp haff, hw.comp haff, fun x t ↦ ?_⟩
    have hη1 : Differentiable ℝ η₀ := hη.differentiable (by decide)
    have hw1 : Differentiable ℝ w₀ := hw.differentiable (by decide)
    have hηw1 : Differentiable ℝ (fun u ↦ η₀ u * w₀ u) := hη1.mul hw1
    have hη_t : deriv (fun s ↦ η₀ (x - σ * s)) t = -σ * deriv η₀ (x - σ * t) :=
      deriv_travelingWave_t hη1 σ x t
    have hw_t : deriv (fun s ↦ w₀ (x - σ * s)) t = -σ * deriv w₀ (x - σ * t) :=
      deriv_travelingWave_t hw1 σ x t
    have hw_x : deriv (fun y ↦ w₀ (y - σ * t)) x = deriv w₀ (x - σ * t) := by
      rw [deriv_travelingWave_x hw1]
    have hη_x : deriv (fun y ↦ η₀ (y - σ * t)) x = deriv η₀ (x - σ * t) := by
      rw [deriv_travelingWave_x hη1]
    have hwη_x : deriv (fun y ↦ w₀ (y - σ * t) * η₀ (y - σ * t)) x =
        deriv (fun u ↦ η₀ u * w₀ u) (x - σ * t) := by
      have hmul : (fun y ↦ w₀ (y - σ * t) * η₀ (y - σ * t)) =
          fun y ↦ (fun u ↦ η₀ u * w₀ u) (y - σ * t) := by
        ext y
        exact mul_comm _ _
      rw [hmul, deriv_travelingWave_x hηw1]
    have hw3 : deriv (deriv (deriv (fun y ↦ w₀ (y - σ * t)))) x =
        deriv (deriv (deriv w₀)) (x - σ * t) :=
      deriv3_travelingWave_x hw σ x t
    have hη3 : deriv (deriv (deriv (fun y ↦ η₀ (y - σ * t)))) x =
        deriv (deriv (deriv η₀)) (x - σ * t) :=
      deriv3_travelingWave_x hη σ x t
    have hηxxt : deriv (fun s ↦ deriv (deriv (fun y ↦ η₀ (y - σ * s))) x) t =
        -σ * deriv (deriv (deriv η₀)) (x - σ * t) :=
      deriv_xxt_travelingWave hη σ x t
    have hwxxt : deriv (fun s ↦ deriv (deriv (fun y ↦ w₀ (y - σ * s))) x) t =
        -σ * deriv (deriv (deriv w₀)) (x - σ * t) :=
      deriv_xxt_travelingWave hw σ x t
    obtain ⟨h1, h2⟩ := hode (x - σ * t)
    rw [hη_t, hw_x, hwη_x, hw3, hηxxt, hw_t, hη_x, hη3, hwxxt]
    refine ⟨?_, ?_⟩ <;> linarith

/-- Forward implication from a traveling-wave ODE solution to a Boussinesq $abcd$-PDE solution. -/
theorem isAbcdPdeSolution_of_isAbcdOdeSolution {a b c d σ : ℝ} {η₀ w₀ : ℝ → ℝ}
    (h : IsAbcdOdeSolution a b c d σ η₀ w₀) :
    IsAbcdPdeSolution a b c d (fun x t ↦ η₀ (x - σ * t)) (fun x t ↦ w₀ (x - σ * t)) :=
  isAbcdPdeSolution_travelingWave_iff.mpr h

/-! ### Cnoidal polynomial ansatz: regularity, periodicity, and solitary limit -/

/-- Evaluation of a degree-`n` polynomial in `jacobiCnExt m (lam * ξ)` with coefficient sequence
`c : ℕ → ℝ`. -/
def cnoidalEval (c : ℕ → ℝ) (n : ℕ) (lam m ξ : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (n + 1), c r * jacobiCnExt m (lam * ξ) ^ r

/-- Unfolding identity for `cnoidalEval`. -/
theorem cnoidalEval_def (c : ℕ → ℝ) (n : ℕ) (lam m ξ : ℝ) :
    cnoidalEval c n lam m ξ =
      ∑ r ∈ Finset.range (n + 1), c r * jacobiCnExt m (lam * ξ) ^ r :=
  rfl

/-- Evaluation of `cnoidalEval` at degree `0`. -/
@[simp]
theorem cnoidalEval_zero (c : ℕ → ℝ) (lam m ξ : ℝ) :
    cnoidalEval c 0 lam m ξ = c 0 := by
  simp [cnoidalEval]

/-- Recursive evaluation of `cnoidalEval` at degree `n + 1`. -/
@[simp]
theorem cnoidalEval_succ (c : ℕ → ℝ) (n : ℕ) (lam m ξ : ℝ) :
    cnoidalEval c (n + 1) lam m ξ =
      cnoidalEval c n lam m ξ + c (n + 1) * jacobiCnExt m (lam * ξ) ^ (n + 1) := by
  simp [cnoidalEval, Finset.sum_range_succ]

/-- Congruence of `cnoidalEval` when two coefficient sequences agree on `0, ..., n`. -/
theorem cnoidalEval_congr {c₁ c₂ : ℕ → ℝ} {n : ℕ} (h : ∀ r ≤ n, c₁ r = c₂ r)
    (lam m ξ : ℝ) :
    cnoidalEval c₁ n lam m ξ = cnoidalEval c₂ n lam m ξ := by
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [h r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]

/-- Smoothness of `ξ ↦ jacobiCnExt m (lam * ξ)` of arbitrary order `k : ℕ∞ω`. -/
theorem contDiff_jacobiCnExt_comp (lam m : ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k (fun ξ ↦ jacobiCnExt m (lam * ξ)) :=
  (analyticOnNhd_jacobiCnExt m).contDiff.comp (contDiff_const.mul contDiff_id)

/-- Smoothness of `cnoidalEval c n lam m` of arbitrary order `k : ℕ∞ω`. -/
theorem contDiff_cnoidalEval (c : ℕ → ℝ) (n : ℕ) (lam m : ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k (cnoidalEval c n lam m) := by
  refine ContDiff.sum fun r _ ↦ ?_
  exact contDiff_const.mul ((contDiff_jacobiCnExt_comp lam m).pow r)

/-- Periodicity of `cnoidalEval c n lam m` with period `4 * legendreK m / lam` when `m ^ 2 < 1`
and `lam ≠ 0`. -/
theorem cnoidalEval_periodic {m lam : ℝ} (hm : m ^ 2 < 1) (hlam : lam ≠ 0)
    (c : ℕ → ℝ) (n : ℕ) :
    Function.Periodic (cnoidalEval c n lam m) (4 * legendreK m / lam) := by
  intro ξ
  have harg : lam * (ξ + 4 * legendreK m / lam) = lam * ξ + 4 * legendreK m := by
    field_simp [hlam]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [harg, jacobiCnExt_of_sq_lt_one hm, jacobiCnExt_of_sq_lt_one hm,
    jacobiCn_periodic hm (lam * ξ)]

/-- At modulus `m = 1`, `cnoidalEval` evaluates to the corresponding hyperbolic secant
polynomial. -/
theorem cnoidalEval_solitary (c : ℕ → ℝ) (n : ℕ) (lam ξ : ℝ) :
    cnoidalEval c n lam 1 ξ =
      ∑ r ∈ Finset.range (n + 1), c r * (Real.cosh (lam * ξ))⁻¹ ^ r := by
  simp [cnoidalEval_def]

/-- As the elliptic modulus `m` tends to `1` from below, `cnoidalEval c n lam m ξ` converges
pointwise to the solitary-wave profile `cnoidalEval c n lam 1 ξ`. -/
theorem cnoidalEval_tendsto_solitary (c : ℕ → ℝ) (n : ℕ) (lam ξ : ℝ) :
    Tendsto (fun m ↦ cnoidalEval c n lam m ξ) (𝓝[<] 1) (𝓝 (cnoidalEval c n lam 1 ξ)) := by
  have hcn : Tendsto (fun m ↦ jacobiCnExt m (lam * ξ)) (𝓝[<] 1)
      (𝓝 ((Real.cosh (lam * ξ))⁻¹)) := by
    have hlim : Tendsto (fun m ↦ jacobiCn m (lam * ξ)) (𝓝[<] 1)
        (𝓝 ((Real.cosh (lam * ξ))⁻¹)) := by
      simpa only [one_div] using tendsto_jacobiCn_nhdsLT_one (lam * ξ)
    refine hlim.congr' ?_
    filter_upwards [TauCeti.eventually_sq_lt_one_nhdsLT_one] with m hm
    exact (jacobiCnExt_of_sq_lt_one hm (lam * ξ)).symm
  rw [cnoidalEval_solitary]
  exact tendsto_finsetSum (Finset.range (n + 1)) fun r _ ↦
    tendsto_const_nhds.mul (hcn.pow r)

/-! ### Higher-order derivatives of powers of `cn(λξ, m)` -/

private lemma hasDerivAt_jacobiSnExt_comp (lam m ξ : ℝ) :
    HasDerivAt (fun u ↦ jacobiSnExt m (lam * u))
      (lam * jacobiCnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)) ξ := by
  have hlin : HasDerivAt (fun u : ℝ ↦ lam * u) lam ξ := by
    simpa using (hasDerivAt_id ξ).const_mul lam
  refine ((hasDerivAt_jacobiSnExt m (lam * ξ)).comp ξ hlin).congr_deriv ?_
  ring

private lemma hasDerivAt_jacobiCnExt_comp (lam m ξ : ℝ) :
    HasDerivAt (fun u ↦ jacobiCnExt m (lam * u))
      (-lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)) ξ := by
  have hlin : HasDerivAt (fun u : ℝ ↦ lam * u) lam ξ := by
    simpa using (hasDerivAt_id ξ).const_mul lam
  refine ((hasDerivAt_jacobiCnExt m (lam * ξ)).comp ξ hlin).congr_deriv ?_
  ring

private lemma hasDerivAt_jacobiDnExt_comp (lam m ξ : ℝ) :
    HasDerivAt (fun u ↦ jacobiDnExt m (lam * u))
      (-m ^ 2 * lam * jacobiSnExt m (lam * ξ) * jacobiCnExt m (lam * ξ)) ξ := by
  have hlin : HasDerivAt (fun u : ℝ ↦ lam * u) lam ξ := by
    simpa using (hasDerivAt_id ξ).const_mul lam
  refine ((hasDerivAt_jacobiDnExt m (lam * ξ)).comp ξ hlin).congr_deriv ?_
  ring

/-- First derivative identity for `u ↦ jacobiCnExt m (lam * u) ^ r` for all `r : ℕ`. -/
theorem hasDerivAt_jacobiCnExt_pow (r : ℕ) (lam m ξ : ℝ) :
    HasDerivAt (fun u ↦ jacobiCnExt m (lam * u) ^ r)
      (-(r : ℝ) * lam * jacobiCnExt m (lam * ξ) ^ (r - 1) *
        jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)) ξ := by
  refine ((hasDerivAt_jacobiCnExt_comp lam m ξ).pow r).congr_deriv ?_
  ring

/-- `deriv` form of the first derivative identity for `u ↦ jacobiCnExt m (lam * u) ^ r`. -/
theorem deriv_jacobiCnExt_pow (r : ℕ) (lam m ξ : ℝ) :
    deriv (fun u ↦ jacobiCnExt m (lam * u) ^ r) ξ =
      -(r : ℝ) * lam * jacobiCnExt m (lam * ξ) ^ (r - 1) *
        jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) :=
  (hasDerivAt_jacobiCnExt_pow r lam m ξ).deriv

/-- Second derivative identity for `u ↦ jacobiCnExt m (lam * u) ^ r` for all `r : ℕ`. -/
theorem hasDerivAt_deriv_jacobiCnExt_pow (r : ℕ) (lam m ξ : ℝ) :
    HasDerivAt (deriv (fun u ↦ jacobiCnExt m (lam * u) ^ r))
      (-(r : ℝ) * lam ^ 2 *
        (((r : ℝ) + 1) * m ^ 2 * jacobiCnExt m (lam * ξ) ^ (r + 2) +
          (r : ℝ) * (1 - 2 * m ^ 2) * jacobiCnExt m (lam * ξ) ^ r +
          ((r : ℝ) - 1) * (m ^ 2 - 1) * jacobiCnExt m (lam * ξ) ^ (r - 2))) ξ := by
  have hfun : deriv (fun u ↦ jacobiCnExt m (lam * u) ^ r) =
      fun u ↦ -(r : ℝ) * lam * jacobiCnExt m (lam * u) ^ (r - 1) *
        jacobiSnExt m (lam * u) * jacobiDnExt m (lam * u) := by
    ext u
    exact deriv_jacobiCnExt_pow r lam m u
  rw [hfun]
  have hsn := hasDerivAt_jacobiSnExt_comp lam m ξ
  have hdn := hasDerivAt_jacobiDnExt_comp lam m ξ
  have hsq1 : jacobiSnExt m (lam * ξ) ^ 2 + jacobiCnExt m (lam * ξ) ^ 2 = 1 :=
    jacobiSnExt_sq_add_jacobiCnExt_sq m (lam * ξ)
  have hsq2 : jacobiDnExt m (lam * ξ) ^ 2 + m ^ 2 * jacobiSnExt m (lam * ξ) ^ 2 = 1 :=
    jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq m (lam * ξ)
  have hsn2 : jacobiSnExt m (lam * ξ) ^ 2 = 1 - jacobiCnExt m (lam * ξ) ^ 2 := by linarith
  have hdn2 : jacobiDnExt m (lam * ξ) ^ 2 =
      1 - m ^ 2 + m ^ 2 * jacobiCnExt m (lam * ξ) ^ 2 := by
    linear_combination hsq2 - m ^ 2 * hsq1
  rcases r with _ | _ | k
  · simp only [Nat.cast_zero, neg_zero, zero_mul]
    exact hasDerivAt_const ξ 0
  · simp only [Nat.cast_one, zero_add, neg_mul, one_mul, tsub_self, pow_zero, mul_one, sub_self,
      zero_mul, add_zero]
    have hraw := (hsn.mul hdn).const_mul (-lam)
    have hraw' : HasDerivAt
        (fun u ↦ -(lam * jacobiSnExt m (lam * u) * jacobiDnExt m (lam * u)))
        (-lam *
          (lam * jacobiCnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) +
            jacobiSnExt m (lam * ξ) *
              (-m ^ 2 * lam * jacobiSnExt m (lam * ξ) * jacobiCnExt m (lam * ξ)))) ξ := by
      refine hraw.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      simp only [Pi.mul_apply]
      ring
    refine hraw'.congr_deriv ?_
    calc
      -lam * (lam * jacobiCnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) *
            jacobiDnExt m (lam * ξ) +
          jacobiSnExt m (lam * ξ) *
            (-m ^ 2 * lam * jacobiSnExt m (lam * ξ) * jacobiCnExt m (lam * ξ)))
        = -lam ^ 2 * jacobiCnExt m (lam * ξ) *
            (jacobiDnExt m (lam * ξ) ^ 2 - m ^ 2 * jacobiSnExt m (lam * ξ) ^ 2) := by ring
      _ = -lam ^ 2 * jacobiCnExt m (lam * ξ) *
            ((1 - m ^ 2 + m ^ 2 * jacobiCnExt m (lam * ξ) ^ 2) -
              m ^ 2 * (1 - jacobiCnExt m (lam * ξ) ^ 2)) := by rw [hdn2, hsn2]
      _ = _ := by ring
  · have hcn := hasDerivAt_jacobiCnExt_pow (k + 1) lam m ξ
    have hprod := (((hcn.const_mul (-((k + 2 : ℕ) : ℝ) * lam)).mul hsn).mul hdn)
    have hprod' : HasDerivAt
        (fun u ↦ -((k + 1 + 1 : ℕ) : ℝ) * lam * jacobiCnExt m (lam * u) ^ (k + 1 + 1 - 1) *
          jacobiSnExt m (lam * u) * jacobiDnExt m (lam * u))
        ((-((k + 2 : ℕ) : ℝ) * lam *
              (-((k + 1 : ℕ) : ℝ) * lam * jacobiCnExt m (lam * ξ) ^ (k + 1 - 1) *
                jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)) *
            jacobiSnExt m (lam * ξ) +
          -((k + 2 : ℕ) : ℝ) * lam * jacobiCnExt m (lam * ξ) ^ (k + 1) *
            (lam * jacobiCnExt m (lam * ξ) * jacobiDnExt m (lam * ξ))) *
          jacobiDnExt m (lam * ξ) +
        (-((k + 2 : ℕ) : ℝ) * lam * jacobiCnExt m (lam * ξ) ^ (k + 1) *
          jacobiSnExt m (lam * ξ)) *
          (-m ^ 2 * lam * jacobiSnExt m (lam * ξ) * jacobiCnExt m (lam * ξ))) ξ := by
      refine hprod.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      have hexp : k + 1 + 1 - 1 = k + 1 := rfl
      rw [hexp]
      simp only [Pi.mul_apply]
    refine hprod'.congr_deriv ?_
    have hpow1 : jacobiCnExt m (lam * ξ) ^ (k + 1 - 1) = jacobiCnExt m (lam * ξ) ^ k := rfl
    have hpow2 : jacobiCnExt m (lam * ξ) ^ (k + 1 + 1 - 2) = jacobiCnExt m (lam * ξ) ^ k := rfl
    have hpow_r : jacobiCnExt m (lam * ξ) ^ (k + 1 + 1) =
        jacobiCnExt m (lam * ξ) ^ k * jacobiCnExt m (lam * ξ) ^ 2 := by
      rw [show k + 1 + 1 = k + 2 from rfl, ← pow_add]
    have hpow_r2 : jacobiCnExt m (lam * ξ) ^ (k + 1 + 1 + 2) =
        jacobiCnExt m (lam * ξ) ^ k * jacobiCnExt m (lam * ξ) ^ 4 := by
      rw [show k + 1 + 1 + 2 = k + 4 from rfl, ← pow_add]
    rw [hpow1, hpow2, hpow_r2, hpow_r]
    push_cast
    calc
      (-((k : ℝ) + 2) * lam *
              (-((k : ℝ) + 1) * lam * jacobiCnExt m (lam * ξ) ^ k *
                jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)) *
            jacobiSnExt m (lam * ξ) +
          -((k : ℝ) + 2) * lam * jacobiCnExt m (lam * ξ) ^ (k + 1) *
            (lam * jacobiCnExt m (lam * ξ) * jacobiDnExt m (lam * ξ))) *
          jacobiDnExt m (lam * ξ) +
        (-((k : ℝ) + 2) * lam * jacobiCnExt m (lam * ξ) ^ (k + 1) *
          jacobiSnExt m (lam * ξ)) *
          (-m ^ 2 * lam * jacobiSnExt m (lam * ξ) * jacobiCnExt m (lam * ξ))
        = -((k : ℝ) + 2) * lam ^ 2 * jacobiCnExt m (lam * ξ) ^ k *
            (-((k : ℝ) + 1) * jacobiSnExt m (lam * ξ) ^ 2 * jacobiDnExt m (lam * ξ) ^ 2 +
              jacobiCnExt m (lam * ξ) ^ 2 * jacobiDnExt m (lam * ξ) ^ 2 -
              m ^ 2 * jacobiCnExt m (lam * ξ) ^ 2 * jacobiSnExt m (lam * ξ) ^ 2) := by ring
      _ = -((k : ℝ) + 2) * lam ^ 2 * jacobiCnExt m (lam * ξ) ^ k *
            (-((k : ℝ) + 1) * (1 - jacobiCnExt m (lam * ξ) ^ 2) *
                (1 - m ^ 2 + m ^ 2 * jacobiCnExt m (lam * ξ) ^ 2) +
              jacobiCnExt m (lam * ξ) ^ 2 *
                (1 - m ^ 2 + m ^ 2 * jacobiCnExt m (lam * ξ) ^ 2) -
              m ^ 2 * jacobiCnExt m (lam * ξ) ^ 2 * (1 - jacobiCnExt m (lam * ξ) ^ 2)) := by
            rw [hsn2, hdn2]
      _ = _ := by ring

/-- `deriv` form of the second derivative identity for `u ↦ jacobiCnExt m (lam * u) ^ r`. -/
theorem deriv_deriv_jacobiCnExt_pow (r : ℕ) (lam m ξ : ℝ) :
    deriv (deriv (fun u ↦ jacobiCnExt m (lam * u) ^ r)) ξ =
      -(r : ℝ) * lam ^ 2 *
        (((r : ℝ) + 1) * m ^ 2 * jacobiCnExt m (lam * ξ) ^ (r + 2) +
          (r : ℝ) * (1 - 2 * m ^ 2) * jacobiCnExt m (lam * ξ) ^ r +
          ((r : ℝ) - 1) * (m ^ 2 - 1) * jacobiCnExt m (lam * ξ) ^ (r - 2)) :=
  (hasDerivAt_deriv_jacobiCnExt_pow r lam m ξ).deriv

/-- Third derivative identity for `u ↦ jacobiCnExt m (lam * u) ^ r` for all `r : ℕ`. -/
theorem hasDerivAt_deriv_deriv_jacobiCnExt_pow (r : ℕ) (lam m ξ : ℝ) :
    HasDerivAt (deriv (deriv (fun u ↦ jacobiCnExt m (lam * u) ^ r)))
      ((r : ℝ) * lam ^ 3 * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) *
        (((r : ℝ) + 1) * ((r : ℝ) + 2) * m ^ 2 * jacobiCnExt m (lam * ξ) ^ (r + 1) +
          (r : ℝ) ^ 2 * (1 - 2 * m ^ 2) * jacobiCnExt m (lam * ξ) ^ (r - 1) +
          ((r : ℝ) - 1) * ((r : ℝ) - 2) * (m ^ 2 - 1) *
            jacobiCnExt m (lam * ξ) ^ (r - 3))) ξ := by
  have hfun : deriv (deriv (fun u ↦ jacobiCnExt m (lam * u) ^ r)) =
      fun u ↦ -(r : ℝ) * lam ^ 2 *
        (((r : ℝ) + 1) * m ^ 2 * jacobiCnExt m (lam * u) ^ (r + 2) +
          (r : ℝ) * (1 - 2 * m ^ 2) * jacobiCnExt m (lam * u) ^ r +
          ((r : ℝ) - 1) * (m ^ 2 - 1) * jacobiCnExt m (lam * u) ^ (r - 2)) := by
    ext u
    exact deriv_deriv_jacobiCnExt_pow r lam m u
  rw [hfun]
  rcases r with _ | _ | _ | k
  · simp only [Nat.cast_zero, neg_zero, zero_mul]
    exact hasDerivAt_const ξ 0
  · have h1 := (hasDerivAt_jacobiCnExt_pow 3 lam m ξ).const_mul (2 * m ^ 2)
    have h2 := (hasDerivAt_jacobiCnExt_pow 1 lam m ξ).const_mul (1 - 2 * m ^ 2)
    have hsum := ((h1.add h2).add (hasDerivAt_const ξ 0)).const_mul (-lam ^ 2)
    have hsum' : HasDerivAt
        (fun u ↦ -((0 + 1 : ℕ) : ℝ) * lam ^ 2 *
          ((((0 + 1 : ℕ) : ℝ) + 1) * m ^ 2 * jacobiCnExt m (lam * u) ^ (0 + 1 + 2) +
            ((0 + 1 : ℕ) : ℝ) * (1 - 2 * m ^ 2) * jacobiCnExt m (lam * u) ^ (0 + 1) +
            (((0 + 1 : ℕ) : ℝ) - 1) * (m ^ 2 - 1) * jacobiCnExt m (lam * u) ^ (0 + 1 - 2)))
        (-lam ^ 2 *
          (2 * m ^ 2 *
              (-(3 : ℕ) * lam * jacobiCnExt m (lam * ξ) ^ 2 *
                jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)) +
            (1 - 2 * m ^ 2) *
              (-(1 : ℕ) * lam * jacobiCnExt m (lam * ξ) ^ 0 *
                jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)) + 0)) ξ := by
      refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      simp only [Pi.add_apply, Nat.cast_one, zero_add, sub_self, zero_mul, add_zero, one_mul]
      ring
    refine hsum'.congr_deriv ?_
    norm_num
    ring
  · have h1 := (hasDerivAt_jacobiCnExt_pow 4 lam m ξ).const_mul (3 * m ^ 2)
    have h2 := (hasDerivAt_jacobiCnExt_pow 2 lam m ξ).const_mul (2 * (1 - 2 * m ^ 2))
    have hsum := ((h1.add h2).add (hasDerivAt_const ξ (m ^ 2 - 1))).const_mul (-2 * lam ^ 2)
    have hsum' : HasDerivAt
        (fun u ↦ -((0 + 1 + 1 : ℕ) : ℝ) * lam ^ 2 *
          ((((0 + 1 + 1 : ℕ) : ℝ) + 1) * m ^ 2 * jacobiCnExt m (lam * u) ^ (0 + 1 + 1 + 2) +
            ((0 + 1 + 1 : ℕ) : ℝ) * (1 - 2 * m ^ 2) * jacobiCnExt m (lam * u) ^ (0 + 1 + 1) +
            (((0 + 1 + 1 : ℕ) : ℝ) - 1) * (m ^ 2 - 1) *
              jacobiCnExt m (lam * u) ^ (0 + 1 + 1 - 2)))
        (-2 * lam ^ 2 *
          (3 * m ^ 2 *
              (-(4 : ℕ) * lam * jacobiCnExt m (lam * ξ) ^ 3 *
                jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)) +
            2 * (1 - 2 * m ^ 2) *
              (-(2 : ℕ) * lam * jacobiCnExt m (lam * ξ) ^ 1 *
                jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)) + 0)) ξ := by
      refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      simp only [Pi.add_apply, Nat.cast_add, Nat.cast_one, zero_add, tsub_self, pow_zero, mul_one]
      ring
    refine hsum'.congr_deriv ?_
    norm_num
    ring
  · have h1 := (hasDerivAt_jacobiCnExt_pow (k + 5) lam m ξ).const_mul
      (((k + 3 : ℕ) + 1 : ℝ) * m ^ 2)
    have h2 := (hasDerivAt_jacobiCnExt_pow (k + 3) lam m ξ).const_mul
      ((k + 3 : ℕ) * (1 - 2 * m ^ 2))
    have h3 := (hasDerivAt_jacobiCnExt_pow (k + 1) lam m ξ).const_mul
      (((k + 3 : ℕ) - 1 : ℝ) * (m ^ 2 - 1))
    have hsum := ((h1.add h2).add h3).const_mul (-((k + 3 : ℕ) : ℝ) * lam ^ 2)
    have hsum' : HasDerivAt
        (fun u ↦ -((k + 1 + 1 + 1 : ℕ) : ℝ) * lam ^ 2 *
          ((((k + 1 + 1 + 1 : ℕ) : ℝ) + 1) * m ^ 2 *
              jacobiCnExt m (lam * u) ^ (k + 1 + 1 + 1 + 2) +
            ((k + 1 + 1 + 1 : ℕ) : ℝ) * (1 - 2 * m ^ 2) *
              jacobiCnExt m (lam * u) ^ (k + 1 + 1 + 1) +
            (((k + 1 + 1 + 1 : ℕ) : ℝ) - 1) * (m ^ 2 - 1) *
              jacobiCnExt m (lam * u) ^ (k + 1 + 1 + 1 - 2)))
        (-((k + 3 : ℕ) : ℝ) * lam ^ 2 *
          ((((k + 3 : ℕ) + 1 : ℝ) * m ^ 2 *
              (-((k + 5 : ℕ) : ℝ) * lam * jacobiCnExt m (lam * ξ) ^ (k + 4) *
                jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ))) +
            ((k + 3 : ℕ) * (1 - 2 * m ^ 2) *
              (-((k + 3 : ℕ) : ℝ) * lam * jacobiCnExt m (lam * ξ) ^ (k + 2) *
                jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ))) +
            (((k + 3 : ℕ) - 1 : ℝ) * (m ^ 2 - 1) *
              (-((k + 1 : ℕ) : ℝ) * lam * jacobiCnExt m (lam * ξ) ^ k *
                jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ))))) ξ := by
      refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      have he0 : k + 1 + 1 + 1 = k + 3 := rfl
      have he1 : k + 1 + 1 + 1 + 2 = k + 5 := rfl
      have he2 : k + 1 + 1 + 1 - 2 = k + 1 := rfl
      rw [he0, he1, he2]
      simp only [Pi.add_apply]
    refine hsum'.congr_deriv ?_
    have hq1 : jacobiCnExt m (lam * ξ) ^ (k + 1 + 1 + 1 + 1) =
        jacobiCnExt m (lam * ξ) ^ (k + 4) := rfl
    have hq2 : jacobiCnExt m (lam * ξ) ^ (k + 1 + 1 + 1 - 1) =
        jacobiCnExt m (lam * ξ) ^ (k + 2) := rfl
    have hq3 : jacobiCnExt m (lam * ξ) ^ (k + 1 + 1 + 1 - 3) =
        jacobiCnExt m (lam * ξ) ^ k := rfl
    rw [hq1, hq2, hq3]
    push_cast
    ring

/-- `deriv` form of the third derivative identity for `u ↦ jacobiCnExt m (lam * u) ^ r`. -/
theorem deriv_deriv_deriv_jacobiCnExt_pow (r : ℕ) (lam m ξ : ℝ) :
    deriv (deriv (deriv (fun u ↦ jacobiCnExt m (lam * u) ^ r))) ξ =
      (r : ℝ) * lam ^ 3 * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) *
        (((r : ℝ) + 1) * ((r : ℝ) + 2) * m ^ 2 * jacobiCnExt m (lam * ξ) ^ (r + 1) +
          (r : ℝ) ^ 2 * (1 - 2 * m ^ 2) * jacobiCnExt m (lam * ξ) ^ (r - 1) +
          ((r : ℝ) - 1) * ((r : ℝ) - 2) * (m ^ 2 - 1) *
            jacobiCnExt m (lam * ξ) ^ (r - 3)) :=
  (hasDerivAt_deriv_deriv_jacobiCnExt_pow r lam m ξ).deriv

/-- First derivative of `cnoidalEval c n lam m` expressed termwise. -/
theorem hasDerivAt_cnoidalEval (c : ℕ → ℝ) (n : ℕ) (lam m ξ : ℝ) :
    HasDerivAt (cnoidalEval c n lam m)
      (∑ r ∈ Finset.range (n + 1),
        c r * (-(r : ℝ) * lam * jacobiCnExt m (lam * ξ) ^ (r - 1) *
          jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ))) ξ := by
  have hfun : cnoidalEval c n lam m =
      fun u ↦ ∑ r ∈ Finset.range (n + 1), c r * jacobiCnExt m (lam * u) ^ r := rfl
  rw [hfun]
  exact HasDerivAt.fun_sum fun r _ ↦ (hasDerivAt_jacobiCnExt_pow r lam m ξ).const_mul (c r)

/-- `deriv` form of the first derivative of `cnoidalEval c n lam m`. -/
theorem deriv_cnoidalEval (c : ℕ → ℝ) (n : ℕ) (lam m ξ : ℝ) :
    deriv (cnoidalEval c n lam m) ξ =
      ∑ r ∈ Finset.range (n + 1),
        c r * (-(r : ℝ) * lam * jacobiCnExt m (lam * ξ) ^ (r - 1) *
          jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)) :=
  (hasDerivAt_cnoidalEval c n lam m ξ).deriv

/-- Third derivative of `cnoidalEval c n lam m` expressed termwise. -/
theorem deriv_deriv_deriv_cnoidalEval (c : ℕ → ℝ) (n : ℕ) (lam m ξ : ℝ) :
    deriv (deriv (deriv (cnoidalEval c n lam m))) ξ =
      ∑ r ∈ Finset.range (n + 1),
        c r * ((r : ℝ) * lam ^ 3 * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) *
          (((r : ℝ) + 1) * ((r : ℝ) + 2) * m ^ 2 * jacobiCnExt m (lam * ξ) ^ (r + 1) +
            (r : ℝ) ^ 2 * (1 - 2 * m ^ 2) * jacobiCnExt m (lam * ξ) ^ (r - 1) +
            ((r : ℝ) - 1) * ((r : ℝ) - 2) * (m ^ 2 - 1) *
              jacobiCnExt m (lam * ξ) ^ (r - 3))) := by
  have h1 : deriv (cnoidalEval c n lam m) =
      fun u ↦ ∑ r ∈ Finset.range (n + 1), c r * deriv (fun v ↦ jacobiCnExt m (lam * v) ^ r) u := by
    ext u
    rw [deriv_cnoidalEval]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [deriv_jacobiCnExt_pow]
  have h2 : deriv (deriv (cnoidalEval c n lam m)) =
      fun u ↦ ∑ r ∈ Finset.range (n + 1),
        c r * deriv (deriv (fun v ↦ jacobiCnExt m (lam * v) ^ r)) u := by
    ext u
    rw [h1]
    have hs : HasDerivAt
        (fun w ↦ ∑ r ∈ Finset.range (n + 1),
          c r * deriv (fun v ↦ jacobiCnExt m (lam * v) ^ r) w)
        (∑ r ∈ Finset.range (n + 1),
          c r * deriv (deriv (fun v ↦ jacobiCnExt m (lam * v) ^ r)) u) u := by
      refine HasDerivAt.fun_sum fun r _ ↦ ?_
      have hpow : ContDiff ℝ 3 (fun v ↦ jacobiCnExt m (lam * v) ^ r) :=
        (contDiff_jacobiCnExt_comp lam m).pow r
      have hsub : DifferentiableAt ℝ (deriv (fun v ↦ jacobiCnExt m (lam * v) ^ r)) u :=
        (hpow.deriv' (n := 2)).differentiable (by decide) u
      exact hsub.hasDerivAt.const_mul (c r)
    exact hs.deriv
  rw [h2]
  have hs3 : HasDerivAt
      (fun w ↦ ∑ r ∈ Finset.range (n + 1),
        c r * deriv (deriv (fun v ↦ jacobiCnExt m (lam * v) ^ r)) w)
      (∑ r ∈ Finset.range (n + 1),
        c r * ((r : ℝ) * lam ^ 3 * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) *
          (((r : ℝ) + 1) * ((r : ℝ) + 2) * m ^ 2 * jacobiCnExt m (lam * ξ) ^ (r + 1) +
            (r : ℝ) ^ 2 * (1 - 2 * m ^ 2) * jacobiCnExt m (lam * ξ) ^ (r - 1) +
            ((r : ℝ) - 1) * ((r : ℝ) - 2) * (m ^ 2 - 1) *
              jacobiCnExt m (lam * ξ) ^ (r - 3)))) ξ := by
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    exact (hasDerivAt_deriv_deriv_jacobiCnExt_pow r lam m ξ).const_mul (c r)
  exact hs3.deriv

/-! ### Linear independence of powers of `cn(λξ, m)` -/

private noncomputable def coeffPoly (N : ℕ) (c : ℕ → ℝ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (N + 1), Polynomial.C (c r) * Polynomial.X ^ r

private lemma coeffPoly_eval (N : ℕ) (c : ℕ → ℝ) (y : ℝ) :
    (coeffPoly N c).eval y = ∑ r ∈ Finset.range (N + 1), c r * y ^ r := by
  simp [coeffPoly, Polynomial.eval_finsetSum]

private lemma coeff_of_coeffPoly_eq_zero {N : ℕ} {c : ℕ → ℝ} (hp : coeffPoly N c = 0) :
    ∀ r ≤ N, c r = 0 := by
  intro r hr
  have hmem : r ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
  have hcoeff : (coeffPoly N c).coeff r = 0 := by rw [hp, Polynomial.coeff_zero]
  rw [coeffPoly, Polynomial.finsetSum_coeff] at hcoeff
  simpa [Polynomial.coeff_C_mul_X_pow, hmem] using hcoeff

/-- Vanishing of a polynomial in `jacobiCnExt m (lam * ξ)` multiplied by
`-lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)` forces every coefficient to be `0`,
provided `lam ≠ 0` and `m ^ 2 ≤ 1`. -/
theorem eq_zero_of_sn_dn_mul_sum_jacobiCnExt_pow_eq_zero {lam m : ℝ}
    (hlam : lam ≠ 0) (hm : m ^ 2 ≤ 1) (N : ℕ) (h : ℕ → ℝ)
    (hz : ∀ ξ : ℝ,
      -lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) *
        (∑ q ∈ Finset.range (N + 1), h q * jacobiCnExt m (lam * ξ) ^ q) = 0) :
    ∀ q ≤ N, h q = 0 := by
  let p : Polynomial ℝ := coeffPoly N h
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p ?_
    rcases hm.lt_or_eq with hm_lt | hm_eq
    · refine (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun y hy ↦ ?_
      have hy_sq : y ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one y).mpr (abs_lt.mpr hy)
      have hs_pos : 0 < √(1 - y ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hy_sq)
      have hcircle : (√(1 - y ^ 2)) ^ 2 + y ^ 2 = 1 := by
        rw [Real.sq_sqrt (sub_nonneg.mpr hy_sq.le)]
        ring
      obtain ⟨u₀, hsn, hcn⟩ := exists_jacobiSnExt_cnExt_eq_of_sq_lt_one hm_lt hcircle
      have hdn_pos : 0 < jacobiDnExt m u₀ := jacobiDnExt_pos_of_sq_le_one hm u₀
      have harg : lam * (u₀ / lam) = u₀ := by field_simp [hlam]
      have hfac : -lam * jacobiSnExt m (lam * (u₀ / lam)) *
          jacobiDnExt m (lam * (u₀ / lam)) ≠ 0 := by
        rw [harg, hsn]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hlam) hs_pos.ne') hdn_pos.ne'
      have heq := hz (u₀ / lam)
      have hsum : ∑ q ∈ Finset.range (N + 1), h q * jacobiCnExt m (lam * (u₀ / lam)) ^ q = 0 :=
        (mul_eq_zero.mp heq).resolve_left hfac
      rw [harg, hcn] at hsum
      change p.IsRoot y
      rw [Polynomial.IsRoot, coeffPoly_eval, hsum]
    · have hinf : Set.Infinite (Set.range fun n : ℕ ↦ (Real.cosh ((n : ℝ) + 1))⁻¹) := by
        refine Set.infinite_range_of_injective fun n₁ n₂ hn ↦ ?_
        have hcosh : Real.cosh ((n₁ : ℝ) + 1) = Real.cosh ((n₂ : ℝ) + 1) := inv_inj.mp hn
        have habs : |(n₁ : ℝ) + 1| = |(n₂ : ℝ) + 1| := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact (Real.cosh_lt_cosh.mpr hlt).ne hcosh
          · exact (Real.cosh_lt_cosh.mpr hlt).ne' hcosh
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs
        exact Nat.cast_injective (add_right_cancel habs)
      refine hinf.mono ?_
      rintro y ⟨n, rfl⟩
      let u₀ : ℝ := (n : ℝ) + 1
      have hu₀ : 0 < u₀ := by positivity
      have hsn : jacobiSnExt m u₀ = Real.tanh u₀ := jacobiSnExt_of_sq_eq_one hm_eq u₀
      have hcn : jacobiCnExt m u₀ = (Real.cosh u₀)⁻¹ := jacobiCnExt_of_sq_eq_one hm_eq u₀
      have hdn : jacobiDnExt m u₀ = (Real.cosh u₀)⁻¹ := jacobiDnExt_of_sq_eq_one hm_eq u₀
      have htanh_pos : 0 < Real.tanh u₀ := by
        simpa only [Real.tanh_zero] using Real.tanh_lt_tanh_iff.mpr hu₀
      have hcosh_pos : 0 < (Real.cosh u₀)⁻¹ := inv_pos.mpr (Real.cosh_pos u₀)
      have harg : lam * (u₀ / lam) = u₀ := by field_simp [hlam]
      have hfac : -lam * jacobiSnExt m (lam * (u₀ / lam)) *
          jacobiDnExt m (lam * (u₀ / lam)) ≠ 0 := by
        rw [harg, hsn, hdn]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hlam) htanh_pos.ne') hcosh_pos.ne'
      have hsum : ∑ q ∈ Finset.range (N + 1), h q * jacobiCnExt m (lam * (u₀ / lam)) ^ q = 0 :=
        (mul_eq_zero.mp (hz (u₀ / lam))).resolve_left hfac
      rw [harg, hcn] at hsum
      change p.IsRoot ((Real.cosh u₀)⁻¹)
      rw [Polynomial.IsRoot, coeffPoly_eval, hsum]
  exact coeff_of_coeffPoly_eq_zero hp

/-- Vanishing of a polynomial in `jacobiCnExt m (lam * ξ)` across all `ξ : ℝ` forces every
coefficient to be `0`, for any `lam ≠ 0` and any real modulus `m`. -/
theorem eq_zero_of_sum_jacobiCnExt_pow_eq_zero {lam m : ℝ} (hlam : lam ≠ 0)
    (N : ℕ) (c : ℕ → ℝ)
    (hz : ∀ ξ : ℝ,
      ∑ r ∈ Finset.range (N + 1), c r * jacobiCnExt m (lam * ξ) ^ r = 0) :
    ∀ r ≤ N, c r = 0 := by
  let p : Polynomial ℝ := coeffPoly N c
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p ?_
    have hsub : ∃ c₀ < (1 : ℝ), c₀ ∈ Set.range (jacobiCnExt m) := by
      rcases lt_trichotomy (m ^ 2) 1 with hm | hm | hm
      · refine ⟨0, zero_lt_one, legendreK m, ?_⟩
        rw [jacobiCnExt_of_sq_lt_one hm, jacobiCn_legendreK hm]
      · refine ⟨(Real.cosh 1)⁻¹, ?_, 1, ?_⟩
        · have hcosh1 : 1 < Real.cosh 1 := by
            simpa only [Real.cosh_zero] using Real.cosh_lt_cosh.mpr (by norm_num : |(0 : ℝ)| < |1|)
          exact inv_lt_one_of_one_lt₀ hcosh1
        · exact jacobiCnExt_of_sq_eq_one hm 1
      · have hm0 : m ≠ 0 := by
          rintro rfl
          norm_num at hm
        have hminv : (m⁻¹) ^ 2 < 1 := by
          rw [inv_pow]
          exact inv_lt_one_of_one_lt₀ hm
        have hsqrt : √(1 - (m⁻¹) ^ 2) < 1 := by
          have hpos : 0 < (m⁻¹) ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hm0)
          have hlt : 1 - (m⁻¹) ^ 2 < 1 := by linarith
          simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (sub_nonneg.mpr hminv.le) hlt
        refine ⟨√(1 - (m⁻¹) ^ 2), hsqrt, m⁻¹ * legendreK m⁻¹, ?_⟩
        rw [jacobiCnExt_of_one_lt_sq hm, show m * (m⁻¹ * legendreK m⁻¹) = legendreK m⁻¹ by
          field_simp [hm0], jacobiDn_legendreK hminv]
    rcases hsub with ⟨c₀, hc₀_lt, u₀, hu₀⟩
    have hIcc_sub : Set.Icc c₀ 1 ⊆ Set.range (fun ξ ↦ jacobiCnExt m (lam * ξ)) := by
      intro y hy
      have hcont : Continuous (fun ξ ↦ jacobiCnExt m (lam * ξ)) :=
        (continuous_jacobiCnExt m).comp (continuous_const.mul continuous_id)
      have h0 : jacobiCnExt m (lam * 0) = 1 := by simp
      have hu : jacobiCnExt m (lam * (u₀ / lam)) = c₀ := by
        rw [show lam * (u₀ / lam) = u₀ by field_simp [hlam], hu₀]
      rcases le_or_gt (u₀ / lam) 0 with hle | hlt
      · have hivt : Set.Icc c₀ 1 ⊆ (fun ξ ↦ jacobiCnExt m (lam * ξ)) '' Set.Icc (u₀ / lam) 0 := by
          rw [← hu, ← h0]
          exact intermediate_value_Icc hle hcont.continuousOn
        exact (hivt.trans (Set.image_subset_range _ _)) hy
      · have hivt : Set.Icc c₀ 1 ⊆ (fun ξ ↦ jacobiCnExt m (lam * ξ)) '' Set.Icc 0 (u₀ / lam) := by
          rw [← h0, ← hu]
          exact intermediate_value_Icc' hlt.le hcont.continuousOn
        exact (hivt.trans (Set.image_subset_range _ _)) hy
    refine ((Set.Ioo_infinite hc₀_lt).mono Set.Ioo_subset_Icc_self).mono ?_
    intro y hy
    obtain ⟨ξ, rfl⟩ := hIcc_sub hy
    change p.IsRoot (jacobiCnExt m (lam * ξ))
    rw [Polynomial.IsRoot, coeffPoly_eval, hz ξ]
  exact coeff_of_coeffPoly_eq_zero hp

/-- Characterization of identically vanishing `cnoidalEval c N lam m` for `lam ≠ 0`. -/
theorem cnoidalEval_eq_zero_iff {lam m : ℝ} (hlam : lam ≠ 0) (N : ℕ) (c : ℕ → ℝ) :
    (∀ ξ : ℝ, cnoidalEval c N lam m ξ = 0) ↔ ∀ r ≤ N, c r = 0 := by
  constructor
  · exact eq_zero_of_sum_jacobiCnExt_pow_eq_zero hlam N c
  · intro h ξ
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [h r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), zero_mul]

end Papers.arxiv_2402_16756

end
