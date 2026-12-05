module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ho, Uri Shumlak, "Hybridizable
   discontinuous Galerkin methods for solving the two-fluid plasma model", arXiv:2405.02182,
   https://arxiv.org/abs/2405.02182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2405_02182.ModelDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear PDE Validation Solutions and Circularly Polarized Dispersion

Formalizes Section 4 (linear advection, diffusion, and wave validation tests) and Section 5
(L/R circularly polarized two-fluid dispersion relation) of Ho and Shumlak (`arXiv:2405.02182`):
1. Differential operators `timeDeriv`, `spaceDeriv`, `grad3`, `div3`, `laplacian3` on
   `EuclideanSpace ℝ (Fin 3) → ℝ → ℝ` and compatibility with `fderiv ℝ`.
2. Section 4.1 3D linear advection PDE, 1-periodic analytical solution `advectionExact`, and
   verification on `advectionVel = ![1, 1/2, 2]`.
3. Section 4.2 3D linear diffusion PDE, first-order HDG form, repaired analytical solution
   `diffusionExact`, and the line 675 erratum `erratum_line675_diffusionLiteral_fails_pde`.
4. Section 4.3 3D linear wave equation: general equivalence theorem deriving `u = ∇q` and
   `∂_{tt} q - c² Δq = 0` from the first-order system, plus verification of `waveExact`.
5. Section 5 L/R circularly polarized dispersion relation equivalence, immobile-ion cutoff
   comparison with Section 2, and compatibility with `ModelDefs` parameters.

## Main declarations

* `Papers.arxiv_2405_02182.timeDeriv`, `Papers.arxiv_2405_02182.spaceDeriv`,
  `Papers.arxiv_2405_02182.grad3`, `Papers.arxiv_2405_02182.div3`,
  `Papers.arxiv_2405_02182.laplacian3`.
* `Papers.arxiv_2405_02182.advectionExact`,
  `Papers.arxiv_2405_02182.advectionExact_solves_pde`.
* `Papers.arxiv_2405_02182.diffusionExact`, `Papers.arxiv_2405_02182.diffusionLiteral`,
  `Papers.arxiv_2405_02182.diffusionExact_solves_pde`,
  `Papers.arxiv_2405_02182.erratum_line675_diffusionLiteral_fails_pde`.
* `Papers.arxiv_2405_02182.waveFirstOrder_implies_secondOrder`,
  `Papers.arxiv_2405_02182.waveExact`, `Papers.arxiv_2405_02182.waveExact_solves_firstOrder`,
  `Papers.arxiv_2405_02182.waveExact_solves_secondOrder`.
* `Papers.arxiv_2405_02182.circularDispersionRel`,
  `Papers.arxiv_2405_02182.circularDispersionRel_iff_cubic`,
  `Papers.arxiv_2405_02182.immobileIonCubic_factorization`.

## Source correspondence

* `siam_tf_hdg_paper.tex`, Section 4 (`sec:convergence`),
  lines 645–717, and Section 5 (`sec:plasma_tests`), lines 853–860.
-/

namespace Papers.arxiv_2405_02182

open Real

public section

noncomputable section

/-! ### Differential Operators on 3D Euclidean Space-Time -/

/-- Temporal partial derivative `∂_t f(r, t)`. -/
def timeDeriv (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : ℝ := deriv (fun s ↦ f r s) t

/-- Definitional unfolding of `timeDeriv`. -/
theorem timeDeriv_def :
    timeDeriv = fun f (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦ deriv (fun s ↦ f r s) t := by
  rfl

/-- Evaluation of `timeDeriv`. -/
@[simp] theorem timeDeriv_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    timeDeriv f r t = deriv (fun s ↦ f r s) t := by rfl

/-- Spatial partial derivative `∂_{x_i} f(r, t)` along coordinate `i : Fin 3`. -/
def spaceDeriv (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  deriv (fun h : ℝ ↦ f (r + EuclideanSpace.single i h) t) 0

/-- Definitional unfolding of `spaceDeriv`. -/
theorem spaceDeriv_def :
    spaceDeriv = fun i f (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
      deriv (fun h : ℝ ↦ f (r + EuclideanSpace.single i h) t) 0 := by rfl

/-- Evaluation of `spaceDeriv`. -/
@[simp] theorem spaceDeriv_apply (i : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    spaceDeriv i f r t = deriv (fun h : ℝ ↦ f (r + EuclideanSpace.single i h) t) 0 := by rfl

/-- Spatial gradient `∇f(r, t)` in `Fin 3 → ℝ`. -/
def grad3 (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : Fin 3 → ℝ := fun i ↦ spaceDeriv i f r t

/-- Definitional unfolding of `grad3`. -/
theorem grad3_def :
    grad3 = fun f (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) ↦
      spaceDeriv i f r t := by rfl

/-- Componentwise evaluation of `grad3`. -/
@[simp] theorem grad3_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) :
    grad3 f r t i = spaceDeriv i f r t := by rfl

/-- Spatial divergence `∇ · u(r, t) = ∑ i, ∂_{x_i} u_i(r, t)`. -/
def div3 (u : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℝ) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : ℝ := ∑ i : Fin 3, spaceDeriv i (fun x s ↦ u x s i) r t

/-- Definitional unfolding of `div3`. -/
theorem div3_def :
    div3 = fun u (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
      ∑ i : Fin 3, spaceDeriv i (fun x s ↦ u x s i) r t := by rfl

/-- Evaluation of `div3`. -/
@[simp] theorem div3_apply (u : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    div3 u r t = ∑ i : Fin 3, spaceDeriv i (fun x s ↦ u x s i) r t := by rfl

/-- Spatial Laplacian `Δf = ∑ i, ∂_{x_i x_i} f`. -/
def laplacian3 (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : ℝ := ∑ i : Fin 3, spaceDeriv i (spaceDeriv i f) r t

/-- Definitional unfolding of `laplacian3`. -/
theorem laplacian3_def :
    laplacian3 = fun f (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
      ∑ i : Fin 3, spaceDeriv i (spaceDeriv i f) r t := by rfl

/-- Evaluation of `laplacian3`. -/
@[simp] theorem laplacian3_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    laplacian3 f r t = ∑ i : Fin 3, spaceDeriv i (spaceDeriv i f) r t := by rfl

/-- Compatibility of `spaceDeriv` with the directional Fréchet derivative `fderiv ℝ`. -/
theorem spaceDeriv_eq_fderiv {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : HasFDerivAt (fun x ↦ f x t) L r) (i : Fin 3) :
    spaceDeriv i f r t = L (EuclideanSpace.single i 1) := by
  have hline :
      HasDerivAt (fun h : ℝ ↦ r + EuclideanSpace.single i h)
        (EuclideanSpace.single i 1) 0 := by
    have hsm :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add r
    refine (hsm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun h ↦ ?_)).congr_deriv
      (one_smul ℝ _)
    ext j; simp
  have hr0 : r + EuclideanSpace.single i (0 : ℝ) = r := by ext j; simp
  have hf0 : HasFDerivAt (fun x ↦ f x t) L (r + EuclideanSpace.single i (0 : ℝ)) := by
    rwa [hr0]
  simpa [Function.comp_def] using (hf0.comp_hasDerivAt 0 hline).deriv

/-- Unconditional linearity of `div3` under scalar multiplication. -/
theorem div3_const_mul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    div3 (fun x s i ↦ c * u x s i) r t = c * div3 u r t := by
  simp only [div3_apply, spaceDeriv_apply, deriv_const_mul_field, Finset.mul_sum]

private lemma add_single_apply (r : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (c : ℝ) (k : Fin 3) :
    (r + EuclideanSpace.single j c) k = r k + if k = j then c else 0 := by
  rw [PiLp.add_apply]; fin_cases j <;> fin_cases k <;> simp

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hgf : ∀ s, g s = f s) (hder : f' = g') : HasDerivAt g g' x :=
  (h.congr_of_eventuallyEq (Filter.Eventually.of_forall hgf)).congr_deriv hder

private lemma hasDerivAt_fun_mul3 {f g h : ℝ → ℝ} {f' g' h' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun s ↦ f s * g s * h s)
      (f' * g x * h x + f x * g' * h x + f x * g x * h') x :=
  hasDerivAt_congr ((hf.mul hg).mul hh) (fun _ ↦ rfl) (by dsimp only [Pi.mul_apply]; ring)

private lemma hasDerivAt_cos_linear (a b x : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (a * s + b)) (-a * Real.sin (a * x + b)) x := by
  have hlin : HasDerivAt (fun s ↦ a * s + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  simpa [mul_comm, neg_mul] using hlin.cos

private lemma hasDerivAt_sin_linear (a b x : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (a * s + b)) (a * Real.cos (a * x + b)) x := by
  have hlin : HasDerivAt (fun s ↦ a * s + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  simpa [mul_comm] using hlin.sin

private lemma hasDerivAt_sin_twoPi_shift (x : ℝ) :
    HasDerivAt (fun h ↦ Real.sin (2 * Real.pi * (x + h)))
      (2 * Real.pi * Real.cos (2 * Real.pi * x)) 0 :=
  hasDerivAt_congr (hasDerivAt_sin_linear (2 * Real.pi) (2 * Real.pi * x) 0)
    (fun s ↦ by ring_nf) (by ring_nf)

private lemma hasDerivAt_cos_twoPi_shift (x : ℝ) :
    HasDerivAt (fun h ↦ Real.cos (2 * Real.pi * (x + h)))
      (-(2 * Real.pi) * Real.sin (2 * Real.pi * x)) 0 :=
  hasDerivAt_congr (hasDerivAt_cos_linear (2 * Real.pi) (2 * Real.pi * x) 0)
    (fun s ↦ by ring_nf) (by ring_nf)

private def sinProd3 (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 1) * Real.sin (2 * Real.pi * r 2)

private def sinProd3Deriv (i : Fin 3) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  match i with
  | 0 => 2 * Real.pi * Real.cos (2 * Real.pi * r 0) *
      Real.sin (2 * Real.pi * r 1) * Real.sin (2 * Real.pi * r 2)
  | 1 => 2 * Real.pi * Real.sin (2 * Real.pi * r 0) *
      Real.cos (2 * Real.pi * r 1) * Real.sin (2 * Real.pi * r 2)
  | 2 => 2 * Real.pi * Real.sin (2 * Real.pi * r 0) *
      Real.sin (2 * Real.pi * r 1) * Real.cos (2 * Real.pi * r 2)

private lemma sinProd3_periodic (r : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    sinProd3 (r + EuclideanSpace.single j 1) = sinProd3 r := by
  have hs (k : Fin 3) :
      Real.sin (2 * Real.pi * (r + EuclideanSpace.single j (1 : ℝ)) k) =
        Real.sin (2 * Real.pi * r k) := by
    rw [add_single_apply]; split_ifs
    · rw [show 2 * Real.pi * (r k + 1) = 2 * Real.pi * r k + 2 * Real.pi by ring,
        Real.sin_add_two_pi]
    · simp only [add_zero]
  rw [sinProd3, sinProd3, hs 0, hs 1, hs 2]

private lemma spaceDeriv_mul_sinProd3 (A : ℝ → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (i : Fin 3) : spaceDeriv i (fun x s ↦ A s * sinProd3 x) r t = A t * sinProd3Deriv i r := by
  rw [spaceDeriv_apply]
  fin_cases i
  · exact (hasDerivAt_congr (((hasDerivAt_sin_twoPi_shift (r 0)).const_mul (A t)).mul_const
      (Real.sin (2 * Real.pi * r 1) * Real.sin (2 * Real.pi * r 2)))
      (fun h ↦ by simp [sinProd3, PiLp.add_apply]; ring) (by simp [sinProd3Deriv]; ring)).deriv
  · exact (hasDerivAt_congr (((hasDerivAt_sin_twoPi_shift (r 1)).const_mul
      (A t * Real.sin (2 * Real.pi * r 0))).mul_const (Real.sin (2 * Real.pi * r 2)))
      (fun h ↦ by simp [sinProd3, PiLp.add_apply]; ring) (by simp [sinProd3Deriv]; ring)).deriv
  · exact (hasDerivAt_congr ((hasDerivAt_sin_twoPi_shift (r 2)).const_mul
      (A t * Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 1)))
      (fun h ↦ by simp [sinProd3, PiLp.add_apply]; ring) (by simp [sinProd3Deriv]; ring)).deriv

private lemma spaceDeriv_spaceDeriv_mul_sinProd3 (A : ℝ → ℝ) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (i : Fin 3) :
    spaceDeriv i (spaceDeriv i (fun x s ↦ A s * sinProd3 x)) r t =
      -((2 * Real.pi) ^ 2) * (A t * sinProd3 r) := by
  rw [spaceDeriv_apply, show (fun h : ℝ ↦
      spaceDeriv i (fun x s ↦ A s * sinProd3 x) (r + EuclideanSpace.single i h) t) =
      fun h : ℝ ↦ A t * sinProd3Deriv i (r + EuclideanSpace.single i h) from
      funext fun h ↦ spaceDeriv_mul_sinProd3 A (r + EuclideanSpace.single i h) t i]
  fin_cases i
  · exact (hasDerivAt_congr (((hasDerivAt_cos_twoPi_shift (r 0)).const_mul
      (2 * Real.pi * A t)).mul_const
        (Real.sin (2 * Real.pi * r 1) * Real.sin (2 * Real.pi * r 2)))
      (fun h ↦ by simp [sinProd3Deriv, PiLp.add_apply]; ring) (by simp [sinProd3]; ring)).deriv
  · exact (hasDerivAt_congr (((hasDerivAt_cos_twoPi_shift (r 1)).const_mul
      (2 * Real.pi * A t * Real.sin (2 * Real.pi * r 0))).mul_const
        (Real.sin (2 * Real.pi * r 2)))
      (fun h ↦ by simp [sinProd3Deriv, PiLp.add_apply]; ring) (by simp [sinProd3]; ring)).deriv
  · exact (hasDerivAt_congr ((hasDerivAt_cos_twoPi_shift (r 2)).const_mul
      (2 * Real.pi * A t * Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 1)))
      (fun h ↦ by simp [sinProd3Deriv, PiLp.add_apply]; ring) (by simp [sinProd3]; ring)).deriv

private lemma hasDerivAt_time_mul_sinProd3 {A A' : ℝ → ℝ}
    (hA : ∀ t, HasDerivAt A (A' t) t) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ A s * sinProd3 r) (A' t * sinProd3 r) t := (hA t).mul_const (sinProd3 r)

/-! ### Section 4.1: 3D Linear Advection -/

/-- Section 4.1 advection velocity `a = [1, 1/2, 2]` (line 649). -/
def advectionVel : Fin 3 → ℝ := ![1, 1 / 2, 2]

/-- Definitional unfolding of `advectionVel`. -/
theorem advectionVel_def : advectionVel = ![1, 1 / 2, 2] := by rfl

/-- Exact analytical solution `q_a(x, y, z, t)` for 3D linear advection (line 652). -/
def advectionExact (a : Fin 3 → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * (r 0 - a 0 * t)) *
    Real.cos (2 * Real.pi * (r 1 - a 1 * t)) * Real.cos (2 * Real.pi * (r 2 - a 2 * t))

/-- Definitional unfolding of `advectionExact`. -/
theorem advectionExact_def :
    advectionExact = fun (a : Fin 3 → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
      Real.cos (2 * Real.pi * (r 0 - a 0 * t)) *
        Real.cos (2 * Real.pi * (r 1 - a 1 * t)) *
        Real.cos (2 * Real.pi * (r 2 - a 2 * t)) := by rfl

/-- Evaluation of `advectionExact`. -/
@[simp] theorem advectionExact_apply (a : Fin 3 → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    advectionExact a r t = Real.cos (2 * Real.pi * (r 0 - a 0 * t)) *
      Real.cos (2 * Real.pi * (r 1 - a 1 * t)) * Real.cos (2 * Real.pi * (r 2 - a 2 * t)) := by
  rfl

/-- `advectionExact` is `1`-periodic in each spatial coordinate. -/
theorem advectionExact_periodic (a : Fin 3 → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (k : Fin 3) : advectionExact a (r + EuclideanSpace.single k 1) t = advectionExact a r t := by
  have hc (i : Fin 3) :
      Real.cos (2 * Real.pi * ((r + EuclideanSpace.single k (1 : ℝ)) i - a i * t)) =
        Real.cos (2 * Real.pi * (r i - a i * t)) := by
    rw [add_single_apply]; split_ifs
    · rw [show 2 * Real.pi * (r i + 1 - a i * t) =
        2 * Real.pi * (r i - a i * t) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    · simp only [add_zero]
  rw [advectionExact_apply, advectionExact_apply, hc 0, hc 1, hc 2]

private lemma hasDerivAt_cos_advection_t (x v t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (2 * Real.pi * (x - v * s)))
      (2 * Real.pi * v * Real.sin (2 * Real.pi * (x - v * t))) t :=
  hasDerivAt_congr (hasDerivAt_cos_linear (-(2 * Real.pi * v)) (2 * Real.pi * x) t)
    (fun s ↦ by ring_nf) (by ring_nf)

private lemma hasDerivAt_cos_advection_x (x v t : ℝ) :
    HasDerivAt (fun h ↦ Real.cos (2 * Real.pi * (x + h - v * t)))
      (-(2 * Real.pi) * Real.sin (2 * Real.pi * (x - v * t))) 0 :=
  hasDerivAt_congr (hasDerivAt_cos_linear (2 * Real.pi) (2 * Real.pi * (x - v * t)) 0)
    (fun s ↦ by ring_nf) (by ring_nf)

private lemma hasDerivAt_advectionExact_time (a : Fin 3 → ℝ) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    HasDerivAt (fun s ↦ advectionExact a r s)
      (2 * Real.pi * a 0 * Real.sin (2 * Real.pi * (r 0 - a 0 * t)) *
          Real.cos (2 * Real.pi * (r 1 - a 1 * t)) * Real.cos (2 * Real.pi * (r 2 - a 2 * t)) +
        2 * Real.pi * a 1 * Real.cos (2 * Real.pi * (r 0 - a 0 * t)) *
          Real.sin (2 * Real.pi * (r 1 - a 1 * t)) * Real.cos (2 * Real.pi * (r 2 - a 2 * t)) +
        2 * Real.pi * a 2 * Real.cos (2 * Real.pi * (r 0 - a 0 * t)) *
          Real.cos (2 * Real.pi * (r 1 - a 1 * t)) *
          Real.sin (2 * Real.pi * (r 2 - a 2 * t))) t :=
  (hasDerivAt_fun_mul3 (hasDerivAt_cos_advection_t (r 0) (a 0) t)
    (hasDerivAt_cos_advection_t (r 1) (a 1) t)
    (hasDerivAt_cos_advection_t (r 2) (a 2) t)).congr_deriv (by ring)

private lemma hasDerivAt_advectionExact_space (a : Fin 3 → ℝ) (r : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun h : ℝ ↦ advectionExact a (r + EuclideanSpace.single i h) t)
      (match i with
      | 0 => -(2 * Real.pi) * Real.sin (2 * Real.pi * (r 0 - a 0 * t)) *
          Real.cos (2 * Real.pi * (r 1 - a 1 * t)) * Real.cos (2 * Real.pi * (r 2 - a 2 * t))
      | 1 => -(2 * Real.pi) * Real.cos (2 * Real.pi * (r 0 - a 0 * t)) *
          Real.sin (2 * Real.pi * (r 1 - a 1 * t)) * Real.cos (2 * Real.pi * (r 2 - a 2 * t))
      | 2 => -(2 * Real.pi) * Real.cos (2 * Real.pi * (r 0 - a 0 * t)) *
          Real.cos (2 * Real.pi * (r 1 - a 1 * t)) * Real.sin (2 * Real.pi * (r 2 - a 2 * t)))
      0 := by
  fin_cases i
  · exact hasDerivAt_congr (((hasDerivAt_cos_advection_x (r 0) (a 0) t).mul_const
      (Real.cos (2 * Real.pi * (r 1 - a 1 * t)))).mul_const
      (Real.cos (2 * Real.pi * (r 2 - a 2 * t))))
      (fun h ↦ by simp [advectionExact_apply, PiLp.add_apply]) (by ring)
  · exact hasDerivAt_congr (((hasDerivAt_cos_advection_x (r 1) (a 1) t).const_mul
      (Real.cos (2 * Real.pi * (r 0 - a 0 * t)))).mul_const
      (Real.cos (2 * Real.pi * (r 2 - a 2 * t))))
      (fun h ↦ by simp [advectionExact_apply, PiLp.add_apply]) (by ring)
  · exact hasDerivAt_congr ((hasDerivAt_cos_advection_x (r 2) (a 2) t).const_mul
      (Real.cos (2 * Real.pi * (r 0 - a 0 * t)) * Real.cos (2 * Real.pi * (r 1 - a 1 * t))))
      (fun h ↦ by simp [advectionExact_apply, PiLp.add_apply]) (by ring)

/-- `advectionExact a` solves the 3D linear advection PDE `∂_t q + ∇ · (a q) = 0` for all
velocity vectors `a`, points `r`, and times `t`. -/
theorem advectionExact_solves_pde (a : Fin 3 → ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    timeDeriv (advectionExact a) r t + div3 (fun x s i ↦ a i * advectionExact a x s) r t = 0 := by
  rw [timeDeriv_apply, (hasDerivAt_advectionExact_time a r t).deriv]
  simp only [div3_apply, spaceDeriv_apply, deriv_const_mul_field, Fin.sum_univ_three]
  rw [(hasDerivAt_advectionExact_space a r t 0).deriv,
    (hasDerivAt_advectionExact_space a r t 1).deriv,
    (hasDerivAt_advectionExact_space a r t 2).deriv]
  ring

/-- Benchmark specialization of `advectionExact_solves_pde` at `advectionVel = ![1, 1/2, 2]`. -/
theorem advectionExact_benchmark_solves_pde (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    timeDeriv (advectionExact advectionVel) r t +
      div3 (fun x s i ↦ advectionVel i * advectionExact advectionVel x s) r t = 0 :=
  advectionExact_solves_pde advectionVel r t

/-! ### Section 4.2: 3D Linear Diffusion and Line 675 Erratum -/

/-- Repaired exact solution `q_a(x, y, z, t)` for 3D linear diffusion (correcting `sin(2π x)`
repeated in the second factor at line 675 to `sin(2π y)`). -/
def diffusionExact (k : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  Real.exp (-3 * (2 * Real.pi) ^ 2 * k * t) *
    Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 1) * Real.sin (2 * Real.pi * r 2)

/-- Definitional unfolding of `diffusionExact`. -/
theorem diffusionExact_def :
    diffusionExact = fun (k : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
      Real.exp (-3 * (2 * Real.pi) ^ 2 * k * t) * Real.sin (2 * Real.pi * r 0) *
        Real.sin (2 * Real.pi * r 1) * Real.sin (2 * Real.pi * r 2) := by rfl

/-- Evaluation of `diffusionExact`. -/
@[simp] theorem diffusionExact_apply (k : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    diffusionExact k r t = Real.exp (-3 * (2 * Real.pi) ^ 2 * k * t) *
      Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 1) *
      Real.sin (2 * Real.pi * r 2) := by rfl

/-- Literal source formula at line 675 with `sin(2π x) sin(2π x) sin(2π z)`. -/
def diffusionLiteral (k : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  Real.exp (-3 * (2 * Real.pi) ^ 2 * k * t) *
    Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 2)

/-- Definitional unfolding of `diffusionLiteral`. -/
theorem diffusionLiteral_def :
    diffusionLiteral = fun (k : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
      Real.exp (-3 * (2 * Real.pi) ^ 2 * k * t) * Real.sin (2 * Real.pi * r 0) *
        Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 2) := by rfl

/-- Evaluation of `diffusionLiteral`. -/
@[simp] theorem diffusionLiteral_apply (k : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    diffusionLiteral k r t = Real.exp (-3 * (2 * Real.pi) ^ 2 * k * t) *
      Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 0) *
      Real.sin (2 * Real.pi * r 2) := by rfl

/-- Initial condition of `diffusionExact` at `t = 0`. -/
theorem diffusionExact_at_zero (k : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    diffusionExact k r 0 = Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 1) *
      Real.sin (2 * Real.pi * r 2) := by simp

private lemma diffusionExact_eq_mul_sinProd3 (k : ℝ) :
    diffusionExact k = fun r t ↦ Real.exp (-3 * (2 * Real.pi) ^ 2 * k * t) * sinProd3 r := by
  ext r t; simp [diffusionExact, sinProd3, mul_assoc]

/-- `diffusionExact` is `1`-periodic in each spatial coordinate. -/
theorem diffusionExact_periodic (k : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (j : Fin 3) :
    diffusionExact k (r + EuclideanSpace.single j 1) t = diffusionExact k r t := by
  rw [diffusionExact_eq_mul_sinProd3]; dsimp only; rw [sinProd3_periodic]

/-- `diffusionExact k` solves the second-order 3D linear diffusion equation
`∂_t q - k Δq = 0` and its first-order HDG decomposition `u = ∇q`, `∂_t q - ∇ · (k u) = 0`. -/
theorem diffusionExact_solves_pde (k : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    let u := grad3 (diffusionExact k)
    timeDeriv (diffusionExact k) r t - k * laplacian3 (diffusionExact k) r t = 0 ∧
      u r t - grad3 (diffusionExact k) r t = 0 ∧
      timeDeriv (diffusionExact k) r t - div3 (fun x s i ↦ k * u x s i) r t = 0 := by
  intro u
  let A : ℝ → ℝ := fun s ↦ Real.exp (-3 * (2 * Real.pi) ^ 2 * k * s)
  have hA : ∀ s, HasDerivAt A (-3 * (2 * Real.pi) ^ 2 * k * A s) s := fun s ↦
    hasDerivAt_congr ((hasDerivAt_id s).const_mul (-3 * (2 * Real.pi) ^ 2 * k)).exp
      (fun τ ↦ by simp [A]) (by simp only [A, id_eq]; ring)
  have hq_eq : diffusionExact k = fun x s ↦ A s * sinProd3 x := diffusionExact_eq_mul_sinProd3 k
  have ht : timeDeriv (diffusionExact k) r t =
      -3 * (2 * Real.pi) ^ 2 * k * diffusionExact k r t := by
    rw [timeDeriv_apply, hq_eq, (hasDerivAt_time_mul_sinProd3 hA r t).deriv]; ring
  have hlap : laplacian3 (diffusionExact k) r t =
      -3 * (2 * Real.pi) ^ 2 * diffusionExact k r t := by
    rw [laplacian3_apply, Fin.sum_univ_three, hq_eq, spaceDeriv_spaceDeriv_mul_sinProd3,
      spaceDeriv_spaceDeriv_mul_sinProd3, spaceDeriv_spaceDeriv_mul_sinProd3]; ring
  have hdiv : div3 (fun x s i ↦ k * u x s i) r t = k * laplacian3 (diffusionExact k) r t := by
    rw [div3_const_mul, div3_apply, laplacian3_apply]; rfl
  refine ⟨?_, sub_self _, ?_⟩
  · rw [ht, hlap]; ring
  · rw [hdiv, ht, hlap]; ring

/-- **Erratum (line 675)**: the literal source formula `diffusionLiteral` with
`sin(2πx) sin(2πx) sin(2πz)` fails the diffusion PDE at `r = (0, 0, 1/4)`, `t = 0` with
residual `-8 π² k ≠ 0` whenever `k ≠ 0` (in particular for `k = 10⁻²`). -/
theorem erratum_line675_diffusionLiteral_fails_pde {k : ℝ} (hk : k ≠ 0) :
    let r : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1 / 4]
    timeDeriv (diffusionLiteral k) r 0 - k * laplacian3 (diffusionLiteral k) r 0 =
        -8 * Real.pi ^ 2 * k ∧
      timeDeriv (diffusionLiteral k) r 0 - k * laplacian3 (diffusionLiteral k) r 0 ≠ 0 := by
  intro r
  have hr0 : r 0 = 0 := rfl
  have hr2 : r 2 = 1 / 4 := rfl
  have ht0 : timeDeriv (diffusionLiteral k) r 0 = 0 := by
    have hfun : (fun s ↦ diffusionLiteral k r s) = fun _ ↦ 0 := by
      ext s; simp [diffusionLiteral_apply, hr0]
    rw [timeDeriv_apply, hfun, deriv_const]
  have hdx : ∀ x : EuclideanSpace ℝ (Fin 3),
      spaceDeriv 0 (diffusionLiteral k) x 0 =
        4 * Real.pi * Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 0) *
          Real.sin (2 * Real.pi * x 2) := by
    intro x
    have hs := hasDerivAt_sin_twoPi_shift (x 0)
    have hd := (hs.mul hs).mul_const (Real.sin (2 * Real.pi * x 2))
    rw [spaceDeriv_apply]
    exact (hasDerivAt_congr hd
      (fun h ↦ by simp [diffusionLiteral_apply, PiLp.add_apply])
      (by dsimp only [Pi.mul_apply]; simp only [add_zero]; ring)).deriv
  have hdxx : spaceDeriv 0 (spaceDeriv 0 (diffusionLiteral k)) r 0 = 8 * Real.pi ^ 2 := by
    have hfun :
        (fun h : ℝ ↦ spaceDeriv 0 (diffusionLiteral k) (r + EuclideanSpace.single 0 h) 0) =
          fun h : ℝ ↦ 4 * Real.pi * Real.sin (2 * Real.pi * h) *
            Real.cos (2 * Real.pi * h) := by
      ext h; rw [hdx, add_single_apply, add_single_apply]
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, hr0, hr2, zero_add, add_zero]
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    rw [spaceDeriv_apply, hfun]
    have hd := ((hasDerivAt_sin_twoPi_shift 0).const_mul (4 * Real.pi)).mul
      (hasDerivAt_cos_twoPi_shift 0)
    exact (hasDerivAt_congr hd
      (fun h ↦ by dsimp only [Pi.mul_apply]; simp only [zero_add]) (by simp; ring)).deriv
  have hdyy : spaceDeriv 1 (spaceDeriv 1 (diffusionLiteral k)) r 0 = 0 := by
    have hdy (x : EuclideanSpace ℝ (Fin 3)) : spaceDeriv 1 (diffusionLiteral k) x 0 = 0 := by
      rw [spaceDeriv_apply, show (fun h : ℝ ↦
        diffusionLiteral k (x + EuclideanSpace.single 1 h) 0) = fun _ ↦ diffusionLiteral k x 0
        from funext fun _ ↦ by simp [diffusionLiteral_apply, PiLp.add_apply], deriv_const]
    rw [spaceDeriv_apply, show (fun h : ℝ ↦
      spaceDeriv 1 (diffusionLiteral k) (r + EuclideanSpace.single 1 h) 0) = fun _ ↦ 0 from
      funext fun _ ↦ hdy _, deriv_const]
  have hdzz : spaceDeriv 2 (spaceDeriv 2 (diffusionLiteral k)) r 0 = 0 := by
    have hdz (h : ℝ) :
        spaceDeriv 2 (diffusionLiteral k) (r + EuclideanSpace.single 2 h) 0 = 0 := by
      rw [spaceDeriv_apply, show (fun s : ℝ ↦ diffusionLiteral k
        (r + EuclideanSpace.single 2 h + EuclideanSpace.single 2 s) 0) = fun _ ↦ 0 from
        funext fun _ ↦ by simp [diffusionLiteral_apply, PiLp.add_apply, hr0], deriv_const]
    rw [spaceDeriv_apply, show (fun h : ℝ ↦
      spaceDeriv 2 (diffusionLiteral k) (r + EuclideanSpace.single 2 h) 0) = fun _ ↦ 0 from
      funext hdz, deriv_const]
  have hres :
      timeDeriv (diffusionLiteral k) r 0 - k * laplacian3 (diffusionLiteral k) r 0 =
        -8 * Real.pi ^ 2 * k := by
    rw [ht0, laplacian3_apply, Fin.sum_univ_three, hdxx, hdyy, hdzz]; ring
  refine ⟨hres, ?_⟩
  rw [hres]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)) hk

/-! ### Section 4.3: 3D Linear Wave Equation Equivalence and Analytical Solution -/

/-- Conservation of the gradient constraint `u - ∇q` in time for any solution of the
first-order wave system (eqs. 696–698, 708–710). -/
theorem waveFirstOrder_grad_residual_const
    {q v : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℝ}
    (hq_t : ∀ r t, HasDerivAt (fun s ↦ q r s) (v r t) t)
    (hu_t : ∀ r t i, HasDerivAt (fun s ↦ u r s i) (spaceDeriv i v r t) t)
    (hq_xt : ∀ r t i,
      HasDerivAt (fun s ↦ spaceDeriv i q r s) (spaceDeriv i (timeDeriv q) r t) t)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) :
    u r t i - spaceDeriv i q r t = u r 0 i - spaceDeriv i q r 0 := by
  have hqt_eq : timeDeriv q = v := by ext x s; exact (hq_t x s).deriv
  have hdiff (s : ℝ) : HasDerivAt (fun τ ↦ u r τ i - spaceDeriv i q r τ) 0 s := by
    have h1 := hu_t r s i
    have h2 := hq_xt r s i
    rw [hqt_eq] at h2
    exact hasDerivAt_congr (h1.sub h2) (fun _ ↦ rfl) (sub_self _)
  exact is_const_of_deriv_eq_zero
    (fun s ↦ (hdiff s).differentiableAt) (fun s ↦ (hdiff s).deriv) t 0

/-- **Section 4.3 PDE Equivalence (lines 706–716)**: any sufficiently regular solution `(q, u, v)`
of the first-order wave system `∂_t q = v`, `∂_t u = ∇v`, `∂_t v = ∇ · (c² u)` with initial
compatibility `u(r, 0) = ∇q(r, 0)` satisfies `u = ∇q` everywhere and solves the second-order
wave equation `∂_{tt} q - c² Δq = 0`. -/
theorem waveFirstOrder_implies_secondOrder
    {q v : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → Fin 3 → ℝ} (c : ℝ)
    (hq_t : ∀ r t, HasDerivAt (fun s ↦ q r s) (v r t) t)
    (hu_t : ∀ r t i, HasDerivAt (fun s ↦ u r s i) (spaceDeriv i v r t) t)
    (hv_t : ∀ r t, HasDerivAt (fun s ↦ v r s) (div3 (fun x s i ↦ c ^ 2 * u x s i) r t) t)
    (hq_xt : ∀ r t i,
      HasDerivAt (fun s ↦ spaceDeriv i q r s) (spaceDeriv i (timeDeriv q) r t) t)
    (hu_init : ∀ r i, u r 0 i = spaceDeriv i q r 0) :
    (∀ r t, u r t = grad3 q r t) ∧
      (∀ r t, timeDeriv (timeDeriv q) r t - c ^ 2 * laplacian3 q r t = 0) := by
  have hu_eq : ∀ r t, u r t = grad3 q r t := fun r t ↦ by
    ext i
    have hres := waveFirstOrder_grad_residual_const hq_t hu_t hq_xt r t i
    rw [hu_init r i, sub_self, sub_eq_zero] at hres
    exact hres
  refine ⟨hu_eq, fun r t ↦ ?_⟩
  have hqt_eq : ∀ x, (fun s ↦ timeDeriv q x s) = fun s ↦ v x s := fun x ↦ by
    ext s; exact (hq_t x s).deriv
  have htt : timeDeriv (timeDeriv q) r t = div3 (fun x s i ↦ c ^ 2 * u x s i) r t := by
    rw [timeDeriv_apply, hqt_eq r]; exact (hv_t r t).deriv
  have hdiv_eq : div3 (fun x s i ↦ c ^ 2 * u x s i) r t = c ^ 2 * laplacian3 q r t := by
    rw [div3_const_mul, div3_apply, laplacian3_apply]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun x s ↦ u x s i) = spaceDeriv i q from
      funext fun x ↦ funext fun s ↦ congr_fun (hu_eq x s) i]
  rw [htt, hdiv_eq, sub_self]

/-- Exact analytical solution `q_a(x, y, z, t)` for the 3D linear wave equation (line 700). -/
def waveExact (c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * t * Real.sqrt (3 * c ^ 2)) *
    Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 1) * Real.sin (2 * Real.pi * r 2)

/-- Definitional unfolding of `waveExact`. -/
theorem waveExact_def :
    waveExact = fun (c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) ↦
      Real.cos (2 * Real.pi * t * Real.sqrt (3 * c ^ 2)) *
        Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 1) *
        Real.sin (2 * Real.pi * r 2) := by rfl

/-- Evaluation of `waveExact`. -/
@[simp] theorem waveExact_apply (c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    waveExact c r t =
      Real.cos (2 * Real.pi * t * Real.sqrt (3 * c ^ 2)) *
        Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 1) *
        Real.sin (2 * Real.pi * r 2) := by rfl

private lemma waveExact_eq_mul_sinProd3 (c : ℝ) :
    waveExact c = fun r t ↦ Real.cos (2 * Real.pi * t * Real.sqrt (3 * c ^ 2)) * sinProd3 r := by
  ext r t; simp [waveExact, sinProd3, mul_assoc]

/-- `waveExact` is `1`-periodic in each spatial coordinate. -/
theorem waveExact_periodic (c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (j : Fin 3) :
    waveExact c (r + EuclideanSpace.single j 1) t = waveExact c r t := by
  rw [waveExact_eq_mul_sinProd3]; dsimp only; rw [sinProd3_periodic]

/-- `(waveExact c, ∂_t waveExact c, ∇ waveExact c)` satisfies every hypothesis of the
first-order wave system (eqs. 696–698) as well as mixed-partial commutativity for all `c : ℝ`. -/
theorem waveExact_solves_firstOrder (c : ℝ) :
    let q := waveExact c
    let v := timeDeriv (waveExact c)
    let u := grad3 (waveExact c)
    (∀ r t, HasDerivAt (fun s ↦ q r s) (v r t) t) ∧
      (∀ r t i, HasDerivAt (fun s ↦ u r s i) (spaceDeriv i v r t) t) ∧
      (∀ r t, HasDerivAt (fun s ↦ v r s) (div3 (fun x s i ↦ c ^ 2 * u x s i) r t) t) ∧
      (∀ r t i,
        HasDerivAt (fun s ↦ spaceDeriv i q r s) (spaceDeriv i (timeDeriv q) r t) t) ∧
      (∀ r i, u r 0 i = spaceDeriv i q r 0) := by
  intro q v u
  let ω : ℝ := 2 * Real.pi * Real.sqrt (3 * c ^ 2)
  let A : ℝ → ℝ := fun s ↦ Real.cos (ω * s)
  let A' : ℝ → ℝ := fun s ↦ -ω * Real.sin (ω * s)
  have hA : ∀ t, HasDerivAt A (A' t) t := fun t ↦
    hasDerivAt_congr (hasDerivAt_cos_linear ω 0 t) (fun s ↦ by simp [A, ω]) (by simp [A', ω])
  have hA' : ∀ t, HasDerivAt A' (-ω ^ 2 * A t) t := fun t ↦
    hasDerivAt_congr ((hasDerivAt_sin_linear ω 0 t).const_mul (-ω))
      (fun s ↦ by simp [A']) (by simp only [A, add_zero]; ring)
  have hq_eq : q = fun x s ↦ A s * sinProd3 x := by
    ext x s; rw [show q = waveExact c from rfl, waveExact_apply]; dsimp only [A, sinProd3]
    rw [show 2 * Real.pi * s * Real.sqrt (3 * c ^ 2) = ω * s by dsimp only [ω]; ring]; ring
  have hv_eq : v = fun x s ↦ A' s * sinProd3 x := by
    ext x s; rw [show v = timeDeriv q from rfl, timeDeriv_apply, hq_eq]
    exact (hasDerivAt_time_mul_sinProd3 hA x s).deriv
  have hq_t : ∀ r t, HasDerivAt (fun s ↦ q r s) (v r t) t := fun r t ↦ by
    rw [hv_eq, hq_eq]; exact hasDerivAt_time_mul_sinProd3 hA r t
  have hu_t : ∀ r t i, HasDerivAt (fun s ↦ u r s i) (spaceDeriv i v r t) t := fun r t i ↦ by
    rw [show (fun s ↦ u r s i) = fun s ↦ A s * sinProd3Deriv i r from
        funext fun s ↦ by rw [show u = grad3 q from rfl, grad3_apply, hq_eq,
          spaceDeriv_mul_sinProd3],
      show spaceDeriv i v r t = A' t * sinProd3Deriv i r from by
        rw [hv_eq, spaceDeriv_mul_sinProd3]]
    exact (hA t).mul_const (sinProd3Deriv i r)
  have hv_t : ∀ r t, HasDerivAt (fun s ↦ v r s) (div3 (fun x s i ↦ c ^ 2 * u x s i) r t) t :=
    fun r t ↦ by
      have hωsq : ω ^ 2 = 3 * (2 * Real.pi) ^ 2 * c ^ 2 := by
        dsimp only [ω]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hdiv : div3 (fun x s i ↦ c ^ 2 * u x s i) r t = -ω ^ 2 * A t * sinProd3 r := by
        rw [div3_const_mul, div3_apply, Fin.sum_univ_three]
        change c ^ 2 * (spaceDeriv 0 (spaceDeriv 0 q) r t +
          spaceDeriv 1 (spaceDeriv 1 q) r t + spaceDeriv 2 (spaceDeriv 2 q) r t) = _
        rw [hq_eq, spaceDeriv_spaceDeriv_mul_sinProd3, spaceDeriv_spaceDeriv_mul_sinProd3,
          spaceDeriv_spaceDeriv_mul_sinProd3, hωsq]; ring
      rw [hdiv, hv_eq]
      exact hasDerivAt_congr (hasDerivAt_time_mul_sinProd3 hA' r t) (fun _ ↦ rfl) (by ring)
  exact ⟨hq_t, hu_t, hv_t, hu_t, fun _ _ ↦ rfl⟩

/-- `waveExact c` solves the second-order 3D linear wave equation `∂_{tt} q - c² Δq = 0` for
every wave speed `c : ℝ` (via `waveFirstOrder_implies_secondOrder`). -/
theorem waveExact_solves_secondOrder (c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    timeDeriv (timeDeriv (waveExact c)) r t - c ^ 2 * laplacian3 (waveExact c) r t = 0 := by
  obtain ⟨hq_t, hu_t, hv_t, hq_xt, hu_init⟩ := waveExact_solves_firstOrder c
  exact (waveFirstOrder_implies_secondOrder c hq_t hu_t hv_t hq_xt hu_init).2 r t

/-! ### Section 5: Circularly Polarized Two-Fluid Dispersion Equivalence -/

/-- Section 5 circularly polarized L/R wave dispersion relation (eq. 855):
`(c₀/V_A)² k² / ω² = 1 - ω_{pe}² / (ω (ω + sgn ω_{ce}))`. -/
def circularDispersionRel (c0VA k ω ωpe ωce sgn : ℝ) : Prop :=
  c0VA ^ 2 * k ^ 2 / ω ^ 2 = 1 - ωpe ^ 2 / (ω * (ω + sgn * ωce))

/-- Definitional unfolding of `circularDispersionRel`. -/
theorem circularDispersionRel_def (c0VA k ω ωpe ωce sgn : ℝ) :
    circularDispersionRel c0VA k ω ωpe ωce sgn =
      (c0VA ^ 2 * k ^ 2 / ω ^ 2 = 1 - ωpe ^ 2 / (ω * (ω + sgn * ωce))) := by rfl

/-- Polynomial (cleared-denominator) cubic form of the Section 5 dispersion relation:
`(ω² - (c₀/V_A)² k²)(ω + sgn ω_{ce}) - ω ω_{pe}²`. -/
def circularDispersionCubic (c0VA k ω ωpe ωce sgn : ℝ) : ℝ :=
  (ω ^ 2 - c0VA ^ 2 * k ^ 2) * (ω + sgn * ωce) - ω * ωpe ^ 2

/-- Definitional unfolding of `circularDispersionCubic`. -/
theorem circularDispersionCubic_def (c0VA k ω ωpe ωce sgn : ℝ) :
    circularDispersionCubic c0VA k ω ωpe ωce sgn =
      (ω ^ 2 - c0VA ^ 2 * k ^ 2) * (ω + sgn * ωce) - ω * ωpe ^ 2 := by rfl

/-- Away from the poles `ω = 0` and `ω + sgn ω_{ce} = 0`, the circularly polarized dispersion
relation is equivalent to `circularDispersionCubic = 0`. -/
theorem circularDispersionRel_iff_cubic {c0VA k ω ωpe ωce sgn : ℝ} (hω : ω ≠ 0)
    (hres : ω + sgn * ωce ≠ 0) :
    circularDispersionRel c0VA k ω ωpe ωce sgn ↔
      circularDispersionCubic c0VA k ω ωpe ωce sgn = 0 := by
  rw [circularDispersionRel_def, circularDispersionCubic_def]
  constructor
  · intro h
    have hmul := congr_arg (· * (ω ^ 2 * (ω + sgn * ωce))) h
    field_simp [hω, hres] at hmul; linear_combination -hmul
  · intro h; field_simp [hω, hres]; linear_combination -h

/-- Section 2 source-Jacobian characteristic cubic polynomial in `z` (eqs. 280–299, with
the squared constant coefficient matching `sourceJacobian9` in `ModelDefs`). -/
def sourceDispersionCubic (c0VA wpi2 wpe2 wci wce sgnZ z : ℝ) : ℝ :=
  z ^ 3 + (wci ^ 2 + wce ^ 2 + 2 * (wpi2 + wpe2) * c0VA ^ 2) * z ^ 2 +
    (wci ^ 2 * wce ^ 2 + 2 * (wpi2 * wce ^ 2 + wpe2 * wci ^ 2) * c0VA ^ 2 +
      (wpi2 + wpe2) ^ 2 * c0VA ^ 4) * z +
    (wpe2 * wci + sgnZ * wpi2 * wce) ^ 2 * c0VA ^ 4

/-- Definitional unfolding of `sourceDispersionCubic`. -/
theorem sourceDispersionCubic_def (c0VA wpi2 wpe2 wci wce sgnZ z : ℝ) :
    sourceDispersionCubic c0VA wpi2 wpe2 wci wce sgnZ z =
      z ^ 3 + (wci ^ 2 + wce ^ 2 + 2 * (wpi2 + wpe2) * c0VA ^ 2) * z ^ 2 +
        (wci ^ 2 * wce ^ 2 + 2 * (wpi2 * wce ^ 2 + wpe2 * wci ^ 2) * c0VA ^ 2 +
          (wpi2 + wpe2) ^ 2 * c0VA ^ 4) * z +
        (wpe2 * wci + sgnZ * wpi2 * wce) ^ 2 * c0VA ^ 4 := by rfl

/-- At `k = 0`, the product of the L-mode (`sgn = 1`) and R-mode (`sgn = -1`) cutoff
quadratics reproduces the nonzero quadratic factor of the Section 2 cubic in the immobile-ion
limit (`ω_{p,i}² = 0, ω_{c,i} = 0`) at `z = -ω²` and `ω_{pe}² = (c₀/V_A)² ω_{p,e,2}²`. -/
theorem immobileIonCubic_factorization (c0VA wpe2 wce sgnZ ω : ℝ) :
    sourceDispersionCubic c0VA 0 wpe2 0 wce sgnZ (-ω ^ 2) =
      (-ω ^ 2) * (ω * (ω + wce) - wpe2 * c0VA ^ 2) * (ω * (ω - wce) - wpe2 * c0VA ^ 2) := by
  rw [sourceDispersionCubic_def]; ring

/-- Combined L/R cutoff equivalence at `k = 0`: `ω` solves either the L-mode or R-mode cutoff
dispersion relation `1 - ω_{pe}² / (ω (ω ± ω_{ce})) = 0` iff `z = -ω²` is a root of the
nonzero factor of the Section 2 immobile-ion cubic (when `ω_{pe}² = ω_{p,e,2}² (c₀/V_A)²`). -/
theorem circularCutoff_iff_immobileIonCubic {c0VA wpe2 wce ωpe ω : ℝ}
    (hwpe : ωpe ^ 2 = wpe2 * c0VA ^ 2) (hω : ω ≠ 0) (hp : ω + wce ≠ 0) (hm : ω - wce ≠ 0) :
    (circularDispersionRel c0VA 0 ω ωpe wce 1 ∨
        circularDispersionRel c0VA 0 ω ωpe wce (-1)) ↔
      (-ω ^ 2) ^ 2 + (wce ^ 2 + 2 * wpe2 * c0VA ^ 2) * (-ω ^ 2) +
        wpe2 ^ 2 * c0VA ^ 4 = 0 := by
  have hp' : ω + (1 : ℝ) * wce ≠ 0 := by simpa using hp
  have hm' : ω + (-1 : ℝ) * wce ≠ 0 := by simpa [sub_eq_add_neg] using hm
  rw [circularDispersionRel_iff_cubic hω hp', circularDispersionRel_iff_cubic hω hm',
    circularDispersionCubic_def, circularDispersionCubic_def]
  have hfac :
      (-ω ^ 2) ^ 2 + (wce ^ 2 + 2 * wpe2 * c0VA ^ 2) * (-ω ^ 2) + wpe2 ^ 2 * c0VA ^ 4 =
        (ω * (ω + wce) - ωpe ^ 2) * (ω * (ω - wce) - ωpe ^ 2) := by rw [hwpe]; ring
  have hL : (ω ^ 2 - c0VA ^ 2 * 0 ^ 2) * (ω + 1 * wce) - ω * ωpe ^ 2 =
      ω * (ω * (ω + wce) - ωpe ^ 2) := by ring
  have hR : (ω ^ 2 - c0VA ^ 2 * 0 ^ 2) * (ω + -1 * wce) - ω * ωpe ^ 2 =
      ω * (ω * (ω - wce) - ωpe ^ 2) := by ring
  rw [hL, hR, hfac, mul_eq_zero, mul_eq_zero, mul_eq_zero]; tauto

/-- Section 5 electron plasma frequency `ω_{pe} = (ω_p τ) √(n_e Z_e² / m_e)` (eq. 857). -/
def section5OmegaPe (P : TwoFluidParameters) (nE : ℝ) : ℝ :=
  omegaPTau P * Real.sqrt (nE * P.zE ^ 2 / P.mE)

/-- Definitional unfolding of `section5OmegaPe`. -/
theorem section5OmegaPe_def (P : TwoFluidParameters) (nE : ℝ) :
    section5OmegaPe P nE = omegaPTau P * Real.sqrt (nE * P.zE ^ 2 / P.mE) := by rfl

/-- Section 5 electron cyclotron frequency `ω_{ce} = (L / δ_p) |Z_e| ‖B‖ / m_e` (eq. 859). -/
def section5OmegaCe (P : TwoFluidParameters) (B : Fin 3 → ℝ) : ℝ :=
  P.invSkinDepth * (|P.zE| * Real.sqrt (B ⬝ᵥ B) / P.mE)

/-- Definitional unfolding of `section5OmegaCe`. -/
theorem section5OmegaCe_def (P : TwoFluidParameters) (B : Fin 3 → ℝ) :
    section5OmegaCe P B = P.invSkinDepth * (|P.zE| * Real.sqrt (B ⬝ᵥ B) / P.mE) := by rfl

/-- Compatibility of Section 5 `ω_{pe}, ω_{ce}` with `ModelDefs.plasmaFreqSqE`,
`ModelDefs.cyclotronFreqE`, and `ModelDefs.omegaPTau`. -/
theorem section5Frequencies_eq_modelDefs {P : TwoFluidParameters} (hmE : 0 < P.mE)
    {nE : ℝ} (hnE : 0 ≤ nE) (B : Fin 3 → ℝ) :
    section5OmegaPe P nE ^ 2 = omegaPTau P ^ 2 * plasmaFreqSqE P (nE * P.mE) ∧
      section5OmegaCe P B = P.invSkinDepth * cyclotronFreqE P B := by
  have hmE_ne : P.mE ≠ 0 := hmE.ne'
  have hnonneg : 0 ≤ nE * P.zE ^ 2 / P.mE := by positivity
  constructor
  · rw [section5OmegaPe_def, mul_pow, Real.sq_sqrt hnonneg, plasmaFreqSqE_def,
      TwoFluidParameters.alphaE_def]
    field_simp [hmE_ne]
  · rw [section5OmegaCe_def, cyclotronFreqE_def, TwoFluidParameters.alphaE_def, abs_div,
      abs_of_pos hmE]
    ring

/-- When `L/δ_p = 1` and `c₀/V_A = 1` (as in the Section 5 dispersion benchmark),
`section5OmegaPe` and `section5OmegaCe` match `ModelDefs.plasmaFreqSqE` and
`ModelDefs.cyclotronFreqE` directly. -/
theorem section5Frequencies_normalized {P : TwoFluidParameters} (hmE : 0 < P.mE)
    (hinv : P.invSkinDepth = 1) (hc : P.lightSpeedRatio = 1)
    {nE : ℝ} (hnE : 0 ≤ nE) (B : Fin 3 → ℝ) :
    section5OmegaPe P nE ^ 2 = plasmaFreqSqE P (nE * P.mE) ∧
      section5OmegaCe P B = cyclotronFreqE P B := by
  have h := section5Frequencies_eq_modelDefs hmE hnE B
  have htau : omegaPTau P = 1 := by rw [omegaPTau_def, hc, hinv, mul_one]
  simpa [htau, hinv] using h

/-- For `dispersionBenchmarkParameters` (using `ModelDefs.dispersionBenchmarkParameters_valid`),
`section5OmegaPe` and `section5OmegaCe` satisfy `section5Frequencies_eq_modelDefs`. -/
theorem section5Frequencies_dispersionBenchmark {nE : ℝ} (hnE : 0 ≤ nE) (B : Fin 3 → ℝ) :
    section5OmegaPe dispersionBenchmarkParameters nE ^ 2 =
        omegaPTau dispersionBenchmarkParameters ^ 2 *
          plasmaFreqSqE dispersionBenchmarkParameters
            (nE * dispersionBenchmarkParameters.mE) ∧
      section5OmegaCe dispersionBenchmarkParameters B =
        dispersionBenchmarkParameters.invSkinDepth *
          cyclotronFreqE dispersionBenchmarkParameters B := by
  have hp := (TwoFluidParameters.isPhysical_def dispersionBenchmarkParameters).mp
    dispersionBenchmarkParameters_valid.1
  exact section5Frequencies_eq_modelDefs hp.2.1 hnE B

end

end

end Papers.arxiv_2405_02182
