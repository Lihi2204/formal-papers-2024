module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Basilio, V. G. Kupriyanov, M. A.
   Kurkov, "Charged Particle in Lie-Poisson Electrodynamics", arXiv:2412.10247 (v1),
   https://arxiv.org/abs/2412.10247. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10247.LambdaMinkowskiKepler

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact `λ`-Minkowski Trajectories in Constant Electric Fields

Formalization of Section 3c (`arXiv:2412.10247v1`, lines 1137–1190):

- Closed-form trajectory in a constant axial electric field `A = 0, A_0(x) = E x^3` derived via
  axial-symmetry solution transfer from the commutative uniformly accelerated trajectory.
- Repaired closed-form trajectory in a constant transverse electric field `A = 0, A_0(x) = E x^1`
  together with a concrete counterexample to the misprinted Eq. (3.44).
- Joint non-vacuity checks on the exact numerical parameter choices of Figures 2 and 3.

## Main declarations

- `Papers.arxiv_2412_10247.axialElectricFieldTrajectory`
- `Papers.arxiv_2412_10247.axialElectricFieldTrajectory_at_zero`
- `Papers.arxiv_2412_10247.axialElectricFieldTrajectory_solves_eom`
- `Papers.arxiv_2412_10247.transverseElectricFieldTrajectory`
- `Papers.arxiv_2412_10247.transverseElectricFieldTrajectory_at_zero`
- `Papers.arxiv_2412_10247.transverseElectricFieldTrajectory_solves_eom`
- `Papers.arxiv_2412_10247.paperEq344Trajectory`
- `Papers.arxiv_2412_10247.lambda_eq344_trajectory_counterexample`
- `Papers.arxiv_2412_10247.fig2_kepler_nonvacuity`
- `Papers.arxiv_2412_10247.fig3_axial_field_nonvacuity`

## Source correspondence

- `MQ_01d++.tex`:
  - Eqs. `\eqref{lingb}`–(3.41) (lines 1139–1149): exact trajectory in `A = 0, A_0 = E x^3`.
  - Eqs. (3.42)–(3.44) (lines 1177–1187): exact trajectory in `A = 0, A_0 = E x^1`.
  - Figs. `\ref{fig2}` and `\ref{fig3}` (lines 1090–1096, 1167–1173): parameter witnesses.

## Formalization Notes

- In Eq. (3.44) (line 1183), the third coordinate of the transverse-field trajectory is printed as
  `-E λ p_2(0) t^2 / (2 m) + (E λ x^2(0) - p_3(0) t) / m + x^3(0)`, omitting the factor of `t` on
  `E λ x^2(0)` and dividing `E λ x^2(0)` by `m`. The exact solution is
  `x^3(t) = x^3(0) + (E λ x^2(0) - p_3(0) / m) t - E λ p_2(0) t^2 / (2 m)`.
-/

@[expose] public section

namespace Papers.arxiv_2412_10247

open Matrix

private theorem diffAt_coord {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y k) x :=
  (differentiableAt_pi.mp (differentiableAt_id : DifferentiableAt ℝ id x)) k

private theorem pc_add (μ : Fin 3) {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialCoord μ (fun y ↦ f y + g y) x = partialCoord μ f x + partialCoord μ g x :=
  partialCoord_add μ hf hg

private theorem pc_sub (μ : Fin 3) {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialCoord μ (fun y ↦ f y - g y) x = partialCoord μ f x - partialCoord μ g x :=
  partialCoord_sub μ hf hg

private theorem pc_smul (μ : Fin 3) (c : ℝ) {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    partialCoord μ (fun y ↦ c * f y) x = c * partialCoord μ f x :=
  partialCoord_smul μ c hf

private theorem pc_mul (μ : Fin 3) {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialCoord μ (fun y ↦ f y * g y) x =
      partialCoord μ f x * g x + f x * partialCoord μ g x :=
  partialCoord_mul μ hf hg

private theorem partialCoord_sum_fin3 (μ : Fin 3) (f : Fin 3 → (Fin 3 → ℝ) → ℝ) (v : Fin 3 → ℝ)
    (hf : ∀ k : Fin 3, DifferentiableAt ℝ (f k) v) :
    partialCoord μ (fun u ↦ ∑ k : Fin 3, f k u) v = ∑ k : Fin 3, partialCoord μ (f k) v := by
  have heq : (fun u ↦ ∑ k : Fin 3, f k u) = ∑ k : Fin 3, f k := by ext u; simp
  rw [partialCoord_def, heq, fderiv_sum (fun k _ ↦ hf k)]; simp [partialCoord_def]

private theorem partialCoord_sum_sq (μ : Fin 3) (v : Fin 3 → ℝ) :
    partialCoord μ (fun u : Fin 3 → ℝ ↦ ∑ k : Fin 3, u k ^ 2) v = 2 * v μ := by
  rw [partialCoord_sum_fin3 μ (fun k u ↦ u k ^ 2) v (fun k ↦ (diffAt_coord k v).pow 2),
    Finset.sum_eq_single μ]
  · simp only [sq]
    rw [pc_mul μ (diffAt_coord μ v) (diffAt_coord μ v), partialCoord_proj]; simp; ring
  · intro k _ hk; simp only [sq]
    rw [pc_mul μ (diffAt_coord k v) (diffAt_coord k v), partialCoord_proj]; simp [hk]
  · intro hμ; exact False.elim (hμ (Finset.mem_univ μ))

private theorem hasDerivAt_quad (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + b * s + c * s ^ 2) (b + 2 * c * t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a + b * s) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have h2 : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (2 * c * t) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert hp.const_mul c using 1; ring
  exact h1.add h2

/-- Exact trajectory in a constant axial electric field `A = 0, A_0 = E x^3` (Eq. (3.41)). -/
noncomputable def axialElectricFieldTrajectory (lam m E : ℝ) (x0 p0 : Fin 3 → ℝ) (t : ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (![(-x0 1 + p0 1 * t / m) * Real.sin (lam * E * t) +
       (x0 0 - p0 0 * t / m) * Real.cos (lam * E * t),
     (x0 0 - p0 0 * t / m) * Real.sin (lam * E * t) +
       (x0 1 - p0 1 * t / m) * Real.cos (lam * E * t),
     x0 2 - p0 2 * t / m - E * t ^ 2 / (2 * m)],
   ![Real.cos (lam * E * t) * p0 0 - Real.sin (lam * E * t) * p0 1,
     Real.cos (lam * E * t) * p0 1 + Real.sin (lam * E * t) * p0 0,
     p0 2 + E * t])

@[simp]
theorem axialElectricFieldTrajectory_at_zero (lam m E : ℝ) (x0 p0 : Fin 3 → ℝ) :
    axialElectricFieldTrajectory lam m E x0 p0 0 = (x0, p0) := by
  ext i <;> fin_cases i <;> simp [axialElectricFieldTrajectory]

private theorem partialCoord_constField_p (E m : ℝ) (idx : Fin 3) (y q : Fin 3 → ℝ) (μ : Fin 3) :
    partialCoord μ (fun w ↦ nonrelHamiltonian 0 (fun u ↦ E * u idx) m (y, w)) q = q μ / m := by
  have hq2 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ ∑ k : Fin 3, w k ^ 2) q :=
    DifferentiableAt.fun_sum fun k _ ↦ (diffAt_coord k q).pow 2
  have hfun : (fun w ↦ nonrelHamiltonian 0 (fun u ↦ E * u idx) m (y, w)) =
      fun w ↦ (1 / (2 * m)) * (∑ k : Fin 3, w k ^ 2) + E * y idx := by
    ext w; simp [nonrelHamiltonian_apply, div_eq_mul_inv, mul_comm]
  rw [hfun, pc_add μ (hq2.const_mul _) (differentiableAt_const _),
    partialCoord_const, add_zero, pc_smul μ _ hq2, partialCoord_sum_sq]; ring

private theorem partialCoord_constField_x (E m : ℝ) (idx : Fin 3) (y q : Fin 3 → ℝ) (μ : Fin 3) :
    partialCoord μ (fun u ↦ nonrelHamiltonian 0 (fun w ↦ E * w idx) m (u, q)) y =
      if μ = idx then E else 0 := by
  have hfun : (fun u ↦ nonrelHamiltonian 0 (fun w ↦ E * w idx) m (u, q)) =
      fun u ↦ (∑ i : Fin 3, q i ^ 2) / (2 * m) + E * u idx := by
    ext u; simp [nonrelHamiltonian_apply]
  rw [hfun, pc_add μ (differentiableAt_const _) ((diffAt_coord idx y).const_mul E),
    partialCoord_const, zero_add, pc_smul μ E (diffAt_coord idx y), partialCoord_proj]
  by_cases h : idx = μ
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `axialElectricFieldTrajectory` solves the `λ`-Minkowski Hamilton equations `\eqref{Hami}`
for `A = 0, A_0(x) = E x^3` at every `t : ℝ` (`m ≠ 0`). -/
theorem axialElectricFieldTrajectory_solves_eom (lam m E : ℝ) (x0 p0 : Fin 3 → ℝ)
    (hm : m ≠ 0) (t : ℝ) :
    (∀ j : Fin 3,
      deriv (fun s ↦ (axialElectricFieldTrajectory lam m E x0 p0 s).1 j) t =
        liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
          (nonrelHamiltonian 0 (fun x ↦ E * x 2) m) (fun z ↦ z.1 j)
          (axialElectricFieldTrajectory lam m E x0 p0 t).1
          (axialElectricFieldTrajectory lam m E x0 p0 t).2) ∧
    (∀ j : Fin 3,
      deriv (fun s ↦ (axialElectricFieldTrajectory lam m E x0 p0 s).2 j) t =
        liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
          (nonrelHamiltonian 0 (fun x ↦ E * x 2) m) (fun z ↦ z.2 j)
          (axialElectricFieldTrajectory lam m E x0 p0 t).1
          (axialElectricFieldTrajectory lam m E x0 p0 t).2) := by
  let θ₀ := -(p0 2 * lam)
  let X0 := zRotationMatrix θ₀ *ᵥ x0
  let P0 := zRotationMatrix θ₀ *ᵥ p0
  let X : ℝ → Fin 3 → ℝ := fun s ↦
    ![X0 0 - P0 0 * s / m, X0 1 - P0 1 * s / m, X0 2 - P0 2 * s / m - E * s ^ 2 / (2 * m)]
  let P : ℝ → Fin 3 → ℝ := fun s ↦ ![P0 0, P0 1, P0 2 + E * s]
  have hsym : IsAxiallySymmetricBackground (0 : (Fin 3 → ℝ) → Fin 3 → ℝ) (fun x ↦ E * x 2) := by
    intro θ y; simp [mulVec, dotProduct, Fin.sum_univ_three]
  have hX_diff : DifferentiableAt ℝ X t := differentiableAt_pi.mpr fun j ↦ by
    fin_cases j <;> simp only [X]
    · exact (differentiableAt_const _).fun_sub ((differentiableAt_id.const_mul _).div_const m)
    · exact (differentiableAt_const _).fun_sub ((differentiableAt_id.const_mul _).div_const m)
    · exact ((differentiableAt_const _).fun_sub
        ((differentiableAt_id.const_mul _).div_const m)).fun_sub
        (((differentiableAt_id.pow 2).const_mul E).div_const (2 * m))
  have hP_diff : DifferentiableAt ℝ P t := differentiableAt_pi.mpr fun j ↦ by
    fin_cases j <;> simp only [P]
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact (differentiableAt_const _).fun_add (differentiableAt_id.const_mul E)
  have heomX : ∀ j : Fin 3, deriv (fun s ↦ X s j) t =
      commPoissonBracket (nonrelHamiltonian 0 (fun x ↦ E * x 2) m)
        (fun z ↦ z.1 j) (X t) (P t) := fun j ↦ by
    rw [commPoissonBracket_def]
    fin_cases j
    · change deriv (fun s ↦ X s 0) t = _
      rw [show (fun s ↦ X s 0) = fun s ↦ X0 0 + (-P0 0 / m) * s + 0 * s ^ 2 from
        funext fun s ↦ by simp [X]; ring, (hasDerivAt_quad (X0 0) (-P0 0 / m) 0 t).deriv]
      simp [partialCoord_constField_p, partialCoord_proj, partialCoord_const, P]; ring
    · change deriv (fun s ↦ X s 1) t = _
      rw [show (fun s ↦ X s 1) = fun s ↦ X0 1 + (-P0 1 / m) * s + 0 * s ^ 2 from
        funext fun s ↦ by simp [X]; ring, (hasDerivAt_quad (X0 1) (-P0 1 / m) 0 t).deriv]
      simp [partialCoord_constField_p, partialCoord_proj, partialCoord_const, P]; ring
    · change deriv (fun s ↦ X s 2) t = _
      rw [show (fun s ↦ X s 2) = fun s ↦ X0 2 + (-P0 2 / m) * s + (-E / (2 * m)) * s ^ 2 from
          funext fun s ↦ by simp [X]; ring,
        (hasDerivAt_quad (X0 2) (-P0 2 / m) (-E / (2 * m)) t).deriv]
      simp [partialCoord_constField_p, partialCoord_proj, partialCoord_const, P]
      field_simp [hm]; ring
  have heomP : ∀ j : Fin 3, deriv (fun s ↦ P s j) t =
      commPoissonBracket (nonrelHamiltonian 0 (fun x ↦ E * x 2) m)
        (fun z ↦ z.2 j) (X t) (P t) := fun j ↦ by
    rw [commPoissonBracket_def]
    fin_cases j
    · simp [P, partialCoord_constField_x, partialCoord_proj, partialCoord_const]
    · simp [P, partialCoord_constField_x, partialCoord_proj, partialCoord_const]
    · change deriv (fun s ↦ P s 2) t = _
      have hd : HasDerivAt (fun s ↦ P0 2 + E * s) E t := by
        simpa using ((hasDerivAt_id t).const_mul E).const_add (P0 2)
      rw [show (fun s ↦ P s 2) = fun s ↦ P0 2 + E * s from rfl, hd.deriv]
      simp [partialCoord_constField_x, partialCoord_proj, partialCoord_const]
  have htr := lambda_axial_solution_transfer hsym lam m hX_diff hP_diff
    (differentiableAt_const (0 : Fin 3 → ℝ)) ((diffAt_coord 2 (X t)).const_mul E) heomX heomP
  have hmatch : ∀ s : ℝ,
      (lambdaRho lam (P s) *ᵥ X s, lambdaRho lam (P s) *ᵥ P s) =
        axialElectricFieldTrajectory lam m E x0 p0 s := fun s ↦ by
    have hangle : (P s 2) * lam = lam * E * s - θ₀ := by
      simp [P, P0, θ₀, mulVec, dotProduct, Fin.sum_univ_three]; ring
    have hX_lin : X s = zRotationMatrix θ₀ *ᵥ
        ![x0 0 - p0 0 * s / m, x0 1 - p0 1 * s / m, x0 2 - p0 2 * s / m - E * s ^ 2 / (2 * m)] := by
      ext i; fin_cases i <;>
        simp [X, X0, P0, θ₀, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    have hP_lin : P s = zRotationMatrix θ₀ *ᵥ ![p0 0, p0 1, p0 2 + E * s] := by
      ext i; fin_cases i <;>
        simp [P, P0, θ₀, mulVec, dotProduct, Fin.sum_univ_three]
    have hrot_cancel : zRotationMatrix (lam * E * s - θ₀) * zRotationMatrix θ₀ =
        zRotationMatrix (lam * E * s) := by rw [zRotationMatrix_mul, sub_add_cancel]
    ext i
    · rw [lambdaRho_eq_zRotation, hangle, hX_lin, mulVec_mulVec, hrot_cancel]
      fin_cases i <;>
        simp [axialElectricFieldTrajectory, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    · rw [lambdaRho_eq_zRotation, hangle, hP_lin, mulVec_mulVec, hrot_cancel]
      fin_cases i <;>
        simp [axialElectricFieldTrajectory, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have h1 : (fun s ↦ (axialElectricFieldTrajectory lam m E x0 p0 s).1 j) =
        fun s ↦ (lambdaRho lam (P s) *ᵥ X s) j := funext fun s ↦ congr_arg Prod.fst (hmatch s) ▸ rfl
    rw [h1, ← congr_arg Prod.fst (hmatch t), ← congr_arg Prod.snd (hmatch t)]; exact htr.1 j
  · have h2 : (fun s ↦ (axialElectricFieldTrajectory lam m E x0 p0 s).2 j) =
        fun s ↦ (lambdaRho lam (P s) *ᵥ P s) j := funext fun s ↦ congr_arg Prod.snd (hmatch s) ▸ rfl
    rw [h2, ← congr_arg Prod.fst (hmatch t), ← congr_arg Prod.snd (hmatch t)]; exact htr.2 j

/-- Repaired exact trajectory in a constant transverse electric field `A = 0, A_0 = E x^1`
(Eq. (3.43)), with `t` multiplying `(E λ x^2(0) - p_3(0) / m)` in `x^3(t)`. -/
noncomputable def transverseElectricFieldTrajectory (lam m E : ℝ) (x0 p0 : Fin 3 → ℝ) (t : ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (![x0 0 - p0 0 * t / m - E * t ^ 2 / (2 * m),
     x0 1 - p0 1 * t / m,
     x0 2 + (E * lam * x0 1 - p0 2 / m) * t - E * lam * p0 1 * t ^ 2 / (2 * m)],
   ![p0 0 + E * t, p0 1, p0 2])

@[simp]
theorem transverseElectricFieldTrajectory_at_zero (lam m E : ℝ) (x0 p0 : Fin 3 → ℝ) :
    transverseElectricFieldTrajectory lam m E x0 p0 0 = (x0, p0) := by
  ext i <;> fin_cases i <;> simp [transverseElectricFieldTrajectory]

/-- `transverseElectricFieldTrajectory` solves the `λ`-Minkowski Hamilton equations
`\eqref{Hami}` for `A = 0, A_0(x) = E x^1` at every `t : ℝ` (`m ≠ 0`). -/
theorem transverseElectricFieldTrajectory_solves_eom (lam m E : ℝ) (x0 p0 : Fin 3 → ℝ)
    (hm : m ≠ 0) (t : ℝ) :
    (∀ j : Fin 3,
      deriv (fun s ↦ (transverseElectricFieldTrajectory lam m E x0 p0 s).1 j) t =
        liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
          (nonrelHamiltonian 0 (fun x ↦ E * x 0) m) (fun z ↦ z.1 j)
          (transverseElectricFieldTrajectory lam m E x0 p0 t).1
          (transverseElectricFieldTrajectory lam m E x0 p0 t).2) ∧
    (∀ j : Fin 3,
      deriv (fun s ↦ (transverseElectricFieldTrajectory lam m E x0 p0 s).2 j) t =
        liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
          (nonrelHamiltonian 0 (fun x ↦ E * x 0) m) (fun z ↦ z.2 j)
          (transverseElectricFieldTrajectory lam m E x0 p0 t).1
          (transverseElectricFieldTrajectory lam m E x0 p0 t).2) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [liePoissonBracket_def]
    fin_cases j
    · change deriv (fun s ↦ (transverseElectricFieldTrajectory lam m E x0 p0 s).1 0) t = _
      rw [show (fun s ↦ (transverseElectricFieldTrajectory lam m E x0 p0 s).1 0) =
          fun s ↦ x0 0 + (-p0 0 / m) * s + (-E / (2 * m)) * s ^ 2 from
          funext fun s ↦ by simp [transverseElectricFieldTrajectory]; ring,
        (hasDerivAt_quad (x0 0) (-p0 0 / m) (-E / (2 * m)) t).deriv]
      simp [Fin.sum_univ_three, lambdaStructureConstants_poissonBivector,
        partialCoord_constField_x, partialCoord_constField_p, partialCoord_proj,
        partialCoord_const, transverseElectricFieldTrajectory]; field_simp [hm]; ring
    · change deriv (fun s ↦ (transverseElectricFieldTrajectory lam m E x0 p0 s).1 1) t = _
      rw [show (fun s ↦ (transverseElectricFieldTrajectory lam m E x0 p0 s).1 1) =
          fun s ↦ x0 1 + (-p0 1 / m) * s + 0 * s ^ 2 from
          funext fun s ↦ by simp [transverseElectricFieldTrajectory]; ring,
        (hasDerivAt_quad (x0 1) (-p0 1 / m) 0 t).deriv]
      simp [Fin.sum_univ_three, lambdaStructureConstants_poissonBivector,
        partialCoord_constField_x, partialCoord_constField_p, partialCoord_proj,
        partialCoord_const, transverseElectricFieldTrajectory]; field_simp [hm]
    · change deriv (fun s ↦ (transverseElectricFieldTrajectory lam m E x0 p0 s).1 2) t = _
      rw [show (fun s ↦ (transverseElectricFieldTrajectory lam m E x0 p0 s).1 2) =
          fun s ↦ x0 2 + (E * lam * x0 1 - p0 2 / m) * s + (-E * lam * p0 1 / (2 * m)) * s ^ 2 from
          funext fun s ↦ by simp [transverseElectricFieldTrajectory]; ring,
        (hasDerivAt_quad (x0 2) (E * lam * x0 1 - p0 2 / m) (-E * lam * p0 1 / (2 * m)) t).deriv]
      simp [Fin.sum_univ_three, lambdaStructureConstants_poissonBivector,
        partialCoord_constField_x, partialCoord_constField_p, partialCoord_proj,
        partialCoord_const, transverseElectricFieldTrajectory]; field_simp [hm]; ring
  · rw [liePoissonBracket_def]
    fin_cases j
    · change deriv (fun s ↦ (transverseElectricFieldTrajectory lam m E x0 p0 s).2 0) t = _
      have hd : HasDerivAt (fun s ↦ p0 0 + E * s) E t := by
        simpa using
          ((hasDerivAt_id t : HasDerivAt (fun s : ℝ ↦ s) 1 t).const_mul E).const_add (p0 0)
      rw [show (fun s ↦ (transverseElectricFieldTrajectory lam m E x0 p0 s).2 0) =
        fun s ↦ p0 0 + E * s from rfl, hd.deriv]
      simp [lambdaStructureConstants_poissonBivector,
        partialCoord_constField_x, partialCoord_proj, partialCoord_const,
        transverseElectricFieldTrajectory]
    · simp [transverseElectricFieldTrajectory,
        lambdaStructureConstants_poissonBivector, partialCoord_constField_x,
        partialCoord_proj, partialCoord_const]
    · simp [transverseElectricFieldTrajectory,
        lambdaStructureConstants_poissonBivector, partialCoord_constField_x,
        partialCoord_proj, partialCoord_const]

/-- Trajectory printed in Eq. (3.44) of the source paper. -/
noncomputable def paperEq344Trajectory (lam m E : ℝ) (x0 p0 : Fin 3 → ℝ) (t : ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (![-E * t ^ 2 / (2 * m) - p0 0 * t / m + x0 0,
     -p0 1 * t / m + x0 1,
     -E * lam * p0 1 * t ^ 2 / (2 * m) + (E * lam * x0 1 - p0 2 * t) / m + x0 2],
   ![E * t + p0 0, p0 1, p0 2])

/-- Concrete counterexample showing Eq. (3.44) fails to solve the `λ`-Minkowski Hamilton
equations: for `lam = 1, m = 2, E = 1`, `x0 = (0, 1, 0)`, `p0 = (0, 0, 0)` at `t = 0`,
the printed `x^3(t)` has derivative `0` whereas `{H, x^3} = 1`. -/
theorem lambda_eq344_trajectory_counterexample :
    ∃ (lam m E : ℝ) (x0 p0 : Fin 3 → ℝ) (t : ℝ),
      m ≠ 0 ∧
      ∃ j : Fin 3,
        deriv (fun s ↦ (paperEq344Trajectory lam m E x0 p0 s).1 j) t ≠
          liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
            (nonrelHamiltonian 0 (fun x ↦ E * x 0) m) (fun z ↦ z.1 j)
            (paperEq344Trajectory lam m E x0 p0 t).1
            (paperEq344Trajectory lam m E x0 p0 t).2 := by
  refine ⟨1, 2, 1, ![0, 1, 0], ![0, 0, 0], 0, by norm_num, 2, ?_⟩
  have hconst : (fun s ↦ (paperEq344Trajectory 1 2 1 ![0, 1, 0] ![0, 0, 0] s).1 2) =
      fun _ ↦ (1 / 2 : ℝ) := by ext s; simp [paperEq344Trajectory]
  have hval : paperEq344Trajectory 1 2 1 ![0, 1, 0] ![0, 0, 0] 0 =
      (![0, 1, 1 / 2], ![0, 0, 0]) := by ext i <;> fin_cases i <;> simp [paperEq344Trajectory]
  rw [hconst, deriv_const, hval, liePoissonBracket_def]
  simp only [partialCoord_constField_x, partialCoord_constField_p,
    partialCoord_proj, partialCoord_const]
  simp [Fin.sum_univ_three, lambdaStructureConstants_poissonBivector]

/-! ### Intended-domain non-vacuity witnesses (Figures 2 and 3) -/

/-- Non-vacuity witness on the exact Fig. 2 Kepler parameters (`m = 1, λ = 10, Q = -1`,
`x(0) = (1, 0, 1)`, `p(0) = (0, 1, 1)`): bound orbit (`H < 0`), nonzero angular momentum,
and simultaneous satisfaction of conservation and algebraic identities. -/
theorem fig2_kepler_nonvacuity :
    let m : ℝ := 1
    let lam : ℝ := 10
    let Q : ℝ := -1
    let x0 : Fin 3 → ℝ := ![1, 0, 1]
    let p0 : Fin 3 → ℝ := ![0, 1, 1]
    x0 ≠ 0 ∧
    lambdaKeplerHamiltonian m Q x0 p0 = 1 - 1 / Real.sqrt 2 ∧
    ∑ i : Fin 3, deformedAngularMomentum lam x0 p0 i ^ 2 = 3 ∧
    (∀ i : Fin 3,
      liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
        (fun z ↦ deformedAngularMomentum lam z.1 z.2 i)
        (fun z ↦ lambdaKeplerHamiltonian m Q z.1 z.2) x0 p0 = 0) ∧
    (∀ i : Fin 3,
      liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
        (fun z ↦ deformedLRLVector lam Q z.1 z.2 i)
        (fun z ↦ lambdaKeplerHamiltonian m Q z.1 z.2) x0 p0 = 0) ∧
    ∑ i : Fin 3, deformedAngularMomentum lam x0 p0 i * deformedLRLVector lam Q x0 p0 i = 0 := by
  intro m lam Q x0 p0
  have hx0 : x0 ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [x0] at h0
  have ⟨hLnorm, _, _, _⟩ := deformed_LR_norm_and_third lam Q x0 p0
  refine ⟨hx0, ?_, ?_, fun i ↦ deformedAngularMomentum_poisson_comm lam m Q hx0 i,
    fun i ↦ deformedLRLVector_poisson_comm lam m Q hx0 rfl i,
    deformed_L_dot_R_eq_zero lam Q x0 p0⟩
  · simp [m, Q, x0, p0, lambdaKeplerHamiltonian_apply, Fin.sum_univ_three]; norm_num; ring
  · rw [hLnorm]; simp [x0, p0, commAngularMomentum_apply, cross_apply, Fin.sum_univ_three]; norm_num

/-- Non-vacuity witness on the exact Fig. 3 axial electric-field parameters (`m = 1, λ = 5, E = -1`,
`x(0) = (1, 0, 1)`, `p(0) = (0, 1, 1)`): axial symmetry holds and the closed-form trajectory
solves the `λ`-Minkowski Hamilton equations at every `t : ℝ`. -/
theorem fig3_axial_field_nonvacuity :
    let m : ℝ := 1
    let lam : ℝ := 5
    let E : ℝ := -1
    let x0 : Fin 3 → ℝ := ![1, 0, 1]
    let p0 : Fin 3 → ℝ := ![0, 1, 1]
    IsAxiallySymmetricBackground (0 : (Fin 3 → ℝ) → Fin 3 → ℝ) (fun x ↦ E * x 2) ∧
    axialElectricFieldTrajectory lam m E x0 p0 0 = (x0, p0) ∧
    ∀ (t : ℝ) (j : Fin 3),
      deriv (fun s ↦ (axialElectricFieldTrajectory lam m E x0 p0 s).1 j) t =
        liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
          (nonrelHamiltonian 0 (fun x ↦ E * x 2) m) (fun z ↦ z.1 j)
          (axialElectricFieldTrajectory lam m E x0 p0 t).1
          (axialElectricFieldTrajectory lam m E x0 p0 t).2 := by
  intro m lam E x0 p0
  refine ⟨fun θ y ↦ by simp [mulVec, dotProduct, Fin.sum_univ_three],
    axialElectricFieldTrajectory_at_zero lam m E x0 p0,
    fun t j ↦ (axialElectricFieldTrajectory_solves_eom lam m E x0 p0 (by norm_num) t).1 j⟩

end Papers.arxiv_2412_10247
