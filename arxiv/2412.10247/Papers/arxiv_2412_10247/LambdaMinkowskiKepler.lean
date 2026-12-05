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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2412_10247.MinkowskiPoisson

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 3D `λ`-Minkowski Non-Commutativity, Darboux Coordinates, and Kepler Problem

Formalization of Section 3c (`arXiv:2412.10247v1`, lines 1001–1165):

- 3D `λ`-Minkowski Lie-algebra structure constants, matrices `γ(p)`, `ρ(p)`, `ρ̄(p) = ρ(p)⁻¹`,
  first and second master equations, and gauge-invariant momenta `π_j(p, A)`.
- Darboux coordinates `X = ρ̄(p) x`, `P = ρ̄(p) p`, canonical Poisson brackets, and pullback
  invariance of the `λ`-Minkowski Poisson bracket.
- Axial symmetry invariance `H(x, p) = H(X, P)` and solution transfer from commutative
  trajectories `(X(t), P(t))` to `λ`-Minkowski trajectories `(x(t), p(t))`.
- Deformed Coulomb–Kepler problem: `L = ρ̄(p) L_{(0)}`, `R = ρ̄(p) R_{(0)}`, conservation
  `{L^i, H} = 0` and `{R^i, H} = 0`, norm and third-component invariance, `L · R = 0`, repaired
  magnitude relation `|R|^2 = Q^2 + 2 m |L|^2 H` (with counterexample to Eq. (3.38)), and the
  closed Poisson bracket algebra of `L` and `R`.

## Main declarations

- `Papers.arxiv_2412_10247.zRotationMatrix`
- `Papers.arxiv_2412_10247.zRotationMatrix_zero`
- `Papers.arxiv_2412_10247.zRotationMatrix_transpose`
- `Papers.arxiv_2412_10247.zRotationMatrix_mul`
- `Papers.arxiv_2412_10247.zRotationMatrix_mul_neg`
- `Papers.arxiv_2412_10247.zRotationMatrix_neg_mul`
- `Papers.arxiv_2412_10247.zRotationMatrix_dotProduct`
- `Papers.arxiv_2412_10247.zRotationMatrix_sum_sq`
- `Papers.arxiv_2412_10247.zRotationMatrix_crossProduct`
- `Papers.arxiv_2412_10247.lambdaStructureConstants`
- `Papers.arxiv_2412_10247.lambdaStructureConstants_poissonBivector`
- `Papers.arxiv_2412_10247.lambdaGamma`
- `Papers.arxiv_2412_10247.lambdaRho`
- `Papers.arxiv_2412_10247.lambdaRhoInv`
- `Papers.arxiv_2412_10247.lambdaRho_eq_zRotation`
- `Papers.arxiv_2412_10247.lambdaRhoInv_eq_zRotation`
- `Papers.arxiv_2412_10247.lambdaRho_mul_inv`
- `Papers.arxiv_2412_10247.lambdaRhoInv_mul`
- `Papers.arxiv_2412_10247.lambdaGamma_firstMasterEq`
- `Papers.arxiv_2412_10247.lambdaRho_secondMasterEq`
- `Papers.arxiv_2412_10247.lambdaMomentum`
- `Papers.arxiv_2412_10247.lambdaMomentum_one_zero`
- `Papers.arxiv_2412_10247.lambdaMomentum_gauge_pde`
- `Papers.arxiv_2412_10247.lambdaDarbouxX`
- `Papers.arxiv_2412_10247.lambdaDarbouxP`
- `Papers.arxiv_2412_10247.lambdaDarbouxP_two`
- `Papers.arxiv_2412_10247.lambdaDarboux_inv_x`
- `Papers.arxiv_2412_10247.lambdaDarboux_inv_p`
- `Papers.arxiv_2412_10247.lambdaDarboux_poisson_brackets`
- `Papers.arxiv_2412_10247.liePoissonBracket_eq_commPoissonBracket_comp`
- `Papers.arxiv_2412_10247.IsAxiallySymmetricBackground`
- `Papers.arxiv_2412_10247.nonrelHamiltonian`
- `Papers.arxiv_2412_10247.lambda_axial_hamiltonian_eq`
- `Papers.arxiv_2412_10247.lambda_axial_solution_transfer`
- `Papers.arxiv_2412_10247.lambdaKeplerHamiltonian`
- `Papers.arxiv_2412_10247.commAngularMomentum`
- `Papers.arxiv_2412_10247.commLRLVector`
- `Papers.arxiv_2412_10247.deformedAngularMomentum`
- `Papers.arxiv_2412_10247.deformedLRLVector`
- `Papers.arxiv_2412_10247.deformedAngularMomentum_eq_comm_darboux`
- `Papers.arxiv_2412_10247.deformedLRLVector_eq_comm_darboux`
- `Papers.arxiv_2412_10247.deformed_LR_norm_and_third`
- `Papers.arxiv_2412_10247.deformedAngularMomentum_poisson_comm`
- `Papers.arxiv_2412_10247.deformedLRLVector_poisson_comm`
- `Papers.arxiv_2412_10247.deformed_L_dot_R_eq_zero`
- `Papers.arxiv_2412_10247.deformed_R_norm_sq`
- `Papers.arxiv_2412_10247.lambda_eq338_mass_sq_counterexample`
- `Papers.arxiv_2412_10247.deformed_LR_poisson_algebra`
- `Papers.arxiv_2412_10247.deformed_RR_poisson_unit_mass`

## Source correspondence

- `MQ_01d++.tex`:
  - Eq. (3.26) (line 1004): 3D `λ`-Minkowski Lie-algebra structure constants.
  - Eqs. `\eqref{gammarholambda}`–`\eqref{pilambda}` (lines 1011–1025): matrices `γ(p)`, `ρ(p)`,
    first and second master equations, and gauge-invariant momenta `π_j(p, A)`.
  - Eqs. (3.31)–`\eqref{commutatorsDar}` (lines 1068–1086): Darboux coordinates `X = ρ̄(p) x`,
    `P = ρ̄(p) p`, and canonical Poisson brackets.
  - Eqs. `\eqref{axisymm}`–`\eqref{NCsols}` (lines 1091–1128): axial symmetry invariance and
    solution transfer theorem.
  - Eqs. `\eqref{HamCoul}`–(3.39) (lines 1134–1162): deformed Coulomb–Kepler Hamiltonian,
    conserved `L` and `R`, norm and third-component invariance, `L · R = 0`, repaired
    `|R|^2 = Q^2 + 2 m |L|^2 H`, and the `L`/`R` Poisson bracket algebra.

## Formalization Notes

- Eqs. (3.35)–(3.39) (`arXiv:2412.10247v1`, lines 1152–1162) write `{R^i, H} = 0`,
  `|R|^2 = Q^2 m^2 + 2 m |L|^2 H`, and `{R^i, R^j} = -2 m H ε^{ijk} L^k`, which correspond to
  `R_{(0)} = p × L_{(0)} + m Q x / |x|` rather than Eq. (3.36)
  (`R_{(0)} = p × L_{(0)} + Q x / |x|`). Under Eq. (3.36), `{R^i, H} = 0` holds at `m = 1`,
  `|R|^2 = Q^2 + 2 m |L|^2 H - 2 (m - 1) (Q / |x|) |L|^2`, and
  `{R^i, R^j} = (-2 m H + 2 (m - 1) Q / |x|) ε^{ijk} L^k` (all agreeing with Eqs. (3.35)–(3.39)
  at `m = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2412_10247

open Matrix

/-! ### Partial-derivative and 3D `z`-axis rotation helpers -/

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

private theorem partialCoord_comp_proj {n : ℕ} [DecidableEq (Fin n)] (σ k : Fin n)
    {g : ℝ → ℝ} {g' : ℝ} {p : Fin n → ℝ} (hg : HasDerivAt g g' (p k)) :
    partialCoord σ (fun q : Fin n → ℝ ↦ g (q k)) p = if k = σ then g' else 0 := by
  let projK : (Fin n → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
  have hcomp : HasFDerivAt (fun q : Fin n → ℝ ↦ g (q k))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) g').comp projK) p :=
    HasFDerivAt.comp p (hasDerivAt_iff_hasFDerivAt.mp hg) projK.hasFDerivAt
  rw [partialCoord_def, hcomp.fderiv]; simp [projK, Pi.single_apply]

private theorem partialCoord_sum_fin3 (μ : Fin 3) (f : Fin 3 → (Fin 3 → ℝ) → ℝ) (v : Fin 3 → ℝ)
    (hf : ∀ k : Fin 3, DifferentiableAt ℝ (f k) v) :
    partialCoord μ (fun u ↦ ∑ k : Fin 3, f k u) v = ∑ k : Fin 3, partialCoord μ (f k) v := by
  have heq : (fun u ↦ ∑ k : Fin 3, f k u) = ∑ k : Fin 3, f k := by ext u; simp
  rw [partialCoord_def, heq, fderiv_sum (fun k _ ↦ hf k)]; simp [partialCoord_def]

private theorem partialCoord_linear_fin3 (μ : Fin 3) (w v : Fin 3 → ℝ) :
    partialCoord μ (fun u : Fin 3 → ℝ ↦ ∑ k : Fin 3, w k * u k) v = w μ := by
  rw [partialCoord_sum_fin3 μ (fun k u ↦ w k * u k) v fun k ↦ (diffAt_coord k v).const_mul (w k),
    Finset.sum_eq_single μ]
  · rw [pc_smul μ (w μ) (diffAt_coord μ v), partialCoord_proj]; simp
  · intro k _ hk; rw [pc_smul μ (w k) (diffAt_coord k v), partialCoord_proj]; simp [hk]
  · intro hμ; exact False.elim (hμ (Finset.mem_univ μ))

private theorem partialCoord_sum_sq (μ : Fin 3) (v : Fin 3 → ℝ) :
    partialCoord μ (fun u : Fin 3 → ℝ ↦ ∑ k : Fin 3, u k ^ 2) v = 2 * v μ := by
  rw [partialCoord_sum_fin3 μ (fun k u ↦ u k ^ 2) v (fun k ↦ (diffAt_coord k v).pow 2),
    Finset.sum_eq_single μ]
  · simp only [sq]
    rw [pc_mul μ (diffAt_coord μ v) (diffAt_coord μ v), partialCoord_proj]; simp; ring
  · intro k _ hk; simp only [sq]
    rw [pc_mul μ (diffAt_coord k v) (diffAt_coord k v), partialCoord_proj]; simp [hk]
  · intro hμ; exact False.elim (hμ (Finset.mem_univ μ))

private theorem fderiv_prod_apply_fin3 (L : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ)
    (u v : Fin 3 → ℝ) :
    L (u, v) = (∑ i : Fin 3, u i * L (Pi.single i 1, 0)) +
      (∑ i : Fin 3, v i * L (0, Pi.single i 1)) := by
  have huv : (u, v) = (∑ i : Fin 3, u i • (Pi.single i (1 : ℝ), (0 : Fin 3 → ℝ))) +
      (∑ i : Fin 3, v i • ((0 : Fin 3 → ℝ), Pi.single i (1 : ℝ))) := by
    ext i <;> fin_cases i <;> simp [Fin.sum_univ_three]
  conv_lhs => rw [huv]; simp only [map_add, map_sum, map_smul, smul_eq_mul]

private theorem partialCoord_fst_eq {F : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ}
    {x p : Fin 3 → ℝ} (hF : DifferentiableAt ℝ F (x, p)) (i : Fin 3) :
    partialCoord i (fun u ↦ F (u, p)) x = fderiv ℝ F (x, p) (Pi.single i 1, 0) := by
  have h1 : HasFDerivAt (fun u : Fin 3 → ℝ ↦ (u, p))
      ((ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).prod 0) x := by
    simpa using (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
  have hcomp := hF.hasFDerivAt.comp x h1
  rw [partialCoord_def, show (fun u ↦ F (u, p)) = F ∘ fun u ↦ (u, p) from rfl, hcomp.fderiv]; simp

private theorem partialCoord_snd_eq {F : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ}
    {x p : Fin 3 → ℝ} (hF : DifferentiableAt ℝ F (x, p)) (i : Fin 3) :
    partialCoord i (fun w ↦ F (x, w)) p = fderiv ℝ F (x, p) (0, Pi.single i 1) := by
  have h1 : HasFDerivAt (fun w : Fin 3 → ℝ ↦ (x, w))
      ((0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).prod (ContinuousLinearMap.id ℝ (Fin 3 → ℝ))) p := by
    simpa using (hasFDerivAt_const x p).prodMk (hasFDerivAt_id p)
  have hcomp := hF.hasFDerivAt.comp p h1
  rw [partialCoord_def, show (fun w ↦ F (x, w)) = F ∘ Prod.mk x from rfl, hcomp.fderiv]; simp

private theorem hasDerivAt_quad (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + b * s + c * s ^ 2) (b + 2 * c * t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a + b * s) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have h2 : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (2 * c * t) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert hp.const_mul c using 1; ring
  exact h1.add h2

/-- Rotation matrix by angle `θ` about the third (`x^3`) axis. -/
noncomputable def zRotationMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

theorem zRotationMatrix_def (θ : ℝ) :
    zRotationMatrix θ =
      !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] := rfl

@[simp]
theorem zRotationMatrix_apply (θ : ℝ) (i j : Fin 3) :
    zRotationMatrix θ i j =
      !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] i j := rfl

private theorem zRotationMatrix_mulVec (θ : ℝ) (v : Fin 3 → ℝ) :
    zRotationMatrix θ *ᵥ v =
      ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1, v 2] := by
  ext i; fin_cases i <;>
    simp [zRotationMatrix, mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

@[simp]
theorem zRotationMatrix_zero : zRotationMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zRotationMatrix]

theorem zRotationMatrix_transpose (θ : ℝ) :
    (zRotationMatrix θ).transpose = zRotationMatrix (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zRotationMatrix]

theorem zRotationMatrix_mul (θ₁ θ₂ : ℝ) :
    zRotationMatrix θ₁ * zRotationMatrix θ₂ = zRotationMatrix (θ₁ + θ₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [zRotationMatrix, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;>
    ring

theorem zRotationMatrix_mul_neg (θ : ℝ) : zRotationMatrix θ * zRotationMatrix (-θ) = 1 := by
  rw [zRotationMatrix_mul, add_neg_cancel, zRotationMatrix_zero]

theorem zRotationMatrix_neg_mul (θ : ℝ) : zRotationMatrix (-θ) * zRotationMatrix θ = 1 := by
  rw [zRotationMatrix_mul, neg_add_cancel, zRotationMatrix_zero]

theorem zRotationMatrix_dotProduct (θ : ℝ) (u v : Fin 3 → ℝ) :
    ∑ i : Fin 3, (zRotationMatrix θ *ᵥ u) i * (zRotationMatrix θ *ᵥ v) i =
      ∑ i : Fin 3, u i * v i := by
  rw [zRotationMatrix_mulVec, zRotationMatrix_mulVec]; simp [Fin.sum_univ_three]
  linear_combination (u 0 * v 0 + u 1 * v 1) * Real.cos_sq_add_sin_sq θ

theorem zRotationMatrix_sum_sq (θ : ℝ) (v : Fin 3 → ℝ) :
    ∑ i : Fin 3, (zRotationMatrix θ *ᵥ v) i ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
  simpa only [sq] using zRotationMatrix_dotProduct θ v v

theorem zRotationMatrix_crossProduct (θ : ℝ) (u v : Fin 3 → ℝ) :
    crossProduct (zRotationMatrix θ *ᵥ u) (zRotationMatrix θ *ᵥ v) =
      zRotationMatrix θ *ᵥ crossProduct u v := by
  rw [zRotationMatrix_mulVec, zRotationMatrix_mulVec, zRotationMatrix_mulVec]
  ext i; fin_cases i <;> simp [cross_apply]
  · ring
  · ring
  · linear_combination (u 0 * v 1 - u 1 * v 0) * Real.cos_sq_add_sin_sq θ

/-! ### 3D `λ`-Minkowski structure constants, master equations, and gauge-invariant momenta -/

/-- Lie-algebra structure constants for 3D `λ`-Minkowski non-commutativity (Eq. (3.26)):
`{x^3, x^1} = -λ x^2` and `{x^3, x^2} = λ x^1`. -/
def lambdaStructureConstants (lam : ℝ) : LieStructureConstants 3 where
  c i j k :=
    if i = 2 ∧ j = 0 ∧ k = 1 then -lam else if i = 0 ∧ j = 2 ∧ k = 1 then lam
    else if i = 2 ∧ j = 1 ∧ k = 0 then lam else if i = 1 ∧ j = 2 ∧ k = 0 then -lam else 0
  antisymm i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  jacobi i j r l := by
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases l <;> simp [Fin.sum_univ_three]

theorem lambdaStructureConstants_poissonBivector (lam : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    (lambdaStructureConstants lam).poissonBivector x i j =
      !![0, 0, lam * x 1; 0, 0, -lam * x 0; -lam * x 1, lam * x 0, 0] i j := by
  rw [LieStructureConstants.poissonBivector_def]
  fin_cases i <;> fin_cases j <;>
    simp [lambdaStructureConstants]

/-- Momentum-dependent matrix `γ^i_j(p)` (Eq. `\eqref{gammarholambda}`). -/
def lambdaGamma (lam : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; -lam * p 1, lam * p 0, 1]

theorem lambdaGamma_def (lam : ℝ) (p : Fin 3 → ℝ) :
    lambdaGamma lam p = !![1, 0, 0; 0, 1, 0; -lam * p 1, lam * p 0, 1] := rfl

@[simp]
theorem lambdaGamma_apply (lam : ℝ) (p : Fin 3 → ℝ) (i j : Fin 3) :
    lambdaGamma lam p i j = !![1, 0, 0; 0, 1, 0; -lam * p 1, lam * p 0, 1] i j := rfl

/-- Momentum-dependent rotation matrix `ρ(p)` (Eq. `\eqref{gammarholambda}`). -/
noncomputable def lambdaRho (lam : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos (p 2 * lam), -Real.sin (p 2 * lam), 0;
     Real.sin (p 2 * lam), Real.cos (p 2 * lam), 0; 0, 0, 1]

/-- Inverse matrix `ρ̄(p) = ρ(p)⁻¹` (Eq. (3.32)). -/
noncomputable def lambdaRhoInv (lam : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos (p 2 * lam), Real.sin (p 2 * lam), 0;
     -Real.sin (p 2 * lam), Real.cos (p 2 * lam), 0; 0, 0, 1]

theorem lambdaRho_eq_zRotation (lam : ℝ) (p : Fin 3 → ℝ) :
    lambdaRho lam p = zRotationMatrix (p 2 * lam) := rfl

theorem lambdaRhoInv_eq_zRotation (lam : ℝ) (p : Fin 3 → ℝ) :
    lambdaRhoInv lam p = zRotationMatrix (-(p 2 * lam)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lambdaRhoInv, zRotationMatrix]

theorem lambdaRho_mul_inv (lam : ℝ) (p : Fin 3 → ℝ) :
    lambdaRho lam p * lambdaRhoInv lam p = 1 := by
  rw [lambdaRho_eq_zRotation, lambdaRhoInv_eq_zRotation, zRotationMatrix_mul_neg]

theorem lambdaRhoInv_mul (lam : ℝ) (p : Fin 3 → ℝ) :
    lambdaRhoInv lam p * lambdaRho lam p = 1 := by
  rw [lambdaRho_eq_zRotation, lambdaRhoInv_eq_zRotation, zRotationMatrix_neg_mul]

private theorem lambdaRhoInv_apply_eq (lam : ℝ) (p : Fin 3 → ℝ) (j k : Fin 3) :
    lambdaRhoInv lam p j k = lambdaRho lam p k j := by
  fin_cases j <;> fin_cases k <;> simp [lambdaRhoInv, lambdaRho]

private theorem partialCoord_lambdaGamma (lam : ℝ) (μ ν σ : Fin 3) (p : Fin 3 → ℝ) :
    partialCoord μ (fun q ↦ lambdaGamma lam q ν σ) p =
      if ν = 2 ∧ σ = 0 ∧ μ = 1 then -lam else if ν = 2 ∧ σ = 1 ∧ μ = 0 then lam else 0 := by
  have h0 : HasDerivAt (fun t : ℝ ↦ lam * t) lam (p 0) := by
    simpa using (hasDerivAt_id (p 0)).const_mul lam
  have h1 : HasDerivAt (fun t : ℝ ↦ -(lam * t)) (-lam) (p 1) := by
    have hd : HasDerivAt (-fun y : ℝ ↦ lam * y) (-lam) (p 1) := by
      simpa using ((hasDerivAt_id (p 1)).const_mul lam).neg
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  fin_cases ν <;> fin_cases σ <;> fin_cases μ <;>
    simp [lambdaGamma, partialCoord_comp_proj _ _ h0, partialCoord_comp_proj _ _ h1]

private theorem partialCoord_lambdaRho (lam : ℝ) (σ μ α : Fin 3) (p : Fin 3 → ℝ) :
    partialCoord σ (fun q ↦ lambdaRho lam q μ α) p =
      if σ ≠ 2 then 0
      else !![-Real.sin (p 2 * lam) * lam, -Real.cos (p 2 * lam) * lam, 0;
              Real.cos (p 2 * lam) * lam, -Real.sin (p 2 * lam) * lam, 0; 0, 0, 0] μ α := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t * lam) lam (p 2) := by
    simpa using (hasDerivAt_id (p 2)).mul_const lam
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t * lam)) (-Real.sin (p 2 * lam) * lam) (p 2) := by
    simpa only [Function.comp_def] using
      HasDerivAt.comp (p 2) (Real.hasDerivAt_cos (p 2 * lam)) hlin
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t * lam)) (Real.cos (p 2 * lam) * lam) (p 2) := by
    simpa only [Function.comp_def] using
      HasDerivAt.comp (p 2) (Real.hasDerivAt_sin (p 2 * lam)) hlin
  have hnsin : HasDerivAt (fun t : ℝ ↦ -Real.sin (t * lam))
      (-(Real.cos (p 2 * lam) * lam)) (p 2) := hsin.neg
  fin_cases σ <;> fin_cases μ <;> fin_cases α <;>
    simp [lambdaRho, partialCoord_comp_proj _ _ hcos, partialCoord_comp_proj _ _ hsin,
      partialCoord_comp_proj _ _ hnsin]

private theorem partialCoord_lambdaRhoInv (lam : ℝ) (σ j k : Fin 3) (p : Fin 3 → ℝ) :
    partialCoord σ (fun q ↦ lambdaRhoInv lam q j k) p =
      partialCoord σ (fun q ↦ lambdaRho lam q k j) p := by
  simp only [lambdaRhoInv_apply_eq]

/-- `lambdaGamma` solves the first master equation `\eqref{firstmaster}`. -/
theorem lambdaGamma_firstMasterEq (lam : ℝ) :
    SatisfiesFirstMasterEq (lambdaStructureConstants lam) (lambdaGamma lam) := by
  intro p ν ξ l
  simp only [Fin.sum_univ_three, partialCoord_lambdaGamma]
  fin_cases ν <;> fin_cases ξ <;> fin_cases l <;>
    simp [lambdaGamma, lambdaStructureConstants]

/-- `lambdaRho` solves the second master equation `\eqref{secondmaster}`. -/
theorem lambdaRho_secondMasterEq (lam : ℝ) (p : Fin 3 → ℝ) (ν μ α : Fin 3) :
    (∑ σ : Fin 3,
      (lambdaGamma lam p ν σ * partialCoord σ (fun q ↦ lambdaRho lam q μ α) p +
       lambdaRho lam p σ α * partialCoord μ (fun q ↦ lambdaGamma lam q ν σ) p)) = 0 := by
  simp only [Fin.sum_univ_three, partialCoord_lambdaRho, partialCoord_lambdaGamma]
  fin_cases ν <;> fin_cases μ <;> fin_cases α <;>
    simp [lambdaGamma, lambdaRho]

/-- One-parameter family of gauge-invariant momenta `π_j(p, A)` (Eq. `\eqref{pilambda}`). -/
noncomputable def lambdaMomentum (lam ω : ℝ) (p A : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (ω • lambdaRhoInv lam A + (1 - ω) • lambdaRhoInv lam p) *ᵥ (p - A)

@[simp]
theorem lambdaMomentum_one_zero (lam : ℝ) (p : Fin 3 → ℝ) :
    lambdaMomentum lam 1 p 0 = p := by
  simp [lambdaMomentum, lambdaRhoInv_eq_zRotation]

private theorem differentiableAt_lambdaRho (lam : ℝ) (i j : Fin 3) (p : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ lambdaRho lam q i j) p := by
  have hp2 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ q 2 * lam) p :=
    (diffAt_coord 2 p).mul_const lam
  fin_cases i <;> fin_cases j <;> simp only [lambdaRho]
  · exact Real.differentiable_cos.differentiableAt.comp p hp2
  · exact (Real.differentiable_sin.differentiableAt.comp p hp2).neg
  · exact differentiableAt_const _
  · exact Real.differentiable_sin.differentiableAt.comp p hp2
  · exact Real.differentiable_cos.differentiableAt.comp p hp2
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact differentiableAt_const _

private theorem differentiableAt_lambdaRhoInv (lam : ℝ) (j k : Fin 3) (p : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ lambdaRhoInv lam q j k) p := by
  simpa only [lambdaRhoInv_apply_eq] using differentiableAt_lambdaRho lam k j p

/-- `lambdaMomentum lam ω` solves the gauge-invariance PDE `\eqref{mepi1}` for all `ω ∈ ℝ`. -/
theorem lambdaMomentum_gauge_pde (lam ω : ℝ) (p A : Fin 3 → ℝ) (ν j : Fin 3) :
    (∑ σ : Fin 3,
      lambdaGamma lam A ν σ * partialCoord σ (fun B ↦ lambdaMomentum lam ω p B j) A) +
    (∑ σ : Fin 3,
      lambdaGamma lam p ν σ * partialCoord σ (fun q ↦ lambdaMomentum lam ω q A j) p) = 0 := by
  have hB_deriv : ∀ σ : Fin 3,
      partialCoord σ (fun B ↦ lambdaMomentum lam ω p B j) A =
        ∑ k : Fin 3, (ω * partialCoord σ (fun B ↦ lambdaRhoInv lam B j k) A * (p k - A k) -
          (ω * lambdaRhoInv lam A j k + (1 - ω) * lambdaRhoInv lam p j k) *
            (if k = σ then 1 else 0)) := fun σ ↦ by
    have hfun : (fun B ↦ lambdaMomentum lam ω p B j) = fun B ↦ ∑ k : Fin 3,
        (ω * lambdaRhoInv lam B j k + (1 - ω) * lambdaRhoInv lam p j k) * (p k - B k) := by
      ext B; simp [lambdaMomentum, mulVec, dotProduct]
    rw [hfun, partialCoord_sum_fin3 σ _ A fun k ↦
      (((differentiableAt_lambdaRhoInv lam j k A).const_mul ω).fun_add
        (differentiableAt_const _)).fun_mul ((differentiableAt_const _).fun_sub (diffAt_coord k A))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hf1 := (differentiableAt_lambdaRhoInv lam j k A).const_mul ω
    rw [pc_mul σ (hf1.fun_add (differentiableAt_const _))
        ((differentiableAt_const _).fun_sub (diffAt_coord k A)),
      pc_add σ hf1 (differentiableAt_const _),
      pc_smul σ ω (differentiableAt_lambdaRhoInv lam j k A),
      partialCoord_const, add_zero, pc_sub σ (differentiableAt_const _) (diffAt_coord k A),
      partialCoord_const, partialCoord_proj, zero_sub]; ring
  have hp_deriv : ∀ σ : Fin 3,
      partialCoord σ (fun q ↦ lambdaMomentum lam ω q A j) p =
        ∑ k : Fin 3, ((1 - ω) * partialCoord σ (fun q ↦ lambdaRhoInv lam q j k) p * (p k - A k) +
          (ω * lambdaRhoInv lam A j k + (1 - ω) * lambdaRhoInv lam p j k) *
            (if k = σ then 1 else 0)) := fun σ ↦ by
    have hfun : (fun q ↦ lambdaMomentum lam ω q A j) = fun q ↦ ∑ k : Fin 3,
        (ω * lambdaRhoInv lam A j k + (1 - ω) * lambdaRhoInv lam q j k) * (q k - A k) := by
      ext q; simp [lambdaMomentum, mulVec, dotProduct]
    rw [hfun, partialCoord_sum_fin3 σ _ p fun k ↦
      ((differentiableAt_const _).fun_add
        ((differentiableAt_lambdaRhoInv lam j k p).const_mul (1 - ω))).fun_mul
        ((diffAt_coord k p).fun_sub (differentiableAt_const _))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hf2 := (differentiableAt_lambdaRhoInv lam j k p).const_mul (1 - ω)
    rw [pc_mul σ ((differentiableAt_const _).fun_add hf2)
        ((diffAt_coord k p).fun_sub (differentiableAt_const _)),
      pc_add σ (differentiableAt_const _) hf2, partialCoord_const, zero_add,
      pc_smul σ (1 - ω) (differentiableAt_lambdaRhoInv lam j k p),
      pc_sub σ (diffAt_coord k p) (differentiableAt_const _), partialCoord_proj,
      partialCoord_const]; ring
  simp only [hB_deriv, hp_deriv, Fin.sum_univ_three, partialCoord_lambdaRhoInv,
    partialCoord_lambdaRho]
  fin_cases ν <;> fin_cases j <;>
    simp [lambdaGamma, lambdaRhoInv] <;> ring

/-! ### Darboux coordinates and canonical Poisson bracket relations -/

/-- Darboux position coordinates `X = ρ̄(p) x` (Eq. (3.31)). -/
noncomputable def lambdaDarbouxX (lam : ℝ) (x p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  lambdaRhoInv lam p *ᵥ x

/-- Darboux momentum coordinates `P = ρ̄(p) p` (Eq. (3.31)). -/
noncomputable def lambdaDarbouxP (lam : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  lambdaRhoInv lam p *ᵥ p

@[simp]
theorem lambdaDarbouxP_two (lam : ℝ) (p : Fin 3 → ℝ) : lambdaDarbouxP lam p 2 = p 2 := by
  simp [lambdaDarbouxP, lambdaRhoInv, mulVec, dotProduct, Fin.sum_univ_three]

theorem lambdaDarboux_inv_x (lam : ℝ) (x p : Fin 3 → ℝ) :
    lambdaRho lam (lambdaDarbouxP lam p) *ᵥ lambdaDarbouxX lam x p = x := by
  have hrho : lambdaRho lam (lambdaDarbouxP lam p) = lambdaRho lam p := by simp [lambdaRho]
  rw [hrho, lambdaDarbouxX, mulVec_mulVec, lambdaRho_mul_inv, one_mulVec]

theorem lambdaDarboux_inv_p (lam : ℝ) (p : Fin 3 → ℝ) :
    lambdaRho lam (lambdaDarbouxP lam p) *ᵥ lambdaDarbouxP lam p = p := by
  have hrho : lambdaRho lam (lambdaDarbouxP lam p) = lambdaRho lam p := by simp [lambdaRho]
  rw [hrho, lambdaDarbouxP, mulVec_mulVec, lambdaRho_mul_inv, one_mulVec]

private theorem partialCoord_mat_mulVec_const (M : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (a i : Fin 3) (v p : Fin 3 → ℝ)
    (hM : ∀ k : Fin 3, DifferentiableAt ℝ (fun q ↦ M q i k) p) :
    partialCoord a (fun q ↦ (M q *ᵥ v) i) p =
      ∑ k : Fin 3, partialCoord a (fun q ↦ M q i k) p * v k := by
  have hfun : (fun q ↦ (M q *ᵥ v) i) = fun q ↦ ∑ k : Fin 3, M q i k * v k := by
    ext q; simp [mulVec, dotProduct]
  rw [hfun, partialCoord_sum_fin3 a _ p fun k ↦ (hM k).mul_const (v k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pc_mul a (hM k) (differentiableAt_const _), partialCoord_const]; ring

private theorem partialCoord_mat_mulVec_id (M : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (a i : Fin 3) (p : Fin 3 → ℝ)
    (hM : ∀ k : Fin 3, DifferentiableAt ℝ (fun q ↦ M q i k) p) :
    partialCoord a (fun q ↦ (M q *ᵥ q) i) p =
      ∑ k : Fin 3, (partialCoord a (fun q ↦ M q i k) p * p k +
        M p i k * (if k = a then 1 else 0)) := by
  have hfun : (fun q ↦ (M q *ᵥ q) i) = fun q ↦ ∑ k : Fin 3, M q i k * q k := by
    ext q; simp [mulVec, dotProduct]
  rw [hfun, partialCoord_sum_fin3 a _ p fun k ↦ (hM k).fun_mul (diffAt_coord k p)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pc_mul a (hM k) (diffAt_coord k p), partialCoord_proj]

private theorem mat3_apply (a b c d e f g h k : ℝ) (i j : Fin 3) :
    !![a, b, c; d, e, f; g, h, k] i j =
      if i = 0 then (if j = 0 then a else if j = 1 then b else c)
      else if i = 1 then (if j = 0 then d else if j = 1 then e else f)
      else (if j = 0 then g else if j = 1 then h else k) := by
  fin_cases i <;> fin_cases j <;> simp

/-- `X` and `P` form Darboux coordinates on the `λ`-Minkowski phase space
(Eq. `\eqref{commutatorsDar}`). -/
theorem lambdaDarboux_poisson_brackets (lam : ℝ) (x p : Fin 3 → ℝ) :
    (∀ j k : Fin 3,
      liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
        (fun z ↦ lambdaDarbouxX lam z.1 z.2 j)
        (fun z ↦ lambdaDarbouxX lam z.1 z.2 k) x p = 0) ∧
    (∀ j k : Fin 3,
      liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
        (fun z ↦ lambdaDarbouxX lam z.1 z.2 j)
        (fun z ↦ lambdaDarbouxP lam z.2 k) x p = if j = k then 1 else 0) ∧
    (∀ j k : Fin 3,
      liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
        (fun z ↦ lambdaDarbouxP lam z.2 j)
        (fun z ↦ lambdaDarbouxP lam z.2 k) x p = 0) := by
  have hXx : ∀ a j : Fin 3,
      partialCoord a (fun y ↦ lambdaDarbouxX lam y p j) x = lambdaRhoInv lam p j a := fun a j ↦ by
    simpa [lambdaDarbouxX, mulVec, dotProduct] using
      partialCoord_linear_fin3 a (lambdaRhoInv lam p j) x
  have hXp : ∀ a j : Fin 3, partialCoord a (fun q ↦ lambdaDarbouxX lam x q j) p =
      ∑ k : Fin 3, partialCoord a (fun q ↦ lambdaRhoInv lam q j k) p * x k := fun a j ↦
    partialCoord_mat_mulVec_const (lambdaRhoInv lam) a j x p
      (fun k ↦ differentiableAt_lambdaRhoInv lam j k p)
  have hPp : ∀ a j : Fin 3, partialCoord a (fun q ↦ lambdaDarbouxP lam q j) p =
      ∑ k : Fin 3, (partialCoord a (fun q ↦ lambdaRhoInv lam q j k) p * p k +
        lambdaRhoInv lam p j k * (if k = a then 1 else 0)) := fun a j ↦
    partialCoord_mat_mulVec_id (lambdaRhoInv lam) a j p
      (fun k ↦ differentiableAt_lambdaRhoInv lam j k p)
  refine ⟨?_, ?_, ?_⟩
  · intro j k
    rw [liePoissonBracket_def]
    simp only [Fin.sum_univ_three, lambdaStructureConstants_poissonBivector, lambdaGamma,
      hXx, hXp, partialCoord_lambdaRhoInv, partialCoord_lambdaRho]
    fin_cases j <;> fin_cases k <;> simp [lambdaRhoInv] <;> ring
  · intro j k
    rw [liePoissonBracket_def]
    simp only [Fin.sum_univ_three, lambdaStructureConstants_poissonBivector, lambdaGamma,
      hXx, hXp, hPp, partialCoord_lambdaRhoInv, partialCoord_lambdaRho, partialCoord_const]
    have h0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
    have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
    have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
    fin_cases j <;> fin_cases k <;>
      simp only [h0, h1, h2, lambdaRhoInv, mat3_apply, Fin.isValue, ne_eq, Fin.reduceEq,
        not_false_eq_true, not_true_eq_false, ↓reduceIte,
        neg_mul, zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one] <;>
      linarith [Real.cos_sq_add_sin_sq (p 2 * lam)]
  · intro j k
    rw [liePoissonBracket_def]
    simp [partialCoord_const]

private theorem differentiableAt_lambdaPhi (lam : ℝ) (w : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (lambdaRho lam z.2 *ᵥ z.1, lambdaRho lam z.2 *ᵥ z.2)) w := by
  refine DifferentiableAt.prodMk (differentiableAt_pi.mpr fun i ↦ ?_)
    (differentiableAt_pi.mpr fun i ↦ ?_)
  · simp only [mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun k _ ↦
      ((differentiableAt_lambdaRho lam i k w.2).comp w differentiableAt_snd).fun_mul
        ((differentiableAt_pi.mp differentiableAt_fst) k)
  · simp only [mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun k _ ↦
      ((differentiableAt_lambdaRho lam i k w.2).comp w differentiableAt_snd).fun_mul
        ((differentiableAt_pi.mp differentiableAt_snd) k)

/-- Pullback invariance: pulling back any two differentiable phase-space functions along
`(X, P) ↦ (ρ(P) X, ρ(P) P)` equates the `λ`-Minkowski Poisson bracket at
`(ρ(P) X, ρ(P) P)` with the commutative Poisson bracket at `(X, P)`. -/
theorem liePoissonBracket_eq_commPoissonBracket_comp (lam : ℝ)
    {F G : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ} {X P : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F (lambdaRho lam P *ᵥ X, lambdaRho lam P *ᵥ P))
    (hG : DifferentiableAt ℝ G (lambdaRho lam P *ᵥ X, lambdaRho lam P *ᵥ P)) :
    liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam) F G
        (lambdaRho lam P *ᵥ X) (lambdaRho lam P *ᵥ P) =
      commPoissonBracket
        (fun z ↦ F (lambdaRho lam z.2 *ᵥ z.1, lambdaRho lam z.2 *ᵥ z.2))
        (fun z ↦ G (lambdaRho lam z.2 *ᵥ z.1, lambdaRho lam z.2 *ᵥ z.2)) X P := by
  let Φ : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    fun z ↦ (lambdaRho lam z.2 *ᵥ z.1, lambdaRho lam z.2 *ᵥ z.2)
  have hΦ := differentiableAt_lambdaPhi lam (X, P)
  have hΦ1 : ∀ k : Fin 3, DifferentiableAt ℝ (fun z ↦ (Φ z).1 k) (X, P) :=
    fun k ↦ (differentiableAt_pi.mp (differentiableAt_fst.comp (X, P) hΦ)) k
  have hΦ2 : ∀ k : Fin 3, DifferentiableAt ℝ (fun z ↦ (Φ z).2 k) (X, P) :=
    fun k ↦ (differentiableAt_pi.mp (differentiableAt_snd.comp (X, P) hΦ)) k
  have hΦ_fderiv : fderiv ℝ Φ (X, P) =
      (fderiv ℝ (fun z ↦ (Φ z).1) (X, P)).prod (fderiv ℝ (fun z ↦ (Φ z).2) (X, P)) :=
    ((differentiableAt_pi.mpr hΦ1).hasFDerivAt.prodMk
      (differentiableAt_pi.mpr hΦ2).hasFDerivAt).fderiv
  have hρX_p : ∀ a i : Fin 3, partialCoord a (fun q ↦ (lambdaRho lam q *ᵥ X) i) P =
      ∑ k : Fin 3, partialCoord a (fun q ↦ lambdaRho lam q i k) P * X k := fun a i ↦
    partialCoord_mat_mulVec_const (lambdaRho lam) a i X P
      (fun k ↦ differentiableAt_lambdaRho lam i k P)
  have hρP_p : ∀ a i : Fin 3, partialCoord a (fun q ↦ (lambdaRho lam q *ᵥ q) i) P =
      ∑ k : Fin 3, (partialCoord a (fun q ↦ lambdaRho lam q i k) P * P k +
        lambdaRho lam P i k * (if k = a then 1 else 0)) := fun a i ↦
    partialCoord_mat_mulVec_id (lambdaRho lam) a i P
      (fun k ↦ differentiableAt_lambdaRho lam i k P)
  have hJ_x : ∀ a : Fin 3, fderiv ℝ Φ (X, P) (Pi.single a 1, 0) =
      (fun i ↦ lambdaRho lam P i a, 0) := fun a ↦ by
    rw [hΦ_fderiv, ContinuousLinearMap.prod_apply]; ext i <;> dsimp only
    · rw [fderiv_pi hΦ1, ContinuousLinearMap.pi_apply, ← partialCoord_fst_eq (hΦ1 i) a]
      simpa [Φ, mulVec, dotProduct] using partialCoord_linear_fin3 a (lambdaRho lam P i) X
    · rw [fderiv_pi hΦ2, ContinuousLinearMap.pi_apply, ← partialCoord_fst_eq (hΦ2 i) a]
      exact partialCoord_const a ((lambdaRho lam P *ᵥ P) i) X
  have hJ_p : ∀ a : Fin 3, fderiv ℝ Φ (X, P) (0, Pi.single a 1) =
      (fun i ↦ partialCoord a (fun q ↦ (lambdaRho lam q *ᵥ X) i) P,
       fun i ↦ partialCoord a (fun q ↦ (lambdaRho lam q *ᵥ q) i) P) := fun a ↦ by
    rw [hΦ_fderiv, ContinuousLinearMap.prod_apply]; ext i <;> dsimp only
    · rw [fderiv_pi hΦ1, ContinuousLinearMap.pi_apply, ← partialCoord_snd_eq (hΦ1 i) a]
    · rw [fderiv_pi hΦ2, ContinuousLinearMap.pi_apply, ← partialCoord_snd_eq (hΦ2 i) a]
  have hchain_x : ∀ {H : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ},
      DifferentiableAt ℝ H (lambdaRho lam P *ᵥ X, lambdaRho lam P *ᵥ P) → ∀ a : Fin 3,
      partialCoord a (fun u ↦ H (Φ (u, P))) X =
        ∑ i : Fin 3,
          lambdaRho lam P i a *
            partialCoord i (fun y ↦ H (y, lambdaRho lam P *ᵥ P)) (lambdaRho lam P *ᵥ X) := by
    intro H hH a; change partialCoord a (fun u ↦ (H ∘ Φ) (u, P)) X = _
    rw [partialCoord_fst_eq (hH.comp (X, P) hΦ) a, fderiv_comp (X, P) hH hΦ,
      ContinuousLinearMap.comp_apply, hJ_x a, fderiv_prod_apply_fin3]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      ← partialCoord_fst_eq hH]
  have hchain_p : ∀ {H : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ},
      DifferentiableAt ℝ H (lambdaRho lam P *ᵥ X, lambdaRho lam P *ᵥ P) → ∀ a : Fin 3,
      partialCoord a (fun w ↦ H (Φ (X, w))) P =
        (∑ i : Fin 3, partialCoord a (fun q ↦ (lambdaRho lam q *ᵥ X) i) P *
          partialCoord i (fun y ↦ H (y, lambdaRho lam P *ᵥ P)) (lambdaRho lam P *ᵥ X)) +
        (∑ i : Fin 3, partialCoord a (fun q ↦ (lambdaRho lam q *ᵥ q) i) P *
          partialCoord i (fun w ↦ H (lambdaRho lam P *ᵥ X, w)) (lambdaRho lam P *ᵥ P)) := by
    intro H hH a; change partialCoord a (fun w ↦ (H ∘ Φ) (X, w)) P = _
    rw [partialCoord_snd_eq (hH.comp (X, P) hΦ) a, fderiv_comp (X, P) hH hΦ,
      ContinuousLinearMap.comp_apply, hJ_p a, fderiv_prod_apply_fin3]
    simp only [← partialCoord_fst_eq hH, ← partialCoord_snd_eq hH]
  have hsc := Real.cos_sq_add_sin_sq (lam * P 2)
  change liePoissonBracket _ _ F G (Φ (X, P)).1 (Φ (X, P)).2 =
    commPoissonBracket (fun z ↦ F (Φ z)) (fun z ↦ G (Φ z)) X P
  rw [liePoissonBracket_def, commPoissonBracket_def]
  simp only [hchain_x hF, hchain_p hF, hchain_x hG, hchain_p hG, hρX_p, hρP_p, Fin.sum_univ_three]
  dsimp only [Φ]
  simp only [partialCoord_lambdaRho]
  generalize hX' : lambdaRho lam P *ᵥ X = X'
  generalize hP' : lambdaRho lam P *ᵥ P = P'
  simp only [lambdaStructureConstants_poissonBivector, lambdaGamma,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  generalize partialCoord 0 (fun y ↦ F (y, P')) X' = fx0
  generalize partialCoord 1 (fun y ↦ F (y, P')) X' = fx1
  generalize partialCoord 2 (fun y ↦ F (y, P')) X' = fx2
  generalize partialCoord 0 (fun w ↦ F (X', w)) P' = fp0
  generalize partialCoord 1 (fun w ↦ F (X', w)) P' = fp1
  generalize partialCoord 2 (fun w ↦ F (X', w)) P' = fp2
  generalize partialCoord 0 (fun y ↦ G (y, P')) X' = gx0
  generalize partialCoord 1 (fun y ↦ G (y, P')) X' = gx1
  generalize partialCoord 2 (fun y ↦ G (y, P')) X' = gx2
  generalize partialCoord 0 (fun w ↦ G (X', w)) P' = gp0
  generalize partialCoord 1 (fun w ↦ G (X', w)) P' = gp1
  generalize partialCoord 2 (fun w ↦ G (X', w)) P' = gp2
  simp only [← hX', ← hP', lambdaRho, mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ne_eq, Fin.reduceEq,
    not_false_eq_true, not_true_eq_false, ↓reduceIte]
  have hmul : P 2 * lam = lam * P 2 := mul_comm (P 2) lam
  rw [hmul] at *
  generalize Real.cos (lam * P 2) = c at hsc ⊢
  generalize Real.sin (lam * P 2) = s at hsc ⊢
  have h_xx :
      (lam * (s * X 0 + c * X 1)) * (fx0 * gx2 - fx2 * gx0) +
      (-(lam * (c * X 0 - s * X 1))) * (fx1 * gx2 - fx2 * gx1) =
      fx2 * (lam * (-s * X 0 - c * X 1) * gx0 + lam * (c * X 0 - s * X 1) * gx1) -
        (lam * (-s * X 0 - c * X 1) * fx0 + lam * (c * X 0 - s * X 1) * fx1) * gx2 := by ring
  have h_xp :
      (fx0 * gp0 - fp0 * gx0) + (fx1 * gp1 - fp1 * gx1) +
      (-(lam * (s * P 0 + c * P 1))) * (fx2 * gp0 - fp0 * gx2) +
      (lam * (c * P 0 - s * P 1)) * (fx2 * gp1 - fp1 * gx2) +
      (fx2 * gp2 - fp2 * gx2) =
      ((c * fx0 + s * fx1) * (c * gp0 + s * gp1) - (c * fp0 + s * fp1) * (c * gx0 + s * gx1)) +
      ((-s * fx0 + c * fx1) * (-s * gp0 + c * gp1) - (-s * fp0 + c * fp1) * (-s * gx0 + c * gx1)) +
      (fx2 * (lam * (-s * P 0 - c * P 1) * gp0 + lam * (c * P 0 - s * P 1) * gp1 + gp2) -
        (lam * (-s * P 0 - c * P 1) * fp0 + lam * (c * P 0 - s * P 1) * fp1 + fp2) * gx2) := by
    linear_combination (-((fx0 * gp0 - fp0 * gx0) + (fx1 * gp1 - fp1 * gx1))) * hsc
  linear_combination h_xx + h_xp

/-! ### Axial symmetry invariance and solution transfer theorem -/

/-- Axial symmetry of a static gauge background `(A, A_0)` under rotations about `x^3`
(Eq. `\eqref{axisymm}`). -/
def IsAxiallySymmetricBackground (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A0 : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (θ : ℝ) (x : Fin 3 → ℝ),
    A (zRotationMatrix θ *ᵥ x) = zRotationMatrix θ *ᵥ A x ∧
    A0 (zRotationMatrix θ *ᵥ x) = A0 x

/-- Non-relativistic Hamiltonian `H_nonrel(x, p) = |p - A(x)|^2 / (2m) + A_0(x)`
(Eq. `\eqref{LLHamiNR}`). -/
noncomputable def nonrelHamiltonian (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A0 : (Fin 3 → ℝ) → ℝ) (m : ℝ) (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  (∑ i : Fin 3, (z.2 i - A z.1 i) ^ 2) / (2 * m) + A0 z.1

theorem nonrelHamiltonian_def (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A0 : (Fin 3 → ℝ) → ℝ) (m : ℝ) :
    nonrelHamiltonian A A0 m =
      fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        (∑ i : Fin 3, (z.2 i - A z.1 i) ^ 2) / (2 * m) + A0 z.1 := rfl

theorem nonrelHamiltonian_apply (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (A0 : (Fin 3 → ℝ) → ℝ) (m : ℝ) (z : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    nonrelHamiltonian A A0 m z =
      (∑ i : Fin 3, (z.2 i - A z.1 i) ^ 2) / (2 * m) + A0 z.1 := rfl

/-- `H_nonrel(x, p) = H_nonrel(X, P)` for any axially symmetric background. -/
theorem lambda_axial_hamiltonian_eq {A : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {A0 : (Fin 3 → ℝ) → ℝ} (hsym : IsAxiallySymmetricBackground A A0)
    (lam m : ℝ) (x p : Fin 3 → ℝ) :
    nonrelHamiltonian A A0 m (x, p) =
      nonrelHamiltonian A A0 m (lambdaDarbouxX lam x p, lambdaDarbouxP lam p) := by
  have ⟨hA, hA0⟩ := hsym (-(p 2 * lam)) x
  have hX : lambdaDarbouxX lam x p = zRotationMatrix (-(p 2 * lam)) *ᵥ x := by
    rw [lambdaDarbouxX, lambdaRhoInv_eq_zRotation]
  have hP : lambdaDarbouxP lam p = zRotationMatrix (-(p 2 * lam)) *ᵥ p := by
    rw [lambdaDarbouxP, lambdaRhoInv_eq_zRotation]
  have hdiff : lambdaDarbouxP lam p - A (lambdaDarbouxX lam x p) =
      zRotationMatrix (-(p 2 * lam)) *ᵥ (p - A x) := by rw [hX, hP, hA, mulVec_sub]
  simp only [nonrelHamiltonian]; rw [hX, hA0]
  have hsq : ∑ i : Fin 3, (lambdaDarbouxP lam p i - A (zRotationMatrix (-(p 2 * lam)) *ᵥ x) i) ^ 2 =
      ∑ i : Fin 3, (p i - A x i) ^ 2 := by
    have hcomp : ∀ i : Fin 3,
        lambdaDarbouxP lam p i - A (zRotationMatrix (-(p 2 * lam)) *ᵥ x) i =
          (zRotationMatrix (-(p 2 * lam)) *ᵥ (p - A x)) i := fun i ↦ by
      rw [← hX]; exact congr_fun hdiff i
    simp only [hcomp]; exact zRotationMatrix_sum_sq _ (p - A x)
  rw [hsq]

private theorem nonrelHamiltonian_differentiableAt {A : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {A0 : (Fin 3 → ℝ) → ℝ} (m : ℝ) {x p : Fin 3 → ℝ}
    (hA : DifferentiableAt ℝ A x) (hA0 : DifferentiableAt ℝ A0 x) :
    DifferentiableAt ℝ (nonrelHamiltonian A A0 m) (x, p) := by
  have hfst : DifferentiableAt ℝ (Prod.fst : (Fin 3 → ℝ) × (Fin 3 → ℝ) → Fin 3 → ℝ) (x, p) :=
    differentiableAt_fst
  have hA_c : ∀ i : Fin 3, DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ A z.1 i) (x, p) := fun i ↦
    show DifferentiableAt ℝ ((fun y ↦ A y i) ∘ Prod.fst) (x, p) from
      ((differentiableAt_pi.mp hA) i).comp (x, p) hfst
  have hp_c : ∀ i : Fin 3, DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ z.2 i) (x, p) := fun i ↦
    (differentiableAt_pi.mp differentiableAt_snd) i
  have hA0_c : DifferentiableAt ℝ (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ A0 z.1) (x, p) :=
    show DifferentiableAt ℝ (A0 ∘ Prod.fst) (x, p) from hA0.comp (x, p) hfst
  have hsum : DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ ∑ i : Fin 3, (z.2 i - A z.1 i) ^ 2) (x, p) :=
    DifferentiableAt.fun_sum fun i _ ↦ ((hp_c i).fun_sub (hA_c i)).pow 2
  have hdiv : DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ (∑ i : Fin 3, (z.2 i - A z.1 i) ^ 2) / (2 * m))
      (x, p) := by
    simpa only [div_eq_mul_inv] using hsum.mul_const ((2 * m)⁻¹)
  exact hdiv.fun_add hA0_c

private theorem darboux_inv_pair (lam : ℝ) (u v : Fin 3 → ℝ) :
    lambdaDarbouxX lam (lambdaRho lam v *ᵥ u) (lambdaRho lam v *ᵥ v) = u ∧
    lambdaDarbouxP lam (lambdaRho lam v *ᵥ v) = v := by
  have hv2 : (lambdaRho lam v *ᵥ v) 2 = v 2 := by
    simp [lambdaRho, mulVec, dotProduct, Fin.sum_univ_three]
  have hinv : lambdaRhoInv lam (lambdaRho lam v *ᵥ v) = lambdaRhoInv lam v := by
    simp [lambdaRhoInv, hv2]
  exact ⟨by rw [lambdaDarbouxX, hinv, mulVec_mulVec, lambdaRhoInv_mul, one_mulVec],
    by rw [lambdaDarbouxP, hinv, mulVec_mulVec, lambdaRhoInv_mul, one_mulVec]⟩

/-- Solution transfer theorem (Eq. `\eqref{NCsols}`): if `(X(t), P(t))` satisfies the
commutative Hamilton equations for an axially symmetric background `(A, A_0)`, then
`x(t) = ρ(P(t)) X(t)`, `p(t) = ρ(P(t)) P(t)` satisfies the `λ`-Minkowski Hamilton
equations `\eqref{Hami}`. -/
theorem lambda_axial_solution_transfer {A : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {A0 : (Fin 3 → ℝ) → ℝ} (hsym : IsAxiallySymmetricBackground A A0)
    (lam m : ℝ) {X P : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hX : DifferentiableAt ℝ X t) (hP : DifferentiableAt ℝ P t)
    (hA : DifferentiableAt ℝ A (X t)) (hA0 : DifferentiableAt ℝ A0 (X t))
    (heomX : ∀ j : Fin 3, deriv (fun s ↦ X s j) t =
      commPoissonBracket (nonrelHamiltonian A A0 m) (fun z ↦ z.1 j) (X t) (P t))
    (heomP : ∀ j : Fin 3, deriv (fun s ↦ P s j) t =
      commPoissonBracket (nonrelHamiltonian A A0 m) (fun z ↦ z.2 j) (X t) (P t)) :
    (∀ j : Fin 3, deriv (fun s ↦ (lambdaRho lam (P s) *ᵥ X s) j) t =
      liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
        (nonrelHamiltonian A A0 m) (fun z ↦ z.1 j)
        (lambdaRho lam (P t) *ᵥ X t) (lambdaRho lam (P t) *ᵥ P t)) ∧
    (∀ j : Fin 3, deriv (fun s ↦ (lambdaRho lam (P s) *ᵥ P s) j) t =
      liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
        (nonrelHamiltonian A A0 m) (fun z ↦ z.2 j)
        (lambdaRho lam (P t) *ᵥ X t) (lambdaRho lam (P t) *ᵥ P t)) := by
  let xt := lambdaRho lam (P t) *ᵥ X t
  let pt := lambdaRho lam (P t) *ᵥ P t
  let Rneg := zRotationMatrix (-(P t 2 * lam))
  have hRneg_diff : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ Rneg *ᵥ y) xt :=
    differentiableAt_pi.mpr fun i ↦ by
      simp only [mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun k _ ↦ (diffAt_coord k xt).const_mul _
  have harg : Rneg *ᵥ xt = X t := by
    rw [show Rneg = lambdaRhoInv lam (P t) from (lambdaRhoInv_eq_zRotation lam (P t)).symm]
    simp [xt, mulVec_mulVec, lambdaRhoInv_mul]
  have hA_xt : DifferentiableAt ℝ A xt := by
    have hrot : A = fun y ↦ zRotationMatrix (P t 2 * lam) *ᵥ A (Rneg *ᵥ y) := by
      ext y i; have ⟨hAy, _⟩ := hsym (-(P t 2 * lam)) y
      rw [hAy, mulVec_mulVec, zRotationMatrix_mul_neg, one_mulVec]
    rw [hrot]; refine differentiableAt_pi.mpr fun i ↦ ?_; simp only [mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun k _ ↦
      (((differentiableAt_pi.mp (harg ▸ hA)) k).comp xt hRneg_diff).const_mul _
  have hA0_xt : DifferentiableAt ℝ A0 xt := by
    have hrot : A0 = fun y ↦ A0 (Rneg *ᵥ y) := by
      ext y; exact ((hsym (-(P t 2 * lam)) y).2).symm
    rw [hrot]; exact (harg ▸ hA0).comp xt hRneg_diff
  have hH_diff := nonrelHamiltonian_differentiableAt (p := pt) m hA_xt hA0_xt
  have hH_eq : (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      nonrelHamiltonian A A0 m (lambdaRho lam z.2 *ᵥ z.1, lambdaRho lam z.2 *ᵥ z.2)) =
      nonrelHamiltonian A A0 m := by
    ext ⟨u, v⟩; rw [lambda_axial_hamiltonian_eq hsym lam m,
      (darboux_inv_pair lam u v).1, (darboux_inv_pair lam u v).2]
  have hcomp_deriv : ∀ {G : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ},
      DifferentiableAt ℝ G (xt, pt) →
      deriv (fun s ↦ G (lambdaRho lam (P s) *ᵥ X s, lambdaRho lam (P s) *ᵥ P s)) t =
        commPoissonBracket (nonrelHamiltonian A A0 m)
          (fun z ↦ G (lambdaRho lam z.2 *ᵥ z.1, lambdaRho lam z.2 *ᵥ z.2)) (X t) (P t) := by
    intro G hG
    let Ψ : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ :=
      fun z ↦ G (lambdaRho lam z.2 *ᵥ z.1, lambdaRho lam z.2 *ᵥ z.2)
    have hΨ : DifferentiableAt ℝ Ψ (X t, P t) :=
      hG.comp (X t, P t) (differentiableAt_lambdaPhi lam (X t, P t))
    have hXP : HasDerivAt (fun s ↦ (X s, P s)) (deriv X t, deriv P t) t :=
      hX.hasDerivAt.prodMk hP.hasDerivAt
    have hd := hΨ.hasFDerivAt.comp_hasDerivAt t hXP
    change deriv (Ψ ∘ fun s ↦ (X s, P s)) t = commPoissonBracket _ Ψ (X t) (P t)
    rw [hd.deriv, fderiv_prod_apply_fin3, commPoissonBracket_def]
    simp only [Fin.sum_univ_three]
    have hdx : ∀ i : Fin 3, deriv X t i =
        commPoissonBracket (nonrelHamiltonian A A0 m) (fun z ↦ z.1 i) (X t) (P t) := fun i ↦ by
      change fderiv ℝ X t 1 i = _
      rw [fderiv_pi (differentiableAt_pi.mp hX), ContinuousLinearMap.pi_apply]
      exact heomX i
    have hdp : ∀ i : Fin 3, deriv P t i =
        commPoissonBracket (nonrelHamiltonian A A0 m) (fun z ↦ z.2 i) (X t) (P t) := fun i ↦ by
      change fderiv ℝ P t 1 i = _
      rw [fderiv_pi (differentiableAt_pi.mp hP), ContinuousLinearMap.pi_apply]
      exact heomP i
    have hcomm_x : ∀ i : Fin 3,
        commPoissonBracket (nonrelHamiltonian A A0 m) (fun z ↦ z.1 i) (X t) (P t) =
          -partialCoord i (fun q ↦ nonrelHamiltonian A A0 m (X t, q)) (P t) := fun i ↦ by
      rw [commPoissonBracket_def]
      fin_cases i <;> simp [partialCoord_proj, partialCoord_const]
    have hcomm_p : ∀ i : Fin 3,
        commPoissonBracket (nonrelHamiltonian A A0 m) (fun z ↦ z.2 i) (X t) (P t) =
          partialCoord i (fun y ↦ nonrelHamiltonian A A0 m (y, P t)) (X t) := fun i ↦ by
      rw [commPoissonBracket_def]
      fin_cases i <;> simp [partialCoord_proj, partialCoord_const]
    simp only [hdx, hdp, hcomm_x, hcomm_p, ← partialCoord_fst_eq hΨ, ← partialCoord_snd_eq hΨ]; ring
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have hGj : DifferentiableAt ℝ (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ z.1 j) (xt, pt) :=
      (differentiableAt_pi.mp differentiableAt_fst) j
    rw [hcomp_deriv hGj, liePoissonBracket_eq_commPoissonBracket_comp lam hH_diff hGj, hH_eq]
  · have hGj : DifferentiableAt ℝ (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ z.2 j) (xt, pt) :=
      (differentiableAt_pi.mp differentiableAt_snd) j
    rw [hcomp_deriv hGj, liePoissonBracket_eq_commPoissonBracket_comp lam hH_diff hGj, hH_eq]

/-! ### Deformed Kepler problem and Laplace–Runge–Lenz Poisson algebra -/

/-- Non-relativistic `λ`-Minkowski Coulomb–Kepler Hamiltonian
`H(x, p) = |p|^2 / (2m) + Q / |x|` (Eq. `\eqref{HamCoul}`). -/
noncomputable def lambdaKeplerHamiltonian (m Q : ℝ) (x p : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, p i ^ 2) / (2 * m) + Q / Real.sqrt (∑ i : Fin 3, x i ^ 2)

theorem lambdaKeplerHamiltonian_def (m Q : ℝ) :
    lambdaKeplerHamiltonian m Q = fun x p : Fin 3 → ℝ ↦
      (∑ i : Fin 3, p i ^ 2) / (2 * m) + Q / Real.sqrt (∑ i : Fin 3, x i ^ 2) := rfl

theorem lambdaKeplerHamiltonian_apply (m Q : ℝ) (x p : Fin 3 → ℝ) :
    lambdaKeplerHamiltonian m Q x p =
      (∑ i : Fin 3, p i ^ 2) / (2 * m) + Q / Real.sqrt (∑ i : Fin 3, x i ^ 2) := rfl

/-- Undeformed angular momentum `L_{(0)} = x × p` (Eq. (3.36)). -/
def commAngularMomentum (x p : Fin 3 → ℝ) : Fin 3 → ℝ := crossProduct x p

theorem commAngularMomentum_def (x p : Fin 3 → ℝ) :
    commAngularMomentum x p = crossProduct x p := rfl

theorem commAngularMomentum_apply (x p : Fin 3 → ℝ) (i : Fin 3) :
    commAngularMomentum x p i = crossProduct x p i := rfl

/-- Undeformed Laplace–Runge–Lenz vector `R_{(0)} = p × (x × p) + (Q / |x|) x` (Eq. (3.36)). -/
noncomputable def commLRLVector (Q : ℝ) (x p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  crossProduct p (crossProduct x p) + (Q / Real.sqrt (∑ i : Fin 3, x i ^ 2)) • x

/-- Deformed angular momentum `L = ρ̄(p) L_{(0)}` (Eq. `\eqref{LRdeform}`). -/
noncomputable def deformedAngularMomentum (lam : ℝ) (x p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  lambdaRhoInv lam p *ᵥ commAngularMomentum x p

/-- Deformed Laplace–Runge–Lenz vector `R = ρ̄(p) R_{(0)}` (Eq. `\eqref{LRdeform}`). -/
noncomputable def deformedLRLVector (lam Q : ℝ) (x p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  lambdaRhoInv lam p *ᵥ commLRLVector Q x p

theorem deformedAngularMomentum_eq_comm_darboux (lam : ℝ) (x p : Fin 3 → ℝ) :
    deformedAngularMomentum lam x p =
      commAngularMomentum (lambdaDarbouxX lam x p) (lambdaDarbouxP lam p) := by
  simp only [deformedAngularMomentum, commAngularMomentum, lambdaDarbouxX, lambdaDarbouxP,
    lambdaRhoInv_eq_zRotation]
  exact (zRotationMatrix_crossProduct (-(p 2 * lam)) x p).symm

theorem deformedLRLVector_eq_comm_darboux (lam Q : ℝ) (x p : Fin 3 → ℝ) :
    deformedLRLVector lam Q x p =
      commLRLVector Q (lambdaDarbouxX lam x p) (lambdaDarbouxP lam p) := by
  have hX : lambdaDarbouxX lam x p = zRotationMatrix (-(p 2 * lam)) *ᵥ x := by
    rw [lambdaDarbouxX, lambdaRhoInv_eq_zRotation]
  have hP : lambdaDarbouxP lam p = zRotationMatrix (-(p 2 * lam)) *ᵥ p := by
    rw [lambdaDarbouxP, lambdaRhoInv_eq_zRotation]
  simp only [deformedLRLVector, commLRLVector, lambdaRhoInv_eq_zRotation, hX, hP]
  rw [zRotationMatrix_sum_sq, zRotationMatrix_crossProduct, zRotationMatrix_crossProduct,
    mulVec_add, mulVec_smul]

/-- Norm and third-component invariance of `L` and `R` (Eq. (3.37)). -/
theorem deformed_LR_norm_and_third (lam Q : ℝ) (x p : Fin 3 → ℝ) :
    (∑ i : Fin 3, deformedAngularMomentum lam x p i ^ 2 =
      ∑ i : Fin 3, commAngularMomentum x p i ^ 2) ∧
    deformedAngularMomentum lam x p 2 = commAngularMomentum x p 2 ∧
    (∑ i : Fin 3, deformedLRLVector lam Q x p i ^ 2 =
      ∑ i : Fin 3, commLRLVector Q x p i ^ 2) ∧
    deformedLRLVector lam Q x p 2 = commLRLVector Q x p 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [deformedAngularMomentum, lambdaRhoInv_eq_zRotation]; exact zRotationMatrix_sum_sq _ _
  · simp [deformedAngularMomentum, lambdaRhoInv, mulVec, dotProduct, Fin.sum_univ_three]
  · simp only [deformedLRLVector, lambdaRhoInv_eq_zRotation]; exact zRotationMatrix_sum_sq _ _
  · simp [deformedLRLVector, lambdaRhoInv, mulVec, dotProduct, Fin.sum_univ_three]

private theorem sum_sq_pos_of_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < ∑ i : Fin 3, x i ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)) fun heq ↦ hx ?_
  ext i; exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x j)).mp
    heq.symm i (Finset.mem_univ i))

private theorem differentiableAt_coulomb (Q : ℝ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ Q / Real.sqrt (∑ i : Fin 3, y i ^ 2)) x := by
  have hr2_pos := sum_sq_pos_of_ne_zero hx
  have hr2_ne : (fun y : Fin 3 → ℝ ↦ ∑ i : Fin 3, y i ^ 2) x ≠ 0 := ne_of_gt hr2_pos
  have hr2 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ ∑ i : Fin 3, y i ^ 2) x :=
    DifferentiableAt.fun_sum fun k _ ↦ (diffAt_coord k x).pow 2
  have hr : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ Real.sqrt (∑ i : Fin 3, y i ^ 2)) x :=
    hr2.sqrt hr2_ne
  have hinv : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ (Real.sqrt (∑ i : Fin 3, y i ^ 2))⁻¹) x :=
    hr.fun_inv (ne_of_gt (Real.sqrt_pos.mpr hr2_pos))
  simpa only [div_eq_mul_inv] using hinv.const_mul Q

private theorem kepler_functions_differentiableAt (m Q : ℝ) {x p : Fin 3 → ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ lambdaKeplerHamiltonian m Q z.1 z.2)
      (x, p) ∧
    (∀ i : Fin 3, DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ commAngularMomentum z.1 z.2 i) (x, p)) ∧
    (∀ i : Fin 3, DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ commLRLVector Q z.1 z.2 i) (x, p)) := by
  have hx_c : ∀ i : Fin 3, DifferentiableAt ℝ (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ z.1 i) (x, p) :=
    fun i ↦ (differentiableAt_pi.mp differentiableAt_fst) i
  have hp_c : ∀ i : Fin 3, DifferentiableAt ℝ (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ z.2 i) (x, p) :=
    fun i ↦ (differentiableAt_pi.mp differentiableAt_snd) i
  have hfst : DifferentiableAt ℝ (Prod.fst : (Fin 3 → ℝ) × (Fin 3 → ℝ) → Fin 3 → ℝ) (x, p) :=
    differentiableAt_fst
  have hq : DifferentiableAt ℝ (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      Q / Real.sqrt (∑ i : Fin 3, z.1 i ^ 2)) (x, p) :=
    show DifferentiableAt ℝ ((fun y ↦ Q / Real.sqrt (∑ i : Fin 3, y i ^ 2)) ∘ Prod.fst) (x, p) from
      (differentiableAt_coulomb Q hx).comp (x, p) hfst
  have hL : ∀ k : Fin 3, DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ commAngularMomentum z.1 z.2 k) (x, p) := fun k ↦ by
    fin_cases k <;> simp only [commAngularMomentum, cross_apply]
    · exact ((hx_c 1).fun_mul (hp_c 2)).fun_sub ((hx_c 2).fun_mul (hp_c 1))
    · exact ((hx_c 2).fun_mul (hp_c 0)).fun_sub ((hx_c 0).fun_mul (hp_c 2))
    · exact ((hx_c 0).fun_mul (hp_c 1)).fun_sub ((hx_c 1).fun_mul (hp_c 0))
  have hp2 : DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ ∑ i : Fin 3, z.2 i ^ 2) (x, p) :=
    DifferentiableAt.fun_sum fun i _ ↦ (hp_c i).pow 2
  have hkin : DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ (∑ i : Fin 3, z.2 i ^ 2) / (2 * m)) (x, p) := by
    simpa only [div_eq_mul_inv] using hp2.mul_const ((2 * m)⁻¹)
  refine ⟨hkin.fun_add hq, hL, fun i ↦ ?_⟩
  fin_cases i <;>
    simp only [commLRLVector, cross_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · exact (((hp_c 1).fun_mul (hL 2)).fun_sub ((hp_c 2).fun_mul (hL 1))).fun_add
      (DifferentiableAt.fun_mul hq (hx_c 0))
  · exact (((hp_c 2).fun_mul (hL 0)).fun_sub ((hp_c 0).fun_mul (hL 2))).fun_add
      (DifferentiableAt.fun_mul hq (hx_c 1))
  · exact (((hp_c 0).fun_mul (hL 1)).fun_sub ((hp_c 1).fun_mul (hL 0))).fun_add
      (DifferentiableAt.fun_mul hq (hx_c 2))

private theorem partialCoord_coulomb_x (Q : ℝ) {x : Fin 3 → ℝ} (hx : x ≠ 0) (μ : Fin 3) :
    partialCoord μ (fun y ↦ Q / Real.sqrt (∑ k : Fin 3, y k ^ 2)) x =
      -Q * x μ / Real.sqrt (∑ i : Fin 3, x i ^ 2) ^ 3 := by
  have hr2 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ ∑ k : Fin 3, y k ^ 2) x :=
    DifferentiableAt.fun_sum fun k _ ↦ (diffAt_coord k x).pow 2
  have hr2_pos := sum_sq_pos_of_ne_zero hx
  have hr2_ne : (fun y : Fin 3 → ℝ ↦ ∑ k : Fin 3, y k ^ 2) x ≠ 0 := ne_of_gt hr2_pos
  have hr_ne := ne_of_gt (Real.sqrt_pos.mpr hr2_pos)
  have hr : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ Real.sqrt (∑ k : Fin 3, y k ^ 2)) x :=
    hr2.sqrt hr2_ne
  have hfun : (fun y : Fin 3 → ℝ ↦ Q / Real.sqrt (∑ k : Fin 3, y k ^ 2)) =
      fun y ↦ Q * (Real.sqrt (∑ k : Fin 3, y k ^ 2))⁻¹ := by ext y; rw [div_eq_mul_inv]
  rw [hfun, pc_smul μ Q (hr.fun_inv hr_ne)]
  have hinv : partialCoord μ (fun y ↦ (Real.sqrt (∑ k : Fin 3, y k ^ 2))⁻¹) x =
      -partialCoord μ (fun y ↦ Real.sqrt (∑ k : Fin 3, y k ^ 2)) x /
        Real.sqrt (∑ k : Fin 3, x k ^ 2) ^ 2 := by
    have hinv_d : HasDerivAt Inv.inv (-(Real.sqrt (∑ k : Fin 3, x k ^ 2) ^ 2)⁻¹)
        (Real.sqrt (∑ k : Fin 3, x k ^ 2)) := hasDerivAt_inv hr_ne
    have hcomp : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (Real.sqrt (∑ k : Fin 3, y k ^ 2))⁻¹)
        ((-(Real.sqrt (∑ k : Fin 3, x k ^ 2) ^ 2)⁻¹) •
          fderiv ℝ (fun y ↦ Real.sqrt (∑ k : Fin 3, y k ^ 2)) x) x :=
      hinv_d.comp_hasFDerivAt x hr.hasFDerivAt
    rw [partialCoord_def, hcomp.fderiv]
    simp [partialCoord_def, div_eq_mul_inv]; ring
  have hsqrt_d : partialCoord μ (fun y ↦ Real.sqrt (∑ k : Fin 3, y k ^ 2)) x =
      partialCoord μ (fun y ↦ ∑ k : Fin 3, y k ^ 2) x /
        (2 * Real.sqrt (∑ k : Fin 3, x k ^ 2)) := by
    rw [partialCoord_def, fderiv_sqrt hr2 hr2_ne]
    simp [partialCoord_def, div_eq_mul_inv]; ring
  rw [hinv, hsqrt_d, partialCoord_sum_sq]; field_simp [hr_ne]

private theorem partialCoord_kepler_x (m Q : ℝ) {x p : Fin 3 → ℝ} (hx : x ≠ 0) (μ : Fin 3) :
    partialCoord μ (fun y ↦ lambdaKeplerHamiltonian m Q y p) x =
      -Q * x μ / Real.sqrt (∑ i : Fin 3, x i ^ 2) ^ 3 := by
  rw [show (fun y ↦ lambdaKeplerHamiltonian m Q y p) =
      fun y ↦ (∑ i : Fin 3, p i ^ 2) / (2 * m) + Q / Real.sqrt (∑ i : Fin 3, y i ^ 2) from rfl,
    pc_add μ (differentiableAt_const _) (differentiableAt_coulomb Q hx),
    partialCoord_const, zero_add, partialCoord_coulomb_x Q hx μ]

private theorem partialCoord_kepler_p (m Q : ℝ) (x p : Fin 3 → ℝ) (μ : Fin 3) :
    partialCoord μ (fun q ↦ lambdaKeplerHamiltonian m Q x q) p = p μ / m := by
  have hp2 : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ ∑ k : Fin 3, q k ^ 2) p :=
    DifferentiableAt.fun_sum fun k _ ↦ (diffAt_coord k p).pow 2
  have hfun : (fun q ↦ lambdaKeplerHamiltonian m Q x q) =
      fun q ↦ (1 / (2 * m)) * (∑ k : Fin 3, q k ^ 2) + Q / Real.sqrt (∑ k : Fin 3, x k ^ 2) := by
    ext q; simp [lambdaKeplerHamiltonian, div_eq_mul_inv, mul_comm]
  rw [hfun, pc_add μ (hp2.const_mul _) (differentiableAt_const _),
    partialCoord_const, add_zero, pc_smul μ _ hp2, partialCoord_sum_sq]; ring

private theorem partialCoord_L_x (x p : Fin 3 → ℝ) (μ i : Fin 3) :
    partialCoord μ (fun y ↦ commAngularMomentum y p i) x =
      !![0, p 2, -p 1; -p 2, 0, p 0; p 1, -p 0, 0] i μ := by
  fin_cases i <;> fin_cases μ <;>
    simp [commAngularMomentum, cross_apply, partialCoord_sub,
      partialCoord_mul, partialCoord_proj, partialCoord_const, diffAt_coord]

private theorem partialCoord_L_p (x p : Fin 3 → ℝ) (μ i : Fin 3) :
    partialCoord μ (fun q ↦ commAngularMomentum x q i) p =
      !![0, -x 2, x 1; x 2, 0, -x 0; -x 1, x 0, 0] i μ := by
  fin_cases i <;> fin_cases μ <;>
    simp [commAngularMomentum, cross_apply, partialCoord_sub, partialCoord_smul,
      partialCoord_proj, diffAt_coord]

private theorem partialCoord_R_x (Q : ℝ) {x p : Fin 3 → ℝ} (hx : x ≠ 0) (μ i : Fin 3) :
    partialCoord μ (fun y ↦ commLRLVector Q y p i) x =
      (∑ k : Fin 3, !![0, -p 2, p 1; p 2, 0, -p 0; -p 1, p 0, 0] i k *
        partialCoord μ (fun y ↦ commAngularMomentum y p k) x) +
      ((Q / Real.sqrt (∑ k : Fin 3, x k ^ 2)) * (if i = μ then 1 else 0) -
        Q * x i * x μ / Real.sqrt (∑ k : Fin 3, x k ^ 2) ^ 3) := by
  have hL : ∀ k : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ commAngularMomentum y p k) x :=
    fun k ↦ by
      fin_cases k <;> simp only [commAngularMomentum, cross_apply]
      · exact ((diffAt_coord 1 x).mul_const _).fun_sub ((diffAt_coord 2 x).mul_const _)
      · exact ((diffAt_coord 2 x).mul_const _).fun_sub ((diffAt_coord 0 x).mul_const _)
      · exact ((diffAt_coord 0 x).mul_const _).fun_sub ((diffAt_coord 1 x).mul_const _)
  have hq := differentiableAt_coulomb Q hx
  have hmul_q : ∀ k : Fin 3,
      partialCoord μ (fun y ↦ (Q / Real.sqrt (∑ j : Fin 3, y j ^ 2)) * y k) x =
      (Q / Real.sqrt (∑ j : Fin 3, x j ^ 2)) * (if k = μ then 1 else 0) -
        Q * x k * x μ / Real.sqrt (∑ j : Fin 3, x j ^ 2) ^ 3 := fun k ↦ by
    rw [pc_mul μ hq (diffAt_coord k x), partialCoord_coulomb_x Q hx μ, partialCoord_proj]; ring
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hc0 : (fun y ↦ commLRLVector Q y p 0) = fun y ↦
        p 1 * commAngularMomentum y p 2 - p 2 * commAngularMomentum y p 1 +
          (Q / Real.sqrt (∑ k : Fin 3, y k ^ 2)) * y 0 := by
      ext y; simp [commLRLVector, commAngularMomentum, cross_apply]
    rw [hc0, pc_add μ (((hL 2).const_mul (p 1)).fun_sub ((hL 1).const_mul (p 2)))
          (hq.fun_mul (diffAt_coord 0 x)),
        pc_sub μ ((hL 2).const_mul (p 1)) ((hL 1).const_mul (p 2)),
        pc_smul μ (p 1) (hL 2), pc_smul μ (p 2) (hL 1), hmul_q 0]
    simp only [Fin.sum_univ_three, mat3_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  · have hc1 : (fun y ↦ commLRLVector Q y p 1) = fun y ↦
        p 2 * commAngularMomentum y p 0 - p 0 * commAngularMomentum y p 2 +
          (Q / Real.sqrt (∑ k : Fin 3, y k ^ 2)) * y 1 := by
      ext y; simp [commLRLVector, commAngularMomentum, cross_apply]
    rw [hc1, pc_add μ (((hL 0).const_mul (p 2)).fun_sub ((hL 2).const_mul (p 0)))
          (hq.fun_mul (diffAt_coord 1 x)),
        pc_sub μ ((hL 0).const_mul (p 2)) ((hL 2).const_mul (p 0)),
        pc_smul μ (p 2) (hL 0), pc_smul μ (p 0) (hL 2), hmul_q 1]
    simp only [Fin.sum_univ_three, mat3_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  · have hc2 : (fun y ↦ commLRLVector Q y p 2) = fun y ↦
        p 0 * commAngularMomentum y p 1 - p 1 * commAngularMomentum y p 0 +
          (Q / Real.sqrt (∑ k : Fin 3, y k ^ 2)) * y 2 := by
      ext y; simp [commLRLVector, commAngularMomentum, cross_apply]
    rw [hc2, pc_add μ (((hL 1).const_mul (p 0)).fun_sub ((hL 0).const_mul (p 1)))
          (hq.fun_mul (diffAt_coord 2 x)),
        pc_sub μ ((hL 1).const_mul (p 0)) ((hL 0).const_mul (p 1)),
        pc_smul μ (p 0) (hL 1), pc_smul μ (p 1) (hL 0), hmul_q 2]
    simp only [Fin.sum_univ_three, mat3_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring

private theorem partialCoord_R_p (Q : ℝ) (x p : Fin 3 → ℝ) (μ i : Fin 3) :
    partialCoord μ (fun q ↦ commLRLVector Q x q i) p =
      (∑ k : Fin 3, !![0, commAngularMomentum x p 2, -commAngularMomentum x p 1;
        -commAngularMomentum x p 2, 0, commAngularMomentum x p 0;
        commAngularMomentum x p 1, -commAngularMomentum x p 0, 0] i k *
        (if k = μ then 1 else 0)) +
      (∑ k : Fin 3, !![0, -p 2, p 1; p 2, 0, -p 0; -p 1, p 0, 0] i k *
        partialCoord μ (fun q ↦ commAngularMomentum x q k) p) := by
  have hL : ∀ k : Fin 3, DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ commAngularMomentum x q k) p :=
    fun k ↦ by
      fin_cases k <;> simp only [commAngularMomentum, cross_apply]
      · exact ((diffAt_coord 2 p).const_mul _).fun_sub ((diffAt_coord 1 p).const_mul _)
      · exact ((diffAt_coord 0 p).const_mul _).fun_sub ((diffAt_coord 2 p).const_mul _)
      · exact ((diffAt_coord 1 p).const_mul _).fun_sub ((diffAt_coord 0 p).const_mul _)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hc0 : (fun q ↦ commLRLVector Q x q 0) = fun q ↦
        q 1 * commAngularMomentum x q 2 - q 2 * commAngularMomentum x q 1 +
          (Q / Real.sqrt (∑ k : Fin 3, x k ^ 2)) * x 0 := by
      ext q; simp [commLRLVector, commAngularMomentum, cross_apply]
    rw [hc0,
        pc_add μ (((diffAt_coord 1 p).fun_mul (hL 2)).fun_sub ((diffAt_coord 2 p).fun_mul (hL 1)))
          (differentiableAt_const _), partialCoord_const, add_zero,
        pc_sub μ ((diffAt_coord 1 p).fun_mul (hL 2)) ((diffAt_coord 2 p).fun_mul (hL 1)),
        pc_mul μ (diffAt_coord 1 p) (hL 2), pc_mul μ (diffAt_coord 2 p) (hL 1)]
    simp only [partialCoord_proj, Fin.sum_univ_three, mat3_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]
    ring
  · have hc1 : (fun q ↦ commLRLVector Q x q 1) = fun q ↦
        q 2 * commAngularMomentum x q 0 - q 0 * commAngularMomentum x q 2 +
          (Q / Real.sqrt (∑ k : Fin 3, x k ^ 2)) * x 1 := by
      ext q; simp [commLRLVector, commAngularMomentum, cross_apply]
    rw [hc1,
        pc_add μ (((diffAt_coord 2 p).fun_mul (hL 0)).fun_sub ((diffAt_coord 0 p).fun_mul (hL 2)))
          (differentiableAt_const _), partialCoord_const, add_zero,
        pc_sub μ ((diffAt_coord 2 p).fun_mul (hL 0)) ((diffAt_coord 0 p).fun_mul (hL 2)),
        pc_mul μ (diffAt_coord 2 p) (hL 0), pc_mul μ (diffAt_coord 0 p) (hL 2)]
    simp only [partialCoord_proj, Fin.sum_univ_three, mat3_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]
    ring
  · have hc2 : (fun q ↦ commLRLVector Q x q 2) = fun q ↦
        q 0 * commAngularMomentum x q 1 - q 1 * commAngularMomentum x q 0 +
          (Q / Real.sqrt (∑ k : Fin 3, x k ^ 2)) * x 2 := by
      ext q; simp [commLRLVector, commAngularMomentum, cross_apply]
    rw [hc2,
        pc_add μ (((diffAt_coord 0 p).fun_mul (hL 1)).fun_sub ((diffAt_coord 1 p).fun_mul (hL 0)))
          (differentiableAt_const _), partialCoord_const, add_zero,
        pc_sub μ ((diffAt_coord 0 p).fun_mul (hL 1)) ((diffAt_coord 1 p).fun_mul (hL 0)),
        pc_mul μ (diffAt_coord 0 p) (hL 1), pc_mul μ (diffAt_coord 1 p) (hL 0)]
    simp only [partialCoord_proj, Fin.sum_univ_three, mat3_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]
    ring

private theorem differentiableAt_rot_vec {V : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ}
    {x p : Fin 3 → ℝ} (lam : ℝ) (i : Fin 3)
    (hV : ∀ k : Fin 3, DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ V z.1 z.2 k) (x, p)) :
    DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ (lambdaRhoInv lam z.2 *ᵥ V z.1 z.2) i) (x, p) := by
  have hfun : (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ (lambdaRhoInv lam z.2 *ᵥ V z.1 z.2) i) =
      fun z ↦ ∑ k : Fin 3, lambdaRhoInv lam z.2 i k * V z.1 z.2 k := by
    ext z; simp [mulVec, dotProduct]
  rw [hfun]
  refine DifferentiableAt.fun_sum fun k _ ↦ ?_
  have hrho_k : DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ lambdaRhoInv lam z.2 i k) (x, p) :=
    show DifferentiableAt ℝ ((fun q ↦ lambdaRhoInv lam q i k) ∘ Prod.snd) (x, p) from
      (differentiableAt_lambdaRhoInv lam i k p).comp (x, p) differentiableAt_snd
  exact hrho_k.fun_mul (hV k)

private theorem pull_deformedL (lam : ℝ) (i : Fin 3) :
    (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      deformedAngularMomentum lam (lambdaRho lam z.2 *ᵥ z.1) (lambdaRho lam z.2 *ᵥ z.2) i) =
      fun z ↦ commAngularMomentum z.1 z.2 i := by
  ext ⟨u, v⟩; rw [deformedAngularMomentum_eq_comm_darboux,
    (darboux_inv_pair lam u v).1, (darboux_inv_pair lam u v).2]

private theorem pull_deformedR (lam Q : ℝ) (i : Fin 3) :
    (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      deformedLRLVector lam Q (lambdaRho lam z.2 *ᵥ z.1) (lambdaRho lam z.2 *ᵥ z.2) i) =
      fun z ↦ commLRLVector Q z.1 z.2 i := by
  ext ⟨u, v⟩; rw [deformedLRLVector_eq_comm_darboux,
    (darboux_inv_pair lam u v).1, (darboux_inv_pair lam u v).2]

private theorem pull_keplerH (lam m Q : ℝ) :
    (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      lambdaKeplerHamiltonian m Q (lambdaRho lam z.2 *ᵥ z.1) (lambdaRho lam z.2 *ᵥ z.2)) =
      fun z ↦ lambdaKeplerHamiltonian m Q z.1 z.2 := by
  ext ⟨u, v⟩; simp only [lambdaKeplerHamiltonian, lambdaRho_eq_zRotation, zRotationMatrix_sum_sq]

private theorem lambdaDarbouxX_ne_zero (lam : ℝ) {x p : Fin 3 → ℝ} (hx : x ≠ 0) :
    lambdaDarbouxX lam x p ≠ 0 := by
  intro h0
  apply hx
  rw [← lambdaDarboux_inv_x lam x p, h0, mulVec_zero]

private theorem liePoissonBracket_kepler_darboux_reduce (lam : ℝ)
    {F G F₀ G₀ : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ} {x p : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F (x, p)) (hG : DifferentiableAt ℝ G (x, p))
    (hF_pull : (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      F (lambdaRho lam z.2 *ᵥ z.1, lambdaRho lam z.2 *ᵥ z.2)) = F₀)
    (hG_pull : (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
      G (lambdaRho lam z.2 *ᵥ z.1, lambdaRho lam z.2 *ᵥ z.2)) = G₀) :
    liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam) F G x p =
      commPoissonBracket F₀ G₀ (lambdaDarbouxX lam x p) (lambdaDarbouxP lam p) := by
  have hx_eq : x = lambdaRho lam (lambdaDarbouxP lam p) *ᵥ lambdaDarbouxX lam x p :=
    (lambdaDarboux_inv_x lam x p).symm
  have hp_eq : p = lambdaRho lam (lambdaDarbouxP lam p) *ᵥ lambdaDarbouxP lam p :=
    (lambdaDarboux_inv_p lam p).symm
  have hF' : DifferentiableAt ℝ F
      (lambdaRho lam (lambdaDarbouxP lam p) *ᵥ lambdaDarbouxX lam x p,
       lambdaRho lam (lambdaDarbouxP lam p) *ᵥ lambdaDarbouxP lam p) := by
    rwa [← hx_eq, ← hp_eq]
  have hG' : DifferentiableAt ℝ G
      (lambdaRho lam (lambdaDarbouxP lam p) *ᵥ lambdaDarbouxX lam x p,
       lambdaRho lam (lambdaDarbouxP lam p) *ᵥ lambdaDarbouxP lam p) := by
    rwa [← hx_eq, ← hp_eq]
  have h_eq : liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam) F G x p =
      liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam) F G
        (lambdaRho lam (lambdaDarbouxP lam p) *ᵥ lambdaDarbouxX lam x p)
        (lambdaRho lam (lambdaDarbouxP lam p) *ᵥ lambdaDarbouxP lam p) := by
    rw [← hx_eq, ← hp_eq]
  rw [h_eq, liePoissonBracket_eq_commPoissonBracket_comp lam hF' hG', hF_pull, hG_pull]

/-- Conservation of the deformed angular momentum `{L^i, H} = 0` (Eq. (3.35)). -/
theorem deformedAngularMomentum_poisson_comm (lam m Q : ℝ) {x p : Fin 3 → ℝ} (hx : x ≠ 0)
    (i : Fin 3) :
    liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
      (fun z ↦ deformedAngularMomentum lam z.1 z.2 i)
      (fun z ↦ lambdaKeplerHamiltonian m Q z.1 z.2) x p = 0 := by
  have ⟨hH_diff, hL_diff, _⟩ := kepler_functions_differentiableAt m Q (p := p) hx
  have hL_def : DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ deformedAngularMomentum lam z.1 z.2 i) (x, p) :=
    differentiableAt_rot_vec lam i hL_diff
  rw [liePoissonBracket_kepler_darboux_reduce lam
    hL_def hH_diff (pull_deformedL lam i) (pull_keplerH lam m Q)]
  have hX_ne := lambdaDarbouxX_ne_zero lam (p := p) hx
  generalize lambdaDarbouxX lam x p = X at hX_ne ⊢
  generalize lambdaDarbouxP lam p = P
  rw [commPoissonBracket_def]
  fin_cases i <;>
    simp [Fin.sum_univ_three, partialCoord_L_x, partialCoord_L_p,
      partialCoord_kepler_x m Q hX_ne, partialCoord_kepler_p] <;> ring

/-- Conservation of the deformed Laplace–Runge–Lenz vector `{R^i, H} = 0` at unit mass `m = 1`
under Eq. (3.36) (`R_{(0)} = p × L_{(0)} + Q x / |x|`, Eq. (3.35)). -/
theorem deformedLRLVector_poisson_comm (lam m Q : ℝ) {x p : Fin 3 → ℝ} (hx : x ≠ 0)
    (hm : m = 1) (i : Fin 3) :
    liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
      (fun z ↦ deformedLRLVector lam Q z.1 z.2 i)
      (fun z ↦ lambdaKeplerHamiltonian m Q z.1 z.2) x p = 0 := by
  subst hm
  have ⟨hH_diff, _, hR_diff⟩ := kepler_functions_differentiableAt 1 Q (p := p) hx
  have hR_def : DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ deformedLRLVector lam Q z.1 z.2 i) (x, p) :=
    differentiableAt_rot_vec lam i hR_diff
  rw [liePoissonBracket_kepler_darboux_reduce lam
    hR_def hH_diff (pull_deformedR lam Q i) (pull_keplerH lam 1 Q)]
  have hX_ne := lambdaDarbouxX_ne_zero lam (p := p) hx
  generalize lambdaDarbouxX lam x p = X at hX_ne ⊢
  generalize lambdaDarbouxP lam p = P
  have hr2_pos := sum_sq_pos_of_ne_zero hX_ne
  have hr_pos : 0 < Real.sqrt (∑ k : Fin 3, X k ^ 2) := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : Real.sqrt (∑ k : Fin 3, X k ^ 2) ^ 2 = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := by
    rw [Real.sq_sqrt (le_of_lt hr2_pos), Fin.sum_univ_three]
  generalize hr_def : Real.sqrt (∑ k : Fin 3, X k ^ 2) = r at hr_pos hr_sq ⊢
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  fin_cases i <;>
    (rw [commPoissonBracket_def]
     simp only [partialCoord_R_x Q hX_ne, partialCoord_R_p,
       partialCoord_L_x, partialCoord_L_p, partialCoord_kepler_x 1 Q hX_ne, partialCoord_kepler_p]
     rw [hr_def]
     simp [Fin.sum_univ_three, commAngularMomentum, cross_apply]
     field_simp [hr_ne]; ring_nf; rw [hr_sq]; ring)

/-- Orthogonality of the deformed angular momentum and deformed Laplace–Runge–Lenz vector:
`L · R = 0` (Eq. (3.38)). -/
theorem deformed_L_dot_R_eq_zero (lam Q : ℝ) (x p : Fin 3 → ℝ) :
    ∑ i : Fin 3, deformedAngularMomentum lam x p i * deformedLRLVector lam Q x p i = 0 := by
  simp only [deformedAngularMomentum, deformedLRLVector, lambdaRhoInv_eq_zRotation,
    zRotationMatrix_dotProduct]
  simp [commAngularMomentum, commLRLVector, cross_apply, Fin.sum_univ_three]; ring

/-- Repaired magnitude relation for the deformed Laplace–Runge–Lenz vector (Eq. (3.38)) under
Eq. (3.36) (`R_{(0)} = p × L_{(0)} + Q x / |x|`):
`|R|^2 = Q^2 + 2 m |L|^2 H - 2 (m - 1) (Q / |x|) |L|^2` (agreeing with `Q^2 + 2 |L|^2 H` at `m = 1`,
and without the extraneous factor of `m^2` on `Q^2`). -/
theorem deformed_R_norm_sq (lam m Q : ℝ) {x p : Fin 3 → ℝ} (hx : x ≠ 0) (hm : m ≠ 0) :
    ∑ i : Fin 3, deformedLRLVector lam Q x p i ^ 2 =
      Q ^ 2 +
        2 * m * (∑ i : Fin 3, deformedAngularMomentum lam x p i ^ 2) *
          lambdaKeplerHamiltonian m Q x p -
        2 * (m - 1) * (Q / Real.sqrt (∑ k : Fin 3, x k ^ 2)) *
          (∑ i : Fin 3, deformedAngularMomentum lam x p i ^ 2) := by
  have ⟨hLnorm, _, hRnorm, _⟩ := deformed_LR_norm_and_third lam Q x p
  rw [hLnorm, hRnorm]
  have hr2_pos := sum_sq_pos_of_ne_zero hx
  have hr_pos : 0 < Real.sqrt (∑ k : Fin 3, x k ^ 2) := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : Real.sqrt (∑ k : Fin 3, x k ^ 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [Real.sq_sqrt (le_of_lt hr2_pos), Fin.sum_univ_three]
  generalize hr_def : Real.sqrt (∑ k : Fin 3, x k ^ 2) = r at hr_pos hr_sq ⊢
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  simp only [commLRLVector, commAngularMomentum, lambdaKeplerHamiltonian,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hr_def]
  simp [cross_apply, Fin.sum_univ_three]
  field_simp [hr_ne, hm]; ring_nf; rw [hr_sq]; ring

/-- Concrete counterexample to Eq. (3.38) (`|R|^2 = Q^2 m^2 + 2 m |L|^2 H`) at
`m = 2, Q = 1, lam = 0`, `x = (1, 0, 0)`, `p = (0, 1, 0)`, where `|R|^2 = 4 ≠ 7`. -/
theorem lambda_eq338_mass_sq_counterexample :
    ∃ (lam m Q : ℝ) (x p : Fin 3 → ℝ),
      x ≠ 0 ∧ m ≠ 0 ∧
      ∑ i : Fin 3, deformedLRLVector lam Q x p i ^ 2 ≠
        Q ^ 2 * m ^ 2 +
          2 * m * (∑ i : Fin 3, deformedAngularMomentum lam x p i ^ 2) *
            lambdaKeplerHamiltonian m Q x p := by
  refine ⟨0, 2, 1, ![1, 0, 0], ![0, 1, 0], ?_, by norm_num, ?_⟩
  · intro h; have h0 := congr_fun h 0; simp at h0
  · simp [deformedLRLVector, deformedAngularMomentum, commLRLVector, commAngularMomentum,
      lambdaKeplerHamiltonian, lambdaRhoInv, cross_apply, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num

private theorem leviCivita3_val (i j k : Fin 3) :
    leviCivita3 i j k =
      if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
      else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then -1
      else 0 := rfl

/-- Full deformed Poisson bracket algebra of `L` and `R` (Eq. (3.39)):
`{L^i, L^j} = ε^{ijk} L^k`, `{R^i, L^j} = ε^{ijk} R^k`, and under Eq. (3.36)
`{R^i, R^j} = (-2 m H + 2 (m - 1) Q / |x|) ε^{ijk} L^k` (agreeing with Eq. (3.39) at `m = 1`). -/
theorem deformed_LR_poisson_algebra (lam m Q : ℝ) {x p : Fin 3 → ℝ} (hx : x ≠ 0) (hm : m ≠ 0) :
    (∀ i j : Fin 3,
      liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
        (fun z ↦ deformedAngularMomentum lam z.1 z.2 i)
        (fun z ↦ deformedAngularMomentum lam z.1 z.2 j) x p =
      ∑ k : Fin 3, leviCivita3 i j k * deformedAngularMomentum lam x p k) ∧
    (∀ i j : Fin 3,
      liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
        (fun z ↦ deformedLRLVector lam Q z.1 z.2 i)
        (fun z ↦ deformedAngularMomentum lam z.1 z.2 j) x p =
      ∑ k : Fin 3, leviCivita3 i j k * deformedLRLVector lam Q x p k) ∧
    (∀ i j : Fin 3,
      liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
        (fun z ↦ deformedLRLVector lam Q z.1 z.2 i)
        (fun z ↦ deformedLRLVector lam Q z.1 z.2 j) x p =
      (-2 * m * lambdaKeplerHamiltonian m Q x p +
        2 * (m - 1) * Q / Real.sqrt (∑ k : Fin 3, x k ^ 2)) *
        ∑ k : Fin 3, leviCivita3 i j k * deformedAngularMomentum lam x p k) := by
  have ⟨_, hL_diff, hR_diff⟩ := kepler_functions_differentiableAt m Q (p := p) hx
  have hL_def : ∀ k : Fin 3, DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ deformedAngularMomentum lam z.1 z.2 k) (x, p) :=
    fun k ↦ differentiableAt_rot_vec lam k hL_diff
  have hR_def : ∀ k : Fin 3, DifferentiableAt ℝ
      (fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ deformedLRLVector lam Q z.1 z.2 k) (x, p) :=
    fun k ↦ differentiableAt_rot_vec lam k hR_diff
  have hH_eq : lambdaKeplerHamiltonian m Q x p =
      lambdaKeplerHamiltonian m Q (lambdaDarbouxX lam x p) (lambdaDarbouxP lam p) := by
    simp only [lambdaKeplerHamiltonian, lambdaDarbouxX, lambdaDarbouxP,
      lambdaRhoInv_eq_zRotation, zRotationMatrix_sum_sq]
  have hx_norm : ∑ k : Fin 3, x k ^ 2 = ∑ k : Fin 3, lambdaDarbouxX lam x p k ^ 2 := by
    simp only [lambdaDarbouxX, lambdaRhoInv_eq_zRotation, zRotationMatrix_sum_sq]
  have hL_eq : deformedAngularMomentum lam x p =
      commAngularMomentum (lambdaDarbouxX lam x p) (lambdaDarbouxP lam p) :=
    deformedAngularMomentum_eq_comm_darboux lam x p
  have hR_eq : deformedLRLVector lam Q x p =
      commLRLVector Q (lambdaDarbouxX lam x p) (lambdaDarbouxP lam p) :=
    deformedLRLVector_eq_comm_darboux lam Q x p
  have hX_ne := lambdaDarbouxX_ne_zero lam (p := p) hx
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [liePoissonBracket_kepler_darboux_reduce lam
      (hL_def i) (hL_def j) (pull_deformedL lam i) (pull_deformedL lam j), hL_eq]
    generalize lambdaDarbouxX lam x p = X
    generalize lambdaDarbouxP lam p = P
    fin_cases i <;> fin_cases j <;>
      (rw [commPoissonBracket_def]
       simp only [Fin.sum_univ_three, partialCoord_L_x, partialCoord_L_p]
       simp [leviCivita3_val, commAngularMomentum, cross_apply]; ring)
  · rw [liePoissonBracket_kepler_darboux_reduce lam
      (hR_def i) (hL_def j) (pull_deformedR lam Q i) (pull_deformedL lam j), hR_eq]
    generalize lambdaDarbouxX lam x p = X at hX_ne ⊢
    generalize lambdaDarbouxP lam p = P
    have hr2_pos := sum_sq_pos_of_ne_zero hX_ne
    have hr_pos : 0 < Real.sqrt (∑ k : Fin 3, X k ^ 2) := Real.sqrt_pos.mpr hr2_pos
    have hr_sq : Real.sqrt (∑ k : Fin 3, X k ^ 2) ^ 2 = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hr2_pos), Fin.sum_univ_three]
    generalize hr_def : Real.sqrt (∑ k : Fin 3, X k ^ 2) = r at hr_pos hr_sq ⊢
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    fin_cases i <;> fin_cases j <;>
      (rw [commPoissonBracket_def]
       simp only [partialCoord_R_x Q hX_ne, partialCoord_R_p, partialCoord_L_x, partialCoord_L_p]
       simp only [commLRLVector, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
       rw [hr_def]
       simp [leviCivita3_val, commAngularMomentum, cross_apply, Fin.sum_univ_three]
       field_simp [hr_ne]; ring_nf)
  · rw [liePoissonBracket_kepler_darboux_reduce lam
      (hR_def i) (hR_def j) (pull_deformedR lam Q i) (pull_deformedR lam Q j),
      hH_eq, hx_norm, hL_eq]
    generalize lambdaDarbouxX lam x p = X at hX_ne ⊢
    generalize lambdaDarbouxP lam p = P
    have hr2_pos := sum_sq_pos_of_ne_zero hX_ne
    have hr_pos : 0 < Real.sqrt (∑ k : Fin 3, X k ^ 2) := Real.sqrt_pos.mpr hr2_pos
    have hr_sq : Real.sqrt (∑ k : Fin 3, X k ^ 2) ^ 2 = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hr2_pos), Fin.sum_univ_three]
    generalize hr_def : Real.sqrt (∑ k : Fin 3, X k ^ 2) = r at hr_pos hr_sq ⊢
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    fin_cases i <;> fin_cases j <;>
      (rw [commPoissonBracket_def]
       simp only [lambdaKeplerHamiltonian, partialCoord_R_x Q hX_ne,
         partialCoord_R_p, partialCoord_L_x, partialCoord_L_p]
       rw [hr_def]
       simp [leviCivita3_val, commAngularMomentum, cross_apply, Fin.sum_univ_three]
       field_simp [hr_ne, hm]; ring_nf)
    all_goals (rw [hr_sq]; ring)

/-- Exact Eq. (3.39) bracket `{R^i, R^j} = -2 H ε^{ijk} L^k` at unit mass `m = 1`. -/
theorem deformed_RR_poisson_unit_mass (lam Q : ℝ) {x p : Fin 3 → ℝ} (hx : x ≠ 0) (i j : Fin 3) :
    liePoissonBracket (lambdaStructureConstants lam) (lambdaGamma lam)
      (fun z ↦ deformedLRLVector lam Q z.1 z.2 i)
      (fun z ↦ deformedLRLVector lam Q z.1 z.2 j) x p =
    -2 * 1 * lambdaKeplerHamiltonian 1 Q x p *
      ∑ k : Fin 3, leviCivita3 i j k * deformedAngularMomentum lam x p k := by
  simpa using (deformed_LR_poisson_algebra lam 1 Q hx one_ne_zero).2.2 i j

end Papers.arxiv_2412_10247
