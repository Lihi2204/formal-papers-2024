module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colby C. Merrill, Jackson Kulik, Dmitry
   Savransky, "Generation of Energy-Optimal Low-Thrust Forced Periodic Trajectories in the
   CR3BP", arXiv:2411.11615, https://arxiv.org/abs/2411.11615. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2411_11615.AugmentedTPBVP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Energy-Limited Forced Periodic Reachable Hyperellipsoid, Semi-Axes, and Along-Track Modes

This module formalizes the forced periodic trajectory specialization (`δx_f = δx₀`), the `6 × 6`
periodic energy matrix `E*`, its symmetric positive semi-definite and spectral properties, the
hyperellipsoidal energy-limited reachable set and its eigenpair semi-axes `aᵢ = √(2 J* / γᵢ) wᵢ`,
the thrust-constrained maximum energy bound `J* = (1 / 2) u_max² (tf - t₀)`, the zero-energy
along-track phase shift mode along periodic CR3BP orbits, and the non-periodicity of costates
versus periodicity of states, following Sections 2.1, 3, and 4 of C. C. Merrill, J. Kulik, and
D. Savransky, *Generation of Energy-Optimal Low-Thrust forced periodic trajectories in the CR3BP*
(`arXiv:2411.11615`).

## Main declarations

- `Papers.«arxiv-2411.11615».periodicBoundaryFold`,
  `Papers.«arxiv-2411.11615».periodicEnergyMatrix`,
  `Papers.«arxiv-2411.11615».isSymm_periodicEnergyMatrix`,
  `Papers.«arxiv-2411.11615».posSemidef_periodicEnergyMatrix`,
  `Papers.«arxiv-2411.11615».energyCost_eq_periodicEnergyMatrix`: restriction of the `12 × 12`
  boundary-value energy matrix `E` to the forced periodic subspace `δx_f = δx₀`, yielding the
  symmetric positive semi-definite `6 × 6` matrix `E* = [I₆ I₆] E [I₆ I₆]ᵀ`.
- `Papers.«arxiv-2411.11615».forcedPeriodicReachableSet`,
  `Papers.«arxiv-2411.11615».eigenvalues_nonneg_of_posSemidef`,
  `Papers.«arxiv-2411.11615».mem_forcedPeriodicReachableSet_iff_eigenbasis`,
  `Papers.«arxiv-2411.11615».convex_forcedPeriodicReachableSet`,
  `Papers.«arxiv-2411.11615».norm_le_of_mem_forcedPeriodicReachableSet_of_posDef`:
  hyperellipsoidal energy-limited reachable set `{δx₀ | (1 / 2) δx₀ᵀ E* δx₀ ≤ J*}`, orthogonal
  eigenbasis quadratic representation, convexity, and boundedness on positive-definite modes.
- `Papers.«arxiv-2411.11615».reachableSemiAxis`,
  `Papers.«arxiv-2411.11615».energy_reachableSemiAxis`,
  `Papers.«arxiv-2411.11615».mem_forcedPeriodicReachableSet_reachableSemiAxis`,
  `Papers.«arxiv-2411.11615».norm_reachableSemiAxis`,
  `Papers.«arxiv-2411.11615».norm_reachableSemiAxis_anti`: semi-axis vectors
  `aᵢ = √(2 J* / γᵢ) wᵢ` along eigenpairs `(γᵢ, wᵢ)` of `E*`.
- `Papers.«arxiv-2411.11615».thrustEnergyBound`,
  `Papers.«arxiv-2411.11615».energyCost_le_thrustEnergyBound`: maximum specific energy
  `J* = (1 / 2) u_max² (tf - t₀)` under uniform thrust magnitude bound `‖u(t)‖ ≤ u_max`.
- `Papers.«arxiv-2411.11615».alongTrack_zero_energy_mode`,
  `Papers.«arxiv-2411.11615».synodicCircularOrbit_alongTrack_zero_energy_mode`,
  `Papers.«arxiv-2411.11615».terminalCostateJump`,
  `Papers.«arxiv-2411.11615».augCostate_terminal_sub_init_eq`: zero-energy along-track phase shift
  eigenvector `F(x₀)` of `E*` along periodic CR3BP reference orbits, and terminal costate jump
  demonstrating that forced periodic orbits close in state (`δx_f = δx₀`) without requiring
  costate periodicity (`δλ_f ≠ δλ₀`).

## Source correspondence

From `main.tex` (`arXiv:2411.11615`):
- Section 2.1, Equations (19)–(20) (`main.tex`, lines 246–257): periodic energy matrix
  `periodicEnergyMatrix` (`E*`) and forced periodic cost `energyCost_eq_periodicEnergyMatrix`.
- Section 2.1, Equations (21)–(22) (`main.tex`, lines 258–269, `\label{eq:semiaxes}`):
  energy-limited reachable hyperellipsoid `forcedPeriodicReachableSet`, spectral decomposition
  `mem_forcedPeriodicReachableSet_iff_eigenbasis`, and semi-axis vectors `reachableSemiAxis`.
- Section 3.2, Equation (23) (`main.tex`, lines 308–312): thrust-constrained energy bound
  `thrustEnergyBound` and `energyCost_le_thrustEnergyBound`.
- Section 3.2 & Section 4 (`main.tex`, lines 331, 355, 369, 386): zero-energy along-track
  eigenmode `alongTrack_zero_energy_mode` / `synodicCircularOrbit_alongTrack_zero_energy_mode` and
  state-vs-costate periodicity `augCostate_terminal_sub_init_eq`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2411_11615

private lemma sum_fin_twelve' (f : Fin 12 → ℝ) :
    (∑ k : Fin 12, f k) =
      (∑ i : Fin 6, f (Fin.castAdd 6 i)) + ∑ i : Fin 6, f (Fin.natAdd 6 i) :=
  @Fin.sum_univ_add ℝ _ 6 6 f

private lemma toEuclideanLin_mul' {m n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) (v : EuclideanSpace ℝ k) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, WithLp.ofLp_toLp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _

private lemma toEuclideanLin_add' {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_sub' {m n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma inner_toEuclideanLin_transpose' {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    ⟪Aᵀ.toEuclideanLin u, v⟫ = ⟪u, A.toEuclideanLin v⟫ := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuousOn_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hstep : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have hsum_int := IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (∑ i ∈ s, f i) = fun t ↦ ∑ i ∈ s, f i t := by
      ext t
      exact Finset.sum_apply t s f
    rw [hfun] at hsum_int
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hsum_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Forced Periodic Trajectory Restriction & Periodic Energy Matrix `E*` -/

/-- Twelve-by-six periodic boundary folding matrix `[I₆; I₆]` whose transpose `[I₆ I₆]` enforces
`δx_f = δx₀`. -/
def periodicBoundaryFold : Matrix (Fin 12) (Fin 6) ℝ :=
  Matrix.of <| @Fin.addCases 6 6 (fun _ ↦ Fin 6 → ℝ)
    (fun i j ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ) i j)
    (fun i j ↦ (1 : Matrix (Fin 6) (Fin 6) ℝ) i j)

@[simp, grind =]
theorem periodicBoundaryFold_castAdd (i j : Fin 6) :
    periodicBoundaryFold (Fin.castAdd 6 i) j = (1 : Matrix (Fin 6) (Fin 6) ℝ) i j := by
  rw [periodicBoundaryFold, Matrix.of_apply, Fin.addCases_left]

@[grind =]
theorem periodicBoundaryFold_natAdd (i j : Fin 6) :
    periodicBoundaryFold (Fin.natAdd 6 i) j = (1 : Matrix (Fin 6) (Fin 6) ℝ) i j := by
  rw [periodicBoundaryFold, Matrix.of_apply, Fin.addCases_right]

/-- Applying `periodicBoundaryFold` to `δx₀` produces the periodic boundary pair `[δx₀ᵀ, δx₀ᵀ]ᵀ`.
-/
@[simp, grind =]
theorem periodicBoundaryFold_toEuclideanLin (dx₀ : EuclideanSpace ℝ (Fin 6)) :
    periodicBoundaryFold.toEuclideanLin dx₀ = stackStateCostate dx₀ dx₀ := by
  ext k
  revert k
  refine (@Fin.addCases 6 6 (fun k ↦ periodicBoundaryFold.toEuclideanLin dx₀ k =
      stackStateCostate dx₀ dx₀ k) (fun i ↦ ?_) (fun i ↦ ?_))
  · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.one_apply]
  · simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      periodicBoundaryFold_natAdd, stackStateCostate_natAdd, Matrix.one_apply]
    simp

/-- Six-by-six periodic energy matrix `E* = [I₆ I₆] E [I₆ I₆]ᵀ` governing the linearized energy
cost `J = (1 / 2) δx₀ᵀ E* δx₀` of forced periodic trajectories (`δx_f = δx₀`). -/
def periodicEnergyMatrix (E : Matrix (Fin 12) (Fin 12) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  periodicBoundaryFoldᵀ * E * periodicBoundaryFold

/-- Entrywise block-sum formula `E* = E₀₀ + E₀₁ + E₁₀ + E₁₁` for `periodicEnergyMatrix`. -/
theorem periodicEnergyMatrix_apply (E : Matrix (Fin 12) (Fin 12) ℝ) (i j : Fin 6) :
    periodicEnergyMatrix E i j =
      E (Fin.castAdd 6 i) (Fin.castAdd 6 j) + E (Fin.castAdd 6 i) (Fin.natAdd 6 j) +
        E (Fin.natAdd 6 i) (Fin.castAdd 6 j) + E (Fin.natAdd 6 i) (Fin.natAdd 6 j) := by
  simp only [periodicEnergyMatrix, Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_fin_twelve']
  simp_rw [sum_fin_twelve']
  simp only [periodicBoundaryFold_castAdd, periodicBoundaryFold_natAdd, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Symmetry of `periodicEnergyMatrix E` whenever `E` is symmetric. -/
theorem isSymm_periodicEnergyMatrix {E : Matrix (Fin 12) (Fin 12) ℝ} (hE : E.IsSymm) :
    (periodicEnergyMatrix E).IsSymm := by
  calc
    (periodicEnergyMatrix E)ᵀ =
        periodicBoundaryFoldᵀ * Eᵀ * periodicBoundaryFoldᵀᵀ := by
      simp [periodicEnergyMatrix, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = periodicEnergyMatrix E := by
      rw [hE, Matrix.transpose_transpose, periodicEnergyMatrix]

/-- Positive semi-definiteness of `periodicEnergyMatrix E` whenever `E` is positive semi-definite.
-/
theorem posSemidef_periodicEnergyMatrix {E : Matrix (Fin 12) (Fin 12) ℝ} (hE : E.PosSemidef) :
    (periodicEnergyMatrix E).PosSemidef := by
  simpa [periodicEnergyMatrix, Matrix.star_eq_conjTranspose] using
    hE.conjTranspose_mul_mul_same periodicBoundaryFold

/-- **Linearized energy cost of forced periodic trajectories.** When `δx_f = δx₀` and
`δy₀ = K [δx₀ᵀ, δx₀ᵀ]ᵀ`, `J = (1 / 2) ⟪δx₀, E* δx₀⟫`. -/
theorem energyCost_eq_periodicEnergyMatrix
    {Φ : ℝ → Matrix (Fin 12) (Fin 12) ℝ} {t₀ tf : ℝ}
    (hint : ∀ i j : Fin 12,
      IntervalIntegrable (fun t ↦ ((stmLamVelY (Φ t))ᵀ * stmLamVelY (Φ t)) i j) volume t₀ tf)
    (dx₀ : EuclideanSpace ℝ (Fin 6)) :
    let dy₀ := (tpbvpBoundaryMap (Φ tf)).toEuclideanLin (stackStateCostate dx₀ dx₀)
    let E := boundaryEnergyMatrix (Φ tf) (augmentedCostGramian Φ t₀ tf)
    energyCost (fun t ↦ -augVelocityCostate ((Φ t).toEuclideanLin dy₀)) t₀ tf =
      (1 / 2 : ℝ) * ⟪dx₀, (periodicEnergyMatrix E).toEuclideanLin dx₀⟫ := by
  dsimp only
  rw [energyCost_eq_boundaryEnergyMatrix hint dx₀ dx₀]
  congr 1
  rw [← periodicBoundaryFold_toEuclideanLin dx₀, ← Matrix.transpose_transpose periodicBoundaryFold,
    inner_toEuclideanLin_transpose', Matrix.transpose_transpose]
  simp only [periodicEnergyMatrix, Matrix.mul_assoc, toEuclideanLin_mul']

/-! ### 2. Hyperellipsoidal Energy-Limited Reachable Set & Eigenpair Semi-Axes -/

/-- Six-dimensional energy-limited forced periodic reachable set
`{δx₀ ∈ ℝ⁶ | (1 / 2) δx₀ᵀ E* δx₀ ≤ J*}` of initial state perturbations returnable in one
reference period with linearized energy cost at most `J*`. -/
def forcedPeriodicReachableSet
    (E_star : Matrix (Fin 6) (Fin 6) ℝ) (J_star : ℝ) :
    Set (EuclideanSpace ℝ (Fin 6)) :=
  {dx₀ | (1 / 2 : ℝ) * ⟪dx₀, E_star.toEuclideanLin dx₀⟫ ≤ J_star}

/-- Characterization of membership in `forcedPeriodicReachableSet`. -/
@[simp, grind =]
theorem mem_forcedPeriodicReachableSet_iff
    (E_star : Matrix (Fin 6) (Fin 6) ℝ) (J_star : ℝ) (dx₀ : EuclideanSpace ℝ (Fin 6)) :
    dx₀ ∈ forcedPeriodicReachableSet E_star J_star ↔
      (1 / 2 : ℝ) * ⟪dx₀, E_star.toEuclideanLin dx₀⟫ ≤ J_star := Iff.rfl

/-- Every eigenvalue of a real symmetric positive semi-definite matrix `E*` is nonnegative. -/
theorem eigenvalues_nonneg_of_posSemidef {E_star : Matrix (Fin 6) (Fin 6) ℝ}
    (hE : E_star.PosSemidef) (i : Fin 6) :
    0 ≤ hE.isHermitian.eigenvalues i :=
  (hE.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hE) i

/-- Orthogonal eigenbasis diagonalization of the quadratic energy form `⟪dx₀, E* dx₀⟫`. -/
theorem inner_toEuclideanLin_eq_sum_eigenvalues {E_star : Matrix (Fin 6) (Fin 6) ℝ}
    (hE : E_star.IsHermitian) (dx₀ : EuclideanSpace ℝ (Fin 6)) :
    ⟪dx₀, E_star.toEuclideanLin dx₀⟫ =
      ∑ i : Fin 6, hE.eigenvalues i * (hE.eigenvectorBasis.repr dx₀ i) ^ 2 := by
  have hrepr :
      ∑ i : Fin 6, hE.eigenvectorBasis.repr dx₀ i • hE.eigenvectorBasis i = dx₀ :=
    hE.eigenvectorBasis.sum_repr dx₀
  calc
    ⟪dx₀, E_star.toEuclideanLin dx₀⟫ =
        ⟪∑ i : Fin 6, hE.eigenvectorBasis.repr dx₀ i • hE.eigenvectorBasis i,
          E_star.toEuclideanLin
            (∑ i : Fin 6, hE.eigenvectorBasis.repr dx₀ i • hE.eigenvectorBasis i)⟫ := by
      rw [hrepr]
    _ = ∑ i : Fin 6, hE.eigenvalues i * ‖hE.eigenvectorBasis.repr dx₀ i‖ ^ 2 := by
      simpa using hE.inner_toEuclideanLin_sum_smul_eigenvectorBasis
        (fun i ↦ hE.eigenvectorBasis.repr dx₀ i)
    _ = ∑ i : Fin 6, hE.eigenvalues i * (hE.eigenvectorBasis.repr dx₀ i) ^ 2 := by
      simp [Real.norm_eq_abs, sq_abs]

/-- **Spectral hyperellipsoid characterization.** In the orthonormal eigenbasis of `E*`,
`δx₀` lies in `forcedPeriodicReachableSet E* J*` if and only if
`(1 / 2) ∑ᵢ γᵢ cᵢ² ≤ J*`. -/
theorem mem_forcedPeriodicReachableSet_iff_eigenbasis {E_star : Matrix (Fin 6) (Fin 6) ℝ}
    (hE : E_star.IsHermitian) (J_star : ℝ) (dx₀ : EuclideanSpace ℝ (Fin 6)) :
    dx₀ ∈ forcedPeriodicReachableSet E_star J_star ↔
      (1 / 2 : ℝ) * ∑ i : Fin 6, hE.eigenvalues i * (hE.eigenvectorBasis.repr dx₀ i) ^ 2 ≤
        J_star := by
  rw [mem_forcedPeriodicReachableSet_iff, inner_toEuclideanLin_eq_sum_eigenvalues hE]

/-- Zero perturbation lies in `forcedPeriodicReachableSet E* J*` whenever `0 ≤ J*`. -/
theorem zero_mem_forcedPeriodicReachableSet (E_star : Matrix (Fin 6) (Fin 6) ℝ)
    {J_star : ℝ} (hJ : 0 ≤ J_star) :
    0 ∈ forcedPeriodicReachableSet E_star J_star := by
  simpa using hJ

/-- Central symmetry: `-δx₀` belongs to `forcedPeriodicReachableSet E* J*` whenever `δx₀` does. -/
theorem neg_mem_forcedPeriodicReachableSet (E_star : Matrix (Fin 6) (Fin 6) ℝ) (J_star : ℝ)
    {dx₀ : EuclideanSpace ℝ (Fin 6)} (h : dx₀ ∈ forcedPeriodicReachableSet E_star J_star) :
    -dx₀ ∈ forcedPeriodicReachableSet E_star J_star := by
  simpa [forcedPeriodicReachableSet] using h

/-- Monotonicity of `forcedPeriodicReachableSet` with respect to the energy budget `J*`. -/
theorem mono_forcedPeriodicReachableSet (E_star : Matrix (Fin 6) (Fin 6) ℝ)
    {J₁ J₂ : ℝ} (hJ : J₁ ≤ J₂) :
    forcedPeriodicReachableSet E_star J₁ ⊆ forcedPeriodicReachableSet E_star J₂ :=
  fun _ hx ↦ le_trans hx hJ

/-- **Convexity of the energy-limited reachable hyperellipsoid** when `E*` is positive
semi-definite. -/
theorem convex_forcedPeriodicReachableSet {E_star : Matrix (Fin 6) (Fin 6) ℝ}
    (hE : E_star.PosSemidef) (J_star : ℝ) :
    Convex ℝ (forcedPeriodicReachableSet E_star J_star) := by
  intro x hx y hy a b ha hb hab
  rw [mem_forcedPeriodicReachableSet_iff_eigenbasis hE.isHermitian] at hx hy ⊢
  have heig : ∀ i : Fin 6, 0 ≤ hE.isHermitian.eigenvalues i :=
    eigenvalues_nonneg_of_posSemidef hE
  have hconv_sq : ∀ i : Fin 6,
      (a * hE.isHermitian.eigenvectorBasis.repr x i +
        b * hE.isHermitian.eigenvectorBasis.repr y i) ^ 2 ≤
        a * (hE.isHermitian.eigenvectorBasis.repr x i) ^ 2 +
          b * (hE.isHermitian.eigenvectorBasis.repr y i) ^ 2 := by
    intro i
    have hsq : 0 ≤ a * b *
        (hE.isHermitian.eigenvectorBasis.repr x i - hE.isHermitian.eigenvectorBasis.repr y i) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    calc
      (a * hE.isHermitian.eigenvectorBasis.repr x i +
          b * hE.isHermitian.eigenvectorBasis.repr y i) ^ 2 =
          (a + b) * (a * (hE.isHermitian.eigenvectorBasis.repr x i) ^ 2 +
            b * (hE.isHermitian.eigenvectorBasis.repr y i) ^ 2) -
            a * b * (hE.isHermitian.eigenvectorBasis.repr x i -
              hE.isHermitian.eigenvectorBasis.repr y i) ^ 2 := by ring
      _ ≤ 1 * (a * (hE.isHermitian.eigenvectorBasis.repr x i) ^ 2 +
            b * (hE.isHermitian.eigenvectorBasis.repr y i) ^ 2) - 0 := by
          rw [hab]; linarith
      _ = a * (hE.isHermitian.eigenvectorBasis.repr x i) ^ 2 +
            b * (hE.isHermitian.eigenvectorBasis.repr y i) ^ 2 := by ring
  have hsum : ∑ i : Fin 6, hE.isHermitian.eigenvalues i *
      (hE.isHermitian.eigenvectorBasis.repr (a • x + b • y) i) ^ 2 ≤
      a * (∑ i : Fin 6, hE.isHermitian.eigenvalues i *
          (hE.isHermitian.eigenvectorBasis.repr x i) ^ 2) +
        b * (∑ i : Fin 6, hE.isHermitian.eigenvalues i *
          (hE.isHermitian.eigenvectorBasis.repr y i) ^ 2) := by
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hconv_sq i) (heig i)
    linarith
  have habJ : a * J_star + b * J_star = J_star := by
    calc
      a * J_star + b * J_star = (a + b) * J_star := by ring
      _ = J_star := by rw [hab, one_mul]
  have hmul_a := mul_le_mul_of_nonneg_left hx ha
  have hmul_b := mul_le_mul_of_nonneg_left hy hb
  linarith

/-- **Norm bound on positive-definite modes.** When `E*` is positive definite (`γ_min > 0`),
every `δx₀` in `forcedPeriodicReachableSet E* J*` satisfies `‖δx₀‖ ≤ √(2 J* / γ_min)`. -/
theorem norm_le_of_mem_forcedPeriodicReachableSet_of_posDef
    {E_star : Matrix (Fin 6) (Fin 6) ℝ} (hE : E_star.PosDef)
    {J_star : ℝ} {dx₀ : EuclideanSpace ℝ (Fin 6)}
    (hx : dx₀ ∈ forcedPeriodicReachableSet E_star J_star) :
    let γ_min := Finset.univ.inf' Finset.univ_nonempty hE.isHermitian.eigenvalues
    ‖dx₀‖ ≤ Real.sqrt (2 * J_star / γ_min) := by
  dsimp only
  set γ_min := Finset.univ.inf' Finset.univ_nonempty hE.isHermitian.eigenvalues
  have hγ_pos : 0 < γ_min := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact (hE.isHermitian.posDef_iff_eigenvalues_pos.mp hE) i
  have hnorm_sq : ‖dx₀‖ ^ 2 =
      ∑ i : Fin 6, (hE.isHermitian.eigenvectorBasis.repr dx₀ i) ^ 2 := by
    have h1 := (hE.isHermitian.eigenvectorBasis.repr.norm_map dx₀)
    have h2 : ‖hE.isHermitian.eigenvectorBasis.repr dx₀‖ ^ 2 =
        ∑ i : Fin 6, (hE.isHermitian.eigenvectorBasis.repr dx₀ i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    rw [← h1, h2]
  have hbound : γ_min * ‖dx₀‖ ^ 2 ≤ 2 * J_star := by
    rw [hnorm_sq, Finset.mul_sum]
    have hsum : ∑ i : Fin 6, γ_min * (hE.isHermitian.eigenvectorBasis.repr dx₀ i) ^ 2 ≤
        ∑ i : Fin 6, hE.isHermitian.eigenvalues i *
          (hE.isHermitian.eigenvectorBasis.repr dx₀ i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (Finset.inf'_le hE.isHermitian.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)
    have hx' := (mem_forcedPeriodicReachableSet_iff_eigenbasis hE.isHermitian J_star dx₀).mp hx
    linarith
  have hdiv : ‖dx₀‖ ^ 2 ≤ 2 * J_star / γ_min := (le_div_iff₀' hγ_pos).mpr hbound
  calc
    ‖dx₀‖ = Real.sqrt (‖dx₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg dx₀)).symm
    _ ≤ Real.sqrt (2 * J_star / γ_min) := Real.sqrt_le_sqrt hdiv

/-- Semi-axis vector `aᵢ = √(2 J* / γᵢ) wᵢ` of the reachable hyperellipsoid associated with an
eigenpair `(γᵢ, wᵢ)` of `E*` and energy limit `J*`. -/
noncomputable def reachableSemiAxis
    (J_star γ : ℝ) (w : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  Real.sqrt (2 * J_star / γ) • w

/-- Explicit scaling formula for `reachableSemiAxis`. -/
theorem reachableSemiAxis_def (J_star γ : ℝ) (w : EuclideanSpace ℝ (Fin 6)) :
    reachableSemiAxis J_star γ w = Real.sqrt (2 * J_star / γ) • w := rfl

/-- **Boundary energy saturation of semi-axis vectors.** For a unit eigenvector `w` of `E*` with
eigenvalue `γ > 0` and energy budget `J* ≥ 0`, `a = √(2 J* / γ) w` attains exact energy cost
`(1 / 2) ⟪a, E* a⟫ = J*`. -/
theorem energy_reachableSemiAxis {E_star : Matrix (Fin 6) (Fin 6) ℝ} {J_star γ : ℝ}
    {w : EuclideanSpace ℝ (Fin 6)} (hw_eig : E_star.toEuclideanLin w = γ • w)
    (hw_norm : ‖w‖ = 1) (hγ : 0 < γ) (hJ : 0 ≤ J_star) :
    (1 / 2 : ℝ) *
      ⟪reachableSemiAxis J_star γ w, E_star.toEuclideanLin (reachableSemiAxis J_star γ w)⟫ =
      J_star := by
  have hnonneg : 0 ≤ 2 * J_star / γ := div_nonneg (by linarith) hγ.le
  have hw_inner : ⟪w, w⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
  simp only [reachableSemiAxis, map_smul, hw_eig, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hw_inner, mul_one]
  calc
    (1 / 2 : ℝ) * (Real.sqrt (2 * J_star / γ) * (γ * Real.sqrt (2 * J_star / γ))) =
        (1 / 2 : ℝ) * (Real.sqrt (2 * J_star / γ) ^ 2 * γ) := by ring
    _ = (1 / 2 : ℝ) * ((2 * J_star / γ) * γ) := by rw [Real.sq_sqrt hnonneg]
    _ = J_star := by field_simp [hγ.ne']

/-- Every unit-eigenvector semi-axis vector `aᵢ = √(2 J* / γᵢ) wᵢ` (`γᵢ > 0`, `J* ≥ 0`) belongs
to `forcedPeriodicReachableSet E* J*`. -/
theorem mem_forcedPeriodicReachableSet_reachableSemiAxis
    {E_star : Matrix (Fin 6) (Fin 6) ℝ} {J_star γ : ℝ}
    {w : EuclideanSpace ℝ (Fin 6)} (hw_eig : E_star.toEuclideanLin w = γ • w)
    (hw_norm : ‖w‖ = 1) (hγ : 0 < γ) (hJ : 0 ≤ J_star) :
    reachableSemiAxis J_star γ w ∈ forcedPeriodicReachableSet E_star J_star := by
  rw [mem_forcedPeriodicReachableSet_iff, energy_reachableSemiAxis hw_eig hw_norm hγ hJ]

/-- Euclidean extent `‖aᵢ‖ = √(2 J* / γᵢ)` of a unit-eigenvector semi-axis vector. -/
theorem norm_reachableSemiAxis {J_star γ : ℝ} {w : EuclideanSpace ℝ (Fin 6)}
    (hw_norm : ‖w‖ = 1) :
    ‖reachableSemiAxis J_star γ w‖ = Real.sqrt (2 * J_star / γ) := by
  have hnonneg : 0 ≤ Real.sqrt (2 * J_star / γ) := Real.sqrt_nonneg _
  simp [reachableSemiAxis, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg, hw_norm]

/-- Larger eigenvalues correspond to more expensive directions and smaller semi-axis extents:
for `0 < γ₁ ≤ γ₂` and `0 ≤ J*`, `‖a₂‖ ≤ ‖a₁‖`. -/
theorem norm_reachableSemiAxis_anti {J_star γ₁ γ₂ : ℝ}
    {w₁ w₂ : EuclideanSpace ℝ (Fin 6)}
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (hγ₁ : 0 < γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hJ : 0 ≤ J_star) :
    ‖reachableSemiAxis J_star γ₂ w₂‖ ≤ ‖reachableSemiAxis J_star γ₁ w₁‖ := by
  rw [norm_reachableSemiAxis hw₂, norm_reachableSemiAxis hw₁]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by linarith) hγ₁ hγ₁₂)

/-! ### 3. Thrust-Constrained Maximum Energy Budget -/

/-- Maximum specific control energy `J* = (1 / 2) u_max² (tf - t₀)` available over `[t₀, tf]`
under maximum thrust acceleration `u_max`. -/
noncomputable def thrustEnergyBound (u_max t₀ tf : ℝ) : ℝ :=
  (1 / 2 : ℝ) * u_max ^ 2 * (tf - t₀)

/-- Explicit formula for `thrustEnergyBound`. -/
theorem thrustEnergyBound_def (u_max t₀ tf : ℝ) :
    thrustEnergyBound u_max t₀ tf = (1 / 2 : ℝ) * u_max ^ 2 * (tf - t₀) := rfl

/-- **Thrust-constrained energy bound.** Any admissible thrust acceleration `u` satisfying
`‖u(t)‖ ≤ u_max` across `[t₀, tf]` (`t₀ ≤ tf`) expends energy at most
`J* = (1 / 2) u_max² (tf - t₀)`. -/
theorem energyCost_le_thrustEnergyBound
    {u : ℝ → EuclideanSpace ℝ (Fin 3)} {u_max t₀ tf : ℝ}
    (ht : t₀ ≤ tf)
    (hint : IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume t₀ tf)
    (hbound : ∀ t ∈ Icc t₀ tf, ‖u t‖ ≤ u_max) :
    energyCost u t₀ tf ≤ thrustEnergyBound u_max t₀ tf := by
  rw [energyCost_def, thrustEnergyBound]
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ u_max ^ 2) volume t₀ tf :=
    intervalIntegrable_const
  have hle : ∫ t in t₀..tf, ‖u t‖ ^ 2 ≤ ∫ _ in t₀..tf, u_max ^ 2 := by
    refine intervalIntegral.integral_mono_on ht hint hint_const fun t ht_mem ↦ ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound t ht_mem) 2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

/-! ### 4. Along-Track Zero-Energy Phase Shift Mode & Costate Non-Periodicity -/

/-- Along any natural CR3BP trajectory `x` at a collision-free state, the velocity vector
`v_tan(t) = cr3bpField μ (x t)` solves the linearized variational ODE
`dv_tan/dt = (∂F/∂x)(x(t)) v_tan(t)`. -/
theorem hasDerivAt_cr3bpField_comp_of_natural {μ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {t : ℝ}
    (hcf : IsCollisionFree μ (x t)) (hx : HasDerivAt x (cr3bpField μ (x t)) t) :
    HasDerivAt (fun τ ↦ cr3bpField μ (x τ))
      ((cr3bpJacobianMatrix μ (x t)).toEuclideanLin (cr3bpField μ (x t))) t :=
  (hasFDerivAt_cr3bpField hcf).comp_hasDerivAt t hx

/-- **Zero-energy along-track phase shift mode.** Along any `T`-periodic collision-free natural
CR3BP trajectory `x_ref` (`0 ≤ T`), the initial drift vector `v₀ = cr3bpField μ (x_ref t₀)` has
zero velocity costate along the period, is a null eigenvector of the periodic energy matrix
`E* = periodicEnergyMatrix (boundaryEnergyMatrix (Φ (t₀ + T)) (augmentedCostGramian Φ t₀ (t₀ + T)))`
(`E* v₀ = 0`), and lies in `forcedPeriodicReachableSet E* J*` for every `J* ≥ 0`. -/
theorem alongTrack_zero_energy_mode {μ : ℝ}
    {x_ref : ℝ → EuclideanSpace ℝ (Fin 6)} {t₀ T : ℝ} (hT : 0 ≤ T)
    (hper : x_ref (t₀ + T) = x_ref t₀)
    (hcf : ∀ t ∈ Icc t₀ (t₀ + T), IsCollisionFree μ (x_ref t))
    (hx_deriv : ∀ t ∈ Icc t₀ (t₀ + T), HasDerivAt x_ref (cr3bpField μ (x_ref t)) t)
    {Φ : ℝ → Matrix (Fin 12) (Fin 12) ℝ}
    (hΦ : IsAugmentedSTMOn (fun t ↦ cr3bpJacobianMatrix μ (x_ref t)) t₀ Φ (Icc t₀ (t₀ + T)))
    (hΦ_unit : IsUnit (stmXLam (Φ (t₀ + T)))) :
    let v₀ := cr3bpField μ (x_ref t₀)
    let M := augmentedCostGramian Φ t₀ (t₀ + T)
    let E_star := periodicEnergyMatrix (boundaryEnergyMatrix (Φ (t₀ + T)) M)
    (Φ (t₀ + T)).toEuclideanLin (stackStateCostate v₀ 0) = stackStateCostate v₀ 0 ∧
      E_star.toEuclideanLin v₀ = 0 ∧
      ∀ J_star : ℝ, 0 ≤ J_star → v₀ ∈ forcedPeriodicReachableSet E_star J_star := by
  dsimp only
  let v : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦ cr3bpField μ (x_ref t)
  let dy : ℝ → EuclideanSpace ℝ (Fin 12) := fun t ↦ stackStateCostate (v t) 0
  have hv_deriv : ∀ t ∈ Icc t₀ (t₀ + T),
      HasDerivAt v ((cr3bpJacobianMatrix μ (x_ref t)).toEuclideanLin (v t)) t :=
    fun t ht_mem ↦ hasDerivAt_cr3bpField_comp_of_natural (hcf t ht_mem) (hx_deriv t ht_mem)
  have hdy_cont : ContinuousOn dy (Icc t₀ (t₀ + T)) :=
    fun t ht_mem ↦
      (hasDerivAt_stackStateCostate (hv_deriv t ht_mem)
        (hasDerivAt_const t 0)).continuousAt.continuousWithinAt
  have hdy_deriv : ∀ t ∈ Ioo t₀ (t₀ + T),
      HasDerivAt dy
        ((augmentedVariationalMatrix (cr3bpJacobianMatrix μ (x_ref t))).toEuclideanLin
          (dy t)) t := by
    intro t ht_oo
    have hd := hasDerivAt_stackStateCostate (hv_deriv t (Ioo_subset_Icc_self ht_oo))
      (hasDerivAt_const t 0)
    refine hd.congr_deriv ?_
    rw [augmentedVariationalMatrix_toEuclideanLin_stackStateCostate]
    simp [v]
  have hprop_all : ∀ t ∈ Icc t₀ (t₀ + T),
      dy t = (Φ t).toEuclideanLin (stackStateCostate (v t₀) 0) := by
    intro t ht_mem
    have hΦ_sub : IsAugmentedSTMOn (fun τ ↦ cr3bpJacobianMatrix μ (x_ref τ)) t₀ Φ (Icc t₀ t) :=
      ⟨hΦ.1, fun i j τ hτ ↦ (hΦ.2 i j τ ⟨hτ.1, le_trans hτ.2 ht_mem.2⟩).mono
        (Icc_subset_Icc_right ht_mem.2)⟩
    exact eq_stm_mulVec_of_hasDerivAt ht_mem.1 hΦ_sub
      (hdy_cont.mono (Icc_subset_Icc_right ht_mem.2))
      (fun τ hτ ↦ hdy_deriv τ ⟨hτ.1, lt_of_lt_of_le hτ.2 ht_mem.2⟩)
  have hv_per : v (t₀ + T) = v t₀ := by simp [v, hper]
  have hfix : (Φ (t₀ + T)).toEuclideanLin (stackStateCostate (v t₀) 0) =
      stackStateCostate (v t₀) 0 := by
    have h := hprop_all (t₀ + T) ⟨by linarith, le_rfl⟩
    simpa [dy, hv_per] using h.symm
  have htpbvp : (tpbvpBoundaryMap (Φ (t₀ + T))).toEuclideanLin
      (stackStateCostate (v t₀) (v t₀)) = stackStateCostate (v t₀) 0 := by
    symm
    rw [← tpbvp_boundary_iff hΦ_unit]
    refine ⟨augState_stackStateCostate _ _, ?_⟩
    rw [hfix, augState_stackStateCostate]
  have hM_zero :
      (augmentedCostGramian Φ t₀ (t₀ + T)).toEuclideanLin (stackStateCostate (v t₀) 0) = 0 := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      augmentedCostGramian_def, PiLp.zero_apply]
    have hzero_t : ∀ t ∈ Icc t₀ (t₀ + T),
        ∑ j : Fin 12, ((stmLamVelY (Φ t))ᵀ * stmLamVelY (Φ t)) i j *
          stackStateCostate (v t₀) 0 j = 0 := by
      intro t ht_mem
      have hlamv : (stmLamVelY (Φ t)).toEuclideanLin (stackStateCostate (v t₀) 0) = 0 := by
        rw [← augVelocityCostate_toEuclideanLin, ← hprop_all t ht_mem]
        simp [dy]
      have hcoord : ∀ k : Fin 3,
          ∑ j : Fin 12, stmLamVelY (Φ t) k j * stackStateCostate (v t₀) 0 j = 0 := by
        intro k
        have hk := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp k) hlamv
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hk
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hmul : (∑ j : Fin 12,
          stmLamVelY (Φ t) k i * stmLamVelY (Φ t) k j * stackStateCostate (v t₀) 0 j) =
          stmLamVelY (Φ t) k i *
            ∑ j : Fin 12, stmLamVelY (Φ t) k j * stackStateCostate (v t₀) 0 j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul, hcoord k, mul_zero]
    have hint_zero : (∫ t in t₀..(t₀ + T),
        ∑ j : Fin 12, ((stmLamVelY (Φ t))ᵀ * stmLamVelY (Φ t)) i j *
          stackStateCostate (v t₀) 0 j) = 0 := by
      have hcongr : (∫ t in t₀..(t₀ + T),
          ∑ j : Fin 12, ((stmLamVelY (Φ t))ᵀ * stmLamVelY (Φ t)) i j *
            stackStateCostate (v t₀) 0 j) = ∫ _ in t₀..(t₀ + T), (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦
          hzero_t t (uIcc_of_le (le_add_of_nonneg_right hT) ▸ ht)
      simpa using hcongr
    have hΦ_cont : ∀ a b, ContinuousOn (fun t ↦ Φ t a b) (Icc t₀ (t₀ + T)) :=
      fun a b t ht_mem ↦ (hΦ.2 a b t ht_mem).continuousWithinAt
    have hswap : (∑ j : Fin 12,
        (∫ t in t₀..(t₀ + T), ((stmLamVelY (Φ t))ᵀ * stmLamVelY (Φ t)) i j) *
          stackStateCostate (v t₀) 0 j) =
        ∫ t in t₀..(t₀ + T),
          ∑ j : Fin 12, ((stmLamVelY (Φ t))ᵀ * stmLamVelY (Φ t)) i j *
            stackStateCostate (v t₀) 0 j := by
      rw [intervalIntegral_finset_sum' Finset.univ]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact (intervalIntegral.integral_mul_const _ _).symm
      · intro j _
        have hcont_entry : ContinuousOn
            (fun t ↦ ((stmLamVelY (Φ t))ᵀ * stmLamVelY (Φ t)) i j *
              stackStateCostate (v t₀) 0 j) (Icc t₀ (t₀ + T)) := by
          refine ContinuousOn.mul ?_ continuousOn_const
          simp only [Matrix.mul_apply, Matrix.transpose_apply, stmLamVelY_apply]
          refine continuousOn_finset_sum' _ fun k _ ↦ ContinuousOn.mul ?_ ?_
          · exact hΦ_cont (Fin.natAdd 6 (Fin.natAdd 3 k)) i
          · exact hΦ_cont (Fin.natAdd 6 (Fin.natAdd 3 k)) j
        exact hcont_entry.intervalIntegrable_of_Icc (by linarith)
    rw [hswap, hint_zero]
  have hE_zero :
      (periodicEnergyMatrix
        (boundaryEnergyMatrix (Φ (t₀ + T)) (augmentedCostGramian Φ t₀ (t₀ + T)))).toEuclideanLin
        (v t₀) = 0 := by
    simp only [periodicEnergyMatrix, boundaryEnergyMatrix_def, Matrix.mul_assoc,
      toEuclideanLin_mul', periodicBoundaryFold_toEuclideanLin, htpbvp, hM_zero, map_zero]
  refine ⟨hfix, hE_zero, fun J_star hJ ↦ ?_⟩
  rw [mem_forcedPeriodicReachableSet_iff, hE_zero, inner_zero_right, mul_zero]
  exact hJ

/-- **Specialization to closed-form synodic circular CR3BP orbits.** For `1 < ω₀`, the non-zero
velocity vector `v₀ = cr3bpField 0 (synodicCircularOrbit ω₀ t₀) ≠ 0` is a genuine null eigenvector
of `E*` along the synodic period `T = 2π / |ω₀ - 1|`. -/
theorem synodicCircularOrbit_alongTrack_zero_energy_mode {ω₀ : ℝ} (hω₀ : 1 < ω₀) (t₀ : ℝ)
    {Φ : ℝ → Matrix (Fin 12) (Fin 12) ℝ}
    (hΦ : IsAugmentedSTMOn
      (fun t ↦ cr3bpJacobianMatrix 0 (synodicCircularOrbit ω₀ t)) t₀ Φ
      (Icc t₀ (t₀ + 2 * Real.pi / |ω₀ - 1|)))
    (hΦ_unit : IsUnit (stmXLam (Φ (t₀ + 2 * Real.pi / |ω₀ - 1|)))) :
    let T := 2 * Real.pi / |ω₀ - 1|
    let v₀ := cr3bpField 0 (synodicCircularOrbit ω₀ t₀)
    let M := augmentedCostGramian Φ t₀ (t₀ + T)
    let E_star := periodicEnergyMatrix (boundaryEnergyMatrix (Φ (t₀ + T)) M)
    v₀ ≠ 0 ∧ E_star.toEuclideanLin v₀ = 0 := by
  dsimp only
  have hω_pos : 0 < ω₀ := zero_lt_one.trans hω₀
  have hω₁ : ω₀ ≠ 1 := hω₀.ne'
  have hT : 0 ≤ 2 * Real.pi / |ω₀ - 1| := by positivity
  obtain ⟨_, hE_zero, _⟩ := alongTrack_zero_energy_mode hT
    (periodic_synodicCircularOrbit hω₁ t₀)
    (fun t _ ↦ isCollisionFree_synodicCircularOrbit hω₀ t)
    (fun t _ ↦ hasDerivAt_synodicCircularOrbit hω_pos t)
    hΦ hΦ_unit
  exact ⟨cr3bpField_synodicCircularOrbit_ne_zero hω_pos hω₁ t₀, hE_zero⟩

/-- Terminal costate jump `δλ_f - δλ₀` for a forced periodic state perturbation `δx₀`
(`δx_f = δx₀`). -/
noncomputable def terminalCostateJump (Φ_f : Matrix (Fin 12) (Fin 12) ℝ)
    (dx₀ : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  ((stmLamX Φ_f + (stmLamLam Φ_f - 1) * (stmXLam Φ_f)⁻¹ * (1 - stmXX Φ_f))).toEuclideanLin dx₀

/-- **State periodicity versus costate non-periodicity.** For any forced periodic initial state
perturbation `δx₀` with `δy₀ = K [δx₀ᵀ, δx₀ᵀ]ᵀ` (`IsUnit (stmXLam Φ_f)`), the terminal state
perturbation closes periodically (`augState (Φ_f δy₀) = δx₀`), whereas the terminal costate
perturbation shifts by `augCostate (Φ_f δy₀) - augCostate δy₀ = terminalCostateJump Φ_f δx₀`. -/
theorem augCostate_terminal_sub_init_eq {Φ_f : Matrix (Fin 12) (Fin 12) ℝ}
    (hΦ : IsUnit (stmXLam Φ_f)) (dx₀ : EuclideanSpace ℝ (Fin 6)) :
    let dy₀ := (tpbvpBoundaryMap Φ_f).toEuclideanLin (stackStateCostate dx₀ dx₀)
    augState (Φ_f.toEuclideanLin dy₀) = dx₀ ∧
      augCostate (Φ_f.toEuclideanLin dy₀) - augCostate dy₀ = terminalCostateJump Φ_f dx₀ := by
  dsimp only
  have hbound := ((tpbvp_boundary_iff hΦ dx₀ dx₀ _).mpr rfl).2
  refine ⟨hbound, ?_⟩
  rw [augCostate_toEuclideanLin, augState_tpbvpBoundaryMap, augCostate_tpbvpBoundaryMap]
  have hmat : stmLamX Φ_f + (stmLamLam Φ_f - 1) * (stmXLam Φ_f)⁻¹ * (1 - stmXX Φ_f) =
      stmLamX Φ_f + stmLamLam Φ_f * (-((stmXLam Φ_f)⁻¹ * stmXX Φ_f)) +
        stmLamLam Φ_f * (stmXLam Φ_f)⁻¹ - (-((stmXLam Φ_f)⁻¹ * stmXX Φ_f)) -
        (stmXLam Φ_f)⁻¹ := by
    noncomm_ring
  rw [terminalCostateJump, hmat]
  simp only [toEuclideanLin_sub', toEuclideanLin_mul', LinearMap.add_apply, map_add]
  abel

/-! ### 5. Non-Vacuity Witness on a Symplectic Augmented STM -/

/-- Closed-form polynomial augmented STM `Φ(t) = I₁₂ + t H(0)` for zero state drift `A = 0` and
3D velocity thrust control on `[0, 1]`. -/
def witnessZeroDriftSTM (t : ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  1 + t • augmentedVariationalMatrix 0

/-- `witnessZeroDriftSTM` is a genuine symplectic augmented STM for `A = 0` on `[0, 1]`. -/
theorem isAugmentedSTMOn_witnessZeroDriftSTM :
    IsAugmentedSTMOn (fun _ ↦ 0) 0 witnessZeroDriftSTM (Icc 0 1) := by
  refine ⟨by simp [witnessZeroDriftSTM], fun i j t _ ↦ ?_⟩
  have hnil : augmentedVariationalMatrix 0 * augmentedVariationalMatrix 0 = 0 := by
    ext r c
    revert r c
    refine (@Fin.addCases 6 6 (fun r ↦ ∀ c, (augmentedVariationalMatrix 0 *
        augmentedVariationalMatrix 0) r c = 0) (fun i ↦ ?_) (fun i ↦ ?_))
    · refine (@Fin.addCases 6 6 (fun c ↦ (augmentedVariationalMatrix 0 *
          augmentedVariationalMatrix 0) (Fin.castAdd 6 i) c = 0) (fun j ↦ ?_) (fun j ↦ ?_)) <;>
        simp only [Matrix.mul_apply, sum_fin_twelve',
          augmentedVariationalMatrix_apply_castAdd_castAdd,
          augmentedVariationalMatrix_apply_castAdd_natAdd,
          augmentedVariationalMatrix_apply_natAdd_castAdd,
          augmentedVariationalMatrix_apply_natAdd_natAdd,
          Matrix.zero_apply, neg_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    · refine (@Fin.addCases 6 6 (fun c ↦ (augmentedVariationalMatrix 0 *
          augmentedVariationalMatrix 0) (Fin.natAdd 6 i) c = 0) (fun j ↦ ?_) (fun j ↦ ?_)) <;>
        simp only [Matrix.mul_apply, sum_fin_twelve',
          augmentedVariationalMatrix_apply_castAdd_castAdd,
          augmentedVariationalMatrix_apply_castAdd_natAdd,
          augmentedVariationalMatrix_apply_natAdd_castAdd,
          augmentedVariationalMatrix_apply_natAdd_natAdd,
          Matrix.zero_apply, neg_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have hmul : augmentedVariationalMatrix 0 * witnessZeroDriftSTM t =
      augmentedVariationalMatrix 0 := by
    simp [witnessZeroDriftSTM, Matrix.mul_add, hnil]
  rw [hmul]
  have hlin : HasDerivAt (fun τ ↦ τ * augmentedVariationalMatrix 0 i j)
      (1 * augmentedVariationalMatrix 0 i j + t * 0) t := by
    change HasDerivAt ((fun τ : ℝ ↦ τ) * fun _ : ℝ ↦ augmentedVariationalMatrix 0 i j)
      (1 * augmentedVariationalMatrix 0 i j + t * 0) t
    exact (hasDerivAt_id t).mul (hasDerivAt_const t (augmentedVariationalMatrix 0 i j))
  have hd : HasDerivAt (fun τ ↦ (1 : Matrix (Fin 12) (Fin 12) ℝ) i j +
      τ * augmentedVariationalMatrix 0 i j)
      (0 + (1 * augmentedVariationalMatrix 0 i j + t * 0)) t := by
    change HasDerivAt ((fun _ : ℝ ↦ (1 : Matrix (Fin 12) (Fin 12) ℝ) i j) +
      fun τ : ℝ ↦ τ * augmentedVariationalMatrix 0 i j)
      (0 + (1 * augmentedVariationalMatrix 0 i j + t * 0)) t
    exact (hasDerivAt_const t ((1 : Matrix (Fin 12) (Fin 12) ℝ) i j)).add hlin
  have hd' : HasDerivAt (fun τ ↦ (1 : Matrix (Fin 12) (Fin 12) ℝ) i j +
      τ * augmentedVariationalMatrix 0 i j) (augmentedVariationalMatrix 0 i j) t :=
    hd.congr_deriv (by ring)
  exact hd'.hasDerivWithinAt

/-- At `tf = 1`, the witness STM satisfies `Φ(1)ᵀ J₁₂ Φ(1) = J₁₂` and produces a symmetric
positive semi-definite periodic energy matrix `E*`. -/
theorem witnessZeroDriftSTM_symplectic_and_posSemidef :
    (witnessZeroDriftSTM 1)ᵀ * symplecticForm12 * witnessZeroDriftSTM 1 = symplecticForm12 ∧
      (periodicEnergyMatrix
        (boundaryEnergyMatrix (witnessZeroDriftSTM 1)
          (augmentedCostGramian witnessZeroDriftSTM 0 1))).PosSemidef := by
  have hstm := isAugmentedSTMOn_witnessZeroDriftSTM
  refine ⟨symplectic_of_isAugmentedSTMOn zero_le_one hstm, ?_⟩
  refine posSemidef_periodicEnergyMatrix (posSemidef_boundaryEnergyMatrix ?_)
  refine posSemidef_augmentedCostGramian zero_le_one fun i j ↦ ?_
  have hcont : ContinuousOn
      (fun t ↦ ((stmLamVelY (witnessZeroDriftSTM t))ᵀ * stmLamVelY (witnessZeroDriftSTM t)) i j)
      (Icc 0 1) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, stmLamVelY_apply,
      witnessZeroDriftSTM, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  exact hcont.intervalIntegrable_of_Icc zero_le_one

end Papers.arxiv_2411_11615

end
