module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Jourdan, Peter Macgregor, He Sun,
   "Polynomial-Time Algorithms for Weaver's Discrepancy Problem in a Dense Regime",
   arXiv:2402.08545, https://arxiv.org/abs/2402.08545. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Core Definitions for Weaver's Discrepancy Algorithms (`arXiv:2402.08545`)

This module defines the mathematical objects appearing throughout Ben Jourdan, Peter Macgregor, and
He Sun, *"Polynomial-Time Algorithms for Weaver's Discrepancy Problem in a Dense Regime"*
(`arXiv:2402.08545`):

* Rank-one outer products `outerProd v` ($v v^*$) and partial sums `sumOuter v S`
  ($\sum_{i \in S} v_i v_i^*$).
* The isotropic frame condition `IsIsotropicFrame` and equal-norm condition `HasEqualNormSq` from
  Weaver's $\mathsf{KS}_2$ discrepancy problem.
* Extreme eigenvalues `lambdaMax`, `lambdaMin` and condition number `condNumber`
  ($\kappa(A) = \lambda_1(A) / \lambda_d(A)$) for Hermitian positive definite matrices.
* The principal matrix logarithm `matrixLog` for matrices similar to Hermitian positive definite
  matrices, agreeing with the Hermitian continuous functional calculus `cfc Real.log` on positive
  definite matrices.
* The logarithmic barrier potential `potential u A`
  ($\Phi^u(A) = \mathrm{tr}\log((u \mathbb{I} - A)^{-1})$).
-/

public section

open scoped ComplexOrder Matrix MatrixOrder BigOperators InnerProductSpace

namespace Papers.arxiv_2402_08545

/-! ### Outer Products and Frame Conditions -/

/-- The rank-one Hermitian outer product `v v^*` of a vector `v ∈ ℂ^d`. -/
def outerProd {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v))

/-- The sum of outer products `∑ i ∈ S, v_i v_i^*` over an index subset `S ⊆ Fin m`. -/
def sumOuter {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d))
    (S : Finset (Fin m)) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ i ∈ S, outerProd (v i)

/-- A family of vectors `v : Fin m → ℂ^d` satisfies the isotropic frame (Parseval) condition
`∑_{i=1}^m |⟨u, v_i⟩|^2 = 1` for every unit vector `u ∈ ℂ^d`. -/
def IsIsotropicFrame {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d)) : Prop :=
  ∀ u : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 → ∑ i : Fin m, ‖⟪u, v i⟫_ℂ‖ ^ 2 = 1

/-- Semantic elimination for `IsIsotropicFrame`. -/
theorem IsIsotropicFrame.sum_norm_inner_sq {d m : ℕ} {v : Fin m → EuclideanSpace ℂ (Fin d)}
    (h : IsIsotropicFrame v) {u : EuclideanSpace ℂ (Fin d)} (hu : ‖u‖ = 1) :
    ∑ i : Fin m, ‖⟪u, v i⟫_ℂ‖ ^ 2 = 1 :=
  h u hu

/-- Characterization of `IsIsotropicFrame`. -/
theorem isIsotropicFrame_iff {d m : ℕ} {v : Fin m → EuclideanSpace ℂ (Fin d)} :
    IsIsotropicFrame v ↔
      ∀ u : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 → ∑ i : Fin m, ‖⟪u, v i⟫_ℂ‖ ^ 2 = 1 :=
  Iff.rfl

/-- Every vector in the family `v : Fin m → ℂ^d` has squared Euclidean norm equal to `α`. -/
def HasEqualNormSq {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d)) (α : ℝ) : Prop :=
  ∀ i : Fin m, ‖v i‖ ^ 2 = α

/-- Semantic elimination for `HasEqualNormSq`. -/
theorem HasEqualNormSq.norm_sq {d m : ℕ} {v : Fin m → EuclideanSpace ℂ (Fin d)} {α : ℝ}
    (h : HasEqualNormSq v α) (i : Fin m) :
    ‖v i‖ ^ 2 = α :=
  h i

/-- Characterization of `HasEqualNormSq`. -/
theorem hasEqualNormSq_iff {d m : ℕ} {v : Fin m → EuclideanSpace ℂ (Fin d)} {α : ℝ} :
    HasEqualNormSq v α ↔ ∀ i : Fin m, ‖v i‖ ^ 2 = α :=
  Iff.rfl

/-- Explicit `vecMulVec` representation of the rank-one outer product `v v^*`. -/
theorem outerProd_eq_vecMulVec {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    outerProd v = Matrix.vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v)) := by
  rfl

/-- Entrywise formula for the rank-one outer product `v v^*`. -/
theorem outerProd_apply {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) (a b : Fin d) :
    outerProd v a b = v a * star (v b) := by
  simp [outerProd, Matrix.vecMulVec_apply]

/-- Finite-sum representation of `sumOuter v S`. -/
theorem sumOuter_eq_sum {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d))
    (S : Finset (Fin m)) :
    sumOuter v S = ∑ i ∈ S, outerProd (v i) := by
  rfl

/-- Entrywise formula for `sumOuter v S`. -/
theorem sumOuter_apply {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d))
    (S : Finset (Fin m)) (a b : Fin d) :
    sumOuter v S a b = ∑ i ∈ S, v i a * star (v i b) := by
  simp [sumOuter, Matrix.sum_apply, outerProd_apply]

/-- `v v^*` is Hermitian. -/
theorem isHermitian_outerProd {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    (outerProd v).IsHermitian := by
  ext a b
  simp [outerProd, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

/-- For any `u, v ∈ ℂ^d`, `u^* (v v^*) u = |⟨u, v⟩|^2`. -/
theorem star_dotProduct_outerProd_mulVec {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    star (WithLp.ofLp u) ⬝ᵥ (outerProd v *ᵥ WithLp.ofLp u) = (‖⟪u, v⟫_ℂ‖ ^ 2 : ℂ) := by
  have hinner : ⟪u, v⟫_ℂ = ∑ a : Fin d, star (u a) * v a := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [mul_comm]
  have hstar : star ⟪u, v⟫_ℂ = ∑ b : Fin d, star (v b) * u b := by
    rw [hinner, star_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [mul_comm]
  have hnorm : (‖⟪u, v⟫_ℂ‖ ^ 2 : ℂ) = ⟪u, v⟫_ℂ * star ⟪u, v⟫_ℂ := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnorm, hstar, hinner, Finset.sum_mul]
  simp only [dotProduct, Matrix.mulVec, outerProd, Matrix.vecMulVec_apply, Pi.star_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- `v v^*` is positive semidefinite. -/
theorem posSemidef_outerProd {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    (outerProd v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_outerProd v, fun x ↦ ?_⟩
  have h := star_dotProduct_outerProd_mulVec (WithLp.toLp 2 x) v
  change star x ⬝ᵥ (outerProd v *ᵥ x) = (‖⟪WithLp.toLp 2 x, v⟫_ℂ‖ ^ 2 : ℂ) at h
  rw [h]
  exact_mod_cast sq_nonneg ‖⟪WithLp.toLp 2 x, v⟫_ℂ‖

/-- `tr(v v^*) = ‖v‖^2`. -/
theorem trace_outerProd {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    (outerProd v).trace = (‖v‖ ^ 2 : ℂ) := by
  rw [Matrix.trace]
  have hsq : (‖v‖ ^ 2 : ℂ) = ((∑ i : Fin d, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
  rw [hsq]
  push_cast
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.diag_apply, outerProd_apply, RCLike.star_def]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- The empty sum of outer products is zero. -/
@[simp]
theorem sumOuter_empty {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d)) :
    sumOuter v ∅ = 0 := by
  simp [sumOuter]

/-- Inserting an index `i ∉ S` adds `v_i v_i^*` to `sumOuter v S`. -/
theorem sumOuter_insert {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d))
    {S : Finset (Fin m)} {i : Fin m} (hi : i ∉ S) :
    sumOuter v (insert i S) = sumOuter v S + outerProd (v i) := by
  simp [sumOuter, Finset.sum_insert hi, add_comm]

/-- Difference of outer-product sums over nested index subsets `S ⊆ T`. -/
theorem sumOuter_sdiff {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d))
    {S T : Finset (Fin m)} (hST : S ⊆ T) :
    sumOuter v (T \ S) = sumOuter v T - sumOuter v S := by
  simp only [sumOuter, Finset.sum_sdiff_eq_sub hST]

/-- Complementary subsets sum to the full outer-product sum. -/
theorem sumOuter_add_compl {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d))
    (S : Finset (Fin m)) :
    sumOuter v S + sumOuter v Sᶜ = sumOuter v Finset.univ := by
  simp only [sumOuter, Finset.sum_add_sum_compl]

/-- `∑_{i ∈ S} v_i v_i^*` is positive semidefinite. -/
theorem posSemidef_sumOuter {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d))
    (S : Finset (Fin m)) : (sumOuter v S).PosSemidef := by
  simpa [sumOuter] using Matrix.posSemidef_sum S fun i _ ↦ posSemidef_outerProd (v i)

/-- `∑_{i ∈ S} v_i v_i^*` is Hermitian. -/
theorem isHermitian_sumOuter {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d))
    (S : Finset (Fin m)) : (sumOuter v S).IsHermitian :=
  (posSemidef_sumOuter v S).isHermitian

/-- `tr(∑_{i ∈ S} v_i v_i^*) = ∑_{i ∈ S} ‖v_i‖^2`. -/
theorem trace_sumOuter {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d))
    (S : Finset (Fin m)) :
    (sumOuter v S).trace = (∑ i ∈ S, ‖v i‖ ^ 2 : ℂ) := by
  rw [sumOuter, Matrix.trace_sum]
  simp only [trace_outerProd]

/-- `u^* (∑_{i ∈ S} v_i v_i^*) u = ∑_{i ∈ S} |⟨u, v_i⟩|^2`. -/
theorem star_dotProduct_sumOuter_mulVec {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d))
    (S : Finset (Fin m)) (u : EuclideanSpace ℂ (Fin d)) :
    star (WithLp.ofLp u) ⬝ᵥ (sumOuter v S *ᵥ WithLp.ofLp u) =
      (∑ i ∈ S, ‖⟪u, v i⟫_ℂ‖ ^ 2 : ℂ) := by
  simp only [sumOuter, Matrix.sum_mulVec, dotProduct_sum, star_dotProduct_outerProd_mulVec]

/-- Real-valued quadratic form identity for `sumOuter`. -/
theorem re_star_dotProduct_sumOuter_mulVec {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d))
    (S : Finset (Fin m)) (u : EuclideanSpace ℂ (Fin d)) :
    RCLike.re (star (WithLp.ofLp u) ⬝ᵥ (sumOuter v S *ᵥ WithLp.ofLp u)) =
      ∑ i ∈ S, ‖⟪u, v i⟫_ℂ‖ ^ 2 := by
  rw [star_dotProduct_sumOuter_mulVec]
  norm_cast

/-! ### Extreme Eigenvalues and Condition Number -/

/-- The maximum eigenvalue `λ_max(A) = λ_1(A)` of a Hermitian matrix `A ∈ ℂ^{d × d}` (for `d > 0`),
defaulting to `0` if `A` is not Hermitian or `d = 0`. -/
noncomputable def lambdaMax {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ := by
  classical
  exact if h : A.IsHermitian ∧ 0 < d then
    let _ : Nonempty (Fin d) := ⟨⟨0, h.2⟩⟩
    Finset.sup' Finset.univ Finset.univ_nonempty h.1.eigenvalues
  else 0

/-- The minimum eigenvalue `λ_min(A) = λ_d(A)` of a Hermitian matrix `A ∈ ℂ^{d × d}` (for `d > 0`),
defaulting to `0` if `A` is not Hermitian or `d = 0`. -/
noncomputable def lambdaMin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ := by
  classical
  exact if h : A.IsHermitian ∧ 0 < d then
    let _ : Nonempty (Fin d) := ⟨⟨0, h.2⟩⟩
    Finset.inf' Finset.univ Finset.univ_nonempty h.1.eigenvalues
  else 0

/-- The condition number `κ(A) = λ_1(A) / λ_d(A)` of a Hermitian positive definite matrix `A`. -/
noncomputable def condNumber {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  lambdaMax A / lambdaMin A

/-- Formula for the condition number `κ(A) = λ_max(A) / λ_min(A)`. -/
theorem condNumber_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    condNumber A = lambdaMax A / lambdaMin A := by
  rfl

theorem eigenvalues_le_lambdaMax {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (i : Fin d) :
    hA.eigenvalues i ≤ lambdaMax A := by
  have hd : 0 < d := Fin.pos i
  classical
  unfold lambdaMax
  split_ifs with h
  · exact Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)
  · exact absurd ⟨hA, hd⟩ h

theorem lambdaMin_le_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (i : Fin d) :
    lambdaMin A ≤ hA.eigenvalues i := by
  have hd : 0 < d := Fin.pos i
  classical
  unfold lambdaMin
  split_ifs with h
  · exact Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)
  · exact absurd ⟨hA, hd⟩ h

theorem exists_eigenvalue_eq_lambdaMax {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    ∃ i : Fin d, hA.eigenvalues i = lambdaMax A := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold lambdaMax
  split_ifs with h
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
    exact ⟨i, hi.symm⟩
  · exact absurd ⟨hA, hd⟩ h

theorem exists_eigenvalue_eq_lambdaMin {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    ∃ i : Fin d, hA.eigenvalues i = lambdaMin A := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold lambdaMin
  split_ifs with h
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
    exact ⟨i, hi.symm⟩
  · exact absurd ⟨hA, hd⟩ h

theorem lambdaMin_le_lambdaMax {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    lambdaMin A ≤ lambdaMax A := by
  let i : Fin d := ⟨0, hd⟩
  exact (lambdaMin_le_eigenvalues hA i).trans (eigenvalues_le_lambdaMax hA i)

theorem lambdaMin_pos_of_posDef {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) :
    0 < lambdaMin A := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambdaMin hd hA.isHermitian
  rw [← hi]
  exact hA.eigenvalues_pos i

theorem lambdaMax_pos_of_posDef {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) :
    0 < lambdaMax A :=
  (lambdaMin_pos_of_posDef hd hA).trans_le (lambdaMin_le_lambdaMax hd hA.isHermitian)

theorem lambdaMin_nonneg_of_posSemidef {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) :
    0 ≤ lambdaMin A := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambdaMin hd hA.isHermitian
  rw [← hi]
  exact hA.eigenvalues_nonneg i

theorem one_le_condNumber {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) :
    1 ≤ condNumber A := by
  rw [condNumber, one_le_div (lambdaMin_pos_of_posDef hd hA)]
  exact lambdaMin_le_lambdaMax hd hA.isHermitian

/-- Rayleigh quotient expansion of `u^* A u` in the eigenbasis of a Hermitian matrix `A`. -/
theorem re_star_dotProduct_mulVec_eq_sum_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (u : EuclideanSpace ℂ (Fin d)) :
    RCLike.re (star (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u)) =
      ∑ i : Fin d, hA.eigenvalues i * ‖⟪hA.eigenvectorBasis i, u⟫_ℂ‖ ^ 2 := by
  have h1 : star (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u) = ⟪u, A.toEuclideanLin u⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change star (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u) =
      (A *ᵥ WithLp.ofLp u) ⬝ᵥ star (WithLp.ofLp u)
    exact dotProduct_comm _ _
  rw [h1]
  have hu : u = ∑ i : Fin d, ⟪hA.eigenvectorBasis i, u⟫_ℂ • hA.eigenvectorBasis i :=
    (hA.eigenvectorBasis.sum_repr' u).symm
  conv_lhs => rw [hu]
  rw [hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change RCLike.re (((hA.eigenvalues i : ℝ) : ℂ) * ((‖⟪hA.eigenvectorBasis i, u⟫_ℂ‖ : ℝ) : ℂ) ^ 2) =
    hA.eigenvalues i * ‖⟪hA.eigenvectorBasis i, u⟫_ℂ‖ ^ 2
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _

/-- Rayleigh quotient upper bound `Re(u^* A u) ≤ λ_max(A) ‖u‖^2`. -/
theorem re_star_dotProduct_mulVec_le_lambdaMax {d : ℕ} (hd : 0 < d)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (u : EuclideanSpace ℂ (Fin d)) :
    RCLike.re (star (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u)) ≤ lambdaMax A * ‖u‖ ^ 2 := by
  have _ := hd
  rw [re_star_dotProduct_mulVec_eq_sum_eigenvalues hA u]
  have hparseval : ∑ i : Fin d, ‖⟪hA.eigenvectorBasis i, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2 :=
    hA.eigenvectorBasis.sum_sq_norm_inner_right u
  rw [← hparseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (eigenvalues_le_lambdaMax hA i) (sq_nonneg _)

/-- Rayleigh quotient lower bound `λ_min(A) ‖u‖^2 ≤ Re(u^* A u)`. -/
theorem lambdaMin_mul_norm_sq_le_re_star_dotProduct_mulVec {d : ℕ} (hd : 0 < d)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (u : EuclideanSpace ℂ (Fin d)) :
    lambdaMin A * ‖u‖ ^ 2 ≤ RCLike.re (star (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u)) := by
  have _ := hd
  rw [re_star_dotProduct_mulVec_eq_sum_eigenvalues hA u]
  have hparseval : ∑ i : Fin d, ‖⟪hA.eigenvectorBasis i, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2 :=
    hA.eigenvectorBasis.sum_sq_norm_inner_right u
  rw [← hparseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (lambdaMin_le_eigenvalues hA i) (sq_nonneg _)

/-- Rayleigh quotient characterization of `λ_max` and `λ_min`: if `λ_min(A) > 0` for Hermitian `A`,
then `A` is positive definite. -/
theorem posDef_of_lambdaMin_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hpos : 0 < lambdaMin A) :
    A.PosDef := by
  rw [hA.posDef_iff_eigenvalues_pos]
  intro i
  exact hpos.trans_le (lambdaMin_le_eigenvalues hA i)

/-- Real trace equals the sum of eigenvalues for a Hermitian matrix. -/
theorem re_trace_eq_sum_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    RCLike.re A.trace = ∑ i : Fin d, hA.eigenvalues i := by
  rw [hA.trace_eq_sum_eigenvalues]
  simp

/-- Real determinant equals the product of eigenvalues for a Hermitian matrix. -/
theorem re_det_eq_prod_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    RCLike.re A.det = ∏ i : Fin d, hA.eigenvalues i := by
  rw [hA.det_eq_prod_eigenvalues]
  change RCLike.re (∏ i : Fin d, ((hA.eigenvalues i : ℝ) : ℂ)) = ∏ i : Fin d, hA.eigenvalues i
  rw [← Complex.ofReal_prod]
  exact Complex.ofReal_re _

/-- The determinant of a Hermitian matrix is real (`det A = (Re(det A) : ℂ)`). -/
theorem det_eq_ofReal_re_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    A.det = (RCLike.re A.det : ℂ) := by
  rw [re_det_eq_prod_eigenvalues hA, hA.det_eq_prod_eigenvalues]
  push_cast
  rfl

/-- The trace of a Hermitian matrix is real (`tr A = (Re(tr A) : ℂ)`). -/
theorem trace_eq_ofReal_re_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    A.trace = (RCLike.re A.trace : ℂ) := by
  rw [re_trace_eq_sum_eigenvalues hA, hA.trace_eq_sum_eigenvalues]
  push_cast
  rfl

/-- The real determinant of a positive definite matrix is strictly positive. -/
theorem re_det_pos_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    0 < RCLike.re A.det := by
  rw [re_det_eq_prod_eigenvalues hA.isHermitian]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

/-- Average eigenvalue bound: `tr(A) / d ≤ λ_max(A)`. -/
theorem re_trace_div_le_lambdaMax {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    RCLike.re A.trace / d ≤ lambdaMax A := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd), re_trace_eq_sum_eigenvalues hA]
  calc
    ∑ i : Fin d, hA.eigenvalues i ≤ ∑ _i : Fin d, lambdaMax A :=
      Finset.sum_le_sum fun i _ ↦ eigenvalues_le_lambdaMax hA i
    _ = lambdaMax A * d := by simp [mul_comm]

/-- Average eigenvalue bound: `λ_min(A) ≤ tr(A) / d`. -/
theorem lambdaMin_le_re_trace_div {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    lambdaMin A ≤ RCLike.re A.trace / d := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hd), re_trace_eq_sum_eigenvalues hA]
  calc
    lambdaMin A * d = ∑ _i : Fin d, lambdaMin A := by simp [mul_comm]
    _ ≤ ∑ i : Fin d, hA.eigenvalues i :=
      Finset.sum_le_sum fun i _ ↦ lambdaMin_le_eigenvalues hA i

/-- `u • 1 - A` is Hermitian whenever `u : ℝ` and `A` is Hermitian. -/
theorem isHermitian_smul_one_sub {d : ℕ} (u : ℝ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hA.eq]
  simp

/-- `λ_min(u I - A) = u - λ_max(A)` for Hermitian `A` and `d > 0`. -/
theorem lambdaMin_smul_one_sub {d : ℕ} (hd : 0 < d) (u : ℝ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    lambdaMin ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A) = u - lambdaMax A := by
  have hB : ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).IsHermitian :=
    isHermitian_smul_one_sub u hA
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambdaMax hd hA
    let e := hA.eigenvectorBasis i
    have he : ‖e‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have hq := lambdaMin_mul_norm_sq_le_re_star_dotProduct_mulVec hd hB e
    rw [he, one_pow, mul_one] at hq
    have hvec : ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A) *ᵥ WithLp.ofLp e =
        ((u - hA.eigenvalues i : ℝ) : ℂ) • WithLp.ofLp e := by
      dsimp only [e]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hA.mulVec_eigenvectorBasis i]
      ext k
      simp [sub_mul]
    rw [hvec, dotProduct_smul, smul_eq_mul] at hq
    have hdot : star (WithLp.ofLp e) ⬝ᵥ WithLp.ofLp e = 1 := by
      have h1 : ⟪e, e⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, he]
        simp
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa [dotProduct, mul_comm] using h1
    rw [hdot, mul_one] at hq
    simpa [hi] using hq
  · obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambdaMin hd hB
    let e := hB.eigenvectorBasis i
    have he : ‖e‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i
    have hq := re_star_dotProduct_mulVec_le_lambdaMax hd hA e
    rw [he, one_pow, mul_one] at hq
    have hsub : RCLike.re (star (WithLp.ofLp e) ⬝ᵥ
        (((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A) *ᵥ WithLp.ofLp e)) =
        u - RCLike.re (star (WithLp.ofLp e) ⬝ᵥ (A *ᵥ WithLp.ofLp e)) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hdot : star (WithLp.ofLp e) ⬝ᵥ WithLp.ofLp e = 1 := by
        have h1 : ⟪e, e⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, he]
          simp
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
        simpa [dotProduct, mul_comm] using h1
      rw [hdot, mul_one, map_sub]
      simp
    have heig : RCLike.re (star (WithLp.ofLp e) ⬝ᵥ
        (((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A) *ᵥ WithLp.ofLp e)) = lambdaMin
        ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A) := by
      rw [← hi, hB.eigenvalues_eq i]
    linarith

/-- `λ_max(u I - A) = u - λ_min(A)` for Hermitian `A` and `d > 0`. -/
theorem lambdaMax_smul_one_sub {d : ℕ} (hd : 0 < d) (u : ℝ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    lambdaMax ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A) = u - lambdaMin A := by
  have hB : ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).IsHermitian :=
    isHermitian_smul_one_sub u hA
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambdaMax hd hB
    let e := hB.eigenvectorBasis i
    have he : ‖e‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i
    have hq := lambdaMin_mul_norm_sq_le_re_star_dotProduct_mulVec hd hA e
    rw [he, one_pow, mul_one] at hq
    have hsub : RCLike.re (star (WithLp.ofLp e) ⬝ᵥ
        (((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A) *ᵥ WithLp.ofLp e)) =
        u - RCLike.re (star (WithLp.ofLp e) ⬝ᵥ (A *ᵥ WithLp.ofLp e)) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hdot : star (WithLp.ofLp e) ⬝ᵥ WithLp.ofLp e = 1 := by
        have h1 : ⟪e, e⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, he]
          simp
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
        simpa [dotProduct, mul_comm] using h1
      rw [hdot, mul_one, map_sub]
      simp
    have heig : RCLike.re (star (WithLp.ofLp e) ⬝ᵥ
        (((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A) *ᵥ WithLp.ofLp e)) = lambdaMax
        ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A) := by
      rw [← hi, hB.eigenvalues_eq i]
    linarith
  · obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambdaMin hd hA
    let e := hA.eigenvectorBasis i
    have he : ‖e‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    have hq := re_star_dotProduct_mulVec_le_lambdaMax hd hB e
    rw [he, one_pow, mul_one] at hq
    have hvec : ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A) *ᵥ WithLp.ofLp e =
        ((u - hA.eigenvalues i : ℝ) : ℂ) • WithLp.ofLp e := by
      dsimp only [e]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hA.mulVec_eigenvectorBasis i]
      ext k
      simp [sub_mul]
    rw [hvec, dotProduct_smul, smul_eq_mul] at hq
    have hdot : star (WithLp.ofLp e) ⬝ᵥ WithLp.ofLp e = 1 := by
      have h1 : ⟪e, e⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, he]
        simp
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa [dotProduct, mul_comm] using h1
    rw [hdot, mul_one] at hq
    simpa [hi] using hq

/-- Monotonicity of `λ_min` under Loewner order: if `B - A` is PSD then `λ_min(A) ≤ λ_min(B)`. -/
theorem lambdaMin_le_of_posSemidef_sub {d : ℕ} (hd : 0 < d) {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef) :
    lambdaMin A ≤ lambdaMin B := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambdaMin hd hB
  let e := hB.eigenvectorBasis i
  have he : ‖e‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i
  have h1 := lambdaMin_mul_norm_sq_le_re_star_dotProduct_mulVec hd hA e
  rw [he, one_pow, mul_one] at h1
  have h2 : 0 ≤ RCLike.re (star (WithLp.ofLp e) ⬝ᵥ ((B - A) *ᵥ WithLp.ofLp e)) :=
    hBA.re_dotProduct_nonneg (WithLp.ofLp e)
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub] at h2
  have h3 : RCLike.re (star (WithLp.ofLp e) ⬝ᵥ (B *ᵥ WithLp.ofLp e)) = lambdaMin B := by
    rw [← hi, hB.eigenvalues_eq i]
  linarith

/-! ### Principal Matrix Logarithm and Potential Function -/

/-- A square complex matrix `X` is similar to a Hermitian positive definite matrix:
`X = P * H * P⁻¹` for some invertible `P` and Hermitian positive definite `H`. Every Hermitian
positive definite matrix and every product `A * B` of two Hermitian positive definite matrices
satisfies this property. -/
def IsSimilarToPosDef {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (P H : Matrix (Fin d) (Fin d) ℂ), IsUnit P ∧ H.PosDef ∧ X = P * H * P⁻¹

/-- Unpacking similarity to a positive definite matrix. -/
theorem IsSimilarToPosDef.exists_conj {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (h : IsSimilarToPosDef X) :
    ∃ (P H : Matrix (Fin d) (Fin d) ℂ), IsUnit P ∧ H.PosDef ∧ X = P * H * P⁻¹ :=
  h

/-- Intertwining property for Hermitian functional calculus: if `Q * H₁ = H₂ * Q` for Hermitian
matrices `H₁, H₂`, then `Q * cfc f H₁ = cfc f H₂ * Q` for every `f : ℝ → ℝ`. -/
private theorem mul_cfc_eq_cfc_mul_of_intertwine {d : ℕ}
    {Q H₁ H₂ : Matrix (Fin d) (Fin d) ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hQ : Q * H₁ = H₂ * Q) (f : ℝ → ℝ) :
    Q * cfc f H₁ = cfc f H₂ * Q := by
  rw [hH₁.cfc_eq f, hH₂.cfc_eq f, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
  set U₁ : Matrix (Fin d) (Fin d) ℂ := (hH₁.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set U₂ : Matrix (Fin d) (Fin d) ℂ := (hH₂.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU₁L : star U₁ * U₁ = 1 := Unitary.coe_star_mul_self hH₁.eigenvectorUnitary
  have hU₁R : U₁ * star U₁ = 1 := Unitary.coe_mul_star_self hH₁.eigenvectorUnitary
  have hU₂L : star U₂ * U₂ = 1 := Unitary.coe_star_mul_self hH₂.eigenvectorUnitary
  have hU₂R : U₂ * star U₂ = 1 := Unitary.coe_mul_star_self hH₂.eigenvectorUnitary
  set D₁ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH₁.eigenvalues)
  set D₂ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH₂.eigenvalues)
  have hspec₁ : H₁ = U₁ * D₁ * star U₁ := by
    simpa [U₁, D₁, Unitary.conjStarAlgAut_apply] using hH₁.spectral_theorem
  have hspec₂ : H₂ = U₂ * D₂ * star U₂ := by
    simpa [U₂, D₂, Unitary.conjStarAlgAut_apply] using hH₂.spectral_theorem
  set M : Matrix (Fin d) (Fin d) ℂ := star U₂ * Q * U₁
  have hMD : M * D₁ = D₂ * M := by
    calc
      M * D₁ = star U₂ * Q * (U₁ * D₁ * star U₁) * U₁ := by
        simp only [M, mul_assoc, hU₁L, mul_one]
      _ = star U₂ * (Q * H₁) * U₁ := by rw [← hspec₁]; simp only [mul_assoc]
      _ = star U₂ * (H₂ * Q) * U₁ := by rw [hQ]
      _ = star U₂ * (U₂ * D₂ * star U₂) * Q * U₁ := by rw [hspec₂]; simp only [mul_assoc]
      _ = (star U₂ * U₂) * D₂ * (star U₂ * Q * U₁) := by simp only [mul_assoc]
      _ = D₂ * M := by rw [hU₂L, one_mul]
  set fD₁ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ f ∘ hH₁.eigenvalues)
  set fD₂ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ f ∘ hH₂.eigenvalues)
  have hMfD : M * fD₁ = fD₂ * M := by
    ext i j
    have hij := congr_fun (congr_fun hMD i) j
    simp only [D₁, D₂, Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply] at hij
    simp only [fD₁, fD₂, Matrix.mul_diagonal, Matrix.diagonal_mul, Function.comp_apply]
    by_cases hMij : M i j = 0
    · simp [hMij]
    · have heq : (hH₁.eigenvalues j : ℂ) = (hH₂.eigenvalues i : ℂ) := by
        have h' : M i j * (hH₁.eigenvalues j : ℂ) = M i j * (hH₂.eigenvalues i : ℂ) := by
          simpa [mul_comm] using hij
        exact mul_left_cancel₀ hMij h'
      have hreal : hH₁.eigenvalues j = hH₂.eigenvalues i := Complex.ofReal_injective heq
      rw [hreal, mul_comm]
  simp only [Unitary.conjStarAlgAut_apply]
  change Q * (U₁ * fD₁ * star U₁) = U₂ * fD₂ * star U₂ * Q
  calc
    Q * (U₁ * fD₁ * star U₁) = (U₂ * star U₂) * Q * U₁ * fD₁ * star U₁ := by
      rw [hU₂R, one_mul]; simp only [mul_assoc]
    _ = U₂ * (M * fD₁) * star U₁ := by simp only [M, mul_assoc]
    _ = U₂ * (fD₂ * M) * star U₁ := by rw [hMfD]
    _ = U₂ * fD₂ * star U₂ * Q * (U₁ * star U₁) := by simp only [M, mul_assoc]
    _ = U₂ * fD₂ * star U₂ * Q := by rw [hU₁R, mul_one]

/-- Principal matrix logarithm for matrices similar to a Hermitian positive definite matrix,
defined by similarity `P * cfc Real.log H * P⁻¹` (and `0` outside this domain). -/
noncomputable def matrixLog {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := by
  classical
  exact if h : IsSimilarToPosDef X then
    let P := h.choose
    let H := h.choose_spec.choose
    P * cfc Real.log H * P⁻¹
  else 0

/-- Similarity invariance of `matrixLog`: for any invertible `P` and Hermitian positive definite
`H`, `matrixLog (P * H * P⁻¹) = P * cfc Real.log H * P⁻¹`. -/
theorem matrixLog_conj {d : ℕ} {P H : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsUnit P) (hH : H.PosDef) :
    matrixLog (P * H * P⁻¹) = P * cfc Real.log H * P⁻¹ := by
  classical
  have hsim : IsSimilarToPosDef (P * H * P⁻¹) := ⟨P, H, hP, hH, rfl⟩
  unfold matrixLog
  split_ifs
  set P₀ := hsim.choose
  set H₀ := hsim.choose_spec.choose
  have hP₀ : IsUnit P₀ := hsim.choose_spec.choose_spec.1
  have hH₀ : H₀.PosDef := hsim.choose_spec.choose_spec.2.1
  have heq : P * H * P⁻¹ = P₀ * H₀ * P₀⁻¹ := hsim.choose_spec.choose_spec.2.2
  have hP_mul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hP)
  have hP_mul' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hP)
  have hP₀_mul : P₀⁻¹ * P₀ = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hP₀)
  have hP₀_mul' : P₀ * P₀⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hP₀)
  have hQ : (P⁻¹ * P₀) * H₀ = H * (P⁻¹ * P₀) := by
    calc
      (P⁻¹ * P₀) * H₀ = P⁻¹ * (P₀ * H₀ * P₀⁻¹) * P₀ := by
        simp only [mul_assoc, hP₀_mul, mul_one]
      _ = P⁻¹ * (P * H * P⁻¹) * P₀ := by rw [← heq]
      _ = (P⁻¹ * P) * H * (P⁻¹ * P₀) := by simp only [mul_assoc]
      _ = H * (P⁻¹ * P₀) := by rw [hP_mul, one_mul]
  have hinter := mul_cfc_eq_cfc_mul_of_intertwine hH₀.isHermitian hH.isHermitian hQ Real.log
  calc
    P₀ * cfc Real.log H₀ * P₀⁻¹
        = (P * P⁻¹) * P₀ * cfc Real.log H₀ * P₀⁻¹ := by rw [hP_mul', one_mul]
    _ = P * ((P⁻¹ * P₀) * cfc Real.log H₀) * P₀⁻¹ := by simp only [mul_assoc]
    _ = P * (cfc Real.log H * (P⁻¹ * P₀)) * P₀⁻¹ := by rw [hinter]
    _ = P * cfc Real.log H * P⁻¹ * (P₀ * P₀⁻¹) := by simp only [mul_assoc]
    _ = P * cfc Real.log H * P⁻¹ := by rw [hP₀_mul', mul_one]

/-- On Hermitian positive definite matrices, `matrixLog` coincides with the continuous functional
calculus logarithm `cfc Real.log`. -/
theorem matrixLog_eq_cfc_log {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    matrixLog A = cfc Real.log A := by
  have h := matrixLog_conj (P := (1 : Matrix (Fin d) (Fin d) ℂ)) isUnit_one hA
  simpa using h

/-- The product `A * B` of two Hermitian positive definite matrices is similar to a Hermitian
positive definite matrix (specifically `A^{1/2} B A^{1/2}`). -/
theorem isSimilarToPosDef_mul {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    IsSimilarToPosDef (A * B) := by
  let S : Matrix (Fin d) (Fin d) ℂ := CFC.sqrt A
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hS_sq : S * S = A :=
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)
  have hS_unit : IsUnit S := by
    have hdet : IsUnit (S.det * S.det) := by
      rw [← Matrix.det_mul, hS_sq]
      exact (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    exact (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_of_mul_isUnit_left hdet)
  have hS_inj : Function.Injective S.mulVec := by
    intro x y hxy
    have hinv := Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)
    calc
      x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (S⁻¹ * S) *ᵥ x := by rw [hinv]
      _ = S⁻¹ *ᵥ (S *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = S⁻¹ *ᵥ (S *ᵥ y) := by rw [hxy]
      _ = (S⁻¹ * S) *ᵥ y := by rw [← Matrix.mulVec_mulVec]
      _ = 1 *ᵥ y := by rw [hinv]
      _ = y := Matrix.one_mulVec y
  have hH : (S * B * S).PosDef := by
    have h := hB.conjTranspose_mul_mul_same hS_inj
    rwa [hS_herm.eq] at h
  refine ⟨S, S * B * S, hS_unit, hH, ?_⟩
  have hS_mul : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)
  calc
    A * B = (S * S) * B * 1 := by rw [hS_sq, mul_one]
    _ = (S * S) * B * (S * S⁻¹) := by rw [hS_mul]
    _ = S * (S * B * S) * S⁻¹ := by simp only [mul_assoc]

/-- For any Hermitian matrix `H` and vector `x ∈ ℂ^d`, the quadratic form `x^* H x` is real. -/
theorem star_dotProduct_mulVec_self_eq_ofReal_re {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (x : Fin d → ℂ) :
    star x ⬝ᵥ (H *ᵥ x) = (RCLike.re (star x ⬝ᵥ (H *ᵥ x)) : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using hH.im_star_dotProduct_mulVec_self x

/-- Continuous functional calculus on a real diagonal matrix applies `g` entrywise. -/
theorem cfc_diagonal_ofReal {d : ℕ} (f : Fin d → ℝ) (g : ℝ → ℝ) :
    cfc g (Matrix.diagonal (fun i : Fin d ↦ (f i : ℂ))) =
      Matrix.diagonal (fun i : Fin d ↦ (g (f i) : ℂ)) := by
  set D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i : Fin d ↦ (f i : ℂ))
  have hD : D.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  rw [hD.cfc_eq g, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set U : Matrix (Fin d) (Fin d) ℂ := (hD.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUR : U * star U = 1 := Unitary.coe_mul_star_self hD.eigenvectorUnitary
  have hspec : D = U * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hD.spectral_theorem
  have hUD : D * U = U * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues) := by
    calc
      D * U = U * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues) * (star U * U) := by
        conv_lhs => rw [hspec]
        simp only [mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues) := by
        rw [Unitary.coe_star_mul_self hD.eigenvectorUnitary, mul_one]
  have hUg : Matrix.diagonal (fun i : Fin d ↦ (g (f i) : ℂ)) * U =
      U * Matrix.diagonal (RCLike.ofReal ∘ g ∘ hD.eigenvalues) := by
    ext i j
    have hij := congr_fun (congr_fun hUD i) j
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply] at hij ⊢
    by_cases hUij : U i j = 0
    · simp [hUij]
    · have heq : (f i : ℂ) = (hD.eigenvalues j : ℂ) := by
        have h' : U i j * (f i : ℂ) = U i j * (hD.eigenvalues j : ℂ) := by
          simpa [mul_comm] using hij
        exact mul_left_cancel₀ hUij h'
      have hreal : f i = hD.eigenvalues j := Complex.ofReal_injective heq
      rw [hreal, mul_comm]
      rfl
  change (U * Matrix.diagonal (RCLike.ofReal ∘ g ∘ hD.eigenvalues)) * star U =
    Matrix.diagonal (fun i : Fin d ↦ (g (f i) : ℂ))
  rw [← hUg, Matrix.mul_assoc, hUR, mul_one]

/-- The logarithmic barrier potential function
`Φ^u(A) = tr(log((u I - A)⁻¹))` from Section 1.1 of `arXiv:2402.08545`. -/
noncomputable def potential {d : ℕ} (u : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  RCLike.re (matrixLog (((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹)).trace

/-- Trace-logarithm formula for the barrier potential `Φ^u(A)`. -/
theorem potential_eq {d : ℕ} (u : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    potential u A =
      RCLike.re (matrixLog (((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹)).trace := by
  rfl

end Papers.arxiv_2402_08545
