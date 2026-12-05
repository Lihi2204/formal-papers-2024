module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models",
   arXiv:2409.08793, https://arxiv.org/abs/2409.08793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.ModelReduction.Pod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite-Difference Box Basis and Global Proper Orthogonal Decomposition (G-POD)

Formalization of Section 3.1 ("Global POD") of Toby van Gastelen, Wouter Edeling, and
Benjamin Sanderse, *Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models*
(`arXiv:2409.08793`):

1. **Finite-difference box basis**: `fdBoxBasis`, `fdExpansion`, interval integrability
   `intervalIntegrable_fdBoxBasis`, $L^2([0, N h])$ orthogonality `fdBoxBasis_orthogonality`, and
   exact coordinate extraction `integral_fdBoxBasis_mul_fdExpansion`.
2. **Global POD (G-POD)**: snapshot matrix `gpodSnapshotMatrix`, Frobenius projection optimality
   `gpod_eckart_young_optimality`, attainment `exists_gpodBasis_eq_truncatedSVD` via
   `Matrix.truncatedSVD`, projection/reconstruction maps `gpodProjectCoeff` and `gpodReconstruct`,
   bridge to `ReducedOrder.podProject`, reduced basis functions `gpodBasisFn`, expansion identity
   `gpod_expansion_eq`, and $L^2([0, N h])$ Gram/orthogonality identity `gpodBasisFn_orthogonality`.

## Main declarations

* `Papers.arxiv_2409_08793.fdBoxBasis`, `Papers.arxiv_2409_08793.fdExpansion`,
  `Papers.arxiv_2409_08793.fdBoxBasis_orthogonality`,
  `Papers.arxiv_2409_08793.integral_fdBoxBasis_mul_fdExpansion`.
* `Papers.arxiv_2409_08793.gpodSnapshotMatrix`,
  `Papers.arxiv_2409_08793.gpodProjectCoeff`,
  `Papers.arxiv_2409_08793.gpodReconstruct`,
  `Papers.arxiv_2409_08793.gpod_eckart_young_optimality`,
  `Papers.arxiv_2409_08793.exists_gpodBasis_eq_truncatedSVD`,
  `Papers.arxiv_2409_08793.gpodBasisFn`,
  `Papers.arxiv_2409_08793.gpod_expansion_eq`,
  `Papers.arxiv_2409_08793.gpodBasisFn_orthogonality`.

## Source correspondence

* `main.tex`, Section  §3.1 (lines 327–385):
  * `\eqref{eq:basis_representation}`–`\eqref{eq:FD_basis}`: `fdBoxBasis`, `fdExpansion`,
    `fdBoxBasis_orthogonality`.
  * `\eqref{eq:global_POD_snapshot}`–`\eqref{eq:minimal_projection_error}`: `gpodSnapshotMatrix`,
    `gpod_eckart_young_optimality`, `exists_gpodBasis_eq_truncatedSVD`.
  * `\eqref{eq:transform}`–`\eqref{eq:POD_basis}`: `gpodProjectCoeff`, `gpodReconstruct`,
    `gpodBasisFn`, `gpod_expansion_eq`, `gpodBasisFn_orthogonality`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_08793

open MeasureTheory Finset Filter Topology PaperLib
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Finite-Difference Box Basis -/

section FDBoxBasis

/-- Finite-difference box basis function on cell `[i * h, (i + 1) * h)` of `[0, N * h)`. -/
noncomputable def fdBoxBasis (N : ℕ) (h : ℝ) (i : Fin N) (x : ℝ) : ℝ :=
  if (i : ℝ) * h ≤ x ∧ x < ((i : ℝ) + 1) * h then 1 else 0

/-- Definitional expansion of `fdBoxBasis`. -/
theorem fdBoxBasis_def (N : ℕ) (h : ℝ) (i : Fin N) (x : ℝ) :
    fdBoxBasis N h i x = if (i : ℝ) * h ≤ x ∧ x < ((i : ℝ) + 1) * h then 1 else 0 := rfl

@[simp, grind =]
theorem fdBoxBasis_apply (N : ℕ) (h : ℝ) (i : Fin N) (x : ℝ) :
    fdBoxBasis N h i x = if (i : ℝ) * h ≤ x ∧ x < ((i : ℝ) + 1) * h then 1 else 0 := rfl

/-- Nonnegativity of `fdBoxBasis`. -/
theorem fdBoxBasis_nonneg (N : ℕ) (h : ℝ) (i : Fin N) (x : ℝ) :
    0 ≤ fdBoxBasis N h i x := by
  dsimp [fdBoxBasis]; split_ifs <;> norm_num

/-- Upper bound `fdBoxBasis N h i x ≤ 1`. -/
theorem fdBoxBasis_le_one (N : ℕ) (h : ℝ) (i : Fin N) (x : ℝ) :
    fdBoxBasis N h i x ≤ 1 := by
  dsimp [fdBoxBasis]; split_ifs <;> norm_num

/-- Idempotence of pointwise product for a single finite-difference box basis function. -/
theorem fdBoxBasis_mul_self (N : ℕ) (h : ℝ) (i : Fin N) (x : ℝ) :
    fdBoxBasis N h i x * fdBoxBasis N h i x = fdBoxBasis N h i x := by
  dsimp [fdBoxBasis]; split_ifs <;> norm_num

/-- Distinct finite-difference box basis functions have disjoint supports for `0 < h`. -/
theorem fdBoxBasis_mul_ne {N : ℕ} {h : ℝ} (hh : 0 < h) {i j : Fin N} (hij : i ≠ j) (x : ℝ) :
    fdBoxBasis N h i x * fdBoxBasis N h j x = 0 := by
  dsimp [fdBoxBasis]
  split_ifs with hi hj
  · exfalso
    have h1 : (i : ℝ) < (j : ℝ) + 1 := lt_of_mul_lt_mul_right (hi.1.trans_lt hj.2) hh.le
    have h2 : (j : ℝ) < (i : ℝ) + 1 := lt_of_mul_lt_mul_right (hj.1.trans_lt hi.2) hh.le
    have hi_lt : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h1
    have hj_lt : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast h2
    exact hij (Fin.ext (by omega))
  · simp
  · simp
  · simp

/-- Basis expansion `∑ i, c i * ψ i x`. -/
def fdExpansion (N : ℕ) (c : Fin N → ℝ) (ψ : Fin N → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin N, c i * ψ i x

/-- Definitional expansion of `fdExpansion`. -/
theorem fdExpansion_def (N : ℕ) (c : Fin N → ℝ) (ψ : Fin N → ℝ → ℝ) (x : ℝ) :
    fdExpansion N c ψ x = ∑ i : Fin N, c i * ψ i x := rfl

@[simp, grind =]
theorem fdExpansion_apply (N : ℕ) (c : Fin N → ℝ) (ψ : Fin N → ℝ → ℝ) (x : ℝ) :
    fdExpansion N c ψ x = ∑ i : Fin N, c i * ψ i x := rfl

/-- Interval integrability of `fdBoxBasis N h i * f` on `[0, N * h]` for continuous `f` and
`0 < h`. -/
theorem intervalIntegrable_fdBoxBasis_mul {N : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin N)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x ↦ fdBoxBasis N h i x * f x) volume 0 ((N : ℝ) * h) := by
  set a : ℝ := (i : ℝ) * h
  set b : ℝ := ((i : ℝ) + 1) * h
  set L : ℝ := (N : ℝ) * h
  have h0a : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hab : a ≤ b := mul_le_mul_of_nonneg_right (by linarith) hh.le
  have hbL : b ≤ L := mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) hh.le
  have hp1 : IntervalIntegrable (fun x ↦ fdBoxBasis N h i x * f x) volume 0 a := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo ?_
    rw [Set.uIoo_of_le h0a]; intro x hx
    simp only [fdBoxBasis_apply, ite_mul, one_mul, zero_mul]
    exact (ite_eq_right_iff.mpr (fun hm ↦ by exfalso; linarith [hx.2, hm.1])).symm
  have hp2 : IntervalIntegrable (fun x ↦ fdBoxBasis N h i x * f x) volume a b := by
    refine (hf.intervalIntegrable a b).congr_uIoo ?_
    rw [Set.uIoo_of_le hab]; intro x hx
    simp only [fdBoxBasis_apply]
    rw [ite_eq_left_iff.mpr (fun hm ↦ absurd ⟨hx.1.le, hx.2⟩ hm), one_mul]
  have hp3 : IntervalIntegrable (fun x ↦ fdBoxBasis N h i x * f x) volume b L := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo ?_
    rw [Set.uIoo_of_le hbL]; intro x hx
    simp only [fdBoxBasis_apply]
    rw [ite_eq_right_iff.mpr (fun hm ↦ by exfalso; linarith [hx.1, hm.2]), zero_mul]
  exact (hp1.trans hp2).trans hp3

/-- `fdBoxBasis N h i` is interval integrable on `[0, N * h]` when `0 < h`. -/
theorem intervalIntegrable_fdBoxBasis {N : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin N) :
    IntervalIntegrable (fdBoxBasis N h i) volume 0 ((N : ℝ) * h) := by
  have h0 := intervalIntegrable_fdBoxBasis_mul hh i continuous_const (f := fun _ ↦ (1 : ℝ))
  simpa only [mul_one] using h0

/-- $L^2([0, N h])$ orthogonality of the finite-difference box basis: for `0 < h`,
`∫ x in 0..(N : ℝ) * h, fdBoxBasis N h i x * fdBoxBasis N h j x = if i = j then h else 0`. -/
theorem fdBoxBasis_orthogonality {N : ℕ} {h : ℝ} (hh : 0 < h) (i j : Fin N) :
    ∫ x in (0 : ℝ)..(N : ℝ) * h, fdBoxBasis N h i x * fdBoxBasis N h j x =
      if i = j then h else 0 := by
  by_cases hij : i = j
  · subst hij
    simp_rw [fdBoxBasis_mul_self, ite_true]
    set a : ℝ := (i : ℝ) * h
    set b : ℝ := ((i : ℝ) + 1) * h
    set L : ℝ := (N : ℝ) * h
    have h0a : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh.le
    have hab : a ≤ b := mul_le_mul_of_nonneg_right (by linarith) hh.le
    have hbL : b ≤ L := mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) hh.le
    have hi1 : IntervalIntegrable (fdBoxBasis N h i) volume 0 a := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo ?_
      rw [Set.uIoo_of_le h0a]; intro x hx
      rw [fdBoxBasis_apply, ite_eq_right_iff.mpr (fun hm ↦ by exfalso; linarith [hx.2, hm.1])]
    have hi2 : IntervalIntegrable (fdBoxBasis N h i) volume a b := by
      refine (intervalIntegrable_const (c := (1 : ℝ))).congr_uIoo ?_
      rw [Set.uIoo_of_le hab]; intro x hx
      rw [fdBoxBasis_apply, ite_eq_left_iff.mpr (fun hm ↦ absurd ⟨hx.1.le, hx.2⟩ hm)]
    have hi3 : IntervalIntegrable (fdBoxBasis N h i) volume b L := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo ?_
      rw [Set.uIoo_of_le hbL]; intro x hx
      rw [fdBoxBasis_apply, ite_eq_right_iff.mpr (fun hm ↦ by exfalso; linarith [hx.1, hm.2])]
    have hI1 : ∫ x in (0 : ℝ)..a, fdBoxBasis N h i x = 0 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le h0a (fun x hx ↦ by
        rw [fdBoxBasis_apply, ite_eq_right_iff.mpr (fun hm ↦ by exfalso; linarith [hx.2, hm.1])]),
        intervalIntegral.integral_zero]
    have hI2 : ∫ x in a..b, fdBoxBasis N h i x = h := by
      rw [intervalIntegral.integral_congr_Ioo_of_le hab (fun x hx ↦ by
        rw [fdBoxBasis_apply, ite_eq_left_iff.mpr (fun hm ↦ absurd ⟨hx.1.le, hx.2⟩ hm)]),
        intervalIntegral.integral_const, smul_eq_mul]
      dsimp [a, b]; ring
    have hI3 : ∫ x in b..L, fdBoxBasis N h i x = 0 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le hbL (fun x hx ↦ by
        rw [fdBoxBasis_apply, ite_eq_right_iff.mpr (fun hm ↦ by exfalso; linarith [hx.1, hm.2])]),
        intervalIntegral.integral_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hI1, hI2, hI3]
    ring
  · have hzero : (fun x ↦ fdBoxBasis N h i x * fdBoxBasis N h j x) = fun _ ↦ (0 : ℝ) := by
      ext x; exact fdBoxBasis_mul_ne hh hij x
    rw [hzero, intervalIntegral.integral_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]

/-- Exact box-basis inner product against an `fdExpansion`:
`∫ x in 0..(N : ℝ) * h, fdBoxBasis N h i x * fdExpansion N c (fdBoxBasis N h) x = c i * h`. -/
theorem integral_fdBoxBasis_mul_fdExpansion {N : ℕ} {h : ℝ} (hh : 0 < h)
    (c : Fin N → ℝ) (i : Fin N) :
    ∫ x in (0 : ℝ)..(N : ℝ) * h,
        fdBoxBasis N h i x * fdExpansion N c (fdBoxBasis N h) x = c i * h := by
  have hrew : (fun x ↦ fdBoxBasis N h i x * fdExpansion N c (fdBoxBasis N h) x) =
      fun x ↦ ∑ j : Fin N, c j * (fdBoxBasis N h i x * fdBoxBasis N h j x) := by
    ext x; simp only [fdExpansion_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable (fun x ↦ c j * (fdBoxBasis N h i x * fdBoxBasis N h j x))
        volume 0 ((N : ℝ) * h) := fun j _ ↦ by
    by_cases hij : i = j
    · subst hij
      simp_rw [fdBoxBasis_mul_self]
      exact (intervalIntegrable_fdBoxBasis hh i).const_mul _
    · simp_rw [fdBoxBasis_mul_ne hh hij, mul_zero]; exact IntervalIntegrable.zero
  rw [hrew, intervalIntegral.integral_finsetSum hint]
  simp_rw [intervalIntegral.integral_const_mul, fdBoxBasis_orthogonality hh i]
  simp [mul_comm]

end FDBoxBasis

/-! ### 2. Global POD (G-POD) -/

section GPOD

/-- Global POD snapshot matrix `X : Matrix (Fin N) (Fin s) ℝ` stacking coefficient vectors
`c k : Fin N → ℝ` as columns. -/
def gpodSnapshotMatrix {N s : ℕ} (c : Fin s → Fin N → ℝ) : Matrix (Fin N) (Fin s) ℝ :=
  fun i k ↦ c k i

/-- Definitional expansion of `gpodSnapshotMatrix`. -/
theorem gpodSnapshotMatrix_def {N s : ℕ} (c : Fin s → Fin N → ℝ) :
    gpodSnapshotMatrix c = fun i k ↦ c k i := rfl

@[simp, grind =]
theorem gpodSnapshotMatrix_apply {N s : ℕ} (c : Fin s → Fin N → ℝ) (i : Fin N) (k : Fin s) :
    gpodSnapshotMatrix c i k = c k i := rfl

/-- Projection of `c : Fin N → ℝ` onto `Φ : Matrix (Fin N) (Fin r) ℝ`, namely `a = Φᵀ *ᵥ c`. -/
def gpodProjectCoeff {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) (c : Fin N → ℝ) : Fin r → ℝ :=
  Φᵀ *ᵥ c

/-- Definitional expansion of `gpodProjectCoeff`. -/
theorem gpodProjectCoeff_def {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) (c : Fin N → ℝ) :
    gpodProjectCoeff Φ c = Φᵀ *ᵥ c := rfl

@[simp, grind =]
theorem gpodProjectCoeff_apply {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) (c : Fin N → ℝ)
    (j : Fin r) : gpodProjectCoeff Φ c j = ∑ i : Fin N, Φ i j * c i := rfl

/-- Reconstruction `c_r = Φ *ᵥ a` from reduced POD coordinates `a : Fin r → ℝ`. -/
def gpodReconstruct {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) (a : Fin r → ℝ) : Fin N → ℝ :=
  Φ *ᵥ a

/-- Definitional expansion of `gpodReconstruct`. -/
theorem gpodReconstruct_def {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) (a : Fin r → ℝ) :
    gpodReconstruct Φ a = Φ *ᵥ a := rfl

@[simp, grind =]
theorem gpodReconstruct_apply {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) (a : Fin r → ℝ)
    (i : Fin N) : gpodReconstruct Φ a i = ∑ j : Fin r, Φ i j * a j := rfl

/-- Projecting onto `Φ` and lifting back gives `(Φ * Φᵀ) *ᵥ c`. -/
theorem gpodReconstruct_gpodProjectCoeff {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ)
    (c : Fin N → ℝ) :
    gpodReconstruct Φ (gpodProjectCoeff Φ c) = (Φ * Φᵀ) *ᵥ c := by
  simp [gpodReconstruct_def, gpodProjectCoeff_def, Matrix.mulVec_mulVec]

/-- Bridge to `ReducedOrder.podProject`: projecting `c` onto the columns of `Φ` matches
`ReducedOrder.podProject` in `EuclideanSpace ℝ (Fin N)`. -/
theorem toLp_gpodReconstruct_gpodProjectCoeff_eq_podProject {N r : ℕ}
    (Φ : Matrix (Fin N) (Fin r) ℝ) (c : Fin N → ℝ) :
    WithLp.toLp 2 (gpodReconstruct Φ (gpodProjectCoeff Φ c)) =
      ReducedOrder.podProject (fun j ↦ WithLp.toLp 2 fun i ↦ Φ i j) (WithLp.toLp 2 c) := by
  ext i
  rw [ReducedOrder.podProject_def]
  have hsum : (∑ j : Fin r, ⟪WithLp.toLp 2 c, WithLp.toLp 2 fun i' ↦ Φ i' j⟫_ℝ •
      WithLp.toLp 2 (fun i' ↦ Φ i' j)).ofLp i =
      ∑ j : Fin r, ⟪WithLp.toLp 2 c, WithLp.toLp 2 fun i' ↦ Φ i' j⟫_ℝ * Φ i j := by
    let evalCoord : EuclideanSpace ℝ (Fin N) →+ ℝ := ⟨⟨fun y ↦ y.ofLp i, rfl⟩, fun _ _ ↦ rfl⟩
    exact map_sum evalCoord _ _
  rw [hsum]
  simp only [gpodReconstruct_apply, gpodProjectCoeff_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i' _ ↦ by ring

/-- When `Φᵀ * Φ = 1`, projection is a left inverse to reconstruction. -/
theorem gpodProjectCoeff_gpodProject_leftInverse {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ)
    (hΦ : Φᵀ * Φ = 1) (a : Fin r → ℝ) :
    gpodProjectCoeff Φ (gpodReconstruct Φ a) = a := by
  rw [gpodProjectCoeff_def, gpodReconstruct_def, Matrix.mulVec_mulVec, hΦ, Matrix.one_mulVec]

/-- Rank bound `(M * Mᵀ * X).rank ≤ r` for any `M : Matrix (Fin N) (Fin r) ℝ`. -/
theorem rank_mul_transpose_mul_le {N r : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix (Fin N) (Fin r) ℝ) (X : Matrix (Fin N) ι ℝ) :
    (M * Mᵀ * X).rank ≤ r :=
  (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width M))

section EckartYoung

open scoped Matrix.Norms.Frobenius

/-- **G-POD Eckart–Young optimality.** For any snapshot matrix `X : Matrix (Fin N) ι ℝ` and
any basis matrix `M : Matrix (Fin N) (Fin r) ℝ`, the truncated SVD `X.truncatedSVD r` achieves
Frobenius error at most `‖X - M * Mᵀ * X‖_F ^ 2`. -/
theorem gpod_eckart_young_optimality {N r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix (Fin N) ι ℝ) (M : Matrix (Fin N) (Fin r) ℝ) :
    ‖X - X.truncatedSVD r‖ ^ 2 ≤ ‖X - M * Mᵀ * X‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sub_truncatedSVD_sq X r]
  exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le X
    (rank_mul_transpose_mul_le M X)

/-- Squared Frobenius projection error of `gpodSnapshotMatrix c` onto `M` equals the sum of
squared Euclidean residuals across all snapshots. -/
theorem gpod_proj_error_eq_sum_col_proj_error {N r s : ℕ} (c : Fin s → Fin N → ℝ)
    (M : Matrix (Fin N) (Fin r) ℝ) :
    ‖gpodSnapshotMatrix c - M * Mᵀ * gpodSnapshotMatrix c‖ ^ 2 =
      ∑ k : Fin s, ∑ i : Fin N, (c k i - (M *ᵥ (Mᵀ *ᵥ c k)) i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin N, ∑ k : Fin s,
      ‖(gpodSnapshotMatrix c - M * Mᵀ * gpodSnapshotMatrix c) i k‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : (M * Mᵀ * gpodSnapshotMatrix c) i k = (M *ᵥ (Mᵀ *ᵥ c k)) i := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      gpodSnapshotMatrix_apply, Finset.mul_sum]
  rw [Matrix.sub_apply, gpodSnapshotMatrix_apply, hcol, Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- **Attainment of minimal G-POD projection error.** Whenever `r ≤ N`, the first `r` left
singular vectors of `X` form an orthonormal matrix `Φ : Matrix (Fin N) (Fin r) ℝ` (`Φᵀ * Φ = 1`)
such that `Φ * Φᵀ * X = X.truncatedSVD r`, minimizing `‖X - M * Mᵀ * X‖_F ^ 2` over all
`M : Matrix (Fin N) (Fin r) ℝ`. -/
theorem exists_gpodBasis_eq_truncatedSVD {N r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hr : r ≤ N) (X : Matrix (Fin N) ι ℝ) :
    ∃ Φ : Matrix (Fin N) (Fin r) ℝ,
      Φᵀ * Φ = 1 ∧ Φ * Φᵀ * X = X.truncatedSVD r ∧
        ∀ M : Matrix (Fin N) (Fin r) ℝ, ‖X - Φ * Φᵀ * X‖ ^ 2 ≤ ‖X - M * Mᵀ * X‖ ^ 2 := by
  let L := X.toEuclideanLin
  obtain ⟨w, hw⟩ := L.exists_orthonormalBasis_apply_eq_leftSingularVector
  have hfinN : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  let e : Fin N ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) := finCongr hfinN.symm
  let Φ : Matrix (Fin N) (Fin r) ℝ := fun i j ↦ w (e (Fin.castLE hr j)) i
  have hΦ_orth : Φᵀ * Φ = 1 := by
    ext j₁ j₂; rw [Matrix.mul_apply]
    have hdot : ∑ x : Fin N, Φᵀ j₁ x * Φ x j₂ =
        ⟪w (e (Fin.castLE hr j₁)), w (e (Fin.castLE hr j₂))⟫_ℝ := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      change Φ x j₁ * Φ x j₂ = (w (e (Fin.castLE hr j₂))).ofLp x *
        (w (e (Fin.castLE hr j₁))).ofLp x
      dsimp [Φ]; ring
    rw [hdot, orthonormal_iff_ite.mp w.orthonormal, Matrix.one_apply]
    congr 1
    exact propext ⟨fun h ↦ Fin.castLE_injective hr (e.injective h), fun h ↦ by subst h; rfl⟩
  have hΦ_eq : Φ * Φᵀ * X = X.truncatedSVD r := by
    refine Matrix.toEuclideanLin.injective ?_
    have hV : ∀ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)),
        (Φ * Φᵀ * X).toEuclideanLin (L.rightSingularBasis k) =
          (X.truncatedSVD r).toEuclideanLin (L.rightSingularBasis k) := by
      intro k
      let V := L.rightSingularBasis.spanIndices {i | (i : ℕ) < r}
      have htr : (X.truncatedSVD r).toEuclideanLin (L.rightSingularBasis k) =
          L (V.starProjection (L.rightSingularBasis k)) := by
        rw [Matrix.truncatedSVD_def]; simp [L, V]
      have hLHS : (Φ * Φᵀ * X).toEuclideanLin (L.rightSingularBasis k) =
          ∑ j : Fin r, ⟪w (e (Fin.castLE hr j)), L (L.rightSingularBasis k)⟫_ℝ •
            w (e (Fin.castLE hr j)) := by
        rw [show (Φ * Φᵀ * X).toEuclideanLin (L.rightSingularBasis k) =
          (Φ * Φᵀ).toEuclideanLin (L (L.rightSingularBasis k)) by
          simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]]
        ext i
        change ((Φ * Φᵀ) *ᵥ (L (L.rightSingularBasis k)).ofLp) i =
          (∑ j : Fin r, ⟪w (e (Fin.castLE hr j)), L (L.rightSingularBasis k)⟫_ℝ •
            w (e (Fin.castLE hr j))) i
        simp only [Matrix.mulVec, dotProduct]
        have hmul_sum : (∑ x : Fin N, (Φ * Φᵀ) i x * (L (L.rightSingularBasis k)).ofLp x) =
            ∑ j : Fin r, (∑ x : Fin N, Φ i j * Φ x j * (L (L.rightSingularBasis k)).ofLp x) := by
          simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; exact Finset.sum_comm
        rw [hmul_sum]
        let evalCoord : EuclideanSpace ℝ (Fin N) →+ ℝ := ⟨⟨fun y ↦ y.ofLp i, rfl⟩, fun _ _ ↦ rfl⟩
        have hsum_i : (∑ j : Fin r, ⟪w (e (Fin.castLE hr j)),
            L (L.rightSingularBasis k)⟫_ℝ • w (e (Fin.castLE hr j))).ofLp i =
            ∑ j : Fin r, ⟪w (e (Fin.castLE hr j)), L (L.rightSingularBasis k)⟫_ℝ *
              (w (e (Fin.castLE hr j))).ofLp i := map_sum evalCoord _ _
        rw [hsum_i]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hterm : (∑ x : Fin N, Φ i j * Φ x j * (L (L.rightSingularBasis k)).ofLp x) =
            (∑ x : Fin N, Φ x j * (L (L.rightSingularBasis k)).ofLp x) * Φ i j := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hterm]; congr 1; simp [PiLp.inner_apply, mul_comm, Φ]
      rw [hLHS, htr, L.apply_rightSingularBasis k]
      by_cases hσ : L.singularValues k = 0
      · by_cases hk : (k : ℕ) < r
        · have hk_mem : k ∈ {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) |
              (i : ℕ) < r} := hk
          rw [Submodule.starProjection_eq_self_iff.mpr
            (L.rightSingularBasis.mem_spanIndices_of_mem hk_mem),
            L.apply_rightSingularBasis k]
          simp [hσ]
        · have hk_mem : k ∈ {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) |
              (i : ℕ) < r}ᶜ := hk
          have horth : L.rightSingularBasis k ∈ Vᗮ :=
            L.rightSingularBasis.orthogonal_spanIndices _ ▸
              L.rightSingularBasis.mem_spanIndices_of_mem hk_mem
          rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero]
          simp [hσ]
      · have hk_lt_N : (k : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
          by_contra hge; exact hσ (L.singularValues_of_finrank_le_right (not_lt.mp hge))
        let k' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) := ⟨k, hk_lt_N⟩
        have hw_k : w k' = L.leftSingularVector k := hw k k' rfl hσ
        simp_rw [← hw_k, real_inner_smul_right, orthonormal_iff_ite.mp w.orthonormal]
        by_cases hk : (k : ℕ) < r
        · have hk_mem : k ∈ {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) |
              (i : ℕ) < r} := hk
          have hk_eq : e (Fin.castLE hr ⟨k, hk⟩) = k' := by ext; rfl
          have hsum_single : (∑ j : Fin r, ((L.singularValues k : ℝ) *
              if e (Fin.castLE hr j) = k' then 1 else 0) • w (e (Fin.castLE hr j))) =
              (L.singularValues k : ℝ) • w k' := by
            rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp only [hk_eq, ite_true, mul_one]
            · intro j _ hne
              have hjne : e (Fin.castLE hr j) ≠ k' := fun h ↦
                hne (Fin.castLE_injective hr (e.injective (h.trans hk_eq.symm)))
              simp [hjne]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          change (∑ x : Fin r, ((L.singularValues k : ℝ) *
              if e (Fin.castLE hr x) = k' then 1 else 0) • w (e (Fin.castLE hr x))) = _
          rw [hsum_single, hw_k, Submodule.starProjection_eq_self_iff.mpr
            (L.rightSingularBasis.mem_spanIndices_of_mem hk_mem), L.apply_rightSingularBasis k]; rfl
        · have hk_mem : k ∈ {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) |
              (i : ℕ) < r}ᶜ := hk
          have horth : L.rightSingularBasis k ∈ Vᗮ :=
            L.rightSingularBasis.orthogonal_spanIndices _ ▸
              L.rightSingularBasis.mem_spanIndices_of_mem hk_mem
          rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hjne : e (Fin.castLE hr j) ≠ k' := fun h ↦
            hk (by have hval : (j : ℕ) = k := by simpa [e, k'] using congrArg Fin.val h
                   exact hval ▸ j.isLt)
          simp [hjne]
    refine L.rightSingularBasis.toBasis.ext fun k ↦ hV k
  refine ⟨Φ, hΦ_orth, hΦ_eq, fun M ↦ ?_⟩
  rw [hΦ_eq]; exact gpod_eckart_young_optimality X M

end EckartYoung

/-- Reduced G-POD basis function `φ_j(x) = ∑ i, Φ i j * ψ i x`. -/
def gpodBasisFn {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) (ψ : Fin N → ℝ → ℝ)
    (j : Fin r) (x : ℝ) : ℝ := ∑ i : Fin N, Φ i j * ψ i x

/-- Definitional expansion of `gpodBasisFn`. -/
theorem gpodBasisFn_def {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) (ψ : Fin N → ℝ → ℝ)
    (j : Fin r) (x : ℝ) : gpodBasisFn Φ ψ j x = ∑ i : Fin N, Φ i j * ψ i x := rfl

@[simp, grind =]
theorem gpodBasisFn_apply {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) (ψ : Fin N → ℝ → ℝ)
    (j : Fin r) (x : ℝ) : gpodBasisFn Φ ψ j x = ∑ i : Fin N, Φ i j * ψ i x := rfl

/-- Equivalence between FOM-space POD expansion and reduced POD-basis expansion:
`∑ i, (Φ *ᵥ a) i * ψ i x = ∑ j, a j * gpodBasisFn Φ ψ j x`. -/
theorem gpod_expansion_eq {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) (ψ : Fin N → ℝ → ℝ)
    (a : Fin r → ℝ) (x : ℝ) :
    ∑ i : Fin N, (Φ *ᵥ a) i * ψ i x = ∑ j : Fin r, a j * gpodBasisFn Φ ψ j x := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, gpodBasisFn_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact $L^2([0, N h])$ Gram matrix identity for G-POD basis functions
built from `fdBoxBasis`. -/
theorem integral_gpodBasisFn_mul_fdBoxBasis {N r : ℕ} {h : ℝ} (hh : 0 < h)
    (Φ : Matrix (Fin N) (Fin r) ℝ) (j₁ j₂ : Fin r) :
    ∫ x in (0 : ℝ)..(N : ℝ) * h,
        gpodBasisFn Φ (fdBoxBasis N h) j₁ x * gpodBasisFn Φ (fdBoxBasis N h) j₂ x =
      h * (Φᵀ * Φ) j₁ j₂ := by
  have hrew : (fun x ↦ gpodBasisFn Φ (fdBoxBasis N h) j₁ x *
      gpodBasisFn Φ (fdBoxBasis N h) j₂ x) = fun x ↦ ∑ i₁ : Fin N, ∑ i₂ : Fin N,
        (Φ i₁ j₁ * Φ i₂ j₂) * (fdBoxBasis N h i₁ x * fdBoxBasis N h i₂ x) := by
    ext x; rw [gpodBasisFn_apply, gpodBasisFn_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ ↦ by ring
  have hint_inner : ∀ i₁ i₂ : Fin N, IntervalIntegrable
      (fun x ↦ (Φ i₁ j₁ * Φ i₂ j₂) * (fdBoxBasis N h i₁ x * fdBoxBasis N h i₂ x))
      volume 0 ((N : ℝ) * h) := fun i₁ i₂ ↦ by
    by_cases hij : i₁ = i₂
    · subst hij; simp_rw [fdBoxBasis_mul_self]
      exact (intervalIntegrable_fdBoxBasis hh i₁).const_mul _
    · simp_rw [fdBoxBasis_mul_ne hh hij, mul_zero]; exact IntervalIntegrable.zero
  have hint_outer : ∀ i₁ ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable (fun x ↦
      ∑ i₂ : Fin N, (Φ i₁ j₁ * Φ i₂ j₂) * (fdBoxBasis N h i₁ x * fdBoxBasis N h i₂ x))
      volume 0 ((N : ℝ) * h) := fun i₁ _ ↦ by
    have heq : (fun x ↦ ∑ i₂ : Fin N,
        (Φ i₁ j₁ * Φ i₂ j₂) * (fdBoxBasis N h i₁ x * fdBoxBasis N h i₂ x)) = ∑ i₂ : Fin N,
        fun x ↦ (Φ i₁ j₁ * Φ i₂ j₂) * (fdBoxBasis N h i₁ x * fdBoxBasis N h i₂ x) := by ext x; simp
    rw [heq]; exact IntervalIntegrable.sum Finset.univ fun i₂ _ ↦ hint_inner i₁ i₂
  rw [hrew, intervalIntegral.integral_finsetSum hint_outer]
  have hsum : (∑ i₁ : Fin N, ∫ x in (0 : ℝ)..(N : ℝ) * h, ∑ i₂ : Fin N,
      (Φ i₁ j₁ * Φ i₂ j₂) * (fdBoxBasis N h i₁ x * fdBoxBasis N h i₂ x)) =
      ∑ i₁ : Fin N, ∑ i₂ : Fin N, (Φ i₁ j₁ * Φ i₂ j₂) *
        ∫ x in (0 : ℝ)..(N : ℝ) * h, fdBoxBasis N h i₁ x * fdBoxBasis N h i₂ x := by
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun i₂ _ ↦ hint_inner i₁ i₂]
    exact Finset.sum_congr rfl fun i₂ _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hsum]
  simp_rw [fdBoxBasis_orthogonality hh, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← Finset.sum_mul, Matrix.mul_apply, Matrix.transpose_apply]
  rw [mul_comm h]

/-- $L^2([0, N h])$ orthogonality of G-POD basis functions when `Φᵀ * Φ = 1`. -/
theorem gpodBasisFn_orthogonality {N r : ℕ} {h : ℝ} (hh : 0 < h)
    {Φ : Matrix (Fin N) (Fin r) ℝ} (hΦ : Φᵀ * Φ = 1) (j₁ j₂ : Fin r) :
    ∫ x in (0 : ℝ)..(N : ℝ) * h,
        gpodBasisFn Φ (fdBoxBasis N h) j₁ x * gpodBasisFn Φ (fdBoxBasis N h) j₂ x =
      if j₁ = j₂ then h else 0 := by
  rw [integral_gpodBasisFn_mul_fdBoxBasis hh Φ j₁ j₂, hΦ, Matrix.one_apply]
  split_ifs <;> ring

end GPOD

end Papers.arxiv_2409_08793
