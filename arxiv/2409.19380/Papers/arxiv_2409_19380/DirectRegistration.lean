module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Bernal, Jim Lawrence, Gunay Dogan,
   Charles Hagwood, "On Computing Elastic Shape Distances between Curves in d-dimensional
   Space", arXiv:2409.19380, https://arxiv.org/abs/2409.19380, DOI:
   https://doi.org/10.6028/NIST.TN.2164. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19380.AdaptiveDP
public import Papers.arxiv_2409_19380.AdaptiveDPGeneral
public import Papers.arxiv_2409_19380.FFTAlignment

/-!
# One-Starting-Point-at-a-Time Alternating Registration (`Procedure 1` & `Procedure 1'`)

Formalization under standard Lean axioms of the general-grid dynamic-programming diffeomorphism
bridge and the direct one-starting-point-at-a-time alternating registration algorithms
(`Procedure 1` and `Procedure 1'`) for computing elastic registrations and discretized elastic
shape distances between curves in `d`-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)`:

1. **General-grid dynamic-programming bridge (`fullValidGridSet`, `solveDPDiffeom`)**:
   maximal valid dynamic-programming grid vertex set on arbitrary `N × M` partitions (`N, M ≥ 2`),
   the general-grid solver `solveDPDiffeom`, boundary and strict-monotonicity guarantees, exact
   diagonal self-alignment (`solveDPDiffeom_self`, `discrDiffeoEnergy_solveDPDiffeom_self`), and
   the deterministic minimum-score selector `selectMinBy`.
2. **Procedure 1 (`procedure1AtShift`, `procedure1`)**: one-starting-point-at-a-time alternating
   Kabsch–Umeyama and multiresolution `adapt-DP` (`adaptDPGen`, default `lstrp = 30`) registration
   minimizing `discrMismatchEnergy₁` over candidate shifts `t₀ ∈ K`, post-warping rotation
   optimality over `SO(d)` and descent relative to the initial rotation, singleton open-curve
   specialization `K = {t₀}`, shift optimality across `K`, `d = 1` identity-rotation
   specialization, and exact zero-energy recovery under rigid and shift alignment.
3. **Procedure 1' (`procedure1Prime`, `procedure1PrimeAdaptDP`)**: one-dimensional open-curve
   registration across distinct partitions `P₁ : UnitPartition N` and `P₂ : UnitPartition M`
   (allowing `N ≠ M`) using `adaptDPGen` (default `lstrp = 30`), together with its dyadic
   `adaptDP` specialization `procedure1PrimeAdaptDP`, agreement with `discrMismatchEnergy₂` at
   `(0, 1)` on common partitions, and exact zero-energy self-registration.

## Main declarations

* `fullValidGridSet`, `fullValidGridSet_def`, `mem_fullValidGridSet`,
  `fullValidGridSet_eq_fullInteriorGridSet`, `isValidGridSet_fullValidGridSet`,
  `diag_mem_fullValidGridSet`
* `solveDPDiffeom`, `solveDPDiffeom_def`, `solveDPDiffeom_zero`, `solveDPDiffeom_last`,
  `solveDPDiffeom_strictMono`, `solveDPDiffeom_mem_Icc`, `solveDPDiffeom_self`,
  `discrDiffeoEnergy_solveDPDiffeom_self`
* `eq_of_discrRotEnergy_eq_zero`, `selectMinBy`, `selectMinBy_def`, `selectMinBy_nil`,
  `selectMinBy_cons`, `selectMinBy_mem`, `selectMinBy_le_init`, `selectMinBy_le`
* `Procedure1Output`, `procedure1AtShift`, `procedure1AtShift_def`, `procedure1`, `procedure1_def`,
  `discrMismatchEnergy₁_nonneg`, `discrMismatchEnergy₁_eq_discrRotEnergy`,
  `procedure1AtShift_rot_minimizes_energy`, `procedure1AtShift_energy_le_initRot`,
  `procedure1_singleton`, `procedure1_t₀_mem`, `procedure1_rot_mem_so`, `procedure1_rot_fin_one`,
  `procedure1_γ_zero`, `procedure1_γ_last`, `procedure1_γ_strictMono`, `procedure1_γ_mem_Icc`,
  `procedure1_energy_eq`, `procedure1_energy_nonneg`, `procedure1_β₁Reg`, `procedure1_q₁Reg`,
  `procedure1_rot_minimizes_energy`, `procedure1_energy_le_atShift`,
  `procedure1_energy_eq_zero_of_exact`
* `Procedure1PrimeOutput`, `procedure1Prime`, `procedure1Prime_def`, `procedure1Prime_t₀`,
  `procedure1Prime_rot`, `procedure1Prime_γ_zero`, `procedure1Prime_γ_last`,
  `procedure1Prime_γ_strictMono`, `procedure1Prime_γ_mem_Icc`,
  `procedure1Prime_energy_eq_discrDiffeoEnergy`, `procedure1Prime_energy_nonneg`,
  `procedure1Prime_energy_eq_discrMismatchEnergy₂`, `procedure1Prime_energy_eq_zero_of_eq`,
  `procedure1PrimeAdaptDP`, `procedure1PrimeAdaptDP_def`, `procedure1PrimeAdaptDP_γ_zero`,
  `procedure1PrimeAdaptDP_γ_last`, `procedure1PrimeAdaptDP_γ_strictMono`,
  `procedure1PrimeAdaptDP_γ_mem_Icc`, `procedure1PrimeAdaptDP_energy_eq_discrDiffeoEnergy`,
  `procedure1PrimeAdaptDP_energy_nonneg`

## Source correspondence

* `paperesdistd.tex` (arXiv:2409.19380v1):
  - Section 4, Equation (10) and Procedure 1 (lines 937–1093): `Procedure1Output`,
    `procedure1AtShift`, `procedure1`, `discrMismatchEnergy₁_eq_discrRotEnergy`,
    `procedure1AtShift_rot_minimizes_energy`, `procedure1AtShift_energy_le_initRot`,
    `procedure1_singleton`, `procedure1_energy_le_atShift`, `procedure1_energy_eq_zero_of_exact`.
  - Section 4, Procedure 1' (lines 1094–1130): `Procedure1PrimeOutput`, `procedure1Prime`,
    `procedure1PrimeAdaptDP`, `procedure1Prime_energy_eq_discrDiffeoEnergy`,
    `procedure1Prime_energy_eq_discrMismatchEnergy₂`, `procedure1Prime_energy_eq_zero_of_eq`.

## Formalization Notes

None.
-/

public section

open Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2409_19380

/-! ### 1. General-Grid Dynamic-Programming Diffeomorphism Bridge & Selection Helpers -/

/-- Full valid grid vertex set on `Fin N × Fin M` (`2 ≤ N`, `2 ≤ M`) consisting of the origin
`(0, 0)`, the terminal corner `(N - 1, M - 1)`, and all strict interior grid points `(i, j)` with
`0 < i < N - 1` and `0 < j < M - 1`. -/
@[expose] def fullValidGridSet {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    Finset (Fin N × Fin M) :=
  insert (gridOrigin hN hM)
    (insert (gridTerminal hN hM)
      (Finset.univ.filter fun p : Fin N × Fin M ↦
        0 < p.1.1 ∧ p.1.1 < N - 1 ∧ 0 < p.2.1 ∧ p.2.1 < M - 1))

/-- Definitional unfolding of `fullValidGridSet`. -/
theorem fullValidGridSet_def {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    fullValidGridSet hN hM =
      insert (gridOrigin hN hM)
        (insert (gridTerminal hN hM)
          (Finset.univ.filter fun p : Fin N × Fin M ↦
            0 < p.1.1 ∧ p.1.1 < N - 1 ∧ 0 < p.2.1 ∧ p.2.1 < M - 1)) := rfl

/-- Membership characterization for `fullValidGridSet`. -/
@[simp, grind =]
theorem mem_fullValidGridSet {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (p : Fin N × Fin M) :
    p ∈ fullValidGridSet hN hM ↔
      p = gridOrigin hN hM ∨
      p = gridTerminal hN hM ∨
      (0 < p.1.1 ∧ p.1.1 < N - 1 ∧ 0 < p.2.1 ∧ p.2.1 < M - 1) := by
  simp [fullValidGridSet]

/-- Identification of `fullValidGridSet` with `fullInteriorGridSet`. -/
theorem fullValidGridSet_eq_fullInteriorGridSet {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    fullValidGridSet hN hM = fullInteriorGridSet hN hM := rfl

/-- `fullValidGridSet hN hM` satisfies `IsValidGridSet hN hM`. -/
theorem isValidGridSet_fullValidGridSet {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    IsValidGridSet hN hM (fullValidGridSet hN hM) :=
  isValidGridSet_fullInteriorGridSet hN hM

/-- On any square `N × N` grid (`2 ≤ N`), every diagonal vertex `(m, m)` belongs to
`fullValidGridSet hN hN`. -/
theorem diag_mem_fullValidGridSet {N : ℕ} (hN : 2 ≤ N) (m : Fin N) :
    (m, m) ∈ fullValidGridSet hN hN :=
  diag_mem_fullInteriorGridSet hN m

/-- General-grid dynamic-programming diffeomorphism solver computing `optDiffeom` on
`fullValidGridSet P₁.hN P₂.hN` with trailing neighborhood width `ω`. -/
@[expose] noncomputable def solveDPDiffeom {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)) (m : Fin N) : ℝ :=
  optDiffeom P₁ P₂ (fullValidGridSet P₁.hN P₂.hN) ω q₁ q₂Interp m

/-- Definitional unfolding of `solveDPDiffeom`. -/
theorem solveDPDiffeom_def {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)) (m : Fin N) :
    solveDPDiffeom P₁ P₂ ω q₁ q₂Interp m =
      optDiffeom P₁ P₂ (fullValidGridSet P₁.hN P₂.hN) ω q₁ q₂Interp m := rfl

/-- Initial boundary value `solveDPDiffeom ... ⟨0, _⟩ = 0`. -/
@[simp, grind =]
theorem solveDPDiffeom_zero {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)) :
    solveDPDiffeom P₁ P₂ ω q₁ q₂Interp ⟨0, by have := P₁.hN; omega⟩ = 0 :=
  optDiffeom_zero P₁ P₂ (fullValidGridSet P₁.hN P₂.hN) ω q₁ q₂Interp
    (isValidGridSet_fullValidGridSet P₁.hN P₂.hN)

/-- Terminal boundary value `solveDPDiffeom ... ⟨N - 1, _⟩ = 1`. -/
@[simp, grind =]
theorem solveDPDiffeom_last {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)) :
    solveDPDiffeom P₁ P₂ ω q₁ q₂Interp ⟨N - 1, by have := P₁.hN; omega⟩ = 1 :=
  optDiffeom_last P₁ P₂ (fullValidGridSet P₁.hN P₂.hN) ω q₁ q₂Interp
    (isValidGridSet_fullValidGridSet P₁.hN P₂.hN)

/-- Strict monotonicity of the discretized diffeomorphism `solveDPDiffeom`. -/
theorem solveDPDiffeom_strictMono {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)) :
    StrictMono (solveDPDiffeom P₁ P₂ ω q₁ q₂Interp) :=
  optDiffeom_strictMono P₁ P₂ (fullValidGridSet P₁.hN P₂.hN) ω q₁ q₂Interp
    (isValidGridSet_fullValidGridSet P₁.hN P₂.hN)

/-- Range containment `solveDPDiffeom ... m ∈ [0, 1]` at every partition node `m`. -/
theorem solveDPDiffeom_mem_Icc {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d)) (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (m : Fin N) :
    solveDPDiffeom P₁ P₂ ω q₁ q₂Interp m ∈ Icc (0 : ℝ) 1 :=
  optDiffeom_mem_Icc P₁ P₂ (fullValidGridSet P₁.hN P₂.hN) ω q₁ q₂Interp
    (isValidGridSet_fullValidGridSet P₁.hN P₂.hN) m

/-- Exact self-alignment identity: when `1 ≤ ω` and `q₁` agrees with `q₂Interp` at all nodes of `P`,
`solveDPDiffeom P P ω q₁ q₂Interp` recovers the identity nodal partition `P.pts`. -/
theorem solveDPDiffeom_self {d N : ℕ} (P : UnitPartition N) {ω : ℕ} (hω : 1 ≤ ω)
    {q₁ : Fin N → EuclideanSpace ℝ (Fin d)} {q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)}
    (hself : ∀ m : Fin N, q₁ m = q₂Interp (P.pts m)) :
    solveDPDiffeom P P ω q₁ q₂Interp = P.pts :=
  funext fun m ↦ optDiffeom_diag_self P (fullValidGridSet P.hN P.hN) hω
    (isValidGridSet_fullValidGridSet P.hN P.hN) (diag_mem_fullValidGridSet P.hN) hself m

/-- Zero diffeomorphism registration energy under exact nodal agreement when `1 ≤ ω`. -/
theorem discrDiffeoEnergy_solveDPDiffeom_self {d N : ℕ} (P : UnitPartition N) {ω : ℕ} (hω : 1 ≤ ω)
    {q₁ : Fin N → EuclideanSpace ℝ (Fin d)} {q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)}
    (hself : ∀ m : Fin N, q₁ m = q₂Interp (P.pts m)) :
    discrDiffeoEnergy P q₁ q₂Interp (solveDPDiffeom P P ω q₁ q₂Interp) = 0 := by
  rw [solveDPDiffeom_self P hω hself, discrDiffeoEnergy_def]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [P.discreteDeriv_pts, Real.sqrt_one, one_smul, hself l, sub_self, norm_zero, sq, mul_zero,
    mul_zero]

private lemma kuRot_if_ne_one_eq {d N : ℕ} (w : Fin N → ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) :
    (if d ≠ 1 then (kabschUmeyama w x y).1 else 1) = (kabschUmeyama w x y).1 := by
  by_cases hd : d = 1
  · subst hd
    simp [kabschUmeyama_fst_fin_one]
  · simp [hd]

private lemma eq_of_sum_pos_mul_norm_sub_sq_eq_zero {d N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ l : Fin N, 0 < w l) {a b : Fin N → EuclideanSpace ℝ (Fin d)}
    (hsum : (∑ l : Fin N, w l * ‖a l - b l‖ ^ 2) = 0) (l : Fin N) :
    a l = b l := by
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hw i).le (sq_nonneg ‖a i - b i‖)).mp hsum l (Finset.mem_univ l)
  rcases mul_eq_zero.mp hall with hw0 | hsq0
  · exact absurd hw0 (hw l).ne'
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Nodal alignment characterization of zero `discrRotEnergy` under strictly positive quadrature
weights: `discrRotEnergy w x y R = 0` implies `R y_l = x_l` at every node `l`. -/
theorem eq_of_discrRotEnergy_eq_zero {d N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ l : Fin N, 0 < w l) {x y : Fin N → EuclideanSpace ℝ (Fin d)}
    {R : Matrix (Fin d) (Fin d) ℝ} (h0 : discrRotEnergy w x y R = 0) (l : Fin N) :
    Matrix.toEuclideanLin R (y l) = x l := by
  rw [discrRotEnergy_def] at h0
  exact (eq_of_sum_pos_mul_norm_sub_sq_eq_zero hw h0 l).symm

/-- Deterministic minimum-score selector over `x₀ :: xs`, scanning left-to-right and updating the
incumbent strictly when `score x < score best`. -/
@[expose] noncomputable def selectMinBy {α : Type*} (score : α → ℝ) (x₀ : α) (xs : List α) : α :=
  xs.foldl (fun best x ↦ if score x < score best then x else best) x₀

/-- Definitional unfolding of `selectMinBy`. -/
theorem selectMinBy_def {α : Type*} (score : α → ℝ) (x₀ : α) (xs : List α) :
    selectMinBy score x₀ xs =
      xs.foldl (fun best x ↦ if score x < score best then x else best) x₀ := rfl

/-- On an empty tail `[]`, `selectMinBy` returns the initial incumbent `x₀`. -/
@[simp, grind =]
theorem selectMinBy_nil {α : Type*} (score : α → ℝ) (x₀ : α) :
    selectMinBy score x₀ [] = x₀ := rfl

/-- On a non-empty list `x :: xs`, `selectMinBy` steps to `if score x < score x₀ then x else x₀`. -/
@[simp, grind =]
theorem selectMinBy_cons {α : Type*} (score : α → ℝ) (x₀ x : α) (xs : List α) :
    selectMinBy score x₀ (x :: xs) =
      selectMinBy score (if score x < score x₀ then x else x₀) xs := rfl

/-- The element selected by `selectMinBy score x₀ xs` belongs to `x₀ :: xs`. -/
theorem selectMinBy_mem {α : Type*} (score : α → ℝ) (x₀ : α) (xs : List α) :
    selectMinBy score x₀ xs ∈ x₀ :: xs := by
  induction xs generalizing x₀ with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    rw [selectMinBy_cons]
    split_ifs
    · exact List.mem_cons_of_mem x₀ (ih x)
    · rcases List.mem_cons.mp (ih x₀) with heq | hmem
      · rw [heq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem x₀ (List.mem_cons_of_mem x hmem)

/-- `selectMinBy score x₀ xs` achieves a score no larger than the initial incumbent `x₀`. -/
theorem selectMinBy_le_init {α : Type*} (score : α → ℝ) (x₀ : α) (xs : List α) :
    score (selectMinBy score x₀ xs) ≤ score x₀ := by
  induction xs generalizing x₀ with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [selectMinBy_cons]
    split_ifs with hlt
    · exact (ih x).trans hlt.le
    · exact ih x₀

/-- `selectMinBy score x₀ xs` achieves a score no larger than every candidate `y ∈ x₀ :: xs`. -/
theorem selectMinBy_le {α : Type*} (score : α → ℝ) (x₀ : α) (xs : List α) :
    ∀ y ∈ x₀ :: xs, score (selectMinBy score x₀ xs) ≤ score y := by
  induction xs generalizing x₀ with
  | nil =>
    intro y hy
    rcases List.mem_singleton.mp hy with heq
    rw [heq]
    exact le_rfl
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with heq | hy'
    · rw [heq]
      exact selectMinBy_le_init score x₀ (x :: xs)
    · rw [selectMinBy_cons]
      rcases List.mem_cons.mp hy' with heq | hy''
      · rw [heq]
        split_ifs with hlt
        · exact selectMinBy_le_init score x xs
        · exact (selectMinBy_le_init score x₀ xs).trans (not_lt.mp hlt)
      · split_ifs with hlt
        · exact ih x y (List.mem_cons_of_mem x hy'')
        · exact ih x₀ y (List.mem_cons_of_mem x₀ hy'')

/-! ### 2. Procedure 1: One-Starting-Point-at-a-Time Alternating Registration -/

/-- Output record of single-shift and full one-starting-point-at-a-time alternating elastic curve
registration. -/
@[ext]
structure Procedure1Output (d N : ℕ) where
  /-- Selected starting-point shift `t₀`. -/
  t₀ : ℝ
  /-- Selected rotation matrix `R ∈ SO(d)`. -/
  rot : Matrix (Fin d) (Fin d) ℝ
  /-- Discretized warping diffeomorphism `γ : Fin N → ℝ`. -/
  γ : Fin N → ℝ
  /-- Discretized elastic registration energy `E^{discr}(t₀, R, γ)`. -/
  energy : ℝ
  /-- Registered first curve samples `β̂₁(t_l) = R β₁(t₀ + γ_l)`. -/
  β₁Reg : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Registered first SRVF samples `q̂₁(t_l) = √(γ̇_l) • R q₁(t₀ + γ_l)`. -/
  q₁Reg : Fin N → EuclideanSpace ℝ (Fin d)

/-- Single-shift execution of the alternating rotation-warping-rotation steps at shift `t₀`:
computes initial Kabsch–Umeyama rotation `RInit`, runs general-grid multiresolution `adapt-DP`
(`adaptDPGen`) for `γ` between `q₂` and `cubicSplineInterp P (RInit q₁(t₀ + ·))` with strip
half-width `lstrp` (default `30`), updates the post-warping Kabsch–Umeyama rotation `RFinal`, and
evaluates `discrMismatchEnergy₁`. -/
@[expose] noncomputable def procedure1AtShift {d N : ℕ}
    (P : UnitPartition N) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) (lstrp : ℕ := 30) :
    Procedure1Output d N :=
  let q₁Init : Fin N → EuclideanSpace ℝ (Fin d) := fun l ↦ q₁Eval (t₀ + P.pts l)
  let RInit : Matrix (Fin d) (Fin d) ℝ :=
    if d ≠ 1 then (kabschUmeyama P.trapWeight q₂ q₁Init).1 else 1
  let q₁Bar : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun l ↦ Matrix.toEuclideanLin RInit (q₁Init l)
  let γ : Fin N → ℝ := adaptDPGen P P q₂ (cubicSplineInterp P q₁Bar) ω lstrp
  let q₁Warp : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun l ↦ Real.sqrt (P.discreteDeriv γ l) • q₁Eval (t₀ + γ l)
  let RFinal : Matrix (Fin d) (Fin d) ℝ :=
    if d ≠ 1 then (kabschUmeyama P.trapWeight q₂ q₁Warp).1 else 1
  let q₁Final : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun l ↦ Matrix.toEuclideanLin RFinal (q₁Warp l)
  { t₀ := t₀
    rot := RFinal
    γ := γ
    energy := discrMismatchEnergy₁ P q₁Eval q₂ t₀ RFinal γ
    β₁Reg := fun l ↦ Matrix.toEuclideanLin RFinal (β₁Eval (t₀ + γ l))
    q₁Reg := q₁Final }

/-- Definitional unfolding of `procedure1AtShift`. -/
theorem procedure1AtShift_def {d N : ℕ}
    (P : UnitPartition N) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) (lstrp : ℕ := 30) :
    procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp =
      let q₁Init := fun l ↦ q₁Eval (t₀ + P.pts l)
      let RInit := if d ≠ 1 then (kabschUmeyama P.trapWeight q₂ q₁Init).1 else 1
      let q₁Bar := fun l ↦ Matrix.toEuclideanLin RInit (q₁Init l)
      let γ := adaptDPGen P P q₂ (cubicSplineInterp P q₁Bar) ω lstrp
      let q₁Warp := fun l ↦ Real.sqrt (P.discreteDeriv γ l) • q₁Eval (t₀ + γ l)
      let RFinal := if d ≠ 1 then (kabschUmeyama P.trapWeight q₂ q₁Warp).1 else 1
      { t₀ := t₀
        rot := RFinal
        γ := γ
        energy := discrMismatchEnergy₁ P q₁Eval q₂ t₀ RFinal γ
        β₁Reg := fun l ↦ Matrix.toEuclideanLin RFinal (β₁Eval (t₀ + γ l))
        q₁Reg := fun l ↦ Matrix.toEuclideanLin RFinal (q₁Warp l) } := rfl

/-- Full one-starting-point-at-a-time alternating elastic registration over a nonempty finite set
of candidate starting points `K : Finset ℝ`, selecting the shift `t₀ ∈ K` minimizing
`(procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp).energy`. -/
@[expose] noncomputable def procedure1 {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) : Procedure1Output d N :=
  match hsort : K.sort (· ≤ ·) with
  | [] =>
    False.elim ((List.ne_nil_of_length_pos
      (by rw [Finset.length_sort]; exact Finset.card_pos.mpr hK)) hsort)
  | t₀ :: ts =>
    selectMinBy Procedure1Output.energy
      (procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp)
      (ts.map fun s ↦ procedure1AtShift P ω β₁Eval q₁Eval q₂ s lstrp)

/-- Definitional unfolding of `procedure1`. -/
theorem procedure1_def {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp =
      match hsort : K.sort (· ≤ ·) with
      | [] =>
        False.elim ((List.ne_nil_of_length_pos
          (by rw [Finset.length_sort]; exact Finset.card_pos.mpr hK)) hsort)
      | t₀ :: ts =>
        selectMinBy Procedure1Output.energy
          (procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp)
          (ts.map fun s ↦ procedure1AtShift P ω β₁Eval q₁Eval q₂ s lstrp) := rfl

/-- Nonnegativity of the first discrete mismatch energy `discrMismatchEnergy₁`. -/
theorem discrMismatchEnergy₁_nonneg {d N : ℕ} (P : UnitPartition N)
    (q₁Eval : ℝ → EuclideanSpace ℝ (Fin d)) (q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (γ : Fin N → ℝ) :
    0 ≤ discrMismatchEnergy₁ P q₁Eval q₂ t₀ R γ := by
  rw [discrMismatchEnergy₁_def]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (P.trapWeight_pos l).le (sq_nonneg _)

/-- Exact identification of `discrMismatchEnergy₁` at fixed `(t₀, γ)` with the Kabsch–Umeyama
rotational alignment energy `discrRotEnergy` between `q₂` and `l ↦ √(γ̇_l) • q₁Eval(t₀ + γ_l)`. -/
theorem discrMismatchEnergy₁_eq_discrRotEnergy {d N : ℕ} (P : UnitPartition N)
    (q₁Eval : ℝ → EuclideanSpace ℝ (Fin d)) (q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (γ : Fin N → ℝ) :
    discrMismatchEnergy₁ P q₁Eval q₂ t₀ R γ =
      discrRotEnergy P.trapWeight q₂
        (fun l ↦ Real.sqrt (P.discreteDeriv γ l) • q₁Eval (t₀ + γ l)) R := by
  rw [discrMismatchEnergy₁_def P, discrRotEnergy_def P.trapWeight]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, norm_sub_rev]

/-- Shift field of `procedure1AtShift` equals `t₀`. -/
@[simp, grind =]
theorem procedure1AtShift_t₀ {d N : ℕ} (P : UnitPartition N) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) (lstrp : ℕ := 30) :
    (procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp).t₀ = t₀ := rfl

/-- Rotation output of `procedure1AtShift` belongs to `SO(d)`. -/
theorem procedure1AtShift_rot_mem_so {d N : ℕ} (P : UnitPartition N) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) (lstrp : ℕ := 30) :
    (procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp).rot ∈
      Matrix.specialOrthogonalGroup (Fin d) ℝ := by
  dsimp [procedure1AtShift]
  rw [kuRot_if_ne_one_eq]
  exact kabschUmeyama_fst_mem_specialOrthogonalGroup _ _ _

/-- In dimension `d = 1`, `procedure1AtShift` returns the identity rotation `1`. -/
@[simp, grind =]
theorem procedure1AtShift_rot_fin_one {N : ℕ} (P : UnitPartition N) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin 1))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin 1)) (t₀ : ℝ) (lstrp : ℕ := 30) :
    (procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp).rot = 1 :=
  (specialOrthogonalGroup_fin_one_eq_singleton_one _).mp
    (procedure1AtShift_rot_mem_so P ω β₁Eval q₁Eval q₂ t₀ lstrp)

/-- Initial boundary value `(procedure1AtShift ...).γ ⟨0, _⟩ = 0`. -/
@[simp, grind =]
theorem procedure1AtShift_γ_zero {d N : ℕ} (P : UnitPartition N) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) (lstrp : ℕ := 30) :
    (procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp).γ ⟨0, by have := P.hN; omega⟩ = 0 :=
  adaptDPGen_zero P P q₂ _ ω lstrp

/-- Terminal boundary value `(procedure1AtShift ...).γ ⟨N - 1, _⟩ = 1`. -/
@[simp, grind =]
theorem procedure1AtShift_γ_last {d N : ℕ} (P : UnitPartition N) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) (lstrp : ℕ := 30) :
    (procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp).γ ⟨N - 1, by have := P.hN; omega⟩ = 1 :=
  adaptDPGen_last P P q₂ _ ω lstrp

/-- Strict monotonicity of `(procedure1AtShift ...).γ`. -/
theorem procedure1AtShift_γ_strictMono {d N : ℕ} (P : UnitPartition N) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) (lstrp : ℕ := 30) :
    StrictMono (procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp).γ :=
  adaptDPGen_strictMono P P q₂ _ ω lstrp

/-- Range containment `(procedure1AtShift ...).γ m ∈ [0, 1]`. -/
theorem procedure1AtShift_γ_mem_Icc {d N : ℕ} (P : UnitPartition N) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) (m : Fin N) (lstrp : ℕ := 30) :
    (procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp).γ m ∈ Icc (0 : ℝ) 1 :=
  adaptDPGen_mem_Icc P P q₂ _ ω lstrp m

/-- Registered first curve samples at shift `t₀` equal `R β₁Eval(t₀ + γ_l)`. -/
theorem procedure1AtShift_β₁Reg {d N : ℕ} (P : UnitPartition N) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) (l : Fin N) (lstrp : ℕ := 30) :
    let out := procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp
    out.β₁Reg l = Matrix.toEuclideanLin out.rot (β₁Eval (t₀ + out.γ l)) := rfl

/-- Registered first SRVF samples at shift `t₀` equal `√(γ̇_l) • R q₁Eval(t₀ + γ_l)`. -/
theorem procedure1AtShift_q₁Reg {d N : ℕ} (P : UnitPartition N) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) (l : Fin N) (lstrp : ℕ := 30) :
    let out := procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp
    out.q₁Reg l =
      Real.sqrt (P.discreteDeriv out.γ l) •
        Matrix.toEuclideanLin out.rot (q₁Eval (t₀ + out.γ l)) :=
  map_smul (Matrix.toEuclideanLin _) _ _

/-- Energy consistency of `procedure1AtShift` with `discrMismatchEnergy₁` and `q₁Reg`. -/
theorem procedure1AtShift_energy_eq {d N : ℕ} (P : UnitPartition N) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) (lstrp : ℕ := 30) :
    let out := procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp
    out.energy = discrMismatchEnergy₁ P q₁Eval q₂ out.t₀ out.rot out.γ ∧
      out.energy = ∑ l : Fin N, P.trapWeight l * ‖out.q₁Reg l - q₂ l‖ ^ 2 := by
  intro out
  refine ⟨rfl, ?_⟩
  change discrMismatchEnergy₁ P q₁Eval q₂ t₀ out.rot out.γ = _
  rw [discrMismatchEnergy₁_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hreg : out.q₁Reg l =
      Real.sqrt (P.discreteDeriv out.γ l) •
        Matrix.toEuclideanLin out.rot (q₁Eval (t₀ + out.γ l)) :=
    procedure1AtShift_q₁Reg P ω β₁Eval q₁Eval q₂ t₀ l lstrp
  rw [hreg]

/-- Nonnegativity of `(procedure1AtShift ...).energy`. -/
theorem procedure1AtShift_energy_nonneg {d N : ℕ} (P : UnitPartition N) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) (lstrp : ℕ := 30) :
    0 ≤ (procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp).energy :=
  discrMismatchEnergy₁_nonneg P q₁Eval q₂ t₀ _ _

/-- Post-warping Kabsch–Umeyama optimality: `(procedure1AtShift ... t₀).rot` globally minimizes
`R ↦ discrMismatchEnergy₁ P q₁Eval q₂ t₀ R (procedure1AtShift ... t₀).γ` over all `R ∈ SO(d)`. -/
theorem procedure1AtShift_rot_minimizes_energy {d N : ℕ} (P : UnitPartition N) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) (lstrp : ℕ := 30) :
    let out := procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp
    ∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      out.energy ≤ discrMismatchEnergy₁ P q₁Eval q₂ t₀ R out.γ := by
  intro out R hR
  change discrMismatchEnergy₁ P q₁Eval q₂ t₀ out.rot out.γ ≤ _
  rw [discrMismatchEnergy₁_eq_discrRotEnergy, discrMismatchEnergy₁_eq_discrRotEnergy]
  have hrot : out.rot =
      (kabschUmeyama P.trapWeight q₂
        (fun l ↦ Real.sqrt (P.discreteDeriv out.γ l) • q₁Eval (t₀ + out.γ l))).1 := by
    dsimp [out, procedure1AtShift]
    exact kuRot_if_ne_one_eq _ _ _
  rw [hrot]
  exact kabschUmeyama_minimizes_discrRotEnergy _ _ _ R hR

/-- Post-warping rotation descent: updating `RInit` to `RFinal` after dynamic programming never
increases `discrMismatchEnergy₁` at the computed diffeomorphism `γ`. -/
theorem procedure1AtShift_energy_le_initRot {d N : ℕ} (P : UnitPartition N) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) (lstrp : ℕ := 30) :
    let out := procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp
    let RInit :=
      if d ≠ 1 then (kabschUmeyama P.trapWeight q₂ (fun l ↦ q₁Eval (t₀ + P.pts l))).1 else 1
    out.energy ≤ discrMismatchEnergy₁ P q₁Eval q₂ t₀ RInit out.γ := by
  let RInit :=
    if d ≠ 1 then (kabschUmeyama P.trapWeight q₂ (fun l ↦ q₁Eval (t₀ + P.pts l))).1 else 1
  have hRInit : RInit ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ := by
    dsimp [RInit]
    rw [kuRot_if_ne_one_eq]
    exact kabschUmeyama_fst_mem_specialOrthogonalGroup _ _ _
  exact procedure1AtShift_rot_minimizes_energy P ω β₁Eval q₁Eval q₂ t₀ lstrp RInit hRInit

private lemma procedure1_exists_atShift {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ) :
    ∃ t₀ ∈ K, procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp =
      procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp := by
  rw [procedure1_def P K hK ω β₁Eval q₁Eval q₂ lstrp]
  split
  · next hsort =>
    exact False.elim ((List.ne_nil_of_length_pos
      (by rw [Finset.length_sort]; exact Finset.card_pos.mpr hK)) hsort)
  · next t₀ ts hsort =>
    have hmem := selectMinBy_mem Procedure1Output.energy
      (procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp)
      (ts.map fun s ↦ procedure1AtShift P ω β₁Eval q₁Eval q₂ s lstrp)
    rw [← List.map_cons (f := fun s ↦ procedure1AtShift P ω β₁Eval q₁Eval q₂ s lstrp)] at hmem
    rcases List.mem_map.mp hmem with ⟨s, hs, heq⟩
    have hsK : s ∈ K := (Finset.mem_sort (· ≤ ·)).mp (hsort ▸ hs)
    exact ⟨s, hsK, heq.symm⟩

/-- Selected starting-point shift `(procedure1 ...).t₀` belongs to `K`. -/
theorem procedure1_t₀_mem {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    (procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp).t₀ ∈ K := by
  rcases procedure1_exists_atShift P K hK ω β₁Eval q₁Eval q₂ lstrp with ⟨t₀, ht₀, heq⟩
  rwa [heq, procedure1AtShift_t₀ P ω β₁Eval q₁Eval q₂ t₀ lstrp]

/-- `procedure1` coincides with `procedure1AtShift` evaluated at `(procedure1 ...).t₀`. -/
theorem procedure1_eq_atShift {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp =
      procedure1AtShift P ω β₁Eval q₁Eval q₂
        (procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp).t₀ lstrp := by
  rcases procedure1_exists_atShift P K hK ω β₁Eval q₁Eval q₂ lstrp with ⟨t₀, _, heq⟩
  rw [heq, procedure1AtShift_t₀ P ω β₁Eval q₁Eval q₂ t₀ lstrp]

/-- Open-curve singleton specialization: on `K = {t₀}` (in particular `K = {0}` when neither curve
is closed), `procedure1` reduces directly to `procedure1AtShift` at `t₀`. -/
@[simp, grind =]
theorem procedure1_singleton {d N : ℕ}
    (P : UnitPartition N) (t₀ : ℝ) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    procedure1 P {t₀} (Finset.singleton_nonempty t₀) ω β₁Eval q₁Eval q₂ lstrp =
      procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp := by
  have hmem := procedure1_t₀_mem P {t₀} (Finset.singleton_nonempty t₀) ω β₁Eval q₁Eval q₂ lstrp
  rw [Finset.mem_singleton] at hmem
  rw [procedure1_eq_atShift P {t₀} (Finset.singleton_nonempty t₀) ω β₁Eval q₁Eval q₂ lstrp, hmem]

/-- Selected rotation matrix `(procedure1 ...).rot` belongs to `SO(d)`. -/
theorem procedure1_rot_mem_so {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    (procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp).rot ∈
      Matrix.specialOrthogonalGroup (Fin d) ℝ := by
  rw [procedure1_eq_atShift P K hK ω β₁Eval q₁Eval q₂ lstrp]
  exact procedure1AtShift_rot_mem_so _ _ _ _ _ _ lstrp

/-- In dimension `d = 1`, `(procedure1 ...).rot = 1`. -/
@[simp, grind =]
theorem procedure1_rot_fin_one {N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin 1))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin 1)) (lstrp : ℕ := 30) :
    (procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp).rot = 1 :=
  (specialOrthogonalGroup_fin_one_eq_singleton_one _).mp
    (procedure1_rot_mem_so P K hK ω β₁Eval q₁Eval q₂ lstrp)

/-- Initial boundary value `(procedure1 ...).γ ⟨0, _⟩ = 0`. -/
@[simp, grind =]
theorem procedure1_γ_zero {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    (procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp).γ ⟨0, by have := P.hN; omega⟩ = 0 := by
  rw [procedure1_eq_atShift P K hK ω β₁Eval q₁Eval q₂ lstrp]
  exact procedure1AtShift_γ_zero _ _ _ _ _ _ lstrp

/-- Terminal boundary value `(procedure1 ...).γ ⟨N - 1, _⟩ = 1`. -/
@[simp, grind =]
theorem procedure1_γ_last {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    (procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp).γ ⟨N - 1, by have := P.hN; omega⟩ = 1 := by
  rw [procedure1_eq_atShift P K hK ω β₁Eval q₁Eval q₂ lstrp]
  exact procedure1AtShift_γ_last _ _ _ _ _ _ lstrp

/-- Strict monotonicity of `(procedure1 ...).γ`. -/
theorem procedure1_γ_strictMono {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    StrictMono (procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp).γ := by
  rw [procedure1_eq_atShift P K hK ω β₁Eval q₁Eval q₂ lstrp]
  exact procedure1AtShift_γ_strictMono _ _ _ _ _ _ lstrp

/-- Range containment `(procedure1 ...).γ m ∈ [0, 1]`. -/
theorem procedure1_γ_mem_Icc {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (m : Fin N) (lstrp : ℕ := 30) :
    (procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp).γ m ∈ Icc (0 : ℝ) 1 := by
  rw [procedure1_eq_atShift P K hK ω β₁Eval q₁Eval q₂ lstrp]
  exact procedure1AtShift_γ_mem_Icc _ _ _ _ _ _ m lstrp

/-- Exact energy formula `(procedure1 ...).energy = discrMismatchEnergy₁ ...` and nodal residual
form. -/
theorem procedure1_energy_eq {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    let out := procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp
    out.energy = discrMismatchEnergy₁ P q₁Eval q₂ out.t₀ out.rot out.γ ∧
      out.energy = ∑ l : Fin N, P.trapWeight l * ‖out.q₁Reg l - q₂ l‖ ^ 2 := by
  rcases procedure1_exists_atShift P K hK ω β₁Eval q₁Eval q₂ lstrp with ⟨t₀, _, heq⟩
  dsimp only
  rw [heq]
  exact procedure1AtShift_energy_eq P ω β₁Eval q₁Eval q₂ t₀ lstrp

/-- Nonnegativity of `(procedure1 ...).energy`. -/
theorem procedure1_energy_nonneg {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    0 ≤ (procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp).energy := by
  rw [(procedure1_energy_eq P K hK ω β₁Eval q₁Eval q₂ lstrp).1]
  exact discrMismatchEnergy₁_nonneg _ _ _ _ _ _

/-- Registered curve reconstruction formula `(procedure1 ...).β₁Reg l = R β₁(t₀ + γ_l)`. -/
theorem procedure1_β₁Reg {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) (lstrp : ℕ := 30) :
    let out := procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp
    out.β₁Reg l = Matrix.toEuclideanLin out.rot (β₁Eval (out.t₀ + out.γ l)) := by
  rcases procedure1_exists_atShift P K hK ω β₁Eval q₁Eval q₂ lstrp with ⟨t₀, _, heq⟩
  dsimp only
  rw [heq, procedure1AtShift_t₀ P ω β₁Eval q₁Eval q₂ t₀ lstrp]
  rfl

/-- Registered SRVF formula `(procedure1 ...).q₁Reg l = √(γ̇_l) • R q₁(t₀ + γ_l)`. -/
theorem procedure1_q₁Reg {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) (lstrp : ℕ := 30) :
    let out := procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp
    out.q₁Reg l =
      Real.sqrt (P.discreteDeriv out.γ l) •
        Matrix.toEuclideanLin out.rot (q₁Eval (out.t₀ + out.γ l)) := by
  rcases procedure1_exists_atShift P K hK ω β₁Eval q₁Eval q₂ lstrp with ⟨t₀, _, heq⟩
  dsimp only
  rw [heq, procedure1AtShift_t₀ P ω β₁Eval q₁Eval q₂ t₀ lstrp]
  exact procedure1AtShift_q₁Reg P ω β₁Eval q₁Eval q₂ t₀ l lstrp

/-- At the selected shift `out.t₀` and warping `out.γ`, `out.rot` globally minimizes
`discrMismatchEnergy₁ P q₁Eval q₂ out.t₀ · out.γ` over `SO(d)`. -/
theorem procedure1_rot_minimizes_energy {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    let out := procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp
    ∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      out.energy ≤ discrMismatchEnergy₁ P q₁Eval q₂ out.t₀ R out.γ := by
  intro out R hR
  rcases procedure1_exists_atShift P K hK ω β₁Eval q₁Eval q₂ lstrp with ⟨t₀, _, heq⟩
  dsimp only [out]
  rw [heq, procedure1AtShift_t₀ P ω β₁Eval q₁Eval q₂ t₀ lstrp]
  exact procedure1AtShift_rot_minimizes_energy P ω β₁Eval q₁Eval q₂ t₀ lstrp R hR

/-- Shift optimality across `K`: `procedure1` achieves energy no larger than `procedure1AtShift` at
every candidate starting point `t₀ ∈ K`. -/
theorem procedure1_energy_le_atShift {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (ω : ℕ)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) {t₀ : ℝ} (ht₀ : t₀ ∈ K) (lstrp : ℕ := 30) :
    (procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp).energy ≤
      (procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp).energy := by
  rw [procedure1_def P K hK ω β₁Eval q₁Eval q₂ lstrp]
  split
  · next hsort =>
    exact False.elim ((List.ne_nil_of_length_pos
      (by rw [Finset.length_sort]; exact Finset.card_pos.mpr hK)) hsort)
  · next s₀ ss hsort =>
    have hs_mem : t₀ ∈ s₀ :: ss := hsort ▸ (Finset.mem_sort (· ≤ ·)).mpr ht₀
    have hmap_mem : procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp ∈
        procedure1AtShift P ω β₁Eval q₁Eval q₂ s₀ lstrp ::
          ss.map (fun s ↦ procedure1AtShift P ω β₁Eval q₁Eval q₂ s lstrp) := by
      rw [← List.map_cons (f := fun s ↦ procedure1AtShift P ω β₁Eval q₁Eval q₂ s lstrp)]
      exact List.mem_map_of_mem hs_mem
    exact selectMinBy_le Procedure1Output.energy _ _ _ hmap_mem

/-- Exact zero-energy registration recovery for `procedure1`: if `1 ≤ ω` and there exist `t₀ ∈ K`
and `R₀ ∈ SO(d)` aligning `q₁Eval (t₀ + P.pts l)` with `q₂ l` at every node `l`, then
`procedure1` achieves exact zero mismatch energy. -/
theorem procedure1_energy_eq_zero_of_exact {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) {ω : ℕ} (hω : 1 ≤ ω)
    (β₁Eval q₁Eval : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (hexact : ∃ t₀ ∈ K, ∃ R₀ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      ∀ l : Fin N, Matrix.toEuclideanLin R₀ (q₁Eval (t₀ + P.pts l)) = q₂ l)
    (lstrp : ℕ := 30) :
    (procedure1 P K hK ω β₁Eval q₁Eval q₂ lstrp).energy = 0 := by
  rcases hexact with ⟨t₀, ht₀, R₀, hR₀, hall⟩
  refine le_antisymm ?_ (procedure1_energy_nonneg P K hK ω β₁Eval q₁Eval q₂ lstrp)
  refine (procedure1_energy_le_atShift P K hK ω β₁Eval q₁Eval q₂ ht₀ lstrp).trans ?_
  let q₁Init : Fin N → EuclideanSpace ℝ (Fin d) := fun l ↦ q₁Eval (t₀ + P.pts l)
  let RInit : Matrix (Fin d) (Fin d) ℝ :=
    if d ≠ 1 then (kabschUmeyama P.trapWeight q₂ q₁Init).1 else 1
  let q₁Bar : Fin N → EuclideanSpace ℝ (Fin d) := fun l ↦ Matrix.toEuclideanLin RInit (q₁Init l)
  have hrot0 : discrRotEnergy P.trapWeight q₂ q₁Init R₀ = 0 := by
    rw [discrRotEnergy_def]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [hall l, sub_self, norm_zero, sq, mul_zero, mul_zero]
  have hRInit_eq : RInit = (kabschUmeyama P.trapWeight q₂ q₁Init).1 :=
    kuRot_if_ne_one_eq _ _ _
  have hrotInit0 : discrRotEnergy P.trapWeight q₂ q₁Init RInit = 0 := by
    refine le_antisymm ?_ (discrRotEnergy_nonneg (fun l ↦ (P.trapWeight_pos l).le) q₂ q₁Init RInit)
    rw [hRInit_eq, ← hrot0]
    exact kabschUmeyama_minimizes_discrRotEnergy P.trapWeight q₂ q₁Init R₀ hR₀
  have hq₁Bar_eq : ∀ l : Fin N, q₁Bar l = q₂ l :=
    eq_of_discrRotEnergy_eq_zero P.trapWeight_pos hrotInit0
  have hself : ∀ m : Fin N, q₂ m = cubicSplineInterp P q₁Bar (P.pts m) := fun m ↦ by
    rw [cubicSplineInterp_pts, hq₁Bar_eq m]
  have hγ_eq : (procedure1AtShift P ω β₁Eval q₁Eval q₂ t₀ lstrp).γ = P.pts :=
    adaptDPGen_self P hω hself lstrp
  have hmin := procedure1AtShift_rot_minimizes_energy P ω β₁Eval q₁Eval q₂ t₀ lstrp R₀ hR₀
  refine hmin.trans ?_
  rw [hγ_eq, discrMismatchEnergy₁_def]
  refine le_of_eq (Finset.sum_eq_zero fun l _ ↦ ?_)
  rw [P.discreteDeriv_pts, Real.sqrt_one, one_smul, hall l, sub_self, norm_zero, sq, mul_zero,
    mul_zero]

/-! ### 3. Procedure 1': 1D Open-Curve Registration Across Distinct Partitions -/

/-- Output record of 1D open-curve registration on possibly distinct partitions
`P₁ : UnitPartition N` and `P₂ : UnitPartition M`. -/
@[ext]
structure Procedure1PrimeOutput (N : ℕ) where
  /-- Fixed zero starting-point shift `t₀ = 0`. -/
  t₀ : ℝ
  /-- Fixed identity `1 × 1` rotation matrix `rot = 1`. -/
  rot : Matrix (Fin 1) (Fin 1) ℝ
  /-- Discretized warping diffeomorphism `γ : Fin N → ℝ`. -/
  γ : Fin N → ℝ
  /-- Discretized registration energy `E^{discr}(0, 1, γ)`. -/
  energy : ℝ
  /-- Registered second curve samples `β̂₂(t_l) = cubicSplineInterp P₂ β₂ (γ_l)`. -/
  β₂Reg : Fin N → EuclideanSpace ℝ (Fin 1)
  /-- Registered second SRVF samples `q̂₂(t_l) = √(γ̇_l) • cubicSplineInterp P₂ q₂ (γ_l)`. -/
  q₂Reg : Fin N → EuclideanSpace ℝ (Fin 1)

/-- One-dimensional open-curve elastic registration across arbitrary partitions
`P₁ : UnitPartition N` and `P₂ : UnitPartition M` (allowing `N ≠ M`) using multiresolution
general-grid `adapt-DP` (`adaptDPGen`) with neighborhood width `ω` and strip half-width `lstrp`
(default `30`). -/
@[expose] noncomputable def procedure1Prime {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin M → EuclideanSpace ℝ (Fin 1)) (lstrp : ℕ := 30) : Procedure1PrimeOutput N :=
  let q₂Interp := cubicSplineInterp P₂ q₂
  let γ := adaptDPGen P₁ P₂ q₁ q₂Interp ω lstrp
  { t₀ := 0
    rot := 1
    γ := γ
    energy := discrDiffeoEnergy P₁ q₁ q₂Interp γ
    β₂Reg := fun l ↦ cubicSplineInterp P₂ β₂ (γ l)
    q₂Reg := fun l ↦ Real.sqrt (P₁.discreteDeriv γ l) • q₂Interp (γ l) }

/-- Definitional unfolding of `procedure1Prime`. -/
theorem procedure1Prime_def {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin M → EuclideanSpace ℝ (Fin 1)) (lstrp : ℕ := 30) :
    procedure1Prime P₁ P₂ ω q₁ β₂ q₂ lstrp =
      let q₂Interp := cubicSplineInterp P₂ q₂
      let γ := adaptDPGen P₁ P₂ q₁ q₂Interp ω lstrp
      { t₀ := 0
        rot := 1
        γ := γ
        energy := discrDiffeoEnergy P₁ q₁ q₂Interp γ
        β₂Reg := fun l ↦ cubicSplineInterp P₂ β₂ (γ l)
        q₂Reg := fun l ↦ Real.sqrt (P₁.discreteDeriv γ l) • q₂Interp (γ l) } := rfl

/-- Zero shift output `(procedure1Prime ...).t₀ = 0`. -/
@[simp, grind =]
theorem procedure1Prime_t₀ {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin M → EuclideanSpace ℝ (Fin 1)) (lstrp : ℕ := 30) :
    (procedure1Prime P₁ P₂ ω q₁ β₂ q₂ lstrp).t₀ = 0 := rfl

/-- Identity rotation output `(procedure1Prime ...).rot = 1`. -/
@[simp, grind =]
theorem procedure1Prime_rot {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin M → EuclideanSpace ℝ (Fin 1)) (lstrp : ℕ := 30) :
    (procedure1Prime P₁ P₂ ω q₁ β₂ q₂ lstrp).rot = 1 := rfl

/-- Initial boundary value `(procedure1Prime ...).γ ⟨0, _⟩ = 0`. -/
@[simp, grind =]
theorem procedure1Prime_γ_zero {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin M → EuclideanSpace ℝ (Fin 1)) (lstrp : ℕ := 30) :
    (procedure1Prime P₁ P₂ ω q₁ β₂ q₂ lstrp).γ ⟨0, by have := P₁.hN; omega⟩ = 0 :=
  adaptDPGen_zero P₁ P₂ q₁ _ ω lstrp

/-- Terminal boundary value `(procedure1Prime ...).γ ⟨N - 1, _⟩ = 1`. -/
@[simp, grind =]
theorem procedure1Prime_γ_last {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin M → EuclideanSpace ℝ (Fin 1)) (lstrp : ℕ := 30) :
    (procedure1Prime P₁ P₂ ω q₁ β₂ q₂ lstrp).γ ⟨N - 1, by have := P₁.hN; omega⟩ = 1 :=
  adaptDPGen_last P₁ P₂ q₁ _ ω lstrp

/-- Strict monotonicity of `(procedure1Prime ...).γ`. -/
theorem procedure1Prime_γ_strictMono {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin M → EuclideanSpace ℝ (Fin 1)) (lstrp : ℕ := 30) :
    StrictMono (procedure1Prime P₁ P₂ ω q₁ β₂ q₂ lstrp).γ :=
  adaptDPGen_strictMono P₁ P₂ q₁ _ ω lstrp

/-- Range containment `(procedure1Prime ...).γ m ∈ [0, 1]`. -/
theorem procedure1Prime_γ_mem_Icc {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin M → EuclideanSpace ℝ (Fin 1)) (m : Fin N) (lstrp : ℕ := 30) :
    (procedure1Prime P₁ P₂ ω q₁ β₂ q₂ lstrp).γ m ∈ Icc (0 : ℝ) 1 :=
  adaptDPGen_mem_Icc P₁ P₂ q₁ _ ω lstrp m

/-- Registered second curve formula
`(procedure1Prime ...).β₂Reg l = cubicSplineInterp P₂ β₂ (γ_l)`. -/
theorem procedure1Prime_β₂Reg {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin M → EuclideanSpace ℝ (Fin 1)) (l : Fin N) (lstrp : ℕ := 30) :
    let out := procedure1Prime P₁ P₂ ω q₁ β₂ q₂ lstrp
    out.β₂Reg l = cubicSplineInterp P₂ β₂ (out.γ l) := rfl

/-- Registered second SRVF formula
`(procedure1Prime ...).q₂Reg l = √(γ̇_l) • cubicSplineInterp P₂ q₂ (γ_l)`. -/
theorem procedure1Prime_q₂Reg {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin M → EuclideanSpace ℝ (Fin 1)) (l : Fin N) (lstrp : ℕ := 30) :
    let out := procedure1Prime P₁ P₂ ω q₁ β₂ q₂ lstrp
    out.q₂Reg l = Real.sqrt (P₁.discreteDeriv out.γ l) • cubicSplineInterp P₂ q₂ (out.γ l) := rfl

/-- Exact energy identity relating `(procedure1Prime ...).energy` to `discrDiffeoEnergy` and the
warped SRVF sequence `q₂Reg`. -/
theorem procedure1Prime_energy_eq_discrDiffeoEnergy {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin M → EuclideanSpace ℝ (Fin 1)) (lstrp : ℕ := 30) :
    let out := procedure1Prime P₁ P₂ ω q₁ β₂ q₂ lstrp
    out.energy = discrDiffeoEnergy P₁ q₁ (cubicSplineInterp P₂ q₂) out.γ ∧
      out.energy = ∑ l : Fin N, P₁.trapWeight l * ‖q₁ l - out.q₂Reg l‖ ^ 2 :=
  ⟨rfl, rfl⟩

/-- Nonnegativity of `(procedure1Prime ...).energy`. -/
theorem procedure1Prime_energy_nonneg {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (ω : ℕ)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin M → EuclideanSpace ℝ (Fin 1)) (lstrp : ℕ := 30) :
    0 ≤ (procedure1Prime P₁ P₂ ω q₁ β₂ q₂ lstrp).energy :=
  discrDiffeoEnergy_nonneg P₁ q₁ _ _

/-- Agreement of `(procedure1Prime P P ...).energy` with `discrMismatchEnergy₂` at `(0, 1)` when
both curves share a common partition `P` and `q₁Eval` interpolates `q₁` at `P.pts`. -/
theorem procedure1Prime_energy_eq_discrMismatchEnergy₂ {N : ℕ}
    (P : UnitPartition N) (ω : ℕ)
    {q₁Eval : ℝ → EuclideanSpace ℝ (Fin 1)}
    {q₁ : Fin N → EuclideanSpace ℝ (Fin 1)}
    (hq₁ : ∀ l : Fin N, q₁Eval (P.pts l) = q₁ l)
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin 1)) (lstrp : ℕ := 30) :
    let out := procedure1Prime P P ω q₁ β₂ q₂ lstrp
    out.energy = discrMismatchEnergy₂ P q₁Eval (cubicSplineInterp P q₂) 0 1 out.γ := by
  dsimp only
  rw [discrMismatchEnergy₂_zero_one_eq_discrDiffeoEnergy]
  have hfun : (fun l ↦ q₁Eval (P.pts l)) = q₁ := funext hq₁
  rw [hfun]
  rfl

/-- Exact self-registration theorem for `procedure1Prime`: when `P₂ = P₁ = P`, `1 ≤ ω`, and
`q₁ = q₂`, `procedure1Prime` returns `γ = P.pts`, `energy = 0`, `β₂Reg = β₂`, and `q₂Reg = q₂`. -/
theorem procedure1Prime_energy_eq_zero_of_eq {N : ℕ}
    (P : UnitPartition N) {ω : ℕ} (hω : 1 ≤ ω)
    {q₁ β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin 1)} (hq : q₁ = q₂) (lstrp : ℕ := 30) :
    let out := procedure1Prime P P ω q₁ β₂ q₂ lstrp
    out.γ = P.pts ∧ out.energy = 0 ∧ out.β₂Reg = β₂ ∧ out.q₂Reg = q₂ := by
  dsimp only
  subst hq
  let out := procedure1Prime P P ω q₁ β₂ q₁ lstrp
  have hself : ∀ m : Fin N, q₁ m = cubicSplineInterp P q₁ (P.pts m) :=
    fun m ↦ (cubicSplineInterp_pts P q₁ m).symm
  have hγ : out.γ = P.pts := adaptDPGen_self P hω hself lstrp
  have hE : out.energy = 0 := discrDiffeoEnergy_adaptDPGen_self P hω hself lstrp
  have hβ : out.β₂Reg = β₂ := funext fun l ↦ by
    change cubicSplineInterp P β₂ (out.γ l) = β₂ l
    rw [hγ, cubicSplineInterp_pts]
  have hqReg : out.q₂Reg = q₁ := funext fun l ↦ by
    change Real.sqrt (P.discreteDeriv out.γ l) • cubicSplineInterp P q₁ (out.γ l) = q₁ l
    rw [hγ, P.discreteDeriv_pts, Real.sqrt_one, one_smul, cubicSplineInterp_pts]
  exact ⟨hγ, hE, hβ, hqReg⟩

/-- Multiresolution `adaptDP`-backed 1D open-curve registration on dyadic partitions
`P₁, P₂ : UnitPartition (dyadicSize n)` with neighborhood width `ω` and strip half-width `lstrp`. -/
@[expose] noncomputable def procedure1PrimeAdaptDP {n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n)) (ω lstrp : ℕ)
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1)) :
    Procedure1PrimeOutput (dyadicSize n) :=
  let q₂Interp := cubicSplineInterp P₂ q₂
  let γ := adaptDP P₁ P₂ q₁ q₂Interp ω lstrp
  { t₀ := 0
    rot := 1
    γ := γ
    energy := discrDiffeoEnergy P₁ q₁ q₂Interp γ
    β₂Reg := fun l ↦ cubicSplineInterp P₂ β₂ (γ l)
    q₂Reg := fun l ↦ Real.sqrt (P₁.discreteDeriv γ l) • q₂Interp (γ l) }

/-- Definitional unfolding of `procedure1PrimeAdaptDP`. -/
theorem procedure1PrimeAdaptDP_def {n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n)) (ω lstrp : ℕ)
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1)) :
    procedure1PrimeAdaptDP P₁ P₂ ω lstrp q₁ β₂ q₂ =
      let q₂Interp := cubicSplineInterp P₂ q₂
      let γ := adaptDP P₁ P₂ q₁ q₂Interp ω lstrp
      { t₀ := 0
        rot := 1
        γ := γ
        energy := discrDiffeoEnergy P₁ q₁ q₂Interp γ
        β₂Reg := fun l ↦ cubicSplineInterp P₂ β₂ (γ l)
        q₂Reg := fun l ↦ Real.sqrt (P₁.discreteDeriv γ l) • q₂Interp (γ l) } := rfl

/-- Zero shift output `(procedure1PrimeAdaptDP ...).t₀ = 0`. -/
@[simp, grind =]
theorem procedure1PrimeAdaptDP_t₀ {n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n)) (ω lstrp : ℕ)
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1)) :
    (procedure1PrimeAdaptDP P₁ P₂ ω lstrp q₁ β₂ q₂).t₀ = 0 := rfl

/-- Identity rotation output `(procedure1PrimeAdaptDP ...).rot = 1`. -/
@[simp, grind =]
theorem procedure1PrimeAdaptDP_rot {n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n)) (ω lstrp : ℕ)
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1)) :
    (procedure1PrimeAdaptDP P₁ P₂ ω lstrp q₁ β₂ q₂).rot = 1 := rfl

/-- Initial boundary value `(procedure1PrimeAdaptDP ...).γ ⟨0, _⟩ = 0`. -/
@[simp, grind =]
theorem procedure1PrimeAdaptDP_γ_zero {n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n)) (ω lstrp : ℕ)
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1)) :
    (procedure1PrimeAdaptDP P₁ P₂ ω lstrp q₁ β₂ q₂).γ
      ⟨0, by have := two_le_dyadicSize n; omega⟩ = 0 :=
  adaptDP_zero P₁ P₂ q₁ _ ω lstrp

/-- Terminal boundary value `(procedure1PrimeAdaptDP ...).γ ⟨dyadicSize n - 1, _⟩ = 1`. -/
@[simp, grind =]
theorem procedure1PrimeAdaptDP_γ_last {n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n)) (ω lstrp : ℕ)
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1)) :
    (procedure1PrimeAdaptDP P₁ P₂ ω lstrp q₁ β₂ q₂).γ
      ⟨dyadicSize n - 1, by have := two_le_dyadicSize n; omega⟩ = 1 :=
  adaptDP_last P₁ P₂ q₁ _ ω lstrp

/-- Strict monotonicity of `(procedure1PrimeAdaptDP ...).γ`. -/
theorem procedure1PrimeAdaptDP_γ_strictMono {n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n)) (ω lstrp : ℕ)
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1)) :
    StrictMono (procedure1PrimeAdaptDP P₁ P₂ ω lstrp q₁ β₂ q₂).γ :=
  adaptDP_strictMono P₁ P₂ q₁ _ ω lstrp

/-- Range containment `(procedure1PrimeAdaptDP ...).γ m ∈ [0, 1]`. -/
theorem procedure1PrimeAdaptDP_γ_mem_Icc {n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n)) (ω lstrp : ℕ)
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1))
    (m : Fin (dyadicSize n)) :
    (procedure1PrimeAdaptDP P₁ P₂ ω lstrp q₁ β₂ q₂).γ m ∈ Icc (0 : ℝ) 1 :=
  adaptDP_mem_Icc P₁ P₂ q₁ _ ω lstrp m

/-- Exact energy identity relating `(procedure1PrimeAdaptDP ...).energy` to `discrDiffeoEnergy` and
`q₂Reg`. -/
theorem procedure1PrimeAdaptDP_energy_eq_discrDiffeoEnergy {n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n)) (ω lstrp : ℕ)
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1)) :
    let out := procedure1PrimeAdaptDP P₁ P₂ ω lstrp q₁ β₂ q₂
    out.energy = discrDiffeoEnergy P₁ q₁ (cubicSplineInterp P₂ q₂) out.γ ∧
      out.energy = ∑ l : Fin (dyadicSize n), P₁.trapWeight l * ‖q₁ l - out.q₂Reg l‖ ^ 2 :=
  ⟨rfl, rfl⟩

/-- Nonnegativity of `(procedure1PrimeAdaptDP ...).energy`. -/
theorem procedure1PrimeAdaptDP_energy_nonneg {n : ℕ}
    (P₁ P₂ : UnitPartition (dyadicSize n)) (ω lstrp : ℕ)
    (q₁ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin (dyadicSize n) → EuclideanSpace ℝ (Fin 1)) :
    0 ≤ (procedure1PrimeAdaptDP P₁ P₂ ω lstrp q₁ β₂ q₂).energy :=
  discrDiffeoEnergy_nonneg P₁ q₁ _ _

end Papers.arxiv_2409_19380
