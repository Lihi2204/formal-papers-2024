module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xiao He, Roksana Słowik, "Total
   Positivity of Quasi-Riordan Arrays", arXiv:2406.07120 (v1), https://arxiv.org/abs/2406.07120.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Riordan.QuasiRiordan
public import PaperLib.Combinatorics.Riordan.TotalPositivity

/-!
# Total Positivity of Quasi-Riordan Arrays: Foundations and Section 1

This module formalizes Section 1 of Tian-Xiao He and Roksana Słowik,
*Total Positivity of Quasi-Riordan Arrays* (`arXiv:2406.07120v1`), together with reusable
Pólya-frequency convolution and geometric formal power series API used throughout the paper,
proved under standard Lean axioms.

## Main declarations

- **Pólya frequency convolution and geometric power series**:
  `Papers.arxiv_2406_07120.entry_nonneg_of_isTotallyNonneg`,
  `Papers.arxiv_2406_07120.isPolyaFreq_iff_forall_finSeqToeplitz`,
  `Papers.arxiv_2406_07120.isPolyaFreq_pow`,
  `Papers.arxiv_2406_07120.isPolyaFreq_coeff_mul`,
  `Papers.arxiv_2406_07120.isPolyaFreq_coeff_pow`,
  `Papers.arxiv_2406_07120.invOneSubSmulX`,
  `Papers.arxiv_2406_07120.geomShiftSeries`.
- **Section 1 (quasi-Riordan block structure, factorization, and Example 1.4)**:
  `Papers.arxiv_2406_07120.quasiRiordan_block_decomp`,
  `Papers.arxiv_2406_07120.quasiRiordan_leadPrincipal_succ_block`,
  `Papers.arxiv_2406_07120.quasiRiordan_appell_special_case`,
  `Papers.arxiv_2406_07120.riordan_eq_quasiRiordan_ltMul_blockOne`,
  `Papers.arxiv_2406_07120.riordan_leadPrincipal_succ_eq_quasiRiordan_mul_blockOne`,
  `Papers.arxiv_2406_07120.finBlockOneMatrix_eq_blockOne`,
  `Papers.arxiv_2406_07120.isTotallyNonneg_riordan_of_quasiRiordan`,
  `Papers.arxiv_2406_07120.isTotallyNonneg_toRiordanArray_of_quasiRiordan`,
  `Papers.arxiv_2406_07120.exGfNotTpArray`,
  `Papers.arxiv_2406_07120.exGfNotTp_minor_123_012`,
  `Papers.arxiv_2406_07120.not_isTotallyNonneg_exGfNotTp`.

## Source correspondence

- Definition 1.1 (`TP_of_quasi-Riordan_arrays.tex`, L192–219):
  `quasiRiordan_block_decomp`, `quasiRiordan_leadPrincipal_succ_block`,
  `quasiRiordan_appell_special_case`.
- Theorem 1.2 (`TP_of_quasi-Riordan_arrays.tex`, L206–211):
  `riordan_eq_quasiRiordan_ltMul_blockOne`.
- Corollary 1.3 and Eq. (16) (`TP_of_quasi-Riordan_arrays.tex`, L221–237):
  `riordan_leadPrincipal_succ_eq_quasiRiordan_mul_blockOne`,
  `isTotallyNonneg_riordan_of_quasiRiordan`,
  `isTotallyNonneg_toRiordanArray_of_quasiRiordan`.
- Example 1.4 (`TP_of_quasi-Riordan_arrays.tex`, L241–249):
  `exGfNotTpArray`, `isPolyaFreq_exGfNotTpG`, `isPolyaFreq_exGfNotTpF`,
  `isTotallyNonneg_riordan_exGfNotTp`, `exGfNotTp_minor_123_012`,
  `not_isTotallyNonneg_exGfNotTp`.

## Formalization notes

In Eq. (14) (L215), `(f, t)_{n-1}` is written as shorthand for the shifted Appell truncation
`(f/t, t)_{n-1}` of Eq. (12); `quasiRiordan_leadPrincipal_succ_block` states the exact shifted
Appell subblock.
-/

public section

namespace Papers.arxiv_2406_07120

open PaperLib Combinatorics
open scoped PowerSeries Polynomial Matrix BigOperators

/-! ### 1. Pólya Frequency Convolution and Geometric Formal Power Series -/

/-- Every entry of a totally nonnegative `ℕ × ℕ` real matrix is nonnegative. -/
theorem entry_nonneg_of_isTotallyNonneg {A : Matrix ℕ ℕ ℝ}
    (hA : A.IsTotallyNonneg) (i j : ℕ) : 0 ≤ A i j := by
  let N := max i j
  have hlead : (A.leadPrincipal N).IsTotallyNonnegRect := by
    rw [Matrix.isTotallyNonnegRect_iff_isTotallyNonneg]
    exact (Matrix.isTotallyNonneg_iff_forall_leadPrincipal A).mp hA N
  exact hlead.entry_nonneg ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
    ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩

/-- A sequence `a : ℕ → ℝ` is a Pólya frequency sequence if and only if every finite upper
Toeplitz truncation `Matrix.finSeqToeplitz N a` is totally nonnegative. -/
theorem isPolyaFreq_iff_forall_finSeqToeplitz (a : ℕ → ℝ) :
    IsPolyaFreq a ↔ ∀ N : ℕ, (Matrix.finSeqToeplitz N a).IsTotallyNonneg := by
  rw [isPolyaFreq_iff]
  constructor
  · intro ha N r rows cols hr hc
    exact ha r (Fin.val ∘ rows) (Fin.val ∘ cols)
      (Fin.val_strictMono.comp hr) (Fin.val_strictMono.comp hc)
  · intro h r rows cols hr hc
    let N : ℕ := (Finset.univ.sup rows ⊔ Finset.univ.sup cols) + 1
    let rows' : Fin r → Fin N := fun u ↦
      ⟨rows u, Nat.lt_succ_of_le
        ((Finset.le_sup (f := rows) (Finset.mem_univ u)).trans le_sup_left)⟩
    let cols' : Fin r → Fin N := fun v ↦
      ⟨cols v, Nat.lt_succ_of_le
        ((Finset.le_sup (f := cols) (Finset.mem_univ v)).trans le_sup_right)⟩
    have hr' : StrictMono rows' := fun _ _ hlt ↦ Fin.lt_def.mpr (hr hlt)
    have hc' : StrictMono cols' := fun _ _ hlt ↦ Fin.lt_def.mpr (hc hlt)
    have hsub : (Matrix.finSeqToeplitz N a).submatrix rows' cols' =
        (Matrix.seqToeplitz a).submatrix rows cols := by
      ext u v
      simp [Matrix.finSeqToeplitz_apply, Matrix.seqToeplitz_apply, rows', cols', Fin.le_def]
    rw [← hsub]
    exact h N hr' hc'

/-- Every geometric sequence `n ↦ α ^ n` with `0 ≤ α` is a Pólya frequency sequence. -/
theorem isPolyaFreq_pow {α : ℝ} (hα : 0 ≤ α) : IsPolyaFreq (fun n ↦ α ^ n) := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · rw [isPolyaFreq_iff_forall_finSeqToeplitz]
    intro N
    have hid : Matrix.finSeqToeplitz N (fun n : ℕ ↦ (0 : ℝ) ^ n) = 1 := by
      ext i j
      simp only [Matrix.finSeqToeplitz_apply, Matrix.one_apply, Fin.ext_iff]
      by_cases hij : i ≤ j
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h]
        by_cases heq : i.1 = j.1
        · simp [heq]
        · have hne : j.1 - i.1 ≠ 0 := by
            have : i.1 ≤ j.1 := Fin.le_def.mp hij
            omega
          simp [heq, zero_pow hne]
      · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.le_def.mpr (le_of_eq h))
        simp [hij, hne]
    rw [hid]
    exact Matrix.IsTotallyNonneg.one
  · rw [isPolyaFreq_iff_forall_finSeqToeplitz]
    intro N
    rw [← Matrix.isTotallyNonnegRect_iff_isTotallyNonneg]
    have h1 : (Matrix.finSeqToeplitz N (fun _ : ℕ ↦ (1 : ℝ))).IsTotallyNonnegRect := by
      rw [Matrix.isTotallyNonnegRect_iff_isTotallyNonneg]
      exact (isPolyaFreq_iff_forall_finSeqToeplitz _).mp isPolyaFreq_const_one N
    have hdiag : Matrix.finSeqToeplitz N (fun n ↦ α ^ n) =
        Matrix.diagonal (fun i : Fin N ↦ (α⁻¹) ^ i.1) *
          Matrix.finSeqToeplitz N (fun _ ↦ (1 : ℝ)) *
          Matrix.diagonal (fun j : Fin N ↦ α ^ j.1) := by
      ext i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.finSeqToeplitz_apply]
      split_ifs with hij
      · have hle : i.1 ≤ j.1 := Fin.le_def.mp hij
        rw [mul_one, inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (ne_of_gt hpos)),
          ← pow_add, Nat.add_sub_of_le hle]
      · simp
    rw [hdiag, Matrix.isTotallyNonnegRect_diagonal_mul_mul_diagonal_iff _
      (fun i ↦ pow_pos (inv_pos.mpr hpos) _) (fun j ↦ pow_pos hpos _)]
    exact h1

/-- Cauchy product closure: if `g, h ∈ ℝ⟦X⟧` have Pólya frequency coefficient sequences, then so
does `g * h`. -/
theorem isPolyaFreq_coeff_mul {g h : ℝ⟦X⟧}
    (hg : IsPolyaFreq (fun n ↦ PowerSeries.coeff n g))
    (hh : IsPolyaFreq (fun n ↦ PowerSeries.coeff n h)) :
    IsPolyaFreq (fun n ↦ PowerSeries.coeff n (g * h)) := by
  rw [isPolyaFreq_iff_forall_finSeqToeplitz] at hg hh ⊢
  intro N
  have heq : Matrix.finSeqToeplitz N (fun n ↦ PowerSeries.coeff n (g * h)) =
      Matrix.finSeqToeplitz N (fun n ↦ PowerSeries.coeff n g) *
        Matrix.finSeqToeplitz N (fun n ↦ PowerSeries.coeff n h) := by
    rw [Matrix.finSeqToeplitz_mul_eq]
    congr 1
    ext k
    rw [PowerSeries.coeff_mul]
  rw [heq]
  exact (hg N).mul (hh N)

/-- Nonnegative powers of a Pólya frequency formal power series have Pólya frequency coefficient
sequences. -/
theorem isPolyaFreq_coeff_pow {g : ℝ⟦X⟧}
    (hg : IsPolyaFreq (fun n ↦ PowerSeries.coeff n g)) (k : ℕ) :
    IsPolyaFreq (fun n ↦ PowerSeries.coeff n (g ^ k)) := by
  induction k with
  | zero =>
    have heq : (fun n ↦ PowerSeries.coeff n (1 : ℝ⟦X⟧)) = fun n : ℕ ↦ (0 : ℝ) ^ n := by
      ext n
      cases n <;> simp
    rw [pow_zero, heq]
    exact isPolyaFreq_pow (le_refl 0)
  | succ m ih =>
    rw [pow_succ]
    exact isPolyaFreq_coeff_mul ih hg

/-- Geometric formal power series `(1 - α X)⁻¹ ∈ ℝ⟦X⟧` for a real parameter `α`. -/
noncomputable def invOneSubSmulX (α : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.invOfUnit (1 - α • PowerSeries.X) 1

/-- Unfolding formula for `invOneSubSmulX`. -/
theorem invOneSubSmulX_def (α : ℝ) :
    invOneSubSmulX α = PowerSeries.invOfUnit (1 - α • PowerSeries.X) 1 := by
  rfl

/-- Constant coefficient `(invOneSubSmulX α)(0) = 1`. -/
@[simp, grind =]
theorem constantCoeff_invOneSubSmulX (α : ℝ) :
    PowerSeries.constantCoeff (invOneSubSmulX α) = 1 := by
  simp [invOneSubSmulX_def]

/-- Right inverse identity `(1 - α X) (1 - α X)⁻¹ = 1`. -/
@[simp]
theorem one_sub_smul_X_mul_invOneSubSmulX (α : ℝ) :
    (1 - α • PowerSeries.X) * invOneSubSmulX α = 1 := by
  rw [invOneSubSmulX_def]
  exact PowerSeries.mul_invOfUnit _ 1 (by simp)

/-- Left inverse identity `(1 - α X)⁻¹ (1 - α X) = 1`. -/
@[simp]
theorem invOneSubSmulX_mul_one_sub_smul_X (α : ℝ) :
    invOneSubSmulX α * (1 - α • PowerSeries.X) = 1 := by
  rw [invOneSubSmulX_def]
  exact PowerSeries.invOfUnit_mul _ 1 (by simp)

/-- Coefficient formula `[Xⁿ] (1 - α X)⁻¹ = αⁿ`. -/
@[simp, grind =]
theorem coeff_invOneSubSmulX (α : ℝ) (n : ℕ) :
    PowerSeries.coeff n (invOneSubSmulX α) = α ^ n := by
  induction n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_invOneSubSmulX, pow_zero]
  | succ m ih =>
    have hid := congrArg (PowerSeries.coeff (m + 1)) (one_sub_smul_X_mul_invOneSubSmulX α)
    rw [sub_mul, one_mul, smul_mul_assoc, map_sub, PowerSeries.coeff_smul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), smul_eq_mul, ih,
      ← pow_succ'] at hid
    exact sub_eq_zero.mp hid

/-- At `α = 1`, `invOneSubSmulX 1` coincides with `Combinatorics.invOneSubX ℝ`. -/
theorem invOneSubSmulX_one : invOneSubSmulX 1 = invOneSubX ℝ := by
  ext n
  simp

/-- For `0 ≤ α`, `(1 - α X)⁻¹` is a Pólya frequency formal power series. -/
theorem isPolyaFreq_coeff_invOneSubSmulX {α : ℝ} (hα : 0 ≤ α) :
    IsPolyaFreq (fun n ↦ PowerSeries.coeff n (invOneSubSmulX α)) := by
  simpa using isPolyaFreq_pow hα

/-- Shifted geometric formal power series `X (1 - α X)⁻¹ = ∑_{n ≥ 1} α^{n - 1} Xⁿ`. -/
noncomputable def geomShiftSeries (α : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.X * invOneSubSmulX α

/-- Unfolding formula for `geomShiftSeries`. -/
theorem geomShiftSeries_def (α : ℝ) :
    geomShiftSeries α = PowerSeries.X * invOneSubSmulX α := by
  rfl

/-- Constant coefficient `(geomShiftSeries α)(0) = 0`. -/
@[simp, grind =]
theorem constantCoeff_geomShiftSeries (α : ℝ) :
    PowerSeries.constantCoeff (geomShiftSeries α) = 0 := by
  simp [geomShiftSeries_def]

/-- Degree-`0` coefficient of `geomShiftSeries α`. -/
@[simp, grind =]
theorem coeff_zero_geomShiftSeries (α : ℝ) :
    PowerSeries.coeff 0 (geomShiftSeries α) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_geomShiftSeries]

/-- Positive-degree coefficient `[X^{n + 1}] (X (1 - α X)⁻¹) = αⁿ`. -/
@[simp, grind =]
theorem coeff_succ_geomShiftSeries (α : ℝ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (geomShiftSeries α) = α ^ n := by
  rw [geomShiftSeries_def, PowerSeries.coeff_succ_X_mul, coeff_invOneSubSmulX]

/-- Forward shift `shift (X (1 - α X)⁻¹) = (1 - α X)⁻¹`. -/
@[simp]
theorem shift_geomShiftSeries (α : ℝ) :
    PowerSeries.shift (geomShiftSeries α) = invOneSubSmulX α := by
  rw [geomShiftSeries_def, PowerSeries.shift_X_mul]

/-- For `0 ≤ α`, `X (1 - α X)⁻¹` is a Pólya frequency formal power series. -/
theorem isPolyaFreq_coeff_geomShiftSeries {α : ℝ} (hα : 0 ≤ α) :
    IsPolyaFreq (fun n ↦ PowerSeries.coeff n (geomShiftSeries α)) := by
  have hshift := (isPolyaFreq_pow hα).shift 1
  convert hshift using 1
  ext n
  cases n <;> simp

/-! ### 2. Section 1: Quasi-Riordan Block Structure, Factorization, and Example 1.4 -/

/-- Block decomposition of a proper quasi-Riordan array `Q = [g, f]`, placing `g(0)` at `(0, 0)`,
`0` along row `0` right of column `0`, `shift g` in column `0` below row `0`, and the shifted
Appell Riordan array `(shift f, X)` on the `(i + 1, j + 1)` subblock. -/
theorem quasiRiordan_block_decomp {R : Type*} [CommRing R] (Q : QuasiRiordanArray R) :
    Q.toMatrix 0 0 = PowerSeries.constantCoeff Q.g ∧
      (∀ k : ℕ, Q.toMatrix 0 (k + 1) = 0) ∧
      (∀ n : ℕ, Q.toMatrix (n + 1) 0 = PowerSeries.coeff n (PowerSeries.shift Q.g)) ∧
      (∀ i j : ℕ, Q.toMatrix (i + 1) (j + 1) =
        (RiordanArray.appellOf (PowerSeries.shift Q.f)
          (PowerSeries.isUnit_iff_constantCoeff.mp Q.isUnit_shift_f)).entry i j) := by
  simp only [QuasiRiordanArray.toMatrix_apply]
  exact ⟨quasiRiordanMatrix_zero_zero Q.g Q.f,
    quasiRiordanMatrix_zero_succ Q.g Q.constantCoeff_f,
    quasiRiordanMatrix_succ_zero Q.g Q.f,
    quasiRiordanMatrix_succ_succ_appellOf Q.g Q.constantCoeff_f
      (PowerSeries.isUnit_iff_constantCoeff.mp Q.isUnit_shift_f)⟩

/-- Finite leading-principal block structure of `Q.leadPrincipal (n + 1)` matching the truncated
quasi-Riordan decomposition. -/
theorem quasiRiordan_leadPrincipal_succ_block {R : Type*} [CommRing R]
    (Q : QuasiRiordanArray R) (n : ℕ) :
    Q.leadPrincipal (n + 1) 0 0 = PowerSeries.constantCoeff Q.g ∧
      (∀ j : Fin (n + 1), Q.leadPrincipal (n + 1) 0 j.succ = 0) ∧
      (∀ i : Fin (n + 1), Q.leadPrincipal (n + 1) i.succ 0 =
        PowerSeries.coeff i.1 (PowerSeries.shift Q.g)) ∧
      (∀ i j : Fin (n + 1), Q.leadPrincipal (n + 1) i.succ j.succ =
        (RiordanArray.appellOf (PowerSeries.shift Q.f)
          (PowerSeries.isUnit_iff_constantCoeff.mp Q.isUnit_shift_f)).leadPrincipal n i j) := by
  simp only [QuasiRiordanArray.leadPrincipal_apply, RiordanArray.leadPrincipal_apply,
    Fin.val_zero, Fin.val_succ]
  exact ⟨quasiRiordanMatrix_zero_zero Q.g Q.f,
    fun j ↦ quasiRiordanMatrix_zero_succ Q.g Q.constantCoeff_f j.1,
    fun i ↦ quasiRiordanMatrix_succ_zero Q.g Q.f i.1,
    fun i j ↦ quasiRiordanMatrix_succ_succ_appellOf Q.g Q.constantCoeff_f
      (PowerSeries.isUnit_iff_constantCoeff.mp Q.isUnit_shift_f) i.1 j.1⟩

/-- Appell specialization `[g, X g] = (g, X)` for any `g ∈ R⟦X⟧` with unit constant term. -/
theorem quasiRiordan_appell_special_case {R : Type*} [CommRing R] (g : R⟦X⟧)
    (hg : IsUnit (PowerSeries.constantCoeff g)) :
    quasiRiordanMatrix g (PowerSeries.X * g) = (RiordanArray.appellOf g hg).toMatrix :=
  quasiRiordanMatrix_self_X_mul g hg

/-- Factorization `(g, f) = [g, f] ([1] ⊕ (g, f))` of a proper Riordan array in truncated
lower-triangular matrix multiplication. -/
theorem riordan_eq_quasiRiordan_ltMul_blockOne {R : Type*} [CommRing R] (D : RiordanArray R) :
    D.toMatrix = (quasiRiordanMatrix D.g D.f).ltMul (blockOneMatrix D.toMatrix) :=
  D.toMatrix_eq_quasiRiordanMatrix_ltMul_blockOne

/-- Leading-principal recurrence `(g, f)_{n + 1} = [g, f]_{n + 1} ([1] ⊕ (g, f)_n)` for proper
Riordan arrays. -/
theorem riordan_leadPrincipal_succ_eq_quasiRiordan_mul_blockOne {R : Type*} [CommRing R]
    (D : RiordanArray R) (n : ℕ) :
    D.leadPrincipal (n + 1) =
      (quasiRiordanMatrix D.g D.f).leadPrincipal (n + 1) *
        finBlockOneMatrix (D.leadPrincipal n) :=
  D.leadPrincipal_succ_eq_quasiRiordan_mul_finBlockOne n

/-- Bridge identifying `Combinatorics.finBlockOneMatrix` with the explicit `[1] ⊕ M` block matrix
expected by `Matrix.IsTotallyNonneg.blockOne`. -/
theorem finBlockOneMatrix_eq_blockOne {R : Type*} [Zero R] [One R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    finBlockOneMatrix M =
      Matrix.of fun i j : Fin (n + 1) ↦
        if i = 0 ∧ j = 0 then 1
        else if h : i = 0 ∨ j = 0 then 0
        else M ⟨i.1 - 1, by
            have : i.1 ≠ 0 := Fin.val_ne_of_ne (not_or.mp h).1
            omega⟩
          ⟨j.1 - 1, by
            have : j.1 ≠ 0 := Fin.val_ne_of_ne (not_or.mp h).2
            omega⟩ := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

/-- Mao–Mu–Wang total-positivity transfer: if the quasi-Riordan matrix `[D.g, D.f]` of a proper
Riordan array `D` over `ℝ` is totally nonnegative, then `D.toMatrix` is totally nonnegative. -/
theorem isTotallyNonneg_riordan_of_quasiRiordan (D : RiordanArray ℝ)
    (hQ : (quasiRiordanMatrix D.g D.f).IsTotallyNonneg) :
    D.toMatrix.IsTotallyNonneg := by
  have hg0 : 0 ≤ PowerSeries.constantCoeff D.g := by
    simpa [quasiRiordanMatrix_zero_zero] using entry_nonneg_of_isTotallyNonneg hQ 0 0
  rw [Matrix.isTotallyNonneg_iff_forall_leadPrincipal] at hQ ⊢
  intro n
  induction n with
  | zero =>
    intro r rows cols hr _
    rcases r with _ | _ | m'
    · simp
    · rw [Matrix.det_fin_one]
      have hr0 : rows 0 = 0 := by ext; omega
      have hc0 : cols 0 = 0 := by ext; omega
      simpa [hr0, hc0, Matrix.leadPrincipal_apply, RiordanArray.toMatrix_apply,
        RiordanArray.entry_diag] using hg0
    · have hlt : (rows 0).1 < (rows 1).1 := Fin.lt_def.mp (hr (by simp : (0 : Fin (m' + 2)) < 1))
      have h0 := (rows 0).isLt
      have h1 := (rows 1).isLt
      omega
  | succ m ih =>
    change (D.leadPrincipal (m + 1)).IsTotallyNonneg
    rw [D.leadPrincipal_succ_eq_quasiRiordan_mul_finBlockOne m, finBlockOneMatrix_eq_blockOne]
    exact (hQ (m + 1)).mul ih.blockOne

/-- Quasi-Riordan formulation of `isTotallyNonneg_riordan_of_quasiRiordan`: if `Q` is totally
nonnegative, then its associated Riordan array `Q.toRiordanArray` is totally nonnegative. -/
theorem isTotallyNonneg_toRiordanArray_of_quasiRiordan (Q : QuasiRiordanArray ℝ)
    (hQ : Q.toMatrix.IsTotallyNonneg) :
    Q.toRiordanArray.toMatrix.IsTotallyNonneg := by
  rw [QuasiRiordanArray.toMatrix_def, ← Q.toRiordanArray_g, ← Q.toRiordanArray_f] at hQ
  exact isTotallyNonneg_riordan_of_quasiRiordan Q.toRiordanArray hQ

/-- Column-`0` series `g(t) = (1 + t)²` of the counterexample `[g, f]` showing that Pólya
frequency generating series do not suffice for quasi-Riordan total nonnegativity. -/
noncomputable def exGfNotTpG : ℝ⟦X⟧ :=
  (1 + PowerSeries.X) ^ 2

/-- Unfolding formula for `exGfNotTpG`. -/
theorem exGfNotTpG_def : exGfNotTpG = (1 + PowerSeries.X) ^ 2 := by
  rfl

/-- Column-`1` series `f(t) = t / (1 - t)` of the counterexample `[g, f]`. -/
noncomputable def exGfNotTpF : ℝ⟦X⟧ :=
  geomShiftSeries 1

/-- Unfolding formula for `exGfNotTpF`. -/
theorem exGfNotTpF_def : exGfNotTpF = geomShiftSeries 1 := by
  rfl

/-- Proper quasi-Riordan array `[(1 + t)², t / (1 - t)]`. -/
noncomputable def exGfNotTpArray : QuasiRiordanArray ℝ where
  g := exGfNotTpG
  f := exGfNotTpF
  isUnit_constantCoeff_g := by simp [exGfNotTpG_def]
  constantCoeff_f := by simp [exGfNotTpF_def]
  isUnit_coeff_one_f := by simp [exGfNotTpF_def]

/-- First generating series of `exGfNotTpArray`. -/
@[simp, grind =]
theorem exGfNotTpArray_g : exGfNotTpArray.g = exGfNotTpG := by
  rfl

/-- Second generating series of `exGfNotTpArray`. -/
@[simp, grind =]
theorem exGfNotTpArray_f : exGfNotTpArray.f = exGfNotTpF := by
  rfl

/-- `g(t) = (1 + t)²` is a Pólya frequency formal power series. -/
theorem isPolyaFreq_exGfNotTpG :
    IsPolyaFreq (fun n ↦ PowerSeries.coeff n exGfNotTpG) := by
  rw [exGfNotTpG_def]
  have hlin : IsPolyaFreq (fun n ↦ PowerSeries.coeff n (1 + PowerSeries.X : ℝ⟦X⟧)) := by
    have heq : (fun n ↦ PowerSeries.coeff n (1 + PowerSeries.X : ℝ⟦X⟧)) =
        (Polynomial.X + 1 : ℝ[X]).coeff := by
      ext n
      rcases n with _ | _ | k <;>
        simp [PowerSeries.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X]
    rw [heq]
    exact isPolyaFreq_coeff_X_add_one
  exact isPolyaFreq_coeff_pow hlin 2

/-- `f(t) = t / (1 - t)` is a Pólya frequency formal power series. -/
theorem isPolyaFreq_exGfNotTpF :
    IsPolyaFreq (fun n ↦ PowerSeries.coeff n exGfNotTpF) := by
  rw [exGfNotTpF_def]
  exact isPolyaFreq_coeff_geomShiftSeries zero_le_one

/-- The proper Riordan array `((1 + t)², t / (1 - t))` is totally nonnegative. -/
theorem isTotallyNonneg_riordan_exGfNotTp :
    exGfNotTpArray.toRiordanArray.toMatrix.IsTotallyNonneg := by
  refine RiordanArray.isTotallyNonneg_of_isPolyaFreq exGfNotTpArray.toRiordanArray ?_ ?_
  · simpa using isPolyaFreq_exGfNotTpG
  · simpa using isPolyaFreq_exGfNotTpF

/-- The `3 × 3` minor of `[(1 + t)², t / (1 - t)]` on rows `(1, 2, 3)` and columns `(0, 1, 2)`
equals `-1`. -/
theorem exGfNotTp_minor_123_012 :
    (exGfNotTpArray.toMatrix.submatrix ![1, 2, 3] ![0, 1, 2]).det = -1 := by
  have hexp : exGfNotTpG = 1 + (2 : ℝ) • PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [exGfNotTpG_def, Algebra.smul_def, map_ofNat]
    ring
  have hg1 : PowerSeries.coeff 1 exGfNotTpG = 2 := by
    rw [hexp]
    simp [PowerSeries.coeff_X]
  have hg2 : PowerSeries.coeff 2 exGfNotTpG = 1 := by
    rw [hexp]
    have hX1 : PowerSeries.coeff 2 (PowerSeries.X : ℝ⟦X⟧) = 0 := by simp [PowerSeries.coeff_X]
    simp [hX1]
  have hg3 : PowerSeries.coeff 3 exGfNotTpG = 0 := by
    rw [hexp]
    have hX1 : PowerSeries.coeff 3 (PowerSeries.X : ℝ⟦X⟧) = 0 := by simp [PowerSeries.coeff_X]
    have hX2 : PowerSeries.coeff 3 (PowerSeries.X ^ 2 : ℝ⟦X⟧) = 0 := by
      rw [PowerSeries.coeff_X_pow]
      simp
    simp [hX1, hX2]
  rw [Matrix.det_fin_three]
  simp [exGfNotTpF_def, hg1, hg2, hg3]

/-- Although both `(1 + t)²` and `t / (1 - t)` are Pólya frequency series and the Riordan array
`((1 + t)², t / (1 - t))` is totally nonnegative, the quasi-Riordan array
`[(1 + t)², t / (1 - t)]` is not totally nonnegative. -/
theorem not_isTotallyNonneg_exGfNotTp :
    ¬ exGfNotTpArray.toMatrix.IsTotallyNonneg := by
  intro htp
  have hdet := htp (by decide : StrictMono (![1, 2, 3] : Fin 3 → ℕ))
    (by decide : StrictMono (![0, 1, 2] : Fin 3 → ℕ))
  rw [exGfNotTp_minor_123_012] at hdet
  linarith

end Papers.arxiv_2406_07120
