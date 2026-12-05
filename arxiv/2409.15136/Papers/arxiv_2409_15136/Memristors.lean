module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marieke Heidema, Henk van Waarde, Bart
   Besselink, "Learning in memristive electrical circuits", arXiv:2409.15136v1,
   https://arxiv.org/abs/2409.15136v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Memristive Crossbar Arrays: Elements, Dynamics, and Problem Formulations

Formalization of Section II (`Memristors/singleMemristor.tex`, `Memristors/crossbarArray.tex`, and
`Memristors/problemStatement.tex`) of H. M. Heidema, H. J. van Waarde, and B. Besselink,
*Learning in Memristive Electrical Circuits* (`arXiv:2409.15136`).

## Main declarations

- **Single memristors**: `memductance`, `IsFluxMemristor`,
  `isFluxMemristor_iff_monotone_product`, `IsFluxMemristor.memductance_nonneg`,
  `IsLipschitzMemductance`, `isLipschitzMemductance_iff_lipschitzWith`,
  `IsCrossbarMemristorArray`, `IsCrossbarMemristorArray.memductance_pos`,
  `cubic_isFluxMemristor`, `memductance_cubic_zero`.
- **Crossbar structure and dynamics**: `onesRow`, `crossbarIncidence`,
  `crossbarIncidence_reindex`, `switchMatrix`, `IsSwitchMatrix`, `memductanceMat`,
  `memductanceDiag`, `IsCrossbarSolution`, `crossbarFlux`, `crossbarCurrent`,
  `isCrossbarSolution_of_hasDerivAt`, `isCrossbarSolution_row_current_of_groundedRows`,
  `isCrossbarSolution_col_current_of_groundedCols`, `equilibrium_of_zero_input`,
  `isCrossbarSolution_crossbarFlux_of_integrable`.
- **Problem formulations**: `consistentMemductances`, `SolvesReadingProblem`,
  `SolvesWritingProblem`.
- **Concrete non-degenerate memristor models**: `sqrtAddCharge`, `memductance_sqrtAddCharge`,
  `isFluxMemristor_sqrtAddCharge`, `isLipschitzMemductance_sqrtAddCharge`,
  `sqrtAdd_isCrossbarMemristorArray`, `exists_memductance_sqrtAddCharge_eq`.

## Source correspondence

- `Memristors/singleMemristor.tex`: Eq. `\eqref{eqn:flux controlled v2}` (`memductance`),
  Assumption 1 `\label{assumption 1}` (`IsFluxMemristor`), Assumption 2 `\label{assumption 2}`
  (`IsLipschitzMemductance`), combined array assumptions (`IsCrossbarMemristorArray`).
- `Memristors/crossbarArray.tex`: Eq. `\eqref{eqn: incidence matrix}` (`onesRow`,
  `crossbarIncidence`, `crossbarIncidence_reindex`), switches (`switchMatrix`, `IsSwitchMatrix`),
  memductance matrices (`memductanceMat`, `memductanceDiag`), Eq.
  `\eqref{eqn:general crossbar array}` (`IsCrossbarSolution`, `crossbarFlux`, `crossbarCurrent`),
  Remark 3 (`equilibrium_of_zero_input`).
- `Memristors/problemStatement.tex`: Definition 1 (`consistentMemductances`), Problem 1
  `\label{reading problem}` (`SolvesReadingProblem`), Problem 2 `\label{writing problem}`
  (`SolvesWritingProblem`).

## Formalization notes

- `Memristors/singleMemristor.tex` (line 25) claims that Assumption 1 alone implies strict
  positivity `W_{kl}(φ) > 0` for all `φ ∈ ℝ`. Assumption 1 only implies `W_{kl}(φ) ≥ 0`
  (`IsFluxMemristor.memductance_nonneg`), witnessed by `φ ↦ φ ^ 3` (`cubic_isFluxMemristor`,
  `memductance_cubic_zero`). Strict positivity `0 < W_{kl}(φ)` holds for all `φ ∈ ℝ` once
  Assumption 2 (`StrictMono W_{kl}`) is included (`IsCrossbarMemristorArray.memductance_pos`).
-/

@[expose] public section

namespace Papers.arxiv_2409_15136

open scoped Kronecker Matrix

/-! ### 1. Single memristors -/

/-- The memductance `W(φ) = dg/dφ(φ)` associated with a charge-flux relation `g : ℝ → ℝ`. -/
noncomputable def memductance (g : ℝ → ℝ) (φ : ℝ) : ℝ := deriv g φ

theorem memductance_def (g : ℝ → ℝ) (φ : ℝ) : memductance g φ = deriv g φ := rfl

/-- Evaluating `memductance g φ` when `g` has derivative `c` at `φ` yields `c`. -/
theorem memductance_eq_of_hasDerivAt {g : ℝ → ℝ} {φ c : ℝ} (h : HasDerivAt g c φ) :
    memductance g φ = c := h.deriv

/-- A flux-controlled memristor charge curve `g : ℝ → ℝ` is `C¹` and strictly monotone. -/
def IsFluxMemristor (g : ℝ → ℝ) : Prop := ContDiff ℝ 1 g ∧ StrictMono g

theorem isFluxMemristor_def (g : ℝ → ℝ) :
    IsFluxMemristor g ↔ ContDiff ℝ 1 g ∧ StrictMono g := Iff.rfl

@[simp, grind =]
theorem isFluxMemristor_iff {g : ℝ → ℝ} :
    IsFluxMemristor g ↔ ContDiff ℝ 1 g ∧ StrictMono g := Iff.rfl

/-- Product-monotonicity characterization of `IsFluxMemristor`: `g` is `C¹` and
`(g φ - g φ') * (φ - φ') > 0` for all `φ ≠ φ'`. -/
theorem isFluxMemristor_iff_monotone_product {g : ℝ → ℝ} :
    IsFluxMemristor g ↔ ContDiff ℝ 1 g ∧ ∀ φ φ', φ ≠ φ' → 0 < (g φ - g φ') * (φ - φ') := by
  refine and_congr_right fun _ ↦ ⟨fun h φ φ' hne ↦ ?_, fun h φ φ' hlt ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (h hlt)) (sub_neg.mpr hlt)
    · exact mul_pos (sub_pos.mpr (h hgt)) (sub_pos.mpr hgt)
  · exact sub_neg.mp (neg_of_mul_pos_left (h φ φ' hlt.ne) (sub_neg.mpr hlt).le)

namespace IsFluxMemristor
variable {g : ℝ → ℝ}

theorem contDiff (hg : IsFluxMemristor g) : ContDiff ℝ 1 g := hg.1
theorem strictMono (hg : IsFluxMemristor g) : StrictMono g := hg.2
theorem differentiable (hg : IsFluxMemristor g) : Differentiable ℝ g :=
  hg.1.differentiable one_ne_zero
theorem continuous (hg : IsFluxMemristor g) : Continuous g := hg.differentiable.continuous
theorem continuous_memductance (hg : IsFluxMemristor g) : Continuous (memductance g) :=
  hg.1.continuous_deriv_one

/-- For any `IsFluxMemristor g`, `memductance g φ` is nonnegative for all `φ : ℝ`. -/
theorem memductance_nonneg (hg : IsFluxMemristor g) (φ : ℝ) : 0 ≤ memductance g φ :=
  hg.2.monotone.deriv_nonneg

end IsFluxMemristor

/-- A memductance function `W` is strictly monotone and `β`-Lipschitz continuous with `0 < β`. -/
def IsLipschitzMemductance (W : ℝ → ℝ) (β : ℝ) : Prop :=
  0 < β ∧ StrictMono W ∧ ∀ φ φ', |W φ - W φ'| ≤ β * |φ - φ'|

theorem isLipschitzMemductance_def (W : ℝ → ℝ) (β : ℝ) :
    IsLipschitzMemductance W β ↔
      0 < β ∧ StrictMono W ∧ ∀ φ φ', |W φ - W φ'| ≤ β * |φ - φ'| := Iff.rfl

@[simp, grind =]
theorem isLipschitzMemductance_iff {W : ℝ → ℝ} {β : ℝ} :
    IsLipschitzMemductance W β ↔
      0 < β ∧ StrictMono W ∧ ∀ φ φ', |W φ - W φ'| ≤ β * |φ - φ'| := Iff.rfl

/-- Equivalence between `IsLipschitzMemductance` and Mathlib's `LipschitzWith`. -/
theorem isLipschitzMemductance_iff_lipschitzWith {W : ℝ → ℝ} {β : ℝ} :
    IsLipschitzMemductance W β ↔
      0 < β ∧ StrictMono W ∧ LipschitzWith (Real.toNNReal β) W := by
  refine and_congr_right fun hβ ↦ and_congr_right fun _ ↦ ?_
  rw [lipschitzWith_iff_dist_le_mul]
  simp [Real.dist_eq, Real.coe_toNNReal β hβ.le]

namespace IsLipschitzMemductance
variable {W : ℝ → ℝ} {β : ℝ}

theorem pos_beta (hW : IsLipschitzMemductance W β) : 0 < β := hW.1
theorem strictMono (hW : IsLipschitzMemductance W β) : StrictMono W := hW.2.1
theorem lipschitz_bound (hW : IsLipschitzMemductance W β) (φ φ' : ℝ) :
    |W φ - W φ'| ≤ β * |φ - φ'| := hW.2.2 φ φ'
theorem lipschitzWith (hW : IsLipschitzMemductance W β) : LipschitzWith ⟨β, hW.1.le⟩ W :=
  LipschitzWith.of_dist_le_mul fun φ φ' ↦ by simp only [Real.dist_eq]; exact hW.2.2 φ φ'
theorem continuous (hW : IsLipschitzMemductance W β) : Continuous W := hW.lipschitzWith.continuous
theorem injective (hW : IsLipschitzMemductance W β) : Function.Injective W := hW.2.1.injective

/-- Coercive quadratic bound `(W φ - W φ') ^ 2 ≤ β * ((W φ - W φ') * (φ - φ'))`. -/
theorem sq_sub_le_mul (hW : IsLipschitzMemductance W β) (φ φ' : ℝ) :
    (W φ - W φ') ^ 2 ≤ β * ((W φ - W φ') * (φ - φ')) := by
  have hmono : 0 ≤ (W φ - W φ') * (φ - φ') := by
    rcases le_total φ φ' with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hW.2.1.monotone h)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (hW.2.1.monotone h)) (sub_nonneg.mpr h)
  have habs : |W φ - W φ'| * |W φ - W φ'| ≤ |W φ - W φ'| * (β * |φ - φ'|) :=
    mul_le_mul_of_nonneg_left (hW.2.2 φ φ') (abs_nonneg _)
  have hlhs : |W φ - W φ'| * |W φ - W φ'| = (W φ - W φ') ^ 2 := by rw [← sq, sq_abs]
  have hrhs : |W φ - W φ'| * (β * |φ - φ'|) = β * ((W φ - W φ') * (φ - φ')) := by
    rw [mul_left_comm, ← abs_mul, abs_of_nonneg hmono]
  linarith

end IsLipschitzMemductance

/-- An `m × n` array of flux-controlled memristors satisfying both `IsFluxMemristor` and
`IsLipschitzMemductance` with a uniform positive Lipschitz constant `β`. -/
def IsCrossbarMemristorArray {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ) (β : ℝ) : Prop :=
  0 < β ∧ ∀ k l, IsFluxMemristor (g k l) ∧ IsLipschitzMemductance (memductance (g k l)) β

theorem isCrossbarMemristorArray_def {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ) (β : ℝ) :
    IsCrossbarMemristorArray g β ↔
      0 < β ∧ ∀ k l, IsFluxMemristor (g k l) ∧ IsLipschitzMemductance (memductance (g k l)) β :=
  Iff.rfl

@[simp, grind =]
theorem isCrossbarMemristorArray_iff {m n : ℕ} {g : Fin m → Fin n → ℝ → ℝ} {β : ℝ} :
    IsCrossbarMemristorArray g β ↔
      0 < β ∧ ∀ k l, IsFluxMemristor (g k l) ∧ IsLipschitzMemductance (memductance (g k l)) β :=
  Iff.rfl

namespace IsCrossbarMemristorArray
variable {m n : ℕ} {g : Fin m → Fin n → ℝ → ℝ} {β : ℝ}

theorem pos_beta (hg : IsCrossbarMemristorArray g β) : 0 < β := hg.1
theorem isFluxMemristor (hg : IsCrossbarMemristorArray g β) (k : Fin m) (l : Fin n) :
    IsFluxMemristor (g k l) := (hg.2 k l).1
theorem isLipschitzMemductance (hg : IsCrossbarMemristorArray g β) (k : Fin m) (l : Fin n) :
    IsLipschitzMemductance (memductance (g k l)) β := (hg.2 k l).2

/-- On any `IsCrossbarMemristorArray`, `memductance (g k l) φ > 0` for all `φ : ℝ`. -/
theorem memductance_pos (hg : IsCrossbarMemristorArray g β) (k : Fin m) (l : Fin n) (φ : ℝ) :
    0 < memductance (g k l) φ :=
  lt_of_le_of_lt ((hg.isFluxMemristor k l).memductance_nonneg _)
    ((hg.isLipschitzMemductance k l).strictMono (sub_one_lt φ))

theorem memductance_strictMono (hg : IsCrossbarMemristorArray g β) (k : Fin m) (l : Fin n) :
    StrictMono (memductance (g k l)) := (hg.isLipschitzMemductance k l).strictMono
theorem memductance_lipschitz (hg : IsCrossbarMemristorArray g β) (k : Fin m) (l : Fin n)
    (φ φ' : ℝ) : |memductance (g k l) φ - memductance (g k l) φ'| ≤ β * |φ - φ'| :=
  (hg.isLipschitzMemductance k l).lipschitz_bound φ φ'
theorem memductance_continuous (hg : IsCrossbarMemristorArray g β) (k : Fin m) (l : Fin n) :
    Continuous (memductance (g k l)) := (hg.isLipschitzMemductance k l).continuous
theorem memductance_injective (hg : IsCrossbarMemristorArray g β) (k : Fin m) (l : Fin n) :
    Function.Injective (memductance (g k l)) := (hg.isLipschitzMemductance k l).injective
theorem contDiff_charge (hg : IsCrossbarMemristorArray g β) (k : Fin m) (l : Fin n) :
    ContDiff ℝ 1 (g k l) := (hg.isFluxMemristor k l).contDiff

end IsCrossbarMemristorArray

/-- The cubic charge curve `φ ↦ φ ^ 3` is `C¹` and strictly monotone (`IsFluxMemristor`). -/
theorem cubic_isFluxMemristor : IsFluxMemristor (fun φ : ℝ ↦ φ ^ 3) :=
  ⟨contDiff_id.pow 3, Odd.strictMono_pow (by decide)⟩

/-- The memductance of `φ ↦ φ ^ 3` vanishes at `φ = 0`, demonstrating that `IsFluxMemristor`
alone does not force strict positivity of `memductance`. -/
theorem memductance_cubic_zero : memductance (fun φ : ℝ ↦ φ ^ 3) 0 = 0 := by
  have hd : HasDerivAt (fun φ : ℝ ↦ φ ^ 3) (3 * (0 : ℝ) ^ (3 - 1)) 0 := hasDerivAt_pow 3 0
  rw [memductance_def, hd.deriv]
  norm_num

/-! ### 2. Crossbar incidence matrix, switches, and dynamics -/

/-- The `1 × k` all-ones row vector `𝟏_kᵀ`. -/
def onesRow (k : ℕ) : Matrix Unit (Fin k) ℝ := Matrix.of fun _ _ ↦ 1

theorem onesRow_def (k : ℕ) : onesRow k = Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =]
theorem onesRow_apply (k : ℕ) (u : Unit) (j : Fin k) : onesRow k u j = 1 := rfl

/-- The incidence matrix `D` of the `m × n` memristive crossbar array with all switches closed,
formed from the Kronecker block rows `I_n ⊗ 𝟏_mᵀ` and `-𝟏_nᵀ ⊗ I_m`. -/
def crossbarIncidence (m n : ℕ) : Matrix (Fin n ⊕ Fin m) (Fin n × Fin m) ℝ :=
  Matrix.fromRows
    (Matrix.reindex (Equiv.prodPUnit (Fin n)) (Equiv.refl _)
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ onesRow m))
    (Matrix.reindex (Equiv.punitProd (Fin m)) (Equiv.refl _)
      (-(onesRow n) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)))

theorem crossbarIncidence_def (m n : ℕ) :
    crossbarIncidence m n =
      Matrix.fromRows
        (Matrix.reindex (Equiv.prodPUnit (Fin n)) (Equiv.refl _)
          ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ onesRow m))
        (Matrix.reindex (Equiv.punitProd (Fin m)) (Equiv.refl _)
          (-(onesRow n) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))) := rfl

@[simp, grind =]
theorem crossbarIncidence_inl (m n : ℕ) (l : Fin n) (jk : Fin n × Fin m) :
    crossbarIncidence m n (Sum.inl l) jk = if l = jk.1 then 1 else 0 := by
  simp [crossbarIncidence, Matrix.one_apply]

@[simp, grind =]
theorem crossbarIncidence_inr (m n : ℕ) (k : Fin m) (jk : Fin n × Fin m) :
    crossbarIncidence m n (Sum.inr k) jk = if k = jk.2 then -1 else 0 := by
  simp [crossbarIncidence, Matrix.one_apply]; split_ifs <;> ring

@[simp, grind =]
theorem crossbarIncidence_mulVec_inl (m n : ℕ) (v : Fin n × Fin m → ℝ) (l : Fin n) :
    (crossbarIncidence m n *ᵥ v) (Sum.inl l) = ∑ k : Fin m, v (l, k) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, crossbarIncidence_inl, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hl; simp [hl.symm]
  · intro h; exact (h (Finset.mem_univ l)).elim

@[simp, grind =]
theorem crossbarIncidence_mulVec_inr (m n : ℕ) (v : Fin n × Fin m → ℝ) (k : Fin m) :
    (crossbarIncidence m n *ᵥ v) (Sum.inr k) = -∑ l : Fin n, v (l, k) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, crossbarIncidence_inr, ite_mul,
    neg_mul, one_mul, zero_mul]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk; simp [hk.symm]
  · intro h; exact (h (Finset.mem_univ k)).elim

@[simp, grind =]
theorem crossbarIncidence_transpose_mulVec (m n : ℕ) (P : Fin n ⊕ Fin m → ℝ)
    (lk : Fin n × Fin m) :
    ((crossbarIncidence m n)ᵀ *ᵥ P) lk = P (Sum.inl lk.1) - P (Sum.inr lk.2) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]

/-- Reindexing `crossbarIncidence m n` by `finSumFinEquiv` and `finProdFinEquiv` produces the
explicit `(n + m) × (n * m)` real incidence matrix in column-major order. -/
theorem crossbarIncidence_reindex (m n : ℕ) :
    Matrix.reindex finSumFinEquiv finProdFinEquiv (crossbarIncidence m n) =
      Matrix.of fun i j ↦
        Fin.addCases
          (fun l ↦ if l = j.divNat then (1 : ℝ) else 0)
          (fun k ↦ if k = j.modNat then (-1 : ℝ) else 0) i := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.of_apply]
  refine Fin.addCases (fun l ↦ ?_) (fun k ↦ ?_) i <;> simp [finProdFinEquiv]

section Switches
variable {m n : ℕ}

/-- Diagonal selector (switch) matrix `S = diag(vec(s))` with `1` for closed switches (`true`)
and `0` for open switches (`false`). -/
def switchMatrix (s : Fin m → Fin n → Bool) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  Matrix.diagonal (Matrix.vec fun k l ↦ if s k l then 1 else 0)

theorem switchMatrix_def (s : Fin m → Fin n → Bool) :
    switchMatrix s = Matrix.diagonal (Matrix.vec fun k l ↦ if s k l then 1 else 0) := rfl

@[simp, grind =]
theorem switchMatrix_apply (s : Fin m → Fin n → Bool) (ij kl : Fin n × Fin m) :
    switchMatrix s ij kl = if ij = kl then (if s ij.2 ij.1 then 1 else 0) else 0 := by
  simp [switchMatrix, Matrix.diagonal_apply]

@[simp]
theorem switchMatrix_mul_self (s : Fin m → Fin n → Bool) :
    switchMatrix s * switchMatrix s = switchMatrix s := by
  rw [switchMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext ⟨l, k⟩; cases s k l <;> simp

@[simp]
theorem switchMatrix_transpose (s : Fin m → Fin n → Bool) :
    (switchMatrix s)ᵀ = switchMatrix s := by simp [switchMatrix]

@[simp, grind =]
theorem switchMatrix_mulVec (s : Fin m → Fin n → Bool) (v : Fin n × Fin m → ℝ)
    (lk : Fin n × Fin m) :
    (switchMatrix s *ᵥ v) lk = if s lk.2 lk.1 then v lk else 0 := by
  simp [switchMatrix, Matrix.mulVec_diagonal]

@[simp]
theorem switchMatrix_true (m n : ℕ) :
    switchMatrix (fun (_ : Fin m) (_ : Fin n) ↦ true) = 1 := by
  ext ij kl; simp [Matrix.one_apply]

/-- A matrix `S` is a valid switch matrix if `S = switchMatrix s` for some selector array `s`. -/
def IsSwitchMatrix (S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) : Prop :=
  ∃ s : Fin m → Fin n → Bool, S = switchMatrix s

theorem isSwitchMatrix_def (S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    IsSwitchMatrix S ↔ ∃ s : Fin m → Fin n → Bool, S = switchMatrix s := Iff.rfl

@[simp, grind =]
theorem isSwitchMatrix_iff {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ} :
    IsSwitchMatrix S ↔ ∃ s : Fin m → Fin n → Bool, S = switchMatrix s := Iff.rfl

theorem IsSwitchMatrix.mul_self {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : IsSwitchMatrix S) : S * S = S := by rcases hS with ⟨s, rfl⟩; exact switchMatrix_mul_self s

theorem IsSwitchMatrix.transpose {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (hS : IsSwitchMatrix S) : Sᵀ = S := by rcases hS with ⟨s, rfl⟩; exact switchMatrix_transpose s

theorem isSwitchMatrix_one (m n : ℕ) :
    IsSwitchMatrix (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :=
  ⟨fun _ _ ↦ true, (switchMatrix_true m n).symm⟩

theorem isSwitchMatrix_switchMatrix (s : Fin m → Fin n → Bool) :
    IsSwitchMatrix (switchMatrix s) := ⟨s, rfl⟩

end Switches

section MemductanceMatrices
variable {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)

/-- The `m × n` matrix of instantaneous memductance values `[W_{kl}(φ_{kl})]`. -/
noncomputable def memductanceMat (φ : Fin n × Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun k l ↦ memductance (g k l) (φ (l, k))

theorem memductanceMat_def (φ : Fin n × Fin m → ℝ) :
    memductanceMat g φ = Matrix.of fun k l ↦ memductance (g k l) (φ (l, k)) := rfl

@[simp, grind =]
theorem memductanceMat_apply (φ : Fin n × Fin m → ℝ) (k : Fin m) (l : Fin n) :
    memductanceMat g φ k l = memductance (g k l) (φ (l, k)) := rfl

/-- The `mn × mn` diagonal memductance matrix `W(φ) = diag(vec(memductanceMat g φ))`. -/
noncomputable def memductanceDiag (φ : Fin n × Fin m → ℝ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  Matrix.diagonal (memductanceMat g φ).vec

theorem memductanceDiag_def (φ : Fin n × Fin m → ℝ) :
    memductanceDiag g φ = Matrix.diagonal (memductanceMat g φ).vec := rfl

@[simp, grind =]
theorem memductanceDiag_apply (φ : Fin n × Fin m → ℝ) (ij kl : Fin n × Fin m) :
    memductanceDiag g φ ij kl =
      if ij = kl then memductance (g ij.2 ij.1) (φ ij) else 0 := by
  simp [memductanceDiag, Matrix.diagonal_apply]

@[simp, grind =]
theorem memductanceDiag_mulVec (φ v : Fin n × Fin m → ℝ) (lk : Fin n × Fin m) :
    (memductanceDiag g φ *ᵥ v) lk = memductance (g lk.2 lk.1) (φ lk) * v lk := by
  simp [memductanceDiag, Matrix.mulVec_diagonal]

@[simp]
theorem memductanceDiag_transpose (φ : Fin n × Fin m → ℝ) :
    (memductanceDiag g φ)ᵀ = memductanceDiag g φ := by simp [memductanceDiag]

end MemductanceMatrices

namespace IsCrossbarMemristorArray
variable {m n : ℕ} {g : Fin m → Fin n → ℝ → ℝ} {β : ℝ}

/-- Every entry of `memductanceMat g φ` is strictly positive on a crossbar memristor array. -/
theorem memductanceMat_pos (hg : IsCrossbarMemristorArray g β) (φ : Fin n × Fin m → ℝ)
    (k : Fin m) (l : Fin n) : 0 < memductanceMat g φ k l :=
  hg.memductance_pos k l (φ (l, k))

/-- `memductanceMat g` is injective in the flux vector `φ`. -/
theorem memductanceMat_inj (hg : IsCrossbarMemristorArray g β) {φ ψ : Fin n × Fin m → ℝ} :
    memductanceMat g φ = memductanceMat g ψ ↔ φ = ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext ⟨l, k⟩
  exact hg.memductance_injective k l (congr_fun (congr_fun h k) l)

/-- `memductanceDiag g` is injective in the flux vector `φ`. -/
theorem memductanceDiag_inj (hg : IsCrossbarMemristorArray g β) {φ ψ : Fin n × Fin m → ℝ} :
    memductanceDiag g φ = memductanceDiag g ψ ↔ φ = ψ :=
  ⟨fun h ↦ hg.memductanceMat_inj.mp (Matrix.vec_inj.mp (Matrix.diagonal_injective h)),
    fun h ↦ h ▸ rfl⟩

end IsCrossbarMemristorArray

section Dynamics
variable {m n : ℕ}

/-- Integral-form (Carathéodory) solution of the memristive crossbar array dynamics on `[0, T]` for
charge functions `g`, switch schedule `S`, terminal voltages `P`, flux trajectory `φ`, and terminal
currents `J`. -/
def IsCrossbarSolution (g : Fin m → Fin n → ℝ → ℝ) (T : ℝ)
    (S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)
    (P : ℝ → Fin n ⊕ Fin m → ℝ) (φ : ℝ → Fin n × Fin m → ℝ)
    (J : ℝ → Fin n ⊕ Fin m → ℝ) : Prop :=
  0 ≤ T ∧
    ∀ t ∈ Set.Icc 0 T,
      (IntervalIntegrable (fun u ↦ S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
          MeasureTheory.volume 0 t ∧
        φ t = φ 0 + ∫ u in (0 : ℝ)..t, S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u) ∧
      J t =
        (crossbarIncidence m n) *ᵥ
          (S t *ᵥ (memductanceDiag g (φ t) *ᵥ (S t *ᵥ ((crossbarIncidence m n)ᵀ *ᵥ P t))))

theorem isCrossbarSolution_def (g : Fin m → Fin n → ℝ → ℝ) (T : ℝ)
    (S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (P : ℝ → Fin n ⊕ Fin m → ℝ)
    (φ : ℝ → Fin n × Fin m → ℝ) (J : ℝ → Fin n ⊕ Fin m → ℝ) :
    IsCrossbarSolution g T S P φ J ↔
      0 ≤ T ∧ ∀ t ∈ Set.Icc 0 T,
        (IntervalIntegrable (fun u ↦ S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
            MeasureTheory.volume 0 t ∧
          φ t = φ 0 + ∫ u in (0 : ℝ)..t, S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u) ∧
        J t = (crossbarIncidence m n) *ᵥ
          (S t *ᵥ (memductanceDiag g (φ t) *ᵥ (S t *ᵥ ((crossbarIncidence m n)ᵀ *ᵥ P t)))) :=
  Iff.rfl

section SolutionLemmas
variable {g : Fin m → Fin n → ℝ → ℝ} {T : ℝ}
  {S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
  {P : ℝ → Fin n ⊕ Fin m → ℝ} {φ : ℝ → Fin n × Fin m → ℝ}
  {J : ℝ → Fin n ⊕ Fin m → ℝ}

@[simp, grind =]
theorem isCrossbarSolution_iff :
    IsCrossbarSolution g T S P φ J ↔
      0 ≤ T ∧ ∀ t ∈ Set.Icc 0 T,
        (IntervalIntegrable (fun u ↦ S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
            MeasureTheory.volume 0 t ∧
          φ t = φ 0 + ∫ u in (0 : ℝ)..t, S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u) ∧
        J t = (crossbarIncidence m n) *ᵥ
          (S t *ᵥ (memductanceDiag g (φ t) *ᵥ (S t *ᵥ ((crossbarIncidence m n)ᵀ *ᵥ P t)))) :=
  Iff.rfl

/-- A classical differentiable solution `φ` with `dφ/dt = S(t) Dᵀ P(t)` and integrable driving
term satisfies `IsCrossbarSolution`. -/
theorem isCrossbarSolution_of_hasDerivAt (hT : 0 ≤ T)
    (hint : IntervalIntegrable (fun u ↦ S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
      MeasureTheory.volume 0 T)
    (hderiv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt φ (S t *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P t) t)
    (hJ : ∀ t ∈ Set.Icc 0 T,
      J t = (crossbarIncidence m n) *ᵥ
        (S t *ᵥ (memductanceDiag g (φ t) *ᵥ (S t *ᵥ ((crossbarIncidence m n)ᵀ *ᵥ P t))))) :
    IsCrossbarSolution g T S P φ J := by
  refine ⟨hT, fun t ht ↦ ?_⟩
  have hint_t : IntervalIntegrable (fun u ↦ S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
      MeasureTheory.volume 0 t :=
    hint.mono_set (by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2)
  have hftc : ∫ u in (0 : ℝ)..t, S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u = φ t - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hderiv u (Set.Icc_subset_Icc_right ht.2 (Set.uIcc_of_le ht.1 ▸ hu))) hint_t
  exact ⟨⟨hint_t, by rw [hftc, add_sub_cancel]⟩, hJ t ht⟩

/-- Driving-term interval integrability on `[0, t]` extracted from `IsCrossbarSolution`. -/
theorem isCrossbarSolution_intervalIntegrable (h : IsCrossbarSolution g T S P φ J)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun u ↦ S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
      MeasureTheory.volume 0 t := (h.2 t ht).1.1

/-- Integral flux-evolution equation at `t ∈ [0, T]` extracted from `IsCrossbarSolution`. -/
theorem isCrossbarSolution_flux_eq (h : IsCrossbarSolution g T S P φ J)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    φ t = φ 0 + ∫ u in (0 : ℝ)..t, S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u := (h.2 t ht).1.2

/-- Terminal current output equation at `t ∈ [0, T]` extracted from `IsCrossbarSolution`. -/
theorem isCrossbarSolution_current_eq (h : IsCrossbarSolution g T S P φ J)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    J t = (crossbarIncidence m n) *ᵥ
      (S t *ᵥ (memductanceDiag g (φ t) *ᵥ (S t *ᵥ ((crossbarIncidence m n)ᵀ *ᵥ P t)))) :=
  (h.2 t ht).2

/-- Row-terminal current formula under grounded rows (`P^B = 0`) and diagonal switch schedule
`switchMatrix (s t)`: `-J_k^B(t) = ∑ l, s_{kl}(t) W_{kl}(φ_{kl}(t)) P_l^A(t)`. -/
theorem isCrossbarSolution_row_current_of_groundedRows {s : ℝ → Fin m → Fin n → Bool}
    (h : IsCrossbarSolution g T (fun t ↦ switchMatrix (s t)) P φ J)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hPB : ∀ k : Fin m, P t (Sum.inr k) = 0) (k : Fin m) :
    -J t (Sum.inr k) = ∑ l : Fin n,
      (if s t k l then (1 : ℝ) else 0) * memductance (g k l) (φ t (l, k)) * P t (Sum.inl l) := by
  rw [isCrossbarSolution_current_eq h ht]
  simp only [crossbarIncidence_mulVec_inr, neg_neg]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [switchMatrix_mulVec, memductanceDiag_mulVec, crossbarIncidence_transpose_mulVec,
    hPB k, sub_zero]
  cases s t k l <;> simp

/-- Row-terminal current formula under grounded rows (`P^B = 0`) with all switches closed
(`S = 1`): `-J_k^B(t) = ∑ l, W_{kl}(φ_{kl}(t)) P_l^A(t)`. -/
theorem isCrossbarSolution_row_current_of_groundedRows_one
    (h : IsCrossbarSolution g T (fun _ ↦ 1) P φ J)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hPB : ∀ k : Fin m, P t (Sum.inr k) = 0) (k : Fin m) :
    -J t (Sum.inr k) = ∑ l : Fin n, memductance (g k l) (φ t (l, k)) * P t (Sum.inl l) := by
  rw [isCrossbarSolution_current_eq h ht]
  simp only [Matrix.one_mulVec, crossbarIncidence_mulVec_inr, neg_neg, memductanceDiag_mulVec,
    crossbarIncidence_transpose_mulVec]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [hPB k]

/-- Column-terminal current formula under grounded columns (`P^A = 0`) with all switches closed
(`S = 1`): `J_l^A(t) = -∑ k, W_{kl}(φ_{kl}(t)) P_k^B(t)`. -/
theorem isCrossbarSolution_col_current_of_groundedCols
    (h : IsCrossbarSolution g T (fun _ ↦ 1) P φ J)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hPA : ∀ l : Fin n, P t (Sum.inl l) = 0) (l : Fin n) :
    J t (Sum.inl l) = -∑ k : Fin m, memductance (g k l) (φ t (l, k)) * P t (Sum.inr k) := by
  rw [isCrossbarSolution_current_eq h ht]
  simp only [Matrix.one_mulVec, crossbarIncidence_mulVec_inl, crossbarIncidence_transpose_mulVec,
    memductanceDiag_mulVec]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [hPA l]

end SolutionLemmas

/-- Every constant flux configuration `φBar` is an equilibrium point of the crossbar array
dynamics under zero terminal potential `P = 0`, with zero terminal current `J = 0`. -/
theorem equilibrium_of_zero_input (g : Fin m → Fin n → ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (φBar : Fin n × Fin m → ℝ) :
    IsCrossbarSolution g T S 0 (fun _ ↦ φBar) 0 := by
  have hzero : (fun u ↦ S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ (0 : ℝ → Fin n ⊕ Fin m → ℝ) u) =
      fun _ ↦ 0 := by ext u lk; simp
  refine ⟨hT, fun t _ ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [hzero]; exact intervalIntegrable_const
  · rw [hzero]; simp
  · simp

/-- Uniqueness of the zero-input equilibrium: any solution on `[0, T]` with `P = 0` maintains
constant flux `φ t = φ 0` and zero current `J t = 0` for all `t ∈ [0, T]`. -/
theorem IsCrossbarSolution.eq_const_of_zero_input {g : Fin m → Fin n → ℝ → ℝ} {T : ℝ}
    {S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    {φ : ℝ → Fin n × Fin m → ℝ} {J : ℝ → Fin n ⊕ Fin m → ℝ}
    (h : IsCrossbarSolution g T S 0 φ J) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    φ t = φ 0 ∧ J t = 0 := by
  have hzero : (fun u ↦ S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ (0 : ℝ → Fin n ⊕ Fin m → ℝ) u) =
      fun _ ↦ 0 := by ext u lk; simp
  exact ⟨by rw [isCrossbarSolution_flux_eq h ht, hzero]; simp,
    by rw [isCrossbarSolution_current_eq h ht]; simp⟩

section FluxDef
variable (S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)
  (P : ℝ → Fin n ⊕ Fin m → ℝ) (φ₀ : Fin n × Fin m → ℝ)

/-- Canonical flux trajectory `φ_{φ₀, P}(t) = φ₀ + ∫ u in 0..t, S(u) Dᵀ P(u)`. -/
noncomputable def crossbarFlux (t : ℝ) : Fin n × Fin m → ℝ :=
  φ₀ + ∫ u in (0 : ℝ)..t, S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u

theorem crossbarFlux_def (t : ℝ) :
    crossbarFlux S P φ₀ t =
      φ₀ + ∫ u in (0 : ℝ)..t, S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u := rfl

@[simp]
theorem crossbarFlux_zero : crossbarFlux S P φ₀ 0 = φ₀ := by simp [crossbarFlux]

end FluxDef

theorem crossbarFlux_apply {S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    {P : ℝ → Fin n ⊕ Fin m → ℝ} {φ₀ : Fin n × Fin m → ℝ} {t : ℝ}
    (hint : IntervalIntegrable (fun u ↦ S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
      MeasureTheory.volume 0 t)
    (lk : Fin n × Fin m) :
    crossbarFlux S P φ₀ t lk =
      φ₀ lk + ∫ u in (0 : ℝ)..t, (S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u) lk := by
  rw [crossbarFlux_def, Pi.add_apply]
  have hproj := ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) lk) hint
  simp only [ContinuousLinearMap.proj_apply] at hproj
  rw [hproj]

theorem crossbarFlux_one_apply {P : ℝ → Fin n ⊕ Fin m → ℝ} {φ₀ : Fin n × Fin m → ℝ} {t : ℝ}
    (hint : IntervalIntegrable (fun u ↦ (crossbarIncidence m n)ᵀ *ᵥ P u)
      MeasureTheory.volume 0 t)
    (l : Fin n) (k : Fin m) :
    crossbarFlux (fun _ ↦ 1) P φ₀ t (l, k) =
      φ₀ (l, k) + ∫ u in (0 : ℝ)..t, P u (Sum.inl l) - P u (Sum.inr k) := by
  have hint' : IntervalIntegrable
      (fun u ↦ (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) *ᵥ
        (crossbarIncidence m n)ᵀ *ᵥ P u) MeasureTheory.volume 0 t := by
    simpa only [Matrix.one_mulVec] using hint
  rw [crossbarFlux_apply hint' (l, k)]; simp

theorem crossbarFlux_switchMatrix_apply {s : ℝ → Fin m → Fin n → Bool}
    {P : ℝ → Fin n ⊕ Fin m → ℝ} {φ₀ : Fin n × Fin m → ℝ} {t : ℝ}
    (hint : IntervalIntegrable (fun u ↦ switchMatrix (s u) *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
      MeasureTheory.volume 0 t)
    (l : Fin n) (k : Fin m) :
    crossbarFlux (fun u ↦ switchMatrix (s u)) P φ₀ t (l, k) =
      φ₀ (l, k) + ∫ u in (0 : ℝ)..t,
        if s u k l then P u (Sum.inl l) - P u (Sum.inr k) else 0 := by
  rw [crossbarFlux_apply hint (l, k)]
  simp

section CurrentDef
variable (g : Fin m → Fin n → ℝ → ℝ)
  (S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)
  (P : ℝ → Fin n ⊕ Fin m → ℝ) (φ₀ : Fin n × Fin m → ℝ)

/-- Canonical terminal current output `J_{φ₀, P}(t) = D S(t) W(φ_{φ₀, P}(t)) S(t) Dᵀ P(t)`. -/
noncomputable def crossbarCurrent (t : ℝ) : Fin n ⊕ Fin m → ℝ :=
  (crossbarIncidence m n) *ᵥ
    (S t *ᵥ (memductanceDiag g (crossbarFlux S P φ₀ t) *ᵥ
      (S t *ᵥ ((crossbarIncidence m n)ᵀ *ᵥ P t))))

theorem crossbarCurrent_def (t : ℝ) :
    crossbarCurrent g S P φ₀ t =
      (crossbarIncidence m n) *ᵥ (S t *ᵥ (memductanceDiag g (crossbarFlux S P φ₀ t) *ᵥ
        (S t *ᵥ ((crossbarIncidence m n)ᵀ *ᵥ P t)))) := rfl

@[simp]
theorem crossbarCurrent_inl (t : ℝ) (l : Fin n) :
    crossbarCurrent g S P φ₀ t (Sum.inl l) = ∑ k : Fin m,
      (S t *ᵥ (memductanceDiag g (crossbarFlux S P φ₀ t) *ᵥ
        (S t *ᵥ ((crossbarIncidence m n)ᵀ *ᵥ P t)))) (l, k) := by simp [crossbarCurrent]

@[simp]
theorem crossbarCurrent_inr (t : ℝ) (k : Fin m) :
    crossbarCurrent g S P φ₀ t (Sum.inr k) = -∑ l : Fin n,
      (S t *ᵥ (memductanceDiag g (crossbarFlux S P φ₀ t) *ᵥ
        (S t *ᵥ ((crossbarIncidence m n)ᵀ *ᵥ P t)))) (l, k) := by simp [crossbarCurrent]

end CurrentDef

/-- Whenever `0 ≤ T` and `t ↦ S(t) Dᵀ P(t)` is interval integrable on `[0, T]`, the canonical
pair `(crossbarFlux S P φ₀, crossbarCurrent g S P φ₀)` solves the crossbar dynamics on `[0, T]`. -/
theorem isCrossbarSolution_crossbarFlux_of_integrable (g : Fin m → Fin n → ℝ → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)
    (P : ℝ → Fin n ⊕ Fin m → ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (hint : IntervalIntegrable (fun u ↦ S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
      MeasureTheory.volume 0 T) :
    IsCrossbarSolution g T S P (crossbarFlux S P φ₀) (crossbarCurrent g S P φ₀) := by
  refine ⟨hT, fun t ht ↦ ⟨⟨?_, ?_⟩, rfl⟩⟩
  · exact hint.mono_set (by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2)
  · rw [crossbarFlux_zero, crossbarFlux_def]

section Uniqueness
variable {g : Fin m → Fin n → ℝ → ℝ} {T : ℝ}
  {S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
  {P : ℝ → Fin n ⊕ Fin m → ℝ} {φ : ℝ → Fin n × Fin m → ℝ}
  {J : ℝ → Fin n ⊕ Fin m → ℝ}

/-- Trajectory uniqueness: any crossbar solution `(φ, J)` on `[0, T]` equals `crossbarFlux`. -/
theorem IsCrossbarSolution.flux_eq_crossbarFlux (h : IsCrossbarSolution g T S P φ J)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : φ t = crossbarFlux S P (φ 0) t :=
  isCrossbarSolution_flux_eq h ht

/-- Output uniqueness: any crossbar solution `(φ, J)` on `[0, T]` equals `crossbarCurrent`. -/
theorem IsCrossbarSolution.current_eq_crossbarCurrent (h : IsCrossbarSolution g T S P φ J)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : J t = crossbarCurrent g S P (φ 0) t := by
  rw [isCrossbarSolution_current_eq h ht, h.flux_eq_crossbarFlux ht, crossbarCurrent_def]

end Uniqueness

end Dynamics

/-! ### 3. Problem statements -/

section ProblemStatements
variable {m n : ℕ}

/-- The set of initial diagonal memductance matrices `W(φ(0))` consistent with fixed switch
matrix `S`, terminal voltages `P`, and currents `J` on `[0, T]`. -/
def consistentMemductances (g : Fin m → Fin n → ℝ → ℝ) (T : ℝ)
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)
    (P J : ℝ → Fin n ⊕ Fin m → ℝ) :
    Set (Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :=
  {W | ∃ φ : ℝ → Fin n × Fin m → ℝ,
    IsCrossbarSolution g T (fun _ ↦ S) P φ J ∧ memductanceDiag g (φ 0) = W}

theorem consistentMemductances_def (g : Fin m → Fin n → ℝ → ℝ) (T : ℝ)
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (P J : ℝ → Fin n ⊕ Fin m → ℝ) :
    consistentMemductances g T S P J = {W | ∃ φ : ℝ → Fin n × Fin m → ℝ,
      IsCrossbarSolution g T (fun _ ↦ S) P φ J ∧ memductanceDiag g (φ 0) = W} := rfl

section ConsistentLemmas
variable {g : Fin m → Fin n → ℝ → ℝ} {T : ℝ}
  {S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ} {P J : ℝ → Fin n ⊕ Fin m → ℝ}

@[simp, grind =]
theorem mem_consistentMemductances_iff {W : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ} :
    W ∈ consistentMemductances g T S P J ↔ ∃ φ : ℝ → Fin n × Fin m → ℝ,
      IsCrossbarSolution g T (fun _ ↦ S) P φ J ∧ memductanceDiag g (φ 0) = W := Iff.rfl

/-- For any `φ₀` and integrable `P`, `memductanceDiag g φ₀` belongs to
`consistentMemductances g T S P (crossbarCurrent g (fun _ ↦ S) P φ₀)`. -/
theorem memductanceDiag_mem_consistentMemductances_of_integrable
    (g : Fin m → Fin n → ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)
    (P : ℝ → Fin n ⊕ Fin m → ℝ) (φ₀ : Fin n × Fin m → ℝ)
    (hint : IntervalIntegrable (fun u ↦ S *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
      MeasureTheory.volume 0 T) :
    memductanceDiag g φ₀ ∈
      consistentMemductances g T S P (crossbarCurrent g (fun _ ↦ S) P φ₀) :=
  ⟨crossbarFlux (fun _ ↦ S) P φ₀,
    isCrossbarSolution_crossbarFlux_of_integrable g hT (fun _ ↦ S) P φ₀ hint,
    by rw [crossbarFlux_zero]⟩

end ConsistentLemmas

/-- With all switches closed (`S = 1`), `(T, P)` solves the reading problem if `T ≥ 0`, `Dᵀ P` is
interval integrable on `[0, T]`, and for every initial flux `φ₀`,
`consistentMemductances g T 1 P (crossbarCurrent g (fun _ ↦ 1) P φ₀)` is a singleton and
`crossbarFlux (fun _ ↦ 1) P φ₀ T = φ₀`. -/
def SolvesReadingProblem (g : Fin m → Fin n → ℝ → ℝ) (T : ℝ)
    (P : ℝ → Fin n ⊕ Fin m → ℝ) : Prop :=
  0 ≤ T ∧
    IntervalIntegrable (fun u ↦ (crossbarIncidence m n)ᵀ *ᵥ P u) MeasureTheory.volume 0 T ∧
    ∀ φ₀ : Fin n × Fin m → ℝ,
      (∃ W, consistentMemductances g T 1 P (crossbarCurrent g (fun _ ↦ 1) P φ₀) = {W}) ∧
        crossbarFlux (fun _ ↦ 1) P φ₀ T = φ₀

theorem solvesReadingProblem_def (g : Fin m → Fin n → ℝ → ℝ) (T : ℝ)
    (P : ℝ → Fin n ⊕ Fin m → ℝ) :
    SolvesReadingProblem g T P ↔ 0 ≤ T ∧
      IntervalIntegrable (fun u ↦ (crossbarIncidence m n)ᵀ *ᵥ P u) MeasureTheory.volume 0 T ∧
      ∀ φ₀ : Fin n × Fin m → ℝ,
        (∃ W, consistentMemductances g T 1 P (crossbarCurrent g (fun _ ↦ 1) P φ₀) = {W}) ∧
          crossbarFlux (fun _ ↦ 1) P φ₀ T = φ₀ := Iff.rfl

section ReadingLemmas
variable {g : Fin m → Fin n → ℝ → ℝ} {T : ℝ} {P : ℝ → Fin n ⊕ Fin m → ℝ}

@[simp, grind =]
theorem solvesReadingProblem_iff :
    SolvesReadingProblem g T P ↔ 0 ≤ T ∧
      IntervalIntegrable (fun u ↦ (crossbarIncidence m n)ᵀ *ᵥ P u) MeasureTheory.volume 0 T ∧
      ∀ φ₀ : Fin n × Fin m → ℝ,
        (∃ W, consistentMemductances g T 1 P (crossbarCurrent g (fun _ ↦ 1) P φ₀) = {W}) ∧
          crossbarFlux (fun _ ↦ 1) P φ₀ T = φ₀ := Iff.rfl

/-- If `(T, P)` solves the reading problem, then the unique consistent memductance matrix for
initial flux `φ₀` is `memductanceDiag g φ₀`. -/
theorem SolvesReadingProblem.consistentMemductances_eq_singleton
    (h : SolvesReadingProblem g T P) (φ₀ : Fin n × Fin m → ℝ) :
    consistentMemductances g T 1 P (crossbarCurrent g (fun _ ↦ 1) P φ₀) =
      {memductanceDiag g φ₀} := by
  have hmem : memductanceDiag g φ₀ ∈
      consistentMemductances g T 1 P (crossbarCurrent g (fun _ ↦ 1) P φ₀) :=
    memductanceDiag_mem_consistentMemductances_of_integrable g h.1 1 P φ₀
      (by simpa only [Matrix.one_mulVec] using h.2.1)
  obtain ⟨W, hW⟩ := (h.2.2 φ₀).1
  rw [hW] at hmem ⊢
  rw [Set.mem_singleton_iff.mp hmem]

end ReadingLemmas

/-- `(T, S, P)` solves the writing problem for target memductances `W_d`, tolerance `ε`, and
initial flux `φ₀` if `T ≥ 0`, `S(t)` is a switch matrix for all `t ∈ [0, T]`, `t ↦ S(t) Dᵀ P(t)`
is interval integrable on `[0, T]`, and every final memductance entry lies within `ε` of
`W_d k l`. -/
def SolvesWritingProblem (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ) (T : ℝ)
    (S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)
    (P : ℝ → Fin n ⊕ Fin m → ℝ) : Prop :=
  0 ≤ T ∧
    (∀ t ∈ Set.Icc 0 T, IsSwitchMatrix (S t)) ∧
    IntervalIntegrable (fun u ↦ S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
      MeasureTheory.volume 0 T ∧
    ∀ (k : Fin m) (l : Fin n),
      |W_d k l - memductanceMat g (crossbarFlux S P φ₀ T) k l| ≤ ε

theorem solvesWritingProblem_def (g : Fin m → Fin n → ℝ → ℝ)
    (W_d : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) (φ₀ : Fin n × Fin m → ℝ) (T : ℝ)
    (S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (P : ℝ → Fin n ⊕ Fin m → ℝ) :
    SolvesWritingProblem g W_d ε φ₀ T S P ↔ 0 ≤ T ∧
      (∀ t ∈ Set.Icc 0 T, IsSwitchMatrix (S t)) ∧
      IntervalIntegrable (fun u ↦ S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
        MeasureTheory.volume 0 T ∧
      ∀ (k : Fin m) (l : Fin n),
        |W_d k l - memductanceMat g (crossbarFlux S P φ₀ T) k l| ≤ ε := Iff.rfl

section WritingLemmas
variable {g : Fin m → Fin n → ℝ → ℝ} {W_d : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ}
  {φ₀ : Fin n × Fin m → ℝ} {T : ℝ}
  {S : ℝ → Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ} {P : ℝ → Fin n ⊕ Fin m → ℝ}

@[simp, grind =]
theorem solvesWritingProblem_iff :
    SolvesWritingProblem g W_d ε φ₀ T S P ↔ 0 ≤ T ∧
      (∀ t ∈ Set.Icc 0 T, IsSwitchMatrix (S t)) ∧
      IntervalIntegrable (fun u ↦ S u *ᵥ (crossbarIncidence m n)ᵀ *ᵥ P u)
        MeasureTheory.volume 0 T ∧
      ∀ (k : Fin m) (l : Fin n),
        |W_d k l - memductanceMat g (crossbarFlux S P φ₀ T) k l| ≤ ε := Iff.rfl

/-- A solution to the writing problem induces a genuine `IsCrossbarSolution` on `[0, T]`. -/
theorem SolvesWritingProblem.isCrossbarSolution (h : SolvesWritingProblem g W_d ε φ₀ T S P) :
    IsCrossbarSolution g T S P (crossbarFlux S P φ₀) (crossbarCurrent g S P φ₀) :=
  isCrossbarSolution_crossbarFlux_of_integrable g h.1 S P φ₀ h.2.2.1

end WritingLemmas

end ProblemStatements

/-! ### 4. Concrete non-degenerate memristor models -/

/-- A concrete charge-flux curve with positive, strictly increasing, globally Lipschitz
memductance `W(φ) = a * (φ + √(φ ^ 2 + 1))` mapping `ℝ` bijectively onto `(0, ∞)`. -/
noncomputable def sqrtAddCharge (a : ℝ) (φ : ℝ) : ℝ :=
  a * ((1 / 2 : ℝ) * φ ^ 2 +
    (1 / 2 : ℝ) * (φ * √(φ ^ 2 + 1) + Real.log (φ + √(φ ^ 2 + 1))))

theorem sqrtAddCharge_def (a φ : ℝ) :
    sqrtAddCharge a φ = a * ((1 / 2 : ℝ) * φ ^ 2 +
      (1 / 2 : ℝ) * (φ * √(φ ^ 2 + 1) + Real.log (φ + √(φ ^ 2 + 1)))) := rfl

private theorem sqrt_sq_add_one_pos (φ : ℝ) : 0 < √(φ ^ 2 + 1) :=
  Real.sqrt_pos.mpr (by positivity)

private theorem abs_lt_sqrt_sq_add_one (φ : ℝ) : |φ| < √(φ ^ 2 + 1) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg φ) (lt_add_one _)

private theorem add_sqrt_sq_add_one_pos (φ : ℝ) : 0 < φ + √(φ ^ 2 + 1) := by
  linarith [abs_lt_sqrt_sq_add_one φ, neg_abs_le φ]

private theorem hasDerivAt_sqrt_sq_add_one (φ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ √(x ^ 2 + 1)) (φ / √(φ ^ 2 + 1)) φ := by
  have hpos : φ ^ 2 + 1 ≠ 0 := by positivity
  have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * φ) φ := by
    simpa using (hasDerivAt_pow 2 φ).add_const (1 : ℝ)
  convert hpoly.sqrt hpos using 1; field_simp

/-- Exact derivative of `sqrtAddCharge a` at any flux `φ : ℝ`. -/
theorem hasDerivAt_sqrtAddCharge (a φ : ℝ) :
    HasDerivAt (sqrtAddCharge a) (a * (φ + √(φ ^ 2 + 1))) φ := by
  have hsq : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) φ φ := by
    convert (hasDerivAt_pow 2 φ).const_mul (1 / 2 : ℝ) using 1; ring
  have hprod : HasDerivAt (fun x : ℝ ↦ x * √(x ^ 2 + 1))
      (1 * √(φ ^ 2 + 1) + φ * (φ / √(φ ^ 2 + 1))) φ :=
    (hasDerivAt_id φ).fun_mul (hasDerivAt_sqrt_sq_add_one φ)
  have harsinh : HasDerivAt (fun x : ℝ ↦ Real.log (x + √(x ^ 2 + 1))) ((√(φ ^ 2 + 1))⁻¹) φ := by
    have heq : (fun x : ℝ ↦ Real.log (x + √(x ^ 2 + 1))) = Real.arsinh := by
      ext x; simp [Real.arsinh, add_comm]
    rw [heq]; simpa [add_comm] using Real.hasDerivAt_arsinh φ
  have hmid : HasDerivAt
      (fun x : ℝ ↦ (1 / 2 : ℝ) * (x * √(x ^ 2 + 1) + Real.log (x + √(x ^ 2 + 1))))
      (√(φ ^ 2 + 1)) φ := by
    convert (hprod.fun_add harsinh).const_mul (1 / 2 : ℝ) using 1
    have hrt : √(φ ^ 2 + 1) ≠ 0 := (sqrt_sq_add_one_pos φ).ne'
    have hsq_rt : √(φ ^ 2 + 1) * √(φ ^ 2 + 1) = φ ^ 2 + 1 := Real.mul_self_sqrt (by positivity)
    field_simp [hrt]; nlinarith [hsq_rt]
  exact (hsq.fun_add hmid).const_mul a

/-- Explicit formula for `memductance (sqrtAddCharge a) φ`. -/
theorem memductance_sqrtAddCharge (a φ : ℝ) :
    memductance (sqrtAddCharge a) φ = a * (φ + √(φ ^ 2 + 1)) :=
  (hasDerivAt_sqrtAddCharge a φ).deriv

/-- At `φ = 0`, `memductance (sqrtAddCharge a) 0 = a`. -/
theorem memductance_sqrtAddCharge_zero (a : ℝ) : memductance (sqrtAddCharge a) 0 = a := by
  rw [memductance_sqrtAddCharge a 0]; norm_num

/-- `sqrtAddCharge a` satisfies `IsFluxMemristor` for every `a > 0`. -/
theorem isFluxMemristor_sqrtAddCharge {a : ℝ} (ha : 0 < a) :
    IsFluxMemristor (sqrtAddCharge a) := by
  refine ⟨?_, ?_⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun φ ↦ (hasDerivAt_sqrtAddCharge a φ).differentiableAt, ?_⟩
    have hderiv_eq : deriv (sqrtAddCharge a) = fun φ ↦ a * (φ + √(φ ^ 2 + 1)) := by
      ext φ; exact (hasDerivAt_sqrtAddCharge a φ).deriv
    rw [hderiv_eq]; fun_prop
  · exact strictMono_of_hasDerivAt_pos (hasDerivAt_sqrtAddCharge a) fun φ ↦
      mul_pos ha (add_sqrt_sq_add_one_pos φ)

/-- `memductance (sqrtAddCharge a)` satisfies `IsLipschitzMemductance` with Lipschitz constant
`2 * a` for every `a > 0`. -/
theorem isLipschitzMemductance_sqrtAddCharge {a : ℝ} (ha : 0 < a) :
    IsLipschitzMemductance (memductance (sqrtAddCharge a)) (2 * a) := by
  have hW_eq : memductance (sqrtAddCharge a) = fun φ ↦ a * (φ + √(φ ^ 2 + 1)) := by
    ext φ; exact memductance_sqrtAddCharge a φ
  rw [hW_eq]
  have hderiv : ∀ φ : ℝ,
      HasDerivAt (fun x : ℝ ↦ a * (x + √(x ^ 2 + 1))) (a * (1 + φ / √(φ ^ 2 + 1))) φ :=
    fun φ ↦ ((hasDerivAt_id φ).fun_add (hasDerivAt_sqrt_sq_add_one φ)).const_mul a
  have hratio_bd : ∀ φ : ℝ, |φ / √(φ ^ 2 + 1)| < 1 := fun φ ↦ by
    rw [abs_div, abs_of_pos (sqrt_sq_add_one_pos φ), div_lt_one (sqrt_sq_add_one_pos φ)]
    exact abs_lt_sqrt_sq_add_one φ
  have hmono : StrictMono (fun x : ℝ ↦ a * (x + √(x ^ 2 + 1))) :=
    strictMono_of_hasDerivAt_pos hderiv fun φ ↦
      mul_pos ha (by linarith [(abs_lt.mp (hratio_bd φ)).1])
  refine ⟨by positivity, hmono, fun φ φ' ↦ ?_⟩
  have hdiff : Differentiable ℝ (fun x : ℝ ↦ a * (x + √(x ^ 2 + 1))) :=
    fun x ↦ (hderiv x).differentiableAt
  have hderiv_le : ∀ x : ℝ, deriv (fun x : ℝ ↦ a * (x + √(x ^ 2 + 1))) x ≤ 2 * a := fun x ↦ by
    rw [(hderiv x).deriv]; nlinarith [(abs_lt.mp (hratio_bd x)).2]
  have hle : ∀ x y : ℝ, x ≤ y →
      |a * (x + √(x ^ 2 + 1)) - a * (y + √(y ^ 2 + 1))| ≤ 2 * a * |x - y| :=
    fun x y hxy ↦ by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hxy)),
        abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact image_sub_le_mul_sub_of_deriv_le hdiff hderiv_le hxy
  rcases le_total φ φ' with h | h
  · exact hle φ φ' h
  · rw [abs_sub_comm, abs_sub_comm φ φ']; exact hle φ' φ h

/-- Any entrywise-positive matrix `A` gives an `IsCrossbarMemristorArray` via `sqrtAddCharge`
for any `β > 0` dominating `2 * A k l`. -/
theorem isCrossbarMemristorArray_sqrtAddCharge_of_bound {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {β : ℝ} (hA : ∀ k l, 0 < A k l)
    (hβ_pos : 0 < β) (hβ : ∀ k l, 2 * A k l ≤ β) :
    IsCrossbarMemristorArray (fun k l ↦ sqrtAddCharge (A k l)) β := by
  refine ⟨hβ_pos, fun k l ↦ ⟨isFluxMemristor_sqrtAddCharge (hA k l), ?_⟩⟩
  have hL := isLipschitzMemductance_sqrtAddCharge (hA k l)
  exact ⟨hβ_pos, hL.strictMono, fun φ φ' ↦
    (hL.lipschitz_bound φ φ').trans (mul_le_mul_of_nonneg_right (hβ k l) (abs_nonneg _))⟩

/-- Concrete crossbar memristor array built from any entrywise-positive matrix `A` using
`sqrtAddCharge (A k l)` with uniform Lipschitz constant `2 * (∑ k, ∑ l, A k l) + 1`. -/
theorem sqrtAdd_isCrossbarMemristorArray {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ k l, 0 < A k l) :
    IsCrossbarMemristorArray (fun k l ↦ sqrtAddCharge (A k l))
      (2 * (∑ k : Fin m, ∑ l : Fin n, A k l) + 1) := by
  have hsum_nonneg : 0 ≤ ∑ k : Fin m, ∑ l : Fin n, A k l :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ (hA k l).le
  refine isCrossbarMemristorArray_sqrtAddCharge_of_bound A hA (by linarith) fun k l ↦ ?_
  have h1 : A k l ≤ ∑ l' : Fin n, A k l' :=
    Finset.single_le_sum (fun l' _ ↦ (hA k l').le) (Finset.mem_univ l)
  have h2 : ∑ l' : Fin n, A k l' ≤ ∑ k' : Fin m, ∑ l' : Fin n, A k' l' :=
    Finset.single_le_sum (fun k' _ ↦ Finset.sum_nonneg fun l' _ ↦ (hA k' l').le)
      (Finset.mem_univ k)
  linarith

/-- Surjectivity of `memductance (sqrtAddCharge a)` onto `(0, ∞)` for any `a > 0`. -/
theorem exists_memductance_sqrtAddCharge_eq {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    ∃ φ : ℝ, memductance (sqrtAddCharge a) φ = y := by
  refine ⟨Real.sinh (Real.log (y / a)), ?_⟩
  rw [memductance_sqrtAddCharge]
  have harg : Real.sinh (Real.log (y / a)) + √(Real.sinh (Real.log (y / a)) ^ 2 + 1) = y / a := by
    calc
      Real.sinh (Real.log (y / a)) + √(Real.sinh (Real.log (y / a)) ^ 2 + 1)
          = Real.sinh (Real.log (y / a)) + √(1 + Real.sinh (Real.log (y / a)) ^ 2) := by
            rw [add_comm (Real.sinh _ ^ 2) 1]
      _ = Real.exp (Real.arsinh (Real.sinh (Real.log (y / a)))) := (Real.exp_arsinh _).symm
      _ = Real.exp (Real.log (y / a)) := by rw [Real.arsinh_sinh]
      _ = y / a := Real.exp_log (div_pos hy ha)
  rw [harg, mul_div_cancel₀ y ha.ne']

/-- Every entrywise-positive matrix `W_d` is realized as `memductanceMat` of a `sqrtAddCharge`
array for suitable fluxes. -/
theorem exists_memductanceMat_sqrtAddCharge_eq {m n : ℕ}
    (A W_d : Matrix (Fin m) (Fin n) ℝ) (hA : ∀ k l, 0 < A k l) (hW : ∀ k l, 0 < W_d k l) :
    ∃ φ : Fin n × Fin m → ℝ, memductanceMat (fun k l ↦ sqrtAddCharge (A k l)) φ = W_d := by
  classical
  refine ⟨fun lk ↦ (exists_memductance_sqrtAddCharge_eq (hA lk.2 lk.1) (hW lk.2 lk.1)).choose, ?_⟩
  ext k l
  exact (exists_memductance_sqrtAddCharge_eq (hA k l) (hW k l)).choose_spec

end Papers.arxiv_2409_15136
