module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Young-San Lin, Maoyuan
   Song, "A Simple Learning-Augmented Algorithm for Online Packing with Concave Objectives",
   arXiv:2406.03574 (v1), https://arxiv.org/abs/2406.03574. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2406_03574.Switching
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Online Packing Linear Programming and Causal Buchbinder–Naor Algorithm

This module formalizes Equation (2) and Theorem 4 (`thm:BN09`, `arXiv_applications.tex:5–22`) from
Grigorescu, Lin, and Song (`arXiv:2406.03574v1`) under standard Lean axioms. The single-constraint
impossibility lower bound (`arXiv_applications.tex:23`), Corollary 5 (`cor:packing-lp`), and
time-varying condition-number switching (`arXiv_applications.tex:25–31`) follow in
`PackingLPBounds.lean`.

## Main declarations

* `Papers.«arxiv-2406.03574».IsPackingLPDualFeasible`,
  `Papers.«arxiv-2406.03574».packingLP_weak_duality`,
  `Papers.«arxiv-2406.03574».packingLP_opt_le_dual`: packing LP weak duality via
  `LinearProgramming.ineq_weak_duality`.
* `Papers.«arxiv-2406.03574».rowMax`, `Papers.«arxiv-2406.03574».rowMinPos`,
  `Papers.«arxiv-2406.03574».rowKappa`, `Papers.«arxiv-2406.03574».matrixKappa`, and
  `Papers.«arxiv-2406.03574».prefixMatrixKappa`: global and prefix condition numbers.
* `Papers.«arxiv-2406.03574».bnPackingSol`,
  `Papers.«arxiv-2406.03574».bnPackingSol_isHorizonCausalOnlineAlg`,
  `Papers.«arxiv-2406.03574».bnPackingSol_row_load_le`,
  `Papers.«arxiv-2406.03574».bnPackingSol_competitive`, `Papers.«arxiv-2406.03574».thm_BN09`:
  causal Buchbinder–Naor primal-dual online packing LP algorithm using streaming row maxima.
-/

public section

namespace Papers.arxiv_2406_03574

open Matrix Finset

variable {m n : ℕ}

/-! ### Weak LP Duality via `LinearProgramming.ineq_weak_duality` -/

/-- Dual feasibility for `max {1^T x : x >= 0, A x <= b}`, defined via
`LinearProgramming.IsIneqPrimalFeasible A^T (fun _ => 1) y`. -/
def IsPackingLPDualFeasible (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) : Prop :=
  LinearProgramming.IsIneqPrimalFeasible Aᵀ (fun _ => 1) y

theorem isPackingLPDualFeasible_def (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    IsPackingLPDualFeasible A y ↔ LinearProgramming.IsIneqPrimalFeasible Aᵀ (fun _ => 1) y :=
  Iff.rfl

@[simp, grind =]
theorem isPackingLPDualFeasible_iff (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    IsPackingLPDualFeasible A y ↔
      (∀ i : Fin m, 0 ≤ y i) ∧ ∀ j : Fin n, 1 ≤ ∑ i : Fin m, A i j * y i := by
  rw [IsPackingLPDualFeasible, LinearProgramming.isIneqPrimalFeasible_iff]
  constructor
  · rintro ⟨hA, hy⟩
    refine ⟨hy, fun j => ?_⟩
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hA j
  · rintro ⟨hy, hA⟩
    refine ⟨fun j => ?_, hy⟩
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hA j

theorem IsPackingLPDualFeasible.nonneg {A : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ}
    (hy : IsPackingLPDualFeasible A y) (i : Fin m) : 0 ≤ y i :=
  (isPackingLPDualFeasible_iff A y).mp hy |>.1 i

theorem IsPackingLPDualFeasible.one_le_sum {A : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ}
    (hy : IsPackingLPDualFeasible A y) (j : Fin n) : 1 ≤ ∑ i : Fin m, A i j * y i :=
  (isPackingLPDualFeasible_iff A y).mp hy |>.2 j

theorem IsPackingLPDualFeasible.mk' {A : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hA : ∀ j, 1 ≤ ∑ i, A i j * y i) : IsPackingLPDualFeasible A y :=
  (isPackingLPDualFeasible_iff A y).mpr ⟨hy, hA⟩

/-- Weak LP duality for packing LPs, derived directly from `LinearProgramming.ineq_weak_duality`
applied to `(Aᵀ, fun _ => 1, b, y, x)`. -/
theorem packingLP_weak_duality {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i)
    {x : Fin n → ℝ} (hx : (packingLPProblem A b hA hb).IsFeasible x)
    {y : Fin m → ℝ} (hy : IsPackingLPDualFeasible A y) :
    linearPackingObj n x ≤ ∑ i : Fin m, b i * y i := by
  have hx_dual : LinearProgramming.IsIneqDualFeasible Aᵀ b x := by
    rw [LinearProgramming.isIneqDualFeasible_iff]
    refine ⟨fun i => ?_, fun j => hx.nonneg j⟩
    have hmx := hx.mulVec_apply_le i
    rw [packingLPProblem_A, packingLPProblem_b] at hmx
    simpa [Matrix.transpose_transpose] using hmx
  have hweak := LinearProgramming.ineq_weak_duality hy hx_dual
  simpa [dotProduct, linearPackingObj_apply] using hweak

/-- Offline packing LP optimum is bounded above by any dual-feasible objective `∑ i, b i * y i`. -/
theorem packingLP_opt_le_dual {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i)
    {y : Fin m → ℝ} (hy : IsPackingLPDualFeasible A y) :
    (packingLPProblem A b hA hb).opt ≤ ∑ i : Fin m, b i * y i :=
  (packingLPProblem A b hA hb).opt_le fun _ hx => by
    rw [packingLPProblem_f_apply]
    exact packingLP_weak_duality hA hb hx hy

/-! ### Global and Prefix Row Condition Numbers -/

/-- Column indices in row `i` where `A i j > 0`. -/
noncomputable def posCols (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : Finset (Fin n) :=
  univ.filter fun j => 0 < A i j

@[simp, grind =]
theorem mem_posCols_iff (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    j ∈ posCols A i ↔ 0 < A i j := by
  simp [posCols]

/-- Row maximum `a_i(max) = max_j A_{ij}` (`0` if row `i` has no positive entries). -/
noncomputable def rowMax (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  if h : (posCols A i).Nonempty then (posCols A i).sup' h (fun j => A i j) else 0

/-- Row minimum positive entry `a_i(min) = min {A_{ij} : A_{ij} > 0}` (`0` if none). -/
noncomputable def rowMinPos (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  if h : (posCols A i).Nonempty then (posCols A i).inf' h (fun j => A i j) else 0

/-- Row condition number `κ_i = a_i(max) / a_i(min)` (`1` if row `i` has no positive entry). -/
noncomputable def rowKappa (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  if (posCols A i).Nonempty then rowMax A i / rowMinPos A i else 1

/-- Matrix condition number `κ = max_i κ_i` (`1` if `m = 0`). -/
noncomputable def matrixKappa (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if h : (univ : Finset (Fin m)).Nonempty then univ.sup' h (rowKappa A) else 1

theorem le_rowMax_of_pos {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {j : Fin n}
    (hij : 0 < A i j) : A i j ≤ rowMax A i := by
  have hj : j ∈ posCols A i := (mem_posCols_iff A i j).mpr hij
  have hne : (posCols A i).Nonempty := ⟨j, hj⟩
  simp only [rowMax, hne, ↓reduceDIte]
  exact le_sup' (fun k => A i k) hj

theorem rowMax_pos_of_pos {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {j : Fin n}
    (hij : 0 < A i j) : 0 < rowMax A i :=
  hij.trans_le (le_rowMax_of_pos hij)

theorem rowMax_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : 0 ≤ rowMax A i := by
  by_cases hne : (posCols A i).Nonempty
  · obtain ⟨j, hj⟩ := hne
    exact le_of_lt (rowMax_pos_of_pos ((mem_posCols_iff A i j).mp hj))
  · simp [rowMax, hne]

theorem le_rowMax {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (i : Fin m) (j : Fin n) : A i j ≤ rowMax A i := by
  by_cases hij : 0 < A i j
  · exact le_rowMax_of_pos hij
  · rw [le_antisymm (not_lt.mp hij) (hA i j)]
    exact rowMax_nonneg A i

theorem rowMinPos_pos_of_pos {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {j : Fin n}
    (hij : 0 < A i j) : 0 < rowMinPos A i := by
  have hj : j ∈ posCols A i := (mem_posCols_iff A i j).mpr hij
  have hne : (posCols A i).Nonempty := ⟨j, hj⟩
  simp only [rowMinPos, hne, ↓reduceDIte, lt_inf'_iff]
  intro k hk
  exact (mem_posCols_iff A i k).mp hk

theorem rowMinPos_le_of_pos {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {j : Fin n}
    (hij : 0 < A i j) : rowMinPos A i ≤ A i j := by
  have hj : j ∈ posCols A i := (mem_posCols_iff A i j).mpr hij
  have hne : (posCols A i).Nonempty := ⟨j, hj⟩
  simp only [rowMinPos, hne, ↓reduceDIte]
  exact inf'_le (fun k => A i k) hj

theorem rowMinPos_le_rowMax (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowMinPos A i ≤ rowMax A i := by
  by_cases hne : (posCols A i).Nonempty
  · obtain ⟨j, hj⟩ := hne
    have hij : 0 < A i j := (mem_posCols_iff A i j).mp hj
    exact (rowMinPos_le_of_pos hij).trans (le_rowMax_of_pos hij)
  · simp [rowMinPos, rowMax, hne]

theorem one_le_rowKappa (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : 1 ≤ rowKappa A i := by
  by_cases hne : (posCols A i).Nonempty
  · simp only [rowKappa, hne, ↓reduceIte]
    obtain ⟨j, hj⟩ := hne
    have hij : 0 < A i j := (mem_posCols_iff A i j).mp hj
    exact (one_le_div (rowMinPos_pos_of_pos hij)).mpr (rowMinPos_le_rowMax A i)
  · simp [rowKappa, hne]

theorem div_le_rowKappa_of_pos {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {j : Fin n}
    (hij : 0 < A i j) : rowMax A i / A i j ≤ rowKappa A i := by
  have hj : j ∈ posCols A i := (mem_posCols_iff A i j).mpr hij
  have hne : (posCols A i).Nonempty := ⟨j, hj⟩
  simp only [rowKappa, hne, ↓reduceIte]
  exact div_le_div_of_nonneg_left (rowMax_nonneg A i)
    (rowMinPos_pos_of_pos hij) (rowMinPos_le_of_pos hij)

theorem rowKappa_le_matrixKappa (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowKappa A i ≤ matrixKappa A := by
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨i, mem_univ i⟩
  simp only [matrixKappa, hne, ↓reduceDIte]
  exact le_sup' (rowKappa A) (mem_univ i)

theorem one_le_matrixKappa (A : Matrix (Fin m) (Fin n) ℝ) : 1 ≤ matrixKappa A := by
  by_cases hne : (univ : Finset (Fin m)).Nonempty
  · obtain ⟨i, _⟩ := hne
    exact (one_le_rowKappa A i).trans (rowKappa_le_matrixKappa A i)
  · simp [matrixKappa, hne]

theorem rowMax_le_of_forall_le {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ j, 0 < A i j → A i j ≤ u) : rowMax A i ≤ u := by
  by_cases hne : (posCols A i).Nonempty
  · simp only [rowMax, hne, ↓reduceDIte]
    exact Finset.sup'_le _ _ fun j hj => h j ((mem_posCols_iff A i j).mp hj)
  · simp [rowMax, hne, hu]

theorem le_rowMinPos_of_forall_pos {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {l : ℝ}
    (hne : ∃ j, 0 < A i j) (h : ∀ j, 0 < A i j → l ≤ A i j) : l ≤ rowMinPos A i := by
  obtain ⟨j, hj⟩ := hne
  have hne' : (posCols A i).Nonempty := ⟨j, (mem_posCols_iff A i j).mpr hj⟩
  simp only [rowMinPos, hne', ↓reduceDIte, le_inf'_iff]
  exact fun k hk => h k ((mem_posCols_iff A i k).mp hk)

theorem rowKappa_eq_div_of_pos {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {j : Fin n}
    (hij : 0 < A i j) : rowKappa A i = rowMax A i / rowMinPos A i := by
  have hne : (posCols A i).Nonempty := ⟨j, (mem_posCols_iff A i j).mpr hij⟩
  simp [rowKappa, hne]

theorem matrixKappa_le_of_forall_le {A : Matrix (Fin m) (Fin n) ℝ} {u : ℝ}
    (hu : 1 ≤ u) (h : ∀ i, rowKappa A i ≤ u) : matrixKappa A ≤ u := by
  by_cases hne : (univ : Finset (Fin m)).Nonempty
  · simp only [matrixKappa, hne, ↓reduceDIte]
    exact Finset.sup'_le _ _ fun i _ => h i
  · simp [matrixKappa, hne, hu]

/-- Positive column indices in row `i` among rounds `0, ..., r`. -/
noncomputable def posPrefixCols (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (r : ℕ) :
    Finset (Fin n) :=
  univ.filter fun j => j.val ≤ r ∧ 0 < A i j

@[simp, grind =]
theorem mem_posPrefixCols_iff (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (r : ℕ) (j : Fin n) :
    j ∈ posPrefixCols A i r ↔ j.val ≤ r ∧ 0 < A i j := by
  simp [posPrefixCols]

/-- Prefix row maximum over columns `0, ..., r`. -/
noncomputable def prefixRowMax (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (r : ℕ) : ℝ :=
  if h : (posPrefixCols A i r).Nonempty then (posPrefixCols A i r).sup' h (fun j => A i j) else 0

/-- Prefix minimum positive entry over columns `0, ..., r`. -/
noncomputable def prefixRowMinPos (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (r : ℕ) : ℝ :=
  if h : (posPrefixCols A i r).Nonempty then (posPrefixCols A i r).inf' h (fun j => A i j) else 0

/-- Prefix row condition number `κ_i^{(r)}` over columns `0, ..., r`. -/
noncomputable def prefixRowKappa (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (r : ℕ) : ℝ :=
  if (posPrefixCols A i r).Nonempty then prefixRowMax A i r / prefixRowMinPos A i r else 1

/-- Prefix matrix condition number `κ^{(r)}` over columns `0, ..., r`. -/
noncomputable def prefixMatrixKappa (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) : ℝ :=
  if h : (univ : Finset (Fin m)).Nonempty then
    univ.sup' h (fun i => prefixRowKappa A i r)
  else 1

theorem posPrefixCols_subset_posCols (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (r : ℕ) :
    posPrefixCols A i r ⊆ posCols A i := fun _ hj =>
  (mem_posCols_iff A i _).mpr ((mem_posPrefixCols_iff A i r _).mp hj).2

theorem posPrefixCols_mono (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : posPrefixCols A i r₁ ⊆ posPrefixCols A i r₂ := fun _ hj =>
  let h := (mem_posPrefixCols_iff A i r₁ _).mp hj
  (mem_posPrefixCols_iff A i r₂ _).mpr ⟨h.1.trans hr, h.2⟩

theorem prefixRowMax_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (r : ℕ) :
    0 ≤ prefixRowMax A i r := by
  by_cases hne : (posPrefixCols A i r).Nonempty
  · have ⟨j, hj⟩ := hne
    have hpos : 0 < A i j := ((mem_posPrefixCols_iff A i r j).mp hj).2
    simp only [prefixRowMax, hne, ↓reduceDIte]
    exact le_of_lt (hpos.trans_le (le_sup' (fun k => A i k) hj))
  · simp [prefixRowMax, hne]

theorem prefixRowMax_le_rowMax (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (r : ℕ) :
    prefixRowMax A i r ≤ rowMax A i := by
  by_cases hne : (posPrefixCols A i r).Nonempty
  · simp only [prefixRowMax, hne, ↓reduceDIte]
    refine sup'_le hne _ fun j hj => le_rowMax_of_pos ((mem_posPrefixCols_iff A i r j).mp hj).2
  · simp [prefixRowMax, hne, rowMax_nonneg]

theorem prefixRowMinPos_pos_of_nonempty {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin m} {r : ℕ}
    (hne : (posPrefixCols A i r).Nonempty) : 0 < prefixRowMinPos A i r := by
  simp only [prefixRowMinPos, hne, ↓reduceDIte, lt_inf'_iff]
  intro j hj
  exact ((mem_posPrefixCols_iff A i r j).mp hj).2

theorem prefixRowKappa_mono (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    Monotone (prefixRowKappa A i) := by
  intro r₁ r₂ hr
  by_cases hne₁ : (posPrefixCols A i r₁).Nonempty
  · have hsub := posPrefixCols_mono A i hr
    have hne₂ : (posPrefixCols A i r₂).Nonempty := hne₁.mono hsub
    simp only [prefixRowKappa, hne₁, hne₂, ↓reduceIte]
    have hmax : prefixRowMax A i r₁ ≤ prefixRowMax A i r₂ := by
      simp only [prefixRowMax, hne₁, hne₂, ↓reduceDIte]
      exact sup'_mono (fun j => A i j) hsub hne₁
    have hmin : prefixRowMinPos A i r₂ ≤ prefixRowMinPos A i r₁ := by
      simp only [prefixRowMinPos, hne₁, hne₂, ↓reduceDIte]
      exact inf'_mono (fun j => A i j) hsub hne₁
    exact div_le_div₀ (prefixRowMax_nonneg A i r₂) hmax
      (prefixRowMinPos_pos_of_nonempty hne₂) hmin
  · simp only [prefixRowKappa, hne₁, ↓reduceIte]
    by_cases hne₂ : (posPrefixCols A i r₂).Nonempty
    · simp only [hne₂, ↓reduceIte]
      have ⟨j, hj⟩ := hne₂
      have hmin_le : prefixRowMinPos A i r₂ ≤ prefixRowMax A i r₂ := by
        simp only [prefixRowMinPos, prefixRowMax, hne₂, ↓reduceDIte]
        exact (inf'_le (fun k => A i k) hj).trans (le_sup' (fun k => A i k) hj)
      exact (one_le_div (prefixRowMinPos_pos_of_nonempty hne₂)).mpr hmin_le
    · simp [hne₂]

theorem prefixRowKappa_le_rowKappa (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (r : ℕ) :
    prefixRowKappa A i r ≤ rowKappa A i := by
  by_cases hne : (posPrefixCols A i r).Nonempty
  · have hsub := posPrefixCols_subset_posCols A i r
    have hne_all : (posCols A i).Nonempty := hne.mono hsub
    simp only [prefixRowKappa, rowKappa, hne, hne_all, ↓reduceIte]
    have hmin_pos : 0 < rowMinPos A i := by
      have ⟨j, hj⟩ := hne_all
      exact rowMinPos_pos_of_pos ((mem_posCols_iff A i j).mp hj)
    have hmin_le : rowMinPos A i ≤ prefixRowMinPos A i r := by
      simp only [prefixRowMinPos, hne, ↓reduceDIte]
      exact le_inf' hne _ fun j hj =>
        rowMinPos_le_of_pos ((mem_posPrefixCols_iff A i r j).mp hj).2
    exact div_le_div₀ (rowMax_nonneg A i) (prefixRowMax_le_rowMax A i r) hmin_pos hmin_le
  · simp [prefixRowKappa, hne, one_le_rowKappa]

theorem prefixMatrixKappa_mono (A : Matrix (Fin m) (Fin n) ℝ) :
    Monotone (prefixMatrixKappa A) := by
  intro r₁ r₂ hr
  by_cases hne : (univ : Finset (Fin m)).Nonempty
  · simp only [prefixMatrixKappa, hne, ↓reduceDIte]
    exact sup'_le hne _ fun i _ =>
      (prefixRowKappa_mono A i hr).trans (le_sup' (fun i' => prefixRowKappa A i' r₂) (mem_univ i))
  · simp [prefixMatrixKappa, hne]

theorem one_le_prefixMatrixKappa (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    1 ≤ prefixMatrixKappa A r := by
  by_cases hne : (univ : Finset (Fin m)).Nonempty
  · have ⟨i, _⟩ := hne
    have h1 : 1 ≤ prefixRowKappa A i r := by
      by_cases hp : (posPrefixCols A i r).Nonempty
      · simp only [prefixRowKappa, hp, ↓reduceIte]
        have ⟨j, hj⟩ := hp
        have hle : prefixRowMinPos A i r ≤ prefixRowMax A i r := by
          simp only [prefixRowMinPos, prefixRowMax, hp, ↓reduceDIte]
          exact (inf'_le (fun k => A i k) hj).trans (le_sup' (fun k => A i k) hj)
        exact (one_le_div (prefixRowMinPos_pos_of_nonempty hp)).mpr hle
      · simp [prefixRowKappa, hp]
    simp only [prefixMatrixKappa, hne, ↓reduceDIte]
    exact h1.trans (le_sup' (fun i' => prefixRowKappa A i' r) (mem_univ i))
  · simp [prefixMatrixKappa, hne]

theorem prefixMatrixKappa_le_matrixKappa (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    prefixMatrixKappa A r ≤ matrixKappa A := by
  by_cases hne : (univ : Finset (Fin m)).Nonempty
  · simp only [prefixMatrixKappa, matrixKappa, hne, ↓reduceDIte]
    exact sup'_le hne _ fun i _ =>
      (prefixRowKappa_le_rowKappa A i r).trans (le_sup' (rowKappa A) (mem_univ i))
  · simp [prefixMatrixKappa, matrixKappa, hne]

theorem prefixMatrixKappa_horizon_eq_of_prefix_eq {n₁ n₂ : ℕ}
    {A₁ : Matrix (Fin m) (Fin n₁) ℝ} {A₂ : Matrix (Fin m) (Fin n₂) ℝ}
    {r : ℕ} (hr₁ : r < n₁) (hr₂ : r < n₂) (hA : MatrixPrefixEq A₁ A₂ r) :
    prefixMatrixKappa A₁ r = prefixMatrixKappa A₂ r := by
  classical
  have hrow : ∀ i : Fin m, prefixRowKappa A₁ i r = prefixRowKappa A₂ i r := by
    intro i
    let e : (posPrefixCols A₁ i r) → (posPrefixCols A₂ i r) := fun j =>
      ⟨⟨j.1.val, Nat.lt_of_le_of_lt ((mem_posPrefixCols_iff _ _ _ _).mp j.2).1 hr₂⟩, by
        have hj := (mem_posPrefixCols_iff _ _ _ _).mp j.2
        have hEq := hA.apply i j.1.val j.1.isLt (Nat.lt_of_le_of_lt hj.1 hr₂) hj.1
        have hmk : (⟨j.1.val, j.1.isLt⟩ : Fin n₁) = j.1 := Fin.ext rfl
        rw [hmk] at hEq
        exact (mem_posPrefixCols_iff _ _ _ _).mpr ⟨hj.1, hEq ▸ hj.2⟩⟩
    have hiff : (posPrefixCols A₁ i r).Nonempty ↔ (posPrefixCols A₂ i r).Nonempty := by
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨(e ⟨j, hj⟩).1, (e ⟨j, hj⟩).2⟩
      · rintro ⟨j, hj⟩
        have hj' := (mem_posPrefixCols_iff _ _ _ _).mp hj
        have hlt₁ : j.val < n₁ := Nat.lt_of_le_of_lt hj'.1 hr₁
        have hEq := hA.apply i j.val hlt₁ j.isLt hj'.1
        have hmk : (⟨j.val, j.isLt⟩ : Fin n₂) = j := Fin.ext rfl
        rw [hmk] at hEq
        exact ⟨⟨j.val, hlt₁⟩, (mem_posPrefixCols_iff _ _ _ _).mpr ⟨hj'.1, hEq.symm ▸ hj'.2⟩⟩
    by_cases h1 : (posPrefixCols A₁ i r).Nonempty
    · have h2 : (posPrefixCols A₂ i r).Nonempty := hiff.mp h1
      have hmax : prefixRowMax A₁ i r = prefixRowMax A₂ i r := by
        simp only [prefixRowMax, h1, h2, ↓reduceDIte]
        refine le_antisymm (sup'_le h1 _ fun j hj => ?_) (sup'_le h2 _ fun j hj => ?_)
        · have hj' := (mem_posPrefixCols_iff _ _ _ _).mp hj
          have hlt₂ : j.val < n₂ := Nat.lt_of_le_of_lt hj'.1 hr₂
          have hEq := hA.apply i j.val j.isLt hlt₂ hj'.1
          have hmk : (⟨j.val, j.isLt⟩ : Fin n₁) = j := Fin.ext rfl
          rw [hmk] at hEq
          rw [hEq]
          exact le_sup' (fun k => A₂ i k)
            ((mem_posPrefixCols_iff _ _ _ _).mpr ⟨hj'.1, hEq ▸ hj'.2⟩)
        · have hj' := (mem_posPrefixCols_iff _ _ _ _).mp hj
          have hlt₁ : j.val < n₁ := Nat.lt_of_le_of_lt hj'.1 hr₁
          have hEq := hA.apply i j.val hlt₁ j.isLt hj'.1
          have hmk : (⟨j.val, j.isLt⟩ : Fin n₂) = j := Fin.ext rfl
          rw [hmk] at hEq
          rw [← hEq]
          exact le_sup' (fun k => A₁ i k)
            ((mem_posPrefixCols_iff _ _ _ _).mpr ⟨hj'.1, hEq.symm ▸ hj'.2⟩)
      have hmin : prefixRowMinPos A₁ i r = prefixRowMinPos A₂ i r := by
        simp only [prefixRowMinPos, h1, h2, ↓reduceDIte]
        refine le_antisymm (le_inf' h2 _ fun j hj => ?_) (le_inf' h1 _ fun j hj => ?_)
        · have hj' := (mem_posPrefixCols_iff _ _ _ _).mp hj
          have hlt₁ : j.val < n₁ := Nat.lt_of_le_of_lt hj'.1 hr₁
          have hEq := hA.apply i j.val hlt₁ j.isLt hj'.1
          have hmk : (⟨j.val, j.isLt⟩ : Fin n₂) = j := Fin.ext rfl
          rw [hmk] at hEq
          rw [← hEq]
          exact inf'_le (fun k => A₁ i k)
            ((mem_posPrefixCols_iff _ _ _ _).mpr ⟨hj'.1, hEq.symm ▸ hj'.2⟩)
        · have hj' := (mem_posPrefixCols_iff _ _ _ _).mp hj
          have hlt₂ : j.val < n₂ := Nat.lt_of_le_of_lt hj'.1 hr₂
          have hEq := hA.apply i j.val j.isLt hlt₂ hj'.1
          have hmk : (⟨j.val, j.isLt⟩ : Fin n₁) = j := Fin.ext rfl
          rw [hmk] at hEq
          rw [hEq]
          exact inf'_le (fun k => A₂ i k)
            ((mem_posPrefixCols_iff _ _ _ _).mpr ⟨hj'.1, hEq ▸ hj'.2⟩)
      simp only [prefixRowKappa, h1, h2, ↓reduceIte, hmax, hmin]
    · have h2 : ¬ (posPrefixCols A₂ i r).Nonempty := fun h => h1 (hiff.mpr h)
      simp [prefixRowKappa, h1, h2]
  unfold prefixMatrixKappa
  split_ifs with hne
  · exact congrArg (univ.sup' hne) (funext hrow)
  · rfl

/-! ### Causal Buchbinder–Naor Primal-Dual Online Packing Algorithm (`thm:BN09`) -/

/-- Causal exponential dual weight update for a single constraint when a new entry `a ≥ 0`
arrives: updating the running prefix row maximum `MNew = max MOld a`,
`yNew = yOld * exp (B * a * t / (2 * b)) + (exp (B * a * t / (2 * b)) - 1) / (m * MNew)`. -/
noncomputable def bnDualStep (m : ℕ) (yOld MOld a b B t : ℝ) : ℝ :=
  let MNew := max MOld a
  if 0 < MNew then
    yOld * Real.exp (B * a * t / (2 * b)) +
      (Real.exp (B * a * t / (2 * b)) - 1) / ((m : ℝ) * MNew)
  else 0

@[simp]
theorem bnDualStep_zero_t (m : ℕ) (yOld MOld a b B : ℝ) (hM : 0 < max MOld a) :
    bnDualStep m yOld MOld a b B 0 = yOld := by
  simp [bnDualStep, hM]

private theorem nat_cast_m_pos_of_fin (i : Fin m) : 0 < (m : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')

private theorem bnDualStep_nonneg {yOld MOld a b B t : ℝ} (hm : 0 < (m : ℝ))
    (hy : 0 ≤ yOld) (ha : 0 ≤ a) (hb : 0 < b) (hB : 0 < B) (ht : 0 ≤ t) :
    0 ≤ bnDualStep m yOld MOld a b B t := by
  dsimp only [bnDualStep]
  split_ifs with hM
  · have harg : 0 ≤ B * a * t / (2 * b) := by positivity
    have hexp : 0 ≤ Real.exp (B * a * t / (2 * b)) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp harg)
    exact add_nonneg (mul_nonneg hy (le_of_lt (Real.exp_pos _)))
      (div_nonneg hexp (mul_nonneg (le_of_lt hm) (le_of_lt hM)))
  · exact le_refl 0

private theorem bnDualStep_ge_yOld {yOld MOld a b B t : ℝ} (hm : 0 < (m : ℝ))
    (hMOld : 0 ≤ MOld) (hy : 0 ≤ yOld) (hyM : MOld = 0 → yOld = 0) (ha : 0 ≤ a)
    (hb : 0 < b) (hB : 0 < B) (ht : 0 ≤ t) :
    yOld ≤ bnDualStep m yOld MOld a b B t := by
  dsimp only [bnDualStep]
  split_ifs with hM
  · have harg : 0 ≤ B * a * t / (2 * b) := by positivity
    have h1_le : 1 ≤ Real.exp (B * a * t / (2 * b)) := Real.one_le_exp harg
    have hterm : 0 ≤ (Real.exp (B * a * t / (2 * b)) - 1) / ((m : ℝ) * max MOld a) :=
      div_nonneg (sub_nonneg.mpr h1_le) (mul_nonneg (le_of_lt hm) (le_of_lt hM))
    have hy_le : yOld ≤ yOld * Real.exp (B * a * t / (2 * b)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le hy
    linarith
  · have hM0 : MOld = 0 := le_antisymm ((le_max_left MOld a).trans (not_lt.mp hM)) hMOld
    rw [hyM hM0]

private theorem bnDualStep_step_le {yOld MOld a b B t : ℝ} (hm : 0 < (m : ℝ))
    (hy : 0 ≤ yOld) (ha : 0 ≤ a) (hb : 0 < b) (hB : 0 < B) (ht : 0 ≤ t) :
    let yNew := bnDualStep m yOld MOld a b B t
    b * (yNew - yOld) ≤ (B * t / 2) * (a * yNew + 1 / (m : ℝ)) := by
  by_cases hM : 0 < max MOld a
  · have hM_ne : max MOld a ≠ 0 := ne_of_gt hM
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm
    let δ : ℝ := B * a * t / (2 * b)
    have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
    have h1exp : 1 - Real.exp (-δ) ≤ δ := by linarith [Real.add_one_le_exp (-δ)]
    have hyNew : bnDualStep m yOld MOld a b B t =
        yOld * Real.exp δ + (Real.exp δ - 1) / ((m : ℝ) * max MOld a) := by
      simp [bnDualStep, hM, δ]
    have hprod_id :
        (yOld * Real.exp δ + (Real.exp δ - 1) / ((m : ℝ) * max MOld a) +
          1 / ((m : ℝ) * max MOld a)) * (1 - Real.exp (-δ)) =
          bnDualStep m yOld MOld a b B t - yOld := by
      rw [hyNew]
      have hexp : Real.exp δ * Real.exp (-δ) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        (yOld * Real.exp δ + (Real.exp δ - 1) / ((m : ℝ) * max MOld a) +
            1 / ((m : ℝ) * max MOld a)) * (1 - Real.exp (-δ))
          = (yOld * Real.exp δ + Real.exp δ / ((m : ℝ) * max MOld a)) *
              (1 - Real.exp (-δ)) := by ring
        _ = (yOld + 1 / ((m : ℝ) * max MOld a)) * (Real.exp δ * (1 - Real.exp (-δ))) := by ring
        _ = (yOld + 1 / ((m : ℝ) * max MOld a)) * (Real.exp δ - 1) := by
            rw [mul_sub, mul_one, hexp]
        _ = yOld * Real.exp δ + (Real.exp δ - 1) / ((m : ℝ) * max MOld a) - yOld := by ring
    have hyNew_nonneg : 0 ≤ bnDualStep m yOld MOld a b B t :=
      bnDualStep_nonneg hm hy ha hb hB ht
    have hfac_nonneg :
        0 ≤ yOld * Real.exp δ + (Real.exp δ - 1) / ((m : ℝ) * max MOld a) +
          1 / ((m : ℝ) * max MOld a) := by
      rw [← hyNew]
      exact add_nonneg hyNew_nonneg (by positivity)
    have hdiff_le :
        bnDualStep m yOld MOld a b B t - yOld ≤
          δ * (bnDualStep m yOld MOld a b B t + 1 / ((m : ℝ) * max MOld a)) := by
      have hRHS :
          δ * (bnDualStep m yOld MOld a b B t + 1 / ((m : ℝ) * max MOld a)) =
            δ * (yOld * Real.exp δ + (Real.exp δ - 1) / ((m : ℝ) * max MOld a) +
              1 / ((m : ℝ) * max MOld a)) := by
        rw [hyNew]
      rw [← hprod_id, hRHS]
      exact (mul_le_mul_of_nonneg_left h1exp hfac_nonneg).trans_eq (mul_comm _ _)
    have hmul_b :
        b * (bnDualStep m yOld MOld a b B t - yOld) ≤
          (B * t / 2) * (a * bnDualStep m yOld MOld a b B t + a / ((m : ℝ) * max MOld a)) := by
      have h1 := mul_le_mul_of_nonneg_left hdiff_le (le_of_lt hb)
      have h2 :
          b * (δ * (bnDualStep m yOld MOld a b B t + 1 / ((m : ℝ) * max MOld a))) =
            (B * t / 2) * (a * bnDualStep m yOld MOld a b B t + a / ((m : ℝ) * max MOld a)) := by
        dsimp [δ]
        field_simp [ne_of_gt hb]
      exact h1.trans_eq h2
    have ha_le : a / ((m : ℝ) * max MOld a) ≤ 1 / (m : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right (le_max_right MOld a)
        (le_of_lt (mul_pos hm hM))
      have hcancel : max MOld a / ((m : ℝ) * max MOld a) = 1 / (m : ℝ) := by
        field_simp [hm_ne, hM_ne]
      exact hdiv.trans_eq hcancel
    have hBt : 0 ≤ B * t / 2 := by positivity
    exact hmul_b.trans (mul_le_mul_of_nonneg_left (by linarith) hBt)
  · have ha0 : a = 0 := le_antisymm ((le_max_right MOld a).trans (not_lt.mp hM)) ha
    have hbn0 : bnDualStep m yOld MOld a b B t = 0 := by simp [bnDualStep, hM]
    dsimp only
    rw [hbn0, ha0, zero_mul]
    have hBt0 : 0 ≤ (B * t / 2) * (0 + 1 / (m : ℝ)) := by positivity
    linarith [mul_nonneg (le_of_lt hb) hy]

private noncomputable def lowerDualWeight (m : ℕ) (M b B L : ℝ) : ℝ :=
  if 0 < M then (Real.exp (B * L / (2 * b)) - 1) / ((m : ℝ) * M) else 0

private theorem lowerDualWeight_step_le {yOld MOld a b B t L : ℝ} (hm : 0 < (m : ℝ))
    (hL : 0 ≤ L) (hMOld : 0 ≤ MOld) (hy : 0 ≤ yOld)
    (hZero : MOld = 0 → L = 0)
    (hinv : lowerDualWeight m MOld b B L ≤ yOld)
    (ha : 0 ≤ a) (hb : 0 < b) (hB : 0 < B) (ht : 0 ≤ t) :
    lowerDualWeight m (max MOld a) b B (L + a * t) ≤
      bnDualStep m yOld MOld a b B t := by
  by_cases hMNew : 0 < max MOld a
  · have hargL : 0 ≤ B * L / (2 * b) := by positivity
    have hδ : 0 ≤ B * a * t / (2 * b) := by positivity
    have hcomb : B * (L + a * t) / (2 * b) = B * L / (2 * b) + B * a * t / (2 * b) := by ring
    have hexp_ge :
        (Real.exp (B * L / (2 * b)) - 1) / ((m : ℝ) * max MOld a) ≤ yOld := by
      by_cases hMOld_pos : 0 < MOld
      · have hnum : 0 ≤ Real.exp (B * L / (2 * b)) - 1 := sub_nonneg.mpr (Real.one_le_exp hargL)
        have h1 :
            (Real.exp (B * L / (2 * b)) - 1) / ((m : ℝ) * max MOld a) ≤
              (Real.exp (B * L / (2 * b)) - 1) / ((m : ℝ) * MOld) :=
          div_le_div_of_nonneg_left hnum (mul_pos hm hMOld_pos)
            (mul_le_mul_of_nonneg_left (le_max_left MOld a) (le_of_lt hm))
        have hlo : lowerDualWeight m MOld b B L =
            (Real.exp (B * L / (2 * b)) - 1) / ((m : ℝ) * MOld) := by
          simp [lowerDualWeight, hMOld_pos]
        exact h1.trans (hlo ▸ hinv)
      · have hMOld0 : MOld = 0 := le_antisymm (not_lt.mp hMOld_pos) hMOld
        rw [hZero hMOld0]
        simpa using hy
    simp only [lowerDualWeight, bnDualStep, hMNew, ↓reduceIte, hcomb]
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (le_of_lt (Real.exp_pos (B * a * t / (2 * b))))
    have hdenom : ((m : ℝ) * max MOld a) ≠ 0 := ne_of_gt (mul_pos hm hMNew)
    calc
      (Real.exp (B * L / (2 * b) + B * a * t / (2 * b)) - 1) / ((m : ℝ) * max MOld a)
        = ((Real.exp (B * L / (2 * b)) - 1) / ((m : ℝ) * max MOld a)) *
            Real.exp (B * a * t / (2 * b)) +
          (Real.exp (B * a * t / (2 * b)) - 1) / ((m : ℝ) * max MOld a) := by
        rw [Real.exp_add]
        field_simp [hdenom]
        ring
      _ ≤ yOld * Real.exp (B * a * t / (2 * b)) +
          (Real.exp (B * a * t / (2 * b)) - 1) / ((m : ℝ) * max MOld a) := by linarith
  · simp [lowerDualWeight, bnDualStep, hMNew]

/-- Column dual sum at trial step `t` using only the current column `aCol`, capacities `b`,
and current causal prefix state `(M, y)`. -/
noncomputable def bnColDualSum (m : ℕ) (aCol b M y : Fin m → ℝ) (B t : ℝ) : ℝ :=
  ∑ i : Fin m, aCol i * bnDualStep m (y i) (M i) (aCol i) (b i) B t

private theorem continuous_bnDualStep (m : ℕ) (yOld MOld a b B : ℝ) :
    Continuous (bnDualStep m yOld MOld a b B) := by
  by_cases hM : 0 < max MOld a
  · have heq : bnDualStep m yOld MOld a b B = fun t : ℝ =>
        yOld * Real.exp (B * a * t / (2 * b)) +
          (Real.exp (B * a * t / (2 * b)) - 1) / ((m : ℝ) * max MOld a) :=
      funext fun t => by simp [bnDualStep, hM]
    rw [heq]
    have hlin : Continuous fun t : ℝ => B * a * t / (2 * b) :=
      (continuous_const.mul continuous_id).div_const (2 * b)
    exact (continuous_const.mul (Real.continuous_exp.comp hlin)).add
      (((Real.continuous_exp.comp hlin).sub continuous_const).div_const
        ((m : ℝ) * max MOld a))
  · have heq : bnDualStep m yOld MOld a b B = fun _ : ℝ => 0 :=
      funext fun t => by simp [bnDualStep, hM]
    rw [heq]
    exact continuous_const

private theorem continuous_bnColDualSum (m : ℕ) (aCol b M y : Fin m → ℝ) (B : ℝ) :
    Continuous (bnColDualSum m aCol b M y B) := by
  classical
  change Continuous fun t =>
    ∑ i ∈ (univ : Finset (Fin m)), aCol i * bnDualStep m (y i) (M i) (aCol i) (b i) B t
  induction (univ : Finset (Fin m)) using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact continuous_const
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (continuous_const.mul (continuous_bnDualStep m (y i) (M i) (aCol i) (b i) B)).add ih

private theorem exists_bnStepAlloc {aCol b M y : Fin m → ℝ} {B : ℝ}
    (hB : 0 < B) (hb : ∀ i, 0 < b i) (ha : ∀ i, 0 ≤ aCol i) (_hM : ∀ i, 0 ≤ M i)
    (hy : ∀ i, 0 ≤ y i) (hcol : ∃ i, 0 < aCol i) (h0 : bnColDualSum m aCol b M y B 0 < 1) :
    ∃ t : ℝ, 0 ≤ t ∧ bnColDualSum m aCol b M y B t = 1 := by
  classical
  let i₀ : Fin m := Classical.choose hcol
  have hi₀ : 0 < aCol i₀ := Classical.choose_spec hcol
  have hm : 0 < (m : ℝ) := nat_cast_m_pos_of_fin i₀
  let MNew : ℝ := max (M i₀) (aCol i₀)
  have hMNew_pos : 0 < MNew := lt_of_lt_of_le hi₀ (le_max_right _ _)
  have hratio_pos : 0 < (m : ℝ) * MNew / aCol i₀ := div_pos (mul_pos hm hMNew_pos) hi₀
  have hlog_nonneg : 0 ≤ Real.log (1 + (m : ℝ) * MNew / aCol i₀) :=
    Real.log_nonneg (by linarith)
  let tMax : ℝ := (2 * b i₀ / (B * aCol i₀)) * Real.log (1 + (m : ℝ) * MNew / aCol i₀)
  have htMax_nonneg : 0 ≤ tMax := by
    have hbi₀ : 0 < b i₀ := hb i₀
    dsimp [tMax]
    positivity
  have h1_le : 1 ≤ bnColDualSum m aCol b M y B tMax := by
    have hterm_nonneg : ∀ i ∈ (univ : Finset (Fin m)),
        0 ≤ aCol i * bnDualStep m (y i) (M i) (aCol i) (b i) B tMax := fun i _ =>
      mul_nonneg (ha i) (bnDualStep_nonneg hm (hy i) (ha i) (hb i) hB htMax_nonneg)
    have hsingle := single_le_sum hterm_nonneg (mem_univ i₀)
    have hi₀_ge : 1 ≤ aCol i₀ * bnDualStep m (y i₀) (M i₀) (aCol i₀) (b i₀) B tMax := by
      simp only [bnDualStep, show 0 < max (M i₀) (aCol i₀) from hMNew_pos, ↓reduceIte]
      have hbi₀ : 0 < b i₀ := hb i₀
      have harg_eq : B * aCol i₀ * tMax / (2 * b i₀) =
          Real.log (1 + (m : ℝ) * MNew / aCol i₀) := by
        dsimp [tMax]
        field_simp [ne_of_gt hB, ne_of_gt hi₀, ne_of_gt hbi₀]
      rw [harg_eq, Real.exp_log (by linarith)]
      have hnonneg_y : 0 ≤ y i₀ * (1 + (m : ℝ) * MNew / aCol i₀) :=
        mul_nonneg (hy i₀) (by linarith)
      have hfrac : (1 + (m : ℝ) * MNew / aCol i₀ - 1) / ((m : ℝ) * max (M i₀) (aCol i₀)) =
          1 / aCol i₀ := by
        dsimp [MNew]
        field_simp [ne_of_gt hm, ne_of_gt hMNew_pos, ne_of_gt hi₀]
        ring
      rw [hfrac]
      calc
        (1 : ℝ) = aCol i₀ * (1 / aCol i₀) := by field_simp [ne_of_gt hi₀]
        _ ≤ aCol i₀ * (y i₀ * (1 + (m : ℝ) * MNew / aCol i₀) + 1 / aCol i₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hi₀)
    exact hi₀_ge.trans hsingle
  have hmem : (1 : ℝ) ∈ Set.Icc (bnColDualSum m aCol b M y B 0)
      (bnColDualSum m aCol b M y B tMax) := ⟨le_of_lt h0, h1_le⟩
  rcases intermediate_value_Icc htMax_nonneg (continuous_bnColDualSum m aCol b M y B).continuousOn
      hmem with ⟨t, ht, hft⟩
  exact ⟨t, ht.1, hft⟩

/-- Causal single-round Buchbinder–Naor primal step depending only on `aCol`, `b`, `B`, `M`, `y`. -/
noncomputable def bnStepAlloc (m : ℕ) (aCol b M y : Fin m → ℝ) (B : ℝ) : ℝ :=
  have := Classical.propDecidable
    (0 < B ∧ (∀ i, 0 < b i) ∧ (∀ i, 0 ≤ aCol i) ∧ (∀ i, 0 ≤ M i) ∧
      (∀ i, 0 ≤ y i) ∧ (∃ i, 0 < aCol i) ∧ bnColDualSum m aCol b M y B 0 < 1)
  if h : 0 < B ∧ (∀ i, 0 < b i) ∧ (∀ i, 0 ≤ aCol i) ∧ (∀ i, 0 ≤ M i) ∧
      (∀ i, 0 ≤ y i) ∧ (∃ i, 0 < aCol i) ∧ bnColDualSum m aCol b M y B 0 < 1 then
    Classical.choose (exists_bnStepAlloc h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2)
  else 0

theorem bnStepAlloc_nonneg (m : ℕ) (aCol b M y : Fin m → ℝ) (B : ℝ) :
    0 ≤ bnStepAlloc m aCol b M y B := by
  classical
  unfold bnStepAlloc
  split_ifs with h
  · exact (Classical.choose_spec (exists_bnStepAlloc h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2)).1
  · exact le_refl 0

private theorem bnColDualSum_bnStepAlloc_eq_one_of_pos {aCol b M y : Fin m → ℝ} {B : ℝ}
    (hpos : 0 < bnStepAlloc m aCol b M y B) :
    bnColDualSum m aCol b M y B (bnStepAlloc m aCol b M y B) = 1 := by
  classical
  revert hpos
  unfold bnStepAlloc
  split_ifs with h
  · intro _
    exact (Classical.choose_spec (exists_bnStepAlloc h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2)).2
  · intro hlt
    exact False.elim ((lt_irrefl 0) hlt)

/-- Causal online state of the Buchbinder–Naor algorithm: running prefix load `L`, running
prefix row maximum `M`, and current dual weights `y`. -/
private structure BNState (m : ℕ) where
  L : Fin m → ℝ
  M : Fin m → ℝ
  y : Fin m → ℝ

private noncomputable def bnStepState (m : ℕ) (b : Fin m → ℝ) (B : ℝ)
    (s : BNState m) (aCol : Fin m → ℝ) : BNState m :=
  let t := bnStepAlloc m aCol b s.M s.y B
  ⟨fun i => s.L i + aCol i * t,
   fun i => max (s.M i) (aCol i),
   fun i => bnDualStep m (s.y i) (s.M i) (aCol i) (b i) B t⟩

private noncomputable def bnStateSeq (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (B : ℝ) :
    ℕ → BNState m
  | 0 => ⟨0, 0, 0⟩
  | k + 1 =>
    if hk : k < n then
      bnStepState m b B (bnStateSeq A b B k) (fun i => A i ⟨k, hk⟩)
    else
      bnStateSeq A b B k

/-- Causal Buchbinder–Naor online primal-dual solution `bnPackingSol A b B j` depending only on
`b`, `B`, and columns `0, ..., j` of `A`. -/
noncomputable def bnPackingSol (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (B : ℝ)
    (j : Fin n) : ℝ :=
  let s := bnStateSeq A b B j.val
  bnStepAlloc m (fun i => A i j) b s.M s.y B

theorem bnPackingSol_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (B : ℝ) :
    0 ≤ bnPackingSol A b B := fun j =>
  bnStepAlloc_nonneg m (fun i => A i j) b (bnStateSeq A b B j.val).M (bnStateSeq A b B j.val).y B

private theorem bnStateSeq_horizon_eq_of_prefix_eq {n₁ n₂ : ℕ}
    {A₁ : Matrix (Fin m) (Fin n₁) ℝ} {A₂ : Matrix (Fin m) (Fin n₂) ℝ}
    {b : Fin m → ℝ} {B : ℝ} {k : ℕ} (hk₁ : k < n₁) (hk₂ : k < n₂)
    (hA : MatrixPrefixEq A₁ A₂ k) :
    ∀ r ≤ k, bnStateSeq A₁ b B r = bnStateSeq A₂ b B r := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [bnStateSeq]
  | succ r ih =>
    intro hr
    have hrk : r ≤ k := Nat.le_of_succ_le hr
    have hr₁ : r < n₁ := Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (hr.trans hk₁.le)
    have hr₂ : r < n₂ := Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (hr.trans hk₂.le)
    have hs : bnStateSeq A₁ b B r = bnStateSeq A₂ b B r := ih hrk
    have hcol : (fun i => A₁ i ⟨r, hr₁⟩) = (fun i => A₂ i ⟨r, hr₂⟩) := by
      ext i
      exact hA.apply i r hr₁ hr₂ hrk
    simp only [bnStateSeq, hr₁, hr₂, ↓reduceDIte, hs, hcol]

/-- Horizon-agnostic causality of `bnPackingSol`: round `k` depends only on `b`, `B`, and columns
`0, ..., k` of `A`, with zero lookahead on `n` or future columns. -/
theorem bnPackingSol_isHorizonCausalOnlineAlg (m : ℕ) (B : ℝ) :
    IsHorizonCausalOnlineAlg m (fun A b => bnPackingSol A b B) := by
  rw [isHorizonCausalOnlineAlg_iff]
  intro n₁ n₂ A₁ A₂ b k hk₁ hk₂ hA
  have hs := bnStateSeq_horizon_eq_of_prefix_eq (b := b) (B := B) hk₁ hk₂ hA k (le_refl k)
  have hcol : (fun i => A₁ i ⟨k, hk₁⟩) = (fun i => A₂ i ⟨k, hk₂⟩) := by
    ext i
    exact hA.apply i k hk₁ hk₂ (le_refl k)
  simp only [bnPackingSol, hs, hcol]

private theorem bnStateSeq_L_nonneg {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {B : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (hB : 0 < B) (k : ℕ) (i : Fin m) :
    0 ≤ (bnStateSeq A b B k).L i ∧
      0 ≤ (bnStateSeq A b B k).M i ∧
      0 ≤ (bnStateSeq A b B k).y i ∧
      ((bnStateSeq A b B k).M i = 0 → (bnStateSeq A b B k).L i = 0) ∧
      ((bnStateSeq A b B k).M i = 0 → (bnStateSeq A b B k).y i = 0) ∧
      lowerDualWeight m ((bnStateSeq A b B k).M i) (b i) B ((bnStateSeq A b B k).L i) ≤
        (bnStateSeq A b B k).y i := by
  induction k with
  | zero =>
    simp [bnStateSeq, lowerDualWeight]
  | succ k ih =>
    rcases ih with ⟨hL, hM, hy, hML, hMy, hlo⟩
    by_cases hk : k < n
    · have hm : 0 < (m : ℝ) := nat_cast_m_pos_of_fin i
      simp only [bnStateSeq, hk, ↓reduceDIte, bnStepState]
      set t := bnStepAlloc m (fun i' => A i' ⟨k, hk⟩) b (bnStateSeq A b B k).M
        (bnStateSeq A b B k).y B
      have ht : 0 ≤ t := bnStepAlloc_nonneg _ _ _ _ _ _
      have ha : 0 ≤ A i ⟨k, hk⟩ := hA i ⟨k, hk⟩
      refine ⟨add_nonneg hL (mul_nonneg ha ht), le_max_of_le_left hM,
        bnDualStep_nonneg hm hy ha (hb i) hB ht, fun hmax => ?_, fun hmax => ?_,
        lowerDualWeight_step_le hm hL hM hy hML hlo ha (hb i) hB ht⟩
      · have hM0 : (bnStateSeq A b B k).M i = 0 :=
          le_antisymm ((le_max_left _ _).trans_eq hmax) hM
        have ha0 : A i ⟨k, hk⟩ = 0 := le_antisymm ((le_max_right _ _).trans_eq hmax) ha
        rw [hML hM0, ha0, zero_mul, add_zero]
      · simp [bnDualStep, hmax]
    · simp only [bnStateSeq, hk, ↓reduceDIte]
      exact ⟨hL, hM, hy, hML, hMy, hlo⟩

private theorem bnStateSeq_y_mono {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {B : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (hB : 0 < B) (i : Fin m) :
    Monotone (fun k => (bnStateSeq A b B k).y i) := by
  refine monotone_nat_of_le_succ fun k => ?_
  by_cases hk : k < n
  · simp only [bnStateSeq, hk, ↓reduceDIte, bnStepState]
    have hinv := bnStateSeq_L_nonneg hA hb hB k i
    exact bnDualStep_ge_yOld (nat_cast_m_pos_of_fin i) hinv.2.1 hinv.2.2.1 hinv.2.2.2.2.1
      (hA i ⟨k, hk⟩) (hb i) hB (bnStepAlloc_nonneg _ _ _ _ _ _)
  · simp [bnStateSeq, hk]

private theorem bnStateSeq_M_le_rowMax {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (b : Fin m → ℝ) (B : ℝ) (k : ℕ) (i : Fin m) :
    (bnStateSeq A b B k).M i ≤ rowMax A i := by
  induction k with
  | zero =>
    simp [bnStateSeq, rowMax_nonneg]
  | succ k ih =>
    by_cases hk : k < n
    · simp only [bnStateSeq, hk, ↓reduceDIte, bnStepState]
      exact max_le ih (le_rowMax hA i ⟨k, hk⟩)
    · simp [bnStateSeq, hk, ih]

private theorem bnStateSeq_L_eq_sum_filter (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (B : ℝ)
    {k : ℕ} (hk : k ≤ n) (i : Fin m) :
    (bnStateSeq A b B k).L i =
      ∑ j ∈ univ.filter (fun j : Fin n => j.val < k), A i j * bnPackingSol A b B j := by
  induction k with
  | zero =>
    simp [bnStateSeq]
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    have hfilt : univ.filter (fun j : Fin n => j.val < k + 1) =
        insert (⟨k, hkn⟩ : Fin n) (univ.filter (fun j : Fin n => j.val < k)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hkn⟩ : Fin n) ∉ univ.filter (fun j : Fin n => j.val < k) := by simp
    rw [hfilt, sum_insert hnot]
    simp only [bnStateSeq, hkn, ↓reduceDIte, bnStepState]
    rw [ih (le_of_lt hkn), add_comm]
    rfl

private theorem bnStateSeq_L_n_eq_mulVec (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (B : ℝ)
    (i : Fin m) : (bnStateSeq A b B n).L i = (A *ᵥ bnPackingSol A b B) i := by
  rw [bnStateSeq_L_eq_sum_filter A b B (le_refl n) i]
  have huniv : univ.filter (fun j : Fin n => j.val < n) = univ := by ext j; simp
  rw [huniv]
  rfl

private theorem bnStateSeq_L_le {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {B : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (hB : 0 < B) (k : ℕ) (i : Fin m) :
    (bnStateSeq A b B k).L i ≤ b i * (2 * Real.log (1 + (m : ℝ) * rowKappa A i) / B) := by
  induction k with
  | zero =>
    simp only [bnStateSeq]
    have hbi := hb i
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hlog : 0 ≤ Real.log (1 + (m : ℝ) * rowKappa A i) :=
      Real.log_nonneg (by nlinarith [one_le_rowKappa A i])
    positivity
  | succ k ih =>
    by_cases hk : k < n
    · let j : Fin n := ⟨k, hk⟩
      set s := bnStateSeq A b B k
      set t := bnStepAlloc m (fun i' => A i' j) b s.M s.y B
      by_cases hAt : 0 < A i j * t
      · have ht_pos : 0 < t := by
          by_contra hle
          have ht0 : t = 0 := le_antisymm (not_lt.mp hle) (bnStepAlloc_nonneg _ _ _ _ _ _)
          rw [ht0, mul_zero] at hAt
          exact (lt_irrefl 0) hAt
        have hAij_pos : 0 < A i j := by
          by_contra hle
          have hA0 : A i j = 0 := le_antisymm (not_lt.mp hle) (hA i j)
          rw [hA0, zero_mul] at hAt
          exact (lt_irrefl 0) hAt
        have hsum_eq : bnColDualSum m (fun i' => A i' j) b s.M s.y B t = 1 :=
          bnColDualSum_bnStepAlloc_eq_one_of_pos ht_pos
        have hterm_nonneg : ∀ i' ∈ (univ : Finset (Fin m)),
            0 ≤ A i' j * bnDualStep m (s.y i') (s.M i') (A i' j) (b i') B t := by
          intro i' _
          have hinv' := bnStateSeq_L_nonneg hA hb hB k i'
          exact mul_nonneg (hA i' j) (bnDualStep_nonneg (nat_cast_m_pos_of_fin i')
            hinv'.2.2.1 (hA i' j) (hb i') hB (le_of_lt ht_pos))
        have hsingle : A i j * bnDualStep m (s.y i) (s.M i) (A i j) (b i) B t ≤ 1 := by
          rw [← hsum_eq]
          exact single_le_sum hterm_nonneg (mem_univ i)
        have hinv_succ := bnStateSeq_L_nonneg hA hb hB (k + 1) i
        have hlo := hinv_succ.2.2.2.2.2
        have hM_succ : 0 < (bnStateSeq A b B (k + 1)).M i := by
          simp only [bnStateSeq, hk, ↓reduceDIte, bnStepState]
          exact lt_of_lt_of_le hAij_pos (le_max_right _ _)
        have hy_succ : (bnStateSeq A b B (k + 1)).y i =
            bnDualStep m (s.y i) (s.M i) (A i j) (b i) B t := by
          simp [bnStateSeq, hk, bnStepState, s, t, j]
        rw [hy_succ] at hlo
        simp only [lowerDualWeight, hM_succ, ↓reduceIte] at hlo
        have h1 : A i j * ((Real.exp (B * (bnStateSeq A b B (k + 1)).L i / (2 * b i)) - 1) /
            ((m : ℝ) * (bnStateSeq A b B (k + 1)).M i)) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hlo (le_of_lt hAij_pos)).trans hsingle
        have hm : 0 < (m : ℝ) := nat_cast_m_pos_of_fin i
        have hdenom : 0 < (m : ℝ) * (bnStateSeq A b B (k + 1)).M i := mul_pos hm hM_succ
        have h2 : Real.exp (B * (bnStateSeq A b B (k + 1)).L i / (2 * b i)) - 1 ≤
            (m : ℝ) * (bnStateSeq A b B (k + 1)).M i / A i j := by
          rw [le_div_iff₀ hAij_pos]
          have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hdenom)
          have hsimp : A i j * ((Real.exp (B * (bnStateSeq A b B (k + 1)).L i / (2 * b i)) - 1) /
              ((m : ℝ) * (bnStateSeq A b B (k + 1)).M i)) *
              ((m : ℝ) * (bnStateSeq A b B (k + 1)).M i) =
              (Real.exp (B * (bnStateSeq A b B (k + 1)).L i / (2 * b i)) - 1) * A i j := by
            field_simp [ne_of_gt hdenom]
          linarith
        have hM_le : (bnStateSeq A b B (k + 1)).M i ≤ rowMax A i :=
          bnStateSeq_M_le_rowMax hA b B (k + 1) i
        have h3 : Real.exp (B * (bnStateSeq A b B (k + 1)).L i / (2 * b i)) ≤
            1 + (m : ℝ) * rowKappa A i := by
          have hdiv1 : (bnStateSeq A b B (k + 1)).M i / A i j ≤ rowMax A i / A i j :=
            div_le_div_of_nonneg_right hM_le (le_of_lt hAij_pos)
          have hdiv2 := hdiv1.trans (div_le_rowKappa_of_pos hAij_pos)
          have hmul := mul_le_mul_of_nonneg_left hdiv2 (le_of_lt hm)
          rw [← mul_div_assoc] at hmul
          linarith
        have hlog_le : B * (bnStateSeq A b B (k + 1)).L i / (2 * b i) ≤
            Real.log (1 + (m : ℝ) * rowKappa A i) := by
          rw [← Real.log_exp (B * (bnStateSeq A b B (k + 1)).L i / (2 * b i))]
          exact Real.log_le_log (Real.exp_pos _) h3
        have hbi := hb i
        have hscale := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 2 * b i / B)
        have hId : (2 * b i / B) * (B * (bnStateSeq A b B (k + 1)).L i / (2 * b i)) =
            (bnStateSeq A b B (k + 1)).L i := by field_simp [ne_of_gt hB, ne_of_gt hbi]
        have hRHS : (2 * b i / B) * Real.log (1 + (m : ℝ) * rowKappa A i) =
            b i * (2 * Real.log (1 + (m : ℝ) * rowKappa A i) / B) := by ring
        linarith
      · have hAt0 : A i j * t = 0 :=
          le_antisymm (not_lt.mp hAt) (mul_nonneg (hA i j) (bnStepAlloc_nonneg _ _ _ _ _ _))
        have hL_eq : (bnStateSeq A b B (k + 1)).L i = s.L i + A i j * t := by
          simp [bnStateSeq, hk, bnStepState, s, t, j]
        rw [hL_eq, hAt0, add_zero]
        exact ih
    · simp only [bnStateSeq, hk, ↓reduceDIte]
      exact ih

/-- Exact per-row load bound for `bnPackingSol`:
`(A *ᵥ bnPackingSol A b B) i ≤ b i * (2 * Real.log (1 + m * rowKappa A i) / B)`. -/
theorem bnPackingSol_row_load_le {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {B : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (hB : 0 < B) (i : Fin m) :
    (A *ᵥ bnPackingSol A b B) i ≤
      b i * (2 * Real.log (1 + (m : ℝ) * rowKappa A i) / B) := by
  rw [← bnStateSeq_L_n_eq_mulVec A b B i]
  exact bnStateSeq_L_le hA hb hB n i

theorem bnPackingSol_isVFeasible {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {B : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (hB : 0 < B) :
    (packingLPProblem A b hA hb).IsVFeasible
      (2 * Real.log (1 + (m : ℝ) * matrixKappa A) / B) (bnPackingSol A b B) := by
  rw [PackingProblem.isVFeasible_iff]
  refine ⟨bnPackingSol_nonneg A b B, fun i => ?_⟩
  simp only [packingLPProblem_A, packingLPProblem_b]
  have hrow := bnPackingSol_row_load_le hA hb hB i
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hkappa_pos : 0 < 1 + (m : ℝ) * rowKappa A i := by
    nlinarith [one_le_rowKappa A i]
  have hlog_mono :
      Real.log (1 + (m : ℝ) * rowKappa A i) ≤ Real.log (1 + (m : ℝ) * matrixKappa A) :=
    Real.log_le_log hkappa_pos
      (by linarith [mul_le_mul_of_nonneg_left (rowKappa_le_matrixKappa A i) hm])
  have hfactor : 2 * Real.log (1 + (m : ℝ) * rowKappa A i) / B ≤
      2 * Real.log (1 + (m : ℝ) * matrixKappa A) / B :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hB)
  calc
    (A *ᵥ bnPackingSol A b B) i ≤ b i * (2 * Real.log (1 + (m : ℝ) * rowKappa A i) / B) := hrow
    _ ≤ b i * (2 * Real.log (1 + (m : ℝ) * matrixKappa A) / B) :=
        mul_le_mul_of_nonneg_left hfactor (le_of_lt (hb i))
    _ = (2 * Real.log (1 + (m : ℝ) * matrixKappa A) / B) * b i := mul_comm _ _

private theorem isPackingLPDualFeasible_bnStateSeq_n {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {B : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (hB : 0 < B)
    (hcol : HasPositiveColEntry A) :
    IsPackingLPDualFeasible A (bnStateSeq A b B n).y := by
  refine IsPackingLPDualFeasible.mk'
    (fun i => (bnStateSeq_L_nonneg hA hb hB n i).2.2.1) fun j => ?_
  let s := bnStateSeq A b B j.val
  have hL : ∀ i, 0 ≤ s.y i := fun i => (bnStateSeq_L_nonneg hA hb hB j.val i).2.2.1
  have hM : ∀ i, 0 ≤ s.M i := fun i => (bnStateSeq_L_nonneg hA hb hB j.val i).2.1
  have hstep1 : 1 ≤ bnColDualSum m (fun i => A i j) b s.M s.y B (bnPackingSol A b B j) := by
    change 1 ≤ bnColDualSum m (fun i => A i j) b s.M s.y B
      (bnStepAlloc m (fun i => A i j) b s.M s.y B)
    classical
    unfold bnStepAlloc
    split_ifs with h
    · exact le_of_eq (Classical.choose_spec (exists_bnStepAlloc h.1 h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2)).2.symm
    · by_contra hlt
      exact h ⟨hB, hb, fun i => hA i j, hM, hL, (hasPositiveColEntry_def A).mp hcol j,
        not_le.mp hlt⟩
  refine hstep1.trans (sum_le_sum fun i _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (hA i j)
  have hsucc_eq : (bnStateSeq A b B (j.val + 1)).y i =
      bnDualStep m (s.y i) (s.M i) (A i j) (b i) B (bnPackingSol A b B j) := by
    simp [bnStateSeq, j.isLt, bnStepState, s, bnPackingSol]
  rw [← hsucc_eq]
  exact bnStateSeq_y_mono hA hb hB i (Nat.succ_le_of_lt j.isLt)

private theorem bnStateSeq_dualPotential_le {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {B : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (hB : 0 < B)
    {k : ℕ} (hk : k ≤ n) :
    (∑ i : Fin m, b i * (bnStateSeq A b B k).y i) ≤
      B * ∑ j ∈ univ.filter (fun j : Fin n => j.val < k), bnPackingSol A b B j := by
  induction k with
  | zero =>
    simp [bnStateSeq]
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    let j : Fin n := ⟨k, hkn⟩
    set s := bnStateSeq A b B k
    set t := bnPackingSol A b B j
    have ht_nonneg : 0 ≤ t := bnPackingSol_nonneg A b B j
    have hstep_diff :
        (∑ i : Fin m, b i * (bnStateSeq A b B (k + 1)).y i) - (∑ i : Fin m, b i * s.y i) ≤
          B * t := by
      by_cases ht_pos : 0 < t
      · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, 0 < A i₀ j := by
          classical
          have ht' : 0 < bnStepAlloc m (fun i => A i j) b s.M s.y B := ht_pos
          revert ht'
          unfold bnStepAlloc
          split_ifs with h
          · intro _
            exact h.2.2.2.2.2.1
          · intro hlt
            exact False.elim ((lt_irrefl 0) hlt)
        have hm_pos : 0 < (m : ℝ) := nat_cast_m_pos_of_fin i₀
        have hcol_eq : bnColDualSum m (fun i => A i j) b s.M s.y B t = 1 :=
          bnColDualSum_bnStepAlloc_eq_one_of_pos ht_pos
        rw [← sum_sub_distrib]
        calc
          (∑ i : Fin m, (b i * (bnStateSeq A b B (k + 1)).y i - b i * s.y i)) =
              ∑ i : Fin m, b i * (bnDualStep m (s.y i) (s.M i) (A i j) (b i) B t - s.y i) := by
            refine sum_congr rfl fun i _ => ?_
            have hy1 : (bnStateSeq A b B (k + 1)).y i =
                bnDualStep m (s.y i) (s.M i) (A i j) (b i) B t := by
              simp [bnStateSeq, hkn, bnStepState, s, t, j, bnPackingSol]
            rw [hy1]
            ring
          _ ≤ ∑ i : Fin m, (B * t / 2) *
                (A i j * bnDualStep m (s.y i) (s.M i) (A i j) (b i) B t + 1 / (m : ℝ)) :=
            sum_le_sum fun i _ =>
              bnDualStep_step_le (nat_cast_m_pos_of_fin i) (bnStateSeq_L_nonneg hA hb hB k i).2.2.1
                (hA i j) (hb i) hB ht_nonneg
          _ = (B * t / 2) * (bnColDualSum m (fun i => A i j) b s.M s.y B t +
                ∑ _i : Fin m, (1 / (m : ℝ))) := by
            rw [← mul_sum, sum_add_distrib]
            rfl
          _ = B * t := by
            have hsum_m : (∑ _i : Fin m, (1 / (m : ℝ))) = 1 := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_one_div_cancel (ne_of_gt hm_pos)]
            rw [hcol_eq, hsum_m]
            ring
      · have ht0 : t = 0 := le_antisymm (not_lt.mp ht_pos) ht_nonneg
        have heq : (∑ i : Fin m, b i * (bnStateSeq A b B (k + 1)).y i) =
            ∑ i : Fin m, b i * s.y i := by
          refine sum_congr rfl fun i _ => ?_
          have hy1 : (bnStateSeq A b B (k + 1)).y i =
              bnDualStep m (s.y i) (s.M i) (A i j) (b i) B t := by
            simp [bnStateSeq, hkn, bnStepState, s, t, j, bnPackingSol]
          rw [hy1, ht0]
          by_cases hM : 0 < max (s.M i) (A i j)
          · rw [bnDualStep_zero_t m (s.y i) (s.M i) (A i j) (b i) B hM]
          · have hM0 : s.M i = 0 := le_antisymm ((le_max_left _ _).trans (not_lt.mp hM))
              (bnStateSeq_L_nonneg hA hb hB k i).2.1
            have hy0 := (bnStateSeq_L_nonneg hA hb hB k i).2.2.2.2.1 hM0
            rw [hy0]
            simp [bnDualStep, hM]
        rw [heq, sub_self, ht0, mul_zero]
    have hfilt : univ.filter (fun c : Fin n => c.val < k + 1) =
        insert j (univ.filter (fun c : Fin n => c.val < k)) := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, j]
      omega
    have hnot : j ∉ univ.filter (fun c : Fin n => c.val < k) := by simp [j]
    rw [hfilt, sum_insert hnot, mul_add]
    have hih := ih (le_of_lt hkn)
    linarith

/-- Competitiveness and `β`-feasibility of the causal Buchbinder–Naor solution `bnPackingSol`. -/
theorem bnPackingSol_competitive {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (hcol : HasPositiveColEntry A)
    {B : ℝ} (hB : 0 < B) :
    (packingLPProblem A b hA hb).IsCompetitiveFeasible
      B (2 * Real.log (1 + (m : ℝ) * matrixKappa A) / B) (bnPackingSol A b B) := by
  let P := packingLPProblem A b hA hb
  let y := (bnStateSeq A b B n).y
  have hy : IsPackingLPDualFeasible A y := isPackingLPDualFeasible_bnStateSeq_n hA hb hB hcol
  have hdual_le : (∑ i : Fin m, b i * y i) ≤ B * P.f (bnPackingSol A b B) := by
    have hpot := bnStateSeq_dualPotential_le hA hb hB (le_refl n)
    have huniv : univ.filter (fun j : Fin n => j.val < n) = univ := by ext j; simp
    rw [huniv] at hpot
    simpa [P, packingLPProblem_f_apply, linearPackingObj_apply] using hpot
  have hopt_le : P.opt ≤ B * P.f (bnPackingSol A b B) :=
    (packingLP_opt_le_dual hA hb hy).trans hdual_le
  refine PackingProblem.IsCompetitiveFeasible.mk' hB ?_ (bnPackingSol_isVFeasible hA hb hB)
    ((div_le_iff₀ hB).mpr (by linarith)) fun x hx => ?_
  · have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hlog : 0 ≤ Real.log (1 + (m : ℝ) * matrixKappa A) :=
      Real.log_nonneg (by nlinarith [one_le_matrixKappa A])
    positivity
  · rw [div_le_iff₀ hB, mul_comm]
    have hwk := (packingLP_weak_duality hA hb hx hy).trans hdual_le
    simpa [P, packingLPProblem_f_apply] using hwk

/-- Theorem 4 (`arXiv_applications.tex:18–22`, Buchbinder–Naor 2009): for any `B > 0`, there is
a causal online `B`-competitive packing LP algorithm achieving row load at most
`b_i * (2 ln(1 + m κ_i) / B)` for every constraint `i`. -/
theorem thm_BN09 {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hb : ∀ i, 0 < b i) (hcol : HasPositiveColEntry A)
    {B : ℝ} (hB : 0 < B) :
    ∃ x : Fin n → ℝ,
      (packingLPProblem A b hA hb).IsCompetitiveFeasible
        B (2 * Real.log (1 + (m : ℝ) * matrixKappa A) / B) x ∧
      ∀ i : Fin m,
        (A *ᵥ x) i ≤ b i * (2 * Real.log (1 + (m : ℝ) * rowKappa A i) / B) :=
  ⟨bnPackingSol A b B, bnPackingSol_competitive hA hb hcol hB, bnPackingSol_row_load_le hA hb hB⟩

end Papers.arxiv_2406_03574
