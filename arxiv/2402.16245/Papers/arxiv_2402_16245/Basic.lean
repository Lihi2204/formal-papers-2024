module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianfan Wang, Yiwen Wang, Yixin Wang, Jifan
   Liang, Xiao Ma, "Random Staircase Generator Matrix Codes: Performance Analysis and
   Construction", arXiv:2402.16245 (v2), https://arxiv.org/abs/2402.16245. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Staircase Profiles, Staircase Generator Matrices, and Random SGMC Ensembles

Foundational definitions and combinatorial structure for staircase generator matrix codes (SGMCs)
over $\mathbb{F}_2 = \mathrm{ZMod}\,2$:

- Staircase profiles $\bm{w} = (w_0, \dots, w_{k-1})$ of positive integers summing to $n$
  (`IsStaircaseProfile`), cumulative block boundaries `staircaseStart` and `staircaseEnd`
  ($n_\ell = \sum_{i \le \ell} w_i$), and partial rates $R_\ell = \ell / n_\ell$ (`partialRate`)
  with strict monotonicity for non-increasing profiles (`partialRate_strictMono`).
- Staircase generator matrices (`IsStaircaseMatrix`), linear independence of their rows
  (`IsStaircaseMatrix.linearIndependent_rows`), exact code dimension
  `finrank_generatedBy_of_isStaircaseMatrix`, and the $[8, 4]$ Reed–Muller staircase witness
  (`rmExampleGenMatrix`).
- The random SGMC ensemble (`StaircaseEnsemble`), its cardinality and coordinate-flip equivalence
  (`staircaseEnsembleEquiv`), the message partition $\mathcal{U}_\ell$ (`rightmostOneSet`), and
  the exact ensemble codeword distribution (`card_staircaseEnsemble_vecMul_eq`).
- Nearly uniform (NU) staircase profiles (`nuProfile`) and their non-increasing width property.

## Main declarations

- `Papers.arxiv_2402_16245.IsStaircaseProfile`, `Papers.arxiv_2402_16245.staircaseStart`,
  `Papers.arxiv_2402_16245.staircaseEnd`, `Papers.arxiv_2402_16245.partialRate`,
  `Papers.arxiv_2402_16245.partialRate_strictMono`,
  `Papers.arxiv_2402_16245.partialRate_lt_rate`.
- `Papers.arxiv_2402_16245.IsStaircaseMatrix`,
  `Papers.arxiv_2402_16245.finrank_generatedBy_of_isStaircaseMatrix`,
  `Papers.arxiv_2402_16245.rmExampleProfile`, `Papers.arxiv_2402_16245.rmExampleGenMatrix`.
- `Papers.arxiv_2402_16245.StaircaseEnsemble`, `Papers.arxiv_2402_16245.rightmostOneSet`,
  `Papers.arxiv_2402_16245.card_staircaseEnsemble_vecMul_eq`.
- `Papers.arxiv_2402_16245.nuProfile`, `Papers.arxiv_2402_16245.isStaircaseProfile_nuProfile`,
  `Papers.arxiv_2402_16245.antitone_nuProfile`.

## Source correspondence

Corresponds to `Random_Staircase_Generator_Matrix_Code_Ensembles.tex`
(`arXiv:2402.16245v2`):
- Section `\label{sec2}` Subsection B: Definition 1 (`IsStaircaseMatrix`), Example 1
  (`rmExampleProfile`, `rmExampleGenMatrix`), and Definition 2 (`StaircaseEnsemble`).
- Section `\label{sec2}` Subsection C: message partition $\mathcal{U}_\ell$ (`rightmostOneSet`),
  codeword distribution in $\mathscr{C}_\ell$ (`card_staircaseEnsemble_vecMul_eq`), and partial rate
  monotonicity (`partialRate_strictMono`).
- Section `\label{sec4}` Subsection A: Definition 3 (`nuProfile`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators
open Finset Matrix TauCeti

namespace Papers.arxiv_2402_16245

/-! ### Staircase profiles and cumulative staircase boundaries -/

section Profiles

/-- A tuple `w : Fin k → ℕ` is a valid **staircase profile** of length `n` and dimension `k` if
every staircase width `w ℓ` is positive (`1 ≤ w ℓ`) and the widths sum to `n`. -/
def IsStaircaseProfile (n k : ℕ) (w : Fin k → ℕ) : Prop :=
  (∀ ℓ : Fin k, 1 ≤ w ℓ) ∧ ∑ ℓ : Fin k, w ℓ = n

/-- Definitional unfolding of `IsStaircaseProfile`. -/
lemma isStaircaseProfile_def {n k : ℕ} (w : Fin k → ℕ) :
    IsStaircaseProfile n k w = ((∀ ℓ : Fin k, 1 ≤ w ℓ) ∧ ∑ ℓ : Fin k, w ℓ = n) := rfl

/-- Characterization of `IsStaircaseProfile`. -/
@[simp, grind =]
theorem isStaircaseProfile_iff {n k : ℕ} {w : Fin k → ℕ} :
    IsStaircaseProfile n k w ↔ (∀ ℓ : Fin k, 1 ≤ w ℓ) ∧ ∑ ℓ : Fin k, w ℓ = n := Iff.rfl

/-- Starting column index `∑_{i < ℓ} w i` of the `ℓ`-th staircase. -/
def staircaseStart {k : ℕ} (w : Fin k → ℕ) (ℓ : Fin k) : ℕ :=
  ∑ i ∈ univ.filter (· < ℓ), w i

/-- Definitional unfolding of `staircaseStart`. -/
lemma staircaseStart_def {k : ℕ} (w : Fin k → ℕ) (ℓ : Fin k) :
    staircaseStart w ℓ = ∑ i ∈ univ.filter (· < ℓ), w i := rfl

/-- Ending column index `n_ℓ = ∑_{i ≤ ℓ} w i = staircaseStart w ℓ + w ℓ` of the `ℓ`-th
staircase. -/
def staircaseEnd {k : ℕ} (w : Fin k → ℕ) (ℓ : Fin k) : ℕ :=
  ∑ i ∈ univ.filter (· ≤ ℓ), w i

/-- Definitional unfolding of `staircaseEnd`. -/
lemma staircaseEnd_def {k : ℕ} (w : Fin k → ℕ) (ℓ : Fin k) :
    staircaseEnd w ℓ = ∑ i ∈ univ.filter (· ≤ ℓ), w i := rfl

/-- `staircaseEnd w ℓ = staircaseStart w ℓ + w ℓ`. -/
@[simp, grind =]
theorem staircaseEnd_eq_start_add {k : ℕ} (w : Fin k → ℕ) (ℓ : Fin k) :
    staircaseEnd w ℓ = staircaseStart w ℓ + w ℓ := by
  rw [staircaseEnd_def, staircaseStart_def]
  have hfilter : univ.filter (· ≤ ℓ) = insert ℓ (univ.filter (· < ℓ)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    exact le_iff_eq_or_lt
  rw [hfilter, sum_insert (by simp), add_comm]

/-- `staircaseStart w 0 = 0` whenever `0 < k`. -/
@[simp]
theorem staircaseStart_zero {k : ℕ} [NeZero k] (w : Fin k → ℕ) :
    staircaseStart w 0 = 0 := by
  rw [staircaseStart_def]
  have hempty : univ.filter (· < (0 : Fin k)) = ∅ := by
    ext i
    simp
  rw [hempty, sum_empty]

/-- For `i < j`, `staircaseEnd w i ≤ staircaseStart w j`. -/
theorem staircaseEnd_le_staircaseStart {k : ℕ} (w : Fin k → ℕ) {i j : Fin k} (hij : i < j) :
    staircaseEnd w i ≤ staircaseStart w j := by
  rw [staircaseEnd_def, staircaseStart_def]
  exact sum_le_sum_of_subset fun x hx ↦
    mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (mem_filter.mp hx).2 hij⟩

/-- `staircaseEnd` is strictly monotone on positive staircase profiles. -/
theorem staircaseEnd_strictMono {n k : ℕ} {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w) :
    StrictMono (staircaseEnd w) := by
  intro i j hij
  calc
    staircaseEnd w i ≤ staircaseStart w j := staircaseEnd_le_staircaseStart w hij
    _ < staircaseStart w j + w j := Nat.lt_add_of_pos_right (hw.1 j)
    _ = staircaseEnd w j := (staircaseEnd_eq_start_add w j).symm

/-- Every `staircaseEnd w ℓ` is bounded above by `n`. -/
theorem staircaseEnd_le_length {n k : ℕ} {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w)
    (ℓ : Fin k) : staircaseEnd w ℓ ≤ n := by
  rw [staircaseEnd_def, ← hw.2]
  exact sum_le_sum_of_subset (fun _ _ ↦ mem_univ _)

/-- Every `staircaseEnd w ℓ` is positive on a valid staircase profile. -/
theorem staircaseEnd_pos {n k : ℕ} {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w) (ℓ : Fin k) :
    0 < staircaseEnd w ℓ := by
  rw [staircaseEnd_eq_start_add]
  exact Nat.add_pos_right _ (hw.1 ℓ)

/-- At the last row `⟨k - 1, _⟩`, `staircaseEnd w ⟨k - 1, _⟩ = n`. -/
theorem staircaseEnd_last {n k : ℕ} (hk : 0 < k) {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w) :
    staircaseEnd w ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = n := by
  rw [staircaseEnd_def, ← hw.2]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Fin.le_def]
  exact ⟨fun _ ↦ trivial, fun _ ↦ Nat.le_pred_of_lt i.2⟩

/-- Partial code rate `R_ℓ = ℓ / n_ℓ` at layer `ℓ`. -/
noncomputable def partialRate {k : ℕ} (w : Fin k → ℕ) (ℓ : Fin k) : ℝ :=
  (ℓ.1 : ℝ) / (staircaseEnd w ℓ : ℝ)

/-- Definitional unfolding of `partialRate`. -/
lemma partialRate_def {k : ℕ} (w : Fin k → ℕ) (ℓ : Fin k) :
    partialRate w ℓ = (ℓ.1 : ℝ) / (staircaseEnd w ℓ : ℝ) := rfl

/-- For a non-increasing staircase profile (`Antitone w`), `staircaseEnd w i` satisfies the
sub-linear bound `i * staircaseEnd w j < j * staircaseEnd w i` whenever `i < j`. -/
theorem mul_staircaseEnd_lt_mul_staircaseEnd {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (hant : Antitone w) {i j : Fin k} (hij : i < j) :
    i.1 * staircaseEnd w j < j.1 * staircaseEnd w i := by
  have hsplit : staircaseEnd w j = staircaseEnd w i + ∑ m ∈ Ioc i j, w m := by
    rw [staircaseEnd_def, staircaseEnd_def, ← sum_union]
    · congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_Ioc]
      exact ⟨fun hxj ↦ if hxi : x ≤ i then Or.inl hxi else Or.inr ⟨not_le.mp hxi, hxj⟩,
        fun hx ↦ hx.elim (fun h ↦ le_trans h hij.le) (fun h ↦ h.2)⟩
    · rw [disjoint_left]
      intro x hxi hxj
      exact not_lt_of_ge (mem_filter.mp hxi).2 (mem_Ioc.mp hxj).1
  have hlow : (i.1 + 1) * w i ≤ staircaseEnd w i := by
    rw [staircaseEnd_def]
    have hcard : (univ.filter (· ≤ i)).card = i.1 + 1 := by
      have heq : univ.filter (· ≤ i) = Iic i := by ext x; simp
      rw [heq, Fin.card_Iic]
    calc
      (i.1 + 1) * w i = ∑ _x ∈ univ.filter (· ≤ i), w i := by
        rw [sum_const, hcard, smul_eq_mul]
      _ ≤ ∑ x ∈ univ.filter (· ≤ i), w x :=
        sum_le_sum fun x hx ↦ hant (mem_filter.mp hx).2
  have hhigh : ∑ m ∈ Ioc i j, w m ≤ (j.1 - i.1) * w i := by
    have hcard : (Ioc i j).card = j.1 - i.1 := by simp [Fin.card_Ioc]
    calc
      ∑ m ∈ Ioc i j, w m ≤ ∑ _m ∈ Ioc i j, w i :=
        sum_le_sum fun m hm ↦ hant (mem_Ioc.mp hm).1.le
      _ = (j.1 - i.1) * w i := by rw [sum_const, hcard, smul_eq_mul]
  have hd_pos : 0 < j.1 - i.1 := Nat.sub_pos_of_lt hij
  have hj_eq : j.1 = i.1 + (j.1 - i.1) := (Nat.add_sub_of_le hij.le).symm
  have hwi_pos : 0 < w i := hw.1 i
  have hstep1 : i.1 * ∑ m ∈ Ioc i j, w m ≤ i.1 * ((j.1 - i.1) * w i) :=
    Nat.mul_le_mul_left i.1 hhigh
  have hstep2 : (j.1 - i.1) * ((i.1 + 1) * w i) ≤ (j.1 - i.1) * staircaseEnd w i :=
    Nat.mul_le_mul_left (j.1 - i.1) hlow
  have hstrict : i.1 * ((j.1 - i.1) * w i) < (j.1 - i.1) * ((i.1 + 1) * w i) := by
    have hident : i.1 * ((j.1 - i.1) * w i) + (j.1 - i.1) * w i =
        (j.1 - i.1) * ((i.1 + 1) * w i) := by ring
    have hpos_term : 0 < (j.1 - i.1) * w i := Nat.mul_pos hd_pos hwi_pos
    omega
  rw [hsplit, Nat.mul_add]
  conv_rhs => rw [hj_eq, Nat.add_mul]
  omega

/-- For a non-increasing staircase profile, the partial rates `R_ℓ = ℓ / n_ℓ` are strictly
increasing (`R_0 < R_1 < ... < R_{k-1}`). -/
theorem partialRate_strictMono {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (hant : Antitone w) :
    StrictMono (partialRate w) := by
  intro i j hij
  rw [partialRate_def, partialRate_def]
  have hni : (0 : ℝ) < staircaseEnd w i := Nat.cast_pos.mpr (staircaseEnd_pos hw i)
  have hnj : (0 : ℝ) < staircaseEnd w j := Nat.cast_pos.mpr (staircaseEnd_pos hw j)
  rw [div_lt_div_iff₀ hni hnj]
  exact_mod_cast mul_staircaseEnd_lt_mul_staircaseEnd hw hant hij

/-- Every partial rate `R_ℓ` of a non-increasing staircase profile is strictly less than the
overall code rate `k / n`. -/
theorem partialRate_lt_rate {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) (hant : Antitone w) (ℓ : Fin k) :
    partialRate w ℓ < (k : ℝ) / (n : ℝ) := by
  have hk : 0 < k := Fin.pos ℓ
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  have hℓ_le : ℓ ≤ last := Nat.le_pred_of_lt ℓ.2
  have hle : partialRate w ℓ ≤ partialRate w last :=
    (partialRate_strictMono hw hant).monotone hℓ_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (staircaseEnd_pos hw ℓ)
    (staircaseEnd_le_length hw ℓ))
  refine lt_of_le_of_lt hle ?_
  rw [partialRate_def, staircaseEnd_last hk hw, div_lt_div_iff_of_pos_right hn_pos]
  exact_mod_cast Nat.sub_lt hk Nat.one_pos

end Profiles

/-! ### Staircase generator matrices -/

section StaircaseMatrices

/-- A `k × n` binary matrix `G` is a **staircase generator matrix** with profile `w` if on each
row `ℓ`, entries in columns `[staircaseStart w ℓ, staircaseEnd w ℓ)` equal `1` and entries in
columns `≥ staircaseEnd w ℓ` equal `0`. -/
def IsStaircaseMatrix {n k : ℕ} (w : Fin k → ℕ) (G : Matrix (Fin k) (Fin n) (ZMod 2)) : Prop :=
  ∀ (ℓ : Fin k) (c : Fin n),
    (staircaseStart w ℓ ≤ c.1 ∧ c.1 < staircaseEnd w ℓ → G ℓ c = 1) ∧
    (staircaseEnd w ℓ ≤ c.1 → G ℓ c = 0)

/-- Definitional unfolding of `IsStaircaseMatrix`. -/
lemma isStaircaseMatrix_def {n k : ℕ} (w : Fin k → ℕ) (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    IsStaircaseMatrix w G =
      ∀ (ℓ : Fin k) (c : Fin n),
        (staircaseStart w ℓ ≤ c.1 ∧ c.1 < staircaseEnd w ℓ → G ℓ c = 1) ∧
        (staircaseEnd w ℓ ≤ c.1 → G ℓ c = 0) := rfl

/-- Evaluation of a staircase generator matrix on the `ℓ`-th staircase block. -/
theorem IsStaircaseMatrix.apply_staircase {n k : ℕ} {w : Fin k → ℕ}
    {G : Matrix (Fin k) (Fin n) (ZMod 2)} (hG : IsStaircaseMatrix w G)
    (ℓ : Fin k) (c : Fin n) (hlo : staircaseStart w ℓ ≤ c.1) (hhi : c.1 < staircaseEnd w ℓ) :
    G ℓ c = 1 :=
  (hG ℓ c).1 ⟨hlo, hhi⟩

/-- Evaluation of a staircase generator matrix strictly to the right of the `ℓ`-th staircase. -/
theorem IsStaircaseMatrix.apply_right {n k : ℕ} {w : Fin k → ℕ}
    {G : Matrix (Fin k) (Fin n) (ZMod 2)} (hG : IsStaircaseMatrix w G)
    (ℓ : Fin k) (c : Fin n) (hhi : staircaseEnd w ℓ ≤ c.1) :
    G ℓ c = 0 :=
  (hG ℓ c).2 hhi

/-- Selecting the first column of each staircase extracts a `k × k` lower-triangular submatrix
with `1`s on the diagonal. -/
def staircasePivotCol {n k : ℕ} {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w) (ℓ : Fin k) :
    Fin n :=
  ⟨staircaseStart w ℓ, by
    have h1 := hw.1 ℓ
    have h2 := staircaseEnd_le_length hw ℓ
    rw [staircaseEnd_eq_start_add] at h2
    omega⟩

/-- Underlying column index of `staircasePivotCol hw ℓ`. -/
@[simp]
theorem val_staircasePivotCol {n k : ℕ} {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w)
    (ℓ : Fin k) :
    (staircasePivotCol hw ℓ).1 = staircaseStart w ℓ := rfl

/-- The `k × k` pivot submatrix of a staircase generator matrix is lower triangular with `1`s on
the diagonal, hence has determinant `1`. -/
theorem IsStaircaseMatrix.det_pivotSubmatrix {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hG : IsStaircaseMatrix w G) :
    (G.submatrix id (staircasePivotCol hw)).det = 1 := by
  let L : Matrix (Fin k) (Fin k) (ZMod 2) := G.submatrix id (staircasePivotCol hw)
  have htri : L.IsLowerTriangular := by
    intro r c (hrc : r < c)
    apply hG.apply_right r (staircasePivotCol hw c)
    exact staircaseEnd_le_staircaseStart w hrc
  refine (Matrix.det_of_isLowerTriangular L htri).trans ?_
  apply prod_eq_one
  intro i _
  apply hG.apply_staircase i (staircasePivotCol hw i) le_rfl
  rw [staircaseEnd_eq_start_add]
  exact Nat.lt_add_of_pos_right (hw.1 i)

/-- The rows of any staircase generator matrix are linearly independent over `ZMod 2`. -/
theorem IsStaircaseMatrix.linearIndependent_rows {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hG : IsStaircaseMatrix w G) :
    LinearIndependent (ZMod 2) G.row := by
  rw [Fintype.linearIndependent_iff]
  intro u hu
  have hmul : u ᵥ* G.submatrix id (staircasePivotCol hw) = 0 := by
    ext j
    have hj := congr_fun hu (staircasePivotCol hw j)
    simpa [Matrix.vecMul, dotProduct] using hj
  have hunit : IsUnit (G.submatrix id (staircasePivotCol hw)) := by
    rw [Matrix.isUnit_iff_isUnit_det, hG.det_pivotSubmatrix hw]
    exact isUnit_one
  obtain ⟨invL, hinvL⟩ := hunit.exists_right_inv
  have hu0 : u = 0 := by
    calc
      u = u ᵥ* 1 := (Matrix.vecMul_one u).symm
      _ = u ᵥ* (G.submatrix id (staircasePivotCol hw) * invL) := by rw [hinvL]
      _ = (u ᵥ* G.submatrix id (staircasePivotCol hw)) ᵥ* invL :=
        (Matrix.vecMul_vecMul u _ _).symm
      _ = 0 := by rw [hmul, Matrix.zero_vecMul]
  intro i
  exact congr_fun hu0 i

/-- The linear code generated by a `k × n` staircase generator matrix has dimension `k`. -/
theorem finrank_generatedBy_of_isStaircaseMatrix {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hG : IsStaircaseMatrix w G) :
    Module.finrank (ZMod 2) G.generatedBy = k := by
  rw [Matrix.finrank_generatedBy, Matrix.rank_eq_finrank_span_row,
    finrank_span_eq_card (hG.linearIndependent_rows hw), Fintype.card_fin]

/-- The Reed–Muller profile `(4, 2, 1, 1)` for `[8, 4]` from Example 1. -/
def rmExampleProfile : Fin 4 → ℕ := ![4, 2, 1, 1]

/-- `rmExampleProfile` is a valid staircase profile of length `8` and dimension `4`. -/
theorem isStaircaseProfile_rmExampleProfile : IsStaircaseProfile 8 4 rmExampleProfile := by
  refine ⟨fun i ↦ ?_, by decide⟩
  fin_cases i <;> decide

/-- Generator matrix `G_RM` of the first-order Reed–Muller code `[8, 4]` from Example 1. -/
def rmExampleGenMatrix : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 => 1
    | 1, 0 | 1, 1 | 1, 4 | 1, 5 => 1
    | 2, 0 | 2, 2 | 2, 4 | 2, 6 => 1
    | 3, _ => 1
    | _, _ => 0

/-- `rmExampleGenMatrix` is a staircase generator matrix with profile `rmExampleProfile`. -/
theorem isStaircaseMatrix_rmExampleGenMatrix :
    IsStaircaseMatrix rmExampleProfile rmExampleGenMatrix := by
  intro ℓ c
  fin_cases ℓ <;> fin_cases c <;> decide

/-- The code generated by `rmExampleGenMatrix` has dimension `4`. -/
theorem finrank_rmExampleGenMatrix :
    Module.finrank (ZMod 2) rmExampleGenMatrix.generatedBy = 4 :=
  finrank_generatedBy_of_isStaircaseMatrix isStaircaseProfile_rmExampleProfile
    isStaircaseMatrix_rmExampleGenMatrix

end StaircaseMatrices

/-! ### Random SGMC ensemble and layer-wise message partition -/

section RandomEnsemble

/-- The **random SGMC ensemble** of profile `w`: the finite type of all `k × n` binary staircase
generator matrices with profile `w`, endowed with the uniform distribution (i.i.d.
$\mathrm{Bernoulli}(1/2)$ entries strictly below the staircase). -/
abbrev StaircaseEnsemble (n k : ℕ) (w : Fin k → ℕ) :=
  {G : Matrix (Fin k) (Fin n) (ZMod 2) // IsStaircaseMatrix w G}

/-- Coordinate positions `(ℓ, c)` strictly below the staircase (`c < staircaseStart w ℓ`). -/
abbrev BelowStaircaseCoord (n k : ℕ) (w : Fin k → ℕ) :=
  {p : Fin k × Fin n // p.2.1 < staircaseStart w p.1}

/-- Canonical bijection between `StaircaseEnsemble n k w` and binary assignments on coordinates
strictly below the staircase. -/
def staircaseEnsembleEquiv {n k : ℕ} (w : Fin k → ℕ) :
    StaircaseEnsemble n k w ≃ (BelowStaircaseCoord n k w → ZMod 2) where
  toFun G p := G.1 p.1.1 p.1.2
  invFun f := ⟨Matrix.of fun ℓ c ↦
    if h : c.1 < staircaseStart w ℓ then f ⟨(ℓ, c), h⟩
    else if c.1 < staircaseEnd w ℓ then 1 else 0, by
    intro ℓ c
    constructor
    · rintro ⟨hlo, hhi⟩
      have hhi' : c.1 < staircaseStart w ℓ + w ℓ := by rwa [← staircaseEnd_eq_start_add]
      simp [Matrix.of_apply, not_lt.mpr hlo, hhi']
    · intro hhi
      have hlo : ¬ c.1 < staircaseStart w ℓ := by
        rw [staircaseEnd_eq_start_add] at hhi
        omega
      have hhi' : ¬ c.1 < staircaseStart w ℓ + w ℓ := by
        rw [← staircaseEnd_eq_start_add]
        exact not_lt.mpr hhi
      simp [Matrix.of_apply, hlo, hhi']⟩
  left_inv G := by
    ext ℓ c
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · rfl
    · exact (G.2.apply_staircase ℓ c (not_lt.mp h1) h2).symm
    · exact (G.2.apply_right ℓ c (not_lt.mp h2)).symm
  right_inv f := by
    ext ⟨⟨ℓ, c⟩, h⟩
    simp [Matrix.of_apply, h]

/-- `Fintype` instance on `StaircaseEnsemble n k w` transported from
`BelowStaircaseCoord n k w`. -/
noncomputable instance instFintypeStaircaseEnsemble {n k : ℕ} (w : Fin k → ℕ) :
    Fintype (StaircaseEnsemble n k w) :=
  Fintype.ofEquiv (BelowStaircaseCoord n k w → ZMod 2) (staircaseEnsembleEquiv w).symm

/-- `StaircaseEnsemble n k w` is nonempty for every profile `w`. -/
instance instNonemptyStaircaseEnsemble {n k : ℕ} (w : Fin k → ℕ) :
    Nonempty (StaircaseEnsemble n k w) :=
  ⟨(staircaseEnsembleEquiv w).symm (fun _ ↦ 0)⟩

/-- Cardinality of `StaircaseEnsemble n k w` equals
`2 ^ Fintype.card (BelowStaircaseCoord n k w)`. -/
theorem card_staircaseEnsemble {n k : ℕ} (w : Fin k → ℕ) :
    Fintype.card (StaircaseEnsemble n k w) = 2 ^ Fintype.card (BelowStaircaseCoord n k w) := by
  rw [Fintype.card_congr (staircaseEnsembleEquiv w), Fintype.card_fun, ZMod.card]

/-- Subset $\mathcal{U}_\ell \subseteq \mathbb{F}_2^k$ of messages whose rightmost `1` is at
position `ℓ`. -/
def rightmostOneSet {k : ℕ} (ℓ : Fin k) : Finset (Fin k → ZMod 2) :=
  univ.filter fun u ↦ u ℓ = 1 ∧ ∀ i : Fin k, ℓ < i → u i = 0

/-- Every nonzero binary vector `u ≠ 0` belongs to `rightmostOneSet ℓ` for a unique `ℓ`. -/
theorem existsUnique_rightmostOneSet {k : ℕ} {u : Fin k → ZMod 2} (hu : u ≠ 0) :
    ∃! ℓ : Fin k, u ∈ rightmostOneSet ℓ := by
  have hex : ∃ i : Fin k, u i ≠ 0 := Function.ne_iff.mp hu
  let S : Finset (Fin k) := univ.filter fun i ↦ u i ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let ℓ := S.max' hS
  have hℓ_mem : u ℓ ≠ 0 := (mem_filter.mp (S.max'_mem hS)).2
  have hℓ_one : u ℓ = 1 := by
    have hcases : u ℓ = 0 ∨ u ℓ = 1 := by
      generalize u ℓ = x
      fin_cases x <;> [left; right] <;> rfl
    exact hcases.resolve_left hℓ_mem
  have hℓ_right : ∀ i : Fin k, ℓ < i → u i = 0 := by
    intro i hi
    by_contra hne
    have hiS : i ∈ S := mem_filter.mpr ⟨mem_univ _, hne⟩
    exact not_lt_of_ge (S.le_max' i hiS) hi
  refine ⟨ℓ, mem_filter.mpr ⟨mem_univ _, hℓ_one, hℓ_right⟩, ?_⟩
  intro ℓ' hℓ'
  rcases mem_filter.mp hℓ' with ⟨_, h1', hr'⟩
  rcases lt_trichotomy ℓ' ℓ with hlt | rfl | hgt
  · have : u ℓ = 0 := hr' ℓ hlt
    rw [hℓ_one] at this
    exact absurd this one_ne_zero
  · rfl
  · have : u ℓ' = 0 := hℓ_right ℓ' hgt
    rw [h1'] at this
    exact absurd this one_ne_zero

/-- The cardinality of $\mathcal{U}_\ell$ is $2^\ell$. -/
theorem card_rightmostOneSet {k : ℕ} (ℓ : Fin k) :
    (rightmostOneSet ℓ).card = 2 ^ ℓ.1 := by
  let e : {u : Fin k → ZMod 2 // u ∈ rightmostOneSet ℓ} ≃ (Fin ℓ.1 → ZMod 2) :=
    { toFun := fun u i ↦ u.1 ⟨i.1, lt_trans i.2 ℓ.2⟩
      invFun := fun v ↦ ⟨fun j ↦
        if hj : j.1 < ℓ.1 then v ⟨j.1, hj⟩ else if j = ℓ then 1 else 0, by
        simp only [rightmostOneSet, mem_filter, mem_univ, true_and]
        refine ⟨by simp, fun i hi ↦ ?_⟩
        have h1 : ¬ i.1 < ℓ.1 := not_lt.mpr hi.le
        have h2 : i ≠ ℓ := hi.ne'
        simp [h1, h2]⟩
      left_inv := fun u ↦ by
        ext j
        rcases mem_filter.mp u.2 with ⟨_, h1, hr⟩
        rcases lt_trichotomy j ℓ with hlt | rfl | hgt
        · simp [Fin.lt_def.mp hlt]
        · simp [h1]
        · have h1' : ¬ j.1 < ℓ.1 := not_lt.mpr (Fin.le_def.mp hgt.le)
          simp [h1', hgt.ne', hr j hgt]
      right_inv := fun v ↦ by
        ext i
        simp [i.2] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Support condition for a codeword `c` to lie in layer `ℓ`: `c` is `1` on
`[staircaseStart w ℓ, staircaseEnd w ℓ)` and `0` on `[staircaseEnd w ℓ, n)`. -/
def IsLayerCodeword {n k : ℕ} (w : Fin k → ℕ) (ℓ : Fin k) (c : Fin n → ZMod 2) : Prop :=
  (∀ j : Fin n, staircaseStart w ℓ ≤ j.1 → j.1 < staircaseEnd w ℓ → c j = 1) ∧
  (∀ j : Fin n, staircaseEnd w ℓ ≤ j.1 → c j = 0)

/-- Deterministically constructed codeword `u ᵥ* G` belongs to `IsLayerCodeword w ℓ` whenever
`u ∈ rightmostOneSet ℓ` and `G` is a staircase generator matrix. -/
theorem isLayerCodeword_vecMul {n k : ℕ} {w : Fin k → ℕ}
    {G : Matrix (Fin k) (Fin n) (ZMod 2)} (hG : IsStaircaseMatrix w G)
    {ℓ : Fin k} {u : Fin k → ZMod 2} (hu : u ∈ rightmostOneSet ℓ) :
    IsLayerCodeword w ℓ (u ᵥ* G) := by
  rcases mem_filter.mp hu with ⟨_, hu_eq, hu_right⟩
  constructor
  · intro j hlo hhi
    simp only [Matrix.vecMul, dotProduct]
    rw [sum_eq_single ℓ]
    · rw [hu_eq, one_mul, hG.apply_staircase ℓ j hlo hhi]
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hj : staircaseEnd w i ≤ j.1 :=
          le_trans (staircaseEnd_le_staircaseStart w hlt) hlo
        rw [hG.apply_right i j hj, mul_zero]
      · rw [hu_right i hgt, zero_mul]
    · intro hmem
      exact absurd (mem_univ ℓ) hmem
  · intro j hhi
    simp only [Matrix.vecMul, dotProduct]
    apply sum_eq_zero
    intro i _
    rcases le_or_gt i ℓ with hle | hgt
    · have hj : staircaseEnd w i ≤ j.1 := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hhi
        · exact le_trans (staircaseEnd_le_staircaseStart w hlt)
            (le_trans (by rw [staircaseEnd_eq_start_add]; omega) hhi)
      rw [hG.apply_right i j hj, mul_zero]
    · rw [hu_right i hgt, zero_mul]

/-- **Layer codeword distribution theorem**: for any fixed `u ∈ rightmostOneSet ℓ` and any
target vector `c : Fin n → ZMod 2`, the number of ensemble matrices `G ∈ StaircaseEnsemble n k w`
such that `u ᵥ* G.1 = c` equals
`2 ^ (Fintype.card (BelowStaircaseCoord n k w) - staircaseStart w ℓ)` when `IsLayerCodeword w ℓ c`,
and `0` otherwise. -/
theorem card_staircaseEnsemble_vecMul_eq {n k : ℕ} {w : Fin k → ℕ}
    (hw : IsStaircaseProfile n k w) {ℓ : Fin k} {u : Fin k → ZMod 2}
    (hu : u ∈ rightmostOneSet ℓ) (c : Fin n → ZMod 2) :
    (univ.filter fun G : StaircaseEnsemble n k w ↦ u ᵥ* G.1 = c).card =
      @ite _ (IsLayerCodeword w ℓ c) (Classical.propDecidable _)
        (2 ^ (Fintype.card (BelowStaircaseCoord n k w) - staircaseStart w ℓ)) 0 := by
  classical
  split_ifs with hc
  · rcases mem_filter.mp hu with ⟨_, hu_eq, hu_right⟩
    let LCoord := {p : BelowStaircaseCoord n k w // p.1.1 = ℓ}
    let RCoord := {p : BelowStaircaseCoord n k w // p.1.1 ≠ ℓ}
    have hcard_L : Fintype.card LCoord = staircaseStart w ℓ := by
      let eL : LCoord ≃ Fin (staircaseStart w ℓ) :=
        { toFun := fun p ↦ ⟨p.1.1.2.1, by
            have hp : p.1.1.1 = ℓ := p.2
            have hlt : p.1.1.2.1 < staircaseStart w p.1.1.1 := p.1.2
            rwa [hp] at hlt⟩
          invFun := fun i ↦ ⟨⟨(ℓ, ⟨i.1, lt_of_lt_of_le i.2
            (by
              have := staircaseEnd_le_length hw ℓ
              rw [staircaseEnd_eq_start_add] at this
              omega)⟩),
            i.2⟩, rfl⟩
          left_inv := fun p ↦ by
            rcases p with ⟨⟨⟨r, col⟩, hcol⟩, hr⟩
            subst hr
            rfl
          right_inv := fun i ↦ by ext; rfl }
      rw [Fintype.card_congr eL, Fintype.card_fin]
    have hcard_sum : Fintype.card RCoord + staircaseStart w ℓ =
        Fintype.card (BelowStaircaseCoord n k w) := by
      have hcpl := Fintype.card_subtype_compl (fun p : BelowStaircaseCoord n k w ↦ p.1.1 = ℓ)
      change Fintype.card RCoord =
        Fintype.card (BelowStaircaseCoord n k w) - Fintype.card LCoord at hcpl
      have hle : Fintype.card LCoord ≤ Fintype.card (BelowStaircaseCoord n k w) :=
        Fintype.card_subtype_le _
      omega
    let eFib : {G : StaircaseEnsemble n k w // u ᵥ* G.1 = c} ≃ (RCoord → ZMod 2) :=
      { toFun := fun G q ↦ (staircaseEnsembleEquiv w G.1) q.1
        invFun := fun g ↦
          let f : BelowStaircaseCoord n k w → ZMod 2 := fun p ↦
            if hp : p.1.1 = ℓ then
              c p.1.2 - ∑ i ∈ (univ.filter (· < ℓ)).attach,
                u i.1 * (if hi : p.1.2.1 < staircaseStart w i.1 then
                  g ⟨⟨(i.1, p.1.2), hi⟩, ne_of_lt (mem_filter.mp i.2).2⟩
                  else if p.1.2.1 < staircaseEnd w i.1 then 1 else 0)
            else g ⟨p, hp⟩
          ⟨(staircaseEnsembleEquiv w).symm f, by
            ext j
            by_cases hj_lo : j.1 < staircaseStart w ℓ
            · simp only [Matrix.vecMul, dotProduct]
              have hsplit : ∑ i : Fin k, u i * ((staircaseEnsembleEquiv w).symm f).1 i j =
                  u ℓ * ((staircaseEnsembleEquiv w).symm f).1 ℓ j +
                  ∑ i ∈ univ.filter (· < ℓ), u i * ((staircaseEnsembleEquiv w).symm f).1 i j := by
                rw [← sum_filter_add_sum_filter_not univ (· < ℓ)]
                have hge : ∑ i ∈ univ.filter (fun x ↦ ¬ x < ℓ),
                    u i * ((staircaseEnsembleEquiv w).symm f).1 i j =
                    u ℓ * ((staircaseEnsembleEquiv w).symm f).1 ℓ j := by
                  rw [sum_eq_single ℓ]
                  · intro i hi hne
                    have hgt : ℓ < i := lt_of_le_of_ne (not_lt.mp (mem_filter.mp hi).2) hne.symm
                    rw [hu_right i hgt, zero_mul]
                  · intro hmem
                    exact absurd (mem_filter.mpr ⟨mem_univ ℓ, lt_irrefl ℓ⟩) hmem
                rw [hge, add_comm]
              rw [hsplit, hu_eq, one_mul]
              have hGℓ : ((staircaseEnsembleEquiv w).symm f).1 ℓ j = f ⟨(ℓ, j), hj_lo⟩ := by
                simp [staircaseEnsembleEquiv, Matrix.of_apply, hj_lo]
              rw [hGℓ]
              simp only [f, ↓reduceDIte]
              have hsum_eq : ∑ i ∈ univ.filter (· < ℓ),
                  u i * ((staircaseEnsembleEquiv w).symm f).1 i j =
                  ∑ i ∈ (univ.filter (· < ℓ)).attach, u i.1 *
                    (if hi : j.1 < staircaseStart w i.1 then
                      g ⟨⟨(i.1, j), hi⟩, ne_of_lt (mem_filter.mp i.2).2⟩
                    else if j.1 < staircaseEnd w i.1 then 1 else 0) := by
                rw [← sum_attach (univ.filter (· < ℓ))
                  (fun i ↦ u i * ((staircaseEnsembleEquiv w).symm f).1 i j)]
                refine sum_congr rfl fun i _ ↦ ?_
                have hne : i.1 ≠ ℓ := ne_of_lt (mem_filter.mp i.2).2
                simp [staircaseEnsembleEquiv, Matrix.of_apply, f, hne]
              rw [hsum_eq, sub_add_cancel]
            · have hlayer := isLayerCodeword_vecMul ((staircaseEnsembleEquiv w).symm f).2 hu
              by_cases hj_mid : j.1 < staircaseEnd w ℓ
              · rw [hlayer.1 j (not_lt.mp hj_lo) hj_mid, hc.1 j (not_lt.mp hj_lo) hj_mid]
              · rw [hlayer.2 j (not_lt.mp hj_mid), hc.2 j (not_lt.mp hj_mid)]⟩
        left_inv := fun G ↦ by
          ext r j
          by_cases hj : j.1 < staircaseStart w r
          · by_cases hr : r = ℓ
            · subst hr
              have hc_eq := congr_fun G.2 j
              simp only [Matrix.vecMul, dotProduct] at hc_eq
              have hsplit : ∑ i : Fin k, u i * G.1.1 i j =
                  G.1.1 r j + ∑ i ∈ univ.filter (· < r), u i * G.1.1 i j := by
                rw [← sum_filter_add_sum_filter_not univ (· < r)]
                have hge : ∑ i ∈ univ.filter (fun x ↦ ¬ x < r), u i * G.1.1 i j = G.1.1 r j := by
                  rw [sum_eq_single r]
                  · rw [hu_eq, one_mul]
                  · intro i hi hne
                    have hgt : r < i := lt_of_le_of_ne (not_lt.mp (mem_filter.mp hi).2) hne.symm
                    rw [hu_right i hgt, zero_mul]
                  · intro hmem
                    exact absurd (mem_filter.mpr ⟨mem_univ r, lt_irrefl r⟩) hmem
                rw [hge, add_comm]
              rw [hsplit] at hc_eq
              simp only [staircaseEnsembleEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
                Matrix.of_apply, hj, ↓reduceDIte]
              have hsum_eq : ∑ i ∈ (univ.filter (· < r)).attach, u i.1 *
                  (if hi : j.1 < staircaseStart w i.1 then G.1.1 i.1 j
                  else if j.1 < staircaseEnd w i.1 then 1 else 0) =
                  ∑ i ∈ univ.filter (· < r), u i * G.1.1 i j := by
                rw [← sum_attach (univ.filter (· < r)) (fun i ↦ u i * G.1.1 i j)]
                refine sum_congr rfl fun i _ ↦ ?_
                congr 1
                split_ifs with h1 h2
                · rfl
                · exact (G.1.2.apply_staircase i.1 j (not_lt.mp h1) h2).symm
                · exact (G.1.2.apply_right i.1 j (not_lt.mp h2)).symm
              rw [hsum_eq, ← hc_eq, add_sub_cancel_right]
            · simp [staircaseEnsembleEquiv, Matrix.of_apply, hj, hr]
          · by_cases hj2 : j.1 < staircaseEnd w r
            · simp only [staircaseEnsembleEquiv, Equiv.coe_fn_symm_mk, Matrix.of_apply, hj,
                ↓reduceDIte, hj2]
              exact (G.1.2.apply_staircase r j (not_lt.mp hj) hj2).symm
            · simp only [staircaseEnsembleEquiv, Equiv.coe_fn_symm_mk, Matrix.of_apply, hj,
                ↓reduceDIte, hj2]
              exact (G.1.2.apply_right r j (not_lt.mp hj2)).symm
        right_inv := fun g ↦ by
          ext ⟨⟨⟨r, j⟩, hj_lt⟩, hr_ne⟩
          simp [staircaseEnsembleEquiv, Matrix.of_apply, hj_lt, hr_ne] }
    rw [← Fintype.card_subtype, Fintype.card_congr eFib, Fintype.card_fun, ZMod.card,
      Nat.eq_sub_of_add_eq hcard_sum]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro G _ hG
    apply hc
    rw [← hG]
    exact isLayerCodeword_vecMul G.2 hu

end RandomEnsemble

/-! ### Nearly uniform (NU) staircase profiles -/

section NearlyUniformProfile

/-- The **nearly uniform (NU) staircase profile** of length `n`, dimension `k`, and initial
staircase width `w₀` (Definition 3): `w 0 = w₀` and the remaining `n - w₀` columns are divided
as evenly as possible into `q + 1` (`r` times) and `q` (`k - 1 - r` times), where
`q = (n - w₀) / (k - 1)` and `r = (n - w₀) % (k - 1)`. -/
def nuProfile (n k w₀ : ℕ) : Fin k → ℕ := fun ℓ ↦
  if ℓ.1 = 0 then w₀
  else
    let q := (n - w₀) / (k - 1)
    let r := (n - w₀) % (k - 1)
    if ℓ.1 - 1 < r then q + 1 else q

/-- Definitional unfolding of `nuProfile`. -/
lemma nuProfile_def (n k w₀ : ℕ) :
    nuProfile n k w₀ = fun ℓ : Fin k ↦
      if ℓ.1 = 0 then w₀
      else
        let q := (n - w₀) / (k - 1)
        let r := (n - w₀) % (k - 1)
        if ℓ.1 - 1 < r then q + 1 else q := rfl

/-- The sum of the entries of `nuProfile n k w₀` equals `n` whenever `2 ≤ k` and `w₀ ≤ n`. -/
theorem sum_nuProfile {n k w₀ : ℕ} (hk : 2 ≤ k) (hw₀ : w₀ ≤ n) :
    ∑ ℓ : Fin k, nuProfile n k w₀ ℓ = n := by
  have hk1 : 0 < k - 1 := by omega
  let q := (n - w₀) / (k - 1)
  let r := (n - w₀) % (k - 1)
  have hr_lt : r < k - 1 := Nat.mod_lt _ hk1
  have hdiv : (k - 1) * q + r = n - w₀ := Nat.div_add_mod (n - w₀) (k - 1)
  let zeroFin : Fin k := ⟨0, by omega⟩
  rw [← add_sum_erase univ (nuProfile n k w₀) (mem_univ zeroFin)]
  have h0 : nuProfile n k w₀ zeroFin = w₀ := by simp [nuProfile_def, zeroFin]
  have hrest : ∑ ℓ ∈ univ.erase zeroFin, nuProfile n k w₀ ℓ =
      (∑ ℓ ∈ (univ.erase zeroFin).filter (fun ℓ ↦ ℓ.1 - 1 < r), (q + 1)) +
      (∑ ℓ ∈ (univ.erase zeroFin).filter (fun ℓ ↦ ¬ ℓ.1 - 1 < r), q) := by
    rw [← sum_filter_add_sum_filter_not (univ.erase zeroFin) (fun ℓ ↦ ℓ.1 - 1 < r)]
    congr 1
    · refine sum_congr rfl fun ℓ hℓ ↦ ?_
      have hne : ℓ.1 ≠ 0 := by
        intro h0'
        apply (mem_erase.mp (mem_filter.mp hℓ).1).1
        ext
        exact h0'
      have hlt : ℓ.1 - 1 < r := (mem_filter.mp hℓ).2
      simp [nuProfile_def, q, r, hne, hlt]
    · refine sum_congr rfl fun ℓ hℓ ↦ ?_
      have hne : ℓ.1 ≠ 0 := by
        intro h0'
        apply (mem_erase.mp (mem_filter.mp hℓ).1).1
        ext
        exact h0'
      have hlt : ¬ ℓ.1 - 1 < r := (mem_filter.mp hℓ).2
      simp [nuProfile_def, q, r, hne, hlt]
  have hcard1 : ((univ.erase zeroFin).filter (fun ℓ ↦ ℓ.1 - 1 < r)).card = r := by
    let e1 : {ℓ : Fin k // ℓ ∈ (univ.erase zeroFin).filter (fun ℓ ↦ ℓ.1 - 1 < r)} ≃ Fin r :=
      { toFun := fun ℓ ↦ ⟨ℓ.1.1 - 1, (mem_filter.mp ℓ.2).2⟩
        invFun := fun i ↦ ⟨⟨i.1 + 1, by omega⟩, by
          simp only [mem_filter, mem_erase, ne_eq, Fin.ext_iff, zeroFin, mem_univ, and_true]
          refine ⟨by omega, by omega⟩⟩
        left_inv := fun ℓ ↦ by
          have hne : ℓ.1.1 ≠ 0 := by
            intro h0'
            apply (mem_erase.mp (mem_filter.mp ℓ.2).1).1
            ext
            exact h0'
          ext
          dsimp
          omega
        right_inv := fun i ↦ by ext; dsimp }
    rw [← Fintype.card_coe, Fintype.card_congr e1, Fintype.card_fin]
  have hcard2 : ((univ.erase zeroFin).filter (fun ℓ ↦ ¬ ℓ.1 - 1 < r)).card = k - 1 - r := by
    have htot := card_filter_add_card_filter_not (s := univ.erase zeroFin) (fun ℓ ↦ ℓ.1 - 1 < r)
    rw [card_erase_of_mem (mem_univ zeroFin), card_univ, Fintype.card_fin, hcard1] at htot
    omega
  rw [h0, hrest, sum_const, sum_const, hcard1, hcard2, smul_eq_mul, smul_eq_mul]
  have hmul : r * (q + 1) + (k - 1 - r) * q = (k - 1) * q + r := by
    have h1 : r + (k - 1 - r) = k - 1 := Nat.add_sub_of_le hr_lt.le
    calc
      r * (q + 1) + (k - 1 - r) * q = (r + (k - 1 - r)) * q + r := by ring
      _ = (k - 1) * q + r := by rw [h1]
  omega

/-- `nuProfile n k w₀` is a valid staircase profile whenever `2 ≤ k`, `1 ≤ w₀`, and
`w₀ + (k - 1) ≤ n`. -/
theorem isStaircaseProfile_nuProfile {n k w₀ : ℕ} (hk : 2 ≤ k) (hw₀_pos : 1 ≤ w₀)
    (hw₀_hi : w₀ + (k - 1) ≤ n) :
    IsStaircaseProfile n k (nuProfile n k w₀) := by
  refine ⟨fun ℓ ↦ ?_, sum_nuProfile hk (by omega)⟩
  simp only [nuProfile_def]
  split_ifs with h0 hr
  · exact hw₀_pos
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-- `nuProfile n k w₀` is non-increasing (`w 0 ≥ w 1 ≥ ... ≥ w (k-1)`) whenever `2 ≤ k` and
`n ≤ k * w₀` (equivalently `w₀ ≥ ⌈n / k⌉`). -/
theorem antitone_nuProfile {n k w₀ : ℕ} (hk : 2 ≤ k) (hw₀_ceil : n ≤ k * w₀) :
    Antitone (nuProfile n k w₀) := by
  intro i j hij
  have hk1 : 0 < k - 1 := by omega
  have hkw : (k - 1) * w₀ = k * w₀ - w₀ := Nat.sub_one_mul k w₀
  have hq : (n - w₀) / (k - 1) ≤ w₀ :=
    Nat.div_le_of_le_mul (by omega)
  have hq1 : (n - w₀) % (k - 1) > 0 → (n - w₀) / (k - 1) + 1 ≤ w₀ := by
    intro hrem
    have hdiv := Nat.div_add_mod (n - w₀) (k - 1)
    by_contra hgt
    have hge : w₀ ≤ (n - w₀) / (k - 1) := by omega
    have hmul : (k - 1) * w₀ ≤ (k - 1) * ((n - w₀) / (k - 1)) := Nat.mul_le_mul_left _ hge
    omega
  by_cases hi : i.1 = 0
  · by_cases hj : j.1 = 0
    · simp [nuProfile_def, hi, hj]
    · simp only [nuProfile_def, hi, hj, ↓reduceIte]
      split_ifs with hr
      · exact hq1 (by omega)
      · exact hq
  · have hj : j.1 ≠ 0 := by
      have : i.1 ≤ j.1 := hij
      omega
    simp only [nuProfile_def, hi, hj, ↓reduceIte]
    by_cases hri : i.1 - 1 < (n - w₀) % (k - 1)
    · by_cases hrj : j.1 - 1 < (n - w₀) % (k - 1)
      · simp [hri, hrj]
      · simp [hri, hrj]
    · have hrj : ¬ j.1 - 1 < (n - w₀) % (k - 1) := by
        have : i.1 ≤ j.1 := hij
        omega
      simp [hri, hrj]

end NearlyUniformProfile

end Papers.arxiv_2402_16245
