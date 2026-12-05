module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Masáková, Edita Pelantová,
   "Periodicity and pure periodicity in alternate base systems", arXiv:2402.01367v1,
   https://arxiv.org/abs/2402.01367v1, DOI: https://doi.org/10.1007/s40993-024-00542-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.CantorAdmissibility

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Alternate Base Numeration Systems, Block Digits, and Periodicity Sets

This module develops `p`-periodic alternate base numeration systems, cyclic shifts, grouped block
digits, and the finiteness and periodicity sets (`Fin(B)`, `Per(B)`, `fin(B)`, `ℕ_B`), Property (F),
and the pure periodicity property (PP) with supremum `γ(B)` for Sections 2–3 of
`main.tex` (`arXiv:2402.01367`).

## Main declarations

* `Papers.«arxiv-2402.01367».IsAlternateBase`, `Papers.«arxiv-2402.01367».altSeq`,
  `Papers.«arxiv-2402.01367».altShift`, `Papers.«arxiv-2402.01367».altProd`,
  `Papers.«arxiv-2402.01367».IsAlternateBase.hasDivergentProd_altSeq`
* `Papers.«arxiv-2402.01367».altWeightVec`, `Papers.«arxiv-2402.01367».altAlphabet`,
  `Papers.«arxiv-2402.01367».finite_altAlphabet`, `Papers.«arxiv-2402.01367».altBlockDigit`,
  `Papers.«arxiv-2402.01367».sum_range_mul_eq_sum_altBlockDigit`,
  `Papers.«arxiv-2402.01367».isCantorRep_altSeq_iff_hasSum_altBlockDigit`
* `Papers.«arxiv-2402.01367».altFinSet`, `Papers.«arxiv-2402.01367».HasFinitenessProperty`,
  `Papers.«arxiv-2402.01367».altPerSet`, `Papers.«arxiv-2402.01367».HasPurePeriodicity`,
  `Papers.«arxiv-2402.01367».purePeriodicitySup`, `Papers.«arxiv-2402.01367».twoWayFinSet`,
  `Papers.«arxiv-2402.01367».altNatSet`

## Source correspondence

- `main.tex` (`arXiv:2402.01367`), Section 2 (`\label{sec:preli}`),
  Equation (`\eqref{eq:F}`), and Definition 4 (`\label{def:PuPe}`):
  `Papers.«arxiv-2402.01367».IsAlternateBase`, `Papers.«arxiv-2402.01367».altSeq`,
  `Papers.«arxiv-2402.01367».altShift`, `Papers.«arxiv-2402.01367».altProd`,
  `Papers.«arxiv-2402.01367».IsAlternateBase.hasDivergentProd_altSeq`,
  `Papers.«arxiv-2402.01367».altFinSet`, `Papers.«arxiv-2402.01367».HasFinitenessProperty`,
  `Papers.«arxiv-2402.01367».altPerSet`, `Papers.«arxiv-2402.01367».HasPurePeriodicity`,
  `Papers.«arxiv-2402.01367».purePeriodicitySup`, `Papers.«arxiv-2402.01367».twoWayFinSet`,
  `Papers.«arxiv-2402.01367».altNatSet`.
- `main.tex` (`arXiv:2402.01367`), Section 3 (`\label{sec:ThmA}`),
  Equations (`\eqref{eq:uprava}`, `\eqref{eq:Dabeceda}`, `\eqref{eq:v}`, `\eqref{eq:Dabeceda1}`):
  `Papers.«arxiv-2402.01367».altWeightVec`, `Papers.«arxiv-2402.01367».altAlphabet`,
  `Papers.«arxiv-2402.01367».finite_altAlphabet`, `Papers.«arxiv-2402.01367».altBlockDigit`,
  `Papers.«arxiv-2402.01367».sum_range_mul_eq_sum_altBlockDigit`,
  `Papers.«arxiv-2402.01367».isCantorRep_altSeq_iff_hasSum_altBlockDigit`.
-/

@[expose] public section

namespace Papers.arxiv_2402_01367

open Filter Finset Numeration
open scoped Topology

/-! ### Alternate Bases and Cyclic Shifts -/

/-- A vector `B : Fin p → ℝ` is an *alternate base* of period `p` if `1 < B j` for every
`j : Fin p`. -/
def IsAlternateBase {p : ℕ} (B : Fin p → ℝ) : Prop :=
  ∀ j : Fin p, 1 < B j

/-- Definitional expansion of `IsAlternateBase`. -/
theorem isAlternateBase_def {p : ℕ} {B : Fin p → ℝ} :
    IsAlternateBase B ↔ ∀ j : Fin p, 1 < B j := Iff.rfl

@[simp, grind =] theorem isAlternateBase_iff {p : ℕ} {B : Fin p → ℝ} :
    IsAlternateBase B ↔ ∀ j : Fin p, 1 < B j := Iff.rfl

/-- Every component of an alternate base is strictly greater than `1`. -/
theorem IsAlternateBase.one_lt {p : ℕ} {B : Fin p → ℝ} (hB : IsAlternateBase B) (j : Fin p) :
    1 < B j :=
  hB j

/-- Every component of an alternate base is strictly positive. -/
theorem IsAlternateBase.pos {p : ℕ} {B : Fin p → ℝ} (hB : IsAlternateBase B) (j : Fin p) :
    0 < B j :=
  zero_lt_one.trans (hB j)

/-- Every component of an alternate base is nonzero. -/
theorem IsAlternateBase.ne_zero {p : ℕ} {B : Fin p → ℝ} (hB : IsAlternateBase B) (j : Fin p) :
    B j ≠ 0 :=
  (hB.pos j).ne'

/-- Periodic Cantor real base sequence `k ↦ B ⟨k % p, ...⟩` associated with an alternate base
`B : Fin p → ℝ`. -/
def altSeq {p : ℕ} [NeZero p] (B : Fin p → ℝ) (k : ℕ) : ℝ :=
  B ⟨k % p, Nat.mod_lt k (NeZero.pos p)⟩

/-- Definitional expansion of `altSeq`. -/
theorem altSeq_def {p : ℕ} [NeZero p] (B : Fin p → ℝ) (k : ℕ) :
    altSeq B k = B ⟨k % p, Nat.mod_lt k (NeZero.pos p)⟩ := rfl

@[simp, grind =] theorem altSeq_apply {p : ℕ} [NeZero p] (B : Fin p → ℝ) (k : ℕ) :
    altSeq B k = B ⟨k % p, Nat.mod_lt k (NeZero.pos p)⟩ := rfl

/-- Periodicity `altSeq B (k + p) = altSeq B k` of `altSeq B`. -/
theorem altSeq_add_period {p : ℕ} [NeZero p] (B : Fin p → ℝ) (k : ℕ) :
    altSeq B (k + p) = altSeq B k := by
  simp [altSeq_apply, Nat.add_mod_right]

/-- Multi-period periodicity `altSeq B (k + m * p) = altSeq B k`. -/
theorem altSeq_add_mul {p : ℕ} [NeZero p] (B : Fin p → ℝ) (k m : ℕ) :
    altSeq B (k + m * p) = altSeq B k := by
  simp [altSeq_apply, Nat.add_mul_mod_self_right]

/-- Shifting `altSeq B` by a multiple of `p` leaves `altSeq B` invariant. -/
theorem shiftBase_altSeq_mul {p : ℕ} [NeZero p] (B : Fin p → ℝ) (m : ℕ) :
    shiftBase (altSeq B) (m * p) = altSeq B := by
  ext k; simp [altSeq_apply, add_comm (m * p), Nat.add_mul_mod_self_right]

/-- Cyclic rotation `altShift B i` corresponding to shifting `altSeq B` by `i` steps. -/
def altShift {p : ℕ} [NeZero p] (B : Fin p → ℝ) (i : ℕ) : Fin p → ℝ :=
  fun j ↦ B ⟨(i + j.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩

/-- Definitional expansion of `altShift`. -/
theorem altShift_def {p : ℕ} [NeZero p] (B : Fin p → ℝ) (i : ℕ) :
    altShift B i = fun j ↦ B ⟨(i + j.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩ := rfl

@[simp, grind =] theorem altShift_apply {p : ℕ} [NeZero p] (B : Fin p → ℝ) (i : ℕ) (j : Fin p) :
    altShift B i j = B ⟨(i + j.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩ := rfl

@[simp] theorem altShift_zero {p : ℕ} [NeZero p] (B : Fin p → ℝ) : altShift B 0 = B := by
  ext j
  simp [altShift_apply, Nat.mod_eq_of_lt j.isLt]

@[simp] theorem altShift_mul_period {p : ℕ} [NeZero p] (B : Fin p → ℝ) (m : ℕ) :
    altShift B (m * p) = B := by
  ext j
  simp [altShift_apply, add_comm (m * p), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

@[simp] theorem shiftBase_altSeq {p : ℕ} [NeZero p] (B : Fin p → ℝ) (i : ℕ) :
    shiftBase (altSeq B) i = altSeq (altShift B i) := by
  ext k
  simp [shiftBase_apply, altSeq_apply, altShift_apply, Nat.add_mod_mod]

/-- Every alternate base `B : Fin p → ℝ` (`[NeZero p]`) induces a Cantor real base `altSeq B`. -/
theorem IsAlternateBase.isCantorBase_altSeq {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) : IsCantorBase (altSeq B) := by
  rw [isCantorBase_iff]
  intro k
  exact hB ⟨k % p, Nat.mod_lt k (NeZero.pos p)⟩

/-- Cyclic shifts preserve `IsAlternateBase`. -/
theorem IsAlternateBase.altShift {p : ℕ} [NeZero p] {B : Fin p → ℝ} (hB : IsAlternateBase B)
    (i : ℕ) : IsAlternateBase (altShift B i) :=
  fun j ↦ hB ⟨(i + j.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩

/-- Fundamental product `δ = ∏ j : Fin p, B j` of an alternate base `B : Fin p → ℝ`. -/
def altProd {p : ℕ} (B : Fin p → ℝ) : ℝ :=
  ∏ j : Fin p, B j

/-- Definitional expansion of `altProd`. -/
theorem altProd_def {p : ℕ} (B : Fin p → ℝ) : altProd B = ∏ j : Fin p, B j := rfl

/-- Strict lower bound `1 < altProd B` for an alternate base `B` with `[NeZero p]`. -/
theorem IsAlternateBase.one_lt_altProd {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) : 1 < altProd B := by
  rw [altProd_def, ← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ (0 : Fin p))]
  have h1 : 1 ≤ ∏ j ∈ Finset.univ.erase (0 : Fin p), B j :=
    Finset.one_le_prod₀ fun j _ ↦ (hB j).le
  exact (hB 0).trans_le (le_mul_of_one_le_right (hB.pos 0).le h1)

/-- Positivity `0 < altProd B` for an alternate base `B`. -/
theorem IsAlternateBase.altProd_pos {p : ℕ} [NeZero p] {B : Fin p → ℝ} (hB : IsAlternateBase B) :
    0 < altProd B :=
  zero_lt_one.trans hB.one_lt_altProd

/-- Nonvanishing `altProd B ≠ 0` for an alternate base `B`. -/
theorem IsAlternateBase.altProd_ne_zero {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) : altProd B ≠ 0 :=
  hB.altProd_pos.ne'

/-- Cyclic shifts leave `altProd` invariant. -/
@[simp] theorem altProd_altShift {p : ℕ} [NeZero p] (B : Fin p → ℝ) (i : ℕ) :
    altProd (altShift B i) = altProd B := by
  rw [altProd_def, altProd_def]
  have hp : 0 < p := NeZero.pos p
  have him : i % p < p := Nat.mod_lt i hp
  let e : Fin p ≃ Fin p :=
    { toFun := fun j ↦ ⟨(i + j.val) % p, Nat.mod_lt _ hp⟩
      invFun := fun j ↦ ⟨(j.val + (p - i % p)) % p, Nat.mod_lt _ hp⟩
      left_inv := fun j ↦ by
        ext; dsimp
        rw [Nat.mod_add_mod, show i + j.val + (p - i % p) =
          (j.val + p) + p * (i / p) by have := Nat.div_add_mod i p; omega,
          Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      right_inv := fun j ↦ by
        ext; dsimp
        rw [Nat.add_mod_mod, show i + (j.val + (p - i % p)) =
          (j.val + p) + p * (i / p) by have := Nat.div_add_mod i p; omega,
          Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
  exact Fintype.prod_equiv e (altShift B i) B fun _ ↦ rfl

/-- `baseProd (altSeq B) p` equals the full-period product `altProd B`. -/
@[simp] theorem baseProd_altSeq_period {p : ℕ} [NeZero p] (B : Fin p → ℝ) :
    baseProd (altSeq B) p = altProd B := by
  rw [baseProd_def, altProd_def, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [altSeq_apply, Nat.mod_eq_of_lt j.isLt]

/-- `baseProd (altSeq B) (k * p)` equals `(altProd B) ^ k`. -/
@[simp] theorem baseProd_altSeq_mul_period {p : ℕ} [NeZero p] (B : Fin p → ℝ) (k : ℕ) :
    baseProd (altSeq B) (k * p) = (altProd B) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, baseProd_add, shiftBase_altSeq_mul, baseProd_altSeq_period, ih, pow_succ]

/-- Every alternate base `B : Fin p → ℝ` (`[NeZero p]`) satisfies `HasDivergentProd (altSeq B)`. -/
theorem IsAlternateBase.hasDivergentProd_altSeq {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) : HasDivergentProd (altSeq B) := by
  rw [hasDivergentProd_iff, tendsto_atTop_atTop]
  intro M
  have hpow : Tendsto (fun k : ℕ ↦ (altProd B) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hB.one_lt_altProd
  obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_atTop.mp hpow M)
  refine ⟨K * p, fun n hn ↦ ?_⟩
  have hmono : baseProd (altSeq B) (K * p) ≤ baseProd (altSeq B) n :=
    hB.isCantorBase_altSeq.strictMono_baseProd.monotone hn
  rw [baseProd_altSeq_mul_period] at hmono
  exact (hK K le_rfl).trans hmono

/-! ### Weight Vector, Grouped Alphabet, and Block Digits -/

/-- Weight vector `v = (∏_{i=1}^{p-1} B_i, ∏_{i=2}^{p-1} B_i, ..., B_{p-1}, 1)` associated with an
alternate base `B : Fin p → ℝ`. -/
def altWeightVec {p : ℕ} (B : Fin p → ℝ) (j : Fin p) : ℝ :=
  ∏ i ∈ Finset.Ioi j, B i

/-- Definitional expansion of `altWeightVec`. -/
theorem altWeightVec_def {p : ℕ} (B : Fin p → ℝ) (j : Fin p) :
    altWeightVec B j = ∏ i ∈ Finset.Ioi j, B i := rfl

@[grind =] theorem altWeightVec_apply {p : ℕ} (B : Fin p → ℝ) (j : Fin p) :
    altWeightVec B j = ∏ i ∈ Finset.Ioi j, B i := rfl

@[simp] theorem altWeightVec_last {p : ℕ} [NeZero p] (B : Fin p → ℝ) :
    altWeightVec B ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ = 1 := by
  rw [altWeightVec_def]
  have hIoi : Finset.Ioi (⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ : Fin p) = ∅ := by
    ext i
    simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt, Fin.le_def]
    omega
  rw [hIoi, Finset.prod_empty]

/-- Ratio recurrence `altWeightVec B j = B (j + 1) * altWeightVec B (j + 1)` for `j + 1 < p`. -/
theorem altWeightVec_succ {p : ℕ} (B : Fin p → ℝ) (j : ℕ) (hj : j + 1 < p) :
    altWeightVec B ⟨j, Nat.lt_of_succ_lt hj⟩ =
      B ⟨j + 1, hj⟩ * altWeightVec B ⟨j + 1, hj⟩ := by
  rw [altWeightVec_def, altWeightVec_def]
  let j0 : Fin p := ⟨j, Nat.lt_of_succ_lt hj⟩
  let j1 : Fin p := ⟨j + 1, hj⟩
  have hsplit : Finset.Ioi j0 = insert j1 (Finset.Ioi j1) := by
    ext i
    simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
    dsimp [j0, j1]
    omega
  have hnot : j1 ∉ Finset.Ioi j1 := by simp
  rw [hsplit, Finset.prod_insert hnot]

/-- Product identity `baseProd (altSeq B) (j.val + 1) * altWeightVec B j = altProd B`. -/
theorem baseProd_mul_altWeightVec {p : ℕ} [NeZero p] (B : Fin p → ℝ) (j : Fin p) :
    baseProd (altSeq B) (j.val + 1) * altWeightVec B j = altProd B := by
  have h1 : baseProd (altSeq B) (j.val + 1) = ∏ i ∈ Finset.Iic j, B i := by
    rw [baseProd_def]
    symm
    refine Finset.prod_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext h)
      (fun k hk ↦ ?_) (fun i _ ↦ ?_)
    · simp only [Finset.mem_Iic, Fin.le_def] at hi
      exact Finset.mem_range.mpr (by omega)
    · refine ⟨⟨k, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) j.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_Iic, Fin.le_def]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    · simp [altSeq_apply, Nat.mod_eq_of_lt i.isLt]
  rw [h1, altWeightVec_def, altProd_def]
  have hdisj : Disjoint (Finset.Iic j) (Finset.Ioi j) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Iic, Finset.mem_Ioi] at hi1 hi2
    exact absurd (hi2.trans_le hi1) (lt_irrefl j)
  have hunion : Finset.Iic j ∪ Finset.Ioi j = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi, Finset.mem_univ, iff_true]
    exact le_or_gt i j
  rw [← Finset.prod_union hdisj, hunion]

/-- Every component of `altWeightVec B` is strictly positive for an alternate base `B`. -/
theorem IsAlternateBase.altWeightVec_pos {p : ℕ} {B : Fin p → ℝ} (hB : IsAlternateBase B)
    (j : Fin p) : 0 < altWeightVec B j :=
  Finset.prod_pos fun i _ ↦ zero_lt_one.trans (hB i)

/-- The vector `altWeightVec B` is nonzero whenever `0 < p`. -/
theorem altWeightVec_ne_zero {p : ℕ} [NeZero p] (B : Fin p → ℝ) : altWeightVec B ≠ 0 := by
  intro h
  have hlast := congrFun h ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩
  rw [altWeightVec_last, Pi.zero_apply] at hlast
  exact one_ne_zero hlast

/-- Grouped digit alphabet for an alternate base `B : Fin p → ℝ`: real numbers of the form
`∑ j : Fin p, a j * altWeightVec B j` with `a j < B j`. -/
def altAlphabet {p : ℕ} (B : Fin p → ℝ) : Set ℝ :=
  {d : ℝ | ∃ a : Fin p → ℕ, (∀ j, (a j : ℝ) < B j) ∧ d = ∑ j : Fin p, (a j : ℝ) * altWeightVec B j}

/-- Definitional expansion of `altAlphabet`. -/
theorem altAlphabet_def {p : ℕ} (B : Fin p → ℝ) (d : ℝ) :
    d ∈ altAlphabet B ↔
      ∃ a : Fin p → ℕ, (∀ j, (a j : ℝ) < B j) ∧ d = ∑ j : Fin p, (a j : ℝ) * altWeightVec B j :=
  Iff.rfl

@[simp, grind =] theorem mem_altAlphabet_iff {p : ℕ} (B : Fin p → ℝ) (d : ℝ) :
    d ∈ altAlphabet B ↔
      ∃ a : Fin p → ℕ, (∀ j, (a j : ℝ) < B j) ∧ d = ∑ j : Fin p, (a j : ℝ) * altWeightVec B j :=
  Iff.rfl

/-- The grouped digit alphabet `altAlphabet B` is finite for every `B : Fin p → ℝ`. -/
theorem finite_altAlphabet {p : ℕ} (B : Fin p → ℝ) : (altAlphabet B).Finite := by
  let f : (∀ j : Fin p, Fin ⌈B j⌉₊) → ℝ :=
    fun a ↦ ∑ j : Fin p, ((a j : ℕ) : ℝ) * altWeightVec B j
  refine (Set.finite_range f).subset fun d hd ↦ ?_
  rw [mem_altAlphabet_iff] at hd
  obtain ⟨a, ha, rfl⟩ := hd
  exact ⟨fun j ↦ ⟨a j, Nat.lt_ceil.mpr (ha j)⟩, rfl⟩

/-- Grouped `p`-block digit `d_k = ∑ j : Fin p, x_{k * p + j} * altWeightVec B j` in base
`altProd B` (0-indexed). -/
def altBlockDigit {p : ℕ} (B : Fin p → ℝ) (x : ℕ → ℕ) (k : ℕ) : ℝ :=
  ∑ j : Fin p, (x (k * p + j.val) : ℝ) * altWeightVec B j

/-- Definitional expansion of `altBlockDigit`. -/
theorem altBlockDigit_def {p : ℕ} (B : Fin p → ℝ) (x : ℕ → ℕ) (k : ℕ) :
    altBlockDigit B x k = ∑ j : Fin p, (x (k * p + j.val) : ℝ) * altWeightVec B j := rfl

@[simp, grind =] theorem altBlockDigit_apply {p : ℕ} (B : Fin p → ℝ) (x : ℕ → ℕ) (k : ℕ) :
    altBlockDigit B x k = ∑ j : Fin p, (x (k * p + j.val) : ℝ) * altWeightVec B j := rfl

/-- If every digit satisfies `(x k : ℝ) < altSeq B k`, then every grouped block digit
`altBlockDigit B x k` belongs to `altAlphabet B`. -/
theorem altBlockDigit_mem_altAlphabet {p : ℕ} [NeZero p] {B : Fin p → ℝ} {x : ℕ → ℕ}
    (hx : ∀ k, (x k : ℝ) < altSeq B k) (k : ℕ) :
    altBlockDigit B x k ∈ altAlphabet B := by
  refine ⟨fun j ↦ x (k * p + j.val), fun j ↦ ?_, rfl⟩
  have h := hx (k * p + j.val)
  simpa [altSeq_apply, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] using h

/-- Grouping identity over `Finset.range (n * p)`: the `altSeq B` partial sum over `n * p` terms
equals the grouped `altBlockDigit` sum over `n` terms in base `altProd B`. -/
theorem sum_range_mul_eq_sum_altBlockDigit {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) (x : ℕ → ℕ) (n : ℕ) :
    ∑ t ∈ Finset.range (n * p), (x t : ℝ) / baseProd (altSeq B) (t + 1) =
      ∑ k ∈ Finset.range n, altBlockDigit B x k / (altProd B) ^ (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    rw [altBlockDigit_def, div_eq_mul_inv, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbp : baseProd (altSeq B) (n * p + j.val + 1) =
        (altProd B) ^ n * baseProd (altSeq B) (j.val + 1) := by
      rw [show n * p + j.val + 1 = n * p + (j.val + 1) by omega, baseProd_add,
        baseProd_altSeq_mul_period, shiftBase_altSeq_mul]
    rw [hbp]
    have hw : baseProd (altSeq B) (j.val + 1) * altWeightVec B j = altProd B :=
      baseProd_mul_altWeightVec B j
    have hd_pos : 0 < altProd B := hB.altProd_pos
    have hbp_pos : 0 < baseProd (altSeq B) (j.val + 1) :=
      hB.isCantorBase_altSeq.baseProd_pos (j.val + 1)
    rw [pow_succ]
    field_simp [hd_pos.ne', hbp_pos.ne']
    rw [mul_assoc, hw]

/-- Grouping characterization of `IsCantorRep`: an `altSeq B`-representation of `z` is equivalent
to a base-`altProd B` representation with grouped digits `altBlockDigit B x k`. -/
theorem isCantorRep_altSeq_iff_hasSum_altBlockDigit {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {z : ℝ} {x : ℕ → ℕ} :
    IsCantorRep (altSeq B) z x ↔
      HasSum (fun k : ℕ ↦ altBlockDigit B x k / (altProd B) ^ (k + 1)) z := by
  have hnonneg_t : ∀ t, 0 ≤ (x t : ℝ) / baseProd (altSeq B) (t + 1) := fun t ↦
    div_nonneg (Nat.cast_nonneg _) (hB.isCantorBase_altSeq.baseProd_pos (t + 1)).le
  have hnonneg_k : ∀ k, 0 ≤ altBlockDigit B x k / (altProd B) ^ (k + 1) := fun k ↦
    div_nonneg (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hB.altWeightVec_pos j).le)
      (pow_pos hB.altProd_pos (k + 1)).le
  rw [isCantorRep_iff, hasSum_iff_tendsto_nat_of_nonneg hnonneg_t,
    hasSum_iff_tendsto_nat_of_nonneg hnonneg_k]
  have hmul_tendsto : Tendsto (fun n : ℕ ↦ n * p) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦
      ⟨N, fun n hn ↦ hn.trans (Nat.le_mul_of_pos_right n (NeZero.pos p))⟩
  refine ⟨fun ht ↦ ?_, fun hk ↦ ?_⟩
  · exact (ht.comp hmul_tendsto).congr fun n ↦ sum_range_mul_eq_sum_altBlockDigit hB x n
  · have hk' : Tendsto (fun n : ℕ ↦
        ∑ t ∈ Finset.range (n * p), (x t : ℝ) / baseProd (altSeq B) (t + 1)) atTop (𝓝 z) :=
      hk.congr fun n ↦ (sum_range_mul_eq_sum_altBlockDigit hB x n).symm
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hk').1 a ha)
      refine eventually_atTop.mpr ⟨N * p, fun m hm ↦ lt_of_lt_of_le (hN N le_rfl) ?_⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun _ _ _ ↦ hnonneg_t _
    · obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hk').2 b hb)
      refine eventually_atTop.mpr ⟨N * p, fun m hm ↦ lt_of_le_of_lt ?_ (hN (m + 1)
        (le_trans (Nat.le_mul_of_pos_right N (NeZero.pos p)) (hm.trans (Nat.le_succ m))))⟩
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_) fun _ _ _ ↦ hnonneg_t _
      exact le_trans (Nat.le_succ m) (Nat.le_mul_of_pos_right (m + 1) (NeZero.pos p))

/-! ### Finiteness, Periodicity, Pure Periodicity, and B-Integers -/

/-- `Fin(B)` = `{x ∈ [0, 1) | d_B(x) is finite}`. -/
def altFinSet {p : ℕ} [NeZero p] (B : Fin p → ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | IsFiniteSeq (greedyDigit (altSeq B) x)}

/-- Definitional expansion of `altFinSet`. -/
theorem altFinSet_def {p : ℕ} [NeZero p] (B : Fin p → ℝ) (x : ℝ) :
    x ∈ altFinSet B ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧ IsFiniteSeq (greedyDigit (altSeq B) x) := Iff.rfl

@[simp, grind =] theorem mem_altFinSet_iff {p : ℕ} [NeZero p] (B : Fin p → ℝ) (x : ℝ) :
    x ∈ altFinSet B ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧ IsFiniteSeq (greedyDigit (altSeq B) x) := Iff.rfl

/-- An alternate base `B : Fin p → ℝ` has the *finiteness property* if `altFinSet B` is closed
under addition and subtraction within `[0, 1)`. -/
def HasFinitenessProperty {p : ℕ} [NeZero p] (B : Fin p → ℝ) : Prop :=
  ∀ x ∈ altFinSet B, ∀ y ∈ altFinSet B,
    (x + y ∈ Set.Ico (0 : ℝ) 1 → x + y ∈ altFinSet B) ∧
      (x - y ∈ Set.Ico (0 : ℝ) 1 → x - y ∈ altFinSet B)

/-- Definitional expansion of `HasFinitenessProperty`. -/
theorem hasFinitenessProperty_def {p : ℕ} [NeZero p] (B : Fin p → ℝ) :
    HasFinitenessProperty B ↔
      ∀ x ∈ altFinSet B, ∀ y ∈ altFinSet B,
        (x + y ∈ Set.Ico (0 : ℝ) 1 → x + y ∈ altFinSet B) ∧
          (x - y ∈ Set.Ico (0 : ℝ) 1 → x - y ∈ altFinSet B) := Iff.rfl

@[simp, grind =] theorem hasFinitenessProperty_iff {p : ℕ} [NeZero p] (B : Fin p → ℝ) :
    HasFinitenessProperty B ↔
      ∀ x ∈ altFinSet B, ∀ y ∈ altFinSet B,
        (x + y ∈ Set.Ico (0 : ℝ) 1 → x + y ∈ altFinSet B) ∧
          (x - y ∈ Set.Ico (0 : ℝ) 1 → x - y ∈ altFinSet B) := Iff.rfl

/-- `Per(B)` = `{x ∈ [0, 1) | d_B(x) is eventually periodic}`. -/
def altPerSet {p : ℕ} [NeZero p] (B : Fin p → ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | IsEventuallyPeriodicSeq (greedyDigit (altSeq B) x)}

/-- Definitional expansion of `altPerSet`. -/
theorem altPerSet_def {p : ℕ} [NeZero p] (B : Fin p → ℝ) (x : ℝ) :
    x ∈ altPerSet B ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ IsEventuallyPeriodicSeq (greedyDigit (altSeq B) x) := Iff.rfl

@[simp, grind =] theorem mem_altPerSet_iff {p : ℕ} [NeZero p] (B : Fin p → ℝ) (x : ℝ) :
    x ∈ altPerSet B ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ IsEventuallyPeriodicSeq (greedyDigit (altSeq B) x) := Iff.rfl

/-- Every finite greedy expansion is eventually periodic, so `altFinSet B ⊆ altPerSet B`. -/
theorem altFinSet_subset_altPerSet {p : ℕ} [NeZero p] (B : Fin p → ℝ) :
    altFinSet B ⊆ altPerSet B :=
  fun _ hx ↦ ⟨hx.1, hx.2.isEventuallyPeriodicSeq⟩

/-- Pure periodicity property: there exists `γ > 0` such that every rational `x ∈ [0, γ) ∩ ℚ`
has a purely periodic greedy `altSeq B`-expansion. -/
def HasPurePeriodicity {p : ℕ} [NeZero p] (B : Fin p → ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ q : ℚ, (q : ℝ) ∈ Set.Ico (0 : ℝ) γ →
    IsPurelyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ))

/-- Definitional expansion of `HasPurePeriodicity`. -/
theorem hasPurePeriodicity_def {p : ℕ} [NeZero p] (B : Fin p → ℝ) :
    HasPurePeriodicity B ↔
      ∃ γ : ℝ, 0 < γ ∧ ∀ q : ℚ, (q : ℝ) ∈ Set.Ico (0 : ℝ) γ →
        IsPurelyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ)) := Iff.rfl

@[simp, grind =] theorem hasPurePeriodicity_iff {p : ℕ} [NeZero p] (B : Fin p → ℝ) :
    HasPurePeriodicity B ↔
      ∃ γ : ℝ, 0 < γ ∧ ∀ q : ℚ, (q : ℝ) ∈ Set.Ico (0 : ℝ) γ →
        IsPurelyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ)) := Iff.rfl

/-- Supremum `γ(B) = sup {γ ∈ [0, 1] | ∀ q ∈ [0, γ) ∩ ℚ, d_B(q) is purely periodic}` of the pure
periodicity property. -/
noncomputable def purePeriodicitySup {p : ℕ} [NeZero p] (B : Fin p → ℝ) : ℝ :=
  sSup {γ : ℝ | γ ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ q : ℚ, (q : ℝ) ∈ Set.Ico (0 : ℝ) γ →
    IsPurelyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ))}

/-- Definitional expansion of `purePeriodicitySup`. -/
theorem purePeriodicitySup_def {p : ℕ} [NeZero p] (B : Fin p → ℝ) :
    purePeriodicitySup B =
      sSup {γ : ℝ | γ ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ q : ℚ, (q : ℝ) ∈ Set.Ico (0 : ℝ) γ →
        IsPurelyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ))} := rfl

/-- When `HasPurePeriodicity B` holds, `0 < purePeriodicitySup B ≤ 1`. -/
theorem purePeriodicitySup_mem_Ioc {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hPP : HasPurePeriodicity B) : purePeriodicitySup B ∈ Set.Ioc (0 : ℝ) 1 := by
  let S : Set ℝ := {γ : ℝ | γ ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ q : ℚ, (q : ℝ) ∈ Set.Ico (0 : ℝ) γ →
    IsPurelyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ))}
  have hS_bdd : BddAbove S := ⟨1, fun _ h ↦ h.1.2⟩
  obtain ⟨γ, hγ_pos, hγ⟩ := hPP
  let γ' := min γ 1
  have hγ'_pos : 0 < γ' := lt_min hγ_pos zero_lt_one
  have hγ'_mem : γ' ∈ S := ⟨⟨hγ'_pos.le, min_le_right _ _⟩, fun q hq ↦
    hγ q ⟨hq.1, hq.2.trans_le (min_le_left _ _)⟩⟩
  exact ⟨lt_of_lt_of_le hγ'_pos (le_csSup hS_bdd hγ'_mem),
    csSup_le ⟨γ', hγ'_mem⟩ fun _ h ↦ h.1.2⟩

/-- Every rational in `[0, purePeriodicitySup B)` has purely periodic greedy
`altSeq B`-expansion. -/
theorem isPurelyPeriodicSeq_of_lt_purePeriodicitySup {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    {q : ℚ} (hq0 : 0 ≤ (q : ℝ)) (hqlt : (q : ℝ) < purePeriodicitySup B) :
    IsPurelyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ)) := by
  let S : Set ℝ := {γ : ℝ | γ ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ r : ℚ, (r : ℝ) ∈ Set.Ico (0 : ℝ) γ →
    IsPurelyPeriodicSeq (greedyDigit (altSeq B) (r : ℝ))}
  have hbdd : BddAbove S := ⟨1, fun _ h ↦ h.1.2⟩
  have hne : S.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, fun _ h ↦ absurd h.1 (not_le_of_gt h.2)⟩⟩
  obtain ⟨γ, hγ_mem, hqγ⟩ := (lt_csSup_iff hbdd hne).mp hqlt
  exact hγ_mem.2 q ⟨hq0, hqγ⟩

/-- Two-way finiteness set `fin(B) = ± ⋃ k : ℕ, δ^k Fin(B)`. -/
def twoWayFinSet {p : ℕ} [NeZero p] (B : Fin p → ℝ) : Set ℝ :=
  {x : ℝ | ∃ k : ℕ, |x| / (altProd B) ^ k ∈ altFinSet B}

/-- Definitional expansion of `twoWayFinSet`. -/
theorem twoWayFinSet_def {p : ℕ} [NeZero p] (B : Fin p → ℝ) (x : ℝ) :
    x ∈ twoWayFinSet B ↔ ∃ k : ℕ, |x| / (altProd B) ^ k ∈ altFinSet B := Iff.rfl

@[simp, grind =] theorem mem_twoWayFinSet_iff {p : ℕ} [NeZero p] (B : Fin p → ℝ) (x : ℝ) :
    x ∈ twoWayFinSet B ↔ ∃ k : ℕ, |x| / (altProd B) ^ k ∈ altFinSet B := Iff.rfl

/-- Set `ℕ_B` of `B`-integers: nonnegative reals `x` such that for some `k : ℕ`,
`x / δ^k ∈ [0, 1)` and `d_B(x / δ^k)_t = 0` for all `t ≥ k * p`. -/
def altNatSet {p : ℕ} [NeZero p] (B : Fin p → ℝ) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧ ∃ k : ℕ, x / (altProd B) ^ k ∈ Set.Ico (0 : ℝ) 1 ∧
    ∀ t ≥ k * p, greedyDigit (altSeq B) (x / (altProd B) ^ k) t = 0}

/-- Definitional expansion of `altNatSet`. -/
theorem altNatSet_def {p : ℕ} [NeZero p] (B : Fin p → ℝ) (x : ℝ) :
    x ∈ altNatSet B ↔ 0 ≤ x ∧ ∃ k : ℕ, x / (altProd B) ^ k ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ t ≥ k * p, greedyDigit (altSeq B) (x / (altProd B) ^ k) t = 0 := Iff.rfl

@[simp, grind =] theorem mem_altNatSet_iff {p : ℕ} [NeZero p] (B : Fin p → ℝ) (x : ℝ) :
    x ∈ altNatSet B ↔ 0 ≤ x ∧ ∃ k : ℕ, x / (altProd B) ^ k ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ t ≥ k * p, greedyDigit (altSeq B) (x / (altProd B) ^ k) t = 0 := Iff.rfl

/-- Every `B`-integer belongs to `twoWayFinSet B`. -/
theorem altNatSet_subset_twoWayFinSet {p : ℕ} [NeZero p] (B : Fin p → ℝ) :
    altNatSet B ⊆ twoWayFinSet B := by
  rintro x ⟨hx0, k, hmem, hzero⟩
  refine ⟨k, ?_⟩
  rw [abs_of_nonneg hx0]
  exact ⟨hmem, eventually_atTop.mpr ⟨k * p, hzero⟩⟩

end Papers.arxiv_2402_01367
