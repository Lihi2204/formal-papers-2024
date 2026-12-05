module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyuan Ouyang, Kyle Yates, "On the Hardness
   of the $L_1-L_2$ Regularization Problem", arXiv:2411.03216, https://arxiv.org/abs/2411.03216.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03216.Defs
public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Optimization.Scheduling.StepEncoding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Many-One Reductions from Partition to $L_1 - L_2$ Optimization

Constructs the parameterized family of polynomial-time many-one reductions `partitionToLinearOpt`
from positive multiset `Partition` (`Computability.posPartitionLanguage`) to rational optimization
decision instances (`LinearOptInstance` under `encodeLinearOpt`), establishes zero-padding
invariance of `IsPartitionSolvable`, verifies concrete non-vacuity separation witnesses, and
proves deterministic polynomial-time computability and $\mathrm{NP}$-hardness transfer.

## Main declarations

- `partitionMatrixRat`, `partitionRhsRat`: rational block matrix and right-hand side for the
  partition reduction.
- `dummyNoLinearOptInstance`, `partitionToLinearOpt`: parameterized rational reduction from
  `List ℕ` to `LinearOptInstance`.
- `dummyNoLinearOptInstance_not_mem_constrainedL1L2Language`,
  `dummyNoLinearOptInstance_not_mem_nonnegConstrainedL1L2Language`,
  `dummyNoLinearOptInstance_not_mem_unconstrainedL1L2Language`,
  `dummyNoLinearOptInstance_not_mem_nonnegUnconstrainedL1L2Language`: non-vacuity separation
  witnesses outside all four decision languages.
- `pad_partitionLanguage_iff`: zero-padding invariance of `IsPartitionSolvable` on $(n + 1)^2$.
- `computableInPolyTime_partitionToLinearOpt`: polynomial-time computability of
  `partitionToLinearOpt`.
- `polyTimeManyOneReducible_partitionToLinearOpt_of_iff`,
  `isNPHard_of_partitionToLinearOpt_iff`: Karp reducibility and $\mathrm{NP}$-hardness transfer.

## Source correspondence

- `main.tex` (`arXiv:2411.03216`): Section 2 (Theorems 1–2) and
  Section 3 (Theorems 3–4 and Subsection 3.3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_03216

open Finset Matrix Computability Scheduling

/-! ### Section 1: Rational Partition Reduction Instances and Non-Vacuity Witnesses -/

/-- Rational block matrix $A = \begin{bmatrix} a^\top & -a^\top \\ I_m & I_m \end{bmatrix}$
used in the polynomial-time reduction from `posPartitionLanguage`. -/
def partitionMatrixRat {m : ℕ} (a : Fin m → ℚ) : Matrix (Fin (m + 1)) (Fin (m + m)) ℚ :=
  Matrix.of fun r c ↦
    Fin.cases
      (Fin.addCases (fun j ↦ a j) (fun j ↦ -a j) c)
      (fun i ↦ Fin.addCases (fun j ↦ if i = j then 1 else 0)
        (fun j ↦ if i = j then 1 else 0) c)
      r

/-- Rational right-hand side vector $b = \begin{bmatrix} 0 \\ \mathbf{1}_m \end{bmatrix}$
for the partition reduction linear system. -/
def partitionRhsRat (m : ℕ) : Fin (m + 1) → ℚ :=
  Fin.cases 0 (fun _ ↦ 1)

@[simp] lemma partitionMatrixRat_zero_castAdd {m : ℕ} (a : Fin m → ℚ) (j : Fin m) :
    partitionMatrixRat a 0 (Fin.castAdd m j) = a j := by
  simp [partitionMatrixRat]

@[simp] lemma partitionMatrixRat_zero_natAdd {m : ℕ} (a : Fin m → ℚ) (j : Fin m) :
    partitionMatrixRat a 0 (j.addNat m) = -a j := by
  dsimp only [partitionMatrixRat, Matrix.of_apply, Fin.cases_zero]
  rw [show j.addNat m = Fin.natAdd m j from Fin.ext (by simp)]
  exact Fin.addCases_right j

@[simp] lemma partitionMatrixRat_succ_castAdd {m : ℕ} (a : Fin m → ℚ) (i j : Fin m) :
    partitionMatrixRat a i.succ (Fin.castAdd m j) = if i = j then 1 else 0 := by
  simp [partitionMatrixRat]

@[simp] lemma partitionMatrixRat_succ_natAdd {m : ℕ} (a : Fin m → ℚ) (i j : Fin m) :
    partitionMatrixRat a i.succ (j.addNat m) = if i = j then 1 else 0 := by
  dsimp only [partitionMatrixRat, Matrix.of_apply, Fin.cases_succ]
  rw [show j.addNat m = Fin.natAdd m j from Fin.ext (by simp)]
  exact Fin.addCases_right j

@[simp] lemma partitionRhsRat_zero (m : ℕ) : partitionRhsRat m 0 = 0 := by rfl

@[simp] lemma partitionRhsRat_succ (m : ℕ) (i : Fin m) : partitionRhsRat m i.succ = 1 := by rfl

lemma partitionMatrixRat_map_cast {m : ℕ} (scale : ℚ) (a : Fin m → ℚ) :
    ((scale • partitionMatrixRat a).map (Rat.cast : ℚ → ℝ)) =
      (scale : ℝ) • partitionMatrix (fun j ↦ (a j : ℝ)) := by
  ext r c
  refine Fin.cases ?_ (fun i ↦ ?_) r <;> refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c
  · simp
  · simp [Matrix.map_apply]
  · simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, partitionMatrixRat_succ_castAdd,
      partitionMatrix_succ_castAdd, Rat.cast_mul]
    split_ifs <;> simp
  · simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Fin.natAdd_eq_addNat,
      partitionMatrixRat_succ_natAdd, partitionMatrix_succ_natAdd, Rat.cast_mul]
    split_ifs <;> simp

lemma partitionRhsRat_cast {m : ℕ} (scale : ℚ) :
    (fun r ↦ ((scale * partitionRhsRat m r : ℚ) : ℝ)) =
      fun r ↦ (scale : ℝ) * partitionRhs m r := by
  ext r
  refine Fin.cases ?_ (fun i ↦ ?_) r <;> simp

/-- Canonical invalid-input fallback `LinearOptInstance` outside all decision languages. -/
@[expose] def dummyNoLinearOptInstance : LinearOptInstance where
  rows := 1
  cols := 1
  mat := 0
  rhs := fun _ ↦ 1
  bound := -1

/-- Parameterized rational reduction from `List ℕ` to `LinearOptInstance` with matrix/RHS scaling
`scale` and quadratic target bound `c₂ * k^2 + c₁ * k + c₀` where `k = ds.length + 1` and
`m' = k * k`. -/
def partitionToLinearOpt (scale c₂ c₁ c₀ : ℚ) (ds : List ℕ) : LinearOptInstance :=
  if 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d then
    let k := ds.length + 1
    let m' := k * k
    { rows := m' + 1
      cols := m' + m'
      mat := scale • partitionMatrixRat (fun i : Fin m' ↦ (ds.getD i.1 0 : ℚ))
      rhs := fun r ↦ scale * partitionRhsRat m' r
      bound := c₂ * (k : ℚ) ^ 2 + c₁ * (k : ℚ) + c₀ }
  else
    dummyNoLinearOptInstance

lemma partitionToLinearOpt_def (scale c₂ c₁ c₀ : ℚ) (ds : List ℕ) :
    partitionToLinearOpt scale c₂ c₁ c₀ ds =
      if 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d then
        let k := ds.length + 1
        let m' := k * k
        { rows := m' + 1
          cols := m' + m'
          mat := scale • partitionMatrixRat (fun i : Fin m' ↦ (ds.getD i.1 0 : ℚ))
          rhs := fun r ↦ scale * partitionRhsRat m' r
          bound := c₂ * (k : ℚ) ^ 2 + c₁ * (k : ℚ) + c₀ }
      else
        dummyNoLinearOptInstance := by rfl

lemma partitionToLinearOpt_of_valid (scale c₂ c₁ c₀ : ℚ) {ds : List ℕ}
    (h : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d) :
    partitionToLinearOpt scale c₂ c₁ c₀ ds =
      let k := ds.length + 1
      let m' := k * k
      { rows := m' + 1
        cols := m' + m'
        mat := scale • partitionMatrixRat (fun i : Fin m' ↦ (ds.getD i.1 0 : ℚ))
        rhs := fun r ↦ scale * partitionRhsRat m' r
        bound := c₂ * (k : ℚ) ^ 2 + c₁ * (k : ℚ) + c₀ } := by
  rw [partitionToLinearOpt_def, ite_eq_left]
  exact h

lemma partitionToLinearOpt_of_not_valid (scale c₂ c₁ c₀ : ℚ) {ds : List ℕ}
    (h : ¬ (2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d)) :
    partitionToLinearOpt scale c₂ c₁ c₀ ds = dummyNoLinearOptInstance := by
  rw [partitionToLinearOpt_def, ite_eq_right]
  intro h'; exact False.elim (h h')

/-- Non-vacuity witness: `dummyNoLinearOptInstance` is infeasible for constrained (`CP`). -/
lemma dummyNoLinearOptInstance_not_mem_constrainedL1L2Language (τ : ℝ) :
    dummyNoLinearOptInstance ∉ constrainedL1L2Language τ := by
  rw [mem_constrainedL1L2Language_iff]
  rintro ⟨x, hx, _⟩
  have h0 := congr_fun hx ⟨0, Nat.zero_lt_one⟩
  simp [dummyNoLinearOptInstance, Matrix.mulVec, dotProduct] at h0

/-- Non-vacuity witness: `dummyNoLinearOptInstance` is infeasible for nonnegative constrained
(`NCP`). -/
lemma dummyNoLinearOptInstance_not_mem_nonnegConstrainedL1L2Language (τ : ℝ) :
    dummyNoLinearOptInstance ∉ nonnegConstrainedL1L2Language τ := by
  rw [mem_nonnegConstrainedL1L2Language_iff]
  rintro ⟨x, hx, _, _⟩
  have h0 := congr_fun hx ⟨0, Nat.zero_lt_one⟩
  simp [dummyNoLinearOptInstance, Matrix.mulVec, dotProduct] at h0

/-- Non-vacuity witness: `dummyNoLinearOptInstance` lies outside unconstrained (`UP`) for
`0 ≤ lam`. -/
lemma dummyNoLinearOptInstance_not_mem_unconstrainedL1L2Language {lam : ℝ} (hlam : 0 ≤ lam) :
    dummyNoLinearOptInstance ∉ unconstrainedL1L2Language lam := by
  rw [mem_unconstrainedL1L2Language_iff]
  rintro ⟨x, hx⟩
  rw [upObjective_def] at hx
  have hsq : 0 ≤ ∑ i : Fin dummyNoLinearOptInstance.rows,
      ((dummyNoLinearOptInstance.mat.map (Rat.cast : ℚ → ℝ)).mulVec x.ofLp i -
        (dummyNoLinearOptInstance.rhs i : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm : 0 ≤ lam * (l1Norm x - l2Norm x) :=
    mul_nonneg hlam (sub_nonneg.mpr (l2Norm_le_l1Norm x))
  have hbnd : (dummyNoLinearOptInstance.bound : ℝ) = -1 := by
    simp [dummyNoLinearOptInstance]
  linarith

/-- Non-vacuity witness: `dummyNoLinearOptInstance` lies outside nonnegative unconstrained (`NUP`)
for `0 ≤ lam`. -/
lemma dummyNoLinearOptInstance_not_mem_nonnegUnconstrainedL1L2Language {lam : ℝ} (hlam : 0 ≤ lam) :
    dummyNoLinearOptInstance ∉ nonnegUnconstrainedL1L2Language lam := by
  rw [mem_nonnegUnconstrainedL1L2Language_iff]
  rintro ⟨x, _, hx⟩
  exact dummyNoLinearOptInstance_not_mem_unconstrainedL1L2Language hlam
    (mem_unconstrainedL1L2Language_iff.mpr ⟨x, hx⟩)

/-! ### Section 2: Zero-Padding Invariance of `IsPartitionSolvable` -/

/-- Padding a positive partition instance `ds : List ℕ` with zeros up to dimension
`(ds.length + 1)^2` preserves partition solvability. -/
theorem pad_partitionLanguage_iff (ds : List ℕ) (hlen : 2 ≤ ds.length)
    (hpos : ∀ d ∈ ds, 1 ≤ d) :
    ds ∈ Computability.posPartitionLanguage ↔
      IsPartitionSolvable
        (fun i : Fin ((ds.length + 1) * (ds.length + 1)) ↦ (ds.getD i.1 0 : ℝ)) := by
  rw [Computability.mem_posPartitionLanguage_iff, ← isPartitionSolvable_iff_list]
  simp only [isPartitionSolvable_def]
  set n := ds.length
  set m' := (n + 1) * (n + 1)
  have hnm : n ≤ m' := by
    have h1 : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_self (n + 1)
    omega
  have hsum_eq : ∀ (s : Fin m' → Bool),
      (∑ i : Fin m', (ds.getD i.1 0 : ℝ) * (if s i then (1 : ℝ) else -1)) =
      ∑ j : Fin n, (ds[j.1] : ℝ) *
        (if s ⟨j.1, lt_of_lt_of_le j.2 hnm⟩ then (1 : ℝ) else -1) := by
    intro s
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m' ↦ i.1 < n)]
    have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin m' ↦ ¬i.1 < n),
        (ds.getD i.1 0 : ℝ) * (if s i then (1 : ℝ) else -1)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hge : n ≤ i.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun (i : Fin m') hi ↦
        (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j _
      refine ⟨(⟨j.1, lt_of_lt_of_le j.2 hnm⟩ : Fin m'), ?_, Fin.ext rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
    · intro i hi
      have hlt : i.1 < n := (Finset.mem_filter.mp hi).2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  constructor
  · rintro ⟨_, _, s₀, hs₀⟩
    refine ⟨fun (i : Fin m') ↦ if h : i.1 < n then s₀ (⟨i.1, h⟩ : Fin n) else false, ?_⟩
    rw [hsum_eq]
    simpa using hs₀
  · rintro ⟨s, hs⟩
    refine ⟨hlen, hpos, fun (j : Fin n) ↦ s (⟨j.1, lt_of_lt_of_le j.2 hnm⟩ : Fin m'), ?_⟩
    exact (hsum_eq s).symm.trans hs

/-! ### Section 3: Polynomial-Time Combinators for Word-Level Reduction -/

section PolyTimeMachinery

private abbrev idB : List Bool → List Bool := id

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pappend {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pbinAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binAdd (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binAdd
private lemma pbinMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binMul (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binMul
private lemma pbinLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ binLe (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe
private lemma pbinOfU {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea idB (fun x ↦ binOfUnary (f x)) :=
  hf.comp computableInPolyTime_binOfUnary

/-! #### Input Word Decoding for `encodeBinaryNatList` -/

private lemma encodeBinaryNat_eq_cons (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
      Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
      Nat.bit1_bits k]; rfl

private lemma binVal_encodeBinaryNat (n : ℕ) : binVal (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons n hn, binVal_cons,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      by_cases hm : n % 2 = 1 <;> simp [hm] <;> omega

private lemma binTrim_eq_encodeBinaryNat (bs : List Bool) :
    binTrim bs = encodeBinaryNat (binVal bs) := by
  rw [binTrim_eq_digits]
  generalize binVal bs = n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons n hn, Nat.digits_eq_cons_digits_div (by decide) hn,
        List.map_cons, ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]

private def delimitBits (bs : List Bool) : List Bool :=
  (binTrim bs).flatMap (fun b ↦ [true, b]) ++ [false, false]

private lemma delimitBits_eq_delimitNat (bs : List Bool) :
    delimitBits bs = delimitNat (binVal bs) := by
  rw [delimitBits, delimitNat_def, binTrim_eq_encodeBinaryNat]

private lemma computableInPolyTime_delimitBits :
    ComputableInPolyTime idB idB delimitBits := by
  let enc := encodeProdList idB unaryUnit
  have hpair : ComputableInPolyTime idB idB
      (fun xs : List Bool ↦ (List.range xs.length).flatMap fun i ↦ [true, xs.getD i false]) :=
    (computableInPolyTime_length idB).build_flatMap_bool
      (pappend (pconst [true])
        ((pgetD (pfst (ea := idB) (eb := unaryUnit)) (psnd (ea := idB) (eb := unaryUnit))).comp
          computableInPolyTime_list_encodeBool_to_list))
  have hpair_eq : ∀ xs : List Bool,
      ((List.range xs.length).flatMap fun i ↦ [true, xs.getD i false]) =
        xs.flatMap (fun b ↦ [true, b]) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.flatMap_cons]
      simp only [List.getD_cons_zero, List.getD_cons_succ, ih]
  refine (pappend (computableInPolyTime_binTrim.comp hpair) (pconst [false, false])).of_eq
    fun bs ↦ ?_
  dsimp only [Function.comp_apply, delimitBits]
  rw [hpair_eq]

private def halfLen (L : List Bool) : ℕ :=
  ((List.range L.length).filter fun k ↦ decide (2 * k + 1 < L.length)).length

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_singleton, List.append_assoc]

private lemma halfLen_eq (L : List Bool) : halfLen L = L.length / 2 := by
  dsimp only [halfLen]
  have haux : ∀ n m, 2 * m ≤ n →
      ((List.range m).filter fun k ↦ decide (2 * k + 1 < n)).length =
        min m (n / 2) := fun n m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
        List.filter_singleton]
      by_cases hlt : 2 * m + 1 < n <;> simp [hlt] <;> omega
  by_cases h0 : L.length = 0
  · simp [h0]
  · have hsplit : List.range L.length =
        List.range (L.length / 2) ++ (List.range (L.length - L.length / 2)).map
          (L.length / 2 + ·) := by
      simpa [show L.length / 2 + (L.length - L.length / 2) = L.length by omega] using
        list_range_add (L.length / 2) (L.length - L.length / 2)
    rw [hsplit, List.filter_append, List.length_append, haux L.length (L.length / 2) (by omega),
      min_self]
    have hrem : (((List.range (L.length - L.length / 2)).map (L.length / 2 + ·)).filter
        fun k ↦ decide (2 * k + 1 < L.length)) = [] :=
      List.filter_eq_nil_iff.mpr fun k hk ↦ by
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hk; simp; omega
    simp [hrem]

private def delimBeforeBin (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ !(L.getD (2 * q) false)).length

private def numItems (L : List Bool) : ℕ := delimBeforeBin L (halfLen L)

private def dBits (L : List Bool) (i : ℕ) : List Bool :=
  (List.range (halfLen L)).flatMap fun p ↦
    if decide (delimBeforeBin L p = i) && L.getD (2 * p) false then
      [L.getD (2 * p + 1) false]
    else []

private lemma enc_pair_props (d : ℕ) (ds : List ℕ) :
    let u := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    let L' := encodeBinaryNatList ds
    L.length / 2 = u + 1 + L'.length / 2 ∧
    (∀ p < u, L.getD (2 * p) false = true ∧
      L.getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    L.getD (2 * u) false = false ∧
    (∀ q, L.getD (2 * (u + 1 + q)) false = L'.getD (2 * q) false ∧
      L.getD (2 * (u + 1 + q) + 1) false = L'.getD (2 * q + 1) false) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hev : ∀ l : List ℕ, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  dsimp only
  refine ⟨?_, fun p hp ↦ ?_, ?_, fun q ↦ ?_⟩
  · have := hev ds
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    exact (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) p).1 hp
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    simpa using (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) 0).2
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    have h1 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * q + 2)).2
    have h2 := (haux (encodeBinaryNat d) ([false, false] ++ encodeBinaryNatList ds) (2 * q + 3)).2
    exact ⟨by simpa [show 2 * ((encodeBinaryNat d).length + 1 + q) =
      2 * (encodeBinaryNat d).length + (2 * q + 2) by omega] using h1,
      by simpa [show 2 * ((encodeBinaryNat d).length + 1 + q) + 1 =
        2 * (encodeBinaryNat d).length + (2 * q + 3) by omega] using h2⟩

private lemma delimBeforeBin_cons (d : ℕ) (ds : List ℕ) :
    let u := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    let L' := encodeBinaryNatList ds
    (∀ p ≤ u, delimBeforeBin L p = 0) ∧
    (∀ q, delimBeforeBin L (u + 1 + q) = 1 + delimBeforeBin L' q) := by
  obtain ⟨_, hbit, hsep, hrest⟩ := enc_pair_props d ds
  let u := (encodeBinaryNat d).length
  let L := encodeBinaryNatList (d :: ds)
  let L' := encodeBinaryNatList ds
  have h0 : ∀ p ≤ u, delimBeforeBin L p = 0 := fun p hp ↦ by
    dsimp only [delimBeforeBin]
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro r hr
    have hru : r < u := lt_of_lt_of_le (List.mem_range.mp hr) hp
    rw [(hbit r hru).1]; simp
  refine ⟨h0, fun q ↦ ?_⟩
  change delimBeforeBin L (u + 1 + q) = 1 + delimBeforeBin L' q
  dsimp only [delimBeforeBin]
  rw [list_range_add (u + 1) q, List.range_succ, List.filter_append, List.filter_append,
    List.length_append, List.length_append]
  have hpre : ((List.range u).filter fun r ↦ !(L.getD (2 * r) false)).length = 0 := h0 u le_rfl
  have hmid : (([u]).filter fun r ↦ !(L.getD (2 * r) false)).length = 1 := by
    rw [List.filter_singleton, hsep]; rfl
  have hpost : (((List.range q).map (u + 1 + ·)).filter
      fun r ↦ !(L.getD (2 * r) false)).length =
      ((List.range q).filter fun r ↦ !(L'.getD (2 * r) false)).length := by
    rw [List.filter_map, List.length_map]; congr 1
    exact List.filter_congr fun r _ ↦ by dsimp only [Function.comp_apply]; rw [(hrest r).1]
  rw [hpre, hmid, hpost]

private lemma numItems_encodeBinaryNatList (ds : List ℕ) :
    numItems (encodeBinaryNatList ds) = ds.length := by
  induction ds with
  | nil => simp [numItems, halfLen, delimBeforeBin]
  | cons d ds ih =>
    dsimp only [numItems] at ih ⊢
    rw [halfLen_eq, (enc_pair_props d ds).1, (delimBeforeBin_cons d ds).2, ← halfLen_eq, ih]
    simp; omega

private lemma dBits_encodeBinaryNatList (ds : List ℕ) (i : ℕ) :
    binVal (dBits (encodeBinaryNatList ds) i) = ds.getD i 0 := by
  induction ds generalizing i with
  | nil => simp [dBits, halfLen]
  | cons d ds ih =>
    obtain ⟨hlen, hbit, hsep, hrest⟩ := enc_pair_props d ds
    obtain ⟨hdb0, hdbs⟩ := delimBeforeBin_cons d ds
    let u := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    let L' := encodeBinaryNatList ds
    change binVal (dBits L i) = (d :: ds).getD i 0
    dsimp only [dBits]
    rw [halfLen_eq, hlen, list_range_add (u + 1), List.range_succ, List.flatMap_append,
      List.flatMap_append, List.flatMap_singleton]
    have hmid : (if decide (delimBeforeBin L u = i) && L.getD (2 * u) false then
        [L.getD (2 * u + 1) false] else []) = [] := by rw [hsep]; simp
    rw [hmid, List.append_nil]
    cases i with
    | zero =>
      have hpost : (((List.range (L'.length / 2)).map (u + 1 + ·)).flatMap fun p ↦
          if decide (delimBeforeBin L p = 0) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; rw [hdbs q]; simp
      have hpre : ((List.range u).flatMap fun p ↦
          if decide (delimBeforeBin L p = 0) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = encodeBinaryNat d := by
        have hcongr : ((List.range u).flatMap fun p ↦
            if decide (delimBeforeBin L p = 0) && L.getD (2 * p) false then
              [L.getD (2 * p + 1) false] else []) =
            (List.range u).map fun p ↦ (encodeBinaryNat d).getD p false := by
          rw [← List.flatMap_pure_eq_map]
          refine List.flatMap_congr fun p hp ↦ ?_
          have hpu := List.mem_range.mp hp
          rw [hdb0 p (by omega), (hbit p hpu).1, (hbit p hpu).2]; rfl
        rw [hcongr]
        refine List.ext_getElem (by simp [u]) fun p hp1 hp2 ↦ ?_
        simp only [List.length_map, List.length_range] at hp1
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2]
      change binVal (((List.range u).flatMap _) ++ _) = _
      rw [hpre, hpost, List.append_nil, List.getD_cons_zero, binVal_encodeBinaryNat]
    | succ i' =>
      have hpre : ((List.range u).flatMap fun p ↦
          if decide (delimBeforeBin L p = i' + 1) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro p hp; rw [hdb0 p (by have := List.mem_range.mp hp; omega)]; simp
      have hpost : (((List.range (L'.length / 2)).map (u + 1 + ·)).flatMap fun p ↦
          if decide (delimBeforeBin L p = i' + 1) && L.getD (2 * p) false then
            [L.getD (2 * p + 1) false] else []) = dBits L' i' := by
        rw [List.flatMap_map, dBits, halfLen_eq]
        refine List.flatMap_congr fun q _ ↦ ?_
        rw [hdbs q, (hrest q).1, (hrest q).2]
        have hdec : decide (1 + delimBeforeBin L' q = i' + 1) =
            decide (delimBeforeBin L' q = i') :=
          decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        rw [hdec]
      change binVal (((List.range u).flatMap _) ++ _) = _
      rw [hpre, List.nil_append, hpost, List.getD_cons_succ, ih i']

private def validBits (L : List Bool) : Bool :=
  decide (2 ≤ numItems L) &&
    (List.range (numItems L)).all (fun i ↦ binLe [true] (dBits L i))

private lemma validBits_encodeBinaryNatList (ds : List ℕ) :
    validBits (encodeBinaryNatList ds) = decide (2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d) := by
  rw [Bool.eq_iff_iff]
  simp only [validBits, numItems_encodeBinaryNatList, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, binLe_eq_decide, binVal_cons, binVal_nil,
    dBits_encodeBinaryNatList]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun d hd ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hall i hi
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun i hi ↦ ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using
      hall ds[i] (List.getElem_mem hi)

/-! #### Constant-Modulus and Constant-Divisor Binary Operations -/

private def binModConstStep (m : ℕ) (p : (List Bool × ℕ) × List Bool) : List Bool :=
  let b := p.1.1.getD (p.1.1.length - 1 - p.1.2) false
  List.replicate ((b.toNat + 2 * p.2.length) % m) false

private def binModConst (m : ℕ) (bs : List Bool) : ℕ :=
  (iterUnary (binModConstStep m) (fun _ ↦ []) bs bs.length).length

private lemma binModConst_iter_inv (m : ℕ) (bs : List Bool) (j : ℕ)
    (hj : j ≤ bs.length) :
    (iterUnary (binModConstStep m) (fun _ ↦ []) bs j).length =
      binVal (bs.drop (bs.length - j)) % m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterUnary_succ]; dsimp only [binModConstStep]
    rw [List.length_replicate, ih (by omega)]
    have hidx : bs.length - (j + 1) < bs.length := by omega
    have hdrop : bs.drop (bs.length - (j + 1)) =
        bs[bs.length - (j + 1)] :: bs.drop (bs.length - j) := by
      have h1 := List.drop_eq_getElem_cons hidx
      rwa [show bs.length - (j + 1) + 1 = bs.length - j by omega] at h1
    have hget : bs.getD (bs.length - 1 - j) false = bs[bs.length - (j + 1)] := by
      rw [show bs.length - 1 - j = bs.length - (j + 1) by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
    rw [hdrop, binVal_cons, hget, Nat.add_mod, Nat.mul_mod (2 : ℕ), Nat.mod_mod,
      ← Nat.mul_mod, ← Nat.add_mod]

private lemma binModConst_eq (m : ℕ) (hm : 0 < m) (bs : List Bool) :
    binModConst m bs = binVal bs % m := by
  have _ := hm
  dsimp only [binModConst]
  simpa using binModConst_iter_inv m bs bs.length le_rfl

private lemma computableInPolyTime_binModConst (m : ℕ) (hm : 0 < m) :
    ComputableInPolyTime idB unaryUnit (binModConst m) := by
  let enc1 := encodeProdList idB unaryUnit
  let enc2 := encodeProdList enc1 idB
  have hlenBs : ComputableInPolyTime enc2 unaryUnit (fun p : (List Bool × ℕ) × List Bool ↦
      p.1.1.length) :=
    ((pfst (ea := enc1) (eb := idB)).comp (pfst (ea := idB) (eb := unaryUnit))).comp
      (computableInPolyTime_length idB)
  have hj : ComputableInPolyTime enc2 unaryUnit (fun p : (List Bool × ℕ) × List Bool ↦ p.1.2) :=
    (pfst (ea := enc1) (eb := idB)).comp (psnd (ea := idB) (eb := unaryUnit))
  have hidx := psub (psub hlenBs (pconst 1)) hj
  have hb : ComputableInPolyTime enc2 encodeBool
      (fun p : (List Bool × ℕ) × List Bool ↦ p.1.1.getD (p.1.1.length - 1 - p.1.2) false) :=
    pgetD ((pfst (ea := enc1) (eb := idB)).comp (pfst (ea := idB) (eb := unaryUnit))) hidx
  have hbNat : ComputableInPolyTime enc2 unaryUnit
      (fun p : (List Bool × ℕ) × List Bool ↦
        (p.1.1.getD (p.1.1.length - 1 - p.1.2) false).toNat) :=
    (ComputableInPolyTime.ite hb (pconst (eb := unaryUnit) 1) (pconst (eb := unaryUnit) 0)).of_eq
      fun p ↦ by cases p.1.1.getD (p.1.1.length - 1 - p.1.2) false <;> rfl
  have hacc : ComputableInPolyTime enc2 unaryUnit
      (fun p : (List Bool × ℕ) × List Bool ↦ p.2.length) :=
    (psnd (ea := enc1) (eb := idB)).comp (computableInPolyTime_length idB)
  have hval := padd hbNat (padd hacc hacc)
  have hmod : ComputableInPolyTime enc2 unaryUnit
      (fun p : (List Bool × ℕ) × List Bool ↦
        ((p.1.1.getD (p.1.1.length - 1 - p.1.2) false).toNat + 2 * p.2.length) % m) :=
    ((hval.prodMk (pconst m)).comp computableInPolyTime_mod_unary).of_eq fun p ↦ by
      dsimp only [Function.comp_apply]; congr 1; omega
  have hstep : ComputableInPolyTime enc2 idB (binModConstStep m) :=
    ((hmod.prodMk (pconst false)).comp computableInPolyTime_list_replicate).of_eq fun _ ↦ rfl
  have hiter := (computableInPolyTime_length idB).iterate_unary (pconst []) hstep
    (Polynomial.C m) fun bs j _ ↦ by
      cases j with
      | zero => simp
      | succ j =>
        rw [iterUnary_succ]; dsimp only [binModConstStep]
        rw [List.length_replicate, Polynomial.eval_C]
        exact le_of_lt (Nat.mod_lt _ hm)
  exact (hiter.comp (computableInPolyTime_length idB)).of_eq fun _ ↦ rfl

private def binDivConstStep (g : ℕ) (p : (List Bool × ℕ) × List Bool) : List Bool :=
  let bs := p.1.1
  let j := p.1.2
  let st := p.2
  let rem := ((List.range g).filter fun i ↦ st.getD i false).length
  let bit := bs.getD (bs.length - 1 - j) false
  let cur := 2 * rem + bit.toNat
  let qBit := decide (g ≤ cur)
  let rem' := cur % g
  let quot := (List.range (st.length - g)).map fun i ↦ st.getD (g + i) false
  List.replicate rem' true ++ List.replicate (g - rem') false ++ (qBit :: quot)

private def binDivConst (g : ℕ) (bs : List Bool) : List Bool :=
  let st := iterUnary (binDivConstStep g) (fun _ ↦ List.replicate g false) bs bs.length
  (List.range (st.length - g)).map fun i ↦ st.getD (g + i) false

private lemma filter_range_prefix_true (g rem : ℕ) (hrem : rem ≤ g) (quot : List Bool) :
    ((List.range g).filter fun i ↦
      (List.replicate rem true ++ List.replicate (g - rem) false ++ quot).getD i false).length =
      rem := by
  let st := List.replicate rem true ++ List.replicate (g - rem) false ++ quot
  have hpre : ∀ i < g, st.getD i false = decide (i < rem) := by
    intro i hi
    have hlen : (List.replicate rem true ++ List.replicate (g - rem) false).length = g := by
      simp; omega
    have hget : st.getD i false =
        (List.replicate rem true ++ List.replicate (g - rem) false).getD i false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    rw [hget, List.getD_eq_getElem?_getD]
    by_cases hir : i < rem
    · rw [List.getElem?_append_left (by simp [hir]), List.getElem?_replicate]
      simp [hir]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
      simp only [List.length_replicate, show i - rem < g - rem by omega, ↓reduceIte,
        Option.getD_some, decide_eq_false hir]
  rw [List.filter_congr fun i hi ↦ hpre i (List.mem_range.mp hi)]
  clear st hpre
  induction g with
  | zero => simp [show rem = 0 by omega]
  | succ g ih =>
    by_cases h : rem ≤ g
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_singleton,
        show decide (g < rem) = false by simp; omega]
      simpa using ih h
    · obtain rfl : rem = g + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

private lemma map_range_drop_prefix (g : ℕ) (pref quot : List Bool) (hp : pref.length = g) :
    ((List.range ((pref ++ quot).length - g)).map fun i ↦ (pref ++ quot).getD (g + i) false) =
      quot := by
  have hlen : (pref ++ quot).length - g = quot.length := by simp [hp]
  rw [hlen]
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : pref.length ≤ g + i),
    hp, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma binDivConst_iter_inv (g : ℕ) (hg : 0 < g) (bs : List Bool) (j : ℕ)
    (hj : j ≤ bs.length) :
    ∃ (rem : ℕ) (quot : List Bool),
      rem < g ∧
      iterUnary (binDivConstStep g) (fun _ ↦ List.replicate g false) bs j =
        List.replicate rem true ++ List.replicate (g - rem) false ++ quot ∧
      quot.length = j ∧
      binVal (bs.drop (bs.length - j)) = g * binVal quot + rem := by
  induction j with
  | zero => refine ⟨0, [], hg, by simp, rfl, by simp⟩
  | succ j ih =>
    obtain ⟨rem, quot, hrem, hst, hqlen, hval⟩ := ih (by omega)
    rw [iterUnary_succ, hst]; dsimp only [binDivConstStep]
    rw [filter_range_prefix_true g rem (le_of_lt hrem) quot]
    have hprefLen : (List.replicate rem true ++ List.replicate (g - rem) false).length = g := by
      simp; omega
    rw [List.append_assoc, map_range_drop_prefix g _ quot hprefLen]
    let bit := bs.getD (bs.length - 1 - j) false
    let cur := 2 * rem + bit.toNat
    have hcur_lt : cur < 2 * g := by have := Bool.toNat_le bit; dsimp only [cur]; omega
    have hcur_div : cur = g * (decide (g ≤ cur)).toNat + cur % g := by
      by_cases hgc : g ≤ cur
      · have hmod : cur % g = cur - g :=
          (Nat.mod_eq_sub_mod hgc).trans (Nat.mod_eq_of_lt (by omega))
        simp only [hgc, decide_true, Bool.toNat_true, mul_one, hmod]; omega
      · have hmod : cur % g = cur := Nat.mod_eq_of_lt (by omega)
        simp [hgc, hmod]
    have hidx : bs.length - (j + 1) < bs.length := by omega
    have hdrop : bs.drop (bs.length - (j + 1)) =
        bs[bs.length - (j + 1)] :: bs.drop (bs.length - j) := by
      have h1 := List.drop_eq_getElem_cons hidx
      rwa [show bs.length - (j + 1) + 1 = bs.length - j by omega] at h1
    have hget : bit = bs[bs.length - (j + 1)] := by
      dsimp only [bit]
      rw [show bs.length - 1 - j = bs.length - (j + 1) by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
    refine ⟨cur % g, decide (g ≤ cur) :: quot, Nat.mod_lt _ hg, ?_, by simp [hqlen], ?_⟩
    · dsimp only [bit, cur]; simp [List.append_assoc]
    · rw [hdrop, binVal_cons, ← hget, hval, binVal_cons]
      have hcur_div' : g * (2 * binVal quot) + cur =
          g * ((decide (g ≤ cur)).toNat + 2 * binVal quot) + cur % g := by
        calc g * (2 * binVal quot) + cur
            = g * (2 * binVal quot) + (g * (decide (g ≤ cur)).toNat + cur % g) := by
                rw [← hcur_div]
          _ = g * ((decide (g ≤ cur)).toNat + 2 * binVal quot) + cur % g := by ring
      dsimp only [cur, bit] at hcur_div' ⊢
      linarith

private lemma binVal_binDivConst (g : ℕ) (hg : 0 < g) (bs : List Bool) :
    binVal (binDivConst g bs) = binVal bs / g := by
  obtain ⟨rem, quot, hrem, hst, _, hval⟩ := binDivConst_iter_inv g hg bs bs.length le_rfl
  dsimp only [binDivConst]
  rw [hst]
  have hprefLen : (List.replicate rem true ++ List.replicate (g - rem) false).length = g := by
    simp; omega
  rw [map_range_drop_prefix g _ quot hprefLen]
  simp only [Nat.sub_self, List.drop_zero] at hval
  rw [hval, Nat.mul_add_div hg, Nat.div_eq_of_lt hrem, add_zero]

private lemma computableInPolyTime_binDivConst (g : ℕ) (hg : 0 < g) :
    ComputableInPolyTime idB idB (binDivConst g) := by
  let enc1 := encodeProdList idB unaryUnit
  let enc2 := encodeProdList enc1 idB
  have hst2 : ComputableInPolyTime enc2 idB (fun p : (List Bool × ℕ) × List Bool ↦ p.2) :=
    psnd (ea := enc1) (eb := idB)
  have hrem : ComputableInPolyTime enc2 unaryUnit
      (fun p : (List Bool × ℕ) × List Bool ↦
        ((List.range g).filter fun i ↦ p.2.getD i false).length) :=
    (pconst g).count_lt
      (pgetD ((pfst (ea := enc2) (eb := unaryUnit)).comp hst2)
        (psnd (ea := enc2) (eb := unaryUnit)))
  have hbs2 : ComputableInPolyTime enc2 idB (fun p : (List Bool × ℕ) × List Bool ↦ p.1.1) :=
    (pfst (ea := enc1) (eb := idB)).comp (pfst (ea := idB) (eb := unaryUnit))
  have hj : ComputableInPolyTime enc2 unaryUnit (fun p : (List Bool × ℕ) × List Bool ↦ p.1.2) :=
    (pfst (ea := enc1) (eb := idB)).comp (psnd (ea := idB) (eb := unaryUnit))
  have hb := pgetD hbs2 (psub (psub (hbs2.comp (computableInPolyTime_length idB)) (pconst 1)) hj)
  have hbNat :=
    (ComputableInPolyTime.ite hb (pconst (eb := unaryUnit) 1) (pconst (eb := unaryUnit) 0)).of_eq
      fun p ↦ by cases p.1.1.getD (p.1.1.length - 1 - p.1.2) false <;> rfl
  have hcur := padd (padd hrem hrem) hbNat
  have hqBit := ple (pconst g) hcur
  have hrem' := (hcur.prodMk (pconst g)).comp computableInPolyTime_mod_unary
  have hqLen := psub (hst2.comp (computableInPolyTime_length idB)) (pconst g)
  have hquot := hqLen.build_bool_list
    (pgetD ((pfst (ea := enc2) (eb := unaryUnit)).comp hst2)
      (padd (pconst g) (psnd (ea := enc2) (eb := unaryUnit))))
  have hinner : ∀ (a : ℕ) (b : Bool),
      a + a + (if b = true then 1 else 0) = 2 * a + b.toNat := by
    intro a b; cases b <;> simp <;> omega
  have hstep : ComputableInPolyTime enc2 idB (binDivConstStep g) :=
    (pappend (pappend ((hrem'.prodMk (pconst true)).comp computableInPolyTime_list_replicate)
      (((psub (pconst g) hrem').prodMk (pconst false)).comp computableInPolyTime_list_replicate))
      ((hqBit.prodMk hquot).comp computableInPolyTime_list_cons)).of_eq fun _ ↦ by
        dsimp only [Function.comp_apply, binDivConstStep, idB, id_eq]
        simp only [List.getD_eq_getElem?_getD, hinner]
  have hiter := (computableInPolyTime_length idB).iterate_unary
    (pconst (List.replicate g false)) hstep (Polynomial.C g + Polynomial.X) fun bs j hj_le ↦ by
      obtain ⟨rem, quot, _, hst, hqlen, _⟩ := binDivConst_iter_inv g hg bs j hj_le
      dsimp only [idB, id_eq] at hj_le
      rw [hst]; simp only [List.length_append, List.length_replicate, hqlen, idB, id_eq,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]; omega
  have hextr : ComputableInPolyTime idB idB
      (fun st : List Bool ↦ (List.range (st.length - g)).map fun i ↦ st.getD (g + i) false) :=
    (psub (computableInPolyTime_length idB) (pconst g)).build_bool_list
      (pgetD (pfst (ea := idB) (eb := unaryUnit))
        (padd (pconst g) (psnd (ea := idB) (eb := unaryUnit))))
  exact (hiter.comp hextr).of_eq fun _ ↦ rfl

/-! #### Rational Encoding via Constant-Denominator Reduction -/

private lemma rat_num_den_div_nat (z : ℤ) (D : ℕ) (hD : 0 < D) :
    let g := Nat.gcd D (z.natAbs % D)
    let q : ℚ := (z : ℚ) / (D : ℚ)
    q.num = (if z < 0 then -((z.natAbs / g : ℕ) : ℤ) else ((z.natAbs / g : ℕ) : ℤ)) ∧
    q.den = D / g := by
  dsimp only
  have hgcd_eq : Nat.gcd z.natAbs D = Nat.gcd D (z.natAbs % D) := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  set g := Nat.gcd D (z.natAbs % D)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hD
  have hgdvd_n : g ∣ z.natAbs := hgcd_eq ▸ Nat.gcd_dvd_left z.natAbs D
  have hgdvd_d : g ∣ D := hgcd_eq ▸ Nat.gcd_dvd_right z.natAbs D
  have hcop : Nat.Coprime (z.natAbs / g) (D / g) := by
    rw [← hgcd_eq]
    exact Nat.coprime_div_gcd_div_gcd (hgcd_eq.symm ▸ hg_pos)
  set z' : ℤ := if z < 0 then -((z.natAbs / g : ℕ) : ℤ) else ((z.natAbs / g : ℕ) : ℤ)
  set d' : ℕ := D / g
  have hd'_pos_nat : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hD hgdvd_d) hg_pos
  have hd'_ne : (d' : ℤ) ≠ 0 := by omega
  have hz'_abs : z'.natAbs = z.natAbs / g := by
    dsimp only [z']; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
  have hz_mul :
      z = (g : ℤ) * (if z < 0 then -((z.natAbs / g : ℕ) : ℤ) else ((z.natAbs / g : ℕ) : ℤ)) := by
    have hmul_abs : (z.natAbs : ℤ) = (g : ℤ) * ((z.natAbs / g : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hgdvd_n).symm
    split_ifs with hneg
    · have h1 : z = -(z.natAbs : ℤ) := by
        have h2 := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg); omega
      conv_lhs => rw [h1, hmul_abs]
      ring
    · have h1 : z = (z.natAbs : ℤ) := (Int.natAbs_of_nonneg (not_lt.mp hneg)).symm
      conv_lhs => rw [h1, hmul_abs]
  have hd_mul : (D : ℤ) = (g : ℤ) * (d' : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' hgdvd_d).symm
  have hq_eq : ((z : ℚ) / (D : ℚ)) = Rat.divInt z' (d' : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, div_eq_div_iff (Nat.cast_ne_zero.mpr hD.ne')
      (Nat.cast_ne_zero.mpr (by omega : d' ≠ 0))]
    have hcross : z * (d' : ℤ) = z' * (D : ℤ) := by
      dsimp only [z']
      conv_lhs => rw [hz_mul]
      conv_rhs => rw [hd_mul]
      ring
    exact_mod_cast hcross
  obtain ⟨c, hzc, hdc⟩ := Rat.num_den_mk hd'_ne hq_eq
  have hq_den_pos : (0 : ℤ) < (((z : ℚ) / (D : ℚ)).den : ℤ) :=
    Int.natCast_pos.mpr ((z : ℚ) / (D : ℚ)).pos
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle
    have hle' : c * (((z : ℚ) / (D : ℚ)).den : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hq_den_pos)
    have hd'_pos : (0 : ℤ) < (d' : ℤ) := by omega
    linarith
  have hc_eq : c = (c.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hc_pos)).symm
  have hdvd_z : c.natAbs ∣ z'.natAbs := ⟨((z : ℚ) / (D : ℚ)).num.natAbs, by
    have := congrArg Int.natAbs hzc; simpa [Int.natAbs_mul] using this⟩
  have hdvd_d : c.natAbs ∣ d' := ⟨((z : ℚ) / (D : ℚ)).den, by
    have := congrArg Int.natAbs hdc; simpa [Int.natAbs_mul] using this⟩
  have hc1 : c.natAbs = 1 := (Nat.coprime_self c.natAbs).mp
    (Nat.Coprime.coprime_dvd_left hdvd_z
      (Nat.Coprime.coprime_dvd_right hdvd_d (hz'_abs.symm ▸ hcop)))
  have hc_one : c = 1 := by omega
  rw [hc_one, one_mul] at hzc hdc
  exact ⟨hzc.symm, by exact_mod_cast hdc.symm⟩

private def encodeRatDivBranch (D : ℕ) (isNeg : Bool) (numBits : List Bool) : ℕ → List Bool
  | 0 =>
    let g := Nat.gcd D 0
    let q := binDivConst g numBits
    [isNeg && !(binLe q [])] ++ delimitBits q ++ delimitNat (D / g)
  | r + 1 =>
    if decide (binModConst D numBits = r + 1) then
      let g := Nat.gcd D (r + 1)
      let q := binDivConst g numBits
      [isNeg && !(binLe q [])] ++ delimitBits q ++ delimitNat (D / g)
    else
      encodeRatDivBranch D isNeg numBits r

private lemma encodeRatDivBranch_eq (D : ℕ) (isNeg : Bool) (numBits : List Bool) (k : ℕ)
    (hk : binModConst D numBits ≤ k) :
    encodeRatDivBranch D isNeg numBits k =
      let g := Nat.gcd D (binModConst D numBits)
      let q := binDivConst g numBits
      [isNeg && !(binLe q [])] ++ delimitBits q ++ delimitNat (D / g) := by
  induction k with
  | zero =>
    have h0 : binModConst D numBits = 0 := by omega
    simp [encodeRatDivBranch, h0]
  | succ k ih =>
    dsimp only [encodeRatDivBranch]
    split_ifs with heq
    · simp [of_decide_eq_true heq]
    · have hne : binModConst D numBits ≠ k + 1 := by simpa using heq
      exact ih (by omega)

private lemma encodeRatDivBranch_eq_encodeRat (D : ℕ) (hD : 0 < D) (isNeg : Bool)
    (numBits : List Bool) :
    encodeRatDivBranch D isNeg numBits (D - 1) =
      encodeRat
        (((if isNeg then -(binVal numBits : ℤ) else (binVal numBits : ℤ)) : ℚ) / (D : ℚ)) := by
  have hle : binModConst D numBits ≤ D - 1 := by
    rw [binModConst_eq D hD]; have := Nat.mod_lt (binVal numBits) hD; omega
  rw [encodeRatDivBranch_eq D isNeg numBits (D - 1) hle, binModConst_eq D hD]
  dsimp only
  set n := binVal numBits
  set z : ℤ := if isNeg then -(n : ℤ) else (n : ℤ)
  have hz_abs : z.natAbs = n := by dsimp only [z]; split_ifs <;> simp
  have hgcd_eq : Nat.gcd n D = Nat.gcd D (n % D) := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  set g := Nat.gcd D (n % D)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hD
  have hgdvd_n : g ∣ n := hgcd_eq ▸ Nat.gcd_dvd_left n D
  obtain ⟨hnum, hden⟩ := rat_num_den_div_nat z D hD
  rw [hz_abs] at hnum hden
  have hq_val : binVal (binDivConst g numBits) = n / g := binVal_binDivConst g hg_pos numBits
  have hnum_abs : (((z : ℚ) / (D : ℚ)).num).natAbs = n / g := by
    rw [hnum]
    change (if z < 0 then -((n / g : ℕ) : ℤ) else ((n / g : ℕ) : ℤ)).natAbs = n / g
    split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
  have hdiv_ne_iff : n / g ≠ 0 ↔ n ≠ 0 := by
    constructor
    · intro h0 hn0; rw [hn0] at h0; simp at h0
    · intro hn0
      have hpos_div : 1 ≤ n / g :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hgdvd_n) hg_pos
      omega
  have hz_neg_iff : z < 0 ↔ (isNeg = true ∧ n ≠ 0) := by
    change (if isNeg then -(n : ℤ) else (n : ℤ)) < 0 ↔ (isNeg = true ∧ n ≠ 0)
    cases isNeg <;> simp; omega
  have hq_neg_iff : ((z : ℚ) / (D : ℚ)).num < 0 ↔ z < 0 := by
    have hq_div : (((z : ℚ) / (D : ℚ)).num : ℚ) / (((z : ℚ) / (D : ℚ)).den : ℚ) =
        (z : ℚ) / (D : ℚ) := Rat.num_div_den _
    have hqden_pos : (0 : ℚ) < (((z : ℚ) / (D : ℚ)).den : ℚ) :=
      Nat.cast_pos.mpr ((z : ℚ) / (D : ℚ)).pos
    have hD_pos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
    have hq_lt : (z : ℚ) / (D : ℚ) < 0 ↔ z < 0 := by
      rw [div_neg_iff]
      constructor
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · linarith
        · exact_mod_cast h1
      · intro h1; exact Or.inr ⟨Int.cast_lt_zero.mpr h1, hD_pos⟩
    have hq_num_lt : (((z : ℚ) / (D : ℚ)).num : ℚ) / (((z : ℚ) / (D : ℚ)).den : ℚ) < 0 ↔
        ((z : ℚ) / (D : ℚ)).num < 0 := by
      rw [div_neg_iff]
      constructor
      · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · linarith
        · exact_mod_cast h1
      · intro h1; exact Or.inr ⟨Int.cast_lt_zero.mpr h1, hqden_pos⟩
    rw [← hq_lt, ← hq_num_lt, hq_div]
  have hnum_neg : decide (((z : ℚ) / (D : ℚ)).num < 0) =
      (isNeg && !(binLe (binDivConst g numBits) [])) := by
    rw [binLe_eq_decide, binVal_nil, hq_val, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Nat.le_zero, hq_neg_iff, hz_neg_iff, hdiv_ne_iff]
  have hz_cast : (if isNeg then -((n : ℤ) : ℚ) else ((n : ℤ) : ℚ)) = (z : ℚ) := by
    dsimp only [z]; split_ifs <;> simp
  rw [hz_cast, encodeRat_def, encodeSignedNat_def, delimitBits_eq_delimitNat,
    hq_val, hnum_abs, hden]
  have hif : (if ((z : ℚ) / (D : ℚ)).num < 0 then [true] else [false]) =
      [isNeg && !(binLe (binDivConst g numBits) [])] := by
    rw [← hnum_neg]
    by_cases hneg : ((z : ℚ) / (D : ℚ)).num < 0 <;> simp [hneg]
  rw [hif]

private lemma computableInPolyTime_encodeRatDivBranch {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} (D : ℕ) (hD : 0 < D) {isNeg : α → Bool} {numBits : α → List Bool}
    (hNeg : ComputableInPolyTime ea encodeBool isNeg)
    (hNum : ComputableInPolyTime ea idB numBits) (k : ℕ) :
    ComputableInPolyTime ea idB (fun x ↦ encodeRatDivBranch D (isNeg x) (numBits x) k) := by
  have hterm : ∀ r : ℕ, ComputableInPolyTime ea idB (fun x ↦
      let g := Nat.gcd D r
      let q := binDivConst g (numBits x)
      [isNeg x && !(binLe q [])] ++ delimitBits q ++ delimitNat (D / g)) := by
    intro r
    let g := Nat.gcd D r
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hD
    have hq : ComputableInPolyTime ea idB (fun x ↦ binDivConst g (numBits x)) :=
      hNum.comp (computableInPolyTime_binDivConst g hg)
    have hsign : ComputableInPolyTime ea idB
        (fun x ↦ [isNeg x && !(binLe (binDivConst g (numBits x)) [])]) :=
      (hNeg.and (pbinLe hq (pconst [])).not).comp computableInPolyTime_list_encodeBool_to_list
    exact pappend (pappend hsign (hq.comp computableInPolyTime_delimitBits))
      (pconst (delimitNat (D / g)))
  induction k with
  | zero => exact hterm 0
  | succ k ih =>
    have hcond : ComputableInPolyTime ea encodeBool
        (fun x ↦ decide (binModConst D (numBits x) = k + 1)) :=
      peq (hNum.comp (computableInPolyTime_binModConst D hD)) (pconst (k + 1))
    exact ComputableInPolyTime.ite hcond (hterm (k + 1)) ih

/-! #### Matrix, RHS, and Bound Encoding for `partitionToLinearOpt` -/

private def encodeRatMulNatBits (s : ℚ) (bs : List Bool) : List Bool :=
  let numBits := binMul (binOfUnary s.num.natAbs) bs
  encodeRatDivBranch s.den (decide (s < 0)) numBits (s.den - 1)

private lemma encodeRatMulNatBits_eq (s : ℚ) (bs : List Bool) :
    encodeRatMulNatBits s bs = encodeRat (s * (binVal bs : ℚ)) := by
  dsimp only [encodeRatMulNatBits]
  rw [encodeRatDivBranch_eq_encodeRat s.den s.pos]
  congr 1
  rw [binVal_binMul, binVal_binOfUnary, Nat.cast_mul]
  have hs_div : (s.num : ℚ) / (s.den : ℚ) = s := Rat.num_div_den s
  have hd : (0 : ℚ) < (s.den : ℚ) := Nat.cast_pos.mpr s.pos
  have hneg_iff : s < 0 ↔ s.num < 0 := by
    constructor
    · intro hlt
      rw [← hs_div] at hlt
      by_contra hge; push Not at hge
      have hnum_nonneg : (0 : ℚ) ≤ (s.num : ℚ) := by exact_mod_cast hge
      linarith [div_nonneg hnum_nonneg (le_of_lt hd)]
    · intro hlt
      rw [← hs_div]
      exact div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hlt) hd
  have hs_num : (if s < 0 then -(s.num.natAbs : ℤ) else (s.num.natAbs : ℤ)) = s.num := by
    split_ifs with hlt
    · have h2 := Int.ofNat_natAbs_of_nonpos (le_of_lt (hneg_iff.mp hlt)); omega
    · exact Int.natAbs_of_nonneg (not_lt.mp (mt hneg_iff.mpr hlt))
  calc ((if s < 0 then -((s.num.natAbs * binVal bs : ℕ) : ℤ)
          else ((s.num.natAbs * binVal bs : ℕ) : ℤ)) : ℚ) / (s.den : ℚ)
      = (((if s < 0 then -(s.num.natAbs : ℤ) else (s.num.natAbs : ℤ)) *
          (binVal bs : ℤ) : ℤ) : ℚ) / (s.den : ℚ) := by
          congr 1; split_ifs <;> simp
    _ = ((s.num : ℚ) / (s.den : ℚ)) * (binVal bs : ℚ) := by
          rw [hs_num]; push_cast; ring
    _ = s * (binVal bs : ℚ) := by rw [hs_div]

private lemma computableInPolyTime_encodeRatMulNatBits {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} (s : ℚ) {bs : α → List Bool}
    (hbs : ComputableInPolyTime ea idB bs) :
    ComputableInPolyTime ea idB (fun x ↦ encodeRatMulNatBits s (bs x)) := by
  have hcBits : ComputableInPolyTime ea idB (fun _ : α ↦ binOfUnary s.num.natAbs) :=
    (pconst (eb := unaryUnit) s.num.natAbs).comp computableInPolyTime_binOfUnary
  have hnum : ComputableInPolyTime ea idB (fun x ↦ binMul (binOfUnary s.num.natAbs) (bs x)) :=
    pbinMul hcBits hbs
  exact (computableInPolyTime_encodeRatDivBranch s.den s.pos
    (pconst (eb := encodeBool) (decide (s < 0))) hnum (s.den - 1)).of_eq fun _ ↦ rfl

private def signedVal (x : Bool × List Bool) : ℤ :=
  if x.1 then -(binVal x.2 : ℤ) else (binVal x.2 : ℤ)

private def signedAdd (x y : Bool × List Bool) : Bool × List Bool :=
  if x.1 == y.1 then (x.1, binAdd x.2 y.2)
  else if binLe y.2 x.2 then (x.1, binSub x.2 y.2)
  else (y.1, binSub y.2 x.2)

private lemma signedVal_signedAdd (x y : Bool × List Bool) :
    signedVal (signedAdd x y) = signedVal x + signedVal y := by
  cases hx : x.1 <;> cases hy : y.1 <;>
    simp only [signedAdd, hx, hy, Bool.false_beq, Bool.true_beq, Bool.not_true,
      Bool.not_false, ↓reduceIte]
  · simp [signedVal, hx, hy, binVal_binAdd]
  · by_cases hle : binLe y.2 x.2 = true
    · simp only [hle, ↓reduceIte, signedVal, hx, hy, Bool.false_eq_true, binVal_binSub]
      rw [binLe_eq_decide] at hle; have := of_decide_eq_true hle; omega
    · simp only [hle, Bool.false_eq_true, ↓reduceIte, signedVal, hx, hy, binVal_binSub]
      rw [binLe_eq_decide] at hle; have : binVal x.2 < binVal y.2 := by simp at hle; omega
      omega
  · by_cases hle : binLe y.2 x.2 = true
    · simp only [hle, ↓reduceIte, signedVal, hx, hy, Bool.false_eq_true, binVal_binSub]
      rw [binLe_eq_decide] at hle; have := of_decide_eq_true hle; omega
    · simp only [hle, Bool.false_eq_true, ↓reduceIte, signedVal, hx, hy, binVal_binSub]
      rw [binLe_eq_decide] at hle; have : binVal x.2 < binVal y.2 := by simp at hle; omega
      omega
  · simp only [signedVal, hx, hy, ↓reduceIte, binVal_binAdd, Nat.cast_add]; ring

private lemma computableInPolyTime_signedAdd_pair {α αΓ : Type}
    {ea : α → List αΓ} {f g : α → Bool × List Bool}
    (hf : ComputableInPolyTime ea (encodeProdList encodeBool idB) f)
    (hg : ComputableInPolyTime ea (encodeProdList encodeBool idB) g) :
    ComputableInPolyTime ea (encodeProdList encodeBool idB) (fun x ↦ signedAdd (f x) (g x)) := by
  let enc := encodeProdList encodeBool idB
  have hfx1 : ComputableInPolyTime ea encodeBool (fun x ↦ (f x).1) :=
    hf.comp (pfst (ea := encodeBool) (eb := idB))
  have hfx2 : ComputableInPolyTime ea idB (fun x ↦ (f x).2) :=
    hf.comp (psnd (ea := encodeBool) (eb := idB))
  have hgy1 : ComputableInPolyTime ea encodeBool (fun x ↦ (g x).1) :=
    hg.comp (pfst (ea := encodeBool) (eb := idB))
  have hgy2 : ComputableInPolyTime ea idB (fun x ↦ (g x).2) :=
    hg.comp (psnd (ea := encodeBool) (eb := idB))
  have hb1 : ComputableInPolyTime ea enc (fun x ↦ ((f x).1, binAdd (f x).2 (g x).2)) :=
    hfx1.prodMk (pbinAdd hfx2 hgy2)
  have hb2 : ComputableInPolyTime ea enc (fun x ↦ ((f x).1, binSub (f x).2 (g x).2)) :=
    hfx1.prodMk ((hfx2.prodMk hgy2).comp computableInPolyTime_binSub)
  have hb3 : ComputableInPolyTime ea enc (fun x ↦ ((g x).1, binSub (g x).2 (f x).2)) :=
    hgy1.prodMk ((hgy2.prodMk hfx2).comp computableInPolyTime_binSub)
  exact ComputableInPolyTime.ite (hfx1.beq_bool hgy1) hb1
    (ComputableInPolyTime.ite (pbinLe hgy2 hfx2) hb2 hb3)

private def encodeBoundBits (c₂ c₁ c₀ : ℚ) (L : List Bool) : List Bool :=
  let kBits := binOfUnary (numItems L + 1)
  let kSqBits := binMul kBits kBits
  let a₂ : ℤ := c₂.num * ((c₁.den * c₀.den : ℕ) : ℤ)
  let a₁ : ℤ := c₁.num * ((c₂.den * c₀.den : ℕ) : ℤ)
  let a₀ : ℤ := c₀.num * ((c₂.den * c₁.den : ℕ) : ℤ)
  let D : ℕ := c₂.den * c₁.den * c₀.den
  let t₂ : Bool × List Bool := (decide (a₂ < 0), binMul (binOfUnary a₂.natAbs) kSqBits)
  let t₁ : Bool × List Bool := (decide (a₁ < 0), binMul (binOfUnary a₁.natAbs) kBits)
  let t₀ : Bool × List Bool := (decide (a₀ < 0), binOfUnary a₀.natAbs)
  let nBits := signedAdd (signedAdd t₂ t₁) t₀
  encodeRatDivBranch D nBits.1 nBits.2 (D - 1)

private lemma encodeBoundBits_eq (c₂ c₁ c₀ : ℚ) (L : List Bool) :
    let k : ℚ := ((numItems L + 1 : ℕ) : ℚ)
    encodeBoundBits c₂ c₁ c₀ L = encodeRat (c₂ * k ^ 2 + c₁ * k + c₀) := by
  intro k
  dsimp only [encodeBoundBits]
  set D : ℕ := c₂.den * c₁.den * c₀.den
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos c₂.pos c₁.pos) c₀.pos
  rw [encodeRatDivBranch_eq_encodeRat D hD]
  congr 1
  set kN := numItems L + 1
  set a₂ : ℤ := c₂.num * ((c₁.den * c₀.den : ℕ) : ℤ)
  set a₁ : ℤ := c₁.num * ((c₂.den * c₀.den : ℕ) : ℤ)
  set a₀ : ℤ := c₀.num * ((c₂.den * c₁.den : ℕ) : ℤ)
  have hterm : ∀ (a : ℤ) (u : List Bool),
      signedVal (decide (a < 0), binMul (binOfUnary a.natAbs) u) = a * (binVal u : ℤ) := by
    intro a u
    dsimp only [signedVal]
    rw [binVal_binMul, binVal_binOfUnary]
    split_ifs with hlt
    · have hlt' : a < 0 := of_decide_eq_true hlt
      have ha : -(a.natAbs : ℤ) = a := by
        have h2 := Int.ofNat_natAbs_of_nonpos (le_of_lt hlt'); omega
      rw [Nat.cast_mul, ← neg_mul]; exact congrArg (· * (binVal u : ℤ)) ha
    · have hge : 0 ≤ a := not_lt.mp (by simpa using hlt)
      have ha : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg hge
      rw [Nat.cast_mul]; exact congrArg (· * (binVal u : ℤ)) ha
  have ht₀ : signedVal (decide (a₀ < 0), binOfUnary a₀.natAbs) = a₀ := by
    dsimp only [signedVal]
    rw [binVal_binOfUnary]
    split_ifs with hlt
    · have hlt' : a₀ < 0 := of_decide_eq_true hlt
      have h2 := Int.ofNat_natAbs_of_nonpos (le_of_lt hlt'); omega
    · exact Int.natAbs_of_nonneg (not_lt.mp (by simpa using hlt))
  set nBits := signedAdd
    (signedAdd (decide (a₂ < 0), binMul (binOfUnary a₂.natAbs)
        (binMul (binOfUnary kN) (binOfUnary kN)))
      (decide (a₁ < 0), binMul (binOfUnary a₁.natAbs) (binOfUnary kN)))
    (decide (a₀ < 0), binOfUnary a₀.natAbs)
  have hnVal : signedVal nBits = a₂ * (kN : ℤ) ^ 2 + a₁ * (kN : ℤ) + a₀ := by
    dsimp only [nBits]
    rw [signedVal_signedAdd, signedVal_signedAdd, hterm, hterm, ht₀,
      binVal_binMul, binVal_binOfUnary]
    push_cast; ring
  have hcast_sgn :
      (if nBits.1 = true then -((binVal nBits.2 : ℕ) : ℚ) else ((binVal nBits.2 : ℕ) : ℚ)) =
      ((signedVal nBits : ℤ) : ℚ) := by
    dsimp only [signedVal]; split_ifs <;> simp
  change (if nBits.1 = true then -((binVal nBits.2 : ℕ) : ℚ) else ((binVal nBits.2 : ℕ) : ℚ)) /
    (D : ℚ) = _
  rw [hcast_sgn, hnVal]
  have hc₂ : (c₂.num : ℚ) / (c₂.den : ℚ) = c₂ := Rat.num_div_den c₂
  have hc₁ : (c₁.num : ℚ) / (c₁.den : ℚ) = c₁ := Rat.num_div_den c₁
  have hc₀ : (c₀.num : ℚ) / (c₀.den : ℚ) = c₀ := Rat.num_div_den c₀
  have hd₂ : (c₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c₂.pos.ne'
  have hd₁ : (c₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c₁.pos.ne'
  have hd₀ : (c₀.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c₀.pos.ne'
  rw [← hc₂, ← hc₁, ← hc₀]
  dsimp only [D, a₂, a₁, a₀, k, kN]
  push_cast
  field_simp [hd₂, hd₁, hd₀]

private def matEntryWord (scale : ℚ) (L : List Bool) (r c : ℕ) : List Bool :=
  let m' := (numItems L + 1) * (numItems L + 1)
  if decide (r = 0) then
    if decide (c < m') then encodeRatMulNatBits scale (dBits L c)
    else encodeRatMulNatBits (-scale) (dBits L (c - m'))
  else
    if decide (c < m') then
      if decide (r - 1 = c) then encodeRat scale else encodeRat 0
    else
      if decide (r - 1 = c - m') then encodeRat scale else encodeRat 0

private def rhsEntryWord (scale : ℚ) (r : ℕ) : List Bool :=
  if decide (r = 0) then encodeRat 0 else encodeRat scale

private def encodeValidLinearOptWord (scale c₂ c₁ c₀ : ℚ) (L : List Bool) : List Bool :=
  let m' := (numItems L + 1) * (numItems L + 1)
  let rows := m' + 1
  let cols := m' + m'
  let matBits := (List.range rows).flatMap fun r ↦
    (List.range cols).flatMap fun c ↦ matEntryWord scale L r c
  let rhsBits := (List.range rows).flatMap fun r ↦ rhsEntryWord scale r
  delimitBits (binOfUnary rows) ++ delimitBits (binOfUnary cols) ++
    matBits ++ rhsBits ++ encodeBoundBits c₂ c₁ c₀ L

private lemma flatMap_finRange_eq_range {n : ℕ} (f : Fin n → List Bool) :
    (List.finRange n).flatMap f =
      (List.range n).flatMap fun i ↦ if h : i < n then f ⟨i, h⟩ else [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, Fin.zero_eta]
    congr 1
    rw [ih (fun i ↦ f i.succ)]
    refine List.flatMap_congr fun i _ ↦ ?_
    by_cases hi : i < n
    · have hi' : i + 1 < n + 1 := Nat.succ_lt_succ hi; simp [hi, hi']
    · have hi' : ¬ (i + 1 < n + 1) := Nat.not_lt_of_ge (by omega); simp [hi, hi']

private lemma encodeValidLinearOptWord_eq (scale c₂ c₁ c₀ : ℚ) (ds : List ℕ)
    (h : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d) :
    encodeValidLinearOptWord scale c₂ c₁ c₀ (encodeBinaryNatList ds) =
      encodeLinearOpt (partitionToLinearOpt scale c₂ c₁ c₀ ds) := by
  rw [partitionToLinearOpt_of_valid scale c₂ c₁ c₀ h, encodeLinearOpt_def]
  dsimp only [encodeValidLinearOptWord, matEntryWord, rhsEntryWord]
  rw [encodeBoundBits_eq, numItems_encodeBinaryNatList ds]
  set k := ds.length + 1
  set m' := k * k
  rw [delimitBits_eq_delimitNat, binVal_binOfUnary,
    delimitBits_eq_delimitNat, binVal_binOfUnary]
  congr 1
  · congr 1
    · congr 1
      · rw [flatMap_finRange_eq_range]
        refine List.flatMap_congr fun r hr ↦ ?_
        have hr_lt : r < m' + 1 := List.mem_range.mp hr
        simp only [hr_lt, ↓reduceDIte, flatMap_finRange_eq_range]
        refine List.flatMap_congr fun c hc ↦ ?_
        have hc_lt : c < m' + m' := List.mem_range.mp hc
        simp only [hc_lt, ↓reduceDIte]
        cases r with
        | zero =>
          have hr0 : (⟨0, hr_lt⟩ : Fin (m' + 1)) = 0 := Fin.ext rfl
          rw [hr0]
          simp only [decide_true, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
          by_cases hcm : c < m'
          · have hcast : (⟨c, hc_lt⟩ : Fin (m' + m')) = Fin.castAdd m' ⟨c, hcm⟩ := Fin.ext rfl
            rw [hcast, partitionMatrixRat_zero_castAdd, ite_eq_left_iff.mpr (by simp [hcm]),
              encodeRatMulNatBits_eq, dBits_encodeBinaryNatList]
          · have hcm' : c - m' < m' := by omega
            have hnat : (⟨c, hc_lt⟩ : Fin (m' + m')) = (⟨c - m', hcm'⟩ : Fin m').addNat m' :=
              Fin.ext (by simp; omega)
            rw [hnat, partitionMatrixRat_zero_natAdd, ite_eq_right_iff.mpr (by simp [hcm]),
              encodeRatMulNatBits_eq, dBits_encodeBinaryNatList]
            simp only [neg_mul, mul_neg]
        | succ r' =>
          have hr'_lt : r' < m' := by omega
          have hsucc : (⟨r' + 1, hr_lt⟩ : Fin (m' + 1)) = (⟨r', hr'_lt⟩ : Fin m').succ :=
            Fin.ext rfl
          rw [hsucc]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
            ↓reduceIte, Nat.add_sub_cancel, Matrix.smul_apply, smul_eq_mul]
          by_cases hcm : c < m'
          · have hcast : (⟨c, hc_lt⟩ : Fin (m' + m')) = Fin.castAdd m' ⟨c, hcm⟩ := Fin.ext rfl
            rw [hcast, partitionMatrixRat_succ_castAdd, ite_eq_left_iff.mpr (by simp [hcm])]
            by_cases heq : r' = c
            · subst heq; simp only [decide_true, ↓reduceIte, mul_one]
            · have hne : (⟨r', hr'_lt⟩ : Fin m') ≠ ⟨c, hcm⟩ := fun h ↦ heq (Fin.ext_iff.mp h)
              simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, hne, mul_zero]
          · have hcm' : c - m' < m' := by omega
            have hnat : (⟨c, hc_lt⟩ : Fin (m' + m')) = (⟨c - m', hcm'⟩ : Fin m').addNat m' :=
              Fin.ext (by simp; omega)
            rw [hnat, partitionMatrixRat_succ_natAdd, ite_eq_right_iff.mpr (by simp [hcm])]
            by_cases heq : r' = c - m'
            · simp only [heq, decide_true, ↓reduceIte, mul_one]
            · have hne : (⟨r', hr'_lt⟩ : Fin m') ≠ ⟨c - m', hcm'⟩ := fun h ↦ heq (Fin.ext_iff.mp h)
              simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, hne, mul_zero]
    · rw [flatMap_finRange_eq_range]
      refine List.flatMap_congr fun r hr ↦ ?_
      have hr_lt : r < m' + 1 := List.mem_range.mp hr
      simp only [hr_lt, ↓reduceDIte]
      cases r with
      | zero =>
        have h0 : (⟨0, hr_lt⟩ : Fin (m' + 1)) = 0 := Fin.ext rfl
        rw [h0]; simp only [decide_true, ↓reduceIte, partitionRhsRat_zero, mul_zero]
      | succ r' =>
        have hr'_lt : r' < m' := by omega
        have hsucc : (⟨r' + 1, hr_lt⟩ : Fin (m' + 1)) = (⟨r', hr'_lt⟩ : Fin m').succ :=
          Fin.ext rfl
        rw [hsucc]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, partitionRhsRat_succ, mul_one]

private lemma computableInPolyTime_inputParsers :
    ComputableInPolyTime idB unaryUnit numItems ∧
    ComputableInPolyTime (encodeProdList idB unaryUnit) idB (fun q ↦ dBits q.1 q.2) := by
  let enc1 := encodeProdList idB unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hlenB : ComputableInPolyTime idB unaryUnit List.length := computableInPolyTime_length idB
  have hhalf : ComputableInPolyTime idB unaryUnit halfLen := by
    have hk : ComputableInPolyTime enc1 unaryUnit Prod.snd := psnd
    have h2k1 := padd (padd hk hk) (pconst 1)
    exact (hlenB.count_lt (plt h2k1 (pfst.comp hlenB))).of_eq fun L ↦ by simp [halfLen, two_mul]
  have hdelim1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ delimBeforeBin q.1 q.2) := by
    have hL2 : ComputableInPolyTime enc2 idB (fun r ↦ r.1.1) := (pfst (eb := unaryUnit)).comp pfst
    have hq2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
    exact ((psnd (ea := idB)).count_lt (pgetD hL2 (padd hq2 hq2)).not).of_eq fun q ↦ by
      simp [delimBeforeBin, two_mul]
  have hnum : ComputableInPolyTime idB unaryUnit numItems :=
    ((computableInPolyTime_id idB).prodMk hhalf).comp hdelim1
  have hdBits : ComputableInPolyTime enc1 idB (fun q ↦ dBits q.1 q.2) := by
    have hp1 : ComputableInPolyTime enc2 enc1 Prod.fst := pfst
    have hL2 : ComputableInPolyTime enc2 idB (fun r ↦ r.1.1) := hp1.comp pfst
    have hi2 : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.2) := hp1.comp psnd
    have hp2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
    have hdb := (hL2.prodMk hp2).comp hdelim1
    have hcond := (peq hdb hi2).and (pgetD hL2 (padd hp2 hp2))
    have hbit := (pgetD hL2 (padd (padd hp2 hp2) (pconst 1))).comp
      computableInPolyTime_list_encodeBool_to_list
    exact ((pfst.comp hhalf).build_flatMap_bool
      (ComputableInPolyTime.ite hcond hbit (pconst []))).of_eq fun q ↦ by
        simp [dBits, two_mul]
  exact ⟨hnum, hdBits⟩

private lemma computableInPolyTime_encodeValidLinearOptWord (scale c₂ c₁ c₀ : ℚ) :
    ComputableInPolyTime idB idB (encodeValidLinearOptWord scale c₂ c₁ c₀) := by
  obtain ⟨hnum, hdBits⟩ := computableInPolyTime_inputParsers
  let enc1 := encodeProdList idB unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hk : ComputableInPolyTime idB unaryUnit (fun L ↦ numItems L + 1) := padd hnum (pconst 1)
  have hm' : ComputableInPolyTime idB unaryUnit (fun L ↦ (numItems L + 1) * (numItems L + 1)) :=
    pmul hk hk
  have hrows : ComputableInPolyTime idB unaryUnit
      (fun L ↦ (numItems L + 1) * (numItems L + 1) + 1) := padd hm' (pconst 1)
  have hcols : ComputableInPolyTime idB unaryUnit
      (fun L ↦ (numItems L + 1) * (numItems L + 1) + (numItems L + 1) * (numItems L + 1)) :=
    padd hm' hm'
  have hmatEntry : ComputableInPolyTime enc2 idB
      (fun p : (List Bool × ℕ) × ℕ ↦ matEntryWord scale p.1.1 p.1.2 p.2) := by
    have hp1 : ComputableInPolyTime enc2 enc1 Prod.fst := pfst
    have hL2 : ComputableInPolyTime enc2 idB (fun p ↦ p.1.1) := hp1.comp pfst
    have hr2 : ComputableInPolyTime enc2 unaryUnit (fun p ↦ p.1.2) := hp1.comp psnd
    have hc2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
    have hm'2 := hL2.comp hm'
    have hb0 := ComputableInPolyTime.ite (plt hc2 hm'2)
      (computableInPolyTime_encodeRatMulNatBits scale ((hL2.prodMk hc2).comp hdBits))
      (computableInPolyTime_encodeRatMulNatBits (-scale) ((hL2.prodMk (psub hc2 hm'2)).comp hdBits))
    have hcScale : ComputableInPolyTime enc2 idB (fun _ : (List Bool × ℕ) × ℕ ↦ encodeRat scale) :=
      pconst (ea := enc2) (eb := idB) (encodeRat scale)
    have hcZero : ComputableInPolyTime enc2 idB (fun _ : (List Bool × ℕ) × ℕ ↦ encodeRat 0) :=
      pconst (ea := enc2) (eb := idB) (encodeRat 0)
    have hb1 := ComputableInPolyTime.ite (plt hc2 hm'2)
      (ComputableInPolyTime.ite
        (peq (psub hr2 (pconst (ea := enc2) (eb := unaryUnit) 1)) hc2) hcScale hcZero)
      (ComputableInPolyTime.ite
        (peq (psub hr2 (pconst (ea := enc2) (eb := unaryUnit) 1)) (psub hc2 hm'2)) hcScale hcZero)
    exact ComputableInPolyTime.ite (peq hr2 (pconst (ea := enc2) (eb := unaryUnit) 0)) hb0 hb1
  have hmat := hrows.build_flatMap_bool
    (((pfst (ea := idB) (eb := unaryUnit)).comp hcols).build_flatMap_bool hmatEntry)
  have hrhs := hrows.build_flatMap_bool
    (ComputableInPolyTime.ite (peq (psnd (ea := idB) (eb := unaryUnit)) (pconst 0))
      (pconst (encodeRat 0)) (pconst (encodeRat scale)))
  have hboundBits : ComputableInPolyTime idB idB (encodeBoundBits c₂ c₁ c₀) := by
    let a₂ : ℤ := c₂.num * ((c₁.den * c₀.den : ℕ) : ℤ)
    let a₁ : ℤ := c₁.num * ((c₂.den * c₀.den : ℕ) : ℤ)
    let a₀ : ℤ := c₀.num * ((c₂.den * c₁.den : ℕ) : ℤ)
    let D : ℕ := c₂.den * c₁.den * c₀.den
    have hD : 0 < D := Nat.mul_pos (Nat.mul_pos c₂.pos c₁.pos) c₀.pos
    let encS := encodeProdList encodeBool idB
    have hkB := pbinOfU hk
    have htermB : ∀ (a : ℤ) {u : List Bool → List Bool}, ComputableInPolyTime idB idB u →
        ComputableInPolyTime idB encS
          (fun L ↦ (decide (a < 0), binMul (binOfUnary a.natAbs) (u L))) :=
      fun a {_} hu ↦ (pconst (eb := encodeBool) (decide (a < 0))).prodMk
        (pbinMul ((pconst (eb := unaryUnit) a.natAbs).comp computableInPolyTime_binOfUnary) hu)
    have ht₀ : ComputableInPolyTime idB encS
        (fun _ : List Bool ↦ (decide (a₀ < 0), binOfUnary a₀.natAbs)) :=
      (pconst (eb := encodeBool) (decide (a₀ < 0))).prodMk
        ((pconst (eb := unaryUnit) a₀.natAbs).comp computableInPolyTime_binOfUnary)
    have hnB := computableInPolyTime_signedAdd_pair
      (computableInPolyTime_signedAdd_pair (htermB a₂ (pbinMul hkB hkB)) (htermB a₁ hkB)) ht₀
    exact (computableInPolyTime_encodeRatDivBranch D hD
      (hnB.comp (pfst (ea := encodeBool) (eb := idB)))
      (hnB.comp (psnd (ea := encodeBool) (eb := idB))) (D - 1)).of_eq fun _ ↦ rfl
  exact pappend (pappend (pappend (pappend
    ((pbinOfU hrows).comp computableInPolyTime_delimitBits)
    ((pbinOfU hcols).comp computableInPolyTime_delimitBits)) hmat) hrhs) hboundBits

end PolyTimeMachinery

/-! ### Section 4: Polynomial-Time Reduction and $\mathrm{NP}$-Hardness Transfer -/

/-- The reduction map `partitionToLinearOpt scale c₂ c₁ c₀` is computable in deterministic
polynomial time from `Computability.encodeBinaryNatList` to `encodeLinearOpt`. -/
theorem computableInPolyTime_partitionToLinearOpt (scale c₂ c₁ c₀ : ℚ) :
    Computability.ComputableInPolyTime Computability.encodeBinaryNatList encodeLinearOpt
      (partitionToLinearOpt scale c₂ c₁ c₀) := by
  obtain ⟨hnum, hdBits⟩ := computableInPolyTime_inputParsers
  have hvalid : ComputableInPolyTime idB encodeBool validBits :=
    (ple (pconst 2) hnum).and (hnum.forall_lt (pbinLe (pconst [true]) hdBits))
  have hfull : ComputableInPolyTime idB idB
      (fun L ↦ if validBits L then encodeValidLinearOptWord scale c₂ c₁ c₀ L
        else encodeLinearOpt dummyNoLinearOptInstance) :=
    ComputableInPolyTime.ite hvalid (computableInPolyTime_encodeValidLinearOptWord scale c₂ c₁ c₀)
      (pconst (encodeLinearOpt dummyNoLinearOptInstance))
  refine hfull.reencode fun ds ↦ ?_
  rw [validBits_encodeBinaryNatList]
  by_cases hv : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d
  · have hdec : decide (2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d) = true := decide_eq_true hv
    simp only [hdec, ↓reduceIte, encodeValidLinearOptWord_eq scale c₂ c₁ c₀ ds hv]
  · have hdec : decide (2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d) = false := decide_eq_false hv
    simp only [hdec, Bool.false_eq_true, ↓reduceIte,
      partitionToLinearOpt_of_not_valid scale c₂ c₁ c₀ hv]

/-- Any language `L : Set LinearOptInstance` matching `Computability.posPartitionLanguage`
under `partitionToLinearOpt scale c₂ c₁ c₀` receives a polynomial-time many-one reduction from
`Computability.posPartitionLanguage`. -/
theorem polyTimeManyOneReducible_partitionToLinearOpt_of_iff (scale c₂ c₁ c₀ : ℚ)
    (L : Set LinearOptInstance)
    (hiff : ∀ ds : List ℕ,
      ds ∈ Computability.posPartitionLanguage ↔ partitionToLinearOpt scale c₂ c₁ c₀ ds ∈ L) :
    Computability.PolyTimeManyOneReducible Computability.encodeBinaryNatList encodeLinearOpt
      Computability.posPartitionLanguage L :=
  Computability.polyTimeManyOneReducible_iff.mpr
    ⟨partitionToLinearOpt scale c₂ c₁ c₀,
     computableInPolyTime_partitionToLinearOpt scale c₂ c₁ c₀, hiff⟩

/-- Any language `L : Set LinearOptInstance` matching `Computability.posPartitionLanguage`
under `partitionToLinearOpt scale c₂ c₁ c₀` is unconditionally $\mathrm{NP}$-hard under
`encodeLinearOpt`. -/
theorem isNPHard_of_partitionToLinearOpt_iff (scale c₂ c₁ c₀ : ℚ) (L : Set LinearOptInstance)
    (hiff : ∀ ds : List ℕ,
      ds ∈ Computability.posPartitionLanguage ↔ partitionToLinearOpt scale c₂ c₁ c₀ ds ∈ L) :
    Computability.IsNPHard encodeLinearOpt L :=
  Computability.IsNPHard.of_threeSAT_reducible
    (Computability.polyTimeManyOneReducible_threeSAT_posPartition.trans
      (polyTimeManyOneReducible_partitionToLinearOpt_of_iff scale c₂ c₁ c₀ L hiff))

end Papers.arxiv_2411_03216
