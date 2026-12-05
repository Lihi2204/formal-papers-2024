module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianfan Wang, Yiwen Wang, Yixin Wang, Jifan
   Liang, Xiao Ma, "Random Staircase Generator Matrix Codes: Performance Analysis and
   Construction", arXiv:2402.16245 (v1), https://arxiv.org/abs/2402.16245. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2402_16245.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LC-ROSD Representative Basis Selection, Parallel Gaussian Elimination, and Local Constraints

Formalization of the representative ordered statistics decoding with local constraints (LC-ROSD)
algorithm and parallel Gaussian elimination (Algorithm 1) for staircase generator matrix codes:

- Log-likelihood ratios (`channelLLR`), hard-decision demodulation (`hardDecision`), bit
  reliabilities (`bitReliability`), soft weights (`softWeight`), the likelihood-ratio identity
  `softWeight_eq_logb_dmcExtend`, and block additivity under column permutations
  (`softWeight_permute_split`).
- Representative staircase column-interleaving permutation selection (`IsLCROSDColPerm`,
  `exists_isLCROSDColPerm`) guaranteeing that the selected $k \times k$ submatrix $\mathbf{L}$ is
  lower triangular with $1$s on the diagonal (`isLowerTriangularOneDiag_of_isLCROSDColPerm`), while
  $\mathbf{Q}_1$ captures the $\delta$ most reliable remaining columns.
- Row-independent parallel Gaussian elimination (`parallelGE`, Algorithm 1), proving that each
  row is reduced independently without inter-row data dependencies to yield
  $\widetilde{\mathbf{G}} = [\mathbf{I}_k \mid \mathbf{P}] = \mathbf{L}^{-1}\mathbf{G}\mathbf{\Pi}$
  generating the exact same linear code (`leftBlock_parallelGE_eq_one`,
  `parallelGE_generatedBy_eq`, `parallelGE_eq_inv_mul`).
- Re-encoding and local constraint decomposition (`lcrosd_reencoding_iff`).

## Main declarations

- `Papers.arxiv_2402_16245.channelLLR`, `Papers.arxiv_2402_16245.hardDecision`,
  `Papers.arxiv_2402_16245.bitReliability`, `Papers.arxiv_2402_16245.softWeight`,
  `Papers.arxiv_2402_16245.softWeight_eq_logb_dmcExtend`,
  `Papers.arxiv_2402_16245.softWeight_permute_split`.
- `Papers.arxiv_2402_16245.IsLowerTriangularOneDiag`,
  `Papers.arxiv_2402_16245.IsLCROSDColPerm`,
  `Papers.arxiv_2402_16245.exists_isLCROSDColPerm`,
  `Papers.arxiv_2402_16245.isLowerTriangularOneDiag_of_isLCROSDColPerm`.
- `Papers.arxiv_2402_16245.parallelGE`,
  `Papers.arxiv_2402_16245.leftBlock_parallelGE_eq_one`,
  `Papers.arxiv_2402_16245.parallelGE_generatedBy_eq`,
  `Papers.arxiv_2402_16245.parallelGE_eq_inv_mul`.
- `Papers.arxiv_2402_16245.lcrosd_reencoding_iff`.

## Source correspondence

Corresponds to `Random_Staircase_Generator_Matrix_Code_Ensembles.tex`
(`arXiv:2402.16245v1`), Section `\label{sec3}` Subsection A:
- LLR, hard-decision, reliability, and soft weight: Eqs. (20)–(24) (`channelLLR`, `hardDecision`,
  `softWeight`, `softWeight_eq_logb_dmcExtend`).
- Representative basis permutation $\mathbf{\Pi}$ and lower-triangular $\mathbf{L}$: Eq. (20)
  (`exists_isLCROSDColPerm`, `isLowerTriangularOneDiag_of_isLCROSDColPerm`).
- Parallel Gaussian Elimination: Algorithm 1 (`\label{algorithm:GE}`, `parallelGE`,
  `leftBlock_parallelGE_eq_one`, `parallelGE_eq_inv_mul`).
- Re-encoding and local constraints: Eqs. (22)–(23) (`lcrosd_reencoding_iff`).

## Formalization Notes

In Algorithm 1 (`\label{algorithm:GE}`, line 630), the pseudocode inside `RowReduction(ℓ)` writes
`${\bf \widetilde{G}}(\ell,:) \leftarrow {\bf \widetilde{G}}(\ell,:)+{\bf G}(\ell,:)` instead of
adding row $i$ (`+ {\bf G}(i,:)`). `parallelGE` implements the row-index-$i$ update
`row + G' ⟨idx, h⟩`, which reduces column `idx` to zero and yields $[\mathbf{I}_k \mid \mathbf{P}]$.
-/

@[expose] public section

open scoped BigOperators
open Finset InformationTheory Matrix TauCeti

namespace Papers.arxiv_2402_16245

/-! ### Log-likelihood ratios, hard decisions, and soft weight -/

section SoftWeight

/-- Base-2 log-likelihood ratio $\lambda(y) = \log_2(W(0, y) / W(1, y))$. -/
noncomputable def channelLLR {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) (y : Y) : ℝ :=
  Real.logb 2 ((W 0 y).toReal / (W 1 y).toReal)

/-- Hard-decision bit $z(y) = 1$ if $\lambda(y) < 0$ and $0$ otherwise. -/
noncomputable def hardDecision {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) (y : Y) : ZMod 2 :=
  if channelLLR W y < 0 then 1 else 0

/-- Bit reliability $|\lambda(y)|$. -/
noncomputable def bitReliability {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) (y : Y) : ℝ :=
  |channelLLR W y|

/-- Soft weight $\Gamma(\bm{e}) = \sum_{i : \mathrm{Fin}\,n} e_i |\lambda_i|$ of a binary test
error pattern `e`. -/
def softWeight {n : ℕ} (rel : Fin n → ℝ) (e : Fin n → ZMod 2) : ℝ :=
  ∑ i : Fin n, if e i = 1 then rel i else 0

/-- Definitional unfolding of `softWeight`. -/
lemma softWeight_def {n : ℕ} (rel : Fin n → ℝ) (e : Fin n → ZMod 2) :
    softWeight rel e = ∑ i : Fin n, if e i = 1 then rel i else 0 := rfl

/-- Soft weight is always nonnegative when bit reliabilities are nonnegative. -/
theorem softWeight_nonneg {n : ℕ} {rel : Fin n → ℝ} (hrel : ∀ i, 0 ≤ rel i)
    (e : Fin n → ZMod 2) : 0 ≤ softWeight rel e := by
  rw [softWeight_def]
  refine sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact hrel i
  · exact le_rfl

/-- Likelihood-ratio identity for soft weight (Eq. (24)): for positive channel likelihoods,
$\log_2(W^n(\bm{y} \mid \bm{z}) / W^n(\bm{y} \mid \bm{z} + \bm{e})) = \Gamma(\bm{e})$. -/
theorem softWeight_eq_logb_dmcExtend {Y : Type*} {n : ℕ} (W : DiscreteChannel (ZMod 2) Y)
    (y : Fin n → Y) (hpos : ∀ i : Fin n, 0 < (W 0 (y i)).toReal ∧ 0 < (W 1 (y i)).toReal)
    (e : Fin n → ZMod 2) :
    Real.logb 2
      ((dmcExtend n W (fun i ↦ hardDecision W (y i)) y).toReal /
        (dmcExtend n W (fun i ↦ hardDecision W (y i) + e i) y).toReal) =
      softWeight (fun i ↦ bitReliability W (y i)) e := by
  have hnum : (dmcExtend n W (fun i ↦ hardDecision W (y i)) y).toReal =
      ∏ i : Fin n, (W (hardDecision W (y i)) (y i)).toReal := by
    rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
  have hden : (dmcExtend n W (fun i ↦ hardDecision W (y i) + e i) y).toReal =
      ∏ i : Fin n, (W (hardDecision W (y i) + e i) (y i)).toReal := by
    rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
  have hdiv : (∏ i : Fin n, (W (hardDecision W (y i)) (y i)).toReal) /
      (∏ i : Fin n, (W (hardDecision W (y i) + e i) (y i)).toReal) =
      ∏ i : Fin n, ((W (hardDecision W (y i)) (y i)).toReal /
        (W (hardDecision W (y i) + e i) (y i)).toReal) := by
    rw [← Finset.prod_div_distrib]
  have hterm_pos : ∀ i : Fin n, 0 < (W (hardDecision W (y i)) (y i)).toReal /
      (W (hardDecision W (y i) + e i) (y i)).toReal := by
    intro i
    have h0 := (hpos i).1
    have h1 := (hpos i).2
    refine div_pos ?_ ?_
    · generalize hardDecision W (y i) = x
      fin_cases x <;> assumption
    · generalize hardDecision W (y i) + e i = x
      fin_cases x <;> assumption
  rw [hnum, hden, hdiv, Real.logb,
    Real.log_prod (fun i _ ↦ (hterm_pos i).ne'), sum_div, softWeight_def]
  refine sum_congr rfl fun i _ ↦ ?_
  have h0 := (hpos i).1
  have h1 := (hpos i).2
  have hei : e i = 0 ∨ e i = 1 := by
    generalize e i = x
    fin_cases x <;> [left; right] <;> rfl
  rcases hei with he0 | he1
  · simp only [he0, zero_ne_one, ↓reduceIte, add_zero]
    have hself : ((W (hardDecision W (y i))) (y i)).toReal ≠ 0 := by
      dsimp only [hardDecision]
      split_ifs
      · exact h1.ne'
      · exact h0.ne'
    rw [div_self hself, Real.log_one, zero_div]
  · simp only [he1, ↓reduceIte, bitReliability]
    dsimp only [hardDecision]
    split_ifs with hlt
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, abs_of_neg hlt, Real.log_div h1.ne' h0.ne',
        channelLLR, Real.logb, Real.log_div h0.ne' h1.ne']
      ring
    · have h01 : (0 : ZMod 2) + 1 = 1 := by decide
      rw [h01, abs_of_nonneg (not_lt.mp hlt), channelLLR, Real.logb]

/-- Left slice of length `k` from a vector of length `n` (`k + δ ≤ n`). -/
def leftSlice {α : Type*} {n k δ : ℕ} (hkδ : k + δ ≤ n) (v : Fin n → α) : Fin k → α :=
  fun i ↦ v ⟨i.1, by omega⟩

/-- Middle slice of length `δ` starting at index `k` (`k + δ ≤ n`). -/
def midSlice {α : Type*} {n k δ : ℕ} (hkδ : k + δ ≤ n) (v : Fin n → α) : Fin δ → α :=
  fun i ↦ v ⟨k + i.1, by omega⟩

/-- Right slice of length `n - k - δ` starting at index `k + δ` (`k + δ ≤ n`). -/
def rightSlice {α : Type*} {n k δ : ℕ} (hkδ : k + δ ≤ n) (v : Fin n → α) :
    Fin (n - k - δ) → α :=
  fun i ↦ v ⟨k + δ + i.1, by omega⟩

/-- Soft weight splits additively across the column permutation `π` and the three blocks of size
`k`, `δ`, and `n - k - δ` (Eq. (24)). -/
theorem softWeight_permute_split {n k δ : ℕ} (hkδ : k + δ ≤ n) (rel : Fin n → ℝ)
    (e : Fin n → ZMod 2) (π : Equiv.Perm (Fin n)) :
    softWeight rel e =
      softWeight (leftSlice hkδ (rel ∘ π)) (leftSlice hkδ (e ∘ π)) +
      softWeight (midSlice hkδ (rel ∘ π)) (midSlice hkδ (e ∘ π)) +
      softWeight (rightSlice hkδ (rel ∘ π)) (rightSlice hkδ (e ∘ π)) := by
  rw [softWeight_def, ← Equiv.sum_comp π (fun i ↦ if e i = 1 then rel i else 0)]
  have hlen : k + δ + (n - k - δ) = n := by omega
  let eSplit : Fin (k + δ + (n - k - δ)) ≃ Fin n := finCongr hlen
  rw [← Equiv.sum_comp eSplit (fun i ↦ if e (π i) = 1 then rel (π i) else 0),
    Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [softWeight_def, leftSlice, midSlice, rightSlice, Function.comp_apply, eSplit,
    finCongr_apply]
  rfl

end SoftWeight

/-! ### Representative staircase column-interleaving permutation -/

section BasisSelection

/-- A `k × k` binary matrix `L` is **lower triangular with `1`s on the diagonal** if
`L r c = 0` for all `r < c` and `L r r = 1` for all `r`. -/
def IsLowerTriangularOneDiag {k : ℕ} (L : Matrix (Fin k) (Fin k) (ZMod 2)) : Prop :=
  (∀ r c : Fin k, r < c → L r c = 0) ∧ ∀ r : Fin k, L r r = 1

/-- Left `k × k` submatrix of a `k × n` matrix (`k ≤ n`). -/
def leftBlock {k n : ℕ} (hk : k ≤ n) (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  fun r c ↦ M r ⟨c.1, lt_of_lt_of_le c.2 hk⟩

/-- Middle `k × δ` submatrix of a `k × n` matrix (`k + δ ≤ n`). -/
def midBlock {k n δ : ℕ} (hkδ : k + δ ≤ n) (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    Matrix (Fin k) (Fin δ) (ZMod 2) :=
  fun r c ↦ M r ⟨k + c.1, by omega⟩

/-- Right `k × (n - k - δ)` submatrix of a `k × n` matrix (`k + δ ≤ n`). -/
def rightBlock {k n δ : ℕ} (hkδ : k + δ ≤ n) (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    Matrix (Fin k) (Fin (n - k - δ)) (ZMod 2) :=
  fun r c ↦ M r ⟨k + δ + c.1, by omega⟩

/-- A column permutation `π : Equiv.Perm (Fin n)` is an **LC-ROSD column-interleaving
permutation** for profile `w`, local-constraint redundancy `δ`, and reliabilities `rel` if:
1. For each `i < k`, column `π i` lies in the `i`-th staircase and maximizes `rel` over that
   staircase;
2. The next `δ` columns `π (k + a)` have reliability at least that of every remaining column
   `π (k + δ + b)`. -/
def IsLCROSDColPerm {n k : ℕ} (w : Fin k → ℕ) (δ : ℕ) (hkδ : k + δ ≤ n)
    (rel : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  (∀ i : Fin k,
    staircaseStart w i ≤ (π ⟨i.1, by omega⟩).1 ∧ (π ⟨i.1, by omega⟩).1 < staircaseEnd w i) ∧
  (∀ (i : Fin k) (t : Fin n),
    staircaseStart w i ≤ t.1 → t.1 < staircaseEnd w i → rel t ≤ rel (π ⟨i.1, by omega⟩)) ∧
  (∀ (a : Fin δ) (b : Fin (n - k - δ)),
    rel (π ⟨k + δ + b.1, by omega⟩) ≤ rel (π ⟨k + a.1, by omega⟩))

/-- Whenever `G` is a staircase generator matrix with profile `w` and `π` is an LC-ROSD column
permutation, the left `k × k` block of `G.submatrix id π` is lower triangular with `1`s on the
diagonal (Eq. (20)). -/
theorem isLowerTriangularOneDiag_of_isLCROSDColPerm {n k δ : ℕ} {w : Fin k → ℕ}
    {G : Matrix (Fin k) (Fin n) (ZMod 2)} (hG : IsStaircaseMatrix w G)
    (hkδ : k + δ ≤ n) {rel : Fin n → ℝ} {π : Equiv.Perm (Fin n)}
    (hπ : IsLCROSDColPerm w δ hkδ rel π) :
    IsLowerTriangularOneDiag (leftBlock (by omega : k ≤ n) (G.submatrix id π)) := by
  constructor
  · intro r c hrc
    simp only [leftBlock, Matrix.submatrix_apply, id_eq]
    apply hG.apply_right r (π ⟨c.1, by omega⟩)
    exact le_trans (staircaseEnd_le_staircaseStart w hrc) (hπ.1 c).1
  · intro r
    simp only [leftBlock, Matrix.submatrix_apply, id_eq]
    exact hG.apply_staircase r (π ⟨r.1, by omega⟩) (hπ.1 r).1 (hπ.1 r).2

/-- **Existence of an LC-ROSD column-interleaving permutation** (Step 1 of LC-ROSD): for every
staircase profile `w`, redundancy `δ` (`k + δ ≤ n`), and reliability vector `rel : Fin n → ℝ`,
there exists a permutation `π : Equiv.Perm (Fin n)` satisfying `IsLCROSDColPerm w δ hkδ rel π`. -/
theorem exists_isLCROSDColPerm {n k : ℕ} {w : Fin k → ℕ} (hw : IsStaircaseProfile n k w)
    (δ : ℕ) (hkδ : k + δ ≤ n) (rel : Fin n → ℝ) :
    ∃ π : Equiv.Perm (Fin n), IsLCROSDColPerm w δ hkδ rel π := by
  classical
  let seg : Fin k → Finset (Fin n) := fun i ↦
    univ.filter fun t : Fin n ↦ staircaseStart w i ≤ t.1 ∧ t.1 < staircaseEnd w i
  have hseg_ne : ∀ i : Fin k, (seg i).Nonempty := fun i ↦
    ⟨staircasePivotCol hw i, mem_filter.mpr ⟨mem_univ _, by simp, by
      simp only [val_staircasePivotCol, staircaseEnd_eq_start_add]
      exact Nat.lt_add_of_pos_right (hw.1 i)⟩⟩
  let rep : Fin k → Fin n := fun i ↦ (exists_max_image (seg i) rel (hseg_ne i)).choose
  have hrep_mem : ∀ i : Fin k, rep i ∈ seg i := fun i ↦
    (exists_max_image (seg i) rel (hseg_ne i)).choose_spec.1
  have hrep_max : ∀ (i : Fin k) (t : Fin n), t ∈ seg i → rel t ≤ rel (rep i) := fun i ↦
    (exists_max_image (seg i) rel (hseg_ne i)).choose_spec.2
  have hrep_inj : Function.Injective rep := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hi := (mem_filter.mp (hrep_mem i)).2.2
      have hj := (mem_filter.mp (hrep_mem j)).2.1
      have hle := staircaseEnd_le_staircaseStart w hlt
      rw [hij] at hi
      omega
    · rfl
    · have hi := (mem_filter.mp (hrep_mem i)).2.1
      have hj := (mem_filter.mp (hrep_mem j)).2.2
      have hle := staircaseEnd_le_staircaseStart w hgt
      rw [hij] at hi
      omega
  let repImg : Finset (Fin n) := univ.image rep
  have hcard_img : repImg.card = k := by
    rw [card_image_of_injective _ hrep_inj, card_univ, Fintype.card_fin]
  let remSet : Finset (Fin n) := univ \ repImg
  have hcard_rem : remSet.card = n - k := by
    rw [card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin, hcard_img]
  let eRem0 : Fin (n - k) ≃ remSet := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, hcard_rem])).symm
  let sortPerm : Equiv.Perm (Fin (n - k)) :=
    Tuple.sort (fun idx : Fin (n - k) ↦ OrderDual.toDual (rel (eRem0 idx).1))
  let eRem : Fin (n - k) ≃ {x : Fin n // x ∉ repImg} :=
    sortPerm.trans (eRem0.trans
      { toFun := fun x ↦ ⟨x.1, (mem_sdiff.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, mem_sdiff.mpr ⟨mem_univ _, x.2⟩⟩
        left_inv := fun x ↦ by ext; rfl
        right_inv := fun x ↦ by ext; rfl })
  let eImg : Fin k ≃ {x : Fin n // x ∈ repImg} :=
    { toFun := fun i ↦ ⟨rep i, mem_image_of_mem rep (mem_univ i)⟩
      invFun := fun x ↦ (mem_image.mp x.2).choose
      left_inv := fun i ↦ hrep_inj (mem_image.mp (mem_image_of_mem rep (mem_univ i))).choose_spec.2
      right_inv := fun x ↦ Subtype.ext (mem_image.mp x.2).choose_spec.2 }
  let eSum : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    (Equiv.sumCongr eImg eRem).trans (Equiv.sumCompl (· ∈ repImg))
  let eFin : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    (finCongr (by omega : k + (n - k) = n)).symm.trans finSumFinEquiv.symm
  let π : Equiv.Perm (Fin n) := eFin.trans eSum
  have hpi_left : ∀ i : Fin k, π ⟨i.1, by omega⟩ = rep i := by
    intro i
    have hcast : (finCongr (by omega : k + (n - k) = n)).symm ⟨i.1, by omega⟩ =
        Fin.castAdd (n - k) i := by
      ext; rfl
    dsimp only [π, eFin, eSum, Equiv.trans_apply]
    rw [hcast, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    rfl
  have hpi_right : ∀ m : Fin (n - k), π ⟨k + m.1, by omega⟩ = (eRem m).1 := by
    intro m
    have hcast : (finCongr (by omega : k + (n - k) = n)).symm ⟨k + m.1, by omega⟩ =
        Fin.natAdd k m := by
      ext; rfl
    dsimp only [π, eFin, eSum, Equiv.trans_apply]
    rw [hcast, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.sumCompl_apply_inr]
  refine ⟨π, ?_, ?_, ?_⟩
  · intro i
    rw [hpi_left i]
    exact (mem_filter.mp (hrep_mem i)).2
  · intro i t hlo hhi
    rw [hpi_left i]
    exact hrep_max i t (mem_filter.mpr ⟨mem_univ _, hlo, hhi⟩)
  · intro a b
    have hidx : (⟨k + δ + b.1, by omega⟩ : Fin n) = ⟨k + (δ + b.1), by omega⟩ := by
      ext; dsimp; omega
    rw [hidx, hpi_right ⟨a.1, by omega⟩, hpi_right ⟨δ + b.1, by omega⟩]
    have hle_idx : (⟨a.1, by omega⟩ : Fin (n - k)) ≤ ⟨δ + b.1, by omega⟩ := by
      simp only [Fin.le_def]
      omega
    have hmono := Tuple.monotone_sort
      (fun idx : Fin (n - k) ↦ OrderDual.toDual (rel (eRem0 idx).1)) hle_idx
    simpa [eRem] using hmono

end BasisSelection

/-! ### Algorithm 1: Parallel Gaussian Elimination -/

section ParallelGE

/-- Inner loop of `RowReduction(ℓ)` in Algorithm 1: reduces columns `ℓ - 1, ..., ℓ - m` of row
`ℓ` using only the original input rows `G' i` (`i < ℓ`), enabling independent execution across
all rows `ℓ ∈ Fin k`. -/
def rowReductionAux {k n : ℕ} (hk : k ≤ n) (G' : Matrix (Fin k) (Fin n) (ZMod 2))
    (ℓ : Fin k) : ℕ → (Fin n → ZMod 2)
  | 0 => G' ℓ
  | m + 1 =>
    let row := rowReductionAux hk G' ℓ m
    let idx := ℓ.1 - 1 - m
    if h : idx < k then
      if row ⟨idx, lt_of_lt_of_le h hk⟩ = 1 then row + G' ⟨idx, h⟩ else row
    else row

/-- **Parallel Gaussian Elimination** (Algorithm 1): independently reduces every row `ℓ` of
`G' = [L | Q]` by clearing entries `0, ..., ℓ - 1` using the original rows of `G'`. -/
def parallelGE {k n : ℕ} (hk : k ≤ n) (G' : Matrix (Fin k) (Fin n) (ZMod 2)) :
    Matrix (Fin k) (Fin n) (ZMod 2) :=
  Matrix.of fun ℓ j ↦ rowReductionAux hk G' ℓ ℓ.1 j

/-- Inductive invariant of `rowReductionAux hk G' ℓ m` for `m ≤ ℓ.1`:
1. The current row lies in `G'.generatedBy`;
2. Its diagonal entry at column `ℓ` remains `1`;
3. Every column `c` with `ℓ.1 - m ≤ c.1` and `c.1 ≠ ℓ.1` has been zeroed out. -/
theorem rowReductionAux_spec {k n : ℕ} (hk : k ≤ n) {G' : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hL : IsLowerTriangularOneDiag (leftBlock hk G')) (ℓ : Fin k) :
    ∀ m : ℕ, m ≤ ℓ.1 →
      rowReductionAux hk G' ℓ m ∈ G'.generatedBy ∧
      rowReductionAux hk G' ℓ m ⟨ℓ.1, lt_of_lt_of_le ℓ.2 hk⟩ = 1 ∧
      ∀ c : Fin k, ℓ.1 - m ≤ c.1 → c.1 ≠ ℓ.1 →
        rowReductionAux hk G' ℓ m ⟨c.1, lt_of_lt_of_le c.2 hk⟩ = 0
  | 0, _ => by
    refine ⟨G'.row_mem_generatedBy ℓ, hL.2 ℓ, fun c hc1 hc2 ↦ ?_⟩
    have hlt : ℓ < c := by
      simp only [Fin.lt_def]
      omega
    exact hL.1 ℓ c hlt
  | m + 1, hm => by
    obtain ⟨hmem, hdiag, hzero⟩ := rowReductionAux_spec hk hL ℓ m (by omega)
    have hidx_lt : ℓ.1 - 1 - m < k := by omega
    let idxFin : Fin k := ⟨ℓ.1 - 1 - m, hidx_lt⟩
    simp only [rowReductionAux, hidx_lt, ↓reduceDIte]
    split_ifs with hpiv
    · refine ⟨G'.generatedBy.add_mem hmem (G'.row_mem_generatedBy idxFin), ?_, ?_⟩
      · simp only [Pi.add_apply, hdiag]
        have hlt : idxFin < ℓ := by
          simp only [idxFin, Fin.lt_def]
          omega
        have h0 : G' idxFin ⟨ℓ.1, lt_of_lt_of_le ℓ.2 hk⟩ = 0 := hL.1 idxFin ℓ hlt
        rw [h0, add_zero]
      · intro c hc1 hc2
        simp only [Pi.add_apply]
        by_cases hceq : c = idxFin
        · rw [hceq]
          have h1 : G' idxFin ⟨idxFin.1, lt_of_lt_of_le idxFin.2 hk⟩ = 1 := hL.2 idxFin
          rw [hpiv, h1]
          decide
        · have hc_gt_idx : idxFin < c := by
            simp only [idxFin, Fin.lt_def]
            have : c.1 ≠ ℓ.1 - 1 - m := fun h ↦ hceq (Fin.ext h)
            omega
          have hc_ge : ℓ.1 - m ≤ c.1 := by
            simp only [idxFin, Fin.lt_def] at hc_gt_idx
            omega
          have h0 : G' idxFin ⟨c.1, lt_of_lt_of_le c.2 hk⟩ = 0 := hL.1 idxFin c hc_gt_idx
          rw [hzero c hc_ge hc2, h0, add_zero]
    · refine ⟨hmem, hdiag, fun c hc1 hc2 ↦ ?_⟩
      by_cases hceq : c = idxFin
      · rw [hceq]
        have h01 : rowReductionAux hk G' ℓ m ⟨idxFin.1, lt_of_lt_of_le idxFin.2 hk⟩ = 0 ∨
            rowReductionAux hk G' ℓ m ⟨idxFin.1, lt_of_lt_of_le idxFin.2 hk⟩ = 1 := by
          generalize rowReductionAux hk G' ℓ m ⟨idxFin.1, lt_of_lt_of_le idxFin.2 hk⟩ = x
          fin_cases x <;> [left; right] <;> rfl
        exact h01.resolve_right hpiv
      · have hc_ge : ℓ.1 - m ≤ c.1 := by
          have : c.1 ≠ ℓ.1 - 1 - m := fun h ↦ hceq (Fin.ext h)
          omega
        exact hzero c hc_ge hc2

/-- **Parallel GE left-block identity**: the left `k × k` submatrix of `parallelGE hk G'` is the
identity matrix `1` (Eq. (21)). -/
theorem leftBlock_parallelGE_eq_one {k n : ℕ} (hk : k ≤ n)
    {G' : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hL : IsLowerTriangularOneDiag (leftBlock hk G')) :
    leftBlock hk (parallelGE hk G') = 1 := by
  ext r c
  obtain ⟨_, hdiag, hzero⟩ := rowReductionAux_spec hk hL r r.1 le_rfl
  simp only [leftBlock, parallelGE, Matrix.of_apply, Matrix.one_apply]
  split_ifs with hrc
  · subst hrc
    exact hdiag
  · exact hzero c (by omega) (Fin.val_ne_of_ne (Ne.symm hrc))

/-- `parallelGE hk G'` generates the exact same linear code as `G'`. -/
theorem parallelGE_generatedBy_eq {k n : ℕ} (hk : k ≤ n)
    {G' : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hL : IsLowerTriangularOneDiag (leftBlock hk G')) :
    (parallelGE hk G').generatedBy = G'.generatedBy := by
  have hle : (parallelGE hk G').generatedBy ≤ G'.generatedBy := by
    rw [Matrix.generatedBy_le_iff]
    intro r
    exact (rowReductionAux_spec hk hL r r.1 le_rfl).1
  have hdetL : (leftBlock hk G').det = 1 := by
    have htri : (leftBlock hk G').IsLowerTriangular := fun r c (hrc : r < c) ↦ hL.1 r c hrc
    refine (Matrix.det_of_isLowerTriangular (leftBlock hk G') htri).trans ?_
    exact prod_eq_one fun i _ ↦ hL.2 i
  have hdetI : (leftBlock hk (parallelGE hk G')).det = 1 := by
    rw [leftBlock_parallelGE_eq_one hk hL, Matrix.det_one]
  have hrank1 : (parallelGE hk G').rank = k := by
    have hsub : (leftBlock hk (parallelGE hk G')).rank ≤ (parallelGE hk G').rank :=
      Matrix.rank_submatrix_le (parallelGE hk G') (id : Fin k → Fin k)
        (fun c : Fin k ↦ (⟨c.1, lt_of_lt_of_le c.2 hk⟩ : Fin n))
    have hunit : IsUnit (leftBlock hk (parallelGE hk G')) := by
      rw [Matrix.isUnit_iff_isUnit_det, hdetI]
      exact isUnit_one
    have hfull : (leftBlock hk (parallelGE hk G')).rank = k := by
      rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_fin]
    exact le_antisymm
      ((Matrix.rank_le_card_height (parallelGE hk G')).trans_eq (Fintype.card_fin k))
      (le_trans hfull.ge hsub)
  have hrank2 : G'.rank = k := by
    have hsub : (leftBlock hk G').rank ≤ G'.rank :=
      Matrix.rank_submatrix_le G' (id : Fin k → Fin k)
        (fun c : Fin k ↦ (⟨c.1, lt_of_lt_of_le c.2 hk⟩ : Fin n))
    have hunit : IsUnit (leftBlock hk G') := by
      rw [Matrix.isUnit_iff_isUnit_det, hdetL]
      exact isUnit_one
    have hfull : (leftBlock hk G').rank = k := by
      rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_fin]
    exact le_antisymm ((Matrix.rank_le_card_height G').trans_eq (Fintype.card_fin k))
      (le_trans hfull.ge hsub)
  exact Submodule.eq_of_le_of_finrank_eq hle (by
    rw [Matrix.finrank_generatedBy, Matrix.finrank_generatedBy, hrank1, hrank2])

/-- **Matrix equation for Parallel GE**: `leftBlock hk G' * parallelGE hk G' = G'` (hence
`parallelGE hk G' = (leftBlock hk G')⁻¹ * G'`). -/
theorem leftBlock_mul_parallelGE {k n : ℕ} (hk : k ≤ n)
    {G' : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hL : IsLowerTriangularOneDiag (leftBlock hk G')) :
    leftBlock hk G' * parallelGE hk G' = G' := by
  have hrows : ∀ r : Fin k, ∃ u : Fin k → ZMod 2, u ᵥ* G' = (parallelGE hk G').row r := by
    intro r
    have hmem := (rowReductionAux_spec hk hL r r.1 le_rfl).1
    rw [Matrix.mem_generatedBy_iff] at hmem
    exact hmem
  let U : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun r c ↦ (hrows r).choose c
  have hUG : U * G' = parallelGE hk G' := by
    ext r j
    have hr := congr_fun (hrows r).choose_spec j
    simpa [U, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hr
  have hUL : U * leftBlock hk G' = 1 := by
    ext r c
    have hrc := congr_fun (congr_fun hUG r) ⟨c.1, lt_of_lt_of_le c.2 hk⟩
    have h1 := leftBlock_parallelGE_eq_one hk hL
    have h1rc := congr_fun (congr_fun h1 r) c
    simpa [leftBlock, Matrix.mul_apply] using hrc.trans h1rc
  have hdetL : (leftBlock hk G').det = 1 := by
    have htri : (leftBlock hk G').IsLowerTriangular := fun r c (hrc : r < c) ↦ hL.1 r c hrc
    refine (Matrix.det_of_isLowerTriangular (leftBlock hk G') htri).trans ?_
    exact prod_eq_one fun i _ ↦ hL.2 i
  have hunitL : IsUnit (leftBlock hk G') := by
    rw [Matrix.isUnit_iff_isUnit_det, hdetL]
    exact isUnit_one
  have hLU : leftBlock hk G' * U = 1 := by
    obtain ⟨invL, hinvL⟩ := hunitL.exists_right_inv
    have hUeq : U = invL := by
      calc
        U = U * 1 := (Matrix.mul_one U).symm
        _ = U * (leftBlock hk G' * invL) := by rw [hinvL]
        _ = (U * leftBlock hk G') * invL := (Matrix.mul_assoc _ _ _).symm
        _ = invL := by rw [hUL, Matrix.one_mul]
    rw [hUeq, hinvL]
  calc
    leftBlock hk G' * parallelGE hk G' = leftBlock hk G' * (U * G') := by rw [hUG]
    _ = (leftBlock hk G' * U) * G' := (Matrix.mul_assoc _ _ _).symm
    _ = G' := by rw [hLU, Matrix.one_mul]

/-- Explicit inverse form of Algorithm 1:
`parallelGE hk G' = (leftBlock hk G')⁻¹ * G'`. -/
theorem parallelGE_eq_inv_mul {k n : ℕ} (hk : k ≤ n)
    {G' : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hL : IsLowerTriangularOneDiag (leftBlock hk G')) :
    parallelGE hk G' = (leftBlock hk G')⁻¹ * G' := by
  have hdetL : (leftBlock hk G').det = 1 := by
    have htri : (leftBlock hk G').IsLowerTriangular := fun r c (hrc : r < c) ↦ hL.1 r c hrc
    refine (Matrix.det_of_isLowerTriangular (leftBlock hk G') htri).trans ?_
    exact prod_eq_one fun i _ ↦ hL.2 i
  calc
    parallelGE hk G' = 1 * parallelGE hk G' := (Matrix.one_mul _).symm
    _ = ((leftBlock hk G')⁻¹ * leftBlock hk G') * parallelGE hk G' := by
        rw [Matrix.nonsing_inv_mul _ (by rw [hdetL]; exact isUnit_one)]
    _ = (leftBlock hk G')⁻¹ * (leftBlock hk G' * parallelGE hk G') := Matrix.mul_assoc _ _ _
    _ = (leftBlock hk G')⁻¹ * G' := by rw [leftBlock_mul_parallelGE hk hL]

end ParallelGE

/-! ### Re-encoding and local constraints -/

section LocalConstraints

/-- **LC-ROSD re-encoding and local constraint equivalence** (Eqs. (22)–(23)): when
$\widetilde{\mathbf{G}} = [\mathbf{I}_k \mid \mathbf{P}_1 \mid \mathbf{P}_2]$, a permuted test
candidate $\widetilde{\bm{v}} = \widetilde{\bm{z}} + \widetilde{\bm{e}}$ equals the
re-encoded codeword $(\widetilde{\bm{z}}_L + \widetilde{\bm{e}}_L)\widetilde{\mathbf{G}}$ if and
only if the middle redundancy satisfies the local constraint
$(\widetilde{\bm{z}}_L + \widetilde{\bm{e}}_L)\mathbf{P}_1 =
\widetilde{\bm{z}}_M + \widetilde{\bm{e}}_M$ and the right redundancy is uniquely determined by
$(\widetilde{\bm{z}}_L + \widetilde{\bm{e}}_L)\mathbf{P}_2 =
\widetilde{\bm{z}}_R + \widetilde{\bm{e}}_R$. -/
theorem lcrosd_reencoding_iff {n k δ : ℕ} (hkδ : k + δ ≤ n)
    (Gtilde : Matrix (Fin k) (Fin n) (ZMod 2))
    (hI : leftBlock (by omega : k ≤ n) Gtilde = 1)
    (ztilde etilde : Fin n → ZMod 2) :
    (leftSlice hkδ ztilde + leftSlice hkδ etilde) ᵥ* Gtilde = ztilde + etilde ↔
      (leftSlice hkδ ztilde + leftSlice hkδ etilde) ᵥ* midBlock hkδ Gtilde =
        midSlice hkδ ztilde + midSlice hkδ etilde ∧
      (leftSlice hkδ ztilde + leftSlice hkδ etilde) ᵥ* rightBlock hkδ Gtilde =
        rightSlice hkδ ztilde + rightSlice hkδ etilde := by
  let uL := leftSlice hkδ ztilde + leftSlice hkδ etilde
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · ext i
      have hi := congr_fun heq ⟨k + i.1, by omega⟩
      simpa [uL, midBlock, midSlice, Matrix.vecMul, dotProduct] using hi
    · ext i
      have hi := congr_fun heq ⟨k + δ + i.1, by omega⟩
      simpa [uL, rightBlock, rightSlice, Matrix.vecMul, dotProduct] using hi
  · rintro ⟨hmid, hright⟩
    ext j
    by_cases hj1 : j.1 < k
    · let c : Fin k := ⟨j.1, hj1⟩
      have hjc : j = ⟨c.1, by omega⟩ := by ext; rfl
      have hmul : (uL ᵥ* Gtilde) ⟨c.1, by omega⟩ =
          (uL ᵥ* leftBlock (by omega : k ≤ n) Gtilde) c := by
        simp [leftBlock, Matrix.vecMul, dotProduct]
      rw [hjc, hmul, hI, Matrix.vecMul_one]
      rfl
    · by_cases hj2 : j.1 < k + δ
      · let c : Fin δ := ⟨j.1 - k, by omega⟩
        have hjc : j = ⟨k + c.1, by omega⟩ := by ext; dsimp [c]; omega
        have hmidc := congr_fun hmid c
        rw [hjc]
        simpa [uL, midBlock, midSlice, Matrix.vecMul, dotProduct] using hmidc
      · let c : Fin (n - k - δ) := ⟨j.1 - k - δ, by omega⟩
        have hjc : j = ⟨k + δ + c.1, by omega⟩ := by ext; dsimp [c]; omega
        have hrightc := congr_fun hright c
        rw [hjc]
        simpa [uL, rightBlock, rightSlice, Matrix.vecMul, dotProduct] using hrightc

end LocalConstraints

end Papers.arxiv_2402_16245
