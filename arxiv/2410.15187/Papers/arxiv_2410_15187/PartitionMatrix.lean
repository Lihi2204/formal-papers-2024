module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import PaperLib.Probability.CentralLimitTheorem.LeonovShiryaev
public import PaperLib.Statistics.TimeSeries.FourierGrid
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Binary Partition Matrices, Indecomposable `m!`-Fibers, and Constrained Torus Grids

Formalizes the partition-matrix and constrained-torus machinery for `arXiv:2410.15187v1` under
standard Lean axioms (Sections 3.1 and 7.2; source discrepancies: None): `IsBinaryPartitionMatrix`,
`validPartitionMatrices`, `matrixStratum`, `twoRowFinpartition`, `pairToFinpartition`,
`sum_validPartitionMatrices_eq_factorial_mul_sum_indecomposable`, `constrainedTheta`,
`constrainedOmega`, `sum_constrainedGrid_eq_sum_angularFourierGrid`, and
`tendsto_constrainedGrid_riemannSum`.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal NNReal Topology

/-! ### 1. Binary Partition Matrices and Row-Sum Strata -/
section BinaryPartitionMatrices
/-- Binary partition matrix condition `A ∈ \widetilde{\mathcal{B}}_{m, n}`. -/
def IsBinaryPartitionMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i, ∃ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)
theorem isBinaryPartitionMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    IsBinaryPartitionMatrix A ↔ (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i, ∃ j, A i j = 1) ∧
      (∀ j, ∑ i, A i j = 1) := Iff.rfl
instance instDecidablePredIsBinaryPartitionMatrix {m n : ℕ} :
    DecidablePred (@IsBinaryPartitionMatrix m n) := fun A ↦
  let M : Fin m → Fin n → ℕ := fun i j ↦ A i j
  decidable_of_iff ((∀ i j, M i j = 0 ∨ M i j = 1) ∧ (∀ i, ∃ j, M i j = 1) ∧
    (∀ j, ∑ i, M i j = 1)) (by simp [M, isBinaryPartitionMatrix_def])
/-- Embedding of `{0, 1}`-tables into `m × n` natural-number matrices. -/
def binaryMatrixEmb (m n : ℕ) : (Fin m → Fin n → Fin 2) ↪ Matrix (Fin m) (Fin n) ℕ where
  toFun b := Matrix.of fun i j ↦ (b i j : ℕ)
  inj' _ _ h := funext fun i ↦ funext fun j ↦ Fin.ext <| by
    simpa [Matrix.of_apply] using congr_fun (congr_fun h i) j
@[simp] theorem binaryMatrixEmb_apply (m n : ℕ) (b : Fin m → Fin n → Fin 2) (i : Fin m)
    (j : Fin n) : binaryMatrixEmb m n b i j = (b i j : ℕ) := rfl
/-- Finite set `\widetilde{\mathcal{B}}_{m, n}` of `m × n` binary partition matrices. -/
def validPartitionMatrices (m n : ℕ) : Finset (Matrix (Fin m) (Fin n) ℕ) :=
  ((Finset.univ : Finset (Fin m → Fin n → Fin 2)).map (binaryMatrixEmb m n)).filter
    IsBinaryPartitionMatrix
/-- Support `{j | A i j = 1}` of row `i` of an `m × n` matrix `A`. -/
def rowSupport {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ A i j = 1
theorem rowSupport_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) (i : Fin m) :
    rowSupport A i = Finset.univ.filter fun j ↦ A i j = 1 := rfl
section MatrixAPI
variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℕ}
@[simp] theorem mem_validPartitionMatrices :
    A ∈ validPartitionMatrices m n ↔ IsBinaryPartitionMatrix A := by
  simp only [validPartitionMatrices, mem_filter, Finset.mem_map]; refine ⟨And.right, fun hA ↦
    ⟨⟨fun i j ↦ if A i j = 1 then 1 else 0, Finset.mem_univ _, Matrix.ext fun i j ↦ ?_⟩, hA⟩⟩
  rw [binaryMatrixEmb_apply]; rcases hA.1 i j with h0 | h1 <;> [simp [h0]; simp [h1]]
theorem exists_row_eq_one (hA : IsBinaryPartitionMatrix A) (j : Fin n) : ∃ i, A i j = 1 := by
  by_contra h; push Not at h; have hs := hA.2.2 j
  simp [fun i ↦ (hA.1 i j).resolve_right (h i)] at hs
/-- Unique row index owning column `j` in a binary partition matrix `A`. -/
noncomputable def colOwner (hA : IsBinaryPartitionMatrix A) (j : Fin n) : Fin m :=
  (exists_row_eq_one hA j).choose
theorem apply_colOwner_eq_one (hA : IsBinaryPartitionMatrix A) (j : Fin n) :
    A (colOwner hA j) j = 1 := (exists_row_eq_one hA j).choose_spec
theorem apply_eq_zero_of_ne_colOwner (hA : IsBinaryPartitionMatrix A) {i j}
    (hi : i ≠ colOwner hA j) : A i j = 0 := by
  rcases hA.1 i j with h0 | h1; · exact h0
  have hle := add_le_sum (f := fun r ↦ A r j) (fun _ _ ↦ Nat.zero_le _) (mem_univ i) (mem_univ _)
    hi
  rw [h1, apply_colOwner_eq_one hA j, hA.2.2 j] at hle; omega
theorem eq_colOwner_iff (hA : IsBinaryPartitionMatrix A) {i j} : i = colOwner hA j ↔ A i j = 1 :=
  ⟨fun h ↦ h ▸ apply_colOwner_eq_one hA j, fun h1 ↦ by_contra fun hne ↦ by
    rw [apply_eq_zero_of_ne_colOwner hA hne] at h1; norm_num at h1⟩
theorem colOwner_surjective (hA : IsBinaryPartitionMatrix A) : Function.Surjective (colOwner hA) :=
  fun i ↦ let ⟨j, hj⟩ := hA.2.1 i; ⟨j, ((eq_colOwner_iff hA).mpr hj).symm⟩
theorem le_of_isBinaryPartitionMatrix (hA : IsBinaryPartitionMatrix A) : m ≤ n := by
  simpa using Fintype.card_le_of_surjective (colOwner hA) (colOwner_surjective hA)
@[simp] theorem mem_rowSupport {i j} : j ∈ rowSupport A i ↔ A i j = 1 := by simp [rowSupport]
theorem rowSupport_nonempty (hA : IsBinaryPartitionMatrix A) (i : Fin m) :
    (rowSupport A i).Nonempty := let ⟨j, hj⟩ := hA.2.1 i; ⟨j, mem_rowSupport.mpr hj⟩
theorem pairwiseDisjoint_rowSupport (hA : IsBinaryPartitionMatrix A) :
    Pairwise fun i₁ i₂ ↦ Disjoint (rowSupport A i₁) (rowSupport A i₂) := fun _ _ hne ↦
  disjoint_left.mpr fun _ h₁ h₂ ↦ hne <| ((eq_colOwner_iff hA).mpr (mem_rowSupport.mp h₁)).trans
    ((eq_colOwner_iff hA).mpr (mem_rowSupport.mp h₂)).symm
theorem biUnion_rowSupport (hA : IsBinaryPartitionMatrix A) :
    Finset.univ.biUnion (rowSupport A) = Finset.univ := Finset.ext fun j ↦ ⟨fun _ ↦ mem_univ j,
  fun _ ↦ mem_biUnion.mpr ⟨colOwner hA j, mem_univ _, mem_rowSupport.mpr
    (apply_colOwner_eq_one hA j)⟩⟩
theorem card_rowSupport (hA : IsBinaryPartitionMatrix A) (i : Fin m) :
    (rowSupport A i).card = ∑ j, A i j := by
  rw [rowSupport, card_eq_sum_ones, sum_filter]
  exact sum_congr rfl fun j _ ↦ by rcases hA.1 i j with h0 | h1 <;> [simp [h0]; simp [h1]]
theorem sum_row_sum_eq (hA : IsBinaryPartitionMatrix A) : ∑ i, ∑ j, A i j = n := by
  rw [sum_comm (f := fun i j ↦ A i j), sum_congr rfl fun j _ ↦ hA.2.2 j]; simp
end MatrixAPI
theorem validPartitionMatrices_eq_empty_of_lt {m n : ℕ} (hnm : n < m) :
    validPartitionMatrices m n = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hA ↦
  (le_of_isBinaryPartitionMatrix (mem_validPartitionMatrices.mp hA)).not_gt hnm
theorem card_validPartitionMatrices_two_three : (validPartitionMatrices 2 3).card = 6 := by decide
/-- Positive integer compositions `L_m = {l : Fin m → ℕ | (∀ i, 1 ≤ l i) ∧ ∑ i, l i = n}`. -/
def rowCompositions (m n : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 n).filter fun l ↦ ∑ i, l i = n
@[simp] theorem mem_rowCompositions {m n : ℕ} {l : Fin m → ℕ} :
    l ∈ rowCompositions m n ↔ (∀ i, 1 ≤ l i) ∧ ∑ i, l i = n := by
  simp only [rowCompositions, mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  exact ⟨fun ⟨hl, hs⟩ ↦ ⟨fun i ↦ (hl i).1, hs⟩, fun ⟨hl, hs⟩ ↦ ⟨fun i ↦ ⟨hl i,
    hs ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)⟩, hs⟩⟩
/-- Stratum `\zeta_{\underline{l}}` of binary partition matrices with prescribed row sums `l`. -/
def matrixStratum {m n : ℕ} (l : Fin m → ℕ) : Finset (Matrix (Fin m) (Fin n) ℕ) :=
  (validPartitionMatrices m n).filter fun A ↦ ∀ i, (∑ j, A i j) = l i
@[simp] theorem mem_matrixStratum {m n : ℕ} {l : Fin m → ℕ} {A : Matrix (Fin m) (Fin n) ℕ} :
    A ∈ matrixStratum l ↔ IsBinaryPartitionMatrix A ∧ ∀ i, (∑ j, A i j) = l i := by
  simp [matrixStratum]
theorem pairwiseDisjoint_matrixStratum (m n : ℕ) :
    Pairwise fun l₁ l₂ : Fin m → ℕ ↦ Disjoint (matrixStratum (n := n) l₁) (matrixStratum l₂) :=
  fun _ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦ hne <|
    funext fun i ↦ ((mem_matrixStratum.mp h₁).2 i).symm.trans ((mem_matrixStratum.mp h₂).2 i)
theorem biUnion_matrixStratum_eq_validPartitionMatrices (m n : ℕ) :
    (rowCompositions m n).biUnion matrixStratum = validPartitionMatrices m n := by
  ext A; simp only [Finset.mem_biUnion, mem_rowCompositions, mem_matrixStratum,
    mem_validPartitionMatrices]
  refine ⟨fun ⟨_, _, hA, _⟩ ↦ hA, fun hA ↦ ⟨fun i ↦ ∑ j, A i j, ⟨fun i ↦ ?_, sum_row_sum_eq hA⟩,
    hA, fun _ ↦ rfl⟩⟩
  dsimp only; rw [← card_rowSupport hA i]; exact one_le_card.mpr (rowSupport_nonempty hA i)
end BinaryPartitionMatrices

/-! ### 2. `m!`-to-1 Correspondence with `2`-Row Partitions -/
section TwoRowIndecomposableFiber
variable {n₁ n₂ : ℕ}
/-- Canonical `2`-row partition `{Sum.inl '' univ, Sum.inr '' univ}` of `(Fin n₁) ⊕ (Fin n₂)`. -/
def twoRowFinpartition (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    Finpartition (Finset.univ : Finset ((Fin n₁) ⊕ (Fin n₂))) :=
  (rowFinpartition (fun r : Fin 2 ↦ if r = 0 then Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
      else Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩)
    (show Pairwise _ from fun r₁ r₂ hne ↦ disjoint_left.mpr fun x h₁ h₂ ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> first | exact hne rfl | cases x <;> simp at h₁ h₂)
    (fun r ↦ by fin_cases r <;> [exact ⟨Sum.inl ⟨0, hn₁⟩, by simp⟩;
      exact ⟨Sum.inr ⟨0, hn₂⟩, by simp⟩])).copy
    (by ext (c | d) <;> simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true] <;>
        [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩])
@[simp] theorem twoRowFinpartition_parts (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    (twoRowFinpartition hn₁ hn₂).parts = {Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩,
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩} := by
  ext R; rw [twoRowFinpartition, Finpartition.copy_parts, rowFinpartition_parts]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ by subst hr; fin_cases r <;> [left; right] <;> rfl,
    fun h ↦ h.elim (fun hR ↦ ⟨0, hR.symm⟩) fun hR ↦ ⟨1, hR.symm⟩⟩
theorem isIndecomposablePartition_twoRowFinpartition_iff (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (ν : Finpartition (Finset.univ : Finset ((Fin n₁) ⊕ (Fin n₂)))) :
    IsIndecomposablePartition (twoRowFinpartition hn₁ hn₂) ν ↔
      ∃ S ∈ ν.parts, (∃ c, Sum.inl c ∈ S) ∧ (∃ d, Sum.inr d ∈ S) := by
  set R₀ : Finset ((Fin n₁) ⊕ (Fin n₂)) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  set R₁ : Finset ((Fin n₁) ⊕ (Fin n₂)) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hne : R₀ ≠ R₁ := fun h ↦ by
    have : Sum.inl ⟨0, hn₁⟩ ∈ R₁ := h ▸ mem_map.mpr ⟨⟨0, hn₁⟩, mem_univ _, rfl⟩; simp [R₁] at this
  rw [isIndecomposablePartition_iff, twoRowFinpartition_parts]
  refine ⟨fun h ↦ ?_, fun ⟨S, hS, ⟨c, hc⟩, ⟨d, hd⟩⟩ E hEss ⟨X, hXE⟩ ↦ ?_⟩
  · obtain ⟨S, hS, ⟨x, hx⟩, ⟨y, hy⟩⟩ := h {R₀} (Finset.ssubset_iff_subset_ne.mpr
      ⟨singleton_subset_iff.mpr (mem_insert_self _ _), fun hEq ↦ hne (Finset.mem_singleton.mp
        (hEq ▸ mem_insert_of_mem (mem_singleton_self _))).symm⟩) ⟨R₀, mem_singleton_self R₀⟩
    rw [sup_singleton, id_eq] at hx hy; obtain ⟨c, _, rfl⟩ := mem_map.mp (mem_inter.mp hx).2
    cases y with
    | inl c' => exact absurd (by simp [R₀] : Sum.inl c' ∈ R₀) (mem_sdiff.mp hy).2
    | inr d => exact ⟨S, hS, ⟨c, (mem_inter.mp hx).1⟩, ⟨d, (mem_sdiff.mp hy).1⟩⟩
  · have hE : E = {R₀} ∨ E = {R₁} := by
      have hm {Y} (hY : Y ∈ E) := mem_insert.mp (hEss.subset hY)
      have h01 : ¬(R₀ ∈ E ∧ R₁ ∈ E) := fun ⟨h₀, h₁⟩ ↦
        hEss.not_subset (insert_subset_iff.mpr ⟨h₀, singleton_subset_iff.mpr h₁⟩)
      rcases hm hXE with rfl | hX₁
      · exact Or.inl (eq_singleton_iff_unique_mem.mpr ⟨hXE, fun Y hY ↦ (hm hY).resolve_right
          fun hY₁ ↦ h01 ⟨hXE, by rwa [Finset.mem_singleton.mp hY₁] at hY⟩⟩)
      · obtain rfl := Finset.mem_singleton.mp hX₁
        exact Or.inr (eq_singleton_iff_unique_mem.mpr ⟨hXE, fun Y hY ↦ Finset.mem_singleton.mp <|
          (hm hY).resolve_left fun hY₀ ↦ h01 ⟨by rwa [hY₀] at hY, hXE⟩⟩)
    rcases hE with rfl | rfl <;> rw [sup_singleton, id_eq] <;>
      [exact ⟨S, hS, ⟨_, mem_inter.mpr ⟨hc, by simp [R₀]⟩⟩, ⟨_, mem_sdiff.mpr ⟨hd, by simp [R₀]⟩⟩⟩;
       exact ⟨S, hS, ⟨_, mem_inter.mpr ⟨hd, by simp [R₁]⟩⟩, ⟨_, mem_sdiff.mpr ⟨hc, by simp [R₁]⟩⟩⟩]
/-- Mixed `2`-row partition predicate: every block of `ν` meets both `Sum.inl` and `Sum.inr`. -/
def IsMixedTwoRowPartition (ν : Finpartition (Finset.univ : Finset ((Fin n₁) ⊕ (Fin n₂)))) : Prop :=
  ∀ S ∈ ν.parts, (∃ c, Sum.inl c ∈ S) ∧ (∃ d, Sum.inr d ∈ S)
theorem isMixedTwoRowPartition_def (ν : Finpartition (Finset.univ : Finset ((Fin n₁) ⊕ (Fin n₂)))) :
    IsMixedTwoRowPartition ν ↔ ∀ S ∈ ν.parts, (∃ c, Sum.inl c ∈ S) ∧ (∃ d, Sum.inr d ∈ S) := Iff.rfl
instance instDecidablePredIsMixedTwoRowPartition : DecidablePred (@IsMixedTwoRowPartition n₁ n₂) :=
  fun ν ↦ inferInstanceAs (Decidable (∀ S ∈ ν.parts, (∃ c, Sum.inl c ∈ S) ∧ (∃ d, Sum.inr d ∈ S)))
theorem IsMixedTwoRowPartition.isIndecomposablePartition (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {ν : Finpartition (Finset.univ : Finset ((Fin n₁) ⊕ (Fin n₂)))}
    (hν : IsMixedTwoRowPartition ν) : IsIndecomposablePartition (twoRowFinpartition hn₁ hn₂) ν :=
  let ⟨S, hS⟩ := ν.parts_nonempty (nonempty_iff_ne_empty.mp ⟨Sum.inl ⟨0, hn₁⟩, mem_univ _⟩)
  (isIndecomposablePartition_twoRowFinpartition_iff hn₁ hn₂ ν).mpr ⟨S, hS, hν S hS⟩
/-- Combined `i`-th row block `(rowSupport A i) ⊔ (rowSupport B i)` in `(Fin n₁) ⊕ (Fin n₂)`. -/
def pairRowBlock {m : ℕ} (A : Matrix (Fin m) (Fin n₁) ℕ) (B : Matrix (Fin m) (Fin n₂) ℕ)
    (i : Fin m) : Finset ((Fin n₁) ⊕ (Fin n₂)) :=
  (rowSupport A i).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (rowSupport B i).map ⟨Sum.inr, Sum.inr_injective⟩
theorem pairRowBlock_def {m : ℕ} (A : Matrix (Fin m) (Fin n₁) ℕ)
    (B : Matrix (Fin m) (Fin n₂) ℕ) (i : Fin m) :
    pairRowBlock A B i = (rowSupport A i).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (rowSupport B i).map ⟨Sum.inr, Sum.inr_injective⟩ := rfl
section PairPartition
variable {m : ℕ} {A : Matrix (Fin m) (Fin n₁) ℕ} {B : Matrix (Fin m) (Fin n₂) ℕ}
@[simp] theorem inl_mem_pairRowBlock {i c} : Sum.inl c ∈ pairRowBlock A B i ↔ A i c = 1 := by
  simp [pairRowBlock]
@[simp] theorem inr_mem_pairRowBlock {i d} : Sum.inr d ∈ pairRowBlock A B i ↔ B i d = 1 := by
  simp [pairRowBlock]
private lemma pairRowBlock_inj (hA : IsBinaryPartitionMatrix A) (B : Matrix (Fin m) (Fin n₂) ℕ) :
    Function.Injective (pairRowBlock A B) := fun i₁ _ hEq ↦
  let ⟨_, hc⟩ := hA.2.1 i₁; ((eq_colOwner_iff hA).mpr hc).trans
    ((eq_colOwner_iff hA).mpr (inl_mem_pairRowBlock.mp (hEq ▸ inl_mem_pairRowBlock.mpr hc))).symm
/-- Partition of `(Fin n₁) ⊕ (Fin n₂)` into the `m` mixed blocks induced by `(A, B)`. -/
def pairToFinpartition (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B) :
    Finpartition (Finset.univ : Finset ((Fin n₁) ⊕ (Fin n₂))) where
  parts := Finset.univ.image (pairRowBlock A B)
  supIndep := supIndep_iff_pairwiseDisjoint.mpr fun _ h₁ _ h₂ hne ↦ by
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h₂
    have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg _ h); refine disjoint_left.mpr ?_
    rintro (c | d) h₁' h₂'
    · exact disjoint_left.mp (pairwiseDisjoint_rowSupport hA hi)
        (mem_rowSupport.mpr (inl_mem_pairRowBlock.mp h₁'))
        (mem_rowSupport.mpr (inl_mem_pairRowBlock.mp h₂'))
    · exact disjoint_left.mp (pairwiseDisjoint_rowSupport hB hi)
        (mem_rowSupport.mpr (inr_mem_pairRowBlock.mp h₁'))
        (mem_rowSupport.mpr (inr_mem_pairRowBlock.mp h₂'))
  sup_parts := by
    rw [sup_image, Function.id_comp, sup_eq_biUnion]; ext (c | d) <;>
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    · exact ⟨colOwner hA c, inl_mem_pairRowBlock.mpr (apply_colOwner_eq_one hA c)⟩
    · exact ⟨colOwner hB d, inr_mem_pairRowBlock.mpr (apply_colOwner_eq_one hB d)⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and]; rintro ⟨i, hE⟩
    obtain ⟨c, hc⟩ := hA.2.1 i
    exact Finset.notMem_empty (Sum.inl c) (hE ▸ inl_mem_pairRowBlock.mpr hc)
@[simp] theorem pairToFinpartition_parts (hA : IsBinaryPartitionMatrix A)
    (hB : IsBinaryPartitionMatrix B) :
    (pairToFinpartition hA hB).parts = Finset.univ.image (pairRowBlock A B) := rfl
theorem card_parts_pairToFinpartition (hA : IsBinaryPartitionMatrix A)
    (hB : IsBinaryPartitionMatrix B) : (pairToFinpartition hA hB).parts.card = m := by
  rw [pairToFinpartition_parts, card_image_of_injective _ (pairRowBlock_inj hA B), card_fin]
theorem isMixedTwoRowPartition_pairToFinpartition (hA : IsBinaryPartitionMatrix A)
    (hB : IsBinaryPartitionMatrix B) : IsMixedTwoRowPartition (pairToFinpartition hA hB) := by
  intro S hS; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨c, hc⟩ := hA.2.1 i; obtain ⟨d, hd⟩ := hB.2.1 i
  exact ⟨⟨c, inl_mem_pairRowBlock.mpr hc⟩, ⟨d, inr_mem_pairRowBlock.mpr hd⟩⟩
theorem isIndecomposablePartition_pairToFinpartition (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B) :
    IsIndecomposablePartition (twoRowFinpartition hn₁ hn₂) (pairToFinpartition hA hB) :=
  (isMixedTwoRowPartition_pairToFinpartition hA hB).isIndecomposablePartition hn₁ hn₂
end PairPartition
private def embMat {m n : ℕ} {α : Type*} [DecidableEq α] (emb : Fin n ↪ α)
    (f : Fin m → Finset α) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if emb j ∈ f i then 1 else 0
private lemma isBin_embMat {m n : ℕ} {α : Type*} [DecidableEq α] [Fintype α]
    (ν : Finpartition (Finset.univ : Finset α)) (emb : Fin n ↪ α) (e : Fin m ≃ ν.parts)
    (hrow : ∀ i, ∃ j, emb j ∈ (e i).1) : IsBinaryPartitionMatrix (embMat emb fun i ↦ (e i).1) := by
  refine ⟨fun i j ↦ by simp only [embMat, Matrix.of_apply]; split_ifs <;> simp,
    fun i ↦ let ⟨j, hj⟩ := hrow i; ⟨j, by simp [embMat, hj]⟩, fun j ↦ ?_⟩
  let S₀ : ν.parts := ⟨ν.part (emb j), ν.part_mem.mpr (mem_univ _)⟩
  rw [sum_eq_single (e.symm S₀) (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
  · simp [embMat, S₀, ν.mem_part_self.mpr (mem_univ (emb j))]
  · simp only [embMat, Matrix.of_apply, ite_eq_right_iff, one_ne_zero]; exact fun hj ↦ hi <|
      e.injective <| Subtype.ext <| (ν.eq_of_mem_parts (e i).2 S₀.2 hj
        (ν.mem_part_self.mpr (mem_univ _))).trans (by simp [S₀])
private abbrev MixedCardSet (m n₁ n₂ : ℕ) :=
  (Finset.univ.filter (@IsMixedTwoRowPartition n₁ n₂)).filter fun ν ↦ ν.parts.card = m
private noncomputable def fiberFwd {m : ℕ} : ((ν : MixedCardSet m n₁ n₂) × (Fin m ≃ ν.1.parts)) →
    (validPartitionMatrices m n₁ ×ˢ validPartitionMatrices m n₂) := fun ⟨ν, e⟩ ↦
  let hmix := (mem_filter.mp (mem_filter.mp ν.2).1).2
  ⟨(embMat ⟨Sum.inl, Sum.inl_injective⟩ fun i ↦ (e i).1,
      embMat ⟨Sum.inr, Sum.inr_injective⟩ fun i ↦ (e i).1),
    mem_product.mpr ⟨mem_validPartitionMatrices.mpr (isBin_embMat ν.1 _ e fun i ↦
      (hmix (e i).1 (e i).2).1), mem_validPartitionMatrices.mpr
      (isBin_embMat ν.1 _ e fun i ↦ (hmix (e i).1 (e i).2).2)⟩⟩
private lemma block_embMat {m : ℕ}
    (ν : Finpartition (Finset.univ : Finset ((Fin n₁) ⊕ (Fin n₂)))) (e : Fin m ≃ ν.parts) (i) :
    pairRowBlock (embMat ⟨Sum.inl, Sum.inl_injective⟩ fun r ↦ (e r).1)
      (embMat ⟨Sum.inr, Sum.inr_injective⟩ fun r ↦ (e r).1) i = (e i).1 := by
  ext (c | d) <;> [by_cases h : Sum.inl c ∈ (e i).1; by_cases h : Sum.inr d ∈ (e i).1] <;>
    simp [embMat, h]
private lemma part_fiberFwd {m : ℕ} (ν : MixedCardSet m n₁ n₂) (e : Fin m ≃ ν.1.parts) :
    pairToFinpartition (mem_validPartitionMatrices.mp (mem_product.mp (fiberFwd ⟨ν, e⟩).2).1)
      (mem_validPartitionMatrices.mp (mem_product.mp (fiberFwd ⟨ν, e⟩).2).2) = ν.1 := by
  refine Finpartition.ext ?_; rw [pairToFinpartition_parts]; ext S; rw [Finset.mem_image]
  exact ⟨fun ⟨i, _, hi⟩ ↦ by dsimp [fiberFwd] at hi; rw [block_embMat] at hi; exact hi ▸ (e i).2,
    fun hS ↦ ⟨e.symm ⟨S, hS⟩, Finset.mem_univ _, by dsimp [fiberFwd]; rw [block_embMat]; simp⟩⟩
private lemma fiberFwd_bijective (m : ℕ) : Function.Bijective (@fiberFwd n₁ n₂ m) := by
  refine ⟨fun ⟨ν₁, e₁⟩ ⟨ν₂, e₂⟩ hEq ↦ ?_, fun ⟨⟨A, B⟩, hp⟩ ↦ ?_⟩
  · have hA_eq := congrArg (fun x ↦ x.1.1) hEq; have hB_eq := congrArg (fun x ↦ x.1.2) hEq
    dsimp only [fiberFwd] at hA_eq hB_eq
    obtain rfl : ν₁ = ν₂ := Subtype.ext <| Finpartition.ext <| by
      have hp₁ := congrArg Finpartition.parts (part_fiberFwd ν₁ e₁)
      have hp₂ := congrArg Finpartition.parts (part_fiberFwd ν₂ e₂)
      simp only [pairToFinpartition_parts] at hp₁ hp₂
      rw [← hp₁, ← hp₂]; dsimp only [fiberFwd]; rw [hA_eq, hB_eq]
    refine Sigma.ext rfl (heq_of_eq (Equiv.ext fun i ↦ Subtype.ext ?_))
    rw [← block_embMat ν₁.1 e₁ i, ← block_embMat ν₁.1 e₂ i, hA_eq, hB_eq]
  · have hA : IsBinaryPartitionMatrix A := mem_validPartitionMatrices.mp (mem_product.mp hp).1
    have hB : IsBinaryPartitionMatrix B := mem_validPartitionMatrices.mp (mem_product.mp hp).2
    let ν₀ : MixedCardSet m n₁ n₂ := ⟨pairToFinpartition hA hB, mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, isMixedTwoRowPartition_pairToFinpartition hA hB⟩,
      card_parts_pairToFinpartition hA hB⟩⟩
    let e₀ : Fin m ≃ ν₀.1.parts := Equiv.ofBijective
      (fun i ↦ ⟨pairRowBlock A B i, mem_image_of_mem _ (mem_univ i)⟩)
      ⟨fun _ _ h ↦ pairRowBlock_inj hA B (congrArg Subtype.val h), fun ⟨S, hS⟩ ↦ by
        obtain ⟨i, _, hi⟩ := mem_image.mp hS; exact ⟨i, Subtype.ext hi⟩⟩
    refine ⟨⟨ν₀, e₀⟩, Subtype.ext (Prod.ext (Matrix.ext fun i c ↦ ?_) (Matrix.ext fun i d ↦ ?_))⟩
    · change (if Sum.inl c ∈ pairRowBlock A B i then 1 else 0) = A i c
      rcases hA.1 i c with h0 | h1 <;> [simp [h0]; simp [h1]]
    · change (if Sum.inr d ∈ pairRowBlock A B i then 1 else 0) = B i d
      rcases hB.1 i d with h0 | h1 <;> [simp [h0]; simp [h1]]
theorem sum_validPartitionMatrices_eq_factorial_mul_sum_mixed {R : Type*} [AddCommMonoid R]
    {m : ℕ} (F : Finpartition (Finset.univ : Finset ((Fin n₁) ⊕ (Fin n₂))) → R) :
    ∑ p ∈ (validPartitionMatrices m n₁ ×ˢ validPartitionMatrices m n₂).attach,
        F (pairToFinpartition (mem_validPartitionMatrices.mp (mem_product.mp p.2).1)
          (mem_validPartitionMatrices.mp (mem_product.mp p.2).2)) =
      m.factorial • ∑ ν ∈ (Finset.univ.filter (@IsMixedTwoRowPartition n₁ n₂)).filter
        (fun ν ↦ ν.parts.card = m), F ν := by
  rw [← univ_eq_attach, ← Fintype.sum_bijective fiberFwd (fiberFwd_bijective m) (fun x ↦ F x.1.1) _
    (fun ⟨ν, e⟩ ↦ congrArg F (part_fiberFwd ν e).symm), Fintype.sum_sigma]
  have hcard (ν : MixedCardSet m n₁ n₂) : Fintype.card (Fin m ≃ ν.1.parts) = m.factorial := by
    have hc : Fintype.card ν.1.parts = Fintype.card (Fin m) := by
      rw [Fintype.card_coe, Fintype.card_fin]; exact (mem_filter.mp ν.2).2
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq hc)),
      Fintype.card_perm, Fintype.card_fin]
  simp only [sum_const, card_univ, hcard, ← sum_coe_sort _ F, smul_sum]
/-- `m!`-fiber sum identity over `2`-row indecomposable partitions. -/
theorem sum_validPartitionMatrices_eq_factorial_mul_sum_indecomposable {R : Type*}
    [AddCommMonoid R] {m : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (F : Finpartition (Finset.univ : Finset ((Fin n₁) ⊕ (Fin n₂))) → R)
    (hF : ∀ ν, IsIndecomposablePartition (twoRowFinpartition hn₁ hn₂) ν →
      ν.parts.card = m → ¬ IsMixedTwoRowPartition ν → F ν = 0) :
    ∑ p ∈ (validPartitionMatrices m n₁ ×ˢ validPartitionMatrices m n₂).attach,
        F (pairToFinpartition (mem_validPartitionMatrices.mp (mem_product.mp p.2).1)
          (mem_validPartitionMatrices.mp (mem_product.mp p.2).2)) =
      m.factorial • ∑ ν ∈ (Finset.univ.filter (IsIndecomposablePartition
        (twoRowFinpartition hn₁ hn₂))).filter (fun ν ↦ ν.parts.card = m), F ν := by
  rw [sum_validPartitionMatrices_eq_factorial_mul_sum_mixed F]; congr 1
  refine sum_subset (fun ν hν ↦ ?_) (fun ν hν hnot ↦ ?_)
  · simp only [mem_filter, Finset.mem_univ, true_and] at hν ⊢
    exact ⟨hν.1.isIndecomposablePartition hn₁ hn₂, hν.2⟩
  · simp only [mem_filter, Finset.mem_univ, true_and] at hν hnot
    exact hF ν hν.1 hν.2 fun hm ↦ hnot ⟨hm, hν.2⟩
end TwoRowIndecomposableFiber

/-! ### 3. Unimodular Pivot Reconstruction and Constrained Torus Riemann Sums -/
section ConstrainedTorusGrid
section Congruence
variable {m k₁ k₂ : ℕ} (A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ)
  (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ)
/-- Modular row-sum congruence `A\{\theta\} \equiv B\{\omega\} \pmod{2\pi}`. -/
def IsModRowCongruent : Prop := ∀ i : Fin m, ∃ q : ℤ,
  (∑ c, (A i c : ℝ) * zeroSumAugment θ c) - (∑ d, (B i d : ℝ) * zeroSumAugment ω d) =
    2 * Real.pi * (q : ℝ)
theorem isModRowCongruent_def : IsModRowCongruent A B θ ω ↔ ∀ i : Fin m, ∃ q : ℤ,
    (∑ c, (A i c : ℝ) * zeroSumAugment θ c) - (∑ d, (B i d : ℝ) * zeroSumAugment ω d) =
      2 * Real.pi * (q : ℝ) := Iff.rfl
noncomputable instance instDecidableIsModRowCongruent : Decidable (IsModRowCongruent A B θ ω) :=
  Classical.propDecidable _
/-- Exact row-sum equality `A\{\theta\} = B\{\omega\}` in `ℝ^m`. -/
def IsExactRowEqual : Prop :=
  ∀ i : Fin m, (∑ c, (A i c : ℝ) * zeroSumAugment θ c) = ∑ d, (B i d : ℝ) * zeroSumAugment ω d
theorem isExactRowEqual_def : IsExactRowEqual A B θ ω ↔ ∀ i : Fin m,
    (∑ c, (A i c : ℝ) * zeroSumAugment θ c) = ∑ d, (B i d : ℝ) * zeroSumAugment ω d := Iff.rfl
end Congruence
theorem IsExactRowEqual.isModRowCongruent {m k₁ k₂ : ℕ} {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ}
    {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ} {θ : Fin k₁ → ℝ} {ω : Fin k₂ → ℝ}
    (h : IsExactRowEqual A B θ ω) : IsModRowCongruent A B θ ω := fun i ↦ ⟨0, by simp [h i]⟩

section Pivots
variable {m k : ℕ} {A : Matrix (Fin m) (Fin (k + 1)) ℕ}
/-- Row index owning the redundant final column `Fin.last k` of `A`. -/
noncomputable def lastRow (hA : IsBinaryPartitionMatrix A) : Fin m := colOwner hA (Fin.last k)
theorem truncRowSupport_nonempty (hA : IsBinaryPartitionMatrix A) {i : Fin m}
    (hi : i ≠ lastRow hA) : (Finset.univ.filter fun j : Fin k ↦ A i j.castSucc = 1).Nonempty :=
  let ⟨c, hc⟩ := hA.2.1 i; Fin.lastCases (fun h ↦ absurd ((eq_colOwner_iff hA).mpr h) hi)
    (fun j hj ↦ ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩) c hc
/-- Minimum column `< k` owned by row `i ≠ lastRow hA`. -/
noncomputable def rowPivot (hA : IsBinaryPartitionMatrix A) (i : Fin m) (hi : i ≠ lastRow hA) :
    Fin k := (Finset.univ.filter fun j : Fin k ↦ A i j.castSucc = 1).min'
      (truncRowSupport_nonempty hA hi)
theorem apply_rowPivot_eq_one (hA : IsBinaryPartitionMatrix A) (i : Fin m) (hi : i ≠ lastRow hA) :
    A i (rowPivot hA i hi).castSucc = 1 :=
  (mem_filter.mp (min'_mem _ (truncRowSupport_nonempty hA hi))).2
theorem colOwner_rowPivot (hA : IsBinaryPartitionMatrix A) (i : Fin m) (hi : i ≠ lastRow hA) :
    colOwner hA (rowPivot hA i hi).castSucc = i :=
  ((eq_colOwner_iff hA).mpr (apply_rowPivot_eq_one hA i hi)).symm
theorem rowPivot_injective (hA : IsBinaryPartitionMatrix A) :
    Function.Injective (fun p : {i : Fin m // i ≠ lastRow hA} ↦ rowPivot hA p.1 p.2) :=
  fun p₁ p₂ h ↦ Subtype.ext <| by
    dsimp only at h; rw [← colOwner_rowPivot hA p₁.1 p₁.2, ← colOwner_rowPivot hA p₂.1 p₂.2, h]
/-- Pivot columns `{rowPivot hA i hi | i ≠ lastRow hA}` in `Fin k`. -/
noncomputable def pivotCols (hA : IsBinaryPartitionMatrix A) : Finset (Fin k) :=
  (Finset.univ : Finset {i : Fin m // i ≠ lastRow hA}).map
    ⟨fun p ↦ rowPivot hA p.1 p.2, rowPivot_injective hA⟩
/-- Free (non-pivot) columns in `Fin k`, of exact cardinality `k + 1 - m`. -/
noncomputable def freeCols (hA : IsBinaryPartitionMatrix A) : Finset (Fin k) :=
  Finset.univ \ pivotCols hA
@[simp] theorem card_freeCols (hm : 1 ≤ m) (hA : IsBinaryPartitionMatrix A) :
    (freeCols hA).card = k + 1 - m := by
  have := le_of_isBinaryPartitionMatrix hA
  rw [freeCols, card_sdiff, Finset.inter_eq_left.mpr (subset_univ _), card_fin, pivotCols, card_map,
    card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
/-- Order isomorphism `Fin (k + 1 - m) ≃o freeCols hA`. -/
noncomputable def freeColIso (hm : 1 ≤ m) (hA : IsBinaryPartitionMatrix A) :
    Fin (k + 1 - m) ≃o freeCols hA := (freeCols hA).orderIsoOfFin (card_freeCols hm hA)
private lemma mem_pivotCols_iff (hA : IsBinaryPartitionMatrix A) {j : Fin k} : j ∈ pivotCols hA ↔
    ∃ hi : colOwner hA j.castSucc ≠ lastRow hA, rowPivot hA (colOwner hA j.castSucc) hi = j := by
  simp only [pivotCols, Finset.mem_map, Finset.mem_univ, true_and, Subtype.exists]
  exact ⟨fun ⟨i, hi, hj⟩ ↦ by subst hj; exact ⟨by simpa [colOwner_rowPivot] using hi,
    by simp [colOwner_rowPivot]⟩, fun ⟨hi, hj⟩ ↦ ⟨colOwner hA j.castSucc, hi, hj⟩⟩
private lemma row_sum_piv (hm : 1 ≤ m) (hA : IsBinaryPartitionMatrix A) {i : Fin m}
    (hi : i ≠ lastRow hA) (θ : Fin k → ℝ) : ∑ c, (A i c : ℝ) * zeroSumAugment θ c =
      θ (rowPivot hA i hi) + ∑ r, (A i ((freeColIso hm hA r).1).castSucc : ℝ) *
        θ ((freeColIso hm hA r).1) := by
  rw [Fin.sum_univ_castSucc, apply_eq_zero_of_ne_colOwner hA hi, Nat.cast_zero, zero_mul, add_zero]
  simp only [zeroSumAugment_castSucc]
  have hdisj : Disjoint (pivotCols hA) (freeCols hA) := disjoint_sdiff
  rw [show (Finset.univ : Finset (Fin k)) = pivotCols hA ∪ freeCols hA by
      rw [freeCols, union_sdiff_of_subset (subset_univ _)], sum_union hdisj]; congr 1
  · rw [sum_eq_single (rowPivot hA i hi) (fun j hj hne ↦ ?_) (fun hn ↦ absurd
      ((mem_pivotCols_iff hA).mpr ⟨by simpa [colOwner_rowPivot] using hi,
        by simp [colOwner_rowPivot]⟩) hn), apply_rowPivot_eq_one hA i hi, Nat.cast_one, one_mul]
    obtain ⟨_, hj'⟩ := (mem_pivotCols_iff hA).mp hj
    rw [apply_eq_zero_of_ne_colOwner hA fun hEq ↦ hne (hj'.symm.trans (by subst hEq; rfl)),
      Nat.cast_zero, zero_mul]
  · rw [← sum_coe_sort (freeCols hA) (fun j : Fin k ↦ (A i j.castSucc : ℝ) * θ j)]
    exact (Fintype.sum_equiv (freeColIso hm hA).toEquiv _ _ fun _ ↦ rfl).symm
end Pivots

/-- Second component `\omega \in (-\pi, \pi]^{k_2}` of the constrained torus parametrization. -/
noncomputable def constrainedOmega {m k₁ k₂ : ℕ} (z : Fin (k₁ + 1 - m + k₂) → ℝ) : Fin k₂ → ℝ :=
  fun s ↦ torusMod2Pi (z (Fin.natAdd (k₁ + 1 - m) s))
theorem constrainedOmega_def {m k₁ k₂ : ℕ} (z : Fin (k₁ + 1 - m + k₂) → ℝ) (s : Fin k₂) :
    constrainedOmega z s = torusMod2Pi (z (Fin.natAdd (k₁ + 1 - m) s)) := rfl
theorem constrainedOmega_mem_Ioc {m k₁ k₂ : ℕ} (z : Fin (k₁ + 1 - m + k₂) → ℝ) (s : Fin k₂) :
    constrainedOmega z s ∈ Set.Ioc (-Real.pi) Real.pi := torusMod2Pi_mem_Ioc _

section ConstrainedParam
variable {m k₁ k₂ : ℕ} {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ}
section ExplicitB
variable (hm : 1 ≤ m) (hA : IsBinaryPartitionMatrix A) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ)
/-- Linear pre-modular expression for the `i`-th pivot coordinate of `constrainedTheta`. -/
noncomputable def pivotLinearArg (i : Fin m) (z : Fin (k₁ + 1 - m + k₂) → ℝ) : ℝ :=
  (∑ d, (B i d : ℝ) * zeroSumAugment (fun s ↦ z (Fin.natAdd (k₁ + 1 - m) s)) d) -
    ∑ r, (A i ((freeColIso hm hA r).1).castSucc : ℝ) * z (Fin.castAdd k₂ r)
theorem pivotLinearArg_def (i : Fin m) (z : Fin (k₁ + 1 - m + k₂) → ℝ) :
    pivotLinearArg hm hA B i z =
      (∑ d, (B i d : ℝ) * zeroSumAugment (fun s ↦ z (Fin.natAdd (k₁ + 1 - m) s)) d) -
        ∑ r, (A i ((freeColIso hm hA r).1).castSucc : ℝ) * z (Fin.castAdd k₂ r) := rfl
/-- First component `\theta \in (-\pi, \pi]^{k_1}` reconstructed from `z = (u, \omega)`. -/
noncomputable def constrainedTheta (z : Fin (k₁ + 1 - m + k₂) → ℝ) : Fin k₁ → ℝ := fun j ↦
  if hj : j ∈ freeCols hA then torusMod2Pi (z (Fin.castAdd k₂ ((freeColIso hm hA).symm ⟨j, hj⟩)))
  else torusMod2Pi (pivotLinearArg hm hA B (colOwner hA j.castSucc) z)
theorem constrainedTheta_def (z : Fin (k₁ + 1 - m + k₂) → ℝ) (j : Fin k₁) :
    constrainedTheta hm hA B z j =
      if hj : j ∈ freeCols hA then
        torusMod2Pi (z (Fin.castAdd k₂ ((freeColIso hm hA).symm ⟨j, hj⟩)))
      else torusMod2Pi (pivotLinearArg hm hA B (colOwner hA j.castSucc) z) := rfl
theorem constrainedTheta_of_mem_freeCols (z : Fin (k₁ + 1 - m + k₂) → ℝ) {j : Fin k₁}
    (hj : j ∈ freeCols hA) : constrainedTheta hm hA B z j =
      torusMod2Pi (z (Fin.castAdd k₂ ((freeColIso hm hA).symm ⟨j, hj⟩))) := by
  simp [constrainedTheta, hj]
theorem constrainedTheta_rowPivot (z : Fin (k₁ + 1 - m + k₂) → ℝ) {i : Fin m}
    (hi : i ≠ lastRow hA) :
    constrainedTheta hm hA B z (rowPivot hA i hi) = torusMod2Pi (pivotLinearArg hm hA B i z) := by
  have hnot : rowPivot hA i hi ∉ freeCols hA := fun h ↦
    (mem_sdiff.mp h).2 (mem_map.mpr ⟨⟨i, hi⟩, mem_univ _, rfl⟩)
  simp [constrainedTheta, hnot, colOwner_rowPivot]
theorem constrainedTheta_mem_Ioc (z : Fin (k₁ + 1 - m + k₂) → ℝ) (j : Fin k₁) :
    constrainedTheta hm hA B z j ∈ Set.Ioc (-Real.pi) Real.pi := by
  simp only [constrainedTheta]; split_ifs <;> exact torusMod2Pi_mem_Ioc _
end ExplicitB
/-- Inverse projection `(θ, ω) ↦ z = (θ|_{freeCols}, ω)` onto `Fin (k₁ + 1 - m + k₂) → ℝ`. -/
noncomputable def constrainedParams (hm : 1 ≤ m) (hA : IsBinaryPartitionMatrix A)
    (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) : Fin (k₁ + 1 - m + k₂) → ℝ :=
  Fin.append (fun r ↦ θ ((freeColIso hm hA r).1)) ω
theorem constrainedParams_def (hm : 1 ≤ m) (hA : IsBinaryPartitionMatrix A)
    (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) :
    constrainedParams hm hA θ ω = Fin.append (fun r ↦ θ ((freeColIso hm hA r).1)) ω := rfl
private lemma piv_scale (hm : 1 ≤ m) (hA : IsBinaryPartitionMatrix A)
    (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ) (i : Fin m) {x y : Fin (k₁ + 1 - m + k₂) → ℝ} (c : ℝ)
    (ℓ : Fin (k₁ + 1 - m + k₂) → ℤ) (h : ∀ idx, x idx - y idx = c * (ℓ idx : ℝ)) :
    ∃ q : ℤ, pivotLinearArg hm hA B i x - pivotLinearArg hm hA B i y = c * (q : ℝ) := by
  let aug (d : Fin (k₂ + 1)) : ℤ := Fin.lastCases (-∑ s, ℓ (Fin.natAdd (k₁ + 1 - m) s))
    (fun s ↦ ℓ (Fin.natAdd (k₁ + 1 - m) s)) d
  have ha (d : Fin (k₂ + 1)) : zeroSumAugment (fun s ↦ x (Fin.natAdd (k₁ + 1 - m) s)) d -
      zeroSumAugment (fun s ↦ y (Fin.natAdd (k₁ + 1 - m) s)) d = c * (aug d : ℝ) :=
    Fin.lastCases (motive := fun d ↦ zeroSumAugment _ d - zeroSumAugment _ d = c * (aug d : ℝ))
      (by simp only [zeroSumAugment_last, aug, Fin.lastCases_last, Int.cast_neg, Int.cast_sum,
            mul_neg, mul_sum, neg_sub_neg, ← sum_sub_distrib, ← sum_neg_distrib]
          exact sum_congr rfl fun s _ ↦ by linarith [h (Fin.natAdd (k₁ + 1 - m) s)])
      (fun s ↦ by simpa [aug] using h _) d
  refine ⟨(∑ d, (B i d : ℤ) * aug d) - ∑ r, (A i ((freeColIso hm hA r).1).castSucc : ℤ) *
    ℓ (Fin.castAdd k₂ r), ?_⟩
  dsimp only [pivotLinearArg]; rw [sub_sub_sub_comm, Int.cast_sub, mul_sub]
  congr 1 <;> rw [← sum_sub_distrib, Int.cast_sum, mul_sum] <;> exact sum_congr rfl fun _ _ ↦ by
    first | rw [← mul_sub, ha _] | rw [← mul_sub, h (Fin.castAdd _ _)]
    push_cast; ring

theorem isModRowCongruent_constrained {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ} (hm : 1 ≤ m)
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B)
    (z : Fin (k₁ + 1 - m + k₂) → ℝ) :
    IsModRowCongruent A B (constrainedTheta hm hA B z) (constrainedOmega z) := by
  let θ := constrainedTheta hm hA B z; let ω := constrainedOmega z
  let diff (j : Fin m) : ℝ := (∑ c, (A j c : ℝ) * zeroSumAugment θ c) -
    ∑ d, (B j d : ℝ) * zeroSumAugment ω d
  have hsum0 {k : ℕ} {M : Matrix (Fin m) (Fin (k + 1)) ℕ} (hM : IsBinaryPartitionMatrix M)
      (v : Fin k → ℝ) : ∑ i, ∑ c, (M i c : ℝ) * zeroSumAugment v c = 0 := by
    rw [sum_comm (f := fun i c ↦ (M i c : ℝ) * zeroSumAugment v c)]
    simp_rw [← sum_mul, ← Nat.cast_sum, hM.2.2, Nat.cast_one, one_mul]; exact sum_zeroSumAugment v
  have hnl (i : Fin m) (hi : i ≠ lastRow hA) : ∃ q : ℤ, diff i = 2 * Real.pi * (q : ℝ) := by
    dsimp only [diff]; rw [row_sum_piv hm hA hi, show θ (rowPivot hA i hi) =
      torusMod2Pi (pivotLinearArg hm hA B i z) from constrainedTheta_rowPivot hm hA B z hi]
    obtain ⟨q₀, hq₀⟩ := exists_int_sub_torusMod2Pi (pivotLinearArg hm hA B i z)
    choose ℓ hℓ using fun idx ↦ exists_int_sub_torusMod2Pi (z idx)
    obtain ⟨q₁, hps⟩ := piv_scale hm hA B i (x := z) (y := constrainedParams hm hA θ ω)
      (2 * Real.pi) ℓ fun idx ↦ Fin.addCases (fun r ↦ by
        simp only [constrainedParams, Fin.append_left]; rw [show θ ((freeColIso hm hA r).1) = _ from
          constrainedTheta_of_mem_freeCols hm hA B z (freeColIso hm hA r).2,
          OrderIso.symm_apply_apply]; exact hℓ _)
        (fun s ↦ by simp only [constrainedParams, Fin.append_right]; exact hℓ _) idx
    have hpiv_y : pivotLinearArg hm hA B i (constrainedParams hm hA θ ω) =
        (∑ d, (B i d : ℝ) * zeroSumAugment ω d) -
          ∑ r, (A i ((freeColIso hm hA r).1).castSucc : ℝ) * θ ((freeColIso hm hA r).1) := by
      simp only [pivotLinearArg, constrainedParams, Fin.append_left, Fin.append_right]
    refine ⟨q₁ - q₀, ?_⟩; rw [hpiv_y] at hps; push_cast; linear_combination hps - hq₀
  intro i; by_cases hi : i = lastRow hA
  · subst hi; let q (j : Fin m) : ℤ := if hj : j = lastRow hA then 0 else (hnl j hj).choose
    refine ⟨-∑ j ∈ Finset.univ.erase (lastRow hA), q j, ?_⟩
    have htot : ∑ j, diff j = 0 := by
      dsimp only [diff]; rw [sum_sub_distrib, hsum0 hA, hsum0 hB, sub_self]
    rw [← add_sum_erase Finset.univ _ (mem_univ (lastRow hA))] at htot
    have her : ∑ j ∈ Finset.univ.erase (lastRow hA), diff j =
        2 * Real.pi * ((∑ j ∈ Finset.univ.erase (lastRow hA), q j : ℤ) : ℝ) := by
      rw [Int.cast_sum, mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
      have hj' := ne_of_mem_erase hj; simp only [q, hj', ↓reduceDIte]; exact (hnl j hj').choose_spec
    dsimp only [diff] at htot; rw [Int.cast_neg]; linarith
  · exact hnl i hi

theorem constrainedParams_leftInv (hm : 1 ≤ m) (hA : IsBinaryPartitionMatrix A)
    (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ) {z : Fin (k₁ + 1 - m + k₂) → ℝ}
    (hz : ∀ idx, z idx ∈ Set.Ioc (-Real.pi) Real.pi) :
    constrainedParams hm hA (constrainedTheta hm hA B z) (constrainedOmega z) = z := by
  ext idx; refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) idx
  · simp only [constrainedParams, Fin.append_left,
      constrainedTheta_of_mem_freeCols hm hA B z (freeColIso hm hA r).2]
    simpa using torusMod2Pi_eq_self.mpr (hz (Fin.castAdd k₂ r))
  · simp only [constrainedParams, Fin.append_right, constrainedOmega_def]
    exact torusMod2Pi_eq_self.mpr (hz (Fin.natAdd (k₁ + 1 - m) s))
theorem constrainedParams_rightInv {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ} (hm : 1 ≤ m)
    (hA : IsBinaryPartitionMatrix A) {θ : Fin k₁ → ℝ} {ω : Fin k₂ → ℝ}
    (hθ : ∀ j, θ j ∈ Set.Ioc (-Real.pi) Real.pi) (hω : ∀ s, ω s ∈ Set.Ioc (-Real.pi) Real.pi)
    (hcong : IsModRowCongruent A B θ ω) :
    constrainedTheta hm hA B (constrainedParams hm hA θ ω) = θ ∧
      constrainedOmega (constrainedParams hm hA θ ω) = ω := by
  refine ⟨funext fun j ↦ ?_, funext fun s ↦ ?_⟩
  · by_cases hj : j ∈ freeCols hA
    · simp only [constrainedTheta_of_mem_freeCols hm hA B _ hj, constrainedParams, Fin.append_left,
        OrderIso.apply_symm_apply]; exact torusMod2Pi_eq_self.mpr (hθ j)
    · obtain ⟨hi, hjpiv⟩ := (mem_pivotCols_iff hA).mp
        (by_contra fun hn ↦ hj (mem_sdiff.mpr ⟨mem_univ j, hn⟩))
      rw [← hjpiv, constrainedTheta_rowPivot hm hA B _ hi]
      obtain ⟨q, hq⟩ := hcong (colOwner hA j.castSucc); rw [row_sum_piv hm hA hi θ] at hq
      have harg : pivotLinearArg hm hA B (colOwner hA j.castSucc) (constrainedParams hm hA θ ω) =
          θ (rowPivot hA (colOwner hA j.castSucc) hi) + 2 * Real.pi * ((-q : ℤ) : ℝ) := by
        dsimp only [pivotLinearArg, constrainedParams]
        simp only [Fin.append_left, Fin.append_right]; push_cast; linarith
      rw [harg, torusMod2Pi_add_two_pi_int, hjpiv, torusMod2Pi_eq_self.mpr (hθ j)]
  · simp only [constrainedOmega_def, constrainedParams, Fin.append_right]
    exact torusMod2Pi_eq_self.mpr (hω s)
private lemma theta_mem_grid {T : ℕ} (hT : 1 ≤ T) (hm : 1 ≤ m) (hA : IsBinaryPartitionMatrix A)
    (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ) {z : Fin (k₁ + 1 - m + k₂) → ℝ}
    (hz : z ∈ Fintype.piFinset fun _ ↦ angularFourierGrid T) (j : Fin k₁) :
    constrainedTheta hm hA B z j ∈ angularFourierGrid T := by
  have hzm (idx) := (mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hz idx)
  by_cases hj : j ∈ freeCols hA
  · rw [constrainedTheta_of_mem_freeCols hm hA B z hj, torusMod2Pi_eq_self.mpr (hzm _).1]
    exact Fintype.mem_piFinset.mp hz _
  · rw [show constrainedTheta hm hA B z j = torusMod2Pi
        (pivotLinearArg hm hA B (colOwner hA j.castSucc) z) by simp [constrainedTheta, hj]]
    choose ℓ hℓ using fun idx ↦ (hzm idx).2
    have h0 : pivotLinearArg hm hA B (colOwner hA j.castSucc) 0 = 0 := by
      have hz0 (d : Fin (k₂ + 1)) : zeroSumAugment (0 : Fin k₂ → ℝ) d = 0 :=
        Fin.lastCases (by simp [zeroSumAugment_last]) (fun _ ↦ by simp) d
      change (∑ d, (B _ d : ℝ) * zeroSumAugment (0 : Fin k₂ → ℝ) d) -
        ∑ r, (A _ ((freeColIso hm hA r).1).castSucc : ℝ) * 0 = 0; simp [hz0]
    obtain ⟨M, hps⟩ := piv_scale hm hA B (colOwner hA j.castSucc) (x := z) (y := 0)
      (2 * Real.pi / T) ℓ fun idx ↦ by
        simp only [Pi.zero_apply, sub_zero, hℓ idx, angularFourierFreq_def]; ring
    rw [h0, sub_zero] at hps
    rw [show pivotLinearArg hm hA B (colOwner hA j.castSucc) z = angularFourierFreq T M by
      rw [hps, angularFourierFreq_def]; ring]; exact torusMod2Pi_mem_angularFourierGrid hT M
end ConstrainedParam

/-- Exact discrete Fourier grid bijection between congruent pairs in `F_T^{k₁} × F_T^{k₂}` and
unconstrained parameters in `F_T^{k₁ + 1 - m + k₂}`. -/
theorem sum_constrainedGrid_eq_sum_angularFourierGrid {E : Type*} [AddCommMonoid E]
    {m k₁ k₂ T : ℕ} (hT : 1 ≤ T) (hm : 1 ≤ m) {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ}
    {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ} (hA : IsBinaryPartitionMatrix A)
    (hB : IsBinaryPartitionMatrix B) (H : (Fin k₁ → ℝ) → (Fin k₂ → ℝ) → E) :
    ∑ p ∈ ((Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
        (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T)).filter
        (fun p ↦ IsModRowCongruent A B p.1 p.2), H p.1 p.2 =
      ∑ z ∈ Fintype.piFinset (fun _ : Fin (k₁ + 1 - m + k₂) ↦ angularFourierGrid T),
        H (constrainedTheta hm hA B z) (constrainedOmega z) := by
  symm; refine sum_nbij' (fun z ↦ (constrainedTheta hm hA B z, constrainedOmega z))
    (fun p ↦ constrainedParams hm hA p.1 p.2) (fun z hz ↦ ?_) (fun p hp ↦ ?_)
    (fun z hz ↦ constrainedParams_leftInv hm hA B fun idx ↦
      ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hz idx)).1)
    (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · refine mem_filter.mpr ⟨mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦
        theta_mem_grid hT hm hA B hz j, Fintype.mem_piFinset.mpr fun s ↦ ?_⟩,
      isModRowCongruent_constrained hm hA hB z⟩
    have hs := Fintype.mem_piFinset.mp hz (Fin.natAdd (k₁ + 1 - m) s)
    change constrainedOmega z s ∈ angularFourierGrid T
    rwa [constrainedOmega_def, torusMod2Pi_eq_self.mpr ((mem_angularFourierGrid_iff hT).mp hs).1]
  · obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_filter.mp hp).1
    exact Fintype.mem_piFinset.mpr fun idx ↦ Fin.addCases
      (fun r ↦ by simp [constrainedParams, Fintype.mem_piFinset.mp hp1 _])
      (fun s ↦ by simp [constrainedParams, Fintype.mem_piFinset.mp hp2 s]) idx
  · obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_filter.mp hp).1
    have hinv := constrainedParams_rightInv hm hA
      (fun j ↦ ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hp1 j)).1)
      (fun s ↦ ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hp2 s)).1)
      (mem_filter.mp hp).2
    exact Prod.ext hinv.1 hinv.2

private noncomputable abbrev μIoc : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)
private instance instFiniteMuIoc : IsFiniteMeasure μIoc :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
private noncomputable abbrev μPi (α : Type*) [Fintype α] : Measure (α → ℝ) :=
  Measure.pi fun _ ↦ μIoc
private noncomputable abbrev volPi (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ volume
private lemma map_sign_add_μIoc {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (c : ℝ) :
    Measure.map (fun x ↦ torusMod2Pi (ε * x + c)) μIoc = μIoc := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let C := AddCircle (2 * Real.pi); have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hmk : MeasurePreserving (QuotientAddGroup.mk : ℝ → C) μIoc volume := by
    simpa only [μIoc, hpi] using AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  have heq : MeasurePreserving (Subtype.val ∘ AddCircle.equivIoc (2 * Real.pi) (-Real.pi))
      volume μIoc := by
    simpa only [μIoc, hpi] using (⟨measurable_subtype_coe, map_comap_subtype_coe measurableSet_Ioc
      volume⟩ : MeasurePreserving (Subtype.val : Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) → ℝ) _
        _).comp (AddCircle.measurePreserving_equivIoc (T := 2 * Real.pi) (a := -Real.pi))
  have haff : MeasurePreserving (fun a : C ↦ (if ε = 1 then a else -a) + (c : C))
      volume volume := by
    rcases hε with rfl | rfl; · simpa using measurePreserving_add_right volume (c : C)
    change MeasurePreserving ((fun a : C ↦ a + c) ∘
      (fun a : C ↦ if (-1 : ℝ) = 1 then a else -a)) volume volume
    simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
    exact (measurePreserving_add_right volume (c : C)).comp (Measure.measurePreserving_neg volume)
  have hcomp : (fun x : ℝ ↦ torusMod2Pi (ε * x + c)) =
      (Subtype.val ∘ AddCircle.equivIoc (2 * Real.pi) (-Real.pi)) ∘
        (fun a : C ↦ (if ε = 1 then a else -a) + c) ∘ (QuotientAddGroup.mk : ℝ → C) :=
    funext fun x ↦ by
      have hcoe : (if ε = 1 then (x : C) else -(x : C)) + (c : C) = ((ε * x + c : ℝ) : C) := by
        rcases hε with rfl | rfl <;>
          simp [show (-1 : ℝ) ≠ 1 by norm_num, ← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add]
      simp only [Function.comp_apply, hcoe, AddCircle.equivIoc, QuotientAddGroup.equivIocMod_coe,
        torusMod2Pi_def]
  rw [hcomp]; exact ((heq.comp haff).comp hmk).map_eq
private lemma mp_torusPi (α : Type*) [Fintype α] :
    MeasurePreserving (fun z : α → ℝ ↦ fun i ↦ torusMod2Pi (z i)) (μPi α) (μPi α) :=
  measurePreserving_pi _ _ fun _ ↦
    ⟨measurable_torusMod2Pi, by simpa using map_sign_add_μIoc (Or.inl rfl) 0⟩
private lemma map_pi_emb {I P : Type*} [Fintype I] [Fintype P] (emb : P ↪ I) :
    Measure.map (fun w : I → ℝ ↦ fun p : P ↦ w (emb p)) (μPi I) =
      ENNReal.ofReal ((2 * Real.pi) ^ (Fintype.card I - Fintype.card P)) • μPi P := by
  classical
  let pred (x : I) : Prop := ∃ p, emb p = x
  let e₂ : P ≃ {s : I // pred s} := ⟨fun p ↦ ⟨emb p, p, rfl⟩, fun s ↦ s.2.choose,
    fun p ↦ emb.injective (⟨p, rfl⟩ : ∃ q, emb q = emb p).choose_spec,
    fun s ↦ Subtype.ext s.2.choose_spec⟩
  have hmp := ((measurePreserving_piCongrLeft (fun _ ↦ μIoc) e₂.symm).prod
    (MeasurePreserving.id (μPi {s : I // ¬ pred s}))).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : I ↦ μIoc) pred)
  have hpush := congrArg (Measure.map Prod.fst) hmp.map_eq
  rw [Measure.map_map measurable_fst hmp.measurable, Measure.map_fst_prod, Measure.pi_univ,
    prod_const, card_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_neg_eq_add,
    ← two_mul, ← ENNReal.ofReal_pow (by positivity), Fintype.card_subtype_compl,
    Fintype.card_congr e₂.symm] at hpush
  rwa [show Prod.fst ∘ ((Prod.map (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e₂.symm) id) ∘
      MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ ℝ) pred) =
      fun w : I → ℝ ↦ fun p : P ↦ w (emb p) from funext fun w ↦ funext fun p ↦ by
    change Equiv.piCongrLeft (fun _ ↦ ℝ) e₂.symm (fun s : {s : I // pred s} ↦ w s.1) p = _
    simp [Equiv.piCongrLeft, e₂]] at hpush
private lemma mp_layer {I : Type*} [Fintype I] (pred : I → Prop) [DecidablePred pred]
    {ε : I → ℝ} (hε : ∀ s, ε s = 1 ∨ ε s = -1) {L : (I → ℝ) → I → ℝ}
    (hL : ∀ s, Measurable fun z ↦ L z s)
    (hdep : ∀ s (y₁ y₂ : I → ℝ), ¬ pred s → (∀ q, pred q → y₁ q = y₂ q) →
      L y₁ s - L y₂ s = ε s * (y₁ s - y₂ s)) :
    MeasurePreserving (fun y s ↦ if pred s then y s else torusMod2Pi (L y s)) (μPi I) (μPi I) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ ℝ) pred
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : I ↦ μIoc) pred
  let g₂ (u : {s : I // pred s} → ℝ) (v : {s : I // ¬ pred s} → ℝ) (s) : ℝ :=
    torusMod2Pi (ε s.1 * v s + (L (e.symm (u, 0)) s.1 - ε s.1 * (e.symm (u, 0) s.1)))
  have hg₂ : Measurable (Function.uncurry g₂) := Measurable.of_eval fun s ↦
    measurable_torusMod2Pi.comp <| (measurable_const.mul ((measurable_pi_apply s).comp
      measurable_snd)).add <| ((hL s.1).sub (measurable_const.mul
      (measurable_pi_apply s.1))).comp (e.symm.measurable.comp (measurable_fst.prodMk
      measurable_const))
  have hskew := (MeasurePreserving.id (μPi {s : I // pred s})).skew_product hg₂
    (ae_of_all _ fun u ↦ (measurePreserving_pi _ _ fun s : {s : I // ¬ pred s} ↦
      ⟨measurable_torusMod2Pi.comp (by fun_prop : Measurable fun t : ℝ ↦
        ε s.1 * t + (L (e.symm (u, 0)) s.1 - ε s.1 * (e.symm (u, 0) s.1))),
      map_sign_add_μIoc (hε s.1) _⟩).map_eq)
  rw [show (fun y s ↦ if pred s then y s else torusMod2Pi (L y s)) =
      e.symm ∘ (fun q ↦ (q.1, g₂ q.1 q.2)) ∘ e from funext fun y ↦ funext fun s ↦ by
    change (if pred s then y s else torusMod2Pi (L y s)) =
      e.symm (fun q : {s : I // pred s} ↦ y q.1, g₂ _ _) s
    rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]; by_cases hp : pred s
    · simp [hp]
    · simp only [hp, ↓reduceIte, ↓reduceDIte, g₂, e, MeasurableEquiv.piEquivPiSubtypeProd_apply]
      have hd := hdep s y (e.symm (fun q : {s : I // pred s} ↦ y q.1, 0)) hp fun q hqp ↦ by
        rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]; simp [hqp]
      dsimp only [e] at hd; congr 1; linarith]
  exact (he.symm.comp hskew).comp he
private lemma cont_piv {m k₁ k₂ : ℕ} {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} (hm : 1 ≤ m)
    (hA : IsBinaryPartitionMatrix A) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ) (i : Fin m) :
    Continuous (pivotLinearArg hm hA B i) := by
  have hca (d : Fin (k₂ + 1)) : Continuous fun x : Fin k₂ → ℝ ↦ zeroSumAugment x d :=
    Fin.lastCases (motive := fun d ↦ Continuous fun x : Fin k₂ → ℝ ↦ zeroSumAugment x d)
      (by simp only [zeroSumAugment_last]; fun_prop)
      (fun s ↦ by simp only [zeroSumAugment_castSucc]; fun_prop) d
  rw [show pivotLinearArg hm hA B i = fun z ↦ (∑ d, (B i d : ℝ) * zeroSumAugment
    (fun s ↦ z (Fin.natAdd (k₁ + 1 - m) s)) d) - ∑ r, (A i ((freeColIso hm hA r).1).castSucc :
      ℝ) * z (Fin.castAdd k₂ r) from rfl]; fun_prop
theorem measurable_constrainedTheta {m k₁ k₂ : ℕ} {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ}
    (hm : 1 ≤ m) (hA : IsBinaryPartitionMatrix A) (B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ) :
    Measurable (constrainedTheta hm hA B) := Measurable.of_eval fun j ↦ by
  dsimp [constrainedTheta]; split_ifs <;>
    [exact measurable_torusMod2Pi.comp (measurable_pi_apply _);
     exact measurable_torusMod2Pi.comp (cont_piv hm hA B _).measurable]

section ConstrainedMeasure
variable {m k₁ k₂ : ℕ} {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
/-- Exact pushforward of Lebesgue measure on `(-π, π]^{k₁ + 1 - m + k₂}` under
`constrainedTheta`. -/
theorem map_constrainedTheta_restrict_Ioc (hm : 1 ≤ m) (hA : IsBinaryPartitionMatrix A)
    (hB : IsBinaryPartitionMatrix B) :
    Measure.map (constrainedTheta hm hA B)
      ((Measure.pi fun _ : Fin (k₁ + 1 - m + k₂) ↦ (volume : Measure ℝ)).restrict
        (Set.pi Set.univ fun _ ↦ Ioc (-Real.pi) Real.pi)) =
      ENNReal.ofReal ((2 * Real.pi) ^ (k₂ + 1 - m)) •
        ((Measure.pi fun _ : Fin k₁ ↦ (volume : Measure ℝ)).restrict
          (Set.pi Set.univ fun _ ↦ Ioc (-Real.pi) Real.pi)) := by
  classical
  rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  let d := k₁ + 1 - m; let rA (j : Fin k₁) := colOwner hA j.castSucc
  have hi_of {j : Fin k₁} (hj : j ∉ freeCols hA) : rA j ≠ lastRow hA :=
    fun h ↦ hj <| mem_sdiff.mpr ⟨mem_univ j, fun hp ↦ ((mem_pivotCols_iff hA).mp hp).1 h⟩
  have hpiv_of {j : Fin k₁} (hj : j ∉ freeCols hA) : rowPivot hA (rA j) (hi_of hj) = j :=
    ((mem_pivotCols_iff hA).mp (by_contra fun hn ↦ hj (mem_sdiff.mpr ⟨mem_univ j, hn⟩))).2
  let bRow : {i : Fin m // i ≠ lastRow hA} ↪ {r : Fin m // r ≠ lastRow hB} :=
    ⟨fun p ↦ if hb : p.1 = lastRow hB then ⟨lastRow hA, hb ▸ p.2.symm⟩ else ⟨p.1, hb⟩,
     fun p₁ p₂ h ↦ Subtype.ext <| by
      dsimp only at h; by_cases hb₁ : p₁.1 = lastRow hB <;> by_cases hb₂ : p₂.1 = lastRow hB <;>
        simp only [hb₁, hb₂, ↓reduceDIte, Subtype.mk.injEq] at h <;>
        [exact hb₁.trans hb₂.symm; exact absurd h.symm p₂.2; exact absurd h p₁.2; exact h]⟩
  have bRow_ne {p : {i : Fin m // i ≠ lastRow hA}} (hp : p.1 ≠ lastRow hB) :
      (bRow p).1 = p.1 := by simp [bRow, hp]
  let bCol (j : Fin k₁) (hj : j ∉ freeCols hA) : Fin k₂ :=
    rowPivot hB (bRow ⟨rA j, hi_of hj⟩).1 (bRow ⟨rA j, hi_of hj⟩).2
  let embFun (j : Fin k₁) : Fin (d + k₂) :=
    if hj : j ∈ freeCols hA then Fin.castAdd k₂ ((freeColIso hm hA).symm ⟨j, hj⟩)
    else Fin.natAdd d (bCol j hj)
  let emb : Fin k₁ ↪ Fin (d + k₂) := ⟨embFun, fun j₁ j₂ h ↦ by
    dsimp only [embFun] at h; by_cases hj₁ : j₁ ∈ freeCols hA <;>
      by_cases hj₂ : j₂ ∈ freeCols hA <;> simp only [hj₁, hj₂, ↓reduceDIte] at h
    · exact congrArg Subtype.val ((freeColIso hm hA).symm.injective (Fin.castAdd_injective _ _ h))
    · exact absurd (congrArg Fin.val h) (by simp; omega)
    · exact absurd (congrArg Fin.val h) (by simp; omega)
    · have hp := bRow.injective (rowPivot_injective hB (Fin.natAdd_injective _ _ h))
      exact (hpiv_of hj₁).symm.trans ((congrArg
        (fun p : {i // i ≠ lastRow hA} ↦ rowPivot hA p.1 p.2) hp).trans (hpiv_of hj₂))⟩
  let LI (z : Fin (d + k₂) → ℝ) (idx : Fin (d + k₂)) : ℝ :=
    if hs : ∃ j, emb j = idx then
      if hj : hs.choose ∈ freeCols hA then z idx else pivotLinearArg hm hA B (rA hs.choose) z
    else z idx
  have hLI (idx : Fin (d + k₂)) : Measurable fun z ↦ LI z idx := by
    by_cases hs : ∃ j, emb j = idx <;> simp only [LI, hs, ↓reduceDIte]
    · split_ifs; exacts [measurable_pi_apply idx, (cont_piv hm hA B _).measurable]
    · exact measurable_pi_apply idx
  have hLI_piv {j : Fin k₁} (hj : j ∉ freeCols hA) (z : Fin (d + k₂) → ℝ) :
      LI z (emb j) = pivotLinearArg hm hA B (rA j) z := by
    have hs : ∃ q, emb q = emb j := ⟨j, rfl⟩
    simp only [LI, hs, ↓reduceDIte, emb.injective hs.choose_spec, hj, ↓reduceDIte]
  have hrow_eq {y₁ y₂ : Fin (d + k₂) → ℝ} (hfree : ∀ r : Fin d, y₁ (Fin.castAdd k₂ r) =
      y₂ (Fin.castAdd k₂ r)) (j : Fin k₁) (c : ℝ)
      (hBdiff : (∑ k, (B (rA j) k : ℝ) * zeroSumAugment (fun s ↦ y₁ (Fin.natAdd d s)) k) -
        (∑ k, (B (rA j) k : ℝ) * zeroSumAugment (fun s ↦ y₂ (Fin.natAdd d s)) k) =
          c * (y₁ (emb j) - y₂ (emb j))) :
      pivotLinearArg hm hA B (rA j) y₁ - pivotLinearArg hm hA B (rA j) y₂ =
        c * (y₁ (emb j) - y₂ (emb j)) := by dsimp only [pivotLinearArg]; simp only [hfree]; linarith
  have hemp_cast {j : Fin k₁} {r : Fin d} (hj : j ∉ freeCols hA) : emb j ≠ Fin.castAdd k₂ r := by
    intro h; change embFun j = _ at h; simp only [embFun, hj, ↓reduceDIte] at h
    exact absurd (congrArg Fin.val h) (by simp; omega)
  have hemp_nat {j : Fin k₁} (hj : j ∉ freeCols hA) : emb j = Fin.natAdd d (bCol j hj) := by
    change embFun j = _; simp [embFun, hj]
  have hbcol_of {j : Fin k₁} (hj : j ∉ freeCols hA) {s : Fin k₂}
      (he : emb j = Fin.natAdd d s) : bCol j hj = s :=
    Fin.natAdd_injective _ _ ((hemp_nat hj).symm.trans he)
  let εI (idx : Fin (d + k₂)) : ℝ := if hs : ∃ j, emb j = idx then
    if rA hs.choose = lastRow hB then -1 else 1 else 1
  have hεI (idx : Fin (d + k₂)) : εI idx = 1 ∨ εI idx = -1 := by
    dsimp only [εI]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl; exact Or.inl rfl]
  let pred1 (idx : Fin (d + k₂)) : Prop :=
    ¬ ∃ j, ∃ hj : j ∉ freeCols hA, rA j ≠ lastRow hB ∧ emb j = idx
  let pred2 (idx : Fin (d + k₂)) : Prop :=
    ¬ ∃ j, ∃ hj : j ∉ freeCols hA, rA j = lastRow hB ∧ emb j = idx
  have hmp1 : MeasurePreserving (fun y idx ↦ if pred1 idx then y idx else torusMod2Pi (LI y idx))
      (μPi _) (μPi _) := mp_layer pred1 (fun _ ↦ Or.inl rfl) hLI fun idx y₁ y₂ hp hy ↦ by
    obtain ⟨j, hj, hb, hej⟩ :
        ∃ j, ∃ hj : j ∉ freeCols hA, rA j ≠ lastRow hB ∧ emb j = idx := by_contra fun h ↦ hp h
    rw [← hej, hLI_piv hj, hLI_piv hj]
    refine hrow_eq (fun r ↦ hy _ fun ⟨q, hqf, _, hq⟩ ↦ hemp_cast hqf hq) j 1 ?_
    rw [← sum_sub_distrib]; simp_rw [← mul_sub]; rw [Fin.sum_univ_castSucc]
    rw [show B (rA j) (Fin.last k₂) = 0 from apply_eq_zero_of_ne_colOwner hB hb,
      Nat.cast_zero, zero_mul, add_zero]; simp_rw [zeroSumAugment_castSucc]
    rw [sum_eq_single (bCol j hj) (fun s _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
    · have hB1 : B (rA j) (bCol j hj).castSucc = 1 := by
        have hrb := bRow_ne (p := ⟨rA j, hi_of hj⟩) hb
        dsimp only at hrb; rw [← hrb]; exact apply_rowPivot_eq_one hB _ _
      rw [hB1, Nat.cast_one, one_mul, hemp_nat hj, one_mul]
    · by_cases hs' : pred1 (Fin.natAdd d s); · rw [hy _ hs', sub_self, mul_zero]
      obtain ⟨j', hj'f, hb', hj'⟩ : ∃ j', ∃ hj'f : j' ∉ freeCols hA, rA j' ≠ lastRow hB ∧
        emb j' = Fin.natAdd d s := by_contra fun h ↦ hs' h
      have hbc := hbcol_of hj'f hj'
      have hne_i : rA j ≠ colOwner hB s.castSucc := by
        rw [← hbc]; dsimp only [bCol]
        rw [colOwner_rowPivot, bRow_ne (p := ⟨rA j', hi_of hj'f⟩) hb']
        intro hEq; exact hne (hbc ▸ congrArg (fun p : {r // r ≠ lastRow hB} ↦
          rowPivot hB p.1 p.2) (Subtype.ext ((bRow_ne (p := ⟨rA j', hi_of hj'f⟩) hb').trans
            (hEq.symm.trans (bRow_ne (p := ⟨rA j, hi_of hj⟩) hb).symm))))
      rw [apply_eq_zero_of_ne_colOwner hB hne_i, Nat.cast_zero, zero_mul]
  let S₁ := fun y idx ↦ if pred1 idx then y idx else torusMod2Pi (LI y idx)
  let S₂ := fun y idx ↦ if pred2 idx then y idx else torusMod2Pi (LI y idx)
  have hmp2 : MeasurePreserving S₂ (μPi _) (μPi _) :=
      mp_layer pred2 hεI hLI fun idx y₁ y₂ hp hy ↦ by
    obtain ⟨j, hj, hb, hej⟩ :
        ∃ j, ∃ hj : j ∉ freeCols hA, rA j = lastRow hB ∧ emb j = idx := by_contra fun h ↦ hp h
    have hε : εI (emb j) = -1 := by
      have hs : ∃ q, emb q = emb j := ⟨j, rfl⟩
      simp only [εI, hs, ↓reduceDIte, emb.injective hs.choose_spec, hb, ↓reduceIte]
    rw [← hej, hLI_piv hj, hLI_piv hj, hε]
    refine hrow_eq (fun r ↦ hy _ fun ⟨q, hqf, _, hq⟩ ↦ hemp_cast hqf hq) j (-1) ?_
    have hw_eq {s : Fin k₂} (hs_ne : s ≠ bCol j hj) :
        y₁ (Fin.natAdd d s) = y₂ (Fin.natAdd d s) := hy _ fun ⟨j', hj'f, hb', hj'⟩ ↦
      hs_ne ((hbcol_of hj'f hj').symm.trans (congrArg (fun p : {r : Fin m // r ≠ lastRow hB} ↦
        rowPivot hB p.1 p.2) (Subtype.ext (by simp [bRow, hb, hb']))))
    rw [← sum_sub_distrib]; simp_rw [← mul_sub, Fin.sum_univ_castSucc]
    have h0 : ∑ s : Fin k₂, (B (rA j) s.castSucc : ℝ) * (zeroSumAugment (fun t ↦
        y₁ (Fin.natAdd d t)) s.castSucc - zeroSumAugment (fun t ↦ y₂ (Fin.natAdd d t)) s.castSucc)
        = 0 := sum_eq_zero fun s _ ↦ by
      simp only [zeroSumAugment_castSucc]; by_cases hss : s = bCol j hj
      · subst hss
        have hco : colOwner hB (bCol j hj).castSucc = lastRow hA := by
          dsimp only [bCol]; rw [colOwner_rowPivot]; simp [bRow, hb]
        rw [apply_eq_zero_of_ne_colOwner hB (hco ▸ hi_of hj), Nat.cast_zero, zero_mul]
      · rw [hw_eq hss, sub_self, mul_zero]
    rw [h0, zero_add, hb, show B (lastRow hB) (Fin.last k₂) = 1 from
      apply_colOwner_eq_one hB (Fin.last k₂), Nat.cast_one, one_mul,
      zeroSumAugment_last, zeroSumAugment_last, neg_sub_neg, ← sum_sub_distrib,
      sum_eq_single (bCol j hj) (fun s _ hss ↦ by rw [hw_eq hss, sub_self])
        (fun h ↦ absurd (Finset.mem_univ _) h), hemp_nat hj]; ring
  have hG : MeasurePreserving (fun z idx ↦ torusMod2Pi (LI z idx)) (μPi _) (μPi _) := by
    have hcomp : (fun z idx ↦ torusMod2Pi (LI z idx)) =
        (fun y idx ↦ torusMod2Pi (y idx)) ∘ S₁ ∘ S₂ := funext fun z ↦ funext fun idx ↦ by
      dsimp only [Function.comp_apply]
      by_cases hp2 : pred2 idx <;> by_cases hp1 : pred1 idx
      · have hno : ¬ ∃ j, ∃ hj : j ∉ freeCols hA, emb j = idx := fun ⟨j, hj, he⟩ ↦
          if hb : rA j = lastRow hB then hp2 ⟨j, hj, hb, he⟩ else hp1 ⟨j, hj, hb, he⟩
        have hli_eq : LI z idx = z idx := by
          by_cases hs : ∃ q, emb q = idx
          · have hq : hs.choose ∈ freeCols hA := by_contra fun hnf ↦
              hno ⟨hs.choose, hnf, hs.choose_spec⟩
            simp [LI, hs, hq]
          · simp [LI, hs]
        rw [show S₁ (S₂ z) idx = S₂ z idx by simp [S₁, hp1],
          show S₂ z idx = z idx by simp [S₂, hp2], hli_eq]
      · obtain ⟨j, hj, hb, hej⟩ : ∃ j, ∃ hj : j ∉ freeCols hA, rA j ≠ lastRow hB ∧ emb j = idx :=
          by_contra fun h ↦ hp1 h
        have hli : LI (S₂ z) idx = LI z idx := by
          rw [← hej, hLI_piv hj, hLI_piv hj]
          have hfr (r : Fin d) : S₂ z (Fin.castAdd k₂ r) = z (Fin.castAdd k₂ r) := by
            simp only [S₂, ite_eq_left_iff]; intro hnp; exfalso; apply hnp
            rintro ⟨q, hqf, _, hq⟩; exact hemp_cast hqf hq
          have haug : ∀ c, (B (rA j) c : ℝ) * zeroSumAugment (fun s ↦ S₂ z (Fin.natAdd d s)) c =
              (B (rA j) c : ℝ) * zeroSumAugment (fun s ↦ z (Fin.natAdd d s)) c := fun c ↦ by
            cases c using Fin.lastCases with
            | last => rw [apply_eq_zero_of_ne_colOwner hB hb, Nat.cast_zero, zero_mul, zero_mul]
            | cast s =>
              simp only [zeroSumAugment_castSucc]
              by_cases hps : pred2 (Fin.natAdd d s)
              · rw [show S₂ z (Fin.natAdd d s) = z (Fin.natAdd d s) by simp [S₂, hps]]
              · obtain ⟨j', hj'f, hb', hj'⟩ : ∃ j', ∃ hj'f : j' ∉ freeCols hA, rA j' = lastRow hB
                    ∧ emb j' = Fin.natAdd d s := by_contra fun h ↦ hps h
                have hco : colOwner hB s.castSucc = lastRow hA := by
                  rw [← hbcol_of hj'f hj']; dsimp only [bCol]
                  rw [colOwner_rowPivot]; simp [bRow, hb']
                rw [apply_eq_zero_of_ne_colOwner hB (hco ▸ hi_of hj), Nat.cast_zero, zero_mul,
                  zero_mul]
          dsimp only [pivotLinearArg]; congr 1
          · exact sum_congr rfl fun c _ ↦ haug c
          · exact sum_congr rfl fun r _ ↦ by rw [hfr]
        rw [show S₁ (S₂ z) idx = torusMod2Pi (LI (S₂ z) idx) by simp [S₁, hp1], hli,
          torusMod2Pi_eq_self.mpr (torusMod2Pi_mem_Ioc _)]
      · rw [show S₁ (S₂ z) idx = S₂ z idx by simp [S₁, hp1],
          show S₂ z idx = torusMod2Pi (LI z idx) by simp [S₂, hp2],
          torusMod2Pi_eq_self.mpr (torusMod2Pi_mem_Ioc _)]
      · exfalso
        obtain ⟨j₁, hj₁, hb₁, h₁⟩ : ∃ j, ∃ hj : j ∉ freeCols hA, rA j ≠ lastRow hB ∧ emb j = idx :=
          by_contra fun h ↦ hp1 h
        obtain ⟨j₂, hj₂, hb₂, h₂⟩ : ∃ j, ∃ hj : j ∉ freeCols hA, rA j = lastRow hB ∧ emb j = idx :=
          by_contra fun h ↦ hp2 h
        obtain rfl := emb.injective (h₁.trans h₂.symm); exact hb₁ hb₂
    rw [hcomp]; exact ((mp_torusPi _).comp hmp1).comp hmp2
  have hcard : Fintype.card (Fin (d + k₂)) - Fintype.card (Fin k₁) = k₂ + 1 - m := by
    have := le_of_isBinaryPartitionMatrix hA; have := le_of_isBinaryPartitionMatrix hB
    simp [d]; omega
  rw [show constrainedTheta hm hA B =
      (fun w idx ↦ w (emb idx)) ∘ (fun z idx ↦ torusMod2Pi (LI z idx)) from funext fun z ↦
    funext fun j ↦ by
      have hs : ∃ q, emb q = emb j := ⟨j, rfl⟩
      simp only [Function.comp_apply, LI, hs, ↓reduceDIte, emb.injective hs.choose_spec,
        constrainedTheta, rA]; split_ifs with hj
      · have he : emb j = Fin.castAdd k₂ ((freeColIso hm hA).symm ⟨j, hj⟩) := by
          change embFun j = _; simp [embFun, hj]
        rw [he]
      · rfl,
    ← Measure.map_map (Measurable.of_eval fun j ↦ measurable_pi_apply _) hG.measurable,
    hG.map_eq, map_pi_emb, hcard]

private lemma null_preimage {d k : ℕ} {f : (Fin d → ℝ) → (Fin k → ℝ)} (hf : Measurable f)
    {c : ℝ≥0∞} (hmap : Measure.map f ((volPi d).restrict (Set.pi Set.univ fun _ ↦
      Ioc (-Real.pi) Real.pi)) = c • (volPi k).restrict (Set.pi Set.univ fun _ ↦
      Ioc (-Real.pi) Real.pi)) {N : Set (Fin k → ℝ)} (hN : volPi k N = 0) :
    volPi d ((Set.pi Set.univ fun _ ↦ Icc (-Real.pi) Real.pi) ∩ f ⁻¹' N) = 0 := by
  obtain ⟨M, hNM, hM_m, hM_z⟩ := exists_measurable_superset_of_null hN
  refine measure_mono_null (Set.inter_subset_inter_right _ (Set.preimage_mono hNM)) ?_
  rw [measure_congr (ae_eq_set_inter Measure.pi_Ioc_ae_eq_pi_Icc.symm (by rfl)),
    Set.inter_comm, ← Measure.restrict_apply (hf hM_m), ← Measure.map_apply hf hM_m, hmap,
    smul_apply, smul_eq_mul, show ((volPi k).restrict (Set.pi Set.univ fun _ ↦
      Ioc (-Real.pi) Real.pi)) M = 0 from nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _
      M).trans (le_of_eq hM_z)), mul_zero]

/-- Any Lebesgue-null subset of `[-π, π]^{k₁}` pulls back under `constrainedTheta hm hA B` to a
Lebesgue-null subset of `[-π, π]^{k₁ + 1 - m + k₂}`. -/
theorem measure_preimage_constrainedTheta_eq_zero (hm : 1 ≤ m) (hA : IsBinaryPartitionMatrix A)
    (hB : IsBinaryPartitionMatrix B) {N : Set (Fin k₁ → ℝ)}
    (hN : (Measure.pi fun _ : Fin k₁ ↦ (volume : Measure ℝ)) N = 0) :
    (Measure.pi fun _ : Fin (k₁ + 1 - m + k₂) ↦ (volume : Measure ℝ))
      (Set.pi Set.univ (fun _ ↦ Icc (-Real.pi) Real.pi) ∩ constrainedTheta hm hA B ⁻¹' N) = 0 :=
  null_preimage (measurable_constrainedTheta hm hA B)
    (map_constrainedTheta_restrict_Ioc hm hA hB) hN

private lemma contAt_mod_ne_pi {x : ℝ} (hx : torusMod2Pi x ≠ Real.pi) :
    ContinuousAt torusMod2Pi x := by
  refine continuousAt_toIocMod Real.two_pi_pos (-Real.pi) fun hmod ↦ hx ?_
  rcases AddCommGroup.modEq_iff_zsmul'.mp hmod with ⟨m, hm⟩
  have hpi : torusMod2Pi (-Real.pi) = Real.pi := by
    rw [show (-Real.pi : ℝ) = Real.pi + 2 * Real.pi * ((-1 : ℤ) : ℝ) by push_cast; ring,
      torusMod2Pi_add_two_pi_int, torusMod2Pi_eq_self.mpr ⟨by linarith [Real.pi_pos], le_rfl⟩]
  rw [show x = -Real.pi + 2 * Real.pi * ((-m : ℤ) : ℝ) by
      rw [zsmul_eq_mul] at hm; push_cast; linarith, torusMod2Pi_add_two_pi_int, hpi]
private lemma ae_pullback {d k : ℕ} {f : (Fin d → ℝ) → (Fin k → ℝ)} (hf : Measurable f)
    {c : ℝ≥0∞} (hmap : Measure.map f ((volPi d).restrict (Set.pi Set.univ fun _ ↦
      Ioc (-Real.pi) Real.pi)) = c • (volPi k).restrict (Set.pi Set.univ fun _ ↦
      Ioc (-Real.pi) Real.pi)) (hf_mem : ∀ z, f z ∈ Set.pi Set.univ fun _ ↦
      Icc (-Real.pi) Real.pi) {G : (Fin k → ℝ) → ℂ}
    (hG : ∀ᵐ x ∂(volPi k).restrict (Set.pi Set.univ fun _ ↦ Icc (-Real.pi) Real.pi),
      ContinuousAt G x) :
    ∀ᵐ z ∂(volPi d).restrict (Set.pi Set.univ fun _ ↦ Icc (-Real.pi) Real.pi),
      (∀ j, f z j ≠ Real.pi) ∧ ContinuousAt G (f z) := by
  have hbm (n : ℕ) : MeasurableSet (Set.pi Set.univ fun _ : Fin n ↦ Icc (-Real.pi) Real.pi) :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Icc
  have hπ : volPi k (⋃ j : Fin k, {x : Fin k → ℝ | x j = Real.pi}) = 0 :=
    measure_iUnion_null fun j ↦ by
      let sπ : Fin k → Set ℝ := fun i ↦ if i = j then {Real.pi} else Set.univ
      rw [show {x : Fin k → ℝ | x j = Real.pi} = Set.pi Set.univ sπ by ext x; simp [sπ, Set.mem_pi],
        volPi, Measure.pi_pi,
        ← mul_prod_erase Finset.univ (fun i ↦ (volume : Measure ℝ) (sπ i)) (mem_univ j)]
      simp [sπ]
  rw [ae_restrict_iff' (hbm d)]
  have hG0 : volPi k ((Set.pi Set.univ fun _ ↦ Icc (-Real.pi) Real.pi) ∩
      {x | ¬ ContinuousAt G x}) = 0 := by
    rw [Set.inter_comm, ← Measure.restrict_apply' (hbm k)]; exact ae_iff.mp hG
  filter_upwards [compl_mem_ae_iff.mpr (null_preimage hf hmap hπ),
    compl_mem_ae_iff.mpr (null_preimage hf hmap hG0)] with z hz₁ hz₂ hzd
  exact ⟨fun j hEq ↦ hz₁ ⟨hzd, Set.mem_iUnion.mpr ⟨j, hEq⟩⟩,
    by_contra fun hnc ↦ hz₂ ⟨hzd, hf_mem z, hnc⟩⟩

/-- Constrained torus Riemann-sum convergence over congruent grid pairs. -/
theorem tendsto_constrainedGrid_riemannSum (hm : 1 ≤ m) (hA : IsBinaryPartitionMatrix A)
    (hB : IsBinaryPartitionMatrix B) (F : (Fin k₁ → ℝ) → (Fin k₂ → ℝ) → ℂ)
    (G₁ : (Fin k₁ → ℝ) → ℂ) (G₂ : (Fin k₂ → ℝ) → ℂ) {BF B₁ B₂ : ℝ}
    (hF_bdd : ∀ θ ω, (∀ j, θ j ∈ Icc (-Real.pi) Real.pi) →
      (∀ s, ω s ∈ Icc (-Real.pi) Real.pi) → ‖F θ ω‖ ≤ BF)
    (hG₁_bdd : ∀ θ, (∀ j, θ j ∈ Icc (-Real.pi) Real.pi) → ‖G₁ θ‖ ≤ B₁)
    (hG₂_bdd : ∀ ω, (∀ s, ω s ∈ Icc (-Real.pi) Real.pi) → ‖G₂ ω‖ ≤ B₂)
    (hF_cont : Continuous (fun p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ) ↦ F p.1 p.2))
    (hG₁_ae : ∀ᵐ θ ∂((Measure.pi fun _ : Fin k₁ ↦ (volume : Measure ℝ)).restrict
      (Set.pi Set.univ fun _ : Fin k₁ ↦ Icc (-Real.pi) Real.pi)), ContinuousAt G₁ θ)
    (hG₂_ae : ∀ᵐ ω ∂((Measure.pi fun _ : Fin k₂ ↦ (volume : Measure ℝ)).restrict
      (Set.pi Set.univ fun _ : Fin k₂ ↦ Icc (-Real.pi) Real.pi)), ContinuousAt G₂ ω) :
    Tendsto (fun T : ℕ ↦ ((2 * Real.pi / (T : ℝ)) ^ (k₁ + 1 - m + k₂) : ℂ) *
        ∑ p ∈ ((Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
            (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T)).filter
            (fun p ↦ IsModRowCongruent A B p.1 p.2), F p.1 p.2 * G₁ p.1 * G₂ p.2)
      atTop
      (𝓝 (∫ z in Set.pi Set.univ (fun _ : Fin (k₁ + 1 - m + k₂) ↦ Icc (-Real.pi) Real.pi),
        F (constrainedTheta hm hA B z) (constrainedOmega z) *
          G₁ (constrainedTheta hm hA B z) * G₂ (constrainedOmega z)
        ∂(Measure.pi fun _ : Fin (k₁ + 1 - m + k₂) ↦ (volume : Measure ℝ)))) := by
  let d := k₁ + 1 - m + k₂
  let Ψ : (Fin d → ℝ) → ℂ := fun z ↦ F (constrainedTheta hm hA B z) (constrainedOmega z) *
    G₁ (constrainedTheta hm hA B z) * G₂ (constrainedOmega z)
  have hω_map : Measure.map (constrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂)) ((volPi d).restrict
      (Set.pi Set.univ fun _ ↦ Ioc (-Real.pi) Real.pi)) = ENNReal.ofReal ((2 * Real.pi) ^
      (k₁ + 1 - m)) • (volPi k₂).restrict (Set.pi Set.univ fun _ ↦ Ioc (-Real.pi) Real.pi) := by
    rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi,
      show (constrainedOmega (m := m) (k₁ := k₁) (k₂ := k₂)) = (fun w s ↦ w (Fin.natAdd
        (k₁ + 1 - m) s)) ∘ (fun z i ↦ torusMod2Pi (z i)) from rfl, ← Measure.map_map
        (Measurable.of_eval fun s ↦ measurable_pi_apply _) (mp_torusPi _).measurable]
    simpa [μPi, μIoc] using congrArg (Measure.map _) (mp_torusPi _).map_eq |>.trans
      (map_pi_emb ⟨Fin.natAdd (k₁ + 1 - m), Fin.natAdd_injective _ _⟩)
  refine (tendsto_angularFourierGrid_riemannSum d Ψ (B := BF * B₁ * B₂) (fun z _ ↦ ?_) ?_).congr'
    ((eventually_ge_atTop 1).mono fun T hT ↦ congrArg _ <|
      (sum_constrainedGrid_eq_sum_angularFourierGrid hT hm hA hB
        (fun θ ω ↦ F θ ω * G₁ θ * G₂ ω)).symm)
  · have hθ_Icc (j) := Ioc_subset_Icc_self (constrainedTheta_mem_Ioc hm hA B z j)
    have hω_Icc (s) := Ioc_subset_Icc_self (constrainedOmega_mem_Ioc z s)
    have hBF : 0 ≤ BF := (norm_nonneg _).trans (hF_bdd _ _ hθ_Icc hω_Icc)
    have hB₁ : 0 ≤ B₁ := (norm_nonneg _).trans (hG₁_bdd _ hθ_Icc)
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans (mul_le_mul (mul_le_mul (hF_bdd _ _ hθ_Icc hω_Icc)
      (hG₁_bdd _ hθ_Icc) (norm_nonneg _) hBF) (hG₂_bdd _ hω_Icc) (norm_nonneg _)
      (mul_nonneg hBF hB₁))
  · filter_upwards [ae_pullback (measurable_constrainedTheta hm hA B)
        (map_constrainedTheta_restrict_Ioc hm hA hB)
        (fun z j _ ↦ Ioc_subset_Icc_self (constrainedTheta_mem_Ioc hm hA B z j)) hG₁_ae,
      ae_pullback (Measurable.of_eval fun _ ↦ measurable_torusMod2Pi.comp (measurable_pi_apply _))
        hω_map (fun z s _ ↦ Ioc_subset_Icc_self (constrainedOmega_mem_Ioc z s)) hG₂_ae]
      with z ⟨hθ_ne, hG₁_c⟩ ⟨hω_ne, hG₂_c⟩
    have hθ_c : ContinuousAt (constrainedTheta hm hA B) z := continuousAt_pi.mpr fun j ↦ by
      have hne := hθ_ne j; dsimp only [constrainedTheta] at hne ⊢
      by_cases hj : j ∈ freeCols hA <;> simp only [hj, ↓reduceDIte] at hne ⊢
      · exact ContinuousAt.comp (contAt_mod_ne_pi hne) (continuous_apply _).continuousAt
      · exact ContinuousAt.comp (contAt_mod_ne_pi hne) (cont_piv hm hA B _).continuousAt
    have hω_c : ContinuousAt constrainedOmega z := continuousAt_pi.mpr fun s ↦
      ContinuousAt.comp (contAt_mod_ne_pi (hω_ne s)) (continuous_apply _).continuousAt
    exact ((hF_cont.continuousAt.comp (hθ_c.prodMk hω_c)).mul (hG₁_c.comp hθ_c)).mul
      (hG₂_c.comp hω_c)
end ConstrainedMeasure
end ConstrainedTorusGrid
end Papers.arxiv_2410_15187
