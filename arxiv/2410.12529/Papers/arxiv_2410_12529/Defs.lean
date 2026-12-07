module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Eashan Iyer, Kasra
   Mossayebi, Gregor Sanfey, "Hodge Theory for Entanglement Cohomology", arXiv:2410.12529 (v4),
   https://arxiv.org/abs/2410.12529v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2410_12529.Basic

/-!
# Shuffled Wedge-Tensor Product $\wotimes$, Coboundary Operators, and the Entanglement Complex

This module formalizes Section 2.2 (and Equations (30)–(31) of Section 2.1) of *Hodge Theory for
Entanglement Cohomology* (`arXiv:2410.12529v4`) under standard Lean axioms, re-exporting
`Papers.arxiv_2410_12529.Basic`:

1. **Shuffled wedge-tensor product $\wotimes$**:
   shuffle inversion counts `shuffleInvCount` and permutation signs `shuffleSign`, the shuffled
   wedge-tensor product `wedgeTensor`, graded anticommutativity `wedgeTensor_comm`, associativity
   `wedgeTensor_assoc`, and compatibility with identity-operator subsystem lifts
   `wedgeTensor_one_left_of_union_eq_of_disjoint`,
   `wedgeTensor_one_right_of_union_eq_of_disjoint`, and `wedgeTensor_singleton_erase_one_left`.
2. **Entanglement coboundary differential $d^k$, nilpotency $d \circ d = 0$, and cohomology
   $H^k(\rho)$**:
   the degree-$0$ coboundary `coboundaryZero`, degree-$m$ coboundary `coboundary`, unified
   coboundary differential `entanglementDiff`, explicit bipartite and tripartite component
   formulas `entanglementDiff_one_pair` and `entanglementDiff_two_triple`, nilpotency
   $d^{k+1} \circ d^k = 0$ (`entanglementDiff_comp_entanglementDiff`), closed and exact form
   submodules `ClosedFormSubmodule` and `ExactFormSubmodule`, and entanglement cohomology modules
   `EntanglementCohomology`.

## Main declarations

- `Papers.arxiv-2410.12529.shuffleInvCount`, `Papers.arxiv-2410.12529.shuffleSign`
- `Papers.arxiv-2410.12529.wedgeTensor`, `Papers.arxiv-2410.12529.wedgeTensor_comm`,
  `Papers.arxiv-2410.12529.wedgeTensor_assoc`
- `Papers.arxiv-2410.12529.coboundaryZero`, `card_erase_of_mem_of_card_eq`,
  `Papers.arxiv-2410.12529.coboundary`, `Papers.arxiv-2410.12529.entanglementDiff`
- `Papers.arxiv-2410.12529.entanglementDiff_one_pair`,
  `Papers.arxiv-2410.12529.entanglementDiff_two_triple`,
  `Papers.arxiv-2410.12529.entanglementDiff_comp_entanglementDiff`
- `Papers.arxiv-2410.12529.ClosedFormSubmodule`, `Papers.arxiv-2410.12529.ExactFormSubmodule`,
  `Papers.arxiv-2410.12529.exact_le_closed`, `Papers.arxiv-2410.12529.EntanglementCohomology`

## Source correspondence

Corresponds to `pra_v2.tex`:
- Section 2.1:
  - Equations (30)–(31):
    `ClosedFormSubmodule`, `ExactFormSubmodule`, `exact_le_closed`, `EntanglementCohomology`.
- Section 2.2 (Entanglement Complex):
  - Equations (34)–(35): `coboundaryZero`,
    `entanglementDiff_one_pair`.
  - Equation (39): `entanglementDiff_comp_entanglementDiff`.
  - Equations (41) and (49):
    `entanglementDiff_one_pair`, `entanglementDiff_two_triple`.
  - Equations (46)–(47):
    `shuffleInvCount`, `shuffleSign`, `wedgeTensor`, `wedgeTensor_comm`, `wedgeTensor_assoc`.
  - Equation (53): `coboundary`, `entanglementDiff`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2410_12529

/-! ### 5. Shuffled Wedge-Tensor Product $\wotimes$ and the Entanglement Cochain Complex -/
section WedgeTensorAndComplex
variable {n : ℕ}
/-- Number of shuffle inversions $|\{(i, j) \in I \times J \mid j < i\}|$ required to sort the
concatenation of the ordered elements of $I$ and $J$ into increasing order. -/
def shuffleInvCount (I J : Finset (Fin n)) : ℕ :=
  ((I ×ˢ J).filter (fun p : Fin n × Fin n ↦ p.2 < p.1)).card
theorem shuffleInvCount_def (I J : Finset (Fin n)) : shuffleInvCount I J = ((I ×ˢ J).filter (fun p :
    Fin n × Fin n ↦ p.2 < p.1)).card := by rfl
/-- The shuffle permutation sign $(-1)^{\sigma} = (-1)^{\mathrm{shuffleInvCount}\,I\,J} \in
\mathbb{Z}$. -/
def shuffleSign (I J : Finset (Fin n)) : ℤ := (-1 : ℤ) ^ shuffleInvCount I J
theorem shuffleSign_def (I J : Finset (Fin n)) : shuffleSign I J = (-1 : ℤ) ^ shuffleInvCount I J :=
    by rfl
@[simp] theorem shuffleSign_mul_self (I J : Finset (Fin n)) : shuffleSign I J * shuffleSign I J = 1
    := by rw [shuffleSign_def, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
theorem shuffleInvCount_eq_sum_left (I J : Finset (Fin n)) : shuffleInvCount I J = ∑ i ∈ I,
    (J.filter (· < i)).card := by
  rw [shuffleInvCount_def, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
theorem shuffleInvCount_eq_sum_right (I J : Finset (Fin n)) : shuffleInvCount I J = ∑ j ∈ J,
    (I.filter (j < ·)).card := by
  rw [shuffleInvCount_def, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
@[simp] theorem shuffleInvCount_empty_left (J : Finset (Fin n)) : shuffleInvCount ∅ J = 0 := by simp
    [shuffleInvCount_eq_sum_left]
@[simp] theorem shuffleInvCount_empty_right (I : Finset (Fin n)) : shuffleInvCount I ∅ = 0 := by
    simp [shuffleInvCount_eq_sum_right]
@[simp] theorem shuffleSign_empty_left (J : Finset (Fin n)) : shuffleSign ∅ J = 1 := by simp
    [shuffleSign_def]
@[simp] theorem shuffleSign_empty_right (I : Finset (Fin n)) : shuffleSign I ∅ = 1 := by simp
    [shuffleSign_def]
@[simp] theorem shuffleInvCount_singleton_left (j : Fin n) (J : Finset (Fin n)) : shuffleInvCount
    {j} J = (J.filter (· < j)).card := by simp [shuffleInvCount_eq_sum_left]
@[simp] theorem shuffleInvCount_singleton_right (I : Finset (Fin n)) (j : Fin n) : shuffleInvCount I
    {j} = (I.filter (j < ·)).card := by simp [shuffleInvCount_eq_sum_right]
theorem shuffleInvCount_union_left {I₁ I₂ : Finset (Fin n)} (h : Disjoint I₁ I₂) (J : Finset (Fin
    n)) : shuffleInvCount (I₁ ∪ I₂) J = shuffleInvCount I₁ J + shuffleInvCount I₂ J := by
  rw [shuffleInvCount_eq_sum_left, Finset.sum_union h, ← shuffleInvCount_eq_sum_left, ←
    shuffleInvCount_eq_sum_left]
theorem shuffleInvCount_union_right (I : Finset (Fin n)) {J₁ J₂ : Finset (Fin n)} (h : Disjoint J₁
    J₂) : shuffleInvCount I (J₁ ∪ J₂) = shuffleInvCount I J₁ + shuffleInvCount I J₂ := by
  rw [shuffleInvCount_eq_sum_right, Finset.sum_union h, ← shuffleInvCount_eq_sum_right, ←
    shuffleInvCount_eq_sum_right]
theorem shuffleSign_union_left {I₁ I₂ : Finset (Fin n)} (h : Disjoint I₁ I₂) (J : Finset (Fin n)) :
    shuffleSign (I₁ ∪ I₂) J = shuffleSign I₁ J * shuffleSign I₂ J := by
  rw [shuffleSign_def, shuffleInvCount_union_left h, pow_add, ← shuffleSign_def, ← shuffleSign_def]
theorem shuffleSign_union_right (I : Finset (Fin n)) {J₁ J₂ : Finset (Fin n)} (h : Disjoint J₁ J₂) :
    shuffleSign I (J₁ ∪ J₂) = shuffleSign I J₁ * shuffleSign I J₂ := by
  rw [shuffleSign_def, shuffleInvCount_union_right I h, pow_add, ← shuffleSign_def, ←
    shuffleSign_def]
/-- For disjoint subsets $I, J \subseteq \{1, \ldots, n\}$, $\mathrm{shuffleInvCount}\,I\,J +
\mathrm{shuffleInvCount}\,J\,I = |I|\,|J|$. -/
theorem shuffleInvCount_add_comm_of_disjoint {I J : Finset (Fin n)} (hIJ : Disjoint I J) :
    shuffleInvCount I J + shuffleInvCount J I = I.card * J.card := by
  rw [shuffleInvCount_eq_sum_left, shuffleInvCount_eq_sum_right, ← Finset.sum_add_distrib]
  have hterm (i : Fin n) (hi : i ∈ I) : (J.filter (· < i)).card + (J.filter (i < ·)).card = J.card
      := by
    have hnot : (J.filter (¬ · < i)).card = (J.filter (i < ·)).card := by
      congr 1; ext j; simp only [Finset.mem_filter, and_congr_right_iff]; intro hj
      have hne : j ≠ i := fun h ↦ Finset.disjoint_left.mp hIJ hi (h ▸ hj)
      omega
    rw [← hnot, Finset.card_filter_add_card_filter_not]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
/-- Graded commutativity of `shuffleSign`: for disjoint $I, J$, $\mathrm{shuffleSign}\,I\,J \cdot
\mathrm{shuffleSign}\,J\,I = (-1)^{|I|\,|J|}$. -/
theorem shuffleSign_mul_comm_of_disjoint {I J : Finset (Fin n)} (hIJ : Disjoint I J) : shuffleSign I
    J * shuffleSign J I = (-1 : ℤ) ^ (I.card * J.card) := by
  rw [shuffleSign_def, shuffleSign_def, ← pow_add, shuffleInvCount_add_comm_of_disjoint hIJ]
theorem shuffleSign_comm_of_disjoint {I J : Finset (Fin n)} (hIJ : Disjoint I J) : shuffleSign J I =
    (-1 : ℤ) ^ (I.card * J.card) * shuffleSign I J := by
  calc shuffleSign J I
      = (shuffleSign I J * shuffleSign I J) * shuffleSign J I := by
        rw [shuffleSign_mul_self, one_mul]
    _ = (shuffleSign I J * shuffleSign J I) * shuffleSign I J := by ring
    _ = (-1 : ℤ) ^ (I.card * J.card) * shuffleSign I J := by
        rw [shuffleSign_mul_comm_of_disjoint hIJ]
/-- Associativity cocycle identity for `shuffleInvCount` on pairwise disjoint sets $I, J, K$. -/
theorem shuffleInvCount_assoc {I J K : Finset (Fin n)} (hIJ : Disjoint I J) (hJK : Disjoint J K) :
    shuffleInvCount I (J ∪ K) + shuffleInvCount J K = shuffleInvCount I J + shuffleInvCount (I ∪ J)
    K := by rw [shuffleInvCount_union_right I hJK, shuffleInvCount_union_left hIJ K]; omega
/-- Associativity cocycle identity for `shuffleSign` on pairwise disjoint sets $I, J, K$. -/
theorem shuffleSign_assoc {I J K : Finset (Fin n)} (hIJ : Disjoint I J) (hJK : Disjoint J K) :
    shuffleSign I (J ∪ K) * shuffleSign J K = shuffleSign I J * shuffleSign (I ∪ J) K := by
  rw [shuffleSign_def, shuffleSign_def, ← pow_add, shuffleInvCount_assoc hIJ hJK, pow_add, ←
    shuffleSign_def, ← shuffleSign_def]
theorem shuffleSign_singleton_pair_of_lt {j k : Fin n} (hjk : j < k) : shuffleSign {j} {k} = 1 ∧
    shuffleSign {k} {j} = -1 := by
  have h1 : ({k} : Finset (Fin n)).filter (· < j) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
      not_and]; rintro rfl; omega
  have h2 : ({j} : Finset (Fin n)).filter (· < k) = {j} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl; exact hjk
  rw [shuffleSign_def, shuffleSign_def, shuffleInvCount_singleton_left,
    shuffleInvCount_singleton_left, h1, h2]
  simp
theorem shuffleSign_singleton_swap {j k : Fin n} (hjk : j ≠ k) : shuffleSign {j} {k} = -shuffleSign
    {k} {j} := by
  have hdisj : Disjoint ({j} : Finset (Fin n)) {k} := Finset.disjoint_singleton.mpr hjk
  have hcomm := shuffleSign_comm_of_disjoint hdisj
  simp only [Finset.card_singleton, mul_one, pow_one, neg_mul, one_mul] at hcomm; omega
/-- Key anticommutation identity for singleton insertions: for $j \ne k$ with $j, k \notin L$,
$\mathrm{shuffleSign}\,\{j\}\,(L \cup \{k\}) \cdot \mathrm{shuffleSign}\,\{k\}\,L =
-\mathrm{shuffleSign}\,\{k\}\,(L \cup \{j\}) \cdot \mathrm{shuffleSign}\,\{j\}\,L$. -/
theorem shuffleSign_singleton_insert_anticomm {j k : Fin n} {L : Finset (Fin n)} (hjk : j ≠ k) (hj :
    j ∉ L) (hk : k ∉ L) : shuffleSign {j} (insert k L) * shuffleSign {k} L = -(shuffleSign {k}
    (insert j L) * shuffleSign {j} L) := by
  have h1 : insert k L = {k} ∪ L := by ext x; simp
  have h2 : insert j L = {j} ∪ L := by ext x; simp
  rw [h1, h2, shuffleSign_union_right {j} (Finset.disjoint_singleton_left.mpr hk),
    shuffleSign_union_right {k} (Finset.disjoint_singleton_left.mpr hj), shuffleSign_singleton_swap
    hjk]
  ring
variable {α : Fin n → Type*}
/-- The shuffled wedge-tensor product $A \wotimes B$ of subsystem operators $A :
\mathrm{Matrix}\,(\mathrm{SubsysIdx}\,\alpha\,I)\,(\mathrm{SubsysIdx}\,\alpha\,I)\,\mathbb{C}$ and
$B : \mathrm{Matrix}\,(\mathrm{SubsysIdx}\,\alpha\,J)\,(\mathrm{SubsysIdx}\,\alpha\,J)\,\mathbb{C}$
into $\mathrm{Matrix}\,(\mathrm{SubsysIdx}\,\alpha\,K)\,(\mathrm{SubsysIdx}\,\alpha\,K)\,\mathbb{C}$
(equal to $0$ unless $I \cup J = K$ and $I \cap J = \emptyset$). -/
def wedgeTensor (I J K : Finset (Fin n)) (A : SubsysOp α I) (B : SubsysOp α J) : SubsysOp α K :=
  if h : I ∪ J = K ∧ Disjoint I J then
    (shuffleSign I J : ℂ) • Matrix.of fun x y : SubsysIdx α K ↦
      A (restrictSubsys (h.1 ▸ Finset.subset_union_left) x)
        (restrictSubsys (h.1 ▸ Finset.subset_union_left) y) *
      B (restrictSubsys (h.1 ▸ Finset.subset_union_right) x)
        (restrictSubsys (h.1 ▸ Finset.subset_union_right) y)
  else 0
theorem wedgeTensor_apply_of_union_eq_of_disjoint {I J K : Finset (Fin n)} (hU : I ∪ J = K) (hD :
    Disjoint I J) (hIK : I ⊆ K) (hJK : J ⊆ K) (A : SubsysOp α I) (B : SubsysOp α J) (x y : SubsysIdx
    α K) : wedgeTensor I J K A B x y = (shuffleSign I J : ℂ) * A (restrictSubsys hIK x)
    (restrictSubsys hIK y) * B (restrictSubsys hJK x) (restrictSubsys hJK y) := by
  dsimp only [wedgeTensor]; split_ifs with hcond
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_assoc]
  · exact (hcond ⟨hU, hD⟩).elim
theorem wedgeTensor_of_not_disjoint {I J K : Finset (Fin n)} (hD : ¬ Disjoint I J) (A : SubsysOp α
    I) (B : SubsysOp α J) : wedgeTensor I J K A B = 0 := by
  dsimp only [wedgeTensor]; split_ifs with h
  · exact (hD h.2).elim
  · rfl
theorem wedgeTensor_of_union_ne {I J K : Finset (Fin n)} (hU : I ∪ J ≠ K) (A : SubsysOp α I) (B :
    SubsysOp α J) : wedgeTensor I J K A B = 0 := by
  dsimp only [wedgeTensor]; split_ifs with h
  · exact (hU h.1).elim
  · rfl
@[simp] theorem wedgeTensor_zero_left (I J K : Finset (Fin n)) (B : SubsysOp α J) : wedgeTensor I J
    K (0 : SubsysOp α I) B = 0 := by
  dsimp only [wedgeTensor]; split_ifs
  · ext x y; simp
  · rfl
@[simp] theorem wedgeTensor_zero_right (I J K : Finset (Fin n)) (A : SubsysOp α I) : wedgeTensor I J
    K A (0 : SubsysOp α J) = 0 := by
  dsimp only [wedgeTensor]; split_ifs
  · ext x y; simp
  · rfl
theorem wedgeTensor_add_left (I J K : Finset (Fin n)) (A₁ A₂ : SubsysOp α I) (B : SubsysOp α J) :
    wedgeTensor I J K (A₁ + A₂) B = wedgeTensor I J K A₁ B + wedgeTensor I J K A₂ B := by
  dsimp only [wedgeTensor]; split_ifs
  · ext x y; simp [add_mul, mul_add]
  · simp
theorem wedgeTensor_add_right (I J K : Finset (Fin n)) (A : SubsysOp α I) (B₁ B₂ : SubsysOp α J) :
    wedgeTensor I J K A (B₁ + B₂) = wedgeTensor I J K A B₁ + wedgeTensor I J K A B₂ := by
  dsimp only [wedgeTensor]; split_ifs
  · ext x y; simp [mul_add]
  · simp
theorem wedgeTensor_smul_left (I J K : Finset (Fin n)) (c : ℂ) (A : SubsysOp α I) (B : SubsysOp α J)
    : wedgeTensor I J K (c • A) B = c • wedgeTensor I J K A B := by
  dsimp only [wedgeTensor]; split_ifs
  · ext x y; simp [mul_left_comm, mul_assoc]
  · simp
theorem wedgeTensor_smul_right (I J K : Finset (Fin n)) (c : ℂ) (A : SubsysOp α I) (B : SubsysOp α
    J) : wedgeTensor I J K A (c • B) = c • wedgeTensor I J K A B := by
  dsimp only [wedgeTensor]; split_ifs
  · ext x y; simp [mul_left_comm]
  · simp
@[simp] theorem wedgeTensor_conjTranspose (I J K : Finset (Fin n)) (A : SubsysOp α I) (B : SubsysOp
    α J) : (wedgeTensor I J K A B)ᴴ = wedgeTensor I J K Aᴴ Bᴴ := by
  dsimp only [wedgeTensor]; split_ifs
  · ext x y; simp
  · simp
/-- Graded anticommutativity of the shuffled wedge-tensor product $\wotimes$: $B \wotimes A =
(-1)^{|I|\,|J|} (A \wotimes B)$. -/
theorem wedgeTensor_comm (I J K : Finset (Fin n)) (A : SubsysOp α I) (B : SubsysOp α J) :
    wedgeTensor J I K B A = ((-1 : ℂ) ^ (I.card * J.card)) • wedgeTensor I J K A B := by
  by_cases h : I ∪ J = K ∧ Disjoint I J
  · have h' : J ∪ I = K ∧ Disjoint J I := ⟨Finset.union_comm J I ▸ h.1, h.2.symm⟩
    have hIK : I ⊆ K := h.1 ▸ Finset.subset_union_left
    have hJK : J ⊆ K := h.1 ▸ Finset.subset_union_right
    ext x y; rw [wedgeTensor_apply_of_union_eq_of_disjoint h'.1 h'.2 hJK hIK B A x y,
      Matrix.smul_apply, smul_eq_mul,
      wedgeTensor_apply_of_union_eq_of_disjoint h.1 h.2 hIK hJK A B x y,
      shuffleSign_comm_of_disjoint h.2]
    push_cast; ring
  · by_cases hU : I ∪ J = K
    · have hD : ¬ Disjoint I J := fun hc ↦ h ⟨hU, hc⟩
      have hD' : ¬ Disjoint J I := fun hc ↦ hD hc.symm
      rw [wedgeTensor_of_not_disjoint hD, wedgeTensor_of_not_disjoint hD', smul_zero]
    · have hU' : J ∪ I ≠ K := fun hc ↦ hU (Finset.union_comm I J ▸ hc)
      rw [wedgeTensor_of_union_ne hU, wedgeTensor_of_union_ne hU', smul_zero]
/-- Associativity of the shuffled wedge-tensor product $\wotimes$: $(A \wotimes B) \wotimes C = A
\wotimes (B \wotimes C)$. -/
theorem wedgeTensor_assoc (I J K L : Finset (Fin n)) (A : SubsysOp α I) (B : SubsysOp α J) (C :
    SubsysOp α K) : wedgeTensor (I ∪ J) K L (wedgeTensor I J (I ∪ J) A B) C = wedgeTensor I (J ∪ K)
    L A (wedgeTensor J K (J ∪ K) B C) := by
  by_cases h : I ∪ J ∪ K = L ∧ Disjoint I J ∧ Disjoint I K ∧ Disjoint J K
  · rcases h with ⟨hU, hIJ, hIK, hJK⟩
    have hIJ_K : Disjoint (I ∪ J) K := Finset.disjoint_union_left.mpr ⟨hIK, hJK⟩
    have hI_JK : Disjoint I (J ∪ K) := Finset.disjoint_union_right.mpr ⟨hIJ, hIK⟩
    have hU' : I ∪ (J ∪ K) = L := by rw [← Finset.union_assoc, hU]
    have hIL : I ⊆ L := hU' ▸ Finset.subset_union_left
    have hJL : J ⊆ L := hU ▸ (Finset.subset_union_right.trans Finset.subset_union_left)
    have hKL : K ⊆ L := hU ▸ Finset.subset_union_right
    have hIJ_L : I ∪ J ⊆ L := hU ▸ Finset.subset_union_left
    have hJK_L : J ∪ K ⊆ L := hU' ▸ Finset.subset_union_right
    ext x y; rw [wedgeTensor_apply_of_union_eq_of_disjoint hU hIJ_K hIJ_L hKL _ C x y,
      wedgeTensor_apply_of_union_eq_of_disjoint rfl hIJ Finset.subset_union_left
        Finset.subset_union_right A B (restrictSubsys hIJ_L x) (restrictSubsys hIJ_L y),
      wedgeTensor_apply_of_union_eq_of_disjoint hU' hI_JK hIL hJK_L A _ x y,
      wedgeTensor_apply_of_union_eq_of_disjoint rfl hJK Finset.subset_union_left
        Finset.subset_union_right B C (restrictSubsys hJK_L x) (restrictSubsys hJK_L y)]
    simp only [restrictSubsys_trans]
    have hsign : (shuffleSign I (J ∪ K) : ℂ) * (shuffleSign J K : ℂ) = (shuffleSign I J : ℂ) *
        (shuffleSign (I ∪ J) K : ℂ) := by
      exact_mod_cast shuffleSign_assoc hIJ hJK
    change (shuffleSign (I ∪ J) K : ℂ) * ((shuffleSign I J : ℂ) *
        A (restrictSubsys hIL x) (restrictSubsys hIL y) *
        B (restrictSubsys hJL x) (restrictSubsys hJL y)) *
        C (restrictSubsys hKL x) (restrictSubsys hKL y) =
      (shuffleSign I (J ∪ K) : ℂ) * A (restrictSubsys hIL x) (restrictSubsys hIL y) *
        ((shuffleSign J K : ℂ) * B (restrictSubsys hJL x) (restrictSubsys hJL y) *
          C (restrictSubsys hKL x) (restrictSubsys hKL y))
    linear_combination
      -(A (restrictSubsys hIL x) (restrictSubsys hIL y) *
        B (restrictSubsys hJL x) (restrictSubsys hJL y) *
        C (restrictSubsys hKL x) (restrictSubsys hKL y)) * hsign
  · have hlhs : wedgeTensor (I ∪ J) K L (wedgeTensor I J (I ∪ J) A B) C = 0 := by
      by_cases hU : (I ∪ J) ∪ K = L
      · by_cases hIJ : Disjoint I J
        · refine wedgeTensor_of_not_disjoint (fun hIJ_K ↦ ?_) _ C
          exact h ⟨hU, hIJ, (Finset.disjoint_union_left.mp hIJ_K).1,
            (Finset.disjoint_union_left.mp hIJ_K).2⟩
        · rw [wedgeTensor_of_not_disjoint hIJ, wedgeTensor_zero_left]
      · exact wedgeTensor_of_union_ne hU _ C
    have hrhs : wedgeTensor I (J ∪ K) L A (wedgeTensor J K (J ∪ K) B C) = 0 := by
      by_cases hU : I ∪ (J ∪ K) = L
      · by_cases hJK : Disjoint J K
        · refine wedgeTensor_of_not_disjoint (fun hI_JK ↦ ?_) A _
          rw [← Finset.union_assoc] at hU; exact h ⟨hU, (Finset.disjoint_union_right.mp hI_JK).1,
            (Finset.disjoint_union_right.mp hI_JK).2, hJK⟩
        · rw [wedgeTensor_of_not_disjoint hJK, wedgeTensor_zero_right]
      · exact wedgeTensor_of_union_ne hU A _
    rw [hlhs, hrhs]
section WedgeTensorLift
variable [∀ i, DecidableEq (α i)]
/-- When $I \cup J = K$ and $I \cap J = \emptyset$, the shuffled wedge-tensor product with the
identity operator $\mathbb{I}_I$ on the left equals $\mathrm{shuffleSign}\,I\,J$ times the subsystem
lift $\mathbb{I}_I \otimes B$. -/
theorem wedgeTensor_one_left_of_union_eq_of_disjoint {I J K : Finset (Fin n)} (hU : I ∪ J = K) (hD :
    Disjoint I J) (hJK : J ⊆ K) (B : SubsysOp α J) : wedgeTensor I J K (1 : SubsysOp α I) B =
    (shuffleSign I J : ℂ) • liftSubsysOp hJK B := by
  have hIK : I ⊆ K := hU ▸ Finset.subset_union_left
  ext x y; rw [wedgeTensor_apply_of_union_eq_of_disjoint hU hD hIK hJK 1 B x y,
    Matrix.smul_apply, liftSubsysOp_apply, Matrix.one_apply, smul_eq_mul]
  have hiff : restrictSubsys hIK x = restrictSubsys hIK y ↔ restrictSubsys (Finset.sdiff_subset : K
      \ J ⊆ K) x = restrictSubsys (Finset.sdiff_subset : K \ J ⊆ K) y := by
    have hKJ : K \ J = I := by rw [← hU, Finset.union_sdiff_cancel_right hD]
    simp only [funext_iff, restrictSubsys_apply, Subtype.forall, hKJ]
  by_cases h1 : restrictSubsys hIK x = restrictSubsys hIK y
  · have h2 := hiff.mp h1; simp only [h1, h2, ↓reduceIte, mul_one]
  · have h2 : ¬ (restrictSubsys (Finset.sdiff_subset : K \ J ⊆ K) x =
        restrictSubsys (Finset.sdiff_subset : K \ J ⊆ K) y) := fun hc ↦ h1 (hiff.mpr hc)
    simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul]
/-- When $I \cup J = K$ and $I \cap J = \emptyset$, the shuffled wedge-tensor product with the
identity operator $\mathbb{I}_J$ on the right equals $\mathrm{shuffleSign}\,I\,J$ times the
subsystem lift $A \otimes \mathbb{I}_J$. -/
theorem wedgeTensor_one_right_of_union_eq_of_disjoint {I J K : Finset (Fin n)} (hU : I ∪ J = K) (hD
    : Disjoint I J) (hIK : I ⊆ K) (A : SubsysOp α I) : wedgeTensor I J K A (1 : SubsysOp α J) =
    (shuffleSign I J : ℂ) • liftSubsysOp hIK A := by
  have hJK : J ⊆ K := hU ▸ Finset.subset_union_right
  ext x y; rw [wedgeTensor_apply_of_union_eq_of_disjoint hU hD hIK hJK A 1 x y,
    Matrix.smul_apply, liftSubsysOp_apply, Matrix.one_apply, smul_eq_mul]
  have hiff : restrictSubsys hJK x = restrictSubsys hJK y ↔ restrictSubsys (Finset.sdiff_subset : K
      \ I ⊆ K) x = restrictSubsys (Finset.sdiff_subset : K \ I ⊆ K) y := by
    have hKI : K \ I = J := by rw [← hU, Finset.union_sdiff_cancel_left hD]
    simp only [funext_iff, restrictSubsys_apply, Subtype.forall, hKI]
  by_cases h1 : restrictSubsys hJK x = restrictSubsys hJK y
  · have h2 := hiff.mp h1; simp only [h1, h2, ↓reduceIte, mul_one]
  · have h2 : ¬ (restrictSubsys (Finset.sdiff_subset : K \ I ⊆ K) x =
        restrictSubsys (Finset.sdiff_subset : K \ I ⊆ K) y) := fun hc ↦ h1 (hiff.mpr hc)
    simp only [h1, h2, ↓reduceIte, mul_zero]
/-- For any $j \in I$, $\mathbb{I}_{\{j\}} \wotimes A_{I \setminus \{j\}} =
\mathrm{shuffleSign}\,\{j\}\,(I \setminus \{j\}) \cdot (\mathbb{I}_{\{j\}} \otimes A_{I \setminus
\{j\}})$. -/
theorem wedgeTensor_singleton_erase_one_left {I : Finset (Fin n)} {j : Fin n} (hj : j ∈ I) (A :
    SubsysOp α (I.erase j)) : wedgeTensor {j} (I.erase j) I 1 A = (shuffleSign {j} (I.erase j) : ℂ)
    • liftSubsysOp (Finset.erase_subset j I) A := by
  refine wedgeTensor_one_left_of_union_eq_of_disjoint ?_ ?_ (Finset.erase_subset j I) A
  · rw [Finset.singleton_union, Finset.insert_erase hj]
  · exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j I)
end WedgeTensorLift
variable [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
/-- The degree-$0$ coboundary operator $d^0 : \mathbb{C} \to \Omega^1(\rho)$ sending $\lambda
\mapsto (\lambda s_{\underline{1}}, \ldots, \lambda s_{\underline{n}})$. -/
def coboundaryZero (ρ : FullOp α) : ℂ →ₗ[ℂ] EntanglementForm ρ 1 where
  toFun c :=
    ⟨fun I ↦ c • reducedSupportProj ρ I.1,
     fun I ↦ by dsimp only; rw [restrictOp_smul, reducedSupportProj_def, restrictOp_supportProj]⟩
  map_add' c₁ c₂ := by ext I x y; simp [add_mul]
  map_smul' c₁ c₂ := by ext I x y; simp [mul_assoc]
@[simp, grind =] theorem coboundaryZero_coe (ρ : FullOp α) (c : ℂ) (I : {I : Finset (Fin n) //
    I.card = 1}) : (coboundaryZero ρ c).1 I = c • reducedSupportProj ρ I.1 := by rfl
theorem card_erase_of_mem_of_card_eq {I : Finset (Fin n)} {k : ℕ} (hI : I.card = k + 1) {j : Fin n}
    (hj : j ∈ I) : (I.erase j).card = k := by rw [Finset.card_erase_of_mem hj, hI,
    Nat.add_sub_cancel]
/-- The degree-$m$ coboundary formula $\omega \mapsto \bigtimes_{|I| = m+1} \left(m \sum_{j \in I}
\mathbb{I}_{\{j\}} \wotimes \omega_{I \setminus \{j\}}\right)\big|_{\rho_I}$ for $m \ge 1$. -/
def coboundary (ρ : FullOp α) (m : ℕ) : EntanglementForm ρ m →ₗ[ℂ] EntanglementForm ρ (m + 1) where
  toFun ω :=
    ⟨fun I ↦ restrictOp (reducedDensity ρ I.1)
      ((m : ℂ) • ∑ j ∈ I.1.attach,
        wedgeTensor {j.1} (I.1.erase j.1) I.1 1
          (ω.1 ⟨I.1.erase j.1, card_erase_of_mem_of_card_eq I.2 j.2⟩)),
     fun _ ↦ restrictOp_idem _ _⟩
  map_add' ω₁ ω₂ := by
    ext I x y; simp [wedgeTensor_add_right, Finset.sum_add_distrib, smul_add]
  map_smul' c ω := by
    ext I x y; simp [wedgeTensor_smul_right, ← Finset.smul_sum, smul_comm (m : ℂ) c]
@[simp, grind =] theorem coboundary_coe (ρ : FullOp α) (m : ℕ) (ω : EntanglementForm ρ m) (I : {I :
    Finset (Fin n) // I.card = m + 1}) : (coboundary ρ m ω).1 I = restrictOp (reducedDensity ρ I.1)
    ((m : ℂ) • ∑ j ∈ I.1.attach, wedgeTensor {j.1} (I.1.erase j.1) I.1 1 (ω.1 ⟨I.1.erase j.1,
    card_erase_of_mem_of_card_eq I.2 j.2⟩)) := by rfl
/-- The unified entanglement coboundary differential $d^k : \Omega^k(\rho) \to \Omega^{k+1}(\rho)$
for all $k \in \mathbb{N}$: equal to `coboundary ρ k` for $k \ge 1$, and coinciding with
`coboundaryZero ρ` at $k = 0$ via the unique $0$-form entry on $I = \emptyset$. -/
def entanglementDiff (ρ : FullOp α) (k : ℕ) : EntanglementForm ρ k →ₗ[ℂ] EntanglementForm ρ (k + 1)
    where
  toFun ω :=
    ⟨fun I ↦ restrictOp (reducedDensity ρ I.1)
      (((max k 1 : ℕ) : ℂ) • ∑ j ∈ I.1.attach,
        wedgeTensor {j.1} (I.1.erase j.1) I.1 1
          (ω.1 ⟨I.1.erase j.1, card_erase_of_mem_of_card_eq I.2 j.2⟩)),
     fun _ ↦ restrictOp_idem _ _⟩
  map_add' ω₁ ω₂ := by
    ext I x y; simp [wedgeTensor_add_right, Finset.sum_add_distrib, smul_add]
  map_smul' c ω := by
    ext I x y; simp [wedgeTensor_smul_right, ← Finset.smul_sum, smul_comm ((max k 1 : ℕ) : ℂ) c]
@[simp, grind =] theorem entanglementDiff_coe (ρ : FullOp α) (k : ℕ) (ω : EntanglementForm ρ k) (I :
    {I : Finset (Fin n) // I.card = k + 1}) : (entanglementDiff ρ k ω).1 I = restrictOp
    (reducedDensity ρ I.1) (((max k 1 : ℕ) : ℂ) • ∑ j ∈ I.1.attach, wedgeTensor {j.1} (I.1.erase
    j.1) I.1 1 (ω.1 ⟨I.1.erase j.1, card_erase_of_mem_of_card_eq I.2 j.2⟩)) := by rfl
/-- For $k \ge 1$, `entanglementDiff ρ k` equals `coboundary ρ k`. -/
theorem entanglementDiff_eq_coboundary_of_pos (ρ : FullOp α) {k : ℕ} (hk : 1 ≤ k) : entanglementDiff
    ρ k = coboundary ρ k := by ext ω I x y; simp [Nat.max_eq_left hk]
theorem wedgeTensor_subsys_congr_right (ρ : FullOp α) {k : ℕ} (ω : EntanglementForm ρ k) (I : Finset
    (Fin n)) {J₁ J₂ : Finset (Fin n)} (hJ : J₁ = J₂) (h₁ : J₁.card = k) (h₂ : J₂.card = k) (K :
    Finset (Fin n)) (A : SubsysOp α I) : wedgeTensor I J₁ K A (ω.1 ⟨J₁, h₁⟩) = wedgeTensor I J₂ K A
    (ω.1 ⟨J₂, h₂⟩) := by subst hJ; rfl
theorem liftSubsysOp_subsys_congr (ρ : FullOp α) {k : ℕ} (ω : EntanglementForm ρ k) {I₁ I₂ J :
    Finset (Fin n)} (hI : I₁ = I₂) (hIJ₁ : I₁ ⊆ J) (hIJ₂ : I₂ ⊆ J) (h₁ : I₁.card = k) (h₂ : I₂.card
    = k) : liftSubsysOp hIJ₁ (ω.1 ⟨I₁, h₁⟩) = liftSubsysOp hIJ₂ (ω.1 ⟨I₂, h₂⟩) := by subst hI; rfl
/-- At degree $k = 0$, `entanglementDiff ρ 0 ω` agrees with `coboundaryZero ρ` applied to the scalar
entry of $\omega_\emptyset$. -/
theorem entanglementDiff_zero_eq_coboundaryZero (ρ : FullOp α) (ω : EntanglementForm ρ 0) :
    entanglementDiff ρ 0 ω = coboundaryZero ρ (ω.1 ⟨∅, Finset.card_empty⟩ emptySubsysIdx
    emptySubsysIdx) := by
  ext ⟨I, hI⟩
  obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hI
  rw [entanglementDiff_coe, coboundaryZero_coe]
  have hmax : ((max 0 1 : ℕ) : ℂ) = 1 := by norm_num
  rw [hmax, one_smul]
  have hsum : (∑ j ∈ ({j₀} : Finset (Fin n)).attach, wedgeTensor {j.1} (({j₀} : Finset (Fin
      n)).erase j.1) {j₀} 1 (ω.1 ⟨({j₀} : Finset (Fin n)).erase j.1, card_erase_of_mem_of_card_eq hI
      j.2⟩)) = (ω.1 ⟨∅, Finset.card_empty⟩ emptySubsysIdx emptySubsysIdx) • (1 : SubsysOp α {j₀}) :=
      by
    rw [Finset.sum_eq_single ⟨j₀, Finset.mem_singleton_self j₀⟩]
    · rw [wedgeTensor_singleton_erase_one_left (Finset.mem_singleton_self j₀)]
      have herase : ({j₀} : Finset (Fin n)).erase j₀ = ∅ := Finset.erase_singleton j₀
      have hsign : shuffleSign {j₀} (({j₀} : Finset (Fin n)).erase j₀) = 1 := by
        rw [herase, shuffleSign_empty_right]
      have hsub₀ : (∅ : Finset (Fin n)) ⊆ {j₀} := Finset.empty_subset {j₀}
      have hsdiff₀ : ({j₀} : Finset (Fin n)) \ ∅ ⊆ {j₀} := Finset.sdiff_subset
      rw [hsign, Int.cast_one, one_smul, liftSubsysOp_subsys_congr ρ ω herase (Finset.erase_subset
        j₀ {j₀}) hsub₀ _ Finset.card_empty]
      ext u v; simp only [liftSubsysOp_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [Subsingleton.elim (restrictSubsys hsub₀ u) emptySubsysIdx, Subsingleton.elim
        (restrictSubsys hsub₀ v) emptySubsysIdx]
      have hiff : restrictSubsys hsdiff₀ u = restrictSubsys hsdiff₀ v ↔ u = v := by
        simp [funext_iff, Subtype.forall]
      by_cases huv : u = v
      · simp only [huv, ↓reduceIte, mul_one]
      · have h1 : ¬ (restrictSubsys hsdiff₀ u = restrictSubsys hsdiff₀ v) :=
          fun hc ↦ huv (hiff.mp hc)
        simp only [huv, h1, ↓reduceIte, mul_zero]
    · intro b _ hb
      exfalso; apply hb; apply Subtype.ext
      exact Finset.mem_singleton.mp b.2
    · intro hmem
      exact (hmem (Finset.mem_attach _ _)).elim
  rw [hsum, restrictOp_smul, restrictOp_one, reducedSupportProj_def]
@[simp] theorem entanglementDiff_zero_comp_entanglementFormZeroEquiv {ρ : FullOp α} (hρ :
    ρ.IsDensityMatrix) : (entanglementDiff ρ 0).comp (entanglementFormZeroEquiv hρ).toLinearMap =
    coboundaryZero ρ := by
  apply LinearMap.ext; intro c
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, entanglementDiff_zero_eq_coboundaryZero]
  exact congrArg (coboundaryZero ρ) ((entanglementFormZeroEquiv hρ).symm_apply_apply c)
/-- Explicit 2-subsystem component formula for $d^1$: for any $a < b$ in `Fin n` and $I = \{a, b\}$,
$(d^1 \omega)_{\{a, b\}} = \left(\mathbb{I}_{\{a\}} \wotimes \omega_{\{b\}} - \omega_{\{a\}}
\wotimes \mathbb{I}_{\{b\}}\right)\big|_{\rho_{\{a, b\}}}$. This covers both the bipartite $d^1$
formula ($n = 2$) and all three components of the tripartite $d^1$ formula ($n = 3$). -/
theorem entanglementDiff_one_pair (ρ : FullOp α) (ω : EntanglementForm ρ 1) {a b : Fin n} (hab : a <
    b) (I : {I : Finset (Fin n) // I.card = 2}) (hI : I.1 = {a, b}) : (entanglementDiff ρ 1 ω).1 I =
    restrictOp (reducedDensity ρ I.1) (wedgeTensor {a} {b} I.1 1 (ω.1 ⟨{b}, Finset.card_singleton
    b⟩) - wedgeTensor {a} {b} I.1 (ω.1 ⟨{a}, Finset.card_singleton a⟩) 1) := by
  have hne : a ≠ b := ne_of_lt hab
  have ha : a ∈ I.1 := by rw [hI]; exact Finset.mem_insert_self a {b}
  have hb : b ∈ I.1 := by rw [hI]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hera : I.1.erase a = {b} := by
    rw [hI, Finset.erase_insert (Finset.notMem_singleton.mpr hne)]
  have herb : I.1.erase b = {a} := by
    rw [hI, Finset.pair_comm a b, Finset.erase_insert (Finset.notMem_singleton.mpr hne.symm)]
  rw [entanglementDiff_coe]; simp only [Nat.max_self, Nat.cast_one, one_smul]; congr 1
  have hatt : I.1.attach = {⟨a, ha⟩, ⟨b, hb⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    rw [hI, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
  have hne_sub : (⟨a, ha⟩ : {x // x ∈ I.1}) ≠ ⟨b, hb⟩ := fun h ↦ hne (Subtype.mk.inj h)
  rw [hatt, Finset.sum_pair hne_sub, wedgeTensor_subsys_congr_right ρ ω {a} hera _
    (Finset.card_singleton b) I.1 1, wedgeTensor_subsys_congr_right ρ ω {b} herb _
    (Finset.card_singleton a) I.1 1, wedgeTensor_comm {a} {b} I.1 (ω.1 ⟨{a}, Finset.card_singleton
    a⟩) 1]
  simp [sub_eq_add_neg]
/-- Explicit 3-subsystem component formula for $d^2$: for any $a < b < c$ in `Fin n` and $I = \{a,
b, c\}$, $(d^2 \omega)_{\{a, b, c\}} = 2 \left(\mathbb{I}_{\{a\}} \wotimes \omega_{\{b, c\}} +
\omega_{\{a, c\}} \wotimes \mathbb{I}_{\{b\}} + \omega_{\{a, b\}} \wotimes
\mathbb{I}_{\{c\}}\right)\big|_{\rho_{\{a, b, c\}}}$. -/
theorem entanglementDiff_two_triple (ρ : FullOp α) (ω : EntanglementForm ρ 2) {a b c : Fin n} (hab :
    a < b) (hbc : b < c) (I : {I : Finset (Fin n) // I.card = 3}) (hI : I.1 = {a, b, c}) :
    (entanglementDiff ρ 2 ω).1 I = restrictOp (reducedDensity ρ I.1) ((2 : ℂ) • (wedgeTensor {a} {b,
    c} I.1 1 (ω.1 ⟨{b, c}, Finset.card_pair (ne_of_lt hbc)⟩) + wedgeTensor {a, c} {b} I.1 (ω.1 ⟨{a,
    c}, Finset.card_pair (ne_of_lt (hab.trans hbc))⟩) 1 + wedgeTensor {a, b} {c} I.1 (ω.1 ⟨{a, b},
    Finset.card_pair (ne_of_lt hab)⟩) 1)) := by
  have hac : a < c := hab.trans hbc
  have hne_ab : a ≠ b := ne_of_lt hab
  have hne_bc : b ≠ c := ne_of_lt hbc
  have hne_ac : a ≠ c := ne_of_lt hac
  have ha : a ∈ I.1 := by rw [hI]; simp
  have hb : b ∈ I.1 := by rw [hI]; simp
  have hc : c ∈ I.1 := by rw [hI]; simp
  have hera : I.1.erase a = {b, c} := by
    ext x; simp only [hI, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have herb : I.1.erase b = {a, c} := by
    ext x; simp only [hI, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have herc : I.1.erase c = {a, b} := by
    ext x; simp only [hI, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [entanglementDiff_coe]
  have hmax : ((max 2 1 : ℕ) : ℂ) = 2 := by norm_num
  rw [hmax]; congr 2
  have hatt : I.1.attach = {⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    rw [hI] at hx; simpa using hx
  have hnot_a : (⟨a, ha⟩ : {x // x ∈ I.1}) ∉ ({⟨b, hb⟩, ⟨c, hc⟩} : Finset {x // x ∈ I.1}) := by
    simp [Subtype.ext_iff, hne_ab, hne_ac]
  have hne_bc_sub : (⟨b, hb⟩ : {x // x ∈ I.1}) ≠ ⟨c, hc⟩ := fun h ↦ hne_bc (Subtype.mk.inj h)
  rw [hatt, Finset.sum_insert hnot_a, Finset.sum_pair hne_bc_sub, ← add_assoc,
    wedgeTensor_subsys_congr_right ρ ω {a} hera _ (Finset.card_pair hne_bc) I.1 1,
    wedgeTensor_subsys_congr_right ρ ω {b} herb _ (Finset.card_pair hne_ac) I.1 1,
    wedgeTensor_subsys_congr_right ρ ω {c} herc _ (Finset.card_pair hne_ab) I.1 1, wedgeTensor_comm
    {a, c} {b} I.1 (ω.1 ⟨{a, c}, Finset.card_pair hne_ac⟩) 1, wedgeTensor_comm {a, b} {c} I.1 (ω.1
    ⟨{a, b}, Finset.card_pair hne_ab⟩) 1, Finset.card_pair hne_ac, Finset.card_pair hne_ab,
    Finset.card_singleton]
  norm_num
private lemma sum_attach_erase_eq_zero_of_add_swap {ι V : Type*} [DecidableEq ι] [AddCommGroup V]
    [Module ℂ V] (S : Finset ι) (f : ∀ j ∈ S, ∀ k ∈ S.erase j, V) (hanti : ∀ (j : ι) (hj : j ∈ S) (k
    : ι) (hk : k ∈ S.erase j), f j hj k hk + f k (Finset.mem_of_mem_erase hk) j
    (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hk).symm, hj⟩) = 0) : (∑ j ∈ S.attach, ∑ k ∈
    (S.erase j.1).attach, f j.1 j.2 k.1 k.2) = 0 := by
  let g (p : ι × ι) : V :=
    if h : p.1 ∈ S ∧ p.2 ∈ S.erase p.1 then f p.1 h.1 p.2 h.2 else 0
  have hrew : (∑ j ∈ S.attach, ∑ k ∈ (S.erase j.1).attach, f j.1 j.2 k.1 k.2) = ∑ p ∈ S ×ˢ S, g p :=
      by
    rw [Finset.sum_product, ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : S.erase j.1 ⊆ S := Finset.erase_subset j.1 S
    have hzero_out : ∀ k ∈ S, k ∉ S.erase j.1 → g (j.1, k) = 0 := by
      intro k _ hk; dsimp only [g]; split_ifs with h
      · exact (hk h.2).elim
      · rfl
    rw [← Finset.sum_subset hsub hzero_out, ← Finset.sum_attach (S.erase j.1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]; split_ifs with h
    · rfl
    · exact (h ⟨j.2, k.2⟩).elim
  have hswap : (∑ p ∈ S ×ˢ S, g p) = ∑ p ∈ S ×ˢ S, g p.swap := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
    · intro p hp; rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      exact Finset.mem_product.mpr ⟨hp2, hp1⟩
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro p hp; rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      exact ⟨p.swap, Finset.mem_product.mpr ⟨hp2, hp1⟩, Prod.swap_swap p⟩
    · intro _ _; rfl
  have hsum_zero : ∀ p ∈ S ×ˢ S, g p + g p.swap = 0 := by
    rintro ⟨j, k⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hj, hk⟩
    by_cases hjk : k = j
    · subst hjk
      have hnot : k ∉ S.erase k := Finset.notMem_erase k S
      have hg0 : g (k, k) = 0 := by
        dsimp only [g]; split_ifs with h
        · exact (hnot h.2).elim
        · rfl
      rw [Prod.swap_prod_mk, hg0, add_zero]
    · have hk_er : k ∈ S.erase j := Finset.mem_erase.mpr ⟨hjk, hk⟩
      have hj_er : j ∈ S.erase k := Finset.mem_erase.mpr ⟨Ne.symm hjk, hj⟩
      have hg1 : g (j, k) = f j hj k hk_er := by
        dsimp only [g]; split_ifs with h
        · rfl
        · exact (h ⟨hj, hk_er⟩).elim
      have hg2 : g (k, j) = f k hk j hj_er := by
        dsimp only [g]; split_ifs with h
        · rfl
        · exact (h ⟨hk, hj_er⟩).elim
      rw [Prod.swap_prod_mk, hg1, hg2]; exact hanti j hj k hk_er
  have h2 : (2 : ℂ) • (∑ p ∈ S ×ˢ S, g p) = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero hsum_zero
  rw [hrew]
  calc ∑ p ∈ S ×ˢ S, g p
      = (2⁻¹ : ℂ) • (2 : ℂ) • ∑ p ∈ S ×ˢ S, g p := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h2, smul_zero]
/-- **Nilpotency of the entanglement coboundary differential ($d^{k+1} \circ d^k = 0$)**: for any
positive semidefinite state $\rho$ and degree $k \in \mathbb{N}$, `entanglementDiff ρ (k + 1) ∘ₗ
entanglementDiff ρ k = 0`. -/
theorem entanglementDiff_comp_entanglementDiff {ρ : FullOp α} (hρ : ρ.PosSemidef) (k : ℕ) :
    (entanglementDiff ρ (k + 1)).comp (entanglementDiff ρ k) = 0 := by
  apply LinearMap.ext; intro ω; apply EntanglementForm.ext; intro I
  change (entanglementDiff ρ (k + 1) (entanglementDiff ρ k ω)).1 I = 0
  let c₁ : ℂ := ((max (k + 1) 1 : ℕ) : ℂ)
  let c₀ : ℂ := ((max k 1 : ℕ) : ℂ)
  let sI := reducedSupportProj ρ I.1
  let f : ∀ j ∈ I.1, ∀ m ∈ I.1.erase j, SubsysOp α I.1 :=
    fun j hj m hm ↦
      ((shuffleSign {j} (I.1.erase j) * shuffleSign {m} ((I.1.erase j).erase m) : ℤ) : ℂ) •
        (sI *
          liftSubsysOp ((Finset.erase_subset m (I.1.erase j)).trans (Finset.erase_subset j I.1))
            (ω.1 ⟨(I.1.erase j).erase m,
              card_erase_of_mem_of_card_eq (card_erase_of_mem_of_card_eq I.2 hj) hm⟩) *
          sI)
  have hterm (j : {x // x ∈ I.1}) : restrictOp (reducedDensity ρ I.1) (wedgeTensor {j.1} (I.1.erase
      j.1) I.1 1 ((entanglementDiff ρ k ω).1 ⟨I.1.erase j.1, card_erase_of_mem_of_card_eq I.2 j.2⟩))
      = c₀ • ∑ m ∈ (I.1.erase j.1).attach, f j.1 j.2 m.1 m.2 := by
    let hj : I.1.erase j.1 ⊆ I.1 := Finset.erase_subset j.1 I.1
    rw [wedgeTensor_singleton_erase_one_left j.2, entanglementDiff_coe, restrictOp_smul]
    simp only [restrictOp_def, ← reducedSupportProj_def]; rw [liftSubsysOp_mul, liftSubsysOp_mul]
    have habsorb (X : SubsysOp α (I.1.erase j.1)) : sI * (liftSubsysOp hj (reducedSupportProj ρ
        (I.1.erase j.1)) * liftSubsysOp hj X * liftSubsysOp hj (reducedSupportProj ρ (I.1.erase
        j.1))) * sI = sI * liftSubsysOp hj X * sI := by
      rw [← Matrix.mul_assoc sI, ← Matrix.mul_assoc sI, mul_liftSubsysOp_reducedSupportProj hρ hj,
        Matrix.mul_assoc, liftSubsysOp_reducedSupportProj_mul hρ hj]
    rw [habsorb, liftSubsysOp_smul, Matrix.mul_smul, Matrix.smul_mul, smul_comm (shuffleSign {j.1}
      (I.1.erase j.1) : ℂ) c₀]
    congr 1; rw [liftSubsysOp_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [wedgeTensor_singleton_erase_one_left m.2, liftSubsysOp_smul, liftSubsysOp_liftSubsysOp]
    simp only [f, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Int.cast_mul]
  rw [entanglementDiff_coe, restrictOp_smul, ← restrictOpLinearMap_apply, map_sum]
  simp_rw [restrictOpLinearMap_apply, hterm, ← Finset.smul_sum, smul_smul]
  suffices hzero : (∑ j ∈ I.1.attach, ∑ m ∈ (I.1.erase j.1).attach, f j.1 j.2 m.1 m.2) = 0 by
    rw [hzero, smul_zero]
  refine sum_attach_erase_eq_zero_of_add_swap I.1 f fun j hj m hm ↦ ?_
  have hmj : m ≠ j := Finset.ne_of_mem_erase hm
  have hmI : m ∈ I.1 := Finset.mem_of_mem_erase hm
  have hjm : j ∈ I.1.erase m := Finset.mem_erase.mpr ⟨hmj.symm, hj⟩
  let L := (I.1.erase j).erase m
  have hL_comm : (I.1.erase m).erase j = L := Finset.erase_right_comm
  have hjL : j ∉ L := by rw [← hL_comm]; exact Finset.notMem_erase j (I.1.erase m)
  have hmL : m ∉ L := Finset.notMem_erase m (I.1.erase j)
  have hins_m : insert m L = I.1.erase j := Finset.insert_erase hm
  have hins_j : insert j L = I.1.erase m := by rw [← hL_comm, Finset.insert_erase hjm]
  have hsign : shuffleSign {j} (I.1.erase j) * shuffleSign {m} ((I.1.erase j).erase m) =
      -(shuffleSign {m} (I.1.erase m) * shuffleSign {j} ((I.1.erase m).erase j)) := by
    change shuffleSign {j} (I.1.erase j) * shuffleSign {m} L =
      -(shuffleSign {m} (I.1.erase m) * shuffleSign {j} ((I.1.erase m).erase j))
    rw [hL_comm, ← hins_m, ← hins_j]; exact shuffleSign_singleton_insert_anticomm hmj.symm hjL hmL
  have hmat :=
    liftSubsysOp_subsys_congr ρ ω hL_comm
      ((Finset.erase_subset j (I.1.erase m)).trans (Finset.erase_subset m I.1))
      ((Finset.erase_subset m (I.1.erase j)).trans (Finset.erase_subset j I.1))
      (card_erase_of_mem_of_card_eq (card_erase_of_mem_of_card_eq I.2 hmI) hjm)
      (card_erase_of_mem_of_card_eq (card_erase_of_mem_of_card_eq I.2 hj) hm)
  dsimp only [f]; rw [hmat, hsign, Int.cast_neg, neg_smul, neg_add_cancel]
@[simp] theorem entanglementDiff_entanglementDiff {ρ : FullOp α} (hρ : ρ.PosSemidef) (k : ℕ) (ω :
    EntanglementForm ρ k) : entanglementDiff ρ (k + 1) (entanglementDiff ρ k ω) = 0 :=
  LinearMap.congr_fun (entanglementDiff_comp_entanglementDiff hρ k) ω
/-- The submodule $\ker(d^k) \subseteq \Omega^k(\rho)$ of closed entanglement $k$-forms. -/
def ClosedFormSubmodule (ρ : FullOp α) (k : ℕ) : Submodule ℂ (EntanglementForm ρ k) := LinearMap.ker
    (entanglementDiff ρ k)
theorem closedFormSubmodule_def (ρ : FullOp α) (k : ℕ) :
    ClosedFormSubmodule ρ k = LinearMap.ker (entanglementDiff ρ k) := by rfl
@[simp] theorem mem_closedFormSubmodule_iff {ρ : FullOp α} {k : ℕ} {ω : EntanglementForm ρ k} : ω ∈
    ClosedFormSubmodule ρ k ↔ entanglementDiff ρ k ω = 0 := LinearMap.mem_ker
/-- The submodule $\mathrm{im}(d^{k-1}) \subseteq \Omega^k(\rho)$ of exact entanglement $k$-forms
(defined to be $\bot = \{0\}$ for $k = 0$ and $\mathrm{range}(d^{k-1})$ for $k \ge 1$). -/
def ExactFormSubmodule (ρ : FullOp α) :
    ∀ k : ℕ, Submodule ℂ (EntanglementForm ρ k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (entanglementDiff ρ k)
@[simp] theorem exactFormSubmodule_zero (ρ : FullOp α) : ExactFormSubmodule ρ 0 = ⊥ := by rfl
@[simp] theorem exactFormSubmodule_succ (ρ : FullOp α) (k : ℕ) : ExactFormSubmodule ρ (k + 1) =
    LinearMap.range (entanglementDiff ρ k) := by rfl
theorem mem_exactFormSubmodule_succ_iff {ρ : FullOp α} {k : ℕ} {ω : EntanglementForm ρ (k + 1)} :
    ω ∈ ExactFormSubmodule ρ (k + 1) ↔ ∃ η : EntanglementForm ρ k, entanglementDiff ρ k η = ω :=
  LinearMap.mem_range
/-- Every exact entanglement $k$-form is closed ($\mathrm{im}(d^{k-1}) \subseteq \ker(d^k)$). -/
theorem exact_le_closed {ρ : FullOp α} (hρ : ρ.PosSemidef) (k : ℕ) : ExactFormSubmodule ρ k ≤
    ClosedFormSubmodule ρ k := by
  cases k with
  | zero => exact bot_le
  | succ k => rintro _ ⟨η, rfl⟩; exact entanglementDiff_entanglementDiff hρ k η
/-- The $k$-th entanglement cohomology vector space $H^k(\rho) = \ker(d^k) / \mathrm{im}(d^{k-1})$.
-/
abbrev EntanglementCohomology (ρ : FullOp α) (k : ℕ) : Type _ :=
  ClosedFormSubmodule ρ k ⧸
    (ExactFormSubmodule ρ k).comap (ClosedFormSubmodule ρ k).subtype
end WedgeTensorAndComplex
end Papers.arxiv_2410_12529
