module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Neuberger, Nándor Sieben, James W.
   Swift, "Invariant Polydiagonal Subspaces of Matrices and Constraint Programming",
   arXiv:2411.10904, https://arxiv.org/abs/2411.10904. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.Int.Interval
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2411_10904.ColoringVectors
public import Papers.arxiv_2411_10904.Defs
public import Papers.arxiv_2411_10904.PolydiagonalBasis
public import Papers.arxiv_2411_10904.TaggedPartitions

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariant Polydiagonal Subspaces, Lattice Structure, CSP Equivalence, and Dowling Counts

This module formalizes Sections 4, 5, and 6 (plus Appendix B) of Neuberger, Sieben, and Swift,
*Invariant Polydiagonal Subspaces of Matrices and Constraint Programming* (`arXiv:2411.10904`),
proved under standard Lean axioms: the basis characterization of $M$-invariant polydiagonal
subspaces, equitable partitions for graph adjacency matrices, the reverse-inclusion complete
lattice of invariant polydiagonal subspaces, the Figure 2 and CPMpy CSP equivalences, scalar
invariance and rational clearing, collections of matrices, and the Dowling-number enumeration
of coloring vectors.

## Source correspondence

- Example 4.1 (`poly.tex:368-371`): `IsEquitablePartition`,
  `isMatrixInvariant_adjMatrix_iff_isEquitablePartition`
- Proposition 4.2 (`\label{prop:invMat}`, `poly.tex:373-383`):
  `isMatrixInvariant_colorPolydiagonalSubspace_iff`,
  `isMatrixInvariant_colorPolydiagonalSubspace_iff_three_conds`
- Remark 4.3 (`\label{rem:invMat}`, `poly.tex:385-399`):
  `isMatrixInvariant_colorPolydiagonalSubspace_iff_Icc_n`, `basisVec_n_ne_zero_iff`,
  `colorPolydiagonalSubspace_iota_eq_top`,
  `isMatrixInvariant_colorPolydiagonalSubspace_iff_Ico_n`,
  `isMatrixInvariant_colorPolydiagonalSubspace_of_isSynchrony_iff`
- Remark 4.4 (`poly.tex:401-415`): `coloringPreorder_iff_subspace_le`,
  `coloringPreorder_refl`, `coloringPreorder_trans`, `coloringPreorder_antisymm`,
  `isPolydiagonalSubspace_sInf`, `isPolydiagonalSubspace_inf`, `isPolydiagonalSubspace_top`,
  `isPolydiagonalSubspace_bot`, `isMatrixInvariant_sInf`, `isMatrixInvariant_inf`,
  `isMatrixInvariant_top`, `isMatrixInvariant_bot`, `InvariantPolydiagonal`
- Section 5, Figure 2 (`\label{fig:CSP}`, `poly.tex:470-595`) & Appendix B (`poly.tex:943-992`):
  `satisfiesCSP_iff_isColoringVec_and_isMatrixInvariant`, `SatisfiesCPMpyCSP`,
  `satisfiesCPMpyCSP_iff_satisfiesCSP`, `isMatrixInvariant_smul_iff`,
  `exists_intMatrix_isMatrixInvariant_iff`, `satisfiesCSP_zero_iff`,
  `dowlingTriangle`, `dowlingNumber`, `natCard_isColoringVec_eq_dowlingNumber`,
  `dowlingNumber_table1`
- Section 6 (`poly.tex:644-649`): `satisfiesCSP_family_iff`,
  `isColoringVec_and_forall_isMatrixInvariant_iff`
-/

public section

namespace Papers.arxiv_2411_10904

open Matrix

variable {n : ℕ}

/-! ### Proposition 4.2 and Remark 4.3: Basis characterization of $M$-invariance -/

/-- The polydiagonal subspace $\Delta_{\mathcal{P}_c}$ is invariant under
$M \in \mathbb{R}^{n \times n}$ if and only if $c \le M b^{(k)}$ in the coloring preorder for
every $k \in K_c$. -/
theorem isMatrixInvariant_colorPolydiagonalSubspace_iff (M : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℤ) :
    IsMatrixInvariant M (colorPolydiagonalSubspace c) ↔
      ∀ k ∈ colorSet c,
        ColoringPreorder (fun i ↦ (c i : ℝ)) (M.mulVec (basisVec c k)) := by
  rw [isMatrixInvariant_iff]
  constructor
  · intro hinv k hk
    rw [← mem_colorPolydiagonalSubspace_iff_coloringPreorder]
    exact hinv (basisVec c k)
      (basisVec_mem_colorPolydiagonalSubspace c (ne_of_gt (pos_of_mem_colorSet hk)))
  · intro h v hv
    have hle : colorPolydiagonalSubspace c ≤
        (colorPolydiagonalSubspace c).comap M.mulVecLin := by
      conv_lhs => rw [← span_basisSet_eq_colorPolydiagonalSubspace c]
      rw [Submodule.span_le]
      rintro v hv
      obtain ⟨k, hk, rfl⟩ := (mem_basisSet_iff c v).mp hv
      exact (mem_colorPolydiagonalSubspace_iff_coloringPreorder c _).mpr (h k hk)
    exact hle hv

/-- Explicit three-condition characterization of matrix invariance: $\Delta_{\mathcal{P}_c}$ is
$M$-invariant if and only if for all $k \in K_c$ and $w^{(k)} = M b^{(k)}$,
(1) $c_i = c_j \implies w^{(k)}_i = w^{(k)}_j$ and
(2) $c_i = -c_j \implies w^{(k)}_i = -w^{(k)}_j$ for all distinct $i, j$, and
(3) $c_i = 0 \implies w^{(k)}_i = 0$ for all $i$. -/
theorem isMatrixInvariant_colorPolydiagonalSubspace_iff_three_conds
    (M : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℤ) :
    IsMatrixInvariant M (colorPolydiagonalSubspace c) ↔
      ∀ k ∈ colorSet c,
        let w := M.mulVec (basisVec c k)
        (∀ i j : Fin n, i ≠ j → c i = c j → w i = w j) ∧
          (∀ i j : Fin n, i ≠ j → c i = -c j → w i = -w j) ∧
          (∀ i : Fin n, c i = 0 → w i = 0) := by
  rw [isMatrixInvariant_colorPolydiagonalSubspace_iff]
  refine forall₂_congr fun k _ ↦ ?_
  rw [← mem_colorPolydiagonalSubspace_iff_coloringPreorder,
    mem_colorPolydiagonalSubspace_iff_three_conds]

private theorem colorSet_subset_Icc_n {c : Fin n → ℤ} (hc : IsColoringVec c) :
    colorSet c ⊆ Finset.Icc (1 : ℤ) (n : ℤ) := by
  intro k hk
  have hkpos := pos_of_mem_colorSet hk
  obtain ⟨i, hi⟩ := exists_eq_of_mem_colorSet hc hk
  have hle := hc.le_val_add_one i
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- For a coloring vector $c \in \mathbb{Z}^n$, the index set $K_c$ in the basis invariance test
may be replaced by $\{1, \ldots, n\}$ since $b^{(k)} = 0$ for
$k \in \{1, \ldots, n\} \setminus K_c$. -/
theorem isMatrixInvariant_colorPolydiagonalSubspace_iff_Icc_n
    (M : Matrix (Fin n) (Fin n) ℝ) {c : Fin n → ℤ} (hc : IsColoringVec c) :
    IsMatrixInvariant M (colorPolydiagonalSubspace c) ↔
      ∀ k ∈ Finset.Icc (1 : ℤ) (n : ℤ),
        ColoringPreorder (fun i ↦ (c i : ℝ)) (M.mulVec (basisVec c k)) := by
  rw [isMatrixInvariant_colorPolydiagonalSubspace_iff]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ h k (colorSet_subset_Icc_n hc hk)⟩
  by_cases hmem : k ∈ colorSet c
  · exact h k hmem
  · rw [basisVec_eq_zero_of_not_mem_colorSet c (Finset.mem_Icc.mp hk).1 hmem, Matrix.mulVec_zero,
      ← mem_colorPolydiagonalSubspace_iff_coloringPreorder]
    exact (colorPolydiagonalSubspace c).zero_mem

/-- For a coloring vector $c \in \mathbb{Z}^n$ with $n > 0$, the vector $b^{(n)}$ is non-zero if
and only if $c = (1, 2, \ldots, n)$. -/
theorem basisVec_n_ne_zero_iff {c : Fin n → ℤ} (hc : IsColoringVec c) (hn : 0 < n) :
    basisVec c (n : ℤ) ≠ 0 ↔ c = fun i : Fin n ↦ (i.val : ℤ) + 1 := by
  constructor
  · intro hne
    have hn_mem : (n : ℤ) ∈ colorSet c := by
      by_contra hnot
      exact hne (basisVec_eq_zero_of_not_mem_colorSet c (by omega) hnot)
    obtain ⟨i₀, hi₀⟩ := exists_eq_of_mem_colorSet hc hn_mem
    have hi₀_le := hc.le_val_add_one i₀
    have hdown : ∀ m : ℕ, m < n → c ⟨n - 1 - m, by omega⟩ = ((n - 1 - m : ℕ) : ℤ) + 1 := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [show (⟨n - 1 - 0, by omega⟩ : Fin n) = i₀ from Fin.ext (by dsimp; omega), hi₀]
        omega
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        obtain ⟨j, hjlt, hjc⟩ := hc.exists_lt_eq_of_eq_add_one
          (i := ⟨n - 1 - m, by omega⟩) (k := ((n - 1 - (m + 1) : ℕ) : ℤ) + 1)
          (by omega) (by rw [hprev]; omega)
        have hjle := hc.le_val_add_one j
        have hjlt' : j.val < n - 1 - m := hjlt
        rw [show (⟨n - 1 - (m + 1), by omega⟩ : Fin n) = j from Fin.ext (by dsimp; omega), hjc]
    funext i
    have hi := hdown (n - 1 - i.val) (by omega)
    rw [show (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at hi
    omega
  · intro hceq hzero
    have hi : basisVec c (n : ℤ) ⟨n - 1, by omega⟩ = 0 := congr_fun hzero ⟨n - 1, by omega⟩
    have hci : c ⟨n - 1, by omega⟩ = (n : ℤ) := by
      rw [hceq]; dsimp only; omega
    simp only [basisVec_apply, signedDelta_def, hci, ↓reduceIte] at hi
    norm_num at hi

/-- The polydiagonal subspace associated with $c = (1, 2, \ldots, n)$ is the whole space
$\mathbb{R}^n$. -/
theorem colorPolydiagonalSubspace_iota_eq_top :
    colorPolydiagonalSubspace (fun i : Fin n ↦ (i.val : ℤ) + 1) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_colorPolydiagonalSubspace_iff]
  exact ⟨fun i j hij ↦ by rw [Fin.ext (by omega : i.val = j.val)], fun _ _ hij ↦ by omega⟩

/-- For any coloring vector $c \in \mathbb{Z}^n$, $\Delta_{\mathcal{P}_c}$ is $M$-invariant if
and only if $c \le M b^{(k)}$ for all $k \in \{1, \ldots, n - 1\}$. -/
theorem isMatrixInvariant_colorPolydiagonalSubspace_iff_Ico_n
    (M : Matrix (Fin n) (Fin n) ℝ) {c : Fin n → ℤ} (hc : IsColoringVec c) :
    IsMatrixInvariant M (colorPolydiagonalSubspace c) ↔
      ∀ k ∈ Finset.Ico (1 : ℤ) (n : ℤ),
        ColoringPreorder (fun i ↦ (c i : ℝ)) (M.mulVec (basisVec c k)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isMatrixInvariant_iff]
    refine ⟨fun _ k hk ↦ by simp at hk, fun _ v hv ↦ ?_⟩
    rwa [Subsingleton.elim (M.mulVec v) v]
  · rw [isMatrixInvariant_colorPolydiagonalSubspace_iff_Icc_n M hc]
    refine ⟨fun h k hk ↦ h k (Finset.Ico_subset_Icc_self hk), fun h k hk ↦ ?_⟩
    rcases lt_or_eq_of_le (Finset.mem_Icc.mp hk).2 with hlt | rfl
    · exact h k (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hk).1, hlt⟩)
    · by_cases hbn : basisVec c (n : ℤ) = 0
      · rw [hbn, Matrix.mulVec_zero, ← mem_colorPolydiagonalSubspace_iff_coloringPreorder]
        exact (colorPolydiagonalSubspace c).zero_mem
      · rw [← mem_colorPolydiagonalSubspace_iff_coloringPreorder,
          (basisVec_n_ne_zero_iff hc hn).mp hbn, colorPolydiagonalSubspace_iota_eq_top]
        trivial

/-- For a synchrony coloring vector $c$, the sign-flip and zero invariance conditions hold
vacuously, so $M$-invariance reduces to equality on equal-color pairs. -/
theorem isMatrixInvariant_colorPolydiagonalSubspace_of_isSynchrony_iff
    (M : Matrix (Fin n) (Fin n) ℝ) {c : Fin n → ℤ} (hc : IsSynchronyColoringVec c) :
    IsMatrixInvariant M (colorPolydiagonalSubspace c) ↔
      ∀ k ∈ colorSet c, ∀ i j : Fin n, i ≠ j → c i = c j →
        M.mulVec (basisVec c k) i = M.mulVec (basisVec c k) j := by
  have hcol := ((isSynchronyColoringVec_iff_isColoringVec_and_isSynchrony c).mp hc).1
  have hpos := (isSynchronyColoringVec_iff_all_pos hcol).mp hc
  rw [isMatrixInvariant_colorPolydiagonalSubspace_iff_three_conds]
  refine ⟨fun h k hk ↦ (h k hk).1, fun h k hk ↦ ⟨h k hk, fun i j _ hij ↦ ?_, fun i hi ↦ ?_⟩⟩
  · have := hpos i; have := hpos j; omega
  · have := hpos i; omega

/-! ### Example 4.1: Equitable partitions and adjacency-matrix-invariant synchrony subspaces -/

/-- A partition $\mathcal{P}$ of the vertex set $\mathrm{Fin}\ n$ of a simple graph $G$ is
*equitable* if for any two blocks $A, B \in \mathcal{P}$, every vertex in $A$ has the same number
of $G$-neighbors in $B$. -/
def IsEquitablePartition (G : SimpleGraph (Fin n)) (P : Set (Set (Fin n))) : Prop :=
  Setoid.IsPartition P ∧
    ∀ A ∈ P, ∀ B ∈ P, ∀ i₁ ∈ A, ∀ i₂ ∈ A,
      ({j : Fin n | G.Adj i₁ j ∧ j ∈ B}).ncard = ({j : Fin n | G.Adj i₂ j ∧ j ∈ B}).ncard

theorem isEquitablePartition_def (G : SimpleGraph (Fin n)) (P : Set (Set (Fin n))) :
    IsEquitablePartition G P =
      (Setoid.IsPartition P ∧
        ∀ A ∈ P, ∀ B ∈ P, ∀ i₁ ∈ A, ∀ i₂ ∈ A,
          ({j : Fin n | G.Adj i₁ j ∧ j ∈ B}).ncard =
            ({j : Fin n | G.Adj i₂ j ∧ j ∈ B}).ncard) := by
  rfl

@[simp]
theorem isEquitablePartition_iff (G : SimpleGraph (Fin n)) (P : Set (Set (Fin n))) :
    IsEquitablePartition G P ↔
      Setoid.IsPartition P ∧
        ∀ A ∈ P, ∀ B ∈ P, ∀ i₁ ∈ A, ∀ i₂ ∈ A,
          ({j : Fin n | G.Adj i₁ j ∧ j ∈ B}).ncard =
            ({j : Fin n | G.Adj i₂ j ∧ j ∈ B}).ncard :=
  Iff.rfl

private theorem adjMatrix_mulVec_basisVec_of_pos (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {c : Fin n → ℤ} (hpos : ∀ i : Fin n, 0 < c i) {k : ℤ} (hk : 0 < k) (i : Fin n) :
    (G.adjMatrix ℝ).mulVec (basisVec c k) i =
      (({j : Fin n | G.Adj i j ∧ c j = k}).ncard : ℝ) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin n, G.adjMatrix ℝ i j * basisVec c k j =
      ∑ j : Fin n, if G.Adj i j ∧ c j = k then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [SimpleGraph.adjMatrix_apply, basisVec_apply, signedDelta_def]
    have hcj := hpos j
    have hne : k ≠ -c j := by omega
    by_cases hadj : G.Adj i j <;> by_cases hjk : c j = k
    · simp [hadj, hjk]
    · simp [hadj, hjk, Ne.symm hjk, hne]
    · simp [hadj]
    · simp [hadj]
  rw [hsum, Finset.sum_boole]
  congr 1
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext j; simp

/-- For any synchrony coloring vector $c$ of a simple graph $G$, the synchrony subspace
$\Delta_{\mathcal{P}_c}$ is invariant under the adjacency matrix of $G$ if and only if the
underlying partition $\mathcal{P}_c$ is an equitable partition of $G$. -/
theorem isMatrixInvariant_adjMatrix_iff_isEquitablePartition
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {c : Fin n → ℤ} (hc : IsSynchronyColoringVec c) :
    IsMatrixInvariant (G.adjMatrix ℝ) (colorPolydiagonalSubspace c) ↔
      IsEquitablePartition G (colorParts c) := by
  have hcol := ((isSynchronyColoringVec_iff_isColoringVec_and_isSynchrony c).mp hc).1
  have hpos := (isSynchronyColoringVec_iff_all_pos hcol).mp hc
  rw [isMatrixInvariant_colorPolydiagonalSubspace_of_isSynchrony_iff (G.adjMatrix ℝ) hc,
    isEquitablePartition_iff]
  constructor
  · intro hinv
    refine ⟨isPartition_colorParts c, ?_⟩
    intro A hA B hB i₁ hi₁ i₂ hi₂
    obtain ⟨a, rfl⟩ := (mem_colorParts_iff c A).mp hA
    obtain ⟨b, rfl⟩ := (mem_colorParts_iff c B).mp hB
    rw [mem_colorClass_iff] at hi₁ hi₂
    by_cases heq : i₁ = i₂
    · rw [heq]
    · have hcb_pos := hpos b
      have hcb_mem : c b ∈ colorSet c :=
        (mem_colorSet_iff c (c b)).mpr ⟨by omega, b, abs_of_pos hcb_pos⟩
      have hmul := hinv (c b) hcb_mem i₁ i₂ heq (by omega)
      rw [adjMatrix_mulVec_basisVec_of_pos G hpos hcb_pos i₁,
        adjMatrix_mulVec_basisVec_of_pos G hpos hcb_pos i₂] at hmul
      have hnat := Nat.cast_inj.mp hmul
      convert hnat using 2 <;> ext j <;> simp [mem_colorClass_iff, eq_comm]
  · rintro ⟨_, heq⟩ k hk i₁ i₂ _ hci
    have hkpos := pos_of_mem_colorSet hk
    obtain ⟨b, hb⟩ := exists_eq_of_mem_colorSet hcol hk
    rw [adjMatrix_mulVec_basisVec_of_pos G hpos hkpos i₁,
      adjMatrix_mulVec_basisVec_of_pos G hpos hkpos i₂]
    congr 1
    have hcard := heq (colorClass c i₁) ((mem_colorParts_iff c _).mpr ⟨i₁, rfl⟩)
      (colorClass c b) ((mem_colorParts_iff c _).mpr ⟨b, rfl⟩)
      i₁ (mem_colorClass_self c i₁) i₂ ((mem_colorClass_iff c i₁ i₂).mpr hci)
    convert hcard using 2 <;> ext j <;> simp [mem_colorClass_iff, hb, eq_comm]

/-! ### Remark 4.4: Coloring preorder and reverse-inclusion complete lattice -/

/-- The coloring preorder $c^{(1)} \le c^{(2)}$ corresponds to reverse inclusion
$\Delta_{\mathcal{P}_{c^{(2)}}} \le \Delta_{\mathcal{P}_{c^{(1)}}}$ of the associated
polydiagonal subspaces. -/
theorem coloringPreorder_iff_subspace_le (c₁ c₂ : Fin n → ℤ) :
    ColoringPreorder c₁ c₂ ↔ colorPolydiagonalSubspace c₂ ≤ colorPolydiagonalSubspace c₁ := by
  constructor
  · intro h x hx
    rw [mem_colorPolydiagonalSubspace_iff_three_conds] at hx ⊢
    rw [coloringPreorder_iff] at h
    exact ⟨fun i j hne hij ↦ hx.1 i j hne (h.1 i j hne hij),
      fun i j hne hij ↦ hx.2.1 i j hne (h.2.1 i j hne hij),
      fun i hi ↦ hx.2.2 i (h.2.2 i hi)⟩
  · intro hle
    have hc₂_mem : (fun i : Fin n ↦ (c₂ i : ℝ)) ∈ colorPolydiagonalSubspace c₂ :=
      (mem_colorPolydiagonalSubspace_iff c₂ _).mpr
        ⟨fun i j hij ↦ by exact_mod_cast hij, fun i j hij ↦ by exact_mod_cast hij⟩
    have hc₂_in := (mem_colorPolydiagonalSubspace_iff_three_conds c₁ _).mp (hle hc₂_mem)
    rw [coloringPreorder_iff]
    refine ⟨fun i j hne hij ↦ Int.cast_inj.mp (hc₂_in.1 i j hne hij),
      fun i j hne hij ↦ by exact_mod_cast hc₂_in.2.1 i j hne hij,
      fun i hi ↦ Int.cast_eq_zero.mp (hc₂_in.2.2 i hi)⟩

/-- Reflexivity of `ColoringPreorder`. -/
theorem coloringPreorder_refl {R : Type*} [Neg R] [Zero R] (c : Fin n → R) :
    ColoringPreorder c c := by
  rw [coloringPreorder_iff]
  exact ⟨fun _ _ _ h ↦ h, fun _ _ _ h ↦ h, fun _ h ↦ h⟩

/-- Transitivity of `ColoringPreorder`. -/
theorem coloringPreorder_trans {R : Type*} [Neg R] [Zero R] {c₁ c₂ c₃ : Fin n → R}
    (h₁₂ : ColoringPreorder c₁ c₂) (h₂₃ : ColoringPreorder c₂ c₃) :
    ColoringPreorder c₁ c₃ := by
  rw [coloringPreorder_iff] at h₁₂ h₂₃ ⊢
  exact ⟨fun i j hne hij ↦ h₂₃.1 i j hne (h₁₂.1 i j hne hij),
    fun i j hne hij ↦ h₂₃.2.1 i j hne (h₁₂.2.1 i j hne hij),
    fun i hi ↦ h₂₃.2.2 i (h₁₂.2.2 i hi)⟩

/-- Antisymmetry of `ColoringPreorder` on coloring vectors. -/
theorem coloringPreorder_antisymm {c₁ c₂ : Fin n → ℤ}
    (hc₁ : IsColoringVec c₁) (hc₂ : IsColoringVec c₂)
    (h₁₂ : ColoringPreorder c₁ c₂) (h₂₁ : ColoringPreorder c₂ c₁) :
    c₁ = c₂ := by
  have heq : colorPolydiagonalSubspace c₁ = colorPolydiagonalSubspace c₂ :=
    le_antisymm ((coloringPreorder_iff_subspace_le c₂ c₁).mp h₂₁)
      ((coloringPreorder_iff_subspace_le c₁ c₂).mp h₁₂)
  rw [← polydiagonalSubspace_taggedPartitionOfVec c₁,
    ← polydiagonalSubspace_taggedPartitionOfVec c₂] at heq
  exact taggedPartitionOfVec_injective hc₁ hc₂ (polydiagonalSubspace_injective heq)

private def subspaceClass (W : Submodule ℝ (Fin n → ℝ)) (i : Fin n) : Set (Fin n) :=
  {j : Fin n | ∀ x ∈ W, x i = x j}

private def subspaceClassStar (W : Submodule ℝ (Fin n → ℝ)) (i : Fin n) : Set (Fin n) :=
  {j : Fin n | ∀ x ∈ W, x j = -x i}

private def subspaceStar (W : Submodule ℝ (Fin n → ℝ)) (A : Set (Fin n)) : Set (Fin n) :=
  {j : Fin n | A ∈ Set.range (subspaceClass W) ∧ ∃ i ∈ A, ∀ x ∈ W, x j = -x i}

private theorem subspaceClass_eq_iff (W : Submodule ℝ (Fin n → ℝ)) (i j : Fin n) :
    subspaceClass W i = subspaceClass W j ↔ ∀ x ∈ W, x i = x j := by
  constructor
  · intro h x hx
    have hj : j ∈ subspaceClass W i := by rw [h]; intro _ _; rfl
    exact hj x hx
  · intro h
    ext k
    exact ⟨fun hk x hx ↦ by rw [← h x hx, hk x hx], fun hk x hx ↦ by rw [h x hx, hk x hx]⟩

private theorem subspaceStar_subspaceClass (W : Submodule ℝ (Fin n → ℝ)) (i : Fin n) :
    subspaceStar W (subspaceClass W i) = subspaceClassStar W i := by
  ext j
  refine ⟨fun ⟨_, k, hk, hjk⟩ x hx ↦ by rw [hjk x hx, hk x hx],
    fun h ↦ ⟨⟨i, rfl⟩, i, fun _ _ ↦ rfl, h⟩⟩

private theorem subspaceClassStar_eq_subspaceClass (W : Submodule ℝ (Fin n → ℝ)) {i j : Fin n}
    (hij : ∀ x ∈ W, x j = -x i) : subspaceClassStar W i = subspaceClass W j := by
  ext k
  exact ⟨fun hk x hx ↦ by rw [hij x hx, hk x hx], fun hk x hx ↦ by rw [← hij x hx, ← hk x hx]⟩

private def taggedPartitionOfSubspace (W : Submodule ℝ (Fin n → ℝ)) : TaggedPartition n where
  parts := Set.range (subspaceClass W)
  isPartition := by
    refine ⟨?_, fun i ↦ ⟨subspaceClass W i, ⟨⟨i, rfl⟩, fun _ _ ↦ rfl⟩, ?_⟩⟩
    · rintro ⟨i, hi⟩
      have : i ∈ (∅ : Set (Fin n)) := by rw [← hi]; intro _ _; rfl
      exact Set.notMem_empty i this
    · rintro _ ⟨⟨j, rfl⟩, hij⟩
      exact (subspaceClass_eq_iff W j i).mpr hij
  dom := {A ∈ Set.range (subspaceClass W) | (subspaceStar W A).Nonempty}
  dom_subset := fun _ h ↦ h.1
  star := subspaceStar W
  star_mem := by
    rintro _ ⟨⟨i, rfl⟩, j, hj⟩
    rw [subspaceStar_subspaceClass] at hj ⊢
    rw [subspaceClassStar_eq_subspaceClass W hj]
    exact ⟨⟨j, rfl⟩, i, by rw [subspaceStar_subspaceClass]; intro x hx; have := hj x hx; linarith⟩
  star_involutive := by
    rintro _ ⟨⟨i, rfl⟩, j, hj⟩
    rw [subspaceStar_subspaceClass] at hj ⊢
    rw [subspaceClassStar_eq_subspaceClass W hj, subspaceStar_subspaceClass]
    exact subspaceClassStar_eq_subspaceClass W fun x hx ↦ by have := hj x hx; linarith
  star_outside := by
    intro A hA
    by_cases hp : A ∈ Set.range (subspaceClass W)
    · exact Set.not_nonempty_iff_eq_empty.mp fun hne ↦ hA ⟨hp, hne⟩
    · ext j; simp [subspaceStar, hp]
  at_most_one_fixed := by
    rintro _ ⟨⟨i, rfl⟩, _⟩ _ ⟨⟨j, rfl⟩, _⟩ hA hB
    rw [subspaceStar_subspaceClass] at hA hB
    have hi : i ∈ subspaceClassStar W i := by rw [hA]; intro _ _; rfl
    have hj : j ∈ subspaceClassStar W j := by rw [hB]; intro _ _; rfl
    rw [subspaceClass_eq_iff]
    intro x hx
    have := hi x hx; have := hj x hx; linarith

private theorem taggedPartitionOfSubspace_classOf (W : Submodule ℝ (Fin n → ℝ)) (i : Fin n) :
    (taggedPartitionOfSubspace W).classOf i = subspaceClass W i :=
  (taggedPartitionOfSubspace W).classOf_eq_of_mem ⟨i, rfl⟩ (fun _ _ ↦ rfl)

/-- Any arbitrary intersection (`sInf`) of polydiagonal subspaces of $\mathbb{R}^n$ is again a
polydiagonal subspace. -/
theorem isPolydiagonalSubspace_sInf {S : Set (Submodule ℝ (Fin n → ℝ))}
    (hS : ∀ V ∈ S, IsPolydiagonalSubspace V) :
    IsPolydiagonalSubspace (sInf S) := by
  let W := sInf S
  rw [isPolydiagonalSubspace_iff]
  refine ⟨taggedPartitionOfSubspace W, le_antisymm ?_ ?_⟩
  · intro x hx
    rw [mem_polydiagonalSubspace_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [taggedPartitionOfSubspace_classOf, taggedPartitionOfSubspace_classOf,
        subspaceClass_eq_iff] at hij
      exact hij x hx
    · rw [taggedPartitionOfSubspace_classOf, taggedPartitionOfSubspace_classOf] at hij
      change subspaceStar W (subspaceClass W i) = subspaceClass W j at hij
      rw [subspaceStar_subspaceClass] at hij
      have hj : j ∈ subspaceClassStar W i := by rw [hij]; intro _ _; rfl
      have := hj x hx; linarith
  · refine le_sInf fun V hV ↦ ?_
    obtain ⟨Q, rfl⟩ := (isPolydiagonalSubspace_iff V).mp (hS V hV)
    intro y hy
    rw [mem_polydiagonalSubspace_iff] at hy ⊢
    refine ⟨fun i j hij ↦ hy.1 i j ?_, fun i j hij ↦ hy.2 i j ?_⟩
    · rw [taggedPartitionOfSubspace_classOf, taggedPartitionOfSubspace_classOf,
        subspaceClass_eq_iff]
      exact fun x hx ↦ ((mem_polydiagonalSubspace_iff Q x).mp (sInf_le hV hx)).1 i j hij
    · rw [taggedPartitionOfSubspace_classOf, taggedPartitionOfSubspace_classOf]
      change subspaceStar W (subspaceClass W i) = subspaceClass W j
      rw [subspaceStar_subspaceClass]
      refine subspaceClassStar_eq_subspaceClass W fun x hx ↦ ?_
      have := ((mem_polydiagonalSubspace_iff Q x).mp (sInf_le hV hx)).2 i j hij
      linarith

/-- The intersection of two polydiagonal subspaces is a polydiagonal subspace. -/
theorem isPolydiagonalSubspace_inf {V₁ V₂ : Submodule ℝ (Fin n → ℝ)}
    (h₁ : IsPolydiagonalSubspace V₁) (h₂ : IsPolydiagonalSubspace V₂) :
    IsPolydiagonalSubspace (V₁ ⊓ V₂) := by
  have hS : ∀ V ∈ ({V₁, V₂} : Set (Submodule ℝ (Fin n → ℝ))), IsPolydiagonalSubspace V := by
    rintro V (rfl | rfl) <;> assumption
  simpa only [sInf_pair] using isPolydiagonalSubspace_sInf hS

/-- The whole space $\top = \mathbb{R}^n$ is a polydiagonal subspace. -/
theorem isPolydiagonalSubspace_top :
    IsPolydiagonalSubspace (⊤ : Submodule ℝ (Fin n → ℝ)) := by
  rw [isPolydiagonalSubspace_iff]
  exact ⟨taggedPartitionOfVec (fun i : Fin n ↦ (i.val : ℤ) + 1),
    by rw [polydiagonalSubspace_taggedPartitionOfVec, colorPolydiagonalSubspace_iota_eq_top]⟩

/-- The zero subspace $\bot = \{0\} \le \mathbb{R}^n$ is a polydiagonal subspace. -/
theorem isPolydiagonalSubspace_bot :
    IsPolydiagonalSubspace (⊥ : Submodule ℝ (Fin n → ℝ)) := by
  rw [isPolydiagonalSubspace_iff]
  refine ⟨taggedPartitionOfVec (0 : Fin n → ℤ), ?_⟩
  rw [polydiagonalSubspace_taggedPartitionOfVec, eq_comm, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  exact funext fun i ↦ ((mem_colorPolydiagonalSubspace_iff_three_conds 0 x).mp hx).2.2 i rfl

/-- Any arbitrary intersection of $M$-invariant subspaces is $M$-invariant. -/
theorem isMatrixInvariant_sInf {M : Matrix (Fin n) (Fin n) ℝ}
    {S : Set (Submodule ℝ (Fin n → ℝ))} (hS : ∀ V ∈ S, IsMatrixInvariant M V) :
    IsMatrixInvariant M (sInf S) := by
  rw [isMatrixInvariant_iff]
  intro v hv
  exact Submodule.mem_sInf.mpr fun V hV ↦
    (isMatrixInvariant_iff M V).mp (hS V hV) v (Submodule.mem_sInf.mp hv V hV)

/-- The intersection of two $M$-invariant subspaces is $M$-invariant. -/
theorem isMatrixInvariant_inf {M : Matrix (Fin n) (Fin n) ℝ}
    {V₁ V₂ : Submodule ℝ (Fin n → ℝ)}
    (h₁ : IsMatrixInvariant M V₁) (h₂ : IsMatrixInvariant M V₂) :
    IsMatrixInvariant M (V₁ ⊓ V₂) := by
  rw [isMatrixInvariant_iff] at h₁ h₂ ⊢
  exact fun v hv ↦ ⟨h₁ v hv.1, h₂ v hv.2⟩

/-- The whole space $\mathbb{R}^n$ is invariant under every matrix $M$. -/
theorem isMatrixInvariant_top (M : Matrix (Fin n) (Fin n) ℝ) :
    IsMatrixInvariant M ⊤ := by
  rw [isMatrixInvariant_iff]
  exact fun _ _ ↦ trivial

/-- The zero subspace $\{0\}$ is invariant under every matrix $M$. -/
theorem isMatrixInvariant_bot (M : Matrix (Fin n) (Fin n) ℝ) :
    IsMatrixInvariant M ⊥ := by
  rw [isMatrixInvariant_iff]
  intro v hv
  rw [Submodule.mem_bot] at hv ⊢
  rw [hv, Matrix.mulVec_zero]

/-- An $M$-invariant polydiagonal subspace of $\mathbb{R}^n$, ordered by reverse inclusion. -/
@[ext]
structure InvariantPolydiagonal (M : Matrix (Fin n) (Fin n) ℝ) where
  /-- The underlying polydiagonal subspace $V \le \mathbb{R}^n$. -/
  subspace : Submodule ℝ (Fin n → ℝ)
  /-- Witness that $V$ is a polydiagonal subspace. -/
  isPolydiagonal : IsPolydiagonalSubspace subspace
  /-- Witness that $V$ is invariant under $M$. -/
  isMatrixInvariant : IsMatrixInvariant M subspace

/-- Complete lattice structure on the $M$-invariant polydiagonal subspaces ordered by reverse
inclusion ($V_1 \le V_2 \iff V_2 \subseteq V_1$): joins are subspace intersections,
$\bot = \mathbb{R}^n$, and $\top = \{0\}$. -/
noncomputable instance instCompleteLatticeInvariantPolydiagonal (M : Matrix (Fin n) (Fin n) ℝ) :
    CompleteLattice (InvariantPolydiagonal M) where
  le V₁ V₂ := V₂.subspace ≤ V₁.subspace
  le_refl _ := le_refl _
  le_trans _ _ _ h₁₂ h₂₃ := le_trans h₂₃ h₁₂
  le_antisymm _ _ h₁₂ h₂₁ := InvariantPolydiagonal.ext (le_antisymm h₂₁ h₁₂)
  sup V₁ V₂ := ⟨V₁.subspace ⊓ V₂.subspace,
    isPolydiagonalSubspace_inf V₁.isPolydiagonal V₂.isPolydiagonal,
    isMatrixInvariant_inf V₁.isMatrixInvariant V₂.isMatrixInvariant⟩
  le_sup_left _ _ := inf_le_left
  le_sup_right _ _ := inf_le_right
  sup_le _ _ _ h₁ h₂ := le_inf h₁ h₂
  inf V₁ V₂ :=
    let S := {W : Submodule ℝ (Fin n → ℝ) |
      IsPolydiagonalSubspace W ∧ IsMatrixInvariant M W ∧ V₁.subspace ⊔ V₂.subspace ≤ W}
    ⟨sInf S, isPolydiagonalSubspace_sInf (fun _ h ↦ h.1),
      isMatrixInvariant_sInf (fun _ h ↦ h.2.1)⟩
  inf_le_left _ _ := le_trans le_sup_left (le_sInf fun _ h ↦ h.2.2)
  inf_le_right _ _ := le_trans le_sup_right (le_sInf fun _ h ↦ h.2.2)
  le_inf W _ _ h₁ h₂ := sInf_le ⟨W.isPolydiagonal, W.isMatrixInvariant, sup_le h₁ h₂⟩
  sSup T :=
    ⟨sInf (InvariantPolydiagonal.subspace '' T),
      isPolydiagonalSubspace_sInf (by rintro _ ⟨V, _, rfl⟩; exact V.isPolydiagonal),
      isMatrixInvariant_sInf (by rintro _ ⟨V, _, rfl⟩; exact V.isMatrixInvariant)⟩
  isLUB_sSup T :=
    ⟨fun V hV ↦ by
      change sInf _ ≤ V.subspace
      exact sInf_le (Set.mem_image_of_mem _ hV),
     fun U hU ↦ by
      change U.subspace ≤ sInf _
      exact le_sInf (by rintro _ ⟨V, hV, rfl⟩; exact hU hV)⟩
  sInf T :=
    let S := {W : Submodule ℝ (Fin n → ℝ) |
      IsPolydiagonalSubspace W ∧ IsMatrixInvariant M W ∧ ∀ V ∈ T, V.subspace ≤ W}
    ⟨sInf S, isPolydiagonalSubspace_sInf (fun _ h ↦ h.1),
      isMatrixInvariant_sInf (fun _ h ↦ h.2.1)⟩
  isGLB_sInf T :=
    ⟨fun V hV ↦ by
      change V.subspace ≤ sInf _
      exact le_sInf (by rintro W ⟨_, _, hW⟩; exact hW V hV),
     fun L hL ↦ by
      change sInf _ ≤ L.subspace
      exact sInf_le ⟨L.isPolydiagonal, L.isMatrixInvariant, fun V hV ↦ hL hV⟩⟩
  top := ⟨⊥, isPolydiagonalSubspace_bot, isMatrixInvariant_bot M⟩
  le_top _ := bot_le
  bot := ⟨⊤, isPolydiagonalSubspace_top, isMatrixInvariant_top M⟩
  bot_le _ := le_top

@[simp]
theorem InvariantPolydiagonal.le_iff {M : Matrix (Fin n) (Fin n) ℝ}
    (V₁ V₂ : InvariantPolydiagonal M) :
    V₁ ≤ V₂ ↔ V₂.subspace ≤ V₁.subspace := by
  rfl

@[simp]
theorem InvariantPolydiagonal.sup_subspace {M : Matrix (Fin n) (Fin n) ℝ}
    (V₁ V₂ : InvariantPolydiagonal M) :
    (V₁ ⊔ V₂).subspace = V₁.subspace ⊓ V₂.subspace := by
  rfl

@[simp]
theorem InvariantPolydiagonal.bot_subspace (M : Matrix (Fin n) (Fin n) ℝ) :
    (⊥ : InvariantPolydiagonal M).subspace = ⊤ := by
  rfl

@[simp]
theorem InvariantPolydiagonal.top_subspace (M : Matrix (Fin n) (Fin n) ℝ) :
    (⊤ : InvariantPolydiagonal M).subspace = ⊥ := by
  rfl

/-- Constructor mapping an $M$-invariant coloring vector to the corresponding element of the
complete lattice `InvariantPolydiagonal M`. -/
def InvariantPolydiagonal.ofColoringVec {M : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℤ}
    (hinv : IsMatrixInvariant M (colorPolydiagonalSubspace c)) : InvariantPolydiagonal M where
  subspace := colorPolydiagonalSubspace c
  isPolydiagonal := (isPolydiagonalSubspace_iff _).mpr
    ⟨taggedPartitionOfVec c, (polydiagonalSubspace_taggedPartitionOfVec c).symm⟩
  isMatrixInvariant := hinv

@[simp]
theorem InvariantPolydiagonal.ofColoringVec_subspace {M : Matrix (Fin n) (Fin n) ℝ}
    {c : Fin n → ℤ} (hinv : IsMatrixInvariant M (colorPolydiagonalSubspace c)) :
    (InvariantPolydiagonal.ofColoringVec hinv).subspace = colorPolydiagonalSubspace c := by
  rfl

/-- On $M$-invariant coloring vectors, the reverse-inclusion order on `InvariantPolydiagonal M`
coincides with `ColoringPreorder`. -/
theorem InvariantPolydiagonal.ofColoringVec_le_iff {M : Matrix (Fin n) (Fin n) ℝ}
    {c₁ c₂ : Fin n → ℤ}
    (h₁ : IsMatrixInvariant M (colorPolydiagonalSubspace c₁))
    (h₂ : IsMatrixInvariant M (colorPolydiagonalSubspace c₂)) :
    InvariantPolydiagonal.ofColoringVec h₁ ≤ InvariantPolydiagonal.ofColoringVec h₂ ↔
      ColoringPreorder c₁ c₂ := by
  rw [InvariantPolydiagonal.le_iff, InvariantPolydiagonal.ofColoringVec_subspace,
    InvariantPolydiagonal.ofColoringVec_subspace]
  exact (coloringPreorder_iff_subspace_le c₁ c₂).symm

/-! ### Section 5 and Section 6: Constraint satisfaction problem equivalences -/

private theorem map_intCast_mulVec_basisVec (M : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ)
    (k : ℤ) (i : Fin n) :
    (M.map (Int.cast : ℤ → ℝ)).mulVec (basisVec c k) i =
      ((M.mulVec (basisVecInt c k) i : ℤ) : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← basisVec_eq_cast]
  push_cast
  rfl

private theorem coloringPreorder_int_iff_lt (c w : Fin n → ℤ) :
    ColoringPreorder (fun i ↦ (c i : ℝ)) (fun i ↦ (w i : ℝ)) ↔
      (∀ i : Fin n, c i = 0 → w i = 0) ∧
        (∀ i j : Fin n, j < i → c i = c j → w i = w j) ∧
        (∀ i j : Fin n, j < i → c i = -c j → w i = -w j) := by
  rw [coloringPreorder_iff]
  simp only [← Int.cast_neg, Int.cast_inj, Int.cast_eq_zero]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦
    ⟨h3, fun i j hij ↦ h1 i j (ne_of_gt hij), fun i j hij ↦ h2 i j (ne_of_gt hij)⟩,
    fun ⟨h3, h1, h2⟩ ↦ ⟨fun i j hne hij ↦ ?_, fun i j hne hij ↦ ?_, h3⟩⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (h1 j i hlt hij.symm).symm
    · exact h1 i j hgt hij
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h2 j i hlt (by omega); omega
    · exact h2 i j hgt hij

/-- Correctness of the constraint satisfaction problem: a vector $c \in \mathbb{Z}^n$ satisfies
`SatisfiesCSP M c` if and only if $c$ is a coloring vector and $\Delta_{\mathcal{P}_c}$ is
invariant under $M$. -/
theorem satisfiesCSP_iff_isColoringVec_and_isMatrixInvariant
    (M : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) :
    SatisfiesCSP M c ↔
      IsColoringVec c ∧
        IsMatrixInvariant (M.map (Int.cast : ℤ → ℝ)) (colorPolydiagonalSubspace c) := by
  rw [satisfiesCSP_iff, ← and_assoc, ← isColoringVec_iff_bounds_and_prefixMax]
  refine and_congr_right fun hc ↦ ?_
  rw [isMatrixInvariant_colorPolydiagonalSubspace_iff_Ico_n _ hc]
  refine forall₂_congr fun k _ ↦ ?_
  rw [show (M.map (Int.cast : ℤ → ℝ)).mulVec (basisVec c k) =
      fun i ↦ ((M.mulVec (basisVecInt c k) i : ℤ) : ℝ) from
        funext (map_intCast_mulVec_basisVec M c k), coloringPreorder_int_iff_lt]

/-- The CPMpy constraint satisfaction problem formulation using the disjunctive coloring-vector
characterization `IsColoringVecAlt` and quantifying over $k \in \{1, \ldots, n - 1\}$ inside each
invariance implication. -/
def SatisfiesCPMpyCSP (M : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) : Prop :=
  IsColoringVecAlt c ∧
    (∀ i : Fin n, c i = 0 → ∀ k ∈ Finset.Ico (1 : ℤ) (n : ℤ),
      M.mulVec (basisVecInt c k) i = 0) ∧
    (∀ i j : Fin n, j < i → c i = c j → ∀ k ∈ Finset.Ico (1 : ℤ) (n : ℤ),
      M.mulVec (basisVecInt c k) i = M.mulVec (basisVecInt c k) j) ∧
    (∀ i j : Fin n, j < i → c i = -c j → ∀ k ∈ Finset.Ico (1 : ℤ) (n : ℤ),
      M.mulVec (basisVecInt c k) i = -M.mulVec (basisVecInt c k) j)

theorem satisfiesCPMpyCSP_def (M : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) :
    SatisfiesCPMpyCSP M c =
      (IsColoringVecAlt c ∧
        (∀ i : Fin n, c i = 0 → ∀ k ∈ Finset.Ico (1 : ℤ) (n : ℤ),
          M.mulVec (basisVecInt c k) i = 0) ∧
        (∀ i j : Fin n, j < i → c i = c j → ∀ k ∈ Finset.Ico (1 : ℤ) (n : ℤ),
          M.mulVec (basisVecInt c k) i = M.mulVec (basisVecInt c k) j) ∧
        (∀ i j : Fin n, j < i → c i = -c j → ∀ k ∈ Finset.Ico (1 : ℤ) (n : ℤ),
          M.mulVec (basisVecInt c k) i = -M.mulVec (basisVecInt c k) j)) := by
  rfl

@[simp]
theorem satisfiesCPMpyCSP_iff (M : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) :
    SatisfiesCPMpyCSP M c ↔
      IsColoringVecAlt c ∧
        (∀ i : Fin n, c i = 0 → ∀ k ∈ Finset.Ico (1 : ℤ) (n : ℤ),
          M.mulVec (basisVecInt c k) i = 0) ∧
        (∀ i j : Fin n, j < i → c i = c j → ∀ k ∈ Finset.Ico (1 : ℤ) (n : ℤ),
          M.mulVec (basisVecInt c k) i = M.mulVec (basisVecInt c k) j) ∧
        (∀ i j : Fin n, j < i → c i = -c j → ∀ k ∈ Finset.Ico (1 : ℤ) (n : ℤ),
          M.mulVec (basisVecInt c k) i = -M.mulVec (basisVecInt c k) j) :=
  Iff.rfl

/-- Logical equivalence between the CPMpy formulation and `SatisfiesCSP`. -/
theorem satisfiesCPMpyCSP_iff_satisfiesCSP (M : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) :
    SatisfiesCPMpyCSP M c ↔ SatisfiesCSP M c := by
  rw [satisfiesCPMpyCSP_iff, satisfiesCSP_iff, ← isColoringVec_iff_isColoringVecAlt]
  conv_rhs => rw [← and_assoc, ← isColoringVec_iff_bounds_and_prefixMax]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨h0, h1, h2⟩ k hk ↦ ⟨fun i hi ↦ h0 i hi k hk,
      fun i j hij hci ↦ h1 i j hij hci k hk, fun i j hij hci ↦ h2 i j hij hci k hk⟩,
     fun h ↦ ⟨fun i hi k hk ↦ (h k hk).1 i hi,
      fun i j hij hci k hk ↦ (h k hk).2.1 i j hij hci,
      fun i j hij hci k hk ↦ (h k hk).2.2 i j hij hci⟩⟩

/-- Non-zero scalar multiples of a matrix $M$ have the same invariant subspaces. -/
theorem isMatrixInvariant_smul_iff (M : Matrix (Fin n) (Fin n) ℝ)
    (V : Submodule ℝ (Fin n → ℝ)) {a : ℝ} (ha : a ≠ 0) :
    IsMatrixInvariant (a • M) V ↔ IsMatrixInvariant M V := by
  rw [isMatrixInvariant_iff, isMatrixInvariant_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ by rw [Matrix.smul_mulVec]; exact V.smul_mem a (h v hv)⟩
  have hmem : a • M.mulVec v ∈ V := by simpa only [Matrix.smul_mulVec] using h v hv
  simpa only [inv_smul_smul₀ ha] using V.smul_mem a⁻¹ hmem

/-- Clearing denominators: every rational matrix $M \in \mathbb{Q}^{n \times n}$ has the exact
same invariant subspaces over $\mathbb{R}$ as an integer matrix $N \in \mathbb{Z}^{n \times n}$. -/
theorem exists_intMatrix_isMatrixInvariant_iff (M : Matrix (Fin n) (Fin n) ℚ) :
    ∃ N : Matrix (Fin n) (Fin n) ℤ, ∀ V : Submodule ℝ (Fin n → ℝ),
      IsMatrixInvariant (M.map (Rat.cast : ℚ → ℝ)) V ↔
        IsMatrixInvariant (N.map (Int.cast : ℤ → ℝ)) V := by
  let D : ℕ := ∏ i : Fin n, ∏ j : Fin n, (M i j).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ (M i j).pos
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  let N : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j ↦ (M i j).num * ((D / (M i j).den : ℕ) : ℤ)
  refine ⟨N, fun V ↦ ?_⟩
  have hN_eq : N.map (Int.cast : ℤ → ℝ) = (D : ℝ) • M.map (Rat.cast : ℚ → ℝ) := by
    ext i j
    simp only [N, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hdvd_D : (M i j).den ∣ D :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j' ↦ (M i j').den) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun i' ↦ ∏ j' : Fin n, (M i' j').den) (Finset.mem_univ i))
    have hD_cast : ((M i j).den : ℝ) * ((D / (M i j).den : ℕ) : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd_D
    have hden_ne : ((M i j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (M i j).pos)
    rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast]
    field_simp [hden_ne]
    rw [← hD_cast]
    ring
  rw [hN_eq, isMatrixInvariant_smul_iff _ V hD_ne]

/-- Generalization to a non-empty collection of integer matrices: a vector $c \in \mathbb{Z}^n$
satisfies `SatisfiesCSP (M α) c` for all $\alpha$ if and only if $c$ is a coloring vector and
$\Delta_{\mathcal{P}_c}$ is invariant under every $M_\alpha$. -/
theorem satisfiesCSP_family_iff {ι : Type*} [Nonempty ι]
    (M : ι → Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) :
    (∀ α : ι, SatisfiesCSP (M α) c) ↔
      IsColoringVec c ∧
        ∀ α : ι, IsMatrixInvariant ((M α).map (Int.cast : ℤ → ℝ))
          (colorPolydiagonalSubspace c) := by
  simp only [satisfiesCSP_iff_isColoringVec_and_isMatrixInvariant]
  refine ⟨fun h ↦ ?_, fun ⟨hc, hinv⟩ α ↦ ⟨hc, hinv α⟩⟩
  obtain ⟨α₀⟩ := ‹Nonempty ι›
  exact ⟨(h α₀).1, fun α ↦ (h α).2⟩

/-- Collection-of-matrices CSP equivalence without assuming non-emptiness of the index type. -/
theorem isColoringVec_and_forall_isMatrixInvariant_iff {ι : Type*}
    (M : ι → Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) :
    (IsColoringVec c ∧
      ∀ α : ι, IsMatrixInvariant ((M α).map (Int.cast : ℤ → ℝ))
        (colorPolydiagonalSubspace c)) ↔
      IsColoringVec c ∧ ∀ α : ι, SatisfiesCSP (M α) c := by
  simp only [satisfiesCSP_iff_isColoringVec_and_isMatrixInvariant]
  exact ⟨fun ⟨hc, hinv⟩ ↦ ⟨hc, fun α ↦ ⟨hc, hinv α⟩⟩, fun ⟨hc, h⟩ ↦ ⟨hc, fun α ↦ (h α).2⟩⟩

/-- Zero-matrix specialization: solving the CSP for $M = 0$ enumerates exactly the coloring
vectors in $\mathbb{Z}^n$. -/
theorem satisfiesCSP_zero_iff (c : Fin n → ℤ) :
    SatisfiesCSP (0 : Matrix (Fin n) (Fin n) ℤ) c ↔ IsColoringVec c := by
  rw [satisfiesCSP_iff_isColoringVec_and_isMatrixInvariant]
  refine and_iff_left ?_
  rw [isMatrixInvariant_iff]
  intro v _
  have h0 : (0 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) = 0 := by ext i j; simp
  rw [h0, Matrix.zero_mulVec]
  exact (colorPolydiagonalSubspace c).zero_mem

/-! ### Dowling-number enumeration of coloring vectors (Section 5, Table 1) -/

/-- Refined Dowling triangle $T(n, d)$ counting coloring vectors in $\mathbb{Z}^n$ with
color dimension $d = |K_c|$. -/
def dowlingTriangle : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => dowlingTriangle n 0
  | n + 1, d + 1 => (2 * (d + 1) + 1) * dowlingTriangle n (d + 1) + dowlingTriangle n d

@[simp]
theorem dowlingTriangle_zero_zero : dowlingTriangle 0 0 = 1 := by rfl

@[simp]
theorem dowlingTriangle_zero_succ (d : ℕ) : dowlingTriangle 0 (d + 1) = 0 := by rfl

@[simp]
theorem dowlingTriangle_succ_zero (n : ℕ) :
    dowlingTriangle (n + 1) 0 = dowlingTriangle n 0 := by rfl

@[simp]
theorem dowlingTriangle_succ_succ (n d : ℕ) :
    dowlingTriangle (n + 1) (d + 1) =
      (2 * (d + 1) + 1) * dowlingTriangle n (d + 1) + dowlingTriangle n d := by rfl

/-- The $n$-th Dowling number $p_n$, equal to the number of coloring vectors in $\mathbb{Z}^n$. -/
def dowlingNumber (n : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (n + 1), dowlingTriangle n d

theorem dowlingNumber_def (n : ℕ) :
    dowlingNumber n = ∑ d ∈ Finset.range (n + 1), dowlingTriangle n d := by rfl

private theorem dowlingTriangle_zero_col (n : ℕ) : dowlingTriangle n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem finite_isColoringVec (n : ℕ) :
    Finite {c : Fin n → ℤ // IsColoringVec c} := by
  let f : {c : Fin n → ℤ // IsColoringVec c} →
      (Fin n → {x : ℤ // x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)}) :=
    fun c i ↦ ⟨c.1 i, Finset.mem_Icc.mpr ⟨by have := (c.2.component_bounds i).1; omega,
      by have := (c.2.component_bounds i).2; omega⟩⟩
  exact Finite.of_injective f fun _ _ h ↦
    Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))

private theorem finite_colorVecDim (n d : ℕ) :
    Finite {c : Fin n → ℤ // IsColoringVec c ∧ colorDim c = d} := by
  have : Finite {c : Fin n → ℤ // IsColoringVec c} := finite_isColoringVec n
  exact Finite.of_injective
    (fun c : {c : Fin n → ℤ // IsColoringVec c ∧ colorDim c = d} ↦
      (⟨c.1, c.2.1⟩ : {c : Fin n → ℤ // IsColoringVec c}))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {c : Fin n → ℤ // IsColoringVec c} → _) h)

private theorem colorDim_le_n {c : Fin n → ℤ} (hc : IsColoringVec c) : colorDim c ≤ n := by
  rw [colorDim_def]
  have hcard := Finset.card_le_card (colorSet_subset_Icc_n hc)
  rw [Int.card_Icc] at hcard
  omega

private theorem prefixMax_snoc_castSucc (c' : Fin n → ℤ) (x : ℤ) (i : Fin n) (hi : 0 < i.val) :
    prefixMax (Fin.snoc c' x) i.castSucc hi = prefixMax c' i hi := by
  apply le_antisymm
  · rw [prefixMax_le_iff]
    intro j hj
    let j' : Fin n := ⟨j.val, lt_trans hj i.isLt⟩
    rw [show j = j'.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
    exact le_prefixMax hi (show j' < i from hj)
  · rw [prefixMax_le_iff]
    intro j hj
    simpa only [Fin.snoc_castSucc] using
      le_prefixMax (c := Fin.snoc c' x) (i := i.castSucc) (j := j.castSucc) hi
        (Fin.castSucc_lt_castSucc_iff.mpr hj)

private theorem prefixMax_snoc_last {c' : Fin n → ℤ} (hc' : IsColoringVec c') (x : ℤ)
    (hn : 0 < n) :
    prefixMax (Fin.snoc c' x) (Fin.last n) hn = (colorDim c' : ℤ) := by
  apply le_antisymm
  · rw [prefixMax_le_iff]
    intro j hj
    let j' : Fin n := ⟨j.val, hj⟩
    rw [show j = j'.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
    by_cases h0 : c' j' = 0
    · omega
    · have hmem : |c' j'| ∈ colorSet c' :=
        (mem_colorSet_iff c' |c' j'|).mpr ⟨abs_ne_zero.mpr h0, j', rfl⟩
      rw [colorSet_eq_Icc hc', Finset.mem_Icc] at hmem
      have := le_abs_self (c' j'); omega
  · rcases Nat.eq_zero_or_pos (colorDim c') with hd0 | hdpos
    · rw [hd0]
      have hc0 := le_prefixMax (c := Fin.snoc c' x) (i := Fin.last n) (j := 0) hn
        (show (0 : Fin (n + 1)) < Fin.last n from hn)
      rw [show (0 : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc from Fin.ext rfl,
        Fin.snoc_castSucc] at hc0
      have := hc'.zero_le_first (i := ⟨0, hn⟩) rfl; omega
    · have hdmem : (colorDim c' : ℤ) ∈ colorSet c' := by
        rw [colorSet_eq_Icc hc', Finset.mem_Icc]; omega
      obtain ⟨j, hj⟩ := exists_eq_of_mem_colorSet hc' hdmem
      simpa only [Fin.snoc_castSucc, hj] using
        le_prefixMax (c := Fin.snoc c' x) (i := Fin.last n) (j := j.castSucc) hn
          (Fin.castSucc_lt_last j)

private theorem isColoringVec_snoc_iff (c' : Fin n → ℤ) (x : ℤ) :
    IsColoringVec (Fin.snoc c' x) ↔
      IsColoringVec c' ∧ -(colorDim c' : ℤ) ≤ x ∧ x ≤ (colorDim c' : ℤ) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hdim : colorDim c' = 0 := by rw [colorDim_def, colorSet_def, colorSetLiteral_def]; simp
    rw [isColoringVec_iff, isColoringVec_iff, hdim]
    constructor
    · rintro ⟨h0, _⟩
      have hx := h0 (Fin.last 0) rfl
      rw [Fin.snoc_last] at hx
      exact ⟨⟨fun i _ ↦ Fin.elim0 i, fun i _ ↦ Fin.elim0 i⟩, by omega, by omega⟩
    · rintro ⟨_, hx1, hx2⟩
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ by omega⟩
      rw [show i = Fin.last 0 from Fin.ext (by dsimp; omega), Fin.snoc_last]; omega
  · constructor
    · intro h
      have hc' : IsColoringVec c' := (isColoringVec_iff c').mpr
        ⟨fun i hi ↦ by
           simpa only [Fin.snoc_castSucc] using h.first_eq_zero_or_one (i := i.castSucc) hi,
         fun i hi ↦ by
           have h1 := h.neg_prefixMax_le i.castSucc hi
           have h2 := h.le_one_add_prefixMax i.castSucc hi
           rw [prefixMax_snoc_castSucc, Fin.snoc_castSucc] at h1 h2
           exact ⟨h1, h2⟩⟩
      have h1 := h.neg_prefixMax_le (Fin.last n) hn
      have h2 := h.le_one_add_prefixMax (Fin.last n) hn
      rw [prefixMax_snoc_last hc' x hn, Fin.snoc_last] at h1 h2
      exact ⟨hc', h1, by omega⟩
    · rintro ⟨hc', hx1, hx2⟩
      rw [isColoringVec_iff]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · let j : Fin n := ⟨i.val, by omega⟩
        rw [show i = j.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
        exact hc'.first_eq_zero_or_one hi
      · refine Fin.lastCases (fun hlast ↦ ?_) (fun j hj ↦ ?_) i hi
        · rw [prefixMax_snoc_last hc' x hlast, Fin.snoc_last]; exact ⟨hx1, by omega⟩
        · rw [prefixMax_snoc_castSucc, Fin.snoc_castSucc]
          exact ⟨hc'.neg_prefixMax_le j hj, hc'.le_one_add_prefixMax j hj⟩

private theorem colorSet_snoc (c' : Fin n → ℤ) (x : ℤ) :
    colorSet (Fin.snoc c' x) =
      if x = 0 then colorSet c' else insert |x| (colorSet c') := by
  ext k
  split_ifs with hx0
  · simp only [mem_colorSet_iff]
    refine ⟨fun ⟨hk0, i, hi⟩ ↦ ⟨hk0, Fin.lastCases (fun hl ↦ ?_) (fun j hj ↦ ?_) i hi⟩,
      fun ⟨hk0, j, hj⟩ ↦ ⟨hk0, j.castSucc, by simpa only [Fin.snoc_castSucc] using hj⟩⟩
    · rw [Fin.snoc_last, hx0, abs_zero] at hl; exact absurd hl.symm hk0
    · rw [Fin.snoc_castSucc] at hj; exact ⟨j, hj⟩
  · simp only [mem_colorSet_iff, Finset.mem_insert]
    constructor
    · rintro ⟨hk0, i, hi⟩
      refine Fin.lastCases (fun hl ↦ ?_) (fun j hj ↦ ?_) i hi
      · rw [Fin.snoc_last] at hl; exact Or.inl hl.symm
      · rw [Fin.snoc_castSucc] at hj; exact Or.inr ⟨hk0, j, hj⟩
    · rintro (rfl | ⟨hk0, j, hj⟩)
      · exact ⟨abs_ne_zero.mpr hx0, Fin.last n, by rw [Fin.snoc_last]⟩
      · exact ⟨hk0, j.castSucc, by simpa only [Fin.snoc_castSucc] using hj⟩

private theorem colorDim_snoc_eq_add_one {c' : Fin n → ℤ} (hc' : IsColoringVec c') :
    colorDim (Fin.snoc c' ((colorDim c' : ℤ) + 1)) = colorDim c' + 1 := by
  rw [colorDim_def, colorSet_snoc]
  split_ifs with h0
  · omega
  · rw [abs_of_pos (by omega)]
    have hnot : (colorDim c' : ℤ) + 1 ∉ colorSet c' := by
      rw [colorSet_eq_Icc hc', Finset.mem_Icc]; omega
    rw [Finset.card_insert_of_notMem hnot, colorDim_def]

private theorem colorDim_snoc_eq_self {c' : Fin n → ℤ} (hc' : IsColoringVec c') {x : ℤ}
    (hx1 : -(colorDim c' : ℤ) ≤ x) (hx2 : x ≤ (colorDim c' : ℤ)) :
    colorDim (Fin.snoc c' x) = colorDim c' := by
  rw [colorDim_def, colorSet_snoc]
  split_ifs with hx0
  · rw [colorDim_def]
  · have hmem : |x| ∈ colorSet c' := by
      rw [colorSet_eq_Icc hc', Finset.mem_Icc]
      have := abs_pos.mpr hx0; have := abs_le.mpr ⟨hx1, hx2⟩; omega
    rw [Finset.insert_eq_of_mem hmem, colorDim_def]

private theorem init_snoc_eq (c' : Fin n → ℤ) (x : ℤ) :
    Fin.init (Fin.snoc (α := fun _ ↦ ℤ) c' x) = c' :=
  funext fun i ↦ by simp [Fin.init]

private theorem snoc_init_decomp {c : Fin (n + 1) → ℤ} (hc : IsColoringVec c) :
    IsColoringVec (Fin.init c) ∧ -(colorDim (Fin.init c) : ℤ) ≤ c (Fin.last n) ∧
      c (Fin.last n) ≤ (colorDim (Fin.init c) : ℤ) + 1 :=
  (isColoringVec_snoc_iff (Fin.init c) (c (Fin.last n))).mp ((Fin.snoc_init_self c).symm ▸ hc)

private theorem natCard_colorVecDim_zero (n : ℕ) :
    Nat.card {c : Fin n → ℤ // IsColoringVec c ∧ colorDim c = 0} = 1 := by
  have hzero : IsColoringVec (0 : Fin n → ℤ) := by
    rw [isColoringVec_iff]
    refine ⟨fun _ _ ↦ Or.inl rfl, fun i hi ↦ ?_⟩
    have hm : prefixMax (0 : Fin n → ℤ) i hi = 0 := by
      apply le_antisymm
      · rw [prefixMax_le_iff]; intro _ _; exact le_refl 0
      · exact le_prefixMax hi (show (⟨0, by omega⟩ : Fin n) < i from hi)
    rw [hm]; simp only [Pi.zero_apply]; exact ⟨by omega, by omega⟩
  have hdim0 : colorDim (0 : Fin n → ℤ) = 0 := by
    rw [colorDim_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    obtain ⟨hk0, i, hi⟩ := (mem_colorSet_iff 0 k).mp hk
    simp only [Pi.zero_apply, abs_zero] at hi
    exact hk0 hi.symm
  have : Unique {c : Fin n → ℤ // IsColoringVec c ∧ colorDim c = 0} :=
    { default := ⟨0, hzero, hdim0⟩
      uniq := fun c ↦ Subtype.ext (funext fun i ↦ by
        by_contra hne
        have hpos : 0 < (colorSet c.1).card :=
          Finset.card_pos.mpr ⟨_, (mem_colorSet_iff c.1 _).mpr ⟨abs_ne_zero.mpr hne, i, rfl⟩⟩
        rw [← colorDim_def, c.2.2] at hpos; omega) }
  exact Nat.card_unique

/-- The number of coloring vectors in $\mathbb{Z}^n$ with color dimension $d = |K_c|$ equals the
refined Dowling number `dowlingTriangle n d`. -/
theorem natCard_isColoringVec_with_colorDim_eq (n d : ℕ) :
    Nat.card {c : Fin n → ℤ // IsColoringVec c ∧ colorDim c = d} = dowlingTriangle n d := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => exact natCard_colorVecDim_zero 0
    | succ d =>
      have : IsEmpty {c : Fin 0 → ℤ // IsColoringVec c ∧ colorDim c = d + 1} :=
        ⟨fun c ↦ by
          have h0 : colorDim c.1 = 0 := by
            rw [colorDim_def, colorSet_def, colorSetLiteral_def]; simp
          have := c.2.2; omega⟩
      exact Nat.card_eq_zero.mpr (Or.inl this)
  | succ n ih =>
    cases d with
    | zero => rw [natCard_colorVecDim_zero, dowlingTriangle_zero_col]
    | succ d =>
      let I := {x : ℤ // x ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ)}
      let A := {c' : Fin n → ℤ // IsColoringVec c' ∧ colorDim c' = d + 1} × I
      let B := {c' : Fin n → ℤ // IsColoringVec c' ∧ colorDim c' = d}
      let toF : {c : Fin (n + 1) → ℤ // IsColoringVec c ∧ colorDim c = d + 1} → A ⊕ B := fun c ↦
        have hsnoc := Fin.snoc_init_self c.1
        have hd := snoc_init_decomp c.2.1
        if hx : c.1 (Fin.last n) = (colorDim (Fin.init c.1) : ℤ) + 1 then
          have hdim : colorDim (Fin.init c.1) = d := by
            have := colorDim_snoc_eq_add_one hd.1
            rw [← hx, hsnoc, c.2.2] at this; omega
          Sum.inr ⟨Fin.init c.1, hd.1, hdim⟩
        else
          have hdim : colorDim (Fin.init c.1) = d + 1 := by
            have := colorDim_snoc_eq_self hd.1 hd.2.1 (by omega)
            rw [hsnoc, c.2.2] at this; exact this.symm
          Sum.inl (⟨Fin.init c.1, hd.1, hdim⟩,
            ⟨c.1 (Fin.last n), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
      let invF : A ⊕ B → {c : Fin (n + 1) → ℤ // IsColoringVec c ∧ colorDim c = d + 1}
        | Sum.inl (c', x) =>
          have hx := Finset.mem_Icc.mp x.2
          ⟨Fin.snoc c'.1 x.1,
            (isColoringVec_snoc_iff c'.1 x.1).mpr ⟨c'.2.1, by omega, by omega⟩,
            by rw [colorDim_snoc_eq_self c'.2.1 (by omega) (by omega), c'.2.2]⟩
        | Sum.inr c' =>
          ⟨Fin.snoc c'.1 ((d : ℤ) + 1),
            (isColoringVec_snoc_iff c'.1 ((d : ℤ) + 1)).mpr ⟨c'.2.1, by omega, by omega⟩,
            by have h := colorDim_snoc_eq_add_one c'.2.1; rw [c'.2.2] at h; exact h⟩
      let e : {c : Fin (n + 1) → ℤ // IsColoringVec c ∧ colorDim c = d + 1} ≃ A ⊕ B :=
        { toFun := toF
          invFun := invF
          left_inv := fun c ↦ by
            have hsnoc := Fin.snoc_init_self c.1
            have hd := snoc_init_decomp c.2.1
            apply Subtype.ext
            dsimp only [toF]
            split_ifs with hx
            · change Fin.snoc (Fin.init c.1) ((d : ℤ) + 1) = c.1
              have hdim : colorDim (Fin.init c.1) = d := by
                have := colorDim_snoc_eq_add_one hd.1
                rw [← hx, hsnoc, c.2.2] at this; omega
              rw [show ((d : ℤ) + 1) = c.1 (Fin.last n) by omega, hsnoc]
            · exact hsnoc
          right_inv := fun s ↦ by
            rcases s with ⟨c', x⟩ | c'
            · dsimp only [invF, toF]
              have hx := Finset.mem_Icc.mp x.2
              have hne : (Fin.snoc (α := fun _ ↦ ℤ) c'.1 x.1) (Fin.last n) ≠
                  (colorDim (Fin.init (Fin.snoc (α := fun _ ↦ ℤ) c'.1 x.1)) : ℤ) + 1 := by
                rw [init_snoc_eq, Fin.snoc_last]; omega
              split_ifs with hcond
              · exact absurd hcond hne
              · refine congrArg Sum.inl (Prod.ext ?_ ?_)
                · exact Subtype.ext (init_snoc_eq c'.1 x.1)
                · exact Subtype.ext (Fin.snoc_last (α := fun _ ↦ ℤ) x.1 c'.1)
            · dsimp only [invF, toF]
              have heq : (Fin.snoc (α := fun _ ↦ ℤ) c'.1 ((d : ℤ) + 1)) (Fin.last n) =
                  (colorDim (Fin.init (Fin.snoc (α := fun _ ↦ ℤ) c'.1 ((d : ℤ) + 1))) : ℤ) + 1 := by
                rw [init_snoc_eq, Fin.snoc_last, c'.2.2]
              split_ifs
              exact congrArg Sum.inr (Subtype.ext (init_snoc_eq c'.1 ((d : ℤ) + 1))) }
      have : Finite {c' : Fin n → ℤ // IsColoringVec c' ∧ colorDim c' = d + 1} :=
        finite_colorVecDim n (d + 1)
      have : Finite B := finite_colorVecDim n d
      have : Finite I :=
        inferInstanceAs (Finite {x : ℤ // x ∈ Finset.Icc (-((d + 1 : ℕ) : ℤ)) ((d + 1 : ℕ) : ℤ)})
      have : Finite A := by dsimp only [A]; infer_instance
      have hcardI : Nat.card I = 2 * (d + 1) + 1 := by
        dsimp only [I]
        rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
        omega
      rw [Nat.card_congr e, Nat.card_sum, Nat.card_prod, ih (d + 1), ih d, hcardI,
        dowlingTriangle_succ_succ, mul_comm]

/-- The number of coloring vectors in $\mathbb{Z}^n$ is the $n$-th Dowling number $p_n$. -/
theorem natCard_isColoringVec_eq_dowlingNumber (n : ℕ) :
    Nat.card {c : Fin n → ℤ // IsColoringVec c} = dowlingNumber n := by
  have : Finite {c : Fin n → ℤ // IsColoringVec c} := finite_isColoringVec n
  have : ∀ d : Fin (n + 1),
      Finite {c : Fin n → ℤ // IsColoringVec c ∧ colorDim c = d.val} :=
    fun d ↦ finite_colorVecDim n d.val
  let e : {c : Fin n → ℤ // IsColoringVec c} ≃
      Σ d : Fin (n + 1), {c : Fin n → ℤ // IsColoringVec c ∧ colorDim c = d.val} :=
    { toFun := fun c ↦ ⟨⟨colorDim c.1, Nat.lt_succ_of_le (colorDim_le_n c.2)⟩, ⟨c.1, c.2, rfl⟩⟩
      invFun := fun p ↦ ⟨p.2.1, p.2.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨d, hd⟩, ⟨c, hc, hcd⟩⟩ ↦ by
        refine Sigma.ext (Fin.ext hcd) ?_
        cases hcd
        rfl }
  have : Fintype {c : Fin n → ℤ // IsColoringVec c} := Fintype.ofFinite _
  have : ∀ d : Fin (n + 1),
      Fintype {c : Fin n → ℤ // IsColoringVec c ∧ colorDim c = d.val} :=
    fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [← Nat.card_eq_fintype_card, natCard_isColoringVec_with_colorDim_eq]
  rw [dowlingNumber_def, Fin.sum_univ_eq_sum_range (dowlingTriangle n) (n + 1)]

/-- Explicit Dowling numbers $p_1, \ldots, p_{10}$ counting coloring vectors in $\mathbb{Z}^n$ for
$1 \le n \le 10$. -/
theorem dowlingNumber_table1 :
    dowlingNumber 1 = 2 ∧
    dowlingNumber 2 = 6 ∧
    dowlingNumber 3 = 24 ∧
    dowlingNumber 4 = 116 ∧
    dowlingNumber 5 = 648 ∧
    dowlingNumber 6 = 4088 ∧
    dowlingNumber 7 = 28640 ∧
    dowlingNumber 8 = 219920 ∧
    dowlingNumber 9 = 1832224 ∧
    dowlingNumber 10 = 16430176 := by
  decide

end Papers.arxiv_2411_10904
