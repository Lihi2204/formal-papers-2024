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
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2411_10904.Defs

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polydiagonal Basis, Basis Matrix, and Pseudoinverse

This module formalizes the polydiagonal subspace characterization, color-set structure, basis
theorem, polydiagonal basis matrix $D_c$, reduced row-echelon form of $D_c^T$, recovery formula
$c = D_c \iota$, diagonal Gram matrix $D_c^T D_c$, pseudoinverse $D_c^+ = (D_c^T D_c)^{-1} D_c^T$,
worked example, and evenly tagged criterion from Neuberger, Sieben, and Swift, *Invariant
Polydiagonal Subspaces of Matrices and Constraint Programming* (`arXiv:2411.10904`).

## Main declarations

- `Papers.arxiv_2411_10904.mem_colorPolydiagonalSubspace_iff_three_conds`:
  three-condition membership characterization of $\Delta_{\mathcal{P}_c}$.
- `Papers.arxiv_2411_10904.mem_colorPolydiagonalSubspace_iff_coloringPreorder`:
  equivalence between $v \in \Delta_{\mathcal{P}_c}$ and the coloring preorder $c \le v$.
- `Papers.arxiv_2411_10904.colorSet_eq_Icc`: for a coloring vector $c$,
  $K_c = \{1, \ldots, d\}$ where $d = |K_c|$.
- `Papers.arxiv_2411_10904.erratum_colorSetLiteral_zero_mem_and_not_mem_subspace`:
  counterexample showing that the literal display formula $\{|c_i| : 1 \le i \le n\}$ contains $0$
  whenever $c$ has a zero entry, and $b^{(0)} \notin \Delta_{\mathcal{P}_c}$.
- `Papers.arxiv_2411_10904.linearIndependent_basisVec`,
  `Papers.arxiv_2411_10904.span_basisSet_eq_colorPolydiagonalSubspace`,
  `Papers.arxiv_2411_10904.polydiagonalBasis`,
  `Papers.arxiv_2411_10904.finrank_colorPolydiagonalSubspace`:
  $B_c = \{b^{(k)} \mid k \in K_c\}$ is a basis of $\Delta_{\mathcal{P}_c}$ of dimension $|K_c|$.
- `Papers.arxiv_2411_10904.basisMatrix_row_at_most_one_nonzero`,
  `Papers.arxiv_2411_10904.basisMatrixInt_mulVec_iota`,
  `Papers.arxiv_2411_10904.basisMatrix_mulVec_iota`,
  `Papers.arxiv_2411_10904.basisMatrix_transpose_rref`:
  structural properties of $D_c$, RREF of $D_c^T$, and $c = D_c \iota$.
- `Papers.arxiv_2411_10904.basisMatrix_transpose_mul_self`,
  `Papers.arxiv_2411_10904.basisMatrixPinv`,
  `Papers.arxiv_2411_10904.basisMatrixPinv_mul_basisMatrix`,
  `Papers.arxiv_2411_10904.basisMatrix_mulVec_basisMatrixPinv_mulVec`:
  diagonal Gram matrix $D_c^T D_c$, pseudoinverse $D_c^+ = (D_c^T D_c)^{-1} D_c^T$, and
  left-inverse / projection identities.
- `Papers.arxiv_2411_10904.isEvenlyTagged_taggedPartitionOfVec_iff`:
  $\mathcal{P}_c$ is evenly tagged if and only if $\sum_i b_i = 0$ for all $b \in B_c$.

## Source correspondence

- Proposition 3.11 (`\label{prop:inv}`, `poly.tex:301-310`):
  `mem_colorPolydiagonalSubspace_iff_three_conds`,
  `mem_colorPolydiagonalSubspace_iff_coloringPreorder`
- Color set display erratum (`poly.tex:313`):
  `colorSet_eq_Icc`, `pos_of_mem_colorSet`, `exists_eq_of_mem_colorSet`,
  `erratum_colorSetLiteral_zero_mem_and_not_mem_subspace`
- Proposition 3.12 (`\label{prop:basis}`, `poly.tex:323-327`) & basis matrix (`poly.tex:329-336`):
  `basisVec_mem_colorPolydiagonalSubspace`, `basisVec_eq_zero_of_not_mem_colorSet`,
  `basisVec_ne_zero_of_mem_colorSet`, `linearIndependent_basisVec`,
  `span_basisSet_eq_colorPolydiagonalSubspace`, `polydiagonalBasis`,
  `finrank_colorPolydiagonalSubspace`, `basisMatrix_row_at_most_one_nonzero`,
  `basisMatrixInt_mulVec_iota`, `basisMatrix_mulVec_iota`, `basisMatrix_transpose_rref`
- Example 3.13 (`poly.tex:338-352`):
  `example_colorSet`, `example_colorDim`, `example_basisVec_one`, `example_basisVec_two`,
  `example_basisMatrixInt_mulVec_iota`, `example_mem_colorPolydiagonalSubspace_iff`
- Remark 3.14 (`poly.tex:354-359`):
  `isEvenlyTagged_taggedPartitionOfVec_iff`
- Section 7 pseudoinverse (`poly.tex:830-831`):
  `basisMatrix_transpose_mul_self`, `basisMatrix_gram_diag_pos`, `basisMatrixPinv`,
  `basisMatrixPinv_mul_basisMatrix`, `basisMatrix_mulVec_mem`,
  `basisMatrix_mulVec_basisMatrixPinv_mulVec`
-/

public section

namespace Papers.arxiv_2411_10904

open Matrix

variable {n : ℕ}

/-! ### Three-condition membership characterization -/

/-- A vector $v \in \mathbb{R}^n$ belongs to $\Delta_{\mathcal{P}_c}$ if and only if
(1) $c_i = c_j \implies v_i = v_j$ for distinct $i, j$,
(2) $c_i = -c_j \implies v_i = -v_j$ for distinct $i, j$, and
(3) $c_i = 0 \implies v_i = 0$ for all $i$. -/
theorem mem_colorPolydiagonalSubspace_iff_three_conds (c : Fin n → ℤ) (v : Fin n → ℝ) :
    v ∈ colorPolydiagonalSubspace c ↔
      (∀ i j : Fin n, i ≠ j → c i = c j → v i = v j) ∧
      (∀ i j : Fin n, i ≠ j → c i = -c j → v i = -v j) ∧
      (∀ i : Fin n, c i = 0 → v i = 0) := by
  rw [mem_colorPolydiagonalSubspace_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j _ hij ↦ h1 i j hij, fun i j _ hij ↦ h2 i j hij, fun i hi ↦ ?_⟩
    have hself := h2 i i (by omega)
    linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · by_cases hne : i = j
      · subst hne
        rfl
      · exact h1 i j hne hij
    · by_cases hne : i = j
      · subst hne
        have hi : c i = 0 := by omega
        rw [h3 i hi]
        ring
      · exact h2 i j hne hij

/-- Membership $v \in \Delta_{\mathcal{P}_c}$ is equivalent to the coloring preorder $c \le v$. -/
theorem mem_colorPolydiagonalSubspace_iff_coloringPreorder (c : Fin n → ℤ) (v : Fin n → ℝ) :
    v ∈ colorPolydiagonalSubspace c ↔ ColoringPreorder (fun i ↦ (c i : ℝ)) v := by
  rw [mem_colorPolydiagonalSubspace_iff_three_conds, coloringPreorder_iff]
  simp only [← Int.cast_neg, Int.cast_inj, Int.cast_eq_zero]

/-! ### Structure of the color set $K_c$ and literal-definition erratum -/

/-- Every element of the color set $K_c$ is strictly positive. -/
theorem pos_of_mem_colorSet {c : Fin n → ℤ} {k : ℤ} (hk : k ∈ colorSet c) : 0 < k := by
  rw [mem_colorSet_iff] at hk
  obtain ⟨hk0, i, hi⟩ := hk
  have hnonneg : 0 ≤ |c i| := abs_nonneg (c i)
  omega

/-- For a coloring vector $c$, every color $k \in K_c$ appears positively as $c_i = k$ for some
index $i$. -/
theorem exists_eq_of_mem_colorSet {c : Fin n → ℤ} (hc : IsColoringVec c) {k : ℤ}
    (hk : k ∈ colorSet c) : ∃ i : Fin n, c i = k := by
  have hkpos := pos_of_mem_colorSet hk
  rw [mem_colorSet_iff] at hk
  obtain ⟨_, i, hi⟩ := hk
  rcases le_or_gt 0 (c i) with hnonneg | hneg
  · rw [abs_of_nonneg hnonneg] at hi
    exact ⟨i, hi⟩
  · rw [abs_of_neg hneg] at hi
    obtain ⟨j, _, hjeq⟩ := hc.exists_lt_eq_of_eq_neg (i := i) (k := k) (by omega) (by omega)
    exact ⟨j, hjeq⟩

private theorem mem_colorSet_of_pos_le {c : Fin n → ℤ} (hc : IsColoringVec c) {k m : ℤ}
    (hk : k ∈ colorSet c) (hm1 : 1 ≤ m) (hmk : m ≤ k) : m ∈ colorSet c := by
  obtain ⟨i, hi⟩ := exists_eq_of_mem_colorSet hc hk
  obtain ⟨j, _, hj⟩ := hc.exists_le_eq_of_pos_le i hm1 (by omega)
  rw [mem_colorSet_iff]
  refine ⟨by omega, j, ?_⟩
  rw [hj, abs_of_nonneg (by omega)]

/-- For a coloring vector $c$, the color set $K_c$ equals the integer interval
$\{1, \ldots, |K_c|\}$. -/
theorem colorSet_eq_Icc {c : Fin n → ℤ} (hc : IsColoringVec c) :
    colorSet c = Finset.Icc 1 (colorDim c : ℤ) := by
  rcases (colorSet c).eq_empty_or_nonempty with hemp | hne
  · rw [colorDim_def, hemp]
    simp
  · let M : ℤ := (colorSet c).max' hne
    have hMmem : M ∈ colorSet c := Finset.max'_mem (colorSet c) hne
    have hMpos : 0 < M := pos_of_mem_colorSet hMmem
    have hEq : colorSet c = Finset.Icc 1 M := by
      ext k
      simp only [Finset.mem_Icc]
      constructor
      · intro hk
        exact ⟨by have := pos_of_mem_colorSet hk; omega, Finset.le_max' (colorSet c) k hk⟩
      · rintro ⟨hk1, hkM⟩
        exact mem_colorSet_of_pos_le hc hMmem hk1 hkM
    have hcard : (colorDim c : ℤ) = M := by
      rw [colorDim_def, hEq, Int.card_Icc]
      omega
    rw [hcard, hEq]

private theorem isColoringVec_example313 :
    IsColoringVec (![1, 0, 1, 2, -2] : Fin 5 → ℤ) := by
  rw [isColoringVec_iff_isColoringVecAlt, isColoringVecAlt_iff]
  decide

/-- Counterexample witnessing that the literal display formula $K_c = \{|c_i| : 1 \le i \le n\}$
contains $0$ whenever $c$ has a zero entry, and the corresponding vector $b^{(0)}$ does not lie in
the polydiagonal subspace $\Delta_{\mathcal{P}_c}$. -/
theorem erratum_colorSetLiteral_zero_mem_and_not_mem_subspace :
    let c : Fin 5 → ℤ := ![1, 0, 1, 2, -2]
    IsColoringVec c ∧ (0 : ℤ) ∈ colorSetLiteral c ∧
      basisVec c 0 ∉ colorPolydiagonalSubspace c := by
  intro c
  refine ⟨isColoringVec_example313, ?_, ?_⟩
  · rw [mem_colorSetLiteral_iff]
    exact ⟨1, by decide⟩
  · intro hmem
    have hzero := (mem_colorPolydiagonalSubspace_iff_three_conds c (basisVec c 0)).mp hmem
    have hv1 : basisVec c 0 1 = 0 := hzero.2.2 1 rfl
    have hc1 : c 1 = 0 := rfl
    simp only [basisVec_apply, signedDelta_def, hc1, ↓reduceIte] at hv1
    norm_num at hv1

/-! ### Basis and dimension of $\Delta_{\mathcal{P}_c}$ -/

/-- For every non-zero integer $k$, the basis vector $b^{(k)}$ belongs to
$\Delta_{\mathcal{P}_c}$. -/
theorem basisVec_mem_colorPolydiagonalSubspace (c : Fin n → ℤ) {k : ℤ} (hk : k ≠ 0) :
    basisVec c k ∈ colorPolydiagonalSubspace c := by
  rw [mem_colorPolydiagonalSubspace_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · simp [basisVec_apply, hij]
  · simp only [basisVec_apply, signedDelta_def, hij]
    split_ifs <;> first | omega | norm_num

/-- For every $k \ge 1$ outside $K_c$, the vector $b^{(k)}$ is the zero vector. -/
theorem basisVec_eq_zero_of_not_mem_colorSet (c : Fin n → ℤ) {k : ℤ} (hk : 1 ≤ k)
    (hnot : k ∉ colorSet c) : basisVec c k = 0 := by
  funext i
  simp only [basisVec_apply, Pi.zero_apply, signedDelta_def]
  split_ifs with h1 h2
  · exfalso
    apply hnot
    rw [mem_colorSet_iff]
    exact ⟨by omega, i, by rw [← h1, abs_of_nonneg (by omega)]⟩
  · exfalso
    apply hnot
    rw [mem_colorSet_iff]
    exact ⟨by omega, i, by rw [show c i = -k by omega, abs_neg, abs_of_nonneg (by omega)]⟩
  · rfl

private theorem signedDelta_eq_zero_of_ne_abs {k a : ℤ} (hk : 0 < k) (hne : k ≠ |a|) :
    signedDelta k a = 0 := by
  rw [signedDelta_def]
  split_ifs with h1 h2
  · exfalso
    apply hne
    rw [← h1, abs_of_nonneg (by omega)]
  · exfalso
    apply hne
    rw [show a = -k by omega, abs_neg, abs_of_nonneg (by omega)]
  · rfl

private theorem signedDelta_ne_zero_of_eq_abs {k a : ℤ} (heq : |a| = k) :
    signedDelta k a ≠ 0 := by
  rw [signedDelta_def]
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · exfalso
    rcases le_or_gt 0 a with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at heq
      exact h1 heq.symm
    · rw [abs_of_neg hneg] at heq
      exact h2 (by omega)

/-- For every $k \in K_c$, the basis vector $b^{(k)}$ is non-zero. -/
theorem basisVec_ne_zero_of_mem_colorSet (c : Fin n → ℤ) {k : ℤ} (hk : k ∈ colorSet c) :
    basisVec c k ≠ 0 := by
  obtain ⟨_, i, hi⟩ := (mem_colorSet_iff c k).mp hk
  intro h0
  have hi0 : signedDelta k (c i) = 0 := by
    simpa only [basisVec_apply, Pi.zero_apply] using congr_fun h0 i
  exact signedDelta_ne_zero_of_eq_abs hi hi0

/-- The family $\{b^{(k)} \mid k \in K_c\}$ is linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_basisVec (c : Fin n → ℤ) :
    LinearIndependent ℝ (fun k : colorSet c ↦ basisVec c k.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  obtain ⟨_, i, hi⟩ := (mem_colorSet_iff c k.1).mp k.2
  have hsum : ∑ m : colorSet c, g m * signedDelta m.1 (c i) = 0 := by
    have h0 := congr_fun hg i
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      basisVec_apply] using h0
  rw [Finset.sum_eq_single k] at hsum
  · exact (mul_eq_zero.mp hsum).resolve_right (signedDelta_ne_zero_of_eq_abs hi)
  · intro m _ hmk
    have hmpos := pos_of_mem_colorSet m.2
    have hne : m.1 ≠ |c i| := by
      rw [hi]
      exact fun heq ↦ hmk (Subtype.ext heq)
    rw [signedDelta_eq_zero_of_ne_abs hmpos hne, mul_zero]
  · intro hkmem
    exact absurd (Finset.mem_univ k) hkmem

private theorem basisVec_span_coeff_eq {c : Fin n → ℤ} {v : Fin n → ℝ}
    (hv : v ∈ colorPolydiagonalSubspace c) {i j : Fin n} (hci : c i ≠ 0) (hij : |c j| = |c i|) :
    signedDelta |c i| (c j) * v j * signedDelta |c i| (c i) = v i := by
  rw [mem_colorPolydiagonalSubspace_iff] at hv
  rw [signedDelta_def, signedDelta_def]
  rcases lt_or_gt_of_ne hci with hi_neg | hi_pos <;>
    rcases le_or_gt 0 (c j) with hj_nonneg | hj_neg
  · rw [abs_of_neg hi_neg, abs_of_nonneg hj_nonneg] at hij
    rw [abs_of_neg hi_neg]
    have hvij : v i = -v j := hv.2 i j (by omega)
    split_ifs <;> first | omega | linarith
  · rw [abs_of_neg hi_neg, abs_of_neg hj_neg] at hij
    rw [abs_of_neg hi_neg]
    have hvij : v i = v j := hv.1 i j (by omega)
    split_ifs <;> first | omega | linarith
  · rw [abs_of_pos hi_pos, abs_of_nonneg hj_nonneg] at hij
    rw [abs_of_pos hi_pos]
    have hvij : v i = v j := hv.1 i j (by omega)
    split_ifs <;> first | omega | linarith
  · rw [abs_of_pos hi_pos, abs_of_neg hj_neg] at hij
    rw [abs_of_pos hi_pos]
    have hvij : v i = -v j := hv.2 i j (by omega)
    split_ifs <;> first | omega | linarith

/-- The linear span of $B_c = \{b^{(k)} \mid k \in K_c\}$ equals the polydiagonal subspace
$\Delta_{\mathcal{P}_c}$. -/
theorem span_basisSet_eq_colorPolydiagonalSubspace (c : Fin n → ℤ) :
    Submodule.span ℝ (basisSet c) = colorPolydiagonalSubspace c := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le]
    intro v hv
    rw [mem_basisSet_iff] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    exact basisVec_mem_colorPolydiagonalSubspace c (ne_of_gt (pos_of_mem_colorSet hk))
  · intro v hv
    let α : ℤ → ℝ := fun k ↦
      if hk : ∃ j : Fin n, |c j| = k then
        signedDelta k (c (Classical.choose hk)) * v (Classical.choose hk)
      else 0
    have hv_eq : v = ∑ k ∈ colorSet c, α k • basisVec c k := by
      funext i
      rw [Finset.sum_apply]
      by_cases hci : c i = 0
      · have hvi : v i = 0 :=
          ((mem_colorPolydiagonalSubspace_iff_three_conds c v).mp hv).2.2 i hci
        rw [hvi]
        symm
        apply Finset.sum_eq_zero
        intro k hk
        have hkpos := pos_of_mem_colorSet hk
        simp only [Pi.smul_apply, smul_eq_mul, basisVec_apply, hci]
        rw [signedDelta_eq_zero_of_ne_abs hkpos (by simp; omega), mul_zero]
      · have hmem : |c i| ∈ colorSet c := by
          rw [mem_colorSet_iff]
          exact ⟨abs_ne_zero.mpr hci, i, rfl⟩
        rw [Finset.sum_eq_single |c i|]
        · have hex : ∃ j : Fin n, |c j| = |c i| := ⟨i, rfl⟩
          simp only [α, hex, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, basisVec_apply]
          exact (basisVec_span_coeff_eq hv hci (Classical.choose_spec hex)).symm
        · intro k hk hne
          have hkpos := pos_of_mem_colorSet hk
          simp only [Pi.smul_apply, smul_eq_mul, basisVec_apply]
          rw [signedDelta_eq_zero_of_ne_abs hkpos hne, mul_zero]
        · intro hnot
          exact absurd hmem hnot
    rw [hv_eq]
    apply Submodule.sum_mem
    intro k hk
    exact Submodule.smul_mem _ _ (Submodule.subset_span ((mem_basisSet_iff c _).mpr ⟨k, hk, rfl⟩))

private noncomputable def colorSetBasis (c : Fin n → ℤ) :
    Module.Basis (colorSet c) ℝ (colorPolydiagonalSubspace c) :=
  Module.Basis.mk
    (v := fun k : colorSet c ↦
      ⟨basisVec c k.1,
        basisVec_mem_colorPolydiagonalSubspace c (ne_of_gt (pos_of_mem_colorSet k.2))⟩)
    (by
      have hli := linearIndependent_basisVec c
      exact LinearIndependent.of_comp (colorPolydiagonalSubspace c).subtype hli)
    (by
      intro x _
      have hx : (x : Fin n → ℝ) ∈ Submodule.span ℝ (basisSet c) := by
        rw [span_basisSet_eq_colorPolydiagonalSubspace]
        exact x.2
      have hrange :
          Submodule.map (colorPolydiagonalSubspace c).subtype
            (Submodule.span ℝ (Set.range (fun k : colorSet c ↦
              (⟨basisVec c k.1,
                basisVec_mem_colorPolydiagonalSubspace c (ne_of_gt (pos_of_mem_colorSet k.2))⟩ :
                colorPolydiagonalSubspace c)))) = Submodule.span ℝ (basisSet c) := by
        rw [Submodule.map_span, ← Set.range_comp]
        congr 1
        ext v
        simp only [Set.mem_range, Function.comp_apply, Submodule.coe_subtype, mem_basisSet_iff]
        constructor
        · rintro ⟨⟨k, hk⟩, rfl⟩
          exact ⟨k, hk, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨⟨k, hk⟩, rfl⟩
      rw [← hrange] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      have hEq : y = x := Subtype.ext hyx
      rwa [← hEq])

/-- For any coloring vector $c$, the ordered family $(b^{(1)}, \ldots, b^{(d)})$ with $d = |K_c|$
forms a basis of $\Delta_{\mathcal{P}_c}$. -/
noncomputable def polydiagonalBasis {c : Fin n → ℤ} (hc : IsColoringVec c) :
    Module.Basis (Fin (colorDim c)) ℝ (colorPolydiagonalSubspace c) :=
  (colorSetBasis c).reindex
    { toFun := fun k ↦ ⟨(k.1 - 1).toNat, by
        have hk : 1 ≤ k.1 ∧ k.1 ≤ (colorDim c : ℤ) :=
          Finset.mem_Icc.mp (colorSet_eq_Icc hc ▸ k.2)
        omega⟩
      invFun := fun j ↦ ⟨(j.val : ℤ) + 1, by
        rw [colorSet_eq_Icc hc, Finset.mem_Icc]
        omega⟩
      left_inv := fun k ↦ by
        apply Subtype.ext
        have hk : 1 ≤ k.1 ∧ k.1 ≤ (colorDim c : ℤ) :=
          Finset.mem_Icc.mp (colorSet_eq_Icc hc ▸ k.2)
        dsimp only
        omega
      right_inv := fun j ↦ by
        apply Fin.ext
        dsimp only
        omega }

@[simp]
theorem polydiagonalBasis_apply {c : Fin n → ℤ} (hc : IsColoringVec c) (j : Fin (colorDim c)) :
    ((polydiagonalBasis hc j : colorPolydiagonalSubspace c) : Fin n → ℝ) =
      basisVec c ((j.val : ℤ) + 1) := by
  simp [polydiagonalBasis, colorSetBasis]

/-- The dimension of $\Delta_{\mathcal{P}_c}$ equals $d = |K_c|$ for every integer vector
$c \in \mathbb{Z}^n$. -/
theorem finrank_colorPolydiagonalSubspace (c : Fin n → ℤ) :
    Module.finrank ℝ (colorPolydiagonalSubspace c) = colorDim c := by
  rw [Module.finrank_eq_card_basis (colorSetBasis c), Fintype.card_coe, colorDim_def]

/-! ### Polydiagonal basis matrix $D_c$, RREF of $D_c^T$, $c = D_c \iota$, and $D_c^+$ -/

/-- Every row of the polydiagonal basis matrix $D_c$ has at most one non-zero entry. -/
theorem basisMatrix_row_at_most_one_nonzero (c : Fin n → ℤ) (i : Fin n)
    (j₁ j₂ : Fin (colorDim c)) (h₁ : basisMatrix c i j₁ ≠ 0) (h₂ : basisMatrix c i j₂ ≠ 0) :
    j₁ = j₂ := by
  simp only [basisMatrix_apply, basisVec_apply] at h₁ h₂
  have heq₁ : (j₁.val : ℤ) + 1 = |c i| := by
    by_contra hne
    exact h₁ (signedDelta_eq_zero_of_ne_abs (by omega) hne)
  have heq₂ : (j₂.val : ℤ) + 1 = |c i| := by
    by_contra hne
    exact h₂ (signedDelta_eq_zero_of_ne_abs (by omega) hne)
  exact Fin.ext (by omega)

/-- For a coloring vector $c$, the integer polydiagonal basis matrix recovers $c$ via
$D_c \iota = c$ with $\iota = (1, 2, \ldots, d)$. -/
theorem basisMatrixInt_mulVec_iota {c : Fin n → ℤ} (hc : IsColoringVec c) :
    (basisMatrixInt c).mulVec (iotaVecInt (colorDim c)) = c := by
  funext i
  simp only [Matrix.mulVec, dotProduct, basisMatrixInt_apply, basisVecInt_apply, iotaVecInt_apply]
  by_cases hci : c i = 0
  · rw [hci]
    apply Finset.sum_eq_zero
    intro j _
    rw [signedDeltaInt_def]
    split_ifs <;> omega
  · have hmem : |c i| ∈ colorSet c := by
      rw [mem_colorSet_iff]
      exact ⟨abs_ne_zero.mpr hci, i, rfl⟩
    rw [colorSet_eq_Icc hc, Finset.mem_Icc] at hmem
    let j₀ : Fin (colorDim c) := ⟨(|c i| - 1).toNat, by omega⟩
    have hj₀ : (j₀.val : ℤ) + 1 = |c i| := by
      dsimp only [j₀]
      omega
    rw [Finset.sum_eq_single j₀]
    · rw [hj₀, signedDeltaInt_def]
      rcases lt_or_gt_of_ne hci with hneg | hpos
      · rw [abs_of_neg hneg]
        split_ifs <;> omega
      · rw [abs_of_pos hpos]
        split_ifs <;> omega
    · intro j _ hjne
      have hne : (j.val : ℤ) + 1 ≠ |c i| := by
        intro heq
        apply hjne
        exact Fin.ext (by omega)
      rw [signedDeltaInt_def]
      split_ifs with h1 h2
      · exfalso
        apply hne
        rw [← h1, abs_of_nonneg (by omega)]
      · exfalso
        apply hne
        rw [show c i = -((j.val : ℤ) + 1) by omega, abs_neg, abs_of_nonneg (by omega)]
      · rw [zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ j₀) hnot

/-- Real-valued version of the recovery identity $D_c \iota = c$. -/
theorem basisMatrix_mulVec_iota {c : Fin n → ℤ} (hc : IsColoringVec c) :
    (basisMatrix c).mulVec (iotaVec (colorDim c)) = fun i ↦ (c i : ℝ) := by
  funext i
  have h := congr_fun (basisMatrixInt_mulVec_iota hc) i
  have hcast : (((basisMatrixInt c).mulVec (iotaVecInt (colorDim c)) i : ℤ) : ℝ) = (c i : ℝ) := by
    exact_mod_cast h
  rw [← hcast]
  simp only [Matrix.mulVec, dotProduct, basisMatrix_apply, basisVec_apply, iotaVec_apply,
    basisMatrixInt_apply, basisVecInt_apply, iotaVecInt_apply, Int.cast_sum, Int.cast_mul,
    Int.cast_add, Int.cast_natCast, Int.cast_one, signedDelta_cast]

/-- For a coloring vector $c$, the transpose $D_c^T$ of the polydiagonal basis matrix is in
reduced row-echelon form. -/
theorem basisMatrix_transpose_rref {c : Fin n → ℤ} (hc : IsColoringVec c) :
    ∃ piv : Fin (colorDim c) → Fin n,
      StrictMono piv ∧
      (∀ r : Fin (colorDim c), ∀ col < piv r, (basisMatrix c)ᵀ r col = 0) ∧
      (∀ r : Fin (colorDim c), (basisMatrix c)ᵀ r (piv r) = 1) ∧
      (∀ r r' : Fin (colorDim c), r' ≠ r → (basisMatrix c)ᵀ r' (piv r) = 0) := by
  have hne : ∀ r : Fin (colorDim c),
      (Finset.univ.filter (fun i : Fin n ↦ c i = (r.val : ℤ) + 1)).Nonempty := by
    intro r
    have hmem : (r.val : ℤ) + 1 ∈ colorSet c := by
      rw [colorSet_eq_Icc hc, Finset.mem_Icc]
      omega
    obtain ⟨i, hi⟩ := exists_eq_of_mem_colorSet hc hmem
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let piv : Fin (colorDim c) → Fin n := fun r ↦
    (Finset.univ.filter (fun i : Fin n ↦ c i = (r.val : ℤ) + 1)).min' (hne r)
  have hpiv_eq : ∀ r : Fin (colorDim c), c (piv r) = (r.val : ℤ) + 1 := fun r ↦
    (Finset.mem_filter.mp (Finset.min'_mem _ (hne r))).2
  have hpiv_le : ∀ (r : Fin (colorDim c)) (i : Fin n), c i = (r.val : ℤ) + 1 → piv r ≤ i :=
    fun r i hi ↦ Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  refine ⟨piv, ?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ hr
    have h1 : (1 : ℤ) ≤ (r₁.val : ℤ) + 1 := by omega
    have hle : (r₁.val : ℤ) + 1 ≤ c (piv r₂) := by
      rw [hpiv_eq r₂]
      change r₁.val < r₂.val at hr
      omega
    obtain ⟨j, hjle, hjeq⟩ := hc.exists_le_eq_of_pos_le (piv r₂) h1 hle
    have hjne : j ≠ piv r₂ := by
      intro heq
      rw [heq, hpiv_eq r₂] at hjeq
      change r₁.val < r₂.val at hr
      omega
    exact lt_of_le_of_lt (hpiv_le r₁ j hjeq) (lt_of_le_of_ne hjle hjne)
  · intro r col hcol
    simp only [Matrix.transpose_apply, basisMatrix_apply, basisVec_apply]
    apply signedDelta_eq_zero_of_ne_abs (by omega)
    intro habs
    rcases le_or_gt 0 (c col) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at habs
      have hle := hpiv_le r col habs.symm
      exact not_lt_of_ge hle hcol
    · rw [abs_of_neg hneg] at habs
      obtain ⟨j, hjlt, hjeq⟩ :=
        hc.exists_lt_eq_of_eq_neg (i := col) (k := (r.val : ℤ) + 1) (by omega) (by omega)
      have hle := hpiv_le r j hjeq
      exact not_lt_of_ge hle (lt_trans hjlt hcol)
  · intro r
    simp only [Matrix.transpose_apply, basisMatrix_apply, basisVec_apply, hpiv_eq r,
      signedDelta_def, ↓reduceIte]
  · intro r r' hne'
    simp only [Matrix.transpose_apply, basisMatrix_apply, basisVec_apply, hpiv_eq r]
    apply signedDelta_eq_zero_of_ne_abs (by omega)
    rw [abs_of_nonneg (by omega)]
    intro heq
    exact hne' (Fin.ext (by omega))

/-- The Gram matrix $D_c^T D_c$ is diagonal, with $j$-th diagonal entry equal to the number of
indices $i$ satisfying $|c_i| = j + 1$. -/
theorem basisMatrix_transpose_mul_self (c : Fin n → ℤ) :
    (basisMatrix c)ᵀ * basisMatrix c =
      Matrix.diagonal (fun j : Fin (colorDim c) ↦
        ((Finset.univ.filter (fun i : Fin n ↦ |c i| = (j.val : ℤ) + 1)).card : ℝ)) := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  split_ifs with heq
  · subst heq
    have hterm : ∀ i : Fin n,
        basisMatrix c i j₁ * basisMatrix c i j₁ =
          if |c i| = (j₁.val : ℤ) + 1 then (1 : ℝ) else 0 := by
      intro i
      simp only [basisMatrix_apply, basisVec_apply]
      by_cases habs : |c i| = (j₁.val : ℤ) + 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd habs h), signedDelta_def]
        split_ifs with h1 h2
        · norm_num
        · norm_num
        · exfalso
          rcases le_or_gt 0 (c i) with h | h
          · rw [abs_of_nonneg h] at habs; exact h1 habs.symm
          · rw [abs_of_neg h] at habs; exact h2 (by omega)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h habs)]
        rw [signedDelta_eq_zero_of_ne_abs (by omega) (Ne.symm habs), zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_boole]
  · apply Finset.sum_eq_zero
    intro i _
    by_cases h1 : basisMatrix c i j₁ = 0
    · rw [h1, zero_mul]
    · by_cases h2 : basisMatrix c i j₂ = 0
      · rw [h2, mul_zero]
      · exact absurd (basisMatrix_row_at_most_one_nonzero c i j₁ j₂ h1 h2) heq

/-- For a coloring vector $c$, every diagonal entry of $D_c^T D_c$ is strictly positive. -/
theorem basisMatrix_gram_diag_pos {c : Fin n → ℤ} (hc : IsColoringVec c) (j : Fin (colorDim c)) :
    0 < ((Finset.univ.filter (fun i : Fin n ↦ |c i| = (j.val : ℤ) + 1)).card : ℝ) := by
  have hmem : (j.val : ℤ) + 1 ∈ colorSet c := by
    rw [colorSet_eq_Icc hc, Finset.mem_Icc]
    omega
  obtain ⟨_, i, hi⟩ := (mem_colorSet_iff c _).mp hmem
  exact Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

/-- The Moore–Penrose pseudoinverse $D_c^+ := (D_c^T D_c)^{-1} D_c^T$ of the polydiagonal basis
matrix $D_c$. -/
noncomputable def basisMatrixPinv (c : Fin n → ℤ) : Matrix (Fin (colorDim c)) (Fin n) ℝ :=
  ((basisMatrix c)ᵀ * basisMatrix c)⁻¹ * (basisMatrix c)ᵀ

theorem basisMatrixPinv_def (c : Fin n → ℤ) :
    basisMatrixPinv c = ((basisMatrix c)ᵀ * basisMatrix c)⁻¹ * (basisMatrix c)ᵀ := by
  rfl

/-- For a coloring vector $c$, the pseudoinverse $D_c^+$ is a left inverse of $D_c$, i.e.
$D_c^+ D_c = I_d$. -/
theorem basisMatrixPinv_mul_basisMatrix {c : Fin n → ℤ} (hc : IsColoringVec c) :
    basisMatrixPinv c * basisMatrix c = 1 := by
  rw [basisMatrixPinv_def, Matrix.mul_assoc]
  have hdet : IsUnit ((basisMatrix c)ᵀ * basisMatrix c).det := by
    rw [basisMatrix_transpose_mul_self c, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro j _
    exact ne_of_gt (basisMatrix_gram_diag_pos hc j)
  exact Matrix.nonsing_inv_mul _ hdet

private theorem basisMatrix_mulVec_eq_sum (c : Fin n → ℤ) (u : Fin (colorDim c) → ℝ) :
    (basisMatrix c).mulVec u = ∑ j : Fin (colorDim c), u j • basisVec c ((j.val : ℤ) + 1) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    basisMatrix_apply, mul_comm]

/-- Every vector of the form $D_c u$ lies in $\Delta_{\mathcal{P}_c}$. -/
theorem basisMatrix_mulVec_mem {c : Fin n → ℤ} (u : Fin (colorDim c) → ℝ) :
    (basisMatrix c).mulVec u ∈ colorPolydiagonalSubspace c := by
  rw [basisMatrix_mulVec_eq_sum]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (basisVec_mem_colorPolydiagonalSubspace c (by omega))

/-- For a coloring vector $c$, the map $v \mapsto D_c (D_c^+ v)$ acts as the identity on
$\Delta_{\mathcal{P}_c}$. -/
theorem basisMatrix_mulVec_basisMatrixPinv_mulVec {c : Fin n → ℤ} (hc : IsColoringVec c)
    {v : Fin n → ℝ} (hv : v ∈ colorPolydiagonalSubspace c) :
    (basisMatrix c).mulVec ((basisMatrixPinv c).mulVec v) = v := by
  let u : Fin (colorDim c) → ℝ := (polydiagonalBasis hc).repr ⟨v, hv⟩
  have hvu : v = (basisMatrix c).mulVec u := by
    have hsum := congr_arg Subtype.val ((polydiagonalBasis hc).sum_repr ⟨v, hv⟩)
    rw [basisMatrix_mulVec_eq_sum]
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, polydiagonalBasis_apply]
      using hsum.symm
  rw [hvu]
  exact congr_arg (basisMatrix c).mulVec
    (by rw [Matrix.mulVec_mulVec, basisMatrixPinv_mul_basisMatrix hc, Matrix.one_mulVec])

/-! ### Worked example for $c = (1, 0, 1, 2, -2)$ -/

/-- The color set of $c = (1, 0, 1, 2, -2)$ is $\{1, 2\}$. -/
theorem example_colorSet : colorSet (![1, 0, 1, 2, -2] : Fin 5 → ℤ) = {1, 2} := by
  rw [colorSet_def, colorSetLiteral_def]
  decide

/-- The dimension of $\Delta_{\mathcal{P}_c}$ for $c = (1, 0, 1, 2, -2)$ is $2$. -/
theorem example_colorDim : colorDim (![1, 0, 1, 2, -2] : Fin 5 → ℤ) = 2 := by
  rw [colorDim_def, example_colorSet]
  decide

/-- First basis vector $b^{(1)} = (1, 0, 1, 0, 0)$ for $c = (1, 0, 1, 2, -2)$. -/
theorem example_basisVec_one :
    basisVec (![1, 0, 1, 2, -2] : Fin 5 → ℤ) 1 = ![1, 0, 1, 0, 0] := by
  funext i
  fin_cases i <;> simp [basisVec_apply, signedDelta_def]

/-- Second basis vector $b^{(2)} = (0, 0, 0, 1, -1)$ for $c = (1, 0, 1, 2, -2)$. -/
theorem example_basisVec_two :
    basisVec (![1, 0, 1, 2, -2] : Fin 5 → ℤ) 2 = ![0, 0, 0, 1, -1] := by
  funext i
  fin_cases i <;> simp [basisVec_apply, signedDelta_def]

/-- Recovery identity $D_c \iota = c$ for $c = (1, 0, 1, 2, -2)$. -/
theorem example_basisMatrixInt_mulVec_iota :
    (basisMatrixInt (![1, 0, 1, 2, -2] : Fin 5 → ℤ)).mulVec
        (iotaVecInt (colorDim (![1, 0, 1, 2, -2] : Fin 5 → ℤ))) =
      ![1, 0, 1, 2, -2] :=
  basisMatrixInt_mulVec_iota isColoringVec_example313

/-- Explicit parametric description
$\Delta_{\mathcal{P}_c} = \{(a, 0, a, b, -b) \mid a, b \in \mathbb{R}\}$ for
$c = (1, 0, 1, 2, -2)$. -/
theorem example_mem_colorPolydiagonalSubspace_iff (v : Fin 5 → ℝ) :
    v ∈ colorPolydiagonalSubspace (![1, 0, 1, 2, -2] : Fin 5 → ℤ) ↔
      ∃ a b : ℝ, v = ![a, 0, a, b, -b] := by
  constructor
  · intro hv
    rw [mem_colorPolydiagonalSubspace_iff_three_conds] at hv
    refine ⟨v 0, v 3, ?_⟩
    funext i
    have hv1 : v 1 = 0 := hv.2.2 1 rfl
    have hv2 : v 2 = v 0 := hv.1 2 0 (by decide) rfl
    have hv4 : v 4 = -v 3 := hv.2.1 4 3 (by decide) rfl
    fin_cases i <;> simp [hv1, hv2, hv4]
  · rintro ⟨a, b, rfl⟩
    rw [mem_colorPolydiagonalSubspace_iff_three_conds]
    refine ⟨fun i j hne hij ↦ ?_, fun i j hne hij ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> simp_all

/-! ### Evenly tagged characterization -/

private theorem sum_basisVec_eq_card_sub (c : Fin n → ℤ) {k : ℤ} (hk : 0 < k) :
    ∑ i : Fin n, basisVec c k i =
      ((Finset.univ.filter (fun i : Fin n ↦ c i = k)).card : ℝ) -
        ((Finset.univ.filter (fun i : Fin n ↦ c i = -k)).card : ℝ) := by
  have hsplit : ∀ i : Fin n,
      basisVec c k i =
        (if c i = k then (1 : ℝ) else 0) - (if c i = -k then (1 : ℝ) else 0) := by
    intro i
    simp only [basisVec_apply, signedDelta_def]
    split_ifs <;> first | omega | norm_num
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole]

private theorem ncard_colorClass_eq_card_filter (c : Fin n → ℤ) (i : Fin n) :
    (colorClass c i).ncard = (Finset.univ.filter (fun j : Fin n ↦ c j = c i)).card := by
  have hset : colorClass c i = (Finset.univ.filter (fun j : Fin n ↦ c j = c i) : Set (Fin n)) := by
    ext j
    simp only [mem_colorClass_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      eq_comm]
  rw [hset, Set.ncard_coe_finset]

private theorem ncard_colorClassStar_eq_card_filter (c : Fin n → ℤ) (i : Fin n) :
    (colorClassStar c i).ncard = (Finset.univ.filter (fun j : Fin n ↦ c j = -c i)).card := by
  have hset :
      colorClassStar c i = (Finset.univ.filter (fun j : Fin n ↦ c j = -c i) : Set (Fin n)) := by
    ext j
    simp only [mem_colorClassStar_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and]
  rw [hset, Set.ncard_coe_finset]

/-- The tagged partition $\mathcal{P}_c$ is evenly tagged if and only if every basis vector
$b \in B_c$ has zero coordinate sum $\sum_i b_i = 0$. -/
theorem isEvenlyTagged_taggedPartitionOfVec_iff (c : Fin n → ℤ) :
    (taggedPartitionOfVec c).IsEvenlyTagged ↔ ∀ b ∈ basisSet c, ∑ i : Fin n, b i = 0 := by
  rw [TaggedPartition.isEvenlyTagged_iff]
  simp only [taggedPartitionOfVec_dom, taggedPartitionOfVec_parts, taggedPartitionOfVec_star]
  constructor
  · rintro ⟨_, hcard⟩ b hb
    rw [mem_basisSet_iff] at hb
    obtain ⟨k, hk, rfl⟩ := hb
    have hkpos := pos_of_mem_colorSet hk
    obtain ⟨_, i, hi⟩ := (mem_colorSet_iff c k).mp hk
    have hci_eq : (colorClass c i).ncard = (colorClassStar c i).ncard := by
      have h := hcard (colorClass c i) ((mem_colorParts_iff c _).mpr ⟨i, rfl⟩)
      rwa [colorStar_colorClass] at h
    rw [ncard_colorClass_eq_card_filter, ncard_colorClassStar_eq_card_filter] at hci_eq
    rw [sum_basisVec_eq_card_sub c hkpos]
    rcases le_or_gt 0 (c i) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at hi
      rw [hi] at hci_eq
      rw [hci_eq, sub_self]
    · rw [abs_of_neg hneg] at hi
      have hci : c i = -k := by omega
      rw [hci, neg_neg] at hci_eq
      rw [hci_eq, sub_self]
  · intro hsum
    have hcard_all : ∀ i : Fin n, (colorClass c i).ncard = (colorClassStar c i).ncard := by
      intro i
      rw [ncard_colorClass_eq_card_filter, ncard_colorClassStar_eq_card_filter]
      by_cases hci : c i = 0
      · simp [hci]
      · have hkmem : |c i| ∈ colorSet c := by
          rw [mem_colorSet_iff]
          exact ⟨abs_ne_zero.mpr hci, i, rfl⟩
        have hkpos : 0 < |c i| := abs_pos.mpr hci
        have hb0 : ∑ j : Fin n, basisVec c |c i| j = 0 :=
          hsum _ ((mem_basisSet_iff c _).mpr ⟨|c i|, hkmem, rfl⟩)
        rw [sum_basisVec_eq_card_sub c hkpos] at hb0
        have hnat :
            (Finset.univ.filter (fun j : Fin n ↦ c j = |c i|)).card =
              (Finset.univ.filter (fun j : Fin n ↦ c j = -|c i|)).card := by
          exact_mod_cast sub_eq_zero.mp hb0
        rcases lt_or_gt_of_ne hci with hneg | hpos
        · rw [abs_of_neg hneg, neg_neg] at hnat
          exact hnat.symm
        · rw [abs_of_pos hpos] at hnat
          exact hnat
    refine ⟨?_, ?_⟩
    · ext A
      simp only [mem_colorDom_iff, and_iff_left_iff_imp, mem_colorParts_iff]
      rintro ⟨i, rfl⟩
      rw [colorStar_colorClass]
      have hpos : 0 < (colorClassStar c i).ncard := by
        rw [← hcard_all i]
        exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨i, mem_colorClass_self c i⟩
      exact Set.nonempty_of_ncard_ne_zero (ne_of_gt hpos)
    · intro A hA
      rw [mem_colorParts_iff] at hA
      obtain ⟨i, rfl⟩ := hA
      rw [colorStar_colorClass]
      exact hcard_all i

end Papers.arxiv_2411_10904
