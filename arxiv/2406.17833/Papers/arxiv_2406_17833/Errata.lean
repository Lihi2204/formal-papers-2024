module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreya Dhar, "Classification of Certain
   Regular Subalgebras of $\mathfrak{sl}(n, \mathbb C)$ up to Conjugacy", arXiv:2406.17833,
   https://arxiv.org/abs/2406.17833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17833.CodimOne
public import Papers.arxiv_2406_17833.CodimTwoClass
public import Papers.arxiv_2406_17833.DimTwo
public import Papers.arxiv_2406_17833.CodimK

/-!
# Counterexamples for Source Discrepancies

This module provides explicit, genuine-carrier counterexamples in $\mathfrak{sl}(n, \mathbb C)$
under all standing and local hypotheses of `arXiv:2406.17833` for the nine mathematical errata
documented in `README.md#formalization-notes`.

## Main declarations

* `erratum_borel_dim_off_by_one`: the Borel subalgebra `upperSL 2` has dimension $2 \neq 3$, and
  the codimension-1 subalgebra `algWithoutE 0` in $\mathfrak{sl}(2, \mathbb C)$ has dimension
  $1 \neq 2$.
* `erratum_derivedTerm_vs_lcsTerm`: at $n = 5$, the third derived series term of both
  `nilpWithoutE 1` and `nilpWithoutE 0` has column rank $0$, whereas the lower central series term
  `lcsTerm _ 2` separates them with column ranks $1$ and $2$.
* `erratum_slConj_hSimple_not_diag_full`, `erratum_slConj_hSimple_not_diag_codimOne`: explicit
  upper-triangular shear matrices in $\mathrm{SL}(n, \mathbb C)$ normalizing `upperSL 2` and
  `algWithoutE 0` in $\mathfrak{sl}(3, \mathbb C)$ that conjugate simple coroots $H_k$ outside the
  diagonal Cartan subalgebra; moreover $H_0 \notin Z(\mathfrak{b}_2)$.
* `erratum_sec32_interior_swap`, `erratum_sec32_last_index_off_by_one`: counterexamples to the
  diagonal-generator conjugacy claims for codimension-1 nilpotent parts at interior and last
  indices.
* `erratum_codimTwo_M_all_pairs`, `erratum_codimTwo_transposition_product`: in codimension 2,
  `finsetM 3` has cardinality $4$ containing both $M_{0,0}$ and $M_{1,0}$, and the product of
  adjacent transpositions $\tau_{1,2} \tau_{0,1}$ is a $3$-cycle rather than $\tau_{0,2}$.
* `erratum_dimTwo_card_A1`, `erratum_dimTwo_B1_nilpotentDim`: in dimension 2, `finsetA1 4` has
  cardinality $3 \neq 15$, and representatives of classes $B_1$ and $B_3$ both have nilpotent
  dimension $1$.
* `erratum_codimK_commutator_case1`, `erratum_codimK_commutator_case4`,
  `erratum_codimK_gt_two_row_col_conjugate`: counterexamples to the commutator codimension table
  entries for diagonal families and to pairwise non-conjugacy between row and column families for
  $k > 2$.
* `erratum_sec31_full_hMat_same_first_index`: counterexample to the backward direction of Lemma
  `conjugacy of H for full nilpotent basis` at $n = 3$ ($H_{0,1}$ vs. $H_{0,2}$).
* `erratum_codimTwo_nilpNR_subspace_ne`, `erratum_codimTwo_nilpNC_subspace_ne`: counterexamples to
  the literal coordinate-subspace equalities in Lemmas `R_i conjugation` and `C_i conjugation` at
  $n = 4$, $i = 0$.

## Source correspondence

Corresponds to `README.md#formalization-notes` for `arXiv:2406.17833`. All proofs use only
standard Lean axioms.
-/

namespace Papers.arxiv_2406_17833

open LieAlgebra.SpecialLinear

public section

/-! ### Private helpers -/

/-- Any pair `(a, b)` in the `m`-th iterated square `supportSqPow S m` of a strictly
upper-triangular support `S` satisfies `a + 2 ^ m ≤ b`. -/
private lemma add_two_pow_le_of_mem_supportSqPow {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : S ⊆ upperPairs n) :
    ∀ (m : ℕ) {p : Fin n × Fin n}, p ∈ supportSqPow S m → p.1.val + 2 ^ m ≤ p.2.val
  | 0, ⟨a, b⟩, hp => by
    rw [supportSqPow_zero] at hp
    have hlt : a < b := mem_upperPairs_iff.mp (hS hp)
    exact Nat.succ_le_of_lt hlt
  | m + 1, ⟨a, b⟩, hp => by
    rw [supportSqPow_succ] at hp
    obtain ⟨_, r, har, hrb⟩ := mem_supportMul_iff.mp hp
    have h1 := add_two_pow_le_of_mem_supportSqPow hS m har
    have h2 := add_two_pow_le_of_mem_supportSqPow hS m hrb
    dsimp only at h1 h2 ⊢
    rw [pow_succ]
    omega

/-- Elementary upper-triangular shear matrix `I + E_{a, b}` in `SL(n, ℂ)` for `a < b`. -/
private def upperShearSL {n : ℕ} (a b : Fin n) (hab : a < b) :
    Matrix.SpecialLinearGroup (Fin n) ℂ :=
  ⟨1 + Matrix.single a b (1 : ℂ), by
    have htri : Matrix.BlockTriangular (1 + Matrix.single a b (1 : ℂ)) id := by
      intro i j hij
      have hne : j ≠ i := ne_of_lt hij
      simp only [Matrix.add_apply, Matrix.one_apply_ne hne.symm, zero_add, Matrix.single_apply]
      split_ifs with h
      · exact absurd (lt_trans (h.1 ▸ hab) (h.2.symm ▸ hij)) (lt_irrefl _)
      · rfl
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    split_ifs with h
    · exact absurd (h.1.trans h.2.symm) (ne_of_lt hab)
    · rw [add_zero]⟩

private lemma coe_upperShearSL {n : ℕ} (a b : Fin n) (hab : a < b) :
    ((upperShearSL a b hab : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      1 + Matrix.single a b (1 : ℂ) := rfl

private lemma coe_inv_upperShearSL {n : ℕ} (a b : Fin n) (hab : a < b) :
    (((upperShearSL a b hab)⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) =
      1 - Matrix.single a b (1 : ℂ) := by
  have hsq : (Matrix.single a b (1 : ℂ)) * (Matrix.single a b (1 : ℂ)) = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Matrix.single_apply]
    split_ifs with h1 h2
    · exact absurd (h2.1.trans h1.2.symm) (ne_of_lt hab)
    · simp
    · simp
    · simp
  have hmul : ((upperShearSL a b hab : Matrix.SpecialLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) * (1 - Matrix.single a b (1 : ℂ)) = 1 := by
    rw [coe_upperShearSL, add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hsq]
    abel
  have hleft : (((upperShearSL a b hab)⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) *
      ((upperShearSL a b hab : Matrix.SpecialLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  calc
    (((upperShearSL a b hab)⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      = (((upperShearSL a b hab)⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) *
        (((upperShearSL a b hab : Matrix.SpecialLinearGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) * (1 - Matrix.single a b (1 : ℂ))) := by
        rw [hmul, mul_one]
    _ = 1 - Matrix.single a b (1 : ℂ) := by
        rw [← Matrix.mul_assoc, hleft, one_mul]

private lemma single_mul_apply {n : ℕ} (a b i j : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.single a b (1 : ℂ) * M) i j = if i = a then M b j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp [Matrix.single_apply, eq_comm]
  · intro k _ hkb
    simp [hkb.symm]
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma mul_single_apply {n : ℕ} (a b i j : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) :
    (M * Matrix.single a b (1 : ℂ)) i j = if j = b then M i a else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp [Matrix.single_apply, eq_comm]
  · intro k _ hka
    simp [hka.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma single_mul_single_apply {n : ℕ} (a b i j : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.single a b (1 : ℂ) * M * Matrix.single a b (1 : ℂ)) i j =
      if i = a ∧ j = b then M b a else 0 := by
  rw [mul_single_apply, single_mul_apply]
  by_cases h1 : i = a <;> by_cases h2 : j = b <;> simp [h1, h2]

/-- Entrywise formula for conjugating `X` by `upperShearSL a b hab`:
`(I + E_{ab}) X (I - E_{ab}) = X + E_{ab} X - X E_{ab} - E_{ab} X E_{ab}`. -/
private lemma val_slConj_upperShearSL_apply {n : ℕ} (a b : Fin n) (hab : a < b)
    (X : sl (Fin n) ℂ) (i j : Fin n) :
    (slConj (upperShearSL a b hab) X).val i j =
      X.val i j + (if i = a then X.val b j else 0) -
        (if j = b then X.val i a else 0) -
        (if i = a ∧ j = b then X.val b a else 0) := by
  rw [val_slConj, coe_upperShearSL, coe_inv_upperShearSL]
  have hmul : (1 + Matrix.single a b (1 : ℂ)) * X.val * (1 - Matrix.single a b (1 : ℂ)) =
      X.val + Matrix.single a b (1 : ℂ) * X.val -
        X.val * Matrix.single a b (1 : ℂ) -
        Matrix.single a b (1 : ℂ) * X.val * Matrix.single a b (1 : ℂ) := by
    noncomm_ring
  rw [hmul, Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply,
    single_mul_single_apply, single_mul_apply, mul_single_apply]

/-- Entrywise formula for inverse conjugation by `upperShearSL a b hab`:
`(I - E_{ab}) X (I + E_{ab}) = X - E_{ab} X + X E_{ab} - E_{ab} X E_{ab}`. -/
private lemma val_slConj_inv_upperShearSL_apply {n : ℕ} (a b : Fin n) (hab : a < b)
    (X : sl (Fin n) ℂ) (i j : Fin n) :
    (slConj (upperShearSL a b hab)⁻¹ X).val i j =
      X.val i j - (if i = a then X.val b j else 0) +
        (if j = b then X.val i a else 0) -
        (if i = a ∧ j = b then X.val b a else 0) := by
  rw [val_slConj, inv_inv, coe_upperShearSL, coe_inv_upperShearSL]
  have hmul : (1 - Matrix.single a b (1 : ℂ)) * X.val * (1 + Matrix.single a b (1 : ℂ)) =
      X.val - Matrix.single a b (1 : ℂ) * X.val +
        X.val * Matrix.single a b (1 : ℂ) -
        Matrix.single a b (1 : ℂ) * X.val * Matrix.single a b (1 : ℂ) := by
    noncomm_ring
  rw [hmul, Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply,
    single_mul_single_apply, single_mul_apply, mul_single_apply]

/-- Conjugation by an upper-triangular shear `upperShearSL a b hab` maps `upperSL n` into
itself. -/
private lemma slConj_upperShearSL_mem_upperSL {n : ℕ} (a b : Fin n) (hab : a < b)
    {X : sl (Fin n) ℂ} (hX : X ∈ upperSL n) :
    slConj (upperShearSL a b hab) X ∈ upperSL n := by
  rw [mem_upperSL_iff] at hX ⊢
  intro i j hij
  rw [val_slConj_upperShearSL_apply]
  have hXij : X.val i j = 0 := hX i j hij
  have h1 : (if i = a then X.val b j else 0) = 0 := by
    split_ifs with h
    · exact hX b j (lt_trans (h ▸ hij) hab)
    · rfl
  have h2 : (if j = b then X.val i a else 0) = 0 := by
    split_ifs with h
    · exact hX i a (lt_trans hab (h ▸ hij))
    · rfl
  have h3 : (if i = a ∧ j = b then X.val b a else 0) = 0 := by
    split_ifs with h
    · exact hX b a hab
    · rfl
  rw [hXij, h1, h2, h3]
  ring

/-- Inverse conjugation by an upper-triangular shear `upperShearSL a b hab` maps `upperSL n` into
itself. -/
private lemma slConj_inv_upperShearSL_mem_upperSL {n : ℕ} (a b : Fin n) (hab : a < b)
    {X : sl (Fin n) ℂ} (hX : X ∈ upperSL n) :
    slConj (upperShearSL a b hab)⁻¹ X ∈ upperSL n := by
  rw [mem_upperSL_iff] at hX ⊢
  intro i j hij
  rw [val_slConj_inv_upperShearSL_apply]
  have hXij : X.val i j = 0 := hX i j hij
  have h1 : (if i = a then X.val b j else 0) = 0 := by
    split_ifs with h
    · exact hX b j (lt_trans (h ▸ hij) hab)
    · rfl
  have h2 : (if j = b then X.val i a else 0) = 0 := by
    split_ifs with h
    · exact hX i a (lt_trans hab (h ▸ hij))
    · rfl
  have h3 : (if i = a ∧ j = b then X.val b a else 0) = 0 := by
    split_ifs with h
    · exact hX b a hab
    · rfl
  rw [hXij, h1, h2, h3]
  ring

/-! ### Erratum 1: Borel dimension off-by-1 -/

/-- Counterexample to the claimed Borel dimension `n(n + 1)/2` and codimension-1 dimension
`n(n + 1)/2 - 1` in $\mathfrak{sl}(n, \mathbb C)$: at $n = 2$, `upperSL 2` has dimension $2$
(not $3$) and `algWithoutE 0` has dimension $1$ (not $2$). -/
theorem erratum_borel_dim_off_by_one :
    Module.finrank ℂ (upperSL 2) = 2 ∧
    Module.finrank ℂ (upperSL 2) ≠ 2 * (2 + 1) / 2 ∧
    Module.finrank ℂ (algWithoutE (n := 2) (0 : Fin 1)) = 1 ∧
    Module.finrank ℂ (algWithoutE (n := 2) (0 : Fin 1)) ≠ 2 * (2 + 1) / 2 - 1 := by
  have h1 : Module.finrank ℂ (upperSL 2) = 2 := by
    rw [finrank_upperSL_eq (n := 2) (by omega)]
  have h2 : Module.finrank ℂ (algWithoutE (n := 2) (0 : Fin 1)) = 1 := by
    rw [finrank_algWithoutE_eq (n := 2) (0 : Fin 1)]
  refine ⟨h1, ?_, h2, ?_⟩ <;> omega

/-! ### Erratum 2: Derived series vs. lower central series -/

/-- Counterexample to separating codimension-1 nilpotent regular subalgebras by the derived
series: at $n = 5$ with $i = 1$ and $j = 0$ (0-indexed), the third derived series term vanishes
for both `nilpWithoutE i` and `nilpWithoutE j` (column rank $0$), whereas the lower central
series term `lcsTerm _ 2` separates them with column ranks $1$ and $2$. -/
theorem erratum_derivedTerm_vs_lcsTerm :
    let i : Fin 4 := ⟨1, by omega⟩
    let j : Fin 4 := ⟨0, by omega⟩
    colRank (derivedTerm (nilpWithoutE (n := 5) i) 3) = 0 ∧
    colRank (derivedTerm (nilpWithoutE (n := 5) j) 3) = 0 ∧
    colRank (lcsTerm (nilpWithoutE (n := 5) i) 2) = 1 ∧
    colRank (lcsTerm (nilpWithoutE (n := 5) j) 2) = 2 := by
  intro i j
  have hder : ∀ k : Fin 4, colRank (derivedTerm (nilpWithoutE (n := 5) k) 3) = 0 := by
    intro k
    rw [nilpWithoutE_def,
      derivedTerm_mkStdRegular_nilpotent (pairsWithoutE (n := 5) k)
        (pairsWithoutE_subset_upperPairs (n := 5) k)
        (isTransClosed_pairsWithoutE (n := 5) k) 3,
      colRank_mkStdRegular_nilpotent _
        (Finset.Subset.trans (supportSqPow_subset (isTransClosed_pairsWithoutE (n := 5) k) 3)
          (pairsWithoutE_subset_upperPairs (n := 5) k))
        (isTransClosed_supportSqPow (isTransClosed_pairsWithoutE (n := 5) k) 3)]
    have hemp : supportSqPow (pairsWithoutE (n := 5) k) 3 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hle := add_two_pow_le_of_mem_supportSqPow
        (pairsWithoutE_subset_upperPairs (n := 5) k) 3 hp
      have hlt : p.2.val < 5 := p.2.isLt
      omega
    rw [hemp, Finset.image_empty, Finset.card_empty]
  have hlcs := leftActionSpace_lcsTerm_nilpWithoutE_eq (n := 5) i
  have hji : j < i := by decide
  exact ⟨hder i, hder j, hlcs.2.1, (hlcs.2.2 j hji).2⟩

/-! ### Erratum 3: Conjugation of `H_k` is not diagonal -/

/-- Counterexample to the claim that conjugation preserving `upperSL n` keeps simple coroots
diagonal or that simple coroots lie in the center of `upperSL n`: at $n = 2$, the shear
$g = I + E_{0,1} \in \mathrm{SL}(2, \mathbb C)$ normalizes `upperSL 2`, yet conjugates $H_0$
outside `diagSL 2`; moreover $H_0 \notin Z(\mathfrak{b}_2)$. -/
theorem erratum_slConj_hSimple_not_diag_full :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (upperSL 2).map (slConj g).toLieHom = upperSL 2 ∧
      slConj g (hSimple (n := 2) (0 : Fin 1)) ∉ diagSL 2 ∧
      hSimple (n := 2) (0 : Fin 1) ∉ centerSub (upperSL 2) := by
  let g := upperShearSL (0 : Fin 2) 1 (by decide)
  have hc0 : idxCast (n := 2) (0 : Fin 1) = (0 : Fin 2) := Fin.ext (by simp)
  have hs0 : idxSucc (n := 2) (0 : Fin 1) = (1 : Fin 2) := Fin.ext (by simp)
  refine ⟨g, ?_, ?_, ?_⟩
  · ext X
    simp only [LieSubalgebra.mem_map]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact slConj_upperShearSL_mem_upperSL 0 1 (by decide) hY
    · intro hX
      refine ⟨slConj g⁻¹ X, slConj_inv_upperShearSL_mem_upperSL 0 1 (by decide) hX, ?_⟩
      change slConj g (slConj g⁻¹ X) = X
      rw [← slConj_mul, mul_inv_cancel, slConj_one]
  · intro hdiag
    have h01 : (slConj g (hSimple (n := 2) (0 : Fin 1))).val (0 : Fin 2) 1 = 0 :=
      (mem_diagSL_iff.mp hdiag) (by decide)
    rw [val_slConj_upperShearSL_apply] at h01
    simp only [val_hSimple_apply, hc0, hs0, Fin.isValue] at h01
    norm_num at h01
  · intro hcent
    have hbr := (mem_centerSub_iff.mp hcent).2 (eMat (0 : Fin 2) 1 (by decide))
      (strictlyUpperSL_le_upperSL 2 (eMat_mem_strictlyUpperSL (by decide)))
    have hval := congrArg (fun M : sl (Fin 2) ℂ ↦ M.val (0 : Fin 2) 1) hbr
    rw [lie_eMat_hSimple] at hval
    simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, val_eMat_apply, hc0, hs0,
      Fin.isValue, ZeroMemClass.coe_zero, Matrix.zero_apply] at hval
    norm_num at hval

/-- Counterexample to the claim that conjugation preserving `algWithoutE i` keeps simple coroots
diagonal: at $n = 3$, the shear $g = I + E_{0,2} \in \mathrm{SL}(3, \mathbb C)$ normalizes
`algWithoutE 0`, yet conjugates $H_0$ outside `diagSL 3`. -/
theorem erratum_slConj_hSimple_not_diag_codimOne :
    ∃ g : Matrix.SpecialLinearGroup (Fin 3) ℂ,
      (algWithoutE (n := 3) (0 : Fin 2)).map (slConj g).toLieHom =
        algWithoutE (n := 3) (0 : Fin 2) ∧
      slConj g (hSimple (n := 3) (0 : Fin 2)) ∉ diagSL 3 := by
  let g := upperShearSL (0 : Fin 3) 2 (by decide)
  have hc0 : idxCast (n := 3) (0 : Fin 2) = (0 : Fin 3) := Fin.ext (by simp)
  have hs0 : idxSucc (n := 3) (0 : Fin 2) = (1 : Fin 3) := Fin.ext (by simp)
  have hmem_iff : ∀ X : sl (Fin 3) ℂ,
      X ∈ algWithoutE (n := 3) (0 : Fin 2) ↔ X ∈ upperSL 3 ∧ X.val (0 : Fin 3) 1 = 0 := by
    intro X
    rw [algWithoutE_def, mem_mkStdRegular_iff]
    constructor
    · rintro ⟨hup, hzero, _⟩
      refine ⟨hup, hzero ((0 : Fin 3), (1 : Fin 3)) (mem_upperPairs_iff.mpr (by decide)) ?_⟩
      simp [mem_pairsWithoutE_iff, hc0, hs0]
    · rintro ⟨hup, h01⟩
      refine ⟨hup, ?_, fun k hk ↦ absurd (Finset.mem_univ k) hk⟩
      intro p hp hnot
      rw [mem_pairsWithoutE_iff] at hnot
      have heq : p = (idxCast (n := 3) (0 : Fin 2), idxSucc (n := 3) (0 : Fin 2)) := by
        by_contra hne
        exact hnot ⟨hne, mem_upperPairs_iff.mp hp⟩
      rw [heq, hc0, hs0]
      exact h01
  refine ⟨g, ?_, ?_⟩
  · ext X
    simp only [LieSubalgebra.mem_map]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      rw [hmem_iff] at hY ⊢
      refine ⟨slConj_upperShearSL_mem_upperSL 0 2 (by decide) hY.1, ?_⟩
      change (slConj g Y).val 0 1 = 0
      rw [val_slConj_upperShearSL_apply]
      have h21 : Y.val (2 : Fin 3) 1 = 0 := (mem_upperSL_iff.mp hY.1) 2 1 (by decide)
      simp [hY.2, h21]
    · intro hX
      rw [hmem_iff] at hX
      refine ⟨slConj g⁻¹ X, ?_, ?_⟩
      · rw [hmem_iff]
        refine ⟨slConj_inv_upperShearSL_mem_upperSL 0 2 (by decide) hX.1, ?_⟩
        rw [val_slConj_inv_upperShearSL_apply]
        have h21 : X.val (2 : Fin 3) 1 = 0 := (mem_upperSL_iff.mp hX.1) 2 1 (by decide)
        simp [hX.2, h21]
      · change slConj g (slConj g⁻¹ X) = X
        rw [← slConj_mul, mul_inv_cancel, slConj_one]
  · intro hdiag
    have h02 : (slConj g (hSimple (n := 3) (0 : Fin 2))).val (0 : Fin 3) 2 = 0 :=
      (mem_diagSL_iff.mp hdiag) (by decide)
    rw [val_slConj_upperShearSL_apply] at h02
    simp only [val_hSimple_apply, hc0, hs0, Fin.isValue] at h02
    norm_num at h02

/-! ### Erratum 4: Parabolic normalizer and `H_{pq}` conjugacy -/

/-- Counterexample showing that at $n = 5$ and $i = 0$ (0-indexed), swapping the indices
`{0, 1}` conjugates the regular subalgebra with nilpotent part `nilpWithoutE 0` and diagonal
generator $H_{0,2}$ to the one with diagonal generator $H_{1,2}$. -/
theorem erratum_sec32_interior_swap :
    let i : Fin 4 := ⟨0, by omega⟩
    IsSLConjugate
      (mkRegularDiag (pairsWithoutE (n := 5) i) (isTransClosed_pairsWithoutE (n := 5) i)
        (Submodule.span ℂ {hMat (0 : Fin 5) 2}))
      (mkRegularDiag (pairsWithoutE (n := 5) i) (isTransClosed_pairsWithoutE (n := 5) i)
        (Submodule.span ℂ {hMat (1 : Fin 5) 2})) := by
  intro i
  rw [isSLConjugate_nilpWithoutE_span_hMat_singleton_iff (by decide : (0 : Fin 5) < 2)
    (by decide : (1 : Fin 5) < 2)]
  have hc : idxCast (n := 5) i = (0 : Fin 5) := Fin.ext (by simp [i])
  have hs : idxSucc (n := 5) i = (1 : Fin 5) := Fin.ext (by simp [i])
  rw [hc, hs]
  refine ⟨rfl, Or.inr ?_⟩
  decide

/-- Counterexample at the final index $i = n - 2$ ($n = 4$, $i = 2$, 0-indexed): the transposition
swaps indices $\{2, 3\}$, so `H_{0,1}` is not conjugate to `H_{0,2}`, whereas `H_{0,2}` is
conjugate to `H_{0,3}`. -/
theorem erratum_sec32_last_index_off_by_one :
    let i : Fin 3 := ⟨2, by omega⟩
    ¬ IsSLConjugate
        (mkRegularDiag (pairsWithoutE (n := 4) i) (isTransClosed_pairsWithoutE (n := 4) i)
          (Submodule.span ℂ {hMat (0 : Fin 4) 1}))
        (mkRegularDiag (pairsWithoutE (n := 4) i) (isTransClosed_pairsWithoutE (n := 4) i)
          (Submodule.span ℂ {hMat (0 : Fin 4) 2})) ∧
    IsSLConjugate
      (mkRegularDiag (pairsWithoutE (n := 4) i) (isTransClosed_pairsWithoutE (n := 4) i)
        (Submodule.span ℂ {hMat (0 : Fin 4) 2}))
      (mkRegularDiag (pairsWithoutE (n := 4) i) (isTransClosed_pairsWithoutE (n := 4) i)
        (Submodule.span ℂ {hMat (0 : Fin 4) 3})) := by
  intro i
  have hc : idxCast (n := 4) i = (2 : Fin 4) := Fin.ext (by simp [i])
  have hs : idxSucc (n := 4) i = (3 : Fin 4) := Fin.ext (by simp [i])
  constructor
  · rw [isSLConjugate_nilpWithoutE_span_hMat_singleton_iff (by decide : (0 : Fin 4) < 1)
      (by decide : (0 : Fin 4) < 2), hc, hs]
    decide
  · rw [isSLConjugate_nilpWithoutE_span_hMat_singleton_iff (by decide : (0 : Fin 4) < 2)
      (by decide : (0 : Fin 4) < 3), hc, hs]
    refine ⟨rfl, Or.inr ?_⟩
    decide

/-! ### Erratum 5: Codimension-2 `M_{ij}` range and transposition product -/

/-- Counterexample showing that at $n = 3$, the mixed codimension-2 family `finsetM 3` has
cardinality $4 = (3 - 1)^2$ and includes both diagonal pairs `(0, 0)` and reversed pairs
`(1, 0)` rather than only `i < j`. -/
theorem erratum_codimTwo_M_all_pairs :
    (finsetM 3).card = 4 ∧
    algM (n := 3) (0 : Fin 2) 0 ∈ finsetM 3 ∧
    algM (n := 3) (1 : Fin 2) 0 ∈ finsetM 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_finsetM]
  · exact mem_finsetM_iff.mpr ⟨0, 0, rfl⟩
  · exact mem_finsetM_iff.mpr ⟨1, 0, rfl⟩

/-- Counterexample showing that the product of adjacent transpositions `swap 1 2 * swap 0 1` in
`Equiv.Perm (Fin 3)` is a $3$-cycle and does not equal the transposition `swap 0 2`. -/
theorem erratum_codimTwo_transposition_product :
    Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap (0 : Fin 3) 2 := by
  decide

/-! ### Erratum 6: Dimension-2 `A_1` count formula and `B_1` nilpotent dimension -/

/-- Counterexample to the dimension-2 class $A_1$ count polynomial: at $n = 4$, `finsetA1 4` has
cardinality $3$, whereas $(4^4 - 2 \cdot 4^3 - 4^2 + 2 \cdot 4) / 8 = 15$. -/
theorem erratum_dimTwo_card_A1 :
    (finsetA1 4).card = 3 ∧
    (finsetA1 4).card ≠ (4 ^ 4 - 2 * 4 ^ 3 - 4 ^ 2 + 2 * 4) / 8 := by
  have hcard : (finsetA1 4).card = 3 := by
    rw [card_finsetA1]
    decide
  exact ⟨hcard, by omega⟩

/-- Counterexample to the claim that class $B_1$ has a different nilpotent dimension from class
$B_3$: at $n = 4$, explicit subalgebras in `classB1 4` and `classB3 4` both have nilpotent
dimension $1$. -/
theorem erratum_dimTwo_B1_nilpotentDim :
    let L1 := algB (0 : Fin 4) 1 (by decide) ⟨2, by omega⟩
    let L3 := algB (0 : Fin 4) 1 (by decide) ⟨0, by omega⟩
    L1 ∈ classB1 4 ∧ L3 ∈ classB3 4 ∧ nilpotentDim L1 = 1 ∧ nilpotentDim L3 = 1 := by
  intro L1 L3
  have hc2 : idxCast (n := 4) (⟨2, by omega⟩ : Fin 3) = (2 : Fin 4) := Fin.ext (by simp)
  have hs2 : idxSucc (n := 4) (⟨2, by omega⟩ : Fin 3) = (3 : Fin 4) := Fin.ext (by simp)
  have hc0 : idxCast (n := 4) (⟨0, by omega⟩ : Fin 3) = (0 : Fin 4) := Fin.ext (by simp)
  have hs0 : idxSucc (n := 4) (⟨0, by omega⟩ : Fin 3) = (1 : Fin 4) := Fin.ext (by simp)
  refine ⟨?_, ?_, nilpotentDim_algB _ _, nilpotentDim_algB _ _⟩
  · refine mem_classB1_iff.mpr ⟨0, 1, by decide, ⟨2, by omega⟩, ?_, ?_, ?_, ?_, rfl⟩
    · rw [hc2]; decide
    · rw [hs2]; decide
    · rw [hc2]; decide
    · rw [hs2]; decide
  · refine mem_classB3_iff.mpr ⟨⟨0, by omega⟩, ?_⟩
    simp only [L3, hc0, hs0]

/-! ### Erratum 7: Codimension-`k` commutator codimension table and `k > 2` conjugacy -/

/-- Counterexample to the interior diagonal commutator codimension entry: at $n = 6$, $k = 2$,
$i = 1$ (0-indexed), the commutator codimension of `diagAlgK 6 2 i` in `superUpperPairs 6` is
$3 \neq 2k = 4$, and `diagAlgK 6 2 i` has the same commutator dimension as `rowAlgK 6 2 i`. -/
theorem erratum_codimK_commutator_case1 :
    let i : Fin 4 := ⟨1, by omega⟩
    (superUpperPairs 6 \ supportMul (diagPairsK 6 2 i) (diagPairsK 6 2 i)).card = 3 ∧
    3 ≠ 2 * 2 ∧
    Module.finrank ℂ (commutatorSub (diagAlgK 6 2 i)) =
      Module.finrank ℂ (commutatorSub (rowAlgK 6 2 i)) := by
  intro i
  have hcard : (superUpperPairs 6 \ supportMul (diagPairsK 6 2 i) (diagPairsK 6 2 i)).card = 3 := by
    rw [card_sdiff_supportMul_diagPairsK (n := 6) (k := 2) (by omega) i]
    decide
  have hdim : Module.finrank ℂ (commutatorSub (diagAlgK 6 2 i)) =
      Module.finrank ℂ (commutatorSub (rowAlgK 6 2 i)) := by
    have h := finrank_commutatorSub_rowAlgK_eq_add (n := 6) (k := 2) (by omega) i
    omega
  exact ⟨hcard, by omega, hdim⟩

/-- Counterexample to the boundary diagonal commutator codimension entry: at $n = 5$, $k = 2$,
$i = 0$ (0-indexed), the commutator codimension of `diagAlgK 5 2 i` in `superUpperPairs 5` is
$2 \neq 2k - 1 = 3$. -/
theorem erratum_codimK_commutator_case4 :
    let i : Fin 3 := ⟨0, by omega⟩
    (superUpperPairs 5 \ supportMul (diagPairsK 5 2 i) (diagPairsK 5 2 i)).card = 2 ∧
    2 ≠ 2 * 2 - 1 := by
  intro i
  have hcard : (superUpperPairs 5 \ supportMul (diagPairsK 5 2 i) (diagPairsK 5 2 i)).card = 2 := by
    rw [card_sdiff_supportMul_diagPairsK (n := 5) (k := 2) (by omega) i]
    decide
  exact ⟨hcard, by omega⟩

/-- Counterexample to pairwise non-conjugacy between row and column families for $k > 2$: at
$n = 4$, $k = 3$, $i = 0$, the subalgebras `rowAlgK 4 3 i` and `colAlgK 4 3 i` are
$\mathrm{SL}(4, \mathbb C)$-conjugate. -/
theorem erratum_codimK_gt_two_row_col_conjugate :
    let i : Fin 1 := ⟨0, by omega⟩
    IsSLConjugate (rowAlgK 4 3 i) (colAlgK 4 3 i) := by
  intro i
  exact (isSLConjugate_colAlgK_rowAlgK 4 3 i).symm

/-! ### Erratum 8: Section 3.1 `H_{pq}` conjugacy `⇐` direction -/

/-- Counterexample to the backward direction of Lemma `conjugacy of H for full nilpotent basis`:
at $n = 3$, the subalgebras $\mathrm{span}(E \cup \{H_{0,1}\})$ and
$\mathrm{span}(E \cup \{H_{0,2}\})$ share the same first index $p = a = 0$ yet are not
$\mathrm{SL}(3, \mathbb C)$-conjugate. -/
theorem erratum_sec31_full_hMat_same_first_index :
    ¬ IsSLConjugate
        (mkRegularDiag (upperPairs 3) (isTransClosed_upperPairs 3)
          (Submodule.span ℂ {hMat (0 : Fin 3) 1}))
        (mkRegularDiag (upperPairs 3) (isTransClosed_upperPairs 3)
          (Submodule.span ℂ {hMat (0 : Fin 3) 2})) := by
  rw [isSLConjugate_full_span_hMat_singleton_iff (by decide : (0 : Fin 3) < 1)
    (by decide : (0 : Fin 3) < 2)]
  decide

/-! ### Erratum 9: Section 4.2 `N_{R_i}` and `N_{C_i}` coordinate-subspace equalities -/

/-- Counterexample to the literal coordinate-subspace equality in Lemma `R_i conjugation`: at
$n = 4$, $i = 0$ (0-indexed), the left-action subspace of `lcsTerm (nilpNR i) 1` (star power
$\mathcal{N}_{R_1}^2$) does not equal `coordSubspace 4 1` (it is spanned by $e_1$ rather than
$e_0$). -/
theorem erratum_codimTwo_nilpNR_subspace_ne :
    let i : Fin (4 - 2) := ⟨0, by omega⟩
    leftActionSpace (lcsTerm (nilpNR i) 1) ≠ coordSubspace 4 1 := by
  intro i heq
  have h12 : ((1 : Fin 4), (2 : Fin 4)) ∈ pairsNR i := by
    rw [mem_pairsNR_iff]
    refine ⟨by decide, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun p : Fin 4 × Fin 4 ↦ p.1.val) h
      simp [i, idxCast_val, idxCast2_val] at h1
    · intro h
      have h1 := congrArg (fun p : Fin 4 × Fin 4 ↦ p.1.val) h
      simp [i, idxCast_val, idxCast2_val] at h1
  have h23 : ((2 : Fin 4), (3 : Fin 4)) ∈ pairsNR i := by
    rw [mem_pairsNR_iff]
    refine ⟨by decide, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun p : Fin 4 × Fin 4 ↦ p.1.val) h
      simp [i, idxCast_val, idxCast2_val] at h1
    · intro h
      have h1 := congrArg (fun p : Fin 4 × Fin 4 ↦ p.1.val) h
      simp [i, idxCast_val, idxCast2_val] at h1
  have h13 : ((1 : Fin 4), (3 : Fin 4)) ∈ supportPow (pairsNR i) 1 := by
    rw [supportPow_succ, supportPow_zero, mem_supportMul_iff]
    exact ⟨mem_upperPairs_iff.mpr (by decide), 2, h12, h23⟩
  have hmem : Pi.single (1 : Fin 4) (1 : ℂ) ∈ leftActionSpace (lcsTerm (nilpNR i) 1) := by
    have hsub : supportPow (pairsNR i) 1 ⊆ upperPairs 4 := by
      intro p hp
      rw [supportPow_succ] at hp
      exact (mem_supportMul_iff.mp hp).1
    rw [nilpNR_def, lcsTerm_mkStdRegular_nilpotent (pairsNR i) (pairsNR_subset_upperPairs i) _,
      leftActionSpace_mkStdRegular _ hsub _, mem_coordSupportSubspace_iff]
    intro a ha
    by_cases ha1 : a = 1
    · subst ha1
      exfalso
      apply ha
      rw [rowSupport_empty, Finset.mem_image]
      exact ⟨(1, 3), h13, rfl⟩
    · simp [ha1]
  rw [heq, mem_coordSubspace_iff] at hmem
  have h0 := hmem (1 : Fin 4) (by decide)
  simp at h0

/-- Counterexample to the literal row-coordinate-subspace equality in Lemma `C_i conjugation`: at
$n = 4$, $i = 0$ (0-indexed), the right-action subspace of `lcsTerm (nilpNC i) 0` (star power
$\mathcal{N}_{C_1}^1$) does not equal `rowCoordSubspace 4 2` (it contains $e_1$ since
$(0, 1) \in \mathrm{pairsNC}\, 0$). -/
theorem erratum_codimTwo_nilpNC_subspace_ne :
    let i : Fin (4 - 2) := ⟨0, by omega⟩
    rightActionSpace (lcsTerm (nilpNC i) 0) ≠ rowCoordSubspace 4 2 := by
  intro i heq
  have h01 : ((0 : Fin 4), (1 : Fin 4)) ∈ pairsNC i := by
    rw [mem_pairsNC_iff]
    refine ⟨by decide, ?_, ?_⟩
    · intro h
      have h2 := congrArg (fun p : Fin 4 × Fin 4 ↦ p.2.val) h
      simp [i, idxSucc_val, idxSucc2_val] at h2
    · intro h
      have h2 := congrArg (fun p : Fin 4 × Fin 4 ↦ p.2.val) h
      simp [i, idxSucc_val, idxSucc2_val] at h2
  have hmem : Pi.single (1 : Fin 4) (1 : ℂ) ∈ rightActionSpace (lcsTerm (nilpNC i) 0) := by
    rw [nilpNC_def, lcsTerm_zero, rightActionSpace_mkStdRegular _ (pairsNC_subset_upperPairs i) _,
      mem_coordSupportSubspace_iff]
    intro b hb
    by_cases hb1 : b = 1
    · subst hb1
      exfalso
      apply hb
      rw [colSupport_empty, Finset.mem_image]
      exact ⟨(0, 1), h01, rfl⟩
    · simp [hb1]
  rw [heq, mem_rowCoordSubspace_iff] at hmem
  have h0 := hmem (1 : Fin 4) (by decide)
  simp at h0

end

end Papers.arxiv_2406_17833
