module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ganeshbabu, G. Arunkumar, "On the
   spectrum of generalized H-join operation constrained by indexing maps -- I",
   arXiv:2402.10557, https://arxiv.org/abs/2402.10557. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10557.Defs
public import Papers.arxiv_2402_10557.DeterminantFormula

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Label Reduction and Universal Spectra of $H_m$-Joins

This module formalizes Subsections 3.2 and 3.3 of R. Ganeshbabu and G. Arunkumar, *"On the
spectrum of generalized $H$-join operation constrained by indexing maps -- I"*
(`arXiv:2402.10557`).

## Source correspondence

* Subsection 3.2 (`\label{reduction}`, `\eqref{reduced}`, L1095–1151): Situations 1–3
  (`hmJoin_eq_restrictIndices`, `hmJoin_dropUnusedLabel`, `uniqueBlockVertices`,
  `uniqueBlockLabels`, `dropLabelsMatrix`, `indexingMatrix_mul_transpose_dropLabels`,
  `hmJoin_adjMatrix_dropLabel`, `hmJoin_adjMatrix_dropLabels`, `reducedLabelCardNonAdj`,
  `adjIsolatedVertices`, `reducibleLabels`, `reducedLabelCard`,
  `uniqueBlockLabels_subset_reducibleLabels`, `hmJoin_adjMatrix_dropReducible`) and the
  reduced spectral bounds (`hmJoin_eigenvalueMultiplicity_nonmain_ge_reduced`,
  `hmJoin_eigenvalueMultiplicity_main_ge_reduced`, `hmJoin_charpoly_mul_eq_reduced`,
  `hmJoin_remaining_root_Phi_reduced`).
* Subsection 3.3 (`\eqref{unis}`, L1152–1210): `joinDegDiag`, `hmJoin_degree_eq`,
  `hmJoin_degMatrix`, `hmJoin_universalAdjMatrix`, `hmJoin_universalAdjMatrix_zero_gamma`,
  `hmJoin_universal_zero_gamma_ratFunc_det`, and the `U(G)|_{\gamma=0}`, `L(G)`, and `Q(G)`
  spectral corollaries.

## Formalization Notes

1. L1102 writes `i \in [m]` and `j \in [m] \setminus \{i\}` for component indices
   (repaired to `ι`).
2. L1124 (`H_{m-1}`-join) and L1143 (`m_d = |l(F)|`, `H_{m_d}`-join): deleting columns in `l(F)`
   or `F'` produces partial 0/1 coupling matrices `dropLabelsMatrix` (which may have all-zero
   rows, so `G` need not be an `H_{m_d}`-join of full indexing maps), and the surviving column
   count is `m - |l(F)|` (resp. `m - |F'|`), matching `m \ge m_d \ge m'_d` at L1147.
3. L1150 (`\mult_i(\lambda) - m'_d`): when `\mult_i(\lambda) \le m'_d`, `\lambda` need not belong
   to `\sigma(A(G))`; the `ℤ` bound holds for all `\lambda : ℝ`, and `E'_i`-non-main eigenvalues
   have multiplicity at least `\mult_i(\lambda)`.
4. L1157–1180 (`\eqref{unis}`, `\widetilde{U}`) omit `\alpha` on off-diagonal coupling blocks.
5. L1188 writes exact equality `\mult_i(\lambda)` instead of `\ge \mult_i(\lambda)`.
6. L1196–1199 write `L(G_i) - \mathcal{D}_i` for `L(G) = D(G) - A(G)` instead of
   `L(G_i) + \mathcal{D}_i`.
7. L1204–1207 write `L(G_i) + \mathcal{D}_i` for `Q(G) = D(G) + A(G)` instead of
   `Q(G_i) + \mathcal{D}_i`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2402_10557

/-! ### 1. Subsection 3.2: Reducing the value of $m$ -/

section LabelReduction

section Situation1

variable {ι κ : Type*} {V : ι → Type*}

/-- Situation 1 (`main.tex` L1100): restricting `κ` to `{c // p c}` containing the image of every
`I i` preserves `hmJoin H G I` identically. -/
theorem hmJoin_eq_restrictIndices (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i))
    (I : ∀ i : ι, V i → κ) (p : κ → Prop) (hp : ∀ i v, p (I i v)) :
    hmJoin H G (fun i v ↦ (⟨I i v, hp i v⟩ : {c : κ // p c})) = hmJoin H G I := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · subst hij; simp only [hmJoin_adj_mk_same]
  · simp only [hmJoin_adj_mk_of_ne hij, Subtype.mk.injEq]

/-- Dropping an unused label `t ∉ ⋃ i, Set.range (I i)` leaves `hmJoin H G I` unchanged. -/
theorem hmJoin_dropUnusedLabel (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i))
    (I : ∀ i : ι, V i → κ) {t : κ} (ht : t ∉ ⋃ i, Set.range (I i)) :
    hmJoin H G (fun i v ↦ (⟨I i v, fun h ↦ ht (Set.mem_iUnion.mpr ⟨i, v, h⟩)⟩ :
        {c : κ // c ≠ t})) = hmJoin H G I :=
  hmJoin_eq_restrictIndices H G I (· ≠ t) fun i v h ↦ ht (Set.mem_iUnion.mpr ⟨i, v, h⟩)

end Situation1

section Situation2And3

variable {ι κ : Type*} {V : ι → Type*}

/-- Situation 2 (`main.tex` L1102): vertices `F_i ⊆ V(G_i)` whose label never appears in `j ≠ i`.
-/
def uniqueBlockVertices (I : ∀ i : ι, V i → κ) (i : ι) : Set (V i) :=
  {v : V i | ∀ j ≠ i, ∀ u : V j, I i v ≠ I j u}

theorem uniqueBlockVertices_def (I : ∀ i : ι, V i → κ) (i : ι) :
    uniqueBlockVertices I i = {v : V i | ∀ j ≠ i, ∀ u : V j, I i v ≠ I j u} := by rfl

@[simp]
theorem mem_uniqueBlockVertices_iff {I : ∀ i : ι, V i → κ} {i : ι} {v : V i} :
    v ∈ uniqueBlockVertices I i ↔ ∀ j ≠ i, ∀ u : V j, I i v ≠ I j u := by rfl

/-- Situation 2 (`main.tex` L1102): labels `l(F) ⊆ κ` attained on `uniqueBlockVertices I i`. -/
noncomputable def uniqueBlockLabels [Fintype κ] (I : ∀ i : ι, V i → κ) : Finset κ :=
  @Finset.filter κ (fun c ↦ ∃ i v, v ∈ uniqueBlockVertices I i ∧ I i v = c)
    (Classical.decPred _) Finset.univ

theorem uniqueBlockLabels_def [Fintype κ] (I : ∀ i : ι, V i → κ) :
    uniqueBlockLabels I =
      @Finset.filter κ (fun c ↦ ∃ i v, v ∈ uniqueBlockVertices I i ∧ I i v = c)
        (Classical.decPred _) Finset.univ := by rfl

@[simp]
theorem mem_uniqueBlockLabels_iff [Fintype κ] {I : ∀ i : ι, V i → κ} {c : κ} :
    c ∈ uniqueBlockLabels I ↔ ∃ i v, v ∈ uniqueBlockVertices I i ∧ I i v = c := by
  classical
  rw [uniqueBlockLabels_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ c)

/-- Reduced `|W| × |κ \ F|` 0/1 coupling matrix `E'` obtained by deleting columns in `F`. -/
def dropLabelsMatrix {W : Type*} (I : W → κ) (F : Finset κ) (R : Type*)
    [Zero R] [One R] [DecidableEq κ] : Matrix W {c : κ // c ∉ F} R :=
  Matrix.of fun v c ↦ if I v = c.1 then 1 else 0

theorem dropLabelsMatrix_def {W : Type*} (I : W → κ) (F : Finset κ) (R : Type*)
    [Zero R] [One R] [DecidableEq κ] :
    dropLabelsMatrix I F R =
      Matrix.of fun v (c : {c : κ // c ∉ F}) ↦ if I v = c.1 then 1 else 0 := by rfl

@[simp]
theorem dropLabelsMatrix_apply {W : Type*} (I : W → κ) (F : Finset κ) (R : Type*)
    [Zero R] [One R] [DecidableEq κ] (v : W) (c : {c : κ // c ∉ F}) :
    dropLabelsMatrix I F R v c = if I v = c.1 then 1 else 0 := by rfl

@[simp]
theorem dropLabelsMatrix_map {W R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    [DecidableEq κ] (I : W → κ) (F : Finset κ) (f : R →+* S) :
    (dropLabelsMatrix I F R).map f = dropLabelsMatrix I F S := by
  ext v c; simp only [Matrix.map_apply, dropLabelsMatrix_apply]; split_ifs <;> simp

@[simp]
theorem dropLabelsMatrix_conjTranspose {W R : Type*} [NonAssocSemiring R] [StarRing R]
    [DecidableEq κ] (I : W → κ) (F : Finset κ) :
    (dropLabelsMatrix I F R)ᴴ = (dropLabelsMatrix I F R)ᵀ := by
  ext c v; simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, dropLabelsMatrix_apply]
  split_ifs <;> simp

/-- Entrywise outer product formula for `dropLabelsMatrix`. -/
theorem dropLabelsMatrix_mul_transpose_apply {W₁ W₂ R : Type*} [Fintype κ] [DecidableEq κ]
    [Semiring R] (I₁ : W₁ → κ) (I₂ : W₂ → κ) (F : Finset κ) (r : W₁) (s : W₂) :
    (dropLabelsMatrix I₁ F R * (dropLabelsMatrix I₂ F R)ᵀ) r s =
      if I₁ r = I₂ s ∧ I₁ r ∉ F then 1 else 0 := by
  rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, dropLabelsMatrix_apply]
  by_cases hmem : I₁ r ∈ F
  · have hzero : ∑ c : {c : κ // c ∉ F}, (if I₁ r = c.1 then (1 : R) else 0) *
        (if I₂ s = c.1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by
        have hne : I₁ r ≠ c.1 := fun heq ↦ c.2 (heq ▸ hmem); simp [hne]
    rw [hzero]; simp [hmem]
  · let c₀ : {c : κ // c ∉ F} := ⟨I₁ r, hmem⟩
    rw [Finset.sum_eq_single c₀]
    · by_cases hI : I₁ r = I₂ s
      · rw [← hI]; simp [c₀, hmem]
      · simp [c₀, hI, eq_comm]
    · intro c _ hc; have hne : I₁ r ≠ c.1 := fun heq ↦ hc (Subtype.ext heq.symm); simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ c₀) hnot

private lemma blockDiagonal_mul_joinWeightLift_mul_transpose [Fintype ι] [DecidableEq ι]
    {κ' : Type*} [Fintype κ'] [DecidableEq κ'] {R : Type*} [CommSemiring R] (W : Matrix ι ι R)
    (E : ∀ i, Matrix (V i) κ' R) (i j : ι) (u : V i) (v : V j) :
    (Matrix.blockDiagonal' E * joinWeightLift (κ := κ') W * (Matrix.blockDiagonal' E)ᵀ)
        ⟨i, u⟩ ⟨j, v⟩ = if i ≠ j then W i j * (E i * (E j)ᵀ) u v else 0 := by
  rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single j]
  · have hrow (a : κ') :
        (Matrix.blockDiagonal' E * joinWeightLift (κ := κ') W) ⟨i, u⟩ ⟨j, a⟩ =
          if i ≠ j then W i j * E i u a else 0 := by
      rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single a]
        · by_cases hij : i = j <;> simp [Matrix.blockDiagonal'_apply_eq, joinWeightLift_apply,
            hij, mul_comm]
        · intro b _ hb; simp [joinWeightLift_apply, hb]
        · intro hmem; exact absurd (Finset.mem_univ a) hmem
      · intro k _ hk; exact Finset.sum_eq_zero fun b _ ↦ by
          rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    by_cases hij : i = j
    · subst hij; simp [hrow]
    · have hrow' (a : κ') : (Matrix.blockDiagonal' E * joinWeightLift (κ := κ') W) ⟨i, u⟩ ⟨j, a⟩ =
          W i j * E i u a := by simpa [hij] using hrow a
      simp_rw [hrow', Matrix.transpose_apply, Matrix.blockDiagonal'_apply_eq]
      simp [hij, Matrix.mul_apply, mul_assoc, Finset.mul_sum]
  · intro k _ hk; exact Finset.sum_eq_zero fun a _ ↦ by
      rw [Matrix.transpose_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ j) hmem

/-- Off-diagonal outer product identity for Situation 2: for `i ≠ j` and
`F ⊆ uniqueBlockLabels I`, `E_i E_j^T = E'_i (E'_j)^T`. -/
theorem indexingMatrix_mul_transpose_dropLabels [Fintype κ] [DecidableEq κ]
    (I : ∀ i : ι, V i → κ) (R : Type*) [Semiring R] {F : Finset κ}
    (hF : F ⊆ uniqueBlockLabels I) {i j : ι} (hij : i ≠ j) :
    indexingMatrix (I i) R * (indexingMatrix (I j) R)ᵀ =
      dropLabelsMatrix (I i) F R * (dropLabelsMatrix (I j) F R)ᵀ := by
  ext r s; rw [indexingMatrix_mul_transpose_apply, dropLabelsMatrix_mul_transpose_apply]
  by_cases hI : I i r = I j s
  · have hnot : I i r ∉ F := by
      intro hmem; obtain ⟨k, w, hw, hkw⟩ := mem_uniqueBlockLabels_iff.mp (hF hmem)
      by_cases hki : i = k
      · subst hki; exact hw j hij.symm s (hkw.trans hI)
      · exact hw i hki r hkw
    simp [← hI, hnot]
  · simp [hI]

/-- Situation 3 (`main.tex` L1147): vertices `F'_i ⊆ V(G_i)` whose label never appears in any
`H`-adjacent component `G_j`. -/
def adjIsolatedVertices (H : SimpleGraph ι) (I : ∀ i : ι, V i → κ) (i : ι) : Set (V i) :=
  {v : V i | ∀ j, H.Adj i j → ∀ u : V j, I i v ≠ I j u}

theorem adjIsolatedVertices_def (H : SimpleGraph ι) (I : ∀ i : ι, V i → κ) (i : ι) :
    adjIsolatedVertices H I i = {v : V i | ∀ j, H.Adj i j → ∀ u : V j, I i v ≠ I j u} := by rfl

@[simp]
theorem mem_adjIsolatedVertices_iff {H : SimpleGraph ι} {I : ∀ i : ι, V i → κ} {i : ι}
    {v : V i} : v ∈ adjIsolatedVertices H I i ↔ ∀ j, H.Adj i j → ∀ u : V j, I i v ≠ I j u := by
  rfl

/-- Situation 3 (`main.tex` L1147): finset `F' ⊆ κ` of reducible labels `c` for which every
vertex `v` with `I_i v = c` lies in `adjIsolatedVertices H I i`. -/
noncomputable def reducibleLabels [Fintype κ] (H : SimpleGraph ι) (I : ∀ i : ι, V i → κ) :
    Finset κ :=
  @Finset.filter κ (fun c ↦ ∀ i v, I i v = c → v ∈ adjIsolatedVertices H I i)
    (Classical.decPred _) Finset.univ

theorem reducibleLabels_def [Fintype κ] (H : SimpleGraph ι) (I : ∀ i : ι, V i → κ) :
    reducibleLabels H I =
      @Finset.filter κ (fun c ↦ ∀ i v, I i v = c → v ∈ adjIsolatedVertices H I i)
        (Classical.decPred _) Finset.univ := by rfl

@[simp]
theorem mem_reducibleLabels_iff [Fintype κ] {H : SimpleGraph ι} {I : ∀ i : ι, V i → κ} {c : κ} :
    c ∈ reducibleLabels H I ↔ ∀ i v, I i v = c → v ∈ adjIsolatedVertices H I i := by
  classical
  rw [reducibleLabels_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ c)

/-- Repaired reduced label count `m_d = m - |l(F)|` (`main.tex` L1143). -/
noncomputable def reducedLabelCardNonAdj [Fintype κ] (I : ∀ i : ι, V i → κ) : ℕ :=
  Fintype.card κ - (uniqueBlockLabels I).card

theorem reducedLabelCardNonAdj_def [Fintype κ] (I : ∀ i : ι, V i → κ) :
    reducedLabelCardNonAdj I = Fintype.card κ - (uniqueBlockLabels I).card := by rfl

/-- Repaired reduced label count `m'_d = m - |F'|` (`main.tex` L1147). -/
noncomputable def reducedLabelCard [Fintype κ] (H : SimpleGraph ι) (I : ∀ i : ι, V i → κ) : ℕ :=
  Fintype.card κ - (reducibleLabels H I).card

theorem reducedLabelCard_def [Fintype κ] (H : SimpleGraph ι) (I : ∀ i : ι, V i → κ) :
    reducedLabelCard H I = Fintype.card κ - (reducibleLabels H I).card := by rfl

private lemma card_subtype_notMem_finset [Fintype κ] [DecidableEq κ] (F : Finset κ) :
    Fintype.card {c : κ // c ∉ F} = Fintype.card κ - F.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

theorem card_subtype_notMem_uniqueBlockLabels [Fintype κ] [DecidableEq κ] (I : ∀ i : ι, V i → κ) :
    Fintype.card {c : κ // c ∉ uniqueBlockLabels I} = reducedLabelCardNonAdj I :=
  card_subtype_notMem_finset (uniqueBlockLabels I)

theorem card_subtype_notMem_reducibleLabels [Fintype κ] [DecidableEq κ] (H : SimpleGraph ι)
    (I : ∀ i : ι, V i → κ) :
    Fintype.card {c : κ // c ∉ reducibleLabels H I} = reducedLabelCard H I :=
  card_subtype_notMem_finset (reducibleLabels H I)

/-- Inclusion `l(F) ⊆ F'`. -/
theorem uniqueBlockLabels_subset_reducibleLabels [Fintype κ] (H : SimpleGraph ι)
    (I : ∀ i : ι, V i → κ) : uniqueBlockLabels I ⊆ reducibleLabels H I := by
  intro c hc; obtain ⟨k, w, hw, hkw⟩ := mem_uniqueBlockLabels_iff.mp hc
  rw [mem_reducibleLabels_iff]; intro i v hiv j hij u
  by_cases hik : i = k
  · subst hik; exact fun hju ↦ hw j (H.ne_of_adj hij).symm u ((hkw.trans hiv.symm).trans hju)
  · exact absurd (hkw.trans hiv.symm) (hw i hik v)

/-- Ordering `m'_d ≤ m_d` (`main.tex` L1147). -/
theorem reducedLabelCard_le_nonAdj [Fintype κ] (H : SimpleGraph ι) (I : ∀ i : ι, V i → κ) :
    reducedLabelCard H I ≤ reducedLabelCardNonAdj I :=
  Nat.sub_le_sub_left (Finset.card_le_card (uniqueBlockLabels_subset_reducibleLabels H I)) _

/-- Ordering `m_d ≤ m` (`main.tex` L1147). -/
theorem reducedLabelCardNonAdj_le_card [Fintype κ] (I : ∀ i : ι, V i → κ) :
    reducedLabelCardNonAdj I ≤ Fintype.card κ := Nat.sub_le _ _

/-- Ordering `m'_d ≤ m`. -/
theorem reducedLabelCard_le_card [Fintype κ] (H : SimpleGraph ι) (I : ∀ i : ι, V i → κ) :
    reducedLabelCard H I ≤ Fintype.card κ := Nat.sub_le _ _

/-- General reduction identity for any `F ⊆ reducibleLabels H I`. -/
theorem hmJoin_adjMatrix_dropLabels_of_subset_reducible [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ)
    (R : Type*) [CommSemiring R] [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj]
    {F : Finset κ} (hF : F ⊆ reducibleLabels H I) :
    (hmJoin H G I).adjMatrix R =
      blockJoinMatrix H (fun i ↦ (G i).adjMatrix R) (fun i ↦ dropLabelsMatrix (I i) F R) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  rw [blockJoinMatrix_def, ← joinWeightLift_adjMatrix (R := R) H, Matrix.add_apply,
    blockDiagonal_mul_joinWeightLift_mul_transpose]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij, zero_add,
      hmJoin_adjMatrix_apply_of_ne H G I R hij, indexingMatrix_mul_transpose_apply,
      dropLabelsMatrix_mul_transpose_apply]
    by_cases hH : H.Adj i j
    · by_cases hI : I i u = I j v
      · have hnot : I i u ∉ F := fun hmem ↦
          (mem_reducibleLabels_iff.mp (hF hmem) i u rfl) j hH v hI
        simp [hij, ← hI, hnot]
      · simp [hij, hI]
    · simp [hij, SimpleGraph.adjMatrix_apply, hH]

/-- Lemma `\ref{reduction}` (`\eqref{reduced}`) for any `F ⊆ uniqueBlockLabels I`. -/
theorem hmJoin_adjMatrix_dropLabels [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) (R : Type*)
    [CommSemiring R] [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj] {F : Finset κ}
    (hF : F ⊆ uniqueBlockLabels I) :
    (hmJoin H G I).adjMatrix R =
      blockJoinMatrix H (fun i ↦ (G i).adjMatrix R) (fun i ↦ dropLabelsMatrix (I i) F R) :=
  hmJoin_adjMatrix_dropLabels_of_subset_reducible H G I R
    (hF.trans (uniqueBlockLabels_subset_reducibleLabels H I))

/-- Lemma `\ref{reduction}` (`\eqref{reduced}`) dropping a single `c ∈ uniqueBlockLabels I`. -/
theorem hmJoin_adjMatrix_dropLabel [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) (R : Type*)
    [CommSemiring R] [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj] {c : κ}
    (hc : c ∈ uniqueBlockLabels I) :
    (hmJoin H G I).adjMatrix R =
      blockJoinMatrix H (fun i ↦ (G i).adjMatrix R) (fun i ↦ dropLabelsMatrix (I i) {c} R) :=
  hmJoin_adjMatrix_dropLabels H G I R (Finset.singleton_subset_iff.mpr hc)

/-- Lemma `\ref{reduction}` dropping all of `uniqueBlockLabels I`. -/
theorem hmJoin_adjMatrix_dropUniqueBlockLabels [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ)
    (R : Type*) [CommSemiring R] [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj] :
    (hmJoin H G I).adjMatrix R =
      blockJoinMatrix H (fun i ↦ (G i).adjMatrix R)
        (fun i ↦ dropLabelsMatrix (I i) (uniqueBlockLabels I) R) :=
  hmJoin_adjMatrix_dropLabels H G I R (Finset.Subset.refl _)

/-- Situation 3 (`main.tex` L1147): `A(hmJoin H G I)` as a reduced block join dropping
`reducibleLabels H I` (with `reducedLabelCard H I` surviving columns). -/
theorem hmJoin_adjMatrix_dropReducible [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) (R : Type*)
    [CommSemiring R] [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj] :
    (hmJoin H G I).adjMatrix R =
      blockJoinMatrix H (fun i ↦ (G i).adjMatrix R)
        (fun i ↦ dropLabelsMatrix (I i) (reducibleLabels H I) R) :=
  hmJoin_adjMatrix_dropLabels_of_subset_reducible H G I R (Finset.Subset.refl _)

private lemma blockWeightJoin_count_roots_sub_le {κ' : Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] [Fintype κ'] [DecidableEq κ']
    (W : Matrix ι ι ℝ) {M : ∀ j, Matrix (V j) (V j) ℝ} (hM : ∀ j, (M j).IsHermitian)
    (E : ∀ j, Matrix (V j) κ' ℝ) (i : ι) (lam : ℝ) :
    ((M i).charpoly.roots.count lam : ℤ) - Fintype.card κ' ≤
      ((blockWeightJoinMatrix W M E).charpoly.roots.count lam : ℤ) := by
  classical
  have hi : Int.toNat (carriedMultiplicity (M i) (E i) lam) ≤
      (blockWeightJoinMatrix W M E).charpoly.roots.count lam :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      (blockWeightJoin_eigenvalueMultiplicity_sum_ge W hM E lam)
  have hge : ((M i).charpoly.roots.count lam : ℤ) - Fintype.card κ' ≤
      carriedMultiplicity (M i) (E i) lam := by
    rw [carriedMultiplicity_eq_ite]; split_ifs <;> omega
  exact hge.trans ((Int.self_le_toNat _).trans (Int.ofNat_le.mpr hi))

section ReducedSpectra

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [Fintype κ] [DecidableEq κ]

/-- Reduced non-main multiplicity bound (`main.tex` L1148) relative to
`dropLabelsMatrix (I i) (reducibleLabels H I) ℝ`. -/
theorem hmJoin_eigenvalueMultiplicity_nonmain_ge_reduced (H : SimpleGraph ι)
    (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) [DecidableRel H.Adj]
    [∀ i, DecidableRel (G i).Adj] {i : ι} {lam : ℝ}
    (hnon : IsENonMainEigenvalue ((G i).adjMatrix ℝ)
      (dropLabelsMatrix (I i) (reducibleLabels H I) ℝ) lam) :
    (G i).eigenvalueMultiplicity lam ≤ (hmJoin H G I).eigenvalueMultiplicity lam := by
  simp only [← SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity,
    SimpleGraph.spectrumMultiset_def, hmJoin_adjMatrix_dropReducible]
  exact blockHmJoin_eigenvalueMultiplicity_nonmain_ge H
    (fun j ↦ (G j).isHermitian_adjMatrix_real)
    (fun j ↦ dropLabelsMatrix (I j) (reducibleLabels H I) ℝ) hnon

/-- Repaired Corollary (`main.tex` L1148): for all `lam : ℝ` (including `E_i`-main `lam`),
`((G i).eigenvalueMultiplicity lam : ℤ) - reducedLabelCard H I ≤
((hmJoin H G I).eigenvalueMultiplicity lam : ℤ)`. -/
theorem hmJoin_eigenvalueMultiplicity_main_ge_reduced (H : SimpleGraph ι)
    (G : ∀ i : ι, SimpleGraph (V i)) (I : ∀ i : ι, V i → κ) [DecidableRel H.Adj]
    [∀ i, DecidableRel (G i).Adj] (i : ι) (lam : ℝ) :
    ((G i).eigenvalueMultiplicity lam : ℤ) - reducedLabelCard H I ≤
      ((hmJoin H G I).eigenvalueMultiplicity lam : ℤ) := by
  simp only [← SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity,
    SimpleGraph.spectrumMultiset_def, hmJoin_adjMatrix_dropReducible,
    ← card_subtype_notMem_reducibleLabels H I]
  exact blockWeightJoin_count_roots_sub_le (H.adjMatrix ℝ)
    (fun j ↦ (G j).isHermitian_adjMatrix_real)
    (fun j ↦ dropLabelsMatrix (I j) (reducibleLabels H I) ℝ) i lam

/-- Reduced cleared-denominator characteristic polynomial identity using `reducibleLabels H I`. -/
theorem hmJoin_charpoly_mul_eq_reduced (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i))
    (I : ∀ i : ι, V i → κ) [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj] :
    (∏ i : ι, (mainMinimalPoly ((G i).adjMatrix ℝ)
        (dropLabelsMatrix (I i) (reducibleLabels H I) ℝ)) ^ reducedLabelCard H I) *
        ((hmJoin H G I).adjMatrix ℝ).charpoly =
      (∏ i : ι, ((G i).adjMatrix ℝ).charpoly) *
        PhiPoly H (fun i ↦ (G i).adjMatrix ℝ)
          (fun i ↦ dropLabelsMatrix (I i) (reducibleLabels H I) ℝ) := by
  rw [hmJoin_adjMatrix_dropReducible, ← card_subtype_notMem_reducibleLabels H I]
  exact blockHmJoin_charpoly_mul_eq H (fun j ↦ (G j).isHermitian_adjMatrix_real)
    (fun j ↦ dropLabelsMatrix (I j) (reducibleLabels H I) ℝ)

/-- Reduced remaining-eigenvalue theorem (`main.tex` L1148). -/
theorem hmJoin_remaining_root_Phi_reduced (H : SimpleGraph ι) (G : ∀ i : ι, SimpleGraph (V i))
    (I : ∀ i : ι, V i → κ) [DecidableRel H.Adj] [∀ i, DecidableRel (G i).Adj] {lam : ℝ}
    (htot : lam ∈ (hmJoin H G I).spectrumMultiset)
    (hrem : (∀ i, lam ∉ (G i).spectrumMultiset) ∨
      ∑ i : ι, Int.toNat (carriedMultiplicity ((G i).adjMatrix ℝ)
          (dropLabelsMatrix (I i) (reducibleLabels H I) ℝ) lam) <
        (hmJoin H G I).eigenvalueMultiplicity lam) :
    (PhiPoly H (fun i ↦ (G i).adjMatrix ℝ)
      (fun i ↦ dropLabelsMatrix (I i) (reducibleLabels H I) ℝ)).eval lam = 0 := by
  rw [SimpleGraph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero,
    hmJoin_adjMatrix_dropReducible] at htot
  refine blockHmJoin_remaining_root_Phi H (fun j ↦ (G j).isHermitian_adjMatrix_real)
    (fun j ↦ dropLabelsMatrix (I j) (reducibleLabels H I) ℝ) htot ?_
  rcases hrem with hnone | hstrict
  · exact Or.inl fun i ↦ by
      simpa [← SimpleGraph.mem_spectrumMultiset_iff_eval_charpoly_eq_zero] using hnone i
  · exact Or.inr <| by
      simpa only [← SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity,
        SimpleGraph.spectrumMultiset_def, hmJoin_adjMatrix_dropReducible] using hstrict

end ReducedSpectra

end Situation2And3

end LabelReduction

/-! ### 2. Subsection 3.3: Universal Spectra of $H_m$-joins -/

section UniversalSpectra

variable {ι κ : Type*} {V : ι → Type*}

/-- Diagonal degree-correction matrix `\mathcal{D}_i` (`main.tex` L1165). -/
def joinDegDiag [Fintype ι] [∀ j, Fintype (V j)] [DecidableEq κ] (H : SimpleGraph ι)
    (I : ∀ j : ι, V j → κ) [DecidableRel H.Adj] (i : ι) (R : Type*)
    [AddCommMonoidWithOne R] [DecidableEq (V i)] : Matrix (V i) (V i) R :=
  Matrix.diagonal fun v ↦
    ∑ j : ι, if H.Adj i j then ((Finset.univ.filter fun u : V j ↦ I j u = I i v).card : R) else 0

theorem joinDegDiag_def [Fintype ι] [∀ j, Fintype (V j)] [DecidableEq κ] (H : SimpleGraph ι)
    (I : ∀ j : ι, V j → κ) [DecidableRel H.Adj] (i : ι) (R : Type*)
    [AddCommMonoidWithOne R] [DecidableEq (V i)] :
    joinDegDiag H I i R = Matrix.diagonal fun v ↦ ∑ j : ι,
      if H.Adj i j then ((Finset.univ.filter fun u : V j ↦ I j u = I i v).card : R) else 0 := by
  rfl

@[simp]
theorem joinDegDiag_apply [Fintype ι] [∀ j, Fintype (V j)] [DecidableEq κ] (H : SimpleGraph ι)
    (I : ∀ j : ι, V j → κ) [DecidableRel H.Adj] (i : ι) (R : Type*)
    [AddCommMonoidWithOne R] [DecidableEq (V i)] (u v : V i) :
    joinDegDiag H I i R u v = if u = v then ∑ j : ι, if H.Adj i j then
        ((Finset.univ.filter fun w : V j ↦ I j w = I i u).card : R) else 0 else 0 := by
  by_cases huv : u = v <;> simp [joinDegDiag_def, huv]

theorem isSymm_joinDegDiag [Fintype ι] [∀ j, Fintype (V j)] [DecidableEq κ] (H : SimpleGraph ι)
    (I : ∀ j : ι, V j → κ) [DecidableRel H.Adj] (i : ι) (R : Type*)
    [AddCommMonoidWithOne R] [DecidableEq (V i)] :
    (joinDegDiag H I i R).IsSymm := by rw [joinDegDiag_def]; exact Matrix.isSymm_diagonal _

theorem isHermitian_joinDegDiag [Fintype ι] [∀ j, Fintype (V j)] [DecidableEq κ]
    (H : SimpleGraph ι) (I : ∀ j : ι, V j → κ) [DecidableRel H.Adj] (i : ι) (R : Type*)
    [NonAssocSemiring R] [StarRing R] [DecidableEq (V i)] : (joinDegDiag H I i R).IsHermitian := by
  ext u v; rw [Matrix.conjTranspose_apply, joinDegDiag_apply, joinDegDiag_apply]
  by_cases huv : u = v
  · subst huv; simp [apply_ite star]
  · simp [huv, Ne.symm huv]

@[simp]
theorem joinDegDiag_map [Fintype ι] [∀ j, Fintype (V j)] [DecidableEq κ] (H : SimpleGraph ι)
    (I : ∀ j : ι, V j → κ) [DecidableRel H.Adj] (i : ι) {R S : Type*} [NonAssocSemiring R]
    [NonAssocSemiring S] [DecidableEq (V i)] (f : R →+* S) :
    (joinDegDiag H I i R).map f = joinDegDiag H I i S := by
  ext u v; by_cases huv : u = v <;> simp [huv, map_sum, apply_ite f]

/-- Vertex degree formula in `hmJoin H G I`. -/
theorem hmJoin_degree_eq [Fintype ι] [∀ j, Fintype (V j)] [DecidableEq ι] [DecidableEq κ]
    (H : SimpleGraph ι) (G : ∀ j : ι, SimpleGraph (V j)) (I : ∀ j : ι, V j → κ)
    [DecidableRel H.Adj] [∀ j, DecidableRel (G j).Adj] (i : ι) (v : V i) :
    (hmJoin H G I).degree ⟨i, v⟩ = (G i).degree v +
      ∑ j : ι, if H.Adj i j then
        (Finset.univ.filter fun u : V j ↦ I j u = I i v).card else 0 := by
  have hdeg : (hmJoin H G I).degree ⟨i, v⟩ =
      ∑ x : Σ j, V j, if (hmJoin H G I).Adj ⟨i, v⟩ x then 1 else 0 := by
    simpa using (hmJoin H G I).degree_eq_sum_if_adj (R := ℕ) ⟨i, v⟩
  have hdeg_i : (G i).degree v = ∑ u : V i, if (G i).Adj v u then 1 else 0 := by
    simpa using (G i).degree_eq_sum_if_adj (R := ℕ) v
  rw [hdeg, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag :
      (∑ u : V i, if (hmJoin H G I).Adj ⟨i, v⟩ ⟨i, u⟩ then 1 else 0) = (G i).degree v := by
    rw [hdeg_i]; exact Finset.sum_congr rfl fun u _ ↦ by simp
  rw [hdiag]; congr 1
  have hirr : (if H.Adj i i then (Finset.univ.filter fun u : V i ↦ I i u = I i v).card else 0) =
      0 := by simp
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hirr, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  simp_rw [hmJoin_adj_mk_of_ne hij]
  by_cases hH : H.Adj i j
  · simp only [hH, true_and, ↓reduceIte]; rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun u _ ↦ by by_cases hI : I i v = I j u <;> simp [hI, eq_comm]
  · simp [hH]

/-- Degree matrix of `hmJoin H G I`: `D(hmJoin H G I) = blockDiagonal' (D(G_i) + \mathcal{D}_i)`.
-/
theorem hmJoin_degMatrix [Fintype ι] [∀ j, Fintype (V j)] [DecidableEq ι] [DecidableEq κ]
    [∀ j, DecidableEq (V j)] (H : SimpleGraph ι) (G : ∀ j : ι, SimpleGraph (V j))
    (I : ∀ j : ι, V j → κ) (R : Type*) [AddCommMonoidWithOne R] [DecidableRel H.Adj]
    [∀ j, DecidableRel (G j).Adj] :
    (hmJoin H G I).degMatrix R =
      Matrix.blockDiagonal' (fun i ↦ (G i).degMatrix R + joinDegDiag H I i R) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · subst hij; rw [Matrix.blockDiagonal'_apply_eq, Matrix.add_apply]
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.degMatrix, hmJoin_degree_eq]
    · have hne : (⟨i, u⟩ : Σ k, V k) ≠ ⟨i, v⟩ := by simp [huv]
      simp [SimpleGraph.degMatrix, hne, huv]
  · have hne : (⟨i, u⟩ : Σ k, V k) ≠ ⟨j, v⟩ := by simp [hij]
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]; simp [SimpleGraph.degMatrix, hne]

private lemma joinWeightLift_smul [DecidableEq ι] [DecidableEq κ] {R : Type*} [CommSemiring R]
    (α : R) (W : Matrix ι ι R) :
    (joinWeightLift (κ := κ) (α • W) : Matrix (Σ _ : ι, κ) (Σ _ : ι, κ) R) =
      α • joinWeightLift (κ := κ) W := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases h : i ≠ j ∧ a = b <;> simp [h]

/-- Expansion `U(G_i)|_{\gamma=0} + \delta \mathcal{D}_i = \alpha A(G_i) + \beta I +
\delta (D(G_i) + \mathcal{D}_i)`. -/
theorem universalAdjMatrix_zero_gamma_add_joinDegDiag [Fintype ι] [∀ j, Fintype (V j)]
    [∀ j, DecidableEq (V j)] [DecidableEq κ] (H : SimpleGraph ι)
    (G : ∀ j : ι, SimpleGraph (V j)) (I : ∀ j : ι, V j → κ) [DecidableRel H.Adj]
    [∀ j, DecidableRel (G j).Adj] (i : ι) {R : Type*} [Ring R] (α β δ : R) :
    universalAdjMatrix (G i) α β 0 δ + δ • joinDegDiag H I i R =
      α • (G i).adjMatrix R + β • (1 : Matrix (V i) (V i) R) +
        δ • ((G i).degMatrix R + joinDegDiag H I i R) := by
  rw [universalAdjMatrix_def]; simp only [zero_smul, add_zero, smul_add]; abel

private lemma isHermitian_universalBlock [Fintype ι] [∀ j, Fintype (V j)]
    [∀ j, DecidableEq (V j)] [DecidableEq κ] (H : SimpleGraph ι) (G : ∀ j : ι, SimpleGraph (V j))
    (I : ∀ j : ι, V j → κ) [DecidableRel H.Adj] [∀ j, DecidableRel (G j).Adj] (α β δ : ℝ)
    (i : ι) : (universalAdjMatrix (G i) α β 0 δ + δ • joinDegDiag H I i ℝ).IsHermitian := by
  refine (isHermitian_universalAdjMatrix (G i) α β 0 δ).add ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
  exact congrArg (δ • ·) (isSymm_joinDegDiag H I i ℝ)

section UniversalCorollaries

variable [Fintype ι] [DecidableEq ι] [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [DecidableEq κ] (H : SimpleGraph ι) (G : ∀ j : ι, SimpleGraph (V j)) (I : ∀ j : ι, V j → κ)
  [DecidableRel H.Adj] [∀ j, DecidableRel (G j).Adj]

/-- Repaired `\eqref{unis}` (`main.tex` L1157) retaining `α` in `α • H.adjMatrix R`. -/
theorem hmJoin_universalAdjMatrix [Fintype κ] {R : Type*} [CommRing R] (α β γ δ : R) :
    universalAdjMatrix (hmJoin H G I) α β γ δ =
      blockWeightJoinMatrix (α • H.adjMatrix R)
        (fun i ↦ universalAdjMatrix (G i) α β 0 δ + δ • joinDegDiag H I i R)
        (fun i ↦ indexingMatrix (I i) R) +
        γ • AssociationScheme.allOnes (Σ i, V i) R := by
  rw [universalAdjMatrix_def, hmJoin_adjMatrix, hmJoin_degMatrix,
    ← Matrix.blockDiagonal'_one, ← joinWeightLift_adjMatrix (R := R) H,
    blockWeightJoinMatrix_def, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← joinWeightLift_smul]
  have hdiag :
      α • Matrix.blockDiagonal' (fun i ↦ (G i).adjMatrix R) +
          β • Matrix.blockDiagonal' (1 : ∀ i, Matrix (V i) (V i) R) +
          δ • Matrix.blockDiagonal' (fun i ↦ (G i).degMatrix R + joinDegDiag H I i R) =
        Matrix.blockDiagonal'
          (fun i ↦ universalAdjMatrix (G i) α β 0 δ + δ • joinDegDiag H I i R) := by
    simp only [← Matrix.blockDiagonal'_smul, ← Matrix.blockDiagonal'_add]
    exact congrArg Matrix.blockDiagonal' (funext fun i ↦
      (universalAdjMatrix_zero_gamma_add_joinDegDiag H G I i α β δ).symm)
  rw [← hdiag]; abel

/-- Specialization of `hmJoin_universalAdjMatrix` at `γ = 0`. -/
theorem hmJoin_universalAdjMatrix_zero_gamma [Fintype κ] {R : Type*} [CommRing R] (α β δ : R) :
    universalAdjMatrix (hmJoin H G I) α β 0 δ =
      blockWeightJoinMatrix (α • H.adjMatrix R)
        (fun i ↦ universalAdjMatrix (G i) α β 0 δ + δ • joinDegDiag H I i R)
        (fun i ↦ indexingMatrix (I i) R) := by
  rw [hmJoin_universalAdjMatrix, zero_smul, add_zero]

/-- Determinant formula over `RatFunc K` for `U(hmJoin H G I)|_{\gamma=0}` (`main.tex` L1172). -/
theorem hmJoin_universal_zero_gamma_ratFunc_det {K : Type*} [Fintype κ] [Field K] (α β δ : K) :
    ((RatFunc.X : RatFunc K) • (1 : Matrix (Σ i, V i) (Σ i, V i) (RatFunc K)) -
        (universalAdjMatrix (hmJoin H G I) α β 0 δ).map (RatFunc.C : K →+* RatFunc K)).det =
      (∏ i : ι, algebraMap K[X] (RatFunc K)
          (universalAdjMatrix (G i) α β 0 δ + δ • joinDegDiag H I i K).charpoly) *
        (blockWeightJoinTildeRat (α • H.adjMatrix K)
          (fun i ↦ universalAdjMatrix (G i) α β 0 δ + δ • joinDegDiag H I i K)
          (fun i ↦ indexingMatrix (I i) K)).det := by
  rw [hmJoin_universalAdjMatrix_zero_gamma]
  exact blockWeightJoin_det_ratFunc (α • H.adjMatrix K) _ _

/-- Cleared-denominator polynomial identity for `U(hmJoin H G I)|_{\gamma=0}`. -/
theorem hmJoin_universal_zero_gamma_charpoly_mul_eq [Fintype κ] (α β δ : ℝ) :
    (∏ i : ι, (mainMinimalPoly
        (universalAdjMatrix (G i) α β 0 δ + δ • joinDegDiag H I i ℝ)
        (indexingMatrix (I i) ℝ)) ^ Fintype.card κ) *
        (universalAdjMatrix (hmJoin H G I) α β 0 δ).charpoly =
      (∏ i : ι, (universalAdjMatrix (G i) α β 0 δ +
          δ • joinDegDiag H I i ℝ).charpoly) *
        PhiPolyWeight (α • H.adjMatrix ℝ)
          (fun i ↦ universalAdjMatrix (G i) α β 0 δ + δ • joinDegDiag H I i ℝ)
          (fun i ↦ indexingMatrix (I i) ℝ) := by
  rw [hmJoin_universalAdjMatrix_zero_gamma]
  exact blockWeightJoin_charpoly_mul_eq (α • H.adjMatrix ℝ)
    (isHermitian_universalBlock H G I α β δ) (fun i ↦ indexingMatrix (I i) ℝ)

/-- Repaired Corollary (`main.tex` L1188): non-main multiplicity bound for `U(G)|_{\gamma=0}`. -/
theorem hmJoin_universal_zero_gamma_multiplicity_nonmain_ge [Finite κ] (α β δ : ℝ) {i : ι}
    {lam : ℝ} (hnon : IsENonMainEigenvalue
      (universalAdjMatrix (G i) α β 0 δ + δ • joinDegDiag H I i ℝ)
      (indexingMatrix (I i) ℝ) lam) :
    (universalAdjMatrix (G i) α β 0 δ + δ • joinDegDiag H I i ℝ).charpoly.roots.count lam ≤
      (universalAdjMatrix (hmJoin H G I) α β 0 δ).charpoly.roots.count lam := by
  let _ := Fintype.ofFinite κ; rw [hmJoin_universalAdjMatrix_zero_gamma]
  exact blockWeightJoin_eigenvalueMultiplicity_nonmain_ge (α • H.adjMatrix ℝ)
    (isHermitian_universalBlock H G I α β δ) (fun j ↦ indexingMatrix (I j) ℝ) hnon

/-- Repaired Corollary (`main.tex` L1189): `ℤ` multiplicity bound for `U(G)|_{\gamma=0}`. -/
theorem hmJoin_universal_zero_gamma_multiplicity_main_ge [Fintype κ] (α β δ : ℝ) (i : ι)
    (lam : ℝ) :
    ((universalAdjMatrix (G i) α β 0 δ +
        δ • joinDegDiag H I i ℝ).charpoly.roots.count lam : ℤ) - Fintype.card κ ≤
      ((universalAdjMatrix (hmJoin H G I) α β 0 δ).charpoly.roots.count lam : ℤ) := by
  rw [hmJoin_universalAdjMatrix_zero_gamma]
  exact blockWeightJoin_count_roots_sub_le (α • H.adjMatrix ℝ)
    (isHermitian_universalBlock H G I α β δ) (fun j ↦ indexingMatrix (I j) ℝ) i lam

/-- Repaired Corollary (`main.tex` L1190): remaining roots for `U(G)|_{\gamma=0}`. -/
theorem hmJoin_universal_zero_gamma_remaining_root_Phi [Fintype κ] (α β δ : ℝ) {lam : ℝ}
    (htot : ((universalAdjMatrix (hmJoin H G I) α β 0 δ).charpoly).IsRoot lam)
    (hrem : (∀ i, ¬ (universalAdjMatrix (G i) α β 0 δ +
        δ • joinDegDiag H I i ℝ).charpoly.IsRoot lam) ∨
      ∑ i : ι, Int.toNat (carriedMultiplicity
          (universalAdjMatrix (G i) α β 0 δ + δ • joinDegDiag H I i ℝ)
          (indexingMatrix (I i) ℝ) lam) <
        (universalAdjMatrix (hmJoin H G I) α β 0 δ).charpoly.roots.count lam) :
    (PhiPolyWeight (α • H.adjMatrix ℝ)
      (fun i ↦ universalAdjMatrix (G i) α β 0 δ + δ • joinDegDiag H I i ℝ)
      (fun i ↦ indexingMatrix (I i) ℝ)).eval lam = 0 := by
  rw [hmJoin_universalAdjMatrix_zero_gamma] at htot hrem
  exact blockWeightJoin_remaining_root_Phi (α • H.adjMatrix ℝ)
    (isHermitian_universalBlock H G I α β δ) (fun j ↦ indexingMatrix (I j) ℝ) htot hrem

/-- Repaired Laplacian block decomposition (`main.tex` L1196) using `L(G_i) + \mathcal{D}_i`. -/
theorem hmJoin_lapMatrix_eq_blockWeightJoin [Fintype κ] (R : Type*) [CommRing R] :
    (hmJoin H G I).lapMatrix R =
      blockWeightJoinMatrix (-(H.adjMatrix R))
        (fun i ↦ (G i).lapMatrix R + joinDegDiag H I i R)
        (fun i ↦ indexingMatrix (I i) R) := by
  have h := hmJoin_universalAdjMatrix_zero_gamma H G I (-1 : R) 0 1
  simp only [universalAdjMatrix_lap, neg_one_smul, one_smul] at h; exact h

/-- Repaired Laplacian non-main multiplicity bound (`main.tex` L1198). -/
theorem hmJoin_lapMatrix_multiplicity_nonmain_ge [Finite κ] {i : ι} {lam : ℝ}
    (hnon : IsENonMainEigenvalue ((G i).lapMatrix ℝ + joinDegDiag H I i ℝ)
      (indexingMatrix (I i) ℝ) lam) :
    ((G i).lapMatrix ℝ + joinDegDiag H I i ℝ).charpoly.roots.count lam ≤
      ((hmJoin H G I).lapMatrix ℝ).charpoly.roots.count lam := by
  have h := hmJoin_universal_zero_gamma_multiplicity_nonmain_ge H G I (-1 : ℝ) 0 1
    (by simpa [universalAdjMatrix_lap] using hnon)
  simpa [universalAdjMatrix_lap] using h

/-- Repaired Laplacian main multiplicity bound (`main.tex` L1199). -/
theorem hmJoin_lapMatrix_multiplicity_main_ge [Fintype κ] (i : ι) (lam : ℝ) :
    (((G i).lapMatrix ℝ + joinDegDiag H I i ℝ).charpoly.roots.count lam : ℤ) -
        Fintype.card κ ≤
      (((hmJoin H G I).lapMatrix ℝ).charpoly.roots.count lam : ℤ) := by
  have h := hmJoin_universal_zero_gamma_multiplicity_main_ge H G I (-1 : ℝ) 0 1 i lam
  simpa [universalAdjMatrix_lap] using h

/-- Repaired Laplacian remaining-eigenvalue theorem (`main.tex` L1200). -/
theorem hmJoin_lapMatrix_remaining_root_Phi [Fintype κ] {lam : ℝ}
    (htot : (((hmJoin H G I).lapMatrix ℝ).charpoly).IsRoot lam)
    (hrem : (∀ i, ¬ ((G i).lapMatrix ℝ + joinDegDiag H I i ℝ).charpoly.IsRoot lam) ∨
      ∑ i : ι, Int.toNat (carriedMultiplicity
          ((G i).lapMatrix ℝ + joinDegDiag H I i ℝ) (indexingMatrix (I i) ℝ) lam) <
        ((hmJoin H G I).lapMatrix ℝ).charpoly.roots.count lam) :
    (PhiPolyWeight (-(H.adjMatrix ℝ))
      (fun i ↦ (G i).lapMatrix ℝ + joinDegDiag H I i ℝ)
      (fun i ↦ indexingMatrix (I i) ℝ)).eval lam = 0 := by
  have h := hmJoin_universal_zero_gamma_remaining_root_Phi H G I (-1 : ℝ) 0 1
    (by simpa [universalAdjMatrix_lap] using htot)
    (by simpa [universalAdjMatrix_lap] using hrem)
  simpa [universalAdjMatrix_lap] using h

/-- Repaired signless Laplacian block decomposition (`main.tex` L1204) using
`Q(G_i) + \mathcal{D}_i`. -/
theorem hmJoin_signlessLapMatrix_eq_blockWeightJoin [Fintype κ] (R : Type*) [CommRing R] :
    (hmJoin H G I).signlessLapMatrix R =
      blockWeightJoinMatrix (H.adjMatrix R)
        (fun i ↦ (G i).signlessLapMatrix R + joinDegDiag H I i R)
        (fun i ↦ indexingMatrix (I i) R) := by
  have h := hmJoin_universalAdjMatrix_zero_gamma H G I (1 : R) 0 1
  simp only [universalAdjMatrix_signlessLap, one_smul] at h; exact h

/-- Repaired signless Laplacian non-main multiplicity bound (`main.tex` L1206). -/
theorem hmJoin_signlessLapMatrix_multiplicity_nonmain_ge [Finite κ] {i : ι} {lam : ℝ}
    (hnon : IsENonMainEigenvalue ((G i).signlessLapMatrix ℝ + joinDegDiag H I i ℝ)
      (indexingMatrix (I i) ℝ) lam) :
    ((G i).signlessLapMatrix ℝ + joinDegDiag H I i ℝ).charpoly.roots.count lam ≤
      ((hmJoin H G I).signlessLapMatrix ℝ).charpoly.roots.count lam := by
  have h := hmJoin_universal_zero_gamma_multiplicity_nonmain_ge H G I (1 : ℝ) 0 1
    (by simpa [universalAdjMatrix_signlessLap] using hnon)
  simpa [universalAdjMatrix_signlessLap] using h

/-- Repaired signless Laplacian main multiplicity bound (`main.tex` L1207). -/
theorem hmJoin_signlessLapMatrix_multiplicity_main_ge [Fintype κ] (i : ι) (lam : ℝ) :
    (((G i).signlessLapMatrix ℝ + joinDegDiag H I i ℝ).charpoly.roots.count lam : ℤ) -
        Fintype.card κ ≤
      (((hmJoin H G I).signlessLapMatrix ℝ).charpoly.roots.count lam : ℤ) := by
  have h := hmJoin_universal_zero_gamma_multiplicity_main_ge H G I (1 : ℝ) 0 1 i lam
  simpa [universalAdjMatrix_signlessLap] using h

/-- Repaired signless Laplacian remaining-eigenvalue theorem (`main.tex` L1208). -/
theorem hmJoin_signlessLapMatrix_remaining_root_Phi [Fintype κ] {lam : ℝ}
    (htot : (((hmJoin H G I).signlessLapMatrix ℝ).charpoly).IsRoot lam)
    (hrem : (∀ i, ¬ ((G i).signlessLapMatrix ℝ + joinDegDiag H I i ℝ).charpoly.IsRoot lam) ∨
      ∑ i : ι, Int.toNat (carriedMultiplicity
          ((G i).signlessLapMatrix ℝ + joinDegDiag H I i ℝ) (indexingMatrix (I i) ℝ) lam) <
        ((hmJoin H G I).signlessLapMatrix ℝ).charpoly.roots.count lam) :
    (PhiPoly H (fun i ↦ (G i).signlessLapMatrix ℝ + joinDegDiag H I i ℝ)
      (fun i ↦ indexingMatrix (I i) ℝ)).eval lam = 0 := by
  have h := hmJoin_universal_zero_gamma_remaining_root_Phi H G I (1 : ℝ) 0 1
    (by simpa [universalAdjMatrix_signlessLap] using htot)
    (by simpa [universalAdjMatrix_signlessLap] using hrem)
  simpa [universalAdjMatrix_signlessLap] using h

end UniversalCorollaries

end UniversalSpectra

end Papers.arxiv_2402_10557
