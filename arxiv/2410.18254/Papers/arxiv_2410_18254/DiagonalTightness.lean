module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Alhejji, "Refining Ky Fan's
   majorization relation with linear programming", arXiv:2410.18254 (v3),
   https://arxiv.org/abs/2410.18254v3, DOI: https://doi.org/10.1007/s00023-025-01592-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2410_18254.Defs

/-!
# Diagonal Alignment Terms and Combinatorial Tightness

Formalization of Section 3.3 (`subsec: tightness`) and Appendix A (`sec: appendix`) of Mohammad A.
Alhejji, "Refining Ky Fan's majorization relation with linear programming", `arXiv:2410.18254v3`
(2025), under standard Lean axioms.

## Main declarations

- `diagSpectralFlag`, `topEigProj_diagSpectralFlag`, `explicit_form_for_alignment_terms`:
  standard-basis spectral flags for diagonal Hermitian matrices and the closed-form formula for
  diagonal alignment terms (`lem: explicit form for alignment terms`).
- `some_align_are_ok`, `isFeasiblePair_iff_reduced`, `every_sym_pair_is_feasible`: redundant
  alignment constraints and feasibility of symmetric pairs (`lem: some align are ok`,
  `eq: comb align cons reduced`, `lem: every sym pair is feasible`).
- `orderedElem`, `firstStepM`, `firstStepR`, `firstStepY`, `firstStepSet`,
  `minimality_implies_equalities`, `ys_are_distinct_and_monotonic`, `feasibility_of_S`,
  `optimal_S`: first-step construction optimizing the second subset given the first
  (`subsubsec: first`).
- `the_other_foot`, `final_lemma`, `exists_symmetric_ge_combObjective`,
  `combObjective_le_opKyFanSum_diag_add`, `comb_tightness_for_diagonal_operators`: second-step
  dominance argument and combinatorial tightness equal to $s_k(D_1 + D_2)$ (`subsubsec: second`,
  `eq: obj comb`, `eq: observation about symmetric set pair`).
- `pairToLPVec`, `mem_alignedPolyhedron_pairToLPVec_iff`, `lpObjective_pairToLPVec`,
  `lpObjective_le_opKyFanSum_diag_add_of_zeroOne`, `opKyFanSum_diag_add_le_lpBound`,
  `lpBound_diag_eq_of_subset_convexHull_zeroOne`: correspondence between $\{0,1\}$ points of the
  alignment polyhedron and combinatorial feasible pairs.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18254v3`):
- `subsec: tightness` (L451-531): `lem: explicit form for alignment terms` (L476-493),
  `eq: obj comb` (L498-500), `eq: comb align cons` (L503-505),
  `eq: observation about symmetric set pair` (L512-518).
- `sec: appendix` (L860-1052): `lem: some align are ok` (L864-873),
  `eq: comb align cons reduced` (L876-878), `lem: every sym pair is feasible` (L883-892),
  `subsubsec: first` (L898-980), `lem: minimality implies equalities` (L911-927),
  `lem: y's are distinct and monotonic` (L931-943), `lem: feasiblity of S` (L946-963),
  `lem: optimal S` (L968-979), `subsubsec: second` (L983-1051),
  `lem: the other foot` (L988-1037), `lem: final lemma` (L1040-1051).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_18254

open scoped ComplexOrder Matrix

private theorem card_filter_lt_fin {d m : ℕ} (hm : m ≤ d) :
    (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < m).card = m := by
  have hbij :
      (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < m).card =
        (Finset.univ : Finset (Fin m)).card :=
    Finset.card_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨Fin.castLE hm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
  simpa using hbij

/-! ### 1. Diagonal Eigenvalues, Spectral Flags, and Alignment Terms -/

section DiagonalSpectralFlags

/-- For a real diagonal matrix whose entries are antitone along a permutation `σ`, the sorted
eigenvalues equal `μ ∘ σ`. -/
theorem sortedEigenvalues_diagonal_of_antitone {d : ℕ} {μ : Fin d → ℝ}
    {σ : Equiv.Perm (Fin d)} (hanti : Antitone (μ ∘ σ)) :
    sortedEigenvalues (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ) = μ ∘ σ := by
  ext i
  let hD := Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ
  let hD' := Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) (μ ∘ σ)
  have hreidx :
      (Matrix.diagonal fun r : Fin d ↦ (μ r : ℂ)).reindex σ.symm σ.symm =
        Matrix.diagonal fun r : Fin d ↦ ((μ ∘ σ) r : ℂ) := by
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.diagonal_apply, Function.comp_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, show σ a ≠ σ b from fun h ↦ hab (σ.injective h)]
  have h1 := Matrix.IsHermitian.eigenvalues₀_reindex hD σ.symm
    (finCongr (Fintype.card_fin d).symm i)
  have h2 := congrFun (Matrix.IsHermitian.eigenvalues₀_congr hreidx (hD.reindex σ.symm) hD')
    (finCongr (Fintype.card_fin d).symm i)
  rw [sortedEigenvalues_apply,
    show hD.eigenvalues₀ (finCongr (Fintype.card_fin d).symm i) =
        hD'.eigenvalues₀ (finCongr (Fintype.card_fin d).symm i) by rw [← h2, h1]; congr 1,
    Matrix.IsHermitian.eigenvalues₀_diagonal_of_antitone (𝕜 := ℂ) hanti]
  simp

/-- The sorted eigenvalues of a real diagonal matrix coincide with `TauCeti.decSort μ`. -/
theorem sortedEigenvalues_diagonal_ofReal {d : ℕ} (μ : Fin d → ℝ) :
    sortedEigenvalues (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ) = TauCeti.decSort μ := by
  have hanti : Antitone (μ ∘ Tuple.sortDesc μ) := by
    rw [← TauCeti.decSort_eq_comp_sortDesc]; exact TauCeti.decSort_antitone μ
  rw [sortedEigenvalues_diagonal_of_antitone hanti, ← TauCeti.decSort_eq_comp_sortDesc]

/-- The operator Ky Fan sum of a real diagonal matrix equals the vector Ky Fan sum of its
diagonal entries. -/
theorem opKyFanSum_diagonal_ofReal {d : ℕ} (k : ℕ) (μ : Fin d → ℝ) :
    opKyFanSum k (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ) = kyFanSum k μ := by
  rw [opKyFanSum_eq_kyFanSum, sortedEigenvalues_diagonal_ofReal, kyFanSum_def, kyFanSum_def,
    TauCeti.decSort_decSort]

/-- The operator Ky Fan sum of the sum of two real diagonal matrices equals the Ky Fan sum of the
pointwise sum of their diagonals. -/
theorem opKyFanSum_diagonal_add {d : ℕ} (k : ℕ) (μ₁ μ₂ : Fin d → ℝ) :
    opKyFanSum k
      ((Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₁).add
        (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₂)) =
      kyFanSum k (fun i ↦ μ₁ i + μ₂ i) := by
  have hmat :
      (Matrix.diagonal fun i : Fin d ↦ (μ₁ i : ℂ)) +
        (Matrix.diagonal fun i : Fin d ↦ (μ₂ i : ℂ)) =
        Matrix.diagonal fun i : Fin d ↦ ((μ₁ i + μ₂ i : ℝ) : ℂ) := by
    ext a b; simp only [Matrix.add_apply, Matrix.diagonal_apply, Complex.ofReal_add]
    split_ifs <;> simp
  rw [← opKyFanSum_diagonal_ofReal k (fun i ↦ μ₁ i + μ₂ i), opKyFanSum_def, opKyFanSum_def]
  exact Finset.sum_congr rfl fun i _ ↦ congrFun (Matrix.IsHermitian.eigenvalues₀_congr hmat _ _) i

/-- The sum of `μ` over any `k`-element subset is bounded above by `kyFanSum k μ`. -/
private theorem sum_le_kyFanSum {d k : ℕ} (μ : Fin d → ℝ) {S : Finset (Fin d)} (hS : S.card = k) :
    ∑ i ∈ S, μ i ≤ kyFanSum k μ := by
  rw [kyFanSum_eq_prefixSum, ← hS]; exact TauCeti.sum_le_prefixSum_decSort μ S

/-- For `k ≤ d`, there exists a `k`-element subset achieving `kyFanSum k μ`. -/
private theorem exists_card_eq_sum_eq_kyFanSum {d k : ℕ} (hk : k ≤ d) (μ : Fin d → ℝ) :
    ∃ S : Finset (Fin d), S.card = k ∧ ∑ i ∈ S, μ i = kyFanSum k μ := by
  let I : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < k
  refine ⟨I.image (Tuple.sortDesc μ), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (Tuple.sortDesc μ).injective]
    exact card_filter_lt_fin hk
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ (Tuple.sortDesc μ).injective h), kyFanSum_def]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl

/-- Standard-basis spectral flag for a real diagonal matrix `diagonal μ` ordered by a permutation
`σ` satisfying `Antitone (μ ∘ σ)`. -/
def diagSpectralFlag {d : ℕ} (μ : Fin d → ℝ) (σ : Equiv.Perm (Fin d))
    (hanti : Antitone (μ ∘ σ)) :
    SpectralFlag (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ) where
  vec t := EuclideanSpace.basisFun (Fin d) ℂ (σ t)
  orthonormal := (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.comp σ σ.injective
  mulVec_eq t := by
    rw [sortedEigenvalues_diagonal_of_antitone hanti]
    ext a
    simp only [Function.comp_apply, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      Matrix.diagonal_mulVec_single, mul_one, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp

/-- The `t`-th eigenvector in `diagSpectralFlag μ σ hanti` is the standard basis vector at `σ t`. -/
@[simp]
theorem diagSpectralFlag_vec {d : ℕ} (μ : Fin d → ℝ) (σ : Equiv.Perm (Fin d))
    (hanti : Antitone (μ ∘ σ)) (t : Fin d) :
    (diagSpectralFlag μ σ hanti).vec t = EuclideanSpace.basisFun (Fin d) ℂ (σ t) := by
  rfl

/-- Rank-1 spectral projector of a diagonal spectral flag is the coordinate projector at `σ t`. -/
theorem rankOneProj_diagSpectralFlag {d : ℕ} (μ : Fin d → ℝ) (σ : Equiv.Perm (Fin d))
    (hanti : Antitone (μ ∘ σ)) (t : Fin d) :
    rankOneProj (diagSpectralFlag μ σ hanti) t =
      Matrix.diagonal fun i : Fin d ↦ if i = σ t then (1 : ℂ) else 0 := by
  ext a b
  simp only [rankOneProj_apply, diagSpectralFlag_vec, EuclideanSpace.basisFun_apply,
    PiLp.ofLp_single, Pi.single_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; by_cases ha : a = σ t <;> simp [ha]
  · simp only [hab, ↓reduceIte]
    by_cases ha : a = σ t
    · have hb : b ≠ σ t := fun h ↦ hab (ha.trans h.symm)
      simp [ha, hb]
    · simp [ha]

/-- Largest-`ℓ` spectral projector of a diagonal spectral flag is the diagonal indicator of
`diagTopIdx σ ℓ`. -/
theorem topEigProj_diagSpectralFlag {d : ℕ} (μ : Fin d → ℝ) (σ : Equiv.Perm (Fin d))
    (hanti : Antitone (μ ∘ σ)) (ℓ : ℕ) :
    topEigProj (diagSpectralFlag μ σ hanti) ℓ =
      Matrix.diagonal fun i : Fin d ↦ if i ∈ diagTopIdx σ ℓ then (1 : ℂ) else 0 := by
  ext a b
  rw [topEigProj_def, Matrix.sum_apply]
  simp_rw [rankOneProj_diagSpectralFlag, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, mem_diagTopIdx_iff]
    have hsum :
        (∑ x ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < ℓ),
          if a = σ x then (1 : ℂ) else 0) =
          ∑ x ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < ℓ),
            if x = σ.symm a then (1 : ℂ) else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by
        simp [show a = σ x ↔ x = σ.symm a from ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩]
    rw [hsum, Finset.sum_ite_eq']
    simp
  · simp [hab]

/-- Decreasing rearrangement of the sum of two indicator functions `1_A + 1_B` on `Fin d`. -/
private theorem decSort_sum_ind_eq {d : ℕ} (A B : Finset (Fin d)) (j : Fin d) :
    TauCeti.decSort
      (fun i : Fin d ↦ (if i ∈ A then (1 : ℝ) else 0) + (if i ∈ B then (1 : ℝ) else 0)) j =
      (if (j : ℕ) < (A ∩ B).card then (1 : ℝ) else 0) +
        (if (j : ℕ) < (A ∪ B).card then (1 : ℝ) else 0) := by
  let f : Fin d → ℝ :=
    fun i ↦ (if i ∈ A then (1 : ℝ) else 0) + (if i ∈ B then (1 : ℝ) else 0)
  change TauCeti.decSort f j = _
  have hf_val : ∀ i, f i = 0 ∨ f i = 1 ∨ f i = 2 := fun i ↦ by
    dsimp only [f]
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp only [hA, hB, ↓reduceIte] <;> norm_num
  have hdec_val : TauCeti.decSort f j = 0 ∨ TauCeti.decSort f j = 1 ∨ TauCeti.decSort f j = 2 := by
    rw [TauCeti.decSort_eq_comp_sortDesc]; exact hf_val (Tuple.sortDesc f j)
  have hcard_ge : ∀ c : ℝ,
      c ≤ TauCeti.decSort f j ↔ (j : ℕ) < (Finset.univ.filter fun i : Fin d ↦ c ≤ f i).card := by
    intro c
    have h1 := Tuple.lt_card_ge_iff_apply_ge_of_antitone (TauCeti.decSort_antitone f) (j := j)
      (a := c)
    have h2 :
        (Finset.univ.filter fun i : Fin d ↦ c ≤ TauCeti.decSort f i).card =
          (Finset.univ.filter fun i : Fin d ↦ c ≤ f i).card :=
      Finset.card_equiv (Tuple.sortDesc f) fun i ↦ by simp [TauCeti.decSort_eq_comp_sortDesc]
    rw [← h2]; exact h1.symm
  have hge2 : (2 : ℝ) ≤ TauCeti.decSort f j ↔ (j : ℕ) < (A ∩ B).card := by
    rw [hcard_ge 2, show (Finset.univ.filter fun i : Fin d ↦ (2 : ℝ) ≤ f i) = A ∩ B by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, f]
      by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp only [hA, hB, ↓reduceIte] <;> norm_num]
  have hge1 : (1 : ℝ) ≤ TauCeti.decSort f j ↔ (j : ℕ) < (A ∪ B).card := by
    rw [hcard_ge 1, show (Finset.univ.filter fun i : Fin d ↦ (1 : ℝ) ≤ f i) = A ∪ B by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, f]
      by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp only [hA, hB, ↓reduceIte] <;> norm_num]
  have hab : (A ∩ B).card ≤ (A ∪ B).card := Finset.card_le_card Finset.inter_subset_union
  by_cases hj1 : (j : ℕ) < (A ∩ B).card
  · have hj2 : (j : ℕ) < (A ∪ B).card := lt_of_lt_of_le hj1 hab
    have hv2 : (2 : ℝ) ≤ TauCeti.decSort f j := hge2.mpr hj1
    simp only [hj1, hj2, ↓reduceIte]; rcases hdec_val with h | h | h <;> linarith
  · by_cases hj2 : (j : ℕ) < (A ∪ B).card
    · have hv2 : ¬ ((2 : ℝ) ≤ TauCeti.decSort f j) := fun h ↦ hj1 (hge2.mp h)
      have hv1 : (1 : ℝ) ≤ TauCeti.decSort f j := hge1.mpr hj2
      simp only [hj1, hj2, ↓reduceIte]; rcases hdec_val with h | h | h <;> linarith
    · have hv1 : ¬ ((1 : ℝ) ≤ TauCeti.decSort f j) := fun h ↦ hj2 (hge1.mp h)
      simp only [hj1, hj2, ↓reduceIte]; rcases hdec_val with h | h | h <;> linarith

/-- Explicit closed form for diagonal alignment terms (`lem: explicit form for alignment terms`):
for diagonal spectral flags with permutations `σ₁, σ₂`,
`α_{(ℓ₁, ℓ₂)}^{(k)} = min(k, |Ω¹_{ℓ₁} ∩ Ω²_{ℓ₂}|) + min(k, |Ω¹_{ℓ₁} ∪ Ω²_{ℓ₂}|)`. -/
theorem explicit_form_for_alignment_terms {d : ℕ} {μ₁ μ₂ : Fin d → ℝ}
    {σ₁ σ₂ : Equiv.Perm (Fin d)} (h₁ : Antitone (μ₁ ∘ σ₁)) (h₂ : Antitone (μ₂ ∘ σ₂))
    (k ℓ₁ ℓ₂ : ℕ) :
    alignmentTermVal (diagSpectralFlag μ₁ σ₁ h₁) (diagSpectralFlag μ₂ σ₂ h₂) k ℓ₁ ℓ₂ =
      (min k (diagTopIdx σ₁ ℓ₁ ∩ diagTopIdx σ₂ ℓ₂).card : ℝ) +
        (min k (diagTopIdx σ₁ ℓ₁ ∪ diagTopIdx σ₂ ℓ₂).card : ℝ) := by
  let A := diagTopIdx σ₁ ℓ₁
  let B := diagTopIdx σ₂ ℓ₂
  let f : Fin d → ℝ :=
    fun i ↦ (if i ∈ A then (1 : ℝ) else 0) + (if i ∈ B then (1 : ℝ) else 0)
  have hproj :
      topEigProj (diagSpectralFlag μ₁ σ₁ h₁) ℓ₁ + topEigProj (diagSpectralFlag μ₂ σ₂ h₂) ℓ₂ =
        Matrix.diagonal fun i : Fin d ↦ (f i : ℂ) := by
    rw [topEigProj_diagSpectralFlag, topEigProj_diagSpectralFlag]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, f, A, B, Complex.ofReal_add]
      by_cases hA : a ∈ diagTopIdx σ₁ ℓ₁ <;> by_cases hB : a ∈ diagTopIdx σ₂ ℓ₂ <;>
        simp only [hA, hB, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero]
    · simp [hab]
  have hsum_herm :
      (topEigProj (diagSpectralFlag μ₁ σ₁ h₁) ℓ₁ +
        topEigProj (diagSpectralFlag μ₂ σ₂ h₂) ℓ₂).IsHermitian := by
    rw [hproj]; exact Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) f
  rw [alignmentTermVal_eq _ _ _ _ _ hsum_herm]
  have hop :
      opKyFanSum k hsum_herm = opKyFanSum k (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) f) := by
    simp only [opKyFanSum_def]
    exact Finset.sum_congr rfl fun i _ ↦
      congrFun (Matrix.IsHermitian.eigenvalues₀_congr hproj _ _) i
  rw [hop, opKyFanSum_diagonal_ofReal, kyFanSum_def]
  have hrewrite :
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < k), TauCeti.decSort f j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < k),
          if (j : ℕ) < (A ∩ B).card then (1 : ℝ) else 0) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < k),
            if (j : ℕ) < (A ∪ B).card then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ decSort_sum_ind_eq A B j
  have hcount : ∀ m : ℕ, m ≤ d →
      (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < k),
        if (j : ℕ) < m then (1 : ℝ) else 0) = (min k m : ℝ) := by
    intro m hm
    rw [Finset.sum_boole, Finset.filter_filter,
      show (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < k ∧ (j : ℕ) < m) =
        Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < min k m by
          ext j; simp [lt_min_iff],
      card_filter_lt_fin (le_trans (min_le_right k m) hm), Nat.cast_min]
  rw [hrewrite, hcount _ (by simpa using Finset.card_le_univ (A ∩ B)),
    hcount _ (by simpa using Finset.card_le_univ (A ∪ B))]

end DiagonalSpectralFlags

/-! ### 2. Index Chains, Induced Rank Orders, and Initial Appendix A Lemmas -/

section CombinatorialSetup

@[simp]
private theorem diagTopIdx_zero {d : ℕ} (σ : Equiv.Perm (Fin d)) : diagTopIdx σ 0 = ∅ := by
  ext i; simp

private theorem diagTopIdx_eq_univ {d ℓ : ℕ} (σ : Equiv.Perm (Fin d)) (hℓ : d ≤ ℓ) :
    diagTopIdx σ ℓ = Finset.univ := by
  ext i; simp only [mem_diagTopIdx_iff, Finset.mem_univ, iff_true]
  exact lt_of_lt_of_le (σ.symm i).2 hℓ

private theorem diagTopIdx_mono {d : ℕ} (σ : Equiv.Perm (Fin d)) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    diagTopIdx σ ℓ₁ ⊆ diagTopIdx σ ℓ₂ := fun i hi ↦
  (mem_diagTopIdx_iff σ ℓ₂ i).mpr (lt_of_lt_of_le ((mem_diagTopIdx_iff σ ℓ₁ i).mp hi) h)

private theorem card_diagTopIdx {d : ℕ} (σ : Equiv.Perm (Fin d)) (ℓ : ℕ) :
    (diagTopIdx σ ℓ).card = min d ℓ := by
  have hbij : (diagTopIdx σ ℓ).card = (Finset.univ : Finset (Fin (min d ℓ))).card :=
    Finset.card_bij
      (fun i hi ↦ ⟨(σ.symm i : ℕ), lt_min (σ.symm i).2 ((mem_diagTopIdx_iff σ ℓ i).mp hi)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ σ.symm.injective (Fin.ext (Fin.mk.inj h)))
      (fun j _ ↦ ⟨σ (Fin.castLE (min_le_left d ℓ) j),
        (mem_diagTopIdx_iff σ ℓ _).mpr (by simpa using lt_of_lt_of_le j.2 (min_le_right d ℓ)),
        Fin.ext (by simp)⟩)
  simpa using hbij

private theorem card_diagTopIdx_of_le {d ℓ : ℕ} (σ : Equiv.Perm (Fin d)) (hℓ : ℓ ≤ d) :
    (diagTopIdx σ ℓ).card = ℓ := by
  rw [card_diagTopIdx, min_eq_right hℓ]

private theorem diagTopIdx_succ {d ℓ : ℕ} (σ : Equiv.Perm (Fin d)) (hℓ : ℓ < d) :
    diagTopIdx σ (ℓ + 1) = insert (σ ⟨ℓ, hℓ⟩) (diagTopIdx σ ℓ) := by
  ext i
  simp only [mem_diagTopIdx_iff, Finset.mem_insert, Nat.lt_succ_iff]
  constructor
  · intro hi
    rcases lt_or_eq_of_le hi with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl (σ.symm.injective (Fin.ext (by simpa using heq)))
  · rintro (rfl | hlt)
    · simp
    · exact le_of_lt hlt

private theorem card_inter_diagTopIdx_succ_le {d ℓ : ℕ} (σ : Equiv.Perm (Fin d))
    (A : Finset (Fin d)) :
    (A ∩ diagTopIdx σ (ℓ + 1)).card ≤ (A ∩ diagTopIdx σ ℓ).card + 1 := by
  by_cases hℓ : ℓ < d
  · rw [diagTopIdx_succ σ hℓ]
    have hsub : A ∩ insert (σ ⟨ℓ, hℓ⟩) (diagTopIdx σ ℓ) ⊆
        insert (σ ⟨ℓ, hℓ⟩) (A ∩ diagTopIdx σ ℓ) := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxA, hx'⟩
      rcases Finset.mem_insert.mp hx' with rfl | hxℓ
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxA, hxℓ⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  · have hd : d ≤ ℓ := Nat.le_of_not_lt hℓ
    rw [diagTopIdx_eq_univ σ (le_trans hd (Nat.le_succ ℓ)), diagTopIdx_eq_univ σ hd]
    exact Nat.le_succ _

private theorem mem_of_card_inter_diagTopIdx_succ_gt {d ℓ : ℕ} (σ : Equiv.Perm (Fin d)) (hℓ : ℓ < d)
    (A : Finset (Fin d))
    (h : (A ∩ diagTopIdx σ ℓ).card < (A ∩ diagTopIdx σ (ℓ + 1)).card) :
    σ ⟨ℓ, hℓ⟩ ∈ A := by
  by_contra hnot
  have hsub : A ∩ diagTopIdx σ (ℓ + 1) ⊆ A ∩ diagTopIdx σ ℓ := by
    intro x hx
    rw [diagTopIdx_succ σ hℓ, Finset.mem_inter, Finset.mem_insert] at hx
    rcases hx with ⟨hxA, rfl | hxℓ⟩
    · exact absurd hxA hnot
    · exact Finset.mem_inter.mpr ⟨hxA, hxℓ⟩
  exact Nat.not_lt.mpr (Finset.card_le_card hsub) h

private theorem diagRank_lt {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d) : diagRank σ x < d := by
  rw [diagRank_apply]; exact (σ.symm x).2

private theorem mem_diagTopIdx_iff_diagRank_lt {d : ℕ} (σ : Equiv.Perm (Fin d)) (ℓ : ℕ)
    (x : Fin d) :
    x ∈ diagTopIdx σ ℓ ↔ diagRank σ x < ℓ := by
  rw [diagRank_apply]; exact mem_diagTopIdx_iff σ ℓ x

private theorem le_of_diagRank_le {d : ℕ} {μ : Fin d → ℝ} {σ : Equiv.Perm (Fin d)}
    (hanti : Antitone (μ ∘ σ)) {x y : Fin d} (h : diagRank σ x ≤ diagRank σ y) :
    μ y ≤ μ x := by
  rw [diagRank_apply, diagRank_apply] at h
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hanti (Fin.le_def.mpr h)

/-- Automatic alignment bounds for any `k`-set pair (`lem: some align are ok`). -/
theorem some_align_are_ok {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d))
    {S₁ S₂ : Finset (Fin d)} (hS₁ : S₁.card = k) (hS₂ : S₂.card = k) (ℓ₁ ℓ₂ : ℕ) :
    (S₁ ∩ diagTopIdx σ₁ ℓ₁).card + (S₂ ∩ diagTopIdx σ₂ ℓ₂).card ≤
      min (2 * k)
        ((diagTopIdx σ₁ ℓ₁ ∩ diagTopIdx σ₂ ℓ₂).card +
          (diagTopIdx σ₁ ℓ₁ ∪ diagTopIdx σ₂ ℓ₂).card) := by
  refine le_min ?_ ?_
  · have h1 : (S₁ ∩ diagTopIdx σ₁ ℓ₁).card ≤ k :=
      hS₁ ▸ Finset.card_le_card Finset.inter_subset_left
    have h2 : (S₂ ∩ diagTopIdx σ₂ ℓ₂).card ≤ k :=
      hS₂ ▸ Finset.card_le_card Finset.inter_subset_left
    omega
  · have h1 : (S₁ ∩ diagTopIdx σ₁ ℓ₁).card ≤ (diagTopIdx σ₁ ℓ₁).card :=
      Finset.card_le_card Finset.inter_subset_right
    have h2 : (S₂ ∩ diagTopIdx σ₂ ℓ₂).card ≤ (diagTopIdx σ₂ ℓ₂).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hie := Finset.card_union_add_card_inter (diagTopIdx σ₁ ℓ₁) (diagTopIdx σ₂ ℓ₂)
    omega

/-- Reduced characterization of combinatorial feasible pairs (`eq: comb align cons reduced`). -/
theorem isFeasiblePair_iff_reduced {d k : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin d)}
    {S₁ S₂ : Finset (Fin d)} :
    IsFeasiblePair σ₁ σ₂ k S₁ S₂ ↔
      S₁.card = k ∧ S₂.card = k ∧
        ∀ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ → ℓ₁ ≤ d → 1 ≤ ℓ₂ → ℓ₂ ≤ d →
          (S₁ ∩ diagTopIdx σ₁ ℓ₁).card + (S₂ ∩ diagTopIdx σ₂ ℓ₂).card ≤
            (diagTopIdx σ₁ ℓ₁ ∩ diagTopIdx σ₂ ℓ₂).card + k := by
  rw [isFeasiblePair_iff]
  constructor
  · rintro ⟨hS₁, hS₂, hcons⟩
    refine ⟨hS₁, hS₂, fun ℓ₁ ℓ₂ h1 h1d h2 h2d ↦ ?_⟩
    have hc := hcons ℓ₁ ℓ₂ h1 h1d h2 h2d
    have hmin1 := min_le_right k (diagTopIdx σ₁ ℓ₁ ∩ diagTopIdx σ₂ ℓ₂).card
    have hmin2 := min_le_left k (diagTopIdx σ₁ ℓ₁ ∪ diagTopIdx σ₂ ℓ₂).card
    omega
  · rintro ⟨hS₁, hS₂, hcons⟩
    refine ⟨hS₁, hS₂, fun ℓ₁ ℓ₂ h1 h1d h2 h2d ↦ ?_⟩
    have hred := hcons ℓ₁ ℓ₂ h1 h1d h2 h2d
    have hok := some_align_are_ok σ₁ σ₂ hS₁ hS₂ ℓ₁ ℓ₂
    have hok1 := le_trans hok (min_le_left _ _)
    have hok2 := le_trans hok (min_le_right _ _)
    have hab : (diagTopIdx σ₁ ℓ₁ ∩ diagTopIdx σ₂ ℓ₂).card ≤
        (diagTopIdx σ₁ ℓ₁ ∪ diagTopIdx σ₂ ℓ₂).card :=
      Finset.card_le_card Finset.inter_subset_union
    omega

/-- Every symmetric `k`-set pair `(S, S)` is feasible (`lem: every sym pair is feasible`). -/
theorem every_sym_pair_is_feasible {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d))
    {S : Finset (Fin d)} (hS : S.card = k) :
    IsFeasiblePair σ₁ σ₂ k S S := by
  rw [isFeasiblePair_iff]
  refine ⟨hS, hS, fun ℓ₁ ℓ₂ _ _ _ _ ↦ ?_⟩
  have hie := Finset.card_union_add_card_inter (S ∩ diagTopIdx σ₁ ℓ₁) (S ∩ diagTopIdx σ₂ ℓ₂)
  have hunion :
      (S ∩ diagTopIdx σ₁ ℓ₁) ∪ (S ∩ diagTopIdx σ₂ ℓ₂) =
        S ∩ (diagTopIdx σ₁ ℓ₁ ∪ diagTopIdx σ₂ ℓ₂) :=
    (Finset.inter_union_distrib_left S _ _).symm
  have hinter :
      (S ∩ diagTopIdx σ₁ ℓ₁) ∩ (S ∩ diagTopIdx σ₂ ℓ₂) =
        S ∩ (diagTopIdx σ₁ ℓ₁ ∩ diagTopIdx σ₂ ℓ₂) := by
    ext x; simp only [Finset.mem_inter]; tauto
  rw [hunion, hinter] at hie
  have h1 : (S ∩ (diagTopIdx σ₁ ℓ₁ ∩ diagTopIdx σ₂ ℓ₂)).card ≤
      min k (diagTopIdx σ₁ ℓ₁ ∩ diagTopIdx σ₂ ℓ₂).card :=
    le_min (hS ▸ Finset.card_le_card Finset.inter_subset_left)
      (Finset.card_le_card Finset.inter_subset_right)
  have h2 : (S ∩ (diagTopIdx σ₁ ℓ₁ ∪ diagTopIdx σ₂ ℓ₂)).card ≤
      min k (diagTopIdx σ₁ ℓ₁ ∪ diagTopIdx σ₂ ℓ₂).card :=
    le_min (hS ▸ Finset.card_le_card Finset.inter_subset_left)
      (Finset.card_le_card Finset.inter_subset_right)
  omega

end CombinatorialSetup

/-! ### 3. Appendix A.1: First Step Construction -/

section FirstStep

/-- Enumeration of a `k`-element subset `S ⊆ Fin d` in strictly increasing `diagRank σ` order. -/
def orderedElem {d k : ℕ} (σ : Equiv.Perm (Fin d)) {S : Finset (Fin d)}
    (hS : S.card = k) (i : Fin k) : Fin d :=
  σ ((S.image σ.symm).orderEmbOfFin
    (by rw [Finset.card_image_of_injective _ σ.symm.injective, hS]) i)

/-- Definitional unfolding of `orderedElem`. -/
theorem orderedElem_def {d k : ℕ} (σ : Equiv.Perm (Fin d)) {S : Finset (Fin d)}
    (hS : S.card = k) :
    orderedElem σ hS = fun i ↦
      σ ((S.image σ.symm).orderEmbOfFin
        (by rw [Finset.card_image_of_injective _ σ.symm.injective, hS]) i) := by
  rfl

private theorem diagRank_orderedElem_strictMono {d k : ℕ} (σ : Equiv.Perm (Fin d))
    {S : Finset (Fin d)} (hS : S.card = k) :
    StrictMono fun i : Fin k ↦ diagRank σ (orderedElem σ hS i) := by
  intro i j hij
  simp only [orderedElem_def, diagRank_apply, Equiv.symm_apply_apply]
  exact ((S.image σ.symm).orderEmbOfFin _).strictMono hij

private theorem orderedElem_injective {d k : ℕ} (σ : Equiv.Perm (Fin d))
    {S : Finset (Fin d)} (hS : S.card = k) :
    Function.Injective (orderedElem σ hS) := fun _ _ h ↦
  (diagRank_orderedElem_strictMono σ hS).injective (congrArg (diagRank σ) h)

private theorem orderedElem_mem {d k : ℕ} (σ : Equiv.Perm (Fin d))
    {S : Finset (Fin d)} (hS : S.card = k) (i : Fin k) :
    orderedElem σ hS i ∈ S := by
  have hmem := Finset.orderEmbOfFin_mem (S.image σ.symm)
    (by rw [Finset.card_image_of_injective _ σ.symm.injective, hS]) i
  rcases Finset.mem_image.mp hmem with ⟨x, hxS, hx⟩
  rw [orderedElem_def]; dsimp only
  rwa [← hx, Equiv.apply_symm_apply]

private theorem image_orderedElem {d k : ℕ} (σ : Equiv.Perm (Fin d))
    {S : Finset (Fin d)} (hS : S.card = k) :
    Finset.univ.image (orderedElem σ hS) = S := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact orderedElem_mem σ hS i
  · rw [Finset.card_image_of_injective _ (orderedElem_injective σ hS), Finset.card_univ,
      Fintype.card_fin, hS]

private theorem sum_orderedElem {d k : ℕ} (σ : Equiv.Perm (Fin d))
    {S : Finset (Fin d)} (hS : S.card = k) (μ : Fin d → ℝ) :
    ∑ i : Fin k, μ (orderedElem σ hS i) = ∑ x ∈ S, μ x := by
  conv_rhs => rw [← image_orderedElem σ hS]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ orderedElem_injective σ hS h)]

private theorem le_diagRank_orderedElem {d k : ℕ} (σ : Equiv.Perm (Fin d))
    {S : Finset (Fin d)} (hS : S.card = k) (i : Fin k) :
    i.1 ≤ diagRank σ (orderedElem σ hS i) := by
  have haux : ∀ n (hn : n < k), n ≤ diagRank σ (orderedElem σ hS ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 := ih (Nat.lt_of_succ_lt hn)
      have h2 := diagRank_orderedElem_strictMono σ hS
        (show (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin k) < ⟨n + 1, hn⟩ from
          Fin.lt_def.mpr (Nat.lt_succ_self n))
      dsimp only at h2
      omega
  exact haux i.1 i.2

/-- Helper counting elements of a `diagRank`-strictly-increasing image inside `diagTopIdx σ ℓ`. -/
private theorem exists_max_card_inter_diagTopIdx_of_strictMono {d k : ℕ} (σ : Equiv.Perm (Fin d))
    {f : Fin k → Fin d} (hmono : StrictMono fun j : Fin k ↦ diagRank σ (f j)) {ℓ : ℕ}
    (hne : (Finset.univ.image f ∩ diagTopIdx σ ℓ).Nonempty) :
    ∃ i : Fin k, diagRank σ (f i) + 1 ≤ ℓ ∧
      (Finset.univ.image f ∩ diagTopIdx σ ℓ).card = i.1 + 1 := by
  let I : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ diagRank σ (f j) + 1 ≤ ℓ
  have hI : I.Nonempty := by
    rcases hne with ⟨x, hx⟩
    rw [Finset.mem_inter, Finset.mem_image, mem_diagTopIdx_iff_diagRank_lt] at hx
    rcases hx with ⟨⟨j, _, rfl⟩, hrank⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_le_of_lt hrank⟩⟩
  let i : Fin k := I.max' hI
  have hi_le : diagRank σ (f i) + 1 ≤ ℓ := (Finset.mem_filter.mp (I.max'_mem hI)).2
  have hinj : Function.Injective f := fun _ _ h ↦ hmono.injective (congrArg (diagRank σ) h)
  have hset : Finset.univ.image f ∩ diagTopIdx σ ℓ =
      (Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < i.1 + 1).image f := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      mem_diagTopIdx_iff_diagRank_lt, Finset.mem_filter, Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨j, rfl⟩, hrank⟩
      exact ⟨j, Fin.le_def.mp (I.le_max' j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.succ_le_of_lt hrank⟩)), rfl⟩
    · rintro ⟨j, hji, rfl⟩
      exact ⟨⟨j, rfl⟩, lt_of_le_of_lt (hmono.monotone (Fin.le_def.mpr hji)) hi_le⟩
  refine ⟨i, hi_le, ?_⟩
  rw [hset, Finset.card_image_of_injective _ hinj, card_filter_lt_fin (Nat.succ_le_of_lt i.2)]

/-- One-based rank threshold `m_i = diagRank σ₁ (x_i) + 1 ∈ {1, ..., d}` of the `i`-th ordered
element of `S₁` (`subsubsec: first`). -/
def firstStepM {d k : ℕ} (σ₁ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i : Fin k) : ℕ :=
  diagRank σ₁ (orderedElem σ₁ hS₁ i) + 1

/-- Definitional unfolding of `firstStepM`. -/
theorem firstStepM_def {d k : ℕ} (σ₁ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) :
    firstStepM σ₁ hS₁ = fun i ↦ diagRank σ₁ (orderedElem σ₁ hS₁ i) + 1 := by
  rfl

/-- Pointwise evaluation of `firstStepM`. -/
@[simp]
theorem firstStepM_apply {d k : ℕ} (σ₁ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i : Fin k) :
    firstStepM σ₁ hS₁ i = diagRank σ₁ (orderedElem σ₁ hS₁ i) + 1 := by
  rfl

private theorem firstStepM_pos {d k : ℕ} (σ₁ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i : Fin k) : 1 ≤ firstStepM σ₁ hS₁ i :=
  Nat.succ_pos _

private theorem firstStepM_le {d k : ℕ} (σ₁ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i : Fin k) : firstStepM σ₁ hS₁ i ≤ d :=
  Nat.succ_le_of_lt (diagRank_lt σ₁ _)

private theorem le_firstStepM {d k : ℕ} (σ₁ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i : Fin k) : i.1 + 1 ≤ firstStepM σ₁ hS₁ i :=
  Nat.succ_le_succ (le_diagRank_orderedElem σ₁ hS₁ i)

private theorem strictMono_firstStepM {d k : ℕ} (σ₁ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) : StrictMono (firstStepM σ₁ hS₁) := fun _ _ h ↦
  Nat.succ_lt_succ (diagRank_orderedElem_strictMono σ₁ hS₁ h)

private theorem card_inter_diagTopIdx_firstStepM {d k : ℕ} (σ₁ : Equiv.Perm (Fin d))
    {S₁ : Finset (Fin d)} (hS₁ : S₁.card = k) (i : Fin k) :
    (S₁ ∩ diagTopIdx σ₁ (firstStepM σ₁ hS₁ i)).card = i.1 + 1 := by
  have hset :
      S₁ ∩ diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) =
        (Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < i.1 + 1).image (orderedElem σ₁ hS₁) := by
    ext x
    simp only [Finset.mem_inter, mem_diagTopIdx_iff_diagRank_lt, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, firstStepM_apply, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hxS, hrank⟩
      have hximg : x ∈ Finset.univ.image (orderedElem σ₁ hS₁) := by
        rwa [image_orderedElem σ₁ hS₁]
      rcases Finset.mem_image.mp hximg with ⟨j, _, rfl⟩
      exact ⟨j, Fin.le_def.mp ((diagRank_orderedElem_strictMono σ₁ hS₁).le_iff_le.mp hrank), rfl⟩
    · rintro ⟨j, hji, rfl⟩
      exact ⟨orderedElem_mem σ₁ hS₁ j,
        (diagRank_orderedElem_strictMono σ₁ hS₁).monotone (Fin.le_def.mpr hji)⟩
  rw [hset, Finset.card_image_of_injective _ (orderedElem_injective σ₁ hS₁),
    card_filter_lt_fin (Nat.succ_le_of_lt i.2)]

/-- The finite set of candidate thresholds `r ∈ {1, ..., d}` satisfying
`eq: constraint for first step` at index `i'`. -/
def firstStepCand {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i' : Fin k) : Finset ℕ :=
  (Finset.Icc 1 d).filter fun r ↦
    ∀ i : Fin k,
      (i.1 + 1) + (i'.1 + 1) ≤
        k + (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩ diagTopIdx σ₂ r).card

/-- Candidate threshold set `firstStepCand` is nonempty (`d` always belongs to it). -/
theorem firstStepCand_nonempty {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d))
    {S₁ : Finset (Fin d)} (hS₁ : S₁.card = k) (i' : Fin k) :
    (firstStepCand σ₁ σ₂ hS₁ i').Nonempty := by
  have hkd : k ≤ d := by rw [← hS₁]; simpa using Finset.card_le_univ S₁
  have hi' := i'.2
  refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, fun i ↦ ?_⟩⟩
  rw [diagTopIdx_eq_univ σ₂ le_rfl, Finset.inter_univ,
    card_diagTopIdx_of_le σ₁ (firstStepM_le σ₁ hS₁ i)]
  have hm := le_firstStepM σ₁ hS₁ i
  omega

/-- Minimal rank threshold `r_{i'} ∈ {1, ..., d}` satisfying `eq: constraint for first step`. -/
def firstStepR {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i' : Fin k) : ℕ :=
  (firstStepCand σ₁ σ₂ hS₁ i').min' (firstStepCand_nonempty σ₁ σ₂ hS₁ i')

/-- Definitional unfolding of `firstStepR`. -/
theorem firstStepR_def {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) :
    firstStepR σ₁ σ₂ hS₁ = fun i' ↦
      (firstStepCand σ₁ σ₂ hS₁ i').min' (firstStepCand_nonempty σ₁ σ₂ hS₁ i') := by
  rfl

private theorem firstStepR_pos {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i' : Fin k) : 1 ≤ firstStepR σ₁ σ₂ hS₁ i' :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).1

private theorem firstStepR_le_d {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i' : Fin k) : firstStepR σ₁ σ₂ hS₁ i' ≤ d :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1).2

/-- Zero-based index bound `firstStepR - 1 < d`. -/
theorem firstStepR_sub_one_lt {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i' : Fin k) : firstStepR σ₁ σ₂ hS₁ i' - 1 < d := by
  have h1 := firstStepR_pos σ₁ σ₂ hS₁ i'
  have h2 := firstStepR_le_d σ₁ σ₂ hS₁ i'
  omega

private theorem firstStepR_spec {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i' : Fin k) (i : Fin k) :
    (i.1 + 1) + (i'.1 + 1) ≤
      k + (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩
        diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i')).card :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (firstStepCand_nonempty σ₁ σ₂ hS₁ i'))).2 i

private theorem firstStepR_le {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i' : Fin k) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : ∀ i : Fin k, (i.1 + 1) + (i'.1 + 1) ≤
      k + (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩ diagTopIdx σ₂ r).card) :
    firstStepR σ₁ σ₂ hS₁ i' ≤ r := by
  by_cases hrd : r ≤ d
  · exact Finset.min'_le _ r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrd⟩, hr⟩)
  · exact le_trans (firstStepR_le_d σ₁ σ₂ hS₁ i') (Nat.le_of_not_le hrd)

private theorem exists_lt_of_lt_firstStepR {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d))
    {S₁ : Finset (Fin d)} (hS₁ : S₁.card = k) (i' : Fin k) {r : ℕ} (hr1 : 1 ≤ r)
    (hlt : r < firstStepR σ₁ σ₂ hS₁ i') :
    ∃ i : Fin k,
      k + (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩ diagTopIdx σ₂ r).card <
        (i.1 + 1) + (i'.1 + 1) := by
  by_contra hall
  push Not at hall
  exact Nat.not_le.mpr hlt (firstStepR_le σ₁ σ₂ hS₁ i' hr1 hall)

/-- Strengthened form of `lem: minimality implies equalities`, retaining the unit-step jump when
`r_{i'} > 1` (used in `lem: the other foot`). -/
private theorem minimality_implies_equalities_strong {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d))
    {S₁ : Finset (Fin d)} (hS₁ : S₁.card = k) (i' : Fin k) :
    ∃ i : Fin k,
      (i.1 + 1) + (i'.1 + 1) =
        k + (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩
          diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i')).card ∧
      ((firstStepR σ₁ σ₂ hS₁ i' = 1 ∧ i'.1 = 0 ∧ i.1 + 1 = k ∧
          (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩ diagTopIdx σ₂ 1).card = 1) ∨
        (1 < firstStepR σ₁ σ₂ hS₁ i' ∧
          (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩
            diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i')).card =
          (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩
            diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i' - 1)).card + 1)) := by
  rcases eq_or_lt_of_le (firstStepR_pos σ₁ σ₂ hS₁ i') with hr1 | hrgt
  · have hr1' : firstStepR σ₁ σ₂ hS₁ i' = 1 := hr1.symm
    have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i'.2
    let last : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
    have hlast_val : last.1 + 1 = k := by simp [last]; omega
    have hspec := firstStepR_spec σ₁ σ₂ hS₁ i' last
    rw [hr1'] at hspec
    have hle1 : (diagTopIdx σ₁ (firstStepM σ₁ hS₁ last) ∩ diagTopIdx σ₂ 1).card ≤ 1 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right)
        (by rw [card_diagTopIdx]; exact min_le_right d 1)
    refine ⟨last, ?_, Or.inl ⟨hr1', ?_, hlast_val, ?_⟩⟩
    · rw [hr1']; omega
    · omega
    · omega
  · obtain ⟨i, hi⟩ := exists_lt_of_lt_firstStepR σ₁ σ₂ hS₁ i' (by omega)
      (Nat.sub_lt (lt_trans Nat.zero_lt_one hrgt) Nat.one_pos)
    have hspec := firstStepR_spec σ₁ σ₂ hS₁ i' i
    have hstep := card_inter_diagTopIdx_succ_le σ₂ (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i))
      (ℓ := firstStepR σ₁ σ₂ hS₁ i' - 1)
    rw [Nat.sub_add_cancel (le_of_lt hrgt)] at hstep
    exact ⟨i, by omega, Or.inr ⟨hrgt, by omega⟩⟩

/-- Minimality of `r_{i'}` implies at least one tight constraint
(`lem: minimality implies equalities`). -/
theorem minimality_implies_equalities {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d))
    {S₁ : Finset (Fin d)} (hS₁ : S₁.card = k) (i' : Fin k) :
    ∃ i : Fin k,
      (i.1 + 1) + (i'.1 + 1) =
        k + (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩
          diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i')).card := by
  obtain ⟨i, heq, _⟩ := minimality_implies_equalities_strong σ₁ σ₂ hS₁ i'
  exact ⟨i, heq⟩

/-- Maximal element `y_{i'}` of `Ω²_{r_{i'}}` in the `≥²` order (`subsubsec: first`). -/
def firstStepY {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i' : Fin k) : Fin d :=
  σ₂ ⟨firstStepR σ₁ σ₂ hS₁ i' - 1, firstStepR_sub_one_lt σ₁ σ₂ hS₁ i'⟩

/-- Definitional unfolding of `firstStepY`. -/
theorem firstStepY_def {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) :
    firstStepY σ₁ σ₂ hS₁ = fun i' ↦
      σ₂ ⟨firstStepR σ₁ σ₂ hS₁ i' - 1, firstStepR_sub_one_lt σ₁ σ₂ hS₁ i'⟩ := by
  rfl

/-- Rank of `firstStepY` under `σ₂` equals `firstStepR - 1`. -/
theorem diagRank_firstStepY {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i' : Fin k) :
    diagRank σ₂ (firstStepY σ₁ σ₂ hS₁ i') = firstStepR σ₁ σ₂ hS₁ i' - 1 := by
  simp [firstStepY_def, diagRank_apply]

/-- Optimal second subset `S = {y_1, ..., y_k}` constructed in the first step
(`subsubsec: first`). -/
def firstStepSet {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) : Finset (Fin d) :=
  Finset.univ.image (firstStepY σ₁ σ₂ hS₁)

/-- Definitional unfolding of `firstStepSet`. -/
theorem firstStepSet_def {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) :
    firstStepSet σ₁ σ₂ hS₁ = Finset.univ.image (firstStepY σ₁ σ₂ hS₁) := by
  rfl

/-- Strict monotonicity of the sequence `r_{i'}`. -/
private theorem strictMono_firstStepR {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) :
    StrictMono (firstStepR σ₁ σ₂ hS₁) := by
  intro i'₁ i'₂ hlt
  obtain ⟨i, heq⟩ := minimality_implies_equalities σ₁ σ₂ hS₁ i'₁
  have hspec := firstStepR_spec σ₁ σ₂ hS₁ i'₂ i
  have hcard_lt :
      (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩ diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i'₁)).card <
        (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩ diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i'₂)).card := by
    have hval : i'₁.1 < i'₂.1 := hlt
    omega
  by_contra hle
  have hsub := Finset.inter_subset_inter
    (Finset.Subset.refl (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i)))
    (diagTopIdx_mono σ₂ (Nat.le_of_not_lt hle))
  exact Nat.not_lt.mpr (Finset.card_le_card hsub) hcard_lt

private theorem strictMono_diagRank_firstStepY {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d))
    {S₁ : Finset (Fin d)} (hS₁ : S₁.card = k) :
    StrictMono fun i' : Fin k ↦ diagRank σ₂ (firstStepY σ₁ σ₂ hS₁ i') := by
  intro i'₁ i'₂ hlt
  simp only [diagRank_firstStepY]
  have hr := strictMono_firstStepR σ₁ σ₂ hS₁ hlt
  have hpos := firstStepR_pos σ₁ σ₂ hS₁ i'₁
  omega

private theorem injective_firstStepY {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) :
    Function.Injective (firstStepY σ₁ σ₂ hS₁) := fun _ _ h ↦
  (strictMono_diagRank_firstStepY σ₁ σ₂ hS₁).injective (congrArg (diagRank σ₂) h)

private theorem card_firstStepSet {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) :
    (firstStepSet σ₁ σ₂ hS₁).card = k := by
  rw [firstStepSet_def, Finset.card_image_of_injective _ (injective_firstStepY σ₁ σ₂ hS₁),
    Finset.card_univ, Fintype.card_fin]

/-- The constructed set `S` has cardinality `k` and its elements `y_{i'}` are strictly increasing
in the `≥²` order (`lem: y's are distinct and monotonic`). -/
theorem ys_are_distinct_and_monotonic {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d))
    {S₁ : Finset (Fin d)} (hS₁ : S₁.card = k) :
    (firstStepSet σ₁ σ₂ hS₁).card = k ∧
      StrictMono fun i' : Fin k ↦ diagRank σ₂ (firstStepY σ₁ σ₂ hS₁ i') :=
  ⟨card_firstStepSet σ₁ σ₂ hS₁, strictMono_diagRank_firstStepY σ₁ σ₂ hS₁⟩

private theorem card_firstStepSet_inter_diagTopIdx_firstStepR {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d))
    {S₁ : Finset (Fin d)} (hS₁ : S₁.card = k) (i' : Fin k) :
    (firstStepSet σ₁ σ₂ hS₁ ∩ diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i')).card = i'.1 + 1 := by
  have hset :
      firstStepSet σ₁ σ₂ hS₁ ∩ diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i') =
        (Finset.univ.filter fun j' : Fin k ↦ (j' : ℕ) < i'.1 + 1).image (firstStepY σ₁ σ₂ hS₁) := by
    ext x
    simp only [firstStepSet_def, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      mem_diagTopIdx_iff_diagRank_lt, Finset.mem_filter, Nat.lt_succ_iff]
    constructor
    · rintro ⟨⟨j', rfl⟩, hrank⟩
      rw [diagRank_firstStepY] at hrank
      have hpos := firstStepR_pos σ₁ σ₂ hS₁ j'
      exact ⟨j', Fin.le_def.mp ((strictMono_firstStepR σ₁ σ₂ hS₁).le_iff_le.mp (by omega)), rfl⟩
    · rintro ⟨j', hj', rfl⟩
      rw [diagRank_firstStepY]
      have hle := (strictMono_firstStepR σ₁ σ₂ hS₁).monotone (Fin.le_def.mpr hj')
      have hpos := firstStepR_pos σ₁ σ₂ hS₁ j'
      exact ⟨⟨j', rfl⟩, by omega⟩
  rw [hset, Finset.card_image_of_injective _ (injective_firstStepY σ₁ σ₂ hS₁),
    card_filter_lt_fin (Nat.succ_le_of_lt i'.2)]

/-- The pair `(S₁, S)` is feasible (`lem: feasiblity of S`). -/
theorem feasibility_of_S {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) :
    IsFeasiblePair σ₁ σ₂ k S₁ (firstStepSet σ₁ σ₂ hS₁) := by
  rw [isFeasiblePair_iff_reduced]
  refine ⟨hS₁, card_firstStepSet σ₁ σ₂ hS₁, fun ℓ₁ ℓ₂ _ _ _ _ ↦ ?_⟩
  by_cases h1 : (S₁ ∩ diagTopIdx σ₁ ℓ₁).Nonempty
  · by_cases h2 : (firstStepSet σ₁ σ₂ hS₁ ∩ diagTopIdx σ₂ ℓ₂).Nonempty
    · rw [← image_orderedElem σ₁ hS₁] at h1
      obtain ⟨i, hi_le, hcard₁⟩ := exists_max_card_inter_diagTopIdx_of_strictMono σ₁
        (diagRank_orderedElem_strictMono σ₁ hS₁) h1
      rw [image_orderedElem σ₁ hS₁] at hcard₁
      rw [← firstStepM_apply σ₁ hS₁ i] at hi_le
      rw [firstStepSet_def] at h2
      obtain ⟨i', hi'_le, hcard₂⟩ := exists_max_card_inter_diagTopIdx_of_strictMono σ₂
        (strictMono_diagRank_firstStepY σ₁ σ₂ hS₁) h2
      rw [← firstStepSet_def] at hcard₂
      rw [diagRank_firstStepY, Nat.sub_add_cancel (firstStepR_pos σ₁ σ₂ hS₁ i')] at hi'_le
      rw [hcard₁, hcard₂]
      have hspec := firstStepR_spec σ₁ σ₂ hS₁ i' i
      have hcard_le := Finset.card_le_card
        (Finset.inter_subset_inter (diagTopIdx_mono σ₁ hi_le) (diagTopIdx_mono σ₂ hi'_le))
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h2, Finset.card_empty, add_zero]
      have hle : (S₁ ∩ diagTopIdx σ₁ ℓ₁).card ≤ k :=
        le_trans (Finset.card_le_card Finset.inter_subset_left) (le_of_eq hS₁)
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.card_empty, zero_add]
    have hle : (firstStepSet σ₁ σ₂ hS₁ ∩ diagTopIdx σ₂ ℓ₂).card ≤ k :=
      le_trans (Finset.card_le_card Finset.inter_subset_left)
        (le_of_eq (card_firstStepSet σ₁ σ₂ hS₁))
    omega

/-- The objective value at `(S₁, S)` is at least that at `(S₁, S₂)` (`lem: optimal S`). -/
theorem optimal_S {d k : ℕ} {μ₁ μ₂ : Fin d → ℝ} {σ₁ σ₂ : Equiv.Perm (Fin d)}
    (h₂ : Antitone (μ₂ ∘ σ₂)) {S₁ S₂ : Finset (Fin d)}
    (hfeas : IsFeasiblePair σ₁ σ₂ k S₁ S₂) :
    combObjective μ₁ μ₂ S₁ S₂ ≤
      combObjective μ₁ μ₂ S₁ (firstStepSet σ₁ σ₂ (isFeasiblePair_iff.mp hfeas).1) := by
  have hS₁ : S₁.card = k := (isFeasiblePair_iff.mp hfeas).1
  have hS₂ : S₂.card = k := (isFeasiblePair_iff.mp hfeas).2.1
  have hred := (isFeasiblePair_iff_reduced.mp hfeas).2.2
  rw [combObjective_apply, combObjective_apply]
  refine add_le_add le_rfl ?_
  rw [← sum_orderedElem σ₂ hS₂ μ₂, firstStepSet_def,
    Finset.sum_image (fun _ _ _ _ h ↦ injective_firstStepY σ₁ σ₂ hS₁ h)]
  refine Finset.sum_le_sum fun i' _ ↦ le_of_diagRank_le h₂ ?_
  rw [diagRank_firstStepY]
  have hr_le : firstStepR σ₁ σ₂ hS₁ i' ≤ firstStepM σ₂ hS₂ i' :=
    firstStepR_le σ₁ σ₂ hS₁ i' (firstStepM_pos σ₂ hS₂ i') fun i ↦ by
      have hc := hred (firstStepM σ₁ hS₁ i) (firstStepM σ₂ hS₂ i')
        (firstStepM_pos σ₁ hS₁ i) (firstStepM_le σ₁ hS₁ i)
        (firstStepM_pos σ₂ hS₂ i') (firstStepM_le σ₂ hS₂ i')
      rw [card_inter_diagTopIdx_firstStepM σ₁ hS₁ i,
        card_inter_diagTopIdx_firstStepM σ₂ hS₂ i'] at hc
      omega
  rw [firstStepM_apply] at hr_le
  omega

end FirstStep

/-! ### 4. Appendix A.2: Second Step and Combinatorial Tightness -/

section SecondStep

/-- For `i' = 0` (1-based `1`), `γ(1) = k` satisfies both the tight equality and `y_0 ∈ Ω¹_{m_k}`.
-/
private theorem firstStep_zero_witness {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d))
    {S₁ : Finset (Fin d)} (hS₁ : S₁.card = k) (hk : 0 < k) :
    let i'₀ : Fin k := ⟨0, hk⟩
    let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    (last.1 + 1) + (i'₀.1 + 1) =
      k + (diagTopIdx σ₁ (firstStepM σ₁ hS₁ last) ∩
        diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i'₀)).card ∧
      firstStepY σ₁ σ₂ hS₁ i'₀ ∈ diagTopIdx σ₁ (firstStepM σ₁ hS₁ last) := by
  intro i'₀ last
  have hi'₀_val : i'₀.1 = 0 := rfl
  have hlast_val : last.1 + 1 = k := by simp [last]; omega
  have hspec := firstStepR_spec σ₁ σ₂ hS₁ i'₀ last
  have hge1 :
      1 ≤ (diagTopIdx σ₁ (firstStepM σ₁ hS₁ last) ∩
        diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i'₀)).card := by omega
  rcases eq_or_lt_of_le (firstStepR_pos σ₁ σ₂ hS₁ i'₀) with hr1 | hrgt
  · have hr1' : firstStepR σ₁ σ₂ hS₁ i'₀ = 1 := hr1.symm
    have hlt_d : 0 < d := by have := firstStepR_sub_one_lt σ₁ σ₂ hS₁ i'₀; omega
    have htop1 : diagTopIdx σ₂ 1 = {firstStepY σ₁ σ₂ hS₁ i'₀} := by
      rw [diagTopIdx_succ σ₂ hlt_d, diagTopIdx_zero]; simp [firstStepY_def, hr1']
    have hle1 :
        (diagTopIdx σ₁ (firstStepM σ₁ hS₁ last) ∩
          diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i'₀)).card ≤ 1 := by
      rw [hr1', htop1]; exact le_trans (Finset.card_le_card Finset.inter_subset_right) (by simp)
    refine ⟨by omega, ?_⟩
    have hne : (diagTopIdx σ₁ (firstStepM σ₁ hS₁ last) ∩ {firstStepY σ₁ σ₂ hS₁ i'₀}).Nonempty := by
      rw [← htop1, ← hr1']; exact Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, hx⟩
    rw [Finset.mem_inter, Finset.mem_singleton] at hx
    exact hx.2 ▸ hx.1
  · obtain ⟨j, hj⟩ := exists_lt_of_lt_firstStepR σ₁ σ₂ hS₁ i'₀ (by omega)
      (Nat.sub_lt (lt_trans Nat.zero_lt_one hrgt) Nat.one_pos)
    have hj_last : j = last := Fin.ext (by
      have hjlt : j.1 < k := j.2
      have hlast' : last.1 = k - 1 := rfl
      omega)
    rw [hj_last] at hj
    have hstep := card_inter_diagTopIdx_succ_le σ₂ (diagTopIdx σ₁ (firstStepM σ₁ hS₁ last))
      (ℓ := firstStepR σ₁ σ₂ hS₁ i'₀ - 1)
    have hr_succ : firstStepR σ₁ σ₂ hS₁ i'₀ - 1 + 1 = firstStepR σ₁ σ₂ hS₁ i'₀ :=
      Nat.sub_add_cancel (le_of_lt hrgt)
    rw [hr_succ] at hstep
    refine ⟨by omega, ?_⟩
    have hgt_card :
        (diagTopIdx σ₁ (firstStepM σ₁ hS₁ last) ∩
          diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i'₀ - 1)).card <
          (diagTopIdx σ₁ (firstStepM σ₁ hS₁ last) ∩
            diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i'₀ - 1 + 1)).card := by
      rw [hr_succ]; omega
    exact mem_of_card_inter_diagTopIdx_succ_gt σ₂ (firstStepR_sub_one_lt σ₁ σ₂ hS₁ i'₀) _ hgt_card

private theorem exists_firstStepGamma_pos {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d))
    {S₁ : Finset (Fin d)} (hS₁ : S₁.card = k) {i' : Fin k} (hi' : 0 < i'.1) :
    (Finset.univ.filter fun i : Fin k ↦
      (i.1 + 1) + (i'.1 + 1) =
        k + (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩
          diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i')).card ∧
      (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩
        diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i' - 1)).card <
      (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩
        diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i')).card).Nonempty := by
  obtain ⟨i, heq, hcases⟩ := minimality_implies_equalities_strong σ₁ σ₂ hS₁ i'
  rcases hcases with ⟨_, hi'0, _, _⟩ | ⟨_, hjump⟩
  · omega
  · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq, by omega⟩⟩

/-- The map `γ : Fin k → Fin k` in `lem: the other foot`: `γ(0) = k - 1`, and for `i' > 0`,
`γ(i')` is minimal achieving the tight equality and unit step jump at `r_{i'}`. -/
private def firstStepGamma {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i' : Fin k) : Fin k :=
  if hi' : 0 < i'.1 then
    (Finset.univ.filter fun i : Fin k ↦
      (i.1 + 1) + (i'.1 + 1) =
        k + (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩
          diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i')).card ∧
      (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩
        diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i' - 1)).card <
      (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩
        diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i')).card).min'
      (exists_firstStepGamma_pos σ₁ σ₂ hS₁ hi')
  else
    ⟨k - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i'.2) Nat.one_pos⟩

private theorem firstStepGamma_spec {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) {S₁ : Finset (Fin d)}
    (hS₁ : S₁.card = k) (i' : Fin k) :
    ((firstStepGamma σ₁ σ₂ hS₁ i').1 + 1) + (i'.1 + 1) =
      k + (diagTopIdx σ₁ (firstStepM σ₁ hS₁ (firstStepGamma σ₁ σ₂ hS₁ i')) ∩
        diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i')).card ∧
      firstStepY σ₁ σ₂ hS₁ i' ∈
        diagTopIdx σ₁ (firstStepM σ₁ hS₁ (firstStepGamma σ₁ σ₂ hS₁ i')) := by
  by_cases hi' : 0 < i'.1
  · let γ := firstStepGamma σ₁ σ₂ hS₁ i'
    have hmem : γ ∈ Finset.univ.filter (fun i : Fin k ↦
        (i.1 + 1) + (i'.1 + 1) =
          k + (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩
            diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i')).card ∧
        (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩
          diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i' - 1)).card <
        (diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩
          diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i')).card) := by
      simp only [γ, firstStepGamma, hi', ↓reduceDIte]
      exact Finset.min'_mem _ (exists_firstStepGamma_pos σ₁ σ₂ hS₁ hi')
    rw [Finset.mem_filter] at hmem
    refine ⟨hmem.2.1, ?_⟩
    have hgt :
        (diagTopIdx σ₁ (firstStepM σ₁ hS₁ γ) ∩
          diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i' - 1)).card <
        (diagTopIdx σ₁ (firstStepM σ₁ hS₁ γ) ∩
          diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i' - 1 + 1)).card := by
      rw [Nat.sub_add_cancel (firstStepR_pos σ₁ σ₂ hS₁ i')]; exact hmem.2.2
    rw [firstStepY_def]
    exact mem_of_card_inter_diagTopIdx_succ_gt σ₂ (firstStepR_sub_one_lt σ₁ σ₂ hS₁ i') _ hgt
  · have hi'0 : i' = ⟨0, lt_of_le_of_lt (Nat.zero_le _) i'.2⟩ := Fin.ext (by simp; omega)
    simp only [firstStepGamma, hi', ↓reduceDIte]
    rw [hi'0]
    exact firstStep_zero_witness σ₁ σ₂ hS₁ (lt_of_le_of_lt (Nat.zero_le _) i'.2)

/-- For every `i : Fin k`, at least `i + 1` elements of `S` lie in `Ω¹_{m_i}`
(`lem: the other foot`). -/
theorem the_other_foot {d k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d))
    {S₁ : Finset (Fin d)} (hS₁ : S₁.card = k) (i : Fin k) :
    i.1 + 1 ≤ (firstStepSet σ₁ σ₂ hS₁ ∩ diagTopIdx σ₁ (firstStepM σ₁ hS₁ i)).card := by
  suffices hmain : ∀ q : ℕ, ∀ i : Fin k, k - 1 - i.1 = q →
      i.1 + 1 ≤ (firstStepSet σ₁ σ₂ hS₁ ∩ diagTopIdx σ₁ (firstStepM σ₁ hS₁ i)).card
    from hmain (k - 1 - i.1) i rfl
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro i hq
    have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.2
    by_cases hq0 : q = 0
    · have hsub : firstStepSet σ₁ σ₂ hS₁ ⊆ diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) := by
        intro x hx
        rw [firstStepSet_def] at hx
        rcases Finset.mem_image.mp hx with ⟨i', _, rfl⟩
        exact diagTopIdx_mono σ₁
          ((strictMono_firstStepM σ₁ hS₁).monotone (Fin.le_def.mpr (by omega)))
          (firstStepGamma_spec σ₁ σ₂ hS₁ i').2
      rw [Finset.inter_eq_left.mpr hsub, card_firstStepSet σ₁ σ₂ hS₁]; omega
    · have hih : ∀ j : Fin k, i < j →
          j.1 + 1 ≤ (firstStepSet σ₁ σ₂ hS₁ ∩ diagTopIdx σ₁ (firstStepM σ₁ hS₁ j)).card :=
        fun j hij ↦ ih (k - 1 - j.1) (by have : i.1 < j.1 := hij; omega) j rfl
      let T : Finset (Fin k) := Finset.univ.filter fun i' : Fin k ↦ i < firstStepGamma σ₁ σ₂ hS₁ i'
      have hT_ne : T.Nonempty := by
        let i'₀ : Fin k := ⟨0, hk_pos⟩
        refine ⟨i'₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hγ0 : (firstStepGamma σ₁ σ₂ hS₁ i'₀).1 = k - 1 := by simp [firstStepGamma, i'₀]
        exact Fin.lt_def.mpr (by omega)
      let C : Finset (Fin d) := Tᶜ.image (firstStepY σ₁ σ₂ hS₁)
      have hC_sub : C ⊆ firstStepSet σ₁ σ₂ hS₁ ∩ diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i', hi', rfl⟩
        have hγle : firstStepGamma σ₁ σ₂ hS₁ i' ≤ i := le_of_not_gt (by simpa [T] using hi')
        exact Finset.mem_inter.mpr
          ⟨by rw [firstStepSet_def]; exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩,
            diagTopIdx_mono σ₁ ((strictMono_firstStepM σ₁ hS₁).monotone hγle)
              (firstStepGamma_spec σ₁ σ₂ hS₁ i').2⟩
      have hC_card : C.card + T.card = k := by
        rw [Finset.card_image_of_injective _ (injective_firstStepY σ₁ σ₂ hS₁),
          Finset.card_compl_add_card, Fintype.card_fin]
      have hT_sub_S : ∀ i' ∈ T,
          diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩ diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i') ⊆
            firstStepSet σ₁ σ₂ hS₁ := by
        intro i' hi'
        have hlt_γ : i < firstStepGamma σ₁ σ₂ hS₁ i' := (Finset.mem_filter.mp hi').2
        have hγ_card := hih (firstStepGamma σ₁ σ₂ hS₁ i') hlt_γ
        have hr_card := card_firstStepSet_inter_diagTopIdx_firstStepR σ₁ σ₂ hS₁ i'
        let Sγ := firstStepSet σ₁ σ₂ hS₁ ∩
          diagTopIdx σ₁ (firstStepM σ₁ hS₁ (firstStepGamma σ₁ σ₂ hS₁ i'))
        let Sr := firstStepSet σ₁ σ₂ hS₁ ∩ diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i')
        have hunion_le : (Sγ ∪ Sr).card ≤ k :=
          le_trans (Finset.card_le_card
            (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left))
            (le_of_eq (card_firstStepSet σ₁ σ₂ hS₁))
        have hie := Finset.card_union_add_card_inter Sγ Sr
        have hγ_eq := (firstStepGamma_spec σ₁ σ₂ hS₁ i').1
        have heq_set :
            Sγ ∩ Sr =
              diagTopIdx σ₁ (firstStepM σ₁ hS₁ (firstStepGamma σ₁ σ₂ hS₁ i')) ∩
                diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i') :=
          Finset.eq_of_subset_of_card_le
            (Finset.inter_subset_inter Finset.inter_subset_right Finset.inter_subset_right)
            (by dsimp only [Sγ, Sr] at hie hunion_le ⊢; omega)
        intro x hx
        have hx' : x ∈ diagTopIdx σ₁ (firstStepM σ₁ hS₁ (firstStepGamma σ₁ σ₂ hS₁ i')) ∩
            diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ i') :=
          Finset.inter_subset_inter
            (diagTopIdx_mono σ₁ ((strictMono_firstStepM σ₁ hS₁).monotone (le_of_lt hlt_γ)))
            (Finset.Subset.refl _) hx
        rw [← heq_set] at hx'
        exact (Finset.mem_inter.mp (Finset.mem_inter.mp hx').1).1
      let tMax : Fin k := T.max' hT_ne
      let A : Finset (Fin d) :=
        diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ∩ diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ tMax)
      let B : Finset (Fin d) := T.image (firstStepY σ₁ σ₂ hS₁)
      let U : Finset (Fin d) := firstStepSet σ₁ σ₂ hS₁ ∩ diagTopIdx σ₂ (firstStepR σ₁ σ₂ hS₁ tMax)
      have hA_sub_U : A ⊆ U := fun x hx ↦
        Finset.mem_inter.mpr ⟨hT_sub_S tMax (T.max'_mem hT_ne) hx, (Finset.mem_inter.mp hx).2⟩
      have hB_sub_U : B ⊆ U := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i', hi', rfl⟩
        have hrle : firstStepR σ₁ σ₂ hS₁ i' ≤ firstStepR σ₁ σ₂ hS₁ tMax :=
          (strictMono_firstStepR σ₁ σ₂ hS₁).monotone (T.le_max' i' hi')
        have hpos := firstStepR_pos σ₁ σ₂ hS₁ i'
        exact Finset.mem_inter.mpr
          ⟨by rw [firstStepSet_def]; exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩,
            (mem_diagTopIdx_iff_diagRank_lt σ₂ _ _).mpr (by rw [diagRank_firstStepY]; omega)⟩
      have hAuB_card : (A ∪ B).card ≤ tMax.1 + 1 := by
        rw [← card_firstStepSet_inter_diagTopIdx_firstStepR σ₁ σ₂ hS₁ tMax]
        exact Finset.card_le_card (Finset.union_subset hA_sub_U hB_sub_U)
      have hB_card : B.card = T.card :=
        Finset.card_image_of_injective _ (injective_firstStepY σ₁ σ₂ hS₁)
      have hie_AB := Finset.card_union_add_card_inter A B
      have hA_spec : (i.1 + 1) + (tMax.1 + 1) ≤ k + A.card :=
        firstStepR_spec σ₁ σ₂ hS₁ tMax i
      have hAnB_sub : A ∩ B ⊆ firstStepSet σ₁ σ₂ hS₁ ∩ diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) :=
        fun x hx ↦ Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (hB_sub_U (Finset.mem_inter.mp hx).2)).1,
            (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1⟩
      have hdisj : Disjoint (A ∩ B) C := Finset.disjoint_left.mpr fun x hxAB hxC ↦ by
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hxAB).2 with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_image.mp hxC with ⟨j₂, hj₂, hyeq⟩
        exact (Finset.mem_compl.mp hj₂) (injective_firstStepY σ₁ σ₂ hS₁ hyeq ▸ hj₁)
      have htot_le :
          (A ∩ B).card + C.card ≤
            (firstStepSet σ₁ σ₂ hS₁ ∩ diagTopIdx σ₁ (firstStepM σ₁ hS₁ i)).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hAnB_sub hC_sub)
      omega

/-- The objective value at `(S, S)` is at least that at `(S₁, S)` (`lem: final lemma`). -/
theorem final_lemma {d k : ℕ} {μ₁ μ₂ : Fin d → ℝ} {σ₁ σ₂ : Equiv.Perm (Fin d)}
    (h₁ : Antitone (μ₁ ∘ σ₁)) {S₁ : Finset (Fin d)} (hS₁ : S₁.card = k) :
    combObjective μ₁ μ₂ S₁ (firstStepSet σ₁ σ₂ hS₁) ≤
      combObjective μ₁ μ₂ (firstStepSet σ₁ σ₂ hS₁) (firstStepSet σ₁ σ₂ hS₁) := by
  let S := firstStepSet σ₁ σ₂ hS₁
  have hS : S.card = k := card_firstStepSet σ₁ σ₂ hS₁
  rw [combObjective_apply, combObjective_apply]
  refine add_le_add ?_ le_rfl
  rw [← sum_orderedElem σ₁ hS₁ μ₁, ← sum_orderedElem σ₁ hS μ₁]
  refine Finset.sum_le_sum fun i _ ↦ le_of_diagRank_le h₁ ?_
  have hfoot : i.1 + 1 ≤ (S ∩ diagTopIdx σ₁ (firstStepM σ₁ hS₁ i)).card :=
    the_other_foot σ₁ σ₂ hS₁ i
  by_contra hgt
  have hge : firstStepM σ₁ hS₁ i ≤ diagRank σ₁ (orderedElem σ₁ hS i) := by
    rw [firstStepM_apply]; omega
  have hsub :
      S ∩ diagTopIdx σ₁ (firstStepM σ₁ hS₁ i) ⊆
        (Finset.univ.filter fun j : Fin k ↦ (j : ℕ) < i.1).image (orderedElem σ₁ hS) := by
    intro x hx
    rw [Finset.mem_inter, mem_diagTopIdx_iff_diagRank_lt] at hx
    have hximg : x ∈ Finset.univ.image (orderedElem σ₁ hS) := by
      rw [image_orderedElem σ₁ hS]; exact hx.1
    rcases Finset.mem_image.mp hximg with ⟨j, _, rfl⟩
    have hji : j < i := (diagRank_orderedElem_strictMono σ₁ hS).lt_iff_lt.mp
      (lt_of_lt_of_le hx.2 hge)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, rfl⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (orderedElem_injective σ₁ hS),
    card_filter_lt_fin (le_of_lt i.2)] at hle
  omega

/-- Combined combinatorial tightness (`sec: appendix`): every feasible pair `(S₁, S₂)` is
dominated in objective value by a symmetric feasible pair `(S, S)`. -/
theorem exists_symmetric_ge_combObjective {d k : ℕ} {μ₁ μ₂ : Fin d → ℝ}
    {σ₁ σ₂ : Equiv.Perm (Fin d)} (h₁ : Antitone (μ₁ ∘ σ₁)) (h₂ : Antitone (μ₂ ∘ σ₂))
    {S₁ S₂ : Finset (Fin d)} (hfeas : IsFeasiblePair σ₁ σ₂ k S₁ S₂) :
    ∃ S : Finset (Fin d), S.card = k ∧ IsFeasiblePair σ₁ σ₂ k S S ∧
      combObjective μ₁ μ₂ S₁ S₂ ≤ combObjective μ₁ μ₂ S S := by
  have hS₁ : S₁.card = k := (isFeasiblePair_iff.mp hfeas).1
  exact ⟨firstStepSet σ₁ σ₂ hS₁, card_firstStepSet σ₁ σ₂ hS₁,
    every_sym_pair_is_feasible σ₁ σ₂ (card_firstStepSet σ₁ σ₂ hS₁),
    (optimal_S h₂ hfeas).trans (final_lemma h₁ hS₁)⟩

/-- For a symmetric pair `(S, S)`, `combObjective` equals the sum of `μ₁ + μ₂` over `S`
(`eq: observation about symmetric set pair`). -/
theorem combObjective_sym_eq_sum {d : ℕ} (μ₁ μ₂ : Fin d → ℝ) (S : Finset (Fin d)) :
    combObjective μ₁ μ₂ S S = ∑ i ∈ S, (μ₁ i + μ₂ i) := by
  rw [combObjective_apply, Finset.sum_add_distrib]

/-- The combinatorial objective of every feasible pair is bounded above by `s_k(D₁ + D₂)`. -/
theorem combObjective_le_opKyFanSum_diag_add {d k : ℕ} {μ₁ μ₂ : Fin d → ℝ}
    {σ₁ σ₂ : Equiv.Perm (Fin d)} (h₁ : Antitone (μ₁ ∘ σ₁)) (h₂ : Antitone (μ₂ ∘ σ₂))
    {S₁ S₂ : Finset (Fin d)} (hfeas : IsFeasiblePair σ₁ σ₂ k S₁ S₂) :
    combObjective μ₁ μ₂ S₁ S₂ ≤
      opKyFanSum k
        ((Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₁).add
          (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₂)) := by
  obtain ⟨S, hScard, _, hle⟩ := exists_symmetric_ge_combObjective h₁ h₂ hfeas
  rw [opKyFanSum_diagonal_add]
  exact hle.trans (by rw [combObjective_sym_eq_sum]; exact sum_le_kyFanSum _ hScard)

/-- For `k ≤ d`, there exists a symmetric feasible pair `(S, S)` achieving `s_k(D₁ + D₂)`. -/
private theorem exists_feasiblePair_combObjective_eq_opKyFanSum_diag_add {d k : ℕ} (hk : k ≤ d)
    (μ₁ μ₂ : Fin d → ℝ) (σ₁ σ₂ : Equiv.Perm (Fin d)) :
    ∃ S : Finset (Fin d), S.card = k ∧ IsFeasiblePair σ₁ σ₂ k S S ∧
      combObjective μ₁ μ₂ S S =
        opKyFanSum k
          ((Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₁).add
            (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₂)) := by
  obtain ⟨S, hScard, hsum⟩ := exists_card_eq_sum_eq_kyFanSum hk (fun i ↦ μ₁ i + μ₂ i)
  refine ⟨S, hScard, every_sym_pair_is_feasible σ₁ σ₂ hScard, ?_⟩
  rw [combObjective_sym_eq_sum, hsum, opKyFanSum_diagonal_add]

/-- Combinatorial tightness for diagonal operators: the supremum of `combObjective` over all
feasible pairs equals `s_k(D₁ + D₂)` (`eq: obj comb`,
`eq: observation about symmetric set pair`). -/
theorem comb_tightness_for_diagonal_operators {d k : ℕ} (hk : k ≤ d) {μ₁ μ₂ : Fin d → ℝ}
    {σ₁ σ₂ : Equiv.Perm (Fin d)} (h₁ : Antitone (μ₁ ∘ σ₁)) (h₂ : Antitone (μ₂ ∘ σ₂)) :
    sSup {v : ℝ | ∃ S₁ S₂ : Finset (Fin d),
        IsFeasiblePair σ₁ σ₂ k S₁ S₂ ∧ combObjective μ₁ μ₂ S₁ S₂ = v} =
      opKyFanSum k
        ((Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₁).add
          (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₂)) := by
  obtain ⟨S, _, hfeas, heq⟩ :=
    exists_feasiblePair_combObjective_eq_opKyFanSum_diag_add hk μ₁ μ₂ σ₁ σ₂
  apply IsGreatest.csSup_eq
  refine ⟨⟨S, S, hfeas, heq⟩, ?_⟩
  rintro v ⟨S₁, S₂, hS, rfl⟩
  exact combObjective_le_opKyFanSum_diag_add h₁ h₂ hS

end SecondStep

/-! ### 5. Correspondence Between `{0, 1}` LP Points and Combinatorial Feasible Pairs -/

section DiagonalLPBridge

/-- Map a pair of subsets `(S₁, S₂)` to the relabeled `{0, 1}` LP vector
`(1_{S₁} ∘ σ₁) ⊕ (1_{S₂} ∘ σ₂) ∈ ℝ^{Fin d ⊕ Fin d}`. -/
def pairToLPVec {d : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) (S₁ S₂ : Finset (Fin d)) :
    Fin d ⊕ Fin d → ℝ :=
  Sum.elim (fun t ↦ if σ₁ t ∈ S₁ then 1 else 0) (fun t ↦ if σ₂ t ∈ S₂ then 1 else 0)

/-- Definitional unfolding of `pairToLPVec`. -/
theorem pairToLPVec_def {d : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) (S₁ S₂ : Finset (Fin d)) :
    pairToLPVec σ₁ σ₂ S₁ S₂ =
      Sum.elim (fun t ↦ if σ₁ t ∈ S₁ then 1 else 0) (fun t ↦ if σ₂ t ∈ S₂ then 1 else 0) := by
  rfl

/-- Left-block evaluation of `pairToLPVec`. -/
@[simp]
theorem pairToLPVec_inl {d : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) (S₁ S₂ : Finset (Fin d))
    (t : Fin d) :
    pairToLPVec σ₁ σ₂ S₁ S₂ (Sum.inl t) = if σ₁ t ∈ S₁ then 1 else 0 := by
  rfl

/-- Right-block evaluation of `pairToLPVec`. -/
@[simp]
theorem pairToLPVec_inr {d : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) (S₁ S₂ : Finset (Fin d))
    (t : Fin d) :
    pairToLPVec σ₁ σ₂ S₁ S₂ (Sum.inr t) = if σ₂ t ∈ S₂ then 1 else 0 := by
  rfl

/-- Every coordinate of `pairToLPVec σ₁ σ₂ S₁ S₂` lies in `{0, 1}`. -/
theorem pairToLPVec_zero_or_one {d : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin d)) (S₁ S₂ : Finset (Fin d))
    (z : Fin d ⊕ Fin d) :
    pairToLPVec σ₁ σ₂ S₁ S₂ z = 0 ∨ pairToLPVec σ₁ σ₂ S₁ S₂ z = 1 := by
  cases z with
  | inl t => by_cases h : σ₁ t ∈ S₁ <;> simp [h]
  | inr t => by_cases h : σ₂ t ∈ S₂ <;> simp [h]

private theorem sum_indicator_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (S : Finset (Fin d)) :
    (∑ t : Fin d, if σ t ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
  rw [Equiv.sum_comp σ (fun i : Fin d ↦ if i ∈ S then (1 : ℝ) else 0)]; simp

private theorem sum_prefixInd_mul_indicator_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d))
    (S : Finset (Fin d)) (ℓ : ℕ) :
    (∑ t : Fin d, prefixInd ℓ t * (if σ t ∈ S then (1 : ℝ) else 0)) =
      ((S ∩ diagTopIdx σ ℓ).card : ℝ) := by
  have h1 :
      (∑ t : Fin d, prefixInd ℓ t * (if σ t ∈ S then (1 : ℝ) else 0)) =
        ∑ t : Fin d, if σ t ∈ S ∩ diagTopIdx σ ℓ then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun t _ ↦ by
      simp only [prefixInd_apply, Finset.mem_inter, mem_diagTopIdx_iff, Equiv.symm_apply_apply]
      by_cases h1 : (t : ℕ) < ℓ <;> by_cases h2 : σ t ∈ S <;> simp [h1, h2]
  rw [h1, sum_indicator_comp_perm]

/-- A relabeled `{0, 1}` vector `pairToLPVec σ₁ σ₂ S₁ S₂` belongs to the diagonal alignment
polyhedron if and only if `(S₁, S₂)` is a combinatorial feasible pair. -/
theorem mem_alignedPolyhedron_pairToLPVec_iff {d k : ℕ} {μ₁ μ₂ : Fin d → ℝ}
    {σ₁ σ₂ : Equiv.Perm (Fin d)} (h₁ : Antitone (μ₁ ∘ σ₁)) (h₂ : Antitone (μ₂ ∘ σ₂))
    {S₁ S₂ : Finset (Fin d)} :
    pairToLPVec σ₁ σ₂ S₁ S₂ ∈
      alignedPolyhedron (diagSpectralFlag μ₁ σ₁ h₁) (diagSpectralFlag μ₂ σ₂ h₂) k ↔
        IsFeasiblePair σ₁ σ₂ k S₁ S₂ := by
  rw [mem_alignedPolyhedron_iff, mem_basicPolyhedron_iff, isFeasiblePair_iff]
  simp only [pairToLPVec_inl, pairToLPVec_inr, sum_indicator_comp_perm,
    sum_prefixInd_mul_indicator_comp_perm, explicit_form_for_alignment_terms]
  have hbox : ∀ z : Fin d ⊕ Fin d,
      0 ≤ pairToLPVec σ₁ σ₂ S₁ S₂ z ∧ pairToLPVec σ₁ σ₂ S₁ S₂ z ≤ 1 := fun z ↦ by
    rcases pairToLPVec_zero_or_one σ₁ σ₂ S₁ S₂ z with h | h <;> rw [h] <;> norm_num
  constructor
  · rintro ⟨⟨_, hcard₁, hcard₂⟩, hcons⟩
    refine ⟨Nat.cast_injective hcard₁, Nat.cast_injective hcard₂,
      fun ℓ₁ ℓ₂ h1 h1d h2 h2d ↦ ?_⟩
    exact_mod_cast hcons ℓ₁ ℓ₂ h1 h1d h2 h2d
  · rintro ⟨hcard₁, hcard₂, hcons⟩
    refine ⟨⟨hbox, by exact_mod_cast hcard₁, by exact_mod_cast hcard₂⟩,
      fun ℓ₁ ℓ₂ h1 h1d h2 h2d ↦ ?_⟩
    exact_mod_cast hcons ℓ₁ ℓ₂ h1 h1d h2 h2d

/-- On relabeled `{0, 1}` vectors, `lpObjective` coincides with `combObjective`. -/
theorem lpObjective_pairToLPVec {d : ℕ} {μ₁ μ₂ : Fin d → ℝ}
    {σ₁ σ₂ : Equiv.Perm (Fin d)} (h₁ : Antitone (μ₁ ∘ σ₁)) (h₂ : Antitone (μ₂ ∘ σ₂))
    (S₁ S₂ : Finset (Fin d)) :
    lpObjective (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₁)
      (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₂) (pairToLPVec σ₁ σ₂ S₁ S₂) =
      combObjective μ₁ μ₂ S₁ S₂ := by
  rw [lpObjective_apply, combObjective_apply,
    sortedEigenvalues_diagonal_of_antitone h₁, sortedEigenvalues_diagonal_of_antitone h₂]
  simp only [pairToLPVec_inl, pairToLPVec_inr, Function.comp_apply]
  have hsum : ∀ (μ : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) (S : Finset (Fin d)),
      (∑ t : Fin d, μ (σ t) * (if σ t ∈ S then (1 : ℝ) else 0)) = ∑ i ∈ S, μ i := fun μ σ S ↦ by
    rw [Equiv.sum_comp σ (fun i : Fin d ↦ μ i * (if i ∈ S then (1 : ℝ) else 0))]; simp [mul_ite]
  rw [hsum μ₁ σ₁ S₁, hsum μ₂ σ₂ S₂]

/-- Every `{0, 1}`-valued feasible point of the diagonal alignment polyhedron has LP objective at
most `s_k(D₁ + D₂)`. -/
theorem lpObjective_le_opKyFanSum_diag_add_of_zeroOne {d k : ℕ} {μ₁ μ₂ : Fin d → ℝ}
    {σ₁ σ₂ : Equiv.Perm (Fin d)} (h₁ : Antitone (μ₁ ∘ σ₁)) (h₂ : Antitone (μ₂ ∘ σ₂))
    {x : Fin d ⊕ Fin d → ℝ}
    (hx : x ∈ alignedPolyhedron (diagSpectralFlag μ₁ σ₁ h₁) (diagSpectralFlag μ₂ σ₂ h₂) k)
    (h01 : ∀ z, x z = 0 ∨ x z = 1) :
    lpObjective (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₁)
      (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₂) x ≤
      opKyFanSum k
        ((Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₁).add
          (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₂)) := by
  classical
  let S₁ : Finset (Fin d) :=
    (Finset.univ.filter fun t : Fin d ↦ x (Sum.inl t) = 1).image σ₁
  let S₂ : Finset (Fin d) :=
    (Finset.univ.filter fun t : Fin d ↦ x (Sum.inr t) = 1).image σ₂
  have hxeq : x = pairToLPVec σ₁ σ₂ S₁ S₂ := by
    ext z
    cases z with
    | inl t =>
      simp only [pairToLPVec_inl, S₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases h01 (Sum.inl t) with h0 | h1
      · simp [h0]
      · simp [h1]
    | inr t =>
      simp only [pairToLPVec_inr, S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases h01 (Sum.inr t) with h0 | h1
      · simp [h0]
      · simp [h1]
  rw [hxeq] at hx ⊢
  rw [lpObjective_pairToLPVec h₁ h₂]
  exact combObjective_le_opKyFanSum_diag_add h₁ h₂
    ((mem_alignedPolyhedron_pairToLPVec_iff h₁ h₂).mp hx)

/-- The image of `alignedPolyhedron V₁ V₂ k` under `lpObjective` is bounded above. -/
private theorem bddAbove_lpObjective_alignedPolyhedron {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) :
    BddAbove (lpObjective hA₁ hA₂ '' alignedPolyhedron V₁ V₂ k) := by
  refine ⟨(∑ i : Fin d, |sortedEigenvalues hA₁ i|) +
    (∑ j : Fin d, |sortedEigenvalues hA₂ j|), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hbox := (mem_basicPolyhedron_iff.mp (mem_alignedPolyhedron_iff.mp hx).1).1
  rw [lpObjective_apply]
  have hterm : ∀ (a u : ℝ), 0 ≤ u → u ≤ 1 → a * u ≤ |a| := fun a u h0 h1 ↦
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self a) h0)
      (by simpa using mul_le_mul_of_nonneg_left h1 (abs_nonneg a))
  exact add_le_add
    (Finset.sum_le_sum fun i _ ↦ hterm _ _ (hbox (Sum.inl i)).1 (hbox (Sum.inl i)).2)
    (Finset.sum_le_sum fun j _ ↦ hterm _ _ (hbox (Sum.inr j)).1 (hbox (Sum.inr j)).2)

/-- For `k ≤ d`, the diagonal Ky Fan sum `s_k(D₁ + D₂)` is a lower bound for `lpBound`. -/
theorem opKyFanSum_diag_add_le_lpBound {d k : ℕ} (hk : k ≤ d) {μ₁ μ₂ : Fin d → ℝ}
    {σ₁ σ₂ : Equiv.Perm (Fin d)} (h₁ : Antitone (μ₁ ∘ σ₁)) (h₂ : Antitone (μ₂ ∘ σ₂)) :
    opKyFanSum k
      ((Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₁).add
        (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₂)) ≤
      lpBound (diagSpectralFlag μ₁ σ₁ h₁) (diagSpectralFlag μ₂ σ₂ h₂) k := by
  obtain ⟨S, _, hfeas, heq⟩ :=
    exists_feasiblePair_combObjective_eq_opKyFanSum_diag_add hk μ₁ μ₂ σ₁ σ₂
  rw [lpBound_def, ← heq, ← lpObjective_pairToLPVec h₁ h₂ S S]
  exact le_csSup (bddAbove_lpObjective_alignedPolyhedron _ _)
    ⟨pairToLPVec σ₁ σ₂ S S, (mem_alignedPolyhedron_pairToLPVec_iff h₁ h₂).mpr hfeas, rfl⟩

/-- Sublevel sets of the linear objective `lpObjective hA₁ hA₂` are convex. -/
private theorem convex_sublevel_lpObjective {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (c : ℝ) :
    Convex ℝ {x : Fin d ⊕ Fin d → ℝ | lpObjective hA₁ hA₂ x ≤ c} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, lpObjective_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    at hx hy ⊢
  have hlin :
      (∑ i : Fin d, sortedEigenvalues hA₁ i * (a * x (Sum.inl i) + b * y (Sum.inl i))) +
        (∑ j : Fin d, sortedEigenvalues hA₂ j * (a * x (Sum.inr j) + b * y (Sum.inr j))) =
        a * ((∑ i : Fin d, sortedEigenvalues hA₁ i * x (Sum.inl i)) +
          (∑ j : Fin d, sortedEigenvalues hA₂ j * x (Sum.inr j))) +
        b * ((∑ i : Fin d, sortedEigenvalues hA₁ i * y (Sum.inl i)) +
          (∑ j : Fin d, sortedEigenvalues hA₂ j * y (Sum.inr j))) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ a, mul_comm _ b, mul_assoc,
      ← Finset.mul_sum]
    ring
  rw [hlin]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul, hab, one_mul])

/-- Any linear upper bound on `lpObjective` over a set `S` extends to `convexHull ℝ S`. -/
private theorem lpObjective_le_of_mem_convexHull {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    {S : Set (Fin d ⊕ Fin d → ℝ)} {c : ℝ}
    (hS : ∀ x ∈ S, lpObjective hA₁ hA₂ x ≤ c) {y : Fin d ⊕ Fin d → ℝ}
    (hy : y ∈ convexHull ℝ S) :
    lpObjective hA₁ hA₂ y ≤ c :=
  convexHull_min (fun x hx ↦ hS x hx) (convex_sublevel_lpObjective hA₁ hA₂ c) hy

/-- Convex-hull bridge for diagonal tightness: whenever the diagonal alignment polyhedron lies in
the convex hull of its `{0, 1}`-valued points, its LP optimum equals `s_k(D₁ + D₂)`. -/
theorem lpBound_diag_eq_of_subset_convexHull_zeroOne {d k : ℕ} (hk : k ≤ d)
    {μ₁ μ₂ : Fin d → ℝ} {σ₁ σ₂ : Equiv.Perm (Fin d)}
    (h₁ : Antitone (μ₁ ∘ σ₁)) (h₂ : Antitone (μ₂ ∘ σ₂))
    (hhull :
      alignedPolyhedron (diagSpectralFlag μ₁ σ₁ h₁) (diagSpectralFlag μ₂ σ₂ h₂) k ⊆
        convexHull ℝ
          {x ∈ alignedPolyhedron (diagSpectralFlag μ₁ σ₁ h₁) (diagSpectralFlag μ₂ σ₂ h₂) k |
            ∀ z, x z = 0 ∨ x z = 1}) :
    lpBound (diagSpectralFlag μ₁ σ₁ h₁) (diagSpectralFlag μ₂ σ₂ h₂) k =
      opKyFanSum k
        ((Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₁).add
          (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₂)) := by
  refine le_antisymm ?_ (opKyFanSum_diag_add_le_lpBound hk h₁ h₂)
  obtain ⟨S, _, hfeas, _⟩ :=
    exists_feasiblePair_combObjective_eq_opKyFanSum_diag_add hk μ₁ μ₂ σ₁ σ₂
  have hne :
      (lpObjective (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₁)
          (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) μ₂) ''
        alignedPolyhedron (diagSpectralFlag μ₁ σ₁ h₁) (diagSpectralFlag μ₂ σ₂ h₂) k).Nonempty :=
    ⟨_, pairToLPVec σ₁ σ₂ S S, (mem_alignedPolyhedron_pairToLPVec_iff h₁ h₂).mpr hfeas, rfl⟩
  rw [lpBound_def]
  refine csSup_le hne ?_
  rintro _ ⟨y, hy, rfl⟩
  exact lpObjective_le_of_mem_convexHull _ _
    (fun x hx ↦ lpObjective_le_opKyFanSum_diag_add_of_zeroOne h₁ h₂
      (Set.mem_sep_iff.mp hx).1 (Set.mem_sep_iff.mp hx).2)
    (hhull hy)

end DiagonalLPBridge

end Papers.arxiv_2410_18254
