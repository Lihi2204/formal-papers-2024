module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia yaning, Shengyong Pan, "The Smith
   normal form of the Q-walk matrix of the Dynkin graph $A_n$", arXiv:2411.17737,
   https://arxiv.org/abs/2411.17737. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17737.Prelims
public import Papers.arxiv_2411_17737.TrigProducts

/-!
# Section 3.1: Smith Normal Form of `W_Q(A_n)` for Even `n`

Formalization of Section 3.1 (`\label{main}`, subsection 3.1) of Yaning Jia and Shengyong Pan,
*The Smith normal form of the $Q$-walk matrix of the Dynkin graph $A_n$* (`arXiv:2411.17737`),
covering even order `n = 2 * r`:

- **Proposition 3.1 (`prop_3_1_eigenvector`)**: for `1 ≤ r` and `k : Fin r`, `vEven r k` is an
  eigenvector of `(B₁ + overline{D(A_{2r})})ᵀ` with eigenvalue `λ_k = 2 - 2 cos α_k`, where
  `α_k = ((2k + 1) / (2r)) π`.
- **Lemma 3.2 (`lem_3_2_prod_dotProduct`, `lem_3_2_rank_walkMatrix`)**:
  `∏_{k=0}^{r-1} e_rᵀ v_k = (-1)^(r / 2) * 2^(r - 1)` and
  `rank W(B₁ + overline{D(A_{2r})}) = r`.
- **Corollary 3.3 (`cor_3_3_rank_qWalkMatrix_even`)**: for even `n = 2 * r`,
  `rank W_Q(A_{2r}) = ⌈2r / 2⌉ = r`.
- **Proposition 3.5 (`prop_3_5_det_walkMatrix_even`, `leadingQWalkMatrix_even_det`)**: for even
  `n = 2 * r` (`1 ≤ r`), `det W(B₁ + overline{D(A_{2r})}) = 2^(r - 1)` and
  `det overline{W_Q(A_{2r})} = 2^(r - 1)`.
- **Corollary 3.6 (`cor_3_6_snf_even`)**: for even `n = 2 * r` (`1 ≤ r`), `W_Q(A_{2r})` is
  unimodularly equivalent over `ℤ` to `diag(1, 2, ..., 2, 0, ..., 0)` with `r` nonzero entries.
-/

@[expose] public section

namespace Papers.arxiv_2411_17737

open SimpleGraph Matrix

/-! ### 1. Eigenvalues and Eigenvectors of `(B₁ + overline{D(A_{2r})})ᵀ` (Proposition 3.1) -/

section EigenEven

/-- Angle `α_k = ((2k + 1) / (2r)) π` for 0-indexed `k : Fin r` (corresponding to `1 ≤ k' ≤ r`). -/
noncomputable def alphaEven (r : ℕ) (k : Fin r) : ℝ :=
  ((2 * (k : ℕ) + 1 : ℝ) / (2 * (r : ℝ))) * Real.pi

/-- Definitional expansion of `alphaEven`. -/
theorem alphaEven_def (r : ℕ) (k : Fin r) :
    alphaEven r k = ((2 * (k : ℕ) + 1 : ℝ) / (2 * (r : ℝ))) * Real.pi := rfl

/-- Eigenvalue `λ_k = 2 - 2 cos α_k` of `(B₁ + overline{D(A_{2r})})ᵀ`. -/
noncomputable def lambdaEven (r : ℕ) (k : Fin r) : ℝ :=
  2 - 2 * Real.cos (alphaEven r k)

/-- Definitional expansion of `lambdaEven`. -/
theorem lambdaEven_def (r : ℕ) (k : Fin r) :
    lambdaEven r k = 2 - 2 * Real.cos (alphaEven r k) := rfl

/-- Partial cosine sum `1 + ∑_{i=1}^m 2 cos(i α)`. -/
noncomputable def cosSumEven (m : ℕ) (α : ℝ) : ℝ :=
  1 + ∑ i ∈ Finset.Icc 1 m, 2 * Real.cos ((i : ℝ) * α)

/-- Definitional expansion of `cosSumEven`. -/
theorem cosSumEven_def (m : ℕ) (α : ℝ) :
    cosSumEven m α = 1 + ∑ i ∈ Finset.Icc 1 m, 2 * Real.cos ((i : ℝ) * α) := rfl

@[simp]
theorem cosSumEven_zero (α : ℝ) : cosSumEven 0 α = 1 := by
  simp [cosSumEven_def]

@[simp]
theorem cosSumEven_succ (m : ℕ) (α : ℝ) :
    cosSumEven (m + 1) α = cosSumEven m α + 2 * Real.cos (((m + 1 : ℕ) : ℝ) * α) := by
  rw [cosSumEven_def, cosSumEven_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
  ring

/-- Eigenvector `v_k` of `(B₁ + overline{D(A_{2r})})ᵀ` for `k : Fin r` (Proposition 3.1). -/
noncomputable def vEven (r : ℕ) (k : Fin r) (j : Fin r) : ℝ :=
  (-1 : ℝ) ^ (r - 1 - (j : ℕ)) * cosSumEven (r - 1 - (j : ℕ)) (alphaEven r k)

/-- Definitional expansion of `vEven`. -/
theorem vEven_def (r : ℕ) (k : Fin r) (j : Fin r) :
    vEven r k j =
      (-1 : ℝ) ^ (r - 1 - (j : ℕ)) * cosSumEven (r - 1 - (j : ℕ)) (alphaEven r k) := rfl

private lemma two_sub_two_cos_mul_cosSumEven (m : ℕ) (α : ℝ) :
    (2 - 2 * Real.cos α) * cosSumEven m α =
      2 * Real.cos ((m : ℝ) * α) - 2 * Real.cos (((m + 1 : ℕ) : ℝ) * α) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [cosSumEven_succ, mul_add, ih]
    have hprod : 2 * Real.cos α * Real.cos (((m + 1 : ℕ) : ℝ) * α) =
        Real.cos (α - ((m + 1 : ℕ) : ℝ) * α) + Real.cos (α + ((m + 1 : ℕ) : ℝ) * α) :=
      Real.two_mul_cos_mul_cos α (((m + 1 : ℕ) : ℝ) * α)
    have h1 : α + ((m + 1 : ℕ) : ℝ) * α = (((m + 2 : ℕ) : ℝ) * α) := by
      push_cast
      ring
    have h2 : α - ((m + 1 : ℕ) : ℝ) * α = -((m : ℝ) * α) := by
      push_cast
      ring
    rw [h2, h1, Real.cos_neg] at hprod
    linarith

private lemma alphaEven_pos {r : ℕ} (hr : 1 ≤ r) (k : Fin r) : 0 < alphaEven r k := by
  rw [alphaEven_def]
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  positivity

private lemma alphaEven_lt_pi {r : ℕ} (hr : 1 ≤ r) (k : Fin r) : alphaEven r k < Real.pi := by
  rw [alphaEven_def]
  have hrpos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  have hk : (2 * (k : ℕ) + 1 : ℝ) < 2 * (r : ℝ) := by
    exact_mod_cast (show 2 * (k : ℕ) + 1 < 2 * r by omega)
  have hdiv : (2 * (k : ℕ) + 1 : ℝ) / (2 * (r : ℝ)) < 1 := (div_lt_one hrpos).mpr hk
  nlinarith [Real.pi_pos]

private lemma sin_alphaEven_ne_zero {r : ℕ} (hr : 1 ≤ r) (k : Fin r) :
    Real.sin (alphaEven r k) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (alphaEven_pos hr k) (alphaEven_lt_pi hr k)).ne'

private lemma r_mul_alphaEven {r : ℕ} (hr : 1 ≤ r) (k : Fin r) :
    (r : ℝ) * alphaEven r k = (k : ℝ) * Real.pi + Real.pi / 2 := by
  rw [alphaEven_def]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hr0]

private lemma cos_r_mul_alphaEven {r : ℕ} (hr : 1 ≤ r) (k : Fin r) :
    Real.cos ((r : ℝ) * alphaEven r k) = 0 := by
  rw [r_mul_alphaEven hr k, Real.cos_add_pi_div_two]
  simp [Real.sin_nat_mul_pi]

private lemma sin_r_mul_alphaEven {r : ℕ} (hr : 1 ≤ r) (k : Fin r) :
    Real.sin ((r : ℝ) * alphaEven r k) = -Real.cos (((k : ℕ) + 1 : ℝ) * Real.pi) := by
  rw [r_mul_alphaEven hr k, Real.sin_add_pi_div_two]
  have hpi : (((k : ℕ) + 1 : ℝ) * Real.pi) = (k : ℝ) * Real.pi + Real.pi := by ring
  rw [hpi, Real.cos_add_pi, neg_neg]

private lemma cos_alphaEven_strictAnti {r : ℕ} (hr : 1 ≤ r) {k j : Fin r} (hkj : k < j) :
    Real.cos (alphaEven r j) < Real.cos (alphaEven r k) := by
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (alphaEven_pos hr k).le (alphaEven_lt_pi hr j).le ?_
  rw [alphaEven_def, alphaEven_def]
  have hrpos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  have hk : (2 * (k : ℕ) + 1 : ℝ) < 2 * (j : ℕ) + 1 := by
    exact_mod_cast (show 2 * (k : ℕ) + 1 < 2 * (j : ℕ) + 1 by omega)
  exact mul_lt_mul_of_pos_right ((div_lt_div_iff_of_pos_right hrpos).mpr hk) Real.pi_pos

private lemma lambdaEven_injective {r : ℕ} (hr : 1 ≤ r) : Function.Injective (lambdaEven r) := by
  intro k j hkj
  rcases lt_trichotomy k j with h | rfl | h
  · exfalso
    have hlt := cos_alphaEven_strictAnti hr h
    simp only [lambdaEven_def] at hkj
    linarith
  · rfl
  · exfalso
    have hlt := cos_alphaEven_strictAnti hr h
    simp only [lambdaEven_def] at hkj
    linarith

private lemma leadingDegMatrixEven_apply {r : ℕ} (hr : 1 ≤ r) (l j : Fin r) :
    leadingDegMatrixEven r ℝ l j =
      if l = j then (if (l : ℕ) = 0 then 1 else 2) else 0 := by
  by_cases hlj : l = j
  · subst hlj
    simp only [leadingDegMatrixEven_def, Matrix.reindex_apply, ↓reduceIte, finCongr_symm]
    by_cases hl0 : (l : ℕ) = 0
    · have hl_eq : l = ⟨0, hr⟩ := Fin.ext hl0
      subst hl_eq
      have hdeg : (pathGraph (2 * r)).degree ⟨0, by omega⟩ = 1 := by
        rw [← card_neighborFinset_eq_degree]
        have hnb : (pathGraph (2 * r)).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
          ext x
          simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hnb, Finset.card_singleton]
      simp [SimpleGraph.degMatrix, hdeg]
    · have hcast : Fin.castLE (halfCeil_le (2 * r)) (Fin.cast (halfCeil_two_mul r).symm l) =
          ⟨(l : ℕ), by omega⟩ := by
        ext
        rfl
      have hdeg : (pathGraph (2 * r)).degree ⟨(l : ℕ), by omega⟩ = 2 := by
        rw [← card_neighborFinset_eq_degree]
        have hnb : (pathGraph (2 * r)).neighborFinset ⟨(l : ℕ), by omega⟩ =
            {⟨(l : ℕ) - 1, by omega⟩, ⟨(l : ℕ) + 1, by omega⟩} := by
          ext x
          simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hnb, Finset.card_pair]
        simp only [ne_eq, Fin.ext_iff]
        omega
      simp [SimpleGraph.degMatrix, hl0, hcast, hdeg]
  · have hne : Fin.castLE (halfCeil_le (2 * r))
        (Fin.cast (halfCeil_two_mul r).symm l) ≠
        Fin.castLE (halfCeil_le (2 * r)) (Fin.cast (halfCeil_two_mul r).symm j) := by
      intro h
      exact hlj (Fin.ext (congrArg (Fin.val : Fin (2 * r) → ℕ) h))
    simp [leadingDegMatrixEven_def, Matrix.reindex_apply, SimpleGraph.degMatrix, finCongr_symm,
      hlj, hne]

private lemma tridiagEven_entry_zero {r : ℕ} (hr : 1 ≤ r) (i l : Fin r)
    (hne : i ≠ l) (h1 : (i : ℕ) + 1 ≠ (l : ℕ)) (h2 : (l : ℕ) + 1 ≠ (i : ℕ)) :
    (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ i l = 0 := by
  have hli : l ≠ i := hne.symm
  have hd : divisorMatrix1 r ℝ l i = 0 := by
    simp [divisorMatrix1_apply, h1, h2, hli]
  have hl : leadingDegMatrixEven r ℝ l i = 0 := by
    simp [leadingDegMatrixEven_apply hr, hli]
  rw [Matrix.transpose_apply, Matrix.add_apply, hd, hl, add_zero]

private lemma tridiagEven_entry_sub {r : ℕ} (hr : 1 ≤ r) (i l : Fin r)
    (h : (l : ℕ) + 1 = (i : ℕ)) :
    (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ i l = 1 := by
  have hli : l ≠ i := by
    intro heq
    have := congrArg Fin.val heq
    omega
  have hd : divisorMatrix1 r ℝ l i = 1 := by
    simp [divisorMatrix1_apply, h]
  have hl : leadingDegMatrixEven r ℝ l i = 0 := by
    simp [leadingDegMatrixEven_apply hr, hli]
  rw [Matrix.transpose_apply, Matrix.add_apply, hd, hl, add_zero]

private lemma tridiagEven_entry_sup {r : ℕ} (hr : 1 ≤ r) (i l : Fin r)
    (h : (i : ℕ) + 1 = (l : ℕ)) :
    (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ i l = 1 := by
  have hli : l ≠ i := by
    intro heq
    have := congrArg Fin.val heq
    omega
  have hd : divisorMatrix1 r ℝ l i = 1 := by
    simp [divisorMatrix1_apply, h]
  have hl : leadingDegMatrixEven r ℝ l i = 0 := by
    simp [leadingDegMatrixEven_apply hr, hli]
  rw [Matrix.transpose_apply, Matrix.add_apply, hd, hl, add_zero]

private lemma tridiagEven_entry_diag {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ i i =
      (if (i : ℕ) + 1 = r then 1 else 0) + (if (i : ℕ) = 0 then 1 else 2) := by
  have hd : divisorMatrix1 r ℝ i i = if (i : ℕ) + 1 = r then 1 else 0 := by
    simp [divisorMatrix1_apply]
  have hl : leadingDegMatrixEven r ℝ i i = if (i : ℕ) = 0 then 1 else 2 := by
    simp [leadingDegMatrixEven_apply hr]
  rw [Matrix.transpose_apply, Matrix.add_apply, hd, hl]

/-- **Proposition 3.1** (`arXiv:2411.17737`): for `1 ≤ r` and `k : Fin r`, `vEven r k` is an
eigenvector of `(B₁ + overline{D(A_{2r})})ᵀ` corresponding to `λ_k = 2 - 2 cos α_k`. -/
theorem prop_3_1_eigenvector {r : ℕ} (hr : 1 ≤ r) (k : Fin r) :
    (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ *ᵥ vEven r k =
      lambdaEven r k • vEven r k := by
  ext j
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases hr1 : r = 1
  · subst hr1
    fin_cases j
    fin_cases k
    have hcos : Real.cos (alphaEven 1 0) = 0 := by
      simpa using cos_r_mul_alphaEven (by omega : 1 ≤ 1) 0
    simp [divisorMatrix1_apply, leadingDegMatrixEven_apply hr, vEven_def, lambdaEven_def, hcos]
    ring
  · have hr2 : 2 ≤ r := by omega
    rcases j with ⟨jv, hjv⟩
    by_cases hj0 : jv = 0
    · subst hj0
      let j0 : Fin r := ⟨0, hr⟩
      let j1 : Fin r := ⟨1, by omega⟩
      have hsum : (∑ l : Fin r,
          (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ j0 l * vEven r k l) =
          vEven r k j0 + vEven r k j1 := by
        have hpair : (∑ l : Fin r,
            (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ j0 l * vEven r k l) =
            ∑ l ∈ ({j0, j1} : Finset (Fin r)),
              (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ j0 l * vEven r k l := by
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, j0, j1] at hl
          rw [tridiagEven_entry_zero hr j0 l (by simp [Fin.ext_iff, j0]; omega)
            (by simp [j0]; omega) (by simp [j0]), zero_mul]
        rw [hpair, Finset.sum_pair (by simp [Fin.ext_iff, j0, j1])]
        have h0 : (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ j0 j0 = 1 := by
          rw [tridiagEven_entry_diag hr j0]
          have h1r : ¬ (1 : ℕ) = r := by omega
          simp [j0, h1r]
        have h1 : (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ j0 j1 = 1 :=
          tridiagEven_entry_sup hr j0 j1 (by simp [j0, j1])
        rw [h0, h1]
        ring
      rw [hsum]
      simp only [vEven_def, lambdaEven_def, Nat.sub_zero, j0, j1]
      have hdiff : cosSumEven (r - 1) (alphaEven r k) - cosSumEven (r - 1 - 1) (alphaEven r k) =
          2 * Real.cos (((r - 1 : ℕ) : ℝ) * alphaEven r k) := by
        have hcs := cosSumEven_succ (r - 1 - 1) (alphaEven r k)
        have hsucc : (r - 1 - 1) + 1 = r - 1 := by omega
        rw [hsucc] at hcs
        linarith
      have hpow : (-1 : ℝ) ^ (r - 1 - 1) = -((-1 : ℝ) ^ (r - 1)) := by
        have hsucc : r - 1 = (r - 1 - 1) + 1 := by omega
        conv_rhs => rw [hsucc, pow_succ]
        ring
      have hmul := two_sub_two_cos_mul_cosSumEven (r - 1) (alphaEven r k)
      have hsuccr : ((r - 1 + 1 : ℕ) : ℝ) = (r : ℝ) := by
        exact_mod_cast (show r - 1 + 1 = r by omega)
      rw [hsuccr, cos_r_mul_alphaEven hr k, mul_zero, sub_zero] at hmul
      calc
        (-1 : ℝ) ^ (r - 1) * cosSumEven (r - 1) (alphaEven r k) +
            (-1 : ℝ) ^ (r - 1 - 1) * cosSumEven (r - 1 - 1) (alphaEven r k)
            = (-1 : ℝ) ^ (r - 1) *
                (cosSumEven (r - 1) (alphaEven r k) - cosSumEven (r - 1 - 1) (alphaEven r k)) := by
              rw [hpow]
              ring
        _ = (-1 : ℝ) ^ (r - 1) * (2 * Real.cos (((r - 1 : ℕ) : ℝ) * alphaEven r k)) := by
              rw [hdiff]
        _ = (2 - 2 * Real.cos (alphaEven r k)) *
              ((-1 : ℝ) ^ (r - 1) * cosSumEven (r - 1) (alphaEven r k)) := by
              rw [← hmul]
              ring
    · by_cases hjlast : jv + 1 = r
      · have hjv_eq : jv = r - 1 := by omega
        subst hjv_eq
        let jm1 : Fin r := ⟨r - 2, by omega⟩
        let jl : Fin r := ⟨r - 1, by omega⟩
        have hsum : (∑ l : Fin r,
            (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ jl l * vEven r k l) =
            vEven r k jm1 + 3 * vEven r k jl := by
          have hpair : (∑ l : Fin r,
              (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ jl l * vEven r k l) =
              ∑ l ∈ ({jm1, jl} : Finset (Fin r)),
                (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ jl l * vEven r k l := by
            refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
            intro l _ hl
            have hl_lt := l.isLt
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, jm1, jl] at hl
            rw [tridiagEven_entry_zero hr jl l (by simp [Fin.ext_iff, jl]; omega)
              (by simp [jl]; omega) (by simp [jl]; omega), zero_mul]
          rw [hpair, Finset.sum_pair (by simp [Fin.ext_iff, jm1, jl]; omega)]
          have hm1 : (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ jl jm1 = 1 :=
            tridiagEven_entry_sub hr jl jm1 (by simp [jl, jm1]; omega)
          have ml : (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ jl jl = 3 := by
            rw [tridiagEven_entry_diag hr jl]
            have h1 : (jl : ℕ) + 1 = r := by simp [jl]; omega
            have h2 : (jl : ℕ) ≠ 0 := by simp [jl]; omega
            simp [h1, h2]
            norm_num
          rw [hm1, ml]
          ring
        rw [hsum]
        have hjm1 : vEven r k jm1 = -1 - 2 * Real.cos (alphaEven r k) := by
          simp only [vEven_def, jm1]
          have hsub : r - 1 - (r - 2) = 1 := by omega
          rw [hsub, pow_one, cosSumEven_succ, cosSumEven_zero]
          simp
          ring
        have hjl : vEven r k jl = 1 := by
          simp [vEven_def, jl]
        rw [hjm1, hjl]
        simp only [lambdaEven_def]
        ring
      · have hjmid : 0 < jv ∧ jv + 1 < r := by omega
        let jc : Fin r := ⟨jv, hjv⟩
        let jm1 : Fin r := ⟨jv - 1, by omega⟩
        let jp1 : Fin r := ⟨jv + 1, by omega⟩
        have hsum : (∑ l : Fin r,
            (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ jc l * vEven r k l) =
            vEven r k jm1 + 2 * vEven r k jc + vEven r k jp1 := by
          have htriple : (∑ l : Fin r,
              (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ jc l * vEven r k l) =
              ∑ l ∈ ({jm1, jc, jp1} : Finset (Fin r)),
                (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ jc l * vEven r k l := by
            refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
            intro l _ hl
            have hl_lt := l.isLt
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff,
              jc, jm1, jp1] at hl
            rw [tridiagEven_entry_zero hr jc l (by simp [Fin.ext_iff, jc]; omega)
              (by simp [jc]; omega) (by simp [jc]; omega), zero_mul]
          rw [htriple, Finset.sum_insert (by simp [Fin.ext_iff, jc, jm1, jp1]; omega),
            Finset.sum_pair (by simp [Fin.ext_iff, jc, jp1])]
          have hm1 : (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ jc jm1 = 1 :=
            tridiagEven_entry_sub hr jc jm1 (by simp [jc, jm1]; omega)
          have hm0 : (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ jc jc = 2 := by
            rw [tridiagEven_entry_diag hr jc]
            have h1 : (jc : ℕ) + 1 ≠ r := by simp [jc]; omega
            have h2 : (jc : ℕ) ≠ 0 := by simp [jc]; omega
            simp [h1, h2]
          have hp1 : (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)ᵀ jc jp1 = 1 :=
            tridiagEven_entry_sup hr jc jp1 (by simp [jc, jp1])
          rw [hm1, hm0, hp1]
          ring
        rw [hsum]
        let m := r - 1 - jv
        have hm1 : 1 ≤ m := by omega
        have h_jm1 : r - 1 - (jm1 : ℕ) = m + 1 := by simp [jm1, m]; omega
        have h_jp1 : r - 1 - (jp1 : ℕ) = m - 1 := by simp [jp1, m]; omega
        simp only [vEven_def, lambdaEven_def, h_jm1, h_jp1, jc]
        change (-1 : ℝ) ^ (m + 1) * cosSumEven (m + 1) (alphaEven r k) +
            2 * ((-1 : ℝ) ^ m * cosSumEven m (alphaEven r k)) +
            (-1 : ℝ) ^ (m - 1) * cosSumEven (m - 1) (alphaEven r k) =
          (2 - 2 * Real.cos (alphaEven r k)) * ((-1 : ℝ) ^ m * cosSumEven m (alphaEven r k))
        have hp_succ : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
        have hp_pred : (-1 : ℝ) ^ (m - 1) = -((-1 : ℝ) ^ m) := by
          have hm_eq : m = (m - 1) + 1 := by omega
          conv_rhs => rw [hm_eq, pow_succ]
          ring
        have hs_succ : cosSumEven (m + 1) (alphaEven r k) =
            cosSumEven m (alphaEven r k) + 2 * Real.cos (((m + 1 : ℕ) : ℝ) * alphaEven r k) :=
          cosSumEven_succ m (alphaEven r k)
        have hs_pred : cosSumEven m (alphaEven r k) =
            cosSumEven (m - 1) (alphaEven r k) +
              2 * Real.cos (((m : ℕ) : ℝ) * alphaEven r k) := by
          have hm_eq : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm_eq, cosSumEven_succ]
          have hcast : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq.symm
          rw [hcast]
        have hmul := two_sub_two_cos_mul_cosSumEven m (alphaEven r k)
        calc
          (-1 : ℝ) ^ (m + 1) * cosSumEven (m + 1) (alphaEven r k) +
              2 * ((-1 : ℝ) ^ m * cosSumEven m (alphaEven r k)) +
              (-1 : ℝ) ^ (m - 1) * cosSumEven (m - 1) (alphaEven r k)
              = (-1 : ℝ) ^ m *
                  (-cosSumEven (m + 1) (alphaEven r k) + 2 * cosSumEven m (alphaEven r k) -
                    cosSumEven (m - 1) (alphaEven r k)) := by
                rw [hp_succ, hp_pred]
                ring
          _ = (-1 : ℝ) ^ m *
                (2 * Real.cos ((m : ℝ) * alphaEven r k) -
                  2 * Real.cos (((m + 1 : ℕ) : ℝ) * alphaEven r k)) := by
                rw [hs_succ, hs_pred]
                ring
          _ = (2 - 2 * Real.cos (alphaEven r k)) *
                ((-1 : ℝ) ^ m * cosSumEven m (alphaEven r k)) := by
                rw [← hmul]
                ring

end EigenEven

/-! ### 2. Lemma 3.2 and Corollary 3.3 -/

section Lemma32AndCor33

private lemma sin_mul_cosSumEven (m : ℕ) (α : ℝ) :
    Real.sin α * cosSumEven m α =
      Real.sin (((m + 1 : ℕ) : ℝ) * α) + Real.sin ((m : ℝ) * α) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [cosSumEven_succ, mul_add, ih]
    have hprod := Real.two_mul_sin_mul_cos α (((m + 1 : ℕ) : ℝ) * α)
    have h1 : α + ((m + 1 : ℕ) : ℝ) * α = (((m + 2 : ℕ) : ℝ) * α) := by
      push_cast
      ring
    have h2 : α - ((m + 1 : ℕ) : ℝ) * α = -((m : ℝ) * α) := by
      push_cast
      ring
    rw [h1, h2, Real.sin_neg] at hprod
    linarith

private lemma alternating_cosSumEven_sum (r : ℕ) (α : ℝ) :
    Real.sin α * ∑ j : Fin r, (-1 : ℝ) ^ (r - 1 - (j : ℕ)) * cosSumEven (r - 1 - (j : ℕ)) α =
      if r = 0 then 0 else (-1 : ℝ) ^ (r - 1) * Real.sin ((r : ℝ) * α) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    have hhead : r + 1 - 1 - ((0 : Fin (r + 1)) : ℕ) = r := by simp
    have htail : ∀ j : Fin r, r + 1 - 1 - (j.succ : ℕ) = r - 1 - (j : ℕ) := by
      intro j
      simp
      omega
    simp only [hhead, htail, mul_add]
    rw [ih, ← mul_assoc, mul_comm (Real.sin α) ((-1 : ℝ) ^ r), mul_assoc, sin_mul_cosSumEven]
    by_cases hr0 : r = 0
    · subst hr0
      simp
    · have hpow : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
        have hr_eq : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr_eq, pow_succ]
        ring
      have hsucc0 : r + 1 ≠ 0 := by omega
      simp only [hr0, hsucc0, ↓reduceIte, Nat.add_sub_cancel]
      rw [hpow]
      ring

/-- Exact inner product `e_rᵀ v_k = (-1)^(r - 1) sin(r α_k) / sin α_k` (Lemma 3.2). -/
theorem lem_3_2_dotProduct {r : ℕ} (hr : 1 ≤ r) (k : Fin r) :
    dotProduct (1 : Fin r → ℝ) (vEven r k) =
      (-1 : ℝ) ^ (r - 1) * Real.sin ((r : ℝ) * alphaEven r k) / Real.sin (alphaEven r k) := by
  have hsum := alternating_cosSumEven_sum r (alphaEven r k)
  have hr0 : r ≠ 0 := by omega
  simp only [hr0, ↓reduceIte] at hsum
  have hdot : dotProduct (1 : Fin r → ℝ) (vEven r k) =
      ∑ j : Fin r, (-1 : ℝ) ^ (r - 1 - (j : ℕ)) * cosSumEven (r - 1 - (j : ℕ)) (alphaEven r k) := by
    simp [dotProduct, vEven_def]
  rw [hdot, eq_div_iff (sin_alphaEven_ne_zero hr k), mul_comm]
  exact hsum

/-- **Lemma 3.2 (product formula)** (`arXiv:2411.17737`): for `1 ≤ r`,
`∏_{k=0}^{r-1} e_rᵀ v_k = (-1)^(r / 2) * 2^(r - 1)`. -/
theorem lem_3_2_prod_dotProduct {r : ℕ} (hr : 1 ≤ r) :
    ∏ k : Fin r, dotProduct (1 : Fin r → ℝ) (vEven r k) =
      (-1 : ℝ) ^ (r / 2) * (2 : ℝ) ^ (r - 1) := by
  simp_rw [lem_3_2_dotProduct hr]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul]
  have hsign : (-1 : ℝ) ^ ((r - 1) * r) = 1 := by
    refine Even.neg_one_pow ?_
    rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨(r - 1) * m, ?_⟩
      calc
        (r - 1) * r = (r - 1) * (m + m) := by rw [hm]
        _ = (r - 1) * m + (r - 1) * m := by ring
    · refine ⟨m * r, ?_⟩
      have hrm : r - 1 = 2 * m := by omega
      rw [hrm]
      ring
  have hnum : ∏ k : Fin r, Real.sin ((r : ℝ) * alphaEven r k) = (-1 : ℝ) ^ (r / 2) := by
    simp_rw [sin_r_mul_alphaEven hr]
    have hcast : ∀ k : Fin r,
        -Real.cos ((((k : ℕ) : ℝ) + 1) * Real.pi) =
          -Real.cos ((((k : ℕ) + 1 : ℕ) : ℝ) * Real.pi) := by
      intro k
      push_cast
      rfl
    simp_rw [hcast]
    rw [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ -Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi)) r]
    exact prod_neg_cos_nat_mul_pi r
  have hden : ∏ k : Fin r, Real.sin (alphaEven r k) = (1 / 2 : ℝ) ^ (r - 1) := by
    have harg : ∀ k : Fin r,
        alphaEven r k = (((2 * (k : ℕ) + 1 : ℕ) : ℝ) * Real.pi) / (2 * (r : ℝ)) := by
      intro k
      rw [alphaEven_def]
      push_cast
      ring
    simp_rw [harg]
    exact prod_sin_odd_pi_div_two_mul hr
  rw [hsign, one_mul, hnum, hden, one_div, inv_pow, div_inv_eq_mul]

/-- Eigenvector matrix `[v_0, ..., v_{r-1}]` whose columns are the eigenvectors `vEven r k`. -/
noncomputable def eigenvectorMatrixEven (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ vEven r j i

/-- **Proposition 3.5 (eigenvector determinant)** (`arXiv:2411.17737`):
`det [v_0, ..., v_{r-1}] = (-1)^(r / 2) * ∏_{k < j} (λ_j - λ_k)`. -/
theorem prop_3_5_det_eigenvectorMatrix_even {r : ℕ} (hr : 1 ≤ r) :
    (eigenvectorMatrixEven r).det =
      (-1 : ℝ) ^ (r / 2) *
        ∏ k : Fin r, ∏ j ∈ Finset.Ioi k, (lambdaEven r j - lambdaEven r k) := by
  let L : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i m ↦
    if i ≤ m then (-1 : ℝ) ^ (r - 1 - (i : ℕ)) else 0
  let C : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun m j ↦
    if (m : ℕ) = r - 1 then 1 else 2 * Real.cos (((r - 1 - (m : ℕ) : ℕ) : ℝ) * alphaEven r j)
  have hfac : eigenvectorMatrixEven r = L * C := by
    ext i j
    simp only [eigenvectorMatrixEven, Matrix.mul_apply, of_apply, vEven_def, cosSumEven_def, L, C,
      ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hsum : (∑ m ∈ Finset.univ.filter (fun m : Fin r ↦ i ≤ m),
        (-1 : ℝ) ^ (r - 1 - (i : ℕ)) *
          (if (m : ℕ) = r - 1 then 1
           else 2 * Real.cos (((r - 1 - (m : ℕ) : ℕ) : ℝ) * alphaEven r j))) =
        (-1 : ℝ) ^ (r - 1 - (i : ℕ)) *
          (1 + ∑ s ∈ Finset.Icc 1 (r - 1 - (i : ℕ)), 2 * Real.cos ((s : ℝ) * alphaEven r j)) := by
      rw [← Finset.mul_sum]
      congr 1
      let last : Fin r := ⟨r - 1, by omega⟩
      have hlast_mem : last ∈ Finset.univ.filter (fun m : Fin r ↦ i ≤ m) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, last]
        omega
      rw [← Finset.add_sum_erase _ _ hlast_mem]
      have hlast_val : (if (last : ℕ) = r - 1 then (1 : ℝ)
          else 2 * Real.cos (((r - 1 - (last : ℕ) : ℕ) : ℝ) * alphaEven r j)) = 1 := by
        simp [last]
      rw [hlast_val]
      congr 1
      refine Finset.sum_bij (fun m _ ↦ r - 1 - (m : ℕ)) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.le_iff_val_le_val, ne_eq, Fin.ext_iff, last] at hm
        simp only [Finset.mem_Icc]
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.le_iff_val_le_val, ne_eq, Fin.ext_iff, last] at hm₁ hm₂
        ext
        omega
      · intro s hs
        simp only [Finset.mem_Icc] at hs
        refine ⟨⟨r - 1 - s, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.le_iff_val_le_val, ne_eq, Fin.ext_iff, last]
          omega
        · dsimp only
          omega
      · intro m hm
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.le_iff_val_le_val, ne_eq, Fin.ext_iff, last] at hm
        have hne : (m : ℕ) ≠ r - 1 := hm.1
        simp [hne]
    exact hsum.symm
  have hsum_idx : ∑ i : Fin r, (r - 1 - (i : ℕ)) = r * (r - 1) / 2 := by
    have hrev := Equiv.sum_comp Fin.revPerm (fun i : Fin r ↦ (i : ℕ))
    have h1 : ∑ i : Fin r, (Fin.revPerm i : ℕ) = ∑ i : Fin r, (r - 1 - (i : ℕ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    have hsum_id : ∑ i : Fin r, (i : ℕ) = r * (r - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ x) r, Finset.sum_range_id]
    rw [← h1, hrev, hsum_id]
  have hL_det : L.det = (-1 : ℝ) ^ (r * (r - 1) / 2) := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp only [L, of_apply, le_refl, ↓reduceIte, Finset.prod_pow_eq_pow_sum, hsum_idx]
    · intro i j hij
      have hnot : ¬ i ≤ j := not_le.mpr hij
      simp [L, hnot]
  have hC_det : C.det =
      (-1 : ℝ) ^ (r / 2) *
        ∏ k : Fin r, ∏ j ∈ Finset.Ioi k,
          (2 * Real.cos (alphaEven r j) - 2 * Real.cos (alphaEven r k)) := by
    let Mcos : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun (s j : Fin r) ↦
      if (s : ℕ) = 0 then 1 else 2 * Real.cos ((s : ℝ) * alphaEven r j)
    have hC_sub : C = Mcos.submatrix Fin.revPerm id := by
      ext m j
      simp only [C, Mcos, Matrix.submatrix_apply, of_apply, Fin.revPerm_apply, Fin.val_rev, id_eq]
      by_cases hm : (m : ℕ) = r - 1
      · have hrev0 : r - (r - 1 + 1) = 0 := by omega
        simp [hm, hrev0]
      · have hrev0 : r - ((m : ℕ) + 1) ≠ 0 := by omega
        have hcast : ((r - ((m : ℕ) + 1) : ℕ) : ℝ) = ((r - 1 - (m : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast (show r - ((m : ℕ) + 1) = r - 1 - (m : ℕ) by omega)
        simp [hm, hrev0, hcast]
    rw [hC_sub, Matrix.det_permute, sign_fin_revPerm, det_cosine_vandermonde]
    simp [Units.val_pow_eq_pow_val]
  rw [hfac, Matrix.det_mul, hL_det, hC_det]
  have hflip : (-1 : ℝ) ^ (r * (r - 1) / 2) *
      ∏ k : Fin r, ∏ j ∈ Finset.Ioi k,
        (2 * Real.cos (alphaEven r j) - 2 * Real.cos (alphaEven r k)) =
      ∏ k : Fin r, ∏ j ∈ Finset.Ioi k, (lambdaEven r j - lambdaEven r k) := by
    rw [← hsum_idx, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hcard : (Finset.Ioi k).card = r - 1 - (k : ℕ) := by
      rw [Fin.card_Ioi]
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [lambdaEven_def]
    ring
  calc
    (-1 : ℝ) ^ (r * (r - 1) / 2) *
        ((-1 : ℝ) ^ (r / 2) *
          ∏ k : Fin r, ∏ j ∈ Finset.Ioi k,
            (2 * Real.cos (alphaEven r j) - 2 * Real.cos (alphaEven r k)))
        = (-1 : ℝ) ^ (r / 2) *
            ((-1 : ℝ) ^ (r * (r - 1) / 2) *
              ∏ k : Fin r, ∏ j ∈ Finset.Ioi k,
                (2 * Real.cos (alphaEven r j) - 2 * Real.cos (alphaEven r k))) := by ring
    _ = (-1 : ℝ) ^ (r / 2) *
          ∏ k : Fin r, ∏ j ∈ Finset.Ioi k, (lambdaEven r j - lambdaEven r k) := by rw [hflip]

private lemma det_eigenvectorMatrixEven_ne_zero {r : ℕ} (hr : 1 ≤ r) :
    (eigenvectorMatrixEven r).det ≠ 0 := by
  rw [prop_3_5_det_eigenvectorMatrix_even hr]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hkj : k < j := Finset.mem_Ioi.mp hj
  have hlt := cos_alphaEven_strictAnti hr hkj
  simp only [lambdaEven_def]
  linarith

/-- **Lemma 3.2 (rank formula)** (`arXiv:2411.17737`): for any `r : ℕ`,
`rank W(B₁ + overline{D(A_{2r})}) = r`. -/
theorem lem_3_2_rank_walkMatrix (r : ℕ) :
    (walkMatrix (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)).rank = r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Subsingleton.elim (walkMatrix (divisorMatrix1 0 ℝ + leadingDegMatrixEven 0 ℝ)) 0,
      Matrix.rank_zero]
  · rw [rank_walkMatrix_of_eigenvectors _ (vEven r) (lambdaEven r)
      (prop_3_1_eigenvector hr) (det_eigenvectorMatrixEven_ne_zero hr)
      (lambdaEven_injective hr)]
    have hall : (Finset.univ.filter fun j : Fin r ↦
        dotProduct (1 : Fin r → ℝ) (vEven r j) ≠ 0) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [lem_3_2_dotProduct hr]
      refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
        (sin_alphaEven_ne_zero hr j)
      rw [sin_r_mul_alphaEven hr, neg_ne_zero]
      have hpi : (((j : ℕ) + 1 : ℝ) * Real.pi) = (((j : ℕ) + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast
        rfl
      rw [hpi, Real.cos_nat_mul_pi]
      exact pow_ne_zero _ (by norm_num)
    rw [hall, Finset.card_univ, Fintype.card_fin]

/-- **Corollary 3.3** (`arXiv:2411.17737`): for any even `n = 2 * r`,
`rank W_Q(A_{2r}) = ⌈2r / 2⌉`. -/
theorem cor_3_3_rank_qWalkMatrix_even (r : ℕ) :
    (qWalkMatrix (pathGraph (2 * r)) ℝ).rank = halfCeil (2 * r) := by
  rw [rank_qWalkMatrix_pathGraph_eq_leading]
  have hre : (leadingQWalkMatrix (2 * r) ℝ).rank = (leadingQWalkMatrixEven r ℝ).rank := by
    rw [leadingQWalkMatrixEven_def, Matrix.rank_reindex]
  rw [hre, leadingQWalkMatrix_even_eq, lem_3_2_rank_walkMatrix, halfCeil_two_mul]

end Lemma32AndCor33

/-! ### 3. Proposition 3.5 and Corollary 3.6 -/

section Prop35AndCor36

/-- **Proposition 3.5** (`arXiv:2411.17737`): for `1 ≤ r`,
`det W(B₁ + overline{D(A_{2r})}) = 2^(r - 1)`. -/
theorem prop_3_5_det_walkMatrix_even {r : ℕ} (hr : 1 ≤ r) :
    (walkMatrix (divisorMatrix1 r ℝ + leadingDegMatrixEven r ℝ)).det = (2 : ℝ) ^ (r - 1) := by
  rw [det_walkMatrix_of_eigenvectors _ (vEven r) (lambdaEven r)
    (prop_3_1_eigenvector hr) (det_eigenvectorMatrixEven_ne_zero hr)]
  change ((∏ k : Fin r, ∏ j ∈ Finset.Ioi k, (lambdaEven r j - lambdaEven r k)) *
      ∏ j : Fin r, dotProduct (1 : Fin r → ℝ) (vEven r j)) /
    (eigenvectorMatrixEven r).det = (2 : ℝ) ^ (r - 1)
  have hdet_ne : (eigenvectorMatrixEven r).det ≠ 0 := det_eigenvectorMatrixEven_ne_zero hr
  rw [div_eq_iff hdet_ne, lem_3_2_prod_dotProduct hr, prop_3_5_det_eigenvectorMatrix_even hr]
  ring

/-- Integer determinant of the leading `r × r` submatrix `overline{W_Q(A_{2r})}` for `1 ≤ r`. -/
theorem leadingQWalkMatrix_even_det {r : ℕ} (hr : 1 ≤ r) :
    (leadingQWalkMatrix (2 * r) ℤ).det = (2 : ℤ) ^ (r - 1) := by
  have hreal : ((leadingQWalkMatrix (2 * r) ℤ).det : ℝ) = (((2 : ℤ) ^ (r - 1) : ℤ) : ℝ) := by
    have hmap : ((leadingQWalkMatrix (2 * r) ℤ).map (Int.castRingHom ℝ)).det =
        ((leadingQWalkMatrix (2 * r) ℤ).det : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) (leadingQWalkMatrix (2 * r) ℤ)).symm
    rw [← hmap, leadingQWalkMatrix_map]
    have hre : (leadingQWalkMatrix (2 * r) ℝ).det = (leadingQWalkMatrixEven r ℝ).det := by
      rw [leadingQWalkMatrixEven_def, Matrix.det_reindex_self]
    rw [hre, leadingQWalkMatrix_even_eq, prop_3_5_det_walkMatrix_even hr]
    push_cast
    rfl
  exact Int.cast_injective hreal

/-- **Corollary 3.6** (`arXiv:2411.17737`): for even `n = 2 * r` (`1 ≤ r`), `W_Q(A_{2r})` is
unimodularly equivalent over `ℤ` to `diag(1, 2, ..., 2, 0, ..., 0)` with `r = ⌈2r / 2⌉` nonzero
entries. -/
theorem cor_3_6_snf_even {r : ℕ} (hr : 1 ≤ r) :
    ∃ U V : Matrix (Fin (2 * r)) (Fin (2 * r)) ℤ,
      U.det = 1 ∧ V.det = 1 ∧
        U * qWalkMatrix (pathGraph (2 * r)) ℤ * V =
          Matrix.diagonal (snfDiagOneTwos (2 * r) (halfCeil (2 * r))) := by
  refine exists_gl_equiv_qWalkMatrix_snfDiagOneTwos_of_leading_det (by omega : 1 ≤ 2 * r) ?_
  rw [leadingQWalkMatrix_even_det hr, halfCeil_two_mul]

end Prop35AndCor36

end Papers.arxiv_2411_17737
