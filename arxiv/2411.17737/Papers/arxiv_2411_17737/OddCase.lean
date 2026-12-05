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
# Section 3.2: Smith Normal Form of `W_Q(A_n)` for Odd `n`

Formalization of Section 3.2 (`\label{main}`, subsection 3.2) of Yaning Jia and Shengyong Pan,
*The Smith normal form of the $Q$-walk matrix of the Dynkin graph $A_n$* (`arXiv:2411.17737`),
covering odd order `n = 2 * r - 1` (`1 ≤ r`):

- **Proposition 3.7 (`prop_3_7_eigenvector`)**: for `1 ≤ r` and `k : Fin r`, `wOdd r k` is an
  eigenvector of `(B₂ + overline{D(A_{2r-1})})ᵀ` with eigenvalue `μ_k = 2 - 2 cos β_k`, where
  `β_k = (2k / (2r - 1)) π`.
- **Lemma 3.8 (`lem_3_8_prod_dotProduct`, `lem_3_8_rank_walkMatrix`)**:
  `∏_{k=0}^{r-1} e_rᵀ w_k = (-1)^(r / 2) * 2^(r - 1)` and
  `rank W(B₂ + overline{D(A_{2r-1})}) = r`. Also includes `errata_lem_3_8_beta_zero` witnessing
  that at `k = 0` (`1`-indexed `k = 1`) one has `β_0 = 0` and `sin β_0 = 0`, so the proof avoids
  dividing by `sin β_k` and instead uses `cos(β_k / 2) > 0`.
- **Corollary 3.9 (`cor_3_9_rank_qWalkMatrix_odd`)**: for odd `n = 2 * r - 1` (`1 ≤ r`),
  `rank W_Q(A_{2r-1}) = ⌈(2r - 1) / 2⌉ = r`.
- **Proposition 3.10 (`prop_3_10_det_walkMatrix_odd`, `leadingQWalkMatrix_odd_det`)**: for odd
  `n = 2 * r - 1` (`1 ≤ r`), `det W(B₂ + overline{D(A_{2r-1})}) = 2^(r - 1)` and
  `det overline{W_Q(A_{2r-1})} = 2^(r - 1)`.
- **Corollary 3.11 (`cor_3_11_snf_odd`)**: for odd `n = 2 * r - 1` (`1 ≤ r`), `W_Q(A_{2r-1})` is
  unimodularly equivalent over `ℤ` to `diag(1, 2, ..., 2, 0, ..., 0)` with `r` nonzero entries.
-/

@[expose] public section

namespace Papers.arxiv_2411_17737

open SimpleGraph Matrix

/-! ### 1. Eigenvalues and Eigenvectors of `(B₂ + overline{D(A_{2r-1})})ᵀ` (Proposition 3.7) -/

section EigenOdd

/-- Angle `β_k = (2k / (2r - 1)) π` for 0-indexed `k : Fin r` (corresponding to `1 ≤ k' ≤ r`). -/
noncomputable def betaOdd (r : ℕ) (k : Fin r) : ℝ :=
  ((2 * (k : ℕ) : ℝ) / (2 * (r : ℝ) - 1)) * Real.pi

/-- Definitional expansion of `betaOdd`. -/
theorem betaOdd_def (r : ℕ) (k : Fin r) :
    betaOdd r k = ((2 * (k : ℕ) : ℝ) / (2 * (r : ℝ) - 1)) * Real.pi := rfl

/-- Eigenvalue `μ_k = 2 - 2 cos β_k` of `(B₂ + overline{D(A_{2r-1})})ᵀ`. -/
noncomputable def muOdd (r : ℕ) (k : Fin r) : ℝ :=
  2 - 2 * Real.cos (betaOdd r k)

/-- Definitional expansion of `muOdd`. -/
theorem muOdd_def (r : ℕ) (k : Fin r) :
    muOdd r k = 2 - 2 * Real.cos (betaOdd r k) := rfl

/-- Eigenvector `w_k` of `(B₂ + overline{D(A_{2r-1})})ᵀ` for `k : Fin r` (Proposition 3.7). -/
noncomputable def wOdd (r : ℕ) (k : Fin r) (j : Fin r) : ℝ :=
  (-1 : ℝ) ^ (r - 1 - (j : ℕ)) *
    (if (j : ℕ) + 1 = r then 1 else 2 * Real.cos (((r - 1 - (j : ℕ) : ℕ) : ℝ) * betaOdd r k))

/-- Definitional expansion of `wOdd`. -/
theorem wOdd_def (r : ℕ) (k : Fin r) (j : Fin r) :
    wOdd r k j =
      (-1 : ℝ) ^ (r - 1 - (j : ℕ)) *
        (if (j : ℕ) + 1 = r then 1
         else 2 * Real.cos (((r - 1 - (j : ℕ) : ℕ) : ℝ) * betaOdd r k)) := rfl

private lemma betaOdd_nonneg {r : ℕ} (hr : 1 ≤ r) (k : Fin r) : 0 ≤ betaOdd r k := by
  rw [betaOdd_def]
  have hden : (0 : ℝ) < 2 * (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    linarith
  positivity

private lemma betaOdd_lt_pi {r : ℕ} (hr : 1 ≤ r) (k : Fin r) : betaOdd r k < Real.pi := by
  rw [betaOdd_def]
  have hden : (0 : ℝ) < 2 * (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    linarith
  have hnum : (2 * (k : ℕ) : ℝ) < 2 * (r : ℝ) - 1 := by
    have : (k : ℕ) + 1 ≤ r := k.isLt
    have : ((k : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
    linarith
  have hdiv : (2 * (k : ℕ) : ℝ) / (2 * (r : ℝ) - 1) < 1 := (div_lt_one hden).mpr hnum
  nlinarith [Real.pi_pos]

private lemma cos_half_betaOdd_pos {r : ℕ} (hr : 1 ≤ r) (k : Fin r) :
    0 < Real.cos (betaOdd r k / 2) := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · linarith [betaOdd_nonneg hr k, Real.pi_pos]
  · linarith [betaOdd_lt_pi hr k]

private lemma cos_half_betaOdd_ne_zero {r : ℕ} (hr : 1 ≤ r) (k : Fin r) :
    Real.cos (betaOdd r k / 2) ≠ 0 :=
  (cos_half_betaOdd_pos hr k).ne'

private lemma half_two_mul_sub_one_mul_betaOdd {r : ℕ} (hr : 1 ≤ r) (k : Fin r) :
    ((2 * (r : ℝ) - 1) / 2) * betaOdd r k = (k : ℝ) * Real.pi := by
  rw [betaOdd_def]
  have hden : 2 * (r : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    linarith
  field_simp [hden]

private lemma two_mul_sub_one_mul_betaOdd {r : ℕ} (hr : 1 ≤ r) (k : Fin r) :
    (2 * (r : ℝ) - 1) * betaOdd r k = ((2 * (k : ℕ) : ℕ) : ℝ) * Real.pi := by
  rw [betaOdd_def]
  have hden : 2 * (r : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    linarith
  field_simp [hden]
  push_cast
  ring

private lemma cos_r_mul_betaOdd {r : ℕ} (hr : 2 ≤ r) (k : Fin r) :
    Real.cos ((r : ℝ) * betaOdd r k) = Real.cos (((r - 1 : ℕ) : ℝ) * betaOdd r k) := by
  have h1r : 1 ≤ r := by omega
  have h1 : (r : ℝ) * betaOdd r k =
      (2 * (r : ℝ) - 1) * betaOdd r k - ((r - 1 : ℕ) : ℝ) * betaOdd r k := by
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub h1r]
      norm_num
    rw [hcast]
    ring
  have hpow : (-1 : ℝ) ^ (2 * (k : ℕ)) = 1 := by
    rw [pow_mul]
    norm_num
  rw [h1, two_mul_sub_one_mul_betaOdd h1r k,
    Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, hpow]
  ring

private lemma cos_betaOdd_strictAnti {r : ℕ} (hr : 1 ≤ r) {k j : Fin r} (hkj : k < j) :
    Real.cos (betaOdd r j) < Real.cos (betaOdd r k) := by
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (betaOdd_nonneg hr k) (betaOdd_lt_pi hr j).le ?_
  rw [betaOdd_def, betaOdd_def]
  have hden : (0 : ℝ) < 2 * (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    linarith
  have hk : (2 * (k : ℕ) : ℝ) < 2 * (j : ℕ) := by
    exact_mod_cast (show 2 * (k : ℕ) < 2 * (j : ℕ) by omega)
  exact mul_lt_mul_of_pos_right ((div_lt_div_iff_of_pos_right hden).mpr hk) Real.pi_pos

private lemma muOdd_injective {r : ℕ} (hr : 1 ≤ r) : Function.Injective (muOdd r) := by
  intro k j hkj
  rcases lt_trichotomy k j with h | rfl | h
  · exfalso
    have hlt := cos_betaOdd_strictAnti hr h
    simp only [muOdd_def] at hkj
    linarith
  · rfl
  · exfalso
    have hlt := cos_betaOdd_strictAnti hr h
    simp only [muOdd_def] at hkj
    linarith

private lemma leadingDegMatrixOdd_apply {r : ℕ} (hr : 1 ≤ r) (l j : Fin r) :
    leadingDegMatrixOdd hr ℝ l j =
      if l = j then (if r = 1 then 0 else if (l : ℕ) = 0 then 1 else 2) else 0 := by
  by_cases hlj : l = j
  · subst hlj
    simp only [leadingDegMatrixOdd_def, Matrix.reindex_apply, ↓reduceIte, finCongr_symm]
    by_cases hr1 : r = 1
    · subst hr1
      fin_cases l
      rw [Matrix.submatrix_apply, leadingDegMatrix_apply]
      simp [SimpleGraph.degMatrix]
    · by_cases hl0 : (l : ℕ) = 0
      · have hl_eq : l = ⟨0, hr⟩ := Fin.ext hl0
        subst hl_eq
        have hdeg : (pathGraph (2 * r - 1)).degree ⟨0, by omega⟩ = 1 := by
          rw [← card_neighborFinset_eq_degree]
          have hnb : (pathGraph (2 * r - 1)).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
            ext x
            simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
            omega
          rw [hnb, Finset.card_singleton]
        simp [SimpleGraph.degMatrix, hr1, hdeg]
      · have hcast : Fin.castLE (halfCeil_le (2 * r - 1))
            (Fin.cast (halfCeil_two_mul_sub_one hr).symm l) =
            ⟨(l : ℕ), by omega⟩ := by
          ext
          rfl
        have hdeg : (pathGraph (2 * r - 1)).degree ⟨(l : ℕ), by omega⟩ = 2 := by
          rw [← card_neighborFinset_eq_degree]
          have hnb : (pathGraph (2 * r - 1)).neighborFinset ⟨(l : ℕ), by omega⟩ =
              {⟨(l : ℕ) - 1, by omega⟩, ⟨(l : ℕ) + 1, by omega⟩} := by
            ext x
            simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
              Fin.ext_iff]
            omega
          rw [hnb, Finset.card_pair]
          simp only [ne_eq, Fin.ext_iff]
          omega
        simp [SimpleGraph.degMatrix, hr1, hl0, hcast, hdeg]
  · have hne : Fin.castLE (halfCeil_le (2 * r - 1))
        (Fin.cast (halfCeil_two_mul_sub_one hr).symm l) ≠
        Fin.castLE (halfCeil_le (2 * r - 1)) (Fin.cast (halfCeil_two_mul_sub_one hr).symm j) := by
      intro h
      exact hlj (Fin.ext (congrArg (Fin.val : Fin (2 * r - 1) → ℕ) h))
    simp [leadingDegMatrixOdd_def, Matrix.reindex_apply, SimpleGraph.degMatrix, finCongr_symm,
      hlj, hne]

private lemma tridiagOdd_entry_zero {r : ℕ} (hr : 1 ≤ r) (i l : Fin r)
    (hne : i ≠ l) (h1 : (i : ℕ) + 1 ≠ (l : ℕ)) (h2 : (l : ℕ) + 1 ≠ (i : ℕ)) :
    (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ i l = 0 := by
  have hli : l ≠ i := hne.symm
  have hd : divisorMatrix2 r ℝ l i = 0 := by
    simp [divisorMatrix2_apply, h1, h2]
  have hl : leadingDegMatrixOdd hr ℝ l i = 0 := by
    simp [leadingDegMatrixOdd_apply hr, hli]
  rw [Matrix.transpose_apply, Matrix.add_apply, hd, hl, add_zero]

private lemma tridiagOdd_entry_sub {r : ℕ} (hr : 1 ≤ r) (i l : Fin r)
    (h : (l : ℕ) + 1 = (i : ℕ)) :
    (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ i l = 1 := by
  have hli : l ≠ i := by
    intro heq
    have := congrArg Fin.val heq
    omega
  have hd : divisorMatrix2 r ℝ l i = 1 := by
    simp [divisorMatrix2_apply, h]
  have hl : leadingDegMatrixOdd hr ℝ l i = 0 := by
    simp [leadingDegMatrixOdd_apply hr, hli]
  rw [Matrix.transpose_apply, Matrix.add_apply, hd, hl, add_zero]

private lemma tridiagOdd_entry_sup {r : ℕ} (hr : 1 ≤ r) (i l : Fin r)
    (h : (i : ℕ) + 1 = (l : ℕ)) :
    (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ i l =
      if (i : ℕ) + 2 = r then 2 else 1 := by
  have hli : l ≠ i := by
    intro heq
    have := congrArg Fin.val heq
    omega
  have hnot : ¬ (l : ℕ) + 1 = (i : ℕ) := by omega
  have hlr : (l : ℕ) + 1 = r ↔ (i : ℕ) + 2 = r := by omega
  have hd : divisorMatrix2 r ℝ l i = if (i : ℕ) + 2 = r then 2 else 1 := by
    simp [divisorMatrix2_apply, hnot, h, hlr]
  have hl : leadingDegMatrixOdd hr ℝ l i = 0 := by
    simp [leadingDegMatrixOdd_apply hr, hli]
  rw [Matrix.transpose_apply, Matrix.add_apply, hd, hl, add_zero]

private lemma tridiagOdd_entry_diag {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ i i =
      if r = 1 then 0 else if (i : ℕ) = 0 then 1 else 2 := by
  have hd : divisorMatrix2 r ℝ i i = 0 := by
    simp [divisorMatrix2_apply]
  have hl : leadingDegMatrixOdd hr ℝ i i =
      if r = 1 then 0 else if (i : ℕ) = 0 then 1 else 2 := by
    simp [leadingDegMatrixOdd_apply hr]
  rw [Matrix.transpose_apply, Matrix.add_apply, hd, hl, zero_add]

/-- **Proposition 3.7** (`arXiv:2411.17737`): for `1 ≤ r` and `k : Fin r`, `wOdd r k` is an
eigenvector of `(B₂ + overline{D(A_{2r-1})})ᵀ` corresponding to `μ_k = 2 - 2 cos β_k`. -/
theorem prop_3_7_eigenvector {r : ℕ} (hr : 1 ≤ r) (k : Fin r) :
    (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ *ᵥ wOdd r k =
      muOdd r k • wOdd r k := by
  ext j
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases hr1 : r = 1
  · subst hr1
    fin_cases j
    fin_cases k
    simp [divisorMatrix2_apply, leadingDegMatrixOdd_apply hr, wOdd_def, muOdd_def, betaOdd_def]
  · have hr2 : 2 ≤ r := by omega
    rcases j with ⟨jv, hjv⟩
    by_cases hj0 : jv = 0
    · subst hj0
      let j0 : Fin r := ⟨0, hr⟩
      let j1 : Fin r := ⟨1, by omega⟩
      have hsum : (∑ l : Fin r,
          (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ j0 l * wOdd r k l) =
          wOdd r k j0 + (if r = 2 then 2 else 1) * wOdd r k j1 := by
        have hpair : (∑ l : Fin r,
            (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ j0 l * wOdd r k l) =
            ∑ l ∈ ({j0, j1} : Finset (Fin r)),
              (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ j0 l * wOdd r k l := by
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, j0, j1] at hl
          rw [tridiagOdd_entry_zero hr j0 l (by simp [Fin.ext_iff, j0]; omega)
            (by simp [j0]; omega) (by simp [j0]), zero_mul]
        rw [hpair, Finset.sum_pair (by simp [Fin.ext_iff, j0, j1])]
        have h0 : (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ j0 j0 = 1 := by
          rw [tridiagOdd_entry_diag hr j0]
          simp [j0, hr1]
        have h1 : (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ j0 j1 =
            if r = 2 then 2 else 1 := by
          rw [tridiagOdd_entry_sup hr j0 j1 (by simp [j0, j1])]
          have h2r : (0 : ℕ) + 2 = r ↔ r = 2 := by omega
          simp [j0, h2r]
        rw [h0, h1]
        ring
      rw [hsum]
      simp only [wOdd_def, muOdd_def, Nat.sub_zero, j0, j1]
      have h0_ne : ¬ ((0 : ℕ) + 1 = r) := by omega
      simp only [h0_ne, ↓reduceIte]
      have hpow : (-1 : ℝ) ^ (r - 1 - 1) = -((-1 : ℝ) ^ (r - 1)) := by
        have hsucc : r - 1 = (r - 1 - 1) + 1 := by omega
        conv_rhs => rw [hsucc, pow_succ]
        ring
      have hterm1 : (if r = 2 then (2 : ℝ) else 1) * ((-1 : ℝ) ^ (r - 1 - 1) *
          (if 1 + 1 = r then 1 else 2 * Real.cos (((r - 1 - 1 : ℕ) : ℝ) * betaOdd r k))) =
          (-1 : ℝ) ^ (r - 1 - 1) * (2 * Real.cos (((r - 1 - 1 : ℕ) : ℝ) * betaOdd r k)) := by
        by_cases hr2_eq : r = 2
        · subst hr2_eq
          simp
        · have h11 : ¬ (1 + 1 = r) := by omega
          simp [hr2_eq, h11]
      rw [hterm1, hpow]
      have hprod := Real.two_mul_cos_mul_cos (((r - 1 : ℕ) : ℝ) * betaOdd r k) (betaOdd r k)
      have h1r : 1 ≤ r := by omega
      have hsub2 : r - 1 - 1 = r - 2 := by omega
      have h1 : ((r - 1 : ℕ) : ℝ) * betaOdd r k + betaOdd r k = (r : ℝ) * betaOdd r k := by
        have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub h1r]
          norm_num
        rw [hcast]
        ring
      have h2 : ((r - 1 : ℕ) : ℝ) * betaOdd r k - betaOdd r k =
          ((r - 1 - 1 : ℕ) : ℝ) * betaOdd r k := by
        have hcast1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub h1r]
          norm_num
        have hcast2 : ((r - 1 - 1 : ℕ) : ℝ) = (r : ℝ) - 2 := by
          rw [hsub2, Nat.cast_sub hr2]
          norm_num
        rw [hcast1, hcast2]
        ring
      rw [h1, h2, cos_r_mul_betaOdd hr2 k] at hprod
      have hprod' := congrArg (fun x ↦ (-1 : ℝ) ^ (r - 1) * x) hprod
      simp only [mul_add] at hprod'
      linarith
    · by_cases hjlast : jv + 1 = r
      · have hjv_eq : jv = r - 1 := by omega
        subst hjv_eq
        let jm1 : Fin r := ⟨r - 2, by omega⟩
        let jl : Fin r := ⟨r - 1, by omega⟩
        have hsum : (∑ l : Fin r,
            (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ jl l * wOdd r k l) =
            wOdd r k jm1 + 2 * wOdd r k jl := by
          have hpair : (∑ l : Fin r,
              (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ jl l * wOdd r k l) =
              ∑ l ∈ ({jm1, jl} : Finset (Fin r)),
                (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ jl l * wOdd r k l := by
            refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
            intro l _ hl
            have hl_lt := l.isLt
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, jm1, jl] at hl
            rw [tridiagOdd_entry_zero hr jl l (by simp [Fin.ext_iff, jl]; omega)
              (by simp [jl]; omega) (by simp [jl]; omega), zero_mul]
          rw [hpair, Finset.sum_pair (by simp [Fin.ext_iff, jm1, jl]; omega)]
          have hm1 : (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ jl jm1 = 1 :=
            tridiagOdd_entry_sub hr jl jm1 (by simp [jl, jm1]; omega)
          have ml : (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ jl jl = 2 := by
            rw [tridiagOdd_entry_diag hr jl]
            have h2 : (jl : ℕ) ≠ 0 := by simp [jl]; omega
            simp [hr1, h2]
          rw [hm1, ml]
          ring
        rw [hsum]
        have hjm1 : wOdd r k jm1 = -2 * Real.cos (betaOdd r k) := by
          simp only [wOdd_def, jm1]
          have hsub : r - 1 - (r - 2) = 1 := by omega
          have hne : ¬ (r - 2 + 1 = r) := by omega
          simp [hsub, hne]
        have hjl : wOdd r k jl = 1 := by
          simp [wOdd_def, jl, hjlast]
        rw [hjm1, hjl]
        simp only [muOdd_def]
        ring
      · have hjmid : 0 < jv ∧ jv + 1 < r := by omega
        let jc : Fin r := ⟨jv, hjv⟩
        let jm1 : Fin r := ⟨jv - 1, by omega⟩
        let jp1 : Fin r := ⟨jv + 1, by omega⟩
        have hsum : (∑ l : Fin r,
            (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ jc l * wOdd r k l) =
            wOdd r k jm1 + 2 * wOdd r k jc +
              (if jv + 2 = r then 2 else 1) * wOdd r k jp1 := by
          have htriple : (∑ l : Fin r,
              (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ jc l * wOdd r k l) =
              ∑ l ∈ ({jm1, jc, jp1} : Finset (Fin r)),
                (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ jc l * wOdd r k l := by
            refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
            intro l _ hl
            have hl_lt := l.isLt
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff,
              jc, jm1, jp1] at hl
            rw [tridiagOdd_entry_zero hr jc l (by simp [Fin.ext_iff, jc]; omega)
              (by simp [jc]; omega) (by simp [jc]; omega), zero_mul]
          rw [htriple, Finset.sum_insert (by simp [Fin.ext_iff, jc, jm1, jp1]; omega),
            Finset.sum_pair (by simp [Fin.ext_iff, jc, jp1])]
          have hm1 : (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ jc jm1 = 1 :=
            tridiagOdd_entry_sub hr jc jm1 (by simp [jc, jm1]; omega)
          have hm0 : (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ jc jc = 2 := by
            rw [tridiagOdd_entry_diag hr jc]
            have h2 : (jc : ℕ) ≠ 0 := by simp [jc]; omega
            simp [hr1, h2]
          have hp1 : (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)ᵀ jc jp1 =
              if jv + 2 = r then 2 else 1 :=
            tridiagOdd_entry_sup hr jc jp1 (by simp [jc, jp1])
          rw [hm1, hm0, hp1]
          ring
        rw [hsum]
        let m := r - 1 - jv
        have hm1 : 1 ≤ m := by omega
        have h_jm1 : r - 1 - (jm1 : ℕ) = m + 1 := by simp [jm1, m]; omega
        have h_jp1 : r - 1 - (jp1 : ℕ) = m - 1 := by simp [jp1, m]; omega
        have hwm1 : wOdd r k jm1 =
            (-1 : ℝ) ^ (m + 1) * (2 * Real.cos (((m + 1 : ℕ) : ℝ) * betaOdd r k)) := by
          simp only [wOdd_def, jm1, h_jm1]
          have hne : ¬ (jv - 1 + 1 = r) := by omega
          simp [hne]
        have wm0 : wOdd r k jc =
            (-1 : ℝ) ^ m * (2 * Real.cos ((m : ℝ) * betaOdd r k)) := by
          simp only [wOdd_def, jc, hjlast, ↓reduceIte]
          rfl
        have hwp1 : (if jv + 2 = r then 2 else 1) * wOdd r k jp1 =
            (-1 : ℝ) ^ (m - 1) * (2 * Real.cos (((m - 1 : ℕ) : ℝ) * betaOdd r k)) := by
          simp only [wOdd_def, jp1, h_jp1]
          split_ifs with h2
          · have hm_eq : m - 1 = 0 := by omega
            simp [hm_eq]
          · simp
        rw [hwm1, wm0, hwp1]
        simp only [muOdd_def]
        have hp_succ : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
        have hp_pred : (-1 : ℝ) ^ (m - 1) = -((-1 : ℝ) ^ m) := by
          have hm_eq : m = (m - 1) + 1 := by omega
          conv_rhs => rw [hm_eq, pow_succ]
          ring
        have hprod := Real.two_mul_cos_mul_cos ((m : ℝ) * betaOdd r k) (betaOdd r k)
        have h1 : (m : ℝ) * betaOdd r k + betaOdd r k = (((m + 1 : ℕ) : ℝ) * betaOdd r k) := by
          push_cast
          ring
        have h2 : (m : ℝ) * betaOdd r k - betaOdd r k = (((m - 1 : ℕ) : ℝ) * betaOdd r k) := by
          have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub hm1]
            norm_num
          rw [hcast]
          ring
        rw [h1, h2] at hprod
        have hprod' := congrArg (fun x ↦ (-1 : ℝ) ^ m * x) hprod
        simp only [mul_add] at hprod'
        rw [hp_succ, hp_pred]
        linarith

end EigenOdd

/-! ### 2. Lemma 3.8, Errata Witness at `k = 0`, and Corollary 3.9 -/

section Lemma38AndCor39

/-- Errata witness for the proof of Lemma 3.8 (`arXiv:2411.17737`, line 901): at `k = 0`
(1-indexed `k = 1`), `β_0 = 0` and `sin β_0 = 0`, contradicting the proof's claim that
`β_k ∈ (0, π)` and `sin β_k ≠ 0` for all `k`. -/
theorem errata_lem_3_8_beta_zero :
    betaOdd 2 ⟨0, by decide⟩ = 0 ∧ Real.sin (betaOdd 2 ⟨0, by decide⟩) = 0 := by
  simp [betaOdd_def]

private lemma cos_half_mul_wOdd_sum {r : ℕ} (hr : 1 ≤ r) (β : ℝ) :
    Real.cos (β / 2) *
        ∑ j : Fin r, (-1 : ℝ) ^ (r - 1 - (j : ℕ)) *
          (if (j : ℕ) + 1 = r then 1 else 2 * Real.cos (((r - 1 - (j : ℕ) : ℕ) : ℝ) * β)) =
      (-1 : ℝ) ^ (r - 1) * Real.cos (((2 * (r : ℝ) - 1) / 2) * β) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  induction s with
  | zero =>
    simp
    ring_nf
  | succ s ih =>
    rw [Fin.sum_univ_succ]
    have hhead : s + 1 + 1 - 1 - ((0 : Fin (s + 1 + 1)) : ℕ) = s + 1 := by simp
    have hne : ¬ (((0 : Fin (s + 1 + 1)) : ℕ) + 1 = s + 1 + 1) := by simp
    have htail : ∀ j : Fin (s + 1),
        s + 1 + 1 - 1 - (j.succ : ℕ) = s + 1 - 1 - (j : ℕ) := by
      intro j
      simp
    have htail_if : ∀ j : Fin (s + 1),
        ((j.succ : ℕ) + 1 = s + 1 + 1) ↔ ((j : ℕ) + 1 = s + 1) := by
      intro j
      simp
    simp only [hhead, hne, ↓reduceIte, htail, htail_if, mul_add]
    rw [ih (by omega)]
    have hprod := Real.two_mul_cos_mul_cos (((s + 1 : ℕ) : ℝ) * β) (β / 2)
    have h1 : ((s + 1 : ℕ) : ℝ) * β + β / 2 = ((2 * ((s + 1 + 1 : ℕ) : ℝ) - 1) / 2) * β := by
      push_cast
      ring
    have h2 : ((s + 1 : ℕ) : ℝ) * β - β / 2 = ((2 * ((s + 1 : ℕ) : ℝ) - 1) / 2) * β := by
      push_cast
      ring
    rw [h1, h2] at hprod
    have hpow : (-1 : ℝ) ^ (s + 1) = -((-1 : ℝ) ^ s) := by rw [pow_succ]; ring
    simp only [Nat.add_sub_cancel]
    calc
      Real.cos (β / 2) * ((-1 : ℝ) ^ (s + 1) * (2 * Real.cos (((s + 1 : ℕ) : ℝ) * β))) +
          (-1 : ℝ) ^ s * Real.cos ((2 * ((s + 1 : ℕ) : ℝ) - 1) / 2 * β)
          = (-1 : ℝ) ^ s * Real.cos ((2 * ((s + 1 : ℕ) : ℝ) - 1) / 2 * β) -
              (-1 : ℝ) ^ s * (2 * Real.cos (((s + 1 : ℕ) : ℝ) * β) * Real.cos (β / 2)) := by
            rw [hpow]
            ring
      _ = (-1 : ℝ) ^ (s + 1) * Real.cos ((2 * ((s + 1 + 1 : ℕ) : ℝ) - 1) / 2 * β) := by
            rw [hprod, hpow]
            ring

/-- Exact inner product `e_rᵀ w_k = (-1)^(r - 1) cos(k π) / cos(β_k / 2)` (Lemma 3.8). -/
theorem lem_3_8_dotProduct {r : ℕ} (hr : 1 ≤ r) (k : Fin r) :
    dotProduct (1 : Fin r → ℝ) (wOdd r k) =
      (-1 : ℝ) ^ (r - 1) * Real.cos ((k : ℝ) * Real.pi) / Real.cos (betaOdd r k / 2) := by
  have hsum := cos_half_mul_wOdd_sum hr (betaOdd r k)
  rw [half_two_mul_sub_one_mul_betaOdd hr k] at hsum
  have hdot : dotProduct (1 : Fin r → ℝ) (wOdd r k) =
      ∑ j : Fin r, (-1 : ℝ) ^ (r - 1 - (j : ℕ)) *
        (if (j : ℕ) + 1 = r then 1
         else 2 * Real.cos (((r - 1 - (j : ℕ) : ℕ) : ℝ) * betaOdd r k)) := by
    simp [dotProduct, wOdd_def]
  rw [hdot, eq_div_iff (cos_half_betaOdd_ne_zero hr k), mul_comm]
  exact hsum

/-- **Lemma 3.8 (product formula)** (`arXiv:2411.17737`): for `1 ≤ r`,
`∏_{k=0}^{r-1} e_rᵀ w_k = (-1)^(r / 2) * 2^(r - 1)`. -/
theorem lem_3_8_prod_dotProduct {r : ℕ} (hr : 1 ≤ r) :
    ∏ k : Fin r, dotProduct (1 : Fin r → ℝ) (wOdd r k) =
      (-1 : ℝ) ^ (r / 2) * (2 : ℝ) ^ (r - 1) := by
  simp_rw [lem_3_8_dotProduct hr]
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
  have hnum : ∏ k : Fin r, Real.cos ((k : ℝ) * Real.pi) = (-1 : ℝ) ^ (r / 2) :=
    prod_cos_fin_mul_pi r
  have hden : ∏ k : Fin r, Real.cos (betaOdd r k / 2) = (1 / 2 : ℝ) ^ (r - 1) := by
    have harg : ∀ k : Fin r,
        betaOdd r k / 2 = ((k : ℝ) * Real.pi) / (2 * (r : ℝ) - 1) := by
      intro k
      rw [betaOdd_def]
      ring
    simp_rw [harg]
    exact prod_cos_fin_div_two_mul_sub_one hr
  rw [hsign, one_mul, hnum, hden, one_div, inv_pow, div_inv_eq_mul]

/-- Eigenvector matrix `[w_0, ..., w_{r-1}]` whose columns are the eigenvectors `wOdd r k`. -/
noncomputable def eigenvectorMatrixOdd (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ wOdd r j i

/-- **Proposition 3.10 (eigenvector determinant)** (`arXiv:2411.17737`):
`det [w_0, ..., w_{r-1}] = (-1)^(r / 2) * ∏_{k < j} (μ_j - μ_k)`. -/
theorem prop_3_10_det_eigenvectorMatrix_odd {r : ℕ} (hr : 1 ≤ r) :
    (eigenvectorMatrixOdd r).det =
      (-1 : ℝ) ^ (r / 2) *
        ∏ k : Fin r, ∏ j ∈ Finset.Ioi k, (muOdd r j - muOdd r k) := by
  let L : Matrix (Fin r) (Fin r) ℝ := diagonal fun i ↦ (-1 : ℝ) ^ (r - 1 - (i : ℕ))
  let C : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun m j ↦
    if (m : ℕ) = r - 1 then 1 else 2 * Real.cos (((r - 1 - (m : ℕ) : ℕ) : ℝ) * betaOdd r j)
  have hfac : eigenvectorMatrixOdd r = L * C := by
    ext i j
    have hi : (i : ℕ) + 1 = r ↔ (i : ℕ) = r - 1 := by omega
    simp [eigenvectorMatrixOdd, Matrix.diagonal_mul, L, C, wOdd_def, hi]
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
    rw [Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, hsum_idx]
  have hC_det : C.det =
      (-1 : ℝ) ^ (r / 2) *
        ∏ k : Fin r, ∏ j ∈ Finset.Ioi k,
          (2 * Real.cos (betaOdd r j) - 2 * Real.cos (betaOdd r k)) := by
    let Mcos : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun (s j : Fin r) ↦
      if (s : ℕ) = 0 then 1 else 2 * Real.cos ((s : ℝ) * betaOdd r j)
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
        (2 * Real.cos (betaOdd r j) - 2 * Real.cos (betaOdd r k)) =
      ∏ k : Fin r, ∏ j ∈ Finset.Ioi k, (muOdd r j - muOdd r k) := by
    rw [← hsum_idx, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hcard : (Finset.Ioi k).card = r - 1 - (k : ℕ) := by
      rw [Fin.card_Ioi]
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [muOdd_def]
    ring
  calc
    (-1 : ℝ) ^ (r * (r - 1) / 2) *
        ((-1 : ℝ) ^ (r / 2) *
          ∏ k : Fin r, ∏ j ∈ Finset.Ioi k,
            (2 * Real.cos (betaOdd r j) - 2 * Real.cos (betaOdd r k)))
        = (-1 : ℝ) ^ (r / 2) *
            ((-1 : ℝ) ^ (r * (r - 1) / 2) *
              ∏ k : Fin r, ∏ j ∈ Finset.Ioi k,
                (2 * Real.cos (betaOdd r j) - 2 * Real.cos (betaOdd r k))) := by ring
    _ = (-1 : ℝ) ^ (r / 2) *
          ∏ k : Fin r, ∏ j ∈ Finset.Ioi k, (muOdd r j - muOdd r k) := by rw [hflip]

private lemma det_eigenvectorMatrixOdd_ne_zero {r : ℕ} (hr : 1 ≤ r) :
    (eigenvectorMatrixOdd r).det ≠ 0 := by
  rw [prop_3_10_det_eigenvectorMatrix_odd hr]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hkj : k < j := Finset.mem_Ioi.mp hj
  have hlt := cos_betaOdd_strictAnti hr hkj
  simp only [muOdd_def]
  linarith

/-- **Lemma 3.8 (rank formula)** (`arXiv:2411.17737`): for `1 ≤ r`,
`rank W(B₂ + overline{D(A_{2r-1})}) = r`. -/
theorem lem_3_8_rank_walkMatrix {r : ℕ} (hr : 1 ≤ r) :
    (walkMatrix (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)).rank = r := by
  rw [rank_walkMatrix_of_eigenvectors _ (wOdd r) (muOdd r)
    (prop_3_7_eigenvector hr) (det_eigenvectorMatrixOdd_ne_zero hr)
    (muOdd_injective hr)]
  have hall : (Finset.univ.filter fun j : Fin r ↦
      dotProduct (1 : Fin r → ℝ) (wOdd r j) ≠ 0) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [lem_3_8_dotProduct hr]
    refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
      (cos_half_betaOdd_ne_zero hr j)
    rw [Real.cos_nat_mul_pi]
    exact pow_ne_zero _ (by norm_num)
  rw [hall, Finset.card_univ, Fintype.card_fin]

/-- **Corollary 3.9** (`arXiv:2411.17737`): for any odd `n = 2 * r - 1` (`1 ≤ r`),
`rank W_Q(A_{2r-1}) = ⌈(2r - 1) / 2⌉`. -/
theorem cor_3_9_rank_qWalkMatrix_odd {r : ℕ} (hr : 1 ≤ r) :
    (qWalkMatrix (pathGraph (2 * r - 1)) ℝ).rank = halfCeil (2 * r - 1) := by
  rw [rank_qWalkMatrix_pathGraph_eq_leading]
  have hre : (leadingQWalkMatrix (2 * r - 1) ℝ).rank = (leadingQWalkMatrixOdd hr ℝ).rank := by
    rw [leadingQWalkMatrixOdd_def, Matrix.rank_reindex]
  rw [hre, leadingQWalkMatrix_odd_eq hr, lem_3_8_rank_walkMatrix hr, halfCeil_two_mul_sub_one hr]

end Lemma38AndCor39

/-! ### 3. Proposition 3.10 and Corollary 3.11 -/

section Prop310AndCor311

/-- **Proposition 3.10** (`arXiv:2411.17737`): for `1 ≤ r`,
`det W(B₂ + overline{D(A_{2r-1})}) = 2^(r - 1)`. -/
theorem prop_3_10_det_walkMatrix_odd {r : ℕ} (hr : 1 ≤ r) :
    (walkMatrix (divisorMatrix2 r ℝ + leadingDegMatrixOdd hr ℝ)).det = (2 : ℝ) ^ (r - 1) := by
  rw [det_walkMatrix_of_eigenvectors _ (wOdd r) (muOdd r)
    (prop_3_7_eigenvector hr) (det_eigenvectorMatrixOdd_ne_zero hr)]
  change ((∏ k : Fin r, ∏ j ∈ Finset.Ioi k, (muOdd r j - muOdd r k)) *
      ∏ j : Fin r, dotProduct (1 : Fin r → ℝ) (wOdd r j)) /
    (eigenvectorMatrixOdd r).det = (2 : ℝ) ^ (r - 1)
  have hdet_ne : (eigenvectorMatrixOdd r).det ≠ 0 := det_eigenvectorMatrixOdd_ne_zero hr
  rw [div_eq_iff hdet_ne, lem_3_8_prod_dotProduct hr, prop_3_10_det_eigenvectorMatrix_odd hr]
  ring

/-- Integer determinant of the leading `r × r` submatrix `overline{W_Q(A_{2r-1})}` for `1 ≤ r`. -/
theorem leadingQWalkMatrix_odd_det {r : ℕ} (hr : 1 ≤ r) :
    (leadingQWalkMatrix (2 * r - 1) ℤ).det = (2 : ℤ) ^ (r - 1) := by
  have hreal : ((leadingQWalkMatrix (2 * r - 1) ℤ).det : ℝ) = (((2 : ℤ) ^ (r - 1) : ℤ) : ℝ) := by
    have hmap : ((leadingQWalkMatrix (2 * r - 1) ℤ).map (Int.castRingHom ℝ)).det =
        ((leadingQWalkMatrix (2 * r - 1) ℤ).det : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) (leadingQWalkMatrix (2 * r - 1) ℤ)).symm
    rw [← hmap, leadingQWalkMatrix_map]
    have hre : (leadingQWalkMatrix (2 * r - 1) ℝ).det = (leadingQWalkMatrixOdd hr ℝ).det := by
      rw [leadingQWalkMatrixOdd_def, Matrix.det_reindex_self]
    rw [hre, leadingQWalkMatrix_odd_eq hr, prop_3_10_det_walkMatrix_odd hr]
    push_cast
    rfl
  exact Int.cast_injective hreal

/-- **Corollary 3.11** (`arXiv:2411.17737`): for odd `n = 2 * r - 1` (`1 ≤ r`), `W_Q(A_{2r-1})` is
unimodularly equivalent over `ℤ` to `diag(1, 2, ..., 2, 0, ..., 0)` with `r = ⌈(2r - 1) / 2⌉`
nonzero entries. -/
theorem cor_3_11_snf_odd {r : ℕ} (hr : 1 ≤ r) :
    ∃ U V : Matrix (Fin (2 * r - 1)) (Fin (2 * r - 1)) ℤ,
      U.det = 1 ∧ V.det = 1 ∧
        U * qWalkMatrix (pathGraph (2 * r - 1)) ℤ * V =
          Matrix.diagonal (snfDiagOneTwos (2 * r - 1) (halfCeil (2 * r - 1))) := by
  refine exists_gl_equiv_qWalkMatrix_snfDiagOneTwos_of_leading_det (by omega : 1 ≤ 2 * r - 1) ?_
  rw [leadingQWalkMatrix_odd_det hr, halfCeil_two_mul_sub_one hr]

end Prop310AndCor311

end Papers.arxiv_2411_17737
