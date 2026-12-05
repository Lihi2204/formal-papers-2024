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

public import Papers.arxiv_2406_17833.CodimTwo
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Classification of Codimension-2 Upper-Triangular Regular Subalgebras up to Conjugacy

This module completes Section 4.2 of `arXiv:2406.17833`: it computes the lower central series
action spaces and column/row ranks of `nilpN i j`, `nilpNR i`, and `nilpNC i`, constructs the
explicit signed-permutation conjugacies $\mathcal{N}_{C_i} \sim \mathcal{N}_{i,i+1} \sim
\mathcal{N}_{R_i}$ and $N_{C_i} \sim N_{i,i+1} \sim N_{R_i}$, classifies all codimension-2 purely
nilpotent standard regular subalgebras, classifies the `algP i j` and `algM i j` families, and
establishes the complete $\mathrm{SL}(n, \mathbb C)$-conjugacy classification of all codimension-2
upper-triangular standard regular subalgebras of $\mathfrak{sl}(n, \mathbb C)$.

## Main declarations

* `leftActionSpace_lcsTerm_nilpN`, `rightActionSpace_lcsTerm_nilpN`: lower central series action
  spaces and column/row ranks of `nilpN i j` (Lemma `N-ij classification`).
* `isSLConjugate_nilpNC_nilpN_adj`, `isSLConjugate_nilpN_adj_nilpNR`,
  `isSLConjugate_nilpNC_nilpNR`, `isSLConjugate_algNC_algN_adj`, `isSLConjugate_algN_adj_algNR`,
  `isSLConjugate_algNC_algNR`: explicit signed-permutation conjugacies.
* `colRank_lcsTerm_nilpNR`, `rowRank_lcsTerm_nilpNC`: column and row ranks of `nilpNR i` and
  `nilpNC i` (Lemmas `R_i conjugation` and `C_i conjugation`).
* `isSLConjugate_nilpN_iff`, `isSLConjugate_nilpNR_iff`, `isSLConjugate_nilpNC_iff`,
  `isSLConjugate_nilpN_nilpNR_iff`, `isSLConjugate_nilpN_nilpNC_iff`,
  `isSLConjugate_nilpNR_nilpNC_iff`, `isStdRegular_nilpotent_codim_two_iff`,
  `codimTwo_nilpotent_conjugacy_classification`: complete nilpotent conjugacy classification
  (Lemma `nilpotent classification 2 dimension less`).
* `isSLConjugate_algP_iff`, `isSLConjugate_algM_iff`, `isSLConjugate_algN_iff`,
  `finsetCodimTwoReps`, `card_finsetCodimTwoReps`, `codimTwo_conjugacy_classification`: complete
  conjugacy classification of all codimension-2 standard regular subalgebras (Lemmas
  `classification of p_ij`, `classification of m_ij`, and Theorem `complete class of subalgebras
  of 2 dimension less`).

## Source correspondence

Corresponds to Lemmas `N-ij classification`, `R_i conjugation`, `C_i conjugation`, `nilpotent
classification 2 dimension less`, `classification of p_ij`, `classification of m_ij`, and Theorem
`complete class of subalgebras of 2 dimension less` (Section 4.2) of `arXiv:2406.17833`.

## Formalization notes

* In Lemmas `N-ij classification`, `R_i conjugation`, and `C_i conjugation`, the iterated star
  powers correspond to the lower central series `lcsTerm` rather than the derived series; moreover,
  conjugation by the adjacent transpositions sends the standard coordinate subspaces for
  `nilpN i (i + 1)` to coordinate-permuted subspaces of the same column/row rank for `nilpNR i`
  and `nilpNC i`.
* In Lemma `nilpotent classification 2 dimension less` and Theorem `complete class of subalgebras
  of 2 dimension less`, the listed singleton class $\{\mathcal{N}_{n-1,n}\}$ is out of range for
  $1 \le i < j \le n - 1$, and the product $\tau_{i+1,i+2}\tau_{i,i+1}$ is a 3-cycle rather than
  $\tau_{i,i+2}$ (transitivity of conjugacy still yields
  $\mathcal{N}_{C_i} \sim \mathcal{N}_{R_i}$). See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2406_17833

open LieAlgebra.SpecialLinear

public section

/-! ### Part A: Lower central series action spaces of `nilpN i j` (Lemma `N-ij classification`) -/

private def stepNFst {n : ℕ} (i j : Fin (n - 1)) (t : ℕ) : ℕ :=
  if t ≤ 1 then 0 else if t - 2 = i.val ∨ t - 2 = j.val then t - 2 else t - 1

private def stepNSnd {n : ℕ} (i j : Fin (n - 1)) (s : ℕ) : ℕ :=
  if s = i.val ∨ s = j.val then s + 2 else s + 1

private lemma pair_ne_of_gap_ne' {n : ℕ} {a b c d : Fin n}
    (h : b.val - a.val ≠ d.val - c.val) : (a, b) ≠ (c, d) := by
  intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h rfl

private lemma pairsN_preimage_prefix {n : ℕ} (i j : Fin (n - 1)) {t : ℕ} (ht : t ≤ n) (a : Fin n) :
    (∃ m : Fin n, (a, m) ∈ pairsN i j ∧ m.val < t) ↔ a.val < stepNFst i j t := by
  simp only [mem_pairsN_iff, stepNFst]
  by_cases h1 : t ≤ 1
  · simp only [h1, ↓reduceIte, Nat.not_lt_zero, iff_false, not_exists]
    intro m ⟨⟨ham, _, _⟩, hm⟩
    have : a.val < m.val := ham; omega
  · simp only [h1, ↓reduceIte]
    split_ifs with hhit
    · constructor
      · rintro ⟨m, ⟨ham, hni, hnj⟩, hm⟩
        have hlt : a.val < m.val := ham
        by_contra hge
        rcases hhit with hi_eq | hj_eq
        · exact hni (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))
        · exact hnj (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))
      · intro ha
        refine ⟨⟨a.val + 2, by omega⟩, ⟨by simp [Fin.lt_def],
          pair_ne_of_gap_ne' (by simp), pair_ne_of_gap_ne' (by simp)⟩,
          by dsimp; omega⟩
    · push Not at hhit
      constructor
      · rintro ⟨m, ⟨ham, _, _⟩, hm⟩
        have : a.val < m.val := ham; omega
      · intro ha
        by_cases ha2 : a.val < t - 2
        · refine ⟨⟨a.val + 2, by omega⟩, ⟨by simp [Fin.lt_def],
            pair_ne_of_gap_ne' (by simp), pair_ne_of_gap_ne' (by simp)⟩,
            by dsimp; omega⟩
        · refine ⟨⟨a.val + 1, by omega⟩, ⟨by simp [Fin.lt_def], ?_, ?_⟩, by dsimp; omega⟩
          · intro h
            have hv1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h
            simp only [idxCast_val] at hv1; omega
          · intro h
            have hv1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h
            simp only [idxCast_val] at hv1; omega

private lemma stepNFst_le {n : ℕ} (i j : Fin (n - 1)) (t : ℕ) : stepNFst i j t ≤ t := by
  simp only [stepNFst]; split_ifs <;> omega

private lemma stepNFst_iter_le {n : ℕ} (i j : Fin (n - 1)) (k : ℕ) :
    (stepNFst i j)^[k] n ≤ n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (stepNFst_le i j _) ih

private lemma image_fst_supportPow_pairsN {n : ℕ} (i j : Fin (n - 1)) (k : ℕ) :
    (supportPow (pairsN i j) k).image Prod.fst =
      Finset.univ.filter fun a : Fin n ↦ a.val < (stepNFst i j)^[k + 1] n := by
  induction k with
  | zero =>
    ext a
    simp only [supportPow_zero, Finset.mem_image, Prod.exists, Finset.mem_filter,
      Finset.mem_univ, true_and, zero_add, Function.iterate_one]
    rw [← pairsN_preimage_prefix i j (le_refl n) a]
    exact ⟨fun ⟨x, m, hxm, hx⟩ ↦ ⟨m, hx ▸ hxm, m.isLt⟩, fun ⟨m, ham, _⟩ ↦ ⟨a, m, ham, rfl⟩⟩
  | succ k ih =>
    ext a
    rw [mem_image_fst_supportPow_succ (pairsN_subset_upperPairs i j) (isTransClosed_pairsN i j) k a,
      ih]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [pairsN_preimage_prefix i j (stepNFst_iter_le i j (k + 1)) a,
      Function.iterate_succ_apply' (stepNFst i j) (k + 1) n]

private lemma stepNFst_iter_of_gt {n : ℕ} {i j : Fin (n - 1)} (hij : i < j) :
    ∀ r : ℕ, j.val + r + 1 < n → (stepNFst i j)^[r] n = n - r
  | 0, _ => by simp
  | r + 1, hr => by
    have hij' : i.val < j.val := hij
    rw [Function.iterate_succ_apply', stepNFst_iter_of_gt hij r (by omega)]
    simp only [stepNFst]
    have h1 : ¬(n - r ≤ 1) := by omega
    have h2 : ¬(n - r - 2 = i.val ∨ n - r - 2 = j.val) := by omega
    simp only [h1, h2, ↓reduceIte]; omega

private lemma pairsN_postimage_suffix {n : ℕ} (i j : Fin (n - 1)) (s : ℕ) (b : Fin n) :
    (∃ m : Fin n, s ≤ m.val ∧ (m, b) ∈ pairsN i j) ↔ stepNSnd i j s ≤ b.val := by
  simp only [mem_pairsN_iff, stepNSnd]
  split_ifs with hhit
  · constructor
    · rintro ⟨m, hm, hmb, hni, hnj⟩
      have hlt : m.val < b.val := hmb
      by_contra hlt2
      rcases hhit with hi_eq | hj_eq
      · exact hni (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))
      · exact hnj (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))
    · intro hb
      have hblt : b.val < n := b.isLt
      refine ⟨⟨b.val - 2, by omega⟩, by dsimp; omega, by simp [Fin.lt_def]; omega,
        pair_ne_of_gap_ne' (by simp; omega), pair_ne_of_gap_ne' (by simp; omega)⟩
  · push Not at hhit
    constructor
    · rintro ⟨m, hm, hmb, _, _⟩
      have : m.val < b.val := hmb; omega
    · intro hb
      have hblt : b.val < n := b.isLt
      by_cases hb2 : s + 2 ≤ b.val
      · refine ⟨⟨b.val - 2, by omega⟩, by dsimp; omega, by simp [Fin.lt_def]; omega,
          pair_ne_of_gap_ne' (by simp; omega), pair_ne_of_gap_ne' (by simp; omega)⟩
      · refine ⟨⟨s, by omega⟩, by dsimp; omega, by simp [Fin.lt_def]; omega, ?_, ?_⟩
        · intro h
          have hv1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h
          simp only [idxCast_val] at hv1; omega
        · intro h
          have hv1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h
          simp only [idxCast_val] at hv1; omega

private lemma image_snd_supportPow_pairsN {n : ℕ} (i j : Fin (n - 1)) (k : ℕ) :
    (supportPow (pairsN i j) k).image Prod.snd =
      Finset.univ.filter fun b : Fin n ↦ (stepNSnd i j)^[k + 1] 0 ≤ b.val := by
  induction k with
  | zero =>
    ext b
    simp only [supportPow_zero, Finset.mem_image, Prod.exists, Finset.mem_filter,
      Finset.mem_univ, true_and, zero_add, Function.iterate_one]
    rw [← pairsN_postimage_suffix i j 0 b]
    exact ⟨fun ⟨m, x, hmx, hx⟩ ↦ ⟨m, Nat.zero_le _, hx ▸ hmx⟩,
      fun ⟨m, _, hmb⟩ ↦ ⟨m, b, hmb, rfl⟩⟩
  | succ k ih =>
    ext b
    rw [mem_image_snd_supportPow_succ (pairsN_subset_upperPairs i j) (isTransClosed_pairsN i j) k b,
      ih]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [pairsN_postimage_suffix i j ((stepNSnd i j)^[k + 1] 0) b,
      Function.iterate_succ_apply' (stepNSnd i j) (k + 1) 0]

private lemma stepNSnd_iter_of_lt {n : ℕ} {i j : Fin (n - 1)} (hij : i < j) :
    ∀ r : ℕ, r ≤ i.val → (stepNSnd i j)^[r] 0 = r
  | 0, _ => by simp
  | r + 1, hr => by
    have hij' : i.val < j.val := hij
    rw [Function.iterate_succ_apply', stepNSnd_iter_of_lt hij r (by omega)]
    simp only [stepNSnd]
    have hnot : ¬(r = i.val ∨ r = j.val) := by omega
    simp only [hnot, ↓reduceIte]

/-- Lemma `N-ij classification`, part (i): at lower central series index `n - j - 2`, `nilpN i j`
(`i < j`) has left-action space `coordSubspace n j` (column rank `j`), whereas every `nilpN k l`
(`k < l < j`) has left-action space `coordSubspace n (j + 1)` (column rank `j + 1`). -/
theorem leftActionSpace_lcsTerm_nilpN {n : ℕ} {i j : Fin (n - 1)} (hij : i < j) :
    leftActionSpace (lcsTerm (nilpN i j) (n - j.val - 2)) = coordSubspace n j.val ∧
      colRank (lcsTerm (nilpN i j) (n - j.val - 2)) = j.val ∧
      ∀ k l : Fin (n - 1), k < l → l < j →
        leftActionSpace (lcsTerm (nilpN k l) (n - j.val - 2)) = coordSubspace n (j.val + 1) ∧
        colRank (lcsTerm (nilpN k l) (n - j.val - 2)) = j.val + 1 := by
  have hj : j.val < n - 1 := j.isLt
  have hij' : i.val < j.val := hij
  have hstep_ij : (stepNFst i j)^[n - j.val - 2 + 1] n = j.val := by
    rw [Function.iterate_succ_apply', stepNFst_iter_of_gt hij (n - j.val - 2) (by omega)]
    simp only [stepNFst]
    have h1 : ¬(n - (n - j.val - 2) ≤ 1) := by omega
    have h2 : n - (n - j.val - 2) - 2 = i.val ∨ n - (n - j.val - 2) - 2 = j.val :=
      Or.inr (by omega)
    simp only [h1, h2, ↓reduceIte]; omega
  have h1 : leftActionSpace (lcsTerm (nilpN i j) (n - j.val - 2)) = coordSubspace n j.val := by
    rw [nilpN_def, leftActionSpace_lcsTerm_mkStdRegular_nilpotent _ (pairsN_subset_upperPairs i j)
      (isTransClosed_pairsN i j), image_fst_supportPow_pairsN, hstep_ij,
      coordSubspace_eq_coordSupportSubspace]
  have h2 : colRank (lcsTerm (nilpN i j) (n - j.val - 2)) = j.val := by
    rw [colRank_def, h1, finrank_coordSubspace]; omega
  refine ⟨h1, h2, fun k l hkl hlj ↦ ?_⟩
  have hlj' : l.val < j.val := hlj
  have hstep_kl : (stepNFst k l)^[n - j.val - 2 + 1] n = j.val + 1 := by
    rw [stepNFst_iter_of_gt hkl (n - j.val - 2 + 1) (by omega)]; omega
  have h3 : leftActionSpace (lcsTerm (nilpN k l) (n - j.val - 2)) =
      coordSubspace n (j.val + 1) := by
    rw [nilpN_def, leftActionSpace_lcsTerm_mkStdRegular_nilpotent _ (pairsN_subset_upperPairs k l)
      (isTransClosed_pairsN k l), image_fst_supportPow_pairsN, hstep_kl,
      coordSubspace_eq_coordSupportSubspace]
  have h4 : colRank (lcsTerm (nilpN k l) (n - j.val - 2)) = j.val + 1 := by
    rw [colRank_def, h3, finrank_coordSubspace]; omega
  exact ⟨h3, h4⟩

/-- Lemma `N-ij classification`, part (ii): at lower central series index `i`, `nilpN i j` (`i < j`)
has right-action space `rowCoordSubspace n (i + 2)` (row rank `n - (i + 2)`), whereas every
`nilpN k l` (`i < k < l`) has right-action space `rowCoordSubspace n (i + 1)` (row rank
`n - (i + 1)`). -/
theorem rightActionSpace_lcsTerm_nilpN {n : ℕ} {i j : Fin (n - 1)} (hij : i < j) :
    rightActionSpace (lcsTerm (nilpN i j) i.val) = rowCoordSubspace n (i.val + 2) ∧
      rowRank (lcsTerm (nilpN i j) i.val) = n - (i.val + 2) ∧
      ∀ k l : Fin (n - 1), k < l → i < k →
        rightActionSpace (lcsTerm (nilpN k l) i.val) = rowCoordSubspace n (i.val + 1) ∧
        rowRank (lcsTerm (nilpN k l) i.val) = n - (i.val + 1) := by
  have hstep_ij : (stepNSnd i j)^[i.val + 1] 0 = i.val + 2 := by
    rw [Function.iterate_succ_apply', stepNSnd_iter_of_lt hij i.val (le_refl _)]
    simp [stepNSnd]
  have h1 : rightActionSpace (lcsTerm (nilpN i j) i.val) = rowCoordSubspace n (i.val + 2) := by
    rw [nilpN_def, rightActionSpace_lcsTerm_mkStdRegular_nilpotent _ (pairsN_subset_upperPairs i j)
      (isTransClosed_pairsN i j), image_snd_supportPow_pairsN, hstep_ij,
      rowCoordSubspace_eq_coordSupportSubspace]
  have h2 : rowRank (lcsTerm (nilpN i j) i.val) = n - (i.val + 2) := by
    rw [rowRank_def, h1, finrank_rowCoordSubspace]
  refine ⟨h1, h2, fun k l hkl hik ↦ ?_⟩
  have hik' : i.val < k.val := hik
  have hstep_kl : (stepNSnd k l)^[i.val + 1] 0 = i.val + 1 :=
    stepNSnd_iter_of_lt hkl (i.val + 1) (by omega)
  have h3 : rightActionSpace (lcsTerm (nilpN k l) i.val) = rowCoordSubspace n (i.val + 1) := by
    rw [nilpN_def, rightActionSpace_lcsTerm_mkStdRegular_nilpotent _ (pairsN_subset_upperPairs k l)
      (isTransClosed_pairsN k l), image_snd_supportPow_pairsN, hstep_kl,
      rowCoordSubspace_eq_coordSupportSubspace]
  have h4 : rowRank (lcsTerm (nilpN k l) i.val) = n - (i.val + 1) := by
    rw [rowRank_def, h3, finrank_rowCoordSubspace]
  exact ⟨h3, h4⟩

/-! ### Part B: Explicit signed-permutation conjugacies and Lemmas `R_i`/`C_i` -/

private lemma isSLConjugate_mkStdRegular_of_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    {SE₁ SE₂ : Finset (Fin n × Fin n)} (hSE₁ : SE₁ ⊆ upperPairs n) (hSE₂ : SE₂ ⊆ upperPairs n)
    (hc₁ : IsTransClosed SE₁) (hc₂ : IsTransClosed SE₂) (hcard : SE₁.card = SE₂.card)
    (hmap : ∀ p ∈ SE₁, (σ p.1, σ p.2) ∈ SE₂)
    {SH : Finset (Fin (n - 1))} (hSH : SH = ∅ ∨ SH = Finset.univ) :
    IsSLConjugate (mkStdRegular SE₁ hc₁ SH) (mkStdRegular SE₂ hc₂ SH) := by
  rw [isSLConjugate_def]
  refine ⟨signedPermSL σ, ?_⟩
  have hle : (mkStdRegular SE₁ hc₁ SH).map (slConj (signedPermSL σ)).toLieHom ≤
      mkStdRegular SE₂ hc₂ SH := by
    rintro _ ⟨X, hX, rfl⟩
    have hXsub : X ∈ (mkStdRegular SE₁ hc₁ SH).toSubmodule := hX
    rw [mkStdRegular_toSubmodule_eq_span SE₁ hSE₁ hc₁ SH] at hXsub
    change slConj (signedPermSL σ) X ∈ (mkStdRegular SE₂ hc₂ SH).toSubmodule
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by
        rw [map_add]; exact (mkStdRegular SE₂ hc₂ SH).toSubmodule.add_mem ha hb)
      (fun c a _ ha ↦ by
        rw [map_smul]; exact (mkStdRegular SE₂ hc₂ SH).toSubmodule.smul_mem c ha) hXsub
    rintro _ (⟨⟨a, b⟩, hab, rfl⟩ | ⟨k, hk, rfl⟩)
    · have hlt : a < b := mem_upperPairs_iff.mp (hSE₁ hab)
      obtain ⟨c, _, hc_eq⟩ := slConj_signedPermSL_eMat σ (ne_of_lt hlt)
      rw [hc_eq]
      have hmem2 : (σ a, σ b) ∈ SE₂ := hmap (a, b) hab
      have hlt2 : σ a < σ b := mem_upperPairs_iff.mp (hSE₂ hmem2)
      exact (mkStdRegular SE₂ hc₂ SH).toSubmodule.smul_mem c
        ((eMat_mem_mkStdRegular_iff hlt2).mpr hmem2)
    · rcases hSH with rfl | rfl
      · exact absurd hk (Finset.notMem_empty k)
      · have hdiag : slConj (signedPermSL σ) (hSimple k) ∈ diagSL n := by
          rw [mem_diagSL_iff, slConj_signedPermSL_diag σ (hSimple_mem_diagSL k)]
          exact Matrix.isDiag_diagonal _
        change slConj (signedPermSL σ) (hSimple k) ∈ mkStdRegular SE₂ hc₂ Finset.univ
        rw [mem_mkStdRegular_iff]
        exact ⟨diagSL_le_upperSL n hdiag,
          fun p hp _ ↦ mem_diagSL_iff.mp hdiag (ne_of_lt (mem_upperPairs_iff.mp hp)),
          fun m hm ↦ absurd (Finset.mem_univ m) hm⟩
  apply LieSubalgebra.toSubmodule_injective
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 : Module.finrank ℂ
      ((mkStdRegular SE₁ hc₁ SH).map (slConj (signedPermSL σ)).toLieHom) =
      Module.finrank ℂ (mkStdRegular SE₁ hc₁ SH) :=
    (LieEquiv.lieSubalgebraMap _ (slConj (signedPermSL σ))).toLinearEquiv.finrank_eq.symm
  change Module.finrank ℂ ((mkStdRegular SE₁ hc₁ SH).map (slConj (signedPermSL σ)).toLieHom) =
    Module.finrank ℂ (mkStdRegular SE₂ hc₂ SH)
  rw [h1, finrank_mkStdRegular SE₁ hSE₁ hc₁ SH, finrank_mkStdRegular SE₂ hSE₂ hc₂ SH, hcard]

private lemma swap_adj_lt_of_ne {n : ℕ} (r : Fin (n - 1)) {a b : Fin n} (hab : a < b)
    (hne : ¬(a = idxCast r ∧ b = idxSucc r)) :
    Equiv.swap (idxCast r) (idxSucc r) a < Equiv.swap (idxCast r) (idxSucc r) b := by
  set p : Fin n := idxCast r
  set q : Fin n := idxSucc r
  have hab_lt : a.val < b.val := hab
  by_cases ha1 : a = p
  · subst ha1
    have hb1 : b ≠ p := ne_of_gt hab
    have hb2 : b ≠ q := fun h ↦ hne ⟨rfl, h⟩
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
    have hbq : b.val ≠ r.val + 1 := fun h ↦ hb2 (Fin.ext (by simp [q, h]))
    simp only [Fin.lt_def, p, q, idxCast_val, idxSucc_val] at hab_lt ⊢; omega
  · by_cases ha2 : a = q
    · subst ha2
      have hb1 : b ≠ p := fun h ↦ by
        subst h; simp only [p, q, idxCast_val, idxSucc_val] at hab_lt; omega
      have hb2 : b ≠ q := ne_of_gt hab
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
      simp only [Fin.lt_def, p, q, idxCast_val, idxSucc_val] at hab_lt ⊢; omega
    · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
      by_cases hb1 : b = p
      · subst hb1; rw [Equiv.swap_apply_left]
        simp only [Fin.lt_def, p, q, idxCast_val, idxSucc_val] at hab_lt ⊢; omega
      · by_cases hb2 : b = q
        · subst hb2; rw [Equiv.swap_apply_right]
          have hap : a.val ≠ r.val := fun h ↦ ha1 (Fin.ext (by simp [p, h]))
          simp only [Fin.lt_def, p, q, idxCast_val, idxSucc_val] at hab_lt ⊢; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2]; exact hab

private lemma swap_succ_maps_pairsNC_to_pairsN {n : ℕ} (i : Fin (n - 2)) :
    let σ := Equiv.swap (idxCast (idxSucc2 i)) (idxSucc (idxSucc2 i))
    ∀ p ∈ pairsNC i, (σ p.1, σ p.2) ∈ pairsN (idxCast2 i) (idxSucc2 i) := by
  intro σ ⟨a, b⟩ hab
  rw [mem_pairsNC_iff] at hab
  rw [mem_pairsN_iff]
  set p : Fin n := idxCast (idxSucc2 i)
  set q : Fin n := idxSucc (idxSucc2 i)
  have hab_lt : a.val < b.val := hab.1
  refine ⟨swap_adj_lt_of_ne (idxSucc2 i) hab.1 (fun h ↦ hab.2.2 (Prod.ext h.1 h.2)), ?_, ?_⟩
  · intro heq
    have ha' : a = idxCast (idxCast2 i) := by
      have h1 : σ a = idxCast (idxCast2 i) := (Prod.mk.inj heq).1
      have hfix : σ (idxCast (idxCast2 i)) = idxCast (idxCast2 i) := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h; have hv := congrArg Fin.val h; simp at hv
        · intro h; have hv := congrArg Fin.val h; simp at hv; omega
      exact σ.injective (h1.trans hfix.symm)
    have hb' : b = q := by
      have h2 : σ b = p := by
        have h2' := (Prod.mk.inj heq).2
        rwa [idxSucc_idxCast2] at h2'
      exact σ.injective (h2.trans (Equiv.swap_apply_right p q).symm)
    exact hab.2.1 (Prod.ext ha' hb')
  · intro heq
    have ha' : a = q := σ.injective ((Prod.mk.inj heq).1.trans (Equiv.swap_apply_right p q).symm)
    have hb' : b = p := σ.injective ((Prod.mk.inj heq).2.trans (Equiv.swap_apply_left p q).symm)
    rw [ha', hb'] at hab_lt
    simp only [p, q, idxCast_val, idxSucc_val] at hab_lt; omega

private lemma swap_cast_maps_pairsN_to_pairsNR {n : ℕ} (i : Fin (n - 2)) :
    let σ := Equiv.swap (idxCast (idxCast2 i)) (idxSucc (idxCast2 i))
    ∀ p ∈ pairsN (idxCast2 i) (idxSucc2 i), (σ p.1, σ p.2) ∈ pairsNR i := by
  intro σ ⟨a, b⟩ hab
  rw [mem_pairsN_iff] at hab
  rw [mem_pairsNR_iff]
  set p : Fin n := idxCast (idxCast2 i)
  set q : Fin n := idxSucc (idxCast2 i)
  have hab_lt : a.val < b.val := hab.1
  refine ⟨swap_adj_lt_of_ne (idxCast2 i) hab.1 (fun h ↦ hab.2.1 (Prod.ext h.1 h.2)), ?_, ?_⟩
  · intro heq
    have ha' : a = q := σ.injective ((Prod.mk.inj heq).1.trans (Equiv.swap_apply_right p q).symm)
    have hb' : b = p := σ.injective ((Prod.mk.inj heq).2.trans (Equiv.swap_apply_left p q).symm)
    rw [ha', hb'] at hab_lt
    simp only [p, q, idxCast_val, idxSucc_val] at hab_lt; omega
  · intro heq
    have ha' : a = q := σ.injective ((Prod.mk.inj heq).1.trans (Equiv.swap_apply_right p q).symm)
    have hb' : b = idxSucc (idxSucc2 i) := by
      have h2 : σ b = idxSucc (idxSucc2 i) := (Prod.mk.inj heq).2
      have hfix : σ (idxSucc (idxSucc2 i)) = idxSucc (idxSucc2 i) := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h; have hv := congrArg Fin.val h; simp at hv; omega
        · intro h; have hv := congrArg Fin.val h; simp at hv
      exact σ.injective (h2.trans hfix.symm)
    exact hab.2.2 (Prod.ext (by rw [ha', ← idxSucc_idxCast2]) hb')

/-- Explicit conjugacy $\mathcal{N}_{C_i} \sim \mathcal{N}_{i, i+1}$ via the signed transposition
swapping `i + 1` and `i + 2`. -/
theorem isSLConjugate_nilpNC_nilpN_adj {n : ℕ} (i : Fin (n - 2)) :
    IsSLConjugate (nilpNC i) (nilpN (idxCast2 i) (idxSucc2 i)) := by
  have hcard : (pairsNC i).card = (pairsN (idxCast2 i) (idxSucc2 i)).card := by
    rw [card_pairsNC, card_pairsN (ne_of_lt (idxCast2_lt_idxSucc2 i))]
  rw [nilpNC_def, nilpN_def]
  exact isSLConjugate_mkStdRegular_of_perm
    (Equiv.swap (idxCast (idxSucc2 i)) (idxSucc (idxSucc2 i)))
    (pairsNC_subset_upperPairs i) (pairsN_subset_upperPairs _ _)
    (isTransClosed_pairsNC i) (isTransClosed_pairsN _ _) hcard
    (swap_succ_maps_pairsNC_to_pairsN i) (Or.inl rfl)

/-- Explicit conjugacy $\mathcal{N}_{i, i+1} \sim \mathcal{N}_{R_i}$ via the signed transposition
swapping `i` and `i + 1`. -/
theorem isSLConjugate_nilpN_adj_nilpNR {n : ℕ} (i : Fin (n - 2)) :
    IsSLConjugate (nilpN (idxCast2 i) (idxSucc2 i)) (nilpNR i) := by
  have hcard : (pairsN (idxCast2 i) (idxSucc2 i)).card = (pairsNR i).card := by
    rw [card_pairsN (ne_of_lt (idxCast2_lt_idxSucc2 i)), card_pairsNR]
  rw [nilpN_def, nilpNR_def]
  exact isSLConjugate_mkStdRegular_of_perm
    (Equiv.swap (idxCast (idxCast2 i)) (idxSucc (idxCast2 i)))
    (pairsN_subset_upperPairs _ _) (pairsNR_subset_upperPairs i)
    (isTransClosed_pairsN _ _) (isTransClosed_pairsNR i) hcard
    (swap_cast_maps_pairsN_to_pairsNR i) (Or.inl rfl)

/-- Explicit conjugacy $\mathcal{N}_{C_i} \sim \mathcal{N}_{R_i}$ by transitivity. -/
theorem isSLConjugate_nilpNC_nilpNR {n : ℕ} (i : Fin (n - 2)) :
    IsSLConjugate (nilpNC i) (nilpNR i) :=
  (isSLConjugate_nilpNC_nilpN_adj i).trans (isSLConjugate_nilpN_adj_nilpNR i)

/-- Explicit conjugacy $N_{C_i} \sim N_{i, i+1}$ on full codimension-2 regular subalgebras. -/
theorem isSLConjugate_algNC_algN_adj {n : ℕ} (i : Fin (n - 2)) :
    IsSLConjugate (algNC i) (algN (idxCast2 i) (idxSucc2 i)) := by
  have hcard : (pairsNC i).card = (pairsN (idxCast2 i) (idxSucc2 i)).card := by
    rw [card_pairsNC, card_pairsN (ne_of_lt (idxCast2_lt_idxSucc2 i))]
  rw [algNC_def, algN_def]
  exact isSLConjugate_mkStdRegular_of_perm
    (Equiv.swap (idxCast (idxSucc2 i)) (idxSucc (idxSucc2 i)))
    (pairsNC_subset_upperPairs i) (pairsN_subset_upperPairs _ _)
    (isTransClosed_pairsNC i) (isTransClosed_pairsN _ _) hcard
    (swap_succ_maps_pairsNC_to_pairsN i) (Or.inr rfl)

/-- Explicit conjugacy $N_{i, i+1} \sim N_{R_i}$ on full codimension-2 regular subalgebras. -/
theorem isSLConjugate_algN_adj_algNR {n : ℕ} (i : Fin (n - 2)) :
    IsSLConjugate (algN (idxCast2 i) (idxSucc2 i)) (algNR i) := by
  have hcard : (pairsN (idxCast2 i) (idxSucc2 i)).card = (pairsNR i).card := by
    rw [card_pairsN (ne_of_lt (idxCast2_lt_idxSucc2 i)), card_pairsNR]
  rw [algN_def, algNR_def]
  exact isSLConjugate_mkStdRegular_of_perm
    (Equiv.swap (idxCast (idxCast2 i)) (idxSucc (idxCast2 i)))
    (pairsN_subset_upperPairs _ _) (pairsNR_subset_upperPairs i)
    (isTransClosed_pairsN _ _) (isTransClosed_pairsNR i) hcard
    (swap_cast_maps_pairsN_to_pairsNR i) (Or.inr rfl)

/-- Explicit conjugacy $N_{C_i} \sim N_{R_i}$ on full codimension-2 regular subalgebras. -/
theorem isSLConjugate_algNC_algNR {n : ℕ} (i : Fin (n - 2)) :
    IsSLConjugate (algNC i) (algNR i) :=
  (isSLConjugate_algNC_algN_adj i).trans (isSLConjugate_algN_adj_algNR i)

/-- Lemma `R_i conjugation`: for `j < i : Fin (n - 2)`, at lower central series index
`n - i - 3`, `nilpNR i` has column rank `i + 1` whereas `nilpNR j` has column rank `i + 2`. -/
theorem colRank_lcsTerm_nilpNR {n : ℕ} {i j : Fin (n - 2)} (hji : j < i) :
    colRank (lcsTerm (nilpNR i) (n - i.val - 3)) = i.val + 1 ∧
      colRank (lcsTerm (nilpNR j) (n - i.val - 3)) = i.val + 2 := by
  have hk : n - i.val - 3 = n - (idxSucc2 i).val - 2 := by simp; omega
  rw [hk]
  have hc1 := (isSLConjugate_nilpN_adj_nilpNR i).symm.lcsTerm_colRank_eq (n - (idxSucc2 i).val - 2)
  have hc2 := (isSLConjugate_nilpN_adj_nilpNR j).symm.lcsTerm_colRank_eq (n - (idxSucc2 i).val - 2)
  have hN := leftActionSpace_lcsTerm_nilpN (idxCast2_lt_idxSucc2 i)
  have hlt : idxSucc2 j < idxSucc2 i := by
    have hji' : j.val < i.val := hji
    simp only [Fin.lt_def, idxSucc2_val]; omega
  rw [hc1, hc2, hN.2.1, (hN.2.2 (idxCast2 j) (idxSucc2 j) (idxCast2_lt_idxSucc2 j) hlt).2]
  simp

/-- Lemma `C_i conjugation`: for `i < k : Fin (n - 2)`, at lower central series index `i`,
`nilpNC i` has row rank `n - (i + 2)` whereas `nilpNC k` has row rank `n - (i + 1)`. -/
theorem rowRank_lcsTerm_nilpNC {n : ℕ} {i k : Fin (n - 2)} (hik : i < k) :
    rowRank (lcsTerm (nilpNC i) i.val) = n - (i.val + 2) ∧
      rowRank (lcsTerm (nilpNC k) i.val) = n - (i.val + 1) := by
  have hc1 := (isSLConjugate_nilpNC_nilpN_adj i).lcsTerm_rowRank_eq i.val
  have hc2 := (isSLConjugate_nilpNC_nilpN_adj k).lcsTerm_rowRank_eq i.val
  have hN := rightActionSpace_lcsTerm_nilpN (idxCast2_lt_idxSucc2 i)
  rw [idxCast2_val] at hN
  have hlt : idxCast2 i < idxCast2 k := by
    have hik' : i.val < k.val := hik
    simp only [Fin.lt_def, idxCast2_val]; omega
  rw [hc1, hc2]
  exact ⟨hN.2.1, (hN.2.2 (idxCast2 k) (idxSucc2 k) (idxCast2_lt_idxSucc2 k) hlt).2⟩

/-! ### Part C: Nilpotent classification (Lemma `nilpotent classification 2 dimension less`) -/

/-- The nilpotent subalgebras `nilpN i j` (`i < j`) lie in pairwise distinct
$\mathrm{SL}(n, \mathbb C)$-conjugacy classes. -/
theorem isSLConjugate_nilpN_iff {n : ℕ} {i j k l : Fin (n - 1)} (hij : i < j) (hkl : k < l) :
    IsSLConjugate (nilpN i j) (nilpN k l) ↔ i = k ∧ j = l := by
  constructor
  · intro hconj
    have hjl : j = l := by
      rcases lt_trichotomy j l with hlt | heq | hgt
      · have hcr := hconj.symm.lcsTerm_colRank_eq (n - l.val - 2)
        have h1 := (leftActionSpace_lcsTerm_nilpN hkl).2.1
        have h2 := ((leftActionSpace_lcsTerm_nilpN hkl).2.2 i j hij hlt).2
        omega
      · exact heq
      · have hcr := hconj.lcsTerm_colRank_eq (n - j.val - 2)
        have h1 := (leftActionSpace_lcsTerm_nilpN hij).2.1
        have h2 := ((leftActionSpace_lcsTerm_nilpN hij).2.2 k l hkl hgt).2
        omega
    have hik : i = k := by
      rcases lt_trichotomy i k with hlt | heq | hgt
      · have hrr := hconj.lcsTerm_rowRank_eq i.val
        have h1 := (rightActionSpace_lcsTerm_nilpN hij).2.1
        have h2 := ((rightActionSpace_lcsTerm_nilpN hij).2.2 k l hkl hlt).2
        have hi2 : i.val + 2 < n := by
          have hj : j.val < n - 1 := j.isLt; have hij' : i.val < j.val := hij; omega
        omega
      · exact heq
      · have hrr := hconj.symm.lcsTerm_rowRank_eq k.val
        have h1 := (rightActionSpace_lcsTerm_nilpN hkl).2.1
        have h2 := ((rightActionSpace_lcsTerm_nilpN hkl).2.2 i j hij hgt).2
        have hk2 : k.val + 2 < n := by
          have hl : l.val < n - 1 := l.isLt; have hkl' : k.val < l.val := hkl; omega
        omega
    exact ⟨hik, hjl⟩
  · rintro ⟨rfl, rfl⟩; exact IsSLConjugate.refl _

theorem isSLConjugate_nilpNR_iff {n : ℕ} (i j : Fin (n - 2)) :
    IsSLConjugate (nilpNR i) (nilpNR j) ↔ i = j := by
  constructor
  · intro hconj
    have h := (isSLConjugate_nilpN_adj_nilpNR i).trans
      (hconj.trans (isSLConjugate_nilpN_adj_nilpNR j).symm)
    exact idxCast2_injective
      ((isSLConjugate_nilpN_iff (idxCast2_lt_idxSucc2 i) (idxCast2_lt_idxSucc2 j)).mp h).1
  · rintro rfl; exact IsSLConjugate.refl _

theorem isSLConjugate_nilpNC_iff {n : ℕ} (i j : Fin (n - 2)) :
    IsSLConjugate (nilpNC i) (nilpNC j) ↔ i = j := by
  constructor
  · intro hconj
    have h := (isSLConjugate_nilpNC_nilpN_adj i).symm.trans
      (hconj.trans (isSLConjugate_nilpNC_nilpN_adj j))
    exact idxCast2_injective
      ((isSLConjugate_nilpN_iff (idxCast2_lt_idxSucc2 i) (idxCast2_lt_idxSucc2 j)).mp h).1
  · rintro rfl; exact IsSLConjugate.refl _

theorem isSLConjugate_nilpN_nilpNR_iff {n : ℕ} {i j : Fin (n - 1)} (hij : i < j)
    (k : Fin (n - 2)) :
    IsSLConjugate (nilpN i j) (nilpNR k) ↔ i = idxCast2 k ∧ j = idxSucc2 k := by
  constructor
  · intro hconj
    exact (isSLConjugate_nilpN_iff hij (idxCast2_lt_idxSucc2 k)).mp
      (hconj.trans (isSLConjugate_nilpN_adj_nilpNR k).symm)
  · rintro ⟨rfl, rfl⟩; exact isSLConjugate_nilpN_adj_nilpNR k

theorem isSLConjugate_nilpN_nilpNC_iff {n : ℕ} {i j : Fin (n - 1)} (hij : i < j)
    (k : Fin (n - 2)) :
    IsSLConjugate (nilpN i j) (nilpNC k) ↔ i = idxCast2 k ∧ j = idxSucc2 k := by
  constructor
  · intro hconj
    exact (isSLConjugate_nilpN_iff hij (idxCast2_lt_idxSucc2 k)).mp
      (hconj.trans (isSLConjugate_nilpNC_nilpN_adj k))
  · rintro ⟨rfl, rfl⟩; exact (isSLConjugate_nilpNC_nilpN_adj k).symm

theorem isSLConjugate_nilpNR_nilpNC_iff {n : ℕ} (i j : Fin (n - 2)) :
    IsSLConjugate (nilpNR i) (nilpNC j) ↔ i = j := by
  constructor
  · intro hconj
    have h := (isSLConjugate_nilpN_adj_nilpNR i).trans
      (hconj.trans (isSLConjugate_nilpNC_nilpN_adj j))
    exact idxCast2_injective
      ((isSLConjugate_nilpN_iff (idxCast2_lt_idxSucc2 i) (idxCast2_lt_idxSucc2 j)).mp h).1
  · rintro rfl; exact (isSLConjugate_nilpNC_nilpNR i).symm

/-- Enumeration of all codimension-2 purely nilpotent standard regular subalgebras of
`strictlyUpperSL n`. -/
theorem isStdRegular_nilpotent_codim_two_iff {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    (IsStdRegular L ∧ L ≤ strictlyUpperSL n ∧
        Module.finrank ℂ L + 2 = Module.finrank ℂ (strictlyUpperSL n)) ↔
      (∃ i j : Fin (n - 1), i < j ∧ L = nilpN i j) ∨
      (∃ i : Fin (n - 2), L = nilpNR i) ∨
      (∃ i : Fin (n - 2), L = nilpNC i) := by
  constructor
  · rintro ⟨hreg, hle, hdim⟩
    obtain ⟨SE, hSE, hc, SH, rfl⟩ := (isStdRegular_def L).mp hreg
    have hSH : SH = ∅ := by
      ext k
      simp only [Finset.notMem_empty, iff_false]
      intro hk
      have hmem : hSimple k ∈ strictlyUpperSL n := hle ((hSimple_mem_mkStdRegular_iff k).mpr hk)
      have h0 := mem_strictlyUpperSL_iff.mp hmem (idxCast k) (idxCast k) (le_refl _)
      simp [Ne.symm (idxCast_ne_idxSucc k)] at h0
    subst hSH
    rw [finrank_mkStdRegular SE hSE hc ∅, Finset.card_empty, add_zero,
      finrank_strictlyUpperSL] at hdim
    have hdiff : (upperPairs n \ SE).card = 2 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hSE
      rw [card_upperPairs] at h1; omega
    rcases transClosed_codim_two_nilp hSE hc hdiff with
      ⟨i, j, hij, hSE_eq⟩ | ⟨i, hSE_eq⟩ | ⟨i, hSE_eq⟩
    · left; refine ⟨i, j, hij, ?_⟩
      rw [nilpN_def, mkStdRegular_eq_iff hSE (pairsN_subset_upperPairs i j)]
      exact ⟨hSE_eq, rfl⟩
    · right; left; refine ⟨i, ?_⟩
      rw [nilpNR_def, mkStdRegular_eq_iff hSE (pairsNR_subset_upperPairs i)]
      exact ⟨hSE_eq, rfl⟩
    · right; right; refine ⟨i, ?_⟩
      rw [nilpNC_def, mkStdRegular_eq_iff hSE (pairsNC_subset_upperPairs i)]
      exact ⟨hSE_eq, rfl⟩
  · rintro (⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨(isStdRegular_def _).mpr ⟨_, pairsN_subset_upperPairs i j, _, _, nilpN_def i j⟩,
        fun X hX ↦ (mem_nilpN_iff.mp hX).1, ?_⟩
      rw [finrank_nilpN (ne_of_lt hij), finrank_strictlyUpperSL]
      have h := card_pairsN_add_two (ne_of_lt hij); omega
    · refine ⟨(isStdRegular_def _).mpr ⟨_, pairsNR_subset_upperPairs i, _, _, nilpNR_def i⟩,
        fun X hX ↦ (mem_nilpNR_iff.mp hX).1, ?_⟩
      rw [finrank_nilpNR, finrank_strictlyUpperSL]
      have h := card_pairsNR_add_two i; omega
    · refine ⟨(isStdRegular_def _).mpr ⟨_, pairsNC_subset_upperPairs i, _, _, nilpNC_def i⟩,
        fun X hX ↦ (mem_nilpNC_iff.mp hX).1, ?_⟩
      rw [finrank_nilpNC, finrank_strictlyUpperSL]
      have h := card_pairsNC_add_two i; omega

/-- Lemma `nilpotent classification 2 dimension less` (headline): every codimension-2 purely
nilpotent standard regular subalgebra of `strictlyUpperSL n` is $\mathrm{SL}(n, \mathbb C)$-
conjugate to a unique `nilpN i j` (`i < j`); the class of `nilpN i j` is the triple
`{nilpN i j, nilpNR k, nilpNC k}` when `i = idxCast2 k ∧ j = idxSucc2 k`, and a singleton
`{nilpN i j}` when `i.val + 1 < j.val`. -/
theorem codimTwo_nilpotent_conjugacy_classification (n : ℕ) :
    (∀ L : LieSubalgebra ℂ (sl (Fin n) ℂ),
      IsStdRegular L → L ≤ strictlyUpperSL n →
      Module.finrank ℂ L + 2 = Module.finrank ℂ (strictlyUpperSL n) →
      ∃! p : {q : Fin (n - 1) × Fin (n - 1) // q.1 < q.2},
        IsSLConjugate L (nilpN p.1.1 p.1.2)) ∧
    (∀ (k : Fin (n - 2)) (L : LieSubalgebra ℂ (sl (Fin n) ℂ)),
      IsStdRegular L → L ≤ strictlyUpperSL n →
      Module.finrank ℂ L + 2 = Module.finrank ℂ (strictlyUpperSL n) →
      (IsSLConjugate L (nilpN (idxCast2 k) (idxSucc2 k)) ↔
        L = nilpN (idxCast2 k) (idxSucc2 k) ∨ L = nilpNR k ∨ L = nilpNC k)) ∧
    (∀ (i j : Fin (n - 1)), i.val + 1 < j.val →
      ∀ L : LieSubalgebra ℂ (sl (Fin n) ℂ),
      IsStdRegular L → L ≤ strictlyUpperSL n →
      Module.finrank ℂ L + 2 = Module.finrank ℂ (strictlyUpperSL n) →
      (IsSLConjugate L (nilpN i j) ↔ L = nilpN i j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L hreg hle hdim
    rcases (isStdRegular_nilpotent_codim_two_iff L).mp ⟨hreg, hle, hdim⟩ with
      ⟨i, j, hij, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨⟨(i, j), hij⟩, IsSLConjugate.refl _, ?_⟩
      rintro ⟨⟨a, b⟩, hab⟩ hconj
      rcases (isSLConjugate_nilpN_iff hij hab).mp hconj with ⟨rfl, rfl⟩; rfl
    · refine ⟨⟨(idxCast2 k, idxSucc2 k), idxCast2_lt_idxSucc2 k⟩,
        (isSLConjugate_nilpN_adj_nilpNR k).symm, ?_⟩
      rintro ⟨⟨a, b⟩, hab⟩ hconj
      rcases (isSLConjugate_nilpN_nilpNR_iff hab k).mp hconj.symm with ⟨rfl, rfl⟩; rfl
    · refine ⟨⟨(idxCast2 k, idxSucc2 k), idxCast2_lt_idxSucc2 k⟩,
        isSLConjugate_nilpNC_nilpN_adj k, ?_⟩
      rintro ⟨⟨a, b⟩, hab⟩ hconj
      rcases (isSLConjugate_nilpN_nilpNC_iff hab k).mp hconj.symm with ⟨rfl, rfl⟩; rfl
  · intro k L hreg hle hdim
    constructor
    · intro hconj
      rcases (isStdRegular_nilpotent_codim_two_iff L).mp ⟨hreg, hle, hdim⟩ with
        ⟨i, j, hij, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rcases (isSLConjugate_nilpN_iff hij (idxCast2_lt_idxSucc2 k)).mp hconj with ⟨rfl, rfl⟩
        exact Or.inl rfl
      · have h := (isSLConjugate_nilpN_nilpNR_iff (idxCast2_lt_idxSucc2 k) m).mp hconj.symm
        exact Or.inr (Or.inl (idxCast2_injective h.1.symm ▸ rfl))
      · have h := (isSLConjugate_nilpN_nilpNC_iff (idxCast2_lt_idxSucc2 k) m).mp hconj.symm
        exact Or.inr (Or.inr (idxCast2_injective h.1.symm ▸ rfl))
    · rintro (rfl | rfl | rfl)
      · exact IsSLConjugate.refl _
      · exact (isSLConjugate_nilpN_adj_nilpNR k).symm
      · exact isSLConjugate_nilpNC_nilpN_adj k
  · intro i j hgap L hreg hle hdim
    have hij : i < j := Fin.lt_def.mpr (by omega)
    constructor
    · intro hconj
      rcases (isStdRegular_nilpotent_codim_two_iff L).mp ⟨hreg, hle, hdim⟩ with
        ⟨a, b, hab, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rcases (isSLConjugate_nilpN_iff hab hij).mp hconj with ⟨rfl, rfl⟩; rfl
      · rcases (isSLConjugate_nilpN_nilpNR_iff hij k).mp hconj.symm with ⟨rfl, rfl⟩
        simp at hgap
      · rcases (isSLConjugate_nilpN_nilpNC_iff hij k).mp hconj.symm with ⟨rfl, rfl⟩
        simp at hgap
    · rintro rfl; exact IsSLConjugate.refl _

/-! ### Part D: Lemmas `classification of p_ij`, `classification of m_ij`, and Theorem
`complete class of subalgebras of 2 dimension less` -/

private lemma univ_sdiff_pair_eq_iff {α : Type*} [Fintype α] [LinearOrder α]
    {a b c d : α} (hab : a < b) (hcd : c < d) :
    (Finset.univ \ ({a, b} : Finset α)) = Finset.univ \ {c, d} ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Finset α) := by
      by_contra hnot
      have hmem : a ∈ Finset.univ \ ({c, d} : Finset α) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [← h] at hmem; simp at hmem
    have hb : b ∈ ({c, d} : Finset α) := by
      by_contra hnot
      have hmem : b ∈ Finset.univ \ ({c, d} : Finset α) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [← h] at hmem; simp at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl
    · rcases hb with hba | rfl
      · exact absurd hba (ne_of_gt hab)
      · exact ⟨rfl, rfl⟩
    · rcases hb with rfl | rfl
      · exact absurd (lt_trans hab hcd) (lt_irrefl _)
      · exact absurd rfl (ne_of_lt hab)
  · rintro ⟨rfl, rfl⟩; rfl

/-- Lemma `classification of p_ij`: for `i < j` and `k < l`, `algP i j` and `algP k l` are
$\mathrm{SL}(n, \mathbb C)$-conjugate if and only if `i = k ∧ j = l`. -/
theorem isSLConjugate_algP_iff {n : ℕ} {i j k l : Fin (n - 1)} (hij : i < j) (hkl : k < l) :
    IsSLConjugate (algP i j) (algP k l) ↔ i = k ∧ j = l := by
  rw [algP_def, algP_def, isSLConjugate_mkStdRegular_full_iff, univ_sdiff_pair_eq_iff hij hkl]

/-- Lemma `classification of m_ij`: for all `i j k l : Fin (n - 1)`, `algM i j` and `algM k l`
are $\mathrm{SL}(n, \mathbb C)$-conjugate if and only if `i = k ∧ j = l`. -/
theorem isSLConjugate_algM_iff {n : ℕ} (i j k l : Fin (n - 1)) :
    IsSLConjugate (algM i j) (algM k l) ↔ i = k ∧ j = l := by
  rw [algM_def, algM_def, isSLConjugate_mkStdRegular_nilpWithoutE_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro heq
    have hnot : j ∉ (Finset.univ.erase l : Finset (Fin (n - 1))) := by rw [← heq]; simp
    by_contra hne
    exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
  · rintro rfl; rfl

theorem isSLConjugate_algN_iff {n : ℕ} {i j k l : Fin (n - 1)} (hij : i < j) (hkl : k < l) :
    IsSLConjugate (algN i j) (algN k l) ↔ i = k ∧ j = l := by
  constructor
  · intro hconj
    have hnil := hconj.nilpotentPart (algN_le_upperSL i j) (algN_le_upperSL k l)
    rw [nilpotentPart_algN, nilpotentPart_algN] at hnil
    exact (isSLConjugate_nilpN_iff hij hkl).mp hnil
  · rintro ⟨rfl, rfl⟩; exact IsSLConjugate.refl _

theorem isSLConjugate_algNR_iff {n : ℕ} (i j : Fin (n - 2)) :
    IsSLConjugate (algNR i) (algNR j) ↔ i = j := by
  constructor
  · intro hconj
    have hnil := hconj.nilpotentPart (algNR_le_upperSL i) (algNR_le_upperSL j)
    rw [nilpotentPart_algNR, nilpotentPart_algNR] at hnil
    exact (isSLConjugate_nilpNR_iff i j).mp hnil
  · rintro rfl; exact IsSLConjugate.refl _

theorem isSLConjugate_algNC_iff {n : ℕ} (i j : Fin (n - 2)) :
    IsSLConjugate (algNC i) (algNC j) ↔ i = j := by
  constructor
  · intro hconj
    have hnil := hconj.nilpotentPart (algNC_le_upperSL i) (algNC_le_upperSL j)
    rw [nilpotentPart_algNC, nilpotentPart_algNC] at hnil
    exact (isSLConjugate_nilpNC_iff i j).mp hnil
  · rintro rfl; exact IsSLConjugate.refl _

theorem isSLConjugate_algN_algNR_iff {n : ℕ} {i j : Fin (n - 1)} (hij : i < j)
    (k : Fin (n - 2)) :
    IsSLConjugate (algN i j) (algNR k) ↔ i = idxCast2 k ∧ j = idxSucc2 k := by
  constructor
  · intro hconj
    have hnil := hconj.nilpotentPart (algN_le_upperSL i j) (algNR_le_upperSL k)
    rw [nilpotentPart_algN, nilpotentPart_algNR] at hnil
    exact (isSLConjugate_nilpN_nilpNR_iff hij k).mp hnil
  · rintro ⟨rfl, rfl⟩; exact isSLConjugate_algN_adj_algNR k

theorem isSLConjugate_algN_algNC_iff {n : ℕ} {i j : Fin (n - 1)} (hij : i < j)
    (k : Fin (n - 2)) :
    IsSLConjugate (algN i j) (algNC k) ↔ i = idxCast2 k ∧ j = idxSucc2 k := by
  constructor
  · intro hconj
    have hnil := hconj.nilpotentPart (algN_le_upperSL i j) (algNC_le_upperSL k)
    rw [nilpotentPart_algN, nilpotentPart_algNC] at hnil
    exact (isSLConjugate_nilpN_nilpNC_iff hij k).mp hnil
  · rintro ⟨rfl, rfl⟩; exact (isSLConjugate_algNC_algN_adj k).symm

theorem isSLConjugate_algNR_algNC_iff {n : ℕ} (i j : Fin (n - 2)) :
    IsSLConjugate (algNR i) (algNC j) ↔ i = j := by
  constructor
  · intro hconj
    have hnil := hconj.nilpotentPart (algNR_le_upperSL i) (algNC_le_upperSL j)
    rw [nilpotentPart_algNR, nilpotentPart_algNC] at hnil
    exact (isSLConjugate_nilpNR_nilpNC_iff i j).mp hnil
  · rintro rfl; exact (isSLConjugate_algNC_algNR i).symm

/-- Canonical set of $\mathrm{SL}(n, \mathbb C)$-conjugacy class representatives for codimension-2
standard regular subalgebras of `upperSL n`. -/
noncomputable def finsetCodimTwoReps (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact finsetP n ∪ finsetM n ∪ finsetN_diag n

lemma mem_finsetCodimTwoReps_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ finsetCodimTwoReps n ↔ L ∈ finsetP n ∨ L ∈ finsetM n ∨ L ∈ finsetN_diag n := by
  classical
  simp only [finsetCodimTwoReps, Finset.mem_union, or_assoc]

lemma card_finsetCodimTwoReps {n : ℕ} (hn : 2 ≤ n) :
    (finsetCodimTwoReps n).card = (2 * n - 3) * (n - 1) := by
  classical
  have hd1 := disjoint_finsetP_finsetM n
  have hsub : finsetN_diag n ⊆ finsetN n := fun L hL ↦
    mem_finsetN_iff.mpr (Or.inl (mem_finsetN_diag_iff.mp hL))
  have hd2 : Disjoint (finsetP n ∪ finsetM n) (finsetN_diag n) :=
    Finset.disjoint_union_left.mpr
      ⟨(disjoint_finsetP_finsetN n).mono_right hsub,
        (disjoint_finsetM_finsetN n).mono_right hsub⟩
  rw [finsetCodimTwoReps, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    card_finsetP, card_finsetM, card_finsetN_diag, Nat.choose_two_right]
  have hsub1 : n - 1 - 1 = n - 2 := by omega
  rw [hsub1]
  have heven : 2 ∣ (n - 1) * (n - 2) := Nat.even_mul_pred_self (n - 1) |>.two_dvd
  have hmul : 2 * ((n - 1) * (n - 2) / 2) = (n - 1) * (n - 2) := Nat.mul_div_cancel' heven
  have hcalc : (n - 1) * (n - 2) + (n - 1) * (n - 1) = (2 * n - 3) * (n - 1) := by
    zify [hn, show 1 ≤ n by omega, show 3 ≤ 2 * n by omega]; ring
  omega

/-- Theorem `complete class of subalgebras of 2 dimension less`: complete
$\mathrm{SL}(n, \mathbb C)$-conjugacy classification of all codimension-2 upper-triangular
standard regular subalgebras of $\mathfrak{sl}(n, \mathbb C)$.
* Every codimension-2 standard regular subalgebra is conjugate to a unique representative in
  `finsetCodimTwoReps n = finsetP n ∪ finsetM n ∪ finsetN_diag n`.
* Each `algP i j` (`i < j`), each `algM i j`, and each non-adjacent `algN i j` (`i + 1 < j`)
  forms a singleton conjugacy class.
* Each adjacent `algN (idxCast2 k) (idxSucc2 k)` forms a 3-element conjugacy class
  `{algN (idxCast2 k) (idxSucc2 k), algNR k, algNC k}`. -/
theorem codimTwo_conjugacy_classification (n : ℕ) :
    (∀ L ∈ finsetCodimTwo n,
      ∃! R ∈ finsetCodimTwoReps n, IsSLConjugate L R) ∧
    (∀ i j : Fin (n - 1), i < j →
      ∀ L ∈ finsetCodimTwo n, IsSLConjugate L (algP i j) ↔ L = algP i j) ∧
    (∀ i j : Fin (n - 1),
      ∀ L ∈ finsetCodimTwo n, IsSLConjugate L (algM i j) ↔ L = algM i j) ∧
    (∀ i j : Fin (n - 1), i.val + 1 < j.val →
      ∀ L ∈ finsetCodimTwo n, IsSLConjugate L (algN i j) ↔ L = algN i j) ∧
    (∀ k : Fin (n - 2), ∀ L ∈ finsetCodimTwo n,
      IsSLConjugate L (algN (idxCast2 k) (idxSucc2 k)) ↔
        L = algN (idxCast2 k) (idxSucc2 k) ∨ L = algNR k ∨ L = algNC k) := by
  have hP : ∀ i j : Fin (n - 1), i < j →
      ∀ L ∈ finsetCodimTwo n, IsSLConjugate L (algP i j) ↔ L = algP i j := by
    intro i j hij L hL
    constructor
    · intro hconj
      rcases (isStdRegular_codim_two_iff L).mp (mem_finsetCodimTwo_iff.mp hL) with
        ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rcases (isSLConjugate_algP_iff hab hij).mp hconj with ⟨rfl, rfl⟩; rfl
      · exact absurd hconj.symm (not_isSLConjugate_algP_algM (ne_of_lt hij))
      · exact absurd hconj.symm (not_isSLConjugate_algP_algN (ne_of_lt hab))
      · exact absurd hconj.symm (not_isSLConjugate_algP_algNR i j k)
      · exact absurd hconj.symm (not_isSLConjugate_algP_algNC i j k)
    · rintro rfl; exact IsSLConjugate.refl _
  have hM : ∀ i j : Fin (n - 1),
      ∀ L ∈ finsetCodimTwo n, IsSLConjugate L (algM i j) ↔ L = algM i j := by
    intro i j L hL
    constructor
    · intro hconj
      rcases (isStdRegular_codim_two_iff L).mp (mem_finsetCodimTwo_iff.mp hL) with
        ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact absurd hconj (not_isSLConjugate_algP_algM (ne_of_lt hab))
      · rcases (isSLConjugate_algM_iff a b i j).mp hconj with ⟨rfl, rfl⟩; rfl
      · exact absurd hconj.symm (not_isSLConjugate_algM_algN (ne_of_lt hab))
      · exact absurd hconj.symm (not_isSLConjugate_algM_algNR i j k)
      · exact absurd hconj.symm (not_isSLConjugate_algM_algNC i j k)
    · rintro rfl; exact IsSLConjugate.refl _
  have hN_nonadj : ∀ i j : Fin (n - 1), i.val + 1 < j.val →
      ∀ L ∈ finsetCodimTwo n, IsSLConjugate L (algN i j) ↔ L = algN i j := by
    intro i j hgap L hL
    have hij : i < j := Fin.lt_def.mpr (by omega)
    constructor
    · intro hconj
      rcases (isStdRegular_codim_two_iff L).mp (mem_finsetCodimTwo_iff.mp hL) with
        ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact absurd hconj (not_isSLConjugate_algP_algN (ne_of_lt hij))
      · exact absurd hconj (not_isSLConjugate_algM_algN (ne_of_lt hij))
      · rcases (isSLConjugate_algN_iff hab hij).mp hconj with ⟨rfl, rfl⟩; rfl
      · rcases (isSLConjugate_algN_algNR_iff hij k).mp hconj.symm with ⟨rfl, rfl⟩
        simp at hgap
      · rcases (isSLConjugate_algN_algNC_iff hij k).mp hconj.symm with ⟨rfl, rfl⟩
        simp at hgap
    · rintro rfl; exact IsSLConjugate.refl _
  have hN_adj : ∀ k : Fin (n - 2), ∀ L ∈ finsetCodimTwo n,
      IsSLConjugate L (algN (idxCast2 k) (idxSucc2 k)) ↔
        L = algN (idxCast2 k) (idxSucc2 k) ∨ L = algNR k ∨ L = algNC k := by
    intro k L hL
    have hlt := idxCast2_lt_idxSucc2 k
    constructor
    · intro hconj
      rcases (isStdRegular_codim_two_iff L).mp (mem_finsetCodimTwo_iff.mp hL) with
        ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact absurd hconj (not_isSLConjugate_algP_algN (ne_of_lt hlt))
      · exact absurd hconj (not_isSLConjugate_algM_algN (ne_of_lt hlt))
      · rcases (isSLConjugate_algN_iff hab hlt).mp hconj with ⟨rfl, rfl⟩
        exact Or.inl rfl
      · have hm := (isSLConjugate_algN_algNR_iff hlt m).mp hconj.symm
        exact Or.inr (Or.inl (idxCast2_injective hm.1.symm ▸ rfl))
      · have hm := (isSLConjugate_algN_algNC_iff hlt m).mp hconj.symm
        exact Or.inr (Or.inr (idxCast2_injective hm.1.symm ▸ rfl))
    · rintro (rfl | rfl | rfl)
      · exact IsSLConjugate.refl _
      · exact (isSLConjugate_algN_adj_algNR k).symm
      · exact isSLConjugate_algNC_algN_adj k
  have hreps_sub : finsetCodimTwoReps n ⊆ finsetCodimTwo n := by
    intro R hR
    rw [mem_finsetCodimTwo_iff, isStdRegular_codim_two_iff]
    rcases mem_finsetCodimTwoReps_iff.mp hR with hP1 | hM1 | hN1
    · exact Or.inl (mem_finsetP_iff.mp hP1)
    · exact Or.inr (Or.inl (mem_finsetM_iff.mp hM1))
    · exact Or.inr (Or.inr (Or.inl (mem_finsetN_diag_iff.mp hN1)))
  have huniq : ∀ R₁ ∈ finsetCodimTwoReps n, ∀ R₂ ∈ finsetCodimTwoReps n,
      IsSLConjugate R₁ R₂ → R₁ = R₂ := by
    intro R₁ hR₁ R₂ hR₂ hconj
    have hR₁' := hreps_sub hR₁
    rcases mem_finsetCodimTwoReps_iff.mp hR₂ with hP2 | hM2 | hN2
    · obtain ⟨i, j, hij, rfl⟩ := mem_finsetP_iff.mp hP2
      exact (hP i j hij R₁ hR₁').mp hconj
    · obtain ⟨i, j, rfl⟩ := mem_finsetM_iff.mp hM2
      exact (hM i j R₁ hR₁').mp hconj
    · obtain ⟨i, j, hij, rfl⟩ := mem_finsetN_diag_iff.mp hN2
      rcases mem_finsetCodimTwoReps_iff.mp hR₁ with hP1 | hM1 | hN1
      · obtain ⟨a, b, _, rfl⟩ := mem_finsetP_iff.mp hP1
        exact absurd hconj (not_isSLConjugate_algP_algN (ne_of_lt hij))
      · obtain ⟨a, b, rfl⟩ := mem_finsetM_iff.mp hM1
        exact absurd hconj (not_isSLConjugate_algM_algN (ne_of_lt hij))
      · obtain ⟨a, b, hab, rfl⟩ := mem_finsetN_diag_iff.mp hN1
        rcases (isSLConjugate_algN_iff hab hij).mp hconj with ⟨rfl, rfl⟩; rfl
  refine ⟨?_, hP, hM, hN_nonadj, hN_adj⟩
  intro L hL
  rcases (isStdRegular_codim_two_iff L).mp (mem_finsetCodimTwo_iff.mp hL) with
    ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmem : algP i j ∈ finsetCodimTwoReps n :=
      mem_finsetCodimTwoReps_iff.mpr (Or.inl (mem_finsetP_iff.mpr ⟨i, j, hij, rfl⟩))
    exact ⟨algP i j, ⟨hmem, IsSLConjugate.refl _⟩,
      fun R ⟨hR, hc⟩ ↦ (huniq _ hmem R hR hc).symm⟩
  · have hmem : algM i j ∈ finsetCodimTwoReps n :=
      mem_finsetCodimTwoReps_iff.mpr (Or.inr (Or.inl (mem_finsetM_iff.mpr ⟨i, j, rfl⟩)))
    exact ⟨algM i j, ⟨hmem, IsSLConjugate.refl _⟩,
      fun R ⟨hR, hc⟩ ↦ (huniq _ hmem R hR hc).symm⟩
  · have hmem : algN i j ∈ finsetCodimTwoReps n :=
      mem_finsetCodimTwoReps_iff.mpr (Or.inr (Or.inr (mem_finsetN_diag_iff.mpr ⟨i, j, hij, rfl⟩)))
    exact ⟨algN i j, ⟨hmem, IsSLConjugate.refl _⟩,
      fun R ⟨hR, hc⟩ ↦ (huniq _ hmem R hR hc).symm⟩
  · have hmem : algN (idxCast2 k) (idxSucc2 k) ∈ finsetCodimTwoReps n :=
      mem_finsetCodimTwoReps_iff.mpr (Or.inr (Or.inr
        (mem_finsetN_diag_iff.mpr ⟨idxCast2 k, idxSucc2 k, idxCast2_lt_idxSucc2 k, rfl⟩)))
    exact ⟨algN (idxCast2 k) (idxSucc2 k), ⟨hmem, (isSLConjugate_algN_adj_algNR k).symm⟩,
      fun R ⟨hR, hc⟩ ↦ (huniq _ hmem R hR ((isSLConjugate_algN_adj_algNR k).trans hc)).symm⟩
  · have hmem : algN (idxCast2 k) (idxSucc2 k) ∈ finsetCodimTwoReps n :=
      mem_finsetCodimTwoReps_iff.mpr (Or.inr (Or.inr
        (mem_finsetN_diag_iff.mpr ⟨idxCast2 k, idxSucc2 k, idxCast2_lt_idxSucc2 k, rfl⟩)))
    exact ⟨algN (idxCast2 k) (idxSucc2 k), ⟨hmem, isSLConjugate_algNC_algN_adj k⟩,
      fun R ⟨hR, hc⟩ ↦ (huniq _ hmem R hR ((isSLConjugate_algNC_algN_adj k).symm.trans hc)).symm⟩

end

end Papers.arxiv_2406_17833
