module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Pan, Hao Chen, Hongwei Liu, Shengwei
   Liu, "Optimal Few-GHW Linear Codes and Their Subcode Support Weight Distributions",
   arXiv:2408.10005 (v1), https://arxiv.org/abs/2408.10005. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_10005/README.md.
-/

public import Papers.arxiv_2408_10005.ProjectiveSimplex

import PaperLib.InformationTheory.Coding.GriesmerSums

/-!
# First Modified Simplex Family, Few-Weight Bound, and Binary Examples (Section 3.1)

This module formalizes Section 3.1 of Xu Pan, Hao Chen, Hongwei Liu, and Shengwei Liu, *"Optimal
Few-GHW Linear Codes and Their Subcode Support Weight Distributions"* (`arXiv:2408.10005v1`):

1. **First modified simplex construction and Theorem 3.3 (`\label{xxd2}`)**: defines the index
   type `ModifiedSimplex1Idx`, generator matrix `modifiedSimplexGen1`, and linear code
   `modifiedSimplexCode1` corresponding to
   $G = [S_{q,k} \setminus G_1, \dots, S_{q,k} \setminus G_s, S_{q,k}, \dots, S_{q,k}]$ for
   $0 = u_0 < u_1 < \dots < u_s < u_{s+1} = k$ and $1 \le s \le t$, proving its block length,
   dimension, minimum distance, full weight distribution, $1$-Griesmer property, $r$-th generalized
   Hamming weight $d_r(C)$, and $r$-subcode support weight distribution $A_j^r(C)$, together with
   Remark 3.4 (`card_modifiedSimplex1Z_le_one`, uniqueness of $\mathbf{Z}(q, m_{r,j})$ when
   $1 \le s \le q - 1$).
2. **Corollary 3.5 (`\label{2a}`)**: proves the $s = 1$ support-size upper bound
   $|\{j \mid A_j^r(C) \neq 0\}| \le \min\{u_1 + 1, r + 1, k - r + 1, k - u_1 + 1\}$.
3. **Example 3.6 (`\label{ee12p}`) and Table 1 (`\label{tr}`)**: constructs the $[20, 4, 10]_2$
   and $[35, 4, 18]_2$ binary Griesmer codes and verifies all entries of Table 1.

## Main declarations

* `Papers.arxiv_2408_10005.ModifiedSimplex1Idx`,
  `Papers.arxiv_2408_10005.modifiedSimplexGen1`,
  `Papers.arxiv_2408_10005.modifiedSimplexCode1`,
  `Papers.arxiv_2408_10005.modifiedSimplex1Z`,
  `Papers.arxiv_2408_10005.modifiedSimplex1SSWD`: code construction and SSWD formula.
* `Papers.arxiv_2408_10005.generalizedHammingWeight_modifiedSimplexCode1`,
  `Papers.arxiv_2408_10005.hammingMinDist_modifiedSimplexCode1`,
  `Papers.arxiv_2408_10005.isRGriesmerCode_one_modifiedSimplexCode1`,
  `Papers.arxiv_2408_10005.subcodeSupportWeightDist_modifiedSimplexCode1`,
  `Papers.arxiv_2408_10005.card_modifiedSimplex1Z_le_one`,
  `Papers.arxiv_2408_10005.weightDistribution_modifiedSimplexCode1_weight`,
  `Papers.arxiv_2408_10005.exists_modifiedSimplexGriesmerCode`: Theorem 3.3(a)–(d)
  (`\label{xxd2}`) and Remark 3.4.
* `Papers.arxiv_2408_10005.card_support_subcodeSupportWeightDist_modifiedSimplexCode1_le`,
  `Papers.arxiv_2408_10005.ncard_support_subcodeSupportWeightDist_modifiedSimplexCode1_le`:
  Corollary 3.5 (`\label{2a}`).
* `Papers.arxiv_2408_10005.example36Code1`,
  `Papers.arxiv_2408_10005.example36Code2`,
  `Papers.arxiv_2408_10005.example36_parameters_and_griesmer`,
  `Papers.arxiv_2408_10005.example36_table1_C1`,
  `Papers.arxiv_2408_10005.example36_table1_C2`: Example 3.6 (`\label{ee12p}`) and Table 1
  (`\label{tr}`).

## Source correspondence

* `main.tex` (`arXiv:2408.10005v1`), Subsection 3.1:
  * Theorem 3.3 (`\label{xxd2}`), Remark 3.4, Corollary 3.5 (`\label{2a}`),
    Example 3.6 (`\label{ee12p}`), and Table 1 (`\label{tr}`).
-/

@[expose] public section

open Finset Function Matrix InformationTheory TauCeti

namespace Papers.arxiv_2408_10005

/-! ### First modified simplex family (`\label{xxd2}`) -/

section ModifiedSimplex1

/-- Closed-form $r$-th generalized Hamming weight of `modifiedSimplexCode1 F u s t k`:
`t * ((q ^ k - q ^ (k - r)) / (q - 1)) - ∑ i ∈ Icc 1 s, (q ^ u i - 1) / (q - 1) +
  ∑ i ∈ Icc (jr + 1) s, (q ^ (u i - r) - 1) / (q - 1)`. -/
theorem generalizedHammingWeight_modifiedSimplexCode1 (F : Type*) [Field F] [Fintype F]
    {u : ℕ → ℕ} {s t k r : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (hu0 : u 0 = 0)
    (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    let q := Fintype.card F
    let jr := modifiedSimplexJr u s r
    generalizedHammingWeight (modifiedSimplexCode1 F u s t k) r =
      t * ((q ^ k - q ^ (k - r)) / (q - 1)) -
        (∑ i ∈ Finset.Icc 1 s, (q ^ u i - 1) / (q - 1)) +
        ∑ i ∈ Finset.Icc (jr + 1) s, (q ^ (u i - r) - 1) / (q - 1) := by
  intro q jr
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨hjr_le, hjr_small, hjr_large⟩ := modifiedSimplexJr_spec hu0 hu r
  have hdim : Module.finrank F (modifiedSimplexCode1 F u s t k) = k :=
    finrank_modifiedSimplexCode1 F hs hu huk
  have hcard : Fintype.card (ModifiedSimplex1Idx F u s t k) =
      t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) -
        ∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1) :=
    card_modifiedSimplex1Idx F hs hst hu huk
  let m : ℕ := t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) -
    ∑ i ∈ Finset.Icc (jr + 1) s, (Fintype.card F ^ (u i - r) - 1) / (Fintype.card F - 1)
  have hm_le_term : ∀ i ∈ Finset.Icc (jr + 1) s,
      (Fintype.card F ^ (u i - r) - 1) / (Fintype.card F - 1) ≤
        (Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1) := by
    intro i hi
    have his := (Finset.mem_Icc.mp hi).2
    have huik : u i ≤ k := huk ▸ le_of_lt_succ hu (by omega) le_rfl
    exact pow_sub_one_div_mono hq (by omega)
  have hm_sum_le :
      (∑ i ∈ Finset.Icc (jr + 1) s, (Fintype.card F ^ (u i - r) - 1) / (Fintype.card F - 1)) ≤
        t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) := by
    calc (∑ i ∈ Finset.Icc (jr + 1) s,
          (Fintype.card F ^ (u i - r) - 1) / (Fintype.card F - 1))
        ≤ ∑ _i ∈ Finset.Icc (jr + 1) s,
          (Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1) :=
          Finset.sum_le_sum hm_le_term
      _ = (s - jr) * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) := by
          rw [Finset.sum_const, Nat.card_Icc, show s + 1 - (jr + 1) = s - jr by omega, smul_eq_mul]
      _ ≤ t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) :=
          Nat.mul_le_mul_right _ (by omega)
  have hmax : ∀ W : Submodule F (Fin k → F),
      Module.finrank F W = Fintype.card (Fin k) - r →
      colMemSubspaceCount (modifiedSimplexGen1 F u s t k) W ≤ m := by
    intro W hW
    rw [Fintype.card_fin] at hW
    rw [colMemSubspaceCount_modifiedSimplexGen1 F hst W, hW,
      sum_Icc_split (by omega : 1 ≤ jr + 1) hjr_le]
    have htail :
        (∑ i ∈ Finset.Icc (jr + 1) s, (Fintype.card F ^ (u i - r) - 1) / (Fintype.card F - 1)) ≤
        ∑ i ∈ Finset.Icc (jr + 1) s,
          (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u i) ⊓ W) - 1) /
            (Fintype.card F - 1) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have his := (Finset.mem_Icc.mp hi).2
      have huik : u i ≤ k := huk ▸ le_of_lt_succ hu (by omega) le_rfl
      exact pow_sub_one_div_mono hq (finrank_inf_coordPrefixSubspace_ge huik hW)
    omega
  have hwit : ∃ W : Submodule F (Fin k → F),
      Module.finrank F W = Fintype.card (Fin k) - r ∧
      colMemSubspaceCount (modifiedSimplexGen1 F u s t k) W = m := by
    let W₀ : Submodule F (Fin k → F) := coordSpan F k (fun a ↦ r ≤ a.1)
    have hW₀_dim : Module.finrank F W₀ = k - r := by
      rw [finrank_coordSpan]
      have hflt : (Finset.univ.filter fun a : Fin k ↦ r ≤ a.1) =
          Finset.univ.filter fun a : Fin k ↦ r ≤ a.1 ∧ a.1 < k := by
        ext a
        simp [Fin.is_lt]
      rw [hflt, card_filter_Ico_fin hrk le_rfl]
    refine ⟨W₀, by rw [Fintype.card_fin, hW₀_dim], ?_⟩
    rw [colMemSubspaceCount_modifiedSimplexGen1 F hst W₀, hW₀_dim]
    have hsum_eq :
        (∑ i ∈ Finset.Icc 1 s,
          (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u i) ⊓ W₀) - 1) /
            (Fintype.card F - 1)) =
        ∑ i ∈ Finset.Icc (jr + 1) s, (Fintype.card F ^ (u i - r) - 1) / (Fintype.card F - 1) := by
      rw [sum_Icc_split (by omega : 1 ≤ jr + 1) hjr_le]
      have hzero :
          (∑ i ∈ Finset.Icc 1 jr,
            (Fintype.card F ^ Module.finrank F ↥(coordPrefixSubspace F k (u i) ⊓ W₀) - 1) /
              (Fintype.card F - 1)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hij := (Finset.mem_Icc.mp hi).2
        have hui : u i ≤ r := hjr_small i hij
        rw [coordPrefixSubspace_def, coordSpan_inf, finrank_coordSpan]
        have hemp : (Finset.univ.filter fun a : Fin k ↦ a.1 < u i ∧ r ≤ a.1) = ∅ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          omega
        rw [hemp, Finset.card_empty, pow_zero, Nat.sub_self, Nat.zero_div]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨hji, his⟩ := Finset.mem_Icc.mp hi
      have hri : r < u i := hjr_large i hji his
      have huik : u i ≤ k := huk ▸ le_of_lt_succ hu (by omega) le_rfl
      rw [coordPrefixSubspace_def, coordSpan_inf, finrank_coordSpan]
      have hflt : (Finset.univ.filter fun a : Fin k ↦ a.1 < u i ∧ r ≤ a.1) =
          Finset.univ.filter fun a : Fin k ↦ r ≤ a.1 ∧ a.1 < u i := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
      rw [hflt, card_filter_Ico_fin hri.le huik]
    rw [hsum_eq]
  rw [InformationTheory.generalizedHammingWeight_eq_of_colMemSubspaceCount_witness
    (isGeneratorMatrix_modifiedSimplexGen1 F u s t k)
    (linearIndependent_row_modifiedSimplexGen1 F hs hu huk)
    (by rw [hdim]; exact hrk) hmax hwit, hcard]
  have hsub_k := pow_sub_one_div_sub_eq hq (by omega : k - r ≤ k)
  have hle_k := pow_sub_one_div_mono hq (by omega : k - r ≤ k)
  have hu_sum_le :
      (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)) ≤
        t * ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)) := by
    have h1 : ∀ i ∈ Finset.Icc 1 s,
        (Fintype.card F ^ u i - 1) / (Fintype.card F - 1) ≤
          (Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1) := fun i hi ↦
      pow_sub_one_div_le_pow_sub_pow_div hq
        (huk ▸ lt_of_lt_succ hu (by have := (Finset.mem_Icc.mp hi).2; omega) le_rfl) hr1 hrk
    calc (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1))
        ≤ ∑ _i ∈ Finset.Icc 1 s,
          (Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1) :=
          Finset.sum_le_sum h1
      _ = s * ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)) := by simp
      _ ≤ t * ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)) :=
          Nat.mul_le_mul_right _ hst
  have hmul_k :
      t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) =
        t * ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)) +
        t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) := by
    rw [← mul_add, show
      (Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1) +
        (Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1) =
      (Fintype.card F ^ k - 1) / (Fintype.card F - 1) by omega]
  change t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) -
      (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)) - m =
    t * ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)) -
      (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)) +
      ∑ i ∈ Finset.Icc (jr + 1) s, (Fintype.card F ^ (u i - r) - 1) / (Fintype.card F - 1)
  dsimp only [m]
  omega

/-- Minimum Hamming distance of `modifiedSimplexCode1 F u s t k`:
`d = t * q ^ (k - 1) - ∑ i ∈ Finset.Icc 1 s, q ^ (u i - 1)`. -/
theorem hammingMinDist_modifiedSimplexCode1 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {u : ℕ → ℕ} {s t k : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (hu0 : u 0 = 0)
    (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    (modifiedSimplexCode1 F u s t k : Set (ModifiedSimplex1Idx F u s t k → F)).hammingMinDist =
      t * Fintype.card F ^ (k - 1) - ∑ i ∈ Finset.Icc 1 s, Fintype.card F ^ (u i - 1) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hk2 : 2 ≤ k := two_le_of_lt_succ hs hu huk
  have hdim : Module.finrank F (modifiedSimplexCode1 F u s t k) = k :=
    finrank_modifiedSimplexCode1 F hs hu huk
  have hne : modifiedSimplexCode1 F u s t k ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  rw [← TauCeti.generalizedHammingWeight_one_eq_hammingMinDist hne,
    generalizedHammingWeight_modifiedSimplexCode1 F hs hst hu0 hu huk le_rfl (by omega),
    pow_sub_pow_div_pred hq (by omega)]
  let jr := modifiedSimplexJr u s 1
  obtain ⟨hjr_le, hjr_small, _⟩ := modifiedSimplexJr_spec hu0 hu 1
  have htail_eq :
      (∑ i ∈ Finset.Icc (jr + 1) s, (Fintype.card F ^ (u i - 1) - 1) / (Fintype.card F - 1)) =
        ∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ (u i - 1) - 1) / (Fintype.card F - 1) := by
    rw [sum_Icc_split (Nat.succ_pos jr) hjr_le]
    have hzero :
        (∑ i ∈ Finset.Icc 1 jr, (Fintype.card F ^ (u i - 1) - 1) / (Fintype.card F - 1)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      obtain ⟨_, hij⟩ := Finset.mem_Icc.mp hi
      have hui1 : u i ≤ 1 := hjr_small i hij
      rw [show u i - 1 = 0 by omega, pow_zero, Nat.sub_self, Nat.zero_div]
    rw [hzero, zero_add]
  have hdiff_sum :
      (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)) -
        (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ (u i - 1) - 1) / (Fintype.card F - 1)) =
      ∑ i ∈ Finset.Icc 1 s, Fintype.card F ^ (u i - 1) := by
    have hterm : ∀ i ∈ Finset.Icc 1 s,
        (Fintype.card F ^ (u i - 1) - 1) / (Fintype.card F - 1) +
          Fintype.card F ^ (u i - 1) =
        (Fintype.card F ^ u i - 1) / (Fintype.card F - 1) := by
      intro i hi
      obtain ⟨hi1, his⟩ := Finset.mem_Icc.mp hi
      have hui : 1 ≤ u i := le_trans hi1 (id_le_of_lt_succ hu (i := i) (by omega))
      have hsub := pow_sub_one_div_sub_eq hq (by omega : u i - 1 ≤ u i)
      have hpow := pow_sub_pow_div_pred hq hui
      have hmono := pow_sub_one_div_mono hq (by omega : u i - 1 ≤ u i)
      omega
    have hadd :
        (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ (u i - 1) - 1) / (Fintype.card F - 1)) +
          (∑ i ∈ Finset.Icc 1 s, Fintype.card F ^ (u i - 1)) =
        ∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hterm
    omega
  have hsum1_le :
      (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ (u i - 1) - 1) / (Fintype.card F - 1)) ≤
        ∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1) :=
    Finset.sum_le_sum fun i _ ↦ pow_sub_one_div_mono hq (Nat.sub_le _ 1)
  have hsum2_le :
      (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)) ≤
        t * Fintype.card F ^ (k - 1) := by
    have h1 : ∀ i ∈ Finset.Icc 1 s,
        (Fintype.card F ^ u i - 1) / (Fintype.card F - 1) ≤ Fintype.card F ^ (k - 1) :=
      fun i hi ↦ (pow_sub_one_div_lt_pow_pred hq
        (huk ▸ lt_of_lt_succ hu (by have := (Finset.mem_Icc.mp hi).2; omega) le_rfl)).le
    calc (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1))
        ≤ ∑ _i ∈ Finset.Icc 1 s, Fintype.card F ^ (k - 1) := Finset.sum_le_sum h1
      _ = s * Fintype.card F ^ (k - 1) := by simp
      _ ≤ t * Fintype.card F ^ (k - 1) := Nat.mul_le_mul_right _ hst
  change t * Fintype.card F ^ (k - 1) -
      (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)) +
      (∑ i ∈ Finset.Icc (jr + 1) s, (Fintype.card F ^ (u i - 1) - 1) / (Fintype.card F - 1)) =
    t * Fintype.card F ^ (k - 1) - ∑ i ∈ Finset.Icc 1 s, Fintype.card F ^ (u i - 1)
  rw [htail_eq]
  omega

/-- `modifiedSimplexCode1 F u s t k` is a Griesmer (`1`-Griesmer) code whenever `1 ≤ s ≤ t` and
`0 = u 0 < u 1 < ... < u s < u (s + 1) = k`. -/
theorem isRGriesmerCode_one_modifiedSimplexCode1 (F : Type*) [Field F] [Fintype F]
    {u : ℕ → ℕ} {s t k : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (hu0 : u 0 = 0)
    (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    IsRGriesmerCode (modifiedSimplexCode1 F u s t k) 1 := by
  classical
  rw [InformationTheory.isRGriesmerCode_one_iff]
  have hdim : Module.finrank F (modifiedSimplexCode1 F u s t k) = k :=
    finrank_modifiedSimplexCode1 F hs hu huk
  have hk2 : 2 ≤ k := two_le_of_lt_succ hs hu huk
  have hne : modifiedSimplexCode1 F u s t k ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  refine ⟨hne, ?_⟩
  have hg := InformationTheory.qAdicTailSplit_griesmerBound_eq (q := Fintype.card F) (t := t)
    (k := k) Fintype.one_lt_card (hs.trans hst) (by omega) (Finset.Icc 1 s)
    (g := fun i ↦ u i - 1)
    (fun a ha b hb hab ↦ by
      rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
      have hua : 1 ≤ u a := le_trans ha.1 (id_le_of_lt_succ hu (by omega))
      have hlt : u a < u b := lt_of_lt_succ hu hab (by omega)
      change u a - 1 < u b - 1
      omega)
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      have hui : 1 ≤ u i := le_trans hi.1 (id_le_of_lt_succ hu (by omega))
      have hlt : u i < k := huk ▸ lt_of_lt_succ hu (by omega) le_rfl
      omega)
  dsimp only at hg
  rw [hdim, hammingMinDist_modifiedSimplexCode1 F hs hst hu0 hu huk, hg,
    card_modifiedSimplex1Idx F hs hst hu huk, pow_sub_one_div_eq_sum Fintype.one_lt_card k]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have his := (Finset.mem_Icc.mp hi).2
  have hui : 1 ≤ u i := le_trans (Finset.mem_Icc.mp hi).1 (id_le_of_lt_succ hu (by omega))
  rw [pow_sub_one_div_eq_sum Fintype.one_lt_card (u i), show u i - 1 + 1 = u i by omega]

/-- For every `1 ≤ r ≤ k` and `j : ℕ`, the `r`-subcode support weight distribution
`subcodeSupportWeightDist (modifiedSimplexCode1 F u s t k) r j` equals
`modifiedSimplex1SSWD (Fintype.card F) s t k r j u`. -/
theorem subcodeSupportWeightDist_modifiedSimplexCode1 (F : Type*) [Field F] [Fintype F]
    {u : ℕ → ℕ} {s t k : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (hu0 : u 0 = 0)
    (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (j : ℕ) :
    subcodeSupportWeightDist (modifiedSimplexCode1 F u s t k) r j =
      modifiedSimplex1SSWD (Fintype.card F) s t k r j u := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hdim : Module.finrank F (modifiedSimplexCode1 F u s t k) = k :=
    finrank_modifiedSimplexCode1 F hs hu huk
  have hcard : Fintype.card (ModifiedSimplex1Idx F u s t k) =
      t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) -
        ∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1) :=
    card_modifiedSimplex1Idx F hs hst hu huk
  rw [InformationTheory.subcodeSupportWeightDist_eq_card_filter_euclideanDual
    (isGeneratorMatrix_modifiedSimplexGen1 F u s t k)
    (linearIndependent_row_modifiedSimplexGen1 F hs hu huk)
    (by rw [hdim]; exact hrk) j, Fintype.card_fin]
  let S_W : Finset (Submodule F (Fin k → F)) :=
    Finset.univ.filter fun W : Submodule F (Fin k → F) ↦
      Module.finrank F W = k - r ∧
        Fintype.card (ModifiedSimplex1Idx F u s t k) -
          colMemSubspaceCount (modifiedSimplexGen1 F u s t k) W = j
  let φ : Submodule F (Fin k → F) → (Fin s → ℕ) :=
    fun W i ↦ Module.finrank F ↥(coordPrefixSubspace F k (u (i.1 + 1)) ⊓ W)
  have hmaps : ∀ W ∈ S_W, φ W ∈ modifiedSimplex1Z (Fintype.card F) s t k r j u := by
    intro W hW
    obtain ⟨hWdim, hWj⟩ := (Finset.mem_filter.mp hW).2
    rw [mem_modifiedSimplex1Z]
    have huik : ∀ i : Fin s, u (i.1 + 1) ≤ k :=
      fun i ↦ huk ▸ le_of_lt_succ hu (by have := i.isLt; omega) le_rfl
    have h2 : ∀ i : Fin s,
        max 0 (u (i.1 + 1) - r) ≤ φ W i ∧ φ W i ≤ min (u (i.1 + 1)) (k - r) := by
      intro i
      have hge : u (i.1 + 1) - r ≤ φ W i :=
        finrank_inf_coordPrefixSubspace_ge (huik i) hWdim
      have hle1 : φ W i ≤ u (i.1 + 1) := by
        simpa [φ, finrank_coordPrefixSubspace (huik i)] using
          Submodule.finrank_mono (inf_le_left : coordPrefixSubspace F k (u (i.1 + 1)) ⊓ W ≤ _)
      have hle2 : φ W i ≤ k - r := by
        simpa [φ, hWdim] using
          Submodule.finrank_mono (inf_le_right : coordPrefixSubspace F k (u (i.1 + 1)) ⊓ W ≤ W)
      omega
    have h1 : ∀ i : Fin s,
        extendSeq s (k - r) (φ W) i.1 ≤ extendSeq s (k - r) (φ W) (i.1 + 1) ∧
        extendSeq s (k - r) (φ W) (i.1 + 1) - extendSeq s (k - r) (φ W) i.1 ≤
          u (i.1 + 1) - u i.1 := by
      intro i
      rw [extendSeq_succ_fin]
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · rw [hi0, extendSeq_zero, hu0, Nat.sub_zero, Nat.sub_zero]
        have hle : φ W i ≤ u (i.1 + 1) := (le_min_iff.mp (h2 i).2).1
        rw [hi0] at hle
        exact ⟨Nat.zero_le _, hle⟩
      · let i' : Fin s := ⟨i.1 - 1, by omega⟩
        have heq : extendSeq s (k - r) (φ W) i.1 = φ W i' :=
          extendSeq_of_one_le_le (φ W) hipos (by omega)
        have hi'1 : u (i'.1 + 1) = u i.1 := by simp [i', show i.1 - 1 + 1 = i.1 by omega]
        rw [heq]
        have hsub : coordPrefixSubspace F k (u (i'.1 + 1)) ≤
            coordPrefixSubspace F k (u (i.1 + 1)) :=
          coordPrefixSubspace_mono F k (by rw [hi'1]; exact (hu i.1 (by omega)).le)
        have hmono : φ W i' ≤ φ W i := Submodule.finrank_mono (inf_le_inf_right W hsub)
        have hdiff : φ W i - φ W i' ≤ u (i.1 + 1) - u i.1 := by
          have hd := finrank_inf_sub_le hsub W
          rw [finrank_coordPrefixSubspace (huik i), finrank_coordPrefixSubspace (huik i')] at hd
          change φ W i - φ W i' ≤ u (i.1 + 1) - u (i'.1 + 1) at hd
          rwa [hi'1] at hd
        exact ⟨hmono, hdiff⟩
    refine ⟨h1, h2, ?_⟩
    have hcol := colMemSubspaceCount_modifiedSimplexGen1 F (u := u) hst W
    rw [hWdim, ← sum_fin_eq_sum_Icc] at hcol
    change colMemSubspaceCount (modifiedSimplexGen1 F u s t k) W =
      t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) -
        ∑ i : Fin s, (Fintype.card F ^ φ W i - 1) / (Fintype.card F - 1) at hcol
    have hcol_le := InformationTheory.colMemSubspaceCount_le_card (modifiedSimplexGen1 F u s t k) W
    have hsub_k := pow_sub_one_div_sub_eq hq (by omega : k - r ≤ k)
    have hle_k := pow_sub_one_div_mono hq (by omega : k - r ≤ k)
    have hv_le :
        (∑ i : Fin s, (Fintype.card F ^ φ W i - 1) / (Fintype.card F - 1)) ≤
          t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) := by
      have hterm : ∀ i : Fin s,
          (Fintype.card F ^ φ W i - 1) / (Fintype.card F - 1) ≤
            (Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1) :=
        fun i ↦ pow_sub_one_div_mono hq (le_min_iff.mp (h2 i).2).2
      calc (∑ i : Fin s, (Fintype.card F ^ φ W i - 1) / (Fintype.card F - 1))
          ≤ ∑ _i : Fin s, (Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = s * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) := by simp
        _ ≤ t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) :=
            Nat.mul_le_mul_right _ hst
    have hmul_k :
        t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) =
          t * ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)) +
          t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) := by
      rw [← mul_add, show
        (Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1) +
          (Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1) =
        (Fintype.card F ^ k - 1) / (Fintype.card F - 1) by omega]
    have hB_le_A :
        (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)) ≤
          t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) := by
      have hterm : ∀ i ∈ Finset.Icc 1 s,
          (Fintype.card F ^ u i - 1) / (Fintype.card F - 1) ≤
            (Fintype.card F ^ k - 1) / (Fintype.card F - 1) := by
        intro i hi
        have his := (Finset.mem_Icc.mp hi).2
        exact pow_sub_one_div_mono hq (huk ▸ le_of_lt_succ hu (by omega) le_rfl)
      calc (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1))
          ≤ ∑ _i ∈ Finset.Icc 1 s, (Fintype.card F ^ k - 1) / (Fintype.card F - 1) :=
            Finset.sum_le_sum hterm
        _ = s * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) := by simp
        _ ≤ t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) :=
            Nat.mul_le_mul_right _ hst
    rw [hcard, hcol] at hWj hcol_le
    rw [sum_fin_eq_sum_Icc s fun i ↦ (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)]
    omega
  change S_W.card = modifiedSimplex1SSWD (Fintype.card F) s t k r j u
  rw [Finset.card_eq_sum_card_fiberwise hmaps, modifiedSimplex1SSWD_def]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  obtain ⟨hv1, hv2, hv3⟩ := (mem_modifiedSimplex1Z (Fintype.card F) s t k r j u v).mp hv
  let U_ext : ℕ → Submodule F (Fin k → F) :=
    fun i ↦ coordPrefixSubspace F k (if i ≤ s + 1 then u i else k)
  let v_ext : ℕ → ℕ := extendSeqMono s (k - r) v
  have hU_mono : Monotone U_ext := by
    intro a b hab
    dsimp only [U_ext]
    refine coordPrefixSubspace_mono F k ?_
    split_ifs with ha hb hb
    · exact le_of_lt_succ hu hab hb
    · exact huk ▸ le_of_lt_succ hu ha le_rfl
    · omega
    · exact le_rfl
  have hU0 : U_ext 0 = ⊥ := by simp [U_ext, hu0]
  have hv_step : ∀ i ≤ s, extendSeq s (k - r) v i ≤ extendSeq s (k - r) v (i + 1) := by
    intro i his
    rcases eq_or_lt_of_le his with hi_eq | hilt
    · rw [hi_eq, extendSeq_succ_top, extendSeq_of_one_le_le v hs le_rfl]
      exact (le_min_iff.mp (hv2 ⟨s - 1, by omega⟩).2).2
    · exact (hv1 ⟨i, hilt⟩).1
  have hv_mono : Monotone v_ext := monotone_extendSeqMono hv_step
  have hv0 : v_ext 0 = 0 := by simp [v_ext]
  have hU_top : U_ext (s + 1) = ⊤ := by simp [U_ext, huk]
  have hv_top : v_ext (s + 1) = k - r := by simp [v_ext]
  have hfiber : (S_W.filter fun W ↦ φ W = v).card =
      Submodule.flagSubspaceCount (s + 1) U_ext v_ext := by
    rw [Submodule.flagSubspaceCount_def,
      ← Nat.subtype_card (S_W.filter fun W ↦ φ W = v) (fun _ ↦ Finset.mem_filter)]
    have hto : ∀ W : Submodule F (Fin k → F),
        W ∈ S_W ∧ φ W = v →
        W ≤ U_ext (s + 1) ∧ Module.finrank F W = v_ext (s + 1) ∧
          ∀ i, 1 ≤ i → i ≤ s + 1 → Module.finrank F ↥(U_ext i ⊓ W) = v_ext i := by
      rintro W ⟨hW_SW, hW_phi⟩
      obtain ⟨hWdim, _⟩ := (Finset.mem_filter.mp hW_SW).2
      refine ⟨hU_top ▸ le_top, hv_top.symm ▸ hWdim, fun i hi1 his ↦ ?_⟩
      change _ = extendSeqMono s (k - r) v i
      rw [extendSeqMono_eq_of_le v his]
      rcases eq_or_lt_of_le his with hi_eq | hilt
      · rw [hi_eq, hU_top, top_inf_eq, extendSeq_succ_top]
        exact hWdim
      · have hi_s : i ≤ s := by omega
        have hUi : U_ext i = coordPrefixSubspace F k (u i) := by simp [U_ext, his]
        have hvi : extendSeq s (k - r) v i = v ⟨i - 1, by omega⟩ :=
          extendSeq_of_one_le_le v hi1 hi_s
        have hi_eq' : (⟨i - 1, by omega⟩ : Fin s).1 + 1 = i := by dsimp; omega
        have hphi_i : φ W ⟨i - 1, by omega⟩ = v ⟨i - 1, by omega⟩ :=
          congrFun hW_phi ⟨i - 1, by omega⟩
        dsimp only [φ] at hphi_i
        rw [hi_eq'] at hphi_i
        rw [hUi, hvi, hphi_i]
    have hinv : ∀ V : Submodule F (Fin k → F),
        (V ≤ U_ext (s + 1) ∧ Module.finrank F V = v_ext (s + 1) ∧
          ∀ i, 1 ≤ i → i ≤ s + 1 → Module.finrank F ↥(U_ext i ⊓ V) = v_ext i) →
        V ∈ S_W ∧ φ V = v := by
      rintro V ⟨_, hVdim0, hVflag⟩
      have hVdim : Module.finrank F V = k - r := hVdim0.trans hv_top
      have hphi : ∀ i : Fin s, φ V i = v i := by
        intro i
        have h1 := hVflag (i.1 + 1) (Nat.succ_pos i.1) (by omega)
        have hUi : U_ext (i.1 + 1) = coordPrefixSubspace F k (u (i.1 + 1)) := by
          simp [U_ext, show i.1 + 1 ≤ s + 1 by omega]
        have hvi : v_ext (i.1 + 1) = v i := by
          change extendSeqMono s (k - r) v (i.1 + 1) = v i
          rw [extendSeqMono_eq_of_le v (by omega), extendSeq_succ_fin]
        rwa [hUi, hvi] at h1
      have hcol := colMemSubspaceCount_modifiedSimplexGen1 F (u := u) hst V
      rw [hVdim, ← sum_fin_eq_sum_Icc] at hcol
      change colMemSubspaceCount (modifiedSimplexGen1 F u s t k) V =
        t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) -
          ∑ i : Fin s, (Fintype.card F ^ φ V i - 1) / (Fintype.card F - 1) at hcol
      simp_rw [hphi] at hcol
      have hsub_k := pow_sub_one_div_sub_eq hq (by omega : k - r ≤ k)
      have hle_k := pow_sub_one_div_mono hq (by omega : k - r ≤ k)
      have hv_le :
          (∑ i : Fin s, (Fintype.card F ^ v i - 1) / (Fintype.card F - 1)) ≤
            t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) := by
        have hterm : ∀ i : Fin s,
            (Fintype.card F ^ v i - 1) / (Fintype.card F - 1) ≤
              (Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1) :=
          fun i ↦ pow_sub_one_div_mono hq (le_min_iff.mp (hv2 i).2).2
        calc (∑ i : Fin s, (Fintype.card F ^ v i - 1) / (Fintype.card F - 1))
            ≤ ∑ _i : Fin s, (Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = s * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) := by simp
          _ ≤ t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) :=
              Nat.mul_le_mul_right _ hst
      have hmul_k :
          t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) =
            t * ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)) +
            t * ((Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1)) := by
        rw [← mul_add, show
          (Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1) +
            (Fintype.card F ^ (k - r) - 1) / (Fintype.card F - 1) =
          (Fintype.card F ^ k - 1) / (Fintype.card F - 1) by omega]
      have hB_le_A :
          (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)) ≤
            t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) := by
        have hterm : ∀ i ∈ Finset.Icc 1 s,
            (Fintype.card F ^ u i - 1) / (Fintype.card F - 1) ≤
              (Fintype.card F ^ k - 1) / (Fintype.card F - 1) := by
          intro i hi
          have his := (Finset.mem_Icc.mp hi).2
          exact pow_sub_one_div_mono hq (huk ▸ le_of_lt_succ hu (by omega) le_rfl)
        calc (∑ i ∈ Finset.Icc 1 s, (Fintype.card F ^ u i - 1) / (Fintype.card F - 1))
            ≤ ∑ _i ∈ Finset.Icc 1 s, (Fintype.card F ^ k - 1) / (Fintype.card F - 1) :=
              Finset.sum_le_sum hterm
          _ = s * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) := by simp
          _ ≤ t * ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) :=
              Nat.mul_le_mul_right _ hst
      have hVj : Fintype.card (ModifiedSimplex1Idx F u s t k) -
          colMemSubspaceCount (modifiedSimplexGen1 F u s t k) V = j := by
        rw [sum_fin_eq_sum_Icc s fun i ↦ (Fintype.card F ^ u i - 1) / (Fintype.card F - 1)] at hv3
        rw [hcard, hcol]
        omega
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVdim, hVj⟩, funext hphi⟩
    exact Nat.card_congr
      { toFun := fun W ↦ ⟨W.1, hto W.1 W.2⟩
        invFun := fun V ↦ ⟨V.1, hinv V.1 V.2⟩
        left_inv := fun W ↦ Subtype.ext rfl
        right_inv := fun V ↦ Subtype.ext rfl }
  rw [hfiber, Submodule.flagSubspaceCount_eq_prod (s + 1) hU_mono hU0 hv_mono hv0,
    Nat.card_eq_fintype_card]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  obtain ⟨hi1, his⟩ := Finset.mem_Icc.mp hi
  have hUi : Module.finrank F (U_ext i) = u i := by
    have hUeq : U_ext i = coordPrefixSubspace F k (u i) := by simp [U_ext, his]
    rw [hUeq, finrank_coordPrefixSubspace (huk ▸ le_of_lt_succ hu his le_rfl)]
  have hUi1 : Module.finrank F (U_ext (i - 1)) = u (i - 1) := by
    have hUeq : U_ext (i - 1) = coordPrefixSubspace F k (u (i - 1)) := by
      simp [U_ext, show i - 1 ≤ s + 1 by omega]
    rw [hUeq, finrank_coordPrefixSubspace (huk ▸ le_of_lt_succ hu (by omega) le_rfl)]
  have hvi : v_ext i = extendSeq s (k - r) v i := extendSeqMono_eq_of_le v his
  have hvi1 : v_ext (i - 1) = extendSeq s (k - r) v (i - 1) :=
    extendSeqMono_eq_of_le v (by omega)
  rw [hUi, hUi1, hvi, hvi1]

private lemma qAdic_range_sum_eq_iff {q : ℕ} (hq : 2 ≤ q) :
    ∀ (n : ℕ) (c₁ c₂ : ℕ → ℕ), (∀ a < n, c₁ a < q ∧ c₂ a < q) →
      (∑ a ∈ Finset.range n, c₁ a * q ^ a) = ∑ a ∈ Finset.range n, c₂ a * q ^ a →
      ∀ a < n, c₁ a = c₂ a
  | 0, _, _, _, _, a, ha => absurd ha (Nat.not_lt_zero a)
  | n + 1, c₁, c₂, hlt, heq, a, ha => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq
    simp only [pow_zero, mul_one] at heq
    have hpow : ∀ (c : ℕ → ℕ),
        (∑ x ∈ Finset.range n, c (x + 1) * q ^ (x + 1)) =
          q * ∑ x ∈ Finset.range n, c (x + 1) * q ^ x := by
      intro c
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pow_succ', ← mul_assoc, mul_comm (c (x + 1)) q, mul_assoc]
    rw [hpow c₁, hpow c₂] at heq
    have hc0 : c₁ 0 = c₂ 0 := by
      have hmod := congrArg (· % q) heq
      rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt (hlt 0 (Nat.succ_pos n)).1,
        Nat.mod_eq_of_lt (hlt 0 (Nat.succ_pos n)).2] at hmod
      exact hmod
    have hrest : (∑ x ∈ Finset.range n, c₁ (x + 1) * q ^ x) =
        ∑ x ∈ Finset.range n, c₂ (x + 1) * q ^ x := by
      have hmul : q * (∑ x ∈ Finset.range n, c₁ (x + 1) * q ^ x) =
          q * ∑ x ∈ Finset.range n, c₂ (x + 1) * q ^ x := by omega
      exact Nat.mul_left_cancel (by omega) hmul
    have ih := qAdic_range_sum_eq_iff hq n (fun x ↦ c₁ (x + 1)) (fun x ↦ c₂ (x + 1))
      (fun x hx ↦ hlt (x + 1) (Nat.succ_lt_succ hx)) hrest
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · exact hc0
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hapos
      exact ih b (by omega)

/-- For `2 ≤ q` and `s ≤ q - 1` (covering `1 ≤ s ≤ q - 1` in Remark 3.4),
`modifiedSimplex1Z q s t k r j u` has cardinality at most `1` by monotonicity of `v` and uniqueness
of base-`q` expansions. -/
theorem card_modifiedSimplex1Z_le_one {q s t k r j : ℕ} (hq : 2 ≤ q) (hsq : s ≤ q - 1)
    (u : ℕ → ℕ) :
    (modifiedSimplex1Z q s t k r j u).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
  have hmem : ∀ {v}, v ∈ modifiedSimplex1Z q s t k r j u →
      (∀ i : Fin s, extendSeq s (k - r) v i.1 ≤ extendSeq s (k - r) v (i.1 + 1) ∧
        extendSeq s (k - r) v (i.1 + 1) - extendSeq s (k - r) v i.1 ≤ u (i.1 + 1) - u i.1) ∧
      (∀ i : Fin s, max 0 (u (i.1 + 1) - r) ≤ v i ∧ v i ≤ min (u (i.1 + 1)) (k - r)) ∧
      t * ((q ^ k - q ^ (k - r)) / (q - 1)) + ∑ i : Fin s, (q ^ v i - 1) / (q - 1) =
        j + ∑ i : Fin s, (q ^ u (i.1 + 1) - 1) / (q - 1) :=
    fun hv ↦ (mem_modifiedSimplex1Z q s t k r j u _).mp hv
  obtain ⟨hv₁1, hv₁2, hv₁3⟩ := hmem hv₁
  obtain ⟨hv₂1, hv₂2, hv₂3⟩ := hmem hv₂
  have hsum_eq :
      (∑ i : Fin s, (q ^ v₁ i - 1) / (q - 1)) = ∑ i : Fin s, (q ^ v₂ i - 1) / (q - 1) := by
    omega
  let c : (Fin s → ℕ) → ℕ → ℕ := fun v a ↦ (Finset.univ.filter fun i : Fin s ↦ a < v i).card
  have hexpand : ∀ v : Fin s → ℕ, (∀ i : Fin s, v i ≤ k) →
      (∑ i : Fin s, (q ^ v i - 1) / (q - 1)) = ∑ a ∈ Finset.range (k + 1), c v a * q ^ a := by
    intro v hv_le
    have hterm : ∀ i : Fin s, (q ^ v i - 1) / (q - 1) =
        ∑ a ∈ Finset.range (k + 1), if a < v i then q ^ a else 0 := by
      intro i
      rw [pow_sub_one_div_eq_sum hq, ← Finset.sum_filter]
      congr 1
      ext a
      simp only [Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ha ↦ ⟨by have := hv_le i; omega, ha⟩, fun h ↦ h.2⟩
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hle_k : ∀ {v}, v ∈ modifiedSimplex1Z q s t k r j u → ∀ i : Fin s, v i ≤ k := by
    intro v hv i
    have hle := (le_min_iff.mp ((hmem hv).2.1 i).2).2
    omega
  rw [hexpand v₁ (hle_k hv₁), hexpand v₂ (hle_k hv₂)] at hsum_eq
  have hc_lt : ∀ a < k + 1, c v₁ a < q ∧ c v₂ a < q := fun a _ ↦
    ⟨(Finset.card_filter_le _ _).trans_lt (by simpa using by omega : Fintype.card (Fin s) < q),
     (Finset.card_filter_le _ _).trans_lt (by simpa using by omega : Fintype.card (Fin s) < q)⟩
  have hc_eq : ∀ a < k + 1, c v₁ a = c v₂ a :=
    qAdic_range_sum_eq_iff hq (k + 1) (c v₁) (c v₂) hc_lt hsum_eq
  have hmono : ∀ {v : Fin s → ℕ},
      (∀ i : Fin s, extendSeq s (k - r) v i.1 ≤ extendSeq s (k - r) v (i.1 + 1) ∧
        extendSeq s (k - r) v (i.1 + 1) - extendSeq s (k - r) v i.1 ≤ u (i.1 + 1) - u i.1) →
      Monotone v := by
    intro v hv1 a b hab
    have hstep : ∀ n (hn : a.1 + n < s), v a ≤ v ⟨a.1 + n, hn⟩ := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have ih' := ih (by omega)
        have hsucc := (hv1 ⟨a.1 + n + 1, hn⟩).1
        have hL : extendSeq s (k - r) v (⟨a.1 + n + 1, hn⟩ : Fin s).1 =
            v ⟨a.1 + n, by omega⟩ :=
          extendSeq_succ_fin s (k - r) v ⟨a.1 + n, by omega⟩
        rw [extendSeq_succ_fin, hL] at hsucc
        exact ih'.trans hsucc
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
    have hfin : b = ⟨a.1 + n, by omega⟩ := Fin.ext hn
    rw [hfin]
    exact hstep n (by omega)
  have hm₁ : Monotone v₁ := hmono hv₁1
  have hm₂ : Monotone v₂ := hmono hv₂1
  have hle_of : ∀ {w₁ w₂ : Fin s → ℕ}, Monotone w₁ → Monotone w₂ →
      (∀ i : Fin s, w₂ i ≤ k) → (∀ a < k + 1, c w₁ a = c w₂ a) → ∀ i : Fin s, w₁ i ≤ w₂ i := by
    intro w₁ w₂ hw₁ hw₂ hw₂k hcw i
    by_contra hlt
    push Not at hlt
    let a := w₂ i
    have hsub1 : (Finset.univ.filter fun j : Fin s ↦ a < w₂ j) ⊆
        Finset.univ.filter fun j : Fin s ↦ i < j := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hji
      exact absurd (hw₂ (not_lt.mp hji)) (not_le.mpr hj.2)
    have hsub2 : (Finset.univ.filter fun j : Fin s ↦ i ≤ j) ⊆
        Finset.univ.filter fun j : Fin s ↦ a < w₁ j := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ j, lt_of_lt_of_le hlt (hw₁ hj.2)⟩
    have hlt_filter : (Finset.univ.filter fun j : Fin s ↦ i < j).card <
        (Finset.univ.filter fun j : Fin s ↦ i ≤ j).card := by
      refine Finset.card_lt_card ⟨fun j hj ↦ ?_, fun hnot ↦ ?_⟩
      · rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ j, hj.2.le⟩
      · have hi_mem : i ∈ Finset.univ.filter fun j : Fin s ↦ i ≤ j :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩
        have := (Finset.mem_filter.mp (hnot hi_mem)).2
        exact lt_irrefl i this
    have hc1 := (Finset.card_le_card hsub1).trans_lt hlt_filter
    have hc2 := Finset.card_le_card hsub2
    have heq_a := hcw a (by have := hw₂k i; omega)
    dsimp only [c] at heq_a
    omega
  ext i
  exact le_antisymm
    (hle_of hm₁ hm₂ (hle_k hv₂) hc_eq i)
    (hle_of hm₂ hm₁ (hle_k hv₁) (fun a ha ↦ (hc_eq a ha).symm) i)

private lemma weightDistribution_modifiedSimplexCode1_zero (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (u : ℕ → ℕ) (s t k : ℕ) :
    (modifiedSimplexCode1 F u s t k :
      Set (ModifiedSimplex1Idx F u s t k → F)).weightDistribution 0 = 1 :=
  Set.weightDistribution_zero (modifiedSimplexCode1 F u s t k).zero_mem

private lemma modifiedSimplex1_d_pos {q s t k : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (hst : s ≤ t)
    {u : ℕ → ℕ} (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    1 ≤ t * q ^ (k - 1) - ∑ i ∈ Finset.Icc 1 s, q ^ (u i - 1) := by
  have hk2 : 2 ≤ k := two_le_of_lt_succ hs hu huk
  have h1 : ∀ i ∈ Finset.Icc 1 s, q ^ (u i - 1) ≤ q ^ (k - 1) := by
    intro i hi
    have his := (Finset.mem_Icc.mp hi).2
    have huik : u i < k := huk ▸ lt_of_lt_succ hu (by omega) le_rfl
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hsum_le : (∑ i ∈ Finset.Icc 1 s, q ^ (u i - 1)) ≤ s * q ^ (k - 1) :=
    (Finset.sum_le_sum h1).trans (by simp)
  have hle_t : s * q ^ (k - 1) ≤ t * q ^ (k - 1) := Nat.mul_le_mul_right _ hst
  have hlt_s : (∑ i ∈ Finset.Icc 1 s, q ^ (u i - 1)) < s * q ^ (k - 1) := by
    have h1_mem : 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨le_rfl, hs⟩
    have hu1_lt : u 1 < k := huk ▸ lt_of_lt_succ hu (by omega : 1 < s + 1) le_rfl
    have hpow_lt : q ^ (u 1 - 1) < q ^ (k - 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    have hsplit := Finset.sum_erase_add (Finset.Icc 1 s) (fun i ↦ q ^ (u i - 1))
      (a := 1) h1_mem
    have hrest : (∑ i ∈ (Finset.Icc 1 s).erase 1, q ^ (u i - 1)) ≤ (s - 1) * q ^ (k - 1) := by
      have h2 : (∑ i ∈ (Finset.Icc 1 s).erase 1, q ^ (u i - 1)) ≤
          ∑ _i ∈ (Finset.Icc 1 s).erase 1, q ^ (k - 1) :=
        Finset.sum_le_sum fun i hi ↦ h1 i (Finset.mem_of_mem_erase hi)
      rw [Finset.sum_const, Finset.card_erase_of_mem h1_mem, Nat.card_Icc,
        show s + 1 - 1 - 1 = s - 1 by omega, smul_eq_mul] at h2
      exact h2
    have hsmul : q ^ (k - 1) + (s - 1) * q ^ (k - 1) = s * q ^ (k - 1) := by
      rw [← one_add_mul, Nat.add_sub_of_le hs]
    omega
  omega

private lemma modifiedSimplex1Z_one_iff {q s t k w : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (hst : s ≤ t)
    {u : ℕ → ℕ} (hu0 : u 0 = 0) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k)
    (v : Fin s → ℕ) :
    v ∈ modifiedSimplex1Z q s t k 1 w u ↔
      ∃ m ≤ s,
        (v = fun i : Fin s ↦ if i.1 + 1 ≤ m then u (i.1 + 1) else u (i.1 + 1) - 1) ∧
        w = (t * q ^ (k - 1) - ∑ i ∈ Finset.Icc 1 s, q ^ (u i - 1)) +
          ∑ i ∈ Finset.Icc 1 m, q ^ (u i - 1) := by
  have hk2 : 2 ≤ k := two_le_of_lt_succ hs hu huk
  have hd_pos := modifiedSimplex1_d_pos hq hs hst hu huk
  have hdiv_k := pow_sub_pow_div_pred hq (by omega : 1 ≤ k)
  have hdiff_tail : ∀ m ≤ s,
      (∑ i ∈ Finset.Icc (m + 1) s, (q ^ u i - 1) / (q - 1)) -
        (∑ i ∈ Finset.Icc (m + 1) s, (q ^ (u i - 1) - 1) / (q - 1)) =
      ∑ i ∈ Finset.Icc (m + 1) s, q ^ (u i - 1) := by
    intro m hm
    have hterm : ∀ i ∈ Finset.Icc (m + 1) s,
        (q ^ (u i - 1) - 1) / (q - 1) + q ^ (u i - 1) = (q ^ u i - 1) / (q - 1) := by
      intro i hi
      obtain ⟨hi1, his⟩ := Finset.mem_Icc.mp hi
      have hui : 1 ≤ u i := le_trans (by omega : 1 ≤ i) (id_le_of_lt_succ hu (i := i) (by omega))
      have hsub := pow_sub_one_div_sub_eq hq (by omega : u i - 1 ≤ u i)
      have hpow := pow_sub_pow_div_pred hq hui
      have hmono := pow_sub_one_div_mono hq (by omega : u i - 1 ≤ u i)
      omega
    have hadd : (∑ i ∈ Finset.Icc (m + 1) s, (q ^ (u i - 1) - 1) / (q - 1)) +
        (∑ i ∈ Finset.Icc (m + 1) s, q ^ (u i - 1)) =
        ∑ i ∈ Finset.Icc (m + 1) s, (q ^ u i - 1) / (q - 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hterm
    omega
  have hle_tail : ∀ m ≤ s,
      (∑ i ∈ Finset.Icc (m + 1) s, (q ^ (u i - 1) - 1) / (q - 1)) ≤
        ∑ i ∈ Finset.Icc (m + 1) s, (q ^ u i - 1) / (q - 1) :=
    fun m _ ↦ Finset.sum_le_sum fun i _ ↦ pow_sub_one_div_mono hq (Nat.sub_le _ 1)
  have hsplit_v_fn : ∀ m ≤ s,
      (∑ i : Fin s,
        (q ^ (if i.1 + 1 ≤ m then u (i.1 + 1) else u (i.1 + 1) - 1) - 1) / (q - 1)) =
      (∑ i ∈ Finset.Icc 1 m, (q ^ u i - 1) / (q - 1)) +
      (∑ i ∈ Finset.Icc (m + 1) s, (q ^ (u i - 1) - 1) / (q - 1)) := by
    intro m hm
    rw [sum_fin_eq_sum_Icc s fun i ↦ (q ^ (if i ≤ m then u i else u i - 1) - 1) / (q - 1),
      sum_Icc_split (by omega : 1 ≤ m + 1) hm]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_left (Finset.mem_Icc.mp hi).2]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_right (by have := (Finset.mem_Icc.mp hi).1; omega)]
  rw [mem_modifiedSimplex1Z, hdiv_k]
  constructor
  · rintro ⟨hv1, hv2, hv3⟩
    have hv_le_u : ∀ i ≤ s + 1, extendSeq s (k - 1) v i ≤ u i := by
      intro i his
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp
      · rcases eq_or_lt_of_le his with hi_eq | hilt
        · rw [hi_eq, extendSeq_succ_top, huk]
          exact Nat.sub_le k 1
        · rw [extendSeq_of_one_le_le v hipos (by omega)]
          have hle : v ⟨i - 1, by omega⟩ ≤ u (i - 1 + 1) :=
            (le_min_iff.mp (hv2 ⟨i - 1, by omega⟩).2).1
          rw [show i - 1 + 1 = i by omega] at hle
          exact hle
    let δ : ℕ → ℕ := fun i ↦ u i - extendSeq s (k - 1) v i
    have hδ_mono : ∀ i ≤ s, δ i ≤ δ (i + 1) := by
      intro i his
      dsimp only [δ]
      have h1 := hv_le_u i (by omega)
      have h2 := hv_le_u (i + 1) (by omega)
      rcases eq_or_lt_of_le his with hi_eq | hilt
      · rw [hi_eq, extendSeq_succ_top, huk, extendSeq_of_one_le_le v hs le_rfl]
        have hmin : max 0 (u (s - 1 + 1) - 1) ≤ v ⟨s - 1, by omega⟩ :=
          (hv2 ⟨s - 1, by omega⟩).1
        have hle_max : u (s - 1 + 1) - 1 ≤ v ⟨s - 1, by omega⟩ :=
          le_trans (le_max_right _ _) hmin
        rw [show s - 1 + 1 = s by omega] at hle_max
        omega
      · have hmono : extendSeq s (k - 1) v i ≤ extendSeq s (k - 1) v (i + 1) :=
          (hv1 ⟨i, hilt⟩).1
        have hstep : extendSeq s (k - 1) v (i + 1) - extendSeq s (k - 1) v i ≤ u (i + 1) - u i :=
          (hv1 ⟨i, hilt⟩).2
        have hui : u i ≤ u (i + 1) := (hu i his).le
        zify [h1, h2, hmono, hui]
        omega
    have hδ0 : δ 0 = 0 := by simp [δ, hu0]
    have hδs : δ (s + 1) = 1 := by
      dsimp only [δ]
      rw [extendSeq_succ_top, huk]
      omega
    obtain ⟨m, ⟨hm_icc, hm_char⟩, _⟩ := monotone_zero_one_classify hδ_mono hδ0 hδs
    have hm : m ≤ s := (Finset.mem_Icc.mp hm_icc).2
    have hv_eq : v = fun i : Fin s ↦ if i.1 + 1 ≤ m then u (i.1 + 1) else u (i.1 + 1) - 1 := by
      ext i
      have hchar := hm_char (i.1 + 1) (by omega)
      have hle := hv_le_u (i.1 + 1) (by omega)
      dsimp only [δ] at hchar
      rw [extendSeq_succ_fin] at hchar hle
      split_ifs at hchar ⊢ <;> omega
    refine ⟨m, hm, hv_eq, ?_⟩
    rw [hv_eq, hsplit_v_fn m hm, sum_fin_eq_sum_Icc s fun i ↦ (q ^ u i - 1) / (q - 1),
      sum_Icc_split (by omega : 1 ≤ m + 1) hm fun i ↦ (q ^ u i - 1) / (q - 1)] at hv3
    have hdt := hdiff_tail m hm
    have hlt := hle_tail m hm
    have hsp := sum_Icc_split (by omega : 1 ≤ m + 1) hm fun i ↦ q ^ (u i - 1)
    rw [hsp] at hd_pos ⊢
    rw [← Nat.sub_sub] at hd_pos ⊢
    omega
  · rintro ⟨m, hm, rfl, rfl⟩
    have hv_ext : ∀ i ≤ s + 1,
        extendSeq s (k - 1)
          (fun j : Fin s ↦ if j.1 + 1 ≤ m then u (j.1 + 1) else u (j.1 + 1) - 1) i =
        if i ≤ m then u i else u i - 1 := by
      intro i his
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp [hu0]
      · rcases eq_or_lt_of_le his with hi_eq | hilt
        · rw [hi_eq, extendSeq_succ_top, ite_eq_right (by omega), huk]
        · rw [extendSeq_of_one_le_le _ hipos (by omega)]
          simp [show i - 1 + 1 = i by omega]
    have h2 : ∀ i : Fin s,
        max 0 (u (i.1 + 1) - 1) ≤ (if i.1 + 1 ≤ m then u (i.1 + 1) else u (i.1 + 1) - 1) ∧
        (if i.1 + 1 ≤ m then u (i.1 + 1) else u (i.1 + 1) - 1) ≤ min (u (i.1 + 1)) (k - 1) := by
      intro i
      have hui : 1 ≤ u (i.1 + 1) :=
        le_trans (Nat.succ_pos i.1) (id_le_of_lt_succ hu (i := i.1 + 1) (by have := i.isLt; omega))
      have huik : u (i.1 + 1) ≤ k - 1 := by
        have := huk ▸ lt_of_lt_succ hu (by have := i.isLt; omega : i.1 + 1 < s + 1) le_rfl
        omega
      split_ifs <;> omega
    have h1 : ∀ i : Fin s,
        extendSeq s (k - 1)
          (fun j : Fin s ↦ if j.1 + 1 ≤ m then u (j.1 + 1) else u (j.1 + 1) - 1) i.1 ≤
        extendSeq s (k - 1)
          (fun j : Fin s ↦ if j.1 + 1 ≤ m then u (j.1 + 1) else u (j.1 + 1) - 1) (i.1 + 1) ∧
        extendSeq s (k - 1)
          (fun j : Fin s ↦ if j.1 + 1 ≤ m then u (j.1 + 1) else u (j.1 + 1) - 1) (i.1 + 1) -
        extendSeq s (k - 1)
          (fun j : Fin s ↦ if j.1 + 1 ≤ m then u (j.1 + 1) else u (j.1 + 1) - 1) i.1 ≤
          u (i.1 + 1) - u i.1 := by
      intro i
      rw [hv_ext i.1 (by have := i.isLt; omega), hv_ext (i.1 + 1) (by have := i.isLt; omega)]
      have hlt := hu i.1 (by have := i.isLt; omega)
      have hui : 1 ≤ u (i.1 + 1) :=
        le_trans (Nat.succ_pos i.1) (id_le_of_lt_succ hu (i := i.1 + 1) (by have := i.isLt; omega))
      split_ifs <;> omega
    refine ⟨h1, h2, ?_⟩
    rw [hsplit_v_fn m hm, sum_fin_eq_sum_Icc s fun i ↦ (q ^ u i - 1) / (q - 1),
      sum_Icc_split (by omega : 1 ≤ m + 1) hm fun i ↦ (q ^ u i - 1) / (q - 1)]
    have hdt := hdiff_tail m hm
    have hlt := hle_tail m hm
    have hsp := sum_Icc_split (by omega : 1 ≤ m + 1) hm fun i ↦ q ^ (u i - 1)
    rw [hsp] at hd_pos ⊢
    rw [← Nat.sub_sub] at hd_pos ⊢
    omega

private lemma strictMono_modifiedSimplex1_weight {q : ℕ} (hq : 2 ≤ q) (d : ℕ) (u : ℕ → ℕ) :
    StrictMono (fun m : ℕ ↦ d + ∑ i ∈ Finset.Icc 1 m, q ^ (u i - 1)) := by
  intro a b hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hpos : 0 < q ^ (u (a + 1) - 1) := Nat.pow_pos (by omega)
  have had := Finset.sum_erase_add (Finset.Icc 1 (a + k + 1)) (fun i ↦ q ^ (u i - 1))
    (a := a + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hsub2 : Finset.Icc 1 a ⊆ (Finset.Icc 1 (a + k + 1)).erase (a + 1) := by
    intro i hi
    simp only [Finset.mem_erase, Finset.mem_Icc] at hi ⊢
    omega
  have hle : (∑ i ∈ Finset.Icc 1 a, q ^ (u i - 1)) ≤
      ∑ i ∈ (Finset.Icc 1 (a + k + 1)).erase (a + 1), q ^ (u i - 1) :=
    Finset.sum_le_sum_of_subset hsub2
  dsimp only
  omega

/-- Nonzero weight multiplicities of `modifiedSimplexCode1`: for `0 ≤ m ≤ s`, the weight
`w_m = d + ∑ i ∈ Finset.Icc 1 m, q ^ (u i - 1)` has multiplicity
`q ^ (k - u m) - q ^ (k - u (m + 1))` (which equals `q ^ k - q ^ (k - u 1)` at `m = 0` and
`q ^ (k - u s) - 1` at `m = s`). -/
theorem weightDistribution_modifiedSimplexCode1_weight (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {u : ℕ → ℕ} {s t k : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (hu0 : u 0 = 0)
    (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) {m : ℕ} (hm : m ≤ s) :
    let q := Fintype.card F
    let d := t * q ^ (k - 1) - ∑ i ∈ Finset.Icc 1 s, q ^ (u i - 1)
    (modifiedSimplexCode1 F u s t k :
      Set (ModifiedSimplex1Idx F u s t k → F)).weightDistribution
        (d + ∑ i ∈ Finset.Icc 1 m, q ^ (u i - 1)) =
      q ^ (k - u m) - q ^ (k - u (m + 1)) := by
  intro q d
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hk2 : 2 ≤ k := two_le_of_lt_succ hs hu huk
  have hd_pos := modifiedSimplex1_d_pos hq hs hst hu huk
  set w := d + ∑ i ∈ Finset.Icc 1 m, q ^ (u i - 1)
  rw [InformationTheory.weightDistribution_eq_sub_one_mul_subcodeSupportWeightDist_one _
      (by omega),
    subcodeSupportWeightDist_modifiedSimplexCode1 F hs hst hu0 hu huk le_rfl (by omega) w,
    modifiedSimplex1SSWD_def]
  let v_m : Fin s → ℕ := fun i ↦ if i.1 + 1 ≤ m then u (i.1 + 1) else u (i.1 + 1) - 1
  have hZ_eq : modifiedSimplex1Z q s t k 1 w u = {v_m} := by
    ext v
    rw [modifiedSimplex1Z_one_iff hq hs hst hu0 hu huk v, Finset.mem_singleton]
    constructor
    · rintro ⟨m', hm', rfl, hw⟩
      have hmm' : m = m' := (strictMono_modifiedSimplex1_weight hq d u).injective hw
      subst hmm'
      rfl
    · rintro rfl
      exact ⟨m, hm, rfl, rfl⟩
  rw [hZ_eq, Finset.sum_singleton]
  have hv_ext : ∀ i ≤ s + 1,
      extendSeq s (k - 1) v_m i = if i ≤ m then u i else u i - 1 := by
    intro i his
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp [hu0]
    · rcases eq_or_lt_of_le his with hi_eq | hilt
      · rw [hi_eq, extendSeq_succ_top, ite_eq_right (by omega), huk]
      · rw [extendSeq_of_one_le_le v_m hipos (by omega)]
        dsimp only [v_m]
        simp [show i - 1 + 1 = i by omega]
  have hprod :
      (∏ i ∈ Finset.Icc 1 (s + 1),
        q ^ ((u (i - 1) - extendSeq s (k - 1) v_m (i - 1)) *
          (extendSeq s (k - 1) v_m i - extendSeq s (k - 1) v_m (i - 1))) *
          qBinom q (u i - u (i - 1))
            (extendSeq s (k - 1) v_m i - extendSeq s (k - 1) v_m (i - 1))) =
      (q ^ (k - u m) - q ^ (k - u (m + 1))) / (q - 1) := by
    rw [← prod_rOne_eq_pow_sub_pow_div hq hm hu huk]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    obtain ⟨_, his⟩ := Finset.mem_Icc.mp hi
    rw [hv_ext i his, hv_ext (i - 1) (by omega)]
  rw [hprod]
  have hum1 : u (m + 1) ≤ k := huk ▸ le_of_lt_succ hu (by omega) le_rfl
  exact sub_one_mul_pow_sub_pow_div (Nat.sub_le_sub_left (hu m hm).le k)

/-- Vanishing of `weightDistribution` on `modifiedSimplexCode1` at all remaining nonzero weights:
every weight `w ≠ 0` not of the form `d + ∑ i ∈ Finset.Icc 1 m, q ^ (u i - 1)` (`m ≤ s`) has
multiplicity `0`. -/
theorem weightDistribution_modifiedSimplexCode1_eq_zero_of_notMem (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {u : ℕ → ℕ} {s t k : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (hu0 : u 0 = 0)
    (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) {w : ℕ} (hw0 : w ≠ 0)
    (hw_not : ∀ m ≤ s,
      w ≠ (t * Fintype.card F ^ (k - 1) - ∑ i ∈ Finset.Icc 1 s, Fintype.card F ^ (u i - 1)) +
        ∑ i ∈ Finset.Icc 1 m, Fintype.card F ^ (u i - 1)) :
    (modifiedSimplexCode1 F u s t k :
      Set (ModifiedSimplex1Idx F u s t k → F)).weightDistribution w = 0 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hk2 : 2 ≤ k := two_le_of_lt_succ hs hu huk
  rw [InformationTheory.weightDistribution_eq_sub_one_mul_subcodeSupportWeightDist_one _
      (Nat.pos_of_ne_zero hw0),
    subcodeSupportWeightDist_modifiedSimplexCode1 F hs hst hu0 hu huk le_rfl (by omega) w,
    modifiedSimplex1SSWD_def]
  have hZ_empty : modifiedSimplex1Z (Fintype.card F) s t k 1 w u = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨m, hm, _, hw⟩ := (modifiedSimplex1Z_one_iff hq hs hst hu0 hu huk v).mp hv
    exact hw_not m hm hw
  rw [hZ_empty, Finset.sum_empty, mul_zero]

/-- Existential `[n, k, d]_q` linear code in `Fin n → F` from the first modified simplex
construction: for any `0 = u₀ < u₁ < ... < u_s < u_{s+1} = k` and `1 ≤ s ≤ t`, there exists a
linear code `C : LinearCode F (Fin n)` of dimension `k` and minimum distance `d` attaining the
Griesmer bound with the exact weight distribution, `r`-GHWs, and `r`-SSWDs. -/
theorem exists_modifiedSimplexGriesmerCode (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {u : ℕ → ℕ} {s t k : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (hu0 : u 0 = 0)
    (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    let q := Fintype.card F
    let n := t * ((q ^ k - 1) / (q - 1)) - ∑ i ∈ Finset.Icc 1 s, (q ^ u i - 1) / (q - 1)
    let d := t * q ^ (k - 1) - ∑ i ∈ Finset.Icc 1 s, q ^ (u i - 1)
    ∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧
      (C : Set (Fin n → F)).hammingMinDist = d ∧
      (C : Set (Fin n → F)).weightDistribution 0 = 1 ∧
      (∀ m ≤ s, (C : Set (Fin n → F)).weightDistribution
        (d + ∑ i ∈ Finset.Icc 1 m, q ^ (u i - 1)) =
        q ^ (k - u m) - q ^ (k - u (m + 1))) ∧
      (∀ w, w ≠ 0 → (∀ m ≤ s, w ≠ d + ∑ i ∈ Finset.Icc 1 m, q ^ (u i - 1)) →
        (C : Set (Fin n → F)).weightDistribution w = 0) ∧
      IsRGriesmerCode C 1 ∧
      (∀ r, 1 ≤ r → r ≤ k →
        generalizedHammingWeight C r =
          t * ((q ^ k - q ^ (k - r)) / (q - 1)) -
            (∑ i ∈ Finset.Icc 1 s, (q ^ u i - 1) / (q - 1)) +
            ∑ i ∈ Finset.Icc (modifiedSimplexJr u s r + 1) s,
              (q ^ (u i - r) - 1) / (q - 1)) ∧
      (∀ r, 1 ≤ r → r ≤ k → ∀ j,
        subcodeSupportWeightDist C r j = modifiedSimplex1SSWD q s t k r j u) := by
  intro q n d
  have hcard : Fintype.card (ModifiedSimplex1Idx F u s t k) = n :=
    card_modifiedSimplex1Idx F hs hst hu huk
  let e : ModifiedSimplex1Idx F u s t k ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let C₀ := modifiedSimplexCode1 F u s t k
  let C : LinearCode F (Fin n) :=
    C₀.map (LinearEquiv.funCongrLeft F F e.symm :
      (ModifiedSimplex1Idx F u s t k → F) →ₗ[F] (Fin n → F))
  have hperm : IsPermutationEquivalent C₀ C :=
    isPermutationEquivalent_iff.mpr ⟨e, rfl⟩
  have hmon : IsMonomialEquivalent C₀ C := hperm.isMonomialEquivalent
  have hdim : Module.finrank F C = k :=
    hperm.finrank_eq.symm.trans (finrank_modifiedSimplexCode1 F hs hu huk)
  have hd : (C : Set (Fin n → F)).hammingMinDist = d :=
    hperm.hammingMinDist_eq.symm.trans (hammingMinDist_modifiedSimplexCode1 F hs hst hu0 hu huk)
  refine ⟨C, hdim, hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hmon.weightDistribution_eq]
    exact weightDistribution_modifiedSimplexCode1_zero F u s t k
  · intro m hm
    rw [← hmon.weightDistribution_eq]
    exact weightDistribution_modifiedSimplexCode1_weight F hs hst hu0 hu huk hm
  · intro w hw0 hwnot
    rw [← hmon.weightDistribution_eq]
    exact weightDistribution_modifiedSimplexCode1_eq_zero_of_notMem F hs hst hu0 hu huk hw0 hwnot
  · rw [InformationTheory.isRGriesmerCode_one_iff]
    have h1G := (InformationTheory.isRGriesmerCode_one_iff C₀).mp
      (isRGriesmerCode_one_modifiedSimplexCode1 F hs hst hu0 hu huk)
    have hne : C ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim
      have hk2 : 2 ≤ k := two_le_of_lt_succ hs hu huk
      omega
    refine ⟨hne, ?_⟩
    rw [hdim, hd, Fintype.card_fin]
    have hdim0 : Module.finrank F C₀ = k := finrank_modifiedSimplexCode1 F hs hu huk
    have hd0 : (C₀ : Set (ModifiedSimplex1Idx F u s t k → F)).hammingMinDist = d :=
      hammingMinDist_modifiedSimplexCode1 F hs hst hu0 hu huk
    rw [hdim0, hd0, hcard] at h1G
    exact h1G.2
  · intro r hr1 hrk
    rw [← InformationTheory.generalizedHammingWeight_eq_of_isMonomialEquivalent hmon]
    exact generalizedHammingWeight_modifiedSimplexCode1 F hs hst hu0 hu huk hr1 hrk
  · intro r hr1 hrk j
    rw [← InformationTheory.subcodeSupportWeightDist_eq_of_isMonomialEquivalent hmon]
    exact subcodeSupportWeightDist_modifiedSimplexCode1 F hs hst hu0 hu huk hr1 hrk j

end ModifiedSimplex1

/-! ### Support cardinality bound and binary Griesmer examples (`\label{2a}`, `\label{ee12p}`) -/

section Corollary35AndExample36

/-- Support cardinality upper bound (`Finset` form) for `modifiedSimplexCode1`: when `s = 1`, for
every `1 ≤ r ≤ k`, the number of nonzero `r`-subcode support weights is at most
`min (u 1 + 1) (min (r + 1) (min (k - r + 1) (k - u 1 + 1)))`. -/
theorem card_support_subcodeSupportWeightDist_modifiedSimplexCode1_le (F : Type*) [Field F]
    [Fintype F] {u : ℕ → ℕ} {t k r : ℕ} (ht : 1 ≤ t) (hu0 : u 0 = 0)
    (hu : ∀ i ≤ 1, u i < u (i + 1)) (huk : u 2 = k) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    let n := Fintype.card (ModifiedSimplex1Idx F u 1 t k)
    ((Finset.Icc 1 n).filter fun j ↦
        subcodeSupportWeightDist (modifiedSimplexCode1 F u 1 t k) r j ≠ 0).card ≤
      min (u 1 + 1) (min (r + 1) (min (k - r + 1) (k - u 1 + 1))) := by
  intro n
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let I : Finset ℕ := Finset.Icc (max 0 (u 1 - r)) (min (u 1) (k - r))
  let f : ℕ → ℕ := fun v₁ ↦
    t * ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)) +
      (Fintype.card F ^ v₁ - 1) / (Fintype.card F - 1) -
      (Fintype.card F ^ u 1 - 1) / (Fintype.card F - 1)
  have hsub : ((Finset.Icc 1 n).filter fun j ↦
      subcodeSupportWeightDist (modifiedSimplexCode1 F u 1 t k) r j ≠ 0) ⊆ I.image f := by
    intro j hj
    have hj_ne : subcodeSupportWeightDist (modifiedSimplexCode1 F u 1 t k) r j ≠ 0 :=
      (Finset.mem_filter.mp hj).2
    rw [subcodeSupportWeightDist_modifiedSimplexCode1 F le_rfl ht hu0 hu huk hr1 hrk j,
      modifiedSimplex1SSWD_def] at hj_ne
    have hne : (modifiedSimplex1Z (Fintype.card F) 1 t k r j u).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      change (∑ v ∈ modifiedSimplex1Z (Fintype.card F) 1 t k r j u, _) ≠ 0 at hj_ne
      rw [hemp, Finset.sum_empty] at hj_ne
      exact hj_ne rfl
    obtain ⟨v, hv⟩ := hne
    obtain ⟨_, hv2, hv3⟩ := (mem_modifiedSimplex1Z (Fintype.card F) 1 t k r j u v).mp hv
    let v₁ := v 0
    have hv₁_mem : v₁ ∈ I := Finset.mem_Icc.mpr (hv2 0)
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add] at hv3
    have hdiv_le :
        (Fintype.card F ^ u 1 - 1) / (Fintype.card F - 1) ≤
          (Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1) :=
      pow_sub_one_div_le_pow_sub_pow_div hq (huk ▸ hu 1 le_rfl) hr1 hrk
    have h1t :
        (Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1) ≤
          t * ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)) :=
      Nat.le_mul_of_pos_left _ ht
    have hj_eq : f v₁ = j := by
      dsimp only [f, v₁] at *
      omega
    exact Finset.mem_image.mpr ⟨v₁, hv₁_mem, hj_eq⟩
  have hcard_le : ((Finset.Icc 1 n).filter fun j ↦
      subcodeSupportWeightDist (modifiedSimplexCode1 F u 1 t k) r j ≠ 0).card ≤ I.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hu1_le : u 1 ≤ k := huk ▸ (hu 1 le_rfl).le
  have hI_le : I.card ≤ min (u 1 + 1) (min (r + 1) (min (k - r + 1) (k - u 1 + 1))) := by
    dsimp only [I]
    rw [Nat.card_Icc]
    omega
  exact hcard_le.trans hI_le

/-- Set-cardinality support bound (`Set.ncard` form) for `modifiedSimplexCode1` when `s = 1`: for
every `1 ≤ r ≤ k`,
`{j | A_j^r(C) ≠ 0}.ncard ≤ min (u 1 + 1) (min (r + 1) (min (k - r + 1) (k - u 1 + 1)))`. -/
theorem ncard_support_subcodeSupportWeightDist_modifiedSimplexCode1_le (F : Type*) [Field F]
    [Finite F] {u : ℕ → ℕ} {t k r : ℕ} (ht : 1 ≤ t) (hu0 : u 0 = 0)
    (hu : ∀ i ≤ 1, u i < u (i + 1)) (huk : u 2 = k) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    {j : ℕ | subcodeSupportWeightDist (modifiedSimplexCode1 F u 1 t k) r j ≠ 0}.ncard ≤
      min (u 1 + 1) (min (r + 1) (min (k - r + 1) (k - u 1 + 1))) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let C := modifiedSimplexCode1 F u 1 t k
  let n := Fintype.card (ModifiedSimplex1Idx F u 1 t k)
  have hd_pos : 1 ≤ generalizedHammingWeight C r := by
    rw [generalizedHammingWeight_modifiedSimplexCode1 F le_rfl ht hu0 hu huk hr1 hrk,
      Finset.Icc_self, Finset.sum_singleton]
    have hlt_pow := pow_sub_one_div_lt_pow_pred hq (huk ▸ hu 1 le_rfl)
    have hk1_mem : k - 1 ∈ Finset.Ico (k - r) k := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hle_sum := Finset.single_le_sum (f := fun a ↦ Fintype.card F ^ a)
      (fun _ _ ↦ Nat.zero_le _) hk1_mem
    have hdiv_ge : Fintype.card F ^ (k - 1) ≤
        (Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1) := by
      rw [pow_sub_pow_div_eq_sum_Ico hq (by omega : k - r ≤ k)]
      exact hle_sum
    have h1t :
        (Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1) ≤
          t * ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)) :=
      Nat.le_mul_of_pos_left _ ht
    omega
  have hset_eq : {j : ℕ | subcodeSupportWeightDist C r j ≠ 0} =
      ((Finset.Icc 1 n).filter fun j ↦ subcodeSupportWeightDist C r j ≠ 0 : Finset ℕ) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hj
      have hj1 : 1 ≤ j := by
        by_contra hlt
        exact hj (InformationTheory.subcodeSupportWeightDist_eq_zero_of_lt_generalizedHammingWeight
          C (by omega))
      have hjn : j ≤ n := by
        by_contra hlt
        exact hj (InformationTheory.subcodeSupportWeightDist_eq_zero_of_card_lt C (by omega))
      exact ⟨⟨hj1, hjn⟩, hj⟩
    · exact fun h ↦ h.2
  rw [hset_eq, Set.ncard_coe_finset]
  exact card_support_subcodeSupportWeightDist_modifiedSimplexCode1_le F ht hu0 hu huk hr1 hrk

/-- Flag dimension sequence `0 < 2 < 3 < 4` for the binary Griesmer examples. -/
def example36U : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | _ => 4

/-- Defining equation for `example36U`. -/
theorem example36U_def (i : ℕ) :
    example36U i = match i with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 4 := by
  cases i with
  | zero => rfl
  | succ i => cases i with | zero => rfl | succ i => cases i <;> rfl

/-- Evaluation of `example36U` at `0`. -/
@[simp]
theorem example36U_zero : example36U 0 = 0 := rfl

/-- Evaluation of `example36U` at `1`. -/
@[simp]
theorem example36U_one : example36U 1 = 2 := rfl

/-- Evaluation of `example36U` at `2`. -/
@[simp]
theorem example36U_two : example36U 2 = 3 := rfl

/-- Evaluation of `example36U` at `3`. -/
@[simp]
theorem example36U_three : example36U 3 = 4 := rfl

private lemma example36U_strict : ∀ i ≤ 2, example36U i < example36U (i + 1) := by
  intro i hi
  interval_cases i <;> decide

/-- Binary `[20, 4, 10]_2` Griesmer code `C₁` instantiated with `u = example36U`, `s = 2`,
`t = 2`, and `k = 4`. -/
noncomputable def example36Code1 :
    LinearCode (ZMod 2) (ModifiedSimplex1Idx (ZMod 2) example36U 2 2 4) :=
  modifiedSimplexCode1 (ZMod 2) example36U 2 2 4

/-- Defining equation for `example36Code1`. -/
theorem example36Code1_def :
    example36Code1 = modifiedSimplexCode1 (ZMod 2) example36U 2 2 4 :=
  rfl

/-- Binary `[35, 4, 18]_2` Griesmer code `C₂` instantiated with `u = example36U`, `s = 2`,
`t = 3`, and `k = 4`. -/
noncomputable def example36Code2 :
    LinearCode (ZMod 2) (ModifiedSimplex1Idx (ZMod 2) example36U 2 3 4) :=
  modifiedSimplexCode1 (ZMod 2) example36U 2 3 4

/-- Defining equation for `example36Code2`. -/
theorem example36Code2_def :
    example36Code2 = modifiedSimplexCode1 (ZMod 2) example36U 2 3 4 :=
  rfl

/-- Parameters and `1`-Griesmer optimality of the `[20, 4, 10]_2` code `example36Code1` and the
`[35, 4, 18]_2` code `example36Code2`. -/
theorem example36_parameters_and_griesmer :
    (Fintype.card (ModifiedSimplex1Idx (ZMod 2) example36U 2 2 4) = 20 ∧
      Module.finrank (ZMod 2) example36Code1 = 4 ∧
      (example36Code1 :
        Set (ModifiedSimplex1Idx (ZMod 2) example36U 2 2 4 → ZMod 2)).hammingMinDist = 10 ∧
      IsRGriesmerCode example36Code1 1) ∧
    (Fintype.card (ModifiedSimplex1Idx (ZMod 2) example36U 2 3 4) = 35 ∧
      Module.finrank (ZMod 2) example36Code2 = 4 ∧
      (example36Code2 :
        Set (ModifiedSimplex1Idx (ZMod 2) example36U 2 3 4 → ZMod 2)).hammingMinDist = 18 ∧
      IsRGriesmerCode example36Code2 1) := by
  rw [example36Code1_def, example36Code2_def]
  have huk4 : example36U (2 + 1) = 4 := rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [card_modifiedSimplex1Idx (ZMod 2) (by decide) le_rfl example36U_strict huk4, ZMod.card]
    decide
  · exact finrank_modifiedSimplexCode1 (ZMod 2) (by decide) example36U_strict huk4
  · rw [hammingMinDist_modifiedSimplexCode1 (ZMod 2) (by decide) le_rfl rfl example36U_strict huk4,
      ZMod.card]
    decide
  · exact isRGriesmerCode_one_modifiedSimplexCode1 (ZMod 2) (by decide) le_rfl rfl
      example36U_strict huk4
  · rw [card_modifiedSimplex1Idx (ZMod 2) (by decide) (by decide) example36U_strict huk4,
      ZMod.card]
    decide
  · exact finrank_modifiedSimplexCode1 (ZMod 2) (by decide) example36U_strict huk4
  · rw [hammingMinDist_modifiedSimplexCode1 (ZMod 2) (by decide) (by decide) rfl
      example36U_strict huk4, ZMod.card]
    decide
  · exact isRGriesmerCode_one_modifiedSimplexCode1 (ZMod 2) (by decide) (by decide) rfl
      example36U_strict huk4

private lemma example36_table1_aux (t : ℕ) (ht : 2 ≤ t) (r : ℕ) (hr1 : 1 ≤ r) (hr4 : r ≤ 4)
    (n : ℕ) (hn : Fintype.card (ModifiedSimplex1Idx (ZMod 2) example36U 2 t 4) = n)
    (S : Finset (ℕ × ℕ))
    (hdec : ((Finset.Icc 0 n).filter fun j ↦ modifiedSimplex1SSWD 2 2 t 4 r j example36U ≠ 0).image
      (fun j ↦ (j, modifiedSimplex1SSWD 2 2 t 4 r j example36U)) = S) :
    (∀ p ∈ S,
      subcodeSupportWeightDist (modifiedSimplexCode1 (ZMod 2) example36U 2 t 4) r p.1 = p.2) ∧
    (∀ j, j ∉ S.image Prod.fst →
      subcodeSupportWeightDist (modifiedSimplexCode1 (ZMod 2) example36U 2 t 4) r j = 0) := by
  have huk4 : example36U (2 + 1) = 4 := rfl
  refine sswd_table_of_finset_eq ?_ ?_ S hdec
  · intro j
    rw [subcodeSupportWeightDist_modifiedSimplexCode1 (ZMod 2) (by decide) ht rfl
      example36U_strict huk4 hr1 hr4 j, ZMod.card]
  · intro j hj
    exact InformationTheory.subcodeSupportWeightDist_eq_zero_of_card_lt _ (hn ▸ hj)

/-- Complete `1`-, `2`-, and `3`-subcode support weight distributions of the `[20, 4, 10]_2` code
`example36Code1`, including vanishing outside the listed weights. -/
theorem example36_table1_C1 :
    let S1 : Finset (ℕ × ℕ) := {(10, 12), (12, 2), (16, 1)}
    let S2 : Finset (ℕ × ℕ) := {(15, 16), (16, 12), (18, 6), (20, 1)}
    let S3 : Finset (ℕ × ℕ) := {(18, 8), (19, 4), (20, 3)}
    ((∀ p ∈ S1, subcodeSupportWeightDist example36Code1 1 p.1 = p.2) ∧
      (∀ j, j ∉ S1.image Prod.fst → subcodeSupportWeightDist example36Code1 1 j = 0)) ∧
    ((∀ p ∈ S2, subcodeSupportWeightDist example36Code1 2 p.1 = p.2) ∧
      (∀ j, j ∉ S2.image Prod.fst → subcodeSupportWeightDist example36Code1 2 j = 0)) ∧
    ((∀ p ∈ S3, subcodeSupportWeightDist example36Code1 3 p.1 = p.2) ∧
      (∀ j, j ∉ S3.image Prod.fst → subcodeSupportWeightDist example36Code1 3 j = 0)) := by
  have hn := example36_parameters_and_griesmer.1.1
  rw [example36Code1_def]
  refine ⟨?_, ?_, ?_⟩
  · exact example36_table1_aux 2 le_rfl 1 le_rfl (by decide) 20 hn _ (by decide)
  · exact example36_table1_aux 2 le_rfl 2 (by decide) (by decide) 20 hn _ (by decide)
  · exact example36_table1_aux 2 le_rfl 3 (by decide) (by decide) 20 hn _ (by decide)

/-- Complete `1`-, `2`-, and `3`-subcode support weight distributions of the `[35, 4, 18]_2` code
`example36Code2`, including vanishing outside the listed weights. -/
theorem example36_table1_C2 :
    let S1 : Finset (ℕ × ℕ) := {(18, 12), (20, 2), (24, 1)}
    let S2 : Finset (ℕ × ℕ) := {(27, 16), (28, 12), (30, 6), (32, 1)}
    let S3 : Finset (ℕ × ℕ) := {(32, 8), (33, 4), (34, 3)}
    ((∀ p ∈ S1, subcodeSupportWeightDist example36Code2 1 p.1 = p.2) ∧
      (∀ j, j ∉ S1.image Prod.fst → subcodeSupportWeightDist example36Code2 1 j = 0)) ∧
    ((∀ p ∈ S2, subcodeSupportWeightDist example36Code2 2 p.1 = p.2) ∧
      (∀ j, j ∉ S2.image Prod.fst → subcodeSupportWeightDist example36Code2 2 j = 0)) ∧
    ((∀ p ∈ S3, subcodeSupportWeightDist example36Code2 3 p.1 = p.2) ∧
      (∀ j, j ∉ S3.image Prod.fst → subcodeSupportWeightDist example36Code2 3 j = 0)) := by
  have hn := example36_parameters_and_griesmer.2.1
  rw [example36Code2_def]
  refine ⟨?_, ?_, ?_⟩
  · exact example36_table1_aux 3 (by decide) 1 le_rfl (by decide) 35 hn _ (by decide)
  · exact example36_table1_aux 3 (by decide) 2 (by decide) (by decide) 35 hn _ (by decide)
  · exact example36_table1_aux 3 (by decide) 3 (by decide) (by decide) 35 hn _ (by decide)

end Corollary35AndExample36

end Papers.arxiv_2408_10005
