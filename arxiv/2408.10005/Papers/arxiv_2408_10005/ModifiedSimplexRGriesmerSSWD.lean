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

public import Papers.arxiv_2408_10005.ModifiedSimplexRGriesmer

/-!
# Second Modified Simplex SSWDs, Weight Distribution, and Ternary Examples (Section 3.2, Part 2)

This module completes the formalization of Section 3.2 of Xu Pan, Hao Chen, Hongwei Liu, and
Shengwei Liu, *"Optimal Few-GHW Linear Codes and Their Subcode Support Weight Distributions"*
(`arXiv:2408.10005v1`):

1. **Theorem 3.7(a),(d) and existential synthesis (`\label{xxd}`)**: defines `modifiedSimplex2Z` and
   `modifiedSimplex2SSWD`, proves `subcodeSupportWeightDist_modifiedSimplexCode2`, the complete
   Hamming weight distribution (`weightDistribution_modifiedSimplexCode2_d`,
   `weightDistribution_modifiedSimplexCode2_d_add_one`,
   `weightDistribution_modifiedSimplexCode2_d_add_sum`,
   `weightDistribution_modifiedSimplexCode2_eq_zero_of_notMem`), and the `[n, k, d]_q` coordinate
   code theorem `exists_modifiedSimplexRGriesmerCode`.
2. **Corollary 3.9 (`\label{2}`)**: proves the $s = 2$ support-size bound
   $|\{j \mid A_j^r(C) \neq 0\}| \le \min\{2 u_2, 2(r + 1), 2(k - r + 1), 2(k - u_2 + 1)\}$.
3. **Example 3.10 (`\label{ee124}`) and Table 2 (`\label{t23}`)**: verifies the $[37, 4, 24]_3$
   $2$-Griesmer code $C_1$, the $[28, 4, 18]_3$ $3$-Griesmer code $C_2$, and all Table 2 $r$-SSWDs.

## Main declarations

* `Papers.arxiv_2408_10005.modifiedSimplex2Z`, `modifiedSimplex2SSWD`,
  `subcodeSupportWeightDist_modifiedSimplexCode2`.
* `Papers.arxiv_2408_10005.weightDistribution_modifiedSimplexCode2_d`,
  `weightDistribution_modifiedSimplexCode2_d_add_one`,
  `weightDistribution_modifiedSimplexCode2_d_add_sum`,
  `weightDistribution_modifiedSimplexCode2_eq_zero_of_notMem`,
  `exists_modifiedSimplexRGriesmerCode`.
* `Papers.arxiv_2408_10005.card_support_subcodeSupportWeightDist_modifiedSimplexCode2_le`,
  `ncard_support_subcodeSupportWeightDist_modifiedSimplexCode2_le`.
* `Papers.arxiv_2408_10005.example310U1`, `example310U2`, `example310C1`, `example310C2`,
  `example310_parameters_and_optimality`, `example310_table2_C1`, `example310_table2_C2`.

## Source correspondence

* `main.tex` (`arXiv:2408.10005v1`), Subsection 3.2, Theorem 3.7,
  Remark 3.8, Corollary 3.9, Example 3.10, and Table 2.

## Formalization notes

* Remark 3.8 (`main.tex` line 825) claims $|\mathbf{Z}(q, m_{r,j})| < 2$ when $1 \le s \le q - 1$,
  which fails for $q = 3, s = 2, t = 1, k = 4, r = 2, j = 33$ on $C_1$ of Example 3.10
  (`modifiedSimplex2Z 3 2 1 4 2 33 example310U1 = {![0, 0], ![1, 1]}` has cardinality $2$, verified
  by `Papers.arxiv_2408_10005.erratum_remark38_card_Z` in `SourceErrata.lean`).
-/

@[expose] public section

open Finset Function Matrix InformationTheory TauCeti

namespace Papers.arxiv_2408_10005

/-! ### Private arithmetic helpers -/

section Helpers

private lemma u_lt_k_mem {u : ℕ → ℕ} {s k a i : ℕ} (hu : ∀ j ≤ s, u j < u (j + 1))
    (huk : u (s + 1) = k) (hi : i ∈ Finset.Icc a s) : u i < k :=
  huk ▸ lt_of_lt_succ hu (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2) le_rfl

private lemma u_ge_one_mem {u : ℕ → ℕ} {s a i : ℕ} (ha : 1 ≤ a)
    (hu : ∀ j ≤ s, u j < u (j + 1)) (hi : i ∈ Finset.Icc a s) : 1 ≤ u i :=
  le_trans (ha.trans (Finset.mem_Icc.mp hi).1)
    (id_le_of_lt_succ hu ((Finset.mem_Icc.mp hi).2.trans (Nat.le_succ s)))

private lemma pow_sub_pow_sub_div_eq_mul_sum_range {q m r : ℕ} (hq : 2 ≤ q) (hrm : r ≤ m) :
    (q ^ m - q ^ (m - r)) / (q - 1) = q ^ (m - r) * ∑ b ∈ Finset.range r, q ^ b := by
  rw [pow_sub_pow_div_eq_sum_Ico hq (Nat.sub_le m r), Finset.sum_Ico_eq_sum_range,
    Nat.sub_sub_self hrm, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ pow_add q _ b

private lemma mul_pow_sub_one_div_split {q k r : ℕ} (hq : 2 ≤ q) (t : ℕ) :
    t * ((q ^ k - 1) / (q - 1)) =
      t * ((q ^ k - q ^ (k - r)) / (q - 1)) + t * ((q ^ (k - r) - 1) / (q - 1)) := by
  have := pow_sub_one_div_sub_eq hq (Nat.sub_le k r)
  have := pow_sub_one_div_mono hq (Nat.sub_le k r); rw [← mul_add]; congr 1; omega

private lemma sum_Icc_le_mul {s t c : ℕ} (a : ℕ) (hst : s + 1 - a ≤ t)
    (f : ℕ → ℕ) (hf : ∀ i ∈ Finset.Icc a s, f i ≤ c) : (∑ i ∈ Finset.Icc a s, f i) ≤ t * c :=
  (Finset.sum_le_sum hf).trans <| by
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; exact Nat.mul_le_mul_right c hst

private lemma sum_Icc_two_pow_sub_one_div_le {q s t m : ℕ} (hq : 2 ≤ q) (hst : s ≤ t + 1)
    (f : ℕ → ℕ) (hf : ∀ i ∈ Finset.Icc 2 s, f i ≤ m) :
    (∑ i ∈ Finset.Icc 2 s, (q ^ f i - 1) / (q - 1)) ≤ t * ((q ^ m - 1) / (q - 1)) :=
  sum_Icc_le_mul 2 (by omega) _ fun i hi ↦ pow_sub_one_div_mono hq (hf i hi)

private lemma sum_Icc_pow_sub_one_div_add {q a s r : ℕ} (hq : 2 ≤ q) (u : ℕ → ℕ) :
    (∑ i ∈ Finset.Icc a s, (q ^ (u i - r) - 1) / (q - 1)) +
      (∑ i ∈ Finset.Icc a s, (q ^ u i - q ^ (u i - r)) / (q - 1)) =
    ∑ i ∈ Finset.Icc a s, (q ^ u i - 1) / (q - 1) := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
    have := pow_sub_one_div_sub_eq hq (Nat.sub_le (u i) r)
    have := pow_sub_one_div_mono hq (Nat.sub_le (u i) r); omega

end Helpers

/-! ### Subcode support weight distributions and weight distribution -/

section SSWDAndWeightDistribution

/-- Computable index set `Z(q, m_{r,j})` parametrizing flag intersection dimensions for the second
modified simplex family. -/
def modifiedSimplex2Z (q s t k r j : ℕ) (u : ℕ → ℕ) : Finset (Fin s → ℕ) :=
  ((Finset.univ : Finset (Fin s → Fin (k + 1))).image fun v i ↦ (v i).1).filter fun v ↦
    (∀ i : Fin s, extendSeq s (k - r) v i.1 ≤ extendSeq s (k - r) v (i.1 + 1) ∧
      extendSeq s (k - r) v (i.1 + 1) - extendSeq s (k - r) v i.1 ≤ u (i.1 + 1) - u i.1) ∧
    (∀ i : Fin s, max 0 (u (i.1 + 1) - r) ≤ v i ∧ v i ≤ min (u (i.1 + 1)) (k - r)) ∧
    t * ((q ^ k - q ^ (k - r)) / (q - 1)) + 1 +
        ∑ i ∈ Finset.Icc 2 s, (q ^ extendSeq s (k - r) v i - 1) / (q - 1) =
      j + (∑ i ∈ Finset.Icc 2 s, (q ^ u i - 1) / (q - 1)) +
        (q ^ extendSeq s (k - r) v 1 - 1) / (q - 1)

/-- Defining equation for `modifiedSimplex2Z`. -/
theorem modifiedSimplex2Z_def (q s t k r j : ℕ) (u : ℕ → ℕ) :
    modifiedSimplex2Z q s t k r j u =
      ((Finset.univ : Finset (Fin s → Fin (k + 1))).image fun v i ↦ (v i).1).filter fun v ↦
        (∀ i : Fin s, extendSeq s (k - r) v i.1 ≤ extendSeq s (k - r) v (i.1 + 1) ∧
          extendSeq s (k - r) v (i.1 + 1) - extendSeq s (k - r) v i.1 ≤ u (i.1 + 1) - u i.1) ∧
        (∀ i : Fin s, max 0 (u (i.1 + 1) - r) ≤ v i ∧ v i ≤ min (u (i.1 + 1)) (k - r)) ∧
        t * ((q ^ k - q ^ (k - r)) / (q - 1)) + 1 +
            ∑ i ∈ Finset.Icc 2 s, (q ^ extendSeq s (k - r) v i - 1) / (q - 1) =
          j + (∑ i ∈ Finset.Icc 2 s, (q ^ u i - 1) / (q - 1)) +
            (q ^ extendSeq s (k - r) v 1 - 1) / (q - 1) := rfl

/-- Membership characterization for `modifiedSimplex2Z`. -/
@[simp]
theorem mem_modifiedSimplex2Z (q s t k r j : ℕ) (u : ℕ → ℕ) (v : Fin s → ℕ) :
    v ∈ modifiedSimplex2Z q s t k r j u ↔
      (∀ i : Fin s, extendSeq s (k - r) v i.1 ≤ extendSeq s (k - r) v (i.1 + 1) ∧
        extendSeq s (k - r) v (i.1 + 1) - extendSeq s (k - r) v i.1 ≤ u (i.1 + 1) - u i.1) ∧
      (∀ i : Fin s, max 0 (u (i.1 + 1) - r) ≤ v i ∧ v i ≤ min (u (i.1 + 1)) (k - r)) ∧
      t * ((q ^ k - q ^ (k - r)) / (q - 1)) + 1 +
          ∑ i ∈ Finset.Icc 2 s, (q ^ extendSeq s (k - r) v i - 1) / (q - 1) =
        j + (∑ i ∈ Finset.Icc 2 s, (q ^ u i - 1) / (q - 1)) +
          (q ^ extendSeq s (k - r) v 1 - 1) / (q - 1) := by
  rw [modifiedSimplex2Z_def, Finset.mem_filter, Finset.mem_image]
  exact ⟨fun h ↦ h.2, fun ⟨h1, h2, h3⟩ ↦
    ⟨⟨fun i ↦ ⟨v i, by have hle := (h2 i).2; omega⟩, Finset.mem_univ _, rfl⟩, h1, h2, h3⟩⟩

/-- Computable $r$-SSWD formula for the second modified simplex family. -/
def modifiedSimplex2SSWD (q s t k r j : ℕ) (u : ℕ → ℕ) : ℕ :=
  ∑ v ∈ modifiedSimplex2Z q s t k r j u, ∏ i ∈ Finset.Icc 1 (s + 1),
    q ^ ((u (i - 1) - extendSeq s (k - r) v (i - 1)) *
      (extendSeq s (k - r) v i - extendSeq s (k - r) v (i - 1))) *
      qBinom q (u i - u (i - 1)) (extendSeq s (k - r) v i - extendSeq s (k - r) v (i - 1))

/-- Defining equation for `modifiedSimplex2SSWD`. -/
theorem modifiedSimplex2SSWD_def (q s t k r j : ℕ) (u : ℕ → ℕ) :
    modifiedSimplex2SSWD q s t k r j u =
      ∑ v ∈ modifiedSimplex2Z q s t k r j u, ∏ i ∈ Finset.Icc 1 (s + 1),
        q ^ ((u (i - 1) - extendSeq s (k - r) v (i - 1)) *
          (extendSeq s (k - r) v i - extendSeq s (k - r) v (i - 1))) *
          qBinom q (u i - u (i - 1))
            (extendSeq s (k - r) v i - extendSeq s (k - r) v (i - 1)) := rfl

private lemma modifiedSimplex2_weight_eq_iff {q s t k r j : ℕ} (hq : 2 ≤ q) (hst : s ≤ t + 1)
    {u : ℕ → ℕ}
    (hB : (∑ i ∈ Finset.Icc 2 s, (q ^ u i - 1) / (q - 1)) ≤ t * ((q ^ k - q ^ (k - r)) / (q - 1)))
    (v : Fin s → ℕ) (hv_le : ∀ i : Fin s, v i ≤ k - r) :
    let n := t * ((q ^ k - 1) / (q - 1)) - (∑ i ∈ Finset.Icc 2 s, (q ^ u i - 1) / (q - 1)) + 1
    let col := t * ((q ^ (k - r) - 1) / (q - 1)) + (q ^ extendSeq s (k - r) v 1 - 1) / (q - 1) -
      ∑ i ∈ Finset.Icc 2 s, (q ^ extendSeq s (k - r) v i - 1) / (q - 1)
    (col ≤ n ∧ n - col = j) ↔
      t * ((q ^ k - q ^ (k - r)) / (q - 1)) + 1 +
          ∑ i ∈ Finset.Icc 2 s, (q ^ extendSeq s (k - r) v i - 1) / (q - 1) =
        j + (∑ i ∈ Finset.Icc 2 s, (q ^ u i - 1) / (q - 1)) +
          (q ^ extendSeq s (k - r) v 1 - 1) / (q - 1) := by
  have hmul := mul_pow_sub_one_div_split (k := k) (r := r) hq t
  have hC := sum_Icc_two_pow_sub_one_div_le (m := k - r) hq hst (extendSeq s (k - r) v)
    fun i hi ↦ by
      obtain ⟨_, his⟩ := Finset.mem_Icc.mp hi
      rw [extendSeq_of_one_le_le v (by omega) his]; exact hv_le ⟨i - 1, by omega⟩
  dsimp only
  generalize t * ((q ^ k - 1) / (q - 1)) = A, t * ((q ^ k - q ^ (k - r)) / (q - 1)) = A₁,
    t * ((q ^ (k - r) - 1) / (q - 1)) = A₂, (∑ i ∈ Finset.Icc 2 s, (q ^ u i - 1) / (q - 1)) = U_s,
    (q ^ extendSeq s (k - r) v 1 - 1) / (q - 1) = H,
    (∑ i ∈ Finset.Icc 2 s, (q ^ extendSeq s (k - r) v i - 1) / (q - 1)) = F_s at *
  omega

private lemma subcodeSupportWeightDist_modifiedSimplexCode2_h1 {F : Type*} [Field F]
    {u : ℕ → ℕ} {s k r : ℕ} (hu0 : u 0 = 0) (hu : ∀ i ≤ s, u i < u (i + 1))
    (huk : u (s + 1) = k) (W : Submodule F (Fin k → F)) (hWdim : Module.finrank F W = k - r) :
    let φ : Fin s → ℕ := fun i ↦ Module.finrank F ↥(coordPrefixSubspace F k (u (i.1 + 1)) ⊓ W)
    (∀ i : Fin s, extendSeq s (k - r) φ i.1 ≤ extendSeq s (k - r) φ (i.1 + 1) ∧
      extendSeq s (k - r) φ (i.1 + 1) - extendSeq s (k - r) φ i.1 ≤ u (i.1 + 1) - u i.1) ∧
    (∀ i : Fin s, max 0 (u (i.1 + 1) - r) ≤ φ i ∧ φ i ≤ min (u (i.1 + 1)) (k - r)) := by
  intro φ; have huik : ∀ i : Fin s, u (i.1 + 1) ≤ k :=
    fun i ↦ huk ▸ le_of_lt_succ hu (by have := i.isLt; omega) le_rfl
  have h2 : ∀ i : Fin s, max 0 (u (i.1 + 1) - r) ≤ φ i ∧ φ i ≤ min (u (i.1 + 1)) (k - r) :=
    fun i ↦ by
      have hge := finrank_inf_coordPrefixSubspace_ge (huik i) hWdim
      have hle1 : φ i ≤ u (i.1 + 1) := by
        simpa [φ, finrank_coordPrefixSubspace (huik i)] using
          Submodule.finrank_mono (inf_le_left : coordPrefixSubspace F k (u (i.1 + 1)) ⊓ W ≤ _)
      have hle2 : φ i ≤ k - r := by
        simpa [φ, hWdim] using
          Submodule.finrank_mono (inf_le_right : coordPrefixSubspace F k (u (i.1 + 1)) ⊓ W ≤ W)
      dsimp only [φ] at hle1 hle2 ⊢; omega
  refine ⟨fun i ↦ ?_, h2⟩; rw [extendSeq_succ_fin]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hle := (le_min_iff.mp (h2 i).2).1
    rw [hi0, extendSeq_zero, hu0, Nat.sub_zero, Nat.sub_zero]; rw [hi0] at hle
    exact ⟨Nat.zero_le _, hle⟩
  · let i' : Fin s := ⟨i.1 - 1, by omega⟩
    have hi'1 : u (i'.1 + 1) = u i.1 := by simp [i', show i.1 - 1 + 1 = i.1 by omega]
    have hsub := coordPrefixSubspace_mono F k
      (show u (i'.1 + 1) ≤ u (i.1 + 1) from hi'1 ▸ (hu i.1 (by omega)).le)
    have hd := finrank_inf_sub_le hsub W
    rw [finrank_coordPrefixSubspace (huik i), finrank_coordPrefixSubspace (huik i')] at hd
    change φ i - φ i' ≤ u (i.1 + 1) - u (i'.1 + 1) at hd
    rw [hi'1] at hd; rw [extendSeq_of_one_le_le φ hipos (by omega)]
    exact ⟨Submodule.finrank_mono (inf_le_inf_right W hsub), hd⟩

/-- For every `1 ≤ r ≤ k` and `j : ℕ`,
`subcodeSupportWeightDist (modifiedSimplexCode2 F u s t k) r j` equals
`modifiedSimplex2SSWD (Fintype.card F) s t k r j u`. -/
theorem subcodeSupportWeightDist_modifiedSimplexCode2 (F : Type*) [Field F] [Fintype F]
    {u : ℕ → ℕ} {s t k : ℕ} (hs : 2 ≤ s) (hst : s ≤ t + 1) (hu0 : u 0 = 0)
    (hu1 : u 1 = 1) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k)
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (j : ℕ) :
    subcodeSupportWeightDist (modifiedSimplexCode2 F u s t k) r j =
      modifiedSimplex2SSWD (Fintype.card F) s t k r j u := by
  classical
  set q := Fintype.card F; have hq : 2 ≤ q := Fintype.one_lt_card
  have hdim := finrank_modifiedSimplexCode2 F (t := t) hs hu huk
  have hcard := card_modifiedSimplex2Idx F hs hst hu1 hu huk
  have hB : (∑ i ∈ Finset.Icc 2 s, (q ^ u i - 1) / (q - 1)) ≤
      t * ((q ^ k - q ^ (k - r)) / (q - 1)) :=
    sum_Icc_le_mul (s := s) (t := t) 2 (by omega) _ fun _ hi ↦
      pow_sub_one_div_le_pow_sub_pow_div hq (u_lt_k_mem hu huk hi) hr1 hrk
  rw [InformationTheory.subcodeSupportWeightDist_eq_card_filter_euclideanDual
    (isGeneratorMatrix_modifiedSimplexGen2 F u s t k)
    (linearIndependent_row_modifiedSimplexGen2 F hs hu huk)
    (by rw [hdim]; exact hrk) j, Fintype.card_fin]
  let S_W : Finset (Submodule F (Fin k → F)) := Finset.univ.filter fun W ↦
    Module.finrank F W = k - r ∧ Fintype.card (ModifiedSimplex2Idx F u s t k) -
      colMemSubspaceCount (modifiedSimplexGen2 F u s t k) W = j
  let φ : Submodule F (Fin k → F) → (Fin s → ℕ) :=
    fun W i ↦ Module.finrank F ↥(coordPrefixSubspace F k (u (i.1 + 1)) ⊓ W)
  have hcol_rew : ∀ W : Submodule F (Fin k → F), Module.finrank F W = k - r →
      colMemSubspaceCount (modifiedSimplexGen2 F u s t k) W =
        t * ((q ^ (k - r) - 1) / (q - 1)) + (q ^ extendSeq s (k - r) (φ W) 1 - 1) / (q - 1) -
          ∑ i ∈ Finset.Icc 2 s, (q ^ extendSeq s (k - r) (φ W) i - 1) / (q - 1) := fun W hWdim ↦ by
    rw [colMemSubspaceCount_modifiedSimplexGen2 F hs hst W, hWdim,
      extendSeq_of_one_le_le (φ W) le_rfl (by omega)]
    dsimp only [φ, q]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [extendSeq_of_one_le_le (φ W) (by have := (Finset.mem_Icc.mp hi).1; omega)
      (Finset.mem_Icc.mp hi).2]
    dsimp only [φ]
    rw [show i - 1 + 1 = i by have := (Finset.mem_Icc.mp hi).1; omega]
  have hmaps : ∀ W ∈ S_W, φ W ∈ modifiedSimplex2Z q s t k r j u := fun W hW ↦ by
    obtain ⟨hWdim, hWj⟩ := (Finset.mem_filter.mp hW).2; rw [mem_modifiedSimplex2Z]
    obtain ⟨h1, h2⟩ := subcodeSupportWeightDist_modifiedSimplexCode2_h1 hu0 hu huk W hWdim
    have hcol_le := InformationTheory.colMemSubspaceCount_le_card (modifiedSimplexGen2 F u s t k) W
    rw [hcard, hcol_rew W hWdim] at hWj hcol_le
    exact ⟨h1, h2, (modifiedSimplex2_weight_eq_iff hq hst hB (φ W)
      (fun i ↦ (le_min_iff.mp (h2 i).2).2)).mp ⟨hcol_le, hWj⟩⟩
  change S_W.card = modifiedSimplex2SSWD q s t k r j u
  rw [Finset.card_eq_sum_card_fiberwise hmaps, modifiedSimplex2SSWD_def]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  obtain ⟨hv1, hv2, hv3⟩ := (mem_modifiedSimplex2Z q s t k r j u v).mp hv
  let U_ext : ℕ → Submodule F (Fin k → F) :=
    fun i ↦ coordPrefixSubspace F k (if i ≤ s + 1 then u i else k)
  let v_ext : ℕ → ℕ := extendSeqMono s (k - r) v
  have hU_mono : Monotone U_ext := fun a b hab ↦ coordPrefixSubspace_mono F k <| by
    split_ifs with ha hb hb <;> first
      | exact le_of_lt_succ hu hab hb | exact huk ▸ le_of_lt_succ hu ha le_rfl | omega
  have hv_mono : Monotone v_ext := monotone_extendSeqMono fun i his ↦ by
    rcases eq_or_lt_of_le his with hi_eq | hilt
    · rw [hi_eq, extendSeq_succ_top, extendSeq_of_one_le_le v (by omega) le_rfl]
      exact (le_min_iff.mp (hv2 ⟨s - 1, by omega⟩).2).2
    · exact (hv1 ⟨i, hilt⟩).1
  have hU_top : U_ext (s + 1) = ⊤ := by simp [U_ext, huk]
  have hv_top : v_ext (s + 1) = k - r := by simp [v_ext]
  rw [show (S_W.filter fun W ↦ φ W = v).card =
      Submodule.flagSubspaceCount (s + 1) U_ext v_ext from by
    rw [Submodule.flagSubspaceCount_def,
      ← Nat.subtype_card (S_W.filter fun W ↦ φ W = v) (fun _ ↦ Finset.mem_filter)]
    refine Nat.card_congr
      { toFun := fun W ↦ ⟨W.1, by
          obtain ⟨hW_SW, hW_phi⟩ := W.2; obtain ⟨hWdim, _⟩ := (Finset.mem_filter.mp hW_SW).2
          refine ⟨hU_top ▸ le_top, hv_top.symm ▸ hWdim, fun i hi1 his ↦ ?_⟩
          change _ = extendSeqMono s (k - r) v i; rw [extendSeqMono_eq_of_le v his]
          rcases eq_or_lt_of_le his with hi_eq | hilt
          · rw [hi_eq, hU_top, top_inf_eq, extendSeq_succ_top]; exact hWdim
          · have hphi_i := congrFun hW_phi ⟨i - 1, by omega⟩; dsimp only [φ] at hphi_i
            rw [show (⟨i - 1, by omega⟩ : Fin s).1 + 1 = i by dsimp; omega] at hphi_i
            rw [show U_ext i = coordPrefixSubspace F k (u i) by simp [U_ext, his],
              extendSeq_of_one_le_le v hi1 (by omega), hphi_i]⟩
        invFun := fun V ↦ ⟨V.1, by
          obtain ⟨_, hVdim0, hVflag⟩ := V.2
          have hVdim : Module.finrank F V.1 = k - r := hVdim0.trans hv_top
          have hphi : ∀ i : Fin s, φ V.1 i = v i := fun i ↦ by
            have h1 := hVflag (i.1 + 1) (Nat.succ_pos i.1) (by omega)
            have hvi : v_ext (i.1 + 1) = v i := by
              change extendSeqMono s (k - r) v (i.1 + 1) = v i
              rw [extendSeqMono_eq_of_le v (by omega), extendSeq_succ_fin]
            rwa [show U_ext (i.1 + 1) = coordPrefixSubspace F k (u (i.1 + 1)) by
              simp [U_ext, show i.1 + 1 ≤ s + 1 by omega], hvi] at h1
          have hcol := hcol_rew V.1 hVdim; rw [funext hphi] at hcol
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVdim, ?_⟩, funext hphi⟩
          rw [hcard, hcol]; exact ((modifiedSimplex2_weight_eq_iff hq hst hB v
            (fun i ↦ (le_min_iff.mp (hv2 i).2).2)).mpr hv3).2⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl },
    Submodule.flagSubspaceCount_eq_prod (s + 1) hU_mono (by simp [U_ext, hu0])
      hv_mono (by simp [v_ext]), Nat.card_eq_fintype_card]
  refine Finset.prod_congr rfl fun i hi ↦ ?_; obtain ⟨_, his⟩ := Finset.mem_Icc.mp hi
  rw [show U_ext (i - 1) = coordPrefixSubspace F k (u (i - 1)) by
      simp [U_ext, show i - 1 ≤ s + 1 by omega],
    show U_ext i = coordPrefixSubspace F k (u i) by simp [U_ext, his],
    finrank_coordPrefixSubspace (huk ▸ le_of_lt_succ hu (by omega : i - 1 ≤ s + 1) le_rfl),
    finrank_coordPrefixSubspace (huk ▸ le_of_lt_succ hu his le_rfl)]
  dsimp only [v_ext, q]
  rw [extendSeqMono_eq_of_le v (by omega : i - 1 ≤ s + 1), extendSeqMono_eq_of_le v his]

private lemma weightDistribution_modifiedSimplexCode2_zero (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (u : ℕ → ℕ) (s t k : ℕ) :
    (modifiedSimplexCode2 F u s t k :
      Set (ModifiedSimplex2Idx F u s t k → F)).weightDistribution 0 = 1 :=
  Set.weightDistribution_zero (modifiedSimplexCode2 F u s t k).zero_mem

private def modifiedSimplex2Weight (q s t k : ℕ) (u : ℕ → ℕ) (m : ℕ) : ℕ :=
  let d := t * q ^ (k - 1) - ∑ i ∈ Finset.Icc 2 s, q ^ (u i - 1)
  if m = 0 then d + 1 else if m = 1 then d else d + ∑ i ∈ Finset.Icc 2 m, q ^ (u i - 1)

private lemma modifiedSimplex2_d_pos {q s t k : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ s) (hst : s ≤ t + 1)
    {u : ℕ → ℕ} (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    1 ≤ t * q ^ (k - 1) - ∑ i ∈ Finset.Icc 2 s, q ^ (u i - 1) := by
  have hk2 := two_le_of_lt_succ (by omega : 1 ≤ s) hu huk
  have h2_mem : 2 ∈ Finset.Icc 2 s := Finset.mem_Icc.mpr ⟨le_rfl, hs⟩
  have hu2_lt : u 2 < k := huk ▸ lt_of_lt_succ hu (by omega : 2 < s + 1) le_rfl
  have := Nat.pow_lt_pow_right (a := q) (by omega : 1 < q) (by omega : u 2 - 1 < k - 1)
  have := Finset.sum_erase_add (Finset.Icc 2 s) (fun i ↦ q ^ (u i - 1)) (a := 2) h2_mem
  have hrest : (∑ i ∈ (Finset.Icc 2 s).erase 2, q ^ (u i - 1)) ≤ (s - 2) * q ^ (k - 1) := by
    have h2 := Finset.sum_le_sum (s := (Finset.Icc 2 s).erase 2) fun i hi ↦
      Nat.pow_le_pow_right (by omega : 0 < q)
        (by have := u_lt_k_mem (a := 2) hu huk (Finset.mem_of_mem_erase hi)
            omega : u i - 1 ≤ k - 1)
    rwa [Finset.sum_const, Finset.card_erase_of_mem h2_mem, Nat.card_Icc,
      show s + 1 - 2 - 1 = s - 2 by omega, smul_eq_mul] at h2
  have hsmul : q ^ (k - 1) + (s - 2) * q ^ (k - 1) = (s - 1) * q ^ (k - 1) := by
    rw [← one_add_mul, show 1 + (s - 2) = s - 1 by omega]
  have := Nat.mul_le_mul_right (q ^ (k - 1)) (by omega : s - 1 ≤ t); omega

private lemma extendSeq_vm_eval {s k m : ℕ} {u : ℕ → ℕ} (hu0 : u 0 = 0) (huk : u (s + 1) = k)
    (hm : m ≤ s) {i : ℕ} (hi : i ≤ s + 1) :
    extendSeq s (k - 1) (fun j : Fin s ↦ if j.1 + 1 ≤ m then u (j.1 + 1) else u (j.1 + 1) - 1) i =
      if i ≤ m then u i else u i - 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simp [hu0]
  · rcases eq_or_lt_of_le hi with hi_eq | hilt
    · rw [hi_eq, extendSeq_succ_top, ite_eq_right (by omega), huk]
    · rw [extendSeq_of_one_le_le _ hipos (by omega)]; simp [show i - 1 + 1 = i by omega]

private lemma modifiedSimplex2_z_eq_at_vm {q s t k w m : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ s)
    (hst : s ≤ t + 1) {u : ℕ → ℕ} (hu0 : u 0 = 0) (hu1 : u 1 = 1)
    (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) (hm : m ≤ s) :
    let v_m : Fin s → ℕ := fun i ↦ if i.1 + 1 ≤ m then u (i.1 + 1) else u (i.1 + 1) - 1
    (t * ((q ^ k - q ^ (k - 1)) / (q - 1)) + 1 +
        ∑ i ∈ Finset.Icc 2 s, (q ^ extendSeq s (k - 1) v_m i - 1) / (q - 1) =
      w + (∑ i ∈ Finset.Icc 2 s, (q ^ u i - 1) / (q - 1)) +
        (q ^ extendSeq s (k - 1) v_m 1 - 1) / (q - 1)) ↔
    w = modifiedSimplex2Weight q s t k u m := by
  intro v_m; have hk2 := two_le_of_lt_succ (by omega : 1 ≤ s) hu huk
  have hd_pos := modifiedSimplex2_d_pos hq hs hst hu huk
  have hadd_tail : ∀ a, 2 ≤ a →
      (∑ i ∈ Finset.Icc a s, (q ^ (u i - 1) - 1) / (q - 1)) +
        ∑ i ∈ Finset.Icc a s, q ^ (u i - 1) =
      ∑ i ∈ Finset.Icc a s, (q ^ u i - 1) / (q - 1) := fun a _ ↦ by
    rw [← show (∑ i ∈ Finset.Icc a s, (q ^ u i - q ^ (u i - 1)) / (q - 1)) =
        ∑ i ∈ Finset.Icc a s, q ^ (u i - 1) from
      Finset.sum_congr rfl fun _ hi ↦ pow_sub_pow_div_pred hq (u_ge_one_mem (by omega) hu hi)]
    exact sum_Icc_pow_sub_one_div_add hq u
  rw [pow_sub_pow_div_pred hq (by omega : 1 ≤ k), extendSeq_vm_eval hu0 huk hm (by omega),
    Finset.sum_congr rfl fun i hi ↦ by
      rw [extendSeq_vm_eval hu0 huk hm (by have := (Finset.mem_Icc.mp hi).2; omega)]]
  dsimp only [modifiedSimplex2Weight]; rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [ite_eq_left rfl, ite_eq_right (by omega), hu1, Nat.sub_self, pow_zero, Nat.sub_self,
      Nat.zero_div, add_zero,
      Finset.sum_congr rfl fun i hi ↦ by
        rw [ite_eq_right (by have := (Finset.mem_Icc.mp hi).1; omega)]]
    have := hadd_tail 2 le_rfl; omega
  · rw [ite_eq_right (by omega : m ≠ 0), ite_eq_left (by omega : 1 ≤ m), hu1, pow_one,
      Nat.div_self (by omega : 0 < q - 1), sum_Icc_split (by omega : 2 ≤ m + 1) hm
        fun i ↦ (q ^ (if i ≤ m then u i else u i - 1) - 1) / (q - 1),
      sum_Icc_split (by omega : 2 ≤ m + 1) hm fun i ↦ (q ^ u i - 1) / (q - 1),
      Finset.sum_congr (s₁ := Finset.Icc 2 m)
        (f := fun i ↦ (q ^ (if i ≤ m then u i else u i - 1) - 1) / (q - 1)) rfl fun i hi ↦ by
        rw [ite_eq_left (Finset.mem_Icc.mp hi).2],
      Finset.sum_congr (s₁ := Finset.Icc (m + 1) s)
        (f := fun i ↦ (q ^ (if i ≤ m then u i else u i - 1) - 1) / (q - 1)) rfl fun i hi ↦ by
        rw [ite_eq_right (by have := (Finset.mem_Icc.mp hi).1; omega)]]
    rw [sum_Icc_split (by omega : 2 ≤ m + 1) hm fun i ↦ q ^ (u i - 1)] at hd_pos ⊢
    have had := hadd_tail (m + 1) (by omega); rw [← Nat.sub_sub] at hd_pos
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm1) with hm_eq | hm2
    · subst hm_eq; rw [ite_eq_left rfl]
      simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 < 2), Finset.sum_empty,
        zero_add, show (1 : ℕ) + 1 = 2 by rfl] at had hd_pos ⊢
      omega
    · rw [ite_eq_right (by omega : m ≠ 1), ← Nat.sub_sub]; omega

private lemma modifiedSimplex2Z_one_iff {q s t k w : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ s) (hst : s ≤ t + 1)
    {u : ℕ → ℕ} (hu0 : u 0 = 0) (hu1 : u 1 = 1) (hu : ∀ i ≤ s, u i < u (i + 1))
    (huk : u (s + 1) = k) (v : Fin s → ℕ) :
    v ∈ modifiedSimplex2Z q s t k 1 w u ↔ ∃ m ≤ s,
      (v = fun i : Fin s ↦ if i.1 + 1 ≤ m then u (i.1 + 1) else u (i.1 + 1) - 1) ∧
      w = modifiedSimplex2Weight q s t k u m := by
  have hk2 := two_le_of_lt_succ (by omega : 1 ≤ s) hu huk
  rw [mem_modifiedSimplex2Z]; constructor
  · rintro ⟨hv1, hv2, hv3⟩
    have hv_le_u : ∀ i ≤ s + 1, extendSeq s (k - 1) v i ≤ u i := fun i his ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp
      · rcases eq_or_lt_of_le his with hi_eq | hilt
        · rw [hi_eq, extendSeq_succ_top, huk]; exact Nat.sub_le k 1
        · rw [extendSeq_of_one_le_le v hipos (by omega)]
          have hle := (le_min_iff.mp (hv2 ⟨i - 1, by omega⟩).2).1
          rwa [show i - 1 + 1 = i by omega] at hle
    let δ : ℕ → ℕ := fun i ↦ u i - extendSeq s (k - 1) v i
    have hδ_mono : ∀ i ≤ s, δ i ≤ δ (i + 1) := fun i his ↦ by
      dsimp only [δ]; have h1 := hv_le_u i (by omega); have h2 := hv_le_u (i + 1) (by omega)
      rcases eq_or_lt_of_le his with hi_eq | hilt
      · rw [hi_eq, extendSeq_succ_top, huk, extendSeq_of_one_le_le v (by omega) le_rfl]
        have hle_max := le_trans (le_max_right _ _) (hv2 ⟨s - 1, by omega⟩).1
        rw [show s - 1 + 1 = s by omega] at hle_max; omega
      · have hmono := (hv1 ⟨i, hilt⟩).1; have hstep := (hv1 ⟨i, hilt⟩).2
        dsimp only at hmono hstep
        have hui := (hu i his).le; zify [h1, h2, hmono, hui]; omega
    obtain ⟨m, ⟨hm_icc, hm_char⟩, _⟩ := monotone_zero_one_classify hδ_mono (by simp [δ, hu0])
      (by dsimp only [δ]; rw [extendSeq_succ_top, huk]; omega)
    have hm : m ≤ s := (Finset.mem_Icc.mp hm_icc).2
    have hv_eq : v = fun i : Fin s ↦ if i.1 + 1 ≤ m then u (i.1 + 1) else u (i.1 + 1) - 1 := by
      ext i; have hchar := hm_char (i.1 + 1) (by omega)
      have hle := hv_le_u (i.1 + 1) (by omega); dsimp only [δ] at hchar
      rw [extendSeq_succ_fin] at hchar hle; split_ifs at hchar ⊢ <;> omega
    exact ⟨m, hm, hv_eq,
      (modifiedSimplex2_z_eq_at_vm hq hs hst hu0 hu1 hu huk hm).mp (hv_eq ▸ hv3)⟩
  · rintro ⟨m, hm, rfl, rfl⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_,
      (modifiedSimplex2_z_eq_at_vm hq hs hst hu0 hu1 hu huk hm).mpr rfl⟩
    · rw [extendSeq_vm_eval hu0 huk hm (by have := i.isLt; omega),
        extendSeq_vm_eval hu0 huk hm (by have := i.isLt; omega)]
      have := hu i.1 (by have := i.isLt; omega)
      have := le_trans (Nat.succ_pos i.1)
        (id_le_of_lt_succ hu (i := i.1 + 1) (by have := i.isLt; omega))
      split_ifs <;> omega
    · have := le_trans (Nat.succ_pos i.1)
        (id_le_of_lt_succ hu (i := i.1 + 1) (by have := i.isLt; omega))
      have := huk ▸ lt_of_lt_succ hu (by have := i.isLt; omega : i.1 + 1 < s + 1) le_rfl
      dsimp only; split_ifs <;> omega

private lemma injective_modifiedSimplex2Weight {q s t k : ℕ} (hq : 2 ≤ q) (hs : 2 ≤ s)
    {u : ℕ → ℕ} (hu1 : u 1 = 1) (hu : ∀ i ≤ s, u i < u (i + 1)) :
    ∀ a ≤ s, ∀ b ≤ s,
      modifiedSimplex2Weight q s t k u a = modifiedSimplex2Weight q s t k u b → a = b := by
  have h2_ge : 2 ≤ q ^ (u 2 - 1) :=
    le_trans hq (Nat.le_self_pow (by have h := hu 1 (by omega); change u 1 < u 2 at h; omega) q)
  have hlt_tail : ∀ a b, 2 ≤ a → a < b → b ≤ s →
      modifiedSimplex2Weight q s t k u a < modifiedSimplex2Weight q s t k u b :=
    fun a b ha hab _ ↦ by
      dsimp only [modifiedSimplex2Weight]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      have : 0 < q ^ (u b - 1) := Nat.pow_pos (by omega)
      have := Finset.sum_erase_add (Finset.Icc 2 b) (fun i ↦ q ^ (u i - 1))
        (a := b) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have := Finset.sum_le_sum_of_subset (f := fun i ↦ q ^ (u i - 1))
        (fun i hi ↦ by simp only [Finset.mem_erase, Finset.mem_Icc] at hi ⊢; omega :
          Finset.Icc 2 a ⊆ (Finset.Icc 2 b).erase b)
      omega
  have h0_lt : ∀ b, 2 ≤ b → b ≤ s →
      modifiedSimplex2Weight q s t k u 0 < modifiedSimplex2Weight q s t k u b := fun b hb2 hbs ↦
    (show modifiedSimplex2Weight q s t k u 0 < modifiedSimplex2Weight q s t k u 2 by
      dsimp only [modifiedSimplex2Weight]
      rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), Finset.Icc_self,
        Finset.sum_singleton]; omega).trans_le
      (by rcases eq_or_lt_of_le hb2 with rfl | h; · exact le_rfl
          · exact (hlt_tail 2 b le_rfl h hbs).le)
  have h10 : modifiedSimplex2Weight q s t k u 1 < modifiedSimplex2Weight q s t k u 0 := by
    dsimp only [modifiedSimplex2Weight]
    rw [ite_eq_right (by omega : 1 ≠ 0), ite_eq_left rfl, ite_eq_left rfl]; omega
  have hne_lt : ∀ x y, x < y → y ≤ s →
      modifiedSimplex2Weight q s t k u x ≠ modifiedSimplex2Weight q s t k u y := by
    intro x y hxy hys; rcases x with _ | _ | x
    · rcases eq_or_lt_of_le (by omega : 1 ≤ y) with rfl | hy2
      · exact h10.ne.symm
      · exact (h0_lt y hy2 hys).ne
    · exact (h10.trans (h0_lt y (by omega) hys)).ne
    · exact (hlt_tail (x + 2) y (by omega) hxy hys).ne
  intro a ha b hb heq; rcases Nat.lt_trichotomy a b with hab | rfl | hba
  · exact absurd heq (hne_lt a b hab hb)
  · rfl
  · exact absurd heq.symm (hne_lt b a hba ha)

private lemma weightDistribution_modifiedSimplexCode2_of_m (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {u : ℕ → ℕ} {s t k : ℕ} (hs : 2 ≤ s) (hst : s ≤ t + 1) (hu0 : u 0 = 0)
    (hu1 : u 1 = 1) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) {m : ℕ} (hm : m ≤ s) :
    let q := Fintype.card F
    (modifiedSimplexCode2 F u s t k :
      Set (ModifiedSimplex2Idx F u s t k → F)).weightDistribution
        (modifiedSimplex2Weight q s t k u m) = q ^ (k - u m) - q ^ (k - u (m + 1)) := by
  intro q; have hq : 2 ≤ q := Fintype.one_lt_card
  have hk2 := two_le_of_lt_succ (by omega : 1 ≤ s) hu huk
  have hd_pos := modifiedSimplex2_d_pos hq hs hst hu huk
  set w := modifiedSimplex2Weight q s t k u m
  have hw_pos : 0 < w := by dsimp only [w, modifiedSimplex2Weight]; split_ifs <;> omega
  let v_m : Fin s → ℕ := fun i ↦ if i.1 + 1 ≤ m then u (i.1 + 1) else u (i.1 + 1) - 1
  have hZ_eq : modifiedSimplex2Z q s t k 1 w u = {v_m} := by
    ext v; rw [modifiedSimplex2Z_one_iff hq hs hst hu0 hu1 hu huk v, Finset.mem_singleton]
    refine ⟨fun ⟨m', hm', hv, hw⟩ ↦ ?_, fun hv ↦ ⟨m, hm, hv, rfl⟩⟩
    dsimp only [w] at hw
    obtain rfl := injective_modifiedSimplex2Weight hq hs hu1 hu m hm m' hm' hw; exact hv
  have hprod :
      (∏ i ∈ Finset.Icc 1 (s + 1),
        q ^ ((u (i - 1) - extendSeq s (k - 1) v_m (i - 1)) *
          (extendSeq s (k - 1) v_m i - extendSeq s (k - 1) v_m (i - 1))) *
          qBinom q (u i - u (i - 1))
            (extendSeq s (k - 1) v_m i - extendSeq s (k - 1) v_m (i - 1))) =
      (q ^ (k - u m) - q ^ (k - u (m + 1))) / (q - 1) := by
    rw [← prod_rOne_eq_pow_sub_pow_div hq hm hu huk]
    refine Finset.prod_congr rfl fun i hi ↦ ?_; have his := (Finset.mem_Icc.mp hi).2
    rw [extendSeq_vm_eval hu0 huk hm his, extendSeq_vm_eval hu0 huk hm (by omega)]
  rw [InformationTheory.weightDistribution_eq_sub_one_mul_subcodeSupportWeightDist_one _ hw_pos,
    subcodeSupportWeightDist_modifiedSimplexCode2 F hs hst hu0 hu1 hu huk le_rfl (by omega) w]
  change (q - 1) * modifiedSimplex2SSWD q s t k 1 w u = q ^ (k - u m) - q ^ (k - u (m + 1))
  rw [modifiedSimplex2SSWD_def, hZ_eq, Finset.sum_singleton, hprod]
  exact sub_one_mul_pow_sub_pow_div
    (Nat.sub_le_sub_left (hu m hm).le k : k - u (m + 1) ≤ k - u m)

/-- Multiplicity of the minimum weight `d` in `modifiedSimplexCode2`. -/
theorem weightDistribution_modifiedSimplexCode2_d (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {u : ℕ → ℕ} {s t k : ℕ} (hs : 2 ≤ s) (hst : s ≤ t + 1) (hu0 : u 0 = 0)
    (hu1 : u 1 = 1) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    let q := Fintype.card F; let d := t * q ^ (k - 1) - ∑ i ∈ Finset.Icc 2 s, q ^ (u i - 1)
    (modifiedSimplexCode2 F u s t k :
      Set (ModifiedSimplex2Idx F u s t k → F)).weightDistribution d =
      q ^ (k - 1) - q ^ (k - u 2) := by
  simpa [modifiedSimplex2Weight, hu1] using
    weightDistribution_modifiedSimplexCode2_of_m F hs hst hu0 hu1 hu huk (by omega : 1 ≤ s)

/-- Multiplicity of weight `d + 1` in `modifiedSimplexCode2`. -/
theorem weightDistribution_modifiedSimplexCode2_d_add_one (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {u : ℕ → ℕ} {s t k : ℕ} (hs : 2 ≤ s) (hst : s ≤ t + 1) (hu0 : u 0 = 0)
    (hu1 : u 1 = 1) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    let q := Fintype.card F; let d := t * q ^ (k - 1) - ∑ i ∈ Finset.Icc 2 s, q ^ (u i - 1)
    (modifiedSimplexCode2 F u s t k :
      Set (ModifiedSimplex2Idx F u s t k → F)).weightDistribution (d + 1) =
      q ^ k - q ^ (k - 1) := by
  simpa [modifiedSimplex2Weight, hu0, hu1] using
    weightDistribution_modifiedSimplexCode2_of_m F hs hst hu0 hu1 hu huk (Nat.zero_le s)

/-- Multiplicities of the higher nonzero weights `d + ∑ i ∈ Finset.Icc 2 m, q ^ (u i - 1)` for
`2 ≤ m ≤ s` in `modifiedSimplexCode2`. -/
theorem weightDistribution_modifiedSimplexCode2_d_add_sum (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {u : ℕ → ℕ} {s t k : ℕ} (hs : 2 ≤ s) (hst : s ≤ t + 1) (hu0 : u 0 = 0)
    (hu1 : u 1 = 1) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k)
    {m : ℕ} (hm2 : 2 ≤ m) (hms : m ≤ s) :
    let q := Fintype.card F; let d := t * q ^ (k - 1) - ∑ i ∈ Finset.Icc 2 s, q ^ (u i - 1)
    (modifiedSimplexCode2 F u s t k :
      Set (ModifiedSimplex2Idx F u s t k → F)).weightDistribution
        (d + ∑ i ∈ Finset.Icc 2 m, q ^ (u i - 1)) = q ^ (k - u m) - q ^ (k - u (m + 1)) := by
  simpa [modifiedSimplex2Weight, show m ≠ 0 by omega, show m ≠ 1 by omega] using
    weightDistribution_modifiedSimplexCode2_of_m F hs hst hu0 hu1 hu huk hms

/-- Vanishing of `weightDistribution` on `modifiedSimplexCode2` at all remaining nonzero weights.
-/
theorem weightDistribution_modifiedSimplexCode2_eq_zero_of_notMem (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {u : ℕ → ℕ} {s t k : ℕ} (hs : 2 ≤ s) (hst : s ≤ t + 1) (hu0 : u 0 = 0)
    (hu1 : u 1 = 1) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) {w : ℕ}
    (hw0 : w ≠ 0)
    (hwd : w ≠ t * Fintype.card F ^ (k - 1) - ∑ i ∈ Finset.Icc 2 s, Fintype.card F ^ (u i - 1))
    (hwd1 : w ≠ (t * Fintype.card F ^ (k - 1) -
      ∑ i ∈ Finset.Icc 2 s, Fintype.card F ^ (u i - 1)) + 1)
    (hwm : ∀ m, 2 ≤ m → m ≤ s → w ≠ (t * Fintype.card F ^ (k - 1) -
      ∑ i ∈ Finset.Icc 2 s, Fintype.card F ^ (u i - 1)) +
      ∑ i ∈ Finset.Icc 2 m, Fintype.card F ^ (u i - 1)) :
    (modifiedSimplexCode2 F u s t k :
      Set (ModifiedSimplex2Idx F u s t k → F)).weightDistribution w = 0 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hk2 := two_le_of_lt_succ (by omega : 1 ≤ s) hu huk
  rw [InformationTheory.weightDistribution_eq_sub_one_mul_subcodeSupportWeightDist_one _
      (Nat.pos_of_ne_zero hw0),
    subcodeSupportWeightDist_modifiedSimplexCode2 F hs hst hu0 hu1 hu huk le_rfl (by omega) w,
    modifiedSimplex2SSWD_def, show modifiedSimplex2Z (Fintype.card F) s t k 1 w u = ∅ from by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      obtain ⟨m, hm, _, hw⟩ := (modifiedSimplex2Z_one_iff hq hs hst hu0 hu1 hu huk v).mp hv
      dsimp only [modifiedSimplex2Weight] at hw
      split_ifs at hw <;> [exact hwd1 hw; exact hwd hw; exact hwm m (by omega) hm hw],
    Finset.sum_empty, mul_zero]

/-- Existential `[n, k, d]_q` linear code in `Fin n → F` from the second modified simplex
construction: for any `0 = u₀ < 1 = u₁ < u₂ < ... < u_s < u_{s+1} = k` and `2 ≤ s ≤ t + 1`,
there exists a linear code `C : LinearCode F (Fin n)` with exact dimension, minimum distance,
weight distribution, `r`-GHWs, `r`-SSWDs, and `u₂`-Griesmer / almost Griesmer / distance
optimality. -/
theorem exists_modifiedSimplexRGriesmerCode (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {u : ℕ → ℕ} {s t k : ℕ} (hs : 2 ≤ s) (hst : s ≤ t + 1) (hu0 : u 0 = 0)
    (hu1 : u 1 = 1) (hu : ∀ i ≤ s, u i < u (i + 1)) (huk : u (s + 1) = k) :
    let q := Fintype.card F
    let n := t * ((q ^ k - 1) / (q - 1)) - ∑ i ∈ Finset.Icc 2 s, (q ^ u i - 1) / (q - 1) + 1
    let d := t * q ^ (k - 1) - ∑ i ∈ Finset.Icc 2 s, q ^ (u i - 1)
    ∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d ∧
      (C : Set (Fin n → F)).weightDistribution 0 = 1 ∧
      (C : Set (Fin n → F)).weightDistribution d = q ^ (k - 1) - q ^ (k - u 2) ∧
      (C : Set (Fin n → F)).weightDistribution (d + 1) = q ^ k - q ^ (k - 1) ∧
      (∀ m, 2 ≤ m → m ≤ s →
        (C : Set (Fin n → F)).weightDistribution (d + ∑ i ∈ Finset.Icc 2 m, q ^ (u i - 1)) =
          q ^ (k - u m) - q ^ (k - u (m + 1))) ∧
      (∀ w, w ≠ 0 → w ≠ d → w ≠ d + 1 →
        (∀ m, 2 ≤ m → m ≤ s → w ≠ d + ∑ i ∈ Finset.Icc 2 m, q ^ (u i - 1)) →
        (C : Set (Fin n → F)).weightDistribution w = 0) ∧
      (IsRGriesmerCode C (u 2) ∧ IsAlmostGriesmerCode C ∧ IsDistanceOptimalCode C) ∧
      (∀ r, 1 ≤ r → r ≤ k → generalizedHammingWeight C r = if r < u 2 then
          t * ((q ^ k - q ^ (k - r)) / (q - 1)) -
            ∑ i ∈ Finset.Icc 2 s, (q ^ u i - q ^ (u i - r)) / (q - 1)
        else t * ((q ^ k - q ^ (k - r)) / (q - 1)) -
          (∑ i ∈ Finset.Icc 2 s, (q ^ u i - 1) / (q - 1)) +
          ∑ i ∈ Finset.Icc (modifiedSimplexJr u s r + 1) s, (q ^ (u i - r) - 1) / (q - 1) + 1) ∧
      (∀ r, 1 ≤ r → r ≤ k → ∀ j,
        subcodeSupportWeightDist C r j = modifiedSimplex2SSWD q s t k r j u) := by
  intro q n d; have hcard := card_modifiedSimplex2Idx F hs hst hu1 hu huk
  let e : ModifiedSimplex2Idx F u s t k ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let C₀ := modifiedSimplexCode2 F u s t k
  let C : LinearCode F (Fin n) := C₀.map
    (LinearEquiv.funCongrLeft F F e.symm : (ModifiedSimplex2Idx F u s t k → F) →ₗ[F] (Fin n → F))
  have hperm : IsPermutationEquivalent C₀ C := isPermutationEquivalent_iff.mpr ⟨e, rfl⟩
  have hmon := hperm.isMonomialEquivalent
  have hdim : Module.finrank F C = k :=
    hperm.finrank_eq.symm.trans (finrank_modifiedSimplexCode2 F (t := t) hs hu huk)
  have hd : (C : Set (Fin n → F)).hammingMinDist = d := hperm.hammingMinDist_eq.symm.trans
    (hammingMinDist_modifiedSimplexCode2 F hs hst hu0 hu1 hu huk)
  obtain ⟨hrG₀, hAG₀, hopt₀⟩ := isRGriesmerCode_modifiedSimplexCode2 F hs hst hu0 hu1 hu huk
  have hdef_eq : ∀ j, rGriesmerDefect C j = rGriesmerDefect C₀ j := fun j ↦ by
    rw [InformationTheory.rGriesmerDefect_def, InformationTheory.rGriesmerDefect_def,
      Fintype.card_fin, hcard, hdim, finrank_modifiedSimplexCode2 F (t := t) hs hu huk,
      ← InformationTheory.generalizedHammingWeight_eq_of_isMonomialEquivalent hmon]
  refine ⟨C, hdim, hd,
    (hmon.weightDistribution_eq 0).symm.trans (weightDistribution_modifiedSimplexCode2_zero ..),
    (hmon.weightDistribution_eq d).symm.trans
      (weightDistribution_modifiedSimplexCode2_d F hs hst hu0 hu1 hu huk),
    (hmon.weightDistribution_eq (d + 1)).symm.trans
      (weightDistribution_modifiedSimplexCode2_d_add_one F hs hst hu0 hu1 hu huk),
    fun m hm2 hms ↦ (hmon.weightDistribution_eq _).symm.trans
      (weightDistribution_modifiedSimplexCode2_d_add_sum F hs hst hu0 hu1 hu huk hm2 hms),
    fun w hw0 hwd hwd1 hwm ↦ (hmon.weightDistribution_eq w).symm.trans
      (weightDistribution_modifiedSimplexCode2_eq_zero_of_notMem F hs hst hu0 hu1 hu huk
        hw0 hwd hwd1 hwm),
    ⟨by rw [InformationTheory.isRGriesmerCode_iff] at hrG₀ ⊢
        rw [finrank_modifiedSimplexCode2 F (t := t) hs hu huk] at hrG₀
        rw [hdim]; simp_rw [hdef_eq]; exact hrG₀,
     by rw [InformationTheory.isAlmostGriesmerCode_iff] at hAG₀ ⊢
        rw [finrank_modifiedSimplexCode2 F (t := t) hs hu huk] at hAG₀
        rw [hdim, hdef_eq]; exact hAG₀,
     InformationTheory.isDistanceOptimalCode_of_isPermutationEquivalent hperm hopt₀⟩,
    fun r hr1 hrk ↦ (InformationTheory.generalizedHammingWeight_eq_of_isMonomialEquivalent
      hmon r).symm.trans (generalizedHammingWeight_modifiedSimplexCode2 F hs hst hu0 hu1 hu huk
        hr1 hrk),
    fun r hr1 hrk j ↦ (InformationTheory.subcodeSupportWeightDist_eq_of_isMonomialEquivalent
      hmon r j).symm.trans (subcodeSupportWeightDist_modifiedSimplexCode2 F hs hst hu0 hu1 hu huk
        hr1 hrk j)⟩

end SSWDAndWeightDistribution

/-! ### Support cardinality bound and ternary examples (`\label{2}`, `\label{ee124}`) -/

section Corollary39AndExample310

/-- Support cardinality upper bound (`Finset` form) for `modifiedSimplexCode2`: for `s = 2` and
`1 ≤ r ≤ k`, the number of nonzero `r`-SSWD weights is at most
`min (2 * u 2) (min (2 * (r + 1)) (min (2 * (k - r + 1)) (2 * (k - u 2 + 1))))`. -/
theorem card_support_subcodeSupportWeightDist_modifiedSimplexCode2_le (F : Type*) [Field F]
    [Fintype F] {u : ℕ → ℕ} {t k r : ℕ} (ht : 1 ≤ t) (hu0 : u 0 = 0) (hu1 : u 1 = 1)
    (hu : ∀ i ≤ 2, u i < u (i + 1)) (huk : u 3 = k) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    let n := Fintype.card (ModifiedSimplex2Idx F u 2 t k)
    ((Finset.Icc 1 n).filter fun j ↦
        subcodeSupportWeightDist (modifiedSimplexCode2 F u 2 t k) r j ≠ 0).card ≤
      min (2 * u 2) (min (2 * (r + 1)) (min (2 * (k - r + 1)) (2 * (k - u 2 + 1)))) := by
  intro n; have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hu2_gt : 1 < u 2 := by have h := hu 1 (by omega); change u 1 < u 2 at h; omega
  have hu2_le : u 2 ≤ k := huk ▸ (hu 2 le_rfl).le
  let f : ℕ × ℕ → ℕ := fun p ↦
    (t * ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)) + 1 +
      (Fintype.card F ^ p.2 - 1) / (Fintype.card F - 1)) -
      ((Fintype.card F ^ u 2 - 1) / (Fintype.card F - 1) +
        (Fintype.card F ^ p.1 - 1) / (Fintype.card F - 1))
  have hmem_witness : ∀ j ∈ (Finset.Icc 1 n).filter (fun j ↦
      subcodeSupportWeightDist (modifiedSimplexCode2 F u 2 t k) r j ≠ 0),
      ∃ v₀ v₁ : ℕ, v₀ ∈ Finset.Icc 0 1 ∧ v₁ - v₀ ∈ Finset.Icc 0 (u 2 - 1) ∧
        v₁ ∈ Finset.Icc (max 0 (u 2 - r)) (min (u 2) (k - r)) ∧ v₀ ≤ v₁ ∧ f (v₀, v₁) = j := by
    intro j hj; have hj_ne := (Finset.mem_filter.mp hj).2
    rw [subcodeSupportWeightDist_modifiedSimplexCode2 F le_rfl (by omega : 2 ≤ t + 1)
      hu0 hu1 hu huk hr1 hrk j, modifiedSimplex2SSWD_def] at hj_ne
    have hne : (modifiedSimplex2Z (Fintype.card F) 2 t k r j u).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      change (∑ v ∈ modifiedSimplex2Z (Fintype.card F) 2 t k r j u, _) ≠ 0 at hj_ne
      rw [hemp, Finset.sum_empty] at hj_ne; exact hj_ne rfl
    obtain ⟨v, hv⟩ := hne
    obtain ⟨hv1, hv2, hv3⟩ := (mem_modifiedSimplex2Z (Fintype.card F) 2 t k r j u v).mp hv
    have hv0_eq : extendSeq 2 (k - r) v 1 = v 0 := extendSeq_of_one_le_le v le_rfl (by omega)
    have hv1_eq : extendSeq 2 (k - r) v 2 = v 1 := extendSeq_of_one_le_le v (by omega) le_rfl
    have h01 := hv1 ⟨0, by decide⟩; have h12 := hv1 ⟨1, by decide⟩
    have hv2_1 := hv2 ⟨1, by decide⟩
    dsimp only at h01 h12
    change max 0 (u 2 - r) ≤ v 1 ∧ v 1 ≤ min (u 2) (k - r) at hv2_1
    rw [zero_add, extendSeq_zero, hv0_eq, hu0, hu1] at h01
    rw [hv0_eq, hv1_eq, hu1] at h12
    refine ⟨v 0, v 1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, h12.2⟩, Finset.mem_Icc.mpr hv2_1, h12.1, ?_⟩
    simp only [Finset.Icc_self, Finset.sum_singleton, hv0_eq, hv1_eq] at hv3
    have hv0_le : (Fintype.card F ^ v 0 - 1) / (Fintype.card F - 1) ≤ 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : v 0 ≤ 1) with h0 | h1
      · simp [h0]
      · rw [h1, pow_one, Nat.div_self (by omega)]
    have hdiv_le : (Fintype.card F ^ u 2 - 1) / (Fintype.card F - 1) ≤
        t * ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)) :=
      (pow_sub_one_div_le_pow_sub_pow_div hq (huk ▸ hu 2 le_rfl) hr1 hrk).trans
        (Nat.le_mul_of_pos_left _ ht)
    dsimp only [f]
    generalize t * ((Fintype.card F ^ k - Fintype.card F ^ (k - r)) / (Fintype.card F - 1)) = A₁
      at hv3 hdiv_le ⊢
    generalize (Fintype.card F ^ v 1 - 1) / (Fintype.card F - 1) = V₁,
      (Fintype.card F ^ u 2 - 1) / (Fintype.card F - 1) = U₂,
      (Fintype.card F ^ v 0 - 1) / (Fintype.card F - 1) = V₀ at hv3 hdiv_le hv0_le ⊢
    omega
  have hcard_diff : ((Finset.Icc 1 n).filter fun j ↦
      subcodeSupportWeightDist (modifiedSimplexCode2 F u 2 t k) r j ≠ 0).card ≤ 2 * u 2 := by
    refine ((Finset.card_le_card (t := (Finset.Icc 0 1 ×ˢ Finset.Icc 0 (u 2 - 1)).image
        fun p : ℕ × ℕ ↦ f (p.1, p.1 + p.2)) fun j hj ↦ ?_).trans Finset.card_image_le).trans ?_
    · obtain ⟨v₀, v₁, hv₀, hdiff, _, hv01, rfl⟩ := hmem_witness j hj
      exact Finset.mem_image.mpr ⟨(v₀, v₁ - v₀), Finset.mem_product.mpr ⟨hv₀, hdiff⟩,
        by dsimp only; rw [Nat.add_sub_cancel' hv01]⟩
    · rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]; omega
  have hle_prod : ((Finset.Icc 1 n).filter fun j ↦
      subcodeSupportWeightDist (modifiedSimplexCode2 F u 2 t k) r j ≠ 0).card ≤
      2 * (min (u 2) (k - r) + 1 - max 0 (u 2 - r)) := by
    refine ((Finset.card_le_card (t := (Finset.Icc 0 1 ×ˢ
        Finset.Icc (max 0 (u 2 - r)) (min (u 2) (k - r))).image f) fun j hj ↦ ?_).trans
        Finset.card_image_le).trans_eq ?_
    · obtain ⟨v₀, v₁, hv₀, _, hv₁, _, rfl⟩ := hmem_witness j hj
      exact Finset.mem_image.mpr ⟨(v₀, v₁), Finset.mem_product.mpr ⟨hv₀, hv₁⟩, rfl⟩
    · rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
  refine le_min hcard_diff (le_min ?_ (le_min ?_ ?_)) <;> omega

/-- Set-cardinality support bound (`Set.ncard` form) for `modifiedSimplexCode2` when `s = 2`. -/
theorem ncard_support_subcodeSupportWeightDist_modifiedSimplexCode2_le (F : Type*) [Field F]
    [Finite F] {u : ℕ → ℕ} {t k r : ℕ} (ht : 1 ≤ t) (hu0 : u 0 = 0) (hu1 : u 1 = 1)
    (hu : ∀ i ≤ 2, u i < u (i + 1)) (huk : u 3 = k) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    {j : ℕ | subcodeSupportWeightDist (modifiedSimplexCode2 F u 2 t k) r j ≠ 0}.ncard ≤
      min (2 * u 2) (min (2 * (r + 1)) (min (2 * (k - r + 1)) (2 * (k - u 2 + 1)))) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let C := modifiedSimplexCode2 F u 2 t k
  have hd_pos : 1 ≤ generalizedHammingWeight C r := by
    rw [generalizedHammingWeight_modifiedSimplexCode2 F le_rfl (by omega : 2 ≤ t + 1)
      hu0 hu1 hu huk hr1 hrk]
    split_ifs with hr_lt
    · rw [Finset.Icc_self, Finset.sum_singleton, pow_sub_pow_sub_div_eq_mul_sum_range hq hrk,
        pow_sub_pow_sub_div_eq_mul_sum_range hq (by omega : r ≤ u 2)]
      have hu2_lt : u 2 < k := huk ▸ hu 2 le_rfl
      have hP_pos : 1 ≤ ∑ b ∈ Finset.range r, Fintype.card F ^ b := by
        simpa using Finset.single_le_sum (f := fun b ↦ Fintype.card F ^ b)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hr1)
      have hmul_lt := Nat.mul_lt_mul_of_pos_right
        (Nat.pow_lt_pow_right (by omega : 1 < Fintype.card F) (by omega : u 2 - r < k - r)) hP_pos
      have h1t := Nat.le_mul_of_pos_left
        (Fintype.card F ^ (k - r) * ∑ b ∈ Finset.range r, Fintype.card F ^ b) ht; omega
    · omega
  have hset_eq : {j : ℕ | subcodeSupportWeightDist C r j ≠ 0} =
      ((Finset.Icc 1 (Fintype.card (ModifiedSimplex2Idx F u 2 t k))).filter
        fun j ↦ subcodeSupportWeightDist C r j ≠ 0 : Finset ℕ) := by
    ext j; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun hj ↦ ⟨⟨?_, ?_⟩, hj⟩, fun h ↦ h.2⟩
    · by_contra hlt
      exact hj (InformationTheory.subcodeSupportWeightDist_eq_zero_of_lt_generalizedHammingWeight
        C (by omega))
    · by_contra hlt
      exact hj (InformationTheory.subcodeSupportWeightDist_eq_zero_of_card_lt C (by omega))
  rw [hset_eq, Set.ncard_coe_finset]
  exact card_support_subcodeSupportWeightDist_modifiedSimplexCode2_le F ht hu0 hu1 hu huk hr1 hrk

/-- Flag dimension sequence `0 < 1 < 2 < 4` for the ternary `2`-Griesmer code `C₁`. -/
def example310U1 : ℕ → ℕ | 0 => 0 | 1 => 1 | 2 => 2 | _ => 4

/-- Defining equation for `example310U1`. -/
theorem example310U1_def (i : ℕ) :
    example310U1 i = match i with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 4 := by
  rcases i with _ | _ | _ | _ <;> rfl

/-- Evaluation of `example310U1` at `0`. -/
@[simp] theorem example310U1_zero : example310U1 0 = 0 := rfl

/-- Evaluation of `example310U1` at `1`. -/
@[simp] theorem example310U1_one : example310U1 1 = 1 := rfl

/-- Evaluation of `example310U1` at `2`. -/
@[simp] theorem example310U1_two : example310U1 2 = 2 := rfl

/-- Evaluation of `example310U1` at `3`. -/
@[simp] theorem example310U1_three : example310U1 3 = 4 := rfl

/-- Flag dimension sequence `0 < 1 < 3 < 4` for the ternary `3`-Griesmer code `C₂`. -/
def example310U2 : ℕ → ℕ | 0 => 0 | 1 => 1 | 2 => 3 | _ => 4

/-- Defining equation for `example310U2`. -/
theorem example310U2_def (i : ℕ) :
    example310U2 i = match i with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 4 := by
  rcases i with _ | _ | _ | _ <;> rfl

/-- Evaluation of `example310U2` at `0`. -/
@[simp] theorem example310U2_zero : example310U2 0 = 0 := rfl

/-- Evaluation of `example310U2` at `1`. -/
@[simp] theorem example310U2_one : example310U2 1 = 1 := rfl

/-- Evaluation of `example310U2` at `2`. -/
@[simp] theorem example310U2_two : example310U2 2 = 3 := rfl

/-- Evaluation of `example310U2` at `3`. -/
@[simp] theorem example310U2_three : example310U2 3 = 4 := rfl

private lemma example310U1_strict : ∀ i ≤ 2, example310U1 i < example310U1 (i + 1) := by
  intro i hi; interval_cases i <;> decide

private lemma example310U2_strict : ∀ i ≤ 2, example310U2 i < example310U2 (i + 1) := by
  intro i hi; interval_cases i <;> decide

/-- The `[37, 4, 24]_3` ternary `2`-Griesmer code `C₁` instantiated with `u = example310U1`,
`s = 2`, `t = 1`, and `k = 4`. -/
noncomputable def example310C1 :
    LinearCode (ZMod 3) (ModifiedSimplex2Idx (ZMod 3) example310U1 2 1 4) :=
  modifiedSimplexCode2 (ZMod 3) example310U1 2 1 4

/-- Defining equation for `example310C1`. -/
theorem example310C1_def : example310C1 = modifiedSimplexCode2 (ZMod 3) example310U1 2 1 4 := rfl

/-- The `[28, 4, 18]_3` ternary `3`-Griesmer code `C₂` instantiated with `u = example310U2`,
`s = 2`, `t = 1`, and `k = 4`. -/
noncomputable def example310C2 :
    LinearCode (ZMod 3) (ModifiedSimplex2Idx (ZMod 3) example310U2 2 1 4) :=
  modifiedSimplexCode2 (ZMod 3) example310U2 2 1 4

/-- Defining equation for `example310C2`. -/
theorem example310C2_def : example310C2 = modifiedSimplexCode2 (ZMod 3) example310U2 2 1 4 := rfl

private lemma example310_params_aux (u : ℕ → ℕ) (hu0 : u 0 = 0) (hu1 : u 1 = 1)
    (hu : ∀ i ≤ 2, u i < u (i + 1)) (huk : u 3 = 4) (n d : ℕ)
    (hn : 1 * ((3 ^ 4 - 1) / (3 - 1)) - ∑ i ∈ Finset.Icc 2 2, (3 ^ u i - 1) / (3 - 1) + 1 = n)
    (hd : 1 * 3 ^ (4 - 1) - ∑ i ∈ Finset.Icc 2 2, 3 ^ (u i - 1) = d) :
    let C := modifiedSimplexCode2 (ZMod 3) u 2 1 4
    Fintype.card (ModifiedSimplex2Idx (ZMod 3) u 2 1 4) = n ∧
      Module.finrank (ZMod 3) C = 4 ∧
      (C : Set (ModifiedSimplex2Idx (ZMod 3) u 2 1 4 → ZMod 3)).hammingMinDist = d ∧
      IsRGriesmerCode C (u 2) ∧ IsAlmostGriesmerCode C ∧ IsDistanceOptimalCode C := by
  obtain ⟨hrG, hAG, hopt⟩ := isRGriesmerCode_modifiedSimplexCode2 (ZMod 3) (t := 1) le_rfl
    (by decide) hu0 hu1 hu huk
  exact ⟨by rw [card_modifiedSimplex2Idx (ZMod 3) (t := 1) le_rfl (by decide) hu1 hu huk,
        ZMod.card]; exact hn,
    finrank_modifiedSimplexCode2 (ZMod 3) (t := 1) le_rfl hu huk,
    by rw [hammingMinDist_modifiedSimplexCode2 (ZMod 3) (t := 1) le_rfl (by decide) hu0 hu1 hu huk,
        ZMod.card]; exact hd,
    hrG, hAG, hopt⟩

/-- Parameters and `r`-Griesmer, almost Griesmer, and distance optimality of `example310C1`
(`[37, 4, 24]_3`) and `example310C2` (`[28, 4, 18]_3`). -/
theorem example310_parameters_and_optimality :
    (Fintype.card (ModifiedSimplex2Idx (ZMod 3) example310U1 2 1 4) = 37 ∧
      Module.finrank (ZMod 3) example310C1 = 4 ∧
      (example310C1 :
        Set (ModifiedSimplex2Idx (ZMod 3) example310U1 2 1 4 → ZMod 3)).hammingMinDist = 24 ∧
      IsRGriesmerCode example310C1 2 ∧ IsAlmostGriesmerCode example310C1 ∧
      IsDistanceOptimalCode example310C1) ∧
    (Fintype.card (ModifiedSimplex2Idx (ZMod 3) example310U2 2 1 4) = 28 ∧
      Module.finrank (ZMod 3) example310C2 = 4 ∧
      (example310C2 :
        Set (ModifiedSimplex2Idx (ZMod 3) example310U2 2 1 4 → ZMod 3)).hammingMinDist = 18 ∧
      IsRGriesmerCode example310C2 3 ∧ IsAlmostGriesmerCode example310C2 ∧
      IsDistanceOptimalCode example310C2) := by
  rw [example310C1_def, example310C2_def]
  exact ⟨example310_params_aux example310U1 rfl rfl example310U1_strict rfl 37 24
      (by decide) (by decide),
    example310_params_aux example310U2 rfl rfl example310U2_strict rfl 28 18
      (by decide) (by decide)⟩

private lemma example310_table2_all (u : ℕ → ℕ) (hu0 : u 0 = 0) (hu1 : u 1 = 1)
    (hu : ∀ i ≤ 2, u i < u (i + 1)) (huk : u 3 = 4)
    (n : ℕ) (hn : Fintype.card (ModifiedSimplex2Idx (ZMod 3) u 2 1 4) = n)
    (S1 S2 S3 : Finset (ℕ × ℕ))
    (h1 : ((Finset.Icc 0 n).filter fun j ↦ modifiedSimplex2SSWD 3 2 1 4 1 j u ≠ 0).image
      (fun j ↦ (j, modifiedSimplex2SSWD 3 2 1 4 1 j u)) = S1)
    (h2 : ((Finset.Icc 0 n).filter fun j ↦ modifiedSimplex2SSWD 3 2 1 4 2 j u ≠ 0).image
      (fun j ↦ (j, modifiedSimplex2SSWD 3 2 1 4 2 j u)) = S2)
    (h3 : ((Finset.Icc 0 n).filter fun j ↦ modifiedSimplex2SSWD 3 2 1 4 3 j u ≠ 0).image
      (fun j ↦ (j, modifiedSimplex2SSWD 3 2 1 4 3 j u)) = S3) :
    let C := modifiedSimplexCode2 (ZMod 3) u 2 1 4
    ((∀ p ∈ S1, subcodeSupportWeightDist C 1 p.1 = p.2) ∧
      (∀ j, j ∉ S1.image Prod.fst → subcodeSupportWeightDist C 1 j = 0)) ∧
    ((∀ p ∈ S2, subcodeSupportWeightDist C 2 p.1 = p.2) ∧
      (∀ j, j ∉ S2.image Prod.fst → subcodeSupportWeightDist C 2 j = 0)) ∧
    ((∀ p ∈ S3, subcodeSupportWeightDist C 3 p.1 = p.2) ∧
      (∀ j, j ∉ S3.image Prod.fst → subcodeSupportWeightDist C 3 j = 0)) := by
  intro C
  have step : ∀ (r : ℕ), 1 ≤ r → r ≤ 4 → ∀ (S : Finset (ℕ × ℕ)),
      ((Finset.Icc 0 n).filter fun j ↦ modifiedSimplex2SSWD 3 2 1 4 r j u ≠ 0).image
        (fun j ↦ (j, modifiedSimplex2SSWD 3 2 1 4 r j u)) = S →
      (∀ p ∈ S, subcodeSupportWeightDist C r p.1 = p.2) ∧
        (∀ j, j ∉ S.image Prod.fst → subcodeSupportWeightDist C r j = 0) :=
    fun r hr1 hr4 S hd ↦ sswd_table_of_finset_eq
      (fun j ↦ by
        rw [subcodeSupportWeightDist_modifiedSimplexCode2 (ZMod 3) le_rfl (by decide) hu0 hu1
          hu huk hr1 hr4 j, ZMod.card])
      (fun j hj ↦ InformationTheory.subcodeSupportWeightDist_eq_zero_of_card_lt _ (hn ▸ hj)) S hd
  exact ⟨step 1 (by decide) (by decide) S1 h1, step 2 (by decide) (by decide) S2 h2,
    step 3 (by decide) (by decide) S3 h3⟩

/-- Complete `1`-, `2`-, and `3`-subcode support weight distributions of `example310C1`
(`[37, 4, 24]_3`), including vanishing outside the listed weights. -/
theorem example310_table2_C1 :
    let S1 : Finset (ℕ × ℕ) := {(24, 9), (25, 27), (27, 4)}
    let S2 : Finset (ℕ × ℕ) := {(33, 93), (34, 36), (36, 1)}
    let S3 : Finset (ℕ × ℕ) := {(36, 37), (37, 3)}
    ((∀ p ∈ S1, subcodeSupportWeightDist example310C1 1 p.1 = p.2) ∧
      (∀ j, j ∉ S1.image Prod.fst → subcodeSupportWeightDist example310C1 1 j = 0)) ∧
    ((∀ p ∈ S2, subcodeSupportWeightDist example310C1 2 p.1 = p.2) ∧
      (∀ j, j ∉ S2.image Prod.fst → subcodeSupportWeightDist example310C1 2 j = 0)) ∧
    ((∀ p ∈ S3, subcodeSupportWeightDist example310C1 3 p.1 = p.2) ∧
      (∀ j, j ∉ S3.image Prod.fst → subcodeSupportWeightDist example310C1 3 j = 0)) := by
  rw [example310C1_def]
  exact example310_table2_all example310U1 rfl rfl example310U1_strict rfl 37
    example310_parameters_and_optimality.1.1 _ _ _ (by decide) (by decide) (by decide)

/-- Complete `1`-, `2`-, and `3`-subcode support weight distributions of `example310C2`
(`[28, 4, 18]_3`), including vanishing outside the listed weights. -/
theorem example310_table2_C2 :
    let S1 : Finset (ℕ × ℕ) := {(18, 12), (19, 27), (27, 1)}
    let S2 : Finset (ℕ × ℕ) := {(24, 9), (25, 108), (27, 4), (28, 9)}
    let S3 : Finset (ℕ × ℕ) := {(27, 28), (28, 12)}
    ((∀ p ∈ S1, subcodeSupportWeightDist example310C2 1 p.1 = p.2) ∧
      (∀ j, j ∉ S1.image Prod.fst → subcodeSupportWeightDist example310C2 1 j = 0)) ∧
    ((∀ p ∈ S2, subcodeSupportWeightDist example310C2 2 p.1 = p.2) ∧
      (∀ j, j ∉ S2.image Prod.fst → subcodeSupportWeightDist example310C2 2 j = 0)) ∧
    ((∀ p ∈ S3, subcodeSupportWeightDist example310C2 3 p.1 = p.2) ∧
      (∀ j, j ∉ S3.image Prod.fst → subcodeSupportWeightDist example310C2 3 j = 0)) := by
  rw [example310C2_def]
  exact example310_table2_all example310U2 rfl rfl example310U2_strict rfl 28
    example310_parameters_and_optimality.2.1 _ _ _ (by decide) (by decide) (by decide)

end Corollary39AndExample310

end Papers.arxiv_2408_10005
