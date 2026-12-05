/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleena Philip, Deepika Baweja, "A
   generalised mid summability in Banach spaces", arXiv:2405.16846,
   https://arxiv.org/abs/2405.16846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import PaperLib.Analysis.SequenceSpace.Basic
public import PaperLib.Analysis.SequenceSpace.BKSpace
public import PaperLib.Analysis.SequenceSpace.KoetheDual
public import PaperLib.Analysis.SequenceSpace.VectorSequenceCore
public import PaperLib.Analysis.SequenceSpace.VectorSequence
public import Papers.arxiv_2405_16846.MidSeqSpace

/-!
# The Norm Iteration Property and Repaired Perfect-BK Criterion

Formalization of Definition 3.6, Theorem 3.7, and Remark 3.8 of Aleena Philip and Deepika Baweja,
*"A generalised mid summability in Banach spaces"* (`arXiv:2405.16846v1`).

## Main declarations

* **Norm iteration property**: `Papers.arxiv_2405_16846.HasNormIterationProp`,
  `Papers.arxiv_2405_16846.hasNormIterationProp_def`,
  `Papers.arxiv_2405_16846.hasNormIterationProp_iff`,
  `Papers.arxiv_2405_16846.normIteration_col_mem`.
* **Köthe bidual Fubini & isometric Fatou characterizations**:
  `Papers.arxiv_2405_16846.tsum_norm_mul_comm`,
  `Papers.arxiv_2405_16846.norm_eq_koetheDualNorm_bidual_of_isometricFatou`,
  `Papers.arxiv_2405_16846.isKoethePerfect_of_isometricFatou`.
* **Positive sequence-space instances**: `Papers.arxiv_2405_16846.hasNormIterationProp_lp`,
  `Papers.arxiv_2405_16846.hasNormIterationProp_c0`.
* **Counterexamples to Theorem 3.7**: `Papers.arxiv_2405_16846.L1PlusLInfty`,
  `Papers.arxiv_2405_16846.not_hasNormIterationProp_l1PlusLInfty`,
  `Papers.arxiv_2405_16846.LorentzSeq1`,
  `Papers.arxiv_2405_16846.LorentzSeq1.norm_unitVec`,
  `Papers.arxiv_2405_16846.LorentzSeq1.isAKSpace`,
  `Papers.arxiv_2405_16846.not_hasNormIterationProp_lorentzSeq1`.

## Source correspondence

* Section 3, Definition 3.6 & Theorem 3.7: `HasNormIterationProp`, `normIteration_col_mem`,
  `tsum_norm_mul_comm`, `norm_eq_koetheDualNorm_bidual_of_isometricFatou`,
  `isKoethePerfect_of_isometricFatou`, `hasNormIterationProp_lp`,
  `not_hasNormIterationProp_l1PlusLInfty`, `not_hasNormIterationProp_lorentzSeq1`.
* Section 3, Remark 3.8: `hasNormIterationProp_c0`.

## Formalization Notes

* In Section 3 (`Theorem 3.7`), the paper asserts that every perfect BK-space norm has the norm
  iteration property. The proof has two gaps: (1) equivalence between `‖·‖_λ` and the Köthe
  bidual norm `‖·‖_{λ^{××}}` does not imply equality (`not_hasNormIterationProp_l1PlusLInfty`
  exhibits `ℓ_1` equipped with `‖x‖_∞ + ‖x‖_1`, where a `2 × 2` matrix gives `12 ≠ 11`); and
  (2) commuting `sup` past `∑` in the Köthe bidual pairing fails even when `‖x‖_λ = ‖x‖_{λ^{××}}`
  isometrically (`not_hasNormIterationProp_lorentzSeq1` exhibits the Lorentz space `d(w, 1)` with
  `w_j = 1 / (j + 1)`, which is a normal, symmetric, K-symmetric, perfect AK-BK space with the
  isometric Fatou property, `‖e_n‖ = 1`, and `‖x‖ = ‖ι x‖_{λ^{××}}`, yet fails the norm iteration
  property on a `2 × 2` matrix with `6 ≠ 11 / 2`).
-/

public section

open Filter Function SequenceSpace Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2405_16846

/-! ### Section 1: Norm Iteration Property & Valid Core -/

section NormIterationProperty

/-- A sequence space `(E, ι)` has the **norm iteration property** if for every
`α : StrongSeqSpace ι E`, every column sequence `(ι (α.toSeq n) j)` lies in `Set.range ι`,
and the transposed sequence `αᵀ` lies in `StrongSeqSpace ι E` with `‖αᵀ‖ = ‖α‖`. -/
def HasNormIterationProp {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ι : E →ₗ[𝕜] (ℕ → 𝕜)) : Prop :=
  ∀ α : StrongSeqSpace ι E,
    (∀ j : ℕ, (fun n ↦ ι (α.toSeq n) j) ∈ Set.range ι) ∧
      ∃ αT : StrongSeqSpace ι E,
        (∀ j n : ℕ, ι (αT.toSeq j) n = ι (α.toSeq n) j) ∧
          ‖αT.normElem‖ = ‖α.normElem‖

theorem hasNormIterationProp_def {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (ι : E →ₗ[𝕜] (ℕ → 𝕜)) :
    HasNormIterationProp ι ↔
      ∀ α : StrongSeqSpace ι E,
        (∀ j : ℕ, (fun n ↦ ι (α.toSeq n) j) ∈ Set.range ι) ∧
          ∃ αT : StrongSeqSpace ι E,
            (∀ j n : ℕ, ι (αT.toSeq j) n = ι (α.toSeq n) j) ∧
              ‖αT.normElem‖ = ‖α.normElem‖ := (Iff.rfl)

theorem hasNormIterationProp_iff {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (ι : E →ₗ[𝕜] (ℕ → 𝕜)) [Fact (IsBKSpace ι)]
    [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)] :
    HasNormIterationProp ι ↔
      ∀ α : StrongSeqSpace ι E,
        (∀ j : ℕ, (fun n ↦ ι (α.toSeq n) j) ∈ Set.range ι) ∧
          ∃ αT : StrongSeqSpace ι E,
            (∀ j n : ℕ, ι (αT.toSeq j) n = ι (α.toSeq n) j) ∧ ‖αT‖ = ‖α‖ := (Iff.rfl)

/-- In a sequence space `(E, ι)` with normal monotone norm and finite span, every column
sequence `fun n ↦ ι (α.toSeq n) j` of `α : StrongSeqSpace ι E` lies in `Set.range ι`. -/
theorem normIteration_col_mem {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] [Fact (HasFinSpanSeq ι)]
    (α : StrongSeqSpace ι E) (j : ℕ) :
    (fun n ↦ ι (α.toSeq n) j) ∈ Set.range ι := by
  have hSpan : HasFinSpanSeq ι := Fact.out
  have hpos : 0 < ‖hSpan.unitVec j‖ := hSpan.norm_unitVec_pos j
  refine (Fact.out : IsNormalSeqSpace ι).mem_of_norm_le
    ⟨((‖hSpan.unitVec j‖⁻¹ : ℝ) : 𝕜) • α.normElem, rfl⟩ fun n ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, StrongSeqSpace.ι_normElem]; dsimp only
  rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_nonneg (inv_nonneg.2 hpos.le), abs_of_nonneg (norm_nonneg _), inv_mul_eq_div,
    le_div_iff₀ hpos]
  exact (Fact.out : IsMonotoneSeqNorm ι).coord_mul_norm_unit_le
    (hSpan.apply_unitVec j) (α.toSeq n)

private theorem nonneg_tsum_comm_of_row {f : ℕ → ℕ → ℝ} (hf0 : ∀ n j, 0 ≤ f n j)
    (hrow : ∀ n, Summable (f n)) (hsum : Summable fun n ↦ ∑' j, f n j) :
    (∀ j, Summable fun n ↦ f n j) ∧ Summable (fun j ↦ ∑' n, f n j) ∧
      (∑' n, ∑' j, f n j) = ∑' j, ∑' n, f n j := by
  have hcol (j : ℕ) : Summable fun n ↦ f n j :=
    summable_of_sum_range_le (fun n ↦ hf0 n j) fun N ↦
      (Finset.sum_le_sum fun n _ ↦ (hrow n).le_tsum j (fun k _ ↦ hf0 n k)).trans
        (hsum.sum_le_tsum (Finset.range N) fun n _ ↦ tsum_nonneg (hf0 n))
  have hle (g : ℕ → ℕ → ℝ) (hg0 : ∀ a b, 0 ≤ g a b) (hgr : ∀ a, Summable (g a))
      (hgs : Summable fun a ↦ ∑' b, g a b) (hgc : ∀ b, Summable fun a ↦ g a b) :
      Summable (fun b ↦ ∑' a, g a b) ∧ (∑' b, ∑' a, g a b) ≤ ∑' a, ∑' b, g a b := by
    have hbound (B : ℕ) : ∑ b ∈ Finset.range B, ∑' a, g a b ≤ ∑' a, ∑' b, g a b := by
      rw [← Summable.tsum_finsetSum fun b _ ↦ hgc b]
      exact (summable_sum fun b _ ↦ hgc b).tsum_le_tsum
        (fun a ↦ (hgr a).sum_le_tsum (Finset.range B) fun b _ ↦ hg0 a b) hgs
    have hsb : Summable fun b ↦ ∑' a, g a b :=
      summable_of_sum_range_le (fun b ↦ tsum_nonneg fun a ↦ hg0 a b) hbound
    exact ⟨hsb, hsb.tsum_le_of_sum_range_le hbound⟩
  obtain ⟨hcol_sum, hle1⟩ := hle f hf0 hrow hsum hcol
  obtain ⟨_, hle2⟩ := hle (fun j n ↦ f n j) (fun j n ↦ hf0 n j) hcol hcol_sum hrow
  exact ⟨hcol, hcol_sum, le_antisymm hle2 hle1⟩

/-- Double Köthe-bidual pairing Fubini identity and bound for `α : StrongSeqSpace ι E` and
`β γ : KoetheDualSpace ι` on any Banach BK-space with normal monotone norm. -/
theorem tsum_norm_mul_comm {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsBKSpace ι)] [Fact (IsNormalSeqSpace ι)]
    [Fact (IsMonotoneSeqNorm ι)] (α : StrongSeqSpace ι E) (β γ : KoetheDualSpace ι) :
    (∀ j, Summable fun n ↦ ‖ι (α.toSeq n) j‖ * ‖β.toSeq j‖ * ‖γ.toSeq n‖) ∧
      (∑' n, ∑' j, ‖ι (α.toSeq n) j‖ * ‖β.toSeq j‖ * ‖γ.toSeq n‖) =
        (∑' j, ∑' n, ‖ι (α.toSeq n) j‖ * ‖β.toSeq j‖ * ‖γ.toSeq n‖) ∧
      (∑' n, ∑' j, ‖ι (α.toSeq n) j‖ * ‖β.toSeq j‖ * ‖γ.toSeq n‖) ≤ ‖α‖ * ‖β‖ * ‖γ‖ := by
  have hBK : IsBKSpace ι := Fact.out
  let f : ℕ → ℕ → ℝ := fun n j ↦ ‖ι (α.toSeq n) j‖ * ‖β.toSeq j‖ * ‖γ.toSeq n‖
  have hf0 (n j : ℕ) : 0 ≤ f n j := by positivity
  have hrow (n : ℕ) : Summable (f n) :=
    (mem_koetheDual_iff.1 β.mem_koetheDual (ι (α.toSeq n)) ⟨α.toSeq n, rfl⟩).mul_right
      ‖γ.toSeq n‖
  have hrow_le (n : ℕ) : ∑' j, f n j ≤ (‖ι α.normElem n‖ * ‖γ.toSeq n‖) * ‖β‖ := by
    rw [tsum_mul_right, StrongSeqSpace.ι_normElem]; dsimp only
    rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    have h1 := sum_norm_mul_le_norm_mul_koetheDualNorm hBK β.mem_koetheDual (α.toSeq n)
    rw [← KoetheDualSpace.norm_def β] at h1
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by ring)
  have hdom : Summable fun n ↦ (‖ι α.normElem n‖ * ‖γ.toSeq n‖) * ‖β‖ :=
    (mem_koetheDual_iff.1 γ.mem_koetheDual (ι α.normElem) ⟨α.normElem, rfl⟩).mul_right ‖β‖
  have hsum : Summable fun n ↦ ∑' j, f n j :=
    hdom.of_nonneg_of_le (fun n ↦ tsum_nonneg (hf0 n)) hrow_le
  obtain ⟨hcol, _, hcomm⟩ := nonneg_tsum_comm_of_row hf0 hrow hsum
  refine ⟨hcol, hcomm, ?_⟩
  calc ∑' n, ∑' j, f n j
      ≤ ∑' n, (‖ι α.normElem n‖ * ‖γ.toSeq n‖) * ‖β‖ := hsum.tsum_le_tsum hrow_le hdom
    _ = (∑' n, ‖ι α.normElem n‖ * ‖γ.toSeq n‖) * ‖β‖ := tsum_mul_right
    _ ≤ (‖α.normElem‖ * ‖γ‖) * ‖β‖ := by
          have h2 := sum_norm_mul_le_norm_mul_koetheDualNorm hBK γ.mem_koetheDual α.normElem
          rw [← KoetheDualSpace.norm_def γ] at h2
          have hβ0 : 0 ≤ ‖β‖ := KoetheDualSpace.norm_def β ▸ koetheDualNorm_nonneg _ _
          exact mul_le_mul_of_nonneg_right h2 hβ0
    _ = ‖α‖ * ‖β‖ * ‖γ‖ := by rw [StrongSeqSpace.norm_def]; ring

private theorem unitSeq_ne' {𝕜 : Type*} [Semiring 𝕜] {n k : ℕ} (h : k ≠ n) :
    (unitSeq n : ℕ → 𝕜) k = 0 := unitSeq_ne h

private theorem sum_range_norm_mul_unitVec_le' {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)}
    (hSpan : HasFinSpanSeq ι) (hMono : IsMonotoneSeqNorm ι)
    (f : StrongDual 𝕜 E) (z : E) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖ι z n‖ * ‖f (hSpan.unitVec n)‖ ≤ ‖f‖ * ‖z‖ := by
  classical
  let θ : ℕ → 𝕜 := fun n ↦
    if f (hSpan.unitVec n) = 0 then 0 else (‖f (hSpan.unitVec n)‖ : 𝕜) / f (hSpan.unitVec n)
  have hθ_mul (n : ℕ) : θ n * f (hSpan.unitVec n) = (‖f (hSpan.unitVec n)‖ : 𝕜) := by
    by_cases hn : f (hSpan.unitVec n) = 0
    · simp [θ, hn]
    · simp only [θ, hn, ↓reduceIte]; exact div_mul_cancel₀ _ hn
  have hθ_norm (n : ℕ) : ‖θ n‖ ≤ 1 := by
    by_cases hn : f (hSpan.unitVec n) = 0
    · simp [θ, hn]
    · simp only [θ, hn, ↓reduceIte, norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      exact (div_self (norm_ne_zero_iff.2 hn)).le
  let s : E := ∑ n ∈ Finset.range N, ((‖ι z n‖ : 𝕜) * θ n) • hSpan.unitVec n
  have hfs : ‖f s‖ = ∑ n ∈ Finset.range N, ‖ι z n‖ * ‖f (hSpan.unitVec n)‖ := by
    have heq : f s = ((∑ n ∈ Finset.range N, ‖ι z n‖ * ‖f (hSpan.unitVec n)‖ : ℝ) : 𝕜) := by
      simp only [s, map_sum, map_smul, smul_eq_mul, mul_assoc, hθ_mul, RCLike.ofReal_mul]
    rw [heq, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hs_le : ‖s‖ ≤ ‖z‖ := by
    refine hMono.norm_le_of_forall_le fun k ↦ ?_
    simp only [s, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hSpan.apply_unitVec,
      smul_eq_mul]
    by_cases hk : k < N
    · rw [Finset.sum_eq_single k]
      · simp [norm_mul, mul_le_of_le_one_right (norm_nonneg _) (hθ_norm k)]
      · intro n _ hnk; rw [unitSeq_ne' hnk.symm, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_range.2 hk)).elim
    · rw [Finset.sum_eq_zero]; · simp
      · intro n hn; have := Finset.mem_range.1 hn; rw [unitSeq_ne' (by omega), mul_zero]
  rw [← hfs]; exact (f.le_opNorm s).trans (mul_le_mul_of_nonneg_left hs_le (norm_nonneg f))

private theorem exists_koetheDual_closedBall_le_sum {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsBKSpace ι)] [Fact (HasFinSpanSeq ι)]
    [Fact (IsMonotoneSeqNorm ι)] (α : ℕ → 𝕜) (N : ℕ) :
    ∃ b ∈ Metric.closedBall (0 : KoetheDualSpace ι) 1,
      ‖∑ k ∈ Finset.range N, α k • (Fact.out : HasFinSpanSeq ι).unitVec k‖ ≤
        ∑' k, ‖koetheDualToSeqLM ι b k‖ * ‖α k‖ := by
  have hSpan : HasFinSpanSeq ι := Fact.out; have hMono : IsMonotoneSeqNorm ι := Fact.out
  let s : E := ∑ k ∈ Finset.range N, α k • hSpan.unitVec k
  rcases eq_or_ne s 0 with hs0 | hs
  · refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
    change ‖s‖ ≤ _; rw [hs0, norm_zero]
    exact tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · obtain ⟨f, hf_norm, hf_s⟩ := exists_dual_vector 𝕜 s (norm_ne_zero_iff.2 hs)
    let β : ℕ → 𝕜 := fun k ↦ if k < N then f (hSpan.unitVec k) else 0
    have hβ_mem : β ∈ koetheDual (Set.range ι) :=
      mem_koetheDual_iff.2 fun _ _ ↦ summable_of_ne_finset_zero (s := Finset.range N)
        fun k hk ↦ by rw [Finset.mem_range] at hk; simp [β, hk]
    let b : KoetheDualSpace ι := ⟨β, hβ_mem⟩
    have hb_norm : ‖b‖ ≤ 1 := by
      rw [KoetheDualSpace.norm_def]
      refine koetheDualNorm_le_of_forall fun z hz ↦ ?_
      have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have htsum : (∑' k, ‖ι z k‖ * ‖β k‖) =
          ∑ k ∈ Finset.range N, ‖ι z k‖ * ‖f (hSpan.unitVec k)‖ := by
        rw [tsum_eq_sum (s := Finset.range N)]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk; simp [β, hk]
        · intro k hk; rw [Finset.mem_range] at hk; simp [β, hk]
      rw [htsum]
      exact (sum_range_norm_mul_unitVec_le' hSpan hMono f z N).trans
        (by rw [hf_norm, one_mul]; exact hz1)
    refine ⟨b, by simpa [Metric.mem_closedBall, dist_zero_right] using hb_norm, ?_⟩
    have htsum : (∑' k, ‖koetheDualToSeqLM ι b k‖ * ‖α k‖) =
        ∑ k ∈ Finset.range N, ‖f (hSpan.unitVec k)‖ * ‖α k‖ := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk; simp [b, β, hk]
      · intro k hk; rw [Finset.mem_range] at hk; simp [b, β, hk]
    rw [htsum]; change ‖s‖ ≤ _
    have hnorm_s : ‖s‖ = ‖f s‖ := by rw [hf_s, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg s)]
    rw [hnorm_s]; simp only [s, map_sum, map_smul, smul_eq_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_); rw [norm_mul, mul_comm]

/-- Under the isometric Fatou property and monotone sequence norm, the norm of every `x : E`
coincides isometrically with its Köthe bidual norm `koetheDualNorm (koetheDualToSeqLM ι) (ι x)`. -/
theorem norm_eq_koetheDualNorm_bidual_of_isometricFatou {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsBKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    [Fact (HasFinSpanSeq ι)] (hIso : HasIsometricFatouSeqProperty ι) (x : E) :
    ‖x‖ = koetheDualNorm (koetheDualToSeqLM ι) (ι x) := by
  have hSpan : HasFinSpanSeq ι := Fact.out
  refine le_antisymm ?_ (koetheDualNorm_koetheDualToSeqLM_le x)
  refine le_of_tendsto (hIso.tendsto_norm_section hSpan x) (Eventually.of_forall fun N ↦ ?_)
  obtain ⟨b, hb, hle⟩ := exists_koetheDual_closedBall_le_sum (ι := ι) (ι x) N
  rw [koetheDualNorm_def]
  refine hle.trans (le_csSup (bddAbove_koetheDualNorm isBKSpace_koetheDualSpace ?_) ⟨b, hb, rfl⟩)
  rw [range_koetheDualToSeqLM]
  exact subset_koetheDual_koetheDual (Set.range ι) ⟨x, rfl⟩

/-- Any Banach BK-space with monotone norm and the isometric Fatou property is Köthe perfect. -/
theorem isKoethePerfect_of_isometricFatou {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsBKSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hIso : HasIsometricFatouSeqProperty ι) :
    IsKoethePerfect ι := by
  have hSpan : HasFinSpanSeq ι := hIso.hasFinSpanSeq
  have : Fact (HasFinSpanSeq ι) := ⟨hSpan⟩
  rw [isKoethePerfect_iff_subset]; intro α hα
  have hα' : α ∈ koetheDual (Set.range (koetheDualToSeqLM ι)) := by
    rwa [range_koetheDualToSeqLM]
  obtain ⟨M, hM⟩ := bddAbove_koetheDualNorm isBKSpace_koetheDualSpace hα'
  refine hIso.mem_range_of_bddAbove hSpan ⟨M, ?_⟩
  rintro _ ⟨N, rfl⟩
  obtain ⟨b, hb, hle⟩ := exists_koetheDual_closedBall_le_sum (ι := ι) α N
  exact hle.trans (hM ⟨b, hb, rfl⟩)

private theorem norm_strongSeq_le_iff_sup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {ι : E →ₗ[𝕜] (ℕ → 𝕜)} [Fact (IsBKSpace ι)]
    [Fact (IsNormalSeqSpace ι)] [Fact (IsMonotoneSeqNorm ι)]
    (hSup : ∀ (z : E) (M : ℝ), 0 ≤ M → (‖z‖ ≤ M ↔ ∀ k, ‖ι z k‖ ≤ M))
    (α : StrongSeqSpace ι E) {M : ℝ} (hM : 0 ≤ M) :
    ‖α‖ ≤ M ↔ ∀ n j : ℕ, ‖ι (α.toSeq n) j‖ ≤ M := by
  rw [StrongSeqSpace.norm_def, hSup α.normElem M hM]
  refine ⟨fun h n j ↦ (hSup (α.toSeq n) M hM).1 ?_ j, fun h n ↦ ?_⟩
  · have hn := h n
    rwa [StrongSeqSpace.ι_normElem, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hn
  · rw [StrongSeqSpace.ι_normElem]; dsimp only
    rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    exact (hSup (α.toSeq n) M hM).2 (h n)

/-- Every `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`) has the norm iteration property. -/
theorem hasNormIterationProp_lp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    HasNormIterationProp (lpToSeqLM 𝕜 p) := by
  intro α
  rcases eq_or_ne p ∞ with rfl | hp
  · have hSup : ∀ (z : lp (fun _ : ℕ ↦ 𝕜) ∞) (M : ℝ), 0 ≤ M →
        (‖z‖ ≤ M ↔ ∀ k, ‖lpToSeqLM 𝕜 ∞ z k‖ ≤ M) := fun z M hM ↦ by
      simp only [lpToSeqLM_apply]
      exact ⟨fun h k ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero z k).trans h,
        lp.norm_le_of_forall_le hM⟩
    have hcol_bound (j n : ℕ) : ‖(α.toSeq n) j‖ ≤ ‖α‖ := by
      simpa [lpToSeqLM_apply] using (norm_strongSeq_le_iff_sup hSup α (norm_nonneg α)).1 le_rfl n j
    let col : ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ := fun j ↦ ⟨fun n ↦ (α.toSeq n) j,
      memℓp_infty ⟨‖α‖, by rintro _ ⟨n, rfl⟩; exact hcol_bound j n⟩⟩
    have hcol_norm (j : ℕ) : ‖col j‖ ≤ ‖α‖ :=
      lp.norm_le_of_forall_le (norm_nonneg α) fun n ↦ hcol_bound j n
    refine ⟨fun j ↦ ⟨col j, funext fun n ↦ by simp [lpToSeqLM_apply, col]⟩, ?_⟩
    let αT : StrongSeqSpace (lpToSeqLM 𝕜 ∞) (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
      ⟨col, ⟨⟨fun j ↦ (‖col j‖ : 𝕜), memℓp_infty ⟨‖α‖, by
        rintro _ ⟨j, rfl⟩; simp [hcol_norm j]⟩⟩,
        funext fun j ↦ by simp [lpToSeqLM_apply, col]⟩⟩
    refine ⟨αT, fun j n ↦ by simp [αT, col, lpToSeqLM_apply], ?_⟩
    rw [← StrongSeqSpace.norm_def αT, ← StrongSeqSpace.norm_def α]
    have h_iff (M : ℝ) (hM : 0 ≤ M) : ‖αT‖ ≤ M ↔ ‖α‖ ≤ M := by
      rw [norm_strongSeq_le_iff_sup hSup αT hM, norm_strongSeq_le_iff_sup hSup α hM]
      simp only [lpToSeqLM_apply]
      exact ⟨fun h n j ↦ by simpa [αT, col] using h j n,
        fun h j n ↦ by simpa [αT, col] using h n j⟩
    exact le_antisymm ((h_iff ‖α‖ (norm_nonneg _)).2 le_rfl)
      ((h_iff ‖αT‖ (norm_nonneg _)).1 le_rfl)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    let q : ℝ := p.toReal
    let f : ℕ → ℕ → ℝ := fun n j ↦ ‖(α.toSeq n) j‖ ^ q
    have hf0 (n j : ℕ) : 0 ≤ f n j := by positivity
    have hrow (n : ℕ) : Summable (f n) := (lp.memℓp (α.toSeq n)).summable hp_pos
    have hrow_eq (n : ℕ) : ∑' j, f n j = ‖α.toSeq n‖ ^ q :=
      (lp.norm_rpow_eq_tsum hp_pos (α.toSeq n)).symm
    have hnorm_sum : Summable fun n ↦ ‖α.toSeq n‖ ^ q := by
      refine ((lp.memℓp α.normElem).summable hp_pos).congr fun n ↦ ?_
      have hn : lpToSeqLM 𝕜 p α.normElem n = (‖α.toSeq n‖ : 𝕜) :=
        congrFun (StrongSeqSpace.ι_normElem α) n
      simp only [lpToSeqLM_apply] at hn
      rw [hn, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    have hsum : Summable fun n ↦ ∑' j, f n j := hnorm_sum.congr fun n ↦ (hrow_eq n).symm
    obtain ⟨hcol, hcol_sum, hcomm⟩ := nonneg_tsum_comm_of_row hf0 hrow hsum
    let col : ℕ → lp (fun _ : ℕ ↦ 𝕜) p := fun j ↦ ⟨fun n ↦ (α.toSeq n) j, memℓp_gen (hcol j)⟩
    refine ⟨fun j ↦ ⟨col j, funext fun n ↦ by simp [lpToSeqLM_apply, col]⟩, ?_⟩
    have hcol_norm_rpow (j : ℕ) : ‖col j‖ ^ q = ∑' n, f n j := by
      rw [lp.norm_rpow_eq_tsum hp_pos (col j)]
    have hcol_norm_mem : Memℓp (fun j ↦ (‖col j‖ : 𝕜)) p := memℓp_gen <| by
      refine hcol_sum.congr fun j ↦ ?_
      simp only [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), ← hcol_norm_rpow j, q]
    let αT : StrongSeqSpace (lpToSeqLM 𝕜 p) (lp (fun _ : ℕ ↦ 𝕜) p) :=
      ⟨col, ⟨⟨fun j ↦ (‖col j‖ : 𝕜), hcol_norm_mem⟩,
        funext fun j ↦ by simp [lpToSeqLM_apply, col]⟩⟩
    refine ⟨αT, fun j n ↦ by simp [αT, col, lpToSeqLM_apply], ?_⟩
    have h1 : ‖αT.normElem‖ ^ q = ∑' j, ∑' n, f n j := by
      have hnorm_eq := (lp.norm_rpow_eq_tsum hp_pos αT.normElem).symm
      refine hnorm_eq.symm.trans (tsum_congr fun j ↦ ?_)
      have hj : lpToSeqLM 𝕜 p αT.normElem j = (‖col j‖ : 𝕜) :=
        congrFun (StrongSeqSpace.ι_normElem αT) j
      simp only [lpToSeqLM_apply] at hj
      change ‖αT.normElem j‖ ^ q = ∑' n, f n j
      rw [hj, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), hcol_norm_rpow j]
    have h2 : ‖α.normElem‖ ^ q = ∑' n, ∑' j, f n j := by
      have hnorm_eq := (lp.norm_rpow_eq_tsum hp_pos α.normElem).symm
      refine hnorm_eq.symm.trans (tsum_congr fun n ↦ ?_)
      have hn : lpToSeqLM 𝕜 p α.normElem n = (‖α.toSeq n‖ : 𝕜) :=
        congrFun (StrongSeqSpace.ι_normElem α) n
      simp only [lpToSeqLM_apply] at hn
      change ‖α.normElem n‖ ^ q = ∑' j, f n j
      rw [hn, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), (hrow_eq n).symm]
    exact Real.rpow_left_injOn hp_pos.ne' (norm_nonneg _) (norm_nonneg _)
      (h1.trans (hcomm.symm.trans h2.symm))

/-- `C₀(ℕ, 𝕜)` has the norm iteration property. -/
theorem hasNormIterationProp_c0 (𝕜 : Type*) [RCLike 𝕜] :
    HasNormIterationProp (c0ToSeqLM 𝕜) := by
  intro α
  have hSup : ∀ (z : C₀(ℕ, 𝕜)) (M : ℝ), 0 ≤ M →
      (‖z‖ ≤ M ↔ ∀ k, ‖c0ToSeqLM 𝕜 z k‖ ≤ M) := fun z M hM ↦ by
    simp only [c0ToSeqLM_apply]
    exact ⟨fun h k ↦ (ZeroAtInftyContinuousMap.norm_coe_le_norm z k).trans h,
      (ZeroAtInftyContinuousMap.norm_le hM).2⟩
  have hlim_row : Tendsto (fun n ↦ ‖α.toSeq n‖) atTop (𝓝 0) := by
    have h0 := α.normElem.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero] at h0
    refine h0.congr fun n ↦ ?_
    have hn : c0ToSeqLM 𝕜 α.normElem n = (‖α.toSeq n‖ : 𝕜) :=
      congrFun (StrongSeqSpace.ι_normElem α) n
    simp only [c0ToSeqLM_apply] at hn
    rw [hn, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  have hcol_tendsto (j : ℕ) : Tendsto (fun n ↦ (α.toSeq n) j) cofinite (𝓝 (0 : 𝕜)) := by
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ZeroAtInftyContinuousMap.norm_coe_le_norm (α.toSeq n) j) hlim_row
  let col : ℕ → C₀(ℕ, 𝕜) := fun j ↦ ZeroAtInftyContinuousMap.mkOfDiscrete
    (fun n ↦ (α.toSeq n) j) (hcol_tendsto j)
  have hcol_at (j n : ℕ) : col j n = (α.toSeq n) j := by
    simp [col, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  refine ⟨fun j ↦ ⟨col j, funext fun n ↦ by simp [c0ToSeqLM_apply, hcol_at]⟩, ?_⟩
  have hcol_norm_tendsto : Tendsto (fun j ↦ (‖col j‖ : 𝕜)) cofinite (𝓝 (0 : 𝕜)) := by
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim_row (ε / 2) (half_pos hε)
    have hJ : ∀ n : ℕ, ∃ J : ℕ, ∀ j ≥ J, ‖(α.toSeq n) j‖ < ε / 2 := fun n ↦ by
      have hn0 := (α.toSeq n).tendsto_cofinite
      rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop] at hn0
      obtain ⟨J, hJ⟩ := hn0 (ε / 2) (half_pos hε)
      exact ⟨J, fun j hj ↦ by simpa only [Real.dist_eq, sub_zero, abs_norm] using hJ j hj⟩
    choose J hJ_spec using hJ
    refine ⟨(Finset.range N).sup J, fun j hj ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, RCLike.norm_ofReal, abs_abs, abs_of_nonneg (norm_nonneg _)]
    have hle_half : ‖col j‖ ≤ ε / 2 := by
      refine (ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).2 fun n ↦ ?_
      rw [hcol_at j n]
      by_cases hn : n < N
      · exact (hJ_spec n j ((Finset.le_sup (f := J) (Finset.mem_range.2 hn)).trans hj)).le
      · rw [not_lt] at hn
        exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (α.toSeq n) j).trans
          (by simpa only [Real.dist_eq, sub_zero, abs_norm] using (hN n hn).le)
    exact hle_half.trans_lt (half_lt_self hε)
  let normEl : C₀(ℕ, 𝕜) :=
    ZeroAtInftyContinuousMap.mkOfDiscrete (fun j ↦ (‖col j‖ : 𝕜)) hcol_norm_tendsto
  let αT : StrongSeqSpace (c0ToSeqLM 𝕜) C₀(ℕ, 𝕜) :=
    ⟨col, ⟨normEl, funext fun j ↦ by simp [c0ToSeqLM_apply, normEl]⟩⟩
  refine ⟨αT, fun j n ↦ by simp [αT, c0ToSeqLM_apply, hcol_at], ?_⟩
  rw [← StrongSeqSpace.norm_def αT, ← StrongSeqSpace.norm_def α]
  have h_iff (M : ℝ) (hM : 0 ≤ M) : ‖αT‖ ≤ M ↔ ‖α‖ ≤ M := by
    rw [norm_strongSeq_le_iff_sup hSup αT hM, norm_strongSeq_le_iff_sup hSup α hM]
    simp only [c0ToSeqLM_apply]
    exact ⟨fun h n j ↦ by simpa [αT, hcol_at] using h j n,
      fun h j n ↦ by simpa [αT, hcol_at] using h n j⟩
  exact le_antisymm ((h_iff ‖α‖ (norm_nonneg _)).2 le_rfl)
    ((h_iff ‖αT‖ (norm_nonneg _)).1 le_rfl)

end NormIterationProperty

/-! ### Section 2: Counterexamples to Theorem 3.7 -/

section Counterexamples

/-! #### Counterexample 1: `ℓ₁` equipped with `‖x‖_∞ + ‖x‖₁` -/

/-- The sequence space `ℓ₁` equipped with the equivalent norm `‖x‖ = ‖x‖_∞ + ‖x‖₁`. -/
structure L1PlusLInfty where
  /-- The underlying `ℓ₁` sequence. -/
  toLp : lp (fun _ : ℕ ↦ ℝ) 1

namespace L1PlusLInfty

@[ext] theorem ext {x y : L1PlusLInfty} (h : x.toLp = y.toLp) : x = y := by
  cases x; cases y; subst h; rfl

/-- View `x : L1PlusLInfty` as an element of `ℓ_∞`. -/
noncomputable def toLpInfty (x : L1PlusLInfty) : lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨x.toLp, memℓp_infty ⟨‖x.toLp‖, fun _ ⟨n, h⟩ ↦ h ▸ lp.norm_apply_le_norm one_ne_zero x.toLp n⟩⟩

private theorem toLpInfty_add (x y : L1PlusLInfty) :
    toLpInfty ⟨x.toLp + y.toLp⟩ = toLpInfty x + toLpInfty y := by ext n; rfl
private theorem toLpInfty_neg (x : L1PlusLInfty) :
    toLpInfty ⟨-x.toLp⟩ = -toLpInfty x := by ext n; rfl
private theorem toLpInfty_smul (c : ℝ) (x : L1PlusLInfty) :
    toLpInfty ⟨c • x.toLp⟩ = c • toLpInfty x := by ext n; rfl
private theorem norm_toLpInfty_le_toLp (x : L1PlusLInfty) : ‖toLpInfty x‖ ≤ ‖x.toLp‖ :=
  lp.norm_le_of_forall_le (norm_nonneg _) fun n ↦ lp.norm_apply_le_norm one_ne_zero x.toLp n

noncomputable instance instAddCommGroup : AddCommGroup L1PlusLInfty where
  zero := ⟨0⟩
  add x y := ⟨x.toLp + y.toLp⟩
  neg x := ⟨-x.toLp⟩
  sub x y := ⟨x.toLp - y.toLp⟩
  nsmul n x := ⟨n • x.toLp⟩
  zsmul n x := ⟨n • x.toLp⟩
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ n x := ext (succ_nsmul x.toLp n)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (by
    change (((n + 1 : ℕ) : ℤ) • x.toLp) = (n : ℤ) • x.toLp + x.toLp
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (by
    change (Int.negSucc n • x.toLp) = -((n.succ : ℤ) • x.toLp)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

noncomputable instance instModule : Module ℝ L1PlusLInfty where
  smul c x := ⟨c • x.toLp⟩
  one_smul _ := ext (one_smul _ _); mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _); smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _); zero_smul x := ext (zero_smul ℝ x.toLp)

@[simp] theorem toLp_zero : (0 : L1PlusLInfty).toLp = 0 := (rfl)
@[simp] theorem toLp_add (x y : L1PlusLInfty) : (x + y).toLp = x.toLp + y.toLp := (rfl)
@[simp] theorem toLp_neg (x : L1PlusLInfty) : (-x).toLp = -x.toLp := (rfl)
@[simp] theorem toLp_sub (x y : L1PlusLInfty) : (x - y).toLp = x.toLp - y.toLp := (rfl)
@[simp] theorem toLp_smul (c : ℝ) (x : L1PlusLInfty) : (c • x).toLp = c • x.toLp := (rfl)

/-- The equivalent norm `‖x‖ = ‖x‖_∞ + ‖x‖₁` as an `AddGroupNorm` on `L1PlusLInfty`. -/
noncomputable def addGroupNorm : AddGroupNorm L1PlusLInfty where
  toFun x := ‖toLpInfty x‖ + ‖x.toLp‖
  map_zero' := by
    have h1 : toLpInfty (0 : L1PlusLInfty) = 0 := by ext n; simp [toLpInfty]
    rw [h1, toLp_zero, norm_zero, norm_zero, add_zero]
  add_le' x y := by
    have h1 : toLpInfty (x + y) = toLpInfty x + toLpInfty y := toLpInfty_add x y
    rw [toLp_add, h1]
    exact (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_eq (by ring)
  neg' x := by
    have h1 : toLpInfty (-x) = -toLpInfty x := toLpInfty_neg x
    rw [toLp_neg, h1, norm_neg, norm_neg]
  eq_zero_of_map_eq_zero' x h := by
    have h1 : ‖x.toLp‖ = 0 :=
      le_antisymm ((le_add_of_nonneg_left (norm_nonneg _)).trans_eq h) (norm_nonneg _)
    exact ext (norm_eq_zero.1 h1)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup L1PlusLInfty :=
  addGroupNorm.toNormedAddCommGroup

noncomputable instance instNormedSpace : NormedSpace ℝ L1PlusLInfty where
  norm_smul_le c x := by
    change ‖toLpInfty (c • x)‖ + ‖(c • x).toLp‖ ≤ ‖c‖ * (‖toLpInfty x‖ + ‖x.toLp‖)
    have h1 : toLpInfty (c • x) = c • toLpInfty x := toLpInfty_smul c x
    rw [toLp_smul, h1, norm_smul, norm_smul, mul_add]

theorem norm_def (x : L1PlusLInfty) : ‖x‖ = ‖toLpInfty x‖ + ‖x.toLp‖ := (rfl)
theorem norm_toLp_le (x : L1PlusLInfty) : ‖x.toLp‖ ≤ ‖x‖ := by
  rw [norm_def]; exact le_add_of_nonneg_left (norm_nonneg _)
theorem norm_le_two_mul_toLp (x : L1PlusLInfty) : ‖x‖ ≤ 2 * ‖x.toLp‖ := by
  rw [norm_def, two_mul]; exact add_le_add (norm_toLpInfty_le_toLp x) le_rfl

noncomputable instance instCompleteSpace : CompleteSpace L1PlusLInfty := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy : CauchySeq fun n ↦ (u n).toLp := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm, ← toLp_sub]
    exact (norm_toLp_le (u m - u n)).trans_lt (by simpa only [dist_eq_norm] using hN m hm n hn)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨⟨y⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  have h1 : ‖(u n - ⟨y⟩).toLp‖ < ε / 2 := by simpa only [dist_eq_norm, toLp_sub] using hN n hn
  have h2 := norm_le_two_mul_toLp (u n - ⟨y⟩)
  linarith

/-- Canonical linear sequence embedding `L1PlusLInfty →ₗ[ℝ] (ℕ → ℝ)`. -/
noncomputable def toSeqLM : L1PlusLInfty →ₗ[ℝ] (ℕ → ℝ) where
  toFun x := lpToSeqLM ℝ 1 x.toLp
  map_add' x y := by ext n; simp [lpToSeqLM_apply]
  map_smul' c x := by ext n; simp [lpToSeqLM_apply]

@[simp] theorem toSeqLM_apply (x : L1PlusLInfty) (n : ℕ) : toSeqLM x n = x.toLp n :=
  lpToSeqLM_apply ℝ 1 x.toLp n

theorem range_toSeqLM : Set.range toSeqLM = Set.range (lpToSeqLM ℝ 1) := by
  ext α; exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.toLp, hx⟩, fun ⟨y, hy⟩ ↦ ⟨⟨y⟩, hy⟩⟩

theorem isBKSpace : IsBKSpace toSeqLM where
  injective x y h := ext (lpToSeqLM_injective ℝ 1 h)
  continuous_coord k := by
    let f : L1PlusLInfty →ₗ[ℝ] ℝ :=
      { toFun x := toSeqLM x k, map_add' x y := by simp, map_smul' c x := by simp }
    exact (f.mkContinuous 1 fun x ↦ by
      rw [one_mul]; change ‖toSeqLM x k‖ ≤ ‖x‖; rw [toSeqLM_apply]
      exact (lp.norm_apply_le_norm one_ne_zero x.toLp k).trans (norm_toLp_le x)).continuous

theorem isAKSpace : IsAKSpace toSeqLM where
  isBKSpace := isBKSpace
  unitSeq_mem_range k := by
    rw [range_toSeqLM]; have h := hasFinSpanSeq_lp ℝ 1; rw [hasFinSpanSeq_def] at h; exact h k
  tendsto_section x e he := by
    have he' : ∀ k, lpToSeqLM ℝ 1 (e k).toLp = unitSeq k := fun k ↦ by
      ext n; rw [lpToSeqLM_apply, ← toSeqLM_apply, he k]
    have hlim := (isAKSpace_lp ℝ 1 (by norm_num)).tendsto_section x.toLp (fun k ↦ (e k).toLp) he'
    rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hlim.const_mul 2)
    have hsum : (∑ k ∈ Finset.range n, toSeqLM x k • e k).toLp =
        ∑ k ∈ Finset.range n, lpToSeqLM ℝ 1 x.toLp k • (e k).toLp := by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, toLp_add, ih, toLp_smul,
            toSeqLM_apply, lpToSeqLM_apply]
    have hsub : (∑ k ∈ Finset.range n, toSeqLM x k • e k - x).toLp =
        ∑ k ∈ Finset.range n, lpToSeqLM ℝ 1 x.toLp k • (e k).toLp - x.toLp := by
      rw [toLp_sub, hsum]
    exact (norm_le_two_mul_toLp _).trans_eq (by rw [hsub])

theorem isNormalSeqSpace : IsNormalSeqSpace toSeqLM := by
  rw [isNormalSeqSpace_def, range_toSeqLM, ← isNormalSeqSpace_def]; exact isNormalSeqSpace_lp ℝ 1

theorem isMonotoneSeqNorm : IsMonotoneSeqNorm toSeqLM := by
  rw [isMonotoneSeqNorm_def]; intro x y hxy; rw [norm_def, norm_def]
  have h1 : ‖toLpInfty x‖ ≤ ‖toLpInfty y‖ :=
    (isMonotoneSeqNorm_lp ℝ ∞).norm_le_of_forall_le (by simpa [toLpInfty] using hxy)
  have h2 : ‖x.toLp‖ ≤ ‖y.toLp‖ :=
    (isMonotoneSeqNorm_lp ℝ 1).norm_le_of_forall_le (by simpa [lpToSeqLM_apply] using hxy)
  exact add_le_add h1 h2

theorem isKSymmetricSeqNorm : IsKSymmetricSeqNorm toSeqLM := by
  rw [isKSymmetricSeqNorm_def]; intro x π
  have hsym := isKSymmetricSeqNorm_lp ℝ 1
  rw [isKSymmetricSeqNorm_def] at hsym
  obtain ⟨y1, hy1_eq, hy1_norm⟩ := hsym x.toLp π
  refine ⟨⟨y1⟩, hy1_eq, ?_⟩; rw [norm_def, norm_def, hy1_norm]; congr 1
  let yInf : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨x.toLp ∘ π, memℓp_infty ⟨‖toLpInfty x‖,
      fun _ ⟨n, h⟩ ↦ h ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero (toLpInfty x) (π n)⟩⟩
  have hy_inf : toLpInfty ⟨y1⟩ = yInf := by
    ext n; simpa [toLpInfty, yInf, lpToSeqLM_apply] using congrFun hy1_eq n
  rw [hy_inf]
  exact le_antisymm
    (lp.norm_le_of_forall_le (norm_nonneg (toLpInfty x)) fun n ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero (toLpInfty x) (π n))
    (lp.norm_le_of_forall_le (norm_nonneg yInf) fun n ↦ by
      have h := lp.norm_apply_le_norm ENNReal.top_ne_zero yInf (π.symm n)
      have hy_at : yInf (π.symm n) = (toLpInfty x) n := by
        change x.toLp (π (π.symm n)) = x.toLp n; rw [Equiv.apply_symm_apply]
      rwa [hy_at] at h)

theorem isSymmetricSeqSpace : IsSymmetricSeqSpace toSeqLM := isKSymmetricSeqNorm.isSymmetricSeqSpace
theorem hasFinSpanSeq : HasFinSpanSeq toSeqLM := isAKSpace.hasFinSpanSeq
theorem isKoethePerfect : IsKoethePerfect toSeqLM := by
  rw [isKoethePerfect_def, range_toSeqLM, ← isKoethePerfect_def]; exact isKoethePerfect_lp ℝ 1

instance instFactIsBKSpace : Fact (IsBKSpace toSeqLM) := ⟨isBKSpace⟩
instance instFactIsAKSpace : Fact (IsAKSpace toSeqLM) := ⟨isAKSpace⟩
instance instFactIsNormalSeqSpace : Fact (IsNormalSeqSpace toSeqLM) := ⟨isNormalSeqSpace⟩
instance instFactIsMonotoneSeqNorm : Fact (IsMonotoneSeqNorm toSeqLM) := ⟨isMonotoneSeqNorm⟩
instance instFactIsKSymmetricSeqNorm : Fact (IsKSymmetricSeqNorm toSeqLM) := ⟨isKSymmetricSeqNorm⟩
instance instFactIsSymmetricSeqSpace : Fact (IsSymmetricSeqSpace toSeqLM) := ⟨isSymmetricSeqSpace⟩
instance instFactIsKoethePerfect : Fact (IsKoethePerfect toSeqLM) := ⟨isKoethePerfect⟩

/-- Every standard unit coordinate vector in `L1PlusLInfty` has norm `2`. -/
theorem norm_unitVec (n : ℕ) : ‖hasFinSpanSeq.unitVec n‖ = 2 := by
  have h1 : (hasFinSpanSeq.unitVec n).toLp = lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1 :=
    lpToSeqLM_injective ℝ 1 (by
      ext k; rw [lpToSeqLM_apply, ← toSeqLM_apply, hasFinSpanSeq.apply_unitVec,
        lpToSeqLM_apply, lp.single_apply, Pi.single_apply, unitSeq_apply])
  have h2 : toLpInfty (hasFinSpanSeq.unitVec n) = lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n 1 := by
    ext k; change (hasFinSpanSeq.unitVec n).toLp k = _; rw [h1, lp.single_apply, lp.single_apply]
  rw [norm_def, h1, h2]
  have hn1 : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)‖ = 1 := by simp [lp.norm_single]
  have hninf : ‖lp.single (E := fun _ : ℕ ↦ ℝ) ∞ n (1 : ℝ)‖ = 1 := by simp [lp.norm_single]
  rw [hn1, hninf]; norm_num

private noncomputable def ofPair (a b : ℝ) : L1PlusLInfty :=
  ⟨a • lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 1 + b • lp.single (E := fun _ : ℕ ↦ ℝ) 1 1 1⟩

@[simp] private theorem ofPair_toLp (a b : ℝ) (n : ℕ) :
    (ofPair a b).toLp n = if n = 0 then a else if n = 1 then b else 0 := by
  simp only [ofPair, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    lp.single_apply, Pi.single_apply, smul_eq_mul]
  rcases n with _ | _ | n <;> simp

private theorem ofPair_apply (a b : ℝ) (n : ℕ) :
    toSeqLM (ofPair a b) n = if n = 0 then a else if n = 1 then b else 0 := by
  rw [toSeqLM_apply, ofPair_toLp]

private theorem norm_ofPair (a b : ℝ) : ‖ofPair a b‖ = max |a| |b| + (|a| + |b|) := by
  rw [norm_def]
  have h1 : ‖(ofPair a b).toLp‖ = |a| + |b| := by
    rw [lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, Real.norm_eq_abs]
    have htsum : (∑' n, |(ofPair a b).toLp n|) = ∑ n ∈ ({0, 1} : Finset ℕ), |(ofPair a b).toLp n| :=
      tsum_eq_sum fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rw [ofPair_toLp, ite_eq_right_iff.2 fun h ↦ absurd h hn.1,
          ite_eq_right_iff.2 fun h ↦ absurd h hn.2, abs_zero]
    rw [htsum, Finset.sum_pair (by norm_num), ofPair_toLp, ofPair_toLp]; simp
  have hinf : ‖toLpInfty (ofPair a b)‖ = max |a| |b| := by
    refine le_antisymm ?_ ?_
    · refine lp.norm_le_of_forall_le (by positivity) fun n ↦ ?_
      change |(ofPair a b).toLp n| ≤ max |a| |b|; rw [ofPair_toLp]; split_ifs <;> simp
    · have h0 : |a| ≤ ‖toLpInfty (ofPair a b)‖ := by
        simpa [toLpInfty] using lp.norm_apply_le_norm ENNReal.top_ne_zero (toLpInfty (ofPair a b)) 0
      have h1' : |b| ≤ ‖toLpInfty (ofPair a b)‖ := by
        simpa [toLpInfty] using lp.norm_apply_le_norm ENNReal.top_ne_zero (toLpInfty (ofPair a b)) 1
      exact max_le h0 h1'
  rw [hinf, h1]

end L1PlusLInfty

/-- Counterexample to Theorem 3.7 on `L1PlusLInfty` (`ℓ₁` with norm `‖x‖_∞ + ‖x‖₁`):
the `2 × 2` matrix `[[2, 1], [0, 1]]` has row-iterated norm `12` and column-iterated norm `11`. -/
theorem not_hasNormIterationProp_l1PlusLInfty :
    ¬ HasNormIterationProp L1PlusLInfty.toSeqLM := by
  intro hnip
  let row0 := L1PlusLInfty.ofPair 2 1; let row1 := L1PlusLInfty.ofPair 0 1
  have hrow0 : ‖row0‖ = 5 := by rw [L1PlusLInfty.norm_ofPair]; norm_num
  have hrow1 : ‖row1‖ = 2 := by rw [L1PlusLInfty.norm_ofPair]; norm_num
  let α : StrongSeqSpace L1PlusLInfty.toSeqLM L1PlusLInfty :=
    ⟨fun n ↦ if n = 0 then row0 else if n = 1 then row1 else 0,
      ⟨L1PlusLInfty.ofPair 5 2, funext fun n ↦ by
        rcases n with _ | _ | n <;> simp [hrow0, hrow1]⟩⟩
  obtain ⟨_, αT, hαT_eq, hαT_norm⟩ := hnip α
  have hcol0 : αT.toSeq 0 = L1PlusLInfty.ofPair 2 0 :=
    L1PlusLInfty.isBKSpace.injective (funext fun n ↦ by
      rw [hαT_eq 0 n]; rcases n with _ | _ | n <;> simp [α, row0, row1])
  have hcol1 : αT.toSeq 1 = L1PlusLInfty.ofPair 1 1 :=
    L1PlusLInfty.isBKSpace.injective (funext fun n ↦ by
      rw [hαT_eq 1 n]; rcases n with _ | _ | n <;> simp [α, row0, row1])
  have hcol_ge (j : ℕ) (hj : 2 ≤ j) : αT.toSeq j = 0 :=
    L1PlusLInfty.isBKSpace.injective (funext fun n ↦ by
      rw [hαT_eq j n]; have hj0 : j ≠ 0 := by omega
      have hj1 : j ≠ 1 := by omega
      rcases n with _ | _ | n <;> simp [α, row0, row1, hj0, hj1])
  have hn0 : ‖αT.toSeq 0‖ = 4 := by rw [hcol0, L1PlusLInfty.norm_ofPair]; norm_num
  have hn1 : ‖αT.toSeq 1‖ = 3 := by rw [hcol1, L1PlusLInfty.norm_ofPair]; norm_num
  have hαT_elem : αT.normElem = L1PlusLInfty.ofPair 4 3 :=
    L1PlusLInfty.isBKSpace.injective (funext fun j ↦ by
      rw [StrongSeqSpace.ι_normElem]; dsimp only
      rcases j with _ | _ | j
      · simp [hn0]
      · simp [hn1]
      · simp [hcol_ge (j + 1 + 1) (by omega)])
  have hα_elem : α.normElem = L1PlusLInfty.ofPair 5 2 :=
    L1PlusLInfty.isBKSpace.injective (funext fun n ↦ by
      rw [StrongSeqSpace.ι_normElem]; dsimp only
      rcases n with _ | _ | n <;> simp [α, hrow0, hrow1])
  rw [hαT_elem, hα_elem, L1PlusLInfty.norm_ofPair, L1PlusLInfty.norm_ofPair] at hαT_norm
  norm_num at hαT_norm

/-! #### Counterexample 2: Lorentz Sequence Space `d(w, 1)` with `w_j = 1 / (j + 1)` -/

/-- Weight `w_j = 1 / (j + 1)` for `LorentzSeq1`. -/
noncomputable def lorentzWeight (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

/-- The Lorentz sequence space `d(w, 1)` with weight `w_j = 1 / (j + 1)`, which is a normal,
symmetric, K-symmetric, perfect BK-space with the isometric Fatou property and isometric
Köthe bidual norm `‖x‖ = ‖ι x‖_{λ^{××}}`, yet fails the norm iteration property. -/
structure LorentzSeq1 where
  /-- The underlying real sequence. -/
  toSeq : ℕ → ℝ
  /-- Boundedness of rearranged weighted sums over all permutations of `ℕ`. -/
  mem_lorentz : ∃ M : ℝ, ∀ (σ : Equiv.Perm ℕ) (N : ℕ),
    ∑ j ∈ Finset.range N, lorentzWeight j * |toSeq (σ j)| ≤ M

namespace LorentzSeq1

@[ext] theorem ext {x y : LorentzSeq1} (h : x.toSeq = y.toSeq) : x = y := by
  cases x; cases y; subst h; rfl

theorem weight_pos (j : ℕ) : 0 < lorentzWeight j := by dsimp [lorentzWeight]; positivity
theorem weight_anti {i j : ℕ} (hij : i ≤ j) : lorentzWeight j ≤ lorentzWeight i :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)

theorem summable_perm (x : LorentzSeq1) (σ : Equiv.Perm ℕ) :
    Summable fun j ↦ lorentzWeight j * |x.toSeq (σ j)| := by
  obtain ⟨M, hM⟩ := x.mem_lorentz
  exact summable_of_sum_range_le (fun j ↦ mul_nonneg (weight_pos j).le (abs_nonneg _)) (hM σ)

/-- Lorentz sequence norm `⨆ σ, ∑' j, (1 / (j + 1)) * |x (σ j)|`. -/
noncomputable def normVal (x : LorentzSeq1) : ℝ :=
  ⨆ σ : Equiv.Perm ℕ, ∑' j, lorentzWeight j * |x.toSeq (σ j)|

theorem normVal_bddAbove (x : LorentzSeq1) :
    BddAbove (Set.range fun σ : Equiv.Perm ℕ ↦ ∑' j, lorentzWeight j * |x.toSeq (σ j)|) := by
  obtain ⟨M, hM⟩ := x.mem_lorentz
  exact ⟨M, by rintro _ ⟨σ, rfl⟩; exact (x.summable_perm σ).tsum_le_of_sum_range_le (hM σ)⟩

theorem tsum_perm_le_normVal (x : LorentzSeq1) (σ : Equiv.Perm ℕ) :
    ∑' j, lorentzWeight j * |x.toSeq (σ j)| ≤ normVal x := le_ciSup (normVal_bddAbove x) σ

theorem abs_coord_le_normVal (x : LorentzSeq1) (k : ℕ) : |x.toSeq k| ≤ normVal x := by
  have hle := ((x.summable_perm (Equiv.swap 0 k)).le_tsum 0
    (fun j _ ↦ mul_nonneg (weight_pos j).le (abs_nonneg _))).trans
    (tsum_perm_le_normVal x (Equiv.swap 0 k))
  simpa [lorentzWeight] using hle

theorem add_mem_lorentz (u v : ℕ → ℝ)
    (hu : ∃ M : ℝ, ∀ (σ : Equiv.Perm ℕ) (N : ℕ),
      ∑ j ∈ Finset.range N, lorentzWeight j * |u (σ j)| ≤ M)
    (hv : ∃ M : ℝ, ∀ (σ : Equiv.Perm ℕ) (N : ℕ),
      ∑ j ∈ Finset.range N, lorentzWeight j * |v (σ j)| ≤ M) :
    ∃ M : ℝ, ∀ (σ : Equiv.Perm ℕ) (N : ℕ),
      ∑ j ∈ Finset.range N, lorentzWeight j * |(u + v) (σ j)| ≤ M := by
  obtain ⟨M₁, hM₁⟩ := hu; obtain ⟨M₂, hM₂⟩ := hv
  refine ⟨M₁ + M₂, fun σ N ↦ ?_⟩
  have hle : ∑ j ∈ Finset.range N, lorentzWeight j * |(u + v) (σ j)| ≤
      ∑ j ∈ Finset.range N, (lorentzWeight j * |u (σ j)| + lorentzWeight j * |v (σ j)|) :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (weight_pos j).le
  rw [Finset.sum_add_distrib] at hle; exact hle.trans (add_le_add (hM₁ σ N) (hM₂ σ N))

theorem smul_mem_lorentz (c : ℝ) (u : ℕ → ℝ)
    (hu : ∃ M : ℝ, ∀ (σ : Equiv.Perm ℕ) (N : ℕ),
      ∑ j ∈ Finset.range N, lorentzWeight j * |u (σ j)| ≤ M) :
    ∃ M : ℝ, ∀ (σ : Equiv.Perm ℕ) (N : ℕ),
      ∑ j ∈ Finset.range N, lorentzWeight j * |(c • u) (σ j)| ≤ M := by
  obtain ⟨M, hM⟩ := hu; refine ⟨|c| * M, fun σ N ↦ ?_⟩
  have heq : ∑ j ∈ Finset.range N, lorentzWeight j * |(c • u) (σ j)| =
      |c| * ∑ j ∈ Finset.range N, lorentzWeight j * |u (σ j)| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; ring
  rw [heq]; exact mul_le_mul_of_nonneg_left (hM σ N) (abs_nonneg c)

instance instAddCommGroup : AddCommGroup LorentzSeq1 where
  zero := ⟨0, ⟨0, fun _ _ ↦ by simp⟩⟩
  add x y := ⟨x.toSeq + y.toSeq, add_mem_lorentz x.toSeq y.toSeq x.2 y.2⟩
  neg x := ⟨-x.toSeq, by simpa only [Pi.neg_apply, abs_neg] using x.2⟩
  sub x y := ⟨x.toSeq - y.toSeq, by
    rw [sub_eq_add_neg]; exact add_mem_lorentz x.toSeq (-y.toSeq) x.2
      (by simpa only [Pi.neg_apply, abs_neg] using y.2)⟩
  nsmul n x := ⟨n • x.toSeq, by
    simpa only [← Nat.cast_smul_eq_nsmul ℝ n x.toSeq] using smul_mem_lorentz (n : ℝ) x.toSeq x.2⟩
  zsmul n x := ⟨n • x.toSeq, by
    simpa only [← Int.cast_smul_eq_zsmul ℝ n x.toSeq] using smul_mem_lorentz (n : ℝ) x.toSeq x.2⟩
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ n x := ext (succ_nsmul x.toSeq n)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (by
    change (((n + 1 : ℕ) : ℤ) • x.toSeq) = (n : ℤ) • x.toSeq + x.toSeq
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (by
    change (Int.negSucc n • x.toSeq) = -((n.succ : ℤ) • x.toSeq)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

instance instModule : Module ℝ LorentzSeq1 where
  smul c x := ⟨c • x.toSeq, smul_mem_lorentz c x.toSeq x.2⟩
  one_smul _ := ext (one_smul _ _); mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _); smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _); zero_smul x := ext (zero_smul ℝ x.toSeq)

@[simp] theorem toSeq_zero : (0 : LorentzSeq1).toSeq = 0 := (rfl)
@[simp] theorem toSeq_add (x y : LorentzSeq1) : (x + y).toSeq = x.toSeq + y.toSeq := (rfl)
@[simp] theorem toSeq_neg (x : LorentzSeq1) : (-x).toSeq = -x.toSeq := (rfl)
@[simp] theorem toSeq_sub (x y : LorentzSeq1) : (x - y).toSeq = x.toSeq - y.toSeq := (rfl)
@[simp] theorem toSeq_smul (c : ℝ) (x : LorentzSeq1) : (c • x).toSeq = c • x.toSeq := (rfl)

/-- The Lorentz `d(w, 1)` norm as an `AddGroupNorm` on `LorentzSeq1`. -/
noncomputable def addGroupNorm : AddGroupNorm LorentzSeq1 where
  toFun := normVal
  map_zero' := le_antisymm (ciSup_le fun _ ↦ by simp) (Real.iSup_nonneg fun _ ↦ by simp)
  add_le' x y := by
    refine ciSup_le fun σ ↦ ?_
    have hsum : (∑' j, lorentzWeight j * |(x + y).toSeq (σ j)|) ≤
        (∑' j, lorentzWeight j * |x.toSeq (σ j)|) + ∑' j, lorentzWeight j * |y.toSeq (σ j)| := by
      rw [← (x.summable_perm σ).tsum_add (y.summable_perm σ)]
      refine ((x + y).summable_perm σ).tsum_le_tsum (fun j ↦ ?_)
        ((x.summable_perm σ).add (y.summable_perm σ))
      rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (weight_pos j).le
      rw [toSeq_add, Pi.add_apply]; exact abs_add_le _ _
    exact hsum.trans (add_le_add (tsum_perm_le_normVal x σ) (tsum_perm_le_normVal y σ))
  neg' x := by
    refine iSup_congr fun σ ↦ tsum_congr fun j ↦ ?_
    simp only [toSeq_neg, Pi.neg_apply, abs_neg]
  eq_zero_of_map_eq_zero' x h :=
    ext (funext fun k ↦ abs_nonpos_iff.1 ((abs_coord_le_normVal x k).trans_eq h))

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup LorentzSeq1 :=
  addGroupNorm.toNormedAddCommGroup

noncomputable instance instNormedSpace : NormedSpace ℝ LorentzSeq1 where
  norm_smul_le c x := by
    change normVal (c • x) ≤ |c| * normVal x
    have hset : (fun σ : Equiv.Perm ℕ ↦ ∑' j, lorentzWeight j * |(c • x).toSeq (σ j)|) =
        fun σ : Equiv.Perm ℕ ↦ |c| * ∑' j, lorentzWeight j * |x.toSeq (σ j)| := by
      ext σ; rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_; simp [abs_mul]; ring
    dsimp only [normVal]; rw [hset, Real.mul_iSup_of_nonneg (abs_nonneg c) _]

theorem norm_def (x : LorentzSeq1) : ‖x‖ = normVal x := (rfl)

private theorem tendsto_finset_sum_lorentz {α : Type*} {l : Filter α} (s : Finset ℕ)
    (f : ℕ → α → ℝ) (g : ℕ → ℝ) (hf : ∀ k ∈ s, Tendsto (f k) l (𝓝 (g k))) :
    Tendsto (fun n ↦ ∑ k ∈ s, f k n) l (𝓝 (∑ k ∈ s, g k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

noncomputable instance instCompleteSpace : CompleteSpace LorentzSeq1 := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord (k : ℕ) : CauchySeq fun n ↦ (u n).toSeq k := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq, ← Pi.sub_apply, ← toSeq_sub]
    exact (abs_coord_le_normVal (u m - u n) k).trans_lt
      (by simpa only [dist_eq_norm, norm_def] using hN m hm n hn)
  choose x hx_lim using fun k ↦ cauchySeq_tendsto_of_complete (hcoord k)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hu.isBounded_range
  have hx_mem : ∃ M' : ℝ, ∀ (σ : Equiv.Perm ℕ) (N : ℕ),
      ∑ j ∈ Finset.range N, lorentzWeight j * |x (σ j)| ≤ M' := ⟨M, fun σ N ↦
    le_of_tendsto (tendsto_finset_sum_lorentz (Finset.range N)
      (fun j n ↦ lorentzWeight j * |(u n).toSeq (σ j)|) (fun j ↦ lorentzWeight j * |x (σ j)|)
      fun j _ ↦ tendsto_const_nhds.mul (hx_lim (σ j)).abs) (Eventually.of_forall fun n ↦
        ((u n).summable_perm σ).sum_le_tsum (Finset.range N)
          (fun j _ ↦ mul_nonneg (weight_pos j).le (abs_nonneg _)) |>.trans
          ((tsum_perm_le_normVal (u n) σ).trans (by rw [← norm_def]; exact hM (u n) ⟨n, rfl⟩)))⟩
  let xSeq : LorentzSeq1 := ⟨x, hx_mem⟩
  refine ⟨xSeq, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨K, fun m hm ↦ ?_⟩; rw [dist_eq_norm, norm_def]
  refine (ciSup_le fun σ ↦ ((u m - xSeq).summable_perm σ).tsum_le_of_sum_range_le fun N ↦
    le_of_tendsto (tendsto_finset_sum_lorentz (Finset.range N)
      (fun j n ↦ lorentzWeight j * |(u m - u n).toSeq (σ j)|)
      (fun j ↦ lorentzWeight j * |(u m - xSeq).toSeq (σ j)|) fun j _ ↦ tendsto_const_nhds.mul
        (by simpa only [toSeq_sub, Pi.sub_apply] using (tendsto_const_nhds.sub (hx_lim (σ j))).abs))
      (eventually_ge_atTop K |>.mono fun n hn ↦ ((u m - u n).summable_perm σ).sum_le_tsum
        (Finset.range N) (fun j _ ↦ mul_nonneg (weight_pos j).le (abs_nonneg _)) |>.trans
        ((tsum_perm_le_normVal (u m - u n) σ).trans (by
          rw [← norm_def]; simpa only [dist_eq_norm] using (hK m hm n hn).le)))).trans_lt
    (half_lt_self hε)

/-- Canonical linear sequence embedding `LorentzSeq1 →ₗ[ℝ] (ℕ → ℝ)`. -/
def toSeqLM : LorentzSeq1 →ₗ[ℝ] (ℕ → ℝ) where
  toFun x := x.toSeq
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toSeqLM_apply (x : LorentzSeq1) (n : ℕ) : toSeqLM x n = x.toSeq n := (rfl)

theorem isBKSpace : IsBKSpace toSeqLM where
  injective _ _ h := ext h
  continuous_coord k :=
    (({ toFun x := x.toSeq k, map_add' _ _ := rfl, map_smul' _ _ := rfl } :
      LorentzSeq1 →ₗ[ℝ] ℝ).mkContinuous 1 fun x ↦ by
        rw [one_mul]; exact abs_coord_le_normVal x k).continuous

theorem isNormalSeqSpace : IsNormalSeqSpace toSeqLM := by
  rw [isNormalSeqSpace_def]; rintro α β ⟨x, rfl⟩ hβα; obtain ⟨M, hM⟩ := x.mem_lorentz
  refine ⟨⟨β, ⟨M, fun σ N ↦ (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs, toSeqLM_apply] using hβα (σ j))
    (weight_pos j).le).trans (hM σ N)⟩⟩, rfl⟩

theorem isMonotoneSeqNorm : IsMonotoneSeqNorm toSeqLM := by
  rw [isMonotoneSeqNorm_def]; intro x y hxy; rw [norm_def, norm_def]
  exact ciSup_le fun σ ↦ ((x.summable_perm σ).tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs, toSeqLM_apply] using hxy (σ j))
      (weight_pos j).le) (y.summable_perm σ)).trans (tsum_perm_le_normVal y σ)

theorem isKSymmetricSeqNorm : IsKSymmetricSeqNorm toSeqLM := by
  rw [isKSymmetricSeqNorm_def]; intro x π; obtain ⟨M, hM⟩ := x.mem_lorentz
  let y : LorentzSeq1 := ⟨x.toSeq ∘ π, ⟨M, fun σ N ↦ by
    simpa only [Function.comp_apply, Equiv.trans_apply] using hM (σ.trans π) N⟩⟩
  refine ⟨y, rfl, le_antisymm ?_ ?_⟩
  · rw [norm_def]
    refine ciSup_le fun σ ↦ ?_
    have heq : (∑' j, lorentzWeight j * |y.toSeq (σ j)|) =
        ∑' j, lorentzWeight j * |x.toSeq ((σ.trans π) j)| :=
      tsum_congr fun j ↦ by simp [y]
    rw [heq]; exact tsum_perm_le_normVal x (σ.trans π)
  · rw [norm_def]
    refine ciSup_le fun σ ↦ ?_
    have heq : (∑' j, lorentzWeight j * |x.toSeq (σ j)|) =
        ∑' j, lorentzWeight j * |y.toSeq ((σ.trans π.symm) j)| :=
      tsum_congr fun j ↦ by simp [y]
    rw [heq]; exact tsum_perm_le_normVal y (σ.trans π.symm)

theorem isSymmetricSeqSpace : IsSymmetricSeqSpace toSeqLM := isKSymmetricSeqNorm.isSymmetricSeqSpace

theorem hasFinSpanSeq : HasFinSpanSeq toSeqLM := by
  rw [hasFinSpanSeq_def]; intro k
  refine ⟨⟨unitSeq k, ⟨1, fun σ N ↦ ?_⟩⟩, rfl⟩
  have hle : ∑ j ∈ Finset.range N, lorentzWeight j * |(unitSeq k : ℕ → ℝ) (σ j)| ≤
      ∑ j ∈ Finset.range N, 1 * |(unitSeq k : ℕ → ℝ) (σ j)| :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (weight_anti (Nat.zero_le j) |>.trans_eq (by simp [lorentzWeight])) (abs_nonneg _)
  refine hle.trans ?_; simp_rw [one_mul, unitSeq_apply]
  by_cases hk : σ.symm k ∈ Finset.range N
  · rw [Finset.sum_eq_single (σ.symm k)]; · simp
    · intro j _ hjk; simp [show σ j ≠ k from fun h ↦ hjk (σ.injective (by simpa using h))]
    · intro hmem; exact (hmem hk).elim
  · rw [Finset.sum_eq_zero]; · exact zero_le_one
    · intro j hj; simp [show σ j ≠ k from fun h ↦ hk (by simpa [← h] using hj)]

/-- Every standard unit coordinate vector in `LorentzSeq1` has norm `1`. -/
theorem norm_unitVec (k : ℕ) : ‖hasFinSpanSeq.unitVec k‖ = 1 := by
  rw [norm_def]
  have hseq (n : ℕ) : (hasFinSpanSeq.unitVec k).toSeq n = unitSeq k n := by
    rw [← toSeqLM_apply, hasFinSpanSeq.apply_unitVec]
  have htsum (σ : Equiv.Perm ℕ) :
      (∑' j, lorentzWeight j * |(hasFinSpanSeq.unitVec k).toSeq (σ j)|) =
        lorentzWeight (σ.symm k) := by
    rw [tsum_eq_single (σ.symm k)]
    · simp [hseq]
    · intro j hj
      have hne : σ j ≠ k := fun h ↦ hj (σ.injective (by simpa using h))
      simp [hseq, unitSeq_ne hne]
  refine le_antisymm (ciSup_le fun σ ↦ ?_) ?_
  · rw [htsum σ]
    exact (weight_anti (Nat.zero_le _)).trans_eq (by simp [lorentzWeight])
  · have hle := tsum_perm_le_normVal (hasFinSpanSeq.unitVec k) (Equiv.swap 0 k)
    rw [htsum (Equiv.swap 0 k)] at hle
    simpa [lorentzWeight] using hle

private theorem harmonic_ge_half (k : ℕ) :
    (k : ℝ) / 2 ≤ ∑ j ∈ Finset.range (2 ^ k - 1), lorentzWeight j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hsplit : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by omega
    rw [hsplit, Finset.sum_range_add]
    have htail : (1 : ℝ) / 2 ≤ ∑ i ∈ Finset.range (2 ^ k), lorentzWeight (2 ^ k - 1 + i) := by
      have hle : ∑ _i ∈ Finset.range (2 ^ k), (1 : ℝ) / ((2 : ℝ) ^ (k + 1)) ≤
          ∑ i ∈ Finset.range (2 ^ k), lorentzWeight (2 ^ k - 1 + i) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i < 2 ^ k := Finset.mem_range.1 hi
        dsimp only [lorentzWeight]
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (by omega : 2 ^ k - 1 + i + 1 ≤ 2 ^ (k + 1))
      refine le_trans ?_ hle
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        pow_succ]
      have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      field_simp [hpow]; linarith
    push_cast; linarith

private theorem exists_sum_lorentzWeight_gt (M : ℝ) :
    ∃ N : ℕ, M < ∑ j ∈ Finset.range N, lorentzWeight j := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * M)
  refine ⟨2 ^ k - 1, ?_⟩
  have h1 := harmonic_ge_half k
  linarith

private theorem exists_perm_agree_on_finset (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f (S : Set ℕ)) :
    ∃ σ : Equiv.Perm ℕ, ∀ j ∈ S, σ j = f j := by
  classical
  let U : Finset ℕ := S ∪ S.image f
  have hS_sub : S ⊆ U := Finset.subset_union_left
  have hfS_sub : S.image f ⊆ U := Finset.subset_union_right
  have hcard : (U \ S).card = (U \ S.image f).card := by
    have h1 : (U \ S).card + S.card = U.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset hS_sub]
    have h2 : (U \ S.image f).card + (S.image f).card = U.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset hfS_sub]
    have h3 : (S.image f).card = S.card := Finset.card_image_of_injOn hf
    omega
  let eRest : {x : ℕ // x ∈ U \ S} ≃ {y : ℕ // y ∈ U \ S.image f} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcard)
  let toFun (j : ℕ) : ℕ :=
    if hS : j ∈ S then f j
    else if hU : j ∈ U then (eRest ⟨j, Finset.mem_sdiff.2 ⟨hU, hS⟩⟩).1
    else j
  let invFun (y : ℕ) : ℕ :=
    if hy : y ∈ S.image f then (Finset.mem_image.1 hy).choose
    else if hU : y ∈ U then (eRest.symm ⟨y, Finset.mem_sdiff.2 ⟨hU, hy⟩⟩).1
    else y
  have hleft : LeftInverse invFun toFun := fun j ↦ by
    dsimp only [toFun, invFun]
    by_cases hS : j ∈ S
    · rw [dite_eq_left hS]
      have him : f j ∈ S.image f := Finset.mem_image_of_mem f hS
      rw [dite_eq_left him]
      have hspec := (Finset.mem_image.1 him).choose_spec
      exact hf hspec.1 hS hspec.2
    · rw [dite_eq_right hS]
      by_cases hU : j ∈ U
      · rw [dite_eq_left hU]
        let z := eRest ⟨j, Finset.mem_sdiff.2 ⟨hU, hS⟩⟩
        have hz : z.1 ∈ U \ S.image f := z.2
        rw [Finset.mem_sdiff] at hz
        rw [dite_eq_right hz.2, dite_eq_left hz.1]
        have heq : (⟨z.1, Finset.mem_sdiff.2 ⟨hz.1, hz.2⟩⟩ :
            {y : ℕ // y ∈ U \ S.image f}) = z := Subtype.ext rfl
        rw [heq]
        exact congrArg Subtype.val (eRest.symm_apply_apply _)
      · rw [dite_eq_right hU]
        have hnim : j ∉ S.image f := fun h ↦ hU (hfS_sub h)
        rw [dite_eq_right hnim, dite_eq_right hU]
  have hright : RightInverse invFun toFun := fun y ↦ by
    dsimp only [toFun, invFun]
    by_cases hy : y ∈ S.image f
    · rw [dite_eq_left hy]
      have hspec := (Finset.mem_image.1 hy).choose_spec
      rw [dite_eq_left hspec.1, hspec.2]
    · rw [dite_eq_right hy]
      by_cases hU : y ∈ U
      · rw [dite_eq_left hU]
        let w := eRest.symm ⟨y, Finset.mem_sdiff.2 ⟨hU, hy⟩⟩
        have hw : w.1 ∈ U \ S := w.2
        rw [Finset.mem_sdiff] at hw
        rw [dite_eq_right hw.2, dite_eq_left hw.1]
        have heq : (⟨w.1, Finset.mem_sdiff.2 ⟨hw.1, hw.2⟩⟩ : {x : ℕ // x ∈ U \ S}) = w :=
          Subtype.ext rfl
        rw [heq]
        exact congrArg Subtype.val (eRest.apply_symm_apply _)
      · rw [dite_eq_right hU]
        have hnS : y ∉ S := fun h ↦ hU (hS_sub h)
        rw [dite_eq_right hnS, dite_eq_right hU]
  exact ⟨⟨toFun, invFun, hleft, hright⟩, fun j hj ↦ dite_eq_left hj⟩

private theorem tendsto_zero_of_lorentz (x : LorentzSeq1) : Tendsto x.toSeq atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hge⟩ := hnot
  simp only [Real.dist_eq, sub_zero] at hge
  obtain ⟨M, hM⟩ := x.mem_lorentz
  obtain ⟨K, hK⟩ := exists_sum_lorentzWeight_gt (M / ε)
  have hex (N : ℕ) : ∃ n ≥ N, ε ≤ |x.toSeq n| := hge N
  let f : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev ↦ (hex (prev + 1)).choose
  have hf_ge (k : ℕ) : ε ≤ |x.toSeq (f k)| := by
    cases k with
    | zero => exact (hex 0).choose_spec.2
    | succ k => exact (hex (f k + 1)).choose_spec.2
  have hf_step (k : ℕ) : f k < f (k + 1) := by
    have h := (hex (f k + 1)).choose_spec.1
    change f k + 1 ≤ f (k + 1) at h
    omega
  have hf_strict : StrictMono f := strictMono_nat_of_lt_succ hf_step
  obtain ⟨σ, hσ⟩ := exists_perm_agree_on_finset (Finset.range K) f
    (hf_strict.injective.injOn)
  have h1 : M < ε * ∑ j ∈ Finset.range K, lorentzWeight j := by
    have hK' := mul_lt_mul_of_pos_left hK hε
    rwa [mul_div_cancel₀ _ hε.ne'] at hK'
  have h2 : ε * ∑ j ∈ Finset.range K, lorentzWeight j ≤
      ∑ j ∈ Finset.range K, lorentzWeight j * |x.toSeq (σ j)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [hσ j hj, mul_comm]
    exact mul_le_mul_of_nonneg_left (hf_ge j) (weight_pos j).le
  linarith [hM σ K]

/-- `LorentzSeq1` is an AK-space. -/
theorem isAKSpace : IsAKSpace toSeqLM where
  isBKSpace := isBKSpace
  unitSeq_mem_range k := ⟨hasFinSpanSeq.unitVec k, hasFinSpanSeq.apply_unitVec k⟩
  tendsto_section x e he := by
    let tail (N : ℕ) : LorentzSeq1 := x - ∑ k ∈ Finset.range N, toSeqLM x k • e k
    have he_eq : e = hasFinSpanSeq.unitVec := funext fun k ↦
      isBKSpace.injective ((he k).trans (hasFinSpanSeq.apply_unitVec k).symm)
    have htail (N n : ℕ) : (tail N).toSeq n = if n < N then 0 else x.toSeq n := by
      have hsum := hasFinSpanSeq.apply_sum_unitVec (toSeqLM x) N n
      rw [toSeq_sub, Pi.sub_apply, he_eq, ← toSeqLM_apply (∑ k ∈ Finset.range N, _), hsum]
      split_ifs <;> simp
    have hanti {m n : ℕ} (hmn : m ≤ n) : ‖tail n‖ ≤ ‖tail m‖ := by
      refine isMonotoneSeqNorm.norm_le_of_forall_le fun k ↦ ?_
      rw [toSeqLM_apply, toSeqLM_apply, htail, htail]
      split_ifs with hk1 hk2 hk2
      · simp
      · simp
      · omega
      · exact le_rfl
    have htail_lim : Tendsto (fun N ↦ ‖tail N‖) atTop (𝓝 0) := by
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨δ, hδ, hge⟩ := hnot
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hge
      let ε : ℝ := δ / 2
      have hε : 0 < ε := half_pos hδ
      have h2eps (N : ℕ) : 2 * ε ≤ ‖tail N‖ := by
        obtain ⟨N', hNN', hN'⟩ := hge N
        exact (show 2 * ε = δ by ring).symm ▸ hN'.trans (hanti hNN')
      have hstep (J Midx : ℕ) : ∃ K N : ℕ, ∃ A : Finset ℕ, ∃ σ : Equiv.Perm ℕ,
          J ≤ K ∧ Midx ≤ N ∧ A ⊆ Finset.Ico J K ∧ (∀ j ∈ A, N ≤ σ j) ∧
            ε / 2 ≤ ∑ j ∈ A, lorentzWeight j * |x.toSeq (σ j)| := by
        let W : ℝ := ∑ j ∈ Finset.range J, lorentzWeight j
        have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ ↦ (weight_pos j).le
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (tendsto_zero_of_lorentz x)
          (ε / (W + 1)) (by positivity)
        let N := max Midx N₀
        have hhead (σ : Equiv.Perm ℕ) :
            ∑ j ∈ Finset.range J, lorentzWeight j * |(tail N).toSeq (σ j)| ≤ ε := by
          have h1 : ∑ j ∈ Finset.range J, lorentzWeight j * |(tail N).toSeq (σ j)| ≤
              ∑ j ∈ Finset.range J, lorentzWeight j * (ε / (W + 1)) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (weight_pos j).le
            rw [htail N (σ j)]
            split_ifs with hlt
            · rw [abs_zero]; exact (by positivity : 0 ≤ ε / (W + 1))
            · have hle := hN₀ (σ j) ((le_max_right Midx N₀).trans (not_lt.1 hlt))
              rw [Real.dist_eq, sub_zero] at hle
              exact hle.le
          refine h1.trans ?_
          rw [← Finset.sum_mul]
          calc W * (ε / (W + 1)) = ε * (W / (W + 1)) := by ring
            _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one (by positivity)).2 (by linarith)) hε.le
            _ = ε := mul_one ε
        have hlt_sup : (3 / 2 : ℝ) * ε < normVal (tail N) :=
          lt_of_lt_of_le (by linarith) ((h2eps N).trans_eq (norm_def (tail N)))
        obtain ⟨σ, hσ⟩ := exists_lt_of_lt_ciSup hlt_sup
        obtain ⟨K₀, hK₀⟩ := ((tendsto_order.1
          ((tail N).summable_perm σ).hasSum.tendsto_sum_nat).1 _ hσ).exists
        let K := max J K₀
        have hK_gt : (3 / 2 : ℝ) * ε <
            ∑ j ∈ Finset.range K, lorentzWeight j * |(tail N).toSeq (σ j)| :=
          lt_of_lt_of_le hK₀ (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (le_max_right J K₀))
            fun j _ _ ↦ mul_nonneg (weight_pos j).le (abs_nonneg _))
        have hsplit := Finset.sum_range_add_sum_Ico
          (fun j ↦ lorentzWeight j * |(tail N).toSeq (σ j)|) (le_max_left J K₀)
        have hhead_σ := hhead σ
        have hIco : ε / 2 ≤ ∑ j ∈ Finset.Ico J K, lorentzWeight j * |(tail N).toSeq (σ j)| := by
          linarith
        let A : Finset ℕ := (Finset.Ico J K).filter fun j ↦ N ≤ σ j
        have hA_eq1 : ∑ j ∈ A, lorentzWeight j * |x.toSeq (σ j)| =
            ∑ j ∈ A, lorentzWeight j * |(tail N).toSeq (σ j)| := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [htail N (σ j), ite_eq_right (not_lt.2 (Finset.mem_filter.1 hj).2)]
        have hA_eq2 : ∑ j ∈ A, lorentzWeight j * |(tail N).toSeq (σ j)| =
            ∑ j ∈ Finset.Ico J K, lorentzWeight j * |(tail N).toSeq (σ j)| := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnA ↦ ?_
          have hjN : ¬ N ≤ σ j := fun h ↦ hnA (Finset.mem_filter.2 ⟨hj, h⟩)
          rw [htail N (σ j), ite_eq_left (not_le.1 hjN), abs_zero, mul_zero]
        refine ⟨K, N, A, σ, le_max_left J K₀, le_max_left Midx N₀,
          Finset.filter_subset _ _, fun j hj ↦ (Finset.mem_filter.1 hj).2, ?_⟩
        rw [hA_eq1, hA_eq2]; exact hIco
      have hblocks (r : ℕ) : ∃ J Midx : ℕ, ∃ S : Finset ℕ, ∃ f : ℕ → ℕ,
          S ⊆ Finset.range J ∧ Set.InjOn f (S : Set ℕ) ∧ (∀ j ∈ S, f j < Midx) ∧
            (r : ℝ) * (ε / 2) ≤ ∑ j ∈ S, lorentzWeight j * |x.toSeq (f j)| := by
        induction r with
        | zero => exact ⟨0, 0, ∅, id, Finset.empty_subset _, by simp, by simp, by simp⟩
        | succ r ih =>
          obtain ⟨J, Midx, S, f, hSJ, hf_inj, hf_lt, hr_sum⟩ := ih
          obtain ⟨K, N, A, σ, hJK, hMN, hAIco, hAN, hA_sum⟩ := hstep J Midx
          let Midx' := max Midx (A.sup σ + 1)
          let f' : ℕ → ℕ := fun j ↦ if j ∈ S then f j else σ j
          have hSA_disj : Disjoint S A := Finset.disjoint_left.2 fun j hjS hjA ↦ by
            have hj1 : j < J := Finset.mem_range.1 (hSJ hjS)
            have hj2 : J ≤ j := (Finset.mem_Ico.1 (hAIco hjA)).1
            omega
          have hS'_sub : S ∪ A ⊆ Finset.range K := Finset.union_subset
            (hSJ.trans (Finset.range_mono hJK))
            fun j hj ↦ Finset.mem_range.2 (Finset.mem_Ico.1 (hAIco hj)).2
          have hf'_inj : Set.InjOn f' ((S ∪ A : Finset ℕ) : Set ℕ) := by
            intro a ha b hb hab
            rw [Finset.coe_union, Set.mem_union] at ha hb
            rcases ha with haS | haA <;> rcases hb with hbS | hbA
            · simp only [f', Finset.mem_coe.1 haS, Finset.mem_coe.1 hbS, ↓reduceIte] at hab
              exact hf_inj haS hbS hab
            · have ha_notin : a ∉ A := Finset.disjoint_left.1 hSA_disj haS
              have hb_notin : b ∉ S := Finset.disjoint_right.1 hSA_disj hbA
              simp only [f', Finset.mem_coe.1 haS, hb_notin, ↓reduceIte] at hab
              have h1 := (hf_lt a haS).trans_le hMN
              have h2 := hAN b hbA
              omega
            · have ha_notin : a ∉ S := Finset.disjoint_right.1 hSA_disj haA
              simp only [f', ha_notin, Finset.mem_coe.1 hbS, ↓reduceIte] at hab
              have h1 := (hf_lt b hbS).trans_le hMN
              have h2 := hAN a haA
              omega
            · have ha_notin : a ∉ S := Finset.disjoint_right.1 hSA_disj haA
              have hb_notin : b ∉ S := Finset.disjoint_right.1 hSA_disj hbA
              simp only [f', ha_notin, hb_notin, ↓reduceIte] at hab
              exact σ.injective hab
          have hf'_lt : ∀ j ∈ S ∪ A, f' j < Midx' := fun j hj ↦ by
            rw [Finset.mem_union] at hj
            rcases hj with hjS | hjA
            · simp only [f', hjS, ↓reduceIte]
              exact (hf_lt j hjS).trans_le (le_max_left _ _)
            · have hj_notin : j ∉ S := Finset.disjoint_right.1 hSA_disj hjA
              simp only [f', hj_notin, ↓reduceIte]
              exact (Nat.lt_succ_of_le (Finset.le_sup hjA)).trans_le (le_max_right _ _)
          have hsum_eq : ∑ j ∈ S ∪ A, lorentzWeight j * |x.toSeq (f' j)| =
              (∑ j ∈ S, lorentzWeight j * |x.toSeq (f j)|) +
                ∑ j ∈ A, lorentzWeight j * |x.toSeq (σ j)| := by
            rw [Finset.sum_union hSA_disj]
            congr 1
            · refine Finset.sum_congr rfl fun j hj ↦ by simp [f', hj]
            · refine Finset.sum_congr rfl fun j hj ↦ by
                have hj_notin : j ∉ S := Finset.disjoint_right.1 hSA_disj hj
                simp [f', hj_notin]
          refine ⟨K, Midx', S ∪ A, f', hS'_sub, hf'_inj, hf'_lt, ?_⟩
          rw [hsum_eq]; push_cast; linarith
      obtain ⟨M, hM⟩ := x.mem_lorentz
      obtain ⟨r, hr⟩ := exists_nat_gt (M / (ε / 2))
      obtain ⟨J, _, S, f, hSJ, hf_inj, _, hr_sum⟩ := hblocks r
      obtain ⟨τ, hτ⟩ := exists_perm_agree_on_finset S f hf_inj
      have hM_lt : M < (r : ℝ) * (ε / 2) := by
        have hr' := mul_lt_mul_of_pos_right hr (half_pos hε)
        rwa [div_mul_cancel₀ _ (half_pos hε).ne'] at hr'
      have hsum_τ : (r : ℝ) * (ε / 2) ≤
          ∑ j ∈ Finset.range J, lorentzWeight j * |x.toSeq (τ j)| := by
        have heq : ∑ j ∈ S, lorentzWeight j * |x.toSeq (f j)| =
            ∑ j ∈ S, lorentzWeight j * |x.toSeq (τ j)| :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hτ j hj]
        rw [heq] at hr_sum
        exact hr_sum.trans (Finset.sum_le_sum_of_subset_of_nonneg hSJ
          fun j _ _ ↦ mul_nonneg (weight_pos j).le (abs_nonneg _))
      linarith [hM τ J]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine htail_lim.congr fun N ↦ ?_
    rw [norm_sub_rev]

theorem hasIsometricFatouSeqProperty : HasIsometricFatouSeqProperty toSeqLM := by
  refine ⟨hasFatouSeqProperty_of_bddAbove hasFinSpanSeq fun α ⟨M, hM⟩ ↦ ?_, fun hSpan x ↦ ?_⟩
  · refine ⟨⟨α, ⟨M, fun σ K ↦ ?_⟩⟩, rfl⟩
    let N : ℕ := (Finset.range K).sup σ + 1
    let s : LorentzSeq1 := ∑ k ∈ Finset.range N, α k • hasFinSpanSeq.unitVec k
    have hs_at (n : ℕ) : s.toSeq n = if n < N then α n else 0 := by
      rw [← toSeqLM_apply s n]; exact hasFinSpanSeq.apply_sum_unitVec α N n
    have hsum : ∑ j ∈ Finset.range K, lorentzWeight j * |α (σ j)| =
        ∑ j ∈ Finset.range K, lorentzWeight j * |s.toSeq (σ j)| :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hs_at (σ j), ite_eq_left (Nat.lt_succ_of_le (Finset.le_sup (f := σ) hj))]
    rw [hsum]
    exact ((s.summable_perm σ).sum_le_tsum (Finset.range K)
      (fun j _ ↦ mul_nonneg (weight_pos j).le (abs_nonneg _))).trans
      ((tsum_perm_le_normVal s σ).trans (by rw [← norm_def]; exact hM ⟨N, rfl⟩))
  · refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun N ↦ ?_⟩
    · rw [norm_def] at ha; obtain ⟨σ, hσ⟩ := exists_lt_of_lt_ciSup ha
      obtain ⟨K, hK⟩ := ((tendsto_order.1 (x.summable_perm σ).hasSum.tendsto_sum_nat).1 a hσ).exists
      refine eventually_atTop.2 ⟨(Finset.range K).sup σ + 1, fun N hN ↦ ?_⟩
      let s : LorentzSeq1 := ∑ k ∈ Finset.range N, x.toSeq k • hSpan.unitVec k
      have hs_at (n : ℕ) : s.toSeq n = if n < N then x.toSeq n else 0 := by
        rw [← toSeqLM_apply s n]; exact hSpan.apply_sum_unitVec x.toSeq N n
      have hsum : ∑ j ∈ Finset.range K, lorentzWeight j * |x.toSeq (σ j)| =
          ∑ j ∈ Finset.range K, lorentzWeight j * |s.toSeq (σ j)| :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [hs_at (σ j),
            ite_eq_left ((Nat.lt_succ_of_le (Finset.le_sup (f := σ) hj)).trans_le hN)]
      refine hK.trans_le (hsum ▸ ((s.summable_perm σ).sum_le_tsum (Finset.range K)
        (fun j _ ↦ mul_nonneg (weight_pos j).le (abs_nonneg _))).trans
        (tsum_perm_le_normVal s σ))
    · have hle_coord (n : ℕ) :
          |(∑ k ∈ Finset.range N, toSeqLM x k • hSpan.unitVec k).toSeq n| ≤ |x.toSeq n| := by
        rw [← toSeqLM_apply _ n, hSpan.apply_sum_unitVec]; split_ifs <;> simp
      refine lt_of_le_of_lt (isMonotoneSeqNorm.norm_le_of_forall_le fun n ↦ ?_) hb
      simpa only [Real.norm_eq_abs, toSeqLM_apply] using hle_coord n

instance instFactIsBKSpace : Fact (IsBKSpace toSeqLM) := ⟨isBKSpace⟩
instance instFactIsAKSpace : Fact (IsAKSpace toSeqLM) := ⟨isAKSpace⟩
instance instFactIsNormalSeqSpace : Fact (IsNormalSeqSpace toSeqLM) := ⟨isNormalSeqSpace⟩
instance instFactIsMonotoneSeqNorm : Fact (IsMonotoneSeqNorm toSeqLM) := ⟨isMonotoneSeqNorm⟩
instance instFactHasFinSpanSeq : Fact (HasFinSpanSeq toSeqLM) := ⟨hasFinSpanSeq⟩
instance instFactIsKSymmetricSeqNorm : Fact (IsKSymmetricSeqNorm toSeqLM) := ⟨isKSymmetricSeqNorm⟩
instance instFactIsSymmetricSeqSpace : Fact (IsSymmetricSeqSpace toSeqLM) := ⟨isSymmetricSeqSpace⟩

theorem isKoethePerfect : IsKoethePerfect toSeqLM :=
  isKoethePerfect_of_isometricFatou (ι := toSeqLM) hasIsometricFatouSeqProperty

instance instFactIsKoethePerfect : Fact (IsKoethePerfect toSeqLM) := ⟨isKoethePerfect⟩

theorem norm_eq_bidual (x : LorentzSeq1) :
    ‖x‖ = koetheDualNorm (koetheDualToSeqLM toSeqLM) (toSeqLM x) :=
  norm_eq_koetheDualNorm_bidual_of_isometricFatou (ι := toSeqLM) hasIsometricFatouSeqProperty x

private def ofPair (a b : ℝ) : LorentzSeq1 :=
  ⟨fun n ↦ if n = 0 then a else if n = 1 then b else 0,
    ⟨|a| + |b|, fun σ N ↦ by
      have hle : ∑ j ∈ Finset.range N, lorentzWeight j *
          |(if σ j = 0 then a else if σ j = 1 then b else 0)| ≤
          ∑ j ∈ Finset.range N, ((if σ j = 0 then |a| else 0) +
            (if σ j = 1 then |b| else 0)) :=
        Finset.sum_le_sum fun j _ ↦ by
          have hw : lorentzWeight j ≤ 1 :=
            (weight_anti (Nat.zero_le j)).trans_eq (by simp [lorentzWeight])
          by_cases h0 : σ j = 0 <;> by_cases h1 : σ j = 1
          · omega
          · simp [h0, mul_le_of_le_one_left (abs_nonneg a) hw]
          · simp [h1, mul_le_of_le_one_left (abs_nonneg b) hw]
          · simp [h0, h1]
      have hsingle (k : ℕ) (c : ℝ) :
          ∑ j ∈ Finset.range N, (if σ j = k then |c| else 0) ≤ |c| := by
        by_cases hm : σ.symm k ∈ Finset.range N
        · rw [Finset.sum_eq_single (σ.symm k)]; · simp
          · intro j _ hj; simp [show σ j ≠ k from fun h ↦ hj (σ.injective (by simpa using h))]
          · intro hmem; exact (hmem hm).elim
        · rw [Finset.sum_eq_zero]; · exact abs_nonneg _
          · intro j hj; simp [show σ j ≠ k from fun h ↦ hm (by simpa [← h] using hj)]
      exact hle.trans (by
        rw [Finset.sum_add_distrib]; exact add_le_add (hsingle 0 a) (hsingle 1 b))⟩⟩

@[simp] private theorem ofPair_apply (a b : ℝ) (n : ℕ) :
    (ofPair a b).toSeq n = if n = 0 then a else if n = 1 then b else 0 := (rfl)

private theorem norm_ofPair (a b : ℝ) :
    ‖ofPair a b‖ = max |a| |b| + (1 / 2 : ℝ) * min |a| |b| := by
  rw [norm_def]
  have htsum (σ : Equiv.Perm ℕ) :
      (∑' j, lorentzWeight j * |(ofPair a b).toSeq (σ j)|) =
        lorentzWeight (σ.symm 0) * |a| + lorentzWeight (σ.symm 1) * |b| := by
    have hne : σ.symm 0 ≠ σ.symm 1 := fun h ↦ absurd (σ.symm.injective h) (by norm_num)
    rw [tsum_eq_sum (s := ({σ.symm 0, σ.symm 1} : Finset ℕ))]
    · rw [Finset.sum_pair hne]; simp [ofPair_apply]
    · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h0 : σ j ≠ 0 := fun h ↦ hj.1 (σ.injective (by simpa using h))
      have h1 : σ j ≠ 1 := fun h ↦ hj.2 (σ.injective (by simpa using h))
      simp [ofPair_apply, h0, h1]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun σ ↦ ?_; rw [htsum σ]
    have hne : σ.symm 0 ≠ σ.symm 1 := fun h ↦ absurd (σ.symm.injective h) (by norm_num)
    have hmax := le_max_left |a| |b|; have hmax' := le_max_right |a| |b|
    have hmm := min_add_max |a| |b|
    rcases Nat.eq_zero_or_pos (σ.symm 0) with h0 | h0
    · have h1 : 1 ≤ σ.symm 1 := by omega
      have hw0 : lorentzWeight (σ.symm 0) = 1 := by simp [h0, lorentzWeight]
      have hw1 : lorentzWeight (σ.symm 1) ≤ 1 / 2 :=
        (weight_anti h1).trans_eq (by simp [lorentzWeight]; norm_num)
      nlinarith [abs_nonneg a, abs_nonneg b]
    · have hw0 : lorentzWeight (σ.symm 0) ≤ 1 / 2 :=
        (weight_anti h0).trans_eq (by simp [lorentzWeight]; norm_num)
      have hw1 : lorentzWeight (σ.symm 1) ≤ 1 :=
        (weight_anti (Nat.zero_le _)).trans_eq (by simp [lorentzWeight])
      nlinarith [abs_nonneg a, abs_nonneg b]
  · rcases le_total |a| |b| with hab | hba
    · have hle := tsum_perm_le_normVal (ofPair a b) (Equiv.swap 0 1)
      rw [htsum (Equiv.swap 0 1)] at hle
      have hw0 : lorentzWeight ((Equiv.swap 0 1).symm 0) = 1 / 2 := by
        simp [lorentzWeight]; norm_num
      have hw1 : lorentzWeight ((Equiv.swap 0 1).symm 1) = 1 := by simp [lorentzWeight]
      rw [hw0, hw1] at hle; rw [max_eq_right hab, min_eq_left hab]; linarith
    · have hle := tsum_perm_le_normVal (ofPair a b) (Equiv.refl ℕ)
      rw [htsum (Equiv.refl ℕ)] at hle
      have hw0 : lorentzWeight ((Equiv.refl ℕ).symm 0) = 1 := by simp [lorentzWeight]
      have hw1 : lorentzWeight ((Equiv.refl ℕ).symm 1) = 1 / 2 := by
        simp [lorentzWeight]; norm_num
      rw [hw0, hw1] at hle; rw [max_eq_left hba, min_eq_right hba]; linarith

end LorentzSeq1

/-- Counterexample to Theorem 3.7 on the Lorentz sequence space `LorentzSeq1` (`d(w, 1)` with
`w_j = 1 / (j + 1)`): although `LorentzSeq1` is a normal, symmetric, K-symmetric, perfect
BK-space with the isometric Fatou property and `‖x‖ = ‖ι x‖_{λ^{××}}`, the `2 × 2` matrix
`[[4, 2], [0, 2]]` has row-iterated norm `6` and column-iterated norm `11 / 2`. -/
theorem not_hasNormIterationProp_lorentzSeq1 :
    ¬ HasNormIterationProp LorentzSeq1.toSeqLM := by
  intro hnip
  let row0 := LorentzSeq1.ofPair 4 2; let row1 := LorentzSeq1.ofPair 0 2
  have hrow0 : ‖row0‖ = 5 := by rw [LorentzSeq1.norm_ofPair]; norm_num
  have hrow1 : ‖row1‖ = 2 := by rw [LorentzSeq1.norm_ofPair]; norm_num
  let α : StrongSeqSpace LorentzSeq1.toSeqLM LorentzSeq1 :=
    ⟨fun n ↦ if n = 0 then row0 else if n = 1 then row1 else 0,
      ⟨LorentzSeq1.ofPair 5 2, funext fun n ↦ by
        rcases n with _ | _ | n <;> simp [hrow0, hrow1]⟩⟩
  obtain ⟨_, αT, hαT_eq, hαT_norm⟩ := hnip α
  have hcol0 : αT.toSeq 0 = LorentzSeq1.ofPair 4 0 :=
    LorentzSeq1.isBKSpace.injective (funext fun n ↦ by
      rw [hαT_eq 0 n]; rcases n with _ | _ | n <;> simp [α, row0, row1])
  have hcol1 : αT.toSeq 1 = LorentzSeq1.ofPair 2 2 :=
    LorentzSeq1.isBKSpace.injective (funext fun n ↦ by
      rw [hαT_eq 1 n]; rcases n with _ | _ | n <;> simp [α, row0, row1])
  have hcol_ge (j : ℕ) (hj : 2 ≤ j) : αT.toSeq j = 0 :=
    LorentzSeq1.isBKSpace.injective (funext fun n ↦ by
      rw [hαT_eq j n]; have hj0 : j ≠ 0 := by omega
      have hj1 : j ≠ 1 := by omega
      rcases n with _ | _ | n <;> simp [α, row0, row1, hj0, hj1])
  have hn0 : ‖αT.toSeq 0‖ = 4 := by rw [hcol0, LorentzSeq1.norm_ofPair]; norm_num
  have hn1 : ‖αT.toSeq 1‖ = 3 := by rw [hcol1, LorentzSeq1.norm_ofPair]; norm_num
  have hαT_elem : αT.normElem = LorentzSeq1.ofPair 4 3 :=
    LorentzSeq1.isBKSpace.injective (funext fun j ↦ by
      rw [StrongSeqSpace.ι_normElem]; dsimp only
      rcases j with _ | _ | j
      · simp [hn0]
      · simp [hn1]
      · simp [hcol_ge (j + 1 + 1) (by omega)])
  have hα_elem : α.normElem = LorentzSeq1.ofPair 5 2 :=
    LorentzSeq1.isBKSpace.injective (funext fun n ↦ by
      rw [StrongSeqSpace.ι_normElem]; dsimp only
      rcases n with _ | _ | n <;> simp [α, hrow0, hrow1])
  rw [hαT_elem, hα_elem, LorentzSeq1.norm_ofPair, LorentzSeq1.norm_ofPair] at hαT_norm
  norm_num at hαT_norm

end Counterexamples

end Papers.arxiv_2405_16846
