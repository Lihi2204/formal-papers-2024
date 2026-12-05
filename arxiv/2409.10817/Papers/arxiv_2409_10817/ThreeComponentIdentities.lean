module

public import Papers.arxiv_2409_10817.MomentParaproduct

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Section 3 Decomposition Identities (`arXiv:2409.10817v1`, Section 3)

This module proves the four algebraic and distributional reorganization identities in the proof of
Theorem 1.1(2) (`main.tex` lines 632–681) of Masato Hoshino's *"A note on the Taylor estimates
of iterated paraproducts"* (`arXiv:2409.10817v1`):

* `sum_iteratedProd_F3_add_F2_eq`: decomposition of $((f \prec g) \prec h)^j$ and its sum as
  $\sum_{|k| < \alpha} f_{124}^{(k)} + f_{34}$.
* `sum_DFunc_F3_add_DFunc_F2_eq_DTwoFunc`: distributional identity (`main.tex` lines 661–667)
  $\sum_{|k| < \alpha} D_{12}^{(k), \ell} + D_3^\ell = D^\ell(f, g)$ for $|\ell| < \alpha + \beta$.
* `iteratedRemainder_F3_one_three_eq`: identification of $\Omega_{24}^{(k)}$ with
  $\Omega_k^{\beta, \gamma}(g, h)$ (`main.tex` lines 670–680).
* `omegaThree_eq_sum_iteratedRemainder`: full decomposition
  $\Omega^{\alpha, \beta, \gamma}(f, g, h) = \sum_{|k| < \alpha} \Omega_{124}^{(k)} + \Omega_{34}$.
-/

@[expose] public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section Section3Identities

variable {d : ℕ}

private theorem dyadicSum_summable_of_isDyadicBlockSeq {R s : ℝ} (hs : 0 < s)
    {u : ℕ → CoordinateSpace d → ℂ} (hu : IsDyadicBlockSeq R s ∞ ∞ u) (y : CoordinateSpace d) :
    Summable (fun j : ℕ ↦ u j y) := by
  have hr : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs)
  refine ((summable_geometric_of_lt_one (by positivity) hr).mul_left
    (dyadicNorm s ∞ ∞ u)).of_norm_bounded fun j ↦ ?_
  refine (norm_dyadicBlock_le hu j y).trans_eq ?_
  rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-s) (j : ℝ), mul_neg, mul_comm]

/-- Pointwise and dyadic-sum decomposition of $((f \prec g) \prec h)$ into
$\sum_{|k| < \alpha} (\partial^k f, \Delta^k g, h) + (R, h)$. -/
theorem sum_iteratedProd_F3_add_F2_eq {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hα_not : ∀ n : ℕ, α ≠ n) (hβ_not : ∀ n : ℕ, β ≠ n)
    (hαβ_not : ∀ n : ℕ, α + β ≠ n)
    {f g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (hh : MemLPBesov χ ϱ γ ∞ ∞ h) :
    let fSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose
    let hSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hh).choose
    let gRep := besovRep hLP hβ hg
    let rSeq := remainderBlockSeq hLP hα hf hg hβ
    let hfg : MemLPBesov χ ϱ β ∞ ∞ (bonyParaproduct χ ϱ f g) :=
      ((bonyParaproduct_memLPBesov_of_pos hLP hα).choose_spec.2 hf hg).2.1
    let hfgh : MemLPBesov χ ϱ γ ∞ ∞ (bonyParaproduct χ ϱ (bonyParaproduct χ ϱ f g) h) :=
      ((bonyParaproduct_memLPBesov_of_pos hLP hβ).choose_spec.2 hfg hh).2.1
    let fgSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hfg).choose
    let F3 (k : MultiIndex d) :=
      tripleSeq (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep) hSeq
    let F2 := pairSeq rSeq hSeq
    (∀ (j : ℕ) (x : CoordinateSpace d),
      (∑ k ∈ multiIndexLt d α, iteratedProd 1 (F3 k) 0 3 j x) + iteratedProd 1 F2 0 2 j x =
        (∑ i ∈ Finset.range (j - 1), fgSeq i x) * hSeq j x) ∧
    (∀ y : CoordinateSpace d,
      besovRep hLP hγ hfgh y =
        (∑ k ∈ multiIndexLt d α, dyadicSum (iteratedProd 1 (F3 k) 0 3) y) +
          dyadicSum (iteratedProd 1 F2 0 2) y) := by
  intro fSeq hSeq gRep rSeq hfg hfgh fgSeq F3 F2
  have hblk_eq : ∀ (j : ℕ) (x : CoordinateSpace d),
      (∑ k ∈ multiIndexLt d α, iteratedProd 1 (F3 k) 0 3 j x) + iteratedProd 1 F2 0 2 j x =
        (∑ i ∈ Finset.range (j - 1), fgSeq i x) * hSeq j x := by
    intro j x
    have hF3_3 : ∀ k : MultiIndex d,
        iteratedProd 1 (F3 k) 0 3 j x =
          partialSumLt 1 (iteratedProd 1 (F3 k) 0 2) j x * hSeq j x := fun k ↦ by
      rw [iteratedProd_succ 1 (F3 k) (by decide : 0 < 2), bpairProd_apply]
      rfl
    have hF2_2 : iteratedProd 1 F2 0 2 j x = partialSumLt 1 rSeq j x * hSeq j x := by
      rw [iteratedProd_def, show (2 - 0 - 1 : ℕ) = 1 by decide,
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : 0 < 2)),
        iteratedProdLen_succ, iteratedProdLen_zero, bpairProd_apply]
      rfl
    have hF3_2 : ∀ (k : MultiIndex d) (i : ℕ) (z : CoordinateSpace d),
        iteratedProd 1 (F3 k) 0 2 i z =
          bpairProd 1 (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep) i z := fun k i z ↦ by
      rw [iteratedProd_def, show (2 - 0 - 1 : ℕ) = 1 by decide,
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : 0 < 2)),
        iteratedProdLen_succ, iteratedProdLen_zero]
      rfl
    simp_rw [hF3_3, hF2_2, ← Finset.sum_mul, ← add_mul, partialSumLt_apply]
    congr 1
    simp_rw [hF3_2]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [rSeq]
    rw [remainderBlockSeq_apply]
    exact add_sub_cancel _ _
  refine ⟨hblk_eq, fun y ↦ ?_⟩
  have hfSeq := isDyadicBlockSeq_lpSmoothSeq hLP hf (memLPBesov_iff.1 hf).choose_spec.1
  have hhSeq := isDyadicBlockSeq_lpSmoothSeq hLP hh (memLPBesov_iff.1 hh).choose_spec.1
  obtain ⟨_, _, hrem_bd⟩ := isDyadicBlockSeq_remainderBlockSeq hLP hα hβ hα_not hβ_not hαβ_not
  have hrSeq := (hrem_bd hf hg).1
  have hF3_seq : ∀ k ∈ multiIndexLt d α,
      IsDyadicBlockSeq (4 : ℝ) γ ∞ ∞ (iteratedProd 1 (F3 k) 0 3) := fun k hk ↦ by
    have hak : 0 < α - k.degree := sub_pos.2 (mem_multiIndexLt_iff.1 hk)
    have hαt : ∀ i ∈ Finset.Ico 0 3, 0 < tripleSeq (α - k.degree) (β + k.degree) γ i :=
      fun i hi ↦ by
        have := Finset.mem_Ico.1 hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact hak
        · exact add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
        · exact hγ
    have hf_t : ∀ i ∈ Finset.Ico 0 3,
        IsDyadicBlockSeq (tripleSeq (4 / 3 : ℝ) (4 / 3 : ℝ) (4 / 3 : ℝ) i)
          (tripleSeq (α - k.degree) (β + k.degree) γ i) ∞ ∞ (F3 k i) := fun i hi ↦ by
      have := Finset.mem_Ico.1 hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact (isDyadicBlockSeq_partialDerivSeq k hfSeq.1).1
      · exact ((isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose_spec.2 hg).1
      · exact hhSeq.1
    have hp := (isDyadicBlockSeq_iteratedProd 1 (by decide : 0 < 3) hαt hf_t).1
    have hR : ∑ i ∈ Finset.Ico 0 3, tripleSeq (4 / 3 : ℝ) (4 / 3 : ℝ) (4 / 3 : ℝ) i = 4 := by
      rw [show Finset.Ico 0 3 = {0, 1, 2} from rfl, Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)]
      simp only [tripleSeq_zero, tripleSeq_one, tripleSeq_two]
      norm_num
    rw [hR, tripleSeq_two] at hp
    exact hp
  have hF2_seq : IsDyadicBlockSeq (4 : ℝ) γ ∞ ∞ (iteratedProd 1 F2 0 2) := by
    have hαp : ∀ i ∈ Finset.Ico 0 2, 0 < pairSeq (α + β) γ i := fun i hi ↦ by
      have := Finset.mem_Ico.1 hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact add_pos hα hβ; exact hγ]
    have hf_p : ∀ i ∈ Finset.Ico 0 2,
        IsDyadicBlockSeq (pairSeq (8 / 3 : ℝ) (4 / 3 : ℝ) i) (pairSeq (α + β) γ i) ∞ ∞
          (F2 i) := fun i hi ↦ by
      have := Finset.mem_Ico.1 hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hrSeq; exact hhSeq.1]
    have hp := (isDyadicBlockSeq_iteratedProd 1 (by decide : 0 < 2) hαp hf_p).1
    have hR : ∑ i ∈ Finset.Ico 0 2, pairSeq (8 / 3 : ℝ) (4 / 3 : ℝ) i = 4 := by
      rw [show Finset.Ico 0 2 = {0, 1} from rfl, Finset.sum_pair (by decide)]
      simp only [pairSeq_zero, pairSeq_one]
      norm_num
    rw [hR, pairSeq_one] at hp
    exact hp
  let w : ℕ → CoordinateSpace d → ℂ :=
    fun j x ↦ (∑ i ∈ Finset.range (j - 1), fgSeq i x) * hSeq j x
  obtain ⟨hw, hfgh_eq⟩ := bonyParaproduct_toDistr_eq_dyadicSum hLP hβ hγ hfg hh
    (memLPBesov_iff.1 hfg).choose_spec.1 (memLPBesov_iff.1 hh).choose_spec.1
  have hrep_fgh : dyadicSum w = besovRep hLP hγ hfgh := by
    refine besovRep_eq_of_memLp hLP hγ hfgh
      (contDiff_dyadicSum hγ hw (m := 0) (by simpa using hγ)).continuous
      (memLp_dyadicSum hγ hw) ?_
    rw [← hfgh_eq]
    congr 1
    exact Lp.ext ((memLp_dyadicSum hγ hw).coeFn_toLp.trans (dyadicSumLp_ae_eq hγ hw).symm)
  rw [← hrep_fgh, dyadicSum_apply]
  have hsum_F3 : ∀ k ∈ multiIndexLt d α, Summable (fun j : ℕ ↦ iteratedProd 1 (F3 k) 0 3 j y) :=
    fun k hk ↦ dyadicSum_summable_of_isDyadicBlockSeq hγ (hF3_seq k hk) y
  have hsum_F2 : Summable (fun j : ℕ ↦ iteratedProd 1 F2 0 2 j y) :=
    dyadicSum_summable_of_isDyadicBlockSeq hγ hF2_seq y
  have hsum_s : Summable (fun j : ℕ ↦ ∑ k ∈ multiIndexLt d α, iteratedProd 1 (F3 k) 0 3 j y) :=
    summable_sum hsum_F3
  have hw_fun : (fun j : ℕ ↦ w j y) = fun j : ℕ ↦
      (∑ k ∈ multiIndexLt d α, iteratedProd 1 (F3 k) 0 3 j y) + iteratedProd 1 F2 0 2 j y :=
    funext fun j ↦ (hblk_eq j y).symm
  rw [hw_fun, hsum_s.tsum_add hsum_F2]
  simp_rw [dyadicSum_apply]
  rw [Summable.tsum_finsetSum hsum_F3]

private theorem iteratedProd_pair_eq {F : ℕ → ℕ → CoordinateSpace d → ℂ} (j : ℕ) :
    iteratedProd 1 F 0 2 j = bpairProd 1 (F 0) (F 1) j := by
  ext x
  rw [iteratedProd_def, show (2 - 0 - 1 : ℕ) = 1 by decide,
    ite_eq_left_of_eq_true _ _ (eq_true (by decide : 0 < 2)),
    iteratedProdLen_succ, iteratedProdLen_zero]

private theorem DFunc_F3_zero_eq_DTwoFunc {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f g : 𝓢'(CoordinateSpace d, ℂ)} (hf : MemLPBesov χ ϱ α ∞ ∞ f)
    (hg : MemLPBesov χ ϱ β ∞ ∞ g) (hSeq : ℕ → CoordinateSpace d → ℂ) (γ : ℝ)
    (ℓ : MultiIndex d) (x : CoordinateSpace d) :
    let fSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose
    let gRep := besovRep hLP hβ hg
    let F3_0 := tripleSeq (partialDerivSeq 0 fSeq) (momentBlockSeq hLP 0 gRep) hSeq
    let α3_0 := tripleSeq (α - (0 : MultiIndex d).degree) (β + (0 : MultiIndex d).degree) γ
    DFunc 1 F3_0 α3_0 0 2 ℓ x = DTwoFunc hLP hf hg ℓ x := by
  intro fSeq gRep F3_0 α3_0
  let gSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hg).choose
  have hfSeq := isDyadicBlockSeq_lpSmoothSeq hLP hf (memLPBesov_iff.1 hf).choose_spec.1
  have hgSeq := isDyadicBlockSeq_lpSmoothSeq hLP hg (memLPBesov_iff.1 hg).choose_spec.1
  have hF0 : F3_0 0 = fSeq := funext fun j ↦ by
    change partialDeriv 0 (fSeq j) = fSeq j
    rw [partialDeriv_zero]
  have hF1 : F3_0 1 = gSeq := funext fun j ↦
    momentBlockSeq_zero_eq_lpSmoothSeq hLP hβ hg (memLPBesov_iff.1 hg).choose_spec.1 j
  have hα0 : α3_0 0 = α := by simp [α3_0]
  have hα1 : α3_0 1 = β := by simp [α3_0]
  have hprod : iteratedProd 1 F3_0 0 2 = iteratedProd 1 (pairSeq fSeq gSeq) 0 2 := by
    ext j z
    rw [iteratedProd_pair_eq, iteratedProd_pair_eq, hF0, hF1]
    rfl
  rw [DFunc_def, DTwoFunc_def, DFunc_def]
  refine tsum_congr fun j ↦ ?_
  rw [DSeq_eq 1 F3_0 α3_0 (by decide : 0 + 1 < 2) ℓ j x,
    DSeq_eq 1 (pairSeq fSeq gSeq) (pairSeq α β) (by decide : 0 + 1 < 2) ℓ j x,
    show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton, Finset.sum_singleton, hprod,
    alphaSum_singleton, alphaSum_singleton, alphaSum_singleton, alphaSum_singleton,
    hα0, hα1, pairSeq_zero, pairSeq_one]
  congr 1
  refine Finset.sum_congr rfl fun ℓ₁ hℓ₁ ↦ ?_
  have hℓ₁_lt : (ℓ₁.degree : ℝ) < α := (Finset.mem_filter.1 hℓ₁).2.1
  have hseq0 : IsDyadicBlockSeq (4 / 3 : ℝ) (α3_0 0) ∞ ∞ (F3_0 0) := by
    rw [hα0, hF0]; exact hfSeq.1
  have hp0 : IsDyadicBlockSeq (4 / 3 : ℝ) (pairSeq α β 0) ∞ ∞ (pairSeq fSeq gSeq 0) := hfSeq.1
  rw [DFunc_singleton_eq (d := d) 1 (R := fun _ ↦ (4 / 3 : ℝ)) (α := α3_0) (a := 0)
      (by rw [hα0]; exact hα) (f := F3_0) hseq0 (by rw [hα0]; exact hℓ₁_lt) x,
    DFunc_singleton_eq (d := d) 1 (R := fun _ ↦ (4 / 3 : ℝ)) (α := pairSeq α β) (a := 0)
      hα (f := pairSeq fSeq gSeq) hp0 hℓ₁_lt x,
    DSeq_singleton, DSeq_singleton, hF0, hF1, pairSeq_zero, pairSeq_one]

private theorem DFunc_F3_of_ne_zero_toDistr_eq {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hα_not : ∀ n : ℕ, α ≠ n) (hβ_not : ∀ n : ℕ, β ≠ n)
    (hαβ_not : ∀ n : ℕ, α + β ≠ n)
    {f g : 𝓢'(CoordinateSpace d, ℂ)} (hf : MemLPBesov χ ϱ α ∞ ∞ f)
    (hg : MemLPBesov χ ϱ β ∞ ∞ g) (hSeq : ℕ → CoordinateSpace d → ℂ) (γ : ℝ)
    {k ℓ : MultiIndex d} (hk_ne : k ≠ 0) (hk_mem : k ∈ multiIndexLt d α)
    (hℓ : (ℓ.degree : ℝ) < α + β)
    (hw : IsDyadicBlockSeq (8 / 3) (β + k.degree) ∞ ∞
      (iteratedProd 1 (tripleSeq (partialDerivSeq k (lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose))
        (momentBlockSeq hLP k (besovRep hLP hβ hg)) hSeq) 0 2))
    (hmem_D : MemLp (DFunc 1 (tripleSeq (partialDerivSeq k
        (lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose))
        (momentBlockSeq hLP k (besovRep hLP hβ hg)) hSeq)
      (tripleSeq (α - k.degree) (β + k.degree) γ) 0 2 ℓ) ∞ volume) :
    let fSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose
    let gRep := besovRep hLP hβ hg
    let F3_k := tripleSeq (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep) hSeq
    let α3_k := tripleSeq (α - k.degree) (β + k.degree) γ
    (hmem_D.toLp (DFunc 1 F3_k α3_k 0 2 ℓ) : 𝓢'(CoordinateSpace d, ℂ)) =
      partialDerivDistr ℓ
        ((dyadicSumLp (add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)) hw :
          Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) := by
  intro fSeq gRep F3_k α3_k
  have hak : 0 < α - k.degree := sub_pos.2 (mem_multiIndexLt_iff.1 hk_mem)
  have hβk : 0 < β + k.degree := add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
  have hfSeq := isDyadicBlockSeq_lpSmoothSeq hLP hf (memLPBesov_iff.1 hf).choose_spec.1
  have hpd_f := isDyadicBlockSeq_partialDerivSeq k hfSeq.1
  have hm_g := (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose_spec.2 hg
  have hR : ∀ i ∈ Finset.Ico 0 2, (0 : ℝ) < pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ) i := fun i _ ↦ by
    rw [pairSeq_def]; split_ifs <;> norm_num
  have hαp : ∀ i ∈ Finset.Ico 0 2, 0 < α3_k i := fun i hi ↦ by
    have := Finset.mem_Ico.1 hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hak; exact hβk]
  have hNI : IsNonIntInterval α3_k 0 2 := by
    intro a b ha0 hab hb0 n heq
    rcases (by omega : a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 2) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [alphaSum_singleton] at heq
      exact hα_not (n + k.degree) (by simp only [α3_k, tripleSeq_zero] at heq; push_cast; linarith)
    · rw [alphaSum_def, show Finset.Ico 0 2 = {0, 1} from rfl, Finset.sum_pair (by decide)] at heq
      simp only [α3_k, tripleSeq_zero, tripleSeq_one] at heq
      exact hαβ_not n (by linarith)
    · rw [alphaSum_singleton] at heq
      simp only [α3_k, tripleSeq_one] at heq
      have hkn : k.degree < n := by
        have : (k.degree : ℝ) < (n : ℝ) := by linarith
        exact_mod_cast this
      exact hβ_not (n - k.degree) (by rw [Nat.cast_sub hkn.le]; linarith)
  have hseq : ∀ i ∈ Finset.Ico 0 2,
      IsDyadicBlockSeq (pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ) i) (α3_k i) ∞ ∞ (F3_k i) := fun i hi ↦ by
    have := Finset.mem_Ico.1 hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hpd_f.1; exact hm_g.1]
  have hsum02 : alphaSum α3_k 0 2 = α + β := by
    rw [alphaSum_def, show Finset.Ico 0 2 = {0, 1} from rfl, Finset.sum_pair (by decide)]
    simp only [α3_k, tripleSeq_zero, tripleSeq_one]; ring
  obtain ⟨C₀, θ, hC₀, hθ, hDF⟩ :=
    DFunc_continuous_and_bound (d := d) 1 le_rfl (by decide) le_rfl hR hαp hNI (by rwa [hsum02])
  have hDF_spec := hDF hseq
  have hcont_Dseq (j : ℕ) : Continuous (DSeq 1 F3_k α3_k 0 2 ℓ j) := by
    refine continuous_DSeq 1 α3_k (fun i hi m ↦ ?_) (fun a' b' k' ha0 hab hb0 _ hk' ↦ ?_)
      1 0 2 ℓ j le_rfl (by decide) le_rfl rfl le_rfl
    · have := Finset.mem_Ico.1 hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact hpd_f.1.2.1 m
      · exact hm_g.1.2.1 m
    · exact ((DFunc_continuous_and_bound (d := d) 1 ha0 hab hb0 hR hαp hNI hk').choose_spec
        |>.choose_spec.2.2 (fun i hi ↦ hseq i (Finset.Ico_subset_Ico ha0 hb0 hi))).2.2.1
  let B₀ : ℝ := C₀ * ∏ i ∈ Finset.Ico 0 2, dyadicNorm (α3_k i) ∞ ∞ (F3_k i)
  have hB₀ : 0 ≤ B₀ := mul_nonneg hC₀ (Finset.prod_nonneg fun _ _ ↦ dyadicNorm_nonneg _ _ _ _)
  have hmem_Dseq (j : ℕ) : MemLp (DSeq 1 F3_k α3_k 0 2 ℓ j) ∞ volume :=
    memLp_top_of_bound (hcont_Dseq j).aestronglyMeasurable (B₀ * (2 : ℝ) ^ (-((j : ℝ) * θ)))
      (.of_forall (hDF_spec.1 j))
  have hr : (2 : ℝ) ^ (-θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθ)
  have hD_lim : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
      (((hmem_Dseq j).toLp (DSeq 1 F3_k α3_k 0 2 ℓ j) :
        Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 (hmem_D.toLp (DFunc 1 F3_k α3_k 0 2 ℓ) : 𝓢'(CoordinateSpace d, ℂ))) :=
    tendsto_sum_memLp_toDistr hB₀ (by positivity) hr hcont_Dseq
      (fun j x ↦ (hDF_spec.1 j x).trans_eq (by
        rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-θ) (j : ℝ), mul_neg, mul_comm]))
      (fun x ↦ (hDF_spec.2.1 x).hasSum) hmem_Dseq hmem_D
  have hpd_w := isDyadicBlockSeq_partialDerivSeq ℓ hw
  have hlim_pd : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
      ((dyadicBlockLp hpd_w.1 j : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
        𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 (partialDerivDistr ℓ
        ((dyadicSumLp hβk hw : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
          𝓢'(CoordinateSpace d, ℂ)))) :=
    tendsto_sum_partialDerivSeq_toDistr hβk hw ℓ
  let S := (MultiIndex.iicFinset ℓ).filter
    (fun ℓ₁ ↦ (ℓ₁.degree : ℝ) < α - k.degree ∧ β + k.degree ≤ ((ℓ - ℓ₁).degree : ℝ))
  have hDF01_eq (ℓ₁ : MultiIndex d) (hℓ₁ : (ℓ₁.degree : ℝ) < α - k.degree) :
      DFunc 1 F3_k α3_k 0 1 ℓ₁ = partialDeriv ℓ₁ (dyadicSum (partialDerivSeq k fSeq)) := by
    ext x
    exact DFunc_singleton_eq (d := d) 1 (R := pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ)) (α := α3_k)
      (a := 0) hak (f := F3_k) (hseq 0 (by decide)) hℓ₁ x
  have hDF01_mem (ℓ₁ : MultiIndex d) (hℓ₁ : (ℓ₁.degree : ℝ) < α - k.degree) :
      MemLp (DFunc 1 F3_k α3_k 0 1 ℓ₁) ∞ (volume : Measure (CoordinateSpace d)) := by
    rw [hDF01_eq ℓ₁ hℓ₁]
    exact memLp_top_of_bound
      ((contDiff_partialDeriv_of_le (m := (0 : ℕ∞))
        (contDiff_dyadicSum hak hpd_f.1 (m := ℓ₁.degree) hℓ₁) ℓ₁
        (le_of_eq (zero_add _))).continuous).aestronglyMeasurable
      ((1 - (2 : ℝ) ^ (-(α - k.degree - ℓ₁.degree)))⁻¹ *
        (bernsteinConst d ℓ₁ * (4 / 3 : ℝ) ^ ℓ₁.degree) *
          dyadicNorm (α - k.degree) ∞ ∞ (partialDerivSeq k fSeq))
      (.of_forall (norm_partialDeriv_dyadicSum_le hak hpd_f.1 hℓ₁))
  have hpd_m_seq := fun (k₂ : MultiIndex d) ↦ isDyadicBlockSeq_partialDerivSeq k₂ hm_g.1
  have hlim_term (ℓ₁ : MultiIndex d) (hℓ₁S : ℓ₁ ∈ S) :
      Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        (MultiIndex.choose ℓ ℓ₁ : ℂ) •
          distrMul ((hDF01_mem ℓ₁ (Finset.mem_filter.1 hℓ₁S).2.1).toLp (DFunc 1 F3_k α3_k 0 1 ℓ₁) :
              𝓢'(CoordinateSpace d, ℂ))
            (((memLp_dyadicBlock (hpd_m_seq (ℓ - ℓ₁)).1 j).toLp
                (partialDeriv (ℓ - ℓ₁) (momentBlockSeq hLP k gRep j)) :
              Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 0) := by
    have hℓ₁_le := MultiIndex.mem_iicFinset_iff.1 (Finset.mem_filter.1 hℓ₁S).1
    have hℓ₁_lt := (Finset.mem_filter.1 hℓ₁S).2.1
    have hk₁ : ((k + ℓ₁).degree : ℝ) < α := by
      rw [MultiIndex.degree_add]; push_cast; linarith
    have hℓ_sum : ((ℓ₁ + (ℓ - ℓ₁)).degree : ℝ) < α + β := by
      rw [add_comm ℓ₁ (ℓ - ℓ₁), MultiIndex.sub_add_cancel hℓ₁_le]; exact hℓ
    have hvan0 := tendsto_sum_dyadicMul_momentBlock_zero hLP hα hβ hk_ne hk₁ hℓ_sum hf hg
      (hDF01_eq ℓ₁ hℓ₁_lt) (hDF01_mem ℓ₁ hℓ₁_lt)
      (fun j ↦ memLp_dyadicBlock (hpd_m_seq (ℓ - ℓ₁)).1 j)
    rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
    intro φ
    have hφ := (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1 hvan0 φ).const_mul
      (MultiIndex.choose ℓ ℓ₁ : ℂ)
    rw [zero_apply, mul_zero] at hφ
    refine hφ.congr fun N ↦ ?_
    simp [Finset.mul_sum]
    rfl
  let termD01 : MultiIndex d → 𝓢'(CoordinateSpace d, ℂ) := fun ℓ₁ ↦
    if h1 : (ℓ₁.degree : ℝ) < α - k.degree then
      ((hDF01_mem ℓ₁ h1).toLp (DFunc 1 F3_k α3_k 0 1 ℓ₁) : 𝓢'(CoordinateSpace d, ℂ))
    else 0
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ ℓ₁ ∈ S, ∑ j ∈ Finset.range N,
      (MultiIndex.choose ℓ ℓ₁ : ℂ) •
        distrMul (termD01 ℓ₁)
          (((memLp_dyadicBlock (hpd_m_seq (ℓ - ℓ₁)).1 j).toLp
              (partialDeriv (ℓ - ℓ₁) (momentBlockSeq hLP k gRep j)) :
            Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 0) := by
    suffices h : ∀ T ⊆ S, Tendsto (fun N : ℕ ↦ ∑ ℓ₁ ∈ T, ∑ j ∈ Finset.range N,
        (MultiIndex.choose ℓ ℓ₁ : ℂ) •
          distrMul (termD01 ℓ₁)
            (((memLp_dyadicBlock (hpd_m_seq (ℓ - ℓ₁)).1 j).toLp
                (partialDeriv (ℓ - ℓ₁) (momentBlockSeq hLP k gRep j)) :
              Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)))
        atTop (𝓝 0) from h S Finset.Subset.rfl
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hsub
      simp_rw [Finset.sum_insert ha]
      have haS := hsub (Finset.mem_insert_self a s)
      have ha_t := hlim_term a haS
      have hterm_a : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
          (MultiIndex.choose ℓ a : ℂ) •
            distrMul (termD01 a)
              (((memLp_dyadicBlock (hpd_m_seq (ℓ - a)).1 j).toLp
                  (partialDeriv (ℓ - a) (momentBlockSeq hLP k gRep j)) :
                Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)))
          atTop (𝓝 0) := ha_t.congr fun N ↦ by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [termD01]
        rw [dite_eq_left (Finset.mem_filter.1 haS).2.1]
      simpa only [add_zero] using
        hterm_a.add (ih fun b hb ↦ hsub (Finset.mem_insert_of_mem hb))
  have hlim_rhs : Tendsto (fun N : ℕ ↦
      ∑ j ∈ Finset.range N, ((dyadicBlockLp hpd_w.1 j :
          Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) -
        ∑ ℓ₁ ∈ S, ∑ j ∈ Finset.range N, (MultiIndex.choose ℓ ℓ₁ : ℂ) •
          distrMul (termD01 ℓ₁)
            (((memLp_dyadicBlock (hpd_m_seq (ℓ - ℓ₁)).1 j).toLp
                (partialDeriv (ℓ - ℓ₁) (momentBlockSeq hLP k gRep j)) :
              Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 (partialDerivDistr ℓ
        ((dyadicSumLp hβk hw : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
          𝓢'(CoordinateSpace d, ℂ)))) := by
    simpa only [sub_zero] using hlim_pd.sub hsum_lim
  have hseq_eq (N : ℕ) :
      (∑ j ∈ Finset.range N,
        (((hmem_Dseq j).toLp (DSeq 1 F3_k α3_k 0 2 ℓ j) :
          Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ))) =
      ∑ j ∈ Finset.range N, ((dyadicBlockLp hpd_w.1 j :
          Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) -
        ∑ ℓ₁ ∈ S, ∑ j ∈ Finset.range N, (MultiIndex.choose ℓ ℓ₁ : ℂ) •
          distrMul (termD01 ℓ₁)
            (((memLp_dyadicBlock (hpd_m_seq (ℓ - ℓ₁)).1 j).toLp
                (partialDeriv (ℓ - ℓ₁) (momentBlockSeq hLP k gRep j)) :
              Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let hmem_m (k₂ : MultiIndex d) :
        MemLp (partialDeriv k₂ (momentBlockSeq hLP k gRep j)) ∞
          (volume : Measure (CoordinateSpace d)) :=
      memLp_dyadicBlock (hpd_m_seq k₂).1 j
    let hmem_w :
        MemLp (partialDeriv ℓ (iteratedProd 1 F3_k 0 2 j)) ∞
          (volume : Measure (CoordinateSpace d)) :=
      memLp_dyadicBlock hpd_w.1 j
    let termLp : MultiIndex d → Lp ℂ ∞ (volume : Measure (CoordinateSpace d)) := fun ℓ₁ ↦
      if hℓ₁ : (ℓ₁.degree : ℝ) < α - k.degree then
        (MultiIndex.choose ℓ ℓ₁ : ℂ) •
          (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ ∞ ∞
            ((hDF01_mem ℓ₁ hℓ₁).toLp (DFunc 1 F3_k α3_k 0 1 ℓ₁))
            ((hmem_m (ℓ - ℓ₁)).toLp (partialDeriv (ℓ - ℓ₁) (momentBlockSeq hLP k gRep j)))
      else 0
    have hsum_term :
        ∑ ℓ₁ ∈ S, (MultiIndex.choose ℓ ℓ₁ : ℂ) •
          distrMul (termD01 ℓ₁)
            (((hmem_m (ℓ - ℓ₁)).toLp
                (partialDeriv (ℓ - ℓ₁) (momentBlockSeq hLP k gRep j)) :
              Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) =
          ((∑ ℓ₁ ∈ S, termLp ℓ₁ : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
            𝓢'(CoordinateSpace d, ℂ)) := by
      rw [Lp.toTemperedDistribution_sum]
      refine Finset.sum_congr rfl fun ℓ₁ hℓ₁S ↦ ?_
      have hℓ₁_lt := (Finset.mem_filter.1 hℓ₁S).2.1
      dsimp only [termD01]
      rw [dite_eq_left hℓ₁_lt, distrMul_eq_holderL (p₁ := ∞) (p₂ := ∞) (p := ∞) rfl rfl,
        ← Lp.toTemperedDistribution_smul]
      congr 1
      dsimp only [termLp]
      rw [dite_eq_left hℓ₁_lt]
    have hdiff_lp : ∑ ℓ₁ ∈ S, termLp ℓ₁ =
        hmem_w.toLp (partialDeriv ℓ (iteratedProd 1 F3_k 0 2 j)) -
          (hmem_Dseq j).toLp (DSeq 1 F3_k α3_k 0 2 ℓ j) := by
      refine Lp.ext ?_
      have hae_t : ∀ᵐ x ∂volume, ∀ ℓ₁ ∈ S,
          (termLp ℓ₁ : CoordinateSpace d → ℂ) x =
            (MultiIndex.choose ℓ ℓ₁ : ℂ) *
              (DFunc 1 F3_k α3_k 0 1 ℓ₁ x *
                partialDeriv (ℓ - ℓ₁) (momentBlockSeq hLP k gRep j) x) := by
        rw [ae_all_iff]
        intro ℓ₁
        by_cases hℓ₁ : (ℓ₁.degree : ℝ) < α - k.degree
        · filter_upwards [Lp.coeFn_smul (MultiIndex.choose ℓ ℓ₁ : ℂ)
              ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ ∞ ∞
                ((hDF01_mem ℓ₁ hℓ₁).toLp (DFunc 1 F3_k α3_k 0 1 ℓ₁))
                ((hmem_m (ℓ - ℓ₁)).toLp
                  (partialDeriv (ℓ - ℓ₁) (momentBlockSeq hLP k gRep j)))),
            (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := ∞)
              ((hDF01_mem ℓ₁ hℓ₁).toLp (DFunc 1 F3_k α3_k 0 1 ℓ₁))
              ((hmem_m (ℓ - ℓ₁)).toLp (partialDeriv (ℓ - ℓ₁) (momentBlockSeq hLP k gRep j))),
            (hDF01_mem ℓ₁ hℓ₁).coeFn_toLp, (hmem_m (ℓ - ℓ₁)).coeFn_toLp] with
            x hsmul hhold h1 h2 _
          dsimp only [termLp, ContinuousLinearMap.mul_apply'] at hsmul hhold ⊢
          rw [dite_eq_left hℓ₁, hsmul, Pi.smul_apply,
            ContinuousLinearMap.holderL_apply_apply, hhold, h1, h2, smul_eq_mul]
        · exact .of_forall fun x hx ↦ absurd (Finset.mem_filter.1 hx).2.1 hℓ₁
      filter_upwards [coeFn_lp_finsetSum_multiIndex S termLp, hae_t,
        Lp.coeFn_sub
          (hmem_w.toLp (partialDeriv ℓ (iteratedProd 1 F3_k 0 2 j)))
          ((hmem_Dseq j).toLp (DSeq 1 F3_k α3_k 0 2 ℓ j)),
        hmem_w.coeFn_toLp, (hmem_Dseq j).coeFn_toLp] with
        x hsum_x htx hsub hpdx hDx
      rw [hsum_x, Finset.sum_congr rfl fun ℓ₁ hℓ₁S ↦ htx ℓ₁ hℓ₁S, hsub, Pi.sub_apply, hpdx, hDx]
      have hDeq := DSeq_eq (d := d) 1 F3_k α3_k (by decide : 0 + 1 < 2) ℓ j x
      rw [hDeq, show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton]
      simp only [alphaSum_singleton, α3_k, tripleSeq_zero, tripleSeq_one, DSeq_singleton]
      have hsum_cast :
          ∑ ℓ₁ ∈ S, (MultiIndex.choose ℓ ℓ₁ : ℂ) *
              (DFunc 1 F3_k α3_k 0 1 ℓ₁ x *
                partialDeriv (ℓ - ℓ₁) (momentBlockSeq hLP k gRep j) x) =
            ∑ ℓ₁ ∈ S, (MultiIndex.choose ℓ ℓ₁ : ℝ) •
              (DFunc 1 F3_k α3_k 0 1 ℓ₁ x * partialDeriv (ℓ - ℓ₁) (F3_k 1 j) x) :=
        Finset.sum_congr rfl fun ℓ₁ _ ↦ by rw [Complex.real_smul]; rfl
      rw [hsum_cast]
      abel
    have hw_blk_eq :
        dyadicBlockLp hpd_w.1 j = hmem_w.toLp (partialDeriv ℓ (iteratedProd 1 F3_k 0 2 j)) :=
      Lp.ext ((dyadicBlockLp_ae_eq hpd_w.1 j).trans hmem_w.coeFn_toLp.symm)
    rw [hsum_term, hdiff_lp, Lp.toTemperedDistribution_sub, ← hw_blk_eq]
    abel
  exact tendsto_nhds_unique (hD_lim.congr hseq_eq) hlim_rhs

/-- **Formal-derivative reorganization**:
for $|\ell| < \alpha + \beta$,
$\sum_{|k| < \alpha} D_{[0, 2)}^\ell(\partial^k f, \Delta^k g) + D_{[0, 1)}^\ell(R) =
  D^\ell(f, g)$. -/
theorem sum_DFunc_F3_add_DFunc_F2_eq_DTwoFunc {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hα_not : ∀ n : ℕ, α ≠ n) (hβ_not : ∀ n : ℕ, β ≠ n)
    (hαβ_not : ∀ n : ℕ, α + β ≠ n)
    {f g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (hh : MemLPBesov χ ϱ γ ∞ ∞ h) {ℓ : MultiIndex d} (hℓ : (ℓ.degree : ℝ) < α + β)
    (x : CoordinateSpace d) :
    let fSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose
    let hSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hh).choose
    let gRep := besovRep hLP hβ hg
    let rSeq := remainderBlockSeq hLP hα hf hg hβ
    let F3 (k : MultiIndex d) :=
      tripleSeq (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep) hSeq
    let α3 (k : MultiIndex d) := tripleSeq (α - k.degree) (β + k.degree) γ
    let F2 := pairSeq rSeq hSeq
    let α2 := pairSeq (α + β) γ
    (∑ k ∈ multiIndexLt d α, DFunc 1 (F3 k) (α3 k) 0 2 ℓ x) + DFunc 1 F2 α2 0 1 ℓ x =
      DTwoFunc hLP hf hg ℓ x := by
  intro fSeq hSeq gRep rSeq F3 α3 F2 α2
  have h0_mem : (0 : MultiIndex d) ∈ multiIndexLt d α := by
    rw [mem_multiIndexLt_iff, MultiIndex.degree_zero, Nat.cast_zero]; exact hα
  rw [← Finset.add_sum_erase _ _ h0_mem, add_assoc]
  have h0_eq : ∀ z : CoordinateSpace d,
      DFunc 1 (F3 0) (α3 0) 0 2 ℓ z = DTwoFunc hLP hf hg ℓ z := fun z ↦
    DFunc_F3_zero_eq_DTwoFunc hLP hα hβ hf hg hSeq γ ℓ z
  rw [h0_eq x]
  suffices hrest : (fun z : CoordinateSpace d ↦
      (∑ k ∈ (multiIndexLt d α).erase 0, DFunc 1 (F3 k) (α3 k) 0 2 ℓ z) +
        DFunc 1 F2 α2 0 1 ℓ z) = 0 by
    have hz := congrFun hrest x
    rw [Pi.zero_apply] at hz
    rw [hz, add_zero]
  have hfSeq := isDyadicBlockSeq_lpSmoothSeq hLP hf (memLPBesov_iff.1 hf).choose_spec.1
  have hgSeq := isDyadicBlockSeq_lpSmoothSeq hLP hg (memLPBesov_iff.1 hg).choose_spec.1
  obtain ⟨_, _, hrem_bd⟩ := isDyadicBlockSeq_remainderBlockSeq hLP hα hβ hα_not hβ_not hαβ_not
  have hrSeq := (hrem_bd hf hg).1
  have hcont_F3 : ∀ k ∈ (multiIndexLt d α).erase 0,
      Continuous (DFunc 1 (F3 k) (α3 k) 0 2 ℓ) ∧
        ∃ B : ℝ, ∀ z : CoordinateSpace d, ‖DFunc 1 (F3 k) (α3 k) 0 2 ℓ z‖ ≤ B := by
    intro k hk
    have hk_mem := Finset.mem_erase.1 hk |>.2
    have hak : 0 < α - k.degree := sub_pos.2 (mem_multiIndexLt_iff.1 hk_mem)
    have hβk : 0 < β + k.degree := add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
    have hpd_f := isDyadicBlockSeq_partialDerivSeq k hfSeq.1
    have hm_g := (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose_spec.2 hg
    have hR : ∀ i ∈ Finset.Ico 0 2, (0 : ℝ) < pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ) i := fun i _ ↦ by
      rw [pairSeq_def]; split_ifs <;> norm_num
    have hαp : ∀ i ∈ Finset.Ico 0 2, 0 < α3 k i := fun i hi ↦ by
      have := Finset.mem_Ico.1 hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hak; exact hβk]
    have hNI : IsNonIntInterval (α3 k) 0 2 := by
      intro a b ha0 hab hb0 n heq
      rcases (by omega : a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 2) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [alphaSum_singleton] at heq
        exact hα_not (n + k.degree) (by simp only [α3, tripleSeq_zero] at heq; push_cast; linarith)
      · rw [alphaSum_def, show Finset.Ico 0 2 = {0, 1} from rfl,
          Finset.sum_pair (by decide)] at heq
        simp only [α3, tripleSeq_zero, tripleSeq_one] at heq
        exact hαβ_not n (by linarith)
      · rw [alphaSum_singleton] at heq
        simp only [α3, tripleSeq_one] at heq
        have hkn : k.degree < n := by
          have : (k.degree : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast this
        exact hβ_not (n - k.degree) (by rw [Nat.cast_sub hkn.le]; linarith)
    have hsum02 : alphaSum (α3 k) 0 2 = α + β := by
      rw [alphaSum_def, show Finset.Ico 0 2 = {0, 1} from rfl, Finset.sum_pair (by decide)]
      simp only [α3, tripleSeq_zero, tripleSeq_one]; ring
    obtain ⟨C₀, θ, _, _, hDF⟩ :=
      DFunc_continuous_and_bound (d := d) 1 le_rfl (by decide) le_rfl hR hαp hNI (by rwa [hsum02])
    have hseq : ∀ i ∈ Finset.Ico 0 2,
        IsDyadicBlockSeq (pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ) i) (α3 k i) ∞ ∞ (F3 k i) :=
      fun i hi ↦ by
        have := Finset.mem_Ico.1 hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hpd_f.1; exact hm_g.1]
    have hres := hDF hseq
    exact ⟨hres.2.2.1, _, hres.2.2.2⟩
  have hcont_F2 : Continuous (DFunc 1 F2 α2 0 1 ℓ) ∧
      ∃ B : ℝ, ∀ z : CoordinateSpace d, ‖DFunc 1 F2 α2 0 1 ℓ z‖ ≤ B := by
    have hR : ∀ i ∈ Finset.Ico 0 1, (0 : ℝ) < (8 / 3 : ℝ) := fun _ _ ↦ by norm_num
    have hαp : ∀ i ∈ Finset.Ico 0 1, 0 < α2 i := fun i hi ↦ by
      rw [Nat.Ico_succ_singleton, Finset.mem_singleton] at hi; subst hi; exact add_pos hα hβ
    have hNI : IsNonIntInterval α2 0 1 := fun a b ha0 hab hb0 n heq ↦ by
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := ⟨by omega, by omega⟩
      rw [alphaSum_singleton] at heq
      exact hαβ_not n heq
    obtain ⟨C₀, θ, _, _, hDF⟩ := DFunc_continuous_and_bound (d := d) 1 le_rfl (by decide) le_rfl
      hR hαp hNI (by simp only [alphaSum_singleton, α2, pairSeq_zero]; exact hℓ)
    have hseq : ∀ i ∈ Finset.Ico 0 1, IsDyadicBlockSeq (8 / 3 : ℝ) (α2 i) ∞ ∞ (F2 i) :=
      fun i hi ↦ by
        rw [Nat.Ico_succ_singleton, Finset.mem_singleton] at hi; subst hi; exact hrSeq
    have hres := hDF hseq
    exact ⟨hres.2.2.1, _, hres.2.2.2⟩
  have hmem_F3 : ∀ k ∈ (multiIndexLt d α).erase 0,
      MemLp (DFunc 1 (F3 k) (α3 k) 0 2 ℓ) ∞ volume := fun k hk ↦ by
    obtain ⟨hc, B, hB⟩ := hcont_F3 k hk
    exact memLp_top_of_bound hc.aestronglyMeasurable B (.of_forall hB)
  have hmem_F2 : MemLp (DFunc 1 F2 α2 0 1 ℓ) ∞ volume :=
    memLp_top_of_bound hcont_F2.1.aestronglyMeasurable hcont_F2.2.choose
      (.of_forall hcont_F2.2.choose_spec)
  have hcont_rest : Continuous (fun z : CoordinateSpace d ↦
      (∑ k ∈ (multiIndexLt d α).erase 0, DFunc 1 (F3 k) (α3 k) 0 2 ℓ z) +
        DFunc 1 F2 α2 0 1 ℓ z) :=
    (continuous_finsetSum _ fun k hk ↦ (hcont_F3 k hk).1).add hcont_F2.1
  have hmem_rest : MemLp (fun z : CoordinateSpace d ↦
      (∑ k ∈ (multiIndexLt d α).erase 0, DFunc 1 (F3 k) (α3 k) 0 2 ℓ z) +
        DFunc 1 F2 α2 0 1 ℓ z) ∞ volume := by
    refine MemLp.add ?_ hmem_F2
    let term : MultiIndex d → CoordinateSpace d → ℂ := fun k z ↦
      if k ∈ (multiIndexLt d α).erase 0 then DFunc 1 (F3 k) (α3 k) 0 2 ℓ z else 0
    have hsum_eq : (fun z : CoordinateSpace d ↦
        ∑ k ∈ (multiIndexLt d α).erase 0, DFunc 1 (F3 k) (α3 k) 0 2 ℓ z) =
        ∑ k ∈ (multiIndexLt d α).erase 0, term k := by
      ext z
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp only [term]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
    rw [hsum_eq]
    have hmem_sum : ∀ T : Finset (MultiIndex d),
        (∀ k ∈ T, MemLp (term k) ∞ volume) → MemLp (∑ k ∈ T, term k) ∞ volume := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; rw [Finset.sum_empty]; exact MemLp.zero
      | @insert a s ha ih =>
        intro hT
        rw [Finset.sum_insert ha]
        exact (hT a (Finset.mem_insert_self a s)).add
          (ih fun b hb ↦ hT b (Finset.mem_insert_of_mem hb))
    refine hmem_sum _ fun k hk ↦ ?_
    have heq : term k = DFunc 1 (F3 k) (α3 k) 0 2 ℓ := by
      ext z
      dsimp only [term]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
    rw [heq]
    exact hmem_F3 k hk
  have hw_k : ∀ k ∈ (multiIndexLt d α).erase 0,
      IsDyadicBlockSeq (8 / 3) (β + k.degree) ∞ ∞ (iteratedProd 1 (F3 k) 0 2) := fun k hk ↦ by
    have hk_mem := (Finset.mem_erase.1 hk).2
    have hak : 0 < α - k.degree := sub_pos.2 (mem_multiIndexLt_iff.1 hk_mem)
    have hβk : 0 < β + k.degree := add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
    have hαp : ∀ i ∈ Finset.Ico 0 2, 0 < α3 k i := fun i hi ↦ by
      have := Finset.mem_Ico.1 hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hak; exact hβk]
    have hpd_f := isDyadicBlockSeq_partialDerivSeq k hfSeq.1
    have hm_g := (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose_spec.2 hg
    have hf_p : ∀ i ∈ Finset.Ico 0 2,
        IsDyadicBlockSeq (pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ) i) (α3 k i) ∞ ∞ (F3 k i) :=
      fun i hi ↦ by
        have := Finset.mem_Ico.1 hi
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hpd_f.1; exact hm_g.1]
    have hp := (isDyadicBlockSeq_iteratedProd 1 (by decide : 0 < 2) hαp hf_p).1
    have hR : ∑ i ∈ Finset.Ico 0 2, pairSeq (4 / 3 : ℝ) (4 / 3 : ℝ) i = 8 / 3 := by
      rw [show Finset.Ico 0 2 = {0, 1} from rfl, Finset.sum_pair (by decide)]
      simp only [pairSeq_zero, pairSeq_one]; norm_num
    dsimp only [α3] at hp
    rw [hR, show (2 - 1 : ℕ) = 1 from rfl, tripleSeq_one] at hp
    exact hp
  let lpSum : Lp ℂ ∞ (volume : Measure (CoordinateSpace d)) :=
    (∑ k ∈ (multiIndexLt d α).erase 0,
        if hk : k ∈ (multiIndexLt d α).erase 0 then
          (hmem_F3 k hk).toLp (DFunc 1 (F3 k) (α3 k) 0 2 ℓ)
        else 0) + hmem_F2.toLp (DFunc 1 F2 α2 0 1 ℓ)
  have hlp_eq : hmem_rest.toLp _ = lpSum := by
    refine Lp.ext ?_
    have hae_k : ∀ᵐ z ∂volume, ∀ k ∈ (multiIndexLt d α).erase 0,
        ((if hk : k ∈ (multiIndexLt d α).erase 0 then
            (hmem_F3 k hk).toLp (DFunc 1 (F3 k) (α3 k) 0 2 ℓ) else 0 :
          Lp ℂ ∞ volume) : CoordinateSpace d → ℂ) z = DFunc 1 (F3 k) (α3 k) 0 2 ℓ z := by
      rw [ae_all_iff]
      intro k
      by_cases hk : k ∈ (multiIndexLt d α).erase 0
      · rw [dite_eq_left hk]
        exact (hmem_F3 k hk).coeFn_toLp.mono fun z hz _ ↦ hz
      · exact .of_forall fun _ hmem ↦ absurd hmem hk
    filter_upwards [hmem_rest.coeFn_toLp,
      Lp.coeFn_add (∑ k ∈ (multiIndexLt d α).erase 0,
        if hk : k ∈ (multiIndexLt d α).erase 0 then
          (hmem_F3 k hk).toLp (DFunc 1 (F3 k) (α3 k) 0 2 ℓ) else 0)
        (hmem_F2.toLp (DFunc 1 F2 α2 0 1 ℓ)),
      coeFn_lp_finsetSum_multiIndex ((multiIndexLt d α).erase 0) (fun k ↦
        if hk : k ∈ (multiIndexLt d α).erase 0 then
          (hmem_F3 k hk).toLp (DFunc 1 (F3 k) (α3 k) 0 2 ℓ) else 0),
      hae_k, hmem_F2.coeFn_toLp] with z hz hadd hsum hzk hz2
    rw [hz, hadd, Pi.add_apply, hsum, hz2]
    congr 1
    exact (Finset.sum_congr rfl fun k hk ↦ hzk k hk).symm
  have hF2_distr : (hmem_F2.toLp (DFunc 1 F2 α2 0 1 ℓ) : 𝓢'(CoordinateSpace d, ℂ)) =
      partialDerivDistr ℓ ((dyadicSumLp (add_pos hα hβ) hrSeq : Lp ℂ ∞ volume) :
        𝓢'(CoordinateSpace d, ℂ)) := by
    have hDF2_eq : DFunc 1 F2 α2 0 1 ℓ = partialDeriv ℓ (dyadicSum rSeq) := by
      ext z
      exact DFunc_singleton_eq (d := d) 1 (R := fun _ ↦ (8 / 3 : ℝ)) (α := α2) (a := 0)
        (add_pos hα hβ) (f := F2) hrSeq (by simpa [α2] using hℓ) z
    have hmem_pd : MemLp (partialDeriv ℓ (dyadicSum rSeq)) ∞ volume := by
      simpa only [hDF2_eq] using hmem_F2
    have hlp_f2 : hmem_F2.toLp (DFunc 1 F2 α2 0 1 ℓ) =
        hmem_pd.toLp (partialDeriv ℓ (dyadicSum rSeq)) :=
      Lp.ext ((hmem_F2.coeFn_toLp.trans (EventuallyEq.of_eq hDF2_eq)).trans
        hmem_pd.coeFn_toLp.symm)
    rw [hlp_f2, ← partialDeriv_dyadicSum_toDistr_eq (add_pos hα hβ) hrSeq hℓ hmem_pd]
  have hsum_distr_zero :
      (∑ k ∈ (multiIndexLt d α).erase 0,
        if hk : k ∈ (multiIndexLt d α).erase 0 then
          ((dyadicSumLp (add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)) (hw_k k hk) :
            Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ))
        else 0) + ((dyadicSumLp (add_pos hα hβ) hrSeq : Lp ℂ ∞ volume) :
          𝓢'(CoordinateSpace d, ℂ)) = 0 := by
    let hfg : MemLPBesov χ ϱ β ∞ ∞ (bonyParaproduct χ ϱ f g) :=
      ((bonyParaproduct_memLPBesov_of_pos hLP hα (p₁ := ∞) (p₂ := ∞) (p := ∞)
        (q₁ := ∞) (q₂ := ∞)).choose_spec.2 hf hg).2.1
    let fgSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hfg).choose
    have hfgSeq := isDyadicBlockSeq_lpSmoothSeq hLP hfg (memLPBesov_iff.1 hfg).choose_spec.1
    obtain ⟨hw0, hbony0⟩ := bonyParaproduct_toDistr_eq_dyadicSum hLP hα hβ hf hg
      (memLPBesov_iff.1 hf).choose_spec.1 (memLPBesov_iff.1 hg).choose_spec.1
    obtain ⟨hrep_fg, hrep_fg_eq⟩ := memLp_besovRep_and_toDistr_eq hLP hβ hfg
    have hfg_lim : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        ((dyadicBlockLp hfgSeq.1 j : Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ)))
        atTop (𝓝 (bonyParaproduct χ ϱ f g)) := by
      have hlp_fg : dyadicSumLp hβ hfgSeq.1 = hrep_fg.toLp (besovRep hLP hβ hfg) :=
        Lp.ext ((dyadicSumLp_ae_eq hβ hfgSeq.1).trans <|
          (EventuallyEq.of_eq (besovRep_eq_dyadicSum hLP hβ hfg
            (memLPBesov_iff.1 hfg).choose_spec.1).symm).trans hrep_fg.coeFn_toLp.symm)
      simpa only [hlp_fg, hrep_fg_eq] using tendsto_sum_dyadicBlock_toDistr hβ hfgSeq.1
    have h0_lim : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
        ((dyadicBlockLp hw0 j : Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ)))
        atTop (𝓝 (bonyParaproduct χ ϱ f g)) := by
      simpa only [hbony0] using tendsto_sum_dyadicBlock_toDistr hβ hw0
    have hterm_k : ∀ k ∈ (multiIndexLt d α).erase 0,
        Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
          if hk : k ∈ (multiIndexLt d α).erase 0 then
            ((dyadicBlockLp (hw_k k hk) j : Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ))
          else 0) atTop (𝓝 (if hk : k ∈ (multiIndexLt d α).erase 0 then
            ((dyadicSumLp (add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)) (hw_k k hk) :
              Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ)) else 0)) := fun k hk ↦ by
      simpa only [dite_eq_left hk] using
        tendsto_sum_dyadicBlock_toDistr (add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _))
          (hw_k k hk)
    have hsum_k_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ (multiIndexLt d α).erase 0, ∑ j ∈ Finset.range N,
        if hk : k ∈ (multiIndexLt d α).erase 0 then
          ((dyadicBlockLp (hw_k k hk) j : Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ))
        else 0) atTop (𝓝 (∑ k ∈ (multiIndexLt d α).erase 0,
        if hk : k ∈ (multiIndexLt d α).erase 0 then
          ((dyadicSumLp (add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)) (hw_k k hk) :
            Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ)) else 0)) := by
      suffices h : ∀ T ⊆ (multiIndexLt d α).erase 0,
          Tendsto (fun N : ℕ ↦ ∑ k ∈ T, ∑ j ∈ Finset.range N,
            if hk : k ∈ (multiIndexLt d α).erase 0 then
              ((dyadicBlockLp (hw_k k hk) j : Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ))
            else 0) atTop (𝓝 (∑ k ∈ T,
            if hk : k ∈ (multiIndexLt d α).erase 0 then
              ((dyadicSumLp (add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)) (hw_k k hk) :
                Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ)) else 0)) from
        h _ Finset.Subset.rfl
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hsub
        simp_rw [Finset.sum_insert ha]
        exact (hterm_k a (hsub (Finset.mem_insert_self a s))).add
          (ih fun b hb ↦ hsub (Finset.mem_insert_of_mem hb))
    have hlim_lhs := hsum_k_lim.add (tendsto_sum_dyadicBlock_toDistr (add_pos hα hβ) hrSeq)
    have hlim_rhs : Tendsto (fun N : ℕ ↦
        (∑ j ∈ Finset.range N,
          ((dyadicBlockLp hfgSeq.1 j : Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ))) -
        (∑ j ∈ Finset.range N,
          ((dyadicBlockLp hw0 j : Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ))))
        atTop (𝓝 (0 : 𝓢'(CoordinateSpace d, ℂ))) := by
      simpa only [sub_self] using hfg_lim.sub h0_lim
    refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun N ↦ ?_)
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlp_id :
        (∑ k ∈ (multiIndexLt d α).erase 0,
          if hk : k ∈ (multiIndexLt d α).erase 0 then dyadicBlockLp (hw_k k hk) j else 0) +
          dyadicBlockLp hrSeq j =
          dyadicBlockLp hfgSeq.1 j - dyadicBlockLp hw0 j := by
      refine Lp.ext ?_
      have hae_k : ∀ᵐ z ∂volume, ∀ k ∈ (multiIndexLt d α).erase 0,
          ((if hk : k ∈ (multiIndexLt d α).erase 0 then dyadicBlockLp (hw_k k hk) j else 0 :
            Lp ℂ ∞ volume) : CoordinateSpace d → ℂ) z = iteratedProd 1 (F3 k) 0 2 j z := by
        rw [ae_all_iff]
        intro k
        by_cases hk : k ∈ (multiIndexLt d α).erase 0
        · rw [dite_eq_left hk]
          exact (dyadicBlockLp_ae_eq (hw_k k hk) j).mono fun z hz _ ↦ hz
        · exact .of_forall fun _ hmem ↦ absurd hmem hk
      filter_upwards [Lp.coeFn_add (∑ k ∈ (multiIndexLt d α).erase 0,
            if hk : k ∈ (multiIndexLt d α).erase 0 then dyadicBlockLp (hw_k k hk) j else 0)
            (dyadicBlockLp hrSeq j),
          coeFn_lp_finsetSum_multiIndex ((multiIndexLt d α).erase 0) (fun k ↦
            if hk : k ∈ (multiIndexLt d α).erase 0 then dyadicBlockLp (hw_k k hk) j else 0),
          hae_k, dyadicBlockLp_ae_eq hrSeq j,
          Lp.coeFn_sub (dyadicBlockLp hfgSeq.1 j) (dyadicBlockLp hw0 j),
          dyadicBlockLp_ae_eq hfgSeq.1 j, dyadicBlockLp_ae_eq hw0 j] with
          z hadd hsum hzk hrz hsub hfgz hw0z
      rw [hadd, Pi.add_apply, hsum, Finset.sum_congr rfl fun k hk ↦ hzk k hk, hrz,
        hsub, Pi.sub_apply, hfgz, hw0z]
      rw [remainderBlockSeq_apply, ← Finset.add_sum_erase _ _ h0_mem]
      have h0_eq' : bpairProd 1 (partialDerivSeq 0 fSeq) (momentBlockSeq hLP 0 gRep) j z =
          (∑ i ∈ Finset.range (j - 1), fSeq i z) *
            lpSmoothSeq hLP (memLPBesov_iff.1 hg).choose j z := by
        rw [bpairProd_apply, partialSumLt_apply]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          change partialDeriv 0 (fSeq i) z = fSeq i z
          rw [partialDeriv_zero]
        · exact congrFun (momentBlockSeq_zero_eq_lpSmoothSeq hLP hβ hg
            (memLPBesov_iff.1 hg).choose_spec.1 j) z
      have hk_eq' : ∀ k : MultiIndex d, iteratedProd 1 (F3 k) 0 2 j z =
          bpairProd 1 (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep) j z := fun k ↦ by
        rw [iteratedProd_pair_eq]; rfl
      simp_rw [hk_eq']
      rw [h0_eq']
      dsimp only [fSeq, gRep]
      abel
    have heq_s := congrArg (fun u : Lp ℂ ∞ volume ↦ (u : 𝓢'(CoordinateSpace d, ℂ))) hlp_id
    simpa only [Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sum,
      Lp.toTemperedDistribution_sub, apply_dite (Lp.toTemperedDistribution (F := ℂ) (p := ∞)
        (μ := volume)), Lp.toTemperedDistribution_zero] using heq_s.symm
  have hlp_zero : hmem_rest.toLp _ = 0 :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply, hlp_eq,
        Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_sum, hF2_distr]
      have hsum_f3_d :
          ∑ k ∈ (multiIndexLt d α).erase 0,
            ((if hk : k ∈ (multiIndexLt d α).erase 0 then
                (hmem_F3 k hk).toLp (DFunc 1 (F3 k) (α3 k) 0 2 ℓ) else 0 :
              Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ)) =
            partialDerivDistr ℓ (∑ k ∈ (multiIndexLt d α).erase 0,
              if hk : k ∈ (multiIndexLt d α).erase 0 then
                ((dyadicSumLp (add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)) (hw_k k hk) :
                  Lp ℂ ∞ volume) : 𝓢'(CoordinateSpace d, ℂ))
              else 0) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [dite_eq_left hk, dite_eq_left hk]
        exact DFunc_F3_of_ne_zero_toDistr_eq hLP hα hβ hα_not hβ_not hαβ_not hf hg hSeq γ
          (Finset.mem_erase.1 hk).1 (Finset.mem_erase.1 hk).2 hℓ (hw_k k hk) (hmem_F3 k hk)
      rw [hsum_f3_d, ← map_add, hsum_distr_zero, map_zero, map_zero]
  have hae_zero : (fun z : CoordinateSpace d ↦
      (∑ k ∈ (multiIndexLt d α).erase 0, DFunc 1 (F3 k) (α3 k) 0 2 ℓ z) +
        DFunc 1 F2 α2 0 1 ℓ z) =ᵐ[volume] 0 :=
    hmem_rest.coeFn_toLp.symm.trans <|
      (EventuallyEq.of_eq (congrArg (fun u : Lp ℂ ∞ volume ↦ (u : CoordinateSpace d → ℂ))
        hlp_zero)).trans (Lp.coeFn_zero ℂ ∞ volume)
  exact (hcont_rest.ae_eq_iff_eq volume continuous_zero).1 hae_zero

private theorem DFunc_F3_zero_one_three_eq_DTwoFunc {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {β γ : ℝ} (hβ : 0 < β)
    {g h : 𝓢'(CoordinateSpace d, ℂ)} (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (hh : MemLPBesov χ ϱ γ ∞ ∞ h) (fSeq0 : ℕ → CoordinateSpace d → ℂ) (α0 : ℝ)
    (m : MultiIndex d) (x : CoordinateSpace d) :
    let gRep := besovRep hLP hβ hg
    let hSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hh).choose
    let F3_0 := tripleSeq fSeq0 (momentBlockSeq hLP 0 gRep) hSeq
    let α3_0 := tripleSeq α0 β γ
    DFunc 1 F3_0 α3_0 1 3 m x = DTwoFunc hLP hg hh m x := by
  intro gRep hSeq F3_0 α3_0
  let gSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hg).choose
  have hgSeq := isDyadicBlockSeq_lpSmoothSeq hLP hg (memLPBesov_iff.1 hg).choose_spec.1
  have hF1 : F3_0 1 = gSeq := funext fun j ↦
    momentBlockSeq_zero_eq_lpSmoothSeq hLP hβ hg (memLPBesov_iff.1 hg).choose_spec.1 j
  have hF2 : F3_0 2 = hSeq := rfl
  have hα1 : α3_0 1 = β := rfl
  have hα2 : α3_0 2 = γ := rfl
  have hprod : iteratedProd 1 F3_0 1 3 = iteratedProd 1 (pairSeq gSeq hSeq) 0 2 := by
    ext j z
    rw [iteratedProd_def, show (3 - 1 - 1 : ℕ) = 1 by decide,
      ite_eq_left_of_eq_true _ _ (eq_true (by decide : 1 < 3)),
      iteratedProdLen_succ, iteratedProdLen_zero, iteratedProd_pair_eq, bpairProd_apply,
      bpairProd_apply, hF1, hF2]
    rfl
  rw [DFunc_def, DTwoFunc_def, DFunc_def]
  refine tsum_congr fun j ↦ ?_
  rw [DSeq_eq 1 F3_0 α3_0 (by decide : 1 + 1 < 3) m j x,
    DSeq_eq 1 (pairSeq gSeq hSeq) (pairSeq β γ) (by decide : 0 + 1 < 2) m j x,
    show Finset.Ico 2 3 = {2} from rfl, show Finset.Ico 1 2 = {1} from rfl,
    Finset.sum_singleton, Finset.sum_singleton, hprod,
    alphaSum_singleton, alphaSum_singleton, alphaSum_singleton, alphaSum_singleton,
    hα1, hα2, pairSeq_zero, pairSeq_one]
  congr 1
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  have hm₁_lt : (m₁.degree : ℝ) < β := (Finset.mem_filter.1 hm₁).2.1
  have hseq1 : IsDyadicBlockSeq (4 / 3 : ℝ) (α3_0 1) ∞ ∞ (F3_0 1) := by
    rw [hα1, hF1]; exact hgSeq.1
  have hp0 : IsDyadicBlockSeq (4 / 3 : ℝ) (pairSeq β γ 0) ∞ ∞ (pairSeq gSeq hSeq 0) := hgSeq.1
  rw [DFunc_singleton_eq (d := d) 1 (R := fun _ ↦ (4 / 3 : ℝ)) (α := α3_0) (a := 1)
      (by rw [hα1]; exact hβ) (f := F3_0) hseq1 (by rw [hα1]; exact hm₁_lt) x,
    DFunc_singleton_eq (d := d) 1 (R := fun _ ↦ (4 / 3 : ℝ)) (α := pairSeq β γ) (a := 0)
      hβ (f := pairSeq gSeq hSeq) hp0 hm₁_lt x,
    DSeq_singleton, DSeq_singleton, hF1, hF2, pairSeq_zero, pairSeq_one]

/-- Identification of $\Omega_{[1, 3)}^{(k)}$ with $\Omega_k^{\beta, \gamma}(g, h)$. -/
theorem iteratedRemainder_F3_one_three_eq {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {f g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (hh : MemLPBesov χ ϱ γ ∞ ∞ h) (k : MultiIndex d) (y x : CoordinateSpace d) :
    let fSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose
    let hSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hh).choose
    let gRep := besovRep hLP hβ hg
    let F3 (k : MultiIndex d) :=
      tripleSeq (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep) hSeq
    let α3 (k : MultiIndex d) := tripleSeq (α - k.degree) (β + k.degree) γ
    iteratedRemainder 1 (F3 k) (α3 k) 1 3 y x = omegaTwoEll hLP hβ hγ hg hh k y x := by
  intro fSeq hSeq gRep F3 α3
  let gSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hg).choose
  have hgSeq := isDyadicBlockSeq_lpSmoothSeq hLP hg (memLPBesov_iff.1 hg).choose_spec.1
  have hhSeq := isDyadicBlockSeq_lpSmoothSeq hLP hh (memLPBesov_iff.1 hh).choose_spec.1
  have hrem23 : iteratedRemainder 1 (F3 k) (α3 k) 2 3 y x =
      taylorRemainder γ (besovRep hLP hγ hh) y x := by
    have h23 := iteratedRemainder_singleton (d := d) 1 (R := fun _ ↦ (4 / 3 : ℝ)) (α := α3 k)
      (a := 2) hγ (f := F3 k) hhSeq.1 y x
    have h_rep : dyadicSum (F3 k 2) = besovRep hLP hγ hh :=
      (besovRep_eq_dyadicSum hLP hγ hh (memLPBesov_iff.1 hh).choose_spec.1).symm
    rw [h23, h_rep]
    rfl
  by_cases hk0 : k = 0
  · subst hk0
    rw [omegaTwoEll_zero, omegaTwo_def,
      iteratedRemainder_eq 1 (F3 0) (α3 0) (by decide : 1 + 1 < 3) y x,
      show Finset.Ico 2 3 = {2} from rfl, Finset.sum_singleton, hrem23]
    have hF1 : F3 0 1 = gSeq := funext fun j ↦
      momentBlockSeq_zero_eq_lpSmoothSeq hLP hβ hg (memLPBesov_iff.1 hg).choose_spec.1 j
    have hprod_eq : iteratedProd 1 (F3 0) 1 3 =
        fun j z ↦ (∑ i ∈ Finset.range (j - 1), gSeq i z) * hSeq j z := by
      ext j z
      rw [iteratedProd_def, show (3 - 1 - 1 : ℕ) = 1 by decide,
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : 1 < 3)),
        iteratedProdLen_succ, iteratedProdLen_zero, bpairProd_apply, partialSumLt_apply, hF1]
      rfl
    let hgh : MemLPBesov χ ϱ γ ∞ ∞ (bonyParaproduct χ ϱ g h) :=
      ((bonyParaproduct_memLPBesov_of_pos hLP hβ).choose_spec.2 hg hh).2.1
    obtain ⟨hw_gh, hgh_eq⟩ := bonyParaproduct_toDistr_eq_dyadicSum hLP hβ hγ hg hh
      (memLPBesov_iff.1 hg).choose_spec.1 (memLPBesov_iff.1 hh).choose_spec.1
    have hgh_rep : dyadicSum (iteratedProd 1 (F3 0) 1 3) y = besovRep hLP hγ hgh y := by
      have hw' : IsDyadicBlockSeq (8 / 3) γ ∞ ∞ (iteratedProd 1 (F3 0) 1 3) := hprod_eq ▸ hw_gh
      have heq : dyadicSum (iteratedProd 1 (F3 0) 1 3) = besovRep hLP hγ hgh := by
        refine besovRep_eq_of_memLp hLP hγ hgh
          (contDiff_dyadicSum hγ hw' (m := 0) (by simpa using hγ)).continuous
          (memLp_dyadicSum hγ hw') ?_
        have hlp_eq : (memLp_dyadicSum hγ hw').toLp (dyadicSum (iteratedProd 1 (F3 0) 1 3)) =
            dyadicSumLp hγ hw_gh :=
          Lp.ext ((memLp_dyadicSum hγ hw').coeFn_toLp.trans
            ((EventuallyEq.of_eq (congrArg dyadicSum hprod_eq)).trans
              (dyadicSumLp_ae_eq hγ hw_gh).symm))
        rw [hlp_eq, hgh_eq]
      exact congrFun heq y
    have hpoly13 : iteratedPoly 1 (F3 0) (α3 0) 1 3 y x =
        ∑ m ∈ multiIndexLt d (β + γ),
          ((m.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp m) • DTwoFunc hLP hg hh m x := by
      have hsum13 : alphaSum (α3 0) 1 3 = β + γ := by
        rw [alphaSum_def, show Finset.Ico 1 3 = {1, 2} from rfl, Finset.sum_pair (by decide)]
        simp [α3]
      simp only [iteratedPoly_def, hsum13]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [F3, α3]
      simp only [MultiIndex.degree_zero, Nat.cast_zero, add_zero]
      rw [DFunc_F3_zero_one_three_eq_DTwoFunc hLP hβ hg hh _ _ m x]
    have hpoly12 : iteratedPoly 1 (F3 0) (α3 0) 1 2 y x =
        ∑ m ∈ multiIndexLt d β,
          ((m.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp m) •
            partialDeriv m (besovRep hLP hβ hg) x := by
      have hsum12 : alphaSum (α3 0) 1 2 = β := by simp [alphaSum_singleton, α3]
      simp only [iteratedPoly_def, hsum12]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hseq1 : IsDyadicBlockSeq (4 / 3 : ℝ) (α3 0 1) ∞ ∞ (F3 0 1) := by
        have h1 : α3 0 1 = β := by simp [α3]
        rw [h1, hF1]; exact hgSeq.1
      have hDF := DFunc_singleton_eq (d := d) 1 (R := fun _ ↦ (4 / 3 : ℝ)) (α := α3 0)
        (a := 1) (by simp [α3, hβ]) (f := F3 0) hseq1
        (by simpa [α3] using mem_multiIndexLt_iff.1 hm) x
      rw [hDF, hF1, ← besovRep_eq_dyadicSum hLP hβ hg (memLPBesov_iff.1 hg).choose_spec.1]
    rw [hgh_rep, hpoly13, hpoly12, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_mul_assoc]
  · rw [omegaTwoEll_of_ne_zero hLP hβ hγ hg hh hk0, taylorRemainder_def,
      iteratedRemainder_eq 1 (F3 k) (α3 k) (by decide : 1 + 1 < 3) y x,
      show Finset.Ico 2 3 = {2} from rfl, Finset.sum_singleton]
    have hβk : 0 < β + k.degree := add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
    have hm_g := (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose_spec.2 hg
    have hsum12_zero : ∀ m : MultiIndex d, (m.degree : ℝ) < β + k.degree →
        DFunc 1 (F3 k) (α3 k) 1 2 m x = 0 := fun m hm ↦ by
      rw [DFunc_singleton_eq (d := d) 1 (R := fun _ ↦ (4 / 3 : ℝ)) (α := α3 k) (a := 1)
          hβk (f := F3 k) hm_g.1 hm x]
      change partialDeriv m (dyadicSum (momentBlockSeq hLP k gRep)) x = 0
      rw [dyadicSum_momentBlockSeq_eq_zero hLP hβ hk0 hg, partialDeriv_zero_fun, Pi.zero_apply]
    have hpoly12_zero : iteratedPoly 1 (F3 k) (α3 k) 1 2 y x = 0 := by
      rw [iteratedPoly_def, alphaSum_singleton]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [hsum12_zero m (by simpa [α3] using mem_multiIndexLt_iff.1 hm), smul_zero]
    rw [hpoly12_zero, zero_mul, sub_zero]
    have hmp_seq : iteratedProd 1 (F3 k) 1 3 = momentParaproductSeq hLP hβ k hg hh := by
      ext j z
      rw [iteratedProd_def, show (3 - 1 - 1 : ℕ) = 1 by decide,
        ite_eq_left_of_eq_true _ _ (eq_true (by decide : 1 < 3)),
        iteratedProdLen_succ, iteratedProdLen_zero, momentParaproductSeq_def]
      rfl
    have hseq_s := ((isDyadicBlockSeq_momentParaproductSeq hLP hβ hk0 (γ := γ)).choose_spec.2
      hg hh).1
    have hseq_γ := ((isDyadicBlockSeq_momentParaproductSeq_gamma hLP hβ k (γ := γ)).choose_spec.2
      hg hh).1
    have hs_pos : 0 < β + γ + k.degree := by positivity
    let hmem_mp := ((momentParaproduct_memLPBesov hLP hβ hγ hk0).choose_spec.2 hg hh).1
    have hmp_rep : dyadicSum (iteratedProd 1 (F3 k) 1 3) = besovRep hLP hs_pos hmem_mp := by
      rw [hmp_seq]
      refine besovRep_eq_of_memLp hLP hs_pos hmem_mp
        (contDiff_dyadicSum hs_pos hseq_s (m := 0) (by simpa using hs_pos)).continuous
        (memLp_dyadicSum hs_pos hseq_s) ?_
      have hlp_eq : (memLp_dyadicSum hs_pos hseq_s).toLp
          (dyadicSum (momentParaproductSeq hLP hβ k hg hh)) = dyadicSumLp hγ hseq_γ :=
        Lp.ext ((memLp_dyadicSum hs_pos hseq_s).coeFn_toLp.trans
          (dyadicSumLp_ae_eq hγ hseq_γ).symm)
      rw [hlp_eq, ← momentParaproduct_def]
    have hsum13 : alphaSum (α3 k) 1 3 = β + γ + k.degree := by
      rw [alphaSum_def, show Finset.Ico 1 3 = {1, 2} from rfl, Finset.sum_pair (by decide)]
      simp only [α3, tripleSeq_one, tripleSeq_two]
      ring
    have hpoly13 : iteratedPoly 1 (F3 k) (α3 k) 1 3 y x =
        taylorPoly (β + γ + k.degree) (besovRep hLP hs_pos hmem_mp) y x := by
      rw [iteratedPoly_def, taylorPoly_def, hsum13]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      congr 1
      have hDSeq_eq : ∀ j : ℕ,
          DSeq 1 (F3 k) (α3 k) 1 3 m j x =
            partialDeriv m (momentParaproductSeq hLP hβ k hg hh j) x := fun j ↦ by
        rw [DSeq_eq 1 (F3 k) (α3 k) (by decide : 1 + 1 < 3) m j x,
          show Finset.Ico 2 3 = {2} from rfl, Finset.sum_singleton, hmp_seq, alphaSum_singleton]
        have hzero : ∑ m₁ ∈ (MultiIndex.iicFinset m).filter (fun m₁ ↦
            (m₁.degree : ℝ) < α3 k 1 ∧ α3 k 2 ≤ ((m - m₁).degree : ℝ)),
            (MultiIndex.choose m m₁ : ℝ) •
              (DFunc 1 (F3 k) (α3 k) 1 2 m₁ x * DSeq 1 (F3 k) (α3 k) 2 3 (m - m₁) j x) = 0 := by
          refine Finset.sum_eq_zero fun m₁ hm₁ ↦ ?_
          rw [hsum12_zero m₁ (Finset.mem_filter.1 hm₁).2.1, zero_mul, smul_zero]
        rw [alphaSum_singleton, hzero, sub_zero]
      rw [DFunc_def]
      simp_rw [hDSeq_eq]
      rw [← hmp_rep, hmp_seq,
        ← partialDeriv_dyadicSum_eq_tsum hs_pos hseq_s (mem_multiIndexLt_iff.1 hm) x]
    rw [hpoly13, congrFun hmp_rep y]

/-- **Three-component Taylor remainder decomposition**:
$\Omega^{\alpha, \beta, \gamma}(f, g, h)(y, x) =
\sum_{|k| < \alpha} \Omega_{[0, 3)}^{(k)}(y, x) + \Omega_{[0, 2)}^{\mathrm{rem}}(y, x)$. -/
theorem omegaThree_eq_sum_iteratedRemainder {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hα_not : ∀ n : ℕ, α ≠ n) (hβ_not : ∀ n : ℕ, β ≠ n)
    (hαβ_not : ∀ n : ℕ, α + β ≠ n)
    {f g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (hh : MemLPBesov χ ϱ γ ∞ ∞ h) (y x : CoordinateSpace d) :
    let fSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose
    let hSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hh).choose
    let gRep := besovRep hLP hβ hg
    let rSeq := remainderBlockSeq hLP hα hf hg hβ
    let F3 (k : MultiIndex d) :=
      tripleSeq (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep) hSeq
    let α3 (k : MultiIndex d) := tripleSeq (α - k.degree) (β + k.degree) γ
    let F2 := pairSeq rSeq hSeq
    let α2 := pairSeq (α + β) γ
    omegaThree hLP hα hβ hγ hf hg hh y x =
      (∑ k ∈ multiIndexLt d α, iteratedRemainder 1 (F3 k) (α3 k) 0 3 y x) +
        iteratedRemainder 1 F2 α2 0 2 y x := by
  intro fSeq hSeq gRep rSeq F3 α3 F2 α2
  have hfSeq := isDyadicBlockSeq_lpSmoothSeq hLP hf (memLPBesov_iff.1 hf).choose_spec.1
  have hhSeq := isDyadicBlockSeq_lpSmoothSeq hLP hh (memLPBesov_iff.1 hh).choose_spec.1
  have hsum_A : ∀ k ∈ multiIndexLt d α, alphaSum (α3 k) 0 3 = α + β + γ := fun k _ ↦ by
    rw [alphaSum_def, show Finset.Ico 0 3 = {0, 1, 2} from rfl, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    simp only [α3, tripleSeq_zero, tripleSeq_one, tripleSeq_two]; ring
  have hsum_A2 : alphaSum α2 0 2 = α + β + γ := by
    rw [alphaSum_def, show Finset.Ico 0 2 = {0, 1} from rfl, Finset.sum_pair (by decide)]
    simp only [α2, pairSeq_zero, pairSeq_one]
  have hsum_02 : ∀ k ∈ multiIndexLt d α, alphaSum (α3 k) 0 2 = α + β := fun k _ ↦ by
    rw [alphaSum_def, show Finset.Ico 0 2 = {0, 1} from rfl, Finset.sum_pair (by decide)]
    simp only [α3, tripleSeq_zero, tripleSeq_one]; ring
  have hterm_k : ∀ k ∈ multiIndexLt d α,
      iteratedRemainder 1 (F3 k) (α3 k) 0 3 y x =
        dyadicSum (iteratedProd 1 (F3 k) 0 3) y -
          iteratedPoly 1 (F3 k) (α3 k) 0 3 y x -
          iteratedPoly 1 (F3 k) (α3 k) 0 1 y x * omegaTwoEll hLP hβ hγ hg hh k y x -
          iteratedPoly 1 (F3 k) (α3 k) 0 2 y x * taylorRemainder γ (besovRep hLP hγ hh) y x :=
    fun k _ ↦ by
      rw [iteratedRemainder_eq 1 (F3 k) (α3 k) (by decide : 0 + 1 < 3) y x,
        show Finset.Ico 1 3 = {1, 2} from rfl, Finset.sum_pair (by decide),
        iteratedRemainder_F3_one_three_eq hLP hβ hγ hf hg hh k y x]
      have h23 : iteratedRemainder 1 (F3 k) (α3 k) 2 3 y x =
          taylorRemainder γ (besovRep hLP hγ hh) y x := by
        have h1 := iteratedRemainder_singleton (d := d) 1 (R := fun _ ↦ (4 / 3 : ℝ)) (α := α3 k)
          (a := 2) hγ (f := F3 k) hhSeq.1 y x
        have h_rep : dyadicSum (F3 k 2) = besovRep hLP hγ hh :=
          (besovRep_eq_dyadicSum hLP hγ hh (memLPBesov_iff.1 hh).choose_spec.1).symm
        rw [h1, h_rep]; rfl
      rw [h23]
      ring
  have hterm_2 : iteratedRemainder 1 F2 α2 0 2 y x =
      dyadicSum (iteratedProd 1 F2 0 2) y -
        iteratedPoly 1 F2 α2 0 2 y x -
        iteratedPoly 1 F2 α2 0 1 y x * taylorRemainder γ (besovRep hLP hγ hh) y x := by
    rw [iteratedRemainder_eq 1 F2 α2 (by decide : 0 + 1 < 2) y x,
      show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton]
    have h12 : iteratedRemainder 1 F2 α2 1 2 y x =
        taylorRemainder γ (besovRep hLP hγ hh) y x := by
      have h1 := iteratedRemainder_singleton (d := d) 1 (R := fun _ ↦ (4 / 3 : ℝ)) (α := α2)
        (a := 1) hγ (f := F2) hhSeq.1 y x
      have h_rep : dyadicSum (F2 1) = besovRep hLP hγ hh :=
        (besovRep_eq_dyadicSum hLP hγ hh (memLPBesov_iff.1 hh).choose_spec.1).symm
      rw [h1, h_rep]; rfl
    rw [h12]
  have hsum_rem :
      (∑ k ∈ multiIndexLt d α, iteratedRemainder 1 (F3 k) (α3 k) 0 3 y x) +
        iteratedRemainder 1 F2 α2 0 2 y x =
        ((∑ k ∈ multiIndexLt d α, dyadicSum (iteratedProd 1 (F3 k) 0 3) y) +
          dyadicSum (iteratedProd 1 F2 0 2) y) -
        ((∑ k ∈ multiIndexLt d α, iteratedPoly 1 (F3 k) (α3 k) 0 3 y x) +
          iteratedPoly 1 F2 α2 0 2 y x) -
        (∑ k ∈ multiIndexLt d α,
          iteratedPoly 1 (F3 k) (α3 k) 0 1 y x * omegaTwoEll hLP hβ hγ hg hh k y x) -
        ((∑ k ∈ multiIndexLt d α, iteratedPoly 1 (F3 k) (α3 k) 0 2 y x) +
          iteratedPoly 1 F2 α2 0 1 y x) * taylorRemainder γ (besovRep hLP hγ hh) y x := by
    rw [Finset.sum_congr rfl hterm_k, hterm_2, add_mul, Finset.sum_mul]
    simp only [Finset.sum_sub_distrib]
    abel
  have hA := (sum_iteratedProd_F3_add_F2_eq hLP hα hβ hγ hα_not hβ_not hαβ_not hf hg hh).2 y
  have hB : (∑ k ∈ multiIndexLt d α, iteratedPoly 1 (F3 k) (α3 k) 0 3 y x) +
      iteratedPoly 1 F2 α2 0 2 y x =
      ∑ m ∈ multiIndexLt d (α + β + γ),
        ((m.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp m) •
          DThreeFunc hLP hα hβ hf hg hh m x := by
    have hpoly3 : ∀ k ∈ multiIndexLt d α,
        iteratedPoly 1 (F3 k) (α3 k) 0 3 y x =
          ∑ m ∈ multiIndexLt d (α + β + γ),
            ((m.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp m) •
              DFunc 1 (F3 k) (α3 k) 0 3 m x := fun k hk ↦ by
      rw [iteratedPoly_def, hsum_A k hk]
    rw [Finset.sum_congr rfl hpoly3, Finset.sum_comm, iteratedPoly_def, hsum_A2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.smul_sum, ← smul_add, DThreeFunc_def]
  have hC : (∑ k ∈ multiIndexLt d α,
      iteratedPoly 1 (F3 k) (α3 k) 0 1 y x * omegaTwoEll hLP hβ hγ hg hh k y x) =
      ∑ p ∈ (multiIndexLt d α ×ˢ multiIndexLt d α).filter
          (fun p : MultiIndex d × MultiIndex d ↦ ((p.1 + p.2).degree : ℝ) < α),
        ((p.1.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p.1) •
          (partialDeriv (p.1 + p.2) (besovRep hLP hα hf) x *
            omegaTwoEll hLP hβ hγ hg hh p.2 y x) := by
    have hpoly01 : ∀ k ∈ multiIndexLt d α,
        iteratedPoly 1 (F3 k) (α3 k) 0 1 y x * omegaTwoEll hLP hβ hγ hg hh k y x =
          ∑ m ∈ multiIndexLt d (α - k.degree),
            ((m.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp m) •
              (partialDeriv (m + k) (besovRep hLP hα hf) x *
                omegaTwoEll hLP hβ hγ hg hh k y x) := fun k hk ↦ by
      have hak : 0 < α - k.degree := sub_pos.2 (mem_multiIndexLt_iff.1 hk)
      have hpd_f := isDyadicBlockSeq_partialDerivSeq k hfSeq.1
      rw [iteratedPoly_def, alphaSum_singleton, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : (m.degree : ℝ) < α - k.degree := mem_multiIndexLt_iff.1 hm
      have hDF := DFunc_singleton_eq (d := d) 1 (R := fun _ ↦ (4 / 3 : ℝ)) (α := α3 k)
        (a := 0) hak (f := F3 k) hpd_f.1 hm_lt x
      have hmk_lt : ((m.degree + k.degree : ℕ) : ℝ) < α := by push_cast; linarith
      have hcd_f : ContDiff ℝ (m.degree + k.degree) (besovRep hLP hα hf) :=
        contDiff_besovRep hLP hα hf hmk_lt
      have hpd_eq : partialDeriv m (dyadicSum (partialDerivSeq k fSeq)) x =
          partialDeriv (m + k) (besovRep hLP hα hf) x := by
        have hdk_eq :
            dyadicSum (partialDerivSeq k fSeq) = partialDeriv k (besovRep hLP hα hf) := by
          ext z
          rw [dyadicSum_apply, besovRep_eq_dyadicSum hLP hα hf (memLPBesov_iff.1 hf).choose_spec.1,
            partialDeriv_dyadicSum_eq_tsum hα hfSeq.1 (mem_multiIndexLt_iff.1 hk) z]
          rfl
        rw [hdk_eq, ← partialDeriv_add_right hcd_f]
      rw [hDF, show F3 k 0 = partialDerivSeq k fSeq from rfl, hpd_eq, smul_mul_assoc]
    rw [Finset.sum_congr rfl hpoly01]
    let S := (multiIndexLt d α).sigma fun k ↦ multiIndexLt d (α - k.degree)
    let T := (multiIndexLt d α ×ˢ multiIndexLt d α).filter
      (fun p : MultiIndex d × MultiIndex d ↦ ((p.1 + p.2).degree : ℝ) < α)
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun z _ ↦ (z.2, z.1)) ?_ ?_ ?_ ?_
    · rintro ⟨k, m⟩ hz
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
        mem_multiIndexLt_iff, MultiIndex.degree_add] at hz ⊢
      push_cast
      exact ⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) k.degree], hz.1⟩, by linarith⟩
    · rintro ⟨k₁, m₁⟩ _ ⟨k₂, m₂⟩ _ heq
      have h1 : m₁ = m₂ := congrArg Prod.fst heq
      have h2 : k₁ = k₂ := congrArg Prod.snd heq
      subst h1; subst h2; rfl
    · rintro ⟨m, k⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
        mem_multiIndexLt_iff, MultiIndex.degree_add] at hp ⊢
      refine ⟨⟨k, m⟩, ⟨hp.1.2, by push_cast at hp; linarith⟩, rfl⟩
    · rintro ⟨k, m⟩ _; rfl
  have hD : ((∑ k ∈ multiIndexLt d α, iteratedPoly 1 (F3 k) (α3 k) 0 2 y x) +
        iteratedPoly 1 F2 α2 0 1 y x) * taylorRemainder γ (besovRep hLP hγ hh) y x =
      ∑ k ∈ multiIndexLt d (α + β),
        ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
          (DTwoFunc hLP hf hg k x * taylorRemainder γ (besovRep hLP hγ hh) y x) := by
    have hpoly02 : ∀ k ∈ multiIndexLt d α,
        iteratedPoly 1 (F3 k) (α3 k) 0 2 y x =
          ∑ ℓ ∈ multiIndexLt d (α + β),
            ((ℓ.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp ℓ) •
              DFunc 1 (F3 k) (α3 k) 0 2 ℓ x := fun k hk ↦ by
      rw [iteratedPoly_def, hsum_02 k hk]
    have hpoly01_2 : iteratedPoly 1 F2 α2 0 1 y x =
        ∑ ℓ ∈ multiIndexLt d (α + β),
          ((ℓ.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp ℓ) •
            DFunc 1 F2 α2 0 1 ℓ x := by
      rw [iteratedPoly_def, alphaSum_singleton]; rfl
    rw [Finset.sum_congr rfl hpoly02, hpoly01_2, Finset.sum_comm, ← Finset.sum_add_distrib,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [← Finset.smul_sum, ← smul_add, smul_mul_assoc,
      sum_DFunc_F3_add_DFunc_F2_eq_DTwoFunc hLP hα hβ hα_not hβ_not hαβ_not hf hg hh
        (mem_multiIndexLt_iff.1 hℓ) x]
  rw [omegaThree_def, hsum_rem, ← hA, hB, hC, hD]

end Section3Identities

end Papers.arxiv_2409_10817
