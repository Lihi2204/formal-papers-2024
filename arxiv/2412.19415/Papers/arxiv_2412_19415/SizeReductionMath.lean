module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Huang, Sibo Wang, "DIPS: Optimal
   Dynamic Index for Poisson $\boldsymbol{\pi}$ps Sampling", arXiv:2412.19415,
   https://arxiv.org/abs/2412.19415. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19415.BuildingBlocks
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bucket/Chunk Arithmetic, Two-Stage Sampling Combinators, and Algorithm 1 Witness

This module provides the mathematical core supporting Lemma 3 (`wss_sr`, Section 3.1,
`main.tex:335-443`) of Jinchao Huang and Sibo Wang, *DIPS: Optimal Dynamic Index for Poisson
$\pi$ps Sampling* (`arXiv:2412.19415`):

1. Bucket index $j = \lceil \log_b w \rceil - 1$, chunk index $t = \lfloor j / L \rfloor$
   (Euclidean floor division), normalized bucket weight $w'(B_j) = w(B_j) b^{-t L}$,
   top-chunk localization (`main.tex:428`), non-significant chunk ratio (`main.tex:359`),
   and heavy-bucket localization ($b^{j+1} > W_{\mathcal{S}} / 2 \implies j \in \{j_W, j_W - 1\}$
   and $|B_j| < 2b$).
2. The probability envelope inequality $1 - (1 - \bar{p})^t \le 1 - (1 - q)^{2b}$ for
   $\bar{p} \le 1/2$ and $t \bar{p} \le b q$, together with the independent-union combinator
   `repeatUnionCosted` and two-stage bucket-query combinator `twoStageSelectCosted` that yield
   exact joint PPS sampling across all buckets of each significant chunk.
3. A compiling 3-element counterexample (`alg1_joint_independence_counterexample`) demonstrating
   that the single-query bucket-level procedure in Algorithm 1 (`main.tex:397-410`) does not
   preserve pairwise independence within a bucket when $w(B_j) < w(C_i)$.

## Main definitions

* `Papers.arxiv_2412_19415.bucketIndex`, `Papers.arxiv_2412_19415.chunkIndex`,
  `Papers.arxiv_2412_19415.localBucketIndex`, `Papers.arxiv_2412_19415.normWeight`
* `Papers.arxiv_2412_19415.repeatUnionCosted`, `Papers.arxiv_2412_19415.seqUnionList`,
  `Papers.arxiv_2412_19415.twoStageSelectCosted`, `Papers.arxiv_2412_19415.normalBucketStep`

## Main results

* `Papers.arxiv_2412_19415.bucketIndex_bounds`, `Papers.arxiv_2412_19415.normWeight_gt_one`,
  `Papers.arxiv_2412_19415.normWeight_le`, `Papers.arxiv_2412_19415.subcritical_ratio_lt`,
  `Papers.arxiv_2412_19415.topChunk_bounds`, `Papers.arxiv_2412_19415.heavyBucket_bounds`
* `Papers.arxiv_2412_19415.prob_envelope_ineq`,
  `Papers.arxiv_2412_19415.output_twoStageSelectCosted`,
  `Papers.arxiv_2412_19415.expectedTime_twoStageSelectCosted`
* `Papers.arxiv_2412_19415.alg1_joint_independence_counterexample`
-/

public section

namespace Papers.arxiv_2412_19415

open scoped ENNReal
open CostedPMF

/-! ### Section 1: Bucket and Chunk Arithmetic (`main.tex:340-360, 428`) -/

/-- Bucket index $j = \lceil \log_b w \rceil - 1$ placing $w > 0$ into $(b^j, b^{j+1}]$
(`main.tex:340`). -/
noncomputable def bucketIndex (b : ℕ) (w : ℝ) : ℤ :=
  ⌈Real.logb (b : ℝ) w⌉ - 1

/-- Chunk index $t = \lfloor j / L \rfloor$ (Euclidean floor division) placing bucket $B_j$ into
$C_t$ with $j \in [t L, (t + 1) L - 1]$ (`main.tex:343`). -/
def chunkIndex (L : ℕ) (j : ℤ) : ℤ :=
  j / (L : ℤ)

/-- Local bucket slot within its chunk $C_t$, taking values in `Fin L`. -/
def localBucketIndex (L : ℕ) (hL : 0 < L) (j : ℤ) : Fin L :=
  ⟨(j % (L : ℤ)).toNat, by
    have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
    have hnn : 0 ≤ j % (L : ℤ) := Int.emod_nonneg j (ne_of_gt hL0)
    have hlt : j % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos j hL0
    omega⟩

/-- Normalized bucket weight $w'(B_j) = w(B_j) \cdot b^{-t L}$ inside chunk $C_t$
(`main.tex:351`). -/
noncomputable def normWeight (b L : ℕ) (t : ℤ) (wB : ℝ) : ℝ :=
  wB * (b : ℝ) ^ (-(t * (L : ℤ)))

/-- Multiplicative formula for `normWeight`. -/
theorem normWeight_eq_mul (b L : ℕ) (t : ℤ) (wB : ℝ) :
    normWeight b L t wB = wB * (b : ℝ) ^ (-(t * (L : ℤ))) := by
  rfl

/-- Every positive weight $w > 0$ falls strictly inside $(b^{\mathrm{bucketIndex}\,b\,w},
b^{\mathrm{bucketIndex}\,b\,w + 1}]$. -/
theorem bucketIndex_bounds {b : ℕ} (hb : 2 ≤ b) {w : ℝ} (hw : 0 < w) :
    (b : ℝ) ^ (bucketIndex b w) < w ∧ w ≤ (b : ℝ) ^ (bucketIndex b w + 1) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  set k : ℤ := ⌈Real.logb (b : ℝ) w⌉
  have hlt : ((k - 1 : ℤ) : ℝ) < Real.logb (b : ℝ) w := by
    have hceil : (k : ℝ) < Real.logb (b : ℝ) w + 1 := Int.ceil_lt_add_one (Real.logb (b : ℝ) w)
    push_cast
    linarith
  have hle : Real.logb (b : ℝ) w ≤ (k : ℝ) := Int.le_ceil _
  have hlo : (b : ℝ) ^ (k - 1 : ℤ) < w := by
    rw [← Real.rpow_intCast (b : ℝ) (k - 1), ← Real.rpow_logb hb0 (ne_of_gt hb1) hw]
    exact Real.rpow_lt_rpow_of_exponent_lt hb1 hlt
  have hhi : w ≤ (b : ℝ) ^ (k : ℤ) := by
    rw [← Real.rpow_intCast (b : ℝ) k, ← Real.rpow_logb hb0 (ne_of_gt hb1) hw]
    exact Real.rpow_le_rpow_of_exponent_le hb1.le hle
  refine ⟨hlo, ?_⟩
  have heq : bucketIndex b w + 1 = k := by unfold bucketIndex; omega
  rw [heq]
  exact hhi

/-- Uniqueness of `bucketIndex`: if $b^j < w \le b^{j+1}$ then `bucketIndex b w = j`. -/
theorem bucketIndex_unique {b : ℕ} (hb : 2 ≤ b) {w : ℝ} {j : ℤ}
    (hlo : (b : ℝ) ^ j < w) (hhi : w ≤ (b : ℝ) ^ (j + 1)) :
    bucketIndex b w = j := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hw : 0 < w := lt_trans (zpow_pos (by linarith) j) hlo
  have hbd := bucketIndex_bounds hb hw
  have h1 : (b : ℝ) ^ j < (b : ℝ) ^ (bucketIndex b w + 1) := lt_of_lt_of_le hlo hbd.2
  have h2 : (b : ℝ) ^ (bucketIndex b w) < (b : ℝ) ^ (j + 1) := lt_of_lt_of_le hbd.1 hhi
  have hlt1 : j < bucketIndex b w + 1 := (zpow_lt_zpow_iff_right₀ hb1).mp h1
  have hlt2 : bucketIndex b w < j + 1 := (zpow_lt_zpow_iff_right₀ hb1).mp h2
  omega

/-- Monotonicity of `bucketIndex` on positive weights. -/
theorem bucketIndex_mono {b : ℕ} (hb : 2 ≤ b) {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hle : w₁ ≤ w₂) :
    bucketIndex b w₁ ≤ bucketIndex b w₂ := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have h1 := bucketIndex_bounds hb hw₁
  have h2 := bucketIndex_bounds hb (lt_of_lt_of_le hw₁ hle)
  have hlt : (b : ℝ) ^ (bucketIndex b w₁) < (b : ℝ) ^ (bucketIndex b w₂ + 1) :=
    lt_of_lt_of_le h1.1 (hle.trans h2.2)
  have := (zpow_lt_zpow_iff_right₀ hb1).mp hlt
  omega

/-- Exact decomposition $j = t L + \mathrm{localBucketIndex}\,L\,j$. -/
theorem chunkIndex_mul_add_local {L : ℕ} (hL : 0 < L) (j : ℤ) :
    chunkIndex L j * (L : ℤ) + ((localBucketIndex L hL j).val : ℤ) = j := by
  unfold chunkIndex localBucketIndex
  have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
  have hnn : 0 ≤ j % (L : ℤ) := Int.emod_nonneg j (ne_of_gt hL0)
  have hdiv : (L : ℤ) * (j / (L : ℤ)) + j % (L : ℤ) = j := Int.mul_ediv_add_emod j (L : ℤ)
  have hto : ((j % (L : ℤ)).toNat : ℤ) = j % (L : ℤ) := Int.toNat_of_nonneg hnn
  dsimp only
  rw [hto]
  linarith

/-- Chunk boundary inequality $t L \le j \le (t + 1) L - 1$ (`main.tex:343`). -/
theorem chunkIndex_bounds {L : ℕ} (hL : 0 < L) (j : ℤ) :
    chunkIndex L j * (L : ℤ) ≤ j ∧ j ≤ (chunkIndex L j + 1) * (L : ℤ) - 1 := by
  have heq := chunkIndex_mul_add_local hL j
  have hlt : ((localBucketIndex L hL j).val : ℤ) < (L : ℤ) := by
    exact_mod_cast (localBucketIndex L hL j).isLt
  have hnn : (0 : ℤ) ≤ ((localBucketIndex L hL j).val : ℤ) := Nat.cast_nonneg _
  constructor <;> linarith

/-- Reconstruction of bucket index from chunk index `t` and local slot `k : Fin L`. -/
theorem chunkIndex_of_mul_add {L : ℕ} (hL : 0 < L) (t : ℤ) (k : Fin L) :
    chunkIndex L (t * (L : ℤ) + (k.val : ℤ)) = t ∧
    localBucketIndex L hL (t * (L : ℤ) + (k.val : ℤ)) = k := by
  have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
  have hk0 : (0 : ℤ) ≤ (k.val : ℤ) := Nat.cast_nonneg _
  have hklt : (k.val : ℤ) < (L : ℤ) := by exact_mod_cast k.isLt
  have hdiv : (t * (L : ℤ) + (k.val : ℤ)) / (L : ℤ) = t := by
    rw [add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hL0),
      Int.ediv_eq_zero_of_lt hk0 hklt, zero_add]
  have hmod : (t * (L : ℤ) + (k.val : ℤ)) % (L : ℤ) = (k.val : ℤ) := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hk0 hklt]
  refine ⟨hdiv, Fin.ext ?_⟩
  unfold localBucketIndex
  dsimp only
  rw [hmod]
  exact Int.toNat_natCast k.val

/-- Monotonicity of `chunkIndex`. -/
theorem chunkIndex_mono {L : ℕ} (hL : 0 < L) {j₁ j₂ : ℤ} (h : j₁ ≤ j₂) :
    chunkIndex L j₁ ≤ chunkIndex L j₂ := by
  have h1 := chunkIndex_bounds hL j₁
  have h2 := chunkIndex_bounds hL j₂
  have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
  have hlt : chunkIndex L j₁ * (L : ℤ) < (chunkIndex L j₂ + 1) * (L : ℤ) := by linarith
  have := (mul_lt_mul_iff_left₀ hL0).mp hlt
  omega

/-- Lower bound $1 < w'(B_j)$ for any nonempty bucket $B_j$ in chunk $C_t$ (`main.tex:352`). -/
theorem normWeight_gt_one {α : Type*} {b L : ℕ} (hb : 2 ≤ b) (hL : 0 < L) {t : ℤ}
    {B : Finset α} {w : α → ℝ} (hne : B.Nonempty)
    (hB : ∀ v ∈ B, 0 < w v ∧ chunkIndex L (bucketIndex b (w v)) = t) :
    1 < normWeight b L t (∑ v ∈ B, w v) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  obtain ⟨v₀, hv₀⟩ := hne
  have hv0_pos : 0 < w v₀ := (hB v₀ hv₀).1
  have hv0_lo : (b : ℝ) ^ (bucketIndex b (w v₀)) < w v₀ := (bucketIndex_bounds hb hv0_pos).1
  have hj_ge : t * (L : ℤ) ≤ bucketIndex b (w v₀) := by
    rw [← (hB v₀ hv₀).2]; exact (chunkIndex_bounds hL _).1
  have hpow_le : (b : ℝ) ^ (t * (L : ℤ)) ≤ (b : ℝ) ^ (bucketIndex b (w v₀)) :=
    zpow_le_zpow_right₀ hb1.le hj_ge
  have hv0_gt : (b : ℝ) ^ (t * (L : ℤ)) < w v₀ := lt_of_le_of_lt hpow_le hv0_lo
  have hsum_ge : w v₀ ≤ ∑ v ∈ B, w v :=
    Finset.single_le_sum (fun v hv => (hB v hv).1.le) hv₀
  have hsum_gt : (b : ℝ) ^ (t * (L : ℤ)) < ∑ v ∈ B, w v := lt_of_lt_of_le hv0_gt hsum_ge
  unfold normWeight
  have hpos : 0 < (b : ℝ) ^ (-(t * (L : ℤ))) := zpow_pos hb0 _
  calc (1 : ℝ) = (b : ℝ) ^ (t * (L : ℤ)) * (b : ℝ) ^ (-(t * (L : ℤ))) := by
        rw [← zpow_add₀ (ne_of_gt hb0), add_neg_cancel, zpow_zero]
    _ < (∑ v ∈ B, w v) * (b : ℝ) ^ (-(t * (L : ℤ))) := mul_lt_mul_of_pos_right hsum_gt hpos

/-- Upper bound $w'(B_j) \le M \cdot b^L$ for any bucket $B_j$ in chunk $C_t$ with $|B_j| \le M$
(`main.tex:352`). -/
theorem normWeight_le {α : Type*} {b L M : ℕ} (hb : 2 ≤ b) (hL : 0 < L) {t : ℤ}
    {B : Finset α} {w : α → ℝ} (hcard : B.card ≤ M)
    (hB : ∀ v ∈ B, 0 < w v ∧ chunkIndex L (bucketIndex b (w v)) = t) :
    normWeight b L t (∑ v ∈ B, w v) ≤ (M : ℝ) * (b : ℝ) ^ L := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hterm : ∀ v ∈ B, w v ≤ (b : ℝ) ^ ((t + 1) * (L : ℤ)) := by
    intro v hv
    have hhi := (bucketIndex_bounds hb (hB v hv).1).2
    have hj_le : bucketIndex b (w v) + 1 ≤ (t + 1) * (L : ℤ) := by
      have := (chunkIndex_bounds hL (bucketIndex b (w v))).2
      rw [(hB v hv).2] at this
      omega
    exact hhi.trans (zpow_le_zpow_right₀ hb1.le hj_le)
  have hsum : ∑ v ∈ B, w v ≤ (M : ℝ) * (b : ℝ) ^ ((t + 1) * (L : ℤ)) := by
    calc ∑ v ∈ B, w v ≤ ∑ _v ∈ B, (b : ℝ) ^ ((t + 1) * (L : ℤ)) := Finset.sum_le_sum hterm
      _ = (B.card : ℝ) * (b : ℝ) ^ ((t + 1) * (L : ℤ)) := by simp
      _ ≤ (M : ℝ) * (b : ℝ) ^ ((t + 1) * (L : ℤ)) := by
          gcongr
  unfold normWeight
  have hpos : 0 ≤ (b : ℝ) ^ (-(t * (L : ℤ))) := (zpow_pos hb0 _).le
  calc (∑ v ∈ B, w v) * (b : ℝ) ^ (-(t * (L : ℤ)))
      ≤ (M : ℝ) * (b : ℝ) ^ ((t + 1) * (L : ℤ)) * (b : ℝ) ^ (-(t * (L : ℤ))) :=
        mul_le_mul_of_nonneg_right hsum hpos
    _ = (M : ℝ) * ((b : ℝ) ^ ((t + 1) * (L : ℤ)) * (b : ℝ) ^ (-(t * (L : ℤ)))) := by ring
    _ = (M : ℝ) * (b : ℝ) ^ L := by
        rw [← zpow_add₀ (ne_of_gt hb0)]
        have hexp : (t + 1) * (L : ℤ) + -(t * (L : ℤ)) = (L : ℤ) := by ring
        rw [hexp, zpow_natCast]

/-- Normalized weight ratio equals raw weight ratio inside chunk $C_t$. -/
theorem normWeight_div_eq {b L : ℕ} (hb : 2 ≤ b) (t : ℤ) (x y : ℝ) :
    normWeight b L t x / normWeight b L t y = x / y := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  unfold normWeight
  exact mul_div_mul_right x y (ne_of_gt (zpow_pos hb0 _))

/-- Non-significant chunk ratio (`main.tex:359`): every element in a chunk $C_t$ with $t \le r - 3$
has $w(v) / W < b^{-2L}$. -/
theorem subcritical_ratio_lt {b L : ℕ} (hb : 2 ≤ b) (hL : 0 < L) {r : ℤ} {wv wmax W : ℝ}
    (hwv : 0 < wv) (hwmax : 0 < wmax) (hmaxW : wmax ≤ W)
    (ht : chunkIndex L (bucketIndex b wv) ≤ r - 3)
    (hr : chunkIndex L (bucketIndex b wmax) = r) :
    wv / W < 1 / ((b ^ L : ℝ) ^ 2) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hWpos : 0 < W := lt_of_lt_of_le hwmax hmaxW
  have hv_hi : wv ≤ (b : ℝ) ^ ((r - 2) * (L : ℤ)) := by
    have h1 := (bucketIndex_bounds hb hwv).2
    have h2 := (chunkIndex_bounds hL (bucketIndex b wv)).2
    have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
    have hj : bucketIndex b wv + 1 ≤ (r - 2) * (L : ℤ) := by nlinarith
    exact h1.trans (zpow_le_zpow_right₀ hb1.le hj)
  have hmax_lo : (b : ℝ) ^ (r * (L : ℤ)) < wmax := by
    have h1 := (bucketIndex_bounds hb hwmax).1
    have h2 := (chunkIndex_bounds hL (bucketIndex b wmax)).1
    rw [hr] at h2
    exact lt_of_le_of_lt (zpow_le_zpow_right₀ hb1.le h2) h1
  have hW_gt : (b : ℝ) ^ (r * (L : ℤ)) < W := lt_of_lt_of_le hmax_lo hmaxW
  have hbL_pos : 0 < (b ^ L : ℝ) ^ 2 := by positivity
  rw [div_lt_div_iff₀ hWpos hbL_pos, one_mul]
  have hpow : (b : ℝ) ^ ((r - 2) * (L : ℤ)) * (b ^ L : ℝ) ^ 2 = (b : ℝ) ^ (r * (L : ℤ)) := by
    have hsq : ((b ^ L : ℝ) ^ 2) = (b : ℝ) ^ (2 * (L : ℤ)) := by
      rw [← pow_mul, ← zpow_natCast]
      congr 1; push_cast; ring
    rw [hsq, ← zpow_add₀ (ne_of_gt hb0)]
    congr 1; ring
  calc wv * (b ^ L : ℝ) ^ 2 ≤ (b : ℝ) ^ ((r - 2) * (L : ℤ)) * (b ^ L : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hv_hi hbL_pos.le
    _ = (b : ℝ) ^ (r * (L : ℤ)) := hpow
    _ < W := hW_gt

/-- Top-chunk localization (`main.tex:428`): if every element of nonempty $S$ has positive weight,
$r$ is the maximum chunk index among $S$, $W = \sum_{v \in S} w(v)$, and
$x = \mathrm{chunkIndex}\,L\,(\mathrm{bucketIndex}\,b\,W)$:
- whenever $|S| \le 4 b^L$, $x - 3 \le r \le x$;
- whenever $|S| \le b^L$, $x - 2 \le r \le x$. -/
theorem topChunk_bounds {α : Type*} {b L : ℕ} (hb : 2 ≤ b) (hL : 0 < L)
    {S : Finset α} {w : α → ℝ} {r : ℤ}
    (hpos : ∀ v ∈ S, 0 < w v)
    (hmax : ∀ v ∈ S, chunkIndex L (bucketIndex b (w v)) ≤ r)
    (hatt : ∃ v ∈ S, chunkIndex L (bucketIndex b (w v)) = r) :
    let W := ∑ v ∈ S, w v
    let x := chunkIndex L (bucketIndex b W)
    r ≤ x ∧ (S.card ≤ 4 * b ^ L → x - 3 ≤ r) ∧ (S.card ≤ b ^ L → x - 2 ≤ r) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  obtain ⟨v₀, hv₀S, hv₀r⟩ := hatt
  set W := ∑ v ∈ S, w v
  have hWpos : 0 < W := lt_of_lt_of_le (hpos v₀ hv₀S)
    (Finset.single_le_sum (fun v hv => (hpos v hv).le) hv₀S)
  set jW := bucketIndex b W
  set x := chunkIndex L jW
  have hWbd := bucketIndex_bounds hb hWpos
  have hr_le : r ≤ x := by
    have hv0_le_W : w v₀ ≤ W := Finset.single_le_sum (fun v hv => (hpos v hv).le) hv₀S
    have hj_le : bucketIndex b (w v₀) ≤ jW := bucketIndex_mono hb (hpos v₀ hv₀S) hv0_le_W
    rw [← hv₀r]
    exact chunkIndex_mono hL hj_le
  have hsum_le : W ≤ (S.card : ℝ) * (b : ℝ) ^ ((r + 1) * (L : ℤ)) := by
    have hterm : ∀ v ∈ S, w v ≤ (b : ℝ) ^ ((r + 1) * (L : ℤ)) := by
      intro v hv
      have h1 := (bucketIndex_bounds hb (hpos v hv)).2
      have h2 := (chunkIndex_bounds hL (bucketIndex b (w v))).2
      have h3 := hmax v hv
      have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
      have hj : bucketIndex b (w v) + 1 ≤ (r + 1) * (L : ℤ) := by nlinarith
      exact h1.trans (zpow_le_zpow_right₀ hb1.le hj)
    calc W ≤ ∑ _v ∈ S, (b : ℝ) ^ ((r + 1) * (L : ℤ)) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (b : ℝ) ^ ((r + 1) * (L : ℤ)) := by simp
  refine ⟨hr_le, ?_, ?_⟩
  · intro hcard
    have h4 : (S.card : ℝ) ≤ (b : ℝ) ^ ((L + 2 : ℕ) : ℤ) := by
      have hnat : S.card ≤ b ^ (L + 2) := by
        calc S.card ≤ 4 * b ^ L := hcard
          _ ≤ b ^ 2 * b ^ L := Nat.mul_le_mul_right _ (by nlinarith)
          _ = b ^ (L + 2) := by rw [← pow_add]; ring_nf
      rw [zpow_natCast]; exact_mod_cast hnat
    have hlt : (b : ℝ) ^ jW < (b : ℝ) ^ ((r + 2) * (L : ℤ) + 2) := by
      calc (b : ℝ) ^ jW < W := hWbd.1
        _ ≤ (S.card : ℝ) * (b : ℝ) ^ ((r + 1) * (L : ℤ)) := hsum_le
        _ ≤ (b : ℝ) ^ ((L + 2 : ℕ) : ℤ) * (b : ℝ) ^ ((r + 1) * (L : ℤ)) :=
            mul_le_mul_of_nonneg_right h4 (zpow_pos hb0 _).le
        _ = (b : ℝ) ^ ((r + 2) * (L : ℤ) + 2) := by
            rw [← zpow_add₀ (ne_of_gt hb0)]; congr 1; push_cast; ring
    have hjW_lt : jW < (r + 2) * (L : ℤ) + 2 := (zpow_lt_zpow_iff_right₀ hb1).mp hlt
    have hx_le := (chunkIndex_bounds hL jW).1
    have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
    have hlt_x : x < r + 4 := (mul_lt_mul_iff_left₀ hL0).mp (by nlinarith)
    dsimp only [x, jW, W] at hlt_x ⊢
    omega
  · intro hcard
    have hcard' : (S.card : ℝ) ≤ (b : ℝ) ^ (L : ℤ) := by
      rw [zpow_natCast]; exact_mod_cast hcard
    have hlt : (b : ℝ) ^ jW < (b : ℝ) ^ ((r + 2) * (L : ℤ)) := by
      calc (b : ℝ) ^ jW < W := hWbd.1
        _ ≤ (S.card : ℝ) * (b : ℝ) ^ ((r + 1) * (L : ℤ)) := hsum_le
        _ ≤ (b : ℝ) ^ (L : ℤ) * (b : ℝ) ^ ((r + 1) * (L : ℤ)) :=
            mul_le_mul_of_nonneg_right hcard' (zpow_pos hb0 _).le
        _ = (b : ℝ) ^ ((r + 2) * (L : ℤ)) := by
            rw [← zpow_add₀ (ne_of_gt hb0)]; congr 1; ring
    have hjW_lt : jW < (r + 2) * (L : ℤ) := (zpow_lt_zpow_iff_right₀ hb1).mp hlt
    have hx_le := (chunkIndex_bounds hL jW).1
    have hL0 : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hL
    have hlt_x : x < r + 3 := (mul_lt_mul_iff_left₀ hL0).mp (by nlinarith)
    dsimp only [x, jW, W] at hlt_x ⊢
    omega

/-- Heavy-bucket localization and size bound: for $j_W = \mathrm{bucketIndex}\,b\,W$:
1. Every nonempty bucket $B_j$ satisfies $j \le j_W$.
2. Every bucket $B_j$ with $j \in \{j_W, j_W - 1\}$ has $|B_j| < 2 b$ (in fact $|B_j| < b^2$).
3. Every bucket $B_j$ with $j \le j_W - 2$ satisfies $b^{j+1} \le W / 2$, hence
   $c \cdot b^{j+1} / W \le 1 / 2$ for all $c \in (0, 1]$. -/
theorem heavyBucket_bounds {α : Type*} {b : ℕ} (hb : 2 ≤ b) {W c : ℝ} (hW : 0 < W)
    (hc1 : c ≤ 1) {j : ℤ} :
    let jW := bucketIndex b W
    (∀ (B : Finset α) (w : α → ℝ), B.Nonempty → (∑ v ∈ B, w v) ≤ W →
      (∀ v ∈ B, 0 < w v ∧ bucketIndex b (w v) = j) → j ≤ jW) ∧
    ((j = jW ∨ j = jW - 1) → ∀ (B : Finset α) (w : α → ℝ), (∑ v ∈ B, w v) ≤ W →
      (∀ v ∈ B, 0 < w v ∧ bucketIndex b (w v) = j) → B.card < b ^ 2) ∧
    (j ≤ jW - 2 → c * (b : ℝ) ^ (j + 1) / W ≤ 1 / 2) := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hWbd := bucketIndex_bounds hb hW
  set jW := bucketIndex b W
  refine ⟨?_, ?_, ?_⟩
  · intro B w ⟨v₀, hv₀⟩ hsum hB
    have hv_le : w v₀ ≤ W :=
      (Finset.single_le_sum (fun v hv => (hB v hv).1.le) hv₀).trans hsum
    rw [← (hB v₀ hv₀).2]
    exact bucketIndex_mono hb (hB v₀ hv₀).1 hv_le
  · rintro hj B w hsum hB
    by_cases hne : B.Nonempty
    · have hlow : (B.card : ℝ) * (b : ℝ) ^ j < ∑ v ∈ B, w v := by
        calc (B.card : ℝ) * (b : ℝ) ^ j = ∑ _v ∈ B, (b : ℝ) ^ j := by simp
          _ < ∑ v ∈ B, w v := Finset.sum_lt_sum_of_nonempty hne fun v hv => by
              have := (bucketIndex_bounds hb (hB v hv).1).1
              rwa [(hB v hv).2] at this
      have hcard_lt : (B.card : ℝ) * (b : ℝ) ^ j < (b : ℝ) ^ (jW + 1) :=
        lt_of_lt_of_le hlow (hsum.trans hWbd.2)
      have hjW_le : jW + 1 ≤ j + 2 := by omega
      have hpow_le : (b : ℝ) ^ (jW + 1) ≤ (b : ℝ) ^ (j + 2) := zpow_le_zpow_right₀ hb1.le hjW_le
      have hlt2 : (B.card : ℝ) * (b : ℝ) ^ j < (b : ℝ) ^ (2 : ℕ) * (b : ℝ) ^ j := by
        calc (B.card : ℝ) * (b : ℝ) ^ j < (b : ℝ) ^ (jW + 1) := hcard_lt
          _ ≤ (b : ℝ) ^ (j + 2) := hpow_le
          _ = (b : ℝ) ^ (2 : ℕ) * (b : ℝ) ^ j := by
              rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt hb0)]; congr 1; omega
      have hreal : (B.card : ℝ) < ((b ^ 2 : ℕ) : ℝ) := by
        have := lt_of_mul_lt_mul_right hlt2 (zpow_pos hb0 j).le
        simpa using this
      exact_mod_cast hreal
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      nlinarith
  · intro hj
    have hpow1 : (b : ℝ) ^ (j + 1) ≤ (b : ℝ) ^ (jW - 1) :=
      zpow_le_zpow_right₀ hb1.le (by omega)
    have h2pow : 2 * (b : ℝ) ^ (jW - 1) ≤ (b : ℝ) ^ jW := by
      have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      calc 2 * (b : ℝ) ^ (jW - 1) ≤ (b : ℝ) * (b : ℝ) ^ (jW - 1) :=
            mul_le_mul_of_nonneg_right hb2 (zpow_pos hb0 _).le
        _ = (b : ℝ) ^ jW := by
            rw [← zpow_one_add₀ (ne_of_gt hb0)]; congr 1; omega
    have hnum : c * (b : ℝ) ^ (j + 1) ≤ W / 2 := by
      have hpos_p : 0 ≤ (b : ℝ) ^ (j + 1) := (zpow_pos hb0 _).le
      calc c * (b : ℝ) ^ (j + 1) ≤ 1 * (b : ℝ) ^ (j + 1) :=
            mul_le_mul_of_nonneg_right hc1 hpos_p
        _ = (b : ℝ) ^ (j + 1) := one_mul _
        _ ≤ (b : ℝ) ^ (jW - 1) := hpow1
        _ ≤ (b : ℝ) ^ jW / 2 := by linarith
        _ ≤ W / 2 := by linarith [hWbd.1]
    rw [div_le_iff₀ hW]
    linarith

/-! ### Section 2: Probability Envelope Inequality and Independent-Union Combinators -/

/-- Elementary union-bound inequality: $1 - (1 - q)^m \le m \cdot q$ for $q \in [0, 1]$. -/
theorem one_sub_pow_le_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ m : ℕ, 1 - (1 - q) ^ m ≤ (m : ℝ) * q
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_pow_le_mul hq0 hq1 m
    have h1q : 0 ≤ 1 - q := by linarith
    have hpow : (1 - q) ^ m ≤ 1 := pow_le_one₀ h1q (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

/-- Elementary bound $e^{-2x} \le 1 - x$ on $[0, 1/2]$ (proved directly from $1 + 2x \le e^{2x}$).
-/
theorem exp_neg_two_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x); linarith
  have hquad : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h1 : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    hquad.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  have hpos : 0 < Real.exp (-2 * x) := Real.exp_pos _
  calc Real.exp (-2 * x) = 1 * Real.exp (-2 * x) := (one_mul _).symm
    _ ≤ (1 - x) * Real.exp (2 * x) * Real.exp (-2 * x) :=
        mul_le_mul_of_nonneg_right h1 hpos.le
    _ = (1 - x) * (Real.exp (2 * x) * Real.exp (-2 * x)) := by ring
    _ = 1 - x := by rw [← Real.exp_add]; simp

/-- Key probability-envelope inequality for repaired Lemma 3: whenever $\bar{p} \in [0, 1/2]$,
$q \in [0, 1]$, and $t \bar{p} \le b q$, we have
$1 - (1 - \bar{p})^t \le 1 - (1 - q)^{2b}$. -/
theorem prob_envelope_ineq {b t : ℕ} {pBar q : ℝ}
    (hp0 : 0 ≤ pBar) (hp1 : pBar ≤ 1 / 2) (hq1 : q ≤ 1)
    (hdom : (t : ℝ) * pBar ≤ (b : ℝ) * q) :
    1 - (1 - pBar) ^ t ≤ 1 - (1 - q) ^ (2 * b) := by
  suffices h : (1 - q) ^ (2 * b) ≤ (1 - pBar) ^ t by linarith
  have hq_exp : 1 - q ≤ Real.exp (-q) := by
    have := Real.add_one_le_exp (-q); linarith
  have hleft : (1 - q) ^ (2 * b) ≤ Real.exp (-((2 * b : ℕ) : ℝ) * q) := by
    calc (1 - q) ^ (2 * b) ≤ (Real.exp (-q)) ^ (2 * b) :=
          pow_le_pow_left₀ (by linarith) hq_exp _
      _ = Real.exp (((2 * b : ℕ) : ℝ) * (-q)) := (Real.exp_nat_mul (-q) (2 * b)).symm
      _ = Real.exp (-((2 * b : ℕ) : ℝ) * q) := by congr 1; ring
  have hmid : Real.exp (-((2 * b : ℕ) : ℝ) * q) ≤ Real.exp (-(2 * (t : ℝ) * pBar)) := by
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have hright : Real.exp (-(2 * (t : ℝ) * pBar)) ≤ (1 - pBar) ^ t := by
    calc Real.exp (-(2 * (t : ℝ) * pBar))
        = Real.exp ((t : ℝ) * (-2 * pBar)) := by congr 1; ring
      _ = (Real.exp (-2 * pBar)) ^ t := Real.exp_nat_mul (-2 * pBar) t
      _ ≤ (1 - pBar) ^ t :=
          pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le hp0 hp1) t
  exact hleft.trans (hmid.trans hright)

/-- Independent union of two `ssPMF` distributions on the same ground set `U` is `ssPMF` with
inclusion probabilities $1 - (1 - p(v))(1 - q(v))$. -/
theorem ssPMF_union_indep {α : Type*} [DecidableEq α] (U : Finset α)
    (p q : α → ℝ) (hp0 : ∀ v ∈ U, 0 ≤ p v) (hp1 : ∀ v ∈ U, p v ≤ 1)
    (hq0 : ∀ v ∈ U, 0 ≤ q v) (hq1 : ∀ v ∈ U, q v ≤ 1) :
    ((ssPMF U p hp0 hp1).bind fun A => (ssPMF U q hq0 hq1).map fun B => A ∪ B) =
      ssPMF U (fun v => 1 - (1 - p v) * (1 - q v))
        (fun v hv => by nlinarith [hp0 v hv, hp1 v hv, hq0 v hv, hq1 v hv])
        (fun v hv => by nlinarith [hp0 v hv, hp1 v hv, hq0 v hv, hq1 v hv]) := by
  induction U using Finset.induction_on with
  | empty =>
    simp [ssPMF_empty]
  | insert a U ha ih =>
    have hp0' : ∀ v ∈ U, 0 ≤ p v := fun v hv => hp0 v (Finset.mem_insert_of_mem hv)
    have hp1' : ∀ v ∈ U, p v ≤ 1 := fun v hv => hp1 v (Finset.mem_insert_of_mem hv)
    have hq0' : ∀ v ∈ U, 0 ≤ q v := fun v hv => hq0 v (Finset.mem_insert_of_mem hv)
    have hq1' : ∀ v ∈ U, q v ≤ 1 := fun v hv => hq1 v (Finset.mem_insert_of_mem hv)
    have hpa0 : 0 ≤ p a := hp0 a (Finset.mem_insert_self a U)
    have hpa1 : p a ≤ 1 := hp1 a (Finset.mem_insert_self a U)
    have hqa0 : 0 ≤ q a := hq0 a (Finset.mem_insert_self a U)
    have hqa1 : q a ≤ 1 := hq1 a (Finset.mem_insert_self a U)
    rw [ssPMF_insert ha hp0 hp1, ssPMF_insert ha hq0 hq1, ssPMF_insert ha]
    have hcoin_or :
        ((Cslib.Probability.PMF.coin (mkUnitProb (p a) hpa0 hpa1)).bind fun b₁ =>
          (Cslib.Probability.PMF.coin (mkUnitProb (q a) hqa0 hqa1)).map fun b₂ => b₁ || b₂) =
        Cslib.Probability.PMF.coin
          (mkUnitProb (1 - (1 - p a) * (1 - q a))
            (by nlinarith) (by nlinarith)) := by
      ext b
      simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
        Cslib.Probability.PMF.coin_apply, mkUnitProb_coe]
      cases b with
      | false =>
        simp only [Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          mul_zero, add_zero, zero_add]
        rw [← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring
      | true =>
        simp only [Bool.or_true, Bool.or_false, Bool.true_eq_false, Bool.false_eq_true,
          ↓reduceIte, add_zero]
        rw [mul_add, ← ENNReal.ofReal_mul hpa0, ← ENNReal.ofReal_mul hpa0,
          ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_add (by positivity) (by nlinarith),
          ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
        congr 1; ring
    have hstep1 :
        ((Cslib.Probability.PMF.coin (mkUnitProb (p a) hpa0 hpa1)).bind fun b₁ =>
          (ssPMF U p hp0' hp1').bind fun A =>
          (Cslib.Probability.PMF.coin (mkUnitProb (q a) hqa0 hqa1)).bind fun b₂ =>
          (ssPMF U q hq0' hq1').map fun B =>
            (if b₁ then Insert.insert a A else A) ∪ (if b₂ then Insert.insert a B else B)) =
        ((Cslib.Probability.PMF.coin (mkUnitProb (p a) hpa0 hpa1)).bind fun b₁ =>
          (Cslib.Probability.PMF.coin (mkUnitProb (q a) hqa0 hqa1)).bind fun b₂ =>
          (ssPMF U p hp0' hp1').bind fun A =>
          (ssPMF U q hq0' hq1').map fun B =>
            if b₁ || b₂ then Insert.insert a (A ∪ B) else A ∪ B) := by
      congr 1; funext b₁
      rw [PMF.bind_comm]
      congr 1; funext b₂
      congr 1; funext A
      congr 1; funext B
      cases b₁ <;> cases b₂ <;> simp [Finset.insert_union, Finset.union_insert]
    calc _ = ((Cslib.Probability.PMF.coin (mkUnitProb (p a) hpa0 hpa1)).bind fun b₁ =>
              (ssPMF U p hp0' hp1').bind fun A =>
              (Cslib.Probability.PMF.coin (mkUnitProb (q a) hqa0 hqa1)).bind fun b₂ =>
              (ssPMF U q hq0' hq1').map fun B =>
                (if b₁ then Insert.insert a A else A) ∪
                  (if b₂ then Insert.insert a B else B)) := by
            simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp]
            rfl
      _ = ((Cslib.Probability.PMF.coin (mkUnitProb (p a) hpa0 hpa1)).bind fun b₁ =>
            (Cslib.Probability.PMF.coin (mkUnitProb (q a) hqa0 hqa1)).bind fun b₂ =>
            (ssPMF U p hp0' hp1').bind fun A =>
            (ssPMF U q hq0' hq1').map fun B =>
              if b₁ || b₂ then Insert.insert a (A ∪ B) else A ∪ B) := hstep1
      _ = ((Cslib.Probability.PMF.coin (mkUnitProb (p a) hpa0 hpa1)).bind fun b₁ =>
            (Cslib.Probability.PMF.coin (mkUnitProb (q a) hqa0 hqa1)).bind fun b₂ =>
            ((ssPMF U p hp0' hp1').bind fun A =>
              (ssPMF U q hq0' hq1').map fun B => A ∪ B).map fun S =>
              if b₁ || b₂ then Insert.insert a S else S) := by
            congr 1; funext b₁; congr 1; funext b₂
            simp only [PMF.map_bind, PMF.map_comp]
            rfl
      _ = ((Cslib.Probability.PMF.coin (mkUnitProb (p a) hpa0 hpa1)).bind fun b₁ =>
            (Cslib.Probability.PMF.coin (mkUnitProb (q a) hqa0 hqa1)).map fun b₂ => b₁ || b₂).bind
            fun b =>
            (ssPMF U (fun v => 1 - (1 - p v) * (1 - q v))
              (fun v hv => by nlinarith [hp0' v hv, hp1' v hv, hq0' v hv, hq1' v hv])
              (fun v hv => by nlinarith [hp0' v hv, hp1' v hv, hq0' v hv, hq1' v hv])).map fun S =>
              if b then Insert.insert a S else S := by
            rw [ih hp0' hp1' hq0' hq1']
            simp only [PMF.bind_bind, PMF.bind_map]
            rfl
      _ = _ := by rw [hcoin_or]

/-- Run a `CostedPMF (Finset β)` independently `m` times and return the union of all `m` samples.
-/
noncomputable def repeatUnionCosted {β : Type*} [DecidableEq β] :
    ℕ → CostedPMF (Finset β) → CostedPMF (Finset β)
  | 0, _ => pureCost ∅ 1
  | m + 1, c =>
    seq c fun A =>
      mapOut (fun B => A ∪ B) (repeatUnionCosted m c)

/-- Output distribution of `repeatUnionCosted m c` on an `ssPMF`: each element is included
independently with probability $1 - (1 - p(v))^m$. -/
theorem output_repeatUnionCosted {β : Type*} [DecidableEq β] (U : Finset β)
    (p : β → ℝ) (hp0 : ∀ v ∈ U, 0 ≤ p v) (hp1 : ∀ v ∈ U, p v ≤ 1)
    (c : CostedPMF (Finset β)) (hc : c.output = ssPMF U p hp0 hp1) :
    ∀ m : ℕ, (repeatUnionCosted m c).output =
      ssPMF U (fun v => 1 - (1 - p v) ^ m)
        (fun v hv => by
          have : (1 - p v) ^ m ≤ 1 := pow_le_one₀ (by linarith [hp1 v hv]) (by linarith [hp0 v hv])
          linarith)
        (fun v hv => by
          have : 0 ≤ (1 - p v) ^ m := pow_nonneg (by linarith [hp1 v hv]) m
          linarith)
  | 0 => by
    simp only [repeatUnionCosted, output_pureCost, pow_zero, sub_self]
    ext X
    by_cases hX : X = ∅
    · subst hX
      rw [PMF.pure_apply_self, ssPMF_apply_of_subset _ _ (Finset.empty_subset U)]
      simp
    · rw [PMF.pure_apply_of_ne _ _ hX]
      by_cases hsub : X ⊆ U
      · rw [ssPMF_apply_of_subset _ _ hsub]
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hX
        have hzero : (∏ x ∈ X, ENNReal.ofReal (0 : ℝ)) = 0 :=
          Finset.prod_eq_zero hv (by simp)
        rw [hzero, zero_mul]
      · rw [ssPMF_apply_of_not_subset _ _ hsub]
  | m + 1 => by
    rw [repeatUnionCosted, output_seq, hc]
    simp_rw [output_mapOut, output_repeatUnionCosted U p hp0 hp1 c hc m]
    rw [ssPMF_union_indep]
    refine ssPMF_congr fun v _ => ?_
    rw [pow_succ']
    ring

/-- Expected time of `repeatUnionCosted m c` equals $m \cdot \mathbb{E}[\mathrm{time}(c)] + 1$. -/
theorem expectedTime_repeatUnionCosted {β : Type*} [DecidableEq β]
    (c : CostedPMF (Finset β)) :
    ∀ m : ℕ, (repeatUnionCosted m c).expectedTime = (m : ℝ≥0∞) * c.expectedTime + 1
  | 0 => by simp [repeatUnionCosted, expectedTime_pureCost]
  | m + 1 => by
    rw [repeatUnionCosted, expectedTime_seq]
    simp_rw [expectedTime_mapOut, expectedTime_repeatUnionCosted c m]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    push_cast
    ring

/-- Sequentially execute `f j` for every `j` in a list `L` and return the union of outputs. -/
noncomputable def seqUnionList {α β : Type*} [DecidableEq α]
    (f : β → CostedPMF (Finset α)) : List β → CostedPMF (Finset α)
  | [] => pureCost ∅ 1
  | j :: js => seq (f j) fun A => mapOut (fun B => A ∪ B) (seqUnionList f js)

/-- Expected time of `seqUnionList f L` equals `1 + ∑_{j ∈ L} E[time(f j)]`. -/
theorem expectedTime_seqUnionList {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : β → CostedPMF (Finset α)) :
    ∀ (L : List β), L.Nodup →
      (seqUnionList f L).expectedTime = 1 + ∑ j ∈ L.toFinset, (f j).expectedTime
  | [], _ => by simp [seqUnionList, expectedTime_pureCost]
  | j :: js, hnd => by
    rw [List.nodup_cons] at hnd
    rw [seqUnionList, expectedTime_seq]
    simp_rw [expectedTime_mapOut, expectedTime_seqUnionList f js hnd.2]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, List.toFinset_cons,
      Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1)]
    ring

/-- Output of `seqUnionList f L` is invariant under list permutation of a nodup list, because
independent Finset unions commute and associate. -/
theorem output_seqUnionList_perm {α β : Type*} [DecidableEq α]
    (f : β → CostedPMF (Finset α)) :
    ∀ {L₁ L₂ : List β}, List.Perm L₁ L₂ →
      (seqUnionList f L₁).output = (seqUnionList f L₂).output := by
  intro L₁ L₂ hperm
  induction hperm with
  | nil => rfl
  | cons x _ ih =>
    simp only [seqUnionList, output_seq, output_mapOut, ih]
  | swap x y l =>
    simp only [seqUnionList, output_seq, output_mapOut, PMF.map_bind, PMF.map_comp]
    rw [PMF.bind_comm]
    congr 1; funext A; congr 1; funext B
    simp only [Function.comp_def]
    congr 1; funext C
    exact Finset.union_left_comm B A C
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Output of `seqUnionList f L` when `L` is `Y.toList` for `Y = insert j₀ Y'` (`j₀ ∉ Y'`). -/
theorem output_seqUnionList_insert {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : β → CostedPMF (Finset α)) {j₀ : β} {Y : Finset β} (hj₀ : j₀ ∉ Y) :
    (seqUnionList f (Insert.insert j₀ Y).toList).output =
      (f j₀).output.bind fun A => (seqUnionList f Y.toList).output.map fun B => A ∪ B := by
  have hperm : List.Perm (Insert.insert j₀ Y).toList (j₀ :: Y.toList) := by
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      (List.nodup_cons.mpr ⟨by simpa [Finset.mem_toList] using hj₀, Finset.nodup_toList Y⟩)]
    intro x; simp [Finset.mem_toList]
  rw [output_seqUnionList_perm f hperm]
  simp only [seqUnionList, output_seq, output_mapOut]

/-- Two-stage bucket query combinator: sample a set `Y : Finset β` of candidate buckets using
`selectCosted`, then execute `bucketStep j` on each `j ∈ Y` and return the union of all outputs. -/
noncomputable def twoStageSelectCosted {α β : Type*} [DecidableEq α]
    (selectCosted : CostedPMF (Finset β)) (bucketStep : β → CostedPMF (Finset α)) :
    CostedPMF (Finset α) :=
  seq selectCosted fun Y => seqUnionList bucketStep Y.toList

/-- Exact output distribution of `twoStageSelectCosted`: if `selectCosted` produces `ssPMF J qStar`,
the bucket sets `B j` (`j ∈ J`) are pairwise disjoint, and for each `j ∈ J` the gated distribution
(run `bucketStep j` with probability `qStar j`, else `∅`) equals `ssPMF (B j) p`, then
`twoStageSelectCosted` produces `ssPMF (J.biUnion B) p`. -/
theorem output_twoStageSelectCosted {α β : Type*} [DecidableEq α] [DecidableEq β]
    (J : Finset β) (qStar : β → ℝ) (hq0 : ∀ j ∈ J, 0 ≤ qStar j) (hq1 : ∀ j ∈ J, qStar j ≤ 1)
    (B : β → Finset α) (hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂))
    (p : α → ℝ) (hp0 : ∀ v ∈ J.biUnion B, 0 ≤ p v) (hp1 : ∀ v ∈ J.biUnion B, p v ≤ 1)
    (selectCosted : CostedPMF (Finset β)) (hsel : selectCosted.output = ssPMF J qStar hq0 hq1)
    (bucketStep : β → CostedPMF (Finset α))
    (hgate : ∀ j (hj : j ∈ J),
      ((Cslib.Probability.PMF.coin (mkUnitProb (qStar j) (hq0 j hj) (hq1 j hj))).bind fun b =>
        if b then (bucketStep j).output else PMF.pure ∅) =
      ssPMF (B j) p
        (fun v hv => hp0 v (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩))
        (fun v hv => hp1 v (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩))) :
    (twoStageSelectCosted selectCosted bucketStep).output = ssPMF (J.biUnion B) p hp0 hp1 := by
  rw [twoStageSelectCosted, output_seq, hsel]
  clear selectCosted hsel
  induction J using Finset.induction_on with
  | empty =>
    simp [ssPMF_empty, seqUnionList, output_pureCost]
  | insert j₀ J hj₀ ih =>
    have hq0' : ∀ j ∈ J, 0 ≤ qStar j := fun j hj => hq0 j (Finset.mem_insert_of_mem hj)
    have hq1' : ∀ j ∈ J, qStar j ≤ 1 := fun j hj => hq1 j (Finset.mem_insert_of_mem hj)
    have hdisj' : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) :=
      fun j₁ h1 j₂ h2 hne =>
        hdisj j₁ (Finset.mem_insert_of_mem h1) j₂ (Finset.mem_insert_of_mem h2) hne
    have hsub_bi : J.biUnion B ⊆ (Insert.insert j₀ J).biUnion B :=
      Finset.biUnion_subset_biUnion_of_subset_left B (Finset.subset_insert j₀ J)
    have hp0' : ∀ v ∈ J.biUnion B, 0 ≤ p v := fun v hv => hp0 v (hsub_bi hv)
    have hp1' : ∀ v ∈ J.biUnion B, p v ≤ 1 := fun v hv => hp1 v (hsub_bi hv)
    have hgate' : ∀ j (hj : j ∈ J),
        ((Cslib.Probability.PMF.coin (mkUnitProb (qStar j) (hq0' j hj) (hq1' j hj))).bind fun b =>
          if b then (bucketStep j).output else PMF.pure ∅) =
        ssPMF (B j) p
          (fun v hv => hp0' v (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩))
          (fun v hv => hp1' v (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩)) :=
      fun j hj => hgate j (Finset.mem_insert_of_mem hj)
    have hih := ih hq0' hq1' hdisj' hp0' hp1' hgate'
    have hdisj0 : Disjoint (B j₀) (J.biUnion B) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj j₀ (Finset.mem_insert_self j₀ J) j (Finset.mem_insert_of_mem hj)
        (fun h => hj₀ (h ▸ hj))
    rw [ssPMF_insert hj₀ hq0 hq1, PMF.bind_bind]
    have hstep : ∀ b : Bool,
        ((ssPMF J qStar hq0' hq1').map (fun Y => if b then Insert.insert j₀ Y else Y)).bind
          (fun Y => (seqUnionList bucketStep Y.toList).output) =
        (if b then (bucketStep j₀).output else PMF.pure ∅).bind fun A =>
          ((ssPMF J qStar hq0' hq1').bind fun Y =>
            (seqUnionList bucketStep Y.toList).output).map fun C => A ∪ C := by
      intro b
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, Finset.empty_union,
          PMF.bind_map, Function.comp_def]
        exact (PMF.map_id _).symm
      | true =>
        simp only [ite_true, PMF.bind_map, Function.comp_def]
        have hYeq : (ssPMF J qStar hq0' hq1').bind
              (fun Y => (seqUnionList bucketStep (Insert.insert j₀ Y).toList).output) =
            (ssPMF J qStar hq0' hq1').bind fun Y =>
              (bucketStep j₀).output.bind fun A =>
                (seqUnionList bucketStep Y.toList).output.map fun C => A ∪ C := by
          ext X
          simp only [PMF.bind_apply]
          refine tsum_congr fun Y => ?_
          by_cases hYsub : Y ⊆ J
          · have hj₀Y : j₀ ∉ Y := fun h => hj₀ (hYsub h)
            rw [output_seqUnionList_insert bucketStep hj₀Y, PMF.bind_apply]
          · rw [ssPMF_apply_of_not_subset _ _ hYsub, zero_mul, zero_mul]
        rw [hYeq, PMF.bind_comm]
        congr 1; funext A
        simp [PMF.map_bind]
    simp_rw [hstep]
    rw [← PMF.bind_bind, hgate j₀ (Finset.mem_insert_self j₀ J), hih]
    have hunion := ssPMF_union_disjoint (p := p) hdisj0
      (fun v hv => hp0 v (by rw [Finset.biUnion_insert]; exact hv))
      (fun v hv => hp1 v (by rw [Finset.biUnion_insert]; exact hv))
    rw [hunion]
    ext X
    have hbi : (Insert.insert j₀ J).biUnion B = B j₀ ∪ J.biUnion B := Finset.biUnion_insert
    by_cases hX : X ⊆ B j₀ ∪ J.biUnion B
    · have hX' : X ⊆ (Insert.insert j₀ J).biUnion B := hbi.symm ▸ hX
      rw [ssPMF_apply_of_subset _ _ hX, ssPMF_apply_of_subset _ _ hX', hbi]
    · have hX' : ¬ X ⊆ (Insert.insert j₀ J).biUnion B := hbi.symm ▸ hX
      rw [ssPMF_apply_of_not_subset _ _ hX, ssPMF_apply_of_not_subset _ _ hX']

/-- Exact expected time of `twoStageSelectCosted`:
`selectCosted.expectedTime + 1 + ∑ j ∈ J, ENNReal.ofReal (qStar j) * (bucketStep j).expectedTime`.
-/
theorem expectedTime_twoStageSelectCosted {α β : Type*} [DecidableEq α] [DecidableEq β]
    (J : Finset β) (qStar : β → ℝ) (hq0 : ∀ j ∈ J, 0 ≤ qStar j) (hq1 : ∀ j ∈ J, qStar j ≤ 1)
    (selectCosted : CostedPMF (Finset β)) (hsel : selectCosted.output = ssPMF J qStar hq0 hq1)
    (bucketStep : β → CostedPMF (Finset α)) :
    (twoStageSelectCosted selectCosted bucketStep).expectedTime =
      selectCosted.expectedTime + 1 +
        ∑ j ∈ J, ENNReal.ofReal (qStar j) * (bucketStep j).expectedTime := by
  rw [twoStageSelectCosted, expectedTime_seq, hsel]
  have hterm : ∀ Y : Finset β,
      (seqUnionList bucketStep Y.toList).expectedTime =
        1 + ∑ j ∈ Y, (bucketStep j).expectedTime := by
    intro Y
    rw [expectedTime_seqUnionList bucketStep Y.toList (Finset.nodup_toList Y),
      Finset.toList_toFinset]
  simp_rw [hterm, mul_add, mul_one]
  rw [tsum_add, PMF.tsum_coe]
  have hsum_swap :
      (∑' Y : Finset β, ssPMF J qStar hq0 hq1 Y * ∑ j ∈ Y, (bucketStep j).expectedTime) =
        ∑ j ∈ J, ENNReal.ofReal (qStar j) * (bucketStep j).expectedTime := by
    have hfin : (∑' Y : Finset β,
          ssPMF J qStar hq0 hq1 Y * ∑ j ∈ Y, (bucketStep j).expectedTime) =
        ∑ Y ∈ J.powerset, ssPMF J qStar hq0 hq1 Y * ∑ j ∈ Y, (bucketStep j).expectedTime := by
      refine tsum_eq_sum fun Y hY => ?_
      rw [Finset.mem_powerset] at hY
      rw [ssPMF_apply_of_not_subset _ _ hY, zero_mul]
    rw [hfin]
    have hite : ∀ Y ∈ J.powerset,
        ssPMF J qStar hq0 hq1 Y * ∑ j ∈ Y, (bucketStep j).expectedTime =
          ∑ j ∈ J, if j ∈ Y then ssPMF J qStar hq0 hq1 Y * (bucketStep j).expectedTime else 0 := by
      intro Y hY
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : J.filter (fun j => j ∈ Y) = Y := by
        ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hj => (Finset.mem_powerset.mp hY) hj
      rw [hfilt]
    rw [Finset.sum_congr rfl hite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hmem := ssPMF_mem_prob hq0 hq1 hj
    rw [PMF.map_apply] at hmem
    have htsum_eq : (∑ Y ∈ J.powerset,
          if j ∈ Y then ssPMF J qStar hq0 hq1 Y * (bucketStep j).expectedTime else 0) =
        (∑' Y : Finset β, if j ∈ Y then ssPMF J qStar hq0 hq1 Y else 0) *
          (bucketStep j).expectedTime := by
      rw [← ENNReal.tsum_mul_right]
      have hts : (∑' Y : Finset β,
            (if j ∈ Y then ssPMF J qStar hq0 hq1 Y else 0) * (bucketStep j).expectedTime) =
          ∑ Y ∈ J.powerset,
            (if j ∈ Y then ssPMF J qStar hq0 hq1 Y else 0) * (bucketStep j).expectedTime := by
        refine tsum_eq_sum fun Y hY => ?_
        rw [Finset.mem_powerset] at hY
        by_cases hjY : j ∈ Y
        · rw [ite_eq_left hjY, ssPMF_apply_of_not_subset _ _ hY, zero_mul]
        · rw [ite_eq_right hjY, zero_mul]
      rw [hts]
      refine Finset.sum_congr rfl fun Y _ => ?_
      by_cases hjY : j ∈ Y <;> simp [hjY]
    rw [htsum_eq]
    have hcongr : (∑' Y : Finset β, if j ∈ Y then ssPMF J qStar hq0 hq1 Y else 0) =
        ENNReal.ofReal (qStar j) := by
      rw [← hmem]
      refine tsum_congr fun Y => ?_
      by_cases hjY : j ∈ Y <;> simp [hjY]
    rw [hcongr]
  rw [hsum_swap, add_assoc]

/-! ### Section 3: Repaired Two-Stage Step for a Single Normal Bucket -/

/-- Rescaled rejection-sampling step inside a single non-heavy bucket `L` (nodup) selected with
probability `qStar ≥ Pbar = 1 - (1 - pBar) ^ L.length`: flips a coin with probability
`Pbar / qStar`, and on heads runs `condGeomJumpList`. -/
noncomputable def normalBucketStep {α : Type*} [DecidableEq α]
    (pBar qStar : ℝ) (hp0 : 0 < pBar) (hp1 : pBar < 1)
    (r : α → ℝ) (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1)
    (L : List α) : CostedPMF (Finset α) :=
  let Pbar := 1 - (1 - pBar) ^ L.length
  if hL : 0 < L.length then
    if _hq : 0 < qStar then
      let coinP := min 1 (max 0 (Pbar / qStar))
      seq (bernoulliCosted coinP (le_min zero_le_one (le_max_left 0 _)) (min_le_left 1 _)) fun b =>
        if b then condGeomJumpList pBar hp0 hp1 r hr0 hr1 L hL
        else pureCost ∅ 1
    else
      pureCost ∅ 1
  else
    pureCost ∅ 1

/-- When `qStar` dominates `Pbar = 1 - (1 - pBar) ^ L.length`, gating `normalBucketStep` by
`coin qStar` yields the exact thinned `ssPMF` on `L.toFinset`. -/
theorem normalBucketStep_gated_output {α : Type*} [DecidableEq α]
    {pBar qStar : ℝ} (hp0 : 0 < pBar) (hp1 : pBar < 1)
    (hq0 : 0 ≤ qStar) (hq1 : qStar ≤ 1)
    {r : α → ℝ} (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1)
    {L : List α} (hnd : L.Nodup) (hdom : 1 - (1 - pBar) ^ L.length ≤ qStar) :
    ((Cslib.Probability.PMF.coin (mkUnitProb qStar hq0 hq1)).bind fun b =>
      if b then (normalBucketStep pBar qStar hp0 hp1 r hr0 hr1 L).output else PMF.pure ∅) =
    ssPMF L.toFinset (fun v => pBar * r v)
      (fun v _ => mul_nonneg hp0.le (hr0 v))
      (fun v _ => by nlinarith [hp0, hp1, hr0 v, hr1 v]) := by
  set Pbar := 1 - (1 - pBar) ^ L.length
  have hP0 : 0 ≤ Pbar := by
    have : (1 - pBar) ^ L.length ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  by_cases hL : 0 < L.length
  · have hPpos : 0 < Pbar :=
      sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hp1.le) (by linarith) hL.ne')
    have hqPos : 0 < qStar := lt_of_lt_of_le hPpos hdom
    have hcoin_eq : min 1 (max 0 (Pbar / qStar)) = Pbar / qStar := by
      rw [max_eq_right (div_nonneg hP0 hqPos.le),
        min_eq_right ((div_le_one hqPos).mpr hdom)]
    have hstep : (normalBucketStep pBar qStar hp0 hp1 r hr0 hr1 L).output =
        (Cslib.Probability.PMF.coin
          (mkUnitProb (Pbar / qStar) (div_nonneg hP0 hqPos.le) ((div_le_one hqPos).mpr hdom))).bind
          fun b =>
            if b then (condGeomJumpList pBar hp0 hp1 r hr0 hr1 L hL).output else PMF.pure ∅ := by
      unfold normalBucketStep
      rw [dite_eq_left hL, dite_eq_left hqPos, output_seq, output_bernoulliCosted]
      have hmk : mkUnitProb (min 1 (max 0 (Pbar / qStar)))
            (le_min zero_le_one (le_max_left 0 _)) (min_le_left 1 _) =
          mkUnitProb (Pbar / qStar) (div_nonneg hP0 hqPos.le) ((div_le_one hqPos).mpr hdom) := by
        apply Subtype.ext
        rw [mkUnitProb_coe, mkUnitProb_coe]
        exact hcoin_eq
      rw [hmk]
      congr 1; funext b; cases b <;> simp [output_pureCost]
    rw [hstep]
    exact condGeomJumpList_rescaled_output pBar hp0 hp1 r hr0 hr1 hnd hL hdom hq1
  · have hLnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hLnil
    have hstep0 : (normalBucketStep pBar qStar hp0 hp1 r hr0 hr1 []).output = PMF.pure ∅ := by
      unfold normalBucketStep
      simp [output_pureCost]
    simp only [hstep0, ite_self, PMF.bind_const]
    simp [ssPMF_empty]

/-- Expected time bound for `normalBucketStep` multiplied by `qStar`:
`qStar * E[time(normalBucketStep)] ≤ 2 * qStar + Pbar + 3 * |L| * pBar`. -/
theorem normalBucketStep_expectedTime_mul {α : Type*} [DecidableEq α]
    {pBar qStar : ℝ} (hp0 : 0 < pBar) (hp1 : pBar < 1)
    (hq0 : 0 ≤ qStar)
    {r : α → ℝ} (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1)
    {L : List α} (hdom : 1 - (1 - pBar) ^ L.length ≤ qStar) :
    ENNReal.ofReal qStar * (normalBucketStep pBar qStar hp0 hp1 r hr0 hr1 L).expectedTime ≤
      ENNReal.ofReal (2 * qStar + (1 - (1 - pBar) ^ L.length) + 3 * (L.length : ℝ) * pBar) := by
  set Pbar := 1 - (1 - pBar) ^ L.length
  have hP0 : 0 ≤ Pbar := by
    have : (1 - pBar) ^ L.length ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  by_cases hL : 0 < L.length
  · have hPpos : 0 < Pbar :=
      sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hp1.le) (by linarith) hL.ne')
    have hqPos : 0 < qStar := lt_of_lt_of_le hPpos hdom
    unfold normalBucketStep
    rw [dite_eq_left hL, dite_eq_left hqPos, expectedTime_seq, expectedTime_bernoulliCosted,
      output_bernoulliCosted, tsum_fintype, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, expectedTime_pureCost, Nat.cast_one,
      Cslib.Probability.PMF.coin_apply, mkUnitProb_coe, mul_one]
    have hcoin_eq : min 1 (max 0 (Pbar / qStar)) = Pbar / qStar := by
      rw [max_eq_right (div_nonneg hP0 hqPos.le),
        min_eq_right ((div_le_one hqPos).mpr hdom)]
    rw [hcoin_eq]
    have hmul1 : ENNReal.ofReal qStar * (1 + (ENNReal.ofReal (Pbar / qStar) *
          (condGeomJumpList pBar hp0 hp1 r hr0 hr1 L hL).expectedTime +
          ENNReal.ofReal (1 - Pbar / qStar))) =
        ENNReal.ofReal qStar + ENNReal.ofReal Pbar *
          (condGeomJumpList pBar hp0 hp1 r hr0 hr1 L hL).expectedTime +
          ENNReal.ofReal (qStar - Pbar) := by
      rw [mul_add, mul_one, mul_add, ← mul_assoc,
        ← ENNReal.ofReal_mul hqPos.le, mul_div_cancel₀ _ (ne_of_gt hqPos),
        ← ENNReal.ofReal_mul hqPos.le]
      have hsub : qStar * (1 - Pbar / qStar) = qStar - Pbar := by field_simp
      rw [hsub, add_assoc]
    rw [hmul1, condGeomJumpList_expectedTime_mul pBar hp0 hp1 r hr0 hr1 L hL]
    have hcast : ENNReal.ofReal qStar +
          (ENNReal.ofReal Pbar + 3 * (L.length : ℝ≥0∞) * ENNReal.ofReal pBar) +
          ENNReal.ofReal (qStar - Pbar) =
        ENNReal.ofReal (qStar + (Pbar + 3 * (L.length : ℝ) * pBar) + (qStar - Pbar)) := by
      have h3 : (3 : ℝ≥0∞) * (L.length : ℝ≥0∞) * ENNReal.ofReal pBar =
          ENNReal.ofReal (3 * (L.length : ℝ) * pBar) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
      rw [h3, ← ENNReal.ofReal_add hP0 (by positivity),
        ← ENNReal.ofReal_add hqPos.le (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by linarith)]
    rw [hcast]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hlen0 : L.length = 0 := by omega
    unfold normalBucketStep
    rw [dite_eq_right hL, expectedTime_pureCost, Nat.cast_one, mul_one]
    exact ENNReal.ofReal_le_ofReal (by simp [hlen0]; linarith)

/-! ### Section 4: Compiling Counterexample to Algorithm 1 (`main.tex:397-410, 437-441`) -/

/-- Exact Algorithm 1 single-chunk query (`main.tex:397-410`) on the 3-element instance
$\mathcal{S} = \{0, 1, 2\}$, $w = (3, 3, 2)$, $b = 2$, $c = 1$, $L = 2$:
buckets are $B_1 = \{0, 1\}$ ($w(B_1) = 6$) and $B_0 = \{2\}$ ($w(B_0) = 2$), both in chunk $C_0$
with $w(C_0) = W_{\mathcal{S}} = 8$. Algorithm 1 queries $\widetilde{\mathcal{D}}(C_0)$ once
(selecting $B_1$ with probability $6/8$ and $B_0$ with probability $2/8$), then queries each
selected bucket $D(B_j)$ normalized by $w(B_j)$ (sampling each element of $B_1$ independently with
probability $3/6 = 1/2$, and element $2$ of $B_0$ with probability $2/2 = 1$), and keeps each
sampled element with probability $w(C_0) / W_{\mathcal{S}} = 1$. -/
noncomputable def alg1SingleChunkCounterexamplePMF : PMF (Finset (Fin 3)) :=
  let ΦC : PPSInstance (Fin 2) :=
    ⟨Finset.univ, ![2, 6], 1, zero_lt_one, le_rfl, fun j _ => by fin_cases j <;> norm_num⟩
  let ΦB0 : PPSInstance (Fin 3) :=
    ⟨{2}, ![3, 3, 2], 1, zero_lt_one, le_rfl, fun v hv => by
      simp only [Finset.mem_singleton] at hv; subst hv; norm_num⟩
  let ΦB1 : PPSInstance (Fin 3) :=
    ⟨{0, 1}, ![3, 3, 2], 1, zero_lt_one, le_rfl, fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> norm_num⟩
  (ppsPMF ΦC).bind fun Y =>
    (if (0 : Fin 2) ∈ Y then ppsPMF ΦB0 else PMF.pure ∅).bind fun X0 =>
      (if (1 : Fin 2) ∈ Y then ppsPMF ΦB1 else PMF.pure ∅).map fun X1 => X0 ∪ X1

/-- Concrete 3-element PPS instance for `alg1_joint_independence_counterexample`. -/
def alg1CounterexampleInstance : PPSInstance (Fin 3) where
  elems := Finset.univ
  weight := ![3, 3, 2]
  paramC := 1
  paramC_pos := zero_lt_one
  paramC_le_one := le_rfl
  weight_nonneg := fun v _ => by fin_cases v <;> norm_num

/-- **Formalization Note witness (`main.tex:397-410, 437-441`)**:
On the valid 3-element PPS instance $\mathcal{S} = \{0, 1, 2\}$, $w = (3, 3, 2)$, $b = 2, c = 1,
L = 2$ (where $B_1 = \{0, 1\}, w(B_1) = 6$, $B_0 = \{2\}, w(B_0) = 2$, $C_0 = \{B_0, B_1\}$,
$w(C_0) = W_{\mathcal{S}} = 8$):
1. Algorithm 1's single-query procedure produces $\Pr[0 \in X \land 1 \in X] = 3/16 = 12/64$
   (since given $B_1 \in Y$ with probability $6/8$, both $0$ and $1$ are sampled from $D(B_1)$
   with probability $1/2$ each);
2. True PPS sampling requires $\Pr[0 \in X \land 1 \in X] = (3/8) \cdot (3/8) = 9/64 \ne 3/16$;
3. Consequently, Algorithm 1's literal single-query procedure does not match `ppsPMF`. -/
theorem alg1_joint_independence_counterexample :
    (∑' X : Finset (Fin 3),
      if (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X then alg1SingleChunkCounterexamplePMF X else 0) =
      ENNReal.ofReal (3 / 16) ∧
    (∑' X : Finset (Fin 3),
      if (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X then ppsPMF alg1CounterexampleInstance X else 0) =
      ENNReal.ofReal (9 / 64) ∧
    alg1SingleChunkCounterexamplePMF ≠ ppsPMF alg1CounterexampleInstance := by
  let Φ := alg1CounterexampleInstance
  have hWΦ : Φ.totalWeight = 8 := by
    rw [Φ.totalWeight_eq]
    simp [Φ, alg1CounterexampleInstance, Fin.sum_univ_three]
    norm_num
  have hΦ_0 : Φ.inclProb 0 = 3 / 8 := by
    rw [Φ.inclProb_eq, hWΦ]; simp [Φ, alg1CounterexampleInstance]
  have hΦ_1 : Φ.inclProb 1 = 3 / 8 := by
    rw [Φ.inclProb_eq, hWΦ]; simp [Φ, alg1CounterexampleInstance]
  have hΦ_2 : Φ.inclProb 2 = 2 / 8 := by
    rw [Φ.inclProb_eq, hWΦ]; simp [Φ, alg1CounterexampleInstance]
  have htrue : (∑' X : Finset (Fin 3),
      if (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X then ppsPMF Φ X else 0) = ENNReal.ofReal (9 / 64) := by
    rw [tsum_fintype]
    have hsplit : (∑ X : Finset (Fin 3),
          if (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X then ppsPMF Φ X else 0) =
        ppsPMF Φ ({0, 1} : Finset (Fin 3)) + ppsPMF Φ ({0, 1, 2} : Finset (Fin 3)) := by
      have hpair :
          (Finset.univ.filter fun X : Finset (Fin 3) => (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X) =
          {{0, 1}, {0, 1, 2}} := by decide
      rw [← Finset.sum_filter, hpair, Finset.sum_pair (by decide)]
    rw [hsplit, ppsPMF_apply_of_subset Φ (Finset.subset_univ _),
      ppsPMF_apply_of_subset Φ (Finset.subset_univ _)]
    have hdiff1 : (Finset.univ : Finset (Fin 3)) \ {0, 1} = {2} := by decide
    have hdiff2 : (Finset.univ : Finset (Fin 3)) \ {0, 1, 2} = ∅ := by decide
    have hset : Φ.elems = Finset.univ := rfl
    rw [hset, hdiff1, hdiff2]
    have hrat : ∀ v, Φ.paramC * Φ.weight v / Φ.totalWeight = Φ.inclProb v := fun v =>
      (Φ.inclProb_eq v).symm
    simp_rw [hrat]
    have hp1 : ∏ v ∈ ({0, 1} : Finset (Fin 3)), ENNReal.ofReal (Φ.inclProb v) =
        ENNReal.ofReal (9 / 64) := by
      rw [Finset.prod_pair (by decide), hΦ_0, hΦ_1, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hp2 : ∏ v ∈ ({0, 1, 2} : Finset (Fin 3)), ENNReal.ofReal (Φ.inclProb v) =
        ENNReal.ofReal (9 / 64 * (2 / 8)) := by
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide), hΦ_0, hΦ_1, hΦ_2,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [hp1, hp2, Finset.prod_singleton, Finset.prod_empty, mul_one, hΦ_2,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  have halg : (∑' X : Finset (Fin 3),
      if (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X then alg1SingleChunkCounterexamplePMF X else 0) =
      ENNReal.ofReal (3 / 16) := by
    unfold alg1SingleChunkCounterexamplePMF
    dsimp only
    set ΦC : PPSInstance (Fin 2) :=
      ⟨Finset.univ, ![2, 6], 1, zero_lt_one, le_rfl, fun j _ => by fin_cases j <;> norm_num⟩
    set ΦB0 : PPSInstance (Fin 3) :=
      ⟨{2}, ![3, 3, 2], 1, zero_lt_one, le_rfl, fun v hv => by
        simp only [Finset.mem_singleton] at hv; subst hv; norm_num⟩
    set ΦB1 : PPSInstance (Fin 3) :=
      ⟨{0, 1}, ![3, 3, 2], 1, zero_lt_one, le_rfl, fun v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> norm_num⟩
    have hWC : ΦC.totalWeight = 8 := by
      rw [ΦC.totalWeight_eq]; simp [ΦC, Fin.sum_univ_two]; norm_num
    have hWB1 : ΦB1.totalWeight = 6 := by
      rw [ΦB1.totalWeight_eq]; simp [ΦB1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]; norm_num
    have hC1 : ΦC.inclProb 1 = 3 / 4 := by
      rw [ΦC.inclProb_eq, hWC]; simp [ΦC]; norm_num
    have hB1_0 : ΦB1.inclProb 0 = 1 / 2 := by
      rw [ΦB1.inclProb_eq, hWB1]; simp [ΦB1]; norm_num
    have hB1_1 : ΦB1.inclProb 1 = 1 / 2 := by
      rw [ΦB1.inclProb_eq, hWB1]; simp [ΦB1]; norm_num
    have hB1_full : ppsPMF ΦB1 {0, 1} = ENNReal.ofReal (1 / 4) := by
      rw [ppsPMF_apply_of_subset ΦB1 (by simp [ΦB1])]
      have hdiff : ΦB1.elems \ {0, 1} = ∅ := by simp [ΦB1]
      have hratB1 : ∀ v, ΦB1.paramC * ΦB1.weight v / ΦB1.totalWeight = ΦB1.inclProb v :=
        fun v => (ΦB1.inclProb_eq v).symm
      simp_rw [hratB1]
      rw [hdiff, Finset.prod_empty, mul_one, Finset.prod_pair (by decide),
        hB1_0, hB1_1, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    have hinner : ∀ (Y : Finset (Fin 2)),
        (∑' X : Finset (Fin 3), if (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X then
          ((if (0 : Fin 2) ∈ Y then ppsPMF ΦB0 else PMF.pure ∅).bind fun X0 =>
            (if (1 : Fin 2) ∈ Y then ppsPMF ΦB1 else PMF.pure ∅).map fun X1 => X0 ∪ X1) X
          else 0) = if (1 : Fin 2) ∈ Y then ENNReal.ofReal (1 / 4) else 0 := by
      intro Y
      have hswap : ∀ (μ₀ μ₁ : PMF (Finset (Fin 3))),
          (∑' X : Finset (Fin 3), if (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X then
            (μ₀.bind fun X0 => μ₁.map fun X1 => X0 ∪ X1) X else 0) =
          ∑' X0 : Finset (Fin 3), μ₀ X0 * ∑' X1 : Finset (Fin 3),
            if (0 : Fin 3) ∈ X0 ∪ X1 ∧ (1 : Fin 3) ∈ X0 ∪ X1 then μ₁ X1 else 0 := by
        intro μ₀ μ₁
        simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype]
        trans (∑ X : Finset (Fin 3), ∑ X0 : Finset (Fin 3),
          μ₀ X0 * ∑ X1 : Finset (Fin 3),
            if (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X then
              (if X = X0 ∪ X1 then μ₁ X1 else 0)
            else 0)
        · refine Finset.sum_congr rfl fun X _ => ?_
          by_cases hX : (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X
          · simp only [ite_eq_left hX]
            refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
            exact Finset.sum_congr rfl fun b _ => by by_cases h : X = a ∪ b <;> simp [h]
          · simp [hX]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun X0 _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun X1 _ => ?_
          by_cases h01 : (0 : Fin 3) ∈ X0 ∪ X1 ∧ (1 : Fin 3) ∈ X0 ∪ X1
          · rw [ite_eq_left h01]
            rw [Finset.sum_eq_single (X0 ∪ X1)
              (fun X _ hne => by rw [ite_eq_right hne, ite_self])
              (fun h => absurd (Finset.mem_univ _) h)]
            simp [h01]
          · rw [ite_eq_right h01]
            refine Finset.sum_eq_zero fun X _ => ?_
            by_cases heq : X = X0 ∪ X1
            · subst heq; rw [ite_eq_right h01]
            · rw [ite_eq_right heq, ite_self]
      rw [hswap]
      have hX0_supp : ∀ X0 : Finset (Fin 3),
          (if (0 : Fin 2) ∈ Y then ppsPMF ΦB0 else PMF.pure ∅) X0 ≠ 0 →
            (0 : Fin 3) ∉ X0 ∧ (1 : Fin 3) ∉ X0 := by
        intro X0 hne
        by_cases h0Y : (0 : Fin 2) ∈ Y
        · rw [ite_eq_left h0Y] at hne
          have hsub : X0 ⊆ ({2} : Finset (Fin 3)) := by
            by_contra hnot
            exact hne (ppsPMF_apply_of_not_subset ΦB0 hnot)
          exact ⟨fun h => by have := hsub h; simp at this,
            fun h => by have := hsub h; simp at this⟩
        · rw [ite_eq_right h0Y] at hne
          have hX0 : X0 = ∅ := by
            by_contra hnot; exact hne (PMF.pure_apply_of_ne _ _ hnot)
          subst hX0; simp
      have hconst : ∀ X0 : Finset (Fin 3),
          (if (0 : Fin 2) ∈ Y then ppsPMF ΦB0 else PMF.pure ∅) X0 *
            (∑' X1 : Finset (Fin 3),
              if (0 : Fin 3) ∈ X0 ∪ X1 ∧ (1 : Fin 3) ∈ X0 ∪ X1 then
                (if (1 : Fin 2) ∈ Y then ppsPMF ΦB1 else PMF.pure ∅) X1 else 0) =
          (if (0 : Fin 2) ∈ Y then ppsPMF ΦB0 else PMF.pure ∅) X0 *
            (if (1 : Fin 2) ∈ Y then ENNReal.ofReal (1 / 4) else 0) := by
        intro X0
        by_cases h0 : (if (0 : Fin 2) ∈ Y then ppsPMF ΦB0 else PMF.pure ∅) X0 = 0
        · rw [h0, zero_mul, zero_mul]
        · congr 1
          have hnot01 := hX0_supp X0 h0
          have hcond : ∀ X1 : Finset (Fin 3),
              ((0 : Fin 3) ∈ X0 ∪ X1 ∧ (1 : Fin 3) ∈ X0 ∪ X1) ↔
                ((0 : Fin 3) ∈ X1 ∧ (1 : Fin 3) ∈ X1) := by
            intro X1; simp [hnot01.1, hnot01.2]
          simp_rw [hcond]
          by_cases h1Y : (1 : Fin 2) ∈ Y
          · rw [ite_eq_left h1Y, ite_eq_left h1Y, tsum_fintype]
            rw [Finset.sum_eq_single ({0, 1} : Finset (Fin 3))]
            · simp [hB1_full]
            · intro X1 _ hne
              by_cases h01 : (0 : Fin 3) ∈ X1 ∧ (1 : Fin 3) ∈ X1
              · rw [ite_eq_left h01]
                apply ppsPMF_apply_of_not_subset ΦB1
                intro hsub
                apply hne
                apply Finset.Subset.antisymm hsub
                intro x hx
                simp only [ΦB1, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact h01.1
                · exact h01.2
              · rw [ite_eq_right h01]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right h1Y, ite_eq_right h1Y, tsum_fintype]
            refine Finset.sum_eq_zero fun X1 _ => ?_
            by_cases hX1 : X1 = ∅
            · subst hX1; simp only [Finset.notMem_empty, false_and, ↓reduceIte]
            · split_ifs
              · exact PMF.pure_apply_of_ne _ _ hX1
              · rfl
      simp_rw [hconst]
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have houter :
        (∑' X : Finset (Fin 3), if (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X then
          ((ppsPMF ΦC).bind fun Y =>
            (if (0 : Fin 2) ∈ Y then ppsPMF ΦB0 else PMF.pure ∅).bind fun X0 =>
              (if (1 : Fin 2) ∈ Y then ppsPMF ΦB1 else PMF.pure ∅).map fun X1 => X0 ∪ X1) X
          else 0) =
        ∑' Y : Finset (Fin 2), ppsPMF ΦC Y *
          (if (1 : Fin 2) ∈ Y then ENNReal.ofReal (1 / 4) else 0) := by
      let body : Finset (Fin 2) → PMF (Finset (Fin 3)) := fun Y =>
        (if (0 : Fin 2) ∈ Y then ppsPMF ΦB0 else PMF.pure ∅).bind fun X0 =>
          (if (1 : Fin 2) ∈ Y then ppsPMF ΦB1 else PMF.pure ∅).map fun X1 => X0 ∪ X1
      change (∑' X : Finset (Fin 3), if (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X then
        ((ppsPMF ΦC).bind body) X else 0) = _
      simp only [PMF.bind_apply, tsum_fintype]
      trans (∑ X : Finset (Fin 3), ∑ Y : Finset (Fin 2),
        ppsPMF ΦC Y * (if (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X then body Y X else 0))
      · refine Finset.sum_congr rfl fun X _ => ?_
        by_cases hX : (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X <;> simp [hX]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        have h1 := hinner Y
        rw [tsum_fintype] at h1
        exact h1
    rw [houter]
    have hpull : (∑' Y : Finset (Fin 2),
          ppsPMF ΦC Y * if (1 : Fin 2) ∈ Y then ENNReal.ofReal (1 / 4) else 0) =
        (∑' Y : Finset (Fin 2), if (1 : Fin 2) ∈ Y then ppsPMF ΦC Y else 0) *
          ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun Y => ?_
      by_cases h1 : (1 : Fin 2) ∈ Y <;> simp [h1]
    rw [hpull, ppsPMF_eq_ssPMF]
    have hmem := ssPMF_mem_prob (S := ΦC.elems) (p := ΦC.inclProb)
      (fun v hv => ΦC.inclProb_nonneg hv) (fun v hv => ΦC.inclProb_le_one hv) (Finset.mem_univ 1)
    rw [PMF.map_apply] at hmem
    have hcongr : (∑' Y : Finset (Fin 2),
          if (1 : Fin 2) ∈ Y then ssPMF ΦC.elems ΦC.inclProb
            (fun v hv => ΦC.inclProb_nonneg hv) (fun v hv => ΦC.inclProb_le_one hv) Y else 0) =
        ENNReal.ofReal (ΦC.inclProb 1) := by
      rw [← hmem]
      refine tsum_congr fun Y => ?_
      by_cases h1 : (1 : Fin 2) ∈ Y <;> simp [h1]
    rw [hcongr, hC1, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  refine ⟨halg, htrue, fun heq => ?_⟩
  rw [heq] at halg
  have hEq : ENNReal.ofReal (3 / 16) = ENNReal.ofReal (9 / 64) := halg.symm.trans htrue
  have hreal : (3 / 16 : ℝ) = 9 / 64 :=
    (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp hEq
  norm_num at hreal

end Papers.arxiv_2412_19415
