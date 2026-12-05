module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Chanakya Ekbote, Adway Girish, Alliot Nagle, Hyeji Kim, Michael Gastpar, "Local to Global:
   Learning Dynamics and Effect of Initialization for Transformers", arXiv:2406.03072 (v1),
   https://arxiv.org/abs/2406.03072v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2406_03072.CanonicalBiasLoss

/-!
# Low-Rank Optima Forward Pass and Sign-Matched Canonical Reparameterization

This module formalizes under standard Lean axioms the low-rank forward-pass identities across the
embedding, softmax causal self-attention, ReLU feed-forward, weight-tied linear, and sigmoid
prediction layers of a single-layer binary-vocabulary transformer, together with the global
sign-matched canonical rank-1 realization valid for all real scalar parameters `(e, w, b)`.

## Main declarations

- `norm_sq_of_coords_pm_one`, `inner_self_of_coords_pm_one`: norm-squared and self-inner-product
  identities `‖α‖ ^ 2 = d` and `⟪α, α⟫_ℝ = d` for sign vectors `α ∈ {±1}^d`.
- `embedVec_lowRank`, `matVec_wV_embedVec_lowRank`, `attnScore_lowRank`, `attnWeight_lowRank`,
  `attnOut_lowRank`, `attnOut_lowRank_of_inner_eq_zero`: low-rank token-plus-positional embedding
  formula and exact softmax causal self-attention output formula with exponential scale
  `qScore ^ 2 * d ^ (5 / 2)`.
- `matVec_w1_lowRank`, `reluVec_matVec_w1_lowRank`, `ffnOut_lowRank`, `logit_lowRank`,
  `predProb_lowRank`: low-rank ReLU feed-forward output, weight-tied logit, and next-token
  prediction probability in terms of the positive-sign count `β`.
- `logit_canonicalParams_neg_e_ne`: concrete counterexample at `d = 1, N = 1, e = -1, w = 1, b = 0`
  showing that keeping the unit sign vector fixed when `e < 0` changes the ReLU activation pattern.
- `signUnitVec`, `signMatchedCanonicalParams`, `logit_signMatchedCanonicalParams`,
  `predProb_signMatchedCanonicalParams`, `populationLoss_signMatchedCanonicalParams`,
  `exists_signUnit_canonicalParams_all_e`, `signMatchedCanonicalParams_neg_benchmark`: global
  sign-matched rank-1 realization of `canonicalLogitBias` and `canonicalLossBias` for all
  `e, w, b : ℝ` and concrete negative-`e` benchmark.

## Source correspondence

- `arXiv:2406.03072v1`, `till_canonical.tex` (`\label{app:low-rank}`, and Eq. 133): low-rank
  forward pass through embedding, softmax
  attention, ReLU feed-forward, linear, and prediction layers.
- `arXiv:2406.03072v1`, `background.tex` and `till_canonical.tex`:
  canonical rank-1 reparameterization and extension from `e > 0` to `e ∈ ℝ` via `α ∈ {±1}^d / √d`.

## Formalization Notes

In `arXiv:2406.03072v1`, `till_canonical.tex` (`\label{app:reparam}`, lines 143 and 178) defines
the canonical rank-1 weights initially with `e > 0` and a fixed unit sign vector
`α ∈ {±1}^d / √d`, then remarks that allowing `e ∈ ℝ` yields the same prediction probability,
while `background.tex` (`\label{sec:cannoli}`, lines 66 and 85–91)
writes `e ∈ ℝ` directly with fixed `α` and the same logit formula.
Holding `α` fixed while taking `e < 0` flips the sign of `W_1 y_n` and alters the ReLU
activation (`logit_canonicalParams_neg_e_ne`). Choosing the sign-matched unit vector
`α_e ∈ {±1}^d / √d` aligned with `e` and scalar `|e| ≥ 0` (so `θ.e = |e| • α_e` has coordinates
`e / √d` while `W_1, W_2` use `α_e`) realizes `canonicalLogitBias` and `canonicalLossBias`
identically for all `e, w, b ∈ ℝ` (`exists_signUnit_canonicalParams_all_e`).
-/

@[expose] public section

namespace Papers.arxiv_2406_03072

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace InnerProductSpace

/-! ### Private unfolding and sign-vector helpers -/

section PrivateHelpers

private lemma embedVec_eq {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N) (bit : Fin 2) :
    embedVec θ n bit = (bit.val : ℝ) • θ.e + θ.pos n :=
  rfl

private lemma attnWeight_eq {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) (i : Fin (n.1 + 1)) :
    attnWeight θ n seq i =
      let qn := matVec θ.wQ (embedVec θ n (seq (Fin.last n.1)))
      Finset.softmax Finset.univ (fun j : Fin (n.1 + 1) ↦
        ⟪qn, matVec θ.wK (embedVec θ (prefixIdx n j) (seq j))⟫_ℝ / Real.sqrt d) i :=
  rfl

private lemma attnOut_eq {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) :
    attnOut θ n seq = embedVec θ n (seq (Fin.last n.1)) +
      ∑ i : Fin (n.1 + 1), attnWeight θ n seq i •
        matVec θ.wV (embedVec θ (prefixIdx n i) (seq i)) :=
  rfl

private lemma ffnOut_eq {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) :
    ffnOut θ n seq =
      let y := attnOut θ n seq
      y + matVec θ.w2 (reluVec (matVec θ.w1 y)) :=
  rfl

private lemma logit_eq {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) :
    logit θ n seq = ⟪θ.e, ffnOut θ n seq⟫_ℝ + θ.b :=
  rfl

private lemma predProb_eq {d N r : ℕ} (θ : TransformerParams d N r) (n : Fin N)
    (seq : Fin (n.1 + 1) → Fin 2) :
    predProb θ n seq = Real.sigmoid (logit θ n seq) :=
  rfl

private lemma populationLoss_eq {d N r : ℕ} (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (θ : TransformerParams d N r) :
    populationLoss p q hp hq θ = -(1 / (N : ℝ)) * ∑ n : Fin N, ∫ ω : ℕ → Fin 2,
      (((ω (n.1 + 1)).val : ℝ) * Real.log (Real.sigmoid (logit θ n (fun i ↦ ω i.1))) +
        (1 - ((ω (n.1 + 1)).val : ℝ)) *
          Real.log (1 - Real.sigmoid (logit θ n (fun i ↦ ω i.1))))
      ∂(markovPathLaw p q hp hq) :=
  rfl

private lemma canonicalParams_eq (d N : ℕ) (hd : 1 ≤ d) (e w b : ℝ) :
    canonicalParams d N hd e w b =
      let α : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ 1 / Real.sqrt d)
      { e := e • α
        pos := fun _ ↦ (-e / 2) • α
        wQ := 0
        wK := 0
        wV := 0
        w1 := Matrix.of fun (_ : Fin (4 * d)) (k : Fin d) ↦ (|w| / Real.sqrt d) * α k
        w2 := Matrix.of fun (k : Fin d) (_ : Fin (4 * d)) ↦ (w / Real.sqrt d) * α k
        b := b } :=
  rfl

private lemma sum_mul_self_of_pm_one {m : ℕ} {v : EuclideanSpace ℝ (Fin m)}
    (hv : ∀ i : Fin m, v i = 1 ∨ v i = -1) :
    ∑ i : Fin m, v i * v i = (m : ℝ) := by
  have hterm : ∀ i : Fin m, v i * v i = 1 := fun i ↦ by
    rcases hv i with h | h <;> simp [h]
  simp [hterm]

private lemma natCast_pow_three_div_sqrt (d : ℕ) :
    (d : ℝ) ^ 3 / Real.sqrt d = (d : ℝ) ^ (5 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Real.zero_rpow (by norm_num : (5 / 2 : ℝ) ≠ 0)]
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_sub hd_pos]
    norm_num

private lemma sum_pm_one_mul_relu_pos {r : ℕ} {wSign : EuclideanSpace ℝ (Fin r)}
    (hwSign : ∀ i : Fin r, wSign i = 1 ∨ wSign i = -1) :
    ∑ i : Fin r, wSign i * max (wSign i) 0 =
      ((Finset.univ.filter fun i : Fin r ↦ wSign i = 1).card : ℝ) := by
  have hterm : ∀ i : Fin r,
      wSign i * max (wSign i) 0 = if wSign i = 1 then (1 : ℝ) else 0 := fun i ↦ by
    rcases hwSign i with h | h <;> norm_num [h]
  simp_rw [hterm]
  simp only [Finset.sum_boole]

private lemma sum_pm_one_mul_relu_neg {r : ℕ} {wSign : EuclideanSpace ℝ (Fin r)}
    (hwSign : ∀ i : Fin r, wSign i = 1 ∨ wSign i = -1) :
    ∑ i : Fin r, wSign i * max (-wSign i) 0 =
      ((Finset.univ.filter fun i : Fin r ↦ wSign i = 1).card : ℝ) - (r : ℝ) := by
  set S := Finset.univ.filter fun i : Fin r ↦ wSign i = 1
  have hterm : ∀ i : Fin r,
      wSign i * max (-wSign i) 0 = if wSign i = 1 then (0 : ℝ) else -1 := fun i ↦ by
    rcases hwSign i with h | h <;> norm_num [h]
  have hadd : ∑ i : Fin r, ((if wSign i = 1 then (1 : ℝ) else 0) +
      (if wSign i = 1 then (0 : ℝ) else 1)) = (r : ℝ) := by
    have h1 : ∀ i : Fin r,
        (if wSign i = 1 then (1 : ℝ) else 0) + (if wSign i = 1 then (0 : ℝ) else 1) = 1 := by
      intro i
      split_ifs <;> norm_num
    simp [h1]
  rw [Finset.sum_add_distrib] at hadd
  have hS : ∑ i : Fin r, (if wSign i = 1 then (1 : ℝ) else 0) = (S.card : ℝ) := by
    simp only [Finset.sum_boole, S]
  have hneg : ∑ i : Fin r, wSign i * max (-wSign i) 0 =
      -(∑ i : Fin r, if wSign i = 1 then (0 : ℝ) else (1 : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hterm]
    split_ifs <;> norm_num
  linarith

end PrivateHelpers

/-! ### Low-rank forward pass across transformer layers -/

section LowRankOptima

/-- Every sign vector `α ∈ {±1}^d` has squared Euclidean norm equal to `d`. -/
theorem norm_sq_of_coords_pm_one {d : ℕ} {α : EuclideanSpace ℝ (Fin d)}
    (hα : ∀ k : Fin d, α k = 1 ∨ α k = -1) :
    ‖α‖ ^ 2 = (d : ℝ) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), PiLp.inner_apply]
  simpa only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real] using sum_mul_self_of_pm_one hα

/-- Every sign vector `α ∈ {±1}^d` satisfies `⟪α, α⟫_ℝ = d`. -/
theorem inner_self_of_coords_pm_one {d : ℕ} {α : EuclideanSpace ℝ (Fin d)}
    (hα : ∀ k : Fin d, α k = 1 ∨ α k = -1) :
    ⟪α, α⟫_ℝ = (d : ℝ) := by
  rw [PiLp.inner_apply]
  simpa only [RCLike.inner_apply, conj_trivial] using sum_mul_self_of_pm_one hα

/-- Low-rank token-plus-positional embedding formula: when `θ.e = e • α` and
`θ.pos m = (-pPos) • α`, the embedding at position `n` and binary token `bit` equals
`(e * bit.val - pPos) • α`. -/
theorem embedVec_lowRank {d N r : ℕ} {θ : TransformerParams d N r}
    {α : EuclideanSpace ℝ (Fin d)} {e pPos : ℝ}
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α)
    (n : Fin N) (bit : Fin 2) :
    embedVec θ n bit = (e * (bit.val : ℝ) - pPos) • α := by
  rw [embedVec_eq, he, hpos n, smul_smul, ← add_smul]
  congr 1
  ring

/-- Specialization of `embedVec_lowRank` to token `0`, giving `(-pPos) • α`. -/
theorem embedVec_lowRank_zero {d N r : ℕ} {θ : TransformerParams d N r}
    {α : EuclideanSpace ℝ (Fin d)} {e pPos : ℝ}
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α) (n : Fin N) :
    embedVec θ n 0 = (-pPos) • α := by
  rw [embedVec_lowRank he hpos n 0]
  simp

/-- Specialization of `embedVec_lowRank` to token `1`, giving `(e - pPos) • α`. -/
theorem embedVec_lowRank_one {d N r : ℕ} {θ : TransformerParams d N r}
    {α : EuclideanSpace ℝ (Fin d)} {e pPos : ℝ}
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α) (n : Fin N) :
    embedVec θ n 1 = (e - pPos) • α := by
  rw [embedVec_lowRank he hpos n 1]
  simp

/-- Action of a rank-1 value matrix `θ.wV = α vᵀ` on the low-rank embedding vector. -/
theorem matVec_wV_embedVec_lowRank {d N r : ℕ} {θ : TransformerParams d N r}
    {α v : EuclideanSpace ℝ (Fin d)} {e pPos : ℝ}
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α)
    (hwV : θ.wV = Matrix.of fun k l ↦ α k * v l) (m : Fin N) (bit : Fin 2) :
    matVec θ.wV (embedVec θ m bit) = (⟪v, α⟫_ℝ * (e * (bit.val : ℝ) - pPos)) • α := by
  rw [embedVec_lowRank he hpos m bit]
  ext k
  rw [matVec_apply, hwV, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  ring

/-- Scaled query-key compatibility score `⟪W_Q x_n, W_K x_i⟫ / √d` under the rank-1 product
`W_Qᵀ W_K = (qScore ^ 2 * d) α αᵀ` and `α ∈ {±1}^d`, yielding the `d ^ (5 / 2)` scaling. -/
theorem attnScore_lowRank {d N r : ℕ} {θ : TransformerParams d N r}
    {α : EuclideanSpace ℝ (Fin d)} {e pPos qScore : ℝ}
    (hα : ∀ k : Fin d, α k = 1 ∨ α k = -1)
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α)
    (hwQK : θ.wQᵀ * θ.wK = Matrix.of fun k l ↦ (qScore ^ 2 * (d : ℝ)) * (α k * α l))
    (n m : Fin N) (bitN bitI : Fin 2) :
    ⟪matVec θ.wQ (embedVec θ n bitN), matVec θ.wK (embedVec θ m bitI)⟫_ℝ / Real.sqrt d =
      qScore ^ 2 * (d : ℝ) ^ (5 / 2 : ℝ) *
        (e * (bitN.val : ℝ) - pPos) * (e * (bitI.val : ℝ) - pPos) := by
  set cN : ℝ := e * (bitN.val : ℝ) - pPos
  set cI : ℝ := e * (bitI.val : ℝ) - pPos
  have hsumα : ∑ k : Fin d, α k * α k = (d : ℝ) := sum_mul_self_of_pm_one hα
  have hinner : ⟪matVec θ.wQ (cN • α), matVec θ.wK (cI • α)⟫_ℝ =
      qScore ^ 2 * (d : ℝ) ^ 3 * cN * cI := by
    rw [PiLp.inner_apply]
    have hbilin : ∑ s : Fin d, ⟪matVec θ.wQ (cN • α) s, matVec θ.wK (cI • α) s⟫_ℝ =
        ∑ k : Fin d, ∑ l : Fin d, (cN * α k) * (θ.wQᵀ * θ.wK) k l * (cI * α l) := by
      simp only [RCLike.inner_apply, conj_trivial, matVec_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ s : Fin d, (∑ l : Fin d, θ.wK s l * (cI * α l)) * (∑ k : Fin d, θ.wQ s k * (cN * α k))
          = ∑ s : Fin d, ∑ k : Fin d, ∑ l : Fin d,
              (cN * α k) * (θ.wQ s k * θ.wK s l) * (cI * α l) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            ring
        _ = ∑ k : Fin d, ∑ s : Fin d, ∑ l : Fin d,
              (cN * α k) * (θ.wQ s k * θ.wK s l) * (cI * α l) := Finset.sum_comm
        _ = ∑ k : Fin d, ∑ l : Fin d, (cN * α k) * (∑ s : Fin d, θ.wQ s k * θ.wK s l) *
              (cI * α l) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
    rw [hbilin, hwQK]
    calc ∑ k : Fin d, ∑ l : Fin d,
            (cN * α k) * Matrix.of (fun i j ↦ qScore ^ 2 * (d : ℝ) * (α i * α j)) k l * (cI * α l)
        = (qScore ^ 2 * (d : ℝ) * cN * cI) *
            ((∑ k : Fin d, α k * α k) * (∑ l : Fin d, α l * α l)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [Matrix.of_apply]
          ring
      _ = qScore ^ 2 * (d : ℝ) ^ 3 * cN * cI := by
          rw [hsumα]
          ring
  rw [embedVec_lowRank he hpos n bitN, embedVec_lowRank he hpos m bitI, hinner]
  calc qScore ^ 2 * (d : ℝ) ^ 3 * cN * cI / Real.sqrt d
      = qScore ^ 2 * ((d : ℝ) ^ 3 / Real.sqrt d) * cN * cI := by ring
    _ = qScore ^ 2 * (d : ℝ) ^ (5 / 2 : ℝ) * cN * cI := by rw [natCast_pow_three_div_sqrt]

/-- Explicit causal softmax weight formula under the rank-1 query-key condition. -/
theorem attnWeight_lowRank {d N r : ℕ} {θ : TransformerParams d N r}
    {α : EuclideanSpace ℝ (Fin d)} {e pPos qScore : ℝ}
    (hα : ∀ k : Fin d, α k = 1 ∨ α k = -1)
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α)
    (hwQK : θ.wQᵀ * θ.wK = Matrix.of fun k l ↦ (qScore ^ 2 * (d : ℝ)) * (α k * α l))
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) (i : Fin (n.1 + 1)) :
    attnWeight θ n seq i =
      Real.exp (qScore ^ 2 * (d : ℝ) ^ (5 / 2 : ℝ) *
          (e * ((seq (Fin.last n.1)).val : ℝ) - pPos) * (e * ((seq i).val : ℝ) - pPos)) /
        ∑ j : Fin (n.1 + 1), Real.exp (qScore ^ 2 * (d : ℝ) ^ (5 / 2 : ℝ) *
          (e * ((seq (Fin.last n.1)).val : ℝ) - pPos) * (e * ((seq j).val : ℝ) - pPos)) := by
  rw [attnWeight_eq]
  dsimp only
  rw [Finset.softmax_apply]
  simp_rw [attnScore_lowRank hα he hpos hwQK]

/-- Exact low-rank causal softmax self-attention output formula with exponential scaling
`qScore ^ 2 * (d : ℝ) ^ (5 / 2 : ℝ)`. -/
theorem attnOut_lowRank {d N r : ℕ} {θ : TransformerParams d N r}
    {α v : EuclideanSpace ℝ (Fin d)} {e pPos qScore : ℝ}
    (hα : ∀ k : Fin d, α k = 1 ∨ α k = -1)
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α)
    (hwV : θ.wV = Matrix.of fun k l ↦ α k * v l)
    (hwQK : θ.wQᵀ * θ.wK = Matrix.of fun k l ↦ (qScore ^ 2 * (d : ℝ)) * (α k * α l))
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    attnOut θ n seq =
      ((e * ((seq (Fin.last n.1)).val : ℝ) - pPos) +
        ⟪v, α⟫_ℝ * ∑ i : Fin (n.1 + 1),
          (Real.exp (qScore ^ 2 * (d : ℝ) ^ (5 / 2 : ℝ) *
              (e * ((seq (Fin.last n.1)).val : ℝ) - pPos) * (e * ((seq i).val : ℝ) - pPos)) /
            ∑ j : Fin (n.1 + 1), Real.exp (qScore ^ 2 * (d : ℝ) ^ (5 / 2 : ℝ) *
              (e * ((seq (Fin.last n.1)).val : ℝ) - pPos) * (e * ((seq j).val : ℝ) - pPos))) *
            (e * ((seq i).val : ℝ) - pPos)) • α := by
  rw [attnOut_eq, embedVec_lowRank he hpos n (seq (Fin.last n.1))]
  have hsum : ∑ i : Fin (n.1 + 1), attnWeight θ n seq i •
        matVec θ.wV (embedVec θ (prefixIdx n i) (seq i)) =
      (⟪v, α⟫_ℝ * ∑ i : Fin (n.1 + 1),
        (Real.exp (qScore ^ 2 * (d : ℝ) ^ (5 / 2 : ℝ) *
            (e * ((seq (Fin.last n.1)).val : ℝ) - pPos) * (e * ((seq i).val : ℝ) - pPos)) /
          ∑ j : Fin (n.1 + 1), Real.exp (qScore ^ 2 * (d : ℝ) ^ (5 / 2 : ℝ) *
            (e * ((seq (Fin.last n.1)).val : ℝ) - pPos) * (e * ((seq j).val : ℝ) - pPos))) *
          (e * ((seq i).val : ℝ) - pPos)) • α := by
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [matVec_wV_embedVec_lowRank he hpos hwV, attnWeight_lowRank hα he hpos hwQK, smul_smul]
    congr 1
    ring
  rw [hsum, ← add_smul]

/-- When `⟪v, α⟫_ℝ = 0`, the rank-1 attention residual vanishes and `attnOut` equals the embedding
`(e * x_n - pPos) • α`. -/
theorem attnOut_lowRank_of_inner_eq_zero {d N r : ℕ} {θ : TransformerParams d N r}
    {α v : EuclideanSpace ℝ (Fin d)} {e pPos : ℝ}
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α)
    (hwV : θ.wV = Matrix.of fun k l ↦ α k * v l) (hvα : ⟪v, α⟫_ℝ = 0)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    attnOut θ n seq = (e * ((seq (Fin.last n.1)).val : ℝ) - pPos) • α := by
  rw [attnOut_eq, embedVec_lowRank he hpos n (seq (Fin.last n.1))]
  have hzero : ∀ i : Fin (n.1 + 1),
      attnWeight θ n seq i • matVec θ.wV (embedVec θ (prefixIdx n i) (seq i)) = 0 := fun i ↦ by
    rw [matVec_wV_embedVec_lowRank he hpos hwV, hvα, zero_mul, zero_smul, smul_zero]
  simp [hzero]

/-- Action of the rank-1 first feed-forward matrix `θ.w1 = w wSign αᵀ` on `attnOut` when
`⟪v, α⟫_ℝ = 0`. -/
theorem matVec_w1_lowRank {d N r : ℕ} {θ : TransformerParams d N r}
    {α v : EuclideanSpace ℝ (Fin d)} {wSign : EuclideanSpace ℝ (Fin r)} {e pPos w : ℝ}
    (hα : ∀ k : Fin d, α k = 1 ∨ α k = -1)
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α)
    (hwV : θ.wV = Matrix.of fun k l ↦ α k * v l) (hvα : ⟪v, α⟫_ℝ = 0)
    (hw1 : θ.w1 = Matrix.of fun i k ↦ w * wSign i * α k)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    matVec θ.w1 (attnOut θ n seq) =
      ((d : ℝ) * w * (e * ((seq (Fin.last n.1)).val : ℝ) - pPos)) • wSign := by
  rw [attnOut_lowRank_of_inner_eq_zero he hpos hwV hvα]
  have hsumα : ∑ k : Fin d, α k * α k = (d : ℝ) := sum_mul_self_of_pm_one hα
  ext i
  rw [matVec_apply, hw1, PiLp.smul_apply, smul_eq_mul]
  calc ∑ k : Fin d, Matrix.of (fun j l ↦ w * wSign j * α l) i k *
          ((e * ((seq (Fin.last n.1)).val : ℝ) - pPos) • α) k
      = (w * (e * ((seq (Fin.last n.1)).val : ℝ) - pPos) * wSign i) *
          ∑ k : Fin d, α k * α k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    _ = (d : ℝ) * w * (e * ((seq (Fin.last n.1)).val : ℝ) - pPos) * wSign i := by
        rw [hsumα]
        ring

/-- Binary-token decomposition of `reluVec (matVec θ.w1 (attnOut θ n seq))` when `0 < pPos`,
`pPos < e`, and `0 < w`. -/
theorem reluVec_matVec_w1_lowRank {d N r : ℕ} {θ : TransformerParams d N r}
    {α v : EuclideanSpace ℝ (Fin d)} {wSign : EuclideanSpace ℝ (Fin r)} {e pPos w : ℝ}
    (hα : ∀ k : Fin d, α k = 1 ∨ α k = -1)
    (hpPos : 0 < pPos) (hep : pPos < e) (hw : 0 < w)
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α)
    (hwV : θ.wV = Matrix.of fun k l ↦ α k * v l) (hvα : ⟪v, α⟫_ℝ = 0)
    (hw1 : θ.w1 = Matrix.of fun i k ↦ w * wSign i * α k)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    let xn : ℝ := (seq (Fin.last n.1)).val
    reluVec (matVec θ.w1 (attnOut θ n seq)) =
      ((d : ℝ) * w * (1 - xn) * pPos) • reluVec (-wSign) +
        ((d : ℝ) * w * xn * (e - pPos)) • reluVec wSign := by
  intro xn
  rw [matVec_w1_lowRank hα he hpos hwV hvα hw1]
  ext i
  simp only [reluVec_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rcases (by omega : seq (Fin.last n.1) = 0 ∨ seq (Fin.last n.1) = 1) with hlast | hlast
  · have hxn : xn = 0 := by simp [xn, hlast]
    rw [hxn]
    have hc : 0 ≤ (d : ℝ) * w * pPos := mul_nonneg (mul_nonneg hd0 hw.le) hpPos.le
    calc max ((d : ℝ) * w * (e * ((seq (Fin.last n.1)).val : ℝ) - pPos) * wSign i) 0
        = max (((d : ℝ) * w * pPos) * (-wSign i)) (((d : ℝ) * w * pPos) * 0) := by
          simp [hlast]
      _ = ((d : ℝ) * w * pPos) * max (-wSign i) 0 := (mul_max_of_nonneg _ _ hc).symm
      _ = (d : ℝ) * w * (1 - 0) * pPos * max (-wSign i) 0 +
            (d : ℝ) * w * 0 * (e - pPos) * max (wSign i) 0 := by ring
  · have hxn : xn = 1 := by simp [xn, hlast]
    rw [hxn]
    have hc : 0 ≤ (d : ℝ) * w * (e - pPos) :=
      mul_nonneg (mul_nonneg hd0 hw.le) (sub_nonneg.mpr hep.le)
    calc max ((d : ℝ) * w * (e * ((seq (Fin.last n.1)).val : ℝ) - pPos) * wSign i) 0
        = max (((d : ℝ) * w * (e - pPos)) * wSign i) (((d : ℝ) * w * (e - pPos)) * 0) := by
          simp [hlast]
      _ = ((d : ℝ) * w * (e - pPos)) * max (wSign i) 0 := (mul_max_of_nonneg _ _ hc).symm
      _ = (d : ℝ) * w * (1 - 1) * pPos * max (-wSign i) 0 +
            (d : ℝ) * w * 1 * (e - pPos) * max (wSign i) 0 := by ring

/-- Low-rank residual ReLU feed-forward output formula in terms of the count `β` of `+1` entries
of `wSign ∈ {±1}^r`. -/
theorem ffnOut_lowRank {d N r : ℕ} {θ : TransformerParams d N r}
    {α v : EuclideanSpace ℝ (Fin d)} {wSign : EuclideanSpace ℝ (Fin r)} {e pPos w : ℝ}
    (hα : ∀ k : Fin d, α k = 1 ∨ α k = -1)
    (hwSign : ∀ i : Fin r, wSign i = 1 ∨ wSign i = -1)
    (hpPos : 0 < pPos) (hep : pPos < e) (hw : 0 < w)
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α)
    (hwV : θ.wV = Matrix.of fun k l ↦ α k * v l) (hvα : ⟪v, α⟫_ℝ = 0)
    (hw1 : θ.w1 = Matrix.of fun i k ↦ w * wSign i * α k)
    (hw2 : θ.w2 = θ.w1ᵀ)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    let β : ℕ := (Finset.univ.filter fun i : Fin r ↦ wSign i = 1).card
    let xn : ℝ := (seq (Fin.last n.1)).val
    ffnOut θ n seq =
      ((e * xn - pPos) *
          (1 + w ^ 2 * (d : ℝ) * ((2 * (β : ℝ) - (r : ℝ)) * xn + (r : ℝ) - (β : ℝ)))) • α := by
  intro β xn
  rw [ffnOut_eq]
  dsimp only
  rw [reluVec_matVec_w1_lowRank hα hpPos hep hw he hpos hwV hvα hw1,
    attnOut_lowRank_of_inner_eq_zero he hpos hwV hvα]
  have hpos_sum := sum_pm_one_mul_relu_pos hwSign
  have hneg_sum := sum_pm_one_mul_relu_neg hwSign
  have hmw2 : matVec θ.w2
        (((d : ℝ) * w * (1 - xn) * pPos) • reluVec (-wSign) +
          ((d : ℝ) * w * xn * (e - pPos)) • reluVec wSign) =
      (w ^ 2 * (d : ℝ) * ((1 - xn) * pPos * ((β : ℝ) - (r : ℝ)) + xn * (e - pPos) * (β : ℝ)))
        • α := by
    ext k
    rw [matVec_apply, hw2, hw1, PiLp.smul_apply, smul_eq_mul]
    calc ∑ i : Fin r, (Matrix.of fun j l ↦ w * wSign j * α l)ᵀ k i *
            (((d : ℝ) * w * (1 - xn) * pPos) • reluVec (-wSign) +
              ((d : ℝ) * w * xn * (e - pPos)) • reluVec wSign) i
        = (w ^ 2 * (d : ℝ) * (1 - xn) * pPos * (∑ i : Fin r, wSign i * max (-wSign i) 0) +
            w ^ 2 * (d : ℝ) * xn * (e - pPos) * (∑ i : Fin r, wSign i * max (wSign i) 0)) *
            α k := by
          rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.transpose_apply, Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply,
            PiLp.neg_apply, reluVec_apply, smul_eq_mul]
          ring
      _ = w ^ 2 * (d : ℝ) * ((1 - xn) * pPos * ((β : ℝ) - (r : ℝ)) +
            xn * (e - pPos) * (β : ℝ)) * α k := by
          rw [hneg_sum, hpos_sum]
          ring
  rw [hmw2, ← add_smul]
  congr 1
  have hbit : xn * xn = xn := by
    rcases (by omega : seq (Fin.last n.1) = 0 ∨ seq (Fin.last n.1) = 1) with h | h <;>
      simp [xn, h]
  calc e * xn - pPos +
        w ^ 2 * (d : ℝ) * ((1 - xn) * pPos * ((β : ℝ) - (r : ℝ)) + xn * (e - pPos) * (β : ℝ))
      = e * xn - pPos +
          w ^ 2 * (d : ℝ) *
            ((e * xn - pPos) * ((2 * (β : ℝ) - (r : ℝ)) * xn + (r : ℝ) - (β : ℝ)) -
              (2 * (β : ℝ) - (r : ℝ)) * e * (xn * xn - xn)) := by ring
    _ = (e * xn - pPos) *
          (1 + w ^ 2 * (d : ℝ) * ((2 * (β : ℝ) - (r : ℝ)) * xn + (r : ℝ) - (β : ℝ))) := by
        rw [hbit]
        ring

/-- Low-rank weight-tied linear logit formula `logit θ n seq`. -/
theorem logit_lowRank {d N r : ℕ} {θ : TransformerParams d N r}
    {α v : EuclideanSpace ℝ (Fin d)} {wSign : EuclideanSpace ℝ (Fin r)} {e pPos w b : ℝ}
    (hα : ∀ k : Fin d, α k = 1 ∨ α k = -1)
    (hwSign : ∀ i : Fin r, wSign i = 1 ∨ wSign i = -1)
    (hpPos : 0 < pPos) (hep : pPos < e) (hw : 0 < w)
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α)
    (hwV : θ.wV = Matrix.of fun k l ↦ α k * v l) (hvα : ⟪v, α⟫_ℝ = 0)
    (hw1 : θ.w1 = Matrix.of fun i k ↦ w * wSign i * α k)
    (hw2 : θ.w2 = θ.w1ᵀ) (hb : θ.b = b)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    let β : ℕ := (Finset.univ.filter fun i : Fin r ↦ wSign i = 1).card
    let xn : ℝ := (seq (Fin.last n.1)).val
    logit θ n seq =
      e * (d : ℝ) * (e * xn - pPos) *
        (1 + w ^ 2 * (d : ℝ) * ((2 * (β : ℝ) - (r : ℝ)) * xn + (r : ℝ) - (β : ℝ))) + b := by
  intro β xn
  rw [logit_eq, ffnOut_lowRank hα hwSign hpPos hep hw he hpos hwV hvα hw1 hw2, he, hb,
    inner_smul_left, inner_smul_right, inner_self_of_coords_pm_one hα]
  simp only [conj_trivial]
  ring

/-- Low-rank next-token prediction probability formula `predProb θ n seq` split across the binary
values of the final context token `x_n ∈ {0, 1}`. -/
theorem predProb_lowRank {d N r : ℕ} {θ : TransformerParams d N r}
    {α v : EuclideanSpace ℝ (Fin d)} {wSign : EuclideanSpace ℝ (Fin r)} {e pPos w b : ℝ}
    (hα : ∀ k : Fin d, α k = 1 ∨ α k = -1)
    (hwSign : ∀ i : Fin r, wSign i = 1 ∨ wSign i = -1)
    (hpPos : 0 < pPos) (hep : pPos < e) (hw : 0 < w)
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α)
    (hwV : θ.wV = Matrix.of fun k l ↦ α k * v l) (hvα : ⟪v, α⟫_ℝ = 0)
    (hw1 : θ.w1 = Matrix.of fun i k ↦ w * wSign i * α k)
    (hw2 : θ.w2 = θ.w1ᵀ) (hb : θ.b = b)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    let β : ℕ := (Finset.univ.filter fun i : Fin r ↦ wSign i = 1).card
    let xn : ℝ := (seq (Fin.last n.1)).val
    predProb θ n seq =
      xn * Real.sigmoid (e * (d : ℝ) * (e - pPos) * (1 + (β : ℝ) * w ^ 2 * (d : ℝ)) + b) +
        (1 - xn) * Real.sigmoid
          (-e * (d : ℝ) * pPos * (1 + ((r : ℝ) - (β : ℝ)) * w ^ 2 * (d : ℝ)) + b) := by
  intro β xn
  rw [predProb_eq, logit_lowRank hα hwSign hpPos hep hw he hpos hwV hvα hw1 hw2 hb]
  rcases (by omega : seq (Fin.last n.1) = 0 ∨ seq (Fin.last n.1) = 1) with hlast | hlast
  · have hxn : xn = 0 := by simp [xn, hlast]
    dsimp only
    change Real.sigmoid (e * (d : ℝ) * (e * xn - pPos) *
        (1 + w ^ 2 * (d : ℝ) * ((2 * (β : ℝ) - (r : ℝ)) * xn + (r : ℝ) - (β : ℝ))) + b) = _
    rw [hxn]
    simp only [mul_zero, zero_sub, zero_mul, zero_add, sub_zero, one_mul]
    congr 1
    ring
  · have hxn : xn = 1 := by simp [xn, hlast]
    dsimp only
    change Real.sigmoid (e * (d : ℝ) * (e * xn - pPos) *
        (1 + w ^ 2 * (d : ℝ) * ((2 * (β : ℝ) - (r : ℝ)) * xn + (r : ℝ) - (β : ℝ))) + b) = _
    rw [hxn]
    simp only [mul_one, one_mul, sub_self, zero_mul, add_zero]
    congr 1
    ring

/-- Specialization of `ffnOut_lowRank` when `θ.wV = 0`. -/
theorem ffnOut_lowRank_of_wV_eq_zero {d N r : ℕ} {θ : TransformerParams d N r}
    {α : EuclideanSpace ℝ (Fin d)} {wSign : EuclideanSpace ℝ (Fin r)} {e pPos w : ℝ}
    (hα : ∀ k : Fin d, α k = 1 ∨ α k = -1)
    (hwSign : ∀ i : Fin r, wSign i = 1 ∨ wSign i = -1)
    (hpPos : 0 < pPos) (hep : pPos < e) (hw : 0 < w)
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α)
    (hwV : θ.wV = 0)
    (hw1 : θ.w1 = Matrix.of fun i k ↦ w * wSign i * α k)
    (hw2 : θ.w2 = θ.w1ᵀ)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    let β : ℕ := (Finset.univ.filter fun i : Fin r ↦ wSign i = 1).card
    let xn : ℝ := (seq (Fin.last n.1)).val
    ffnOut θ n seq =
      ((e * xn - pPos) *
          (1 + w ^ 2 * (d : ℝ) * ((2 * (β : ℝ) - (r : ℝ)) * xn + (r : ℝ) - (β : ℝ)))) • α := by
  have hwV0 : θ.wV = Matrix.of fun k l ↦ α k * (0 : EuclideanSpace ℝ (Fin d)) l := by
    rw [hwV]
    ext k l
    simp
  exact ffnOut_lowRank hα hwSign hpPos hep hw he hpos hwV0 (inner_zero_left α) hw1 hw2 n seq

/-- Specialization of `logit_lowRank` when `θ.wV = 0`. -/
theorem logit_lowRank_of_wV_eq_zero {d N r : ℕ} {θ : TransformerParams d N r}
    {α : EuclideanSpace ℝ (Fin d)} {wSign : EuclideanSpace ℝ (Fin r)} {e pPos w b : ℝ}
    (hα : ∀ k : Fin d, α k = 1 ∨ α k = -1)
    (hwSign : ∀ i : Fin r, wSign i = 1 ∨ wSign i = -1)
    (hpPos : 0 < pPos) (hep : pPos < e) (hw : 0 < w)
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α)
    (hwV : θ.wV = 0)
    (hw1 : θ.w1 = Matrix.of fun i k ↦ w * wSign i * α k)
    (hw2 : θ.w2 = θ.w1ᵀ) (hb : θ.b = b)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    let β : ℕ := (Finset.univ.filter fun i : Fin r ↦ wSign i = 1).card
    let xn : ℝ := (seq (Fin.last n.1)).val
    logit θ n seq =
      e * (d : ℝ) * (e * xn - pPos) *
        (1 + w ^ 2 * (d : ℝ) * ((2 * (β : ℝ) - (r : ℝ)) * xn + (r : ℝ) - (β : ℝ))) + b := by
  have hwV0 : θ.wV = Matrix.of fun k l ↦ α k * (0 : EuclideanSpace ℝ (Fin d)) l := by
    rw [hwV]
    ext k l
    simp
  exact logit_lowRank hα hwSign hpPos hep hw he hpos hwV0 (inner_zero_left α) hw1 hw2 hb n seq

/-- Specialization of `predProb_lowRank` when `θ.wV = 0`. -/
theorem predProb_lowRank_of_wV_eq_zero {d N r : ℕ} {θ : TransformerParams d N r}
    {α : EuclideanSpace ℝ (Fin d)} {wSign : EuclideanSpace ℝ (Fin r)} {e pPos w b : ℝ}
    (hα : ∀ k : Fin d, α k = 1 ∨ α k = -1)
    (hwSign : ∀ i : Fin r, wSign i = 1 ∨ wSign i = -1)
    (hpPos : 0 < pPos) (hep : pPos < e) (hw : 0 < w)
    (he : θ.e = e • α) (hpos : ∀ m : Fin N, θ.pos m = (-pPos) • α)
    (hwV : θ.wV = 0)
    (hw1 : θ.w1 = Matrix.of fun i k ↦ w * wSign i * α k)
    (hw2 : θ.w2 = θ.w1ᵀ) (hb : θ.b = b)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    let β : ℕ := (Finset.univ.filter fun i : Fin r ↦ wSign i = 1).card
    let xn : ℝ := (seq (Fin.last n.1)).val
    predProb θ n seq =
      xn * Real.sigmoid (e * (d : ℝ) * (e - pPos) * (1 + (β : ℝ) * w ^ 2 * (d : ℝ)) + b) +
        (1 - xn) * Real.sigmoid
          (-e * (d : ℝ) * pPos * (1 + ((r : ℝ) - (β : ℝ)) * w ^ 2 * (d : ℝ)) + b) := by
  have hwV0 : θ.wV = Matrix.of fun k l ↦ α k * (0 : EuclideanSpace ℝ (Fin d)) l := by
    rw [hwV]
    ext k l
    simp
  exact predProb_lowRank hα hwSign hpPos hep hw he hpos hwV0 (inner_zero_left α) hw1 hw2 hb n seq

/-- Non-vacuity benchmark on `d = 2, N = 2, r = 4` with `α = !₂[1, -1]`, non-zero orthogonal
`v = !₂[1, 1]`, non-zero rank-1 `wQ, wK`, and mixed-sign `wSign = ![1, 1, -1, 1]` (`β = 3`),
simultaneously instantiating `attnOut_lowRank`, `ffnOut_lowRank`, `logit_lowRank`, and
`predProb_lowRank`. -/
theorem lowRank_forwardPass_benchmark :
    let α : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let wSign : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, -1, 1]
    let θ : TransformerParams 2 2 4 :=
      { e := (2 : ℝ) • α
        pos := fun _ ↦ (-1 : ℝ) • α
        wQ := Matrix.of fun k l ↦ α k * α l
        wK := Matrix.of fun k l ↦ α k * α l
        wV := Matrix.of fun k l ↦ α k * v l
        w1 := Matrix.of fun i k ↦ 1 * wSign i * α k
        w2 := (Matrix.of fun i k ↦ 1 * wSign i * α k)ᵀ
        b := 0 }
    θ.wV ≠ 0 ∧
      logit θ ⟨1, by decide⟩ ![0, 1] = 28 ∧
      logit θ ⟨1, by decide⟩ ![1, 0] = -12 ∧
      predProb θ ⟨1, by decide⟩ ![0, 1] = Real.sigmoid 28 := by
  intro α v wSign θ
  have hα : ∀ k : Fin 2, α k = 1 ∨ α k = -1 := fun k ↦ by
    fin_cases k <;> simp [α]
  have hwSign : ∀ i : Fin 4, wSign i = 1 ∨ wSign i = -1 := fun i ↦ by
    fin_cases i <;> simp [wSign]
  have hvα : ⟪v, α⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [α, v]
  have hβ : (Finset.univ.filter fun i : Fin 4 ↦ wSign i = 1).card = 3 := by
    have hmem : (Finset.univ.filter fun i : Fin 4 ↦ wSign i = 1) = {0, 1, 3} := by
      ext i
      fin_cases i <;> simp [wSign]; norm_num
    rw [hmem]
    decide
  have hwV_ne : θ.wV ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [θ, α, v] at h00
  refine ⟨hwV_ne, ?_, ?_, ?_⟩
  · rw [logit_lowRank hα hwSign zero_lt_one one_lt_two zero_lt_one rfl (fun _ ↦ rfl) rfl hvα rfl
      rfl rfl ⟨1, by decide⟩ ![0, 1]]
    dsimp only
    rw [hβ]
    simp only [Fin.last]
    norm_num
  · rw [logit_lowRank hα hwSign zero_lt_one one_lt_two zero_lt_one rfl (fun _ ↦ rfl) rfl hvα rfl
      rfl rfl ⟨1, by decide⟩ ![1, 0]]
    dsimp only
    rw [hβ]
    simp only [Fin.last]
    norm_num
  · rw [predProb_lowRank hα hwSign zero_lt_one one_lt_two zero_lt_one rfl (fun _ ↦ rfl) rfl hvα
      rfl rfl rfl ⟨1, by decide⟩ ![0, 1]]
    dsimp only
    rw [hβ]
    simp only [Fin.last]
    norm_num

end LowRankOptima

/-! ### Canonical reparameterization for all `e : ℝ` and negative-`e` counterexample witness -/

section CanonicalReparamAllE

/-- Explicit evaluation at `d = 1, N = 1, e = -1, w = 1, b = 0, seq = ![1]` showing that
`canonicalParams` (with fixed positive `α`) gives logit `1 / 2`, whereas `canonicalLogitBias`
equals `5 / 2`. -/
theorem logit_canonicalParams_neg_one_vals :
    logit (canonicalParams 1 1 le_rfl (-1) 1 0) ⟨0, (le_rfl : 1 ≤ 1)⟩ ![1] = 1 / 2 ∧
      canonicalLogitBias (-1) 1 0 1 = 5 / 2 := by
  refine ⟨?_, ?_⟩
  · set n0 : Fin 1 := ⟨0, (le_rfl : 1 ≤ 1)⟩
    set θ := canonicalParams 1 1 le_rfl (-1) 1 0
    have hθ : θ = canonicalParams 1 1 le_rfl (-1) 1 0 := rfl
    rw [canonicalParams_eq] at hθ
    have he0 : θ.e 0 = -1 := by
      rw [hθ]
      simp
    have hpos0 : θ.pos n0 0 = 1 / 2 := by
      rw [hθ]
      simp
    have hwV : θ.wV = 0 := by rw [hθ]
    have hy0 : attnOut θ n0 ![1] 0 = -1 / 2 := by
      rw [attnOut_eq, hwV, embedVec_eq]
      simp only [n0, matVec_zero_left, smul_zero, Finset.sum_const_zero, add_zero, Fin.last_zero,
        Matrix.cons_val_zero, Fin.val_one, Nat.cast_one, one_smul, PiLp.add_apply, he0, hpos0]
      norm_num
    have hrelu : reluVec (matVec θ.w1 (attnOut θ n0 ![1])) = 0 := by
      ext i
      rw [reluVec_apply, matVec_apply, Fin.sum_univ_one, hy0]
      have hw1i : θ.w1 i 0 = 1 := by
        rw [hθ]
        simp
      rw [hw1i]
      exact max_eq_right (by norm_num)
    have hffn0 : ffnOut θ n0 ![1] 0 = -1 / 2 := by
      rw [ffnOut_eq]
      dsimp only
      rw [hrelu, matVec_zero_right, add_zero, hy0]
    have hb0 : θ.b = 0 := by rw [hθ]
    rw [logit_eq, hb0, PiLp.inner_apply, Fin.sum_univ_one, he0, hffn0]
    norm_num
  · rw [canonicalLogitBias_def]
    norm_num

/-- Counterexample showing that for fixed `α = (1 / √d) • 1` (`canonicalParams`), evaluating at
`e = -1 < 0` does not match `canonicalLogitBias (-1) 1 0 1`. -/
theorem logit_canonicalParams_neg_e_ne :
    logit (canonicalParams 1 1 le_rfl (-1) 1 0) ⟨0, (le_rfl : 1 ≤ 1)⟩ ![1] ≠
      canonicalLogitBias (-1) 1 0 1 := by
  rw [logit_canonicalParams_neg_one_vals.1, logit_canonicalParams_neg_one_vals.2]
  norm_num

/-- Sign-matched unit vector `α_e ∈ {±1}^d / √d` with coordinates `(if 0 ≤ e then 1 else -1) / √d`.
-/
noncomputable def signUnitVec (d : ℕ) (e : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (if 0 ≤ e then (1 : ℝ) else -1) / Real.sqrt d)

/-- Unfolding identity for `signUnitVec`. -/
theorem signUnitVec_def (d : ℕ) (e : ℝ) :
    signUnitVec d e =
      WithLp.toLp 2 (fun _ : Fin d ↦ (if 0 ≤ e then (1 : ℝ) else -1) / Real.sqrt d) :=
  rfl

/-- Every coordinate of `signUnitVec d e` lies in `{1 / √d, -1 / √d}`, so `signUnitVec d e` belongs
to `{±1}^d / √d`. -/
theorem signUnitVec_apply_mem (d : ℕ) (e : ℝ) (k : Fin d) :
    signUnitVec d e k = 1 / Real.sqrt d ∨ signUnitVec d e k = -1 / Real.sqrt d := by
  rw [signUnitVec_def]
  change (if 0 ≤ e then (1 : ℝ) else -1) / Real.sqrt d = _ ∨ _
  split_ifs <;> simp

/-- For `1 ≤ d`, `signUnitVec d e` has self-inner-product `1`. -/
theorem inner_signUnitVec_self {d : ℕ} (hd : 1 ≤ d) (e : ℝ) :
    ⟪signUnitVec d e, signUnitVec d e⟫_ℝ = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
  have hs_sq : (if 0 ≤ e then (1 : ℝ) else -1) * (if 0 ≤ e then (1 : ℝ) else -1) = 1 := by
    split_ifs <;> norm_num
  rw [PiLp.inner_apply]
  calc ∑ k : Fin d, ⟪signUnitVec d e k, signUnitVec d e k⟫_ℝ
      = ∑ _k : Fin d, (1 / (Real.sqrt d * Real.sqrt d)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, signUnitVec_def]
        change ((if 0 ≤ e then (1 : ℝ) else -1) / Real.sqrt d) *
          ((if 0 ≤ e then (1 : ℝ) else -1) / Real.sqrt d) = _
        rw [div_mul_div_comm, hs_sq]
    _ = (d : ℝ) * (1 / (d : ℝ)) := by
        rw [hsq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = 1 := mul_one_div_cancel hd_ne

/-- For `1 ≤ d`, `signUnitVec d e` has Euclidean norm `1`. -/
theorem norm_signUnitVec {d : ℕ} (hd : 1 ≤ d) (e : ℝ) :
    ‖signUnitVec d e‖ = 1 := by
  have hsq : ‖signUnitVec d e‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), inner_signUnitVec_self hd e]
    rfl
  nlinarith [norm_nonneg (signUnitVec d e)]

/-- Global sign-matched canonical rank-1 parameter bundle in `TransformerParams d N (4 * d)` using
`α_e = signUnitVec d e ∈ {±1}^d / √d` and scalar `|e| ≥ 0` (so `θ.e = |e| • α_e = e • (1 / √d)`
and `θ.pos _ = (-|e| / 2) • α_e = (-e / 2) • (1 / √d)`). -/
noncomputable def signMatchedCanonicalParams (d N : ℕ) (hd : 1 ≤ d) (e w b : ℝ) :
    TransformerParams d N (4 * d) :=
  let _ := hd
  let α := signUnitVec d e
  { e := |e| • α
    pos := fun _ ↦ (-|e| / 2) • α
    wQ := 0
    wK := 0
    wV := 0
    w1 := Matrix.of fun (_ : Fin (4 * d)) (k : Fin d) ↦ (|w| / Real.sqrt d) * α k
    w2 := Matrix.of fun (k : Fin d) (_ : Fin (4 * d)) ↦ (w / Real.sqrt d) * α k
    b := b }

/-- Unfolding identity for `signMatchedCanonicalParams`. -/
theorem signMatchedCanonicalParams_def (d N : ℕ) (hd : 1 ≤ d) (e w b : ℝ) :
    signMatchedCanonicalParams d N hd e w b =
      let α := signUnitVec d e
      { e := |e| • α
        pos := fun _ ↦ (-|e| / 2) • α
        wQ := 0
        wK := 0
        wV := 0
        w1 := Matrix.of fun (_ : Fin (4 * d)) (k : Fin d) ↦ (|w| / Real.sqrt d) * α k
        w2 := Matrix.of fun (k : Fin d) (_ : Fin (4 * d)) ↦ (w / Real.sqrt d) * α k
        b := b } :=
  rfl

/-- For `0 ≤ e`, `signMatchedCanonicalParams` agrees identically with `canonicalParams`. -/
theorem signMatchedCanonicalParams_of_nonneg {d N : ℕ} (hd : 1 ≤ d) {e : ℝ} (he : 0 ≤ e)
    (w b : ℝ) :
    signMatchedCanonicalParams d N hd e w b = canonicalParams d N hd e w b := by
  have hα : signUnitVec d e = WithLp.toLp 2 (fun _ : Fin d ↦ 1 / Real.sqrt d) := by
    ext k
    simp [signUnitVec_def, ite_eq_left he]
  rw [signMatchedCanonicalParams_def, canonicalParams_eq]
  dsimp only
  rw [hα, abs_of_nonneg he]

/-- For all `e, w, b : ℝ`, the token embedding of `signMatchedCanonicalParams` satisfies
`|e| • signUnitVec d e = (canonicalParams d N hd e w b).e`. -/
theorem signMatchedCanonicalParams_e_eq {d N : ℕ} (hd : 1 ≤ d) (e w b : ℝ) :
    (signMatchedCanonicalParams d N hd e w b).e = (canonicalParams d N hd e w b).e := by
  rw [signMatchedCanonicalParams_def, canonicalParams_eq]
  ext k
  change |e| * ((if 0 ≤ e then (1 : ℝ) else -1) / Real.sqrt d) = e * (1 / Real.sqrt d)
  rcases le_or_gt 0 e with he | he
  · rw [ite_eq_left he, abs_of_nonneg he]
  · rw [ite_eq_right (not_le.mpr he), abs_of_neg he]
    ring

/-- For all `e, w, b : ℝ`, the positional embeddings of `signMatchedCanonicalParams` satisfy
`(-|e| / 2) • signUnitVec d e = (canonicalParams d N hd e w b).pos n`. -/
theorem signMatchedCanonicalParams_pos_eq {d N : ℕ} (hd : 1 ≤ d) (e w b : ℝ) (n : Fin N) :
    (signMatchedCanonicalParams d N hd e w b).pos n = (canonicalParams d N hd e w b).pos n := by
  rw [signMatchedCanonicalParams_def, canonicalParams_eq]
  ext k
  change (-|e| / 2) * ((if 0 ≤ e then (1 : ℝ) else -1) / Real.sqrt d) =
    (-e / 2) * (1 / Real.sqrt d)
  rcases le_or_gt 0 e with he | he
  · rw [ite_eq_left he, abs_of_nonneg he]
  · rw [ite_eq_right (not_le.mpr he), abs_of_neg he]
    ring

/-- Forward-pass logit identity for `signMatchedCanonicalParams` valid for all `e, w, b : ℝ`. -/
theorem logit_signMatchedCanonicalParams {d N : ℕ} (hd : 1 ≤ d) (e w b : ℝ)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    logit (signMatchedCanonicalParams d N hd e w b) n seq =
      canonicalLogitBias e w b (seq (Fin.last n.1)) := by
  set θ := signMatchedCanonicalParams d N hd e w b
  set α := signUnitVec d e
  have hinnerα : ⟪α, α⟫_ℝ = 1 := inner_signUnitVec_self hd e
  have hsumα : ∑ k : Fin d, α k * α k = 1 := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using hinnerα
  have hy : attnOut θ n seq = (|e| * ((seq (Fin.last n.1)).val : ℝ) - |e| / 2) • α := by
    rw [attnOut_eq, embedVec_eq]
    simp only [θ, signMatchedCanonicalParams, matVec_zero_left, smul_zero, Finset.sum_const_zero,
      add_zero]
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
  have hw1 : ∀ i : Fin (4 * d),
      matVec θ.w1 (attnOut θ n seq) i =
        (|w| / Real.sqrt d) * (|e| * ((seq (Fin.last n.1)).val : ℝ) - |e| / 2) := by
    intro i
    rw [hy, matVec_apply]
    calc ∑ k : Fin d, θ.w1 i k * ((|e| * ((seq (Fin.last n.1)).val : ℝ) - |e| / 2) • α) k
        = ((|w| / Real.sqrt d) * (|e| * ((seq (Fin.last n.1)).val : ℝ) - |e| / 2)) *
            ∑ k : Fin d, α k * α k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [θ, signMatchedCanonicalParams, α, Matrix.of_apply, PiLp.smul_apply,
            smul_eq_mul]
          ring
      _ = (|w| / Real.sqrt d) * (|e| * ((seq (Fin.last n.1)).val : ℝ) - |e| / 2) := by
          rw [hsumα, mul_one]
  rcases (by omega : seq (Fin.last n.1) = 0 ∨ seq (Fin.last n.1) = 1) with hlast | hlast
  · have hrelu : reluVec (matVec θ.w1 (attnOut θ n seq)) = 0 := by
      ext i
      rw [reluVec_apply, hw1 i, hlast]
      refine max_eq_right ?_
      simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_sub]
      have hnonneg : 0 ≤ (|w| / Real.sqrt d) * (|e| / 2) := by positivity
      linarith
    have hffn : ffnOut θ n seq = (-|e| / 2) • α := by
      rw [ffnOut_eq]
      dsimp only
      rw [hrelu, matVec_zero_right, add_zero, hy, hlast]
      congr 1
      simp only [Fin.val_zero, CharP.cast_eq_zero]
      ring
    rw [logit_eq, hffn, canonicalLogitBias_def, hlast]
    simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_add]
    change ⟪|e| • α, (-|e| / 2) • α⟫_ℝ + b = _
    rw [inner_smul_left, inner_smul_right, hinnerα]
    simp only [conj_trivial, mul_one]
    have habs_sq : |e| * |e| = e ^ 2 := by rw [← sq, sq_abs]
    linarith
  · have hmw2 : matVec θ.w2 (reluVec (matVec θ.w1 (attnOut θ n seq))) =
        (2 * w * |w| * |e|) • α := by
      ext k
      rw [matVec_apply]
      have hterm : ∀ i : Fin (4 * d),
          θ.w2 k i * reluVec (matVec θ.w1 (attnOut θ n seq)) i =
            ((w * |w| * |e|) / (2 * (d : ℝ))) * α k := by
        intro i
        rw [reluVec_apply, hw1 i, hlast]
        simp only [Fin.val_one, Nat.cast_one, mul_one]
        have hpos_val : 0 ≤ (|w| / Real.sqrt d) * (|e| - |e| / 2) :=
          mul_nonneg (by positivity) (by linarith [abs_nonneg e])
        rw [max_eq_left hpos_val]
        simp only [θ, signMatchedCanonicalParams, α, Matrix.of_apply]
        calc (w / Real.sqrt d * α k) * (|w| / Real.sqrt d * (|e| - |e| / 2))
            = (w * |w| * |e|) / (2 * (Real.sqrt d * Real.sqrt d)) * α k := by
              field_simp [hsqrt_pos.ne']
              ring
          _ = ((w * |w| * |e|) / (2 * (d : ℝ))) * α k := by rw [hsq]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      simp only [PiLp.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hd_ne]
      ring
    have hffn : ffnOut θ n seq = (|e| / 2 + 2 * w * |w| * |e|) • α := by
      rw [ffnOut_eq]
      dsimp only
      rw [hmw2, hy, hlast, ← add_smul]
      congr 1
      simp only [Fin.val_one, Nat.cast_one]
      ring
    rw [logit_eq, hffn, canonicalLogitBias_def, hlast]
    simp only [Fin.val_one, Nat.cast_one, mul_one]
    change ⟪|e| • α, (|e| / 2 + 2 * w * |w| * |e|) • α⟫_ℝ + b = _
    rw [inner_smul_left, inner_smul_right, hinnerα]
    simp only [conj_trivial, mul_one]
    have habs_sq : |e| ^ 2 = e ^ 2 := sq_abs e
    linear_combination (1 / 2 + 2 * w * |w|) * habs_sq

/-- Forward-pass prediction probability identity for `signMatchedCanonicalParams` valid for all
`e, w, b : ℝ`. -/
theorem predProb_signMatchedCanonicalParams {d N : ℕ} (hd : 1 ≤ d) (e w b : ℝ)
    (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2) :
    predProb (signMatchedCanonicalParams d N hd e w b) n seq =
      Real.sigmoid (canonicalLogitBias e w b (seq (Fin.last n.1))) := by
  rw [predProb_eq, logit_signMatchedCanonicalParams hd e w b n seq]

/-- Forward-pass population loss identity for `signMatchedCanonicalParams` valid for all
`e, w, b : ℝ`. -/
theorem populationLoss_signMatchedCanonicalParams {d N : ℕ} (hd : 1 ≤ d)
    (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (e w b : ℝ) :
    populationLoss p q hp hq (signMatchedCanonicalParams d N hd e w b) =
      canonicalLossBias p q hp hq N !₂[e, w, b] := by
  rw [populationLoss_eq, canonicalLossBias_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hy : ((ω (n.1 + 1)).val : ℝ) = 0 ∨ ((ω (n.1 + 1)).val : ℝ) = 1 := by
    rcases (by omega : ω (n.1 + 1) = 0 ∨ ω (n.1 + 1) = 1) with h | h <;> simp [h]
  have hlogit :
      logit (signMatchedCanonicalParams d N hd e w b) n (fun i : Fin (n.1 + 1) ↦ ω i.1) =
        canonicalLogitBias e w b (ω n.1) := by
    rw [logit_signMatchedCanonicalParams hd e w b n]
    rfl
  dsimp only
  rw [hlogit, crossEntropy_sigmoid_eq_logisticLoss hy]
  rfl

/-- Global sign-matched rank-1 realization theorem: for all `d, N` with `1 ≤ d` and all
`e, w, b : ℝ` (including `e < 0`), there exist a unit sign vector `α ∈ {±1}^d / √d` and a
canonical rank-1 parameter point `θ : TransformerParams d N (4 * d)` realizing both
`canonicalLogitBias e w b` at every context prefix and `canonicalLossBias p q hp hq N !₂[e, w, b]`
for every stationary binary Markov chain `(p, q) ∈ (0, 1)^2`. -/
theorem exists_signUnit_canonicalParams_all_e {d N : ℕ} (hd : 1 ≤ d) (e w b : ℝ) :
    ∃ (α : EuclideanSpace ℝ (Fin d)) (θ : TransformerParams d N (4 * d)),
      (∀ k : Fin d, α k = 1 / Real.sqrt d ∨ α k = -1 / Real.sqrt d) ∧
      ‖α‖ = 1 ∧
      θ.e = |e| • α ∧
      θ.pos = (fun _ ↦ (-|e| / 2) • α) ∧
      θ.wQ = 0 ∧ θ.wK = 0 ∧ θ.wV = 0 ∧
      θ.w1 = Matrix.of (fun (_ : Fin (4 * d)) (k : Fin d) ↦ (|w| / Real.sqrt d) * α k) ∧
      θ.w2 = Matrix.of (fun (k : Fin d) (_ : Fin (4 * d)) ↦ (w / Real.sqrt d) * α k) ∧
      θ.b = b ∧
      (∀ (n : Fin N) (seq : Fin (n.1 + 1) → Fin 2),
        logit θ n seq = canonicalLogitBias e w b (seq (Fin.last n.1))) ∧
      (∀ (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1),
        populationLoss p q hp hq θ = canonicalLossBias p q hp hq N !₂[e, w, b]) := by
  refine ⟨signUnitVec d e, signMatchedCanonicalParams d N hd e w b,
    signUnitVec_apply_mem d e, norm_signUnitVec hd e,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    logit_signMatchedCanonicalParams hd e w b,
    fun p q hp hq ↦ populationLoss_signMatchedCanonicalParams hd p q hp hq e w b⟩

/-- Non-vacuity benchmark on `d = 2, N = 2, e = -2, w = -1, b = 1 / 3` verifying unit norm of
`signUnitVec`, exact negative-`e` forward-pass logits `-5 / 3` and `-17 / 3`, and the population
loss identity at `p = 1 / 3, q = 2 / 3`. -/
theorem signMatchedCanonicalParams_neg_benchmark :
    let hd : 1 ≤ 2 := by decide
    let hp : (1 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let hq : (2 / 3 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let θ := signMatchedCanonicalParams 2 2 hd (-2) (-1) (1 / 3)
    ‖signUnitVec 2 (-2)‖ = 1 ∧
      logit θ ⟨1, by decide⟩ ![1, 0] = -5 / 3 ∧
      logit θ ⟨1, by decide⟩ ![0, 1] = -17 / 3 ∧
      populationLoss (1 / 3) (2 / 3) hp hq θ =
        canonicalLossBias (1 / 3) (2 / 3) hp hq 2 !₂[-2, -1, 1 / 3] := by
  intro hd hp hq θ
  refine ⟨norm_signUnitVec hd (-2), ?_, ?_,
    populationLoss_signMatchedCanonicalParams hd (1 / 3) (2 / 3) hp hq (-2) (-1) (1 / 3)⟩
  · rw [logit_signMatchedCanonicalParams hd (-2) (-1) (1 / 3) ⟨1, by decide⟩ ![1, 0],
      canonicalLogitBias_def]
    simp only [Fin.last]
    norm_num
  · rw [logit_signMatchedCanonicalParams hd (-2) (-1) (1 / 3) ⟨1, by decide⟩ ![0, 1],
      canonicalLogitBias_def]
    simp only [Fin.last]
    norm_num

end CanonicalReparamAllE

end Papers.arxiv_2406_03072
