module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Binghui Peng, Hongxun Wu,
   "Theoretical limitations of multi-layer Transformer", arXiv:2412.02975,
   https://arxiv.org/abs/2412.02975. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2412_02975.Defs
public import Papers.arxiv_2412_02975.Reduction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Retrieval-Averaging Head & Prompt Addressing (`arXiv:2412.02975`, Appendix A)

This module formalizes the exact finite-precision retrieval-and-averaging attention head and
prompt-layout addressing infrastructure shared across the Appendix A upper bounds
(Corollaries 1.2–1.4) and Appendix B symmetric-circuit simulation:

- **Exact Fixed-Point Quantization & Retrieval Head** (`toFixed_natCast`,
  `toFixed_eq_zero_of_bounds`, `fromFixed_natCast_of_lt`, `evalHead_retrieval_avg`,
  `evalHead_retrieval_unique`, `mkRetrievalHead`): an `O(log n)`-precision attention head that
  computes exact rational averages over matching binary keys and exact retrieval on unique keys.
- **Prompt Addressing & Parameter Bounds** (`tokenPos`, `buildPrompt_tokenPos`,
  `tokenPos_injective`, `eq_pad_or_tokenPos`, `N_lt_promptLen`, `card_query_lt_promptLen`).
- **Embedding Vector Helpers** (`mkTokenVec`, `updateQueryPayload`).
-/

public section

namespace Papers.arxiv_2412_02975

/-! ## Exact Fixed-Point Quantization & Retrieval-Averaging Head (Appendix A) -/

/-- Exact fixed-point quantization of a natural number: `toFixed p f m = m * 2^f (mod 2^p)`. -/
theorem toFixed_natCast (p f m : ℕ) :
    toFixed p f (m : ℝ) = ((m * 2 ^ f : ℕ) : ZMod (2 ^ p)) := by
  rw [toFixed_eq]
  have h : (m : ℝ) * (2 : ℝ) ^ f = (((m * 2 ^ f : ℕ) : ℤ) : ℝ) := by push_cast; rfl
  rw [h, Int.floor_intCast]
  simp

/-- Any real `x ≥ 0` with `x * 2^f < 1` quantizes to exact `0` in `toFixed p f`. -/
theorem toFixed_eq_zero_of_bounds (p f : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x * (2 : ℝ) ^ f < 1) :
    toFixed p f x = 0 := by
  rw [toFixed_eq]
  have hf : ⌊x * (2 : ℝ) ^ f⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by positivity, h1⟩
  simp [hf]

/-- Exact fixed-point decoding of a non-negative integer `m` with `2 * (m * 2^f) < 2^p`. -/
theorem fromFixed_natCast_of_lt (p f m : ℕ) (hlt : 2 * (m * 2 ^ f) < 2 ^ p) :
    fromFixed p f ((m * 2 ^ f : ℕ) : ZMod (2 ^ p)) = (m : ℝ) := by
  rw [fromFixed_eq]
  have hle : m * 2 ^ f ≤ 2 ^ p / 2 := by omega
  rw [ZMod.valMinAbs_natCast_of_le_half hle]
  have hpos : (2 : ℝ) ^ f ≠ 0 := by positivity
  push_cast
  field_simp

/-- **General Fixed-Point Retrieval-Averaging Lemma**:
If `M ⊆ attnMask causal r` is nonempty, every matching position `t ∈ M` has exact attention score
`0` and value `v t : ℕ`, every non-matching position `t ∈ attnMask causal r \ M` has score
`≤ -(f + Nat.clog 2 (Vmax + 1) + 2) * log 2` and value in `[0, Vmax]`, and neither `|M| * 2^f`
nor `(∑ t ∈ M, v t) * 2^f` overflows signed `p`-bit fixed point, then `evalHead` computes the
exact average `(∑ t ∈ M, v t) / |M|`. -/
theorem evalHead_retrieval_avg {n H d p f : ℕ} {causal : Bool}
    (head : NonUniformAttentionHead n H d) (x : Fin n → Fin (H * d) → ℝ)
    (r : Fin n) (c : Fin d) (M : Finset (Fin n)) (hM_sub : M ⊆ attnMask causal r)
    (v : Fin n → ℕ) (Vmax : ℕ)
    (hmatch : ∀ t ∈ M, attnScore head x r t = 0 ∧ (head.V t).mulVec (x t) c = (v t : ℝ))
    (hmis : ∀ t ∈ attnMask causal r, t ∉ M →
      attnScore head x r t ≤ -(((f + Nat.clog 2 (Vmax + 1) + 2 : ℕ) : ℝ) * Real.log 2) ∧
      0 ≤ (head.V t).mulVec (x t) c ∧ (head.V t).mulVec (x t) c ≤ (Vmax : ℝ))
    (hden_lt : 2 * (M.card * 2 ^ f) < 2 ^ p)
    (hnum_lt : 2 * ((∑ t ∈ M, v t) * 2 ^ f) < 2 ^ p) :
    evalHead p f causal head x r c = (∑ t ∈ M, (v t : ℝ)) / (M.card : ℝ) := by
  set k := f + Nat.clog 2 (Vmax + 1) + 2
  have hexp_bound : Real.exp (-((k : ℝ) * Real.log 2)) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hclog : (Vmax : ℝ) + 1 ≤ (2 : ℝ) ^ Nat.clog 2 (Vmax + 1) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (Vmax + 1)
  have hwt_zero : ∀ t ∈ attnMask causal r, t ∉ M → attnWeight p f head x r t = 0 := by
    intro t ht htM
    rw [attnWeight_eq]
    refine toFixed_eq_zero_of_bounds p f (le_of_lt (Real.exp_pos _)) ?_
    have hs := (hmis t ht htM).1
    have hle : Real.exp (attnScore head x r t) ≤ ((2 : ℝ) ^ k)⁻¹ := by
      rw [← hexp_bound]; exact Real.exp_le_exp.mpr hs
    have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ f * (2 : ℝ) ^ Nat.clog 2 (Vmax + 1) * 4 := by
      simp only [k, pow_add]; ring
    have h1 : Real.exp (attnScore head x r t) * (2 : ℝ) ^ f ≤
        ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ f := mul_le_mul_of_nonneg_right hle (by positivity)
    have hlt1 : ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ f < 1 := by
      rw [h2k]
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ f := by positivity
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 (Vmax + 1) := by positivity
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (Vmax + 1) := by linarith
      rw [inv_mul_lt_iff₀ (by positivity)]
      nlinarith
    exact lt_of_le_of_lt h1 hlt1
  have hwv_zero : ∀ t ∈ attnMask causal r, t ∉ M → attnWeightedVal p f head x r t c = 0 := by
    intro t ht htM
    rw [attnWeightedVal_eq]
    obtain ⟨hs, hv0, hvmax⟩ := hmis t ht htM
    refine toFixed_eq_zero_of_bounds p f (mul_nonneg (le_of_lt (Real.exp_pos _)) hv0) ?_
    have hle : Real.exp (attnScore head x r t) ≤ ((2 : ℝ) ^ k)⁻¹ := by
      rw [← hexp_bound]; exact Real.exp_le_exp.mpr hs
    have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ f * (2 : ℝ) ^ Nat.clog 2 (Vmax + 1) * 4 := by
      simp only [k, pow_add]; ring
    have h1 : Real.exp (attnScore head x r t) * (head.V t).mulVec (x t) c * (2 : ℝ) ^ f ≤
        ((2 : ℝ) ^ k)⁻¹ * (Vmax : ℝ) * (2 : ℝ) ^ f := by
      have hm1 := mul_le_mul hle hvmax hv0 (by positivity)
      exact mul_le_mul_of_nonneg_right hm1 (by positivity)
    have hlt1 : ((2 : ℝ) ^ k)⁻¹ * (Vmax : ℝ) * (2 : ℝ) ^ f < 1 := by
      rw [h2k]
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ f := by positivity
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 (Vmax + 1) := by positivity
      rw [mul_assoc, inv_mul_lt_iff₀ (by positivity)]
      nlinarith
    exact lt_of_le_of_lt h1 hlt1
  have hden_sum : (∑ t ∈ attnMask causal r, attnWeight p f head x r t) =
      ((M.card * 2 ^ f : ℕ) : ZMod (2 ^ p)) := by
    rw [← Finset.sum_subset hM_sub hwt_zero]
    have hterm : ∀ t ∈ M, attnWeight p f head x r t = ((1 * 2 ^ f : ℕ) : ZMod (2 ^ p)) := by
      intro t ht
      rw [attnWeight_eq, (hmatch t ht).1, Real.exp_zero]
      simpa using toFixed_natCast p f 1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  have hnum_sum : (∑ t ∈ attnMask causal r, attnWeightedVal p f head x r t c) =
      (((∑ t ∈ M, v t) * 2 ^ f : ℕ) : ZMod (2 ^ p)) := by
    rw [← Finset.sum_subset hM_sub hwv_zero]
    have hterm : ∀ t ∈ M,
        attnWeightedVal p f head x r t c = ((v t * 2 ^ f : ℕ) : ZMod (2 ^ p)) := by
      intro t ht
      rw [attnWeightedVal_eq, (hmatch t ht).1, (hmatch t ht).2, Real.exp_zero, one_mul]
      exact toFixed_natCast p f (v t)
    rw [Finset.sum_congr rfl hterm]
    push_cast
    rw [Finset.sum_mul]
  rw [evalHead_apply, hnum_sum, hden_sum,
      fromFixed_natCast_of_lt p f (∑ t ∈ M, v t) hnum_lt,
      fromFixed_natCast_of_lt p f M.card hden_lt]
  simp

/-- **Unique-Match Retrieval Corollary**: when a single position `j ∈ attnMask causal r` matches,
`evalHead` retrieves `(v j : ℝ)` with exact zero error. -/
theorem evalHead_retrieval_unique {n H d p f : ℕ} {causal : Bool}
    (head : NonUniformAttentionHead n H d) (x : Fin n → Fin (H * d) → ℝ)
    (r j : Fin n) (c : Fin d) (hj : j ∈ attnMask causal r) (v : ℕ) (Vmax : ℕ)
    (hmatch : attnScore head x r j = 0 ∧ (head.V j).mulVec (x j) c = (v : ℝ))
    (hmis : ∀ t ∈ attnMask causal r, t ≠ j →
      attnScore head x r t ≤ -(((f + Nat.clog 2 (Vmax + 1) + 2 : ℕ) : ℝ) * Real.log 2) ∧
      0 ≤ (head.V t).mulVec (x t) c ∧ (head.V t).mulVec (x t) c ≤ (Vmax : ℝ))
    (hden_lt : 2 * 2 ^ f < 2 ^ p)
    (hnum_lt : 2 * (v * 2 ^ f) < 2 ^ p) :
    evalHead p f causal head x r c = (v : ℝ) := by
  have h := evalHead_retrieval_avg head x r c {j} (Finset.singleton_subset_iff.mpr hj)
    (fun _ ↦ v) Vmax
    (fun t ht ↦ by rw [Finset.mem_singleton.mp ht]; exact hmatch)
    (fun t ht ht' ↦ hmis t ht (by simpa using ht'))
    (by simpa using hden_lt)
    (by simpa using hnum_lt)
  simpa using h

/-! ## Binary-Key Inner-Product Construction & Uniform Retrieval Head -/

/-- Exact binary-key inner product: `⟨τ(q, 1-q), (a, 1-a)⟩ - τ D = 0` when `q = a`, and
`≤ -τ` whenever `q ≠ a` and `τ ≥ 0`. -/
theorem binaryKey_inner_eq {D : ℕ} (τ : ℝ) (q a : Fin D → Bool) :
    (∑ k : Fin D, ((if q k then τ else 0) * (if a k then 1 else 0) +
      (if q k then 0 else τ) * (if a k then 0 else 1))) - τ * (D : ℝ) =
      -(τ * ((Finset.univ.filter fun k : Fin D ↦ q k ≠ a k).card : ℝ)) := by
  have hterm : ∀ k : Fin D,
      (if q k then τ else 0) * (if a k then 1 else 0) +
        (if q k then 0 else τ) * (if a k then 0 else 1) =
      if q k = a k then τ else 0 := by
    intro k; cases q k <;> cases a k <;> simp
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hpart : (Finset.univ.filter fun k : Fin D ↦ q k = a k).card +
      (Finset.univ.filter fun k : Fin D ↦ q k ≠ a k).card = D := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    have hun : (Finset.univ.filter fun k : Fin D ↦ q k = a k) ∪
        (Finset.univ.filter fun k : Fin D ↦ q k ≠ a k) = Finset.univ := by
      ext k; simp [em]
    rw [hun, Finset.card_univ, Fintype.card_fin]
  have hpartr : ((Finset.univ.filter fun k : Fin D ↦ q k = a k).card : ℝ) +
      ((Finset.univ.filter fun k : Fin D ↦ q k ≠ a k).card : ℝ) = (D : ℝ) := by
    exact_mod_cast hpart
  rw [← hpartr]; ring

/-- Binary-key inner product equals `0` on identical keys. -/
theorem binaryKey_inner_eq_zero {D : ℕ} (τ : ℝ) (q : Fin D → Bool) :
    (∑ k : Fin D, ((if q k then τ else 0) * (if q k then 1 else 0) +
      (if q k then 0 else τ) * (if q k then 0 else 1))) - τ * (D : ℝ) = 0 := by
  rw [binaryKey_inner_eq]
  simp

/-- Binary-key inner product is at most `-τ` on distinct keys (`τ ≥ 0`). -/
theorem binaryKey_inner_le_neg {D : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {q a : Fin D → Bool} (hne : q ≠ a) :
    (∑ k : Fin D, ((if q k then τ else 0) * (if a k then 1 else 0) +
      (if q k then 0 else τ) * (if a k then 0 else 1))) - τ * (D : ℝ) ≤ -τ := by
  rw [binaryKey_inner_eq]
  have hex : ∃ k : Fin D, q k ≠ a k := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨k₀, hk₀⟩ := hex
  have hge1 : 1 ≤ (Finset.univ.filter fun k : Fin D ↦ q k ≠ a k).card :=
    Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
  have hge1r : (1 : ℝ) ≤ ((Finset.univ.filter fun k : Fin D ↦ q k ≠ a k).card : ℝ) := by
    exact_mod_cast hge1
  nlinarith

/-- Binary encoding of a pair `(tag, idx)` using `B` bits for each component. -/
def pairBits (B tag idx : ℕ) : Fin (2 * B) → Bool :=
  fun k ↦ if k.val < B then tag.testBit k.val else idx.testBit (k.val - B)

/-- `pairBits B` is injective on pairs `(tag, idx)` with `tag, idx < 2 ^ B`. -/
theorem pairBits_eq_iff {B tag₁ idx₁ tag₂ idx₂ : ℕ}
    (ht₁ : tag₁ < 2 ^ B) (hi₁ : idx₁ < 2 ^ B) (ht₂ : tag₂ < 2 ^ B) (hi₂ : idx₂ < 2 ^ B) :
    pairBits B tag₁ idx₁ = pairBits B tag₂ idx₂ ↔ tag₁ = tag₂ ∧ idx₁ = idx₂ := by
  constructor
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < B
      · have h' := congrFun h ⟨k, by omega⟩
        simpa [pairBits, hk] using h'
      · have hle : 2 ^ B ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ht₁ hle),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ht₂ hle)]
    · apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < B
      · have h' := congrFun h ⟨B + k, by omega⟩
        have hnot : ¬ B + k < B := by omega
        simpa [pairBits, hnot] using h'
      · have hle : 2 ^ B ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi₁ hle),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi₂ hle)]
  · rintro ⟨rfl, rfl⟩; rfl

/-- Helper for evaluating single-head (`H = 1`) multi-head attention. -/
theorem evalAttn_one_apply {n d p f : ℕ} {causal : Bool}
    (layer : NonUniformTransformerLayer n 1 d) (x : Fin n → Fin (1 * d) → ℝ)
    (r : Fin n) (c : Fin d) :
    evalAttn p f causal layer x r ⟨c.val, by omega⟩ =
      evalHead p f causal (layer.heads 0) x r c := by
  rw [evalAttn_apply]
  have heq : finProdFinEquiv.symm (⟨c.val, by omega⟩ : Fin (1 * d)) = (0, c) := by
    apply finProdFinEquiv.injective
    simp only [Equiv.apply_symm_apply]
    ext
    simp [finProdFinEquiv]
  rw [heq]

/-- Uniform single-head retrieval attention head (`H = 1`, head dimension `d`) reading:
- bias `1` at coordinate `0`,
- `D` key bits at coordinates `1 .. D`,
- `D` query bits at coordinates `D + 1 .. 2 * D`,
- `Vw` value coordinates at `2 * D + 1 .. 2 * D + Vw`. -/
def mkRetrievalHead (D Vw extra : ℕ) (τ : ℝ) : AttentionHead 1 (2 * D + 1 + Vw + extra) where
  Q i j :=
    if i.val < D then
      if j.val = D + 1 + i.val then τ else 0
    else if i.val < 2 * D then
      (if j.val = 0 then τ else 0) - (if j.val = D + 1 + (i.val - D) then τ else 0)
    else if i.val = 2 * D then
      if j.val = 0 then -τ * (D : ℝ) else 0
    else 0
  K i j :=
    if i.val < D then
      if j.val = 1 + i.val then 1 else 0
    else if i.val < 2 * D then
      (if j.val = 0 then 1 else 0) - (if j.val = 1 + (i.val - D) then 1 else 0)
    else if i.val = 2 * D then
      if j.val = 0 then 1 else 0
    else 0
  V i j :=
    if i.val < Vw then
      if j.val = 2 * D + 1 + i.val then 1 else 0
    else 0

private theorem sum_fin_indicator {d : ℕ} (a : ℕ) (ha : a < d) (c : ℝ) (v : Fin (1 * d) → ℝ) :
    (∑ j : Fin (1 * d), (if j.val = a then c else 0) * v j) = c * v ⟨a, by omega⟩ := by
  rw [Finset.sum_eq_single ⟨a, by omega⟩]
  · simp
  · intro j _ hne
    have hne' : j.val ≠ a := fun h ↦ hne (Fin.ext h)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Value projection of `mkRetrievalHead` extracts coordinate `2 * D + 1 + c`. -/
theorem mulVec_V_mkRetrievalHead (D Vw extra : ℕ) (τ : ℝ)
    (v : Fin (1 * (2 * D + 1 + Vw + extra)) → ℝ)
    (c : Fin (2 * D + 1 + Vw + extra)) (hc : c.val < Vw) :
    ((mkRetrievalHead D Vw extra τ).V.mulVec v) c = v ⟨2 * D + 1 + c.val, by omega⟩ := by
  change ∑ j : Fin (1 * (2 * D + 1 + Vw + extra)),
    (mkRetrievalHead D Vw extra τ).V c j * v j = _
  simp only [mkRetrievalHead, hc, ↓reduceIte]
  rw [sum_fin_indicator (2 * D + 1 + c.val) (by omega) 1 v, one_mul]

/-- Attention score of `mkRetrievalHead` equals `0` on matching binary keys and `≤ -τ` on distinct
binary keys (`τ ≥ 0`). -/
theorem attnScore_mkRetrievalHead {n D Vw extra : ℕ} (τ : ℝ)
    (x : Fin n → Fin (1 * (2 * D + 1 + Vw + extra)) → ℝ) (r t : Fin n)
    (q a : Fin D → Bool)
    (hr0 : x r ⟨0, by omega⟩ = 1) (ht0 : x t ⟨0, by omega⟩ = 1)
    (hrq : ∀ k : Fin D, x r ⟨D + 1 + k.val, by omega⟩ = if q k then 1 else 0)
    (hta : ∀ k : Fin D, x t ⟨1 + k.val, by omega⟩ = if a k then 1 else 0) :
    attnScore ((mkRetrievalHead D Vw extra τ).toNonUniform n) x r t =
      (∑ k : Fin D, ((if q k then τ else 0) * (if a k then 1 else 0) +
        (if q k then 0 else τ) * (if a k then 0 else 1))) - τ * (D : ℝ) := by
  let d := 2 * D + 1 + Vw + extra
  rw [attnScore_eq, AttentionHead.toNonUniform_Q, AttentionHead.toNonUniform_K]
  have hQ : ∀ i : Fin d, ((mkRetrievalHead D Vw extra τ).Q.mulVec (x r)) i =
      if h1 : i.val < D then
        if q ⟨i.val, h1⟩ then τ else 0
      else if h2 : i.val < 2 * D then
        if q ⟨i.val - D, by omega⟩ then 0 else τ
      else if i.val = 2 * D then -τ * (D : ℝ) else 0 := by
    intro i
    change ∑ j : Fin (1 * d), (mkRetrievalHead D Vw extra τ).Q i j * x r j = _
    dsimp only [mkRetrievalHead]
    by_cases h1 : i.val < D
    · simp only [h1, ↓reduceIte, ↓reduceDIte]
      rw [sum_fin_indicator (D + 1 + i.val) (by omega) τ (x r), hrq ⟨i.val, h1⟩]
      cases q ⟨i.val, h1⟩ <;> simp
    · by_cases h2 : i.val < 2 * D
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [sum_fin_indicator 0 (by omega) τ (x r),
            sum_fin_indicator (D + 1 + (i.val - D)) (by omega) τ (x r),
            hr0, hrq ⟨i.val - D, by omega⟩]
        cases q ⟨i.val - D, by omega⟩ <;> simp
      · by_cases h3 : i.val = 2 * D
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
          simp only [h3, ↓reduceIte]
          rw [sum_fin_indicator 0 (by omega) (-τ * (D : ℝ)) (x r), hr0, mul_one]
        · simp [h1, h2, h3]
  have hK : ∀ i : Fin d, ((mkRetrievalHead D Vw extra τ).K.mulVec (x t)) i =
      if h1 : i.val < D then
        if a ⟨i.val, h1⟩ then 1 else 0
      else if h2 : i.val < 2 * D then
        if a ⟨i.val - D, by omega⟩ then 0 else 1
      else if i.val = 2 * D then 1 else 0 := by
    intro i
    change ∑ j : Fin (1 * d), (mkRetrievalHead D Vw extra τ).K i j * x t j = _
    dsimp only [mkRetrievalHead]
    by_cases h1 : i.val < D
    · simp only [h1, ↓reduceIte, ↓reduceDIte]
      rw [sum_fin_indicator (1 + i.val) (by omega) 1 (x t), hta ⟨i.val, h1⟩, one_mul]
    · by_cases h2 : i.val < 2 * D
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [sum_fin_indicator 0 (by omega) 1 (x t),
            sum_fin_indicator (1 + (i.val - D)) (by omega) 1 (x t),
            ht0, hta ⟨i.val - D, by omega⟩]
        cases a ⟨i.val - D, by omega⟩ <;> simp
      · by_cases h3 : i.val = 2 * D
        · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
          simp only [h3, ↓reduceIte]
          rw [sum_fin_indicator 0 (by omega) 1 (x t), ht0, mul_one]
        · simp [h1, h2, h3]
  change ∑ i : Fin d,
      ((mkRetrievalHead D Vw extra τ).Q.mulVec (x r)) i *
        ((mkRetrievalHead D Vw extra τ).K.mulVec (x t)) i = _
  simp_rw [hQ, hK]
  -- Split `Fin d` into `< D`, `[D, 2*D)`, `= 2*D`, and `> 2*D`
  let s1 : Finset (Fin d) := Finset.univ.filter fun i ↦ i.val < D
  let s2 : Finset (Fin d) := Finset.univ.filter fun i ↦ D ≤ i.val ∧ i.val < 2 * D
  let s3 : Finset (Fin d) := {⟨2 * D, by omega⟩}
  have hsub : s1 ∪ s2 ∪ s3 ⊆ Finset.univ := Finset.subset_univ _
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin d)), i ∉ s1 ∪ s2 ∪ s3 →
      (if h1 : i.val < D then if q ⟨i.val, h1⟩ then τ else 0
        else if h2 : i.val < 2 * D then if q ⟨i.val - D, by omega⟩ then 0 else τ
        else if i.val = 2 * D then -τ * (D : ℝ) else 0) *
      (if h1 : i.val < D then if a ⟨i.val, h1⟩ then 1 else 0
        else if h2 : i.val < 2 * D then if a ⟨i.val - D, by omega⟩ then 0 else 1
        else if i.val = 2 * D then 1 else 0) = 0 := by
    intro i _ hnot
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff] at hnot
    have h1 : ¬ i.val < D := by omega
    have h2 : ¬ i.val < 2 * D := by omega
    have h3 : i.val ≠ 2 * D := by omega
    simp [h1, h2, h3]
  rw [← Finset.sum_subset hsub hzero]
  have hd12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hd123 : Disjoint (s1 ∪ s2) s3 := by
    rw [Finset.disjoint_left]; intro i h12 h3
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff] at h12 h3; omega
  rw [Finset.sum_union hd123, Finset.sum_union hd12]
  have hsum1 : ∑ i ∈ s1,
      (if h1 : i.val < D then if q ⟨i.val, h1⟩ then τ else 0
        else if h2 : i.val < 2 * D then if q ⟨i.val - D, by omega⟩ then 0 else τ
        else if i.val = 2 * D then -τ * (D : ℝ) else 0) *
      (if h1 : i.val < D then if a ⟨i.val, h1⟩ then 1 else 0
        else if h2 : i.val < 2 * D then if a ⟨i.val - D, by omega⟩ then 0 else 1
        else if i.val = 2 * D then 1 else 0) =
      ∑ k : Fin D, (if q k then τ else 0) * (if a k then 1 else 0) := by
    refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
      (fun i hi ↦ ?_)
    have h1 : i.val < D := (Finset.mem_filter.mp hi).2
    simp only [h1, ↓reduceDIte]
  have hsum2 : ∑ i ∈ s2,
      (if h1 : i.val < D then if q ⟨i.val, h1⟩ then τ else 0
        else if h2 : i.val < 2 * D then if q ⟨i.val - D, by omega⟩ then 0 else τ
        else if i.val = 2 * D then -τ * (D : ℝ) else 0) *
      (if h1 : i.val < D then if a ⟨i.val, h1⟩ then 1 else 0
        else if h2 : i.val < 2 * D then if a ⟨i.val - D, by omega⟩ then 0 else 1
        else if i.val = 2 * D then 1 else 0) =
      ∑ k : Fin D, (if q k then 0 else τ) * (if a k then 0 else 1) := by
    refine Finset.sum_bij
      (fun i hi ↦ ⟨i.val - D, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega))
      (fun k _ ↦ ⟨⟨D + k.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun i hi ↦ ?_)
    have h12 := (Finset.mem_filter.mp hi).2
    have h1 : ¬ i.val < D := by omega
    have h2 : i.val < 2 * D := h12.2
    simp only [h1, h2, ↓reduceDIte]
  have hsum3 : ∑ i ∈ s3,
      (if h1 : i.val < D then if q ⟨i.val, h1⟩ then τ else 0
        else if h2 : i.val < 2 * D then if q ⟨i.val - D, by omega⟩ then 0 else τ
        else if i.val = 2 * D then -τ * (D : ℝ) else 0) *
      (if h1 : i.val < D then if a ⟨i.val, h1⟩ then 1 else 0
        else if h2 : i.val < 2 * D then if a ⟨i.val - D, by omega⟩ then 0 else 1
        else if i.val = 2 * D then 1 else 0) = -τ * (D : ℝ) := by
    have h1 : ¬ 2 * D < D := by omega
    simp [s3, h1]
  rw [hsum1, hsum2, hsum3, ← Finset.sum_add_distrib]
  ring

/-! ## Prompt-Layout Addressing & Parameter Bounds for `SeqCompParams` -/

/-- The prompt position of player `i`'s `u`-th token in `(pad, z_L, ..., z_1, z_0, w)`. -/
def tokenPos {L n : ℕ} (P : SeqCompParams L) (hn : P.promptLen ≤ n)
    (i : Fin (L + 2)) (u : Fin (P.tokenCount i)) : Fin n :=
  ⟨blockStart P n i + u.val, by have := blockStart_add_tokenCount_le_n P hn i; omega⟩

/-- The underlying index of `tokenPos P hn i u`. -/
theorem tokenPos_val {L n : ℕ} (P : SeqCompParams L) (hn : P.promptLen ≤ n)
    (i : Fin (L + 2)) (u : Fin (P.tokenCount i)) :
    (tokenPos P hn i u).val = blockStart P n i + u.val := by rfl

theorem tokenPos_mem_playerPositions {L n : ℕ} (P : SeqCompParams L) (hn : P.promptLen ≤ n)
    (i : Fin (L + 2)) (u : Fin (P.tokenCount i)) :
    tokenPos P hn i u ∈ playerPositions P n i := by
  rw [mem_playerPositions_iff]
  unfold tokenPos
  split_ifs <;> dsimp only <;> omega

theorem buildPrompt_tokenPos {L n H d : ℕ} {P : SeqCompParams L} (hn : P.promptLen ≤ n)
    (E : SeqCompEncoding P n H d) (x : P.FullInput)
    (i : Fin (L + 2)) (u : Fin (P.tokenCount i)) :
    E.buildPrompt x (tokenPos P hn i u) = E.emb i (x i) u := by
  rw [buildPrompt_eq_of_mem_playerPositions E x (tokenPos_mem_playerPositions P hn i u)]
  have hge := blockStart_ge_pad P n i
  have hnot : ¬ (tokenPos P hn i u).val < n - P.promptLen := by
    dsimp only [tokenPos]; omega
  have hsub : (tokenPos P hn i u).val - blockStart P n i = u.val := by
    dsimp only [tokenPos]; omega
  simp only [hnot, ↓reduceDIte, hsub, u.isLt]

theorem tokenPos_injective {L n : ℕ} (P : SeqCompParams L) (hn : P.promptLen ≤ n)
    {i₁ i₂ : Fin (L + 2)} {u₁ : Fin (P.tokenCount i₁)} {u₂ : Fin (P.tokenCount i₂)}
    (heq : tokenPos P hn i₁ u₁ = tokenPos P hn i₂ u₂) :
    i₁ = i₂ ∧ u₁.val = u₂.val := by
  have hi : i₁ = i₂ := by
    by_contra hne
    have hdisj := playerPositions_disjoint P n hne
    exact Finset.disjoint_left.mp hdisj
      (tokenPos_mem_playerPositions P hn i₁ u₁)
      (heq ▸ tokenPos_mem_playerPositions P hn i₂ u₂)
  subst hi
  have hv := congrArg Fin.val heq
  dsimp only [tokenPos] at hv
  exact ⟨rfl, by omega⟩

theorem tokenPos_zero_eq_last {L n : ℕ} (P : SeqCompParams L) (hn : P.promptLen ≤ n)
    (hn0 : 0 < n) :
    tokenPos P hn ⟨0, Nat.zero_lt_succ _⟩ ⟨0, by simp [SeqCompParams.tokenCount]⟩ =
      ⟨n - 1, by omega⟩ := by
  ext
  dsimp only [tokenPos]
  have h := blockStart_zero_add_tokenCount P hn
  have htc : P.tokenCount ⟨0, Nat.zero_lt_succ _⟩ = 1 := rfl
  omega

theorem tokenPos_lt_last {L n : ℕ} (P : SeqCompParams L) (hn : P.promptLen ≤ n)
    (hn0 : 0 < n) {i : Fin (L + 2)} (hi : 0 < i.val) (u : Fin (P.tokenCount i)) :
    tokenPos P hn i u < ⟨n - 1, by omega⟩ := by
  rw [← tokenPos_zero_eq_last P hn hn0]
  exact playerPositions_lt_of_lt P n (Fin.lt_def.mpr hi)
    (tokenPos_mem_playerPositions P hn ⟨0, Nat.zero_lt_succ _⟩ ⟨0, P.tokenCount_pos _⟩)
    (tokenPos_mem_playerPositions P hn i u)

theorem eq_pad_or_tokenPos {L n : ℕ} (P : SeqCompParams L) (hn : P.promptLen ≤ n) (t : Fin n) :
    t.val < n - P.promptLen ∨
      ∃ (i : Fin (L + 2)) (u : Fin (P.tokenCount i)), t = tokenPos P hn i u := by
  by_cases hpad : t.val < n - P.promptLen
  · exact Or.inl hpad
  · right
    obtain ⟨i, hi⟩ := exists_mem_playerPositions P hn t
    rw [mem_playerPositions_iff] at hi
    have hge : blockStart P n i ≤ t.val := by
      by_cases htop : i.val = L + 1
      · have htop_eq : i = ⟨L + 1, by omega⟩ := Fin.ext htop
        rw [htop_eq, blockStart_last]; omega
      · simp only [htop, ↓reduceIte] at hi; exact hi.1
    have hlt : t.val < blockStart P n i + P.tokenCount i := by
      split_ifs at hi with htop
      · exact hi
      · exact hi.2
    refine ⟨i, ⟨t.val - blockStart P n i, by omega⟩, ?_⟩
    ext; dsimp only [tokenPos]; omega

/-- `L + 2 ≤ P.promptLen` for every `P : SeqCompParams L`. -/
theorem add_two_le_promptLen {L : ℕ} (P : SeqCompParams L) : L + 2 ≤ P.promptLen := by
  rw [SeqCompParams.promptLen_eq]
  have hsum : L ≤ ∑ k : Fin L, P.N k.val := by
    calc L = ∑ _k : Fin L, 1 := by simp
      _ ≤ ∑ k : Fin L, P.N k.val := Finset.sum_le_sum fun k _ ↦ P.N_pos k.val
  omega

/-- Every layer size `P.N k` (`k < L`) is strictly smaller than `P.promptLen`. -/
theorem N_lt_promptLen {L : ℕ} (P : SeqCompParams L) {k : ℕ} (hk : k < L) :
    P.N k < P.promptLen := by
  rw [SeqCompParams.promptLen_eq]
  have hle : P.N k ≤ ∑ j : Fin L, P.N j.val :=
    Finset.single_le_sum (f := fun j : Fin L ↦ P.N j.val) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ ⟨k, hk⟩)
  omega

/-- The query domain size `|P.Query| = ∏_{r < L-1} nStep r` is strictly smaller than `P.promptLen`
(for `L ≥ 1`), so the entire query `w` can be encoded in `Nat.clog 2 (n + 1)` bits. -/
theorem card_query_lt_promptLen {L : ℕ} (hL : 1 ≤ L) (P : SeqCompParams L) :
    Fintype.card P.Query < P.promptLen := by
  have hprod_le : ∀ k : ℕ, k ≤ L - 1 →
      (∏ r ∈ Finset.univ.filter (fun r : Fin (L - 1) ↦ r.val < k), P.nStep r) ≤ P.N k := by
    intro k hk
    induction k with
    | zero =>
      have hemp : Finset.univ.filter (fun r : Fin (L - 1) ↦ r.val < 0) = ∅ := by
        ext r; simp
      rw [hemp, Finset.prod_empty]
      exact P.N_pos 0
    | succ k ih =>
      have hsplit : Finset.univ.filter (fun r : Fin (L - 1) ↦ r.val < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun r : Fin (L - 1) ↦ r.val < k)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨k, by omega⟩ : Fin (L - 1)) ∉
          Finset.univ.filter (fun r : Fin (L - 1) ↦ r.val < k) := by simp
      rw [hsplit, Finset.prod_insert hnot, SeqCompParams.N_succ P (by omega), mul_comm]
      exact Nat.mul_le_mul_right _ (ih (by omega))
  have hq : Fintype.card P.Query ≤ P.N (L - 1) := by
    rw [P.card_query_eq]
    have huniv : (Finset.univ : Finset (Fin (L - 1))) =
        Finset.univ.filter (fun r : Fin (L - 1) ↦ r.val < L - 1) := by
      ext r; simp
    rw [huniv]
    exact hprod_le (L - 1) le_rfl
  exact lt_of_le_of_lt hq (N_lt_promptLen P (by omega))

/-! ## Helper: Constructing Embedding Vectors for Appendix A -/

/-- Standard embedding vector layout with bias `1` at `0`, `D = 2 * B` key bits at `1 .. D`,
`D` query bits at `D + 1 .. 2 * D`, and `extra` payload coordinates starting at `2 * D + 1`. -/
def mkTokenVec (B extra : ℕ) (keyTag keyIdx qTag qIdx : ℕ)
    (payload : Fin extra → ℝ) : Fin (1 * (2 * (2 * B) + 1 + extra)) → ℝ :=
  fun j ↦
    if h0 : j.val = 0 then 1
    else if h1 : j.val < 1 + 2 * B then
      if pairBits B keyTag keyIdx ⟨j.val - 1, by omega⟩ then 1 else 0
    else if h2 : j.val < 1 + 4 * B then
      if pairBits B qTag qIdx ⟨j.val - (1 + 2 * B), by omega⟩ then 1 else 0
    else
      payload ⟨j.val - (1 + 4 * B), by omega⟩

/-- Coordinate `0` of `mkTokenVec` is the bias `1`. -/
theorem mkTokenVec_zero (B extra keyTag keyIdx qTag qIdx : ℕ)
    (payload : Fin extra → ℝ) :
    mkTokenVec B extra keyTag keyIdx qTag qIdx payload ⟨0, by omega⟩ = 1 := by
  simp [mkTokenVec]

/-- Key bit coordinate `1 + k` of `mkTokenVec`. -/
theorem mkTokenVec_key (B extra keyTag keyIdx qTag qIdx : ℕ)
    (payload : Fin extra → ℝ) (k : Fin (2 * B)) :
    mkTokenVec B extra keyTag keyIdx qTag qIdx payload ⟨1 + k.val, by omega⟩ =
      if pairBits B keyTag keyIdx k then 1 else 0 := by
  have h2 : 1 + k.val < 1 + 2 * B := by omega
  simp [mkTokenVec, h2]

/-- Query bit coordinate `2 * B + 1 + k` of `mkTokenVec`. -/
theorem mkTokenVec_qry (B extra keyTag keyIdx qTag qIdx : ℕ)
    (payload : Fin extra → ℝ) (k : Fin (2 * B)) :
    mkTokenVec B extra keyTag keyIdx qTag qIdx payload ⟨2 * B + 1 + k.val, by omega⟩ =
      if pairBits B qTag qIdx k then 1 else 0 := by
  have h1 : 2 * B + 1 + k.val ≠ 0 := by omega
  have h2 : ¬ 2 * B + 1 + k.val < 1 + 2 * B := by omega
  have h3 : 2 * B + 1 + k.val < 1 + 4 * B := by omega
  simp only [mkTokenVec, h1, h2, h3, ↓reduceDIte]
  have hsub : 2 * B + 1 + k.val - (1 + 2 * B) = k.val := by omega
  simp [hsub]

/-- Payload coordinate `4 * B + 1 + c` of `mkTokenVec`. -/
theorem mkTokenVec_payload (B extra keyTag keyIdx qTag qIdx : ℕ)
    (payload : Fin extra → ℝ) (c : Fin extra) :
    mkTokenVec B extra keyTag keyIdx qTag qIdx payload ⟨2 * (2 * B) + 1 + c.val, by omega⟩ =
      payload c := by
  have h1 : 2 * (2 * B) + 1 + c.val ≠ 0 := by omega
  have h2 : ¬ 2 * (2 * B) + 1 + c.val < 1 + 2 * B := by omega
  have h3 : ¬ 2 * (2 * B) + 1 + c.val < 1 + 4 * B := by omega
  simp only [mkTokenVec, h1, h2, h3, ↓reduceDIte]
  congr 1; ext; dsimp only; omega

/-- Helper to update only the query bits and payload of an existing embedding vector `prev`,
preserving bias `0` and key bits `1 .. 2*B` identically. -/
def updateQueryPayload (B extra : ℕ) (prev : Fin (1 * (2 * (2 * B) + 1 + extra)) → ℝ)
    (qTag qIdx : ℕ) (payload : Fin extra → ℝ) : Fin (1 * (2 * (2 * B) + 1 + extra)) → ℝ :=
  fun j ↦
    if h1 : j.val < 1 + 2 * B then prev j
    else if h2 : j.val < 1 + 4 * B then
      if pairBits B qTag qIdx ⟨j.val - (1 + 2 * B), by omega⟩ then 1 else 0
    else
      payload ⟨j.val - (1 + 4 * B), by omega⟩

/-- Low coordinates `< 1 + 2 * B` are preserved by `updateQueryPayload`. -/
theorem updateQueryPayload_low (B extra : ℕ)
    (prev : Fin (1 * (2 * (2 * B) + 1 + extra)) → ℝ)
    (qTag qIdx : ℕ) (payload : Fin extra → ℝ) {j : Fin (1 * (2 * (2 * B) + 1 + extra))}
    (hj : j.val < 1 + 2 * B) :
    updateQueryPayload B extra prev qTag qIdx payload j = prev j := by
  simp [updateQueryPayload, hj]

/-- Query bit coordinate `2 * B + 1 + k` of `updateQueryPayload`. -/
theorem updateQueryPayload_qry (B extra : ℕ)
    (prev : Fin (1 * (2 * (2 * B) + 1 + extra)) → ℝ)
    (qTag qIdx : ℕ) (payload : Fin extra → ℝ) (k : Fin (2 * B)) :
    updateQueryPayload B extra prev qTag qIdx payload ⟨2 * B + 1 + k.val, by omega⟩ =
      if pairBits B qTag qIdx k then 1 else 0 := by
  have h1 : ¬ 2 * B + 1 + k.val < 1 + 2 * B := by omega
  have h2 : 2 * B + 1 + k.val < 1 + 4 * B := by omega
  simp only [updateQueryPayload, h1, h2, ↓reduceDIte]
  have hsub : 2 * B + 1 + k.val - (1 + 2 * B) = k.val := by omega
  simp [hsub]

/-- Payload coordinate `4 * B + 1 + c` of `updateQueryPayload`. -/
theorem updateQueryPayload_payload (B extra : ℕ)
    (prev : Fin (1 * (2 * (2 * B) + 1 + extra)) → ℝ)
    (qTag qIdx : ℕ) (payload : Fin extra → ℝ) (c : Fin extra) :
    updateQueryPayload B extra prev qTag qIdx payload ⟨2 * (2 * B) + 1 + c.val, by omega⟩ =
      payload c := by
  have h1 : ¬ 2 * (2 * B) + 1 + c.val < 1 + 2 * B := by omega
  have h2 : ¬ 2 * (2 * B) + 1 + c.val < 1 + 4 * B := by omega
  simp only [updateQueryPayload, h1, h2, ↓reduceDIte]
  congr 1; ext; dsimp only; omega

/-- The canonical `(tag, idx, val)` triple of a prompt token at position `t` in the decoder,
encoder, and CoT layouts: padding and player `0` map to `(0, 0, 0)`, player `1` maps to
`(1, 0, z_0)`, and player `k + 2` token `u` maps to `(k + 2, u, z_{k+1}(u))`. -/
noncomputable def promptKeyVal {L n : ℕ} (P : SeqCompParams L) (hn : P.promptLen ≤ n)
    (x : P.FullInput) (t : Fin n) : ℕ × ℕ × ℕ :=
  if hpad : t.val < n - P.promptLen then
    (0, 0, 0)
  else
    have hex : ∃ (i : Fin (L + 2)) (u : Fin (P.tokenCount i)), t = tokenPos P hn i u :=
      (eq_pad_or_tokenPos P hn t).resolve_left hpad
    let u := hex.choose_spec.choose
    match hi : hex.choose.val with
    | 0 => (0, 0, 0)
    | 1 => (1, 0, (P.getZ0 x).val)
    | k + 2 =>
      let hk : k < L := by have := hex.choose.isLt; omega
      let uk : Fin (P.N k) := Fin.cast (P.tokenCount_of_val_add_two hi) u
      (k + 2, u.val, (P.getFn x k hk uk).val)

/-- On padding positions `t < n - P.promptLen`, `promptKeyVal` returns `(0, 0, 0)`. -/
theorem promptKeyVal_of_pad {L n : ℕ} (P : SeqCompParams L) (hn : P.promptLen ≤ n)
    (x : P.FullInput) {t : Fin n} (hpad : t.val < n - P.promptLen) :
    promptKeyVal P hn x t = (0, 0, 0) := by
  simp [promptKeyVal, hpad]

/-- On a prompt token `tokenPos P hn i u`, `promptKeyVal` recovers the canonical triple for
`(i, u)`. -/
theorem promptKeyVal_tokenPos {L n : ℕ} (P : SeqCompParams L) (hn : P.promptLen ≤ n)
    (x : P.FullInput) (i : Fin (L + 2)) (u : Fin (P.tokenCount i)) :
    promptKeyVal P hn x (tokenPos P hn i u) =
      match hi : i.val with
      | 0 => (0, 0, 0)
      | 1 => (1, 0, (P.getZ0 x).val)
      | k + 2 =>
        let hk : k < L := by have := i.isLt; omega
        (k + 2, u.val,
          (P.getFn x k hk (Fin.cast (P.tokenCount_of_val_add_two hi) u)).val) := by
  have hnot : ¬ (tokenPos P hn i u).val < n - P.promptLen := by
    have := blockStart_ge_pad P n i
    dsimp only [tokenPos]; omega
  unfold promptKeyVal
  simp only [hnot, ↓reduceDIte]
  have hspec :=
    ((eq_pad_or_tokenPos P hn (tokenPos P hn i u)).resolve_left hnot).choose_spec.choose_spec
  obtain ⟨hi_eq, hu_eq⟩ := tokenPos_injective P hn hspec
  have hgen : ∀ (i' : Fin (L + 2)) (u' : Fin (P.tokenCount i')), i = i' → u.val = u'.val →
      (match hi : i'.val with
      | 0 => (0, 0, 0)
      | 1 => (1, 0, (P.getZ0 x).val)
      | k + 2 =>
        let hk : k < L := by have := i'.isLt; omega
        (k + 2, u'.val,
          (P.getFn x k hk (Fin.cast (P.tokenCount_of_val_add_two hi) u')).val)) =
      (match hi : i.val with
      | 0 => (0, 0, 0)
      | 1 => (1, 0, (P.getZ0 x).val)
      | k + 2 =>
        let hk : k < L := by have := i.isLt; omega
        (k + 2, u.val,
          (P.getFn x k hk (Fin.cast (P.tokenCount_of_val_add_two hi) u)).val)) := by
    rintro i' u' rfl hu
    obtain rfl : u = u' := Fin.ext hu
    rfl
  exact hgen _ _ hi_eq hu_eq


end Papers.arxiv_2412_02975
end
