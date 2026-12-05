module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hagelstein, Blanca Radillo-Murguia,
   Alex Stokolos, "Remarks on the construction of $K_\sigma$ sets associated to trees not
   satisfying a separation condition", arXiv:2409.12280, https://arxiv.org/abs/2409.12280.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2409_12280.Parallelograms
public import Papers.arxiv_2409_12280.UnseparatedTree

/-!
# Overlap Count Bound, Large-Measure $K_\sigma$ Theorem, and Model Direction Set

This module formalizes under standard Lean axioms the quantitative dyadic analysis of the
unseparated pruned lacunary tree $\mathscr{P}$, the exact parallelogram overlap count bound
$\gamma \le 2^{h(\mathscr{P})} \cdot 8 \sum_{i=1}^N 2^{-k_i}$, the main existence theorem for
pruned trees of lacunary order $N$ whose associated $K_\sigma$ sets satisfy
$|K_\sigma \cap ([1, 2] \times \mathbb{R})| \ge 1 - \varepsilon$ for every sticky map $\sigma$,
the intended-domain benchmark witness on $k = (5, 5)$, and the non-separated infinite-order model
direction set $\Omega \subset [0, 1]$ from Hagelstein, Radillo-Murguia, and Stokolos
(`arXiv:2409.12280`).

## Main declarations

* `Papers.arxiv_2409_12280.dyadicValue_stringA`,
  `Papers.arxiv_2409_12280.dyadicValue_stringB`,
  `Papers.arxiv_2409_12280.dyadicValue_unseparatedLeaf_bounds_of_false`,
  `Papers.arxiv_2409_12280.dyadicValue_unseparatedLeaf_bounds_of_true`,
  `Papers.arxiv_2409_12280.abs_dyadicValue_sigma_sub_lt_of_takeHeight_eq`,
  `Papers.arxiv_2409_12280.abs_dyadicValue_sigma_sub_lt_two_mul`:
  exact dyadic evaluations of the unseparated block strings $a_i = 011\cdots 1$ and
  $b_i = 100\cdots 0$, leaf block-interval bounds, and sticky-map slope-closeness estimates.
* `Papers.arxiv_2409_12280.overlapCount_unseparatedTree_le_nat`,
  `Papers.arxiv_2409_12280.overlapCount_unseparatedTree_le`:
  exact combinatorial and real-valued bounds on the number $\gamma$ of positively overlapping
  parallelograms on $\mathscr{P}$ for any sticky map $\sigma : \mathscr{B}^{h(\mathscr{P})} \to
  \mathscr{P}$ when $k_i > 2$.
* `Papers.arxiv_2409_12280.volume_real_kakeyaSet_unseparatedTree_ge`,
  `Papers.arxiv_2409_12280.volume_real_kakeyaSet_unseparatedTree_gt`,
  `Papers.arxiv_2409_12280.exists_pruned_lacunary_kakeya_measure_ge`,
  `Papers.arxiv_2409_12280.exists_pruned_lacunary_kakeya_subtype_measure_ge`,
  `Papers.arxiv_2409_12280.exists_pruned_lacunary_kakeya_volume_ge`,
  `Papers.arxiv_2409_12280.exists_pruned_lacunary_kakeya_open_strip_measure_ge`,
  `Papers.arxiv_2409_12280.unseparatedTree_five_five_benchmark`:
  strip Lebesgue measure lower bounds for $K_\sigma$, the main theorem in total, subtype,
  `ENNReal`, and open-strip formulations, and the joint intended-domain benchmark witness for
  $N = 2$, $k = (5, 5)$, $\varepsilon = 3 / 4$.
* `Papers.arxiv_2409_12280.modelDirectionSet`,
  `Papers.arxiv_2409_12280.infinite_modelDirectionSet`,
  `Papers.arxiv_2409_12280.modelInfiniteTree_subset_of_realizes_modelDirectionSet`,
  `Papers.arxiv_2409_12280.not_isLacunaryOrder_of_realizes_modelDirectionSet`,
  `Papers.arxiv_2409_12280.directionalMaximalOp_modelDirectionSet_const`,
  `Papers.arxiv_2409_12280.summable_inv_two_pow_add_three`:
  the model direction set $\Omega \subset [0, 1]$, its infinitude, non-finite lacunary order of
  every subtree realizing $\Omega$, action of $M_\Omega$ on constants, and summable parameter
  witness.

## Source correspondence

* Abstract (`p51f.tex`, line 175), Section 2 (`p51f.tex`, lines 239–242), Section 3 (`p51f.tex`,
  lines 250–269), and Section 4 (`p51f.tex`, lines 275–279) in `arXiv:2409.12280`.

## Formalization Notes

* `unseparatedTree_five_five_benchmark` verifies on $N = 2$, $k = (5, 5)$, and
  $\varepsilon = 3 / 4$ (satisfying $k_i > 2$ and $8 \sum_{i=1}^2 2^{-k_i} = 1 / 2 < \varepsilon <
  1$) that $\mathscr{P}$ satisfies every standing assumption and conclusion of the main theorem
  under `IsPruned` while refuting the literal unqualified definition `IsPrunedUnqualified` from
  Section 2 (`p51f.tex`, line 218).
-/

@[expose] public section

namespace Papers.arxiv_2409_12280

/-! ### 1. Block-String Dyadic Values and Slope Closeness on `unseparatedTree` -/

private lemma dyadicNatBits_replicate_zero (m : ℕ) :
    dyadicNatBits (List.replicate m 0) = 0 := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

private lemma dyadicNatBits_replicate_one (m : ℕ) :
    dyadicNatBits (List.replicate m 1) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, dyadicNatBits_cons, Fin.val_one, List.length_replicate,
      one_mul, Nat.pow_succ]
    omega

/-- Integer dyadic value of `stringA k` (`011...1`): `dyadicNat ⟨stringA k⟩ + 1 = 2 ^ (k - 1)` for
`0 < k`. -/
theorem dyadicNat_stringA {k : ℕ} (hk : 0 < k) :
    dyadicNat ⟨stringA k⟩ + 1 = 2 ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ m =>
    rw [stringA_succ, dyadicNat_mk, dyadicNatBits_cons]
    simpa using dyadicNatBits_replicate_one m

/-- Integer dyadic value of `stringB k` (`100...0`): `dyadicNat ⟨stringB k⟩ = 2 ^ (k - 1)` for
`0 < k`. -/
theorem dyadicNat_stringB {k : ℕ} (hk : 0 < k) :
    dyadicNat ⟨stringB k⟩ = 2 ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ m =>
    rw [stringB_succ, dyadicNat_mk, dyadicNatBits_cons, dyadicNatBits_replicate_zero]
    simp

/-- Dyadic value of the unseparated block string $a_k = 011\cdots 1$ for $k > 0$:
`dyadicValue ⟨stringA k⟩ = 2⁻¹ - (2 ^ k)⁻¹`. -/
theorem dyadicValue_stringA {k : ℕ} (hk : 0 < k) :
    dyadicValue ⟨stringA k⟩ = (2 : ℝ)⁻¹ - ((2 : ℝ) ^ k)⁻¹ := by
  cases k with
  | zero => omega
  | succ m =>
    have hnat : (dyadicNat ⟨stringA (m + 1)⟩ : ℝ) = (2 : ℝ) ^ m - 1 := by
      have h := dyadicNat_stringA (Nat.succ_pos m)
      have hcast : (dyadicNat ⟨stringA (m + 1)⟩ : ℝ) + 1 = (2 : ℝ) ^ m := by exact_mod_cast h
      linarith
    rw [dyadicValue_eq_dyadicNat_div, hnat, height_mk, length_stringA, pow_succ]
    have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hpow]

/-- Dyadic value of the unseparated block string $b_k = 100\cdots 0$ for $k > 0$:
`dyadicValue ⟨stringB k⟩ = 2⁻¹`. -/
theorem dyadicValue_stringB {k : ℕ} (hk : 0 < k) :
    dyadicValue ⟨stringB k⟩ = (2 : ℝ)⁻¹ := by
  cases k with
  | zero => omega
  | succ m =>
    have hnat : dyadicNat ⟨stringB (m + 1)⟩ = 2 ^ m := dyadicNat_stringB (Nat.succ_pos m)
    rw [dyadicValue_eq_dyadicNat_div, hnat, height_mk, length_stringB, pow_succ]
    push_cast
    have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hpow]

/-- Dyadic value of `blockString k b` for `0 < k`. -/
theorem dyadicValue_blockString {k : ℕ} (hk : 0 < k) (b : Bool) :
    dyadicValue ⟨blockString k b⟩ =
      if b then (2 : ℝ)⁻¹ else (2 : ℝ)⁻¹ - ((2 : ℝ) ^ k)⁻¹ := by
  cases b
  · simp [dyadicValue_stringA hk]
  · simp [dyadicValue_stringB hk]

/-- Benchmark evaluation `dyadicValue ⟨stringA 5⟩ = 15 / 32`. -/
theorem dyadicValue_stringA_five : dyadicValue ⟨stringA 5⟩ = 15 / 32 := by
  rw [dyadicValue_stringA (by decide)]; norm_num

/-- Benchmark evaluation `dyadicValue ⟨stringB 5⟩ = 1 / 2`. -/
theorem dyadicValue_stringB_five : dyadicValue ⟨stringB 5⟩ = 1 / 2 := by
  rw [dyadicValue_stringB (by decide)]; norm_num

private lemma unseparatedLeaf_eq_append_block {N : ℕ} (k : Fin N → ℕ) (c : Fin N → Bool)
    (i : Fin N) :
    ∃ rest : List (Fin 2),
      unseparatedLeaf k c =
        appendBits (takeHeight (partialHeightSum k i.val) (unseparatedLeaf k c))
          (blockString (k i) (c i) ++ rest) := by
  have hi1 : i.val + 1 ≤ N := i.isLt
  obtain ⟨rest, hrest⟩ :=
    takeHeight_bits_isPrefix (partialHeightSum k (i.val + 1)) (unseparatedLeaf k c)
  refine ⟨rest, BinaryVertex.ext ?_⟩
  rw [appendBits_bits, ← List.append_assoc, ← hrest]
  congr 1
  have htake1 := takeHeight_partialHeightSum_unseparatedLeaf k c hi1
  have htake0 := takeHeight_partialHeightSum_unseparatedLeaf k c i.isLt.le
  have hbits1 : (takeHeight (partialHeightSum k (i.val + 1)) (unseparatedLeaf k c)).bits =
      unseparatedLeafBits (fun j : Fin (i.val + 1) ↦ k ⟨j.val, j.isLt.trans_le hi1⟩)
        (fun j : Fin (i.val + 1) ↦ c ⟨j.val, j.isLt.trans_le hi1⟩) := by
    rw [htake1, unseparatedLeaf_bits]
  have hbits0 : (takeHeight (partialHeightSum k i.val) (unseparatedLeaf k c)).bits =
      unseparatedLeafBits (fun j : Fin i.val ↦ k ⟨j.val, j.isLt.trans i.isLt⟩)
        (fun j : Fin i.val ↦ c ⟨j.val, j.isLt.trans i.isLt⟩) := by
    rw [htake0, unseparatedLeaf_bits]
  have hfin_eq : (⟨(Fin.last i.val).val, (Fin.last i.val).isLt.trans_le hi1⟩ : Fin N) = i :=
    Fin.ext rfl
  rw [hbits1, hbits0, unseparatedLeafBits_succ]
  simp only [Fin.val_castSucc, hfin_eq]

private lemma dyadicValue_unseparatedLeaf_block_decomp {N : ℕ} (k : Fin N → ℕ)
    (c : Fin N → Bool) (i : Fin N) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      dyadicValue (unseparatedLeaf k c) =
        dyadicValue (takeHeight (partialHeightSum k i.val) (unseparatedLeaf k c)) +
          ((2 : ℝ) ^ partialHeightSum k i.val)⁻¹ *
            (dyadicValue ⟨blockString (k i) (c i)⟩ + ((2 : ℝ) ^ k i)⁻¹ * r) := by
  obtain ⟨rest, hleaf⟩ := unseparatedLeaf_eq_append_block k c i
  let p := takeHeight (partialHeightSum k i.val) (unseparatedLeaf k c)
  have hp_h : height p = partialHeightSum k i.val :=
    height_takeHeight_of_le (by rw [height_unseparatedLeaf]; exact partialHeightSum_le_sum k i.val)
  have hblk : (⟨blockString (k i) (c i) ++ rest⟩ : BinaryVertex) =
      appendBits ⟨blockString (k i) (c i)⟩ rest := by
    ext1; simp
  refine ⟨dyadicValue ⟨rest⟩, dyadicValue_nonneg ⟨rest⟩, dyadicValue_lt_one ⟨rest⟩, ?_⟩
  conv_lhs => rw [hleaf]
  rw [dyadicValue_appendBits, hp_h, hblk, dyadicValue_appendBits, height_mk, length_blockString]

/-- Leaf block-interval bounds when `c i = false`: `dyadicValue (unseparatedLeaf k c)` lies in
`[dyadicValue p + 2 ^ (-S_i) * (2⁻¹ - (2 ^ k_i)⁻¹), dyadicValue p + 2 ^ (-S_i) * 2⁻¹)`. -/
theorem dyadicValue_unseparatedLeaf_bounds_of_false {N : ℕ} {k : Fin N → ℕ}
    (c : Fin N → Bool) (i : Fin N) (hki : 0 < k i) (hci : c i = false) :
    let p := takeHeight (partialHeightSum k i.val) (unseparatedLeaf k c)
    dyadicValue p +
        ((2 : ℝ) ^ partialHeightSum k i.val)⁻¹ * ((2 : ℝ)⁻¹ - ((2 : ℝ) ^ k i)⁻¹) ≤
      dyadicValue (unseparatedLeaf k c) ∧
    dyadicValue (unseparatedLeaf k c) <
      dyadicValue p + ((2 : ℝ) ^ partialHeightSum k i.val)⁻¹ * (2 : ℝ)⁻¹ := by
  dsimp only
  obtain ⟨r, hr0, hr1, hdecomp⟩ := dyadicValue_unseparatedLeaf_block_decomp k c i
  rw [hdecomp, hci, blockString_false, dyadicValue_stringA hki]
  have hS_pos : (0 : ℝ) < ((2 : ℝ) ^ partialHeightSum k i.val)⁻¹ := by positivity
  have hk_pos : (0 : ℝ) < ((2 : ℝ) ^ k i)⁻¹ := by positivity
  refine ⟨?_, ?_⟩
  · have := mul_nonneg hS_pos.le (mul_nonneg hk_pos.le hr0); linarith
  · have hlt := mul_lt_mul_of_pos_left hr1 hk_pos
    have := mul_lt_mul_of_pos_left
      (by linarith : (2 : ℝ)⁻¹ - ((2 : ℝ) ^ k i)⁻¹ + ((2 : ℝ) ^ k i)⁻¹ * r < (2 : ℝ)⁻¹) hS_pos
    linarith

/-- Leaf block-interval bounds when `c i = true`: `dyadicValue (unseparatedLeaf k c)` lies in
`[dyadicValue p + 2 ^ (-S_i) * 2⁻¹, dyadicValue p + 2 ^ (-S_i) * (2⁻¹ + (2 ^ k_i)⁻¹))`. -/
theorem dyadicValue_unseparatedLeaf_bounds_of_true {N : ℕ} {k : Fin N → ℕ}
    (c : Fin N → Bool) (i : Fin N) (hki : 0 < k i) (hci : c i = true) :
    let p := takeHeight (partialHeightSum k i.val) (unseparatedLeaf k c)
    dyadicValue p + ((2 : ℝ) ^ partialHeightSum k i.val)⁻¹ * (2 : ℝ)⁻¹ ≤
      dyadicValue (unseparatedLeaf k c) ∧
    dyadicValue (unseparatedLeaf k c) <
      dyadicValue p +
        ((2 : ℝ) ^ partialHeightSum k i.val)⁻¹ * ((2 : ℝ)⁻¹ + ((2 : ℝ) ^ k i)⁻¹) := by
  dsimp only
  obtain ⟨r, hr0, hr1, hdecomp⟩ := dyadicValue_unseparatedLeaf_block_decomp k c i
  rw [hdecomp, hci, blockString_true, dyadicValue_stringB hki]
  have hS_pos : (0 : ℝ) < ((2 : ℝ) ^ partialHeightSum k i.val)⁻¹ := by positivity
  have hk_pos : (0 : ℝ) < ((2 : ℝ) ^ k i)⁻¹ := by positivity
  refine ⟨?_, ?_⟩
  · have := mul_nonneg hS_pos.le (mul_nonneg hk_pos.le hr0); linarith
  · have hlt := mul_lt_mul_of_pos_left hr1 hk_pos
    have := mul_lt_mul_of_pos_left
      (by linarith :
        (2 : ℝ)⁻¹ + ((2 : ℝ) ^ k i)⁻¹ * r < (2 : ℝ)⁻¹ + ((2 : ℝ) ^ k i)⁻¹) hS_pos
    linarith

/-- Combined block-interval enclosure: for either choice `c i : Bool`, `dyadicValue` of
`unseparatedLeaf k c` lies in `[dyadicValue p + 2 ^ (-S_i) * (2⁻¹ - 2 ^ (-k_i)),
dyadicValue p + 2 ^ (-S_i) * (2⁻¹ + 2 ^ (-k_i)))`. -/
theorem dyadicValue_unseparatedLeaf_mem_block_interval {N : ℕ} {k : Fin N → ℕ}
    (c : Fin N → Bool) (i : Fin N) (hki : 0 < k i) :
    let p := takeHeight (partialHeightSum k i.val) (unseparatedLeaf k c)
    dyadicValue p +
        ((2 : ℝ) ^ partialHeightSum k i.val)⁻¹ * ((2 : ℝ)⁻¹ - ((2 : ℝ) ^ k i)⁻¹) ≤
      dyadicValue (unseparatedLeaf k c) ∧
    dyadicValue (unseparatedLeaf k c) <
      dyadicValue p +
        ((2 : ℝ) ^ partialHeightSum k i.val)⁻¹ * ((2 : ℝ)⁻¹ + ((2 : ℝ) ^ k i)⁻¹) := by
  dsimp only
  have hprod_pos : (0 : ℝ) < ((2 : ℝ) ^ partialHeightSum k i.val)⁻¹ * ((2 : ℝ) ^ k i)⁻¹ := by
    positivity
  cases hci : c i
  · obtain ⟨hlo, hhi⟩ := dyadicValue_unseparatedLeaf_bounds_of_false c i hki hci
    exact ⟨hlo, by linarith⟩
  · obtain ⟨hlo, hhi⟩ := dyadicValue_unseparatedLeaf_bounds_of_true c i hki hci
    exact ⟨by linarith, hhi⟩

/-- Two leaves of `unseparatedTree k` sharing the same prefix of height `partialHeightSum k i.val`
have dyadic values within `2 ^ (-partialHeightSum k i.val) * (2 * 2 ^ (-k i))`. -/
theorem abs_dyadicValue_unseparatedLeaf_sub_lt {N : ℕ} {k : Fin N → ℕ}
    (c₁ c₂ : Fin N → Bool) (i : Fin N) (hki : 0 < k i)
    (htake : takeHeight (partialHeightSum k i.val) (unseparatedLeaf k c₁) =
      takeHeight (partialHeightSum k i.val) (unseparatedLeaf k c₂)) :
    |dyadicValue (unseparatedLeaf k c₁) - dyadicValue (unseparatedLeaf k c₂)| <
      ((2 : ℝ) ^ partialHeightSum k i.val)⁻¹ * (2 * ((2 : ℝ) ^ k i)⁻¹) := by
  obtain ⟨hlo₁, hhi₁⟩ := dyadicValue_unseparatedLeaf_mem_block_interval c₁ i hki
  obtain ⟨hlo₂, hhi₂⟩ := dyadicValue_unseparatedLeaf_mem_block_interval c₂ i hki
  rw [← htake] at hlo₂ hhi₂; rw [abs_lt]; constructor <;> linarith

private lemma sigma_eq_unseparatedLeaf_canonicalChoice {N : ℕ} {k : Fin N → ℕ}
    (hk : ∀ i : Fin N, 0 < k i) {σ : BinaryVertex → BinaryVertex}
    (hσ : IsStickyMapInto (∑ i : Fin N, k i) (unseparatedTree k) σ) {x : BinaryVertex}
    (hx : x ∈ binaryTreeLevel (∑ i : Fin N, k i)) :
    σ x = unseparatedLeaf k (canonicalChoice k (σ x)) := by
  have hx_h : height x = ∑ i : Fin N, k i := mem_binaryTreeLevel_iff.mp hx
  have hσx_mem : σ x ∈ unseparatedTree k := hσ.2 x (mem_binaryTreeTrunc_iff.mpr hx_h.le)
  have hσx_h : height (σ x) = ∑ i : Fin N, k i := (hσ.1.height_eq hx_h.le).trans hx_h
  obtain ⟨c, hc⟩ := mem_unseparatedTree_of_height_eq hσx_mem hσx_h
  rw [hc, canonicalChoice_unseparatedLeaf hk c]

/-- Slope-closeness estimate on `unseparatedTree k`: if `u, v` at full height $\sum_{i=1}^N k_i$
share the same prefix of height $\sum_{j < l} k_j$ ($l < N$), then for any sticky map $\sigma$ into
$\mathscr{P}$, the slopes `dyadicValue (σ u)` and `dyadicValue (σ v)` differ by strictly less than
$2^{-(k_1 + \cdots + k_l)} \cdot 2 \cdot 2^{-k_{l+1}}$. -/
theorem abs_dyadicValue_sigma_sub_lt_of_takeHeight_eq {N : ℕ} {k : Fin N → ℕ}
    (hk : ∀ i : Fin N, 0 < k i) {σ : BinaryVertex → BinaryVertex}
    (hσ : IsStickyMapInto (∑ i : Fin N, k i) (unseparatedTree k) σ)
    {l : ℕ} (hl : l < N) {u v : BinaryVertex}
    (hu : u ∈ binaryTreeLevel (∑ i : Fin N, k i))
    (hv : v ∈ binaryTreeLevel (∑ i : Fin N, k i))
    (htake : takeHeight (partialHeightSum k l) u = takeHeight (partialHeightSum k l) v) :
    |dyadicValue (σ u) - dyadicValue (σ v)| <
      ((2 : ℝ) ^ partialHeightSum k l)⁻¹ * (2 * ((2 : ℝ) ^ k ⟨l, hl⟩)⁻¹) := by
  have hu_h : height u = ∑ i : Fin N, k i := mem_binaryTreeLevel_iff.mp hu
  have hv_h : height v = ∑ i : Fin N, k i := mem_binaryTreeLevel_iff.mp hv
  have hphs_le : partialHeightSum k l ≤ ∑ i : Fin N, k i := partialHeightSum_le_sum k l
  have hσ_take : takeHeight (partialHeightSum k l) (σ u) =
      takeHeight (partialHeightSum k l) (σ v) := by
    rw [← takeHeight_sigma_eq hσ.1 hu_h.le (hu_h.symm ▸ hphs_le), htake,
      takeHeight_sigma_eq hσ.1 hv_h.le (hv_h.symm ▸ hphs_le)]
  rw [sigma_eq_unseparatedLeaf_canonicalChoice hk hσ hu,
    sigma_eq_unseparatedLeaf_canonicalChoice hk hσ hv] at hσ_take ⊢
  exact abs_dyadicValue_unseparatedLeaf_sub_lt _ _ ⟨l, hl⟩ (hk ⟨l, hl⟩) hσ_take

/-- Global slope-closeness estimate on `unseparatedTree k`: when $N \ge 1$, every pair of full
height vertices $u, v$ has slopes `dyadicValue (σ u)` and `dyadicValue (σ v)` within
$2 \cdot 2^{-k_1}$. -/
theorem abs_dyadicValue_sigma_sub_lt_two_mul {N : ℕ} (hN : 1 ≤ N) {k : Fin N → ℕ}
    (hk : ∀ i : Fin N, 0 < k i) {σ : BinaryVertex → BinaryVertex}
    (hσ : IsStickyMapInto (∑ i : Fin N, k i) (unseparatedTree k) σ) {u v : BinaryVertex}
    (hu : u ∈ binaryTreeLevel (∑ i : Fin N, k i))
    (hv : v ∈ binaryTreeLevel (∑ i : Fin N, k i)) :
    |dyadicValue (σ u) - dyadicValue (σ v)| < 2 * ((2 : ℝ) ^ k ⟨0, by omega⟩)⁻¹ := by
  simpa using abs_dyadicValue_sigma_sub_lt_of_takeHeight_eq hk hσ (l := 0) (by omega) hu hv
    (by simp)

/-! ### 2. Exact Overlap Count Bound on `unseparatedTree` -/

private lemma card_fallingTransitions_le (L : ℕ) (f : ℕ → Bool) :
    ((Finset.range (2 * L - 1)).filter (fun a ↦ f a = true ∧ f (a + 1) = false)).card ≤ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    cases L with
    | zero =>
      simpa using
        Finset.card_filter_le (Finset.range 1) (fun a ↦ f a = true ∧ f (a + 1) = false)
    | succ m =>
      let P : ℕ → Prop := fun a ↦ f a = true ∧ f (a + 1) = false
      let n := 2 * (m + 1) - 1
      have hn_eq : 2 * (m + 2) - 1 = n + 2 := by dsimp [n]; omega
      have hpair : (({n, n + 1} : Finset ℕ).filter P).card ≤ 1 := by
        by_cases hPn : f n = true ∧ f (n + 1) = false
        · refine (Finset.card_le_card fun x hx ↦ ?_).trans (by simp : ({n} : Finset ℕ).card ≤ 1)
          simp only [P, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with ⟨rfl | rfl, hxP⟩
          · rfl
          · rw [hPn.2] at hxP; exact absurd hxP.1 (by decide)
        · refine (Finset.card_le_card fun x hx ↦ ?_).trans (by simp : ({n + 1} : Finset ℕ).card ≤ 1)
          simp only [P, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with ⟨rfl | rfl, hxP⟩ <;> [exact False.elim (hPn hxP); rfl]
      have hunion : Finset.range (n + 2) = Finset.range n ∪ ({n, n + 1} : Finset ℕ) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]; omega
      rw [hn_eq, hunion, Finset.filter_union]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih hpair)

private lemma canonicalChoice_eq_of_div_eq {N : ℕ} {k : Fin N → ℕ}
    (hk : ∀ j : Fin N, 0 < k j) {σ : BinaryVertex → BinaryVertex}
    (hσ : IsStickyMapInto (∑ j : Fin N, k j) (unseparatedTree k) σ) (i : Fin N)
    {u u' : BinaryVertex}
    (hu : u ∈ binaryTreeLevel (∑ j : Fin N, k j))
    (hu' : u' ∈ binaryTreeLevel (∑ j : Fin N, k j))
    (hdiv : dyadicNat u / 2 ^ ((∑ j : Fin N, k j) - (partialHeightSum k i.val + 1)) =
      dyadicNat u' / 2 ^ ((∑ j : Fin N, k j) - (partialHeightSum k i.val + 1))) :
    canonicalChoice k (σ u) i = canonicalChoice k (σ u') i := by
  let M := ∑ j : Fin N, k j
  let s := partialHeightSum k i.val + 1
  have hs_le : s ≤ M := partialHeightSum_lt_sum k i (hk i)
  have hu_h : height u = M := mem_binaryTreeLevel_iff.mp hu
  have hu'_h : height u' = M := mem_binaryTreeLevel_iff.mp hu'
  have htake_u_div : dyadicNat (takeHeight s u) = dyadicNat u / 2 ^ (M - s) := by
    simpa [hu_h] using dyadicNat_takeHeight_eq_div (k := s) (v := u) (hu_h.symm ▸ hs_le)
  have htake_u'_div : dyadicNat (takeHeight s u') = dyadicNat u' / 2 ^ (M - s) := by
    simpa [hu'_h] using dyadicNat_takeHeight_eq_div (k := s) (v := u') (hu'_h.symm ▸ hs_le)
  have htu_mem : takeHeight s u ∈ binaryTreeLevel s :=
    mem_binaryTreeLevel_iff.mpr (height_takeHeight_of_le (hu_h.symm ▸ hs_le))
  have htu'_mem : takeHeight s u' ∈ binaryTreeLevel s :=
    mem_binaryTreeLevel_iff.mpr (height_takeHeight_of_le (hu'_h.symm ▸ hs_le))
  have htake_eq : takeHeight s u = takeHeight s u' :=
    (dyadicNat_eq_iff_of_mem_level htu_mem htu'_mem).mp
      (htake_u_div.trans (hdiv.trans htake_u'_div.symm))
  have hσ_take : takeHeight s (σ u) = takeHeight s (σ u') := by
    rw [← takeHeight_sigma_eq hσ.1 hu_h.le (hu_h.symm ▸ hs_le), htake_eq,
      takeHeight_sigma_eq hσ.1 hu'_h.le (hu'_h.symm ▸ hs_le)]
  rw [sigma_eq_unseparatedLeaf_canonicalChoice hk hσ hu,
    sigma_eq_unseparatedLeaf_canonicalChoice hk hσ hu'] at hσ_take
  exact choice_eq_of_takeHeight_succ_eq hk hσ_take i le_rfl

private noncomputable def blockQuotientChoice {N : ℕ} (k : Fin N → ℕ)
    (σ : BinaryVertex → BinaryVertex) (i : Fin N) (q : ℕ) : Bool :=
  let M := ∑ j : Fin N, k j
  let s := partialHeightSum k i.val + 1
  let B := 2 ^ (M - s)
  if hq : q * B < 2 ^ M then
    canonicalChoice k (σ ((dyadicNatEquiv M).symm ⟨q * B, hq⟩).1) i
  else
    false

private lemma canonicalChoice_eq_blockQuotientChoice {N : ℕ} {k : Fin N → ℕ}
    (hk : ∀ j : Fin N, 0 < k j) {σ : BinaryVertex → BinaryVertex}
    (hσ : IsStickyMapInto (∑ j : Fin N, k j) (unseparatedTree k) σ) (i : Fin N)
    {u : BinaryVertex} (hu : u ∈ binaryTreeLevel (∑ j : Fin N, k j)) :
    canonicalChoice k (σ u) i =
      blockQuotientChoice k σ i
        (dyadicNat u / 2 ^ ((∑ j : Fin N, k j) - (partialHeightSum k i.val + 1))) := by
  let M := ∑ j : Fin N, k j
  let s := partialHeightSum k i.val + 1
  let B := 2 ^ (M - s)
  let q := dyadicNat u / B
  have hu_h : height u = M := mem_binaryTreeLevel_iff.mp hu
  have hu_lt : dyadicNat u < 2 ^ M := hu_h ▸ dyadicNat_lt_two_pow u
  have hqB_le : q * B ≤ dyadicNat u := Nat.div_mul_le_self (dyadicNat u) B
  have hqB_lt : q * B < 2 ^ M := hqB_le.trans_lt hu_lt
  change canonicalChoice k (σ u) i = blockQuotientChoice k σ i q
  dsimp [blockQuotientChoice]
  split_ifs with hq'
  · let w := (dyadicNatEquiv M).symm ⟨q * B, hq'⟩
    have hw_nat : dyadicNat w.1 = q * B := by
      rw [← dyadicNatEquiv_val M w, (dyadicNatEquiv M).apply_symm_apply]
    have hdiv_w : dyadicNat w.1 / B = q := by
      rw [hw_nat, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    exact canonicalChoice_eq_of_div_eq hk hσ i hu w.2 hdiv_w.symm
  · exact absurd hqB_lt hq'

private lemma overlapRadius_le_blockStep {N : ℕ} {k : Fin N → ℕ} (i : Fin N) (hki : 2 < k i) :
    4 * 2 ^ ((∑ j : Fin N, k j) - partialHeightSum k (i.val + 1)) ≤
      2 ^ ((∑ j : Fin N, k j) - (partialHeightSum k i.val + 1)) := by
  have hSn_eq := partialHeightSum_succ_fin k i
  have hSn_le := partialHeightSum_le_sum k (i.val + 1)
  have hexp : (∑ j : Fin N, k j) - (partialHeightSum k i.val + 1) =
      (k i - 1) + ((∑ j : Fin N, k j) - partialHeightSum k (i.val + 1)) := by omega
  have hpow4 : 4 ≤ 2 ^ (k i - 1) := by
    change 2 ^ 2 ≤ 2 ^ (k i - 1); exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [hexp, Nat.pow_add]
  exact Nat.mul_le_mul_right _ hpow4

private lemma exists_fallingTransition_window_of_overlap {N : ℕ} {k : Fin N → ℕ}
    (hk : ∀ j : Fin N, 2 < k j) {σ : BinaryVertex → BinaryVertex}
    (hσ : IsStickyMapInto (∑ j : Fin N, k j) (unseparatedTree k) σ)
    {u v : BinaryVertex}
    (hu : u ∈ binaryTreeLevel (∑ j : Fin N, k j))
    (hv : v ∈ binaryTreeLevel (∑ j : Fin N, k j))
    (huv : dyadicNat u < dyadicNat v)
    (hpos : 0 < MeasureTheory.volume
      (parallelogram (∑ j : Fin N, k j) σ u ∩ parallelogram (∑ j : Fin N, k j) σ v)) :
    ∃ i : Fin N,
      let M := ∑ j : Fin N, k j
      let S := partialHeightSum k i.val
      let B := 2 ^ (M - (S + 1))
      let K := 4 * 2 ^ (M - partialHeightSum k (i.val + 1))
      ∃ a ∈ (Finset.range (2 * 2 ^ S - 1)).filter
          (fun q ↦ blockQuotientChoice k σ i q = true ∧
            blockQuotientChoice k σ i (q + 1) = false),
        dyadicNat u ∈ Finset.Ico ((a + 1) * B - K) ((a + 1) * B + K) ∧
        dyadicNat v ∈ Finset.Ico ((a + 1) * B - K) ((a + 1) * B + K) := by
  classical
  let M := ∑ j : Fin N, k j
  have hk_pos : ∀ j : Fin N, 0 < k j := fun j ↦ by have := hk j; omega
  have hne_uv : u ≠ v := fun h ↦ huv.ne (congrArg dyadicNat h)
  let c_u := canonicalChoice k (σ u)
  let c_v := canonicalChoice k (σ v)
  have hσu : σ u = unseparatedLeaf k c_u :=
    sigma_eq_unseparatedLeaf_canonicalChoice hk_pos hσ hu
  have hσv : σ v = unseparatedLeaf k c_v :=
    sigma_eq_unseparatedLeaf_canonicalChoice hk_pos hσ hv
  have hc_ne : c_u ≠ c_v := by
    intro hce
    have hslope : dyadicValue (σ u) = dyadicValue (σ v) := by rw [hσu, hσv, hce]
    exact hpos.ne' (volume_parallelogram_inter_eq_zero_of_dyadicValue_eq hu hv hne_uv hslope)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc_ne
  let D : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ c_u j ≠ c_v j)
  have hD_ne : D.Nonempty := ⟨j₀, by simp [D, hj₀]⟩
  let i : Fin N := D.min' hD_ne
  have hi_diff : c_u i ≠ c_v i := (Finset.mem_filter.mp (Finset.min'_mem D hD_ne)).2
  have hi_min : ∀ j : Fin N, j.val < i.val → c_u j = c_v j := fun j hj ↦ by
    by_contra hne_j
    exact absurd (Finset.min'_le D j (by simp [D, hne_j])) (not_le_of_gt hj)
  let S := partialHeightSum k i.val
  let S_next := partialHeightSum k (i.val + 1)
  have hS_next_eq : S_next = S + k i := partialHeightSum_succ_fin k i
  have hS_next_le : S_next ≤ M := partialHeightSum_le_sum k (i.val + 1)
  have hki_gt2 : 2 < k i := hk i
  let B := 2 ^ (M - (S + 1))
  let K := 4 * 2 ^ (M - S_next)
  have hB_pos : 0 < B := Nat.two_pow_pos _
  have hK_le_B : K ≤ B := overlapRadius_le_blockStep i hki_gt2
  have htake_p : takeHeight (partialHeightSum k i.val) (unseparatedLeaf k c_u) =
      takeHeight (partialHeightSum k i.val) (unseparatedLeaf k c_v) :=
    takeHeight_partialHeightSum_eq_of_choice_eq k i.isLt.le hi_min
  have hcross := dyadicNat_sub_lt_of_volume_inter_pos hu hv huv hpos
  have hgap_nonneg : 0 ≤ (dyadicNat v : ℝ) - (dyadicNat u : ℝ) - 1 := by
    have hle : (dyadicNat u : ℝ) + 1 ≤ (dyadicNat v : ℝ) :=
      by exact_mod_cast Nat.succ_le_of_lt huv
    linarith
  have h2M_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ M := by positivity
  have hslope_pos : 0 < dyadicValue (unseparatedLeaf k c_u) -
      dyadicValue (unseparatedLeaf k c_v) := by
    rw [← hσu, ← hσv]
    by_contra hle; push Not at hle
    have hprod_nonpos := mul_nonpos_of_nonneg_of_nonpos h2M_pos.le hle
    linarith
  have hcu_true_cv_false : c_u i = true ∧ c_v i = false := by
    cases hcu : c_u i <;> cases hcv : c_v i
    · exact absurd (hcu.trans hcv.symm) hi_diff
    · obtain ⟨_, hu_hi⟩ := dyadicValue_unseparatedLeaf_bounds_of_false c_u i (hk_pos i) hcu
      obtain ⟨hv_lo, _⟩ := dyadicValue_unseparatedLeaf_bounds_of_true c_v i (hk_pos i) hcv
      rw [← htake_p] at hv_lo
      linarith
    · exact ⟨rfl, rfl⟩
    · exact absurd (hcu.trans hcv.symm) hi_diff
  obtain ⟨hcu_i, hcv_i⟩ := hcu_true_cv_false
  have hslope_lt : dyadicValue (σ u) - dyadicValue (σ v) <
      ((2 : ℝ) ^ S)⁻¹ * (2 * ((2 : ℝ) ^ k i)⁻¹) := by
    rw [hσu, hσv]
    obtain ⟨_, hu_hi⟩ := dyadicValue_unseparatedLeaf_bounds_of_true c_u i (hk_pos i) hcu_i
    obtain ⟨hv_lo, _⟩ := dyadicValue_unseparatedLeaf_bounds_of_false c_v i (hk_pos i) hcv_i
    rw [← htake_p] at hv_lo
    dsimp only [S]
    linarith
  have hK_real : 2 * (2 : ℝ) ^ M * (((2 : ℝ) ^ S)⁻¹ * (2 * ((2 : ℝ) ^ k i)⁻¹)) = (K : ℝ) := by
    have hM_split : M = (M - S_next) + S_next := by omega
    have hSn_pow : (2 : ℝ) ^ S_next = (2 : ℝ) ^ S * (2 : ℝ) ^ k i := by
      rw [hS_next_eq, pow_add]
    have hSn_ne : (2 : ℝ) ^ S_next ≠ 0 := by positivity
    dsimp [K]; push_cast
    conv_lhs => rw [hM_split, pow_add]
    calc
      2 * ((2 : ℝ) ^ (M - S_next) * (2 : ℝ) ^ S_next) *
          (((2 : ℝ) ^ S)⁻¹ * (2 * ((2 : ℝ) ^ k i)⁻¹)) =
        4 * (2 : ℝ) ^ (M - S_next) *
          ((2 : ℝ) ^ S_next * ((2 : ℝ) ^ S * (2 : ℝ) ^ k i)⁻¹) := by rw [mul_inv]; ring
      _ = 4 * (2 : ℝ) ^ (M - S_next) := by rw [← hSn_pow, mul_inv_cancel₀ hSn_ne, mul_one]
  have hdiff_lt_K : (dyadicNat v : ℝ) - (dyadicNat u : ℝ) - 1 < (K : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hslope_lt h2M_pos
    rw [hK_real] at hmul; linarith
  have hv_le_uK : dyadicNat v ≤ dyadicNat u + K := by
    have hlt_real : (dyadicNat v : ℝ) < ((dyadicNat u + 1 + K : ℕ) : ℝ) := by
      push_cast; linarith
    have hlt_nat : dyadicNat v < dyadicNat u + 1 + K := Nat.cast_lt.mp hlt_real
    omega
  let a := dyadicNat u / B
  let b := dyadicNat v / B
  have hfa : blockQuotientChoice k σ i a = true :=
    (canonicalChoice_eq_blockQuotientChoice hk_pos hσ i hu).symm.trans hcu_i
  have hfb : blockQuotientChoice k σ i b = false :=
    (canonicalChoice_eq_blockQuotientChoice hk_pos hσ i hv).symm.trans hcv_i
  have ha_le_b : a ≤ b := Nat.div_le_div_right huv.le
  have ha_ne_b : a ≠ b := fun h ↦ by rw [h, hfb] at hfa; exact absurd hfa (by decide)
  have hu_lt_a1B : dyadicNat u < (a + 1) * B :=
    (Nat.div_lt_iff_lt_mul hB_pos).mp (Nat.lt_succ_self a)
  have ha2B : (a + 2) * B = (a + 1) * B + B := by ring
  have hb_lt_a2 : b < a + 2 :=
    (Nat.div_lt_iff_lt_mul hB_pos).mpr (by omega : dyadicNat v < (a + 2) * B)
  have hb_eq : b = a + 1 := by omega
  have hv_ge_a1B : (a + 1) * B ≤ dyadicNat v := by
    rw [← hb_eq, Nat.mul_comm]; exact Nat.mul_div_le (dyadicNat v) B
  have hv_h : height v = M := mem_binaryTreeLevel_iff.mp hv
  have hv_lt_2M : dyadicNat v < 2 ^ M := hv_h ▸ dyadicNat_lt_two_pow v
  have h2M_eq : 2 ^ M = (2 * 2 ^ S) * B := by
    have hexp : M = (S + 1) + (M - (S + 1)) := by omega
    conv_lhs => rw [hexp, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ S) 2]
  have hb_lt_2S : b < 2 * 2 ^ S :=
    (Nat.div_lt_iff_lt_mul hB_pos).mpr (h2M_eq ▸ hv_lt_2M)
  have ha_lt_range : a < 2 * 2 ^ S - 1 := by omega
  refine ⟨i, a, ?_, ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨ha_lt_range, hfa, hb_eq ▸ hfb⟩
  · change dyadicNat u ∈ Finset.Ico ((a + 1) * B - K) ((a + 1) * B + K)
    rw [Finset.mem_Ico]; omega
  · change dyadicNat v ∈ Finset.Ico ((a + 1) * B - K) ((a + 1) * B + K)
    rw [Finset.mem_Ico]; omega

/-- Exact combinatorial overlap count bound on `unseparatedTree k`: when $k_i > 2$ for all $i$,
$\gamma \le \sum_{i=1}^N 8 \cdot 2^{M - k_i}$ where $M = \sum_{j=1}^N k_j$. -/
theorem overlapCount_unseparatedTree_le_nat {N : ℕ} {k : Fin N → ℕ}
    (hk : ∀ i : Fin N, 2 < k i) {σ : BinaryVertex → BinaryVertex}
    (hσ : IsStickyMapInto (∑ i : Fin N, k i) (unseparatedTree k) σ) :
    overlapCount (∑ i : Fin N, k i) σ ≤ ∑ i : Fin N, 8 * 2 ^ ((∑ j : Fin N, k j) - k i) := by
  classical
  let M := ∑ j : Fin N, k j
  let S : Fin N → ℕ := fun i ↦ partialHeightSum k i.val
  let B : Fin N → ℕ := fun i ↦ 2 ^ (M - (S i + 1))
  let K : Fin N → ℕ := fun i ↦ 4 * 2 ^ (M - partialHeightSum k (i.val + 1))
  let T : Fin N → Finset ℕ := fun i ↦
    (Finset.range (2 * 2 ^ S i - 1)).filter
      (fun a ↦ blockQuotientChoice k σ i a = true ∧ blockQuotientChoice k σ i (a + 1) = false)
  let W : Fin N → ℕ → Finset ℕ := fun i a ↦
    Finset.Ico ((a + 1) * B i - K i) ((a + 1) * B i + K i)
  let U : Finset ℕ := Finset.univ.biUnion fun i : Fin N ↦ (T i).biUnion (W i)
  let O : Set BinaryVertex := {v ∈ binaryTreeLevel M | ∃ w ∈ binaryTreeLevel M, w ≠ v ∧
    0 < MeasureTheory.volume (parallelogram M σ v ∩ parallelogram M σ w)}
  have hmaps : ∀ x ∈ O, dyadicNat x ∈ (U : Set ℕ) := by
    rintro x ⟨hx, y, hy, hyx, hpos⟩
    have hnat_ne : dyadicNat x ≠ dyadicNat y :=
      fun h ↦ hyx ((dyadicNat_eq_iff_of_mem_level hx hy).mp h).symm
    rcases lt_or_gt_of_ne hnat_ne with hxy | hyx_lt
    · obtain ⟨i, a, ha, hxu, _⟩ :=
        exists_fallingTransition_window_of_overlap hk hσ hx hy hxy hpos
      exact Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨a, ha, hxu⟩⟩)
    · rw [Set.inter_comm] at hpos
      obtain ⟨i, a, ha, _, hxv⟩ :=
        exists_fallingTransition_window_of_overlap hk hσ hy hx hyx_lt hpos
      exact Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨a, ha, hxv⟩⟩)
  have hinj : Set.InjOn dyadicNat O := fun x₁ hx₁ x₂ hx₂ h ↦
    (dyadicNat_eq_iff_of_mem_level hx₁.1 hx₂.1).mp h
  have hO_le_U : overlapCount M σ ≤ U.card := by
    rw [overlapCount_def, ← Set.ncard_coe_finset U]
    exact Set.ncard_le_ncard_of_injOn dyadicNat hmaps hinj U.finite_toSet
  have hW_card : ∀ (i : Fin N) (a : ℕ), (W i a).card = 2 * K i := by
    intro i a
    have hK_le_B : K i ≤ B i := overlapRadius_le_blockStep i (hk i)
    have hK_le_a1B : K i ≤ (a + 1) * B i :=
      (by simpa using hK_le_B : K i ≤ 1 * B i).trans (Nat.mul_le_mul_right _ (by omega))
    dsimp [W]; rw [Nat.card_Ico]; omega
  have hterm_eq : ∀ i : Fin N, 2 ^ S i * (2 * K i) = 8 * 2 ^ (M - k i) := by
    intro i
    have hSn_eq : partialHeightSum k (i.val + 1) = S i + k i := partialHeightSum_succ_fin k i
    have hSn_le : partialHeightSum k (i.val + 1) ≤ M := partialHeightSum_le_sum k (i.val + 1)
    have hexp : S i + (M - partialHeightSum k (i.val + 1)) = M - k i := by omega
    dsimp [K]
    calc
      2 ^ S i * (2 * (4 * 2 ^ (M - partialHeightSum k (i.val + 1)))) =
          8 * (2 ^ S i * 2 ^ (M - partialHeightSum k (i.val + 1))) := by ring
      _ = 8 * 2 ^ (M - k i) := by rw [← Nat.pow_add, hexp]
  calc
    overlapCount M σ ≤ U.card := hO_le_U
    _ ≤ ∑ i : Fin N, ((T i).biUnion (W i)).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin N, ∑ a ∈ T i, (W i a).card :=
        Finset.sum_le_sum fun i _ ↦ Finset.card_biUnion_le
    _ = ∑ i : Fin N, (T i).card * (2 * K i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hW_card i]
    _ ≤ ∑ i : Fin N, 2 ^ S i * (2 * K i) :=
        Finset.sum_le_sum fun i _ ↦
          Nat.mul_le_mul_right _ (card_fallingTransitions_le (2 ^ S i) (blockQuotientChoice k σ i))
    _ = ∑ i : Fin N, 8 * 2 ^ (M - k i) :=
        Finset.sum_congr rfl fun i _ ↦ hterm_eq i

/-- Real-valued overlap count bound on `unseparatedTree k`: when $k_i > 2$ for all $i$,
$\gamma \le 2^{h(\mathscr{P})} \cdot 8 \sum_{i=1}^N 2^{-k_i}$. -/
theorem overlapCount_unseparatedTree_le {N : ℕ} {k : Fin N → ℕ}
    (hk : ∀ i : Fin N, 2 < k i) {σ : BinaryVertex → BinaryVertex}
    (hσ : IsStickyMapInto (treeHeight (unseparatedTree k)) (unseparatedTree k) σ) :
    (overlapCount (treeHeight (unseparatedTree k)) σ : ℝ) ≤
      (2 : ℝ) ^ treeHeight (unseparatedTree k) * (8 * ∑ i : Fin N, ((2 : ℝ) ^ k i)⁻¹) := by
  rw [treeHeight_unseparatedTree k] at hσ ⊢
  let M := ∑ j : Fin N, k j
  have hnat := overlapCount_unseparatedTree_le_nat hk hσ
  have hcast : (overlapCount M σ : ℝ) ≤ ∑ i : Fin N, (8 : ℝ) * (2 : ℝ) ^ (M - k i) := by
    exact_mod_cast hnat
  have hterm : ∀ i : Fin N,
      (8 : ℝ) * (2 : ℝ) ^ (M - k i) = (2 : ℝ) ^ M * (8 * ((2 : ℝ) ^ k i)⁻¹) := by
    intro i
    have hle : k i ≤ M := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hsplit : M = (M - k i) + k i := (Nat.sub_add_cancel hle).symm
    have hpow_ne : (2 : ℝ) ^ k i ≠ 0 := by positivity
    conv_rhs => rw [hsplit, pow_add]
    calc
      (8 : ℝ) * (2 : ℝ) ^ (M - k i) =
          (8 : ℝ) * (2 : ℝ) ^ (M - k i) * ((2 : ℝ) ^ k i * ((2 : ℝ) ^ k i)⁻¹) := by
        rw [mul_inv_cancel₀ hpow_ne, mul_one]
      _ = (2 : ℝ) ^ (M - k i) * (2 : ℝ) ^ k i * (8 * ((2 : ℝ) ^ k i)⁻¹) := by ring
  calc
    (overlapCount M σ : ℝ) ≤ ∑ i : Fin N, (8 : ℝ) * (2 : ℝ) ^ (M - k i) := hcast
    _ = ∑ i : Fin N, (2 : ℝ) ^ M * (8 * ((2 : ℝ) ^ k i)⁻¹) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (2 : ℝ) ^ M * (8 * ∑ i : Fin N, ((2 : ℝ) ^ k i)⁻¹) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- Subtype sticky-map overlap count bound on `unseparatedTree k`. -/
theorem overlapCount_unseparatedTree_extendTruncMap_le {N : ℕ} {k : Fin N → ℕ}
    (hk : ∀ i : Fin N, 2 < k i)
    {σ : binaryTreeTrunc (treeHeight (unseparatedTree k)) → unseparatedTree k}
    (hσ : IsStickySubtypeMap σ) :
    (overlapCount (treeHeight (unseparatedTree k)) (extendTruncMap σ) : ℝ) ≤
      (2 : ℝ) ^ treeHeight (unseparatedTree k) * (8 * ∑ i : Fin N, ((2 : ℝ) ^ k i)⁻¹) :=
  overlapCount_unseparatedTree_le hk ((isStickyMapInto_extendTruncMap_iff σ).mpr hσ)

/-! ### 3. Strip Measure Lower Bounds, Main Theorem, and Intended-Domain Benchmark -/

/-- Quantitative strip measure lower bound for `unseparatedTree k`: when $k_i > 2$ for all $i$,
every sticky map $\sigma : \mathscr{B}^{h(\mathscr{P})} \to \mathscr{P}$ satisfies
$|K_\sigma \cap ([1, 2] \times \mathbb{R})| \ge 1 - 8 \sum_{i=1}^N 2^{-k_i}$. -/
theorem volume_real_kakeyaSet_unseparatedTree_ge {N : ℕ} {k : Fin N → ℕ}
    (hk : ∀ i : Fin N, 2 < k i) {σ : BinaryVertex → BinaryVertex}
    (hσ : IsStickyMapInto (treeHeight (unseparatedTree k)) (unseparatedTree k) σ) :
    1 - 8 * ∑ i : Fin N, ((2 : ℝ) ^ k i)⁻¹ ≤
      MeasureTheory.volume.real
        (kakeyaSet (treeHeight (unseparatedTree k)) σ ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) := by
  let H := treeHeight (unseparatedTree k)
  have hstrip := volume_real_kakeyaSet_inter_strip_ge H σ
  have hov := overlapCount_unseparatedTree_le hk hσ
  have hpow_ne : (2 : ℝ) ^ H ≠ 0 := by positivity
  have hmul : (overlapCount H σ : ℝ) * ((2 : ℝ) ^ H)⁻¹ ≤ 8 * ∑ i : Fin N, ((2 : ℝ) ^ k i)⁻¹ := by
    calc
      (overlapCount H σ : ℝ) * ((2 : ℝ) ^ H)⁻¹ ≤
          ((2 : ℝ) ^ H * (8 * ∑ i : Fin N, ((2 : ℝ) ^ k i)⁻¹)) * ((2 : ℝ) ^ H)⁻¹ :=
        mul_le_mul_of_nonneg_right hov (by positivity)
      _ = ((2 : ℝ) ^ H * ((2 : ℝ) ^ H)⁻¹) * (8 * ∑ i : Fin N, ((2 : ℝ) ^ k i)⁻¹) := by ring
      _ = 8 * ∑ i : Fin N, ((2 : ℝ) ^ k i)⁻¹ := by rw [mul_inv_cancel₀ hpow_ne, one_mul]
  linarith

/-- Strict strip measure lower bound for `unseparatedTree k`: when $k_i > 2$ for all $i$ and
$8 \sum_{i=1}^N 2^{-k_i} < \varepsilon$, every sticky map $\sigma$ into $\mathscr{P}$ satisfies
$|K_\sigma \cap ([1, 2] \times \mathbb{R})| > 1 - \varepsilon$. -/
theorem volume_real_kakeyaSet_unseparatedTree_gt {N : ℕ} {k : Fin N → ℕ}
    (hk : ∀ i : Fin N, 2 < k i) {ε : ℝ}
    (hsum : 8 * ∑ i : Fin N, ((2 : ℝ) ^ k i)⁻¹ < ε)
    {σ : BinaryVertex → BinaryVertex}
    (hσ : IsStickyMapInto (treeHeight (unseparatedTree k)) (unseparatedTree k) σ) :
    1 - ε <
      MeasureTheory.volume.real
        (kakeyaSet (treeHeight (unseparatedTree k)) σ ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) := by
  have hge := volume_real_kakeyaSet_unseparatedTree_ge hk hσ
  linarith

/-- Open-strip quantitative measure lower bound for `unseparatedTree k`. -/
theorem volume_real_kakeyaSet_unseparatedTree_open_strip_ge {N : ℕ} {k : Fin N → ℕ}
    (hk : ∀ i : Fin N, 2 < k i) {σ : BinaryVertex → BinaryVertex}
    (hσ : IsStickyMapInto (treeHeight (unseparatedTree k)) (unseparatedTree k) σ) :
    1 - 8 * ∑ i : Fin N, ((2 : ℝ) ^ k i)⁻¹ ≤
      MeasureTheory.volume.real
        (kakeyaSet (treeHeight (unseparatedTree k)) σ ∩ (Set.Ioo (1 : ℝ) 2 ×ˢ Set.univ)) := by
  rw [volume_real_kakeyaSet_inter_open_strip_eq]
  exact volume_real_kakeyaSet_unseparatedTree_ge hk hσ

/-- Strict open-strip measure lower bound for `unseparatedTree k`. -/
theorem volume_real_kakeyaSet_unseparatedTree_open_strip_gt {N : ℕ} {k : Fin N → ℕ}
    (hk : ∀ i : Fin N, 2 < k i) {ε : ℝ}
    (hsum : 8 * ∑ i : Fin N, ((2 : ℝ) ^ k i)⁻¹ < ε)
    {σ : BinaryVertex → BinaryVertex}
    (hσ : IsStickyMapInto (treeHeight (unseparatedTree k)) (unseparatedTree k) σ) :
    1 - ε <
      MeasureTheory.volume.real
        (kakeyaSet (treeHeight (unseparatedTree k)) σ ∩ (Set.Ioo (1 : ℝ) 2 ×ˢ Set.univ)) := by
  rw [volume_real_kakeyaSet_inter_open_strip_eq]
  exact volume_real_kakeyaSet_unseparatedTree_gt hk hsum hσ

/-- For every $N \in \mathbb{N}$ and $\varepsilon > 0$, there exist block lengths
$k_1, \ldots, k_N > 2$ satisfying $8 \sum_{i=1}^N 2^{-k_i} < \varepsilon$. -/
theorem exists_blockLengths_gt_two_sum_lt (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : Fin N → ℕ, (∀ i : Fin N, 2 < k i) ∧ 8 * ∑ i : Fin N, ((2 : ℝ) ^ k i)⁻¹ < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (8 * (N : ℝ) / ε)
  let m := n + 3
  refine ⟨fun _ ↦ m, fun _ ↦ by dsimp [m]; omega, ?_⟩
  have hm_pow : (n : ℝ) < (2 : ℝ) ^ m := by
    have hnat : n < 2 ^ m := (by dsimp [m]; omega : n < m).trans Nat.lt_two_pow_self
    exact_mod_cast hnat
  have hdiv : 8 * (N : ℝ) / ε < (2 : ℝ) ^ m := hn.trans hm_pow
  have hmul_ε : 8 * (N : ℝ) < (2 : ℝ) ^ m * ε := (div_lt_iff₀ hε).mp hdiv
  have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := by positivity
  have hpow_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hbound := mul_lt_mul_of_pos_right hmul_ε hpow_pos
  have hrhs : (2 : ℝ) ^ m * ε * ((2 : ℝ) ^ m)⁻¹ = ε := by
    rw [mul_right_comm, mul_inv_cancel₀ hpow_ne, one_mul]
  rw [hrhs] at hbound
  simpa [mul_assoc] using hbound

/-- Main existence theorem: for every $N \in \mathbb{N}$ and $\varepsilon > 0$, there exists a
pruned subtree $\mathscr{P} \subset \mathscr{B}$ of finite height and exact lacunary order $N$ such
that for every sticky map $\sigma : \mathscr{B}^{h(\mathscr{P})} \to \mathscr{P}$,
$|K_\sigma \cap ([1, 2] \times \mathbb{R})| \ge 1 - \varepsilon$. -/
theorem exists_pruned_lacunary_kakeya_measure_ge (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Set BinaryVertex,
      IsSubtree P ∧
      HasFiniteHeight P ∧
      IsLacunaryOrder P N ∧
      IsPruned P N ∧
      ∀ σ : BinaryVertex → BinaryVertex,
        IsStickyMapInto (treeHeight P) P σ →
          1 - ε ≤ MeasureTheory.volume.real
            (kakeyaSet (treeHeight P) σ ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) := by
  obtain ⟨k, hk, hsum⟩ := exists_blockLengths_gt_two_sum_lt N hε
  have hk_pos : ∀ i : Fin N, 0 < k i := fun i ↦ by have := hk i; omega
  exact ⟨unseparatedTree k,
    isSubtree_unseparatedTree k,
    hasFiniteHeight_unseparatedTree k,
    isLacunaryOrder_unseparatedTree hk_pos,
    isPruned_unseparatedTree hk_pos,
    fun _ hσ ↦ (volume_real_kakeyaSet_unseparatedTree_gt hk hsum hσ).le⟩

/-- Subtype-domain sticky-map formulation of `exists_pruned_lacunary_kakeya_measure_ge` for maps
$\sigma : \mathscr{B}^{h(\mathscr{P})} \to \mathscr{P}$. -/
theorem exists_pruned_lacunary_kakeya_subtype_measure_ge (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Set BinaryVertex,
      IsSubtree P ∧
      HasFiniteHeight P ∧
      IsLacunaryOrder P N ∧
      IsPruned P N ∧
      ∀ σ : binaryTreeTrunc (treeHeight P) → P,
        IsStickySubtypeMap σ →
          1 - ε ≤ MeasureTheory.volume.real
            (kakeyaSet (treeHeight P) (extendTruncMap σ) ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) := by
  obtain ⟨P, hsub, hfin, hlac, hpr, hvol⟩ := exists_pruned_lacunary_kakeya_measure_ge N hε
  exact ⟨P, hsub, hfin, hlac, hpr,
    fun σ hσ ↦ hvol (extendTruncMap σ) ((isStickyMapInto_extendTruncMap_iff σ).mpr hσ)⟩

/-- `ENNReal` planar Lebesgue measure formulation of `exists_pruned_lacunary_kakeya_measure_ge`. -/
theorem exists_pruned_lacunary_kakeya_volume_ge (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Set BinaryVertex,
      IsSubtree P ∧
      HasFiniteHeight P ∧
      IsLacunaryOrder P N ∧
      IsPruned P N ∧
      ∀ σ : BinaryVertex → BinaryVertex,
        IsStickyMapInto (treeHeight P) P σ →
          ENNReal.ofReal (1 - ε) ≤ MeasureTheory.volume
            (kakeyaSet (treeHeight P) σ ∩ (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ)) := by
  obtain ⟨P, hsub, hfin, hlac, hpr, hvol⟩ := exists_pruned_lacunary_kakeya_measure_ge N hε
  refine ⟨P, hsub, hfin, hlac, hpr, fun σ hσ ↦ ?_⟩
  have hle := ENNReal.ofReal_le_ofReal (hvol σ hσ)
  rwa [MeasureTheory.measureReal_def,
    ENNReal.ofReal_toReal (volume_kakeyaSet_inter_strip_lt_top (treeHeight P) σ).ne] at hle

/-- Open-strip $((1, 2) \times \mathbb{R})$ formulation of
`exists_pruned_lacunary_kakeya_measure_ge`. -/
theorem exists_pruned_lacunary_kakeya_open_strip_measure_ge (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Set BinaryVertex,
      IsSubtree P ∧
      HasFiniteHeight P ∧
      IsLacunaryOrder P N ∧
      IsPruned P N ∧
      ∀ σ : BinaryVertex → BinaryVertex,
        IsStickyMapInto (treeHeight P) P σ →
          1 - ε ≤ MeasureTheory.volume.real
            (kakeyaSet (treeHeight P) σ ∩ (Set.Ioo (1 : ℝ) 2 ×ˢ Set.univ)) := by
  obtain ⟨P, hsub, hfin, hlac, hpr, hvol⟩ := exists_pruned_lacunary_kakeya_measure_ge N hε
  refine ⟨P, hsub, hfin, hlac, hpr, fun σ hσ ↦ ?_⟩
  rw [volume_real_kakeyaSet_inter_open_strip_eq]
  exact hvol σ hσ

/-- Concrete intended-domain non-vacuity and errata benchmark on $N = 2$, $k = (5, 5)$, and
$\varepsilon = 3 / 4$: verifies $k_i > 2$, $8 \sum_{i=1}^2 2^{-k_i} = 1 / 2 < 3 / 4$, subtree and
height properties ($h(\mathscr{P}) = 10$), exact lacunary order $2$, `IsPruned`, failure of the
unqualified predicate `IsPrunedUnqualified`, surjective sticky-map non-vacuity, and the strip
measure bound $|K_\sigma \cap ([1, 2] \times \mathbb{R})| \ge 1 / 2$ for every sticky map
$\sigma$. -/
theorem unseparatedTree_five_five_benchmark :
    ((∀ i : Fin 2, 2 < (![5, 5] : Fin 2 → ℕ) i) ∧
      8 * ∑ i : Fin 2, ((2 : ℝ) ^ (![5, 5] : Fin 2 → ℕ) i)⁻¹ < 3 / 4) ∧
    (IsSubtree (unseparatedTree ![5, 5]) ∧
      HasFiniteHeight (unseparatedTree ![5, 5]) ∧
      treeHeight (unseparatedTree ![5, 5]) = 10 ∧
      IsLacunaryOrder (unseparatedTree ![5, 5]) 2 ∧
      IsPruned (unseparatedTree ![5, 5]) 2) ∧
    ¬ IsPrunedUnqualified (unseparatedTree ![5, 5]) 2 ∧
    (∃ σ : BinaryVertex → BinaryVertex,
      IsStickyMapInto (treeHeight (unseparatedTree ![5, 5])) (unseparatedTree ![5, 5]) σ ∧
      Set.SurjOn σ (binaryTreeTrunc (treeHeight (unseparatedTree ![5, 5])))
        (unseparatedTree ![5, 5])) ∧
    (∀ σ : BinaryVertex → BinaryVertex,
      IsStickyMapInto (treeHeight (unseparatedTree ![5, 5])) (unseparatedTree ![5, 5]) σ →
        1 / 2 ≤ MeasureTheory.volume.real
          (kakeyaSet (treeHeight (unseparatedTree ![5, 5])) σ ∩
            (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ))) := by
  have hk2 : ∀ i : Fin 2, 2 < (![5, 5] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hk1 : ∀ i : Fin 2, 1 < (![5, 5] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hk0 : ∀ i : Fin 2, 0 < (![5, 5] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  have hsum_eq : 8 * ∑ i : Fin 2, ((2 : ℝ) ^ (![5, 5] : Fin 2 → ℕ) i)⁻¹ = 1 / 2 := by
    rw [Fin.sum_univ_two]; norm_num
  have hth : treeHeight (unseparatedTree ![5, 5]) = 10 := by
    rw [treeHeight_unseparatedTree, Fin.sum_univ_two]; rfl
  refine ⟨⟨hk2, by linarith⟩,
    ⟨isSubtree_unseparatedTree ![5, 5],
      hasFiniteHeight_unseparatedTree ![5, 5],
      hth,
      isLacunaryOrder_unseparatedTree hk0,
      isPruned_unseparatedTree hk0⟩,
    not_isPrunedUnqualified_unseparatedTree (by decide) hk1,
    ⟨canonicalStickyMap ![5, 5], ?_, ?_⟩,
    fun σ hσ ↦ ?_⟩
  · rw [treeHeight_unseparatedTree]
    exact isStickyMapInto_canonicalStickyMap ![5, 5]
  · rw [treeHeight_unseparatedTree]
    exact surjOn_canonicalStickyMap ![5, 5]
  · have hge := volume_real_kakeyaSet_unseparatedTree_ge hk2 hσ
    linarith

/-! ### 4. Model Direction Set $\Omega \subset [0, 1]$ of Non-Finite Lacunary Order -/

/-- The model direction set $\Omega \subset [0, 1]$ consisting of all binary expansions of finite
non-empty block concatenations $0 s_1 s_2 \cdots s_N$ ($N \ge 1$, $s_i \in \{a_i, b_i\}$). -/
def modelDirectionSet (k : ℕ → ℕ) : Set ℝ :=
  {x : ℝ | ∃ (N : ℕ) (_ : 1 ≤ N) (choice : Fin N → Bool),
    x = dyadicValue (unseparatedLeaf (fun i : Fin N ↦ k i.val) choice)}

theorem modelDirectionSet_def (k : ℕ → ℕ) :
    modelDirectionSet k =
      {x : ℝ | ∃ (N : ℕ) (_ : 1 ≤ N) (choice : Fin N → Bool),
        x = dyadicValue (unseparatedLeaf (fun i : Fin N ↦ k i.val) choice)} := rfl

@[simp, grind =] theorem mem_modelDirectionSet_iff {k : ℕ → ℕ} {x : ℝ} :
    x ∈ modelDirectionSet k ↔
      ∃ (N : ℕ) (_ : 1 ≤ N) (choice : Fin N → Bool),
        x = dyadicValue (unseparatedLeaf (fun i : Fin N ↦ k i.val) choice) := Iff.rfl

theorem dyadicValue_unseparatedLeaf_mem_modelDirectionSet (k : ℕ → ℕ) {N : ℕ} (hN : 1 ≤ N)
    (choice : Fin N → Bool) :
    dyadicValue (unseparatedLeaf (fun i : Fin N ↦ k i.val) choice) ∈ modelDirectionSet k :=
  ⟨N, hN, choice, rfl⟩

/-- Every slope in `modelDirectionSet k` lies in `[0, 1)`. -/
theorem modelDirectionSet_subset_Ico (k : ℕ → ℕ) : modelDirectionSet k ⊆ Set.Ico 0 1 := by
  rintro x ⟨N, _, choice, rfl⟩
  exact ⟨dyadicValue_nonneg _, dyadicValue_lt_one _⟩

/-- Every slope in `modelDirectionSet k` lies in `[0, 1]`. -/
theorem modelDirectionSet_subset_Icc (k : ℕ → ℕ) : modelDirectionSet k ⊆ Set.Icc 0 1 :=
  (modelDirectionSet_subset_Ico k).trans Set.Ico_subset_Icc_self

/-- `modelDirectionSet k` is nonempty for every sequence `k : ℕ → ℕ`. -/
theorem modelDirectionSet_nonempty (k : ℕ → ℕ) : (modelDirectionSet k).Nonempty :=
  ⟨_, dyadicValue_unseparatedLeaf_mem_modelDirectionSet k le_rfl (fun _ ↦ false)⟩

/-- Whenever $k_n \ge 2$ for all $n$, the model direction set $\Omega$ is infinite. -/
theorem infinite_modelDirectionSet {k : ℕ → ℕ} (hk : ∀ n : ℕ, 2 ≤ k n) :
    (modelDirectionSet k).Infinite := by
  let g : ℕ → ℝ := fun n ↦
    dyadicValue (unseparatedLeaf (fun i : Fin (n + 1) ↦ k i.val) (fun _ ↦ false))
  have hg_strict : StrictMono g := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hbits : (unseparatedLeaf (fun i : Fin (n + 2) ↦ k i.val) (fun _ ↦ false)).bits =
        (unseparatedLeaf (fun j : Fin (n + 1) ↦ k j.val) (fun _ ↦ false)).bits ++
          stringA (k (n + 1)) := by
      rw [unseparatedLeaf_bits, unseparatedLeafBits_succ, unseparatedLeaf_bits, blockString_false]
      rfl
    have hleaf : unseparatedLeaf (fun i : Fin (n + 2) ↦ k i.val) (fun _ ↦ false) =
        appendBits (unseparatedLeaf (fun j : Fin (n + 1) ↦ k j.val) (fun _ ↦ false))
          (stringA (k (n + 1))) :=
      BinaryVertex.ext hbits
    have hk_n1 : 2 ≤ k (n + 1) := hk (n + 1)
    have hpow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ k (n + 1) := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ k (n + 1) := pow_le_pow_right₀ (by norm_num) hk_n1
    have hinv_le : ((2 : ℝ) ^ k (n + 1))⁻¹ ≤ (4 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hpow_ge
    have hval_pos : 0 < dyadicValue ⟨stringA (k (n + 1))⟩ := by
      rw [dyadicValue_stringA (by omega)]
      linarith
    have hprod_pos :
        0 < ((2 : ℝ) ^
            height (unseparatedLeaf (fun j : Fin (n + 1) ↦ k j.val) (fun _ ↦ false)))⁻¹ *
          dyadicValue ⟨stringA (k (n + 1))⟩ :=
      mul_pos (by positivity) hval_pos
    dsimp [g]
    rw [hleaf, dyadicValue_appendBits]
    linarith
  have hrange_sub : Set.range g ⊆ modelDirectionSet k := by
    rintro _ ⟨n, rfl⟩
    exact dyadicValue_unseparatedLeaf_mem_modelDirectionSet k (Nat.succ_pos n) (fun _ ↦ false)
  exact (Set.infinite_range_of_injective hg_strict.injective).mono hrange_sub

private lemma dyadicNat_eq_add_drop_of_dyadicValue_eq {x y : BinaryVertex}
    (hle : height x ≤ height y) (heq : dyadicValue x = dyadicValue y) :
    (dyadicNat x : ℝ) =
      (dyadicNat (takeHeight (height x) y) : ℝ) + dyadicValue ⟨y.bits.drop (height x)⟩ := by
  let m := height x
  have hy_eq : y = appendBits (takeHeight m y) (y.bits.drop m) :=
    BinaryVertex.ext (by rw [appendBits_bits, takeHeight_bits, List.take_append_drop])
  have htm_h : height (takeHeight m y) = m := height_takeHeight_of_le hle
  have hval_y : dyadicValue y =
      (dyadicNat (takeHeight m y) : ℝ) * ((2 : ℝ) ^ m)⁻¹ +
        ((2 : ℝ) ^ m)⁻¹ * dyadicValue ⟨y.bits.drop m⟩ := by
    conv_lhs => rw [hy_eq]
    rw [dyadicValue_appendBits, htm_h, dyadicValue_eq_dyadicNat_div, htm_h]
  have hval_x : dyadicValue x = (dyadicNat x : ℝ) * ((2 : ℝ) ^ m)⁻¹ :=
    dyadicValue_eq_dyadicNat_div x
  have hpow_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have h1 := congrArg ((2 : ℝ) ^ m * ·) heq
  rw [hval_x, hval_y] at h1
  field_simp [hpow_ne] at h1
  linarith

private lemma isPrefix_of_dyadicValue_eq_of_append_one {v w : BinaryVertex}
    (hw : ∃ xs : List (Fin 2), w.bits = xs ++ [1]) (heq : dyadicValue v = dyadicValue w) :
    w.bits <+: v.bits := by
  rcases le_or_gt (height w) (height v) with hle | hlt
  · have hmul_eq := dyadicNat_eq_add_drop_of_dyadicValue_eq hle heq.symm
    have hr0 : 0 ≤ dyadicValue ⟨v.bits.drop (height w)⟩ := dyadicValue_nonneg _
    have hr1 : dyadicValue ⟨v.bits.drop (height w)⟩ < 1 := dyadicValue_lt_one _
    have hge_nat : dyadicNat (takeHeight (height w) v) ≤ dyadicNat w := by
      have : (dyadicNat (takeHeight (height w) v) : ℝ) ≤ (dyadicNat w : ℝ) := by linarith
      exact_mod_cast this
    have hlt_nat : dyadicNat w < dyadicNat (takeHeight (height w) v) + 1 := by
      have : (dyadicNat w : ℝ) < ((dyadicNat (takeHeight (height w) v) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hw_eq : w = takeHeight (height w) v :=
      (dyadicNat_eq_iff_of_mem_level (mem_binaryTreeLevel_iff.mpr rfl)
        (mem_binaryTreeLevel_iff.mpr (height_takeHeight_of_le hle))).mp (by omega)
    rw [hw_eq]; exact takeHeight_bits_isPrefix (height w) v
  · obtain ⟨xs, hxs⟩ := hw
    let m := height v
    have hm_le_xs : m ≤ xs.length := by
      have hw_len : height w = xs.length + 1 := by
        rw [height_def, hxs, List.length_append, List.length_singleton]
      omega
    have hmul_eq := dyadicNat_eq_add_drop_of_dyadicValue_eq hlt.le heq
    have hdrop_eq : w.bits.drop m = xs.drop m ++ [1] := by
      rw [hxs, List.drop_append_of_le_length hm_le_xs]
    have hdrop_nat_pos : 1 ≤ dyadicNat ⟨w.bits.drop m⟩ := by
      rw [dyadicNat_mk, hdrop_eq, dyadicNatBits_append]; simp
    have hr_pos : 0 < dyadicValue ⟨w.bits.drop m⟩ := by
      rw [dyadicValue_eq_dyadicNat_div]
      have hcast_pos : (0 : ℝ) < (dyadicNat ⟨w.bits.drop m⟩ : ℝ) := by
        exact_mod_cast (Nat.succ_le_iff.mp hdrop_nat_pos)
      exact mul_pos hcast_pos (by positivity)
    have hr_lt1 : dyadicValue ⟨w.bits.drop m⟩ < 1 := dyadicValue_lt_one _
    have hgt_nat : dyadicNat (takeHeight m w) < dyadicNat v := by
      have : (dyadicNat (takeHeight m w) : ℝ) < (dyadicNat v : ℝ) := by linarith
      exact_mod_cast this
    have hlt_nat : dyadicNat v < dyadicNat (takeHeight m w) + 1 := by
      have : (dyadicNat v : ℝ) < ((dyadicNat (takeHeight m w) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    omega

/-- Whenever $k_n \ge 2$ for all $n$, any subtree $T \subset \mathscr{B}$ whose vertices realize
every slope in `modelDirectionSet k` contains `modelInfiniteTree k`. -/
theorem modelInfiniteTree_subset_of_realizes_modelDirectionSet {k : ℕ → ℕ}
    (hk : ∀ n : ℕ, 2 ≤ k n) {T : Set BinaryVertex} (hT : IsSubtree T)
    (hreal : ∀ x ∈ modelDirectionSet k, ∃ v ∈ T, dyadicValue v = x) :
    modelInfiniteTree k ⊆ T := by
  intro u hu
  rw [mem_modelInfiniteTree_iff] at hu
  obtain ⟨N, c, hpref⟩ := hu
  let c' : Fin (N + 1) → Bool := Fin.snoc c false
  let w := unseparatedLeaf (fun i : Fin (N + 1) ↦ k i.val) c'
  have hw_mem_Ω : dyadicValue w ∈ modelDirectionSet k :=
    dyadicValue_unseparatedLeaf_mem_modelDirectionSet k (Nat.succ_pos N) c'
  obtain ⟨v, hvT, hv_eq⟩ := hreal (dyadicValue w) hw_mem_Ω
  have hw_bits : w.bits =
      unseparatedLeafBits (fun j : Fin N ↦ k j.val) c ++ stringA (k N) := by
    change unseparatedLeafBits (fun i : Fin (N + 1) ↦ k i.val) c' = _
    rw [unseparatedLeafBits_succ]
    simp [c']
  have hkN : 2 ≤ k N := hk N
  let m := k N - 2
  have hkN_eq : k N = (m + 1) + 1 := by dsimp [m]; omega
  have hstrA_end : stringA (k N) = (0 :: List.replicate m 1) ++ [1] := by
    rw [hkN_eq, stringA_succ, List.replicate_succ', List.cons_append]
  have hw_end : ∃ xs : List (Fin 2), w.bits = xs ++ [1] :=
    ⟨unseparatedLeafBits (fun j : Fin N ↦ k j.val) c ++ (0 :: List.replicate m 1), by
      rw [hw_bits, hstrA_end, List.append_assoc]⟩
  have hwv_pref : w.bits <+: v.bits := isPrefix_of_dyadicValue_eq_of_append_one hw_end hv_eq
  have huw_pref : u.bits <+: w.bits := hpref.trans ⟨stringA (k N), hw_bits.symm⟩
  exact (isSubtree_iff_prefix.mp hT).2 v hvT u (huw_pref.trans hwv_pref)

/-- Whenever $k_n \ge 2$ for all $n$, any subtree $T \subset \mathscr{B}$ whose vertices realize
every slope in `modelDirectionSet k` has infinite splitting number `splitTree T = ⊤` and is not
lacunary of any finite order $M \in \mathbb{N}$. -/
theorem not_isLacunaryOrder_of_realizes_modelDirectionSet {k : ℕ → ℕ}
    (hk : ∀ n : ℕ, 2 ≤ k n) {T : Set BinaryVertex} (hT : IsSubtree T)
    (hreal : ∀ x ∈ modelDirectionSet k, ∃ v ∈ T, dyadicValue v = x) :
    splitTree T = ⊤ ∧ ∀ M : ℕ, ¬ IsLacunaryOrder T M := by
  have hsub := modelInfiniteTree_subset_of_realizes_modelDirectionSet hk hT hreal
  have hk_pos : ∀ n : ℕ, 0 < k n := fun n ↦ by have := hk n; omega
  have htop : splitTree T = ⊤ := by
    have hle := splitTree_mono hsub
    rw [splitTree_modelInfiniteTree_eq_top hk_pos] at hle
    exact top_le_iff.mp hle
  refine ⟨htop, fun M hM ↦ ?_⟩
  have hle := hM.splitTree_le
  rw [htop] at hle
  exact ENat.natCast_ne_top M (top_le_iff.mp hle)

/-- On every constant function `fun _ ↦ c`, the directional maximal operator $M_\Omega$ associated
to `modelDirectionSet k` evaluates identically to `ENNReal.ofReal |c|`. -/
theorem directionalMaximalOp_modelDirectionSet_const (k : ℕ → ℕ) (c : ℝ) (x : ℝ × ℝ) :
    directionalMaximalOp (modelDirectionSet k) (fun _ ↦ c) x = ENNReal.ofReal |c| :=
  directionalMaximalOp_const (modelDirectionSet_nonempty k) c x

/-- Concrete non-vacuity witness `k n = n + 3` satisfying $k_n \ge 2$ for all $n \in \mathbb{N}$
and $\sum_{n=0}^\infty 2^{-k_n} < \infty$. -/
theorem summable_inv_two_pow_add_three :
    (∀ n : ℕ, 2 ≤ n + 3) ∧ Summable (fun n : ℕ ↦ ((2 : ℝ) ^ (n + 3))⁻¹) := by
  refine ⟨fun n ↦ by omega, ?_⟩
  have hfun : (fun n : ℕ ↦ ((2 : ℝ) ^ (n + 3))⁻¹) =
      fun n : ℕ ↦ ((2 : ℝ) ^ 3)⁻¹ * ((2 : ℝ)⁻¹) ^ n := by
    ext n; rw [pow_add, mul_inv, inv_pow, mul_comm]
  rw [hfun]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (((2 : ℝ) ^ 3)⁻¹)

end Papers.arxiv_2409_12280
