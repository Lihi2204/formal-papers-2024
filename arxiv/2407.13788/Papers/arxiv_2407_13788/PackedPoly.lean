module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, Aritram Dhar, "New
   Borwein-type conjectures", arXiv:2407.13788, https://arxiv.org/abs/2407.13788, DOI:
   https://doi.org/10.1080/10586458.2025.2471935. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.BorweinPoly

/-!
# Base-$2^B$ Kronecker-Packed Polynomial Arithmetic

Implements a verified base-`2 ^ B` Kronecker-packed `(pos, neg) : ℕ × ℕ` representation of
truncated integer polynomials (`packedToPoly B L`), including `(1 - X ^ d)` shift-subtraction,
truncated multiplication (`mulPacked`), three-multiplication squaring (`sqPacked`), and a balanced
divide-and-conquer product tree (`borweinProdTree`) evaluating `QSeries.borweinPoly ℤ n k` inside
Lean's kernel.

## Main declarations

* `Papers.«arxiv-2407.13788».packedMask`, `Papers.«arxiv-2407.13788».stepOneSub`,
  `Papers.«arxiv-2407.13788».mulPacked`, `Papers.«arxiv-2407.13788».sqPacked`,
  `Papers.«arxiv-2407.13788».stepRangeJ`, `Papers.«arxiv-2407.13788».stepRangeR`,
  `Papers.«arxiv-2407.13788».borweinProdTree`: executable packed polynomial evaluator.
* `Papers.«arxiv-2407.13788».packedSlot`, `Papers.«arxiv-2407.13788».packedToPoly`,
  `Papers.«arxiv-2407.13788».PackedValid`: decoding and `L₁`-norm overflow invariant, with `_def`,
  `_iff`, and slot-sum bridge lemmas.
* `Papers.«arxiv-2407.13788».mulPacked_spec`, `Papers.«arxiv-2407.13788».sqPacked_eq_mulPacked`,
  `Papers.«arxiv-2407.13788».borweinProdTree_spec`, `Papers.«arxiv-2407.13788».packedValid_lift`,
  `Papers.«arxiv-2407.13788».coeff_packedToPoly_lift`: verified correctness bridges to
  `ℤ[X]` polynomial coefficients.

## Source correspondence

* `main.tex` (`arXiv:2407.13788`):
  * Computational infrastructure supporting the Section 2 `n = 65` Maple checks in
    `\label{conj21}` and `\label{conj22}`.
-/

public section

namespace Papers.arxiv_2407_13788

open scoped Polynomial

section ExecutablePolyCore

/-- Bitmask `(1 <<< (L * B)) - 1` truncating a `B`-bit-laned integer to `L` lanes. -/
@[expose] def packedMask (B L : ℕ) : ℕ :=
  (1 <<< (L * B)) - 1

/-- Multiply a packed `(pos, neg)` polynomial modulo `X ^ L` by `1 - X ^ d`. -/
@[expose] def stepOneSub (B mask d : ℕ) (pn : ℕ × ℕ) : ℕ × ℕ :=
  let sh := d * B
  (((pn.1 + (pn.2 <<< sh)) &&& mask), ((pn.2 + (pn.1 <<< sh)) &&& mask))

/-- Multiply two packed `(pos, neg)` polynomials modulo `X ^ L`. -/
@[expose] def mulPacked (mask : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  (((a.1 * b.1 + a.2 * b.2) &&& mask), ((a.1 * b.2 + a.2 * b.1) &&& mask))

/-- Square a packed `(pos, neg)` polynomial modulo `X ^ L` using three multiplications. -/
@[expose] def sqPacked (mask : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  (((a.1 * a.1 + a.2 * a.2) &&& mask), ((2 * (a.1 * a.2)) &&& mask))

/-- Sequential inner loop over `j ∈ [j0, j0 + count)` multiplying by `1 - X ^ (k * r + j)`. -/
@[expose] def stepRangeJ (B mask k r : ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, pn => pn
  | count + 1, j, pn =>
    stepRangeJ B mask k r count (j + 1) (stepOneSub B mask (k * r + j) pn)

/-- Sequential outer loop over `r ∈ [r0, r0 + count)` multiplying by
`∏ j ∈ [1, k), (1 - X ^ (k * r + j))`. -/
@[expose] def stepRangeR (B mask k : ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, pn => pn
  | count + 1, r, pn =>
    stepRangeR B mask k count (r + 1) (stepRangeJ B mask k r (k - 1) 1 pn)

/-- Balanced binary product tree computing `∏ r ∈ [lo, hi), ∏ j ∈ [1, k), (1 - X ^ (k * r + j))`
modulo `X ^ L` in packed `(pos, neg)` form. -/
@[expose] def borweinProdTree (B mask k : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, hi => stepRangeR B mask k (hi - lo) lo (1, 0)
  | fuel + 1, lo, hi =>
    if hi - lo ≤ 8 then
      stepRangeR B mask k (hi - lo) lo (1, 0)
    else
      let mid := (lo + hi) / 2
      mulPacked mask
        (borweinProdTree B mask k fuel lo mid)
        (borweinProdTree B mask k fuel mid hi)

end ExecutablePolyCore

section PackedPolySpecs

/-- Extract the unsigned `j`-th `B`-bit lane from a packed integer `x`. -/
def packedSlot (B x j : ℕ) : ℕ :=
  (x / 2 ^ (j * B)) % 2 ^ B

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».packedSlot`. -/
theorem packedSlot_def (B x j : ℕ) : packedSlot B x j = (x / 2 ^ (j * B)) % 2 ^ B := by
  rfl

/-- Decode a packed `(pos, neg)` pair with `L` `B`-bit lanes into a polynomial in `ℤ[X]`. -/
noncomputable def packedToPoly (B L : ℕ) (pn : ℕ × ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range L,
    Polynomial.C ((packedSlot B pn.1 j : ℤ) - (packedSlot B pn.2 j : ℤ)) * Polynomial.X ^ j

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».packedToPoly`. -/
theorem packedToPoly_def (B L : ℕ) (pn : ℕ × ℕ) :
    packedToPoly B L pn =
      ∑ j ∈ Finset.range L,
        Polynomial.C ((packedSlot B pn.1 j : ℤ) - (packedSlot B pn.2 j : ℤ)) *
          Polynomial.X ^ j := by
  rfl

/-- Packed `(pos, neg)` validity invariant: both components occupy `< L` `B`-bit lanes and the
sum of all lane values is bounded by `M`. -/
def PackedValid (B L : ℕ) (pn : ℕ × ℕ) (M : ℕ) : Prop :=
  pn.1 < 2 ^ (L * B) ∧ pn.2 < 2 ^ (L * B) ∧
    (∑ j ∈ Finset.range L, packedSlot B pn.1 j) +
      (∑ j ∈ Finset.range L, packedSlot B pn.2 j) ≤ M

/-- Definitional unfolding of `Papers.«arxiv-2407.13788».PackedValid`. -/
theorem packedValid_def (B L : ℕ) (pn : ℕ × ℕ) (M : ℕ) :
    PackedValid B L pn M =
      (pn.1 < 2 ^ (L * B) ∧ pn.2 < 2 ^ (L * B) ∧
        (∑ j ∈ Finset.range L, packedSlot B pn.1 j) +
          (∑ j ∈ Finset.range L, packedSlot B pn.2 j) ≤ M) := by
  rfl

/-- Characterization of `Papers.«arxiv-2407.13788».PackedValid`. -/
theorem packedValid_iff {B L : ℕ} {pn : ℕ × ℕ} {M : ℕ} :
    PackedValid B L pn M ↔
      pn.1 < 2 ^ (L * B) ∧ pn.2 < 2 ^ (L * B) ∧
        (∑ j ∈ Finset.range L, packedSlot B pn.1 j) +
          (∑ j ∈ Finset.range L, packedSlot B pn.2 j) ≤ M :=
  Iff.rfl

/-- Coefficient extraction formula for `packedToPoly`. -/
theorem coeff_packedToPoly (B L : ℕ) (pn : ℕ × ℕ) (j : ℕ) :
    (packedToPoly B L pn).coeff j =
      if j < L then (packedSlot B pn.1 j : ℤ) - (packedSlot B pn.2 j : ℤ) else 0 := by
  rw [packedToPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ ite_eq_right hij.symm)
      (fun h ↦ absurd (Finset.mem_range.mpr hj) h), ite_eq_left rfl]
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [ite_eq_right]
    intro hij
    subst hij
    exact hj (Finset.mem_range.mp hi)

/-- Any packed base-`2^B` sum of `L` values bounded by `2^B` is strictly less than `2^(L*B)`. -/
theorem sum_mul_pow_lt {B : ℕ} (L : ℕ) (f : ℕ → ℕ) (hf : ∀ j < L, f j < 2 ^ B) :
    (∑ j ∈ Finset.range L, f j * 2 ^ (j * B)) < 2 ^ (L * B) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul, pow_add]
    have hlow : (∑ j ∈ Finset.range L, f j * 2 ^ (j * B)) < 2 ^ (L * B) :=
      ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)
    have htop : f L + 1 ≤ 2 ^ B := hf L (Nat.lt_succ_self L)
    nlinarith [Nat.two_pow_pos (L * B)]

/-- Recover the `j`-th lane from a base-`2^B` packed sum whose lanes are `< 2^B`. -/
theorem packedSlot_sum_mul_pow {B : ℕ} (L : ℕ) (f : ℕ → ℕ)
    (hf : ∀ j < L, f j < 2 ^ B) {j : ℕ} (hj : j < L) :
    packedSlot B (∑ i ∈ Finset.range L, f i * 2 ^ (i * B)) j = f j := by
  rw [packedSlot_def]
  have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ f i * 2 ^ (i * B)) hj.le
  rw [← hsplit, Finset.sum_eq_sum_Ico_succ_bot hj, ← add_assoc]
  have hhigh : ∑ i ∈ Finset.Ico (j + 1) L, f i * 2 ^ (i * B) =
      2 ^ (j * B) * (2 ^ B * ∑ i ∈ Finset.Ico (j + 1) L, f i * 2 ^ ((i - (j + 1)) * B)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : j + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hpow : 2 ^ (j * B) * (2 ^ B * 2 ^ ((i - (j + 1)) * B)) = 2 ^ (i * B) := by
      rw [← pow_add, ← pow_add]
      congr 1
      have : i * B = j * B + (B + (i - (j + 1)) * B) := by
        rw [show B + (i - (j + 1)) * B = (1 + (i - (j + 1))) * B by ring, ← Nat.add_mul]
        congr 1
        omega
      exact this.symm
    calc f i * 2 ^ (i * B)
        = f i * (2 ^ (j * B) * (2 ^ B * 2 ^ ((i - (j + 1)) * B))) := by rw [hpow]
      _ = 2 ^ (j * B) * (2 ^ B * (f i * 2 ^ ((i - (j + 1)) * B))) := by ring
  set low := ∑ i ∈ Finset.range j, f i * 2 ^ (i * B)
  set high := ∑ i ∈ Finset.Ico (j + 1) L, f i * 2 ^ ((i - (j + 1)) * B)
  have hlow : low < 2 ^ (j * B) := sum_mul_pow_lt j f fun i hi ↦ hf i (hi.trans hj)
  rw [hhigh, show low + f j * 2 ^ (j * B) + 2 ^ (j * B) * (2 ^ B * high) =
      low + 2 ^ (j * B) * (f j + 2 ^ B * high) by ring]
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos (j * B)), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf j hj)]

private lemma packedSlot_mod_two_pow {B L : ℕ} (x : ℕ) {j : ℕ} (hj : j < L) :
    packedSlot B (x % 2 ^ (L * B)) j = packedSlot B x j := by
  rw [packedSlot_def, packedSlot_def]
  have hdiv : x = x % 2 ^ (L * B) + 2 ^ (L * B) * (x / 2 ^ (L * B)) :=
    (Nat.mod_add_div x (2 ^ (L * B))).symm
  have hpow : 2 ^ (L * B) = 2 ^ (j * B) * (2 ^ B * 2 ^ ((L - (j + 1)) * B)) := by
    rw [← pow_add, ← pow_add]
    congr 1
    rw [show B + (L - (j + 1)) * B = (1 + (L - (j + 1))) * B by ring, ← Nat.add_mul]
    congr 1
    omega
  have hdiv2 : x = x % 2 ^ (L * B) +
      2 ^ (j * B) * (2 ^ B * (2 ^ ((L - (j + 1)) * B) * (x / 2 ^ (L * B)))) := by
    calc x = x % 2 ^ (L * B) + 2 ^ (L * B) * (x / 2 ^ (L * B)) := hdiv
      _ = x % 2 ^ (L * B) +
          2 ^ (j * B) * (2 ^ B * 2 ^ ((L - (j + 1)) * B)) * (x / 2 ^ (L * B)) := by
        rw [hpow]
      _ = _ := by ring
  conv_rhs => rw [hdiv2]
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos (j * B)), Nat.add_mul_mod_self_left]

/-- Decompose any `x < 2 ^ (L * B)` into its base-`2^B` packed-slot expansion. -/
theorem eq_sum_packedSlot_of_lt {B : ℕ} (L : ℕ) {x : ℕ} (hx : x < 2 ^ (L * B)) :
    x = ∑ j ∈ Finset.range L, packedSlot B x j * 2 ^ (j * B) := by
  induction L generalizing x with
  | zero =>
    simp only [Nat.zero_mul, pow_zero, Nat.lt_one_iff] at hx
    simp [hx]
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hrem : x % 2 ^ (L * B) < 2 ^ (L * B) := Nat.mod_lt _ (Nat.two_pow_pos (L * B))
    have hq : x / 2 ^ (L * B) < 2 ^ B := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (L * B)), ← pow_add, Nat.add_comm,
        ← Nat.succ_mul]
      exact hx
    have ih' := ih hrem
    have hcong : ∑ j ∈ Finset.range L, packedSlot B (x % 2 ^ (L * B)) j * 2 ^ (j * B) =
        ∑ j ∈ Finset.range L, packedSlot B x j * 2 ^ (j * B) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [packedSlot_mod_two_pow x (Finset.mem_range.mp hj)]
    rw [← hcong, ← ih', packedSlot_def, Nat.mod_eq_of_lt hq, mul_comm (x / 2 ^ (L * B))]
    exact (Nat.mod_add_div x (2 ^ (L * B))).symm

private lemma packedMask_eq (B L : ℕ) : packedMask B L = 2 ^ (L * B) - 1 := by
  rw [packedMask, Nat.shiftLeft_eq, one_mul]

private lemma and_packedMask_sum {B K L : ℕ} (hKL : L ≤ K) (f : ℕ → ℕ)
    (hf : ∀ k < K, f k < 2 ^ B) :
    ((∑ k ∈ Finset.range K, f k * 2 ^ (k * B)) &&& packedMask B L) =
      ∑ j ∈ Finset.range L, f j * 2 ^ (j * B) := by
  rw [packedMask_eq, Nat.and_two_pow_sub_one_eq_mod]
  rw [← Finset.sum_range_add_sum_Ico (fun k ↦ f k * 2 ^ (k * B)) hKL]
  have hlow : (∑ j ∈ Finset.range L, f j * 2 ^ (j * B)) < 2 ^ (L * B) :=
    sum_mul_pow_lt L f fun j hj ↦ hf j (hj.trans_le hKL)
  have hhigh : ∑ k ∈ Finset.Ico L K, f k * 2 ^ (k * B) =
      2 ^ (L * B) * ∑ k ∈ Finset.Ico L K, f k * 2 ^ ((k - L) * B) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkL : L ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow : 2 ^ (L * B) * 2 ^ ((k - L) * B) = 2 ^ (k * B) := by
      rw [← pow_add, ← Nat.add_mul, Nat.add_sub_cancel' hkL]
    calc f k * 2 ^ (k * B)
        = f k * (2 ^ (L * B) * 2 ^ ((k - L) * B)) := by rw [hpow]
      _ = 2 ^ (L * B) * (f k * 2 ^ ((k - L) * B)) := by ring
  rw [hhigh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]

/-- Relax the `L₁`-norm overflow bound in `PackedValid`. -/
theorem packedValid_mono {B L : ℕ} {pn : ℕ × ℕ} {M₁ M₂ : ℕ}
    (h : PackedValid B L pn M₁) (hM : M₁ ≤ M₂) : PackedValid B L pn M₂ :=
  ⟨h.1, h.2.1, h.2.2.trans hM⟩

private lemma packedValid_one_zero {B L : ℕ} (hB : 1 ≤ B) (hL : 1 ≤ L) :
    PackedValid B L (1, 0) 1 := by
  have h1 : (1 : ℕ) < 2 ^ (L * B) :=
    one_lt_pow₀ (by decide) (Nat.ne_of_gt (Nat.mul_pos hL hB))
  have h1B : 1 < 2 ^ B := one_lt_pow₀ (by decide) (by omega)
  refine ⟨h1, Nat.two_pow_pos _, ?_⟩
  have hsum1 : ∑ j ∈ Finset.range L, packedSlot B 1 j = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [packedSlot_def, Nat.mod_eq_of_lt h1B]
    · intro j _ hj0
      rw [packedSlot_def]
      have hpow : 1 < 2 ^ (j * B) :=
        one_lt_pow₀ (by decide) (Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hj0) hB))
      rw [Nat.div_eq_of_lt hpow, Nat.zero_mod]
    · intro h0
      exact absurd (Finset.mem_range.mpr hL) h0
  have hsum0 : ∑ j ∈ Finset.range L, packedSlot B 0 j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [packedSlot_def]
  rw [hsum1, hsum0]

private lemma packedToPoly_one_zero (B L : ℕ) (hB : 1 ≤ B) (hL : 1 ≤ L) :
    packedToPoly B L (1, 0) = 1 := by
  have h1B : 1 < 2 ^ B := one_lt_pow₀ (by decide) (by omega)
  ext j
  rw [coeff_packedToPoly]
  by_cases hj0 : j = 0
  · subst hj0
    rw [ite_eq_left (by omega : 0 < L), AddMonoidAlgebra.coeff_one_zero]
    simp [packedSlot_def, Nat.mod_eq_of_lt h1B]
  · rw [Polynomial.coeff_one, ite_eq_right hj0]
    split_ifs with hjL
    · have hpow : 1 < 2 ^ (j * B) :=
        one_lt_pow₀ (by decide) (Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hj0) hB))
      simp [packedSlot_def, Nat.div_eq_of_lt hpow]
    · rfl

private lemma add_shiftLeft_packed_eq {B L d : ℕ} {x y : ℕ} {a b : ℕ → ℕ}
    (hx : x = ∑ j ∈ Finset.range L, a j * 2 ^ (j * B))
    (hy : y = ∑ j ∈ Finset.range L, b j * 2 ^ (j * B)) :
    x + (y <<< (d * B)) =
      ∑ k ∈ Finset.range (L + d),
        ((if k < L then a k else 0) +
          (if d ≤ k ∧ k - d < L then b (k - d) else 0)) * 2 ^ (k * B) := by
  have hx_ext : x = ∑ k ∈ Finset.range (L + d), (if k < L then a k else 0) * 2 ^ (k * B) := by
    rw [hx, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right L d)]
    have hz : ∑ k ∈ Finset.Ico L (L + d), (if k < L then a k else 0) * 2 ^ (k * B) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hk).1), zero_mul]
    rw [hz, add_zero]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left (Finset.mem_range.mp hk)]
  have hy_shift : y <<< (d * B) =
      ∑ k ∈ Finset.range (L + d),
        (if d ≤ k ∧ k - d < L then b (k - d) else 0) * 2 ^ (k * B) := by
    rw [Nat.shiftLeft_eq, hy, Finset.sum_mul]
    have h1 : ∑ j ∈ Finset.range L, b j * 2 ^ (j * B) * 2 ^ (d * B) =
        ∑ j ∈ Finset.range L, b j * 2 ^ ((j + d) * B) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, ← pow_add, Nat.add_mul]
    rw [h1, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_left d L)]
    have hz : ∑ k ∈ Finset.range d,
        (if d ≤ k ∧ k - d < L then b (k - d) else 0) * 2 ^ (k * B) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [ite_eq_right (fun h ↦ absurd h.1 (not_le.mpr (Finset.mem_range.mp hk))), zero_mul]
    rw [hz, zero_add]
    refine Finset.sum_bij (fun j _ ↦ j + d) (fun j hj ↦ Finset.mem_Ico.mpr
        ⟨Nat.le_add_left _ _, Nat.add_lt_add_right (Finset.mem_range.mp hj) d⟩)
      (fun _ _ _ _ h ↦ Nat.add_right_cancel h) (fun k hk ↦ ⟨k - d, Finset.mem_range.mpr
        (by have := Finset.mem_Ico.mp hk; omega), by
        have := Finset.mem_Ico.mp hk; omega⟩) fun j hj ↦ ?_
    have hjL : j < L := Finset.mem_range.mp hj
    rw [ite_eq_left ⟨Nat.le_add_left _ _, by simpa using hjL⟩, Nat.add_sub_cancel]
  rw [hx_ext, hy_shift, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_mul]

private lemma sum_shift_if_le (L d : ℕ) (c : ℕ → ℕ) :
    (∑ j ∈ Finset.range L, if d ≤ j ∧ j - d < L then c (j - d) else 0) ≤
      ∑ j ∈ Finset.range L, c j := by
  by_cases hdL : d ≤ L
  · rw [← Finset.sum_range_add_sum_Ico _ hdL]
    have hz : ∑ j ∈ Finset.range d, (if d ≤ j ∧ j - d < L then c (j - d) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        ite_eq_right (fun h ↦ absurd h.1 (not_le.mpr (Finset.mem_range.mp hj)))
    rw [hz, zero_add]
    have hsub : ∑ j ∈ Finset.Ico d L, (if d ≤ j ∧ j - d < L then c (j - d) else 0) =
        ∑ i ∈ Finset.range (L - d), c i := by
      refine Finset.sum_bij (fun j _ ↦ j - d) (fun j hj ↦ Finset.mem_range.mpr
          (by have := Finset.mem_Ico.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 := (Finset.mem_Ico.mp hj₁).1
          have h2 := (Finset.mem_Ico.mp hj₂).1
          omega)
        (fun i hi ↦ ⟨i + d, Finset.mem_Ico.mpr
          ⟨Nat.le_add_left _ _, by have := Finset.mem_range.mp hi; omega⟩,
          Nat.add_sub_cancel i d⟩) fun j hj ↦ by
        have := Finset.mem_Ico.mp hj
        rw [ite_eq_left ⟨this.1, by omega⟩]
    rw [hsub]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le L d))
  · have hz : ∑ j ∈ Finset.range L, (if d ≤ j ∧ j - d < L then c (j - d) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        ite_eq_right (fun h ↦ hdL (h.1.trans (Finset.mem_range.mp hj).le))
    rw [hz]
    exact Nat.zero_le _

private lemma stepOneSub_spec {B L d M : ℕ} {pn : ℕ × ℕ} (hM : M < 2 ^ B)
    (hpn : PackedValid B L pn M) :
    PackedValid B L (stepOneSub B (packedMask B L) d pn) (2 * M) ∧
      ∀ j < L, (packedToPoly B L (stepOneSub B (packedMask B L) d pn)).coeff j =
        ((1 - Polynomial.X ^ d) * packedToPoly B L pn).coeff j := by
  rcases hpn with ⟨hp1, hp2, hsum⟩
  let a : ℕ → ℕ := packedSlot B pn.1
  let b : ℕ → ℕ := packedSlot B pn.2
  have hsum' : (∑ j ∈ Finset.range L, a j) + (∑ j ∈ Finset.range L, b j) ≤ M := hsum
  have ha_eq : pn.1 = ∑ j ∈ Finset.range L, a j * 2 ^ (j * B) := eq_sum_packedSlot_of_lt L hp1
  have hb_eq : pn.2 = ∑ j ∈ Finset.range L, b j * 2 ^ (j * B) := eq_sum_packedSlot_of_lt L hp2
  let f1 : ℕ → ℕ := fun k ↦
    (if k < L then a k else 0) + (if d ≤ k ∧ k - d < L then b (k - d) else 0)
  let f2 : ℕ → ℕ := fun k ↦
    (if k < L then b k else 0) + (if d ≤ k ∧ k - d < L then a (k - d) else 0)
  have hf_le : ∀ (c₁ c₂ : ℕ → ℕ),
      (∑ j ∈ Finset.range L, c₁ j) + (∑ j ∈ Finset.range L, c₂ j) ≤ M →
      ∀ k, (if k < L then c₁ k else 0) +
        (if d ≤ k ∧ k - d < L then c₂ (k - d) else 0) ≤ M := fun c₁ c₂ hc k ↦ by
    have h1 : (if k < L then c₁ k else 0) ≤ ∑ j ∈ Finset.range L, c₁ j := by
      split_ifs with hk
      · exact Finset.single_le_sum (f := c₁) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hk)
      · exact Nat.zero_le _
    have h2 : (if d ≤ k ∧ k - d < L then c₂ (k - d) else 0) ≤ ∑ j ∈ Finset.range L, c₂ j := by
      split_ifs with hk
      · exact Finset.single_le_sum (f := c₂) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr hk.2)
      · exact Nat.zero_le _
    omega
  have hf1_lt : ∀ k, f1 k < 2 ^ B := fun k ↦ (hf_le a b hsum' k).trans_lt hM
  have hf2_lt : ∀ k, f2 k < 2 ^ B := fun k ↦ (hf_le b a (by omega) k).trans_lt hM
  have hres1 : (stepOneSub B (packedMask B L) d pn).1 =
      ∑ j ∈ Finset.range L, f1 j * 2 ^ (j * B) := by
    rw [stepOneSub, add_shiftLeft_packed_eq ha_eq hb_eq]
    exact and_packedMask_sum (Nat.le_add_right L d) f1 fun k _ ↦ hf1_lt k
  have hres2 : (stepOneSub B (packedMask B L) d pn).2 =
      ∑ j ∈ Finset.range L, f2 j * 2 ^ (j * B) := by
    rw [stepOneSub, add_shiftLeft_packed_eq hb_eq ha_eq]
    exact and_packedMask_sum (Nat.le_add_right L d) f2 fun k _ ↦ hf2_lt k
  have hslot1 : ∀ j < L, packedSlot B (stepOneSub B (packedMask B L) d pn).1 j = f1 j := by
    intro j hj; rw [hres1]; exact packedSlot_sum_mul_pow L f1 (fun k _ ↦ hf1_lt k) hj
  have hslot2 : ∀ j < L, packedSlot B (stepOneSub B (packedMask B L) d pn).2 j = f2 j := by
    intro j hj; rw [hres2]; exact packedSlot_sum_mul_pow L f2 (fun k _ ↦ hf2_lt k) hj
  refine ⟨⟨?_, ?_, ?_⟩, fun j hj ↦ ?_⟩
  · rw [hres1]; exact sum_mul_pow_lt L f1 fun k _ ↦ hf1_lt k
  · rw [hres2]; exact sum_mul_pow_lt L f2 fun k _ ↦ hf2_lt k
  · rw [Finset.sum_congr rfl (fun j hj ↦ hslot1 j (Finset.mem_range.mp hj)),
      Finset.sum_congr rfl (fun j hj ↦ hslot2 j (Finset.mem_range.mp hj))]
    simp only [f1, f2, Finset.sum_add_distrib]
    have hfa : (∑ j ∈ Finset.range L, (if j < L then a j else 0)) = ∑ j ∈ Finset.range L, a j :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)
    have hfb : (∑ j ∈ Finset.range L, (if j < L then b j else 0)) = ∑ j ∈ Finset.range L, b j :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)
    have hsb := sum_shift_if_le L d b
    have hsa := sum_shift_if_le L d a
    rw [hfa, hfb]
    omega
  · rw [coeff_packedToPoly, ite_eq_left hj, hslot1 j hj, hslot2 j hj, sub_mul, one_mul,
      Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', coeff_packedToPoly, ite_eq_left hj]
    simp only [f1, f2, ite_eq_left hj]
    by_cases hdj : d ≤ j
    · have hjL : j - d < L := by omega
      rw [ite_eq_left ⟨hdj, hjL⟩, ite_eq_left ⟨hdj, hjL⟩, ite_eq_left hdj,
        coeff_packedToPoly, ite_eq_left hjL]
      push_cast
      ring
    · rw [ite_eq_right (fun h ↦ hdj h.1), ite_eq_right (fun h ↦ hdj h.1), ite_eq_right hdj]
      push_cast
      ring

private lemma sum_mul_add_mul_packed {B L : ℕ} {x₁ y₁ x₂ y₂ : ℕ} {a₁ b₁ a₂ b₂ : ℕ → ℕ}
    (hx₁ : x₁ = ∑ u ∈ Finset.range L, a₁ u * 2 ^ (u * B))
    (hy₁ : y₁ = ∑ u ∈ Finset.range L, b₁ u * 2 ^ (u * B))
    (hx₂ : x₂ = ∑ v ∈ Finset.range L, a₂ v * 2 ^ (v * B))
    (hy₂ : y₂ = ∑ v ∈ Finset.range L, b₂ v * 2 ^ (v * B)) :
    x₁ * x₂ + y₁ * y₂ =
      ∑ k ∈ Finset.range (2 * L),
        (∑ u ∈ Finset.range L, ∑ v ∈ Finset.range L,
          if u + v = k then a₁ u * a₂ v + b₁ u * b₂ v else 0) * 2 ^ (k * B) := by
  rw [hx₁, hy₁, hx₂, hy₂, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hlhs : (∑ u ∈ Finset.range L, ∑ v ∈ Finset.range L,
        a₁ u * 2 ^ (u * B) * (a₂ v * 2 ^ (v * B))) +
      (∑ u ∈ Finset.range L, ∑ v ∈ Finset.range L,
        b₁ u * 2 ^ (u * B) * (b₂ v * 2 ^ (v * B))) =
      ∑ u ∈ Finset.range L, ∑ v ∈ Finset.range L,
        (a₁ u * a₂ v + b₁ u * b₂ v) * 2 ^ ((u + v) * B) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hexp : 2 ^ ((u + v) * B) = 2 ^ (u * B) * 2 ^ (v * B) := by
      rw [Nat.add_mul, pow_add]
    rw [hexp]
    ring
  rw [hlhs]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have huv : u + v < 2 * L := by
    have := Finset.mem_range.mp hu
    have := Finset.mem_range.mp hv
    omega
  rw [Finset.sum_eq_single (u + v) (fun k _ hk ↦ by rw [ite_eq_right hk.symm, zero_mul])
    (fun h ↦ absurd (Finset.mem_range.mpr huv) h), ite_eq_left rfl]

/-- Correctness of truncated packed polynomial multiplication `mulPacked` under the `L₁`-norm
non-overflow bound `M₁ * M₂ < 2 ^ B`. -/
theorem mulPacked_spec {B L M₁ M₂ : ℕ} {pn₁ pn₂ : ℕ × ℕ} (hM : M₁ * M₂ < 2 ^ B)
    (h1 : PackedValid B L pn₁ M₁) (h2 : PackedValid B L pn₂ M₂) :
    PackedValid B L (mulPacked (packedMask B L) pn₁ pn₂) (M₁ * M₂) ∧
      ∀ k < L, (packedToPoly B L (mulPacked (packedMask B L) pn₁ pn₂)).coeff k =
        (packedToPoly B L pn₁ * packedToPoly B L pn₂).coeff k := by
  rcases h1 with ⟨hp11, hp12, hsum1⟩
  rcases h2 with ⟨hp21, hp22, hsum2⟩
  let a₁ := packedSlot B pn₁.1
  let b₁ := packedSlot B pn₁.2
  let a₂ := packedSlot B pn₂.1
  let b₂ := packedSlot B pn₂.2
  have ha₁ : pn₁.1 = ∑ u ∈ Finset.range L, a₁ u * 2 ^ (u * B) := eq_sum_packedSlot_of_lt L hp11
  have hb₁ : pn₁.2 = ∑ u ∈ Finset.range L, b₁ u * 2 ^ (u * B) := eq_sum_packedSlot_of_lt L hp12
  have ha₂ : pn₂.1 = ∑ v ∈ Finset.range L, a₂ v * 2 ^ (v * B) := eq_sum_packedSlot_of_lt L hp21
  have hb₂ : pn₂.2 = ∑ v ∈ Finset.range L, b₂ v * 2 ^ (v * B) := eq_sum_packedSlot_of_lt L hp22
  let f1 : ℕ → ℕ := fun k ↦
    ∑ u ∈ Finset.range L, ∑ v ∈ Finset.range L,
      if u + v = k then a₁ u * a₂ v + b₁ u * b₂ v else 0
  let f2 : ℕ → ℕ := fun k ↦
    ∑ u ∈ Finset.range L, ∑ v ∈ Finset.range L,
      if u + v = k then a₁ u * b₂ v + b₁ u * a₂ v else 0
  have hsum_all : ∑ k ∈ Finset.range (2 * L), (f1 k + f2 k) ≤ M₁ * M₂ := by
    have hre : ∑ k ∈ Finset.range (2 * L), (f1 k + f2 k) =
        ∑ u ∈ Finset.range L, ∑ v ∈ Finset.range L,
          (a₁ u + b₁ u) * (a₂ v + b₂ v) := by
      simp only [f1, f2, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have huv : u + v < 2 * L := by
        have := Finset.mem_range.mp hu
        have := Finset.mem_range.mp hv
        omega
      rw [Finset.sum_eq_single (u + v)
        (fun k _ hk ↦ by rw [ite_eq_right hk.symm, ite_eq_right hk.symm, add_zero])
        (fun h ↦ absurd (Finset.mem_range.mpr huv) h), ite_eq_left rfl, ite_eq_left rfl]
      ring
    rw [hre]
    have hprod : (∑ u ∈ Finset.range L, ∑ v ∈ Finset.range L,
        (a₁ u + b₁ u) * (a₂ v + b₂ v)) =
        ((∑ u ∈ Finset.range L, a₁ u) + (∑ u ∈ Finset.range L, b₁ u)) *
          ((∑ v ∈ Finset.range L, a₂ v) + (∑ v ∈ Finset.range L, b₂ v)) := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib]
    rw [hprod]
    exact Nat.mul_le_mul hsum1 hsum2
  have hf1_lt : ∀ k < 2 * L, f1 k < 2 ^ B := fun k hk ↦ by
    have hle : f1 k ≤ f1 k + f2 k := Nat.le_add_right _ _
    have hle2 : f1 k + f2 k ≤ ∑ m ∈ Finset.range (2 * L), (f1 m + f2 m) :=
      Finset.single_le_sum (f := fun m ↦ f1 m + f2 m) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hk)
    omega
  have hf2_lt : ∀ k < 2 * L, f2 k < 2 ^ B := fun k hk ↦ by
    have hle : f2 k ≤ f1 k + f2 k := Nat.le_add_left _ _
    have hle2 : f1 k + f2 k ≤ ∑ m ∈ Finset.range (2 * L), (f1 m + f2 m) :=
      Finset.single_le_sum (f := fun m ↦ f1 m + f2 m) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hk)
    omega
  have hres1 : (mulPacked (packedMask B L) pn₁ pn₂).1 =
      ∑ k ∈ Finset.range L, f1 k * 2 ^ (k * B) := by
    rw [mulPacked, sum_mul_add_mul_packed ha₁ hb₁ ha₂ hb₂]
    exact and_packedMask_sum (by omega : L ≤ 2 * L) f1 hf1_lt
  have hres2 : (mulPacked (packedMask B L) pn₁ pn₂).2 =
      ∑ k ∈ Finset.range L, f2 k * 2 ^ (k * B) := by
    rw [mulPacked, sum_mul_add_mul_packed ha₁ hb₁ hb₂ ha₂]
    exact and_packedMask_sum (by omega : L ≤ 2 * L) f2 hf2_lt
  have hslot1 : ∀ k < L, packedSlot B (mulPacked (packedMask B L) pn₁ pn₂).1 k = f1 k := by
    intro k hk; rw [hres1]; exact packedSlot_sum_mul_pow L f1 (fun m hm ↦ hf1_lt m (by omega)) hk
  have hslot2 : ∀ k < L, packedSlot B (mulPacked (packedMask B L) pn₁ pn₂).2 k = f2 k := by
    intro k hk; rw [hres2]; exact packedSlot_sum_mul_pow L f2 (fun m hm ↦ hf2_lt m (by omega)) hk
  refine ⟨⟨?_, ?_, ?_⟩, fun k hk ↦ ?_⟩
  · rw [hres1]; exact sum_mul_pow_lt L f1 fun m hm ↦ hf1_lt m (by omega)
  · rw [hres2]; exact sum_mul_pow_lt L f2 fun m hm ↦ hf2_lt m (by omega)
  · rw [Finset.sum_congr rfl (fun k hk ↦ hslot1 k (Finset.mem_range.mp hk)),
      Finset.sum_congr rfl (fun k hk ↦ hslot2 k (Finset.mem_range.mp hk)),
      ← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : L ≤ 2 * L))).trans hsum_all
  · rw [coeff_packedToPoly, ite_eq_left hk, hslot1 k hk, hslot2 k hk]
    have hrhs : (packedToPoly B L pn₁ * packedToPoly B L pn₂).coeff k =
        ∑ u ∈ Finset.range L, ∑ v ∈ Finset.range L,
          if u + v = k then ((a₁ u : ℤ) - b₁ u) * ((a₂ v : ℤ) - b₂ v) else 0 := by
      rw [packedToPoly_def, packedToPoly_def, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hterm :
          (Polynomial.C ((packedSlot B pn₁.1 u : ℤ) - packedSlot B pn₁.2 u) *
              Polynomial.X ^ u) *
            (Polynomial.C ((packedSlot B pn₂.1 v : ℤ) - packedSlot B pn₂.2 v) *
              Polynomial.X ^ v) =
            Polynomial.C (((packedSlot B pn₁.1 u : ℤ) - packedSlot B pn₁.2 u) *
              ((packedSlot B pn₂.1 v : ℤ) - packedSlot B pn₂.2 v)) *
              Polynomial.X ^ (u + v) := by
        rw [Polynomial.C_mul, pow_add]
        ring
      rw [hterm, Polynomial.coeff_C_mul_X_pow]
      by_cases huv : u + v = k
      · rw [ite_eq_left huv.symm, ite_eq_left huv]
      · rw [ite_eq_right (Ne.symm huv), ite_eq_right huv]
    rw [hrhs]
    simp only [f1, f2, Nat.cast_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · push_cast
      ring
    · ring

/-- Equivalence between three-multiplication `sqPacked` and `mulPacked`. -/
theorem sqPacked_eq_mulPacked (mask : ℕ) (a : ℕ × ℕ) :
    sqPacked mask a = mulPacked mask a a := by
  simp only [sqPacked, mulPacked]
  congr 2
  ring

/-- Congruence of product coefficients below `L` when both factor pairs agree below `L`. -/
theorem coeff_mul_eq_of_eq_lt {p₁ p₂ q₁ q₂ : ℤ[X]} {L : ℕ}
    (hp : ∀ j < L, p₁.coeff j = p₂.coeff j)
    (hq : ∀ j < L, q₁.coeff j = q₂.coeff j) :
    ∀ k < L, (p₁ * q₁).coeff k = (p₂ * q₂).coeff k := by
  intro k hk
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_antidiagonal.mp hx
  rw [hp x.1 (by omega), hq x.2 (by omega)]

private lemma stepRangeJ_spec {B L k r : ℕ} :
    ∀ (count j0 M : ℕ) {pn : ℕ × ℕ},
      2 ^ count * M < 2 ^ B → PackedValid B L pn M →
      PackedValid B L (stepRangeJ B (packedMask B L) k r count j0 pn) (2 ^ count * M) ∧
        ∀ j < L, (packedToPoly B L (stepRangeJ B (packedMask B L) k r count j0 pn)).coeff j =
          ((∏ t ∈ Finset.Ico j0 (j0 + count),
            (1 - Polynomial.X ^ (k * r + t) : ℤ[X])) * packedToPoly B L pn).coeff j := by
  intro count
  induction count with
  | zero =>
    intro j0 M pn _ hpn
    simpa [stepRangeJ] using hpn
  | succ count ih =>
    intro j0 M pn hbound hpn
    have hMlt : M < 2 ^ B := by
      have : 1 ≤ 2 ^ (count + 1) := Nat.one_le_pow _ _ (by decide)
      nlinarith
    have hstep := stepOneSub_spec (d := k * r + j0) hMlt hpn
    have hbound' : 2 ^ count * (2 * M) < 2 ^ B := by
      simpa [pow_succ, mul_assoc] using hbound
    have ih' := ih (j0 + 1) (2 * M) hbound' hstep.1
    refine ⟨packedValid_mono ih'.1 (by rw [pow_succ]; ring_nf; exact le_rfl), fun j hj ↦ ?_⟩
    rw [stepRangeJ, ih'.2 j hj]
    have hprod : ∏ t ∈ Finset.Ico j0 (j0 + (count + 1)),
        (1 - Polynomial.X ^ (k * r + t) : ℤ[X]) =
        (∏ t ∈ Finset.Ico (j0 + 1) ((j0 + 1) + count),
          (1 - Polynomial.X ^ (k * r + t) : ℤ[X])) *
          (1 - Polynomial.X ^ (k * r + j0)) := by
      rw [show j0 + (count + 1) = (j0 + 1) + count by omega,
        Finset.prod_eq_prod_Ico_succ_bot (by omega : j0 < j0 + 1 + count), mul_comm]
    rw [hprod, mul_assoc]
    exact coeff_mul_eq_of_eq_lt (fun _ _ ↦ rfl) hstep.2 j hj

private lemma stepRangeR_spec {B L k : ℕ} (hk : 1 ≤ k) :
    ∀ (count r0 M : ℕ) {pn : ℕ × ℕ},
      2 ^ (count * (k - 1)) * M < 2 ^ B → PackedValid B L pn M →
      PackedValid B L (stepRangeR B (packedMask B L) k count r0 pn)
        (2 ^ (count * (k - 1)) * M) ∧
        ∀ j < L, (packedToPoly B L (stepRangeR B (packedMask B L) k count r0 pn)).coeff j =
          ((∏ r ∈ Finset.Ico r0 (r0 + count), ∏ t ∈ Finset.Ico 1 k,
            (1 - Polynomial.X ^ (k * r + t) : ℤ[X])) * packedToPoly B L pn).coeff j := by
  intro count
  induction count with
  | zero =>
    intro r0 M pn _ hpn
    simpa [stepRangeR] using hpn
  | succ count ih =>
    intro r0 M pn hbound hpn
    have hstepJ_bound : 2 ^ (k - 1) * M < 2 ^ B := by
      have hpow : 2 ^ ((count + 1) * (k - 1)) = 2 ^ (count * (k - 1)) * 2 ^ (k - 1) := by
        rw [Nat.succ_mul, pow_add]
      rw [hpow, mul_assoc] at hbound
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) hbound
    have hstepJ := stepRangeJ_spec (B := B) (L := L) (k := k) (r := r0) (k - 1) 1 M
      hstepJ_bound hpn
    have hbound' : 2 ^ (count * (k - 1)) * (2 ^ (k - 1) * M) < 2 ^ B := by
      simpa [Nat.succ_mul, pow_add, mul_assoc] using hbound
    have ih' := ih (r0 + 1) (2 ^ (k - 1) * M) hbound' hstepJ.1
    refine ⟨packedValid_mono ih'.1 (by rw [Nat.succ_mul, pow_add]; ring_nf; exact le_rfl),
      fun j hj ↦ ?_⟩
    rw [stepRangeR, ih'.2 j hj]
    have hprod : ∏ r ∈ Finset.Ico r0 (r0 + (count + 1)), ∏ t ∈ Finset.Ico 1 k,
          (1 - Polynomial.X ^ (k * r + t) : ℤ[X]) =
        (∏ r ∈ Finset.Ico (r0 + 1) ((r0 + 1) + count), ∏ t ∈ Finset.Ico 1 k,
          (1 - Polynomial.X ^ (k * r + t) : ℤ[X])) *
          ∏ t ∈ Finset.Ico 1 (1 + (k - 1)), (1 - Polynomial.X ^ (k * r0 + t) : ℤ[X]) := by
      rw [show r0 + (count + 1) = (r0 + 1) + count by omega,
        Finset.prod_eq_prod_Ico_succ_bot (by omega : r0 < r0 + 1 + count), mul_comm,
        show 1 + (k - 1) = k by omega]
    rw [hprod, mul_assoc]
    exact coeff_mul_eq_of_eq_lt (fun _ _ ↦ rfl) hstepJ.2 j hj

/-- Correctness of the balanced divide-and-conquer packed product tree `borweinProdTree` against
`∏ r ∈ Finset.Ico lo hi, ∏ t ∈ Finset.Ico 1 k, (1 - X ^ (k * r + t))`. -/
theorem borweinProdTree_spec {B L k : ℕ} (hB : 1 ≤ B) (hL : 1 ≤ L) (hk : 1 ≤ k) :
    ∀ (fuel lo hi : ℕ), lo ≤ hi → 2 ^ ((hi - lo) * (k - 1)) < 2 ^ B →
      PackedValid B L (borweinProdTree B (packedMask B L) k fuel lo hi)
        (2 ^ ((hi - lo) * (k - 1))) ∧
        ∀ j < L, (packedToPoly B L (borweinProdTree B (packedMask B L) k fuel lo hi)).coeff j =
          (∏ r ∈ Finset.Ico lo hi, ∏ t ∈ Finset.Ico 1 k,
            (1 - Polynomial.X ^ (k * r + t) : ℤ[X])).coeff j := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlo hbound
    have hsr := stepRangeR_spec (B := B) (L := L) hk (hi - lo) lo 1
      (by simpa using hbound) (packedValid_one_zero hB hL)
    refine ⟨by simpa [borweinProdTree] using hsr.1, fun j hj ↦ ?_⟩
    rw [borweinProdTree, hsr.2 j hj, packedToPoly_one_zero B L hB hL, mul_one,
      Nat.add_sub_cancel' hlo]
  | succ fuel ih =>
    intro lo hi hlo hbound
    rw [borweinProdTree]
    split_ifs with hle
    · have hsr := stepRangeR_spec (B := B) (L := L) hk (hi - lo) lo 1
        (by simpa using hbound) (packedValid_one_zero hB hL)
      refine ⟨by simpa using hsr.1, fun j hj ↦ ?_⟩
      rw [hsr.2 j hj, packedToPoly_one_zero B L hB hL, mul_one, Nat.add_sub_cancel' hlo]
    · set mid := (lo + hi) / 2
      have hlm : lo ≤ mid := by omega
      have hmh : mid ≤ hi := by omega
      have h1 : 2 ^ ((mid - lo) * (k - 1)) < 2 ^ B :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
          hbound
      have h2 : 2 ^ ((hi - mid) * (k - 1)) < 2 ^ B :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
          hbound
      have ih1 := ih lo mid hlm h1
      have ih2 := ih mid hi hmh h2
      have hmul_b : 2 ^ ((mid - lo) * (k - 1)) * 2 ^ ((hi - mid) * (k - 1)) < 2 ^ B := by
        rw [← pow_add, ← Nat.add_mul, show (mid - lo) + (hi - mid) = hi - lo by omega]
        exact hbound
      have hm := mulPacked_spec hmul_b ih1.1 ih2.1
      refine ⟨packedValid_mono hm.1 (by
        rw [← pow_add, ← Nat.add_mul, show (mid - lo) + (hi - mid) = hi - lo by omega]),
        fun j hj ↦ ?_⟩
      rw [hm.2 j hj]
      have hprod : ∏ r ∈ Finset.Ico lo hi, ∏ t ∈ Finset.Ico 1 k,
            (1 - Polynomial.X ^ (k * r + t) : ℤ[X]) =
          (∏ r ∈ Finset.Ico lo mid, ∏ t ∈ Finset.Ico 1 k,
            (1 - Polynomial.X ^ (k * r + t) : ℤ[X])) *
          (∏ r ∈ Finset.Ico mid hi, ∏ t ∈ Finset.Ico 1 k,
            (1 - Polynomial.X ^ (k * r + t) : ℤ[X])) :=
        (Finset.prod_Ico_consecutive _ hlm hmh).symm
      rw [hprod]
      exact coeff_mul_eq_of_eq_lt ih1.2 ih2.2 j hj

/-- Lift `PackedValid` from `L₁` lanes to `L₂ ≥ L₁` lanes with identical `L₁`-norm bound. -/
theorem packedValid_lift {B L₁ L₂ M : ℕ} (hL : L₁ ≤ L₂) {pn : ℕ × ℕ}
    (h : PackedValid B L₁ pn M) : PackedValid B L₂ pn M := by
  rcases h with ⟨h1, h2, hsum⟩
  have hpow : 2 ^ (L₁ * B) ≤ 2 ^ (L₂ * B) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right B hL)
  have hslot_zero : ∀ x, x < 2 ^ (L₁ * B) → ∀ j, L₁ ≤ j → packedSlot B x j = 0 := by
    intro x hx j hj
    have hxj : x < 2 ^ (j * B) :=
      hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right B hj))
    rw [packedSlot_def, Nat.div_eq_of_lt hxj, Nat.zero_mod]
  have hs1 : ∑ j ∈ Finset.range L₂, packedSlot B pn.1 j =
      ∑ j ∈ Finset.range L₁, packedSlot B pn.1 j := by
    rw [← Finset.sum_range_add_sum_Ico _ hL]
    have hz : ∑ j ∈ Finset.Ico L₁ L₂, packedSlot B pn.1 j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hslot_zero _ h1 j (Finset.mem_Ico.mp hj).1
    rw [hz, add_zero]
  have hs2 : ∑ j ∈ Finset.range L₂, packedSlot B pn.2 j =
      ∑ j ∈ Finset.range L₁, packedSlot B pn.2 j := by
    rw [← Finset.sum_range_add_sum_Ico _ hL]
    have hz : ∑ j ∈ Finset.Ico L₁ L₂, packedSlot B pn.2 j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hslot_zero _ h2 j (Finset.mem_Ico.mp hj).1
    rw [hz, add_zero]
  exact ⟨h1.trans_le hpow, h2.trans_le hpow, by rw [hs1, hs2]; exact hsum⟩

/-- Lifting the lane count from `L₁` to `L₂ ≥ L₁` preserves decoded coefficients when `pn.1, pn.2 <
2 ^ (L₁ * B)`. -/
theorem coeff_packedToPoly_lift {B L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) {pn : ℕ × ℕ}
    (h1 : pn.1 < 2 ^ (L₁ * B)) (h2 : pn.2 < 2 ^ (L₁ * B)) (j : ℕ) :
    (packedToPoly B L₂ pn).coeff j = (packedToPoly B L₁ pn).coeff j := by
  rw [coeff_packedToPoly, coeff_packedToPoly]
  split_ifs with hj2 hj1
  · rfl
  · have hge : L₁ ≤ j := not_lt.mp hj1
    have hpow : 2 ^ (L₁ * B) ≤ 2 ^ (j * B) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right B hge)
    have hs1 : packedSlot B pn.1 j = 0 := by
      rw [packedSlot_def, Nat.div_eq_of_lt (h1.trans_le hpow), Nat.zero_mod]
    have hs2 : packedSlot B pn.2 j = 0 := by
      rw [packedSlot_def, Nat.div_eq_of_lt (h2.trans_le hpow), Nat.zero_mod]
    simp [hs1, hs2]
  · omega
  · rfl

end PackedPolySpecs

end Papers.arxiv_2407_13788
