module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Allen, José J. La Luz, Guarionex Salivia, and Jonathan Hardwick, "Non-detectable Patterns
Hidden within Sequences of Bits", arXiv:2405.03587 (v1), https://arxiv.org/abs/2405.03587.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimplePolytope.GTheorem

import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector

/-!
# $f \leftrightarrow h$ Vector Conversions and Minimal-Width Bit Serialization

Formalizes Section 4 Definition 4.7 ($f$/$h$-vector conversion identities), Section 5 (*Bit
Conversions*), and Section 6 (*Algorithms* for $f \to h$ and $h \to f$ conversions) of David
Allen, José J. La Luz, Guarionex Salivia, and Jonathan Hardwick, *Non-detectable Patterns Hidden
within Sequences of Bits* (`arXiv:2405.03587v1`, `part_2_prng.tex`).

## Main declarations

- **$f \leftrightarrow h$ conversions (`namespace CombPolytope`)**:
  - `CombPolytope.fToHVector`, `CombPolytope.fToHVector_def`,
    `CombPolytope.fToHVector_eq_zero_of_gt`, `CombPolytope.fToHVector_eq_hNumber`,
    `CombPolytope.fToHVector_eq_mcmullenG`: binomial $f \to h$ conversion map, guarded to `0`
    above `n`.
  - `CombPolytope.hToFVector`, `CombPolytope.hToFVector_def`,
    `CombPolytope.hToFVector_eq_zero_of_gt`, `CombPolytope.hToFVector_hNumber_eq_augFaceCount`:
    binomial $h \to f$ conversion map, guarded to `0` above `n`.
  - `CombPolytope.hToFVector_fToHVector`, `CombPolytope.fToHVector_hToFVector`: exact two-sided
    algebraic inversion on `0, ..., n`.
  - `CombPolytope.not_printedFToH_eq_hVector_square`: concrete discrepancy witness showing the
    overwriting pseudocode in Section 6 diverges from the square's $h$-vector $(1, 2, 1)$.
- **Minimal-width big-endian bit conversions (`namespace Nat`)**:
  - `Nat.toBitsMSB`, `Nat.toBitsMSB_def`, `Nat.toBitsMSB_zero`, `Nat.toBitsMSB_ne_nil`,
    `Nat.head_toBitsMSB_of_pos`: minimal-width MSB binary encoding with leading bit `true` for all
    positive integers (no extraneous byte-boundary leading zeros).
  - `Nat.ofBitsMSB`, `Nat.ofBitsMSB_def`, `Nat.ofBitsMSB_nil`, `Nat.ofBitsMSB_cons`,
    `Nat.ofBitsMSB_append`, `Nat.ofBitsMSB_toBitsMSB`: big-endian bit decoding and exact
    round-trip theorem `ofBitsMSB (toBitsMSB n) = n`.
  - `Nat.concatBitsMSB`, `Nat.concatBitsMSB_def`, `Nat.length_concatBitsMSB`: bitwise
    concatenation of integer sequences.

## Source correspondence

- `part_2_prng.tex` (`arXiv:2405.03587v1`):
  - Section 4, Definition 4.7 (lines 527–544) & lines 682–688: `CombPolytope.fToHVector`,
    `CombPolytope.hToFVector`, `CombPolytope.fToHVector_eq_hNumber`,
    `CombPolytope.hToFVector_hNumber_eq_augFaceCount`.
  - Section 5 (`\label{bitconversions}`, lines 737–745): `Nat.toBitsMSB`,
    `Nat.head_toBitsMSB_of_pos`, `Nat.ofBitsMSB`, `Nat.ofBitsMSB_toBitsMSB`, `Nat.concatBitsMSB`,
    `Nat.length_concatBitsMSB`.
  - Section 6 (`\label{algorithms}`, lines 796–839): `CombPolytope.fToHVector`,
    `CombPolytope.hToFVector`, `CombPolytope.hToFVector_fToHVector`,
    `CombPolytope.fToHVector_hToFVector`, `CombPolytope.not_printedFToH_eq_hVector_square`.

-/

@[expose] public section

namespace Papers.arxiv_2405_03587

/-! ### 1. Exact $f \leftrightarrow h$ binomial conversions -/

namespace CombPolytope

open _root_.CombPolytope

section FHAlgorithms

private lemma coeff_X_sub_one_pow_eq' (j i : ℕ) :
    ((Polynomial.X - 1 : Polynomial ℤ) ^ j).coeff i =
      if i ≤ j then (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) else 0 := by
  rw [show (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C (-1) by
    simp [sub_eq_add_neg], (Commute.all (Polynomial.X : Polynomial ℤ) (Polynomial.C (-1))).add_pow,
    Polynomial.finsetSum_coeff]
  have hterm (k : ℕ) :
      ((Polynomial.X : Polynomial ℤ) ^ k * Polynomial.C (-1) ^ (j - k) *
        (j.choose k : Polynomial ℤ)).coeff i =
        if i = k then (-1 : ℤ) ^ (j - k) * (j.choose k : ℤ) else 0 := by
    rw [← map_pow, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_pow]
    split_ifs <;> ring
  simp_rw [hterm]
  by_cases hi : i ≤ j
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp
    · exact fun _ _ hki ↦ ite_eq_right hki.symm
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hmem
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by have := Finset.mem_range.mp hk; omega)

private lemma neg_one_pow_add_eq_sub' {i j : ℕ} (hij : i ≤ j) :
    (-1 : ℤ) ^ (i + j) = (-1 : ℤ) ^ (j - i) := by
  calc (-1 : ℤ) ^ (i + j)
      = (-1 : ℤ) ^ ((j - i) + 2 * i) := by congr 1; omega
    _ = (-1 : ℤ) ^ (j - i) * ((-1 : ℤ) ^ 2) ^ i := by rw [pow_add, pow_mul]
    _ = (-1 : ℤ) ^ (j - i) := by norm_num

/-- Dual $h$-vector computed from an augmented simplicial $f$-vector `(f_{-1}, f_0, ..., f_{n-1})`
indexed as `fAux 0 = 1`, `fAux (i + 1) = f_i`: equals
$\sum_{i = 0}^k (-1)^{k - i} \binom{n - i}{n - k} f_{i - 1}$ for `k ≤ n`, and `0` for `n < k`. -/
def fToHVector (n : ℕ) (fAux : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k ≤ n then
    ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) * ((n - i).choose (n - k) : ℤ) * fAux i
  else 0

/-- Definitional unfolding of `CombPolytope.fToHVector`. -/
theorem fToHVector_def (n : ℕ) (fAux : ℕ → ℤ) (k : ℕ) :
    fToHVector n fAux k =
      if k ≤ n then
        ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) * ((n - i).choose (n - k) : ℤ) * fAux i
      else 0 := rfl

/-- Out-of-range vanishing: `fToHVector n fAux k = 0` for `n < k`. -/
theorem fToHVector_eq_zero_of_gt (n : ℕ) (fAux : ℕ → ℤ) {k : ℕ} (hk : n < k) :
    fToHVector n fAux k = 0 := by
  rw [fToHVector_def, ite_eq_right (not_le.mpr hk)]

/-- Dual augmented $f$-vector computed from an $h$-vector `(h_0, ..., h_n)`: equals
$\sum_{q = n - j}^n \binom{q}{n - j} h_{n - q}$ for `j ≤ n` (so `j = n - k` computes
$f_{n - 1 - k} = \sum_{q = k}^n \binom{q}{k} h_{n - q}$), and `0` for `n < j`. -/
def hToFVector (n : ℕ) (h : ℕ → ℤ) (j : ℕ) : ℤ :=
  if j ≤ n then
    ∑ q ∈ Finset.Icc (n - j) n, (q.choose (n - j) : ℤ) * h (n - q)
  else 0

/-- Definitional unfolding of `CombPolytope.hToFVector`. -/
theorem hToFVector_def (n : ℕ) (h : ℕ → ℤ) (j : ℕ) :
    hToFVector n h j =
      if j ≤ n then
        ∑ q ∈ Finset.Icc (n - j) n, (q.choose (n - j) : ℤ) * h (n - q)
      else 0 := rfl

/-- Out-of-range vanishing: `hToFVector n h j = 0` for `n < j`. -/
theorem hToFVector_eq_zero_of_gt (n : ℕ) (h : ℕ → ℤ) {j : ℕ} (hj : n < j) :
    hToFVector n h j = 0 := by
  rw [hToFVector_def, ite_eq_right (not_le.mpr hj)]

/-- On any simplicial precomplex `K`, `fToHVector n (fun i ↦ K.augFaceCount i) k` agrees with
`K.hNumber n k` for all `k ≤ n`. -/
theorem fToHVector_eq_hNumber {ι : Type*} (K : PreAbstractSimplicialComplex ι)
    {n k : ℕ} (hk : k ≤ n) :
    fToHVector n (fun i ↦ (K.augFaceCount i : ℤ)) k = K.hNumber n k := by
  rw [fToHVector_def, ite_eq_left hk, PreAbstractSimplicialComplex.hNumber_eq_sum hk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← Nat.choose_symm (by omega : n - k ≤ n - i), show n - i - (n - k) = k - i by omega]

/-- On any simplicial precomplex `K`, `hToFVector n (K.hNumber n) (n - k)` recovers
`K.augFaceCount (n - k)` for all `k ≤ n`. -/
theorem hToFVector_hNumber_eq_augFaceCount {ι : Type*} (K : PreAbstractSimplicialComplex ι)
    {n k : ℕ} (hk : k ≤ n) :
    hToFVector n (K.hNumber n) (n - k) = (K.augFaceCount (n - k) : ℤ) := by
  rw [hToFVector_def, ite_eq_left (Nat.sub_le n k), Nat.sub_sub_self hk,
    PreAbstractSimplicialComplex.augFaceCount_eq_sum_hNumber (Nat.sub_le n k)]
  refine Finset.sum_bij (fun q _ ↦ n - q)
    (fun q hq ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hq; omega))
    (fun q₁ hq₁ q₂ hq₂ h ↦ by
      have := Finset.mem_Icc.mp hq₁; have := Finset.mem_Icc.mp hq₂; omega)
    (fun i hi ↦ ⟨n - i, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega),
      by have := Finset.mem_range.mp hi; omega⟩)
    (fun q hq ↦ ?_)
  have hkq := Finset.mem_Icc.mp hq
  rw [Nat.sub_sub_self hkq.2, ← Nat.choose_symm hkq.1, show q - k = n - k - (n - q) by omega]

/-- Relating `fToHVector` to `mcmullenG`: for `k ≤ n`,
`fToHVector n fAux k = mcmullenG n (fun r ↦ fAux (n - r)) (n - k)`. -/
theorem fToHVector_eq_mcmullenG (n : ℕ) (fAux : ℕ → ℤ) {k : ℕ} (hk : k ≤ n) :
    fToHVector n fAux k = mcmullenG n (fun r ↦ fAux (n - r)) (n - k) := by
  rw [fToHVector_def, ite_eq_left hk, mcmullenG_def]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.Icc (n - k) n)
    (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
    (fun r hr hnot ↦ by
      have hle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hlt : r < n - k := by
        by_contra hge; exact hnot (Finset.mem_Icc.mpr ⟨not_lt.mp hge, hle⟩)
      rw [Nat.choose_eq_zero_of_lt hlt]; simp)]
  refine Finset.sum_bij (fun r _ ↦ n - r)
    (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
    (fun r₁ hr₁ r₂ hr₂ h ↦ by
      have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
    (fun i hi ↦ ⟨n - i, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega),
      by have := Finset.mem_range.mp hi; omega⟩)
    (fun r hr ↦ ?_)
  have hrm := Finset.mem_Icc.mp hr
  have hsign : (-1 : ℤ) ^ (n - k + r) = (-1 : ℤ) ^ (k - (n - r)) := by
    rw [neg_one_pow_add_eq_sub' hrm.1]
    congr 1; omega
  rw [hsign, Nat.sub_sub_self hrm.2]

/-- Algebraic round-trip identity: `hToFVector n (fToHVector n fAux) j = fAux j` for all
$j \le n$ and any sequence `fAux : ℕ → ℤ`. -/
theorem hToFVector_fToHVector (n : ℕ) (fAux : ℕ → ℤ) {j : ℕ} (hj : j ≤ n) :
    hToFVector n (fToHVector n fAux) j = fAux j := by
  have hinv := f_eq_sum_mcmullenG n (fun r ↦ fAux (n - r)) (Nat.sub_le n j)
  rw [Nat.sub_sub_self hj] at hinv
  rw [hinv, hToFVector_def, ite_eq_left hj]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.Icc (n - j) n)
    (fun q hq ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hq; omega))
    (fun q hq hnot ↦ by
      have hle : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hlt : q < n - j := by
        by_contra hge; exact hnot (Finset.mem_Icc.mpr ⟨not_lt.mp hge, hle⟩)
      rw [Nat.choose_eq_zero_of_lt hlt]; simp)]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqm := Finset.mem_Icc.mp hq
  rw [fToHVector_eq_mcmullenG n fAux (Nat.sub_le n q), Nat.sub_sub_self hqm.2]

/-- Reverse algebraic round-trip identity: `fToHVector n (hToFVector n h) k = h k` for all
$k \le n$ and any sequence `h : ℕ → ℤ`. -/
theorem fToHVector_hToFVector (n : ℕ) (h : ℕ → ℤ) {k : ℕ} (hk : k ≤ n) :
    fToHVector n (hToFVector n h) k = h k := by
  let q : Polynomial ℤ := ∑ i ∈ Finset.range (n + 1), Polynomial.C (h (n - i)) * Polynomial.X ^ i
  let p : Polynomial ℤ := q.comp (Polynomial.X + 1)
  have hp_coeff : ∀ r ≤ n, p.coeff r = hToFVector n h (n - r) := fun r hr ↦ by
    rw [show p = q.comp (Polynomial.X + 1) from rfl,
      show q = ∑ i ∈ Finset.range (n + 1), Polynomial.C (h (n - i)) * Polynomial.X ^ i from rfl,
      Polynomial.sum_comp, Polynomial.finsetSum_coeff, hToFVector_def,
      ite_eq_left (Nat.sub_le n r), Nat.sub_sub_self hr]
    rw [← Finset.sum_subset (s₁ := Finset.Icc r n)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun i hi hnot ↦ by
        have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hlt : i < r := by
          by_contra hge; exact hnot (Finset.mem_Icc.mpr ⟨not_lt.mp hge, hle⟩)
        simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.coeff_C_mul]
        rw [add_comm (Polynomial.X : Polynomial ℤ) 1, Polynomial.coeff_one_add_X_pow,
          Nat.choose_eq_zero_of_lt hlt]; simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul]
    rw [add_comm (Polynomial.X : Polynomial ℤ) 1, Polynomial.coeff_one_add_X_pow, mul_comm]
  have hp_deg : p.natDegree ≤ n := by
    have hq_deg : q.natDegree ≤ n := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hilt : i < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hm
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (ne_of_gt hilt)]
    have h1 : (Polynomial.X + 1 : Polynomial ℤ).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le Polynomial.X 1).trans (by simp)
    exact Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul_left _ h1).trans (by simpa using hq_deg))
  have hq_inv : q = p.comp (Polynomial.X - 1) := by
    simp only [p, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.one_comp, sub_add_cancel, Polynomial.comp_X]
  have hp_sum : p = ∑ r ∈ Finset.range (n + 1),
      Polynomial.C (hToFVector n h (n - r)) * Polynomial.X ^ r := by
    ext m
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m ≤ n
    · rw [Finset.sum_eq_single m]
      · simpa using hp_coeff m hm
      · intro j _ hjm; simp [hjm.symm]
      · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hmem
    · rw [Finset.sum_eq_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp_deg (not_le.mp hm))]
      intro j hj; simp [show m ≠ j by have := Finset.mem_range.mp hj; omega]
  have hq_coeff_nk : q.coeff (n - k) = h k := by
    rw [show q = ∑ i ∈ Finset.range (n + 1), Polynomial.C (h (n - i)) * Polynomial.X ^ i from rfl,
      Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (n - k)]
    · simp [Nat.sub_sub_self hk]
    · intro j _ hjk; simp [hjk.symm]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n k))) hmem
  have hrhs : (p.comp (Polynomial.X - 1)).coeff (n - k) =
      mcmullenG n (fun r ↦ hToFVector n h (n - r)) (n - k) := by
    rw [hp_sum, Polynomial.sum_comp, Polynomial.finsetSum_coeff, mcmullenG_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul, coeff_X_sub_one_pow_eq']
    by_cases hle : n - k ≤ r
    · rw [ite_eq_left hle, neg_one_pow_add_eq_sub' hle]; ring
    · rw [ite_eq_right hle, Nat.choose_eq_zero_of_lt (not_le.mp hle)]; simp
  rw [fToHVector_eq_mcmullenG n (hToFVector n h) hk, ← hrhs, ← hq_inv, hq_coeff_nk]

/-- Concrete discrepancy witness for the non-accumulating $f \to h$ loop on the 2-dimensional
square (`cubeCombPolytope 2`, whose dual $f$-vector is `(4, 4)` and $h$-vector is `(1, 2, 1)`):
retaining only the last term $i = 1$ gives $(-1)^0 \binom{1}{1} f_0 = 4$, disagreeing with
$h_1 = 2 = \mathrm{fToHVector}\; 2\; [1, 4, 4]\; 1$. -/
theorem not_printedFToH_eq_hVector_square :
    let fAux : ℕ → ℤ := fun i ↦ match i with | 0 => 1 | 1 => 4 | 2 => 4 | _ => 0
    (-1 : ℤ) ^ (1 - 1) * ((2 - 1).choose (2 - 1) : ℤ) * fAux 1 ≠ fToHVector 2 fAux 1 := by
  decide

end FHAlgorithms

end CombPolytope

/-! ### 2. Minimal-width big-endian bit serialization -/

namespace Nat

section BitConversion

private lemma bits_ne_nil_of_ne_zero {n : ℕ} (hn : n ≠ 0) : _root_.Nat.bits n ≠ [] := by
  induction n using _root_.Nat.binaryRec with
  | zero => exact absurd rfl hn
  | bit b m _ =>
    by_cases hm : m = 0
    · subst hm
      cases b with
      | false => simp at hn
      | true => simp [_root_.Nat.bits]
    · rw [_root_.Nat.bits_append_bit m b (fun h ↦ absurd h hm)]
      exact List.cons_ne_nil _ _

/-- Minimal-width big-endian binary representation of a natural number:
`0 ↦ [false]`, and for `n > 0` the list of bits from most-significant `true` bit down to LSB,
with no leading zero padding. -/
def toBitsMSB (n : ℕ) : List Bool :=
  if n = 0 then [false] else (_root_.Nat.bits n).reverse

/-- Definitional unfolding of `Nat.toBitsMSB`. -/
theorem toBitsMSB_def (n : ℕ) :
    toBitsMSB n = if n = 0 then [false] else (_root_.Nat.bits n).reverse := rfl

/-- `toBitsMSB 0 = [false]`. -/
@[simp, grind =]
theorem toBitsMSB_zero : toBitsMSB 0 = [false] := rfl

/-- For every `n : ℕ`, `toBitsMSB n` is nonempty. -/
theorem toBitsMSB_ne_nil (n : ℕ) : toBitsMSB n ≠ [] := by
  rw [toBitsMSB_def]
  split_ifs with h0
  · simp
  · simp [bits_ne_nil_of_ne_zero h0]

private lemma getLast_bits_eq_true : ∀ (n : ℕ) (hn : n ≠ 0),
    (_root_.Nat.bits n).getLast (bits_ne_nil_of_ne_zero hn) = true := by
  intro n
  induction n using _root_.Nat.binaryRec with
  | zero => intro h; exact absurd rfl h
  | bit b m ih =>
    intro hbm
    by_cases hm : m = 0
    · subst hm
      cases b with
      | false => simp at hbm
      | true => simp [_root_.Nat.bits]
    · have hcons : (_root_.Nat.bit b m).bits = b :: m.bits :=
        _root_.Nat.bits_append_bit m b (fun h ↦ absurd h hm)
      have hne_m : m.bits ≠ [] := bits_ne_nil_of_ne_zero hm
      have hlast_eq : (_root_.Nat.bit b m).bits.getLast (bits_ne_nil_of_ne_zero hbm) =
          (b :: m.bits).getLast (List.cons_ne_nil b m.bits) := by
        congr 1
      rw [hlast_eq, List.getLast_cons hne_m]
      exact ih hm

/-- Every positive integer `n > 0` has leading bit `true` in `toBitsMSB n` (no extraneous leading
zero bits). -/
theorem head_toBitsMSB_of_pos {n : ℕ} (hn : 0 < n) :
    (toBitsMSB n).head (toBitsMSB_ne_nil n) = true := by
  have hne0 : n ≠ 0 := _root_.Nat.ne_of_gt hn
  have hEq : toBitsMSB n = (_root_.Nat.bits n).reverse := by simp [toBitsMSB_def, hne0]
  have hhead_eq : (toBitsMSB n).head (toBitsMSB_ne_nil n) =
      (_root_.Nat.bits n).reverse.head (by simp [bits_ne_nil_of_ne_zero hne0]) := by
    congr 1
  rw [hhead_eq, List.head_reverse]
  exact getLast_bits_eq_true n hne0

/-- Evaluating a big-endian bit list `bs : List Bool` as a natural number via Horner's rule. -/
def ofBitsMSB (bs : List Bool) : ℕ :=
  bs.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0

/-- Definitional unfolding of `Nat.ofBitsMSB`. -/
theorem ofBitsMSB_def (bs : List Bool) :
    ofBitsMSB bs = bs.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 0 := rfl

/-- Evaluating the empty bit list yields `0`. -/
@[simp, grind =]
theorem ofBitsMSB_nil : ofBitsMSB [] = 0 := rfl

/-- Appending a single least-significant bit `b` shifts by `2` and adds `b`. -/
@[simp, grind =]
theorem ofBitsMSB_concat (bs : List Bool) (b : Bool) :
    ofBitsMSB (bs ++ [b]) = 2 * ofBitsMSB bs + if b then 1 else 0 := by
  simp [ofBitsMSB_def]

private lemma foldl_bits_shift (bs : List Bool) (acc : ℕ) :
    bs.foldl (fun a b ↦ 2 * a + if b then 1 else 0) acc =
      acc * 2 ^ bs.length + ofBitsMSB bs := by
  induction bs generalizing acc with
  | nil => simp [ofBitsMSB_def]
  | cons b tl ih =>
    simp only [List.foldl_cons, List.length_cons, ofBitsMSB_def]
    rw [ih (2 * acc + if b then 1 else 0), ih (2 * 0 + if b then 1 else 0)]
    simp only [ofBitsMSB_def, mul_zero, zero_add, pow_succ]
    ring

/-- Leading-bit expansion: `ofBitsMSB (b :: bs) = (if b then 1 else 0) * 2 ^ bs.length +
ofBitsMSB bs`. -/
@[simp, grind =]
theorem ofBitsMSB_cons (b : Bool) (bs : List Bool) :
    ofBitsMSB (b :: bs) = (if b then 1 else 0) * 2 ^ bs.length + ofBitsMSB bs := by
  simpa [ofBitsMSB_def] using foldl_bits_shift bs (if b then 1 else 0)

/-- Concatenation formula for `ofBitsMSB`:
`ofBitsMSB (bs₁ ++ bs₂) = ofBitsMSB bs₁ * 2 ^ bs₂.length + ofBitsMSB bs₂`. -/
theorem ofBitsMSB_append (bs₁ bs₂ : List Bool) :
    ofBitsMSB (bs₁ ++ bs₂) = ofBitsMSB bs₁ * 2 ^ bs₂.length + ofBitsMSB bs₂ := by
  rw [ofBitsMSB_def, List.foldl_append, ← ofBitsMSB_def, foldl_bits_shift]

private lemma ofBitsMSB_reverse_bits (n : ℕ) : ofBitsMSB (_root_.Nat.bits n).reverse = n := by
  induction n using _root_.Nat.binaryRec with
  | zero => simp [_root_.Nat.bits]
  | bit b m ih =>
    by_cases hm : m = 0
    · subst hm
      cases b with
      | false => simp [_root_.Nat.bits]
      | true => simp [_root_.Nat.bits]
    · rw [_root_.Nat.bits_append_bit m b (fun h ↦ absurd h hm), List.reverse_cons,
        ofBitsMSB_concat, ih]
      cases b <;> simp [_root_.Nat.bit]

/-- Exact binary round-trip: decoding `toBitsMSB n` recovers `n` for every `n : ℕ`. -/
@[simp, grind =]
theorem ofBitsMSB_toBitsMSB (n : ℕ) : ofBitsMSB (toBitsMSB n) = n := by
  rw [toBitsMSB_def]
  split_ifs with h0
  · subst h0; decide
  · exact ofBitsMSB_reverse_bits n

/-- Bitwise concatenation of the minimal-width binary representations of a sequence of integers. -/
def concatBitsMSB (xs : List ℕ) : List Bool :=
  xs.flatMap toBitsMSB

/-- Definitional unfolding of `Nat.concatBitsMSB`. -/
theorem concatBitsMSB_def (xs : List ℕ) : concatBitsMSB xs = xs.flatMap toBitsMSB := rfl

/-- Concatenating `toBitsMSB` preserves exact total bit length. -/
theorem length_concatBitsMSB (xs : List ℕ) :
    (concatBitsMSB xs).length = (xs.map (fun n ↦ (toBitsMSB n).length)).sum := by
  simp [concatBitsMSB_def, List.length_flatMap]

end BitConversion

end Nat

end Papers.arxiv_2405_03587
