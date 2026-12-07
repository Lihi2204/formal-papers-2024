module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alex Kalbach, Ted Chinburg,
"LLL Algorithm for Lattice Basis Reduction", arXiv:2410.22196 (v2),
https://arxiv.org/abs/2410.22196v2. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2410_22196.BasisDeterminant
public import Papers.arxiv_2410_22196.Defs

/-!
# Size Decrement, Bit-Length Arithmetic, and Rational Denominator Clearing

Integrality and positivity of the prefix-determinant size function `S(B)` on integer bases,
adjacent-swap size decrease when the Lovász ordering condition fails, logarithmic upper bounds on
swap counts, binary bit-length bounds on vector norms and `S(B)` for `c`-bit integer bases, and the
denominator-clearing least-common-multiple construction scaling `c`-bit rational bases to integer
bases from Section 4 of Alex Kalbach and Ted Chinburg, *LLL Algorithm for Lattice Basis Reduction*
(`arXiv:2410.22196v2`).

## Main declarations

- **Integrality and positivity of `S(B)` on integer bases**:
  `Papers.arxiv_2410_22196.IsIntBasis.exists_pos_nat_basisSize`,
  `Papers.arxiv_2410_22196.IsIntBasis.one_le_basisSize`.
- **Adjacent-swap size ratio, strict size decrease, and logarithmic swap bound**:
  `Papers.arxiv_2410_22196.basisSize_swap_eq_mul_ratio`,
  `Papers.arxiv_2410_22196.basisSize_swap_div_eq_ratio`,
  `Papers.arxiv_2410_22196.basisSize_swap_lt_mul`,
  `Papers.arxiv_2410_22196.swaps_lt_log_basisSize`.
- **Binary bit-length arithmetic and `c`-bit integer basis bounds**:
  `Papers.arxiv_2410_22196.natBitLen`, `Papers.arxiv_2410_22196.natBitLen_le_iff_lt_two_pow`,
  `Papers.arxiv_2410_22196.natBitLen_mul_le`, `Papers.arxiv_2410_22196.natBitLen_add_le`,
  `Papers.arxiv_2410_22196.IsBitBoundedInt`,
  `Papers.arxiv_2410_22196.norm_sq_lt_two_pow_of_isBitBoundedInt`,
  `Papers.arxiv_2410_22196.norm_lt_two_pow_of_isBitBoundedInt`,
  `Papers.arxiv_2410_22196.basisSize_le_two_pow_of_isBitBoundedInt`,
  `Papers.arxiv_2410_22196.logb_basisSize_le_of_isBitBoundedInt`,
  `Papers.arxiv_2410_22196.swaps_lt_of_isBitBoundedInt`.
- **Denominator-clearing LCM construction for `c`-bit rational bases**:
  `Papers.arxiv_2410_22196.IsBitBoundedRat`, `Papers.arxiv_2410_22196.ratBasisDenomLCM`,
  `Papers.arxiv_2410_22196.ratBasisDenomLCM_lt_two_pow_of_isBitBoundedRat`,
  `Papers.arxiv_2410_22196.natBitLen_ratBasisDenomLCM_le_of_isBitBoundedRat`,
  `Papers.arxiv_2410_22196.ratBasisClearedEntry`,
  `Papers.arxiv_2410_22196.isIntBasis_ratBasisDenomLCM_smul_of_eq`,
  `Papers.arxiv_2410_22196.isBitBoundedInt_ratBasisDenomLCM_smul_of_eq`,
  `Papers.arxiv_2410_22196.logb_basisSize_ratBasisDenomLCM_smul_le`,
  `Papers.arxiv_2410_22196.isIntBasis_ratBasisDenomLCM_smul_of_mem_latticeOf`,
  `Papers.arxiv_2410_22196.exists_int_div_ratBasisDenomLCM_of_mem_latticeOf`.

## Source correspondence

Corresponds to Section 4 of `main.tex` (`arXiv:2410.22196v2`):
- Section 4, Lemma 4.4 (`main.tex:525-531`):
  `Papers.arxiv_2410_22196.IsIntBasis.exists_pos_nat_basisSize`,
  `Papers.arxiv_2410_22196.IsIntBasis.one_le_basisSize`.
- Section 4, Lemma 4.6 and logarithmic swap bound (`main.tex:542-574`):
  `Papers.arxiv_2410_22196.basisSize_swap_div_eq_ratio`,
  `Papers.arxiv_2410_22196.basisSize_swap_lt_mul`,
  `Papers.arxiv_2410_22196.swaps_lt_log_basisSize`.
- Section 4, bit-length arithmetic and `c`-bit integer basis bounds (`main.tex:598-602`):
  `Papers.arxiv_2410_22196.natBitLen`, `Papers.arxiv_2410_22196.natBitLen_mul_le`,
  `Papers.arxiv_2410_22196.natBitLen_add_le`, `Papers.arxiv_2410_22196.IsBitBoundedInt`,
  `Papers.arxiv_2410_22196.norm_sq_lt_two_pow_of_isBitBoundedInt`,
  `Papers.arxiv_2410_22196.basisSize_le_two_pow_of_isBitBoundedInt`,
  `Papers.arxiv_2410_22196.swaps_lt_of_isBitBoundedInt`.
- Section 4, rational denominator clearing and bit bounds (`main.tex:610-636`):
  `Papers.arxiv_2410_22196.IsBitBoundedRat`, `Papers.arxiv_2410_22196.ratBasisDenomLCM`,
  `Papers.arxiv_2410_22196.natBitLen_ratBasisDenomLCM_le_of_isBitBoundedRat`,
  `Papers.arxiv_2410_22196.isBitBoundedInt_ratBasisDenomLCM_smul_of_eq`,
  `Papers.arxiv_2410_22196.logb_basisSize_ratBasisDenomLCM_smul_le`,
  `Papers.arxiv_2410_22196.exists_int_div_ratBasisDenomLCM_of_mem_latticeOf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_22196

open ZLattice

/-! ## Integrality and Positivity of `S(B)` on Integer Bases -/

section IntBasisSize

/-- For every `ℝ`-linearly independent integer-coordinate basis `B : Fin n → EuclideanSpace ℝ
(Fin k)`, the size `basisSize B` equals a strictly positive natural number cast to `ℝ`. -/
theorem IsIntBasis.exists_pos_nat_basisSize {n k : ℕ} {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hInt : IsIntBasis B) (hB : LinearIndependent ℝ B) :
    ∃ m : ℕ, 0 < m ∧ basisSize B = (m : ℝ) := by
  obtain ⟨M, rfl⟩ := exists_intMatrix_of_isIntBasis hInt
  exact ⟨M.lllPotential, M.lllPotential_pos hB, basisSize_colVec_eq_lllPotential M hB⟩

/-- Every `ℝ`-linearly independent integer-coordinate basis `B : Fin n → EuclideanSpace ℝ (Fin k)`
satisfies `1 ≤ basisSize B`. -/
theorem IsIntBasis.one_le_basisSize {n k : ℕ} {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hInt : IsIntBasis B) (hB : LinearIndependent ℝ B) : 1 ≤ basisSize B := by
  obtain ⟨m, hm, heq⟩ := hInt.exists_pos_nat_basisSize hB
  rw [heq]
  exact_mod_cast hm

end IntBasisSize

/-! ## Adjacent-Swap Size Decrease and Logarithmic Swap-Count Bound -/

section SwapSizeDecrease

private lemma gsoVec_eq_of_image_Iio_eq' {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B B' : Fin d → E} {s : Fin d}
    (himg : B' '' Set.Iio s = B '' Set.Iio s) (hs : B' s = B s) :
    gsoVec B' s = gsoVec B s := by
  have hspan_gso : ∀ b : Fin d → E,
      Submodule.span ℝ (gsoVec b '' Set.Iio s) = Submodule.span ℝ (b '' Set.Iio s) := fun b ↦ by
    rw [show gsoVec b = InnerProductSpace.gramSchmidt ℝ b from funext (gsoVec_def b)]
    exact InnerProductSpace.span_gramSchmidt_Iio ℝ b s
  have hsub : ∀ b : Fin d → E, b s - gsoVec b s ∈ Submodule.span ℝ (b '' Set.Iio s) := fun b ↦ by
    rw [← hspan_gso b, show b s - gsoVec b s = ∑ j ∈ Finset.Iio s, gsoMu b s j • gsoVec b j by
      rw [eq_gsoVec_add_sum b s, add_sub_cancel_left]]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  have hspan : Submodule.span ℝ (B' '' Set.Iio s) = Submodule.span ℝ (B '' Set.Iio s) := by
    rw [himg]
  have hmem : gsoVec B s - gsoVec B' s ∈ Submodule.span ℝ (B '' Set.Iio s) := by
    rw [show gsoVec B s - gsoVec B' s = (B' s - gsoVec B' s) - (B s - gsoVec B s) by rw [hs]; abel]
    exact Submodule.sub_mem _ (hspan ▸ hsub B') (hsub B)
  have horth : ∀ {b : Fin d → E} {w : E},
      w ∈ Submodule.span ℝ (b '' Set.Iio s) → inner ℝ w (gsoVec b s) = 0 := by
    intro b w hw
    rw [← hspan_gso b] at hw
    induction hw using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨j, hj, rfl⟩; exact gsoVec_orthogonal b hj.ne
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]
  have hzero : inner ℝ (gsoVec B s - gsoVec B' s) (gsoVec B s - gsoVec B' s) = 0 := by
    rw [inner_sub_right, horth hmem, horth (hspan.symm ▸ hmem), sub_self]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hzero)).symm

private lemma gsoVec_swap_of_ne_pair {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (B : Fin d → E) {r : Fin d} (hr : r.1 + 1 < d)
    {s : Fin d} (hsr : s ≠ r) (hsr1 : s ≠ ⟨r.1 + 1, hr⟩) :
    gsoVec (B ∘ Equiv.swap r ⟨r.1 + 1, hr⟩) s = gsoVec B s := by
  let r₁ : Fin d := ⟨r.1 + 1, hr⟩
  let σ := Equiv.swap r r₁
  have hmem : ∀ j : Fin d, j < s → σ j < s := fun j hj ↦ by
    by_cases hjr : j = r
    · subst hjr
      have hne : s.1 ≠ j.1 + 1 := fun h ↦ hsr1 (Fin.ext h)
      have hjs : j.1 < s.1 := hj
      dsimp only [σ, r₁]
      rw [Equiv.swap_apply_left, Fin.lt_def]
      change j.1 + 1 < s.1
      omega
    · by_cases hjr1 : j = r₁
      · subst hjr1
        have hjs : r.1 + 1 < s.1 := hj
        dsimp only [σ]
        rw [Equiv.swap_apply_right, Fin.lt_def]
        omega
      · dsimp only [σ]
        rw [Equiv.swap_apply_of_ne_of_ne hjr hjr1]
        exact hj
  refine gsoVec_eq_of_image_Iio_eq' (Set.Subset.antisymm ?_ ?_) (show B (σ s) = B s by
    dsimp only [σ]; rw [Equiv.swap_apply_of_ne_of_ne hsr hsr1])
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨σ j, hmem j hj, rfl⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨σ j, hmem j hj, by dsimp only [Function.comp, σ]; rw [Equiv.swap_apply_self]⟩

/-- Swapping adjacent vectors `B r` and `B ⟨r + 1, hr⟩` in a linearly independent family `B` leaves
all prefix Gram determinants `i ≠ r` unchanged and scales the `r`-th prefix determinant by the
Pythagorean ratio `(‖gsoVec B (r + 1)‖² + gsoMu B (r + 1) r ^ 2 * ‖gsoVec B r‖²) / ‖gsoVec B r‖²`.
-/
theorem basisSize_swap_eq_mul_ratio {n k : ℕ} {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hB : LinearIndependent ℝ B) {r : Fin n} (hr : r.1 + 1 < n) :
    basisSize (B ∘ Equiv.swap r ⟨r.1 + 1, hr⟩) * ‖gsoVec B r‖ ^ 2 =
      basisSize B *
        (‖gsoVec B ⟨r.1 + 1, hr⟩‖ ^ 2 + gsoMu B ⟨r.1 + 1, hr⟩ r ^ 2 * ‖gsoVec B r‖ ^ 2) := by
  let r₁ : Fin n := ⟨r.1 + 1, hr⟩
  let B' := B ∘ Equiv.swap r r₁
  have hprefix_eq : ∀ i : Fin n, i ≠ r →
      ∏ j : Fin (i.1 + 1), ‖gsoVec B' (Fin.castLE (Nat.succ_le_of_lt i.2) j)‖ ^ 2 =
      ∏ j : Fin (i.1 + 1), ‖gsoVec B (Fin.castLE (Nat.succ_le_of_lt i.2) j)‖ ^ 2 := by
    intro i hir
    rcases lt_or_gt_of_ne hir with hlt | hgt
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hjr : j.1 < r.1 := Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt hlt)
      rw [gsoVec_swap_of_ne_pair B hr (Fin.ne_of_val_ne (by dsimp; omega))
        (Fin.ne_of_val_ne (by dsimp; omega))]
    · let j₀ : Fin (i.1 + 1) := ⟨r.1, by have : r.1 < i.1 := hgt; omega⟩
      let j₁ : Fin (i.1 + 1) := ⟨r.1 + 1, by have : r.1 < i.1 := hgt; omega⟩
      have hj01 : j₀ ≠ j₁ := Fin.ne_of_val_ne (by dsimp [j₀, j₁]; omega)
      have hpair : ∀ f : Fin n → ℝ,
          ∏ j : Fin (i.1 + 1), f (Fin.castLE (Nat.succ_le_of_lt i.2) j) =
            (f r * f r₁) * ∏ j ∈ (Finset.univ.erase j₀).erase j₁,
              f (Fin.castLE (Nat.succ_le_of_lt i.2) j) := fun f ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase (Finset.univ.erase j₀) _
            (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j₁⟩), ← mul_assoc]
        rfl
      rw [hpair (fun x ↦ ‖gsoVec B' x‖ ^ 2), hpair (fun x ↦ ‖gsoVec B x‖ ^ 2)]
      congr 1
      · exact gsoVec_swap_prod_norm_sq B hr hB
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_ne1 : j.1 ≠ r.1 + 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hj_ne0 : j.1 ≠ r.1 := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
        rw [gsoVec_swap_of_ne_pair B hr (Fin.ne_of_val_ne hj_ne0) (Fin.ne_of_val_ne hj_ne1)]
  let last : Fin (r.1 + 1) := ⟨r.1, Nat.lt_succ_self r.1⟩
  have hlast_cast : Fin.castLE (Nat.succ_le_of_lt r.2) last = r := Fin.ext rfl
  have hprev_eq :
      ∏ j ∈ Finset.univ.erase last, ‖gsoVec B' (Fin.castLE (Nat.succ_le_of_lt r.2) j)‖ ^ 2 =
      ∏ j ∈ Finset.univ.erase last, ‖gsoVec B (Fin.castLE (Nat.succ_le_of_lt r.2) j)‖ ^ 2 :=
    Finset.prod_congr rfl fun j hj ↦ by
      have hj_ne : j.1 ≠ r.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hj_lt : j.1 < r.1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) hj_ne
      rw [gsoVec_swap_of_ne_pair B hr (Fin.ne_of_val_ne hj_ne)
        (Fin.ne_of_val_ne (by dsimp; omega))]
  rw [basisSize_eq_prod_prod_gsoVec_norm_sq B', basisSize_eq_prod_prod_gsoVec_norm_sq B,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    Finset.prod_congr rfl fun i hi ↦ hprefix_eq i (Finset.mem_erase.mp hi).1,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last),
    hlast_cast, hprev_eq, gsoVec_swap_norm_sq_left B hr]
  ring

/-- Quotient form of the adjacent-swap size identity for a linearly independent family `B`. -/
theorem basisSize_swap_div_eq_ratio {n k : ℕ} {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hB : LinearIndependent ℝ B) {r : Fin n} (hr : r.1 + 1 < n) :
    basisSize (B ∘ Equiv.swap r ⟨r.1 + 1, hr⟩) / basisSize B =
      (‖gsoVec B ⟨r.1 + 1, hr⟩‖ ^ 2 + gsoMu B ⟨r.1 + 1, hr⟩ r ^ 2 * ‖gsoVec B r‖ ^ 2) /
        ‖gsoVec B r‖ ^ 2 := by
  rw [div_eq_div_iff (basisSize_pos hB).ne' (gsoVec_norm_sq_pos hB r).ne']
  exact (basisSize_swap_eq_mul_ratio hB hr).trans (mul_comm _ _)

/-- When the Lovász ordering condition fails at an adjacent pair `(r, r + 1)` with parameter `δ`,
swapping `B r` and `B ⟨r + 1, hr⟩` strictly decreases `basisSize` below `δ * basisSize B`. -/
theorem basisSize_swap_lt_mul {n k : ℕ} {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hB : LinearIndependent ℝ B) {δ : ℝ} {r : Fin n} (hr : r.1 + 1 < n)
    (hfail : ‖gsoVec B ⟨r.1 + 1, hr⟩‖ ^ 2 < (δ - gsoMu B ⟨r.1 + 1, hr⟩ r ^ 2) * ‖gsoVec B r‖ ^ 2) :
    basisSize (B ∘ Equiv.swap r ⟨r.1 + 1, hr⟩) < δ * basisSize B := by
  have hsum : ‖gsoVec B ⟨r.1 + 1, hr⟩‖ ^ 2 + gsoMu B ⟨r.1 + 1, hr⟩ r ^ 2 * ‖gsoVec B r‖ ^ 2 <
      δ * ‖gsoVec B r‖ ^ 2 := by linarith
  have hmul := mul_lt_mul_of_pos_left hsum (basisSize_pos hB)
  rw [← basisSize_swap_eq_mul_ratio hB hr,
    show basisSize B * (δ * ‖gsoVec B r‖ ^ 2) = (δ * basisSize B) * ‖gsoVec B r‖ ^ 2 by ring]
    at hmul
  exact lt_of_mul_lt_mul_right hmul (gsoVec_norm_sq_pos hB r).le

private lemma swaps_lt_log_basisSize_of_one_le {δ S₀ S_s : ℝ} {s : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (h1 : 1 ≤ S_s) (hpow : S_s < δ ^ s * S₀) :
    (s : ℝ) < Real.logb (1 / δ) S₀ := by
  have hδs : 0 < δ ^ s := pow_pos hδ0 s
  have hdiv : 1 / δ ^ s < S₀ := (div_lt_iff₀' hδs).mpr (h1.trans_lt hpow)
  have hS₀ : 0 < S₀ := (div_pos zero_lt_one hδs).trans hdiv
  rw [Real.lt_logb_iff_rpow_lt ((one_lt_div hδ0).mpr hδ1) hS₀, Real.rpow_natCast, one_div_pow]
  exact hdiv

/-- If an integer-coordinate linearly independent basis `B_s` obtained after `s` swaps from `B₀`
satisfies `basisSize B_s < δ ^ s * basisSize B₀` for `0 < δ < 1`, then
`s < Real.logb (1 / δ) (basisSize B₀)`. -/
theorem swaps_lt_log_basisSize {n k : ℕ} {B₀ B_s : Fin n → EuclideanSpace ℝ (Fin k)}
    (hInt : IsIntBasis B_s) (hB_s : LinearIndependent ℝ B_s) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {s : ℕ} (hpow : basisSize B_s < δ ^ s * basisSize B₀) :
    (s : ℝ) < Real.logb (1 / δ) (basisSize B₀) :=
  swaps_lt_log_basisSize_of_one_le hδ0 hδ1 (hInt.one_le_basisSize hB_s) hpow

end SwapSizeDecrease

/-! ## Binary Bit-Length Arithmetic and `c`-Bit Integer Basis Bounds -/

section BitBoundedInt

/-- Binary bit-length of a natural number `m`: `0` has `0` bits and a positive `m` has
`⌊log₂ m⌋ + 1` bits. -/
def natBitLen (m : ℕ) : ℕ := if m = 0 then 0 else Nat.log 2 m + 1

/-- Definitional unfolding of `natBitLen`. -/
theorem natBitLen_def (m : ℕ) : natBitLen m = if m = 0 then 0 else Nat.log 2 m + 1 := rfl

@[simp]
theorem natBitLen_zero : natBitLen 0 = 0 := rfl

/-- A natural number `m` has binary bit-length at most `c` if and only if `m < 2 ^ c`. -/
@[simp, grind =]
theorem natBitLen_le_iff_lt_two_pow (m c : ℕ) : natBitLen m ≤ c ↔ m < 2 ^ c := by
  by_cases hm : m = 0
  · subst hm
    simp only [natBitLen_zero, zero_le, true_iff]
    exact Nat.two_pow_pos c
  · simp only [natBitLen_def, hm, ↓reduceIte, Nat.succ_le_iff]
    exact Nat.log_lt_iff_lt_pow (by decide) hm

/-- If `a < 2 ^ c₁` and `b < 2 ^ c₂`, then their product satisfies `a * b < 2 ^ (c₁ + c₂)`. -/
theorem mul_lt_two_pow {a b c₁ c₂ : ℕ} (ha : a < 2 ^ c₁) (hb : b < 2 ^ c₂) :
    a * b < 2 ^ (c₁ + c₂) := by
  rw [pow_add]
  exact Nat.mul_lt_mul'' ha hb

/-- The binary bit-length of a product is at most the sum of the binary bit-lengths of its factors.
-/
theorem natBitLen_mul_le (a b : ℕ) : natBitLen (a * b) ≤ natBitLen a + natBitLen b :=
  (natBitLen_le_iff_lt_two_pow _ _).mpr <|
    mul_lt_two_pow ((natBitLen_le_iff_lt_two_pow a _).mp le_rfl)
      ((natBitLen_le_iff_lt_two_pow b _).mp le_rfl)

/-- Adding two natural numbers strictly below `2 ^ c` yields a sum strictly below `2 ^ (c + 1)`. -/
theorem add_lt_two_pow_succ {a b c : ℕ} (ha : a < 2 ^ c) (hb : b < 2 ^ c) :
    a + b < 2 ^ (c + 1) := by
  rw [pow_succ]
  omega

/-- Adding two natural numbers produces a sum whose binary bit-length exceeds the maximum of the
addends' bit-lengths by at most `1`. -/
theorem natBitLen_add_le (a b : ℕ) :
    natBitLen (a + b) ≤ max (natBitLen a) (natBitLen b) + 1 := by
  rw [natBitLen_le_iff_lt_two_pow]
  exact add_lt_two_pow_succ ((natBitLen_le_iff_lt_two_pow a _).mp (le_max_left _ _))
    ((natBitLen_le_iff_lt_two_pow b _).mp (le_max_right _ _))

/-- An indexed family `B : Fin n → EuclideanSpace ℝ (Fin k)` is a `c`-bit integer basis if every
coordinate of every vector is an integer `z` with `z.natAbs < 2 ^ c`. -/
def IsBitBoundedInt {n k : ℕ} (c : ℕ) (B : Fin n → EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ (j : Fin n) (r : Fin k), ∃ z : ℤ, B j r = (z : ℝ) ∧ z.natAbs < 2 ^ c

/-- Definitional unfolding of `IsBitBoundedInt`. -/
theorem isBitBoundedInt_def {n k : ℕ} (c : ℕ) (B : Fin n → EuclideanSpace ℝ (Fin k)) :
    IsBitBoundedInt c B =
      ∀ (j : Fin n) (r : Fin k), ∃ z : ℤ, B j r = (z : ℝ) ∧ z.natAbs < 2 ^ c := rfl

@[simp, grind =]
theorem isBitBoundedInt_iff {n k : ℕ} (c : ℕ) (B : Fin n → EuclideanSpace ℝ (Fin k)) :
    IsBitBoundedInt c B ↔
      ∀ (j : Fin n) (r : Fin k), ∃ z : ℤ, B j r = (z : ℝ) ∧ z.natAbs < 2 ^ c := Iff.rfl

/-- Equivalence between `IsBitBoundedInt c B` and each integer coordinate having `natBitLen ≤ c`. -/
theorem isBitBoundedInt_iff_natBitLen {n k : ℕ} (c : ℕ) (B : Fin n → EuclideanSpace ℝ (Fin k)) :
    IsBitBoundedInt c B ↔
      ∀ (j : Fin n) (r : Fin k), ∃ z : ℤ, B j r = (z : ℝ) ∧ natBitLen z.natAbs ≤ c := by
  simp only [isBitBoundedInt_iff, natBitLen_le_iff_lt_two_pow]

/-- Every `c`-bit integer family `IsBitBoundedInt c B` is an integer-coordinate family `IsIntBasis`.
-/
theorem IsBitBoundedInt.isIntBasis {n k c : ℕ} {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hB : IsBitBoundedInt c B) : IsIntBasis B :=
  fun j r ↦ let ⟨z, hz, _⟩ := hB j r; ⟨z, hz⟩

private lemma sum_fin_lt_two_pow : ∀ (d m : ℕ) (f : Fin (d + 1) → ℕ),
    (∀ r : Fin (d + 1), f r < 2 ^ m) → ∑ r : Fin (d + 1), f r < 2 ^ (m + d)
  | 0, m, f, hf => by simpa using hf 0
  | d + 1, m, f, hf => by
    rw [Fin.sum_univ_castSucc, show m + (d + 1) = (m + d) + 1 by omega]
    exact add_lt_two_pow_succ (sum_fin_lt_two_pow d m (fun r ↦ f r.castSucc) fun r ↦ hf r.castSucc)
      ((hf (Fin.last (d + 1))).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m d)))

/-- For a `c`-bit integer family `B : Fin n → EuclideanSpace ℝ (Fin k)` in ambient dimension
`1 ≤ k`, every vector satisfies `‖B j‖ ^ 2 < 2 ^ (2 * c + k - 1)`. -/
theorem norm_sq_lt_two_pow_of_isBitBoundedInt {n k c : ℕ} {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hB : IsBitBoundedInt c B) (hk : 1 ≤ k) (j : Fin n) :
    ‖B j‖ ^ 2 < (2 : ℝ) ^ (2 * c + k - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  choose z hz hzc using hB j
  have hsq_eq : ‖B j‖ ^ 2 = ((∑ r : Fin (d + 1), (z r).natAbs * (z r).natAbs : ℕ) : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [star_trivial, hz r, ← abs_mul_abs_self (z r : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast, Nat.cast_mul]
  have hsum_lt : ∑ r : Fin (d + 1), (z r).natAbs * (z r).natAbs < 2 ^ (2 * c + d) :=
    sum_fin_lt_two_pow d (2 * c) (fun r ↦ (z r).natAbs * (z r).natAbs) fun r ↦ by
      simpa [two_mul] using mul_lt_two_pow (hzc r) (hzc r)
  rw [hsq_eq, show 2 * c + (d + 1) - 1 = 2 * c + d by omega]
  exact_mod_cast hsum_lt

/-- For a `c`-bit integer family `B : Fin n → EuclideanSpace ℝ (Fin k)` with `1 ≤ k`, every vector
has Euclidean norm strictly less than `2 ^ (2 * c + k - 1)`. -/
theorem norm_lt_two_pow_of_isBitBoundedInt {n k c : ℕ} {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hB : IsBitBoundedInt c B) (hk : 1 ≤ k) (j : Fin n) :
    ‖B j‖ < (2 : ℝ) ^ (2 * c + k - 1) := by
  have hsq := norm_sq_lt_two_pow_of_isBitBoundedInt hB hk j
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * c + k - 1) := one_le_pow₀ (by norm_num)
  rcases lt_or_ge ‖B j‖ 1 with hlt | hge
  · exact hlt.trans_le hone
  · nlinarith

/-- For a `c`-bit integer family `B : Fin n → EuclideanSpace ℝ (Fin k)` with `1 ≤ k`, every vector
satisfies `‖B j‖ ≤ 2 ^ (2 * c + k - 1)`. -/
theorem norm_le_two_pow_of_isBitBoundedInt {n k c : ℕ} {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hB : IsBitBoundedInt c B) (hk : 1 ≤ k) (j : Fin n) :
    ‖B j‖ ≤ (2 : ℝ) ^ (2 * c + k - 1) :=
  (norm_lt_two_pow_of_isBitBoundedInt hB hk j).le

/-- For any nonempty `c`-bit integer family `B : Fin n → EuclideanSpace ℝ (Fin k)` (`0 < n`,
`1 ≤ k`), the size `basisSize B` is at most `(2 ^ (2 * c + k - 1)) ^ (n ^ 2 + n)`. -/
theorem basisSize_le_two_pow_of_isBitBoundedInt {n k c : ℕ} {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hB : IsBitBoundedInt c B) (hn : 0 < n) (hk : 1 ≤ k) :
    basisSize B ≤ ((2 : ℝ) ^ (2 * c + k - 1)) ^ (n ^ 2 + n) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hsup_nonneg : 0 ≤ Finset.univ.sup' hne fun j ↦ ‖B j‖ :=
    (norm_nonneg (B ⟨0, hn⟩)).trans (Finset.le_sup' (fun j : Fin n ↦ ‖B j‖) (Finset.mem_univ _))
  have hsup_le : (Finset.univ.sup' hne fun j ↦ ‖B j‖) ≤ (2 : ℝ) ^ (2 * c + k - 1) :=
    Finset.sup'_le hne (fun j : Fin n ↦ ‖B j‖) fun j _ ↦ norm_le_two_pow_of_isBitBoundedInt hB hk j
  exact (basisSize_le_max_norm_pow B hn).trans (pow_le_pow_left₀ hsup_nonneg hsup_le (n ^ 2 + n))

/-- Logarithmic upper bound on `basisSize B` in any base `b > 1` for a linearly independent `c`-bit
integer basis `B : Fin n → EuclideanSpace ℝ (Fin k)` (`0 < n`, `1 ≤ k`). -/
theorem logb_basisSize_le_of_isBitBoundedInt {n k c : ℕ} {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hB : IsBitBoundedInt c B) (hli : LinearIndependent ℝ B) (hn : 0 < n) (hk : 1 ≤ k)
    {b : ℝ} (hb : 1 < b) :
    Real.logb b (basisSize B) ≤
      ((n ^ 2 + n : ℕ) : ℝ) * ((2 * c + k - 1 : ℕ) : ℝ) * Real.logb b 2 := by
  calc Real.logb b (basisSize B)
      ≤ Real.logb b (((2 : ℝ) ^ (2 * c + k - 1)) ^ (n ^ 2 + n)) :=
        Real.logb_le_logb_of_le hb (basisSize_pos hli)
          (basisSize_le_two_pow_of_isBitBoundedInt hB hn hk)
    _ = ((n ^ 2 + n : ℕ) : ℝ) * ((2 * c + k - 1 : ℕ) : ℝ) * Real.logb b 2 := by
        rw [Real.logb_pow, Real.logb_pow, mul_assoc]

/-- Polynomial swap-count upper bound for any `c`-bit integer basis `B₀` (`0 < n`, `1 ≤ k`): if
`B_s` is an integer basis obtained after `s` swaps with `basisSize B_s < δ ^ s * basisSize B₀`
(`0 < δ < 1`), then `s < (n² + n) (2c + k - 1) log_{1/δ} 2`. -/
theorem swaps_lt_of_isBitBoundedInt {n k c : ℕ} {B₀ B_s : Fin n → EuclideanSpace ℝ (Fin k)}
    (hB₀ : IsBitBoundedInt c B₀) (hli₀ : LinearIndependent ℝ B₀)
    (hInt_s : IsIntBasis B_s) (hli_s : LinearIndependent ℝ B_s)
    (hn : 0 < n) (hk : 1 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {s : ℕ} (hpow : basisSize B_s < δ ^ s * basisSize B₀) :
    (s : ℝ) < ((n ^ 2 + n : ℕ) : ℝ) * ((2 * c + k - 1 : ℕ) : ℝ) * Real.logb (1 / δ) 2 :=
  (swaps_lt_log_basisSize hInt_s hli_s hδ0 hδ1 hpow).trans_le
    (logb_basisSize_le_of_isBitBoundedInt hB₀ hli₀ hn hk ((one_lt_div hδ0).mpr hδ1))

end BitBoundedInt

/-! ## Denominator-Clearing LCM Construction for `c`-Bit Rational Bases -/

section RatBasisClearing

/-- A rational coordinate table `Q : Fin n → Fin k → ℚ` is `c`-bit bounded if every reduced
numerator `|(Q j r).num|` and positive denominator `(Q j r).den` is strictly less than `2 ^ c`. -/
def IsBitBoundedRat {n k : ℕ} (c : ℕ) (Q : Fin n → Fin k → ℚ) : Prop :=
  ∀ (j : Fin n) (r : Fin k), (Q j r).num.natAbs < 2 ^ c ∧ (Q j r).den < 2 ^ c

/-- Definitional unfolding of `IsBitBoundedRat`. -/
theorem isBitBoundedRat_def {n k : ℕ} (c : ℕ) (Q : Fin n → Fin k → ℚ) :
    IsBitBoundedRat c Q =
      ∀ (j : Fin n) (r : Fin k), (Q j r).num.natAbs < 2 ^ c ∧ (Q j r).den < 2 ^ c := rfl

@[simp, grind =]
theorem isBitBoundedRat_iff {n k : ℕ} (c : ℕ) (Q : Fin n → Fin k → ℚ) :
    IsBitBoundedRat c Q ↔
      ∀ (j : Fin n) (r : Fin k), (Q j r).num.natAbs < 2 ^ c ∧ (Q j r).den < 2 ^ c := Iff.rfl

/-- Equivalence between `IsBitBoundedRat c Q` and each numerator and denominator having binary
bit-length at most `c`. -/
theorem isBitBoundedRat_iff_natBitLen {n k : ℕ} (c : ℕ) (Q : Fin n → Fin k → ℚ) :
    IsBitBoundedRat c Q ↔
      ∀ (j : Fin n) (r : Fin k),
        natBitLen (Q j r).num.natAbs ≤ c ∧ natBitLen (Q j r).den ≤ c := by
  simp only [isBitBoundedRat_iff, natBitLen_le_iff_lt_two_pow]

/-- Least common multiple `d = lcm_{j, r} den(Q j r)` of all entry denominators of a rational
basis table `Q : Fin n → Fin k → ℚ`. -/
def ratBasisDenomLCM {n k : ℕ} (Q : Fin n → Fin k → ℚ) : ℕ :=
  Finset.univ.lcm fun p : Fin n × Fin k ↦ (Q p.1 p.2).den

/-- Definitional unfolding of `ratBasisDenomLCM`. -/
theorem ratBasisDenomLCM_def {n k : ℕ} (Q : Fin n → Fin k → ℚ) :
    ratBasisDenomLCM Q = Finset.univ.lcm fun p : Fin n × Fin k ↦ (Q p.1 p.2).den := rfl

/-- The least common multiple `ratBasisDenomLCM Q` of all denominators of `Q` is strictly positive.
-/
theorem ratBasisDenomLCM_pos {n k : ℕ} (Q : Fin n → Fin k → ℚ) : 0 < ratBasisDenomLCM Q :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun p _ ↦ (Q p.1 p.2).den_nz)

/-- Every entry denominator `(Q j r).den` divides `ratBasisDenomLCM Q`. -/
theorem den_dvd_ratBasisDenomLCM {n k : ℕ} (Q : Fin n → Fin k → ℚ) (j : Fin n) (r : Fin k) :
    (Q j r).den ∣ ratBasisDenomLCM Q :=
  Finset.dvd_lcm (Finset.mem_univ (j, r))

/-- The least common multiple `ratBasisDenomLCM Q` is bounded above by the product of all entry
denominators of `Q`. -/
theorem ratBasisDenomLCM_le_prod_den {n k : ℕ} (Q : Fin n → Fin k → ℚ) :
    ratBasisDenomLCM Q ≤ ∏ p : Fin n × Fin k, (Q p.1 p.2).den :=
  Nat.le_of_dvd (Finset.prod_pos fun p _ ↦ (Q p.1 p.2).pos)
    (Finset.lcm_dvd fun _ hp ↦ Finset.dvd_prod_of_mem _ hp)

/-- For a nonempty `c`-bit rational table `Q : Fin n → Fin k → ℚ` (`0 < n`, `0 < k`), the common
denominator `ratBasisDenomLCM Q` satisfies `ratBasisDenomLCM Q < 2 ^ (c * n * k)`. -/
theorem ratBasisDenomLCM_lt_two_pow_of_isBitBoundedRat {n k c : ℕ} {Q : Fin n → Fin k → ℚ}
    (hQ : IsBitBoundedRat c Q) (hn : 0 < n) (hk : 0 < k) :
    ratBasisDenomLCM Q < 2 ^ (c * n * k) := by
  let p₀ : Fin n × Fin k := (⟨0, hn⟩, ⟨0, hk⟩)
  have hprod_lt : (∏ p : Fin n × Fin k, (Q p.1 p.2).den) < ∏ _p : Fin n × Fin k, 2 ^ c := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]
    have hrest_pos : 0 < ∏ p ∈ Finset.univ.erase p₀, (Q p.1 p.2).den :=
      Finset.prod_pos fun p _ ↦ (Q p.1 p.2).pos
    have hrest_le :
        (∏ p ∈ Finset.univ.erase p₀, (Q p.1 p.2).den) ≤ ∏ _p ∈ Finset.univ.erase p₀, 2 ^ c :=
      Finset.prod_le_prod fun p _ ↦ ((hQ p.1 p.2).2).le
    calc (Q p₀.1 p₀.2).den * ∏ p ∈ Finset.univ.erase p₀, (Q p.1 p.2).den
        < 2 ^ c * ∏ p ∈ Finset.univ.erase p₀, (Q p.1 p.2).den :=
          Nat.mul_lt_mul_of_pos_right (hQ p₀.1 p₀.2).2 hrest_pos
      _ ≤ 2 ^ c * ∏ _p ∈ Finset.univ.erase p₀, 2 ^ c := Nat.mul_le_mul_left (2 ^ c) hrest_le
  have hconst : (∏ _p : Fin n × Fin k, 2 ^ c) = 2 ^ (c * n * k) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, ← mul_assoc]
  exact (ratBasisDenomLCM_le_prod_den Q).trans_lt (hconst ▸ hprod_lt)

/-- For a nonempty `c`-bit rational table `Q : Fin n → Fin k → ℚ` (`0 < n`, `0 < k`), the binary
bit-length of `ratBasisDenomLCM Q` is at most `c * n * k`. -/
theorem natBitLen_ratBasisDenomLCM_le_of_isBitBoundedRat {n k c : ℕ} {Q : Fin n → Fin k → ℚ}
    (hQ : IsBitBoundedRat c Q) (hn : 0 < n) (hk : 0 < k) :
    natBitLen (ratBasisDenomLCM Q) ≤ c * n * k :=
  (natBitLen_le_iff_lt_two_pow _ _).mpr (ratBasisDenomLCM_lt_two_pow_of_isBitBoundedRat hQ hn hk)

/-- For every `c`-bit rational table `Q : Fin n → Fin k → ℚ` (including `n = 0` or `k = 0`),
`ratBasisDenomLCM Q ≤ 2 ^ (c * n * k)`. -/
theorem ratBasisDenomLCM_le_two_pow_of_isBitBoundedRat {n k c : ℕ} {Q : Fin n → Fin k → ℚ}
    (hQ : IsBitBoundedRat c Q) : ratBasisDenomLCM Q ≤ 2 ^ (c * n * k) := by
  calc ratBasisDenomLCM Q
      ≤ ∏ p : Fin n × Fin k, (Q p.1 p.2).den := ratBasisDenomLCM_le_prod_den Q
    _ ≤ ∏ _p : Fin n × Fin k, 2 ^ c := Finset.prod_le_prod fun p _ ↦ ((hQ p.1 p.2).2).le
    _ = 2 ^ (c * n * k) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, ← pow_mul, ← mul_assoc]

/-- The exact integer numerator `(Q j r).num * (ratBasisDenomLCM Q / (Q j r).den)` obtained when
clearing the denominator of `Q j r` by multiplying by `ratBasisDenomLCM Q`. -/
def ratBasisClearedEntry {n k : ℕ} (Q : Fin n → Fin k → ℚ) (j : Fin n) (r : Fin k) : ℤ :=
  (Q j r).num * ((ratBasisDenomLCM Q / (Q j r).den : ℕ) : ℤ)

/-- Definitional unfolding of `ratBasisClearedEntry`. -/
theorem ratBasisClearedEntry_def {n k : ℕ} (Q : Fin n → Fin k → ℚ) (j : Fin n) (r : Fin k) :
    ratBasisClearedEntry Q j r =
      (Q j r).num * ((ratBasisDenomLCM Q / (Q j r).den : ℕ) : ℤ) := rfl

/-- Multiplying `Q j r` by `ratBasisDenomLCM Q` in `ℚ` yields the integer `ratBasisClearedEntry`. -/
@[simp, grind =]
theorem ratCast_ratBasisClearedEntry {n k : ℕ} (Q : Fin n → Fin k → ℚ) (j : Fin n) (r : Fin k) :
    (ratBasisClearedEntry Q j r : ℚ) = (ratBasisDenomLCM Q : ℚ) * Q j r := by
  have hdvd : (Q j r).den ∣ ratBasisDenomLCM Q := den_dvd_ratBasisDenomLCM Q j r
  have hden_ne : ((Q j r).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Q j r).den_nz
  have hmul : (((Q j r).den : ℚ) * ((ratBasisDenomLCM Q / (Q j r).den : ℕ) : ℚ)) =
      (ratBasisDenomLCM Q : ℚ) := by exact_mod_cast Nat.mul_div_cancel' hdvd
  conv_rhs => rw [← Rat.num_div_den (Q j r), ← hmul]
  rw [ratBasisClearedEntry_def, Int.cast_mul, Int.cast_natCast]
  field_simp [hden_ne]

/-- Scaling any real vector family `B` realizing `Q` (`B j r = (Q j r : ℝ)`) by `ratBasisDenomLCM Q`
produces entries equal to `(ratBasisClearedEntry Q j r : ℝ)`. -/
theorem ratBasisDenomLCM_smul_apply_eq_clearedEntry {n k : ℕ} (Q : Fin n → Fin k → ℚ)
    {B : Fin n → EuclideanSpace ℝ (Fin k)} (hBQ : ∀ j r, B j r = (Q j r : ℝ))
    (j : Fin n) (r : Fin k) :
    ((ratBasisDenomLCM Q : ℝ) • B) j r = (ratBasisClearedEntry Q j r : ℝ) := by
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, hBQ j r]
  exact_mod_cast (ratCast_ratBasisClearedEntry Q j r).symm

/-- Multiplying any real vector family `B` realizing `Q` (`B j r = (Q j r : ℝ)`) by
`ratBasisDenomLCM Q` produces an integer-coordinate family `IsIntBasis`. -/
theorem isIntBasis_ratBasisDenomLCM_smul_of_eq {n k : ℕ} (Q : Fin n → Fin k → ℚ)
    {B : Fin n → EuclideanSpace ℝ (Fin k)} (hBQ : ∀ j r, B j r = (Q j r : ℝ)) :
    IsIntBasis ((ratBasisDenomLCM Q : ℝ) • B) :=
  fun j r ↦ ⟨ratBasisClearedEntry Q j r, ratBasisDenomLCM_smul_apply_eq_clearedEntry Q hBQ j r⟩

/-- Multiplying the Euclidean basis generated by `Q : Fin n → Fin k → ℚ` by `ratBasisDenomLCM Q`
produces an integer-coordinate family `IsIntBasis`. -/
theorem isIntBasis_ratBasisDenomLCM_smul {n k : ℕ} (Q : Fin n → Fin k → ℚ) :
    IsIntBasis ((ratBasisDenomLCM Q : ℝ) • fun j ↦ WithLp.toLp 2 fun r ↦ (Q j r : ℝ)) :=
  isIntBasis_ratBasisDenomLCM_smul_of_eq Q fun _ _ ↦ rfl

/-- When `Q` is `c`-bit bounded, every cleared integer entry `ratBasisClearedEntry Q j r` has
absolute value strictly below `2 ^ (c * n * k + c)` (at most `c * n * k + c` bits). -/
theorem natAbs_ratBasisClearedEntry_lt_two_pow {n k c : ℕ} {Q : Fin n → Fin k → ℚ}
    (hQ : IsBitBoundedRat c Q) (j : Fin n) (r : Fin k) :
    (ratBasisClearedEntry Q j r).natAbs < 2 ^ (c * n * k + c) := by
  rw [ratBasisClearedEntry_def, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  have hquot_lt : ratBasisDenomLCM Q / (Q j r).den < 2 ^ (c * n * k) :=
    (Nat.div_le_self _ _).trans_lt
      (ratBasisDenomLCM_lt_two_pow_of_isBitBoundedRat hQ (Fin.pos j) (Fin.pos r))
  exact mul_lt_two_pow hquot_lt (hQ j r).1

/-- Clearing denominators of a `c`-bit rational family `B` (`B j r = (Q j r : ℝ)`) by multiplying by
`ratBasisDenomLCM Q` yields a `(c * n * k + c)`-bit integer basis. -/
theorem isBitBoundedInt_ratBasisDenomLCM_smul_of_eq {n k c : ℕ} {Q : Fin n → Fin k → ℚ}
    (hQ : IsBitBoundedRat c Q) {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hBQ : ∀ j r, B j r = (Q j r : ℝ)) :
    IsBitBoundedInt (c * n * k + c) ((ratBasisDenomLCM Q : ℝ) • B) :=
  fun j r ↦ ⟨ratBasisClearedEntry Q j r,
    ratBasisDenomLCM_smul_apply_eq_clearedEntry Q hBQ j r,
    natAbs_ratBasisClearedEntry_lt_two_pow hQ j r⟩

/-- Upper bound on `basisSize ((ratBasisDenomLCM Q : ℝ) • B)` for a nonempty `c`-bit rational basis
(`0 < n`, `1 ≤ k`). -/
theorem basisSize_ratBasisDenomLCM_smul_le_two_pow {n k c : ℕ} {Q : Fin n → Fin k → ℚ}
    (hQ : IsBitBoundedRat c Q) {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hBQ : ∀ j r, B j r = (Q j r : ℝ)) (hn : 0 < n) (hk : 1 ≤ k) :
    basisSize ((ratBasisDenomLCM Q : ℝ) • B) ≤
      ((2 : ℝ) ^ (2 * (c * n * k + c) + k - 1)) ^ (n ^ 2 + n) :=
  basisSize_le_two_pow_of_isBitBoundedInt
    (isBitBoundedInt_ratBasisDenomLCM_smul_of_eq hQ hBQ) hn hk

/-- Logarithmic upper bound on `basisSize ((ratBasisDenomLCM Q : ℝ) • B)` for a linearly independent
`c`-bit rational basis (`0 < n`, `1 ≤ k`, `1 < b`). -/
theorem logb_basisSize_ratBasisDenomLCM_smul_le {n k c : ℕ} {Q : Fin n → Fin k → ℚ}
    (hQ : IsBitBoundedRat c Q) {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hBQ : ∀ j r, B j r = (Q j r : ℝ)) (hli : LinearIndependent ℝ B)
    (hn : 0 < n) (hk : 1 ≤ k) {b : ℝ} (hb : 1 < b) :
    Real.logb b (basisSize ((ratBasisDenomLCM Q : ℝ) • B)) ≤
      ((n ^ 2 + n : ℕ) : ℝ) * ((2 * (c * n * k + c) + k - 1 : ℕ) : ℝ) * Real.logb b 2 := by
  have hd_ne : (ratBasisDenomLCM Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ratBasisDenomLCM_pos Q).ne'
  have hli_d : LinearIndependent ℝ ((ratBasisDenomLCM Q : ℝ) • B) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c' hc'
    have hsum : (ratBasisDenomLCM Q : ℝ) • ∑ i : Fin n, c' i • B i = 0 := by
      rw [Finset.smul_sum]
      simpa only [Pi.smul_apply, smul_comm (ratBasisDenomLCM Q : ℝ)] using hc'
    exact hli c' ((smul_eq_zero.mp hsum).resolve_left hd_ne)
  exact logb_basisSize_le_of_isBitBoundedInt
    (isBitBoundedInt_ratBasisDenomLCM_smul_of_eq hQ hBQ) hli_d hn hk hb

/-- Every integer linear combination `∑ i, a i • B i` can be recovered from the integer-scaled basis
`(ratBasisDenomLCM Q : ℝ) • B` via division by `ratBasisDenomLCM Q`. -/
theorem sum_zsmul_eq_inv_ratBasisDenomLCM_smul {n k : ℕ} (Q : Fin n → Fin k → ℚ)
    (B : Fin n → EuclideanSpace ℝ (Fin k)) (a : Fin n → ℤ) :
    ∑ i : Fin n, a i • B i =
      (ratBasisDenomLCM Q : ℝ)⁻¹ • ∑ i : Fin n, a i • ((ratBasisDenomLCM Q : ℝ) • B) i := by
  have hd_ne : (ratBasisDenomLCM Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ratBasisDenomLCM_pos Q).ne'
  have hcomm : ∑ i : Fin n, a i • ((ratBasisDenomLCM Q : ℝ) • B) i =
      (ratBasisDenomLCM Q : ℝ) • ∑ i : Fin n, a i • B i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm (a i) (ratBasisDenomLCM Q : ℝ) (B i)
  rw [hcomm, inv_smul_smul₀ hd_ne]

/-- For any vector family `B' : Fin m → EuclideanSpace ℝ (Fin k)` contained in `latticeOf B` where
`B` realizes `Q`, scaling `B'` by `ratBasisDenomLCM Q` yields an integer basis satisfying
`B' = (ratBasisDenomLCM Q : ℝ)⁻¹ • ((ratBasisDenomLCM Q : ℝ) • B')`. -/
theorem isIntBasis_ratBasisDenomLCM_smul_of_mem_latticeOf {n m k : ℕ} (Q : Fin n → Fin k → ℚ)
    {B : Fin n → EuclideanSpace ℝ (Fin k)} (hBQ : ∀ j r, B j r = (Q j r : ℝ))
    {B' : Fin m → EuclideanSpace ℝ (Fin k)} (hB' : ∀ i : Fin m, B' i ∈ latticeOf B) :
    IsIntBasis ((ratBasisDenomLCM Q : ℝ) • B') ∧
      B' = (ratBasisDenomLCM Q : ℝ)⁻¹ • ((ratBasisDenomLCM Q : ℝ) • B') := by
  have hd_ne : (ratBasisDenomLCM Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ratBasisDenomLCM_pos Q).ne'
  refine ⟨fun i r ↦ ?_, (inv_smul_smul₀ hd_ne B').symm⟩
  obtain ⟨a, ha⟩ := (mem_latticeOf_iff B (B' i)).mp (hB' i)
  refine ⟨∑ j : Fin n, a j * ratBasisClearedEntry Q j r, ?_⟩
  have hsum : ((ratBasisDenomLCM Q : ℝ) • B') i =
      ∑ j : Fin n, a j • ((ratBasisDenomLCM Q : ℝ) • B) j := by
    rw [Pi.smul_apply, ← ha, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (smul_comm (a j) (ratBasisDenomLCM Q : ℝ) (B j)).symm
  have hr_eq : (((ratBasisDenomLCM Q : ℝ) • B') i) r =
      ∑ j : Fin n, (a j : ℝ) * (((ratBasisDenomLCM Q : ℝ) • B) j r) := by
    rw [hsum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, zsmul_eq_mul]
  rw [hr_eq, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ratBasisDenomLCM_smul_apply_eq_clearedEntry Q hBQ j r, Int.cast_mul]

/-- Every vector `w ∈ latticeOf B` of a rational basis `B` (`B j r = (Q j r : ℝ)`) has coordinates
of the form `z / ratBasisDenomLCM Q` for integers `z : ℤ`. -/
theorem exists_int_div_ratBasisDenomLCM_of_mem_latticeOf {n k : ℕ} (Q : Fin n → Fin k → ℚ)
    {B : Fin n → EuclideanSpace ℝ (Fin k)} (hBQ : ∀ j r, B j r = (Q j r : ℝ))
    {w : EuclideanSpace ℝ (Fin k)} (hw : w ∈ latticeOf B) (r : Fin k) :
    ∃ z : ℤ, w r = (z : ℝ) / (ratBasisDenomLCM Q : ℝ) := by
  have hd_ne : (ratBasisDenomLCM Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ratBasisDenomLCM_pos Q).ne'
  obtain ⟨hInt, _⟩ :=
    isIntBasis_ratBasisDenomLCM_smul_of_mem_latticeOf Q hBQ (B' := fun _ : Fin 1 ↦ w) fun _ ↦ hw
  obtain ⟨z, hz⟩ := hInt 0 r
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] at hz
  exact ⟨z, eq_div_of_mul_eq hd_ne (by linarith)⟩

end RatBasisClearing

end Papers.arxiv_2410_22196
