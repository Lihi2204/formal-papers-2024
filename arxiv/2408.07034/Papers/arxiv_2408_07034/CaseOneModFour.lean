module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Keqin Liu, Zhi-Wei Sun, and Li-Yuan Wang, "On a determinant involving linear combinations of
Legendre symbols", arXiv:2408.07034, https://arxiv.org/abs/2408.07034. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_07034.HalfIntervalProducts
public import Papers.arxiv_2408_07034.QuadraticFieldParams
public import Papers.arxiv_2408_07034.SectionTwoReduction
public import Papers.arxiv_2408_07034.VsemirnovMatrixEq
public import Papers.arxiv_2408_07034.VsemirnovProducts

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.LinearAlgebra.Determinant.Cauchy
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# The `p ≡ 1 (mod 4)` Case: Theorem 1(i) and Vsemirnov's Evil Determinant

This module formalizes Lemma 4.4 (`\label{New-decompose}`), Section 5 (`\eqref{simple}` for
$p \equiv 1 \pmod{4}$ and Theorem 1(i) `\label{main1}`), and Vsemirnov's evaluation of Chapman's
"evil determinant" (`\eqref{evil}`) for $p \equiv 1 \pmod{4}$ from Liu, Sun, and Wang
(`arXiv:2408.07034`):

1. **Modified Vsemirnov decomposition (Lemma 4.4)**: defines `vsemirnovCMatrix`,
   `vsemirnovUTilde`, and proves `vsemirnovCMatrix_eq` (`C(x) = λ V D \tilde{U} D V`).
2. **Principal submatrix `R(x)` and rank-one reduction (`\eqref{Rx}`, `\eqref{alphaUalpha}`)**:
   defines `vsemirnovRMatrix`, relates it to `legendreSimpleMatrix`, expresses its determinant via
   `αᵀ adj(\tilde{U}) α`, and reduces to `det(α αᵀ + \tilde{U}) - det \tilde{U}`.
3. **Congruence by `G` and bordered Cauchy-sum evaluation (`\eqref{I+J}`)**: evaluates the
   rank-one shift `I + (y - 1) J` via `det_borderedOneZero_cauchySumRatio`,
   `det_borderedZero_cauchySumRatio`, `prod_sub_sq_mul_prod_inv_one_add_mul_eq_f1_f2`, and
   Lemma 4.3 (`lemma_4_3_pos_neg`, `lemma_4_3_neg_neg`), concluding `\eqref{simple}` over `ℂ` and
   arbitrary commutative rings, and proving Theorem 1(i) (`theorem1_part1_commRing`,
   `theorem1_part1_field`).
4. **Vsemirnov's `\eqref{evil}` for `p ≡ 1 (mod 4)`**: evaluates `det U = -J` and deduces
   `det [((i - j)/p)]_{0 ≤ i, j ≤ (p - 1) / 2} = -a_p'` over every commutative ring `R`.

## Main declarations

* `Papers.arxiv_2408_07034.vsemirnovCMatrix`, `Papers.arxiv_2408_07034.vsemirnovUTilde`,
  `Papers.arxiv_2408_07034.vsemirnovCMatrix_eq`
* `Papers.arxiv_2408_07034.vsemirnovRMatrix`,
  `Papers.arxiv_2408_07034.det_vsemirnovRMatrix_eq_det_legendreSimpleMatrix`,
  `Papers.arxiv_2408_07034.det_vsemirnovRMatrix_eq_alpha_adj`
* `Papers.arxiv_2408_07034.det_legendreSimpleMatrix_complex_of_mod_four_eq_one`,
  `Papers.arxiv_2408_07034.det_legendreSimpleMatrix_of_mod_four_eq_one`,
  `Papers.arxiv_2408_07034.theorem1_part1_commRing`,
  `Papers.arxiv_2408_07034.theorem1_part1_field`
* `Papers.arxiv_2408_07034.det_one_add_vsemirnovX_mul_inv`,
  `Papers.arxiv_2408_07034.det_legendreDiff_full_eq_neg_aPrime_of_mod_four_eq_one`

## Source correspondence

* Section 4, Lemma 4.4 (`\label{New-decompose}`, `\eqref{cx}`):
  `vsemirnovCMatrix`, `vsemirnovUTilde`, `vsemirnovCMatrix_eq`.
* Section 5 (`R(x)`, `\eqref{Rx}`, `\eqref{alphaUalpha}`, `G`, `\eqref{I+J}`, `\eqref{simple}`):
  `vsemirnovRMatrix`, `det_vsemirnovRMatrix_eq_alpha_adj`,
  `alpha_dot_adjugate_vsemirnovUTilde_mulVec_alpha`, `det_vsemirnovG_conj_sub_eq`,
  `det_vsemirnovI_eq`, `det_vsemirnovJ_eq`,
  `det_legendreSimpleMatrix_complex_of_mod_four_eq_one`,
  `det_legendreSimpleMatrix_of_mod_four_eq_one`.
* Section 1 & Section 2, Theorem 1.1(i) (`\label{main1}`): `theorem1_part1_commRing`,
  `theorem1_part1_field`.
* Section 1, Vsemirnov's `\eqref{evil}` for `p ≡ 1 (mod 4)`:
  `det_legendreDiff_full_eq_neg_aPrime_of_mod_four_eq_one`.
-/

public section

namespace Papers.arxiv_2408_07034

open Complex Finset Matrix
open scoped Matrix

/-! ### 0. Internal Arithmetic and Product Helpers -/

private lemma mod_four_ne_two {p : ℕ} (hp : p % 4 = 1) : p ≠ 2 := by omega

private lemma legendreSym_two_sq_complex {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (legendreSym p 2 : ℂ) ^ 2 = 1 := by
  have hp : p.Prime := Fact.out
  have h2le : 2 ≤ p := hp.two_le
  have hne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [show ((2 : ℤ) : ZMod p) = ((2 : ℕ) : ZMod p) by norm_cast, Ne,
      ZMod.natCast_eq_zero_iff]
    intro hdvd
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  exact_mod_cast legendreSym.sq_one p hne

private lemma legendreSym_neg_one_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    legendreSym p (-1) = 1 := by
  rw [legendreSym.at_neg_one (mod_four_ne_two hp), ZMod.χ₄_nat_one_mod_four hp]

private lemma sqrt_nat_mul_self_complex (p : ℕ) :
    (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]

private lemma prod_fin_eq_prod_Icc_cast {n : ℕ} {M : Type*} [CommMonoid M] (f : ℕ → M) :
    (∏ i : Fin n, f (i.val + 1)) = ∏ k ∈ Finset.Icc 1 n, f k := by
  have himg : Finset.Icc 1 n = Finset.univ.image (fun i : Fin n ↦ i.val + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨k - 1, by omega⟩, by simp; omega⟩,
      by rintro ⟨i, rfl⟩; exact ⟨Nat.succ_pos _, i.isLt⟩⟩
  rw [himg, Finset.prod_image fun a _ b _ hab ↦ Fin.ext (Nat.succ.inj hab)]

private lemma sum_fin_two_mul_succ (n : ℕ) :
    ∑ i : Fin n, 2 * (i.val + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private lemma prod_vsemirnovX_sq_local {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∏ i : Fin ((p - 1) / 2), vsemirnovX p i ^ 2 =
      vsemirnovZeta p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) : ℕ) : ℤ)) := by
  let n : ℕ := (p - 1) / 2
  have hc : ∏ i : Fin n, vsemirnovX p i ^ 2 =
      ∏ i : Fin n, (vsemirnovZeta p ^ (2 * (i.val + 1)))⁻¹ :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [vsemirnovX_sq hp2 i, show (-2 * ((i.val + 1 : ℕ) : ℤ)) =
          -((2 * (i.val + 1) : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast]
  rw [hc, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, sum_fin_two_mul_succ,
    ← zpow_natCast, ← _root_.zpow_neg]

private lemma prod_vsemirnovX_inv_sq_local {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∏ i : Fin ((p - 1) / 2), ((vsemirnovX p i)⁻¹) ^ 2 =
      vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) := by
  have hc : ∏ i : Fin ((p - 1) / 2), ((vsemirnovX p i)⁻¹) ^ 2 =
      (∏ i : Fin ((p - 1) / 2), vsemirnovX p i ^ 2)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ inv_pow _ 2
  rw [hc, prod_vsemirnovX_sq_local hp2, _root_.zpow_neg, inv_inv, zpow_natCast]

private lemma prod_Ioi_mul_fin {m : ℕ} {M : Type*} [CommMonoid M] (a : Fin m → M) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (a i * a j)) = (∏ i : Fin m, a i) ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m'
    · simp
    · have hIoi0 : Finset.Ioi (0 : Fin (m' + 1 + 1)) = Finset.univ.image Fin.succ := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun hj ↦ ⟨⟨j.val - 1, by omega⟩,
            Fin.ext (by simp only [Fin.val_succ]; have := Fin.pos_iff_ne_zero.mpr hj.ne'; omega)⟩,
          by rintro ⟨k, rfl⟩; exact Fin.succ_pos k⟩
      have h0 : ∏ j ∈ Finset.Ioi (0 : Fin (m' + 1 + 1)), (a 0 * a j) =
          a 0 ^ (m' + 1) * ∏ k : Fin (m' + 1), a k.succ := by
        rw [hIoi0, Finset.prod_image fun x _ y _ h ↦ Fin.succ_injective _ h,
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have htail : (∏ i : Fin (m' + 1), ∏ j ∈ Finset.Ioi i.succ, (a i.succ * a j)) =
          ∏ i : Fin (m' + 1), ∏ k ∈ Finset.Ioi i, (a i.succ * a k.succ) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Fin.finsetImage_succ_Ioi, Finset.prod_image fun x _ y _ h ↦ Fin.succ_injective _ h]
      rw [Fin.prod_univ_succ (fun i ↦ ∏ j ∈ Finset.Ioi i, (a i * a j)), h0, htail,
        ih (fun k ↦ a k.succ), Fin.prod_univ_succ a]
      simp only [Nat.add_sub_cancel]
      set P := ∏ k : Fin (m' + 1), a k.succ
      rw [mul_assoc, ← pow_succ' P m', ← mul_pow]

/-! ### 1. Lemma 4.4 (`\label{New-decompose}`, `\eqref{cx}`, `\eqref{x11}`) -/

/-- The shifted Legendre difference matrix `C(x) = [x + ((j - i)/p)]_{0 ≤ i, j ≤ (p - 1) / 2}`. -/
noncomputable def vsemirnovCMatrix (p : ℕ) [Fact p.Prime] (x : ℂ) :
    Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.of fun i j ↦ x + (legendreSym p ((j.val : ℤ) - i.val) : ℂ)

/-- Defining formula for `vsemirnovCMatrix`. -/
theorem vsemirnovCMatrix_def (p : ℕ) [Fact p.Prime] (x : ℂ) :
    vsemirnovCMatrix p x =
      Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
        x + (legendreSym p ((j.val : ℤ) - i.val) : ℂ) := by
  rfl

/-- Entrywise formula for `vsemirnovCMatrix`. -/
@[simp]
theorem vsemirnovCMatrix_apply (p : ℕ) [Fact p.Prime] (x : ℂ)
    (i j : Fin ((p - 1) / 2 + 1)) :
    vsemirnovCMatrix p x i j = x + (legendreSym p ((j.val : ℤ) - i.val) : ℂ) := by
  rfl

/-- The modified middle matrix `\tilde{U}` obtained from `vsemirnovU p` by replacing its `(0, 0)`
entry with `(2/p) * √p * x`. -/
noncomputable def vsemirnovUTilde (p : ℕ) [Fact p.Prime] (x : ℂ) :
    Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  (vsemirnovU p).updateRow 0 fun j ↦
    if j = 0 then (legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * x else vsemirnovU p 0 j

/-- Defining formula for `vsemirnovUTilde`. -/
theorem vsemirnovUTilde_def (p : ℕ) [Fact p.Prime] (x : ℂ) :
    vsemirnovUTilde p x = (vsemirnovU p).updateRow 0 fun j ↦
      if j = 0 then (legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * x else vsemirnovU p 0 j := by
  rfl

/-- Entrywise formula for `vsemirnovUTilde`. -/
@[simp]
theorem vsemirnovUTilde_apply (p : ℕ) [Fact p.Prime] (x : ℂ)
    (i j : Fin ((p - 1) / 2 + 1)) :
    vsemirnovUTilde p x i j =
      if i = 0 ∧ j = 0 then (legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * x
      else vsemirnovU p i j := by
  rw [vsemirnovUTilde_def, Matrix.updateRow_apply]
  split_ifs with hi hj hij <;> simp_all

private lemma vsemirnov_x11 {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (x : ℂ) :
    vsemirnovLambda p •
        (vsemirnovV p * vsemirnovD p * (vsemirnovUTilde p x - vsemirnovU p) *
          vsemirnovD p * vsemirnovV p) =
      x • Matrix.of fun _ _ : Fin ((p - 1) / 2 + 1) ↦ (1 : ℂ) := by
  have hp2 : p ≠ 2 := mod_four_ne_two hp
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let n : ℕ := (p - 1) / 2
  let E₀₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hdiff : vsemirnovUTilde p x - vsemirnovU p =
      ((legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * x) • E₀₀ := by
    ext i j
    simp only [Matrix.sub_apply, vsemirnovUTilde_apply, Matrix.smul_apply, smul_eq_mul, E₀₀,
      Matrix.of_apply]
    by_cases hij : i = 0 ∧ j = 0
    · rcases hij with ⟨rfl, rfl⟩
      simp
    · simp [hij]
  have hVD_col (i : Fin (n + 1)) : (vsemirnovV p * vsemirnovD p) i 0 = vsemirnovDiag p 0 := by
    have hsym : (vsemirnovV p * vsemirnovD p)ᵀ = vsemirnovD p * vsemirnovV p := by
      rw [Matrix.transpose_mul, (vsemirnovD_isSymm p).eq, (vsemirnovV_isSymm p).eq]
    rw [← Matrix.transpose_apply (vsemirnovV p * vsemirnovD p) 0 i, hsym]
    exact congrFun vsemirnovD_mul_vsemirnovV_row_zero.symm i
  have hDV_row (j : Fin (n + 1)) : (vsemirnovD p * vsemirnovV p) 0 j = vsemirnovDiag p 0 :=
    congrFun vsemirnovD_mul_vsemirnovV_row_zero.symm j
  have hE_prod (i j : Fin (n + 1)) :
      ((vsemirnovV p * vsemirnovD p) * E₀₀ * (vsemirnovD p * vsemirnovV p)) i j =
        vsemirnovDiag p 0 ^ 2 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp [E₀₀, hVD_col i, hDV_row j, sq]
      · intro k _ hk; simp [E₀₀, hk]
      · intro hk; exact (hk (Finset.mem_univ 0)).elim
    · intro l _ hl
      rw [Matrix.mul_apply]
      have h0 : ∑ k : Fin (n + 1), (vsemirnovV p * vsemirnovD p) i k * E₀₀ k l = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [E₀₀, hl]
      rw [h0, zero_mul]
    · intro hl; exact (hl (Finset.mem_univ 0)).elim
  have hscalar :
      vsemirnovLambda p * ((legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * x) *
          vsemirnovDiag p 0 ^ 2 = x := by
    rw [vsemirnovLambda_of_mod_four_eq_one hp, vsemirnovD_zero_sq_mod_four_eq_one hp]
    have hζ : vsemirnovZeta p ^ ((p - 1) / 4) *
        vsemirnovZeta p ^ (-(((p - 1) / 4 : ℕ) : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (vsemirnovZeta_ne_zero p), add_neg_cancel, zpow_zero]
    calc ((legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * vsemirnovZeta p ^ ((p - 1) / 4)) *
          ((legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * x) *
          ((p : ℂ)⁻¹ * vsemirnovZeta p ^ (-(((p - 1) / 4 : ℕ) : ℤ)))
        = (legendreSym p 2 : ℂ) ^ 2 *
            ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) * (p : ℂ)⁻¹) *
            (vsemirnovZeta p ^ ((p - 1) / 4) *
              vsemirnovZeta p ^ (-(((p - 1) / 4 : ℕ) : ℤ))) * x := by ring
      _ = x := by
        rw [legendreSym_two_sq_complex hp2, sqrt_nat_mul_self_complex, mul_inv_cancel₀ hp_ne,
          hζ, one_mul, one_mul, one_mul]
  have hpull :
      vsemirnovV p * vsemirnovD p * (vsemirnovUTilde p x - vsemirnovU p) *
          vsemirnovD p * vsemirnovV p =
        ((legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * x) •
          ((vsemirnovV p * vsemirnovD p) * E₀₀ * (vsemirnovD p * vsemirnovV p)) := by
    rw [hdiff]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  ext i j
  rw [hpull]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, mul_one]
  rw [hE_prod i j, ← mul_assoc, hscalar]

/-- **Lemma 4.4 (`\label{New-decompose}`, `\eqref{cx}`)**: for every prime `p ≡ 1 (mod 4)`,
`C(x) = λ V D \tilde{U} D V`. -/
theorem vsemirnovCMatrix_eq {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (x : ℂ) :
    vsemirnovCMatrix p x =
      vsemirnovLambda p •
        (vsemirnovV p * vsemirnovD p * vsemirnovUTilde p x * vsemirnovD p * vsemirnovV p) := by
  have hsub : vsemirnovCMatrix p x -
      Matrix.of (fun i j : Fin ((p - 1) / 2 + 1) ↦ (legendreSym p ((j.val : ℤ) - i.val) : ℂ)) =
      x • Matrix.of fun _ _ : Fin ((p - 1) / 2 + 1) ↦ (1 : ℂ) := by
    ext i j; simp
  have hU_split : vsemirnovUTilde p x = vsemirnovU p + (vsemirnovUTilde p x - vsemirnovU p) := by
    abel
  calc vsemirnovCMatrix p x
      = x • Matrix.of (fun _ _ ↦ (1 : ℂ)) +
          Matrix.of fun i j ↦ (legendreSym p ((j.val : ℤ) - i.val) : ℂ) := by
        rw [← hsub]; abel
    _ = vsemirnovLambda p • (vsemirnovV p * vsemirnovD p * (vsemirnovUTilde p x - vsemirnovU p) *
            vsemirnovD p * vsemirnovV p) +
          vsemirnovLambda p • (vsemirnovV p * vsemirnovD p * vsemirnovU p *
            vsemirnovD p * vsemirnovV p) := by
        rw [vsemirnov_x11 hp x, legendreDiffMatrix_eq_vsemirnov (mod_four_ne_two hp)]
    _ = vsemirnovLambda p •
          (vsemirnovV p * vsemirnovD p * vsemirnovUTilde p x * vsemirnovD p * vsemirnovV p) := by
        rw [← smul_add]
        congr 1
        conv_rhs => rw [hU_split]
        simp only [Matrix.mul_add, Matrix.add_mul]
        abel

/-! ### 2. Section 5: `R(x)`, `\eqref{Rx}`, `\eqref{alphaUalpha}`, `G`, and `\eqref{I+J}` -/

/-- The `((p - 1) / 2) × ((p - 1) / 2)` principal submatrix
`R(x) = [x + ((j - i)/p)]_{1 ≤ i, j ≤ (p - 1) / 2}` obtained from `C(x)`. -/
noncomputable def vsemirnovRMatrix (p : ℕ) [Fact p.Prime] (x : ℂ) :
    Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℂ :=
  (vsemirnovCMatrix p x).submatrix Fin.succ Fin.succ

/-- Defining formula for `vsemirnovRMatrix`. -/
theorem vsemirnovRMatrix_def (p : ℕ) [Fact p.Prime] (x : ℂ) :
    vsemirnovRMatrix p x = (vsemirnovCMatrix p x).submatrix Fin.succ Fin.succ := by
  rfl

/-- Entrywise formula for `vsemirnovRMatrix`. -/
@[simp]
theorem vsemirnovRMatrix_apply (p : ℕ) [Fact p.Prime] (x : ℂ) (i j : Fin ((p - 1) / 2)) :
    vsemirnovRMatrix p x i j =
      x + (legendreSym p ((j.val + 1 : ℤ) - (i.val + 1 : ℤ)) : ℂ) := by
  simp [vsemirnovRMatrix_def, vsemirnovCMatrix_apply]

/-- `vsemirnovRMatrix p x` has the same determinant as `legendreSimpleMatrix p x`. -/
theorem det_vsemirnovRMatrix_eq_det_legendreSimpleMatrix (p : ℕ) [Fact p.Prime] (x : ℂ) :
    (vsemirnovRMatrix p x).det = (legendreSimpleMatrix p x).det := by
  have hT : (vsemirnovRMatrix p x)ᵀ = legendreSimpleMatrix p x := by
    ext i j
    simp
  rw [← Matrix.det_transpose, hT]

/-- **Equation `\eqref{Rx}`**: determinant of `R(x)` in terms of
`αᵀ adj(\tilde{U}) α`. -/
theorem det_vsemirnovRMatrix_eq_alpha_adj {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (x : ℂ) :
    (vsemirnovRMatrix p x).det =
      (p : ℂ) ^ ((p - 1) / 4) *
        vsemirnovZeta p ^ (((p - 1) / 2) ^ 2 / 2 + 2 * ((p - 1) / 2) * ((p - 1) / 2 + 1)) *
        (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
        (vsemirnovAlpha p ⬝ᵥ ((vsemirnovUTilde p x).adjugate *ᵥ vsemirnovAlpha p)) := by
  have hp2 : p ≠ 2 := mod_four_ne_two hp
  let n : ℕ := (p - 1) / 2
  let m : ℕ := (p - 1) / 4
  have hn_eq : n = 2 * m := by omega
  have hcard : Fintype.card (Fin (n + 1)) - 1 = n := by simp
  have hadj_prod :
      (vsemirnovV p * vsemirnovD p * vsemirnovUTilde p x * vsemirnovD p * vsemirnovV p).adjugate =
        ((vsemirnovV p).adjugate * (vsemirnovD p).adjugate) *
          ((vsemirnovUTilde p x).adjugate *
            ((vsemirnovD p).adjugate * (vsemirnovV p).adjugate)) := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
      Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, ← Matrix.mul_assoc]
  have heven_n : (-1 : ℂ) ^ n = 1 := Even.neg_one_pow ⟨m, by omega⟩
  have hlam_pow : vsemirnovLambda p ^ n =
      (p : ℂ) ^ m * vsemirnovZeta p ^ (n ^ 2 / 2) := by
    rw [vsemirnovLambda_of_mod_four_eq_one hp, hn_eq, mul_pow, mul_pow,
      pow_mul (legendreSym p 2 : ℂ) 2 m, legendreSym_two_sq_complex hp2, one_pow, one_mul,
      pow_mul (Real.sqrt p : ℂ) 2 m, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast, ← pow_mul,
      show (2 * m) ^ 2 / 2 = m * (2 * m) by
        rw [show (2 * m) ^ 2 = 2 * (m * (2 * m)) by ring, Nat.mul_div_right _ (by decide)]]
  rw [vsemirnovRMatrix_def, det_submatrix_succ_eq_adjugate_zero_zero, vsemirnovCMatrix_eq hp x,
    Matrix.adjugate_smul, hcard, Matrix.smul_mulVec, _root_.dotProduct_smul, smul_eq_mul,
    hadj_prod, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
    vsemirnov_single_zero_vecMul_adjV_mul_adjD hp2,
    vsemirnov_adjD_mul_adjV_mulVec_single_zero hp2, heven_n, one_mul, Matrix.mulVec_smul,
    _root_.smul_dotProduct, _root_.dotProduct_smul, smul_eq_mul, smul_eq_mul, hlam_pow]
  change (p : ℂ) ^ m * vsemirnovZeta p ^ (n ^ 2 / 2) *
      ((vsemirnovZeta p ^ (n * (n + 1)) * (vsemirnovV p).det * (vsemirnovD p).det) *
        ((vsemirnovZeta p ^ (n * (n + 1)) * (vsemirnovV p).det * (vsemirnovD p).det) *
          (vsemirnovAlpha p ⬝ᵥ ((vsemirnovUTilde p x).adjugate *ᵥ vsemirnovAlpha p)))) =
    (p : ℂ) ^ m * vsemirnovZeta p ^ (n ^ 2 / 2 + 2 * n * (n + 1)) *
      (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
      (vsemirnovAlpha p ⬝ᵥ ((vsemirnovUTilde p x).adjugate *ᵥ vsemirnovAlpha p))
  rw [show n ^ 2 / 2 + 2 * n * (n + 1) = n ^ 2 / 2 + n * (n + 1) + n * (n + 1) by ring,
    pow_add, pow_add]
  ring

/-- **Equation `\eqref{alphaUalpha}`**:
`αᵀ adj(\tilde{U}) α = det(α αᵀ + \tilde{U}) - det(\tilde{U})`. -/
theorem alpha_dot_adjugate_vsemirnovUTilde_mulVec_alpha (p : ℕ) [Fact p.Prime] (x : ℂ) :
    vsemirnovAlpha p ⬝ᵥ ((vsemirnovUTilde p x).adjugate *ᵥ vsemirnovAlpha p) =
      (vsemirnovUTilde p x + vecMulVec (vsemirnovAlpha p) (vsemirnovAlpha p)).det -
        (vsemirnovUTilde p x).det := by
  rw [Matrix.det_add_vecMulVec_adjugate]
  ring

private noncomputable def vsemirnovG (p : ℕ) [Fact p.Prime] :
    Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.diagonal (Fin.cons (1 : ℂ) (fun i ↦ (vsemirnovX p i)⁻¹))

private lemma vsemirnovG_det_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (vsemirnovG p).det ^ 2 = vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) := by
  rw [vsemirnovG, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_mul]
  rw [← Finset.prod_pow]
  exact prod_vsemirnovX_inv_sq_local hp2

private lemma vsemirnovG_det_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (vsemirnovG p).det ≠ 0 := by
  intro h0
  have hsq : (vsemirnovG p).det ^ 2 = 0 := by rw [h0, zero_pow two_ne_zero]
  rw [vsemirnovG_det_sq hp2] at hsq
  exact pow_ne_zero _ (vsemirnovZeta_ne_zero p) hsq

private lemma vsemirnovG_mul_mid_mul_vsemirnovG {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (M : Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ)
    (h0j : ∀ j : Fin ((p - 1) / 2), M 0 j.succ = vsemirnovU p 0 j.succ)
    (hi0 : ∀ i : Fin ((p - 1) / 2), M i.succ 0 = vsemirnovU p i.succ 0)
    (hij : ∀ i j : Fin ((p - 1) / 2), M i.succ j.succ = vsemirnovU p i.succ j.succ) :
    vsemirnovG p * M * vsemirnovG p =
      Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
        Fin.cases
          (Fin.cases (M 0 0) (fun _ ↦ 1) j)
          (fun r ↦ Fin.cases 1 (fun c ↦
            (vsemirnovX p r + vsemirnovX p c) / (1 + vsemirnovX p r * vsemirnovX p c)) j)
          i := by
  have hp2 : p ≠ 2 := mod_four_ne_two hp
  have hneg1 : legendreSym p (-1) = 1 := legendreSym_neg_one_of_mod_four_eq_one hp
  ext i j
  simp only [vsemirnovG, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp
    | succ c =>
      have hc : vsemirnovX p c ≠ 0 := vsemirnovX_ne_zero hp2 c
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, one_mul, h0j c,
        vsemirnovU_zero_succ, hneg1, Int.cast_one]
      exact mul_inv_cancel₀ hc
  | succ r =>
    cases j using Fin.cases with
    | zero =>
      have hr : vsemirnovX p r ≠ 0 := vsemirnovX_ne_zero hp2 r
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, mul_one, hi0 r,
        vsemirnovU_succ_zero]
      exact inv_mul_cancel₀ hr
    | succ c =>
      have hr : vsemirnovX p r ≠ 0 := vsemirnovX_ne_zero hp2 r
      have hc : vsemirnovX p c ≠ 0 := vsemirnovX_ne_zero hp2 c
      simp only [Fin.cons_succ, Fin.cases_succ, hij r c, vsemirnovU_succ_succ_mod_four_eq_one hp]
      field_simp [hr, hc]

private lemma vsemirnovG_mul_UTilde_mul_vsemirnovG {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (x : ℂ) :
    vsemirnovG p * vsemirnovUTilde p x * vsemirnovG p =
      Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
        Fin.cases
          (Fin.cases ((legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * x) (fun _ ↦ 1) j)
          (fun r ↦ Fin.cases 1 (fun c ↦
            (vsemirnovX p r + vsemirnovX p c) / (1 + vsemirnovX p r * vsemirnovX p c)) j)
          i := by
  have h := vsemirnovG_mul_mid_mul_vsemirnovG hp (vsemirnovUTilde p x)
    (fun j ↦ by simp [Fin.succ_ne_zero])
    (fun i ↦ by simp [Fin.succ_ne_zero])
    (fun i j ↦ by simp [Fin.succ_ne_zero])
  simpa using h

private lemma vsemirnovG_mul_U_mul_vsemirnovG {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    vsemirnovG p * vsemirnovU p * vsemirnovG p =
      Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
        Fin.cases
          (Fin.cases (0 : ℂ) (fun _ ↦ 1) j)
          (fun r ↦ Fin.cases 1 (fun c ↦
            (vsemirnovX p r + vsemirnovX p c) / (1 + vsemirnovX p r * vsemirnovX p c)) j)
          i := by
  have h := vsemirnovG_mul_mid_mul_vsemirnovG hp (vsemirnovU p)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  simpa [vsemirnovU_zero_zero] using h

private lemma vsemirnovG_mul_vecMulVec_alpha_mul_vsemirnovG {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    vsemirnovG p * vecMulVec (vsemirnovAlpha p) (vsemirnovAlpha p) * vsemirnovG p =
      vecMulVec (Fin.cons 1 (vsemirnovX p)) (Fin.cons 1 (vsemirnovX p)) := by
  ext i j
  simp only [vsemirnovG, Matrix.mul_diagonal, Matrix.diagonal_mul, vecMulVec_apply]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp
    | succ c =>
      have hc : vsemirnovX p c ≠ 0 := vsemirnovX_ne_zero hp2 c
      simp only [Fin.cons_zero, Fin.cons_succ, vsemirnovAlpha_zero, vsemirnovAlpha_succ hp2]
      field_simp [hc]
  | succ r =>
    cases j using Fin.cases with
    | zero =>
      have hr : vsemirnovX p r ≠ 0 := vsemirnovX_ne_zero hp2 r
      simp only [Fin.cons_zero, Fin.cons_succ, vsemirnovAlpha_zero, vsemirnovAlpha_succ hp2]
      field_simp [hr]
    | succ c =>
      have hr : vsemirnovX p r ≠ 0 := vsemirnovX_ne_zero hp2 r
      have hc : vsemirnovX p c ≠ 0 := vsemirnovX_ne_zero hp2 c
      simp only [Fin.cons_succ, vsemirnovAlpha_succ hp2]
      field_simp [hr, hc]

/-- **Equation `\eqref{I+J}`**: the shifted difference of determinants after `G`-congruence equals
`-I - (y - 1) * J`. -/
theorem det_vsemirnovG_conj_sub_eq {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (x : ℂ) :
    let G := Matrix.diagonal (Fin.cons (1 : ℂ) (fun i ↦ (vsemirnovX p i)⁻¹))
    let y := (legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * x
    let uI : Fin ((p - 1) / 2 + 2) → ℂ := Fin.cons 1 (Fin.cons 0 (vsemirnovX p))
    let uJ : Fin ((p - 1) / 2 + 1) → ℂ := Fin.cons 0 (vsemirnovX p)
    (G * (vsemirnovUTilde p x + vecMulVec (vsemirnovAlpha p) (vsemirnovAlpha p)) * G).det -
        (G * vsemirnovUTilde p x * G).det =
      -(Matrix.of fun i j ↦ (uI i + uI j) / (1 + uI i * uI j)).det -
        (y - 1) * (Matrix.of fun i j ↦ (uJ i + uJ j) / (1 + uJ i * uJ j)).det := by
  dsimp only
  have hp2 : p ≠ 2 := mod_four_ne_two hp
  let n : ℕ := (p - 1) / 2
  let y : ℂ := (legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * x
  let M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    vsemirnovG p * vsemirnovUTilde p x * vsemirnovG p
  let w : Fin (n + 1) → ℂ := Fin.cons 1 (vsemirnovX p)
  let uI : Fin (n + 2) → ℂ := Fin.cons 1 (Fin.cons 0 (vsemirnovX p))
  let uJ : Fin (n + 1) → ℂ := Fin.cons 0 (vsemirnovX p)
  let MI : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
    Matrix.of fun i j ↦ (uI i + uI j) / (1 + uI i * uI j)
  let MJ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j ↦ (uJ i + uJ j) / (1 + uJ i * uJ j)
  let H : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
    Matrix.of fun i j ↦
      Fin.cases (Fin.cases (0 : ℂ) w j) (fun r ↦ Fin.cases (w r) (fun c ↦ M₀ r c) j) i
  have hconj :
      vsemirnovG p * (vsemirnovUTilde p x + vecMulVec (vsemirnovAlpha p) (vsemirnovAlpha p)) *
          vsemirnovG p = M₀ + vecMulVec w w := by
    rw [Matrix.mul_add, Matrix.add_mul, vsemirnovG_mul_vecMulVec_alpha_mul_vsemirnovG hp2]
  have hborder : (M₀ + vecMulVec w w).det - M₀.det = -H.det := by
    rw [Matrix.det_add_vecMulVec_adjugate, det_border_zero_vecMulVec w M₀]
    ring
  let e : Fin (n + 2) ≃ Fin (n + 2) := Equiv.swap 0 1
  have h1_succ : (1 : Fin (n + 2)) = Fin.succ 0 := Fin.ext (by simp)
  have hes_0 : e.symm 0 = Fin.succ 0 := by
    dsimp only [e]
    rw [Equiv.symm_swap, Equiv.swap_apply_left, h1_succ]
  have hes_1 : e.symm (Fin.succ 0) = 0 := by
    dsimp only [e]
    rw [Equiv.symm_swap, ← h1_succ, Equiv.swap_apply_right]
  have hes_2 (r : Fin n) : e.symm r.succ.succ = r.succ.succ := by
    dsimp only [e]
    rw [Equiv.symm_swap]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
      intro h
      rw [h1_succ] at h
      exact Fin.succ_ne_zero r (Fin.succ_injective _ h))
  have hM₀_val : M₀ = Matrix.of fun i j : Fin (n + 1) ↦
      Fin.cases (Fin.cases y (fun _ ↦ 1) j)
        (fun r ↦ Fin.cases 1 (fun c ↦
          (vsemirnovX p r + vsemirnovX p c) / (1 + vsemirnovX p r * vsemirnovX p c)) j) i :=
    vsemirnovG_mul_UTilde_mul_vsemirnovG hp x
  have hH_reindex : H.reindex e e = MI.updateCol 0 (Fin.cons y (fun _ ↦ 1)) := by
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    dsimp only [H, MI, w, uI]
    rw [hM₀_val]
    simp only [Matrix.of_apply]
    cases i using Fin.cases with
    | zero =>
      rw [hes_0]
      cases j using Fin.cases with
      | zero =>
        rw [hes_0, Matrix.updateCol_self]
        simp only [Fin.cases_zero, Fin.cases_succ, Fin.cons_zero]
      | succ j' =>
        rw [Matrix.updateCol_ne (Fin.succ_ne_zero j')]
        cases j' using Fin.cases with
        | zero =>
          rw [hes_1]
          simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero]
          norm_num
        | succ c =>
          rw [hes_2 c]
          simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
            Fin.cons_succ, one_mul]
          exact (div_self (one_add_vsemirnovX_ne_zero hp2 c)).symm
    | succ i' =>
      cases i' using Fin.cases with
      | zero =>
        rw [hes_1]
        cases j using Fin.cases with
        | zero =>
          rw [hes_0, Matrix.updateCol_self]
          simp only [Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ]
        | succ j' =>
          rw [Matrix.updateCol_ne (Fin.succ_ne_zero j')]
          cases j' using Fin.cases with
          | zero =>
            rw [hes_1]
            simp only [Matrix.of_apply, Fin.cases_zero, Fin.cons_zero, Fin.cons_succ]
            norm_num
          | succ c =>
            rw [hes_2 c]
            simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
              Fin.cons_succ, zero_add, zero_mul, add_zero, div_one]
      | succ r =>
        rw [hes_2 r]
        cases j using Fin.cases with
        | zero =>
          rw [hes_0, Matrix.updateCol_self]
          simp only [Fin.cases_zero, Fin.cases_succ, Fin.cons_succ]
        | succ j' =>
          rw [Matrix.updateCol_ne (Fin.succ_ne_zero j')]
          cases j' using Fin.cases with
          | zero =>
            rw [hes_1]
            simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
              Fin.cons_succ, add_zero, mul_zero, div_one]
          | succ c =>
            rw [hes_2 c]
            simp only [Matrix.of_apply, Fin.cases_succ, Fin.cons_succ]
  have hcol_split : (Fin.cons y (fun _ : Fin (n + 1) ↦ (1 : ℂ))) =
      (fun _ ↦ 1) + (y - 1) • Pi.single 0 1 := by
    ext i
    cases i using Fin.cases <;> simp
  have hMI_col0 : MI.updateCol 0 (fun _ ↦ 1) = MI := by
    ext i j
    by_cases hj : j = 0
    · subst hj
      simp only [Matrix.updateCol_self, MI, Matrix.of_apply, uI]
      cases i using Fin.cases with
      | zero => norm_num
      | succ i' =>
        cases i' using Fin.cases with
        | zero => norm_num
        | succ r =>
          have h1r : 1 + vsemirnovX p r ≠ 0 := one_add_vsemirnovX_ne_zero hp2 r
          simp only [Fin.cons_zero, Fin.cons_succ, mul_one]
          rw [add_comm (vsemirnovX p r) 1, div_self h1r]
    · simp [hj]
  have hMJ_sub : (MI.updateCol 0 (Pi.single 0 1)).submatrix Fin.succ Fin.succ = MJ := by
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succ_ne_zero c), MI, MJ,
      Matrix.of_apply, uI, uJ, Fin.cons_succ]
  have hsingle_det : (MI.updateCol 0 (Pi.single 0 1)).det = MJ.det := by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, pow_zero, Matrix.updateCol_self, Pi.single_eq_same, mul_one,
        one_mul, Fin.succAbove_zero]
      exact congrArg Matrix.det hMJ_sub
    · intro i _ hi
      simp [hi]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  have hH_det : H.det = MI.det + (y - 1) * MJ.det := by
    rw [← Matrix.det_reindex_self e H, hH_reindex, hcol_split, Matrix.det_updateCol_add,
      Matrix.det_updateCol_smul, hMI_col0, hsingle_det]
  change (vsemirnovG p * (vsemirnovUTilde p x +
      vecMulVec (vsemirnovAlpha p) (vsemirnovAlpha p)) * vsemirnovG p).det -
    (vsemirnovG p * vsemirnovUTilde p x * vsemirnovG p).det = -MI.det - (y - 1) * MJ.det
  rw [hconj, hborder, hH_det]
  ring

/-! ### 3. Evaluation of `I`, `J`, `\eqref{simple}`, and Theorem 1(i) -/

private lemma prod_one_add_vsemirnovX_sq {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (∏ i : Fin ((p - 1) / 2), (1 + vsemirnovX p i) ^ 2) =
      (-1 : ℂ) ^ (((p - 1) / 2) / 2) *
        vsemirnovZeta p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) / 2 : ℕ) : ℤ)) *
        ((realQuadBPrime p : ℂ) * (p : ℂ) +
          (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ)) := by
  have hc : (∏ i : Fin ((p - 1) / 2), (1 + vsemirnovX p i) ^ 2) =
      ∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 + (legendreSym p j : ℂ) * vsemirnovZeta p ^ (-(j : ℤ))) ^ 2 := by
    rw [← prod_fin_eq_prod_Icc_cast (fun j ↦ (1 + (legendreSym p j : ℂ) *
      vsemirnovZeta p ^ (-(j : ℤ))) ^ 2)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [vsemirnovX_apply]
  rw [hc, vsemirnovZeta_def]
  exact lemma_4_3_pos_neg hp

private lemma prod_one_sub_vsemirnovX_sq {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (∏ i : Fin ((p - 1) / 2), (1 - vsemirnovX p i) ^ 2) =
      (-1 : ℂ) ^ (((p - 1) / 2) / 2) *
        vsemirnovZeta p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) / 2 : ℕ) : ℤ)) *
        ((realQuadBPrime p : ℂ) * (p : ℂ) -
          (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ)) := by
  have hc : (∏ i : Fin ((p - 1) / 2), (1 - vsemirnovX p i) ^ 2) =
      ∏ j ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 - (legendreSym p j : ℂ) * vsemirnovZeta p ^ (-(j : ℤ))) ^ 2 := by
    rw [← prod_fin_eq_prod_Icc_cast (fun j ↦ (1 - (legendreSym p j : ℂ) *
      vsemirnovZeta p ^ (-(j : ℤ))) ^ 2)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [vsemirnovX_apply]
  rw [hc, vsemirnovZeta_def]
  exact lemma_4_3_neg_neg hp

private lemma vsemirnovZeta_neg_half_mul_sq {p : ℕ} (hp : p % 4 = 1) :
    vsemirnovZeta p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) / 2 : ℕ) : ℤ)) *
        vsemirnovZeta p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) / 2 : ℕ) : ℤ)) =
      vsemirnovZeta p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) : ℕ) : ℤ)) := by
  let m : ℕ := (p - 1) / 4
  have hn_eq : (p - 1) / 2 = 2 * m := by omega
  have hsum : ((p - 1) / 2) * ((p - 1) / 2 + 1) / 2 + ((p - 1) / 2) * ((p - 1) / 2 + 1) / 2 =
      ((p - 1) / 2) * ((p - 1) / 2 + 1) := by
    rw [hn_eq, show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring,
      Nat.mul_div_right _ (by decide)]
    ring
  rw [← zpow_add₀ (vsemirnovZeta_ne_zero p)]
  congr 1
  omega

/-- Evaluation of the `(n + 2) × (n + 2)` bordered Cauchy-sum determinant `I` for `p ≡ 1 (mod 4)`.
-/
theorem det_vsemirnovI_eq {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    let uI : Fin ((p - 1) / 2 + 2) → ℂ := Fin.cons 1 (Fin.cons 0 (vsemirnovX p))
    (Matrix.of fun i j ↦ (uI i + uI j) / (1 + uI i * uI j)).det =
      ((realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ) - (realQuadBPrime p : ℂ) * (p : ℂ)) *
        vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
        vsemirnovZeta p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) : ℕ) : ℤ)) *
        (legendreSym p 2 : ℂ) := by
  dsimp only
  have hp2 : p ≠ 2 := mod_four_ne_two hp
  let n : ℕ := (p - 1) / 2
  have hn_even : Even n := ⟨(p - 1) / 4, by omega⟩
  rw [det_borderedOneZero_cauchySumRatio (by norm_num) hn_even
    (one_add_vsemirnovX_ne_zero hp2) (one_add_vsemirnovX_mul_ne_zero hp2)]
  rw [mul_assoc _ _ (∏ i : Fin n, vsemirnovX p i ^ 2),
    mul_assoc _ (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (vsemirnovX p i - vsemirnovX p j) ^ 2),
    ← mul_assoc (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (vsemirnovX p i - vsemirnovX p j) ^ 2),
    prod_sub_sq_mul_prod_inv_one_add_mul_eq_f1_f2 hp2, prod_one_sub_vsemirnovX_sq hp]
  have hsign : (-1 : ℂ) ^ (n / 2 + 1) * (-1 : ℂ) ^ (n / 2) = -1 := by
    rw [← pow_add, show n / 2 + 1 + n / 2 = 2 * (n / 2) + 1 by ring, pow_add, pow_mul,
      neg_one_sq, one_pow, one_mul, pow_one]
  calc (-1 : ℂ) ^ (n / 2 + 1) *
        ((-1 : ℂ) ^ (n / 2) * vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
          ((realQuadBPrime p : ℂ) * (p : ℂ) - (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ))) *
        (vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
          ((legendreSym p 2 : ℂ) * vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ))))
      = ((-1 : ℂ) ^ (n / 2 + 1) * (-1 : ℂ) ^ (n / 2)) *
          ((realQuadBPrime p : ℂ) * (p : ℂ) - (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ)) *
          vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
          (vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
            vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ))) *
          (legendreSym p 2 : ℂ) := by ring
    _ = ((realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ) - (realQuadBPrime p : ℂ) * (p : ℂ)) *
          vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
          vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) * (legendreSym p 2 : ℂ) := by
        rw [hsign, vsemirnovZeta_neg_half_mul_sq hp]; ring

/-- Evaluation of the `(n + 1) × (n + 1)` bordered Cauchy-sum determinant `J` for `p ≡ 1 (mod 4)`.
-/
theorem det_vsemirnovJ_eq {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    let uJ : Fin ((p - 1) / 2 + 1) → ℂ := Fin.cons 0 (vsemirnovX p)
    (Matrix.of fun i j ↦ (uJ i + uJ j) / (1 + uJ i * uJ j)).det =
      (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ) * vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
        vsemirnovZeta p ^ (-((((p - 1) / 2) * ((p - 1) / 2 + 1) : ℕ) : ℤ)) *
        (legendreSym p 2 : ℂ) := by
  dsimp only
  have hp2 : p ≠ 2 := mod_four_ne_two hp
  let n : ℕ := (p - 1) / 2
  have hn_even : Even n := ⟨(p - 1) / 4, by omega⟩
  rw [det_borderedZero_cauchySumRatio (by norm_num) hn_even (one_add_vsemirnovX_mul_ne_zero hp2)]
  rw [mul_assoc _ _ (∏ i : Fin n, vsemirnovX p i ^ 2),
    mul_assoc _ (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (vsemirnovX p i - vsemirnovX p j) ^ 2),
    ← mul_assoc (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (vsemirnovX p i - vsemirnovX p j) ^ 2),
    prod_sub_sq_mul_prod_inv_one_add_mul_eq_f1_f2 hp2,
    prod_one_add_vsemirnovX_sq hp, prod_one_sub_vsemirnovX_sq hp]
  have hsign : (-1 : ℂ) ^ (n / 2) * (-1 : ℂ) ^ (n / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℂ) ^ (n / 2) * (2 : ℂ)⁻¹ *
        ((-1 : ℂ) ^ (n / 2) * vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
            ((realQuadBPrime p : ℂ) * (p : ℂ) + (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ)) -
          (-1 : ℂ) ^ (n / 2) * vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
            ((realQuadBPrime p : ℂ) * (p : ℂ) - (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ))) *
        (vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
          ((legendreSym p 2 : ℂ) * vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ))))
      = ((-1 : ℂ) ^ (n / 2) * (-1 : ℂ) ^ (n / 2)) *
          ((realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ)) *
          vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
          (vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
            vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ))) *
          (legendreSym p 2 : ℂ) := by ring
    _ = (realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ) * vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
          vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) * (legendreSym p 2 : ℂ) := by
        rw [hsign, vsemirnovZeta_neg_half_mul_sq hp]; ring

/-- **Equation `\eqref{simple}` over `ℂ` for `p ≡ 1 (mod 4)`**:
`det [x + ((i - j)/p)]_{1 ≤ i, j ≤ (p - 1) / 2} = (2/p) * b_p' - a_p' * x`. -/
theorem det_legendreSimpleMatrix_complex_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 1) (x : ℂ) :
    (legendreSimpleMatrix p x).det =
      (legendreSym p 2 : ℂ) * (realQuadBPrime p : ℂ) - (realQuadAPrime p : ℂ) * x := by
  have hp2 : p ≠ 2 := mod_four_ne_two hp
  let n : ℕ := (p - 1) / 2
  let m : ℕ := (p - 1) / 4
  have hn_eq : n = 2 * m := by omega
  have hG_conj :
      ((vsemirnovG p).det ^ 2) *
          ((vsemirnovUTilde p x + vecMulVec (vsemirnovAlpha p) (vsemirnovAlpha p)).det -
            (vsemirnovUTilde p x).det) =
        (vsemirnovG p * (vsemirnovUTilde p x + vecMulVec (vsemirnovAlpha p) (vsemirnovAlpha p)) *
            vsemirnovG p).det -
          (vsemirnovG p * vsemirnovUTilde p x * vsemirnovG p).det := by
    simp only [Matrix.det_mul]
    ring
  have hIJ := det_vsemirnovG_conj_sub_eq hp x
  change (vsemirnovG p * (vsemirnovUTilde p x + vecMulVec (vsemirnovAlpha p) (vsemirnovAlpha p)) *
      vsemirnovG p).det - (vsemirnovG p * vsemirnovUTilde p x * vsemirnovG p).det = _ at hIJ
  rw [det_vsemirnovI_eq hp, det_vsemirnovJ_eq hp] at hIJ
  have hG_sq : (vsemirnovG p).det ^ 2 = vsemirnovZeta p ^ (n * (n + 1)) := vsemirnovG_det_sq hp2
  have hG_ne : (vsemirnovG p).det ^ 2 ≠ 0 := pow_ne_zero 2 (vsemirnovG_det_ne_zero hp2)
  have hinv_zeta : (vsemirnovZeta p ^ (n * (n + 1)))⁻¹ =
      vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) := by
    rw [← zpow_natCast, ← _root_.zpow_neg]
  have hmul_z : vsemirnovZeta p ^ (n * (n + 1)) *
      vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) = 1 := by
    rw [← hinv_zeta, mul_inv_cancel₀ (pow_ne_zero _ (vsemirnovZeta_ne_zero p))]
  have hneg_IJ :
      -(((realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ) - (realQuadBPrime p : ℂ) * (p : ℂ)) *
            vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
            vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) * (legendreSym p 2 : ℂ)) -
          ((legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * x - 1) *
            ((realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ) * vsemirnovF1 p ^ 2 *
              (vsemirnovF2 p ^ 2)⁻¹ * vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
              (legendreSym p 2 : ℂ)) =
        ((legendreSym p 2 : ℂ) * (realQuadBPrime p : ℂ) - (realQuadAPrime p : ℂ) * x) *
          (p : ℂ) * vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
          vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) := by
    have h2sq := legendreSym_two_sq_complex hp2
    have hpsq : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
      rw [sq, sqrt_nat_mul_self_complex]
    calc -(((realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ) - (realQuadBPrime p : ℂ) * (p : ℂ)) *
            vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
            vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) * (legendreSym p 2 : ℂ)) -
          ((legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * x - 1) *
            ((realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ) * vsemirnovF1 p ^ 2 *
              (vsemirnovF2 p ^ 2)⁻¹ * vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
              (legendreSym p 2 : ℂ))
        = (-(realQuadAPrime p : ℂ) * x * (legendreSym p 2 : ℂ) ^ 2 * (Real.sqrt p : ℂ) ^ 2 +
            (realQuadBPrime p : ℂ) * (p : ℂ) * (legendreSym p 2 : ℂ)) *
            vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
            vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) := by ring
      _ = _ := by rw [h2sq, hpsq]; ring
  have halpha_adj :
      vsemirnovAlpha p ⬝ᵥ ((vsemirnovUTilde p x).adjugate *ᵥ vsemirnovAlpha p) =
        ((legendreSym p 2 : ℂ) * (realQuadBPrime p : ℂ) - (realQuadAPrime p : ℂ) * x) *
          (p : ℂ) * vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
          vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
          vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) := by
    rw [alpha_dot_adjugate_vsemirnovUTilde_mulVec_alpha]
    apply mul_left_cancel₀ hG_ne
    rw [hG_conj, hIJ, hneg_IJ, hG_sq]
    calc ((legendreSym p 2 : ℂ) * (realQuadBPrime p : ℂ) - (realQuadAPrime p : ℂ) * x) *
          (p : ℂ) * vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
          vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ))
        = ((legendreSym p 2 : ℂ) * (realQuadBPrime p : ℂ) - (realQuadAPrime p : ℂ) * x) *
            (p : ℂ) * vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
            vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
            (vsemirnovZeta p ^ (n * (n + 1)) *
              vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ))) := by rw [hmul_z, mul_one]
      _ = _ := by ring
  have hzeta_cancel :
      vsemirnovZeta p ^ (n ^ 2 / 2 + 2 * n * (n + 1)) *
          vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
          vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) =
        vsemirnovZeta p ^ ((p - 1) ^ 2 / 8) := by
    have hexp : n ^ 2 / 2 = (p - 1) ^ 2 / 8 := by
      rw [hn_eq, show p - 1 = 4 * m by omega,
        show (2 * m) ^ 2 = 2 * (2 * m ^ 2) by ring,
        show (4 * m) ^ 2 = 8 * (2 * m ^ 2) by ring,
        Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
    rw [show n ^ 2 / 2 + 2 * n * (n + 1) = n ^ 2 / 2 + n * (n + 1) + n * (n + 1) by ring,
      pow_add, pow_add, hexp]
    calc vsemirnovZeta p ^ ((p - 1) ^ 2 / 8) * vsemirnovZeta p ^ (n * (n + 1)) *
          vsemirnovZeta p ^ (n * (n + 1)) * vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
          vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ))
        = vsemirnovZeta p ^ ((p - 1) ^ 2 / 8) *
            (vsemirnovZeta p ^ (n * (n + 1)) * vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ))) *
            (vsemirnovZeta p ^ (n * (n + 1)) * vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ))) := by
          ring
      _ = vsemirnovZeta p ^ ((p - 1) ^ 2 / 8) := by rw [hmul_z, mul_one, mul_one]
  have hp_pow : (p : ℂ) ^ m * (p : ℂ) = (p : ℂ) ^ ((p + 3) / 4) := by
    rw [show (p + 3) / 4 = m + 1 by omega, pow_succ]
  rw [← det_vsemirnovRMatrix_eq_det_legendreSimpleMatrix, det_vsemirnovRMatrix_eq_alpha_adj hp x,
    halpha_adj]
  calc (p : ℂ) ^ m * vsemirnovZeta p ^ (n ^ 2 / 2 + 2 * n * (n + 1)) *
        (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
        (((legendreSym p 2 : ℂ) * (realQuadBPrime p : ℂ) - (realQuadAPrime p : ℂ) * x) *
          (p : ℂ) * vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
          vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
          vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)))
      = ((legendreSym p 2 : ℂ) * (realQuadBPrime p : ℂ) - (realQuadAPrime p : ℂ) * x) *
          ((vsemirnovZeta p ^ (n ^ 2 / 2 + 2 * n * (n + 1)) *
              vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
              vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ))) *
            ((p : ℂ) ^ m * (p : ℂ)) * (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
            vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹) := by ring
    _ = ((legendreSym p 2 : ℂ) * (realQuadBPrime p : ℂ) - (realQuadAPrime p : ℂ) * x) *
          (vsemirnovZeta p ^ ((p - 1) ^ 2 / 8) * (p : ℂ) ^ ((p + 3) / 4) *
            (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
            vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹) := by rw [hzeta_cancel, hp_pow]
    _ = (legendreSym p 2 : ℂ) * (realQuadBPrime p : ℂ) - (realQuadAPrime p : ℂ) * x := by
        rw [vsemirnov_eq_4_10 hp, mul_one]

/-- **Equation `\eqref{simple}` over an arbitrary commutative ring `R` for `p ≡ 1 (mod 4)`**:
`(legendreSimpleMatrix p x).det = (2/p) * b_p' - a_p' * x`. -/
theorem det_legendreSimpleMatrix_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {R : Type*} [CommRing R] (x : R) :
    (legendreSimpleMatrix p x).det =
      (legendreSym p 2 : R) * (realQuadBPrimeInt p : R) - (realQuadAPrimeInt p : R) * x := by
  have hp2 : p ≠ 2 := mod_four_ne_two hp
  let a : ℤ := legendreSym p 2 * realQuadBPrimeInt p
  let b : ℤ := -realQuadAPrimeInt p
  have ha_C : (a : ℂ) = (legendreSym p 2 : ℂ) * (realQuadBPrime p : ℂ) := by
    dsimp only [a]
    push_cast
    rw [← Rat.cast_intCast (realQuadBPrimeInt p), intCast_realQuadBPrimeInt hp]
  have hb_C : (b : ℂ) = -(realQuadAPrime p : ℂ) := by
    dsimp only [b]
    push_cast
    rw [← Rat.cast_intCast (realQuadAPrimeInt p), intCast_realQuadAPrimeInt hp]
  have h0 : (legendreSimpleMatrix p (0 : ℂ)).det = (a : ℂ) := by
    rw [det_legendreSimpleMatrix_complex_of_mod_four_eq_one hp 0, mul_zero, sub_zero, ha_C]
  have h1 : (legendreSimpleMatrix p (1 : ℂ)).det = ((a + b : ℤ) : ℂ) := by
    rw [det_legendreSimpleMatrix_complex_of_mod_four_eq_one hp 1, mul_one, Int.cast_add,
      ha_C, hb_C]
    ring
  rw [det_legendreSimpleMatrix_commRing_of_charZero hp2 (S := ℂ) a b h0 h1 x]
  dsimp only [a, b]
  push_cast
  ring

/-- **Theorem 1(i) (`\label{main1}`) over an arbitrary commutative ring `R`**:
for `p ≡ 1 (mod 4)`,
`det [x + ((i - j)/p) + (i/p) y + (j/p) z + (ij/p) w]_{0 ≤ i, j ≤ (p - 3) / 2}` equals
`((y + 1)(z + 1) - wx)(2/p) b_p' - a_p' x`. -/
theorem theorem1_part1_commRing {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {R : Type*} [CommRing R] (x y z w : R) :
    (legendreComboMatrix p x y z w).det =
      ((y + 1) * (z + 1) - w * x) * (legendreSym p 2 : R) * (realQuadBPrimeInt p : R) -
        (realQuadAPrimeInt p : R) * x :=
  theorem1_part1_commRing_of_simple hp
    (fun k ↦ det_legendreSimpleMatrix_of_mod_four_eq_one hp (k : ℤ)) x y z w

/-- **Theorem 1(i) (`\label{main1}`) over an arbitrary field `F`**: for `p ≡ 1 (mod 4)`,
`det [x + ((i - j)/p) + (i/p) y + (j/p) z + (ij/p) w]_{0 ≤ i, j ≤ (p - 3) / 2}` equals
`((y + 1)(z + 1) - wx)(2/p) b_p' - a_p' x`. -/
theorem theorem1_part1_field {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {F : Type*} [Field F] (x y z w : F) :
    (legendreComboMatrix p x y z w).det =
      ((y + 1) * (z + 1) - w * x) * (legendreSym p 2 : F) * (realQuadBPrime p : F) -
        (realQuadAPrime p : F) * x :=
  theorem1_part1_field_of_simple hp
    (fun k ↦ det_legendreSimpleMatrix_of_mod_four_eq_one hp (k : ℤ)) x y z w

/-! ### 4. Vsemirnov's `\eqref{evil}` for `p ≡ 1 (mod 4)` -/

private lemma sum_Ioi_card (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
  have h2 : ∀ m : ℕ, 2 * ∑ i : Fin m, (Finset.Ioi i).card = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have h0 : (Finset.Ioi (0 : Fin (k + 1))).card = k := by
        rw [Fin.Ioi_zero_eq_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hs :
          ∑ i : Fin k, (Finset.Ioi i.succ).card = ∑ i : Fin k, (Finset.Ioi i).card :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Fin.finsetImage_succ_Ioi,
            Finset.card_image_of_injective _ (Fin.succ_injective k)]
      rw [Fin.sum_univ_succ, h0, hs, mul_add, ih]
      rcases k with _ | k'
      · simp
      · simp only [Nat.add_sub_cancel]; ring
  rw [← h2 n, Nat.mul_div_right _ (by decide)]

/-- Cauchy-type determinant of `[1 / (1 + x_i * x_j)]` for Vsemirnov's sequence
`x = vsemirnovX p`. -/
theorem det_one_add_vsemirnovX_mul_inv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (Matrix.of fun i j : Fin ((p - 1) / 2) ↦ (1 + vsemirnovX p i * vsemirnovX p j)⁻¹).det =
      (-1 : ℂ) ^ (((p - 1) / 2) * ((p - 1) / 2 - 1) / 2) *
        (∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, (vsemirnovX p i - vsemirnovX p j) ^ 2) *
        (∏ i : Fin ((p - 1) / 2), ∏ j : Fin ((p - 1) / 2),
          (1 + vsemirnovX p i * vsemirnovX p j)⁻¹) := by
  let x : Fin ((p - 1) / 2) → ℂ := vsemirnovX p
  have hx_ne : ∀ i : Fin ((p - 1) / 2), x i ≠ 0 := vsemirnovX_ne_zero hp2
  have hxx : ∀ i j : Fin ((p - 1) / 2), 1 + x i * x j ≠ 0 := one_add_vsemirnovX_mul_ne_zero hp2
  have hcauchy_ne : ∀ i j : Fin ((p - 1) / 2), (x i)⁻¹ + x j ≠ 0 := fun i j h0 ↦ by
    have hm : x i * ((x i)⁻¹ + x j) = 0 := by rw [h0, mul_zero]
    rw [mul_add, mul_inv_cancel₀ (hx_ne i)] at hm
    exact hxx i j hm
  have hmat :
      (Matrix.of fun i j : Fin ((p - 1) / 2) ↦ (1 + x i * x j)⁻¹) =
        Matrix.of fun i j ↦ (x i)⁻¹ * Matrix.cauchyMatrix (fun r ↦ (x r)⁻¹) x i j := by
    ext i j
    simp only [Matrix.of_apply, Matrix.cauchyMatrix_apply]
    have hxi := hx_ne i
    have h1 := hxx i j
    have hc := hcauchy_ne i j
    field_simp
  have hden_split :
      (∏ i : Fin ((p - 1) / 2), ∏ j : Fin ((p - 1) / 2), ((x i)⁻¹ + x j)) =
        (∏ i : Fin ((p - 1) / 2), (x i)⁻¹ ^ ((p - 1) / 2)) *
          ∏ i : Fin ((p - 1) / 2), ∏ j : Fin ((p - 1) / 2), (1 + x i * x j) := by
    have hrow (i : Fin ((p - 1) / 2)) :
        (∏ j : Fin ((p - 1) / 2), ((x i)⁻¹ + x j)) =
          (x i)⁻¹ ^ ((p - 1) / 2) * ∏ j : Fin ((p - 1) / 2), (1 + x i * x j) := by
      have hfac (j : Fin ((p - 1) / 2)) : (x i)⁻¹ + x j = (x i)⁻¹ * (1 + x i * x j) := by
        have hxi := hx_ne i
        field_simp
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    simp_rw [hrow, Finset.prod_mul_distrib]
  have hnum_split :
      (∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, ((x j)⁻¹ - (x i)⁻¹) * (x j - x i)) =
        (-1 : ℂ) ^ (((p - 1) / 2) * ((p - 1) / 2 - 1) / 2) *
          (∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
          (∏ i : Fin ((p - 1) / 2), x i)⁻¹ ^ ((p - 1) / 2 - 1) := by
    have hfac (i j : Fin ((p - 1) / 2)) : ((x j)⁻¹ - (x i)⁻¹) * (x j - x i) =
        (-1 : ℂ) * (x i - x j) ^ 2 * (x i * x j)⁻¹ := by
      have hxi := hx_ne i
      have hxj := hx_ne j
      field_simp
      ring
    have hneg : (∏ i : Fin ((p - 1) / 2), ∏ _j ∈ Finset.Ioi i, (-1 : ℂ)) =
        (-1 : ℂ) ^ (((p - 1) / 2) * ((p - 1) / 2 - 1) / 2) := by
      have hconst (i : Fin ((p - 1) / 2)) :
          ∏ _j ∈ Finset.Ioi i, (-1 : ℂ) = (-1 : ℂ) ^ (Finset.Ioi i).card :=
        Finset.prod_const _
      simp_rw [hconst, Finset.prod_pow_eq_pow_sum, sum_Ioi_card]
    simp_rw [hfac, Finset.prod_mul_distrib, hneg, Finset.prod_inv_distrib, prod_Ioi_mul_fin,
      inv_pow]
  have hP_ne : (∏ i : Fin ((p - 1) / 2), x i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx_ne i
  have hcancel : (∏ i : Fin ((p - 1) / 2), (x i)⁻¹) *
      (∏ i : Fin ((p - 1) / 2), x i)⁻¹ ^ ((p - 1) / 2 - 1) *
      (∏ i : Fin ((p - 1) / 2), (x i)⁻¹ ^ ((p - 1) / 2))⁻¹ = 1 := by
    have hP_inv : (∏ i : Fin ((p - 1) / 2), (x i)⁻¹) = (∏ i : Fin ((p - 1) / 2), x i)⁻¹ := by
      rw [Finset.prod_inv_distrib]
    have hPn : (∏ i : Fin ((p - 1) / 2), (x i)⁻¹ ^ ((p - 1) / 2)) =
        (∏ i : Fin ((p - 1) / 2), x i)⁻¹ ^ ((p - 1) / 2) := by
      rw [Finset.prod_pow, Finset.prod_inv_distrib]
    have hp_gt : 2 < p := Nat.lt_of_le_of_ne (Fact.out : p.Prime).two_le hp2.symm
    have hn_pos : 1 ≤ (p - 1) / 2 := by omega
    rw [hP_inv, hPn, ← pow_succ', Nat.sub_add_cancel hn_pos,
      mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hP_ne))]
  rw [hmat, Matrix.det_mul_column, Matrix.det_cauchyMatrix hcauchy_ne, hnum_split, hden_split,
    div_eq_mul_inv, mul_inv, mul_comm ((∏ i : Fin ((p - 1) / 2), (x i)⁻¹ ^ ((p - 1) / 2))⁻¹)]
  calc (∏ i : Fin ((p - 1) / 2), (x i)⁻¹) *
        ((-1 : ℂ) ^ (((p - 1) / 2) * ((p - 1) / 2 - 1) / 2) *
            (∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
            (∏ i : Fin ((p - 1) / 2), x i)⁻¹ ^ ((p - 1) / 2 - 1) *
          ((∏ i : Fin ((p - 1) / 2), ∏ j : Fin ((p - 1) / 2), (1 + x i * x j))⁻¹ *
            (∏ i : Fin ((p - 1) / 2), (x i)⁻¹ ^ ((p - 1) / 2))⁻¹))
      = ((∏ i : Fin ((p - 1) / 2), (x i)⁻¹) *
            (∏ i : Fin ((p - 1) / 2), x i)⁻¹ ^ ((p - 1) / 2 - 1) *
            (∏ i : Fin ((p - 1) / 2), (x i)⁻¹ ^ ((p - 1) / 2))⁻¹) *
          ((-1 : ℂ) ^ (((p - 1) / 2) * ((p - 1) / 2 - 1) / 2) *
            (∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
            (∏ i : Fin ((p - 1) / 2), ∏ j : Fin ((p - 1) / 2), (1 + x i * x j))⁻¹) := by ring
    _ = (-1 : ℂ) ^ (((p - 1) / 2) * ((p - 1) / 2 - 1) / 2) *
          (∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
          (∏ i : Fin ((p - 1) / 2), ∏ j : Fin ((p - 1) / 2), (1 + x i * x j)⁻¹) := by
        rw [hcancel, one_mul]
        simp only [Finset.prod_inv_distrib]

private lemma det_vsemirnovU_eq_neg_J {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    let uJ : Fin ((p - 1) / 2 + 1) → ℂ := Fin.cons 0 (vsemirnovX p)
    (vsemirnovU p).det = -(Matrix.of fun i j ↦ (uJ i + uJ j) / (1 + uJ i * uJ j)).det := by
  dsimp only
  have hp2 : p ≠ 2 := mod_four_ne_two hp
  let m : ℕ := (p - 1) / 4
  have hn_eq : (p - 1) / 2 = 2 * m := by omega
  let x : Fin ((p - 1) / 2) → ℂ := vsemirnovX p
  let A : Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℂ :=
    Matrix.of fun i j ↦ (x i + x j) / (1 + x i * x j)
  have hG_U_G_mat : vsemirnovG p * vsemirnovU p * vsemirnovG p =
      Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
        Fin.cases (Fin.cases (0 : ℂ) (fun _ ↦ 1) j)
          (fun r ↦ Fin.cases 1 (fun c ↦ A r c) j) i := by
    rw [vsemirnovG_mul_U_mul_vsemirnovG hp]
    rfl
  have hG_U_G : (vsemirnovG p * vsemirnovU p * vsemirnovG p).det =
      A.det - (A + vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)).det := by
    rw [hG_U_G_mat, det_border_zero_vecMulVec (fun _ ↦ (1 : ℂ)) A,
      Matrix.det_add_vecMulVec_adjugate A (fun _ ↦ 1) (fun _ ↦ 1)]
    ring
  have hAp1 : A + vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) =
      Matrix.of fun i j ↦ (1 + x i) *
        (Matrix.of (fun r c : Fin ((p - 1) / 2) ↦
          (1 + x c) *
            (Matrix.of (fun a b : Fin ((p - 1) / 2) ↦ (1 + x a * x b)⁻¹)) r c) i j) := by
    ext i j
    simp only [A, Matrix.add_apply, Matrix.of_apply, vecMulVec_apply, mul_one]
    have h1 : 1 + x i * x j ≠ 0 := one_add_vsemirnovX_mul_ne_zero hp2 i j
    rw [← div_eq_mul_inv, ← mul_div_assoc, eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1,
      one_mul]
    ring
  have hAp1_det : (A + vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)).det =
      (-1 : ℂ) ^ (((p - 1) / 2) * ((p - 1) / 2 - 1) / 2) *
        (∏ i : Fin ((p - 1) / 2), (1 + x i) ^ 2) *
        (∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
        (∏ i : Fin ((p - 1) / 2), ∏ j : Fin ((p - 1) / 2), (1 + x i * x j)⁻¹) := by
    rw [hAp1, Matrix.det_mul_column, Matrix.det_mul_row, det_one_add_vsemirnovX_mul_inv hp2,
      ← mul_assoc (∏ i : Fin ((p - 1) / 2), (1 + x i)), ← Finset.prod_mul_distrib]
    simp_rw [← sq]
    ring
  have hA_det : A.det =
      (-1 : ℂ) ^ (((p - 1) / 2) * ((p - 1) / 2 - 1) / 2) * (2 : ℂ)⁻¹ *
        (∏ i : Fin ((p - 1) / 2), (1 + x i) ^ 2 +
          (-1 : ℂ) ^ ((p - 1) / 2) * ∏ i : Fin ((p - 1) / 2), (1 - x i) ^ 2) *
        (∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
        (∏ i : Fin ((p - 1) / 2), ∏ j : Fin ((p - 1) / 2), (1 + x i * x j)⁻¹) :=
    det_cauchySumRatio_self (by norm_num) (one_add_vsemirnovX_mul_ne_zero hp2)
  have hsign1 :
      (-1 : ℂ) ^ (((p - 1) / 2) * ((p - 1) / 2 - 1) / 2) = (-1 : ℂ) ^ ((p - 1) / 2 / 2) := by
    have hdiv : ((p - 1) / 2) * ((p - 1) / 2 - 1) / 2 = 2 * (m * (m - 1)) + m := by
      rw [hn_eq]
      rcases m with _ | m'
      · simp
      · have hm1 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
        rw [hm1, show 2 * (m' + 1) * (2 * m' + 1) =
            2 * (2 * ((m' + 1) * m') + (m' + 1)) by ring,
          Nat.mul_div_right _ (by decide)]
        simp only [Nat.add_sub_cancel]
    rw [hdiv, show (p - 1) / 2 / 2 = m by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have heven_n : (-1 : ℂ) ^ ((p - 1) / 2) = 1 := Even.neg_one_pow ⟨m, by omega⟩
  have hsub_det : (vsemirnovG p * vsemirnovU p * vsemirnovG p).det =
      -(((-1 : ℂ) ^ ((p - 1) / 2 / 2) * (2 : ℂ)⁻¹ *
          (∏ i : Fin ((p - 1) / 2), (1 + x i) ^ 2 - ∏ i : Fin ((p - 1) / 2), (1 - x i) ^ 2) *
          (∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
          (∏ i : Fin ((p - 1) / 2), ∏ j : Fin ((p - 1) / 2), (1 + x i * x j)⁻¹))) := by
    rw [hG_U_G, hA_det, hAp1_det, hsign1, heven_n, one_mul]
    ring
  have hJ_det := det_borderedZero_cauchySumRatio (K := ℂ) (n := (p - 1) / 2) (x := x)
    (by norm_num) ⟨m, by omega⟩ (one_add_vsemirnovX_mul_ne_zero hp2)
  have hG_sq : (vsemirnovG p).det ^ 2 = (∏ i : Fin ((p - 1) / 2), x i ^ 2)⁻¹ := by
    rw [vsemirnovG_det_sq hp2, prod_vsemirnovX_sq_local hp2, _root_.zpow_neg, inv_inv,
      zpow_natCast]
  have hG_ne : (vsemirnovG p).det ^ 2 ≠ 0 := pow_ne_zero 2 (vsemirnovG_det_ne_zero hp2)
  have hPx_ne : (∏ i : Fin ((p - 1) / 2), x i ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 2 (vsemirnovX_ne_zero hp2 i)
  let MJ : Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
    Matrix.of fun i j ↦
      ((Fin.cons 0 x : Fin ((p - 1) / 2 + 1) → ℂ) i +
          (Fin.cons 0 x : Fin ((p - 1) / 2 + 1) → ℂ) j) /
        (1 + (Fin.cons 0 x : Fin ((p - 1) / 2 + 1) → ℂ) i *
          (Fin.cons 0 x : Fin ((p - 1) / 2 + 1) → ℂ) j)
  have hmul : (vsemirnovG p).det ^ 2 * (vsemirnovU p).det =
      (vsemirnovG p).det ^ 2 * (-MJ.det) := by
    calc (vsemirnovG p).det ^ 2 * (vsemirnovU p).det
        = (vsemirnovG p * vsemirnovU p * vsemirnovG p).det := by
          simp only [Matrix.det_mul]; ring
      _ = (∏ i : Fin ((p - 1) / 2), x i ^ 2)⁻¹ * (-MJ.det) := by
          rw [hsub_det, show MJ.det = _ from hJ_det, mul_neg, neg_inj]
          calc
            (-1 : ℂ) ^ ((p - 1) / 2 / 2) * (2 : ℂ)⁻¹ *
                (∏ i : Fin ((p - 1) / 2), (1 + x i) ^ 2 -
                  ∏ i : Fin ((p - 1) / 2), (1 - x i) ^ 2) *
                (∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
                (∏ i : Fin ((p - 1) / 2), ∏ j : Fin ((p - 1) / 2), (1 + x i * x j)⁻¹)
              = (∏ i : Fin ((p - 1) / 2), x i ^ 2)⁻¹ *
                  ((∏ i : Fin ((p - 1) / 2), x i ^ 2) *
                    ((-1 : ℂ) ^ ((p - 1) / 2 / 2) * (2 : ℂ)⁻¹ *
                      (∏ i : Fin ((p - 1) / 2), (1 + x i) ^ 2 -
                        ∏ i : Fin ((p - 1) / 2), (1 - x i) ^ 2) *
                      (∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
                      (∏ i : Fin ((p - 1) / 2), ∏ j : Fin ((p - 1) / 2), (1 + x i * x j)⁻¹))) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hPx_ne, one_mul]
            _ = _ := by ring
      _ = (vsemirnovG p).det ^ 2 * (-MJ.det) := by rw [hG_sq]
  exact mul_left_cancel₀ hG_ne hmul

/-- **Vsemirnov's `\eqref{evil}` for `p ≡ 1 (mod 4)`** over any commutative ring `R`:
`det [((i - j)/p)]_{0 ≤ i, j ≤ (p - 1) / 2} = -a_p'`. -/
theorem det_legendreDiff_full_eq_neg_aPrime_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 1) {R : Type*} [CommRing R] :
    (Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
      (legendreSym p ((i.val : ℤ) - j.val) : R)).det = -(realQuadAPrimeInt p : R) := by
  have hp2 : p ≠ 2 := mod_four_ne_two hp
  let n : ℕ := (p - 1) / 2
  let m : ℕ := (p - 1) / 4
  have hn_eq : n = 2 * m := by omega
  have hp_eq : p = 4 * m + 1 := by omega
  have hC :
      (Matrix.of fun i j : Fin (n + 1) ↦ (legendreSym p ((i.val : ℤ) - j.val) : ℂ)).det =
        -(realQuadAPrime p : ℂ) := by
    have hlam : vsemirnovLambda p ^ (n + 1) =
        (legendreSym p 2 : ℂ) * (p : ℂ) ^ m * (Real.sqrt p : ℂ) *
          vsemirnovZeta p ^ (2 * m ^ 2 + m) := by
      rw [vsemirnovLambda_of_mod_four_eq_one hp, hn_eq, pow_succ, mul_pow, mul_pow,
        pow_mul (legendreSym p 2 : ℂ) 2 m, legendreSym_two_sq_complex hp2, one_pow, one_mul,
        pow_mul (Real.sqrt p : ℂ) 2 m, ← Complex.ofReal_pow,
        Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
      calc (p : ℂ) ^ m * (vsemirnovZeta p ^ ((p - 1) / 4)) ^ (2 * m) *
            ((legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * vsemirnovZeta p ^ ((p - 1) / 4))
          = (legendreSym p 2 : ℂ) * (p : ℂ) ^ m * (Real.sqrt p : ℂ) *
              (vsemirnovZeta p ^ (m * (2 * m)) * vsemirnovZeta p ^ m) := by
            rw [← pow_mul, show (p - 1) / 4 = m from rfl]; ring
        _ = _ := by rw [← pow_add, show m * (2 * m) + m = 2 * m ^ 2 + m by ring]
    have hzeta_eq :
        vsemirnovZeta p ^ (2 * m ^ 2 + m) * vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) =
          vsemirnovZeta p ^ ((p - 1) ^ 2 / 8) := by
      have hdiv : (p - 1) ^ 2 / 8 = 2 * m ^ 2 := by
        rw [show p - 1 = 4 * m by omega, show (4 * m) ^ 2 = 8 * (2 * m ^ 2) by ring,
          Nat.mul_div_right _ (by decide)]
      have hdiff_eq : vsemirnovZeta p ^ (((2 * m ^ 2 + m : ℕ) : ℤ) + -((n * (n + 1) : ℕ) : ℤ) -
          ((2 * m ^ 2 : ℕ) : ℤ)) = 1 := by
        rw [vsemirnovZeta_zpow_eq_one_iff]
        refine ⟨-(m : ℤ), ?_⟩
        push_cast
        rw [hn_eq, hp_eq]
        push_cast
        ring
      rw [← zpow_natCast (vsemirnovZeta p) (2 * m ^ 2 + m),
        ← zpow_add₀ (vsemirnovZeta_ne_zero p),
        ← zpow_natCast (vsemirnovZeta p) ((p - 1) ^ 2 / 8), hdiv]
      rw [zpow_sub₀ (vsemirnovZeta_ne_zero p),
        div_eq_one_iff_eq (zpow_ne_zero _ (vsemirnovZeta_ne_zero p))] at hdiff_eq
      exact hdiff_eq
    have hp_pow : (p : ℂ) ^ m * (p : ℂ) = (p : ℂ) ^ ((p + 3) / 4) := by
      rw [show (p + 3) / 4 = m + 1 by omega, pow_succ]
    rw [legendreDiffMatrix_neg_eq_vsemirnov_transpose hp2, Matrix.det_transpose,
      Matrix.det_smul, Fintype.card_fin,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      det_vsemirnovU_eq_neg_J hp, det_vsemirnovJ_eq hp, hlam]
    calc (legendreSym p 2 : ℂ) * (p : ℂ) ^ m * (Real.sqrt p : ℂ) *
          vsemirnovZeta p ^ (2 * m ^ 2 + m) *
          ((vsemirnovV p).det * (vsemirnovD p).det *
            -((realQuadAPrime p : ℂ) * (Real.sqrt p : ℂ) * vsemirnovF1 p ^ 2 *
              (vsemirnovF2 p ^ 2)⁻¹ * vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
              (legendreSym p 2 : ℂ)) * (vsemirnovD p).det * (vsemirnovV p).det)
        = -(realQuadAPrime p : ℂ) * ((legendreSym p 2 : ℂ) ^ 2) *
            ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) * (p : ℂ) ^ m) *
            (vsemirnovZeta p ^ (2 * m ^ 2 + m) * vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ))) *
            (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
            vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ := by ring
      _ = -(realQuadAPrime p : ℂ) *
            (vsemirnovZeta p ^ ((p - 1) ^ 2 / 8) * (p : ℂ) ^ ((p + 3) / 4) *
              (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
              vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹) := by
          rw [legendreSym_two_sq_complex hp2, sqrt_nat_mul_self_complex, mul_comm (p : ℂ), hp_pow,
            hzeta_eq]
          ring
      _ = -(realQuadAPrime p : ℂ) := by rw [vsemirnov_eq_4_10 hp, mul_one]
  have hZ :
      (Matrix.of fun i j : Fin (n + 1) ↦ legendreSym p ((i.val : ℤ) - j.val)).det =
        -realQuadAPrimeInt p := by
    apply Int.cast_injective (α := ℂ)
    have hmap := (Int.castRingHom ℂ).map_det
      (Matrix.of fun i j : Fin (n + 1) ↦ legendreSym p ((i.val : ℤ) - j.val))
    have hmat : (Int.castRingHom ℂ).mapMatrix
        (Matrix.of fun i j : Fin (n + 1) ↦ legendreSym p ((i.val : ℤ) - j.val)) =
        Matrix.of fun i j : Fin (n + 1) ↦ (legendreSym p ((i.val : ℤ) - j.val) : ℂ) := by
      ext i j; rfl
    rw [hmat, hC] at hmap
    change (Int.castRingHom ℂ)
        (Matrix.of fun i j : Fin (n + 1) ↦ legendreSym p ((i.val : ℤ) - j.val)).det =
      ((-realQuadAPrimeInt p : ℤ) : ℂ)
    rw [hmap, Int.cast_neg, ← Rat.cast_intCast (realQuadAPrimeInt p),
      intCast_realQuadAPrimeInt hp]
  let φ : ℤ →+* R := Int.castRingHom R
  have hmapR : (Matrix.of fun i j : Fin (n + 1) ↦ (legendreSym p ((i.val : ℤ) - j.val) : R)) =
      φ.mapMatrix (Matrix.of fun i j : Fin (n + 1) ↦ legendreSym p ((i.val : ℤ) - j.val)) := by
    ext i j; rfl
  rw [hmapR, ← φ.map_det, hZ]
  simp [φ]

end Papers.arxiv_2408_07034
