module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Keqin Liu, Zhi-Wei Sun, and Li-Yuan Wang, "On a determinant involving linear combinations of
Legendre symbols", arXiv:2408.07034, https://arxiv.org/abs/2408.07034. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_07034.CaseOneModFour
public import Papers.arxiv_2408_07034.CaseThreeModFour
public import Papers.arxiv_2408_07034.MatrixPrelims
public import Papers.arxiv_2408_07034.QuadraticFieldParams
public import Papers.arxiv_2408_07034.SectionTwoReduction
public import Papers.arxiv_2408_07034.VsemirnovDecomp
public import Papers.arxiv_2408_07034.VsemirnovMatrixEq
public import Papers.arxiv_2408_07034.VsemirnovProducts

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Main Theorems and Unified Determinant Evaluations (`arXiv:2408.07034`)

This top-level module completes and unifies all main results of Keqin Liu, Zhi-Wei Sun, and
Li-Yuan Wang, *On a determinant involving linear combinations of Legendre symbols*
(`arXiv:2408.07034`):

1. **Wang–Wu's `\eqref{Mp}` for `p ≡ 1 (mod 4)` and unified `\eqref{Mp}`**: completes the evaluation
   `det M_p = (-1)^((p - 1)/4)` for primes `p ≡ 1 (mod 4)` over every commutative ring `R`,
   and unifies it with `det_sunMpMatrix_mod_four_eq_three` (`p > 3`, `p ≡ 3 (mod 4)`).
2. **Unified Section 1 & 2 theorem suite**: unifies Vsemirnov's `\eqref{evil}`, `\eqref{simple}`,
   `\eqref{-w}`, `\eqref{no-w}`, Theorem 1 (`\label{Th1}`, `\eqref{main1}`, `\eqref{main3}`), and
   the Matrix-Determinant Lemma (`\label{mdl}`) over arbitrary commutative rings and fields.
3. **Concrete non-vacuity and numerical witnesses**: verifies concrete instances at `p = 3`,
   `p = 5` (including exact determination `a_5' = 2`, `b_5' = 1`), and `p = 7`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2408_07034.det_sunMpMatrix_mod_four_eq_one`,
  `Papers.arxiv_2408_07034.det_sunMpMatrix`
* `Papers.arxiv_2408_07034.det_legendreDiff_full_commRing`,
  `Papers.arxiv_2408_07034.det_legendreDiff_full_field`
* `Papers.arxiv_2408_07034.det_legendreSimpleMatrix_commRing`,
  `Papers.arxiv_2408_07034.det_legendreSimpleMatrix_field`
* `Papers.arxiv_2408_07034.det_legendreComboMatrix_zero_w_commRing`,
  `Papers.arxiv_2408_07034.det_legendreComboMatrix_zero_w_field`,
  `Papers.arxiv_2408_07034.det_legendreComboMatrix_zero_xw_commRing`,
  `Papers.arxiv_2408_07034.det_legendreComboMatrix_zero_xw_field`
* `Papers.arxiv_2408_07034.theorem1_commRing`, `Papers.arxiv_2408_07034.theorem1_field`
* `Papers.arxiv_2408_07034.matrix_determinant_lemma`
* `Papers.arxiv_2408_07034.realQuadBPrimeInt_five`,
  `Papers.arxiv_2408_07034.realQuadAPrimeInt_five`,
  `Papers.arxiv_2408_07034.theorem1_sanity_p3`,
  `Papers.arxiv_2408_07034.theorem1_sanity_p5`,
  `Papers.arxiv_2408_07034.theorem1_sanity_p7`,
  `Papers.arxiv_2408_07034.sunMpMatrix_sanity_p5`,
  `Papers.arxiv_2408_07034.sunMpMatrix_sanity_p7`

## Source correspondence

* Section 1, `\eqref{evil}`: `det_legendreDiff_full_commRing`, `det_legendreDiff_full_field`.
* Section 1, `\eqref{Mp}`: `det_sunMpMatrix_mod_four_eq_one`, `det_sunMpMatrix`.
* Section 1, Theorem 1.1 (`\label{Th1}`, `\eqref{main1}`, `\eqref{main3}`):
  `theorem1_commRing`, `theorem1_field`.
* Section 1 & Section 2 (`\eqref{simple}`, `\eqref{-w}`, `\eqref{no-w}`):
  `det_legendreSimpleMatrix_commRing`, `det_legendreSimpleMatrix_field`,
  `det_legendreComboMatrix_zero_w_commRing`, `det_legendreComboMatrix_zero_w_field`,
  `det_legendreComboMatrix_zero_xw_commRing`, `det_legendreComboMatrix_zero_xw_field`.
* Section 4, Lemma 4.1 (`\label{mdl}`): `matrix_determinant_lemma`.
-/

public section

namespace Papers.arxiv_2408_07034

open Complex Finset Matrix

/-! ### 1. Wang–Wu's `\eqref{Mp}` for `p ≡ 1 (mod 4)` and Unified `\eqref{Mp}` -/

private def rowZeroSub (m : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0

private lemma det_rowZeroSub (m : ℕ) (R : Type*) [CommRing R] :
    (rowZeroSub m R).det = 1 := by
  have htri : (rowZeroSub m R).IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
    simp [rowZeroSub, hne, hj0]
  rw [det_of_isLowerTriangular _ htri]
  simp [rowZeroSub]

private lemma rowZeroSub_mul_zero {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (j : Fin (m + 1)) :
    (rowZeroSub m R * M) 0 j = M 0 j := by
  change ∑ k : Fin (m + 1), rowZeroSub m R 0 k * M k j = M 0 j
  rw [Finset.sum_eq_single 0]
  · simp [rowZeroSub]
  · intro k _ hk
    simp [rowZeroSub, hk, hk.symm]
  · simp

private lemma rowZeroSub_mul_succ {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (r : Fin m) (j : Fin (m + 1)) :
    (rowZeroSub m R * M) r.succ j = M r.succ j - M 0 j := by
  change ∑ k : Fin (m + 1), rowZeroSub m R r.succ k * M k j = M r.succ j - M 0 j
  rw [Fin.sum_univ_succ,
    Finset.sum_eq_single r (fun k _ hk ↦ by simp [rowZeroSub, Fin.succ_ne_zero, hk.symm])
      (by simp)]
  simp only [rowZeroSub, of_apply, Fin.succ_ne_zero, ↓reduceIte, neg_mul, one_mul]
  ring

private lemma prod_fin_succ_eq_prod_Icc {n : ℕ} {M : Type*} [CommMonoid M] (f : ℕ → M) :
    (∏ i : Fin n, f (i.val + 1)) = ∏ k ∈ Finset.Icc 1 n, f k := by
  have himg : Finset.Icc 1 n = Finset.univ.image (fun i : Fin n ↦ i.val + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨k - 1, by omega⟩, by simp; omega⟩,
      by rintro ⟨i, rfl⟩; exact ⟨Nat.succ_pos _, i.isLt⟩⟩
  rw [himg, Finset.prod_image fun a _ b _ hab ↦ Fin.ext (Nat.succ.inj hab)]

private lemma sum_fin_succ_eq (n : ℕ) :
    ∑ i : Fin n, (i.val + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hev : 2 ∣ k * (k + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self k)
    have hmul : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 1 + 1) := by ring
    omega

private lemma vsemirnovDiag_zero_inv_eq_prod_fin {p : ℕ} :
    (vsemirnovDiag p 0)⁻¹ =
      ∏ c : Fin ((p - 1) / 2), (1 - vsemirnovZeta p ^ (2 * (c.val + 1))) := by
  rw [vsemirnovDiag_apply, Finset.prod_inv_distrib, inv_inv]
  have hfin : Finset.univ.erase (0 : Fin ((p - 1) / 2 + 1)) =
      (Finset.univ : Finset (Fin ((p - 1) / 2))).image Fin.succ := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true, Finset.mem_image, true_and]
    exact ⟨fun hx ↦ ⟨x.pred hx, Fin.succ_pred x hx⟩, fun ⟨y, hy⟩ ↦ hy ▸ Fin.succ_ne_zero y⟩
  rw [hfin, Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  simp [Fin.val_succ]

private lemma legendreSym_two_eq_neg_one_pow_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 1) :
    (legendreSym p 2 : ℂ) = (-1 : ℂ) ^ ((p - 1) / 4) := by
  have hp2 : p ≠ 2 := by omega
  have hleg2 : legendreSym p 2 = if p % 8 = 1 then 1 else -1 := by
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  rcases (by omega : p % 8 = 1 ∨ p % 8 = 5) with hp8 | hp8
  · have hl : (legendreSym p 2 : ℂ) = 1 := by simp [hleg2, hp8]
    have hev : Even ((p - 1) / 4) := ⟨p / 8, by omega⟩
    rw [hl, hev.neg_one_pow]
  · have hl : (legendreSym p 2 : ℂ) = -1 := by simp [hleg2, hp8]
    have hodd : Odd ((p - 1) / 4) := ⟨p / 8, by omega⟩
    rw [hl, hodd.neg_one_pow]

private lemma det_sunMpMatrix_complex_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (sunMpMatrix p (R := ℂ)).det = (-1 : ℂ) ^ ((p - 1) / 4) := by
  have hp2 : p ≠ 2 := by omega
  let m : ℕ := (p - 1) / 4
  let n : ℕ := (p - 1) / 2
  have hm_eq : p = 4 * m + 1 := by omega
  have hn_eq : n = 2 * m := by omega
  have hn_even : Even n := ⟨m, by omega⟩
  let Hdiff : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j ↦ (legendreSym p ((j.val : ℤ) - i.val) : ℂ)
  have hMpT : (sunMpMatrix p (R := ℂ))ᵀ = Hdiff.updateCol 0 (fun _ ↦ 1) := by
    ext i j
    by_cases hj : j = 0
    · subst hj; simp [sunMpMatrix_apply, updateCol_self]
    · simp [sunMpMatrix_apply, Hdiff, hj]
  have hHdiff_eq : Hdiff =
      vsemirnovLambda p •
        (vsemirnovV p * vsemirnovD p * vsemirnovU p * vsemirnovD p * vsemirnovV p) :=
    legendreDiffMatrix_eq_vsemirnov hp2
  have hadj : Hdiff.adjugate =
      vsemirnovLambda p ^ n •
        ((vsemirnovV p).adjugate * (vsemirnovD p).adjugate * (vsemirnovU p).adjugate *
          (vsemirnovD p).adjugate * (vsemirnovV p).adjugate) := by
    rw [hHdiff_eq, adjugate_smul, Fintype.card_fin, Nat.add_sub_cancel]
    congr 1
    simp only [adjugate_mul_distrib, mul_assoc]
  have hD_adj : (vsemirnovD p).adjugate *ᵥ Pi.single 0 (1 : ℂ) =
      ((vsemirnovD p).det * (vsemirnovDiag p 0)⁻¹) • Pi.single 0 (1 : ℂ) := by
    ext i
    rw [mulVec_single, MulOpposite.op_one, one_smul, col_apply,
      vsemirnovD_adjugate_apply hp2 i 0]
    by_cases hi : i = 0 <;> simp [hi]
  have hdot_reduce :
      Pi.single 0 (1 : ℂ) ⬝ᵥ (Hdiff.adjugate *ᵥ fun _ ↦ 1) =
        vsemirnovLambda p ^ n *
          (vsemirnovZeta p ^ (n * (n + 1)) * (vsemirnovV p).det ^ 2 *
            (vsemirnovD p).det ^ 2 * (vsemirnovDiag p 0)⁻¹) *
          (vsemirnovAlpha p ⬝ᵥ ((vsemirnovU p).adjugate *ᵥ Pi.single 0 1)) := by
    rw [hadj, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hmul :
        (((vsemirnovV p).adjugate * (vsemirnovD p).adjugate * (vsemirnovU p).adjugate *
            (vsemirnovD p).adjugate * (vsemirnovV p).adjugate) *ᵥ fun _ ↦ (1 : ℂ)) =
          ((vsemirnovV p).det * ((vsemirnovD p).det * (vsemirnovDiag p 0)⁻¹)) •
            (((vsemirnovV p).adjugate * (vsemirnovD p).adjugate) *ᵥ
              ((vsemirnovU p).adjugate *ᵥ Pi.single 0 1)) := by
      simp only [mul_assoc, ← mulVec_mulVec, vsemirnovV_adjugate_mulVec_ones, mulVec_smul, hD_adj,
        smul_smul]
    rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
      vsemirnov_single_zero_vecMul_adjV_mul_adjD hp2, smul_dotProduct, smul_eq_mul,
      hn_even.neg_one_pow, one_mul]
    ring
  let x : Fin n → ℂ := vsemirnovX p
  let Ualpha : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    (vsemirnovU p).updateRow 0 (vsemirnovAlpha p)
  have hUalpha_eq :
      (vsemirnovAlpha p ⬝ᵥ ((vsemirnovU p).adjugate *ᵥ Pi.single 0 1)) = Ualpha.det :=
    (det_updateRow_zero_eq_dotProduct_adjugate (vsemirnovU p) (vsemirnovAlpha p)).symm
  let s : Fin (n + 1) → ℂ := Fin.cons (1 : ℂ) x
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j ↦
      Fin.cases (Fin.cases (1 : ℂ) x j)
        (fun r ↦ Fin.cases (1 : ℂ)
          (fun c ↦ (x r + x c) / (1 + x r * x c)) j) i
  have hUalpha_mat : Ualpha = Matrix.of fun i j ↦ s i * (s j * W i j) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => dsimp only [Ualpha]; rw [updateRow_self, vsemirnovAlpha_zero]; simp [s, W]
      | succ c =>
        dsimp only [Ualpha]
        rw [updateRow_self, vsemirnovAlpha_succ hp2]
        simp only [s, W, x, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, of_apply]
        ring
    | succ r =>
      cases j using Fin.cases with
      | zero =>
        dsimp only [Ualpha]
        rw [updateRow_ne (Fin.succ_ne_zero r), vsemirnovU_succ_zero]
        simp [s, W, x]
      | succ c =>
        dsimp only [Ualpha]
        rw [updateRow_ne (Fin.succ_ne_zero r), vsemirnovU_succ_succ_mod_four_eq_one hp]
        simp only [s, W, x, Fin.cons_succ, Fin.cases_succ, of_apply]
        ring
  have hs_sq : (∏ i : Fin (n + 1), s i) * (∏ j : Fin (n + 1), s j) = ∏ i : Fin n, x i ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [← sq]
    rw [Fin.prod_univ_succ]
    simp [s]
  let W' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := rowZeroSub n ℂ * W
  have hW'_det : W'.det = W.det := by rw [det_mul, det_rowZeroSub, one_mul]
  have hW'_col0 : W' 0 0 = 1 ∧ ∀ r : Fin n, W' r.succ 0 = 0 := by
    refine ⟨by simp [W', rowZeroSub_mul_zero, W], fun r ↦ ?_⟩
    simp [W', rowZeroSub_mul_succ, W]
  have hW'_sub :
      W'.submatrix Fin.succ Fin.succ =
        Matrix.of fun r c : Fin n ↦
          x r * (Matrix.of (fun a b : Fin n ↦ (1 - x b ^ 2) * (1 + x a * x b)⁻¹) r c) := by
    ext r c
    change W' r.succ c.succ = x r * ((1 - x c ^ 2) * (1 + x r * x c)⁻¹)
    simp only [W', rowZeroSub_mul_succ, W, of_apply, Fin.cases_zero, Fin.cases_succ]
    have hrc : 1 + x r * x c ≠ 0 := one_add_vsemirnovX_mul_ne_zero hp2 r c
    field_simp [hrc]
    ring
  have hW_det : W.det =
      (∏ r : Fin n, x r) * (∏ c : Fin n, (1 - x c ^ 2)) *
        (Matrix.of fun r c : Fin n ↦ (1 + x r * x c)⁻¹).det := by
    have hcol : W'.det = (W'.submatrix Fin.succ Fin.succ).det := by
      rw [det_succ_column_zero, Fin.sum_univ_succ]
      simp [hW'_col0.1, hW'_col0.2]
    have hrow :
        (Matrix.of fun r c : Fin n ↦ (1 - x c ^ 2) * (1 + x r * x c)⁻¹).det =
          (∏ c : Fin n, (1 - x c ^ 2)) *
            (Matrix.of fun r c : Fin n ↦ (1 + x r * x c)⁻¹).det :=
      det_mul_row (fun c ↦ 1 - x c ^ 2) (Matrix.of fun r c : Fin n ↦ (1 + x r * x c)⁻¹)
    rw [← hW'_det, hcol, hW'_sub, det_mul_column, hrow, mul_assoc]
  have hUalpha_det :
      Ualpha.det =
        (∏ r : Fin n, x r) * (∏ c : Fin n, (1 - x c ^ 2)) *
          ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
            (∏ i : Fin n, ∏ j : Fin n, (1 + x i * x j)⁻¹) *
            (∏ i : Fin n, x i ^ 2)) * (-1 : ℂ) ^ (n * (n - 1) / 2) := by
    have hdet_mul : (Matrix.of fun i j ↦ s i * (s j * W i j)).det =
        (∏ i : Fin (n + 1), s i) * ((∏ j : Fin (n + 1), s j) * W.det) := by
      rw [show (Matrix.of fun i j ↦ s i * (s j * W i j)) =
            Matrix.of (fun i j ↦ s i * (Matrix.of (fun r c ↦ s c * W r c) i j)) from rfl,
        det_mul_column, det_mul_row]
    rw [hUalpha_mat, hdet_mul, ← mul_assoc, hs_sq, hW_det, det_one_add_vsemirnovX_mul_inv hp2]
    ring
  have hprod_f :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2) *
          (∏ i : Fin n, ∏ j : Fin n, (1 + x i * x j)⁻¹) *
          (∏ i : Fin n, x i ^ 2) =
        vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
          ((legendreSym p 2 : ℂ) * vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ))) :=
    prod_sub_sq_mul_prod_inv_one_add_mul_eq_f1_f2 hp2
  have hsign1 : (-1 : ℂ) ^ (n * (n - 1) / 2) = (-1 : ℂ) ^ m := by
    have hdiv : n * (n - 1) / 2 = 2 * (m * (m - 1)) + m := by
      rw [hn_eq]
      rcases m with _ | m'
      · simp
      · have hm1 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
        rw [hm1, show 2 * (m' + 1) * (2 * m' + 1) =
            2 * (2 * ((m' + 1) * m') + (m' + 1)) by ring,
          Nat.mul_div_right _ (by decide)]
        simp only [Nat.add_sub_cancel]
    rw [hdiv, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hprod_x :
      (∏ r : Fin n, x r) =
        (-1 : ℂ) ^ m * vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) := by
    have hc : (∏ r : Fin n, x r) =
        (∏ r : Fin n, (legendreSym p ((r.val + 1 : ℕ) : ℤ) : ℂ)) *
          ∏ r : Fin n, (vsemirnovZeta p ^ (r.val + 1))⁻¹ := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [show x r = vsemirnovX p r from rfl, vsemirnovX_apply, _root_.zpow_neg, zpow_natCast]
      push_cast
      rfl
    have hleg : (∏ r : Fin n, (legendreSym p ((r.val + 1 : ℕ) : ℤ) : ℂ)) = (-1 : ℂ) ^ m := by
      rw [prod_fin_succ_eq_prod_Icc (fun k : ℕ ↦ (legendreSym p (k : ℤ) : ℂ))]
      exact_mod_cast prod_legendreSym_Icc_mod_four_eq_one hp
    rw [hc, hleg, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, sum_fin_succ_eq,
      _root_.zpow_neg, zpow_natCast]
  have hprod_one_sub_sq :
      (∏ c : Fin n, (1 - x c ^ 2)) =
        vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) * (vsemirnovDiag p 0)⁻¹ := by
    have hfac (c : Fin n) : 1 - x c ^ 2 =
        (-1 : ℂ) * (vsemirnovZeta p ^ (2 * (c.val + 1)))⁻¹ *
          (1 - vsemirnovZeta p ^ (2 * (c.val + 1))) := by
      have hz : vsemirnovZeta p ^ (2 * (c.val + 1)) ≠ 0 := pow_ne_zero _ (vsemirnovZeta_ne_zero p)
      rw [vsemirnovX_sq hp2 c, show (-2 * ((c.val + 1 : ℕ) : ℤ)) =
          -((2 * (c.val + 1) : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast]
      field_simp [hz]
      ring
    have hmul2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
      rw [hn_eq, show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring,
        Nat.mul_div_right _ (by decide)]
    simp_rw [hfac, Finset.prod_mul_distrib]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hn_even.neg_one_pow, one_mul,
      Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
      sum_fin_succ_eq, hmul2, _root_.zpow_neg, zpow_natCast, vsemirnovDiag_zero_inv_eq_prod_fin]
  have hd0_sq_inv :
      (vsemirnovDiag p 0)⁻¹ * (vsemirnovDiag p 0)⁻¹ =
        (p : ℂ) * vsemirnovZeta p ^ m := by
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hz_ne : vsemirnovZeta p ^ m ≠ 0 := pow_ne_zero m (vsemirnovZeta_ne_zero p)
    have hsq := vsemirnovD_zero_sq_mod_four_eq_one hp
    change vsemirnovDiag p 0 ^ 2 = (p : ℂ)⁻¹ * vsemirnovZeta p ^ (-(m : ℤ)) at hsq
    rw [← sq, inv_pow, hsq, mul_inv, inv_inv, _root_.zpow_neg, zpow_natCast, inv_inv]
  have hlam :
      vsemirnovLambda p ^ n = (p : ℂ) ^ m * vsemirnovZeta p ^ (2 * m ^ 2) := by
    have h2sq : (legendreSym p 2 : ℂ) ^ 2 = 1 := by
      have h2p : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hne : ((2 : ℤ) : ZMod p) ≠ 0 := by
        rw [show ((2 : ℤ) : ZMod p) = (2 : ℕ) by norm_cast, Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        have : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        omega
      exact_mod_cast legendreSym.sq_one p hne
    rw [vsemirnovLambda_of_mod_four_eq_one hp, hn_eq, mul_pow, mul_pow,
      pow_mul (legendreSym p 2 : ℂ) 2 m, h2sq, one_pow, one_mul,
      pow_mul (Real.sqrt p : ℂ) 2 m, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p),
      Complex.ofReal_natCast, ← pow_mul, show (p - 1) / 4 * (2 * m) = 2 * m ^ 2 by
        change m * (2 * m) = 2 * m ^ 2; ring]
  have hzeta_eq :
      vsemirnovZeta p ^ (2 * m ^ 2) * vsemirnovZeta p ^ (n * (n + 1)) * vsemirnovZeta p ^ m *
          vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
          vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
          vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) =
        vsemirnovZeta p ^ ((p - 1) ^ 2 / 8) := by
    have hdiv8 : (p - 1) ^ 2 / 8 = 2 * m ^ 2 := by
      rw [show p - 1 = 4 * m by omega, show (4 * m) ^ 2 = 8 * (2 * m ^ 2) by ring,
        Nat.mul_div_right _ (by decide)]
    have hhalf_eq : n * (n + 1) / 2 = m * (2 * m + 1) := by
      rw [hn_eq, show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring,
        Nat.mul_div_right _ (by decide)]
    have hdiff : vsemirnovZeta p ^ (((2 * m ^ 2 : ℕ) : ℤ) + ((n * (n + 1) : ℕ) : ℤ) + (m : ℤ) +
        -((n * (n + 1) : ℕ) : ℤ) + -((n * (n + 1) / 2 : ℕ) : ℤ) + -((n * (n + 1) / 2 : ℕ) : ℤ) -
        ((2 * m ^ 2 : ℕ) : ℤ)) = 1 := by
      rw [vsemirnovZeta_zpow_eq_one_iff]
      refine ⟨-(m : ℤ), ?_⟩
      rw [hhalf_eq, hn_eq, hm_eq]
      push_cast
      ring
    rw [← zpow_natCast (vsemirnovZeta p) (2 * m ^ 2),
      ← zpow_natCast (vsemirnovZeta p) (n * (n + 1)),
      ← zpow_natCast (vsemirnovZeta p) m,
      ← zpow_add₀ (vsemirnovZeta_ne_zero p), ← zpow_add₀ (vsemirnovZeta_ne_zero p),
      ← zpow_add₀ (vsemirnovZeta_ne_zero p), ← zpow_add₀ (vsemirnovZeta_ne_zero p),
      ← zpow_add₀ (vsemirnovZeta_ne_zero p),
      ← zpow_natCast (vsemirnovZeta p) ((p - 1) ^ 2 / 8), hdiv8]
    rwa [zpow_sub₀ (vsemirnovZeta_ne_zero p),
      div_eq_one_iff_eq (zpow_ne_zero _ (vsemirnovZeta_ne_zero p))] at hdiff
  have hp_pow : (p : ℂ) ^ m * (p : ℂ) = (p : ℂ) ^ ((p + 3) / 4) := by
    rw [show (p + 3) / 4 = m + 1 by omega, pow_succ]
  have hm_sq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [← det_transpose, hMpT, det_updateCol_zero_eq_dotProduct_adjugate, hdot_reduce, hUalpha_eq,
    hUalpha_det, hprod_f, hsign1, hprod_x, hprod_one_sub_sq, hlam]
  calc (p : ℂ) ^ m * vsemirnovZeta p ^ (2 * m ^ 2) *
        (vsemirnovZeta p ^ (n * (n + 1)) * (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
          (vsemirnovDiag p 0)⁻¹) *
        ((-1 : ℂ) ^ m * vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
          (vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) * (vsemirnovDiag p 0)⁻¹) *
          (vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹ *
            ((legendreSym p 2 : ℂ) * vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)))) *
          (-1 : ℂ) ^ m)
      = (legendreSym p 2 : ℂ) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
          ((vsemirnovZeta p ^ (2 * m ^ 2) * vsemirnovZeta p ^ (n * (n + 1)) *
              vsemirnovZeta p ^ m * vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
              vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
              vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ))) *
            ((p : ℂ) ^ m * (p : ℂ)) * (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
            vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹) := by
          have hpair : (vsemirnovDiag p 0)⁻¹ * (vsemirnovDiag p 0)⁻¹ =
              (p : ℂ) * vsemirnovZeta p ^ m := hd0_sq_inv
          calc _ = (legendreSym p 2 : ℂ) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
                ((vsemirnovZeta p ^ (2 * m ^ 2) * vsemirnovZeta p ^ (n * (n + 1)) *
                    ((vsemirnovDiag p 0)⁻¹ * (vsemirnovDiag p 0)⁻¹) *
                    vsemirnovZeta p ^ (-((n * (n + 1) : ℕ) : ℤ)) *
                    vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ)) *
                    vsemirnovZeta p ^ (-((n * (n + 1) / 2 : ℕ) : ℤ))) *
                  (p : ℂ) ^ m * (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
                  vsemirnovF1 p ^ 2 * (vsemirnovF2 p ^ 2)⁻¹) := by ring
            _ = _ := by rw [hpair]; ring
    _ = (legendreSym p 2 : ℂ) := by
          rw [hm_sq, mul_one, hzeta_eq, hp_pow, vsemirnov_eq_4_10 hp, mul_one]
    _ = (-1 : ℂ) ^ ((p - 1) / 4) := legendreSym_two_eq_neg_one_pow_mod_four_eq_one hp

/-- **Wang–Wu's theorem (`\eqref{Mp}`)** for primes `p ≡ 1 (mod 4)` over any commutative ring `R`:
`(sunMpMatrix p).det = (-1) ^ ((p - 1) / 4)`. -/
theorem det_sunMpMatrix_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {R : Type*} [CommRing R] :
    (sunMpMatrix p (R := R)).det = (-1 : R) ^ ((p - 1) / 4) := by
  have hZ : (sunMpMatrix p (R := ℤ)).det = (-1 : ℤ) ^ ((p - 1) / 4) := by
    apply Int.cast_injective (α := ℂ)
    have hmap := (Int.castRingHom ℂ).map_det (sunMpMatrix p (R := ℤ))
    have hm : (Int.castRingHom ℂ).mapMatrix (sunMpMatrix p (R := ℤ)) =
        sunMpMatrix p (R := ℂ) := by
      ext i j
      by_cases hi : i = 0 <;> simp [hi]
    rw [hm, det_sunMpMatrix_complex_mod_four_eq_one hp] at hmap
    simpa using hmap
  let φ : ℤ →+* R := Int.castRingHom R
  have hmR : φ.mapMatrix (sunMpMatrix p (R := ℤ)) = sunMpMatrix p (R := R) := by
    ext i j
    by_cases hi : i = 0 <;> simp [hi, φ]
  rw [← hmR, ← φ.map_det, hZ]
  simp [φ]

/-- **Wang–Wu's theorem (`\eqref{Mp}`)** for every prime `p > 3` over any commutative ring `R`:
`(sunMpMatrix p).det = (-1) ^ ((p - 1) / 4)` when `p ≡ 1 (mod 4)`, and
`(-1) ^ ((imagQuadClassNumber p - 1) / 2)` when `p ≡ 3 (mod 4)`. -/
theorem det_sunMpMatrix {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) {R : Type*} [CommRing R] :
    (sunMpMatrix p (R := R)).det =
      if p % 4 = 1 then (-1 : R) ^ ((p - 1) / 4)
      else (-1 : R) ^ ((imagQuadClassNumber p - 1) / 2) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp hp_odd; omega
  rcases hmod with hp | hp
  · simp [hp, det_sunMpMatrix_mod_four_eq_one hp]
  · have hne : p % 4 ≠ 1 := by omega
    simp [hne, det_sunMpMatrix_mod_four_eq_three hp3 hp]

/-! ### 2. Unified Section 1 & 2 Theorems (`\eqref{evil}`, `\eqref{simple}`, `\eqref{-w}`,
`\eqref{no-w}`, Theorem 1) -/

private lemma odd_prime_mod_four' {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have := Nat.odd_iff.mp hp_odd
  omega

/-- **Vsemirnov's evaluation of Chapman's "evil" determinant (`\eqref{evil}`)** for every odd
prime `p` over any commutative ring `R`:
`det [((i - j)/p)]_{0 ≤ i, j ≤ (p - 1) / 2}` equals `-a_p'` if `p ≡ 1 (mod 4)` and `1` if
`p ≡ 3 (mod 4)`. -/
theorem det_legendreDiff_full_commRing {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [CommRing R] :
    (Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
      (legendreSym p ((i.val : ℤ) - j.val) : R)).det =
      if p % 4 = 1 then -(realQuadAPrimeInt p : R) else 1 := by
  rcases odd_prime_mod_four' hp2 with hp | hp
  · simp [hp, det_legendreDiff_full_eq_neg_aPrime_of_mod_four_eq_one hp]
  · have hne : p % 4 ≠ 1 := by omega
    simp [hne, det_legendreDiff_full_eq_one_of_mod_four_eq_three hp]

/-- **Vsemirnov's evaluation of Chapman's "evil" determinant (`\eqref{evil}`)** for every odd
prime `p` over any field `F`, using the rational invariant `realQuadAPrime p`. -/
theorem det_legendreDiff_full_field {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {F : Type*} [Field F] :
    (Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
      (legendreSym p ((i.val : ℤ) - j.val) : F)).det =
      if p % 4 = 1 then -(realQuadAPrime p : F) else 1 := by
  rw [det_legendreDiff_full_commRing hp2]
  split_ifs with hp
  · rw [← intCast_realQuadAPrimeInt hp, Rat.cast_intCast]
  · rfl

/-- **Equation `\eqref{simple}`** for every odd prime `p` over any commutative ring `R`:
`det [x + ((i - j)/p)]_{1 ≤ i, j ≤ (p - 1) / 2}` equals `(2/p) b_p' - a_p' x` if
`p ≡ 1 (mod 4)` and `x` if `p ≡ 3 (mod 4)`. -/
theorem det_legendreSimpleMatrix_commRing {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [CommRing R] (x : R) :
    (legendreSimpleMatrix p x).det =
      if p % 4 = 1 then
        (legendreSym p 2 : R) * (realQuadBPrimeInt p : R) - (realQuadAPrimeInt p : R) * x
      else x := by
  rcases odd_prime_mod_four' hp2 with hp | hp
  · simp [hp, det_legendreSimpleMatrix_of_mod_four_eq_one hp]
  · have hne : p % 4 ≠ 1 := by omega
    simp [hne, det_legendreSimpleMatrix_of_mod_four_eq_three hp]

/-- **Equation `\eqref{simple}`** for every odd prime `p` over any field `F`, stated with the
rational coordinates `realQuadAPrime p` and `realQuadBPrime p`. -/
theorem det_legendreSimpleMatrix_field {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {F : Type*} [Field F] (x : F) :
    (legendreSimpleMatrix p x).det =
      if p % 4 = 1 then
        (legendreSym p 2 : F) * (realQuadBPrime p : F) - (realQuadAPrime p : F) * x
      else x := by
  rw [det_legendreSimpleMatrix_commRing hp2]
  split_ifs with hp
  · rw [← intCast_realQuadBPrimeInt hp, ← intCast_realQuadAPrimeInt hp, Rat.cast_intCast,
      Rat.cast_intCast]
  · rfl

/-- **Equation `\eqref{-w}`** (Section 2, `w = 0`) for every odd prime `p` over any commutative
ring `R`: `(legendreComboMatrix p x y z 0).det` equals `(y + 1)(z + 1)(2/p) b_p' - a_p' x` if
`p ≡ 1 (mod 4)` and `x` if `p ≡ 3 (mod 4)`. -/
theorem det_legendreComboMatrix_zero_w_commRing {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {R : Type*} [CommRing R] (x y z : R) :
    (legendreComboMatrix p x y z 0).det =
      if p % 4 = 1 then
        (y + 1) * (z + 1) * (legendreSym p 2 : R) * (realQuadBPrimeInt p : R) -
          (realQuadAPrimeInt p : R) * x
      else x := by
  refine det_legendreComboMatrix_zero_w_of_simple hp2 ?_ x y z
  intro k
  exact det_legendreSimpleMatrix_commRing hp2 (k : ℤ)

/-- **Equation `\eqref{-w}`** (Section 2, `w = 0`) for every odd prime `p` over any field `F`,
stated with `realQuadAPrime p` and `realQuadBPrime p`. -/
theorem det_legendreComboMatrix_zero_w_field {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {F : Type*} [Field F] (x y z : F) :
    (legendreComboMatrix p x y z 0).det =
      if p % 4 = 1 then
        (y + 1) * (z + 1) * (legendreSym p 2 : F) * (realQuadBPrime p : F) -
          (realQuadAPrime p : F) * x
      else x := by
  rw [det_legendreComboMatrix_zero_w_commRing hp2]
  split_ifs with hp
  · rw [← intCast_realQuadBPrimeInt hp, ← intCast_realQuadAPrimeInt hp, Rat.cast_intCast,
      Rat.cast_intCast]
  · rfl

/-- **Equation `\eqref{no-w}`** (Section 2, `x = 0` for `p ≡ 1 (mod 4)`) over any commutative
ring `R`: `(legendreComboMatrix p 0 y z w).det = (y + 1)(z + 1)(2/p) b_p'`. -/
theorem det_legendreComboMatrix_zero_xw_commRing {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {R : Type*} [CommRing R] (y z w : R) :
    (legendreComboMatrix p 0 y z w).det =
      (y + 1) * (z + 1) * (legendreSym p 2 : R) * (realQuadBPrimeInt p : R) := by
  refine det_legendreComboMatrix_zero_xw_of_simple_mod_four_eq_one hp ?_ y z w
  intro k
  exact det_legendreSimpleMatrix_of_mod_four_eq_one hp (k : ℤ)

/-- **Equation `\eqref{no-w}`** (Section 2, `x = 0` for `p ≡ 1 (mod 4)`) over any field `F`,
stated with `realQuadBPrime p`. -/
theorem det_legendreComboMatrix_zero_xw_field {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {F : Type*} [Field F] (y z w : F) :
    (legendreComboMatrix p 0 y z w).det =
      (y + 1) * (z + 1) * (legendreSym p 2 : F) * (realQuadBPrime p : F) := by
  rw [det_legendreComboMatrix_zero_xw_commRing hp, ← intCast_realQuadBPrimeInt hp, Rat.cast_intCast]

/-- **Theorem 1 (`\label{Th1}`, `\eqref{main1}` and `\eqref{main3}`)** over an arbitrary
commutative ring `R`: for any odd prime `p` and `x, y, z, w : R`,
`det [x + ((i - j)/p) + (i/p) y + (j/p) z + (ij/p) w]_{0 ≤ i, j ≤ (p - 3)/2}` equals
`((y + 1)(z + 1) - w x)(2/p) b_p' - a_p' x` when `p ≡ 1 (mod 4)` and `x` when `p ≡ 3 (mod 4)`.
-/
theorem theorem1_commRing {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {R : Type*} [CommRing R]
    (x y z w : R) :
    (legendreComboMatrix p x y z w).det =
      if p % 4 = 1 then
        ((y + 1) * (z + 1) - w * x) * (legendreSym p 2 : R) * (realQuadBPrimeInt p : R) -
          (realQuadAPrimeInt p : R) * x
      else x := by
  rcases odd_prime_mod_four' hp2 with hp | hp
  · simp [hp, theorem1_part1_commRing hp]
  · have hne : p % 4 ≠ 1 := by omega
    simp [hne, theorem1_part2_commRing hp]

/-- **Theorem 1 (`\label{Th1}`, `\eqref{main1}` and `\eqref{main3}`)** over an arbitrary field
`F`, stated directly with the rational quadratic field coordinates `realQuadAPrime p` and
`realQuadBPrime p`. -/
theorem theorem1_field {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {F : Type*} [Field F]
    (x y z w : F) :
    (legendreComboMatrix p x y z w).det =
      if p % 4 = 1 then
        ((y + 1) * (z + 1) - w * x) * (legendreSym p 2 : F) * (realQuadBPrime p : F) -
          (realQuadAPrime p : F) * x
      else x := by
  rcases odd_prime_mod_four' hp2 with hp | hp
  · simp [hp, theorem1_part1_field hp]
  · have hne : p % 4 ≠ 1 := by omega
    simp [hne, theorem1_part2_commRing hp]

/-- **Lemma 4.1 (`\label{mdl}`, The Matrix-Determinant Lemma)** over any commutative ring `R`:
`det (H + u vᵀ) = det H + vᵀ adj(H) u`. -/
theorem matrix_determinant_lemma {m : ℕ} {R : Type*} [CommRing R]
    (H : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) :
    (H + vecMulVec u v).det = H.det + v ⬝ᵥ (H.adjugate *ᵥ u) :=
  Matrix.det_add_vecMulVec_adjugate H u v

/-! ### 3. Concrete Non-Vacuity and Numerical Witnesses (`p = 3, 5, 7`) -/

private lemma legendreSym_five_two : @legendreSym 5 ⟨by decide⟩ 2 = -1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
  norm_num

private lemma legendreSym_seven_vals :
    @legendreSym 7 ⟨by decide⟩ 0 = 0 ∧ @legendreSym 7 ⟨by decide⟩ 1 = 1 ∧
      @legendreSym 7 ⟨by decide⟩ 2 = 1 ∧ @legendreSym 7 ⟨by decide⟩ 3 = -1 ∧
      @legendreSym 7 ⟨by decide⟩ (-1) = -1 ∧ @legendreSym 7 ⟨by decide⟩ (-2) = -1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h0 : legendreSym 7 0 = 0 := legendreSym.at_zero 7
  have h1 : legendreSym 7 1 = 1 := legendreSym.at_one 7
  have h2 : legendreSym 7 2 = 1 := by
    rw [legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  have h3 : legendreSym 7 3 = -1 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hqr := legendreSym.quadratic_reciprocity_three_mod_four
      (p := 3) (q := 7) (by decide) (by decide)
    norm_num at hqr
    rw [hqr, legendreSym.mod]
    norm_num [legendreSym.at_one]
  have hm1 : legendreSym 7 (-1) = -1 := by
    rw [legendreSym.at_neg_one (by decide), ZMod.χ₄_nat_three_mod_four (by decide)]
  have hm2 : legendreSym 7 (-2) = -1 := by
    rw [show (-2 : ℤ) = -1 * 2 by ring, legendreSym.mul, hm1, h2]
    ring
  exact ⟨h0, h1, h2, h3, hm1, hm2⟩

private lemma legendreSimpleMatrix_five_zero_det :
    (@legendreSimpleMatrix 5 ⟨by decide⟩ ℤ _ (0 : ℤ)).det = -1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Matrix.det_fin_two]
  simp only [legendreSimpleMatrix_apply, Fin.val_zero, Fin.val_one]
  norm_num [legendreSym.at_zero, legendreSym.at_one,
    legendreSym.at_neg_one (by decide : (5 : ℕ) ≠ 2),
    ZMod.χ₄_nat_one_mod_four (by decide : 5 % 4 = 1)]

/-- For `p = 5`, the fundamental unit power `ε_5^{(2 - (2/5)) h_5} = ε_5^{3 h_5} = 2 + √5` has
`√5`-coordinate `b_5' = 1`. -/
theorem realQuadBPrimeInt_five :
    @realQuadBPrimeInt 5 ⟨by decide⟩ = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdet := det_legendreSimpleMatrix_of_mod_four_eq_one (p := 5) (by decide) (0 : ℤ)
  rw [legendreSimpleMatrix_five_zero_det, mul_zero, sub_zero, legendreSym_five_two] at hdet
  simp only [Int.cast_id] at hdet
  linarith

/-- For `p = 5`, the fundamental unit power `ε_5^{(2 - (2/5)) h_5} = 2 + √5` has rational
coordinate `a_5' = 2`. -/
theorem realQuadAPrimeInt_five :
    @realQuadAPrimeInt 5 ⟨by decide⟩ = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hpell := mul_realQuadBPrimeInt_sq_sub_sq (p := 5) (by decide)
  rw [realQuadBPrimeInt_five] at hpell
  norm_num at hpell
  have ha_sq : realQuadAPrimeInt 5 ^ 2 = 4 := by linarith
  have ha_pos := realQuadAPrimeInt_pos (p := 5) (by decide)
  nlinarith

/-- Concrete non-vacuity sanity check for Theorem 1(ii) at `p = 3` over any commutative ring `R`. -/
theorem theorem1_sanity_p3 {R : Type*} [CommRing R] (x y z w : R) :
    (@legendreComboMatrix 3 ⟨by decide⟩ R _ x y z w).det = x := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact theorem1_commRing (p := 3) (by decide) x y z w

/-- Concrete non-vacuity sanity check for Theorem 1(i) at `p = 5` matching direct matrix evaluation:
`det [1 + ((i - j)/5) + 2(i/5) + 3(j/5) + 4(ij/5)]_{0 ≤ i, j ≤ 1} = -10`. -/
theorem theorem1_sanity_p5 :
    (@legendreComboMatrix 5 ⟨by decide⟩ ℤ _ (1 : ℤ) 2 3 4).det = -10 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hthm := theorem1_commRing (p := 5) (by decide) (1 : ℤ) 2 3 4
  simp only [show (5 : ℕ) % 4 = 1 by decide, ↓reduceIte, legendreSym_five_two,
    realQuadBPrimeInt_five, realQuadAPrimeInt_five] at hthm
  norm_num at hthm
  exact hthm

/-- Concrete non-vacuity sanity check for Theorem 1(ii) at `p = 7` (`3 < 7`, `p ≡ 3 (mod 4)`)
over any commutative ring `R`. -/
theorem theorem1_sanity_p7 {R : Type*} [CommRing R] (x y z w : R) :
    (@legendreComboMatrix 7 ⟨by decide⟩ R _ x y z w).det = x := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa using theorem1_commRing (p := 7) (by decide) x y z w

/-- Concrete non-vacuity sanity check for Wang–Wu's `\eqref{Mp}` at `p = 5`:
`det M_5 = (-1)^1 = -1`. -/
theorem sunMpMatrix_sanity_p5 :
    (@sunMpMatrix 5 ⟨by decide⟩ ℤ _).det = -1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := det_sunMpMatrix (p := 5) (by decide) (R := ℤ)
  simpa using h

/-- Concrete non-vacuity sanity check for Wang–Wu's `\eqref{Mp}` at `p = 7`:
`det M_7 = (-1)^((h(-7) - 1)/2) = 1`. -/
theorem sunMpMatrix_sanity_p7 :
    (@sunMpMatrix 7 ⟨by decide⟩ ℤ _).det = 1 ∧
      (@sunMpMatrix 7 ⟨by decide⟩ ℤ _).det =
        (-1 : ℤ) ^ ((@imagQuadClassNumber 7 ⟨by decide⟩ - 1) / 2) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨h0, h1, h2, h3, hm1, hm2⟩ := legendreSym_seven_vals
    let r0 : Fin 4 → ℤ := ![1, 1, 1, 1]
    let r1 : Fin 4 → ℤ := ![1, 0, -1, -1]
    let r2 : Fin 4 → ℤ := ![1, 1, 0, -1]
    let r3 : Fin 4 → ℤ := ![-1, 1, 1, 0]
    have hM : (sunMpMatrix 7 (R := ℤ)) = Matrix.of ![r0, r1, r2, r3] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [r0, r1, r2, r3, sunMpMatrix_apply, h0, h1, h2, h3, hm1, hm2]
    rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
    decide
  · simpa using det_sunMpMatrix (p := 7) (by decide) (R := ℤ)

end Papers.arxiv_2408_07034
