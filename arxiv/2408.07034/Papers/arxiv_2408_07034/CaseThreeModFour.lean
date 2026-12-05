module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Keqin Liu, Zhi-Wei Sun, and Li-Yuan Wang, "On a determinant involving linear combinations of
Legendre symbols", arXiv:2408.07034, https://arxiv.org/abs/2408.07034. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_07034.QuadraticFieldParams
public import Papers.arxiv_2408_07034.SectionTwoReduction
public import Papers.arxiv_2408_07034.VsemirnovMatrixEq
public import Papers.arxiv_2408_07034.VsemirnovProducts

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Case `p ≡ 3 (mod 4)`: Vsemirnov's `\eqref{evil}`, Wang–Wu's `\eqref{Mp}`, and Section 3

This module establishes the `p ≡ 3 (mod 4)` determinant evaluations of Liu, Sun, and Wang
(`arXiv:2408.07034`), covering Vsemirnov's evaluation of Chapman's "evil" determinant
(`\eqref{evil}`), Wang–Wu's evaluation of Sun's bordered Legendre matrix `M_p` (`\eqref{Mp}`), and
the Section 3 matrix construction proving `\eqref{simple}` and Theorem 1(ii) (`\eqref{main3}`)
over every commutative ring `R`:

1. **Vsemirnov's `\eqref{evil}` for `p ≡ 3 (mod 4)`**: evaluation of `(vsemirnovU p).det` via the
   bordered skew-symmetric Cauchy-ratio identity (`det_borderedSkewRatio`), yielding
   `det [((i - j) / p)]_{0 ≤ i, j ≤ (p - 1) / 2} = 1` over every commutative ring `R`.
2. **Wang–Wu's `\eqref{Mp}` for `p > 3`, `p ≡ 3 (mod 4)`**: definition of `sunMpMatrix` (`M_p`,
   replacing row `0` of `[((i - j) / p)]` with `1`s) and evaluation of `(sunMpMatrix p).det` as
   `(-1) ^ ((imagQuadClassNumber p - 1) / 2)` via Vsemirnov's matrix decomposition, adjugate
   boundary identities, `det_borderedRowZeroSkewRatio`, `vsemirnov_mod_four_eq_three_prod_eq`, and
   `neg_prod_legendreSym_eq_neg_one_pow_imagQuadClassNumber`.
3. **Section 3 reduction and Theorem 1(ii) (`\eqref{main3}`)**: construction of `M_p^*`, the
   lower triangular factor `A`, the auxiliary matrix `B = M_p^* * Aᵀ`, and `B_*` over `ℚ` to prove
   `(legendreSimpleMatrix p 1).det = 1`, lifting to `(legendreSimpleMatrix p x).det = x` and
   `(legendreComboMatrix p x y z w).det = x` for every prime `p ≡ 3 (mod 4)` (including `p = 3`)
   over every commutative ring `R`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2408_07034.det_vsemirnovU_mod_four_eq_three`
* `Papers.arxiv_2408_07034.det_legendreDiff_full_eq_one_of_mod_four_eq_three`
* `Papers.arxiv_2408_07034.sunMpMatrix`, `Papers.arxiv_2408_07034.sunMpMatrix_def`,
  `Papers.arxiv_2408_07034.sunMpMatrix_apply`
* `Papers.arxiv_2408_07034.det_sunMpMatrix_mod_four_eq_three`
* `Papers.arxiv_2408_07034.det_legendreSimpleMatrix_of_mod_four_eq_three`
* `Papers.arxiv_2408_07034.theorem1_part2_commRing`

## Source correspondence

* Section 1, `\eqref{evil}` (`p ≡ 3 (mod 4)`): `det_vsemirnovU_mod_four_eq_three`,
  `det_legendreDiff_full_eq_one_of_mod_four_eq_three`.
* Section 1, `\eqref{Mp}` (`p > 3`, `p ≡ 3 (mod 4)`): `sunMpMatrix`,
  `det_sunMpMatrix_mod_four_eq_three`.
* Section 3 (`M_p^*`, `A`, `\eqref{A}`, `B`, `\eqref{B}`, `B_*`, `\eqref{1+}`, `\eqref{simple}`)
  and Section 1–2 (`\eqref{main3}`): `det_legendreSimpleMatrix_of_mod_four_eq_three`,
  `theorem1_part2_commRing`.
-/

public section

namespace Papers.arxiv_2408_07034

open Complex Finset Matrix

/-! ### 1. Vsemirnov's `\eqref{evil}` for `p ≡ 3 (mod 4)` -/

/-- Exact determinant of Vsemirnov's matrix `vsemirnovU p` when `p ≡ 3 (mod 4)`. -/
theorem det_vsemirnovU_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    (vsemirnovU p).det =
      (∏ i : Fin ((p - 1) / 2), vsemirnovX p i ^ 2) *
        ∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i,
          ((vsemirnovX p i - vsemirnovX p j) / (1 - vsemirnovX p i * vsemirnovX p j)) ^ 2 := by
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
  have hneg1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp]
  let n : ℕ := (p - 1) / 2
  let s : Fin (n + 1) → ℂ := Fin.cons (1 : ℂ) (vsemirnovX p)
  let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j ↦
      Fin.cases (Fin.cases (0 : ℂ) (fun _ ↦ -1) j)
        (fun r ↦ Fin.cases (1 : ℂ)
          (fun c ↦ (vsemirnovX p c - vsemirnovX p r) /
            (1 - vsemirnovX p r * vsemirnovX p c)) j) i
  have hU_eq : vsemirnovU p = Matrix.of fun i j ↦ s i * (s j * S i j) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rw [vsemirnovU_zero_zero]; simp [s, S]
      | succ c =>
        rw [vsemirnovU_zero_succ, hneg1]
        simp only [s, S, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, of_apply,
          Int.cast_neg, Int.cast_one]
        ring
    | succ r =>
      cases j using Fin.cases with
      | zero => rw [vsemirnovU_succ_zero]; simp [s, S]
      | succ c =>
        rw [vsemirnovU_succ_succ_mod_four_eq_three hp]
        simp only [s, S, Fin.cons_succ, Fin.cases_succ, of_apply]
        ring
  have hS_det : S.det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        ((vsemirnovX p i - vsemirnovX p j) / (1 - vsemirnovX p i * vsemirnovX p j)) ^ 2 :=
    det_borderedSkewRatio (by norm_num) hodd (vsemirnovX_ne_one hp2)
      (one_sub_vsemirnovX_mul_ne_zero hp2)
  have hs_sq : (∏ i : Fin (n + 1), s i) * (∏ j : Fin (n + 1), s j) =
      ∏ i : Fin n, vsemirnovX p i ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [← sq]
    rw [Fin.prod_univ_succ]
    simp [s]
  have hU_det : (Matrix.of fun i j ↦ s i * (s j * S i j)).det =
      (∏ i : Fin (n + 1), s i) * ((∏ j : Fin (n + 1), s j) * S.det) := by
    rw [show (Matrix.of fun i j ↦ s i * (s j * S i j)) =
          Matrix.of (fun i j ↦ s i * (Matrix.of (fun r c ↦ s c * S r c) i j)) from rfl,
      det_mul_column, det_mul_row]
  rw [hU_eq, hU_det, ← mul_assoc, hs_sq, hS_det]

private lemma det_legendreDiff_full_transpose_complex_of_mod_four_eq_three
    {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    (Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
      (legendreSym p ((j.val : ℤ) - i.val) : ℂ)).det = 1 := by
  have hp2 : p ≠ 2 := by omega
  rw [legendreDiffMatrix_eq_vsemirnov hp2, det_smul, Fintype.card_fin,
    det_mul, det_mul, det_mul, det_mul, det_vsemirnovU_mod_four_eq_three hp]
  calc
    vsemirnovLambda p ^ ((p - 1) / 2 + 1) *
        ((vsemirnovV p).det * (vsemirnovD p).det *
          ((∏ i : Fin ((p - 1) / 2), vsemirnovX p i ^ 2) *
            ∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i,
              ((vsemirnovX p i - vsemirnovX p j) /
                (1 - vsemirnovX p i * vsemirnovX p j)) ^ 2) *
          (vsemirnovD p).det * (vsemirnovV p).det)
      = vsemirnovLambda p ^ ((p - 1) / 2 + 1) *
          (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
          (∏ i : Fin ((p - 1) / 2), vsemirnovX p i ^ 2) *
          (∏ i : Fin ((p - 1) / 2), ∏ j ∈ Finset.Ioi i,
            ((vsemirnovX p i - vsemirnovX p j) /
              (1 - vsemirnovX p i * vsemirnovX p j)) ^ 2) := by ring
    _ = 1 := vsemirnov_mod_four_eq_three_prod_eq hp

/-- **Vsemirnov's `\eqref{evil}` for `p ≡ 3 (mod 4)`**: over any commutative ring `R`,
`det [((i - j) / p)]_{0 ≤ i, j ≤ (p - 1) / 2} = 1`. -/
theorem det_legendreDiff_full_eq_one_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) {R : Type*} [CommRing R] :
    (Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
      (legendreSym p ((i.val : ℤ) - j.val) : R)).det = 1 := by
  let M_Z : Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℤ :=
    Matrix.of fun i j ↦ legendreSym p ((i.val : ℤ) - j.val)
  have hC : (Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
      (legendreSym p ((i.val : ℤ) - j.val) : ℂ)).det = 1 := by
    have hT : (Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
        (legendreSym p ((i.val : ℤ) - j.val) : ℂ)) =
        (Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
          (legendreSym p ((j.val : ℤ) - i.val) : ℂ))ᵀ := by
      ext i j; simp
    rw [hT, det_transpose]
    exact det_legendreDiff_full_transpose_complex_of_mod_four_eq_three hp
  have hZ : M_Z.det = 1 := by
    apply Int.cast_injective (α := ℂ)
    have hmap := (Int.castRingHom ℂ).map_det M_Z
    have hm : (Int.castRingHom ℂ).mapMatrix M_Z =
        Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
          (legendreSym p ((i.val : ℤ) - j.val) : ℂ) := by
      ext i j; rfl
    rw [hm, hC] at hmap
    simpa using hmap
  let φ : ℤ →+* R := Int.castRingHom R
  have hmR : φ.mapMatrix M_Z =
      Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
        (legendreSym p ((i.val : ℤ) - j.val) : R) := by
    ext i j; rfl
  rw [← hmR, ← φ.map_det, hZ, map_one]

/-! ### 2. Wang–Wu's `\eqref{Mp}` for `p > 3`, `p ≡ 3 (mod 4)` -/

/-- Sun's matrix `M_p` obtained from `[((i - j) / p)]_{0 ≤ i, j ≤ (p - 1) / 2}` by replacing
row `0` with all `1`s. -/
def sunMpMatrix (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] :
    Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) R :=
  (Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
    (legendreSym p ((i.val : ℤ) - j.val) : R)).updateRow 0 (fun _ ↦ 1)

/-- Defining formula for `sunMpMatrix`. -/
theorem sunMpMatrix_def (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] :
    sunMpMatrix p (R := R) =
      (Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
        (legendreSym p ((i.val : ℤ) - j.val) : R)).updateRow 0 (fun _ ↦ 1) := by
  rfl

/-- Entrywise formula for `sunMpMatrix`. -/
@[simp]
theorem sunMpMatrix_apply (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (i j : Fin ((p - 1) / 2 + 1)) :
    sunMpMatrix p (R := R) i j =
      if i = 0 then (1 : R) else (legendreSym p ((i.val : ℤ) - j.val) : R) := by
  by_cases hi : i = 0
  · subst hi; simp [sunMpMatrix_def]
  · simp [sunMpMatrix_def, hi]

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

private lemma prod_vsemirnovX_eq {p : ℕ} [Fact p.Prime] :
    (∏ i : Fin ((p - 1) / 2), vsemirnovX p i) =
      (∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (legendreSym p j : ℂ)) *
        (vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1) / 2))⁻¹ := by
  let n : ℕ := (p - 1) / 2
  have hc : ∏ i : Fin n, vsemirnovX p i =
      (∏ i : Fin n, (legendreSym p ((i.val + 1 : ℕ) : ℤ) : ℂ)) *
        ∏ i : Fin n, (vsemirnovZeta p ^ (i.val + 1))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [vsemirnovX_apply, _root_.zpow_neg, zpow_natCast]
    push_cast
    rfl
  rw [hc, prod_fin_succ_eq_prod_Icc (fun k : ℕ ↦ (legendreSym p (k : ℤ) : ℂ)),
    Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, sum_fin_succ_eq]

private lemma vsemirnovLambda_inv_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    (vsemirnovLambda p)⁻¹ =
      Complex.I * (legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ)⁻¹ *
        vsemirnovZeta p ^ ((p + 1) / 4) := by
  have hp2 : p ≠ 2 := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hp_pos)
  have h2_sq : (legendreSym p 2 : ℂ) ^ 2 = 1 := by
    have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
      rw [show ((2 : ℤ) : ZMod p) = (2 : ℕ) by norm_cast, Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    exact_mod_cast legendreSym.sq_one p h2ne
  have hI : (-Complex.I) * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hz : vsemirnovZeta p ^ (-(((p + 1) / 4 : ℕ) : ℤ)) * vsemirnovZeta p ^ ((p + 1) / 4) =
      1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (vsemirnovZeta_ne_zero p))]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [vsemirnovLambda_of_mod_four_eq_three hp]
  calc
    (-Complex.I * (legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) *
        vsemirnovZeta p ^ (-(((p + 1) / 4 : ℕ) : ℤ))) *
      (Complex.I * (legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ)⁻¹ *
        vsemirnovZeta p ^ ((p + 1) / 4))
      = ((-Complex.I) * Complex.I) * (legendreSym p 2 : ℂ) ^ 2 *
          ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)⁻¹) *
          (vsemirnovZeta p ^ (-(((p + 1) / 4 : ℕ) : ℤ)) * vsemirnovZeta p ^ ((p + 1) / 4)) := by
        ring
    _ = 1 := by rw [hI, h2_sq, mul_inv_cancel₀ hsqrt_ne, hz]; ring

private lemma legendreSym_two_mul_neg_one_pow_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) :
    (legendreSym p 2 : ℂ) * (-1 : ℂ) ^ ((p - 3) / 4) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have hleg2 : legendreSym p 2 = if p % 8 = 7 then 1 else -1 := by
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  rcases (by omega : p % 8 = 3 ∨ p % 8 = 7) with hp8 | hp8
  · have hl : (legendreSym p 2 : ℂ) = -1 := by simp [hleg2, hp8]
    have hev : Even ((p - 3) / 4) := ⟨p / 8, by omega⟩
    rw [hl, hev.neg_one_pow, mul_one]
  · have hl : (legendreSym p 2 : ℂ) = 1 := by simp [hleg2, hp8]
    have hodd : Odd ((p - 3) / 4) := ⟨p / 8, by omega⟩
    rw [hl, hodd.neg_one_pow, one_mul]

private lemma det_sunMpMatrix_complex_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hp : p % 4 = 3) :
    (sunMpMatrix p (R := ℂ)).det = (-1 : ℂ) ^ ((imagQuadClassNumber p - 1) / 2) := by
  have hp2 : p ≠ 2 := by omega
  let m : ℕ := (p - 3) / 4
  let n : ℕ := (p - 1) / 2
  have hm_eq : p = 4 * m + 3 := by omega
  have hn_eq : n = 2 * m + 1 := by omega
  have hq_eq : (p + 1) / 4 = m + 1 := by omega
  have hn_odd : Odd n := ⟨m, hn_eq⟩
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
          ((-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) *
            (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 * (vsemirnovDiag p 0)⁻¹) *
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
      vsemirnov_single_zero_vecMul_adjV_mul_adjD hp2, smul_dotProduct, smul_eq_mul]
    ring
  let Ualpha : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    (vsemirnovU p).updateRow 0 (vsemirnovAlpha p)
  have hUalpha_eq :
      (vsemirnovAlpha p ⬝ᵥ ((vsemirnovU p).adjugate *ᵥ Pi.single 0 1)) = Ualpha.det :=
    (det_updateRow_zero_eq_dotProduct_adjugate (vsemirnovU p) (vsemirnovAlpha p)).symm
  let s : Fin (n + 1) → ℂ := Fin.cons (1 : ℂ) (vsemirnovX p)
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j ↦
      Fin.cases (Fin.cases (1 : ℂ) (vsemirnovX p) j)
        (fun r ↦ Fin.cases (1 : ℂ)
          (fun c ↦ (vsemirnovX p c - vsemirnovX p r) /
            (1 - vsemirnovX p r * vsemirnovX p c)) j) i
  have hUalpha_mat : Ualpha = Matrix.of fun i j ↦ s i * (s j * W i j) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => dsimp only [Ualpha]; rw [updateRow_self, vsemirnovAlpha_zero]; simp [s, W]
      | succ c =>
        dsimp only [Ualpha]
        rw [updateRow_self, vsemirnovAlpha_succ hp2]
        simp only [s, W, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, of_apply]
        ring
    | succ r =>
      cases j using Fin.cases with
      | zero =>
        dsimp only [Ualpha]
        rw [updateRow_ne (Fin.succ_ne_zero r), vsemirnovU_succ_zero]
        simp [s, W]
      | succ c =>
        dsimp only [Ualpha]
        rw [updateRow_ne (Fin.succ_ne_zero r), vsemirnovU_succ_succ_mod_four_eq_three hp]
        simp only [s, W, Fin.cons_succ, Fin.cases_succ, of_apply]
        ring
  have hs_sq : (∏ i : Fin (n + 1), s i) * (∏ j : Fin (n + 1), s j) =
      ∏ i : Fin n, vsemirnovX p i ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [← sq]
    rw [Fin.prod_univ_succ]
    simp [s]
  have hW_det : W.det =
      -(∏ i : Fin n, vsemirnovX p i) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          ((vsemirnovX p i - vsemirnovX p j) / (1 - vsemirnovX p i * vsemirnovX p j)) ^ 2 :=
    det_borderedRowZeroSkewRatio hn_odd (one_sub_vsemirnovX_mul_ne_zero hp2)
  have hUalpha_det :
      Ualpha.det =
        (∏ i : Fin n, vsemirnovX p i ^ 2) *
          (-(∏ i : Fin n, vsemirnovX p i) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              ((vsemirnovX p i - vsemirnovX p j) /
                (1 - vsemirnovX p i * vsemirnovX p j)) ^ 2) := by
    have hdet_mul : (Matrix.of fun i j ↦ s i * (s j * W i j)).det =
        (∏ i : Fin (n + 1), s i) * ((∏ j : Fin (n + 1), s j) * W.det) := by
      rw [show (Matrix.of fun i j ↦ s i * (s j * W i j)) =
            Matrix.of (fun i j ↦ s i * (Matrix.of (fun r c ↦ s c * W r c) i j)) from rfl,
        det_mul_column, det_mul_row]
    rw [hUalpha_mat, hdet_mul, ← mul_assoc, hs_sq, hW_det]
  have hprod_eq := congrArg ((vsemirnovLambda p)⁻¹ * ·) (vsemirnov_mod_four_eq_three_prod_eq hp)
  have hlam_ne : vsemirnovLambda p ≠ 0 := vsemirnovLambda_ne_zero hp2
  have hprod_cancel :
      vsemirnovLambda p ^ n * (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
          (∏ i : Fin n, vsemirnovX p i ^ 2) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            ((vsemirnovX p i - vsemirnovX p j) / (1 - vsemirnovX p i * vsemirnovX p j)) ^ 2) =
        (vsemirnovLambda p)⁻¹ := by
    rw [mul_one] at hprod_eq
    rw [← hprod_eq, pow_succ (vsemirnovLambda p) n]
    calc
      vsemirnovLambda p ^ n * (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
          (∏ i : Fin n, vsemirnovX p i ^ 2) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            ((vsemirnovX p i - vsemirnovX p j) / (1 - vsemirnovX p i * vsemirnovX p j)) ^ 2)
        = ((vsemirnovLambda p)⁻¹ * vsemirnovLambda p) *
            (vsemirnovLambda p ^ n * (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
              (∏ i : Fin n, vsemirnovX p i ^ 2) *
              (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                ((vsemirnovX p i - vsemirnovX p j) /
                  (1 - vsemirnovX p i * vsemirnovX p j)) ^ 2)) := by
          rw [inv_mul_cancel₀ hlam_ne, one_mul]
      _ = _ := by ring
  have hMp_step :
      (sunMpMatrix p (R := ℂ)).det =
        (vsemirnovLambda p)⁻¹ * (-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) *
          (vsemirnovDiag p 0)⁻¹ * (-(∏ i : Fin n, vsemirnovX p i)) := by
    rw [← det_transpose, hMpT, det_updateCol_zero_eq_dotProduct_adjugate, hdot_reduce, hUalpha_eq,
      hUalpha_det]
    calc
      vsemirnovLambda p ^ n *
          ((-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) * (vsemirnovV p).det ^ 2 *
            (vsemirnovD p).det ^ 2 * (vsemirnovDiag p 0)⁻¹) *
          ((∏ i : Fin n, vsemirnovX p i ^ 2) *
            (-(∏ i : Fin n, vsemirnovX p i) *
              ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                ((vsemirnovX p i - vsemirnovX p j) /
                  (1 - vsemirnovX p i * vsemirnovX p j)) ^ 2))
        = (vsemirnovLambda p ^ n * (vsemirnovV p).det ^ 2 * (vsemirnovD p).det ^ 2 *
              (∏ i : Fin n, vsemirnovX p i ^ 2) *
              (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                ((vsemirnovX p i - vsemirnovX p j) /
                  (1 - vsemirnovX p i * vsemirnovX p j)) ^ 2)) *
            (-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) * (vsemirnovDiag p 0)⁻¹ *
            (-(∏ i : Fin n, vsemirnovX p i)) := by ring
      _ = _ := by rw [hprod_cancel]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hp_pos)
  have hζ_half_ne : vsemirnovZeta p ^ (n * (n + 1) / 2) ≠ 0 :=
    pow_ne_zero _ (vsemirnovZeta_ne_zero p)
  have hζ_one : vsemirnovZeta p ^ (n * (n + 1)) * vsemirnovZeta p ^ ((p + 1) / 4) = 1 := by
    rw [← pow_add, vsemirnovZeta_pow_eq_one_iff]
    refine ⟨(p + 1) / 4, ?_⟩
    rw [hn_eq, hq_eq, hm_eq]
    ring
  have hI_sign : Complex.I * (-1 : ℂ) ^ n * (-Complex.I) ^ n = -((-1 : ℂ) ^ m) := by
    rw [hn_odd.neg_one_pow, hn_eq, pow_succ, pow_mul (-Complex.I) 2 m,
      show (-Complex.I) ^ 2 = -1 by ring_nf; exact Complex.I_sq]
    calc
      Complex.I * (-1 : ℂ) * ((-1 : ℂ) ^ m * (-Complex.I))
        = (-1 : ℂ) ^ m * (Complex.I * Complex.I) * ((-1 : ℂ) * (-1 : ℂ)) := by ring
      _ = -((-1 : ℂ) ^ m) := by rw [Complex.I_mul_I]; ring
  have hMordell :
      -(∏ j ∈ Finset.Icc 1 n, (legendreSym p j : ℂ)) =
        (-1 : ℂ) ^ ((imagQuadClassNumber p - 1) / 2) := by
    exact_mod_cast neg_prod_legendreSym_eq_neg_one_pow_imagQuadClassNumber hp3 hp
  rw [hMp_step, vsemirnovLambda_inv_mod_four_eq_three hp,
    vsemirnovDiag_zero_inv_mod_four_eq_three hp, prod_vsemirnovX_eq]
  calc
    Complex.I * (legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ)⁻¹ * vsemirnovZeta p ^ ((p + 1) / 4) *
        (-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) *
        ((-Complex.I) ^ n * vsemirnovZeta p ^ (n * (n + 1) / 2) * (Real.sqrt p : ℂ)) *
        -((∏ j ∈ Finset.Icc 1 n, (legendreSym p j : ℂ)) *
          (vsemirnovZeta p ^ (n * (n + 1) / 2))⁻¹)
      = (Complex.I * (-1 : ℂ) ^ n * (-Complex.I) ^ n) * (legendreSym p 2 : ℂ) *
          ((Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ)) *
          (vsemirnovZeta p ^ (n * (n + 1)) * vsemirnovZeta p ^ ((p + 1) / 4)) *
          (vsemirnovZeta p ^ (n * (n + 1) / 2) * (vsemirnovZeta p ^ (n * (n + 1) / 2))⁻¹) *
          (-(∏ j ∈ Finset.Icc 1 n, (legendreSym p j : ℂ))) := by ring
    _ = -((legendreSym p 2 : ℂ) * (-1 : ℂ) ^ m) *
          (-(∏ j ∈ Finset.Icc 1 n, (legendreSym p j : ℂ))) := by
        rw [hI_sign, inv_mul_cancel₀ hsqrt_ne, hζ_one, mul_inv_cancel₀ hζ_half_ne]
        ring
    _ = (-1 : ℂ) ^ ((imagQuadClassNumber p - 1) / 2) := by
        rw [legendreSym_two_mul_neg_one_pow_mod_four_eq_three hp, neg_neg, one_mul, hMordell]

/-- **Wang–Wu's theorem (`\eqref{Mp}`)** for primes `p > 3` with `p ≡ 3 (mod 4)` over any
commutative ring `R`: `(sunMpMatrix p).det = (-1) ^ ((imagQuadClassNumber p - 1) / 2)`. -/
theorem det_sunMpMatrix_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hp : p % 4 = 3) {R : Type*} [CommRing R] :
    (sunMpMatrix p (R := R)).det = (-1 : R) ^ ((imagQuadClassNumber p - 1) / 2) := by
  have hZ : (sunMpMatrix p (R := ℤ)).det = (-1 : ℤ) ^ ((imagQuadClassNumber p - 1) / 2) := by
    apply Int.cast_injective (α := ℂ)
    have hmap := (Int.castRingHom ℂ).map_det (sunMpMatrix p (R := ℤ))
    have hm : (Int.castRingHom ℂ).mapMatrix (sunMpMatrix p (R := ℤ)) =
        sunMpMatrix p (R := ℂ) := by
      ext i j
      by_cases hi : i = 0 <;> simp [hi]
    rw [hm, det_sunMpMatrix_complex_mod_four_eq_three hp3 hp] at hmap
    simpa using hmap
  let φ : ℤ →+* R := Int.castRingHom R
  have hmR : φ.mapMatrix (sunMpMatrix p (R := ℤ)) = sunMpMatrix p (R := R) := by
    ext i j
    by_cases hi : i = 0 <;> simp [hi, φ]
  rw [← hmR, ← φ.map_det, hZ]
  simp [φ]

/-! ### 3. Section 3 Reduction, `\eqref{simple}`, and Theorem 1(ii) (`\eqref{main3}`) -/

private lemma det_legendreSimpleMatrix_one_rat_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (hp : p % 4 = 3) :
    (legendreSimpleMatrix p (1 : ℚ)).det = 1 := by
  have hp2 : p ≠ 2 := by omega
  have hneg1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp]
  let n : ℕ := (p - 1) / 2
  let M_star : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    reindex Fin.revPerm Fin.revPerm (sunMpMatrix p (R := ℚ))
  have hM_star_det : M_star.det = (-1 : ℚ) ^ ((imagQuadClassNumber p - 1) / 2) := by
    dsimp only [M_star]
    rw [det_reindex_self, det_sunMpMatrix_mod_four_eq_three hp3 hp]
  have hM_star_last (j : Fin (n + 1)) : M_star (Fin.last n) j = 1 := by
    simp [M_star]
  have hM_star_castSucc (r : Fin n) (j : Fin (n + 1)) :
      M_star r.castSucc j = (legendreSym p ((j.val : ℤ) - r.val) : ℚ) := by
    have hne : Fin.rev r.castSucc ≠ (0 : Fin (n + 1)) := by
      intro h0
      have hv := congrArg Fin.val h0
      simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_zero] at hv
      omega
    simp only [M_star, reindex_apply, submatrix_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      sunMpMatrix_apply, hne, ↓reduceIte]
    have hdiff : ((Fin.rev r.castSucc).val : ℤ) - (Fin.rev j).val = (j.val : ℤ) - r.val := by
      simp only [Fin.val_rev, Fin.val_castSucc]
      have hr := r.isLt
      have hj := j.isLt
      omega
    rw [hdiff]
  let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    Matrix.of fun i j ↦ (legendreSym p ((j.val : ℤ) - i.val) : ℚ)
  have hH_det : H.det = 1 := by
    have hT : Hᵀ =
        Matrix.of fun i j : Fin (n + 1) ↦ (legendreSym p ((i.val : ℤ) - j.val) : ℚ) := by
      ext i j; simp [H]
    rw [← det_transpose, hT]
    exact det_legendreDiff_full_eq_one_of_mod_four_eq_three hp
  let c : Fin (n + 1) → ℚ := Hᵀ.adjugate *ᵥ (fun _ ↦ 1)
  have hc_sum (j : Fin (n + 1)) :
      ∑ i : Fin (n + 1), (legendreSym p ((j.val : ℤ) - i.val) : ℚ) * c i = 1 := by
    have hmul : Hᵀ *ᵥ c = fun _ ↦ 1 := by
      rw [mulVec_mulVec, mul_adjugate, det_transpose, hH_det, one_smul, one_mulVec]
    simpa [mulVec, dotProduct, H] using congrFun hmul j
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    Matrix.of fun i j ↦ if i = Fin.last n then c j else if i = j then 1 else 0
  have hA_tri : A.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hi_ne : i ≠ Fin.last n := Fin.ne_last_of_lt hij
    simp [A, hi_ne, hne]
  have hAH : A * H = M_star := by
    ext i j
    change ∑ k : Fin (n + 1), A i k * H k j = M_star i j
    cases i using Fin.lastCases with
    | last =>
      rw [hM_star_last]
      simpa [A, H, mul_comm] using hc_sum j
    | cast r =>
      rw [hM_star_castSucc, Finset.sum_eq_single r.castSucc]
      · simp [A, H, Fin.castSucc_ne_last]
      · intro k _ hk
        simp [A, Fin.castSucc_ne_last, hk.symm]
      · simp
  have hA_det : A.det = (-1 : ℚ) ^ ((imagQuadClassNumber p - 1) / 2) := by
    calc
      A.det = A.det * H.det := by rw [hH_det, mul_one]
      _ = (A * H).det := (det_mul A H).symm
      _ = M_star.det := by rw [hAH]
      _ = (-1 : ℚ) ^ ((imagQuadClassNumber p - 1) / 2) := hM_star_det
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := M_star * Aᵀ
  have hB_det : B.det = 1 := by
    rw [det_mul, det_transpose, hM_star_det, hA_det, ← sq, ← pow_mul, mul_comm, pow_mul,
      neg_one_sq, one_pow]
  have hB_cast_cast (r s : Fin n) :
      B r.castSucc s.castSucc = (legendreSym p ((s.val : ℤ) - r.val) : ℚ) := by
    change ∑ k : Fin (n + 1), M_star r.castSucc k * A s.castSucc k = _
    rw [Finset.sum_eq_single s.castSucc]
    · simp [A, Fin.castSucc_ne_last, hM_star_castSucc]
    · intro k _ hk
      simp [A, Fin.castSucc_ne_last, hk.symm]
    · simp
  have hB_cast_last (r : Fin n) : B r.castSucc (Fin.last n) = -1 := by
    change ∑ k : Fin (n + 1), M_star r.castSucc k * A (Fin.last n) k = -1
    have hcongr : ∑ k : Fin (n + 1), M_star r.castSucc k * A (Fin.last n) k =
        -(∑ k : Fin (n + 1), (legendreSym p ((r.val : ℤ) - k.val) : ℚ) * c k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : (k.val : ℤ) - r.val = (-1 : ℤ) * ((r.val : ℤ) - k.val) := by ring
      simp only [A, of_apply, ↓reduceIte, hM_star_castSucc, hsub, legendreSym.mul, hneg1,
        Int.cast_mul, Int.cast_neg, Int.cast_one]
      ring
    have hcr := hc_sum r.castSucc
    simp only [Fin.val_castSucc] at hcr
    rw [hcongr, hcr]
  have hB_last_cast (s : Fin n) : B (Fin.last n) s.castSucc = 1 := by
    change ∑ k : Fin (n + 1), M_star (Fin.last n) k * A s.castSucc k = 1
    rw [Finset.sum_eq_single s.castSucc]
    · simp [A, Fin.castSucc_ne_last, hM_star_last]
    · intro k _ hk
      simp [A, Fin.castSucc_ne_last, hk.symm]
    · simp
  let c_sum : ℚ := ∑ k : Fin (n + 1), c k
  have hB_last_last : B (Fin.last n) (Fin.last n) = c_sum := by
    change ∑ k : Fin (n + 1), M_star (Fin.last n) k * A (Fin.last n) k = c_sum
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [A, hM_star_last]
  let B_star : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := B.updateRow (Fin.last n) (fun _ ↦ 1)
  have hB_row :
      B = B_star.updateRow (Fin.last n)
        (B_star (Fin.last n) + Pi.single (Fin.last n) (c_sum - 1)) := by
    ext i j
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => simp [B_star, hB_last_last]
      | cast s => simp [B_star, hB_last_cast, Fin.castSucc_ne_last]
    | cast r => simp [B_star, Fin.castSucc_ne_last]
  have hM0_det :
      (B_star.updateRow (Fin.last n) (Pi.single (Fin.last n) (c_sum - 1))).det = 0 := by
    let M0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
      reindex Fin.revPerm Fin.revPerm
        (B_star.updateRow (Fin.last n) (Pi.single (Fin.last n) (c_sum - 1)))
    have hM0_row0 : ∀ r : Fin n, M0 0 r.succ = 0 := by
      intro r
      simp [M0, Fin.rev_succ, Fin.castSucc_ne_last]
    have hM0_sub : M0.submatrix Fin.succ Fin.succ =
        Matrix.of fun r s : Fin n ↦ (legendreSym p ((r.val : ℤ) - s.val) : ℚ) := by
      ext r s
      simp only [M0, submatrix_apply, reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
        Fin.rev_succ, updateRow_ne (Fin.castSucc_ne_last (Fin.rev r)), B_star, hB_cast_cast]
      have hdiff : ((Fin.rev s).val : ℤ) - (Fin.rev r).val = (r.val : ℤ) - s.val := by
        simp only [Fin.val_rev]
        have hr := r.isLt
        have hs := s.isLt
        omega
      rw [hdiff]
      rfl
    rw [← det_reindex_self Fin.revPerm
      (B_star.updateRow (Fin.last n) (Pi.single (Fin.last n) (c_sum - 1)))]
    change M0.det = 0
    rw [det_succ_row_zero, Fin.sum_univ_succ]
    have htail : ∑ r : Fin n,
        (-1 : ℚ) ^ r.succ.val * M0 0 r.succ *
          (M0.submatrix Fin.succ r.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [hM0_row0 r, mul_zero, zero_mul]
    rw [htail, add_zero, Fin.succAbove_zero, hM0_sub,
      det_legendreDiff_half_eq_zero_of_mod_four_eq_three hp, mul_zero]
  have hB_star_det : B_star.det = 1 := by
    have hadd := congrArg Matrix.det hB_row
    rw [det_updateRow_add,
      show B_star.updateRow (Fin.last n) (B_star (Fin.last n)) = B_star from
        updateRow_eq_self B_star (Fin.last n),
      hM0_det, add_zero] at hadd
    rw [← hadd, hB_det]
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = Fin.last n then 1 else 0
  have hL_tri : L.IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hj_ne : j ≠ Fin.last n := Fin.ne_last_of_lt hij
    simp [L, hne, hj_ne]
  have hL_det : L.det = 1 := by
    rw [det_of_isUpperTriangular hL_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [L]
  have hLB_last (j : Fin (n + 1)) : (L * B_star) (Fin.last n) j = 1 := by
    change ∑ k : Fin (n + 1), L (Fin.last n) k * B_star k j = 1
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp [L, B_star]
    · intro k _ hk
      simp [L, hk.symm, hk]
    · simp
  have hLB_cast (r : Fin n) (j : Fin (n + 1)) :
      (L * B_star) r.castSucc j = B r.castSucc j + 1 := by
    change ∑ k : Fin (n + 1), L r.castSucc k * B_star k j = _
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_single r]
    · simp [L, B_star, Fin.castSucc_ne_last]
    · intro k _ hk
      have hne : r.castSucc ≠ k.castSucc := fun h ↦ hk (Fin.castSucc_injective _ h).symm
      simp [L, hne, Fin.castSucc_ne_last]
    · simp
  let M1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    reindex Fin.revPerm Fin.revPerm (L * B_star)
  have hM1_00 : M1 0 0 = 1 := by
    simp [M1, hLB_last]
  have hM1_col0 (r : Fin n) : M1 r.succ 0 = 0 := by
    simp [M1, Fin.rev_succ, hLB_cast, hB_cast_last]
  have hM1_sub : M1.submatrix Fin.succ Fin.succ = legendreSimpleMatrix p (1 : ℚ) := by
    ext r s
    simp only [M1, submatrix_apply, reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      Fin.rev_succ, hLB_cast, hB_cast_cast, legendreSimpleMatrix_apply]
    have hdiff : ((Fin.rev s).val : ℤ) - (Fin.rev r).val = (r.val + 1 : ℤ) - (s.val + 1 : ℤ) := by
      simp only [Fin.val_rev]
      have hr := r.isLt
      have hs := s.isLt
      omega
    rw [hdiff, add_comm]
  have hM1_det : M1.det = (legendreSimpleMatrix p (1 : ℚ)).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    have htail : ∑ r : Fin n,
        (-1 : ℚ) ^ r.succ.val * M1 r.succ 0 *
          (M1.submatrix r.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [hM1_col0 r, mul_zero, zero_mul]
    rw [htail, add_zero, hM1_00, Fin.val_zero, pow_zero, one_mul, one_mul, Fin.succAbove_zero,
      hM1_sub]
  rw [← hM1_det]
  change (reindex Fin.revPerm Fin.revPerm (L * B_star)).det = 1
  rw [det_reindex_self, det_mul, hL_det, hB_star_det, one_mul]

/-- **Equation `\eqref{simple}` for `p ≡ 3 (mod 4)`**: over any commutative ring `R` and any
`x : R`, `(legendreSimpleMatrix p x).det = x`. -/
theorem det_legendreSimpleMatrix_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    {R : Type*} [CommRing R] (x : R) :
    (legendreSimpleMatrix p x).det = x := by
  have hp3_le : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  rcases eq_or_lt_of_le hp3_le with rfl | hp3
  · simp [legendreSimpleMatrix_def]
  · have h1_Z : (legendreSimpleMatrix p (1 : ℤ)).det = 1 := by
      apply Int.cast_injective (α := ℚ)
      have hmap := (Int.castRingHom ℚ).map_det (legendreSimpleMatrix p (1 : ℤ))
      rw [ringHom_mapMatrix_legendreSimpleMatrix, map_one,
        det_legendreSimpleMatrix_one_rat_of_mod_four_eq_three hp3 hp] at hmap
      simpa using hmap
    exact det_legendreSimpleMatrix_commRing_of_at_one_mod_four_eq_three hp h1_Z x

/-- **Theorem 1(ii) (`\eqref{main3}`)** for every prime `p ≡ 3 (mod 4)` (including `p = 3`) over
any commutative ring `R`: `(legendreComboMatrix p x y z w).det = x`. -/
theorem theorem1_part2_commRing {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    {R : Type*} [CommRing R] (x y z w : R) :
    (legendreComboMatrix p x y z w).det = x := by
  have hp3_le : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  rcases eq_or_lt_of_le hp3_le with rfl | hp3
  · exact theorem1_part2_three x y z w
  · exact theorem1_part2_commRing_of_simple hp3 hp
      (fun k ↦ det_legendreSimpleMatrix_of_mod_four_eq_three hp k) x y z w

end Papers.arxiv_2408_07034
