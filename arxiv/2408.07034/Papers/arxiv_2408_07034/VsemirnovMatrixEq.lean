module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Keqin Liu, Zhi-Wei Sun, and Li-Yuan Wang, "On a determinant involving linear combinations of
Legendre symbols", arXiv:2408.07034, https://arxiv.org/abs/2408.07034. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2408_07034.VsemirnovDecomp

import PaperLib.NumberTheory.LegendreSymbol.GaussSum
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TauCeti.Data.ZMod.Count

/-!
# Vsemirnov's Matrix Equation, Diagonal Square, and Adjugate Identities

This module establishes the cyclotomic matrix equation of Vsemirnov (`[V1, Theorem 2]`, `[V3]`)
and the auxiliary adjugate and diagonal-entry identities used in Sections 4–5 of Liu, Sun, and
Wang (`arXiv:2408.07034`):

1. **Vsemirnov vector `vsemirnovAlpha`**: `α = (1, ζ⁻², …, ζ⁻²ⁿ)` and its relation
   `α_{k+1} = x_k²` to the half-interval sequence `vsemirnovX`.
2. **Evaluation of `d_{00}²`**: exact formula for `vsemirnovDiag p 0 ^ 2` for every odd prime `p`,
   specializing to `p⁻¹ * ζ ^ (-(p - 1) / 4)` for `p ≡ 1 (mod 4)` and
   `-(p⁻¹ * ζ ^ ((p + 1) / 4))` for `p ≡ 3 (mod 4)`.
3. **Row-zero and adjugate identities via Lagrange interpolation**: `(D * V) 0 = d₀₀ · 1`, the
   cofactor formula for `(vsemirnovV p).adjugate 0 k` (and `k 0`), and the boundary vectors
   `Pi.single 0 1 ᵥ* (V.adjugate * D.adjugate)`, `(D.adjugate * V.adjugate) *ᵥ Pi.single 0 1`,
   and `V.adjugate *ᵥ 1`.
4. **Vsemirnov's matrix decomposition**: `legendreDiffMatrix_eq_vsemirnov` proving
   `[(j - i)/p]_{0 ≤ i, j ≤ (p - 1) / 2} = λ * (V * D * U * D * V)` for every odd prime `p`,
   together with its transpose `legendreDiffMatrix_neg_eq_vsemirnov_transpose`.

## Main declarations

* `Papers.arxiv_2408_07034.vsemirnovAlpha`, `Papers.arxiv_2408_07034.vsemirnovAlpha_def`,
  `Papers.arxiv_2408_07034.vsemirnovAlpha_apply`,
  `Papers.arxiv_2408_07034.vsemirnovAlpha_zero`, `Papers.arxiv_2408_07034.vsemirnovAlpha_succ`
* `Papers.arxiv_2408_07034.vsemirnovD_zero_sq_mod_four_eq_one`,
  `Papers.arxiv_2408_07034.vsemirnovD_zero_sq_mod_four_eq_three`,
  `Papers.arxiv_2408_07034.vsemirnovD_zero_sq`
* `Papers.arxiv_2408_07034.vsemirnovD_mul_vsemirnovV_row_zero`,
  `Papers.arxiv_2408_07034.vsemirnov_single_zero_vecMul_D_mul_V`,
  `Papers.arxiv_2408_07034.vsemirnov_V_mul_D_mulVec_single_zero`,
  `Papers.arxiv_2408_07034.vsemirnovV_adjugate_row_zero`,
  `Papers.arxiv_2408_07034.vsemirnovV_adjugate_col_zero`,
  `Papers.arxiv_2408_07034.vsemirnovD_adjugate_apply`,
  `Papers.arxiv_2408_07034.vsemirnov_single_zero_vecMul_adjV_mul_adjD`,
  `Papers.arxiv_2408_07034.vsemirnov_adjD_mul_adjV_mulVec_single_zero`,
  `Papers.arxiv_2408_07034.vsemirnovV_adjugate_mulVec_ones`
* `Papers.arxiv_2408_07034.legendreDiffMatrix_eq_vsemirnov`,
  `Papers.arxiv_2408_07034.legendreDiffMatrix_neg_eq_vsemirnov_transpose`

## Source correspondence

* Section 4 (`\cite[Theorem 2]{V1}`, `\cite{V3}`): `legendreDiffMatrix_eq_vsemirnov`,
  `legendreDiffMatrix_neg_eq_vsemirnov_transpose`.
* Section 4 (`\label{New-decompose}` proof): `vsemirnovD_mul_vsemirnovV_row_zero`,
  `vsemirnov_single_zero_vecMul_D_mul_V`, `vsemirnov_V_mul_D_mulVec_single_zero`,
  `vsemirnovD_zero_sq_mod_four_eq_one`, `vsemirnovD_zero_sq_mod_four_eq_three`,
  `vsemirnovD_zero_sq`.
* Section 5 (`\eqref{Rx}` derivation) and Section 3 (`M_p` adjugate computation):
  `vsemirnovV_adjugate_row_zero`, `vsemirnovV_adjugate_col_zero`, `vsemirnovAlpha`,
  `vsemirnov_single_zero_vecMul_adjV_mul_adjD`, `vsemirnov_adjD_mul_adjV_mulVec_single_zero`,
  `vsemirnovV_adjugate_mulVec_ones`.
-/

public section

namespace Papers.arxiv_2408_07034

open Complex Finset Polynomial
open scoped Matrix

/-! ### 1. Vsemirnov Vector `vsemirnovAlpha` and Half-Interval Helpers -/

/-- Vsemirnov's vector `α = (1, ζ⁻², ζ⁻⁴, ..., ζ⁻²ⁿ)` indexed by `Fin ((p - 1) / 2 + 1)`. -/
noncomputable def vsemirnovAlpha (p : ℕ) : Fin ((p - 1) / 2 + 1) → ℂ :=
  fun k ↦ vsemirnovZeta p ^ (-(2 * (k.val : ℤ)))

/-- Defining formula for `vsemirnovAlpha`. -/
theorem vsemirnovAlpha_def (p : ℕ) :
    vsemirnovAlpha p = fun k : Fin ((p - 1) / 2 + 1) ↦
      vsemirnovZeta p ^ (-(2 * (k.val : ℤ))) := by rfl

/-- Pointwise formula for `vsemirnovAlpha`. -/
@[simp]
theorem vsemirnovAlpha_apply (p : ℕ) (k : Fin ((p - 1) / 2 + 1)) :
    vsemirnovAlpha p k = vsemirnovZeta p ^ (-(2 * (k.val : ℤ))) := by rfl

/-- The zero-th entry of `vsemirnovAlpha p` is `1`. -/
theorem vsemirnovAlpha_zero (p : ℕ) : vsemirnovAlpha p 0 = 1 := by
  simp

/-- For an odd prime `p`, `vsemirnovAlpha p k.succ = vsemirnovX p k ^ 2`. -/
theorem vsemirnovAlpha_succ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : Fin ((p - 1) / 2)) :
    vsemirnovAlpha p k.succ = vsemirnovX p k ^ 2 := by
  rw [vsemirnovAlpha_apply, Fin.val_succ, vsemirnovX_sq hp2, neg_mul]

private lemma sum_Icc_two_mul (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, 2 * k = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]; ring

private lemma sum_univ_two_mul_fin (n : ℕ) :
    ∑ k : Fin (n + 1), 2 * k.val = n * (n + 1) := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma prod_Icc_eq_prod_fin {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ k ∈ Finset.Icc 1 n, f k = ∏ k : Fin n, f (k.val + 1) := by
  have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨k, hk, hk1⟩ ↦ by omega⟩
  rw [hIcc, Finset.prod_image (fun _ _ _ _ h ↦ by omega),
    ← Fin.prod_univ_eq_prod_range (fun k ↦ f (k + 1))]

private lemma vsemirnovZeta_zpow_eq_of_modEq {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hab : a ≡ b [ZMOD p]) : vsemirnovZeta p ^ a = vsemirnovZeta p ^ b := by
  have hdiff : (p : ℤ) ∣ a - b := Int.modEq_iff_dvd.mp hab.symm
  have h1 : vsemirnovZeta p ^ (a - b) = 1 := (vsemirnovZeta_zpow_eq_one_iff _).mpr hdiff
  rw [zpow_sub₀ (vsemirnovZeta_ne_zero p),
    div_eq_one_iff_eq (zpow_ne_zero _ (vsemirnovZeta_ne_zero p))] at h1
  exact h1

private lemma prod_Icc_split_even_neg_even {M : Type*} [CommMonoid M] {p : ℕ}
    (hp_odd : Odd p) (f : ℕ → M) :
    ∏ r ∈ Finset.Icc 1 (p - 1), f r =
      (∏ s ∈ Finset.Icc 1 ((p - 1) / 2), f (2 * s)) *
        ∏ r ∈ Finset.Icc 1 ((p - 1) / 2), f (p - 2 * r) := by
  let S₁ := (Finset.Icc 1 ((p - 1) / 2)).image (fun s ↦ 2 * s)
  let S₂ := (Finset.Icc 1 ((p - 1) / 2)).image (fun r ↦ p - 2 * r)
  have hodd_val : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨s, hs, rfl⟩
    rcases hx2 with ⟨r, hr, hsr⟩
    rw [Finset.mem_Icc] at hs hr; omega
  have hunion : Finset.Icc 1 (p - 1) = S₁ ∪ S₂ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, S₁, S₂]
    constructor
    · rintro ⟨hx1, hx2⟩
      rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
      · exact Or.inl ⟨k, ⟨by omega, by omega⟩, rfl⟩
      · exact Or.inr ⟨(p - (2 * k + 1)) / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨r, hr, rfl⟩) <;> omega
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  · exact Finset.prod_image (fun _ _ _ _ h ↦ by omega)
  · rw [Finset.prod_image]
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    dsimp only at hab
    omega

private lemma vsemirnovZeta_pow_half_mul_succ_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) :
    vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) = vsemirnovZeta p ^ ((p - 1) / 4) := by
  set q := (p - 1) / 4
  have hhalf : (p - 1) / 2 = 2 * q := by omega
  have hp_eq : p = 4 * q + 1 := by omega
  have hexp : ((p - 1) / 2) * ((p - 1) / 2 + 1) = p * q + q := by rw [hhalf, hp_eq]; ring
  rw [hexp, pow_add, pow_mul, vsemirnovZeta_pow_prime, one_pow, one_mul]

private lemma vsemirnovZeta_pow_half_mul_succ_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) :
    vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) =
      vsemirnovZeta p ^ (-(((p + 1) / 4 : ℕ) : ℤ)) := by
  set m := (p - 3) / 4
  have hhalf : (p - 1) / 2 = 2 * m + 1 := by omega
  have hq : (p + 1) / 4 = m + 1 := by omega
  have hp_eq : p = 4 * m + 3 := by omega
  have hexp : ((p - 1) / 2) * ((p - 1) / 2 + 1) + (p + 1) / 4 = p * (m + 1) := by
    rw [hhalf, hq, hp_eq]; ring
  have hmul : vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) *
      vsemirnovZeta p ^ ((p + 1) / 4) = 1 := by
    rw [← pow_add, hexp, pow_mul, vsemirnovZeta_pow_prime, one_pow]
  rw [zpow_neg, zpow_natCast]
  exact eq_inv_of_mul_eq_one_left hmul

/-! ### 2. Evaluation of `d_{00}^2` -/

private lemma vsemirnovDiag_zero_inv_eq_prod_Icc {p : ℕ} :
    (vsemirnovDiag p 0)⁻¹ =
      ∏ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 - vsemirnovZeta p ^ (2 * k)) := by
  rw [vsemirnovDiag_apply, Finset.prod_inv_distrib, inv_inv]
  have hfin : (Finset.univ.erase (0 : Fin ((p - 1) / 2 + 1))) =
      (Finset.univ : Finset (Fin ((p - 1) / 2))).image Fin.succ := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true, Finset.mem_image, true_and]
    exact ⟨fun hx ↦ ⟨x.pred hx, Fin.succ_pred x hx⟩, fun ⟨y, hy⟩ ↦ hy ▸ Fin.succ_ne_zero y⟩
  rw [hfin, Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h), prod_Icc_eq_prod_fin]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [Fin.val_succ]

private lemma vsemirnovDiag_zero_inv_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (vsemirnovDiag p 0)⁻¹ ^ 2 =
      (-1 : ℂ) ^ ((p - 1) / 2) *
        vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) * (p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  set n := (p - 1) / 2
  rw [vsemirnovDiag_zero_inv_eq_prod_Icc, pow_two]
  have hrewrite :
      (∏ k ∈ Finset.Icc 1 n, (1 - vsemirnovZeta p ^ (2 * k))) =
        ∏ k ∈ Finset.Icc 1 n,
          ((-1 : ℂ) * vsemirnovZeta p ^ (2 * k) * (1 - vsemirnovZeta p ^ (p - 2 * k))) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hmul : vsemirnovZeta p ^ (2 * k) * vsemirnovZeta p ^ (p - 2 * k) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : 2 * k ≤ p), vsemirnovZeta_pow_prime]
    calc
      1 - vsemirnovZeta p ^ (2 * k)
          = vsemirnovZeta p ^ (2 * k) * vsemirnovZeta p ^ (p - 2 * k) -
              vsemirnovZeta p ^ (2 * k) := by rw [hmul]
      _ = (-1 : ℂ) * vsemirnovZeta p ^ (2 * k) * (1 - vsemirnovZeta p ^ (p - 2 * k)) := by ring
  conv_lhs => rhs; rw [hrewrite]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
    Nat.add_sub_cancel, Finset.prod_pow_eq_pow_sum, sum_Icc_two_mul]
  have hprod :
      (∏ k ∈ Finset.Icc 1 n, (1 - vsemirnovZeta p ^ (2 * k))) *
        (∏ k ∈ Finset.Icc 1 n, (1 - vsemirnovZeta p ^ (p - 2 * k))) = (p : ℂ) := by
    rw [← prod_Icc_split_even_neg_even hodd (fun r ↦ 1 - vsemirnovZeta p ^ r)]
    exact prod_Icc_one_sub_vsemirnovZeta
  calc
    (∏ k ∈ Finset.Icc 1 n, (1 - vsemirnovZeta p ^ (2 * k))) *
        ((-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) *
          ∏ k ∈ Finset.Icc 1 n, (1 - vsemirnovZeta p ^ (p - 2 * k)))
        = (-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) *
            ((∏ k ∈ Finset.Icc 1 n, (1 - vsemirnovZeta p ^ (2 * k))) *
              ∏ k ∈ Finset.Icc 1 n, (1 - vsemirnovZeta p ^ (p - 2 * k))) := by ring
    _ = (-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) * (p : ℂ) := by rw [hprod]

/-- Evaluation of `vsemirnovDiag p 0 ^ 2` for primes `p ≡ 1 (mod 4)`. -/
theorem vsemirnovD_zero_sq_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    vsemirnovDiag p 0 ^ 2 =
      (p : ℂ)⁻¹ * vsemirnovZeta p ^ (-(((p - 1) / 4 : ℕ) : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hinv_sq := vsemirnovDiag_zero_inv_sq hp2
  have heven : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
  rw [heven.neg_one_pow, one_mul, vsemirnovZeta_pow_half_mul_succ_mod_four_eq_one hp4] at hinv_sq
  have hsq : vsemirnovDiag p 0 ^ 2 = ((vsemirnovDiag p 0)⁻¹ ^ 2)⁻¹ := by rw [inv_pow, inv_inv]
  rw [hsq, hinv_sq, mul_inv, ← zpow_natCast, ← zpow_neg, mul_comm]

/-- Evaluation of `vsemirnovDiag p 0 ^ 2` for primes `p ≡ 3 (mod 4)`. -/
theorem vsemirnovD_zero_sq_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    vsemirnovDiag p 0 ^ 2 =
      -((p : ℂ)⁻¹ * vsemirnovZeta p ^ (((p + 1) / 4 : ℕ) : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hinv_sq := vsemirnovDiag_zero_inv_sq hp2
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
  rw [hodd.neg_one_pow, vsemirnovZeta_pow_half_mul_succ_mod_four_eq_three hp4] at hinv_sq
  have hsq : vsemirnovDiag p 0 ^ 2 = ((vsemirnovDiag p 0)⁻¹ ^ 2)⁻¹ := by rw [inv_pow, inv_inv]
  rw [hsq, hinv_sq, show (-1 : ℂ) * vsemirnovZeta p ^ (-(((p + 1) / 4 : ℕ) : ℤ)) * (p : ℂ) =
      -((p : ℂ) * vsemirnovZeta p ^ (-(((p + 1) / 4 : ℕ) : ℤ))) by ring, inv_neg, mul_inv,
    zpow_neg, inv_inv]

/-- Evaluation of `vsemirnovDiag p 0 ^ 2` for every odd prime `p`. -/
theorem vsemirnovD_zero_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    vsemirnovDiag p 0 ^ 2 =
      if p % 4 = 1 then (p : ℂ)⁻¹ * vsemirnovZeta p ^ (-(((p - 1) / 4 : ℕ) : ℤ))
      else -((p : ℂ)⁻¹ * vsemirnovZeta p ^ (((p + 1) / 4 : ℕ) : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hodd := hp.odd_of_ne_two hp2
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp hodd; omega
  split_ifs with hp4
  · exact vsemirnovD_zero_sq_mod_four_eq_one hp4
  · exact vsemirnovD_zero_sq_mod_four_eq_three (hmod.resolve_left hp4)

/-! ### 3. Row-Zero Identities and `V.adjugate` via Lagrange Interpolation -/

/-- Row `0` of `vsemirnovD p * vsemirnovV p` is constantly `vsemirnovDiag p 0`. -/
theorem vsemirnovD_mul_vsemirnovV_row_zero {p : ℕ} :
    (fun _ : Fin ((p - 1) / 2 + 1) ↦ vsemirnovDiag p 0) =
      (vsemirnovD p * vsemirnovV p) 0 := by
  ext j
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp only [vsemirnovD_apply, ↓reduceIte, vsemirnovV_apply, Fin.val_zero, mul_zero,
      zero_mul, pow_zero, mul_one]
  · intro x _ hx0; simp [vsemirnovD_apply, hx0.symm]
  · intro h0; exact (h0 (Finset.mem_univ 0)).elim

/-- Left multiplication of `vsemirnovD p * vsemirnovV p` by `Pi.single 0 1`. -/
theorem vsemirnov_single_zero_vecMul_D_mul_V {p : ℕ} :
    Pi.single 0 (1 : ℂ) ᵥ* (vsemirnovD p * vsemirnovV p) = fun _ ↦ vsemirnovDiag p 0 := by
  ext j
  rw [Matrix.single_vecMul, one_smul, Matrix.row_apply, ← vsemirnovD_mul_vsemirnovV_row_zero]

/-- Right multiplication of `vsemirnovV p * vsemirnovD p` by `Pi.single 0 1`. -/
theorem vsemirnov_V_mul_D_mulVec_single_zero {p : ℕ} :
    (vsemirnovV p * vsemirnovD p) *ᵥ Pi.single 0 (1 : ℂ) = fun _ ↦ vsemirnovDiag p 0 := by
  have hsym : (vsemirnovV p * vsemirnovD p)ᵀ = vsemirnovD p * vsemirnovV p := by
    rw [Matrix.transpose_mul, (vsemirnovD_isSymm p).eq, (vsemirnovV_isSymm p).eq]
  ext i
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    ← Matrix.transpose_apply (vsemirnovV p * vsemirnovD p) 0 i, hsym,
    ← vsemirnovD_mul_vsemirnovV_row_zero]

private lemma sum_vsemirnovDiag_mul_eval {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {P : ℂ[X]} (hP : P.degree < (((p - 1) / 2 + 1 : ℕ) : WithBot ℕ)) :
    ∑ k : Fin ((p - 1) / 2 + 1),
        vsemirnovDiag p k * P.eval (vsemirnovZeta p ^ (2 * k.val)) =
      P.coeff ((p - 1) / 2) := by
  let x : Fin ((p - 1) / 2 + 1) → ℂ := fun k ↦ vsemirnovZeta p ^ (2 * k.val)
  have hinj : Set.InjOn x (Finset.univ : Finset (Fin ((p - 1) / 2 + 1))) :=
    (vsemirnovZeta_two_mul_injective hp2).injOn
  have hcard : #(Finset.univ : Finset (Fin ((p - 1) / 2 + 1))) = (p - 1) / 2 + 1 :=
    Finset.card_fin _
  have hcoeff := Lagrange.coeff_eq_sum hinj (by simpa [hcard] using hP)
  rw [hcard, Nat.add_sub_cancel] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_eq_mul_inv, mul_comm, ← Finset.prod_inv_distrib, ← vsemirnovDiag_apply]

private lemma sum_vsemirnovDiag_mul_zpow_neg_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ k : Fin ((p - 1) / 2 + 1),
        vsemirnovDiag p k * vsemirnovZeta p ^ (-(2 * (k.val : ℤ))) =
      (-1 : ℂ) ^ ((p - 1) / 2) *
        (vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)))⁻¹ := by
  set n := (p - 1) / 2
  let x : Fin ((p - 1) / 2 + 1) → ℂ := fun k ↦ vsemirnovZeta p ^ (2 * k.val)
  let N : ℂ[X] := Lagrange.nodal Finset.univ x
  have hN_eval0 : N.eval 0 = (-1 : ℂ) ^ (n + 1) * vsemirnovZeta p ^ (n * (n + 1)) := by
    rw [Lagrange.eval_nodal]
    have hsub (k : Fin ((p - 1) / 2 + 1)) : (0 : ℂ) - x k = (-1 : ℂ) * x k := by ring
    simp_rw [hsub, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      x, Finset.prod_pow_eq_pow_sum, sum_univ_two_mul_fin]
    dsimp only [n]
  have hdvd : Polynomial.X ∣ N - Polynomial.C (N.eval 0) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero_eq_eval_zero, sub_self]
  obtain ⟨R, hR⟩ := hdvd
  have hR_coeff : R.coeff n = 1 := by
    have hcoeff := congrArg (fun f : ℂ[X] ↦ f.coeff (n + 1)) hR
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_succ] at hcoeff
    have hN_deg : N.natDegree = n + 1 := by
      rw [Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
    have hN_lc : N.coeff (n + 1) = 1 := by
      rw [← hN_deg]
      exact (Lagrange.nodal_monic (s := Finset.univ) (v := x)).coeff_natDegree
    rw [hN_lc, sub_zero] at hcoeff
    exact hcoeff.symm
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hR_coeff; exact zero_ne_one hR_coeff
  have hR_deg : R.degree < (((p - 1) / 2 + 1 : ℕ) : WithBot ℕ) := by
    have hsub_deg : (Polynomial.X * R).degree ≤ (((p - 1) / 2 + 1 : ℕ) : WithBot ℕ) := by
      rw [← hR]
      refine le_trans (Polynomial.degree_sub_le _ _) (max_le ?_ ?_)
      · rw [Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin]
      · exact le_trans Polynomial.degree_C_le (WithBot.coe_le_coe.mpr (Nat.zero_le _))
    have hsub_nat := Polynomial.natDegree_le_of_degree_le hsub_deg
    rw [Polynomial.natDegree_X_mul hR_ne] at hsub_nat
    rw [Polynomial.degree_eq_natDegree hR_ne]
    exact Nat.cast_lt.mpr (by omega)
  have hR_eval (k : Fin ((p - 1) / 2 + 1)) :
      R.eval (x k) = (-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) * (x k)⁻¹ := by
    have hev := congrArg (Polynomial.eval (x k)) hR
    rw [Polynomial.eval_sub, Lagrange.eval_nodal_at_node (Finset.mem_univ k), Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, zero_sub] at hev
    have hxk_ne : x k ≠ 0 := pow_ne_zero _ (vsemirnovZeta_ne_zero p)
    have hneg : -N.eval 0 = (-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) := by
      rw [hN_eval0, pow_succ]; ring
    apply mul_left_cancel₀ hxk_ne
    calc
      x k * R.eval (x k) = -N.eval 0 := hev.symm
      _ = (-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) := hneg
      _ = x k * ((-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) * (x k)⁻¹) := by
          rw [mul_left_comm, mul_inv_cancel₀ hxk_ne, mul_one]
  have hsum := sum_vsemirnovDiag_mul_eval hp2 hR_deg
  rw [hR_coeff] at hsum
  have hfactor :
      (1 : ℂ) = (-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) *
        ∑ k : Fin ((p - 1) / 2 + 1),
          vsemirnovDiag p k * vsemirnovZeta p ^ (-(2 * (k.val : ℤ))) := by
    conv_lhs => rw [← hsum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hR_eval k]
    have hinv : (x k)⁻¹ = vsemirnovZeta p ^ (-(2 * (k.val : ℤ))) := by
      dsimp only [x]
      rw [← zpow_natCast (vsemirnovZeta p), ← zpow_neg]
      push_cast; rfl
    rw [hinv]; ring
  have hinv_eq :
      (∑ k : Fin ((p - 1) / 2 + 1),
          vsemirnovDiag p k * vsemirnovZeta p ^ (-(2 * (k.val : ℤ)))) =
        ((-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)))⁻¹ :=
    eq_inv_of_mul_eq_one_right hfactor.symm
  rw [hinv_eq, mul_inv, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]

/-- Row `0` of `(vsemirnovV p).adjugate` for any odd prime `p`. -/
theorem vsemirnovV_adjugate_row_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (k : Fin ((p - 1) / 2 + 1)) :
    (vsemirnovV p).adjugate 0 k =
      (-1 : ℂ) ^ ((p - 1) / 2) * vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) *
        (vsemirnovV p).det * vsemirnovDiag p k * vsemirnovZeta p ^ (-(2 * (k.val : ℤ))) := by
  let n := (p - 1) / 2
  let w : Fin ((p - 1) / 2 + 1) → ℂ := fun j ↦
    (-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) * (vsemirnovV p).det *
      vsemirnovDiag p j * vsemirnovZeta p ^ (-(2 * (j.val : ℤ)))
  have hwV : w ᵥ* vsemirnovV p = (vsemirnovV p).det • Pi.single 0 (1 : ℂ) := by
    ext i
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero]
    split_ifs with hi
    · subst hi
      have hfactor :
          (∑ j : Fin ((p - 1) / 2 + 1), w j * vsemirnovV p j 0) =
            (-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) * (vsemirnovV p).det *
              ∑ j : Fin ((p - 1) / 2 + 1),
                vsemirnovDiag p j * vsemirnovZeta p ^ (-(2 * (j.val : ℤ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [w, vsemirnovV_apply, Fin.val_zero, mul_zero, pow_zero, mul_one]; ring
      have hsum_n :
          (∑ j : Fin ((p - 1) / 2 + 1),
              vsemirnovDiag p j * vsemirnovZeta p ^ (-(2 * (j.val : ℤ)))) =
            (-1 : ℂ) ^ n * (vsemirnovZeta p ^ (n * (n + 1)))⁻¹ :=
        sum_vsemirnovDiag_mul_zpow_neg_two hp2
      rw [hfactor, hsum_n]
      have hpow_neg : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hz_ne : vsemirnovZeta p ^ (n * (n + 1)) ≠ 0 :=
        pow_ne_zero _ (vsemirnovZeta_ne_zero p)
      calc
        (-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) * (vsemirnovV p).det *
            ((-1 : ℂ) ^ n * (vsemirnovZeta p ^ (n * (n + 1)))⁻¹)
            = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
                (vsemirnovZeta p ^ (n * (n + 1)) * (vsemirnovZeta p ^ (n * (n + 1)))⁻¹) *
                (vsemirnovV p).det := by ring
        _ = (vsemirnovV p).det := by rw [hpow_neg, mul_inv_cancel₀ hz_ne, one_mul, one_mul]
    · have hi_pos : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
      let Q : ℂ[X] := Polynomial.X ^ (i.val - 1)
      have hQ_deg : Q.degree < (((p - 1) / 2 + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
      have hQ_coeff : Q.coeff ((p - 1) / 2) = 0 := by
        have hlt : i.val - 1 < (p - 1) / 2 := by have := i.isLt; omega
        rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ (hlt.ne h.symm).elim)]
      have hsum_zero := sum_vsemirnovDiag_mul_eval hp2 hQ_deg
      rw [hQ_coeff] at hsum_zero
      have hterm (j : Fin ((p - 1) / 2 + 1)) :
          vsemirnovZeta p ^ (-(2 * (j.val : ℤ))) * vsemirnovV p j i =
            Q.eval (vsemirnovZeta p ^ (2 * j.val)) := by
        rw [vsemirnovV_apply, Polynomial.eval_X_pow, ← pow_mul, ← zpow_natCast,
          ← zpow_natCast (vsemirnovZeta p), ← zpow_add₀ (vsemirnovZeta_ne_zero p)]
        congr 1
        have hsub_cast : ((2 * j.val * (i.val - 1) : ℕ) : ℤ) =
            2 * (j.val : ℤ) * ((i.val : ℤ) - 1) := by push_cast [hi_pos]; ring
        rw [hsub_cast]; push_cast; ring
      have hfactor :
          (∑ j : Fin ((p - 1) / 2 + 1), w j * vsemirnovV p j i) =
            (-1 : ℂ) ^ n * vsemirnovZeta p ^ (n * (n + 1)) * (vsemirnovV p).det *
              ∑ j : Fin ((p - 1) / 2 + 1),
                vsemirnovDiag p j * Q.eval (vsemirnovZeta p ^ (2 * j.val)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [w]
        rw [mul_assoc _ (vsemirnovZeta p ^ (-(2 * (j.val : ℤ)))), hterm j]; ring
      rw [hfactor, hsum_zero, mul_zero]
  have hmul := congrArg (Matrix.vecMul · (vsemirnovV p).adjugate) hwV
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
    Matrix.smul_vecMul, Matrix.single_vecMul, one_smul] at hmul
  have hcoord := congrFun hmul k
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.row_apply] at hcoord
  dsimp only [w, n] at hcoord
  exact (mul_left_cancel₀ (vsemirnovV_det_ne_zero hp2) hcoord).symm

/-- Column `0` of `(vsemirnovV p).adjugate` for any odd prime `p`. -/
theorem vsemirnovV_adjugate_col_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (k : Fin ((p - 1) / 2 + 1)) :
    (vsemirnovV p).adjugate k 0 =
      (-1 : ℂ) ^ ((p - 1) / 2) * vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) *
        (vsemirnovV p).det * vsemirnovDiag p k * vsemirnovZeta p ^ (-(2 * (k.val : ℤ))) := by
  have hadj_symm : (vsemirnovV p).adjugateᵀ = (vsemirnovV p).adjugate := by
    rw [Matrix.adjugate_transpose, (vsemirnovV_isSymm p).eq]
  rw [← Matrix.transpose_apply (vsemirnovV p).adjugate 0 k, hadj_symm]
  exact vsemirnovV_adjugate_row_zero hp2 k

/-- Entrywise formula for `(vsemirnovD p).adjugate` for any odd prime `p`. -/
theorem vsemirnovD_adjugate_apply {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (j k : Fin ((p - 1) / 2 + 1)) :
    (vsemirnovD p).adjugate j k =
      if j = k then (vsemirnovD p).det * (vsemirnovDiag p k)⁻¹ else 0 := by
  have hmul := congrArg (fun M ↦ M j k) (Matrix.mul_adjugate (vsemirnovD p))
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at hmul
  have hsum : (∑ x : Fin ((p - 1) / 2 + 1), vsemirnovD p j x * (vsemirnovD p).adjugate x k) =
      vsemirnovDiag p j * (vsemirnovD p).adjugate j k := by
    rw [Finset.sum_eq_single j]
    · simp [vsemirnovD_apply]
    · intro x _ hxj; simp [vsemirnovD_apply, hxj.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hsum] at hmul
  have hdj : vsemirnovDiag p j ≠ 0 := vsemirnovDiag_ne_zero hp2 j
  split_ifs with hjk
  · subst hjk
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hmul
    exact (eq_mul_inv_iff_mul_eq₀ hdj).mpr (by rw [mul_comm, hmul])
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim)] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hdj

/-- Left action of `(vsemirnovV p).adjugate * (vsemirnovD p).adjugate` on `Pi.single 0 1`. -/
theorem vsemirnov_single_zero_vecMul_adjV_mul_adjD {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Pi.single 0 (1 : ℂ) ᵥ* ((vsemirnovV p).adjugate * (vsemirnovD p).adjugate) =
      ((-1 : ℂ) ^ ((p - 1) / 2) * vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) *
        (vsemirnovV p).det * (vsemirnovD p).det) • vsemirnovAlpha p := by
  ext k
  rw [Matrix.single_vecMul, one_smul, Matrix.row_apply, Matrix.mul_apply, Pi.smul_apply,
    smul_eq_mul, vsemirnovAlpha_apply]
  have hsum :
      (∑ j : Fin ((p - 1) / 2 + 1),
          (vsemirnovV p).adjugate 0 j * (vsemirnovD p).adjugate j k) =
        (vsemirnovV p).adjugate 0 k * ((vsemirnovD p).det * (vsemirnovDiag p k)⁻¹) := by
    rw [Finset.sum_eq_single k]
    · rw [vsemirnovD_adjugate_apply hp2 k k, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    · intro j _ hjk
      rw [vsemirnovD_adjugate_apply hp2 j k,
        ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim), mul_zero]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [hsum, vsemirnovV_adjugate_row_zero hp2 k]
  have hdk : vsemirnovDiag p k ≠ 0 := vsemirnovDiag_ne_zero hp2 k
  calc
    (-1 : ℂ) ^ ((p - 1) / 2) * vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) *
        (vsemirnovV p).det * vsemirnovDiag p k * vsemirnovZeta p ^ (-(2 * (k.val : ℤ))) *
        ((vsemirnovD p).det * (vsemirnovDiag p k)⁻¹)
        = (-1 : ℂ) ^ ((p - 1) / 2) * vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) *
            (vsemirnovV p).det * (vsemirnovD p).det *
            (vsemirnovDiag p k * (vsemirnovDiag p k)⁻¹) *
            vsemirnovZeta p ^ (-(2 * (k.val : ℤ))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hdk, mul_one]

/-- Right action of `(vsemirnovD p).adjugate * (vsemirnovV p).adjugate` on `Pi.single 0 1`. -/
theorem vsemirnov_adjD_mul_adjV_mulVec_single_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((vsemirnovD p).adjugate * (vsemirnovV p).adjugate) *ᵥ Pi.single 0 (1 : ℂ) =
      ((-1 : ℂ) ^ ((p - 1) / 2) * vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) *
        (vsemirnovV p).det * (vsemirnovD p).det) • vsemirnovAlpha p := by
  have hsym : ((vsemirnovV p).adjugate * (vsemirnovD p).adjugate)ᵀ =
      (vsemirnovD p).adjugate * (vsemirnovV p).adjugate := by
    rw [Matrix.transpose_mul, Matrix.adjugate_transpose, Matrix.adjugate_transpose,
      (vsemirnovD_isSymm p).eq, (vsemirnovV_isSymm p).eq]
  rw [← hsym, Matrix.mulVec_transpose]
  exact vsemirnov_single_zero_vecMul_adjV_mul_adjD hp2

/-- Right action of `(vsemirnovV p).adjugate` on the all-ones vector. -/
theorem vsemirnovV_adjugate_mulVec_ones {p : ℕ} :
    (vsemirnovV p).adjugate *ᵥ (fun _ ↦ (1 : ℂ)) =
      (vsemirnovV p).det • Pi.single 0 (1 : ℂ) := by
  have hV : vsemirnovV p *ᵥ Pi.single 0 (1 : ℂ) = fun _ ↦ (1 : ℂ) := by
    ext i; simp [Matrix.mulVec_single, vsemirnovV_apply]
  rw [← hV, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

/-! ### 4. Vsemirnov's Matrix Decomposition for All Odd Primes -/

private lemma vsemirnovZeta_pow_injOn_range {p : ℕ} [Fact p.Prime] :
    Set.InjOn (fun r : ℕ ↦ vsemirnovZeta p ^ r) (Finset.range p) := by
  have hinj_le : ∀ a ∈ Finset.range p, ∀ b ∈ Finset.range p, a ≤ b →
      vsemirnovZeta p ^ a = vsemirnovZeta p ^ b → a = b := by
    intro a ha b hb hle hab
    rw [Finset.mem_range] at ha hb
    have hsub : vsemirnovZeta p ^ (b - a) = 1 := by
      have hadd : b = a + (b - a) := by omega
      rw [hadd, pow_add] at hab
      exact mul_left_cancel₀ (pow_ne_zero _ (vsemirnovZeta_ne_zero p))
        (hab.symm.trans (mul_one _).symm)
    have hdvd : p ∣ b - a := (vsemirnovZeta_pow_eq_one_iff _).mp hsub
    have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  intro a ha b hb hab
  rcases le_total a b with hle | hle
  · exact hinj_le a ha b hb hle hab
  · exact (hinj_le b hb a ha hle hab.symm).symm

private lemma nodal_range_vsemirnovZeta {p : ℕ} [Fact p.Prime] :
    Lagrange.nodal (Finset.range p) (fun r : ℕ ↦ vsemirnovZeta p ^ r) =
      (Polynomial.X ^ p - 1 : ℂ[X]) := by
  have hp : p.Prime := Fact.out
  let N : ℂ[X] := Lagrange.nodal (Finset.range p) (fun r : ℕ ↦ vsemirnovZeta p ^ r)
  have hdeg_N : N.degree = (p : WithBot ℕ) := by
    rw [Lagrange.degree_nodal, Finset.card_range]
  have hdeg_X : (Polynomial.X ^ p - 1 : ℂ[X]).degree = (p : WithBot ℕ) := by
    have hlt : (1 : ℂ[X]).degree < (Polynomial.X ^ p : ℂ[X]).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hp.pos
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
  have hlc : N.leadingCoeff = (Polynomial.X ^ p - 1 : ℂ[X]).leadingCoeff := by
    have h1 : N.Monic := Lagrange.nodal_monic
    have hlt : (1 : ℂ[X]).degree < (Polynomial.X ^ p : ℂ[X]).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hp.pos
    have h2 : (Polynomial.X ^ p - 1 : ℂ[X]).Monic := (Polynomial.monic_X_pow p).sub_of_left hlt
    rw [h1.leadingCoeff, h2.leadingCoeff]
  refine Polynomial.eq_of_degree_le_of_eval_index_eq (Finset.range p)
    vsemirnovZeta_pow_injOn_range ?_ (hdeg_N.trans hdeg_X.symm) hlc ?_
  · rw [hdeg_N, Finset.card_range]
  · intro r hr
    rw [Lagrange.eval_nodal_at_node hr, Polynomial.eval_sub, Polynomial.eval_X_pow,
      Polynomial.eval_one, ← pow_mul, mul_comm r p, pow_mul, vsemirnovZeta_pow_prime, one_pow,
      sub_self]

private lemma prod_erase_vsemirnovZeta_sub {p : ℕ} [Fact p.Prime] {a : ℕ}
    (ha : a ∈ Finset.range p) :
    ∏ r ∈ (Finset.range p).erase a, (vsemirnovZeta p ^ a - vsemirnovZeta p ^ r) =
      (p : ℂ) * vsemirnovZeta p ^ (-(a : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hev := Lagrange.eval_nodal_derivative_eval_node_eq
    (v := fun r : ℕ ↦ vsemirnovZeta p ^ r) ha
  rw [nodal_range_vsemirnovZeta, Lagrange.eval_nodal] at hev
  have hder : Polynomial.derivative (Polynomial.X ^ p - 1 : ℂ[X]) =
      Polynomial.C (p : ℂ) * Polynomial.X ^ (p - 1) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      sub_zero]
  rw [hder, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow] at hev
  rw [← hev]
  congr 1
  have hmul : vsemirnovZeta p ^ a * (vsemirnovZeta p ^ a) ^ (p - 1) = 1 := by
    calc
      vsemirnovZeta p ^ a * (vsemirnovZeta p ^ a) ^ (p - 1)
          = (vsemirnovZeta p ^ a) ^ (1 + (p - 1)) := by rw [pow_add, pow_one]
      _ = (vsemirnovZeta p ^ a) ^ p := by rw [Nat.add_sub_of_le hp.one_lt.le]
      _ = (vsemirnovZeta p ^ p) ^ a := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 1 := by rw [vsemirnovZeta_pow_prime, one_pow]
  rw [zpow_neg, zpow_natCast]
  exact eq_inv_of_mul_eq_one_right hmul

private lemma prod_Icc_inv_two_mul_sub_eq_vsemirnovDiag {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (k : Fin ((p - 1) / 2)) :
    ∏ m ∈ Finset.Icc 1 ((p - 1) / 2),
        (vsemirnovZeta p ^ (-2 * ((k.val + 1 : ℕ) : ℤ)) - vsemirnovZeta p ^ (2 * m)) =
      (-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) *
        vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) *
        vsemirnovZeta p ^ (-((k.val + 1 : ℕ) : ℤ)) * vsemirnovDiag p k.succ := by
  have hp : p.Prime := Fact.out
  have hodd := hp.odd_of_ne_two hp2
  let n := (p - 1) / 2
  let r0 := k.val + 1
  have hr0_mem : r0 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr (by dsimp only [n, r0]; omega)
  let a := p - 2 * r0
  have ha_mem : a ∈ Finset.range p := Finset.mem_range.mpr (by dsimp only [a, r0]; omega)
  have ha_Icc : a ∈ Finset.Icc 1 (p - 1) :=
    Finset.mem_Icc.mpr (by dsimp only [a, r0]; omega)
  have hζ_a : vsemirnovZeta p ^ a = vsemirnovZeta p ^ (-2 * (r0 : ℤ)) := by
    rw [← zpow_natCast]
    refine vsemirnovZeta_zpow_eq_of_modEq (Int.modEq_iff_dvd.mpr ⟨-1, ?_⟩)
    dsimp only [a, r0]; omega
  have hζ_neg_a : vsemirnovZeta p ^ (-(a : ℤ)) = vsemirnovZeta p ^ (2 * r0) := by
    rw [zpow_neg, zpow_natCast, hζ_a,
      show (-2 * (r0 : ℤ) : ℤ) = -((2 * r0 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_inv]
  have hB : (vsemirnovDiag p k.succ)⁻¹ =
      (vsemirnovZeta p ^ (2 * r0) - 1) *
        ∏ m ∈ (Finset.Icc 1 n).erase r0,
          (vsemirnovZeta p ^ (2 * r0) - vsemirnovZeta p ^ (2 * m)) := by
    rw [vsemirnovDiag_apply, Finset.prod_inv_distrib, inv_inv]
    have hsplit : Finset.univ.erase k.succ =
        insert (0 : Fin ((p - 1) / 2 + 1)) ((Finset.univ.erase k).image Fin.succ) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · exact Or.inr ⟨x.pred hx0, fun h ↦ hx (by rw [← Fin.succ_pred x hx0, h]),
            Fin.succ_pred x hx0⟩
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact (Fin.succ_ne_zero k).symm
        · exact fun h ↦ hy (Fin.succ_injective _ h)
    have hnot0 : (0 : Fin ((p - 1) / 2 + 1)) ∉ (Finset.univ.erase k).image Fin.succ := by
      simp [Fin.succ_ne_zero]
    rw [hsplit, Finset.prod_insert hnot0,
      Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
    congr 1
    have himg : (Finset.Icc 1 n).erase r0 =
        (Finset.univ.erase k).image (fun y : Fin ((p - 1) / 2) ↦ y.val + 1) := by
      ext m
      simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hmne, hm1, hmn⟩
        exact ⟨⟨m - 1, by dsimp only [n] at hmn; omega⟩,
          fun h ↦ hmne (by have := congrArg Fin.val h; dsimp only [r0] at this ⊢; omega),
          by dsimp; omega⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨fun h ↦ hy (Fin.ext (by dsimp only [r0] at h; omega)), by omega,
          by dsimp only [n]; omega⟩
    rw [himg, Finset.prod_image (fun _ _ _ _ h ↦ Fin.ext (by omega))]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    simp [r0, Fin.val_succ]
  have hB0 : vsemirnovZeta p ^ (2 * r0) - 1 =
      (-1 : ℂ) * vsemirnovZeta p ^ (2 * r0) * (vsemirnovZeta p ^ a - vsemirnovZeta p ^ 0) := by
    have hmul : vsemirnovZeta p ^ (2 * r0) * vsemirnovZeta p ^ a = 1 := by
      rw [← pow_add, show 2 * r0 + a = p by dsimp only [a, r0]; omega, vsemirnovZeta_pow_prime]
    rw [pow_zero]
    calc
      vsemirnovZeta p ^ (2 * r0) - 1
          = vsemirnovZeta p ^ (2 * r0) - vsemirnovZeta p ^ (2 * r0) * vsemirnovZeta p ^ a := by
            rw [hmul]
      _ = _ := by ring
  have hBm (m : ℕ) (hm : m ∈ (Finset.Icc 1 n).erase r0) :
      vsemirnovZeta p ^ (2 * r0) - vsemirnovZeta p ^ (2 * m) =
        (-1 : ℂ) * vsemirnovZeta p ^ (2 * r0) * vsemirnovZeta p ^ (2 * m) *
          (vsemirnovZeta p ^ a - vsemirnovZeta p ^ (p - 2 * m)) := by
    rw [Finset.mem_erase, Finset.mem_Icc] at hm
    have hpm : vsemirnovZeta p ^ (2 * m) * vsemirnovZeta p ^ (p - 2 * m) = 1 := by
      rw [← pow_add, show 2 * m + (p - 2 * m) = p by dsimp only [n] at hm; omega,
        vsemirnovZeta_pow_prime]
    have hpr : vsemirnovZeta p ^ (2 * r0) * vsemirnovZeta p ^ a = 1 := by
      rw [← pow_add, show 2 * r0 + a = p by dsimp only [a, r0]; omega, vsemirnovZeta_pow_prime]
    linear_combination -(vsemirnovZeta p ^ (2 * r0)) * hpm + (vsemirnovZeta p ^ (2 * m)) * hpr
  have hB_prod : (vsemirnovDiag p k.succ)⁻¹ =
      (-1 : ℂ) ^ n * vsemirnovZeta p ^ (-(r0 : ℤ)) *
        (∏ m ∈ (Finset.Icc 1 n).erase r0, vsemirnovZeta p ^ (2 * m)) *
        ((vsemirnovZeta p ^ a - vsemirnovZeta p ^ 0) *
          ∏ m ∈ (Finset.Icc 1 n).erase r0,
            (vsemirnovZeta p ^ a - vsemirnovZeta p ^ (p - 2 * m))) := by
    rw [hB, hB0, Finset.prod_congr rfl hBm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_erase_of_mem hr0_mem, Nat.card_Icc, Nat.add_sub_cancel]
    have hn_pos : 1 ≤ n := by have := k.isLt; dsimp only [n]; omega
    have hpows : (-1 : ℂ) * vsemirnovZeta p ^ (2 * r0) *
        ((-1 : ℂ) * vsemirnovZeta p ^ (2 * r0)) ^ (n - 1) =
        (-1 : ℂ) ^ n * vsemirnovZeta p ^ (-(r0 : ℤ)) := by
      rw [← pow_succ', Nat.sub_add_cancel hn_pos, mul_pow, ← pow_mul,
        ← zpow_natCast (vsemirnovZeta p)]
      congr 1
      apply vsemirnovZeta_zpow_eq_of_modEq
      rw [Int.modEq_iff_dvd]
      have h2n : 2 * (n : ℤ) + 1 = p := by
        have := Nat.odd_iff.mp hodd; dsimp only [n]; omega
      exact ⟨-(r0 : ℤ), by push_cast; nlinarith⟩
    rw [← hpows]; ring
  have hprod_erase :
      (∏ m ∈ Finset.Icc 1 n, (vsemirnovZeta p ^ a - vsemirnovZeta p ^ (2 * m))) *
        ((vsemirnovZeta p ^ a - vsemirnovZeta p ^ 0) *
          ∏ m ∈ (Finset.Icc 1 n).erase r0,
            (vsemirnovZeta p ^ a - vsemirnovZeta p ^ (p - 2 * m))) =
        (p : ℂ) * vsemirnovZeta p ^ (2 * r0) := by
    let g : ℕ → ℂ := fun r ↦ if r = a then 1 else vsemirnovZeta p ^ a - vsemirnovZeta p ^ r
    have hodd_val : p % 2 = 1 := Nat.odd_iff.mp hodd
    have hsplit_g := prod_Icc_split_even_neg_even hodd g
    have hg_even : ∏ s ∈ Finset.Icc 1 n, g (2 * s) =
        ∏ s ∈ Finset.Icc 1 n, (vsemirnovZeta p ^ a - vsemirnovZeta p ^ (2 * s)) :=
      Finset.prod_congr rfl fun s hs ↦ by
        rw [Finset.mem_Icc] at hs
        have hne : 2 * s ≠ a := by dsimp only [n, a]; omega
        simp [g, hne]
    have hg_odd : ∏ r ∈ Finset.Icc 1 n, g (p - 2 * r) =
        ∏ r ∈ (Finset.Icc 1 n).erase r0,
          (vsemirnovZeta p ^ a - vsemirnovZeta p ^ (p - 2 * r)) := by
      rw [← Finset.mul_prod_erase (Finset.Icc 1 n) (fun r ↦ g (p - 2 * r)) hr0_mem,
        show g (p - 2 * r0) = 1 by simp [g, a], one_mul]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_erase, Finset.mem_Icc] at hr
      have hne : p - 2 * r ≠ a := by dsimp only [n, a] at *; omega
      simp [g, hne]
    have hrange_a : (Finset.range p).erase a = insert 0 ((Finset.Icc 1 (p - 1)).erase a) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      dsimp only [a]; omega
    have hg_tot :
        ∏ r ∈ (Finset.Icc 1 (p - 1)).erase a, (vsemirnovZeta p ^ a - vsemirnovZeta p ^ r) =
          ∏ r ∈ Finset.Icc 1 (p - 1), g r := by
      rw [← Finset.mul_prod_erase (Finset.Icc 1 (p - 1)) g ha_Icc,
        show g a = 1 by simp [g], one_mul]
      exact Finset.prod_congr rfl fun r hr ↦ by rw [Finset.mem_erase] at hr; simp [g, hr.1]
    rw [← hζ_neg_a, ← prod_erase_vsemirnovZeta_sub ha_mem, hrange_a,
      Finset.prod_insert (by simp), hg_tot, hsplit_g, hg_even, hg_odd]
    ring
  have hmul_zeta :
      vsemirnovZeta p ^ (2 * r0) * ∏ m ∈ (Finset.Icc 1 n).erase r0, vsemirnovZeta p ^ (2 * m) =
        vsemirnovZeta p ^ (n * (n + 1)) := by
    rw [Finset.mul_prod_erase (Finset.Icc 1 n) (fun m ↦ vsemirnovZeta p ^ (2 * m)) hr0_mem,
      Finset.prod_pow_eq_pow_sum, sum_Icc_two_mul]
  have hcomb :
      (∏ m ∈ Finset.Icc 1 n, (vsemirnovZeta p ^ (-2 * (r0 : ℤ)) - vsemirnovZeta p ^ (2 * m))) *
        (vsemirnovDiag p k.succ)⁻¹ =
        (-1 : ℂ) ^ n * (p : ℂ) * vsemirnovZeta p ^ (n * (n + 1)) *
          vsemirnovZeta p ^ (-(r0 : ℤ)) := by
    simp_rw [← hζ_a]
    rw [hB_prod, ← hmul_zeta, show (-1 : ℂ) ^ n * (p : ℂ) *
        (vsemirnovZeta p ^ (2 * r0) *
          ∏ m ∈ (Finset.Icc 1 n).erase r0, vsemirnovZeta p ^ (2 * m)) *
        vsemirnovZeta p ^ (-(r0 : ℤ)) =
        (-1 : ℂ) ^ n * vsemirnovZeta p ^ (-(r0 : ℤ)) *
          (∏ m ∈ (Finset.Icc 1 n).erase r0, vsemirnovZeta p ^ (2 * m)) *
          ((p : ℂ) * vsemirnovZeta p ^ (2 * r0)) by ring, ← hprod_erase]
    ring
  have hd_ne : vsemirnovDiag p k.succ ≠ 0 := vsemirnovDiag_ne_zero hp2 k.succ
  calc
    ∏ m ∈ Finset.Icc 1 ((p - 1) / 2),
        (vsemirnovZeta p ^ (-2 * ((k.val + 1 : ℕ) : ℤ)) - vsemirnovZeta p ^ (2 * m))
        = (∏ m ∈ Finset.Icc 1 n,
            (vsemirnovZeta p ^ (-2 * (r0 : ℤ)) - vsemirnovZeta p ^ (2 * m))) *
            (vsemirnovDiag p k.succ)⁻¹ * vsemirnovDiag p k.succ := by
          rw [mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]
    _ = _ := by rw [hcomb]

private lemma vsemirnovZeta_neg_two_mul_ne_two_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (r : Fin ((p - 1) / 2)) (m : Fin ((p - 1) / 2 + 1)) :
    vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ)) ≠ vsemirnovZeta p ^ (2 * m.val) := by
  intro heq
  have hp : p.Prime := Fact.out
  have h1 : vsemirnovZeta p ^ (2 * (r.val + 1 + m.val)) = 1 := by
    have heq' : vsemirnovZeta p ^ (2 * ((r.val + 1 : ℕ) : ℤ)) *
        vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ)) =
        vsemirnovZeta p ^ (2 * ((r.val + 1 : ℕ) : ℤ)) * vsemirnovZeta p ^ (2 * m.val) := by
      rw [heq]
    rw [← zpow_add₀ (vsemirnovZeta_ne_zero p), show 2 * ((r.val + 1 : ℕ) : ℤ) +
        (-2 * ((r.val + 1 : ℕ) : ℤ)) = 0 by ring, zpow_zero,
      ← zpow_natCast (vsemirnovZeta p) (2 * m.val), ← zpow_add₀ (vsemirnovZeta_ne_zero p)] at heq'
    have hexp : 2 * ((r.val + 1 : ℕ) : ℤ) + ((2 * m.val : ℕ) : ℤ) =
        ((2 * (r.val + 1 + m.val) : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_natCast] at heq'
    exact heq'.symm
  have hdvd : p ∣ 2 * (r.val + 1 + m.val) := (vsemirnovZeta_pow_eq_one_iff _).mp h1
  have hdvd' : p ∣ r.val + 1 + m.val := (hp.dvd_mul.mp hdvd).resolve_left (by
    intro hp2dvd; have := Nat.le_of_dvd (by decide) hp2dvd; have := hp.two_le; omega)
  have hr := r.isLt
  have hm := m.isLt
  have h0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
  omega

private lemma eval_lagrange_basis_zero_at_neg_two_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (r : Fin ((p - 1) / 2)) :
    (Lagrange.basis Finset.univ
        (fun m : Fin ((p - 1) / 2 + 1) ↦ vsemirnovZeta p ^ (2 * m.val)) 0).eval
        (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ))) =
      (-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) *
        vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) *
        vsemirnovZeta p ^ (-((r.val + 1 : ℕ) : ℤ)) *
        vsemirnovDiag p 0 * vsemirnovDiag p r.succ := by
  set y : ℂ := vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ))
  let x : Fin ((p - 1) / 2 + 1) → ℂ := fun m ↦ vsemirnovZeta p ^ (2 * m.val)
  have hy_ne : y ≠ x 0 := vsemirnovZeta_neg_two_mul_ne_two_mul hp2 r 0
  change Polynomial.eval y (Lagrange.basis Finset.univ x 0) = _
  rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ 0) hy_ne, Lagrange.eval_nodal,
    show Lagrange.nodalWeight Finset.univ x 0 = vsemirnovDiag p 0 by
      simp [Lagrange.nodalWeight, vsemirnovDiag_apply, x]]
  have hprod : (∏ m : Fin ((p - 1) / 2 + 1), (y - x m)) * (y - x 0)⁻¹ =
      ∏ m ∈ Finset.Icc 1 ((p - 1) / 2), (y - vsemirnovZeta p ^ (2 * m)) := by
    rw [Fin.prod_univ_succ, mul_right_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hy_ne), one_mul,
      prod_Icc_eq_prod_fin]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    simp [x, Fin.val_succ]
  calc
    (∏ m : Fin ((p - 1) / 2 + 1), (y - x m)) * (vsemirnovDiag p 0 * (y - x 0)⁻¹)
        = vsemirnovDiag p 0 * ((∏ m : Fin ((p - 1) / 2 + 1), (y - x m)) * (y - x 0)⁻¹) := by ring
    _ = vsemirnovDiag p 0 *
          ∏ m ∈ Finset.Icc 1 ((p - 1) / 2), (y - vsemirnovZeta p ^ (2 * m)) := by rw [hprod]
    _ = _ := by rw [prod_Icc_inv_two_mul_sub_eq_vsemirnovDiag hp2 r]; ring

private lemma eval_lagrange_basis_succ_at_neg_two_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (r k : Fin ((p - 1) / 2)) :
    (Lagrange.basis Finset.univ
        (fun m : Fin ((p - 1) / 2 + 1) ↦ vsemirnovZeta p ^ (2 * m.val)) k.succ).eval
        (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ))) =
      (-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) *
        vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) *
        vsemirnovZeta p ^ (-((r.val + 1 : ℕ) : ℤ)) *
        (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ)) - 1) *
        vsemirnovDiag p r.succ * vsemirnovDiag p k.succ /
        (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ)) -
          vsemirnovZeta p ^ (2 * (k.val + 1))) := by
  set y : ℂ := vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ))
  let x : Fin ((p - 1) / 2 + 1) → ℂ := fun m ↦ vsemirnovZeta p ^ (2 * m.val)
  have hy_ne : y ≠ x k.succ := vsemirnovZeta_neg_two_mul_ne_two_mul hp2 r k.succ
  change Polynomial.eval y (Lagrange.basis Finset.univ x k.succ) = _
  rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ k.succ) hy_ne, Lagrange.eval_nodal,
    show Lagrange.nodalWeight Finset.univ x k.succ = vsemirnovDiag p k.succ by
      simp [Lagrange.nodalWeight, vsemirnovDiag_apply, x]]
  have hprod : ∏ m : Fin ((p - 1) / 2 + 1), (y - x m) =
      (y - 1) * ∏ m ∈ Finset.Icc 1 ((p - 1) / 2), (y - vsemirnovZeta p ^ (2 * m)) := by
    rw [Fin.prod_univ_succ, prod_Icc_eq_prod_fin]
    congr 1
  rw [hprod, prod_Icc_inv_two_mul_sub_eq_vsemirnovDiag hp2 r]
  simp only [x, Fin.val_succ]
  rw [div_eq_mul_inv]
  ring

private lemma vsemirnovZeta_neg_two_mul_eq_sum_V_mul_basis {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i : Fin ((p - 1) / 2 + 1)) (r : Fin ((p - 1) / 2)) :
    vsemirnovZeta p ^ (-2 * (i.val : ℤ) * ((r.val + 1 : ℕ) : ℤ)) =
      ∑ k : Fin ((p - 1) / 2 + 1),
        vsemirnovV p i k *
          (Lagrange.basis Finset.univ
              (fun m : Fin ((p - 1) / 2 + 1) ↦ vsemirnovZeta p ^ (2 * m.val)) k).eval
            (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ))) := by
  let x : Fin ((p - 1) / 2 + 1) → ℂ := fun m ↦ vsemirnovZeta p ^ (2 * m.val)
  let y : ℂ := vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ))
  have hinj : Set.InjOn x (Finset.univ : Finset (Fin ((p - 1) / 2 + 1))) :=
    (vsemirnovZeta_two_mul_injective hp2).injOn
  have hdeg : (Polynomial.X ^ i.val : ℂ[X]).degree <
      (#(Finset.univ : Finset (Fin ((p - 1) / 2 + 1))) : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr i.isLt
  have hint := congrArg (Polynomial.eval y)
    (Lagrange.eq_interpolate (f := (Polynomial.X ^ i.val : ℂ[X])) hinj hdeg)
  rw [Polynomial.eval_X_pow, Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hint
  have hlhs : y ^ i.val = vsemirnovZeta p ^ (-2 * (i.val : ℤ) * ((r.val + 1 : ℕ) : ℤ)) := by
    dsimp only [y]
    rw [← zpow_natCast _ i.val, ← _root_.zpow_mul]
    congr 1; ring
  rw [← hlhs, hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow, vsemirnovV_apply,
    ← pow_mul, mul_right_comm]

private lemma legendreSym_eq_of_zmod_eq {p : ℕ} [Fact p.Prime] {u v : ℤ}
    (h : (u : ZMod p) = (v : ZMod p)) : legendreSym p u = legendreSym p v := by
  rw [legendreSym.mod, legendreSym.mod p v,
    Int.ModEq.eq ((ZMod.intCast_eq_intCast_iff u v p).mp h)]

private lemma legendreSym_mul_stdAddChar_sum {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    ∑ y : ZMod p, (legendreSym p y.val : ℂ) * ZMod.stdAddChar ((a : ZMod p) * y) =
      (legendreSym p a : ℂ) * (Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ)) := by
  by_cases ha : (a : ZMod p) = 0
  · have hleg0 : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr ha
    rw [hleg0, Int.cast_zero, zero_mul]
    simp_rw [ha, zero_mul, AddChar.map_zero_eq_one, mul_one]
    have hcard (y : ZMod p) :
        legendreSym p y.val + 1 =
          ((Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = y)).card : ℤ) := by
      have hs := (legendreSym.card_sqrts p hp2 (y.val : ℤ)).symm
      have hset : {x : ZMod p | x ^ 2 = (y.val : ℤ)}.toFinset =
          Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = y) := by
        ext x; simp
      rwa [hset] at hs
    have hsum_add : (∑ y : ZMod p, (legendreSym p y.val + 1)) = (p : ℤ) := by
      simp_rw [hcard, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise
        (f := fun x : ZMod p ↦ x ^ 2) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one] at hsum_add
    have hsum0 : (∑ y : ZMod p, legendreSym p y.val) = 0 := by linarith
    rw [← Int.cast_sum, hsum0, Int.cast_zero]
  · rw [ZMod.sum_legendreSym_mul_stdAddChar_prime_eq hp2 ha, mul_assoc]

private lemma legendreSym_sub_eq_sum_half {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    (legendreSym p a : ℂ) =
      ((legendreSym p 2 : ℂ) / (Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ))) *
        ∑ r : Fin ((p - 1) / 2),
          ((legendreSym p (r.val + 1) : ℂ) *
              vsemirnovZeta p ^ (2 * a * ((r.val + 1 : ℕ) : ℤ)) +
            (legendreSym p (-1) : ℂ) * (legendreSym p (r.val + 1) : ℂ) *
              vsemirnovZeta p ^ (-2 * a * ((r.val + 1 : ℕ) : ℤ))) := by
  have hp : p.Prime := Fact.out
  have hodd := hp.odd_of_ne_two hp2
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hG_ne : Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hp_pos))
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [← Nat.cast_two, ZMod.natCast_eq_zero_iff] at h0
    exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) h0) hp.two_le)
  have h2_sq : (legendreSym p 2 : ℂ) ^ 2 = 1 := by
    have h2' : ((2 : ℤ) : ZMod p) ≠ 0 := by simpa using h2_ne
    exact_mod_cast legendreSym.sq_one p h2'
  have hsum := (legendreSym_mul_stdAddChar_sum hp2 a).symm
  have hreidx :
      (∑ y : ZMod p, (legendreSym p y.val : ℂ) * ZMod.stdAddChar ((a : ZMod p) * y)) =
        (legendreSym p 2 : ℂ) *
          ∑ z : ZMod p, (legendreSym p z.val : ℂ) *
            ZMod.stdAddChar ((a : ZMod p) * (2 * z)) := by
    rw [← Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod p) h2_ne) _ _ (fun _ ↦ rfl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Equiv.mulLeft₀_apply]
    have hleg : legendreSym p (2 * z).val = legendreSym p 2 * legendreSym p z.val := by
      rw [← legendreSym.mul]
      exact legendreSym_eq_of_zmod_eq (by simp)
    rw [hleg, Int.cast_mul]; ring
  rw [hreidx] at hsum
  have hsplit :
      (∑ z : ZMod p, (legendreSym p z.val : ℂ) * ZMod.stdAddChar ((a : ZMod p) * (2 * z))) =
        ∑ r : Fin ((p - 1) / 2),
          ((legendreSym p (r.val + 1) : ℂ) *
              vsemirnovZeta p ^ (2 * a * ((r.val + 1 : ℕ) : ℤ)) +
            (legendreSym p (-1) : ℂ) * (legendreSym p (r.val + 1) : ℂ) *
              vsemirnovZeta p ^ (-2 * a * ((r.val + 1 : ℕ) : ℤ))) := by
    let f : ZMod p → ℂ := fun z ↦
      (legendreSym p z.val : ℂ) * ZMod.stdAddChar ((a : ZMod p) * (2 * z))
    have hf_range : (∑ z : ZMod p, f z) = ∑ k ∈ Finset.range p, f (k : ZMod p) := by
      simpa [ZMod.natCast_zmod_val] using
        (ZMod.sum_val_eq_sum_range (n := p) (fun k ↦ f (k : ZMod p)))
    let n := (p - 1) / 2
    have hp_eq : p = 1 + n + n := by have := Nat.odd_iff.mp hodd; dsimp only [n]; omega
    have hrange : Finset.range p = Finset.range (1 + n + n) := congrArg Finset.range hp_eq
    rw [hf_range, hrange, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one,
      show f ((0 : ℕ) : ZMod p) = 0 by simp [f], zero_add,
      ← Finset.sum_range_reflect (fun k ↦ f ((1 + n + k : ℕ) : ZMod p)) n,
      ← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let m := r.val + 1
    have hm_lt : m < p := by have := r.isLt; dsimp only [m, n]; omega
    have hrefl : 1 + n + (n - 1 - r.val) = p - m := by
      have := r.isLt; dsimp only [m, n]; omega
    have hval1 : ((m : ZMod p).val : ℤ) = m := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt]
    have hval2 : ((p - m : ℕ) : ZMod p) = -(m : ZMod p) := by
      rw [Nat.cast_sub hm_lt.le, ZMod.natCast_self, zero_sub]
    have hleg2 : legendreSym p ((p - m : ℕ) : ZMod p).val =
        legendreSym p (-1) * legendreSym p m := by
      rw [← legendreSym.mul]
      exact legendreSym_eq_of_zmod_eq (by simp [hval2])
    have hadd1 : ZMod.stdAddChar ((a : ZMod p) * (2 * (m : ZMod p))) =
        vsemirnovZeta p ^ (2 * a * (m : ℤ)) := by
      rw [show (a : ZMod p) * (2 * (m : ZMod p)) = ((2 * a * (m : ℤ) : ℤ) : ZMod p) by
        push_cast; ring, ZMod.stdAddChar_coe, vsemirnovZeta_zpow]
    have hadd2 : ZMod.stdAddChar ((a : ZMod p) * (2 * ((p - m : ℕ) : ZMod p))) =
        vsemirnovZeta p ^ (-2 * a * (m : ℤ)) := by
      rw [hval2, show (a : ZMod p) * (2 * -(m : ZMod p)) = ((-2 * a * (m : ℤ) : ℤ) : ZMod p) by
        push_cast; ring, ZMod.stdAddChar_coe, vsemirnovZeta_zpow]
    rw [hrefl, show 1 + r.val = m by dsimp only [m]; omega]
    dsimp only [f]
    rw [hval1, hleg2, hadd1, hadd2]
    dsimp only [m]; push_cast; ring
  rw [hsplit] at hsum
  apply_fun
    (· * ((legendreSym p 2 : ℂ) / (Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ)))) at hsum
  have hcancel : (legendreSym p a : ℂ) * (Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ)) *
      ((legendreSym p 2 : ℂ) / (Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ))) =
      (legendreSym p 2 : ℂ) * (legendreSym p a : ℂ) := by
    rw [mul_div_assoc', div_eq_iff hG_ne]; ring
  rw [hcancel, mul_right_comm, mul_assoc (legendreSym p 2 : ℂ)] at hsum
  have h2_ne_c : (legendreSym p 2 : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at h2_sq; exact zero_ne_one h2_sq
  exact mul_left_cancel₀ h2_ne_c hsum

private lemma vsemirnovPrefactor_eq_neg_one_mul_lambda {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((legendreSym p 2 : ℂ) * (p : ℂ) /
        (Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ))) *
      (-1 : ℂ) ^ ((p - 1) / 2) * vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) =
      (legendreSym p (-1) : ℂ) * vsemirnovLambda p := by
  have hp : p.Prime := Fact.out
  have hodd := hp.odd_of_ne_two hp2
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hp_pos)
  have hsqrt_sq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp_pos.le, Complex.ofReal_natCast]
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp hodd; omega
  rcases hmod with hp4 | hp4
  · have hmod2 : (p - 1) / 2 % 2 = 0 := by omega
    have heven : Even ((p - 1) / 2) := ⟨(p - 1) / 4, by omega⟩
    have hneg1 : legendreSym p (-1) = 1 := by
      rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hp4]
    rw [hmod2, pow_zero, one_mul, heven.neg_one_pow, mul_one,
      vsemirnovZeta_pow_half_mul_succ_mod_four_eq_one hp4,
      vsemirnovLambda_of_mod_four_eq_one hp4, hneg1, Int.cast_one, one_mul, ← hsqrt_sq]
    field_simp [hsqrt_ne]
  · have hmod2 : (p - 1) / 2 % 2 = 1 := by omega
    have hodd_n : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
    have hneg1 : legendreSym p (-1) = -1 := by
      rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp4]
    rw [hmod2, pow_one, hodd_n.neg_one_pow,
      vsemirnovZeta_pow_half_mul_succ_mod_four_eq_three hp4,
      vsemirnovLambda_of_mod_four_eq_three hp4, hneg1, Int.cast_neg, Int.cast_one, ← hsqrt_sq]
    have hG_ne : Complex.I * (Real.sqrt p : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hsqrt_ne
    rw [mul_assoc _ (-1 : ℂ), div_mul_eq_mul_div, div_eq_iff hG_ne]
    conv_lhs => rw [← Complex.I_sq]
    ring

private lemma vsemirnovU_succ_succ_match {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (k l : Fin ((p - 1) / 2)) :
    (legendreSym p (-1) : ℂ) *
        ((legendreSym p (l.val + 1) : ℂ) * vsemirnovZeta p ^ (-((l.val + 1 : ℕ) : ℤ)) *
            (vsemirnovZeta p ^ (-2 * ((l.val + 1 : ℕ) : ℤ)) - 1) /
            (vsemirnovZeta p ^ (-2 * ((l.val + 1 : ℕ) : ℤ)) -
              vsemirnovZeta p ^ (2 * (k.val + 1))) +
          (legendreSym p (-1) : ℂ) * (legendreSym p (k.val + 1) : ℂ) *
            vsemirnovZeta p ^ (-((k.val + 1 : ℕ) : ℤ)) *
            (vsemirnovZeta p ^ (-2 * ((k.val + 1 : ℕ) : ℤ)) - 1) /
            (vsemirnovZeta p ^ (-2 * ((k.val + 1 : ℕ) : ℤ)) -
              vsemirnovZeta p ^ (2 * (l.val + 1)))) =
      vsemirnovU p k.succ l.succ := by
  set u := vsemirnovZeta p ^ (-((k.val + 1 : ℕ) : ℤ))
  set v := vsemirnovZeta p ^ (-((l.val + 1 : ℕ) : ℤ))
  set ck : ℂ := (legendreSym p (k.val + 1) : ℂ)
  set cl : ℂ := (legendreSym p (l.val + 1) : ℂ)
  set s : ℂ := (legendreSym p (-1) : ℂ)
  have hck2 : ck ^ 2 = 1 := by
    have hk_ne : (((k.val + 1 : ℕ) : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by have := k.isLt; omega)
    simpa [ck] using congrArg ((↑) : ℤ → ℂ) (legendreSym.sq_one p hk_ne)
  have hcl2 : cl ^ 2 = 1 := by
    have hl_ne : (((l.val + 1 : ℕ) : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by have := l.isLt; omega)
    simpa [cl] using congrArg ((↑) : ℤ → ℂ) (legendreSym.sq_one p hl_ne)
  have hs2 : s ^ 2 = 1 := by
    have hne : ((-1 : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_neg, Int.cast_one]; exact neg_ne_zero.mpr one_ne_zero
    simpa [s] using congrArg ((↑) : ℤ → ℂ) (legendreSym.sq_one p hne)
  have huv_eq : u * v = vsemirnovZeta p ^ (-((k.val + 1 : ℕ) : ℤ) - ((l.val + 1 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ (vsemirnovZeta_ne_zero p)]; congr 1
  have hden_plus : u * v + s * ck * cl ≠ 0 := by
    rw [huv_eq]; simpa [Fin.val_succ] using vsemirnovU_denom_ne_zero hp2 k.succ l.succ
  have hpow_l2 : vsemirnovZeta p ^ (-2 * ((l.val + 1 : ℕ) : ℤ)) = v ^ 2 := by
    rw [← zpow_natCast v 2, ← _root_.zpow_mul]; congr 1; ring
  have hpow_k2 : vsemirnovZeta p ^ (-2 * ((k.val + 1 : ℕ) : ℤ)) = u ^ 2 := by
    rw [← zpow_natCast u 2, ← _root_.zpow_mul]; congr 1; ring
  have hpow_k_pos : vsemirnovZeta p ^ (2 * (k.val + 1)) = (u ^ 2)⁻¹ := by
    rw [← hpow_k2, show (-2 * ((k.val + 1 : ℕ) : ℤ)) = -((2 * (k.val + 1) : ℕ) : ℤ) by
      push_cast; ring, zpow_neg, zpow_natCast, inv_inv]
  have hpow_l_pos : vsemirnovZeta p ^ (2 * (l.val + 1)) = (v ^ 2)⁻¹ := by
    rw [← hpow_l2, show (-2 * ((l.val + 1 : ℕ) : ℤ)) = -((2 * (l.val + 1) : ℕ) : ℤ) by
      push_cast; ring, zpow_neg, zpow_natCast, inv_inv]
  have hpow_l2k :
      vsemirnovZeta p ^ (-((l.val + 1 : ℕ) : ℤ) - 2 * ((k.val + 1 : ℕ) : ℤ)) = v * u ^ 2 := by
    rw [← zpow_natCast u 2, ← _root_.zpow_mul, ← zpow_add₀ (vsemirnovZeta_ne_zero p)]
    congr 1; ring
  have hpow_2lk :
      vsemirnovZeta p ^ (-2 * ((l.val + 1 : ℕ) : ℤ) - ((k.val + 1 : ℕ) : ℤ)) = v ^ 2 * u := by
    rw [← zpow_natCast v 2, ← _root_.zpow_mul, ← zpow_add₀ (vsemirnovZeta_ne_zero p)]
    congr 1; ring
  have hd1 : v ^ 2 - (u ^ 2)⁻¹ ≠ 0 := by
    rw [← hpow_l2, ← hpow_k_pos]
    exact sub_ne_zero.mpr (vsemirnovZeta_neg_two_mul_ne_two_mul hp2 l k.succ)
  have hd2 : u ^ 2 - (v ^ 2)⁻¹ ≠ 0 := by
    rw [← hpow_k2, ← hpow_l_pos]
    exact sub_ne_zero.mpr (vsemirnovZeta_neg_two_mul_ne_two_mul hp2 k l.succ)
  have hv2u2 : v ^ 2 * u ^ 2 - 1 ≠ 0 := by
    have hprod : (1 + vsemirnovX p k * vsemirnovX p l) *
        (1 - vsemirnovX p k * vsemirnovX p l) = 1 - v ^ 2 * u ^ 2 := by
      have hsq1 : (vsemirnovX p k * vsemirnovX p l) ^ 2 = v ^ 2 * u ^ 2 := by
        rw [mul_pow, vsemirnovX_sq hp2, vsemirnovX_sq hp2, hpow_k2, hpow_l2]; ring
      linear_combination -hsq1
    intro h0
    have h1 := mul_ne_zero (one_add_vsemirnovX_mul_ne_zero hp2 k l)
      (one_sub_vsemirnovX_mul_ne_zero hp2 k l)
    rw [hprod] at h1
    exact h1 (by linear_combination -h0)
  have hck_eq : (legendreSym p ((k.val + 1 : ℕ) : ℤ) : ℂ) = ck := by push_cast; rfl
  have hcl_eq : (legendreSym p ((l.val + 1 : ℕ) : ℤ) : ℂ) = cl := by push_cast; rfl
  rw [vsemirnovU_apply, Fin.val_succ, Fin.val_succ, hpow_l2, hpow_k2, hpow_k_pos, hpow_l_pos,
    hpow_l2k, hpow_2lk, ← huv_eq, hck_eq, hcl_eq, show (legendreSym p (-1) : ℂ) = s from rfl]
  have hu_ne : u ≠ 0 := zpow_ne_zero _ (vsemirnovZeta_ne_zero p)
  have hv_ne : v ≠ 0 := zpow_ne_zero _ (vsemirnovZeta_ne_zero p)
  have ht1 : cl * v * (v ^ 2 - 1) / (v ^ 2 - (u ^ 2)⁻¹) =
      cl * (v ^ 3 * u ^ 2 - v * u ^ 2) / (v ^ 2 * u ^ 2 - 1) := by
    rw [div_eq_div_iff hd1 hv2u2]; field_simp [hu_ne]
  have ht2 : s * ck * u * (u ^ 2 - 1) / (u ^ 2 - (v ^ 2)⁻¹) =
      s * ck * (u ^ 3 * v ^ 2 - u * v ^ 2) / (v ^ 2 * u ^ 2 - 1) := by
    rw [div_eq_div_iff hd2 hv2u2]; field_simp [hv_ne]
  rw [ht1, ht2, ← add_div, mul_div_assoc', div_eq_div_iff hv2u2 hden_plus]
  calc
    s * (cl * (v ^ 3 * u ^ 2 - v * u ^ 2) + s * ck * (u ^ 3 * v ^ 2 - u * v ^ 2)) *
        (u * v + s * ck * cl)
        = (s * cl * (v ^ 3 * u ^ 2 - v * u ^ 2) +
            ck * (u ^ 3 * v ^ 2 - u * v ^ 2)) * (u * v + s * ck * cl) := by
          linear_combination ck * (u ^ 3 * v ^ 2 - u * v ^ 2) * (u * v + s * ck * cl) * hs2
    _ = ((ck * (v * u ^ 2) + s * cl * (v ^ 2 * u)) * (u * v - s * ck * cl)) *
            (u * v + s * ck * cl) := by
          congr 1
          calc
            s * cl * (v ^ 3 * u ^ 2 - v * u ^ 2) + ck * (u ^ 3 * v ^ 2 - u * v ^ 2)
                = ck * v * u ^ 2 * u * v - s * (ck ^ 2) * cl * v * u ^ 2 +
                    s * cl * v ^ 2 * u * u * v - (s ^ 2) * ck * (cl ^ 2) * u * v ^ 2 := by
                  rw [hck2, hcl2, hs2]; ring
            _ = _ := by ring
    _ = (ck * (v * u ^ 2) + s * cl * (v ^ 2 * u)) * (v ^ 2 * u ^ 2 - 1) := by
          rw [mul_assoc, show (u * v - s * ck * cl) * (u * v + s * ck * cl) =
            (u * v) ^ 2 - s ^ 2 * ck ^ 2 * cl ^ 2 by ring, hs2, hck2, hcl2]; ring

private lemma vsemirnov_coeff_match {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (k l : Fin ((p - 1) / 2 + 1)) :
    ((legendreSym p 2 : ℂ) / (Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ))) *
      ∑ r : Fin ((p - 1) / 2),
        ((legendreSym p (r.val + 1) : ℂ) *
            (Lagrange.basis Finset.univ
              (fun m : Fin ((p - 1) / 2 + 1) ↦ vsemirnovZeta p ^ (2 * m.val)) k).eval
              (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ))) *
            (if l = r.succ then (1 : ℂ) else 0) +
          (legendreSym p (-1) : ℂ) * (legendreSym p (r.val + 1) : ℂ) *
            (if k = r.succ then (1 : ℂ) else 0) *
            (Lagrange.basis Finset.univ
              (fun m : Fin ((p - 1) / 2 + 1) ↦ vsemirnovZeta p ^ (2 * m.val)) l).eval
              (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ)))) =
      vsemirnovLambda p * vsemirnovDiag p k * vsemirnovU p k l * vsemirnovDiag p l := by
  let L : Fin ((p - 1) / 2 + 1) → ℂ[X] :=
    Lagrange.basis Finset.univ (fun m : Fin ((p - 1) / 2 + 1) ↦ vsemirnovZeta p ^ (2 * m.val))
  let cG : ℂ :=
    (legendreSym p 2 : ℂ) / (Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ))
  let pref : ℂ := cG * (p : ℂ) *
    (-1 : ℂ) ^ ((p - 1) / 2) * vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1))
  have hpref : pref = (legendreSym p (-1) : ℂ) * vsemirnovLambda p := by
    dsimp only [pref, cG]; rw [div_mul_eq_mul_div]
    exact vsemirnovPrefactor_eq_neg_one_mul_lambda hp2
  have hs_sq : (legendreSym p (-1) : ℂ) ^ 2 = 1 := by
    have hne : ((-1 : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_neg, Int.cast_one]; exact neg_ne_zero.mpr one_ne_zero
    exact_mod_cast legendreSym.sq_one p hne
  let S (a b : Fin ((p - 1) / 2 + 1)) : ℂ :=
    ∑ r : Fin ((p - 1) / 2),
      ((legendreSym p (r.val + 1) : ℂ) *
          (L a).eval (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ))) *
          (if b = r.succ then (1 : ℂ) else 0) +
        (legendreSym p (-1) : ℂ) * (legendreSym p (r.val + 1) : ℂ) *
          (if a = r.succ then (1 : ℂ) else 0) *
          (L b).eval (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ))))
  change cG * S k l = _
  induction k using Fin.cases with
  | zero =>
    induction l using Fin.cases with
    | zero =>
      have hzero : S 0 0 = 0 := Finset.sum_eq_zero fun r _ ↦ by simp [(Fin.succ_ne_zero r).symm]
      rw [hzero, mul_zero, vsemirnovU_zero_zero, mul_zero, zero_mul]
    | succ l' =>
      have hsingle : S 0 l'.succ = (legendreSym p (l'.val + 1) : ℂ) *
          (L 0).eval (vsemirnovZeta p ^ (-2 * ((l'.val + 1 : ℕ) : ℤ))) := by
        dsimp only [S]
        rw [Finset.sum_eq_single l']
        · simp [(Fin.succ_ne_zero l').symm]
        · intro r _ hrl; simp [(Fin.succ_ne_zero r).symm, (Fin.succ_injective _).ne hrl.symm]
        · intro hl; exact (hl (Finset.mem_univ l')).elim
      rw [hsingle]
      dsimp only [L]
      rw [eval_lagrange_basis_zero_at_neg_two_mul hp2 l', vsemirnovU_zero_succ, vsemirnovX_apply,
        show cG * ((legendreSym p (l'.val + 1) : ℂ) *
            ((-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) *
              vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) *
              vsemirnovZeta p ^ (-((l'.val + 1 : ℕ) : ℤ)) *
              vsemirnovDiag p 0 * vsemirnovDiag p l'.succ)) =
          pref * vsemirnovDiag p 0 * ((legendreSym p (l'.val + 1) : ℂ) *
            vsemirnovZeta p ^ (-((l'.val + 1 : ℕ) : ℤ))) * vsemirnovDiag p l'.succ by
          dsimp only [pref]; ring, hpref]
      ring
  | succ k' =>
    induction l using Fin.cases with
    | zero =>
      have hsingle : S k'.succ 0 = (legendreSym p (-1) : ℂ) * (legendreSym p (k'.val + 1) : ℂ) *
          (L 0).eval (vsemirnovZeta p ^ (-2 * ((k'.val + 1 : ℕ) : ℤ))) := by
        dsimp only [S]
        rw [Finset.sum_eq_single k']
        · simp [(Fin.succ_ne_zero k').symm]
        · intro r _ hrk; simp [(Fin.succ_ne_zero r).symm, (Fin.succ_injective _).ne hrk.symm]
        · intro hk; exact (hk (Finset.mem_univ k')).elim
      rw [hsingle]
      dsimp only [L]
      rw [eval_lagrange_basis_zero_at_neg_two_mul hp2 k', vsemirnovU_succ_zero, vsemirnovX_apply,
        show cG * ((legendreSym p (-1) : ℂ) * (legendreSym p (k'.val + 1) : ℂ) *
            ((-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) *
              vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) *
              vsemirnovZeta p ^ (-((k'.val + 1 : ℕ) : ℤ)) *
              vsemirnovDiag p 0 * vsemirnovDiag p k'.succ)) =
          (legendreSym p (-1) : ℂ) * pref * vsemirnovDiag p k'.succ *
            ((legendreSym p (k'.val + 1) : ℂ) * vsemirnovZeta p ^ (-((k'.val + 1 : ℕ) : ℤ))) *
            vsemirnovDiag p 0 by dsimp only [pref]; ring, hpref]
      calc
        (legendreSym p (-1) : ℂ) * ((legendreSym p (-1) : ℂ) * vsemirnovLambda p) *
            vsemirnovDiag p k'.succ *
            ((legendreSym p (k'.val + 1) : ℂ) * vsemirnovZeta p ^ (-((k'.val + 1 : ℕ) : ℤ))) *
            vsemirnovDiag p 0
            = (legendreSym p (-1) : ℂ) ^ 2 * vsemirnovLambda p * vsemirnovDiag p k'.succ *
                ((legendreSym p (k'.val + 1) : ℂ) * vsemirnovZeta p ^ (-((k'.val + 1 : ℕ) : ℤ))) *
                vsemirnovDiag p 0 := by ring
        _ = _ := by rw [hs_sq, one_mul]
    | succ l' =>
      have hpair_sum : S k'.succ l'.succ =
          (legendreSym p (l'.val + 1) : ℂ) *
              (L k'.succ).eval (vsemirnovZeta p ^ (-2 * ((l'.val + 1 : ℕ) : ℤ))) +
            (legendreSym p (-1) : ℂ) * (legendreSym p (k'.val + 1) : ℂ) *
              (L l'.succ).eval (vsemirnovZeta p ^ (-2 * ((k'.val + 1 : ℕ) : ℤ))) := by
        dsimp only [S]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single l']
          · simp
          · intro r _ hrl; simp [(Fin.succ_injective _).ne hrl.symm]
          · intro hl; exact (hl (Finset.mem_univ l')).elim
        · rw [Finset.sum_eq_single k']
          · simp
          · intro r _ hrk; simp [(Fin.succ_injective _).ne hrk.symm]
          · intro hk; exact (hk (Finset.mem_univ k')).elim
      rw [hpair_sum]
      dsimp only [L]
      rw [eval_lagrange_basis_succ_at_neg_two_mul hp2 l' k',
        eval_lagrange_basis_succ_at_neg_two_mul hp2 k' l']
      let term : ℂ :=
        (legendreSym p (l'.val + 1) : ℂ) * vsemirnovZeta p ^ (-((l'.val + 1 : ℕ) : ℤ)) *
            (vsemirnovZeta p ^ (-2 * ((l'.val + 1 : ℕ) : ℤ)) - 1) /
            (vsemirnovZeta p ^ (-2 * ((l'.val + 1 : ℕ) : ℤ)) -
              vsemirnovZeta p ^ (2 * (k'.val + 1))) +
          (legendreSym p (-1) : ℂ) * (legendreSym p (k'.val + 1) : ℂ) *
            vsemirnovZeta p ^ (-((k'.val + 1 : ℕ) : ℤ)) *
            (vsemirnovZeta p ^ (-2 * ((k'.val + 1 : ℕ) : ℤ)) - 1) /
            (vsemirnovZeta p ^ (-2 * ((k'.val + 1 : ℕ) : ℤ)) -
              vsemirnovZeta p ^ (2 * (l'.val + 1)))
      rw [show cG * ((legendreSym p (l'.val + 1) : ℂ) *
            ((-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) *
              vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) *
              vsemirnovZeta p ^ (-((l'.val + 1 : ℕ) : ℤ)) *
              (vsemirnovZeta p ^ (-2 * ((l'.val + 1 : ℕ) : ℤ)) - 1) *
              vsemirnovDiag p l'.succ * vsemirnovDiag p k'.succ /
              (vsemirnovZeta p ^ (-2 * ((l'.val + 1 : ℕ) : ℤ)) -
                vsemirnovZeta p ^ (2 * (k'.val + 1)))) +
          (legendreSym p (-1) : ℂ) * (legendreSym p (k'.val + 1) : ℂ) *
            ((-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) *
              vsemirnovZeta p ^ (((p - 1) / 2) * ((p - 1) / 2 + 1)) *
              vsemirnovZeta p ^ (-((k'.val + 1 : ℕ) : ℤ)) *
              (vsemirnovZeta p ^ (-2 * ((k'.val + 1 : ℕ) : ℤ)) - 1) *
              vsemirnovDiag p k'.succ * vsemirnovDiag p l'.succ /
              (vsemirnovZeta p ^ (-2 * ((k'.val + 1 : ℕ) : ℤ)) -
                vsemirnovZeta p ^ (2 * (l'.val + 1))))) =
          pref * vsemirnovDiag p k'.succ * vsemirnovDiag p l'.succ * term by
          dsimp only [pref, term]; ring, hpref,
        show (legendreSym p (-1) : ℂ) * vsemirnovLambda p * vsemirnovDiag p k'.succ *
            vsemirnovDiag p l'.succ * term = vsemirnovLambda p * vsemirnovDiag p k'.succ *
            ((legendreSym p (-1) : ℂ) * term) * vsemirnovDiag p l'.succ by ring,
        vsemirnovU_succ_succ_match hp2 k' l']

/-- Vsemirnov's cyclotomic matrix decomposition `[V1, Theorem 2]` / `[V3]` for all odd primes. -/
theorem legendreDiffMatrix_eq_vsemirnov {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Matrix.of (fun i j : Fin ((p - 1) / 2 + 1) ↦ (legendreSym p ((j.val : ℤ) - i.val) : ℂ)) =
      vsemirnovLambda p •
        (vsemirnovV p * vsemirnovD p * vsemirnovU p * vsemirnovD p * vsemirnovV p) := by
  let x : Fin ((p - 1) / 2 + 1) → ℂ := fun m ↦ vsemirnovZeta p ^ (2 * m.val)
  let L : Fin ((p - 1) / 2 + 1) → ℂ[X] := Lagrange.basis Finset.univ x
  let inner (k l : Fin ((p - 1) / 2 + 1)) (r : Fin ((p - 1) / 2)) : ℂ :=
    (legendreSym p (r.val + 1) : ℂ) *
        (L k).eval (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ))) *
        (if l = r.succ then (1 : ℂ) else 0) +
      (legendreSym p (-1) : ℂ) * (legendreSym p (r.val + 1) : ℂ) *
        (if k = r.succ then (1 : ℂ) else 0) *
        (L l).eval (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ)))
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hstep1 := legendreSym_sub_eq_sum_half hp2 ((j.val : ℤ) - i.val)
  have hterm (r : Fin ((p - 1) / 2)) :
      (legendreSym p (r.val + 1) : ℂ) *
          vsemirnovZeta p ^ (2 * ((j.val : ℤ) - i.val) * ((r.val + 1 : ℕ) : ℤ)) +
        (legendreSym p (-1) : ℂ) * (legendreSym p (r.val + 1) : ℂ) *
          vsemirnovZeta p ^ (-2 * ((j.val : ℤ) - i.val) * ((r.val + 1 : ℕ) : ℤ)) =
        ∑ k : Fin ((p - 1) / 2 + 1), ∑ l : Fin ((p - 1) / 2 + 1),
          vsemirnovV p i k * vsemirnovV p l j * inner k l r := by
    have h1 : vsemirnovZeta p ^ (2 * ((j.val : ℤ) - i.val) * ((r.val + 1 : ℕ) : ℤ)) =
        vsemirnovZeta p ^ (-2 * (i.val : ℤ) * ((r.val + 1 : ℕ) : ℤ)) *
          vsemirnovV p r.succ j := by
      rw [vsemirnovV_apply, Fin.val_succ, ← zpow_natCast, ← zpow_add₀ (vsemirnovZeta_ne_zero p)]
      congr 1; push_cast; ring
    have h2 : vsemirnovZeta p ^ (-2 * ((j.val : ℤ) - i.val) * ((r.val + 1 : ℕ) : ℤ)) =
        vsemirnovV p i r.succ *
          vsemirnovZeta p ^ (-2 * (j.val : ℤ) * ((r.val + 1 : ℕ) : ℤ)) := by
      rw [vsemirnovV_apply, Fin.val_succ, ← zpow_natCast, ← zpow_add₀ (vsemirnovZeta_ne_zero p)]
      congr 1; push_cast; ring
    have hexp_i := vsemirnovZeta_neg_two_mul_eq_sum_V_mul_basis hp2 i r
    have hexp_j : vsemirnovZeta p ^ (-2 * (j.val : ℤ) * ((r.val + 1 : ℕ) : ℤ)) =
        ∑ l : Fin ((p - 1) / 2 + 1),
          (L l).eval (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ))) * vsemirnovV p l j := by
      rw [vsemirnovZeta_neg_two_mul_eq_sum_V_mul_basis hp2 j r]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_comm, vsemirnovV_apply, vsemirnovV_apply, mul_right_comm]
    rw [h1, h2, hexp_i, hexp_j]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hsplit1 :
        (∑ k : Fin ((p - 1) / 2 + 1),
            (legendreSym p (r.val + 1) : ℂ) *
              (vsemirnovV p i k * (L k).eval (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ))) *
                vsemirnovV p r.succ j)) =
          ∑ k : Fin ((p - 1) / 2 + 1), ∑ l : Fin ((p - 1) / 2 + 1),
            vsemirnovV p i k * vsemirnovV p l j *
              ((legendreSym p (r.val + 1) : ℂ) *
                (L k).eval (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ))) *
                (if l = r.succ then (1 : ℂ) else 0)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single r.succ]
      · simp only [↓reduceIte, mul_one]; ring
      · intro l _ hlr; simp [hlr]
      · intro hr; exact (hr (Finset.mem_univ r.succ)).elim
    have hsplit2 :
        (∑ l : Fin ((p - 1) / 2 + 1),
            (legendreSym p (-1) : ℂ) * (legendreSym p (r.val + 1) : ℂ) *
              (vsemirnovV p i r.succ *
                ((L l).eval (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ))) *
                  vsemirnovV p l j))) =
          ∑ k : Fin ((p - 1) / 2 + 1), ∑ l : Fin ((p - 1) / 2 + 1),
            vsemirnovV p i k * vsemirnovV p l j *
              ((legendreSym p (-1) : ℂ) * (legendreSym p (r.val + 1) : ℂ) *
                (if k = r.succ then (1 : ℂ) else 0) *
                (L l).eval (vsemirnovZeta p ^ (-2 * ((r.val + 1 : ℕ) : ℤ)))) := by
      symm
      rw [Finset.sum_eq_single r.succ]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_; simp only [↓reduceIte, mul_one]; ring
      · intro k _ hkr; refine Finset.sum_eq_zero fun l _ ↦ ?_; simp [hkr]
      · intro hr; exact (hr (Finset.mem_univ r.succ)).elim
    rw [hsplit1, hsplit2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [inner]; ring
  have hrhs :
      vsemirnovLambda p *
          (vsemirnovV p * vsemirnovD p * vsemirnovU p * vsemirnovD p * vsemirnovV p) i j =
        ∑ k : Fin ((p - 1) / 2 + 1), ∑ l : Fin ((p - 1) / 2 + 1),
          vsemirnovV p i k * vsemirnovV p l j *
            (vsemirnovLambda p * vsemirnovDiag p k * vsemirnovU p k l * vsemirnovDiag p l) := by
    have hVDU : ∀ a b, (vsemirnovV p * vsemirnovD p * vsemirnovU p * vsemirnovD p) a b =
        ∑ k : Fin ((p - 1) / 2 + 1), vsemirnovV p a k * vsemirnovDiag p k * vsemirnovU p k b *
          vsemirnovDiag p b := by
      intro a b
      rw [Matrix.mul_apply, Finset.sum_eq_single b (fun z _ hzb ↦ by simp [vsemirnovD_apply, hzb])
          (fun hb ↦ (hb (Finset.mem_univ b)).elim)]
      simp only [vsemirnovD_apply, ↓reduceIte, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k (fun y _ hyk ↦ by simp [hyk])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
      simp
    rw [Matrix.mul_apply, Finset.mul_sum]
    simp_rw [hVDU, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hsym : vsemirnovV p l j = vsemirnovV p j l := by
      rw [← Matrix.transpose_apply (vsemirnovV p) j l, (vsemirnovV_isSymm p).eq]
    rw [hsym]; ring
  rw [hstep1]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap :
      (∑ k : Fin ((p - 1) / 2 + 1), ∑ r : Fin ((p - 1) / 2), ∑ l : Fin ((p - 1) / 2 + 1),
          vsemirnovV p i k * vsemirnovV p l j * inner k l r) =
        ∑ k : Fin ((p - 1) / 2 + 1), ∑ l : Fin ((p - 1) / 2 + 1),
          vsemirnovV p i k * vsemirnovV p l j * ∑ r : Fin ((p - 1) / 2), inner k l r := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap, Finset.mul_sum, hrhs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [inner, L, x]
  rw [mul_left_comm _ (vsemirnovV p i k * vsemirnovV p l j), vsemirnov_coeff_match hp2 k l]

/-- Transpose form of Vsemirnov's matrix decomposition for `[(i - j)/p]`. -/
theorem legendreDiffMatrix_neg_eq_vsemirnov_transpose {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Matrix.of (fun i j : Fin ((p - 1) / 2 + 1) ↦ (legendreSym p ((i.val : ℤ) - j.val) : ℂ)) =
      (vsemirnovLambda p •
        (vsemirnovV p * vsemirnovD p * vsemirnovU p * vsemirnovD p * vsemirnovV p))ᵀ := by
  have hT := congrArg Matrix.transpose (legendreDiffMatrix_eq_vsemirnov hp2)
  rw [← hT]
  ext i j
  simp

end Papers.arxiv_2408_07034
