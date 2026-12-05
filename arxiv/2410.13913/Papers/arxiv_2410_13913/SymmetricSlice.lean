/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuqi Hu, Changyu Ren, Ziyi Wang,
   "Newton-Maclaurin type inequalities for linear combinations of elementary symmetric
   functions", arXiv:2410.13913, https://arxiv.org/abs/2410.13913, DOI:
   https://doi.org/10.1017/prm.2025.26. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13913.HomogeneousRealRoots
public import Papers.arxiv_2410_13913.Operators

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Slice Polynomials, Classical Newton-Maclaurin, and Log-Concave Chains

Generating bivariate product polynomials, mixed partial-derivative symmetric slices, directional
derivative operator polynomials, impossible-gap theorems, classical Newton-Maclaurin inequalities
`\eqref{e1.1}`–`\eqref{e1.2}`, and log-concave power/ratio chain lemmas for Shuqi Hu, Changyu Ren,
and Ziyi Wang, *Newton-Maclaurin type inequalities for linear combinations of elementary symmetric
functions* (`arXiv:2410.13913`).

## Main declarations

* **Generating product and symmetric slices**:
  `Papers.arxiv_2410_13913.homogProdPoly`, `Papers.arxiv_2410_13913.homogProdPoly_def`,
  `Papers.arxiv_2410_13913.isRealRootedHomogeneous_homogProdPoly`,
  `Papers.arxiv_2410_13913.homogProdPoly_eq_sum_esymmSum`,
  `Papers.arxiv_2410_13913.sliceHomogPoly`, `Papers.arxiv_2410_13913.sliceHomogPoly_def`,
  `Papers.arxiv_2410_13913.iterate_pderiv_homogProdPoly_eq_sliceHomogPoly`,
  `Papers.arxiv_2410_13913.isRealRootedHomogeneous_sliceHomogPoly`,
  `Papers.arxiv_2410_13913.exists_projective_roots_of_sliceHomogPoly`.
* **Classical Newton-Maclaurin inequalities (`\eqref{e1.1}`, `\eqref{e1.2}`)**:
  `Papers.arxiv_2410_13913.esymmSum_eq_zero_of_adj_eq_zero`,
  `Papers.arxiv_2410_13913.esymmSum_div_choose_mul_le_sq`,
  `Papers.arxiv_2410_13913.esymmSum_div_choose_mul_eq_sq_iff`,
  `Papers.arxiv_2410_13913.elemSymmMean_mul_le_sq`,
  `Papers.arxiv_2410_13913.elemSymmMean_mul_eq_sq_iff`,
  `Papers.arxiv_2410_13913.elemSymmMean_eq_zero_of_adj_eq_zero`,
  `Papers.arxiv_2410_13913.elemSymmMean_mul_ge_of_nonneg`,
  `Papers.arxiv_2410_13913.elemSymmMean_rpow_le_of_mem_gardingCone`,
  `Papers.arxiv_2410_13913.elemSymmMean_rpow_eq_iff_of_mem_gardingCone`.
* **Directional-derivative operator polynomials & impossible-gap lemmas**:
  `Papers.arxiv_2410_13913.dirDeriv_sum_choose_mean`,
  `Papers.arxiv_2410_13913.binomSymmMean_eq_zero_of_adj_eq_zero`,
  `Papers.arxiv_2410_13913.threeTermMean_eq_zero_of_adj_eq_zero`,
  `Papers.arxiv_2410_13913.rpow_inv_le_of_logConcave`,
  `Papers.arxiv_2410_13913.mul_ge_of_logConcave`.

## Source correspondence

Read against `main.tex` (`arXiv:2410.13913`):

* `\eqref{e1.1}` and `\eqref{e1.2}` (Section 1, `lines 122–131`):
  `Papers.arxiv_2410_13913.elemSymmMean_mul_le_sq`,
  `Papers.arxiv_2410_13913.elemSymmMean_mul_eq_sq_iff`,
  `Papers.arxiv_2410_13913.elemSymmMean_rpow_le_of_mem_gardingCone`,
  `Papers.arxiv_2410_13913.elemSymmMean_rpow_eq_iff_of_mem_gardingCone`.
* Slice reductions `\eqref{e2.2}`, `\eqref{e2.3}`, `\eqref{e2.4}` and Section 3 (`lines 436–556`,
  `954–958`): `Papers.arxiv_2410_13913.homogProdPoly`,
  `Papers.arxiv_2410_13913.sliceHomogPoly`,
  `Papers.arxiv_2410_13913.iterate_pderiv_homogProdPoly_eq_sliceHomogPoly`,
  `Papers.arxiv_2410_13913.exists_projective_roots_of_sliceHomogPoly`.
* Maclaurin induction & Hardy-Littlewood-Pólya ratio chains (`lines 280–290, 337–347, 581–596,
  960–967`): `Papers.arxiv_2410_13913.rpow_inv_le_of_logConcave`,
  `Papers.arxiv_2410_13913.mul_ge_of_logConcave`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2410_13913

/-! ### 1. Generating bivariate product polynomial and Symmetric Slice Theorem -/

/-- Homogeneous bivariate generating polynomial
`∏ r : Fin n, (X₀ - x_r X₁)` associated to a real tuple `x : Fin n → ℝ`. -/
noncomputable def homogProdPoly {n : ℕ} (x : Fin n → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∏ r : Fin n, (MvPolynomial.X 0 - MvPolynomial.C (x r) * MvPolynomial.X 1)

theorem homogProdPoly_def {n : ℕ} (x : Fin n → ℝ) :
    homogProdPoly x =
      ∏ r : Fin n, (MvPolynomial.X 0 - MvPolynomial.C (x r) * MvPolynomial.X 1) := by
  unfold homogProdPoly; rfl

/-- Every generating product `homogProdPoly x` is real-rooted homogeneous of degree `n`. -/
theorem isRealRootedHomogeneous_homogProdPoly {n : ℕ} (x : Fin n → ℝ) :
    IsRealRootedHomogeneous n (homogProdPoly x) := by
  rw [isRealRootedHomogeneous_iff_exists_linear_factors]
  refine ⟨1, fun _ ↦ 1, x, one_ne_zero, fun _ ↦ Or.inl one_ne_zero, ?_⟩
  simp [homogProdPoly_def]

private lemma prod_linear_bivariate_eq_sum {d : ℕ} (u v : Fin d → ℝ) :
    ∏ r : Fin d, (MvPolynomial.C (u r) * MvPolynomial.X (0 : Fin 2) -
        MvPolynomial.C (v r) * MvPolynomial.X 1) =
      ∑ j ∈ Finset.range (d + 1),
        MvPolynomial.C ((-1 : ℝ) ^ j *
          ∑ t ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
            (∏ r ∈ t, v r) * (∏ r ∈ Finset.univ \ t, u r)) *
          MvPolynomial.X 0 ^ (d - j) * MvPolynomial.X 1 ^ j := by
  classical
  have hrw : (∏ r : Fin d, (MvPolynomial.C (u r) * MvPolynomial.X (0 : Fin 2) -
        MvPolynomial.C (v r) * MvPolynomial.X 1)) =
      ∏ r ∈ (Finset.univ : Finset (Fin d)),
        ((-MvPolynomial.C (v r) * MvPolynomial.X 1) +
          MvPolynomial.C (u r) * MvPolynomial.X 0) :=
    Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hrw, Finset.prod_add, Finset.powerset_card_biUnion,
    Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_powersetCard_of_ne hij _ _,
    Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_one, map_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_card : t.card = j := (Finset.mem_powersetCard.mp ht).2
  have hsdiff_card : ((Finset.univ : Finset (Fin d)) \ t).card = d - j := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ, Fintype.card_fin,
      ht_card]
  have hp1 : ∏ r ∈ t, (-MvPolynomial.C (v r) * MvPolynomial.X (1 : Fin 2)) =
      (-1) ^ j * MvPolynomial.C (∏ r ∈ t, v r) * MvPolynomial.X 1 ^ j := by
    have hmul : ∀ r : Fin d, (-MvPolynomial.C (v r) * MvPolynomial.X (1 : Fin 2)) =
        (-1 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.C (v r) * MvPolynomial.X 1 := fun _ ↦ by ring
    simp_rw [hmul, Finset.prod_mul_distrib, Finset.prod_const, ht_card, ← map_prod]
  have hp2 : ∏ r ∈ (Finset.univ : Finset (Fin d)) \ t,
      (MvPolynomial.C (u r) * MvPolynomial.X (0 : Fin 2)) =
      MvPolynomial.C (∏ r ∈ Finset.univ \ t, u r) * MvPolynomial.X 0 ^ (d - j) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hsdiff_card, ← map_prod]
  rw [hp1, hp2, map_mul]; ring

/-- Expansion of `homogProdPoly x` in terms of `Finset.esymmSum`. -/
theorem homogProdPoly_eq_sum_esymmSum {n : ℕ} (x : Fin n → ℝ) :
    homogProdPoly x =
      ∑ r ∈ Finset.range (n + 1),
        MvPolynomial.C ((-1 : ℝ) ^ r * Finset.univ.esymmSum r x) *
          MvPolynomial.X 0 ^ (n - r) * MvPolynomial.X 1 ^ r := by
  have h1 : homogProdPoly x =
      ∏ r : Fin n, (MvPolynomial.C (1 : ℝ) * MvPolynomial.X (0 : Fin 2) -
        MvPolynomial.C (x r) * MvPolynomial.X 1) := by simp [homogProdPoly_def]
  rw [h1, prod_linear_bivariate_eq_sum (fun _ ↦ 1) x]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.esymmSum_def]
  congr 4
  exact Finset.sum_congr rfl fun t _ ↦ by simp

/-- Normalized symmetric slice polynomial of degree `d` starting at index `p` for `x : Fin n → ℝ`:
`∑_{j=0}^d (-1)^j C(d, j) E_{p + j}(x) X₀^{d - j} X₁^j`, where
`E_m(x) = esymmSum m x / C(n, m)`. -/
noncomputable def sliceHomogPoly (p d : ℕ) {n : ℕ} (x : Fin n → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    MvPolynomial.C ((-1 : ℝ) ^ j * (Nat.choose d j : ℝ) *
      (Finset.univ.esymmSum (p + j) x / (Nat.choose n (p + j) : ℝ))) *
      MvPolynomial.X 0 ^ (d - j) * MvPolynomial.X 1 ^ j

theorem sliceHomogPoly_def (p d : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    sliceHomogPoly p d x =
      ∑ j ∈ Finset.range (d + 1),
        MvPolynomial.C ((-1 : ℝ) ^ j * (Nat.choose d j : ℝ) *
          (Finset.univ.esymmSum (p + j) x / (Nat.choose n (p + j) : ℝ))) *
          MvPolynomial.X 0 ^ (d - j) * MvPolynomial.X 1 ^ j := by
  unfold sliceHomogPoly; rfl

private lemma iterate_pderiv_one_monomial (c : ℝ) (a b p : ℕ) :
    (MvPolynomial.pderiv 1)^[p]
      (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X 1 ^ b) =
      MvPolynomial.C (c * (b.descFactorial p : ℝ)) * MvPolynomial.X 0 ^ a *
        MvPolynomial.X 1 ^ (b - p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_C, zero_mul, zero_add, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, mul_zero, zero_mul,
      zero_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
      Nat.descFactorial_succ, Nat.sub_sub, Nat.cast_mul, ← MvPolynomial.C_eq_natCast]
    simp only [map_mul]; ring

private lemma iterate_pderiv_zero_monomial (c : ℝ) (a b q : ℕ) :
    (MvPolynomial.pderiv 0)^[q]
      (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X 1 ^ b) =
      MvPolynomial.C (c * (a.descFactorial q : ℝ)) * MvPolynomial.X 0 ^ (a - q) *
        MvPolynomial.X 1 ^ b := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_C, zero_mul, zero_add, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, mul_one, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, mul_zero, add_zero,
      Nat.descFactorial_succ, Nat.sub_sub, Nat.cast_mul, ← MvPolynomial.C_eq_natCast]
    simp only [map_mul]; ring

private lemma iterate_pderiv_sum (i : Fin 2) (k : ℕ) {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.pderiv i)^[k] (∑ j ∈ s, g j) = ∑ j ∈ s, (MvPolynomial.pderiv i)^[k] (g j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (Function.iterate_succ_apply' _ k (g j)).symm

private lemma descFactorial_slice_nat_identity {p d n j : ℕ} (hpd : p + d ≤ n) (hj : j ≤ d) :
    Nat.choose d j * n.factorial =
      Nat.choose n (p + j) * d.factorial *
        ((p + j).descFactorial p * (n - (p + j)).descFactorial (n - p - d)) := by
  have hd_fac := Nat.choose_mul_factorial_mul_factorial hj
  have hn_fac := Nat.choose_mul_factorial_mul_factorial (n := n) (k := p + j) (by omega)
  have hp_desc : j.factorial * (p + j).descFactorial p = (p + j).factorial := by
    simpa using Nat.factorial_mul_descFactorial (Nat.le_add_right p j)
  have hq_desc :
      (d - j).factorial * (n - (p + j)).descFactorial (n - p - d) = (n - (p + j)).factorial := by
    have h := Nat.factorial_mul_descFactorial (show n - p - d ≤ n - (p + j) by omega)
    rwa [show n - (p + j) - (n - p - d) = d - j by omega] at h
  rw [← hn_fac, ← hp_desc, ← hq_desc, ← hd_fac]; ring

private lemma sliceScale_ne_zero (p n d : ℕ) :
    (-1 : ℝ) ^ p * ((Nat.factorial n : ℝ) / (Nat.factorial d : ℝ)) ≠ 0 :=
  mul_ne_zero (pow_ne_zero p (by norm_num))
    (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)))

/-- Mixed partial-derivative identity relating `homogProdPoly x` to `sliceHomogPoly p d x` whenever
`p + d ≤ n`. -/
theorem iterate_pderiv_homogProdPoly_eq_sliceHomogPoly {p d n : ℕ} (hpd : p + d ≤ n)
    (x : Fin n → ℝ) :
    (MvPolynomial.pderiv 0)^[n - p - d] ((MvPolynomial.pderiv 1)^[p] (homogProdPoly x)) =
      MvPolynomial.C ((-1 : ℝ) ^ p * ((Nat.factorial n : ℝ) / (Nat.factorial d : ℝ))) *
        sliceHomogPoly p d x := by
  rw [homogProdPoly_eq_sum_esymmSum, iterate_pderiv_sum 1 p, iterate_pderiv_sum 0 (n - p - d)]
  let term : ℕ → MvPolynomial (Fin 2) ℝ := fun r ↦
    MvPolynomial.C ((-1 : ℝ) ^ r * Finset.univ.esymmSum r x *
      (r.descFactorial p : ℝ) * ((n - r).descFactorial (n - p - d) : ℝ)) *
      MvPolynomial.X (0 : Fin 2) ^ (n - r - (n - p - d)) * MvPolynomial.X 1 ^ (r - p)
  have hterm : ∀ r ∈ Finset.range (n + 1),
      (MvPolynomial.pderiv 0)^[n - p - d] ((MvPolynomial.pderiv 1)^[p]
        (MvPolynomial.C ((-1 : ℝ) ^ r * Finset.univ.esymmSum r x) *
          MvPolynomial.X (0 : Fin 2) ^ (n - r) * MvPolynomial.X 1 ^ r)) = term r := fun r _ ↦ by
    dsimp [term]
    rw [iterate_pderiv_one_monomial, iterate_pderiv_zero_monomial]
  rw [Finset.sum_congr rfl hterm]
  have hsub_sum : ∑ r ∈ Finset.range (n + 1), term r =
      ∑ j ∈ Finset.range (d + 1), term (p + j) := by
    have hsub : (Finset.range (d + 1)).image (fun j ↦ p + j) ⊆ Finset.range (n + 1) := fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_image fun _ _ _ _ h ↦ Nat.add_left_cancel h
    · intro r hr hnot
      have hr_lt : r < n + 1 := Finset.mem_range.mp hr
      by_cases hrp : r < p
      · dsimp [term]; rw [Nat.descFactorial_eq_zero_iff_lt.mpr hrp]; simp
      · have hgt : p + d < r := by
          by_contra hle
          exact hnot (Finset.mem_image.mpr ⟨r - p, Finset.mem_range.mpr (by omega), by omega⟩)
        dsimp [term]; rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show n - r < n - p - d by omega)]
        simp
  rw [hsub_sum, sliceHomogPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  dsimp [term]
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show n - (p + j) - (n - p - d) = d - j by omega, show p + j - p = j by omega]
  have hdf_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hcn_ne : (Nat.choose n (p + j) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hcomb : (Nat.choose d j : ℝ) * (n.factorial : ℝ) =
      (Nat.choose n (p + j) : ℝ) * (d.factorial : ℝ) *
        (((p + j).descFactorial p : ℝ) *
          ((n - (p + j)).descFactorial (n - p - d) : ℝ)) := by
    exact_mod_cast descFactorial_slice_nat_identity hpd hjd
  have hdesc_eq :
      (((p + j).descFactorial p : ℝ) * ((n - (p + j)).descFactorial (n - p - d) : ℝ)) =
      ((n.factorial : ℝ) / (d.factorial : ℝ)) * (Nat.choose d j : ℝ) /
        (Nat.choose n (p + j) : ℝ) := by
    rw [eq_div_iff hcn_ne, div_mul_eq_mul_div, eq_div_iff hdf_ne]; linarith [hcomb]
  have hcoeff :
      (-1 : ℝ) ^ (p + j) * Finset.univ.esymmSum (p + j) x *
        ((p + j).descFactorial p : ℝ) * ((n - (p + j)).descFactorial (n - p - d) : ℝ) =
      ((-1 : ℝ) ^ p * ((Nat.factorial n : ℝ) / (Nat.factorial d : ℝ))) *
        ((-1 : ℝ) ^ j * (Nat.choose d j : ℝ) *
          (Finset.univ.esymmSum (p + j) x / (Nat.choose n (p + j) : ℝ))) := by
    rw [pow_add, mul_assoc ((-1 : ℝ) ^ p * (-1 : ℝ) ^ j * Finset.univ.esymmSum (p + j) x),
      hdesc_eq]; ring
  rw [hcoeff, map_mul]; ring

/-- Nonzero symmetric slice polynomials `sliceHomogPoly p d x` (for `p + d ≤ n`) are real-rooted
homogeneous of degree `d`. -/
theorem isRealRootedHomogeneous_sliceHomogPoly {p d n : ℕ} (hpd : p + d ≤ n)
    {x : Fin n → ℝ} (hne : sliceHomogPoly p d x ≠ 0) :
    IsRealRootedHomogeneous d (sliceHomogPoly p d x) := by
  set c₀ : ℝ := (-1 : ℝ) ^ p * ((Nat.factorial n : ℝ) / (Nat.factorial d : ℝ))
  have hc₀ : c₀ ≠ 0 := sliceScale_ne_zero p n d
  have hC_ne : (MvPolynomial.C c₀ : MvPolynomial (Fin 2) ℝ) ≠ 0 :=
    fun hC ↦ hc₀ (Polynomial.C_eq_zero.mp (by simpa using congrArg dehomogX hC))
  have hG_eq := iterate_pderiv_homogProdPoly_eq_sliceHomogPoly hpd x
  have hG_rr := (isRealRootedHomogeneous_homogProdPoly x).iterate_pderiv (n - p - d) p
    (hG_eq ▸ mul_ne_zero hC_ne hne)
  rw [show n - (n - p - d) - p = d by omega, hG_eq, isRealRootedHomogeneous_def] at hG_rr
  have hinv : sliceHomogPoly p d x =
      MvPolynomial.C c₀⁻¹ * (MvPolynomial.C c₀ * sliceHomogPoly p d x) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₀, map_one, one_mul]
  rw [isRealRootedHomogeneous_def]
  exact ⟨hinv ▸ hG_rr.1.C_mul c₀⁻¹, hne,
    by rw [hinv, dehomogX_mul, dehomogX_C]; exact Polynomial.Splits.C_mul hG_rr.2.2 c₀⁻¹⟩

private lemma coeff_dehomogX_sum_sub {d : ℕ} (a : ℕ → ℝ) {j : ℕ} (hj : j ≤ d) :
    (dehomogX (∑ k ∈ Finset.range (d + 1),
      MvPolynomial.C (a k) * MvPolynomial.X (0 : Fin 2) ^ (d - k) *
        MvPolynomial.X 1 ^ k)).coeff (d - j) = a j := by
  rw [dehomogX_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro k hk hkj
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub_ne : d - j ≠ d - k := by omega
    simp [hsub_ne]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot

private lemma coeff_dehomogX_sliceHomogPoly {p d n j : ℕ} (hj : j ≤ d) (x : Fin n → ℝ) :
    (dehomogX (sliceHomogPoly p d x)).coeff (d - j) =
      (-1 : ℝ) ^ j * (Nat.choose d j : ℝ) *
        (Finset.univ.esymmSum (p + j) x / (Nat.choose n (p + j) : ℝ)) := by
  rw [sliceHomogPoly_def]
  exact coeff_dehomogX_sum_sub _ hj

private lemma esymmSum_eq_zero_of_choose_mul_div_eq_zero {p d n j : ℕ} (hpd : p + d ≤ n)
    (hj : j ≤ d) {x : Fin n → ℝ}
    (h : (Nat.choose d j : ℝ) *
      (Finset.univ.esymmSum (p + j) x / (Nat.choose n (p + j) : ℝ)) = 0) :
    Finset.univ.esymmSum (p + j) x = 0 := by
  have hcd : (Nat.choose d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  have hcn : (Nat.choose n (p + j) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hcd)).resolve_right hcn

/-- Projective root extraction and coincident-root rigidity for `sliceHomogPoly p d x`: whenever
`p + d ≤ n` and at least one coefficient `esymmSum (p + j) x` (`j ≤ d`) is nonzero, the slice
factors into `d` projective linear roots `(u_r, v_r)` expressing each normalized slice coefficient
as an elementary bivariate sum, and if `2 ≤ d` with all projective roots equal, then either `x` is
constant, all `esymmSum (p + j) x` vanish for `1 ≤ j ≤ d`, or all vanish for `j < d`. -/
theorem exists_projective_roots_of_sliceHomogPoly {p d n : ℕ} (hpd : p + d ≤ n)
    {x : Fin n → ℝ} (hne : ∃ j ≤ d, Finset.univ.esymmSum (p + j) x ≠ 0) :
    ∃ (c : ℝ) (u v : Fin d → ℝ),
      c ≠ 0 ∧ (∀ r, u r ≠ 0 ∨ v r ≠ 0) ∧
      (∀ j ≤ d,
        (Nat.choose d j : ℝ) *
          (Finset.univ.esymmSum (p + j) x / (Nat.choose n (p + j) : ℝ)) =
        c * ∑ t ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
          (∏ r ∈ t, v r) * (∏ r ∈ Finset.univ \ t, u r)) ∧
      (2 ≤ d → (∀ r₁ r₂ : Fin d, v r₁ * u r₂ = v r₂ * u r₁) →
        (∀ i j : Fin n, x i = x j) ∨
        (∀ j, 1 ≤ j → j ≤ d → Finset.univ.esymmSum (p + j) x = 0) ∨
        (∀ j, j < d → Finset.univ.esymmSum (p + j) x = 0)) := by
  have hslice_ne : sliceHomogPoly p d x ≠ 0 := by
    rcases hne with ⟨j₀, hj₀, he₀⟩
    intro h0
    have hc0 := congrArg (fun P ↦ (dehomogX P).coeff (d - j₀)) h0
    rw [coeff_dehomogX_sliceHomogPoly hj₀, dehomogX_zero, Polynomial.coeff_zero] at hc0
    have h0' := mul_eq_zero.mp hc0
    rcases h0' with hsign_cd | hdiv0
    · exact (mul_ne_zero (pow_ne_zero j₀ (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.choose_pos hj₀).ne')) hsign_cd
    · exact he₀ ((div_eq_zero_iff.mp hdiv0).resolve_right
        (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'))
  obtain ⟨c, u, v, hc, huv, hfac⟩ := isRealRootedHomogeneous_iff_exists_linear_factors.mp
    (isRealRootedHomogeneous_sliceHomogPoly hpd hslice_ne)
  have hcoeff_id : ∀ j ≤ d,
      (Nat.choose d j : ℝ) *
        (Finset.univ.esymmSum (p + j) x / (Nat.choose n (p + j) : ℝ)) =
      c * ∑ t ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
        (∏ r ∈ t, v r) * (∏ r ∈ Finset.univ \ t, u r) := fun j hj ↦ by
    have heq := congrArg (fun P ↦ (dehomogX P).coeff (d - j)) hfac
    rw [coeff_dehomogX_sliceHomogPoly hj, prod_linear_bivariate_eq_sum u v,
      dehomogX_mul, dehomogX_C, Polynomial.coeff_C_mul, coeff_dehomogX_sum_sub _ hj] at heq
    exact mul_left_cancel₀ (pow_ne_zero j (by norm_num : (-1 : ℝ) ≠ 0)) (by linarith [heq])
  refine ⟨c, u, v, hc, huv, hcoeff_id, fun hd2 hcoinc ↦ ?_⟩
  set r₀ : Fin d := ⟨0, by omega⟩
  rcases eq_or_ne (u r₀) 0 with hu₀ | hu₀
  · right; right
    have hv₀ : v r₀ ≠ 0 := (huv r₀).resolve_left (by simp [hu₀])
    have hu_all : ∀ r : Fin d, u r = 0 := fun r ↦
      (mul_eq_zero.mp (by have h := hcoinc r₀ r; rwa [hu₀, mul_zero] at h)).resolve_left hv₀
    intro j hjd
    refine esymmSum_eq_zero_of_choose_mul_div_eq_zero hpd hjd.le ?_
    rw [hcoeff_id j hjd.le, Finset.sum_eq_zero fun t ht ↦ ?_, mul_zero]
    have ht_card : t.card = j := (Finset.mem_powersetCard.mp ht).2
    have hsdiff_pos : 0 < ((Finset.univ : Finset (Fin d)) \ t).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ, Fintype.card_fin,
        ht_card]; omega
    rcases Finset.card_pos.mp hsdiff_pos with ⟨r₁, hr₁⟩
    rw [Finset.prod_eq_zero hr₁ (hu_all r₁), mul_zero]
  · rcases eq_or_ne (v r₀) 0 with hv₀ | hv₀
    · right; left
      have hv_all : ∀ r : Fin d, v r = 0 := fun r ↦
        (mul_eq_zero.mp (by have h := hcoinc r r₀; rwa [hv₀, zero_mul] at h)).resolve_right hu₀
      intro j hj1 hjd
      refine esymmSum_eq_zero_of_choose_mul_div_eq_zero hpd hjd ?_
      rw [hcoeff_id j hjd, Finset.sum_eq_zero fun t ht ↦ ?_, mul_zero]
      have ht_card : t.card = j := (Finset.mem_powersetCard.mp ht).2
      rcases Finset.card_pos.mp (show 0 < t.card by omega) with ⟨r₁, hr₁⟩
      rw [Finset.prod_eq_zero hr₁ (hv_all r₁), zero_mul]
    · left
      set γ : ℝ := v r₀ / u r₀
      have hγ : γ ≠ 0 := div_ne_zero hv₀ hu₀
      have hu_ne : ∀ r : Fin d, u r ≠ 0 := fun r hr0 ↦ by
        have h := hcoinc r r₀; rw [hr0, mul_zero] at h
        exact (huv r).elim (· hr0) fun hvr ↦ hvr ((mul_eq_zero.mp h).resolve_right hu₀)
      have hv_eq : ∀ r : Fin d, v r = γ * u r := fun r ↦ by
        calc
          v r = (v r * u r₀) / u r₀ := (mul_div_cancel_right₀ (v r) hu₀).symm
          _ = (v r₀ * u r) / u r₀ := by rw [hcoinc r r₀]
          _ = γ * u r := by dsimp [γ]; ring
      have hdx_slice : dehomogX (sliceHomogPoly p d x) =
          Polynomial.C (c * ∏ r : Fin d, u r) * (Polynomial.X - Polynomial.C γ) ^ d := by
        rw [hfac, dehomogX_mul, dehomogX_C, dehomogX_prod]
        have hrw : ∀ r : Fin d,
            dehomogX (MvPolynomial.C (u r) * MvPolynomial.X 0 -
              MvPolynomial.C (v r) * MvPolynomial.X 1) =
            Polynomial.C (u r) * (Polynomial.X - Polynomial.C γ) := fun r ↦ by
          rw [dehomogX_sub, dehomogX_mul, dehomogX_mul, dehomogX_C, dehomogX_C,
            dehomogX_X_zero, dehomogX_X_one, mul_one, hv_eq r, Polynomial.C_mul, mul_sub]; ring
        simp_rw [hrw, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← map_prod, ← mul_assoc, ← Polynomial.C_mul]
      have hcu_ne : c * ∏ r : Fin d, u r ≠ 0 :=
        mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hu_ne r)
      have hrm_slice : (dehomogX (sliceHomogPoly p d x)).rootMultiplicity γ = d := by
        rw [hdx_slice, Polynomial.rootMultiplicity_C_mul hcu_ne,
          Polynomial.rootMultiplicity_X_sub_C_pow]
      have hc₀ : (-1 : ℝ) ^ p * ((Nat.factorial n : ℝ) / (Nat.factorial d : ℝ)) ≠ 0 :=
        sliceScale_ne_zero p n d
      have hG_eq := iterate_pderiv_homogProdPoly_eq_sliceHomogPoly hpd x
      have hrm_G : (dehomogX ((MvPolynomial.pderiv 0)^[n - p - d]
          ((MvPolynomial.pderiv 1)^[p] (homogProdPoly x)))).rootMultiplicity γ = d := by
        rw [hG_eq, dehomogX_mul, dehomogX_C, Polynomial.rootMultiplicity_C_mul hc₀, hrm_slice]
      have hG_ne : (MvPolynomial.pderiv 0)^[n - p - d]
          ((MvPolynomial.pderiv 1)^[p] (homogProdPoly x)) ≠ 0 := fun h0 ↦ by
        rw [h0, dehomogX_zero, Polynomial.rootMultiplicity_zero] at hrm_G; omega
      have hrm_prod :=
        (isRealRootedHomogeneous_homogProdPoly x).rootMultiplicity_add_of_iterate_pderiv
          (i := n - p - d) (j := p) (by omega) hG_ne (Or.inr hγ) (by omega)
      have hrm_n : (dehomogX (homogProdPoly x)).rootMultiplicity γ = n := by omega
      have hdx_prod : dehomogX (homogProdPoly x) =
          ∏ k : Fin n, (Polynomial.X - Polynomial.C (x k)) := by
        simp [homogProdPoly_def, dehomogX_prod]
      rw [hdx_prod, rootMultiplicity_prod_finset Finset.univ _
        (fun k _ ↦ Polynomial.X_sub_C_ne_zero (x k))] at hrm_n
      have hall_γ : ∀ k : Fin n, x k = γ := by
        classical
        intro k
        by_contra hk_ne
        have hlt : ∑ m : Fin n, (Polynomial.X - Polynomial.C (x m)).rootMultiplicity γ <
            ∑ _m : Fin n, 1 := by
          refine Finset.sum_lt_sum (fun m _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
          · rw [Polynomial.rootMultiplicity_X_sub_C]; split_ifs <;> omega
          · rw [Polynomial.rootMultiplicity_X_sub_C]
            have hgk : γ ≠ x k := Ne.symm hk_ne
            simp [hgk]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          at hlt
        omega
      intro i j
      rw [hall_γ i, hall_γ j]

/-! ### 2. Classical Newton-Maclaurin inequalities (`\eqref{e1.1}`, `\eqref{e1.2}`) -/

/-- Classical impossible-gap lemma for elementary symmetric polynomials of a real vector: if
`1 ≤ q`, `esymmSum q x = 0`, and `esymmSum (q + 1) x = 0`, then `esymmSum r x = 0` for every
`q ≤ r`. -/
theorem esymmSum_eq_zero_of_adj_eq_zero {n q : ℕ} (hq : 1 ≤ q) {x : Fin n → ℝ}
    (hq0 : Finset.univ.esymmSum q x = 0) (hq1 : Finset.univ.esymmSum (q + 1) x = 0) :
    ∀ r, q ≤ r → Finset.univ.esymmSum r x = 0 := by
  intro r hqr
  by_cases hrn : n < r
  · exact Finset.esymmSum_of_gt Finset.univ (by simpa using hrn) x
  · have ha := coeff_eq_zero_of_adj_eq_zero_of_isRealRootedHomogeneous
      (a := fun k ↦ (-1 : ℝ) ^ k * Finset.univ.esymmSum k x)
      (homogProdPoly_eq_sum_esymmSum x)
      (isRealRootedHomogeneous_homogProdPoly x)
      ⟨0, hq, by simp⟩
      (by simp [hq0]) (by simp [hq1]) r hqr (Nat.le_of_not_lt hrn)
    exact (mul_eq_zero.mp ha).resolve_left (pow_ne_zero r (by norm_num))

private lemma fin2_powersetCard_zero_sum (u v : Fin 2 → ℝ) :
    ∑ t ∈ (Finset.univ : Finset (Fin 2)).powersetCard 0,
      (∏ r ∈ t, v r) * (∏ r ∈ Finset.univ \ t, u r) = u 0 * u 1 := by
  simp [Fin.prod_univ_two]

private lemma fin2_powersetCard_two_sum (u v : Fin 2 → ℝ) :
    ∑ t ∈ (Finset.univ : Finset (Fin 2)).powersetCard 2,
      (∏ r ∈ t, v r) * (∏ r ∈ Finset.univ \ t, u r) = v 0 * v 1 := by
  have hp : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} :=
    Finset.powersetCard_self Finset.univ
  rw [hp, Finset.sum_singleton, Finset.sdiff_self, Finset.prod_empty, mul_one, Fin.prod_univ_two]

private lemma fin2_powersetCard_one_sum (u v : Fin 2 → ℝ) :
    ∑ t ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
      (∏ r ∈ t, v r) * (∏ r ∈ Finset.univ \ t, u r) = v 0 * u 1 + v 1 * u 0 := by
  rw [Finset.powersetCard_one, Finset.sum_map, Fin.sum_univ_two]
  have hs0 : (Finset.univ : Finset (Fin 2)) \ ({0} : Finset (Fin 2)) = {1} := by decide
  have hs1 : (Finset.univ : Finset (Fin 2)) \ ({1} : Finset (Fin 2)) = {0} := by decide
  change (∏ r ∈ ({0} : Finset (Fin 2)), v r) * (∏ r ∈ Finset.univ \ {0}, u r) +
      (∏ r ∈ ({1} : Finset (Fin 2)), v r) * (∏ r ∈ Finset.univ \ {1}, u r) =
    v 0 * u 1 + v 1 * u 0
  rw [hs0, hs1, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_singleton]

private lemma newton_quadratic_slice_discriminant {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    {x : Fin n → ℝ} (hne : ∃ j ≤ 2, Finset.univ.esymmSum (k - 1 + j) x ≠ 0) :
    ∃ (c : ℝ) (u v : Fin 2 → ℝ),
      c ≠ 0 ∧
      4 * ((Finset.univ.esymmSum k x / (Nat.choose n k : ℝ)) ^ 2 -
        (Finset.univ.esymmSum (k - 1) x / (Nat.choose n (k - 1) : ℝ)) *
          (Finset.univ.esymmSum (k + 1) x / (Nat.choose n (k + 1) : ℝ))) =
        c ^ 2 * (v 0 * u 1 - v 1 * u 0) ^ 2 ∧
      ((∀ r₁ r₂ : Fin 2, v r₁ * u r₂ = v r₂ * u r₁) →
        (∀ i j : Fin n, x i = x j) ∨
        (∀ j, 1 ≤ j → j ≤ 2 → Finset.univ.esymmSum (k - 1 + j) x = 0) ∨
        (∀ j, j < 2 → Finset.univ.esymmSum (k - 1 + j) x = 0)) := by
  obtain ⟨c, u, v, hc, _, hcoeff, hrig⟩ :=
    exists_projective_roots_of_sliceHomogPoly (p := k - 1) (d := 2) (by omega) hne
  have h0 := hcoeff 0 (by omega)
  have h1 := hcoeff 1 (by omega)
  have h2 := hcoeff 2 (by omega)
  rw [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    fin2_powersetCard_zero_sum] at h0
  rw [show k - 1 + 1 = k by omega, show Nat.choose 2 1 = 2 by decide, Nat.cast_ofNat,
    fin2_powersetCard_one_sum] at h1
  rw [show k - 1 + 2 = k + 1 by omega, Nat.choose_self, Nat.cast_one, one_mul,
    fin2_powersetCard_two_sum] at h2
  refine ⟨c, u, v, hc, ?_, hrig le_rfl⟩
  have hsq1 : (2 * (Finset.univ.esymmSum k x / (Nat.choose n k : ℝ))) ^ 2 =
      (c * (v 0 * u 1 + v 1 * u 0)) ^ 2 := congrArg (· ^ 2) h1
  rw [h0, h2]; linarith [hsq1]

/-- Classical Newton's inequality for normalized elementary symmetric means
`E_m(x) = esymmSum m x / C(n, m)`: for `1 ≤ k` and `k + 1 ≤ n`,
`E_{k - 1}(x) E_{k + 1}(x) ≤ E_k(x)^2`. -/
theorem esymmSum_div_choose_mul_le_sq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    (x : Fin n → ℝ) :
    (Finset.univ.esymmSum (k - 1) x / (Nat.choose n (k - 1) : ℝ)) *
      (Finset.univ.esymmSum (k + 1) x / (Nat.choose n (k + 1) : ℝ)) ≤
      (Finset.univ.esymmSum k x / (Nat.choose n k : ℝ)) ^ 2 := by
  by_cases hne : ∃ j ≤ 2, Finset.univ.esymmSum (k - 1 + j) x ≠ 0
  · obtain ⟨c, u, v, _, hdisc, _⟩ := newton_quadratic_slice_discriminant hk1 hkn hne
    have hnonneg : 0 ≤ c ^ 2 * (v 0 * u 1 - v 1 * u 0) ^ 2 := by positivity
    linarith
  · push Not at hne
    have he0 : Finset.univ.esymmSum (k - 1) x = 0 := by simpa using hne 0 (by omega)
    have he1 : Finset.univ.esymmSum k x = 0 := by
      simpa [show k - 1 + 1 = k by omega] using hne 1 (by omega)
    rw [he0, he1]; simp

/-- Exact equality characterization for classical Newton's inequality on normalized elementary
symmetric means (`1 ≤ k`, `k + 1 ≤ n`): `E_{k - 1}(x) E_{k + 1}(x) = E_k(x)^2` holds if and only
if all coordinates of `x` are equal or both sides vanish simultaneously. -/
theorem esymmSum_div_choose_mul_eq_sq_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    (x : Fin n → ℝ) :
    (Finset.univ.esymmSum (k - 1) x / (Nat.choose n (k - 1) : ℝ)) *
      (Finset.univ.esymmSum (k + 1) x / (Nat.choose n (k + 1) : ℝ)) =
      (Finset.univ.esymmSum k x / (Nat.choose n k : ℝ)) ^ 2 ↔
      (∀ i j : Fin n, x i = x j) ∨
        (Finset.univ.esymmSum k x = 0 ∧
          Finset.univ.esymmSum (k - 1) x * Finset.univ.esymmSum (k + 1) x = 0) := by
  constructor
  · intro heq
    by_cases hne : ∃ j ≤ 2, Finset.univ.esymmSum (k - 1 + j) x ≠ 0
    · obtain ⟨c, u, v, hc, hdisc, hrig⟩ := newton_quadratic_slice_discriminant hk1 hkn hne
      have hdisc0 : c ^ 2 * (v 0 * u 1 - v 1 * u 0) ^ 2 = 0 := by linarith
      have hdet0 : v 0 * u 1 = v 1 * u 0 := by
        have hsq0 := (mul_eq_zero.mp hdisc0).resolve_left (pow_ne_zero 2 hc)
        linarith [sq_eq_zero_iff.mp hsq0]
      have hcoinc : ∀ r₁ r₂ : Fin 2, v r₁ * u r₂ = v r₂ * u r₁ := fun r₁ r₂ ↦ by
        fin_cases r₁ <;> fin_cases r₂ <;> [rfl; exact hdet0; exact hdet0.symm; rfl]
      rcases hrig hcoinc with hconst | hhi | hlo
      · exact Or.inl hconst
      · have hek : Finset.univ.esymmSum k x = 0 := by
          simpa [show k - 1 + 1 = k by omega] using hhi 1 le_rfl (by omega)
        have hek1 : Finset.univ.esymmSum (k + 1) x = 0 := by
          simpa [show k - 1 + 2 = k + 1 by omega] using hhi 2 (by omega) le_rfl
        exact Or.inr ⟨hek, by rw [hek1, mul_zero]⟩
      · have hekm1 : Finset.univ.esymmSum (k - 1) x = 0 := by simpa using hlo 0 (by omega)
        have hek : Finset.univ.esymmSum k x = 0 := by
          simpa [show k - 1 + 1 = k by omega] using hlo 1 (by omega)
        exact Or.inr ⟨hek, by rw [hekm1, zero_mul]⟩
    · push Not at hne
      have hekm1 : Finset.univ.esymmSum (k - 1) x = 0 := by simpa using hne 0 (by omega)
      have hek : Finset.univ.esymmSum k x = 0 := by
        simpa [show k - 1 + 1 = k by omega] using hne 1 (by omega)
      exact Or.inr ⟨hek, by rw [hekm1, zero_mul]⟩
  · rintro (hconst | ⟨hek, hprod0⟩)
    · set i₀ : Fin n := ⟨0, by omega⟩
      have hx_eq : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i = x i₀ := fun i _ ↦ hconst i i₀
      have hmean : ∀ m ≤ n,
          Finset.univ.esymmSum m x / (Nat.choose n m : ℝ) = (x i₀) ^ m := fun m hm ↦ by
        have hcm : (Nat.choose n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
        rw [Finset.esymmSum_congr Finset.univ m hx_eq, Finset.esymmSum_const,
          Finset.card_univ, Fintype.card_fin, mul_div_cancel_left₀ _ hcm]
      rw [hmean (k - 1) (by omega), hmean (k + 1) hkn, hmean k (by omega), ← pow_add,
        ← pow_mul, show k - 1 + (k + 1) = k * 2 by omega]
    · rw [hek, zero_div, zero_pow (by norm_num), div_mul_div_comm, hprod0, zero_div]

/-- Classical Newton's inequality `\eqref{e1.1}` on `elemSymmMean` for every `1 ≤ k`:
`E_{k - 1}(x) E_{k + 1}(x) ≤ E_k(x)^2`. -/
theorem elemSymmMean_mul_le_sq {n k : ℕ} (hk1 : 1 ≤ k) (x : Fin n → ℝ) :
    elemSymmMean (k - 1) x * elemSymmMean (k + 1) x ≤ elemSymmMean k x ^ 2 := by
  by_cases hkn : k + 1 ≤ n
  · simpa only [elemSymmMean_eq_esymmSum_div] using esymmSum_div_choose_mul_le_sq hk1 hkn x
  · rw [elemSymmMean_of_gt (by omega : n < k + 1) x, mul_zero]
    exact sq_nonneg _

/-- Exact equality characterization for classical Newton's inequality `\eqref{e1.1}` on
`elemSymmMean` (`1 ≤ k`, `k + 1 ≤ n`). -/
theorem elemSymmMean_mul_eq_sq_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) (x : Fin n → ℝ) :
    elemSymmMean (k - 1) x * elemSymmMean (k + 1) x = elemSymmMean k x ^ 2 ↔
      (∀ i j : Fin n, x i = x j) ∨
        (elemSymmMean k x = 0 ∧ elemSymmMean (k - 1) x * elemSymmMean (k + 1) x = 0) := by
  rw [elemSymmMean_eq_esymmSum_div, elemSymmMean_eq_esymmSum_div, elemSymmMean_eq_esymmSum_div,
    esymmSum_div_choose_mul_eq_sq_iff hk1 hkn x]
  have hc0 : (Nat.choose n (k - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc1 : (Nat.choose n k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc2 : (Nat.choose n (k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  refine or_congr Iff.rfl (and_congr (div_eq_zero_iff.trans (or_iff_left hc1)).symm ?_)
  rw [div_mul_div_comm, div_eq_zero_iff]
  exact (or_iff_left (mul_ne_zero hc0 hc2)).symm

/-- Impossible-gap lemma for `elemSymmMean`: if `1 ≤ q`, `elemSymmMean q x = 0`, and
`elemSymmMean (q + 1) x = 0`, then `elemSymmMean r x = 0` for all `q ≤ r`. -/
theorem elemSymmMean_eq_zero_of_adj_eq_zero {n q : ℕ} (hq : 1 ≤ q) {x : Fin n → ℝ}
    (hq0 : elemSymmMean q x = 0) (hq1 : elemSymmMean (q + 1) x = 0) :
    ∀ r, q ≤ r → elemSymmMean r x = 0 := by
  intro r hqr
  by_cases hrn : n < r
  · exact elemSymmMean_of_gt hrn x
  · by_cases hqn : n < q + 1
    · rwa [show r = q by omega]
    · have hcq : (Nat.choose n q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hcq1 : (Nat.choose n (q + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      rw [elemSymmMean_eq_esymmSum_div] at hq0 hq1 ⊢
      have hs0 := (div_eq_zero_iff.mp hq0).resolve_right hcq
      have hs1 := (div_eq_zero_iff.mp hq1).resolve_right hcq1
      rw [esymmSum_eq_zero_of_adj_eq_zero hq hs0 hs1 r hqr, zero_div]

/-! ### 3. Directional-derivative operator polynomials & impossible-gap lemmas -/

/-- Action of `dirDeriv α` on a normalized signed binomial bivariate polynomial of degree `m ≥ 1`,
shifting coefficients `M r ↦ M (r + 1) + α * M r`. -/
theorem dirDeriv_sum_choose_mean {m : ℕ} (hm : 1 ≤ m) (α : ℝ) (M : ℕ → ℝ) :
    dirDeriv α (∑ r ∈ Finset.range (m + 1),
      MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose m r : ℝ) * M r) *
        MvPolynomial.X 0 ^ (m - r) * MvPolynomial.X 1 ^ r) =
    MvPolynomial.C (m : ℝ) * ∑ r ∈ Finset.range m,
      MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose (m - 1) r : ℝ) *
        (M (r + 1) + α * M r)) *
        MvPolynomial.X 0 ^ (m - 1 - r) * MvPolynomial.X 1 ^ r := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [dirDeriv_def, map_sum, map_sum, Finset.mul_sum]
  have hd0 :
      ∑ r ∈ Finset.range (d + 2), MvPolynomial.C α * MvPolynomial.pderiv 0
        (MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose (d + 1) r : ℝ) * M r) *
          MvPolynomial.X (0 : Fin 2) ^ (d + 1 - r) * MvPolynomial.X 1 ^ r) =
      ∑ r ∈ Finset.range (d + 1),
        MvPolynomial.C ((d + 1 : ℝ) * ((-1 : ℝ) ^ r * (Nat.choose d r : ℝ) * (α * M r))) *
          MvPolynomial.X 0 ^ (d - r) * MvPolynomial.X 1 ^ r := by
    rw [Finset.sum_range_succ]
    have hlast : MvPolynomial.pderiv 0
        (MvPolynomial.C ((-1 : ℝ) ^ (d + 1) * (Nat.choose (d + 1) (d + 1) : ℝ) * M (d + 1)) *
          MvPolynomial.X (0 : Fin 2) ^ (d + 1 - (d + 1)) * MvPolynomial.X 1 ^ (d + 1)) = 0 := by
      simp
    rw [hlast, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have h1 := iterate_pderiv_zero_monomial
      ((-1 : ℝ) ^ r * (Nat.choose (d + 1) r : ℝ) * M r) (d + 1 - r) r 1
    simp only [Function.iterate_one, Nat.descFactorial_one] at h1
    rw [h1, show d + 1 - r - 1 = d - r by omega]
    have hch : ((d + 1 - r : ℕ) : ℝ) * (Nat.choose (d + 1) r : ℝ) =
        (d + 1 : ℝ) * (Nat.choose d r : ℝ) := by
      have hnat : (d + 1 - r) * Nat.choose (d + 1) r = (d + 1) * Nat.choose d r := by
        have := Nat.add_one_mul_choose_eq d r
        have hsub : d + 1 - r = d - r + 1 := by omega
        linarith [Nat.choose_succ_right_eq (d + 1) r]
      exact_mod_cast hnat
    have hcoeff : α * ((-1 : ℝ) ^ r * (Nat.choose (d + 1) r : ℝ) * M r *
        ((d + 1 - r : ℕ) : ℝ)) =
        (d + 1 : ℝ) * ((-1 : ℝ) ^ r * (Nat.choose d r : ℝ) * (α * M r)) := by
      linear_combination ((-1 : ℝ) ^ r * M r * α) * hch
    rw [← mul_assoc, ← mul_assoc, ← MvPolynomial.C_mul, hcoeff]
  have hd1 :
      ∑ r ∈ Finset.range (d + 2), MvPolynomial.pderiv 1
        (MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose (d + 1) r : ℝ) * M r) *
          MvPolynomial.X (0 : Fin 2) ^ (d + 1 - r) * MvPolynomial.X 1 ^ r) =
      ∑ r ∈ Finset.range (d + 1),
        MvPolynomial.C (-((d + 1 : ℝ) * ((-1 : ℝ) ^ r * (Nat.choose d r : ℝ) * M (r + 1)))) *
          MvPolynomial.X 0 ^ (d - r) * MvPolynomial.X 1 ^ r := by
    rw [Finset.sum_range_succ']
    have hfirst : MvPolynomial.pderiv 1
        (MvPolynomial.C ((-1 : ℝ) ^ 0 * (Nat.choose (d + 1) 0 : ℝ) * M 0) *
          MvPolynomial.X (0 : Fin 2) ^ (d + 1 - 0) * MvPolynomial.X 1 ^ 0) = 0 := by
      simp
    rw [hfirst, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 := iterate_pderiv_one_monomial
      ((-1 : ℝ) ^ (r + 1) * (Nat.choose (d + 1) (r + 1) : ℝ) * M (r + 1))
      (d + 1 - (r + 1)) (r + 1) 1
    simp only [Function.iterate_one, Nat.descFactorial_one, Nat.add_sub_add_right,
      Nat.add_sub_cancel] at h1
    rw [show d + 1 - (r + 1) = d - r by omega, h1]
    have hch : (Nat.choose (d + 1) (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
        (d + 1 : ℝ) * (Nat.choose d r : ℝ) := by
      have hnat : (d + 1).choose (r + 1) * (r + 1) = (d + 1) * d.choose r :=
        (Nat.add_one_mul_choose_eq d r).symm
      exact_mod_cast hnat
    have hcoeff : (-1 : ℝ) ^ (r + 1) * (Nat.choose (d + 1) (r + 1) : ℝ) * M (r + 1) *
        ((r + 1 : ℕ) : ℝ) =
        -((d + 1 : ℝ) * ((-1 : ℝ) ^ r * (Nat.choose d r : ℝ) * M (r + 1))) := by
      rw [pow_succ]
      linear_combination ((-1 : ℝ) ^ r * (-1) * M (r + 1)) * hch
    rw [hcoeff]
  rw [hd0, hd1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_neg]
  ring

private lemma iterate_dirDeriv_homogProdPoly_eq {s n : ℕ} (hsn : s ≤ n) (α : ℝ)
    (x : Fin n → ℝ) :
    (dirDeriv α)^[s] (homogProdPoly x) =
      MvPolynomial.C (n.descFactorial s : ℝ) *
        ∑ r ∈ Finset.range (n - s + 1),
          MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose (n - s) r : ℝ) *
            binomSymmMean α s (r + s) x) *
            MvPolynomial.X 0 ^ (n - s - r) * MvPolynomial.X 1 ^ r := by
  induction s with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.descFactorial_zero, Nat.cast_one, map_one,
      one_mul, Nat.sub_zero, add_zero, binomSymmMean_zero_left]
    rw [homogProdPoly_eq_sum_esymmSum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [mul_assoc ((-1 : ℝ) ^ r), mul_choose_elemSymmMean hrn x, elemSymm_def]
  | succ s ih =>
    have hsn' : s ≤ n := by omega
    have h1m : 1 ≤ n - s := by omega
    rw [Function.iterate_succ_apply', ih hsn', dirDeriv_def]
    have hlin : MvPolynomial.C α * MvPolynomial.pderiv 0
        (MvPolynomial.C (n.descFactorial s : ℝ) *
          ∑ r ∈ Finset.range (n - s + 1),
            MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose (n - s) r : ℝ) *
              binomSymmMean α s (r + s) x) *
              MvPolynomial.X 0 ^ (n - s - r) * MvPolynomial.X 1 ^ r) -
        MvPolynomial.pderiv 1
        (MvPolynomial.C (n.descFactorial s : ℝ) *
          ∑ r ∈ Finset.range (n - s + 1),
            MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose (n - s) r : ℝ) *
              binomSymmMean α s (r + s) x) *
              MvPolynomial.X 0 ^ (n - s - r) * MvPolynomial.X 1 ^ r) =
        MvPolynomial.C (n.descFactorial s : ℝ) *
          dirDeriv α (∑ r ∈ Finset.range (n - s + 1),
            MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose (n - s) r : ℝ) *
              binomSymmMean α s (r + s) x) *
              MvPolynomial.X 0 ^ (n - s - r) * MvPolynomial.X 1 ^ r) := by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_C, dirDeriv_def]
      ring
    rw [hlin, dirDeriv_sum_choose_mean h1m α (fun r ↦ binomSymmMean α s (r + s) x),
      ← mul_assoc, ← MvPolynomial.C_mul, ← Nat.cast_mul, mul_comm (n.descFactorial s) (n - s),
      ← Nat.descFactorial_succ,
      show n - s - 1 = n - (s + 1) by omega, show n - s = n - (s + 1) + 1 by omega]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hrec : binomSymmMean α s (r + 1 + s) x + α * binomSymmMean α s (r + s) x =
        binomSymmMean α (s + 1) (r + (s + 1)) x := by
      rw [show r + 1 + s = r + s + 1 by omega, show r + (s + 1) = r + s + 1 by omega,
        binomSymmMean_succ_left]
    rw [hrec]

private lemma dirDeriv_two_homogProdPoly_eq {n : ℕ} (hn : 2 ≤ n) (α β : ℝ) (x : Fin n → ℝ) :
    dirDeriv β (dirDeriv α (homogProdPoly x)) =
      MvPolynomial.C ((n : ℝ) * (n - 1 : ℕ)) *
        ∑ r ∈ Finset.range (n - 1),
          MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose (n - 2) r : ℝ) *
            threeTermMean α β (r + 2) x) *
            MvPolynomial.X 0 ^ (n - 2 - r) * MvPolynomial.X 1 ^ r := by
  have h1 := iterate_dirDeriv_homogProdPoly_eq (s := 1) (by omega) α x
  simp only [Function.iterate_one, Nat.descFactorial_one] at h1
  rw [h1]
  have hlin : dirDeriv β (MvPolynomial.C (n : ℝ) *
      ∑ r ∈ Finset.range (n - 1 + 1),
        MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose (n - 1) r : ℝ) *
          binomSymmMean α 1 (r + 1) x) *
          MvPolynomial.X 0 ^ (n - 1 - r) * MvPolynomial.X 1 ^ r) =
      MvPolynomial.C (n : ℝ) * dirDeriv β
        (∑ r ∈ Finset.range (n - 1 + 1),
          MvPolynomial.C ((-1 : ℝ) ^ r * (Nat.choose (n - 1) r : ℝ) *
            binomSymmMean α 1 (r + 1) x) *
            MvPolynomial.X 0 ^ (n - 1 - r) * MvPolynomial.X 1 ^ r) := by
    rw [dirDeriv_def, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_C, dirDeriv_def]
    ring
  rw [hlin, dirDeriv_sum_choose_mean (by omega : 1 ≤ n - 1) β
    (fun r ↦ binomSymmMean α 1 (r + 1) x), ← mul_assoc, ← MvPolynomial.C_mul,
    show n - 1 - 1 = n - 2 by omega]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h3 := (threeTermMean_eq_binomSymmMean_one α β (k := r + 2) (by omega) x).symm
  rw [show r + 2 - 1 = r + 1 by omega] at h3
  rw [h3]

/-- Impossible-gap lemma for `binomSymmMean α s`: if `s + 1 ≤ q`, some `p` with `s ≤ p < q` has
`binomSymmMean α s p x ≠ 0`, and `binomSymmMean α s q x = 0` and
`binomSymmMean α s (q + 1) x = 0`, then `binomSymmMean α s r x = 0` for all `q ≤ r ≤ n`. -/
theorem binomSymmMean_eq_zero_of_adj_eq_zero {s q n : ℕ} {α : ℝ} (hsq : s + 1 ≤ q)
    {x : Fin n → ℝ} (hprev : ∃ p, s ≤ p ∧ p < q ∧ binomSymmMean α s p x ≠ 0)
    (hq0 : binomSymmMean α s q x = 0) (hq1 : binomSymmMean α s (q + 1) x = 0) :
    ∀ r, q ≤ r → r ≤ n → binomSymmMean α s r x = 0 := by
  intro r hqr hrn
  have hsn : s ≤ n := by omega
  rcases hprev with ⟨p, hsp, hpq, hp_ne⟩
  set m : ℕ := n - s
  let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * binomSymmMean α s (k + s) x
  let H : MvPolynomial (Fin 2) ℝ := ∑ k ∈ Finset.range (m + 1),
    MvPolynomial.C (a k) * MvPolynomial.X 0 ^ (m - k) * MvPolynomial.X 1 ^ k
  have hiter := iterate_dirDeriv_homogProdPoly_eq hsn α x
  change (dirDeriv α)^[s] (homogProdPoly x) = MvPolynomial.C (n.descFactorial s : ℝ) * H at hiter
  have hap : a (p - s) ≠ 0 := by
    dsimp [a]
    rw [show p - s + s = p by omega]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')) hp_ne
  have hH_ne : H ≠ 0 := by
    intro h0
    have hc := congrArg (fun P ↦ (dehomogX P).coeff (m - (p - s))) h0
    rw [dehomogX_zero, Polynomial.coeff_zero, coeff_dehomogX_sum_sub a (by omega)] at hc
    exact hap hc
  have hsc_ne : (n.descFactorial s : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr hsn))
  have hC_ne : (MvPolynomial.C (n.descFactorial s : ℝ) : MvPolynomial (Fin 2) ℝ) ≠ 0 :=
    MvPolynomial.C_eq_zero.not.mpr hsc_ne
  have hdir_rr := (isRealRootedHomogeneous_homogProdPoly x).iterate_dirDeriv_of_ne_zero α s
    (hiter ▸ mul_ne_zero hC_ne hH_ne)
  rw [hiter, isRealRootedHomogeneous_def] at hdir_rr
  have hinv : H = MvPolynomial.C (n.descFactorial s : ℝ)⁻¹ *
      (MvPolynomial.C (n.descFactorial s : ℝ) * H) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsc_ne, map_one, one_mul]
  have hH_rr : IsRealRootedHomogeneous m H := by
    rw [isRealRootedHomogeneous_def]
    exact ⟨hinv ▸ hdir_rr.1.C_mul _, hH_ne,
      by rw [hinv, dehomogX_mul, dehomogX_C]; exact Polynomial.Splits.C_mul hdir_rr.2.2 _⟩
  have hps_lt : p - s < q - s := by omega
  have ha_zero := coeff_eq_zero_of_adj_eq_zero_of_isRealRootedHomogeneous rfl hH_rr
    ⟨p - s, hps_lt, hap⟩
    (by dsimp [a]; rw [show q - s + s = q by omega, hq0, mul_zero])
    (by dsimp [a]; rw [show q - s + 1 + s = q + 1 by omega, hq1, mul_zero])
    (r - s) (by omega) (by omega)
  dsimp [a] at ha_zero
  rw [show r - s + s = r by omega] at ha_zero
  have hcm : (-1 : ℝ) ^ (r - s) * (Nat.choose m (r - s) : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  exact (mul_eq_zero.mp ha_zero).resolve_left hcm

/-- Impossible-gap lemma for `threeTermMean α β`: if `3 ≤ q`, some `p` with `2 ≤ p < q` has
`threeTermMean α β p x ≠ 0`, and `threeTermMean α β q x = 0` and
`threeTermMean α β (q + 1) x = 0`, then `threeTermMean α β r x = 0` for all `q ≤ r ≤ n`. -/
theorem threeTermMean_eq_zero_of_adj_eq_zero {q n : ℕ} {α β : ℝ} (hq : 3 ≤ q)
    {x : Fin n → ℝ} (hprev : ∃ p, 2 ≤ p ∧ p < q ∧ threeTermMean α β p x ≠ 0)
    (hq0 : threeTermMean α β q x = 0) (hq1 : threeTermMean α β (q + 1) x = 0) :
    ∀ r, q ≤ r → r ≤ n → threeTermMean α β r x = 0 := by
  intro r hqr hrn
  have hn2 : 2 ≤ n := by omega
  rcases hprev with ⟨p, hp2, hpq, hp_ne⟩
  set m : ℕ := n - 2
  let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * threeTermMean α β (k + 2) x
  let H : MvPolynomial (Fin 2) ℝ := ∑ k ∈ Finset.range (m + 1),
    MvPolynomial.C (a k) * MvPolynomial.X 0 ^ (m - k) * MvPolynomial.X 1 ^ k
  have hiter := dirDeriv_two_homogProdPoly_eq hn2 α β x
  have hrange : Finset.range (n - 1) = Finset.range (m + 1) := congrArg Finset.range (by omega)
  rw [hrange] at hiter
  change dirDeriv β (dirDeriv α (homogProdPoly x)) =
    MvPolynomial.C ((n : ℝ) * (n - 1 : ℕ)) * H at hiter
  have hap : a (p - 2) ≠ 0 := by
    dsimp [a]
    rw [show p - 2 + 2 = p by omega]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')) hp_ne
  have hH_ne : H ≠ 0 := by
    intro h0
    have hc := congrArg (fun P ↦ (dehomogX P).coeff (m - (p - 2))) h0
    rw [dehomogX_zero, Polynomial.coeff_zero, coeff_dehomogX_sum_sub a (by omega)] at hc
    exact hap hc
  have hsc_ne : (n : ℝ) * (n - 1 : ℕ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  have hC_ne : (MvPolynomial.C ((n : ℝ) * (n - 1 : ℕ)) : MvPolynomial (Fin 2) ℝ) ≠ 0 :=
    MvPolynomial.C_eq_zero.not.mpr hsc_ne
  have h2_ne : dirDeriv β (dirDeriv α (homogProdPoly x)) ≠ 0 := hiter ▸ mul_ne_zero hC_ne hH_ne
  have h1_ne : dirDeriv α (homogProdPoly x) ≠ 0 := fun h0 ↦ h2_ne (by rw [h0, dirDeriv_zero])
  have hdir_rr := ((isRealRootedHomogeneous_homogProdPoly x).dirDeriv_of_ne_zero α
    h1_ne).dirDeriv_of_ne_zero β h2_ne
  rw [show n - 1 - 1 = m by omega, hiter, isRealRootedHomogeneous_def] at hdir_rr
  have hinv : H = MvPolynomial.C ((n : ℝ) * (n - 1 : ℕ))⁻¹ *
      (MvPolynomial.C ((n : ℝ) * (n - 1 : ℕ)) * H) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsc_ne, map_one, one_mul]
  have hH_rr : IsRealRootedHomogeneous m H := by
    rw [isRealRootedHomogeneous_def]
    exact ⟨hinv ▸ hdir_rr.1.C_mul _, hH_ne,
      by rw [hinv, dehomogX_mul, dehomogX_C]; exact Polynomial.Splits.C_mul hdir_rr.2.2 _⟩
  have hp2_lt : p - 2 < q - 2 := by omega
  have ha_zero := coeff_eq_zero_of_adj_eq_zero_of_isRealRootedHomogeneous rfl hH_rr
    ⟨p - 2, hp2_lt, hap⟩
    (by dsimp [a]; rw [show q - 2 + 2 = q by omega, hq0, mul_zero])
    (by dsimp [a]; rw [show q - 2 + 1 + 2 = q + 1 by omega, hq1, mul_zero])
    (r - 2) (by omega) (by omega)
  dsimp [a] at ha_zero
  rw [show r - 2 + 2 = r by omega] at ha_zero
  have hcm : (-1 : ℝ) ^ (r - 2) * (Nat.choose m (r - 2) : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  exact (mul_eq_zero.mp ha_zero).resolve_left hcm

/-! ### 4. Generic log-concave ratio and Maclaurin-chain lemmas -/

private lemma ratio_chain_pos {M : ℕ → ℝ} {l k : ℕ} (hlk : l < k)
    (hpos : ∀ q, l - 1 ≤ q → q ≤ k → 0 < M q)
    (hlog : ∀ q, l ≤ q → q < k → M (q - 1) * M (q + 1) ≤ M q ^ 2) :
    M (l - 1) * M k ≤ M l * M (k - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = l + 1 + d := ⟨k - (l + 1), by omega⟩
  induction d with
  | zero =>
    simpa [sq, add_zero, Nat.add_sub_cancel] using hlog l le_rfl (Nat.lt_succ_self l)
  | succ d ih =>
    have hprev := ih (by omega) (fun q hq1 hq2 ↦ hpos q hq1 (by omega))
      (fun q hq1 hq2 ↦ hlog q hq1 (by omega))
    have hstep := hlog (l + 1 + d) (by omega) (by omega)
    rw [show l + 1 + d - 1 = l + d by omega, show l + 1 + d + 1 = l + 1 + (d + 1) by omega,
      sq] at hstep
    have hpos_mid : 0 < M (l + 1 + d) := hpos (l + 1 + d) (by omega) (by omega)
    have hpos_prev : 0 < M (l + d) := hpos (l + d) (by omega) (by omega)
    have h1 : M (l - 1) * (M (l + d) * M (l + 1 + (d + 1))) ≤
        M (l - 1) * (M (l + 1 + d) * M (l + 1 + d)) :=
      mul_le_mul_of_nonneg_left hstep (hpos (l - 1) le_rfl (by omega)).le
    have h2 : (M (l - 1) * M (l + 1 + d)) * M (l + 1 + d) ≤
        (M l * M (l + d)) * M (l + 1 + d) :=
      mul_le_mul_of_nonneg_right
        (by simpa [show l + 1 + d - 1 = l + d by omega] using hprev) hpos_mid.le
    have h3 : M (l + d) * (M (l - 1) * M (l + 1 + (d + 1))) ≤
        M (l + d) * (M l * M (l + 1 + d)) := by linarith
    simpa [show l + 1 + (d + 1) - 1 = l + 1 + d by omega] using
      le_of_mul_le_mul_left h3 hpos_prev

/-- Hardy-Littlewood-Pólya cross-product comparison for any log-concave sequence `M : ℕ → ℝ`
satisfying the impossible-gap condition and endpoint nonnegativity guard
`k = l + 1 ∨ 0 ≤ M (l - 1) ∨ 0 ≤ M k`. -/
theorem mul_ge_of_logConcave {M : ℕ → ℝ} {l k : ℕ} (hl1 : 1 ≤ l) (hlk : l < k)
    (hnonneg : ∀ q, l ≤ q → q < k → 0 ≤ M q)
    (hlog : ∀ q, l ≤ q → q < k → M (q - 1) * M (q + 1) ≤ M q ^ 2)
    (hgap : ∀ q, l ≤ q → q + 1 ≤ k → M (q - 1) ≠ 0 → M q = 0 → M (q + 1) = 0 → M k = 0)
    (hend : k = l + 1 ∨ 0 ≤ M (l - 1) ∨ 0 ≤ M k) :
    M (l - 1) * M k ≤ M l * M (k - 1) := by
  rcases eq_or_ne k (l + 1) with rfl | hkne
  · simpa [sq] using hlog l le_rfl (Nat.lt_succ_self l)
  · by_cases hlm1 : M (l - 1) ≤ 0
    · by_cases h0 : M (l - 1) = 0
      · rw [h0, zero_mul]
        exact mul_nonneg (hnonneg l le_rfl hlk) (hnonneg (k - 1) (by omega) (by omega))
      · have hmk : 0 ≤ M k := by
          rcases hend with h | h | h
          · exact absurd h hkne
          · exact absurd (lt_of_le_of_ne hlm1 h0) (not_lt.mpr h)
          · exact h
        exact (mul_nonpos_of_nonpos_of_nonneg hlm1 hmk).trans
          (mul_nonneg (hnonneg l le_rfl hlk) (hnonneg (k - 1) (by omega) (by omega)))
    · push Not at hlm1
      by_cases hmk : M k ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos hlm1.le hmk).trans
          (mul_nonneg (hnonneg l le_rfl hlk) (hnonneg (k - 1) (by omega) (by omega)))
      · push Not at hmk
        have hall_pos : ∀ q, l - 1 ≤ q → q ≤ k → 0 < M q := by
          intro q hq1 hq2
          by_cases hql : q = l - 1
          · rwa [hql]
          · by_cases hqk : q = k
            · rwa [hqk]
            · have h_in : ∀ m, m ≤ k - 1 - l → 0 < M (l + m) := by
                intro m
                induction m using Nat.strong_induction_on with
                | ind m ih =>
                  intro hm_le
                  have hge0 : 0 ≤ M (l + m) := hnonneg (l + m) (by omega) (by omega)
                  rcases lt_or_eq_of_le hge0 with hpos | hzero
                  · exact hpos
                  · have hprev_pos : 0 < M (l + m - 1) := by
                      rcases eq_or_ne m 0 with rfl | hm0
                      · simpa using hlm1
                      · simpa [show l + m - 1 = l + (m - 1) by omega] using
                          ih (m - 1) (by omega) (by omega)
                    have hlog_m := hlog (l + m) (by omega) (by omega)
                    rw [← hzero, zero_pow (by norm_num)] at hlog_m
                    have hnext_ge0 : 0 ≤ M (l + m + 1) := by
                      by_cases hnext_k : l + m + 1 = k
                      · rw [hnext_k]; exact hmk.le
                      · exact hnonneg (l + m + 1) (by omega) (by omega)
                    have hnext0 : M (l + m + 1) = 0 :=
                      le_antisymm (nonpos_of_mul_nonpos_right hlog_m hprev_pos) hnext_ge0
                    have hk0 := hgap (l + m) (by omega) (by omega) hprev_pos.ne' hzero.symm hnext0
                    linarith
              simpa [show l + (q - l) = q by omega] using h_in (q - l) (by omega)
        exact ratio_chain_pos hlk hall_pos hlog

/-- Cross-product monotonicity `E_{a - 1}(x) E_{c + 1}(x) ≤ E_a(x) E_c(x)` for `1 ≤ a ≤ c ≤ s`
whenever `E_1(x), …, E_s(x)` are nonnegative (with no sign restriction on `E_{s + 1}(x)`). -/
theorem elemSymmMean_mul_ge_of_nonneg {n a c s : ℕ} (ha1 : 1 ≤ a) (hac : a ≤ c) (hcs : c ≤ s)
    {x : Fin n → ℝ} (hnonneg : ∀ r, 1 ≤ r → r ≤ s → 0 ≤ elemSymmMean r x) :
    elemSymmMean (a - 1) x * elemSymmMean (c + 1) x ≤ elemSymmMean a x * elemSymmMean c x := by
  have ha1_nonneg : 0 ≤ elemSymmMean (a - 1) x := by
    rcases eq_or_lt_of_le ha1 with rfl | hgt
    · simp
    · exact hnonneg (a - 1) (by omega) (by omega)
  exact mul_ge_of_logConcave (M := fun q ↦ elemSymmMean q x) ha1 (Nat.lt_succ_of_le hac)
    (fun q hq1 hq2 ↦ hnonneg q (by omega) (by omega))
    (fun q hq1 _ ↦ elemSymmMean_mul_le_sq (by omega) x)
    (fun q hq1 _ _ hq0 hq10 ↦ elemSymmMean_eq_zero_of_adj_eq_zero (by omega) hq0 hq10 (c + 1)
      (by omega))
    (Or.inr (Or.inl ha1_nonneg))

/-- Maclaurin power-mean chain `M j ^ (1 / j) ≤ M i ^ (1 / i)` (`1 ≤ i ≤ j ≤ k`) for any
nonnegative sequence `M : ℕ → ℝ` with `M 0 = 1`, log-concavity `M (m - 1) * M (m + 1) ≤ M m ^ 2`
for `1 ≤ m < k`, and adjacent-zero propagation from positive predecessors. -/
theorem rpow_inv_le_of_logConcave {M : ℕ → ℝ} {k : ℕ} (hm0 : M 0 = 1)
    (hnonneg : ∀ m, 1 ≤ m → m ≤ k → 0 ≤ M m)
    (hlog : ∀ m, 1 ≤ m → m < k → M (m - 1) * M (m + 1) ≤ M m ^ 2)
    (hgap : ∀ q, 1 ≤ q → q + 1 ≤ k → M (q - 1) ≠ 0 → M q = 0 → M (q + 1) = 0 →
      ∀ r, q ≤ r → r ≤ k → M r = 0) :
    ∀ i j, 1 ≤ i → i ≤ j → j ≤ k →
      M j ^ (1 / (j : ℝ)) ≤ M i ^ (1 / (i : ℝ)) := by
  have hstep : ∀ m, 1 ≤ m → m < k →
      M (m + 1) ^ (1 / ((m + 1 : ℕ) : ℝ)) ≤ M m ^ (1 / (m : ℝ)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1 hmk
      have hm_ge0 : 0 ≤ M m := hnonneg m hm1 hmk.le
      have hm1_ge0 : 0 ≤ M (m + 1) := hnonneg (m + 1) (by omega) hmk
      rcases eq_or_lt_of_le hm_ge0 with hm_zero | hm_pos
      · -- Find the smallest index q ≤ m with M q = 0
        have hex : ∃ q, 1 ≤ q ∧ q ≤ m ∧ M q = 0 := ⟨m, hm1, le_rfl, hm_zero.symm⟩
        classical
        let q₀ := Nat.find hex
        have hq₀_spec := Nat.find_spec hex
        have hq₀1 : 1 ≤ q₀ := hq₀_spec.1
        have hq₀m : q₀ ≤ m := hq₀_spec.2.1
        have hMq₀ : M q₀ = 0 := hq₀_spec.2.2
        have hprev_pos : 0 < M (q₀ - 1) := by
          rcases eq_or_lt_of_le hq₀1 with h1 | hgt
          · rw [← h1, Nat.sub_self, hm0]; norm_num
          · have hne0 : M (q₀ - 1) ≠ 0 := fun h0 ↦
              Nat.find_min hex (by omega : q₀ - 1 < q₀) ⟨by omega, by omega, h0⟩
            exact lt_of_le_of_ne (hnonneg (q₀ - 1) (by omega) (by omega)) hne0.symm
        have hlog_q₀ := hlog q₀ hq₀1 (by omega)
        rw [hMq₀, zero_pow (by norm_num)] at hlog_q₀
        have hnext0 : M (q₀ + 1) = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right hlog_q₀ hprev_pos)
            (hnonneg (q₀ + 1) (by omega) (by omega))
        have hall0 := hgap q₀ hq₀1 (by omega) hprev_pos.ne' hMq₀ hnext0 (m + 1) (by omega) hmk
        rw [hall0, ← hm_zero, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
      · -- Positive step: M m > 0
        have hm_cast_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm1_cast_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hprev_bound : M m ^ (((m : ℝ) - 1) / (m : ℝ)) ≤ M (m - 1) := by
          rcases eq_or_lt_of_le hm1 with rfl | hgt
          · rw [Nat.sub_self, hm0, Nat.cast_one, sub_self, zero_div, Real.rpow_zero]
          · have hih := ih (m - 1) (by omega) (by omega) (by omega)
            rw [show m - 1 + 1 = m by omega] at hih
            have hpow := Real.rpow_le_rpow (by positivity) hih
              (show (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) by positivity)
            rw [← Real.rpow_mul hm_pos.le,
              ← Real.rpow_mul (hnonneg (m - 1) (by omega) (by omega)),
              one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one,
              Nat.cast_sub hm1, Nat.cast_one] at hpow
            simpa [one_div, div_eq_mul_inv, mul_comm] using hpow
        have hmul1 : M m ^ (((m : ℝ) - 1) / (m : ℝ)) * M (m + 1) ≤ M (m - 1) * M (m + 1) :=
          mul_le_mul_of_nonneg_right hprev_bound hm1_ge0
        have hmul2 : M m ^ (((m : ℝ) - 1) / (m : ℝ)) * M (m + 1) ≤ M m ^ 2 :=
          hmul1.trans (hlog m hm1 hmk)
        have hrpow_split : M m ^ (2 : ℝ) =
            M m ^ (((m : ℝ) - 1) / (m : ℝ)) * M m ^ (((m : ℝ) + 1) / (m : ℝ)) := by
          rw [← Real.rpow_add hm_pos]
          congr 1
          field_simp [hm_cast_pos.ne']
          ring
        have hsq_eq : M m ^ 2 = M m ^ (2 : ℝ) := (Real.rpow_natCast (M m) 2).symm
        rw [hsq_eq, hrpow_split] at hmul2
        have hrpow_pos : 0 < M m ^ (((m : ℝ) - 1) / (m : ℝ)) := Real.rpow_pos_of_pos hm_pos _
        have hle_next : M (m + 1) ≤ M m ^ (((m : ℝ) + 1) / (m : ℝ)) :=
          le_of_mul_le_mul_left hmul2 hrpow_pos
        have hfin := Real.rpow_le_rpow hm1_ge0 hle_next
          (show (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) by positivity)
        rw [← Real.rpow_mul hm_pos.le] at hfin
        have hexp : (((m : ℝ) + 1) / (m : ℝ)) * (1 / ((m + 1 : ℕ) : ℝ)) = 1 / (m : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]
          field_simp [hm_cast_pos.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)]
        rwa [hexp] at hfin
  intro i j hi1 hij hjk
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    exact (hstep (i + d) (by omega) (by omega)).trans (ih (by omega) (by omega))

/-- Classical Maclaurin's inequality `\eqref{e1.2}` on the Gårding cone `gardingCone k n`:
for `k ≤ n`, `x ∈ gardingCone k n`, and `1 ≤ i ≤ j ≤ k`,
`E_j(x)^{1/j} ≤ E_i(x)^{1/i}`. -/
theorem elemSymmMean_rpow_le_of_mem_gardingCone {n k i j : ℕ} (hk : k ≤ n)
    {x : Fin n → ℝ} (hx : x ∈ gardingCone k n) (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) :
    elemSymmMean j x ^ (1 / (j : ℝ)) ≤ elemSymmMean i x ^ (1 / (i : ℝ)) := by
  have hpos := (mem_gardingCone_iff_elemSymmMean_pos hk).mp hx
  exact rpow_inv_le_of_logConcave (M := fun m ↦ elemSymmMean m x)
    (elemSymmMean_zero x)
    (fun m hm1 hmk ↦ (hpos m hm1 hmk).le)
    (fun m hm1 _ ↦ elemSymmMean_mul_le_sq hm1 x)
    (fun q hq1 _ _ hq0 hq10 r hqr _ ↦ elemSymmMean_eq_zero_of_adj_eq_zero hq1 hq0 hq10 r hqr)
    i j hi hij hjk

/-- Exact equality characterization for classical Maclaurin's inequality `\eqref{e1.2}` on
`gardingCone k n` (`k ≤ n`, `1 ≤ i < j ≤ k`): equality `E_j(x)^{1/j} = E_i(x)^{1/i}` holds if and
only if all coordinates of `x` are equal. -/
theorem elemSymmMean_rpow_eq_iff_of_mem_gardingCone {n k i j : ℕ} (hk : k ≤ n)
    {x : Fin n → ℝ} (hx : x ∈ gardingCone k n) (hi : 1 ≤ i) (hij : i < j) (hjk : j ≤ k) :
    elemSymmMean j x ^ (1 / (j : ℝ)) = elemSymmMean i x ^ (1 / (i : ℝ)) ↔
      ∀ a b : Fin n, x a = x b := by
  have hpos := (mem_gardingCone_iff_elemSymmMean_pos hk).mp hx
  constructor
  · intro heq
    have hstep_eq : elemSymmMean (i + 1) x ^ (1 / ((i + 1 : ℕ) : ℝ)) =
        elemSymmMean i x ^ (1 / (i : ℝ)) := by
      apply le_antisymm
      · exact elemSymmMean_rpow_le_of_mem_gardingCone hk hx hi (Nat.le_succ i) (by omega)
      · rw [← heq]
        exact elemSymmMean_rpow_le_of_mem_gardingCone hk hx (by omega) hij hjk
    have hi_pos : 0 < elemSymmMean i x := hpos i hi (by omega)
    have hi1_pos : 0 < elemSymmMean (i + 1) x := hpos (i + 1) (by omega) (by omega)
    have him1_pos : 0 < elemSymmMean (i - 1) x := by
      rcases eq_or_lt_of_le hi with rfl | hgt
      · simp
      · exact hpos (i - 1) (by omega) (by omega)
    have hi_cast_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hi1_cast_ne : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow1 : elemSymmMean (i + 1) x =
        elemSymmMean i x ^ (((i + 1 : ℕ) : ℝ) / (i : ℝ)) := by
      have h := congrArg (fun u : ℝ ↦ u ^ ((i + 1 : ℕ) : ℝ)) hstep_eq
      rw [← Real.rpow_mul hi1_pos.le, one_div_mul_cancel hi1_cast_ne, Real.rpow_one,
        ← Real.rpow_mul hi_pos.le, one_div_mul_eq_div] at h
      exact h
    have hprev_le : elemSymmMean i x ^ (((i : ℝ) - 1) / (i : ℝ)) ≤ elemSymmMean (i - 1) x := by
      rcases eq_or_lt_of_le hi with rfl | hgt
      · simp
      · have hle := elemSymmMean_rpow_le_of_mem_gardingCone hk hx (by omega : 1 ≤ i - 1)
          (by omega : i - 1 ≤ i) (by omega)
        have hp := Real.rpow_le_rpow (by positivity) hle
          (show (0 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) by positivity)
        rw [← Real.rpow_mul hi_pos.le, ← Real.rpow_mul him1_pos.le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one,
          Nat.cast_sub hi, Nat.cast_one] at hp
        simpa [one_div, div_eq_mul_inv, mul_comm] using hp
    have hprod_ge : elemSymmMean i x ^ 2 ≤
        elemSymmMean (i - 1) x * elemSymmMean (i + 1) x := by
      calc
        elemSymmMean i x ^ 2 = elemSymmMean i x ^ (2 : ℝ) :=
          (Real.rpow_natCast _ 2).symm
        _ = elemSymmMean i x ^ (((i : ℝ) - 1) / (i : ℝ)) *
              elemSymmMean i x ^ (((i + 1 : ℕ) : ℝ) / (i : ℝ)) := by
          rw [← Real.rpow_add hi_pos, Nat.cast_add, Nat.cast_one]
          congr 1
          field_simp [hi_cast_ne]
          ring
        _ = elemSymmMean i x ^ (((i : ℝ) - 1) / (i : ℝ)) * elemSymmMean (i + 1) x := by
          rw [← hpow1]
        _ ≤ elemSymmMean (i - 1) x * elemSymmMean (i + 1) x :=
          mul_le_mul_of_nonneg_right hprev_le hi1_pos.le
    have hnewton_eq : elemSymmMean (i - 1) x * elemSymmMean (i + 1) x = elemSymmMean i x ^ 2 :=
      le_antisymm (elemSymmMean_mul_le_sq hi x) hprod_ge
    rcases (elemSymmMean_mul_eq_sq_iff hi (by omega) x).mp hnewton_eq with hconst | ⟨h0, _⟩
    · exact hconst
    · exact absurd h0 hi_pos.ne'
  · intro hconst
    set a₀ : Fin n := ⟨0, by omega⟩
    have hx_eq : x = fun _ : Fin n ↦ x a₀ := funext fun b ↦ hconst b a₀
    have hc_pos : 0 < x a₀ := by
      have h1 := hpos 1 le_rfl (by omega)
      rw [hx_eq, elemSymmMean_const (by omega) (x a₀), pow_one] at h1
      exact h1
    rw [hx_eq, elemSymmMean_const (hjk.trans hk), elemSymmMean_const (by omega),
      ← Real.rpow_natCast (x a₀) j, ← Real.rpow_natCast (x a₀) i,
      ← Real.rpow_mul hc_pos.le, ← Real.rpow_mul hc_pos.le,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))]

end Papers.arxiv_2410_13913

end
