module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Michel, Jasper Nalbach, Pierre
   Mathonet, Naïm Zénaïdi, Christopher W. Brown, Erika Ábrahám, James H. Davenport, Matthew
   England, "On Projective Delineability", arXiv:2411.13300 (v1),
   https://arxiv.org/abs/2411.13300v1, DOI: https://doi.org/10.1109/SYNASC65383.2024.00015.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Papers.arxiv_2411_13300.ProjectiveLine

import Mathlib.Data.Finsupp.Notation

/-!
# Binary Forms, Homogenization, and Pull-Backs

This module formalizes Section 3.2 of Michel et al., *On Projective Delineability*
(`arXiv:2411.13300v1`), building directly on Mathlib's
`MvPolynomial.homogeneousSubmodule (Fin 2) R d` and `Polynomial.degreeLT R (d + 1)`.

## Main declarations

- `Papers.arxiv_2411_13300.BinaryForm`, `Papers.arxiv_2411_13300.PolyLe`: binary forms
  of degree $d$ and univariate polynomials of degree $\le d$ over any commutative ring $R$.
- `Papers.arxiv_2411_13300.pullback`, `Papers.arxiv_2411_13300.homogenize`,
  `Papers.arxiv_2411_13300.pullbackEquiv`: $\iota^{*d}$ and $H^d = (\iota^{*d})^{-1}$
  (`def:binaryforms`, `def:pullback`, `rem:restrUni`).
- `Papers.arxiv_2411_13300.rightComp`, `Papers.arxiv_2411_13300.pullbackA`,
  `Papers.arxiv_2411_13300.homogenizeA`, `Papers.arxiv_2411_13300.actPoly`,
  `Papers.arxiv_2411_13300.pullbackAEquiv`: $R_A$, $\iota_A^{*d}$, $H_A^d$, $A^{*d}$
  (`def:pullbackgen`) and `Papers.arxiv_2411_13300.pullbackA_homogenizeA` (`lemma:pullback`).

## Source correspondence

- `preliminaries.tex`:
  - `def:binaryforms` (lines 31–35): `BinaryForm`, `PolyLe`.
  - `def:pullback` & `rem:restrUni` (lines 37–48): `pullback`, `homogenize`, `pullbackEquiv`,
    `eval_homogenize_of_ne_zero`, `remark_restrUni_degree_mismatch`.
  - `def:pullbackgen` & `lemma:pullback` (lines 51–74): `rightComp`, `pullbackA`,
    `homogenizeA`, `actPoly`, `pullbackA_homogenizeA`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial Projectivization
open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2411_13300

/-! ### Binary forms and bounded-degree univariate polynomials (`def:binaryforms`) -/

/-- The $R$-module $R[x, y]_d$ of binary forms of degree $d$, using `X 0` for $x$ and `X 1` for
$y$. -/
abbrev BinaryForm (R : Type*) [CommSemiring R] (d : ℕ) : Type _ :=
  MvPolynomial.homogeneousSubmodule (Fin 2) R d

/-- The $R$-module $R[x]_{\le d}$ of univariate polynomials of degree at most $d$. -/
abbrev PolyLe (R : Type*) [CommSemiring R] (d : ℕ) : Type _ :=
  Polynomial.degreeLT R (d + 1)

lemma mem_polyLe_iff {R : Type*} [Semiring R] {d : ℕ} {P : R[X]} :
    P ∈ Polynomial.degreeLT R (d + 1) ↔ P.natDegree ≤ d := by
  rw [Polynomial.mem_degreeLT]
  by_cases hP : P = 0
  · subst hP
    simp
  · rw [Polynomial.degree_eq_natDegree hP, Nat.cast_lt]
    omega

/-! ### Pull-back and homogenization (`def:pullback`, `rem:restrUni`) -/

section RingOperators

variable {R : Type*} [CommRing R]

/-- The pull-back ring homomorphism $\iota^* : R[x, y] \to R[x]$ sending $g(x, y)$ to
$g(x, 1)$. -/
noncomputable def pullback : MvPolynomial (Fin 2) R →+* R[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1]

lemma pullback_def (g : MvPolynomial (Fin 2) R) :
    pullback g = MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1] g := rfl

@[simp]
lemma pullback_C (c : R) : pullback (MvPolynomial.C c) = Polynomial.C c := by
  simp [pullback_def]

@[simp]
lemma pullback_X_zero : pullback (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) =
    Polynomial.X := by
  simp [pullback_def]

@[simp]
lemma pullback_X_one : pullback (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) = 1 := by
  simp [pullback_def]

lemma map_pullback {S : Type*} [CommRing S] (φ : R →+* S) (g : MvPolynomial (Fin 2) R) :
    (pullback g).map φ = pullback (MvPolynomial.map φ g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

lemma eval_pullback (g : MvPolynomial (Fin 2) R) (x : R) :
    (pullback g).eval x = MvPolynomial.eval ![x, 1] g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-- The standard homogenization $H^d : R[x] \to R[x, y]_d$ with respect to fixed degree $d$,
mapping $\sum_{k=0}^d c_k x^k$ to $\sum_{k=0}^d c_k x^k y^{d - k}$. -/
noncomputable def homogenize (d : ℕ) (P : R[X]) : MvPolynomial (Fin 2) R :=
  ∑ k ∈ Finset.range (d + 1),
    MvPolynomial.C (P.coeff k) * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (d - k)

lemma homogenize_def (d : ℕ) (P : R[X]) :
    homogenize d P = ∑ k ∈ Finset.range (d + 1),
      MvPolynomial.C (P.coeff k) * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (d - k) := rfl

lemma isHomogeneous_homogenize (d : ℕ) (P : R[X]) :
    (homogenize d P).IsHomogeneous d := by
  rw [homogenize_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk ↦ ?_
  have hk' : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h1 : (MvPolynomial.C (P.coeff k) * MvPolynomial.X (0 : Fin 2) ^ k).IsHomogeneous k := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (P.coeff k)).mul
      ((MvPolynomial.isHomogeneous_X R (0 : Fin 2)).pow k)
  have h2 : (MvPolynomial.X (1 : Fin 2) ^ (d - k) : MvPolynomial (Fin 2) R).IsHomogeneous
      (d - k) := by
    simpa using (MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow (d - k)
  simpa [Nat.add_sub_cancel' hk'] using h1.mul h2

lemma map_homogenize {S : Type*} [CommRing S] (φ : R →+* S) (d : ℕ) (P : R[X]) :
    MvPolynomial.map φ (homogenize d P) = homogenize d (P.map φ) := by
  simp [homogenize_def, map_sum, Polynomial.coeff_map]

lemma homogenize_zero (d : ℕ) : homogenize d (0 : R[X]) = 0 := by
  simp [homogenize_def]

lemma homogenize_add (d : ℕ) (P Q : R[X]) :
    homogenize d (P + Q) = homogenize d P + homogenize d Q := by
  simp only [homogenize_def, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]

lemma homogenize_smul (d : ℕ) (r : R) (P : R[X]) :
    homogenize d (r • P) = r • homogenize d P := by
  simp only [homogenize_def, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, map_mul,
    Finset.smul_sum, MvPolynomial.smul_eq_C_mul, mul_assoc]

lemma homogenize_C (c : R) : homogenize 0 (Polynomial.C c) = MvPolynomial.C c := by
  simp [homogenize_def]

lemma homogenize_X_sub_C (r : R) :
    homogenize 1 (Polynomial.X - Polynomial.C r) =
      MvPolynomial.X 0 - MvPolynomial.C r * MvPolynomial.X 1 := by
  simp [homogenize_def, Finset.sum_range_succ]
  ring

lemma eval_homogenize (d : ℕ) (P : R[X]) (v : Fin 2 → R) :
    MvPolynomial.eval v (homogenize d P) =
      ∑ k ∈ Finset.range (d + 1), P.coeff k * v 0 ^ k * v 1 ^ (d - k) := by
  simp [homogenize_def, map_sum]

lemma eval_homogenize_at_x_zero (d : ℕ) (P : R[X]) (x : R) :
    MvPolynomial.eval ![x, 0] (homogenize d P) = P.coeff d * x ^ d := by
  rw [eval_homogenize, Finset.sum_eq_single d]
  · simp
  · intro k hk hkd
    have hlt : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hkd
    have hpos : d - k ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    simp [zero_pow hpos]
  · intro hd
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self d)) hd

lemma eval_homogenize_of_ne_zero {K : Type*} [Field K] {d : ℕ} {P : K[X]}
    (hP : P.natDegree ≤ d) {x y : K} (hy : y ≠ 0) :
    MvPolynomial.eval ![x, y] (homogenize d P) = y ^ d * P.eval (x / y) := by
  rw [eval_homogenize, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_pow, show y ^ d = y ^ k * y ^ (d - k) by rw [← pow_add, Nat.add_sub_cancel' hk']]
  field_simp [hy]

lemma pullback_homogenize {d : ℕ} {P : R[X]} (hP : P.natDegree ≤ d) :
    pullback (homogenize d P) = P := by
  rw [homogenize_def, map_sum]
  simp only [map_mul, map_pow, pullback_C, pullback_X_zero, pullback_X_one, one_pow, mul_one,
    Polynomial.C_mul_X_pow_eq_monomial]
  exact (Polynomial.as_sum_range' P (d + 1) (Nat.lt_succ_of_le hP)).symm

lemma fin2_weight_one (m : Fin 2 →₀ ℕ) : (Finsupp.weight 1) m = m 0 + m 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
  simp

private lemma fin2_finsupp_eq_of_weight_eq {m : Fin 2 →₀ ℕ} {d : ℕ}
    (hm : (Finsupp.weight 1) m = d) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (d - m 0) ∧ m 0 ≤ d := by
  rw [fin2_weight_one] at hm
  refine ⟨?_, by omega⟩
  ext i
  fin_cases i <;> simp [show m 1 = d - m 0 by omega]

lemma coeff_pullback_of_isHomogeneous {d : ℕ} {g : MvPolynomial (Fin 2) R}
    (hg : g.IsHomogeneous d) (k : ℕ) :
    (pullback g).coeff k =
      if k ≤ d then g.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) else 0 := by
  have hgsum : g = ∑ m ∈ g.support, MvPolynomial.monomial m (g.coeff m) := MvPolynomial.as_sum g
  conv_lhs => rw [hgsum, map_sum]
  change (Polynomial.lcoeff R k) _ = _
  rw [map_sum]
  have hterm : ∀ m ∈ g.support,
      (Polynomial.lcoeff R k) (pullback (MvPolynomial.monomial m (g.coeff m))) =
        if m 0 = k then g.coeff m else 0 := by
    intro m _
    have hmon : MvPolynomial.monomial m (g.coeff m) =
        MvPolynomial.C (g.coeff m) * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, mul_assoc]
    have hpb : pullback (MvPolynomial.monomial m (g.coeff m)) =
        Polynomial.C (g.coeff m) * Polynomial.X ^ m 0 := by
      rw [hmon, map_mul, map_mul, map_pow, map_pow, pullback_C, pullback_X_zero, pullback_X_one,
        one_pow, mul_one]
    rw [hpb, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases h : k = m 0 <;> simp [h, eq_comm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ≤ d
  · simp only [hk, ↓reduceIte]
    let m₀ : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (d - k)
    by_cases hm₀ : m₀ ∈ g.support
    · rw [Finset.sum_eq_single m₀]
      · simp [m₀]
      · intro m hm hne
        obtain ⟨hm_eq, _⟩ := fin2_finsupp_eq_of_weight_eq (hg (MvPolynomial.mem_support_iff.1 hm))
        refine ite_eq_right fun h0 ↦ absurd ?_ hne
        rw [hm_eq, h0]
      · exact fun h ↦ absurd hm₀ h
    · have hzero : g.coeff m₀ = 0 := by simpa [MvPolynomial.mem_support_iff] using hm₀
      rw [hzero]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      obtain ⟨hm_eq, _⟩ := fin2_finsupp_eq_of_weight_eq (hg (MvPolynomial.mem_support_iff.1 hm))
      refine ite_eq_right fun h0 ↦ absurd ?_ hm₀
      have hmeq : m = m₀ := by rw [hm_eq, h0]
      rwa [← hmeq]
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    obtain ⟨_, hle⟩ := fin2_finsupp_eq_of_weight_eq (hg (MvPolynomial.mem_support_iff.1 hm))
    exact ite_eq_right fun h0 ↦ absurd (h0 ▸ hle) hk

lemma natDegree_pullback_le {d : ℕ} {g : MvPolynomial (Fin 2) R}
    (hg : g.IsHomogeneous d) :
    (pullback g).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [coeff_pullback_of_isHomogeneous hg k, ite_eq_right (by omega)]

/-- Remark 1 (`rem:restrUni` item 1): for a binary form `g` of degree `d` and `p : ℕ`,
$\deg(\iota^{*d} g) \le p$ iff all coefficients $c_k$ ($p < k \le d$) vanish. -/
lemma natDegree_pullback_le_iff_coeff_eq_zero {d p : ℕ} {g : MvPolynomial (Fin 2) R}
    (hg : g.IsHomogeneous d) :
    (pullback g).natDegree ≤ p ↔
      ∀ k, p < k → k ≤ d → g.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) = 0 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h k hpk hkd
    have hk := h k hpk
    rwa [coeff_pullback_of_isHomogeneous hg k, ite_eq_left hkd] at hk
  · intro h k hpk
    rw [coeff_pullback_of_isHomogeneous hg k]
    split_ifs with hkd
    · exact h k hpk hkd
    · rfl

lemma homogenize_pullback {d : ℕ} {g : MvPolynomial (Fin 2) R} (hg : g.IsHomogeneous d) :
    homogenize d (pullback g) = g := by
  ext m
  rw [homogenize_def, MvPolynomial.coeff_sum]
  have hcoeff : ∀ k ∈ Finset.range (d + 1),
      (MvPolynomial.C ((pullback g).coeff k) * MvPolynomial.X (0 : Fin 2) ^ k *
        MvPolynomial.X (1 : Fin 2) ^ (d - k)).coeff m =
        if m = Finsupp.single 0 k + Finsupp.single 1 (d - k) then
          (pullback g).coeff k
        else 0 := by
    intro k _
    have hmon : MvPolynomial.C ((pullback g).coeff k) * MvPolynomial.X (0 : Fin 2) ^ k *
        MvPolynomial.X (1 : Fin 2) ^ (d - k) =
        MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 (d - k))
          ((pullback g).coeff k) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, mul_assoc]
      simp
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases h : m = Finsupp.single 0 k + Finsupp.single 1 (d - k) <;> simp [h, eq_comm]
  rw [Finset.sum_congr rfl hcoeff]
  by_cases hdeg : (Finsupp.weight 1) m = d
  · obtain ⟨hm_eq, hm0⟩ := fin2_finsupp_eq_of_weight_eq hdeg
    rw [Finset.sum_eq_single (m 0)]
    · rw [ite_eq_left hm_eq, coeff_pullback_of_isHomogeneous hg (m 0), ite_eq_left hm0, ← hm_eq]
    · intro k _ hkm
      refine ite_eq_right fun heq ↦ absurd ?_ hkm
      have h0 := congrFun (congrArg DFunLike.coe heq) 0
      simpa using h0.symm
    · intro hnot
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hm0)) hnot
  · have hgm : g.coeff m = 0 := by
      by_contra hne
      exact hdeg (hg hne)
    rw [hgm]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine ite_eq_right fun heq ↦ absurd ?_ hdeg
    rw [heq, fin2_weight_one]
    simp [Nat.add_sub_cancel' hkd]

lemma pullback_injective_on_homogeneous {d : ℕ} {g₁ g₂ : MvPolynomial (Fin 2) R}
    (hg₁ : g₁.IsHomogeneous d) (hg₂ : g₂.IsHomogeneous d)
    (heq : pullback g₁ = pullback g₂) : g₁ = g₂ := by
  rw [← homogenize_pullback hg₁, ← homogenize_pullback hg₂, heq]

lemma homogenize_mul {d₁ d₂ : ℕ} {P Q : R[X]} (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂) :
    homogenize (d₁ + d₂) (P * Q) = homogenize d₁ P * homogenize d₂ Q := by
  have hPQ : (P * Q).natDegree ≤ d₁ + d₂ :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP hQ)
  refine pullback_injective_on_homogeneous (isHomogeneous_homogenize (d₁ + d₂) (P * Q))
    ((isHomogeneous_homogenize d₁ P).mul (isHomogeneous_homogenize d₂ Q)) ?_
  rw [pullback_homogenize hPQ, map_mul, pullback_homogenize hP, pullback_homogenize hQ]

lemma homogenize_pow {d k : ℕ} {P : R[X]} (hP : P.natDegree ≤ d) :
    homogenize (k * d) (P ^ k) = homogenize d P ^ k := by
  induction k with
  | zero => simp [homogenize_def]
  | succ n ih =>
    rw [Nat.succ_mul, pow_succ, pow_succ, homogenize_mul
      (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left n hP)) hP, ih]

/-- Definition `def:pullback`: the $R$-linear isomorphism
$\iota^{*d} : R[x, y]_d \simeq R[x]_{\le d}$ whose inverse is the homogenization $H^d$. -/
noncomputable def pullbackEquiv (d : ℕ) :
    BinaryForm R d ≃ₗ[R] PolyLe R d where
  toFun g := ⟨pullback g.1, mem_polyLe_iff.2 (natDegree_pullback_le g.2)⟩
  invFun P := ⟨homogenize d P.1, isHomogeneous_homogenize d P.1⟩
  map_add' g₁ g₂ := Subtype.ext (map_add pullback g₁.1 g₂.1)
  map_smul' r g := Subtype.ext (by
    change pullback (r • g.1) = r • pullback g.1
    rw [MvPolynomial.smul_eq_C_mul, map_mul, pullback_C, Polynomial.smul_eq_C_mul])
  left_inv g := Subtype.ext (homogenize_pullback g.2)
  right_inv P := Subtype.ext (pullback_homogenize (mem_polyLe_iff.1 P.2))

@[simp]
lemma pullbackEquiv_apply (d : ℕ) (g : BinaryForm R d) :
    (pullbackEquiv d g : R[X]) = pullback g.1 := rfl

@[simp]
lemma pullbackEquiv_symm_apply (d : ℕ) (P : PolyLe R d) :
    ((pullbackEquiv d).symm P : MvPolynomial (Fin 2) R) = homogenize d P.1 := rfl

/-- Remark 1 (`rem:restrUni` item 3): pull-back and homogenization fail to be mutual inverses
when performed with respect to different degrees, illustrated by $g(x, y) = x^2 y + x y^2 + y^3$. -/
lemma remark_restrUni_degree_mismatch :
    let g : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 1 ^ 3
    g.IsHomogeneous 3 ∧
      pullback g = Polynomial.X ^ 2 + Polynomial.X + 1 ∧
      homogenize 2 (pullback g) ≠ g := by
  intro g
  have hg : g.IsHomogeneous 3 := by
    have hx : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℝ 0
    have hy : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℝ 1
    exact ((hx.pow 2 |>.mul hy).add (hx.mul (hy.pow 2))).add (hy.pow 3)
  have hpb : pullback g = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    simp [g]
  refine ⟨hg, hpb, ?_⟩
  intro heq
  have h02 := congrArg (MvPolynomial.eval ![0, 2]) heq
  rw [hpb] at h02
  simp [g, homogenize_def, Finset.sum_range_succ] at h02

/-! ### Generalized pull-backs, homogenizations, and $A^{*d}$ (`def:pullbackgen`,
`lemma:pullback`) -/

/-- The right-composition algebra endomorphism $R_A : R[x, y] \to R[x, y]$ induced by a
$2 \times 2$ matrix $A$, sending $g(x, y)$ to $g(a_{11} x + a_{12} y, a_{21} x + a_{22} y)$. -/
noncomputable def rightComp (A : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval
    ![MvPolynomial.C (A 0 0) * MvPolynomial.X 0 + MvPolynomial.C (A 0 1) * MvPolynomial.X 1,
      MvPolynomial.C (A 1 0) * MvPolynomial.X 0 + MvPolynomial.C (A 1 1) * MvPolynomial.X 1]

lemma rightComp_C (A : Matrix (Fin 2) (Fin 2) R) (c : R) :
    rightComp A (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [rightComp]

lemma rightComp_X_zero (A : Matrix (Fin 2) (Fin 2) R) :
    rightComp A (MvPolynomial.X 0) =
      MvPolynomial.C (A 0 0) * MvPolynomial.X 0 + MvPolynomial.C (A 0 1) * MvPolynomial.X 1 := by
  simp [rightComp]

lemma rightComp_X_one (A : Matrix (Fin 2) (Fin 2) R) :
    rightComp A (MvPolynomial.X 1) =
      MvPolynomial.C (A 1 0) * MvPolynomial.X 0 + MvPolynomial.C (A 1 1) * MvPolynomial.X 1 := by
  simp [rightComp]

lemma eval_rightComp (A : Matrix (Fin 2) (Fin 2) R) (g : MvPolynomial (Fin 2) R) (v : Fin 2 → R) :
    MvPolynomial.eval v (rightComp A g) = MvPolynomial.eval (A *ᵥ v) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;>
      simp [hp, rightComp_X_zero, rightComp_X_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma isHomogeneous_rightComp (A : Matrix (Fin 2) (Fin 2) R) {d : ℕ}
    {g : MvPolynomial (Fin 2) R} (hg : g.IsHomogeneous d) :
    (rightComp A g).IsHomogeneous d := by
  have hgsum : g = ∑ m ∈ g.support, MvPolynomial.monomial m (g.coeff m) := MvPolynomial.as_sum g
  rw [hgsum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hm1 : m 0 + m 1 = d := by
    have h := hg (MvPolynomial.mem_support_iff.1 hm)
    rwa [fin2_weight_one] at h
  have hmon : MvPolynomial.monomial m (g.coeff m) =
      MvPolynomial.C (g.coeff m) * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two, mul_assoc]
  rw [hmon, map_mul, map_mul, map_pow, map_pow, rightComp_C]
  have hcx : ∀ (c : R) (i : Fin 2),
      (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin 2) R).IsHomogeneous 1 := fun c i ↦ by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul (MvPolynomial.isHomogeneous_X R i)
  have hx0 : (rightComp A (MvPolynomial.X 0)).IsHomogeneous 1 := by
    rw [rightComp_X_zero]
    exact (hcx (A 0 0) 0).add (hcx (A 0 1) 1)
  have hx1 : (rightComp A (MvPolynomial.X 1)).IsHomogeneous 1 := by
    rw [rightComp_X_one]
    exact (hcx (A 1 0) 0).add (hcx (A 1 1) 1)
  have h01 := ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff m)).mul (hx0.pow (m 0))).mul
    (hx1.pow (m 1))
  simpa [hm1] using h01

lemma rightComp_one (g : MvPolynomial (Fin 2) R) :
    rightComp (1 : Matrix (Fin 2) (Fin 2) R) g = g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp, rightComp_X_zero, rightComp_X_one]

lemma rightComp_mul (A B : Matrix (Fin 2) (Fin 2) R) (g : MvPolynomial (Fin 2) R) :
    rightComp (A * B) g = rightComp B (rightComp A g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases i
    · change rightComp (A * B) (MvPolynomial.X 0) =
        rightComp B (rightComp A (MvPolynomial.X 0))
      simp only [rightComp_X_zero, map_add, map_mul, rightComp_C, rightComp_X_one,
        Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · change rightComp (A * B) (MvPolynomial.X 1) =
        rightComp B (rightComp A (MvPolynomial.X 1))
      simp only [rightComp_X_one, map_add, map_mul, rightComp_C, rightComp_X_zero,
        Matrix.mul_apply, Fin.sum_univ_two]
      ring

lemma map_rightComp {S : Type*} [CommRing S] (φ : R →+* S) (A : Matrix (Fin 2) (Fin 2) R)
    (g : MvPolynomial (Fin 2) R) :
    MvPolynomial.map φ (rightComp A g) = rightComp (φ.mapMatrix A) (MvPolynomial.map φ g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp, rightComp_X_zero, rightComp_X_one]

/-- Generalized pull-back $\iota_A^* : R[x, y] \to R[x]$, $g \mapsto \iota^*(R_A g)$. -/
noncomputable def pullbackA (A : Matrix (Fin 2) (Fin 2) R) : MvPolynomial (Fin 2) R →+* R[X] :=
  pullback.comp (rightComp A).toRingHom

lemma pullbackA_def (A : Matrix (Fin 2) (Fin 2) R) (g : MvPolynomial (Fin 2) R) :
    pullbackA A g = pullback (rightComp A g) := rfl

lemma eval_pullbackA (A : Matrix (Fin 2) (Fin 2) R) (g : MvPolynomial (Fin 2) R) (x : R) :
    (pullbackA A g).eval x = MvPolynomial.eval (A *ᵥ ![x, 1]) g := by
  rw [pullbackA_def, eval_pullback, eval_rightComp]

/-- Generalized homogenization $H_A^d : R[x] \to R[x, y]_d$ for $A \in \mathrm{GL}(2, R)$,
given by $H_A^d = R_{A^{-1}} \circ H^d$. -/
noncomputable def homogenizeA (A : GL (Fin 2) R) (d : ℕ) (P : R[X]) : MvPolynomial (Fin 2) R :=
  rightComp A⁻¹.1 (homogenize d P)

lemma homogenizeA_def (A : GL (Fin 2) R) (d : ℕ) (P : R[X]) :
    homogenizeA A d P = rightComp A⁻¹.1 (homogenize d P) := rfl

lemma isHomogeneous_homogenizeA (A : GL (Fin 2) R) (d : ℕ) (P : R[X]) :
    (homogenizeA A d P).IsHomogeneous d :=
  isHomogeneous_rightComp A⁻¹.1 (isHomogeneous_homogenize d P)

/-- Definition `def:pullbackgen`: the $R$-linear isomorphism
$\iota_A^{*d} : R[x, y]_d \simeq R[x]_{\le d}$ with inverse $H_A^d$. -/
noncomputable def pullbackAEquiv (A : GL (Fin 2) R) (d : ℕ) :
    BinaryForm R d ≃ₗ[R] PolyLe R d where
  toFun g := ⟨pullbackA A.1 g.1,
    mem_polyLe_iff.2 (natDegree_pullback_le (isHomogeneous_rightComp A.1 g.2))⟩
  invFun P := ⟨homogenizeA A d P.1, isHomogeneous_homogenizeA A d P.1⟩
  map_add' g₁ g₂ := Subtype.ext (map_add (pullbackA A.1) g₁.1 g₂.1)
  map_smul' r g := Subtype.ext (by
    change pullback (rightComp A.1 (r • g.1)) = r • pullback (rightComp A.1 g.1)
    rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, pullback_C, Polynomial.smul_eq_C_mul])
  left_inv g := Subtype.ext (by
    change rightComp A⁻¹.1 (homogenize d (pullback (rightComp A.1 g.1))) = g.1
    rw [homogenize_pullback (isHomogeneous_rightComp A.1 g.2), ← rightComp_mul]
    simp [rightComp_one])
  right_inv P := Subtype.ext (by
    change pullback (rightComp A.1 (rightComp A⁻¹.1 (homogenize d P.1))) = P.1
    rw [← rightComp_mul]
    simpa [rightComp_one] using pullback_homogenize (mem_polyLe_iff.1 P.2))

/-- Lemma `lemma:pullback`: for every $d \in \mathbb{N}$ and $A, B \in \mathrm{GL}(2, R)$,
$\iota_A^{*d} \circ H_B^d = \iota^{*d} \circ R_{B^{-1} A} \circ H^d$. -/
lemma pullbackA_homogenizeA (A B : GL (Fin 2) R) (d : ℕ) (P : R[X]) :
    pullbackA A.1 (homogenizeA B d P) =
      pullback (rightComp (B⁻¹ * A).1 (homogenize d P)) := by
  rw [pullbackA_def, homogenizeA_def, ← rightComp_mul]
  rfl

/-- Definition `def:pullbackgen`: the action $A^{*d} : R[x] \to R[x]$ of a $2 \times 2$ matrix
$A$ on univariate polynomials of degree at most $d$, defined by
$A^{*d} P = \iota_A^{*d}(H^d(P))$. -/
noncomputable def actPoly (A : Matrix (Fin 2) (Fin 2) R) (d : ℕ) (P : R[X]) : R[X] :=
  pullbackA A (homogenize d P)

lemma actPoly_def (A : Matrix (Fin 2) (Fin 2) R) (d : ℕ) (P : R[X]) :
    actPoly A d P = pullbackA A (homogenize d P) := rfl

/-- Explicit expansion formula for $A^{*d} P$ (`preliminaries.tex`, Remark after
`def:pullbackgen`). -/
lemma actPoly_eq_sum (A : Matrix (Fin 2) (Fin 2) R) (d : ℕ) (P : R[X]) :
    actPoly A d P =
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.C (P.coeff k) *
          (Polynomial.C (A 0 0) * Polynomial.X + Polynomial.C (A 0 1)) ^ k *
          (Polynomial.C (A 1 0) * Polynomial.X + Polynomial.C (A 1 1)) ^ (d - k) := by
  rw [actPoly_def, pullbackA_def, homogenize_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [rightComp_X_zero, rightComp_X_one]

lemma eval_actPoly_of_ne_zero {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) {d : ℕ}
    {P : K[X]} (hP : P.natDegree ≤ d) {x : K} (hx : A 1 0 * x + A 1 1 ≠ 0) :
    (actPoly A d P).eval x =
      (A 1 0 * x + A 1 1) ^ d * P.eval ((A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1)) := by
  rw [actPoly_def, eval_pullbackA]
  have hvec : A *ᵥ ![x, 1] = ![A 0 0 * x + A 0 1, A 1 0 * x + A 1 1] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hvec, eval_homogenize_of_ne_zero hP hx]

lemma natDegree_actPoly_le (A : Matrix (Fin 2) (Fin 2) R) (d : ℕ) (P : R[X]) :
    (actPoly A d P).natDegree ≤ d :=
  natDegree_pullback_le (isHomogeneous_rightComp A (isHomogeneous_homogenize d P))

lemma homogenize_actPoly (A : Matrix (Fin 2) (Fin 2) R) (d : ℕ) (P : R[X]) :
    homogenize d (actPoly A d P) = rightComp A (homogenize d P) :=
  homogenize_pullback (isHomogeneous_rightComp A (isHomogeneous_homogenize d P))

lemma coeff_actPoly_top (A : Matrix (Fin 2) (Fin 2) R) (d : ℕ) (P : R[X]) :
    (actPoly A d P).coeff d = MvPolynomial.eval ![A 0 0, A 1 0] (homogenize d P) := by
  have h1 := eval_homogenize_at_x_zero d (actPoly A d P) 1
  rw [one_pow, mul_one, homogenize_actPoly, eval_rightComp] at h1
  have hvec : A *ᵥ (![1, 0] : Fin 2 → R) = ![A 0 0, A 1 0] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hvec] at h1
  exact h1.symm

lemma actPoly_one {d : ℕ} {P : R[X]} (hP : P.natDegree ≤ d) :
    actPoly (1 : Matrix (Fin 2) (Fin 2) R) d P = P := by
  rw [actPoly_def, pullbackA_def, rightComp_one, pullback_homogenize hP]

lemma actPoly_mul (A B : Matrix (Fin 2) (Fin 2) R) (d : ℕ) (P : R[X]) :
    actPoly B d (actPoly A d P) = actPoly (A * B) d P := by
  rw [actPoly_def, pullbackA_def, homogenize_actPoly, ← rightComp_mul, actPoly_def, pullbackA_def]

lemma map_actPoly {S : Type*} [CommRing S] (φ : R →+* S) (A : Matrix (Fin 2) (Fin 2) R)
    (d : ℕ) (P : R[X]) :
    (actPoly A d P).map φ = actPoly (φ.mapMatrix A) d (P.map φ) := by
  rw [actPoly_def, pullbackA_def, map_pullback, map_rightComp, map_homogenize,
    actPoly_def, pullbackA_def]

lemma actPoly_mul_poly (A : Matrix (Fin 2) (Fin 2) R) {d₁ d₂ : ℕ} {P Q : R[X]}
    (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂) :
    actPoly A (d₁ + d₂) (P * Q) = actPoly A d₁ P * actPoly A d₂ Q := by
  rw [actPoly_def, homogenize_mul hP hQ, map_mul, actPoly_def, actPoly_def]

end RingOperators

end Papers.arxiv_2411_13300
