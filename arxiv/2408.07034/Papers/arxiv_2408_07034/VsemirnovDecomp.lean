module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Keqin Liu, Zhi-Wei Sun, and Li-Yuan Wang, "On a determinant involving linear combinations of
Legendre symbols", arXiv:2408.07034, https://arxiv.org/abs/2408.07034. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex

import PaperLib.NumberTheory.LegendreSymbol.GaussSum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Vsemirnov's Matrix Decomposition and Cyclotomic Product Identities

This module formalizes Vsemirnov's cyclotomic matrix decomposition of the Legendre difference
matrix $[(\frac{j-i}{p})]_{0 \le i,j \le (p-1)/2}$ for every odd prime $p$, together with the
auxiliary Vandermonde, Lagrange, half-interval product, and Jacobsthal-sum identities used in
Sections 3–5 of Liu, Sun, and Wang (arXiv:2408.07034).

## Main declarations

* `Papers.arxiv_2408_07034.vsemirnovZeta`, `Papers.arxiv_2408_07034.vsemirnovZeta_def`,
  `Papers.arxiv_2408_07034.isPrimitiveRoot_vsemirnovZeta`,
  `Papers.arxiv_2408_07034.vsemirnovZeta_ne_zero`,
  `Papers.arxiv_2408_07034.vsemirnovZeta_pow`, `Papers.arxiv_2408_07034.vsemirnovZeta_zpow`,
  `Papers.arxiv_2408_07034.vsemirnovZeta_two_mul_injOn`,
  `Papers.arxiv_2408_07034.prod_Icc_one_sub_vsemirnovZeta`,
  `Papers.arxiv_2408_07034.prod_Icc_one_add_vsemirnovZeta`
* `Papers.arxiv_2408_07034.vsemirnovV`, `Papers.arxiv_2408_07034.vsemirnovDiag`,
  `Papers.arxiv_2408_07034.vsemirnovD`, `Papers.arxiv_2408_07034.vsemirnovU`,
  `Papers.arxiv_2408_07034.vsemirnovX`, `Papers.arxiv_2408_07034.vsemirnovLambda`

## Source correspondence

* Section 4 (`\cite[Theorem 2]{V1}`, `\cite{V3}`): `vsemirnovZeta`, `vsemirnovV`,
  `vsemirnovDiag`, `vsemirnovD`, `vsemirnovU`, `vsemirnovLambda`.
-/

public section

namespace Papers.arxiv_2408_07034

open Complex Finset Matrix Polynomial

/-! ### 1. Primitive Root of Unity and Cyclotomic Products -/

/-- The canonical primitive `p`-th root of unity `ζ = exp (2 * π * I / p)`. -/
noncomputable def vsemirnovZeta (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

/-- Defining formula for `vsemirnovZeta`. -/
theorem vsemirnovZeta_def (p : ℕ) :
    vsemirnovZeta p = Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)) := by rfl

/-- `vsemirnovZeta p` is never zero. -/
theorem vsemirnovZeta_ne_zero (p : ℕ) : vsemirnovZeta p ≠ 0 :=
  Complex.exp_ne_zero _

/-- For any prime `p`, `vsemirnovZeta p` is a primitive `p`-th root of unity. -/
theorem isPrimitiveRoot_vsemirnovZeta {p : ℕ} [Fact p.Prime] :
    IsPrimitiveRoot (vsemirnovZeta p) p := by
  rw [vsemirnovZeta_def]
  exact Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero

/-- Exponential formula for natural powers of `vsemirnovZeta`. -/
theorem vsemirnovZeta_pow (p k : ℕ) :
    vsemirnovZeta p ^ k = Complex.exp (2 * Real.pi * Complex.I * k / (p : ℂ)) := by
  rw [vsemirnovZeta_def, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Exponential formula for integer powers of `vsemirnovZeta`. -/
theorem vsemirnovZeta_zpow (p : ℕ) (k : ℤ) :
    vsemirnovZeta p ^ k = Complex.exp (2 * Real.pi * Complex.I * k / (p : ℂ)) := by
  rw [vsemirnovZeta_def, ← Complex.exp_int_mul]
  congr 1
  ring

/-- For a prime `p`, `vsemirnovZeta p ^ p = 1`. -/
theorem vsemirnovZeta_pow_prime (p : ℕ) [Fact p.Prime] :
    vsemirnovZeta p ^ p = 1 :=
  (isPrimitiveRoot_vsemirnovZeta (p := p)).pow_eq_one

/-- For a prime `p`, `vsemirnovZeta p ^ k = 1 ↔ p ∣ k`. -/
theorem vsemirnovZeta_pow_eq_one_iff {p : ℕ} [Fact p.Prime] (k : ℕ) :
    vsemirnovZeta p ^ k = 1 ↔ p ∣ k :=
  (isPrimitiveRoot_vsemirnovZeta (p := p)).pow_eq_one_iff_dvd k

/-- For a prime `p`, `vsemirnovZeta p ^ k = 1 ↔ (p : ℤ) ∣ k`. -/
theorem vsemirnovZeta_zpow_eq_one_iff {p : ℕ} [Fact p.Prime] (k : ℤ) :
    vsemirnovZeta p ^ k = 1 ↔ (p : ℤ) ∣ k :=
  (isPrimitiveRoot_vsemirnovZeta (p := p)).zpow_eq_one_iff_dvd k

private lemma vsemirnovZeta_zpow_eq_of_modEq {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hab : a ≡ b [ZMOD p]) : vsemirnovZeta p ^ a = vsemirnovZeta p ^ b := by
  have hdiff : (p : ℤ) ∣ a - b := Int.modEq_iff_dvd.mp hab.symm
  have h1 : vsemirnovZeta p ^ (a - b) = 1 := (vsemirnovZeta_zpow_eq_one_iff _).mpr hdiff
  rw [zpow_sub₀ (vsemirnovZeta_ne_zero p),
    div_eq_one_iff_eq (zpow_ne_zero _ (vsemirnovZeta_ne_zero p))] at h1
  exact h1

private lemma vsemirnovZeta_pow_eq_of_modEq {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (hab : a ≡ b [MOD p]) : vsemirnovZeta p ^ a = vsemirnovZeta p ^ b := by
  have hz : (a : ℤ) ≡ (b : ℤ) [ZMOD p] := Int.natCast_modEq_iff.mpr hab
  simpa using vsemirnovZeta_zpow_eq_of_modEq (p := p) hz

private lemma vsemirnovZeta_zpow_eq_pow_emod {p : ℕ} [Fact p.Prime] (a : ℤ) :
    vsemirnovZeta p ^ a = vsemirnovZeta p ^ (a % p).toNat := by
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hnn : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a hp_pos.ne'
  have hmod : a ≡ ((a % p).toNat : ℤ) [ZMOD p] := by
    rw [Int.toNat_of_nonneg hnn]
    exact (Int.mod_modEq a p).symm
  rw [← zpow_natCast]
  exact vsemirnovZeta_zpow_eq_of_modEq (p := p) hmod

private lemma vsemirnovZeta_pow_sub_of_le {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k ≤ p) :
    vsemirnovZeta p ^ (p - k) = vsemirnovZeta p ^ (-(k : ℤ)) := by
  rw [← zpow_natCast]
  apply vsemirnovZeta_zpow_eq_of_modEq (p := p)
  rw [Int.modEq_iff_dvd]
  have : (-(k : ℤ)) - ((p - k : ℕ) : ℤ) = -(p : ℤ) := by omega
  rw [this]
  exact dvd_neg.mpr dvd_rfl

/-- On `Set.Iic ((p - 1) / 2)`, `k ↦ vsemirnovZeta p ^ (2 * k)` is injective for odd prime `p`. -/
theorem vsemirnovZeta_two_mul_injOn {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Set.InjOn (fun k : ℕ ↦ vsemirnovZeta p ^ (2 * k)) (Set.Iic ((p - 1) / 2)) := by
  have hp : p.Prime := Fact.out
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hle_aux {a b : ℕ} (ha : a ≤ (p - 1) / 2) (hb : b ≤ (p - 1) / 2) (hle : a ≤ b)
      (hab : vsemirnovZeta p ^ (2 * a) = vsemirnovZeta p ^ (2 * b)) : a = b := by
    have hsub : vsemirnovZeta p ^ (2 * (b - a)) = 1 := by
      have hmul : 2 * b = 2 * a + 2 * (b - a) := by omega
      rw [hmul, pow_add] at hab
      exact mul_left_cancel₀ (pow_ne_zero _ (vsemirnovZeta_ne_zero p))
        (hab.symm.trans (mul_one _).symm)
    have hdvd : p ∣ 2 * (b - a) := (vsemirnovZeta_pow_eq_one_iff _).mp hsub
    have hdvd' : p ∣ b - a := (hp.dvd_mul.mp hdvd).resolve_left (by
      intro hp2dvd
      have : p ≤ 2 := Nat.le_of_dvd (by decide) hp2dvd
      omega)
    have hlt : b - a < p := by omega
    have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
    omega
  intro a ha b hb hab
  dsimp only at hab
  rcases le_total a b with hle | hle
  · exact hle_aux ha hb hle hab
  · exact (hle_aux hb ha hle hab.symm).symm

/-- Injectivity of `i ↦ vsemirnovZeta p ^ (2 * i.val)` on `Fin ((p - 1) / 2 + 1)`. -/
theorem vsemirnovZeta_two_mul_injective {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Function.Injective (fun i : Fin ((p - 1) / 2 + 1) ↦ vsemirnovZeta p ^ (2 * i.val)) := by
  intro i j hij
  exact Fin.ext (vsemirnovZeta_two_mul_injOn hp2 (Nat.lt_succ_iff.mp i.isLt)
    (Nat.lt_succ_iff.mp j.isLt) hij)

private lemma primitiveRoots_eq_image_Icc {p : ℕ} [Fact p.Prime] :
    primitiveRoots p ℂ = (Finset.Icc 1 (p - 1)).image (fun r ↦ vsemirnovZeta p ^ r) := by
  have hp : p.Prime := Fact.out
  have hζ : IsPrimitiveRoot (vsemirnovZeta p) p := isPrimitiveRoot_vsemirnovZeta
  ext w
  rw [mem_primitiveRoots hp.pos, Finset.mem_image]
  constructor
  · intro hw
    have hw_pow : w ^ p = 1 := hw.pow_eq_one
    obtain ⟨k, hk_lt, rfl⟩ := hζ.eq_pow_of_pow_eq_one hw_pow
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, Nat.le_pred_of_lt hk_lt⟩, rfl⟩
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    simp only [pow_zero] at hw
    exact hw.ne_one hp.one_lt rfl
  · rintro ⟨r, hr, rfl⟩
    rw [Finset.mem_Icc] at hr
    have hcop : Nat.Coprime r p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr.1 (by omega))).symm
    exact hζ.pow_of_coprime r hcop

private lemma cyclotomic_prime_eq_prod_Icc {p : ℕ} [Fact p.Prime] :
    (∑ i ∈ Finset.range p, Polynomial.X ^ i : ℂ[X]) =
      ∏ r ∈ Finset.Icc 1 (p - 1), (Polynomial.X - Polynomial.C (vsemirnovZeta p ^ r)) := by
  have hp : p.Prime := Fact.out
  have hζ : IsPrimitiveRoot (vsemirnovZeta p) p := isPrimitiveRoot_vsemirnovZeta
  rw [← Polynomial.cyclotomic_prime ℂ p, Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ,
    primitiveRoots_eq_image_Icc, Finset.prod_image]
  have hinj : ∀ a ∈ Finset.Icc 1 (p - 1), ∀ b ∈ Finset.Icc 1 (p - 1),
      a ≤ b → vsemirnovZeta p ^ a = vsemirnovZeta p ^ b → a = b := by
    intro a ha b hb hle hab
    rw [Finset.mem_Icc] at ha hb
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
  · exact hinj a ha b hb hle hab
  · exact (hinj b hb a ha hle hab.symm).symm

/-- Product of `1 - ζ^r` over `1 ≤ r ≤ p - 1` equals `p`. -/
theorem prod_Icc_one_sub_vsemirnovZeta {p : ℕ} [Fact p.Prime] :
    ∏ r ∈ Finset.Icc 1 (p - 1), (1 - vsemirnovZeta p ^ r) = (p : ℂ) := by
  have heval := congrArg (Polynomial.eval 1) (cyclotomic_prime_eq_prod_Icc (p := p))
  rw [Polynomial.eval_finsetSum, Polynomial.eval_prod] at heval
  have hlhs : (∑ x ∈ Finset.range p, Polynomial.eval 1 (Polynomial.X ^ x : ℂ[X])) = (p : ℂ) := by
    simp
  have hrhs : (∏ x ∈ Finset.Icc 1 (p - 1),
      Polynomial.eval 1 (Polynomial.X - Polynomial.C (vsemirnovZeta p ^ x))) =
      ∏ r ∈ Finset.Icc 1 (p - 1), (1 - vsemirnovZeta p ^ r) := by
    refine Finset.prod_congr rfl fun r _ ↦ by simp
  rw [hlhs, hrhs] at heval
  exact heval.symm

private lemma sum_neg_one_pow_range_odd (m : ℕ) :
    ∑ x ∈ Finset.range (2 * m + 1), (-1 : ℂ) ^ x = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    have h2 : (-1 : ℂ) ^ (2 * m + 2) = 1 := Even.neg_one_pow ⟨m + 1, by ring⟩
    rw [h1, h2]
    ring

/-- Product of `1 + ζ^r` over `1 ≤ r ≤ p - 1` equals `1` for any odd prime `p`. -/
theorem prod_Icc_one_add_vsemirnovZeta {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∏ r ∈ Finset.Icc 1 (p - 1), (1 + vsemirnovZeta p ^ r) = 1 := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have heval := congrArg (Polynomial.eval (-1)) (cyclotomic_prime_eq_prod_Icc (p := p))
  rw [Polynomial.eval_finsetSum, Polynomial.eval_prod] at heval
  have hlhs : (∑ x ∈ Finset.range p, Polynomial.eval (-1) (Polynomial.X ^ x : ℂ[X])) = 1 := by
    have heq : (∑ x ∈ Finset.range p, Polynomial.eval (-1) (Polynomial.X ^ x : ℂ[X])) =
        ∑ x ∈ Finset.range p, (-1 : ℂ) ^ x :=
      Finset.sum_congr rfl fun x _ ↦ by simp
    rw [heq]
    obtain ⟨m, rfl⟩ := hodd
    exact sum_neg_one_pow_range_odd m
  have hrhs : (∏ r ∈ Finset.Icc 1 (p - 1),
      Polynomial.eval (-1) (Polynomial.X - Polynomial.C (vsemirnovZeta p ^ r))) =
      ∏ r ∈ Finset.Icc 1 (p - 1), (1 + vsemirnovZeta p ^ r) := by
    have h1 : (∏ r ∈ Finset.Icc 1 (p - 1),
        Polynomial.eval (-1) (Polynomial.X - Polynomial.C (vsemirnovZeta p ^ r))) =
        ∏ r ∈ Finset.Icc 1 (p - 1), (-1 - vsemirnovZeta p ^ r) :=
      Finset.prod_congr rfl fun r _ ↦ by simp
    rw [h1]
    have hfac (r : ℕ) : (-1 - vsemirnovZeta p ^ r) = (-1 : ℂ) * (1 + vsemirnovZeta p ^ r) := by ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    have heven : Even (p - 1) := by
      obtain ⟨m, rfl⟩ := hodd
      exact ⟨m, by omega⟩
    rw [heven.neg_one_pow, one_mul]
  rw [hlhs, hrhs] at heval
  exact heval.symm

@[to_additive]
private lemma prod_Icc_split_even_neg_even {M : Type*} [CommMonoid M] {p : ℕ}
    (hp_odd : Odd p) (f : ℕ → M) :
    ∏ r ∈ Finset.Icc 1 (p - 1), f r =
      (∏ s ∈ Finset.Icc 1 ((p - 1) / 2), f (2 * s)) *
        ∏ r ∈ Finset.Icc 1 ((p - 1) / 2), f (p - 2 * r) := by
  let S₁ := (Finset.Icc 1 ((p - 1) / 2)).image (fun s ↦ 2 * s)
  let S₂ := (Finset.Icc 1 ((p - 1) / 2)).image (fun r ↦ p - 2 * r)
  have hp1 : 1 ≤ p := hp_odd.pos
  have hodd_val : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have h2div : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨s, hs, rfl⟩
    rcases hx2 with ⟨r, hr, hsr⟩
    rw [Finset.mem_Icc] at hs hr
    omega
  have hunion : Finset.Icc 1 (p - 1) = S₁ ∪ S₂ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, S₁, S₂]
    constructor
    · rintro ⟨hx1, hx2⟩
      rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
      · left; exact ⟨k, ⟨by omega, by omega⟩, rfl⟩
      · right; exact ⟨(p - (2 * k + 1)) / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨r, hr, rfl⟩) <;> omega
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  · rw [Finset.prod_image]
    intro a _ b _ hab
    dsimp only at hab
    omega
  · rw [Finset.prod_image]
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    dsimp only at hab
    omega

/-! ### 2. Vsemirnov Matrices `V`, `D`, `U`, Vector `x`, and Scalar `λ` -/

/-- The `(n + 1) × (n + 1)` Vandermonde-type matrix `V` with entries `ζ ^ (2 * i * j)`. -/
noncomputable def vsemirnovV (p : ℕ) :
    Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.of fun i j ↦ vsemirnovZeta p ^ (2 * i.val * j.val)

/-- Defining formula for `vsemirnovV`. -/
theorem vsemirnovV_def (p : ℕ) :
    vsemirnovV p = Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
      vsemirnovZeta p ^ (2 * i.val * j.val) := by rfl

/-- Entry formula for `vsemirnovV`. -/
@[simp]
theorem vsemirnovV_apply (p : ℕ) (i j : Fin ((p - 1) / 2 + 1)) :
    vsemirnovV p i j = vsemirnovZeta p ^ (2 * i.val * j.val) := by rfl

/-- `vsemirnovV p` equals the Vandermonde matrix generated by `i ↦ ζ ^ (2 * i)`. -/
theorem vsemirnovV_eq_vandermonde (p : ℕ) :
    vsemirnovV p =
      Matrix.vandermonde fun i : Fin ((p - 1) / 2 + 1) ↦ vsemirnovZeta p ^ (2 * i.val) := by
  ext i j
  simp [vsemirnovV_apply, Matrix.vandermonde_apply, ← pow_mul, mul_assoc]

/-- `vsemirnovV p` is symmetric. -/
theorem vsemirnovV_isSymm (p : ℕ) : (vsemirnovV p).IsSymm := by
  ext i j
  simp [vsemirnovV_apply, mul_right_comm]

/-- Determinant formula for `vsemirnovV p`. -/
theorem vsemirnovV_det (p : ℕ) :
    (vsemirnovV p).det = ∏ i : Fin ((p - 1) / 2 + 1), ∏ j ∈ Finset.Ioi i,
      (vsemirnovZeta p ^ (2 * j.val) - vsemirnovZeta p ^ (2 * i.val)) := by
  rw [vsemirnovV_eq_vandermonde, Matrix.det_vandermonde]

/-- For an odd prime `p`, `(vsemirnovV p).det ≠ 0`. -/
theorem vsemirnovV_det_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (vsemirnovV p).det ≠ 0 := by
  rw [vsemirnovV_eq_vandermonde, Matrix.det_vandermonde_ne_zero_iff]
  exact vsemirnovZeta_two_mul_injective hp2

/-- Diagonal entries `d_i = ∏_{k ≠ i} (ζ^{2i} - ζ^{2k})⁻¹` of Vsemirnov's matrix `D`. -/
noncomputable def vsemirnovDiag (p : ℕ) : Fin ((p - 1) / 2 + 1) → ℂ :=
  fun i ↦
    ∏ k ∈ Finset.univ.erase i, (vsemirnovZeta p ^ (2 * i.val) - vsemirnovZeta p ^ (2 * k.val))⁻¹

/-- Defining formula for `vsemirnovDiag`. -/
theorem vsemirnovDiag_def (p : ℕ) :
    vsemirnovDiag p = fun i ↦ ∏ k ∈ Finset.univ.erase i,
      (vsemirnovZeta p ^ (2 * i.val) - vsemirnovZeta p ^ (2 * k.val))⁻¹ := by rfl

/-- Pointwise formula for `vsemirnovDiag`. -/
@[simp]
theorem vsemirnovDiag_apply (p : ℕ) (i : Fin ((p - 1) / 2 + 1)) :
    vsemirnovDiag p i = ∏ k ∈ Finset.univ.erase i,
      (vsemirnovZeta p ^ (2 * i.val) - vsemirnovZeta p ^ (2 * k.val))⁻¹ := by rfl

/-- For an odd prime `p`, every diagonal entry `vsemirnovDiag p i` is nonzero. -/
theorem vsemirnovDiag_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i : Fin ((p - 1) / 2 + 1)) : vsemirnovDiag p i ≠ 0 := by
  rw [vsemirnovDiag_apply, Finset.prod_ne_zero_iff]
  intro k hk
  rw [Finset.mem_erase] at hk
  refine inv_ne_zero (sub_ne_zero.mpr fun h ↦ hk.1 ?_)
  exact (vsemirnovZeta_two_mul_injective hp2 h).symm

/-- Vsemirnov's diagonal matrix `D = diag(d_0, ..., d_n)`. -/
noncomputable def vsemirnovD (p : ℕ) :
    Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.diagonal (vsemirnovDiag p)

/-- Defining formula for `vsemirnovD`. -/
theorem vsemirnovD_def (p : ℕ) :
    vsemirnovD p = Matrix.diagonal (vsemirnovDiag p) := by rfl

/-- Entry formula for `vsemirnovD`. -/
@[simp]
theorem vsemirnovD_apply (p : ℕ) (i j : Fin ((p - 1) / 2 + 1)) :
    vsemirnovD p i j = if i = j then vsemirnovDiag p i else 0 := by
  rw [vsemirnovD_def, Matrix.diagonal_apply]

/-- `vsemirnovD p` is symmetric. -/
theorem vsemirnovD_isSymm (p : ℕ) : (vsemirnovD p).IsSymm := by
  rw [vsemirnovD_def]
  exact Matrix.isSymm_diagonal _

/-- For an odd prime `p`, `(vsemirnovD p).det ≠ 0`. -/
theorem vsemirnovD_det_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (vsemirnovD p).det ≠ 0 := by
  rw [vsemirnovD_def, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  intro i _
  exact vsemirnovDiag_ne_zero hp2 i

/-- Vsemirnov's middle Cauchy-type matrix `U`. -/
noncomputable def vsemirnovU (p : ℕ) [Fact p.Prime] :
    Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℂ :=
  Matrix.of fun i j ↦
    ((legendreSym p i.val : ℂ) * vsemirnovZeta p ^ (-(j.val : ℤ) - 2 * i.val) +
      (legendreSym p (-1) : ℂ) * (legendreSym p j.val : ℂ) *
        vsemirnovZeta p ^ (-2 * (j.val : ℤ) - i.val)) /
      (vsemirnovZeta p ^ (-(i.val : ℤ) - j.val) +
        (legendreSym p (-1) : ℂ) * (legendreSym p i.val : ℂ) * (legendreSym p j.val : ℂ))

/-- Defining formula for `vsemirnovU`. -/
theorem vsemirnovU_def (p : ℕ) [Fact p.Prime] :
    vsemirnovU p = Matrix.of fun i j : Fin ((p - 1) / 2 + 1) ↦
      ((legendreSym p i.val : ℂ) * vsemirnovZeta p ^ (-(j.val : ℤ) - 2 * i.val) +
        (legendreSym p (-1) : ℂ) * (legendreSym p j.val : ℂ) *
          vsemirnovZeta p ^ (-2 * (j.val : ℤ) - i.val)) /
        (vsemirnovZeta p ^ (-(i.val : ℤ) - j.val) +
          (legendreSym p (-1) : ℂ) * (legendreSym p i.val : ℂ) * (legendreSym p j.val : ℂ)) := by
  rfl

/-- Entry formula for `vsemirnovU`. -/
@[simp]
theorem vsemirnovU_apply (p : ℕ) [Fact p.Prime] (i j : Fin ((p - 1) / 2 + 1)) :
    vsemirnovU p i j =
      ((legendreSym p i.val : ℂ) * vsemirnovZeta p ^ (-(j.val : ℤ) - 2 * i.val) +
        (legendreSym p (-1) : ℂ) * (legendreSym p j.val : ℂ) *
          vsemirnovZeta p ^ (-2 * (j.val : ℤ) - i.val)) /
        (vsemirnovZeta p ^ (-(i.val : ℤ) - j.val) +
          (legendreSym p (-1) : ℂ) * (legendreSym p i.val : ℂ) * (legendreSym p j.val : ℂ)) := by
  rfl

private lemma legendreSym_sq_one_of_pos_le {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ p - 1) : (legendreSym p k : ℂ) ^ 2 = 1 := by
  have hp : p.Prime := Fact.out
  have hk_ne : ((k : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk1 (by omega)
  have h1 : legendreSym p k ^ 2 = 1 := legendreSym.sq_one p hk_ne
  exact_mod_cast h1

private lemma legendreSym_neg_one_sq {p : ℕ} [Fact p.Prime] :
    (legendreSym p (-1) : ℂ) ^ 2 = 1 := by
  have hne : ((-1 : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_neg, Int.cast_one, neg_ne_zero]
    exact one_ne_zero
  exact_mod_cast legendreSym.sq_one p hne

private lemma vsemirnovZeta_zpow_ne_pm_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {k : ℤ} (hk : ¬ (p : ℤ) ∣ k) (eps : ℂ) (heps : eps ^ 2 = 1) :
    vsemirnovZeta p ^ k + eps ≠ 0 := by
  intro h0
  have heq : vsemirnovZeta p ^ k = -eps := eq_neg_of_add_eq_zero_left h0
  have hsq : vsemirnovZeta p ^ (2 * k) = 1 := by
    rw [show (2 * k : ℤ) = k * ((2 : ℕ) : ℤ) by ring, _root_.zpow_mul, zpow_natCast, heq, neg_sq,
      heps]
  have hdvd : (p : ℤ) ∣ 2 * k := (vsemirnovZeta_zpow_eq_one_iff _).mp hsq
  have hp : p.Prime := Fact.out
  have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd2 : (p : ℤ) ∣ 2 := (hprime_int.dvd_or_dvd hdvd).resolve_right hk
  have : p ≤ 2 := by
    have := Int.le_of_dvd (by decide) hdvd2
    omega
  have := hp.two_le
  omega

/-- Every denominator in `vsemirnovU p i j` is nonzero for an odd prime `p`. -/
theorem vsemirnovU_denom_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i j : Fin ((p - 1) / 2 + 1)) :
    vsemirnovZeta p ^ (-(i.val : ℤ) - j.val) +
      (legendreSym p (-1) : ℂ) * (legendreSym p i.val : ℂ) * (legendreSym p j.val : ℂ) ≠ 0 := by
  by_cases hi : i.val = 0
  · simp [hi, vsemirnovZeta_ne_zero]
  by_cases hj : j.val = 0
  · simp [hj, vsemirnovZeta_ne_zero]
  have hp : p.Prime := Fact.out
  have hodd := hp.odd_of_ne_two hp2
  have hi_le : i.val ≤ (p - 1) / 2 := Nat.lt_succ_iff.mp i.isLt
  have hj_le : j.val ≤ (p - 1) / 2 := Nat.lt_succ_iff.mp j.isLt
  have hnotdvd : ¬ (p : ℤ) ∣ (-(i.val : ℤ) - j.val) := by
    intro hd
    have hd' : (p : ℤ) ∣ (i.val : ℤ) + j.val := by
      simpa [sub_eq_add_neg, neg_add, add_comm] using dvd_neg.mpr hd
    have hpos : (0 : ℤ) < (i.val : ℤ) + j.val := by omega
    have hle := Int.le_of_dvd hpos hd'
    omega
  refine vsemirnovZeta_zpow_ne_pm_one hp2 hnotdvd _ ?_
  have h1 := legendreSym_neg_one_sq (p := p)
  have h2 := legendreSym_sq_one_of_pos_le (p := p) (k := i.val) (by omega) (by omega)
  have h3 := legendreSym_sq_one_of_pos_le (p := p) (k := j.val) (by omega) (by omega)
  calc
    ((legendreSym p (-1) : ℂ) * (legendreSym p i.val : ℂ) * (legendreSym p j.val : ℂ)) ^ 2
        = (legendreSym p (-1) : ℂ) ^ 2 * (legendreSym p i.val : ℂ) ^ 2 *
            (legendreSym p j.val : ℂ) ^ 2 := by ring
    _ = 1 := by rw [h1, h2, h3]; ring

/-- Vsemirnov's half-interval sequence `x_i = (i / p) * ζ ^ (-i)` indexed by
`i : Fin ((p - 1) / 2)`. -/
noncomputable def vsemirnovX (p : ℕ) [Fact p.Prime] (i : Fin ((p - 1) / 2)) : ℂ :=
  (legendreSym p (i.val + 1) : ℂ) * vsemirnovZeta p ^ (-((i.val + 1 : ℕ) : ℤ))

/-- Defining formula for `vsemirnovX`. -/
theorem vsemirnovX_def (p : ℕ) [Fact p.Prime] :
    vsemirnovX p = fun i : Fin ((p - 1) / 2) ↦
      (legendreSym p (i.val + 1) : ℂ) * vsemirnovZeta p ^ (-((i.val + 1 : ℕ) : ℤ)) := by rfl

/-- Pointwise formula for `vsemirnovX`. -/
@[simp]
theorem vsemirnovX_apply (p : ℕ) [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    vsemirnovX p i =
      (legendreSym p (i.val + 1) : ℂ) * vsemirnovZeta p ^ (-((i.val + 1 : ℕ) : ℤ)) := by rfl

/-- For an odd prime `p`, `(vsemirnovX p i) ^ 2 = ζ ^ (-2 * (i + 1))`. -/
theorem vsemirnovX_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i : Fin ((p - 1) / 2)) :
    vsemirnovX p i ^ 2 = vsemirnovZeta p ^ (-2 * ((i.val + 1 : ℕ) : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hodd := hp.odd_of_ne_two hp2
  have hle : i.val + 1 ≤ p - 1 := by have := i.isLt; omega
  have hleg : (legendreSym p ((i.val : ℤ) + 1) : ℂ) ^ 2 = 1 := by
    simpa using legendreSym_sq_one_of_pos_le (p := p) (k := i.val + 1) (by omega) hle
  rw [vsemirnovX_apply, mul_pow, hleg, one_mul, ← zpow_natCast, ← _root_.zpow_mul]
  congr 1
  ring

/-- For an odd prime `p`, `vsemirnovX p i ≠ 0`. -/
theorem vsemirnovX_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i : Fin ((p - 1) / 2)) :
    vsemirnovX p i ≠ 0 := by
  intro h0
  have hsq : vsemirnovX p i ^ 2 = 0 := by rw [h0, zero_pow (by decide)]
  rw [vsemirnovX_sq hp2] at hsq
  exact zpow_ne_zero _ (vsemirnovZeta_ne_zero p) hsq

/-- Inverse formula `(vsemirnovX p i)⁻¹ = ((i + 1) / p) * ζ ^ (i + 1)`. -/
theorem vsemirnovX_inv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i : Fin ((p - 1) / 2)) :
    (vsemirnovX p i)⁻¹ = (legendreSym p (i.val + 1) : ℂ) * vsemirnovZeta p ^ (i.val + 1) := by
  have hp : p.Prime := Fact.out
  have hodd := hp.odd_of_ne_two hp2
  have hle : i.val + 1 ≤ p - 1 := by have := i.isLt; omega
  have hleg : (legendreSym p ((i.val : ℤ) + 1) : ℂ) ^ 2 = 1 := by
    simpa using legendreSym_sq_one_of_pos_le (p := p) (k := i.val + 1) (by omega) hle
  refine inv_eq_of_mul_eq_one_right ?_
  rw [vsemirnovX_apply]
  calc
    (legendreSym p (i.val + 1) : ℂ) * vsemirnovZeta p ^ (-((i.val + 1 : ℕ) : ℤ)) *
        ((legendreSym p (i.val + 1) : ℂ) * vsemirnovZeta p ^ (i.val + 1))
        = (legendreSym p ((i.val : ℤ) + 1) : ℂ) ^ 2 *
            (vsemirnovZeta p ^ (-((i.val + 1 : ℕ) : ℤ)) *
              vsemirnovZeta p ^ (((i.val + 1 : ℕ) : ℤ))) := by
          rw [zpow_natCast]; push_cast; ring
    _ = 1 * vsemirnovZeta p ^ (0 : ℤ) := by
          rw [hleg, ← zpow_add₀ (vsemirnovZeta_ne_zero p), neg_add_cancel]
    _ = 1 := by simp

/-- For an odd prime `p`, `vsemirnovX p i ≠ 1`. -/
theorem vsemirnovX_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i : Fin ((p - 1) / 2)) :
    vsemirnovX p i ≠ 1 := by
  intro h1
  have hsq : vsemirnovX p i ^ 2 = 1 := by rw [h1, one_pow]
  rw [vsemirnovX_sq hp2, vsemirnovZeta_zpow_eq_one_iff] at hsq
  have hp : p.Prime := Fact.out
  have hodd := hp.odd_of_ne_two hp2
  have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) := by
    have hd2 : (p : ℤ) ∣ 2 * ((i.val + 1 : ℕ) : ℤ) := by
      simpa [neg_mul] using dvd_neg.mpr hsq
    exact (hprime_int.dvd_or_dvd hd2).resolve_left (by
      intro h2
      have : p ≤ 2 := by
        have := Int.le_of_dvd (by decide) h2
        omega
      have := hp.two_le; omega)
  have hle : (p : ℤ) ≤ i.val + 1 := Int.le_of_dvd (by omega) hdvd
  have := i.isLt
  omega

/-- For an odd prime `p`, `1 + vsemirnovX p i ≠ 0`. -/
theorem one_add_vsemirnovX_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i : Fin ((p - 1) / 2)) : 1 + vsemirnovX p i ≠ 0 := by
  intro h0
  have hneg : vsemirnovX p i = -1 := eq_neg_of_add_eq_zero_right h0
  have hsq : vsemirnovX p i ^ 2 = 1 := by rw [hneg, neg_one_sq]
  rw [vsemirnovX_sq hp2, vsemirnovZeta_zpow_eq_one_iff] at hsq
  have hp : p.Prime := Fact.out
  have hodd := hp.odd_of_ne_two hp2
  have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) := by
    have hd2 : (p : ℤ) ∣ 2 * ((i.val + 1 : ℕ) : ℤ) := by
      simpa [neg_mul] using dvd_neg.mpr hsq
    exact (hprime_int.dvd_or_dvd hd2).resolve_left (by
      intro h2
      have : p ≤ 2 := by
        have := Int.le_of_dvd (by decide) h2
        omega
      have := hp.two_le; omega)
  have hle : (p : ℤ) ≤ i.val + 1 := Int.le_of_dvd (by omega) hdvd
  have := i.isLt
  omega

/-- For an odd prime `p`, `1 + vsemirnovX p i * vsemirnovX p j ≠ 0`. -/
theorem one_add_vsemirnovX_mul_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i j : Fin ((p - 1) / 2)) : 1 + vsemirnovX p i * vsemirnovX p j ≠ 0 := by
  intro h0
  have heq : vsemirnovX p i * vsemirnovX p j = -1 := eq_neg_of_add_eq_zero_right h0
  have hsq : (vsemirnovX p i * vsemirnovX p j) ^ 2 = 1 := by rw [heq, neg_one_sq]
  rw [mul_pow, vsemirnovX_sq hp2, vsemirnovX_sq hp2, ← zpow_add₀ (vsemirnovZeta_ne_zero p),
    vsemirnovZeta_zpow_eq_one_iff] at hsq
  have hp : p.Prime := Fact.out
  have hodd := hp.odd_of_ne_two hp2
  have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) + (j.val + 1 : ℕ) := by
    have hd2 : (p : ℤ) ∣ 2 * (((i.val + 1 : ℕ) : ℤ) + (j.val + 1 : ℕ)) := by
      have : -2 * ((i.val + 1 : ℕ) : ℤ) + -2 * ((j.val + 1 : ℕ) : ℤ) =
          -(2 * (((i.val + 1 : ℕ) : ℤ) + (j.val + 1 : ℕ))) := by ring
      rw [this] at hsq
      exact dvd_neg.mp hsq
    exact (hprime_int.dvd_or_dvd hd2).resolve_left (by
      intro h2
      have : p ≤ 2 := by
        have := Int.le_of_dvd (by decide) h2
        omega
      have := hp.two_le; omega)
  have hle : (p : ℤ) ≤ ((i.val + 1 : ℕ) : ℤ) + (j.val + 1 : ℕ) := Int.le_of_dvd (by omega) hdvd
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- For an odd prime `p`, `1 - vsemirnovX p i * vsemirnovX p j ≠ 0`. -/
theorem one_sub_vsemirnovX_mul_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i j : Fin ((p - 1) / 2)) : 1 - vsemirnovX p i * vsemirnovX p j ≠ 0 := by
  intro h0
  have heq : vsemirnovX p i * vsemirnovX p j = 1 := (sub_eq_zero.mp h0).symm
  have hsq : (vsemirnovX p i * vsemirnovX p j) ^ 2 = 1 := by rw [heq, one_pow]
  rw [mul_pow, vsemirnovX_sq hp2, vsemirnovX_sq hp2, ← zpow_add₀ (vsemirnovZeta_ne_zero p),
    vsemirnovZeta_zpow_eq_one_iff] at hsq
  have hp : p.Prime := Fact.out
  have hodd := hp.odd_of_ne_two hp2
  have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ) + (j.val + 1 : ℕ) := by
    have hd2 : (p : ℤ) ∣ 2 * (((i.val + 1 : ℕ) : ℤ) + (j.val + 1 : ℕ)) := by
      have : -2 * ((i.val + 1 : ℕ) : ℤ) + -2 * ((j.val + 1 : ℕ) : ℤ) =
          -(2 * (((i.val + 1 : ℕ) : ℤ) + (j.val + 1 : ℕ))) := by ring
      rw [this] at hsq
      exact dvd_neg.mp hsq
    exact (hprime_int.dvd_or_dvd hd2).resolve_left (by
      intro h2
      have : p ≤ 2 := by
        have := Int.le_of_dvd (by decide) h2
        omega
      have := hp.two_le; omega)
  have hle : (p : ℤ) ≤ ((i.val + 1 : ℕ) : ℤ) + (j.val + 1 : ℕ) := Int.le_of_dvd (by omega) hdvd
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- The `(0, 0)` entry of `vsemirnovU p` is `0`. -/
theorem vsemirnovU_zero_zero (p : ℕ) [Fact p.Prime] : vsemirnovU p 0 0 = 0 := by
  simp [vsemirnovU_apply]

/-- The `(0, j.succ)` entry of `vsemirnovU p` is `(-1 / p) * vsemirnovX p j`. -/
theorem vsemirnovU_zero_succ {p : ℕ} [Fact p.Prime] (j : Fin ((p - 1) / 2)) :
    vsemirnovU p 0 j.succ = (legendreSym p (-1) : ℂ) * vsemirnovX p j := by
  simp only [vsemirnovU_apply, Fin.val_zero, CharP.cast_eq_zero, mul_zero,
    Fin.val_succ, neg_zero, zero_sub, vsemirnovX_apply]
  have hz : vsemirnovZeta p ^ (-((j.val + 1 : ℕ) : ℤ)) ≠ 0 :=
    zpow_ne_zero _ (vsemirnovZeta_ne_zero p)
  have hexp : vsemirnovZeta p ^ (-2 * ((j.val + 1 : ℕ) : ℤ)) =
      vsemirnovZeta p ^ (-((j.val + 1 : ℕ) : ℤ)) *
        vsemirnovZeta p ^ (-((j.val + 1 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ (vsemirnovZeta_ne_zero p)]
    congr 1; ring
  simp only [legendreSym.at_zero, Int.cast_zero, zero_mul, zero_add, mul_zero, add_zero, sub_zero]
  rw [hexp]
  push_cast
  field_simp [hz]

/-- The `(i.succ, 0)` entry of `vsemirnovU p` is `vsemirnovX p i`. -/
theorem vsemirnovU_succ_zero {p : ℕ} [Fact p.Prime] (i : Fin ((p - 1) / 2)) :
    vsemirnovU p i.succ 0 = vsemirnovX p i := by
  simp only [vsemirnovU_apply, Fin.val_succ, Fin.val_zero, CharP.cast_eq_zero, neg_zero,
    zero_sub, mul_zero, vsemirnovX_apply]
  have hz : vsemirnovZeta p ^ (-((i.val + 1 : ℕ) : ℤ)) ≠ 0 :=
    zpow_ne_zero _ (vsemirnovZeta_ne_zero p)
  have hexp : vsemirnovZeta p ^ (-2 * ((i.val + 1 : ℕ) : ℤ)) =
      vsemirnovZeta p ^ (-((i.val + 1 : ℕ) : ℤ)) *
        vsemirnovZeta p ^ (-((i.val + 1 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ (vsemirnovZeta_ne_zero p)]
    congr 1; ring
  simp only [legendreSym.at_zero, Int.cast_zero, zero_mul, add_zero, mul_zero]
  rw [show (-(2 * ((i.val + 1 : ℕ) : ℤ))) = -2 * ((i.val + 1 : ℕ) : ℤ) by ring,
    show (-((i.val + 1 : ℕ) : ℤ) - 0) = -((i.val + 1 : ℕ) : ℤ) by ring, hexp]
  push_cast
  field_simp [hz]

/-- For `p % 4 = 1`, `vsemirnovU p i.succ j.succ = x_i * x_j * ((x_i + x_j) / (1 + x_i * x_j))`.
-/
theorem vsemirnovU_succ_succ_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (i j : Fin ((p - 1) / 2)) :
    vsemirnovU p i.succ j.succ =
      vsemirnovX p i * vsemirnovX p j *
        ((vsemirnovX p i + vsemirnovX p j) / (1 + vsemirnovX p i * vsemirnovX p j)) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hneg1 : legendreSym p (-1) = 1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hp4]
  have hle_i : i.val + 1 ≤ p - 1 := by have := i.isLt; omega
  have hle_j : j.val + 1 ≤ p - 1 := by have := j.isLt; omega
  have hi2 : (legendreSym p ((i.val + 1 : ℕ) : ℤ) : ℂ) ^ 2 = 1 :=
    legendreSym_sq_one_of_pos_le (p := p) (k := i.val + 1) (by omega) hle_i
  have hj2 : (legendreSym p ((j.val + 1 : ℕ) : ℤ) : ℂ) ^ 2 = 1 :=
    legendreSym_sq_one_of_pos_le (p := p) (k := j.val + 1) (by omega) hle_j
  have hden1 : vsemirnovZeta p ^ (-((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) +
      (legendreSym p (-1) : ℂ) * (legendreSym p ((i.val + 1 : ℕ) : ℤ) : ℂ) *
        (legendreSym p ((j.val + 1 : ℕ) : ℤ) : ℂ) ≠ 0 := by
    simpa [Fin.val_succ] using vsemirnovU_denom_ne_zero hp2 i.succ j.succ
  have hden2 : 1 + vsemirnovX p i * vsemirnovX p j ≠ 0 := one_add_vsemirnovX_mul_ne_zero hp2 i j
  rw [vsemirnovU_apply, Fin.val_succ, Fin.val_succ]
  rw [vsemirnovX_apply, vsemirnovX_apply] at hden2 ⊢
  simp only [Nat.cast_add, Nat.cast_one] at hden1 hden2 hi2 hj2 ⊢
  rw [hneg1, Int.cast_one, one_mul] at hden1 ⊢
  simp only [one_mul] at hden1 ⊢
  rw [mul_div_assoc', div_eq_div_iff hden1 hden2]
  set ci : ℂ := (legendreSym p ((i.val : ℤ) + 1) : ℂ)
  set cj : ℂ := (legendreSym p ((j.val : ℤ) + 1) : ℂ)
  set zi : ℂ := vsemirnovZeta p ^ (-((i.val : ℤ) + 1))
  set zj : ℂ := vsemirnovZeta p ^ (-((j.val : ℤ) + 1))
  have h1 : vsemirnovZeta p ^ (-((j.val : ℤ) + 1) - 2 * ((i.val : ℤ) + 1)) = zi ^ 2 * zj := by
    rw [← zpow_natCast zi 2, ← _root_.zpow_mul, ← zpow_add₀ (vsemirnovZeta_ne_zero p)]
    congr 1; norm_num; ring
  have h2 : vsemirnovZeta p ^ (-2 * ((j.val : ℤ) + 1) - ((i.val : ℤ) + 1)) = zi * zj ^ 2 := by
    rw [← zpow_natCast zj 2, ← _root_.zpow_mul, ← zpow_add₀ (vsemirnovZeta_ne_zero p)]
    congr 1; norm_num; ring
  have h3 : vsemirnovZeta p ^ (-((i.val : ℤ) + 1) - ((j.val : ℤ) + 1)) = zi * zj := by
    rw [← zpow_add₀ (vsemirnovZeta_ne_zero p)]
    congr 1
  change (ci * vsemirnovZeta p ^ (-((j.val : ℤ) + 1) - 2 * ((i.val : ℤ) + 1)) +
      cj * vsemirnovZeta p ^ (-2 * ((j.val : ℤ) + 1) - ((i.val : ℤ) + 1))) *
      (1 + ci * zi * (cj * zj)) =
    ci * zi * (cj * zj) * (ci * zi + cj * zj) *
      (vsemirnovZeta p ^ (-((i.val : ℤ) + 1) - ((j.val : ℤ) + 1)) + ci * cj)
  rw [h1, h2, h3]
  calc
    (ci * (zi ^ 2 * zj) + cj * (zi * zj ^ 2)) * (1 + ci * zi * (cj * zj))
        = ci * zi ^ 2 * zj + cj * zi * zj ^ 2 + (ci ^ 2) * cj * zi ^ 3 * zj ^ 2 +
            ci * (cj ^ 2) * zi ^ 2 * zj ^ 3 := by ring
    _ = ci * zi ^ 2 * zj + cj * zi * zj ^ 2 + cj * zi ^ 3 * zj ^ 2 +
            ci * zi ^ 2 * zj ^ 3 := by rw [hi2, hj2]; ring
    _ = (ci ^ 2) * cj * zi ^ 3 * zj ^ 2 + ci * (cj ^ 2) * zi ^ 2 * zj ^ 3 +
            ci * (ci ^ 2) * (cj ^ 2) * zi ^ 2 * zj +
            (ci ^ 2) * cj * (cj ^ 2) * zi * zj ^ 2 := by rw [hi2, hj2]; ring
    _ = ci * zi * (cj * zj) * (ci * zi + cj * zj) * (zi * zj + ci * cj) := by ring

/-- For `p % 4 = 3`, `vsemirnovU p i.succ j.succ = x_i * x_j * ((x_j - x_i) / (1 - x_i * x_j))`.
-/
theorem vsemirnovU_succ_succ_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (i j : Fin ((p - 1) / 2)) :
    vsemirnovU p i.succ j.succ =
      vsemirnovX p i * vsemirnovX p j *
        ((vsemirnovX p j - vsemirnovX p i) / (1 - vsemirnovX p i * vsemirnovX p j)) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hneg1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp4]
  have hle_i : i.val + 1 ≤ p - 1 := by have := i.isLt; omega
  have hle_j : j.val + 1 ≤ p - 1 := by have := j.isLt; omega
  have hi2 : (legendreSym p ((i.val + 1 : ℕ) : ℤ) : ℂ) ^ 2 = 1 :=
    legendreSym_sq_one_of_pos_le (p := p) (k := i.val + 1) (by omega) hle_i
  have hj2 : (legendreSym p ((j.val + 1 : ℕ) : ℤ) : ℂ) ^ 2 = 1 :=
    legendreSym_sq_one_of_pos_le (p := p) (k := j.val + 1) (by omega) hle_j
  have hden1 : vsemirnovZeta p ^ (-((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) +
      (legendreSym p (-1) : ℂ) * (legendreSym p ((i.val + 1 : ℕ) : ℤ) : ℂ) *
        (legendreSym p ((j.val + 1 : ℕ) : ℤ) : ℂ) ≠ 0 := by
    simpa [Fin.val_succ] using vsemirnovU_denom_ne_zero hp2 i.succ j.succ
  have hden2 : 1 - vsemirnovX p i * vsemirnovX p j ≠ 0 := one_sub_vsemirnovX_mul_ne_zero hp2 i j
  rw [vsemirnovU_apply, Fin.val_succ, Fin.val_succ]
  rw [vsemirnovX_apply, vsemirnovX_apply] at hden2 ⊢
  simp only [Nat.cast_add, Nat.cast_one] at hden1 hden2 hi2 hj2 ⊢
  rw [hneg1, Int.cast_neg, Int.cast_one] at hden1 ⊢
  rw [mul_div_assoc', div_eq_div_iff hden1 hden2]
  set ci : ℂ := (legendreSym p ((i.val : ℤ) + 1) : ℂ)
  set cj : ℂ := (legendreSym p ((j.val : ℤ) + 1) : ℂ)
  set zi : ℂ := vsemirnovZeta p ^ (-((i.val : ℤ) + 1))
  set zj : ℂ := vsemirnovZeta p ^ (-((j.val : ℤ) + 1))
  have h1 : vsemirnovZeta p ^ (-((j.val : ℤ) + 1) - 2 * ((i.val : ℤ) + 1)) = zi ^ 2 * zj := by
    rw [← zpow_natCast zi 2, ← _root_.zpow_mul, ← zpow_add₀ (vsemirnovZeta_ne_zero p)]
    congr 1; norm_num; ring
  have h2 : vsemirnovZeta p ^ (-2 * ((j.val : ℤ) + 1) - ((i.val : ℤ) + 1)) = zi * zj ^ 2 := by
    rw [← zpow_natCast zj 2, ← _root_.zpow_mul, ← zpow_add₀ (vsemirnovZeta_ne_zero p)]
    congr 1; norm_num; ring
  have h3 : vsemirnovZeta p ^ (-((i.val : ℤ) + 1) - ((j.val : ℤ) + 1)) = zi * zj := by
    rw [← zpow_add₀ (vsemirnovZeta_ne_zero p)]
    congr 1
  change (ci * vsemirnovZeta p ^ (-((j.val : ℤ) + 1) - 2 * ((i.val : ℤ) + 1)) +
      -1 * cj * vsemirnovZeta p ^ (-2 * ((j.val : ℤ) + 1) - ((i.val : ℤ) + 1))) *
      (1 - ci * zi * (cj * zj)) =
    ci * zi * (cj * zj) * (cj * zj - ci * zi) *
      (vsemirnovZeta p ^ (-((i.val : ℤ) + 1) - ((j.val : ℤ) + 1)) + -1 * ci * cj)
  rw [h1, h2, h3]
  calc
    (ci * (zi ^ 2 * zj) + -1 * cj * (zi * zj ^ 2)) * (1 - ci * zi * (cj * zj))
        = ci * zi ^ 2 * zj - cj * zi * zj ^ 2 - (ci ^ 2) * cj * zi ^ 3 * zj ^ 2 +
            ci * (cj ^ 2) * zi ^ 2 * zj ^ 3 := by ring
    _ = ci * zi ^ 2 * zj - cj * zi * zj ^ 2 - cj * zi ^ 3 * zj ^ 2 +
            ci * zi ^ 2 * zj ^ 3 := by rw [hi2, hj2]; ring
    _ = ci * (cj ^ 2) * zi ^ 2 * zj ^ 3 - (ci ^ 2) * cj * zi ^ 3 * zj ^ 2 -
            (ci ^ 2) * (cj ^ 2) * cj * zi * zj ^ 2 +
            ci * (ci ^ 2) * (cj ^ 2) * zi ^ 2 * zj := by rw [hi2, hj2]; ring
    _ = ci * zi * (cj * zj) * (cj * zj - ci * zi) * (zi * zj + -1 * ci * cj) := by ring

/-- Vsemirnov's normalization scalar `λ`: `(2/p) √p ζ^((p-1)/4)` for `p % 4 = 1`, and
`-I * (2/p) √p ζ^(-((p+1)/4))` for `p % 4 = 3`. -/
noncomputable def vsemirnovLambda (p : ℕ) [Fact p.Prime] : ℂ :=
  if p % 4 = 1 then
    (legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * vsemirnovZeta p ^ ((p - 1) / 4)
  else
    -Complex.I * (legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) *
      vsemirnovZeta p ^ (-(((p + 1) / 4 : ℕ) : ℤ))

/-- Defining formula for `vsemirnovLambda`. -/
theorem vsemirnovLambda_def (p : ℕ) [Fact p.Prime] :
    vsemirnovLambda p =
      if p % 4 = 1 then
        (legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * vsemirnovZeta p ^ ((p - 1) / 4)
      else
        -Complex.I * (legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) *
          vsemirnovZeta p ^ (-(((p + 1) / 4 : ℕ) : ℤ)) := by rfl

/-- Specialization of `vsemirnovLambda` when `p % 4 = 1`. -/
theorem vsemirnovLambda_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    vsemirnovLambda p =
      (legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) * vsemirnovZeta p ^ ((p - 1) / 4) := by
  simp [vsemirnovLambda_def, hp4]

/-- Specialization of `vsemirnovLambda` when `p % 4 = 3`. -/
theorem vsemirnovLambda_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    vsemirnovLambda p =
      -Complex.I * (legendreSym p 2 : ℂ) * (Real.sqrt p : ℂ) *
        vsemirnovZeta p ^ (-(((p + 1) / 4 : ℕ) : ℤ)) := by
  simp [vsemirnovLambda_def, hp4]

/-- For an odd prime `p`, `vsemirnovLambda p ≠ 0`. -/
theorem vsemirnovLambda_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    vsemirnovLambda p ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hsqrt : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hp_pos)
  have h2_sq : (legendreSym p 2 : ℂ) ^ 2 = 1 := by
    simpa using legendreSym_sq_one_of_pos_le (p := p) (k := 2) (by decide) (by omega)
  have h2 : (legendreSym p 2 : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at h2_sq
    exact zero_ne_one h2_sq
  rw [vsemirnovLambda_def]
  split_ifs
  · exact mul_ne_zero (mul_ne_zero h2 hsqrt) (pow_ne_zero _ (vsemirnovZeta_ne_zero p))
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) h2) hsqrt)
      (zpow_ne_zero _ (vsemirnovZeta_ne_zero p))

end Papers.arxiv_2408_07034
