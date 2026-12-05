module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Joshi, Helena Šmigoc, "Arbitrarily
   Finely Divisible Matrices", arXiv:2409.11125, https://arxiv.org/abs/2409.11125. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11125.JordanCanonicalForm
public import Mathlib.RingTheory.Binomial

import PaperLib.Analysis.Spectral.GelfandHille.CyclicSubspace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.PowerSeries.Binomial
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Complex Matrix `p`-th Roots and Higham–Lin Structure Theorems (`arXiv:2409.11125`, Section 3.1)

Formalization of the binomial series `p`-th root of a Jordan block (`\eqref{eq:block_root}`),
the singular root splitting theorem, and the Higham–Lin
characterization of all `p`-th roots, polynomial `p`-th roots (`p ^ s` count), and non-polynomial
parameterized families from Section 3 of
Priyanka Joshi and Helena Šmigoc, *Arbitrarily Finely Divisible Matrices* (`arXiv:2409.11125`),
inside `namespace Papers.arxiv_2409_11125` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `jordanBlockRoot`, `jordanBlockRoot_pow`, `commute_jordanBlockRoot_jordanBlock`,
  `jordanBlockRoot_mem_adjoin`, `eq_jordanBlockRoot_of_pow_eq`
* `thm_complex_singular_roots`
* `thm_higham_lin_roots_iff`, `thm_higham_lin_consistent_mem_adjoin`,
  `thm_higham_lin_polynomial_roots`, `thm_higham_lin_nonpolynomial_family`

## Source correspondence

Corresponds to `AFDmatrices.tex` (`arXiv:2409.11125`), Section 3
(`lines 187–221`):
* Equation `\eqref{eq:block_root}`: `jordanBlockRoot`, `jordanBlockRoot_pow`,
  `eq_jordanBlockRoot_of_pow_eq`.
* Theorem `\label{thm:higham_lin}`: `thm_higham_lin_roots_iff`,
  `thm_higham_lin_consistent_mem_adjoin`, `thm_higham_lin_polynomial_roots`,
  `thm_higham_lin_nonpolynomial_family`.
* Theorem `\label{thm:complex_singular_roots}`: `thm_complex_singular_roots`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2409_11125

section JordanBlockRoot

private lemma conj_pow_left {n : ℕ} {R : Type*} [CommRing R]
    {Z M : Matrix (Fin n) (Fin n) R} (hZ : IsUnit Z.det) (t : ℕ) :
    (Z⁻¹ * M * Z) ^ t = Z⁻¹ * M ^ t * Z := by
  induction t with
  | zero => simp [Matrix.nonsing_inv_mul _ hZ]
  | succ t ih =>
    rw [pow_succ, ih, pow_succ]
    calc Z⁻¹ * M ^ t * Z * (Z⁻¹ * M * Z) = Z⁻¹ * M ^ t * (Z * Z⁻¹) * M * Z := by
          simp only [Matrix.mul_assoc]
      _ = Z⁻¹ * (M ^ t * M) * Z := by
          rw [Matrix.mul_nonsing_inv _ hZ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma conj_pow_right {n : ℕ} {R : Type*} [CommRing R]
    {Z M : Matrix (Fin n) (Fin n) R} (hZ : IsUnit Z.det) (t : ℕ) :
    (Z * M * Z⁻¹) ^ t = Z * M ^ t * Z⁻¹ := by
  induction t with
  | zero => simp [Matrix.mul_nonsing_inv _ hZ]
  | succ t ih =>
    rw [pow_succ, ih, pow_succ]
    calc Z * M ^ t * Z⁻¹ * (Z * M * Z⁻¹) = Z * M ^ t * (Z⁻¹ * Z) * M * Z⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = Z * (M ^ t * M) * Z⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hZ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma aeval_conj_left {n : ℕ} {Z M : Matrix (Fin n) (Fin n) ℂ} (hZ : IsUnit Z.det)
    (P : ℂ[X]) : Z⁻¹ * Polynomial.aeval M P * Z = Polynomial.aeval (Z⁻¹ * M * Z) P := by
  induction P using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ => simp [map_add, Matrix.mul_add, Matrix.add_mul, ih₁, ih₂]
  | monomial d c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, conj_pow_left hZ]
    ext i j; simp [Matrix.mul_assoc]

private lemma aeval_conj_right {n : ℕ} {Z M : Matrix (Fin n) (Fin n) ℂ} (hZ : IsUnit Z.det)
    (P : ℂ[X]) : Z * Polynomial.aeval M P * Z⁻¹ = Polynomial.aeval (Z * M * Z⁻¹) P := by
  induction P using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ => simp [map_add, Matrix.mul_add, Matrix.add_mul, ih₁, ih₂]
  | monomial d c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, conj_pow_right hZ]
    ext i j; simp [Matrix.mul_assoc]

private lemma conj_eq_iff_eq_conj {n : ℕ} {R : Type*} [CommRing R]
    {Z A B : Matrix (Fin n) (Fin n) R} (hZ : IsUnit Z.det) :
    Z⁻¹ * A * Z = B ↔ A = Z * B * Z⁻¹ := by
  constructor
  · rintro rfl
    calc A = (Z * Z⁻¹) * A * (Z * Z⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hZ, Matrix.one_mul, Matrix.mul_one]
      _ = Z * (Z⁻¹ * A * Z) * Z⁻¹ := by simp only [Matrix.mul_assoc]
  · rintro rfl
    calc Z⁻¹ * (Z * B * Z⁻¹) * Z = (Z⁻¹ * Z) * B * (Z⁻¹ * Z) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [Matrix.nonsing_inv_mul _ hZ, Matrix.one_mul, Matrix.mul_one]

private lemma aeval_sigmaBlockDiagEquiv {t n : ℕ} {sizes : Fin t → ℕ}
    (B : ∀ k : Fin t, Matrix (Fin (sizes k)) (Fin (sizes k)) ℂ)
    (e : (Σ k, Fin (sizes k)) ≃ Fin n) (P : ℂ[X]) :
    Polynomial.aeval (sigmaBlockDiagEquiv B e) P =
      sigmaBlockDiagEquiv (fun k ↦ Polynomial.aeval (B k) P) e := by
  induction P using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, ih₁, ih₂]; ext p q
    obtain ⟨⟨k₁, i⟩, rfl⟩ := e.surjective p; obtain ⟨⟨k₂, j⟩, rfl⟩ := e.surjective q
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · simp [hk]
  | monomial d c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, sigmaBlockDiagEquiv_pow]
    ext p q; obtain ⟨⟨k₁, i⟩, rfl⟩ := e.surjective p; obtain ⟨⟨k₂, j⟩, rfl⟩ := e.surjective q
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · have hne : e ⟨k₁, i⟩ ≠ e ⟨k₂, j⟩ := fun h ↦ hk (congrArg Sigma.fst (e.injective h))
      simp [hk]

private lemma jordanBlock_isUpperTriangular (lam : ℂ) (k : ℕ) :
    (jordanBlock lam k).IsUpperTriangular := by
  intro i j hij; have hlt : j.1 < i.1 := hij
  by_cases h1 : i = j; · subst h1; omega
  by_cases h2 : (i : ℕ) + 1 = j; · omega
  simp [jordanBlock_apply, h1, h2]

private lemma ne_zero_of_isUnit_jordanBlock {lam : ℂ} {k : ℕ} (hk : 0 < k)
    (hu : IsUnit (jordanBlock lam k)) : lam ≠ 0 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [Matrix.det_of_isUpperTriangular (jordanBlock_isUpperTriangular lam k)] at hdet
  simp only [jordanBlock_apply_diag, Finset.prod_const, Finset.card_univ,
    isUnit_iff_ne_zero] at hdet
  exact fun h0 ↦ hdet (by rw [h0, zero_pow (by simp; omega)])

private lemma jordanBlock_sub_smul_eq (lam : ℂ) (k : ℕ) :
    jordanBlock lam k - lam • (1 : Matrix (Fin k) (Fin k) ℂ) = jordanBlock 0 k := by
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, jordanBlock_apply,
    smul_eq_mul]; split_ifs <;> ring

/-- Upper-triangular Toeplitz `p`-th root `L_k^{(j)}(λ)` (`\eqref{eq:block_root}`) of
`jordanBlock lam k` for branch `μ` (`μ ^ p = lam`). -/
noncomputable def jordanBlockRoot (lam μ : ℂ) (k p : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦
    if i.1 ≤ j.1 then μ * Ring.choose ((p : ℂ)⁻¹) (j.1 - i.1) * lam ^ (-(j.1 - i.1 : ℤ)) else 0

theorem jordanBlockRoot_def (lam μ : ℂ) (k p : ℕ) :
    jordanBlockRoot lam μ k p = Matrix.of fun i j ↦
      if i.1 ≤ j.1 then
        μ * Ring.choose ((p : ℂ)⁻¹) (j.1 - i.1) * lam ^ (-(j.1 - i.1 : ℤ))
      else 0 := rfl

@[simp, grind =] theorem jordanBlockRoot_apply (lam μ : ℂ) (k p : ℕ) (i j : Fin k) :
    jordanBlockRoot lam μ k p i j =
      if i.1 ≤ j.1 then
        μ * Ring.choose ((p : ℂ)⁻¹) (j.1 - i.1) * lam ^ (-(j.1 - i.1 : ℤ))
      else 0 := rfl

theorem jordanBlockRoot_apply_diag (lam μ : ℂ) (k p : ℕ) (i : Fin k) :
    jordanBlockRoot lam μ k p i i = μ := by simp

theorem jordanBlockRoot_isUpperTriangular (lam μ : ℂ) (k p : ℕ) :
    (jordanBlockRoot lam μ k p).IsUpperTriangular := by
  intro i j hij; have hlt : j.1 < i.1 := hij; simp [show ¬ i.1 ≤ j.1 by omega]

theorem charpoly_jordanBlockRoot (lam μ : ℂ) (k p : ℕ) :
    (jordanBlockRoot lam μ k p).charpoly = (X - C μ) ^ k := by
  rw [Matrix.charpoly_of_isUpperTriangular _ (jordanBlockRoot_isUpperTriangular lam μ k p)]
  simp [Finset.prod_const, Finset.card_univ]

theorem isUnit_jordanBlockRoot {lam μ : ℂ} (hμ : μ ≠ 0) (k p : ℕ) :
    IsUnit (jordanBlockRoot lam μ k p) := by
  rw [Matrix.isUnit_iff_isUnit_det,
    Matrix.det_of_isUpperTriangular (jordanBlockRoot_isUpperTriangular lam μ k p)]
  simp [hμ]

theorem jordanBlockRoot_eq_sum_pow_zeroBlock (lam μ : ℂ) (k p : ℕ) :
    jordanBlockRoot lam μ k p =
      ∑ r ∈ Finset.range k,
        (μ * Ring.choose ((p : ℂ)⁻¹) r * lam ^ (-(r : ℤ))) • (jordanBlock 0 k) ^ r := by
  ext i j; have hi2 := i.2; have hj2 := j.2
  rw [jordanBlockRoot_apply, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, PaperLib.Matrix.jordanBlock_zero_pow_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  split_ifs with hij
  · rw [Finset.sum_eq_single (j.1 - i.1)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i.1 + (j.1 - i.1) = j.1) h]; congr 2; omega
    · intro r _ hr; exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : r = j.1 - i.1) hr
    · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  · symm; refine Finset.sum_eq_zero fun r _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : i.1 ≤ j.1) hij

theorem commute_jordanBlockRoot_jordanBlock (lam μ : ℂ) (k p : ℕ) :
    Commute (jordanBlockRoot lam μ k p) (jordanBlock lam k) := by
  rw [jordanBlockRoot_eq_sum_pow_zeroBlock, PaperLib.Matrix.jordanBlock_eq_scalar_add_zero lam k]
  refine Commute.sum_left _ _ _ fun r _ ↦ Commute.smul_left ?_ _
  exact (Commute.add_left (Algebra.commute_algebraMap_left lam ((jordanBlock 0 k) ^ r))
    (Commute.self_pow (jordanBlock 0 k) r)).symm

theorem jordanBlockRoot_mem_adjoin (lam μ : ℂ) (k p : ℕ) :
    jordanBlockRoot lam μ k p ∈ Algebra.adjoin ℂ {jordanBlock lam k} := by
  rw [jordanBlockRoot_eq_sum_pow_zeroBlock]
  refine Subalgebra.sum_mem _ fun r _ ↦ Subalgebra.smul_mem _ (Subalgebra.pow_mem _ ?_ r) _
  have hzero : jordanBlock 0 k =
      jordanBlock lam k - algebraMap ℂ (Matrix (Fin k) (Fin k) ℂ) lam := by
    rw [Algebra.algebraMap_eq_smul_one, ← jordanBlock_sub_smul_eq lam k]
  rw [hzero]
  exact Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton _))
    (Subalgebra.algebraMap_mem _ _)

private lemma aeval_trunc_mul_of_pow_eq_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ}
    (hM : M ^ k = 0) (f g : PowerSeries ℂ) :
    Polynomial.aeval M (PowerSeries.trunc k (f * g)) =
      Polynomial.aeval M (PowerSeries.trunc k f) *
        Polynomial.aeval M (PowerSeries.trunc k g) := by
  cases k with
  | zero => exact Subsingleton.elim _ _
  | succ d =>
    have hdvd : (Polynomial.X : ℂ[X]) ^ (d + 1) ∣
        PowerSeries.trunc (d + 1) (f * g) -
          PowerSeries.trunc (d + 1) f * PowerSeries.trunc (d + 1) g := by
      rw [Polynomial.X_pow_dvd_iff]; intro m hm
      rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc,
        ite_eq_left_iff.mpr fun h ↦ absurd hm h, Polynomial.coeff_mul,
        PowerSeries.coeff_mul, sub_eq_zero]
      refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [Finset.mem_antidiagonal] at hx
      rw [PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : x.1 < d + 1) h,
        PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : x.2 < d + 1) h]
    obtain ⟨q, hq⟩ := hdvd
    have heval := congrArg (Polynomial.aeval M) hq
    simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X, hM, zero_mul, sub_eq_zero] at heval
    exact heval

private lemma aeval_trunc_pow_of_pow_eq_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ}
    (hM : M ^ k = 0) (f : PowerSeries ℂ) (p : ℕ) :
    Polynomial.aeval M (PowerSeries.trunc k (f ^ p)) =
      (Polynomial.aeval M (PowerSeries.trunc k f)) ^ p := by
  induction p with
  | zero =>
    cases k with
    | zero => exact Subsingleton.elim _ _
    | succ d =>
      have h1 : PowerSeries.trunc (d + 1) (1 : PowerSeries ℂ) = 1 := by
        ext m; rw [PowerSeries.coeff_trunc]; cases m with
        | zero => simp
        | succ m => split_ifs <;> simp [PowerSeries.coeff_one, Polynomial.coeff_one]
      simp [h1]
  | succ p ih => rw [pow_succ, aeval_trunc_mul_of_pow_eq_zero hM, ih, pow_succ]

theorem jordanBlockRoot_pow {lam μ : ℂ} (hlam : lam ≠ 0) {p : ℕ} (hμ : μ ^ p = lam) (k : ℕ)
    (hp : 1 ≤ p) : (jordanBlockRoot lam μ k p) ^ p = jordanBlock lam k := by
  cases k with
  | zero => exact Subsingleton.elim _ _
  | succ d =>
    let N₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := lam⁻¹ • jordanBlock 0 (d + 1)
    have hN₁_pow : N₁ ^ (d + 1) = 0 := by
      rw [_root_.smul_pow, PaperLib.Matrix.jordanBlock_zero_pow_eq_zero, smul_zero]
    let f : PowerSeries ℂ := PowerSeries.binomialSeries ℂ ((p : ℂ)⁻¹)
    have hf_pow : f ^ p = (1 : PowerSeries ℂ) + PowerSeries.X := by
      have hadd : ∀ m : ℕ, f ^ m = PowerSeries.binomialSeries ℂ ((m : ℂ) * (p : ℂ)⁻¹) := fun m ↦ by
        induction m with | zero => simp [f] | succ m ih =>
          rw [pow_succ, ih, ← PowerSeries.binomialSeries_add]; congr 1; push_cast; ring
      rw [hadd p, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
      simpa using PowerSeries.binomialSeries_nat (A := ℂ) 1
    have htrunc_eq : jordanBlockRoot lam μ (d + 1) p =
        μ • Polynomial.aeval N₁ (PowerSeries.trunc (d + 1) f) := by
      rw [jordanBlockRoot_eq_sum_pow_zeroBlock, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      let tr := PowerSeries.trunc (d + 1) f
      have hsupp : tr.support ⊆ Finset.range (d + 1) := fun r hr ↦ by
        rw [Polynomial.mem_support_iff, PowerSeries.coeff_trunc] at hr
        by_cases hlt : r < d + 1
        · exact Finset.mem_range.mpr hlt
        · simp [hlt] at hr
      change _ = μ • ∑ r ∈ tr.support, algebraMap ℂ (Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
        (tr.coeff r) * N₁ ^ r
      rw [Finset.sum_subset hsupp (fun r _ hr ↦ by
        rw [Polynomial.notMem_support_iff.mp hr, map_zero, zero_mul]), Finset.smul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      dsimp only [tr, f, N₁]
      rw [PowerSeries.coeff_trunc,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hr) h,
        PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
        _root_.smul_pow, smul_mul_assoc, one_mul, smul_smul, smul_smul]
      congr 1; rw [_root_.zpow_neg, zpow_natCast, inv_pow]
    have heval_rhs :
        Polynomial.aeval N₁ (PowerSeries.trunc (d + 1) ((1 : PowerSeries ℂ) + PowerSeries.X)) =
          1 + N₁ := by
      cases d with
      | zero =>
        have hN0 : N₁ = 0 := by ext i j; fin_cases i; fin_cases j; simp [N₁]
        have ht1 : PowerSeries.trunc 1 ((1 : PowerSeries ℂ) + PowerSeries.X) = 1 := by
          ext m; rw [PowerSeries.coeff_trunc]; cases m with
          | zero => simp | succ m => split_ifs with hlt <;> [omega; simp [Polynomial.coeff_one]]
        rw [ht1, hN0, map_one, add_zero]
      | succ d' =>
        have ht2 : PowerSeries.trunc (d' + 2) ((1 : PowerSeries ℂ) + PowerSeries.X) =
            1 + Polynomial.X := by
          ext m; rw [PowerSeries.coeff_trunc]; rcases m with _ | _ | m
          · simp
          · simp [PowerSeries.coeff_one, PowerSeries.coeff_X, Polynomial.coeff_one,
              Polynomial.coeff_X]
          · split_ifs <;> simp [PowerSeries.coeff_one, PowerSeries.coeff_X,
              Polynomial.coeff_one, Polynomial.coeff_X]
        rw [ht2, map_add, map_one, Polynomial.aeval_X]
    rw [htrunc_eq, _root_.smul_pow, hμ, ← aeval_trunc_pow_of_pow_eq_zero hN₁_pow, hf_pow, heval_rhs,
      PaperLib.Matrix.jordanBlock_eq_scalar_add_zero lam (d + 1)]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, N₁, jordanBlock_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp [mul_inv_cancel₀ hlam]

private lemma commute_zeroBlock_apply_succ {k : ℕ} {Y : Matrix (Fin k) (Fin k) ℂ}
    (hcomm : Commute Y (jordanBlock 0 k)) {i' i : Fin k} (hi : i'.1 + 1 = i.1) (b : Fin k) :
    Y i b = if hb0 : 0 < b.1 then Y i' ⟨b.1 - 1, by have := b.2; omega⟩ else 0 := by
  have hb2 := b.2; have hc := congrFun (congrFun hcomm i') b
  rw [Matrix.mul_apply, Matrix.mul_apply] at hc
  have hleft : ∑ x : Fin k, Y i' x * jordanBlock 0 k x b =
      if hb0 : 0 < b.1 then Y i' ⟨b.1 - 1, by omega⟩ else 0 := by
    split_ifs with hb0
    · rw [Finset.sum_eq_single ⟨b.1 - 1, by omega⟩]
      · simp [jordanBlock_apply, show (⟨b.1 - 1, by omega⟩ : Fin k) ≠ b from
          fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega,
          show b.1 - 1 + 1 = b.1 by omega]
      · intro x _ hx; by_cases h1 : x = b
        · simp [jordanBlock_apply, h1]
        · by_cases h2 : x.1 + 1 = b.1
          · exact absurd (Fin.ext (Nat.eq_sub_of_add_eq h2)) hx
          · simp [jordanBlock_apply, h1, h2]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun x _ ↦ ?_; by_cases h1 : x = b
      · simp [jordanBlock_apply, h1]
      · by_cases h2 : x.1 + 1 = b.1
        · exact absurd (h2 ▸ Nat.zero_lt_succ x.1) hb0
        · simp [jordanBlock_apply, h1, h2]
  have hright : ∑ x : Fin k, jordanBlock 0 k i' x * Y x b = Y i b := by
    rw [Finset.sum_eq_single i]
    · simp [jordanBlock_apply, show i' ≠ i from fun h ↦ by have := congrArg Fin.val h; omega, hi]
    · intro x _ hx; by_cases h1 : i' = x
      · simp [jordanBlock_apply, h1]
      · by_cases h2 : i'.1 + 1 = x.1
        · exact absurd (Fin.ext (h2.symm.trans hi)) hx
        · simp [jordanBlock_apply, h1, h2]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rw [hleft, hright] at hc; exact hc.symm

private lemma upperToeplitz_of_commute_zeroBlock {k : ℕ} {Y : Matrix (Fin k) (Fin k) ℂ}
    (hcomm : Commute Y (jordanBlock 0 k)) :
    Y.IsUpperTriangular ∧ ∀ (i j : Fin k), i.1 ≤ j.1 →
      Y i j = Y ⟨0, Nat.zero_lt_of_lt i.2⟩ ⟨j.1 - i.1, by have := j.2; omega⟩ := by
  have hrec : ∀ (m : ℕ) (a b : Fin k), a.1 = m →
      (b.1 < a.1 → Y a b = 0) ∧
      (a.1 ≤ b.1 → Y a b = Y ⟨0, Nat.zero_lt_of_lt a.2⟩ ⟨b.1 - a.1, by have := b.2; omega⟩) := by
    intro m; induction m with
    | zero =>
      intro a b ha; refine ⟨fun hba ↦ by omega, fun _ ↦ ?_⟩
      rw [← show a = ⟨0, Nat.zero_lt_of_lt a.2⟩ from Fin.ext ha,
        ← show b = ⟨b.1 - a.1, by have := b.2; omega⟩ from Fin.ext (by dsimp only; omega)]
    | succ m ih =>
      intro a b ha; have ha2 := a.2; have hb2 := b.2
      let a' : Fin k := ⟨m, by omega⟩
      refine ⟨fun hba ↦ ?_, fun hab ↦ ?_⟩
      · rw [commute_zeroBlock_apply_succ hcomm (show a'.1 + 1 = a.1 by dsimp [a']; omega) b]
        split_ifs with hb0
        · exact (ih a' ⟨b.1 - 1, by omega⟩ rfl).1 (by dsimp [a']; omega)
        · rfl
      · rw [commute_zeroBlock_apply_succ hcomm (show a'.1 + 1 = a.1 by dsimp [a']; omega) b]
        have hb_pos : 0 < b.1 := by omega
        simp only [hb_pos, ↓reduceDIte]
        rw [(ih a' ⟨b.1 - 1, by omega⟩ rfl).2 (by dsimp [a']; omega)]
        congr 1; ext; dsimp only [a']; omega
  exact ⟨fun i j hij ↦ (hrec i.1 i j rfl).1 hij, fun i j hij ↦ (hrec i.1 i j rfl).2 hij⟩

private lemma isUpperTriangular_mul_of_ut {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) : (A * B).IsUpperTriangular := by
  intro i j hij; have hlt : j.1 < i.1 := hij
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hix : x.1 < i.1
  · rw [hA hix, zero_mul]
  · rw [hB (show j.1 < x.1 by omega), mul_zero]

private lemma mul_diag_of_ut {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (i : Fin k) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro x _ hx; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hx) with hlt | hgt
    · rw [hA hlt, zero_mul]
    · rw [hB hgt, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ i) hm

private lemma pow_ut_and_diag {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.IsUpperTriangular) (m : ℕ) :
    (A ^ m).IsUpperTriangular ∧ ∀ i : Fin k, (A ^ m) i i = (A i i) ^ m := by
  induction m with
  | zero =>
    refine ⟨?_, fun i ↦ by simp⟩
    intro i j hij; have hlt : j.1 < i.1 := hij
    rw [pow_zero, Matrix.one_apply_ne (fun h ↦ by have := congrArg Fin.val h; omega)]
  | succ m ih =>
    rw [pow_succ]; refine ⟨isUpperTriangular_mul_of_ut ih.1 hA, fun i ↦ ?_⟩
    rw [mul_diag_of_ut ih.1 hA, ih.2, pow_succ]

private lemma commute_sub_pow_eq_mul_geom_sum {R : Type*} [Ring R] {a b : R}
    (hcomm : Commute a b) (p : ℕ) :
    a ^ p - b ^ p = (a - b) * ∑ m ∈ Finset.range p, a ^ m * b ^ (p - 1 - m) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_add]
    have hpull : (a - b) * ∑ m ∈ Finset.range p, a ^ m * b ^ (p - m) =
        ((a - b) * ∑ m ∈ Finset.range p, a ^ m * b ^ (p - 1 - m)) * b := by
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < p := Finset.mem_range.mp hm
      rw [show p - m = (p - 1 - m) + 1 by omega, pow_succ]; simp only [mul_assoc]
    rw [hpull, ← ih, pow_succ', pow_succ', sub_mul, sub_mul,
      (Commute.self_pow b p).eq, (hcomm.symm.pow_right p).eq]
    simp only [sub_eq_add_neg]; abel

theorem eq_jordanBlockRoot_of_pow_eq {lam : ℂ} (hlam : lam ≠ 0) {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    {Y : Matrix (Fin k) (Fin k) ℂ} (hY : Y ^ p = jordanBlock lam k) :
    ∃! μ : ℂ, μ ^ p = lam ∧ Y = jordanBlockRoot lam μ k p := by
  have hcomm_J : Commute Y (jordanBlock lam k) := hY ▸ Commute.self_pow Y p
  have hcomm_N : Commute Y (jordanBlock 0 k) := by
    rw [(jordanBlock_sub_smul_eq lam k).symm]
    exact hcomm_J.sub_right (Commute.smul_right (Commute.one_right Y) lam)
  obtain ⟨hutY, htoepY⟩ := upperToeplitz_of_commute_zeroBlock hcomm_N
  let i₀ : Fin k := ⟨0, hk⟩; let μ₀ : ℂ := Y i₀ i₀
  have hμ₀_pow : μ₀ ^ p = lam := by
    have h00 := congrFun (congrFun hY i₀) i₀
    rwa [(pow_ut_and_diag hutY p).2 i₀, jordanBlock_apply_diag] at h00
  have hμ₀_ne : μ₀ ≠ 0 := fun h0 ↦ hlam (by rw [← hμ₀_pow, h0, zero_pow (by omega)])
  let R₀ := jordanBlockRoot lam μ₀ k p
  have hY_poly : Y = ∑ r ∈ Finset.range k,
      (if hr : r < k then Y i₀ ⟨r, hr⟩ else 0) • (jordanBlock 0 k) ^ r := by
    ext i j; have hi2 := i.2; have hj2 := j.2
    rw [Matrix.sum_apply]
    simp_rw [Matrix.smul_apply, PaperLib.Matrix.jordanBlock_zero_pow_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    by_cases hij : i.1 ≤ j.1
    · rw [Finset.sum_eq_single (j.1 - i.1)]
      · have hr : j.1 - i.1 < k := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i.1 + (j.1 - i.1) = j.1) h]
        split_ifs; exact htoepY i j hij
      · intro r _ hr; exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : r = j.1 - i.1) hr
      · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
    · rw [hutY (show j.1 < i.1 by omega), eq_comm]
      exact Finset.sum_eq_zero fun r _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (by omega : i.1 ≤ j.1) hij
  have hcomm_YR : Commute Y R₀ := by
    rw [hY_poly]; dsimp only [R₀]; rw [jordanBlockRoot_eq_sum_pow_zeroBlock]
    refine Commute.sum_left _ _ _ fun r _ ↦ Commute.sum_right _ _ _ fun s _ ↦ ?_
    exact Commute.smul_left (Commute.smul_right (Commute.pow_pow (Commute.refl _) r s) _) _
  let S : Matrix (Fin k) (Fin k) ℂ := ∑ m ∈ Finset.range p, Y ^ m * R₀ ^ (p - 1 - m)
  have hS_ut : S.IsUpperTriangular := fun i j hij ↦ by
    dsimp only [S]; rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun m _ ↦ isUpperTriangular_mul_of_ut (pow_ut_and_diag hutY m).1
      (pow_ut_and_diag (jordanBlockRoot_isUpperTriangular lam μ₀ k p) (p - 1 - m)).1 hij
  have hS_diag : ∀ i : Fin k, S i i = (p : ℂ) * μ₀ ^ (p - 1) := fun i ↦ by
    dsimp only [S]; rw [Matrix.sum_apply]
    have hterm : ∀ m ∈ Finset.range p, (Y ^ m * R₀ ^ (p - 1 - m)) i i = μ₀ ^ (p - 1) := by
      intro m hm; have hm_lt := Finset.mem_range.mp hm
      rw [mul_diag_of_ut (pow_ut_and_diag hutY m).1
          (pow_ut_and_diag (jordanBlockRoot_isUpperTriangular lam μ₀ k p) (p - 1 - m)).1,
        (pow_ut_and_diag hutY m).2 i,
        (pow_ut_and_diag (jordanBlockRoot_isUpperTriangular lam μ₀ k p) (p - 1 - m)).2 i,
        show Y i i = μ₀ by rw [htoepY i i le_rfl]; congr 1; exact Fin.ext (by simp [i₀]),
        jordanBlockRoot_apply_diag, ← pow_add, show m + (p - 1 - m) = p - 1 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hS_unit : IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hS_ut]
    simp only [hS_diag, Finset.prod_const, Finset.card_univ, isUnit_iff_ne_zero, ne_eq]
    exact pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hμ₀_ne))
  have hprod_zero : (Y - R₀) * S = 0 := by
    rw [← commute_sub_pow_eq_mul_geom_sum hcomm_YR p, hY,
      jordanBlockRoot_pow hlam hμ₀_pow k hp, sub_self]
  have hY_eq : Y = R₀ := by
    have hSdet := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
    have hmul := congrArg (· * S⁻¹) hprod_zero
    rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSdet, Matrix.mul_one, Matrix.zero_mul,
      sub_eq_zero] at hmul
  refine ⟨μ₀, ⟨hμ₀_pow, hY_eq⟩, ?_⟩
  rintro μ ⟨_, rfl⟩; dsimp only [μ₀]; simp

end JordanBlockRoot

section HighamLin

/-- Theorem `\label{thm:complex_singular_roots}`: if `A = B ^ p` (`1 ≤ p`) and `A` has Jordan
canonical form `Z⁻¹ * A * Z = J_*(A) ⊕ N(A)` with `IsUnit J_*(A)` and `IsNilpotent N(A)`, then
`B = Z * (X₁ ⊕ X₀) * Z⁻¹` where `X₁ ^ p = J_*(A)` and `X₀ ^ p = N(A)`. -/
theorem thm_complex_singular_roots {n₁ n₀ n p : ℕ} (_hp : 1 ≤ p)
    {A B Z : Matrix (Fin n) (Fin n) ℂ} (hZ : IsUnit Z) (hAB : A = B ^ p)
    {J_star : Matrix (Fin n₁) (Fin n₁) ℂ} {N_zero : Matrix (Fin n₀) (Fin n₀) ℂ}
    (e : Fin n₁ ⊕ Fin n₀ ≃ Fin n) (hJ_unit : IsUnit J_star) (hN_nil : IsNilpotent N_zero)
    (hJCF : Z⁻¹ * A * Z = directSumMatrix J_star N_zero e) :
    ∃ (X₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (X₀ : Matrix (Fin n₀) (Fin n₀) ℂ),
      X₁ ^ p = J_star ∧ X₀ ^ p = N_zero ∧ B = Z * directSumMatrix X₁ X₀ e * Z⁻¹ := by
  have hZdet := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  let Y : Matrix (Fin n) (Fin n) ℂ := Z⁻¹ * B * Z
  have hY_pow : Y ^ p = directSumMatrix J_star N_zero e := by
    rw [conj_pow_left hZdet p, ← hAB, hJCF]
  have hcomm_D : Commute Y (directSumMatrix J_star N_zero e) := hY_pow ▸ Commute.self_pow Y p
  let X₁ : Matrix (Fin n₁) (Fin n₁) ℂ := Matrix.of fun i j ↦ Y (e (.inl i)) (e (.inl j))
  let X₀ : Matrix (Fin n₀) (Fin n₀) ℂ := Matrix.of fun i j ↦ Y (e (.inr i)) (e (.inr j))
  let Y₁₀ : Matrix (Fin n₁) (Fin n₀) ℂ := Matrix.of fun i j ↦ Y (e (.inl i)) (e (.inr j))
  let Y₀₁ : Matrix (Fin n₀) (Fin n₁) ℂ := Matrix.of fun i j ↦ Y (e (.inr i)) (e (.inl j))
  have h10_eq : Y₁₀ * N_zero = J_star * Y₁₀ := by
    ext i j; have hc := congrFun (congrFun hcomm_D (e (.inl i))) (e (.inr j))
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type, Matrix.mul_apply, ← e.sum_comp,
      Fintype.sum_sum_type] at hc
    simp only [directSumMatrix_apply_inl_inr, mul_zero, Finset.sum_const_zero, zero_add,
      directSumMatrix_apply_inr_inr, directSumMatrix_apply_inl_inl] at hc
    simpa [Matrix.mul_apply, Y₁₀] using hc
  have h01_eq : Y₀₁ * J_star = N_zero * Y₀₁ := by
    ext i j; have hc := congrFun (congrFun hcomm_D (e (.inr i))) (e (.inl j))
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type, Matrix.mul_apply, ← e.sum_comp,
      Fintype.sum_sum_type] at hc
    simp only [directSumMatrix_apply_inl_inl, directSumMatrix_apply_inr_inl, mul_zero,
      Finset.sum_const_zero, add_zero, directSumMatrix_apply_inr_inr] at hc
    simpa [Matrix.mul_apply, Y₀₁] using hc
  obtain ⟨m, hm⟩ := hN_nil
  have h10_zero : Y₁₀ = 0 := by
    have hpow : ∀ t : ℕ, J_star ^ t * Y₁₀ = Y₁₀ * N_zero ^ t := fun t ↦ by
      induction t with | zero => simp | succ t ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, ← h10_eq, Matrix.mul_assoc,
          ← pow_succ']
    have hm0 : J_star ^ m * Y₁₀ = 0 := by rw [hpow m, hm, Matrix.mul_zero]
    have hJdet := (Matrix.isUnit_iff_isUnit_det _).mp (hJ_unit.pow m)
    have hmul := congrArg ((J_star ^ m)⁻¹ * ·) hm0
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJdet, Matrix.one_mul,
      Matrix.mul_zero] at hmul
  have h01_zero : Y₀₁ = 0 := by
    have hpow : ∀ t : ℕ, Y₀₁ * J_star ^ t = N_zero ^ t * Y₀₁ := fun t ↦ by
      induction t with | zero => simp | succ t ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h01_eq, ← Matrix.mul_assoc,
          ← pow_succ]
    have hm0 : Y₀₁ * J_star ^ m = 0 := by rw [hpow m, hm, Matrix.zero_mul]
    have hJdet := (Matrix.isUnit_iff_isUnit_det _).mp (hJ_unit.pow m)
    have hmul := congrArg (· * (J_star ^ m)⁻¹) hm0
    rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJdet, Matrix.mul_one, Matrix.zero_mul] at hmul
  have hY_ds : Y = directSumMatrix X₁ X₀ e := by
    ext p q; obtain ⟨a, rfl⟩ := e.surjective p; obtain ⟨b, rfl⟩ := e.surjective q
    rcases a with i | i <;> rcases b with j | j
    · simp [X₁]
    · simpa [Y₁₀] using congrFun (congrFun h10_zero i) j
    · simpa [Y₀₁] using congrFun (congrFun h01_zero i) j
    · simp [X₀]
  have hpair := directSumMatrix_injective (R := ℂ) e
    (show (fun p : Matrix (Fin n₁) (Fin n₁) ℂ × Matrix (Fin n₀) (Fin n₀) ℂ ↦
        directSumMatrix p.1 p.2 e) (X₁ ^ p, X₀ ^ p) =
      (fun p ↦ directSumMatrix p.1 p.2 e) (J_star, N_zero) by
      dsimp only; rw [← directSumMatrix_pow, ← hY_ds, hY_pow])
  exact ⟨X₁, X₀, congrArg Prod.fst hpair, congrArg Prod.snd hpair,
    (conj_eq_iff_eq_conj hZdet).mp hY_ds⟩

private lemma map_succAbove_eq_erase {α : Type*} [DecidableEq α] {t : ℕ} (h : Fin (t + 1) → α)
    (i₀ : Fin (t + 1)) :
    Finset.univ.val.map (h ∘ i₀.succAbove) = (Finset.univ.val.map h).erase (h i₀) := by
  ext x
  have her : Multiset.count x ((Finset.univ.val.map h).erase (h i₀)) =
      if x = h i₀ then Multiset.count x (Finset.univ.val.map h) - 1
      else Multiset.count x (Finset.univ.val.map h) := by
    by_cases hx : x = h i₀
    · subst hx; simp
    · simp [hx]
  rw [her]
  have hcnt : ∀ {m : ℕ} (g : Fin m → α),
      Multiset.count x (Finset.univ.val.map g) = ∑ r : Fin m, if x = g r then 1 else 0 := fun g ↦ by
    rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.card_filter]
  rw [hcnt, hcnt, Fin.sum_univ_succAbove (fun r ↦ if x = h r then 1 else 0) i₀]
  dsimp only [Function.comp_apply]
  split_ifs with hx <;> omega

private lemma exists_perm_of_multiset_map_eq {α : Type*} :
    ∀ {k m : ℕ} (f : Fin k → α) (g : Fin m → α),
      Finset.univ.val.map f = Finset.univ.val.map g → ∃ σ : Fin k ≃ Fin m, ∀ r, g (σ r) = f r
  | 0, m, f, g, h => by
    have hm0 : m = 0 := by simpa using (congrArg Multiset.card h).symm
    subst hm0; exact ⟨Equiv.equivOfIsEmpty _ _, fun r ↦ r.elim0⟩
  | d + 1, m, f, g, h => by
    classical
    have hm_pos : 0 < m := by have hc := congrArg Multiset.card h; simp at hc; omega
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨j₀, _, hj₀⟩ := Multiset.mem_map.mp (h ▸ Multiset.mem_map.mpr
      ⟨0, Finset.mem_univ _, rfl⟩)
    have hsub : Finset.univ.val.map (f ∘ Fin.succ) =
        Finset.univ.val.map (g ∘ j₀.succAbove) := by
      rw [← Fin.succAbove_zero, map_succAbove_eq_erase f 0, map_succAbove_eq_erase g j₀, h, hj₀]
    obtain ⟨σ', hσ'⟩ := exists_perm_of_multiset_map_eq (f ∘ Fin.succ) (g ∘ j₀.succAbove) hsub
    let invF : Fin (m' + 1) → Fin (d + 1) := fun y ↦
      if hy : y = j₀ then 0 else (σ'.symm (Classical.choose (Fin.exists_succAbove_eq hy))).succ
    have hinv_ne : ∀ y (hy : y ≠ j₀),
        invF y = (σ'.symm (Classical.choose (Fin.exists_succAbove_eq hy))).succ := fun y hy ↦ by
      dsimp only [invF]
      split_ifs with h
      · exact absurd h hy
      · rfl
    refine ⟨{
      toFun := Fin.cases j₀ (fun i ↦ j₀.succAbove (σ' i))
      invFun := invF
      left_inv := fun r ↦ Fin.cases (by
        dsimp only [Fin.cases_zero, invF]; exact dite_eq_left_iff.mpr fun h ↦ absurd rfl h)
        (fun i ↦ by
          have hne : j₀.succAbove (σ' i) ≠ j₀ := Fin.succAbove_ne j₀ (σ' i)
          dsimp only [Fin.cases_succ]
          rw [hinv_ne _ hne]
          congr 1
          rw [Fin.succAbove_right_injective.eq_iff.mp
            (Classical.choose_spec (Fin.exists_succAbove_eq hne)), Equiv.symm_apply_apply]) r
      right_inv := fun y ↦ by
        by_cases hy : y = j₀
        · subst hy
          have h0 : invF y = 0 := by
            dsimp only [invF]; exact dite_eq_left_iff.mpr fun h ↦ absurd rfl h
          dsimp only; rw [h0, Fin.cases_zero]
        · dsimp only; rw [hinv_ne y hy, Fin.cases_succ, Equiv.apply_symm_apply]
          exact Classical.choose_spec (Fin.exists_succAbove_eq hy)
    }, fun r ↦ Fin.cases hj₀ (fun i ↦ hσ' i) r⟩

private lemma multiset_pair_eq_of_filter_map_eq {m₁ m₂ : ℕ}
    (l₁ : Fin m₁ → ℂ) (sz₁ : Fin m₁ → ℕ) (hsz₁ : ∀ r, 0 < sz₁ r)
    (l₂ : Fin m₂ → ℂ) (sz₂ : Fin m₂ → ℕ) (hsz₂ : ∀ r, 0 < sz₂ r)
    (h : ∀ z : ℂ, (Finset.univ.val.filter (fun r ↦ l₁ r = z)).map sz₁ =
      (Finset.univ.val.filter (fun r ↦ l₂ r = z)).map sz₂) :
    Finset.univ.val.map (fun r ↦ (l₁ r, sz₁ r)) =
      Finset.univ.val.map (fun r ↦ (l₂ r, sz₂ r)) := by
  ext ⟨z, s⟩; by_cases hs0 : s = 0
  · subst hs0
    rw [Multiset.count_eq_zero.mpr (fun hm ↦ by
        obtain ⟨r, _, h1⟩ := Multiset.mem_map.mp hm
        exact Nat.lt_irrefl 0 ((Prod.mk.inj h1).2 ▸ hsz₁ r)),
      Multiset.count_eq_zero.mpr (fun hm ↦ by
        obtain ⟨r, _, h1⟩ := Multiset.mem_map.mp hm
        exact Nat.lt_irrefl 0 ((Prod.mk.inj h1).2 ▸ hsz₂ r))]
  · have hcnt : ∀ {t : ℕ} (l : Fin t → ℂ) (sz : Fin t → ℕ),
        Multiset.count (z, s) (Finset.univ.val.map fun r ↦ (l r, sz r)) =
          ((Finset.univ.val.filter fun r ↦ l r = z).map sz).count s := by
      intro t l sz; simp only [Multiset.count_map, Multiset.filter_filter]
      congr 1; ext r; simp [Prod.mk.injEq, and_comm, eq_comm]
    rw [hcnt, hcnt, h z]

private lemma exists_conj_sigmaBlockDiagEquiv_of_jcfBlockSizes_eq {m n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (lam : Fin m → ℂ) (sizes : Fin m → ℕ)
    (hsizes : ∀ r, 0 < sizes r) (e : (Σ r, Fin (sizes r)) ≃ Fin n)
    (hsz : ∀ z : ℂ, jcfBlockSizes z M = (Finset.univ.val.filter (fun r ↦ lam r = z)).map sizes) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      IsUnit U ∧ U⁻¹ * M * U = sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e := by
  classical
  obtain ⟨m₂, lam₂, sizes₂, hsizes₂, e₂, Z₂, hZ₂, hJ₂⟩ := exists_jcf_sigmaBlockDiagEquiv M
  have hpairs := multiset_pair_eq_of_filter_map_eq lam₂ sizes₂ hsizes₂ lam sizes hsizes fun z ↦ by
    rw [← jcfBlockSizes_sigmaBlockDiagEquiv_jordanBlock lam₂ sizes₂ hsizes₂ e₂ z,
      ← hJ₂, jcfBlockSizes_conj z M Z₂ hZ₂, hsz z]
  obtain ⟨σ, hσ⟩ := exists_perm_of_multiset_map_eq
    (fun r ↦ (lam r, sizes r)) (fun r ↦ (lam₂ r, sizes₂ r)) hpairs.symm
  have hlam_eq : ∀ r, lam₂ (σ r) = lam r := fun r ↦ (Prod.mk.inj (hσ r)).1
  have hsz_eq : ∀ r, sizes₂ (σ r) = sizes r := fun r ↦ (Prod.mk.inj (hσ r)).2
  let π : (Σ r, Fin (sizes r)) ≃ (Σ r₂, Fin (sizes₂ r₂)) :=
    Equiv.sigmaCongr σ fun r ↦ finCongr (hsz_eq r).symm
  let τ : Fin n ≃ Fin n := e.symm.trans (π.trans e₂)
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if τ j = i then 1 else 0
  have hPT : Pᵀ * P = 1 ∧ P * Pᵀ = 1 := by
    constructor <;> (ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply])
    · rw [Finset.sum_eq_single (τ i)]
      · simp [P, eq_comm]
      · intro b _ hb; simp [P, Ne.symm hb]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Finset.sum_eq_single (τ.symm j)]
      · simp [P, eq_comm]
      · intro b _ hb
        simp [P, show τ b ≠ j from fun h ↦ hb ((Equiv.symm_apply_eq τ).mpr h.symm).symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨Z₂ * P, hZ₂.mul (isUnit_iff_exists_inv.mpr ⟨Pᵀ, hPT.2⟩), ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hPT.1]
  calc Pᵀ * Z₂⁻¹ * M * (Z₂ * P) = Pᵀ * (Z₂⁻¹ * M * Z₂) * P := by simp only [Matrix.mul_assoc]
    _ = Pᵀ * sigmaBlockDiagEquiv (fun r₂ ↦ jordanBlock (lam₂ r₂) (sizes₂ r₂)) e₂ * P := by rw [hJ₂]
    _ = sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e := by
        ext p q; obtain ⟨⟨r₁, p₁⟩, rfl⟩ := e.surjective p; obtain ⟨⟨r₂, q₂⟩, rfl⟩ := e.surjective q
        simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, mul_ite, mul_one,
          mul_zero, ite_mul, one_mul, zero_mul]
        have hπ : ∀ r x, π ⟨r, x⟩ = ⟨σ r, finCongr (hsz_eq r).symm x⟩ := fun _ _ ↦ rfl
        rw [Finset.sum_eq_single (τ (e ⟨r₂, q₂⟩))]
        · rw [Finset.sum_eq_single (τ (e ⟨r₁, p₁⟩))]
          · simp only [τ, Equiv.trans_apply, e.symm_apply_apply, hπ, ↓reduceIte]
            by_cases hr : r₁ = r₂
            · subst hr; rw [sigmaBlockDiagEquiv_apply_eq, sigmaBlockDiagEquiv_apply_eq, hlam_eq]
              simp [jordanBlock_apply]
            · rw [sigmaBlockDiagEquiv_apply_ne _ e₂ (fun h ↦ hr (σ.injective h)),
                sigmaBlockDiagEquiv_apply_ne _ e hr]
          · intro b _ hb; simp [Ne.symm hb]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro b _ hb; simp [Ne.symm hb]
        · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma isUnit_conj_left {n : ℕ} {Z M : Matrix (Fin n) (Fin n) ℂ} (hZ : IsUnit Z)
    (hM : IsUnit M) : IsUnit (Z⁻¹ * M * Z) := by
  have hZdet := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hMdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv]
  exact (hZdet.ringInverse.mul hMdet).mul hZdet

private lemma jcfBlockSizes_eq_zero_of_isUnit_sub {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} {z : ℂ}
    (hu : IsUnit (M - z • 1)) : jcfBlockSizes z M = 0 := by
  refine (eq_jcfBlockSizes_of_finrank_ker_pow_eq z M (by simp) fun j ↦ ?_).symm
  simp only [Multiset.map_zero, Multiset.sum_zero]
  have hpow_u := (Matrix.isUnit_iff_isUnit_det _).mp (hu.pow j)
  have hker0 : LinearMap.ker ((M.mulVecLin - z • (1 : Module.End ℂ (Fin k → ℂ))) ^ j) = ⊥ := by
    rw [eq_bot_iff]; intro v hv; rw [LinearMap.mem_ker] at hv
    have hlin : ∀ t : ℕ, ((M.mulVecLin - z • (1 : Module.End ℂ (Fin k → ℂ))) ^ t) v =
        ((M - z • 1) ^ t) *ᵥ v := fun t ↦ by
      induction t with
      | zero => rw [pow_zero, pow_zero, one_apply_eq_self, Matrix.one_mulVec]
      | succ d ih =>
        rw [pow_succ']
        change (M.mulVecLin - z • (1 : Module.End ℂ (Fin k → ℂ)))
          (((M.mulVecLin - z • (1 : Module.End ℂ (Fin k → ℂ))) ^ d) v) = _
        rw [ih, pow_succ', ← Matrix.mulVec_mulVec]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
          Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hlin j] at hv
    have hmul := congrArg (((M - z • 1) ^ j)⁻¹ *ᵥ ·) hv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hpow_u, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
  rw [hker0, finrank_bot]

private lemma jcfBlockSizes_eq_singleton_of_sub_pow_ne_zero {k : ℕ} (_hk : 1 ≤ k)
    {M : Matrix (Fin k) (Fin k) ℂ} {z : ℂ} (hchar : M.charpoly = (X - C z) ^ k)
    (hne : (M - z • 1) ^ (k - 1) ≠ 0) : jcfBlockSizes z M = {k} := by
  have hsum : (jcfBlockSizes z M).sum = k := by
    rw [sum_jcfBlockSizes_eq_algMult, algMult_def, hchar, Polynomial.rootMultiplicity_X_sub_C_pow]
  have hpow_ne : (M.mulVecLin - z • (1 : Module.End ℂ (Fin k → ℂ))) ^ (k - 1) ≠ 0 := by
    intro h0; apply hne; ext i j
    have hv := congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) i
    have hlin : ∀ t : ℕ, ((M.mulVecLin - z • (1 : Module.End ℂ (Fin k → ℂ))) ^ t)
        (Pi.single j 1) = ((M - z • 1) ^ t) *ᵥ (Pi.single j 1) := fun t ↦ by
      induction t with
      | zero => rw [pow_zero, pow_zero, one_apply_eq_self, Matrix.one_mulVec]
      | succ t ih =>
        rw [pow_succ']
        change (M.mulVecLin - z • (1 : Module.End ℂ (Fin k → ℂ)))
          (((M.mulVecLin - z • (1 : Module.End ℂ (Fin k → ℂ))) ^ t) (Pi.single j 1)) = _
        rw [ih, pow_succ', ← Matrix.mulVec_mulVec]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
          Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hlin] at hv; simpa [Matrix.mulVec_single] using hv
  have hlt_k : ((jcfBlockSizes z M).map (min (k - 1))).sum < k := by
    rw [← finrank_ker_sub_pow_eq_sum_jcfBlockSizes]
    have hlt := Submodule.finrank_lt (fun htop ↦ hpow_ne (LinearMap.ker_eq_top.mp htop))
    simpa [Module.finrank_fin_fun] using hlt
  have hex_ge : ∃ b ∈ jcfBlockSizes z M, k ≤ b := by
    by_contra hall; push Not at hall
    have heq : (jcfBlockSizes z M).map (min (k - 1)) = jcfBlockSizes z M := by
      simpa using Multiset.map_congr rfl fun b hb ↦ min_eq_right (Nat.le_sub_one_of_lt (hall b hb))
    rw [heq, hsum] at hlt_k; exact Nat.lt_irrefl k hlt_k
  obtain ⟨b, hb_mem, hkb⟩ := hex_ge
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hb_mem
  have hs_sum : b + s.sum = k := by simpa [hs] using hsum
  have hs0 : s = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
    have hle_x := Multiset.le_sum_of_mem hx
    have hpos_x := jcfBlockSizes_pos z M (hs ▸ Multiset.mem_cons_of_mem hx)
    omega
  subst hs0; simp only [Multiset.sum_zero, add_zero] at hs_sum; rw [hs, hs_sum]; rfl

private lemma jcfBlockSizes_pow_root_aux {μ : ℂ} (_hμ : μ ≠ 0) {k p : ℕ}
    (hk : 1 ≤ k) (_hp : 1 ≤ p) {M : Matrix (Fin k) (Fin k) ℂ}
    (hMp : M ^ p = jordanBlock (μ ^ p) k) : (M - μ • 1) ^ (k - 1) ≠ 0 := by
  let S : Matrix (Fin k) (Fin k) ℂ := ∑ m ∈ Finset.range p,
    M ^ m * (μ • (1 : Matrix (Fin k) (Fin k) ℂ)) ^ (p - 1 - m)
  have hcomm : Commute M (μ • (1 : Matrix (Fin k) (Fin k) ℂ)) :=
    Commute.smul_right (Commute.one_right M) μ
  have hdiff : (jordanBlock 0 k) ^ (k - 1) = (M - μ • 1) ^ (k - 1) * S ^ (k - 1) := by
    have h1 : jordanBlock 0 k = M ^ p - (μ • (1 : Matrix (Fin k) (Fin k) ℂ)) ^ p := by
      rw [hMp, _root_.smul_pow, one_pow, jordanBlock_sub_smul_eq]
    have hcommS : Commute (M - μ • 1) S :=
      Commute.sum_right _ _ _ fun m _ ↦ Commute.mul_right
        (Commute.sub_left (Commute.self_pow M m) (Commute.smul_left (Commute.one_left _) μ))
        (Commute.sub_left (hcomm.pow_right _) (Commute.smul_left (Commute.one_left _) _))
    rw [h1, commute_sub_pow_eq_mul_geom_sum hcomm p, hcommS.mul_pow]
  intro h0; rw [h0, zero_mul] at hdiff
  have h0k := congrFun (congrFun hdiff ⟨0, hk⟩) ⟨k - 1, by omega⟩
  rw [PaperLib.Matrix.jordanBlock_zero_pow_apply, Matrix.zero_apply] at h0k
  simp [show 0 + (k - 1) = k - 1 by omega] at h0k

private lemma jcfBlockSizes_jordanBlock_pow {μ : ℂ} (hμ : μ ≠ 0) {k p : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (z : ℂ) :
    jcfBlockSizes z ((jordanBlock μ k) ^ p) = if z = μ ^ p then {k} else 0 := by
  have hutJ := jordanBlock_isUpperTriangular μ k
  split_ifs with hz
  · subst hz
    refine jcfBlockSizes_eq_singleton_of_sub_pow_ne_zero hk ?_ ?_
    · rw [Matrix.charpoly_of_isUpperTriangular _ (pow_ut_and_diag hutJ p).1]
      simp [(pow_ut_and_diag hutJ p).2, Finset.prod_const, Finset.card_univ]
    · let S : Matrix (Fin k) (Fin k) ℂ := ∑ m ∈ Finset.range p,
        (jordanBlock μ k) ^ m * (μ • (1 : Matrix (Fin k) (Fin k) ℂ)) ^ (p - 1 - m)
      have hut1 : (μ • (1 : Matrix (Fin k) (Fin k) ℂ)).IsUpperTriangular := fun i j hij ↦ by
        have hlt : j.1 < i.1 := hij
        rw [Matrix.smul_apply, Matrix.one_apply_ne (fun h ↦ by
          have := congrArg Fin.val h; omega), smul_zero]
      have hSut : S.IsUpperTriangular := fun i j hij ↦ by
        dsimp only [S]; rw [Matrix.sum_apply]
        exact Finset.sum_eq_zero fun m _ ↦ isUpperTriangular_mul_of_ut (pow_ut_and_diag hutJ m).1
          (pow_ut_and_diag hut1 (p - 1 - m)).1 hij
      have hSunit : IsUnit S := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hSut]
        have hd : ∀ i : Fin k, S i i = (p : ℂ) * μ ^ (p - 1) := fun i ↦ by
          dsimp only [S]; rw [Matrix.sum_apply]
          have ht : ∀ m ∈ Finset.range p,
              ((jordanBlock μ k) ^ m * (μ • (1 : Matrix (Fin k) (Fin k) ℂ)) ^ (p - 1 - m)) i i =
                μ ^ (p - 1) := fun m hm ↦ by
            have hm_lt := Finset.mem_range.mp hm
            rw [mul_diag_of_ut (pow_ut_and_diag hutJ m).1 (pow_ut_and_diag hut1 (p - 1 - m)).1,
              (pow_ut_and_diag hutJ m).2, (pow_ut_and_diag hut1 (p - 1 - m)).2]
            simp [← pow_add, show m + (p - 1 - m) = p - 1 by omega]
          rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp only [hd, Finset.prod_const, Finset.card_univ, isUnit_iff_ne_zero, ne_eq]
        exact pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hμ))
      have hdiff : (jordanBlock μ k) ^ p - (μ ^ p) • (1 : Matrix (Fin k) (Fin k) ℂ) =
          jordanBlock 0 k * S := by
        rw [show (μ ^ p) • (1 : Matrix (Fin k) (Fin k) ℂ) =
          (μ • (1 : Matrix (Fin k) (Fin k) ℂ)) ^ p by rw [_root_.smul_pow, one_pow],
          commute_sub_pow_eq_mul_geom_sum (Commute.smul_right (Commute.one_right _) μ) p,
          jordanBlock_sub_smul_eq]
      have hcommS : Commute (jordanBlock 0 k) S :=
        Commute.sum_right _ _ _ fun m _ ↦ Commute.mul_right
          ((jordanBlock_sub_smul_eq μ k) ▸
            (Commute.sub_left (Commute.self_pow (jordanBlock μ k) m)
              (Commute.smul_left (Commute.one_left _) μ)))
          ((jordanBlock_sub_smul_eq μ k) ▸
            (Commute.sub_left
              (Commute.pow_right (Commute.smul_right (Commute.one_right _) μ) (p - 1 - m))
              (Commute.smul_left (Commute.one_left _) μ)))
      intro h0; rw [hdiff, hcommS.mul_pow] at h0
      have hSdet := (Matrix.isUnit_iff_isUnit_det _).mp (hSunit.pow (k - 1))
      have hmul := congrArg (· * (S ^ (k - 1))⁻¹) h0
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSdet, Matrix.mul_one, Matrix.zero_mul] at hmul
      have h0k := congrFun (congrFun hmul ⟨0, hk⟩) ⟨k - 1, by omega⟩
      rw [PaperLib.Matrix.jordanBlock_zero_pow_apply, Matrix.zero_apply] at h0k
      simp [show 0 + (k - 1) = k - 1 by omega] at h0k
  · refine jcfBlockSizes_eq_zero_of_isUnit_sub ?_
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp [(pow_ut_and_diag hutJ p).2, sub_ne_zero.mpr (Ne.symm hz)]
    · intro i j hij; have hlt : j.1 < i.1 := hij
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (fun h ↦ by
        have := congrArg Fin.val h; omega), (pow_ut_and_diag hutJ p).1 hij]; simp

private lemma jcfBlockSizes_jordanBlockRoot {lam μ : ℂ} (hlam : lam ≠ 0) {k p : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hμ : μ ^ p = lam) (z : ℂ) :
    jcfBlockSizes z (jordanBlockRoot lam μ k p) = if z = μ then {k} else 0 := by
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hlam (by rw [← hμ, h0, zero_pow (by omega)])
  split_ifs with hz
  · rcases hz with rfl
    exact jcfBlockSizes_eq_singleton_of_sub_pow_ne_zero hk (charpoly_jordanBlockRoot lam z k p)
      (jcfBlockSizes_pow_root_aux hμ_ne hk hp (hμ ▸ jordanBlockRoot_pow hlam hμ k hp))
  · refine jcfBlockSizes_eq_zero_of_isUnit_sub ?_
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp [sub_ne_zero.mpr (Ne.symm hz)]
    · intro i j hij; have hlt : j.1 < i.1 := hij
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne (fun h ↦ by
        have := congrArg Fin.val h; omega), jordanBlockRoot_isUpperTriangular lam μ k p hij]; simp

/-- Theorem `\label{thm:higham_lin}` (all `p`-th roots): for nonsingular `A` (`IsUnit A`) with
Jordan canonical form `Z⁻¹ * A * Z = J = ⊕_{r=1}^m J_{m_r}(λ_r)` and `1 ≤ p`, a matrix `X`
satisfies `X ^ p = A` iff `X = Z * U * (⊕_{r=1}^m L_{m_r}(μ_r)) * U⁻¹ * Z⁻¹` for some root
branches `μ_r ^ p = λ_r` and an invertible matrix `U` commuting with `J`. -/
theorem thm_higham_lin_roots_iff {m n p : ℕ} (hp : 1 ≤ p)
    {A Z X : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) (hZ : IsUnit Z)
    {lam : Fin m → ℂ} {sizes : Fin m → ℕ} (hsizes : ∀ r, 0 < sizes r)
    (e : (Σ r, Fin (sizes r)) ≃ Fin n)
    (hJCF : Z⁻¹ * A * Z = sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e) :
    X ^ p = A ↔ ∃ (μ : Fin m → ℂ) (U : Matrix (Fin n) (Fin n) ℂ),
      (∀ r, μ r ^ p = lam r) ∧ IsUnit U ∧
        Commute U (sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e) ∧
        X = Z * U * sigmaBlockDiagEquiv
          (fun r ↦ jordanBlockRoot (lam r) (μ r) (sizes r) p) e * U⁻¹ * Z⁻¹ := by
  let J := sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e
  have hZdet := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hJ_unit : IsUnit J := by dsimp only [J]; rw [← hJCF]; exact isUnit_conj_left hZ hA
  have hlam_ne : ∀ r : Fin m, lam r ≠ 0 := fun r ↦
    ne_zero_of_isUnit_jordanBlock (hsizes r) ((isUnit_sigmaBlockDiagEquiv_iff _ e).mp hJ_unit r)
  constructor
  · intro hXp
    let Y : Matrix (Fin n) (Fin n) ℂ := Z⁻¹ * X * Z
    have hYp : Y ^ p = J := by rw [conj_pow_left hZdet p, hXp, hJCF]
    obtain ⟨m', μ', sz', hsz', eY, ZY, hZY, hJY⟩ := exists_jcf_sigmaBlockDiagEquiv Y
    have hZYdet := (Matrix.isUnit_iff_isUnit_det ZY).mp hZY
    have hYp_conj : ZY⁻¹ * J * ZY =
        sigmaBlockDiagEquiv (fun q ↦ (jordanBlock (μ' q) (sz' q)) ^ p) eY := by
      rw [← hYp, ← sigmaBlockDiagEquiv_pow, ← hJY, conj_pow_left hZYdet p]
    have hμ'_ne : ∀ q : Fin m', μ' q ≠ 0 := fun q ↦
      ne_zero_of_isUnit_jordanBlock (hsz' q)
        ((isUnit_pow_iff (by omega : p ≠ 0)).mp
          ((isUnit_sigmaBlockDiagEquiv_iff _ eY).mp
            (by rw [← hYp_conj]; exact isUnit_conj_left hZY hJ_unit) q))
    have hsum_ite : ∀ {t : ℕ} (f : Fin t → ℂ) (g : Fin t → ℕ) (w : ℂ),
        ∑ q : Fin t, (if w = f q then ({g q} : Multiset ℕ) else 0) =
          (Finset.univ.val.filter (fun q ↦ f q = w)).map g := by
      intro t f g w; rw [← Finset.sum_filter, Finset.sum_mk]
      have hflt : (Finset.univ.filter fun q ↦ w = f q).val =
          Finset.univ.val.filter fun q ↦ f q = w := by
        rw [Finset.filter_val]; congr 1; ext q; exact eq_comm
      rw [hflt]
      generalize Finset.univ.val.filter (fun q ↦ f q = w) = s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]
    have hpairs := multiset_pair_eq_of_filter_map_eq lam sizes hsizes
      (fun q ↦ μ' q ^ p) sz' hsz' fun z ↦ by
      have h1 := jcfBlockSizes_conj z J ZY hZY
      rw [hYp_conj, jcfBlockSizes_sigmaBlockDiagEquiv,
        jcfBlockSizes_sigmaBlockDiagEquiv_jordanBlock lam sizes hsizes e z] at h1
      rw [← h1]; simp_rw [fun q ↦ jcfBlockSizes_jordanBlock_pow (hμ'_ne q) (hsz' q) hp z]
      exact hsum_ite (fun q ↦ μ' q ^ p) sz' z
    obtain ⟨σ, hσ⟩ := exists_perm_of_multiset_map_eq
      (fun r ↦ (lam r, sizes r)) (fun q ↦ (μ' q ^ p, sz' q)) hpairs
    let μ : Fin m → ℂ := fun r ↦ μ' (σ r)
    have hμ : ∀ r, μ r ^ p = lam r := fun r ↦ (Prod.mk.inj (hσ r)).1
    have hsz_eq : ∀ r, sz' (σ r) = sizes r := fun r ↦ (Prod.mk.inj (hσ r)).2
    have hY_sz : ∀ w : ℂ, jcfBlockSizes w Y =
        (Finset.univ.val.filter (fun r ↦ μ r = w)).map sizes := fun w ↦ by
      rw [← jcfBlockSizes_conj w Y ZY hZY, hJY,
        jcfBlockSizes_sigmaBlockDiagEquiv_jordanBlock μ' sz' hsz' eY w]
      have hbij : Finset.univ.val.map (fun q ↦ (μ' q, sz' q)) =
          Finset.univ.val.map (fun r ↦ (μ r, sizes r)) := by
        ext x; simp only [Multiset.count_map, μ]
        rw [← Finset.filter_val, Finset.card_val, ← Finset.filter_val, Finset.card_val]
        exact Finset.card_bij (fun q _ ↦ σ.symm q)
          (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hq' := (Finset.mem_filter.mp hq).2
            simpa [← hsz_eq (σ.symm q), σ.apply_symm_apply] using hq'⟩)
          (fun _ _ _ _ h ↦ σ.symm.injective h)
          (fun r hr ↦ ⟨σ r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hr' := (Finset.mem_filter.mp hr).2
            simpa [hsz_eq r] using hr'⟩, σ.symm_apply_apply r⟩)
      ext s
      have hcnt : ∀ {t : ℕ} (l : Fin t → ℂ) (sz : Fin t → ℕ),
          ((Finset.univ.val.filter fun r ↦ l r = w).map sz).count s =
            Multiset.count (w, s) (Finset.univ.val.map fun r ↦ (l r, sz r)) := by
        intro t l sz; simp only [Multiset.count_map]
        congr 1; ext r; simp [Prod.mk.injEq, and_comm, eq_comm]
      rw [hcnt, hcnt, hbij]
    let L_blk := sigmaBlockDiagEquiv (fun r ↦ jordanBlockRoot (lam r) (μ r) (sizes r) p) e
    have hL_sz : ∀ w : ℂ, jcfBlockSizes w L_blk =
        (Finset.univ.val.filter (fun r ↦ μ r = w)).map sizes := fun w ↦ by
      dsimp only [L_blk]; rw [jcfBlockSizes_sigmaBlockDiagEquiv]
      simp_rw [fun r ↦ jcfBlockSizes_jordanBlockRoot (hlam_ne r) (hsizes r) hp (hμ r) w]
      exact hsum_ite μ sizes w
    obtain ⟨U₁, hU₁, hU₁_eq⟩ :=
      exists_conj_sigmaBlockDiagEquiv_of_jcfBlockSizes_eq Y μ sizes hsizes e hY_sz
    obtain ⟨U₂, hU₂, hU₂_eq⟩ :=
      exists_conj_sigmaBlockDiagEquiv_of_jcfBlockSizes_eq L_blk μ sizes hsizes e hL_sz
    let U := U₁ * U₂⁻¹
    have hU₁det := (Matrix.isUnit_iff_isUnit_det U₁).mp hU₁
    have hU₂det := (Matrix.isUnit_iff_isUnit_det U₂).mp hU₂
    have hU : IsUnit U := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_nonsing_inv]
      exact hU₁det.mul hU₂det.ringInverse
    have hUdet := (Matrix.isUnit_iff_isUnit_det U).mp hU
    have hY_eq : Y = U * L_blk * U⁻¹ := by
      have hU_mul : U * L_blk = Y * U := by
        calc U * L_blk = U₁ * (U₂⁻¹ * L_blk * U₂) * U₂⁻¹ := by
              dsimp only [U]; simp only [Matrix.mul_assoc]
              rw [Matrix.mul_nonsing_inv _ hU₂det, Matrix.mul_one]
          _ = U₁ * (U₁⁻¹ * Y * U₁) * U₂⁻¹ := by rw [hU₂_eq, ← hU₁_eq]
          _ = (U₁ * U₁⁻¹) * Y * (U₁ * U₂⁻¹) := by simp only [Matrix.mul_assoc]
          _ = Y * U := by rw [Matrix.mul_nonsing_inv _ hU₁det, Matrix.one_mul]
      rw [← conj_eq_iff_eq_conj hUdet]
      calc U⁻¹ * Y * U = U⁻¹ * (Y * U) := by simp only [Matrix.mul_assoc]
        _ = U⁻¹ * (U * L_blk) := by rw [hU_mul]
        _ = L_blk := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hUdet, Matrix.one_mul]
    have hLp : L_blk ^ p = J := by
      dsimp only [L_blk, J]; rw [sigmaBlockDiagEquiv_pow]
      exact congrArg (fun f ↦ sigmaBlockDiagEquiv f e)
        (funext fun r ↦ jordanBlockRoot_pow (hlam_ne r) (hμ r) (sizes r) hp)
    have hcomm : Commute U J := by
      have hJU : J = U * J * U⁻¹ := by
        conv_lhs => rw [← hYp]
        rw [hY_eq, conj_pow_right hUdet p, hLp]
      calc U * J = (U * J) * (U⁻¹ * U) := by rw [Matrix.nonsing_inv_mul _ hUdet, Matrix.mul_one]
        _ = (U * J * U⁻¹) * U := by simp only [Matrix.mul_assoc]
        _ = J * U := by rw [← hJU]
    refine ⟨μ, U, hμ, hU, hcomm, ?_⟩
    have hYX : Z⁻¹ * X * Z = Y := rfl
    rw [(conj_eq_iff_eq_conj hZdet).mp hYX, hY_eq]
    simp only [Matrix.mul_assoc, L_blk]
  · rintro ⟨μ, U, hμ, hU, hcomm, rfl⟩
    let L_blk := sigmaBlockDiagEquiv (fun r ↦ jordanBlockRoot (lam r) (μ r) (sizes r) p) e
    have hLp : L_blk ^ p = J := by
      dsimp only [L_blk, J]; rw [sigmaBlockDiagEquiv_pow]
      exact congrArg (fun f ↦ sigmaBlockDiagEquiv f e)
        (funext fun r ↦ jordanBlockRoot_pow (hlam_ne r) (hμ r) (sizes r) hp)
    have hUdet := (Matrix.isUnit_iff_isUnit_det U).mp hU
    have hZUdet := (Matrix.isUnit_iff_isUnit_det (Z * U)).mp (hZ.mul hU)
    have hrew : Z * U * L_blk * U⁻¹ * Z⁻¹ = (Z * U) * L_blk * (Z * U)⁻¹ := by
      rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
    rw [hrew, conj_pow_right hZUdet p, hLp, Matrix.mul_inv_rev]
    calc Z * U * J * (U⁻¹ * Z⁻¹) = Z * (U * J) * U⁻¹ * Z⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Z * (J * U) * U⁻¹ * Z⁻¹ := by rw [hcomm.eq]
      _ = Z * J * (U * U⁻¹) * Z⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Z * (Z⁻¹ * A * Z) * Z⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hUdet, Matrix.mul_one, hJCF]
      _ = A := ((conj_eq_iff_eq_conj hZdet).mp rfl).symm

/-- Theorem `\label{thm:higham_lin}` (consistent branch polynomial membership): whenever branches
`μ_r` are chosen consistently (`λ_i = λ_k → μ_i = μ_k`), the root
`Z * (⊕_{r=1}^m L_{m_r}(μ_r)) * Z⁻¹` is a polynomial in `A` (`∈ Algebra.adjoin ℂ {A}`). -/
theorem thm_higham_lin_consistent_mem_adjoin {m n p : ℕ}
    {A Z : Matrix (Fin n) (Fin n) ℂ} (hZ : IsUnit Z)
    {lam : Fin m → ℂ} {sizes : Fin m → ℕ} (_hsizes : ∀ r, 0 < sizes r)
    (e : (Σ r, Fin (sizes r)) ≃ Fin n)
    (hJCF : Z⁻¹ * A * Z = sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e)
    {μ : Fin m → ℂ} (hcons : ∀ r₁ r₂, lam r₁ = lam r₂ → μ r₁ = μ r₂) :
    Z * sigmaBlockDiagEquiv (fun r ↦ jordanBlockRoot (lam r) (μ r) (sizes r) p) e * Z⁻¹ ∈
      Algebra.adjoin ℂ {A} := by
  classical
  let Λ : Finset ℂ := Finset.univ.image lam
  let rOf : Λ → Fin m := fun a ↦ Classical.choose (Finset.mem_image.mp a.2)
  have hrOf : ∀ a : Λ, lam (rOf a) = a.1 :=
    fun a ↦ (Classical.choose_spec (Finset.mem_image.mp a.2)).2
  let g : Λ → ℂ := fun a ↦ μ (rOf a)
  have hg : ∀ r : Fin m, μ r = g ⟨lam r, Finset.mem_image_of_mem lam (Finset.mem_univ r)⟩ :=
    fun r ↦ hcons r (rOf ⟨lam r, Finset.mem_image_of_mem lam (Finset.mem_univ r)⟩)
      (hrOf ⟨lam r, Finset.mem_image_of_mem lam (Finset.mem_univ r)⟩).symm
  let Q : Λ → ℂ[X] := fun a ↦ ∏ b ∈ Λ.attach.erase a, (X - C b.1) ^ n
  have hcop : ∀ a : Λ, IsCoprime ((X - C a.1) ^ n) (Q a) := fun a ↦
    IsCoprime.prod_right fun b hb ↦ (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
        (Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hb).symm)))).pow
  choose S R hSR using fun a : Λ ↦ hcop a
  let B : Λ → ℂ[X] := fun a ↦ ∑ t ∈ Finset.range n,
    (g a * Ring.choose ((p : ℂ)⁻¹) t * a.1 ^ (-(t : ℤ))) • (X - C a.1) ^ t
  let P : ℂ[X] := ∑ a : Λ, R a * Q a * B a
  let J := sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e
  let L_blk := sigmaBlockDiagEquiv (fun r ↦ jordanBlockRoot (lam r) (μ r) (sizes r) p) e
  have haeval_J : Polynomial.aeval J P = L_blk := by
    rw [aeval_sigmaBlockDiagEquiv]; congr 1; ext r
    let a₀ : Λ := ⟨lam r, Finset.mem_image_of_mem lam (Finset.mem_univ r)⟩
    have hle : sizes r ≤ n := by
      have hinj : Function.Injective (fun x : Fin (sizes r) ↦ e ⟨r, x⟩) :=
        fun x y h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2
      simpa using Fintype.card_le_of_injective _ hinj
    have hnil : (jordanBlock (lam r) (sizes r) -
        algebraMap ℂ (Matrix (Fin (sizes r)) (Fin (sizes r)) ℂ) (lam r)) ^ n = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, jordanBlock_sub_smul_eq]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, pow_add, PaperLib.Matrix.jordanBlock_zero_pow_eq_zero, zero_mul]
    dsimp only [P]; rw [map_sum, Finset.sum_eq_single a₀]
    · rw [map_mul]
      have hRQ : Polynomial.aeval (jordanBlock (lam r) (sizes r)) (R a₀ * Q a₀) = 1 := by
        have h1 := congrArg (Polynomial.aeval (jordanBlock (lam r) (sizes r))) (hSR a₀)
        simp only [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          map_pow, map_one, a₀, hnil, mul_zero, zero_add] at h1
        rw [map_mul]; exact h1
      rw [hRQ, one_mul, jordanBlockRoot_eq_sum_pow_zeroBlock, hg r]
      dsimp only [B, a₀]; rw [map_sum]
      rw [← Finset.sum_subset (Finset.range_mono hle) (fun t _ ht ↦ by
        simp only [Finset.mem_range, not_lt] at ht
        simp only [map_smul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one, jordanBlock_sub_smul_eq]
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
        rw [pow_add, PaperLib.Matrix.jordanBlock_zero_pow_eq_zero, zero_mul, smul_zero])]
      have hsum_eq :
          (∑ t ∈ Finset.range (sizes r),
            Polynomial.aeval (jordanBlock (lam r) (sizes r))
              ((g a₀ * Ring.choose ((p : ℂ)⁻¹) t * lam r ^ (-(t : ℤ))) •
                (X - C (lam r)) ^ t)) =
          ∑ t ∈ Finset.range (sizes r),
            (g a₀ * Ring.choose ((p : ℂ)⁻¹) t * lam r ^ (-(t : ℤ))) •
              (jordanBlock 0 (sizes r)) ^ t := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [map_smul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          Algebra.algebraMap_eq_smul_one, jordanBlock_sub_smul_eq]
      exact congrFun (congrFun hsum_eq _) _
    · intro a _ ha
      obtain ⟨q', hq'⟩ := Finset.dvd_prod_of_mem (fun b : Λ ↦ (X - C b.1) ^ n)
        (Finset.mem_erase.mpr ⟨ha.symm, Finset.mem_attach Λ a₀⟩)
      have hQ_eq : Q a = ∏ b ∈ Λ.attach.erase a, (X - C b.1) ^ n := rfl
      rw [hQ_eq, hq', mul_assoc, map_mul, map_mul, map_mul, map_pow, map_sub,
        Polynomial.aeval_X, Polynomial.aeval_C]
      dsimp only [a₀]
      rw [mul_assoc _ _ (Polynomial.aeval _ (B a)), hnil, zero_mul, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ a₀) hm
  have hZdet := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have haeval_A : Polynomial.aeval A P = Z * L_blk * Z⁻¹ := by
    rw [(conj_eq_iff_eq_conj hZdet).mp hJCF, ← aeval_conj_right hZdet P, haeval_J]
  rw [← haeval_A, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  exact Subalgebra.sum_mem _ fun k _ ↦ Subalgebra.mul_mem _
    (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton A)) k)

/-- Theorem `\label{thm:higham_lin}` (exact count `p^s` of polynomial `p`-th roots): for nonsingular
`A` (`IsUnit A`) with `s = (Finset.univ.image lam).card` distinct eigenvalues and `1 ≤ p`,
polynomial `p`-th roots `X ∈ Algebra.adjoin ℂ {A}` with `X ^ p = A` are in bijection with
consistent `p`-th root branch choices on `Finset.univ.image lam` and have cardinality `p ^ s`. -/
theorem thm_higham_lin_polynomial_roots {m n p : ℕ} (hp : 1 ≤ p)
    {A Z : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) (hZ : IsUnit Z)
    {lam : Fin m → ℂ} {sizes : Fin m → ℕ} (hsizes : ∀ r, 0 < sizes r)
    (e : (Σ r, Fin (sizes r)) ≃ Fin n)
    (hJCF : Z⁻¹ * A * Z = sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e) :
    Nonempty ({g : (Finset.univ.image lam) → ℂ // ∀ a, g a ^ p = a.1} ≃
      {X : Matrix (Fin n) (Fin n) ℂ // X ∈ Algebra.adjoin ℂ {A} ∧ X ^ p = A}) ∧
    Nat.card {X : Matrix (Fin n) (Fin n) ℂ // X ∈ Algebra.adjoin ℂ {A} ∧ X ^ p = A} =
      p ^ (Finset.univ.image lam).card := by
  classical
  let Λ := Finset.univ.image lam
  let J := sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e
  have hZdet := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hJ_unit : IsUnit J := by dsimp only [J]; rw [← hJCF]; exact isUnit_conj_left hZ hA
  have hlam_ne : ∀ r : Fin m, lam r ≠ 0 := fun r ↦
    ne_zero_of_isUnit_jordanBlock (hsizes r) ((isUnit_sigmaBlockDiagEquiv_iff _ e).mp hJ_unit r)
  let toRoot : {g : Λ → ℂ // ∀ a, g a ^ p = a.1} →
      {X : Matrix (Fin n) (Fin n) ℂ // X ∈ Algebra.adjoin ℂ {A} ∧ X ^ p = A} := fun g ↦
    let μ : Fin m → ℂ := fun r ↦ g.1 ⟨lam r, Finset.mem_image_of_mem lam (Finset.mem_univ r)⟩
    ⟨Z * sigmaBlockDiagEquiv (fun r ↦ jordanBlockRoot (lam r) (μ r) (sizes r) p) e * Z⁻¹,
      ⟨thm_higham_lin_consistent_mem_adjoin hZ hsizes e hJCF (fun _ _ h ↦ by simp [μ, h]),
       (thm_higham_lin_roots_iff hp hA hZ hsizes e hJCF).mpr
         ⟨μ, 1, fun r ↦ g.2 _, isUnit_one, Commute.one_left J, by simp [μ]⟩⟩⟩
  have hinj : Function.Injective toRoot := by
    intro g₁ g₂ h; ext a
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (a.2 : a.1 ∈ Finset.univ.image lam)
    have hconj := congrArg (fun M ↦ Z⁻¹ * M * Z) (congrArg Subtype.val h)
    dsimp only [toRoot] at hconj
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hZdet, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hZdet, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hZdet, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hZdet, Matrix.mul_one] at hconj
    have h00 := congrFun (congrFun hconj (e ⟨r, ⟨0, hsizes r⟩⟩)) (e ⟨r, ⟨0, hsizes r⟩⟩)
    simp only [sigmaBlockDiagEquiv_apply_eq, jordanBlockRoot_apply_diag] at h00
    have ha_eq : (⟨lam r, Finset.mem_image_of_mem lam (Finset.mem_univ r)⟩ : Λ) = a :=
      Subtype.ext hr
    simpa [ha_eq] using h00
  have hsurj : Function.Surjective toRoot := by
    rintro ⟨X, hX_adj, hXp⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hX_adj
    obtain ⟨P, rfl⟩ := hX_adj
    have haeval_J : Z⁻¹ * Polynomial.aeval A P * Z = Polynomial.aeval J P := by
      rw [aeval_conj_left hZdet P, hJCF]
    have hpow_J : (Polynomial.aeval J P) ^ p = J := by
      rw [← haeval_J, conj_pow_left hZdet p]
      have hXp' : (Polynomial.aeval A P) ^ p = A := hXp
      rw [hXp', hJCF]
    rw [aeval_sigmaBlockDiagEquiv, sigmaBlockDiagEquiv_pow] at hpow_J
    have hblk_pow : ∀ r : Fin m,
        (Polynomial.aeval (jordanBlock (lam r) (sizes r)) P) ^ p =
          jordanBlock (lam r) (sizes r) := fun r ↦ by
      ext i j; have h00 := congrFun (congrFun hpow_J (e ⟨r, i⟩)) (e ⟨r, j⟩)
      dsimp only [J] at h00; simpa only [sigmaBlockDiagEquiv_apply_eq] using h00
    have hdiag : ∀ (r : Fin m) (q : ℂ[X]),
        (Polynomial.aeval (jordanBlock (lam r) (sizes r)) q) ⟨0, hsizes r⟩ ⟨0, hsizes r⟩ =
          Polynomial.eval (lam r) q := fun r q ↦ by
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | monomial d c =>
        simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          (pow_ut_and_diag (jordanBlock_isUpperTriangular (lam r) (sizes r)) d).2]
    have hblk_root : ∀ r : Fin m, (Polynomial.eval (lam r) P) ^ p = lam r ∧
        Polynomial.aeval (jordanBlock (lam r) (sizes r)) P =
          jordanBlockRoot (lam r) (Polynomial.eval (lam r) P) (sizes r) p := fun r ↦ by
      obtain ⟨μ₀, ⟨hμ₀_pow, hμ₀_eq⟩, _⟩ :=
        eq_jordanBlockRoot_of_pow_eq (hlam_ne r) (hsizes r) hp (hblk_pow r)
      have hμ₀_val : μ₀ = Polynomial.eval (lam r) P := by
        rw [← hdiag r P, hμ₀_eq, jordanBlockRoot_apply_diag]
      subst hμ₀_val; exact ⟨hμ₀_pow, hμ₀_eq⟩
    refine ⟨⟨fun a ↦ Polynomial.eval a.1 P, fun a ↦ by
      dsimp only
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (a.2 : a.1 ∈ Finset.univ.image lam)
      rw [← hr]; exact (hblk_root r).1⟩, ?_⟩
    refine Subtype.ext ?_; dsimp only [toRoot]
    change Z * sigmaBlockDiagEquiv (fun r ↦ jordanBlockRoot (lam r) (Polynomial.eval (lam r) P)
      (sizes r) p) e * Z⁻¹ = Polynomial.aeval A P
    rw [(conj_eq_iff_eq_conj hZdet).mp haeval_J, aeval_sigmaBlockDiagEquiv]
    exact congrArg (fun f ↦ Z * sigmaBlockDiagEquiv f e * Z⁻¹)
      (funext fun r ↦ (hblk_root r).2.symm)
  let equiv := Equiv.ofBijective toRoot ⟨hinj, hsurj⟩
  refine ⟨⟨equiv⟩, ?_⟩
  let rootEquiv : ∀ a : Λ, {z : ℂ // z ^ p = a.1} ≃
      ((X ^ p - C a.1 : ℂ[X]).roots.toFinset) := fun a ↦
    have hpoly_ne : (X ^ p - C a.1 : ℂ[X]) ≠ 0 := fun h0 ↦ by
      have hcoeff := congrArg (fun q : ℂ[X] ↦ q.coeff p) h0
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : p ≠ 0)),
        sub_zero, Polynomial.coeff_zero] at hcoeff
      exact one_ne_zero hcoeff
    { toFun := fun z ↦ ⟨z.1, by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          z.2, sub_self]⟩
      invFun := fun z ↦ ⟨z.1, by
        have hz := z.2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          sub_eq_zero] at hz
        exact hz⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr equiv.symm,
    Nat.card_congr (@Equiv.subtypePiEquivPi Λ (fun _ ↦ ℂ) (fun a z ↦ z ^ p = a.1)),
    Nat.card_pi]
  have hcard_root : ∀ a : Λ, Nat.card {z : ℂ // z ^ p = a.1} = p := fun a ↦ by
    have ha_ne : a.1 ≠ 0 := by
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (a.2 : a.1 ∈ Finset.univ.image lam)
      rw [← hr]; exact hlam_ne r
    have hsep : (X ^ p - C a.1 : ℂ[X]).Separable :=
      Polynomial.separable_X_pow_sub_C a.1 (Nat.cast_ne_zero.mpr (by omega)) ha_ne
    rw [Nat.card_congr (rootEquiv a), Nat.card_eq_fintype_card, Fintype.card_coe,
      Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← (IsAlgClosed.splits (X ^ p - C a.1 : ℂ[X])).natDegree_eq_card_roots]
    exact Polynomial.natDegree_X_pow_sub_C (a := a.1)
  simp only [hcard_root, Finset.prod_const, Finset.card_univ, Fintype.card_coe]; rfl

private lemma sigmaBlockDiagEquiv_mulVec_single_zero {m n : ℕ} {sizes : Fin m → ℕ}
    (hsizes : ∀ r, 0 < sizes r) (B : ∀ r : Fin m, Matrix (Fin (sizes r)) (Fin (sizes r)) ℂ)
    (hut : ∀ r, (B r).IsUpperTriangular) (e : (Σ r, Fin (sizes r)) ≃ Fin n) (r : Fin m) :
    (sigmaBlockDiagEquiv B e) *ᵥ Pi.single (e ⟨r, ⟨0, hsizes r⟩⟩) 1 =
      (B r ⟨0, hsizes r⟩ ⟨0, hsizes r⟩) • Pi.single (e ⟨r, ⟨0, hsizes r⟩⟩) 1 := by
  ext q; obtain ⟨⟨r', j'⟩, rfl⟩ := e.surjective q
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (e ⟨r, ⟨0, hsizes r⟩⟩)]
  · by_cases hr' : r' = r
    · subst hr'
      by_cases hj0 : j' = ⟨0, hsizes r'⟩
      · subst hj0; rw [sigmaBlockDiagEquiv_apply_eq]; simp
      · have hpos : (⟨0, hsizes r'⟩ : Fin (sizes r')).1 < j'.1 :=
          Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
        have hne : e ⟨r', j'⟩ ≠ e ⟨r', ⟨0, hsizes r'⟩⟩ :=
          fun h ↦ hj0 (eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2)
        rw [sigmaBlockDiagEquiv_apply_eq, hut r' hpos, zero_mul, Pi.smul_apply,
          Pi.single_eq_of_ne hne, smul_zero]
    · have hne : e ⟨r', j'⟩ ≠ e ⟨r, ⟨0, hsizes r⟩⟩ :=
        fun h ↦ hr' (congrArg Sigma.fst (e.injective h))
      rw [sigmaBlockDiagEquiv_apply_ne _ e hr', zero_mul, Pi.smul_apply,
        Pi.single_eq_of_ne hne, smul_zero]
  · intro x _ hx; rw [Pi.single_eq_of_ne hx, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Theorem `\label{thm:higham_lin}` (non-polynomial parameterized families when `s < m`):
whenever inconsistent branches (`λ_{r₁} = λ_{r₂}` with `μ_{r₁} ≠ μ_{r₂}`, hence `s < m`) are
chosen and `U` is invertible and commutes with `J`, the root
`X(U) = Z * U * (⊕_{r=1}^m L_{m_r}(μ_r)) * U⁻¹ * Z⁻¹` satisfies `X(U) ^ p = A` and
`X(U) ∉ Algebra.adjoin ℂ {A}`. -/
theorem thm_higham_lin_nonpolynomial_family {m n p : ℕ} (hp : 1 ≤ p)
    {A Z U : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) (hZ : IsUnit Z) (hU : IsUnit U)
    {lam : Fin m → ℂ} {sizes : Fin m → ℕ} (hsizes : ∀ r, 0 < sizes r)
    (e : (Σ r, Fin (sizes r)) ≃ Fin n)
    (hJCF : Z⁻¹ * A * Z = sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e)
    (hcomm : Commute U (sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e))
    {μ : Fin m → ℂ} (hμ : ∀ r, μ r ^ p = lam r)
    (hincons : ∃ r₁ r₂ : Fin m, lam r₁ = lam r₂ ∧ μ r₁ ≠ μ r₂) :
    let X := Z * U * sigmaBlockDiagEquiv (fun r ↦ jordanBlockRoot (lam r) (μ r) (sizes r) p) e *
      U⁻¹ * Z⁻¹
    (Finset.univ.image lam).card < m ∧ X ^ p = A ∧ X ∉ Algebra.adjoin ℂ {A} := by
  intro X
  obtain ⟨r₁, r₂, hlam_eq, hμ_ne⟩ := hincons
  have hr_ne : r₁ ≠ r₂ := fun h ↦ hμ_ne (congrArg μ h)
  have hcard_lt : (Finset.univ.image lam).card < m := by
    have himg : Finset.univ.image lam = (Finset.univ.erase r₂).image lam := by
      ext z; simp only [Finset.mem_image, Finset.mem_erase]
      refine ⟨fun ⟨r, _, hr⟩ ↦ ?_, fun ⟨r, _, hr⟩ ↦ ⟨r, Finset.mem_univ _, hr⟩⟩
      by_cases hrr : r = r₂
      · exact ⟨r₁, ⟨hr_ne, Finset.mem_univ _⟩, hlam_eq.trans (hrr ▸ hr)⟩
      · exact ⟨r, ⟨hrr, Finset.mem_univ _⟩, hr⟩
    rw [himg]
    calc ((Finset.univ.erase r₂).image lam).card ≤ (Finset.univ.erase r₂).card :=
          Finset.card_image_le
      _ < (Finset.univ : Finset (Fin m)).card := Finset.card_erase_lt_of_mem (Finset.mem_univ r₂)
      _ = m := Finset.card_fin m
  refine ⟨hcard_lt, (thm_higham_lin_roots_iff hp hA hZ hsizes e hJCF).mpr
    ⟨μ, U, hμ, hU, hcomm, rfl⟩, ?_⟩
  intro hX_adj; rw [Algebra.adjoin_singleton_eq_range_aeval] at hX_adj
  obtain ⟨P, hP⟩ := hX_adj
  let J := sigmaBlockDiagEquiv (fun r ↦ jordanBlock (lam r) (sizes r)) e
  let L_blk := sigmaBlockDiagEquiv (fun r ↦ jordanBlockRoot (lam r) (μ r) (sizes r) p) e
  have hZdet := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hUdet := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hconj : U * L_blk * U⁻¹ = Polynomial.aeval J P := by
    have h1 : Z⁻¹ * X * Z = U * L_blk * U⁻¹ := by
      dsimp only [X, L_blk]
      calc Z⁻¹ * (Z * U * L_blk * U⁻¹ * Z⁻¹) * Z =
            (Z⁻¹ * Z) * U * L_blk * U⁻¹ * (Z⁻¹ * Z) := by simp only [Matrix.mul_assoc]
        _ = U * L_blk * U⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hZdet, Matrix.one_mul, Matrix.mul_one]
    have h2 : Z⁻¹ * Polynomial.aeval A P * Z = Polynomial.aeval J P := by
      rw [aeval_conj_left hZdet P, hJCF]
    rw [← h1, ← hP]; exact h2
  let c₀ : ℂ := Polynomial.eval (lam r₁) P
  have heval_eq : ∀ (r : Fin m), lam r = lam r₁ → μ r = c₀ := fun r hlr ↦ by
    let b : Fin n → ℂ := Pi.single (e ⟨r, ⟨0, hsizes r⟩⟩) 1
    have hJb : J *ᵥ b = (lam r₁) • b := by
      have h1 := sigmaBlockDiagEquiv_mulVec_single_zero hsizes
        (fun r ↦ jordanBlock (lam r) (sizes r)) (fun r ↦ jordanBlock_isUpperTriangular _ _) e r
      simpa [J, b, jordanBlock_apply_diag, hlr] using h1
    have hLb : L_blk *ᵥ b = (μ r) • b := by
      have h1 := sigmaBlockDiagEquiv_mulVec_single_zero hsizes
        (fun r ↦ jordanBlockRoot (lam r) (μ r) (sizes r) p)
        (fun r ↦ jordanBlockRoot_isUpperTriangular _ _ _ _) e r
      simpa [L_blk, b, jordanBlockRoot_apply_diag] using h1
    have hJUb : J *ᵥ (U *ᵥ b) = (lam r₁) • (U *ᵥ b) := by
      have hcomm' : J * U = U * J := hcomm.eq.symm
      rw [Matrix.mulVec_mulVec, hcomm', ← Matrix.mulVec_mulVec, hJb, Matrix.mulVec_smul]
    have hP_eig : (Polynomial.aeval J P) *ᵥ (U *ᵥ b) = c₀ • (U *ᵥ b) := by
      dsimp only [c₀]; clear hP hconj
      induction P using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        simp only [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul, ih₁, ih₂]
      | monomial d c =>
        have hpow_eig : ∀ t : ℕ, (J ^ t) *ᵥ (U *ᵥ b) = (lam r₁ ^ t) • (U *ᵥ b) := fun t ↦ by
          induction t with | zero => simp | succ t ih =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hJUb,
              smul_smul, ← pow_succ]
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul, Matrix.smul_mulVec, Polynomial.eval_monomial, hpow_eig, mul_smul]
    have hULb : (U * L_blk * U⁻¹) *ᵥ (U *ᵥ b) = (μ r) • (U *ᵥ b) := by
      calc (U * L_blk * U⁻¹) *ᵥ (U *ᵥ b) = U *ᵥ (L_blk *ᵥ ((U⁻¹ * U) *ᵥ b)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (μ r) • (U *ᵥ b) := by
            rw [Matrix.nonsing_inv_mul _ hUdet, Matrix.one_mulVec, hLb, Matrix.mulVec_smul]
    rw [← hconj, hULb] at hP_eig
    have hUb_ne : U *ᵥ b ≠ 0 := by
      intro h0; have h1 := congrArg (U⁻¹ *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hUdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      simpa [b] using congrFun h1 (e ⟨r, ⟨0, hsizes r⟩⟩)
    exact smul_left_injective ℂ hUb_ne hP_eig
  exact hμ_ne ((heval_eq r₁ rfl).trans (heval_eq r₂ hlam_eq.symm).symm)

end HighamLin

end Papers.arxiv_2409_11125
