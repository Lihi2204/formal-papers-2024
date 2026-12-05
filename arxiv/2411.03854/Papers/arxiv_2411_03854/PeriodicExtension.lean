module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté
   Matolcsi, Gábor Somlai, "Functional tilings and the Coven-Meyerowitz tiling conditions",
   arXiv:2411.03854, https://arxiv.org/abs/2411.03854. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03854.Defs
public import Papers.arxiv_2411_03854.Counterexample

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1.3: Periodic Extensions of Functional pd-Tilings to Multiples of $M$

This module formalizes the periodic-extension remark from Section 1.3 (`Final_version.tex`,
L446–447) of Kiss, Londner, Matolcsi, and Somlai (*Functional Tilings and the Coven-Meyerowitz
Tiling Conditions*, `arXiv:2411.03854`, *Discrete Analysis* 2025:18, DOI: `10.19086/da.144131`):
given a functional pd-tiling $(f, g)$ on $\mathbb{Z}/M\mathbb{Z}$ and any multiple $M' = k M$
($M \mid M'$), lifting $f$ periodically along the canonical projection
$\mathbb{Z}/M'\mathbb{Z} \to \mathbb{Z}/M\mathbb{Z}$ and rescaling $g$ on nonzero fibers while
preserving $g'(0) = 1$ and $g'|_{M\mathbb{Z}/M'\mathbb{Z} \setminus \{0\}} = 0$ produces a
functional pd-tiling $(f', g')$ on $\mathbb{Z}/M'\mathbb{Z}$ preserving the step-function, `(T1)`,
and `¬ (T2)` properties.

## Main declarations

* `Papers.arxiv_2411_03854.periodicExtendLeft`,
  `Papers.arxiv_2411_03854.periodicExtendRight`: periodic extensions $f', g'$ on
  $\mathbb{Z}/M'\mathbb{Z}$.
* `Papers.arxiv_2411_03854.isStepFun_periodicExtendLeft`,
  `Papers.arxiv_2411_03854.isStepFun_periodicExtendRight`: preservation of exact-$\gcd$ step
  functions.
* `Papers.arxiv_2411_03854.dft_periodicExtendLeft`,
  `Papers.arxiv_2411_03854.dft_periodicExtendRight`,
  `Papers.arxiv_2411_03854.isFunctionalPdTiling_periodicExtend`: DFT formulas and preservation
  of functional pd-tilings.
* `Papers.arxiv_2411_03854.realPrimePowCyclotomicDivisors_periodicExtendLeft`,
  `Papers.arxiv_2411_03854.realPrimePowCyclotomicDivisors_periodicExtendRight`,
  `Papers.arxiv_2411_03854.realSatisfiesT1_periodicExtendLeft`,
  `Papers.arxiv_2411_03854.realSatisfiesT1_periodicExtendRight`,
  `Papers.arxiv_2411_03854.not_realSatisfiesT2_periodicExtendLeft`,
  `Papers.arxiv_2411_03854.not_realSatisfiesT2_periodicExtendRight`: cyclotomic divisor sets,
  `(T1)`, and failure of `(T2)` under periodic extension.
* `Papers.arxiv_2411_03854.exists_functionalPdTiling_stepFun_t1_not_t2_of_dvd`: counterexamples
  to the functional Coven–Meyerowitz problem on $\mathbb{Z}/M'\mathbb{Z}$ for every multiple $M'$
  of $p^4 q^2$ ($p < q < p^2$).
* `Papers.arxiv_2411_03854.realSatisfiesT2_of_isFunctionalPdTiling_mul_primes`: non-existence of
  `(T1)` functional pd-tiling counterexamples to `(T2)` for semiprime modulus $M = p q$.

## Source correspondence

* `Final_version.tex` (`arXiv:2411.03854`), Section 1.3,
  L446–447: `periodicExtendLeft`, `periodicExtendRight`, `isFunctionalPdTiling_periodicExtend`,
  `realSatisfiesT1_periodicExtendLeft`, `realSatisfiesT1_periodicExtendRight`,
  `not_realSatisfiesT2_periodicExtendLeft`, `not_realSatisfiesT2_periodicExtendRight`,
  `exists_functionalPdTiling_stepFun_t1_not_t2_of_dvd`,
  `realSatisfiesT2_of_isFunctionalPdTiling_mul_primes`.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped BigOperators

namespace Papers.arxiv_2411_03854

/-! ### Definitions and Basic Properties -/

section Definitions

/-- Periodic extension of $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$ to
$\mathbb{Z}/M'\mathbb{Z}$ along the canonical projection `ZMod.castHom hM (ZMod M)` for
$M \mid M'$. -/
def periodicExtendLeft (M M' : ℕ) (hM : M ∣ M') (f : ZMod M → ℝ) (z : ZMod M') : ℝ :=
  f (ZMod.castHom hM (ZMod M) z)

/-- Function-level definitional formula for `periodicExtendLeft`. -/
theorem periodicExtendLeft_def (M M' : ℕ) (hM : M ∣ M') (f : ZMod M → ℝ) :
    periodicExtendLeft M M' hM f = fun z ↦ f (ZMod.castHom hM (ZMod M) z) := by rfl

/-- Pointwise evaluation formula for `periodicExtendLeft`. -/
@[simp, grind =]
theorem periodicExtendLeft_apply (M M' : ℕ) (hM : M ∣ M') (f : ZMod M → ℝ) (z : ZMod M') :
    periodicExtendLeft M M' hM f z = f (ZMod.castHom hM (ZMod M) z) := by rfl

/-- Partner periodic extension of $g : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$ to
$\mathbb{Z}/M'\mathbb{Z}$ ($M \mid M'$), scaling $g$ by $(M' / M)^{-1}$ off the subgroup
$M\mathbb{Z}/M'\mathbb{Z}$ while keeping value $1$ at $0$ and $0$ on $(M\mathbb{Z}/M'\mathbb{Z})
\setminus \{0\}$ when $g(0) = 1$. -/
noncomputable def periodicExtendRight (M M' : ℕ) (hM : M ∣ M')
    (g : ZMod M → ℝ) (z : ZMod M') : ℝ :=
  ((M' / M : ℕ) : ℝ)⁻¹ * g (ZMod.castHom hM (ZMod M) z) +
    (if z = 0 then 1 else 0) -
    (if M ∣ z.val then ((M' / M : ℕ) : ℝ)⁻¹ else 0)

/-- Function-level definitional formula for `periodicExtendRight`. -/
theorem periodicExtendRight_def (M M' : ℕ) (hM : M ∣ M') (g : ZMod M → ℝ) :
    periodicExtendRight M M' hM g = fun z ↦
      ((M' / M : ℕ) : ℝ)⁻¹ * g (ZMod.castHom hM (ZMod M) z) +
        (if z = 0 then 1 else 0) -
        (if M ∣ z.val then ((M' / M : ℕ) : ℝ)⁻¹ else 0) := by rfl

/-- Pointwise evaluation formula for `periodicExtendRight`. -/
@[simp, grind =]
theorem periodicExtendRight_apply (M M' : ℕ) (hM : M ∣ M') (g : ZMod M → ℝ)
    (z : ZMod M') :
    periodicExtendRight M M' hM g z =
      ((M' / M : ℕ) : ℝ)⁻¹ * g (ZMod.castHom hM (ZMod M) z) +
        (if z = 0 then 1 else 0) -
        (if M ∣ z.val then ((M' / M : ℕ) : ℝ)⁻¹ else 0) := by rfl

private lemma gcd_castHom_val {M M' : ℕ} [NeZero M'] (hM : M ∣ M') (z : ZMod M') :
    Nat.gcd (ZMod.castHom hM (ZMod M) z).val M = Nat.gcd z.val M := by
  rw [← ZMod.natCast_val_eq_castHom hM, ZMod.val_natCast, ← Nat.gcd_rec M z.val, Nat.gcd_comm]

private lemma gcd_val_eq_gcd_of_dvd {M M' : ℕ} (hM : M ∣ M') {x y : ZMod M'}
    (hgcd : Nat.gcd x.val M' = Nat.gcd y.val M') :
    Nat.gcd x.val M = Nat.gcd y.val M := by
  rw [← Nat.gcd_eq_right hM, ← Nat.gcd_assoc, hgcd, Nat.gcd_assoc, Nat.gcd_eq_right hM]

/-- `periodicExtendLeft` preserves exact-$\gcd$ step functions. -/
theorem isStepFun_periodicExtendLeft {M M' : ℕ} [NeZero M'] (hM : M ∣ M') {f : ZMod M → ℝ}
    (hf : ZMod.IsStepFun M f) :
    ZMod.IsStepFun M' (periodicExtendLeft M M' hM f) := by
  rw [ZMod.isStepFun_iff] at hf ⊢
  intro x y hgcd
  rw [periodicExtendLeft_apply, periodicExtendLeft_apply]
  exact hf (by rw [gcd_castHom_val, gcd_castHom_val]; exact gcd_val_eq_gcd_of_dvd hM hgcd)

/-- `periodicExtendRight` preserves exact-$\gcd$ step functions. -/
theorem isStepFun_periodicExtendRight {M M' : ℕ} [NeZero M'] (hM : M ∣ M') {g : ZMod M → ℝ}
    (hg : ZMod.IsStepFun M g) :
    ZMod.IsStepFun M' (periodicExtendRight M M' hM g) := by
  rw [ZMod.isStepFun_iff] at hg ⊢
  intro x y hgcd
  rw [periodicExtendRight_apply, periodicExtendRight_apply]
  have hcast : g (ZMod.castHom hM (ZMod M) x) = g (ZMod.castHom hM (ZMod M) y) :=
    hg (by rw [gcd_castHom_val, gcd_castHom_val]; exact gcd_val_eq_gcd_of_dvd hM hgcd)
  have hzero : (x = 0) ↔ (y = 0) := by
    have hz : ∀ u : ZMod M', u = 0 ↔ Nat.gcd u.val M' = M' := fun u ↦ by
      refine ⟨fun hu ↦ by subst hu; simp, fun hu ↦ ZMod.val_injective M' ?_⟩
      rw [ZMod.val_zero]
      exact Nat.eq_zero_of_dvd_of_lt (Nat.dvd_trans (Eq.dvd hu.symm) (Nat.gcd_dvd_left u.val M'))
        (ZMod.val_lt u)
    rw [hz x, hz y, hgcd]
  have hdvd : (M ∣ x.val) ↔ (M ∣ y.val) := by
    have hd : ∀ u : ZMod M', M ∣ u.val ↔ M ∣ Nat.gcd u.val M' := fun u ↦
      ⟨fun h ↦ Nat.dvd_gcd h hM, fun h ↦ h.trans (Nat.gcd_dvd_left u.val M')⟩
    rw [hd x, hd y, hgcd]
  simp only [hcast, hzero, hdvd]

/-- Evaluation of `periodicExtendLeft` at `0`. -/
@[grind =]
theorem periodicExtendLeft_zero (M M' : ℕ) (hM : M ∣ M') (f : ZMod M → ℝ) :
    periodicExtendLeft M M' hM f 0 = f 0 := by
  simp [periodicExtendLeft_apply]

/-- Evaluation of `periodicExtendRight` at `0` when $g(0) = 1$. -/
theorem periodicExtendRight_zero {M M' : ℕ} (hM : M ∣ M') {g : ZMod M → ℝ}
    (hg0 : g 0 = 1) :
    periodicExtendRight M M' hM g 0 = 1 := by
  simp [periodicExtendRight_apply, hg0]

/-- Nonnegativity of `periodicExtendLeft` from nonnegativity of $f$. -/
theorem periodicExtendLeft_nonneg {M M' : ℕ} (hM : M ∣ M') {f : ZMod M → ℝ}
    (hf : ∀ x : ZMod M, 0 ≤ f x) (z : ZMod M') :
    0 ≤ periodicExtendLeft M M' hM f z := by
  rw [periodicExtendLeft_apply]
  exact hf _

/-- Nonnegativity of `periodicExtendRight` from $g(0) = 1$ and $g \ge 0$. -/
theorem periodicExtendRight_nonneg {M M' : ℕ} [NeZero M'] (hM : M ∣ M') {g : ZMod M → ℝ}
    (hg0 : g 0 = 1) (hg : ∀ x : ZMod M, 0 ≤ g x) (z : ZMod M') :
    0 ≤ periodicExtendRight M M' hM g z := by
  rw [periodicExtendRight_apply]
  by_cases hMz : M ∣ z.val
  · have hcast0 : ZMod.castHom hM (ZMod M) z = 0 := by
      rw [← ZMod.natCast_val_eq_castHom hM, ZMod.natCast_eq_zero_iff]
      exact hMz
    rw [hcast0, hg0, mul_one, ite_eq_left_iff.mpr (fun h ↦ absurd hMz h)]
    split_ifs <;> linarith
  · have hz0 : z ≠ 0 := by
      intro h0
      subst h0
      exact hMz (by simp)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hMz), add_zero, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hg _)

end Definitions

/-! ### Discrete Fourier Transform and Functional pd-Tiling Preservation -/

section FourierAndPdTiling

private def zmodProdEquiv (M M' : ℕ) [NeZero M] [NeZero M'] (hM : M ∣ M') :
    ZMod M × Fin (M' / M) ≃ ZMod M' where
  toFun p := ((p.1.val + M * p.2.val : ℕ) : ZMod M')
  invFun z :=
    ((z.val : ZMod M), ⟨z.val / M, Nat.div_lt_of_lt_mul
      (by rw [Nat.mul_div_cancel' hM]; exact ZMod.val_lt z)⟩)
  left_inv p := by
    have hM_pos : 0 < M := NeZero.pos M
    have hlt : p.1.val + M * p.2.val < M' := by
      have h2 : p.2.val + 1 ≤ M' / M := p.2.isLt
      calc p.1.val + M * p.2.val < M + M * p.2.val := Nat.add_lt_add_right (ZMod.val_lt p.1) _
        _ = M * (p.2.val + 1) := by ring
        _ ≤ M * (M' / M) := Nat.mul_le_mul_left M h2
        _ = M' := Nat.mul_div_cancel' hM
    ext
    · dsimp only
      rw [ZMod.val_natCast_of_lt hlt]
      simp
    · dsimp only
      rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_left _ _ hM_pos,
        Nat.div_eq_of_lt (ZMod.val_lt p.1), zero_add]
  right_inv z := by
    simp only [ZMod.val_natCast, Nat.mod_add_div, ZMod.natCast_zmod_val]

private lemma castHom_zmodProdEquiv {M M' : ℕ} [NeZero M] [NeZero M'] (hM : M ∣ M')
    (x : ZMod M) (j : Fin (M' / M)) :
    ZMod.castHom hM (ZMod M) (zmodProdEquiv M M' hM (x, j)) = x := by
  change ZMod.castHom hM (ZMod M) ((x.val + M * j.val : ℕ) : ZMod M') = x
  rw [map_natCast]
  simp

private lemma stdAddChar_cast_mul_k {M M' : ℕ} [NeZero M] [NeZero M'] (hM : M ∣ M')
    (x : ZMod M) (ξ : ZMod M') (hk : (M' / M) ∣ ξ.val) :
    ZMod.stdAddChar (-((x.val : ZMod M') * ξ)) =
      ZMod.stdAddChar (-(x * ((ξ.val / (M' / M) : ℕ) : ZMod M))) := by
  have hk_pos : 0 < M' / M := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M') hM) (NeZero.pos M)
  have hMk : M * (M' / M) = M' := Nat.mul_div_cancel' hM
  have hξ : ξ = (((M' / M) * (ξ.val / (M' / M)) : ℕ) : ZMod M') := by
    rw [Nat.mul_div_cancel' hk, ZMod.natCast_zmod_val]
  let a : ℤ := -((x.val : ℤ) * ((ξ.val / (M' / M) : ℕ) : ℤ))
  have hL : -((x.val : ZMod M') * ξ) = ((a * ((M' / M : ℕ) : ℤ) : ℤ) : ZMod M') := by
    conv_lhs => rw [hξ, Nat.cast_mul]
    dsimp only [a]
    rw [Int.cast_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_natCast]
    ring
  have hR : -(x * ((ξ.val / (M' / M) : ℕ) : ZMod M)) = (a : ZMod M) := by
    dsimp only [a]
    rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hL, hR, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hk_ne : ((M' / M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hM'_c : (M' : ℂ) = (M : ℂ) * ((M' / M : ℕ) : ℂ) := by exact_mod_cast hMk.symm
  rw [Int.cast_mul, Int.cast_natCast, hM'_c, ← mul_assoc, mul_div_mul_right _ _ hk_ne]

/-- Discrete Fourier transform of `periodicExtendLeft`:
$\widehat{f'}(\xi) = (M' / M)\,\hat{f}(\xi / (M'/M))$ when $(M'/M) \mid \mathrm{val}(\xi)$ and $0$
otherwise. -/
theorem dft_periodicExtendLeft {M M' : ℕ} [NeZero M] [NeZero M'] (hM : M ∣ M')
    (f : ZMod M → ℝ) (ξ : ZMod M') :
    ZMod.dft (Complex.ofReal ∘ periodicExtendLeft M M' hM f) ξ =
      if (M' / M) ∣ ξ.val then
        ((M' / M : ℕ) : ℂ) * ZMod.dft (Complex.ofReal ∘ f) ((ξ.val / (M' / M) : ℕ) : ZMod M)
      else 0 := by
  have hM_pos : 0 < M := NeZero.pos M
  have hMk : M * (M' / M) = M' := Nat.mul_div_cancel' hM
  rw [ZMod.dft_apply, ← Fintype.sum_equiv (zmodProdEquiv M M' hM)
    (fun p ↦ ZMod.stdAddChar (-(zmodProdEquiv M M' hM p * ξ)) •
      (Complex.ofReal ∘ periodicExtendLeft M M' hM f) (zmodProdEquiv M M' hM p))
    (fun z ↦ ZMod.stdAddChar (-(z * ξ)) •
      (Complex.ofReal ∘ periodicExtendLeft M M' hM f) z)
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  set ω : ℂ := ZMod.stdAddChar (-((M : ZMod M') * ξ))
  have hsplit : ∀ (x : ZMod M) (j : Fin (M' / M)),
      ZMod.stdAddChar (-(zmodProdEquiv M M' hM (x, j) * ξ)) •
          (Complex.ofReal ∘ periodicExtendLeft M M' hM f) (zmodProdEquiv M M' hM (x, j)) =
        (ZMod.stdAddChar (-((x.val : ZMod M') * ξ)) * (f x : ℂ)) * ω ^ j.val := fun x j ↦ by
    have hval : zmodProdEquiv M M' hM (x, j) =
        (x.val : ZMod M') + (M : ZMod M') * (j.val : ZMod M') := by
      change ((x.val + M * j.val : ℕ) : ZMod M') = _
      rw [Nat.cast_add, Nat.cast_mul]
    have hadd : -(zmodProdEquiv M M' hM (x, j) * ξ) =
        -((x.val : ZMod M') * ξ) + j.val • (-((M : ZMod M') * ξ)) := by
      rw [hval]
      simp only [nsmul_eq_mul]
      ring
    rw [Function.comp_apply, periodicExtendLeft_apply, castHom_zmodProdEquiv, smul_eq_mul, hadd,
      AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]
    change (ZMod.stdAddChar (-((x.val : ZMod M') * ξ)) * ω ^ j.val) * (f x : ℂ) = _
    ring
  simp_rw [hsplit, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have hω_pow : ω ^ (M' / M) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      show ((M' / M : ℕ) : ZMod M') * -((M : ZMod M') * ξ) =
          -(((M * (M' / M) : ℕ) : ZMod M') * ξ) by push_cast; ring,
      hMk, ZMod.natCast_self, zero_mul, neg_zero, AddChar.map_zero_eq_one]
  have hω_one : ω = 1 ↔ (M' / M) ∣ ξ.val := by
    rw [← (ZMod.stdAddChar (N := M')).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff, neg_eq_zero,
      show (M : ZMod M') * ξ = ((M * ξ.val : ℕ) : ZMod M') by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val],
      ZMod.natCast_eq_zero_iff]
    conv_lhs => arg 1; rw [← hMk]
    rw [mul_dvd_mul_iff_left hM_pos.ne']
  by_cases hk : (M' / M) ∣ ξ.val
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    have hgeom : (∑ j ∈ Finset.range (M' / M), ω ^ j) = ((M' / M : ℕ) : ℂ) := by
      simp [hω_one.mpr hk]
    simp_rw [hgeom, stdAddChar_cast_mul_k hM _ ξ hk]
    rw [ZMod.dft_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    have hgeom : (∑ j ∈ Finset.range (M' / M), ω ^ j) * (ω - 1) = 0 := by
      rw [geom_sum_mul, hω_pow, sub_self]
    have hsum0 : (∑ j ∈ Finset.range (M' / M), ω ^ j) = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (mt hω_one.mp hk))
    simp [hsum0]

private lemma dft_setRealWeight_singleton_zero (N : ℕ) [NeZero N] (ξ : ZMod N) :
    ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight ({0} : Finset (ZMod N))) ξ = 1 := by
  rw [ZMod.dft_apply, Finset.sum_eq_single 0]
  · simp [ZMod.setRealWeight_apply]
  · intro j _ hj0
    simp [ZMod.setRealWeight_apply, hj0]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

/-- Discrete Fourier transform of `periodicExtendRight`:
$\widehat{g'}(\xi) = \hat{g}(\xi / (M'/M))$ when $(M'/M) \mid \mathrm{val}(\xi)$ and $1$
otherwise. -/
theorem dft_periodicExtendRight {M M' : ℕ} [NeZero M] [NeZero M'] (hM : M ∣ M')
    (g : ZMod M → ℝ) (ξ : ZMod M') :
    ZMod.dft (Complex.ofReal ∘ periodicExtendRight M M' hM g) ξ =
      if (M' / M) ∣ ξ.val then
        ZMod.dft (Complex.ofReal ∘ g) ((ξ.val / (M' / M) : ℕ) : ZMod M)
      else 1 := by
  have hk_pos : 0 < M' / M := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M') hM) (NeZero.pos M)
  have hk_ne : ((M' / M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  let f₁ : ZMod M' → ℂ :=
    Complex.ofReal ∘ periodicExtendLeft M M' hM g
  let f₂ : ZMod M' → ℂ :=
    Complex.ofReal ∘ ZMod.setRealWeight ({0} : Finset (ZMod M'))
  let f₃ : ZMod M' → ℂ :=
    Complex.ofReal ∘ periodicExtendLeft M M' hM (ZMod.setRealWeight ({0} : Finset (ZMod M)))
  have hdecomp : (Complex.ofReal ∘ periodicExtendRight M M' hM g) =
      (((M' / M : ℕ) : ℝ)⁻¹ : ℂ) • f₁ + f₂ - (((M' / M : ℕ) : ℝ)⁻¹ : ℂ) • f₃ := by
    ext z
    have hcast0 : (ZMod.castHom hM (ZMod M) z = 0) ↔ M ∣ z.val := by
      rw [← ZMod.natCast_val_eq_castHom hM, ZMod.natCast_eq_zero_iff]
    simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      periodicExtendRight_apply, periodicExtendLeft_apply, ZMod.setRealWeight_apply,
      Finset.mem_singleton, hcast0, f₁, f₂, f₃, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_zero]
    split_ifs <;> ring
  rw [hdecomp, map_sub, map_add, map_smul, map_smul]
  dsimp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change (((M' / M : ℕ) : ℝ)⁻¹ : ℂ) * ZMod.dft f₁ ξ + ZMod.dft f₂ ξ -
      (((M' / M : ℕ) : ℝ)⁻¹ : ℂ) * ZMod.dft f₃ ξ = _
  rw [dft_periodicExtendLeft hM g ξ, dft_setRealWeight_singleton_zero M' ξ,
    dft_periodicExtendLeft hM (ZMod.setRealWeight {0}) ξ]
  by_cases hk : (M' / M) ∣ ξ.val
  · simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    rw [dft_setRealWeight_singleton_zero M, Complex.ofReal_natCast,
      inv_mul_cancel_left₀ hk_ne, mul_one, inv_mul_cancel₀ hk_ne, add_sub_cancel_right]
  · simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    simp

/-- Periodic extension preserves functional pd-tilings: if $(f, g)$ is a functional pd-tiling of
$\mathbb{Z}/M\mathbb{Z}$ and $M \mid M'$, then $(f', g')$ is a functional pd-tiling of
$\mathbb{Z}/M'\mathbb{Z}$. -/
theorem isFunctionalPdTiling_periodicExtend {M M' : ℕ} [NeZero M] [NeZero M'] (hM : M ∣ M')
    {f g : ZMod M → ℝ} (hfg : IsFunctionalPdTiling M f g) :
    IsFunctionalPdTiling M' (periodicExtendLeft M M' hM f) (periodicExtendRight M M' hM g) := by
  rcases (isFunctionalPdTiling_iff_dft_mul f g).mp hfg with
    ⟨⟨hf0, hf_nn, hf_dft⟩, ⟨hg0, hg_nn, hg_dft⟩, hmul⟩
  rw [isFunctionalPdTiling_iff_dft_mul]
  refine ⟨⟨?_, periodicExtendLeft_nonneg hM hf_nn, fun ξ ↦ ?_⟩,
    ⟨periodicExtendRight_zero hM hg0, periodicExtendRight_nonneg hM hg0 hg_nn, fun ξ ↦ ?_⟩,
    fun ξ ↦ ?_⟩
  · rw [periodicExtendLeft_zero, hf0]
  · rw [dft_periodicExtendLeft]
    split_ifs
    · exact (isNonnegReal_ofReal_iff.mpr (Nat.cast_nonneg _)).mul (hf_dft _)
    · exact isNonnegReal_zero
  · rw [dft_periodicExtendRight]
    split_ifs
    · exact hg_dft _
    · exact isNonnegReal_ofReal_iff.mpr zero_le_one
  · rw [dft_periodicExtendLeft, dft_periodicExtendRight]
    by_cases hξ : ξ = 0
    · subst hξ
      have hk0 : (M' / M) ∣ (0 : ZMod M').val := by simp
      simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h)]
      rw [ite_true, ZMod.val_zero, Nat.zero_div, Nat.cast_zero,
        mul_assoc, hmul 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← Nat.cast_mul,
        Nat.div_mul_cancel hM]
    · by_cases hk : (M' / M) ∣ ξ.val
      · simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
        have hη0 : ((ξ.val / (M' / M) : ℕ) : ZMod M) ≠ 0 := by
          intro h0
          rw [ZMod.natCast_eq_zero_iff] at h0
          have hM'ξ : M' ∣ ξ.val := by
            calc M' = M * (M' / M) := (Nat.mul_div_cancel' hM).symm
              _ ∣ (ξ.val / (M' / M)) * (M' / M) := Nat.mul_dvd_mul_right h0 (M' / M)
              _ = ξ.val := by rw [mul_comm, Nat.mul_div_cancel' hk]
          exact hξ (ZMod.val_injective M' (by
            simpa using Nat.eq_zero_of_dvd_of_lt hM'ξ (ZMod.val_lt ξ)))
        rw [mul_assoc, hmul _, ite_eq_right_iff.mpr (fun h ↦ absurd h hη0), mul_zero,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hξ)]
      · simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
        rw [zero_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h hξ)]

end FourierAndPdTiling

/-! ### Cyclotomic Divisors, `(T1)`, Failure of `(T2)`, and Multiples of $p^4 q^2$ -/

section CyclotomicAndCovenMeyerowitz

private lemma div_mul_k_eq_div {M M' d : ℕ} (hM : M ∣ M') (hdM : d ∣ M) :
    M' / d = (M' / M) * (M / d) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hd0) <| by
      calc M' = M * (M' / M) := (Nat.mul_div_cancel' hM).symm
        _ = (d * (M / d)) * (M' / M) := by rw [Nat.mul_div_cancel' hdM]
        _ = ((M' / M) * (M / d)) * d := by ring

private lemma div_k_mem_gcdStratum_of_mem {M M' d : ℕ} [NeZero M] [NeZero M'] (hM : M ∣ M')
    (hdM : d ∣ M) {ξ : ZMod M'} (hξ : ξ ∈ ZMod.gcdStratum M' (M' / d)) :
    (M' / M) ∣ ξ.val ∧ ((ξ.val / (M' / M) : ℕ) : ZMod M) ∈ ZMod.gcdStratum M (M / d) := by
  have hk_pos : 0 < M' / M := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M') hM) (NeZero.pos M)
  have hMk : (M' / M) * M = M' := by rw [mul_comm, Nat.mul_div_cancel' hM]
  have hgcd : Nat.gcd ξ.val M' = (M' / M) * (M / d) := by
    simpa [ZMod.mem_gcdStratum_iff, div_mul_k_eq_div hM hdM] using hξ
  have hk : (M' / M) ∣ ξ.val :=
    (dvd_mul_right (M' / M) (M / d)).trans (hgcd ▸ Nat.gcd_dvd_left ξ.val M')
  refine ⟨hk, ZMod.mem_gcdStratum_iff.mpr ?_⟩
  have hlt : ξ.val / (M' / M) < M := Nat.div_lt_of_lt_mul (by rw [hMk]; exact ZMod.val_lt ξ)
  rw [ZMod.val_natCast_of_lt hlt]
  apply Nat.mul_left_cancel hk_pos
  rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hk, hMk, hgcd]

private lemma mul_k_mem_gcdStratum_of_mem {M M' d : ℕ} [NeZero M] [NeZero M'] (hM : M ∣ M')
    (hdM : d ∣ M) {η : ZMod M} (hη : η ∈ ZMod.gcdStratum M (M / d)) :
    let ξ : ZMod M' := (((M' / M) * η.val : ℕ) : ZMod M')
    ξ ∈ ZMod.gcdStratum M' (M' / d) ∧ (M' / M) ∣ ξ.val ∧ ((ξ.val / (M' / M) : ℕ) : ZMod M) = η := by
  have hk_pos : 0 < M' / M := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M') hM) (NeZero.pos M)
  have hMk : (M' / M) * M = M' := by rw [mul_comm, Nat.mul_div_cancel' hM]
  have hlt : (M' / M) * η.val < M' := by
    calc (M' / M) * η.val < (M' / M) * M := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt η) hk_pos
      _ = M' := hMk
  refine ⟨ZMod.mem_gcdStratum_iff.mpr ?_, ?_, ?_⟩
  · rw [ZMod.val_natCast_of_lt hlt]
    conv_lhs => arg 2; rw [← hMk]
    rw [Nat.gcd_mul_left, ZMod.mem_gcdStratum_iff.mp hη, ← div_mul_k_eq_div hM hdM]
  · rw [ZMod.val_natCast_of_lt hlt]
    exact dvd_mul_right (M' / M) η.val
  · rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ hk_pos, ZMod.natCast_zmod_val]

/-- For $d \mid M$, $\Phi_d(X) \mid F'(X)$ in $\mathbb{R}[X]$ iff $\Phi_d(X) \mid F(X)$. -/
theorem cyclotomic_real_dvd_periodicExtendLeft_iff_of_dvd {M M' d : ℕ} [NeZero M] [NeZero M']
    (hM : M ∣ M') (f : ZMod M → ℝ) (hdM : d ∣ M) :
    Polynomial.cyclotomic d ℝ ∣ ZMod.realMaskPoly M' (periodicExtendLeft M M' hM f) ↔
      Polynomial.cyclotomic d ℝ ∣ ZMod.realMaskPoly M f := by
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdM (NeZero.pos M)).ne'
  have hdM' : d ∣ M' := hdM.trans hM
  have hk_pos : 0 < M' / M := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M') hM) (NeZero.pos M)
  have hk_ne : ((M' / M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  rw [ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero hdM' hd0,
    ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero hdM hd0]
  refine ⟨fun h η hη ↦ ?_, fun h ξ hξ ↦ ?_⟩
  · obtain ⟨hξ_mem, hk, hη_eq⟩ := mul_k_mem_gcdStratum_of_mem hM hdM hη
    have hdft := h _ hξ_mem
    rw [dft_periodicExtendLeft, ite_eq_left_iff.mpr (fun h' ↦ absurd hk h'),
      hη_eq, mul_eq_zero] at hdft
    exact hdft.resolve_left hk_ne
  · obtain ⟨hk, hη_mem⟩ := div_k_mem_gcdStratum_of_mem hM hdM hξ
    rw [dft_periodicExtendLeft, ite_eq_left_iff.mpr (fun h' ↦ absurd hk h'),
      h _ hη_mem, mul_zero]

/-- For $d \mid M$, $\Phi_d(X) \mid G'(X)$ in $\mathbb{R}[X]$ iff $\Phi_d(X) \mid G(X)$. -/
theorem cyclotomic_real_dvd_periodicExtendRight_iff_of_dvd {M M' d : ℕ} [NeZero M] [NeZero M']
    (hM : M ∣ M') (g : ZMod M → ℝ) (hdM : d ∣ M) :
    Polynomial.cyclotomic d ℝ ∣ ZMod.realMaskPoly M' (periodicExtendRight M M' hM g) ↔
      Polynomial.cyclotomic d ℝ ∣ ZMod.realMaskPoly M g := by
  have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdM (NeZero.pos M)).ne'
  have hdM' : d ∣ M' := hdM.trans hM
  rw [ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero hdM' hd0,
    ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero hdM hd0]
  refine ⟨fun h η hη ↦ ?_, fun h ξ hξ ↦ ?_⟩
  · obtain ⟨hξ_mem, hk, hη_eq⟩ := mul_k_mem_gcdStratum_of_mem hM hdM hη
    have hdft := h _ hξ_mem
    rwa [dft_periodicExtendRight, ite_eq_left_iff.mpr (fun h' ↦ absurd hk h'), hη_eq] at hdft
  · obtain ⟨hk, hη_mem⟩ := div_k_mem_gcdStratum_of_mem hM hdM hξ
    rw [dft_periodicExtendRight, ite_eq_left_iff.mpr (fun h' ↦ absurd hk h'), h _ hη_mem]

private lemma not_div_dvd_div_of_not_dvd {M M' s : ℕ} [NeZero M'] (hM : M ∣ M')
    (hsM' : s ∣ M') (hnsM : ¬ s ∣ M) : ¬ (M' / M) ∣ (M' / s) := by
  intro hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hM'_pos : 0 < M' := NeZero.pos M'
  have hM_eq : M' * M = M' * (s * m) := by
    calc M' * M = (s * (M' / s)) * M := by rw [Nat.mul_div_cancel' hsM']
      _ = s * ((M' / M) * m) * M := by rw [hm]
      _ = (M * (M' / M)) * (s * m) := by ring
      _ = M' * (s * m) := by rw [Nat.mul_div_cancel' hM]
  exact hnsM ⟨m, Nat.mul_left_cancel hM'_pos hM_eq⟩

/-- For $s \mid M'$ with $s \nmid M$, $\Phi_s(X) \mid F'(X)$ in $\mathbb{R}[X]$. -/
theorem cyclotomic_real_dvd_periodicExtendLeft_of_not_dvd {M M' s : ℕ} [NeZero M] [NeZero M']
    (hM : M ∣ M') (f : ZMod M → ℝ) (hsM' : s ∣ M') (hnsM : ¬ s ∣ M) :
    Polynomial.cyclotomic s ℝ ∣ ZMod.realMaskPoly M' (periodicExtendLeft M M' hM f) := by
  have hs0 : s ≠ 0 := (Nat.pos_of_dvd_of_pos hsM' (NeZero.pos M')).ne'
  rw [ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero hsM' hs0]
  intro ξ hξ
  have hk_ndvd : ¬ (M' / M) ∣ ξ.val := fun hk ↦
    not_div_dvd_div_of_not_dvd hM hsM' hnsM <| by
      rw [← ZMod.mem_gcdStratum_iff.mp hξ]
      exact Nat.dvd_gcd hk (Nat.div_dvd_of_dvd hM)
  rw [dft_periodicExtendLeft, ite_eq_right_iff.mpr (fun h ↦ absurd h hk_ndvd)]

/-- For $s \mid M'$ with $s \nmid M$, $\Phi_s(X) \nmid G'(X)$ in $\mathbb{R}[X]$. -/
theorem not_cyclotomic_real_dvd_periodicExtendRight_of_not_dvd {M M' s : ℕ} [NeZero M]
    [NeZero M'] (hM : M ∣ M') (g : ZMod M → ℝ) (hsM' : s ∣ M') (hnsM : ¬ s ∣ M) :
    ¬ Polynomial.cyclotomic s ℝ ∣ ZMod.realMaskPoly M' (periodicExtendRight M M' hM g) := by
  have hs0 : s ≠ 0 := (Nat.pos_of_dvd_of_pos hsM' (NeZero.pos M')).ne'
  rw [ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero hsM' hs0]
  intro hall
  let ξ₀ : ZMod M' := ((M' / s : ℕ) : ZMod M')
  have hξ₀ : ξ₀ ∈ ZMod.gcdStratum M' (M' / s) := by
    rw [ZMod.mem_gcdStratum_iff, ZMod.val_natCast, ← Nat.gcd_rec M' (M' / s), Nat.gcd_comm]
    exact Nat.gcd_eq_left (Nat.div_dvd_of_dvd hsM')
  have hk_ndvd : ¬ (M' / M) ∣ ξ₀.val := fun hk ↦
    not_div_dvd_div_of_not_dvd hM hsM' hnsM <| by
      rw [← ZMod.mem_gcdStratum_iff.mp hξ₀]
      exact Nat.dvd_gcd hk (Nat.div_dvd_of_dvd hM)
  have h0 := hall ξ₀ hξ₀
  rw [dft_periodicExtendRight, ite_eq_right_iff.mpr (fun h ↦ absurd h hk_ndvd)] at h0
  exact one_ne_zero h0

/-- The prime-power cyclotomic divisor set of `periodicExtendLeft M M' hM f` is
$S_F \cup \{s \mid M' : s \text{ prime power},\, s \nmid M\}$. -/
theorem realPrimePowCyclotomicDivisors_periodicExtendLeft {M M' : ℕ} [NeZero M] [NeZero M']
    (hM : M ∣ M') (f : ZMod M → ℝ) :
    realPrimePowCyclotomicDivisors M' (periodicExtendLeft M M' hM f) =
      realPrimePowCyclotomicDivisors M f ∪ ((M'.divisors.filter IsPrimePow) \ M.divisors) := by
  ext s
  simp only [mem_realPrimePowCyclotomicDivisors_iff, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_filter, Nat.mem_divisors]
  by_cases hsM : s ∣ M
  · constructor
    · rintro ⟨_, hpp, hdvd⟩
      exact Or.inl ⟨hsM, hpp,
        (cyclotomic_real_dvd_periodicExtendLeft_iff_of_dvd hM f hsM).mp hdvd⟩
    · rintro (⟨_, hpp, hdvd⟩ | ⟨_, hns⟩)
      · exact ⟨hsM.trans hM, hpp,
          (cyclotomic_real_dvd_periodicExtendLeft_iff_of_dvd hM f hsM).mpr hdvd⟩
      · exact absurd ⟨hsM, NeZero.ne M⟩ hns
  · constructor
    · rintro ⟨hsM', hpp, _⟩
      exact Or.inr ⟨⟨⟨hsM', NeZero.ne M'⟩, hpp⟩, fun h ↦ hsM h.1⟩
    · rintro (⟨hs, _⟩ | ⟨⟨⟨hsM', _⟩, hpp⟩, _⟩)
      · exact absurd hs hsM
      · exact ⟨hsM', hpp, cyclotomic_real_dvd_periodicExtendLeft_of_not_dvd hM f hsM' hsM⟩

/-- The prime-power cyclotomic divisor set of `periodicExtendRight M M' hM g` equals $S_G$. -/
theorem realPrimePowCyclotomicDivisors_periodicExtendRight {M M' : ℕ} [NeZero M] [NeZero M']
    (hM : M ∣ M') (g : ZMod M → ℝ) :
    realPrimePowCyclotomicDivisors M' (periodicExtendRight M M' hM g) =
      realPrimePowCyclotomicDivisors M g := by
  ext s
  simp only [mem_realPrimePowCyclotomicDivisors_iff]
  refine ⟨fun ⟨hsM', hpp, hdvd⟩ ↦ ?_, fun ⟨hsM, hpp, hdvd⟩ ↦ ?_⟩
  · by_cases hsM : s ∣ M
    · exact ⟨hsM, hpp, (cyclotomic_real_dvd_periodicExtendRight_iff_of_dvd hM g hsM).mp hdvd⟩
    · exact absurd hdvd (not_cyclotomic_real_dvd_periodicExtendRight_of_not_dvd hM g hsM' hsM)
  · exact ⟨hsM.trans hM, hpp,
      (cyclotomic_real_dvd_periodicExtendRight_iff_of_dvd hM g hsM).mpr hdvd⟩

private lemma prod_primePow_divisors_minFac {n : ℕ} (hn : n ≠ 0) :
    ∏ s ∈ n.divisors.filter IsPrimePow, s.minFac = n := by
  have hmaps : ∀ s ∈ n.divisors.filter IsPrimePow, s.minFac ∈ n.primeFactors := by
    intro s hs
    rw [Finset.mem_filter, Nat.mem_divisors] at hs
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hs.2
    rw [hp.pow_minFac hk.ne']
    exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p hk.ne').trans hs.1.1, hn⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ p ∈ n.primeFactors,
      (∏ s ∈ (n.divisors.filter IsPrimePow).filter (fun s ↦ s.minFac = p), s.minFac) =
        p ^ n.factorization p := fun p hp ↦ by
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hfilt : (n.divisors.filter IsPrimePow).filter (fun s ↦ s.minFac = p) =
        (Finset.Icc 1 (n.factorization p)).image (fun k ↦ p ^ k) := by
      ext s
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_Icc]
      refine ⟨fun ⟨⟨⟨hs_dvd, _⟩, hpp⟩, hmin⟩ ↦ ?_, ?_⟩
      · obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hpp
        rw [hq.pow_minFac hk.ne'] at hmin
        subst hmin
        exact ⟨k, ⟨hk, (hp_prime.pow_dvd_iff_le_factorization hn).mp hs_dvd⟩, rfl⟩
      · rintro ⟨k, ⟨hk1, hkle⟩, rfl⟩
        have hk0 : k ≠ 0 := by omega
        exact ⟨⟨⟨(Nat.pow_dvd_pow p hkle).trans (Nat.ordProj_dvd n p), hn⟩,
          hp_prime.isPrimePow.pow hk0⟩, hp_prime.pow_minFac hk0⟩
    rw [hfilt, Finset.prod_image (fun a _ b _ hab ↦ Nat.pow_right_injective hp_prime.two_le hab)]
    have hconst : (∏ k ∈ Finset.Icc 1 (n.factorization p), (p ^ k).minFac) =
        ∏ _k ∈ Finset.Icc 1 (n.factorization p), p :=
      Finset.prod_congr rfl fun k hk ↦
        hp_prime.pow_minFac (by have := (Finset.mem_Icc.mp hk).1; omega)
    rw [hconst, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  rw [Finset.prod_congr rfl hfiber]
  exact Nat.prod_factorization_pow_eq_self hn

private lemma prod_sdiff_primePow_minFac {M M' : ℕ} [NeZero M] [NeZero M'] (hM : M ∣ M') :
    (∏ s ∈ (M'.divisors.filter IsPrimePow) \ M.divisors, (s.minFac : ℝ)) =
      ((M' / M : ℕ) : ℝ) := by
  have hsub : M.divisors.filter IsPrimePow ⊆ M'.divisors.filter IsPrimePow := by
    intro s hs
    simp only [Finset.mem_filter, Nat.mem_divisors] at hs ⊢
    exact ⟨⟨hs.1.1.trans hM, NeZero.ne M'⟩, hs.2⟩
  have hsdiff : (M'.divisors.filter IsPrimePow) \ (M.divisors.filter IsPrimePow) =
      (M'.divisors.filter IsPrimePow) \ M.divisors := by
    ext s
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hmul : (∏ s ∈ M.divisors.filter IsPrimePow, s.minFac) *
      (∏ s ∈ (M'.divisors.filter IsPrimePow) \ M.divisors, s.minFac) = M' := by
    rw [← hsdiff, mul_comm, Finset.prod_sdiff hsub, prod_primePow_divisors_minFac (NeZero.ne M')]
  rw [prod_primePow_divisors_minFac (NeZero.ne M)] at hmul
  have hnat : (∏ s ∈ (M'.divisors.filter IsPrimePow) \ M.divisors, s.minFac) = M' / M := by
    apply Nat.mul_left_cancel (NeZero.pos M)
    rw [hmul, Nat.mul_div_cancel' hM]
  rw [← Nat.cast_prod, hnat]

/-- `periodicExtendLeft` preserves condition `(T1)`. -/
theorem realSatisfiesT1_periodicExtendLeft {M M' : ℕ} [NeZero M] [NeZero M'] (hM : M ∣ M')
    {f : ZMod M → ℝ} (hf : RealSatisfiesT1 M f) :
    RealSatisfiesT1 M' (periodicExtendLeft M M' hM f) := by
  rw [realSatisfiesT1_iff_totalWeight_eq_prod_minFac] at hf ⊢
  have hwt : totalWeight M' (periodicExtendLeft M M' hM f) =
      ((M' / M : ℕ) : ℝ) * totalWeight M f := Complex.ofReal_injective <| by
    have hL := (totalWeight_eq_eval_one_and_dft_zero (periodicExtendLeft M M' hM f)).2.2
    have hR := (totalWeight_eq_eval_one_and_dft_zero f).2.2
    rw [← totalWeight_eq_sum] at hL hR
    have hk0 : (M' / M) ∣ (0 : ZMod M').val := by simp
    rw [hL, dft_periodicExtendLeft, ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h),
      ZMod.val_zero, Nat.zero_div, Nat.cast_zero, ← hR, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hdisj : Disjoint (realPrimePowCyclotomicDivisors M f)
      ((M'.divisors.filter IsPrimePow) \ M.divisors) :=
    Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦
      (Finset.mem_sdiff.mp hs₂).2 (Nat.mem_divisors.mpr
        ⟨(mem_realPrimePowCyclotomicDivisors_iff.mp hs₁).1, NeZero.ne M⟩)
  rw [hwt, realPrimePowCyclotomicDivisors_periodicExtendLeft, Finset.prod_union hdisj, hf,
    prod_sdiff_primePow_minFac hM, mul_comm]

/-- `periodicExtendRight` preserves condition `(T1)`. -/
theorem realSatisfiesT1_periodicExtendRight {M M' : ℕ} [NeZero M] [NeZero M'] (hM : M ∣ M')
    {g : ZMod M → ℝ} (hg : RealSatisfiesT1 M g) :
    RealSatisfiesT1 M' (periodicExtendRight M M' hM g) := by
  rw [realSatisfiesT1_iff_totalWeight_eq_prod_minFac] at hg ⊢
  have hwt : totalWeight M' (periodicExtendRight M M' hM g) =
      totalWeight M g := Complex.ofReal_injective <| by
    have hL := (totalWeight_eq_eval_one_and_dft_zero (periodicExtendRight M M' hM g)).2.2
    have hR := (totalWeight_eq_eval_one_and_dft_zero g).2.2
    rw [← totalWeight_eq_sum] at hL hR
    have hk0 : (M' / M) ∣ (0 : ZMod M').val := by simp
    rw [hL, dft_periodicExtendRight, ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h),
      ZMod.val_zero, Nat.zero_div, Nat.cast_zero, ← hR]
  rw [hwt, realPrimePowCyclotomicDivisors_periodicExtendRight, hg]

/-- If $f$ violates condition `(T2)` on $\mathbb{Z}/M\mathbb{Z}$, then `periodicExtendLeft`
violates `(T2)` on $\mathbb{Z}/M'\mathbb{Z}$. -/
theorem not_realSatisfiesT2_periodicExtendLeft {M M' : ℕ} [NeZero M] [NeZero M'] (hM : M ∣ M')
    {f : ZMod M → ℝ} (hf : ¬ RealSatisfiesT2 M f) :
    ¬ RealSatisfiesT2 M' (periodicExtendLeft M M' hM f) := by
  rw [realSatisfiesT2_iff] at hf ⊢
  push Not at hf ⊢
  obtain ⟨S, hS, hcop, hSne, hndvd⟩ := hf
  have hS_sub : S ⊆ realPrimePowCyclotomicDivisors M' (periodicExtendLeft M M' hM f) := by
    rw [realPrimePowCyclotomicDivisors_periodicExtendLeft]
    exact hS.trans Finset.subset_union_left
  have hdvdM : (∏ s ∈ S, s) ∣ M :=
    ZMod.prod_dvd_of_pairwise_coprime hcop fun s hs ↦
      (mem_realPrimePowCyclotomicDivisors_iff.mp (hS hs)).1
  refine ⟨S, hS_sub, hcop, hSne, fun hdvd ↦ hndvd ?_⟩
  exact (cyclotomic_real_dvd_periodicExtendLeft_iff_of_dvd hM f hdvdM).mp hdvd

/-- If $g$ violates condition `(T2)` on $\mathbb{Z}/M\mathbb{Z}$, then `periodicExtendRight`
violates `(T2)` on $\mathbb{Z}/M'\mathbb{Z}$. -/
theorem not_realSatisfiesT2_periodicExtendRight {M M' : ℕ} [NeZero M] [NeZero M'] (hM : M ∣ M')
    {g : ZMod M → ℝ} (hg : ¬ RealSatisfiesT2 M g) :
    ¬ RealSatisfiesT2 M' (periodicExtendRight M M' hM g) := by
  rw [realSatisfiesT2_iff] at hg ⊢
  push Not at hg ⊢
  obtain ⟨S, hS, hcop, hSne, hndvd⟩ := hg
  have hS_sub : S ⊆ realPrimePowCyclotomicDivisors M' (periodicExtendRight M M' hM g) := by
    rw [realPrimePowCyclotomicDivisors_periodicExtendRight]
    exact hS
  have hdvdM : (∏ s ∈ S, s) ∣ M :=
    ZMod.prod_dvd_of_pairwise_coprime hcop fun s hs ↦
      (mem_realPrimePowCyclotomicDivisors_iff.mp (hS hs)).1
  refine ⟨S, hS_sub, hcop, hSne, fun hdvd ↦ hndvd ?_⟩
  exact (cyclotomic_real_dvd_periodicExtendRight_iff_of_dvd hM g hdvdM).mp hdvd

/-- **Section 1.3 periodic extension theorem (L446–447)**: for primes $p < q < p^2$ and every
nonzero modulus $M'$ divisible by $p^4 q^2$, there exists a functional pd-tiling $(f', g')$ of
$\mathbb{Z}/M'\mathbb{Z}$ by exact-$\gcd$ step functions both satisfying `(T1)` such that neither
$F'$ nor $G'$ satisfies `(T2)`. -/
theorem exists_functionalPdTiling_stepFun_t1_not_t2_of_dvd {p q M' : ℕ} [NeZero M']
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hqp2 : q < p ^ 2)
    (hM : p ^ 4 * q ^ 2 ∣ M') :
    ∃ f' g' : ZMod M' → ℝ, IsFunctionalPdTiling M' f' g' ∧
      ZMod.IsStepFun M' f' ∧ ZMod.IsStepFun M' g' ∧
      RealSatisfiesT1 M' f' ∧ RealSatisfiesT1 M' g' ∧
      ¬ RealSatisfiesT2 M' f' ∧ ¬ RealSatisfiesT2 M' g' := by
  have : NeZero (p ^ 4 * q ^ 2) :=
    ⟨mul_ne_zero (pow_ne_zero 4 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
  refine ⟨periodicExtendLeft (p ^ 4 * q ^ 2) M' hM (counterF p q),
    periodicExtendRight (p ^ 4 * q ^ 2) M' hM (counterG p q), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isFunctionalPdTiling_periodicExtend hM
      (isFunctionalPdTiling_counterF_counterG hp hq hpq hqp2)
  · exact isStepFun_periodicExtendLeft hM (isStepFun_counterF p q)
  · exact isStepFun_periodicExtendRight hM (isStepFun_counterG p q)
  · exact realSatisfiesT1_periodicExtendLeft hM (realSatisfiesT1_counterF hp hq hpq hqp2)
  · exact realSatisfiesT1_periodicExtendRight hM (realSatisfiesT1_counterG hp hq hpq)
  · exact not_realSatisfiesT2_periodicExtendLeft hM (not_realSatisfiesT2_counterF hp hq hpq hqp2)
  · exact not_realSatisfiesT2_periodicExtendRight hM (not_realSatisfiesT2_counterG hp hq hpq)

private lemma isPrimePow_dvd_mul_primes_eq {p q s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hsM : s ∣ p * q) (hpp : IsPrimePow s) : s = p ∨ s = q := by
  obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hpp
  rcases hr.dvd_mul.mp ((dvd_pow_self r hk.ne').trans hsM) with hrp | hrq
  · rw [← (hp.dvd_iff_eq hr.ne_one).mp hrp] at hsM ⊢
    have hkd : p ^ k ∣ p ^ 1 :=
      (((Nat.coprime_primes hp hq).mpr hpq).pow_left k).dvd_of_dvd_mul_right
        (by simpa [pow_one] using hsM)
    have hkle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hkd
    have hk1 : k = 1 := by omega
    simp [hk1]
  · rw [← (hq.dvd_iff_eq hr.ne_one).mp hrq] at hsM ⊢
    have hkd : q ^ k ∣ q ^ 1 :=
      (((Nat.coprime_primes hq hp).mpr hpq.symm).pow_left k).dvd_of_dvd_mul_right
        (by simpa [pow_one, mul_comm] using hsM)
    have hkle := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hkd
    have hk1 : k = 1 := by omega
    simp [hk1]

private lemma realSatisfiesT2_left_of_isFunctionalPdTiling_mul_primes {p q M : ℕ} [NeZero M]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hM : M = p * q) {f g : ZMod M → ℝ}
    (hfg : IsFunctionalPdTiling M f g) (hfT1 : RealSatisfiesT1 M f) :
    RealSatisfiesT2 M f := by
  subst hM
  rw [realSatisfiesT2_iff]
  intro S hS _hcop ⟨s₀, hs₀⟩
  by_cases hboth :
      p ∈ realPrimePowCyclotomicDivisors (p * q) f ∧
        q ∈ realPrimePowCyclotomicDivisors (p * q) f
  · have hSF : realPrimePowCyclotomicDivisors (p * q) f = {p, q} := by
      ext s
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · have hs' := mem_realPrimePowCyclotomicDivisors_iff.mp hs
        rcases isPrimePow_dvd_mul_primes_eq hp hq hpq hs'.1 hs'.2.1 with rfl | rfl <;> simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact hboth.1
        · exact hboth.2
    have hwt_f : totalWeight (p * q) f = (p : ℝ) * (q : ℝ) := by
      rw [realSatisfiesT1_iff_totalWeight_eq_prod_minFac, hSF, Finset.prod_pair hpq,
        hp.minFac_eq, hq.minFac_eq] at hfT1
      exact hfT1
    rcases (isFunctionalPdTiling_iff_dft_mul f g).mp hfg with ⟨_, ⟨hg0, hg_nn, _⟩, hmul⟩
    have h0 := hmul 0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h0
    have hwt0 :
        totalWeight (p * q) f * totalWeight (p * q) g = ((p * q : ℕ) : ℝ) := by
      have hLf := (totalWeight_eq_eval_one_and_dft_zero f).2.2
      have hLg := (totalWeight_eq_eval_one_and_dft_zero g).2.2
      rw [← totalWeight_eq_sum] at hLf hLg
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul, hLf, hLg, h0, Complex.ofReal_natCast]
    have hwt_g : totalWeight (p * q) g = 1 := by
      have hpq_ne : (p : ℝ) * (q : ℝ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hq.ne_zero)
      rw [hwt_f, Nat.cast_mul] at hwt0
      exact mul_left_cancel₀ hpq_ne (hwt0.trans (mul_one _).symm)
    have hsum_erase : ∑ z ∈ (Finset.univ : Finset (ZMod (p * q))).erase 0, g z = 0 := by
      have hsum := totalWeight_eq_sum g ▸ hwt_g
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (p * q))), hg0] at hsum
      linarith
    have hg_eq : g = ZMod.setRealWeight ({0} : Finset (ZMod (p * q))) := by
      ext z
      simp only [ZMod.setRealWeight_apply, Finset.mem_singleton]
      by_cases hz : z = 0
      · subst hz; simp [hg0]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz)]
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ hg_nn _)).mp hsum_erase z
          (Finset.mem_erase.mpr ⟨hz, Finset.mem_univ z⟩)
    have hdft_f_zero : ∀ ξ : ZMod (p * q), ξ ≠ 0 →
        ZMod.dft (Complex.ofReal ∘ f) ξ = 0 := fun ξ hξ ↦ by
      have hξ' := hmul ξ
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hξ), hg_eq,
        dft_setRealWeight_singleton_zero (p * q) ξ, mul_one] at hξ'
      exact hξ'
    have hdvd_pq : Polynomial.cyclotomic (p * q) ℝ ∣ ZMod.realMaskPoly (p * q) f := by
      rw [ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero dvd_rfl (NeZero.ne (p * q))]
      intro ξ hξ
      apply hdft_f_zero
      intro h0ξ
      subst h0ξ
      simp only [ZMod.mem_gcdStratum_iff, ZMod.val_zero, Nat.gcd_zero_left,
        Nat.div_self (NeZero.pos (p * q))] at hξ
      have hpq1 : 1 < p * q := by nlinarith [hp.two_le, hq.two_le]
      exact hpq1.ne' hξ
    have hmem_pq : ∀ s ∈ S, s = p ∨ s = q := fun s hs ↦ by
      have hs' := mem_realPrimePowCyclotomicDivisors_iff.mp (hS hs)
      exact isPrimePow_dvd_mul_primes_eq hp hq hpq hs'.1 hs'.2.1
    by_cases hpS : p ∈ S <;> by_cases hqS : q ∈ S
    · have hSeq : S = {p, q} := by
        ext s
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hmem_pq s, fun h ↦ h.elim (fun h1 ↦ h1 ▸ hpS) (fun h2 ↦ h2 ▸ hqS)⟩
      rw [hSeq, Finset.prod_pair hpq]
      exact hdvd_pq
    · have hSeq : S = {p} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hpS, fun s hs ↦
        (hmem_pq s hs).resolve_right (fun h ↦ hqS (h ▸ hs))⟩
      rw [hSeq, Finset.prod_singleton]
      exact (mem_realPrimePowCyclotomicDivisors_iff.mp hboth.1).2.2
    · have hSeq : S = {q} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hqS, fun s hs ↦
        (hmem_pq s hs).resolve_left (fun h ↦ hpS (h ▸ hs))⟩
      rw [hSeq, Finset.prod_singleton]
      exact (mem_realPrimePowCyclotomicDivisors_iff.mp hboth.2).2.2
    · rcases hmem_pq s₀ hs₀ with rfl | rfl
      · exact absurd hs₀ hpS
      · exact absurd hs₀ hqS
  · have hSeq : S = {s₀} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hs₀, fun s hs ↦ by_contra fun hne ↦ ?_⟩
      have hs' := mem_realPrimePowCyclotomicDivisors_iff.mp (hS hs)
      have hs₀' := mem_realPrimePowCyclotomicDivisors_iff.mp (hS hs₀)
      rcases isPrimePow_dvd_mul_primes_eq hp hq hpq hs'.1 hs'.2.1 with rfl | rfl <;>
        rcases isPrimePow_dvd_mul_primes_eq hp hq hpq hs₀'.1 hs₀'.2.1 with h1 | h2
      · exact hne h1.symm
      · rw [h2] at hs₀; exact hboth ⟨hS hs, hS hs₀⟩
      · rw [h1] at hs₀; exact hboth ⟨hS hs₀, hS hs⟩
      · exact hne h2.symm
    rw [hSeq, Finset.prod_singleton]
    exact (mem_realPrimePowCyclotomicDivisors_iff.mp (hS hs₀)).2.2

/-- **Section 1.3 semiprime remark (`L447`)**: if $p \ne q$ are primes, $M = pq$, and $(f, g)$ is
a functional pd-tiling of $\mathbb{Z}/M\mathbb{Z}$ such that both $F$ and $G$ satisfy `(T1)`, then
both $F$ and $G$ also satisfy `(T2)`. -/
theorem realSatisfiesT2_of_isFunctionalPdTiling_mul_primes {p q M : ℕ} [NeZero M]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hM : M = p * q) {f g : ZMod M → ℝ}
    (hfg : IsFunctionalPdTiling M f g)
    (hfT1 : RealSatisfiesT1 M f) (hgT1 : RealSatisfiesT1 M g) :
    RealSatisfiesT2 M f ∧ RealSatisfiesT2 M g :=
  ⟨realSatisfiesT2_left_of_isFunctionalPdTiling_mul_primes hp hq hpq hM hfg hfT1,
    realSatisfiesT2_left_of_isFunctionalPdTiling_mul_primes hp hq hpq hM hfg.symm hgT1⟩

end CyclotomicAndCovenMeyerowitz

end Papers.arxiv_2411_03854
