module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a Goldbach-Type
   Problem for the Liouville Function", arXiv:2404.12117, https://arxiv.org/abs/2404.12117, DOI:
   https://doi.org/10.1093/imrn/rnae149. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Papers.arxiv_2404_12117.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Exponential Sums of the Liouville Function and Small-Dilation Rigidity

This module defines the mod-$p$ exponential sum $S_\lambda(\xi) = \sum_{1 \le n < p}
\lambda(n) e(n\xi / p)$ on $\mathbb{Z}/p\mathbb{Z}$, proves its quadratic mean, Parseval, and
dilated inner-product identities, establishes the shift relations for $\lambda$ modulo $2$ and $3$,
proves dilation by $2$ and $3$, and shows that dilation by $r$ implies mod-$p$ periodicity of
$\lambda$ on multiples of $r$.

## Main declarations

- `Papers.arxiv_2404_12117.liouvilleExpSum`: the exponential sum $S_\lambda(\xi)$ on `ZMod p`.
- `Papers.arxiv_2404_12117.sum_liouvilleExpSum_sq`,
  `Papers.arxiv_2404_12117.sum_norm_liouvilleExpSum_sq`,
  `Papers.arxiv_2404_12117.sum_liouvilleExpSum_mul_conj`: quadratic mean, Parseval, and dilated
  inner-product identities for $S_\lambda(\xi)$.
- `Papers.arxiv_2404_12117.liouvilleExpSum_dilate_of_inner_eq`: deduction of pointwise dilation
  $S_\lambda(d\xi) = \eta S_\lambda(\xi)$ from the extremal inner-product value.
- `Papers.arxiv_2404_12117.liouville_add_of_odd`,
  `Papers.arxiv_2404_12117.liouville_two_mul_add_of_modEq_three`,
  `Papers.arxiv_2404_12117.liouville_two_mul_sub_of_modEq_three`: shift relations for $\lambda$
  when $|\mathcal{L}_\lambda(p)| = p - 1$.
- `Papers.arxiv_2404_12117.liouvilleExpSum_three_mul_and_two_mul`,
  `Papers.arxiv_2404_12117.liouvilleExpSum_three_pow`,
  `Papers.arxiv_2404_12117.liouvilleExpSum_two_pow`: dilation of $S_\lambda(\xi)$ by $2$ and
  $3$.
- `Papers.arxiv_2404_12117.liouville_mod_eq_mul_of_dilation`: mod-$p$ periodicity of $\lambda$
  from dilation of $S_\lambda$.

## Source correspondence

- `LGConjV5.tex` (`arXiv:2404.12117`):
  - Section 2.1: `liouvilleExpSum`, `sum_liouvilleExpSum_sq`, `sum_norm_liouvilleExpSum_sq`.
  - Lemma: `liouville_add_of_odd`,
    `liouville_two_mul_add_of_modEq_three`, `liouville_two_mul_sub_of_modEq_three`.
  - Lemma: `liouvilleExpSum_two_mul`, `liouvilleExpSum_three_mul`,
    `liouvilleExpSum_three_mul_and_two_mul`, `liouvilleExpSum_three_pow`,
    `liouvilleExpSum_two_pow`.
  - Lemma: `liouville_mod_eq_mul_of_dilation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_12117

open ArithmeticFunction Complex Finset
open scoped ComplexConjugate

/-- The mod-$p$ exponential sum $S_\lambda(\xi) = \sum_{1 \le n < p} \lambda(n) e(n\xi / p)$
for $\xi \in \mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def liouvilleExpSum (p : ℕ) [NeZero p] (ξ : ZMod p) : ℂ :=
  ∑ n ∈ Finset.Ico 1 p, (liouville n : ℂ) * ZMod.stdAddChar ((n : ZMod p) * ξ)

/-- Definitional expansion of `liouvilleExpSum`. -/
theorem liouvilleExpSum_def (p : ℕ) [NeZero p] (ξ : ZMod p) :
    liouvilleExpSum p ξ =
      ∑ n ∈ Finset.Ico 1 p, (liouville n : ℂ) * ZMod.stdAddChar ((n : ZMod p) * ξ) :=
  rfl

/-- Evaluation of `liouvilleExpSum` at `0`. -/
@[simp]
theorem liouvilleExpSum_zero (p : ℕ) [NeZero p] :
    liouvilleExpSum p 0 = ∑ n ∈ Finset.Ico 1 p, (liouville n : ℂ) := by
  simp [liouvilleExpSum_def]

/-- Complex conjugation of the standard additive character on `ZMod p`. -/
theorem star_stdAddChar (p : ℕ) [NeZero p] (a : ZMod p) :
    starRingEnd ℂ (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective a
  rw [ZMod.stdAddChar_coe, ← Int.cast_neg, ZMod.stdAddChar_coe, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

/-- Orthogonality of the standard additive character on `ZMod p`. -/
theorem sum_stdAddChar_mul (p : ℕ) [NeZero p] (a : ZMod p) :
    ∑ ξ : ZMod p, ZMod.stdAddChar (a * ξ) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [ZMod.card]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
    have hne : ZMod.stdAddChar.mulShift a ≠ 1 := by
      intro h1
      have hval := DFunLike.congr_fun h1 1
      simp only [AddChar.mulShift_apply, mul_one, one_apply] at hval
      exact ha (ZMod.injective_stdAddChar (hval.trans ZMod.stdAddChar.map_zero_eq_one.symm))
    simpa [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one hne

/-- Quadratic mean identity $\sum_{\xi \pmod p} S_\lambda(\xi)^2 = p \mathcal{L}_\lambda(p)$. -/
theorem sum_liouvilleExpSum_sq (p : ℕ) [NeZero p] :
    ∑ ξ : ZMod p, liouvilleExpSum p ξ ^ 2 = (p : ℂ) * (liouvilleConvSum p : ℂ) := by
  simp_rw [liouvilleExpSum_def, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ x ∈ Finset.Ico 1 p, ∑ ξ : ZMod p, ∑ y ∈ Finset.Ico 1 p,
        ((liouville x : ℂ) * ZMod.stdAddChar ((x : ZMod p) * ξ)) *
          ((liouville y : ℂ) * ZMod.stdAddChar ((y : ZMod p) * ξ))) =
      ∑ x ∈ Finset.Ico 1 p, ∑ y ∈ Finset.Ico 1 p,
        ((liouville x : ℂ) * (liouville y : ℂ)) *
          ∑ ξ : ZMod p, ZMod.stdAddChar (((x : ZMod p) + (y : ZMod p)) * ξ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [add_mul, AddChar.map_add_eq_mul]
    ring
  rw [hswap]
  simp_rw [sum_stdAddChar_mul]
  rw [liouvilleConvSum_def, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_Ico] at hx
  have hsingle :
      (∑ y ∈ Finset.Ico 1 p, ((liouville x : ℂ) * (liouville y : ℂ)) *
        if (x : ZMod p) + (y : ZMod p) = 0 then (p : ℂ) else 0) =
      (p : ℂ) * ((liouville x : ℂ) * (liouville (p - x) : ℂ)) := by
    rw [Finset.sum_eq_single (p - x)]
    · have h0 : (x : ZMod p) + ((p - x : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub hx.2.le, add_sub_cancel, ZMod.natCast_self]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]; ring
    · intro y hy hne
      rw [Finset.mem_Ico] at hy
      have hne0 : (x : ZMod p) + (y : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ x + y := by
          rwa [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
        obtain ⟨k, hk⟩ := hdvd
        have hk1 : k = 1 := by nlinarith
        have hxy : x + y = p := by rw [hk, hk1, mul_one]
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hnot
  simpa [Int.cast_mul] using hsingle

/-- Dilated inner-product identity expressing
$\sum_{\xi \pmod p} S_\lambda(d\xi) \overline{S_\lambda(\xi)}$ as a congruence sum. -/
theorem sum_liouvilleExpSum_mul_conj (p : ℕ) [NeZero p] (d : ℕ) :
    ∑ ξ : ZMod p, liouvilleExpSum p ((d : ZMod p) * ξ) * starRingEnd ℂ (liouvilleExpSum p ξ) =
      (p : ℂ) * ∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
        if ((d * n : ℕ) : ZMod p) = (m : ZMod p) then
          (liouville m : ℂ) * (liouville n : ℂ)
        else 0 := by
  simp_rw [liouvilleExpSum_def, map_sum, map_mul, map_intCast, star_stdAddChar,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap :
      (∑ n ∈ Finset.Ico 1 p, ∑ ξ : ZMod p, ∑ m ∈ Finset.Ico 1 p,
        ((liouville n : ℂ) * ZMod.stdAddChar ((n : ZMod p) * ((d : ZMod p) * ξ))) *
          ((liouville m : ℂ) * ZMod.stdAddChar (-((m : ZMod p) * ξ)))) =
      ∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
        ((liouville m : ℂ) * (liouville n : ℂ)) *
          ∑ ξ : ZMod p, ZMod.stdAddChar ((((d * n : ℕ) : ZMod p) - (m : ZMod p)) * ξ) := by
    have hinner_swap :
        (∑ n ∈ Finset.Ico 1 p, ∑ ξ : ZMod p, ∑ m ∈ Finset.Ico 1 p,
          ((liouville n : ℂ) * ZMod.stdAddChar ((n : ZMod p) * ((d : ZMod p) * ξ))) *
            ((liouville m : ℂ) * ZMod.stdAddChar (-((m : ZMod p) * ξ)))) =
        ∑ n ∈ Finset.Ico 1 p, ∑ m ∈ Finset.Ico 1 p, ∑ ξ : ZMod p,
          ((liouville n : ℂ) * ZMod.stdAddChar ((n : ZMod p) * ((d : ZMod p) * ξ))) *
            ((liouville m : ℂ) * ZMod.stdAddChar (-((m : ZMod p) * ξ))) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hinner_swap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    have harg : (n : ZMod p) * ((d : ZMod p) * ξ) + -((m : ZMod p) * ξ) =
        (((d * n : ℕ) : ZMod p) - (m : ZMod p)) * ξ := by
      push_cast; ring
    rw [mul_left_comm, mul_assoc _ (ZMod.stdAddChar _), ← AddChar.map_add_eq_mul, harg]
    ring
  rw [hswap]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sum_stdAddChar_mul]
  by_cases h : ((d * n : ℕ) : ZMod p) = (m : ZMod p)
  · rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd (sub_eq_zero.mpr h) h0),
      ite_eq_left_iff.mpr (fun h0 ↦ absurd h h0)]
    ring
  · have hsub : ((d * n : ℕ) : ZMod p) - (m : ZMod p) ≠ 0 := sub_ne_zero.mpr h
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hsub),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h), mul_zero, mul_zero]

/-- Parseval's identity $\sum_{\xi \pmod p} |S_\lambda(\xi)|^2 = p(p - 1)$. -/
theorem sum_norm_liouvilleExpSum_sq (p : ℕ) [NeZero p] :
    ∑ ξ : ZMod p, ‖liouvilleExpSum p ξ‖ ^ 2 = (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by
  have h1 := sum_liouvilleExpSum_mul_conj p 1
  have hdiag :
      (∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
        if ((1 * n : ℕ) : ZMod p) = (m : ZMod p) then
          (liouville m : ℂ) * (liouville n : ℂ)
        else 0) = ((p - 1 : ℕ) : ℂ) := by
    have hterm : ∀ m ∈ Finset.Ico 1 p,
        (∑ n ∈ Finset.Ico 1 p,
          if ((1 * n : ℕ) : ZMod p) = (m : ZMod p) then
            (liouville m : ℂ) * (liouville n : ℂ)
          else 0) = 1 := by
      intro m hm
      have hm' := Finset.mem_Ico.mp hm
      rw [Finset.sum_eq_single m]
      · simp only [one_mul, ↓reduceIte]
        exact_mod_cast liouville_mul_self_eq_one (by omega)
      · intro n hn hnm
        rw [Finset.mem_Ico] at hn
        have hne : ((1 * n : ℕ) : ZMod p) ≠ (m : ZMod p) := by
          rw [one_mul]
          intro hcast
          exact hnm ((ZMod.val_natCast_of_lt hn.2).symm.trans
            ((congrArg ZMod.val hcast).trans (ZMod.val_natCast_of_lt hm'.2)))
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      · intro hnot; exact absurd hm hnot
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [hdiag] at h1
  simp only [Nat.cast_one, one_mul] at h1
  have hre := congrArg Complex.re h1
  simpa [Complex.mul_conj', ← Complex.ofReal_pow] using hre

/-- Extremal $L^2$ rigidity: if $p$ is prime, $1 \le d < p$, $\eta^2 = 1$, and
$\sum_{\xi \pmod p} S_\lambda(d\xi) \overline{S_\lambda(\xi)} = \eta p (p - 1)$, then
$S_\lambda(d\xi) = \eta S_\lambda(\xi)$ for all $\xi \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem liouvilleExpSum_dilate_of_inner_eq (p : ℕ) [NeZero p] (hp : p.Prime) {d : ℕ}
    (hd1 : 1 ≤ d) (hdp : d < p) (η : ℤ) (hη : η ^ 2 = 1)
    (hinner : ∑ ξ : ZMod p, liouvilleExpSum p ((d : ZMod p) * ξ) *
      starRingEnd ℂ (liouvilleExpSum p ξ) = (η : ℂ) * (p : ℂ) * ((p - 1 : ℕ) : ℂ))
    (ξ : ZMod p) :
    liouvilleExpSum p ((d : ZMod p) * ξ) = (η : ℂ) * liouvilleExpSum p ξ := by
  have : Fact p.Prime := ⟨hp⟩
  have hd_ne : (d : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hbij : ∑ ζ : ZMod p, ‖liouvilleExpSum p ((d : ZMod p) * ζ)‖ ^ 2 =
      ∑ ζ : ZMod p, ‖liouvilleExpSum p ζ‖ ^ 2 :=
    Fintype.sum_bijective (fun ζ : ZMod p ↦ (d : ZMod p) * ζ)
      (mulLeft_bijective₀ (d : ZMod p) hd_ne) _ _ fun _ ↦ rfl
  have hre : ∑ ζ : ZMod p,
      (liouvilleExpSum p ((d : ZMod p) * ζ) * starRingEnd ℂ (liouvilleExpSum p ζ)).re =
      (η : ℝ) * ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
    have h := congrArg Complex.re hinner
    simpa [map_sum, mul_assoc] using h
  have hηR : (η : ℝ) ^ 2 = 1 := by exact_mod_cast hη
  have hsum_zero :
      ∑ ζ : ZMod p, ‖liouvilleExpSum p ((d : ZMod p) * ζ) - (η : ℂ) * liouvilleExpSum p ζ‖ ^ 2 =
        0 := by
    have hpt : ∀ ζ : ZMod p,
        ‖liouvilleExpSum p ((d : ZMod p) * ζ) - (η : ℂ) * liouvilleExpSum p ζ‖ ^ 2 =
          ‖liouvilleExpSum p ((d : ZMod p) * ζ)‖ ^ 2 + ‖liouvilleExpSum p ζ‖ ^ 2 -
            2 * (η : ℝ) *
              (liouvilleExpSum p ((d : ZMod p) * ζ) * starRingEnd ℂ (liouvilleExpSum p ζ)).re := by
      intro ζ
      set z := liouvilleExpSum p ((d : ZMod p) * ζ)
      set w := liouvilleExpSum p ζ
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
      have hnw : Complex.normSq ((η : ℂ) * w) = Complex.normSq w := by
        rw [Complex.normSq_mul, Complex.normSq_intCast, ← sq, hηR, one_mul]
      have hre_eq : (z * starRingEnd ℂ ((η : ℂ) * w)).re =
          (η : ℝ) * (z * starRingEnd ℂ w).re := by
        rw [map_mul, map_intCast, mul_left_comm, ← Complex.ofReal_intCast, Complex.re_ofReal_mul]
      rw [hnw, hre_eq]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hbij, sum_norm_liouvilleExpSum_sq p, hre]
    calc
      (p : ℝ) * ((p - 1 : ℕ) : ℝ) + (p : ℝ) * ((p - 1 : ℕ) : ℝ) -
          2 * (η : ℝ) * ((η : ℝ) * ((p : ℝ) * ((p - 1 : ℕ) : ℝ)))
        = 2 * (1 - (η : ℝ) ^ 2) * ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by ring
      _ = 0 := by rw [hηR]; ring
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero ξ
    (Finset.mem_univ ξ)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

/-- Odd shift relation: if $p > 2$ is prime, $|\mathcal{L}_\lambda(p)| = p - 1$, and $1 \le m < p$
is odd, then $\lambda(p + m) = \lambda(m)$. -/
theorem liouville_add_of_odd {p m : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hm1 : 1 ≤ m) (hmp : m < p)
    (hEq : |liouvilleConvSum p| = (p : ℤ) - 1) (hodd : Odd m) :
    liouville (p + m) = liouville m := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨a, ha⟩ := hp_odd.add_odd hodd
  obtain ⟨b, hb⟩ := Nat.Odd.sub_odd hp_odd hodd
  have h1 := liouville_mul_sub_eq_of_abs_liouvilleConvSum_eq hEq (by omega : 1 ≤ a)
    (by omega : a < p)
  rw [show p - a = b by omega] at h1
  have h2_sq : liouville 2 ^ 2 = 1 := liouville_sq_eq_one (by decide)
  have hmul : liouville (p + m) * liouville (p - m) = liouville (p - 1) := by
    rw [show p + m = 2 * a by omega, show p - m = 2 * b by omega,
      liouville_apply_mul 2 a, liouville_apply_mul 2 b]
    calc
      liouville 2 * liouville a * (liouville 2 * liouville b)
        = liouville 2 ^ 2 * (liouville a * liouville b) := by ring
      _ = liouville (p - 1) := by rw [h2_sq, one_mul, h1]
  have hm_prod := liouville_mul_sub_eq_of_abs_liouvilleConvSum_eq hEq hm1 hmp
  exact mul_right_cancel₀ (liouville_ne_zero (by omega)) (hmul.trans hm_prod.symm)

/-- Mod-$3$ shift relation for $m \equiv p \pmod 3$: if $p > 2$, $|\mathcal{L}_\lambda(p)| = p - 1$,
and $1 \le m < p$ satisfies $m \equiv p \pmod 3$, then $\lambda(2p + m) = \lambda(m)$. -/
theorem liouville_two_mul_add_of_modEq_three {p m : ℕ} (hp2 : 2 < p)
    (hm1 : 1 ≤ m) (hmp : m < p) (hEq : |liouvilleConvSum p| = (p : ℤ) - 1)
    (hmod : m % 3 = p % 3) :
    liouville (2 * p + m) = liouville m := by
  obtain ⟨a, ha⟩ : 3 ∣ 2 * p + m := by omega
  obtain ⟨b, hb⟩ : 3 ∣ p - m := by omega
  have h1 := liouville_mul_sub_eq_of_abs_liouvilleConvSum_eq hEq (by omega : 1 ≤ a)
    (by omega : a < p)
  rw [show p - a = b by omega] at h1
  have h3_sq : liouville 3 ^ 2 = 1 := liouville_sq_eq_one (by decide)
  have hmul : liouville (2 * p + m) * liouville (p - m) = liouville (p - 1) := by
    rw [ha, hb, liouville_apply_mul 3 a, liouville_apply_mul 3 b]
    calc
      liouville 3 * liouville a * (liouville 3 * liouville b)
        = liouville 3 ^ 2 * (liouville a * liouville b) := by ring
      _ = liouville (p - 1) := by rw [h3_sq, one_mul, h1]
  have hm_prod := liouville_mul_sub_eq_of_abs_liouvilleConvSum_eq hEq hm1 hmp
  exact mul_right_cancel₀ (liouville_ne_zero (by omega)) (hmul.trans hm_prod.symm)

/-- Mod-$3$ shift relation for $m \equiv 2p \pmod 3$: if $p > 2$ is prime,
$|\mathcal{L}_\lambda(p)| = p - 1$, and $1 \le m < p$ satisfies $m \equiv 2p \pmod 3$, then
$\lambda(2p - m) = \lambda(p - 1)\lambda(m)$. -/
theorem liouville_two_mul_sub_of_modEq_three {p m : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hm1 : 1 ≤ m) (hmp : m < p) (hEq : |liouvilleConvSum p| = (p : ℤ) - 1)
    (hmod : m % 3 = (2 * p) % 3) :
    liouville (2 * p - m) = liouville (p - 1) * liouville m := by
  obtain ⟨a, ha⟩ : 3 ∣ 2 * p - m := by omega
  obtain ⟨b, hb⟩ : 3 ∣ p + m := by omega
  have h1 := liouville_mul_sub_eq_of_abs_liouvilleConvSum_eq hEq (by omega : 1 ≤ a)
    (by omega : a < p)
  rw [show p - a = b by omega] at h1
  have h3_sq : liouville 3 ^ 2 = 1 := liouville_sq_eq_one (by decide)
  have hmul : liouville (2 * p - m) * liouville (p + m) = liouville (p - 1) := by
    rw [ha, hb, liouville_apply_mul 3 a, liouville_apply_mul 3 b]
    calc
      liouville 3 * liouville a * (liouville 3 * liouville b)
        = liouville 3 ^ 2 * (liouville a * liouville b) := by ring
      _ = liouville (p - 1) := by rw [h3_sq, one_mul, h1]
  have hpm_add : liouville (p + m) = liouville m := by
    rcases Nat.even_or_odd m with heven | hodd
    · have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
      have hpm_odd : Odd (p - m) := by
        obtain ⟨u, hu⟩ := hp_odd
        obtain ⟨v, hv⟩ := heven
        exact ⟨u - v, by omega⟩
      have hrel := liouville_add_of_odd hp hp2 (by omega) (by omega) hEq hpm_odd
      rw [show p + (p - m) = 2 * p - m by omega] at hrel
      have hm_prod := liouville_mul_sub_eq_of_abs_liouvilleConvSum_eq hEq hm1 hmp
      have hsq : liouville (p + m) * liouville m = 1 := by
        have hstep : liouville (2 * p - m) * (liouville (p + m) * liouville m) =
            liouville (2 * p - m) := by
          calc
            liouville (2 * p - m) * (liouville (p + m) * liouville m)
              = (liouville (2 * p - m) * liouville (p + m)) * liouville m := by ring
            _ = liouville (p - 1) * liouville m := by rw [hmul]
            _ = (liouville m * liouville (p - m)) * liouville m := by rw [← hm_prod]
            _ = liouville (p - m) * (liouville m ^ 2) := by ring
            _ = liouville (p - m) := by rw [liouville_sq_eq_one (by omega), mul_one]
            _ = liouville (2 * p - m) := hrel.symm
        exact mul_left_cancel₀ (liouville_ne_zero (by omega)) (hstep.trans (mul_one _).symm)
      calc
        liouville (p + m) = liouville (p + m) * (liouville m * liouville m) := by
          rw [liouville_mul_self_eq_one (by omega), mul_one]
        _ = (liouville (p + m) * liouville m) * liouville m := by ring
        _ = liouville m := by rw [hsq, one_mul]
    · exact liouville_add_of_odd hp hp2 hm1 hmp hEq hodd
  rw [hpm_add] at hmul
  calc
    liouville (2 * p - m)
      = (liouville (2 * p - m) * liouville m) * liouville m := by
          rw [mul_assoc, liouville_mul_self_eq_one (by omega), mul_one]
    _ = liouville (p - 1) * liouville m := by rw [hmul]

private lemma zmod_mul_natCast_ne_of_ne {p d m n n₀ : ℕ} (hp : p.Prime)
    (hd1 : 1 ≤ d) (hdp : d < p) (hn : n < p) (hn₀ : n₀ < p) (hnn₀ : n ≠ n₀)
    (hcong : ((d * n₀ : ℕ) : ZMod p) = (m : ZMod p)) :
    ((d * n : ℕ) : ZMod p) ≠ (m : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hcast
  have hd_ne : (d : ZMod p) ≠ 0 := by
    intro h0
    exact absurd (Nat.le_of_dvd hd1 ((ZMod.natCast_eq_zero_iff d p).mp h0)) (by omega)
  have heq : (n : ZMod p) = (n₀ : ZMod p) := by
    have hmul : (d : ZMod p) * (n : ZMod p) = (d : ZMod p) * (n₀ : ZMod p) := by
      calc
        (d : ZMod p) * (n : ZMod p) = ((d * n : ℕ) : ZMod p) := by push_cast; rfl
        _ = (m : ZMod p) := hcast
        _ = ((d * n₀ : ℕ) : ZMod p) := hcong.symm
        _ = (d : ZMod p) * (n₀ : ZMod p) := by push_cast; rfl
    exact mul_left_cancel₀ hd_ne hmul
  exact hnn₀ ((ZMod.val_natCast_of_lt hn).symm.trans
    ((congrArg ZMod.val heq).trans (ZMod.val_natCast_of_lt hn₀)))

/-- Dilation by $2$: for a prime $p > 3$ with $|\mathcal{L}_\lambda(p)| = p - 1$,
$S_\lambda(2\xi) = -S_\lambda(\xi)$ for all $\xi \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem liouvilleExpSum_two_mul {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 < p)
    (hEq : |liouvilleConvSum p| = (p : ℤ) - 1) (ξ : ZMod p) :
    liouvilleExpSum p (2 * ξ) = -liouvilleExpSum p ξ := by
  have hp2 : 2 < p := by omega
  have h2_eq : liouville 2 = -1 := liouville_apply_prime Nat.prime_two
  have hinner := sum_liouvilleExpSum_mul_conj p 2
  have hrow : ∀ m ∈ Finset.Ico 1 p,
      (∑ n ∈ Finset.Ico 1 p,
        if ((2 * n : ℕ) : ZMod p) = (m : ZMod p) then
          (liouville m : ℂ) * (liouville n : ℂ)
        else 0) = -1 := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_eq : 2 * k = m := by omega
      have hcong : ((2 * k : ℕ) : ZMod p) = (m : ZMod p) := by rw [hk_eq]
      rw [Finset.sum_eq_single k]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcong h), ← hk_eq, liouville_apply_mul 2 k, h2_eq]
        have hksq : (liouville k : ℂ) * (liouville k : ℂ) = 1 := by
          exact_mod_cast liouville_mul_self_eq_one (by omega)
        push_cast
        calc
          (-1 : ℂ) * (liouville k : ℂ) * (liouville k : ℂ)
            = -((liouville k : ℂ) * (liouville k : ℂ)) := by ring
          _ = -1 := by rw [hksq]
      · intro n hn hnk
        rw [Finset.mem_Ico] at hn
        exact ite_eq_right_iff.mpr fun h ↦
          False.elim (zmod_mul_natCast_ne_of_ne hp (by decide) (by omega) hn.2 (by omega) hnk
            hcong h)
      · intro hnot
        exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hnot
    · set n₀ := (p + m) / 2
      have hn₀_eq : 2 * n₀ = p + m := by
        obtain ⟨u, hu⟩ := hp.odd_of_ne_two (by omega)
        omega
      have hcong : ((2 * n₀ : ℕ) : ZMod p) = (m : ZMod p) := by
        rw [hn₀_eq, Nat.cast_add, ZMod.natCast_self, zero_add]
      rw [Finset.sum_eq_single n₀]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcong h)]
        have hrel := liouville_add_of_odd hp hp2 hm.1 hm.2 hEq ⟨k, hk⟩
        have hmul_val : liouville m * liouville n₀ = -1 := by
          have hstep : liouville 2 * (liouville m * liouville n₀) = 1 := by
            calc
              liouville 2 * (liouville m * liouville n₀)
                = liouville m * (liouville 2 * liouville n₀) := by ring
              _ = liouville m * liouville (2 * n₀) := by rw [← liouville_apply_mul 2 n₀]
              _ = liouville m * liouville (p + m) := by rw [hn₀_eq]
              _ = liouville m * liouville m := by rw [hrel]
              _ = 1 := liouville_mul_self_eq_one (by omega)
          rw [h2_eq] at hstep
          linarith
        exact_mod_cast hmul_val
      · intro n hn hnn₀
        rw [Finset.mem_Ico] at hn
        exact ite_eq_right_iff.mpr fun h ↦
          False.elim (zmod_mul_natCast_ne_of_ne hp (by decide) (by omega) hn.2 (by omega) hnn₀
            hcong h)
      · intro hnot
        exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hnot
  have hdouble :
      (∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
        if ((2 * n : ℕ) : ZMod p) = (m : ZMod p) then
          (liouville m : ℂ) * (liouville n : ℂ)
        else 0) = -((p - 1 : ℕ) : ℂ) := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_neg_one]
  rw [hdouble] at hinner
  have hinner' : ∑ ζ : ZMod p, liouvilleExpSum p (((2 : ℕ) : ZMod p) * ζ) *
      starRingEnd ℂ (liouvilleExpSum p ζ) = (-1 : ℤ) * (p : ℂ) * ((p - 1 : ℕ) : ℂ) := by
    rw [hinner]; push_cast; ring
  have hres := liouvilleExpSum_dilate_of_inner_eq p hp (by decide) hp2 (-1) (by norm_num) hinner' ξ
  simpa using hres

/-- Dilation by $3$: for a prime $p > 3$ with $|\mathcal{L}_\lambda(p)| = p - 1$,
$S_\lambda(3\xi) = -S_\lambda(\xi)$ for all $\xi \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem liouvilleExpSum_three_mul {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 < p)
    (hEq : |liouvilleConvSum p| = (p : ℤ) - 1) (ξ : ZMod p) :
    liouvilleExpSum p (3 * ξ) = -liouvilleExpSum p ξ := by
  have hp2 : 2 < p := by omega
  have h3_eq : liouville 3 = -1 := liouville_apply_prime Nat.prime_three
  have hinner := sum_liouvilleExpSum_mul_conj p 3
  have hrow : ∀ m ∈ Finset.Ico 1 p,
      (∑ n ∈ Finset.Ico 1 p,
        if ((3 * n : ℕ) : ZMod p) = (m : ZMod p) then
          (liouville m : ℂ) * (liouville n : ℂ)
        else 0) = -1 := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hmod_cases : m % 3 = 0 ∨ m % 3 = p % 3 ∨ m % 3 = (2 * p) % 3 := by
      have hp_mod : p % 3 = 1 ∨ p % 3 = 2 := by
        have h3 : ¬ 3 ∣ p := fun h ↦ by
          rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega
        omega
      omega
    rcases hmod_cases with hm0 | hmp1 | hmp2
    · set n₀ := m / 3
      have hn₀_eq : 3 * n₀ = m := by omega
      have hcong : ((3 * n₀ : ℕ) : ZMod p) = (m : ZMod p) := by rw [hn₀_eq]
      rw [Finset.sum_eq_single n₀]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcong h), ← hn₀_eq, liouville_apply_mul 3 n₀, h3_eq]
        have hsq : (liouville n₀ : ℂ) * (liouville n₀ : ℂ) = 1 := by
          exact_mod_cast liouville_mul_self_eq_one (by omega)
        push_cast
        calc
          (-1 : ℂ) * (liouville n₀ : ℂ) * (liouville n₀ : ℂ)
            = -((liouville n₀ : ℂ) * (liouville n₀ : ℂ)) := by ring
          _ = -1 := by rw [hsq]
      · intro n hn hnn₀
        rw [Finset.mem_Ico] at hn
        exact ite_eq_right_iff.mpr fun h ↦
          False.elim (zmod_mul_natCast_ne_of_ne hp (by decide) hp3 hn.2 (by omega) hnn₀ hcong h)
      · intro hnot
        exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hnot
    · set n₀ := (2 * p + m) / 3
      have hn₀_eq : 3 * n₀ = 2 * p + m := by omega
      have hcong : ((3 * n₀ : ℕ) : ZMod p) = (m : ZMod p) := by
        rw [hn₀_eq]; push_cast; simp
      rw [Finset.sum_eq_single n₀]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcong h)]
        have hrel := liouville_two_mul_add_of_modEq_three hp2 hm.1 hm.2 hEq hmp1
        have hmul_val : liouville m * liouville n₀ = -1 := by
          have hstep : liouville 3 * (liouville m * liouville n₀) = 1 := by
            calc
              liouville 3 * (liouville m * liouville n₀)
                = liouville m * (liouville 3 * liouville n₀) := by ring
              _ = liouville m * liouville (3 * n₀) := by rw [← liouville_apply_mul 3 n₀]
              _ = liouville m * liouville (2 * p + m) := by rw [hn₀_eq]
              _ = liouville m * liouville m := by rw [hrel]
              _ = 1 := liouville_mul_self_eq_one (by omega)
          rw [h3_eq] at hstep
          linarith
        exact_mod_cast hmul_val
      · intro n hn hnn₀
        rw [Finset.mem_Ico] at hn
        exact ite_eq_right_iff.mpr fun h ↦
          False.elim (zmod_mul_natCast_ne_of_ne hp (by decide) hp3 hn.2 (by omega) hnn₀ hcong h)
      · intro hnot
        exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hnot
    · set n₀ := (p + m) / 3
      have hn₀_eq : 3 * n₀ = p + m := by omega
      have hcong : ((3 * n₀ : ℕ) : ZMod p) = (m : ZMod p) := by
        rw [hn₀_eq]; push_cast; simp
      rw [Finset.sum_eq_single n₀]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcong h)]
        have hrel := liouville_two_mul_sub_of_modEq_three hp hp2 hm.1 hm.2 hEq hmp2
        have h3m_prod : liouville (2 * p - m) * liouville (p + m) = liouville (p - 1) := by
          have h1' := liouville_mul_sub_eq_of_abs_liouvilleConvSum_eq hEq
            (by omega : 1 ≤ (2 * p - m) / 3) (by omega : (2 * p - m) / 3 < p)
          have hdvd1' : 3 ∣ 2 * p - m := by omega
          rw [show p - (2 * p - m) / 3 = n₀ by omega] at h1'
          have h3sq : liouville 3 ^ 2 = 1 := liouville_sq_eq_one (by decide)
          calc
            liouville (2 * p - m) * liouville (p + m)
              = liouville (3 * ((2 * p - m) / 3)) * liouville (3 * n₀) := by
                  rw [Nat.mul_div_cancel' hdvd1', hn₀_eq]
            _ = liouville 3 ^ 2 * (liouville ((2 * p - m) / 3) * liouville n₀) := by
                  rw [liouville_apply_mul 3 _, liouville_apply_mul 3 n₀]; ring
            _ = liouville (p - 1) := by rw [h3sq, one_mul, h1']
        have hmul_val : liouville m * liouville n₀ = -1 := by
          have hstep : liouville 3 * (liouville m * liouville n₀) = 1 := by
            calc
              liouville 3 * (liouville m * liouville n₀)
                = liouville m * (liouville 3 * liouville n₀) := by ring
              _ = liouville m * liouville (3 * n₀) := by rw [← liouville_apply_mul 3 n₀]
              _ = liouville m * liouville (p + m) := by rw [hn₀_eq]
              _ = (liouville m * liouville (p + m)) *
                    (liouville (2 * p - m) * liouville (2 * p - m)) := by
                  rw [liouville_mul_self_eq_one (by omega), mul_one]
              _ = liouville m * ((liouville (2 * p - m) * liouville (p + m)) *
                    liouville (2 * p - m)) := by ring
              _ = liouville m * (liouville (p - 1) * liouville (2 * p - m)) := by rw [h3m_prod]
              _ = liouville m * (liouville (p - 1) * (liouville (p - 1) * liouville m)) := by
                  rw [hrel]
              _ = (liouville (p - 1) ^ 2) * (liouville m ^ 2) := by ring
              _ = 1 := by
                  rw [liouville_sq_eq_one (by omega), liouville_sq_eq_one (by omega), mul_one]
          rw [h3_eq] at hstep
          linarith
        exact_mod_cast hmul_val
      · intro n hn hnn₀
        rw [Finset.mem_Ico] at hn
        exact ite_eq_right_iff.mpr fun h ↦
          False.elim (zmod_mul_natCast_ne_of_ne hp (by decide) hp3 hn.2 (by omega) hnn₀ hcong h)
      · intro hnot
        exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hnot
  have hdouble :
      (∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
        if ((3 * n : ℕ) : ZMod p) = (m : ZMod p) then
          (liouville m : ℂ) * (liouville n : ℂ)
        else 0) = -((p - 1 : ℕ) : ℂ) := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_neg_one]
  rw [hdouble] at hinner
  have hinner' : ∑ ζ : ZMod p, liouvilleExpSum p (((3 : ℕ) : ZMod p) * ζ) *
      starRingEnd ℂ (liouvilleExpSum p ζ) = (-1 : ℤ) * (p : ℂ) * ((p - 1 : ℕ) : ℂ) := by
    rw [hinner]; push_cast; ring
  have hres := liouvilleExpSum_dilate_of_inner_eq p hp (by decide) hp3 (-1) (by norm_num) hinner' ξ
  simpa using hres

/-- Simultaneous dilation by $3$ and $2$: for a prime $p > 3$ with
$|\mathcal{L}_\lambda(p)| = p - 1$, $S_\lambda(3\xi) = S_\lambda(2\xi) = -S_\lambda(\xi)$. -/
theorem liouvilleExpSum_three_mul_and_two_mul {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 < p)
    (hEq : |liouvilleConvSum p| = (p : ℤ) - 1) (ξ : ZMod p) :
    liouvilleExpSum p (3 * ξ) = -liouvilleExpSum p ξ ∧
      liouvilleExpSum p (2 * ξ) = -liouvilleExpSum p ξ :=
  ⟨liouvilleExpSum_three_mul hp hp3 hEq ξ, liouvilleExpSum_two_mul hp hp3 hEq ξ⟩

/-- Power dilation by $3^j$: for a prime $p > 3$ with $|\mathcal{L}_\lambda(p)| = p - 1$,
$S_\lambda(3^j) = (-1)^j S_\lambda(1)$. -/
theorem liouvilleExpSum_three_pow {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 < p)
    (hEq : |liouvilleConvSum p| = (p : ℤ) - 1) (j : ℕ) :
    liouvilleExpSum p ((3 : ZMod p) ^ j) = (-1 : ℂ) ^ j * liouvilleExpSum p 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', liouvilleExpSum_three_mul hp hp3 hEq ((3 : ZMod p) ^ j), ih, pow_succ']
    ring

/-- Power dilation by $2^k$: for a prime $p > 3$ with $|\mathcal{L}_\lambda(p)| = p - 1$,
$S_\lambda(2^k) = (-1)^k S_\lambda(1)$. -/
theorem liouvilleExpSum_two_pow {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 < p)
    (hEq : |liouvilleConvSum p| = (p : ℤ) - 1) (k : ℕ) :
    liouvilleExpSum p ((2 : ZMod p) ^ k) = (-1 : ℂ) ^ k * liouvilleExpSum p 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', liouvilleExpSum_two_mul hp hp3 hEq ((2 : ZMod p) ^ k), ih, pow_succ']
    ring

/-- Finite Fourier inversion formula on `ZMod p` for `liouvilleExpSum`. -/
theorem sum_liouvilleExpSum_mul_stdAddChar_neg (p : ℕ) [NeZero p] (a : ZMod p) :
    ∑ ξ : ZMod p, liouvilleExpSum p ξ * ZMod.stdAddChar (-a * ξ) =
      (p : ℂ) * ∑ n ∈ Finset.Ico 1 p, if (n : ZMod p) = a then (liouville n : ℂ) else 0 := by
  simp_rw [liouvilleExpSum_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm :
      (∑ n ∈ Finset.Ico 1 p, ∑ ξ : ZMod p,
        (liouville n : ℂ) * ZMod.stdAddChar ((n : ZMod p) * ξ) * ZMod.stdAddChar (-a * ξ)) =
      ∑ n ∈ Finset.Ico 1 p, (liouville n : ℂ) *
        ∑ ξ : ZMod p, ZMod.stdAddChar (((n : ZMod p) - a) * ξ) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [hterm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sum_stdAddChar_mul]
  by_cases h : (n : ZMod p) = a
  · simp [h, mul_comm]
  · have hsub : (n : ZMod p) - a ≠ 0 := sub_ne_zero.mpr h
    simp [h, hsub]

/-- Mod-$p$ periodicity from dilation: if $p$ is prime, $1 \le r < p$, and
$S_\lambda(r\xi) = \lambda(r) S_\lambda(\xi)$ for all $\xi \pmod p$, then
$\lambda((rm) \bmod p) = \lambda(r)\lambda(m)$ for all $1 \le m < p$. -/
theorem liouville_mod_eq_mul_of_dilation {p r m : ℕ} [NeZero p] (hp : p.Prime)
    (hr1 : 1 ≤ r) (hrp : r < p)
    (hdil : ∀ ξ : ZMod p, liouvilleExpSum p ((r : ZMod p) * ξ) =
      (liouville r : ℂ) * liouvilleExpSum p ξ)
    (hm1 : 1 ≤ m) (hmp : m < p) :
    liouville ((r * m) % p) = liouville r * liouville m := by
  have : Fact p.Prime := ⟨hp⟩
  have hr_ne : (r : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
    exact absurd (Nat.le_of_dvd hr1 hdvd) (by omega)
  have hlhs :
      ∑ ξ : ZMod p, liouvilleExpSum p ((r : ZMod p) * ξ) *
        ZMod.stdAddChar (-(m : ZMod p) * ((r : ZMod p) * ξ)) =
      (p : ℂ) * (liouville m : ℂ) := by
    have hbij :
        ∑ ξ : ZMod p, liouvilleExpSum p ((r : ZMod p) * ξ) *
          ZMod.stdAddChar (-(m : ZMod p) * ((r : ZMod p) * ξ)) =
        ∑ ζ : ZMod p, liouvilleExpSum p ζ * ZMod.stdAddChar (-(m : ZMod p) * ζ) :=
      Fintype.sum_bijective (fun ξ : ZMod p ↦ (r : ZMod p) * ξ)
        (mulLeft_bijective₀ (r : ZMod p) hr_ne) _ _ fun _ ↦ rfl
    rw [hbij, sum_liouvilleExpSum_mul_stdAddChar_neg p (m : ZMod p)]
    congr 1
    rw [Finset.sum_eq_single m]
    · simp
    · intro n hn hnm
      rw [Finset.mem_Ico] at hn
      have hne : (n : ZMod p) ≠ (m : ZMod p) := fun hcast ↦ hnm
        ((ZMod.val_natCast_of_lt hn.2).symm.trans
          ((congrArg ZMod.val hcast).trans (ZMod.val_natCast_of_lt hmp)))
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hm1, hmp⟩) hnot
  have hrhs :
      ∑ ξ : ZMod p, liouvilleExpSum p ((r : ZMod p) * ξ) *
        ZMod.stdAddChar (-(m : ZMod p) * ((r : ZMod p) * ξ)) =
      (liouville r : ℂ) * ((p : ℂ) * (liouville ((r * m) % p) : ℂ)) := by
    have hrew :
        (∑ ξ : ZMod p, liouvilleExpSum p ((r : ZMod p) * ξ) *
          ZMod.stdAddChar (-(m : ZMod p) * ((r : ZMod p) * ξ))) =
        (liouville r : ℂ) * ∑ ξ : ZMod p,
          liouvilleExpSum p ξ * ZMod.stdAddChar (-((r * m : ℕ) : ZMod p) * ξ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [hdil ξ]
      have harg : -(m : ZMod p) * ((r : ZMod p) * ξ) = -((r * m : ℕ) : ZMod p) * ξ := by
        push_cast; ring
      rw [harg]
      ring
    rw [hrew, sum_liouvilleExpSum_mul_stdAddChar_neg p ((r * m : ℕ) : ZMod p)]
    congr 2
    have hndvd : ¬ p ∣ r * m := by
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with hpr | hpm
      · exact absurd (Nat.le_of_dvd hr1 hpr) (by omega)
      · exact absurd (Nat.le_of_dvd hm1 hpm) (by omega)
    have hmod_pos : 0 < (r * m) % p := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hmod_lt : (r * m) % p < p := Nat.mod_lt _ hp.pos
    rw [Finset.sum_eq_single ((r * m) % p)]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (ZMod.natCast_mod (r * m) p) h
    · intro n hn hne
      rw [Finset.mem_Ico] at hn
      have hne_z : (n : ZMod p) ≠ ((r * m : ℕ) : ZMod p) := by
        intro hcast
        rw [← ZMod.natCast_mod (r * m) p] at hcast
        exact hne ((ZMod.val_natCast_of_lt hn.2).symm.trans
          ((congrArg ZMod.val hcast).trans (ZMod.val_natCast_of_lt hmod_lt)))
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne_z
    · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hmod_pos, hmod_lt⟩) hnot
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have heqC : (liouville ((r * m) % p) : ℂ) = (liouville r : ℂ) * (liouville m : ℂ) := by
    have h1 : (p : ℂ) * (liouville m : ℂ) =
        (p : ℂ) * ((liouville r : ℂ) * (liouville ((r * m) % p) : ℂ)) := by
      calc
        (p : ℂ) * (liouville m : ℂ)
          = (liouville r : ℂ) * ((p : ℂ) * (liouville ((r * m) % p) : ℂ)) := hlhs.symm.trans hrhs
        _ = (p : ℂ) * ((liouville r : ℂ) * (liouville ((r * m) % p) : ℂ)) := by ring
    have h2 := mul_left_cancel₀ hp_ne h1
    have hlr_sq : (liouville r : ℂ) * (liouville r : ℂ) = 1 := by
      exact_mod_cast liouville_mul_self_eq_one (by omega)
    calc
      (liouville ((r * m) % p) : ℂ)
        = (liouville r : ℂ) * ((liouville r : ℂ) * (liouville ((r * m) % p) : ℂ)) := by
            rw [← mul_assoc, hlr_sq, one_mul]
      _ = (liouville r : ℂ) * (liouville m : ℂ) := by rw [← h2]
  exact_mod_cast heqC

end Papers.arxiv_2404_12117
