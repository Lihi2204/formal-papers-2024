module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikhamoni Nath, Arpan Chandra Mazumder,
   Dhiren Kumar Basnet, "Primitive normal pairs with prescribed traces over finite fields",
   arXiv:2405.19068 (v4), https://arxiv.org/abs/2405.19068. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19068.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import PaperLib.NumberTheory.ExponentialSum.MulCharPoly
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Multiplicative and Mixed Rational Character Sums over Finite Fields

This module formalizes the Section 2 rational-function character-sum lemmas of *Primitive normal
pairs with prescribed traces over finite fields* (`arXiv:2405.19068v4`), under standard Lean axioms:

1. **Cochrane–Pinner rational multiplicative character sum bound**:
   `cochranePinner_ratFunc_bound` proves that for a rational function
   $f = \prod_{j=1}^k f_j^{r_j} \in E(X)$ built from irreducible polynomials $f_j \in E[X]$ with
   integer exponents $r_j$, and a nontrivial multiplicative character $\chi$ of order $d$
   such that $f \ne c g^d$ for all $c \in E^\times$ and $g \in E(X)$,
   $$
     \left\| \sum_{\substack{\alpha \in E \\ f(\alpha) \ne 0, \infty}} \chi(f(\alpha)) \right\|
       \le \left(\sum_{j=1}^k \deg(f_j) - 1\right) \sqrt{|E|}.
   $$
2. **Counterexample to the misquoted Castro–Moreno mixed character sum bound**:
   `not_lemma2_castroMoreno` and `not_lemma2_castroMoreno_projective` refute both the literal
   affine-$l_0$ and projective-$l_0$ readings of the mixed rational character sum bound at
   $E = \mathbb{Z}/7\mathbb{Z}$, $f(X) = 1 / (X (X - 1))$, $g(X) = 3 X / (X - 1)$, paired with
   `lemma2_hypotheses_nonvacuous`.

## Main declarations

- `Papers.arxiv_2405_19068.cochranePinner_ratFunc_bound`: rational-function Weil bound for pure
  multiplicative character sums.
- `Papers.arxiv_2405_19068.not_lemma2_castroMoreno`,
  `Papers.arxiv_2405_19068.not_lemma2_castroMoreno_projective`,
  `Papers.arxiv_2405_19068.lemma2_hypotheses_nonvacuous`: refutations and hypothesis non-vacuity
  for the misquoted mixed character sum lemma.

## Source correspondence

* `main.tex` (`arXiv:2405.19068v4`):
  * Lemma `\label{lemma1}` (`main.tex:177-181`): `cochranePinner_ratFunc_bound`.
  * Lemma `\label{lemma2}` (`main.tex:183-188`): `not_lemma2_castroMoreno`,
    `not_lemma2_castroMoreno_projective`, `lemma2_hypotheses_nonvacuous`.

## Formalization Notes

* Lemma `\label{lemma2}` (`main.tex:183-188`) misquotes Theorem 2 of Castro and Moreno (2000) by
  defining $l_2$ as the number of finite poles of $f$ that are zeroes or poles of $g$ (rather than
  poles of $g$); subtracting $1$ at finite poles of $f$ that are zeroes of $g$ makes the upper
  bound false even over $\mathbb{F}_7$, as shown by `not_lemma2_castroMoreno` and
  `not_lemma2_castroMoreno_projective` (see `Papers/arxiv_2405_19068/README.md`).
-/

public section

open Polynomial

namespace Papers.arxiv_2405_19068

/-! ### 1. Rational-Function Multiplicative Character Sum Bound -/

section CochranePinnerBound

private lemma norm_mulChar_le_one {E : Type*} [Field E] [Finite E] (χ : MulChar E ℂ) (x : E) :
    ‖χ x‖ ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, MulChar.map_zero, norm_zero]; exact zero_le_one
  · have hd_pos : 0 < orderOf χ := MulChar.orderOf_pos χ
    have hpow : (χ x) ^ orderOf χ = 1 := by
      rw [← MulChar.pow_apply' χ hd_pos.ne', pow_orderOf_eq_one,
        MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
    have hn : ‖χ x‖ ^ orderOf χ = 1 := by rw [← norm_pow, hpow, norm_one]
    by_contra hgt
    push Not at hgt
    exact (one_lt_pow₀ hgt hd_pos.ne').ne' hn

private lemma exists_monic_irred_factorization {E : Type*} [Field E] {f : E[X]} (hf_ne : f ≠ 0) :
    ∃ (S : Finset E[X]) (m : E[X] → ℕ),
      (∀ π ∈ S, π.Monic ∧ Irreducible π ∧ 1 ≤ m π) ∧
      f = C f.leadingCoeff * (∏ π ∈ S, π ^ m π) := by
  classical
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  set nf := UniqueFactorizationMonoid.normalizedFactors f
  set S : Finset E[X] := nf.toFinset
  let m : E[X] → ℕ := fun π ↦ nf.count π
  have hS_mem : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ 1 ≤ m π := fun π hπ ↦ by
    have hnf := Multiset.mem_toFinset.mp hπ
    obtain ⟨hirr, hmon, _⟩ := (Polynomial.mem_normalizedFactors_iff hf_ne).mp hnf
    exact ⟨hmon, hirr, Multiset.count_pos.mpr hnf⟩
  have hprod_S : ∏ π ∈ S, π ^ m π = nf.prod := by
    conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq nf]
    rw [Multiset.prod_sum]
    exact Finset.prod_congr rfl fun π _ ↦ by rw [Multiset.prod_nsmul, Multiset.prod_singleton]
  have hprod_mon : (∏ π ∈ S, π ^ m π).Monic :=
    monic_prod_of_monic S _ fun π hπ ↦ (hS_mem π hπ).1.pow _
  have hf₀_mon : (C f.leadingCoeff⁻¹ * f).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
  have hu : IsUnit (C f.leadingCoeff⁻¹ : E[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
  have heq := eq_of_monic_of_associated hprod_mon hf₀_mon
    ((Associated.of_eq hprod_S).trans
      ((UniqueFactorizationMonoid.prod_normalizedFactors hf_ne).trans
        (associated_unit_mul_left f _ hu).symm))
  refine ⟨S, m, hS_mem, ?_⟩
  rw [heq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]

private lemma sum_image_le_sum {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β)
    (w : β → ℕ) :
    ∑ b ∈ s.image g, w b ≤ ∑ a ∈ s, w (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert hmem]
      exact Nat.add_le_add_left ih (w (g a))

/-- Rational-function multiplicative character sum bound: if $f = \prod_{j=1}^k P_j^{r_j} \in E(X)$
with $P_j \in E[X]$ irreducible and $r_j \in \mathbb{Z}$, $\chi$ is a nontrivial multiplicative
character of $E$ of order $d$, and $f \ne c g^d$ for all $c \in E^\times$ and $g \in E(X)$, then
$\|\sum_{\alpha \in E,\, f(\alpha) \ne 0, \infty} \chi(f(\alpha))\| \le
(\sum_j \deg P_j - 1)\sqrt{|E|}$. -/
theorem cochranePinner_ratFunc_bound {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {k : ℕ} (P : Fin k → E[X]) (r : Fin k → ℤ)
    (hP_irr : ∀ j, Irreducible (P j))
    {f : RatFunc E} (hf_prod : f = ∏ j : Fin k, (algebraMap E[X] (RatFunc E) (P j)) ^ (r j))
    {χ : MulChar E ℂ} (hχ : χ ≠ 1) {d : ℕ} (hd : orderOf χ = d)
    (hnot_pow : ∀ (c : E) (g : RatFunc E), c ≠ 0 → f ≠ RatFunc.C c * g ^ d) :
    ‖∑ α ∈ Finset.univ.filter (fun α : E ↦ f.num.eval α ≠ 0 ∧ f.denom.eval α ≠ 0),
        χ (f.eval (RingHom.id E) α)‖ ≤
      ((∑ j : Fin k, (P j).natDegree : ℝ) - 1) * Real.sqrt (Fintype.card E) := by
  classical
  have hd_pos : 0 < d := hd ▸ MulChar.orderOf_pos χ
  have hd_ge2 : 2 ≤ d := by
    have hd_ne1 : d ≠ 1 := fun h1 ↦ hχ (orderOf_eq_one_iff.mp (hd.trans h1))
    omega
  have hf_ne : f ≠ 0 := by
    rw [hf_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero (r j) ?_
    exact RatFunc.algebraMap_ne_zero (hP_irr j).ne_zero
  have hnum_ne : f.num ≠ 0 := RatFunc.num_ne_zero hf_ne
  have hden_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hden_mon : f.denom.Monic := RatFunc.monic_denom f
  obtain ⟨Sn, mn, hSn, hnum_fac⟩ := exists_monic_irred_factorization hnum_ne
  obtain ⟨Sd, md, hSd, hden_fac⟩ := exists_monic_irred_factorization hden_ne
  have hden_fac' : f.denom = ∏ π ∈ Sd, π ^ md π := by
    simpa [hden_mon.leadingCoeff] using hden_fac
  have hdisj : Disjoint Sn Sd := Finset.disjoint_left.mpr fun {π} hπn hπd ↦ by
    have h1 : π ∣ f.num := by
      rw [hnum_fac]
      exact dvd_mul_of_dvd_right
        ((pow_one π ▸ pow_dvd_pow π (hSn π hπn).2.2).trans (Finset.dvd_prod_of_mem _ hπn)) _
    have h2 : π ∣ f.denom := by
      rw [hden_fac']
      exact (pow_one π ▸ pow_dvd_pow π (hSd π hπd).2.2).trans (Finset.dvd_prod_of_mem _ hπd)
    exact (hSn π hπn).2.1.not_isUnit ((RatFunc.isCoprime_num_denom f).isUnit_of_dvd' h1 h2)
  set S : Finset E[X] := Sn ∪ Sd
  let m : E[X] → ℕ := fun π ↦ if π ∈ Sn then mn π else (d - 1) * md π
  have hS_mem : ∀ π ∈ S, π.Monic ∧ Irreducible π ∧ 1 ≤ m π := fun π hπ ↦ by
    rcases Finset.mem_union.mp hπ with hπn | hπd
    · simp only [m, ite_eq_left hπn]
      exact hSn π hπn
    · have hnot : π ∉ Sn := Finset.disjoint_right.mp hdisj hπd
      simp only [m, ite_eq_right hnot]
      exact ⟨(hSd π hπd).1, (hSd π hπd).2.1, Nat.mul_pos (by omega) (hSd π hπd).2.2⟩
  set Q : E[X] := f.num * f.denom ^ (d - 1)
  have hQ_fac : Q = C f.num.leadingCoeff * ∏ π ∈ S, π ^ m π := by
    rw [Finset.prod_union hdisj]
    have hp1 : ∏ π ∈ Sn, π ^ m π = ∏ π ∈ Sn, π ^ mn π :=
      Finset.prod_congr rfl fun π hπ ↦ by simp [m, hπ]
    have hp2 : ∏ π ∈ Sd, π ^ m π = (∏ π ∈ Sd, π ^ md π) ^ (d - 1) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun π hπ ↦ ?_
      have hnot : π ∉ Sn := Finset.disjoint_right.mp hdisj hπ
      simp only [m, ite_eq_right hnot, mul_comm (d - 1) (md π), pow_mul]
    rw [hp1, hp2, ← hden_fac', ← mul_assoc, ← hnum_fac]
  have hex_ndvd : ∃ π ∈ S, ¬ d ∣ m π := by
    by_contra hall
    push Not at hall
    have hcop_d : Nat.Coprime d (d - 1) := by
      refine Nat.coprime_of_dvd' fun p _ hpd hpd1 ↦ ?_
      have hsub : d - (d - 1) = 1 := by omega
      exact hsub ▸ Nat.dvd_sub hpd hpd1
    have hdvd_n : ∀ π ∈ Sn, d ∣ mn π := fun π hπ ↦ by
      simpa [m, hπ] using hall π (Finset.mem_union_left _ hπ)
    have hdvd_d : ∀ π ∈ Sd, d ∣ md π := fun π hπ ↦ by
      have hnot : π ∉ Sn := Finset.disjoint_right.mp hdisj hπ
      have hdvd_mul : d ∣ (d - 1) * md π := by
        simpa [m, hnot] using hall π (Finset.mem_union_right _ hπ)
      exact hcop_d.dvd_of_dvd_mul_left hdvd_mul
    set gn : E[X] := ∏ π ∈ Sn, π ^ (mn π / d)
    set gd : E[X] := ∏ π ∈ Sd, π ^ (md π / d)
    have hgn_pow : gn ^ d = ∏ π ∈ Sn, π ^ mn π := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun π hπ ↦ by rw [← pow_mul, Nat.div_mul_cancel (hdvd_n π hπ)]
    have hgd_pow : gd ^ d = f.denom := by
      rw [hden_fac', ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun π hπ ↦ by rw [← pow_mul, Nat.div_mul_cancel (hdvd_d π hπ)]
    set g : RatFunc E := algebraMap E[X] (RatFunc E) gn / algebraMap E[X] (RatFunc E) gd
    set c₀ : E := f.num.leadingCoeff
    have hlc_ne : c₀ ≠ 0 := leadingCoeff_ne_zero.mpr hnum_ne
    have hnum_eq : f.num = C c₀ * gn ^ d := by rw [hgn_pow, ← hnum_fac]
    refine hnot_pow c₀ g hlc_ne ?_
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [hnum_eq, ← hgd_pow, map_mul, map_pow, map_pow, RatFunc.algebraMap_C, div_pow,
      mul_div_assoc']
  set S₁ := S.filter (fun π ↦ ¬ d ∣ m π)
  set S₀ := S.filter (fun π ↦ d ∣ m π)
  have hS₁_ne : S₁.Nonempty :=
    let ⟨π, hπS, hnd⟩ := hex_ndvd; ⟨π, Finset.mem_filter.mpr ⟨hπS, hnd⟩⟩
  have hS₁ : ∀ π ∈ S₁, π.Monic ∧ Irreducible π := fun π hπ ↦
    ⟨(hS_mem π (Finset.mem_filter.mp hπ).1).1, (hS_mem π (Finset.mem_filter.mp hπ).1).2.1⟩
  set g₀ := Nat.gcd d (S₁.gcd m)
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left _ hd_pos
  have hg₀_d : g₀ ∣ d := Nat.gcd_dvd_left _ _
  have hg₀_m : ∀ π ∈ S₁, g₀ ∣ m π := fun π hπ ↦
    (Nat.gcd_dvd_right d (S₁.gcd m)).trans (Finset.gcd_dvd hπ)
  set d' := d / g₀
  set η : MulChar E ℂ := χ ^ g₀
  have hη_ord : orderOf η = d' := by
    rw [orderOf_pow_of_dvd hg₀_pos.ne' (hd.symm ▸ hg₀_d), hd]
  have hd'_ge2 : 2 ≤ d' := by
    have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd_pos hg₀_d) hg₀_pos
    have hd'_ne1 : d' ≠ 1 := fun h1 ↦ by
      obtain ⟨π, hπ⟩ := hS₁_ne
      have hmul := Nat.mul_div_cancel' hg₀_d
      rw [show d / g₀ = 1 from h1, mul_one] at hmul
      exact (Finset.mem_filter.mp hπ).2 (hmul ▸ hg₀_m π hπ)
    omega
  let c : E[X] → ℕ := fun π ↦ m π / g₀
  have hc_mul : ∀ π ∈ S₁, g₀ * c π = m π := fun π hπ ↦ Nat.mul_div_cancel' (hg₀_m π hπ)
  have hc_pos : ∀ π ∈ S₁, 1 ≤ c π := fun π hπ ↦
    Nat.div_pos (Nat.le_of_dvd (hS_mem π (Finset.mem_filter.mp hπ).1).2.2 (hg₀_m π hπ)) hg₀_pos
  have hnot_all : ∀ p : ℕ, p.Prime → p ∣ orderOf η → ∃ π ∈ S₁, ¬ p ∣ c π := fun p hp hpd ↦ by
    by_contra hall
    push Not at hall
    have hgp_d : g₀ * p ∣ d := by
      rw [hη_ord] at hpd
      exact (Nat.mul_dvd_mul_left g₀ hpd).trans ⟨1, by rw [mul_one, Nat.mul_div_cancel' hg₀_d]⟩
    have hgp_g : g₀ * p ∣ g₀ := Nat.dvd_gcd hgp_d (Finset.dvd_gcd fun π hπ ↦ by
      rw [← hc_mul π hπ]; exact Nat.mul_dvd_mul_left g₀ (hall π hπ))
    exact hp.not_dvd_one ((Nat.mul_dvd_mul_iff_left hg₀_pos).mp (by rwa [mul_one]))
  set f₂ : E[X] := ∏ π ∈ S₁, π ^ c π
  set f₁ : E[X] := ∏ π ∈ S₁, π ^ m π
  set f₀ : E[X] := ∏ π ∈ S₀, π ^ m π
  set R₁ : E[X] := ∏ π ∈ S₁, π
  set R₀ : E[X] := ∏ π ∈ S₀, π
  have hR₀_mon : R₀.Monic :=
    monic_prod_of_monic S₀ _ fun π hπ ↦ (hS_mem π (Finset.mem_filter.mp hπ).1).1
  have hQ_split : Q = C f.num.leadingCoeff * f₁ * f₀ := by
    conv_lhs => rw [hQ_fac]
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun π ↦ ¬ d ∣ m π), ← mul_assoc]
    simp only [not_not]; rfl
  have hη_f₂ : ∀ x : E, η (f₂.eval x) = χ (f₁.eval x) := fun x ↦ by
    rw [MulChar.pow_apply' χ hg₀_pos.ne', ← map_pow, ← eval_pow, ← Finset.prod_pow]
    congr 2
    exact Finset.prod_congr rfl fun π hπ ↦ by rw [← pow_mul, mul_comm (c π) g₀, hc_mul π hπ]
  have hcore := ExponentialSum.norm_sum_mulChar_prod_pow_le
    (hη_ord ▸ hd'_ge2) hS₁_ne hS₁ hc_pos hnot_all
  have hsum_eq_Q :
      (∑ α ∈ Finset.univ.filter (fun α : E ↦ f.num.eval α ≠ 0 ∧ f.denom.eval α ≠ 0),
          χ (f.eval (RingHom.id E) α)) =
        ∑ α : E, χ (Q.eval α) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun α : E ↦ f.num.eval α ≠ 0 ∧ f.denom.eval α ≠ 0)]
    have hzero :
        (∑ α ∈ Finset.univ.filter (fun α : E ↦ ¬ (f.num.eval α ≠ 0 ∧ f.denom.eval α ≠ 0)),
          χ (Q.eval α)) = 0 := by
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hnot := (Finset.mem_filter.mp hα).2
      rw [not_and_or, not_not, not_not] at hnot
      have hQ0 : Q.eval α = 0 := by
        simp only [Q, eval_mul, eval_pow]
        rcases hnot with hn0 | hd0
        · rw [hn0, zero_mul]
        · rw [hd0, zero_pow (by omega), mul_zero]
      rw [hQ0, MulChar.map_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    obtain ⟨_, hden_α⟩ := (Finset.mem_filter.mp hα).2
    let u : Eˣ := Units.mk0 (f.denom.eval α) hden_α
    have hpow_d : χ ((u : E) ^ d) = 1 := by
      rw [map_pow, ← MulChar.pow_apply' χ hd_pos.ne', ← hd, pow_orderOf_eq_one,
        MulChar.one_apply u.isUnit]
    have hu_inv : χ ((u : E)⁻¹) = χ ((u : E) ^ (d - 1)) := by
      have hmul1 : χ (u : E) * χ ((u : E)⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ u.ne_zero, map_one]
      have hmul2 : χ (u : E) * χ ((u : E) ^ (d - 1)) = 1 := by
        rw [← map_mul, ← pow_succ', show d - 1 + 1 = d by omega, hpow_d]
      have hχu_ne : χ (u : E) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul1; exact zero_ne_one hmul1
      exact mul_left_cancel₀ hχu_ne (hmul1.trans hmul2.symm)
    have hf_ev : f.eval (RingHom.id E) α = f.num.eval α * (u : E)⁻¹ := by
      simp [RatFunc.eval, u, div_eq_mul_inv]
    rw [hf_ev, map_mul, hu_inv, ← map_mul]
    simp [Q, u]
  have hsum_decomp : (∑ x : E, χ (Q.eval x)) =
      χ f.num.leadingCoeff * (∑ x : E, η (f₂.eval x)) +
        ∑ x : E, χ f.num.leadingCoeff * η (f₂.eval x) * (χ (f₀.eval x) - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    conv_lhs => rw [hQ_split]
    rw [eval_mul, eval_mul, eval_C, map_mul, map_mul, ← hη_f₂ x]
    ring
  have herr_le :
      ‖∑ x : E, χ f.num.leadingCoeff * η (f₂.eval x) * (χ (f₀.eval x) - 1)‖ ≤
        (R₀.natDegree : ℝ) := by
    have hpt : ∀ x : E, ‖χ f.num.leadingCoeff * η (f₂.eval x) * (χ (f₀.eval x) - 1)‖ ≤
        if R₀.eval x = 0 then 1 else 0 := fun x ↦ by
      by_cases hx0 : R₀.eval x = 0
      · rw [ite_eq_left hx0]
        rw [eval_prod, Finset.prod_eq_zero_iff] at hx0
        obtain ⟨π, hπ, hπx⟩ := hx0
        have hf₀_x : f₀.eval x = 0 := by
          rw [eval_prod]
          refine Finset.prod_eq_zero hπ ?_
          rw [eval_pow, hπx,
            zero_pow (by have := (hS_mem π (Finset.mem_filter.mp hπ).1).2.2; omega)]
        rw [hf₀_x, MulChar.map_zero, zero_sub, norm_mul, norm_mul, norm_neg, norm_one, mul_one]
        simpa using mul_le_mul (norm_mulChar_le_one χ _) (norm_mulChar_le_one η _)
          (norm_nonneg _) zero_le_one
      · rw [ite_eq_right hx0]
        have hf₀_one : χ (f₀.eval x) = 1 := by
          rw [eval_prod, map_prod]
          refine Finset.prod_eq_one fun π hπ ↦ ?_
          have hπ_ne : π.eval x ≠ 0 := fun h0 ↦
            hx0 (by rw [eval_prod]; exact Finset.prod_eq_zero hπ h0)
          obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hπ).2
          have hpow1 : χ ^ d = 1 := hd ▸ pow_orderOf_eq_one χ
          rw [eval_pow, hq, pow_mul, map_pow, map_pow, ← MulChar.pow_apply' χ hd_pos.ne',
            hpow1, MulChar.one_apply (isUnit_iff_ne_zero.mpr hπ_ne), one_pow]
        rw [hf₀_one, sub_self, mul_zero, norm_zero]
    calc ‖∑ x : E, χ f.num.leadingCoeff * η (f₂.eval x) * (χ (f₀.eval x) - 1)‖
        ≤ ∑ x : E, if R₀.eval x = 0 then (1 : ℝ) else 0 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ hpt x)
      _ = ((Finset.univ.filter fun x : E ↦ R₀.eval x = 0).card : ℝ) := by simp
      _ ≤ (R₀.natDegree : ℝ) := by
          exact_mod_cast (Finset.card_le_card fun x hx ↦ by
            rw [Multiset.mem_toFinset, mem_roots hR₀_mon.ne_zero]
            exact (Finset.mem_filter.mp hx).2).trans
            ((Multiset.toFinset_card_le _).trans (card_roots' R₀))
  have hdeg_R₁_pos : 1 ≤ R₁.natDegree := by
    obtain ⟨π₀, hπ₀⟩ := hS₁_ne
    rw [natDegree_prod_of_monic S₁ _ fun π hπ ↦ (hS₁ π hπ).1]
    exact lt_of_lt_of_le
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (hS₁ π₀ hπ₀).2))
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hπ₀)
  have hS_sub_img : S ⊆ Finset.univ.image (fun j : Fin k ↦ normalize (P j)) := by
    set Jpos := (Finset.univ : Finset (Fin k)).filter (fun j ↦ 0 ≤ r j)
    set Jneg := (Finset.univ : Finset (Fin k)).filter (fun j ↦ ¬ 0 ≤ r j)
    set Apos : E[X] := ∏ j ∈ Jpos, (P j) ^ (r j).toNat
    set Aneg : E[X] := ∏ j ∈ Jneg, (P j) ^ (- r j).toNat
    have hAneg_ne : Aneg ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
      pow_ne_zero _ (hP_irr j).ne_zero
    have hf_rat : f = algebraMap E[X] (RatFunc E) Apos / algebraMap E[X] (RatFunc E) Aneg := by
      rw [hf_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin k ↦ 0 ≤ r j)]
      have hp : (∏ j ∈ Jpos, (algebraMap E[X] (RatFunc E) (P j)) ^ (r j)) =
          algebraMap E[X] (RatFunc E) Apos := by
        simp only [Apos, map_prod, map_pow]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hnn : 0 ≤ r j := (Finset.mem_filter.mp hj).2
        conv_lhs => rw [← Int.toNat_of_nonneg hnn]
        rw [zpow_natCast]
      have hn : (∏ j ∈ Jneg, (algebraMap E[X] (RatFunc E) (P j)) ^ (r j)) =
          (algebraMap E[X] (RatFunc E) Aneg)⁻¹ := by
        simp only [Aneg, map_prod, map_pow, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hlt : r j < 0 := not_le.mp (Finset.mem_filter.mp hj).2
        have heq : r j = -((-r j).toNat : ℤ) := by omega
        conv_lhs => rw [heq]
        rw [zpow_neg, zpow_natCast]
      rw [hp, hn, div_eq_mul_inv]
    have hcross : f.num * Aneg = f.denom * Apos := by
      have hrat : algebraMap E[X] (RatFunc E) f.num / algebraMap E[X] (RatFunc E) f.denom =
          algebraMap E[X] (RatFunc E) Apos / algebraMap E[X] (RatFunc E) Aneg := by
        rw [RatFunc.num_div_denom, hf_rat]
      rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hden_ne)
        (RatFunc.algebraMap_ne_zero hAneg_ne), ← map_mul, ← map_mul, mul_comm Apos f.denom] at hrat
      exact IsFractionRing.injective E[X] (RatFunc E) hrat
    have hnum_dvd : f.num ∣ Apos :=
      (RatFunc.isCoprime_num_denom f).dvd_of_dvd_mul_left ⟨Aneg, hcross.symm⟩
    have hden_dvd : f.denom ∣ Aneg :=
      (RatFunc.isCoprime_num_denom f).symm.dvd_of_dvd_mul_left ⟨Apos, hcross⟩
    intro π hπ
    have hπ_irr := (hS_mem π hπ).2.1
    have hπ_mon := (hS_mem π hπ).1
    have hπ_dvd : π ∣ Apos * Aneg := by
      rcases Finset.mem_union.mp hπ with hπn | hπd
      · have hd1 : π ∣ f.num := by
          rw [hnum_fac]
          exact dvd_mul_of_dvd_right
            ((pow_one π ▸ pow_dvd_pow π (hSn π hπn).2.2).trans (Finset.dvd_prod_of_mem _ hπn)) _
        exact (hd1.trans hnum_dvd).trans (dvd_mul_right _ _)
      · have hd2 : π ∣ f.denom := by
          rw [hden_fac']
          exact (pow_one π ▸ pow_dvd_pow π (hSd π hπd).2.2).trans (Finset.dvd_prod_of_mem _ hπd)
        exact (hd2.trans hden_dvd).trans (dvd_mul_left _ _)
    rcases hπ_irr.prime.dvd_mul.mp hπ_dvd with hpos | hneg
    · obtain ⟨j, _, hj⟩ := (hπ_irr.prime.dvd_finsetProd_iff _).mp hpos
      have hdvdP : π ∣ P j := hπ_irr.prime.dvd_of_dvd_pow hj
      have hassoc : Associated (P j) π := (hπ_irr.associated_of_dvd (hP_irr j) hdvdP).symm
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j,
        eq_of_monic_of_associated (monic_normalize (hP_irr j).ne_zero) hπ_mon
          ((normalize_associated (P j)).trans hassoc)⟩
    · obtain ⟨j, _, hj⟩ := (hπ_irr.prime.dvd_finsetProd_iff _).mp hneg
      have hdvdP : π ∣ P j := hπ_irr.prime.dvd_of_dvd_pow hj
      have hassoc : Associated (P j) π := (hπ_irr.associated_of_dvd (hP_irr j) hdvdP).symm
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j,
        eq_of_monic_of_associated (monic_normalize (hP_irr j).ne_zero) hπ_mon
          ((normalize_associated (P j)).trans hassoc)⟩
  have hdeg_le_P : R₁.natDegree + R₀.natDegree ≤ ∑ j : Fin k, (P j).natDegree := by
    have hR_sum : R₁.natDegree + R₀.natDegree = ∑ π ∈ S, π.natDegree := by
      rw [natDegree_prod_of_monic S₁ _ fun π hπ ↦ (hS₁ π hπ).1,
        natDegree_prod_of_monic S₀ _ fun π hπ ↦ (hS_mem π (Finset.mem_filter.mp hπ).1).1,
        ← Finset.sum_filter_add_sum_filter_not S (fun π ↦ ¬ d ∣ m π)]
      simp only [S₁, S₀, not_not]
    rw [hR_sum]
    calc ∑ π ∈ S, π.natDegree
        ≤ ∑ π ∈ Finset.univ.image (fun j : Fin k ↦ normalize (P j)), π.natDegree :=
          Finset.sum_le_sum_of_subset hS_sub_img
      _ ≤ ∑ j : Fin k, (normalize (P j)).natDegree :=
          sum_image_le_sum Finset.univ (fun j : Fin k ↦ normalize (P j)) Polynomial.natDegree
      _ = ∑ j : Fin k, (P j).natDegree :=
          Finset.sum_congr rfl fun j _ ↦ natDegree_eq_of_degree_eq
            (degree_eq_degree_of_associated (normalize_associated (P j)))
  have hsumP_pos : 1 ≤ ∑ j : Fin k, (P j).natDegree := by omega
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card E) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := E))
  rw [hsum_eq_Q, hsum_decomp,
    show ((∑ j : Fin k, (P j).natDegree : ℝ) - 1) =
      (((∑ j : Fin k, (P j).natDegree) - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hsumP_pos, Nat.cast_sum, Nat.cast_one]]
  calc ‖χ f.num.leadingCoeff * (∑ x : E, η (f₂.eval x)) +
          ∑ x : E, χ f.num.leadingCoeff * η (f₂.eval x) * (χ (f₀.eval x) - 1)‖
      ≤ ‖χ f.num.leadingCoeff‖ * ‖∑ x : E, η (f₂.eval x)‖ +
          ‖∑ x : E, χ f.num.leadingCoeff * η (f₂.eval x) * (χ (f₀.eval x) - 1)‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 1 * (((R₁.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card E)) + (R₀.natDegree : ℝ) :=
        add_le_add (mul_le_mul (norm_mulChar_le_one χ _) hcore (norm_nonneg _) zero_le_one) herr_le
    _ ≤ ((R₁.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card E) +
          (R₀.natDegree : ℝ) * Real.sqrt (Fintype.card E) := by
        rw [one_mul]; gcongr; simpa using mul_le_mul_of_nonneg_left hsqrt_ge1 (Nat.cast_nonneg _)
    _ = (((R₁.natDegree - 1) + R₀.natDegree : ℕ) : ℝ) * Real.sqrt (Fintype.card E) := by
        push_cast; ring
    _ ≤ (((∑ j : Fin k, (P j).natDegree) - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card E) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : (R₁.natDegree - 1) + R₀.natDegree ≤
            (∑ j : Fin k, (P j).natDegree) - 1))
          (Real.sqrt_nonneg _)

end CochranePinnerBound

/-! ### 2. Refutation of the Misquoted Castro–Moreno Mixed Character Sum Bound -/

section CastroMorenoRefutation

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma num_denom_three_X_div_X_sub_one :
    let g : RatFunc (ZMod 7) := (3 * RatFunc.X) / (RatFunc.X - 1)
    g.num = C 3 * X ∧ g.denom = X - 1 := by
  intro g
  set N : (ZMod 7)[X] := C 3 * X
  set D : (ZMod 7)[X] := X - 1
  have hD_mon : D.Monic := by simpa [D] using monic_X_sub_C (1 : ZMod 7)
  have hg_eq : g = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) N /
      algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) D := by
    simp [g, N, D, RatFunc.algebraMap_X, map_ofNat]
  have hmul : g.num * D = g.denom * N := by
    have hD0 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) D ≠ 0 :=
      RatFunc.algebraMap_ne_zero hD_mon.ne_zero
    have hden0 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) g.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
    have hrat : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) g.num /
        algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) g.denom =
        algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) N /
          algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) D := by
      rw [RatFunc.num_div_denom, hg_eq]
    rw [div_eq_div_iff hden0 hD0, ← map_mul, ← map_mul, mul_comm N g.denom] at hrat
    exact IsFractionRing.injective (ZMod 7)[X] (RatFunc (ZMod 7)) hrat
  have hcop_ND : IsCoprime N D := by
    refine ⟨C 5, -1, ?_⟩
    dsimp only [N, D]
    have h14 : (C 5 * C 3 - 1 : (ZMod 7)[X]) = 0 := by
      rw [← C_mul, ← C_1, ← C_sub, show (5 * 3 - 1 : ZMod 7) = 0 by decide, C_0]
    linear_combination X * h14
  have hD_dvd : D ∣ g.denom :=
    hcop_ND.symm.dvd_of_dvd_mul_left ⟨g.num, by linear_combination -hmul⟩
  have hden_dvd : g.denom ∣ D :=
    (RatFunc.isCoprime_num_denom g).symm.dvd_of_dvd_mul_right ⟨N, by linear_combination hmul⟩
  have hden_eq : g.denom = D :=
    eq_of_monic_of_associated (RatFunc.monic_denom g) hD_mon (associated_of_dvd_dvd hden_dvd hD_dvd)
  have hnum_eq : g.num = N := by
    rw [hden_eq, mul_comm D N] at hmul
    exact mul_right_cancel₀ hD_mon.ne_zero hmul
  exact ⟨hnum_eq, hden_eq⟩

private lemma num_denom_inv_X_mul_X_sub_one :
    let f : RatFunc (ZMod 7) := 1 / (RatFunc.X * (RatFunc.X - 1))
    f.num = 1 ∧ f.denom = X * (X - 1) := by
  intro f
  set D : (ZMod 7)[X] := X * (X - 1)
  have hD_mon : D.Monic := monic_X.mul (by simpa using monic_X_sub_C (1 : ZMod 7))
  have hf_eq : f = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) 1 /
      algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) D := by
    simp [f, D, RatFunc.algebraMap_X]
  have hmul : f.num * D = f.denom := by
    have hD0 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) D ≠ 0 :=
      RatFunc.algebraMap_ne_zero hD_mon.ne_zero
    have hden0 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) f.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
    have hrat : (algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) f.num /
        algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) f.denom) *
        algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) D =
        algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) 1 := by
      rw [RatFunc.num_div_denom, hf_eq, div_mul_cancel₀ _ hD0]
    rw [div_mul_eq_mul_div, div_eq_iff hden0, map_one, one_mul, ← map_mul] at hrat
    exact IsFractionRing.injective (ZMod 7)[X] (RatFunc (ZMod 7)) hrat
  have hD_dvd : D ∣ f.denom := ⟨f.num, by rw [← hmul, mul_comm]⟩
  have hden_dvd : f.denom ∣ D :=
    (RatFunc.isCoprime_num_denom f).symm.dvd_of_dvd_mul_left ⟨1, by rw [hmul, mul_one]⟩
  have hden_eq : f.denom = D :=
    eq_of_monic_of_associated (RatFunc.monic_denom f) hD_mon (associated_of_dvd_dvd hden_dvd hD_dvd)
  have hnum_eq : f.num = 1 := by
    rw [hden_eq] at hmul
    exact mul_right_cancel₀ hD_mon.ne_zero (by simpa using hmul)
  exact ⟨hnum_eq, hden_eq⟩

private lemma zmod7_counterexample_core [DecidableEq (AlgebraicClosure (ZMod 7))] :
    let χ : MulChar (ZMod 7) ℂ := (quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ)
    let ψ : AddChar (ZMod 7) ℂ := ZMod.stdAddChar
    let f : RatFunc (ZMod 7) := 1 / (RatFunc.X * (RatFunc.X - 1))
    let g : RatFunc (ZMod 7) := (3 * RatFunc.X) / (RatFunc.X - 1)
    let K := AlgebraicClosure (ZMod 7)
    let φ := algebraMap (ZMod 7) K
    let S : Finset (ZMod 7) :=
      Finset.univ.filter (fun α : ZMod 7 ↦ f.denom.eval α = 0 ∨ g.denom.eval α = 0)
    χ ≠ 1 ∧ ψ ≠ 1 ∧ orderOf χ = 2 ∧
      (∀ (β : ZMod 7) (h : RatFunc (ZMod 7)), f ≠ RatFunc.C β * h ^ 2) ∧
      (∀ (β : ZMod 7) (h : RatFunc (ZMod 7)), g ≠ h ^ 7 - h + RatFunc.C β) ∧
      max g.num.natDegree g.denom.natDegree = 1 ∧
      f.num.natDegree = 0 ∧ f.denom.natDegree = 2 ∧
      g.num.natDegree = 1 ∧ g.denom.natDegree = 1 ∧
      ((f.num * f.denom).map φ).roots.toFinset.card = 2 ∧
      (g.denom.map φ).roots.toFinset.card = 1 ∧
      ((f.denom.map φ).roots.toFinset ∩ ((g.num * g.denom).map φ).roots.toFinset).card = 2 ∧
      Real.sqrt 7 < ‖∑ α ∈ Finset.univ \ S,
        χ (f.eval (RingHom.id (ZMod 7)) α) * ψ (g.eval (RingHom.id (ZMod 7)) α)‖ := by
  intro χ ψ f g K φ S
  have hf_num : f.num = 1 := num_denom_inv_X_mul_X_sub_one.1
  have hf_den : f.denom = X * (X - 1) := num_denom_inv_X_mul_X_sub_one.2
  have hg_num : g.num = C 3 * X := num_denom_three_X_div_X_sub_one.1
  have hg_den : g.denom = X - 1 := num_denom_three_X_div_X_sub_one.2
  have hχ_ne : χ ≠ 1 := by
    intro h1
    have hev := DFunLike.congr_fun h1 (3 : ZMod 7)
    have hq3 : quadraticChar (ZMod 7) 3 = -1 := by decide
    rw [MulChar.ringHomComp_apply, hq3, MulChar.one_apply (Ne.isUnit (by decide))] at hev
    norm_num at hev
  have hψ_ne : ψ ≠ 1 := by
    intro h1
    have hev := DFunLike.congr_fun h1 (1 : ZMod 7)
    have h1_coe := ZMod.stdAddChar_coe (N := 7) 1
    simp only [Int.cast_one] at h1_coe
    rw [show ψ 1 = ZMod.stdAddChar (1 : ZMod 7) from rfl, h1_coe, one_apply] at hev
    have him := congrArg Complex.im hev
    rw [show (2 * ↑Real.pi * Complex.I * 1 / (7 : ℕ) : ℂ) =
      ↑(2 * Real.pi / 7) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hpos : 0 < Real.sin (2 * Real.pi / 7) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hχ_ord : orderOf χ = 2 := by
    have hdvd : orderOf χ ∣ 2 :=
      orderOf_dvd_of_pow_eq_one
        ((quadraticChar_isQuadratic (ZMod 7)).comp (Int.castRingHom ℂ)).sq_eq_one
    have hpos := Nat.pos_of_dvd_of_pos hdvd two_pos
    have hle := Nat.le_of_dvd two_pos hdvd
    have hne1 := orderOf_eq_one_iff.not.mpr hχ_ne
    omega
  have hirr_X1 : Irreducible (X - 1 : (ZMod 7)[X]) := by
    simpa using irreducible_X_sub_C (1 : ZMod 7)
  have hprime_X1 : Prime (X - 1 : (ZMod 7)[X]) := hirr_X1.prime
  have hf_not_sq : ∀ (β : ZMod 7) (h : RatFunc (ZMod 7)), f ≠ RatFunc.C β * h ^ 2 := by
    intro β h hfeq
    have hf0 : f ≠ 0 := by
      intro h0
      have h1 := hf_num
      rw [h0, RatFunc.num_zero] at h1
      exact zero_ne_one h1
    have hβ0 : β ≠ 0 := fun h0 ↦ hf0 (by simp [hfeq, h0])
    have hrat : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) 1 /
        algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (X * (X - 1)) =
        algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (C β * h.num ^ 2) /
          algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (h.denom ^ 2) := by
      calc algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) 1 /
            algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (X * (X - 1))
          = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) f.num /
              algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) f.denom := by rw [hf_num, hf_den]
        _ = f := RatFunc.num_div_denom f
        _ = RatFunc.C β * h ^ 2 := hfeq
        _ = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (C β * h.num ^ 2) /
              algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (h.denom ^ 2) := by
            conv_lhs => rw [← RatFunc.num_div_denom h]
            rw [div_pow, ← RatFunc.algebraMap_C, map_mul, map_pow, map_pow, mul_div_assoc']
    have hD0 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (X * (X - 1)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (mul_ne_zero X_ne_zero
        (by rw [← C_1]; exact X_sub_C_ne_zero (1 : ZMod 7)))
    have hB0 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (h.denom ^ 2) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (pow_ne_zero 2 (RatFunc.denom_ne_zero h))
    rw [div_eq_div_iff hD0 hB0, map_one, one_mul, ← map_mul] at hrat
    have hpol := IsFractionRing.injective (ZMod 7)[X] (RatFunc (ZMod 7)) hrat
    have hdvd_den : (X - 1 : (ZMod 7)[X]) ∣ h.denom :=
      hprime_X1.dvd_of_dvd_pow (n := 2) ⟨C β * h.num ^ 2 * X, by linear_combination hpol⟩
    obtain ⟨q, hq⟩ := hdvd_den
    have hdvd_num_mul : (X - 1 : (ZMod 7)[X]) ∣ C β * h.num ^ 2 * X := by
      refine ⟨q ^ 2, mul_right_cancel₀ hprime_X1.ne_zero ?_⟩
      have hpol' := hpol
      rw [hq] at hpol'
      linear_combination -hpol'
    have hndvd_X : ¬ (X - 1 : (ZMod 7)[X]) ∣ X := fun hd ↦ by
      have hev := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (x := (1 : ZMod 7)) hd (by simp)
      simp at hev
    have hndvd_C : ¬ (X - 1 : (ZMod 7)[X]) ∣ C β := fun hd ↦
      hirr_X1.not_isUnit (isUnit_of_dvd_unit hd (isUnit_C.mpr (Ne.isUnit hβ0)))
    have hdvd_num : (X - 1 : (ZMod 7)[X]) ∣ h.num := by
      rcases hprime_X1.dvd_or_dvd hdvd_num_mul with h1 | hX
      · rcases hprime_X1.dvd_or_dvd h1 with hC | hn2
        · exact absurd hC hndvd_C
        · exact hprime_X1.dvd_of_dvd_pow hn2
      · exact absurd hX hndvd_X
    exact hirr_X1.not_isUnit
      ((RatFunc.isCoprime_num_denom h).isUnit_of_dvd' hdvd_num ⟨q, hq⟩)
  have hg_not_as : ∀ (β : ZMod 7) (h : RatFunc (ZMod 7)), g ≠ h ^ 7 - h + RatFunc.C β := by
    intro β h hgeq
    have hB0 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) h.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero h)
    have hB70 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (h.denom ^ 7) ≠ 0 := by
      rw [map_pow]; exact pow_ne_zero 7 hB0
    have hD0 : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (X - 1) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (by rw [← C_1]; exact X_sub_C_ne_zero (1 : ZMod 7))
    have hrat : algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (C 3 * X) /
        algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (X - 1) =
        algebraMap (ZMod 7)[X] (RatFunc (ZMod 7))
          (h.num ^ 7 - h.num * h.denom ^ 6 + C β * h.denom ^ 7) /
          algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (h.denom ^ 7) := by
      calc algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (C 3 * X) /
            algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (X - 1)
          = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) g.num /
              algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) g.denom := by rw [hg_num, hg_den]
        _ = g := RatFunc.num_div_denom g
        _ = h ^ 7 - h + RatFunc.C β := hgeq
        _ = algebraMap (ZMod 7)[X] (RatFunc (ZMod 7))
              (h.num ^ 7 - h.num * h.denom ^ 6 + C β * h.denom ^ 7) /
              algebraMap (ZMod 7)[X] (RatFunc (ZMod 7)) (h.denom ^ 7) := by
            conv_lhs => rw [← RatFunc.num_div_denom h]
            rw [← RatFunc.algebraMap_C]
            simp only [map_add, map_sub, map_mul, map_pow]
            field_simp [hB0]
    rw [div_eq_div_iff hD0 hB70, ← map_mul, ← map_mul] at hrat
    have hpol := IsFractionRing.injective (ZMod 7)[X] (RatFunc (ZMod 7)) hrat
    have hdvd_3X_den : (X - 1 : (ZMod 7)[X]) ∣ C 3 * X * h.denom ^ 7 :=
      ⟨h.num ^ 7 - h.num * h.denom ^ 6 + C β * h.denom ^ 7, by linear_combination hpol⟩
    have hndvd_3X : ¬ (X - 1 : (ZMod 7)[X]) ∣ C 3 * X := fun hd ↦ by
      have hev := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (x := (1 : ZMod 7)) hd (by simp)
      simp only [eval_mul, eval_C, eval_X, mul_one] at hev
      exact absurd hev (by decide)
    have hdvd_den : (X - 1 : (ZMod 7)[X]) ∣ h.denom :=
      hprime_X1.dvd_of_dvd_pow ((hprime_X1.dvd_or_dvd hdvd_3X_den).resolve_left hndvd_3X)
    obtain ⟨q, hq⟩ := hdvd_den
    have hdvd_rhs : (X - 1 : (ZMod 7)[X]) ∣
        h.num ^ 7 - h.num * h.denom ^ 6 + C β * h.denom ^ 7 := by
      rw [hq]
      refine ⟨C 3 * X * (X - 1) ^ 5 * q ^ 7, mul_right_cancel₀ hprime_X1.ne_zero ?_⟩
      have hpol' := hpol
      rw [hq] at hpol'
      linear_combination -hpol'
    have hdvd_tail : (X - 1 : (ZMod 7)[X]) ∣ -h.num * h.denom ^ 6 + C β * h.denom ^ 7 := by
      rw [hq]; exact ⟨-h.num * (X - 1) ^ 5 * q ^ 6 + C β * (X - 1) ^ 6 * q ^ 7, by ring⟩
    have hdvd_n7 : (X - 1 : (ZMod 7)[X]) ∣ h.num ^ 7 := by
      have hsum : h.num ^ 7 =
          (h.num ^ 7 - h.num * h.denom ^ 6 + C β * h.denom ^ 7) -
            (-h.num * h.denom ^ 6 + C β * h.denom ^ 7) := by ring
      rw [hsum]
      exact dvd_sub hdvd_rhs hdvd_tail
    exact hirr_X1.not_isUnit
      ((RatFunc.isCoprime_num_denom h).isUnit_of_dvd'
        (hprime_X1.dvd_of_dvd_pow hdvd_n7) ⟨q, hq⟩)
  have hdf_num : f.num.natDegree = 0 := by rw [hf_num, natDegree_one]
  have hdf_den : f.denom.natDegree = 2 := by
    rw [hf_den, natDegree_mul X_ne_zero (by rw [← C_1]; exact X_sub_C_ne_zero (1 : ZMod 7)),
      natDegree_X, show (X - 1 : (ZMod 7)[X]) = X - C 1 by simp, natDegree_X_sub_C]
  have hdg_num : g.num.natDegree = 1 := by
    rw [hg_num, natDegree_C_mul (by decide : (3 : ZMod 7) ≠ 0), natDegree_X]
  have hdg_den : g.denom.natDegree = 1 := by
    rw [hg_den, show (X - 1 : (ZMod 7)[X]) = X - C 1 by simp, natDegree_X_sub_C]
  have h01_ne : (0 : K) ≠ 1 := zero_ne_one
  have hX1K_ne : (X - 1 : K[X]) ≠ 0 := by rw [← C_1]; exact X_sub_C_ne_zero (1 : K)
  have hroots_f : ((f.num * f.denom).map φ).roots.toFinset = {0, 1} := by
    have hmap : (f.num * f.denom).map φ = X * (X - 1) := by
      rw [hf_num, hf_den, one_mul, Polynomial.map_mul, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_one]
    have hne : (X * (X - 1) : K[X]) ≠ 0 := mul_ne_zero X_ne_zero hX1K_ne
    ext x
    rw [hmap, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_mul, eval_X, eval_sub,
      eval_X, eval_one, mul_eq_zero, sub_eq_zero, Finset.mem_insert, Finset.mem_singleton]
  have hroots_gden : (g.denom.map φ).roots.toFinset = {1} := by
    have hmap : g.denom.map φ = X - 1 := by
      rw [hg_den, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
    ext x
    rw [hmap, Multiset.mem_toFinset, mem_roots hX1K_ne, IsRoot.def, eval_sub, eval_X, eval_one,
      sub_eq_zero, Finset.mem_singleton]
  have hroots_fden : (f.denom.map φ).roots.toFinset = {0, 1} := by
    have hmap : f.denom.map φ = X * (X - 1) := by
      rw [hf_den, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
    have hne : (X * (X - 1) : K[X]) ≠ 0 := mul_ne_zero X_ne_zero hX1K_ne
    ext x
    rw [hmap, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_mul, eval_X, eval_sub,
      eval_X, eval_one, mul_eq_zero, sub_eq_zero, Finset.mem_insert, Finset.mem_singleton]
  have hroots_g : ((g.num * g.denom).map φ).roots.toFinset = {0, 1} := by
    have h3_ne : φ 3 ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors φ (RingHom.injective φ)
      (mem_nonZeroDivisors_of_ne_zero (by decide))
    have hmap : (g.num * g.denom).map φ = C (φ 3) * X * (X - 1) := by
      simp only [hg_num, hg_den, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, Polynomial.map_sub, Polynomial.map_one]
    have hne : (C (φ 3) * X * (X - 1) : K[X]) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (C_ne_zero.mpr h3_ne) X_ne_zero) hX1K_ne
    ext x
    rw [hmap, Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    simp only [eval_mul, eval_C, eval_X, eval_sub, eval_one, mul_eq_zero, sub_eq_zero,
      Finset.mem_insert, Finset.mem_singleton, h3_ne, false_or]
  have hl0 : ((f.num * f.denom).map φ).roots.toFinset.card = 2 := by
    rw [hroots_f, Finset.card_pair h01_ne]
  have hl1 : (g.denom.map φ).roots.toFinset.card = 1 := by
    rw [hroots_gden, Finset.card_singleton]
  have hl2 :
      ((f.denom.map φ).roots.toFinset ∩ ((g.num * g.denom).map φ).roots.toFinset).card = 2 := by
    rw [hroots_fden, hroots_g, Finset.inter_self, Finset.card_pair h01_ne]
  have hS_compl : Finset.univ \ S = ({2, 3, 4, 5, 6} : Finset (ZMod 7)) := by
    ext α
    rw [Finset.mem_sdiff]
    simp only [S, Finset.mem_univ, Finset.mem_filter, true_and, hf_den, hg_den, eval_mul,
      eval_sub, eval_X, eval_one, Finset.mem_insert, Finset.mem_singleton]
    have hlt : α.val < 7 := ZMod.val_lt α
    rw [← ZMod.natCast_zmod_val α]
    interval_cases α.val <;> decide
  have hterm : ∀ α : ZMod 7, α ∈ ({2, 3, 4, 5, 6} : Finset (ZMod 7)) →
      f.eval (RingHom.id (ZMod 7)) α = (α * (α - 1))⁻¹ ∧
      g.eval (RingHom.id (ZMod 7)) α = (3 * α) * (α - 1)⁻¹ := by
    intro α _
    rw [RatFunc.eval, RatFunc.eval, hf_num, hf_den, hg_num, hg_den]
    simp [div_eq_mul_inv]
  have hsum_val :
      (∑ α ∈ Finset.univ \ S,
        χ (f.eval (RingHom.id (ZMod 7)) α) * ψ (g.eval (RingHom.id (ZMod 7)) α)) =
      ψ ((-1 : ℤ) : ZMod 7) - ψ ((1 : ℤ) : ZMod 7) - ψ ((-3 : ℤ) : ZMod 7) -
        ψ ((2 : ℤ) : ZMod 7) + ψ ((-2 : ℤ) : ZMod 7) := by
    rw [hS_compl]
    have h2 : χ (f.eval (RingHom.id (ZMod 7)) 2) * ψ (g.eval (RingHom.id (ZMod 7)) 2) =
        ψ ((-1 : ℤ) : ZMod 7) := by
      rw [(hterm 2 (by decide)).1, (hterm 2 (by decide)).2,
        inv_eq_of_mul_eq_one_right (by decide : (2 * (2 - 1) : ZMod 7) * 4 = 1),
        inv_eq_of_mul_eq_one_right (by decide : (2 - 1 : ZMod 7) * 1 = 1)]
      have hq : quadraticChar (ZMod 7) 4 = 1 := by decide
      have hg2 : ((3 * 2) * 1 : ZMod 7) = ((-1 : ℤ) : ZMod 7) := by decide
      dsimp only [χ]; rw [MulChar.ringHomComp_apply, hq, hg2]; simp
    have h3 : χ (f.eval (RingHom.id (ZMod 7)) 3) * ψ (g.eval (RingHom.id (ZMod 7)) 3) =
        -ψ ((1 : ℤ) : ZMod 7) := by
      rw [(hterm 3 (by decide)).1, (hterm 3 (by decide)).2,
        inv_eq_of_mul_eq_one_right (by decide : (3 * (3 - 1) : ZMod 7) * 6 = 1),
        inv_eq_of_mul_eq_one_right (by decide : (3 - 1 : ZMod 7) * 4 = 1)]
      have hq : quadraticChar (ZMod 7) 6 = -1 := by decide
      have hg3 : ((3 * 3) * 4 : ZMod 7) = ((1 : ℤ) : ZMod 7) := by decide
      dsimp only [χ]; rw [MulChar.ringHomComp_apply, hq, hg3]; simp
    have h4 : χ (f.eval (RingHom.id (ZMod 7)) 4) * ψ (g.eval (RingHom.id (ZMod 7)) 4) =
        -ψ ((-3 : ℤ) : ZMod 7) := by
      rw [(hterm 4 (by decide)).1, (hterm 4 (by decide)).2,
        inv_eq_of_mul_eq_one_right (by decide : (4 * (4 - 1) : ZMod 7) * 3 = 1),
        inv_eq_of_mul_eq_one_right (by decide : (4 - 1 : ZMod 7) * 5 = 1)]
      have hq : quadraticChar (ZMod 7) 3 = -1 := by decide
      have hg4 : ((3 * 4) * 5 : ZMod 7) = ((-3 : ℤ) : ZMod 7) := by decide
      dsimp only [χ]; rw [MulChar.ringHomComp_apply, hq, hg4]; simp
    have h5 : χ (f.eval (RingHom.id (ZMod 7)) 5) * ψ (g.eval (RingHom.id (ZMod 7)) 5) =
        -ψ ((2 : ℤ) : ZMod 7) := by
      rw [(hterm 5 (by decide)).1, (hterm 5 (by decide)).2,
        inv_eq_of_mul_eq_one_right (by decide : (5 * (5 - 1) : ZMod 7) * 6 = 1),
        inv_eq_of_mul_eq_one_right (by decide : (5 - 1 : ZMod 7) * 2 = 1)]
      have hq : quadraticChar (ZMod 7) 6 = -1 := by decide
      have hg5 : ((3 * 5) * 2 : ZMod 7) = ((2 : ℤ) : ZMod 7) := by decide
      dsimp only [χ]; rw [MulChar.ringHomComp_apply, hq, hg5]; simp
    have h6 : χ (f.eval (RingHom.id (ZMod 7)) 6) * ψ (g.eval (RingHom.id (ZMod 7)) 6) =
        ψ ((-2 : ℤ) : ZMod 7) := by
      rw [(hterm 6 (by decide)).1, (hterm 6 (by decide)).2,
        inv_eq_of_mul_eq_one_right (by decide : (6 * (6 - 1) : ZMod 7) * 4 = 1),
        inv_eq_of_mul_eq_one_right (by decide : (6 - 1 : ZMod 7) * 3 = 1)]
      have hq : quadraticChar (ZMod 7) 4 = 1 := by decide
      have hg6 : ((3 * 6) * 3 : ZMod 7) = ((-2 : ℤ) : ZMod 7) := by decide
      dsimp only [χ]; rw [MulChar.ringHomComp_apply, hq, hg6]; simp
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      h2, h3, h4, h5, h6]
    ring
  have him_psi : ∀ k : ℤ, (ψ (k : ZMod 7)).im = Real.sin (2 * Real.pi * (k : ℝ) / 7) := by
    intro k
    have hc := ZMod.stdAddChar_coe (N := 7) k
    rw [show ψ (k : ZMod 7) = ZMod.stdAddChar (k : ZMod 7) from rfl, hc,
      show (2 * ↑Real.pi * Complex.I * ↑k / (7 : ℕ) : ℂ) =
        ↑(2 * Real.pi * (k : ℝ) / 7) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  set t : ℝ := Real.pi / 7
  have him_neg :
      -(∑ α ∈ Finset.univ \ S,
          χ (f.eval (RingHom.id (ZMod 7)) α) * ψ (g.eval (RingHom.id (ZMod 7)) α)).im =
        2 * Real.sin (2 * t) + 2 * Real.sin (3 * t) - Real.sin t := by
    rw [hsum_val]
    simp only [Complex.add_im, Complex.sub_im, him_psi]
    have hs1 : Real.sin (2 * Real.pi * ((-1 : ℤ) : ℝ) / 7) = -Real.sin (2 * t) := by
      rw [show 2 * Real.pi * ((-1 : ℤ) : ℝ) / 7 = -(2 * t) by dsimp [t]; push_cast; ring,
        Real.sin_neg]
    have hs2 : Real.sin (2 * Real.pi * ((1 : ℤ) : ℝ) / 7) = Real.sin (2 * t) := by
      congr 1; dsimp [t]; push_cast; ring
    have hs3 : Real.sin (2 * Real.pi * ((-3 : ℤ) : ℝ) / 7) = -Real.sin t := by
      rw [show 2 * Real.pi * ((-3 : ℤ) : ℝ) / 7 = -(Real.pi - t) by dsimp [t]; push_cast; ring,
        Real.sin_neg, Real.sin_pi_sub]
    have hs4 : Real.sin (2 * Real.pi * ((2 : ℤ) : ℝ) / 7) = Real.sin (3 * t) := by
      rw [show 2 * Real.pi * ((2 : ℤ) : ℝ) / 7 = Real.pi - 3 * t by dsimp [t]; push_cast; ring,
        Real.sin_pi_sub]
    have hs5 : Real.sin (2 * Real.pi * ((-2 : ℤ) : ℝ) / 7) = -Real.sin (3 * t) := by
      rw [show 2 * Real.pi * ((-2 : ℤ) : ℝ) / 7 = -(Real.pi - 3 * t) by dsimp [t]; push_cast; ring,
        Real.sin_neg, Real.sin_pi_sub]
    rw [hs1, hs2, hs3, hs4, hs5]
    ring
  have ht_gt : (0.448 : ℝ) < t := by
    dsimp [t]; linarith [Real.pi_gt_d2]
  have ht_lt : t < (0.45 : ℝ) := by
    dsimp [t]; linarith [Real.pi_lt_d2]
  have ht_pos : 0 < t := by linarith
  have hsin1 : Real.sin t ≤ t := Real.sin_le ht_pos.le
  have hsin2 : 2 * t - (2 * t) ^ 3 / 6 < Real.sin (2 * t) := Real.sin_gt_sub_cube (by positivity)
  have hsin3 : 3 * t - (3 * t) ^ 3 / 6 < Real.sin (3 * t) := Real.sin_gt_sub_cube (by positivity)
  have ht3_lt : t ^ 3 < (0.45 : ℝ) ^ 3 := pow_lt_pow_left₀ ht_lt ht_pos.le (by decide)
  have him_gt : (2.7 : ℝ) < -(∑ α ∈ Finset.univ \ S,
      χ (f.eval (RingHom.id (ZMod 7)) α) * ψ (g.eval (RingHom.id (ZMod 7)) α)).im := by
    rw [him_neg]
    linarith
  have hsqrt7_lt : Real.sqrt 7 < (2.7 : ℝ) := by
    calc Real.sqrt 7 < Real.sqrt ((2.7 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2.7 := Real.sqrt_sq (by norm_num)
  have hnorm_gt : Real.sqrt 7 < ‖∑ α ∈ Finset.univ \ S,
      χ (f.eval (RingHom.id (ZMod 7)) α) * ψ (g.eval (RingHom.id (ZMod 7)) α)‖ := by
    set z := ∑ α ∈ Finset.univ \ S,
      χ (f.eval (RingHom.id (ZMod 7)) α) * ψ (g.eval (RingHom.id (ZMod 7)) α)
    calc Real.sqrt 7 < 2.7 := hsqrt7_lt
      _ < -z.im := him_gt
      _ ≤ |z.im| := neg_le_abs z.im
      _ ≤ ‖z‖ := Complex.abs_im_le_norm z
  exact ⟨hχ_ne, hψ_ne, hχ_ord, hf_not_sq, hg_not_as, by omega,
    hdf_num, hdf_den, hdg_num, hdg_den, hl0, hl1, hl2, hnorm_gt⟩

/-- Refutes the literal mixed rational character sum bound (where $l_2$ counts finite poles of $f$
that are zeroes or poles of $g$, and $l_0$ counts distinct affine zeroes and poles of $f$ in
$\overline{E}$), witnessed over $\mathbb{Z}/7\mathbb{Z}$ with $f(X) = 1 / (X (X - 1))$ and
$g(X) = 3 X / (X - 1)$. -/
theorem not_lemma2_castroMoreno :
    ¬ (∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Fintype E] [DecidableEq E] [CharP E p]
        [DecidableEq (RatFunc E)] [DecidableEq (AlgebraicClosure E)]
        (χ : MulChar E ℂ) (ψ : AddChar E ℂ) (f g : RatFunc E),
        χ ≠ 1 → ψ ≠ 1 →
        (∀ (β : E) (h : RatFunc E), f ≠ RatFunc.C β * h ^ orderOf χ) →
        (∀ (β : E) (h : RatFunc E), g ≠ h ^ p - h + RatFunc.C β) →
        let K := AlgebraicClosure E
        let φ := algebraMap E K
        let S := Finset.univ.filter (fun α : E ↦ f.denom.eval α = 0 ∨ g.denom.eval α = 0)
        let degGInf : ℕ := if g = 0 then 0 else max g.num.natDegree g.denom.natDegree
        let l₀ : ℕ := ((f.num * f.denom).map φ).roots.toFinset.card
        let l₁ : ℕ := (g.denom.map φ).roots.toFinset.card +
          if g ≠ 0 ∧ g.denom.natDegree < g.num.natDegree then 1 else 0
        let l₂ : ℕ :=
          ((f.denom.map φ).roots.toFinset ∩ ((g.num * g.denom).map φ).roots.toFinset).card
        ‖∑ α ∈ Finset.univ \ S, χ (f.eval (RingHom.id E) α) * ψ (g.eval (RingHom.id E) α)‖ ≤
          ((degGInf : ℝ) + (l₀ : ℝ) + (l₁ : ℝ) - (l₂ : ℝ) - 2) * Real.sqrt (Fintype.card E)) := by
  classical
  intro H
  obtain ⟨hχ_ne, hψ_ne, hχ_ord, _, hg_nas, hmax, _, _, hdg_num, _,
    hl0, hl1, hl2, hnorm_gt⟩ := zmod7_counterexample_core
  set χ : MulChar (ZMod 7) ℂ := (quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ)
  set ψ : AddChar (ZMod 7) ℂ := ZMod.stdAddChar
  set f : RatFunc (ZMod 7) := 1 / (RatFunc.X * (RatFunc.X - 1))
  set g : RatFunc (ZMod 7) := (3 * RatFunc.X) / (RatFunc.X - 1)
  have hg_ne0 : g ≠ 0 := fun h0 ↦ by rw [h0, RatFunc.num_zero, natDegree_zero] at hdg_num; omega
  have hle := H 7 (ZMod 7) χ ψ f g hχ_ne hψ_ne (by rwa [hχ_ord]) hg_nas
  dsimp only at hle
  rw [ite_eq_right hg_ne0, hmax, hl0, hl1, hl2,
    ite_eq_right (fun h : g ≠ 0 ∧ g.denom.natDegree < g.num.natDegree ↦ by omega),
    ZMod.card 7] at hle
  have hrhs : (((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) + (((1 : ℕ) + 0 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) - 2) *
      Real.sqrt ((7 : ℕ) : ℝ) = 0 := by norm_num
  rw [hrhs] at hle
  have h0_gt : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Refutes the mixed rational character sum bound even when $l_0$ counts distinct zeroes and poles
of $f$ on $\mathbb{P}^1(\overline{E})$ (including the point at infinity when
$\deg f.\mathrm{num} \ne \deg f.\mathrm{denom}$), witnessed over $\mathbb{Z}/7\mathbb{Z}$ where the
sum norm exceeds $\sqrt{7}$. -/
theorem not_lemma2_castroMoreno_projective :
    ¬ (∀ (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Fintype E] [DecidableEq E] [CharP E p]
        [DecidableEq (RatFunc E)] [DecidableEq (AlgebraicClosure E)]
        (χ : MulChar E ℂ) (ψ : AddChar E ℂ) (f g : RatFunc E),
        χ ≠ 1 → ψ ≠ 1 →
        (∀ (β : E) (h : RatFunc E), f ≠ RatFunc.C β * h ^ orderOf χ) →
        (∀ (β : E) (h : RatFunc E), g ≠ h ^ p - h + RatFunc.C β) →
        let K := AlgebraicClosure E
        let φ := algebraMap E K
        let S := Finset.univ.filter (fun α : E ↦ f.denom.eval α = 0 ∨ g.denom.eval α = 0)
        let degGInf : ℕ := if g = 0 then 0 else max g.num.natDegree g.denom.natDegree
        let l₀ : ℕ := ((f.num * f.denom).map φ).roots.toFinset.card +
          if f ≠ 0 ∧ f.num.natDegree ≠ f.denom.natDegree then 1 else 0
        let l₁ : ℕ := (g.denom.map φ).roots.toFinset.card +
          if g ≠ 0 ∧ g.denom.natDegree < g.num.natDegree then 1 else 0
        let l₂ : ℕ :=
          ((f.denom.map φ).roots.toFinset ∩ ((g.num * g.denom).map φ).roots.toFinset).card
        ‖∑ α ∈ Finset.univ \ S, χ (f.eval (RingHom.id E) α) * ψ (g.eval (RingHom.id E) α)‖ ≤
          ((degGInf : ℝ) + (l₀ : ℝ) + (l₁ : ℝ) - (l₂ : ℝ) - 2) * Real.sqrt (Fintype.card E)) := by
  classical
  intro H
  obtain ⟨hχ_ne, hψ_ne, hχ_ord, _, hg_nas, hmax, _, hdf_den, hdg_num, _,
    hl0, hl1, hl2, hnorm_gt⟩ := zmod7_counterexample_core
  set χ : MulChar (ZMod 7) ℂ := (quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ)
  set ψ : AddChar (ZMod 7) ℂ := ZMod.stdAddChar
  set f : RatFunc (ZMod 7) := 1 / (RatFunc.X * (RatFunc.X - 1))
  set g : RatFunc (ZMod 7) := (3 * RatFunc.X) / (RatFunc.X - 1)
  have hf_ne0 : f ≠ 0 := fun h0 ↦ by rw [h0, RatFunc.denom_zero, natDegree_one] at hdf_den; omega
  have hg_ne0 : g ≠ 0 := fun h0 ↦ by rw [h0, RatFunc.num_zero, natDegree_zero] at hdg_num; omega
  have hle := H 7 (ZMod 7) χ ψ f g hχ_ne hψ_ne (by rwa [hχ_ord]) hg_nas
  dsimp only at hle
  rw [ite_eq_right hg_ne0, hmax, hl0, hl1, hl2,
    ite_eq_left (⟨hf_ne0, by omega⟩ : f ≠ 0 ∧ f.num.natDegree ≠ f.denom.natDegree),
    ite_eq_right (fun h : g ≠ 0 ∧ g.denom.natDegree < g.num.natDegree ↦ by omega),
    ZMod.card 7] at hle
  have hrhs :
      (((1 : ℕ) : ℝ) + (((2 : ℕ) + 1 : ℕ) : ℝ) + (((1 : ℕ) + 0 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) - 2) *
        Real.sqrt ((7 : ℕ) : ℝ) = Real.sqrt 7 := by norm_num
  rw [hrhs] at hle
  linarith

/-- Joint non-vacuity witness for all hypotheses of `not_lemma2_castroMoreno` and
`not_lemma2_castroMoreno_projective`. -/
theorem lemma2_hypotheses_nonvacuous :
    ∃ (p : ℕ) (_ : Fact p.Prime) (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E)
      (_ : CharP E p) (_ : DecidableEq (RatFunc E)) (_ : DecidableEq (AlgebraicClosure E))
      (χ : MulChar E ℂ) (ψ : AddChar E ℂ) (f g : RatFunc E),
      χ ≠ 1 ∧ ψ ≠ 1 ∧
        (∀ (β : E) (h : RatFunc E), f ≠ RatFunc.C β * h ^ orderOf χ) ∧
        (∀ (β : E) (h : RatFunc E), g ≠ h ^ p - h + RatFunc.C β) := by
  classical
  obtain ⟨hχ_ne, hψ_ne, hχ_ord, _, hg_nas, _⟩ := zmod7_counterexample_core
  exact ⟨7, inferInstance, ZMod 7, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    (quadraticChar (ZMod 7)).ringHomComp (Int.castRingHom ℂ), ZMod.stdAddChar,
    1 / (RatFunc.X * (RatFunc.X - 1)), (3 * RatFunc.X) / (RatFunc.X - 1),
    hχ_ne, hψ_ne, by rwa [hχ_ord], hg_nas⟩

end CastroMorenoRefutation

end Papers.arxiv_2405_19068
