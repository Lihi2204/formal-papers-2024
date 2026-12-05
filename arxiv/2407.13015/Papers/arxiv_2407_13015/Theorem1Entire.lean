module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno De Paula Miranda, Jean Lelis, "On the
   Exceptional Sets of $p$-adic Transcendental Analytic Functions", arXiv:2407.13015v1,
   https://arxiv.org/abs/2407.13015v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13015.Defs

import Papers.arxiv_2407_13015.HeightsAndLiouville
import Papers.arxiv_2407_13015.RationalCoeff
import Papers.arxiv_2407_13015.Theorem1Block
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.FieldTheory.IntermediateField.Adjoin.Finrank
import TauCeti.FieldTheory.Minpoly.Primitive
import TauCeti.RingTheory.PowerSeries.Entire.Factorization
import TauCeti.RingTheory.Polynomial.GaussNorm

/-!
# Entire Transcendental Family for Theorem 1 of `arxiv-2407.13015`

Construction of the uncountable family of $p$-adic entire power series `h b` with integer
coefficients in `intSet p` taking algebraic values on `S` and transcendental values on
`(ℚ̄ ∩ B(0, ρ)) \ S`, proving the $\rho = \infty$ core and Remark 2 (`main.tex:460-462`) of
Theorem 1 (`\label{theo1}`) of De Paula Miranda and Lelis (`arXiv:2407.13015`).

## Main declarations

* `Papers.«arxiv-2407.13015».isEntire_exists_polynomial_of_finite_zeros`: an entire power series
  over `ℂ_[p]` with finitely many zeros is a polynomial.
* `Papers.«arxiv-2407.13015».isEntire_not_isTranscendentalAnalytic_iff_exists_polynomial`: a
  `p`-adic entire power series over `ℂ_[p]` is algebraic over `ℂ_[p][z]` if and only if it is a
  polynomial.
* `Papers.«arxiv-2407.13015».exists_uncountable_entire_exceptionalSet`: constructs an injective
  family `h : (ℕ → Bool) → PowerSeries ℂ_[p]` of transcendental entire series with integer
  coefficients whose values on `S` are algebraic over `ℚ` and whose values on
  `(ℚ̄ ∩ B(0, ρ)) \ S` are transcendental over `ℚ`.

## Source correspondence

* `main.tex:349-421`: construction of the entire family $h(z)$, convergence, algebraicity on $S$,
  and transcendence on $\overline{\mathbb{Q}} \setminus S$ via Bugeaud–Kekeç Liouville estimates.
* `main.tex:460-462`: Remark 2 characterizing algebraic entire functions over $\mathbb{C}_p$ as
  polynomials and concluding that every constructed series $h(z)$ is transcendental.
-/

public section

open scoped Topology ENNReal NNReal
open Finset Polynomial PowerSeries

namespace Papers.arxiv_2407_13015

section EntireTranscendentalSeries

variable {p : ℕ} [Fact p.Prime]

private lemma exists_betaSeq (ρ : ℝ≥0∞) (S : Set ℂ_[p]) :
    ∃ β : ℕ → ℂ_[p],
      ∀ z ∈ ({w : ℂ_[p] | IsAlgebraic ℚ w ∧ ‖w‖ₑ < ρ} \ S), ∃ n, β n = z := by
  classical
  let T : Set ℂ_[p] := {w : ℂ_[p] | IsAlgebraic ℚ w ∧ ‖w‖ₑ < ρ} \ S
  by_cases hT : T.Nonempty
  · have hT_cnt : T.Countable := (Algebraic.countable ℚ ℂ_[p]).mono fun _ h ↦ h.1.1
    have : Countable T := hT_cnt.to_subtype
    have : Nonempty T := ⟨⟨hT.some, hT.some_mem⟩⟩
    obtain ⟨u, hu⟩ := exists_surjective_nat T
    refine ⟨fun n ↦ (u n).1, fun z hz ↦ ?_⟩
    obtain ⟨n, hn⟩ := hu ⟨z, hz⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  · refine ⟨fun _ ↦ 0, fun z hz ↦ ?_⟩
    exact False.elim (hT ⟨z, hz⟩)

private noncomputable def betaSeq (ρ : ℝ≥0∞) (S : Set ℂ_[p]) : ℕ → ℂ_[p] :=
  Classical.choose (exists_betaSeq (p := p) ρ S)

private lemma betaSeq_surj (ρ : ℝ≥0∞) (S : Set ℂ_[p])
    {z : ℂ_[p]} (hz : z ∈ ({w : ℂ_[p] | IsAlgebraic ℚ w ∧ ‖w‖ₑ < ρ} \ S)) :
    ∃ n : ℕ, betaSeq (p := p) ρ S n = z :=
  Classical.choose_spec (exists_betaSeq (p := p) ρ S) z hz

private noncomputable def xSeq (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (P : ℕ → ℤ[X]) (n : ℕ) : ℝ :=
  let s : Finset (ℕ × ℕ) := Finset.Icc 0 n ×ˢ Finset.Icc 0 n
  have hs : s.Nonempty := ⟨(0, 0), Finset.mem_product.mpr
    ⟨Finset.left_mem_Icc.mpr (Nat.zero_le n), Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩⟩
  max 1 (s.sup' hs fun ik ↦
    TauCeti.naiveHeight (Polynomial.aeval (betaSeq (p := p) ρ S ik.1) (QSeq P ik.2)))

private lemma one_le_xSeq (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (P : ℕ → ℤ[X]) (n : ℕ) :
    1 ≤ xSeq (p := p) ρ S P n :=
  le_max_left _ _

private lemma naiveHeight_aeval_betaSeq_le_xSeq (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (P : ℕ → ℤ[X])
    {i k n : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    TauCeti.naiveHeight (Polynomial.aeval (betaSeq (p := p) ρ S i) (QSeq P k)) ≤
      xSeq (p := p) ρ S P n := by
  refine le_trans ?_ (le_max_right _ _)
  have hmem : (i, k) ∈ Finset.Icc 0 n ×ˢ Finset.Icc 0 n :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le i, hi⟩,
      Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk⟩⟩
  exact Finset.le_sup'
    (f := fun ik : ℕ × ℕ ↦
      TauCeti.naiveHeight (Polynomial.aeval (betaSeq (p := p) ρ S ik.1) (QSeq P ik.2)))
    hmem

private noncomputable def deltaBase (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (P : ℕ → ℤ[X]) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      ωSeq P (n + 1) ^ (n + 2) *
        max (deltaBase ρ S P n) (Nat.ceil (Real.log (xSeq (p := p) ρ S P n)) + 1)

private noncomputable def deltaSeq (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (P : ℕ → ℤ[X])
    (b : ℕ → Bool) (n : ℕ) : ℕ :=
  deltaBase (p := p) ρ S P n + if b n then 1 else 0

private lemma four_le_ωSeq_succ {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X)
    (hP : ∀ k, P k ≠ 0) (hdeg : ∀ k, 1 ≤ (P k).natDegree) (n : ℕ) :
    4 ≤ ωSeq P (n + 1) := by
  have h1 := succ_le_ωSeq hP0 hP hdeg n
  have h2 := succ_le_NSeq hP hdeg (n + 1)
  rw [ωSeq_succ]
  omega

private lemma one_le_deltaBase {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X)
    (hP : ∀ k, P k ≠ 0) (hdeg : ∀ k, 1 ≤ (P k).natDegree)
    (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (n : ℕ) :
    1 ≤ deltaBase (p := p) ρ S P n := by
  induction n with
  | zero => simp [deltaBase]
  | succ k ih =>
      rw [deltaBase]
      have hω : 1 ≤ ωSeq P (k + 1) ^ (k + 2) :=
        Nat.one_le_pow _ _ (by have := succ_le_ωSeq hP0 hP hdeg (k + 1); omega)
      have hm : 1 ≤ max (deltaBase (p := p) ρ S P k)
          (Nat.ceil (Real.log (xSeq (p := p) ρ S P k)) + 1) :=
        le_max_of_le_left ih
      exact Nat.mul_pos hω hm

private lemma sixteen_mul_deltaBase_le {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X)
    (hP : ∀ k, P k ≠ 0) (hdeg : ∀ k, 1 ≤ (P k).natDegree)
    (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (n : ℕ) :
    16 * deltaBase (p := p) ρ S P n ≤ deltaBase (p := p) ρ S P (n + 1) := by
  rw [deltaBase]
  have h4 : 4 ≤ ωSeq P (n + 1) := four_le_ωSeq_succ hP0 hP hdeg n
  have h16 : 16 ≤ ωSeq P (n + 1) ^ (n + 2) := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ ωSeq P (n + 1) ^ (n + 2) := Nat.pow_le_pow_left h4 _
  exact Nat.mul_le_mul h16 (le_max_left _ _)

private lemma pow_two_mul_ωSeq_le_deltaBase {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X)
    (hP : ∀ k, P k ≠ 0) (hdeg : ∀ k, 1 ≤ (P k).natDegree)
    (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (n : ℕ) :
    2 ^ (n + 2) * ωSeq P (n + 1) ≤ deltaBase (p := p) ρ S P (n + 1) := by
  have h4 : 4 ≤ ωSeq P (n + 1) := four_le_ωSeq_succ hP0 hP hdeg n
  have hpow : 2 ^ (n + 2) ≤ ωSeq P (n + 1) ^ (n + 1) := by
    calc 2 ^ (n + 2) ≤ 2 ^ (2 * (n + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 4 ^ (n + 1) := by rw [pow_mul]; norm_num
      _ ≤ ωSeq P (n + 1) ^ (n + 1) := Nat.pow_le_pow_left h4 _
  have hm : 1 ≤ max (deltaBase (p := p) ρ S P n)
      (Nat.ceil (Real.log (xSeq (p := p) ρ S P n)) + 1) :=
    le_max_of_le_left (one_le_deltaBase hP0 hP hdeg ρ S n)
  rw [deltaBase]
  calc 2 ^ (n + 2) * ωSeq P (n + 1)
      ≤ ωSeq P (n + 1) ^ (n + 1) * ωSeq P (n + 1) := Nat.mul_le_mul_right _ hpow
    _ = ωSeq P (n + 1) ^ (n + 2) := (pow_succ _ _).symm
    _ = ωSeq P (n + 1) ^ (n + 2) * 1 := (mul_one _).symm
    _ ≤ ωSeq P (n + 1) ^ (n + 2) *
          max (deltaBase (p := p) ρ S P n)
            (Nat.ceil (Real.log (xSeq (p := p) ρ S P n)) + 1) :=
        Nat.mul_le_mul_left _ hm

private lemma ωSeq_le_deltaBase {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X)
    (hP : ∀ k, P k ≠ 0) (hdeg : ∀ k, 1 ≤ (P k).natDegree)
    (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (n : ℕ) :
    ωSeq P n ≤ deltaBase (p := p) ρ S P n := by
  cases n with
  | zero => simp [deltaBase]
  | succ k =>
      have h := pow_two_mul_ωSeq_le_deltaBase hP0 hP hdeg ρ S k
      have h1 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
      nlinarith

private lemma deltaSeq_le_two_mul_deltaBase {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X)
    (hP : ∀ k, P k ≠ 0) (hdeg : ∀ k, 1 ≤ (P k).natDegree)
    (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (b : ℕ → Bool) (n : ℕ) :
    deltaSeq (p := p) ρ S P b n ≤ 2 * deltaBase (p := p) ρ S P n := by
  have h1 := one_le_deltaBase hP0 hP hdeg ρ S n
  rw [deltaSeq]
  cases b n <;> simp <;> omega

private lemma deltaBase_le_deltaSeq (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (P : ℕ → ℤ[X])
    (b : ℕ → Bool) (n : ℕ) :
    deltaBase (p := p) ρ S P n ≤ deltaSeq (p := p) ρ S P b n := by
  rw [deltaSeq]
  omega

private lemma deltaSeq_step_gap {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X)
    (hP : ∀ k, P k ≠ 0) (hdeg : ∀ k, 1 ≤ (P k).natDegree)
    (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (b : ℕ → Bool) (n : ℕ) :
    deltaSeq (p := p) ρ S P b n + 2 ^ (n + 1) * ωSeq P (n + 1) ≤
      deltaSeq (p := p) ρ S P b (n + 1) := by
  have h16 := sixteen_mul_deltaBase_le hP0 hP hdeg ρ S n
  have hpow := pow_two_mul_ωSeq_le_deltaBase hP0 hP hdeg ρ S n
  have h2b := deltaSeq_le_two_mul_deltaBase hP0 hP hdeg ρ S b n
  have hbase := deltaBase_le_deltaSeq (p := p) ρ S P b (n + 1)
  have hsum : 2 * deltaBase (p := p) ρ S P n + 2 ^ (n + 1) * ωSeq P (n + 1) ≤
      deltaBase (p := p) ρ S P (n + 1) := by
    have hpow2 : 2 * (2 ^ (n + 1) * ωSeq P (n + 1)) ≤ deltaBase (p := p) ρ S P (n + 1) := by
      calc 2 * (2 ^ (n + 1) * ωSeq P (n + 1))
          = 2 ^ (n + 2) * ωSeq P (n + 1) := by rw [pow_succ']; ring
        _ ≤ deltaBase (p := p) ρ S P (n + 1) := hpow
    omega
  omega

private lemma deltaSeq_monotone {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X)
    (hP : ∀ k, P k ≠ 0) (hdeg : ∀ k, 1 ≤ (P k).natDegree)
    (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (b : ℕ → Bool) :
    Monotone (deltaSeq (p := p) ρ S P b) :=
  monotone_nat_of_le_succ fun n ↦
    (Nat.le_add_right _ _).trans (deltaSeq_step_gap hP0 hP hdeg ρ S b n)

private lemma pow_two_mul_ωSeq_le_deltaSeq_of_pos {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X)
    (hP : ∀ k, P k ≠ 0) (hdeg : ∀ k, 1 ≤ (P k).natDegree)
    (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (b : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n * ωSeq P n ≤ deltaSeq (p := p) ρ S P b n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hpow : 2 ^ (k + 1) * ωSeq P (k + 1) ≤ 2 ^ (k + 2) * ωSeq P (k + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  exact hpow.trans ((pow_two_mul_ωSeq_le_deltaBase hP0 hP hdeg ρ S k).trans
    (deltaBase_le_deltaSeq ρ S P b (k + 1)))

private noncomputable def hSeries (ρ : ℝ≥0∞) (S : Set ℂ_[p])
    (P : ℕ → ℤ[X]) (b : ℕ → Bool) : PowerSeries ℂ_[p] :=
  blockSeries P fun n ↦ (deltaSeq (p := p) ρ S P b n : ℤ)

private lemma hSeries_coeff_intSet (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (P : ℕ → ℤ[X])
    (b : ℕ → Bool) (j : ℕ) : (hSeries (p := p) ρ S P b).coeff j ∈ intSet p :=
  blockSeries_coeff_intSet P (fun _ ↦ Int.natCast_nonneg _) j

private lemma hSeries_isEntire {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X)
    (hP : ∀ k, P k ≠ 0) (hdeg : ∀ k, 1 ≤ (P k).natDegree)
    (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (b : ℕ → Bool) :
    (hSeries (p := p) ρ S P b).IsEntire := by
  rw [PowerSeries.isEntire_iff_forall_pos]
  intro r hr0
  rw [PowerSeries.isRestricted_iff', Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max r 1
  have hR1 : 1 ≤ R := le_max_right r 1
  have hrR : r ≤ R := le_max_left r 1
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hpinv_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hhalf_lt : (2 : ℝ)⁻¹ < 1 := by norm_num
  have hR2_pos : 0 < R ^ 2 := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 2⁻¹) hR2_pos)
    hpinv_lt
  obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one hε hhalf_lt
  let N₀ : ℕ := max 1 (max N₁ N₂)
  have hN₀_1 : 1 ≤ N₀ := le_max_left _ _
  have hN₀_N₁ : N₁ ≤ N₀ := (le_max_left N₁ N₂).trans (le_max_right 1 _)
  have hN₀_N₂ : N₂ ≤ N₀ := (le_max_right N₁ N₂).trans (le_max_right 1 _)
  have hstep_le : ((p : ℝ)⁻¹) ^ (2 ^ N₀) * R ^ 2 ≤ (2 : ℝ)⁻¹ := by
    have hpow_le : N₁ ≤ 2 ^ N₀ :=
      hN₀_N₁.trans (Nat.lt_two_pow_self (n := N₀)).le
    have h1 : ((p : ℝ)⁻¹) ^ (2 ^ N₀) ≤ ((p : ℝ)⁻¹) ^ N₁ :=
      pow_le_pow_of_le_one hpinv_pos.le hpinv_lt.le hpow_le
    calc ((p : ℝ)⁻¹) ^ (2 ^ N₀) * R ^ 2
        ≤ ((p : ℝ)⁻¹) ^ N₁ * R ^ 2 := mul_le_mul_of_nonneg_right h1 hR2_pos.le
      _ ≤ ((2 : ℝ)⁻¹ / R ^ 2) * R ^ 2 := mul_le_mul_of_nonneg_right hN₁.le hR2_pos.le
      _ = (2 : ℝ)⁻¹ := div_mul_cancel₀ _ hR2_pos.ne'
  refine ⟨2 * ωSeq P N₀ + 1, fun j hj ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le j))]
  by_cases hex : ∃ n, ωSeq P n + 1 ≤ j ∧ j ≤ ωSeq P n + NSeq P n
  · obtain ⟨n, hn1, hn2⟩ := hex
    let i := j - ωSeq P n
    have hi1 : 1 ≤ i := by omega
    have hiN : i ≤ NSeq P n := by omega
    have hj_eq : j = ωSeq P n + i := by omega
    have hj_le_2ω : j ≤ 2 * ωSeq P n := by
      have := NSeq_le_ωSeq P hP0 n
      omega
    have hω_lt : ωSeq P N₀ < ωSeq P n := by omega
    have hN₀_lt_n : N₀ < n := (ωSeq_strictMono P).lt_iff_lt.mp hω_lt
    have hn_pos : 1 ≤ n := by omega
    have hcoeff : ‖(hSeries (p := p) ρ S P b).coeff j‖ ≤
        ((p : ℝ)⁻¹) ^ deltaSeq (p := p) ρ S P b n := by
      rw [hj_eq, hSeries, blockSeries_coeff_in_block hP hdeg _ hi1 hiN, norm_mul, norm_zpow,
        zpow_natCast, PadicComplex.norm_p]
      calc ((p : ℝ)⁻¹) ^ deltaSeq (p := p) ρ S P b n * ‖((QSeq P n).coeff i : ℂ_[p])‖
          ≤ ((p : ℝ)⁻¹) ^ deltaSeq (p := p) ρ S P b n * 1 :=
            mul_le_mul_of_nonneg_left (norm_intCast_le_one _) (by positivity)
        _ = ((p : ℝ)⁻¹) ^ deltaSeq (p := p) ρ S P b n := mul_one _
    have hpow_R : r ^ j ≤ (R ^ 2) ^ ωSeq P n := by
      calc r ^ j ≤ R ^ j := pow_le_pow_left₀ hr0.le hrR j
        _ ≤ R ^ (2 * ωSeq P n) := pow_le_pow_right₀ hR1 hj_le_2ω
        _ = (R ^ 2) ^ ωSeq P n := by rw [pow_mul]
    have hpow_p : ((p : ℝ)⁻¹) ^ deltaSeq (p := p) ρ S P b n ≤
        (((p : ℝ)⁻¹) ^ (2 ^ N₀)) ^ ωSeq P n := by
      have hexp : 2 ^ N₀ * ωSeq P n ≤ deltaSeq (p := p) ρ S P b n := by
        calc 2 ^ N₀ * ωSeq P n ≤ 2 ^ n * ωSeq P n :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hN₀_lt_n.le)
          _ ≤ deltaSeq (p := p) ρ S P b n :=
              pow_two_mul_ωSeq_le_deltaSeq_of_pos hP0 hP hdeg ρ S b hn_pos
      calc ((p : ℝ)⁻¹) ^ deltaSeq (p := p) ρ S P b n
          ≤ ((p : ℝ)⁻¹) ^ (2 ^ N₀ * ωSeq P n) :=
            pow_le_pow_of_le_one hpinv_pos.le hpinv_lt.le hexp
        _ = (((p : ℝ)⁻¹) ^ (2 ^ N₀)) ^ ωSeq P n := by rw [pow_mul]
    have hωn_ge : N₂ ≤ ωSeq P n := by
      have := succ_le_ωSeq hP0 hP hdeg n
      omega
    calc ‖(hSeries (p := p) ρ S P b).coeff j‖ * r ^ j
        ≤ (((p : ℝ)⁻¹) ^ (2 ^ N₀)) ^ ωSeq P n * (R ^ 2) ^ ωSeq P n :=
          mul_le_mul hcoeff hpow_R (by positivity) (by positivity) |>.trans
            (mul_le_mul_of_nonneg_right hpow_p (by positivity))
      _ = (((p : ℝ)⁻¹) ^ (2 ^ N₀) * R ^ 2) ^ ωSeq P n := by rw [← mul_pow]
      _ ≤ ((2 : ℝ)⁻¹) ^ ωSeq P n := pow_le_pow_left₀ (by positivity) hstep_le _
      _ ≤ ((2 : ℝ)⁻¹) ^ N₂ := pow_le_pow_of_le_one (by norm_num) hhalf_lt.le hωn_ge
      _ < ε := hN₂
  · have hj0 : j ≠ 0 := by
      have := succ_le_ωSeq hP0 hP hdeg N₀
      omega
    have hout : ∀ n, ¬ (ωSeq P n + 1 ≤ j ∧ j ≤ ωSeq P n + NSeq P n) := fun n hn ↦ hex ⟨n, hn⟩
    rw [hSeries, blockSeries_coeff_outside P _ hj0 hout, norm_zero, zero_mul]
    exact hε

private lemma hSeries_injective {P : ℕ → ℤ[X]} (hP : ∀ k, P k ≠ 0)
    (hdeg : ∀ k, 1 ≤ (P k).natDegree) (hPprim : ∀ k, (P k).IsPrimitive)
    (ρ : ℝ≥0∞) (S : Set ℂ_[p]) :
    Function.Injective (hSeries (p := p) ρ S P) := by
  intro b₁ b₂ hb
  funext n
  have hN_pos : 1 ≤ NSeq P n := (Nat.succ_pos n).trans_le (succ_le_NSeq hP hdeg n)
  have hcoeff := congrArg (PowerSeries.coeff (ωSeq P n + NSeq P n)) hb
  rw [hSeries, hSeries, blockSeries_coeff_in_block hP hdeg _ hN_pos le_rfl,
    blockSeries_coeff_in_block hP hdeg _ hN_pos le_rfl] at hcoeff
  have hlead_ne : ((QSeq P n).coeff (NSeq P n) : ℂ_[p]) ≠ 0 := by
    rw [Int.cast_ne_zero, NSeq_def]
    exact Polynomial.leadingCoeff_ne_zero.mpr (QSeq_ne_zero hPprim n)
  have hpow_eq : (p : ℂ_[p]) ^ (deltaSeq (p := p) ρ S P b₁ n : ℤ) =
      (p : ℂ_[p]) ^ (deltaSeq (p := p) ρ S P b₂ n : ℤ) :=
    mul_right_cancel₀ hlead_ne hcoeff
  have hnorm_eq := congrArg norm hpow_eq
  rw [zpow_natCast, zpow_natCast, norm_pow, norm_pow, PadicComplex.norm_p] at hnorm_eq
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hpinv_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hanti : StrictAnti (fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k) :=
    fun _ _ hab ↦ pow_lt_pow_right_of_lt_one₀ hpinv_pos hpinv_lt hab
  have hδ : deltaSeq (p := p) ρ S P b₁ n = deltaSeq (p := p) ρ S P b₂ n :=
    hanti.injective hnorm_eq
  rw [deltaSeq, deltaSeq] at hδ
  cases hb1 : b₁ n <;> cases hb2 : b₂ n <;> simp_all

private lemma hSeries_evalAt_not_isAlgebraic_of_mem_T {ρ : ℝ≥0∞} {S : Set ℂ_[p]}
    (hS0 : (0 : ℂ_[p]) ∈ S) (hS_alg : ∀ α ∈ S, IsAlgebraic ℚ α)
    (hS_conj : isConjClosedInBall p ρ S) (b : ℕ → Bool)
    {β₀ : ℂ_[p]} (hβ₀ : β₀ ∈ ({w : ℂ_[p] | IsAlgebraic ℚ w ∧ ‖w‖ₑ < ρ} \ S)) :
    ¬IsAlgebraic ℚ ((hSeries (p := p) ρ S (polySeq S hS0 hS_alg) b).evalAt β₀) := by
  classical
  let P := polySeq S hS0 hS_alg
  have hP0 := polySeq_zero S hS0 hS_alg
  have hP_ne := polySeq_ne_zero S hS0 hS_alg
  have hP_deg := one_le_natDegree_polySeq S hS0 hS_alg
  have hβ₀_alg : IsAlgebraic ℚ β₀ := hβ₀.1.1
  have hβ₀_ball : ‖β₀‖ₑ < ρ := hβ₀.1.2
  have hβ₀_notS : β₀ ∉ S := hβ₀.2
  have hβ₀_ne : β₀ ≠ 0 := fun h ↦ hβ₀_notS (h ▸ hS0)
  obtain ⟨j₀, hj₀⟩ := betaSeq_surj ρ S hβ₀
  intro hξ
  let f := hSeries (p := p) ρ S P b
  let ξ := f.evalAt β₀
  have hf_ent : f.IsEntire := hSeries_isEntire hP0 hP_ne hP_deg ρ S b
  let term : ℕ → ℂ_[p] := fun k ↦
    (p : ℂ_[p]) ^ deltaSeq (p := p) ρ S P b k * β₀ ^ ωSeq P k * Polynomial.aeval β₀ (QSeq P k)
  let γ : ℕ → ℂ_[p] := fun n ↦ 1 + ∑ k ∈ Finset.range (n + 1), term k
  have hQ_ne : ∀ k, Polynomial.aeval β₀ (QSeq P k) ≠ 0 := by
    intro k hk
    rw [QSeq_def, map_prod, Finset.prod_eq_zero_iff] at hk
    obtain ⟨j, _, hj⟩ := hk
    obtain ⟨α, hαS, hPj⟩ := polySeq_mem S hS0 hS_alg j
    dsimp only [P] at hj
    rw [hPj] at hj
    have hmin_zero : Polynomial.aeval β₀ (minpoly ℚ α) = 0 := by
      have h1 : Polynomial.eval₂ ((algebraMap ℚ ℂ_[p]).comp (Int.castRingHom ℚ)) β₀
          (TauCeti.primitiveMinpoly α) = 0 := by
        rw [← RingHom.ext_int (algebraMap ℤ ℂ_[p])
          ((algebraMap ℚ ℂ_[p]).comp (Int.castRingHom ℚ)), ← Polynomial.aeval_def]
        exact hj
      rw [← Polynomial.eval₂_map, TauCeti.map_primitiveMinpoly (hS_alg α hαS),
        ← Polynomial.aeval_def, map_mul, Polynomial.aeval_C] at h1
      have hc_ne : algebraMap ℚ ℂ_[p] ((TauCeti.primitiveMinpoly α).leadingCoeff : ℚ) ≠ 0 := by
        rw [ne_eq, _root_.map_eq_zero, Int.cast_eq_zero]
        exact Polynomial.leadingCoeff_ne_zero.mpr (TauCeti.isPrimitive_primitiveMinpoly α).ne_zero
      exact (mul_eq_zero.mp h1).resolve_left hc_ne
    have hmin : minpoly ℚ α = minpoly ℚ β₀ :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (hS_alg α hαS).isIntegral)
        hmin_zero (minpoly.monic (hS_alg α hαS).isIntegral)
    exact hβ₀_notS
      ((isConjClosedInBall_def p ρ S).mp hS_conj α hαS β₀ hβ₀_alg hβ₀_ball hmin.symm)
  have hterm_ne : ∀ k, term k ≠ 0 := fun k ↦ by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ hβ₀_ne)) (hQ_ne k)
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hγ_ne_succ : ∀ n, γ (n + 1) ≠ γ n := fun n h ↦ by
    have hdiff : γ (n + 1) - γ n = term (n + 1) := by
      simp [γ, Finset.sum_range_succ]
    rw [h, sub_self] at hdiff
    exact hterm_ne (n + 1) hdiff.symm
  have hγ_inf : ∀ N, ∃ n ≥ N, γ n ≠ ξ := fun N ↦ by
    by_cases hN : γ N = ξ
    · exact ⟨N + 1, Nat.le_succ N, fun h ↦ hγ_ne_succ N (h.trans hN.symm)⟩
    · exact ⟨N, le_rfl, hN⟩
  let r : ℕ := (minpoly ℚ β₀).natDegree
  have hr_pos : 1 ≤ r := minpoly.natDegree_pos hβ₀_alg.isIntegral
  let l : ℕ := (minpoly ℚ ξ).natDegree
  have hl_pos : 1 ≤ l := minpoly.natDegree_pos hξ.isIntegral
  let K : IntermediateField ℚ ℂ_[p] := IntermediateField.adjoin ℚ ({β₀} : Set ℂ_[p])
  have hfinK : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hβ₀_alg.isIntegral
  have hfin_r : Module.finrank ℚ K = r := IntermediateField.adjoin.finrank hβ₀_alg.isIntegral
  have hK_prop : ∀ y ∈ K, IsAlgebraic ℚ y ∧ (minpoly ℚ y).natDegree ≤ r := by
    intro y hy
    let yK : K := ⟨y, hy⟩
    have hyK_alg : IsAlgebraic ℚ yK := Algebra.IsAlgebraic.isAlgebraic yK
    have hmin : minpoly ℚ yK = minpoly ℚ y := (minpoly.algebraMap_eq K.val.injective yK).symm
    refine ⟨hyK_alg.algHom K.val, ?_⟩
    rw [← hmin]
    exact (minpoly.natDegree_le yK).trans hfin_r.le
  have hβ₀_K : β₀ ∈ K := IntermediateField.subset_adjoin _ _ rfl
  have hQ_K : ∀ k, Polynomial.aeval β₀ (QSeq P k) ∈ K := fun k ↦ by
    rw [Polynomial.aeval_eq_sum_range]
    refine K.sum_mem fun i _ ↦ ?_
    rw [zsmul_eq_mul]
    exact K.mul_mem (K.intCast_mem _) (K.pow_mem hβ₀_K i)
  have hterm_K : ∀ k, term k ∈ K := fun k ↦
    K.mul_mem
      (K.mul_mem (K.pow_mem (K.natCast_mem p) (deltaSeq (p := p) ρ S P b k))
        (K.pow_mem hβ₀_K (ωSeq P k)))
      (hQ_K k)
  have hγ_K : ∀ n, γ n ∈ K := fun n ↦
    K.add_mem K.one_mem (K.sum_mem fun k _ ↦ hterm_K k)
  obtain ⟨c, hc_pos, hliou⟩ := exists_pos_mul_naiveHeight_neg_pow_le_norm_sub r hξ
  obtain ⟨C_sum, hCs_pos, hsum_bnd⟩ := height_sum_le_of_degree_le p r
  obtain ⟨C_prod, hCp_pos, hprod_bnd⟩ := height_prod_le_of_degree_le p r
  obtain ⟨C_pow, hCw_pos, hpow_bnd⟩ := height_pow_le p r hr_pos
  let A₁ : ℝ := (p : ℝ) * Real.exp C_pow * TauCeti.naiveHeight β₀
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hA₁_gt1 : 1 < A₁ := by
    have h1 : (1 : ℝ) < Real.exp C_pow := Real.one_lt_exp_iff.mpr hCw_pos
    have h2 : 1 ≤ TauCeti.naiveHeight β₀ := TauCeti.one_le_naiveHeight β₀
    have h12 : 1 < (p : ℝ) * Real.exp C_pow := one_lt_mul hp1.le h1
    exact lt_of_lt_of_le h12 (le_mul_of_one_le_right (by positivity) h2)
  have hlogA₁_pos : 0 < Real.log A₁ := Real.log_pos hA₁_gt1
  let K₁ : ℝ := 2 * C_sum + 3 * C_prod * r + 2 * Real.log A₁ * r ^ 2 + r ^ 2
  have hK₁_pos : 0 < K₁ := by positivity
  let M : ℕ → ℕ := fun n ↦
    max (deltaBase (p := p) ρ S P n) (Nat.ceil (Real.log (xSeq (p := p) ρ S P n)) + 1)
  have hM_pos : ∀ n, 1 ≤ M n :=
    fun n ↦ le_max_of_le_left (one_le_deltaBase hP0 hP_ne hP_deg ρ S n)
  have hγ_height : ∀ n ≥ j₀,
      TauCeti.naiveHeight (γ n) ≤ Real.exp (K₁ * (n + 1 : ℝ) * M n) := by
    intro n hn
    have hterm_h : ∀ k ≤ n,
        TauCeti.naiveHeight (term k) ≤
          Real.exp (C_prod * 3) * (A₁ ^ deltaSeq (p := p) ρ S P b n *
            xSeq (p := p) ρ S P n) ^ r := by
      intro k hk
      let z : Fin 3 → ℂ_[p] :=
        ![(p : ℂ_[p]) ^ deltaSeq (p := p) ρ S P b k,
          β₀ ^ ωSeq P k, Polynomial.aeval β₀ (QSeq P k)]
      have hz_K : ∀ i : Fin 3, z i ∈ K := fun i ↦ by
        fin_cases i
        · change (p : ℂ_[p]) ^ deltaSeq (p := p) ρ S P b k ∈ K
          exact K.pow_mem (K.natCast_mem p) (deltaSeq (p := p) ρ S P b k)
        · change β₀ ^ ωSeq P k ∈ K
          exact K.pow_mem hβ₀_K (ωSeq P k)
        · change Polynomial.aeval β₀ (QSeq P k) ∈ K
          exact hQ_K k
      have hz_alg : ∀ i, IsAlgebraic ℚ (z i) := fun i ↦ (hK_prop (z i) (hz_K i)).1
      have hz_deg : ∀ i, (minpoly ℚ (z i)).natDegree ≤ r := fun i ↦ (hK_prop (z i) (hz_K i)).2
      have hprod_eq : ∏ i : Fin 3, z i = term k := by
        simp [Fin.prod_univ_three, z, term, mul_assoc]
      have hterm_alg := hK_prop (term k) (hterm_K k)
      have hbnd := hprod_bnd 3 z hz_alg hz_deg (hprod_eq.symm ▸ hterm_alg.2)
      rw [hprod_eq] at hbnd
      have hδkn : deltaSeq (p := p) ρ S P b k ≤ deltaSeq (p := p) ρ S P b n :=
        deltaSeq_monotone hP0 hP_ne hP_deg ρ S b hk
      have hp_h : TauCeti.naiveHeight (z 0) ≤ (p : ℝ) ^ deltaSeq (p := p) ρ S P b n := by
        have hcast : z 0 = (((p ^ deltaSeq (p := p) ρ S P b k : ℕ) : ℤ) : ℂ_[p]) := by
          simp [z]
        rw [hcast, TauCeti.naiveHeight_intCast]
        have h1pow : (1 : ℝ) ≤ (p : ℝ) ^ deltaSeq (p := p) ρ S P b k :=
          one_le_pow₀ hp1.le
        have habs : |(((p ^ deltaSeq (p := p) ρ S P b k : ℕ) : ℤ) : ℝ)| =
            (p : ℝ) ^ deltaSeq (p := p) ρ S P b k := by
          have hcast_eq : (((p ^ deltaSeq (p := p) ρ S P b k : ℕ) : ℤ) : ℝ) =
              (p : ℝ) ^ deltaSeq (p := p) ρ S P b k := by
            push_cast
            rfl
          rw [hcast_eq]
          exact abs_of_nonneg (by positivity)
        rw [habs, max_eq_left h1pow]
        exact pow_le_pow_right₀ hp1.le hδkn
      have hβ_h : TauCeti.naiveHeight (z 1) ≤
          (Real.exp C_pow * TauCeti.naiveHeight β₀) ^ deltaSeq (p := p) ρ S P b n := by
        have hω_pos : 1 ≤ ωSeq P k := (Nat.succ_pos k).trans_le (succ_le_ωSeq hP0 hP_ne hP_deg k)
        have hω_le_δ : ωSeq P k ≤ deltaSeq (p := p) ρ S P b n :=
          (ωSeq_le_deltaBase hP0 hP_ne hP_deg ρ S k).trans
            ((deltaBase_le_deltaSeq ρ S P b k).trans hδkn)
        have hpb := hpow_bnd β₀ hβ₀_alg rfl (ωSeq P k) hω_pos
        have hexp_eq : Real.exp (C_pow * ωSeq P k) = (Real.exp C_pow) ^ ωSeq P k := by
          rw [mul_comm, Real.exp_nat_mul]
        have h1_base : 1 ≤ Real.exp C_pow * TauCeti.naiveHeight β₀ :=
          one_le_mul_of_one_le_of_one_le (Real.one_le_exp hCw_pos.le)
            (TauCeti.one_le_naiveHeight β₀)
        calc TauCeti.naiveHeight (z 1)
            ≤ Real.exp (C_pow * ωSeq P k) * TauCeti.naiveHeight β₀ ^ ωSeq P k := hpb
          _ = (Real.exp C_pow * TauCeti.naiveHeight β₀) ^ ωSeq P k := by
              rw [hexp_eq, ← mul_pow]
          _ ≤ (Real.exp C_pow * TauCeti.naiveHeight β₀) ^ deltaSeq (p := p) ρ S P b n :=
              pow_le_pow_right₀ h1_base hω_le_δ
      have hQ_h : TauCeti.naiveHeight (z 2) ≤ xSeq (p := p) ρ S P n := by
        have := naiveHeight_aeval_betaSeq_le_xSeq (p := p) ρ S P hn hk
        simpa [z, hj₀] using this
      have hprod_z : ∏ i : Fin 3, TauCeti.naiveHeight (z i) ≤
          A₁ ^ deltaSeq (p := p) ρ S P b n * xSeq (p := p) ρ S P n := by
        rw [Fin.prod_univ_three]
        have hmul1 : TauCeti.naiveHeight (z 0) * TauCeti.naiveHeight (z 1) ≤
            (p : ℝ) ^ deltaSeq (p := p) ρ S P b n *
              (Real.exp C_pow * TauCeti.naiveHeight β₀) ^ deltaSeq (p := p) ρ S P b n :=
          mul_le_mul hp_h hβ_h (zero_le_one.trans (TauCeti.one_le_naiveHeight _)) (by positivity)
        have hH_nn : 0 ≤ (p : ℝ) ^ deltaSeq (p := p) ρ S P b n *
            (Real.exp C_pow * TauCeti.naiveHeight β₀) ^ deltaSeq (p := p) ρ S P b n :=
          mul_nonneg (by positivity) (pow_nonneg
            (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (TauCeti.one_le_naiveHeight _))) _)
        have hmul2 : TauCeti.naiveHeight (z 0) * TauCeti.naiveHeight (z 1) *
              TauCeti.naiveHeight (z 2) ≤
            ((p : ℝ) ^ deltaSeq (p := p) ρ S P b n *
              (Real.exp C_pow * TauCeti.naiveHeight β₀) ^ deltaSeq (p := p) ρ S P b n) *
              xSeq (p := p) ρ S P n :=
          mul_le_mul hmul1 hQ_h (zero_le_one.trans (TauCeti.one_le_naiveHeight _)) hH_nn
        simpa [A₁, mul_pow, mul_assoc] using hmul2
      calc TauCeti.naiveHeight (term k)
          ≤ Real.exp (C_prod * (3 : ℕ)) * (∏ i : Fin 3, TauCeti.naiveHeight (z i)) ^ r := hbnd
        _ ≤ Real.exp (C_prod * 3) * (A₁ ^ deltaSeq (p := p) ρ S P b n *
              xSeq (p := p) ρ S P n) ^ r := by
            push_cast
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (TauCeti.one_le_naiveHeight _))
              hprod_z r) (by positivity)
    let y : Fin (n + 2) → ℂ_[p] := Fin.cons 1 fun k : Fin (n + 1) ↦ term k.1
    have hy_K : ∀ i : Fin (n + 2), y i ∈ K := fun i ↦ by
      refine Fin.cases K.one_mem (fun k ↦ hterm_K k.1) i
    have hy_alg : ∀ i, IsAlgebraic ℚ (y i) := fun i ↦ (hK_prop (y i) (hy_K i)).1
    have hy_deg : ∀ i, (minpoly ℚ (y i)).natDegree ≤ r := fun i ↦ (hK_prop (y i) (hy_K i)).2
    have hsum_eq : ∑ i : Fin (n + 2), y i = γ n := by
      rw [Fin.sum_univ_succ]
      simp [y, γ, Fin.sum_univ_eq_sum_range]
    have hγ_alg := hK_prop (γ n) (hγ_K n)
    have hsb := hsum_bnd (n + 2) y hy_alg hy_deg (hsum_eq.symm ▸ hγ_alg.2)
    rw [hsum_eq] at hsb
    have hprod_y : ∏ i : Fin (n + 2), TauCeti.naiveHeight (y i) ≤
        (Real.exp (C_prod * 3) * (A₁ ^ deltaSeq (p := p) ρ S P b n *
          xSeq (p := p) ρ S P n) ^ r) ^ (n + 1) := by
      rw [Fin.prod_univ_succ]
      have hy0 : TauCeti.naiveHeight (y 0) = 1 := by simp [y]
      rw [hy0, one_mul]
      calc ∏ k : Fin (n + 1), TauCeti.naiveHeight (term k.1)
          ≤ ∏ _ : Fin (n + 1),
              (Real.exp (C_prod * 3) * (A₁ ^ deltaSeq (p := p) ρ S P b n *
                xSeq (p := p) ρ S P n) ^ r) :=
            Finset.prod_le_prod₀ (fun k _ ↦ zero_le_one.trans (TauCeti.one_le_naiveHeight _))
              (fun k _ ↦ hterm_h k.1 (Nat.lt_succ_iff.mp k.2))
        _ = (Real.exp (C_prod * 3) * (A₁ ^ deltaSeq (p := p) ρ S P b n *
              xSeq (p := p) ρ S P n) ^ r) ^ (n + 1) := by simp
    have hx_exp : xSeq (p := p) ρ S P n ≤ Real.exp (M n) := by
      have hx1 : 1 ≤ xSeq (p := p) ρ S P n := one_le_xSeq ρ S P n
      have hceil : Real.log (xSeq (p := p) ρ S P n) ≤ M n := by
        have h1 := Nat.le_ceil (Real.log (xSeq (p := p) ρ S P n))
        have h2 : Nat.ceil (Real.log (xSeq (p := p) ρ S P n)) + 1 ≤ M n := le_max_right _ _
        have h1' : Real.log (xSeq (p := p) ρ S P n) ≤
            (Nat.ceil (Real.log (xSeq (p := p) ρ S P n)) : ℝ) := h1
        have h2' : (Nat.ceil (Real.log (xSeq (p := p) ρ S P n)) : ℝ) + 1 ≤ (M n : ℝ) := by
          exact_mod_cast h2
        linarith
      calc xSeq (p := p) ρ S P n = Real.exp (Real.log (xSeq (p := p) ρ S P n)) :=
            (Real.exp_log (zero_lt_one.trans_le hx1)).symm
        _ ≤ Real.exp (M n) := Real.exp_le_exp.mpr hceil
    have hδ_le_2M : (deltaSeq (p := p) ρ S P b n : ℝ) ≤ 2 * (M n : ℝ) := by
      have h2 := deltaSeq_le_two_mul_deltaBase hP0 hP_ne hP_deg ρ S b n
      have h3 : deltaBase (p := p) ρ S P n ≤ M n := le_max_left _ _
      exact_mod_cast h2.trans (Nat.mul_le_mul_left 2 h3)
    have hn2_le : (n + 2 : ℝ) ≤ 2 * (n + 1 : ℝ) * (M n : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (M n : ℝ) := by exact_mod_cast hM_pos n
      have hn1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hA₁_exp : A₁ ^ (r * (r * (n + 1)) * deltaSeq (p := p) ρ S P b n) ≤
        Real.exp (2 * Real.log A₁ * r ^ 2 * (n + 1 : ℝ) * M n) := by
      have hpow_eq : A₁ ^ (r * (r * (n + 1)) * deltaSeq (p := p) ρ S P b n) =
          Real.exp (Real.log A₁ *
            (r * (r * (n + 1)) * deltaSeq (p := p) ρ S P b n : ℕ)) := by
        rw [mul_comm (Real.log A₁), Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hA₁_gt1)]
      rw [hpow_eq]
      apply Real.exp_le_exp.mpr
      push_cast
      have hnonneg : 0 ≤ Real.log A₁ * ((r : ℝ) * ((r : ℝ) * ((n : ℝ) + 1))) := by positivity
      calc Real.log A₁ *
              ((r : ℝ) * ((r : ℝ) * ((n : ℝ) + 1)) * (deltaSeq (p := p) ρ S P b n : ℝ))
          = (Real.log A₁ * ((r : ℝ) * ((r : ℝ) * ((n : ℝ) + 1)))) *
              (deltaSeq (p := p) ρ S P b n : ℝ) := by ring
        _ ≤ (Real.log A₁ * ((r : ℝ) * ((r : ℝ) * ((n : ℝ) + 1)))) * (2 * (M n : ℝ)) :=
            mul_le_mul_of_nonneg_left hδ_le_2M hnonneg
        _ = 2 * Real.log A₁ * r ^ 2 * (n + 1 : ℝ) * M n := by ring
    have hM1_r : (1 : ℝ) ≤ M n := by exact_mod_cast hM_pos n
    calc TauCeti.naiveHeight (γ n)
        ≤ Real.exp (C_sum * ((n + 2 : ℕ) : ℝ)) *
            (∏ i : Fin (n + 2), TauCeti.naiveHeight (y i)) ^ r := hsb
      _ ≤ Real.exp (C_sum * (n + 2 : ℝ)) *
            ((Real.exp (C_prod * 3) *
              (A₁ ^ deltaSeq (p := p) ρ S P b n * xSeq (p := p) ρ S P n) ^ r) ^
                (n + 1)) ^ r := by
          push_cast
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hprod_y r) (by positivity)
          exact Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (TauCeti.one_le_naiveHeight _)
      _ = Real.exp (C_sum * (n + 2 : ℝ)) *
            (Real.exp (C_prod * 3) ^ (r * (n + 1)) *
              A₁ ^ (r * (r * (n + 1)) * deltaSeq (p := p) ρ S P b n) *
              xSeq (p := p) ρ S P n ^ (r * (r * (n + 1)))) := by
          simp only [mul_pow, ← pow_mul]
          ring
      _ ≤ Real.exp (C_sum * (2 * (n + 1 : ℝ) * M n)) *
            (Real.exp (C_prod * 3 * ((r * (n + 1) : ℕ) : ℝ) * M n) *
              Real.exp (2 * Real.log A₁ * r ^ 2 * (n + 1 : ℝ) * M n) *
              Real.exp ((M n : ℝ) * ((r * (r * (n + 1)) : ℕ) : ℝ))) := by
          have hx_pow : xSeq (p := p) ρ S P n ^ (r * (r * (n + 1))) ≤
              Real.exp ((M n : ℝ) * ((r * (r * (n + 1)) : ℕ) : ℝ)) := by
            calc xSeq (p := p) ρ S P n ^ (r * (r * (n + 1)))
                ≤ (Real.exp (M n)) ^ (r * (r * (n + 1))) :=
                  pow_le_pow_left₀ (zero_le_one.trans (one_le_xSeq ρ S P n)) hx_exp _
              _ = Real.exp (((r * (r * (n + 1)) : ℕ) : ℝ) * M n) :=
                  (Real.exp_nat_mul _ _).symm
              _ = Real.exp ((M n : ℝ) * ((r * (r * (n + 1)) : ℕ) : ℝ)) := by ring_nf
          have hCp_pow : Real.exp (C_prod * 3) ^ (r * (n + 1)) ≤
              Real.exp (C_prod * 3 * ((r * (n + 1) : ℕ) : ℝ) * M n) := by
            rw [← Real.exp_nat_mul]
            apply Real.exp_le_exp.mpr
            have hnn : 0 ≤ C_prod * 3 * ((r * (n + 1) : ℕ) : ℝ) := by positivity
            calc ((r * (n + 1) : ℕ) : ℝ) * (C_prod * 3)
                = C_prod * 3 * ((r * (n + 1) : ℕ) : ℝ) * 1 := by ring
              _ ≤ C_prod * 3 * ((r * (n + 1) : ℕ) : ℝ) * M n :=
                  mul_le_mul_of_nonneg_left hM1_r hnn
          have hx_nn : 0 ≤ xSeq (p := p) ρ S P n := zero_le_one.trans (one_le_xSeq ρ S P n)
          have hA₁_nn : 0 ≤ A₁ := (zero_lt_one.trans hA₁_gt1).le
          have h1 : Real.exp (C_prod * 3) ^ (r * (n + 1)) *
                A₁ ^ (r * (r * (n + 1)) * deltaSeq (p := p) ρ S P b n) *
                xSeq (p := p) ρ S P n ^ (r * (r * (n + 1))) ≤
              Real.exp (C_prod * 3 * ((r * (n + 1) : ℕ) : ℝ) * M n) *
                Real.exp (2 * Real.log A₁ * r ^ 2 * (n + 1 : ℝ) * M n) *
                Real.exp ((M n : ℝ) * ((r * (r * (n + 1)) : ℕ) : ℝ)) :=
            mul_le_mul
              (mul_le_mul hCp_pow hA₁_exp (pow_nonneg hA₁_nn _) (Real.exp_pos _).le)
              hx_pow (pow_nonneg hx_nn _)
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          have h1_nn : 0 ≤ Real.exp (C_prod * 3) ^ (r * (n + 1)) *
                A₁ ^ (r * (r * (n + 1)) * deltaSeq (p := p) ρ S P b n) *
                xSeq (p := p) ρ S P n ^ (r * (r * (n + 1))) :=
            mul_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (pow_nonneg hA₁_nn _))
              (pow_nonneg hx_nn _)
          exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn2_le hCs_pos.le))
            h1 h1_nn (Real.exp_pos _).le
      _ = Real.exp (K₁ * (n + 1 : ℝ) * M n) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          dsimp [K₁]
          ring
  let R : ℝ := max ‖β₀‖ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR2_pos : 0 < R ^ 2 := by positivity
  have hpinv_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hR2_pos) hpinv_lt
  have hstep_R : ((p : ℝ)⁻¹) ^ (2 ^ K₀) * R ^ 2 ≤ 1 := by
    have hpow : K₀ ≤ 2 ^ K₀ := (Nat.lt_two_pow_self (n := K₀)).le
    have h1 : ((p : ℝ)⁻¹) ^ (2 ^ K₀) ≤ ((p : ℝ)⁻¹) ^ K₀ :=
      pow_le_pow_of_le_one hpinv_pos.le hpinv_lt.le hpow
    calc ((p : ℝ)⁻¹) ^ (2 ^ K₀) * R ^ 2
        ≤ ((p : ℝ)⁻¹) ^ K₀ * R ^ 2 := mul_le_mul_of_nonneg_right h1 hR2_pos.le
      _ ≤ (R ^ 2)⁻¹ * R ^ 2 := mul_le_mul_of_nonneg_right hK₀.le hR2_pos.le
      _ = 1 := inv_mul_cancel₀ hR2_pos.ne'
  let u : ℕ → ℝ := fun k ↦ ((p : ℝ)⁻¹) ^ deltaSeq (p := p) ρ S P b k * R ^ (2 * ωSeq P k)
  have hterm_norm : ∀ k, ‖term k‖ ≤ u k := fun k ↦ by
    have h1 : ‖β₀ ^ ωSeq P k * Polynomial.aeval β₀ (QSeq P k)‖ ≤ R ^ (2 * ωSeq P k) := by
      have hpa := norm_pow_mul_aeval_QSeq_le hP0 k β₀
      rcases le_total ‖β₀‖ 1 with hb1 | hb1
      · have hmax : max (‖β₀‖ ^ (2 * ωSeq P k)) 1 = 1 :=
          max_eq_right (pow_le_one₀ (norm_nonneg _) hb1)
        exact (hpa.trans_eq hmax).trans (one_le_pow₀ hR1)
      · have hmax : max (‖β₀‖ ^ (2 * ωSeq P k)) 1 = ‖β₀‖ ^ (2 * ωSeq P k) :=
          max_eq_left (one_le_pow₀ hb1)
        exact (hpa.trans_eq hmax).trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
    rw [show term k = (p : ℂ_[p]) ^ deltaSeq (p := p) ρ S P b k *
        (β₀ ^ ωSeq P k * Polynomial.aeval β₀ (QSeq P k)) by simp [term, mul_assoc],
      norm_mul, norm_pow, PadicComplex.norm_p]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hu_anti : ∀ k ≥ K₀, u (k + 1) ≤ u k := fun k hk ↦ by
    have hgap := deltaSeq_step_gap hP0 hP_ne hP_deg ρ S b k
    have hp_gap : ((p : ℝ)⁻¹) ^ deltaSeq (p := p) ρ S P b (k + 1) ≤
        ((p : ℝ)⁻¹) ^ deltaSeq (p := p) ρ S P b k *
          (((p : ℝ)⁻¹) ^ (2 ^ K₀)) ^ ωSeq P (k + 1) := by
      have hexp : deltaSeq (p := p) ρ S P b k + 2 ^ K₀ * ωSeq P (k + 1) ≤
          deltaSeq (p := p) ρ S P b (k + 1) := by
        have h2pow : 2 ^ K₀ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        calc deltaSeq (p := p) ρ S P b k + 2 ^ K₀ * ωSeq P (k + 1)
            ≤ deltaSeq (p := p) ρ S P b k + 2 ^ (k + 1) * ωSeq P (k + 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ h2pow) _
          _ ≤ deltaSeq (p := p) ρ S P b (k + 1) := hgap
      calc ((p : ℝ)⁻¹) ^ deltaSeq (p := p) ρ S P b (k + 1)
          ≤ ((p : ℝ)⁻¹) ^ (deltaSeq (p := p) ρ S P b k + 2 ^ K₀ * ωSeq P (k + 1)) :=
            pow_le_pow_of_le_one hpinv_pos.le hpinv_lt.le hexp
        _ = ((p : ℝ)⁻¹) ^ deltaSeq (p := p) ρ S P b k *
              (((p : ℝ)⁻¹) ^ (2 ^ K₀)) ^ ωSeq P (k + 1) := by
            rw [pow_add, pow_mul]
    have hR_le : R ^ (2 * ωSeq P (k + 1)) ≤ R ^ (2 * ωSeq P k) * (R ^ 2) ^ ωSeq P (k + 1) := by
      have h1 : 1 ≤ R ^ (2 * ωSeq P k) := one_le_pow₀ hR1
      calc R ^ (2 * ωSeq P (k + 1)) = 1 * (R ^ 2) ^ ωSeq P (k + 1) := by rw [one_mul, pow_mul]
        _ ≤ R ^ (2 * ωSeq P k) * (R ^ 2) ^ ωSeq P (k + 1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
    calc u (k + 1)
        ≤ (((p : ℝ)⁻¹) ^ deltaSeq (p := p) ρ S P b k *
            (((p : ℝ)⁻¹) ^ (2 ^ K₀)) ^ ωSeq P (k + 1)) *
            (R ^ (2 * ωSeq P k) * (R ^ 2) ^ ωSeq P (k + 1)) :=
          mul_le_mul hp_gap hR_le (by positivity) (by positivity)
      _ = u k * (((p : ℝ)⁻¹) ^ (2 ^ K₀) * R ^ 2) ^ ωSeq P (k + 1) := by
          dsimp [u]; rw [mul_pow]; ring
      _ ≤ u k * 1 ^ ωSeq P (k + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep_R _) (by positivity)
      _ = u k := by simp
  have hu_ge : ∀ n ≥ K₀, ∀ k ≥ n + 1, u k ≤ u (n + 1) := by
    intro n hn k hk
    induction hk with
    | refl => exact le_rfl
    | step hkm ih => exact (hu_anti _ (hn.trans (Nat.le_trans (Nat.le_succ n) hkm))).trans ih
  have htail_norm : ∀ n ≥ K₀, ‖ξ - γ n‖ ≤ u (n + 1) := by
    intro n hn
    have hsum := hf_ent.hasSum_evalAt β₀
    have htend : Filter.Tendsto (fun M ↦ ∑ j ∈ Finset.range M, f.coeff j * β₀ ^ j)
        Filter.atTop (𝓝 ξ) := by
      simpa [smul_eq_mul, ξ] using hsum.tendsto_sum_nat
    have hsub : Filter.Tendsto (fun m ↦ ωSeq P (n + m) + NSeq P (n + m) + 1)
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun m : ℕ ↦ ?_) Filter.tendsto_id
      have := succ_le_ωSeq (P := P) hP0 hP_ne hP_deg (n + m)
      change m ≤ ωSeq P (n + m) + NSeq P (n + m) + 1
      omega
    have htend_γ : Filter.Tendsto (fun m ↦ γ (n + m)) Filter.atTop (𝓝 ξ) := by
      have hcomp := htend.comp hsub
      refine hcomp.congr fun m ↦ ?_
      exact blockSeries_partial_sum hP0 hP_ne hP_deg _ β₀ (n + m)
    have htend_diff : Filter.Tendsto (fun m ↦ ‖γ (n + m) - γ n‖) Filter.atTop (𝓝 ‖ξ - γ n‖) :=
      (htend_γ.sub tendsto_const_nhds).norm
    refine le_of_tendsto htend_diff (Filter.Eventually.of_forall fun m ↦ ?_)
    have hdiff_eq : γ (n + m) - γ n =
        ∑ k ∈ Finset.Ico (n + 1) (n + m + 1), term k := by
      simp only [γ, add_sub_add_left_eq_sub]
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : n + 1 ≤ n + m + 1), add_sub_cancel_left]
    rw [hdiff_eq]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    exact (hterm_norm k).trans (hu_ge n hn k hk.1)
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp1
  let B₀ : ℝ := (|Real.log c| + l * K₁ + 2 * Real.log R) / Real.log p
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt B₀
  obtain ⟨n, hn_ge, hn_ne⟩ := hγ_inf (max j₀ (max K₀ N₁))
  have hnj₀ : j₀ ≤ n := (le_max_left _ _).trans hn_ge
  have hnK₀ : K₀ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn_ge)
  have hnN₁ : N₁ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn_ge)
  have hliou_n : c * (TauCeti.naiveHeight (γ n) ^ l)⁻¹ ≤ ‖ξ - γ n‖ :=
    hliou (γ n) (hK_prop (γ n) (hγ_K n)).1 (hK_prop (γ n) (hγ_K n)).2 hn_ne
  have hlow : c * Real.exp (-(l * K₁ * (n + 1 : ℝ) * M n)) ≤ u (n + 1) := by
    have hH_pos : 0 < TauCeti.naiveHeight (γ n) :=
      zero_lt_one.trans_le (TauCeti.one_le_naiveHeight _)
    have hpow_le : TauCeti.naiveHeight (γ n) ^ l ≤ Real.exp (l * K₁ * (n + 1 : ℝ) * M n) := by
      calc TauCeti.naiveHeight (γ n) ^ l
          ≤ (Real.exp (K₁ * (n + 1 : ℝ) * M n)) ^ l :=
            pow_le_pow_left₀ hH_pos.le (hγ_height n hnj₀) l
        _ = Real.exp (l * K₁ * (n + 1 : ℝ) * M n) := by
            rw [← Real.exp_nat_mul]; ring_nf
    have hinv_le :
        Real.exp (-(l * K₁ * (n + 1 : ℝ) * M n)) ≤ (TauCeti.naiveHeight (γ n) ^ l)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (pow_pos hH_pos l) hpow_le
    calc c * Real.exp (-(l * K₁ * (n + 1 : ℝ) * M n))
        ≤ c * (TauCeti.naiveHeight (γ n) ^ l)⁻¹ := mul_le_mul_of_nonneg_left hinv_le hc_pos.le
      _ ≤ ‖ξ - γ n‖ := hliou_n
      _ ≤ u (n + 1) := htail_norm n hnK₀
  have hlog_cmp := Real.log_le_log (mul_pos hc_pos (Real.exp_pos _)) hlow
  have hlog_lhs : Real.log (c * Real.exp (-(l * K₁ * (n + 1 : ℝ) * M n))) =
      Real.log c - l * K₁ * (n + 1 : ℝ) * M n := by
    rw [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hlog_rhs : Real.log (u (n + 1)) =
      -(deltaSeq (p := p) ρ S P b (n + 1) : ℝ) * Real.log p +
        2 * (ωSeq P (n + 1) : ℝ) * Real.log R := by
    dsimp [u]
    have hpow_p : ((p : ℝ)⁻¹) ^ deltaSeq (p := p) ρ S P b (n + 1) ≠ 0 := by positivity
    have hpow_R : R ^ (2 * ωSeq P (n + 1)) ≠ 0 := by positivity
    rw [Real.log_mul hpow_p hpow_R, Real.log_pow, Real.log_inv, Real.log_pow]
    push_cast
    ring
  rw [hlog_lhs, hlog_rhs] at hlog_cmp
  have hω_ge_n1 : (n + 1 : ℝ) ≤ ωSeq P (n + 1) := by
    have := succ_le_ωSeq (P := P) hP0 hP_ne hP_deg (n + 1)
    exact_mod_cast (by omega : n + 1 ≤ ωSeq P (n + 1))
  have hM1 : (1 : ℝ) ≤ M n := by exact_mod_cast hM_pos n
  have hωM_pos : 0 < (ωSeq P (n + 1) : ℝ) * (M n : ℝ) :=
    mul_pos (by linarith) (by linarith)
  have hωM_ge1 : 1 ≤ (ωSeq P (n + 1) : ℝ) * (M n : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by linarith) hM1
  have hδ_lower : (2 ^ (n + 1) : ℝ) * (ωSeq P (n + 1) : ℝ) * (M n : ℝ) ≤
      (deltaSeq (p := p) ρ S P b (n + 1) : ℝ) := by
    have h4 : 4 ≤ ωSeq P (n + 1) := four_le_ωSeq_succ hP0 hP_ne hP_deg n
    have hpow_4 : 2 ^ (n + 1) ≤ ωSeq P (n + 1) ^ (n + 1) := by
      calc 2 ^ (n + 1) ≤ 4 ^ (n + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ ωSeq P (n + 1) ^ (n + 1) := Nat.pow_le_pow_left h4 _
    have hnat : 2 ^ (n + 1) * ωSeq P (n + 1) * M n ≤ deltaSeq (p := p) ρ S P b (n + 1) := by
      calc 2 ^ (n + 1) * ωSeq P (n + 1) * M n
          ≤ ωSeq P (n + 1) ^ (n + 1) * ωSeq P (n + 1) * M n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow_4)
        _ = ωSeq P (n + 1) ^ (n + 2) * M n := by rw [← pow_succ]
        _ = deltaBase (p := p) ρ S P (n + 1) := rfl
        _ ≤ deltaSeq (p := p) ρ S P b (n + 1) := deltaBase_le_deltaSeq ρ S P b (n + 1)
    exact_mod_cast hnat
  have hmain : Real.log p * (2 ^ (n + 1) : ℝ) * ((ωSeq P (n + 1) : ℝ) * M n) ≤
      (|Real.log c| + l * K₁ + 2 * Real.log R) * ((ωSeq P (n + 1) : ℝ) * M n) := by
    have h1 : Real.log p * (2 ^ (n + 1) : ℝ) * ((ωSeq P (n + 1) : ℝ) * M n) ≤
        (deltaSeq (p := p) ρ S P b (n + 1) : ℝ) * Real.log p := by
      calc Real.log p * (2 ^ (n + 1) : ℝ) * ((ωSeq P (n + 1) : ℝ) * M n)
          = ((2 ^ (n + 1) : ℝ) * (ωSeq P (n + 1) : ℝ) * M n) * Real.log p := by ring
        _ ≤ (deltaSeq (p := p) ρ S P b (n + 1) : ℝ) * Real.log p :=
            mul_le_mul_of_nonneg_right hδ_lower hlogp_pos.le
    have h2 : -Real.log c ≤ |Real.log c| * ((ωSeq P (n + 1) : ℝ) * M n) := by
      calc -Real.log c ≤ |Real.log c| := neg_le_abs _
        _ = |Real.log c| * 1 := (mul_one _).symm
        _ ≤ |Real.log c| * ((ωSeq P (n + 1) : ℝ) * M n) :=
            mul_le_mul_of_nonneg_left hωM_ge1 (abs_nonneg _)
    have h3 : (l : ℝ) * K₁ * (n + 1 : ℝ) * M n ≤
        (l : ℝ) * K₁ * ((ωSeq P (n + 1) : ℝ) * M n) := by
      have hnn : 0 ≤ (l : ℝ) * K₁ := by positivity
      calc (l : ℝ) * K₁ * (n + 1 : ℝ) * M n
          = (l : ℝ) * K₁ * ((n + 1 : ℝ) * M n) := by ring
        _ ≤ (l : ℝ) * K₁ * ((ωSeq P (n + 1) : ℝ) * M n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hω_ge_n1 (by positivity)) hnn
    have h4 : 2 * (ωSeq P (n + 1) : ℝ) * Real.log R ≤
        2 * Real.log R * ((ωSeq P (n + 1) : ℝ) * M n) := by
      have hlogR_nn : 0 ≤ 2 * Real.log R := by
        exact mul_nonneg (by norm_num) (Real.log_nonneg hR1)
      calc 2 * (ωSeq P (n + 1) : ℝ) * Real.log R
          = 2 * Real.log R * (ωSeq P (n + 1) : ℝ) * 1 := by ring
        _ ≤ 2 * Real.log R * (ωSeq P (n + 1) : ℝ) * M n :=
            mul_le_mul_of_nonneg_left hM1 (mul_nonneg hlogR_nn (by positivity))
        _ = 2 * Real.log R * ((ωSeq P (n + 1) : ℝ) * M n) := by ring
    linarith
  have hmul_cancel : Real.log p * (2 ^ (n + 1) : ℝ) ≤ |Real.log c| + l * K₁ + 2 * Real.log R :=
    le_of_mul_le_mul_right (by linarith) hωM_pos
  have h2pow_gt : B₀ < (2 ^ (n + 1) : ℝ) := by
    have hn_lt : (n : ℝ) < (2 ^ (n + 1) : ℝ) := by
      exact_mod_cast (Nat.lt_succ_self n).trans_le (Nat.lt_two_pow_self (n := n + 1)).le
    have hN₁n : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₁
    linarith
  have hcontr : |Real.log c| + l * K₁ + 2 * Real.log R < Real.log p * (2 ^ (n + 1) : ℝ) := by
    calc |Real.log c| + l * K₁ + 2 * Real.log R
        = Real.log p * B₀ := by dsimp [B₀]; field_simp
      _ < Real.log p * (2 ^ (n + 1) : ℝ) := mul_lt_mul_of_pos_left h2pow_gt hlogp_pos
  linarith

/-- Remark 2 (`main.tex:460-462`): a `p`-adic entire power series over `ℂ_[p]` with only
finitely many zeros is a polynomial. -/
theorem isEntire_exists_polynomial_of_finite_zeros {h : PowerSeries ℂ_[p]} (hh : h.IsEntire)
    (hfin : {z : ℂ_[p] | h.evalAt z = 0}.Finite) :
    ∃ P : Polynomial ℂ_[p], h = (P : PowerSeries ℂ_[p]) :=
  hh.exists_polynomial_eq_of_finite hfin

private noncomputable def toBivariatePoly :
    MvPolynomial (Fin 2) ℂ_[p] →ₐ[ℂ_[p]] Polynomial (Polynomial ℂ_[p]) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def fromBivariatePoly :
    Polynomial (Polynomial ℂ_[p]) →+* MvPolynomial (Fin 2) ℂ_[p] :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private lemma fromBivariatePoly_toBivariatePoly (P : MvPolynomial (Fin 2) ℂ_[p]) :
    fromBivariatePoly (p := p) (toBivariatePoly (p := p) P) = P := by
  have hcomp :
      (fromBivariatePoly (p := p)).comp (toBivariatePoly (p := p)).toRingHom =
        RingHom.id (MvPolynomial (Fin 2) ℂ_[p]) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · simp [toBivariatePoly, fromBivariatePoly]
    · fin_cases i <;> simp [toBivariatePoly, fromBivariatePoly]
  exact RingHom.congr_fun hcomp P

private lemma eval_fromBivariatePoly_zero (f : Polynomial (Polynomial ℂ_[p])) (z : ℂ_[p]) :
    MvPolynomial.eval ![z, 0] (fromBivariatePoly (p := p) f) = (f.coeff 0).eval z := by
  change (MvPolynomial.eval ![z, 0])
      (f.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)) =
    (f.coeff 0).eval z
  rw [Polynomial.hom_eval₂]
  simp only [MvPolynomial.eval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Polynomial.eval₂_at_zero, RingHom.comp_apply]
  change (MvPolynomial.eval ![z, 0])
      ((f.coeff 0).eval₂ MvPolynomial.C (MvPolynomial.X 0)) = (f.coeff 0).eval z
  have hC : (MvPolynomial.eval ![z, 0]).comp MvPolynomial.C = RingHom.id ℂ_[p] :=
    RingHom.ext fun c ↦ by simp
  rw [Polynomial.hom_eval₂, hC, MvPolynomial.eval_X, Matrix.cons_val_zero, Polynomial.eval₂_id]

/-- Remark 2 (`main.tex:460-462`): a `p`-adic entire power series `h` over `ℂ_[p]` fails to be
transcendental analytic (i.e., is algebraic over `ℂ_[p][z]`) if and only if it is a
polynomial. -/
theorem isEntire_not_isTranscendentalAnalytic_iff_exists_polynomial
    {h : PowerSeries ℂ_[p]} (hh : h.IsEntire) :
    ¬isTranscendentalAnalytic h ↔ ∃ Q : Polynomial ℂ_[p], h = (Q : PowerSeries ℂ_[p]) := by
  constructor
  · intro hnot
    by_cases hh0 : h = 0
    · exact ⟨0, by simp [hh0]⟩
    rw [isTranscendentalAnalytic_def, not_forall] at hnot
    obtain ⟨P, hP⟩ := hnot
    rw [not_imp] at hP
    obtain ⟨hPz, hP_ne⟩ := hP
    have hrad : h.radius = ⊤ := PowerSeries.radius_eq_top_iff.mpr hh
    have hrad_pos : 0 < h.radius := hrad.symm ▸ WithTop.top_pos
    have hP_aeval : MvPolynomial.aeval ![PowerSeries.X, h] P = 0 :=
      (aeval_eq_zero_iff_forall_eval_eq_zero hrad_pos P).mpr hPz
    let R : Polynomial (Polynomial ℂ_[p]) := toBivariatePoly (p := p) P
    have hR_ne : R ≠ 0 := by
      intro h0
      apply hP_ne
      rw [← fromBivariatePoly_toBivariatePoly P]
      change fromBivariatePoly (p := p) R = 0
      rw [h0, map_zero]
    let k : ℕ := R.natTrailingDegree
    let R₁ : Polynomial (Polynomial ℂ_[p]) :=
      ∑ j ∈ R.support, Polynomial.monomial (j - k) (R.coeff j)
    have hmul_R : Polynomial.X ^ k * R₁ = R := by
      dsimp only [R₁]
      rw [Finset.mul_sum]
      have hsum :
          ∑ j ∈ R.support, Polynomial.X ^ k * Polynomial.monomial (j - k) (R.coeff j) =
            ∑ j ∈ R.support, Polynomial.monomial j (R.coeff j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hk_le : k ≤ j :=
          Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hj)
        rw [← Polynomial.monomial_one_right_eq_X_pow, Polynomial.monomial_mul_monomial, one_mul,
          Nat.add_sub_cancel' hk_le]
      rw [hsum, ← Polynomial.as_sum_support R]
    have hR₁_coeff0 : R₁.coeff 0 = R.coeff k := by
      dsimp only [R₁]
      rw [Polynomial.finsetSum_coeff]
      have hite :
          ∑ j ∈ R.support, (Polynomial.monomial (j - k) (R.coeff j)).coeff 0 =
            ∑ j ∈ R.support, (if j = k then R.coeff j else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hk_le : k ≤ j :=
          Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hj)
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl
      rw [hite, Finset.sum_ite_eq']
      have hk_mem : k ∈ R.support :=
        Polynomial.mem_support_iff.mpr (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hR_ne)
      simp [hk_mem]
    let P₁ : MvPolynomial (Fin 2) ℂ_[p] := fromBivariatePoly (p := p) R₁
    have hP_fac : P = MvPolynomial.X 1 ^ k * P₁ := by
      calc P = fromBivariatePoly (p := p) R := (fromBivariatePoly_toBivariatePoly P).symm
        _ = fromBivariatePoly (p := p) (Polynomial.X ^ k * R₁) := by rw [hmul_R]
        _ = MvPolynomial.X 1 ^ k * P₁ := by simp [fromBivariatePoly, P₁]
    have hmul_aeval : h ^ k * MvPolynomial.aeval ![PowerSeries.X, h] P₁ = 0 := by
      have h0 := hP_aeval
      rw [hP_fac, map_mul, map_pow, MvPolynomial.aeval_X] at h0
      exact h0
    have hP₁_aeval : MvPolynomial.aeval ![PowerSeries.X, h] P₁ = 0 :=
      (mul_eq_zero.mp hmul_aeval).resolve_left (pow_ne_zero k hh0)
    have hP₁_eval : ∀ z : ℂ_[p], MvPolynomial.eval ![z, h.evalAt z] P₁ = 0 := fun z ↦
      (aeval_eq_zero_iff_forall_eval_eq_zero hrad_pos P₁).mp hP₁_aeval z
        (hrad.symm ▸ eNorm_lt_top)
    have hc_ne : R.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hR_ne
    have hfin : {z : ℂ_[p] | h.evalAt z = 0}.Finite := by
      classical
      refine (R.coeff k).roots.toFinset.finite_toSet.subset fun z hz ↦ ?_
      change h.evalAt z = 0 at hz
      have hev := hP₁_eval z
      rw [hz] at hev
      dsimp only [P₁] at hev
      rw [eval_fromBivariatePoly_zero, hR₁_coeff0] at hev
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hc_ne).mpr hev))
    exact isEntire_exists_polynomial_of_finite_zeros hh hfin
  · rintro ⟨Q, rfl⟩ htr
    let P : MvPolynomial (Fin 2) ℂ_[p] :=
      MvPolynomial.X 1 - Q.eval₂ MvPolynomial.C (MvPolynomial.X 0)
    have hPz : ∀ z : ℂ_[p], ‖z‖ₑ < (Q : PowerSeries ℂ_[p]).radius →
        MvPolynomial.eval ![z, (Q : PowerSeries ℂ_[p]).evalAt z] P = 0 := by
      intro z _
      have heval_coe : (Q : PowerSeries ℂ_[p]).evalAt z = Q.eval z := by
        rw [PowerSeries.evalAt_coe, Polynomial.aeval_def, Algebra.algebraMap_self,
          Polynomial.eval₂_id]
      have hsub :
          MvPolynomial.eval ![z, Q.eval z] (Q.eval₂ MvPolynomial.C (MvPolynomial.X 0)) =
            Q.eval z := by
        have hC :
            (MvPolynomial.eval ![z, Q.eval z]).comp MvPolynomial.C = RingHom.id ℂ_[p] :=
          RingHom.ext fun c ↦ by simp
        rw [Polynomial.hom_eval₂, hC, MvPolynomial.eval_X, Matrix.cons_val_zero,
          Polynomial.eval₂_id]
      simp [P, heval_coe, hsub]
    have hP0 := (isTranscendentalAnalytic_def _).mp htr P hPz
    have h1 := congrArg (MvPolynomial.eval ![0, Q.eval 0 + 1]) hP0
    have hsub0 :
        MvPolynomial.eval ![0, Q.eval 0 + 1] (Q.eval₂ MvPolynomial.C (MvPolynomial.X 0)) =
          Q.eval 0 := by
      have hC :
          (MvPolynomial.eval ![0, Q.eval 0 + 1]).comp MvPolynomial.C = RingHom.id ℂ_[p] :=
        RingHom.ext fun c ↦ by simp
      rw [Polynomial.hom_eval₂, hC, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Polynomial.eval₂_id]
    simp [P, hsub0] at h1

private lemma hSeries_isTranscendentalAnalytic {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X)
    (hP : ∀ k, P k ≠ 0) (hdeg : ∀ k, 1 ≤ (P k).natDegree) (hP_prim : ∀ k, (P k).IsPrimitive)
    (ρ : ℝ≥0∞) (S : Set ℂ_[p]) (b : ℕ → Bool) :
    isTranscendentalAnalytic (hSeries (p := p) ρ S P b) := by
  have hh_ent := hSeries_isEntire hP0 hP hdeg ρ S b
  by_contra hnot
  obtain ⟨Q, hQ⟩ := (isEntire_not_isTranscendentalAnalytic_iff_exists_polynomial hh_ent).mp hnot
  let n : ℕ := Q.natDegree + 1
  let j : ℕ := ωSeq P n + NSeq P n
  have hQ_lt : Q.natDegree < j := by
    have h1 := succ_le_ωSeq hP0 hP hdeg n
    have h2 := succ_le_NSeq hP hdeg n
    dsimp only [j]
    dsimp only [n] at h1
    omega
  have hj_coe : (Q : PowerSeries ℂ_[p]).coeff j = 0 := by
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hQ_lt
  have hN_pos : 1 ≤ NSeq P n := (Nat.succ_pos n).trans_le (succ_le_NSeq hP hdeg n)
  have hj_h : (hSeries (p := p) ρ S P b).coeff j =
      (p : ℂ_[p]) ^ (deltaSeq (p := p) ρ S P b n : ℤ) *
        ((QSeq P n).coeff (NSeq P n) : ℂ_[p]) := by
    dsimp [hSeries, j]
    exact blockSeries_coeff_in_block hP hdeg _ hN_pos le_rfl
  have hp_ne : ((p : ℂ_[p]) ^ (deltaSeq (p := p) ρ S P b n : ℤ)) ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hlead_ne : ((QSeq P n).coeff (NSeq P n) : ℂ_[p]) ≠ 0 := by
    rw [Int.cast_ne_zero, NSeq_def]
    exact Polynomial.leadingCoeff_ne_zero.mpr (QSeq_ne_zero hP_prim n)
  have hj_ne : (hSeries (p := p) ρ S P b).coeff j ≠ 0 := by
    rw [hj_h]
    exact mul_ne_zero hp_ne hlead_ne
  exact hj_ne (by rw [hQ, hj_coe])

/-- For any `ρ ∈ (0, ∞]` and `S ⊆ ℚ̄` containing `0` and closed under `ℚ`-conjugation in
`B(0, ρ)`, constructs an injective family `h : (ℕ → Bool) → PowerSeries ℂ_[p]` of
transcendental entire power series with integer coefficients that take algebraic values on `S` and
transcendental values on `(ℚ̄ ∩ B(0, ρ)) \ S`. -/
theorem exists_uncountable_entire_exceptionalSet {ρ : ℝ≥0∞} {S : Set ℂ_[p]}
    (hS0 : (0 : ℂ_[p]) ∈ S) (hS_alg : ∀ α ∈ S, IsAlgebraic ℚ α)
    (hS_conj : isConjClosedInBall p ρ S) :
    ∃ h : (ℕ → Bool) → PowerSeries ℂ_[p],
      Function.Injective h ∧
      (∀ b, (h b).IsEntire) ∧
      (∀ b, isTranscendentalAnalytic (h b)) ∧
      (∀ b j, (h b).coeff j ∈ intSet p) ∧
      (∀ b, ∀ α ∈ S, IsAlgebraic ℚ ((h b).evalAt α)) ∧
      (∀ b, ∀ β ∈ ({w : ℂ_[p] | IsAlgebraic ℚ w ∧ ‖w‖ₑ < ρ} \ S),
        ¬IsAlgebraic ℚ ((h b).evalAt β)) := by
  let P := polySeq S hS0 hS_alg
  have hP0 := polySeq_zero S hS0 hS_alg
  have hP_ne := polySeq_ne_zero S hS0 hS_alg
  have hP_deg := one_le_natDegree_polySeq S hS0 hS_alg
  have hP_prim := polySeq_isPrimitive S hS0 hS_alg
  refine ⟨hSeries (p := p) ρ S P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hSeries_injective hP_ne hP_deg hP_prim ρ S
  · exact fun b ↦ hSeries_isEntire hP0 hP_ne hP_deg ρ S b
  · exact fun b ↦ hSeries_isTranscendentalAnalytic hP0 hP_ne hP_deg hP_prim ρ S b
  · exact fun b j ↦ hSeries_coeff_intSet ρ S P b j
  · intro b α hα
    have hrad : ‖α‖ₑ < (hSeries (p := p) ρ S P b).radius := by
      rw [PowerSeries.radius_eq_top_iff.mpr (hSeries_isEntire hP0 hP_ne hP_deg ρ S b)]
      exact eNorm_lt_top
    exact evalAt_blockSeries_isAlgebraic_of_mem hS0 hS_alg _ hα hrad
  · intro b β hβ
    exact hSeries_evalAt_not_isAlgebraic_of_mem_T hS0 hS_alg hS_conj b hβ

end EntireTranscendentalSeries

end Papers.arxiv_2407_13015
