module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2402_11915.HasseWeilTwistBound

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.LFunctions.MultiplicativeShiftSum.PowerRootAmplification
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber

/-!
# The Hasse–Weil Bound for Algebraic Function Fields (`arXiv:2402.11915`)

This module proves the Hasse–Weil theorem
$|N_1(F / \mathbb{F}_q) - (q + 1)| \le 2 g(F) \sqrt{q}$ for every algebraic function field
$F / \mathbb{F}_q$ over a finite field $\mathbb{F}_q$ with exact constant field $\mathbb{F}_q$,
unconditionally under standard Lean axioms.

The proof combines:
1. The formal zeta series $Z_F(T) = \sum_{n \ge 0} A_n T^n \in \mathbb{C}[[T]]$ and its
   Euler logarithmic-derivative identity $T Z_F'(T) / Z_F(T) = \sum_{m \ge 1} N_m(F) T^m$.
2. Rationality of $Z_F(T)$ via Riemann–Roch and finiteness of the degree-zero divisor class group,
   together with an algebraic proof of F. K. Schmidt's theorem ($\delta(F) = 1$) giving an
   $L$-polynomial $L_F(T) \in \mathbb{C}[T]$ of degree $\le 2g$ with $L_F(0) = 1$.
3. The two-sided Bombieri–Weil trace-sum bound (`exists_trace_sum_two_sided_bound`) fed into
   reciprocal-root power-sum amplification (`MultiplicativeShiftSum.norm_mem_le_of_powerSum_bound`)
   to show every reciprocal root $\alpha$ of $L_F$ satisfies $|\alpha| \le \sqrt{q}$.

## Main definitions

* `numEffectiveDivisors`: number $A_n$ of effective divisors of degree $n$.
* `zetaSeries`: formal zeta power series $Z_F(T) = \sum_{n \ge 0} A_n T^n \in \mathbb{C}[[T]]$.

## Main results

* `zetaSeries_euler_logDeriv`: formal Euler logarithmic-derivative identity.
* `exists_L_poly_exact`: rationality of $Z_F(T)$ with $L$-polynomial of degree $\le 2 g$.
* `hasse_weil_bound`: $|N_1(F / \mathbb{F}_q) - (q + 1)| \le 2 g(F) \sqrt{q}$.
-/

public section

namespace Papers.arxiv_2402_11915

open TauCeti AlgebraicGeometry

/-! ### 1. Effective Divisors, Zeta Series, and Euler Logarithmic Derivative -/

/-- Number of effective divisors of degree `n` of a function field `F / k`. -/
@[expose] noncomputable def numEffectiveDivisors (k F : Type*) [Field k] [Field F] [Algebra k F]
    (_hF : IsFunctionField k F) (n : ℕ) : ℕ :=
  {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (n : ℤ)}.ncard

/-- The set of effective divisors of exact degree `n` is finite over a finite constant field. -/
private lemma finite_effective_degree_eq {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) [Finite k] (n : ℕ) :
    {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (n : ℤ)}.Finite :=
  (Divisor.finite_setOf_nonneg_degree_le hF n).subset fun _ h ↦ ⟨h.1, h.2.le⟩

/-- There is a unique effective divisor of degree `0`, namely `0`. -/
theorem numEffectiveDivisors_zero {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) :
    numEffectiveDivisors k F hF 0 = 1 := by
  unfold numEffectiveDivisors
  have hset : {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (0 : ℤ)} = {0} := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ (Divisor.degree_eq_zero_iff hF h.1).mp h.2,
      fun h ↦ by subst h; exact ⟨le_rfl, Divisor.degree_zero⟩⟩
  rw [Nat.cast_zero, hset, Set.ncard_singleton]

/-- Formal zeta series $Z_F(T) = \sum_{n \ge 0} A_n T^n \in \mathbb{C}[[T]]$. -/
@[expose] noncomputable def zetaSeries (k F : Type*) [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (numEffectiveDivisors k F hF n : ℂ)

/-- The constant coefficient of `zetaSeries` is `1`. -/
theorem constantCoeff_zetaSeries {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) :
    PowerSeries.constantCoeff (zetaSeries k F hF) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, zetaSeries, PowerSeries.coeff_mk,
    numEffectiveDivisors_zero, Nat.cast_one]

/-- Formal geometric series `∑_{k ≥ 0} (c * X)^k` for `d ≥ 1` with step `d`:
`∑_{k ≥ 0} a^k X^{d k}`. -/
private noncomputable def geomSeriesPow (a : ℂ) (d : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ if d ∣ n then a ^ (n / d) else 0

private lemma one_sub_mul_geomSeriesPow (a : ℂ) {d : ℕ} (hd : 1 ≤ d) :
    (1 - PowerSeries.C a * PowerSeries.X ^ d) * geomSeriesPow a d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  simp only [geomSeriesPow, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases eq_or_ne n 0 with rfl | hn
  · have hnd : ¬ d ≤ 0 := by omega
    simp [hnd]
  · simp only [hn, ↓reduceIte]
    by_cases hle : d ≤ n
    · simp only [hle, ↓reduceIte]
      have hdvd_iff : d ∣ n - d ↔ d ∣ n := by
        constructor
        · rintro ⟨m, hm⟩; exact ⟨m + 1, by rw [Nat.mul_succ]; omega⟩
        · rintro ⟨m, hm⟩; exact ⟨m - 1, by
            rcases m with _ | m
            · simp at hm; omega
            · rw [Nat.mul_succ] at hm; simp only [Nat.add_sub_cancel]; omega⟩
      by_cases hdn : d ∣ n
      · have hdn' : d ∣ n - d := hdvd_iff.mpr hdn
        simp only [hdn, hdn', ↓reduceIte]
        obtain ⟨m, rfl⟩ := hdn
        have hm1 : 1 ≤ m := by
          rcases m with _ | m
          · simp at hn
          · omega
        have h1 : d * m / d = m := Nat.mul_div_right m (by omega)
        have h2 : (d * m - d) / d = m - 1 := by
          have : d * m - d = d * (m - 1) := by
            rcases m with _ | m
            · omega
            · simp [Nat.mul_succ]
          rw [this, Nat.mul_div_right _ (by omega)]
        rw [h1, h2, ← pow_succ', Nat.sub_add_cancel hm1, sub_self]
      · have hdn' : ¬ d ∣ n - d := fun h ↦ hdn (hdvd_iff.mp h)
        simp [hdn, hdn']
    · have hnd : ¬ d ∣ n := fun h ↦ hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
      simp [hle, hnd]

private lemma X_mul_derivative_geomSeriesPow_one {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.X * PowerSeries.derivative (geomSeriesPow 1 d) =
      geomSeriesPow 1 d * PowerSeries.mk (fun m ↦ if m ≠ 0 ∧ d ∣ m then (d : ℂ) else 0) := by
  have hinv := one_sub_mul_geomSeriesPow 1 hd
  rw [map_one, one_mul] at hinv
  have hder := congr_arg PowerSeries.derivative hinv
  rw [Derivation.leibniz, PowerSeries.derivative_one, smul_eq_mul, smul_eq_mul, map_sub,
    PowerSeries.derivative_one, PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one,
    zero_sub] at hder
  have hmul := congr_arg (fun s : PowerSeries ℂ ↦ PowerSeries.X * geomSeriesPow 1 d * s) hder
  rw [mul_zero, mul_add] at hmul
  have h1 : PowerSeries.X * geomSeriesPow 1 d *
      ((1 - PowerSeries.X ^ d) * PowerSeries.derivative (geomSeriesPow 1 d)) =
      PowerSeries.X * PowerSeries.derivative (geomSeriesPow 1 d) := by
    calc PowerSeries.X * geomSeriesPow 1 d *
          ((1 - PowerSeries.X ^ d) * PowerSeries.derivative (geomSeriesPow 1 d))
        = ((1 - PowerSeries.X ^ d) * geomSeriesPow 1 d) *
          (PowerSeries.X * PowerSeries.derivative (geomSeriesPow 1 d)) := by ring
      _ = PowerSeries.X * PowerSeries.derivative (geomSeriesPow 1 d) := by rw [hinv, one_mul]
  have h2 : PowerSeries.X * geomSeriesPow 1 d *
      (geomSeriesPow 1 d * -((d : PowerSeries ℂ) * PowerSeries.X ^ (d - 1))) =
      -(geomSeriesPow 1 d *
        (PowerSeries.C (d : ℂ) * PowerSeries.X ^ d * geomSeriesPow 1 d)) := by
    have hpow : PowerSeries.X * PowerSeries.X ^ (d - 1) = (PowerSeries.X : PowerSeries ℂ) ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    have hC : ((d : ℕ) : PowerSeries ℂ) = PowerSeries.C (d : ℂ) := by simp
    rw [hC]
    calc PowerSeries.X * geomSeriesPow 1 d *
          (geomSeriesPow 1 d * -(PowerSeries.C (d : ℂ) * PowerSeries.X ^ (d - 1)))
        = -(geomSeriesPow 1 d *
          (PowerSeries.C (d : ℂ) * (PowerSeries.X * PowerSeries.X ^ (d - 1)) *
            geomSeriesPow 1 d)) := by ring
      _ = -(geomSeriesPow 1 d *
          (PowerSeries.C (d : ℂ) * PowerSeries.X ^ d * geomSeriesPow 1 d)) := by rw [hpow]
  rw [h1, h2, add_neg_eq_zero] at hmul
  rw [hmul]
  congr 1
  ext m
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  simp only [geomSeriesPow, PowerSeries.coeff_mk, one_pow]
  rcases eq_or_ne m 0 with rfl | hm
  · have : ¬ d ≤ 0 := by omega
    simp [this]
  · simp only [hm, ne_eq, not_false_eq_true, true_and]
    by_cases hle : d ≤ m
    · simp only [hle, ↓reduceIte]
      have hdvd_iff : d ∣ m - d ↔ d ∣ m := by
        constructor
        · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [Nat.mul_succ]; omega⟩
        · rintro ⟨k, hk⟩; exact ⟨k - 1, by
            rcases k with _ | k
            · simp at hk; omega
            · rw [Nat.mul_succ] at hk; simp only [Nat.add_sub_cancel]; omega⟩
      by_cases hdm : d ∣ m
      · simp [hdm, hdvd_iff.mpr hdm]
      · have hnd' : ¬ d ∣ m - d := fun h ↦ hdm (hdvd_iff.mp h)
        simp [hdm, hnd']
    · have hnd : ¬ d ∣ m := fun h ↦ hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h)
      simp [hle, hnd]

private lemma X_mul_derivative_prod_geom {ι : Type*} (s : Finset ι)
    (deg : ι → ℕ) (hdeg : ∀ i ∈ s, 1 ≤ deg i) :
    PowerSeries.X * PowerSeries.derivative (∏ i ∈ s, geomSeriesPow 1 (deg i)) =
      (∏ i ∈ s, geomSeriesPow 1 (deg i)) *
        ∑ i ∈ s, PowerSeries.mk (fun m ↦ if m ≠ 0 ∧ deg i ∣ m then (deg i : ℂ) else 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      mul_add, mul_add]
    have ha1 := X_mul_derivative_geomSeriesPow_one (hdeg a (Finset.mem_insert_self a s))
    have ih' := ih fun i hi ↦ hdeg i (Finset.mem_insert_of_mem hi)
    calc PowerSeries.X * (geomSeriesPow 1 (deg a) *
            PowerSeries.derivative (∏ i ∈ s, geomSeriesPow 1 (deg i))) +
          PowerSeries.X * ((∏ i ∈ s, geomSeriesPow 1 (deg i)) *
            PowerSeries.derivative (geomSeriesPow 1 (deg a)))
        = geomSeriesPow 1 (deg a) *
            (PowerSeries.X * PowerSeries.derivative (∏ i ∈ s, geomSeriesPow 1 (deg i))) +
          (∏ i ∈ s, geomSeriesPow 1 (deg i)) *
            (PowerSeries.X * PowerSeries.derivative (geomSeriesPow 1 (deg a))) := by ring
      _ = geomSeriesPow 1 (deg a) *
            ((∏ i ∈ s, geomSeriesPow 1 (deg i)) *
              ∑ i ∈ s, PowerSeries.mk (fun m ↦ if m ≠ 0 ∧ deg i ∣ m then (deg i : ℂ) else 0)) +
          (∏ i ∈ s, geomSeriesPow 1 (deg i)) *
            (geomSeriesPow 1 (deg a) *
              PowerSeries.mk (fun m ↦ if m ≠ 0 ∧ deg a ∣ m then (deg a : ℂ) else 0)) := by
          rw [ih', ha1]
      _ = _ := by ring

private lemma coeff_prod_geom_eq_ncard_supported {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) [Finite k] (T : Finset (Place k F)) :
    ∀ n : ℕ, PowerSeries.coeff n (∏ P ∈ T, geomSeriesPow 1 P.degree) =
      ({D : Divisor k F | 0 ≤ D ∧ D.support ⊆ T ∧ Divisor.degree D = (n : ℤ)}.ncard : ℂ) := by
  classical
  induction T using Finset.induction with
  | empty =>
    intro n
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    rcases eq_or_ne n 0 with rfl | hn
    · have hset : {D : Divisor k F | 0 ≤ D ∧ D.support ⊆ ∅ ∧ Divisor.degree D = (0 : ℤ)} = {0} := by
        ext D; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ (Divisor.degree_eq_zero_iff hF h.1).mp h.2.2,
          fun h ↦ by subst h; exact ⟨le_rfl, by simp, Divisor.degree_zero⟩⟩
      simp only [↓reduceIte, Nat.cast_zero, hset, Set.ncard_singleton, Nat.cast_one]
    · have hset : {D : Divisor k F | 0 ≤ D ∧ D.support ⊆ ∅ ∧ Divisor.degree D = (n : ℤ)} = ∅ := by
        ext D; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hsub, hdeg⟩
        have hD0 : D = 0 := by
          ext P; by_contra hne
          exact Finset.notMem_empty P (hsub (WeilDivisor.mem_support_iff.mpr hne))
        rw [hD0, Divisor.degree_zero] at hdeg
        exact hn (Int.ofNat_inj.mp hdeg.symm)
      simp only [hn, ↓reduceIte, hset, Set.ncard_empty, Nat.cast_zero]
  | @insert P s hPs ih =>
    intro n
    rw [Finset.prod_insert hPs, PowerSeries.coeff_mul]
    simp_rw [ih]
    simp only [geomSeriesPow, PowerSeries.coeff_mk, one_pow]
    have hPpos : 1 ≤ P.degree := P.one_le_degree_of_isFunctionField hF
    let S_all : Set (Divisor k F) :=
      {D : Divisor k F | 0 ≤ D ∧ D.support ⊆ insert P s ∧ Divisor.degree D = (n : ℤ)}
    have hfin_all : S_all.Finite :=
      (finite_effective_degree_eq hF n).subset fun _ h ↦ ⟨h.1, h.2.2⟩
    let S_ij : ℕ × ℕ → Set (Divisor k F) := fun ij ↦
      {D : Divisor k F | 0 ≤ D ∧ D.support ⊆ s ∧ Divisor.degree D = (ij.2 : ℤ)}
    have hfin_ij : ∀ ij, (S_ij ij).Finite := fun ij ↦
      (finite_effective_degree_eq hF ij.2).subset fun _ h ↦ ⟨h.1, h.2.2⟩
    -- Map each `D ∈ S_all` to `(c_P * deg P, n - c_P * deg P) ∈ antidiagonal n`.
    let proj : Divisor k F → ℕ × ℕ := fun D ↦
      ((D.coeff P).toNat * P.degree, n - (D.coeff P).toNat * P.degree)
    have hproj_mem : ∀ D ∈ hfin_all.toFinset, proj D ∈ Finset.antidiagonal n := by
      intro D hD
      obtain ⟨hD0, _, hDdeg⟩ := hfin_all.mem_toFinset.mp hD
      have hc0 : 0 ≤ D.coeff P := WeilDivisor.coeff_le_coeff hD0 P
      have hterm : D.coeff P * (P.degree : ℤ) ≤ Divisor.degree D := by
        rcases eq_or_ne (D.coeff P) 0 with h0 | hne
        · rw [h0, zero_mul]; exact Divisor.degree_nonneg hD0
        · rw [Divisor.degree_eq_sum_support]
          exact Finset.single_le_sum
            (fun Q _ ↦ mul_nonneg (WeilDivisor.coeff_le_coeff hD0 Q) (Int.natCast_nonneg _))
            (WeilDivisor.mem_support_iff.mpr hne)
      have hle : (D.coeff P).toNat * P.degree ≤ n := by
        have : ((D.coeff P).toNat * P.degree : ℤ) ≤ (n : ℤ) := by
          rw [← hDdeg, Int.toNat_of_nonneg hc0]; exact hterm
        exact_mod_cast this
      rw [Finset.mem_antidiagonal]
      dsimp [proj]; omega
    rw [Set.ncard_eq_toFinset_card _ hfin_all,
      Finset.card_eq_sum_card_fiberwise hproj_mem, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_sum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    by_cases hdvd : P.degree ∣ ij.1
    · simp only [hdvd, ↓reduceIte, one_mul]
      rw [Set.ncard_eq_toFinset_card _ (hfin_ij ij)]
      congr 1
      obtain ⟨m, hm⟩ := hdvd
      symm
      refine Finset.card_bij (fun D _ ↦ D - (m : ℤ) • WeilDivisor.ofPoint P)
        (fun D hD ↦ ?_) (fun D₁ _ D₂ _ h ↦ by exact sub_left_inj.mp h) (fun D' hD' ↦ ?_)
      · rw [Finset.mem_filter] at hD
        obtain ⟨hD0, hDsub, hDdeg⟩ := hfin_all.mem_toFinset.mp hD.1
        have hproj_eq := congr_arg Prod.fst hD.2
        dsimp [proj] at hproj_eq
        have hm_eq : (D.coeff P).toNat = m := by nlinarith
        have hcP : D.coeff P = (m : ℤ) := by
          have hc0 : 0 ≤ D.coeff P := WeilDivisor.coeff_le_coeff hD0 P
          omega
        refine (hfin_ij ij).mem_toFinset.mpr ⟨?_, ?_, ?_⟩
        · refine (WeilDivisor.nonneg_iff _).mpr fun Q ↦ ?_
          rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]
          rcases eq_or_ne Q P with rfl | hQP
          · rw [WeilDivisor.coeff_ofPoint_self, mul_one, hcP, sub_self]
          · rw [WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero, sub_zero]
            exact WeilDivisor.coeff_le_coeff hD0 Q
        · intro Q hQ
          have hQne : (D - (m : ℤ) • WeilDivisor.ofPoint P).coeff Q ≠ 0 :=
            WeilDivisor.mem_support_iff.mp hQ
          have hQP : Q ≠ P := by
            rintro rfl
            rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
              mul_one, hcP, sub_self] at hQne
            exact hQne rfl
          rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQP,
            mul_zero, sub_zero] at hQne
          exact (Finset.mem_insert.mp (hDsub (WeilDivisor.mem_support_iff.mpr hQne))).resolve_left
            hQP
        · have hmP : (m : ℤ) * (P.degree : ℤ) = (ij.1 : ℤ) := by
            exact_mod_cast (mul_comm m P.degree).trans hm.symm
          rw [Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint, hDdeg, hmP]
          omega
      · obtain ⟨hD'0, hD'sub, hD'deg⟩ := (hfin_ij ij).mem_toFinset.mp hD'
        have hD'P : D'.coeff P = 0 := by
          by_contra hne
          exact hPs (hD'sub (WeilDivisor.mem_support_iff.mpr hne))
        refine ⟨D' + (m : ℤ) • WeilDivisor.ofPoint P, Finset.mem_filter.mpr ⟨?_, ?_⟩,
          add_sub_cancel_right _ _⟩
        · refine hfin_all.mem_toFinset.mpr ⟨?_, ?_, ?_⟩
          · refine (WeilDivisor.nonneg_iff _).mpr fun Q ↦ ?_
            rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
            rcases eq_or_ne Q P with rfl | hQP
            · rw [WeilDivisor.coeff_ofPoint_self, mul_one, hD'P, zero_add]
              exact Int.natCast_nonneg m
            · rw [WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero, add_zero]
              exact WeilDivisor.coeff_le_coeff hD'0 Q
          · intro Q hQ
            rcases eq_or_ne Q P with rfl | hQP
            · exact Finset.mem_insert_self _ s
            · have hQne : (D' + (m : ℤ) • WeilDivisor.ofPoint P).coeff Q ≠ 0 :=
                WeilDivisor.mem_support_iff.mp hQ
              rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
                WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero, add_zero] at hQne
              exact Finset.mem_insert_of_mem (hD'sub (WeilDivisor.mem_support_iff.mpr hQne))
          · have hmP : (m : ℤ) * (P.degree : ℤ) = (ij.1 : ℤ) := by
              exact_mod_cast (mul_comm m P.degree).trans hm.symm
            rw [Divisor.degree_add, Divisor.degree_zsmul, Divisor.degree_ofPoint, hD'deg, hmP]
            omega
        · have hcoeffP : (D' + (m : ℤ) • WeilDivisor.ofPoint P).coeff P = (m : ℤ) := by
            rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
              mul_one, hD'P, zero_add]
          have hmP : m * P.degree = ij.1 := (mul_comm m P.degree).trans hm.symm
          change (((D' + (m : ℤ) • WeilDivisor.ofPoint P).coeff P).toNat * P.degree,
            n - ((D' + (m : ℤ) • WeilDivisor.ofPoint P).coeff P).toNat * P.degree) = ij
          rw [hcoeffP, Int.toNat_natCast, hmP]
          ext
          · rfl
          · dsimp; omega
    · simp only [hdvd, ↓reduceIte, zero_mul]
      have hemp : (hfin_all.toFinset.filter fun D ↦ proj D = ij) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro D _ hEq
        have := congr_arg Prod.fst hEq
        dsimp [proj] at this
        exact hdvd ⟨(D.coeff P).toNat, by linarith⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]

/-- **Euler logarithmic-derivative identity** for the formal zeta series of a function field over
a finite field: $T Z_F'(T) = Z_F(T) \cdot \sum_{m \ge 1} N_m(F) T^m$. -/
theorem zetaSeries_euler_logDeriv {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) [Finite k] :
    PowerSeries.X * PowerSeries.derivative (zetaSeries k F hF) =
      zetaSeries k F hF *
        PowerSeries.mk (fun m ↦ if m = 0 then 0 else (placeTraceSum k F hF m : ℂ)) := by
  classical
  ext N
  let S_N : Finset (Place k F) := (Place.finite_setOf_degree_le hF N).toFinset
  let E_N : PowerSeries ℂ := ∏ P ∈ S_N, geomSeriesPow 1 P.degree
  have hmatch : ∀ n ≤ N, PowerSeries.coeff n E_N = PowerSeries.coeff n (zetaSeries k F hF) := by
    intro n hn
    rw [coeff_prod_geom_eq_ncard_supported hF S_N n, zetaSeries, PowerSeries.coeff_mk,
      numEffectiveDivisors]
    congr 2
    ext D
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, fun Q hQ ↦ ?_, h.2⟩⟩
    have hQle : (Q.degree : ℤ) ≤ Divisor.degree D :=
      Divisor.degree_le_degree_of_coeff_ne_zero h.1 (WeilDivisor.mem_support_iff.mp hQ)
    rw [h.2] at hQle
    have hQle_nat : Q.degree ≤ N := by omega
    exact (Place.finite_setOf_degree_le hF N).mem_toFinset.mpr hQle_nat
  have hE_log := X_mul_derivative_prod_geom S_N (fun P : Place k F ↦ P.degree)
    fun P _ ↦ P.one_le_degree_of_isFunctionField hF
  have hcoeff := congr_arg (PowerSeries.coeff N) hE_log
  have hlhs : PowerSeries.coeff N (PowerSeries.X * PowerSeries.derivative (zetaSeries k F hF)) =
      PowerSeries.coeff N (PowerSeries.X * PowerSeries.derivative E_N) := by
    rcases N with _ | N'
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        PowerSeries.coeff_derivative, hmatch (N' + 1) le_rfl]
  rw [hlhs, hcoeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij_sum : ij.1 + ij.2 = N := Finset.mem_antidiagonal.mp hij
  rw [hmatch ij.1 (by omega)]
  congr 1
  rw [map_sum, PowerSeries.coeff_mk]
  simp_rw [PowerSeries.coeff_mk]
  rcases eq_or_ne ij.2 0 with h0 | hne
  · simp [h0]
  · simp only [hne, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    rw [placeTraceSum, Nat.cast_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext P
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S_N]
    exact ⟨fun h ↦ ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h.2, h.2⟩,
      fun h ↦ ⟨h.1.trans (by omega), h.2⟩⟩

/-! ### 2. Divisor-Class Counting, Riemann–Roch, and Rationality of $Z_F(T)$ -/

/-- Exact count of effective divisors in the linear-equivalence class of `D`:
`(q - 1) * #{A ≥ 0 : A ~ D} = q ^ ℓ(D) - 1`. -/
private lemma card_sub_one_mul_eff_class_eq {k F : Type*} [Field k] [Fintype k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    (Fintype.card k - 1) *
        {A : Divisor k F | 0 ≤ A ∧ (Place.orderSystem hF).LinearlyEquivalent A D}.ncard =
      Fintype.card k ^ Divisor.dim D - 1 := by
  classical
  let q := Fintype.card k
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let E : Set (Divisor k F) :=
    {A : Divisor k F | 0 ≤ A ∧ (Place.orderSystem hF).LinearlyEquivalent A D}
  have hfin_E : E.Finite := by
    by_cases hD0 : 0 ≤ Divisor.degree D
    · refine (finite_effective_degree_eq hF (Divisor.degree D).toNat).subset fun A hA ↦ ?_
      refine ⟨hA.1, ?_⟩
      obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp hA.2
      have hdeg := congr_arg Divisor.degree hz
      rw [Divisor.degree_principal hF, Divisor.degree_sub] at hdeg
      rw [Int.toNat_of_nonneg hD0]; omega
    · have hemp : E = ∅ := by
        ext A; simp only [Set.mem_empty_iff_false, iff_false]
        intro hA
        obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp hA.2
        have hdeg := congr_arg Divisor.degree hz
        rw [Divisor.degree_principal hF, Divisor.degree_sub] at hdeg
        have := Divisor.degree_nonneg hA.1
        omega
      rw [hemp]; exact Set.finite_empty
  have : FiniteDimensional k (riemannRochSpace D) := finiteDimensional_riemannRochSpace hF D
  have : Finite (riemannRochSpace D) := Module.finite_of_finite k
  let : Fintype (riemannRochSpace D) := Fintype.ofFinite _
  have hcard_L : Fintype.card (riemannRochSpace D) = q ^ Divisor.dim D := by
    let e := (Module.finBasis k (riemannRochSpace D)).equivFun
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, Fintype.card_fin, ← Divisor.dim_def]
  let Lnz : Finset (riemannRochSpace D) := Finset.univ.filter fun f ↦ (f : F) ≠ 0
  have hcard_Lnz : Lnz.card = q ^ Divisor.dim D - 1 := by
    have hcompl : Lnz = Finset.univ.erase (0 : riemannRochSpace D) := by
      ext f
      simp only [Lnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        and_true]
      exact ⟨fun h h0 ↦ h (by rw [h0]; rfl), fun h h0 ↦ h (Subtype.ext h0)⟩
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_L]
  let φ : riemannRochSpace D → Divisor k F := fun f ↦
    if hf : (f : F) = 0 then 0 else Divisor.principal hF (Units.mk0 (f : F) hf) + D
  have hφ_mem : ∀ f ∈ Lnz, φ f ∈ hfin_E.toFinset := by
    intro f hf
    have hf0 : (f : F) ≠ 0 := (Finset.mem_filter.mp hf).2
    rw [hfin_E.mem_toFinset]
    simp only [φ, hf0, ↓reduceDIte]
    refine ⟨(WeilDivisor.nonneg_iff _).mpr fun P ↦ ?_,
      (Divisor.linearlyEquivalent_iff hF).mpr ⟨Units.mk0 (f : F) hf0, by simp⟩⟩
    rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
    have hord := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp f.2 P
    omega
  rw [← hcard_Lnz, Finset.card_eq_sum_card_fiberwise hφ_mem, Set.ncard_eq_toFinset_card _ hfin_E]
  have hfib : ∀ A ∈ hfin_E.toFinset, (Lnz.filter fun f ↦ φ f = A).card = q - 1 := by
    intro A hA
    obtain ⟨hA0, hAeq⟩ := hfin_E.mem_toFinset.mp hA
    obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp hAeq
    have hz_mem : (z : F) ∈ riemannRochSpace D := by
      rw [mem_riemannRochSpace_iff_neg_le_ord z.ne_zero]
      intro P
      have hP := WeilDivisor.coeff_le_coeff hA0 P
      have hAz : A = Divisor.principal hF z + D := eq_add_of_sub_eq hz.symm
      rw [hAz, WeilDivisor.coeff_add, Divisor.coeff_principal, WeilDivisor.coeff_zero] at hP
      omega
    have hbij : (Lnz.filter fun f ↦ φ f = A).card = Fintype.card kˣ := by
      refine (Finset.card_bij
        (fun (c : kˣ) _ ↦ (⟨algebraMap k F (c : k) * (z : F), by
          rw [← Algebra.smul_def]; exact (riemannRochSpace D).smul_mem (c : k) hz_mem⟩ :
            riemannRochSpace D))
        (fun c _ ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_) (fun f hf ↦ ?_)).symm
      · have hne : algebraMap k F (c : k) * (z : F) ≠ 0 :=
          mul_ne_zero ((map_ne_zero (algebraMap k F)).mpr c.ne_zero) z.ne_zero
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
        simp only [φ, hne, ↓reduceDIte]
        have hu : Units.mk0 (algebraMap k F (c : k) * (z : F)) hne =
            Units.map (algebraMap k F).toMonoidHom c * z := by
          ext; simp
        rw [hu, Divisor.principal_mul,
          (Divisor.principal_eq_zero_iff hF hex _).mpr ⟨(c : k), rfl⟩, zero_add]
        exact (eq_add_of_sub_eq hz.symm).symm
      · have hv := congr_arg Subtype.val h
        dsimp at hv
        exact Units.ext ((algebraMap k F).injective (mul_right_cancel₀ z.ne_zero hv))
      · rw [Finset.mem_filter] at hf
        have hf0 : (f : F) ≠ 0 := (Finset.mem_filter.mp hf.1).2
        have hφf := hf.2
        simp only [φ, hf0, ↓reduceDIte] at hφf
        have hpr : Divisor.principal hF (Units.mk0 (f : F) hf0) = Divisor.principal hF z := by
          rw [hz, ← hφf, add_sub_cancel_right]
        obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq hF hex hpr
        exact ⟨c, Finset.mem_univ c, Subtype.ext hc.symm⟩
    rw [hbij, Fintype.card_units]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Positive divisor-degree set `{m > 0 | ∃ D, deg D = m}`. -/
private lemma exists_pos_divisor_degree {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) :
    ∃ m : ℕ, 0 < m ∧ ∃ D : Divisor k F, Divisor.degree D = (m : ℤ) := by
  obtain ⟨P⟩ := Place.nonempty hF
  exact ⟨P.degree, P.one_le_degree_of_isFunctionField hF, WeilDivisor.ofPoint P,
    Divisor.degree_ofPoint P⟩

/-- Minimum positive divisor degree $\delta(F)$ of a function field $F / k$. -/
private noncomputable def minPosDivisorDegree {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_pos_divisor_degree hF)

private lemma minPosDivisorDegree_pos {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) : 1 ≤ minPosDivisorDegree hF :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_pos_divisor_degree hF)).1

private lemma minPosDivisorDegree_dvd_degree {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (D : Divisor k F) :
    (minPosDivisorDegree hF : ℤ) ∣ Divisor.degree D := by
  let δ := minPosDivisorDegree hF
  have hδ_pos : 0 < δ := minPosDivisorDegree_pos hF
  obtain ⟨_, D₀, hD₀⟩ := @Nat.find_spec _ (Classical.decPred _) (exists_pos_divisor_degree hF)
  have hD₀' : Divisor.degree D₀ = (δ : ℤ) := hD₀
  set r := Divisor.degree D % (δ : ℤ)
  set q := Divisor.degree D / (δ : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr_lt : r < (δ : ℤ) := Int.emod_lt_of_pos _ (by omega)
  by_contra hndvd
  have hr_pos : 0 < r := by
    rcases lt_or_eq_of_le hr_nn with hlt | heq
    · exact hlt
    · exact absurd (Int.dvd_of_emod_eq_zero heq.symm) hndvd
  have hD_rem : Divisor.degree (D - q • D₀) = ((r.toNat : ℕ) : ℤ) := by
    rw [Divisor.degree_sub, Divisor.degree_zsmul, hD₀', Int.toNat_of_nonneg hr_nn]
    have := Int.mul_ediv_add_emod (Divisor.degree D) (δ : ℤ)
    linarith
  have hlt : r.toNat < δ := by omega
  exact @Nat.find_min _ (Classical.decPred _) (exists_pos_divisor_degree hF) _ hlt
    ⟨by omega, D - q • D₀, hD_rem⟩

private lemma minPosDivisorDegree_dvd_iff_exists_degree {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (n : ℕ) :
    minPosDivisorDegree hF ∣ n ↔ ∃ D : Divisor k F, Divisor.degree D = (n : ℤ) := by
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨_, D₀, hD₀⟩ := @Nat.find_spec _ (Classical.decPred _) (exists_pos_divisor_degree hF)
    have hD₀' : Divisor.degree D₀ = (minPosDivisorDegree hF : ℤ) := hD₀
    exact ⟨(m : ℤ) • D₀, by rw [Divisor.degree_zsmul, hD₀']; push_cast; ring⟩
  · rintro ⟨D, hD⟩
    have hdvd := minPosDivisorDegree_dvd_degree hF D
    rw [hD] at hdvd
    exact Int.ofNat_dvd.mp hdvd

private lemma placeTraceSum_eq_zero_of_not_dvd {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) [Finite k] {m : ℕ} (hm : ¬ minPosDivisorDegree hF ∣ m) :
    placeTraceSum k F hF m = 0 := by
  rw [placeTraceSum_eq_sum]
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  have hPm : P.degree ∣ m := (Finset.mem_filter.mp hP).2
  have hδP : minPosDivisorDegree hF ∣ P.degree :=
    (minPosDivisorDegree_dvd_iff_exists_degree hF P.degree).mpr
      ⟨WeilDivisor.ofPoint P, Divisor.degree_ofPoint P⟩
  exact absurd (hδP.trans hPm) hm

/-- High-degree formula for the number of effective divisors of degree `n`:
for `n ≥ 2g - 1` with `δ ∣ n`, `(q - 1) * A_n = h_F * (q^(n + 1 - g) - 1)`. -/
private lemma numEffectiveDivisors_high_degree {k F : Type*} [Field k] [Fintype k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {n : ℕ}
    (hn : 2 * (genus k F : ℤ) - 1 ≤ (n : ℤ)) (hdvd : minPosDivisorDegree hF ∣ n) :
    (Fintype.card k - 1) * numEffectiveDivisors k F hF n =
      Divisor.classNumber hF * (Fintype.card k ^ (n + 1 - genus k F) - 1) := by
  classical
  let q := Fintype.card k
  have hker : Finite (Divisor.degreeClass hF).ker := Divisor.finite_ker_degreeClass hF
  let C_n : Set _ := (Divisor.degreeClass hF) ⁻¹' {(n : ℤ)}
  have hfin_Cn : C_n.Finite := Divisor.finite_preimage_degreeClass_singleton hF hker (n : ℤ)
  obtain ⟨D₀, hD₀⟩ := (minPosDivisorDegree_dvd_iff_exists_degree hF n).mp hdvd
  let c₀ := (Place.orderSystem hF).divisorClass D₀
  have hc₀ : Divisor.degreeClass hF c₀ = (n : ℤ) := by
    rw [Divisor.degreeClass_divisorClass, hD₀]
  have hcard_Cn : hfin_Cn.toFinset.card = Divisor.classNumber hF := by
    rw [← Set.ncard_eq_toFinset_card _ hfin_Cn, Divisor.classNumber_def, ← Nat.card_coe_set_eq]
    have heq : C_n = ⇑(Divisor.degreeClass hF) ⁻¹' {Divisor.degreeClass hF c₀} := by
      simp [C_n, hc₀]
    rw [heq]
    exact Nat.card_congr ((Divisor.degreeClass hF).fiberEquivKer c₀)
  let Eff_n : Set (Divisor k F) := {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (n : ℤ)}
  have hfin_Eff : Eff_n.Finite := finite_effective_degree_eq hF n
  have hmap :
      ∀ D ∈ hfin_Eff.toFinset, (Place.orderSystem hF).divisorClass D ∈ hfin_Cn.toFinset := by
    intro D hD
    rw [hfin_Cn.mem_toFinset]
    change Divisor.degreeClass hF ((Place.orderSystem hF).divisorClass D) = (n : ℤ)
    rw [Divisor.degreeClass_divisorClass]
    exact (hfin_Eff.mem_toFinset.mp hD).2
  unfold numEffectiveDivisors
  change (Fintype.card k - 1) * Eff_n.ncard = _
  rw [Set.ncard_eq_toFinset_card _ hfin_Eff, Finset.card_eq_sum_card_fiberwise hmap, Finset.mul_sum]
  have hterm : ∀ c ∈ hfin_Cn.toFinset,
      (Fintype.card k - 1) *
          (hfin_Eff.toFinset.filter fun D ↦ (Place.orderSystem hF).divisorClass D = c).card =
        Fintype.card k ^ (n + 1 - genus k F) - 1 := by
    intro c hc
    obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
    have hDdeg : Divisor.degree D = (n : ℤ) := by
      have hmem := hfin_Cn.mem_toFinset.mp hc
      change Divisor.degreeClass hF ((Place.orderSystem hF).divisorClass D) = (n : ℤ) at hmem
      rwa [Divisor.degreeClass_divisorClass] at hmem
    have hfib_eq :
        (hfin_Eff.toFinset.filter fun A ↦
          (Place.orderSystem hF).divisorClass A = (Place.orderSystem hF).divisorClass D).card =
        {A : Divisor k F | 0 ≤ A ∧ (Place.orderSystem hF).LinearlyEquivalent A D}.ncard := by
      have hset : ({A : Divisor k F |
          0 ≤ A ∧ (Place.orderSystem hF).LinearlyEquivalent A D} : Set (Divisor k F)) =
          ↑(hfin_Eff.toFinset.filter fun A ↦
            (Place.orderSystem hF).divisorClass A = (Place.orderSystem hF).divisorClass D) := by
        ext A
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, hfin_Eff.mem_toFinset,
          Eff_n, ((Place.orderSystem hF).divisorClass_eq_iff)]
        refine ⟨fun ⟨hA0, hAeq⟩ ↦ ⟨⟨hA0, ?_⟩, hAeq⟩, fun ⟨⟨hA0, _⟩, hAeq⟩ ↦ ⟨hA0, hAeq⟩⟩
        obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hF).mp hAeq
        have hdeg := congr_arg Divisor.degree hz
        rw [Divisor.degree_principal hF, Divisor.degree_sub, hDdeg] at hdeg
        omega
      rw [hset, Set.ncard_coe_finset]
    rw [hfib_eq, card_sub_one_mul_eff_class_eq hF hex D]
    have hdim :=
      Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
        (by rw [hDdeg]; exact hn)
    rw [hDdeg] at hdim
    have hdim_nat : Divisor.dim D = n + 1 - genus k F := by omega
    rw [hdim_nat]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hcard_Cn]

private lemma numEffectiveDivisors_eq_zero_of_not_dvd {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {n : ℕ}
    (hn : ¬ minPosDivisorDegree hF ∣ n) :
    numEffectiveDivisors k F hF n = 0 := by
  unfold numEffectiveDivisors
  have hemp : {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (n : ℤ)} = ∅ := by
    ext D; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hdeg⟩
    exact hn ((minPosDivisorDegree_dvd_iff_exists_degree hF n).mpr ⟨D, hdeg⟩)
  rw [hemp, Set.ncard_empty]

/-- Rationality of $Z_F(T)$ with denominator $(1 - T^\delta)(1 - (q T)^\delta)$, where
$\delta = \delta(F)$ is the minimum positive divisor degree. -/
private lemma exists_L_poly_delta {k F : Type*} [Field k] [Fintype k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    let δ := minPosDivisorDegree hF
    let q := Fintype.card k
    ∃ L : Polynomial ℂ,
      L.coeff 0 = 1 ∧
      L.eval (q : ℂ)⁻¹ ≠ 0 ∧
      (δ = 1 → L.natDegree ≤ 2 * genus k F) ∧
      (((1 - Polynomial.X ^ δ) *
          (1 - Polynomial.C ((q : ℂ) ^ δ) * Polynomial.X ^ δ) : Polynomial ℂ) : PowerSeries ℂ) *
        zetaSeries k F hF = (L : PowerSeries ℂ) := by
  classical
  intro δ q
  have hδ : 1 ≤ δ := minPosDivisorDegree_pos hF
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hqm1 : (q : ℂ) - 1 ≠ 0 := by
    intro h0
    have : (q : ℂ) = 1 := sub_eq_zero.mp h0
    have : q = 1 := by exact_mod_cast this
    omega
  let g := genus k F
  let h := Divisor.classNumber hF
  have hh_pos : 1 ≤ h := Divisor.classNumber_pos hF
  let ch : ℂ := (h : ℂ) * (q : ℂ) ^ (1 - (g : ℤ)) / ((q : ℂ) - 1)
  let bh : ℂ := (h : ℂ) / ((q : ℂ) - 1)
  have hch_ne : ch ≠ 0 := by
    refine div_ne_zero (mul_ne_zero ?_ (zpow_ne_zero _ hq0)) hqm1
    exact_mod_cast (show h ≠ 0 by omega)
  let M : ℕ := if g = 0 then 0 else 2 * g - 1
  let tail : ℕ → ℂ := fun n ↦ if δ ∣ n then ch * (q : ℂ) ^ n - bh else 0
  have htail_eq : ∀ n, M ≤ n → (numEffectiveDivisors k F hF n : ℂ) = tail n := by
    intro n hn
    dsimp [tail]
    by_cases hdn : δ ∣ n
    · simp only [hdn, ↓reduceIte]
      have hn_ge : 2 * (g : ℤ) - 1 ≤ (n : ℤ) := by
        dsimp [M] at hn
        by_cases hg : g = 0
        · rw [hg]; omega
        · simp only [hg, ↓reduceIte] at hn; omega
      have hcnt := numEffectiveDivisors_high_degree hF hex hn_ge hdn
      have hcntC : ((q : ℂ) - 1) * (numEffectiveDivisors k F hF n : ℂ) =
          (h : ℂ) * ((q : ℂ) ^ (n + 1 - g) - 1) := by
        have h1 : (q - 1 : ℕ) * numEffectiveDivisors k F hF n =
            h * (q ^ (n + 1 - g) - 1) := hcnt
        have hpow_ge1 : 1 ≤ q ^ (n + 1 - g) := Nat.one_le_pow _ _ (by omega)
        have hcast := congr_arg (Nat.cast (R := ℂ)) h1
        push_cast [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_sub hpow_ge1] at hcast
        exact hcast
      have hpow_z : (q : ℂ) ^ (n + 1 - g) = (q : ℂ) ^ (1 - (g : ℤ)) * (q : ℂ) ^ n := by
        have hle : g ≤ n + 1 := by omega
        rw [← zpow_natCast (q : ℂ) (n + 1 - g), ← zpow_natCast (q : ℂ) n, ← zpow_add₀ hq0]
        congr 1; omega
      rw [hpow_z] at hcntC
      apply mul_left_cancel₀ hqm1
      rw [hcntC]
      dsimp [ch, bh]
      field_simp [hqm1]
    · simp only [hdn, ↓reduceIte]
      rw [numEffectiveDivisors_eq_zero_of_not_dvd hF hdn, Nat.cast_zero]
  let P_small : Polynomial ℂ :=
    ∑ n ∈ Finset.range M,
      Polynomial.C ((numEffectiveDivisors k F hF n : ℂ) - tail n) * Polynomial.X ^ n
  let D1 : Polynomial ℂ := 1 - Polynomial.X ^ δ
  let D2 : Polynomial ℂ := 1 - Polynomial.C ((q : ℂ) ^ δ) * Polynomial.X ^ δ
  let L : Polynomial ℂ := D1 * D2 * P_small + Polynomial.C ch * D1 - Polynomial.C bh * D2
  have hzeta_eq : zetaSeries k F hF =
      (P_small : PowerSeries ℂ) + PowerSeries.C ch * geomSeriesPow ((q : ℂ) ^ δ) δ -
        PowerSeries.C bh * geomSeriesPow 1 δ := by
    ext n
    rw [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      zetaSeries, PowerSeries.coeff_mk, Polynomial.coeff_coe]
    have hgeom : ch * PowerSeries.coeff n (geomSeriesPow ((q : ℂ) ^ δ) δ) -
        bh * PowerSeries.coeff n (geomSeriesPow 1 δ) = tail n := by
      dsimp [geomSeriesPow, tail]
      simp only [PowerSeries.coeff_mk, one_pow, mul_ite, mul_zero, mul_one]
      by_cases hdn : δ ∣ n
      · simp only [hdn, ↓reduceIte]
        rw [← pow_mul, Nat.mul_div_cancel' hdn]
      · simp [hdn]
    have hP_coeff : P_small.coeff n =
        if n < M then (numEffectiveDivisors k F hF n : ℂ) - tail n else 0 := by
      have hP_sum : P_small.coeff n =
          ∑ m ∈ Finset.range M,
            (Polynomial.C ((numEffectiveDivisors k F hF m : ℂ) - tail m) *
              Polynomial.X ^ m).coeff n :=
        map_sum (Polynomial.lcoeff ℂ n) _ _
      rw [hP_sum]
      by_cases hnM : n < M
      · simp only [hnM, ↓reduceIte]
        rw [Finset.sum_eq_single n]
        · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
        · intro m _ hmn; simp only [Polynomial.coeff_C_mul_X_pow, hmn.symm, ↓reduceIte]
        · intro h'; exact absurd (Finset.mem_range.mpr hnM) h'
      · simp only [hnM, ↓reduceIte]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmn : m ≠ n := by have := Finset.mem_range.mp hm; omega
        simp only [Polynomial.coeff_C_mul_X_pow, hmn.symm, ↓reduceIte]
    rw [hP_coeff, add_sub_assoc, hgeom]
    by_cases hnM : n < M
    · simp only [hnM, ↓reduceIte]; ring
    · simp only [hnM, ↓reduceIte, zero_add]
      exact htail_eq n (by omega)
  have hD1_ps : (D1 : PowerSeries ℂ) = 1 - PowerSeries.X ^ δ := by
    simp [D1, Polynomial.coe_pow]
  have hD2_ps : (D2 : PowerSeries ℂ) = 1 - PowerSeries.C ((q : ℂ) ^ δ) * PowerSeries.X ^ δ := by
    rw [show D2 = 1 - Polynomial.C ((q : ℂ) ^ δ) * Polynomial.X ^ δ from rfl,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X]
  have hmul_eq : (((D1 * D2 : Polynomial ℂ) : PowerSeries ℂ)) * zetaSeries k F hF =
      (L : PowerSeries ℂ) := by
    rw [hzeta_eq, Polynomial.coe_mul, mul_sub, mul_add]
    have h1 : (D1 : PowerSeries ℂ) * (D2 : PowerSeries ℂ) *
        (PowerSeries.C ch * geomSeriesPow ((q : ℂ) ^ δ) δ) =
        PowerSeries.C ch * (D1 : PowerSeries ℂ) := by
      calc (D1 : PowerSeries ℂ) * (D2 : PowerSeries ℂ) *
            (PowerSeries.C ch * geomSeriesPow ((q : ℂ) ^ δ) δ)
          = PowerSeries.C ch * (D1 : PowerSeries ℂ) *
            ((D2 : PowerSeries ℂ) * geomSeriesPow ((q : ℂ) ^ δ) δ) := by ring
        _ = PowerSeries.C ch * (D1 : PowerSeries ℂ) := by
            rw [hD2_ps, one_sub_mul_geomSeriesPow _ hδ, mul_one]
    have h2 : (D1 : PowerSeries ℂ) * (D2 : PowerSeries ℂ) *
        (PowerSeries.C bh * geomSeriesPow 1 δ) =
        PowerSeries.C bh * (D2 : PowerSeries ℂ) := by
      have hinv1 := one_sub_mul_geomSeriesPow 1 hδ
      rw [map_one, one_mul] at hinv1
      calc (D1 : PowerSeries ℂ) * (D2 : PowerSeries ℂ) *
            (PowerSeries.C bh * geomSeriesPow 1 δ)
          = PowerSeries.C bh * (D2 : PowerSeries ℂ) *
            ((D1 : PowerSeries ℂ) * geomSeriesPow 1 δ) := by ring
        _ = PowerSeries.C bh * (D2 : PowerSeries ℂ) := by rw [hD1_ps, hinv1, mul_one]
    rw [h1, h2]
    simp [L, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul]
  have hL0 : L.coeff 0 = 1 := by
    have h0 := congr_arg PowerSeries.constantCoeff hmul_eq
    rw [map_mul, constantCoeff_zetaSeries, mul_one, Polynomial.constantCoeff_coe,
      Polynomial.constantCoeff_coe] at h0
    rw [← h0, Polynomial.coeff_zero_eq_eval_zero]
    simp [D1, D2, zero_pow (by omega : δ ≠ 0)]
  have hLeval : L.eval (q : ℂ)⁻¹ ≠ 0 := by
    have hD2_ev : D2.eval (q : ℂ)⁻¹ = 0 := by
      simp only [D2, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← mul_pow,
        mul_inv_cancel₀ hq0, one_pow, sub_self]
    have hD1_ev : D1.eval (q : ℂ)⁻¹ ≠ 0 := by
      simp only [D1, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X, sub_ne_zero]
      intro h1
      have hnorm := congr_arg norm h1.symm
      rw [norm_one, norm_pow, norm_inv, Complex.norm_natCast] at hnorm
      have hlt : ((q : ℝ)⁻¹) ^ δ < 1 := by
        refine pow_lt_one₀ (by positivity) ?_ (by omega)
        rw [inv_lt_one_iff₀]; right; exact_mod_cast (show 1 < q by omega)
      linarith
    have hL_ev : L.eval (q : ℂ)⁻¹ = ch * D1.eval (q : ℂ)⁻¹ := by
      simp [L, hD2_ev]
    rw [hL_ev]
    exact mul_ne_zero hch_ne hD1_ev
  have hdeg : δ = 1 → L.natDegree ≤ 2 * g := by
    intro hδ1
    by_cases hg : g = 0
    · have hM0 : M = 0 := by simp [M, hg]
      have hP0 : P_small = 0 := by simp [P_small, hM0]
      have hh1 : h = 1 := by
        have h0 := htail_eq 0 (by omega)
        rw [numEffectiveDivisors_zero, Nat.cast_one] at h0
        dsimp [tail, ch, bh] at h0
        simp only [pow_zero, mul_one, hg, Nat.cast_zero, sub_zero, zpow_one] at h0
        have h0' : (h : ℂ) = 1 := by
          have h' := congr_arg (fun z : ℂ ↦ ((q : ℂ) - 1) * z) h0
          field_simp [hqm1] at h'
          exact h'.symm
        exact_mod_cast h0'
      have hL_one : L = 1 := by
        simp only [L, hP0, mul_zero, zero_add, D1, D2, hδ1, pow_one, ch, bh, hh1, hg,
          Nat.cast_one, Nat.cast_zero, sub_zero, zpow_one, one_mul]
        ext k
        rcases k with _ | _ | k
        · simp
          field_simp [hqm1]
        · simp [Polynomial.coeff_C_mul]
          field_simp [hqm1]
          ring
        · simp [Polynomial.coeff_X, Polynomial.coeff_one]
      rw [hL_one, Polynomial.natDegree_one, hg]
    · have hM_eq : M = 2 * g - 1 := by simp [M, hg]
      have hD1_deg : D1.natDegree ≤ 1 := by
        rw [show D1 = 1 - Polynomial.X by simp [D1, hδ1]]
        exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      have hD2_deg : D2.natDegree ≤ 1 := by
        rw [show D2 = 1 - Polynomial.C (q : ℂ) * Polynomial.X by simp [D2, hδ1]]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact Polynomial.natDegree_mul_le.trans (by simp)
      have hP_deg : P_small.natDegree ≤ 2 * g - 2 := by
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.fold_max_le _ |>.mpr ⟨by omega, ?_⟩)
        intro n hn
        have hnlt : n < 2 * g - 1 := by rw [← hM_eq]; exact Finset.mem_range.mp hn
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      have hterm1 : (D1 * D2 * P_small).natDegree ≤ 2 * g := by
        have h12 : (D1 * D2).natDegree ≤ 2 := Polynomial.natDegree_mul_le.trans (by omega)
        exact Polynomial.natDegree_mul_le.trans (by omega)
      have hterm2 : (Polynomial.C ch * D1).natDegree ≤ 2 * g :=
        Polynomial.natDegree_mul_le.trans (by simp; omega)
      have hterm3 : (Polynomial.C bh * D2).natDegree ≤ 2 * g :=
        Polynomial.natDegree_mul_le.trans (by simp; omega)
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le hterm1 hterm2)) hterm3)
  exact ⟨L, hL0, hLeval, hdeg, hmul_eq⟩

/-! ### 3. Algebraic Proof of F. K. Schmidt's Theorem ($\delta(F) = 1$) -/

/-- Substitution $S(T) \mapsto S(T^d)$ in `PowerSeries ℂ`. -/
private noncomputable def substPowSeries (d : ℕ) (S : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ if d ∣ n then PowerSeries.coeff (n / d) S else 0

private lemma constantCoeff_substPowSeries {d : ℕ} (_hd : 1 ≤ d) (S : PowerSeries ℂ) :
    PowerSeries.constantCoeff (substPowSeries d S) = PowerSeries.constantCoeff S := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, substPowSeries, PowerSeries.coeff_mk]
  simp [Nat.zero_div]

private lemma substPowSeries_mul {d : ℕ} (hd : 1 ≤ d) (S T : PowerSeries ℂ) :
    substPowSeries d (S * T) = substPowSeries d S * substPowSeries d T := by
  classical
  have hcoeff_subst : ∀ (U : PowerSeries ℂ) (k : ℕ),
      PowerSeries.coeff k (substPowSeries d U) =
        if d ∣ k then PowerSeries.coeff (k / d) U else 0 :=
    fun U k ↦ PowerSeries.coeff_mk k _
  ext n
  rw [PowerSeries.coeff_mul, hcoeff_subst]
  simp_rw [hcoeff_subst]
  by_cases hdn : d ∣ n
  · simp only [hdn, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hdn
    rw [Nat.mul_div_right m (by omega), PowerSeries.coeff_mul]
    have hsplit : ∑ x ∈ Finset.antidiagonal (d * m),
        (if d ∣ x.1 then PowerSeries.coeff (x.1 / d) S else 0) *
          (if d ∣ x.2 then PowerSeries.coeff (x.2 / d) T else 0) =
      ∑ x ∈ (Finset.antidiagonal (d * m)).filter (fun x ↦ d ∣ x.1 ∧ d ∣ x.2),
        PowerSeries.coeff (x.1 / d) S * PowerSeries.coeff (x.2 / d) T := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h1 : d ∣ x.1 <;> by_cases h2 : d ∣ x.2 <;> simp [h1, h2]
    rw [hsplit]
    refine (Finset.sum_bij (fun ab _ ↦ (d * ab.1, d * ab.2))
      (fun ab hab ↦ ?_) (fun ab₁ _ ab₂ _ h ↦ ?_) (fun x hx ↦ ?_) (fun ab _ ↦ ?_))
    · rw [Finset.mem_filter, Finset.mem_antidiagonal]
      have hab' := Finset.mem_antidiagonal.mp hab
      exact ⟨by dsimp; rw [← mul_add, hab'], dvd_mul_right d ab.1, dvd_mul_right d ab.2⟩
    · have h1 := congr_arg Prod.fst h
      have h2 := congr_arg Prod.snd h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by omega) h1)
        (Nat.eq_of_mul_eq_mul_left (by omega) h2)
    · rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
      obtain ⟨hsum, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
      refine ⟨(a, b), Finset.mem_antidiagonal.mpr (by nlinarith), by ext <;> simp [ha, hb]⟩
    · rw [Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
  · simp only [hdn, ↓reduceIte]
    refine (Finset.sum_eq_zero fun x hx ↦ ?_).symm
    have hsum := Finset.mem_antidiagonal.mp hx
    by_cases h1 : d ∣ x.1
    · have h2 : ¬ d ∣ x.2 := fun h2 ↦ hdn (by rw [← hsum]; exact dvd_add h1 h2)
      simp [h2]
    · simp [h1]

private lemma X_mul_derivative_substPowSeries {d : ℕ} (hd : 1 ≤ d) (S : PowerSeries ℂ) :
    PowerSeries.X * PowerSeries.derivative (substPowSeries d S) =
      PowerSeries.C (d : ℂ) * substPowSeries d (PowerSeries.X * PowerSeries.derivative S) := by
  ext n
  rcases n with _ | n'
  · simp [substPowSeries]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
      substPowSeries, PowerSeries.coeff_mk, substPowSeries, PowerSeries.coeff_mk]
    by_cases hdn : d ∣ n' + 1
    · simp only [hdn, ↓reduceIte]
      obtain ⟨m, hm⟩ := hdn
      have hm_pos : 1 ≤ m := by
        rcases m with _ | m
        · simp at hm
        · omega
      have hdiv : (n' + 1) / d = m := by rw [hm, Nat.mul_div_right m (by omega)]
      rw [hdiv]
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      have hcast : ((n' : ℂ) + 1) = (d : ℂ) * ((m' : ℂ) + 1) := by
        have hnat : n' + 1 = d * (m' + 1) := hm
        exact_mod_cast hnat
      rw [hcast]; ring
    · simp [hdn]

private lemma substPowSeries_coe_poly {d : ℕ} (hd : 1 ≤ d) (P : Polynomial ℂ) :
    substPowSeries d (P : PowerSeries ℂ) =
      ((P.comp (Polynomial.X ^ d) : Polynomial ℂ) : PowerSeries ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : substPowSeries d ((p : PowerSeries ℂ) + (q : PowerSeries ℂ)) =
        substPowSeries d (p : PowerSeries ℂ) + substPowSeries d (q : PowerSeries ℂ) := by
      ext n; simp [substPowSeries]; split_ifs <;> simp
    rw [Polynomial.coe_add, hadd, hp, hq, Polynomial.add_comp, Polynomial.coe_add]
  | monomial k c =>
    ext n
    rw [substPowSeries, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_coe,
      Polynomial.monomial_comp, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hdn : d ∣ n
    · simp only [hdn, ↓reduceIte]
      by_cases hEq : d * k = n
      · have hk : k = n / d := by rw [← hEq, Nat.mul_div_right k (by omega)]
        have hdk : d * (n / d) = n := Nat.mul_div_cancel' hdn
        simp only [hk, hdk, ↓reduceIte]
      · have hk : k ≠ n / d := by
          intro h; apply hEq; rw [h, Nat.mul_div_cancel' hdn]
        simp only [hEq, hk, ↓reduceIte]
    · simp only [hdn, ↓reduceIte]
      have hne : d * k ≠ n := fun h ↦ hdn ⟨k, h.symm⟩
      simp only [hne, ↓reduceIte]

private lemma eq_of_logDeriv_eq {U V W : PowerSeries ℂ}
    (hU0 : PowerSeries.constantCoeff U = 1) (hV0 : PowerSeries.constantCoeff V = 1)
    (hW0 : PowerSeries.constantCoeff W = 0)
    (hU : PowerSeries.X * PowerSeries.derivative U = U * W)
    (hV : PowerSeries.X * PowerSeries.derivative V = V * W) : U = V := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n'
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, hU0, hV0]
    · have hUn := congr_arg (PowerSeries.coeff (n' + 1)) hU
      have hVn := congr_arg (PowerSeries.coeff (n' + 1)) hV
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        PowerSeries.coeff_mul] at hUn hVn
      have hsum : ∑ x ∈ Finset.antidiagonal (n' + 1),
            PowerSeries.coeff x.1 U * PowerSeries.coeff x.2 W =
          ∑ x ∈ Finset.antidiagonal (n' + 1),
            PowerSeries.coeff x.1 V * PowerSeries.coeff x.2 W := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hsum_x := Finset.mem_antidiagonal.mp hx
        rcases eq_or_ne x.2 0 with hx2 | hx2
        · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff, hW0, mul_zero, mul_zero]
        · rw [ih x.1 (by omega)]
      have hmul : PowerSeries.coeff (n' + 1) U * ((n' : ℂ) + 1) =
          PowerSeries.coeff (n' + 1) V * ((n' : ℂ) + 1) := by
        rw [hUn, hVn, hsum]
      have hn_ne : ((n' : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n'
      exact mul_right_cancel₀ hn_ne hmul

private lemma X_mul_derivative_pow (S : PowerSeries ℂ) (d : ℕ) :
    PowerSeries.X * PowerSeries.derivative (S ^ d) =
      PowerSeries.C (d : ℂ) * S ^ (d - 1) * (PowerSeries.X * PowerSeries.derivative S) := by
  rcases d with _ | d'
  · simp
  · rw [PowerSeries.derivative_pow, Nat.add_sub_cancel]
    have hC : (((d' + 1 : ℕ) : PowerSeries ℂ)) = PowerSeries.C ((d' + 1 : ℕ) : ℂ) := by simp
    rw [hC]; ring

/-- Transitivity of `constantCompositum = ⊤` along a tower of constant extensions. -/
private lemma constantCompositum_top_trans {F k₁ F₁ k₂ F₂ : Type*}
    [Field F] [Field k₁] [Field F₁] [Field k₂] [Field F₂]
    [Algebra F F₁] [Algebra k₁ F₁]
    [Algebra k₁ k₂] [Algebra F₁ F₂] [Algebra k₂ F₂]
    [Algebra k₁ F₂] [IsScalarTower k₁ F₁ F₂] [IsScalarTower k₁ k₂ F₂]
    [Algebra F F₂] [IsScalarTower F F₁ F₂]
    (h1 : constantCompositum F k₁ F₁ = ⊤) (h2 : constantCompositum F₁ k₂ F₂ = ⊤) :
    constantCompositum F k₂ F₂ = ⊤ := by
  rw [eq_top_iff]; intro z _
  have hz : z ∈ constantCompositum F₁ k₂ F₂ := by rw [h2]; trivial
  have hle : constantCompositum F₁ k₂ F₂ ≤
      (constantCompositum F k₂ F₂).toSubfield.toIntermediateField (fun a ↦ by
        have ha : a ∈ constantCompositum F k₁ F₁ := by rw [h1]; trivial
        let C1 := (constantCompositum F k₁ F₁).map (IsScalarTower.toAlgHom F F₁ F₂)
        have hC1_le : C1 ≤ constantCompositum F k₂ F₂ := by
          intro w hw
          obtain ⟨u, hu, rfl⟩ := hw
          have hsub : constantCompositum F k₁ F₁ ≤
              (constantCompositum F k₂ F₂).comap (IsScalarTower.toAlgHom F F₁ F₂) := by
            rw [constantCompositum_le_iff]
            intro c
            change algebraMap F₁ F₂ (algebraMap k₁ F₁ c) ∈ constantCompositum F k₂ F₂
            have heq : algebraMap F₁ F₂ (algebraMap k₁ F₁ c) =
                algebraMap k₂ F₂ (algebraMap k₁ k₂ c) := by
              rw [← IsScalarTower.algebraMap_apply k₁ F₁ F₂,
                ← IsScalarTower.algebraMap_apply k₁ k₂ F₂]
            rw [heq]
            exact algebraMap_mem_constantCompositum F k₂ F₂ (algebraMap k₁ k₂ c)
          exact hsub hu
        exact hC1_le ⟨a, ha, rfl⟩) := by
    rw [constantCompositum_le_iff]
    intro c
    exact algebraMap_mem_constantCompositum F k₂ F₂ c
  exact hle hz

/-- Helper with opaque `k_δ` and `F_δ` computing `placeTraceSum` under a degree-`δ` constant
extension, avoiding nested `IntermediateField` typeclass timeouts. -/
private lemma placeTraceSum_constExt_eq
    {k F k_δ F_δ : Type*} [Field k] [Fintype k] [Field F] [Field k_δ] [Fintype k_δ] [Field F_δ]
    [Algebra k F] [Algebra k k_δ] [Algebra k F_δ] [Algebra F F_δ] [Algebra k_δ F_δ]
    [IsScalarTower k F F_δ] [IsScalarTower k k_δ F_δ]
    [FiniteDimensional k k_δ]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hF_δ : IsFunctionField k_δ F_δ) (hex_δ : IsIntegrallyClosedIn k_δ F_δ)
    (hcomp_δ : constantCompositum F k_δ F_δ = ⊤)
    {δ t : ℕ} (hδ_pos : 1 ≤ δ) (ht : 1 ≤ t) (hcard_δ : Fintype.card k_δ = Fintype.card k ^ δ) :
    placeTraceSum k_δ F_δ hF_δ t = placeTraceSum k F hF (δ * t) := by
  classical
  have : Algebra.IsAlgebraic k k_δ := Algebra.IsAlgebraic.of_finite k k_δ
  obtain ⟨F'', k'', hfd'', _, hcomp'', _, _, hcard'', htr''⟩ :=
    exists_constExt_card_eq_pow hF_δ hex_δ (m := t) ht
  have : FiniteDimensional k_δ k'' := hfd''
  have : Finite k'' := Module.finite_of_finite k_δ
  let : Fintype k'' := Fintype.ofFinite k''
  let : Algebra k k'' := ((algebraMap k_δ k'').comp (algebraMap k k_δ)).toAlgebra
  let : Algebra F F'' := ((algebraMap F_δ F'').comp (algebraMap F F_δ)).toAlgebra
  let : Algebra k F'' := ((algebraMap F_δ F'').comp (algebraMap k F_δ)).toAlgebra
  have : IsScalarTower k k_δ k'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F F_δ F'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k F F'' := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap F_δ F'' (algebraMap k F_δ c) =
      algebraMap F_δ F'' (algebraMap F F_δ (algebraMap k F c))
    rw [IsScalarTower.algebraMap_apply k F F_δ]
  have : IsScalarTower k F_δ F'' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k k'' F'' := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap F_δ F'' (algebraMap k F_δ c) =
      algebraMap k'' F'' (algebraMap k_δ k'' (algebraMap k k_δ c))
    rw [IsScalarTower.algebraMap_apply k k_δ F_δ, ← IsScalarTower.algebraMap_apply k_δ F_δ F'',
      ← IsScalarTower.algebraMap_apply k_δ k'' F'']
  have : FiniteDimensional k k'' := Module.Finite.trans k_δ k''
  have : Algebra.IsAlgebraic k k'' := Algebra.IsAlgebraic.of_finite k k''
  have hcomp_tot : constantCompositum F k'' F'' = ⊤ :=
    constantCompositum_top_trans (k₁ := k_δ) (k₂ := k'') hcomp_δ hcomp''
  have hcard_tot : Fintype.card k'' = Fintype.card k ^ (δ * t) := by
    rw [← Nat.card_eq_fintype_card, hcard'', hcard_δ, ← pow_mul]
  have htr_tot := numPlacesDegOne_eq_placeTraceSum_of_constantCompositum hF hex hcomp_tot
    (m := δ * t) (by nlinarith) hcard_tot
  rw [← htr'', htr_tot]

/-- **F. K. Schmidt's theorem**: every algebraic function field $F / \mathbb{F}_q$ over a finite
field with exact constant field $\mathbb{F}_q$ has a divisor of degree $1$,
i.e., $\delta(F) = 1$. -/
private theorem minPosDivisorDegree_eq_one {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    minPosDivisorDegree hF = 1 := by
  classical
  let : Fintype k := Fintype.ofFinite k
  let δ := minPosDivisorDegree hF
  have hδ_pos : 1 ≤ δ := minPosDivisorDegree_pos hF
  let q := Fintype.card k
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  by_contra hne1
  have hδ2 : 2 ≤ δ := by omega
  -- Extend constants by degree `δ`.
  obtain ⟨F_δ, k_δ, hfd_δ, _, hcomp_δ, hex_δ, _, hcard_δ, _⟩ :=
    exists_constExt_card_eq_pow hF hex (m := δ) hδ_pos
  have : FiniteDimensional k k_δ := hfd_δ
  have : Finite k_δ := Module.finite_of_finite k
  let : Fintype k_δ := Fintype.ofFinite k_δ
  have : Algebra.IsAlgebraic k k_δ := Algebra.IsAlgebraic.of_finite k k_δ
  have hF_δ : IsFunctionField k_δ F_δ := hF.of_constantCompositum_eq_top hcomp_δ
  have hcard_δ' : Fintype.card k_δ = q ^ δ := by
    simpa [Nat.card_eq_fintype_card] using hcard_δ
  -- For every `t ≥ 1`, `N_t(F_δ) = N_{δ t}(F)`.
  have htrace_δ : ∀ t : ℕ, 1 ≤ t →
      placeTraceSum k_δ F_δ hF_δ t = placeTraceSum k F hF (δ * t) := fun t ht ↦
    placeTraceSum_constExt_eq hF hex hF_δ hex_δ hcomp_δ hδ_pos ht hcard_δ'
  -- Compare logarithmic derivatives to deduce `substPowSeries δ Z_{F_δ} = Z_F ^ δ`.
  have hZ_eq : substPowSeries δ (zetaSeries k_δ F_δ hF_δ) = (zetaSeries k F hF) ^ δ := by
    let W : PowerSeries ℂ :=
      PowerSeries.mk (fun m ↦ if m = 0 then 0 else (δ : ℂ) * (placeTraceSum k F hF m : ℂ))
    have hW0 : PowerSeries.constantCoeff W = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; simp
    have hU : PowerSeries.X * PowerSeries.derivative (substPowSeries δ (zetaSeries k_δ F_δ hF_δ)) =
        substPowSeries δ (zetaSeries k_δ F_δ hF_δ) * W := by
      rw [X_mul_derivative_substPowSeries hδ_pos, zetaSeries_euler_logDeriv hF_δ,
        substPowSeries_mul hδ_pos]
      rw [mul_left_comm]
      congr 1
      ext m
      rw [PowerSeries.coeff_C_mul, substPowSeries, PowerSeries.coeff_mk]
      have hWm : PowerSeries.coeff m W =
          if m = 0 then 0 else (δ : ℂ) * (placeTraceSum k F hF m : ℂ) :=
        PowerSeries.coeff_mk m _
      rw [hWm]
      rcases eq_or_ne m 0 with rfl | hm
      · simp [Nat.zero_div]
      · simp only [hm, ↓reduceIte]
        by_cases hdm : δ ∣ m
        · simp only [hdm, ↓reduceIte, PowerSeries.coeff_mk]
          have hdiv_pos : 1 ≤ m / δ :=
            Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdm) (by omega)
          have hdiv_ne : m / δ ≠ 0 := by omega
          simp only [hdiv_ne, ↓reduceIte]
          rw [htrace_δ (m / δ) hdiv_pos, Nat.mul_div_cancel' hdm]
        · simp only [hdm, ↓reduceIte, mul_zero]
          rw [placeTraceSum_eq_zero_of_not_dvd hF hdm, Nat.cast_zero, mul_zero]
    have hV : PowerSeries.X * PowerSeries.derivative ((zetaSeries k F hF) ^ δ) =
        (zetaSeries k F hF) ^ δ * W := by
      rw [X_mul_derivative_pow, zetaSeries_euler_logDeriv hF]
      have hpow : (zetaSeries k F hF) ^ (δ - 1) * zetaSeries k F hF =
          (zetaSeries k F hF) ^ δ := by
        rw [← pow_succ, Nat.sub_add_cancel hδ_pos]
      have hW_eq : PowerSeries.C (δ : ℂ) *
          PowerSeries.mk (fun m ↦ if m = 0 then 0 else (placeTraceSum k F hF m : ℂ)) = W := by
        ext m; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        split_ifs <;> simp
      calc PowerSeries.C (δ : ℂ) * zetaSeries k F hF ^ (δ - 1) *
            (zetaSeries k F hF *
              PowerSeries.mk (fun m ↦ if m = 0 then 0 else (placeTraceSum k F hF m : ℂ)))
          = (zetaSeries k F hF ^ (δ - 1) * zetaSeries k F hF) *
            (PowerSeries.C (δ : ℂ) *
              PowerSeries.mk (fun m ↦ if m = 0 then 0 else (placeTraceSum k F hF m : ℂ))) := by ring
        _ = zetaSeries k F hF ^ δ * W := by rw [hpow, hW_eq]
    exact eq_of_logDeriv_eq
      (by rw [constantCoeff_substPowSeries hδ_pos, constantCoeff_zetaSeries])
      (by rw [map_pow, constantCoeff_zetaSeries, one_pow]) hW0 hU hV
  -- Rationality polynomials `L` for `F` and `L'` for `F_δ`.
  obtain ⟨L, _, hL_ev, _, hL_eq⟩ := exists_L_poly_delta hF hex
  obtain ⟨L', _, _, _, hL'_eq⟩ := exists_L_poly_delta hF_δ hex_δ
  let δ' := minPosDivisorDegree hF_δ
  have hδ'_pos : 1 ≤ δ' := minPosDivisorDegree_pos hF_δ
  -- Apply `substPowSeries δ` to `hL'_eq`, and raise `hL_eq` to power `δ`.
  have h1 := congr_arg (substPowSeries δ) hL'_eq
  rw [substPowSeries_mul hδ_pos, substPowSeries_coe_poly hδ_pos, substPowSeries_coe_poly hδ_pos,
    hZ_eq] at h1
  have h2 := congr_arg (· ^ δ) hL_eq
  rw [mul_pow, ← Polynomial.coe_pow, ← Polynomial.coe_pow] at h2
  -- Eliminate `zetaSeries ^ δ` (a unit in `PowerSeries ℂ`) to obtain a polynomial identity.
  let D1 : Polynomial ℂ := 1 - Polynomial.X ^ δ
  let D2 : Polynomial ℂ := 1 - Polynomial.C ((q : ℂ) ^ δ) * Polynomial.X ^ δ
  let E1 : Polynomial ℂ := 1 - Polynomial.X ^ (δ * δ')
  let E2 : Polynomial ℂ := 1 - Polynomial.C ((q : ℂ) ^ (δ * δ')) * Polynomial.X ^ (δ * δ')
  have hcomp_D' : (((1 - Polynomial.X ^ δ') *
      (1 - Polynomial.C ((Fintype.card k_δ : ℂ) ^ δ') * Polynomial.X ^ δ') :
      Polynomial ℂ).comp (Polynomial.X ^ δ)) = E1 * E2 := by
    simp only [E1, E2, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, ← pow_mul, hcard_δ',
      Nat.cast_pow]
  rw [hcomp_D'] at h1
  let Q : Polynomial ℂ := L'.comp (Polynomial.X ^ δ)
  have hps_eq : (((E1 * E2 * L ^ δ : Polynomial ℂ) : PowerSeries ℂ)) =
      (((D1 * D2) ^ δ * Q : Polynomial ℂ) : PowerSeries ℂ) := by
    have hZ_unit : IsUnit ((zetaSeries k F hF) ^ δ) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_pow, constantCoeff_zetaSeries, one_pow]
      exact isUnit_one
    refine hZ_unit.mul_right_cancel ?_
    calc (((E1 * E2 * L ^ δ : Polynomial ℂ) : PowerSeries ℂ)) * (zetaSeries k F hF) ^ δ
        = (((E1 * E2 : Polynomial ℂ) : PowerSeries ℂ) * (zetaSeries k F hF) ^ δ) *
          (((L ^ δ : Polynomial ℂ) : PowerSeries ℂ)) := by rw [Polynomial.coe_mul]; ring
      _ = ((Q : PowerSeries ℂ)) * (((D1 * D2) ^ δ : Polynomial ℂ) : PowerSeries ℂ) *
          (zetaSeries k F hF) ^ δ := by rw [h1, ← h2]; ring
      _ = ((((D1 * D2) ^ δ * Q : Polynomial ℂ) : PowerSeries ℂ)) * (zetaSeries k F hF) ^ δ := by
          rw [Polynomial.coe_mul]; ring
  have hpoly_eq : E1 * E2 * L ^ δ = (D1 * D2) ^ δ * Q := by
    ext n
    have := congr_arg (PowerSeries.coeff n) hps_eq
    simpa only [Polynomial.coeff_coe] using this
  -- Factor `1 - C q * X` out of `E2` and `D2`, cancel once, and evaluate at `q⁻¹`.
  let u : Polynomial ℂ := Polynomial.C (q : ℂ) * Polynomial.X
  have h1_sub_u : 1 - u ≠ 0 := by
    intro h0
    have := congr_arg (Polynomial.eval 0) h0
    simp [u] at this
  have hE2_fac : E2 = (1 - u) * ∑ j ∈ Finset.range (δ * δ'), u ^ j := by
    have hgeom := geom_sum_mul u (δ * δ')
    have hu_pow : u ^ (δ * δ') = Polynomial.C ((q : ℂ) ^ (δ * δ')) * Polynomial.X ^ (δ * δ') := by
      simp [u, mul_pow]
    have h1 : (1 - u) * ∑ j ∈ Finset.range (δ * δ'), u ^ j = 1 - u ^ (δ * δ') := by
      linear_combination -hgeom
    rw [h1, hu_pow]
  have hD2_fac : D2 = (1 - u) * ∑ j ∈ Finset.range δ, u ^ j := by
    have hgeom := geom_sum_mul u δ
    have hu_pow : u ^ δ = Polynomial.C ((q : ℂ) ^ δ) * Polynomial.X ^ δ := by
      simp [u, mul_pow]
    have h1 : (1 - u) * ∑ j ∈ Finset.range δ, u ^ j = 1 - u ^ δ := by
      linear_combination -hgeom
    rw [h1, hu_pow]
  have hD2_pow : D2 ^ δ = (1 - u) * ((1 - u) ^ (δ - 1) * (∑ j ∈ Finset.range δ, u ^ j) ^ δ) := by
    rw [hD2_fac, mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hδ_pos]
  rw [hE2_fac, mul_pow, hD2_pow] at hpoly_eq
  have hcancel : E1 * (∑ j ∈ Finset.range (δ * δ'), u ^ j) * L ^ δ =
      D1 ^ δ * ((1 - u) ^ (δ - 1) * (∑ j ∈ Finset.range δ, u ^ j) ^ δ) * Q := by
    apply mul_left_cancel₀ h1_sub_u
    linear_combination hpoly_eq
  have hev := congr_arg (Polynomial.eval (q : ℂ)⁻¹) hcancel
  have hu_ev : u.eval (q : ℂ)⁻¹ = 1 := by simp [u, mul_inv_cancel₀ hq0]
  have hrhs0 : (D1 ^ δ * ((1 - u) ^ (δ - 1) * (∑ j ∈ Finset.range δ, u ^ j) ^ δ) * Q).eval
      (q : ℂ)⁻¹ = 0 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      hu_ev, sub_self, zero_pow (by omega : δ - 1 ≠ 0), zero_mul, mul_zero]
  rw [hrhs0] at hev
  have hsum_ev : (∑ j ∈ Finset.range (δ * δ'), u ^ j).eval (q : ℂ)⁻¹ = ((δ * δ' : ℕ) : ℂ) := by
    rw [show (∑ j ∈ Finset.range (δ * δ'), u ^ j).eval (q : ℂ)⁻¹ =
      ∑ j ∈ Finset.range (δ * δ'), (u ^ j).eval (q : ℂ)⁻¹ from
        map_sum (Polynomial.evalRingHom (q : ℂ)⁻¹) _ _]
    simp [Polynomial.eval_pow, hu_ev]
  have hE1_ev : E1.eval (q : ℂ)⁻¹ ≠ 0 := by
    simp only [E1, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, sub_ne_zero]
    intro h1
    have hnorm := congr_arg norm h1.symm
    rw [norm_one, norm_pow, norm_inv, Complex.norm_natCast] at hnorm
    have hlt : ((q : ℝ)⁻¹) ^ (δ * δ') < 1 := by
      refine pow_lt_one₀ (by positivity) ?_ (by nlinarith)
      rw [inv_lt_one_iff₀]; right; exact_mod_cast (show 1 < q by omega)
    linarith
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, hsum_ev] at hev
  exact mul_ne_zero (mul_ne_zero hE1_ev (by exact_mod_cast (show δ * δ' ≠ 0 by nlinarith)))
    (pow_ne_zero δ hL_ev) hev

/-! ### 4. The $L$-Polynomial and the Hasse–Weil Bound -/

/-- Rationality of the zeta series $Z_F(T)$ with exact $L$-polynomial $L_F \in \mathbb{C}[T]$
of degree $\le 2 g(F)$ and $L_F(0) = 1$. -/
theorem exists_L_poly_exact {k F : Type*} [Field k] [Fintype k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ L : Polynomial ℂ,
      L.coeff 0 = 1 ∧
      L.natDegree ≤ 2 * genus k F ∧
      (((1 - Polynomial.X) * (1 - Polynomial.C (Fintype.card k : ℂ) * Polynomial.X) :
        Polynomial ℂ) : PowerSeries ℂ) * zetaSeries k F hF = (L : PowerSeries ℂ) := by
  have hδ1 : minPosDivisorDegree hF = 1 := minPosDivisorDegree_eq_one hF hex
  obtain ⟨L, hL0, _, hdeg, hmul⟩ := exists_L_poly_delta hF hex
  refine ⟨L, hL0, hdeg hδ1, ?_⟩
  simpa [hδ1] using hmul

/-- **The Hasse–Weil Theorem** for algebraic function fields over finite fields:
if $F / k$ is an algebraic function field over a finite field $k$ of cardinality $q$ with exact
constant field $k$, then $|N_1(F / k) - (q + 1)| \le 2 g(F) \sqrt{q}$. -/
theorem hasse_weil_bound {k F : Type*} [Field k] [Fintype k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    |(numPlacesDegOne k F : ℝ) - ((Fintype.card k : ℝ) + 1)| ≤
      2 * (genus k F : ℝ) * Real.sqrt (Fintype.card k : ℝ) := by
  classical
  let q := Fintype.card k
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨L, hL0, hLdeg, hLmul⟩ := exists_L_poly_exact hF hex
  -- Express the logarithmic derivative of `L` via `placeTraceSum`.
  let t : ℕ → ℂ := fun m ↦ if m = 0 then 0 else 1 + (q : ℂ) ^ m - (placeTraceSum k F hF m : ℂ)
  have ht0 : t 0 = 0 := by simp [t]
  have hlog : ((L : Polynomial ℂ) : PowerSeries ℂ) * PowerSeries.mk t =
      -PowerSeries.X * ((Polynomial.derivative L : Polynomial ℂ) : PowerSeries ℂ) := by
    let P1 : Polynomial ℂ := 1 - Polynomial.X
    let P2 : Polynomial ℂ := 1 - Polynomial.C (q : ℂ) * Polynomial.X
    let s1 : PowerSeries ℂ := PowerSeries.mk fun m ↦ if m = 0 then 0 else (1 : ℂ)
    let sq : PowerSeries ℂ := PowerSeries.mk fun m ↦ if m = 0 then 0 else (q : ℂ) ^ m
    let W : PowerSeries ℂ :=
      PowerSeries.mk fun m ↦ if m = 0 then 0 else (placeTraceSum k F hF m : ℂ)
    have ht_eq : PowerSeries.mk t = s1 + sq - W := by
      ext m; simp [t, s1, sq, W]; split_ifs <;> simp
    have hP1_s1 : (P1 : PowerSeries ℂ) * s1 = PowerSeries.X := by
      ext m
      rw [show (P1 : PowerSeries ℂ) = 1 - PowerSeries.X by simp [P1], sub_mul, one_mul, map_sub]
      rcases m with _ | m'
      · simp [s1]
      · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
        rcases m' with _ | m'' <;> simp [s1]
    have hP2_sq : (P2 : PowerSeries ℂ) * sq = PowerSeries.C (q : ℂ) * PowerSeries.X := by
      ext m
      have hP2_coe : (P2 : PowerSeries ℂ) = 1 - PowerSeries.C (q : ℂ) * PowerSeries.X := by
        rw [show P2 = 1 - Polynomial.C (q : ℂ) * Polynomial.X from rfl,
          Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
          Polynomial.coe_X]
      rw [hP2_coe, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul]
      rcases m with _ | m'
      · simp [sq]
      · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
        rcases m' with _ | m''
        · simp [sq]
        · simp [sq, pow_succ']
    have hder_L : PowerSeries.X * PowerSeries.derivative (L : PowerSeries ℂ) =
        PowerSeries.X * ((Polynomial.derivative L : Polynomial ℂ) : PowerSeries ℂ) := by
      congr 1
      ext n
      rw [PowerSeries.coeff_derivative, Polynomial.coeff_coe, Polynomial.coeff_coe,
        Polynomial.coeff_derivative]
    have hder := congr_arg (fun s : PowerSeries ℂ ↦ PowerSeries.X * PowerSeries.derivative s) hLmul
    rw [hder_L, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add] at hder
    have hder_P :
        PowerSeries.X * PowerSeries.derivative ((P1 * P2 : Polynomial ℂ) : PowerSeries ℂ) =
        -((P1 * P2 : Polynomial ℂ) : PowerSeries ℂ) * (s1 + sq) := by
      have hd1 : PowerSeries.derivative (P1 : PowerSeries ℂ) = -1 := by
        rw [show (P1 : PowerSeries ℂ) = 1 - PowerSeries.X by simp [P1], map_sub,
          PowerSeries.derivative_one, PowerSeries.derivative_X, zero_sub]
      have hd2 : PowerSeries.derivative (P2 : PowerSeries ℂ) = -PowerSeries.C (q : ℂ) := by
        have hP2_coe : (P2 : PowerSeries ℂ) = 1 - PowerSeries.C (q : ℂ) * PowerSeries.X := by
          rw [show P2 = 1 - Polynomial.C (q : ℂ) * Polynomial.X from rfl,
            Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
            Polynomial.coe_X]
        rw [hP2_coe, map_sub, PowerSeries.derivative_one, Derivation.leibniz, smul_eq_mul,
          smul_eq_mul, PowerSeries.derivative_C, PowerSeries.derivative_X, mul_one, mul_zero,
          add_zero, zero_sub]
      rw [Polynomial.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd1, hd2]
      calc PowerSeries.X * ((P1 : PowerSeries ℂ) * -PowerSeries.C (q : ℂ) +
              (P2 : PowerSeries ℂ) * -1)
          = -((P1 : PowerSeries ℂ) * (PowerSeries.C (q : ℂ) * PowerSeries.X) +
              (P2 : PowerSeries ℂ) * PowerSeries.X) := by ring
        _ = -((P1 : PowerSeries ℂ) * ((P2 : PowerSeries ℂ) * sq) +
              (P2 : PowerSeries ℂ) * ((P1 : PowerSeries ℂ) * s1)) := by rw [← hP2_sq, ← hP1_s1]
        _ = -((P1 : PowerSeries ℂ) * (P2 : PowerSeries ℂ)) * (s1 + sq) := by ring
    have hZ_log := zetaSeries_euler_logDeriv hF
    have hstep1 : PowerSeries.X * (((P1 * P2 : Polynomial ℂ) : PowerSeries ℂ) *
        PowerSeries.derivative (zetaSeries k F hF)) = (L : PowerSeries ℂ) * W := by
      calc PowerSeries.X * (((P1 * P2 : Polynomial ℂ) : PowerSeries ℂ) *
              PowerSeries.derivative (zetaSeries k F hF))
          = ((P1 * P2 : Polynomial ℂ) : PowerSeries ℂ) *
            (PowerSeries.X * PowerSeries.derivative (zetaSeries k F hF)) := by ring
        _ = ((P1 * P2 : Polynomial ℂ) : PowerSeries ℂ) * (zetaSeries k F hF * W) := by rw [hZ_log]
        _ = (((P1 * P2 : Polynomial ℂ) : PowerSeries ℂ) * zetaSeries k F hF) * W := by ring
        _ = (L : PowerSeries ℂ) * W := by rw [hLmul]
    have hstep2 : PowerSeries.X * (zetaSeries k F hF *
        PowerSeries.derivative ((P1 * P2 : Polynomial ℂ) : PowerSeries ℂ)) =
        -(L : PowerSeries ℂ) * (s1 + sq) := by
      calc PowerSeries.X * (zetaSeries k F hF *
              PowerSeries.derivative ((P1 * P2 : Polynomial ℂ) : PowerSeries ℂ))
          = zetaSeries k F hF *
            (PowerSeries.X *
              PowerSeries.derivative ((P1 * P2 : Polynomial ℂ) : PowerSeries ℂ)) := by
              ring
        _ = zetaSeries k F hF * (-((P1 * P2 : Polynomial ℂ) : PowerSeries ℂ) * (s1 + sq)) := by
              rw [hder_P]
        _ = -(((P1 * P2 : Polynomial ℂ) : PowerSeries ℂ) * zetaSeries k F hF) * (s1 + sq) := by
              ring
        _ = -(L : PowerSeries ℂ) * (s1 + sq) := by rw [hLmul]
    rw [hstep1, hstep2] at hder
    rw [ht_eq]
    linear_combination -hder
  -- Identify `t m` with the `m`-th reciprocal-root power sum of `L`.
  let R := MultiplicativeShiftSum.reciprocalRoots L
  have ht_eq_ps : ∀ m : ℕ, t m = MultiplicativeShiftSum.reciprocalRootPowerSum R m :=
    MultiplicativeShiftSum.eq_reciprocalRootPowerSum_of_logDeriv_eq hL0 ht0 hlog
  -- Apply two-sided Bombieri–Weil trace bound + power-sum amplification on `R' = R^(2d)`.
  obtain ⟨d, C, hd_pos, hC_nn, hbound⟩ := exists_trace_sum_two_sided_bound hF hex
  let R' : Multiset ℂ := R.map (fun α ↦ α ^ (2 * d))
  have hR'_ps : ∀ n : ℕ, 1 ≤ n →
      ‖MultiplicativeShiftSum.reciprocalRootPowerSum R' n‖ ≤ C * ((q : ℝ) ^ d) ^ n := by
    intro n hn
    have hsum_eq : MultiplicativeShiftSum.reciprocalRootPowerSum R' n =
        MultiplicativeShiftSum.reciprocalRootPowerSum R (2 * d * n) := by
      rw [MultiplicativeShiftSum.reciprocalRootPowerSum_of_ne_zero R' (by omega),
        MultiplicativeShiftSum.reciprocalRootPowerSum_of_ne_zero R (by nlinarith)]
      simp only [R', Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun α _ ↦ by dsimp only [Function.comp_apply]; rw [← pow_mul]
    rw [hsum_eq, ← ht_eq_ps (2 * d * n)]
    have hne : 2 * d * n ≠ 0 := by nlinarith
    simp only [t, hne, ↓reduceIte]
    have hreal : (1 : ℂ) + (q : ℂ) ^ (2 * d * n) - (placeTraceSum k F hF (2 * d * n) : ℂ) =
        (((1 : ℝ) + (q : ℝ) ^ (2 * d * n) - (placeTraceSum k F hF (2 * d * n) : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, add_comm (1 : ℝ),
      ← pow_mul]
    exact hbound n hn
  have hroots_le : ∀ α ∈ R, ‖α‖ ≤ Real.sqrt (q : ℝ) := by
    intro α hα
    have hα' : α ^ (2 * d) ∈ R' := Multiset.mem_map.mpr ⟨α, hα, rfl⟩
    have hamp := MultiplicativeShiftSum.norm_mem_le_of_powerSum_bound hC_nn
      (by positivity : (0 : ℝ) < (q : ℝ) ^ d) hR'_ps hα'
    rw [norm_pow] at hamp
    have hsqrt_pow : (Real.sqrt (q : ℝ)) ^ (2 * d) = (q : ℝ) ^ d := by
      rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg q)]
    rw [← hsqrt_pow] at hamp
    by_contra hgt
    push Not at hgt
    have hstrict : (Real.sqrt (q : ℝ)) ^ (2 * d) < ‖α‖ ^ (2 * d) :=
      pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by omega)
    linarith
  have h1 := MultiplicativeShiftSum.norm_reciprocalRootPowerSum_le_of_norm_le hroots_le le_rfl
  rw [pow_one, ← ht_eq_ps 1] at h1
  simp only [t, one_ne_zero, ↓reduceIte, pow_one, placeTraceSum_one] at h1
  have hreal1 : (1 : ℂ) + (q : ℂ) - (numPlacesDegOne k F : ℂ) =
      (((1 : ℝ) + (q : ℝ) - (numPlacesDegOne k F : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hreal1, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, add_comm (1 : ℝ)] at h1
  have hcard_R : (R.card : ℝ) ≤ 2 * (genus k F : ℝ) := by
    rw [MultiplicativeShiftSum.card_reciprocalRoots L]
    exact_mod_cast hLdeg
  exact h1.trans (mul_le_mul_of_nonneg_right hcard_R (Real.sqrt_nonneg _))

end Papers.arxiv_2402_11915

