module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Chatterjee, Sonika Dhillon, "Special
   values of derivatives of certain $L$-functions", arXiv:2408.13737,
   https://arxiv.org/abs/2408.13737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2408_13737.Defs

import PaperLib.NumberTheory.Cyclotomic.SineProduct
import PaperLib.NumberTheory.Transcendental.Baker
import Mathlib.NumberTheory.Niven

/-!
# Log-Sine Independence, Prime-Power Classification, and Dichotomy Corollaries

This module formalizes the cyclotomic log-sine linear independence criterion, the prime-power
transcendence characterization of `L'(0, Φ)`, and the fixed- and varying-modulus dichotomy
results of Chatterjee and Dhillon (`arXiv:2408.13737`).

## Main declarations

- `eq_arcsin_div_pi_iff_two_mul_sin_eq_two_rpow`,
  `eq_one_div_pi_mul_arcsin_iff_two_mul_sin_eq_two_rpow`, `prop5Set`, `prop5Basis`,
  `prop5_counterexample_mod_eight`, `prop5_not_iff_isPrimePow_or_six`,
  `prop5_repaired_with_log_two`, `prop5_repaired_halfCoprimeSet`,
  `prop5_repaired_pi_halfCoprimeSet`: arcsine-to-sine conversion, `q = 8` counterexample, and
  sharp `ℚ̄`-linear independence criteria with and without `log 2`.
- `eq_zero_of_even_dirichletType_halfCoprimeSet_eq_zero`, `thm2`, `thm2_of_isPrimePow`,
  `thm2_periodic`: prime-power transcendence equivalence `Transcendental ℚ (L'(0, Φ)) ↔ Φ ≠ 0`
  (`q = p^n`, `n ≥ 1`, including `q = 2`) and periodic `f : ℕ → ℂ` formulation.
- `deriv_LFunction_zero_mod_six`, `cor2_fixed_modulus_counterexamples`,
  `cor2_fixed_modulus_repaired`, `cor2_varying_modulus`: fixed-modulus obstructions at
  `q = 3, 4, 6`, fixed-modulus dichotomy for composite `q ≠ 6`, and varying-modulus dichotomy.

## Source correspondence

- Proposition 2.4 `\label{prop5}` (`main.tex:430-434`):
  `eq_arcsin_div_pi_iff_two_mul_sin_eq_two_rpow`,
  `eq_one_div_pi_mul_arcsin_iff_two_mul_sin_eq_two_rpow`, `prop5Set`, `prop5Basis`,
  `prop5_counterexample_mod_eight`, `prop5_not_iff_isPrimePow_or_six`,
  `prop5_repaired_with_log_two`, `prop5_repaired_halfCoprimeSet`,
  `prop5_repaired_pi_halfCoprimeSet`.
- Theorem 1.4 `\label{THM2}` (`main.tex:262-264`):
  `eq_zero_of_even_dirichletType_halfCoprimeSet_eq_zero`, `thm2`, `thm2_of_isPrimePow`,
  `thm2_periodic`.
- Corollary 1.5 (`main.tex:271-274`): `deriv_LFunction_zero_mod_six`,
  `cor2_fixed_modulus_counterexamples`, `cor2_fixed_modulus_repaired`, `cor2_varying_modulus`.

## Formalization Notes

- Proposition 2.4 `\label{prop5}` (`main.tex:430-434`) asserts `ℚ̄`-linear independence with
  `log 2` included iff `q` is a prime power or `q = 6`, which fails for `q = 2^n` (`n ≥ 3`)
  because `∑_{(a, 2^n)=1, 1 ≤ a < 2^(n-1)} log(2 sin(aπ / 2^n)) = (log 2) / 2`
  (`prop5_counterexample_mod_eight`, `prop5_not_iff_isPrimePow_or_six`). Including `log 2` holds
  iff `q` is an odd prime power or `q ∈ {2, 4, 6}` (`prop5_repaired_with_log_two`), while
  omitting `log 2` yields independence iff `q` is any prime power (`prop5_repaired_halfCoprimeSet`,
  `prop5_repaired_pi_halfCoprimeSet`).
- Corollary 1.5 (`main.tex:271-274`) fails at a fixed modulus `q > 1` when `q` is a prime power
  (e.g. `q = 3, 4`, where Theorem 1.4 forbids nonzero vanishing) or `q = 6` (where `L'(0, Φ) = 0`
  identically; `deriv_LFunction_zero_mod_six`, `cor2_fixed_modulus_counterexamples`); repaired for
  fixed composite `q ≠ 6` (`cor2_fixed_modulus_repaired`) and across varying moduli
  (`cor2_varying_modulus`).
- (`main.tex:488` cites Theorem 1.2 `\label{THM1}` for `\eqref{8EQ19}` instead of
  `\eqref{8eq9}`/`\eqref{8eq19}`, and `\eqref{8EQ19}` at `main.tex:489-491` shares the `q = 2`
  midpoint boundary resolved in `Defs.lean`.)

All declarations lie strictly inside `namespace Papers.arxiv_2408_13737` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2408_13737

/-! ### 1. Log-Sine Linear Independence for Prime Powers and `q = 8` Boundary -/

/-- Equivalence between `a / q = arcsin(1 / 2^α) / π` and `2 sin(aπ / q) = 2^(1 - α)` for
rational `α` whenever `2 ≤ q`, `1 ≤ a`, and `2 * a < q`. -/
theorem eq_arcsin_div_pi_iff_two_mul_sin_eq_two_rpow {q a : ℕ} (hq : 2 ≤ q) (ha1 : 1 ≤ a)
    (ha2 : 2 * a < q) (α : ℚ) :
    (a : ℝ) / q = Real.arcsin (1 / (2 : ℝ) ^ (α : ℝ)) / Real.pi ↔
      2 * Real.sin (a * Real.pi / q) = (2 : ℝ) ^ ((1 : ℝ) - α) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have harg_pos : 0 < (a : ℝ) * Real.pi / q := by
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
    positivity
  have harg_lt : (a : ℝ) * Real.pi / q < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hq_pos two_pos]
    have h2a : (2 * a : ℝ) < q := by exact_mod_cast ha2
    nlinarith [Real.pi_pos]
  have hpow_sub : (2 : ℝ) ^ ((1 : ℝ) - α) / 2 = 1 / (2 : ℝ) ^ (α : ℝ) := by
    rw [Real.rpow_sub two_pos, Real.rpow_one, one_div, div_div, mul_comm, ← div_div,
      div_self two_ne_zero, one_div]
  constructor
  · intro heq
    have harc : Real.arcsin (1 / (2 : ℝ) ^ (α : ℝ)) = (a : ℝ) * Real.pi / q := by
      have hmul := congr_arg (· * Real.pi) heq
      rw [div_mul_cancel₀ _ Real.pi_ne_zero, div_mul_eq_mul_div] at hmul
      exact hmul.symm
    have hlt_one : 1 / (2 : ℝ) ^ (α : ℝ) < 1 := Real.arcsin_lt_pi_div_two.mp (harc ▸ harg_lt)
    have hpos_val : 0 ≤ 1 / (2 : ℝ) ^ (α : ℝ) := by positivity
    have hsin : Real.sin (a * Real.pi / q) = 1 / (2 : ℝ) ^ (α : ℝ) := by
      rw [← harc, Real.sin_arcsin (by linarith) hlt_one.le]
    rw [hsin, ← hpow_sub]; ring
  · intro hsin
    have hsin' : Real.sin (a * Real.pi / q) = 1 / (2 : ℝ) ^ (α : ℝ) := by
      rw [← hpow_sub, ← hsin]; ring
    have harc : Real.arcsin (1 / (2 : ℝ) ^ (α : ℝ)) = (a : ℝ) * Real.pi / q := by
      rw [← hsin', Real.arcsin_sin (by linarith [Real.pi_pos, harg_pos]) harg_lt.le]
    rw [harc]; field_simp [Real.pi_ne_zero]

/-- Multiplicative `(1 / π) * arcsin(1 / 2^α)` form of the arcsine-to-sine conversion on the
half-interval `1 ≤ a < q / 2`. -/
theorem eq_one_div_pi_mul_arcsin_iff_two_mul_sin_eq_two_rpow {q a : ℕ} (hq : 2 ≤ q) (ha1 : 1 ≤ a)
    (ha2 : 2 * a < q) (α : ℚ) :
    (a : ℝ) / q = (1 / Real.pi) * Real.arcsin (1 / (2 : ℝ) ^ (α : ℝ)) ↔
      2 * Real.sin (a * Real.pi / q) = (2 : ℝ) ^ ((1 : ℝ) - α) := by
  rw [one_div_mul_eq_div]
  exact eq_arcsin_div_pi_iff_two_mul_sin_eq_two_rpow hq ha1 ha2 α

/-- Index set of coprime residues `1 ≤ a < q / 2` satisfying
`a / q ≠ (1 / π) arcsin(1 / 2^α)` for all `α ∈ ℚ`. -/
noncomputable def prop5Set (q : ℕ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun a : ℕ ↦
      a.Coprime q ∧
        ¬ ∃ α : ℚ, (a : ℝ) / q = (1 / Real.pi) * Real.arcsin (1 / (2 : ℝ) ^ (α : ℝ)))
    (Classical.decPred _) (Finset.Ico 1 ((q + 1) / 2))

/-- Definitional equality for the arcsine-filtered coprime half-interval set. -/
lemma prop5Set_def (q : ℕ) :
    prop5Set q =
      @Finset.filter ℕ
        (fun a : ℕ ↦
          a.Coprime q ∧
            ¬ ∃ α : ℚ, (a : ℝ) / q = (1 / Real.pi) * Real.arcsin (1 / (2 : ℝ) ^ (α : ℝ)))
        (Classical.decPred _) (Finset.Ico 1 ((q + 1) / 2)) := by
  rfl

/-- Membership characterization for the arcsine-filtered coprime half-interval set. -/
@[simp]
lemma mem_prop5Set {q a : ℕ} :
    a ∈ prop5Set q ↔
      1 ≤ a ∧ (a : ℝ) < (q : ℝ) / 2 ∧ a.Coprime q ∧
        ¬ ∃ α : ℚ, (a : ℝ) / q = (1 / Real.pi) * Real.arcsin (1 / (2 : ℝ) ^ (α : ℝ)) := by
  rw [prop5Set_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_Ico,
    natCast_lt_half_iff, and_assoc]

/-- The spanning family combining `π`, `log 2`, and `{log(2 sin(aπ / q))}` over the
arcsine-filtered coprime half-interval set. -/
noncomputable def prop5Basis (q : ℕ) : Fin 2 ⊕ prop5Set q → ℂ :=
  Sum.elim ![(Real.pi : ℂ), (Real.log 2 : ℂ)]
    fun a ↦ (Real.log (2 * Real.sin ((a.1 : ℝ) * Real.pi / q)) : ℂ)

/-- Definitional equality for the cyclotomic log-sine family with `π` and `log 2`. -/
lemma prop5Basis_def (q : ℕ) :
    prop5Basis q =
      Sum.elim ![(Real.pi : ℂ), (Real.log 2 : ℂ)]
        (fun a : prop5Set q ↦ (Real.log (2 * Real.sin ((a.1 : ℝ) * Real.pi / q)) : ℂ)) := by
  rfl

/-- Application formula for the cyclotomic log-sine family with `π` and `log 2`. -/
lemma prop5Basis_apply (q : ℕ) (x : Fin 2 ⊕ prop5Set q) :
    prop5Basis q x =
      Sum.elim ![(Real.pi : ℂ), (Real.log 2 : ℂ)]
        (fun a ↦ (Real.log (2 * Real.sin ((a.1 : ℝ) * Real.pi / q)) : ℂ)) x := by
  rfl

/-- Evaluation of the cyclotomic log-sine family at `Sum.inl 0` (yielding `π`). -/
@[simp]
lemma prop5Basis_inl_zero (q : ℕ) : prop5Basis q (Sum.inl 0) = (Real.pi : ℂ) := by
  rfl

/-- Evaluation of the cyclotomic log-sine family at `Sum.inl 1` (yielding `log 2`). -/
@[simp]
lemma prop5Basis_inl_one (q : ℕ) : prop5Basis q (Sum.inl 1) = (Real.log 2 : ℂ) := by
  rfl

/-- Evaluation of the cyclotomic log-sine family at `Sum.inr a`. -/
@[simp]
lemma prop5Basis_inr (q : ℕ) (a : prop5Set q) :
    prop5Basis q (Sum.inr a) = (Real.log (2 * Real.sin ((a.1 : ℝ) * Real.pi / q)) : ℂ) := by
  rfl

private lemma mem_prop5Set_iff_two_rpow {q a : ℕ} (hq : 2 ≤ q) :
    a ∈ prop5Set q ↔
      1 ≤ a ∧ a < (q + 1) / 2 ∧ a.Coprime q ∧
        ¬ ∃ α : ℚ, 2 * Real.sin ((a : ℝ) * Real.pi / q) = (2 : ℝ) ^ ((1 : ℝ) - α) := by
  rw [mem_prop5Set, natCast_lt_half_iff]
  constructor
  · rintro ⟨ha1, ha2, hcop, hnot⟩
    refine ⟨ha1, ha2, hcop, fun ⟨α, hα⟩ ↦ hnot ⟨α, ?_⟩⟩
    exact (eq_one_div_pi_mul_arcsin_iff_two_mul_sin_eq_two_rpow hq ha1 (by omega) α).mpr hα
  · rintro ⟨ha1, ha2, hcop, hnot⟩
    refine ⟨ha1, ha2, hcop, fun ⟨α, hα⟩ ↦ hnot ⟨α, ?_⟩⟩
    exact (eq_one_div_pi_mul_arcsin_iff_two_mul_sin_eq_two_rpow hq ha1 (by omega) α).mp hα

private lemma prop5Set_eq_halfCoprimeSet {q : ℕ} (hq : 3 ≤ q) (hq4 : q ≠ 4) (hq6 : q ≠ 6) :
    prop5Set q = halfCoprimeSet q := by
  rw [halfCoprimeSet_eq_Ico hq]
  ext a
  rw [mem_prop5Set_iff_two_rpow (by omega), Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨ha1, ha2, hcop, _⟩; exact ⟨⟨ha1, ha2⟩, hcop⟩
  · rintro ⟨⟨ha1, ha2⟩, hcop⟩
    refine ⟨ha1, ha2, hcop, ?_⟩
    rw [Real.two_mul_sin_rat_mul_pi_eq_two_rpow_iff (by omega) ha1 (by omega) hcop]
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> [exact hq4 rfl; exact hq6 rfl]

private lemma linearIndependent_algebraic_pi_log_two :
    LinearIndependent (integralClosure ℚ ℂ) ![(Real.pi : ℂ), (Real.log 2 : ℂ)] := by
  have hli := Real.linearIndependent_algebraic_pi_log_two_mul_sin_prime_pow Nat.prime_two le_rfl
  let S2 : Finset ℕ := (Finset.Icc 1 (2 ^ 1 / 2)).filter (Nat.Coprime · (2 ^ 1))
  have h1_mem : 1 ∈ S2 := by decide
  have hS2_eq : ∀ a : S2, a = ⟨1, h1_mem⟩ := fun a ↦ by
    have ha := Finset.mem_Icc.mp (Finset.mem_filter.mp a.2).1
    have hle : a.1 ≤ 1 := by simpa using ha.2
    exact Subtype.ext (show a.1 = 1 by omega)
  let e : Fin 2 ≃ Option S2 :=
    { toFun := Fin.cases none (fun _ ↦ some ⟨1, h1_mem⟩)
      invFun := fun o ↦ Option.elim o 0 (fun _ ↦ 1)
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun o ↦ by cases o with | none => rfl | some a => rw [hS2_eq a]; rfl }
  have hcomp :
      (Option.elim · (Real.pi : ℂ)
        (fun a : S2 ↦ (Real.log (2 * Real.sin (a.1 * Real.pi / (2 ^ 1))) : ℂ))) ∘ e =
        ![(Real.pi : ℂ), (Real.log 2 : ℂ)] := by
    ext i; fin_cases i
    · rfl
    · change (Real.log (2 * Real.sin (((1 : ℕ) : ℝ) * Real.pi / ((2 : ℝ) ^ 1))) : ℂ) =
        (Real.log 2 : ℂ)
      rw [Nat.cast_one, one_mul, pow_one, Real.sin_pi_div_two, mul_one]
  exact hcomp ▸ hli.comp e e.injective

private lemma prop5_not_linearIndependent_two_pow {n : ℕ} (hn : 3 ≤ n) :
    ¬ LinearIndependent (integralClosure ℚ ℂ) (prop5Basis (2 ^ n)) := by
  have hpow8 : 8 ≤ 2 ^ n :=
    le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) hn)
  have hq3 : 3 ≤ 2 ^ n := by omega
  have hfilter := prop5Set_eq_halfCoprimeSet hq3 (by omega) (by omega)
  have hsum := Real.sum_log_two_mul_sin_coprime_half_prime_pow Nat.prime_two (by omega) hq3
  rw [← halfCoprimeSet_def] at hsum
  have hsumC :
      ∑ a ∈ halfCoprimeSet (2 ^ n),
          (Real.log (2 * Real.sin ((a : ℝ) * Real.pi / ((2 ^ n : ℕ) : ℝ))) : ℂ) =
        (Real.log 2 : ℂ) / 2 := by
    simpa using congr_arg (Complex.ofReal : ℝ → ℂ) hsum
  intro hli
  let c : Fin 2 ⊕ prop5Set (2 ^ n) → integralClosure ℚ ℂ :=
    Sum.elim ![0, (-1 : integralClosure ℚ ℂ)] (fun _ ↦ (2 : integralClosure ℚ ℂ))
  have hrel : ∑ x, c x • prop5Basis (2 ^ n) x = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [c, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_smul, zero_add, prop5Basis_inl_one, prop5Basis_inr,
      Subalgebra.smul_def, NegMemClass.coe_neg, OneMemClass.coe_one, smul_eq_mul, neg_mul,
      one_mul]
    have hcoe2 : ((2 : integralClosure ℚ ℂ) : ℂ) = 2 := by norm_cast
    simp only [hcoe2, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort (prop5Set (2 ^ n))
      (fun a ↦ (Real.log (2 * Real.sin ((a : ℝ) * Real.pi / ((2 ^ n : ℕ) : ℝ))) : ℂ)),
      hfilter, hsumC]
    ring
  exact one_ne_zero (neg_eq_zero.mp (congr_arg Subtype.val
    (Fintype.linearIndependent_iff.mp hli c hrel (Sum.inl 1))))

/-- Counterexample at `q = 8 = 2^3` showing that the spanning cyclotomic log-sine family with
`π` and `log 2` is linearly dependent over `ℚ̄` even for a prime power, because
`log(2 sin(π / 8)) + log(2 sin(3π / 8)) = (log 2) / 2`. -/
theorem prop5_counterexample_mod_eight :
    ¬ LinearIndependent (integralClosure ℚ ℂ) (prop5Basis 8) := by
  rw [show (8 : ℕ) = 2 ^ 3 by decide]
  exact prop5_not_linearIndependent_two_pow (n := 3) le_rfl

/-- Direct refutation of the claim that for all `q ≥ 2`, the spanning cyclotomic log-sine family
with `π` and `log 2` is `ℚ̄`-linearly independent iff `q` is a prime power or `q = 6`. -/
theorem prop5_not_iff_isPrimePow_or_six :
    ¬ (∀ q : ℕ, 2 ≤ q →
        (LinearIndependent (integralClosure ℚ ℂ) (prop5Basis q) ↔ IsPrimePow q ∨ q = 6)) := by
  intro h
  exact prop5_counterexample_mod_eight
    ((h 8 (by decide)).mpr (Or.inl ⟨2, 3, Nat.prime_two.prime, by omega, by decide⟩))

private lemma prop5_not_linearIndependent_of_not_isPrimePow_ne_six {q : ℕ} (hq : 2 ≤ q)
    (hnp : ¬ IsPrimePow q) (hq6 : q ≠ 6) :
    ¬ LinearIndependent (integralClosure ℚ ℂ) (prop5Basis q) := by
  have hq2 : q ≠ 2 := fun h ↦ hnp (h ▸ Nat.prime_two.isPrimePow)
  have hq4 : q ≠ 4 := fun h ↦ hnp (h ▸ ⟨2, 2, Nat.prime_two.prime, by omega, by decide⟩)
  have hq3 : 3 ≤ q := by omega
  have hfilter := prop5Set_eq_halfCoprimeSet hq3 hq4 hq6
  have h1_mem : 1 ∈ prop5Set q := hfilter ▸ mem_halfCoprimeSet.mpr ⟨le_rfl, by omega, by simp⟩
  have hsum := Real.sum_log_two_mul_sin_coprime_Ico hq3 hnp
  rw [← halfCoprimeSet_eq_Ico hq3] at hsum
  have hsumC : ∑ a ∈ halfCoprimeSet q, (Real.log (2 * Real.sin (a * Real.pi / q)) : ℂ) = 0 := by
    simpa using congr_arg (Complex.ofReal : ℝ → ℂ) hsum
  intro hli
  let c : Fin 2 ⊕ prop5Set q → integralClosure ℚ ℂ := Sum.elim 0 (fun _ ↦ 1)
  have hrel : ∑ x, c x • prop5Basis q x = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      zero_add, one_smul, prop5Basis_inr]
    rw [Finset.sum_coe_sort (prop5Set q)
        (fun a ↦ (Real.log (2 * Real.sin (a * Real.pi / q)) : ℂ)), hfilter]
    exact hsumC
  exact one_ne_zero (Fintype.linearIndependent_iff.mp hli c hrel (Sum.inr ⟨1, h1_mem⟩))

private lemma prop5_repaired_empty_case {q : ℕ} (hemp : IsEmpty (prop5Set q)) :
    LinearIndependent (integralClosure ℚ ℂ) (prop5Basis q) := by
  let e : Fin 2 ⊕ prop5Set q ≃ Fin 2 := Equiv.sumEmpty (Fin 2) _
  have hcomp : ![(Real.pi : ℂ), (Real.log 2 : ℂ)] ∘ e = prop5Basis q := by
    ext x; rcases x with i | a
    · fin_cases i <;> rfl
    · exact False.elim (hemp.false a)
  exact hcomp ▸ linearIndependent_algebraic_pi_log_two.comp e e.injective

private def halfCoprimeEquiv (q : ℕ) :
    halfCoprimeSet q ≃ {a ∈ Finset.Icc 1 (q / 2) | a.Coprime q} :=
  { toFun := fun a ↦ ⟨a.1, by simpa only [halfCoprimeSet_def] using a.2⟩
    invFun := fun a ↦ ⟨a.1, by simpa only [halfCoprimeSet_def] using a.2⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext rfl }

/-- Sharp `ℚ̄`-linear independence criterion with `π` and `log 2` included: for `q ≥ 2`, the
spanning cyclotomic log-sine family over the arcsine-filtered coprime half-interval set is
linearly independent over `ℚ̄` iff `q` is an odd prime power or `q ∈ {2, 4, 6}`. -/
theorem prop5_repaired_with_log_two {q : ℕ} (hq : 2 ≤ q) :
    LinearIndependent (integralClosure ℚ ℂ) (prop5Basis q) ↔
      (∃ p n, p.Prime ∧ p ≠ 2 ∧ 1 ≤ n ∧ q = p ^ n) ∨ q = 2 ∨ q = 4 ∨ q = 6 := by
  constructor
  · intro hli
    by_cases hq2 : q = 2; · exact Or.inr (Or.inl hq2)
    by_cases hq4 : q = 4; · exact Or.inr (Or.inr (Or.inl hq4))
    by_cases hq6 : q = 6; · exact Or.inr (Or.inr (Or.inr hq6))
    by_cases hpp : IsPrimePow q
    · rcases hpp with ⟨p, n, hp_prime, hn_pos, rfl⟩
      have hp : p.Prime := Nat.prime_iff.mpr hp_prime
      by_cases hp2 : p = 2
      · subst hp2
        have hn3 : 3 ≤ n := by by_contra hn_lt; interval_cases n <;> simp_all
        exact absurd hli (prop5_not_linearIndependent_two_pow hn3)
      · exact Or.inl ⟨p, n, hp, hp2, hn_pos, rfl⟩
    · exact absurd hli (prop5_not_linearIndependent_of_not_isPrimePow_ne_six hq hpp hq6)
  · rintro (⟨p, n, hp, hp2, hn, rfl⟩ | rfl | rfl | rfl)
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hq3 : 3 ≤ p ^ n :=
        le_trans hp3 (by simpa using Nat.pow_le_pow_right hp.pos hn)
      have h2ndvd : ¬ 2 ∣ p ^ n := fun h2 ↦
        hp2 ((Nat.Prime.dvd_iff_eq hp (by decide)).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2))
      have hfilter := prop5Set_eq_halfCoprimeSet hq3 (fun h4 ↦ h2ndvd (h4 ▸ by decide))
        (fun h6 ↦ h2ndvd (h6 ▸ by decide))
      have hli :=
        Real.linearIndependent_algebraic_pi_log_two_log_two_mul_sin_odd_prime_pow hp hp2 hn
      let eSub : prop5Set (p ^ n) ≃ {a ∈ Finset.Icc 1 (p ^ n / 2) | a.Coprime (p ^ n)} :=
        { toFun := fun a ↦ halfCoprimeEquiv (p ^ n) ⟨a.1, hfilter ▸ a.2⟩
          invFun := fun a ↦ ⟨(halfCoprimeEquiv (p ^ n) |>.symm a).1,
            hfilter.symm ▸ (halfCoprimeEquiv (p ^ n) |>.symm a).2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      let e := Equiv.sumCongr (Equiv.refl (Fin 2)) eSub
      have hcomp :
          (Sum.elim ![(Real.pi : ℂ), (Real.log 2 : ℂ)]
            (fun a : {a ∈ Finset.Icc 1 (p ^ n / 2) | a.Coprime (p ^ n)} ↦
              (Real.log (2 * Real.sin (a.1 * Real.pi / (p ^ n))) : ℂ))) ∘ e =
            prop5Basis (p ^ n) := by
        ext x; rcases x with i | a
        · fin_cases i <;> rfl
        · change (Real.log (2 * Real.sin ((a.1 : ℝ) * Real.pi / (p ^ n))) : ℂ) = _
          rw [prop5Basis_inr, Nat.cast_pow]
      exact hcomp ▸ hli.comp e e.injective
    · refine prop5_repaired_empty_case ⟨fun a ↦ ?_⟩
      have ha := (mem_prop5Set_iff_two_rpow (by decide)).mp a.2; omega
    · refine prop5_repaired_empty_case ⟨fun a ↦ ?_⟩
      have ha := (mem_prop5Set_iff_two_rpow (by decide)).mp a.2
      exact ha.2.2.2 ((Real.two_mul_sin_rat_mul_pi_eq_two_rpow_iff (q := 4) (a := a.1)
        (by decide) ha.1 (by omega) ha.2.2.1).mpr (Or.inl ⟨rfl, by omega⟩))
    · refine prop5_repaired_empty_case ⟨fun a ↦ ?_⟩
      have ha := (mem_prop5Set_iff_two_rpow (by decide)).mp a.2
      have ha1 : a.1 = 1 := by
        rcases (by omega : a.1 = 1 ∨ a.1 = 2) with h | h
        · exact h
        · exfalso; have hcop := ha.2.2.1; rw [h] at hcop; exact absurd hcop (by decide)
      exact ha.2.2.2 ((Real.two_mul_sin_rat_mul_pi_eq_two_rpow_iff (q := 6) (a := a.1)
        (by decide) ha.1 (by omega) ha.2.2.1).mpr (Or.inr ⟨rfl, ha1⟩))

/-- Half-interval `ℚ̄`-linear independence criterion without `log 2`: for `q ≥ 2`,
`{log(2 sin(aπ / q)) | a ∈ halfCoprimeSet q}` is linearly independent over `ℚ̄` iff `q` is a prime
power (including `q = 2` and `q = 2^n`). -/
theorem prop5_repaired_halfCoprimeSet {q : ℕ} (hq : 2 ≤ q) :
    LinearIndependent (integralClosure ℚ ℂ)
        (fun a : halfCoprimeSet q ↦ (Real.log (2 * Real.sin (a.1 * Real.pi / q)) : ℂ)) ↔
      IsPrimePow q := by
  constructor
  · intro hli
    by_contra hnp
    have hq2 : q ≠ 2 := fun h ↦ hnp (h ▸ Nat.prime_two.isPrimePow)
    have hq3 : 3 ≤ q := by omega
    have h1_mem : 1 ∈ halfCoprimeSet q := mem_halfCoprimeSet.mpr ⟨le_rfl, by omega, by simp⟩
    have hsum := Real.sum_log_two_mul_sin_coprime_Ico hq3 hnp
    rw [← halfCoprimeSet_eq_Ico hq3] at hsum
    have hsumC :
        ∑ a : halfCoprimeSet q, (Real.log (2 * Real.sin (a.1 * Real.pi / q)) : ℂ) = 0 := by
      rw [← Finset.sum_coe_sort (halfCoprimeSet q)
        (fun a ↦ Real.log (2 * Real.sin (a * Real.pi / q)))] at hsum
      simpa using congr_arg (Complex.ofReal : ℝ → ℂ) hsum
    let c : halfCoprimeSet q → integralClosure ℚ ℂ := fun _ ↦ 1
    have hrel :
        ∑ a : halfCoprimeSet q, c a • (Real.log (2 * Real.sin (a.1 * Real.pi / q)) : ℂ) = 0 := by
      simpa [c] using hsumC
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli c hrel ⟨1, h1_mem⟩)
  · rintro ⟨p, n, hp_prime, hn_pos, rfl⟩
    have hli := Real.linearIndependent_algebraic_log_two_mul_sin_prime_pow
      (Nat.prime_iff.mpr hp_prime) hn_pos
    have hcomp :
        (fun a : {a ∈ Finset.Icc 1 (p ^ n / 2) | a.Coprime (p ^ n)} ↦
          (Real.log (2 * Real.sin (a.1 * Real.pi / (p ^ n))) : ℂ)) ∘ halfCoprimeEquiv (p ^ n) =
          fun a : halfCoprimeSet (p ^ n) ↦
            (Real.log (2 * Real.sin (a.1 * Real.pi / (p ^ n : ℕ))) : ℂ) := by
      ext a; simp [halfCoprimeEquiv]
    exact hcomp ▸ hli.comp (halfCoprimeEquiv (p ^ n)) (halfCoprimeEquiv (p ^ n)).injective

/-- Half-interval `ℚ̄`-linear independence criterion with `π` adjoined and without `log 2`: for
`q ≥ 2`, `π` together with `{log(2 sin(aπ / q)) | a ∈ halfCoprimeSet q}` is linearly independent
over `ℚ̄` iff `q` is a prime power. -/
theorem prop5_repaired_pi_halfCoprimeSet {q : ℕ} (hq : 2 ≤ q) :
    LinearIndependent (integralClosure ℚ ℂ)
        (Option.elim · (Real.pi : ℂ)
          (fun a : halfCoprimeSet q ↦ (Real.log (2 * Real.sin (a.1 * Real.pi / q)) : ℂ))) ↔
      IsPrimePow q := by
  constructor
  · intro hli
    exact (prop5_repaired_halfCoprimeSet hq).mp (hli.comp some (Option.some_injective _))
  · rintro ⟨p, n, hp_prime, hn_pos, rfl⟩
    have hli := Real.linearIndependent_algebraic_pi_log_two_mul_sin_prime_pow
      (Nat.prime_iff.mpr hp_prime) hn_pos
    let e := Equiv.optionCongr (halfCoprimeEquiv (p ^ n))
    have hcomp :
        (fun o ↦ Option.elim o (Real.pi : ℂ)
          (fun a : {a ∈ Finset.Icc 1 (p ^ n / 2) | a.Coprime (p ^ n)} ↦
            (Real.log (2 * Real.sin (a.1 * Real.pi / (p ^ n))) : ℂ))) ∘ e =
          (fun o ↦ Option.elim o (Real.pi : ℂ)
            (fun a : halfCoprimeSet (p ^ n) ↦
              (Real.log (2 * Real.sin (a.1 * Real.pi / (p ^ n : ℕ))) : ℂ))) := by
      ext o; cases o <;> simp [e, halfCoprimeEquiv]
    exact hcomp ▸ hli.comp e e.injective

/-! ### 2. Prime-Power Transcendence Characterization -/

/-- An even Dirichlet-type function `Φ : ZMod q → ℂ` (`q ≥ 2`) vanishing on `halfCoprimeSet q` is
identically zero. -/
theorem eq_zero_of_even_dirichletType_halfCoprimeSet_eq_zero {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {Φ : ZMod q → ℂ} (heven : Φ.Even) (hdir : IsDirichletType Φ)
    (hzero : ∀ a ∈ halfCoprimeSet q, Φ a = 0) :
    Φ = 0 := by
  ext x
  by_cases hx_unit : IsUnit x
  · by_cases hq2 : q = 2
    · subst hq2
      have hx1 : x = 1 := by fin_cases x <;> [exact absurd hx_unit not_isUnit_zero; rfl]
      exact hx1 ▸ hzero 1 (mem_halfCoprimeSet.mpr (by decide))
    · have hcop : x.val.Coprime q :=
        (ZMod.isUnit_iff_coprime x.val q).mp ((ZMod.natCast_zmod_val x).symm ▸ hx_unit)
      have hx_pos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, Nat.coprime_zero_left] at hcop; omega
      have hx_lt : x.val < q := ZMod.val_lt x
      by_cases hle : x.val ≤ q / 2
      · rw [← ZMod.natCast_zmod_val x]
        exact hzero x.val (mem_halfCoprimeSet.mpr ⟨hx_pos, hle, hcop⟩)
      · have hne_half : 2 * x.val ≠ q := fun h2 ↦ by
          have hx1 : x.val = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl ⟨2, by omega⟩
          omega
        have hsub_mem : q - x.val ∈ halfCoprimeSet q := by
          refine mem_halfCoprimeSet.mpr ⟨by omega, by omega, ?_⟩
          rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
          refine Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
          exact (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp
            (by rw [Nat.sub_add_cancel hx_lt.le]; exact Nat.gcd_dvd_right _ _)
        have hneg_eq : ((q - x.val : ℕ) : ZMod q) = -x := by
          rw [Nat.cast_sub hx_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
        rw [← heven x, ← hneg_eq]
        exact hzero (q - x.val) hsub_mem
  · exact isDirichletType_iff.mp hdir x hx_unit

/-- Prime-power transcendence characterization: for any prime power `q = p ^ n` (`n ≥ 1`) and any
even Dirichlet-type algebraic-valued function `Φ : ZMod (p ^ n) → ℂ`, `L'(0, Φ)` is
transcendental over `ℚ` iff `Φ ≠ 0`. -/
theorem thm2 {p n : ℕ} [NeZero (p ^ n)] (hp : p.Prime) (hn : 1 ≤ n) {Φ : ZMod (p ^ n) → ℂ}
    (heven : Φ.Even) (hdir : IsDirichletType Φ) (halg : IsAlgebraicValued Φ) :
    Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) ↔ Φ ≠ 0 := by
  have hpow2 : 2 ≤ p ^ n :=
    le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hn)
  constructor
  · intro htr h0; subst h0
    have hfun : ZMod.LFunction (0 : ZMod (p ^ n) → ℂ) = fun _ ↦ 0 := by
      ext s; simp [ZMod.LFunction]
    rw [hfun, deriv_const] at htr
    exact htr isAlgebraic_zero
  · intro hne
    rcases gun_murty_rath_dirichletType hpow2 heven hdir halg with h0 | htr
    · exfalso; apply hne
      rw [deriv_LFunction_zero_of_even_dirichletType_ge_two hpow2 heven hdir] at h0
      by_cases hq2 : p ^ n = 2
      · simp only [hq2, ↓reduceIte] at h0
        have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'
        have hΦ1 : Φ 1 = 0 := (mul_eq_zero.mp (show Φ 1 * (Real.log 2 : ℂ) = 0 by
          have := congr_arg (· * (-2 : ℂ)) h0; linear_combination this)).resolve_right hlog2_ne
        exact eq_zero_of_even_dirichletType_halfCoprimeSet_eq_zero hpow2 heven hdir fun a ha ↦ by
          have ha_eq : a = 1 := by simp only [mem_halfCoprimeSet, hq2] at ha; omega
          rw [ha_eq]; simpa using hΦ1
      · simp only [hq2, ↓reduceIte, neg_eq_zero] at h0
        have hli := (prop5_repaired_halfCoprimeSet hpow2).mpr ⟨p, n, hp.prime, hn, rfl⟩
        let c : halfCoprimeSet (p ^ n) → integralClosure ℚ ℂ :=
          fun a ↦ ⟨Φ a.1, halg.apply_mem_integralClosure a.1⟩
        have hrel :
            ∑ a : halfCoprimeSet (p ^ n),
              c a • (Real.log (2 * Real.sin (a.1 * Real.pi / (p ^ n : ℕ))) : ℂ) = 0 := by
          rw [← Finset.sum_coe_sort (halfCoprimeSet (p ^ n))
            (fun a ↦ Φ a * (Real.log (2 * Real.sin (a * Real.pi / (p ^ n : ℕ))) : ℂ))] at h0
          simpa [c, Subalgebra.smul_def] using h0
        have hc0 := Fintype.linearIndependent_iff.mp hli c hrel
        exact eq_zero_of_even_dirichletType_halfCoprimeSet_eq_zero hpow2 heven hdir fun a ha ↦
          congr_arg Subtype.val (hc0 ⟨a, ha⟩)
    · exact htr

/-- Prime-power transcendence characterization `Transcendental ℚ (L'(0, Φ)) ↔ Φ ≠ 0` stated via
`IsPrimePow q` for any modulus `q` with `[NeZero q]`. -/
theorem thm2_of_isPrimePow {q : ℕ} [NeZero q] (hq : IsPrimePow q) {Φ : ZMod q → ℂ}
    (heven : Φ.Even) (hdir : IsDirichletType Φ) (halg : IsAlgebraicValued Φ) :
    Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) ↔ Φ ≠ 0 := by
  rcases hq with ⟨p, n, hp_prime, hn_pos, rfl⟩
  exact thm2 (Nat.prime_iff.mpr hp_prime) hn_pos heven hdir halg

/-- Periodic arithmetic-function formulation of the prime-power transcendence characterization: for
`f : ℕ → ℂ` with `IsPeriodic (p ^ n) f` (`LSeries f` agreeing with
`ZMod.LFunction (toZModFun (p ^ n) f)` for `1 < Re(s)`), `L'(0, f)` is transcendental over `ℚ` iff
`f ≠ 0`. -/
theorem thm2_periodic {p n : ℕ} [NeZero (p ^ n)] (hp : p.Prime) (hn : 1 ≤ n) {f : ℕ → ℂ}
    (hf : IsPeriodic (p ^ n) f) (heven : (toZModFun (p ^ n) f).Even)
    (hdir : ∀ a : ℕ, ¬ a.Coprime (p ^ n) → f a = 0)
    (halg : ∀ a : ℕ, IsAlgebraic ℚ (f a)) :
    Transcendental ℚ (deriv (ZMod.LFunction (toZModFun (p ^ n) f)) 0) ↔ f ≠ 0 := by
  have hdirZ : IsDirichletType (toZModFun (p ^ n) f) :=
    isDirichletType_iff_nat.mpr fun a ha ↦ by
      rw [toZModFun_apply, ZMod.val_natCast]
      refine hdir (a % (p ^ n)) fun hcop ↦ ha ?_
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec (p ^ n) a,
        ← Nat.coprime_iff_gcd_eq_one]
      exact hcop
  have halgZ : IsAlgebraicValued (toZModFun (p ^ n) f) :=
    isAlgebraicValued_iff.mpr fun x ↦ by rw [toZModFun_apply]; exact halg x.val
  rw [thm2 hp hn heven hdirZ halgZ]
  refine not_congr ⟨fun h0 ↦ funext fun m ↦ ?_, fun h0 ↦ funext fun x ↦ ?_⟩
  · have hmul : ∀ k : ℕ, f (m % (p ^ n) + k * p ^ n) = f (m % (p ^ n)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.add_one_mul, ← Nat.add_assoc]; exact (isPeriodic_iff.mp hf _).trans ih
    have hmod : f m = f (m % (p ^ n)) := by
      simpa [show m % (p ^ n) + (m / p ^ n) * p ^ n = m by rw [Nat.mul_comm, Nat.mod_add_div]]
        using hmul (m / p ^ n)
    have hzm := congr_fun h0 (m : ZMod (p ^ n))
    rw [toZModFun_apply, ZMod.val_natCast] at hzm
    exact hmod.trans hzm
  · rw [toZModFun_apply]; exact congr_fun h0 x.val

/-! ### 3. Fixed-Modulus Obstructions (`q = 3, 4, 6`) and Dichotomy Corollaries -/

/-- At `q = 6`, every even Dirichlet-type function `Φ : ZMod 6 → ℂ` satisfies `L'(0, Φ) = 0`. -/
theorem deriv_LFunction_zero_mod_six {Φ : ZMod 6 → ℂ} (heven : Φ.Even)
    (hdir : IsDirichletType Φ) :
    deriv (ZMod.LFunction Φ) 0 = 0 := by
  rw [eq_8eq9_q_ge_three (by decide) heven hdir]
  have h6 : halfCoprimeSet 6 = {1} := by rw [halfCoprimeSet_def]; decide
  rw [h6, Finset.sum_singleton]
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, Real.sin_pi_div_six]
  norm_num

/-- Fixed-modulus obstructions to an unqualified vanishing-and-transcendence dichotomy: (a) at
prime powers (in particular `q = 3` and `q = 4`), no nonzero even Dirichlet-type algebraic-valued
function has `L'(0, Φ) = 0`; (b) at `q = 6`, every even Dirichlet-type function satisfies
`L'(0, Φ) = 0` (so no transcendental values occur). -/
theorem cor2_fixed_modulus_counterexamples :
    (∀ (q : ℕ) [NeZero q], IsPrimePow q → ∀ Φ : ZMod q → ℂ,
        Φ.Even → IsDirichletType Φ → IsAlgebraicValued Φ → deriv (ZMod.LFunction Φ) 0 = 0 →
        Φ = 0) ∧
      (∀ Φ : ZMod 3 → ℂ, Φ.Even → IsDirichletType Φ → IsAlgebraicValued Φ →
        deriv (ZMod.LFunction Φ) 0 = 0 → Φ = 0) ∧
      (∀ Φ : ZMod 4 → ℂ, Φ.Even → IsDirichletType Φ → IsAlgebraicValued Φ →
        deriv (ZMod.LFunction Φ) 0 = 0 → Φ = 0) ∧
      (∀ Φ : ZMod 6 → ℂ, Φ.Even → IsDirichletType Φ →
        deriv (ZMod.LFunction Φ) 0 = 0 ∧ ¬ Transcendental ℚ (deriv (ZMod.LFunction Φ) 0)) := by
  have hpp : ∀ (q : ℕ) [NeZero q], IsPrimePow q → ∀ Φ : ZMod q → ℂ,
      Φ.Even → IsDirichletType Φ → IsAlgebraicValued Φ → deriv (ZMod.LFunction Φ) 0 = 0 →
      Φ = 0 := fun q _ hq Φ heven hdir halg h0 ↦ by
    by_contra hne
    exact (thm2_of_isPrimePow hq heven hdir halg).mpr hne (by rw [h0]; exact isAlgebraic_zero)
  refine ⟨hpp, hpp 3 (Nat.prime_three.isPrimePow),
    hpp 4 ⟨2, 2, Nat.prime_two.prime, by omega, by decide⟩, fun Φ heven hdir ↦ ?_⟩
  have h0 := deriv_LFunction_zero_mod_six heven hdir
  exact ⟨h0, fun htr ↦ htr (by rw [h0]; exact isAlgebraic_zero)⟩

private lemma two_mul_sin_pi_div_ne_one {q : ℕ} (hq : 3 ≤ q) (hq6 : q ≠ 6) :
    2 * Real.sin (Real.pi / q) ≠ 1 := by
  intro heq
  have hsin : Real.sin (Real.pi / q) = Real.sin (Real.pi / 6) := by
    rw [Real.sin_pi_div_six]; linarith
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hmem_q : Real.pi / q ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hq_pos],
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
        (by exact_mod_cast (by omega : 2 ≤ q))⟩
  have hmem_6 : Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hinj := Real.strictMonoOn_sin.injOn hmem_q hmem_6 hsin
  have hqR : (q : ℝ) = 6 := by simpa [Real.pi_ne_zero] using congr_arg (Real.pi / ·) hinj
  exact hq6 (by exact_mod_cast hqR)

private noncomputable def unitConstFun (q : ℕ) (c : ℂ) (x : ZMod q) : ℂ :=
  if x.val.Coprime q then c else 0

private noncomputable def symmOneFun (q : ℕ) (c : ℂ) (x : ZMod q) : ℂ :=
  if x = 1 ∨ x = -1 then c else 0

private lemma zmod_coprime_iff_isUnit {q : ℕ} [NeZero q] (x : ZMod q) :
    x.val.Coprime q ↔ IsUnit x := by
  have h := ZMod.isUnit_iff_coprime x.val q; rw [ZMod.natCast_zmod_val] at h; exact h.symm

private lemma unitConstFun_props {q : ℕ} [NeZero q] (hq : 3 ≤ q) (hnp : ¬ IsPrimePow q) (k : ℕ) :
    let Φ := unitConstFun q (k + 1 : ℂ)
    Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧ Φ ≠ 0 ∧
      deriv (ZMod.LFunction Φ) 0 = 0 := by
  intro Φ
  have : Fact (1 < q) := ⟨by omega⟩
  have heven : Φ.Even := fun x ↦ by
    have hcop : (-x).val.Coprime q ↔ x.val.Coprime q := by
      rw [zmod_coprime_iff_isUnit, zmod_coprime_iff_isUnit]
      exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
    simp only [Φ, unitConstFun, hcop]
  have hdir : IsDirichletType Φ := isDirichletType_iff.mpr fun x hx ↦ by
    dsimp only [Φ, unitConstFun]
    exact ite_eq_right_iff.mpr fun h ↦ absurd ((zmod_coprime_iff_isUnit x).mp h) hx
  have halg : IsAlgebraicValued Φ := isAlgebraicValued_iff.mpr fun x ↦ by
    dsimp only [Φ, unitConstFun]; split_ifs
    · exact_mod_cast isAlgebraic_natCast (R := ℚ) (A := ℂ) (k + 1)
    · exact isAlgebraic_zero
  have h1 : Φ 1 = (k + 1 : ℂ) := by
    dsimp only [Φ, unitConstFun]; rw [ZMod.val_one q]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.coprime_one_left q) h
  have hne : Φ ≠ 0 := fun h0 ↦ Nat.cast_add_one_ne_zero k (h1.symm.trans (congr_fun h0 1))
  have hderiv : deriv (ZMod.LFunction Φ) 0 = 0 := by
    rw [eq_8eq9_q_ge_three hq heven hdir]
    have hsum_eq :
        ∑ a ∈ halfCoprimeSet q, Φ a * (Real.log (2 * Real.sin (a * Real.pi / q)) : ℂ) =
          (k + 1 : ℂ) *
            ∑ a ∈ halfCoprimeSet q, (Real.log (2 * Real.sin (a * Real.pi / q)) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_mem := mem_halfCoprimeSet.mp ha
      have hΦa : Φ a = (k + 1 : ℂ) := by
        dsimp only [Φ, unitConstFun]; rw [ZMod.val_natCast_of_lt (by omega : a < q)]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ha_mem.2.2 h
      rw [hΦa]
    have hlog_sum := Real.sum_log_two_mul_sin_coprime_Ico hq hnp
    rw [← halfCoprimeSet_eq_Ico hq] at hlog_sum
    have hC : ∑ a ∈ halfCoprimeSet q, (Real.log (2 * Real.sin (a * Real.pi / q)) : ℂ) = 0 := by
      simpa using congr_arg (Complex.ofReal : ℝ → ℂ) hlog_sum
    rw [hsum_eq, hC, mul_zero, neg_zero]
  exact ⟨heven, hdir, halg, hne, hderiv⟩

private lemma symmOneFun_props {q : ℕ} [NeZero q] (hq : 3 ≤ q) (hq6 : q ≠ 6) (k : ℕ) :
    let Φ := symmOneFun q (k + 1 : ℂ)
    Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧ Φ ≠ 0 ∧
      deriv (ZMod.LFunction Φ) 0 = -(k + 1 : ℂ) * (Real.log (2 * Real.sin (Real.pi / q)) : ℂ) ∧
      Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) := by
  intro Φ
  have : Fact (1 < q) := ⟨by omega⟩
  have heven : Φ.Even := fun x ↦ by
    have heq : (-x = 1 ∨ -x = -1) ↔ (x = 1 ∨ x = -1) := by
      rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]
    simp only [Φ, symmOneFun, heq]
  have hdir : IsDirichletType Φ := isDirichletType_iff.mpr fun x hx ↦ by
    dsimp only [Φ, symmOneFun]; refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hx
    rcases h with rfl | rfl <;> [exact isUnit_one; exact isUnit_one.neg]
  have halg : IsAlgebraicValued Φ := isAlgebraicValued_iff.mpr fun x ↦ by
    dsimp only [Φ, symmOneFun]; split_ifs
    · exact_mod_cast isAlgebraic_natCast (R := ℚ) (A := ℂ) (k + 1)
    · exact isAlgebraic_zero
  have h1_val : Φ 1 = (k + 1 : ℂ) := by
    dsimp only [Φ, symmOneFun]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
  have hne : Φ ≠ 0 := fun h0 ↦ Nat.cast_add_one_ne_zero k (h1_val.symm.trans (congr_fun h0 1))
  have hderiv :
      deriv (ZMod.LFunction Φ) 0 =
        -(k + 1 : ℂ) * (Real.log (2 * Real.sin (Real.pi / q)) : ℂ) := by
    rw [eq_8eq9_q_ge_three hq heven hdir]
    have h1_mem : 1 ∈ halfCoprimeSet q := mem_halfCoprimeSet.mpr ⟨le_rfl, by omega, by simp⟩
    have hsum : ∑ a ∈ halfCoprimeSet q, Φ a * (Real.log (2 * Real.sin (a * Real.pi / q)) : ℂ) =
        (k + 1 : ℂ) * (Real.log (2 * Real.sin (Real.pi / q)) : ℂ) := by
      rw [Finset.sum_eq_single 1]
      · simp [h1_val]
      · intro a ha ha1
        have ha_lt : a < q := by have := mem_halfCoprimeSet.mp ha; omega
        have hnot1 : (a : ZMod q) ≠ 1 := fun h ↦ ha1 <| by
          have hv := congr_arg ZMod.val h
          rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_one q] at hv
        have hnot_neg1 : (a : ZMod q) ≠ -1 := fun h ↦ by
          have h10 : (1 : ZMod q) ≠ 0 := fun h0 ↦ by
            have hv0 := congr_arg ZMod.val h0; rw [ZMod.val_one q, ZMod.val_zero] at hv0; omega
          have hv := congr_arg ZMod.val h
          rw [ZMod.val_natCast_of_lt ha_lt, ZMod.neg_val,
            ite_eq_right_iff.mpr (fun h_eq ↦ absurd h_eq h10), ZMod.val_one q] at hv
          have := mem_halfCoprimeSet.mp ha; omega
        have hΦa : Φ a = 0 := by
          dsimp only [Φ, symmOneFun]
          exact ite_eq_right_iff.mpr fun h ↦ by rcases h with h | h <;> contradiction
        rw [hΦa, zero_mul]
      · exact fun hnot ↦ absurd h1_mem hnot
    rw [hsum]; ring
  have htr : Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) := by
    rw [hderiv]
    have hrat : (2 * Real.sin (Real.pi / q) : ℝ) =
        2 * Real.sin ((((1 : ℚ) / (q : ℚ) : ℚ) : ℝ) * Real.pi) := by push_cast; ring_nf
    have hlog_mem : (Real.log (2 * Real.sin (Real.pi / q)) : ℂ) ∈ TauCeti.algebraicLogs :=
      TauCeti.ofReal_log_mem_algebraicLogs
        ((IsIntegral.tower_top (R := ℤ) (A := ℚ) (B := ℝ)
          (by rw [hrat]; exact Real.isIntegral_two_mul_sin_rat_mul_pi ((1 : ℚ) / q))).isAlgebraic)
    have hsin_pos : 0 < 2 * Real.sin (Real.pi / q) := by
      simpa using Real.two_mul_sin_mul_pi_div_pos (q := q) zero_lt_one (by omega)
    have hlog_ne : (Real.log (2 * Real.sin (Real.pi / q)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hsin_pos
        (two_mul_sin_pi_div_ne_one hq hq6))
    have halg_k : IsAlgebraic ℚ (-(k + 1 : ℂ)) :=
      ((isAlgebraic_natCast (R := ℚ) (A := ℂ) k).add isAlgebraic_one).neg
    have hres := TauCeti.transcendental_sum_mul_of_linearIndependent_algebraicLogs (ι := Fin 1)
      (β := fun _ ↦ -(k + 1 : ℂ)) (fun _ ↦ hlog_mem)
      (LinearIndependent.of_subsingleton (0 : Fin 1) hlog_ne) (fun _ ↦ halg_k)
      ⟨0, neg_ne_zero.mpr (Nat.cast_add_one_ne_zero k)⟩
    simpa [Fin.sum_univ_one] using hres
  exact ⟨heven, hdir, halg, hne, hderiv, htr⟩

/-- Sharp fixed-modulus dichotomy for composite `q ≥ 2` with `q ≠ 6`: there exist injective
infinite families `Φ₀` and `Φ₁` of nonzero even Dirichlet-type algebraic-valued functions modulo
`q` such that `L'(0, Φ₀ k) = 0` for all `k` while `L'(0, Φ₁ k)` is transcendental over `ℚ` and
injective in `k`. -/
theorem cor2_fixed_modulus_repaired {q : ℕ} [NeZero q] (hq : 2 ≤ q) (hnp : ¬ IsPrimePow q)
    (hq6 : q ≠ 6) :
    ∃ Φ₀ Φ₁ : ℕ → (ZMod q → ℂ),
      Function.Injective Φ₀ ∧ Function.Injective Φ₁ ∧
      (∀ k, (Φ₀ k).Even ∧ IsDirichletType (Φ₀ k) ∧ IsAlgebraicValued (Φ₀ k) ∧
        Φ₀ k ≠ 0 ∧ deriv (ZMod.LFunction (Φ₀ k)) 0 = 0) ∧
      (∀ k, (Φ₁ k).Even ∧ IsDirichletType (Φ₁ k) ∧ IsAlgebraicValued (Φ₁ k) ∧
        Φ₁ k ≠ 0 ∧ Transcendental ℚ (deriv (ZMod.LFunction (Φ₁ k)) 0)) ∧
      Function.Injective (fun k ↦ deriv (ZMod.LFunction (Φ₁ k)) 0) := by
  have hq2 : q ≠ 2 := fun h ↦ hnp (h ▸ Nat.prime_two.isPrimePow)
  have hq3 : 3 ≤ q := by omega
  let Φ₀ : ℕ → (ZMod q → ℂ) := fun k ↦ unitConstFun q (k + 1 : ℂ)
  let Φ₁ : ℕ → (ZMod q → ℂ) := fun k ↦ symmOneFun q (k + 1 : ℂ)
  refine ⟨Φ₀, Φ₁, ?_, ?_, fun k ↦ unitConstFun_props hq3 hnp k, fun k ↦ ?_, ?_⟩
  · intro k₁ k₂ h
    have : Fact (1 < q) := ⟨by omega⟩
    have hv : ∀ k, Φ₀ k 1 = (k + 1 : ℂ) := fun k ↦ by
      dsimp only [Φ₀, unitConstFun]; rw [ZMod.val_one q]
      exact ite_eq_left_iff.mpr fun hc ↦ absurd (Nat.coprime_one_left q) hc
    exact_mod_cast add_right_cancel ((hv k₁).symm.trans ((congr_fun h 1).trans (hv k₂)))
  · intro k₁ k₂ h
    have hv : ∀ k, Φ₁ k 1 = (k + 1 : ℂ) := fun k ↦ by
      dsimp only [Φ₁, symmOneFun]; exact ite_eq_left_iff.mpr fun hc ↦ absurd (Or.inl rfl) hc
    exact_mod_cast add_right_cancel ((hv k₁).symm.trans ((congr_fun h 1).trans (hv k₂)))
  · have hp := symmOneFun_props hq3 hq6 k
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2⟩
  · intro k₁ k₂ h
    dsimp only [Φ₁] at h
    rw [(symmOneFun_props hq3 hq6 k₁).2.2.2.2.1, (symmOneFun_props hq3 hq6 k₂).2.2.2.2.1] at h
    have hsin_pos : 0 < 2 * Real.sin (Real.pi / q) := by
      simpa using Real.two_mul_sin_mul_pi_div_pos (q := q) zero_lt_one (by omega)
    have hlog_ne : (Real.log (2 * Real.sin (Real.pi / q)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hsin_pos
        (two_mul_sin_pi_div_ne_one hq3 hq6))
    exact_mod_cast add_right_cancel (neg_inj.mp (mul_right_cancel₀ hlog_ne h))

/-- Varying-modulus dichotomy: both `L'(0, Φ) = 0` and `Transcendental ℚ (L'(0, Φ))` occur for
infinitely many pairs `(q, Φ)` with `q ≥ 2`, `Φ ≠ 0`, `Φ` even, Dirichlet-type, and
algebraic-valued (indeed with infinitely many distinct moduli). -/
theorem cor2_varying_modulus :
    {p : Σ q : ℕ, ZMod q → ℂ |
        ∃ _ : NeZero p.1, 2 ≤ p.1 ∧ p.2.Even ∧ IsDirichletType p.2 ∧ IsAlgebraicValued p.2 ∧
          p.2 ≠ 0 ∧ deriv (ZMod.LFunction p.2) 0 = 0}.Infinite ∧
      {p : Σ q : ℕ, ZMod q → ℂ |
        ∃ _ : NeZero p.1, 2 ≤ p.1 ∧ p.2.Even ∧ IsDirichletType p.2 ∧ IsAlgebraicValued p.2 ∧
          p.2 ≠ 0 ∧ Transcendental ℚ (deriv (ZMod.LFunction p.2) 0)}.Infinite := by
  have hmod_np : ∀ k : ℕ, ¬ IsPrimePow (6 * (k + 2)) := by
    rintro k ⟨p, n, hp_prime, _, hpn⟩
    have hp : p.Prime := Nat.prime_iff.mpr hp_prime
    have h2 : p = 2 := (Nat.Prime.dvd_iff_eq hp (by decide)).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two
        (show 2 ∣ p ^ n by rw [hpn]; exact ⟨3 * (k + 2), by ring⟩))
    have h3 : p = 3 := (Nat.Prime.dvd_iff_eq hp (by decide)).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_three
        (show 3 ∣ p ^ n by rw [hpn]; exact ⟨2 * (k + 2), by ring⟩))
    omega
  let f₀ : ℕ → Σ q : ℕ, ZMod q → ℂ :=
    fun k ↦ ⟨6 * (k + 2), unitConstFun (6 * (k + 2)) ((0 : ℕ) + 1 : ℂ)⟩
  let f₁ : ℕ → Σ q : ℕ, ZMod q → ℂ :=
    fun k ↦ ⟨6 * (k + 2), symmOneFun (6 * (k + 2)) ((0 : ℕ) + 1 : ℂ)⟩
  have hf₀_inj : Function.Injective f₀ := fun k₁ k₂ h ↦ by
    have hfst := congr_arg Sigma.fst h; dsimp only [f₀] at hfst; omega
  have hf₁_inj : Function.Injective f₁ := fun k₁ k₂ h ↦ by
    have hfst := congr_arg Sigma.fst h; dsimp only [f₁] at hfst; omega
  refine ⟨Set.infinite_of_injective_forall_mem hf₀_inj fun k ↦ ?_,
    Set.infinite_of_injective_forall_mem hf₁_inj fun k ↦ ?_⟩
  · have hp := unitConstFun_props (q := 6 * (k + 2)) (by omega) (hmod_np k) 0
    have hnz : NeZero (6 * (k + 2)) := ⟨by omega⟩
    have h2 : 2 ≤ 6 * (k + 2) := by omega
    exact ⟨hnz, h2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
  · have hp := symmOneFun_props (q := 6 * (k + 2)) (by omega) (by omega) 0
    have hnz : NeZero (6 * (k + 2)) := ⟨by omega⟩
    have h2 : 2 ≤ 6 * (k + 2) := by omega
    exact ⟨hnz, h2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2⟩

end Papers.arxiv_2408_13737
