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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2408_13737.RefutedProp3

import PaperLib.NumberTheory.Cyclotomic.SineProduct
import PaperLib.NumberTheory.Transcendental.Baker
import Mathlib.NumberTheory.Niven
import TauCeti.NumberTheory.Transcendental.AlgebraicLogs

/-!
# Refutation of Log-Sine Algebraic Independence Criterion

This module formalizes the refutation of the log-sine `ℚ̄`-linear independence equivalence in
Chatterjee and Dhillon (`arXiv:2408.13737`). All declarations lie strictly inside
`namespace Papers.arxiv_2408_13737` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Prop4Cond`, `prop4SineSet`, `prop4Basis`, `prop4SineSet_eq_openHalfCoprimeSet`,
  `linearIndependent_prop4Basis_iff_arcsin`: arithmetic disjunction on `q`, `arcsin`-excluded
  coprime half-interval set, basis `{π, log 2} ∪ {log(2 sin(aπ/q))}`, and equivalence with the
  literal `arcsin` filtering.
- `prop4_counterexample_34`, `prop4_counterexample_84`, `prop4_counterexample_204`,
  `prop4_counterexample_102`: backward counterexamples (`q = 34`, `84`, `204`, `102`) exhibiting
  `ℚ`-linear (and hence `ℚ̄`-linear) dependencies despite `Prop4Cond q`.
- `prop4_counterexample_21`: forward counterexample (`¬ Prop4Cond 21`, yet `prop4Basis 21` is
  linearly independent over `ℚ̄`).
- `prop4_refuted`, `nonvacuity_prop4_cond_b_d`: refutation of both implications and the
  equivalence (for `prop4Basis` and in literal `arcsin` form), plus non-vacuity witnesses at
  `q = 34, 84, 204, 102`.

## Source correspondence

- **Proposition 2.3 (`\label{prop4}`, `main.tex:418-426`)**: claimed necessary and sufficient
  conditions `(a)`–`(d)` for `ℚ̄`-linear independence of `π`, `log 2`, and `{log(2 sin(aπ/q)) |
  1 < a < q/2, (a, q) = 1, a/q ≠ (1/π) arcsin(1/2^α), α ∈ ℚ}`.

## Formalization Notes

- **Proposition 2.3 (`\label{prop4}`, `main.tex:418-426`) fails in both directions**:
  - **Backward failures**: `Prop4Cond q` holds at `q = 34 = 2 * 17` (the `2 * p^n` clause),
    `q = 84` and `q = 204` (the Pei–Feng clause), and `q = 102 = 2 * 51` (the `2 * m` clause with
    `PeiFengCondIII 51`), yet induced even quadratic characters from `17` or `28` satisfy
    `L'(0, χ) = 0`, producing nontrivial `ℚ`-linear dependencies among the log-sines alone.
  - **Forward failure**: `¬ Prop4Cond 21`, yet `prop4Basis 21` is linearly independent over `ℚ̄`.
  - **Self-reference typo (`main.tex:423-424`)**: prints `"proposition 2.3"` instead of
    `Proposition \ref{prop3}` (compiled Proposition 2.2).
-/

public section

namespace Papers.arxiv_2408_13737

/-! ### 1. Log-Sine Basis Definitions and `arcsin` Equivalence -/

/-- Disjunction of the four arithmetic conditions on `q`: prime power, `2 * p ^ n` (`p` odd
prime, `n ≥ 1`), `SatisfiesPeiFengProp3 q`, or `2 * m` with `PeiFengCondIII m ∨ PeiFengCondV m`.
-/
def Prop4Cond (q : ℕ) : Prop :=
  IsPrimePow q ∨
    (∃ p n : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ n ∧ q = 2 * p ^ n) ∨
    SatisfiesPeiFengProp3 q ∨
    (∃ m : ℕ, q = 2 * m ∧ (PeiFengCondIII m ∨ PeiFengCondV m))

/-- Definitional equality for `Prop4Cond`. -/
lemma prop4Cond_def (q : ℕ) :
    Prop4Cond q = (IsPrimePow q ∨ (∃ p n : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ n ∧ q = 2 * p ^ n) ∨
      SatisfiesPeiFengProp3 q ∨ (∃ m : ℕ, q = 2 * m ∧ (PeiFengCondIII m ∨ PeiFengCondV m))) := by
  rfl

/-- Unfolding equivalence for `Prop4Cond`. -/
@[simp]
lemma prop4Cond_iff {q : ℕ} :
    Prop4Cond q ↔ IsPrimePow q ∨ (∃ p n : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ n ∧ q = 2 * p ^ n) ∨
      SatisfiesPeiFengProp3 q ∨ (∃ m : ℕ, q = 2 * m ∧ (PeiFengCondIII m ∨ PeiFengCondV m)) :=
  Iff.rfl

/-- Equivalence of `Prop4Cond` when the second disjunct allows `n : ℕ` (`n = 0` gives `q = 2`,
already a prime power). -/
lemma prop4Cond_iff_nat_exp {q : ℕ} :
    Prop4Cond q ↔
      IsPrimePow q ∨ (∃ p n : ℕ, p.Prime ∧ p ≠ 2 ∧ q = 2 * p ^ n) ∨
        SatisfiesPeiFengProp3 q ∨ (∃ m : ℕ, q = 2 * m ∧ (PeiFengCondIII m ∨ PeiFengCondV m)) := by
  constructor
  · rintro (h | ⟨p, n, hp, hp2, _, rfl⟩ | h | h)
    exacts [Or.inl h, Or.inr (Or.inl ⟨p, n, hp, hp2, rfl⟩),
      Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  · rintro (h | ⟨p, n, hp, hp2, rfl⟩ | h | h)
    · exact Or.inl h
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Or.inl (by rw [pow_zero, mul_one]; exact Nat.Prime.isPrimePow Nat.prime_two)
      · exact Or.inr (Or.inl ⟨p, n, hp, hp2, hn, rfl⟩)
    exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]

/-- Coprime strict half-interval residues `{a ∈ (1, q/2) | gcd(a, q) = 1}` excluding points where
`2 sin(aπ/q) = 2^(1 - α)` for some `α ∈ ℚ`. -/
noncomputable def prop4SineSet (q : ℕ) : Finset ℕ := by
  classical
  exact (openHalfCoprimeSet q).filter fun a ↦
    ¬ ∃ α : ℚ, 2 * Real.sin ((a : ℝ) * Real.pi / q) = (2 : ℝ) ^ ((1 : ℝ) - α)

/-- Definitional equality for `prop4SineSet`. -/
lemma prop4SineSet_def (q : ℕ) :
    prop4SineSet q = by
      classical
      exact (openHalfCoprimeSet q).filter fun a ↦
        ¬ ∃ α : ℚ, 2 * Real.sin ((a : ℝ) * Real.pi / q) = (2 : ℝ) ^ ((1 : ℝ) - α) := by
  rfl

/-- Membership characterization for `prop4SineSet`. -/
@[simp]
lemma mem_prop4SineSet {q a : ℕ} :
    a ∈ prop4SineSet q ↔ a ∈ openHalfCoprimeSet q ∧
      ¬ ∃ α : ℚ, 2 * Real.sin ((a : ℝ) * Real.pi / q) = (2 : ℝ) ^ ((1 : ℝ) - α) := by
  classical
  dsimp only [prop4SineSet]
  exact Finset.mem_filter

/-- Exact equivalence between `a/q = (1/π) arcsin(1/2^α)` and `2 sin(aπ/q) = 2^(1 - α)` on
`1 < a < q/2`. -/
lemma arcsin_inv_two_rpow_eq_iff_two_mul_sin_eq {q a : ℕ} (ha : a ∈ openHalfCoprimeSet q)
    (α : ℚ) :
    (a : ℝ) / q = (1 / Real.pi) * Real.arcsin (1 / (2 : ℝ) ^ (α : ℝ)) ↔
      2 * Real.sin ((a : ℝ) * Real.pi / q) = (2 : ℝ) ^ ((1 : ℝ) - α) := by
  have ha_mem := mem_openHalfCoprimeSet.mp ha
  have hq_pos : (0 : ℝ) < q := by
    have : (1 : ℝ) < q / 2 := lt_trans (by exact_mod_cast ha_mem.1) ha_mem.2.1; linarith
  have harg_Ioo : (a : ℝ) * Real.pi / q ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    refine ⟨?_, ?_⟩
    · have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
      linarith [Real.pi_pos, div_pos (mul_pos ha_pos Real.pi_pos) hq_pos]
    · rw [div_lt_div_iff₀ hq_pos two_pos]
      have h2a : (2 * a : ℝ) < q := by linarith [ha_mem.2.1]
      nlinarith [Real.pi_pos]
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have harc : ((a : ℝ) / q = (1 / Real.pi) * Real.arcsin (1 / (2 : ℝ) ^ (α : ℝ))) ↔
      Real.arcsin (1 / (2 : ℝ) ^ (α : ℝ)) = (a : ℝ) * Real.pi / q := by
    rw [one_div_mul_eq_div]; constructor <;> intro h
    · have hm := congr_arg (· * Real.pi) h; rw [div_mul_cancel₀ _ hpi0] at hm; rw [← hm]; ring
    · rw [h]; field_simp [hpi0]
  rw [harc, Real.arcsin_eq_iff_eq_sin harg_Ioo,
    show (2 : ℝ) ^ ((1 : ℝ) - α) = 2 * ((1 : ℝ) / (2 : ℝ) ^ (α : ℝ)) by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring]
  constructor <;> intro h <;> linarith

/-- Membership characterization for `prop4SineSet` in the literal `arcsin` exclusion form. -/
lemma mem_prop4SineSet_iff_arcsin {q a : ℕ} :
    a ∈ prop4SineSet q ↔ a ∈ openHalfCoprimeSet q ∧
      ∀ α : ℚ, (a : ℝ) / q ≠ (1 / Real.pi) * Real.arcsin (1 / (2 : ℝ) ^ (α : ℝ)) := by
  rw [mem_prop4SineSet]
  exact ⟨fun ⟨ha, hnot⟩ ↦ ⟨ha, fun α hα ↦
      hnot ⟨α, (arcsin_inv_two_rpow_eq_iff_two_mul_sin_eq ha α).mp hα⟩⟩,
    fun ⟨ha, hnot⟩ ↦ ⟨ha, fun ⟨α, hα⟩ ↦
      hnot α ((arcsin_inv_two_rpow_eq_iff_two_mul_sin_eq ha α).mpr hα)⟩⟩

/-- Family consisting of `π`, `log 2`, and `log(2 sin(aπ/q))` for `a ∈ prop4SineSet q`. -/
noncomputable def prop4Basis (q : ℕ) : Fin 2 ⊕ prop4SineSet q → ℂ :=
  Sum.elim ![(Real.pi : ℂ), (Real.log 2 : ℂ)]
    fun a : prop4SineSet q ↦ (Real.log (2 * Real.sin ((a.1 : ℝ) * Real.pi / q)) : ℂ)

/-- Definitional equality for `prop4Basis`. -/
lemma prop4Basis_def (q : ℕ) :
    prop4Basis q = Sum.elim ![(Real.pi : ℂ), (Real.log 2 : ℂ)]
      fun a : prop4SineSet q ↦ (Real.log (2 * Real.sin ((a.1 : ℝ) * Real.pi / q)) : ℂ) := by
  rfl

/-- Application of `prop4Basis` at `Sum.inl 0` (`π`). -/
@[simp]
lemma prop4Basis_apply_inl_zero (q : ℕ) : prop4Basis q (Sum.inl 0) = (Real.pi : ℂ) := by rfl

/-- Application of `prop4Basis` at `Sum.inl 1` (`log 2`). -/
@[simp]
lemma prop4Basis_apply_inl_one (q : ℕ) : prop4Basis q (Sum.inl 1) = (Real.log 2 : ℂ) := by rfl

/-- Application of `prop4Basis` at `Sum.inr a` (`log(2 sin(aπ/q))`). -/
@[simp]
lemma prop4Basis_apply_inr (q : ℕ) (a : prop4SineSet q) :
    prop4Basis q (Sum.inr a) = (Real.log (2 * Real.sin ((a.1 : ℝ) * Real.pi / q)) : ℂ) := by
  rfl

/-- For `2 ≤ q` with `q ∉ {4, 6}`, `prop4SineSet q` coincides with `openHalfCoprimeSet q`. -/
lemma prop4SineSet_eq_openHalfCoprimeSet {q : ℕ} (hq : 2 ≤ q) (hq4 : q ≠ 4) (hq6 : q ≠ 6) :
    prop4SineSet q = openHalfCoprimeSet q := by
  ext a; rw [mem_prop4SineSet, and_iff_left_iff_imp]; intro ha
  have ha_mem := mem_openHalfCoprimeSet.mp ha
  have h2a : 2 * a < q := by have := natCast_lt_half_iff.mp ha_mem.2.1; omega
  rw [Real.two_mul_sin_rat_mul_pi_eq_two_rpow_iff hq ha_mem.1.le h2a ha_mem.2.2]
  rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction

/-- Equivalence between `LinearIndependent (integralClosure ℚ ℂ) (prop4Basis q)` and the
literal `arcsin`-filtered family. -/
theorem linearIndependent_prop4Basis_iff_arcsin (q : ℕ) :
    LinearIndependent (integralClosure ℚ ℂ) (prop4Basis q) ↔
      LinearIndependent (integralClosure ℚ ℂ)
        (Sum.elim ![(Real.pi : ℂ), (Real.log 2 : ℂ)]
          (fun a : {a : ℕ // a ∈ openHalfCoprimeSet q ∧
              ∀ α : ℚ, ((a : ℕ) : ℝ) / q ≠
                (1 / Real.pi) * Real.arcsin (1 / (2 : ℝ) ^ (α : ℝ))} ↦
            (Real.log (2 * Real.sin ((a.1 : ℝ) * Real.pi / q)) : ℂ))) := by
  let S := {a : ℕ // a ∈ openHalfCoprimeSet q ∧
    ∀ α : ℚ, ((a : ℕ) : ℝ) / q ≠ (1 / Real.pi) * Real.arcsin (1 / (2 : ℝ) ^ (α : ℝ))}
  let e : Fin 2 ⊕ prop4SineSet q ≃ Fin 2 ⊕ S := Equiv.sumCongr (Equiv.refl (Fin 2))
    (Equiv.subtypeEquivRight fun _ ↦ mem_prop4SineSet_iff_arcsin)
  have hcomp :
      (Sum.elim ![(Real.pi : ℂ), (Real.log 2 : ℂ)]
        (fun a : S ↦ (Real.log (2 * Real.sin ((a.1 : ℝ) * Real.pi / q)) : ℂ))) ∘ e =
        prop4Basis q := by
    ext x; rcases x with i | a <;> [fin_cases i <;> rfl; rfl]
  constructor
  · intro hli
    have hcomp' :
        (Sum.elim ![(Real.pi : ℂ), (Real.log 2 : ℂ)]
          (fun a : S ↦ (Real.log (2 * Real.sin ((a.1 : ℝ) * Real.pi / q)) : ℂ))) =
          prop4Basis q ∘ e.symm := by rw [← hcomp]; ext x; simp
    rw [hcomp']; exact hli.comp e.symm e.symm.injective
  · intro hli; rw [← hcomp]; exact hli.comp e e.injective

/-! ### 2. Backward and Forward Counterexamples to Log-Sine Linear Independence -/

private lemma not_isPrimePow_of_mul_coprime (a b : ℕ) {q : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hcop : a.Coprime b) (hab : a * b = q) : ¬ IsPrimePow q := by
  rintro ⟨p, k, hp_prime, _, hpk⟩; have hp : p.Prime := Nat.prime_iff.mpr hp_prime
  have hdvd : ∀ c : ℕ, 1 < c → c ∣ p ^ k → p ∣ c := fun c hc hcp ↦ by
    rcases (Nat.dvd_prime_pow hp).mp hcp with ⟨_ | i, _, hi⟩
    · simp at hi; omega
    · exact hi ▸ dvd_pow_self p (Nat.succ_ne_zero i)
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd
    (hdvd a ha ⟨b, by rw [hab, hpk]⟩) (hdvd b hb ⟨a, by rw [mul_comm, hab, hpk]⟩))

private lemma log_two_mul_sin_mem_algebraicLogs (q a : ℕ) :
    (Real.log (2 * Real.sin (a * Real.pi / q)) : ℂ) ∈ TauCeti.algebraicLogs := by
  have hint : IsIntegral ℤ (2 * Real.sin (a * Real.pi / q)) := by
    rw [show (2 * Real.sin (a * Real.pi / q) : ℝ) =
      2 * Real.sin ((((a : ℚ) / (q : ℚ) : ℚ) : ℝ) * Real.pi) by push_cast; ring_nf]
    exact Real.isIntegral_two_mul_sin_rat_mul_pi ((a : ℚ) / (q : ℚ))
  exact TauCeti.ofReal_log_mem_algebraicLogs
    (IsIntegral.tower_top (R := ℤ) (A := ℚ) (B := ℝ) hint).isAlgebraic

private lemma linearIndependent_algebraic_option_pi_of_rat {ι : Type*} [Finite ι] {g : ι → ℝ}
    (hg_mem : ∀ i, (g i : ℂ) ∈ TauCeti.algebraicLogs) (hli : LinearIndependent ℚ g) :
    LinearIndependent (integralClosure ℚ ℂ)
      (fun o ↦ Option.elim o (Real.pi : ℂ) (fun i ↦ (g i : ℂ))) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let l' : Option ι → ℂ :=
    fun o ↦ Option.elim o ((Real.pi : ℂ) * Complex.I) (fun i ↦ (g i : ℂ))
  have hl'_mem : ∀ o, l' o ∈ TauCeti.algebraicLogs := fun o ↦ by
    cases o with | none => exact TauCeti.pi_mul_I_mem_algebraicLogs | some i => exact hg_mem i
  have hl'_li : LinearIndependent ℚ l' := by
    refine Fintype.linearIndependent_iff.mpr fun q hq o ↦ ?_
    rw [Fintype.sum_option] at hq
    simp only [l', Option.elim_none, Option.elim_some, Rat.smul_def] at hq
    cases o with
    | none =>
      have him : (q none : ℝ) * Real.pi = 0 := by
        simpa [Complex.im_sum] using congr_arg Complex.im hq
      exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)
    | some i =>
      have hre : ∑ j : ι, (q (some j) : ℝ) * g j = 0 := by
        simpa [Complex.re_sum] using congr_arg Complex.re hq
      exact Fintype.linearIndependent_iff.mp hli (fun j ↦ q (some j))
        (by simpa [Rat.smul_def] using hre) i
  have hl'_alg :=
    (TauCeti.linearIndependent_algebraic_iff_rat_of_algebraicLogs hl'_mem).mpr hl'_li
  refine Fintype.linearIndependent_iff.mpr fun c hc o ↦ ?_
  have hI_int : IsIntegral ℚ Complex.I :=
    ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.monic_X_pow_add_C _ (by norm_num), by simp⟩
  let Ibar : integralClosure ℚ ℂ := ⟨Complex.I, (mem_integralClosure_iff ℚ ℂ).mpr hI_int⟩
  let c' : Option ι → integralClosure ℚ ℂ :=
    fun o' ↦ Option.elim o' (-Ibar * c none) (fun i ↦ c (some i))
  have hrel : ∑ o' : Option ι, c' o' • l' o' = 0 := by
    rw [Fintype.sum_option] at hc ⊢
    simp only [c', l', Option.elim_none, Option.elim_some, Subalgebra.smul_def, smul_eq_mul]
      at hc ⊢
    have hpi : (-((Ibar : ℂ) * (c none : ℂ))) * ((Real.pi : ℂ) * Complex.I) =
        (c none : ℂ) * (Real.pi : ℂ) := by
      change (-(Complex.I * (c none : ℂ))) * ((Real.pi : ℂ) * Complex.I) =
        (c none : ℂ) * (Real.pi : ℂ)
      calc (-(Complex.I * (c none : ℂ))) * ((Real.pi : ℂ) * Complex.I)
        _ = -(c none : ℂ) * (Real.pi : ℂ) * (Complex.I * Complex.I) := by ring
        _ = (c none : ℂ) * (Real.pi : ℂ) := by rw [Complex.I_mul_I]; ring
    simpa [Ibar, hpi] using hc
  have hc' := Fintype.linearIndependent_iff.mp hl'_alg c' hrel
  cases o with
  | none =>
    have h0 : -Ibar * c none = 0 := hc' none
    have hmul : Ibar * (-Ibar * c none) = 0 := by rw [h0, mul_zero]
    have hI : Ibar * -Ibar = 1 := Subtype.ext (by change Complex.I * -Complex.I = 1; simp)
    rwa [← mul_assoc, hI, one_mul] at hmul
  | some i => exact hc' (some i)

private lemma not_prop4_linearIndependent_of_intChar {q : ℕ} [NeZero q] (hq10 : 10 < q)
    (hnp : ¬ IsPrimePow q) (h5cop : Nat.Coprime 5 q)
    (hw : ∃ χ : DirichletCharacter ℤ q, χ.Even ∧ χ ≠ 1 ∧ χ 5 = -1 ∧
      deriv (ZMod.LFunction (fun x : ZMod q ↦ ((χ x : ℤ) : ℂ))) 0 = 0) :
    ¬ LinearIndependent ℚ (fun a : prop4SineSet q ↦ Real.log (2 * Real.sin (a.1 * Real.pi / q))) ∧
      ¬ LinearIndependent (integralClosure ℚ ℂ) (prop4Basis q) := by
  obtain ⟨χ, hχ_even, _, hχ5, hder⟩ := hw
  let Φ : ZMod q → ℂ := fun x ↦ ((χ x : ℤ) : ℂ)
  have hev : Φ.Even := fun x ↦ by
    dsimp only [Φ]; rw [← neg_one_mul x, map_mul, hχ_even, one_mul]
  have hdir : IsDirichletType Φ := isDirichletType_iff.mpr fun x hx ↦ by
    dsimp only [Φ]; rw [χ.map_nonunit hx, Int.cast_zero]
  have hsum_real : ∑ a ∈ openHalfCoprimeSet q,
      ((χ a - 1 : ℤ) : ℝ) * Real.log (2 * Real.sin (a * Real.pi / q)) = 0 := by
    have h8eq21 := eq_8eq21 (by omega) hnp hev hdir
    rw [hder, eq_comm, neg_eq_zero] at h8eq21
    have hre := congr_arg Complex.re h8eq21; rw [Complex.zero_re, Complex.re_sum] at hre
    have hcongr : ∑ a ∈ openHalfCoprimeSet q,
        ((Φ a - Φ 1) * Real.log (2 * Real.sin (a * Real.pi / q))).re =
        ∑ a ∈ openHalfCoprimeSet q,
          ((χ a - 1 : ℤ) : ℝ) * Real.log (2 * Real.sin (a * Real.pi / q)) :=
      Finset.sum_congr rfl fun a _ ↦ by dsimp only [Φ]; rw [map_one]; simp
    rwa [hcongr] at hre
  have hset : prop4SineSet q = openHalfCoprimeSet q :=
    prop4SineSet_eq_openHalfCoprimeSet (by omega) (by omega) (by omega)
  have h5_mem : (5 : ℕ) ∈ openHalfCoprimeSet q :=
    mem_openHalfCoprimeSet.mpr ⟨by omega, natCast_lt_half_iff.mpr (by omega), h5cop⟩
  have h5_sine : (5 : ℕ) ∈ prop4SineSet q := hset.symm ▸ h5_mem
  have h5_ne : (χ (5 : ℕ) - 1 : ℤ) ≠ 0 := by
    change χ 5 - 1 ≠ 0; rw [hχ5]; norm_num
  have hsum_sine : ∑ a : prop4SineSet q,
      ((χ a.1 - 1 : ℤ) : ℚ) • Real.log (2 * Real.sin (a.1 * Real.pi / q)) = 0 := by
    rw [← hset, ← Finset.sum_coe_sort] at hsum_real; simpa [Rat.smul_def] using hsum_real
  refine ⟨fun hli ↦ ?_, fun hli ↦ ?_⟩
  · have hc := Fintype.linearIndependent_iff.mp hli (fun a ↦ ((χ a.1 - 1 : ℤ) : ℚ)) hsum_sine
      ⟨5, h5_sine⟩
    exact h5_ne (by exact_mod_cast hc)
  · let c : Fin 2 ⊕ prop4SineSet q → integralClosure ℚ ℂ :=
      Sum.elim (fun _ ↦ 0) (fun a ↦ ((χ a.1 - 1 : ℤ) : integralClosure ℚ ℂ))
    have hrel : ∑ i : Fin 2 ⊕ prop4SineSet q, c i • prop4Basis q i = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [c, Sum.elim_inl, zero_smul, Finset.sum_const_zero, zero_add, Sum.elim_inr,
        prop4Basis_apply_inr, Subalgebra.smul_def, smul_eq_mul]
      have hC := congr_arg (Complex.ofReal : ℝ → ℂ) hsum_sine
      simp only [Rat.smul_def, Rat.cast_intCast, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_intCast, Complex.ofReal_zero] at hC
      simpa using hC
    have hc0 := congr_arg Subtype.val
      (Fintype.linearIndependent_iff.mp hli c hrel (Sum.inr ⟨5, h5_sine⟩))
    have hc0' : ((χ (5 : ℕ) - 1 : ℤ) : ℂ) = 0 := by simpa [c] using hc0
    exact h5_ne (by exact_mod_cast hc0')

private lemma orderOf_unitOfCoprime_eq {a n d : ℕ} (hd : 0 < d) (hcop : a.Coprime n)
    (hd1 : (a : ZMod n) ^ d = 1) (hlt : ∀ m ∈ Finset.Ico 1 d, (a : ZMod n) ^ m ≠ 1) :
    orderOf (ZMod.unitOfCoprime a hcop) = d := by
  rw [orderOf_eq_iff hd]
  exact ⟨by ext; simpa [ZMod.coe_unitOfCoprime] using hd1, fun m hm hm0 hpow ↦
    hlt m (Finset.mem_Ico.mpr ⟨hm0, hm⟩)
      (by simpa [Units.ext_iff, ZMod.coe_unitOfCoprime] using hpow)⟩

private lemma isPrim_of_ord (n q d : ℕ) (hd : 0 < d) (hcop : n.Coprime q) (hqt : q.totient = d)
    (hd1 : (n : ZMod q) ^ d = 1) (hlt : ∀ m ∈ Finset.Ico 1 d, (n : ZMod q) ^ m ≠ 1) :
    IsPrimitiveRootMod n q :=
  isPrimitiveRootMod_iff.mpr ⟨hcop, hqt ▸ orderOf_unitOfCoprime_eq hd hcop hd1 hlt⟩

private lemma peiFengCondIII_51 : PeiFengCondIII 51 := by
  rw [peiFengCondIII_iff]
  exact ⟨3, 17, 1, 1, by decide, by decide, by decide, by decide, by decide, le_rfl, le_rfl,
    by norm_num, Or.inr ⟨by decide,
      isPrim_of_ord 3 (17 ^ 1) 16 (by omega) (by decide) (by decide) (by decide) (by decide),
      isPrim_of_ord 17 (3 ^ 1) 2 (by omega) (by decide) (by decide) (by decide) (by decide)⟩⟩

/-- Counterexample at `q = 34 = 2 * 17`: `Prop4Cond 34` holds via the `2 * p ^ n` condition, yet
the log-sines are already `ℚ`-linearly dependent (and `prop4Basis 34` is `ℚ̄`-dependent). -/
theorem prop4_counterexample_34 :
    2 ≤ 34 ∧ Prop4Cond 34 ∧
      ¬ LinearIndependent ℚ
        (fun a : prop4SineSet 34 ↦ Real.log (2 * Real.sin (a.1 * Real.pi / 34))) ∧
      ¬ LinearIndependent (integralClosure ℚ ℂ) (prop4Basis 34) := by
  have h := not_prop4_linearIndependent_of_intChar (q := 34) (by omega)
    (not_isPrimePow_of_mul_coprime 2 17 (by omega) (by omega) (by decide) (by norm_num))
    (by decide)
    (exists_even_intChar_deriv_LFunction_zero (q := 34) (by omega)
      (Or.inl ⟨by decide, by decide, by decide⟩))
  exact ⟨by omega, Or.inr (Or.inl ⟨17, 1, by decide, by decide, le_rfl, by norm_num⟩), h.1, h.2⟩

/-- Counterexample at `q = 84`: `Prop4Cond 84` holds via Pei–Feng conditions
(`SatisfiesPeiFengProp3 84`), yet `prop4Basis 84` is not linearly independent over `ℚ̄` or over
`ℚ`. -/
theorem prop4_counterexample_84 :
    2 ≤ 84 ∧ Prop4Cond 84 ∧
      ¬ LinearIndependent ℚ
        (fun a : prop4SineSet 84 ↦ Real.log (2 * Real.sin (a.1 * Real.pi / 84))) ∧
      ¬ LinearIndependent (integralClosure ℚ ℂ) (prop4Basis 84) := by
  have h := not_prop4_linearIndependent_of_intChar (q := 84) (by omega)
    (not_isPrimePow_of_mul_coprime 3 28 (by omega) (by omega) (by decide) (by norm_num))
    (by decide)
    (exists_even_intChar_deriv_LFunction_zero (q := 84) (by omega)
      (Or.inr ⟨by decide, by decide, by decide⟩))
  exact ⟨by omega, Or.inr (Or.inr (Or.inl satisfiesPeiFengProp3_84)), h.1, h.2⟩

/-- Counterexample at `q = 204`: `Prop4Cond 204` holds via Pei–Feng conditions
(`SatisfiesPeiFengProp3 204`), yet `prop4Basis 204` is not linearly independent over `ℚ̄` or over
`ℚ`. -/
theorem prop4_counterexample_204 :
    2 ≤ 204 ∧ Prop4Cond 204 ∧
      ¬ LinearIndependent ℚ
        (fun a : prop4SineSet 204 ↦ Real.log (2 * Real.sin (a.1 * Real.pi / 204))) ∧
      ¬ LinearIndependent (integralClosure ℚ ℂ) (prop4Basis 204) := by
  have h := not_prop4_linearIndependent_of_intChar (q := 204) (by omega)
    (not_isPrimePow_of_mul_coprime 4 51 (by omega) (by omega) (by decide) (by norm_num))
    (by decide)
    (exists_even_intChar_deriv_LFunction_zero (q := 204) (by omega)
      (Or.inl ⟨by decide, by decide, by decide⟩))
  exact ⟨by omega, Or.inr (Or.inr (Or.inl satisfiesPeiFengProp3_204)), h.1, h.2⟩

/-- Counterexample at `q = 102 = 2 * 51`: `Prop4Cond 102` holds via the `2 * m` condition
(`PeiFengCondIII 51`), yet `prop4Basis 102` is not linearly independent over `ℚ̄` or over `ℚ`. -/
theorem prop4_counterexample_102 :
    2 ≤ 102 ∧ Prop4Cond 102 ∧
      ¬ LinearIndependent ℚ
        (fun a : prop4SineSet 102 ↦ Real.log (2 * Real.sin (a.1 * Real.pi / 102))) ∧
      ¬ LinearIndependent (integralClosure ℚ ℂ) (prop4Basis 102) := by
  have h := not_prop4_linearIndependent_of_intChar (q := 102) (by omega)
    (not_isPrimePow_of_mul_coprime 2 51 (by omega) (by omega) (by decide) (by norm_num))
    (by decide)
    (exists_even_intChar_deriv_LFunction_zero (q := 102) (by omega)
      (Or.inl ⟨by decide, by decide, by decide⟩))
  exact ⟨by omega, Or.inr (Or.inr (Or.inr ⟨51, by norm_num, Or.inl peiFengCondIII_51⟩)), h.1, h.2⟩

/-- Forward counterexample at `q = 21`: `¬ Prop4Cond 21`, yet `prop4Basis 21` is linearly
independent over `ℚ̄ = integralClosure ℚ ℂ`. -/
theorem prop4_counterexample_21 :
    2 ≤ 21 ∧ ¬ Prop4Cond 21 ∧ LinearIndependent (integralClosure ℚ ℂ) (prop4Basis 21) := by
  have hnp21 : ¬ IsPrimePow 21 :=
    not_isPrimePow_of_mul_coprime 3 7 (by omega) (by omega) (by decide) (by norm_num)
  have hnot_cond : ¬ Prop4Cond 21 := by
    rw [prop4Cond_iff]; rintro (h | ⟨_, _, _, _, _, hm⟩ | h | ⟨_, hm, _⟩)
    exacts [hnp21 h, by omega, not_satisfiesPeiFengProp3_21 h, by omega]
  have hopt := linearIndependent_algebraic_option_pi_of_rat
    (g := fun o : Option (openHalfCoprimeSet 21) ↦
      Option.elim o (Real.log 2) (fun a ↦ Real.log (2 * Real.sin (a.1 * Real.pi / 21))))
    (fun o ↦ by
      cases o with
      | none =>
        simpa using TauCeti.ofReal_log_mem_algebraicLogs (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
      | some a => exact log_two_mul_sin_mem_algebraicLogs 21 a.1)
    linearIndependent_rat_log_two_log_two_mul_sin_openHalf_21
  have hset : prop4SineSet 21 = openHalfCoprimeSet 21 :=
    prop4SineSet_eq_openHalfCoprimeSet (by omega) (by omega) (by omega)
  let e1 : openHalfCoprimeSet 21 ≃ prop4SineSet 21 :=
    Equiv.subtypeEquiv (Equiv.refl ℕ) fun _ ↦ by rw [hset]; rfl
  let e : Fin 2 ⊕ prop4SineSet 21 ≃ Option (Option (openHalfCoprimeSet 21)) :=
    { toFun := Sum.elim (Fin.cases none (fun _ ↦ some none)) (fun a ↦ some (some (e1.symm a)))
      invFun := fun o ↦
        Option.elim o (Sum.inl 0) (fun o' ↦ Option.elim o' (Sum.inl 1) (fun a ↦ Sum.inr (e1 a)))
      left_inv := fun x ↦ by rcases x with i | a <;> [fin_cases i <;> rfl; simp]
      right_inv := fun o ↦ by rcases o with _ | (_ | a) <;> [rfl; rfl; simp] }
  have hcomp :
      (fun o ↦ Option.elim o (Real.pi : ℂ) (fun o' ↦ ((Option.elim o' (Real.log 2)
          (fun a ↦ Real.log (2 * Real.sin (a.1 * Real.pi / 21))) : ℝ) : ℂ))) ∘ e =
        prop4Basis 21 := by
    ext x; rcases x with i | a <;> [fin_cases i <;> rfl; rfl]
  refine ⟨by omega, hnot_cond, ?_⟩; rw [← hcomp]; exact hopt.comp e e.injective

/-- Refutation of the log-sine algebraic-independence equivalence: both implications and the
biconditional fail, both on `prop4Basis` and in the literal `arcsin`-filtered form. -/
theorem prop4_refuted :
    (¬ ∀ q : ℕ, 2 ≤ q → (LinearIndependent (integralClosure ℚ ℂ) (prop4Basis q) → Prop4Cond q)) ∧
    (¬ ∀ q : ℕ, 2 ≤ q → (Prop4Cond q → LinearIndependent (integralClosure ℚ ℂ) (prop4Basis q))) ∧
    (¬ ∀ q : ℕ, 2 ≤ q → (LinearIndependent (integralClosure ℚ ℂ) (prop4Basis q) ↔ Prop4Cond q)) ∧
    (¬ ∀ q : ℕ, 2 ≤ q →
      (LinearIndependent (integralClosure ℚ ℂ)
        (Sum.elim ![(Real.pi : ℂ), (Real.log 2 : ℂ)]
          (fun a : {a : ℕ // a ∈ openHalfCoprimeSet q ∧
              ∀ α : ℚ, ((a : ℕ) : ℝ) / q ≠
                (1 / Real.pi) * Real.arcsin (1 / (2 : ℝ) ^ (α : ℝ))} ↦
            (Real.log (2 * Real.sin ((a.1 : ℝ) * Real.pi / q)) : ℂ))) ↔ Prop4Cond q)) :=
  ⟨fun hall ↦ prop4_counterexample_21.2.1 (hall 21 (by omega) prop4_counterexample_21.2.2),
    fun hall ↦ prop4_counterexample_34.2.2.2 (hall 34 (by omega) prop4_counterexample_34.2.1),
    fun hall ↦ prop4_counterexample_21.2.1 ((hall 21 (by omega)).mp prop4_counterexample_21.2.2),
    fun hall ↦ prop4_counterexample_21.2.1
      ((hall 21 (by omega)).mp ((linearIndependent_prop4Basis_iff_arcsin 21).mp
        prop4_counterexample_21.2.2))⟩

/-- Non-vacuity witness for the last three disjuncts of `Prop4Cond` at `q = 34`, `q = 84`,
`q = 204`, and `q = 102`, each with nonempty `prop4SineSet q`. -/
theorem nonvacuity_prop4_cond_b_d :
    (2 ≤ 34 ∧ (∃ p n : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ n ∧ 34 = 2 * p ^ n) ∧
      (prop4SineSet 34).Nonempty) ∧
    (2 ≤ 84 ∧ SatisfiesPeiFengProp3 84 ∧ (prop4SineSet 84).Nonempty) ∧
    (2 ≤ 204 ∧ SatisfiesPeiFengProp3 204 ∧ (prop4SineSet 204).Nonempty) ∧
    (2 ≤ 102 ∧ (∃ m : ℕ, 102 = 2 * m ∧ (PeiFengCondIII m ∨ PeiFengCondV m)) ∧
      (prop4SineSet 102).Nonempty) := by
  have h5_ne : ∀ q : ℕ, 10 < q → q ≠ 4 → q ≠ 6 → Nat.Coprime 5 q →
      (prop4SineSet q).Nonempty := fun q hq10 hq4 hq6 hcop ↦
    ⟨5, by rw [prop4SineSet_eq_openHalfCoprimeSet (by omega) hq4 hq6, mem_openHalfCoprimeSet,
        natCast_lt_half_iff]; exact ⟨by omega, by omega, hcop⟩⟩
  exact ⟨⟨by omega, ⟨17, 1, by decide, by decide, le_rfl, by norm_num⟩,
      h5_ne 34 (by omega) (by omega) (by omega) (by decide)⟩,
    ⟨by omega, satisfiesPeiFengProp3_84, h5_ne 84 (by omega) (by omega) (by omega) (by decide)⟩,
    ⟨by omega, satisfiesPeiFengProp3_204, h5_ne 204 (by omega) (by omega) (by omega) (by decide)⟩,
    ⟨by omega, ⟨51, by norm_num, Or.inl peiFengCondIII_51⟩,
      h5_ne 102 (by omega) (by omega) (by omega) (by decide)⟩⟩

end Papers.arxiv_2408_13737
