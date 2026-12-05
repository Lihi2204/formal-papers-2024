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

public import PaperLib.NumberTheory.LSeries.DirichletZeroDeriv
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.ZMod
public import Mathlib.RingTheory.Algebraic.Basic

import PaperLib.NumberTheory.Cyclotomic.SineProduct
import PaperLib.NumberTheory.LSeries.HurwitzZetaDeriv
import PaperLib.NumberTheory.Transcendental.Baker
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.Niven
import TauCeti.NumberTheory.Transcendental.AlgebraicLogs

/-!
# Definitions, Basic Derivative Formulas, Gun–Murty–Rath, and Baker Prerequisites

This module formalizes the foundational definitions, derivative identities, Gun–Murty–Rath
dichotomy, Baker's theorem, and Pei–Feng cyclotomic unit conditions for Chatterjee and Dhillon
(`arXiv:2408.13737`).

## Main declarations

- `IsPeriodic`, `toZModFun`, `IsDirichletType`, `IsAlgebraicValued`, `IsConstOnUnits`,
  `halfCoprimeSet`, `openHalfCoprimeSet`: core arithmetic-function predicates and residue sets.
- `eq_8eq5_lSeries`, `eq_8eq5_hurwitz`, `eq_8eq6`, `eq_8eq7`, `eq_8eq8_q_ge_three`,
  `eq_8eq9_q_ge_three`, `counterexample_8eq9_mod_two`,
  `deriv_LFunction_zero_of_even_dirichletType_ge_two`: Hurwitz zeta and `L'(0, Φ)` derivative
  formulas, `q = 2` counterexample, and sharp `q ≥ 2` formula.
- `isConstOnUnits_iff_algebraicValued_piecewise`, `not_even_literal_piecewise_THM1`: piecewise
  characterization and evenness check.
- `gun_murty_rath_dirichletType`, `gun_murty_rath_apply_zero_eq_zero`,
  `deriv_LFunction_zero_modOne`, `deriv_LFunction_zero_modTwo_even_indicator`, `baker_prop1`:
  Gun–Murty–Rath dichotomy, `q = 1, 2` evaluations, and Baker's theorem.
- `IsPrimitiveRootMod`, `IsSemiPrimitiveRootMod`, `PeiFengCondI`–`PeiFengCondV`,
  `SatisfiesPeiFengProp3`, `cyclotomicUnitRatio`, `Prop3CyclotomicUnitsIndependent`,
  `nonvacuity_even_dirichletType_algebraicValued`: Pei–Feng conditions and non-vacuity witness.

## Source correspondence

- `\eqref{8eq5}` (`main.tex:177-179`): `eq_8eq5_lSeries`, `eq_8eq5_hurwitz`.
- `\eqref{8eq6}` (`main.tex:216-217`): `eq_8eq6`.
- `\eqref{8eq7}` (`main.tex:220-222`): `eq_8eq7`.
- `\eqref{8eq8}` (`main.tex:224-227`): `eq_8eq8_q_ge_three`.
- `\eqref{8eq9}` (`main.tex:233-235`): `eq_8eq9_q_ge_three`, `counterexample_8eq9_mod_two`,
  `deriv_LFunction_zero_of_even_dirichletType_ge_two`.
- Gun–Murty–Rath Theorem 1.1 & note (`main.tex:241-244`): `gun_murty_rath_dirichletType`,
  `gun_murty_rath_apply_zero_eq_zero`, `deriv_LFunction_zero_modOne`,
  `deriv_LFunction_zero_modTwo_even_indicator`.
- Piecewise formula from Theorem 1.2 (`main.tex:249-254`):
  `isConstOnUnits_iff_algebraicValued_piecewise`, `not_even_literal_piecewise_THM1`.
- Proposition 2.1 `\label{prop1}` (`main.tex:362-365`): `baker_prop1`.
- Proposition 2.2 `\label{prop3}` (`main.tex:373-412`): `IsPrimitiveRootMod`,
  `IsSemiPrimitiveRootMod`, `PeiFengCondI`–`PeiFengCondV`, `SatisfiesPeiFengProp3`,
  `cyclotomicUnitRatio`, `Prop3CyclotomicUnitsIndependent`.

## Formalization Notes

- `\eqref{8eq8}` (`main.tex:226`) writes `\log(1 - a/q)` instead of `\log(\Gamma(1 - a/q))`, and
  `\eqref{8eq9}` (`main.tex:234`) omits the `1/2` midpoint factor when `q = 2` (refuted by
  `counterexample_8eq9_mod_two`, repaired in `deriv_LFunction_zero_of_even_dirichletType_ge_two`).
- Gun–Murty–Rath Theorem 1.1 & note (`main.tex:241-244`) omit the `q ≥ 2` / `f(0) = 0` caveats
  (explicit evaluations given in `deriv_LFunction_zero_modOne` and
  `deriv_LFunction_zero_modTwo_even_indicator`, repaired in `gun_murty_rath_dirichletType` and
  `gun_murty_rath_apply_zero_eq_zero`).
- Theorem 1.2 (`main.tex:249-254`) restricts `f(a) = c` to `1 ≤ a ≤ q/2`, violating evenness when
  `q ≥ 3` and `c ≠ 0` (`not_even_literal_piecewise_THM1`); extending to all `(a, q) = 1` matches
  `IsConstOnUnits` (`isConstOnUnits_iff_algebraicValued_piecewise`).

All declarations lie strictly inside `namespace Papers.arxiv_2408_13737` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2408_13737

open scoped Topology

/-! ### 1. Periodic Arithmetic Functions, Dirichlet-Type, and Hurwitz Zeta Representation -/

/-- A function `f : ℕ → ℂ` is periodic with period `q`. -/
def IsPeriodic (q : ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, f (n + q) = f n

/-- Definitional equality for `IsPeriodic`. -/
lemma isPeriodic_def (q : ℕ) (f : ℕ → ℂ) :
    IsPeriodic q f = ∀ n : ℕ, f (n + q) = f n := by
  rfl

/-- Characterization of `IsPeriodic`. -/
@[simp]
lemma isPeriodic_iff {q : ℕ} {f : ℕ → ℂ} :
    IsPeriodic q f ↔ ∀ n : ℕ, f (n + q) = f n :=
  Iff.rfl

/-- Lift a `q`-periodic arithmetic function `f : ℕ → ℂ` to `ZMod q → ℂ`. -/
def toZModFun (q : ℕ) (f : ℕ → ℂ) (x : ZMod q) : ℂ :=
  f x.val

/-- Application formula for `toZModFun`. -/
@[simp]
lemma toZModFun_apply (q : ℕ) (f : ℕ → ℂ) (x : ZMod q) :
    toZModFun q f x = f x.val := by
  rfl

private lemma isPeriodic_eq_mod {q : ℕ} {f : ℕ → ℂ} (hf : IsPeriodic q f) :
    ∀ n : ℕ, f n = f (n % q) := by
  intro n
  have hmul : ∀ k : ℕ, f (n % q + k * q) = f (n % q) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_one_mul, ← Nat.add_assoc]
      exact (hf (n % q + k * q)).trans ih
  have hdiv : n % q + (n / q) * q = n := by
    rw [Nat.mul_comm, Nat.mod_add_div]
  have heq := hmul (n / q)
  rwa [hdiv] at heq

/-- Dirichlet series identification for periodic arithmetic functions: for `1 < Re(s)` and a
`q`-periodic function `f : ℕ → ℂ` (`q ≥ 1`), `LSeries f s = ZMod.LFunction (toZModFun q f) s`. -/
theorem eq_8eq5_lSeries {q : ℕ} [NeZero q] {f : ℕ → ℂ} (hf : IsPeriodic q f) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries f s = ZMod.LFunction (toZModFun q f) s := by
  rw [ZMod.LFunction_eq_LSeries (toZModFun q f) hs]
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  rw [toZModFun_apply, ZMod.val_natCast]
  exact isPeriodic_eq_mod hf n

private lemma sum_zmod_eq_sum_Icc {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (g : ZMod q → M) :
    ∑ j : ZMod q, g j = ∑ a ∈ Finset.Icc 1 q, g (a : ZMod q) := by
  have hq : 0 < q := NeZero.pos q
  symm
  refine Finset.sum_bij (fun a _ ↦ (a : ZMod q)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb heq
    simp only [Finset.mem_Icc] at ha hb
    have hmod : a % q = b % q := by
      simpa [← ZMod.natCast_eq_natCast_iff'] using heq
    rcases eq_or_lt_of_le ha.2 with rfl | ha_lt <;>
      rcases eq_or_lt_of_le hb.2 with rfl | hb_lt
    · rfl
    · rw [Nat.mod_self, Nat.mod_eq_of_lt hb_lt] at hmod; omega
    · rw [Nat.mod_self, Nat.mod_eq_of_lt ha_lt] at hmod; omega
    · rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
  · intro j _
    by_cases hj : j = 0
    · exact ⟨q, Finset.mem_Icc.mpr ⟨hq, le_rfl⟩, by simp [hj]⟩
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦ hj <| by
        rw [← ZMod.natCast_zmod_val j, h0, Nat.cast_zero]
      exact ⟨j.val, Finset.mem_Icc.mpr ⟨hj_pos, (ZMod.val_lt j).le⟩, ZMod.natCast_zmod_val j⟩
  · intro _ _; rfl

/-- Hurwitz zeta representation:
`ZMod.LFunction Φ s = q ^ (-s) * ∑ a ∈ [1, q], Φ a * ζ(s, a / q)`. -/
theorem eq_8eq5_hurwitz {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ) (s : ℂ) :
    ZMod.LFunction Φ s =
      (q : ℂ) ^ (-s) *
        ∑ a ∈ Finset.Icc 1 q,
          Φ a * HurwitzZeta.hurwitzZeta (((a : ℝ) / q : ℝ) : UnitAddCircle) s := by
  rw [ZMod.LFunction, sum_zmod_eq_sum_Icc]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ZMod.toAddCircle_natCast]

/-- A function `Φ : ZMod q → ℂ` is Dirichlet-type if it vanishes on non-units modulo `q`. -/
def IsDirichletType {q : ℕ} (Φ : ZMod q → ℂ) : Prop :=
  ∀ x : ZMod q, ¬ IsUnit x → Φ x = 0

/-- Definitional equality for `IsDirichletType`. -/
lemma isDirichletType_def {q : ℕ} (Φ : ZMod q → ℂ) :
    IsDirichletType Φ = ∀ x : ZMod q, ¬ IsUnit x → Φ x = 0 := by
  rfl

/-- Characterization of `IsDirichletType`. -/
@[simp]
lemma isDirichletType_iff {q : ℕ} {Φ : ZMod q → ℂ} :
    IsDirichletType Φ ↔ ∀ x : ZMod q, ¬ IsUnit x → Φ x = 0 :=
  Iff.rfl

/-- Characterization of `IsDirichletType` via natural-number coprimality. -/
lemma isDirichletType_iff_nat {q : ℕ} [NeZero q] {Φ : ZMod q → ℂ} :
    IsDirichletType Φ ↔ ∀ a : ℕ, ¬ a.Coprime q → Φ a = 0 := by
  constructor
  · intro h a ha
    exact h a (mt (ZMod.isUnit_iff_coprime a q).mp ha)
  · intro h x hx
    rw [← ZMod.natCast_zmod_val x]
    refine h x.val fun hcop ↦ hx ?_
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.isUnit_iff_coprime x.val q).mpr hcop

/-- A Dirichlet-type function vanishes at `a` whenever `¬ a.Coprime q`. -/
lemma IsDirichletType.apply_eq_zero_of_not_coprime {q : ℕ} [NeZero q] {Φ : ZMod q → ℂ}
    (hΦ : IsDirichletType Φ) {a : ℕ} (ha : ¬ a.Coprime q) :
    Φ a = 0 :=
  (isDirichletType_iff_nat.mp hΦ) a ha

/-- A Dirichlet-type function of modulus `q ≠ 1` vanishes at `0`. -/
lemma IsDirichletType.apply_zero {q : ℕ} (hq : q ≠ 1) {Φ : ZMod q → ℂ}
    (hΦ : IsDirichletType Φ) :
    Φ 0 = 0 := by
  refine hΦ 0 fun hu ↦ ?_
  let _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq
  exact isUnit_zero_iff.mp hu |> zero_ne_one

/-- Every `DirichletCharacter ℂ q` is Dirichlet-type. -/
lemma IsDirichletType.of_dirichletCharacter {q : ℕ} (χ : DirichletCharacter ℂ q) :
    IsDirichletType (χ : ZMod q → ℂ) :=
  fun _ hx ↦ χ.map_nonunit hx

/-- The zero function is Dirichlet-type. -/
lemma IsDirichletType.zero (q : ℕ) : IsDirichletType (0 : ZMod q → ℂ) :=
  fun _ _ ↦ rfl

/-- Sum of Dirichlet-type functions is Dirichlet-type. -/
lemma IsDirichletType.add {q : ℕ} {Φ Ψ : ZMod q → ℂ}
    (hΦ : IsDirichletType Φ) (hΨ : IsDirichletType Ψ) :
    IsDirichletType (Φ + Ψ) :=
  fun x hx ↦ by simp [hΦ x hx, hΨ x hx]

/-- Scalar multiple of a Dirichlet-type function is Dirichlet-type. -/
lemma IsDirichletType.smul {q : ℕ} (c : ℂ) {Φ : ZMod q → ℂ} (hΦ : IsDirichletType Φ) :
    IsDirichletType (c • Φ) :=
  fun x hx ↦ by simp [hΦ x hx]

/-- A function `Φ : ZMod q → ℂ` is algebraic-valued if `Φ x` is algebraic over `ℚ` for all `x`. -/
def IsAlgebraicValued {q : ℕ} (Φ : ZMod q → ℂ) : Prop :=
  ∀ x : ZMod q, IsAlgebraic ℚ (Φ x)

/-- Definitional equality for `IsAlgebraicValued`. -/
lemma isAlgebraicValued_def {q : ℕ} (Φ : ZMod q → ℂ) :
    IsAlgebraicValued Φ = ∀ x : ZMod q, IsAlgebraic ℚ (Φ x) := by
  rfl

/-- Characterization of `IsAlgebraicValued`. -/
@[simp]
lemma isAlgebraicValued_iff {q : ℕ} {Φ : ZMod q → ℂ} :
    IsAlgebraicValued Φ ↔ ∀ x : ZMod q, IsAlgebraic ℚ (Φ x) :=
  Iff.rfl

/-- Membership in `integralClosure ℚ ℂ` for values of an algebraic-valued function. -/
lemma IsAlgebraicValued.apply_mem_integralClosure {q : ℕ} {Φ : ZMod q → ℂ}
    (hΦ : IsAlgebraicValued Φ) (x : ZMod q) :
    Φ x ∈ integralClosure ℚ ℂ :=
  (mem_integralClosure_iff ℚ ℂ).mpr (hΦ x).isIntegral

/-- Every `(integralClosure ℚ ℂ)`-valued function embeds into an algebraic-valued function. -/
lemma IsAlgebraicValued.of_integralClosure {q : ℕ} (g : ZMod q → integralClosure ℚ ℂ) :
    IsAlgebraicValued (fun x ↦ (g x : ℂ)) :=
  fun x ↦ ((g x).2.tower_top (R := ℚ)).isAlgebraic

/-- A function `Φ : ZMod q → ℂ` is constant on `(ZMod q)ˣ`. -/
def IsConstOnUnits {q : ℕ} (Φ : ZMod q → ℂ) : Prop :=
  ∃ c : ℂ, ∀ x : ZMod q, IsUnit x → Φ x = c

/-- Definitional equality for `IsConstOnUnits`. -/
lemma isConstOnUnits_def {q : ℕ} (Φ : ZMod q → ℂ) :
    IsConstOnUnits Φ = ∃ c : ℂ, ∀ x : ZMod q, IsUnit x → Φ x = c := by
  rfl

/-- Characterization of `IsConstOnUnits`. -/
@[simp]
lemma isConstOnUnits_iff {q : ℕ} {Φ : ZMod q → ℂ} :
    IsConstOnUnits Φ ↔ ∃ c : ℂ, ∀ x : ZMod q, IsUnit x → Φ x = c :=
  Iff.rfl

/-- Equivalence between `IsConstOnUnits` for a Dirichlet-type function and the piecewise
formula `Φ a = c` if `gcd(a, q) = 1` and `0` otherwise (`q ≥ 1`). -/
lemma isConstOnUnits_iff_dirichletType_piecewise {q : ℕ} [NeZero q] {Φ : ZMod q → ℂ}
    (hdir : IsDirichletType Φ) :
    IsConstOnUnits Φ ↔
      ∃ c : ℂ, ∀ a : ℕ, Φ a = if a.Coprime q then c else 0 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun a ↦ ?_⟩
    split_ifs with hcop
    · exact hc a ((ZMod.isUnit_iff_coprime a q).mpr hcop)
    · exact hdir.apply_eq_zero_of_not_coprime hcop
  · rintro ⟨c, hc⟩
    refine ⟨c, fun x hx ↦ ?_⟩
    rw [← ZMod.natCast_zmod_val x, hc x.val]
    have hcop : x.val.Coprime q :=
      (ZMod.isUnit_iff_coprime x.val q).mp ((ZMod.natCast_zmod_val x).symm ▸ hx)
    simp [hcop]

/-- Equivalence between `IsConstOnUnits` for an algebraic-valued Dirichlet-type function and the
piecewise algebraic-constant form setting `Φ a = c` whenever `gcd(a, q) = 1` and `0` otherwise. -/
lemma isConstOnUnits_iff_algebraicValued_piecewise {q : ℕ} [NeZero q] {Φ : ZMod q → ℂ}
    (hdir : IsDirichletType Φ) (halg : IsAlgebraicValued Φ) :
    IsConstOnUnits Φ ↔
      ∃ c : ℂ, IsAlgebraic ℚ c ∧ ∀ a : ℕ, Φ a = if a.Coprime q then c else 0 := by
  rw [isConstOnUnits_iff_dirichletType_piecewise hdir]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_, hc⟩
    have h1 := hc 1
    simp only [Nat.cast_one, Nat.coprime_one_left_eq_true, ↓reduceIte] at h1
    simpa [h1] using halg 1
  · rintro ⟨c, _, hc⟩
    exact ⟨c, hc⟩

/-- A piecewise formula setting `Φ a = c` on `1 ≤ a ≤ q / 2` with `gcd(a, q) = 1` and `0`
elsewhere violates evenness whenever `q ≥ 3` and `c ≠ 0`. -/
theorem not_even_literal_piecewise_THM1 {q : ℕ} (hq : 3 ≤ q) {c : ℂ} (hc : c ≠ 0) :
    let Φ : ZMod q → ℂ := fun x ↦
      if 1 ≤ x.val ∧ x.val ≤ q / 2 ∧ x.val.Coprime q then c else 0
    ¬ Φ.Even := by
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨by omega⟩
  intro Φ heven
  have h1 : Φ (1 : ZMod q) = c := by
    dsimp only [Φ]
    have hcond : 1 ≤ (1 : ZMod q).val ∧ (1 : ZMod q).val ≤ q / 2 ∧
        (1 : ZMod q).val.Coprime q := by
      rw [ZMod.val_one q]
      exact ⟨le_rfl, by omega, Nat.coprime_one_left q⟩
    exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h
  have hneg1 : Φ (-(1 : ZMod q)) = 0 := by
    dsimp only [Φ]
    have hval_neg : (-(1 : ZMod q)).val = q - 1 := by
      rw [ZMod.neg_val]
      have h10 : (1 : ZMod q) ≠ 0 := by
        intro h
        have hv := congr_arg ZMod.val h
        rw [ZMod.val_one q, ZMod.val_zero] at hv
        omega
      simp only [h10, ↓reduceIte, ZMod.val_one q]
    have hnot : ¬ (1 ≤ (-(1 : ZMod q)).val ∧ (-(1 : ZMod q)).val ≤ q / 2 ∧
        (-(1 : ZMod q)).val.Coprime q) := by
      rw [hval_neg]
      omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  have h0c := hneg1.symm.trans ((heven 1).trans h1)
  exact hc h0c.symm

/-- Half-interval coprime residue set `{a ∈ [1, q / 2] | gcd(a, q) = 1}`. -/
def halfCoprimeSet (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (q / 2)).filter (Nat.Coprime · q)

/-- Definitional equality for `halfCoprimeSet`. -/
lemma halfCoprimeSet_def (q : ℕ) :
    halfCoprimeSet q =
      (Finset.Icc 1 (q / 2)).filter (Nat.Coprime · q) := by
  rfl

/-- Membership characterization for `halfCoprimeSet`. -/
@[simp]
lemma mem_halfCoprimeSet {q a : ℕ} :
    a ∈ halfCoprimeSet q ↔ 1 ≤ a ∧ a ≤ q / 2 ∧ a.Coprime q := by
  simp only [halfCoprimeSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- For `q ≥ 3`, `halfCoprimeSet q` equals `(Finset.Ico 1 ((q + 1) / 2)).filter (·.Coprime q)`. -/
lemma halfCoprimeSet_eq_Ico {q : ℕ} (hq : 3 ≤ q) :
    halfCoprimeSet q =
      (Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q) := by
  ext a
  simp only [mem_halfCoprimeSet, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨ha1, ha2, hcop⟩
    refine ⟨⟨ha1, ?_⟩, hcop⟩
    by_contra hlt
    have ha_eq : a = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl ⟨2, by omega⟩
    omega
  · rintro ⟨⟨ha1, ha2⟩, hcop⟩
    exact ⟨ha1, by omega, hcop⟩

/-- Strict half-interval coprime residue set `{a ∈ (1, q / 2) | gcd(a, q) = 1}`. -/
def openHalfCoprimeSet (q : ℕ) : Finset ℕ :=
  (Finset.Ioo 1 ((q + 1) / 2)).filter (Nat.Coprime · q)

/-- Definitional equality for `openHalfCoprimeSet`. -/
lemma openHalfCoprimeSet_def (q : ℕ) :
    openHalfCoprimeSet q = (Finset.Ioo 1 ((q + 1) / 2)).filter (Nat.Coprime · q) := by
  rfl

/-- Real inequality `(a : ℝ) < (q : ℝ) / 2` characterizes `a < (q + 1) / 2` in `ℕ`. -/
lemma natCast_lt_half_iff {a q : ℕ} :
    (a : ℝ) < (q : ℝ) / 2 ↔ a < (q + 1) / 2 := by
  have h1 : (a : ℝ) < (q : ℝ) / 2 ↔ 2 * a < q := by
    rw [lt_div_iff₀ zero_lt_two]
    exact_mod_cast (show a * 2 < q ↔ 2 * a < q by rw [mul_comm])
  rw [h1]
  omega

/-- Membership characterization for `openHalfCoprimeSet`. -/
@[simp]
lemma mem_openHalfCoprimeSet {q a : ℕ} :
    a ∈ openHalfCoprimeSet q ↔ 1 < a ∧ (a : ℝ) < (q : ℝ) / 2 ∧ a.Coprime q := by
  simp only [openHalfCoprimeSet, Finset.mem_filter, Finset.mem_Ioo, natCast_lt_half_iff, and_assoc]

/-! ### 2. Derivative Identities at Zero and the `q = 2` Boundary Formula -/

/-- Differentiability and derivative formula for `ZMod.LFunction Φ` at any `s ≠ 1` (`q ≥ 1`) in
terms of Hurwitz zeta values and their derivatives. -/
theorem eq_8eq6 {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ) {s : ℂ} (hs : s ≠ 1) :
    HasDerivAt (ZMod.LFunction Φ)
      (-Real.log q * (q : ℂ) ^ (-s) *
          ∑ a ∈ Finset.Icc 1 q,
            Φ a * HurwitzZeta.hurwitzZeta
              (((a : ℝ) / q : ℝ) : UnitAddCircle) s +
        (q : ℂ) ^ (-s) *
          ∑ a ∈ Finset.Icc 1 q,
            Φ a * deriv (HurwitzZeta.hurwitzZeta
              (((a : ℝ) / q : ℝ) : UnitAddCircle)) s)
      s := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hfun : ZMod.LFunction Φ = fun z : ℂ ↦
      (q : ℂ) ^ (-z) *
        ∑ a ∈ Finset.Icc 1 q,
          Φ a * HurwitzZeta.hurwitzZeta
            (((a : ℝ) / q : ℝ) : UnitAddCircle) z := by
    ext z; exact eq_8eq5_hurwitz Φ z
  rw [hfun]
  have hpow : HasDerivAt (fun z : ℂ ↦ (q : ℂ) ^ (-z))
      (-(Real.log q : ℂ) * (q : ℂ) ^ (-s)) s := by
    have hd := (hasDerivAt_id s).neg.const_cpow (Or.inl hq_ne)
    refine hd.congr_deriv ?_
    have hlog : Complex.log (q : ℂ) = (Real.log q : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg q)]
    change (q : ℂ) ^ (-s) * Complex.log (q : ℂ) * (-1) =
      -(Real.log q : ℂ) * (q : ℂ) ^ (-s)
    rw [hlog]; ring
  have hsum : HasDerivAt
      (fun z : ℂ ↦
        ∑ a ∈ Finset.Icc 1 q,
          Φ a * HurwitzZeta.hurwitzZeta
            (((a : ℝ) / q : ℝ) : UnitAddCircle) z)
      (∑ a ∈ Finset.Icc 1 q,
        Φ a * deriv (HurwitzZeta.hurwitzZeta
          (((a : ℝ) / q : ℝ) : UnitAddCircle)) s) s := by
    refine HasDerivAt.fun_sum fun a _ ↦ ?_
    exact (HurwitzZeta.differentiableAt_hurwitzZeta _ hs).hasDerivAt.const_mul (Φ a)
  exact (hpow.mul hsum).congr_deriv (by ring)

/-- Evaluation of `L'(0, Φ)` via Lerch's formulas for Hurwitz zeta values and derivatives. -/
theorem eq_8eq7 {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ) :
    deriv (ZMod.LFunction Φ) 0 =
      -Real.log q * ∑ a ∈ Finset.Icc 1 q, Φ a * (1 / 2 - (a : ℂ) / q) +
        ∑ a ∈ Finset.Icc 1 q,
          Φ a *
            (((Real.log (Real.Gamma ((a : ℝ) / q)) -
              Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) :=
  ZMod.deriv_LFunction_zero Φ

/-- Gamma-reflection evaluation of `L'(0, Φ)` for `q ≥ 3` and even Dirichlet-type `Φ`, expressed
via `log(Γ(a / q)) + log(Γ(1 - a / q))` and `log(2π)`. -/
theorem eq_8eq8_q_ge_three {q : ℕ} [NeZero q] (hq : 3 ≤ q) {Φ : ZMod q → ℂ} (heven : Φ.Even)
    (hdir : IsDirichletType Φ) :
    deriv (ZMod.LFunction Φ) 0 =
      ∑ a ∈ halfCoprimeSet q,
          Φ a *
            (((Real.log (Real.Gamma ((a : ℝ) / q)) +
              Real.log (Real.Gamma (1 - (a : ℝ) / q)) : ℝ) : ℂ)) -
        Real.log (2 * Real.pi) * ∑ a ∈ halfCoprimeSet q, Φ a := by
  rw [ZMod.deriv_LFunction_zero_of_even_dirichletType hq heven
    (fun a ha ↦ hdir.apply_eq_zero_of_not_coprime ha)]
  rw [halfCoprimeSet_def, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at ha
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have ha_lt_q : a < q := by omega
  have hx_pos : 0 < (a : ℝ) / q := div_pos (by exact_mod_cast ha.1.1) hq_pos
  have hx_lt_one : (a : ℝ) / q < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast ha_lt_q)
  have hpi_x_pos : 0 < Real.pi * ((a : ℝ) / q) := mul_pos Real.pi_pos hx_pos
  have hpi_x_lt : Real.pi * ((a : ℝ) / q) < Real.pi := by nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * ((a : ℝ) / q)) :=
    Real.sin_pos_of_pos_of_lt_pi hpi_x_pos hpi_x_lt
  have hg1 : 0 < Real.Gamma ((a : ℝ) / q) := Real.Gamma_pos_of_pos hx_pos
  have hg2 : 0 < Real.Gamma (1 - (a : ℝ) / q) := Real.Gamma_pos_of_pos (sub_pos.mpr hx_lt_one)
  have hrefl := Real.Gamma_mul_Gamma_one_sub ((a : ℝ) / q)
  have hlog : Real.log (Real.Gamma ((a : ℝ) / q)) + Real.log (Real.Gamma (1 - (a : ℝ) / q)) -
      Real.log (2 * Real.pi) = -Real.log (2 * Real.sin ((a : ℝ) * Real.pi / q)) := by
    rw [← Real.log_mul hg1.ne' hg2.ne', hrefl,
      ← Real.log_div (div_pos Real.pi_pos hsin_pos).ne' (by positivity)]
    have hdiv : Real.pi / Real.sin (Real.pi * ((a : ℝ) / q)) / (2 * Real.pi) =
        (2 * Real.sin ((a : ℝ) * Real.pi / q))⁻¹ := by
      have harg : Real.pi * ((a : ℝ) / q) = (a : ℝ) * Real.pi / q := by ring
      rw [harg]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi_ne]
    rw [hdiv, Real.log_inv]
  have hC := congr_arg (Complex.ofReal : ℝ → ℂ) hlog
  push_cast at hC ⊢
  calc -(Φ a * (Real.log (2 * Real.sin ((a : ℝ) * Real.pi / q)) : ℂ))
    _ = Φ a * (-(Real.log (2 * Real.sin ((a : ℝ) * Real.pi / q)) : ℂ)) := by ring
    _ = Φ a *
          ((Real.log (Real.Gamma ((a : ℝ) / q)) : ℂ) +
            (Real.log (Real.Gamma (1 - (a : ℝ) / q)) : ℂ) -
            (Real.log (2 * Real.pi) : ℂ)) := by rw [← hC]
    _ = Φ a *
          ((Real.log (Real.Gamma ((a : ℝ) / q)) : ℂ) +
            (Real.log (Real.Gamma (1 - (a : ℝ) / q)) : ℂ)) -
          (Real.log (2 * Real.pi) : ℂ) * Φ a := by ring

/-- Half-interval log-sine formula for `L'(0, Φ)` when `q ≥ 3` and `Φ` is even and Dirichlet-type:
`L'(0, Φ) = -∑_{1 ≤ a ≤ q/2, gcd(a,q)=1} Φ(a) log(2 sin(π a / q))`. -/
theorem eq_8eq9_q_ge_three {q : ℕ} [NeZero q] (hq : 3 ≤ q) {Φ : ZMod q → ℂ} (heven : Φ.Even)
    (hdir : IsDirichletType Φ) :
    deriv (ZMod.LFunction Φ) 0 =
      -∑ a ∈ halfCoprimeSet q, Φ a * Real.log (2 * Real.sin (a * Real.pi / q)) :=
  ZMod.deriv_LFunction_zero_of_even_dirichletType hq heven
    fun _ ha ↦ hdir.apply_eq_zero_of_not_coprime ha

/-- Counterexample at `q = 2` showing that the unhalved half-interval log-sine formula fails for
the nontrivial even Dirichlet-type function modulo `2`: `L'(0, Φ) = -(log 2) / 2`, whereas the
unhalved midpoint term `a = 1` gives `-log 2`. -/
theorem counterexample_8eq9_mod_two :
    ∃ Φ : ZMod 2 → ℂ, Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧
      deriv (ZMod.LFunction Φ) 0 = -(Real.log 2 : ℂ) / 2 ∧
      deriv (ZMod.LFunction Φ) 0 ≠
        -∑ a ∈ halfCoprimeSet 2, Φ a * Real.log (2 * Real.sin (a * Real.pi / 2)) := by
  let Φ : ZMod 2 → ℂ := fun x ↦ if x = 1 then 1 else 0
  have hneg : ∀ x : ZMod 2, -x = x := fun x ↦ by fin_cases x <;> rfl
  have heven : Φ.Even := fun x ↦ by simp only [Φ, hneg x]
  have h0 : Φ 0 = 0 := by
    dsimp only [Φ]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  have h1 : Φ 1 = 1 := by
    dsimp only [Φ]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hEven2 : Even 2 := by decide
  refine ⟨Φ, heven, ?_, ?_, ?_, ?_⟩
  · intro x hx
    fin_cases x
    · exact h0
    · exact absurd isUnit_one hx
  · intro x
    dsimp only [Φ]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  · rw [ZMod.deriv_LFunction_zero_of_even_apply_zero_eq_zero (by omega) heven h0]
    simp [show (2 : ℕ) / 2 = 1 by decide, hEven2, h1, neg_div]
  · have hhalf : halfCoprimeSet 2 = {1} := by decide
    rw [ZMod.deriv_LFunction_zero_of_even_apply_zero_eq_zero (by omega) heven h0,
      hhalf, Finset.sum_singleton]
    simp only [show (2 : ℕ) / 2 = 1 by decide, Finset.Ico_self, Finset.sum_empty, neg_zero,
      zero_sub, hEven2, ↓reduceIte, Nat.cast_one, h1, one_mul, Real.sin_pi_div_two, mul_one]
    intro h
    have hre := congr_arg Complex.re h
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re] at hre
    linarith [Real.log_pos one_lt_two]

/-- Sharp half-interval log-sine formula for `L'(0, Φ)` valid for all `q ≥ 2` and every even
Dirichlet-type `Φ`, incorporating the `1/2` midpoint factor when `q = 2`. -/
theorem deriv_LFunction_zero_of_even_dirichletType_ge_two {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {Φ : ZMod q → ℂ} (heven : Φ.Even) (hdir : IsDirichletType Φ) :
    deriv (ZMod.LFunction Φ) 0 =
      if q = 2 then -(Φ 1 * Real.log 2) / 2
      else -∑ a ∈ halfCoprimeSet q, Φ a * Real.log (2 * Real.sin (a * Real.pi / q)) := by
  split_ifs with hq2
  · subst hq2
    rw [ZMod.deriv_LFunction_zero_of_even_apply_zero_eq_zero (by omega) heven
      (hdir.apply_zero (by decide))]
    simp [show (2 : ℕ) / 2 = 1 by decide, show Even 2 by decide, neg_div]
  · exact eq_8eq9_q_ge_three (by omega) heven hdir

/-! ### 3. Gun–Murty–Rath Dichotomy and Baker's Theorem -/

private lemma deriv_LFunction_zero_zero_or_transcendental_of_apply_zero_ge_two {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) {Φ : ZMod q → ℂ} (heven : Φ.Even) (hΦ0 : Φ 0 = 0)
    (halg : IsAlgebraicValued Φ) :
    deriv (ZMod.LFunction Φ) 0 = 0 ∨ Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) := by
  let S := Finset.Ico 1 ((q + 1) / 2)
  let ι := Option S
  let l : ι → ℂ := fun i ↦ Option.elim i (Real.log 2 : ℂ)
    fun a : S ↦ (Real.log (2 * Real.sin (a.1 * Real.pi / q)) : ℂ)
  let β : ι → ℂ := fun i ↦
    Option.elim i (if Even q then -Φ (q / 2 : ℕ) / 2 else 0) fun a : S ↦ -Φ a.1
  have hl_mem : ∀ i : ι, l i ∈ TauCeti.algebraicLogs := fun i ↦ by
    cases i with
    | none =>
      exact TauCeti.ofReal_log_mem_algebraicLogs (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
    | some a =>
      have hrat : (2 * Real.sin (a.1 * Real.pi / q) : ℝ) =
          2 * Real.sin ((((a.1 : ℚ) / (q : ℚ) : ℚ) : ℝ) * Real.pi) := by
        push_cast; ring_nf
      have hint : IsIntegral ℤ (2 * Real.sin (a.1 * Real.pi / q)) := by
        rw [hrat]
        exact Real.isIntegral_two_mul_sin_rat_mul_pi ((a.1 : ℚ) / (q : ℚ))
      exact TauCeti.ofReal_log_mem_algebraicLogs
        ((IsIntegral.tower_top (R := ℤ) (A := ℚ) (B := ℝ) hint).isAlgebraic)
  have hβ_alg : ∀ i : ι, IsAlgebraic ℚ (β i) := fun i ↦ by
    cases i with
    | none =>
      dsimp only [β]
      split_ifs
      · exact ((halg (q / 2 : ℕ)).neg).mul ((isAlgebraic_natCast (R := ℚ) (A := ℂ) 2).inv)
      · exact isAlgebraic_zero
    | some a =>
      exact (halg a.1).neg
  have hval : deriv (ZMod.LFunction Φ) 0 = ∑ i : ι, β i * l i := by
    rw [ZMod.deriv_LFunction_zero_of_even_apply_zero_eq_zero hq heven hΦ0, Fintype.sum_option]
    rw [← Finset.sum_coe_sort S fun a ↦ Φ a * (Real.log (2 * Real.sin (a * Real.pi / q)) : ℂ)]
    dsimp only [β, l]
    simp only [Option.elim_none, Option.elim_some, neg_mul, Finset.sum_neg_distrib]
    split_ifs <;> ring
  rw [hval]
  exact TauCeti.eq_zero_or_transcendental_sum_mul_algebraicLogs hl_mem hβ_alg

/-- Gun–Murty–Rath dichotomy (2011): if `Φ : ZMod q → ℂ` is an even Dirichlet-type
algebraic-valued function with `q ≥ 2` (so `Φ 0 = 0`), then `L'(0, Φ)` is either `0` or
transcendental over `ℚ`. -/
theorem gun_murty_rath_dirichletType {q : ℕ} [NeZero q] (hq : 2 ≤ q) {Φ : ZMod q → ℂ}
    (heven : Φ.Even) (hdir : IsDirichletType Φ) (halg : IsAlgebraicValued Φ) :
    deriv (ZMod.LFunction Φ) 0 = 0 ∨ Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) :=
  deriv_LFunction_zero_zero_or_transcendental_of_apply_zero_ge_two hq heven
    (hdir.apply_zero (by omega)) halg

/-- Gun–Murty–Rath dichotomy for periodic even algebraic-valued functions with `Φ 0 = 0`: for any
`q ≥ 1`, `L'(0, Φ)` is either `0` or transcendental over `ℚ`. -/
theorem gun_murty_rath_apply_zero_eq_zero {q : ℕ} [NeZero q] {Φ : ZMod q → ℂ} (heven : Φ.Even)
    (hΦ0 : Φ 0 = 0) (halg : IsAlgebraicValued Φ) :
    deriv (ZMod.LFunction Φ) 0 = 0 ∨ Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) := by
  by_cases hq1 : q = 1
  · subst hq1
    left
    have hfun : ZMod.LFunction Φ = 0 := by
      ext s
      rw [ZMod.LFunction_modOne_eq, hΦ0, zero_mul, Pi.zero_apply]
    simp [hfun]
  · exact deriv_LFunction_zero_zero_or_transcendental_of_apply_zero_ge_two
      (by have := NeZero.pos q; omega) heven hΦ0 halg

/-- Evaluation at `q = 1`, explaining why the Gun–Murty–Rath dichotomy requires `q ≥ 2` or
`Φ 0 = 0`: for `Φ : ZMod 1 → ℂ`, `L'(0, Φ) = -Φ 0 * log(2π) / 2`. -/
theorem deriv_LFunction_zero_modOne (Φ : ZMod 1 → ℂ) :
    deriv (ZMod.LFunction Φ) 0 = -Φ 0 * Complex.log (2 * Real.pi) / 2 := by
  have hfun : ZMod.LFunction Φ = fun s ↦ Φ 0 * riemannZeta s :=
    funext fun s ↦ ZMod.LFunction_modOne_eq Φ s
  rw [hfun]
  have h1 : (1 : DirichletCharacter ℂ 1).LFunction = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  have hd : HasDerivAt (fun s ↦ Φ 0 * riemannZeta s) (Φ 0 * deriv riemannZeta 0) 0 :=
    (differentiableAt_riemannZeta zero_ne_one).hasDerivAt.const_mul (Φ 0)
  have hdz : deriv riemannZeta 0 = -Complex.log (2 * Real.pi) / 2 := by
    rw [← h1]
    simpa using (DirichletCharacter.deriv_LFunction_zero_trivChar (N := 1))
  rw [hd.deriv, hdz]
  ring

/-- Evaluation at `q = 2` for the even indicator `Φ 0 = 1`, `Φ 1 = 0`, explaining why `Φ 0 = 0`
is required in the Gun–Murty–Rath dichotomy: `L'(0, Φ) = -log(π) / 2`. -/
theorem deriv_LFunction_zero_modTwo_even_indicator :
    let Φ : ZMod 2 → ℂ := fun x ↦ if x = 0 then 1 else 0
    Φ.Even ∧ IsAlgebraicValued Φ ∧ deriv (ZMod.LFunction Φ) 0 = -(Real.log Real.pi : ℂ) / 2 := by
  let Φ : ZMod 2 → ℂ := fun x ↦ if x = 0 then 1 else 0
  have heven : Φ.Even := fun x ↦ by simp only [Φ, neg_eq_zero]
  refine ⟨heven, ?_, ?_⟩
  · intro x
    dsimp only [Φ]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  · rw [ZMod.deriv_LFunction_zero_of_even (by omega) heven]
    simp only [Φ, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte,
      show (2 : ℕ) / 2 = 1 by decide, Nat.cast_one, show Even 2 by decide, Finset.Ico_self,
      Finset.sum_empty, sub_zero, zero_mul, zero_div]
    have hlog : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
      Real.log_mul two_ne_zero Real.pi_ne_zero
    rw [hlog]
    push_cast
    ring

/-- Baker's theorem on linear forms in logarithms: if `α₁, ..., αₙ` are algebraic numbers whose
principal logarithms `Complex.log (α i)` are linearly independent over `ℚ` (which implicitly forces
each `α i ≠ 0`), then `1, log α₁, ..., log αₙ` are linearly independent over
`ℚ̄ = integralClosure ℚ ℂ`. -/
theorem baker_prop1 {n : ℕ} {α : Fin n → ℂ} (hα : ∀ i, IsAlgebraic ℚ (α i))
    (hli : LinearIndependent ℚ (fun i ↦ Complex.log (α i))) :
    LinearIndependent (integralClosure ℚ ℂ)
      (fun i ↦ Option.elim i (1 : ℂ) (fun j ↦ Complex.log (α j))) := by
  have hl_mem : ∀ i : Fin n, Complex.log (α i) ∈ TauCeti.algebraicLogs := fun i ↦
    TauCeti.log_mem_algebraicLogs (hα i)
  have hcons := TauCeti.linearIndependent_algebraic_cons_one_of_algebraicLogs hl_mem hli
  let e : Option (Fin n) ≃ Fin (n + 1) :=
    { toFun := fun o ↦ Option.elim o 0 Fin.succ
      invFun := Fin.cases none some
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun i ↦ by
        refine Fin.cases rfl (fun _ ↦ rfl) i }
  have hcomp : Fin.cons (1 : ℂ) (fun i ↦ Complex.log (α i)) ∘ e =
      fun o ↦ Option.elim o (1 : ℂ) (fun i ↦ Complex.log (α i)) := by
    ext o
    cases o <;> rfl
  rw [← hcomp]
  exact hcons.comp e e.injective

/-! ### 4. Pei–Feng Conditions and Cyclotomic Unit Independence -/

/-- `n` is a primitive root modulo `q` if `gcd(n, q) = 1` and its order in `(ZMod q)ˣ` is `φ(q)`. -/
def IsPrimitiveRootMod (n q : ℕ) : Prop :=
  ∃ h : n.Coprime q, orderOf (ZMod.unitOfCoprime n h) = q.totient

/-- Definitional equality for `IsPrimitiveRootMod`. -/
lemma isPrimitiveRootMod_def (n q : ℕ) :
    IsPrimitiveRootMod n q =
      (∃ h : n.Coprime q, orderOf (ZMod.unitOfCoprime n h) = q.totient) := by
  rfl

/-- Characterization of `IsPrimitiveRootMod`. -/
@[simp]
lemma isPrimitiveRootMod_iff {n q : ℕ} :
    IsPrimitiveRootMod n q ↔ ∃ h : n.Coprime q, orderOf (ZMod.unitOfCoprime n h) = q.totient :=
  Iff.rfl

/-- `n` is a semi-primitive root modulo `q` if `gcd(n, q) = 1` and its order in `(ZMod q)ˣ`
satisfies `2 * orderOf (ZMod.unitOfCoprime n h) = q.totient` (half of `φ(q)`). -/
def IsSemiPrimitiveRootMod (n q : ℕ) : Prop :=
  ∃ h : n.Coprime q, 2 * orderOf (ZMod.unitOfCoprime n h) = q.totient

/-- Definitional equality for `IsSemiPrimitiveRootMod`. -/
lemma isSemiPrimitiveRootMod_def (n q : ℕ) :
    IsSemiPrimitiveRootMod n q =
      (∃ h : n.Coprime q, 2 * orderOf (ZMod.unitOfCoprime n h) = q.totient) := by
  rfl

/-- Characterization of `IsSemiPrimitiveRootMod` matching `order = φ(q) / 2` when `2 ∣ φ(q)`. -/
lemma isSemiPrimitiveRootMod_iff_div_two {n q : ℕ} (heven : 2 ∣ q.totient) :
    IsSemiPrimitiveRootMod n q ↔
      ∃ h : n.Coprime q, orderOf (ZMod.unitOfCoprime n h) = q.totient / 2 := by
  rcases heven with ⟨k, hk⟩
  constructor <;> rintro ⟨h, ho⟩ <;> exact ⟨h, by omega⟩

/-- First Pei–Feng condition (`m = 4 * p₁ ^ α₁` with `p₁` odd prime and `α₁ ≥ 1`). -/
def PeiFengCondI (m : ℕ) : Prop :=
  ∃ (p₁ α₁ : ℕ), p₁.Prime ∧ p₁ ≠ 2 ∧ 1 ≤ α₁ ∧ m = 4 * p₁ ^ α₁ ∧
    (IsPrimitiveRootMod 2 (p₁ ^ α₁) ∨ (IsSemiPrimitiveRootMod 2 (p₁ ^ α₁) ∧ p₁ % 4 = 3))

/-- Unfolding equivalence for `PeiFengCondI`. -/
lemma peiFengCondI_iff {m : ℕ} :
    PeiFengCondI m ↔
      ∃ (p₁ α₁ : ℕ), p₁.Prime ∧ p₁ ≠ 2 ∧ 1 ≤ α₁ ∧ m = 4 * p₁ ^ α₁ ∧
        (IsPrimitiveRootMod 2 (p₁ ^ α₁) ∨ (IsSemiPrimitiveRootMod 2 (p₁ ^ α₁) ∧ p₁ % 4 = 3)) :=
  Iff.rfl

/-- Second Pei–Feng condition (`m = 2 ^ α₀ * p₁ ^ α₁` with `α₀ ≥ 3`, `p₁` odd prime, `α₁ ≥ 1`). -/
def PeiFengCondII (m : ℕ) : Prop :=
  ∃ (α₀ p₁ α₁ : ℕ), 3 ≤ α₀ ∧ p₁.Prime ∧ p₁ ≠ 2 ∧ 1 ≤ α₁ ∧ m = 2 ^ α₀ * p₁ ^ α₁ ∧
    (∃ h : p₁.Coprime (2 ^ α₀), orderOf (ZMod.unitOfCoprime p₁ h) = 2 ^ (α₀ - 2)) ∧
    ((2 ^ (α₀ - 3) * p₁ : ℕ) : ZMod (2 ^ α₀)) ≠ -1 ∧
    (IsPrimitiveRootMod 2 (p₁ ^ α₁) ∨ (IsSemiPrimitiveRootMod 2 (p₁ ^ α₁) ∧ p₁ % 4 = 3))

/-- Unfolding equivalence for `PeiFengCondII`. -/
lemma peiFengCondII_iff {m : ℕ} :
    PeiFengCondII m ↔
      ∃ (α₀ p₁ α₁ : ℕ), 3 ≤ α₀ ∧ p₁.Prime ∧ p₁ ≠ 2 ∧ 1 ≤ α₁ ∧ m = 2 ^ α₀ * p₁ ^ α₁ ∧
        (∃ h : p₁.Coprime (2 ^ α₀), orderOf (ZMod.unitOfCoprime p₁ h) = 2 ^ (α₀ - 2)) ∧
        ((2 ^ (α₀ - 3) * p₁ : ℕ) : ZMod (2 ^ α₀)) ≠ -1 ∧
        (IsPrimitiveRootMod 2 (p₁ ^ α₁) ∨ (IsSemiPrimitiveRootMod 2 (p₁ ^ α₁) ∧ p₁ % 4 = 3)) :=
  Iff.rfl

/-- Third Pei–Feng condition (`m = p₁ ^ α₁ * p₂ ^ α₂` with `p₁, p₂` distinct odd primes and
`α₁, α₂ ≥ 1`) in the semi-primitive/primitive mutual-order formulation. -/
def PeiFengCondIII (m : ℕ) : Prop :=
  ∃ (p₁ p₂ α₁ α₂ : ℕ), p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧
    1 ≤ α₁ ∧ 1 ≤ α₂ ∧ m = p₁ ^ α₁ * p₂ ^ α₂ ∧
    ((p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧
        IsSemiPrimitiveRootMod p₁ (p₂ ^ α₂) ∧ IsSemiPrimitiveRootMod p₂ (p₁ ^ α₁)) ∨
      (¬ (p₁ % 4 = 3 ∧ p₂ % 4 = 3) ∧
        IsPrimitiveRootMod p₁ (p₂ ^ α₂) ∧ IsPrimitiveRootMod p₂ (p₁ ^ α₁)))

/-- Unfolding equivalence for `PeiFengCondIII`. -/
lemma peiFengCondIII_iff {m : ℕ} :
    PeiFengCondIII m ↔
      ∃ (p₁ p₂ α₁ α₂ : ℕ), p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧
        1 ≤ α₁ ∧ 1 ≤ α₂ ∧ m = p₁ ^ α₁ * p₂ ^ α₂ ∧
        ((p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧
            IsSemiPrimitiveRootMod p₁ (p₂ ^ α₂) ∧ IsSemiPrimitiveRootMod p₂ (p₁ ^ α₁)) ∨
          (¬ (p₁ % 4 = 3 ∧ p₂ % 4 = 3) ∧
            IsPrimitiveRootMod p₁ (p₂ ^ α₂) ∧ IsPrimitiveRootMod p₂ (p₁ ^ α₁))) :=
  Iff.rfl

/-- Fourth Pei–Feng condition (`m = 4 * p₁ ^ α₁ * p₂ ^ α₂`, `gcd(p₁ - 1, p₂ - 1) = 2`). -/
def PeiFengCondIV (m : ℕ) : Prop :=
  ∃ (p₁ p₂ α₁ α₂ : ℕ), p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧
    1 ≤ α₁ ∧ 1 ≤ α₂ ∧ m = 4 * p₁ ^ α₁ * p₂ ^ α₂ ∧ Nat.gcd (p₁ - 1) (p₂ - 1) = 2 ∧
    ((p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧
        ((IsPrimitiveRootMod 2 (p₁ ^ α₁) ∧ IsSemiPrimitiveRootMod 2 (p₂ ^ α₂)) ∨
         (IsPrimitiveRootMod 2 (p₂ ^ α₂) ∧ IsSemiPrimitiveRootMod 2 (p₁ ^ α₁))) ∧
        ((IsPrimitiveRootMod p₁ (2 * p₂ ^ α₂) ∧
            IsSemiPrimitiveRootMod p₂ (2 * p₁ ^ α₁)) ∨
         (IsPrimitiveRootMod p₂ (2 * p₁ ^ α₁) ∧
            IsSemiPrimitiveRootMod p₁ (2 * p₂ ^ α₂)))) ∨
      (p₁ % 4 = 1 ∧ p₂ % 4 = 3 ∧
        IsPrimitiveRootMod 2 (p₂ ^ α₂) ∧
        IsPrimitiveRootMod p₁ (p₂ ^ α₂) ∧ IsPrimitiveRootMod p₂ (p₁ ^ α₁)))

/-- Unfolding equivalence for `PeiFengCondIV`. -/
lemma peiFengCondIV_iff {m : ℕ} :
    PeiFengCondIV m ↔
      ∃ (p₁ p₂ α₁ α₂ : ℕ), p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧
        1 ≤ α₁ ∧ 1 ≤ α₂ ∧ m = 4 * p₁ ^ α₁ * p₂ ^ α₂ ∧ Nat.gcd (p₁ - 1) (p₂ - 1) = 2 ∧
        ((p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧
            ((IsPrimitiveRootMod 2 (p₁ ^ α₁) ∧ IsSemiPrimitiveRootMod 2 (p₂ ^ α₂)) ∨
             (IsPrimitiveRootMod 2 (p₂ ^ α₂) ∧ IsSemiPrimitiveRootMod 2 (p₁ ^ α₁))) ∧
            ((IsPrimitiveRootMod p₁ (2 * p₂ ^ α₂) ∧
                IsSemiPrimitiveRootMod p₂ (2 * p₁ ^ α₁)) ∨
             (IsPrimitiveRootMod p₂ (2 * p₁ ^ α₁) ∧
                IsSemiPrimitiveRootMod p₁ (2 * p₂ ^ α₂)))) ∨
          (p₁ % 4 = 1 ∧ p₂ % 4 = 3 ∧
            IsPrimitiveRootMod 2 (p₂ ^ α₂) ∧
            IsPrimitiveRootMod p₁ (p₂ ^ α₂) ∧ IsPrimitiveRootMod p₂ (p₁ ^ α₁))) :=
  Iff.rfl

/-- Fifth Pei–Feng condition (`m = p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃`, three primes `≡ 3 (mod 4)`). -/
def PeiFengCondV (m : ℕ) : Prop :=
  ∃ (p₁ p₂ p₃ α₁ α₂ α₃ : ℕ),
    p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ p₃.Prime ∧ p₃ ≠ 2 ∧
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
    1 ≤ α₁ ∧ 1 ≤ α₂ ∧ 1 ≤ α₃ ∧ m = p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃ ∧
    p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧ p₃ % 4 = 3 ∧
    Nat.Coprime ((p₁ - 1) / 2) ((p₂ - 1) / 2) ∧
    Nat.Coprime ((p₁ - 1) / 2) ((p₃ - 1) / 2) ∧
    Nat.Coprime ((p₂ - 1) / 2) ((p₃ - 1) / 2) ∧
    IsPrimitiveRootMod p₁ (p₂ ^ α₂) ∧ IsPrimitiveRootMod p₂ (p₃ ^ α₃) ∧
    IsPrimitiveRootMod p₃ (p₁ ^ α₁) ∧ IsSemiPrimitiveRootMod p₁ (p₃ ^ α₃) ∧
    IsSemiPrimitiveRootMod p₂ (p₁ ^ α₁) ∧ IsSemiPrimitiveRootMod p₃ (p₂ ^ α₂)

/-- Unfolding equivalence for `PeiFengCondV`. -/
lemma peiFengCondV_iff {m : ℕ} :
    PeiFengCondV m ↔
      ∃ (p₁ p₂ p₃ α₁ α₂ α₃ : ℕ),
        p₁.Prime ∧ p₁ ≠ 2 ∧ p₂.Prime ∧ p₂ ≠ 2 ∧ p₃.Prime ∧ p₃ ≠ 2 ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
        1 ≤ α₁ ∧ 1 ≤ α₂ ∧ 1 ≤ α₃ ∧ m = p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃ ∧
        p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧ p₃ % 4 = 3 ∧
        Nat.Coprime ((p₁ - 1) / 2) ((p₂ - 1) / 2) ∧
        Nat.Coprime ((p₁ - 1) / 2) ((p₃ - 1) / 2) ∧
        Nat.Coprime ((p₂ - 1) / 2) ((p₃ - 1) / 2) ∧
        IsPrimitiveRootMod p₁ (p₂ ^ α₂) ∧ IsPrimitiveRootMod p₂ (p₃ ^ α₃) ∧
        IsPrimitiveRootMod p₃ (p₁ ^ α₁) ∧ IsSemiPrimitiveRootMod p₁ (p₃ ^ α₃) ∧
        IsSemiPrimitiveRootMod p₂ (p₁ ^ α₁) ∧ IsSemiPrimitiveRootMod p₃ (p₂ ^ α₂) :=
  Iff.rfl

/-- Disjunction of the five Pei–Feng arithmetic conditions for cyclotomic unit independence. -/
def SatisfiesPeiFengProp3 (m : ℕ) : Prop :=
  PeiFengCondI m ∨ PeiFengCondII m ∨ PeiFengCondIII m ∨ PeiFengCondIV m ∨ PeiFengCondV m

/-- Definitional equality for the five-condition Pei–Feng disjunction. -/
lemma satisfiesPeiFengProp3_def (m : ℕ) :
    SatisfiesPeiFengProp3 m =
      (PeiFengCondI m ∨ PeiFengCondII m ∨ PeiFengCondIII m ∨ PeiFengCondIV m ∨ PeiFengCondV m) := by
  rfl

/-- Unfolding equivalence for the five-condition Pei–Feng disjunction. -/
@[simp]
lemma satisfiesPeiFengProp3_iff {m : ℕ} :
    SatisfiesPeiFengProp3 m ↔
      PeiFengCondI m ∨ PeiFengCondII m ∨ PeiFengCondIII m ∨ PeiFengCondIV m ∨ PeiFengCondV m :=
  Iff.rfl

/-- The cyclotomic unit `(1 - ζ_m ^ h) / (1 - ζ_m)` in `ℂ`, where `ζ_m = exp(2πi / m)`. -/
noncomputable def cyclotomicUnitRatio (m h : ℕ) : ℂ :=
  (1 - Complex.exp (2 * Real.pi * Complex.I / m) ^ h) /
    (1 - Complex.exp (2 * Real.pi * Complex.I / m))

/-- Definitional equality for `cyclotomicUnitRatio`. -/
lemma cyclotomicUnitRatio_def (m h : ℕ) :
    cyclotomicUnitRatio m h =
      (1 - Complex.exp (2 * Real.pi * Complex.I / m) ^ h) /
        (1 - Complex.exp (2 * Real.pi * Complex.I / m)) := by
  rfl

/-- Multiplicative independence of the cyclotomic units `{(1 - ζ_m^h)/(1 - ζ_m) | (h,m)=1,
1 < h < m/2}` over `ℤ`. -/
def Prop3CyclotomicUnitsIndependent (m : ℕ) : Prop :=
  ∀ e : openHalfCoprimeSet m → ℤ,
    (∏ h : openHalfCoprimeSet m, cyclotomicUnitRatio m h.1 ^ e h = 1) → ∀ h, e h = 0

/-- Definitional equality for multiplicative independence of the cyclotomic unit ratios. -/
lemma prop3CyclotomicUnitsIndependent_def (m : ℕ) :
    Prop3CyclotomicUnitsIndependent m =
      (∀ e : openHalfCoprimeSet m → ℤ,
        (∏ h : openHalfCoprimeSet m, cyclotomicUnitRatio m h.1 ^ e h = 1) → ∀ h, e h = 0) := by
  rfl

/-- Unfolding equivalence for multiplicative independence of the cyclotomic unit ratios. -/
@[simp]
lemma prop3CyclotomicUnitsIndependent_iff {m : ℕ} :
    Prop3CyclotomicUnitsIndependent m ↔
      ∀ e : openHalfCoprimeSet m → ℤ,
        (∏ h : openHalfCoprimeSet m, cyclotomicUnitRatio m h.1 ^ e h = 1) → ∀ h, e h = 0 :=
  Iff.rfl

/-- Standing-hypothesis non-vacuity witness: the trivial character modulo `5` is a nonzero even
Dirichlet-type algebraic-valued function (`q = 5`), and non-constant examples also exist. -/
theorem nonvacuity_even_dirichletType_algebraicValued :
    ∃ (Φ₁ Φ₂ : ZMod 5 → ℂ),
      Φ₁.Even ∧ IsDirichletType Φ₁ ∧ IsAlgebraicValued Φ₁ ∧ Φ₁ 1 ≠ 0 ∧
      Φ₂.Even ∧ IsDirichletType Φ₂ ∧ IsAlgebraicValued Φ₂ ∧ ¬ IsConstOnUnits Φ₂ := by
  let Φ₁ : ZMod 5 → ℂ := fun x ↦ if x = 0 then 0 else 1
  let Φ₂ : ZMod 5 → ℂ := fun x ↦ if x = 1 ∨ x = -1 then 1 else 0
  have hΦ₁0 : Φ₁ 0 = 0 := by
    dsimp only [Φ₁]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hΦ₂0 : Φ₂ 0 = 0 := by
    dsimp only [Φ₂]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  refine ⟨Φ₁, Φ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp only [Φ₁, neg_eq_zero]
  · intro x hx
    fin_cases x
    · exact hΦ₁0
    · exact absurd (by decide : IsUnit (1 : ZMod 5)) hx
    · exact absurd (by decide : IsUnit (2 : ZMod 5)) hx
    · exact absurd (by decide : IsUnit (3 : ZMod 5)) hx
    · exact absurd (by decide : IsUnit (4 : ZMod 5)) hx
  · intro x; dsimp only [Φ₁]; split_ifs
    · exact isAlgebraic_zero
    · exact isAlgebraic_one
  · dsimp only [Φ₁]
    rw [ite_eq_right_iff.mpr (by decide)]
    exact one_ne_zero
  · intro x
    have hev : (-x = 1 ∨ -x = -1) ↔ (x = 1 ∨ x = -1) := by
      rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]
    simp only [Φ₂, hev]
  · intro x hx
    fin_cases x
    · exact hΦ₂0
    · exact absurd (by decide : IsUnit (1 : ZMod 5)) hx
    · exact absurd (by decide : IsUnit (2 : ZMod 5)) hx
    · exact absurd (by decide : IsUnit (3 : ZMod 5)) hx
    · exact absurd (by decide : IsUnit (4 : ZMod 5)) hx
  · intro x; dsimp only [Φ₂]; split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  · rintro ⟨c, hc⟩
    have h1 := hc 1 (by decide)
    have h2 := hc 2 (by decide)
    have h1' : (1 : ℂ) = c := by
      have hv1 : Φ₂ 1 = 1 := by
        dsimp only [Φ₂]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
      exact hv1.symm.trans h1
    have h2' : (0 : ℂ) = c := by
      have hv2 : Φ₂ 2 = 0 := by
        dsimp only [Φ₂]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      exact hv2.symm.trans h2
    exact one_ne_zero (h1'.trans h2'.symm)

end Papers.arxiv_2408_13737
