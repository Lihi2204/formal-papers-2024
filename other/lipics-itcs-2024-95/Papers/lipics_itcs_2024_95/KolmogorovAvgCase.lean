/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iddo Tzameret, Lu-Ming Zhang, "Stretching
   Demi-Bits and Nondeterministic-Secure Pseudorandomness", lipics-itcs-2024-95, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2024.95. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2024_95.Defs
public import Papers.lipics_itcs_2024_95.NPPolyBridge
public import CslibFrontier.Computability.Kolmogorov.AverageCase
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Kolmogorov.Incompressibility
import CslibFrontier.Computability.Kolmogorov.TimeBounded.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Bounded Kolmogorov Complexity Average-Case Hardness (Section 2.1.2, Section 4.1)

This module formalizes Definitions 6 and 27, counterexamples against literal
Definition 27(vi) and literal Theorem 28, and the sharp repair of Theorem 28 (via `No`-side
zero-error average-case hardness against `NP/poly`) from Sections 2.1.2 and 4.1 of Iddo Tzameret
and Lu-Ming Zhang, *"Stretching Demi-Bits and Nondeterministic-Secure Pseudorandomness"* (LIPIcs
ITCS 2024, Article 95, `doi:10.4230/LIPIcs.ITCS.2024.95`).

Under `IsZeroErrorNoSideEasy` (an `NP/poly` machine answering `No` on at least `2^n / (n + 1)^c`
inputs of `{0,1}^n` for all sufficiently large `n`), `IsZeroErrorNoSideHard` corresponds to
infinitely-often uniform polynomial-time demi-bits / HSGs against `NP/poly` (`IsIOSuperPolyDemiBit`
and `IsIOHSGAgainstNPPoly`).

## Main definitions

* `KTimeLang`, `KPolyLang`: time-bounded Kolmogorov complexity languages `K^t[s]` and
  `K^{poly}[s]` (Definition 6).
* `ZeroErrorNPPolyMachine`, `IsZeroErrorEasyLiteral`, `IsZeroErrorEasyOnAll`,
  `IsZeroErrorNoSideEasy`, `IsZeroErrorNoSideHard`: zero-error `NP/poly` average-case easiness and
  hardness (Definition 27).
* `IsIOHSGAgainstNPPoly`, `IsIOSuperPolyDemiBit`: infinitely-often hitting set generators and
  super-polynomial demi-bits against `NP/poly`.
* `utmGen`, `stretchedGen`: uniform polynomial-time UTM generator and every-output-length
  stretched generator.

## Main results

* `isZeroErrorNoSideEasy_iff_exists_NPPoly`: equivalence between `No`-side zero-error easiness of
  `L` and a dense `NP/poly` subset of `Lᶜ`.
* `counterexample_literal_def27_sparse`, `counterexample_kpoly_const_easy_literal`,
  `counterexample_kpoly_const_easy_onAll`, `refutation_literal_theorem28`: counterexamples
  showing literal Definition 27(vi) makes `K^{poly}[n - c]` easy for every constant `c` and
  `K^{poly}[n - √n]` hard.
* `theorem28_sharp_repair`, `theorem28_sharp_repair_iff_ioDemiBit`,
  `theorem28_sharp_repair_forall_const`: sharp repair of Theorem 28 for `IsZeroErrorNoSideHard`,
  its equivalence with uniform polytime i.o. super-polynomial demi-bits, and its universal-constant
  and `K^{poly}`-RHS consequences.
-/

public section

namespace Papers.lipics_itcs_2024_95

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Kolmogorov Filter
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.Kolmogorov.DescriptionMethod

/-! ### Definition 6: `K^t[s]` and `K^{poly}[s]` -/

/-- Time-bounded Kolmogorov complexity language `K^t[s]` (Definition 6). -/
@[expose] def KTimeLang (t s : ℕ → ℕ) : Language Bool :=
  {x : List Bool | Cslib.Kolmogorov.timeBounded t x ≤ (s x.length : ℕ∞)}

/-- Polynomial-time-bounded Kolmogorov complexity language `K^{poly}[s]` (Definition 6). -/
@[expose] def KPolyLang (s : ℕ → ℕ) : Language Bool :=
  ⋃ c : ℕ, KTimeLang (fun n => n ^ c) s

/-- Membership characterization for `KTimeLang t s`. -/
theorem mem_KTimeLang_iff {t s : ℕ → ℕ} {x : List Bool} :
    x ∈ KTimeLang t s ↔ Cslib.Kolmogorov.timeBounded t x ≤ (s x.length : ℕ∞) := Iff.rfl

/-- Membership characterization for `KPolyLang s`. -/
theorem mem_KPolyLang_iff {s : ℕ → ℕ} {x : List Bool} :
    x ∈ KPolyLang s ↔ ∃ c : ℕ, x ∈ KTimeLang (fun n => n ^ c) s :=
  Set.mem_iUnion

/-- Monotonicity of `KTimeLang t s` in the description-length threshold `s`. -/
theorem kTimeLang_mono {t s₁ s₂ : ℕ → ℕ} (h : ∀ n, s₁ n ≤ s₂ n) :
    ∀ ⦃x : List Bool⦄, x ∈ KTimeLang t s₁ → x ∈ KTimeLang t s₂ := fun x hx =>
  le_trans hx (ENat.natCast_le_natCast.mpr (h x.length))

/-- Monotonicity of `KPolyLang s` in the description-length threshold `s`. -/
theorem kPolyLang_mono {s₁ s₂ : ℕ → ℕ} (h : ∀ n, s₁ n ≤ s₂ n) :
    ∀ ⦃x : List Bool⦄, x ∈ KPolyLang s₁ → x ∈ KPolyLang s₂ := fun _ hx =>
  let ⟨c, hc⟩ := mem_KPolyLang_iff.mp hx
  mem_KPolyLang_iff.mpr ⟨c, kTimeLang_mono h hc⟩

/-! ### Definition 27: Zero-error `NP/poly` average-case machines -/

/-- An `NP/poly` machine with `{Yes, No, Don't-Know}` outcomes (Definition 27(i)–(iv)):
nondeterministic polynomial-time verifiers for `Yes` and `No` sharing polynomial advice and a
polynomial witness-length bound, with disjoint acceptance on every input. -/
structure ZeroErrorNPPolyMachine where
  /-- Polynomial-length advice string at each input length `n`. -/
  adv : ℕ → List Bool
  /-- The advice length is polynomially bounded. -/
  adv_poly : PolynomiallyBounded (fun n => (adv n).length)
  /-- Polynomial bound on witness length in `|(adv |x|, x)|`. -/
  witnessPoly : Polynomial ℕ
  /-- Polynomial-time `Yes` verifier on `((adv |x|, x), w)`. -/
  verYes : (List Bool × List Bool) × List Bool → Bool
  /-- Polynomial-time `No` verifier on `((adv |x|, x), w)`. -/
  verNo : (List Bool × List Bool) × List Bool → Bool
  /-- `verYes` is computable in polynomial time. -/
  verYes_poly : ComputableInPolyTime verYes
    (encPair (encPair encBits encBits) encBits) encBool
  /-- `verNo` is computable in polynomial time. -/
  verNo_poly : ComputableInPolyTime verNo
    (encPair (encPair encBits encBits) encBits) encBool
  /-- No input simultaneously has a `Yes` witness and a `No` witness (Definition 27(ii)). -/
  disjoint : ∀ x w₁ w₂ : List Bool,
    w₁.length = witnessPoly.eval (encPair encBits encBits (adv x.length, x)).length →
    w₂.length = witnessPoly.eval (encPair encBits encBits (adv x.length, x)).length →
    ¬ (verYes ((adv x.length, x), w₁) = true ∧ verNo ((adv x.length, x), w₂) = true)

/-- The machine answers `Yes` on `x` if some witness of length `witnessPoly |(adv |x|, x)|`
makes `verYes` accept (Definition 27(iii)). -/
@[expose] def ZeroErrorNPPolyMachine.answersYes (M : ZeroErrorNPPolyMachine)
    (x : List Bool) : Prop :=
  ∃ w : List Bool,
    w.length = M.witnessPoly.eval (encPair encBits encBits (M.adv x.length, x)).length ∧
    M.verYes ((M.adv x.length, x), w) = true

/-- The machine answers `No` on `x` if some witness of length `witnessPoly |(adv |x|, x)|`
makes `verNo` accept (Definition 27(iii)). -/
@[expose] def ZeroErrorNPPolyMachine.answersNo (M : ZeroErrorNPPolyMachine)
    (x : List Bool) : Prop :=
  ∃ w : List Bool,
    w.length = M.witnessPoly.eval (encPair encBits encBits (M.adv x.length, x)).length ∧
    M.verNo ((M.adv x.length, x), w) = true

/-- Soundness (zero-error property, Definition 27(v)): `M` never errs when answering `Yes` or
`No`. -/
@[expose] def ZeroErrorNPPolyMachine.IsSound (M : ZeroErrorNPPolyMachine)
    (L : Language Bool) : Prop :=
  ∀ x : List Bool, (M.answersYes x → x ∈ L) ∧ (M.answersNo x → x ∉ L)

/-- No input simultaneously receives both a `Yes` answer and a `No` answer. -/
theorem ZeroErrorNPPolyMachine.not_answersYes_and_answersNo (M : ZeroErrorNPPolyMachine)
    (x : List Bool) : ¬ (M.answersYes x ∧ M.answersNo x) := by
  rintro ⟨⟨w₁, hw₁, hy⟩, ⟨w₂, hw₂, hn⟩⟩
  exact M.disjoint x w₁ w₂ hw₁ hw₂ ⟨hy, hn⟩

/-- Literal Definition 27(vi): a sound zero-error `NP/poly` machine decides at least
`2^n / (n + 1)^c` strings in `L ∩ {0,1}^n` for all sufficiently large `n`. -/
@[expose] def IsZeroErrorEasyLiteral (L : Language Bool) : Prop :=
  ∃ (M : ZeroErrorNPPolyMachine) (c : ℕ),
    M.IsSound L ∧
    ∀ᶠ n : ℕ in atTop,
      ((@Finset.filter (BitString n)
          (fun x => List.ofFn x ∈ L ∧ (M.answersYes (List.ofFn x) ∨ M.answersNo (List.ofFn x)))
          (Classical.decPred _) Finset.univ).card : ℝ) ≥
        (2 : ℝ) ^ n / (((n : ℝ) + 1) ^ c)

/-- Variant of Definition 27(vi) over all `{0,1}^n` rather than `L ∩ {0,1}^n`. -/
@[expose] def IsZeroErrorEasyOnAll (L : Language Bool) : Prop :=
  ∃ (M : ZeroErrorNPPolyMachine) (c : ℕ),
    M.IsSound L ∧
    ∀ᶠ n : ℕ in atTop,
      ((@Finset.filter (BitString n)
          (fun x => M.answersYes (List.ofFn x) ∨ M.answersNo (List.ofFn x))
          (Classical.decPred _) Finset.univ).card : ℝ) ≥
        (2 : ℝ) ^ n / (((n : ℝ) + 1) ^ c)

/-- `No`-side zero-error average-case easiness against `NP/poly`: a sound `NP/poly` machine
answers `No` on at least `2^n / (n + 1)^c` strings of `{0,1}^n` for all sufficiently large `n`. -/
@[expose] def IsZeroErrorNoSideEasy (L : Language Bool) : Prop :=
  ∃ (M : ZeroErrorNPPolyMachine) (c : ℕ),
    M.IsSound L ∧
    ∀ᶠ n : ℕ in atTop,
      ((@Finset.filter (BitString n) (fun x => M.answersNo (List.ofFn x))
          (Classical.decPred _) Finset.univ).card : ℝ) ≥
        (2 : ℝ) ^ n / (((n : ℝ) + 1) ^ c)

/-- `No`-side zero-error average-case hardness against `NP/poly`. -/
@[expose] def IsZeroErrorNoSideHard (L : Language Bool) : Prop :=
  ¬ IsZeroErrorNoSideEasy L

/-- `No`-side easiness is downward-closed under language inclusion. -/
theorem isZeroErrorNoSideEasy_mono {L₁ L₂ : Language Bool}
    (h : ∀ x : List Bool, x ∈ L₁ → x ∈ L₂)
    (hEasy : IsZeroErrorNoSideEasy L₂) : IsZeroErrorNoSideEasy L₁ := by
  classical
  obtain ⟨M, c, hSound, hfreq⟩ := hEasy
  let M' : ZeroErrorNPPolyMachine :=
    { adv := M.adv, adv_poly := M.adv_poly, witnessPoly := M.witnessPoly,
      verYes := fun _ => false, verNo := M.verNo, verYes_poly := const false,
      verNo_poly := M.verNo_poly, disjoint := fun _ _ _ _ _ hpair => Bool.false_ne_true hpair.1 }
  exact ⟨M', c, fun x => ⟨fun ⟨_, _, hw⟩ => Bool.false_ne_true.elim hw,
    fun hn hx => (hSound x).2 hn (h x hx)⟩, hfreq⟩

/-- `No`-side hardness is upward-closed under language inclusion. -/
theorem isZeroErrorNoSideHard_mono {L₁ L₂ : Language Bool}
    (h : ∀ x : List Bool, x ∈ L₁ → x ∈ L₂)
    (hHard : IsZeroErrorNoSideHard L₁) : IsZeroErrorNoSideHard L₂ :=
  fun hEasy => hHard (isZeroErrorNoSideEasy_mono h hEasy)

/-- `IsZeroErrorNoSideEasy L` holds iff there is a dense `NP/poly` language `A ⊆ Lᶜ`. -/
theorem isZeroErrorNoSideEasy_iff_exists_NPPoly (L : Language Bool) :
    IsZeroErrorNoSideEasy L ↔
      ∃ A ∈ NPPoly encBits, (A : Set (List Bool)) ⊆ Lᶜ ∧ ∃ c : ℕ, ∀ᶠ n : ℕ in atTop,
        ((@Finset.filter (BitString n) (fun x => List.ofFn x ∈ A)
            (Classical.decPred _) Finset.univ).card : ℝ) ≥
          (2 : ℝ) ^ n / (((n : ℝ) + 1) ^ c) := by
  classical
  constructor
  · rintro ⟨M, c, hSound, hdense⟩
    let A : Language Bool := {x : List Bool | M.answersNo x}
    let B : Set (List Bool × List Bool) := {q | ∃ w : List Bool,
      w.length = M.witnessPoly.eval (encPair encBits encBits q).length ∧ M.verNo (q, w) = true}
    have hB : B ∈ NP (encPair encBits encBits) :=
      Complexity.mem_NP.mpr ⟨M.witnessPoly, M.verNo, M.verNo_poly, fun _ => Iff.rfl⟩
    have hA : (A : Set (List Bool)) ∈ NPPoly encBits :=
      ⟨M.adv, M.adv_poly, B, hB, fun x => by simp [A, B, ZeroErrorNPPolyMachine.answersNo]⟩
    exact ⟨A, hA, fun x hx => (hSound x).2 hx, c, by simpa [A] using hdense⟩
  · rintro ⟨A, hA, hsub, c, hdense⟩
    obtain ⟨adv, hadv, B, hB, hAB⟩ := hA
    obtain ⟨p, V, hV, hBV⟩ := Complexity.mem_NP.mp hB
    let M : ZeroErrorNPPolyMachine :=
      { adv := adv, adv_poly := hadv, witnessPoly := p, verYes := fun _ => false, verNo := V,
        verYes_poly := const false, verNo_poly := hV,
        disjoint := fun _ _ _ _ _ hpair => Bool.false_ne_true hpair.1 }
    have hNo_iff (x : List Bool) : M.answersNo x ↔ x ∈ A := by
      rw [hAB x, hBV]; simp only [M, ZeroErrorNPPolyMachine.answersNo, encBits_apply]
    refine ⟨M, c, fun x => ⟨fun ⟨_, _, hw⟩ => Bool.false_ne_true.elim hw,
      fun hn => hsub ((hNo_iff x).mp hn)⟩, ?_⟩
    filter_upwards [hdense] with n hn
    convert hn using 3; ext x; simp [hNo_iff]

/-! ### Counterexamples against literal Definition 27(vi) and literal Theorem 28 -/

/-- Under literal Definition 27(vi), `K^{poly}[n - √n]` is unconditionally hard against `NP/poly`
simply because `|K^{poly}[n - √n] ∩ {0,1}^n| < 2^{n - √n + 1} < 2^n / (n + 1)^c` for large `n`. -/
theorem counterexample_literal_def27_sparse :
    ¬ IsZeroErrorEasyLiteral (KPolyLang (fun n => n - Nat.sqrt n)) := by
  classical
  rintro ⟨M, c, -, hdense⟩
  let P : ℕ → ℕ := fun m => ((m + 2) ^ 2) ^ c
  have hP : PolynomiallyBounded P := by
    dsimp only [P]
    fun_prop
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (PolynomiallyBounded.eventually_lt_two_pow hP)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hdense
  let n := max N₀ ((M₀ + 1) ^ 2)
  have hn_dense := hN₀ n (le_max_left _ _)
  have hn_sq : (M₀ + 1) ^ 2 ≤ n := le_max_right _ _
  have hsqrt_ge : M₀ + 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hn_sq)
  have hm_ge : M₀ ≤ Nat.sqrt n - 1 := by omega
  have hsqrt_le : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
  have hn_lt_sq : n < (Nat.sqrt n + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt n
  have hpow_lt : (n + 1) ^ c < 2 ^ (Nat.sqrt n - 1) := by
    have h1 : n + 1 ≤ (Nat.sqrt n - 1 + 2) ^ 2 := by
      have : Nat.sqrt n + 1 ≤ Nat.sqrt n - 1 + 2 := by omega
      have hsq : (Nat.sqrt n + 1) ^ 2 ≤ (Nat.sqrt n - 1 + 2) ^ 2 := Nat.pow_le_pow_left this 2
      omega
    exact (Nat.pow_le_pow_left h1 c).trans_lt (hM₀ (Nat.sqrt n - 1) hm_ge)
  let S : Finset (BitString n) := Finset.univ.filter fun x =>
    List.ofFn x ∈ KPolyLang (fun k => k - Nat.sqrt k) ∧
      (M.answersYes (List.ofFn x) ∨ M.answersNo (List.ofFn x))
  have hS_sub : (List.ofFn '' (S : Set (BitString n))) ⊆
      {y : List Bool | universalTM.ecomplexity y < ((n - Nat.sqrt n + 1 : ℕ) : ℕ∞)} := by
    rintro y ⟨x, hx, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hx
    obtain ⟨k, hk⟩ := mem_KPolyLang_iff.mp hx.1
    rw [mem_KTimeLang_iff, List.length_ofFn] at hk
    have hplain : universalTM.ecomplexity (List.ofFn x) ≤ ((n - Nat.sqrt n : ℕ) : ℕ∞) :=
      (plain_le_timeBounded (fun m => m ^ k) (List.ofFn x)).trans hk
    exact lt_of_le_of_lt hplain (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _))
  have hcard_enc : (S.card : ℕ∞) < (2 : ℕ∞) ^ (n - Nat.sqrt n + 1) := by
    calc (S.card : ℕ∞)
        = (S : Set (BitString n)).encard := (Set.encard_coe_eq_coe_finsetCard S).symm
      _ = (List.ofFn '' (S : Set (BitString n))).encard :=
          (List.ofFn_injective.injOn.encard_image).symm
      _ ≤ {y : List Bool | universalTM.ecomplexity y < ((n - Nat.sqrt n + 1 : ℕ) : ℕ∞)}.encard :=
          Set.encard_le_encard hS_sub
      _ < (2 : ℕ∞) ^ (n - Nat.sqrt n + 1) :=
          universalTM.encard_setOf_ecomplexity_lt (n - Nat.sqrt n + 1)
  have hS_lt : S.card < 2 ^ (n - Nat.sqrt n + 1) := by exact_mod_cast hcard_enc
  have hS_eq : S.card = (@Finset.filter (BitString n)
      (fun x => List.ofFn x ∈ KPolyLang (fun k => k - Nat.sqrt k) ∧
        (M.answersYes (List.ofFn x) ∨ M.answersNo (List.ofFn x)))
      (Classical.decPred _) Finset.univ).card := by
    congr 1; ext x; simp [S]
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ c := by positivity
  have hmul : (2 : ℝ) ^ n ≤ (S.card : ℝ) * (((n : ℝ) + 1) ^ c) := by
    rw [hS_eq]
    exact (div_le_iff₀ hpos).mp hn_dense
  have hmul_nat : 2 ^ n ≤ S.card * (n + 1) ^ c := by exact_mod_cast hmul
  have hbound : S.card * (n + 1) ^ c < 2 ^ n := by
    calc S.card * (n + 1) ^ c
        < 2 ^ (n - Nat.sqrt n + 1) * 2 ^ (Nat.sqrt n - 1) :=
          Nat.mul_lt_mul_of_lt_of_lt hS_lt hpow_lt
      _ = 2 ^ ((n - Nat.sqrt n + 1) + (Nat.sqrt n - 1)) := (pow_add _ _ _).symm
      _ = 2 ^ n := by congr 1; omega
  omega

private def optEqSome (p : Option (List Bool) × List Bool) : Bool :=
  p.1.elim false (fun y => y == p.2)

private theorem optEqSome_eq_true_iff (o : Option (List Bool)) (x : List Bool) :
    optEqSome (o, x) = true ↔ o = some x := by
  cases o <;> simp [optEqSome]

private def decodeWitnessProgram (w : List Bool) : List Bool :=
  w.drop (w.idxOf true + 1)

private theorem idxOf_replicate_false_append_true (k : ℕ) (p : List Bool) :
    (List.replicate k false ++ [true] ++ p).idxOf true = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append,
      List.idxOf_cons_ne _ (by decide), ih]

private theorem decodeWitnessProgram_encode (k : ℕ) (p : List Bool) :
    decodeWitnessProgram (List.replicate k false ++ [true] ++ p) = p := by
  simp only [decodeWitnessProgram, idxOf_replicate_false_append_true]
  have hlen : (List.replicate k false ++ [true]).length = k + 1 := by simp
  rw [List.drop_left' hlen]

private theorem computableInPolyTime_decodeWitnessProgram :
    ComputableInPolyTime decodeWitnessProgram encBits encBits := by
  have hidx : ComputableInPolyTime (fun w : List Bool => w.idxOf true) encBits encUnary :=
    (idxOf encBool).comp (bitsToList.prod (const true))
  exact bitsDropWithInput id' (unary_add' hidx (const 1))

private def zeroPadSize (b : ℕ) (y : List Bool) : List Bool :=
  y ++ List.replicate (y.length.size + b) false

private theorem computableInPolyTime_zeroPadSize (b : ℕ) :
    ComputableInPolyTime (zeroPadSize b) encBits encBits := by
  have hsize : ComputableInPolyTime (fun y : List Bool => y.length.size) encBits encUnary := by
    have hlen := (encoding_length encNat).comp (unary_to_binary.comp length_bits)
    convert hlen using 1
    funext y; exact (length_encNat_eq_size y.length).symm
  exact bitsAppend id' ((bitsReplicate false).comp (unary_add' hsize (const b)))

private theorem nat_size_succ_le (m : ℕ) : (m + 1).size ≤ m.size + 1 := by
  apply Nat.size_le.mpr
  have hm := Nat.lt_size_self m; have h1 : 1 ≤ 2 ^ m.size :=
    Nat.one_le_two_pow; rw [pow_succ']; omega

private theorem two_pow_size_le_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ^ m.size ≤ 2 * m := by
  have hsize_pos : 1 ≤ m.size := Nat.size_pos.mpr hm
  have hge : 2 ^ (m.size - 1) ≤ m :=
    Nat.le_of_not_lt fun hlt => by have := Nat.size_le.mpr hlt; omega
  calc 2 ^ m.size = 2 ^ ((m.size - 1) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (m.size - 1) := by rw [pow_succ']
    _ ≤ 2 * m := Nat.mul_le_mul_left 2 hge

private def splitSizeBase (n : ℕ) : ℕ :=
  Nat.find (⟨n + 1, by omega⟩ : ∃ k : ℕ, n < k + k.size) - 1

private theorem splitSizeBase_spec (n : ℕ) :
    splitSizeBase n + (splitSizeBase n).size ≤ n ∧
      n ≤ splitSizeBase n + (splitSizeBase n).size + 1 := by
  classical
  set h : ∃ k : ℕ, n < k + k.size := ⟨n + 1, by omega⟩; set k := Nat.find h
  have hk_lt : n < k + k.size := Nat.find_spec h
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0] at hk_lt; simp at hk_lt
    · exact hkpos
  have hk_min := Nat.find_min h (Nat.sub_lt hk_pos Nat.one_pos)
  have hk_eq : k = splitSizeBase n + 1 := by change k = k - 1 + 1; omega
  have hstep := nat_size_succ_le (splitSizeBase n); rw [hk_eq] at hk_lt
  exact ⟨Nat.le_of_not_lt hk_min, by omega⟩

private def constEasyVerYes (c r : ℕ) (q : (List Bool × List Bool) × List Bool) : Bool :=
  (q.1.1 == []) && decide (q.2.idxOf true < q.2.length) &&
    decide ((decodeWitnessProgram q.2).length ≤ q.1.2.length - c) &&
    optEqSome (universalTMRunFor (decodeWitnessProgram q.2) (q.1.2.length ^ r), q.1.2)

private theorem computableInPolyTime_optEqSome :
    ComputableInPolyTime optEqSome (encPair (encOption encBits) encBits) encBool := by
  let encP := encPair (encOption encBits) encBits
  have hbody := (snd encP encBits).beq ((snd (encOption encBits) encBits).comp (fst encP encBits))
  exact optionElimWithInput (fst (encOption encBits) encBits) (const false) hbody

private theorem computableInPolyTime_constEasyVerYes (c r : ℕ) :
    ComputableInPolyTime (constEasyVerYes c r)
      (encPair (encPair encBits encBits) encBits) encBool := by
  have ha := (fst encBits encBits).comp (fst (encPair encBits encBits) encBits)
  have hx := (snd encBits encBits).comp (fst (encPair encBits encBits) encBits)
  have hw := snd (encPair encBits encBits) encBits
  have hidx := ((idxOf encBool).comp (bitsToList.prod (const true))).comp hw
  have hp := computableInPolyTime_decodeWitnessProgram.comp hw
  have hpref := bool_and.comp ((bool_and.comp ((ha.beq (const [])).prod
    (unary_lt.comp (hidx.prod (length_bits_comp hw))))).prod
    (unary_le.comp ((length_bits_comp hp).prod (unary_sub' (length_bits_comp hx) (const c)))))
  have hrun := computableInPolyTime_universalTMRunFor.comp
    (hp.prod ((unary_pow r).comp (length_bits_comp hx)))
  have hres := computableInPolyTime_optEqSome.comp (hrun.prod hx)
  unfold constEasyVerYes
  simpa only [Function.comp_def] using bool_and.comp (hpref.prod hres)

private noncomputable def constEasyMachine (c r : ℕ) : ZeroErrorNPPolyMachine where
  adv := fun _ => []
  adv_poly := by simpa using PolynomiallyBounded.const 0
  witnessPoly := Polynomial.X
  verYes := constEasyVerYes c r
  verNo := fun _ => false
  verYes_poly := computableInPolyTime_constEasyVerYes c r
  verNo_poly := const false
  disjoint := fun _ _ _ _ _ hpair => Bool.false_ne_true hpair.2

private theorem constEasyMachine_isSound (c r : ℕ) :
    (constEasyMachine c r).IsSound (KPolyLang (fun n => n - c)) := by
  intro x
  refine ⟨?_, fun ⟨_, _, hw⟩ => Bool.false_ne_true.elim hw⟩
  rintro ⟨w, _, hYes⟩
  change constEasyVerYes c r (((constEasyMachine c r).adv x.length, x), w) = true at hYes
  simp only [constEasyVerYes, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    optEqSome_eq_true_iff] at hYes
  obtain ⟨⟨⟨_, _⟩, hplen⟩, hrun⟩ := hYes
  exact mem_KPolyLang_iff.mpr ⟨r, mem_KTimeLang_iff.mpr
    (timeBounded_le_natCast_iff.mpr ⟨decodeWitnessProgram w, hplen,
      by rw [universalTM_runFor, hrun]; rfl⟩)⟩

private theorem constEasyMachine_card_of_gen {c r n m : ℕ} (hm_pos : 1 ≤ m) (hm_le_n : m ≤ n)
    (hm_spec : n ≤ m + m.size + 1) (G : List Bool → List Bool)
    (hGlen : ∀ y : BitString m, (G (List.ofFn y)).length = n)
    (hGinj : ∀ y₁ y₂ : BitString m, G (List.ofFn y₁) = G (List.ofFn y₂) → y₁ = y₂)
    (hGmem : ∀ y : BitString m, timeBounded (fun k => k ^ r) (G (List.ofFn y)) ≤
      ((n - c : ℕ) : ℕ∞)) :
    ((@Finset.filter (BitString n)
        (fun x => List.ofFn x ∈ KPolyLang (fun k => k - c) ∧
          (constEasyMachine c r).answersYes (List.ofFn x))
        (Classical.decPred _) Finset.univ).card : ℝ) ≥
      (2 : ℝ) ^ n / (((n : ℝ) + 1) ^ 2) := by
  classical
  let M := constEasyMachine c r
  let embed : BitString m → BitString n := fun y i =>
    (G (List.ofFn y))[i.val]'(by rw [hGlen y]; exact i.isLt)
  have hembed_ofFn (y : BitString m) : List.ofFn (embed y) = G (List.ofFn y) :=
    List.ext_getElem (by simp [hGlen y]) fun i hi _ => by simp [embed]
  have hembed_inj : Function.Injective embed := fun y₁ y₂ h =>
    hGinj y₁ y₂ (by rw [← hembed_ofFn y₁, ← hembed_ofFn y₂, h])
  have hembed_mem : ∀ y : BitString m, embed y ∈ Finset.univ.filter fun x : BitString n =>
      List.ofFn x ∈ KPolyLang (fun k => k - c) ∧ M.answersYes (List.ofFn x) := by
    intro y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have htb := hGmem y; rw [← hembed_ofFn y] at htb
    refine ⟨mem_KPolyLang_iff.mpr ⟨r, by rwa [mem_KTimeLang_iff, List.length_ofFn]⟩, ?_⟩
    obtain ⟨p, hp_len, hp_run⟩ := timeBounded_le_natCast_iff.mp htb
    rw [List.length_ofFn, universalTM_runFor] at hp_run
    have hp_le_n : p.length ≤ n := hp_len.trans (Nat.sub_le n c)
    let w : List Bool := List.replicate (n - p.length) false ++ [true] ++ p
    have henc_len : (encPair encBits encBits (M.adv (List.ofFn (embed y)).length,
        List.ofFn (embed y))).length = n + 1 := by
      simp [M, constEasyMachine, encPair_apply, encBits_apply, Turing.MultiTapeTM.frame]
    refine ⟨w, ?_, ?_⟩
    · dsimp only [M, constEasyMachine] at henc_len ⊢; rw [henc_len]
      simp only [Polynomial.eval_X, w, List.length_append, List.length_replicate,
        List.length_singleton]; omega
    · change constEasyVerYes c r
        ((M.adv (List.ofFn (embed y)).length, List.ofFn (embed y)), w) = true
      simp only [M, constEasyMachine, constEasyVerYes, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, optEqSome_eq_true_iff, List.length_ofFn]
      have hdec := decodeWitnessProgram_encode (n - p.length) p
      have hidx_w : w.idxOf true = n - p.length :=
        idxOf_replicate_false_append_true (n - p.length) p
      have hw_len : w.length = n + 1 := by
        simp only [w, List.length_append, List.length_replicate, List.length_singleton]; omega
      refine ⟨⟨⟨trivial, by omega⟩, by rwa [hdec]⟩, ?_⟩
      rw [hdec, Option.mem_def.mp hp_run]
  have hcard_le : 2 ^ m ≤ (@Finset.filter (BitString n)
      (fun x => List.ofFn x ∈ KPolyLang (fun k => k - c) ∧ M.answersYes (List.ofFn x))
      (Classical.decPred _) Finset.univ).card := by
    calc 2 ^ m = (Finset.univ : Finset (BitString m)).card := by simp
      _ = ((Finset.univ : Finset (BitString m)).image embed).card :=
          (Finset.card_image_of_injective _ hembed_inj).symm
      _ ≤ _ := Finset.card_le_card fun z hz => by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz; simpa [M] using hembed_mem y
  have hpow_le : 2 ^ n ≤ 2 ^ m * (n + 1) ^ 2 := by
    have h2sz := two_pow_size_le_two_mul hm_pos
    have h4n : 4 * n ≤ (n + 1) ^ 2 := by nlinarith
    calc 2 ^ n ≤ 2 ^ (m + m.size + 1) := Nat.pow_le_pow_right (by norm_num) hm_spec
      _ = 2 ^ m * (2 * 2 ^ m.size) := by rw [pow_add, pow_add, pow_one]; ring
      _ ≤ 2 ^ m * (n + 1) ^ 2 := Nat.mul_le_mul_left _ (by omega)
  rw [ge_iff_le, div_le_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)]
  exact_mod_cast hpow_le.trans (Nat.mul_le_mul_right _ hcard_le)

private theorem poly_eval_pair_le_pow (p₀ p₁ : Polynomial ℕ) :
    ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ {r n k : ℕ}, r₀ ≤ r → 2 ≤ n → k ≤ n →
      p₀.eval k ≤ n ^ r ∧ p₁.eval k ≤ n ^ r := by
  obtain ⟨C₀, d₀, hC₀⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval p₀)
  obtain ⟨C₁, d₁, hC₁⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval p₁)
  let C := C₀ + C₁ + 1; let deg := max d₀ d₁
  refine ⟨max 2 (C + 2 * deg), le_max_left _ _, fun {r n k} hr hn2 hk => ?_⟩
  have hC_pow : C ≤ n ^ C := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn2 C)
  have hdeg_le : (k + 1) ^ deg ≤ n ^ (2 * deg) := (Nat.pow_le_pow_left (by omega) deg).trans
    ((Nat.pow_le_pow_left (by nlinarith : n + 1 ≤ n ^ 2) deg).trans_eq (pow_mul n 2 deg).symm)
  have hCdeg : C * (k + 1) ^ deg ≤ n ^ r := (Nat.mul_le_mul hC_pow hdeg_le).trans
    ((pow_add n C (2 * deg)).symm ▸ Nat.pow_le_pow_right (by omega) ((le_max_right _ _).trans hr))
  exact ⟨((hC₀ k).trans (Nat.mul_le_mul (by dsimp [C]; omega)
    (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))).trans hCdeg,
    ((hC₁ k).trans (Nat.mul_le_mul (by dsimp [C]; omega)
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))).trans hCdeg⟩

private theorem exists_const_easy_witness (c : ℕ) :
    ∃ (M : ZeroErrorNPPolyMachine),
      M.IsSound (KPolyLang (fun n => n - c)) ∧
      ∀ᶠ n : ℕ in atTop,
        ((@Finset.filter (BitString n)
            (fun x => List.ofFn x ∈ KPolyLang (fun k => k - c) ∧ M.answersYes (List.ofFn x))
            (Classical.decPred _) Finset.univ).card : ℝ) ≥
          (2 : ℝ) ^ n / (((n : ℝ) + 1) ^ 2) := by
  classical
  obtain ⟨p₀, d₀, -, _, hp₀⟩ :=
    exists_timeBounded_of_computableInPolyTime (computableInPolyTime_zeroPadSize 0)
  obtain ⟨p₁, d₁, -, _, hp₁⟩ :=
    exists_timeBounded_of_computableInPolyTime (computableInPolyTime_zeroPadSize 1)
  obtain ⟨r, _, hpoly⟩ := poly_eval_pair_le_pow p₀ p₁
  refine ⟨constEasyMachine c r, constEasyMachine_isSound c r, ?_⟩
  let d := max d₀ d₁
  refine eventually_atTop.mpr ⟨max 2 (2 * 2 ^ (c + d + 1) + 4), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_big : 2 * 2 ^ (c + d + 1) + 4 ≤ n := (le_max_right _ _).trans hn
  set m := splitSizeBase n
  have hm_spec : m + m.size ≤ n ∧ n ≤ m + m.size + 1 := splitSizeBase_spec n
  have hm_le_n : m ≤ n := by omega
  have hm_size_le : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have hm_ge_pow : 2 ^ (c + d + 1) ≤ m := by omega
  have hm_pos : 1 ≤ m := Nat.one_le_two_pow.trans hm_ge_pow
  have hmsize_ge : c + d + 1 < m.size := by
    by_contra hlt; push Not at hlt
    have := (Nat.lt_size_self m).trans_le (Nat.pow_le_pow_right (by norm_num) hlt); omega
  have hcard_b (b : ℕ) (p_b : Polynomial ℕ) (hb_len : m + m.size + b = n)
      (hp_b : ∀ {t : ℕ → ℕ} (a : List Bool),
        p_b.eval (encBits a).length ≤ t (zeroPadSize b a).length →
        timeBounded t (zeroPadSize b a) ≤ ((encBits a).length + max d₀ d₁ : ℕ))
      (hdom_b : p_b.eval m ≤ n ^ r) :
      ((@Finset.filter (BitString n) (fun x => List.ofFn x ∈ KPolyLang (fun k => k - c) ∧
        (constEasyMachine c r).answersYes (List.ofFn x))
        (Classical.decPred _) Finset.univ).card : ℝ) ≥ (2 : ℝ) ^ n / (((n : ℝ) + 1) ^ 2) := by
    refine constEasyMachine_card_of_gen hm_pos hm_le_n hm_spec.2 (zeroPadSize b) ?_ ?_ ?_
    · intro y
      simp only [zeroPadSize, List.length_append, List.length_ofFn, List.length_replicate]; omega
    · intro y₁ y₂ h
      have htake := congrArg (List.take m) h
      simp only [zeroPadSize, List.take_left' (by simp : (List.ofFn y₁).length = m),
        List.take_left' (by simp : (List.ofFn y₂).length = m)] at htake
      exact List.ofFn_injective htake
    · intro y
      have hlen : (zeroPadSize b (List.ofFn y)).length = n := by
        simp only [zeroPadSize, List.length_append, List.length_ofFn, List.length_replicate]; omega
      have hdom : p_b.eval (encBits (List.ofFn y)).length ≤
          (zeroPadSize b (List.ofFn y)).length ^ r := by
        simpa [encBits_apply, hlen] using hdom_b
      have htb := hp_b (t := fun k => k ^ r) (List.ofFn y) hdom
      simp only [encBits_apply, List.length_ofFn] at htb
      exact htb.trans (ENat.natCast_le_natCast.mpr (by omega))
  by_cases hcase : m + m.size = n
  · exact hcard_b 0 p₀ (by omega) (fun a ha => (hp₀ a ha).trans
      (ENat.natCast_le_natCast.mpr (by omega))) (hpoly le_rfl hn2 hm_le_n).1
  · exact hcard_b 1 p₁ (by omega) (fun a ha => (hp₁ a ha).trans
      (ENat.natCast_le_natCast.mpr (by omega))) (hpoly le_rfl hn2 hm_le_n).2

/-- For every constant `c : ℕ`, `K^{poly}[n - c]` is zero-error easy under literal
Definition 27(vi). -/
theorem counterexample_kpoly_const_easy_literal (c : ℕ) :
    IsZeroErrorEasyLiteral (KPolyLang (fun n => n - c)) := by
  classical
  obtain ⟨M, hSound, hdense⟩ := exists_const_easy_witness c
  refine ⟨M, 2, hSound, ?_⟩
  filter_upwards [hdense] with n hn
  refine hn.trans ?_
  exact_mod_cast Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, Or.inl hx.2⟩

/-- For every constant `c : ℕ`, `K^{poly}[n - c]` is also zero-error easy under the `{0,1}^n`
variant of Definition 27(vi). -/
theorem counterexample_kpoly_const_easy_onAll (c : ℕ) :
    IsZeroErrorEasyOnAll (KPolyLang (fun n => n - c)) := by
  classical
  obtain ⟨M, hSound, hdense⟩ := exists_const_easy_witness c
  refine ⟨M, 2, hSound, ?_⟩
  filter_upwards [hdense] with n hn
  refine hn.trans ?_
  exact_mod_cast Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact Or.inl hx.2

private theorem tendsto_sqrt_div_nat (d : ℕ) (_hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => ((Nat.sqrt n / d : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hup : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt n) atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiv_le : ((Nat.sqrt n / d : ℕ) : ℝ) ≤ (Nat.sqrt n : ℝ) := by
    exact_mod_cast Nat.div_le_self (Nat.sqrt n) d
  have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr
      (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le n))
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  calc ((Nat.sqrt n / d : ℕ) : ℝ) / (n : ℝ)
      ≤ Real.sqrt n / (n : ℝ) := div_le_div_of_nonneg_right (hdiv_le.trans hsqrt_le) hn_pos.le
    _ = (1 : ℝ) / Real.sqrt n := by
        rw [div_eq_div_iff hn_pos.ne' hsq_pos.ne', one_mul, Real.mul_self_sqrt hn_pos.le]

/-- Literal Theorem 28 is false under literal Definition 27(vi): its LHS is false while its RHS is
witnessed by `f n = Nat.sqrt n`. -/
theorem refutation_literal_theorem28 :
    ¬ ((∃ c : ℕ, ¬ IsZeroErrorEasyLiteral (KPolyLang (fun n => n - c))) ↔
        (∃ f : ℕ → ℕ,
          Tendsto (fun n => (f n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
          ¬ IsZeroErrorEasyLiteral (KPolyLang (fun n => n - f n)))) := by
  intro hiff
  have hrhs : ∃ f : ℕ → ℕ,
      Tendsto (fun n => (f n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
      ¬ IsZeroErrorEasyLiteral (KPolyLang (fun n => n - f n)) :=
    ⟨Nat.sqrt, by simpa using tendsto_sqrt_div_nat 1 le_rfl, counterexample_literal_def27_sparse⟩
  obtain ⟨c, hc⟩ := hiff.mpr hrhs
  exact hc (counterexample_kpoly_const_easy_literal c)

/-! ### Step A: `K^t[n - c]` `No`-side hardness yields a uniform polytime `1`-demi-bit -/

/-- Infinitely-often hitting set generator against `NP/poly` (general input/output lengths): hits
every `NP/poly` set that is polynomially dense at all sufficiently large output lengths. -/
@[expose] def IsIOHSGAgainstNPPolyGen {inLen outLen : ℕ → ℕ}
    (g : ∀ n, BitString (inLen n) → BitString (outLen n)) : Prop :=
  ∀ A ∈ NPPoly encBits, ∀ k : ℕ,
    (∀ᶠ n : ℕ in atTop,
      ((@Finset.filter (BitString (outLen n)) (fun y => List.ofFn y ∈ A)
          (Classical.decPred _) Finset.univ).card : ℝ) ≥
        (2 : ℝ) ^ (outLen n) / (((outLen n : ℝ) + 1) ^ k)) →
    ∃ᶠ n : ℕ in atTop, ∃ x : BitString (inLen n), List.ofFn (g n x) ∈ A

/-- Infinitely-often super-polynomial demi-bit against `NP/poly` (general input/output lengths). -/
@[expose] def IsIOSuperPolyDemiBitGen {inLen outLen : ℕ → ℕ}
    (g : ∀ n, BitString (inLen n) → BitString (outLen n)) : Prop :=
  ∀ k : ℕ, ∃ᶠ n : ℕ in atTop, ∀ s : ℕ, s ≤ (outLen n + 1) ^ k → ¬ BreaksDemi (g n) s

/-- Specialization of `IsIOHSGAgainstNPPolyGen` to `inLen := id`. -/
@[expose] def IsIOHSGAgainstNPPoly {l : ℕ → ℕ}
    (g : ∀ n, BitString n → BitString (l n)) : Prop :=
  IsIOHSGAgainstNPPolyGen g

/-- Specialization of `IsIOSuperPolyDemiBitGen` to `inLen := id`. -/
@[expose] def IsIOSuperPolyDemiBit {l : ℕ → ℕ}
    (g : ∀ n, BitString n → BitString (l n)) : Prop :=
  IsIOSuperPolyDemiBitGen g

private theorem accepts_iff_mem_ofFn {D : ∀ m, NondetCircuit m} {A : Language Bool}
    (hD : ∀ w : List Bool, w ∈ A ↔ (D w.length).accepts (fun i => w[i]) = true)
    {m : ℕ} (y : BitString m) :
    List.ofFn y ∈ A ↔ (D m).accepts y = true := by
  rw [hD (List.ofFn y)]
  have aux : ∀ (k : ℕ) (hk : k = m) (v : BitString k),
      (∀ i : Fin k, v i = y (Fin.cast hk i)) →
      ((D k).accepts v = true ↔ (D m).accepts y = true) := by
    rintro k rfl v hv; rw [show v = y from funext hv]
  exact aux (List.ofFn y).length List.length_ofFn (fun i => (List.ofFn y)[i]) fun i => by
    simp only [Fin.getElem_fin, List.getElem_ofFn]; rfl

private theorem isIOHSG_of_isIODemiBit {inLen outLen : ℕ → ℕ}
    (hl : ∀ᶠ n : ℕ in atTop, 1 ≤ outLen n)
    {g : ∀ n, BitString (inLen n) → BitString (outLen n)}
    (hsp : IsIOSuperPolyDemiBitGen g) : IsIOHSGAgainstNPPolyGen g := by
  intro A hA k hdense
  obtain ⟨D, hpoly, hD⟩ := mem_NPPoly_iff_isNondetCircuitLang.mp hA
  obtain ⟨C, d, hCd⟩ := polynomiallyBounded_iff_le.mp hpoly
  let K := max k (C + d)
  refine ((hsp K).and_eventually (hl.and hdense)).mono fun n ⟨hn, hn_pos, hn_dense⟩ => ?_
  have hC_le : C ≤ (outLen n + 1) ^ C :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) C)
  have hD_size : (D (outLen n)).size ≤ (outLen n + 1) ^ K :=
    (hCd (outLen n)).trans ((Nat.mul_le_mul_right _ hC_le).trans
      ((pow_add (outLen n + 1) C d).symm ▸ Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  let s := (outLen n + 1) ^ K
  by_contra hmiss; push Not at hmiss
  have hacc : uniformProb (D (outLen n)).accepts ≥ (1 : ℝ) / s := by
    have hfilt : (Finset.univ.filter fun y : BitString (outLen n) =>
        (D (outLen n)).accepts y = true) = @Finset.filter (BitString (outLen n))
          (fun y => List.ofFn y ∈ A) (Classical.decPred _) Finset.univ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (accepts_iff_mem_ofFn hD y).symm
    rw [uniformProb_eq_card_div, hfilt]
    have h1 : (1 : ℝ) / (((outLen n : ℝ) + 1) ^ k) ≤
        ((@Finset.filter (BitString (outLen n)) (fun y => List.ofFn y ∈ A)
            (Classical.decPred _) Finset.univ).card : ℝ) / (2 : ℝ) ^ (outLen n) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (outLen n))]
      simpa [div_eq_mul_inv, mul_comm] using hn_dense
    have hk_le : ((outLen n : ℝ) + 1) ^ k ≤ (s : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ outLen n + 1) (le_max_left _ _)
    exact (one_div_le_one_div_of_le (by positivity) hk_le).trans h1
  have hzero : uniformProb (fun x => (D (outLen n)).accepts (g n x)) = 0 := by
    rw [uniformProb_eq_zero_iff]; intro x
    rw [← Bool.not_eq_true, ← accepts_iff_mem_ofFn hD (g n x)]; exact hmiss x
  exact hn s le_rfl ⟨Nat.pow_pos (by omega), D (outLen n), hD_size, hacc, hzero⟩

private noncomputable def falseCircuit (M : ℕ) : NondetCircuit M :=
  NondetCircuit.ofVerifier (fun _ : BitString (M + 0) => false)

private theorem falseCircuit_size (M : ℕ) : (falseCircuit M).size ≤ M + 1 := by
  have hcomp : complexity interpretation (single fun _ : BitString (M + 0) => false) ≤ 1 :=
    (Synthesis.of_forall_eq_const (s := inputs (M + 0)) false fun _ => rfl).complexity_le
  rw [falseCircuit, NondetCircuit.ofVerifier_size]; omega

private theorem falseCircuit_accepts_false (M : ℕ) (x : BitString M) :
    (falseCircuit M).accepts x = false := by
  rw [falseCircuit, NondetCircuit.ofVerifier_accepts]; simp [existsGuess]

private def castNondetCircuit {m₁ m₂ : ℕ} (h : m₁ = m₂) (D : NondetCircuit m₁) :
    NondetCircuit m₂ := h ▸ D

private theorem castNondetCircuit_size {m₁ m₂ : ℕ} (h : m₁ = m₂) (D : NondetCircuit m₁) :
    (castNondetCircuit h D).size = D.size := by subst h; rfl

private theorem castNondetCircuit_accepts_eq {m₁ m₂ : ℕ} (h : m₁ = m₂) (D : NondetCircuit m₁)
    (y : BitString m₂) : (castNondetCircuit h D).accepts y = D.accepts (y ∘ Fin.cast h) := by
  subst h; rfl

/-- Infinitely-often Proposition 26 for `1`-stretching generators
`BitString n → BitString (n + 1)`. -/
theorem isIOHSGAgainstNPPoly_succ_iff_isIOSuperPolyDemiBit
    (b : ∀ n, BitString n → BitString (n + 1)) :
    IsIOHSGAgainstNPPoly b ↔ IsIOSuperPolyDemiBit b := by
  classical
  constructor
  · intro hHSG
    by_contra hnot
    change ¬ (∀ k : ℕ, ∃ᶠ n : ℕ in atTop, ∀ s : ℕ, s ≤ (n + 1 + 1) ^ k → ¬ BreaksDemi (b n) s)
      at hnot
    push Not at hnot
    obtain ⟨k, hev⟩ := hnot
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    let C : ∀ M : ℕ, NondetCircuit M := fun M =>
      if hM : N₀ + 1 ≤ M then
        castNondetCircuit (by omega : M - 1 + 1 = M)
          (Classical.choose (Classical.choose_spec (hN₀ (M - 1) (by omega))).2.2)
      else falseCircuit M
    let A : Language Bool := {w : List Bool | (C w.length).accepts (fun i => w[i]) = true}
    have hC_poly : PolynomiallyBounded (fun M => (C M).size) := by
      refine PolynomiallyBounded.mono_of_le (g := fun M => (M + 1) ^ max k 1) (by fun_prop)
        fun M => ?_
      dsimp only [C]; split_ifs with hM
      · have hs := Classical.choose_spec (hN₀ (M - 1) (by omega))
        have hD := Classical.choose_spec hs.2.2
        rw [castNondetCircuit_size]
        have hle1 : Classical.choose (hN₀ (M - 1) (by omega)) ≤ (M + 1) ^ k := by
          simpa [show M - 1 + 1 = M by omega] using hs.1
        exact hD.1.trans (hle1.trans (Nat.pow_le_pow_right (by omega) (le_max_left k 1)))
      · exact (falseCircuit_size M).trans (Nat.le_self_pow (by omega) (M + 1))
    have hA : (A : Set (List Bool)) ∈ NPPoly encBits :=
      mem_NPPoly_iff_isNondetCircuitLang.mpr ⟨C, hC_poly, fun _ => Iff.rfl⟩
    have hdense : ∀ᶠ n : ℕ in atTop,
        ((@Finset.filter (BitString (n + 1)) (fun y => List.ofFn y ∈ A)
            (Classical.decPred _) Finset.univ).card : ℝ) ≥
          (2 : ℝ) ^ (n + 1) / ((((n + 1 : ℕ) : ℝ) + 1) ^ k) := by
      refine eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
      have hM : N₀ + 1 ≤ n + 1 := by omega
      have hs := Classical.choose_spec (hN₀ n hn)
      have hD := Classical.choose_spec hs.2.2
      have hC_eq : C (n + 1) = castNondetCircuit (by omega : n + 1 - 1 + 1 = n + 1)
          (Classical.choose (Classical.choose_spec (hN₀ (n + 1 - 1) (by omega))).2.2) := by
        dsimp only [C]; simp [hM]
      have hprob_ge : (1 : ℝ) / ((((n + 1 : ℕ) : ℝ) + 1) ^ k) ≤
          uniformProb (C (n + 1)).accepts := by
        have h1 : (1 : ℝ) / ((((n + 1 : ℕ) : ℝ) + 1) ^ k) ≤
            (1 : ℝ) / ((Classical.choose (hN₀ n hn) : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (by exact_mod_cast hs.2.1)
            (by exact_mod_cast (by simpa [add_assoc] using hs.1))
        have hacc_eq : uniformProb (C (n + 1)).accepts =
            uniformProb (Classical.choose hs.2.2).accepts := by
          rw [hC_eq]; exact uniformProb_congr fun y => castNondetCircuit_accepts_eq _ _ _
        exact hacc_eq ▸ h1.trans hD.2.1
      have hfilt : (Finset.univ.filter fun y : BitString (n + 1) => (C (n + 1)).accepts y = true) =
          @Finset.filter (BitString (n + 1)) (fun y => List.ofFn y ∈ A)
            (Classical.decPred _) Finset.univ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (accepts_iff_mem_ofFn (fun _ => Iff.rfl) y).symm
      rw [uniformProb_eq_card_div, hfilt] at hprob_ge
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hprob_ge h2pos.le
      rw [div_mul_cancel₀ _ h2pos.ne'] at hmul
      simpa [div_eq_mul_inv, mul_comm] using hmul
    obtain ⟨n, hn, x, hx⟩ := frequently_atTop.mp (hHSG A hA k hdense) N₀
    have hx_acc : (C (n + 1)).accepts (b n x) = true :=
      (accepts_iff_mem_ofFn (fun _ => Iff.rfl) (b n x)).mp hx
    have hC_eq : C (n + 1) = castNondetCircuit (by omega : n + 1 - 1 + 1 = n + 1)
        (Classical.choose (Classical.choose_spec (hN₀ (n + 1 - 1) (by omega))).2.2) := by
      dsimp only [C]; simp [show N₀ + 1 ≤ n + 1 by omega]
    have hzero : (C (n + 1)).accepts (b n x) = false := by
      rw [hC_eq, castNondetCircuit_accepts_eq]
      exact uniformProb_eq_zero_iff.mp
        (Classical.choose_spec (Classical.choose_spec (hN₀ n hn)).2.2).2.2 x
    exact Bool.false_ne_true (hzero.symm.trans hx_acc)
  · exact isIOHSG_of_isIODemiBit (Eventually.of_forall fun _ => by omega)

private def utmPickOut (n : ℕ) (o : Option (List Bool)) : List Bool :=
  o.elim (List.replicate (n + 1) false) fun y =>
    if y.length == n + 1 then y else List.replicate (n + 1) false

private theorem length_utmPickOut (n : ℕ) (o : Option (List Bool)) :
    (utmPickOut n o).length = n + 1 := by
  cases o with
  | none => simp [utmPickOut]
  | some y =>
    dsimp only [utmPickOut, Option.elim]; split_ifs with h
    · exact beq_iff_eq.mp h
    · simp

private theorem computableInPolyTime_utmPickOut :
    ComputableInPolyTime (fun p : ℕ × Option (List Bool) => utmPickOut p.1 p.2)
      (encPair encUnary (encOption encBits)) encBits := by
  let encP := encPair encUnary (encOption encBits)
  have hfallback :=
    (bitsReplicate false).comp (unary_add' (fst encUnary (encOption encBits)) (const 1))
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × Option (List Bool)) × List Bool =>
        if q.2.length == q.1.1 + 1 then q.2 else List.replicate (q.1.1 + 1) false)
      (encPair encP encBits) encBits := by
    have hcond := unary_beq (length_bits_comp (snd encP encBits))
      (unary_add' ((fst encUnary (encOption encBits)).comp (fst encP encBits)) (const 1))
    have helse := (bitsReplicate false).comp
      (unary_add' ((fst encUnary (encOption encBits)).comp (fst encP encBits)) (const 1))
    exact ite' hcond (snd encP encBits) helse
  exact optionElimWithInput (snd encUnary (encOption encBits)) hfallback hbody

/-- List-level uniform polynomial-time universal Turing machine generator. -/
def utmListGen (k : ℕ) (z : List Bool) : List Bool :=
  if z.idxOf true < z.length then
    utmPickOut z.length (universalTMRunFor (decodeWitnessProgram z) ((z.length + 1) ^ k))
  else
    List.replicate (z.length + 1) false

/-- `utmListGen k z` always has length `z.length + 1`. -/
theorem length_utmListGen (k : ℕ) (z : List Bool) : (utmListGen k z).length = z.length + 1 := by
  dsimp only [utmListGen]
  split_ifs
  · exact length_utmPickOut z.length _
  · simp

/-- Uniform polynomial-time universal Turing machine generator `BitString n → BitString (n + 1)`. -/
def utmGen (k n : ℕ) (z : BitString n) : BitString (n + 1) :=
  fun i => (utmListGen k (List.ofFn z))[i.val]'(by
    rw [length_utmListGen, List.length_ofFn]; exact i.isLt)

/-- `listEvalOfFamily (utmGen k)` coincides with `utmListGen k`. -/
theorem listEvalOfFamily_utmGen (k : ℕ) : listEvalOfFamily (utmGen k) = utmListGen k := by
  funext z
  refine List.ext_getElem (by rw [length_listEvalOfFamily, length_utmListGen]) fun i hi _ => ?_
  have hi' : i < z.length + 1 := by rwa [length_listEvalOfFamily] at hi
  rw [getElem_listEvalOfFamily (utmGen k) z i hi']
  have hz : (List.ofFn fun i : Fin z.length => z[i.val]) = z := List.ofFn_getElem
  simp only [utmGen]; simp_rw [hz]

/-- `utmGen k` is computable in uniform polynomial time. -/
theorem isUniformPolyTimeGenerator_utmGen (k : ℕ) : IsUniformPolyTimeGenerator (utmGen k) := by
  change ComputableInPolyTime (listEvalOfFamily (utmGen k)) encBits encBits
  rw [listEvalOfFamily_utmGen]
  have hidx : ComputableInPolyTime (fun z : List Bool => z.idxOf true) encBits encUnary :=
    (idxOf encBool).comp (bitsToList.prod (const true))
  have hcond := unary_lt.comp (hidx.prod length_bits)
  have ht := (unary_pow k).comp (unary_add' length_bits (const 1))
  have hrun := computableInPolyTime_universalTMRunFor.comp
    (computableInPolyTime_decodeWitnessProgram.prod ht)
  have hpick := computableInPolyTime_utmPickOut.comp (length_bits.prod hrun)
  have hthen : ComputableInPolyTime (fun z : List Bool =>
      utmPickOut z.length (universalTMRunFor (decodeWitnessProgram z) ((z.length + 1) ^ k)))
      encBits encBits := by simpa only [Function.comp_def] using hpick
  have helse := (bitsReplicate false).comp (unary_add' length_bits (const 1))
  have heq : utmListGen k = fun z : List Bool =>
      if decide (z.idxOf true < z.length) = true then
        utmPickOut z.length (universalTMRunFor (decodeWitnessProgram z) ((z.length + 1) ^ k))
      else List.replicate (z.length + 1) false := by funext z; simp [utmListGen]
  rw [heq]; exact ite' hcond hthen helse

/-- Every length-`(n + 1)` string in `K^{m^k}[m - 2]` lies in the range of `utmGen k n`. -/
theorem mem_kTimeLang_subset_range_utmGen (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {x : BitString (n + 1)} (hx : List.ofFn x ∈ KTimeLang (fun m => m ^ k) (fun m => m - 2)) :
    x ∈ Set.range (utmGen k n) := by
  rw [mem_KTimeLang_iff, List.length_ofFn, timeBounded_le_natCast_iff] at hx
  obtain ⟨p, hp_len, hp_run⟩ := hx
  rw [List.length_ofFn, universalTM_runFor] at hp_run
  have hp_le : p.length ≤ n - 1 := by omega
  let zList : List Bool := List.replicate (n - 1 - p.length) false ++ [true] ++ p
  have hz_len : zList.length = n := by
    simp only [zList, List.length_append, List.length_replicate, List.length_singleton]; omega
  let z : BitString n := fun i => zList[i.val]'(by rw [hz_len]; exact i.isLt)
  have hz_ofFn : List.ofFn z = zList :=
    List.ext_getElem (by simp [hz_len]) fun i _ _ => by simp [z]
  refine ⟨z, funext fun i => ?_⟩
  have hidx : zList.idxOf true = n - 1 - p.length :=
    idxOf_replicate_false_append_true (n - 1 - p.length) p
  have hdec := decodeWitnessProgram_encode (n - 1 - p.length) p
  have hutm : utmListGen k zList = List.ofFn x := by
    dsimp only [utmListGen]
    rw [ite_eq_left_iff.mpr fun hnot => absurd (by omega) hnot, hz_len, hdec,
      Option.mem_def.mp hp_run]
    simp only [utmPickOut, Option.elim_some, List.length_ofFn, beq_self_eq_true, ↓reduceIte]
  simp only [utmGen, hz_ofFn, hutm, List.getElem_ofFn]

private theorem filterLength_mem_NPPoly {A : Language Bool}
    (hA : (A : Set (List Bool)) ∈ NPPoly encBits) (P : ℕ → Bool) :
    ({x : List Bool | P x.length = true ∧ x ∈ A} : Set (List Bool)) ∈ NPPoly encBits := by
  obtain ⟨D, hpoly, hD⟩ := mem_NPPoly_iff_isNondetCircuitLang.mp hA
  let D' : ∀ n, NondetCircuit n := fun n => if P n then D n else falseCircuit n
  have hpoly' : PolynomiallyBounded (fun n => (D' n).size) := by
    refine (hpoly.add (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1))).mono_of_le
      fun n => ?_
    dsimp only [D']; split_ifs
    · exact Nat.le_add_right _ _
    · exact (falseCircuit_size n).trans (Nat.le_add_left _ _)
  refine mem_NPPoly_iff_isNondetCircuitLang.mpr ⟨D', hpoly', fun x => ?_⟩
  change (P x.length = true ∧ x ∈ A) ↔ (D' x.length).accepts (fun i => x[i]) = true
  dsimp only [D']; cases P x.length
  · simp [falseCircuit_accepts_false]
  · simpa using hD x

/-- **Step A (`No`-side hardness)**: If `K^{n^k}[n - c]` (for `c ≥ 2`, `k ≥ 1`) is `No`-side
zero-error hard against `NP/poly`, then `utmGen k` is a uniform polynomial-time i.o. HSG and
i.o. super-polynomial demi-bit against `NP/poly`. -/
theorem exists_uniform_ioDemiBit_of_ktime_noSideHard {c k : ℕ} (hc : 2 ≤ c) (_hk : 1 ≤ k)
    (hHard : IsZeroErrorNoSideHard (KTimeLang (fun n => n ^ k) (fun n => n - c))) :
    IsUniformPolyTimeGenerator (utmGen k) ∧
      IsIOHSGAgainstNPPoly (utmGen k) ∧ IsIOSuperPolyDemiBit (utmGen k) := by
  let L : Language Bool := KTimeLang (fun n => n ^ k) (fun n => n - c)
  let LSet : Set (List Bool) := L
  have hIO : IsIOHSGAgainstNPPoly (utmGen k) := by
    by_contra hnot
    change ¬ (∀ A ∈ NPPoly encBits, ∀ d : ℕ, (∀ᶠ n in atTop, _) → _) at hnot
    push Not at hnot
    obtain ⟨A, hA, d, hdense, hmiss⟩ := hnot
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hmiss
    let N₂ := max N₁ 1
    let A' : Set (List Bool) := {x : List Bool | decide (N₂ + 1 ≤ x.length) = true ∧ x ∈ A}
    have hA' : A' ∈ NPPoly encBits := filterLength_mem_NPPoly hA _
    have hsub : A' ⊆ LSetᶜ := by
      intro x hx hxK
      obtain ⟨hx_len, hxA⟩ := hx
      rw [decide_eq_true_eq] at hx_len
      have hxK2 : x ∈ KTimeLang (fun m => m ^ k) (fun m => m - 2) :=
        kTimeLang_mono (fun m => Nat.sub_le_sub_left hc m) hxK
      let n := x.length - 1
      have hn_ge : N₂ ≤ n := by dsimp only [N₂]; omega
      let xBit : BitString (n + 1) := fun i => x[i.val]'(by omega)
      have hx_ofFn : List.ofFn xBit = x :=
        List.ext_getElem (by simp; omega) fun i _ _ => by simp only [List.getElem_ofFn]; rfl
      obtain ⟨z, hz⟩ := mem_kTimeLang_subset_range_utmGen k (by omega : 1 ≤ n) (by rwa [hx_ofFn])
      exact hN₁ n (le_trans (le_max_left _ _) hn_ge) z (by rw [hz, hx_ofFn]; exact hxA)
    have hdense' : ∀ᶠ m : ℕ in atTop,
        ((@Finset.filter (BitString m) (fun y => List.ofFn y ∈ A')
            (Classical.decPred _) Finset.univ).card : ℝ) ≥
          (2 : ℝ) ^ m / (((m : ℝ) + 1) ^ d) := by
      obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hdense
      refine eventually_atTop.mpr ⟨max (N₂ + 1) (N₃ + 1), fun m hm => ?_⟩
      have hm_n2 : N₂ + 1 ≤ m := (le_max_left _ _).trans hm
      have hm_n3 : N₃ + 1 ≤ m := (le_max_right _ _).trans hm
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hfilt : (@Finset.filter (BitString (n + 1)) (fun y => List.ofFn y ∈ A')
            (Classical.decPred _) Finset.univ) =
          @Finset.filter (BitString (n + 1)) (fun y => List.ofFn y ∈ A)
            (Classical.decPred _) Finset.univ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (decide (N₂ + 1 ≤ (List.ofFn y).length) = true ∧ List.ofFn y ∈ A) ↔
          List.ofFn y ∈ A
        simp [hm_n2]
      simpa only [hfilt] using hN₃ n (by omega)
    exact hHard ((isZeroErrorNoSideEasy_iff_exists_NPPoly L).mpr ⟨A', hA', hsub, d, hdense'⟩)
  exact ⟨isUniformPolyTimeGenerator_utmGen k, hIO,
    (isIOHSGAgainstNPPoly_succ_iff_isIOSuperPolyDemiBit (utmGen k)).mp hIO⟩

/-! ### Step B: Every-output-length uniform polynomial-time stretched HSG -/

/-- Total output length `N + stretchBlockCountHalf N` of `demiStretchHalfEval` at seed `N`. -/
def stretchOut (N : ℕ) : ℕ := N + stretchBlockCountHalf N

private theorem stretchOut_strictMono : StrictMono stretchOut :=
  strictMono_nat_of_lt_succ fun N => by
    have ⟨h1, _⟩ := stretchBlockCountHalf_step N; dsimp only [stretchOut]; omega

private theorem stretchOut_step_le (N : ℕ) : stretchOut (N + 1) ≤ stretchOut N + 2 := by
  have ⟨_, h2⟩ := stretchBlockCountHalf_step N; dsimp only [stretchOut]; omega

/-- Largest `N` with `stretchOut N ≤ M` (for `M ≥ 1`). -/
def baseN (M : ℕ) : ℕ :=
  Nat.find (⟨M + 1, by
    dsimp only [stretchOut]; have := stretchBlockCountHalf_pos (M + 1); omega⟩ :
    ∃ N : ℕ, M < stretchOut N) - 1

private theorem baseN_spec {M : ℕ} (_hM : 1 ≤ M) :
    stretchOut (baseN M) ≤ M ∧ M < stretchOut (baseN M + 1) := by
  classical
  set h : ∃ N : ℕ, M < stretchOut N :=
    ⟨M + 1, by dsimp only [stretchOut]; have := stretchBlockCountHalf_pos (M + 1); omega⟩
  set k := Nat.find h
  have hk_lt : M < stretchOut k := Nat.find_spec h
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0] at hk_lt
      have h0 : stretchOut 0 = 1 := by simp [stretchOut]
      omega
    · exact hkpos
  have hk_min := Nat.find_min h (Nat.sub_lt hk_pos Nat.one_pos)
  have hk_eq : k = baseN M + 1 := by change k = k - 1 + 1; omega
  exact ⟨Nat.le_of_not_lt hk_min, hk_eq ▸ hk_lt⟩

private theorem baseN_sq_add {n : ℕ} (hn : 1 ≤ n) : baseN (n * n + n) = n * n := by
  have hspec := baseN_spec (by omega : 1 ≤ n * n + n)
  have hout : stretchOut (n * n) = n * n + n := by
    simp [stretchOut, stretchBlockCountHalf_sq, max_eq_right hn]
  rcases lt_trichotomy (baseN (n * n + n)) (n * n) with hlt | heq | hgt
  · exact absurd (stretchOut_strictMono.monotone (Nat.succ_le_of_lt hlt))
      (not_le.mpr (hout ▸ hspec.2))
  · exact heq
  · have hlt_out : stretchOut (n * n) < stretchOut (baseN (n * n + n)) := stretchOut_strictMono hgt
    rw [hout] at hlt_out
    exact absurd hlt_out (not_lt.mpr hspec.1)

/-- Input seed length for the every-output-length stretched generator `stretchedGen`. -/
def stretchedInLen (M : ℕ) : ℕ :=
  if M = 0 then 0 else if M = stretchOut (baseN M) then baseN M else baseN M + 1

/-- The seed length `stretchedInLen M` never exceeds the output length `M`. -/
theorem stretchedInLen_le (M : ℕ) : stretchedInLen M ≤ M := by
  dsimp only [stretchedInLen]; split_ifs with h0 h1
  · omega
  · have h := (baseN_spec (by omega : 1 ≤ M)).1; unfold stretchOut at h; omega
  · have h := (baseN_spec (by omega : 1 ≤ M)).1
    have := stretchBlockCountHalf_pos (baseN M); unfold stretchOut at h; omega

/-- For `M ≥ 2`, `stretchedInLen M ≤ M - ⌊√M⌋ / 2`. -/
theorem stretchedInLen_le_sub_half_sqrt {M : ℕ} (hM : 2 ≤ M) :
    stretchedInLen M ≤ M - Nat.sqrt M / 2 := by
  have hspec := baseN_spec (by omega : 1 ≤ M)
  have hstep := stretchOut_step_le (baseN M)
  have hN_pos : 1 ≤ baseN M := by
    by_contra hlt; have h0 : baseN M = 0 := by omega
    have h1 := hspec.2; rw [h0] at h1
    simp only [stretchOut, zero_add, stretchBlockCountHalf_one] at h1; omega
  have hM_sub : M - stretchedInLen M = stretchBlockCountHalf (baseN M) := by
    dsimp only [stretchedInLen]; rw [ite_eq_right_iff.mpr (by omega)]
    unfold stretchOut at hspec hstep; split_ifs with h1
    · unfold stretchOut at h1; omega
    · have : stretchOut (baseN M) ≠ M := fun heq => h1 heq.symm
      unfold stretchOut at this; omega
  have hle_in := stretchedInLen_le M
  have hblk_le := stretchBlockCountHalf_le_self hN_pos
  have hsq_ge := stretchBlockCountHalf_sq_ge (baseN M)
  have hM_le_4 : M ≤ 4 * baseN M := by unfold stretchOut at hspec hstep; omega
  have hM_lt_sq : M < (2 * stretchBlockCountHalf (baseN M) + 1) ^ 2 := by
    have hpos := stretchBlockCountHalf_pos (baseN M); nlinarith
  have hsqrt_le : Nat.sqrt M ≤ 2 * stretchBlockCountHalf (baseN M) :=
    Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hM_lt_sq)
  omega

/-- First uniform polytime branch of `stretchedGen`: `demiStretchHalfEval b`. -/
def stretchedGenList0 (b : ∀ n, BitString n → BitString (n + 1)) (z : List Bool) : List Bool :=
  listEvalOfFamily (demiStretchHalfEval b) z

/-- Second uniform polytime branch of `stretchedGen`. -/
def stretchedGenList1 (b : ∀ n, BitString n → BitString (n + 1)) (z : List Bool) : List Bool :=
  if z.length == 0 then []
  else listEvalOfFamily (demiStretchHalfEval b) (z.drop 1) ++ z.take 1

private theorem computableInPolyTime_stretchedGenList0
    {b : ∀ n, BitString n → BitString (n + 1)} (hb : IsUniformPolyTimeGenerator b) :
    ComputableInPolyTime (stretchedGenList0 b) encBits encBits :=
  isUniformPolyTimeGenerator_demiStretchHalfEval hb

private theorem computableInPolyTime_stretchedGenList1
    {b : ∀ n, BitString n → BitString (n + 1)} (hb : IsUniformPolyTimeGenerator b) :
    ComputableInPolyTime (stretchedGenList1 b) encBits encBits := by
  have h0 := isUniformPolyTimeGenerator_demiStretchHalfEval hb
  have hbody :=
    bitsAppend (h0.comp (bitsDropWithInput id' (const 1))) (bitsTakeWithInput id' (const 1))
  unfold stretchedGenList1; exact ite' (unary_beq length_bits (const 0)) (const []) hbody

/-- Every-output-length stretched generator `BitString (stretchedInLen M) → BitString M`. -/
def stretchedGen (b : ∀ n, BitString n → BitString (n + 1)) (M : ℕ)
    (x : BitString (stretchedInLen M)) : BitString M :=
  if h0 : M = 0 then fun i => Fin.elim0 (Fin.cast h0 i)
  else if h1 : M = stretchOut (baseN M) then
    have hIn : stretchedInLen M = baseN M := by
      dsimp only [stretchedInLen]
      rw [ite_eq_right_iff.mpr (fun h => absurd h h0), ite_eq_left_iff.mpr (fun h => absurd h1 h)]
    fun i => demiStretchHalfEval b (baseN M) (x ∘ Fin.cast hIn.symm) (Fin.cast h1 i)
  else
    have hIn : stretchedInLen M = baseN M + 1 := by
      dsimp only [stretchedInLen]
      rw [ite_eq_right_iff.mpr (fun h => absurd h h0), ite_eq_right_iff.mpr (fun h => absurd h h1)]
    have hOut : stretchOut (baseN M) + 1 = M := by
      have := baseN_spec (by omega : 1 ≤ M); have := stretchOut_step_le (baseN M); omega
    let x' : BitString (baseN M + 1) := x ∘ Fin.cast hIn.symm
    Fin.append (demiStretchHalfEval b (baseN M) (fun j => x' j.succ)) (fun _ : Fin 1 => x' 0) ∘
      Fin.cast hOut.symm

private theorem ofFn_stretchedGen_eq (b : ∀ n, BitString n → BitString (n + 1)) {M : ℕ}
    (hM : 1 ≤ M) (x : BitString (stretchedInLen M)) :
    List.ofFn (stretchedGen b M x) =
      if M = stretchOut (baseN M) then stretchedGenList0 b (List.ofFn x)
      else stretchedGenList1 b (List.ofFn x) := by
  have h0 : M ≠ 0 := by omega
  by_cases h1 : M = stretchOut (baseN M)
  · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h)]
    have hIn : stretchedInLen M = baseN M := by
      dsimp only [stretchedInLen]
      rw [ite_eq_right_iff.mpr (fun h => absurd h h0), ite_eq_left_iff.mpr (fun h => absurd h1 h)]
    have hgen : stretchedGen b M x =
        fun i => demiStretchHalfEval b (baseN M) (x ∘ Fin.cast hIn.symm) (Fin.cast h1 i) := by
      funext i; dsimp only [stretchedGen]; split_ifs <;> first | contradiction | rfl
    have hcast : List.ofFn x = List.ofFn (x ∘ Fin.cast hIn.symm) :=
      List.ext_getElem (by simp [hIn]) fun i _ _ => by simp
    rw [hgen, stretchedGenList0, hcast, listEvalOfFamily_ofFn]
    refine List.ext_getElem (by simp only [List.length_ofFn]; exact h1) fun i hi _ => ?_
    simp only [List.getElem_ofFn]; rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
    have hIn : stretchedInLen M = baseN M + 1 := by
      dsimp only [stretchedInLen]
      rw [ite_eq_right_iff.mpr (fun h => absurd h h0), ite_eq_right_iff.mpr (fun h => absurd h h1)]
    have hOut : stretchOut (baseN M) + 1 = M := by
      have := baseN_spec hM; have := stretchOut_step_le (baseN M); omega
    let x' : BitString (baseN M + 1) := x ∘ Fin.cast hIn.symm
    have hgen : stretchedGen b M x =
        Fin.append (demiStretchHalfEval b (baseN M) (fun j => x' j.succ))
          (fun _ : Fin 1 => x' 0) ∘ Fin.cast hOut.symm := by
      funext i; dsimp only [stretchedGen]; split_ifs <;> first | contradiction | rfl
    have hofFn_cast : List.ofFn (stretchedGen b M x) =
        List.ofFn (Fin.append (demiStretchHalfEval b (baseN M) (fun j => x' j.succ))
          (fun _ : Fin 1 => x' 0)) := by
      rw [hgen]
      refine List.ext_getElem (by simp only [List.length_ofFn]; exact hOut.symm) fun i hi _ => ?_
      simp only [List.getElem_ofFn, Function.comp_apply]; rfl
    have hlhs : List.ofFn (stretchedGen b M x) =
        List.ofFn (demiStretchHalfEval b (baseN M) (fun j => x' j.succ)) ++
          List.ofFn (fun _ : Fin 1 => x' 0) := by rw [hofFn_cast, ← List.ofFn_fin_append]
    have hdrop : (List.ofFn x).drop 1 = List.ofFn (fun j : Fin (baseN M) => x' j.succ) :=
      List.ext_getElem (by simp [hIn]) fun j _ _ => by simp [x', Fin.succ]
    have htake : (List.ofFn x).take 1 = List.ofFn (fun _ : Fin 1 => x' 0) := by
      refine List.ext_getElem (by simp [hIn]) fun j hj _ => ?_
      have hj0 : j = 0 := by simp only [List.length_take, List.length_ofFn, hIn] at hj; omega
      subst hj0; simp only [List.getElem_take, List.getElem_ofFn, x', Function.comp_apply]
      congr 1
    dsimp only [stretchedGenList1]
    rw [ite_eq_right_iff.mpr (by simp [hIn]), hdrop, listEvalOfFamily_ofFn, htake, hlhs]

/-- **Step B (`No`-side hardness)**: From a uniform polytime i.o. super-polynomial demi-bit `b`,
`stretchedGen b` is an every-output-length i.o. HSG against `NP/poly`. -/
theorem exists_everyLength_stretched_ioHSG
    {b : ∀ n, BitString n → BitString (n + 1)}
    (hb : IsUniformPolyTimeGenerator b) (hb_sp : IsIOSuperPolyDemiBit b) :
    IsIOSuperPolyDemiBitGen (stretchedGen b) ∧ IsIOHSGAgainstNPPolyGen (stretchedGen b) := by
  have hsp : IsIOSuperPolyDemiBitGen (stretchedGen b) := by
    intro k
    obtain ⟨C, d, hb_le⟩ := polynomiallyBounded_iff_le.mp
      (polynomiallyBounded_complexity_of_isUniformPolyTimeGenerator hb)
    let K := 2 * k + C + d + 5; have hb_K := frequently_atTop.mp (hb_sp K)
    rw [frequently_atTop]; intro M₀
    obtain ⟨n, hn_ge, hn_not⟩ := hb_K (max M₀ 1); have hn1 : 1 ≤ n := (le_max_right _ _).trans hn_ge
    let M := n * n + n
    refine ⟨M, le_trans (le_max_left _ _) (le_trans hn_ge (by dsimp [M]; nlinarith)),
      fun s hs hbr => ?_⟩
    have hbase : baseN M = n * n := baseN_sq_add hn1
    have hout : M = stretchOut (baseN M) := by
      rw [hbase]; unfold stretchOut; rw [stretchBlockCountHalf_sq, max_eq_right hn1]
    have hM0 : M ≠ 0 := by omega
    have hIn : stretchedInLen M = n * n := by
      dsimp only [stretchedInLen]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hM0),
        ite_eq_left_iff.mpr (fun h => absurd hout h), hbase]
    have hcast_eq : ∀ x : BitString (n * n),
        List.ofFn (stretchedGen b M (x ∘ Fin.cast hIn)) =
          List.ofFn (demiStretchEvalGen b n (n * n) x) := by
      intro x
      have h1 := ofFn_stretchedGen_eq b (by omega : 1 ≤ M) (x ∘ Fin.cast hIn)
      rw [ite_eq_left_iff.mpr (fun h => absurd hout h), stretchedGenList0] at h1
      have hof : List.ofFn (x ∘ Fin.cast hIn) = List.ofFn x :=
        List.ext_getElem (by simp [hIn]) fun i _ _ => by simp
      rw [h1, hof, listEvalOfFamily_ofFn, ← demiStretchHalf_eq b (n * n) x]
      have hm : stretchBlockCount (1 / 2 : ℝ) (n * n) = n := by
        rw [stretchBlockCount_half]; change stretchBlockCountHalf (n * n) = n
        rw [stretchBlockCountHalf_sq, max_eq_right hn1]
      have aux : ∀ {m : ℕ}, m = n → ∀ (y : BitString (n * n)),
          List.ofFn (demiStretchEvalGen b m (n * n) y) =
            List.ofFn (demiStretchEvalGen b n (n * n) y) := by rintro m rfl _; rfl
      exact aux hm x
    obtain ⟨hs_pos, D, hD_size, hD_acc, hD_zero⟩ := hbr
    let D' : NondetCircuit (n * n + n) := castNondetCircuit (rfl : M = n * n + n) D
    have hbr_gen : BreaksDemi (demiStretchEvalGen b n (n * n)) s := by
      refine ⟨hs_pos, D', by simpa [D', castNondetCircuit_size] using hD_size, ?_, ?_⟩
      · convert hD_acc using 1
        exact uniformProb_congr fun y =>
          (castNondetCircuit_accepts_eq (rfl : M = n * n + n) D y).symm
      · rw [uniformProb_eq_zero_iff] at hD_zero ⊢; intro x
        have hx0 := hD_zero (x ∘ Fin.cast hIn)
        have hlen : stretchedGen b M (x ∘ Fin.cast hIn) =
            demiStretchEvalGen b n (n * n) x ∘ Fin.cast (rfl : M = n * n + n) := by
          funext i; have hi : i.val < n * n + n := i.isLt
          have hget := congrArg (fun l : List Bool => l[i.val]?) (hcast_eq x)
          simp only [List.getElem?_ofFn, i.isLt, hi, ↓reduceDIte, Option.some.injEq] at hget
          exact hget
        rw [hlen] at hx0; exact hx0
    have hbr_n := breaksDemi_of_breaksDemi_demiStretchEval b hn1 hbr_gen
    rw [Nat.mul_div_cancel n hn1] at hbr_n
    let s' := n * s + n * n + n * complexity interpretation (b n) + 3
    have hs_le : s ≤ (n + 2) ^ (2 * k) :=
      hs.trans ((Nat.pow_le_pow_left (by dsimp [M]; nlinarith : M + 1 ≤ (n + 2) ^ 2) k).trans
        (by rw [← pow_mul]))
    have hC_le : C ≤ (n + 2) ^ C := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) C)
    have hcomp_le : complexity interpretation (b n) ≤ (n + 2) ^ (C + d) := (hb_le n).trans
      ((Nat.mul_le_mul hC_le (Nat.pow_le_pow_left (by omega) d)).trans_eq (pow_add _ _ _).symm)
    have h1 := (Nat.mul_le_mul (by omega : n ≤ n + 2) hs_le).trans_eq
      (pow_succ' (n + 2) (2 * k)).symm
    have h3 := (Nat.mul_le_mul (by omega : n ≤ n + 2) hcomp_le).trans_eq
      (pow_succ' (n + 2) (C + d)).symm
    have h4 : 4 ≤ (n + 2) ^ 2 := by nlinarith
    have hs'_le : s' ≤ (n + 2) ^ K := by
      have hp1 : n * s ≤ (n + 2) ^ (K - 2) :=
        h1.trans (Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega))
      have hp2 : n * n ≤ (n + 2) ^ (K - 2) := (by nlinarith : n * n ≤ (n + 2) ^ 2).trans
        (Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega))
      have hp3 : n * complexity interpretation (b n) ≤ (n + 2) ^ (K - 2) :=
        h3.trans (Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega))
      have hp4 : 3 ≤ (n + 2) ^ (K - 2) :=
        (by omega : 3 ≤ 4).trans (h4.trans (Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega)))
      have hK : 2 + (K - 2) = K := by dsimp [K]; omega
      calc s' ≤ (n + 2) ^ (K - 2) + (n + 2) ^ (K - 2) +
            (n + 2) ^ (K - 2) + (n + 2) ^ (K - 2) :=
          add_le_add (add_le_add (add_le_add hp1 hp2) hp3) hp4
        _ = 4 * (n + 2) ^ (K - 2) := by ring
        _ ≤ (n + 2) ^ 2 * (n + 2) ^ (K - 2) := Nat.mul_le_mul_right _ h4
        _ = (n + 2) ^ K := by rw [← pow_add, hK]
    exact hn_not s' (by simpa [add_assoc] using hs'_le) hbr_n
  exact ⟨hsp, isIOHSG_of_isIODemiBit (eventually_ge_atTop 1) hsp⟩

/-! ### Steps C and D: `K^t[n - o(n)]` hardness and sharp repair of Theorem 28 -/

/-- **Step C**: An every-output-length uniform polytime i.o. HSG of the form `stretchedGen b`
makes `K^{m^r}[m - ⌊√m / 4⌋]` `No`-side zero-error hard against `NP/poly` for all `r ≥ r₀`. -/
theorem ktime_noSideHard_of_everyLength_ioHSG
    {b : ∀ n, BitString n → BitString (n + 1)}
    (hb : IsUniformPolyTimeGenerator b) (hb_io : IsIOHSGAgainstNPPolyGen (stretchedGen b)) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀,
      IsZeroErrorNoSideHard (KTimeLang (fun m => m ^ r) (fun m => m - Nat.sqrt m / 4)) := by
  obtain ⟨p₀, c₀, -, _, hp₀⟩ :=
    exists_timeBounded_of_computableInPolyTime (computableInPolyTime_stretchedGenList0 hb)
  obtain ⟨p₁, c₁, -, _, hp₁⟩ :=
    exists_timeBounded_of_computableInPolyTime (computableInPolyTime_stretchedGenList1 hb)
  obtain ⟨r₀, _, hpoly⟩ := poly_eval_pair_le_pow p₀ p₁
  let cG := max c₀ c₁
  refine ⟨r₀, fun r hr hEasy => ?_⟩
  obtain ⟨A, hA, hsub, d, hdense⟩ := (isZeroErrorNoSideEasy_iff_exists_NPPoly _).mp hEasy
  obtain ⟨M, hM_ge, z, hzA⟩ := frequently_atTop.mp (hb_io A hA d hdense) (max 2 ((4 * cG + 8) ^ 2))
  have hM2 : 2 ≤ M := (le_max_left _ _).trans hM_ge
  have hM_sq : (4 * cG + 8) ^ 2 ≤ M := (le_max_right _ _).trans hM_ge
  have hsqrt_ge : 4 * cG + 8 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by simpa [sq] using hM_sq)
  have hsqrt_le := Nat.sqrt_le_self M; have hsub_in := stretchedInLen_le_sub_half_sqrt hM2
  have hgap : stretchedInLen M + cG ≤ M - Nat.sqrt M / 4 := by
    have hdiv : cG + Nat.sqrt M / 4 ≤ Nat.sqrt M / 2 := by omega
    omega
  have hmemK : List.ofFn (stretchedGen b M z) ∈
      KTimeLang (fun m => m ^ r) (fun m => m - Nat.sqrt m / 4) := by
    rw [mem_KTimeLang_iff, List.length_ofFn]
    have hof := ofFn_stretchedGen_eq b (by omega : 1 ≤ M) z
    have hrun_b (G : List Bool → List Bool) (p : Polynomial ℕ) (c : ℕ) (hc : c ≤ cG)
        (hof' : List.ofFn (stretchedGen b M z) = G (List.ofFn z))
        (hp : ∀ {t : ℕ → ℕ} (a : List Bool), p.eval (encBits a).length ≤ t (G a).length →
          timeBounded t (G a) ≤ ((encBits a).length + c : ℕ))
        (hdom : p.eval (stretchedInLen M) ≤ M ^ r) :
        timeBounded (fun m => m ^ r) (List.ofFn (stretchedGen b M z)) ≤
          ((M - Nat.sqrt M / 4 : ℕ) : ℕ∞) := by
      have hlen : (G (List.ofFn z)).length = M := by rw [← hof', List.length_ofFn]
      have htb := hp (t := fun m => m ^ r) (List.ofFn z) (by simpa [encBits_apply, hlen] using hdom)
      rw [← hof', encBits_apply, List.length_ofFn] at htb
      exact htb.trans (ENat.natCast_le_natCast.mpr (by omega))
    by_cases hcase : M = stretchOut (baseN M)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcase h)] at hof
      exact hrun_b (stretchedGenList0 b) p₀ c₀ (le_max_left _ _) hof hp₀
        (hpoly hr hM2 (stretchedInLen_le M)).1
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcase)] at hof
      exact hrun_b (stretchedGenList1 b) p₁ c₁ (le_max_right _ _) hof hp₁
        (hpoly hr hM2 (stretchedInLen_le M)).2
  exact hsub hzA hmemK

private theorem isZeroErrorNoSideHard_mono_eventually {L₁ L₂ : Language Bool}
    (hev : ∀ᶠ n : ℕ in atTop, ∀ x : BitString n, List.ofFn x ∈ L₁ → List.ofFn x ∈ L₂)
    (hHard : IsZeroErrorNoSideHard L₁) : IsZeroErrorNoSideHard L₂ := by
  classical
  rintro ⟨M, c, hSound, hdense⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let verNo' : (List Bool × List Bool) × List Bool → Bool := fun q =>
    decide (N₀ ≤ q.1.2.length) && M.verNo q
  have hverNo' : ComputableInPolyTime verNo'
      (encPair (encPair encBits encBits) encBits) encBool :=
    bool_and.comp ((unary_le.comp ((const N₀).prod (length_bits_comp
      ((snd encBits encBits).comp (fst (encPair encBits encBits) encBits))))).prod M.verNo_poly)
  let M' : ZeroErrorNPPolyMachine :=
    { adv := M.adv, adv_poly := M.adv_poly, witnessPoly := M.witnessPoly,
      verYes := fun _ => false, verNo := verNo', verYes_poly := const false,
      verNo_poly := hverNo', disjoint := fun _ _ _ _ _ hpair => Bool.false_ne_true hpair.1 }
  refine hHard ⟨M', c, fun x => ⟨fun ⟨_, _, hw⟩ => Bool.false_ne_true.elim hw, ?_⟩, ?_⟩
  · rintro ⟨w, hw_len, hNo⟩ hxL₁
    simp only [M', verNo', Bool.and_eq_true, decide_eq_true_eq] at hNo
    let xBit : BitString x.length := fun i => x[i]
    have hx_ofFn : List.ofFn xBit = x := List.ofFn_getElem
    exact (hSound x).2 ⟨w, hw_len, hNo.2⟩ (hx_ofFn ▸ hN₀ x.length hNo.1 xBit (hx_ofFn.symm ▸ hxL₁))
  · obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hdense
    refine eventually_atTop.mpr ⟨max N₀ N₁, fun n hn => ?_⟩
    have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
    have hfilt : (@Finset.filter (BitString n) (fun x => M'.answersNo (List.ofFn x))
          (Classical.decPred _) Finset.univ) =
        @Finset.filter (BitString n) (fun x => M.answersNo (List.ofFn x))
          (Classical.decPred _) Finset.univ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ZeroErrorNPPolyMachine.answersNo, M', verNo', List.length_ofFn, decide_eq_true_eq,
        Bool.and_eq_true]
      exact ⟨fun ⟨w, hw, _, h⟩ => ⟨w, hw, h⟩, fun ⟨w, hw, h⟩ => ⟨w, hw, hn0, h⟩⟩
    rw [hfilt]; exact hN₁ n ((le_max_right _ _).trans hn)

/-- Equivalence of both sides of the repaired Theorem 28 with the existence of a uniform
polynomial-time infinitely-often super-polynomial `1`-demi-bit. -/
theorem theorem28_sharp_repair_iff_ioDemiBit :
    ((∃ c ≥ 2, ∃ k ≥ 1,
        IsZeroErrorNoSideHard (KTimeLang (fun n => n ^ k) (fun n => n - c))) ↔
      (∃ b : ∀ n, BitString n → BitString (n + 1),
        IsUniformPolyTimeGenerator b ∧ IsIOSuperPolyDemiBit b)) ∧
    ((∃ f : ℕ → ℕ,
        Tendsto (fun n => (f n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
        Tendsto f atTop atTop ∧
        ∃ k₀ : ℕ, ∀ k ≥ k₀,
          IsZeroErrorNoSideHard (KTimeLang (fun n => n ^ k) (fun n => n - f n))) ↔
      (∃ b : ∀ n, BitString n → BitString (n + 1),
        IsUniformPolyTimeGenerator b ∧ IsIOSuperPolyDemiBit b)) := by
  have hlhs : (∃ c ≥ 2, ∃ k ≥ 1,
      IsZeroErrorNoSideHard (KTimeLang (fun n => n ^ k) (fun n => n - c))) →
      ∃ b : ∀ n, BitString n → BitString (n + 1),
        IsUniformPolyTimeGenerator b ∧ IsIOSuperPolyDemiBit b := by
    rintro ⟨c, hc, k, hk, hHard⟩
    obtain ⟨hb, _, hb_sp⟩ := exists_uniform_ioDemiBit_of_ktime_noSideHard hc hk hHard
    exact ⟨utmGen k, hb, hb_sp⟩
  have hdemi_rhs : (∃ b : ∀ n, BitString n → BitString (n + 1),
      IsUniformPolyTimeGenerator b ∧ IsIOSuperPolyDemiBit b) →
      ∃ f : ℕ → ℕ, Tendsto (fun n => (f n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
        Tendsto f atTop atTop ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
          IsZeroErrorNoSideHard (KTimeLang (fun n => n ^ k) (fun n => n - f n)) := by
    rintro ⟨b, hb, hb_sp⟩
    obtain ⟨_, hIO⟩ := exists_everyLength_stretched_ioHSG hb hb_sp
    obtain ⟨r₀, hr₀⟩ := ktime_noSideHard_of_everyLength_ioHSG hb hIO
    refine ⟨fun n => Nat.sqrt n / 4, tendsto_sqrt_div_nat 4 (by omega), ?_, r₀, hr₀⟩
    rw [tendsto_atTop_atTop]; intro B
    refine ⟨(4 * B + 4) ^ 2, fun n hn => ?_⟩
    have hsq : 4 * B + 4 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hn); omega
  have hrhs_lhs : (∃ f : ℕ → ℕ,
      Tendsto (fun n => (f n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧ Tendsto f atTop atTop ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        IsZeroErrorNoSideHard (KTimeLang (fun n => n ^ k) (fun n => n - f n))) →
      ∃ c ≥ 2, ∃ k ≥ 1,
        IsZeroErrorNoSideHard (KTimeLang (fun n => n ^ k) (fun n => n - c)) := by
    rintro ⟨f, _, hf_top, k₀, hk₀⟩
    refine ⟨2, le_rfl, max k₀ 1, le_max_right _ _, ?_⟩
    have hf2 : ∀ᶠ n : ℕ in atTop, 2 ≤ f n := eventually_atTop.mpr (tendsto_atTop_atTop.mp hf_top 2)
    refine isZeroErrorNoSideHard_mono_eventually ?_ (hk₀ (max k₀ 1) (le_max_left _ _))
    filter_upwards [hf2] with n hn x hx
    rw [mem_KTimeLang_iff, List.length_ofFn] at hx ⊢
    exact le_trans hx (ENat.natCast_le_natCast.mpr (by omega))
  exact ⟨⟨hlhs, fun h => hrhs_lhs (hdemi_rhs h)⟩, ⟨fun h => hlhs (hrhs_lhs h), hdemi_rhs⟩⟩

/-- **Sharp repair of Theorem 28**: `K^{n^k}[n - c]` (for some `c ≥ 2`, `k ≥ 1`) is `No`-side
zero-error average-case hard against `NP/poly` iff there exists an unbounded sublinear `f = o(n)`
such that `K^{n^k}[n - f(n)]` is `No`-side zero-error average-case hard against `NP/poly` for all
sufficiently large `k`. -/
theorem theorem28_sharp_repair :
    (∃ c ≥ 2, ∃ k ≥ 1,
      IsZeroErrorNoSideHard (KTimeLang (fun n => n ^ k) (fun n => n - c))) ↔
    (∃ f : ℕ → ℕ,
      Tendsto (fun n => (f n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
      Tendsto f atTop atTop ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        IsZeroErrorNoSideHard (KTimeLang (fun n => n ^ k) (fun n => n - f n))) :=
  theorem28_sharp_repair_iff_ioDemiBit.1.trans theorem28_sharp_repair_iff_ioDemiBit.2.symm

/-- Universal-constant and `K^{poly}`-RHS corollary of `theorem28_sharp_repair`: `K^{n^k}[n - c]`
is `No`-side hard for every constant `c` and all sufficiently large `k` iff there exists an
unbounded sublinear `f = o(n)` making `K^{n^k}[n - f(n)]` `No`-side hard for all sufficiently large
`k`; moreover, this implies `No`-side hardness of `K^{poly}[n - f(n)]` and `K^{poly}[n - c]`. -/
theorem theorem28_sharp_repair_forall_const :
    ((∃ k₀ : ℕ, ∀ c : ℕ, ∀ k ≥ k₀,
        IsZeroErrorNoSideHard (KTimeLang (fun n => n ^ k) (fun n => n - c))) ↔
      (∃ f : ℕ → ℕ,
        Tendsto (fun n => (f n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
        Tendsto f atTop atTop ∧
        ∃ k₀ : ℕ, ∀ k ≥ k₀,
          IsZeroErrorNoSideHard (KTimeLang (fun n => n ^ k) (fun n => n - f n)))) ∧
    ((∃ f : ℕ → ℕ,
        Tendsto (fun n => (f n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
        Tendsto f atTop atTop ∧
        ∃ k₀ : ℕ, ∀ k ≥ k₀,
          IsZeroErrorNoSideHard (KTimeLang (fun n => n ^ k) (fun n => n - f n))) →
      ∃ f : ℕ → ℕ,
        Tendsto (fun n => (f n : ℝ) / (n : ℝ)) atTop (nhds 0) ∧
        Tendsto f atTop atTop ∧
        IsZeroErrorNoSideHard (KPolyLang (fun n => n - f n)) ∧
        ∀ c : ℕ, IsZeroErrorNoSideHard (KPolyLang (fun n => n - c))) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨k₀, hk₀⟩
    exact theorem28_sharp_repair.mp ⟨2, le_rfl, max k₀ 1, le_max_right _ _,
      hk₀ 2 (max k₀ 1) (le_max_left _ _)⟩
  · rintro ⟨f, _, hftop, k₀, hk₀⟩
    refine ⟨k₀, fun c k hk => ?_⟩
    have hcf : ∀ᶠ n : ℕ in atTop, c ≤ f n :=
      eventually_atTop.mpr (tendsto_atTop_atTop.mp hftop c)
    refine isZeroErrorNoSideHard_mono_eventually ?_ (hk₀ k hk)
    filter_upwards [hcf] with n hn x hx
    rw [mem_KTimeLang_iff, List.length_ofFn] at hx ⊢
    exact le_trans hx (ENat.natCast_le_natCast.mpr (by omega))
  · rintro ⟨f, hf0, hftop, k₀, hk₀⟩
    refine ⟨f, hf0, hftop,
      isZeroErrorNoSideHard_mono
        (fun x hx => mem_KPolyLang_iff.mpr ⟨k₀, hx⟩) (hk₀ k₀ le_rfl),
      fun c => ?_⟩
    have hcf : ∀ᶠ n : ℕ in atTop, c ≤ f n :=
      eventually_atTop.mpr (tendsto_atTop_atTop.mp hftop c)
    refine isZeroErrorNoSideHard_mono_eventually ?_ (hk₀ k₀ le_rfl)
    filter_upwards [hcf] with n hn x hx
    rw [mem_KPolyLang_iff]
    refine ⟨k₀, ?_⟩
    rw [mem_KTimeLang_iff, List.length_ofFn] at hx ⊢
    exact le_trans hx (ENat.natCast_le_natCast.mpr (by omega))

end Papers.lipics_itcs_2024_95


