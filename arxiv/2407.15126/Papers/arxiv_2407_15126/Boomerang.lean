module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqin Xie, Li Yang, "Quantum Truncated
   Differential and Boomerang Attack", arXiv:2407.15126, https://arxiv.org/abs/2407.15126.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2407_15126.Defs
public import Papers.arxiv_2407_15126.TruncatedDifferential

import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Boomerang Attack: Distinguisher, Algorithm 3, and Complexity

This module formalizes Section 4 of Huiqin Xie and Li Yang,
*Quantum Truncated Differential and Boomerang Attack* (`arXiv:2407.15126`):

* Boomerang right quadruples (`main.tex:449-451`), the middle-state cancellation identity under
  coordinate coverage `Δy.support ⊆ ∇y.support`, a concrete `n = 1` counterexample showing that
  coordinate coverage is necessary when `∇y` leaves a bit predicted by `Δy` unpredicted, and the
  random-permutation baseline probability `2^{-d}` (`main.tex:451`).
* **Algorithm 3** (`main.tex:455-478`): iterating `t₁ = 1, …, r` (`t₂ = r - t₁`), running
  Algorithm 2 on `Enc^{t₁}` and `(Enc^{t₂})⁻¹`, and returning the first boomerang distinguisher
  `{(a₁, b₁), (a₂, b₂), t₁, t₂}`.
* Soundness theorems for both a single split (`alg3_split_soundness`, probability
  `> 1 - 2 n e^{-n}`) and the full `r`-round loop (`alg3_soundness`, probability
  `> 1 - 2 r n e^{-n}`), proving that for more than a `1 - 2/τ` proportion of keys `k ∈ 𝔽₂^m`,
  both differentials have probability `> σ` and the boomerang quadruple probability
  `(p₁(k) p₂(k))^2` exceeds `σ^4` (`main.tex:477-478`).
* Complexity formulas for Algorithm 3 (`main.tex:480-489`): universal quantum gate count
  `r q (4 n^2 + (4 m + 2) n + |Enc^r|_Q)` and qubit count `m + n + 1`.

## Main definitions

* `Papers.arxiv_2407_15126.IsRightQuadruple`: right quadruple `(P, P', Q, Q')` for a boomerang
  distinguisher (`main.tex:449`).
* `Papers.arxiv_2407_15126.BoomerangDistinguisher`: output record `{(a₁, b₁), (a₂, b₂), t₁, t₂}`
  of Algorithm 3 (`main.tex:471`).
* `Papers.arxiv_2407_15126.alg3SplitPMF`, `Papers.arxiv_2407_15126.alg3LoopPMF`,
  `Papers.arxiv_2407_15126.alg3PMF`: Algorithm 3 output distributions (`main.tex:455-475`).
* `Papers.arxiv_2407_15126.alg3GateCount`, `Papers.arxiv_2407_15126.alg3QubitCount`: quantum
  complexity of Algorithm 3 (`main.tex:480-489`).

## Main results

* `Papers.arxiv_2407_15126.boomerang_middle_cancellation`: XOR cancellation yielding
  `E₁(Q) ⊕ E₁(Q') ~ Δ̄y` when `Δ̄y.support ⊆ ∇̄y.support`.
* `Papers.arxiv_2407_15126.boomerang_middle_cancellation_counterexample`: concrete `n = 1`
  witness showing `Δ̄y.support ⊆ ∇̄y.support` cannot be omitted in `main.tex:451`.
* `Papers.arxiv_2407_15126.boomerang_random_perm_prob`: matching probability `2^{-d}` for a
  random permutation (`main.tex:451`).
* `Papers.arxiv_2407_15126.alg3_split_soundness`, `Papers.arxiv_2407_15126.alg3_soundness`:
  overwhelming-probability key-proportion (`> 1 - 2/τ`) and quadruple-probability (`> σ^4`)
  guarantees for Algorithm 3 (`main.tex:477-478`).
* `Papers.arxiv_2407_15126.alg3GateCount_eq`, `Papers.arxiv_2407_15126.alg3QubitCount_eq`:
  closed-form gate and qubit counts (`main.tex:482-489`).
-/

public section

namespace Papers.arxiv_2407_15126

open Cslib Cslib.BitString Cslib.Probability Finset

/-! ### Right Quadruples and Middle-State Cancellation (`main.tex:449-453`) -/

/-- A plaintext quadruple `(P, P', Q, Q')` is a *right quadruple* for a decomposed cipher
`Enc = E₂ ∘ E₁` with upper truncated differential `(Δx, Δy)` of `E₁` and lower truncated
differential `(Γx, Γy)` of `E₂⁻¹` (`main.tex:449`). -/
def IsRightQuadruple {n : ℕ} (E₁ E₂ : BitString n → BitString n)
    (Δx Δy Γx Γy : TruncatedDiff n) (P P' Q Q' : BitString n) : Prop :=
  Δx.Agrees (P + P') ∧
  Δy.Agrees (E₁ P + E₁ P') ∧
  Δx.Agrees (Q + Q') ∧
  Δy.Agrees (E₁ Q + E₁ Q') ∧
  Γx.Agrees (E₂ (E₁ P) + E₂ (E₁ Q)) ∧
  Γy.Agrees (E₁ P + E₁ Q) ∧
  Γx.Agrees (E₂ (E₁ P') + E₂ (E₁ Q')) ∧
  Γy.Agrees (E₁ P' + E₁ Q')

/-- Characterization of `IsRightQuadruple`. -/
theorem isRightQuadruple_iff {n : ℕ} {E₁ E₂ : BitString n → BitString n}
    {Δx Δy Γx Γy : TruncatedDiff n} {P P' Q Q' : BitString n} :
    IsRightQuadruple E₁ E₂ Δx Δy Γx Γy P P' Q Q' ↔
      Δx.Agrees (P + P') ∧
      Δy.Agrees (E₁ P + E₁ P') ∧
      Δx.Agrees (Q + Q') ∧
      Δy.Agrees (E₁ Q + E₁ Q') ∧
      Γx.Agrees (E₂ (E₁ P) + E₂ (E₁ Q)) ∧
      Γy.Agrees (E₁ P + E₁ Q) ∧
      Γx.Agrees (E₂ (E₁ P') + E₂ (E₁ Q')) ∧
      Γy.Agrees (E₁ P' + E₁ Q') := by
  rfl

/-- Middle-state XOR cancellation (`main.tex:451`): if `(P, P')` matches `Δy` after `E₁`, both
`(P, Q)` and `(P', Q')` match `Γy` after `E₁`, and every coordinate predicted by `Δy` is also
predicted by `Γy` (`Δy.support ⊆ Γy.support`, which holds automatically when `Γy` is complete),
then `E₁(Q) ⊕ E₁(Q')` automatically matches `Δy`. -/
theorem boomerang_middle_cancellation {n : ℕ} (E₁ : BitString n → BitString n)
    {Δy Γy : TruncatedDiff n} (hcov : Δy.support ⊆ Γy.support) {P P' Q Q' : BitString n}
    (hPP' : Δy.Agrees (E₁ P + E₁ P')) (hPQ : Γy.Agrees (E₁ P + E₁ Q))
    (hP'Q' : Γy.Agrees (E₁ P' + E₁ Q')) :
    Δy.Agrees (E₁ Q + E₁ Q') := by
  intro i b hΔi
  have hi_sup : i ∈ Γy.support := hcov (PartialAssignment.mem_support.mpr (by simp [hΔi]))
  obtain ⟨c, hΓi⟩ := Option.isSome_iff_exists.mp (PartialAssignment.mem_support.mp hi_sup)
  have h1 : (E₁ P i ^^ E₁ P' i) = b := hPP' i b hΔi
  have h2 : (E₁ P i ^^ E₁ Q i) = c := hPQ i c hΓi
  have h3 : (E₁ P' i ^^ E₁ Q' i) = c := hP'Q' i c hΓi
  have hxor (x y z w : Bool) : (z ^^ w) = (((x ^^ y) ^^ (x ^^ z)) ^^ (y ^^ w)) := by
    cases x <;> cases y <;> cases z <;> cases w <;> rfl
  change (E₁ Q i ^^ E₁ Q' i) = b
  rw [hxor (E₁ P i) (E₁ P' i) (E₁ Q i) (E₁ Q' i), h1, h2, h3]
  cases b <;> cases c <;> rfl

/-- Counterexample showing that the coordinate-coverage hypothesis `Δy.support ⊆ Γy.support`
cannot be dropped from `boomerang_middle_cancellation` (`main.tex:451`): when `Δy` predicts bit `0`
as `false` while `Γy` leaves bit `0` unpredicted (`none`), all three hypotheses can hold while
`E₁(Q) ⊕ E₁(Q')` fails to match `Δy`. -/
theorem boomerang_middle_cancellation_counterexample :
    ∃ (E₁ : BitString 1 → BitString 1) (Δy Γy : TruncatedDiff 1) (P P' Q Q' : BitString 1),
      Δy.Agrees (E₁ P + E₁ P') ∧
      Γy.Agrees (E₁ P + E₁ Q) ∧
      Γy.Agrees (E₁ P' + E₁ Q') ∧
      ¬ Δy.Agrees (E₁ Q + E₁ Q') := by
  refine ⟨id, fun _ ↦ some false, fun _ ↦ none, 0, 0, 0, fun _ ↦ true, ?_, ?_, ?_, ?_⟩
  · intro i b h
    simp only [Option.some.injEq] at h
    subst h
    rfl
  · intro i b h
    simp at h
  · intro i b h
    simp at h
  · intro h
    have h0 := h 0 false rfl
    change (false ^^ true) = false at h0
    exact Bool.false_ne_true h0.symm

/-- Random-permutation baseline (`main.tex:451`): a uniform random output difference matches a
truncated difference `Δx` with `d = predictedCount Δx` determined bits with probability `2^{-d}`. -/
theorem boomerang_random_perm_prob {n : ℕ} (Δx : TruncatedDiff n) :
    (#(matchingSet Δx) : ℝ) / (2 ^ n : ℝ) = (2 : ℝ) ^ (-(predictedCount Δx : ℤ)) := by
  rw [card_matchingSet, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
  have hd : predictedCount Δx ≤ n := predictedCount_le Δx
  have hpow : (2 : ℝ) ^ (n - predictedCount Δx) * (2 : ℝ) ^ predictedCount Δx = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2d : (2 : ℝ) ^ predictedCount Δx ≠ 0 := by positivity
  rw [div_eq_iff h2n]
  calc (2 : ℝ) ^ (n - predictedCount Δx)
      = ((2 : ℝ) ^ (n - predictedCount Δx) * (2 : ℝ) ^ predictedCount Δx) *
          ((2 : ℝ) ^ predictedCount Δx)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ h2d, mul_one]
    _ = ((2 : ℝ) ^ predictedCount Δx)⁻¹ * (2 : ℝ) ^ n := by rw [hpow, mul_comm]

/-! ### Algorithm 3 Formalization and Soundness (`main.tex:455-478`) -/

/-- A boomerang distinguisher `{(a₁, b₁), (a₂, b₂), t₁, t₂}` output by Algorithm 3
(`main.tex:471`). -/
@[ext] structure BoomerangDistinguisher (n : ℕ) where
  /-- Complete input difference `a₁` for the upper `t₁`-round cipher `Enc^{t₁}`. -/
  upperInput : BitString n
  /-- Truncated output difference `b₁` for `Enc^{t₁}`. -/
  upperOutput : TruncatedDiff n
  /-- Complete input difference `a₂` for the lower inverse cipher `(Enc^{t₂})⁻¹`. -/
  lowerInput : BitString n
  /-- Truncated output difference `b₂` for `(Enc^{t₂})⁻¹`. -/
  lowerOutput : TruncatedDiff n
  /-- Number of rounds `t₁` in the upper sub-cipher. -/
  upperRounds : ℕ
  /-- Number of rounds `t₂` in the lower sub-cipher. -/
  lowerRounds : ℕ

/-- Key-space intersection union bound (`main.tex:477-478`): if `S₁, S₂ ⊆ 𝔽₂^m` each contain
strictly more than a `1 - 1/τ` fraction of keys, then `S₁ ∩ S₂` contains strictly more than a
`1 - 2/τ` fraction of keys. -/
theorem key_intersection_proportion {m : ℕ} {S₁ S₂ : Finset (BitString m)} {τ : ℝ}
    (hS₁ : (#S₁ : ℝ) / (2 ^ m : ℝ) > 1 - 1 / τ) (hS₂ : (#S₂ : ℝ) / (2 ^ m : ℝ) > 1 - 1 / τ) :
    (#(S₁ ∩ S₂) : ℝ) / (2 ^ m : ℝ) > 1 - 2 / τ := by
  have h2m : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hadd : (#(S₁ ∪ S₂) : ℝ) + (#(S₁ ∩ S₂) : ℝ) = (#S₁ : ℝ) + (#S₂ : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter S₁ S₂
  have hunion : (#(S₁ ∪ S₂) : ℝ) ≤ (2 ^ m : ℝ) := by
    have hnat : #(S₁ ∪ S₂) ≤ Fintype.card (BitString m) := Finset.card_le_univ _
    rw [BitString.card] at hnat
    exact_mod_cast hnat
  have h1 : (#S₁ : ℝ) > (1 - 1 / τ) * (2 ^ m : ℝ) := (lt_div_iff₀ h2m).mp hS₁
  have h2 : (#S₂ : ℝ) > (1 - 1 / τ) * (2 ^ m : ℝ) := (lt_div_iff₀ h2m).mp hS₂
  have h2τ :
      (1 - 1 / τ) * (2 ^ m : ℝ) + (1 - 1 / τ) * (2 ^ m : ℝ) - (2 ^ m : ℝ) =
        (1 - 2 / τ) * (2 ^ m : ℝ) := by ring
  have hinter : (#(S₁ ∩ S₂) : ℝ) > (1 - 2 / τ) * (2 ^ m : ℝ) := by linarith
  exact (lt_div_iff₀ h2m).mpr hinter

/-- One iteration of Algorithm 3 (`main.tex:468-472`) for a fixed split `(t₁, t₂)`: run
Algorithm 2 independently on `E₁` (`Enc^{t₁}`) and `E₂Inv` (`(Enc^{t₂})⁻¹`), returning
`some ⟨a₁, b₁, a₂, b₂, t₁, t₂⟩` if both succeed and `none` otherwise. -/
noncomputable def alg3SplitPMF {n m : ℕ}
    (E₁ E₂Inv : BitString m → BitString n → BitString n)
    (σ : ℝ) (q t₁ t₂ : ℕ) : PMF (Option (BoomerangDistinguisher n)) :=
  (alg2PMF E₁ σ q).bind fun o₁ ↦
    (alg2PMF E₂Inv σ q).map fun o₂ ↦
      match o₁, o₂ with
      | some (a₁, b₁), some (a₂, b₂) => some ⟨a₁, b₁, a₂, b₂, t₁, t₂⟩
      | _, _ => none

/-- Predicate asserting that a boomerang distinguisher `D` achieves differential probability `> σ`
for both sub-ciphers (and hence quadruple probability `(p₁ p₂)^2 > σ^4`) on strictly more than a
`1 - 2/τ` proportion of keys in `𝔽₂^m` (`main.tex:477-478`). -/
def IsGoodBoomerang {n m : ℕ} (E₁ E₂Inv : BitString m → BitString n → BitString n)
    (σ τ : ℝ) (D : BoomerangDistinguisher n) : Prop :=
  ∃ S : Finset (BitString m),
    (#S : ℝ) / (2 ^ m : ℝ) > 1 - 2 / τ ∧
    ∀ k ∈ S,
      exactTruncDiffProb (E₁ k) D.upperInput D.upperOutput > σ ∧
      exactTruncDiffProb (E₂Inv k) D.lowerInput D.lowerOutput > σ ∧
      (exactTruncDiffProb (E₁ k) D.upperInput D.upperOutput *
        exactTruncDiffProb (E₂Inv k) D.lowerInput D.lowerOutput) ^ 2 > σ ^ 4

/-- Soundness of a single split iteration of Algorithm 3 (`main.tex:477-478`): with probability
strictly greater than `1 - 2 n exp(-n)`, if both Algorithm 2 calls succeed and return `some D`,
then `IsGoodBoomerang E₁ E₂Inv σ τ D` holds (with `D.upperRounds = t₁` and `D.lowerRounds = t₂`). -/
theorem alg3_split_soundness {n m q : ℕ} (hn : 1 ≤ n)
    (E₁ E₂Inv : BitString m → BitString n → BitString n) {σ τ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hτ0 : 0 < τ) (hq : τ ^ 2 * (n : ℝ) ^ 3 / (2 * (1 - σ) ^ 2) ≤ (q : ℝ)) (t₁ t₂ : ℕ) :
    ((alg3SplitPMF E₁ E₂Inv σ q t₁ t₂).toOuterMeasure
      {out | ∀ D, out = some D →
        D.upperRounds = t₁ ∧ D.lowerRounds = t₂ ∧ IsGoodBoomerang E₁ E₂Inv σ τ D}).toReal >
      1 - 2 * (n : ℝ) * Real.exp (-(n : ℝ)) := by
  let Good₁ : Set (Option (BitString n × TruncatedDiff n)) :=
    {o₁ | ∀ a₁ b₁, o₁ = some (a₁, b₁) →
      ∃ S₁ : Finset (BitString m), (#S₁ : ℝ) / (2 ^ m : ℝ) > 1 - 1 / τ ∧
        ∀ k ∈ S₁, exactTruncDiffProb (E₁ k) a₁ b₁ > σ}
  let Good₂ : Set (Option (BitString n × TruncatedDiff n)) :=
    {o₂ | ∀ a₂ b₂, o₂ = some (a₂, b₂) →
      ∃ S₂ : Finset (BitString m), (#S₂ : ℝ) / (2 ^ m : ℝ) > 1 - 1 / τ ∧
        ∀ k ∈ S₂, exactTruncDiffProb (E₂Inv k) a₂ b₂ > σ}
  let GoodOut : Set (Option (BoomerangDistinguisher n)) :=
    {out | ∀ D, out = some D →
      D.upperRounds = t₁ ∧ D.lowerRounds = t₂ ∧ IsGoodBoomerang E₁ E₂Inv σ τ D}
  have h1 := theorem_3 hn E₁ hσ0 hσ1 hτ0 hq
  have h2 := theorem_3 hn E₂Inv hσ0 hσ1 hτ0 hq
  have hc1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (alg2PMF E₁ σ q) Good₁
  have hc2 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (alg2PMF E₂Inv σ q) Good₂
  have hf1 :
      ((alg2PMF E₁ σ q).toOuterMeasure Good₁ᶜ).toReal < (n : ℝ) * Real.exp (-(n : ℝ)) := by
    linarith
  have hf2 :
      ((alg2PMF E₂Inv σ q).toOuterMeasure Good₂ᶜ).toReal < (n : ℝ) * Real.exp (-(n : ℝ)) := by
    linarith
  have hfail_le :
      ((alg3SplitPMF E₁ E₂Inv σ q t₁ t₂).toOuterMeasure GoodOutᶜ).toReal ≤
        ((alg2PMF E₁ σ q).toOuterMeasure Good₁ᶜ).toReal +
        ((alg2PMF E₂Inv σ q).toOuterMeasure Good₂ᶜ).toReal := by
    refine Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (alg2PMF E₁ σ q) _ Good₁ GoodOutᶜ ENNReal.toReal_nonneg fun o₁ _ ho₁ ↦ ?_
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
    rw [PMF.toOuterMeasure_map_apply]
    refine (alg2PMF E₂Inv σ q).toOuterMeasure.mono fun o₂ ho₂ ↦ ?_
    intro ho₂good
    apply ho₂
    intro D hD
    cases o₁ with
    | none => simp at hD
    | some p₁ =>
      cases o₂ with
      | none => simp at hD
      | some p₂ =>
        simp only [Option.some.injEq] at hD
        subst hD
        obtain ⟨S₁, hS₁card, hS₁⟩ := ho₁ p₁.1 p₁.2 rfl
        obtain ⟨S₂, hS₂card, hS₂⟩ := ho₂good p₂.1 p₂.2 rfl
        refine ⟨rfl, rfl, S₁ ∩ S₂, key_intersection_proportion hS₁card hS₂card, fun k hk ↦ ?_⟩
        have hk1 := hS₁ k (Finset.mem_inter.mp hk).1
        have hk2 := hS₂ k (Finset.mem_inter.mp hk).2
        have hmul : σ * σ < exactTruncDiffProb (E₁ k) p₁.1 p₁.2 *
            exactTruncDiffProb (E₂Inv k) p₂.1 p₂.2 :=
          mul_lt_mul'' hk1 hk2 hσ0.le hσ0.le
        have hpow : (σ * σ) ^ 2 < (exactTruncDiffProb (E₁ k) p₁.1 p₁.2 *
            exactTruncDiffProb (E₂Inv k) p₂.1 p₂.2) ^ 2 :=
          pow_lt_pow_left₀ hmul (by positivity) (by norm_num)
        refine ⟨hk1, hk2, ?_⟩
        have hσ4 : (σ * σ) ^ 2 = σ ^ 4 := by ring
        linarith
  have hcOut := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (alg3SplitPMF E₁ E₂Inv σ q t₁ t₂) GoodOut
  linarith

/-- Prefix execution of Algorithm 3 (`main.tex:466-474`) over the first `k` splits
`t₁ = 1, …, k` (with `t₂ = r - t₁`), returning the first distinguisher found. -/
noncomputable def alg3LoopPMF {n m : ℕ} (r : ℕ)
    (E₁ E₂Inv : ℕ → BitString m → BitString n → BitString n)
    (σ : ℝ) (q : ℕ) : ℕ → PMF (Option (BoomerangDistinguisher n))
  | 0 => PMF.pure none
  | k + 1 =>
    (alg3LoopPMF r E₁ E₂Inv σ q k).bind fun prev ↦
      match prev with
      | some D => PMF.pure (some D)
      | none => alg3SplitPMF (E₁ (k + 1)) (E₂Inv (r - (k + 1))) σ q (k + 1) (r - (k + 1))

/-- Full output distribution of Algorithm 3 (`main.tex:455-475`) iterating `t₁ = 1, …, r` with
`t₂ = r - t₁`. -/
noncomputable def alg3PMF {n m : ℕ} (r : ℕ)
    (E₁ E₂Inv : ℕ → BitString m → BitString n → BitString n)
    (σ : ℝ) (q : ℕ) : PMF (Option (BoomerangDistinguisher n)) :=
  alg3LoopPMF r E₁ E₂Inv σ q r

private theorem alg3Loop_failure_bound {n m q : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (E₁ E₂Inv : ℕ → BitString m → BitString n → BitString n) {σ τ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hτ0 : 0 < τ) (hq : τ ^ 2 * (n : ℝ) ^ 3 / (2 * (1 - σ) ^ 2) ≤ (q : ℝ)) (k : ℕ) (hkr : k ≤ r) :
    let Good : Set (Option (BoomerangDistinguisher n)) :=
      {out | ∀ D, out = some D →
        1 ≤ D.upperRounds ∧ D.upperRounds ≤ r ∧
        D.lowerRounds = r - D.upperRounds ∧
        IsGoodBoomerang (E₁ D.upperRounds) (E₂Inv D.lowerRounds) σ τ D}
    ((alg3LoopPMF r E₁ E₂Inv σ q k).toOuterMeasure Goodᶜ).toReal ≤
      2 * (k : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ)) ∧
    (1 ≤ k → ((alg3LoopPMF r E₁ E₂Inv σ q k).toOuterMeasure Goodᶜ).toReal <
      2 * (k : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ))) := by
  intro Good
  induction k with
  | zero =>
    have h0 : ((alg3LoopPMF r E₁ E₂Inv σ q 0).toOuterMeasure Goodᶜ).toReal = 0 := by
      by_contra hne
      have hpos : 0 < ((alg3LoopPMF r E₁ E₂Inv σ q 0).toOuterMeasure Goodᶜ).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      obtain ⟨out, hout_bad, hout_supp⟩ :=
        (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hpos
      rw [alg3LoopPMF, PMF.mem_support_pure_iff] at hout_supp
      apply hout_bad
      intro D hD
      rw [hout_supp] at hD
      simp at hD
    rw [h0]
    exact ⟨by norm_num, fun h1 ↦ by omega⟩
  | succ k ih =>
    obtain ⟨ih_le, _⟩ := ih (Nat.le_of_succ_le hkr)
    let splitPMF := alg3SplitPMF (E₁ (k + 1)) (E₂Inv (r - (k + 1))) σ q (k + 1) (r - (k + 1))
    let GoodSplit : Set (Option (BoomerangDistinguisher n)) :=
      {out | ∀ D, out = some D →
        D.upperRounds = k + 1 ∧ D.lowerRounds = r - (k + 1) ∧
        IsGoodBoomerang (E₁ (k + 1)) (E₂Inv (r - (k + 1))) σ τ D}
    have hsplit := alg3_split_soundness hn (E₁ (k + 1)) (E₂Inv (r - (k + 1)))
      hσ0 hσ1 hτ0 hq (k + 1) (r - (k + 1))
    have hcs := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl splitPMF GoodSplit
    have hsplit_fail : (splitPMF.toOuterMeasure GoodSplitᶜ).toReal <
        2 * (n : ℝ) * Real.exp (-(n : ℝ)) := by linarith
    have hsplit_sub : Goodᶜ ⊆ GoodSplitᶜ := by
      intro out hout hgs
      apply hout
      intro D hD
      obtain ⟨ht1, ht2, hgood⟩ := hgs D hD
      refine ⟨by omega, by omega, by rw [ht1, ht2], ?_⟩
      rwa [ht1, ht2]
    have hsplit_bad : (splitPMF.toOuterMeasure Goodᶜ).toReal ≤
        (splitPMF.toOuterMeasure GoodSplitᶜ).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (splitPMF.toOuterMeasure.mono hsplit_sub)
    have hbind :
        ((alg3LoopPMF r E₁ E₂Inv σ q (k + 1)).toOuterMeasure Goodᶜ).toReal ≤
          ((alg3LoopPMF r E₁ E₂Inv σ q k).toOuterMeasure Goodᶜ).toReal +
          (splitPMF.toOuterMeasure Goodᶜ).toReal := by
      refine Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (alg3LoopPMF r E₁ E₂Inv σ q k) _ Good Goodᶜ ENNReal.toReal_nonneg fun prev _ hprev ↦ ?_
      cases prev with
      | none => exact le_refl _
      | some D =>
        have hzero : ((PMF.pure (some D)).toOuterMeasure Goodᶜ).toReal = 0 := by
          by_contra hne
          have hpos : 0 < ((PMF.pure (some D)).toOuterMeasure Goodᶜ).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
          obtain ⟨out, hout_bad, hout_supp⟩ :=
            (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hpos
          rw [PMF.mem_support_pure_iff] at hout_supp
          subst hout_supp
          exact hout_bad hprev
        rw [hzero]
        exact ENNReal.toReal_nonneg
    have hstrict : ((alg3LoopPMF r E₁ E₂Inv σ q (k + 1)).toOuterMeasure Goodᶜ).toReal <
        2 * ((k + 1 : ℕ) : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ)) := by
      push_cast
      linarith
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩

/-- **Algorithm 3 Soundness Theorem** (`main.tex:455-478`): for any `r ≥ 1`, `n ≥ 1`, `0 < σ < 1`,
`τ > 0`, and `q ≥ τ^2 n^3 / (2 (1 - σ)^2)`, with probability strictly greater than
`1 - 2 r n exp(-n)`, if Algorithm 3 outputs `some D`, then `1 ≤ D.upperRounds ≤ r`,
`D.lowerRounds = r - D.upperRounds`, and there is a key subset `S ⊆ 𝔽₂^m` with
`|S| / 2^m > 1 - 2/τ` on which both differentials have probability `> σ` and the boomerang
quadruple probability `(p₁(k) p₂(k))^2` exceeds `σ^4`. -/
theorem alg3_soundness {n m q r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (E₁ E₂Inv : ℕ → BitString m → BitString n → BitString n) {σ τ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hτ0 : 0 < τ) (hq : τ ^ 2 * (n : ℝ) ^ 3 / (2 * (1 - σ) ^ 2) ≤ (q : ℝ)) :
    ((alg3PMF r E₁ E₂Inv σ q).toOuterMeasure
      {out | ∀ D, out = some D →
        1 ≤ D.upperRounds ∧ D.upperRounds ≤ r ∧
        D.lowerRounds = r - D.upperRounds ∧
        IsGoodBoomerang (E₁ D.upperRounds) (E₂Inv D.lowerRounds) σ τ D}).toReal >
      1 - 2 * (r : ℝ) * (n : ℝ) * Real.exp (-(n : ℝ)) := by
  let Good : Set (Option (BoomerangDistinguisher n)) :=
    {out | ∀ D, out = some D →
      1 ≤ D.upperRounds ∧ D.upperRounds ≤ r ∧
      D.lowerRounds = r - D.upperRounds ∧
      IsGoodBoomerang (E₁ D.upperRounds) (E₂Inv D.lowerRounds) σ τ D}
  have hfail := (alg3Loop_failure_bound hn r E₁ E₂Inv hσ0 hσ1 hτ0 hq r (le_refl r)).2 hr
  have hc := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (alg3PMF r E₁ E₂Inv σ q) Good
  change ((alg3PMF r E₁ E₂Inv σ q).toOuterMeasure Goodᶜ).toReal < _ at hfail
  linarith

/-! ### Complexity Analysis of Algorithm 3 (`main.tex:480-489`) -/

/-- Total universal quantum gate count of Algorithm 3 across all `r` round splits `t₁ = 1, …, r`
(`main.tex:482`). -/
def alg3GateCount (r n m q : ℕ) (comp₁ comp₂ : ℕ → Fin n → ℕ) : ℕ :=
  ∑ t₁ ∈ Finset.Icc 1 r,
    (alg2GateCount n m q (comp₁ t₁) + alg2GateCount n m q (comp₂ (r - t₁)))

/-- Exact closed-form universal gate count of Algorithm 3 (`main.tex:482-485`):
when `|(Enc^{t₂})⁻¹|_Q = |Enc^{t₂}|_Q` and `|Enc^{t₁}|_Q + |Enc^{r - t₁}|_Q = |Enc^r|_Q` for each
`t₁ ∈ {1, …, r}`, Algorithm 3 requires `r q (4 n^2 + (4 m + 2) n + |Enc^r|_Q)` universal gates. -/
theorem alg3GateCount_eq (r n m q encTotalGates : ℕ) (comp₁ comp₂ : ℕ → Fin n → ℕ)
    (hsplit : ∀ t₁ ∈ Finset.Icc 1 r,
      (∑ j : Fin n, comp₁ t₁ j) + (∑ j : Fin n, comp₂ (r - t₁) j) = encTotalGates) :
    alg3GateCount r n m q comp₁ comp₂ =
      r * q * (4 * n ^ 2 + (4 * m + 2) * n + encTotalGates) := by
  unfold alg3GateCount
  have hterm : ∀ t₁ ∈ Finset.Icc 1 r,
      alg2GateCount n m q (comp₁ t₁) + alg2GateCount n m q (comp₂ (r - t₁)) =
        q * (4 * n ^ 2 + (4 * m + 2) * n + encTotalGates) := by
    intro t₁ ht₁
    rw [alg2GateCount_eq n m q (∑ j, comp₁ t₁ j) (comp₁ t₁) rfl,
      alg2GateCount_eq n m q (∑ j, comp₂ (r - t₁) j) (comp₂ (r - t₁)) rfl]
    have hs := hsplit t₁ ht₁
    calc q * (2 * n ^ 2 + (2 * m + 1) * n + ∑ j, comp₁ t₁ j) +
          q * (2 * n ^ 2 + (2 * m + 1) * n + ∑ j, comp₂ (r - t₁) j)
        = q * (4 * n ^ 2 + (4 * m + 2) * n +
            ((∑ j, comp₁ t₁ j) + (∑ j, comp₂ (r - t₁) j))) := by ring
      _ = q * (4 * n ^ 2 + (4 * m + 2) * n + encTotalGates) := by rw [hs]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  ring

/-- Total qubit count of Algorithm 3 under sequential qubit reuse (`main.tex:489`): `m + n + 1`. -/
def alg3QubitCount (n m : ℕ) : ℕ :=
  alg2QubitCount n m

/-- Algorithm 3 requires `m + n + 1` qubits (`main.tex:489`). -/
theorem alg3QubitCount_eq (n m : ℕ) : alg3QubitCount n m = m + n + 1 := by
  rw [alg3QubitCount, alg2QubitCount_eq]
  omega

end Papers.arxiv_2407_15126
