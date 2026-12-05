module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Adar, Eldar Fischer, Amit Levi,
   "Improved Bounds for High-Dimensional Equivalence and Product Testing using Subcube Queries",
   arXiv:2408.02347, https://arxiv.org/abs/2408.02347. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02347.Defs
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worst-Case Cost Truncation and Expected-Cost Markov Bound

This auxiliary module provides `capCost`, which truncates any `Bool`-valued `ProbOracleComp` to a
hard worst-case resource budget `rem` (returning `false` upon budget exhaustion), together with the
inductive `ENNReal` expected-cost Markov bound used by `Levin.lean` to achieve worst-case
`O(ε⁻¹ log(1 / ε))` resource cost in Lemma 4.6 (`lemma:levin`, `main.tex:385-387`).

## Main definitions

- `capCost`: truncates a `Bool`-valued `ProbOracleComp` to hard worst-case cost budget `rem`.
- `expectedCost`: expected total query cost of a `ProbOracleComp` against an oracle `O`.

## Main results

- `isCostBounded_capCost`: `capCost cost prog rem` satisfies worst-case `IsCostBounded ... rem`.
- `capCost_acceptProb_le`: truncation with rejection only decreases acceptance probability.
- `acceptProb_sub_capCost_le`: Markov bound `acceptProb O prog - B / rem ≤ acceptProb O (capCost)`.
-/

public section

namespace Papers.arxiv_2408_02347

open Cslib
open scoped ENNReal

/-- Truncate a `Bool`-valued `ProbOracleComp` to a hard worst-case query-cost budget `rem`:
internal random draws cost `0`, and if the next oracle query would exceed `rem`, the computation
halts immediately and returns `false` (reject). -/
def capCost {Query : Type} {spec : Query → Type} (cost : Query → ℕ) :
    ProbOracleComp spec Bool → ℕ → ProbOracleComp spec Bool
  | .pure b, _ => .pure b
  | .liftBind (.inl n) cont, rem =>
      .liftBind (.inl n) (fun x => capCost cost (cont x) rem)
  | .liftBind (.inr q) cont, rem =>
      if cost q ≤ rem then
        .liftBind (.inr q) (fun x => capCost cost (cont x) (rem - cost q))
      else
        .pure false

/-- `capCost cost prog rem` is unconditionally cost-bounded by `rem` on every execution path. -/
theorem isCostBounded_capCost {Query : Type} {spec : Query → Type} (cost : Query → ℕ)
    (prog : ProbOracleComp spec Bool) (rem : ℕ) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (capCost cost prog rem) rem := by
  induction prog generalizing rem with
  | pure b =>
    exact .pure b rem
  | liftBind q cont ih =>
    cases q with
    | inl n =>
      rw [capCost, OracleComp.IsCostBounded.liftBind_iff]
      exact ⟨Nat.zero_le rem, fun x => by simpa using ih x rem⟩
    | inr q =>
      simp only [capCost]
      split_ifs with hle
      · rw [OracleComp.IsCostBounded.liftBind_iff]
        exact ⟨hle, fun x => ih x (rem - cost q)⟩
      · exact .pure false rem

private theorem evalOracle_liftBind_inl {Query : Type} {spec : Query → Type} {α : Type}
    (O : ∀ q : Query, PMF (spec q)) (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp spec α) :
    evalOracle O (PFunctor.FreeM.liftBind (Sum.inl n) cont) =
      (ProbComp.unifOracle n).bind (fun x => evalOracle O (cont x)) := by
  have h : PFunctor.FreeM.liftBind (Sum.inl n) cont =
      ProbOracleComp.sample (ProbComp.unifFin n) >>= cont := rfl
  rw [h, evalOracle_bind, evalOracle_sample]
  congr 1
  rw [ProbComp.eval_eq_evalWith]
  exact OracleComp.evalWith_query ProbComp.unifOracle n

private theorem evalOracle_liftBind_inr {Query : Type} {spec : Query → Type} {α : Type}
    (O : ∀ q : Query, PMF (spec q)) (q : Query)
    (cont : spec q → ProbOracleComp spec α) :
    evalOracle O (PFunctor.FreeM.liftBind (Sum.inr q) cont) =
      (O q).bind (fun x => evalOracle O (cont x)) := by
  have h : PFunctor.FreeM.liftBind (Sum.inr q) cont =
      ProbOracleComp.query q >>= cont := rfl
  rw [h, evalOracle_bind, evalOracle_query]

private theorem evalOracle_capCost_true_le {Query : Type} {spec : Query → Type}
    (cost : Query → ℕ) (O : ∀ q : Query, PMF (spec q))
    (prog : ProbOracleComp spec Bool) (rem : ℕ) :
    evalOracle O (capCost cost prog rem) true ≤ evalOracle O prog true := by
  induction prog generalizing rem with
  | pure b =>
    exact le_rfl
  | liftBind q cont ih =>
    cases q with
    | inl n =>
      rw [capCost, evalOracle_liftBind_inl, evalOracle_liftBind_inl,
        PMF.bind_apply, PMF.bind_apply]
      exact tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (ih x rem) zero_le
    | inr q =>
      simp only [capCost]
      split_ifs with hle
      · rw [evalOracle_liftBind_inr, evalOracle_liftBind_inr, PMF.bind_apply, PMF.bind_apply]
        exact tsum_le_tsum fun x =>
          mul_le_mul_of_nonneg_left (ih x (rem - cost q)) zero_le
      · rw [show evalOracle O (.pure false) = PMF.pure false from evalOracle_pure O false]
        simp

/-- Truncating with rejection can only decrease the acceptance probability. -/
theorem capCost_acceptProb_le {Query : Type} {spec : Query → Type}
    (cost : Query → ℕ) (O : ∀ q : Query, PMF (spec q))
    (prog : ProbOracleComp spec Bool) (rem : ℕ) :
    acceptProb O (capCost cost prog rem) ≤ acceptProb O prog := by
  rw [acceptProb_eq_toReal, acceptProb_eq_toReal]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (evalOracle_capCost_true_le cost O prog rem)

/-- Expected total query cost of a `ProbOracleComp` against oracle `O` (internal coin flips have
zero cost). -/
noncomputable def expectedCost {Query : Type} {spec : Query → Type} {α : Type}
    (cost : Query → ℕ) (O : ∀ q : Query, PMF (spec q)) : ProbOracleComp spec α → ENNReal
  | .pure _ => 0
  | .liftBind (.inl n) cont =>
      ∑' x : Fin (n + 1), ProbComp.unifOracle n x * expectedCost cost O (cont x)
  | .liftBind (.inr q) cont =>
      (cost q : ENNReal) + ∑' x : spec q, O q x * expectedCost cost O (cont x)

/-- `expectedCost` of `pure` is `0`. -/
@[simp] theorem expectedCost_pure {Query : Type} {spec : Query → Type} {α : Type}
    (cost : Query → ℕ) (O : ∀ q : Query, PMF (spec q)) (a : α) :
    expectedCost cost O (pure a) = 0 := by rfl

/-- `expectedCost` of a single external query `q` is `cost q`. -/
@[simp] theorem expectedCost_query {Query : Type} {spec : Query → Type}
    (cost : Query → ℕ) (O : ∀ q : Query, PMF (spec q)) (q : Query) :
    expectedCost cost O (ProbOracleComp.query (spec := spec) q) = (cost q : ENNReal) := by
  change (cost q : ENNReal) + ∑' x : spec q, O q x * 0 = (cost q : ENNReal)
  simp

/-- `expectedCost` decomposes additively across monadic sequencing. -/
theorem expectedCost_bind {Query : Type} {spec : Query → Type} {α β : Type}
    (cost : Query → ℕ) (O : ∀ q : Query, PMF (spec q))
    (prog : ProbOracleComp spec α) (next : α → ProbOracleComp spec β) :
    expectedCost cost O (prog >>= next) =
      expectedCost cost O prog +
        ∑' a : α, evalOracle O prog a * expectedCost cost O (next a) := by
  induction prog with
  | pure a =>
    have hp : (PFunctor.FreeM.pure a : ProbOracleComp spec α) = pure a := rfl
    rw [hp, pure_bind, expectedCost_pure, evalOracle_pure, zero_add, tsum_eq_single a]
    · simp
    · intro b hb; simp [hb]
  | liftBind q cont ih =>
    cases q with
    | inl n =>
      change (∑' x, ProbComp.unifOracle n x * expectedCost cost O (cont x >>= next)) =
        (∑' x, ProbComp.unifOracle n x * expectedCost cost O (cont x)) +
          ∑' a, evalOracle O (PFunctor.FreeM.liftBind (Sum.inl n) cont) a *
            expectedCost cost O (next a)
      rw [evalOracle_liftBind_inl]
      simp_rw [ih, mul_add, tsum_add, PMF.bind_apply, ← ENNReal.tsum_mul_right]
      congr 1
      rw [tsum_comm]
      refine tsum_congr fun x => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun a => by ring
    | inr q =>
      change (cost q : ENNReal) + (∑' x, O q x * expectedCost cost O (cont x >>= next)) =
        ((cost q : ENNReal) + ∑' x, O q x * expectedCost cost O (cont x)) +
          ∑' a, evalOracle O (PFunctor.FreeM.liftBind (Sum.inr q) cont) a *
            expectedCost cost O (next a)
      rw [evalOracle_liftBind_inr]
      simp_rw [ih, mul_add, tsum_add, PMF.bind_apply, ← ENNReal.tsum_mul_right]
      rw [add_assoc]
      congr 2
      rw [tsum_comm]
      refine tsum_congr fun x => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun a => by ring

private theorem capCost_markov_ennreal {Query : Type} {spec : Query → Type}
    (cost : Query → ℕ) (O : ∀ q : Query, PMF (spec q))
    (prog : ProbOracleComp spec Bool) (rem : ℕ) :
    (rem : ENNReal) * evalOracle O prog true ≤
      (rem : ENNReal) * evalOracle O (capCost cost prog rem) true +
        expectedCost cost O prog := by
  induction prog generalizing rem with
  | pure b =>
    simp [capCost, expectedCost]
  | liftBind q cont ih =>
    cases q with
    | inl n =>
      rw [capCost, evalOracle_liftBind_inl, evalOracle_liftBind_inl,
        PMF.bind_apply, PMF.bind_apply, expectedCost]
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
      refine tsum_le_tsum fun x => ?_
      calc (rem : ENNReal) * (ProbComp.unifOracle n x * evalOracle O (cont x) true)
          = ProbComp.unifOracle n x * ((rem : ENNReal) * evalOracle O (cont x) true) := by ring
        _ ≤ ProbComp.unifOracle n x *
              ((rem : ENNReal) * evalOracle O (capCost cost (cont x) rem) true +
                expectedCost cost O (cont x)) :=
            mul_le_mul_of_nonneg_left (ih x rem) zero_le
        _ = (rem : ENNReal) *
              (ProbComp.unifOracle n x * evalOracle O (capCost cost (cont x) rem) true) +
            ProbComp.unifOracle n x * expectedCost cost O (cont x) := by ring
    | inr q =>
      simp only [capCost]
      split_ifs with hle
      · rw [evalOracle_liftBind_inr, evalOracle_liftBind_inr, PMF.bind_apply, PMF.bind_apply,
          expectedCost]
        have hrem : (rem : ENNReal) = ((rem - cost q : ℕ) : ENNReal) + (cost q : ENNReal) := by
          norm_cast; omega
        have htsum_c : (cost q : ENNReal) = ∑' x : spec q, O q x * (cost q : ENNReal) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, htsum_c,
          ← add_assoc, ← tsum_add, ← tsum_add]
        refine tsum_le_tsum fun x => ?_
        have hih := ih x (rem - cost q)
        have hle1 : evalOracle O (cont x) true ≤ 1 := PMF.coe_le_one _ _
        have hrle : ((rem - cost q : ℕ) : ENNReal) ≤ (rem : ENNReal) :=
          Nat.cast_le.mpr (Nat.sub_le rem (cost q))
        have hstep :
            (rem : ENNReal) * evalOracle O (cont x) true ≤
              (rem : ENNReal) * evalOracle O (capCost cost (cont x) (rem - cost q)) true +
                (cost q : ENNReal) + expectedCost cost O (cont x) := by
          calc (rem : ENNReal) * evalOracle O (cont x) true
              = ((rem - cost q : ℕ) : ENNReal) * evalOracle O (cont x) true +
                  (cost q : ENNReal) * evalOracle O (cont x) true := by rw [hrem, add_mul]
            _ ≤ (((rem - cost q : ℕ) : ENNReal) *
                  evalOracle O (capCost cost (cont x) (rem - cost q)) true +
                  expectedCost cost O (cont x)) + (cost q : ENNReal) * 1 :=
                add_le_add hih (mul_le_mul_of_nonneg_left hle1 zero_le)
            _ ≤ ((rem : ENNReal) *
                  evalOracle O (capCost cost (cont x) (rem - cost q)) true +
                  expectedCost cost O (cont x)) + (cost q : ENNReal) := by
                rw [mul_one]
                exact add_le_add_left
                  (add_le_add_left (mul_le_mul_of_nonneg_right hrle zero_le) _) _
            _ = _ := by ring
        calc (rem : ENNReal) * (O q x * evalOracle O (cont x) true)
            = O q x * ((rem : ENNReal) * evalOracle O (cont x) true) := by ring
          _ ≤ O q x * ((rem : ENNReal) *
                evalOracle O (capCost cost (cont x) (rem - cost q)) true +
                (cost q : ENNReal) + expectedCost cost O (cont x)) :=
              mul_le_mul_of_nonneg_left hstep zero_le
          _ = (rem : ENNReal) *
                (O q x * evalOracle O (capCost cost (cont x) (rem - cost q)) true) +
              O q x * (cost q : ENNReal) + O q x * expectedCost cost O (cont x) := by ring
      · have hlt : rem ≤ cost q := by omega
        calc (rem : ENNReal) * evalOracle O (PFunctor.FreeM.liftBind (Sum.inr q) cont) true
            ≤ (rem : ENNReal) * 1 :=
              mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
          _ = (rem : ENNReal) := mul_one _
          _ ≤ (cost q : ENNReal) := Nat.cast_le.mpr hlt
          _ ≤ (cost q : ENNReal) +
                ∑' x : spec q, O q x * expectedCost cost O (cont x) := le_self_add
          _ ≤ (rem : ENNReal) * evalOracle O (.pure false) true +
                expectedCost cost O (PFunctor.FreeM.liftBind (Sum.inr q) cont) := by
              simp [expectedCost]

/-- Markov loss bound for `capCost`: truncating at budget `rem > 0` reduces acceptance probability
by at most `B / rem` whenever `expectedCost cost O prog ≤ B`. -/
theorem acceptProb_sub_capCost_le {Query : Type} {spec : Query → Type}
    (cost : Query → ℕ) (O : ∀ q : Query, PMF (spec q))
    (prog : ProbOracleComp spec Bool) {rem : ℕ} (hrem : 0 < rem) {B : ℝ} (hB : 0 ≤ B)
    (hcost : expectedCost cost O prog ≤ ENNReal.ofReal B) :
    acceptProb O prog - B / (rem : ℝ) ≤ acceptProb O (capCost cost prog rem) := by
  have hm := le_trans (capCost_markov_ennreal cost O prog rem)
    (add_le_add le_rfl hcost)
  have htop : (rem : ENNReal) * evalOracle O (capCost cost prog rem) true +
      ENNReal.ofReal B ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top rem)
      (PMF.apply_ne_top _ _), ENNReal.ofReal_ne_top⟩
  have hreal := ENNReal.toReal_mono htop hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top rem) (PMF.apply_ne_top _ _))
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hB] at hreal
  rw [acceptProb_eq_toReal, acceptProb_eq_toReal]
  have hrem_pos : (0 : ℝ) < (rem : ℝ) := Nat.cast_pos.mpr hrem
  have hdiv : ((evalOracle O prog true).toReal -
      (evalOracle O (capCost cost prog rem) true).toReal) ≤ B / (rem : ℝ) := by
    rw [le_div_iff₀ hrem_pos]
    linarith
  linarith

end Papers.arxiv_2408_02347
