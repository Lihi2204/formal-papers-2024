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
public import Papers.arxiv_2408_02347.Soundness
public import Papers.arxiv_2408_02347.SingleBitTest
public import Papers.arxiv_2408_02347.Levin

import Papers.arxiv_2408_02347.Divergences
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalence Testing via Binary Prefix and Interval Queries

This file formalizes generic stateless oracle simulation (`simProg`), the slice-wise `χ²`
distinguisher (Lemma 4.7), the near-linear equivalence tester over `{0, 1}^n` using binary prefix
and marginal prefix queries (Theorem 3.1 and Appendix Algorithm 3), and the polylogarithmic
interval-query equivalence tester over `[N]` (Corollary 3.2) from `arXiv:2408.02347`.

## Main definitions

* `Papers.arxiv_2408_02347.simProg`: stateless oracle-program simulation preserving private
  randomness.
* `Papers.arxiv_2408_02347.slicewiseChiSqTest`: explicit tester for `Δ_{χ²}(τ, μ) = 0` vs.
  `Δ_{χ²}(τ, μ) > ρ` (Lemma 4.7).
* `Papers.arxiv_2408_02347.binEquivTest`: near-linear `ε`-tester for equivalence over `{0, 1}^n`
  (Theorem 3.1).
* `Papers.arxiv_2408_02347.binEquivAlg3`: explicit Appendix Algorithm 3
  (`alg:equivalence-linearithmic`) built on Appendix Algorithm 1 (`levinAlg1`).
* `Papers.arxiv_2408_02347.unbin`, `Papers.arxiv_2408_02347.bin`,
  `Papers.arxiv_2408_02347.intervalEquivTest`: big-endian binary encoding and interval-query
  equivalence tester (Corollary 3.2).

## Main results

* `Papers.arxiv_2408_02347.closeness_linearithmic_delta_test`: Lemma 4.7
  (`lemma:closeness-linearitmic-Delta-test`).
* `Papers.arxiv_2408_02347.closeness_linearithmic`: Theorem 3.1 (`th:closeness-linearithmic`).
* `Papers.arxiv_2408_02347.binEquivAlg3_correct`: correctness and complexity of Algorithm 3.
* `Papers.arxiv_2408_02347.interval_linear_tilde`: Corollary 3.2 (`cor:interval-linear-tilde`).
-/

public section

namespace Papers.arxiv_2408_02347

open Cslib

/-! ### Generic stateless oracle simulation and total-variation preservation -/

/-- Simulate a `ProbOracleComp spec₁ α` program over `spec₂` by replacing each external query `q`
with a stateless subprogram `h q : ProbOracleComp spec₂ (spec₁ q)` while preserving private
randomness. -/
def simProg {Q₁ Q₂ : Type} {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {α : Type}
    (h : (q : Q₁) → ProbOracleComp spec₂ (spec₁ q))
    (prog : ProbOracleComp spec₁ α) : ProbOracleComp spec₂ α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun n => OracleComp.query (spec := probOracleSpec spec₂) (Sum.inl n)) h)
    prog

/-- Evaluating a simulated program against `O₂` equals evaluating the original program against the
induced oracle `fun q => evalOracle O₂ (h q)`. -/
theorem evalOracle_simProg {Q₁ Q₂ : Type} {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {α : Type}
    (O₂ : (q : Q₂) → PMF (spec₂ q))
    (h : (q : Q₁) → ProbOracleComp spec₂ (spec₁ q))
    (prog : ProbOracleComp spec₁ α) :
    evalOracle O₂ (simProg h prog) = evalOracle (fun q => evalOracle O₂ (h q)) prog := by
  induction prog using OracleComp.induction with
  | pure a =>
    simp [simProg, evalOracle_pure]
  | query_bind q cont ih =>
    cases q with
    | inl n =>
      change evalOracle O₂ (simProg h (OracleComp.query (Sum.inl n) >>= cont)) =
        evalOracle (fun q => evalOracle O₂ (h q)) (OracleComp.query (Sum.inl n) >>= cont)
      have h1 : simProg h (OracleComp.query (Sum.inl n) >>= cont) =
          OracleComp.query (spec := probOracleSpec spec₂) (Sum.inl n) >>=
            fun a => simProg h (cont a) := by
        simp [simProg, OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler]
      rw [h1, evalOracle_bind, evalOracle_bind]
      have hq : evalOracle O₂ (OracleComp.query (spec := probOracleSpec spec₂) (Sum.inl n)) =
          evalOracle (fun q => evalOracle O₂ (h q))
            (OracleComp.query (spec := probOracleSpec spec₁) (Sum.inl n)) := by
        have h2 : OracleComp.query (spec := probOracleSpec spec₂) (Sum.inl n) =
            ProbOracleComp.sample (ProbComp.unifFin n) := rfl
        have h1 : OracleComp.query (spec := probOracleSpec spec₁) (Sum.inl n) =
            ProbOracleComp.sample (ProbComp.unifFin n) := rfl
        rw [h2, h1, evalOracle_sample, evalOracle_sample]
      rw [hq]
      congr 1; funext a
      exact ih a
    | inr q₁ =>
      change evalOracle O₂ (simProg h (OracleComp.query (Sum.inr q₁) >>= cont)) =
        evalOracle (fun q => evalOracle O₂ (h q)) (OracleComp.query (Sum.inr q₁) >>= cont)
      have h1 : simProg h (OracleComp.query (Sum.inr q₁) >>= cont) =
          h q₁ >>= fun a => simProg h (cont a) := by
        simp [simProg, OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler]
      have h2 : OracleComp.query (spec := probOracleSpec spec₁) (Sum.inr q₁) =
          ProbOracleComp.query q₁ := rfl
      rw [h1, h2, evalOracle_bind, evalOracle_bind, evalOracle_query]
      congr 1; funext a
      exact ih a

/-- Cost bound preservation for `simProg`. -/
theorem isCostBounded_simProg {Q₁ Q₂ : Type} {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {α : Type}
    {c₁ : Q₁ → ℕ} {c₂ : Q₂ → ℕ} {B : ℕ}
    {h : (q : Q₁) → ProbOracleComp spec₂ (spec₁ q)}
    {prog : ProbOracleComp spec₁ α}
    (hprog : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₁) prog B)
    (hh : ∀ q, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂) (h q) (c₁ q)) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c₂) (simProg h prog) B := by
  refine hprog.interpret fun q => ?_
  cases q with
  | inl n => exact OracleComp.IsCostBounded.query (Sum.inl n)
  | inr q₁ => exact hh q₁

/-- Unit query bound preservation for `simProg` when each simulated query costs at most 1 query. -/
theorem isQueryBounded_simProg {Q₁ Q₂ : Type} {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {α : Type}
    {B : ℕ} {h : (q : Q₁) → ProbOracleComp spec₂ (spec₁ q)}
    {prog : ProbOracleComp spec₁ α}
    (hprog : prog.IsQueryBounded B) (hh : ∀ q, (h q).IsQueryBounded 1) :
    (simProg h prog).IsQueryBounded B :=
  isCostBounded_simProg hprog hh

/-- Query predicate preservation for `simProg`: if every handler branch only issues queries
satisfying `P`, then so does `simProg h prog`. -/
theorem queriesSatisfy_simProg {Q₁ Q₂ : Type} {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {α : Type}
    {P : Q₂ → Prop} {h : (q : Q₁) → ProbOracleComp spec₂ (spec₁ q)}
    (hh : ∀ q, (h q).QueriesSatisfy P) (prog : ProbOracleComp spec₁ α) :
    (simProg h prog).QueriesSatisfy P := by
  classical
  have hzero : OracleComp.IsCostBounded (fun _ => 0) prog 0 :=
    OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl) prog
  refine hzero.interpret fun q => ?_
  cases q with
  | inl n => exact OracleComp.QueriesSatisfy.query (q := Sum.inl n) trivial
  | inr q₁ => exact hh q₁

/-- Two oracles that agree pointwise yield identical `evalOracle` distributions. -/
theorem evalOracle_congr {Q : Type} {spec : Q → Type} {α : Type}
    {O₁ O₂ : (q : Q) → PMF (spec q)} (h : ∀ q, O₁ q = O₂ q)
    (prog : ProbOracleComp spec α) :
    evalOracle O₁ prog = evalOracle O₂ prog := by
  have heq : O₁ = O₂ := funext h
  rw [heq]

/-- Pushforward along an injective map reflects distribution equality. -/
theorem pmf_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (fun μ : PMF α => μ.map f) := by
  intro μ τ h
  ext a
  have ha := congrArg (fun p : PMF β => p (f a)) h
  simp only [PMF.map_apply] at ha
  rw [tsum_eq_single a (fun b hb => ite_eq_right (fun heq => hb (hf heq.symm))),
    tsum_eq_single a (fun b hb => ite_eq_right (fun heq => hb (hf heq.symm)))] at ha
  simpa using ha

/-- Pushforward of a conditional distribution along an injective map `f` equals conditioning the
pushed-forward distribution on the corresponding event `E'`. -/
theorem condDist_map_of_injective {α β : Type*} (μ : PMF α) {f : α → β}
    (hf : Function.Injective f) {E : Set α} {E' : Set β}
    (hE : ∀ x, x ∈ E ↔ f x ∈ E')
    (h : ∃ x ∈ E, x ∈ μ.support)
    (h' : ∃ y ∈ E', y ∈ (μ.map f).support) :
    (condDist μ E h).map f = condDist (μ.map f) E' h' := by
  classical
  have hmass : (∑' a', if a' ∈ E then μ a' else 0) =
      ∑' b', if b' ∈ E' then (μ.map f) b' else 0 := by
    have hm : μ.toOuterMeasure E = (μ.map f).toOuterMeasure E' := by
      rw [PMF.toOuterMeasure_map_apply]
      congr 1; ext x; exact hE x
    simpa only [PMF.toOuterMeasure_apply, Set.indicator_apply] using hm
  ext y
  rw [condDist_eq_filter, condDist_eq_filter, PMF.map_apply, PMF.filter_apply]
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [tsum_eq_single x (fun a ha => ite_eq_right (fun heq => ha (hf heq.symm)))]
    simp only [↓reduceIte, PMF.filter_apply, Set.indicator_apply]
    have hmapx : (μ.map f) (f x) = μ x := by
      rw [PMF.map_apply,
        tsum_eq_single x (fun a ha => ite_eq_right (fun heq => ha (hf heq.symm)))]
      simp
    by_cases hxE : x ∈ E
    · have hfxE : f x ∈ E' := (hE x).mp hxE
      simp only [hxE, hfxE, ↓reduceIte, hmapx, hmass]
    · have hfxE : f x ∉ E' := fun hc => hxE ((hE x).mpr hc)
      simp only [hxE, hfxE, ↓reduceIte, zero_mul]
  · have hzero : (μ.map f) y = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro a; exact ite_eq_right (fun heq => hy ⟨a, heq.symm⟩)
    rw [tsum_eq_zero_iff.mpr (fun a => ite_eq_right (fun heq => hy ⟨a, heq.symm⟩))]
    simp [Set.indicator_apply, hzero]

/-! ### Boundedness of single-bit `χ²` and Lemma 4.7 (`lemma:closeness-linearitmic-Delta-test`) -/

/-- Slice-wise `χ²`-divergence over `{0, 1}^n` is at most `n`. -/
theorem slicewiseChiSq_le_dim {n : ℕ} (τ μ : PMF (Fin n → Bool)) :
    slicewiseDiv singleBitChiSq τ μ ≤ (n : ℝ) := by
  rw [slicewiseDiv_eq_sum]
  calc ∑ i : Fin n, ∑ w : Fin n → Bool,
          (τ w).toReal * singleBitChiSq (prefixCondBitProb τ i w) (prefixCondBitProb μ i w)
      ≤ ∑ _i : Fin n, ∑ w : Fin n → Bool, (τ w).toReal * 1 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun w _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact singleBitChiSq_le_one (prefixCondBitProb_mem_Icc τ i w)
          (prefixCondBitProb_mem_Icc μ i w)
    _ = (n : ℝ) := by
        have hsum : ∑ w : Fin n → Bool, (τ w).toReal = 1 := by
          have h1 : ∑ w : Fin n → Bool, τ w = 1 := by
            have hts := PMF.tsum_coe τ
            rwa [tsum_fintype] at hts
          rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
        simp [hsum]

/-- Unconditional binary prefix query of length `0`. -/
def uncondBinPrefixQuery (n : ℕ) : BinPrefixQuery n where
  len := 0
  hlen := Nat.zero_le n
  hlen_lt := id
  vals := Fin.elim0

/-- Binary prefix query conditioning on the length-`i` prefix of `w`. -/
def binPrefixQueryOf (n : ℕ) (i : Fin n) (w : Fin n → Bool) : BinPrefixQuery n where
  len := i.val
  hlen := le_of_lt i.isLt
  hlen_lt := fun _ => i.isLt
  vals j := w ⟨j.val, lt_trans j.isLt i.isLt⟩

/-- Binary marginal prefix query at coordinate `i` conditioned on the prefix of `w`. -/
def binMargPrefixQueryOf (n : ℕ) (i : Fin n) (w : Fin n → Bool) : BinMargPrefixQuery n where
  idx := i
  vals j := w ⟨j.val, lt_trans j.isLt i.isLt⟩

/-- Target index of `binMargPrefixQueryOf`. -/
theorem binMargPrefixQueryOf_idx (n : ℕ) (i : Fin n) (w : Fin n → Bool) :
    (binMargPrefixQueryOf n i w).idx = i := by rfl

/-- Prefix bit values of `binMargPrefixQueryOf`. -/
theorem binMargPrefixQueryOf_vals (n : ℕ) (i : Fin n) (w : Fin n → Bool)
    (j : Fin (binMargPrefixQueryOf n i w).idx.val) :
    (binMargPrefixQueryOf n i w).vals j =
      w ⟨j.val, lt_trans j.isLt (binMargPrefixQueryOf n i w).idx.isLt⟩ := by rfl

/-- Evaluating `binPrefixOracle` on `uncondBinPrefixQuery n` returns `τ.map some`. -/
theorem binPrefixOracle_uncond {n : ℕ} (τ : PMF (Fin n → Bool)) :
    binPrefixOracle τ (uncondBinPrefixQuery n) = τ.map some := by
  classical
  obtain ⟨x, hx⟩ := τ.support_nonempty
  have huniv : binSubcubeEvent (uncondBinPrefixQuery n).toSubcube = Set.univ := by
    ext y
    simp only [mem_binSubcubeEvent_iff, Set.mem_univ, iff_true]
    intro j b hj
    simp [binPrefixQuery_toSubcube_apply, uncondBinPrefixQuery] at hj
  have h : ∃ x ∈ binSubcubeEvent (uncondBinPrefixQuery n).toSubcube, x ∈ τ.support :=
    ⟨x, by rw [huniv]; trivial, hx⟩
  rw [binPrefixOracle_eq_subcube, binSubcubeOracle_of_exists τ _ h, condDist_eq_filter]
  congr 1
  exact Cslib.Probability.PMF.filter_eq_self_of_support_subset τ _ h (by simp [huniv])

private theorem binPrefixQueryOf_event {n : ℕ} (i : Fin n) (w : Fin n → Bool) :
    binSubcubeEvent (binPrefixQueryOf n i w).toSubcube = prefixEvent i.val w := by
  ext x
  simp only [mem_binSubcubeEvent_iff, mem_prefixEvent_iff, binPrefixQuery_toSubcube_apply,
    binPrefixQueryOf]
  constructor
  · intro h j hj
    exact h j (w j) (by simp [hj])
  · intro h j b hj
    split_ifs at hj with hlt
    · injection hj with hval; rw [← hval]; exact h j hlt

private theorem binMargPrefixQueryOf_event {n : ℕ} (i : Fin n) (w : Fin n → Bool) :
    binSubcubeEvent (binMargPrefixQueryOf n i w).toMargSubcube.cond = prefixEvent i.val w := by
  ext x
  simp only [mem_binSubcubeEvent_iff, mem_prefixEvent_iff, binMargPrefixQuery_toMargSubcube_cond,
    binMargPrefixQueryOf]
  constructor
  · intro h j hj
    exact h j (w j) (by simp [hj])
  · intro h j b hj
    split_ifs at hj with hlt
    · injection hj with hval; rw [← hval]; exact h j hlt

private theorem binPrefixOracle_of_support {n : ℕ} (τ : PMF (Fin n → Bool))
    (i : Fin n) (w : Fin n → Bool) (h : ∃ x ∈ prefixEvent i.val w, x ∈ τ.support) :
    (binPrefixOracle τ (binPrefixQueryOf n i w)).map (fun o => (o.map (· i)).getD false) =
      bernoulliPMF (prefixCondBitProb τ i w) (prefixCondBitProb_mem_Icc τ i w) := by
  have h' : ∃ x ∈ binSubcubeEvent (binPrefixQueryOf n i w).toSubcube, x ∈ τ.support := by
    rwa [binPrefixQueryOf_event]
  rw [binPrefixOracle_eq_subcube, binSubcubeOracle_of_exists τ _ h', PMF.map_comp]
  have hcond : condDist τ (binSubcubeEvent (binPrefixQueryOf n i w).toSubcube) h' =
      condDist τ (prefixEvent i.val w) h := by
    simp only [condDist_eq_filter]
    congr 1
    exact binPrefixQueryOf_event i w
  rw [hcond]
  have hcomp : ((fun o : Option (Fin n → Bool) => (o.map (· i)).getD false) ∘ some) = (· i) := rfl
  rw [hcomp]
  refine Cslib.Probability.PMF.ext_bool ?_
  simp only [bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply, ↓reduceIte]
  rw [prefixCondBitProb_of_some (prefixCondBit_of_exists τ i w h),
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

private theorem binMargPrefixOracle_of_exists {n : ℕ} (μ : PMF (Fin n → Bool))
    (i : Fin n) (w : Fin n → Bool) (h : ∃ x ∈ prefixEvent i.val w, x ∈ μ.support) :
    binMargPrefixOracle μ (binMargPrefixQueryOf n i w) =
      (bernoulliPMF (prefixCondBitProb μ i w) (prefixCondBitProb_mem_Icc μ i w)).map some := by
  have h' : ∃ x ∈ binSubcubeEvent (binMargPrefixQueryOf n i w).toMargSubcube.cond,
      x ∈ μ.support := by
    rwa [binMargPrefixQueryOf_event]
  rw [binMargPrefixOracle_eq_margSubcube, binMargSubcubeOracle_eq_map,
    binSubcubeOracle_of_exists μ _ h', PMF.map_comp]
  have hcond : condDist μ (binSubcubeEvent (binMargPrefixQueryOf n i w).toMargSubcube.cond) h' =
      condDist μ (prefixEvent i.val w) h := by
    simp only [condDist_eq_filter]
    congr 1
    exact binMargPrefixQueryOf_event i w
  rw [hcond, binMargPrefixQuery_toMargSubcube_idx]
  dsimp only [binMargPrefixQueryOf]
  have hcomp : Option.map (· i) ∘ (some : (Fin n → Bool) → Option (Fin n → Bool)) =
      some ∘ (· i) := rfl
  rw [hcomp, ← PMF.map_comp]
  congr 1
  refine Cslib.Probability.PMF.ext_bool ?_
  simp only [bernoulliPMF_eq_coin, Cslib.Probability.PMF.coin_apply, ↓reduceIte]
  rw [prefixCondBitProb_of_some (prefixCondBit_of_exists μ i w h),
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

private theorem binMargPrefixOracle_of_not_exists {n : ℕ} (μ : PMF (Fin n → Bool))
    (i : Fin n) (w : Fin n → Bool) (h : ¬∃ x ∈ prefixEvent i.val w, x ∈ μ.support) :
    binMargPrefixOracle μ (binMargPrefixQueryOf n i w) = PMF.pure none := by
  have h' : ¬∃ x ∈ binSubcubeEvent (binMargPrefixQueryOf n i w).toMargSubcube.cond, x ∈ μ.support :=
    by rwa [binMargPrefixQueryOf_event]
  rw [binMargPrefixOracle_eq_margSubcube, binMargSubcubeOracle_eq_map,
    binSubcubeOracle_of_not_exists μ _ h']
  simp [PMF.map]

/-- Single-bit oracle handler simulating `sampleSpec Bool ⊕ₒ sampleSpec Bool` at `(i, w)` using
binary prefix queries to `τ` and binary marginal prefix queries to `μ`. -/
def sliceBitHandler (n : ℕ) (i : Fin n) (w : Fin n → Bool) :
    (q : Unit ⊕ Unit) →
      ProbOracleComp (binPrefixSpec n ⊕ₒ binMargPrefixSpec n)
        ((sampleSpec Bool ⊕ₒ sampleSpec Bool) q)
  | .inl () => do
    let res : Option (Fin n → Bool) ←
      ProbOracleComp.query (spec := binPrefixSpec n ⊕ₒ binMargPrefixSpec n)
        (Sum.inl (binPrefixQueryOf n i w))
    pure ((res.map (· i)).getD false)
  | .inr () => do
    let res : Option Bool ←
      ProbOracleComp.query (spec := binPrefixSpec n ⊕ₒ binMargPrefixSpec n)
        (Sum.inr (binMargPrefixQueryOf n i w))
    pure (res.getD false)

private theorem isQueryBounded_sliceBitHandler (n : ℕ) (i : Fin n) (w : Fin n → Bool)
    (q : Unit ⊕ Unit) : (sliceBitHandler n i w q).IsQueryBounded 1 := by
  cases q with
  | inl u =>
    cases u
    exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  | inr u =>
    cases u
    exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Sampler program drawing `(i, w) ~ Unif(Fin n) × τ` using 1 unconditional prefix query. -/
def deltaSampleProg (n : ℕ) (hn : 0 < n) :
    ProbOracleComp (binPrefixSpec n ⊕ₒ binMargPrefixSpec n) (Fin n × (Fin n → Bool)) := do
  let i0 ← ProbOracleComp.sample (ProbComp.unifFin (n - 1))
  let i : Fin n := i0.cast (Nat.sub_add_cancel hn)
  let mw : Option (Fin n → Bool) ←
    ProbOracleComp.query (spec := binPrefixSpec n ⊕ₒ binMargPrefixSpec n)
      (Sum.inl (uncondBinPrefixQuery n))
  pure (i, mw.getD (fun _ => false))

/-- Black-box subprogram testing slice `(i, w)` at threshold `2⁻ᵗ`: probes `μ`'s marginal prefix
oracle first and rejects immediately if `none`, otherwise invokes `singleBitChiSqTest 2⁻ᵗ`. -/
noncomputable def deltaBoxProg (n : ℕ) (i : Fin n) (w : Fin n → Bool) (t : ℕ) :
    ProbOracleComp (binPrefixSpec n ⊕ₒ binMargPrefixSpec n) Bool := do
  let probe : Option Bool ←
    ProbOracleComp.query (spec := binPrefixSpec n ⊕ₒ binMargPrefixSpec n)
      (Sum.inr (binMargPrefixQueryOf n i w))
  match probe with
  | none => pure false
  | some _ => simProg (sliceBitHandler n i w) (singleBitChiSqTest ((2 : ℝ)⁻¹ ^ t))

/-- Handler translating Levin queries over `Fin n × (Fin n → Bool)` into binary prefix queries
to `τ` (left oracle) and binary marginal prefix queries to `μ` (right oracle). -/
noncomputable def deltaSimHandler (n : ℕ) (hn : 0 < n) :
    (q : LevinQuery (Fin n × (Fin n → Bool))) →
      ProbOracleComp (binPrefixSpec n ⊕ₒ binMargPrefixSpec n)
        (levinSpec (Fin n × (Fin n → Bool)) q)
  | .inl () => deltaSampleProg n hn
  | .inr ((i, w), t) => deltaBoxProg n i w t

private theorem isCostBounded_deltaSimHandler (n : ℕ) (hn : 0 < n)
    (q : LevinQuery (Fin n × (Fin n → Bool))) :
    (deltaSimHandler n hn q).IsQueryBounded
      (levinCost (Fin n × (Fin n → Bool)) 1 3073 q) := by
  cases q with
  | inl u =>
    cases u
    have h0 : (ProbOracleComp.sample
        (spec := binPrefixSpec n ⊕ₒ binMargPrefixSpec n)
        (ProbComp.unifFin (n - 1))).IsQueryBounded 0 :=
      ProbOracleComp.IsQueryBounded.sample _
    have h1 := ProbOracleComp.IsQueryBounded.query
      (spec := binPrefixSpec n ⊕ₒ binMargPrefixSpec n) (Sum.inl (uncondBinPrefixQuery n))
    have h : (deltaSampleProg n hn).IsQueryBounded (0 + (1 + 0)) :=
      h0.bind fun i0 => h1.bind fun mw =>
        .pure (i0.cast (Nat.sub_add_cancel hn), mw.getD (fun _ => false)) 0
    exact h.mono (by rw [levinCost_inl])
  | inr iwt =>
    rcases iwt with ⟨⟨i, w⟩, t⟩
    have hprobe := ProbOracleComp.IsQueryBounded.query
      (spec := binPrefixSpec n ⊕ₒ binMargPrefixSpec n) (Sum.inr (binMargPrefixQueryOf n i w))
    have hceil : Nat.ceil (24 / (2 : ℝ)⁻¹ ^ t) = 24 * 2 ^ t := by
      have heq : (24 : ℝ) / (2 : ℝ)⁻¹ ^ t = ((24 * 2 ^ t : ℕ) : ℝ) := by
        rw [inv_pow, div_inv_eq_mul]; push_cast; ring
      rw [heq, Nat.ceil_natCast]
    have hsim : (simProg (sliceBitHandler n i w)
        (singleBitChiSqTest ((2 : ℝ)⁻¹ ^ t))).IsQueryBounded (3072 * 2 ^ t) := by
      have hq := isQueryBounded_simProg (isQueryBounded_singleBitChiSqTest ((2 : ℝ)⁻¹ ^ t))
        (isQueryBounded_sliceBitHandler n i w)
      rw [hceil] at hq
      exact hq.mono (by omega)
    have h : (deltaBoxProg n i w t).IsQueryBounded (1 + 3072 * 2 ^ t) :=
      hprobe.bind fun probe => by
        cases probe
        · exact .pure false (3072 * 2 ^ t)
        · exact hsim
    have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    exact h.mono (by rw [levinCost_inr]; omega)

/-- Product distribution `Unif(Fin n) × τ` over `Fin n × (Fin n → Bool)`. -/
private noncomputable def unifIdxSampleDist (n : ℕ) (hn : 0 < n) (τ : PMF (Fin n → Bool)) :
    PMF (Fin n × (Fin n → Bool)) :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin n)).bind fun i => τ.map (i, ·)

private theorem unifIdxSampleDist_apply (n : ℕ) (hn : 0 < n) (τ : PMF (Fin n → Bool))
    (i : Fin n) (w : Fin n → Bool) :
    unifIdxSampleDist n hn τ (i, w) = ((n : ENNReal)⁻¹) * τ w := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold unifIdxSampleDist
  rw [PMF.bind_apply, tsum_eq_single i]
  · simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    congr 1
    rw [PMF.map_apply, tsum_eq_single w]
    · simp
    · intro w' hw'; exact ite_eq_right (fun h => hw' (Prod.mk.inj h).2.symm)
  · intro j hj
    have h0 : (τ.map (j, ·)) (i, w) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      exact fun w' => ite_eq_right (fun h => hj (Prod.mk.inj h).1.symm)
    simp [h0]

private theorem unifIdxSampleDist_support (n : ℕ) (hn : 0 < n) (τ : PMF (Fin n → Bool))
    (iw : Fin n × (Fin n → Bool)) :
    iw ∈ (unifIdxSampleDist n hn τ).support → iw.2 ∈ τ.support := by
  intro hmem
  rcases iw with ⟨i, w⟩
  rw [PMF.mem_support_iff, unifIdxSampleDist_apply] at hmem
  rw [PMF.mem_support_iff]
  intro h0
  exact hmem (by simp [h0])

private theorem evalOracle_deltaSampleProg (n : ℕ) (hn : 0 < n)
    (τ : PMF (Fin n → Bool)) (Oμ : (q : BinMargPrefixQuery n) → PMF (Option Bool)) :
    evalOracle (OracleComp.sumHandler (binPrefixOracle τ) Oμ) (deltaSampleProg n hn) =
      unifIdxSampleDist n hn τ := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [deltaSampleProg, evalOracle_bind, evalOracle_sample, evalOracle_query,
    OracleComp.sumHandler, binPrefixOracle_uncond]
  have hunif : (ProbComp.eval (ProbComp.unifFin (n - 1))).map
      (fun i0 : Fin (n - 1 + 1) => i0.cast (Nat.sub_add_cancel hn)) =
      Cslib.Probability.PMF.uniformOfFintype (Fin n) := by
    ext i
    rw [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    have hpre : i = (i.cast (Nat.sub_add_cancel hn).symm).cast (Nat.sub_add_cancel hn) := by
      ext; rfl
    rw [tsum_eq_single (i.cast (Nat.sub_add_cancel hn).symm)]
    · simp only [← hpre, ↓reduceIte, ProbComp.eval_unifFin,
        Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.sub_add_cancel hn]
    · intro j hj
      exact ite_eq_right (fun heq => hj (by ext; simpa using congrArg Fin.val heq.symm))
  rw [unifIdxSampleDist, ← hunif, PMF.bind_map]
  congr 1; funext i0
  rw [PMF.bind_map]
  simp only [Function.comp_def, evalOracle_pure, Option.getD_some]
  rfl

private theorem evalOracle_deltaBoxProg_of_exists (n : ℕ)
    (τ μ : PMF (Fin n → Bool)) (Oμ : (q : BinMargPrefixQuery n) → PMF (Option Bool))
    (i : Fin n) (w : Fin n → Bool) (t : ℕ)
    (hOμ : Oμ (binMargPrefixQueryOf n i w) = binMargPrefixOracle μ (binMargPrefixQueryOf n i w))
    (hτ : ∃ x ∈ prefixEvent i.val w, x ∈ τ.support)
    (hμ : ∃ x ∈ prefixEvent i.val w, x ∈ μ.support) :
    evalOracle (OracleComp.sumHandler (binPrefixOracle τ) Oμ) (deltaBoxProg n i w t) =
      evalOracle
        (OracleComp.sumHandler
          (sampleOracle (bernoulliPMF (prefixCondBitProb τ i w) (prefixCondBitProb_mem_Icc τ i w)))
          (sampleOracle (bernoulliPMF (prefixCondBitProb μ i w) (prefixCondBitProb_mem_Icc μ i w))))
        (singleBitChiSqTest ((2 : ℝ)⁻¹ ^ t)) := by
  simp only [deltaBoxProg, evalOracle_bind, evalOracle_query, OracleComp.sumHandler, hOμ,
    binMargPrefixOracle_of_exists μ i w hμ, PMF.bind_map]
  have hconst : ∀ _b : Bool,
      evalOracle (OracleComp.sumHandler (binPrefixOracle τ) Oμ)
        (simProg (sliceBitHandler n i w) (singleBitChiSqTest ((2 : ℝ)⁻¹ ^ t))) =
      evalOracle
        (OracleComp.sumHandler
          (sampleOracle (bernoulliPMF (prefixCondBitProb τ i w) (prefixCondBitProb_mem_Icc τ i w)))
          (sampleOracle (bernoulliPMF (prefixCondBitProb μ i w) (prefixCondBitProb_mem_Icc μ i w))))
        (singleBitChiSqTest ((2 : ℝ)⁻¹ ^ t)) := by
    intro _
    rw [evalOracle_simProg]
    refine evalOracle_congr (fun q => ?_) _
    cases q with
    | inl u =>
      cases u
      simp only [sliceBitHandler, evalOracle_bind, evalOracle_query, evalOracle_pure,
        OracleComp.sumHandler, sampleOracle_apply]
      change (binPrefixOracle τ (binPrefixQueryOf n i w)).map
          (fun o => (o.map (· i)).getD false) = _
      exact binPrefixOracle_of_support τ i w hτ
    | inr u =>
      cases u
      simp only [sliceBitHandler, evalOracle_bind, evalOracle_query, evalOracle_pure,
        OracleComp.sumHandler, sampleOracle_apply, hOμ, binMargPrefixOracle_of_exists μ i w hμ]
      rw [PMF.bind_map]
      dsimp only [Function.comp_def, Option.getD_some]
      exact PMF.bind_pure _
  have hfn : (fun _ : Bool =>
      evalOracle (OracleComp.sumHandler (binPrefixOracle τ) Oμ)
        (simProg (sliceBitHandler n i w) (singleBitChiSqTest ((2 : ℝ)⁻¹ ^ t)))) =
      fun _ : Bool =>
        evalOracle
          (OracleComp.sumHandler
            (sampleOracle (bernoulliPMF (prefixCondBitProb τ i w)
              (prefixCondBitProb_mem_Icc τ i w)))
            (sampleOracle (bernoulliPMF (prefixCondBitProb μ i w)
              (prefixCondBitProb_mem_Icc μ i w))))
          (singleBitChiSqTest ((2 : ℝ)⁻¹ ^ t)) := funext hconst
  dsimp only [Function.comp_def]
  rw [hfn, PMF.bind_const]

private theorem evalOracle_deltaBoxProg_of_not_exists (n : ℕ)
    (τ μ : PMF (Fin n → Bool)) (Oμ : (q : BinMargPrefixQuery n) → PMF (Option Bool))
    (i : Fin n) (w : Fin n → Bool) (t : ℕ)
    (hOμ : Oμ (binMargPrefixQueryOf n i w) = binMargPrefixOracle μ (binMargPrefixQueryOf n i w))
    (hμ : ¬∃ x ∈ prefixEvent i.val w, x ∈ μ.support) :
    evalOracle (OracleComp.sumHandler (binPrefixOracle τ) Oμ) (deltaBoxProg n i w t) =
      PMF.pure false := by
  simp only [deltaBoxProg, evalOracle_bind, evalOracle_query, OracleComp.sumHandler, hOμ,
    binMargPrefixOracle_of_not_exists μ i w hμ, PMF.pure_bind, evalOracle_pure]

/-- Explicit slice-wise `χ²` tester (`lemma:closeness-linearitmic-Delta-test`, `main.tex:391-406`).
Accepts trivially with `0` queries if `n = 0` or `ρ > n`, and otherwise simulates Levin's
work-balance algorithm (`levinProg`) with `ε_lev = ρ / n`. -/
noncomputable def slicewiseChiSqTest (n : ℕ) (ρ : ℝ) :
    ProbOracleComp (binPrefixSpec n ⊕ₒ binMargPrefixSpec n) Bool :=
  if h : 0 < n ∧ ρ ≤ (n : ℝ) then
    simProg (deltaSimHandler n h.1)
      (levinProg (Fin n × (Fin n → Bool)) 1 3073 (ρ / (n : ℝ)))
  else
    pure true

/-- Worst-case query budget of `slicewiseChiSqTest n ρ`. -/
noncomputable def slicewiseChiSqBudget (n : ℕ) (ρ : ℝ) : ℕ :=
  if 0 < n ∧ ρ ≤ (n : ℝ) then
    levinBudget 1 3073 (ρ / (n : ℝ))
  else
    0

/-- Query bound for `slicewiseChiSqTest n ρ`. -/
theorem isQueryBounded_slicewiseChiSqTest (n : ℕ) (ρ : ℝ) :
    (slicewiseChiSqTest n ρ).IsQueryBounded (slicewiseChiSqBudget n ρ) := by
  unfold slicewiseChiSqTest slicewiseChiSqBudget
  split_ifs with h
  · exact isCostBounded_simProg (isCostBounded_levinProg _ 1 3073 (ρ / (n : ℝ)))
      (isCostBounded_deltaSimHandler n h.1)
  · exact .pure true 0

private theorem delta_levin_oracle_eq (n : ℕ) (hn : 0 < n) (τ : PMF (Fin n → Bool))
    (Oμ : (q : BinMargPrefixQuery n) → PMF (Option Bool)) :
    (fun q => evalOracle (OracleComp.sumHandler (binPrefixOracle τ) Oμ)
        (deltaSimHandler n hn q)) =
      levinOracle (unifIdxSampleDist n hn τ)
        (fun y t => evalOracle (OracleComp.sumHandler (binPrefixOracle τ) Oμ)
          (deltaBoxProg n y.1 y.2 t)) := by
  funext q
  cases q with
  | inl u => cases u; rw [levinOracle_inl]; exact evalOracle_deltaSampleProg n hn τ Oμ
  | inr yt => rcases yt with ⟨⟨i, w⟩, t⟩; rw [levinOracle_inr]; rfl

private theorem delta_box_complete (n : ℕ) (hn : 0 < n) (τ : PMF (Fin n → Bool))
    (Oμ : (q : BinMargPrefixQuery n) → PMF (Option Bool))
    (hagree : ∀ (i : Fin n) (w : Fin n → Bool), w ∈ τ.support →
      Oμ (binMargPrefixQueryOf n i w) = binMargPrefixOracle τ (binMargPrefixQueryOf n i w))
    (y : Fin n × (Fin n → Bool)) (hy : y ∈ (unifIdxSampleDist n hn τ).support) (t : ℕ) :
    (2 / 3 : ℝ) ≤ (evalOracle (OracleComp.sumHandler (binPrefixOracle τ) Oμ)
      (deltaBoxProg n y.1 y.2 t) true).toReal := by
  rcases y with ⟨i, w⟩
  have hw : w ∈ τ.support := unifIdxSampleDist_support n hn τ (i, w) hy
  have hex : ∃ x ∈ prefixEvent i.val w, x ∈ τ.support :=
    ⟨w, (mem_prefixEvent_iff _ _ _).mpr fun _ _ => rfl, hw⟩
  rw [evalOracle_deltaBoxProg_of_exists n τ τ Oμ i w t (hagree i w hw) hex hex,
    ← acceptProb_eq_toReal]
  exact (single_bit_chi_square_test ((2 : ℝ)⁻¹ ^ t) (by positivity)).2.1
    (prefixCondBitProb τ i w) (prefixCondBitProb_mem_Icc τ i w)

private theorem delta_box_sound (n : ℕ) (hn : 0 < n) (τ μ : PMF (Fin n → Bool))
    (Oμ : (q : BinMargPrefixQuery n) → PMF (Option Bool))
    (hagree : ∀ (i : Fin n) (w : Fin n → Bool), w ∈ τ.support →
      Oμ (binMargPrefixQueryOf n i w) = binMargPrefixOracle μ (binMargPrefixQueryOf n i w))
    (y : Fin n × (Fin n → Bool)) (hy : y ∈ (unifIdxSampleDist n hn τ).support) (t : ℕ)
    (hfy : (2 : ℝ)⁻¹ ^ t <
      singleBitChiSq (prefixCondBitProb τ y.1 y.2) (prefixCondBitProb μ y.1 y.2)) :
    (evalOracle (OracleComp.sumHandler (binPrefixOracle τ) Oμ)
      (deltaBoxProg n y.1 y.2 t) true).toReal ≤ 1 / 3 := by
  rcases y with ⟨i, w⟩
  have hw : w ∈ τ.support := unifIdxSampleDist_support n hn τ (i, w) hy
  have hτex : ∃ x ∈ prefixEvent i.val w, x ∈ τ.support :=
    ⟨w, (mem_prefixEvent_iff _ _ _).mpr fun _ _ => rfl, hw⟩
  by_cases hμex : ∃ x ∈ prefixEvent i.val w, x ∈ μ.support
  · rw [evalOracle_deltaBoxProg_of_exists n τ μ Oμ i w t (hagree i w hw) hτex hμex,
      ← acceptProb_eq_toReal]
    exact (single_bit_chi_square_test ((2 : ℝ)⁻¹ ^ t) (by positivity)).2.2
      (prefixCondBitProb τ i w) (prefixCondBitProb μ i w)
      (prefixCondBitProb_mem_Icc τ i w) (prefixCondBitProb_mem_Icc μ i w) hfy
  · rw [evalOracle_deltaBoxProg_of_not_exists n τ μ Oμ i w t (hagree i w hw) hμex]
    simp

private theorem unifIdxSampleDist_expect_chiSq (n : ℕ) (hn : 0 < n) (τ μ : PMF (Fin n → Bool)) :
    ∑ y : Fin n × (Fin n → Bool), (unifIdxSampleDist n hn τ y).toReal *
        singleBitChiSq (prefixCondBitProb τ y.1 y.2) (prefixCondBitProb μ y.1 y.2) =
      slicewiseDiv singleBitChiSq τ μ / (n : ℝ) := by
  rw [Fintype.sum_prod_type, slicewiseDiv_eq_sum, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [unifIdxSampleDist_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  ring

/-- Completeness and soundness of `slicewiseChiSqTest n ρ` whenever the right oracle `Oμ` agrees
with `binMargPrefixOracle μ` on every prefix query `(i, w)` with `w ∈ τ.support`. -/
theorem slicewiseChiSqTest_correct_of_supported_right (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (τ μ : PMF (Fin n → Bool)) (Oμ : (q : BinMargPrefixQuery n) → PMF (Option Bool))
    (hagree : ∀ (i : Fin n) (w : Fin n → Bool), w ∈ τ.support →
      Oμ (binMargPrefixQueryOf n i w) = binMargPrefixOracle μ (binMargPrefixQueryOf n i w)) :
    (slicewiseDiv singleBitChiSq τ μ = 0 →
      (2 / 3 : ℝ) ≤
        acceptProb (OracleComp.sumHandler (binPrefixOracle τ) Oμ) (slicewiseChiSqTest n ρ)) ∧
    (ρ < slicewiseDiv singleBitChiSq τ μ →
      acceptProb (OracleComp.sumHandler (binPrefixOracle τ) Oμ) (slicewiseChiSqTest n ρ) ≤
        1 / 3) := by
  constructor
  · intro hzero
    unfold slicewiseChiSqTest
    split_ifs with h
    · have hτμ : τ = μ := slicewiseChiSq_eq_zero_iff.mp hzero
      subst hτμ
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h.1
      obtain ⟨_, _, hcomp, _⟩ := levin_work_balance (Y := Fin n × (Fin n → Bool)) 1 3073
        (div_pos hρ hn_pos) ((div_le_one hn_pos).mpr h.2)
      rw [acceptProb_eq_toReal, evalOracle_simProg, delta_levin_oracle_eq, ← acceptProb_eq_toReal]
      exact hcomp _ _ fun y hy t _ => delta_box_complete n h.1 τ Oμ hagree y hy t
    · simp [acceptProb_eq_toReal]; norm_num
  · intro hgt
    unfold slicewiseChiSqTest
    split_ifs with h
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h.1
      obtain ⟨_, _, _, hsound⟩ := levin_work_balance (Y := Fin n × (Fin n → Bool)) 1 3073
        (div_pos hρ hn_pos) ((div_le_one hn_pos).mpr h.2)
      rw [acceptProb_eq_toReal, evalOracle_simProg, delta_levin_oracle_eq, ← acceptProb_eq_toReal]
      refine hsound _ _
        (fun iw => singleBitChiSq (prefixCondBitProb τ iw.1 iw.2) (prefixCondBitProb μ iw.1 iw.2))
        (fun ⟨i, w⟩ => singleBitChiSq_le_one (prefixCondBitProb_mem_Icc τ i w)
          (prefixCondBitProb_mem_Icc μ i w))
        (by rw [unifIdxSampleDist_expect_chiSq]; exact div_lt_div_of_pos_right hgt hn_pos)
        fun y hy t _ hfy => delta_box_sound n h.1 τ μ Oμ hagree y hy t hfy
    · exfalso
      have hle := slicewiseChiSq_le_dim τ μ
      by_cases hn0 : 0 < n
      · have : (n : ℝ) < ρ := not_le.mp fun hc => h ⟨hn0, hc⟩
        linarith
      · have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
        subst hn_eq
        simp only [Nat.cast_zero] at hle
        linarith

/-- **Lemma 4.7** (`lemma:closeness-linearitmic-Delta-test`, `main.tex:391-406`):
for every `n : ℕ` and `ρ > 0`, `slicewiseChiSqTest n ρ` distinguishes `Δ_{χ²}(τ, μ) = 0` from
`Δ_{χ²}(τ, μ) > ρ` with probability at least `2 / 3` using at most `slicewiseChiSqBudget n ρ`
binary prefix and marginal prefix queries, where for `0 < ρ ≤ n`,
`slicewiseChiSqBudget n ρ ≤ 84962413 * (n / ρ) * log₂(4 n / ρ)`. -/
theorem closeness_linearithmic_delta_test (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    (slicewiseChiSqTest n ρ).IsQueryBounded (slicewiseChiSqBudget n ρ) ∧
      (0 < n → ρ ≤ (n : ℝ) →
        (slicewiseChiSqBudget n ρ : ℝ) ≤
          (84962413 : ℝ) * (((n : ℝ) / ρ) * Real.logb 2 (4 * (n : ℝ) / ρ))) ∧
      (∀ τ μ : PMF (Fin n → Bool),
        slicewiseDiv singleBitChiSq τ μ = 0 →
        (2 / 3 : ℝ) ≤
          acceptProb (OracleComp.sumHandler (binPrefixOracle τ) (binMargPrefixOracle μ))
            (slicewiseChiSqTest n ρ)) ∧
      (∀ τ μ : PMF (Fin n → Bool),
        ρ < slicewiseDiv singleBitChiSq τ μ →
        acceptProb (OracleComp.sumHandler (binPrefixOracle τ) (binMargPrefixOracle μ))
          (slicewiseChiSqTest n ρ) ≤ 1 / 3) := by
  refine ⟨isQueryBounded_slicewiseChiSqTest n ρ, ?_,
    fun τ μ => (slicewiseChiSqTest_correct_of_supported_right n hρ τ μ _ (fun _ _ _ => rfl)).1,
    fun τ μ => (slicewiseChiSqTest_correct_of_supported_right n hρ τ μ _ (fun _ _ _ => rfl)).2⟩
  intro hn hρn
  have h : 0 < n ∧ ρ ≤ (n : ℝ) := ⟨hn, hρn⟩
  rw [slicewiseChiSqBudget, ite_eq_left h]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hε0 : 0 < ρ / (n : ℝ) := div_pos hρ hn_pos
  have hε1 : ρ / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hρn
  have hB := levinBudget_le 1 3073 hε0 hε1
  have h1 : 1 / (ρ / (n : ℝ)) = (n : ℝ) / ρ := by field_simp [ne_of_gt hρ, ne_of_gt hn_pos]
  have h4 : 4 / (ρ / (n : ℝ)) = 4 * (n : ℝ) / ρ := by
    field_simp [ne_of_gt hρ, ne_of_gt hn_pos]
  rw [h1, h4] at hB
  norm_num at hB ⊢
  linarith

/-! ### Theorem 3.1 (`th:closeness-linearithmic`) and Appendix Algorithm 3 -/

/-- Threshold parameter `ρ(n, ε) = ε² / (24 log₂(2n / ε))` from `main.tex:413`. -/
noncomputable def equivThreshold (n : ℕ) (ε : ℝ) : ℝ :=
  ε ^ 2 / (24 * Real.logb 2 (2 * (n : ℝ) / ε))

/-- Near-linear binary equivalence tester (`th:closeness-linearithmic`, `main.tex:241, 410-414`).
Accepts trivially with `0` queries if `n = 0` or `ε ≥ 1`; otherwise invokes
`slicewiseChiSqTest n (equivThreshold n ε)`. -/
noncomputable def binEquivTest (n : ℕ) (ε : ℝ) :
    ProbOracleComp (binPrefixSpec n ⊕ₒ binMargPrefixSpec n) Bool :=
  if 0 < n ∧ ε ≤ 1 then
    slicewiseChiSqTest n (equivThreshold n ε)
  else
    pure true

/-- Worst-case query budget of `binEquivTest n ε`. -/
noncomputable def binEquivBudget (n : ℕ) (ε : ℝ) : ℕ :=
  if 0 < n ∧ ε ≤ 1 then
    slicewiseChiSqBudget n (equivThreshold n ε)
  else
    0

private theorem equivThreshold_bounds {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < equivThreshold n ε ∧ equivThreshold n ε ≤ (n : ℝ) ∧
      1 ≤ Real.logb 2 (2 * (n : ℝ) / ε) ∧
      Real.logb 2 (4 * (n : ℝ) / equivThreshold n ε) ≤
        10 * Real.logb 2 (2 * (n : ℝ) / ε) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have harg : (2 : ℝ) ≤ 2 * (n : ℝ) / ε := by
    rw [le_div_iff₀ hε0]; nlinarith
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (2 * (n : ℝ) / ε) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    norm_num; linarith
  have hρ0 : 0 < equivThreshold n ε := by
    unfold equivThreshold; positivity
  have hρn : equivThreshold n ε ≤ (n : ℝ) := by
    unfold equivThreshold
    rw [div_le_iff₀ (by positivity)]
    have hsq : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hlog_bound : Real.logb 2 (4 * (n : ℝ) / equivThreshold n ε) ≤
      10 * Real.logb 2 (2 * (n : ℝ) / ε) := by
    set X := 2 * (n : ℝ) / ε
    have hX2 : (2 : ℝ) ≤ X := harg
    have hlogX_le_X : Real.logb 2 X ≤ X := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h1 : Real.log (X / 2) ≤ X / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have hlogX : Real.log X = Real.log 2 + Real.log (X / 2) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        congr 1; ring
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      nlinarith
    have hratio : 4 * (n : ℝ) / equivThreshold n ε ≤ X ^ (10 : ℕ) := by
      have hrew : 4 * (n : ℝ) / equivThreshold n ε =
          96 * ((n : ℝ) / ε ^ 2) * Real.logb 2 X := by
        unfold equivThreshold
        change 4 * (n : ℝ) / (ε ^ 2 / (24 * Real.logb 2 X)) =
          96 * ((n : ℝ) / ε ^ 2) * Real.logb 2 X
        field_simp [ne_of_gt hε0, show Real.logb 2 X ≠ 0 by linarith]
        ring
      have hXsq : (n : ℝ) / ε ^ 2 ≤ X ^ (2 : ℕ) := by
        have hX2_eq : X ^ (2 : ℕ) = 4 * (n : ℝ) ^ 2 / ε ^ 2 := by dsimp only [X]; ring
        rw [hX2_eq]
        exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg ε)
      have h96 : (96 : ℝ) ≤ X ^ (7 : ℕ) := by
        calc (96 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
          _ ≤ X ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) hX2 7
      rw [hrew]
      calc 96 * ((n : ℝ) / ε ^ 2) * Real.logb 2 X
          ≤ X ^ (7 : ℕ) * X ^ (2 : ℕ) * X := by
            refine mul_le_mul (mul_le_mul h96 hXsq (by positivity) (by positivity))
              hlogX_le_X (by positivity) (by positivity)
        _ = X ^ (10 : ℕ) := by ring
    calc Real.logb 2 (4 * (n : ℝ) / equivThreshold n ε)
        ≤ Real.logb 2 (X ^ (10 : ℕ)) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) hratio
      _ = 10 * Real.logb 2 X := by rw [Real.logb_pow]; norm_num
  exact ⟨hρ0, hρn, hlog1, hlog_bound⟩

private theorem equivThreshold_lt_slicewiseChiSq {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε0 : 0 < ε) {τ μ : PMF (Fin n → Bool)} (hfar : ε < tvDist τ μ) :
    equivThreshold n ε < slicewiseDiv singleBitChiSq τ μ := by
  have hne : τ ≠ μ := by
    intro h; subst h; rw [tvDist_eq_zero_iff.mpr rfl] at hfar; linarith
  have hd_pos : 0 < tvDist τ μ := lt_trans hε0 hfar
  have hd_le : tvDist τ μ ≤ 1 := tvDist_le_one τ μ
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have harg_d : (2 : ℝ) ≤ 2 * (n : ℝ) / tvDist τ μ := by
    rw [le_div_iff₀ hd_pos]; nlinarith
  have hlog_d_pos : 0 < Real.logb 2 (2 * (n : ℝ) / tvDist τ μ) := by
    rw [Real.logb_pos_iff one_lt_two (by positivity)]; linarith
  have harg_lt : 2 * (n : ℝ) / tvDist τ μ < 2 * (n : ℝ) / ε :=
    div_lt_div_of_pos_left (by positivity) hε0 hfar
  have hlog_lt : Real.logb 2 (2 * (n : ℝ) / tvDist τ μ) <
      Real.logb 2 (2 * (n : ℝ) / ε) :=
    Real.logb_lt_logb one_lt_two (by positivity) harg_lt
  have hlog_e_pos : 0 < Real.logb 2 (2 * (n : ℝ) / ε) := lt_trans hlog_d_pos hlog_lt
  have hsq_lt : ε ^ 2 < tvDist τ μ ^ 2 := by nlinarith
  have hstrict : equivThreshold n ε <
      tvDist τ μ ^ 2 / (24 * Real.logb 2 (2 * (n : ℝ) / tvDist τ μ)) := by
    unfold equivThreshold
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact lt_of_lt_of_le hstrict (slicewiseChiSq_ge_tvDist_sq_div hne)

/-- Correctness of `binEquivTest n ε` whenever the right oracle `Oμ` agrees with
`binMargPrefixOracle μ` on every prefix query `(i, w)` with `w ∈ τ.support`. -/
theorem binEquivTest_correct_of_supported_right (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (τ μ : PMF (Fin n → Bool)) (Oμ : (q : BinMargPrefixQuery n) → PMF (Option Bool))
    (hagree : ∀ (i : Fin n) (w : Fin n → Bool), w ∈ τ.support →
      Oμ (binMargPrefixQueryOf n i w) = binMargPrefixOracle μ (binMargPrefixQueryOf n i w)) :
    (τ = μ → (2 / 3 : ℝ) ≤
      acceptProb (OracleComp.sumHandler (binPrefixOracle τ) Oμ) (binEquivTest n ε)) ∧
    (ε < tvDist τ μ →
      acceptProb (OracleComp.sumHandler (binPrefixOracle τ) Oμ) (binEquivTest n ε) ≤ 1 / 3) := by
  constructor
  · intro heq
    unfold binEquivTest
    split_ifs with h
    · obtain ⟨hρ0, _, _, _⟩ := equivThreshold_bounds h.1 hε h.2
      exact (slicewiseChiSqTest_correct_of_supported_right n hρ0 τ μ Oμ hagree).1
        (slicewiseChiSq_self heq)
    · simp [acceptProb_eq_toReal]; norm_num
  · intro hfar
    unfold binEquivTest
    split_ifs with h
    · obtain ⟨hρ0, _, _, _⟩ := equivThreshold_bounds h.1 hε h.2
      exact (slicewiseChiSqTest_correct_of_supported_right n hρ0 τ μ Oμ hagree).2
        (equivThreshold_lt_slicewiseChiSq h.1 hε hfar)
    · exfalso
      by_cases hn0 : 0 < n
      · have h1 : 1 < ε := not_le.mp fun hc => h ⟨hn0, hc⟩
        linarith [tvDist_le_one τ μ]
      · have hneq : n = 0 := Nat.eq_zero_of_not_pos hn0
        subst hneq
        rw [pmf_fin_zero_eq τ μ, tvDist_eq_zero_iff.mpr rfl] at hfar
        linarith

/-- **Theorem 3.1** (`th:closeness-linearithmic`, `main.tex:241, 410-414`):
for every `n : ℕ` and `ε > 0`, `binEquivTest n ε` is an `ε`-equivalence tester over `{0, 1}^n`
using `binPrefixOracle` for `τ` and `binMargPrefixOracle` for `μ`, with worst-case query
complexity `binEquivBudget n ε ≤ 20390979120 * (n / ε²) * log₂(2n / ε)²` (`Õ(n / ε²)`) for all
`n ≥ 1` and `0 < ε ≤ 1`. -/
theorem closeness_linearithmic (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsEquivTester (binPrefixOracle (n := n)) (binMargPrefixOracle (n := n))
        ε (binEquivTest n ε) ∧
      (binEquivTest n ε).IsQueryBounded (binEquivBudget n ε) ∧
      (0 < n → ε ≤ 1 →
        (binEquivBudget n ε : ℝ) ≤
          (20390979120 : ℝ) * (((n : ℝ) / ε ^ 2) * Real.logb 2 (2 * (n : ℝ) / ε) ^ 2)) := by
  refine ⟨⟨fun τ => (binEquivTest_correct_of_supported_right n hε τ τ _
        (fun _ _ _ => rfl)).1 rfl,
      fun τ μ => (binEquivTest_correct_of_supported_right n hε τ μ _
        (fun _ _ _ => rfl)).2⟩, ?_, ?_⟩
  · unfold binEquivTest binEquivBudget
    split_ifs
    · exact isQueryBounded_slicewiseChiSqTest n (equivThreshold n ε)
    · exact .pure true 0
  · intro hn hε1
    have h : 0 < n ∧ ε ≤ 1 := ⟨hn, hε1⟩
    rw [binEquivBudget, ite_eq_left h]
    obtain ⟨hρ0, hρn, hlog1, hlog_bound⟩ := equivThreshold_bounds hn hε hε1
    have hB := (closeness_linearithmic_delta_test n hρ0).2.1 hn hρn
    have hnρ : (n : ℝ) / equivThreshold n ε =
        24 * ((n : ℝ) / ε ^ 2) * Real.logb 2 (2 * (n : ℝ) / ε) := by
      unfold equivThreshold
      field_simp [ne_of_gt hε, show Real.logb 2 (2 * (n : ℝ) / ε) ≠ 0 by linarith]
    rw [hnρ] at hB
    have hprod : 24 * ((n : ℝ) / ε ^ 2) * Real.logb 2 (2 * (n : ℝ) / ε) *
        Real.logb 2 (4 * (n : ℝ) / equivThreshold n ε) ≤
        240 * (((n : ℝ) / ε ^ 2) * Real.logb 2 (2 * (n : ℝ) / ε) ^ 2) := by
      calc _ ≤ 24 * ((n : ℝ) / ε ^ 2) * Real.logb 2 (2 * (n : ℝ) / ε) *
            (10 * Real.logb 2 (2 * (n : ℝ) / ε)) :=
          mul_le_mul_of_nonneg_left hlog_bound (by positivity)
        _ = 240 * (((n : ℝ) / ε ^ 2) * Real.logb 2 (2 * (n : ℝ) / ε) ^ 2) := by ring
    nlinarith

/-- Explicit Appendix **Algorithm 3** (`alg:equivalence-linearithmic`, `main.tex:971-992`),
instantiating Appendix Algorithm 1 (`levinAlg1`) with the repaired threshold
`ρ = ε² / (24 log₂(2n / ε))` (`main.tex:984` prints `log(ε / 2n)` instead of `log(2n / ε)`). -/
noncomputable def binEquivAlg3 (n : ℕ) (ε : ℝ) :
    ProbOracleComp (binPrefixSpec n ⊕ₒ binMargPrefixSpec n) Bool :=
  if h : 0 < n ∧ ε ≤ 1 then
    simProg (deltaSimHandler n h.1)
      (levinAlg1 (Fin n × (Fin n → Bool)) (equivThreshold n ε / (n : ℝ)))
  else
    pure true

/-- Worst-case query budget of `binEquivAlg3 n ε`. -/
noncomputable def binEquivAlg3Budget (n : ℕ) (ε : ℝ) : ℕ :=
  if 0 < n ∧ ε ≤ 1 then
    levinAlg1Budget 1 3073 (equivThreshold n ε / (n : ℝ))
  else
    0

/-- Correctness of `binEquivAlg3 n ε` whenever the right oracle `Oμ` agrees with
`binMargPrefixOracle μ` on every prefix query `(i, w)` with `w ∈ τ.support`. -/
theorem binEquivAlg3_correct_of_supported_right (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (τ μ : PMF (Fin n → Bool)) (Oμ : (q : BinMargPrefixQuery n) → PMF (Option Bool))
    (hagree : ∀ (i : Fin n) (w : Fin n → Bool), w ∈ τ.support →
      Oμ (binMargPrefixQueryOf n i w) = binMargPrefixOracle μ (binMargPrefixQueryOf n i w)) :
    (τ = μ → (2 / 3 : ℝ) ≤
      acceptProb (OracleComp.sumHandler (binPrefixOracle τ) Oμ) (binEquivAlg3 n ε)) ∧
    (ε < tvDist τ μ →
      acceptProb (OracleComp.sumHandler (binPrefixOracle τ) Oμ) (binEquivAlg3 n ε) ≤ 1 / 3) := by
  constructor
  · intro heq
    subst heq
    unfold binEquivAlg3
    split_ifs with h
    · obtain ⟨hρ0, hρn, _, _⟩ := equivThreshold_bounds h.1 hε h.2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h.1
      obtain ⟨_, _, hcomp, _⟩ := levinAlg1_correct (Y := Fin n × (Fin n → Bool)) 1 3073
        (div_pos hρ0 hn_pos) ((div_le_one hn_pos).mpr hρn)
      rw [acceptProb_eq_toReal, evalOracle_simProg, delta_levin_oracle_eq, ← acceptProb_eq_toReal]
      exact hcomp _ _ fun y hy t _ => delta_box_complete n h.1 τ Oμ hagree y hy t
    · simp [acceptProb_eq_toReal]; norm_num
  · intro hfar
    unfold binEquivAlg3
    split_ifs with h
    · obtain ⟨hρ0, hρn, _, _⟩ := equivThreshold_bounds h.1 hε h.2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h.1
      obtain ⟨_, _, _, hsound⟩ := levinAlg1_correct (Y := Fin n × (Fin n → Bool)) 1 3073
        (div_pos hρ0 hn_pos) ((div_le_one hn_pos).mpr hρn)
      rw [acceptProb_eq_toReal, evalOracle_simProg, delta_levin_oracle_eq, ← acceptProb_eq_toReal]
      refine hsound _ _
        (fun iw => singleBitChiSq (prefixCondBitProb τ iw.1 iw.2) (prefixCondBitProb μ iw.1 iw.2))
        (fun ⟨i, w⟩ => singleBitChiSq_le_one (prefixCondBitProb_mem_Icc τ i w)
          (prefixCondBitProb_mem_Icc μ i w))
        (by
          rw [unifIdxSampleDist_expect_chiSq]
          exact div_lt_div_of_pos_right (equivThreshold_lt_slicewiseChiSq h.1 hε hfar) hn_pos)
        fun y hy t _ hfy => delta_box_sound n h.1 τ μ Oμ hagree y hy t hfy
    · exfalso
      by_cases hn0 : 0 < n
      · have h1 : 1 < ε := not_le.mp fun hc => h ⟨hn0, hc⟩
        linarith [tvDist_le_one τ μ]
      · have hneq : n = 0 := Nat.eq_zero_of_not_pos hn0
        subst hneq
        rw [pmf_fin_zero_eq τ μ, tvDist_eq_zero_iff.mpr rfl] at hfar
        linarith

/-- Correctness and `O((n / ε²) * log₂(2n / ε)³)` worst-case query complexity of Appendix
**Algorithm 3** (`alg:equivalence-linearithmic`, `main.tex:971-992`). -/
theorem binEquivAlg3_correct (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsEquivTester (binPrefixOracle (n := n)) (binMargPrefixOracle (n := n))
        ε (binEquivAlg3 n ε) ∧
      (binEquivAlg3 n ε).IsQueryBounded (binEquivAlg3Budget n ε) ∧
      (0 < n → ε ≤ 1 →
        (binEquivAlg3Budget n ε : ℝ) ≤
          (7670229600 : ℝ) * (((n : ℝ) / ε ^ 2) * Real.logb 2 (2 * (n : ℝ) / ε) ^ 3)) := by
  refine ⟨⟨fun τ => (binEquivAlg3_correct_of_supported_right n hε τ τ _
        (fun _ _ _ => rfl)).1 rfl,
      fun τ μ => (binEquivAlg3_correct_of_supported_right n hε τ μ _
        (fun _ _ _ => rfl)).2⟩, ?_, ?_⟩
  · unfold binEquivAlg3 binEquivAlg3Budget
    split_ifs with h
    · exact isCostBounded_simProg (isCostBounded_levinAlg1 _ 1 3073 (equivThreshold n ε / (n : ℝ)))
        (isCostBounded_deltaSimHandler n h.1)
    · exact .pure true 0
  · intro hn hε1
    have h : 0 < n ∧ ε ≤ 1 := ⟨hn, hε1⟩
    rw [binEquivAlg3Budget, ite_eq_left h]
    obtain ⟨hρ0, hρn, hlog1, hlog_bound⟩ := equivThreshold_bounds hn hε hε1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hB := levinAlg1Budget_le 1 3073 (div_pos hρ0 hn_pos) ((div_le_one hn_pos).mpr hρn)
    have h1 : 1 / (equivThreshold n ε / (n : ℝ)) =
        24 * ((n : ℝ) / ε ^ 2) * Real.logb 2 (2 * (n : ℝ) / ε) := by
      unfold equivThreshold
      field_simp [ne_of_gt hε, ne_of_gt hn_pos,
        show Real.logb 2 (2 * (n : ℝ) / ε) ≠ 0 by linarith]
    have h4 : 4 / (equivThreshold n ε / (n : ℝ)) = 4 * (n : ℝ) / equivThreshold n ε := by
      field_simp [ne_of_gt hρ0, ne_of_gt hn_pos]
    rw [h1, h4] at hB
    have hlog_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ) / equivThreshold n ε) := by
      apply Real.logb_nonneg one_lt_two
      rw [le_div_iff₀ hρ0]; linarith
    have hsq : Real.logb 2 (4 * (n : ℝ) / equivThreshold n ε) ^ 2 ≤
        (10 * Real.logb 2 (2 * (n : ℝ) / ε)) ^ 2 := by nlinarith
    have hprod : 24 * ((n : ℝ) / ε ^ 2) * Real.logb 2 (2 * (n : ℝ) / ε) *
        Real.logb 2 (4 * (n : ℝ) / equivThreshold n ε) ^ 2 ≤
        2400 * (((n : ℝ) / ε ^ 2) * Real.logb 2 (2 * (n : ℝ) / ε) ^ 3) := by
      calc _ ≤ 24 * ((n : ℝ) / ε ^ 2) * Real.logb 2 (2 * (n : ℝ) / ε) *
            (10 * Real.logb 2 (2 * (n : ℝ) / ε)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 2400 * (((n : ℝ) / ε ^ 2) * Real.logb 2 (2 * (n : ℝ) / ε) ^ 3) := by ring
    norm_num at hB ⊢
    nlinarith

/-! ### Corollary 3.2 (`cor:interval-linear-tilde`): Binary Encoding and Interval Queries -/

/-- Big-endian decoding `unbin ℓ : {0, 1}^ℓ → {0, ..., 2^ℓ - 1}` (`main.tex:419`). -/
def unbin : (ℓ : ℕ) → (Fin ℓ → Bool) → ℕ
  | 0, _ => 0
  | ℓ + 1, x => (if x 0 then 2 ^ ℓ else 0) + unbin ℓ (fun i => x i.succ)

/-- Big-endian encoding `bin ℓ : {0, ..., 2^ℓ - 1} → {0, 1}^ℓ` (`main.tex:419`). -/
def bin : (ℓ : ℕ) → ℕ → (Fin ℓ → Bool)
  | 0, _ => Fin.elim0
  | ℓ + 1, m => Fin.cons (decide (2 ^ ℓ ≤ m)) (bin ℓ (m % 2 ^ ℓ))

/-- `unbin ℓ x < 2^ℓ`. -/
theorem unbin_lt : ∀ (ℓ : ℕ) (x : Fin ℓ → Bool), unbin ℓ x < 2 ^ ℓ
  | 0, _ => by simp [unbin]
  | ℓ + 1, x => by
    have ih := unbin_lt ℓ (fun i => x i.succ)
    simp only [unbin, pow_succ']
    split_ifs <;> omega

/-- `bin ℓ (unbin ℓ x) = x`. -/
theorem bin_unbin : ∀ (ℓ : ℕ) (x : Fin ℓ → Bool), bin ℓ (unbin ℓ x) = x
  | 0, x => by ext i; exact Fin.elim0 i
  | ℓ + 1, x => by
    have hlt := unbin_lt ℓ (fun i => x i.succ)
    have ih := bin_unbin ℓ (fun i => x i.succ)
    ext j
    refine Fin.cases ?_ ?_ j
    · simp only [bin, unbin, Fin.cons_zero]
      rcases Bool.eq_false_or_eq_true (x 0) with hx | hx
      · simp [hx]
      · simp [hx]; omega
    · intro k
      simp only [bin, unbin, Fin.cons_succ]
      have hmod : ((if x 0 then 2 ^ ℓ else 0) + unbin ℓ (fun i => x i.succ)) % 2 ^ ℓ =
          unbin ℓ (fun i => x i.succ) := by
        cases x 0
        · simp [Nat.mod_eq_of_lt hlt]
        · simp [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      rw [hmod, ih]

/-- `unbin ℓ (bin ℓ m) = m` for `m < 2^ℓ`. -/
theorem unbin_bin : ∀ (ℓ : ℕ) {m : ℕ}, m < 2 ^ ℓ → unbin ℓ (bin ℓ m) = m
  | 0, m, hm => by simp [unbin]; omega
  | ℓ + 1, m, hm => by
    have hmod_lt : m % 2 ^ ℓ < 2 ^ ℓ := Nat.mod_lt m (by positivity)
    have ih := unbin_bin ℓ hmod_lt
    simp only [unbin, bin, Fin.cons_zero, Fin.cons_succ]
    change (if decide (2 ^ ℓ ≤ m) = true then 2 ^ ℓ else 0) + unbin ℓ (bin ℓ (m % 2 ^ ℓ)) = m
    rw [ih]
    by_cases hge : 2 ^ ℓ ≤ m
    · simp only [decide_eq_true_eq, hge, ↓reduceIte]
      have hdiv : m / 2 ^ ℓ = 1 := by
        rw [pow_succ'] at hm
        have h1 : 1 ≤ m / 2 ^ ℓ := Nat.div_pos hge (by positivity)
        have h2 : m / 2 ^ ℓ < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
        omega
      have hdm := Nat.div_add_mod m (2 ^ ℓ)
      rw [hdiv, mul_one] at hdm
      exact hdm
    · simp only [decide_eq_true_eq, hge, ↓reduceIte, zero_add]
      exact Nat.mod_eq_of_lt (by omega)

/-- Prefix-interval characterization (`main.tex:421`): an `ℓ`-bit string `x` matches a length-`k`
prefix `v` iff `unbin ℓ x` lies in `[unbin k v * 2^(ℓ - k), (unbin k v + 1) * 2^(ℓ - k))`. -/
theorem unbin_prefix_iff : ∀ {k ℓ : ℕ} (hk : k ≤ ℓ) (v : Fin k → Bool) (x : Fin ℓ → Bool),
    (∀ j : Fin k, x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ = v j) ↔
      unbin k v * 2 ^ (ℓ - k) ≤ unbin ℓ x ∧ unbin ℓ x < (unbin k v + 1) * 2 ^ (ℓ - k)
  | 0, ℓ, _, _, x => by
    simp [unbin, unbin_lt ℓ x]
  | k + 1, ℓ, hk, v, x => by
    cases ℓ with
    | zero => omega
    | succ ℓ' =>
      have hk' : k ≤ ℓ' := by omega
      have hsub : ℓ' + 1 - (k + 1) = ℓ' - k := by omega
      have hpow : 2 ^ k * 2 ^ (ℓ' - k) = 2 ^ ℓ' := by
        rw [← pow_add, Nat.add_sub_cancel' hk']
      have hlt_x := unbin_lt ℓ' (fun i => x i.succ)
      have hlt_v := unbin_lt k (fun i => v i.succ)
      have ih := unbin_prefix_iff hk' (fun i => v i.succ) (fun i => x i.succ)
      have hdecomp_x : unbin (ℓ' + 1) x =
          (if x 0 then 2 ^ ℓ' else 0) + unbin ℓ' (fun i => x i.succ) := rfl
      have hdecomp_v1 : unbin (k + 1) v * 2 ^ (ℓ' - k) =
          (if v 0 then 2 ^ ℓ' else 0) + unbin k (fun i => v i.succ) * 2 ^ (ℓ' - k) := by
        simp only [unbin, Nat.add_mul]
        split_ifs <;> simp [hpow]
      have hdecomp_v2 : (unbin (k + 1) v + 1) * 2 ^ (ℓ' - k) =
          (if v 0 then 2 ^ ℓ' else 0) + (unbin k (fun i => v i.succ) + 1) * 2 ^ (ℓ' - k) := by
        have h1 : (unbin (k + 1) v + 1) * 2 ^ (ℓ' - k) =
            unbin (k + 1) v * 2 ^ (ℓ' - k) + 2 ^ (ℓ' - k) := by ring
        rw [h1, hdecomp_v1]
        ring
      have hupper_v : (unbin k (fun i => v i.succ) + 1) * 2 ^ (ℓ' - k) ≤ 2 ^ ℓ' := by
        calc (unbin k (fun i => v i.succ) + 1) * 2 ^ (ℓ' - k)
            ≤ 2 ^ k * 2 ^ (ℓ' - k) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ ℓ' := hpow
      rw [hsub, hdecomp_x, hdecomp_v1, hdecomp_v2]
      constructor
      · intro h
        have h0 : x 0 = v 0 := h 0
        have htail : ∀ j : Fin k, x ⟨j.val + 1, by omega⟩ = v j.succ :=
          fun j => h j.succ
        have hih := ih.mp htail
        rw [h0]
        cases v 0 <;> simp <;> omega
      · intro ⟨hlo, hhi⟩
        have h0 : x 0 = v 0 := by
          cases hx0 : x 0 <;> cases hv0 : v 0
          · rfl
          · exfalso; simp [hx0, hv0] at hlo; omega
          · exfalso; simp [hx0, hv0] at hhi; omega
          · rfl
        have htail : ∀ j : Fin k, x ⟨j.val + 1, by omega⟩ = v j.succ := by
          apply ih.mpr
          rw [h0] at hlo hhi
          cases v 0 <;> simp at hlo hhi <;> omega
        intro j
        exact Fin.cases h0 htail j

/-- Padded `ℓ`-bit representation of a distribution `μ` over `Fin N` (`ℓ = Nat.clog 2 N`). -/
noncomputable def padToBits (N : ℕ) (μ : PMF (Fin N)) : PMF (Fin (Nat.clog 2 N) → Bool) :=
  μ.map (fun t : Fin N => bin (Nat.clog 2 N) t.val)

private theorem bin_fin_injective (N : ℕ) :
    Function.Injective (fun t : Fin N => bin (Nat.clog 2 N) t.val) := by
  intro t₁ t₂ h
  dsimp only at h
  have hle : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog one_lt_two N
  have h1 := unbin_bin (Nat.clog 2 N) (lt_of_lt_of_le t₁.isLt hle)
  have h2 := unbin_bin (Nat.clog 2 N) (lt_of_lt_of_le t₂.isLt hle)
  ext
  rw [← h1, ← h2, h]

/-- Simulate a binary prefix query on `padToBits N μ` with at most 1 interval query to `μ`. -/
def simBinPrefixByInterval (N : ℕ) (q : BinPrefixQuery (Nat.clog 2 N)) :
    ProbOracleComp (intervalSpec N) (Option (Fin (Nat.clog 2 N) → Bool)) :=
  let ℓ := Nat.clog 2 N
  let a := unbin q.len q.vals * 2 ^ (ℓ - q.len)
  let b := (unbin q.len q.vals + 1) * 2 ^ (ℓ - q.len) - 1
  if ha : a < N then
    have hpow : 1 ≤ 2 ^ (ℓ - q.len) := Nat.one_le_two_pow
    have hab : a ≤ b := by
      dsimp only [a, b]
      have hmul : (unbin q.len q.vals + 1) * 2 ^ (ℓ - q.len) =
          unbin q.len q.vals * 2 ^ (ℓ - q.len) + 2 ^ (ℓ - q.len) := by ring
      omega
    have hle : (⟨a, ha⟩ : Fin N) ≤ ⟨min (N - 1) b, by omega⟩ :=
      Fin.mk_le_mk.mpr (le_min (by omega) hab)
    do
      let res ← ProbOracleComp.query (spec := intervalSpec N)
        ⟨⟨a, ha⟩, ⟨min (N - 1) b, by omega⟩, hle⟩
      pure (res.map (fun t => bin ℓ t.val))
  else
    pure none

private theorem isQueryBounded_simBinPrefixByInterval (N : ℕ)
    (q : BinPrefixQuery (Nat.clog 2 N)) :
    (simBinPrefixByInterval N q).IsQueryBounded 1 := by
  unfold simBinPrefixByInterval
  dsimp only
  split_ifs
  · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  · exact .pure none 1

private theorem evalOracle_simBinPrefixByInterval {N : ℕ} (μ : PMF (Fin N))
    (q : BinPrefixQuery (Nat.clog 2 N)) :
    evalOracle (intervalOracle μ) (simBinPrefixByInterval N q) =
      binPrefixOracle (padToBits N μ) q := by
  let ℓ := Nat.clog 2 N
  let a := unbin q.len q.vals * 2 ^ (ℓ - q.len)
  let b := (unbin q.len q.vals + 1) * 2 ^ (ℓ - q.len) - 1
  have hleN : N ≤ 2 ^ ℓ := Nat.le_pow_clog one_lt_two N
  have hpow : 1 ≤ 2 ^ (ℓ - q.len) := Nat.one_le_two_pow
  have hmem_iff : ∀ t : Fin N,
      (a ≤ t.val ∧ t.val ≤ b) ↔ bin ℓ t.val ∈ binSubcubeEvent q.toSubcube := by
    intro t
    have hlt2 : t.val < 2 ^ ℓ := lt_of_lt_of_le t.isLt hleN
    have hub := unbin_bin ℓ hlt2
    have hpref := unbin_prefix_iff q.hlen q.vals (bin ℓ t.val)
    rw [hub] at hpref
    have hsub_iff : bin ℓ t.val ∈ binSubcubeEvent q.toSubcube ↔
        ∀ j : Fin q.len, bin ℓ t.val ⟨j.val, lt_of_lt_of_le j.isLt q.hlen⟩ = q.vals j := by
      simp only [mem_binSubcubeEvent_iff, binPrefixQuery_toSubcube_apply]
      constructor
      · intro h j; exact h ⟨j.val, lt_of_lt_of_le j.isLt q.hlen⟩ (q.vals j) (by simp [j.isLt])
      · intro h j b' hj
        split_ifs at hj with hjlt
        · injection hj with hval; rw [← hval]; exact h ⟨j.val, hjlt⟩
    rw [hsub_iff, hpref]
    have hbe : (unbin q.len q.vals + 1) * 2 ^ (ℓ - q.len) = b + 1 := by
      dsimp only [b]
      have : 1 ≤ (unbin q.len q.vals + 1) * 2 ^ (ℓ - q.len) := by nlinarith
      omega
    dsimp only [a, b, ℓ] at hbe ⊢
    omega
  unfold simBinPrefixByInterval
  dsimp only
  split_ifs with ha
  · have hab : a ≤ b := by
      dsimp only [a, b]
      have hmul : (unbin q.len q.vals + 1) * 2 ^ (ℓ - q.len) =
          unbin q.len q.vals * 2 ^ (ℓ - q.len) + 2 ^ (ℓ - q.len) := by ring
      omega
    let iq : IntervalQuery N :=
      ⟨⟨a, ha⟩, ⟨min (N - 1) b, by omega⟩,
        Fin.mk_le_mk.mpr (le_min (by dsimp only [a, ℓ] at ha ⊢; omega) hab)⟩
    have hiq_iff : ∀ t : Fin N,
        t ∈ intervalEvent iq ↔ bin ℓ t.val ∈ binSubcubeEvent q.toSubcube := by
      intro t
      rw [← hmem_iff t, mem_intervalEvent_iff]
      change (a ≤ t.val ∧ t.val ≤ min (N - 1) b) ↔ (a ≤ t.val ∧ t.val ≤ b)
      have htN : t.val ≤ N - 1 := by omega
      constructor
      · intro ⟨h1, h2⟩; exact ⟨h1, le_trans h2 (min_le_right _ _)⟩
      · intro ⟨h1, h2⟩; exact ⟨h1, le_min htN h2⟩
    simp only [evalOracle_bind, evalOracle_query, evalOracle_pure]
    change (intervalOracle μ iq).map (Option.map (fun t => bin ℓ t.val)) =
      binPrefixOracle (padToBits N μ) q
    by_cases hex : ∃ t ∈ intervalEvent iq, t ∈ μ.support
    · have hex' : ∃ y ∈ binSubcubeEvent q.toSubcube, y ∈ (padToBits N μ).support := by
        obtain ⟨t, ht, hts⟩ := hex
        exact ⟨bin ℓ t.val, (hiq_iff t).mp ht,
          (PMF.mem_support_map_iff _ _ _).mpr ⟨t, hts, rfl⟩⟩
      rw [intervalOracle_of_exists μ iq hex, binPrefixOracle_eq_subcube,
        binSubcubeOracle_of_exists (padToBits N μ) _ hex', PMF.map_comp]
      have hcomp : Option.map (fun t : Fin N => bin ℓ t.val) ∘ some =
          some ∘ (fun t : Fin N => bin ℓ t.val) := rfl
      rw [hcomp, ← PMF.map_comp]
      congr 1
      exact condDist_map_of_injective μ (bin_fin_injective N) hiq_iff hex hex'
    · have hex' : ¬∃ y ∈ binSubcubeEvent q.toSubcube, y ∈ (padToBits N μ).support := by
        rintro ⟨y, hy, hys⟩
        obtain ⟨t, hts, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hys
        exact hex ⟨t, (hiq_iff t).mpr hy, hts⟩
      rw [intervalOracle_of_not_exists μ iq hex, binPrefixOracle_eq_subcube,
        binSubcubeOracle_of_not_exists (padToBits N μ) _ hex']
      simp [PMF.map]
  · simp only [evalOracle_pure]
    have hex' : ¬∃ y ∈ binSubcubeEvent q.toSubcube, y ∈ (padToBits N μ).support := by
      rintro ⟨y, hy, hys⟩
      obtain ⟨t, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hys
      have h1 := (hmem_iff t).mpr hy
      dsimp only [a, b, ℓ] at h1 ha
      omega
    rw [binPrefixOracle_eq_subcube, binSubcubeOracle_of_not_exists (padToBits N μ) _ hex']

/-- Handler simulating `binPrefixSpec ℓ ⊕ₒ binMargPrefixSpec ℓ` using
`intervalSpec N ⊕ₒ intervalSpec N`. -/
def intervalSimHandler (N : ℕ) :
    (q : BinPrefixQuery (Nat.clog 2 N) ⊕ BinMargPrefixQuery (Nat.clog 2 N)) →
      ProbOracleComp (intervalSpec N ⊕ₒ intervalSpec N)
        ((binPrefixSpec (Nat.clog 2 N) ⊕ₒ binMargPrefixSpec (Nat.clog 2 N)) q)
  | .inl q =>
    simProg (fun iq => ProbOracleComp.query (spec := intervalSpec N ⊕ₒ intervalSpec N) (Sum.inl iq))
      (simBinPrefixByInterval N q)
  | .inr q => do
    let res ← simProg
      (fun iq => ProbOracleComp.query (spec := intervalSpec N ⊕ₒ intervalSpec N) (Sum.inr iq))
      (simBinPrefixByInterval N ⟨q.idx.val, le_of_lt q.idx.isLt, fun _ => q.idx.isLt, q.vals⟩)
    pure (res.map (· q.idx))

private theorem isQueryBounded_intervalSimHandler (N : ℕ)
    (q : BinPrefixQuery (Nat.clog 2 N) ⊕ BinMargPrefixQuery (Nat.clog 2 N)) :
    (intervalSimHandler N q).IsQueryBounded 1 := by
  cases q with
  | inl q =>
    exact isQueryBounded_simProg (isQueryBounded_simBinPrefixByInterval N q)
      fun iq => ProbOracleComp.IsQueryBounded.query
        (spec := intervalSpec N ⊕ₒ intervalSpec N) (Sum.inl iq)
  | inr q =>
    have h := isQueryBounded_simProg
      (isQueryBounded_simBinPrefixByInterval N
        ⟨q.idx.val, le_of_lt q.idx.isLt, fun _ => q.idx.isLt, q.vals⟩)
      fun iq => ProbOracleComp.IsQueryBounded.query
        (spec := intervalSpec N ⊕ₒ intervalSpec N) (Sum.inr iq)
    have hb : (intervalSimHandler N (.inr q)).IsQueryBounded (1 + 0) :=
      h.bind fun res => .pure (res.map (· q.idx)) 0
    exact hb.mono (by omega)

private theorem evalOracle_intervalSimHandler {N : ℕ} (τ μ : PMF (Fin N))
    (q : BinPrefixQuery (Nat.clog 2 N) ⊕ BinMargPrefixQuery (Nat.clog 2 N)) :
    evalOracle (OracleComp.sumHandler (intervalOracle τ) (intervalOracle μ))
        (intervalSimHandler N q) =
      OracleComp.sumHandler (binPrefixOracle (padToBits N τ))
        (binMargPrefixOracle (padToBits N μ)) q := by
  cases q with
  | inl q =>
    simp only [intervalSimHandler, evalOracle_simProg, evalOracle_query, OracleComp.sumHandler]
    exact evalOracle_simBinPrefixByInterval τ q
  | inr q =>
    simp only [intervalSimHandler, evalOracle_bind, evalOracle_simProg, evalOracle_query,
      evalOracle_pure, OracleComp.sumHandler]
    change (evalOracle (intervalOracle μ)
        (simBinPrefixByInterval N
          ⟨q.idx.val, le_of_lt q.idx.isLt, fun _ => q.idx.isLt, q.vals⟩)).map
        (Option.map (· q.idx)) =
      binMargPrefixOracle (padToBits N μ) q
    rw [evalOracle_simBinPrefixByInterval μ, binPrefixOracle_eq_subcube,
      binMargPrefixOracle_eq_margSubcube, binMargSubcubeOracle_eq_map,
      binMargPrefixQuery_toMargSubcube_idx]
    congr 2
    ext j
    rw [binPrefixQuery_toSubcube_apply, binMargPrefixQuery_toMargSubcube_cond]

/-- Explicit interval-query equivalence tester (`cor:interval-linear-tilde`,
`main.tex:246, 416-422`). -/
noncomputable def intervalEquivTest (N : ℕ) (ε : ℝ) :
    ProbOracleComp (intervalSpec N ⊕ₒ intervalSpec N) Bool :=
  if 2 ≤ N then
    simProg (intervalSimHandler N) (binEquivTest (Nat.clog 2 N) ε)
  else
    pure true

/-- Worst-case query budget of `intervalEquivTest N ε`. -/
noncomputable def intervalEquivBudget (N : ℕ) (ε : ℝ) : ℕ :=
  if 2 ≤ N then binEquivBudget (Nat.clog 2 N) ε else 0

/-- **Corollary 3.2** (`cor:interval-linear-tilde`, `main.tex:246, 416-422`):
for every `N : ℕ` and `ε > 0`, `intervalEquivTest N ε` is an `ε`-equivalence tester over `Fin N`
using `intervalOracle`, with worst-case query complexity
`intervalEquivBudget N ε ≤ 40781958240 * (log₂ N / ε²) * log₂(4 log₂ N / ε)²`
(`Õ((log₂ N) / ε²)`) for all `N ≥ 2` and `0 < ε ≤ 1`. -/
theorem interval_linear_tilde (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsEquivTester (intervalOracle (N := N)) (intervalOracle (N := N))
        ε (intervalEquivTest N ε) ∧
      (intervalEquivTest N ε).IsQueryBounded (intervalEquivBudget N ε) ∧
      (2 ≤ N → ε ≤ 1 →
        (intervalEquivBudget N ε : ℝ) ≤
          (40781958240 : ℝ) *
            ((Real.logb 2 (N : ℝ) / ε ^ 2) *
              Real.logb 2 (4 * Real.logb 2 (N : ℝ) / ε) ^ 2)) := by
  have hbin := closeness_linearithmic (Nat.clog 2 N) hε
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro τ
      unfold intervalEquivTest
      split_ifs with hN
      · rw [acceptProb_eq_toReal, evalOracle_simProg,
          evalOracle_congr (evalOracle_intervalSimHandler τ τ), ← acceptProb_eq_toReal]
        exact hbin.1.1 (padToBits N τ)
      · simp [acceptProb_eq_toReal]; norm_num
    · intro τ μ hfar
      unfold intervalEquivTest
      split_ifs with hN
      · rw [acceptProb_eq_toReal, evalOracle_simProg,
          evalOracle_congr (evalOracle_intervalSimHandler τ μ), ← acceptProb_eq_toReal]
        have hfar' : ε < tvDist (padToBits N τ) (padToBits N μ) := by
          rwa [padToBits, padToBits, tvDist_map_of_injective τ μ (bin_fin_injective N)]
        exact hbin.1.2 (padToBits N τ) (padToBits N μ) hfar'
      · exfalso
        have hsub : Subsingleton (Fin N) := ⟨fun a b => by ext; omega⟩
        have heq : τ = μ := by
          ext x
          have h1 : τ x = 1 := by
            have hts := PMF.tsum_coe τ
            rw [tsum_eq_single x (fun y hy => False.elim (hy (Subsingleton.elim y x)))] at hts
            exact hts
          have h2 : μ x = 1 := by
            have hts := PMF.tsum_coe μ
            rw [tsum_eq_single x (fun y hy => False.elim (hy (Subsingleton.elim y x)))] at hts
            exact hts
          rw [h1, h2]
        rw [heq, tvDist_eq_zero_iff.mpr rfl] at hfar
        linarith
  · unfold intervalEquivTest intervalEquivBudget
    split_ifs
    · exact isQueryBounded_simProg hbin.2.1 (isQueryBounded_intervalSimHandler N)
    · exact .pure true 0
  · intro hN hε1
    simp only [intervalEquivBudget, hN, ↓reduceIte]
    have hclog_pos : 0 < Nat.clog 2 N := Nat.clog_pos one_lt_two (by omega)
    have hB := hbin.2.2 hclog_pos hε1
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlogN_ge1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
      norm_num; linarith
    have hclog_le : (Nat.clog 2 N : ℝ) ≤ 2 * Real.logb 2 (N : ℝ) := by
      have h1 : Nat.clog 2 N - 1 < Nat.clog 2 N := by omega
      have hlt : 2 ^ (Nat.clog 2 N - 1) < N :=
        (Nat.lt_clog_iff_pow_lt one_lt_two).mp h1
      have hltR : (2 : ℝ) ^ (Nat.clog 2 N - 1) < (N : ℝ) := by exact_mod_cast hlt
      have hlog_lt : ((Nat.clog 2 N - 1 : ℕ) : ℝ) < Real.logb 2 (N : ℝ) := by
        rw [Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)]
        simpa [Real.rpow_natCast] using hltR
      have hcast : ((Nat.clog 2 N - 1 : ℕ) : ℝ) = (Nat.clog 2 N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hlog_mono : Real.logb 2 (2 * (Nat.clog 2 N : ℝ) / ε) ≤
        Real.logb 2 (4 * Real.logb 2 (N : ℝ) / ε) := by
      refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hε)
    have hlog_nn : 0 ≤ Real.logb 2 (2 * (Nat.clog 2 N : ℝ) / ε) := by
      apply Real.logb_nonneg one_lt_two
      have h1 : (1 : ℝ) ≤ (Nat.clog 2 N : ℝ) := Nat.one_le_cast.mpr hclog_pos
      rw [le_div_iff₀ hε]; nlinarith
    have hsq : Real.logb 2 (2 * (Nat.clog 2 N : ℝ) / ε) ^ 2 ≤
        Real.logb 2 (4 * Real.logb 2 (N : ℝ) / ε) ^ 2 := by nlinarith
    have hdiv : (Nat.clog 2 N : ℝ) / ε ^ 2 ≤ 2 * (Real.logb 2 (N : ℝ) / ε ^ 2) := by
      rw [show 2 * (Real.logb 2 (N : ℝ) / ε ^ 2) = (2 * Real.logb 2 (N : ℝ)) / ε ^ 2 by ring]
      exact div_le_div_of_nonneg_right hclog_le (sq_nonneg ε)
    have hprod : ((Nat.clog 2 N : ℝ) / ε ^ 2) * Real.logb 2 (2 * (Nat.clog 2 N : ℝ) / ε) ^ 2 ≤
        2 * ((Real.logb 2 (N : ℝ) / ε ^ 2) *
          Real.logb 2 (4 * Real.logb 2 (N : ℝ) / ε) ^ 2) := by
      calc _ ≤ (2 * (Real.logb 2 (N : ℝ) / ε ^ 2)) *
            Real.logb 2 (4 * Real.logb 2 (N : ℝ) / ε) ^ 2 :=
          mul_le_mul hdiv hsq (sq_nonneg _) (by positivity)
        _ = 2 * ((Real.logb 2 (N : ℝ) / ε ^ 2) *
            Real.logb 2 (4 * Real.logb 2 (N : ℝ) / ε) ^ 2) := by ring
    linarith

end Papers.arxiv_2408_02347
