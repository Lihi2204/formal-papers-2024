module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00946.ComplexityClasses
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PCP
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Foundations.Data.BitString.Enumeration

import Papers.arxiv_2411_00946.BQOperator
import Papers.arxiv_2411_00946.CircuitCombinators
import Papers.arxiv_2411_00946.ClassContainments
import Papers.arxiv_2411_00946.HastadPCP
import Papers.arxiv_2411_00946.Multilinear
import Papers.arxiv_2411_00946.QCPCPReduction
import Papers.arxiv_2411_00946.QCPCPSampler
import Papers.arxiv_2411_00946.RoundedMLPTP
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Probability.Product
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle PCP Verifiers and `QCPCP_Q[O(1)] ⊆ PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP}`

Defines two-sided-error oracle PCP verifiers and classes under Goldreich adversary-robust
promise-oracle semantics, and proves Direction 1 of `prop:alt_charac` (`main.tex:787`):
`QCPCP_Q[O(1)] ⊆ PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP}`.

## Main definitions

* `Papers.arxiv_2411_00946.OraclePCPVerifier`: non-adaptive PCP verifier with polynomial-time
  deterministic oracle access (`WordQueryComp`).
* `Papers.arxiv_2411_00946.IsOraclePCPVerifier`,
  `Papers.arxiv_2411_00946.PCPWithPromiseOracle`,
  `Papers.arxiv_2411_00946.PCPWithBQPOracle`: two-sided-error oracle PCP classes with
  polynomial-length proofs (`main.tex:809`) under adversary-robust promise-oracle semantics.

## Main results

* `Papers.arxiv_2411_00946.QCPCP_Q_const_subset_PCPWithBQPOracle`:
  `QCPCP_Q[O(1)] ⊆ PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP}`.
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators

/-! ### Oracle PCP Verifiers and `PCP_{c, s}[O(log n), O(1)]^{BQP}` -/

/-- A non-adaptive PCP verifier with access to a word oracle (`WordQueryComp Unit`), mirroring
`Cslib.Complexity.PCPVerifier` and `Cslib.Complexity.PolyTimeOracleProgram`. -/
structure OraclePCPVerifier where
  /-- Number of uniform random bits used on input `x`. -/
  coins : List Bool → ℕ
  /-- Deterministic oracle program computing the proof positions queried on `(x, ρ)`. -/
  queries : List Bool × List Bool → WordQueryComp Unit (List ℕ)
  /-- Deterministic oracle program computing the verdict on `((x, ρ), answers)`. -/
  verdict : (List Bool × List Bool) × List Bool → WordQueryComp Unit Bool

namespace OraclePCPVerifier

/-- Polynomial-time uniformity of an `OraclePCPVerifier`: `coins` is `ComputableInPolyTime`,
while `queries` and `verdict` are strict polynomial-time oracle programs (`IsOraclePPTOn`). -/
structure PolyTime (V : OraclePCPVerifier) : Prop where
  coins : ComputableInPolyTime V.coins encBits encNat
  queries : IsOraclePPTOn (encPair encBits encBits) (encList encNat)
    (fun p => OracleComp.interpret ProbOracleComp.query (V.queries p))
  verdict : IsOraclePPTOn (encPair (encPair encBits encBits) encBits) encBool
    (fun p => OracleComp.interpret ProbOracleComp.query (V.verdict p))

/-- Verdict of `V` against oracle language `O` on input `x`, proof `π`, and random string `ρ`. -/
@[expose] noncomputable def accepts (V : OraclePCPVerifier) (O : Set (List Bool))
    (x π ρ : List Bool) : Bool :=
  let is := OracleComp.interpret (m := Id) (languageOracle O) (V.queries (x, ρ))
  OracleComp.interpret (m := Id) (languageOracle O) (V.verdict ((x, ρ), PCPVerifier.answers π is))

/-- Acceptance probability of `V` against oracle `O` on input `x` and proof `π` over a uniformly
random bitstring `ρ ∈ {0, 1}^{V.coins x}`. -/
@[expose] noncomputable def acceptProb (V : OraclePCPVerifier) (O : Set (List Bool))
    (x π : List Bool) : ℝ :=
  (((enumList (V.coins x)).countP fun ρ => V.accepts O x π ρ) : ℝ) / (2 : ℝ) ^ V.coins x

/-- Fraction expansion of `OraclePCPVerifier.acceptProb`. -/
theorem acceptProb_eq_div (V : OraclePCPVerifier) (O : Set (List Bool)) (x π : List Bool) :
    V.acceptProb O x π =
      (((enumList (V.coins x)).countP fun ρ => V.accepts O x π ρ) : ℝ) /
        (2 : ℝ) ^ V.coins x := rfl

end OraclePCPVerifier

/-- `V` is a `(c, s)`-error oracle PCP verifier for promise problem `A` with proof length `p`,
randomness bound `r`, query bound `q`, and promise oracle `P` under Goldreich adversary-robust
semantics (`main.tex:809-824`): completeness, soundness, and the query bound hold against EVERY
oracle language `O` solving `P`. -/
structure IsOraclePCPVerifier (c s : ℝ) (p r q : ℕ → ℕ) (P : PromiseProblem (List Bool))
    (V : OraclePCPVerifier) (A : PromiseProblem (List Bool)) : Prop where
  coins_le : ∀ x, V.coins x ≤ r x.length
  length_queries_le : ∀ O : Set (List Bool), (P.yes ⊆ O ∧ Disjoint O P.no) →
    ∀ x ρ, ρ.length = V.coins x →
      (OracleComp.interpret (m := Id) (languageOracle O) (V.queries (x, ρ))).length ≤ q x.length
  complete : ∀ x ∈ A.yes, ∃ π : List Bool, π.length = p x.length ∧
    ∀ O : Set (List Bool), (P.yes ⊆ O ∧ Disjoint O P.no) → c ≤ V.acceptProb O x π
  sound : ∀ x ∈ A.no, ∀ π : List Bool, π.length = p x.length →
    ∀ O : Set (List Bool), (P.yes ⊆ O ∧ Disjoint O P.no) → V.acceptProb O x π ≤ s

/-- **`PCP_{c, s}[O(r), O(q)]^C`** for a promise oracle class `C` with polynomial-length proofs. -/
@[expose] def PCPWithPromiseOracle (c s : ℝ) (r q : ℕ → ℕ)
    (C : Set (PromiseProblem (List Bool))) : Set (PromiseProblem (List Bool)) :=
  {A | ∃ P ∈ C, ∃ (V : OraclePCPVerifier) (p : Polynomial ℕ) (c_r c_q : ℕ),
    V.PolyTime ∧
    IsOraclePCPVerifier c s (fun n => p.eval n) (fun n => c_r * r n) (fun n => c_q * q n) P V A}

/-- **`PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP}`** (`prop:alt_charac`, `main.tex:787`). -/
@[expose] noncomputable def PCPWithBQPOracle : Set (PromiseProblem (List Bool)) :=
  PCPWithPromiseOracle (2 / 3) (1 / 3) (fun n => Nat.log 2 n + 1) (fun _ => 1) PromiseBQP

/-! ### Helper Lemmas for `WordQueryComp` Traversals and Counting -/

/-- Probabilistic interpretation distributes over `List.mapM`. -/
theorem interpret_prob_mapM {α β : Type} (f : α → WordQueryComp Unit β) (xs : List α) :
    OracleComp.interpret ProbOracleComp.query (xs.mapM f) =
      xs.mapM fun a => OracleComp.interpret ProbOracleComp.query (f a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons, OracleComp.interpret_bind, OracleComp.interpret_pure, ih]

/-- Pure `Id`-monad interpretation distributes over `List.mapM`. -/
theorem interpret_id_mapM {α β : Type} (ans : Unit × List Bool → List Bool)
    (f : α → WordQueryComp Unit β) (xs : List α) :
    OracleComp.interpret (m := Id) ans (xs.mapM f) =
      xs.map fun a => OracleComp.interpret (m := Id) ans (f a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons, List.map_cons, OracleComp.interpret_bind, OracleComp.interpret_pure]
    exact congrArg (_ :: ·) ih

/-- Cast of `List.countP` to `ℝ` equals the sum of `0`/`1` indicators. -/
theorem countP_eq_sum_ite {α : Type*} (l : List α) (p : α → Bool) :
    ((l.countP p : ℕ) : ℝ) = (l.map fun a => if p a then (1 : ℝ) else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp [ih, add_comm]

/-- Deterministic batch query returning the 1-bit prefix of each oracle reply. -/
private def queryWordsTake1 (qs : List (List Bool)) : WordQueryComp Unit (List (List Bool)) :=
  qs.mapM fun w => List.take 1 <$> OracleComp.query ((), w)

private theorem interpret_prob_queryWordsTake1 (qs : List (List Bool)) :
    OracleComp.interpret ProbOracleComp.query (queryWordsTake1 qs) =
      qs.mapM fun w => List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), w) := by
  unfold queryWordsTake1
  rw [interpret_prob_mapM]
  congr 1

private theorem interpret_id_queryWordsTake1 (O : Set (List Bool)) [DecidablePred (· ∈ O)]
    (qs : List (List Bool)) :
    OracleComp.interpret (m := Id) (languageOracle O) (queryWordsTake1 qs) =
      qs.map fun w => [decide (w ∈ O)] := by
  unfold queryWordsTake1
  rw [interpret_id_mapM]
  refine List.map_congr_left fun w _ => ?_
  rw [OracleComp.interpret_map, OracleComp.interpret_query, languageOracle_apply]
  by_cases h : w ∈ O <;> simp [h] <;> rfl

/-! ### Direction 1: `QCPCP_Q[O(1)] ⊆ PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP}` -/

private abbrev encThreshQuery :=
  encPair encBits (encPair encUnary (encPair encUnary encUnary))

private def padThreshQuery (L : ℕ) (x : List Bool) (i θ t : ℕ) : List Bool :=
  (frame (encThreshQuery (x, (i, (θ, t)))) ++ List.replicate L false).take L

private def decThreshQuery : List Bool → List Bool × ℕ × ℕ × ℕ :=
  fun w =>
    ((Decoder.pair
        (Decoder.pair Decoder.bits (Decoder.pair Decoder.unary
          (Decoder.pair Decoder.unary Decoder.unary)))
        Decoder.bits).decode w).1

private theorem length_padThreshQuery (L : ℕ) (x : List Bool) (i θ t : ℕ) :
    (padThreshQuery L x i θ t).length = L := by
  simp [padThreshQuery]

private theorem decThreshQuery_pad {L : ℕ} {x : List Bool} {i θ t : ℕ}
    (hL : 2 * (2 * x.length + 1 + (2 * i + 1 + (2 * θ + 1 + t))) + 1 ≤ L) :
    decThreshQuery (padThreshQuery L x i θ t) = (x, (i, (θ, t))) := by
  have hpre : (frame (encThreshQuery (x, (i, (θ, t))))).length ≤ L := by
    simp only [encThreshQuery, length_frame, length_encPair, encBits_apply, encUnary_apply,
      List.length_replicate]
    exact hL
  have heq : padThreshQuery L x i θ t =
      encPair encThreshQuery encBits
        ((x, (i, (θ, t))),
          List.replicate (L - (frame (encThreshQuery (x, (i, (θ, t))))).length) false) := by
    unfold padThreshQuery
    rw [List.take_append, List.take_of_length_le hpre, List.take_replicate,
      Nat.min_eq_left (Nat.sub_le _ _)]
    rfl
  unfold decThreshQuery
  rw [heq, (Decoder.pair (Decoder.pair Decoder.bits (Decoder.pair Decoder.unary
    (Decoder.pair Decoder.unary Decoder.unary))) Decoder.bits).decode_enc]

/-- Helper: count of `true` entries in block `i` of `packSampleBits bits`. -/
private theorem count_drop_take_packSampleBits {M T : ℕ} (bits : Fin M × Fin T → Bool)
    (i : Fin M) :
    ((((packSampleBits bits).drop (i.1 * T)).take T).count true : ℝ) =
      ∑ r : Fin T, if bits (i, r) then (1 : ℝ) else 0 := by
  have hslice_eq : ((packSampleBits bits).drop (i.1 * T)).take T =
      (List.finRange T).map fun r => bits (i, r) := by
    rw [packSampleBits_eq_flatMap]
    have hsplit : List.finRange M =
        (List.finRange M).take i.1 ++ i :: (List.finRange M).drop (i.1 + 1) := by
      conv_lhs => rw [← List.take_append_drop i.1 (List.finRange M)]
      congr 1; rw [List.drop_eq_getElem_cons (by simp [i.2])]; simp
    have hpre_len : (((List.finRange M).take i.1).flatMap fun j =>
        (List.finRange T).map fun r => bits (j, r)).length = i.1 * T := by
      rw [List.length_flatMap]
      have hmap : (((List.finRange M).take i.1).map fun j =>
          ((List.finRange T).map fun r => bits (j, r)).length) =
          ((List.finRange M).take i.1).map fun _ => T := List.map_congr_left fun _ _ => by simp
      rw [hmap, List.map_const', List.sum_replicate, List.length_take, List.length_finRange,
        Nat.min_eq_left i.2.le, smul_eq_mul]
    have hrow_len : ((List.finRange T).map fun r => bits (i, r)).length = T := by simp
    rw [hsplit, List.flatMap_append, List.flatMap_cons, List.drop_append,
      hpre_len, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le hpre_len.le, List.nil_append,
      List.take_append_of_le_length hrow_len.symm.le, List.take_of_length_le hrow_len.le]
  rw [hslice_eq, List.count_eq_countP]
  have hpred_eq : (fun x : Bool => x == true) = fun x => x := funext fun b => by cases b <;> rfl
  rw [hpred_eq]
  have haux : ∀ (l : List (Fin T)),
      ((l.map fun r => bits (i, r)).countP (fun b => b) : ℝ) =
        (l.map fun r => if bits (i, r) then (1 : ℝ) else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.countP_cons, List.sum_cons]
      cases bits (i, a)
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih
      · simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]; rw [ih, add_comm]
  rw [haux]
  have hsum : ∀ (L : ℕ) (f : Fin L → ℝ), ((List.finRange L).map f).sum = ∑ j : Fin L, f j := by
    intro L
    induction L with
    | zero => intro _; simp
    | succ L ih =>
      intro f
      rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.map_map,
        Function.comp_def, ih]
  exact hsum T _

/-- Helper: decompose `acceptProb` for a verifier whose coin length is `k + 2 * r_H`. -/
private theorem acceptProb_split_three (V : OraclePCPVerifier) (O : Set (List Bool))
    (x y : List Bool) {k r_H : ℕ} (hcoins : V.coins x = k + 2 * r_H) :
    V.acceptProb O x y =
      ((2 ^ k : ℕ) : ℝ)⁻¹ * ∑ θ : Fin (2 ^ k),
        ((2 : ℝ) ^ r_H)⁻¹ * ((enumList r_H).map fun ρ₁ =>
          ((2 : ℝ) ^ r_H)⁻¹ * ((enumList r_H).map fun ρ₂ =>
            if V.accepts O x y (binaryWord k θ.1 ++ (ρ₁ ++ ρ₂)) then (1 : ℝ) else 0).sum).sum := by
  unfold OraclePCPVerifier.acceptProb
  have hc : V.coins x = k + (r_H + r_H) := by omega
  rw [hc, div_eq_inv_mul, countP_eq_sum_ite,
    sum_enumList_add (m₁ := k) (m₂ := r_H + r_H)
      (fun ρ => if V.accepts O x y ρ then (1 : ℝ) else 0),
    sum_enumList_eq_sum_fin]
  have hKR : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
  rw [pow_add, pow_add, mul_inv, mul_inv, hKR, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [mul_assoc]
  congr 1
  rw [sum_enumList_add (m₁ := r_H) (m₂ := r_H)
      (fun ρ => if V.accepts O x y (binaryWord k θ.1 ++ ρ) then (1 : ℝ) else 0),
    ← List.sum_map_mul_left (R := ℝ)]

/-- Helper: factor a double average over `enumList r_H` when `f (ρ₁, ρ₂) = g ρ₁ && g ρ₂`. -/
private theorem avg_enumList_and_sq (r_H : ℕ) (f : List Bool → List Bool → Bool)
    (g : List Bool → Bool) (hsplit : ∀ ρ₁ ∈ enumList r_H, ∀ ρ₂, f ρ₁ ρ₂ = (g ρ₁ && g ρ₂)) :
    ((2 : ℝ) ^ r_H)⁻¹ * ((enumList r_H).map fun ρ₁ =>
      ((2 : ℝ) ^ r_H)⁻¹ * ((enumList r_H).map fun ρ₂ =>
        if f ρ₁ ρ₂ then (1 : ℝ) else 0).sum).sum =
      (((2 : ℝ) ^ r_H)⁻¹ * ((enumList r_H).map fun ρ => if g ρ then (1 : ℝ) else 0).sum) ^ 2 := by
  set S₂ := ((2 : ℝ) ^ r_H)⁻¹ * ((enumList r_H).map fun ρ => if g ρ then (1 : ℝ) else 0).sum
  have hmap1 : ((enumList r_H).map fun ρ₁ =>
      ((2 : ℝ) ^ r_H)⁻¹ * ((enumList r_H).map fun ρ₂ =>
        if f ρ₁ ρ₂ then (1 : ℝ) else 0).sum) =
      (enumList r_H).map fun ρ₁ => (if g ρ₁ then (1 : ℝ) else 0) * S₂ := by
    refine List.map_congr_left fun ρ₁ hρ₁ => ?_
    have hmap2 : ((enumList r_H).map fun ρ₂ => if f ρ₁ ρ₂ then (1 : ℝ) else 0) =
        (enumList r_H).map fun ρ₂ =>
          (if g ρ₁ then (1 : ℝ) else 0) * (if g ρ₂ then (1 : ℝ) else 0) :=
      List.map_congr_left fun ρ₂ _ => by
        rw [hsplit ρ₁ hρ₁ ρ₂]
        cases g ρ₁ <;> cases g ρ₂ <;> simp
    rw [hmap2, List.sum_map_mul_left]
    dsimp only [S₂]; ring
  rw [hmap1, List.sum_map_mul_right, ← mul_assoc, sq]

/-- Sparse-proof acceptance probability at monomial index `i`. -/
private noncomputable def pTrueAt (V : UniformDualOracleCircuit) (d : ℕ) (N : ℕ → ℕ)
    (x : List Bool) (i : ℕ) : ℝ :=
  let Slist := subsetsUpTo d (N x.length)
  if h : i < Slist.length then V.acceptProb ∅ (indicatorBits (N x.length) Slist[i]) x else 0

/-- Threshold promise problem deciding whether `B(|x|) * p_i + θ / K(|x|) ≥ t` up to gap
`1 / (4 K(|x|))`. -/
private def threshPromise (V : UniformDualOracleCircuit) (d : ℕ) (N K B L_q : ℕ → ℕ)
    (hK_pos : ∀ n, 0 < K n) (hLq_strict : StrictMono L_q)
    (hLq_pad : ∀ n, 2 * (2 * n + 1 +
      (2 * (subsetsUpTo d (N n)).length + 1 + (2 * K n + 1 + B n))) + 1 ≤ L_q n) :
    PromiseProblem (List Bool) where
  yes := {w | ∃ x i θ t, w = padThreshQuery (L_q x.length) x i θ t ∧
    i < (subsetsUpTo d (N x.length)).length ∧ θ < K x.length ∧ 1 ≤ t ∧ t ≤ B x.length ∧
    (t : ℝ) + 1 / (4 * (K x.length : ℝ)) ≤
      (B x.length : ℝ) * pTrueAt V d N x i + (θ : ℝ) / (K x.length : ℝ)}
  no := {w | ∃ x i θ t, w = padThreshQuery (L_q x.length) x i θ t ∧
    i < (subsetsUpTo d (N x.length)).length ∧ θ < K x.length ∧ 1 ≤ t ∧ t ≤ B x.length ∧
    (B x.length : ℝ) * pTrueAt V d N x i + (θ : ℝ) / (K x.length : ℝ) ≤
      (t : ℝ) - 1 / (4 * (K x.length : ℝ))}
  disjoint := by
    rw [Set.disjoint_left]
    rintro w ⟨x₁, i₁, θ₁, t₁, hw₁, hi₁, hθ₁, -, ht₁, hge⟩
      ⟨x₂, i₂, θ₂, t₂, hw₂, hi₂, hθ₂, -, ht₂, hle⟩
    have hlen : L_q x₁.length = L_q x₂.length := by
      rw [← length_padThreshQuery (L_q x₁.length) x₁ i₁ θ₁ t₁, ← hw₁, hw₂, length_padThreshQuery]
    have hxlen : x₁.length = x₂.length := hLq_strict.injective hlen
    have hpad1 := hLq_pad x₁.length
    have hpad2 := hLq_pad x₂.length
    have hdec1 : decThreshQuery w = (x₁, (i₁, (θ₁, t₁))) := by
      rw [hw₁]; exact decThreshQuery_pad (by omega)
    have hdec2 : decThreshQuery w = (x₂, (i₂, (θ₂, t₂))) := by
      rw [hw₂]; exact decThreshQuery_pad (by omega)
    have heq := hdec1.symm.trans hdec2
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hpos : (0 : ℝ) < 1 / (4 * (K x₁.length : ℝ)) := by
      have : (0 : ℝ) < K x₁.length := Nat.cast_pos.mpr (hK_pos x₁.length)
      positivity
    linarith

/-- `threshPromise` lies in `PromiseBQP` via `sparseProofSampler` and
`bernoulli_matrix_hoeffding_union`. -/
private theorem threshPromise_mem_PromiseBQP {V : UniformDualOracleCircuit}
    (hVo : V.IsOracleFree) (hVout : ∀ n, 0 < V.outLen n) {d : ℕ} {N K B L_q : ℕ → ℕ}
    (hN_pt : ComputableInPolyTime N encUnary encUnary)
    (hK_pt_u : ComputableInPolyTime K encUnary encUnary)
    (hB_pt_u : ComputableInPolyTime B encUnary encUnary)
    (hLq_pt : ComputableInPolyTime L_q encUnary encUnary)
    (hK_pos : ∀ n, 0 < K n) (hB_pos : ∀ n, 0 < B n)
    (hLq_strict : StrictMono L_q) (hLq_ge : ∀ n, n ≤ L_q n)
    (hLq_pad : ∀ n, 2 * (2 * n + 1 +
      (2 * (subsetsUpTo d (N n)).length + 1 + (2 * K n + 1 + B n))) + 1 ≤ L_q n) :
    threshPromise V d N K B L_q hK_pos hLq_strict hLq_pad ∈ PromiseBQP := by
  classical
  let M (n : ℕ) : ℕ := (subsetsUpTo d (N n)).length
  have hM_pt : ComputableInPolyTime M encUnary encUnary :=
    (ComputableInPolyTime.length_list (encList encUnary)).comp
      ((computableInPolyTime_subsetsUpTo d).comp hN_pt)
  let T_s (n : ℕ) : ℕ := (M n + 5) * (4 * K n * B n) ^ 2 + 1
  have hTs_pos (n : ℕ) : 0 < T_s n := Nat.succ_pos _
  have hTs_pt : ComputableInPolyTime T_s encUnary encUnary := by
    have hfac := ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (.const 4) hK_pt_u) hB_pt_u
    have hsq : ComputableInPolyTime (fun n => (4 * K n * B n) ^ 2) encUnary encUnary :=
      (ComputableInPolyTime.unary_mul' hfac hfac).of_enc_eq fun n => congrArg encUnary (by ring)
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hM_pt (.const 5)) hsq)
      (.const 1)
  let L_q2 (n : ℕ) : ℕ := 3 * L_q n + 1
  have hLq2_pt : ComputableInPolyTime L_q2 encUnary encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 3) hLq_pt) (.const 1)
  have hLq2_strict : StrictMono L_q2 := fun a b hab => by
    have := hLq_strict hab; dsimp only [L_q2]; omega
  have hLq2_ge (n : ℕ) : n ≤ L_q2 n := by have := hLq_ge n; dsimp only [L_q2]; omega
  let xOfU (u : List Bool) : List Bool :=
    let w := ((Decoder.pair Decoder.bits Decoder.bits).decode u).1
    let x := (decThreshQuery w).1
    let n := invStrictMono L_q2 u.length
    (x ++ List.replicate n false).take n
  have hxOfU_pt : ComputableInPolyTime xOfU encBits encBits := by
    have hw := (ComputableInPolyTime.fst encBits encBits).comp
      (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
    have hdecQ : ComputableInPolyTime decThreshQuery encBits encThreshQuery :=
      (ComputableInPolyTime.fst _ _).comp
        (Decoder.pair (Decoder.pair Decoder.bits (Decoder.pair Decoder.unary
          (Decoder.pair Decoder.unary Decoder.unary))) Decoder.bits).computableInPolyTime
    have hx := (ComputableInPolyTime.fst _ _).comp (hdecQ.comp hw)
    have hn := (computableInPolyTime_invStrictMono hLq2_pt).comp ComputableInPolyTime.length_bits
    exact (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsAppend hx ((ComputableInPolyTime.bitsReplicate false).comp hn))
      hn).of_enc_eq fun _ => rfl
  obtain ⟨F_id, hFido, hFidp, _, hFiddist⟩ :=
    UniformDualOracleCircuit.exists_ofPolyTimeList (f := fun w : List Bool => w) .id' .id'
      (fun _ => rfl)
  obtain ⟨F_x, hFxo, hFxp, _, hFxdist⟩ :=
    UniformDualOracleCircuit.exists_ofPolyTimeList hxOfU_pt
      (computableInPolyTime_invStrictMono hLq2_pt) (fun u => by simp [xOfU])
  let F_sp := F_x.comp (sparseProofSampler V hVout d N hN_pt T_s hTs_pt)
  let F_mid := F_id.bindPair F_sp
  let checkFn (v : List Bool) : List Bool :=
    let wz := (Decoder.pair Decoder.bits Decoder.bits).decode v
    let qv := decThreshQuery wz.1
    let x := qv.1
    let i := qv.2.1
    let θ := qv.2.2.1
    let t := qv.2.2.2
    let n := x.length
    let slice := (wz.2.drop (i * T_s n)).take (T_s n)
    let cnt := slice.count true
    [decide (t * K n * T_s n ≤ B n * K n * cnt + θ * T_s n)]
  have hcheck_pt : ComputableInPolyTime checkFn encBits encBits := by
    have hwz := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
    have hdecQ : ComputableInPolyTime decThreshQuery encBits encThreshQuery :=
      (ComputableInPolyTime.fst _ _).comp
        (Decoder.pair (Decoder.pair Decoder.bits (Decoder.pair Decoder.unary
          (Decoder.pair Decoder.unary Decoder.unary))) Decoder.bits).computableInPolyTime
    have hqv := hdecQ.comp ((ComputableInPolyTime.fst _ _).comp hwz)
    have hx := (ComputableInPolyTime.fst _ _).comp hqv
    have hi := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hqv)
    have hθ := (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hqv))
    have ht := (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hqv))
    have hn := ComputableInPolyTime.length_bits.comp hx
    have hz := (ComputableInPolyTime.snd _ _).comp hwz
    have hslice := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hz
        (ComputableInPolyTime.unary_mul' hi (hTs_pt.comp hn)))
      (hTs_pt.comp hn)
    have hcnt := ComputableInPolyTime.bitsCountWithInput hslice (.const true)
    have hK_b := ComputableInPolyTime.unary_to_binary.comp (hK_pt_u.comp hn)
    have hB_b := ComputableInPolyTime.unary_to_binary.comp (hB_pt_u.comp hn)
    have hTs_b := ComputableInPolyTime.unary_to_binary.comp (hTs_pt.comp hn)
    have ht_b := ComputableInPolyTime.unary_to_binary.comp ht
    have hθ_b := ComputableInPolyTime.unary_to_binary.comp hθ
    have hcnt_b := ComputableInPolyTime.unary_to_binary.comp hcnt
    have hlhs := ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' ht_b hK_b) hTs_b
    have hrhs := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' hB_b hK_b) hcnt_b)
      (ComputableInPolyTime.binary_mul' hθ_b hTs_b)
    exact (ComputableInPolyTime.binary_le' hlhs hrhs).of_enc_eq fun _ => rfl
  obtain ⟨F_check, hFco, hFcp, hFclen, hFcdist⟩ :=
    UniformDualOracleCircuit.exists_ofPolyTimeList hcheck_pt (.const 1) (fun _ => rfl)
  let F_all := F_mid.comp F_check
  have hFallo : F_all.IsOracleFree :=
    UniformDualOracleCircuit.isOracleFree_comp
      (UniformDualOracleCircuit.isOracleFree_bindPair hFido
        (UniformDualOracleCircuit.isOracleFree_comp hFxo
          (isOracleFree_sparseProofSampler hVo hVout d N hN_pt T_s hTs_pt))) hFco
  have hFallp : F_all.IsProofFree :=
    UniformDualOracleCircuit.isProofFree_comp
      (UniformDualOracleCircuit.isProofFree_bindPair hFidp
        (UniformDualOracleCircuit.isProofFree_comp hFxp
          (isProofFree_sparseProofSampler V hVout d N hN_pt T_s hTs_pt))) hFcp
  have hFallout : ∀ m, 0 < F_all.outLen m := fun m => by
    dsimp only [F_all]; rw [UniformDualOracleCircuit.outLen_comp, hFclen]; simp
  have hFdist_eq (x : List Bool) (i θ t : ℕ)
      (hi : i < M x.length) (hθ : θ < K x.length) (ht : t ≤ B x.length) :
      let n := x.length
      let Slist := subsetsUpTo d (N n)
      let pTrue (j : Fin (M n)) : ℝ := V.acceptProb ∅ (indicatorBits (N n) (Slist[j.1]'j.2)) x
      let μ := Cslib.Probability.PMF.pi fun q : Fin (M n) × Fin (T_s n) =>
        bernoulliPMF (pTrue q.1) (V.acceptProb_nonneg ∅ _ x) (V.acceptProb_le_one ∅ _ x)
      F_all.outputDist ∅ [] (padThreshQuery (L_q n) x i θ t) =
        μ.map fun bits =>
          let cnt := ((packSampleBits bits).drop (i * T_s n)).take (T_s n) |>.count true
          [decide (t * K n * T_s n ≤ B n * K n * cnt + θ * T_s n)] := by
    let n := x.length
    let w₀ := padThreshQuery (L_q n) x i θ t
    have hpad := hLq_pad n
    have hdec_w : decThreshQuery w₀ = (x, (i, (θ, t))) :=
      decThreshQuery_pad (by dsimp only [M, n] at hi hθ ht hpad ⊢; omega)
    have hlen_u : (encPair encBits encBits (w₀, w₀)).length = L_q2 n := by
      rw [length_encPair, encBits_apply]
      dsimp only [w₀, L_q2]
      rw [length_padThreshQuery]; omega
    have hx_eq : xOfU (encPair encBits encBits (w₀, w₀)) = x := by
      dsimp only [xOfU]
      rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc, hdec_w, hlen_u,
        invStrictMono_apply hLq2_strict hLq2_ge n, List.take_append_of_le_length le_rfl,
        List.take_length]
    dsimp only [F_all, F_mid, F_sp]
    rw [UniformDualOracleCircuit.outputDist_comp, UniformDualOracleCircuit.outputDist_bindPair,
      hFiddist ∅ [] w₀, PMF.pure_bind, UniformDualOracleCircuit.outputDist_comp,
      hFxdist ∅ [] _, PMF.pure_bind, hx_eq,
      outputDist_sparseProofSampler V hVout d N hN_pt T_s hTs_pt ∅ [] x,
      PMF.map_comp, PMF.bind_map]
    refine PMF.ext fun z => ?_
    rw [PMF.bind_apply, PMF.map_apply]
    refine tsum_congr fun bits => ?_
    simp only [Function.comp_apply]
    rw [hFcdist ∅ [] _]
    have hck : checkFn (encPair encBits encBits (w₀, packSampleBits bits)) =
        [decide (t * K n * T_s n ≤
          B n * K n * (((packSampleBits bits).drop (i * T_s n)).take (T_s n)).count true +
            θ * T_s n)] := by
      dsimp only [checkFn]
      rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc, hdec_w]
    change _ * (PMF.pure (checkFn (encPair encBits encBits (w₀, packSampleBits bits)))) z = _
    rw [hck, PMF.pure_apply]
    by_cases hz : z = [decide (t * K n * T_s n ≤
        B n * K n * (((packSampleBits bits).drop (i * T_s n)).take (T_s n)).count true +
          θ * T_s n)]
    · rw [ite_eq_left hz, ite_eq_left hz, mul_one]
    · rw [ite_eq_right hz, ite_eq_right hz, mul_zero]
  have hhoeff_bad (x : List Bool) :
      let n := x.length
      let Slist := subsetsUpTo d (N n)
      let pTrue (j : Fin (M n)) : ℝ := V.acceptProb ∅ (indicatorBits (N n) (Slist[j.1]'j.2)) x
      let μ := Cslib.Probability.PMF.pi fun q : Fin (M n) × Fin (T_s n) =>
        bernoulliPMF (pTrue q.1) (V.acceptProb_nonneg ∅ _ x) (V.acceptProb_le_one ∅ _ x)
      let ε₀ : ℝ := 1 / (4 * (K n : ℝ) * (B n : ℝ))
      (μ.toOuterMeasure {bits | ∃ j : Fin (M n),
        ε₀ ≤ |(∑ r : Fin (T_s n), if bits (j, r) then (1 : ℝ) else 0) / (T_s n : ℝ) -
          pTrue j|}).toReal ≤ 1 / 8 := by
    let n := x.length
    let Slist := subsetsUpTo d (N n)
    let pTrue (j : Fin (M n)) : ℝ := V.acceptProb ∅ (indicatorBits (N n) (Slist[j.1]'j.2)) x
    let ε₀ : ℝ := 1 / (4 * (K n : ℝ) * (B n : ℝ))
    have hbad := bernoulli_matrix_hoeffding_union (hTs_pos n) pTrue
      (fun j => V.acceptProb_nonneg ∅ _ x) (fun j => V.acceptProb_le_one ∅ _ x)
      (by dsimp only [ε₀]; positivity : 0 ≤ ε₀)
    have hx_ge : ((3 : ℕ) : ℝ) + (M n : ℝ) + 2 ≤ 2 * (T_s n : ℝ) * ε₀ ^ 2 := by
      have hTge : ((M n + 5 : ℕ) : ℝ) * (4 * (K n : ℝ) * (B n : ℝ)) ^ 2 ≤ (T_s n : ℝ) := by
        have : (M n + 5) * (4 * K n * B n) ^ 2 ≤ T_s n := by dsimp only [T_s]; omega
        exact_mod_cast this
      have hsq : (4 * (K n : ℝ) * (B n : ℝ)) ^ 2 * ε₀ ^ 2 = 1 := by
        dsimp only [ε₀]
        have hK0 : (K n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hK_pos n)).ne'
        have hB0 : (B n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hB_pos n)).ne'
        field_simp
      have hmul := mul_le_mul_of_nonneg_right hTge (sq_nonneg ε₀)
      rw [mul_assoc, hsq, mul_one] at hmul
      push_cast at hmul ⊢
      linarith
    have hprod := two_mul_exp_le_inv_two_pow 3 (M n) hx_ge
    have hneg : -2 * (T_s n : ℝ) * ε₀ ^ 2 = -(2 * (T_s n : ℝ) * ε₀ ^ 2) := by ring
    rw [hneg] at hbad
    exact hbad.trans (hprod.trans (by norm_num))
  refine ⟨F_all.toUniformCircuitFamily hFallo hFallp hFallout, fun w hw => ?_, fun w hw => ?_⟩
  · rw [UniformDualOracleCircuit.acceptProb_toUniformCircuitFamily]
    obtain ⟨x, i, θ, t, rfl, hi, hθ, -, ht, hge⟩ := hw
    let n := x.length
    let Slist := subsetsUpTo d (N n)
    let pTrue (j : Fin (M n)) : ℝ := V.acceptProb ∅ (indicatorBits (N n) (Slist[j.1]'j.2)) x
    let μ := Cslib.Probability.PMF.pi fun q : Fin (M n) × Fin (T_s n) =>
      bernoulliPMF (pTrue q.1) (V.acceptProb_nonneg ∅ _ x) (V.acceptProb_le_one ∅ _ x)
    rw [UniformDualOracleCircuit.acceptProb_eq_toOuterMeasure_outputDist _ _ _ _ (hFallout _),
      hFdist_eq x i θ t hi hθ ht, PMF.toOuterMeasure_map_apply]
    let ε₀ : ℝ := 1 / (4 * (K n : ℝ) * (B n : ℝ))
    let Good : Set (Fin (M n) × Fin (T_s n) → Bool) :=
      {bits | ∀ j : Fin (M n),
        |(∑ r : Fin (T_s n), if bits (j, r) then (1 : ℝ) else 0) / (T_s n : ℝ) - pTrue j| < ε₀}
    have hsub : Good ⊆ (fun bits =>
        [decide (t * K n * T_s n ≤
          B n * K n * (((packSampleBits bits).drop (i * T_s n)).take (T_s n)).count true +
            θ * T_s n)]) ⁻¹' {r | r.headD false = true} := by
      intro bits hbits
      have hlo := (abs_lt.mp (hbits ⟨i, hi⟩)).1
      have hp_eq : pTrue ⟨i, hi⟩ = pTrueAt V d N x i := by
        dsimp only [pTrue, pTrueAt, Slist, n]; rw [dite_eq_left hi]
      rw [hp_eq, ← count_drop_take_packSampleBits bits ⟨i, hi⟩] at hlo
      have hKR : (0 : ℝ) < K n := Nat.cast_pos.mpr (hK_pos n)
      have hBR : (0 : ℝ) < B n := Nat.cast_pos.mpr (hB_pos n)
      have hTsR : (0 : ℝ) < T_s n := Nat.cast_pos.mpr (hTs_pos n)
      have hineq : (t : ℝ) ≤ (B n : ℝ) *
          (((((packSampleBits bits).drop (i * T_s n)).take (T_s n)).count true : ℝ) / (T_s n : ℝ)) +
          (θ : ℝ) / (K n : ℝ) := by
        have hBε : (B n : ℝ) * ε₀ = 1 / (4 * (K n : ℝ)) := by dsimp only [ε₀]; field_simp
        have := mul_lt_mul_of_pos_left hlo hBR
        linarith
      have hmul : (t : ℝ) * (K n : ℝ) * (T_s n : ℝ) ≤
          (B n : ℝ) * (K n : ℝ) *
            ((((packSampleBits bits).drop (i * T_s n)).take (T_s n)).count true : ℝ) +
            (θ : ℝ) * (T_s n : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hineq (by positivity : (0 : ℝ) ≤ K n * T_s n)
        have h2 : ((B n : ℝ) *
              (((((packSampleBits bits).drop (i * T_s n)).take (T_s n)).count true : ℝ) /
                (T_s n : ℝ)) + (θ : ℝ) / (K n : ℝ)) * ((K n : ℝ) * (T_s n : ℝ)) =
            (B n : ℝ) * (K n : ℝ) *
              ((((packSampleBits bits).drop (i * T_s n)).take (T_s n)).count true : ℝ) +
              (θ : ℝ) * (T_s n : ℝ) := by field_simp
        linarith
      have hnat : t * K n * T_s n ≤
          B n * K n * (((packSampleBits bits).drop (i * T_s n)).take (T_s n)).count true +
            θ * T_s n := by exact_mod_cast hmul
      simp [hnat]
    have hmono := ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)
    change (μ.toOuterMeasure Good).toReal ≤ _ at hmono
    have hbad_le : (μ.toOuterMeasure Goodᶜ).toReal ≤ 1 / 8 := by
      have hcompl_eq : Goodᶜ = {bits | ∃ j : Fin (M n),
          ε₀ ≤ |(∑ r : Fin (T_s n), if bits (j, r) then (1 : ℝ) else 0) / (T_s n : ℝ) -
            pTrue j|} := by ext bits; simp [Good]
      rw [hcompl_eq]; exact hhoeff_bad x
    rw [pmf_toOuterMeasure_compl_toReal] at hbad_le
    linarith
  · rw [UniformDualOracleCircuit.acceptProb_toUniformCircuitFamily]
    obtain ⟨x, i, θ, t, rfl, hi, hθ, -, ht, hle⟩ := hw
    let n := x.length
    let Slist := subsetsUpTo d (N n)
    let pTrue (j : Fin (M n)) : ℝ := V.acceptProb ∅ (indicatorBits (N n) (Slist[j.1]'j.2)) x
    let μ := Cslib.Probability.PMF.pi fun q : Fin (M n) × Fin (T_s n) =>
      bernoulliPMF (pTrue q.1) (V.acceptProb_nonneg ∅ _ x) (V.acceptProb_le_one ∅ _ x)
    rw [UniformDualOracleCircuit.acceptProb_eq_toOuterMeasure_outputDist _ _ _ _ (hFallout _),
      hFdist_eq x i θ t hi hθ ht, PMF.toOuterMeasure_map_apply]
    let ε₀ : ℝ := 1 / (4 * (K n : ℝ) * (B n : ℝ))
    let Bad : Set (Fin (M n) × Fin (T_s n) → Bool) :=
      {bits | ∃ j : Fin (M n),
        ε₀ ≤ |(∑ r : Fin (T_s n), if bits (j, r) then (1 : ℝ) else 0) / (T_s n : ℝ) - pTrue j|}
    have hsub : (fun bits =>
        [decide (t * K n * T_s n ≤
          B n * K n * (((packSampleBits bits).drop (i * T_s n)).take (T_s n)).count true +
            θ * T_s n)]) ⁻¹' {r | r.headD false = true} ⊆ Bad := by
      intro bits hbits
      by_contra hnot
      have hi_good : |(∑ r : Fin (T_s n), if bits (⟨i, hi⟩, r) then (1 : ℝ) else 0) / (T_s n : ℝ) -
          pTrue ⟨i, hi⟩| < ε₀ := not_le.mp fun h => hnot ⟨⟨i, hi⟩, h⟩
      have hp_eq : pTrue ⟨i, hi⟩ = pTrueAt V d N x i := by
        dsimp only [pTrue, pTrueAt, Slist, n]; rw [dite_eq_left hi]
      have hhi := (abs_lt.mp hi_good).2
      rw [hp_eq, ← count_drop_take_packSampleBits bits ⟨i, hi⟩] at hhi
      have hKR : (0 : ℝ) < K n := Nat.cast_pos.mpr (hK_pos n)
      have hBR : (0 : ℝ) < B n := Nat.cast_pos.mpr (hB_pos n)
      have hTsR : (0 : ℝ) < T_s n := Nat.cast_pos.mpr (hTs_pos n)
      have hlt_real : (B n : ℝ) *
          (((((packSampleBits bits).drop (i * T_s n)).take (T_s n)).count true : ℝ) / (T_s n : ℝ)) +
          (θ : ℝ) / (K n : ℝ) < (t : ℝ) := by
        have hBε : (B n : ℝ) * ε₀ = 1 / (4 * (K n : ℝ)) := by dsimp only [ε₀]; field_simp
        have := mul_lt_mul_of_pos_left hhi hBR
        linarith
      have hmul_lt : (B n : ℝ) * (K n : ℝ) *
            ((((packSampleBits bits).drop (i * T_s n)).take (T_s n)).count true : ℝ) +
            (θ : ℝ) * (T_s n : ℝ) < (t : ℝ) * (K n : ℝ) * (T_s n : ℝ) := by
        have h1 := mul_lt_mul_of_pos_right hlt_real (by positivity : (0 : ℝ) < K n * T_s n)
        have h2 : ((B n : ℝ) *
              (((((packSampleBits bits).drop (i * T_s n)).take (T_s n)).count true : ℝ) /
                (T_s n : ℝ)) + (θ : ℝ) / (K n : ℝ)) * ((K n : ℝ) * (T_s n : ℝ)) =
            (B n : ℝ) * (K n : ℝ) *
              ((((packSampleBits bits).drop (i * T_s n)).take (T_s n)).count true : ℝ) +
              (θ : ℝ) * (T_s n : ℝ) := by field_simp
        linarith
      have hnat : t * K n * T_s n ≤
          B n * K n * (((packSampleBits bits).drop (i * T_s n)).take (T_s n)).count true +
            θ * T_s n := by simpa [Set.mem_preimage] using hbits
      have hnatR : (t : ℝ) * (K n : ℝ) * (T_s n : ℝ) ≤
          (B n : ℝ) * (K n : ℝ) *
            ((((packSampleBits bits).drop (i * T_s n)).take (T_s n)).count true : ℝ) +
            (θ : ℝ) * (T_s n : ℝ) := by exact_mod_cast hnat
      linarith
    have hmono := ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)
    change (μ.toOuterMeasure _).toReal ≤ (μ.toOuterMeasure Bad).toReal at hmono
    have hbad := hhoeff_bad x
    dsimp only [μ, Bad, ε₀, n, Slist, pTrue] at hmono hbad ⊢
    linarith

/-- **Direction 1 of `prop:alt_charac`**:
`QCPCP_Q[O(1)] ⊆ PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP}`. -/
theorem QCPCP_Q_const_subset_PCPWithBQPOracle :
    (⋃ q : ℕ, QCPCP_Q (fun _ => q) (fun _ => 2 / 3) (fun _ => 1 / 3)) ⊆ PCPWithBQPOracle := by
  classical
  rintro A hA
  obtain ⟨_, ⟨q, rfl⟩, _, ⟨p, rfl⟩, V, hVo, hVpq, hVout, hyes, hno⟩ := hA
  let δ' : ℝ := 1 / 16
  obtain ⟨V_H, c_r, p_H, hVH_pt, hVH_coins, hVH_q3, hVH_qlt, hVH_comp, hVH_sound, _⟩ :=
    lem_hastad_PCP_encoded mlptp_mem_NP (δ := δ' / 4) (by norm_num)
  let d := 2 * q
  let N (n : ℕ) : ℕ := p.eval n
  have hN_pt : ComputableInPolyTime N encUnary encUnary := ComputableInPolyTime.unary_eval p
  let M (n : ℕ) : ℕ := (subsetsUpTo d (N n)).length
  have hM_pt : ComputableInPolyTime M encUnary encUnary :=
    (ComputableInPolyTime.length_list (encList encUnary)).comp
      ((computableInPolyTime_subsetsUpTo d).comp hN_pt)
  have hM_pos (n : ℕ) : 0 < M n := by
    dsimp only [M]; rw [length_subsetsUpTo]; exact monomialCount_pos _ _
  have hM_mono : Monotone M := fun a b hab => by
    dsimp only [M]
    rw [length_subsetsUpTo, length_subsetsUpTo, ← card_filter_card_le_eq_monomialCount,
      ← card_filter_card_le_eq_monomialCount]
    let e : Fin (N a) ↪ Fin (N b) := Fin.castLEEmb (eval_poly_mono p hab)
    refine Finset.card_le_card_of_injOn (fun S => S.map e) ?_
      (fun _ _ _ _ h => Finset.map_injective e h)
    intro S hS
    rw [Finset.mem_coe, Finset.mem_filter] at hS ⊢
    exact ⟨Finset.mem_univ _, by rw [Finset.card_map]; exact hS.2⟩
  let C_K : ℕ := 129
  let k (n : ℕ) : ℕ := Nat.log 2 (C_K * M n + 1) + 1
  have hk_pt : ComputableInPolyTime k encUnary encUnary :=
    computableInPolyTime_log_succ_unary.comp
      (ComputableInPolyTime.unary_mul' (.const C_K) hM_pt)
  let K (n : ℕ) : ℕ := 2 ^ k n
  have hK_gt (n : ℕ) : C_K * M n + 1 < K n := Nat.lt_pow_succ_log_self one_lt_two _
  have hK_le (n : ℕ) : K n ≤ 2 * (C_K * M n + 1) := by
    have h1 : 2 ^ Nat.log 2 (C_K * M n + 1) ≤ C_K * M n + 1 :=
      Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
    dsimp only [K, k]; rw [pow_succ']; omega
  have hK_pos (n : ℕ) : 0 < K n := pow_pos (by omega) _
  have hK_pt_u : ComputableInPolyTime K encUnary encUnary :=
    computableInPolyTime_two_pow_unary hk_pt
      (ComputableInPolyTime.unary_mul' (.const 2)
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const C_K) hM_pt) (.const 1)))
      hK_le
  have hK_mono : Monotone K := fun a b hab =>
    Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right
      (Nat.log_mono_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hM_mono hab)) 1)) 1)
  have hM_div_K (n : ℕ) : (M n : ℝ) / (K n : ℝ) ≤ δ' / 8 := by
    have h1 : (129 : ℝ) * (M n : ℝ) ≤ (K n : ℝ) := by
      have : 129 * M n ≤ K n := by have := hK_gt n; dsimp only [C_K] at this; omega
      exact_mod_cast this
    rw [div_le_iff₀ (Nat.cast_pos.mpr (hK_pos n))]
    dsimp only [δ']
    linarith
  let B (n : ℕ) : ℕ := 16 * M n * 2 ^ d + 1
  have hB_pos (n : ℕ) : 0 < B n := Nat.succ_pos _
  have hB_pt_u : ComputableInPolyTime B encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (.const 16) hM_pt) (.const (2 ^ d))) (.const 1)
  have hB_mono : Monotone B := fun a b hab => by
    have := Nat.mul_le_mul_right (2 ^ d) (Nat.mul_le_mul_left 16 (hM_mono hab))
    dsimp only [B]; omega
  let L_q (n : ℕ) : ℕ := 2 * (2 * n + 1 + (2 * M n + 1 + (2 * K n + 1 + B n))) + 2
  have hLq_pt : ComputableInPolyTime L_q encUnary encUnary := by
    let uA := @ComputableInPolyTime.unary_add'
    let uM := @ComputableInPolyTime.unary_mul'
    exact uA (uM (.const 2) (uA (uA (uM (.const 2) .id') (.const 1))
      (uA (uA (uM (.const 2) hM_pt) (.const 1))
        (uA (uA (uM (.const 2) hK_pt_u) (.const 1)) hB_pt_u)))) (.const 2)
  have hLq_strict : StrictMono L_q := fun a b hab => by
    have := hM_mono hab.le; have := hK_mono hab.le; have := hB_mono hab.le
    dsimp only [L_q]; omega
  have hLq_ge (n : ℕ) : n ≤ L_q n := by dsimp only [L_q]; omega
  have hLq_pad (n : ℕ) : 2 * (2 * n + 1 +
      (2 * (subsetsUpTo d (N n)).length + 1 + (2 * K n + 1 + B n))) + 1 ≤ L_q n := by
    dsimp only [L_q, M]; omega
  let P_thresh : PromiseProblem (List Bool) := threshPromise V d N K B L_q hK_pos hLq_strict hLq_pad
  have hP_BQP : P_thresh ∈ PromiseBQP :=
    threshPromise_mem_PromiseBQP hVo hVout hN_pt hK_pt_u hB_pt_u hLq_pt hK_pos hB_pos
      hLq_strict hLq_ge hLq_pad
  -- Reuse `buildMLPTP` on the flattened 1-bit oracle replies `reps.map (fun b => b.headD false)`!
  let instOfNRep (q : ℕ × List (List Bool)) : MLPTPInstance :=
    buildMLPTP d (N q.1) (B q.1) 1 2 (q.2.map fun b => b.headD false)
  have hinstN_pt : ComputableInPolyTime instOfNRep (encPair encUnary (encList encBits)) encMLPTP :=
    computableInPolyTime_buildMLPTP d (hN_pt.comp (.fst _ _)) (hB_pt_u.comp (.fst _ _))
      (.const 1) (.const 2)
      (ComputableInPolyTime.listToBits.comp
        ((ComputableInPolyTime.map
          (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false)).comp (.snd _ _)))
  obtain ⟨Ce', De', hCe'⟩ := hinstN_pt.polyBounded_length.exists_le
  have hrepIn_pt : ComputableInPolyTime (fun n => 2 * n + 1 + M n * B n * 3 + 1)
      encUnary encUnary := by
    let uA := @ComputableInPolyTime.unary_add'
    let uM := @ComputableInPolyTime.unary_mul'
    exact uA (uA (uA (uM (.const 2) .id') (.const 1)) (uM (uM hM_pt hB_pt_u) (.const 3))) (.const 1)
  obtain ⟨Cin, Din, hCin⟩ := hrepIn_pt.polyBounded_length.exists_le
  let P_enc : Polynomial ℕ :=
    Polynomial.C Ce' * (Polynomial.C Cin * (Polynomial.X + 1) ^ Din) ^ De'
  have hPenc_ge (n : ℕ) (reps : List (List Bool)) (hreps_len : reps.length = M n * B n)
      (hreps_bit : ∀ r ∈ reps, r.length ≤ 1) :
      (encMLPTP (instOfNRep (n, reps))).length ≤ P_enc.eval n := by
    have h1 := hCe' (n, reps)
    have h2 := hCin n
    simp only [encUnary_apply, List.length_replicate] at h2
    have hlen_reps : (encList encBits reps).length ≤ M n * B n * 3 := by
      simpa [hreps_len] using length_encList_le encBits reps (b := 1) fun r hr => by
        rw [encBits_apply]; exact hreps_bit r hr
    have hlen_in : (encPair encUnary (encList encBits) (n, reps)).length + 1 ≤
        2 * n + 1 + M n * B n * 3 + 1 := by
      rw [length_encPair, encUnary_apply, List.length_replicate]; dsimp only; omega
    have h3 : (encPair encUnary (encList encBits) (n, reps)).length + 1 ≤
        Cin * (n + 1) ^ Din := hlen_in.trans h2
    have h4 := Nat.mul_le_mul_left Ce' (Nat.pow_le_pow_left h3 De')
    have hev : P_enc.eval n = Ce' * (Cin * (n + 1) ^ Din) ^ De' := by simp [P_enc]
    rw [hev]; exact h1.trans h4
  let P_block : Polynomial ℕ := p_H.comp P_enc
  let r_H (n : ℕ) : ℕ := c_r * (Nat.log 2 (P_enc.eval n + 1) + 1)
  have hrH_pt : ComputableInPolyTime r_H encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const c_r)
      (computableInPolyTime_log_succ_unary.comp (ComputableInPolyTime.unary_eval P_enc))
  obtain ⟨Ck, Dk, hCk⟩ := (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (.const C_K) hM_pt) (.const 1)).polyBounded_length.exists_le
  obtain ⟨Cp, Dp, hCp⟩ := (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_eval P_enc) (.const 1)).polyBounded_length.exists_le
  let P_proof : Polynomial ℕ :=
    Polynomial.C (2 * (Ck + 1)) * (Polynomial.X + 1) ^ Dk * P_block
  have hPproof_ge (n : ℕ) : K n * P_block.eval n ≤ P_proof.eval n := by
    have hk1 : C_K * M n + 1 ≤ (Ck + 1) * (n + 1) ^ Dk := by
      have h := hCk n
      simp only [encUnary_apply, List.length_replicate] at h
      have := Nat.le_mul_of_pos_left ((n + 1) ^ Dk) (Nat.succ_pos Ck)
      nlinarith
    have hK_bd : K n ≤ 2 * (Ck + 1) * (n + 1) ^ Dk := by
      have := hK_le n; nlinarith
    have hev : P_proof.eval n = (2 * (Ck + 1) * (n + 1) ^ Dk) * P_block.eval n := by
      simp [P_proof]
    rw [hev]
    exact Nat.mul_le_mul_right _ hK_bd
  have hlog_poly (C D n : ℕ) (hC : 0 < C) :
      Nat.log 2 (C * (n + 1) ^ D) + 1 ≤ (Nat.log 2 C + 2 * D + 2) * (Nat.log 2 n + 1) := by
    have h1 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) :=
      Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self one_lt_two n)
    have hC1 : C ≤ 2 ^ (Nat.log 2 C + 1) := (Nat.lt_pow_succ_log_self one_lt_two C).le
    have hpow : C * (n + 1) ^ D ≤ 2 ^ (Nat.log 2 C + 1 + D * (Nat.log 2 n + 1)) := by
      rw [pow_add, pow_mul']
      exact Nat.mul_le_mul hC1 (Nat.pow_le_pow_left h1 D)
    have hlog_le : Nat.log 2 (C * (n + 1) ^ D) ≤ Nat.log 2 C + 1 + D * (Nat.log 2 n + 1) :=
      (Nat.log_mono_right hpow).trans (by rw [Nat.log_pow one_lt_two])
    have hge1 : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
    nlinarith
  let c_coins : ℕ :=
    (Nat.log 2 (Ck + 1) + 2 * Dk + 2) + 2 * c_r * (Nat.log 2 (Cp + 1) + 2 * Dp + 2)
  have hcoins_le (n : ℕ) : k n + 2 * r_H n ≤ c_coins * (Nat.log 2 n + 1) := by
    have hk1 : C_K * M n + 1 ≤ (Ck + 1) * (n + 1) ^ Dk := by
      have h := hCk n
      simp only [encUnary_apply, List.length_replicate] at h
      have := Nat.le_mul_of_pos_left ((n + 1) ^ Dk) (Nat.succ_pos Ck)
      nlinarith
    have hp1 : P_enc.eval n + 1 ≤ (Cp + 1) * (n + 1) ^ Dp := by
      have h := hCp n
      simp only [encUnary_apply, List.length_replicate] at h
      nlinarith
    have hk_bd : k n ≤ (Nat.log 2 (Ck + 1) + 2 * Dk + 2) * (Nat.log 2 n + 1) :=
      (Nat.add_le_add_right (Nat.log_mono_right hk1) 1).trans
        (hlog_poly (Ck + 1) Dk n (Nat.succ_pos Ck))
    have hr_bd : r_H n ≤ c_r * ((Nat.log 2 (Cp + 1) + 2 * Dp + 2) * (Nat.log 2 n + 1)) :=
      Nat.mul_le_mul_left c_r ((Nat.add_le_add_right (Nat.log_mono_right hp1) 1).trans
        (hlog_poly (Cp + 1) Dp n (Nat.succ_pos Cp)))
    dsimp only [c_coins]
    nlinarith
  let qList (p : List Bool × List Bool) : List (List Bool) :=
    let n := p.1.length
    let θ := binaryValue (p.2.take (k n))
    (List.range (M n)).flatMap fun i =>
      (List.range (B n)).map fun t0 => padThreshQuery (L_q n) p.1 i θ (t0 + 1)
  have hqList_pt : ComputableInPolyTime qList (encPair encBits encBits) (encList encBits) := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have hρ := ComputableInPolyTime.snd encBits encBits
    have hn := ComputableInPolyTime.length_bits.comp hx
    have hθ_u : ComputableInPolyTime
        (fun p : List Bool × List Bool => binaryValue (p.2.take (k p.1.length)))
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded
        (ComputableInPolyTime.bitsBinaryValue.comp
          (ComputableInPolyTime.bitsTakeWithInput hρ (hk_pt.comp hn)))
        (hK_pt_u.comp hn)
        fun p => by
          have hlt := binaryValue_lt_two_pow (p.2.take (k p.1.length))
          have hle : (p.2.take (k p.1.length)).length ≤ k p.1.length := List.length_take_le _ _
          exact hlt.le.trans (Nat.pow_le_pow_right (by omega) hle)
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (hM_pt.comp hn)) ?_
    have hp := ComputableInPolyTime.fst (encPair encBits encBits) encUnary
    have hi := ComputableInPolyTime.snd (encPair encBits encBits) encUnary
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (hB_pt_u.comp (hn.comp hp))) ?_
    have hq := ComputableInPolyTime.fst (encPair (encPair encBits encBits) encUnary) encUnary
    have ht0 := ComputableInPolyTime.snd (encPair (encPair encBits encBits) encUnary) encUnary
    have hpair : ComputableInPolyTime
        (fun u : ((List Bool × List Bool) × ℕ) × ℕ =>
          encThreshQuery (u.1.1.1, (u.1.2,
            (binaryValue (u.1.1.2.take (k u.1.1.1.length)), u.2 + 1))))
        (encPair (encPair (encPair encBits encBits) encUnary) encUnary) encBits :=
      (ComputableInPolyTime.of_eq (f := encThreshQuery) (encOut := encBits) fun _ => rfl).comp
        ((hx.comp (hp.comp hq)).prod
          ((hi.comp hq).prod
            ((hθ_u.comp (hp.comp hq)).prod (ComputableInPolyTime.unary_add' ht0 (.const 1)))))
    have hfr := (ComputableInPolyTime.bitsFrame encBits).comp hpair
    have hL := hLq_pt.comp (hn.comp (hp.comp hq))
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsAppend hfr ((ComputableInPolyTime.bitsReplicate false).comp hL)) hL
  let queriesPost (p : List Bool × List Bool) (reps : List (List Bool)) : List ℕ :=
    let n := p.1.length
    let inst := instOfNRep (n, reps)
    let θ := binaryValue (p.2.take (k n))
    let c := (List.range (r_H n + 1)).idxOf (V_H.coins inst)
    let ρ₁ := ((p.2.drop (k n)).take (r_H n)).take c
    let ρ₂ := (p.2.drop (k n + r_H n)).take c
    (V_H.queries (inst, ρ₁) ++ V_H.queries (inst, ρ₂)).map (· + θ * P_block.eval n)
  let verdictPost (q : (List Bool × List Bool) × List Bool) (reps : List (List Bool)) : Bool :=
    let n := q.1.1.length
    let inst := instOfNRep (n, reps)
    let c := (List.range (r_H n + 1)).idxOf (V_H.coins inst)
    let ρ₁ := ((q.1.2.drop (k n)).take (r_H n)).take c
    let ρ₂ := (q.1.2.drop (k n + r_H n)).take c
    let q₁ := (V_H.queries (inst, ρ₁)).length
    V_H.verdict ((inst, ρ₁), q.2.take q₁) && V_H.verdict ((inst, ρ₂), q.2.drop q₁)
  let V_pcp : OraclePCPVerifier := {
    coins := fun x => k x.length + 2 * r_H x.length
    queries := fun p => queriesPost p <$> queryWordsTake1 (qList p)
    verdict := fun q => verdictPost q <$> queryWordsTake1 (qList q.1)
  }
  have hVpcp_pt : V_pcp.PolyTime := by
    have hcoins_pt : ComputableInPolyTime V_pcp.coins encBits encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (hk_pt.comp ComputableInPolyTime.length_bits)
          (ComputableInPolyTime.unary_mul' (.const 2)
            (hrH_pt.comp ComputableInPolyTime.length_bits)))
    have hq_ppt : IsOraclePPTOn (encPair encBits encBits) (encList encBits)
        (fun p => OracleComp.interpret ProbOracleComp.query (queryWordsTake1 (qList p))) := by
      simp_rw [interpret_prob_queryWordsTake1]
      exact IsOraclePPTOn.mapM_query_take () hqList_pt (.const 1)
    have hqueriesPost_pt : ComputableInPolyTime
        (fun u : (List Bool × List Bool) × List (List Bool) => queriesPost u.1 u.2)
        (encPair (encPair encBits encBits) (encList encBits)) (encList encNat) := by
      have hp := ComputableInPolyTime.fst (encPair encBits encBits) (encList encBits)
      have hreps := ComputableInPolyTime.snd (encPair encBits encBits) (encList encBits)
      have hx := (ComputableInPolyTime.fst encBits encBits).comp hp
      have hρ := (ComputableInPolyTime.snd encBits encBits).comp hp
      have hn := ComputableInPolyTime.length_bits.comp hx
      have hinst := hinstN_pt.comp (hn.prod hreps)
      have hθ := ComputableInPolyTime.bitsBinaryValue.comp
        (ComputableInPolyTime.bitsTakeWithInput hρ (hk_pt.comp hn))
      have hc := (ComputableInPolyTime.idxOf encNat).comp
        (((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
          (ComputableInPolyTime.range.comp
            (ComputableInPolyTime.unary_add' (hrH_pt.comp hn) (.const 1)))).prod
          (hVH_pt.coins.comp hinst))
      have hρ₁ := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsDropWithInput hρ (hk_pt.comp hn)) (hrH_pt.comp hn)) hc
      have hρ₂ := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hρ
          (ComputableInPolyTime.unary_add' (hk_pt.comp hn) (hrH_pt.comp hn))) hc
      have hqs12 := (ComputableInPolyTime.listAppend encNat).comp
        ((hVH_pt.queries.comp (hinst.prod hρ₁)).prod (hVH_pt.queries.comp (hinst.prod hρ₂)))
      have hshift_b := ComputableInPolyTime.binary_mul' hθ
        (ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.unary_eval P_block).comp hn))
      have hadd := (ComputableInPolyTime.binary_add' (.snd _ _)
        (hshift_b.comp (.fst _ _))).of_enc_eq
        (g := fun (p : ((List Bool × List Bool) × List (List Bool)) × ℕ) =>
          p.2 + binaryValue (p.1.1.2.take (k p.1.1.1.length)) * P_block.eval p.1.1.1.length)
        fun _ => rfl
      exact (ComputableInPolyTime.mapWithInput
        (f := fun (u : (List Bool × List Bool) × List (List Bool)) (x : ℕ) =>
          x + binaryValue (u.1.2.take (k u.1.1.length)) * P_block.eval u.1.1.length)
        hqs12 hadd).of_enc_eq
        fun u => by dsimp only [queriesPost, Function.comp_apply]; simp only [List.map_id']
    have hverdictPost_pt : ComputableInPolyTime
        (fun u : ((List Bool × List Bool) × List Bool) × List (List Bool) => verdictPost u.1 u.2)
        (encPair (encPair (encPair encBits encBits) encBits) (encList encBits)) encBool := by
      have hq := ComputableInPolyTime.fst
        (encPair (encPair encBits encBits) encBits) (encList encBits)
      have hreps := ComputableInPolyTime.snd
        (encPair (encPair encBits encBits) encBits) (encList encBits)
      have hp := (ComputableInPolyTime.fst (encPair encBits encBits) encBits).comp hq
      have hans := (ComputableInPolyTime.snd (encPair encBits encBits) encBits).comp hq
      have hx := (ComputableInPolyTime.fst encBits encBits).comp hp
      have hρ := (ComputableInPolyTime.snd encBits encBits).comp hp
      have hn := ComputableInPolyTime.length_bits.comp hx
      have hinst := hinstN_pt.comp (hn.prod hreps)
      have hc := (ComputableInPolyTime.idxOf encNat).comp
        (((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
          (ComputableInPolyTime.range.comp
            (ComputableInPolyTime.unary_add' (hrH_pt.comp hn) (.const 1)))).prod
          (hVH_pt.coins.comp hinst))
      have hρ₁ := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsTakeWithInput
          (ComputableInPolyTime.bitsDropWithInput hρ (hk_pt.comp hn)) (hrH_pt.comp hn)) hc
      have hρ₂ := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hρ
          (ComputableInPolyTime.unary_add' (hk_pt.comp hn) (hrH_pt.comp hn))) hc
      have hq₁ := (ComputableInPolyTime.length_list encNat).comp
        (hVH_pt.queries.comp (hinst.prod hρ₁))
      have hv₁ := hVH_pt.verdict.comp
        ((hinst.prod hρ₁).prod (ComputableInPolyTime.bitsTakeWithInput hans hq₁))
      have hv₂ := hVH_pt.verdict.comp
        ((hinst.prod hρ₂).prod (ComputableInPolyTime.bitsDropWithInput hans hq₁))
      exact (ComputableInPolyTime.bool_and.comp (hv₁.prod hv₂)).of_enc_eq
        fun u => by dsimp only [verdictPost, Function.comp_apply]; simp only [List.map_id']
    refine ⟨hcoins_pt, ?_, ?_⟩
    · refine (hq_ppt.map_with hqueriesPost_pt).congr fun p State oracle s => ?_
      dsimp only [V_pcp]; rw [OracleComp.interpret_map]
    · refine ((hq_ppt.preprocess (.fst _ _)).map_with hverdictPost_pt).congr fun q S o s => ?_
      dsimp only [V_pcp]; rw [OracleComp.interpret_map]
  -- Deterministic rounded bit matrix and target `MLPTPInstance` for each shift `θ`.
  let detBits (x : List Bool) (θ : Fin (K x.length)) :
      Fin (M x.length) × Fin (B x.length) → Bool := fun ij =>
    decide (ij.2.1 < ⌊(B x.length : ℝ) * pTrueAt V d N x ij.1.1 +
      (θ.1 : ℝ) / (K x.length : ℝ)⌋₊)
  let trueInstOf (x : List Bool) (θ : Fin (K x.length)) : MLPTPInstance :=
    buildMLPTP d (N x.length) (B x.length) 1 2 (packSampleBits (detBits x θ))
  have htrue_err (x : List Bool) (θ : Fin (K x.length)) (yFn : Fin (N x.length) → Bool) :
      |(trueInstOf x θ).evalReal (List.ofFn yFn) - V.acceptProb ∅ (List.ofFn yFn) x| ≤
        (M x.length : ℝ) * (2 : ℝ) ^ d / (B x.length : ℝ) := by
    let n := x.length
    have hgood : ∀ i : Fin (M n),
        |(∑ r : Fin (B n), if detBits x θ (i, r) then (1 : ℝ) else 0) / (B n : ℝ) -
          V.acceptProb ∅ (indicatorBits (N n) ((subsetsUpTo d (N n))[i.1]'i.2)) x| ≤
        1 / (B n : ℝ) := by
      intro i
      have hp_eq : pTrueAt V d N x i.1 =
          V.acceptProb ∅ (indicatorBits (N n) ((subsetsUpTo d (N n))[i.1]'i.2)) x := by
        dsimp only [pTrueAt, n]; rw [dite_eq_left i.2]
      rw [← hp_eq]
      let r : ℕ := ⌊(B n : ℝ) * pTrueAt V d N x i.1 + (θ.1 : ℝ) / (K n : ℝ)⌋₊
      have hp0 : 0 ≤ pTrueAt V d N x i.1 := by rw [hp_eq]; exact V.acceptProb_nonneg ∅ _ x
      have hp1 : pTrueAt V d N x i.1 ≤ 1 := by rw [hp_eq]; exact V.acceptProb_le_one ∅ _ x
      have hθ1 : (θ.1 : ℝ) / (K n : ℝ) < 1 := by
        rw [div_lt_one (Nat.cast_pos.mpr (hK_pos n))]; exact_mod_cast θ.2
      have hr_le : r ≤ B n := by
        have h1 : (r : ℝ) ≤ (B n : ℝ) * pTrueAt V d N x i.1 + (θ.1 : ℝ) / (K n : ℝ) :=
          Nat.floor_le (by positivity)
        have h2 : (r : ℝ) < (B n : ℝ) + 1 := by nlinarith
        have h3 : r < B n + 1 := by exact_mod_cast h2
        omega
      have hsum : (∑ t0 : Fin (B n), if detBits x θ (i, t0) then (1 : ℝ) else 0) = (r : ℝ) := by
        have hflt :
            (Finset.univ.filter fun t0 : Fin (B n) => detBits x θ (i, t0) = true).card = r := by
          have hbij : (Finset.univ.filter fun t0 : Fin (B n) => t0.1 < r).card = r :=
            (Finset.card_bij (fun t0 _ => t0.1)
              (fun t0 ht0 => Finset.mem_range.mpr (Finset.mem_filter.mp ht0).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun a ha => ⟨⟨a, (Finset.mem_range.mp ha).trans_le hr_le⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans
              (Finset.card_range r)
          convert hbij using 2
          ext t0; simp [detBits, r, n]
        rw [← hflt, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun t0 _ => by split_ifs <;> simp
      rw [hsum]
      exact abs_floor_div_sub_le (hK_pos n) (hB_pos n) hp0 θ
    have hbd := abs_evalReal_buildMLPTP_sub_le hVpq ∅ (N n) (B n) 1 2 (hB_pos n) (by omega) x
      (detBits x θ) (by positivity : (0 : ℝ) ≤ 1 / (B n : ℝ)) hgood yFn
    simpa [trueInstOf, M, d, n, mul_one_div, ← div_eq_mul_inv] using hbd
  -- Recovery lemma: for every good shift `θ` and admissible oracle `O`, `instOfNRep` recovers
  -- `trueInstOf x θ`.
  have hrecover (x : List Bool) (O : Set (List Bool))
      (hO : P_thresh.yes ⊆ O ∧ Disjoint O P_thresh.no)
      (θ : Fin (K x.length))
      (hθ_good : ∀ i : Fin (M x.length), ∀ z : ℤ,
        1 / (4 * (K x.length : ℝ)) <
          |(B x.length : ℝ) * pTrueAt V d N x i.1 + (θ.1 : ℝ) / (K x.length : ℝ) - (z : ℝ)|)
      (ρ_rest : List Bool) :
      instOfNRep (x.length, OracleComp.interpret (m := Id) (languageOracle O)
        (queryWordsTake1 (qList (x, binaryWord (k x.length) θ.1 ++ ρ_rest)))) =
        trueInstOf x θ := by
    let n := x.length
    let ρ := binaryWord (k n) θ.1 ++ ρ_rest
    rw [interpret_id_queryWordsTake1]
    have hθ_val : binaryValue (ρ.take (k n)) = θ.1 := by
      have hbw : (binaryWord (k n) θ.1).length = k n := length_binaryWord θ.2
      rw [List.take_append_of_le_length hbw.symm.le, List.take_of_length_le hbw.le,
        binaryValue_binaryWord (k n) θ.1]
    have hpred (i : Fin (M n)) (t0 : Fin (B n)) :
        decide (padThreshQuery (L_q n) x i.1 θ.1 (t0.1 + 1) ∈ O) = detBits x θ (i, t0) := by
      let val : ℝ := (B n : ℝ) * pTrueAt V d N x i.1 + (θ.1 : ℝ) / (K n : ℝ)
      let r : ℕ := ⌊val⌋₊
      have hp0 : 0 ≤ pTrueAt V d N x i.1 := by
        dsimp only [pTrueAt, n]; rw [dite_eq_left i.2]; exact V.acceptProb_nonneg ∅ _ x
      have hval_nn : 0 ≤ val := by positivity
      have hfloor_lo : (r : ℝ) + 1 / (4 * (K n : ℝ)) ≤ val := by
        have h1 := Nat.floor_le hval_nn
        have h2 := hθ_good i (r : ℤ)
        change 1 / (4 * (K n : ℝ)) < |val - (r : ℝ)| at h2
        rw [abs_of_nonneg (sub_nonneg.mpr h1)] at h2
        linarith
      have hfloor_hi : val ≤ (r : ℝ) + 1 - 1 / (4 * (K n : ℝ)) := by
        have h1 := Nat.lt_floor_add_one val
        have h2 := hθ_good i ((r + 1 : ℕ) : ℤ)
        change 1 / (4 * (K n : ℝ)) < |val - (((r + 1 : ℕ) : ℤ) : ℝ)| at h2
        have hsub : val - (((r + 1 : ℕ) : ℤ) : ℝ) < 0 := by push_cast; linarith
        rw [abs_of_neg hsub] at h2
        push_cast at h2
        linarith
      dsimp only [detBits]
      by_cases htr : t0.1 < r
      · have hy : padThreshQuery (L_q n) x i.1 θ.1 (t0.1 + 1) ∈ P_thresh.yes := by
          refine ⟨x, i.1, θ.1, t0.1 + 1, rfl, i.2, θ.2, by omega,
            by have := t0.2; dsimp only [n] at this; omega, ?_⟩
          have hle : ((t0.1 + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast htr
          linarith [hfloor_lo]
        simp [htr, hO.1 hy, r, val, n]
      · have hn_mem : padThreshQuery (L_q n) x i.1 θ.1 (t0.1 + 1) ∈ P_thresh.no := by
          refine ⟨x, i.1, θ.1, t0.1 + 1, rfl, i.2, θ.2, by omega,
            by have := t0.2; dsimp only [n] at this; omega, ?_⟩
          have hge : (r : ℝ) + 1 ≤ ((t0.1 + 1 : ℕ) : ℝ) := by
            have : r + 1 ≤ t0.1 + 1 := by omega
            exact_mod_cast this
          linarith [hfloor_hi]
        have hnotO : padThreshQuery (L_q n) x i.1 θ.1 (t0.1 + 1) ∉ O :=
          fun hmem => Set.disjoint_left.mp hO.2 hmem hn_mem
        simp [htr, hnotO, r, val, n]
    have hrange_fin (m : ℕ) : List.range m = (List.finRange m).map Fin.val :=
      List.ext_getElem (by simp) fun j _ _ => by simp
    have hbits_eq :
        (((qList (x, ρ)).map fun w => [decide (w ∈ O)]).map fun b => b.headD false) =
          packSampleBits (detBits x θ) := by
      dsimp only [qList]; rw [packSampleBits_eq_flatMap]
      rw [hθ_val, List.map_map, List.map_flatMap, hrange_fin (M n), List.flatMap_map]
      refine List.flatMap_congr fun i _ => ?_
      rw [hrange_fin (B n), List.map_map, List.map_map]
      exact List.map_congr_left fun t0 _ => hpred i t0
    exact congrArg (buildMLPTP d (N n) (B n) 1 2) hbits_eq
  -- Shared bad-shift bound and good-shift inner average equality.
  let BadShiftOf (x : List Bool) : Finset (Fin (K x.length)) :=
    Finset.univ.filter fun θ : Fin (K x.length) =>
      ∃ i : Fin (M x.length), ∃ z : ℤ,
        |(B x.length : ℝ) * pTrueAt V d N x i.1 + (θ.1 : ℝ) / (K x.length : ℝ) - (z : ℝ)| ≤
          1 / (4 * (K x.length : ℝ))
  have hBadShift_bd (x : List Bool) : ((BadShiftOf x).card : ℝ) / (K x.length : ℝ) ≤ δ' / 8 := by
    let n := x.length
    have hcov : BadShiftOf x ⊆ Finset.univ.biUnion fun i : Fin (M n) =>
        Finset.univ.filter fun θ : Fin (K n) =>
          ∃ z : ℤ, |(B n : ℝ) * pTrueAt V d N x i.1 + (θ.1 : ℝ) / (K n : ℝ) - (z : ℝ)| ≤
            1 / (4 * (K n : ℝ)) := by
      intro θ hθ
      obtain ⟨i, z, hz⟩ := (Finset.mem_filter.mp hθ).2
      exact Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz⟩⟩
    have hcard : (BadShiftOf x).card ≤ M n := calc
      (BadShiftOf x).card ≤ ∑ i : Fin (M n),
          (Finset.univ.filter fun θ : Fin (K n) =>
            ∃ z : ℤ, |(B n : ℝ) * pTrueAt V d N x i.1 + (θ.1 : ℝ) / (K n : ℝ) - (z : ℝ)| ≤
              1 / (4 * (K n : ℝ))).card :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin (M n), 1 := Finset.sum_le_sum fun i _ =>
          card_badShift_le_one (hK_pos n) ((B n : ℝ) * pTrueAt V d N x i.1)
      _ = M n := by simp
    calc ((BadShiftOf x).card : ℝ) / (K n : ℝ) ≤ (M n : ℝ) / (K n : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
      _ ≤ δ' / 8 := hM_div_K n
  have hgood_inner (x y : List Bool) (O : Set (List Bool))
      (hO : P_thresh.yes ⊆ O ∧ Disjoint O P_thresh.no)
      (θ : Fin (K x.length)) (hθ : θ ∉ BadShiftOf x) (π_θ : List Bool)
      (hslice_y : ∀ idx < P_block.eval x.length,
        y.getD (idx + θ.1 * P_block.eval x.length) false = π_θ.getD idx false) :
      let n := x.length
      ((2 : ℝ) ^ r_H n)⁻¹ * ((enumList (r_H n)).map fun ρ₁ =>
        ((2 : ℝ) ^ r_H n)⁻¹ * ((enumList (r_H n)).map fun ρ₂ =>
          if V_pcp.accepts O x y (binaryWord (k n) θ.1 ++ (ρ₁ ++ ρ₂))
          then (1 : ℝ) else 0).sum).sum =
        (V_H.acceptProb (trueInstOf x θ) π_θ) ^ 2 := by
    let n := x.length
    let trueInst := trueInstOf x θ
    have hθg : ∀ i : Fin (M n), ∀ z : ℤ,
        1 / (4 * (K n : ℝ)) <
          |(B n : ℝ) * pTrueAt V d N x i.1 + (θ.1 : ℝ) / (K n : ℝ) - (z : ℝ)| := by
      intro i z; by_contra hle
      exact hθ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, z, not_lt.mp hle⟩)
    have hreps_len (ρ_r : List Bool) :
        (Id.run (OracleComp.interpret (m := Id) (languageOracle O)
          (queryWordsTake1 (qList (x, binaryWord (k n) θ.1 ++ ρ_r))))).length = M n * B n := by
      change (OracleComp.interpret (m := Id) (languageOracle O)
        (queryWordsTake1 (qList (x, binaryWord (k n) θ.1 ++ ρ_r)))).length = M n * B n
      rw [interpret_id_queryWordsTake1, List.length_map]
      simp [qList, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, n]
    have hreps_bit (ρ_r : List Bool) :
        ∀ r ∈ Id.run (OracleComp.interpret (m := Id) (languageOracle O)
          (queryWordsTake1 (qList (x, binaryWord (k n) θ.1 ++ ρ_r)))),
          r.length ≤ 1 := by
      intro r hr
      have hrew : Id.run (OracleComp.interpret (m := Id) (languageOracle O)
          (queryWordsTake1 (qList (x, binaryWord (k n) θ.1 ++ ρ_r)))) =
          (qList (x, binaryWord (k n) θ.1 ++ ρ_r)).map fun w => [decide (w ∈ O)] :=
        interpret_id_queryWordsTake1 O _
      rw [hrew] at hr
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; simp
    have hinst_eq (ρ_r : List Bool) := hrecover x O hO θ hθg ρ_r
    have hPenc : (encMLPTP trueInst).length ≤ P_enc.eval n := by
      have h := hPenc_ge n _ (hreps_len []) (hreps_bit [])
      change (encMLPTP (instOfNRep (x.length, OracleComp.interpret (m := Id) (languageOracle O)
        (queryWordsTake1 (qList (x, binaryWord (k x.length) θ.1 ++ [])))))).length ≤
        P_enc.eval n at h
      rwa [hinst_eq []] at h
    have hc_le : V_H.coins trueInst ≤ r_H n := by
      rw [hVH_coins]
      exact Nat.mul_le_mul_left c_r (Nat.add_le_add_right
        (Nat.log_mono_right (Nat.add_le_add_right hPenc 1)) 1)
    have hpH_le : p_H.eval (encMLPTP trueInst).length ≤ P_block.eval n := by
      dsimp only [P_block]; rw [Polynomial.eval_comp]; exact eval_poly_mono p_H hPenc
    have hacc_split (ρ₁ : List Bool) (hρ₁ : ρ₁ ∈ enumList (r_H n)) (ρ₂ : List Bool) :
        V_pcp.accepts O x y (binaryWord (k n) θ.1 ++ (ρ₁ ++ ρ₂)) =
          (V_H.accepts trueInst π_θ (ρ₁.take (V_H.coins trueInst)) &&
           V_H.accepts trueInst π_θ (ρ₂.take (V_H.coins trueInst))) := by
      unfold OraclePCPVerifier.accepts
      dsimp only [V_pcp]
      rw [OracleComp.interpret_map, OracleComp.interpret_map]
      change verdictPost ((x, binaryWord (k n) θ.1 ++ (ρ₁ ++ ρ₂)),
          PCPVerifier.answers y (queriesPost (x, binaryWord (k n) θ.1 ++ (ρ₁ ++ ρ₂))
            (OracleComp.interpret (m := Id) (languageOracle O)
              (queryWordsTake1 (qList (x, binaryWord (k n) θ.1 ++ (ρ₁ ++ ρ₂)))))))
        (OracleComp.interpret (m := Id) (languageOracle O)
          (queryWordsTake1 (qList (x, binaryWord (k n) θ.1 ++ (ρ₁ ++ ρ₂))))) = _
      dsimp only [queriesPost, verdictPost]
      rw [hinst_eq (ρ₁ ++ ρ₂)]
      have hidx_eq : (List.range (r_H n + 1)).idxOf (V_H.coins trueInst) = V_H.coins trueInst := by
        have hmem : V_H.coins trueInst ∈ List.range (r_H n + 1) :=
          List.mem_range.mpr (Nat.lt_succ_of_le hc_le)
        have hget := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
        rwa [List.getElem_range] at hget
      have hbw : (binaryWord (k n) θ.1).length = k n := length_binaryWord θ.2
      have hρ₁_len : ρ₁.length = r_H n := mem_enumList.mp hρ₁
      have hdrop1 : ((binaryWord (k n) θ.1 ++ (ρ₁ ++ ρ₂)).drop (k n)).take (r_H n) = ρ₁ := by
        rw [List.drop_append, hbw, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le hbw.le,
          List.nil_append, List.take_append_of_le_length hρ₁_len.symm.le,
          List.take_of_length_le hρ₁_len.le]
      have hdrop2 : (binaryWord (k n) θ.1 ++ (ρ₁ ++ ρ₂)).drop (k n + r_H n) = ρ₂ := by
        rw [← List.append_assoc, List.drop_append, List.length_append, hbw, hρ₁_len,
          Nat.sub_self, List.drop_zero,
          List.drop_eq_nil_of_le (by rw [List.length_append, hbw, hρ₁_len]), List.nil_append]
      have hθv : binaryValue ((binaryWord (k n) θ.1 ++ (ρ₁ ++ ρ₂)).take (k n)) = θ.1 := by
        rw [List.take_append_of_le_length hbw.symm.le, List.take_of_length_le hbw.le,
          binaryValue_binaryWord (k n) θ.1]
      rw [hidx_eq, hdrop1, hdrop2, hθv]
      set ρ₁' := ρ₁.take (V_H.coins trueInst)
      set ρ₂' := ρ₂.take (V_H.coins trueInst)
      have hans_eq : PCPVerifier.answers y
          ((V_H.queries (trueInst, ρ₁') ++ V_H.queries (trueInst, ρ₂')).map
            (· + θ.1 * P_block.eval n)) =
          PCPVerifier.answers π_θ (V_H.queries (trueInst, ρ₁')) ++
          PCPVerifier.answers π_θ (V_H.queries (trueInst, ρ₂')) := by
        unfold PCPVerifier.answers
        rw [List.map_append, List.map_append, List.map_map, List.map_map]
        congr 1
        · exact List.map_congr_left fun i hi => hslice_y i ((hVH_qlt _ _ i hi).trans_le hpH_le)
        · exact List.map_congr_left fun i hi => hslice_y i ((hVH_qlt _ _ i hi).trans_le hpH_le)
      rw [hans_eq]
      have hlen1 : (PCPVerifier.answers π_θ (V_H.queries (trueInst, ρ₁'))).length =
          (V_H.queries (trueInst, ρ₁')).length := by simp [PCPVerifier.answers]
      rw [List.take_append_of_le_length hlen1.symm.le, List.take_of_length_le hlen1.le,
        List.drop_append, hlen1, Nat.sub_self, List.drop_zero,
        List.drop_eq_nil_of_le hlen1.le, List.nil_append]
      rfl
    dsimp only
    rw [avg_enumList_and_sq (r_H n)
        (fun ρ₁ ρ₂ => V_pcp.accepts O x y (binaryWord (k n) θ.1 ++ (ρ₁ ++ ρ₂)))
        (fun ρ => V_H.accepts trueInst π_θ (ρ.take (V_H.coins trueInst))) hacc_split,
      avg_enumList_take hc_le (fun ρ => if V_H.accepts trueInst π_θ ρ then (1 : ℝ) else 0),
      avg_enumList_accepts]
  -- Assemble the `PCPWithBQPOracle` witness!
  refine ⟨P_thresh, hP_BQP, V_pcp, P_proof, c_coins, 6, hVpcp_pt, ?_⟩
  refine ⟨fun x => hcoins_le x.length, ?_, ?_, ?_⟩
  · intro O _ x ρ _
    dsimp only [V_pcp]
    rw [OracleComp.interpret_map]
    change (queriesPost (x, ρ) (OracleComp.interpret (m := Id) (languageOracle O)
      (queryWordsTake1 (qList (x, ρ))))).length ≤ 6 * 1
    dsimp only [queriesPost]
    rw [List.length_map, List.length_append]
    exact (Nat.add_le_add (hVH_q3 _ _) (hVH_q3 _ _)).trans (by norm_num)
  · -- Completeness: `x ∈ A.yes`.
    intro x hx
    let n := x.length
    let trueInst (θ : Fin (K n)) : MLPTPInstance := trueInstOf x θ
    have htrue_yes (θ : Fin (K n)) : trueInst θ ∈ MLPTP := by
      rw [mem_MLPTP_iff]
      obtain ⟨y₀, hy₀len, hy₀acc⟩ := hyes x hx
      let yFn : Fin (N n) → Bool := fun i => y₀[i.1]'(by rw [hy₀len]; exact i.2)
      have hy₀_eq : List.ofFn yFn = y₀ :=
        List.ext_getElem (by simp [hy₀len, N, n]) fun i _ _ => by simp [yFn]
      have herr := htrue_err x θ yFn
      rw [hy₀_eq] at herr
      have hlo := (abs_le.mp herr).1
      have herr_le : (M n : ℝ) * (2 : ℝ) ^ d / (B n : ℝ) ≤ 1 / 16 := by
        have hB_ge : 16 * (M n : ℝ) * (2 : ℝ) ^ d ≤ (B n : ℝ) := by
          have : 16 * M n * 2 ^ d ≤ B n := by dsimp only [B]; omega
          exact_mod_cast this
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hB_pos n)) (by norm_num : (0 : ℝ) < 16)]
        linarith
      have hthresh : ((trueInst θ).thresholdNum : ℝ) / ((trueInst θ).gridDenom : ℝ) = 1 / 2 := by
        dsimp only [trueInst, trueInstOf]
        rw [buildMLPTP_thresholdNum, buildMLPTP_gridDenom]
        push_cast; exact mul_div_mul_left _ _ (Nat.cast_pos.mpr (hB_pos n)).ne'
      have hgd : 0 < (trueInst θ).gridDenom := by
        dsimp only [trueInst, trueInstOf]; rw [buildMLPTP_gridDenom]
        exact Nat.mul_pos (hB_pos n) (by omega)
      have hnv : y₀.length = (trueInst θ).numVars := by
        dsimp only [trueInst, trueInstOf]; rw [buildMLPTP_numVars]; exact hy₀len
      refine ⟨hgd, y₀, hnv, ?_⟩
      rw [hthresh]; linarith
    choose π hπ_len hπ_acc using fun θ : Fin (K n) => hVH_comp (trueInst θ) (htrue_yes θ)
    let blk (θ : Fin (K n)) : List Bool :=
      (π θ ++ List.replicate (P_block.eval n) false).take (P_block.eval n)
    let yRaw : List Bool := (List.finRange (K n)).flatMap blk
    let y : List Bool := (yRaw ++ List.replicate (P_proof.eval n) false).take (P_proof.eval n)
    have hy_len : y.length = P_proof.eval n := by simp [y]
    refine ⟨y, hy_len, fun O hO => ?_⟩
    rw [acceptProb_split_three V_pcp O x y rfl]
    let dbl (θ : Fin (K n)) : ℝ :=
      ((2 : ℝ) ^ r_H n)⁻¹ * ((enumList (r_H n)).map fun ρ₁ =>
        ((2 : ℝ) ^ r_H n)⁻¹ * ((enumList (r_H n)).map fun ρ₂ =>
          if V_pcp.accepts O x y (binaryWord (k n) θ.1 ++ (ρ₁ ++ ρ₂))
          then (1 : ℝ) else 0).sum).sum
    change (2 / 3 : ℝ) ≤ ((K n : ℝ))⁻¹ * ∑ θ : Fin (K n), dbl θ
    have hgood_θ (θ : Fin (K n)) (hθ : θ ∉ BadShiftOf x) : (1 - δ' / 4) ^ 2 ≤ dbl θ := by
      have hblk_len (θ' : Fin (K n)) : (blk θ').length = P_block.eval n := by simp [blk]
      have hyRaw_len : yRaw.length = K n * P_block.eval n := by
        simp [yRaw, List.length_flatMap, hblk_len, List.map_const', List.sum_replicate, smul_eq_mul]
      have heq := hgood_inner x y O hO θ hθ (blk θ) fun idx hidx => by
        have hlt_raw : idx + θ.1 * P_block.eval n < yRaw.length := by
          rw [hyRaw_len]
          have h1 : (θ.1 + 1) * P_block.eval n ≤ K n * P_block.eval n :=
            Nat.mul_le_mul_right _ θ.2
          have h2 : θ.1 * P_block.eval n + P_block.eval n = (θ.1 + 1) * P_block.eval n := by ring
          have hidx' : idx < P_block.eval n := hidx
          omega
        have hlt_y : idx + θ.1 * P_block.eval n < P_proof.eval n :=
          hlt_raw.trans_le (hyRaw_len ▸ hPproof_ge n)
        dsimp only [y, n] at hidx hlt_y ⊢
        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt_y,
          ← List.getD_eq_getElem?_getD]
        exact getD_concat_blocks blk hblk_len (List.replicate (P_proof.eval x.length) false) θ hidx
      change (1 - δ' / 4) ^ 2 ≤ _
      dsimp only [dbl]
      rw [heq]
      have hacc_blk : V_H.acceptProb (trueInst θ) (blk θ) = V_H.acceptProb (trueInst θ) (π θ) := by
        rw [← avg_enumList_accepts, ← avg_enumList_accepts]
        congr 2
        refine List.map_congr_left fun ρ _ => ?_
        congr 1
        unfold PCPVerifier.accepts PCPVerifier.answers
        refine congrArg (fun a => V_H.verdict ((trueInst θ, ρ), a) = true)
          (List.map_congr_left fun i hi => ?_)
        have hlt : i < p_H.eval (encMLPTP (trueInst θ)).length := hVH_qlt _ _ i hi
        have hPenc : (encMLPTP (trueInst θ)).length ≤ P_enc.eval n := by
          have hθg : ∀ j : Fin (M n), ∀ z : ℤ,
              1 / (4 * (K n : ℝ)) <
                |(B n : ℝ) * pTrueAt V d N x j.1 + (θ.1 : ℝ) / (K n : ℝ) - (z : ℝ)| := by
            intro j z; by_contra hle
            exact hθ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, z, not_lt.mp hle⟩)
          have h := hPenc_ge n
            (OracleComp.interpret (m := Id) (languageOracle O)
              (queryWordsTake1 (qList (x, binaryWord (k n) θ.1 ++ []))))
            (by
              rw [interpret_id_queryWordsTake1, List.length_map]
              simp [qList, List.length_flatMap, List.map_const', List.sum_replicate,
                smul_eq_mul, n])
            (fun r hr => by
              rw [interpret_id_queryWordsTake1] at hr
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; simp)
          rwa [hrecover x O hO θ hθg []] at h
        have hidx_pb : i < P_block.eval n := hlt.trans_le (by
          dsimp only [P_block]; rw [Polynomial.eval_comp]; exact eval_poly_mono p_H hPenc)
        dsimp only [blk]
        rw [List.getD_eq_getElem _ _ (by simp [hidx_pb]), List.getElem_take,
          List.getElem_append_left (by rw [hπ_len θ]; exact hlt),
          List.getD_eq_getElem _ _ (by rw [hπ_len θ]; exact hlt)]
      rw [hacc_blk]
      have hge := hπ_acc θ
      nlinarith
    have hbadS := hBadShift_bd x
    have hcard_good : 1 - δ' / 8 ≤ ((Finset.univ \ BadShiftOf x).card : ℝ) / (K n : ℝ) := by
      have hdiff : (Finset.univ \ BadShiftOf x).card = K n - (BadShiftOf x).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hleK : (BadShiftOf x).card ≤ K n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      have hcast :
          ((Finset.univ \ BadShiftOf x).card : ℝ) = (K n : ℝ) - ((BadShiftOf x).card : ℝ) := by
        rw [hdiff, Nat.cast_sub hleK]
      rw [hcast, sub_div, div_self (Nat.cast_pos.mpr (hK_pos n)).ne']
      linarith
    have hlow : (1 - δ' / 8) * (1 - δ' / 4) ^ 2 ≤ ((K n : ℝ))⁻¹ * ∑ θ : Fin (K n), dbl θ := calc
      (1 - δ' / 8) * (1 - δ' / 4) ^ 2
          ≤ (((Finset.univ \ BadShiftOf x).card : ℝ) / (K n : ℝ)) * (1 - δ' / 4) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_good (by positivity)
      _ = ((K n : ℝ))⁻¹ * ∑ _θ ∈ Finset.univ \ BadShiftOf x, (1 - δ' / 4) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul]; ring
      _ ≤ ((K n : ℝ))⁻¹ * ∑ θ ∈ Finset.univ \ BadShiftOf x, dbl θ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun θ hθ => hgood_θ θ (Finset.mem_sdiff.mp hθ).2) (by positivity)
      _ ≤ ((K n : ℝ))⁻¹ * ∑ θ : Fin (K n), dbl θ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
                mul_nonneg (by positivity) (List.sum_nonneg fun _ hv => by
                  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
                  exact mul_nonneg (by positivity) (List.sum_nonneg fun _ hv2 => by
                    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv2; split_ifs <;> norm_num)))
              (by positivity)
    have hnum : (2 / 3 : ℝ) ≤ (1 - δ' / 8) * (1 - δ' / 4) ^ 2 := by dsimp only [δ']; norm_num
    linarith
  · -- Soundness: `x ∈ A.no`.
    intro x hx y _ O hO
    let n := x.length
    let trueInst (θ : Fin (K n)) : MLPTPInstance := trueInstOf x θ
    have htrue_no (θ : Fin (K n)) : trueInst θ ∉ MLPTP := by
      intro hmem
      rw [mem_MLPTP_iff] at hmem
      obtain ⟨_, y₀, hy₀len, hy₀ge⟩ := hmem
      dsimp only [trueInst, trueInstOf] at hy₀len
      rw [buildMLPTP_numVars] at hy₀len
      let yFn : Fin (N n) → Bool := fun i => y₀[i.1]'(by rw [hy₀len]; exact i.2)
      have hy₀_eq : List.ofFn yFn = y₀ :=
        List.ext_getElem (by simp [hy₀len, N, n]) fun i _ _ => by simp [yFn]
      have herr := htrue_err x θ yFn
      rw [hy₀_eq] at herr
      have hhi := (abs_le.mp herr).2
      have herr_le : (M n : ℝ) * (2 : ℝ) ^ d / (B n : ℝ) ≤ 1 / 16 := by
        have hB_ge : 16 * (M n : ℝ) * (2 : ℝ) ^ d ≤ (B n : ℝ) := by
          have : 16 * M n * 2 ^ d ≤ B n := by dsimp only [B]; omega
          exact_mod_cast this
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hB_pos n)) (by norm_num : (0 : ℝ) < 16)]
        linarith
      have hthresh : ((trueInst θ).thresholdNum : ℝ) / ((trueInst θ).gridDenom : ℝ) = 1 / 2 := by
        dsimp only [trueInst, trueInstOf]
        rw [buildMLPTP_thresholdNum, buildMLPTP_gridDenom]
        push_cast; exact mul_div_mul_left _ _ (Nat.cast_pos.mpr (hB_pos n)).ne'
      have hno_y := hno x hx y₀ hy₀len
      rw [hthresh] at hy₀ge
      linarith
    rw [acceptProb_split_three V_pcp O x y rfl]
    let dbl (θ : Fin (K n)) : ℝ :=
      ((2 : ℝ) ^ r_H n)⁻¹ * ((enumList (r_H n)).map fun ρ₁ =>
        ((2 : ℝ) ^ r_H n)⁻¹ * ((enumList (r_H n)).map fun ρ₂ =>
          if V_pcp.accepts O x y (binaryWord (k n) θ.1 ++ (ρ₁ ++ ρ₂))
          then (1 : ℝ) else 0).sum).sum
    change ((K n : ℝ))⁻¹ * ∑ θ : Fin (K n), dbl θ ≤ 1 / 3
    have hinner_le1 (θ : Fin (K n)) : dbl θ ≤ 1 := by
      have h1 (ρ₁ : List Bool) :
          ((2 : ℝ) ^ r_H n)⁻¹ * ((enumList (r_H n)).map fun ρ₂ =>
            if V_pcp.accepts O x y (binaryWord (k n) θ.1 ++ (ρ₁ ++ ρ₂))
            then (1 : ℝ) else 0).sum ≤ 1 := by
        have hs := List.sum_le_length_nsmul
          ((enumList (r_H n)).map fun ρ₂ =>
            if V_pcp.accepts O x y (binaryWord (k n) θ.1 ++ (ρ₁ ++ ρ₂))
            then (1 : ℝ) else 0) (1 : ℝ)
          fun v hv => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; split_ifs <;> norm_num
        simp only [List.length_map, length_enumList, nsmul_eq_mul, mul_one, Nat.cast_pow,
          Nat.cast_ofNat] at hs
        rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hs
      have hs2 := List.sum_le_length_nsmul
        ((enumList (r_H n)).map fun ρ₁ =>
          ((2 : ℝ) ^ r_H n)⁻¹ * ((enumList (r_H n)).map fun ρ₂ =>
            if V_pcp.accepts O x y (binaryWord (k n) θ.1 ++ (ρ₁ ++ ρ₂))
            then (1 : ℝ) else 0).sum)
        (1 : ℝ) fun v hv => by obtain ⟨ρ₁, _, rfl⟩ := List.mem_map.mp hv; exact h1 ρ₁
      simp only [List.length_map, length_enumList, nsmul_eq_mul, mul_one, Nat.cast_pow,
        Nat.cast_ofNat] at hs2
      rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hs2
    have hgood_θ (θ : Fin (K n)) (hθ : θ ∉ BadShiftOf x) : dbl θ ≤ (1 / 2 + δ' / 4) ^ 2 := by
      let y_θ : List Bool := (y.drop (θ.1 * P_block.eval n)).take (P_block.eval n)
      have heq := hgood_inner x y O hO θ hθ y_θ fun idx hidx => by
        dsimp only [y_θ]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt hidx, List.getElem?_drop, add_comm]
      dsimp only [dbl]
      rw [heq]
      have hsnd := hVH_sound (trueInst θ) (htrue_no θ) y_θ
      have hnn := V_H.acceptProb_nonneg (trueInst θ) y_θ
      nlinarith
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ BadShiftOf x), mul_add]
    have h1 : ((K n : ℝ))⁻¹ * ∑ θ ∈ Finset.univ.filter (· ∈ BadShiftOf x), dbl θ ≤ δ' / 8 := calc
      _ ≤ ((K n : ℝ))⁻¹ * ∑ _θ ∈ Finset.univ.filter (· ∈ BadShiftOf x), (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ => hinner_le1 θ) (by positivity)
      _ = ((BadShiftOf x).card : ℝ) / (K n : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_inv_mul,
              show Finset.univ.filter (· ∈ BadShiftOf x) = BadShiftOf x by ext θ; simp, mul_comm]
      _ ≤ δ' / 8 := hBadShift_bd x
    have h2 : ((K n : ℝ))⁻¹ * ∑ θ ∈ Finset.univ.filter (· ∉ BadShiftOf x), dbl θ ≤
        (1 / 2 + δ' / 4) ^ 2 := calc
      _ ≤ ((K n : ℝ))⁻¹ * ∑ _θ ∈ Finset.univ.filter (· ∉ BadShiftOf x), (1 / 2 + δ' / 4) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun θ hθ => hgood_θ θ (Finset.mem_filter.mp hθ).2) (by positivity)
      _ ≤ ((K n : ℝ))⁻¹ * ∑ _θ : Fin (K n), (1 / 2 + δ' / 4) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => by positivity)
              (by positivity)
      _ = (1 / 2 + δ' / 4) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr (hK_pos n)).ne', one_mul]
    have hnum : δ' / 8 + (1 / 2 + δ' / 4) ^ 2 ≤ 1 / 3 := by dsimp only [δ']; norm_num
    linarith

end Papers.arxiv_2411_00946
