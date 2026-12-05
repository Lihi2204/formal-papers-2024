module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
public import CslibFrontier.Logics.Propositional.CNF.Compact
public import Papers.arxiv_2402_02403.HardnessRoutingNP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Compact.Relabel
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 3SAT-3 to Fixed-Round Routing Gadget Construction

This module constructs the polynomial-time reduction `threeSATThreeToRouting k` from
`Cslib.Complexity.ThreeSATThree` to `RoutingDecisionFixed k` for every fixed `k ≥ 3`,
together with its polynomial-time computability certificate and structural invariants
(connectivity, vertex uniqueness, permutation validity, anchor-distance bound, and
layer-height invariant). Used by `HardnessRouting.lean` to prove Lemma 10 (`lem:routing_npc`).
-/

public section

namespace Papers.arxiv_2402_02403

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime SimpleGraph

/-! ### Syntax Guard and Fixed NO-Instance -/

/-- A fixed NO-instance of `RoutingDecisionFixed k`: path `P_{k+2}` swapping endpoints `0 ↔ k+1`. -/
def noRoutingInstance (k : ℕ) : RoutingFixedInstance where
  graph :=
    { vertices := List.range (k + 2)
      edges := (List.range (k + 1)).map fun i ↦ (i, i + 1) }
  perm := (k + 1) :: ((List.range k).map (· + 1)) ++ [0]

/-- Syntax check for `ThreeSATThree` with non-empty clauses. -/
@[expose] def threeSATThreeSyntaxCheck (φ : CNF ℕ) : Bool :=
  φ.all (fun c ↦ decide (1 ≤ c.length) && decide (c.length ≤ 3)) &&
    φ.vars.all (fun v ↦ decide (φ.vars.count v ≤ 3))

/-- Semantic characterization of `threeSATThreeSyntaxCheck`. -/
theorem threeSATThreeSyntaxCheck_eq_true_iff {φ : CNF ℕ} :
    threeSATThreeSyntaxCheck φ = true ↔
      (∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 3) ∧ ∀ v ∈ φ.vars, φ.vars.count v ≤ 3 := by
  simp [threeSATThreeSyntaxCheck]

/-- Every member of `ThreeSATThree` passes `threeSATThreeSyntaxCheck`. -/
theorem threeSATThreeSyntaxCheck_of_mem {φ : CNF ℕ} (hφ : φ ∈ ThreeSATThree) :
    threeSATThreeSyntaxCheck φ = true := by
  rcases hφ with ⟨hw, ho, ⟨σ, hσ⟩⟩
  rw [CNF.eval_eq_true_iff] at hσ
  simp only [threeSATThreeSyntaxCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun c hc ↦ ⟨?_, hw c hc⟩, fun v _ ↦ ho v⟩
  by_contra h0
  have hnil : c = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hev := hσ c hc
  rw [hnil, Clause.eval_nil] at hev
  cases hev

/-- If a list `l` is `Nodup`, then `selectDistinct l (replicate l.length true) = l`. -/
theorem selectDistinct_replicate_of_nodup {l : List ℕ} (hnd : l.Nodup) :
    Cslib.Complexity.selectDistinct l (List.replicate l.length true) = l := by
  simp only [Cslib.Complexity.selectDistinct]
  have hflt : (l.zipIdx.filter fun e ↦
      (List.replicate l.length true).getD e.2 false && decide (l.idxOf e.1 = e.2)) = l.zipIdx := by
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 he)
    have hget : (List.replicate l.length true).getD e.2 false = true := by
      rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_replicate]
    simp only [← heq, hnd.idxOf_getElem, decide_true, Bool.and_true, hget]
  rw [hflt]
  simp

/-- `noRoutingInstance k` is not in `RoutingDecisionFixed k`. -/
theorem noRoutingInstance_not_mem (k : ℕ) : noRoutingInstance k ∉ RoutingDecisionFixed k := by
  intro hmem
  rcases mem_routingDecisionFixed_iff.mp hmem with ⟨hconn, hperm, hdist⟩
  obtain ⟨p, hp_len, hp_perm⟩ :=
    exists_protocol_eq_routingDist_of_connected hconn
      (permToEquiv (noRoutingInstance k).graph (noRoutingInstance k).perm hperm)
  have hadj_diff : ∀ {u v : {v // v ∈ (noRoutingInstance k).graph.vertices}},
      (noRoutingInstance k).graph.induced.Adj u v →
        (v : ℕ) ≤ (u : ℕ) + 1 ∧ (u : ℕ) ≤ (v : ℕ) + 1 := by
    intro u v hadj
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj
    rcases hadj.2 with h | h <;>
    · simp only [noRoutingInstance, List.mem_map, List.mem_range] at h
      rcases h with ⟨i, _, heq⟩
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      omega
  have hstep_diff : ∀ (q : RoutingProtocol (noRoutingInstance k).graph.induced)
      (u : {v // v ∈ (noRoutingInstance k).graph.vertices}),
      ((RoutingProtocol.perm q u : ℕ)) ≤ (u : ℕ) + q.length := by
    intro q
    induction q with
    | nil => intro u; simp
    | cons m rest ih =>
      intro u
      simp only [RoutingProtocol.perm_cons, Equiv.Perm.mul_apply, List.length_cons]
      have h1 := ih (m.perm u)
      by_cases hfix : m.perm u = u
      · rw [hfix] at h1 ⊢; omega
      · have h2 := (hadj_diff (m.adj_of_ne u hfix)).1
        omega
  have hdv : (noRoutingInstance k).graph.distinctVertices = List.range (k + 2) := by
    simpa [Cslib.Complexity.Graph.distinctVertices, noRoutingInstance] using
      selectDistinct_replicate_of_nodup (List.nodup_range (n := k + 2))
  have hpos : 0 < (noRoutingInstance k).graph.distinctVertices.length := by rw [hdv]; simp
  let u0 := (noRoutingInstance k).graph.vertexEquiv ⟨0, hpos⟩
  have hu0_val : (u0 : ℕ) = 0 := by
    simp only [u0, Cslib.Complexity.Graph.vertexEquiv_apply]
    simp [hdv]
  have htarget : (RoutingProtocol.perm p u0 : ℕ) = k + 1 := by
    rw [hp_perm]
    simpa [u0, noRoutingInstance] using permToEquiv_vertexEquiv hperm ⟨0, hpos⟩
  have hbound := hstep_diff p u0
  rw [htarget, hu0_val] at hbound
  omega

/-! ### Occurrence Counting and Polarity Slots on Compact Formulas -/

/-- Whether literal `(x, b)` occurs in `ψ`. -/
@[expose] def hasLit (ψ : CNF ℕ) (x : ℕ) (b : Bool) : Bool :=
  ψ.any fun c ↦ c.any fun l ↦ decide (l = (x, b))

/-- Whether variable `x` occurs both positively and negatively in `ψ`. -/
@[expose] def isNonPure (ψ : CNF ℕ) (x : ℕ) : Bool :=
  hasLit ψ x true && hasLit ψ x false

/-- Non-pure compact variable indices of `ψ`. -/
@[expose] def activeVars (ψ : CNF ℕ) : List ℕ :=
  (List.range ψ.vars.length).filter (isNonPure ψ)

/-- Flattened list of all literal occurrences `((clauseIdx, litIdx), (var, sign))` in `ψ`. -/
@[expose] def allOccs (ψ : CNF ℕ) : List ((ℕ × ℕ) × (ℕ × Bool)) :=
  ψ.zipIdx.flatMap fun p ↦ p.1.zipIdx.map fun q ↦ ((p.2, q.2), q.1)

/-- Slot number (`0` or `1` for non-pure variables in a 3-occurrence formula) of occurrence
`(j, idx)` of literal `(x, b)` in `ψ`. -/
@[expose] def occSlot (ψ : CNF ℕ) (j idx x : ℕ) (b : Bool) : ℕ :=
  (allOccs ψ).countP fun o ↦
    decide (o.2 = (x, b)) && (decide (o.1.1 < j) || (decide (o.1.1 = j) && decide (o.1.2 < idx)))

/-- `hasLit ψ x b = true` iff some clause in `ψ` contains `(x, b)`. -/
theorem hasLit_eq_true_iff {ψ : CNF ℕ} {x : ℕ} {b : Bool} :
    hasLit ψ x b = true ↔ ∃ c ∈ ψ, (x, b) ∈ c := by
  simp [hasLit]

/-- `isNonPure ψ x = true` iff `x` occurs both positively and negatively in `ψ`. -/
theorem isNonPure_eq_true_iff {ψ : CNF ℕ} {x : ℕ} :
    isNonPure ψ x = true ↔ hasLit ψ x true = true ∧ hasLit ψ x false = true := by
  simp [isNonPure]

/-- Membership in `allOccs ψ`. -/
theorem mem_allOccs_iff {ψ : CNF ℕ} {j idx x : ℕ} {b : Bool} :
    ((j, idx), (x, b)) ∈ allOccs ψ ↔
      ∃ (hj : j < ψ.length) (hidx : idx < ψ[j].length), ψ[j][idx] = (x, b) := by
  unfold allOccs
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨c, j'⟩, hcj, ⟨l, idx'⟩, hl, hEq⟩
    rcases Prod.mk.inj hEq with ⟨hpos, hlEq⟩
    rcases Prod.mk.inj hpos with ⟨rfl, rfl⟩
    subst hlEq
    obtain ⟨hj, hcjEq⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hcj)
    obtain ⟨hidx, hlEq'⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hl)
    dsimp only at hj hidx hlEq' hcjEq ⊢
    subst hcjEq
    exact ⟨hj, hidx, hlEq'⟩
  · rintro ⟨hj, hidx, heq⟩
    refine ⟨(ψ[j], j), List.mem_zipIdx_iff_getElem?.2 (by simp [hj]),
      ((x, b), idx), List.mem_zipIdx_iff_getElem?.2 (by simp [hidx, heq]), rfl⟩

/-- Mapping `allOccs ψ` to its variable component recovers `ψ.vars`. -/
theorem map_var_allOccs (ψ : CNF ℕ) :
    (allOccs ψ).map (fun o ↦ o.2.1) = ψ.vars := by
  unfold allOccs CNF.vars
  have hzip_fst : ∀ {α : Type} (l : List α), l.zipIdx.map Prod.fst = l := by
    intro α l
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  rw [List.map_flatMap, List.map_flatten]
  have h1 : ∀ p : Clause ℕ × ℕ,
      (p.1.zipIdx.map fun q ↦ ((p.2, q.2), q.1)).map (fun o ↦ o.2.1) = p.1.map Prod.fst := by
    intro p
    have h2 := congrArg (List.map Prod.fst) (hzip_fst p.1)
    simpa only [List.map_map, Function.comp_def] using h2
  simp only [h1]
  rw [← List.flatMap_map (f := Prod.fst) (g := List.map Prod.fst), hzip_fst]
  induction ψ with
  | nil => rfl
  | cons c cs ih => simp [ih]

private theorem countP_le_of_imp {α : Type*} {l : List α} {p q : α → Bool}
    (himp : ∀ a ∈ l, p a = true → q a = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.countP_cons]
    have hb := himp b List.mem_cons_self
    have hbs := ih fun x hx ↦ himp x (List.mem_cons_of_mem b hx)
    cases hp' : p b <;> cases hq' : q b <;> simp_all; omega

private theorem countP_lt_of_imp_of_mem {α : Type*} {l : List α} {p q : α → Bool}
    (himp : ∀ a ∈ l, p a = true → q a = true) {a₀ : α} (ha₀ : a₀ ∈ l)
    (hq : q a₀ = true) (hp : p a₀ = false) :
    l.countP p + 1 ≤ l.countP q := by
  induction l with
  | nil => cases ha₀
  | cons a rest ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.mp ha₀ with rfl | hmem
    · have hle : rest.countP p ≤ rest.countP q :=
        countP_le_of_imp fun x hx ↦ himp x (List.mem_cons_of_mem a₀ hx)
      simp [hp, hq, hle]
    · have h1 := ih (fun x hx ↦ himp x (List.mem_cons_of_mem a hx)) hmem
      have ha := himp a List.mem_cons_self
      cases hp' : p a <;> cases hq' : q a <;> simp_all; omega

/-- For any non-pure variable `x` in a 3-occurrence formula `ψ`, every occurrence of `(x, b)` has
`occSlot < 2`. -/
theorem occSlot_lt_two {ψ : CNF ℕ} (ho : ∀ v, ψ.vars.count v ≤ 3) {j idx x : ℕ} {b : Bool}
    (hnp : isNonPure ψ x = true) (hmem : ((j, idx), (x, b)) ∈ allOccs ψ) :
    occSlot ψ j idx x b < 2 := by
  have hsum :
      (allOccs ψ).countP (fun o ↦ decide (o.2 = (x, true))) +
      (allOccs ψ).countP (fun o ↦ decide (o.2 = (x, false))) = ψ.vars.count x := by
    rw [← map_var_allOccs ψ, List.count_eq_countP, List.countP_map]
    clear ho hnp hmem
    induction allOccs ψ with
    | nil => simp
    | cons o rest ih =>
      simp only [List.countP_cons, Function.comp_apply, beq_iff_eq]
      rcases o with ⟨pos, ⟨v, s⟩⟩
      cases s <;> by_cases hv : v = x <;> simp [hv] <;> omega
  have hpos_t : 0 < (allOccs ψ).countP (fun o ↦ decide (o.2 = (x, true))) := by
    have ht : hasLit ψ x true = true := (Bool.and_eq_true _ _).mp hnp |>.1
    rcases hasLit_eq_true_iff.mp ht with ⟨c, hc, hl⟩
    rcases List.getElem_of_mem hc with ⟨j', hj', rfl⟩
    rcases List.getElem_of_mem hl with ⟨i', hi', hl'⟩
    exact List.countP_pos_iff.mpr
      ⟨((j', i'), (x, true)), mem_allOccs_iff.mpr ⟨hj', hi', hl'⟩, by simp⟩
  have hpos_f : 0 < (allOccs ψ).countP (fun o ↦ decide (o.2 = (x, false))) := by
    have hf : hasLit ψ x false = true := (Bool.and_eq_true _ _).mp hnp |>.2
    rcases hasLit_eq_true_iff.mp hf with ⟨c, hc, hl⟩
    rcases List.getElem_of_mem hc with ⟨j', hj', rfl⟩
    rcases List.getElem_of_mem hl with ⟨i', hi', hl'⟩
    exact List.countP_pos_iff.mpr
      ⟨((j', i'), (x, false)), mem_allOccs_iff.mpr ⟨hj', hi', hl'⟩, by simp⟩
  have hle2 : (allOccs ψ).countP (fun o ↦ decide (o.2 = (x, b))) ≤ 2 := by
    have h3 := ho x
    cases b <;> omega
  have hstrict : occSlot ψ j idx x b + 1 ≤
      (allOccs ψ).countP (fun o ↦ decide (o.2 = (x, b))) :=
    countP_lt_of_imp_of_mem
      (fun o _ h ↦ ((Bool.and_eq_true _ _).mp h).1) hmem (by simp) (by simp)
  omega

/-- Distinct occurrences of the same literal `(x, b)` receive distinct slots. -/
theorem occSlot_inj {ψ : CNF ℕ} {j₁ idx₁ j₂ idx₂ x : ℕ} {b : Bool}
    (h1 : ((j₁, idx₁), (x, b)) ∈ allOccs ψ) (h2 : ((j₂, idx₂), (x, b)) ∈ allOccs ψ)
    (heq : occSlot ψ j₁ idx₁ x b = occSlot ψ j₂ idx₂ x b) :
    j₁ = j₂ ∧ idx₁ = idx₂ := by
  by_contra hne
  have hlt_or : (j₁ < j₂ ∨ (j₁ = j₂ ∧ idx₁ < idx₂)) ∨ (j₂ < j₁ ∨ (j₂ = j₁ ∧ idx₂ < idx₁)) := by
    omega
  have hstep : ∀ {a₁ b₁ a₂ b₂ : ℕ},
      ((a₁, b₁), (x, b)) ∈ allOccs ψ →
      (a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂)) →
      occSlot ψ a₁ b₁ x b + 1 ≤ occSlot ψ a₂ b₂ x b := by
    intro a₁ b₁ a₂ b₂ hm hlt
    refine countP_lt_of_imp_of_mem (fun o _ ho ↦ ?_) hm ?_ (by simp)
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ho ⊢
      exact ⟨ho.1, by omega⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      exact ⟨trivial, hlt⟩
  rcases hlt_or with hlt | hgt
  · have := hstep h1 hlt; omega
  · have := hstep h2 hgt; omega

/-! ### Mod-10 Vertex Encoding and Gadget Construction -/

/-- Global connectivity anchor vertex (`% 10 = 0`). -/
@[expose] def vAnchor : ℕ := 0

/-- Variable source vertex in `L₀` (`% 10 = 1`). -/
@[expose] def vVarSrc (x : ℕ) : ℕ := 1 + 10 * x

/-- Variable target vertex in `L₃` (`% 10 = 2`). -/
@[expose] def vVarTgt (x : ℕ) : ℕ := 2 + 10 * x

/-- Clause source vertex in `L₀` (`% 10 = 3`). -/
@[expose] def vClSrc (j : ℕ) : ℕ := 3 + 10 * j

/-- Clause target vertex in `L₃` (`% 10 = 4`). -/
@[expose] def vClTgt (j : ℕ) : ℕ := 4 + 10 * j

/-- Literal slot vertex in `L₁` (`slot = 0`) or `L₂` (`slot = 1`) (`% 10 = 5`). -/
@[expose] def vLit (x : ℕ) (b : Bool) (slot : ℕ) : ℕ :=
  5 + 10 * (4 * x + 2 * b.toNat + slot)

/-- Private clause midpoint vertex in `L₁` (`layer = 0`) or `L₂` (`layer = 1`) (`% 10 = 6`). -/
@[expose] def vClMid (layer j idx : ℕ) : ℕ :=
  6 + 10 * (6 * j + 2 * idx + layer)

/-- Variable tail vertex at step `1 ≤ step ≤ k - 3` (`% 10 = 7`). -/
@[expose] def vVarTail (k x step : ℕ) : ℕ :=
  7 + 10 * (k * x + step)

/-- Clause tail vertex at step `1 ≤ step ≤ k - 3` (`% 10 = 8`). -/
@[expose] def vClTail (k j step : ℕ) : ℕ :=
  8 + 10 * (k * j + step)

/-- Anchor-bridge vertex at step `1 ≤ step ≤ k` attached to core/tail vertex `u` (`% 10 = 9`). -/
@[expose] def vBridge (k u step : ℕ) : ℕ :=
  9 + 10 * ((k + 1) * u + step)

/-- Furthest tail endpoint for variable `x` (`d = k - 3`). -/
@[expose] def varTailHead (k x : ℕ) : ℕ :=
  if k ≤ 3 then vVarSrc x else vVarTail k x (k - 3)

/-- Second-from-end tail vertex for variable `x` (used for 3-cycles when `Even k`). -/
@[expose] def varTailSecond (k x : ℕ) : ℕ :=
  if k ≤ 4 then vVarSrc x else vVarTail k x (k - 4)

/-- Furthest tail endpoint for clause `j` (`d = k - 3`). -/
@[expose] def clTailHead (k j : ℕ) : ℕ :=
  if k ≤ 3 then vClSrc j else vClTail k j (k - 3)

/-- Second-from-end tail vertex for clause `j` (used for 3-cycles when `Even k`). -/
@[expose] def clTailSecond (k j : ℕ) : ℕ :=
  if k ≤ 4 then vClSrc j else vClTail k j (k - 4)

/-- Core vertices of the 4-layer graph `H`. -/
@[expose] def coreVerts (ψ : CNF ℕ) : List ℕ :=
  ((activeVars ψ).flatMap fun x ↦
    [vVarSrc x, vVarTgt x, vLit x false 0, vLit x false 1, vLit x true 0, vLit x true 1]) ++
  ((List.range ψ.length).flatMap fun j ↦
    [vClSrc j, vClTgt j,
      vClMid 0 j 0, vClMid 1 j 0, vClMid 0 j 1, vClMid 1 j 1, vClMid 0 j 2, vClMid 1 j 2])

/-- Tail vertices attached to all variable and clause sources (`k - 3` vertices per request). -/
@[expose] def tailVerts (k : ℕ) (ψ : CNF ℕ) : List ℕ :=
  ((activeVars ψ).flatMap fun x ↦ (List.range (k - 3)).map fun s ↦ vVarTail k x (s + 1)) ++
  ((List.range ψ.length).flatMap fun j ↦ (List.range (k - 3)).map fun s ↦ vClTail k j (s + 1))

/-- All core and tail vertices of the gadget. -/
@[expose] def coreTailVerts (k : ℕ) (ψ : CNF ℕ) : List ℕ :=
  coreVerts ψ ++ tailVerts k ψ

/-- All anchor-bridge vertices connecting every core/tail vertex to `vAnchor`. -/
@[expose] def bridgeVerts (k : ℕ) (ψ : CNF ℕ) : List ℕ :=
  (coreTailVerts k ψ).flatMap fun u ↦ (List.range k).map fun s ↦ vBridge k u (s + 1)

/-- Full vertex list of the routing gadget for `(k, ψ)`. -/
@[expose] def gadgetVerts (k : ℕ) (ψ : CNF ℕ) : List ℕ :=
  vAnchor :: (coreTailVerts k ψ ++ bridgeVerts k ψ)

/-- Core edges of the 4-layer graph `H`. -/
@[expose] def coreEdges (ψ : CNF ℕ) : List (ℕ × ℕ) :=
  ((activeVars ψ).flatMap fun x ↦
    [(vVarSrc x, vLit x false 0), (vLit x false 0, vLit x false 1), (vLit x false 1, vVarTgt x),
     (vVarSrc x, vLit x true 0), (vLit x true 0, vLit x true 1), (vLit x true 1, vVarTgt x)]) ++
  ((allOccs ψ).flatMap fun o ↦
    let j := o.1.1
    let idx := o.1.2
    let x := o.2.1
    let b := o.2.2
    if !isNonPure ψ x then
      [(vClSrc j, vClMid 0 j idx), (vClMid 0 j idx, vClMid 1 j idx), (vClMid 1 j idx, vClTgt j)]
    else if occSlot ψ j idx x b = 0 then
      [(vClSrc j, vLit x b 0), (vLit x b 0, vClMid 1 j idx), (vClMid 1 j idx, vClTgt j)]
    else
      [(vClSrc j, vClMid 0 j idx), (vClMid 0 j idx, vLit x b 1), (vLit x b 1, vClTgt j)])

/-- Tail edges for all variable and clause requests. -/
@[expose] def tailEdges (k : ℕ) (ψ : CNF ℕ) : List (ℕ × ℕ) :=
  if k ≤ 3 then []
  else
    ((activeVars ψ).flatMap fun x ↦
      (vVarSrc x, vVarTail k x 1) ::
        (List.range (k - 4)).map fun s ↦ (vVarTail k x (s + 1), vVarTail k x (s + 2))) ++
    ((List.range ψ.length).flatMap fun j ↦
      (vClSrc j, vClTail k j 1) ::
        (List.range (k - 4)).map fun s ↦ (vClTail k j (s + 1), vClTail k j (s + 2)))

/-- Bridge edges connecting every core/tail vertex to `vAnchor` by a path of length `k + 1`. -/
@[expose] def bridgeEdges (k : ℕ) (ψ : CNF ℕ) : List (ℕ × ℕ) :=
  (coreTailVerts k ψ).flatMap fun u ↦
    (u, vBridge k u 1) ::
      ((List.range (k - 1)).map fun s ↦ (vBridge k u (s + 1), vBridge k u (s + 2))) ++
      [(vBridge k u k, vAnchor)]

/-- Full edge list of the routing gadget for `(k, ψ)`. -/
@[expose] def gadgetEdges (k : ℕ) (ψ : CNF ℕ) : List (ℕ × ℕ) :=
  coreEdges ψ ++ tailEdges k ψ ++ bridgeEdges k ψ

/-- Request triples `(head, second, target)` for all variable and clause requests. -/
@[expose] def gadgetReqs (k : ℕ) (ψ : CNF ℕ) : List (ℕ × ℕ × ℕ) :=
  ((activeVars ψ).map fun x ↦ (varTailHead k x, varTailSecond k x, vVarTgt x)) ++
  ((List.range ψ.length).map fun j ↦ (clTailHead k j, clTailSecond k j, vClTgt j))

/-- Target permutation action on vertex ID `v`: swaps `(head, target)` when `Odd k`, and applies
the 3-cycle `head ↦ target ↦ second ↦ head` when `Even k`. -/
@[expose] def targetPermFun (k : ℕ) (ψ : CNF ℕ) (v : ℕ) : ℕ :=
  let reqs := gadgetReqs k ψ
  if k % 2 = 1 then
    (reqs.find? fun r ↦ decide (r.1 = v) || decide (r.2.2 = v)).elim v
      fun r ↦ if r.1 = v then r.2.2 else r.1
  else
    (reqs.find? fun r ↦ decide (r.1 = v) || decide (r.2.1 = v) || decide (r.2.2 = v)).elim v
      fun r ↦ if r.1 = v then r.2.2 else if r.2.2 = v then r.2.1 else r.1

/-- The routing gadget instance constructed from a compact 3SAT-3 formula `ψ`. -/
@[expose] def gadgetInstance (k : ℕ) (ψ : CNF ℕ) : RoutingFixedInstance where
  graph := { vertices := gadgetVerts k ψ, edges := gadgetEdges k ψ }
  perm := (gadgetVerts k ψ).map (targetPermFun k ψ)

/-- The total polynomial-time reduction from `ThreeSATThree` to `RoutingDecisionFixed k`. -/
@[expose] def threeSATThreeToRouting (k : ℕ) (φ : CNF ℕ) : RoutingFixedInstance :=
  if threeSATThreeSyntaxCheck φ then gadgetInstance k φ.compact else noRoutingInstance k

/-! ### Semantic API Lemmas for Vertex Encodings, Edges, and Reduction Components -/

private theorem div_mul_add_eq {m a b s₁ s₂ : ℕ} (hm : 0 < m) (hs₁ : s₁ < m) (hs₂ : s₂ < m)
    (heq : m * a + s₁ = m * b + s₂) : a = b ∧ s₁ = s₂ := by
  have hq₁ := Nat.mul_add_div hm a s₁
  have hq₂ := Nat.mul_add_div hm b s₂
  rw [Nat.div_eq_of_lt hs₁] at hq₁
  rw [Nat.div_eq_of_lt hs₂] at hq₂
  have hdiv := congrArg (· / m) heq
  have hab : a = b := by omega
  exact ⟨hab, by subst hab; omega⟩

/-- Mod-10 residue tag of `vAnchor`. -/
theorem vAnchor_mod10 : vAnchor % 10 = 0 := by unfold vAnchor; omega

/-- Mod-10 residue tag of `vVarSrc x`. -/
theorem vVarSrc_mod10 (x : ℕ) : vVarSrc x % 10 = 1 := by unfold vVarSrc; omega

/-- Mod-10 residue tag of `vVarTgt x`. -/
theorem vVarTgt_mod10 (x : ℕ) : vVarTgt x % 10 = 2 := by unfold vVarTgt; omega

/-- Mod-10 residue tag of `vClSrc j`. -/
theorem vClSrc_mod10 (j : ℕ) : vClSrc j % 10 = 3 := by unfold vClSrc; omega

/-- Mod-10 residue tag of `vClTgt j`. -/
theorem vClTgt_mod10 (j : ℕ) : vClTgt j % 10 = 4 := by unfold vClTgt; omega

/-- Mod-10 residue tag of `vLit x b slot`. -/
theorem vLit_mod10 (x : ℕ) (b : Bool) (slot : ℕ) : vLit x b slot % 10 = 5 := by unfold vLit; omega

/-- Mod-10 residue tag of `vClMid layer j idx`. -/
theorem vClMid_mod10 (layer j idx : ℕ) : vClMid layer j idx % 10 = 6 := by unfold vClMid; omega

/-- Mod-10 residue tag of `vVarTail k x step`. -/
theorem vVarTail_mod10 (k x step : ℕ) : vVarTail k x step % 10 = 7 := by unfold vVarTail; omega

/-- Mod-10 residue tag of `vClTail k j step`. -/
theorem vClTail_mod10 (k j step : ℕ) : vClTail k j step % 10 = 8 := by unfold vClTail; omega

/-- Mod-10 residue tag of `vBridge k u step`. -/
theorem vBridge_mod10 (k u step : ℕ) : vBridge k u step % 10 = 9 := by unfold vBridge; omega

/-- Injectivity of `vVarSrc`. -/
theorem vVarSrc_inj {x₁ x₂ : ℕ} (h : vVarSrc x₁ = vVarSrc x₂) : x₁ = x₂ := by
  unfold vVarSrc at h; omega

/-- Injectivity of `vVarTgt`. -/
theorem vVarTgt_inj {x₁ x₂ : ℕ} (h : vVarTgt x₁ = vVarTgt x₂) : x₁ = x₂ := by
  unfold vVarTgt at h; omega

/-- Injectivity of `vClSrc`. -/
theorem vClSrc_inj {j₁ j₂ : ℕ} (h : vClSrc j₁ = vClSrc j₂) : j₁ = j₂ := by
  unfold vClSrc at h; omega

/-- Injectivity of `vClTgt`. -/
theorem vClTgt_inj {j₁ j₂ : ℕ} (h : vClTgt j₁ = vClTgt j₂) : j₁ = j₂ := by
  unfold vClTgt at h; omega

/-- Injectivity of `vLit` on slots `< 2`. -/
theorem vLit_inj {x₁ x₂ s₁ s₂ : ℕ} {b₁ b₂ : Bool} (hs₁ : s₁ < 2) (hs₂ : s₂ < 2)
    (h : vLit x₁ b₁ s₁ = vLit x₂ b₂ s₂) : x₁ = x₂ ∧ b₁ = b₂ ∧ s₁ = s₂ := by
  unfold vLit at h
  cases b₁ <;> cases b₂ <;> simp only [Bool.toNat_false, Bool.toNat_true] at h <;>
    exact ⟨by omega, by first | rfl | omega, by omega⟩

/-- Injectivity of `vClMid` on layers `< 2` and literal indices `< 3`. -/
theorem vClMid_inj {l₁ l₂ j₁ j₂ idx₁ idx₂ : ℕ} (hl₁ : l₁ < 2) (hl₂ : l₂ < 2)
    (hi₁ : idx₁ < 3) (hi₂ : idx₂ < 3) (h : vClMid l₁ j₁ idx₁ = vClMid l₂ j₂ idx₂) :
    l₁ = l₂ ∧ j₁ = j₂ ∧ idx₁ = idx₂ := by
  unfold vClMid at h; exact ⟨by omega, by omega, by omega⟩

/-- Injectivity of `vVarTail` for steps `< k`. -/
theorem vVarTail_inj {k x₁ x₂ s₁ s₂ : ℕ} (hs₁ : s₁ < k) (hs₂ : s₂ < k)
    (h : vVarTail k x₁ s₁ = vVarTail k x₂ s₂) : x₁ = x₂ ∧ s₁ = s₂ := by
  unfold vVarTail at h; exact div_mul_add_eq (by omega) hs₁ hs₂ (by omega)

/-- Injectivity of `vClTail` for steps `< k`. -/
theorem vClTail_inj {k j₁ j₂ s₁ s₂ : ℕ} (hs₁ : s₁ < k) (hs₂ : s₂ < k)
    (h : vClTail k j₁ s₁ = vClTail k j₂ s₂) : j₁ = j₂ ∧ s₁ = s₂ := by
  unfold vClTail at h; exact div_mul_add_eq (by omega) hs₁ hs₂ (by omega)

/-- `varTailHead` for `k ≤ 3`. -/
theorem varTailHead_of_le {k : ℕ} (hk : k ≤ 3) (x : ℕ) : varTailHead k x = vVarSrc x := by
  simp [varTailHead, hk]

/-- `varTailHead` for `3 < k`. -/
theorem varTailHead_of_gt {k : ℕ} (hk : 3 < k) (x : ℕ) :
    varTailHead k x = vVarTail k x (k - 3) := by
  simp [varTailHead, Nat.not_le.mpr hk]

/-- `varTailSecond` for `k ≤ 4`. -/
theorem varTailSecond_of_le {k : ℕ} (hk : k ≤ 4) (x : ℕ) : varTailSecond k x = vVarSrc x := by
  simp [varTailSecond, hk]

/-- `varTailSecond` for `4 < k`. -/
theorem varTailSecond_of_gt {k : ℕ} (hk : 4 < k) (x : ℕ) :
    varTailSecond k x = vVarTail k x (k - 4) := by
  simp [varTailSecond, Nat.not_le.mpr hk]

/-- `clTailHead` for `k ≤ 3`. -/
theorem clTailHead_of_le {k : ℕ} (hk : k ≤ 3) (j : ℕ) : clTailHead k j = vClSrc j := by
  simp [clTailHead, hk]

/-- `clTailHead` for `3 < k`. -/
theorem clTailHead_of_gt {k : ℕ} (hk : 3 < k) (j : ℕ) :
    clTailHead k j = vClTail k j (k - 3) := by
  simp [clTailHead, Nat.not_le.mpr hk]

/-- `clTailSecond` for `k ≤ 4`. -/
theorem clTailSecond_of_le {k : ℕ} (hk : k ≤ 4) (j : ℕ) : clTailSecond k j = vClSrc j := by
  simp [clTailSecond, hk]

/-- `clTailSecond` for `4 < k`. -/
theorem clTailSecond_of_gt {k : ℕ} (hk : 4 < k) (j : ℕ) :
    clTailSecond k j = vClTail k j (k - 4) := by
  simp [clTailSecond, Nat.not_le.mpr hk]

/-- Vertex list of `gadgetInstance k ψ`. -/
@[simp] theorem gadgetInstance_graph_vertices (k : ℕ) (ψ : CNF ℕ) :
    (gadgetInstance k ψ).graph.vertices = gadgetVerts k ψ := by rfl

/-- Edge list of `gadgetInstance k ψ`. -/
@[simp] theorem gadgetInstance_graph_edges (k : ℕ) (ψ : CNF ℕ) :
    (gadgetInstance k ψ).graph.edges = gadgetEdges k ψ := by rfl

/-- Target permutation list of `gadgetInstance k ψ`. -/
@[simp] theorem gadgetInstance_perm (k : ℕ) (ψ : CNF ℕ) :
    (gadgetInstance k ψ).perm = (gadgetVerts k ψ).map (targetPermFun k ψ) := by rfl

/-- Reduction value when the syntax check succeeds. -/
theorem threeSATThreeToRouting_of_syntaxCheck {k : ℕ} {φ : CNF ℕ}
    (hsyn : threeSATThreeSyntaxCheck φ = true) :
    threeSATThreeToRouting k φ = gadgetInstance k φ.compact := by
  simp [threeSATThreeToRouting, hsyn]

/-- Reduction value when the syntax check fails. -/
theorem threeSATThreeToRouting_of_not_syntaxCheck {k : ℕ} {φ : CNF ℕ}
    (hsyn : threeSATThreeSyntaxCheck φ = false) :
    threeSATThreeToRouting k φ = noRoutingInstance k := by
  simp [threeSATThreeToRouting, hsyn]

/-- `tailEdges k ψ` is empty for `k ≤ 3`. -/
theorem tailEdges_of_le {k : ℕ} (hk : k ≤ 3) (ψ : CNF ℕ) : tailEdges k ψ = [] := by
  simp [tailEdges, hk]

/-- `tailEdges k ψ` for `3 < k`. -/
theorem tailEdges_of_gt {k : ℕ} (hk : 3 < k) (ψ : CNF ℕ) :
    tailEdges k ψ =
      ((activeVars ψ).flatMap fun x ↦
        (vVarSrc x, vVarTail k x 1) ::
          (List.range (k - 4)).map fun s ↦ (vVarTail k x (s + 1), vVarTail k x (s + 2))) ++
      ((List.range ψ.length).flatMap fun j ↦
        (vClSrc j, vClTail k j 1) ::
          (List.range (k - 4)).map fun s ↦ (vClTail k j (s + 1), vClTail k j (s + 2))) := by
  simp [tailEdges, Nat.not_le.mpr hk]

/-- Edge membership characterization for `coreEdges ψ`. -/
theorem mem_coreEdges_iff {ψ : CNF ℕ} {e : ℕ × ℕ} :
    e ∈ coreEdges ψ ↔
      (∃ x ∈ activeVars ψ,
        e ∈ [(vVarSrc x, vLit x false 0), (vLit x false 0, vLit x false 1),
             (vLit x false 1, vVarTgt x), (vVarSrc x, vLit x true 0),
             (vLit x true 0, vLit x true 1), (vLit x true 1, vVarTgt x)]) ∨
      (∃ o ∈ allOccs ψ,
        e ∈ if !isNonPure ψ o.2.1 then
              [(vClSrc o.1.1, vClMid 0 o.1.1 o.1.2),
               (vClMid 0 o.1.1 o.1.2, vClMid 1 o.1.1 o.1.2),
               (vClMid 1 o.1.1 o.1.2, vClTgt o.1.1)]
            else if occSlot ψ o.1.1 o.1.2 o.2.1 o.2.2 = 0 then
              [(vClSrc o.1.1, vLit o.2.1 o.2.2 0),
               (vLit o.2.1 o.2.2 0, vClMid 1 o.1.1 o.1.2),
               (vClMid 1 o.1.1 o.1.2, vClTgt o.1.1)]
            else
              [(vClSrc o.1.1, vClMid 0 o.1.1 o.1.2),
               (vClMid 0 o.1.1 o.1.2, vLit o.2.1 o.2.2 1),
               (vLit o.2.1 o.2.2 1, vClTgt o.1.1)]) := by
  simp only [coreEdges, List.mem_append, List.mem_flatMap]

/-- Edge membership characterization for `bridgeEdges k ψ`. -/
theorem mem_bridgeEdges_iff {k : ℕ} {ψ : CNF ℕ} {e : ℕ × ℕ} :
    e ∈ bridgeEdges k ψ ↔
      ∃ u ∈ coreTailVerts k ψ,
        e = (u, vBridge k u 1) ∨
        (∃ s < k - 1, e = (vBridge k u (s + 1), vBridge k u (s + 2))) ∨
        e = (vBridge k u k, vAnchor) := by
  simp only [bridgeEdges, List.mem_flatMap, List.mem_append, List.mem_cons, List.mem_map,
    List.mem_range, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨u, hu, (rfl | ⟨s, hs, rfl⟩) | rfl⟩
    · exact ⟨u, hu, Or.inl rfl⟩
    · exact ⟨u, hu, Or.inr (Or.inl ⟨s, hs, rfl⟩)⟩
    · exact ⟨u, hu, Or.inr (Or.inr rfl)⟩
  · rintro ⟨u, hu, rfl | ⟨s, hs, rfl⟩ | rfl⟩
    · exact ⟨u, hu, Or.inl (Or.inl rfl)⟩
    · exact ⟨u, hu, Or.inl (Or.inr ⟨s, hs, rfl⟩)⟩
    · exact ⟨u, hu, Or.inr rfl⟩

/-- Edge membership characterization for `gadgetEdges k ψ`. -/
theorem mem_gadgetEdges_iff {k : ℕ} {ψ : CNF ℕ} {e : ℕ × ℕ} :
    e ∈ gadgetEdges k ψ ↔
      e ∈ coreEdges ψ ∨ e ∈ tailEdges k ψ ∨ e ∈ bridgeEdges k ψ := by
  simp only [gadgetEdges, List.mem_append, or_assoc]

/-- Request membership characterization for `gadgetReqs k ψ`. -/
theorem mem_gadgetReqs_iff {k : ℕ} {ψ : CNF ℕ} {r : ℕ × ℕ × ℕ} :
    r ∈ gadgetReqs k ψ ↔
      (∃ x ∈ activeVars ψ, r = (varTailHead k x, varTailSecond k x, vVarTgt x)) ∨
      (∃ j < ψ.length, r = (clTailHead k j, clTailSecond k j, vClTgt j)) := by
  simp only [gadgetReqs, List.mem_append, List.mem_map, List.mem_range, eq_comm]

/-! ### Polynomial-Time Computability of `threeSATThreeToRouting k` -/

private theorem computableInPolyTime_hasLit :
    ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × Bool ↦ hasLit p.1.1 p.1.2 p.2)
      (encPair (encPair (encCNFOver encUnary) encUnary) encBool) encBool := by
  unfold hasLit
  fun_prop

private theorem computableInPolyTime_isNonPure :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ isNonPure p.1 p.2)
      (encPair (encCNFOver encUnary) encUnary) encBool := by
  unfold isNonPure
  have h1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ hasLit p.1 p.2 true)
      (encPair (encCNFOver encUnary) encUnary) encBool :=
    computableInPolyTime_hasLit.comp (id'.prod (const true))
  have h2 : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ hasLit p.1 p.2 false)
      (encPair (encCNFOver encUnary) encUnary) encBool :=
    computableInPolyTime_hasLit.comp (id'.prod (const false))
  exact bool_and' h1 h2

@[fun_prop]
private theorem computableInPolyTime_bool_toNat :
    ComputableInPolyTime Bool.toNat encBool encUnary := by
  have h : ComputableInPolyTime (fun b : Bool ↦ if b then (1 : ℕ) else 0) encBool encUnary :=
    ite' id' (const 1) (const 0)
  exact h.of_enc_eq fun b ↦ by cases b <;> rfl

@[fun_prop]
private theorem computableInPolyTime_vVarSrc :
    ComputableInPolyTime vVarSrc encUnary encUnary := by
  unfold vVarSrc; fun_prop

@[fun_prop]
private theorem computableInPolyTime_vVarTgt :
    ComputableInPolyTime vVarTgt encUnary encUnary := by
  unfold vVarTgt; fun_prop

@[fun_prop]
private theorem computableInPolyTime_vClSrc :
    ComputableInPolyTime vClSrc encUnary encUnary := by
  unfold vClSrc; fun_prop

@[fun_prop]
private theorem computableInPolyTime_vClTgt :
    ComputableInPolyTime vClTgt encUnary encUnary := by
  unfold vClTgt; fun_prop

@[fun_prop]
private theorem computableInPolyTime_vLit (slot : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Bool ↦ vLit p.1 p.2 slot)
      (encPair encUnary encBool) encUnary := by
  unfold vLit; fun_prop

@[fun_prop]
private theorem computableInPolyTime_vClMid (layer : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ vClMid layer p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold vClMid; fun_prop

@[fun_prop]
private theorem computableInPolyTime_vVarTail (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ vVarTail k p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold vVarTail; fun_prop

@[fun_prop]
private theorem computableInPolyTime_vClTail (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ vClTail k p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold vClTail; fun_prop

@[fun_prop]
private theorem computableInPolyTime_vBridge (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ vBridge k p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold vBridge; fun_prop

private theorem computableInPolyTime_activeVars :
    ComputableInPolyTime activeVars (encCNFOver encUnary) (encList encUnary) := by
  unfold activeVars
  have hlen : ComputableInPolyTime (fun ψ : CNF ℕ ↦ ψ.vars.length)
      (encCNFOver encUnary) encUnary :=
    CNF.computableInPolyTime_vars_length (id' (encIn := encCNFOver encUnary))
  exact filterWithInput (by fun_prop) computableInPolyTime_isNonPure

private theorem computableInPolyTime_allOccs :
    ComputableInPolyTime allOccs (encCNFOver encUnary)
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encBool))) := by
  unfold allOccs
  fun_prop

private theorem computableInPolyTime_occSlot :
    ComputableInPolyTime
      (fun p : CNF ℕ × ((ℕ × ℕ) × (ℕ × Bool)) ↦ occSlot p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encPair (encCNFOver encUnary)
        (encPair (encPair encUnary encUnary) (encPair encUnary encBool)))
      encUnary := by
  unfold occSlot
  have hoccs : ComputableInPolyTime
      (fun p : CNF ℕ × ((ℕ × ℕ) × (ℕ × Bool)) ↦ allOccs p.1)
      (encPair (encCNFOver encUnary)
        (encPair (encPair encUnary encUnary) (encPair encUnary encBool)))
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encBool))) :=
    computableInPolyTime_allOccs.comp (fst _ _)
  exact countPWithInput hoccs (by fun_prop)

private theorem computableInPolyTime_coreVerts :
    ComputableInPolyTime coreVerts (encCNFOver encUnary) (encList encUnary) := by
  unfold coreVerts
  have h1 : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦ (activeVars ψ).flatMap fun x ↦
        [vVarSrc x, vVarTgt x, vLit x false 0, vLit x false 1, vLit x true 0, vLit x true 1])
      (encCNFOver encUnary) (encList encUnary) :=
    flatMapWithInput computableInPolyTime_activeVars (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦ (List.range ψ.length).flatMap fun j ↦
        [vClSrc j, vClTgt j,
          vClMid 0 j 0, vClMid 1 j 0, vClMid 0 j 1, vClMid 1 j 1, vClMid 0 j 2, vClMid 1 j 2])
      (encCNFOver encUnary) (encList encUnary) :=
    flatMapWithInput (by fun_prop) (by fun_prop)
  exact (listAppend encUnary).comp (h1.prod h2)

private theorem computableInPolyTime_tailVerts (k : ℕ) :
    ComputableInPolyTime (tailVerts k) (encCNFOver encUnary) (encList encUnary) := by
  unfold tailVerts
  have h1 : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦ (activeVars ψ).flatMap fun x ↦
        (List.range (k - 3)).map fun s ↦ vVarTail k x (s + 1))
      (encCNFOver encUnary) (encList encUnary) :=
    flatMapWithInput computableInPolyTime_activeVars (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦ (List.range ψ.length).flatMap fun j ↦
        (List.range (k - 3)).map fun s ↦ vClTail k j (s + 1))
      (encCNFOver encUnary) (encList encUnary) :=
    flatMapWithInput (by fun_prop) (by fun_prop)
  exact (listAppend encUnary).comp (h1.prod h2)

private theorem computableInPolyTime_coreTailVerts (k : ℕ) :
    ComputableInPolyTime (coreTailVerts k) (encCNFOver encUnary) (encList encUnary) :=
  (listAppend encUnary).comp
    (computableInPolyTime_coreVerts.prod (computableInPolyTime_tailVerts k))

private theorem computableInPolyTime_gadgetVerts (k : ℕ) :
    ComputableInPolyTime (gadgetVerts k) (encCNFOver encUnary) (encList encUnary) := by
  unfold gadgetVerts bridgeVerts
  have hct := computableInPolyTime_coreTailVerts k
  have hbr : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦ (coreTailVerts k ψ).flatMap fun u ↦
        (List.range k).map fun s ↦ vBridge k u (s + 1))
      (encCNFOver encUnary) (encList encUnary) :=
    flatMapWithInput hct (by fun_prop)
  exact (cons encUnary).comp ((const vAnchor).prod ((listAppend encUnary).comp (hct.prod hbr)))

private theorem computableInPolyTime_coreEdges :
    ComputableInPolyTime coreEdges (encCNFOver encUnary) (encList (encPair encUnary encUnary)) := by
  unfold coreEdges
  have h1 : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦ (activeVars ψ).flatMap fun x ↦
        [(vVarSrc x, vLit x false 0), (vLit x false 0, vLit x false 1), (vLit x false 1, vVarTgt x),
         (vVarSrc x, vLit x true 0), (vLit x true 0, vLit x true 1), (vLit x true 1, vVarTgt x)])
      (encCNFOver encUnary) (encList (encPair encUnary encUnary)) :=
    flatMapWithInput computableInPolyTime_activeVars (by fun_prop)
  let encOcc := encPair (encCNFOver encUnary)
    (encPair (encPair encUnary encUnary) (encPair encUnary encBool))
  let occEdges : CNF ℕ → (ℕ × ℕ) × (ℕ × Bool) → List (ℕ × ℕ) := fun ψ o ↦
    let j := o.1.1
    let idx := o.1.2
    let x := o.2.1
    let b := o.2.2
    if !isNonPure ψ x then
      [(vClSrc j, vClMid 0 j idx), (vClMid 0 j idx, vClMid 1 j idx), (vClMid 1 j idx, vClTgt j)]
    else if occSlot ψ j idx x b = 0 then
      [(vClSrc j, vLit x b 0), (vLit x b 0, vClMid 1 j idx), (vClMid 1 j idx, vClTgt j)]
    else
      [(vClSrc j, vClMid 0 j idx), (vClMid 0 j idx, vLit x b 1), (vLit x b 1, vClTgt j)]
  have hocc_body : ComputableInPolyTime
      (fun p : CNF ℕ × ((ℕ × ℕ) × (ℕ × Bool)) ↦ occEdges p.1 p.2)
      encOcc (encList (encPair encUnary encUnary)) := by
    have hnp : ComputableInPolyTime
        (fun p : CNF ℕ × ((ℕ × ℕ) × (ℕ × Bool)) ↦ !isNonPure p.1 p.2.2.1) encOcc encBool :=
      bool_not.comp (computableInPolyTime_isNonPure.comp ((fst _ _).prod (by fun_prop)))
    have hslot0 : ComputableInPolyTime
        (fun p : CNF ℕ × ((ℕ × ℕ) × (ℕ × Bool)) ↦
          decide (occSlot p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 = 0)) encOcc encBool :=
      computableInPolyTime_occSlot.decide_eq' (const 0)
    have hsrc : ComputableInPolyTime
        (fun p : CNF ℕ × ((ℕ × ℕ) × (ℕ × Bool)) ↦ vClSrc p.2.1.1) encOcc encUnary := by fun_prop
    have htgt : ComputableInPolyTime
        (fun p : CNF ℕ × ((ℕ × ℕ) × (ℕ × Bool)) ↦ vClTgt p.2.1.1) encOcc encUnary := by fun_prop
    have hm0 : ComputableInPolyTime
        (fun p : CNF ℕ × ((ℕ × ℕ) × (ℕ × Bool)) ↦ vClMid 0 p.2.1.1 p.2.1.2) encOcc encUnary := by
      fun_prop
    have hm1 : ComputableInPolyTime
        (fun p : CNF ℕ × ((ℕ × ℕ) × (ℕ × Bool)) ↦ vClMid 1 p.2.1.1 p.2.1.2) encOcc encUnary := by
      fun_prop
    have hl0 : ComputableInPolyTime
        (fun p : CNF ℕ × ((ℕ × ℕ) × (ℕ × Bool)) ↦ vLit p.2.2.1 p.2.2.2 0) encOcc encUnary := by
      fun_prop
    have hl1 : ComputableInPolyTime
        (fun p : CNF ℕ × ((ℕ × ℕ) × (ℕ × Bool)) ↦ vLit p.2.2.1 p.2.2.2 1) encOcc encUnary := by
      fun_prop
    have htriple : ∀ {a b c d : CNF ℕ × ((ℕ × ℕ) × (ℕ × Bool)) → ℕ},
        ComputableInPolyTime a encOcc encUnary → ComputableInPolyTime b encOcc encUnary →
        ComputableInPolyTime c encOcc encUnary → ComputableInPolyTime d encOcc encUnary →
        ComputableInPolyTime (fun p ↦ [(a p, b p), (b p, c p), (c p, d p)])
          encOcc (encList (encPair encUnary encUnary)) := fun ha hb hc hd ↦ by
      have e1 := ha.prod hb
      have e2 := hb.prod hc
      have e3 := hc.prod hd
      exact (cons _).comp (e1.prod ((cons _).comp (e2.prod ((cons _).comp (e3.prod (const []))))))
    have hb1 := htriple hsrc hm0 hm1 htgt
    have hb2 := htriple hsrc hl0 hm1 htgt
    have hb3 := htriple hsrc hm0 hl1 htgt
    exact (ite' hnp hb1 (ite' hslot0 hb2 hb3)).of_enc_eq fun p ↦ by simp [occEdges]
  have h2 : ComputableInPolyTime (fun ψ : CNF ℕ ↦ (allOccs ψ).flatMap (occEdges ψ))
      (encCNFOver encUnary) (encList (encPair encUnary encUnary)) :=
    flatMapWithInput computableInPolyTime_allOccs hocc_body
  exact (listAppend (encPair encUnary encUnary)).comp (h1.prod h2)

private theorem computableInPolyTime_gadgetEdges (k : ℕ) :
    ComputableInPolyTime (gadgetEdges k) (encCNFOver encUnary)
      (encList (encPair encUnary encUnary)) := by
  unfold gadgetEdges
  have htail : ComputableInPolyTime (tailEdges k) (encCNFOver encUnary)
      (encList (encPair encUnary encUnary)) := by
    unfold tailEdges
    by_cases hk3 : k ≤ 3
    · simp only [hk3, ite_true]; exact const []
    · simp only [hk3, ite_false]
      have ht1 : ComputableInPolyTime
          (fun ψ : CNF ℕ ↦ (activeVars ψ).flatMap fun x ↦
            (vVarSrc x, vVarTail k x 1) ::
              (List.range (k - 4)).map fun s ↦ (vVarTail k x (s + 1), vVarTail k x (s + 2)))
          (encCNFOver encUnary) (encList (encPair encUnary encUnary)) :=
        flatMapWithInput computableInPolyTime_activeVars (by fun_prop)
      have ht2 : ComputableInPolyTime
          (fun ψ : CNF ℕ ↦ (List.range ψ.length).flatMap fun j ↦
            (vClSrc j, vClTail k j 1) ::
              (List.range (k - 4)).map fun s ↦ (vClTail k j (s + 1), vClTail k j (s + 2)))
          (encCNFOver encUnary) (encList (encPair encUnary encUnary)) :=
        flatMapWithInput (by fun_prop) (by fun_prop)
      exact (listAppend _).comp (ht1.prod ht2)
  have hbr : ComputableInPolyTime (bridgeEdges k) (encCNFOver encUnary)
      (encList (encPair encUnary encUnary)) := by
    unfold bridgeEdges
    have hbody : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦
          (p.2, vBridge k p.2 1) ::
            ((List.range (k - 1)).map fun s ↦ (vBridge k p.2 (s + 1), vBridge k p.2 (s + 2))) ++
            [(vBridge k p.2 k, vAnchor)])
        (encPair (encCNFOver encUnary) encUnary) (encList (encPair encUnary encUnary)) := by
      have hfst : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ (p.2, vBridge k p.2 1))
          (encPair (encCNFOver encUnary) encUnary) (encPair encUnary encUnary) := by fun_prop
      have hmid : ComputableInPolyTime
          (fun p : CNF ℕ × ℕ ↦
            (List.range (k - 1)).map fun s ↦ (vBridge k p.2 (s + 1), vBridge k p.2 (s + 2)))
          (encPair (encCNFOver encUnary) encUnary) (encList (encPair encUnary encUnary)) :=
        mapWithInput
          (const (encIn := encPair (encCNFOver encUnary) encUnary) (encOut := encList encUnary)
            (List.range (k - 1)))
          (by fun_prop)
      have hlast : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ [(vBridge k p.2 k, vAnchor)])
          (encPair (encCNFOver encUnary) encUnary) (encList (encPair encUnary encUnary)) := by
        unfold vAnchor; fun_prop
      exact (cons _).comp (hfst.prod ((listAppend _).comp (hmid.prod hlast)))
    exact flatMapWithInput (computableInPolyTime_coreTailVerts k) hbody
  exact (listAppend _).comp
    (((listAppend _).comp (computableInPolyTime_coreEdges.prod htail)).prod hbr)

private theorem computableInPolyTime_gadgetReqs (k : ℕ) :
    ComputableInPolyTime (gadgetReqs k) (encCNFOver encUnary)
      (encList (encPair encUnary (encPair encUnary encUnary))) := by
  unfold gadgetReqs
  have h1 : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦ (activeVars ψ).map fun x ↦ (varTailHead k x, varTailSecond k x, vVarTgt x))
      (encCNFOver encUnary) (encList (encPair encUnary (encPair encUnary encUnary))) :=
    mapWithInput computableInPolyTime_activeVars (by
      unfold varTailHead varTailSecond
      fun_prop)
  have h2 : ComputableInPolyTime
      (fun ψ : CNF ℕ ↦ (List.range ψ.length).map fun j ↦
        (clTailHead k j, clTailSecond k j, vClTgt j))
      (encCNFOver encUnary) (encList (encPair encUnary (encPair encUnary encUnary))) :=
    mapWithInput (by fun_prop) (by
      unfold clTailHead clTailSecond
      fun_prop)
  exact (listAppend _).comp (h1.prod h2)

private theorem computableInPolyTime_targetPermFun (k : ℕ) :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ targetPermFun k p.1 p.2)
      (encPair (encCNFOver encUnary) encUnary) encUnary := by
  unfold targetPermFun
  have hreqs : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ gadgetReqs k p.1)
      (encPair (encCNFOver encUnary) encUnary)
      (encList (encPair encUnary (encPair encUnary encUnary))) :=
    (computableInPolyTime_gadgetReqs k).comp (fst _ _)
  by_cases hodd : k % 2 = 1
  · simp only [hodd, ite_true]
    have hfind : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦
          (gadgetReqs k p.1).find? fun r ↦ decide (r.1 = p.2) || decide (r.2.2 = p.2))
        (encPair (encCNFOver encUnary) encUnary)
        (encOption (encPair encUnary (encPair encUnary encUnary))) :=
      findWithInput hreqs (by fun_prop)
    exact optionElimWithInput hfind (snd _ _) (by fun_prop)
  · simp only [hodd, ite_false]
    have hfind : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦
          (gadgetReqs k p.1).find? fun r ↦
            decide (r.1 = p.2) || decide (r.2.1 = p.2) || decide (r.2.2 = p.2))
        (encPair (encCNFOver encUnary) encUnary)
        (encOption (encPair encUnary (encPair encUnary encUnary))) :=
      findWithInput hreqs (by fun_prop)
    exact optionElimWithInput hfind (snd _ _) (by fun_prop)

/-- The reduction `threeSATThreeToRouting k` is computable in polynomial time. -/
theorem computableInPolyTime_threeSATThreeToRouting (k : ℕ) :
    ComputableInPolyTime (threeSATThreeToRouting k) encCNF encRoutingFixedInstance := by
  have hsyn : ComputableInPolyTime threeSATThreeSyntaxCheck encCNF encBool := by
    unfold threeSATThreeSyntaxCheck
    fun_prop
  have hcomp : ComputableInPolyTime (CNF.compact (V := ℕ)) encCNF (encCNFOver encUnary) :=
    CNF.isPolyTime_compact encNat
  have hverts_u := (computableInPolyTime_gadgetVerts k).comp hcomp
  have hedges_u := (computableInPolyTime_gadgetEdges k).comp hcomp
  have hperm_u : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (gadgetVerts k φ.compact).map (targetPermFun k φ.compact))
      encCNF (encList encUnary) :=
    mapWithInput hverts_u ((computableInPolyTime_targetPermFun k).comp
      ((hcomp.comp (fst _ _)).prod (snd _ _)))
  have hverts : ComputableInPolyTime (fun φ : CNF ℕ ↦ gadgetVerts k φ.compact)
      encCNF (encList encNat) :=
    (map unary_to_binary).comp hverts_u |>.of_enc_eq fun φ ↦ by simp
  have hedges : ComputableInPolyTime (fun φ : CNF ℕ ↦ gadgetEdges k φ.compact)
      encCNF (encList (encPair encNat encNat)) :=
    (map ((unary_to_binary.comp (fst encUnary encUnary)).prod
      (unary_to_binary.comp (snd encUnary encUnary)))).comp hedges_u |>.of_enc_eq fun φ ↦ by simp
  have hperm : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (gadgetVerts k φ.compact).map (targetPermFun k φ.compact))
      encCNF (encList encNat) :=
    (map unary_to_binary).comp hperm_u |>.of_enc_eq fun φ ↦ by simp
  have hgraph : ComputableInPolyTime (fun φ : CNF ℕ ↦ (gadgetInstance k φ.compact).graph)
      encCNF encGraph := by
    unfold gadgetInstance
    exact encGraph_mk_polyTime hverts hedges
  have hgad : ComputableInPolyTime (fun φ : CNF ℕ ↦ gadgetInstance k φ.compact)
      encCNF encRoutingFixedInstance :=
    computableInPolyTime_routingFixedInstance_mk hgraph hperm
  unfold threeSATThreeToRouting
  exact ite' hsyn hgad (const (noRoutingInstance k))

/-! ### Structural Invariants: Vertex Uniqueness, Connectivity, Permutation Validity -/

/-- Every vertex in `coreTailVerts k ψ` has residue mod 10 in `{1, ..., 8}`. -/
theorem coreTailVerts_mod10 {k : ℕ} {ψ : CNF ℕ} {u : ℕ} (hu : u ∈ coreTailVerts k ψ) :
    1 ≤ u % 10 ∧ u % 10 ≤ 8 := by
  simp only [coreTailVerts, coreVerts, tailVerts, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with (⟨x, _, h⟩ | ⟨j, _, h⟩) | (⟨x, _, s, _, rfl⟩ | ⟨j, _, s, _, rfl⟩)
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [vVarSrc, vVarTgt, vLit]; omega)
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [vClSrc, vClTgt, vClMid]; omega)
  · unfold vVarTail; omega
  · unfold vClTail; omega

/-- `gadgetVerts k ψ` has no duplicates whenever `3 ≤ k`. -/
theorem nodup_gadgetVerts {k : ℕ} (hk : 3 ≤ k) (ψ : CNF ℕ) : (gadgetVerts k ψ).Nodup := by
  have hnd_act : (activeVars ψ).Nodup := (List.nodup_range).filter _
  have hnd_core : (coreVerts ψ).Nodup := by
    unfold coreVerts
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun x _ ↦ ?_, hnd_act.imp fun {x₁ x₂} hne v hv₁ hv₂ ↦ ?_⟩
      · simp only [vVarSrc, vVarTgt, vLit, Bool.toNat_false, Bool.toNat_true]; simp; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
        rcases hv₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hv₂ with h | h | h | h | h | h <;>
          (simp only [vVarSrc, vVarTgt, vLit, Bool.toNat_false, Bool.toNat_true] at h; omega)
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ ↦ ?_, (List.nodup_range).imp fun {j₁ j₂} hne v hv₁ hv₂ ↦ ?_⟩
      · simp only [vClSrc, vClTgt, vClMid]; simp; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
        rcases hv₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hv₂ with h | h | h | h | h | h | h | h <;>
          (simp only [vClSrc, vClTgt, vClMid] at h; omega)
    · intro v hv₁ w hv₂ hEq
      subst hEq
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
      rcases hv₁ with ⟨x, _, h1⟩
      rcases hv₂ with ⟨j, _, h2⟩
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases h2 with h | h | h | h | h | h | h | h <;>
        (simp only [vVarSrc, vVarTgt, vLit, vClSrc, vClTgt, vClMid] at h; omega)
  have hnd_tail : (tailVerts k ψ).Nodup := by
    unfold tailVerts
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun x _ ↦ (List.nodup_range).map fun s₁ s₂ h ↦ by unfold vVarTail at h; omega,
        hnd_act.imp fun {x₁ x₂} hne v hv₁ hv₂ ↦ ?_⟩
      simp only [List.mem_map, List.mem_range] at hv₁ hv₂
      rcases hv₁ with ⟨s₁, hs₁, rfl⟩; rcases hv₂ with ⟨s₂, hs₂, h⟩
      exact hne (vVarTail_inj (by omega) (by omega) h.symm).1
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ ↦ (List.nodup_range).map fun s₁ s₂ h ↦ by unfold vClTail at h; omega,
        (List.nodup_range).imp fun {j₁ j₂} hne v hv₁ hv₂ ↦ ?_⟩
      simp only [List.mem_map, List.mem_range] at hv₁ hv₂
      rcases hv₁ with ⟨s₁, hs₁, rfl⟩; rcases hv₂ with ⟨s₂, hs₂, h⟩
      exact hne (vClTail_inj (by omega) (by omega) h.symm).1
    · intro v hv₁ w hv₂ hEq
      subst hEq
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hv₁ hv₂
      rcases hv₁ with ⟨x, _, s₁, _, rfl⟩; rcases hv₂ with ⟨j, _, s₂, _, h⟩
      simp only [vVarTail, vClTail] at h; omega
  have hnd_ct : (coreTailVerts k ψ).Nodup := by
    unfold coreTailVerts
    rw [List.nodup_append]
    refine ⟨hnd_core, hnd_tail, fun v hv₁ w hv₂ hEq ↦ ?_⟩
    subst hEq
    simp only [coreVerts, tailVerts, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
    rcases hv₁ with ⟨x, _, h1⟩ | ⟨j, _, h1⟩ <;> rcases hv₂ with ⟨y, _, s, _, h2⟩ | ⟨j', _, s, _, h2⟩
    · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [vVarSrc, vVarTgt, vLit, vVarTail] at h2; omega)
    · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [vVarSrc, vVarTgt, vLit, vClTail] at h2; omega)
    · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [vClSrc, vClTgt, vClMid, vVarTail] at h2; omega)
    · rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [vClSrc, vClTgt, vClMid, vClTail] at h2; omega)
  have hnd_br : (bridgeVerts k ψ).Nodup := by
    unfold bridgeVerts
    rw [List.nodup_flatMap]
    refine ⟨fun u _ ↦ (List.nodup_range).map fun s₁ s₂ h ↦ by unfold vBridge at h; omega,
      hnd_ct.imp fun {u₁ u₂} hne v hv₁ hv₂ ↦ ?_⟩
    simp only [List.mem_map, List.mem_range] at hv₁ hv₂
    rcases hv₁ with ⟨s₁, hs₁, rfl⟩; rcases hv₂ with ⟨s₂, hs₂, h⟩
    unfold vBridge at h
    exact hne (div_mul_add_eq (m := k + 1) (a := u₁) (b := u₂) (s₁ := s₁ + 1) (s₂ := s₂ + 1)
      (by omega) (by omega) (by omega) (by omega)).1
  unfold gadgetVerts
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨?_, hnd_ct, hnd_br, ?_⟩
  · intro hv
    simp only [List.mem_append, bridgeVerts, List.mem_flatMap, List.mem_map, List.mem_range] at hv
    rcases hv with hct | ⟨u, _, s, _, hbr⟩
    · have := coreTailVerts_mod10 hct; unfold vAnchor at *; omega
    · unfold vBridge vAnchor at hbr; omega
  · intro v hv₁ w hv₂ hEq
    subst hEq
    have hmod := coreTailVerts_mod10 hv₁
    simp only [bridgeVerts, List.mem_flatMap, List.mem_map, List.mem_range] at hv₂
    rcases hv₂ with ⟨u, _, s, _, rfl⟩
    unfold vBridge at hmod; omega

/-- The gadget graph `(gadgetInstance k ψ).graph.induced` is always connected for `k ≥ 3`. -/
theorem gadgetInstance_connected {k : ℕ} (hk : 3 ≤ k) (ψ : CNF ℕ) :
    (gadgetInstance k ψ).graph.induced.Connected := by
  let G := (gadgetInstance k ψ).graph
  have hanc_mem : vAnchor ∈ G.vertices := List.mem_cons_self
  have : Nonempty {v // v ∈ G.vertices} := ⟨⟨vAnchor, hanc_mem⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hreach_anc : ∀ w : {v // v ∈ G.vertices}, G.induced.Reachable w ⟨vAnchor, hanc_mem⟩ := by
    intro ⟨w, hw⟩
    have hbr_mem : ∀ u ∈ coreTailVerts k ψ, ∀ s, 1 ≤ s → s ≤ k → vBridge k u s ∈ G.vertices := by
      intro u hu s hs1 hsk
      refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      exact List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨s - 1,
        List.mem_range.mpr (by omega), by simp [Nat.sub_add_cancel hs1]⟩⟩
    have hbr_reach : ∀ u (hu : u ∈ coreTailVerts k ψ) (s : ℕ) (hs1 : 1 ≤ s) (hsk : s ≤ k),
        G.induced.Reachable ⟨vBridge k u s, hbr_mem u hu s hs1 hsk⟩ ⟨vAnchor, hanc_mem⟩ := by
      intro u hu s
      have hdown : ∀ m, m ≤ k → ∀ s, s = k - m → (hs1 : 1 ≤ s) → (hsk : s ≤ k) →
          G.induced.Reachable ⟨vBridge k u s, hbr_mem u hu s hs1 hsk⟩ ⟨vAnchor, hanc_mem⟩ := by
        intro m
        induction m with
        | zero =>
          intro _ s hs hs1 hsk
          have hsk_eq : s = k := by omega
          refine SimpleGraph.Adj.reachable ?_
          rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
          refine ⟨by dsimp only [vBridge, vAnchor]; omega, Or.inl ?_⟩
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, ?_⟩)
          simp [hsk_eq]
        | succ m ih =>
          intro hm s hs hs1 hsk
          have hnext : s + 1 = k - m := by omega
          have hadj : G.induced.Adj ⟨vBridge k u s, hbr_mem u hu s hs1 hsk⟩
              ⟨vBridge k u (s + 1), hbr_mem u hu (s + 1) (by omega) (by omega)⟩ := by
            rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
            refine ⟨by dsimp only [vBridge]; omega, Or.inl ?_⟩
            refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, ?_⟩)
            refine List.mem_append_left _ (List.mem_cons_of_mem _ ?_)
            exact List.mem_map.mpr ⟨s - 1, List.mem_range.mpr (by omega),
              Prod.ext (congrArg (vBridge k u) (by omega)) (congrArg (vBridge k u) (by omega))⟩
          exact hadj.reachable.trans (ih (by omega) (s + 1) hnext (by omega) (by omega))
      intro hs1 hsk
      exact hdown (k - s) (by omega) s (by omega) hs1 hsk
    rcases List.mem_cons.mp hw with rfl | hrest
    · exact SimpleGraph.Reachable.refl _
    · rcases List.mem_append.mp hrest with hct | hbr
      · have hadj : G.induced.Adj ⟨w, hw⟩
            ⟨vBridge k w 1, hbr_mem w hct 1 (by omega) (by omega)⟩ := by
          rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
          refine ⟨?_, Or.inl ?_⟩
          · have := coreTailVerts_mod10 hct; dsimp only [vBridge]; omega
          · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, hct, ?_⟩)
            exact List.mem_append_left _ List.mem_cons_self
        exact hadj.reachable.trans (hbr_reach w hct 1 (by omega) (by omega))
      · rcases List.mem_flatMap.mp hbr with ⟨u, hu, hv⟩
        rcases List.mem_map.mp hv with ⟨s, hs, rfl⟩
        rw [List.mem_range] at hs
        exact hbr_reach u hu (s + 1) (by omega) (by omega)
  exact (hreach_anc u).trans (hreach_anc v).symm

private theorem gadgetReqs_disjoint {k : ℕ} (hk : 3 ≤ k) {ψ : CNF ℕ}
    {r₁ r₂ : ℕ × ℕ × ℕ} (hr₁ : r₁ ∈ gadgetReqs k ψ) (hr₂ : r₂ ∈ gadgetReqs k ψ)
    (hsh : r₁.1 = r₂.1 ∨ r₁.1 = r₂.2.1 ∨ r₁.1 = r₂.2.2 ∨
      r₁.2.1 = r₂.1 ∨ r₁.2.1 = r₂.2.1 ∨ r₁.2.1 = r₂.2.2 ∨
      r₁.2.2 = r₂.1 ∨ r₁.2.2 = r₂.2.1 ∨ r₁.2.2 = r₂.2.2) : r₁ = r₂ := by
  simp only [gadgetReqs, List.mem_append, List.mem_map, List.mem_range] at hr₁ hr₂
  rcases hr₁ with ⟨x₁, _, rfl⟩ | ⟨j₁, _, rfl⟩ <;> rcases hr₂ with ⟨x₂, _, rfl⟩ | ⟨j₂, _, rfl⟩
  · have hx : x₁ = x₂ := by
      simp only [varTailHead, varTailSecond] at hsh
      split_ifs at hsh <;> rcases hsh with h | h | h | h | h | h | h | h | h <;>
        first
        | exact vVarSrc_inj h
        | exact vVarTgt_inj h
        | exact (vVarTail_inj (by omega) (by omega) h).1
        | (have hm := congrArg (· % 10) h
           simp only [vVarSrc_mod10, vVarTail_mod10, vVarTgt_mod10] at hm; omega)
    subst hx; rfl
  · exfalso
    simp only [varTailHead, varTailSecond, clTailHead, clTailSecond, vVarSrc, vVarTail, vVarTgt,
      vClSrc, vClTail, vClTgt] at hsh
    split_ifs at hsh <;> rcases hsh with h | h | h | h | h | h | h | h | h <;> omega
  · exfalso
    simp only [varTailHead, varTailSecond, clTailHead, clTailSecond, vVarSrc, vVarTail, vVarTgt,
      vClSrc, vClTail, vClTgt] at hsh
    split_ifs at hsh <;> rcases hsh with h | h | h | h | h | h | h | h | h <;> omega
  · have hj : j₁ = j₂ := by
      simp only [clTailHead, clTailSecond] at hsh
      split_ifs at hsh <;> rcases hsh with h | h | h | h | h | h | h | h | h <;>
        first
        | exact vClSrc_inj h
        | exact vClTgt_inj h
        | exact (vClTail_inj (by omega) (by omega) h).1
        | (have hm := congrArg (· % 10) h
           simp only [vClSrc_mod10, vClTail_mod10, vClTgt_mod10] at hm; omega)
    subst hj; rfl

private theorem gadgetReqs_ne_odd {k : ℕ} {ψ : CNF ℕ} {r : ℕ × ℕ × ℕ}
    (hr : r ∈ gadgetReqs k ψ) : r.1 ≠ r.2.2 := by
  simp only [gadgetReqs, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨x, _, rfl⟩ | ⟨j, _, rfl⟩ <;>
  · simp only [varTailHead, clTailHead, vVarSrc, vVarTail, vVarTgt, vClSrc, vClTail, vClTgt]
    split_ifs <;> omega

private theorem gadgetReqs_ne_even {k : ℕ} (hk : 3 ≤ k) (hev : k % 2 ≠ 1) {ψ : CNF ℕ}
    {r : ℕ × ℕ × ℕ} (hr : r ∈ gadgetReqs k ψ) :
    r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2 := by
  simp only [gadgetReqs, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨x, _, rfl⟩ | ⟨j, _, rfl⟩ <;>
  · simp only [varTailHead, varTailSecond, clTailHead, clTailSecond,
      vVarSrc, vVarTail, vVarTgt, vClSrc, vClTail, vClTgt]
    split_ifs <;> omega

private theorem gadgetReqs_find?_odd {k : ℕ} (hk : 3 ≤ k) {ψ : CNF ℕ} {r : ℕ × ℕ × ℕ}
    (hr : r ∈ gadgetReqs k ψ) {w : ℕ} (hw : r.1 = w ∨ r.2.2 = w) :
    (gadgetReqs k ψ).find? (fun r' ↦ decide (r'.1 = w) || decide (r'.2.2 = w)) = some r := by
  cases hf : (gadgetReqs k ψ).find? (fun r' ↦ decide (r'.1 = w) || decide (r'.2.2 = w)) with
  | none =>
    exfalso; have hbad := List.find?_eq_none.mp hf r hr; rcases hw with rfl | rfl <;> simp at hbad
  | some r' =>
    have hr' := List.mem_of_find?_eq_some hf; have hp' := List.find?_some hf
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hp'
    congr 1; apply gadgetReqs_disjoint hk hr' hr
    rcases hp' with rfl | rfl <;> rcases hw with h | h <;> simp [h]

private theorem gadgetReqs_find?_even {k : ℕ} (hk : 3 ≤ k) {ψ : CNF ℕ} {r : ℕ × ℕ × ℕ}
    (hr : r ∈ gadgetReqs k ψ) {w : ℕ} (hw : r.1 = w ∨ r.2.1 = w ∨ r.2.2 = w) :
    (gadgetReqs k ψ).find?
      (fun r' ↦ decide (r'.1 = w) || decide (r'.2.1 = w) || decide (r'.2.2 = w)) = some r := by
  cases hf : (gadgetReqs k ψ).find?
      (fun r' ↦ decide (r'.1 = w) || decide (r'.2.1 = w) || decide (r'.2.2 = w)) with
  | none =>
    exfalso; have hbad := List.find?_eq_none.mp hf r hr
    rcases hw with rfl | rfl | rfl <;> simp at hbad
  | some r' =>
    have hr' := List.mem_of_find?_eq_some hf; have hp' := List.find?_some hf
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hp'
    congr 1; apply gadgetReqs_disjoint hk hr' hr
    rcases hp' with (rfl | rfl) | rfl <;> rcases hw with h | h | h <;> simp [h]

/-- Action of `targetPermFun` on `r.1` for `r ∈ gadgetReqs k ψ` (both parities of `k`). -/
theorem targetPermFun_req_fst {k : ℕ} (hk : 3 ≤ k) {ψ : CNF ℕ} {r : ℕ × ℕ × ℕ}
    (hr : r ∈ gadgetReqs k ψ) : targetPermFun k ψ r.1 = r.2.2 := by
  unfold targetPermFun; dsimp only; split_ifs with hodd
  · simp [gadgetReqs_find?_odd hk hr (Or.inl rfl)]
  · simp [gadgetReqs_find?_even hk hr (Or.inl rfl)]

/-- Action of `targetPermFun` on `r.2.2` when `k` is odd. -/
theorem targetPermFun_odd_trd {k : ℕ} (hk : 3 ≤ k) (hodd : k % 2 = 1) {ψ : CNF ℕ}
    {r : ℕ × ℕ × ℕ} (hr : r ∈ gadgetReqs k ψ) : targetPermFun k ψ r.2.2 = r.1 := by
  unfold targetPermFun
  simp [hodd, gadgetReqs_find?_odd hk hr (Or.inr rfl), gadgetReqs_ne_odd hr]

/-- Action of `targetPermFun` on `r.2.1` when `k` is even. -/
theorem targetPermFun_even_snd {k : ℕ} (hk : 3 ≤ k) (hev : k % 2 ≠ 1) {ψ : CNF ℕ}
    {r : ℕ × ℕ × ℕ} (hr : r ∈ gadgetReqs k ψ) : targetPermFun k ψ r.2.1 = r.1 := by
  have ⟨h12, _, h23⟩ := gadgetReqs_ne_even hk hev hr
  unfold targetPermFun
  simp [hev, gadgetReqs_find?_even hk hr (Or.inr (Or.inl rfl)), h12, h23.symm]

/-- Action of `targetPermFun` on `r.2.2` when `k` is even. -/
theorem targetPermFun_even_trd {k : ℕ} (hk : 3 ≤ k) (hev : k % 2 ≠ 1) {ψ : CNF ℕ}
    {r : ℕ × ℕ × ℕ} (hr : r ∈ gadgetReqs k ψ) : targetPermFun k ψ r.2.2 = r.2.1 := by
  have ⟨_, h13, _⟩ := gadgetReqs_ne_even hk hev hr
  unfold targetPermFun
  simp [hev, gadgetReqs_find?_even hk hr (Or.inr (Or.inr rfl)), h13]

/-- `targetPermFun` fixes vertices outside all odd-`k` request endpoints. -/
theorem targetPermFun_odd_fixed {k : ℕ} (hodd : k % 2 = 1) {ψ : CNF ℕ} {v : ℕ}
    (hv : ∀ r ∈ gadgetReqs k ψ, r.1 ≠ v ∧ r.2.2 ≠ v) : targetPermFun k ψ v = v := by
  unfold targetPermFun; simp only [hodd, ite_true]
  have hnone : (gadgetReqs k ψ).find?
      (fun r ↦ decide (r.1 = v) || decide (r.2.2 = v)) = none :=
    List.find?_eq_none.mpr fun r hr ↦ by have := hv r hr; simp [this.1, this.2]
  simp [hnone]

/-- `targetPermFun` fixes vertices outside all even-`k` request triples. -/
theorem targetPermFun_even_fixed {k : ℕ} (hev : k % 2 ≠ 1) {ψ : CNF ℕ} {v : ℕ}
    (hv : ∀ r ∈ gadgetReqs k ψ, r.1 ≠ v ∧ r.2.1 ≠ v ∧ r.2.2 ≠ v) :
    targetPermFun k ψ v = v := by
  unfold targetPermFun; simp only [hev, ite_false]
  have hnone : (gadgetReqs k ψ).find?
      (fun r ↦ decide (r.1 = v) || decide (r.2.1 = v) || decide (r.2.2 = v)) = none :=
    List.find?_eq_none.mpr fun r hr ↦ by have := hv r hr; simp [this.1, this.2.1, this.2.2]
  simp [hnone]

/-- `targetPermFun k ψ` is a valid permutation of `gadgetVerts k ψ`. -/
theorem gadgetInstance_isPermOf {k : ℕ} (hk : 3 ≤ k) (ψ : CNF ℕ) :
    IsPermOf (gadgetInstance k ψ).graph (gadgetInstance k ψ).perm := by
  have hnd_v : (gadgetVerts k ψ).Nodup := nodup_gadgetVerts hk ψ
  have hreq_mem : ∀ r ∈ gadgetReqs k ψ,
      r.1 ∈ gadgetVerts k ψ ∧ r.2.1 ∈ gadgetVerts k ψ ∧ r.2.2 ∈ gadgetVerts k ψ := by
    intro r hr
    have hct_sub : ∀ u ∈ coreTailVerts k ψ, u ∈ gadgetVerts k ψ :=
      fun u hu ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hu)
    simp only [gadgetReqs, List.mem_append, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨x, hx, rfl⟩ | ⟨j, hj, rfl⟩
    · refine ⟨hct_sub _ ?_, hct_sub _ ?_, hct_sub _ ?_⟩
      · unfold varTailHead; split_ifs with hk3
        · exact List.mem_append_left _
            (List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hx, by simp⟩))
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨x, hx, List.mem_map.mpr ⟨k - 4, List.mem_range.mpr (by omega), by congr 1; omega⟩⟩))
      · unfold varTailSecond; split_ifs with hk4
        · exact List.mem_append_left _
            (List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hx, by simp⟩))
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨x, hx, List.mem_map.mpr ⟨k - 5, List.mem_range.mpr (by omega), by congr 1; omega⟩⟩))
      · exact List.mem_append_left _
          (List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hx, by simp⟩))
    · refine ⟨hct_sub _ ?_, hct_sub _ ?_, hct_sub _ ?_⟩
      · unfold clTailHead; split_ifs with hk3
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨j, List.mem_range.mpr hj, by simp⟩))
        · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨j, List.mem_range.mpr hj,
              List.mem_map.mpr ⟨k - 4, List.mem_range.mpr (by omega), by congr 1; omega⟩⟩))
      · unfold clTailSecond; split_ifs with hk4
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨j, List.mem_range.mpr hj, by simp⟩))
        · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨j, List.mem_range.mpr hj,
              List.mem_map.mpr ⟨k - 5, List.mem_range.mpr (by omega), by congr 1; omega⟩⟩))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨j, List.mem_range.mpr hj, by simp⟩))
  have hpres : ∀ v, v ∈ gadgetVerts k ψ → targetPermFun k ψ v ∈ gadgetVerts k ψ := by
    intro v hv
    by_cases hodd : k % 2 = 1
    · by_cases hex : ∃ r ∈ gadgetReqs k ψ, r.1 = v ∨ r.2.2 = v
      · rcases hex with ⟨r, hr, rfl | rfl⟩
        · rw [targetPermFun_req_fst hk hr]; exact (hreq_mem r hr).2.2
        · rw [targetPermFun_odd_trd hk hodd hr]; exact (hreq_mem r hr).1
      · push Not at hex; rw [targetPermFun_odd_fixed hodd hex]; exact hv
    · by_cases hex : ∃ r ∈ gadgetReqs k ψ, r.1 = v ∨ r.2.1 = v ∨ r.2.2 = v
      · rcases hex with ⟨r, hr, rfl | rfl | rfl⟩
        · rw [targetPermFun_req_fst hk hr]; exact (hreq_mem r hr).2.2
        · rw [targetPermFun_even_snd hk hodd hr]; exact (hreq_mem r hr).1
        · rw [targetPermFun_even_trd hk hodd hr]; exact (hreq_mem r hr).2.1
      · push Not at hex
        rw [targetPermFun_even_fixed hodd fun r hr ↦
          ⟨(hex r hr).1, (hex r hr).2.1, (hex r hr).2.2⟩]
        exact hv
  have hbij : Function.Injective (targetPermFun k ψ) ∧
      ∀ v ∈ gadgetVerts k ψ, ∃ u ∈ gadgetVerts k ψ, targetPermFun k ψ u = v := by
    by_cases hodd : k % 2 = 1
    · have hinv : Function.Involutive (targetPermFun k ψ) := fun v ↦ by
        by_cases hex : ∃ r ∈ gadgetReqs k ψ, r.1 = v ∨ r.2.2 = v
        · rcases hex with ⟨r, hr, rfl | rfl⟩
          · rw [targetPermFun_req_fst hk hr, targetPermFun_odd_trd hk hodd hr]
          · rw [targetPermFun_odd_trd hk hodd hr, targetPermFun_req_fst hk hr]
        · push Not at hex; rw [targetPermFun_odd_fixed hodd hex, targetPermFun_odd_fixed hodd hex]
      exact ⟨hinv.injective, fun v hv ↦ ⟨targetPermFun k ψ v, hpres v hv, hinv v⟩⟩
    · have hcube : ∀ v, targetPermFun k ψ (targetPermFun k ψ (targetPermFun k ψ v)) = v := by
        intro v
        by_cases hex : ∃ r ∈ gadgetReqs k ψ, r.1 = v ∨ r.2.1 = v ∨ r.2.2 = v
        · rcases hex with ⟨r, hr, rfl | rfl | rfl⟩
          · rw [targetPermFun_req_fst hk hr, targetPermFun_even_trd hk hodd hr,
              targetPermFun_even_snd hk hodd hr]
          · rw [targetPermFun_even_snd hk hodd hr, targetPermFun_req_fst hk hr,
              targetPermFun_even_trd hk hodd hr]
          · rw [targetPermFun_even_trd hk hodd hr, targetPermFun_even_snd hk hodd hr,
              targetPermFun_req_fst hk hr]
        · push Not at hex
          have hfix := targetPermFun_even_fixed hodd fun r hr ↦
            ⟨(hex r hr).1, (hex r hr).2.1, (hex r hr).2.2⟩
          rw [hfix, hfix, hfix]
      exact ⟨fun a b h ↦ by
          have := congrArg (fun x ↦ targetPermFun k ψ (targetPermFun k ψ x)) h
          simpa only [hcube] using this,
        fun v hv ↦ ⟨targetPermFun k ψ (targetPermFun k ψ v), hpres _ (hpres v hv), hcube v⟩⟩
  rw [isPermOf_iff]
  refine ⟨hnd_v.map hbij.1, fun v ↦ ?_⟩
  change v ∈ (gadgetVerts k ψ).map (targetPermFun k ψ) ↔ v ∈ gadgetVerts k ψ
  exact ⟨fun hv ↦ by rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact hpres u hu,
    fun hv ↦ by rcases hbij.2 v hv with ⟨u, hu, rfl⟩; exact List.mem_map.mpr ⟨u, hu, rfl⟩⟩

/-! ### Anchor-Distance and Layer-Height Potential Functions -/

/-- Distance-to-anchor potential: `0` at `vAnchor`, `k + 1 - step` on `vBridge`, `k + 1` on
all core and tail vertices. -/
@[expose] def distAnchor (k v : ℕ) : ℕ :=
  if v = 0 then 0
  else if v % 10 = 9 then k + 1 - ((v / 10) % (k + 1))
  else k + 1

/-- Layer height on core/tail vertices: `0` at tail head, ..., `k - 3` on `L₀`, `k - 2` on `L₁`,
`k - 1` on `L₂`, `k` on `L₃`. -/
@[expose] def coreHeight (k v : ℕ) : ℕ :=
  let d := k - 3
  match v % 10 with
  | 1 | 3 => d
  | 2 | 4 => d + 3
  | 5 | 6 => d + 1 + ((v / 10) % 2)
  | 7 | 8 => d - ((v / 10) % k)
  | _ => 0

/-- Full layer-height potential extending `coreHeight` constantly along every bridge. -/
@[expose] def layerHeight (k v : ℕ) : ℕ :=
  if v % 10 = 9 then coreHeight k ((v / 10) / (k + 1))
  else coreHeight k v

/-- `distAnchor` vanishes at `vAnchor`. -/
theorem distAnchor_vAnchor (k : ℕ) : distAnchor k vAnchor = 0 := by
  simp [distAnchor, vAnchor]

/-- `distAnchor` equals `k + 1` on every vertex with residue mod 10 in `{1, ..., 8}`. -/
theorem distAnchor_of_mod10_in {k v : ℕ} (h1 : 1 ≤ v % 10) (h8 : v % 10 ≤ 8) :
    distAnchor k v = k + 1 := by
  unfold distAnchor; simp [show v ≠ 0 by omega, show v % 10 ≠ 9 by omega]

/-- `distAnchor` along bridge vertex `vBridge k u s` for `s ≤ k`. -/
theorem distAnchor_vBridge {k u s : ℕ} (hsk : s ≤ k) :
    distAnchor k (vBridge k u s) = k + 1 - s := by
  unfold distAnchor vBridge
  have h9 : (9 + 10 * ((k + 1) * u + s)) % 10 = 9 := by omega
  have hdiv : (9 + 10 * ((k + 1) * u + s)) / 10 = (k + 1) * u + s := by omega
  have hmod : ((k + 1) * u + s) % (k + 1) = s := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp [h9, hdiv, hmod]

/-- `layerHeight` agrees with `coreHeight` off bridge vertices. -/
theorem layerHeight_of_mod10_ne_nine {k v : ℕ} (h : v % 10 ≠ 9) :
    layerHeight k v = coreHeight k v := by
  simp [layerHeight, h]

/-- `layerHeight` is constant along each anchor bridge. -/
theorem layerHeight_vBridge {k u s : ℕ} (hsk : s ≤ k) :
    layerHeight k (vBridge k u s) = coreHeight k u := by
  unfold layerHeight vBridge
  have h9 : (9 + 10 * ((k + 1) * u + s)) % 10 = 9 := by omega
  have hdiv1 : (9 + 10 * ((k + 1) * u + s)) / 10 = (k + 1) * u + s := by omega
  have hdiv2 : ((k + 1) * u + s) / (k + 1) = u := by
    rw [Nat.mul_add_div (by omega : 0 < k + 1), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  simp [h9, hdiv1, hdiv2]

/-- `layerHeight` on literal slot vertices `vLit x b s` (`s < 2`). -/
theorem layerHeight_vLit {k x s : ℕ} {b : Bool} (hs : s < 2) :
    layerHeight k (vLit x b s) = k - 3 + 1 + s := by
  unfold layerHeight coreHeight vLit
  have hmod : (5 + 10 * (4 * x + 2 * b.toNat + s)) % 10 = 5 := by omega
  have hdiv : (5 + 10 * (4 * x + 2 * b.toNat + s)) / 10 = 4 * x + 2 * b.toNat + s := by omega
  have hm2 : (4 * x + 2 * b.toNat + s) % 2 = s := by omega
  simp [hmod, hdiv, hm2]

/-- `layerHeight` on private clause midpoints `vClMid l j idx` (`l < 2`). -/
theorem layerHeight_vClMid {k l j idx : ℕ} (hl : l < 2) :
    layerHeight k (vClMid l j idx) = k - 3 + 1 + l := by
  unfold layerHeight coreHeight vClMid
  have hmod : (6 + 10 * (6 * j + 2 * idx + l)) % 10 = 6 := by omega
  have hdiv : (6 + 10 * (6 * j + 2 * idx + l)) / 10 = 6 * j + 2 * idx + l := by omega
  have hm2 : (6 * j + 2 * idx + l) % 2 = l := by omega
  simp [hmod, hdiv, hm2]

/-- `layerHeight` on variable tail vertices `vVarTail k x s` (`s < k`). -/
theorem layerHeight_vVarTail {k x s : ℕ} (hs : s < k) :
    layerHeight k (vVarTail k x s) = (k - 3) - s := by
  unfold layerHeight coreHeight vVarTail
  have hmod : (7 + 10 * (k * x + s)) % 10 = 7 := by omega
  have hdiv : (7 + 10 * (k * x + s)) / 10 = k * x + s := by omega
  have hmk : (k * x + s) % k = s := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  simp [hmod, hdiv, hmk]

/-- `layerHeight` on clause tail vertices `vClTail k j s` (`s < k`). -/
theorem layerHeight_vClTail {k j s : ℕ} (hs : s < k) :
    layerHeight k (vClTail k j s) = (k - 3) - s := by
  unfold layerHeight coreHeight vClTail
  have hmod : (8 + 10 * (k * j + s)) % 10 = 8 := by omega
  have hdiv : (8 + 10 * (k * j + s)) / 10 = k * j + s := by omega
  have hmk : (k * j + s) % k = s := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  simp [hmod, hdiv, hmk]

/-- `layerHeight` on variable sources `vVarSrc x`. -/
theorem layerHeight_vVarSrc (k x : ℕ) : layerHeight k (vVarSrc x) = k - 3 := by
  unfold layerHeight coreHeight vVarSrc; simp [show (1 + 10 * x) % 10 = 1 by omega]

/-- `layerHeight` on variable targets `vVarTgt x`. -/
theorem layerHeight_vVarTgt (k x : ℕ) : layerHeight k (vVarTgt x) = k - 3 + 3 := by
  unfold layerHeight coreHeight vVarTgt; simp [show (2 + 10 * x) % 10 = 2 by omega]

/-- `layerHeight` on clause sources `vClSrc j`. -/
theorem layerHeight_vClSrc (k j : ℕ) : layerHeight k (vClSrc j) = k - 3 := by
  unfold layerHeight coreHeight vClSrc; simp [show (3 + 10 * j) % 10 = 3 by omega]

/-- `layerHeight` on clause targets `vClTgt j`. -/
theorem layerHeight_vClTgt (k j : ℕ) : layerHeight k (vClTgt j) = k - 3 + 3 := by
  unfold layerHeight coreHeight vClTgt; simp [show (4 + 10 * j) % 10 = 4 by omega]

end Papers.arxiv_2402_02403
