module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksey Bolotnikov, Anwar Irmatov, "On the
   matching arrangement of a graph, improper weight function problem and its application",
   arXiv:2411.19351, https://arxiv.org/abs/2411.19351. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19351.Defs
public import Papers.arxiv_2411_19351.MatchingPolytope
public import Papers.arxiv_2411_19351.ImproperWeightInNP
public import Papers.arxiv_2411_19351.ChainReduction
public import PaperLib.Computability.Complexity.ThreeSAT
public import PaperLib.Computability.Complexity.CookLevin.Reduction

import PaperLib.Computability.Complexity.GraphMetric
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP-Completeness of the Improper Weight Function Problem and `q = p^k` Formula (`§3`)

Formalizes the remainder of Section 3 of Bolotnikov and Irmatov, *"On the matching arrangement of a
graph, improper weight function problem and its application"* (`arXiv:2411.19351`):

- **Literal-TeX reduction counterexample (`Case-1 Erratum #1`)**: `literalPaperReduction` and
  `literalPaperReduction_satWitness_notMem` showing that placing `-1` on `(Q_j, R_{j,r})` yields
  a non-member for every prime `p ≥ 3` on `satWitnessThreeSAT`.
- **Repaired 3-SAT reduction & NP-completeness (`§3`, Thm. 1 part 2)**:
  `reducedThreeSATToImproperWeight`, `reducedThreeSATToImproperWeight_iff`,
  `computableInPolyTime_reducedThreeSATToImproperWeight`,
  `polyTimeManyOneReducible_threeSAT_to_improperWeight`, `improperWeightLanguage_isNPHard`, and
  `improperWeightLanguage_isNPComplete` (combining with `improperWeightLanguage_inNP` from
  `Papers.arxiv_2411_19351.ImproperWeightInNP`, chain reduction machinery from
  `Papers.arxiv_2411_19351.ChainReduction`, and matching-polytope edge equivalence from
  `Papers.arxiv_2411_19351.MatchingPolytope`).
- **Characteristic polynomial at prime powers (`§3`, Prop. 3)**:
  `charPolySet_matchingArrangement_eval_prime_pow_uniform` and
  `charPolySet_matchingArrangement_eval_prime_pow` for arbitrary `k : ℕ` (`k = 0` and `k ≥ 1`).

## Source correspondence

`bolotnikov_irmatov.tex` (`arXiv:2411.19351`, `§3`, Theorem 1
and Proposition 3, lines 606--874; Figures 4--6 `graph_b.eps.png`, `graph_d.eps.png`,
`graph_problem_new.eps.png`).

## Formalization Notes

- **Case-1 Erratum #1 (`bolotnikov_irmatov.tex:707-725`)**: placing `-1` on `(Q_j, R_{j,r})` at
  even edge index puts it at an odd zero-based step of the length-`2(n+m)` path, giving `+2`
  instead of `0` modulo `p ≥ 3`. Proved false literally (`literalPaperReduction_satWitness_notMem`)
  and repaired in `reducedThreeSATToImproperWeight` by placing `-1` on `(P_j, R_{j,r})` and
  appending variable-covering tautology clauses.
-/

public section

namespace Papers.arxiv_2411_19351

open Computability HyperplaneArrangement SimpleGraph

/-! ### 1. Case-1 Erratum #1: Literal-TeX Reduction Disproof -/

section Erratum1

/-- Literal formalization of the reduction from `bolotnikov_irmatov.tex:647-726` placing `-1` on
`(Q_j, R_{j,r})` (`useQ = true`). Proved non-preserving on `satWitnessThreeSAT` in
`literalPaperReduction_satWitness_notMem` (`Case-1 Erratum #1`). -/
def literalPaperReduction (p : ℕ) (hp : p.Prime) (Φ : ThreeSATInstance)
    (hnm : 0 < Φ.numVars ∨ 0 < Φ.clauses.length) : ImproperWeightInstance :=
  chainReductionInstance Φ.clauses true p hp hnm

lemma satWitness_numVars_pos : 0 < satWitnessThreeSAT.numVars := by decide

/-- **Case-1 Erratum #1 (`bolotnikov_irmatov.tex:707-725`)**: on the satisfiable 3-SAT witness
`satWitnessThreeSAT`, the literal paper reduction fails to lie in `improperWeightLanguage` for
every prime `p ≥ 3`. -/
theorem literalPaperReduction_satWitness_notMem (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    literalPaperReduction p hp satWitnessThreeSAT (Or.inl satWitness_numVars_pos) ∉
      improperWeightLanguage := by
  let _ : Fact p.Prime := ⟨hp⟩; rw [mem_improperWeightLanguage_iff, isImproperWeightFn_iff]
  rintro ⟨es, hes, h0⟩
  have hcover : ∀ i : Fin satWitnessThreeSAT.numVars,
      ∃ (j : ℕ) (_hj : j < satWitnessThreeSAT.clauses.length) (slot : Fin 3),
        clauseLitAt satWitnessThreeSAT.clauses j slot.1 = (i.1, true) ∨
        clauseLitAt satWitnessThreeSAT.clauses j slot.1 = (i.1, false) := fun i ↦ by
    fin_cases i; exact ⟨0, by decide, 0, Or.inl rfl⟩
  rw [isMatchingSequence_iff] at hes
  rcases hes with ⟨u, v, P, hP, hnil, heq⟩ | ⟨u, C, hC, hEven, heq⟩
  · obtain rfl : es = P.edgeSeq :=
      List.map_injective_iff.mpr Subtype.val_injective (heq.trans P.map_val_edgeSeq.symm)
    obtain ⟨P₀, hP₀, _, hP₀_alt⟩ := path_endpoints_forced satWitnessThreeSAT.clauses true p hp
      (Or.inl satWitness_numVars_pos) P hP hnil h0
    obtain ⟨hLen, hEvenP, hOddP⟩ := path_block_structure P₀ hP₀
    have hnv : satWitnessThreeSAT.numVars = 1 := rfl
    have hcl : satWitnessThreeSAT.clauses.length = 1 := rfl
    have hbd := hOddP 1 (by rw [hcl]; decide)
    have hbc1 : blockCut satWitnessThreeSAT.numVars 1 = 3 := by
      rw [blockCut_of_ge (by decide : satWitnessThreeSAT.numVars ≤ 1), hnv]
    have hbc2 : blockCut satWitnessThreeSAT.numVars (1 + 1) = 11 := by
      rw [blockCut_of_ge (by decide : satWitnessThreeSAT.numVars ≤ 1 + 1), hnv]
    rw [hbc1, hbc2] at hbd
    change 3 < (P₀.getVert 3).1 ∧ (P₀.getVert 3).1 < 11 at hbd
    let r₀ : Fin 7 := ⟨(P₀.getVert 3).1 - 4, by omega⟩
    obtain ⟨slot, hslot⟩ := exists_slotMatchesR r₀
    let coord : Fin (3 * satWitnessThreeSAT.numVars + 11 * satWitnessThreeSAT.clauses.length - 1) :=
      ⟨3 * satWitnessThreeSAT.numVars + 8 * satWitnessThreeSAT.clauses.length - 1 +
        (3 * 0 + slot.1), by rw [hcl, hnv]; omega⟩
    have h0c := congrFun hP₀_alt coord
    rw [chainEdgeWeight_clause_coord_sum satWitnessThreeSAT.clauses true p hp
      (Or.inl satWitness_numVars_pos) hLen hEvenP hOddP (j := 0) (by decide) slot
      (coord := coord) rfl,
      show clauseLitAt satWitnessThreeSAT.clauses 0 slot.1 = (0, true) by fin_cases slot <;> rfl,
      show (P₀.getVert (2 * satWitnessThreeSAT.numVars + 2 * 0 + 1)).1 -
        (3 * satWitnessThreeSAT.numVars + 8 * 0 + 1) = r₀.1 from rfl, hslot] at h0c
    simp only [chainReductionInstance_prime, ↓reduceIte, mul_zero] at h0c; split_ifs at h0c
    · change (1 : ZMod p) + (1 : ZMod p) = (0 : ZMod p) at h0c; rw [one_add_one_eq_two] at h0c
      exact absurd (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp
        (by exact_mod_cast h0c))) (by omega)
    · change (0 : ZMod p) + (1 : ZMod p) = (0 : ZMod p) at h0c; simp at h0c
  · obtain rfl : es = C.edgeSeq :=
      List.map_injective_iff.mpr Subtype.val_injective (heq.trans C.map_val_edgeSeq.symm)
    exact cycle_not_altZero satWitnessThreeSAT.clauses true p hp
      (Or.inl satWitness_numVars_pos) hcover C hC hEven h0

/-- Joint counterexample witness for `Case-1 Erratum #1`: `satWitnessThreeSAT` is satisfiable,
yet `literalPaperReduction p hp satWitnessThreeSAT` is outside `improperWeightLanguage` for every
prime `p ≥ 3`. -/
theorem literalPaperReduction_satWitness_counterexample (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    satWitnessThreeSAT ∈ threeSATLanguage ∧
      literalPaperReduction p hp satWitnessThreeSAT (Or.inl satWitness_numVars_pos) ∉
        improperWeightLanguage :=
  ⟨satWitnessThreeSAT_mem, literalPaperReduction_satWitness_notMem p hp hp3⟩

end Erratum1

/-! ### 2. Repaired 3-SAT Reduction, NP-Hardness, and NP-Completeness (`§3`, Theorem 1 part 2) -/

section RepairedReduction

/-- Appended variable-covering tautology clauses `(x_i ∨ x_i ∨ ¬x_i)` ensuring every variable
gadget `Z_i` has nonzero clause-coordinate weight (`bolotnikov_irmatov.tex:740-743`). -/
def tautologyClauses (n : ℕ) : List (ThreeSATClause n) :=
  (List.finRange n).map fun i ↦ ((i, true), (i, true), (i, false))

private lemma length_tautologyClauses (n : ℕ) : (tautologyClauses n).length = n := by
  simp [tautologyClauses]

private lemma clauseLitAt_append_left {n : ℕ} (cs₁ cs₂ : List (ThreeSATClause n)) {j : ℕ}
    (hj : j < cs₁.length) (slot : ℕ) :
    clauseLitAt (cs₁ ++ cs₂) j slot = clauseLitAt cs₁ j slot := by
  simp [clauseLitAt_def, List.getElem?_append_left hj]

private lemma clauseLitAt_append_tautology {n : ℕ} (cs : List (ThreeSATClause n)) {j : ℕ}
    (hj1 : cs.length ≤ j) (hj2 : j < cs.length + n) (slot : ℕ) :
    clauseLitAt (cs ++ tautologyClauses n) j slot = (j - cs.length, decide (slot < 2)) := by
  have hlt : j < (cs ++ tautologyClauses n).length := by simp [length_tautologyClauses, hj2]
  rw [clauseLitAt_of_lt _ hlt slot]
  have hget : (cs ++ tautologyClauses n)[j]'hlt =
      ((⟨j - cs.length, by omega⟩, true), (⟨j - cs.length, by omega⟩, true),
        (⟨j - cs.length, by omega⟩, false)) := by
    rw [List.getElem_append_right (by omega)]; simp [tautologyClauses]
  rw [hget]; rcases slot with _ | _ | slot <;> rfl

private lemma hcover_append_tautology {n : ℕ} (cs : List (ThreeSATClause n)) (i : Fin n) :
    ∃ (j : ℕ) (_hj : j < (cs ++ tautologyClauses n).length) (slot : Fin 3),
      clauseLitAt (cs ++ tautologyClauses n) j slot.1 = (i.1, true) ∨
      clauseLitAt (cs ++ tautologyClauses n) j slot.1 = (i.1, false) :=
  ⟨cs.length + i.1, by simp [length_tautologyClauses, i.2], 0,
    Or.inl (by rw [Fin.val_zero, clauseLitAt_append_tautology cs (by omega) (by omega) 0]; simp)⟩

/-- Repaired polynomial-time Karp reduction from `threeSATLanguage` to `improperWeightLanguage`
(`§3`, Theorem 1 part 2, repairing `Case-1 Erratum #1`): maps empty-clause instances to
`yesWitnessImproperWeight` and nonempty instances `Φ` to the `(3n+8m+1)`-vertex chain graph over
`Φ.clauses ++ tautologyClauses Φ.numVars` with `p = 3` and `-1` on `(P_j, R_{j,r})`. -/
def reducedThreeSATToImproperWeight (Φ : ThreeSATInstance) : ImproperWeightInstance :=
  if h : Φ.clauses.length = 0 then yesWitnessImproperWeight
  else chainReductionInstance (Φ.clauses ++ tautologyClauses Φ.numVars) false 3
    Nat.prime_three (Or.inr (by simp [length_tautologyClauses]; omega))

private def satChoiceR (b0 b1 b2 : Bool) : Fin 7 :=
  if h : b0 || b1 || b2 then
    ⟨(if b0 then 0 else 4) + (if b1 then 0 else 2) + (if b2 then 0 else 1), by
      cases b0 <;> cases b1 <;> cases b2 <;> simp_all⟩
  else 0

private lemma slotMatchesR_satChoiceR (b0 b1 b2 : Bool) (hsat : b0 || b1 || b2 = true) :
    slotMatchesR 0 (satChoiceR b0 b1 b2).1 = b0 ∧
    slotMatchesR 1 (satChoiceR b0 b1 b2).1 = b1 ∧
    slotMatchesR 2 (satChoiceR b0 b1 b2).1 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp_all [satChoiceR, slotMatchesR_def]

private def walkOfVerts {V : Type*} (G : SimpleGraph V) (L : ℕ) (vtx : ℕ → V)
    (hadj : ∀ t < L, G.Adj (vtx t) (vtx (t + 1))) :
    ∀ k ≤ L, G.Walk (vtx (L - k)) (vtx L)
  | 0, _ => .nil
  | k + 1, hk =>
    .cons (by
      have h := hadj (L - (k + 1)) (by omega)
      rwa [show L - (k + 1) + 1 = L - k by omega] at h)
      (walkOfVerts G L vtx hadj k (by omega))

private lemma length_walkOfVerts {V : Type*} (G : SimpleGraph V) (L : ℕ) (vtx : ℕ → V)
    (hadj : ∀ t < L, G.Adj (vtx t) (vtx (t + 1))) :
    ∀ k (hk : k ≤ L), (walkOfVerts G L vtx hadj k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by simp [walkOfVerts, length_walkOfVerts G L vtx hadj k (by omega)]

private lemma getVert_walkOfVerts {V : Type*} (G : SimpleGraph V) (L : ℕ) (vtx : ℕ → V)
    (hadj : ∀ t < L, G.Adj (vtx t) (vtx (t + 1))) :
    ∀ k (hk : k ≤ L) (t : ℕ), t ≤ k →
      (walkOfVerts G L vtx hadj k hk).getVert t = vtx (L - k + t)
  | 0, _, 0, _ => by simp [walkOfVerts]
  | k + 1, _, 0, _ => by simp [walkOfVerts]
  | k + 1, hk, t + 1, ht => by
    rw [walkOfVerts, Walk.getVert_cons_succ,
      getVert_walkOfVerts G L vtx hadj k (by omega) t (by omega),
      show L - k + t = L - (k + 1) + (t + 1) by omega]

/-- **Reduction correctness (`§3`, Theorem 1 part 2)**: `Φ` is satisfiable iff
`reducedThreeSATToImproperWeight Φ` belongs to `improperWeightLanguage`. -/
theorem reducedThreeSATToImproperWeight_iff (Φ : ThreeSATInstance) :
    Φ ∈ threeSATLanguage ↔ reducedThreeSATToImproperWeight Φ ∈ improperWeightLanguage := by
  by_cases h0 : Φ.clauses.length = 0
  · simp only [reducedThreeSATToImproperWeight, h0, ↓reduceDIte]
    refine ⟨fun _ ↦ yesWitnessImproperWeight_mem, fun _ ↦ ⟨fun _ ↦ true, fun c hc ↦ ?_⟩⟩
    cases hcs : Φ.clauses with
    | nil => simp [hcs] at hc
    | cons _ _ => simp [hcs] at h0
  · let n := Φ.numVars; let cs := Φ.clauses ++ tautologyClauses n; let m := cs.length
    have hm_pos : 0 < m := by simp [m, cs, length_tautologyClauses]; omega
    have hnm : 0 < n ∨ 0 < m := Or.inr hm_pos
    simp only [reducedThreeSATToImproperWeight, h0, ↓reduceDIte]
    change Φ ∈ threeSATLanguage ↔
      chainReductionInstance cs false 3 Nat.prime_three hnm ∈ improperWeightLanguage
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    constructor
    · intro hsat
      obtain ⟨τ, hτ⟩ := mem_threeSATLanguage_iff.mp hsat
      let satb (j slot : ℕ) : Bool :=
        let lit := clauseLitAt cs j slot
        if h : lit.1 < n then decide (τ ⟨lit.1, h⟩ = lit.2) else false
      have hsatb_of_eq (j : ℕ) (hj : j < m) (s : ℕ) (v : Fin n) (b : Bool)
          (heq : clauseLitAt cs j s = (v.1, b)) : satb j s = decide (τ v = b) := by
        have hlt : (clauseLitAt cs j s).1 < n := clauseLitAt_fst_lt cs hj s
        have hsatb : satb j s =
            decide (τ ⟨(clauseLitAt cs j s).1, hlt⟩ = (clauseLitAt cs j s).2) := by
          change (if h : (clauseLitAt cs j s).1 < n then
            decide (τ ⟨(clauseLitAt cs j s).1, h⟩ = (clauseLitAt cs j s).2) else false) = _
          simp only [hlt, ↓reduceDIte]
        rw [hsatb]
        have h1 : (⟨(clauseLitAt cs j s).1, hlt⟩ : Fin n) = v := Fin.ext (congrArg Prod.fst heq)
        have h2 : (clauseLitAt cs j s).2 = b := congrArg Prod.snd heq
        rw [h1, h2]
      have hsat_j : ∀ j (hj : j < m), satb j 0 || satb j 1 || satb j 2 = true := fun j hj ↦ by
        by_cases hj0 : j < Φ.clauses.length
        · rcases ThreeSATClause.satisfies_iff.mp (hτ _ (List.getElem_mem hj0)) with h | h | h
          · rw [hsatb_of_eq j hj 0 _ _
              ((clauseLitAt_append_left _ _ hj0 0).trans (clauseLitAt_of_lt _ hj0 0)), h]; simp
          · rw [hsatb_of_eq j hj 1 _ _
              ((clauseLitAt_append_left _ _ hj0 1).trans (clauseLitAt_of_lt _ hj0 1)), h]; simp
          · rw [hsatb_of_eq j hj 2 _ _
              ((clauseLitAt_append_left _ _ hj0 2).trans (clauseLitAt_of_lt _ hj0 2)), h]; simp
        · have hj2 : j < Φ.clauses.length + n := by
            simpa [m, cs, length_tautologyClauses] using hj
          have hlt : j - Φ.clauses.length < n := by omega
          rw [hsatb_of_eq j hj 0 ⟨_, hlt⟩ true
              (clauseLitAt_append_tautology Φ.clauses (by omega) hj2 0),
            hsatb_of_eq j hj 2 ⟨_, hlt⟩ false
              (clauseLitAt_append_tautology Φ.clauses (by omega) hj2 2)]
          cases τ ⟨j - Φ.clauses.length, hlt⟩ <;> simp
      let vtxVal : ℕ → ℕ := fun t ↦
        if t % 2 = 0 then blockCut n (t / 2)
        else if hk : t / 2 < n then 3 * (t / 2) + if τ ⟨t / 2, hk⟩ then 1 else 2
        else 3 * n + 8 * (t / 2 - n) + 1 +
          (satChoiceR (satb (t / 2 - n) 0) (satb (t / 2 - n) 1) (satb (t / 2 - n) 2)).1
      have hvtx_lt : ∀ t ≤ 2 * (n + m), vtxVal t < 3 * n + 8 * m + 1 := fun t ht ↦ by
        dsimp only [vtxVal]
        by_cases he : t % 2 = 0
        · simp only [he, ↓reduceIte]
          have hk : t / 2 ≤ n + m := by omega
          rcases hk.eq_or_lt with h | h
          · rw [h, blockCut_top]; omega
          · have := blockCut_strictMono (n := n) h; rw [blockCut_top] at this; omega
        · simp only [he, ↓reduceIte]
          by_cases hkn : t / 2 < n
          · simp only [hkn, ↓reduceDIte]
            cases τ ⟨t / 2, hkn⟩ <;> simp <;> omega
          · simp only [hkn, ↓reduceDIte]
            have htk : t / 2 < n + m := by omega
            have h7 : (satChoiceR (satb (t / 2 - n) 0) (satb (t / 2 - n) 1)
              (satb (t / 2 - n) 2)).1 < 7 := Fin.isLt _
            have hm_mul : 8 * (t / 2 - n + 1) ≤ 8 * m := Nat.mul_le_mul_left 8 (by omega)
            rw [Nat.mul_add, Nat.mul_one] at hm_mul
            omega
      let vtx : ℕ → Fin (3 * n + 8 * m + 1) := fun t ↦
        if ht : t ≤ 2 * (n + m) then ⟨vtxVal t, hvtx_lt t ht⟩ else ⟨0, Nat.zero_lt_succ _⟩
      have hv0 : vtx (2 * (n + m) - 2 * (n + m)) = ⟨0, Nat.zero_lt_succ _⟩ := by
        apply Fin.ext; rw [Nat.sub_self]; simp [vtx, vtxVal, blockCut_of_le (Nat.zero_le _)]
      have hvL : vtx (2 * (n + m)) = ⟨3 * n + 8 * m, Nat.lt_succ_self _⟩ := by
        apply Fin.ext; simp [vtx, vtxVal, blockCut_top]
      have hadj : ∀ t < 2 * (n + m), (chainGraph n m).Adj (vtx t) (vtx (t + 1)) := fun t ht ↦ by
        rw [chainGraph_adj_iff, chainAdjBool_def]; dsimp only [vtx]
        simp only [show t ≤ 2 * (n + m) by omega, show t + 1 ≤ 2 * (n + m) by omega, ↓reduceDIte,
          vtxVal]
        rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
        · have hk : k < n + m := by omega
          simp only [Nat.mul_mod_right, ↓reduceIte, show (2 * k) / 2 = k by omega,
            show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega, one_ne_zero]
          by_cases hkn : k < n
          · rw [blockCut_of_le hkn.le]; simp only [hkn, ↓reduceDIte]
            cases τ ⟨k, hkn⟩ <;> rw [min_eq_left (by omega), max_eq_right (by omega)] <;>
              simp [show 3 * k < 3 * n by omega, show (3 * k) % 3 = 0 by omega]
          · rw [blockCut_of_ge (Nat.le_of_not_lt hkn)]; simp only [hkn, ↓reduceDIte]
            set r := (satChoiceR (satb (k - n) 0) (satb (k - n) 1) (satb (k - n) 2)).1
            have hr : r < 7 := Fin.isLt _
            rw [min_eq_left (by omega), max_eq_right (by omega)]
            simp only [show ¬ 3 * n + 8 * (k - n) = 3 * n + 8 * (k - n) + 1 + r by omega,
              show ¬ 3 * n + 8 * (k - n) < 3 * n by omega, ↓reduceIte,
              show 3 * n + 8 * (k - n) - 3 * n = 8 * (k - n) by omega, Nat.mul_mod_right,
              Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq]; omega
        · have hk : k < n + m := by omega
          simp only [show (2 * k + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
            show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) % 2 = 0 by omega,
            show (2 * k + 1 + 1) / 2 = k + 1 by omega]
          by_cases hkn : k < n
          · simp only [hkn, ↓reduceDIte]; rw [blockCut_of_le (by omega : k + 1 ≤ n)]
            cases hτv : τ ⟨k, hkn⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
              rw [min_eq_left (by omega), max_eq_right (by omega)]
            · simp [show 3 * k + 2 < 3 * n by omega, show (3 * k + 2) % 3 = 2 by omega]; omega
            · simp [show 3 * k + 1 < 3 * n by omega, show (3 * k + 1) % 3 = 1 by omega]; omega
          · simp only [hkn, ↓reduceDIte]; rw [blockCut_of_ge (by omega : n ≤ k + 1)]
            set r := (satChoiceR (satb (k - n) 0) (satb (k - n) 1) (satb (k - n) 2)).1
            have hr : r < 7 := Fin.isLt _
            rw [min_eq_left (by omega), max_eq_right (by omega)]
            have hrem : (3 * n + 8 * (k - n) + 1 + r - 3 * n) % 8 = 1 + r := by
              rw [show 3 * n + 8 * (k - n) + 1 + r - 3 * n = 8 * (k - n) + (1 + r) by omega,
                Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            simp only [show ¬ 3 * n + 8 * (k - n) + 1 + r = 3 * n + 8 * (k + 1 - n) by omega,
              show ¬ 3 * n + 8 * (k - n) + 1 + r < 3 * n by omega, ↓reduceIte, hrem,
              show ¬ 1 + r = 0 by omega, decide_eq_true_eq]; omega
      let P₀ : (chainGraph n m).Walk ⟨0, Nat.zero_lt_succ _⟩ ⟨3 * n + 8 * m, Nat.lt_succ_self _⟩ :=
        (walkOfVerts (chainGraph n m) (2 * (n + m)) vtx hadj (2 * (n + m)) le_rfl).copy hv0 hvL
      have hLen : P₀.length = 2 * (n + m) :=
        (Walk.length_copy _ hv0 hvL).trans (length_walkOfVerts _ _ _ _ _ _)
      have hGet : ∀ t ≤ 2 * (n + m), P₀.getVert t = vtx t := fun t ht ↦ by
        dsimp only [P₀]
        rw [Walk.getVert_copy, getVert_walkOfVerts _ _ _ _ _ _ t ht, Nat.sub_self, Nat.zero_add]
      have hEvenP : ∀ k ≤ n + m, (P₀.getVert (2 * k)).1 = blockCut n k := fun k hk ↦ by
        rw [hGet (2 * k) (by omega)]; simp [vtx, show 2 * k ≤ 2 * (n + m) by omega, vtxVal]
      have hOddP : ∀ k < n + m, blockCut n k < (P₀.getVert (2 * k + 1)).1 ∧
          (P₀.getVert (2 * k + 1)).1 < blockCut n (k + 1) := fun k hk ↦ by
        rw [hGet (2 * k + 1) (by omega)]
        simp only [vtx, show 2 * k + 1 ≤ 2 * (n + m) by omega, ↓reduceDIte, vtxVal,
          show (2 * k + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
          show (2 * k + 1) / 2 = k by omega]
        by_cases hkn : k < n
        · simp only [hkn, ↓reduceDIte]
          rw [blockCut_of_le hkn.le, blockCut_of_le (by omega : k + 1 ≤ n)]
          cases τ ⟨k, hkn⟩ <;> simp <;> omega
        · simp only [hkn, ↓reduceDIte]
          rw [blockCut_of_ge (Nat.le_of_not_lt hkn), blockCut_of_ge (by omega : n ≤ k + 1)]
          have := (satChoiceR (satb (k - n) 0) (satb (k - n) 1) (satb (k - n) 2)).isLt
          omega
      have hP₀ : P₀.IsPath := by
        rw [Walk.isPath_def]
        refine List.nodup_iff_injective_getElem.mpr fun i j hij ↦ ?_
        have hiL : i.1 ≤ P₀.length := by
          have hi := i.isLt
          simp only [Walk.length_support] at hi
          omega
        have hjL : j.1 ≤ P₀.length := by
          have hj := j.isLt
          simp only [Walk.length_support] at hj
          omega
        dsimp only at hij
        rw [← P₀.getVert_eq_support_getElem hiL, ← P₀.getVert_eq_support_getElem hjL] at hij
        rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
        · exact ((path_struct_strictMono hLen hEvenP hOddP hlt hjL).ne
            (congrArg Fin.val hij)).elim
        · exact Fin.ext heq
        · exact ((path_struct_strictMono hLen hEvenP hOddP hgt hiL).ne'
            (congrArg Fin.val hij)).elim
      have hnil : ¬ P₀.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
      have halt : altEdgeSum (chainReductionInstance cs false 3 Nat.prime_three hnm).edgeWeight
          P₀.edgeSeq = 0 := by
        funext coord
        by_cases hc : coord.1 < 3 * n + 8 * m - 1
        · exact chainEdgeWeight_vertex_coord_zero cs false 3 Nat.prime_three hnm
            hLen hEvenP hOddP coord hc
        · let j := (coord.1 - (3 * n + 8 * m - 1)) / 3
          let slot : Fin 3 := ⟨(coord.1 - (3 * n + 8 * m - 1)) % 3, Nat.mod_lt _ (by decide)⟩
          have hc_lt : coord.1 < 3 * n + 11 * m - 1 := coord.2
          have hj : j < m := by dsimp only [j]; omega
          have hcoord : coord.1 = 3 * n + 8 * m - 1 + (3 * j + slot.1) := by
            dsimp only [j, slot]; omega
          rw [chainEdgeWeight_clause_coord_sum cs false 3 Nat.prime_three hnm hLen hEvenP hOddP
            hj slot (coord := coord) hcoord]
          simp only [chainReductionInstance_prime]
          have hlit_lt : (clauseLitAt cs j slot.1).1 < n := clauseLitAt_fst_lt cs hj slot.1
          have h1 : (P₀.getVert (2 * (clauseLitAt cs j slot.1).1 + 1)).1 =
              3 * (clauseLitAt cs j slot.1).1 +
                if τ ⟨(clauseLitAt cs j slot.1).1, hlit_lt⟩ then 1 else 2 := by
            rw [hGet _ (by omega)]
            simp only [vtx, show 2 * (clauseLitAt cs j slot.1).1 + 1 ≤ 2 * (n + m) by omega,
              ↓reduceDIte, vtxVal,
              show (2 * (clauseLitAt cs j slot.1).1 + 1) % 2 = 1 by omega,
              one_ne_zero, ↓reduceIte,
              show (2 * (clauseLitAt cs j slot.1).1 + 1) / 2 =
                (clauseLitAt cs j slot.1).1 by omega]
            simp only [hlit_lt, ↓reduceDIte]
          have h2 : (P₀.getVert (2 * n + 2 * j + 1)).1 - (3 * n + 8 * j + 1) =
              (satChoiceR (satb j 0) (satb j 1) (satb j 2)).1 := by
            rw [hGet _ (by omega)]
            simp [vtx, show 2 * n + 2 * j + 1 ≤ 2 * (n + m) by omega, vtxVal,
              show (2 * n + 2 * j + 1) % 2 = 1 by omega,
              show (2 * n + 2 * j + 1) / 2 = n + j by omega]
          have hs_eq : slotMatchesR slot.1 ((P₀.getVert (2 * n + 2 * j + 1)).1 -
              (3 * n + 8 * j + 1)) = satb j slot.1 := by
            rw [h2]
            have hsm := slotMatchesR_satChoiceR (satb j 0) (satb j 1) (satb j 2) (hsat_j j hj)
            have hsm' : ∀ s : Fin 3, slotMatchesR s.1
                (satChoiceR (satb j 0) (satb j 1) (satb j 2)).1 = satb j s.1 := fun s ↦ by
              fin_cases s <;> [exact hsm.1; exact hsm.2.1; exact hsm.2.2]
            exact hsm' slot
          rw [h1, hs_eq]
          have hsatb : satb j slot.1 =
              decide (τ ⟨(clauseLitAt cs j slot.1).1, hlit_lt⟩ =
                (clauseLitAt cs j slot.1).2) := by
            change (if h : (clauseLitAt cs j slot.1).1 < n then
              decide (τ ⟨(clauseLitAt cs j slot.1).1, h⟩ = (clauseLitAt cs j slot.1).2)
              else false) = _
            simp only [hlit_lt, ↓reduceDIte]
          rw [hsatb]
          change (if 3 * (clauseLitAt cs j slot.1).1 +
                (if τ ⟨(clauseLitAt cs j slot.1).1, hlit_lt⟩ then 1 else 2) =
                3 * (clauseLitAt cs j slot.1).1 +
                  (if (clauseLitAt cs j slot.1).2 then 1 else 2)
                then (1 : ZMod 3) else 0) +
              (if decide (τ ⟨(clauseLitAt cs j slot.1).1, hlit_lt⟩ =
                  (clauseLitAt cs j slot.1).2) = true then (-1 : ZMod 3) else 0) = 0
          by_cases heq : τ ⟨(clauseLitAt cs j slot.1).1, hlit_lt⟩ = (clauseLitAt cs j slot.1).2
          · simp [heq]
          · have hne_val : (if τ ⟨(clauseLitAt cs j slot.1).1, hlit_lt⟩ then (1 : ℕ) else 2) ≠
                (if (clauseLitAt cs j slot.1).2 then 1 else 2) :=
              (by decide : ∀ b1 b2 : Bool, b1 ≠ b2 →
                (if b1 then (1 : ℕ) else 2) ≠ (if b2 then 1 else 2)) _ _ heq
            have hne_sum : 3 * (clauseLitAt cs j slot.1).1 +
                  (if τ ⟨(clauseLitAt cs j slot.1).1, hlit_lt⟩ then (1 : ℕ) else 2) ≠
                3 * (clauseLitAt cs j slot.1).1 +
                  (if (clauseLitAt cs j slot.1).2 then 1 else 2) :=
              fun h ↦ hne_val (Nat.add_left_cancel h)
            simp only [hne_sum, ↓reduceIte, heq, decide_false, Bool.false_eq_true, add_zero]
      rw [mem_improperWeightLanguage_iff, isImproperWeightFn_iff]
      exact ⟨P₀.edgeSeq, IsMatchingSequence.of_isPath hP₀ hnil, halt⟩
    · intro hmem
      rw [mem_improperWeightLanguage_iff, isImproperWeightFn_iff] at hmem
      obtain ⟨es, hes, halt0⟩ := hmem
      rw [isMatchingSequence_iff] at hes
      rcases hes with ⟨u, v, P, hP, hnil, heq⟩ | ⟨u, C, hC, hEven, heq⟩
      · obtain rfl : es = P.edgeSeq :=
          List.map_injective_iff.mpr Subtype.val_injective (heq.trans P.map_val_edgeSeq.symm)
        obtain ⟨P₀, hP₀, _, hP₀_alt⟩ :=
          path_endpoints_forced cs false 3 Nat.prime_three hnm P hP hnil halt0
        obtain ⟨hLen, hEvenP, hOddP⟩ := path_block_structure P₀ hP₀
        let τ : Fin n → Bool := fun i ↦ decide ((P₀.getVert (2 * i.1 + 1)).1 = 3 * i.1 + 1)
        refine mem_threeSATLanguage_iff.mpr ⟨τ, fun cl hcl ↦ ?_⟩
        obtain ⟨j, hj0, rfl⟩ := List.mem_iff_getElem.mp hcl
        have hj : j < m := by simp [m, cs]; omega
        have hbd := hOddP (n + j) (by omega)
        rw [blockCut_of_ge (Nat.le_add_right n j), blockCut_of_ge (by omega : n ≤ n + j + 1),
          show n + j - n = j by omega, show n + j + 1 - n = j + 1 by omega,
          show 2 * (n + j) + 1 = 2 * n + 2 * j + 1 by ring] at hbd
        let r₀ : Fin 7 := ⟨(P₀.getVert (2 * n + 2 * j + 1)).1 - (3 * n + 8 * j + 1), by omega⟩
        obtain ⟨slot, hslot⟩ := exists_slotMatchesR r₀
        let coord : Fin (3 * n + 11 * m - 1) :=
          ⟨3 * n + 8 * m - 1 + (3 * j + slot.1), by omega⟩
        have h0c := congrFun hP₀_alt coord
        rw [chainEdgeWeight_clause_coord_sum cs false 3 Nat.prime_three hnm hLen hEvenP hOddP
          hj slot (coord := coord) rfl] at h0c
        simp only [chainReductionInstance_prime] at h0c
        change (if (P₀.getVert (2 * (clauseLitAt cs j slot.1).1 + 1)).1 =
            3 * (clauseLitAt cs j slot.1).1 + (if (clauseLitAt cs j slot.1).2 then 1 else 2)
            then (1 : ZMod 3) else 0) + (if slotMatchesR slot.1 r₀.1 then (-1 : ZMod 3) else 0) =
          0 at h0c
        rw [hslot] at h0c
        have hlit_sat : (P₀.getVert (2 * (clauseLitAt cs j slot.1).1 + 1)).1 =
            3 * (clauseLitAt cs j slot.1).1 + (if (clauseLitAt cs j slot.1).2 then 1 else 2) := by
          by_contra hne
          rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)] at h0c
          simp at h0c
        have hlit_lt := clauseLitAt_fst_lt cs hj slot.1
        have hbd_v := hOddP (clauseLitAt cs j slot.1).1 (by omega)
        rw [blockCut_of_le hlit_lt.le,
          blockCut_of_le (by omega : (clauseLitAt cs j slot.1).1 + 1 ≤ n)] at hbd_v
        have hτ_eq : τ ⟨(clauseLitAt cs j slot.1).1, hlit_lt⟩ = (clauseLitAt cs j slot.1).2 := by
          dsimp only [τ]
          cases hpol : (clauseLitAt cs j slot.1).2
          · rw [hpol] at hlit_sat; simp only [Bool.false_eq_true, ↓reduceIte] at hlit_sat
            rw [decide_eq_false_iff_not, hlit_sat]; omega
          · rw [hpol] at hlit_sat; simp only [↓reduceIte] at hlit_sat
            rw [decide_eq_true_eq]; exact hlit_sat
        have hcl_eq := (clauseLitAt_append_left Φ.clauses (tautologyClauses n) hj0 slot.1).trans
          (clauseLitAt_of_lt Φ.clauses hj0 slot.1)
        rw [ThreeSATClause.satisfies_iff]
        fin_cases slot <;> simp only [↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 1 by decide] at hcl_eq <;>
          [exact Or.inl (by
            rwa [show (⟨(clauseLitAt cs j 0).1, hlit_lt⟩ : Fin n) = _ from
              Fin.ext (congrArg Prod.fst hcl_eq), congrArg Prod.snd hcl_eq] at hτ_eq);
           exact Or.inr (Or.inl (by
            rwa [show (⟨(clauseLitAt cs j 1).1, hlit_lt⟩ : Fin n) = _ from
              Fin.ext (congrArg Prod.fst hcl_eq), congrArg Prod.snd hcl_eq] at hτ_eq));
           exact Or.inr (Or.inr (by
            rwa [show (⟨(clauseLitAt cs j 2).1, hlit_lt⟩ : Fin n) = _ from
              Fin.ext (congrArg Prod.fst hcl_eq), congrArg Prod.snd hcl_eq] at hτ_eq))]
      · obtain rfl : es = C.edgeSeq :=
          List.map_injective_iff.mpr Subtype.val_injective (heq.trans C.map_val_edgeSeq.symm)
        exact (cycle_not_altZero cs false 3 Nat.prime_three hnm (hcover_append_tautology Φ.clauses)
          C hC hEven halt0).elim

section PolyCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pmin {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ min (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hf hg).of_eq fun x ↦ by
    by_cases h : f x ≤ g x <;> simp [h, Nat.le_of_not_ge]
private lemma pmax {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ max (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hg hf).of_eq fun x ↦ by
    by_cases h : f x ≤ g x <;> simp [h, Nat.le_of_not_ge]
end PolyCombinators

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_chainGraph (n m : ℕ) :
    SimpleGraph.encodeFinGraph ⟨3 * n + 8 * m + 1, chainGraph n m⟩ =
      let N := 3 * n + 8 * m + 1
      (List.range (N * N)).map fun idx ↦ chainAdjBool n (idx / N) (idx % N) := by
  let N := 3 * n + 8 * m + 1
  refine List.ext_getElem (by simp [SimpleGraph.length_encodeFinGraph]) fun idx h1 _ ↦ ?_
  have h1' : idx < N * N := by simpa [SimpleGraph.length_encodeFinGraph] using h1
  have hN : 0 < N := by dsimp only [N]; omega
  have hi : idx / N < N := (Nat.div_lt_iff_lt_mul hN).mpr (by rw [mul_comm]; exact h1')
  have hj : idx % N < N := Nat.mod_lt _ hN
  have he : (SimpleGraph.encodeFinGraph ⟨N, chainGraph n m⟩)[idx]? =
      some (chainAdjBool n (idx / N) (idx % N)) := by
    classical
    rw [SimpleGraph.encodeFinGraph_def]
    have hidx : (idx / N) * N + idx % N = idx := by rw [mul_comm]; exact Nat.div_add_mod idx N
    conv_lhs => rw [← hidx, getElem?_flatMap_const (m := N) (fun _ ↦ by simp) _ _ _ hj]
    simp only [List.length_finRange, hi, hj, List.getElem?_eq_getElem, Option.bind_some,
      List.getElem?_map, Option.map_some, List.getElem_finRange, Option.some.injEq]
    exact Bool.eq_iff_iff.mpr (by simpa using chainGraph_adj_iff n m ⟨idx / N, hi⟩ ⟨idx % N, hj⟩)
  rw [List.getElem?_eq_getElem (by rw [SimpleGraph.length_encodeFinGraph]; exact h1')] at he
  simpa using (Option.some.inj he)

private lemma computableInPolyTime_chainAdjBool :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p : ℕ × (ℕ × ℕ) ↦ chainAdjBool p.1 p.2.1 p.2.2) := by
  let hn := pfst (ea := unaryUnit) (eb := encodeProdList unaryUnit unaryUnit)
  let huvp := psnd (ea := unaryUnit) (eb := encodeProdList unaryUnit unaryUnit)
  let hu := huvp.comp (pfst (ea := unaryUnit) (eb := unaryUnit))
  let hv := huvp.comp (psnd (ea := unaryUnit) (eb := unaryUnit))
  let hle := ple hu hv
  let hlo := ComputableInPolyTime.ite hle hu hv
  let hhi := ComputableInPolyTime.ite hle hv hu
  let hrem := pmod (psub hlo (pmul (pconst 3) hn)) (pconst 8)
  refine (ComputableInPolyTime.ite (peq hlo hhi) (pconst false)
    (ComputableInPolyTime.ite (plt hlo (pmul (pconst 3) hn))
      (ComputableInPolyTime.ite (peq (pmod hlo (pconst 3)) (pconst 0))
        ((peq hhi (padd hlo (pconst 1))).or (peq hhi (padd hlo (pconst 2))))
        (ComputableInPolyTime.ite (peq (pmod hlo (pconst 3)) (pconst 1))
          (peq hhi (padd hlo (pconst 2))) (peq hhi (padd hlo (pconst 1)))))
      (ComputableInPolyTime.ite (peq hrem (pconst 0))
        ((ple (padd hlo (pconst 1)) hhi).and (ple hhi (padd hlo (pconst 7))))
        (peq hhi (padd hlo (psub (pconst 8) hrem)))))).of_eq fun ⟨n, u, v⟩ ↦ ?_
  rw [chainAdjBool_def]
  dsimp only [hn, huvp, hu, hv, hle, hlo, hhi, hrem]
  by_cases huv : u ≤ v
  · simp [huv, Bool.decide_or, Bool.decide_and]
  · have hvu : v ≤ u := Nat.le_of_not_ge huv
    simp [huv, min_eq_right hvu, max_eq_left hvu, Bool.decide_or, Bool.decide_and]

private lemma computableInPolyTime_slotMatchesR :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p : ℕ × ℕ ↦ slotMatchesR p.1 p.2) :=
  (ComputableInPolyTime.ite (peq (pfst (ea := unaryUnit) (eb := unaryUnit)) (pconst 0))
      (plt (psnd (ea := unaryUnit) (eb := unaryUnit)) (pconst 4))
    (ComputableInPolyTime.ite (peq (pfst (ea := unaryUnit) (eb := unaryUnit)) (pconst 1))
      (peq (pmod (pdiv (psnd (ea := unaryUnit) (eb := unaryUnit)) (pconst 2)) (pconst 2))
        (pconst 0))
      (peq (pmod (psnd (ea := unaryUnit) (eb := unaryUnit)) (pconst 2)) (pconst 0)))).of_eq
    fun ⟨_, _⟩ ↦ by simp [slotMatchesR_def]

private def chainWeightNat (Φ : ThreeSATInstance) (idx : ℕ) : ℕ :=
  let n := Φ.numVars; let m0 := Φ.clauses.length; let m := m0 + n
  let N := 3 * n + 8 * m + 1; let D := 3 * n + 11 * m - 1
  let c := idx % D; let uv := idx / D; let v := uv % N; let u := uv / N
  if !chainAdjBool n u v then 0
  else if c < 3 * n + 8 * m - 1 then
    if u = c + 1 ∨ v = c + 1 then 1 else 0
  else
    let k := c - (3 * n + 8 * m - 1); let j := k / 3; let slot := k % 3
    let litVar := if j < m0 then
        if slot = 0 then clauseLit1Var Φ j else if slot = 1 then clauseLit2Var Φ j
        else clauseLit3Var Φ j
      else j - m0
    let litPol := if j < m0 then
        if slot = 0 then clauseLit1Pol Φ j else if slot = 1 then clauseLit2Pol Φ j
        else clauseLit3Pol Φ j
      else decide (slot < 2)
    let lo := min u v; let hi := max u v
    let isPos := decide (lo = 3 * litVar) && decide (hi = 3 * litVar + if litPol then 1 else 2)
    let isNeg := decide (lo = 3 * n + 8 * j) && decide (lo + 1 ≤ hi) &&
      decide (hi ≤ lo + 7) && slotMatchesR slot (hi - (lo + 1))
    if isPos then 1 else if isNeg then 2 else 0

private lemma computableInPolyTime_chainWeightNat :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBinaryNat
      (fun q : ThreeSATInstance × ℕ ↦ chainWeightNat q.1 q.2) := by
  let hΦ := pfst (ea := encodeThreeSAT) (eb := unaryUnit)
  let hidx := psnd (ea := encodeThreeSAT) (eb := unaryUnit)
  let hn := hΦ.comp computableInPolyTime_numVars_threeSAT
  let hm0 := hΦ.comp computableInPolyTime_numClauses_threeSAT
  let hm := padd hm0 hn
  let hN := padd (padd (pmul (pconst 3) hn) (pmul (pconst 8) hm)) (pconst 1)
  let hD := psub (padd (pmul (pconst 3) hn) (pmul (pconst 11) hm)) (pconst 1)
  let hc := pmod hidx hD; let huv := pdiv hidx hD
  let hv := pmod huv hN; let hu := pdiv huv hN
  let hCut := psub (padd (pmul (pconst 3) hn) (pmul (pconst 8) hm)) (pconst 1)
  let hk := psub hc hCut; let hj := pdiv hk (pconst 3); let hslot := pmod hk (pconst 3)
  let hΦj := hΦ.prodMk hj
  let hlitVar := ComputableInPolyTime.ite (plt hj hm0)
    (ComputableInPolyTime.ite (peq hslot (pconst 0)) (hΦj.comp computableInPolyTime_clauseLit1Var)
      (ComputableInPolyTime.ite (peq hslot (pconst 1)) (hΦj.comp computableInPolyTime_clauseLit2Var)
        (hΦj.comp computableInPolyTime_clauseLit3Var))) (psub hj hm0)
  let hlitPol := ComputableInPolyTime.ite (plt hj hm0)
    (ComputableInPolyTime.ite (peq hslot (pconst 0)) (hΦj.comp computableInPolyTime_clauseLit1Pol)
      (ComputableInPolyTime.ite (peq hslot (pconst 1)) (hΦj.comp computableInPolyTime_clauseLit2Pol)
        (hΦj.comp computableInPolyTime_clauseLit3Pol))) (plt hslot (pconst 2))
  let hlo := pmin hu hv
  let hhi := pmax hu hv
  let hisPos := (peq hlo (pmul (pconst 3) hlitVar)).and
    (peq hhi (padd (pmul (pconst 3) hlitVar)
      (ComputableInPolyTime.ite hlitPol (pconst 1) (pconst 2))))
  let hisNeg := (((peq hlo (padd (pmul (pconst 3) hn) (pmul (pconst 8) hj))).and
    (ple (padd hlo (pconst 1)) hhi)).and (ple hhi (padd hlo (pconst 7)))).and
    ((hslot.prodMk (psub hhi (padd hlo (pconst 1)))).comp computableInPolyTime_slotMatchesR)
  let hadj := (hn.prodMk (hu.prodMk hv)).comp computableInPolyTime_chainAdjBool
  refine (ComputableInPolyTime.ite hadj.not (pconst (eb := encodeBinaryNat) 0)
    (ComputableInPolyTime.ite (plt hc hCut)
      (ComputableInPolyTime.ite ((peq hu (padd hc (pconst 1))).or (peq hv (padd hc (pconst 1))))
        (pconst (eb := encodeBinaryNat) 1) (pconst (eb := encodeBinaryNat) 0))
      (ComputableInPolyTime.ite hisPos (pconst (eb := encodeBinaryNat) 1)
        (ComputableInPolyTime.ite hisNeg (pconst (eb := encodeBinaryNat) 2)
          (pconst (eb := encodeBinaryNat) 0))))).of_eq fun ⟨Φ, idx⟩ ↦ ?_
  dsimp only [chainWeightNat, hΦ, hidx, hn, hm0, hm, hN, hD, hc, huv, hv, hu, hCut, hk, hj,
    hslot, hΦj, hlitVar, hlitPol, hlo, hhi, hisPos, hisNeg, hadj]
  simp only [Function.comp_apply, decide_eq_true_eq, Bool.or_eq_true]

private lemma weightsList_reduced_of_ne_zero {Φ : ThreeSATInstance} (h0 : Φ.clauses.length ≠ 0) :
    (reducedThreeSATToImproperWeight Φ).1.weightsList =
      let n := Φ.numVars; let m := Φ.clauses.length + n
      let N := 3 * n + 8 * m + 1; let D := 3 * n + 11 * m - 1
      (List.range (N * (N * D))).map (chainWeightNat Φ) := by
  let cs := Φ.clauses ++ tautologyClauses Φ.numVars
  have hcs : (Φ.clauses ++ tautologyClauses Φ.numVars).length =
      Φ.clauses.length + Φ.numVars := by simp [length_tautologyClauses]
  simp only [reducedThreeSATToImproperWeight, h0, ↓reduceDIte]
  set I := chainReductionInstance (Φ.clauses ++ tautologyClauses Φ.numVars) false 3
    Nat.prime_three (Or.inr (by simp [length_tautologyClauses]; omega))
  let n := Φ.numVars; let m := Φ.clauses.length + n
  let N := 3 * n + 8 * m + 1; let D := 3 * n + 11 * m - 1
  have hlen : I.1.weightsList.length = N * (N * D) := by
    rw [RawImproperWeightInstance.length_weightsList]
    simp only [I, chainReductionInstance_finGraph, chainReductionInstance_dim, hcs, N, D, m, n]
  refine List.ext_getElem (by rw [List.length_map, List.length_range, hlen])
    fun idx h1 _ ↦ ?_
  rw [hlen] at h1
  have hN : 0 < N := by dsimp only [N]; omega
  have hD : 0 < D := by dsimp only [D, m]; omega
  let c := idx % D; let uv := idx / D; let v := uv % N; let u := uv / N
  have hc : c < D := Nat.mod_lt _ hD
  have huv : uv < N * N := (Nat.div_lt_iff_lt_mul hD).mpr (by
    calc idx < N * (N * D) := h1
      _ = N * N * D := by ring)
  have hv : v < N := Nat.mod_lt _ hN
  have hu : u < N := (Nat.div_lt_iff_lt_mul hN).mpr (by simpa [mul_comm] using huv)
  have hidx_eq : (u * N + v) * D + c = idx := by
    have h1' : u * N + v = uv := by dsimp only [u, v]; rw [mul_comm]; exact Nat.div_add_mod uv N
    rw [h1']; dsimp only [uv, c]; rw [mul_comm]; exact Nat.div_add_mod idx D
  have hget := RawImproperWeightInstance.getD_weightsList I.1
    ⟨u, by simp only [I, chainReductionInstance_finGraph, hcs]; exact hu⟩
    ⟨v, by simp only [I, chainReductionInstance_finGraph, hcs]; exact hv⟩
    ⟨c, by simp only [I, chainReductionInstance_dim, hcs]; exact hc⟩
  have hidx' : idx = (u * I.1.finGraph.1 + v) * I.1.dim + c := by
    simp only [I, chainReductionInstance_finGraph, chainReductionInstance_dim, hcs]
    exact hidx_eq.symm
  have hget_l' : I.1.weightsList[idx]'(by rw [hlen]; exact h1) =
      I.1.weightsList.getD ((u * I.1.finGraph.1 + v) * I.1.dim + c) 0 := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hlen, ← hidx']; exact h1), Option.getD_some]
    congr 1
  simp only [List.getElem_map, List.getElem_range]
  have hrhs : chainWeightNat Φ idx =
      if !chainAdjBool n u v then 0 else if c < 3 * n + 8 * m - 1 then
        if u = c + 1 ∨ v = c + 1 then 1 else 0
      else let k := c - (3 * n + 8 * m - 1); let j := k / 3; let slot := k % 3
        let litVar := if j < Φ.clauses.length then
            if slot = 0 then clauseLit1Var Φ j else if slot = 1 then clauseLit2Var Φ j
            else clauseLit3Var Φ j
          else j - Φ.clauses.length
        let litPol := if j < Φ.clauses.length then
            if slot = 0 then clauseLit1Pol Φ j else if slot = 1 then clauseLit2Pol Φ j
            else clauseLit3Pol Φ j
          else decide (slot < 2)
        let lo := min u v; let hi := max u v
        let isPos := decide (lo = 3 * litVar) &&
          decide (hi = 3 * litVar + if litPol then 1 else 2)
        let isNeg := decide (lo = 3 * n + 8 * j) && decide (lo + 1 ≤ hi) &&
          decide (hi ≤ lo + 7) && slotMatchesR slot (hi - (lo + 1))
        if isPos then 1 else if isNeg then 2 else 0 := rfl
  rw [hget_l', hget, chainReductionInstance_weights_val, chainEdgeWeight_def, hrhs]
  simp only [hcs, Bool.false_eq_true, ↓reduceIte]
  change (if !chainAdjBool n u v then (0 : ZMod 3) else if c < 3 * n + 8 * m - 1 then
      if u = c + 1 ∨ v = c + 1 then 1 else 0
    else let k := c - (3 * n + 8 * m - 1); let j := k / 3; let slot := k % 3
      let lit := clauseLitAt cs j slot; let lo := min u v; let hi := max u v
      let isPos := decide (lo = 3 * lit.1) &&
        decide (hi = 3 * lit.1 + if lit.2 then 1 else 2)
      let isNeg := decide (lo = 3 * n + 8 * j) && decide (lo + 1 ≤ hi) &&
        decide (hi ≤ lo + 7) && slotMatchesR slot (hi - (lo + 1))
      if isPos then 1 else if isNeg then -1 else 0).val = _
  by_cases ha : chainAdjBool n u v = false
  · simp [ha]
  · have hat : chainAdjBool n u v = true := Bool.eq_true_of_not_eq_false ha
    simp only [hat, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hcut : c < 3 * n + 8 * m - 1
    · simp only [hcut, ↓reduceIte]
      by_cases h1v : u = c + 1 ∨ v = c + 1
      · simp only [h1v, ↓reduceIte]; decide
      · simp only [h1v, ↓reduceIte, ZMod.val_zero]
    · simp only [hcut, ↓reduceIte]
      set j := (c - (3 * n + 8 * m - 1)) / 3; set slot := (c - (3 * n + 8 * m - 1)) % 3
      have hk_lt : c - (3 * n + 8 * m - 1) < m * 3 := by dsimp only [D, m] at hc hcut ⊢; omega
      have hj_lt : j < m := (Nat.div_lt_iff_lt_mul (by decide)).mpr hk_lt
      have hlit : clauseLitAt cs j slot =
          (if j < Φ.clauses.length then
              if slot = 0 then clauseLit1Var Φ j else if slot = 1 then clauseLit2Var Φ j
              else clauseLit3Var Φ j
            else j - Φ.clauses.length,
           if j < Φ.clauses.length then
              if slot = 0 then clauseLit1Pol Φ j else if slot = 1 then clauseLit2Pol Φ j
              else clauseLit3Pol Φ j
            else decide (slot < 2)) := by
        by_cases hj0 : j < Φ.clauses.length
        · rw [clauseLitAt_append_left _ _ hj0, clauseLitAt_of_lt _ hj0]
          simp [hj0]; split_ifs <;> rfl
        · rw [clauseLitAt_append_tautology Φ.clauses (Nat.le_of_not_lt hj0) hj_lt]; simp [hj0]
      have hvals : ∀ b1 b2 : Bool,
          (if b1 = true then (1 : ZMod 3) else if b2 = true then -1 else 0).val =
            if b1 = true then 1 else if b2 = true then 2 else 0 := fun b1 b2 ↦ by
        cases b1 <;> cases b2 <;> decide
      rw [hlit]
      exact hvals _ _

/-- Polynomial-time computability of `reducedThreeSATToImproperWeight` under `(encodeThreeSAT,
encodeImproperWeight)`. -/
theorem computableInPolyTime_reducedThreeSATToImproperWeight :
    ComputableInPolyTime encodeThreeSAT encodeImproperWeight reducedThreeSATToImproperWeight := by
  let hn := computableInPolyTime_numVars_threeSAT
  let hm0 := computableInPolyTime_numClauses_threeSAT
  let hm := padd hm0 hn
  let hN := padd (padd (pmul (pconst 3) hn) (pmul (pconst 8) hm)) (pconst 1)
  let hD := psub (padd (pmul (pconst 3) hn) (pmul (pconst 11) hm)) (pconst 1)
  let hEmpty : ComputableInPolyTime encodeThreeSAT encodeBool
      (fun Φ : ThreeSATInstance ↦ decide (Φ.clauses.length = 0)) := peq hm0 (pconst 0)
  have hGraph_bool : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ if Φ.clauses.length = 0 then
          SimpleGraph.encodeFinGraph yesWitnessImproperWeight.1.finGraph
        else let N := 3 * Φ.numVars + 8 * (Φ.clauses.length + Φ.numVars) + 1
          (List.range (N * N)).map fun idx ↦ chainAdjBool Φ.numVars (idx / N) (idx % N)) :=
    (ComputableInPolyTime.ite hEmpty
      (pconst (eb := (id : List Bool → List Bool))
        (SimpleGraph.encodeFinGraph yesWitnessImproperWeight.1.finGraph))
      ((pmul hN hN).build_bool_list
        (((pfst (ea := encodeThreeSAT) (eb := unaryUnit) |>.comp hn).prodMk
          ((pdiv (psnd (ea := encodeThreeSAT) (eb := unaryUnit))
              (pfst (ea := encodeThreeSAT) (eb := unaryUnit) |>.comp hN)).prodMk
            (pmod (psnd (ea := encodeThreeSAT) (eb := unaryUnit))
              (pfst (ea := encodeThreeSAT) (eb := unaryUnit) |>.comp hN)))).comp
          computableInPolyTime_chainAdjBool))).of_eq fun _ ↦ by simp
  have hGraph : ComputableInPolyTime encodeThreeSAT SimpleGraph.encodeFinGraph
      (fun Φ ↦ (reducedThreeSATToImproperWeight Φ).1.finGraph) :=
    hGraph_bool.of_encode_eq fun Φ ↦ by
      by_cases h0 : Φ.clauses.length = 0
      · simp [reducedThreeSATToImproperWeight, h0]
      · simp only [reducedThreeSATToImproperWeight, h0, ↓reduceDIte, ↓reduceIte,
          chainReductionInstance_finGraph]
        have hcs : (Φ.clauses ++ tautologyClauses Φ.numVars).length =
            Φ.clauses.length + Φ.numVars := by simp [length_tautologyClauses]
        rw [encodeFinGraph_chainGraph, hcs]
  have hPrime : ComputableInPolyTime encodeThreeSAT encodeBinaryNat
      (fun Φ ↦ (reducedThreeSATToImproperWeight Φ).1.prime) :=
    (pconst (eb := encodeBinaryNat) 3).of_eq fun Φ ↦ by
      by_cases h0 : Φ.clauses.length = 0 <;>
        simp [reducedThreeSATToImproperWeight, h0]
  have hDim : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ ↦ (reducedThreeSATToImproperWeight Φ).1.dim) :=
    (ComputableInPolyTime.ite hEmpty (pconst 1) hD).of_eq fun Φ ↦ by
      by_cases h0 : Φ.clauses.length = 0 <;>
        simp [reducedThreeSATToImproperWeight, h0, length_tautologyClauses]
  have hWeights : ComputableInPolyTime encodeThreeSAT encodeBinaryNatList
      (fun Φ ↦ (reducedThreeSATToImproperWeight Φ).1.weightsList) :=
    (ComputableInPolyTime.ite hEmpty (pconst yesWitnessImproperWeight.1.weightsList)
      ((pmul hN (pmul hN hD)).build_binaryNatList computableInPolyTime_chainWeightNat)).of_eq
      fun Φ ↦ by
        by_cases h0 : Φ.clauses.length = 0
        · simp [reducedThreeSATToImproperWeight, h0]
        · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact (weightsList_reduced_of_ne_zero h0).symm
  let encTup := encodeProdList SimpleGraph.encodeFinGraph
    (encodeProdList encodeBinaryNat (encodeProdList unaryUnit encodeBinaryNatList))
  have hId : ComputableInPolyTime encTup
      (id : List (Bool ⊕ (Bool ⊕ (Unit ⊕ Bool))) → List (Bool ⊕ (Bool ⊕ (Unit ⊕ Bool)))) encTup :=
    (computableInPolyTime_id _).reencode fun _ ↦ rfl
  exact ((hGraph.prodMk (hPrime.prodMk (hDim.prodMk hWeights))).comp hId).of_encode_eq fun Φ ↦
    encodeImproperWeight_def (reducedThreeSATToImproperWeight Φ)

/-- **Polynomial-time many-one reduction (`§3`, Theorem 1 part 2)**: `threeSATLanguage` reduces
to `improperWeightLanguage` under `(encodeThreeSAT, encodeImproperWeight)`. -/
theorem polyTimeManyOneReducible_threeSAT_to_improperWeight :
    PolyTimeManyOneReducible encodeThreeSAT encodeImproperWeight
      threeSATLanguage improperWeightLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨reducedThreeSATToImproperWeight, computableInPolyTime_reducedThreeSATToImproperWeight,
      reducedThreeSATToImproperWeight_iff⟩

/-- **NP-hardness (`§3`, Theorem 1 part 2)**: `improperWeightLanguage` is `IsNPHard` under
`encodeImproperWeight`. -/
theorem improperWeightLanguage_isNPHard : IsNPHard encodeImproperWeight improperWeightLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_to_improperWeight

/-- **NP-completeness (`§3`, Theorem 1)**: `improperWeightLanguage` is unconditionally
`IsNPComplete` under `encodeImproperWeight`. -/
theorem improperWeightLanguage_isNPComplete :
    IsNPComplete encodeImproperWeight improperWeightLanguage :=
  IsNPComplete.of_threeSAT_reducible improperWeightLanguage_inNP
    polyTimeManyOneReducible_threeSAT_to_improperWeight

end RepairedReduction

/-! ### 3. Characteristic Polynomial at Prime Powers (`§3`, Proposition 3) -/

section Proposition3

/-- **Proposition 3 (`§3`, `bolotnikov_irmatov.tex:839-873`, uniform threshold)**: for any finite
simple graph `G : SimpleGraph V` with edge indexing `edgeIdx : G.edgeSet ≃ Fin n`, there exists a
threshold `P₀ : ℕ` (uniform across all exponents `k : ℕ`) such that for every prime `p ≥ P₀` and
every `k : ℕ`, `(charPolySet (matchingArrangement G edgeIdx)).eval ((p ^ k : ℕ) : ℤ)` equals
`Nat.card {W : G.edgeSet → (Fin k → ZMod p) // G.IsProperWeightFn W}`. -/
theorem charPolySet_matchingArrangement_eval_prime_pow_uniform {V : Type*}
    (G : SimpleGraph V) {n : ℕ} (edgeIdx : G.edgeSet ≃ Fin n) :
    ∃ P₀ : ℕ, ∀ (k p : ℕ) [Fact p.Prime], P₀ ≤ p →
      (charPolySet (matchingArrangement G edgeIdx)).eval ((p ^ k : ℕ) : ℤ) =
        (Nat.card {W : G.edgeSet → (Fin k → ZMod p) // G.IsProperWeightFn W} : ℤ) := by
  classical
  obtain ⟨P₀, hP₀⟩ := exists_charPolySet_eval_eq_natCard_modComplement_of_ringChar_ge.{0}
    (isRationalArrangement_matchingArrangement G edgeIdx)
  refine ⟨P₀, fun k p _ hp ↦ ?_⟩
  by_cases hk : k = 0
  · subst hk; rw [pow_zero, Nat.cast_one]
    by_cases hn : n = 0
    · subst hn; let hempty : IsEmpty G.edgeSet := ⟨fun e ↦ (edgeIdx e).elim0⟩
      have hG : G = ⊥ := by
        ext u v; simp only [SimpleGraph.bot_adj, iff_false]
        intro h; exact IsEmpty.false (⟨s(u, v), h⟩ : G.edgeSet)
      subst hG; rw [charPolySet_matchingArrangement_bot edgeIdx, Polynomial.eval_one]
      have huniq : Unique {W : (⊥ : SimpleGraph V).edgeSet → (Fin 0 → ZMod p) //
          (⊥ : SimpleGraph V).IsProperWeightFn W} :=
        ⟨⟨⟨fun _ i ↦ i.elim0, isProperWeightFn_of_isEmpty _⟩⟩,
         fun ⟨W, _⟩ ↦ Subtype.ext (funext fun e ↦ IsEmpty.elim hempty e)⟩
      rw [Nat.card_unique, Nat.cast_one]
    · obtain ⟨e₀v, he₀⟩ := edgeIdx.symm ⟨0, Nat.pos_of_ne_zero hn⟩
      revert he₀; induction e₀v using Sym2.ind with | _ u v =>
      intro he₀; have hadj : G.Adj u v := G.mem_edgeSet.mp he₀
      let w : G.Walk u v := Walk.cons hadj Walk.nil
      have hes : G.IsMatchingSequence [⟨s(u, v), he₀⟩] := by
        have hw : G.IsMatchingSequence w.edgeSeq :=
          IsMatchingSequence.of_isPath (by simp [w, Walk.isPath_def, hadj.ne]) (by simp [w])
        simpa [w] using hw
      have hne : (matchingArrangement G edgeIdx).Nonempty :=
        ⟨_, (mem_matchingArrangement_iff G edgeIdx).mpr ⟨_, hes, rfl⟩⟩
      rw [eval_one_charPolySet_of_mem_inter _ (matchingArrangement G edgeIdx) rfl hne
        ⟨0, fun _ hH ↦ zero_mem_of_mem_matchingArrangement hH⟩]
      have hemp : IsEmpty {W : G.edgeSet → (Fin 0 → ZMod p) // G.IsProperWeightFn W} :=
        ⟨fun ⟨W, hW⟩ ↦ (isProperWeightFn_iff _ _).mp hW _ hes
          (by rw [altEdgeSum_singleton]; ext i; exact i.elim0)⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
  · let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
    have hch : ringChar (GaloisField p k) = p := ringChar.eq_iff.mpr inferInstance
    have hcard : (Fintype.card (GaloisField p k) : ℤ) = ((p ^ k : ℕ) : ℤ) := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk]
    rw [← hcard, hP₀ (GaloisField p k) (by rwa [hch])]
    let b := Module.finBasisOfFinrankEq (ZMod p) (GaloisField p k) (GaloisField.finrank p hk)
    let φ : GaloisField p k ≃+ (Fin k → ZMod p) := b.equivFun.toAddEquiv
    have heq : ↥(modComplement (GaloisField p k) (matchingArrangement G edgeIdx)) ≃
        {W : G.edgeSet → (Fin k → ZMod p) // G.IsProperWeightFn W} :=
      { toFun := fun ⟨y, hy⟩ ↦ ⟨fun e ↦ φ (y (edgeIdx e)), (IsProperWeightFn.comp_addEquiv φ).mpr
          ((mem_modComplement_matchingArrangement_iff_isProperWeightFn
            (GaloisField p k) G edgeIdx).mp hy)⟩
        invFun := fun ⟨W, hW⟩ ↦ ⟨fun i ↦ φ.symm (W (edgeIdx.symm i)),
          (mem_modComplement_matchingArrangement_iff_isProperWeightFn
            (GaloisField p k) G edgeIdx).mpr (by
            have h1 := (IsProperWeightFn.comp_addEquiv φ.symm).mpr hW
            convert h1 using 1; ext e; simp)⟩
        left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (funext fun i ↦ by simp)
        right_inv := fun ⟨W, _⟩ ↦ Subtype.ext (funext fun e ↦ by simp) }
    rw [Nat.card_congr heq]

/-- **Proposition 3 (`§3`, `bolotnikov_irmatov.tex:839-873`)**: for any finite simple graph
`G : SimpleGraph V` with edge indexing `edgeIdx : G.edgeSet ≃ Fin n` and any `k : ℕ`, for all
sufficiently large primes `p`, evaluating `charPolySet (matchingArrangement G edgeIdx)` at `p ^ k`
equals the number of proper weight functions `W : G.edgeSet → (Fin k → ZMod p)`. -/
theorem charPolySet_matchingArrangement_eval_prime_pow {V : Type*}
    (G : SimpleGraph V) {n : ℕ} (edgeIdx : G.edgeSet ≃ Fin n) (k : ℕ) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
      (charPolySet (matchingArrangement G edgeIdx)).eval ((p ^ k : ℕ) : ℤ) =
        (Nat.card {W : G.edgeSet → (Fin k → ZMod p) // G.IsProperWeightFn W} : ℤ) := by
  obtain ⟨P₀, hP₀⟩ := charPolySet_matchingArrangement_eval_prime_pow_uniform G edgeIdx
  exact ⟨P₀, fun p _ hp ↦ hP₀ k p hp⟩

end Proposition3

end Papers.arxiv_2411_19351
