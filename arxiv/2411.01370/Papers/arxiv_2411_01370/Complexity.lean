module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Siqian Shen, "On the Value of
   Risk-Averse Multistage Stochastic Programming in Capacity Planning", arXiv:2411.01370,
   https://arxiv.org/abs/2411.01370v1, DOI: https://doi.org/10.1287/ijoc.2023.0396. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01370.DeterministicReduction
public import Papers.arxiv_2411_01370.KnapsackReduction

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Computational Complexity of Deterministic and Stochastic Capacity Planning

This module formalizes Theorem 3 of Yu and Shen (`arXiv:2411.01370v1`)
under standard Lean axioms, proving unconditional `Computability.IsNPHard` for the deterministic
capacity planning decision problem (`detCapDecisionLanguage`), the risk-averse multistage
stochastic capacity planning decision problem (`multistageCapDecisionLanguage`), and the
risk-averse two-stage stochastic capacity planning decision problem (`twoStageCapDecisionLanguage`)
over arbitrary rational finite scenario trees.

Following Appendix B, we establish unconditional polynomial-time Karp reductions:
1. Positive-weight nonempty minimum-cost unbounded integer knapsack (`minKnapsackLanguage`, proved
   $\mathrm{NP}$-hard in `Papers.arxiv_2411_01370.KnapsackReduction`) reduces via
   `minKnapsackToDetCap` to single-period (`T = 1, N = 1`) deterministic capacity planning
   (`detCapDecisionLanguage`).
2. Deterministic capacity planning (`detCapDecisionLanguage`) reduces via `detCapToStochCap` to
   both risk-averse multistage and two-stage stochastic capacity planning
   (`multistageCapDecisionLanguage`, `twoStageCapDecisionLanguage`) on the single-scenario chain
   tree with `λ_t = 0`.
3. A genuine branching risk-averse two-stage scenario-tree witness
   (`exists_branching_riskAverse_stochCapDecision_separation`) separates
   `multistageCapDecisionLanguage` from `twoStageCapDecisionLanguage`.

## Main declarations

- `Papers.arxiv_2411_01370.DetCapDecisionInstance`,
  `Papers.arxiv_2411_01370.detCapDecisionLanguage`,
  `Papers.arxiv_2411_01370.mem_detCapDecisionLanguage_iff_detOpt_le`,
  `Papers.arxiv_2411_01370.encodeDetCapDecision`,
  `Papers.arxiv_2411_01370.encodeDetCapDecision_injective`: rational deterministic capacity
  planning decision problem, optimal-value characterization, and injective binary encoding.
- `Papers.arxiv_2411_01370.minKnapsackToDetCap`,
  `Papers.arxiv_2411_01370.minKnapsackToDetCap_mem_iff`,
  `Papers.arxiv_2411_01370.computableInPolyTime_minKnapsackToDetCap`,
  `Papers.arxiv_2411_01370.polyTimeManyOneReducible_minKnapsack_detCap`,
  `Papers.arxiv_2411_01370.isNPHard_detCapDecisionLanguage`: Karp reduction from minimum-cost
  unbounded integer knapsack and $\mathrm{NP}$-hardness of deterministic capacity planning.
- `Papers.arxiv_2411_01370.StochCapDecisionInstance`,
  `Papers.arxiv_2411_01370.multistageCapDecisionLanguage`,
  `Papers.arxiv_2411_01370.twoStageCapDecisionLanguage`,
  `Papers.arxiv_2411_01370.mem_multistageCapDecisionLanguage_iff_zMSR_le`,
  `Papers.arxiv_2411_01370.mem_twoStageCapDecisionLanguage_iff_zTSR_le`,
  `Papers.arxiv_2411_01370.encodeStochCapDecision`,
  `Papers.arxiv_2411_01370.encodeStochCapDecision_injective`: rational stochastic capacity
  planning decision problems over finite scenario trees, optimal-value characterizations, and
  injective binary encoding.
- `Papers.arxiv_2411_01370.detCapToStochCap`,
  `Papers.arxiv_2411_01370.detCapToStochCap_mem_multistage_iff`,
  `Papers.arxiv_2411_01370.detCapToStochCap_mem_twoStage_iff`,
  `Papers.arxiv_2411_01370.computableInPolyTime_detCapToStochCap`,
  `Papers.arxiv_2411_01370.isNPHard_multistageCapDecisionLanguage`,
  `Papers.arxiv_2411_01370.isNPHard_twoStageCapDecisionLanguage`,
  `Papers.arxiv_2411_01370.isNPHard_capacityPlanningModels`,
  `Papers.arxiv_2411_01370.exists_branching_riskAverse_stochCapDecision_separation`:
  single-scenario Karp reductions, unconditional $\mathrm{NP}$-hardness of all three capacity
  planning models, and branching risk-averse separation witness.

## Source correspondence

Source: Xian Yu and Siqian Shen, *On the Value of Risk-Averse Multistage Stochastic Programming in
Capacity Planning*, `arXiv:2411.01370v1` (`INFORMS-IJOC-Template.tex`):

- Section 4, Theorem 3 and Appendix B
  (`Proof of Theorem \ref{thm:hardness}`): `DetCapDecisionInstance`, `detCapDecisionLanguage`,
  `minKnapsackToDetCap`, `isNPHard_detCapDecisionLanguage`, `StochCapDecisionInstance`,
  `multistageCapDecisionLanguage`, `twoStageCapDecisionLanguage`, `detCapToStochCap`,
  `isNPHard_multistageCapDecisionLanguage`, `isNPHard_twoStageCapDecisionLanguage`,
  `isNPHard_capacityPlanningModels`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Computability

namespace Papers.arxiv_2411_01370

/-! ### Shared List Length, Rational Token, and Bounded-Token Extraction Helpers -/

private lemma length_flatMap_const {α β : Type*} (L : List α) {f : α → List β} (k : ℕ)
    (hf : ∀ a ∈ L, (f a).length = k) : (L.flatMap f).length = L.length * k := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self ..),
      ih (fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)), List.length_cons]
    ring

private lemma two_mul_length_le_encodeBinaryNatList (ds : List ℕ) :
    2 * ds.length ≤ (encodeBinaryNatList ds).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

private lemma nonnegRatTok_natCast (n : ℕ) : nonnegRatTok (n : ℚ) = [n, 1] := by
  change [(n : ℚ).num.toNat, (n : ℚ).den] = [n, 1]
  rw [Rat.num_natCast, Rat.den_natCast, Int.toNat_natCast]

private lemma signedRatTok_natCast (n : ℕ) : signedRatTok (n : ℚ) = [1, n, 1] := by
  change [if 0 ≤ (n : ℚ) then 1 else 0, (n : ℚ).num.natAbs, (n : ℚ).den] = [1, n, 1]
  rw [ite_eq_left (Nat.cast_nonneg n), Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]

private lemma nonnegRatTok_zero : nonnegRatTok 0 = [0, 1] := nonnegRatTok_natCast 0

private lemma nonnegRatTok_one : nonnegRatTok 1 = [1, 1] := nonnegRatTok_natCast 1

private lemma nonnegRatTok_half : nonnegRatTok (1 / 2 : ℚ) = [1, 2] := by
  let q : ℚ := 1 / 2
  have hnn : 0 ≤ q.num := Rat.num_nonneg.mpr (by norm_num : (0 : ℚ) ≤ 1 / 2)
  have hnz : q.den ≠ 0 := q.den_nz
  have hrel : (q.den : ℤ) = 2 * q.num := by
    have h1 : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have h2 : ((q.den : ℤ) : ℚ) = ((2 * q.num : ℤ) : ℚ) := by
      push_cast; dsimp [q] at h1 ⊢; linarith
    exact_mod_cast h2
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hdvd : q.num.natAbs ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd dvd_rfl ⟨2, by omega⟩
  have hle : q.num.natAbs ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
  have hnum : q.num.toNat = 1 := by omega
  have hden : q.den = 2 := by omega
  exact congrArg₂ (fun a b ↦ [a, b]) hnum hden

private lemma flatMap_singleton_eq {α : Type*} (L : List α) : L.flatMap (fun a ↦ [a]) = L := by
  induction L <;> simp [*]

private lemma map_val_finRange_eq (K : ℕ) : (List.finRange K).map Fin.val = List.range K :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma computableInPolyTime_listBoolEq {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fs₁ fs₂ : α → List Bool}
    (hs₁ : ComputableInPolyTime ea id fs₁)
    (hs₂ : ComputableInPolyTime ea id fs₂) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fs₁ x = fs₂ x)) := by
  let eid := (id : List Bool → List Bool)
  have hlen1 : ComputableInPolyTime ea unaryUnit (fun x ↦ (fs₁ x).length) :=
    hs₁.comp (computableInPolyTime_length eid)
  have hlen2 : ComputableInPolyTime ea unaryUnit (fun x ↦ (fs₂ x).length) :=
    hs₂.comp (computableInPolyTime_length eid)
  have hAll : ComputableInPolyTime ea encodeBool
      (fun x ↦ (List.range (fs₁ x).length).all
        (fun idx ↦ (fs₁ x).getD idx false == (fs₂ x).getD idx false)) :=
    hlen1.forall_lt ((pgetD (pfst.comp hs₁) psnd).beq_bool (pgetD (pfst.comp hs₂) psnd))
  refine ((peq hlen1 hlen2).and hAll).of_eq fun x ↦ ?_
  by_cases hlen : (fs₁ x).length = (fs₂ x).length
  · simp only [hlen, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    simp only [List.mem_range, beq_iff_eq]
    refine ⟨fun hall ↦ List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_,
      fun heq _ _ ↦ by rw [heq]⟩
    have h := hall i hi₂
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
      List.getElem?_eq_getElem hi₂] using h
  · have hne : fs₁ x ≠ fs₂ x := fun h ↦ hlen (congrArg List.length h)
    simp [hlen, hne]

private lemma computableInPolyTime_extractBoundedToken {α : Type} {ea : α → List Bool}
    (fv : α → ℕ) (idx : ℕ)
    (htok : ∀ x,
      (List.range ((ea x).length / 2)).flatMap (slicePairStep false (ea x) idx (idx + 1)) =
        encodeBinaryNatList [fv x])
    (hbd : ∀ x, fv x < (ea x).length) :
    ComputableInPolyTime ea unaryUnit fv := by
  let eid := (id : List Bool → List Bool)
  have hfL : ComputableInPolyTime ea eid ea :=
    (computableInPolyTime_id eid).reencode fun _ ↦ rfl
  have hfB : ComputableInPolyTime ea unaryUnit (fun x ↦ (ea x).length) :=
    computableInPolyTime_length ea
  have hfTok : ComputableInPolyTime ea eid
      (fun x ↦ (List.range ((ea x).length / 2)).flatMap
        (slicePairStep false (ea x) idx (idx + 1))) :=
    computableInPolyTime_slicePairStep false hfL (pconst idx) (pconst (idx + 1))
  let enc1 := encodeProdList ea unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hP : ComputableInPolyTime enc2 encodeBool
      (fun q : (α × ℕ) × ℕ ↦
        decide (q.1.2 < q.2) &&
          decide ((List.range ((ea q.1.1).length / 2)).flatMap
            (slicePairStep false (ea q.1.1) idx (idx + 1)) = encodeBinaryNatList [q.2])) :=
    (plt (pfst.comp psnd) psnd).and
      (computableInPolyTime_listBoolEq ((pfst.comp pfst).comp hfTok)
        (psnd.comp computableInPolyTime_encodeBinaryNatSingleton))
  have hQ := (pfst.comp hfB).exists_lt hP
  refine (hfB.count_lt hQ).of_eq fun x ↦ ?_
  have hflt : (List.range (ea x).length).filter
      (fun i ↦ (List.range (ea x).length).any fun k ↦
        decide (i < k) &&
          decide ((List.range ((ea x).length / 2)).flatMap
            (slicePairStep false (ea x) idx (idx + 1)) = encodeBinaryNatList [k])) =
      (List.range (ea x).length).filter (fun i ↦ decide (i < fv x)) := by
    refine List.filter_congr fun i _ ↦ ?_
    rw [htok x, Bool.eq_iff_iff, List.any_eq_true]
    simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨k, _, hik, heq⟩ ↦ ?_, fun hi ↦ ⟨fv x, hbd x, hi, rfl⟩⟩
    have hkv : fv x = k := (List.cons.inj (encodeBinaryNatList_injective heq)).1
    omega
  dsimp only [Function.comp_apply]
  rw [hflt]
  have hcnt : ∀ (n v : ℕ), v ≤ n →
      ((List.range n).filter (fun i ↦ decide (i < v))).length = v := by
    intro n v hvn
    induction n with
    | zero => simp [show v = 0 by omega]
    | succ n ihn =>
      by_cases hle : v ≤ n
      · simp [List.range_succ, List.filter_append, ihn hle, show ¬ n < v by omega]
      · obtain rfl : v = n + 1 := by omega
        rw [List.filter_eq_self.mpr fun i hi ↦ decide_eq_true (List.mem_range.mp hi),
          List.length_range]
  exact hcnt (ea x).length (fv x) (hbd x).le

/-! ### Deterministic Capacity Planning Decision Problem and Reduction from Knapsack -/

/-- Rational decision-problem instance of the deterministic capacity planning problem over `T > 0`
periods, `M > 0` facilities, and `N > 0` customer sites. -/
structure DetCapDecisionInstance where
  /-- Number of planning periods `T`. -/
  T : ℕ
  /-- Number of facilities `M`. -/
  M : ℕ
  /-- Number of customer sites `N`. -/
  N : ℕ
  /-- Planning horizon is positive. -/
  hT : 0 < T
  /-- Number of facilities is positive. -/
  hM : 0 < M
  /-- Number of customer sites is positive. -/
  hN : 0 < N
  /-- Per-unit maintenance cost `f_{ti} ∈ ℚ` in period `t` at facility `i`. -/
  maintCost : Fin T → Fin M → ℚ
  /-- Per-unit operational cost `c_{tij} ∈ ℚ` serving site `j` from facility `i` in period `t`. -/
  opCost : Fin T → Fin M → Fin N → ℚ
  /-- Unit service capacity `h_{ti} ∈ ℚ` of facility `i` in period `t`. -/
  unitCap : Fin T → Fin M → ℚ
  /-- Customer demand `d_{tj} ∈ ℚ` at site `j` in period `t`. -/
  demand : Fin T → Fin N → ℚ
  /-- Total objective cost budget `B ∈ ℚ`. -/
  budget : ℚ
  /-- Maintenance costs are nonnegative. -/
  maintCost_nonneg : ∀ t i, 0 ≤ maintCost t i
  /-- Operational costs are nonnegative. -/
  opCost_nonneg : ∀ t i j, 0 ≤ opCost t i j
  /-- Unit service capacities are strictly positive. -/
  unitCap_pos : ∀ t i, 0 < unitCap t i
  /-- Customer demands are nonnegative. -/
  demand_nonneg : ∀ t j, 0 ≤ demand t j

/-- Real-valued `DetCapacityParams` associated with a rational `DetCapDecisionInstance`. -/
def DetCapDecisionInstance.toDetCapacityParams
    (D : DetCapDecisionInstance) : DetCapacityParams D.T D.M D.N where
  maintCost := fun t i ↦ (D.maintCost t i : ℝ)
  opCost := fun t i j ↦ (D.opCost t i j : ℝ)
  unitCap := fun t i ↦ (D.unitCap t i : ℝ)
  demand := fun t j ↦ (D.demand t j : ℝ)
  maintCost_nonneg := fun t i ↦ Rat.cast_nonneg.mpr (D.maintCost_nonneg t i)
  opCost_nonneg := fun t i j ↦ Rat.cast_nonneg.mpr (D.opCost_nonneg t i j)
  unitCap_pos := fun t i ↦ Rat.cast_pos.mpr (D.unitCap_pos t i)
  demand_nonneg := fun t j ↦ Rat.cast_nonneg.mpr (D.demand_nonneg t j)

/-- Decision language for the deterministic capacity planning problem: instances admitting a
feasible integer acquisition plan `x` and allocation plan `y` with objective value at most
`budget`. -/
def detCapDecisionLanguage : Set DetCapDecisionInstance :=
  {D : DetCapDecisionInstance |
    ∃ x y, IsDetFeasible D.toDetCapacityParams x y ∧
      detObjective D.toDetCapacityParams x y ≤ (D.budget : ℝ)}

/-- Definitional unfolding of `detCapDecisionLanguage`. -/
lemma detCapDecisionLanguage_def :
    detCapDecisionLanguage =
      {D : DetCapDecisionInstance |
        ∃ x y, IsDetFeasible D.toDetCapacityParams x y ∧
          detObjective D.toDetCapacityParams x y ≤ (D.budget : ℝ)} := by rfl

/-- Existential membership characterization for `detCapDecisionLanguage`. -/
lemma mem_detCapDecisionLanguage_iff (D : DetCapDecisionInstance) :
    D ∈ detCapDecisionLanguage ↔
      ∃ x y, IsDetFeasible D.toDetCapacityParams x y ∧
        detObjective D.toDetCapacityParams x y ≤ (D.budget : ℝ) := by rfl

/-- Optimal-value characterization of `detCapDecisionLanguage`: `D ∈ detCapDecisionLanguage` if
and only if `D.toDetCapacityParams.detOpt ≤ D.budget`. -/
@[simp, grind =]
theorem mem_detCapDecisionLanguage_iff_detOpt_le (D : DetCapDecisionInstance) :
    D ∈ detCapDecisionLanguage ↔ D.toDetCapacityParams.detOpt ≤ (D.budget : ℝ) := by
  let P := D.toDetCapacityParams
  obtain ⟨x₀, y₀, hfeas₀, hmin₀⟩ := P.exists_isDetOptimal D.hM
  have hleast : IsLeast {v : ℝ | ∃ x y, IsDetFeasible P x y ∧ detObjective P x y = v}
      (detObjective P x₀ y₀) :=
    ⟨⟨x₀, y₀, hfeas₀, rfl⟩, by rintro _ ⟨x', y', hf', rfl⟩; exact hmin₀ x' y' hf'⟩
  have hopt : P.detOpt = detObjective P x₀ y₀ := by
    rw [DetCapacityParams.detOpt_def]; exact hleast.csInf_eq
  rw [mem_detCapDecisionLanguage_iff]
  refine ⟨fun ⟨x, y, hf, hle⟩ ↦ ?_, fun hle ↦ ⟨x₀, y₀, hfeas₀, hopt ▸ hle⟩⟩
  exact hopt.trans_le ((hmin₀ x y hf).trans hle)

/-- Shared flattened natural-number token tail encoding capacities, maintenance and operational
costs, node demands, and the rational target budget. -/
def detCapParamTail {T M N numNodes : ℕ}
    (unitCap maintCost : Fin T → Fin M → ℚ)
    (opCost : Fin T → Fin M → Fin N → ℚ)
    (demand : Fin numNodes → Fin N → ℚ)
    (budget : ℚ) : List ℕ :=
  ((List.finRange T).flatMap fun t ↦
    (List.finRange M).flatMap fun i ↦
      nonnegRatTok (unitCap t i) ++ nonnegRatTok (maintCost t i)) ++
    (((List.finRange T).flatMap fun t ↦
      (List.finRange M).flatMap fun i ↦
        (List.finRange N).flatMap fun j ↦
          nonnegRatTok (opCost t i j)) ++
      (((List.finRange numNodes).flatMap fun n ↦
        (List.finRange N).flatMap fun j ↦
          nonnegRatTok (demand n j)) ++
        signedRatTok budget))

private lemma detCapParamTail_injective {T M N numNodes : ℕ}
    {u₁ m₁ u₂ m₂ : Fin T → Fin M → ℚ}
    {o₁ o₂ : Fin T → Fin M → Fin N → ℚ}
    {d₁ d₂ : Fin numNodes → Fin N → ℚ}
    {b₁ b₂ : ℚ}
    (hu₁ : ∀ t i, 0 ≤ u₁ t i) (hu₂ : ∀ t i, 0 ≤ u₂ t i)
    (hm₁ : ∀ t i, 0 ≤ m₁ t i) (hm₂ : ∀ t i, 0 ≤ m₂ t i)
    (ho₁ : ∀ t i j, 0 ≤ o₁ t i j) (ho₂ : ∀ t i j, 0 ≤ o₂ t i j)
    (hd₁ : ∀ n j, 0 ≤ d₁ n j) (hd₂ : ∀ n j, 0 ≤ d₂ n j)
    (heq : detCapParamTail u₁ m₁ o₁ d₁ b₁ = detCapParamTail u₂ m₂ o₂ d₂ b₂) :
    u₁ = u₂ ∧ m₁ = m₂ ∧ o₁ = o₂ ∧ d₁ = d₂ ∧ b₁ = b₂ := by
  dsimp only [detCapParamTail] at heq
  have hlen_um (u m : Fin T → Fin M → ℚ) :
      (((List.finRange T).flatMap fun t ↦
        (List.finRange M).flatMap fun i ↦
          nonnegRatTok (u t i) ++ nonnegRatTok (m t i))).length = T * (M * 4) := by
    rw [length_flatMap_const _ (M * 4) fun t _ ↦ ?_, List.length_finRange]
    exact (length_flatMap_const _ 4 fun i _ ↦ by
      rw [List.length_append, nonnegRatTok_length, nonnegRatTok_length]).trans
        (by rw [List.length_finRange])
  obtain ⟨hum, hrest1⟩ := append_eq_of_length_eq heq ((hlen_um u₁ m₁).trans (hlen_um u₂ m₂).symm)
  have hlen_op (o : Fin T → Fin M → Fin N → ℚ) :
      (((List.finRange T).flatMap fun t ↦
        (List.finRange M).flatMap fun i ↦
          (List.finRange N).flatMap fun j ↦ nonnegRatTok (o t i j))).length =
        T * (M * (N * 2)) := by
    rw [length_flatMap_const _ (M * (N * 2)) fun t _ ↦ ?_, List.length_finRange]
    rw [length_flatMap_const _ (N * 2) fun i _ ↦ ?_, List.length_finRange]
    rw [length_flatMap_const _ 2 fun j _ ↦ nonnegRatTok_length _, List.length_finRange]
  obtain ⟨hop, hrest2⟩ := append_eq_of_length_eq hrest1 ((hlen_op o₁).trans (hlen_op o₂).symm)
  have hlen_dem (d : Fin numNodes → Fin N → ℚ) :
      (((List.finRange numNodes).flatMap fun n ↦
        (List.finRange N).flatMap fun j ↦ nonnegRatTok (d n j))).length = numNodes * (N * 2) := by
    rw [length_flatMap_const _ (N * 2) fun n _ ↦ ?_, List.length_finRange]
    rw [length_flatMap_const _ 2 fun j _ ↦ nonnegRatTok_length _, List.length_finRange]
  obtain ⟨hdem, hbud⟩ := append_eq_of_length_eq hrest2 ((hlen_dem d₁).trans (hlen_dem d₂).symm)
  have hum_t := flatMap_eq_of_const_length
    (m := M * 4)
    (fun t _ ↦ (length_flatMap_const _ 4 fun i _ ↦ by
      rw [List.length_append, nonnegRatTok_length, nonnegRatTok_length]).trans
        (by rw [List.length_finRange]))
    (fun t _ ↦ (length_flatMap_const _ 4 fun i _ ↦ by
      rw [List.length_append, nonnegRatTok_length, nonnegRatTok_length]).trans
        (by rw [List.length_finRange]))
    hum
  have hum_ti : ∀ t i, nonnegRatTok (u₁ t i) = nonnegRatTok (u₂ t i) ∧
      nonnegRatTok (m₁ t i) = nonnegRatTok (m₂ t i) := fun t i ↦ by
    have hti := flatMap_eq_of_const_length (m := 4)
      (fun i' _ ↦ by rw [List.length_append, nonnegRatTok_length, nonnegRatTok_length])
      (fun i' _ ↦ by rw [List.length_append, nonnegRatTok_length, nonnegRatTok_length])
      (hum_t t (List.mem_finRange t)) i (List.mem_finRange i)
    exact append_eq_of_length_eq hti (by rw [nonnegRatTok_length, nonnegRatTok_length])
  have hu_eq : u₁ = u₂ := funext fun t ↦ funext fun i ↦
    nonnegRatTok_injective (hu₁ t i) (hu₂ t i) (hum_ti t i).1
  have hm_eq : m₁ = m₂ := funext fun t ↦ funext fun i ↦
    nonnegRatTok_injective (hm₁ t i) (hm₂ t i) (hum_ti t i).2
  have hop_t := flatMap_eq_of_const_length (m := M * (N * 2))
    (fun t _ ↦ by
      rw [length_flatMap_const _ (N * 2) fun i _ ↦ ?_, List.length_finRange]
      rw [length_flatMap_const _ 2 fun j _ ↦ nonnegRatTok_length _, List.length_finRange])
    (fun t _ ↦ by
      rw [length_flatMap_const _ (N * 2) fun i _ ↦ ?_, List.length_finRange]
      rw [length_flatMap_const _ 2 fun j _ ↦ nonnegRatTok_length _, List.length_finRange])
    hop
  have ho_eq : o₁ = o₂ := funext fun t ↦ funext fun i ↦ funext fun j ↦ by
    have hti := flatMap_eq_of_const_length (m := N * 2)
      (fun i' _ ↦ by
        rw [length_flatMap_const _ 2 fun j' _ ↦ nonnegRatTok_length _, List.length_finRange])
      (fun i' _ ↦ by
        rw [length_flatMap_const _ 2 fun j' _ ↦ nonnegRatTok_length _, List.length_finRange])
      (hop_t t (List.mem_finRange t)) i (List.mem_finRange i)
    have htij := flatMap_eq_of_const_length (m := 2)
      (fun _ _ ↦ nonnegRatTok_length _) (fun _ _ ↦ nonnegRatTok_length _)
      hti j (List.mem_finRange j)
    exact nonnegRatTok_injective (ho₁ t i j) (ho₂ t i j) htij
  have hdem_n := flatMap_eq_of_const_length (m := N * 2)
    (fun _ _ ↦ by
      rw [length_flatMap_const _ 2 fun _ _ ↦ nonnegRatTok_length _, List.length_finRange])
    (fun _ _ ↦ by
      rw [length_flatMap_const _ 2 fun _ _ ↦ nonnegRatTok_length _, List.length_finRange])
    hdem
  have hd_eq : d₁ = d₂ := funext fun n ↦ funext fun j ↦ by
    have hnj := flatMap_eq_of_const_length (m := 2)
      (fun _ _ ↦ nonnegRatTok_length _) (fun _ _ ↦ nonnegRatTok_length _)
      (hdem_n n (List.mem_finRange n)) j (List.mem_finRange j)
    exact nonnegRatTok_injective (hd₁ n j) (hd₂ n j) hnj
  exact ⟨hu_eq, hm_eq, ho_eq, hd_eq, signedRatTok_injective hbud⟩

/-- Canonical binary encoding for `DetCapDecisionInstance` via `encodeBinaryNatList`. -/
def encodeDetCapDecision (D : DetCapDecisionInstance) : List Bool :=
  encodeBinaryNatList
    ([D.T, D.M, D.N] ++ detCapParamTail D.unitCap D.maintCost D.opCost D.demand D.budget)

/-- Definitional unfolding of `encodeDetCapDecision`. -/
lemma encodeDetCapDecision_def (D : DetCapDecisionInstance) :
    encodeDetCapDecision D =
      encodeBinaryNatList
        ([D.T, D.M, D.N] ++
          detCapParamTail D.unitCap D.maintCost D.opCost D.demand D.budget) := by
  rfl

/-- Injectivity of `encodeDetCapDecision`. -/
theorem encodeDetCapDecision_injective : Function.Injective encodeDetCapDecision := by
  intro D₁ D₂ h
  rw [encodeDetCapDecision_def, encodeDetCapDecision_def] at h
  obtain ⟨hhead, htail⟩ := append_eq_of_length_eq (encodeBinaryNatList_injective h) rfl
  simp only [List.cons.injEq, and_true] at hhead
  obtain ⟨hT, hM, hN⟩ := hhead
  cases D₁ with
  | mk T₁ M₁ N₁ hT₁ hM₁ hN₁ mc₁ oc₁ uc₁ dm₁ bg₁ hmc₁ hoc₁ huc₁ hdm₁ =>
  cases D₂ with
  | mk T₂ M₂ N₂ hT₂ hM₂ hN₂ mc₂ oc₂ uc₂ dm₂ bg₂ hmc₂ hoc₂ huc₂ hdm₂ =>
  dsimp only at hT hM hN htail
  subst hT hM hN
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := detCapParamTail_injective
    (fun t i ↦ (huc₁ t i).le) (fun t i ↦ (huc₂ t i).le)
    hmc₁ hmc₂ hoc₁ hoc₂ hdm₁ hdm₂ htail
  rfl

/-- Polynomial-time Karp reduction mapping a positive-weight nonempty minimum-cost unbounded
integer knapsack instance `I` to a single-period (`T = 1, N = 1`) deterministic capacity planning
instance. -/
def minKnapsackToDetCap (I : MinKnapsackDecisionInstance) : DetCapDecisionInstance where
  T := 1
  M := I.numItems
  N := 1
  hT := Nat.one_pos
  hM := I.hItems
  hN := Nat.one_pos
  maintCost := fun _ i ↦ (I.costs i : ℚ)
  opCost := fun _ _ _ ↦ 0
  unitCap := fun _ i ↦ (I.weights i : ℚ)
  demand := fun _ _ ↦ (I.target : ℚ)
  budget := (I.budget : ℚ)
  maintCost_nonneg := fun _ _ ↦ Nat.cast_nonneg _
  opCost_nonneg := fun _ _ _ ↦ le_rfl
  unitCap_pos := fun _ i ↦ Nat.cast_pos.mpr (I.weights_pos i)
  demand_nonneg := fun _ _ ↦ Nat.cast_nonneg _

/-- Exact soundness and completeness of `minKnapsackToDetCap`. -/
theorem minKnapsackToDetCap_mem_iff (I : MinKnapsackDecisionInstance) :
    minKnapsackToDetCap I ∈ detCapDecisionLanguage ↔ I ∈ minKnapsackLanguage := by
  rw [mem_detCapDecisionLanguage_iff, mem_minKnapsackLanguage_iff]
  let P : DetCapacityParams 1 I.numItems 1 := (minKnapsackToDetCap I).toDetCapacityParams
  change (∃ x y, IsDetFeasible P x y ∧ detObjective P x y ≤ ((I.budget : ℚ) : ℝ)) ↔ _
  have hflt0 : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {0} := by
    ext t; simp [Fin.eq_zero t]
  constructor
  · rintro ⟨x, y, hfeas, hobj⟩
    rw [isDetFeasible_def] at hfeas
    obtain ⟨hdem, hcap, hx_nn, _⟩ := hfeas
    let z : Fin I.numItems → ℕ := fun i ↦ (x 0 i).toNat
    have hxz : ∀ i, (x 0 i : ℝ) = (z i : ℝ) := fun i ↦ by
      have hz : (x 0 i).toNat = x 0 i := Int.toNat_of_nonneg (hx_nn 0 i)
      exact_mod_cast hz.symm
    have htarget : (I.target : ℝ) ≤ ∑ i : Fin I.numItems, (I.weights i : ℝ) * (z i : ℝ) := by
      have hd0 : ∑ i : Fin I.numItems, y 0 i 0 = (I.target : ℝ) := by
        simpa [P, DetCapDecisionInstance.toDetCapacityParams, minKnapsackToDetCap] using hdem 0 0
      rw [← hd0]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hc := hcap 0 i
      rw [Fin.sum_univ_one, hflt0, Finset.sum_singleton, hxz i] at hc
      simpa [P, DetCapDecisionInstance.toDetCapacityParams, minKnapsackToDetCap] using hc
    have hcost : ∑ i : Fin I.numItems, (I.costs i : ℝ) * (z i : ℝ) ≤ (I.budget : ℝ) := by
      rw [detObjective_def, Fin.sum_univ_one, Fin.sum_univ_one] at hobj
      have hop0 : (∑ i : Fin I.numItems, ∑ j : Fin 1, P.opCost 0 i j * y 0 i j) = 0 := by
        simp [P, DetCapDecisionInstance.toDetCapacityParams, minKnapsackToDetCap]
      rw [hop0, add_zero] at hobj
      have hm_eq : (∑ i : Fin I.numItems,
          P.maintCost 0 i * ∑ τ ∈ Finset.univ.filter (· ≤ (0 : Fin 1)), (x τ i : ℝ)) =
          ∑ i : Fin I.numItems, (I.costs i : ℝ) * (z i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hflt0, Finset.sum_singleton, hxz i]
        simp [P, DetCapDecisionInstance.toDetCapacityParams, minKnapsackToDetCap]
      rw [hm_eq] at hobj
      simpa [minKnapsackToDetCap] using hobj
    exact ⟨z, by exact_mod_cast htarget, by exact_mod_cast hcost⟩
  · rintro ⟨z, htarget, hcost⟩
    let W : ℕ := ∑ i : Fin I.numItems, I.weights i * z i
    let x : Fin 1 → Fin I.numItems → ℤ := fun _ i ↦ (z i : ℤ)
    let y : Fin 1 → Fin I.numItems → Fin 1 → ℝ := fun _ i _ ↦
      if W = 0 then 0 else ((I.target : ℝ) / (W : ℝ)) * ((I.weights i : ℝ) * (z i : ℝ))
    refine ⟨x, y, ?_, ?_⟩
    · rw [isDetFeasible_def]
      refine ⟨fun t j ↦ ?_, fun t i ↦ ?_, fun _ _ ↦ Int.natCast_nonneg _, fun _ i _ ↦ ?_⟩
      · rw [Fin.eq_zero t, Fin.eq_zero j]
        simp only [P, DetCapDecisionInstance.toDetCapacityParams, minKnapsackToDetCap,
          Rat.cast_natCast]
        by_cases hW : W = 0
        · have ht0 : I.target = 0 := by omega
          simp [y, hW, ht0]
        · simp only [y, ite_eq_right hW, ← Finset.mul_sum]
          have hW_real : (∑ i : Fin I.numItems, (I.weights i : ℝ) * (z i : ℝ)) = (W : ℝ) := by
            norm_cast
          rw [hW_real, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hW)]
      · rw [Fin.eq_zero t, Fin.sum_univ_one, hflt0, Finset.sum_singleton]
        simp only [P, DetCapDecisionInstance.toDetCapacityParams, minKnapsackToDetCap, x,
          Rat.cast_natCast, Int.cast_natCast]
        by_cases hW : W = 0
        · simp only [y, ite_eq_left hW]; positivity
        · simp only [y, ite_eq_right hW]
          have hle1 : (I.target : ℝ) / (W : ℝ) ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW))]
            exact_mod_cast htarget
          exact mul_le_of_le_one_left (by positivity) hle1
      · dsimp only [y]
        split_ifs
        · exact le_rfl
        · positivity
    · rw [detObjective_def, Fin.sum_univ_one, Fin.sum_univ_one]
      have hop0 : (∑ i : Fin I.numItems, ∑ j : Fin 1, P.opCost 0 i j * y 0 i j) = 0 := by
        simp [P, DetCapDecisionInstance.toDetCapacityParams, minKnapsackToDetCap]
      rw [hop0, add_zero]
      have hm_eq : (∑ i : Fin I.numItems,
          P.maintCost 0 i * ∑ τ ∈ Finset.univ.filter (· ≤ (0 : Fin 1)), (x τ i : ℝ)) =
          ((∑ i : Fin I.numItems, I.costs i * z i : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hflt0, Finset.sum_singleton]
        simp [P, DetCapDecisionInstance.toDetCapacityParams, minKnapsackToDetCap, x]
      rw [hm_eq]
      exact_mod_cast hcost

/-- `minKnapsackToDetCap` is computable in polynomial time from `encodeMinKnapsack` to
`encodeDetCapDecision`. -/
theorem computableInPolyTime_minKnapsackToDetCap :
    ComputableInPolyTime encodeMinKnapsack encodeDetCapDecision minKnapsackToDetCap := by
  let eid := (id : List Bool → List Bool)
  have hfL : ComputableInPolyTime encodeMinKnapsack eid encodeMinKnapsack :=
    (computableInPolyTime_id eid).reencode fun _ ↦ rfl
  have hfB : ComputableInPolyTime encodeMinKnapsack unaryUnit
      (fun I ↦ (encodeMinKnapsack I).length) :=
    computableInPolyTime_length encodeMinKnapsack
  have hds_len : ∀ I : MinKnapsackDecisionInstance,
      3 + 2 * I.numItems ≤ (encodeMinKnapsack I).length := fun I ↦ by
    rw [encodeMinKnapsack_def]
    let ds := [I.numItems, I.target, I.budget] ++
      (List.finRange I.numItems).flatMap fun i ↦ [I.weights i, I.costs i]
    change 3 + 2 * I.numItems ≤ (encodeBinaryNatList ds).length
    have hlen : ds.length = 3 + I.numItems * 2 := by
      dsimp only [ds]
      rw [List.length_append, length_flatMap_const _ 2 fun _ _ ↦ rfl, List.length_finRange]
      rfl
    have h2 := two_mul_length_le_encodeBinaryNatList ds
    omega
  have hNumItems : ComputableInPolyTime encodeMinKnapsack unaryUnit
      (fun I : MinKnapsackDecisionInstance ↦ I.numItems) :=
    computableInPolyTime_extractBoundedToken
      (fun I : MinKnapsackDecisionInstance ↦ I.numItems) 0
      (fun I ↦ by rw [encodeMinKnapsack_def, flatMap_slicePairStep_eq]; rfl)
      (fun I ↦ by have := hds_len I; omega)
  have hTok0 := computableInPolyTime_slicePairStep false hfL (pconst 0) (pconst 1)
  have hHead := papp (pconst (eb := eid) (encodeBinaryNatList [1]))
    (papp hTok0 (pconst (eb := eid) (encodeBinaryNatList [1])))
  have hUM := computableInPolyTime_slicePairStep true hfL (pconst 3) hfB
  have hOp := hNumItems.build_flatMap_bool (pconst (eb := eid) (encodeBinaryNatList [0, 1]))
  have hDem := computableInPolyTime_slicePairStep true hfL (pconst 1) (pconst 2)
  have hBud := papp (pconst (eb := eid) (encodeBinaryNatList [1]))
    (computableInPolyTime_slicePairStep true hfL (pconst 2) (pconst 3))
  refine computableInPolyTime_of_encode_eq
    (papp hHead (papp hUM (papp hOp (papp hDem hBud))))
    fun I ↦ ?_
  rw [encodeDetCapDecision_def, encodeBinaryNatList_append]
  have hHeadEq : encodeBinaryNatList [1, I.numItems, 1] =
      encodeBinaryNatList [1] ++
        ((List.range ((encodeMinKnapsack I).length / 2)).flatMap
          (slicePairStep false (encodeMinKnapsack I) 0 1) ++
          encodeBinaryNatList [1]) := by
    rw [encodeMinKnapsack_def, flatMap_slicePairStep_eq]
    change encodeBinaryNatList ([1] ++ ([I.numItems] ++ [1])) = _
    rw [encodeBinaryNatList_append, encodeBinaryNatList_append]
    rfl
  rw [show [(minKnapsackToDetCap I).T, (minKnapsackToDetCap I).M, (minKnapsackToDetCap I).N] =
      [1, I.numItems, 1] from rfl, hHeadEq]
  congr 1
  dsimp only [detCapParamTail, minKnapsackToDetCap]
  rw [encodeBinaryNatList_append, encodeBinaryNatList_append, encodeBinaryNatList_append]
  congr 1
  · rw [show List.finRange 1 = [0] from rfl, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hum_list : ((List.finRange I.numItems).flatMap fun i ↦
        nonnegRatTok (I.weights i : ℚ) ++ nonnegRatTok (I.costs i : ℚ)) =
        (((List.finRange I.numItems).flatMap fun i ↦ [I.weights i, I.costs i]).flatMap
          fun d ↦ [d, 1]) := by
      rw [List.flatMap_assoc]
      refine List.flatMap_congr fun i _ ↦ ?_
      rw [nonnegRatTok_natCast, nonnegRatTok_natCast]
      rfl
    rw [hum_list, encodeMinKnapsack_def, flatMap_slicePairStep_eq]
    congr 1
    let items := (List.finRange I.numItems).flatMap fun i ↦ [I.weights i, I.costs i]
    have hdrop : ([I.numItems, I.target, I.budget] ++ items).drop 3 = items := rfl
    rw [hdrop, List.take_of_length_le]
    · rfl
    · have hlen_items : items.length = I.numItems * 2 := by
        rw [length_flatMap_const _ 2 fun _ _ ↦ rfl, List.length_finRange]
      have hbd := hds_len I
      rw [encodeMinKnapsack_def] at hbd
      omega
  · congr 1
    · rw [show List.finRange 1 = [0] from rfl, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, encodeBinaryNatList_flatMap]
      have hop_step :
          encodeBinaryNatList ([0].flatMap fun _ : Fin 1 ↦ nonnegRatTok 0) =
            encodeBinaryNatList [0, 1] := by
        rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, nonnegRatTok_zero]
      simp_rw [hop_step]
      rw [← map_val_finRange_eq I.numItems, List.flatMap_map]
    · congr 1
      · rw [show List.finRange 1 = [0] from rfl, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          nonnegRatTok_natCast, encodeMinKnapsack_def, flatMap_slicePairStep_eq]
        rfl
      · rw [signedRatTok_natCast, show ([1, I.budget, 1] : List ℕ) = [1] ++ [I.budget, 1] from rfl,
          encodeBinaryNatList_append, encodeMinKnapsack_def, flatMap_slicePairStep_eq]
        rfl

/-- Polynomial-time many-one reduction `minKnapsackLanguage ≤_m^p detCapDecisionLanguage`. -/
theorem polyTimeManyOneReducible_minKnapsack_detCap :
    PolyTimeManyOneReducible encodeMinKnapsack encodeDetCapDecision
      minKnapsackLanguage detCapDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨minKnapsackToDetCap, computableInPolyTime_minKnapsackToDetCap,
      fun I ↦ (minKnapsackToDetCap_mem_iff I).symm⟩

/-- Unconditional $\mathrm{NP}$-hardness of the deterministic capacity planning decision problem
(`detCapDecisionLanguage`). -/
theorem isNPHard_detCapDecisionLanguage :
    IsNPHard encodeDetCapDecision detCapDecisionLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_minKnapsack.trans
      polyTimeManyOneReducible_minKnapsack_detCap)

/-- Concrete positive and negative benchmark instances for `detCapDecisionLanguage`. -/
theorem exists_mem_and_notMem_detCapDecisionLanguage :
    ∃ D₁ D₂ : DetCapDecisionInstance,
      D₁ ∈ detCapDecisionLanguage ∧ D₂ ∉ detCapDecisionLanguage := by
  obtain ⟨I₁, I₂, h₁, h₂⟩ := exists_mem_and_notMem_minKnapsackLanguage
  exact ⟨minKnapsackToDetCap I₁, minKnapsackToDetCap I₂,
    (minKnapsackToDetCap_mem_iff I₁).mpr h₁, mt (minKnapsackToDetCap_mem_iff I₂).mp h₂⟩

/-! ### Stochastic Capacity Planning Decision Problems over Finite Scenario Trees -/

/-- Rational decision-problem instance of the risk-averse multistage and two-stage stochastic
capacity planning models over an arbitrary finite scenario tree on `Fin numNodes`. -/
structure StochCapDecisionInstance where
  /-- Number of planning stages `T`. -/
  T : ℕ
  /-- Number of facilities `M`. -/
  M : ℕ
  /-- Number of customer sites `N`. -/
  N : ℕ
  /-- Number of scenario tree nodes `|𝒯|`. -/
  numNodes : ℕ
  /-- Planning horizon is positive. -/
  hT : 0 < T
  /-- Number of facilities is positive. -/
  hM : 0 < M
  /-- Number of customer sites is positive. -/
  hN : 0 < N
  /-- Root node of the scenario tree. -/
  root : Fin numNodes
  /-- Stage index `t_n ∈ Fin T` of node `n`. -/
  stage : Fin numNodes → Fin T
  /-- Parent node `a(n)` in the preceding stage (`parent root = root`). -/
  parent : Fin numNodes → Fin numNodes
  /-- Unconditional path realization probability `p_n ∈ ℚ`. -/
  prob : Fin numNodes → ℚ
  /-- The root node lies in stage `0`. -/
  stage_root : stage root = ⟨0, hT⟩
  /-- Every stage-`0` node equals `root`. -/
  eq_root_of_stage_zero : ∀ n : Fin numNodes, (stage n).val = 0 → n = root
  /-- The parent of `root` is `root`. -/
  parent_root : parent root = root
  /-- Every non-root node has stage equal to one plus its parent's stage. -/
  stage_parent : ∀ n : Fin numNodes, n ≠ root → (stage (parent n)).val + 1 = (stage n).val
  /-- Every node carries strictly positive probability. -/
  prob_pos : ∀ n : Fin numNodes, 0 < prob n
  /-- The root node carries unit probability. -/
  prob_root : prob root = 1
  /-- Child probabilities sum to the parent's probability at every non-leaf node. -/
  sum_children_prob : ∀ n : Fin numNodes, (stage n).val + 1 < T →
    ∑ m ∈ Finset.univ.filter (fun m : Fin numNodes ↦ m ≠ root ∧ parent m = n), prob m = prob n
  /-- Per-unit maintenance cost `f_{ti} ∈ ℚ` in stage `t` at facility `i`. -/
  maintCost : Fin T → Fin M → ℚ
  /-- Per-unit operational cost `c_{tij} ∈ ℚ` serving site `j` from facility `i` in stage `t`. -/
  opCost : Fin T → Fin M → Fin N → ℚ
  /-- Unit service capacity `h_{ti} ∈ ℚ` of facility `i` in stage `t`. -/
  unitCap : Fin T → Fin M → ℚ
  /-- Node customer demand `d_{nj} ∈ ℚ` at scenario node `n` and site `j`. -/
  demand : Fin numNodes → Fin N → ℚ
  /-- Stagewise risk-attitude weight `λ_t ∈ [0, 1] ∩ ℚ`. -/
  lam : Fin T → ℚ
  /-- Stagewise CVaR confidence level `α_t ∈ (0, 1) ∩ ℚ`. -/
  alpha : Fin T → ℚ
  /-- Target objective budget `B ∈ ℚ`. -/
  budget : ℚ
  /-- Maintenance costs are nonnegative. -/
  maintCost_nonneg : ∀ t i, 0 ≤ maintCost t i
  /-- Operational costs are nonnegative. -/
  opCost_nonneg : ∀ t i j, 0 ≤ opCost t i j
  /-- Unit service capacities are strictly positive. -/
  unitCap_pos : ∀ t i, 0 < unitCap t i
  /-- Node customer demands are nonnegative. -/
  demand_nonneg : ∀ n j, 0 ≤ demand n j
  /-- Risk-attitude weights lie in `[0, 1]`. -/
  lam_mem : ∀ t, lam t ∈ Set.Icc (0 : ℚ) 1
  /-- Confidence levels lie in `(0, 1)`. -/
  alpha_mem : ∀ t, alpha t ∈ Set.Ioo (0 : ℚ) 1

/-- Real-valued `ScenarioTree` associated with a `StochCapDecisionInstance`. -/
def StochCapDecisionInstance.toScenarioTree
    (I : StochCapDecisionInstance) : ScenarioTree I.T (Fin I.numNodes) where
  hT := I.hT
  root := I.root
  stage := I.stage
  parent := I.parent
  prob := fun n ↦ (I.prob n : ℝ)
  stage_root := I.stage_root
  eq_root_of_stage_zero := I.eq_root_of_stage_zero
  parent_root := I.parent_root
  stage_parent := I.stage_parent
  prob_pos := fun n ↦ Rat.cast_pos.mpr (I.prob_pos n)
  prob_root := by rw [I.prob_root, Rat.cast_one]
  sum_children_prob := fun n hn ↦ by
    rw [Finset.filter_congr_decidable]
    exact_mod_cast I.sum_children_prob n hn

/-- Real-valued `StochCapacityParams` associated with a `StochCapDecisionInstance`. -/
def StochCapDecisionInstance.toStochCapacityParams
    (I : StochCapDecisionInstance) : StochCapacityParams I.T I.M I.N I.toScenarioTree where
  hM := I.hM
  hN := I.hN
  maintCost := fun t i ↦ (I.maintCost t i : ℝ)
  opCost := fun t i j ↦ (I.opCost t i j : ℝ)
  unitCap := fun t i ↦ (I.unitCap t i : ℝ)
  demand := fun n j ↦ (I.demand n j : ℝ)
  lam := fun t ↦ (I.lam t : ℝ)
  alpha := fun t ↦ (I.alpha t : ℝ)
  maintCost_nonneg := fun t i ↦ Rat.cast_nonneg.mpr (I.maintCost_nonneg t i)
  opCost_nonneg := fun t i j ↦ Rat.cast_nonneg.mpr (I.opCost_nonneg t i j)
  unitCap_pos := fun t i ↦ Rat.cast_pos.mpr (I.unitCap_pos t i)
  demand_nonneg := fun n j ↦ Rat.cast_nonneg.mpr (I.demand_nonneg n j)
  lam_mem := fun t ↦ ⟨Rat.cast_nonneg.mpr (I.lam_mem t).1, by exact_mod_cast (I.lam_mem t).2⟩
  alpha_mem := fun t ↦ ⟨Rat.cast_pos.mpr (I.alpha_mem t).1, by exact_mod_cast (I.alpha_mem t).2⟩

/-- Decision language for the risk-averse multistage stochastic capacity planning problem:
instances admitting an `MS`-feasible integer tuple with extensive objective at most `budget`. -/
def multistageCapDecisionLanguage : Set StochCapDecisionInstance :=
  {I : StochCapDecisionInstance |
    ∃ x eta y u, I.toStochCapacityParams.IsMSFeasible x eta y u ∧
      I.toStochCapacityParams.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u ≤ (I.budget : ℝ)}

/-- Definitional unfolding of `multistageCapDecisionLanguage`. -/
lemma multistageCapDecisionLanguage_def :
    multistageCapDecisionLanguage =
      {I : StochCapDecisionInstance |
        ∃ x eta y u, I.toStochCapacityParams.IsMSFeasible x eta y u ∧
          I.toStochCapacityParams.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u ≤ (I.budget : ℝ)} :=
  by rfl

/-- Existential membership characterization for `multistageCapDecisionLanguage`. -/
lemma mem_multistageCapDecisionLanguage_iff (I : StochCapDecisionInstance) :
    I ∈ multistageCapDecisionLanguage ↔
      ∃ x eta y u, I.toStochCapacityParams.IsMSFeasible x eta y u ∧
        I.toStochCapacityParams.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u ≤ (I.budget : ℝ) :=
  by rfl

/-- Optimal-value characterization of `multistageCapDecisionLanguage`: membership is equivalent to
`I.toStochCapacityParams.zMSR ≤ I.budget`. -/
@[simp, grind =]
theorem mem_multistageCapDecisionLanguage_iff_zMSR_le (I : StochCapDecisionInstance) :
    I ∈ multistageCapDecisionLanguage ↔ I.toStochCapacityParams.zMSR ≤ (I.budget : ℝ) := by
  rw [mem_multistageCapDecisionLanguage_iff]
  refine ⟨fun ⟨x, eta, y, u, hf, hle⟩ ↦ (I.toStochCapacityParams.zMSR_le_of_feasible hf).trans hle,
    fun hz ↦ ?_⟩
  obtain ⟨x, eta, y, u, hf, heq⟩ := I.toStochCapacityParams.isLeast_zMSR_set.1
  exact ⟨x, eta, y, u, hf, heq.trans_le hz⟩

/-- Decision language for the risk-averse two-stage stochastic capacity planning problem:
instances admitting a `TS`-feasible integer tuple with extensive objective at most `budget`. -/
def twoStageCapDecisionLanguage : Set StochCapDecisionInstance :=
  {I : StochCapDecisionInstance |
    ∃ x eta y u, I.toStochCapacityParams.IsTSFeasible x eta y u ∧
      I.toStochCapacityParams.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u ≤ (I.budget : ℝ)}

/-- Definitional unfolding of `twoStageCapDecisionLanguage`. -/
lemma twoStageCapDecisionLanguage_def :
    twoStageCapDecisionLanguage =
      {I : StochCapDecisionInstance |
        ∃ x eta y u, I.toStochCapacityParams.IsTSFeasible x eta y u ∧
          I.toStochCapacityParams.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u ≤ (I.budget : ℝ)} :=
  by rfl

/-- Existential membership characterization for `twoStageCapDecisionLanguage`. -/
lemma mem_twoStageCapDecisionLanguage_iff (I : StochCapDecisionInstance) :
    I ∈ twoStageCapDecisionLanguage ↔
      ∃ x eta y u, I.toStochCapacityParams.IsTSFeasible x eta y u ∧
        I.toStochCapacityParams.extensiveObj (fun n i ↦ (x n i : ℝ)) eta y u ≤ (I.budget : ℝ) :=
  by rfl

/-- Optimal-value characterization of `twoStageCapDecisionLanguage`: membership is equivalent to
`I.toStochCapacityParams.zTSR ≤ I.budget`. -/
@[simp, grind =]
theorem mem_twoStageCapDecisionLanguage_iff_zTSR_le (I : StochCapDecisionInstance) :
    I ∈ twoStageCapDecisionLanguage ↔ I.toStochCapacityParams.zTSR ≤ (I.budget : ℝ) := by
  rw [mem_twoStageCapDecisionLanguage_iff]
  refine ⟨fun ⟨x, eta, y, u, hf, hle⟩ ↦ (I.toStochCapacityParams.zTSR_le_of_feasible hf).trans hle,
    fun hz ↦ ?_⟩
  obtain ⟨x, eta, y, u, hf, heq⟩ := I.toStochCapacityParams.isLeast_zTSR_set.1
  exact ⟨x, eta, y, u, hf, heq.trans_le hz⟩

/-- Canonical binary encoding for `StochCapDecisionInstance` via `encodeBinaryNatList`. -/
def encodeStochCapDecision (I : StochCapDecisionInstance) : List Bool :=
  encodeBinaryNatList
    ([I.T, I.M, I.N, I.numNodes, I.root.val] ++
      (((List.finRange I.numNodes).flatMap fun n ↦
          [(I.stage n).val, (I.parent n).val] ++ nonnegRatTok (I.prob n)) ++
        (((List.finRange I.T).flatMap fun t ↦
            nonnegRatTok (I.lam t) ++ nonnegRatTok (I.alpha t)) ++
          detCapParamTail I.unitCap I.maintCost I.opCost I.demand I.budget)))

/-- Definitional unfolding of `encodeStochCapDecision`. -/
lemma encodeStochCapDecision_def (I : StochCapDecisionInstance) :
    encodeStochCapDecision I =
      encodeBinaryNatList
        ([I.T, I.M, I.N, I.numNodes, I.root.val] ++
          (((List.finRange I.numNodes).flatMap fun n ↦
              [(I.stage n).val, (I.parent n).val] ++ nonnegRatTok (I.prob n)) ++
            (((List.finRange I.T).flatMap fun t ↦
                nonnegRatTok (I.lam t) ++ nonnegRatTok (I.alpha t)) ++
              detCapParamTail I.unitCap I.maintCost I.opCost I.demand I.budget))) := by rfl

/-- Injectivity of `encodeStochCapDecision`. -/
theorem encodeStochCapDecision_injective : Function.Injective encodeStochCapDecision := by
  intro I₁ I₂ h
  rw [encodeStochCapDecision_def, encodeStochCapDecision_def] at h
  obtain ⟨hhead, hrest1⟩ := append_eq_of_length_eq (encodeBinaryNatList_injective h) rfl
  simp only [List.cons.injEq, and_true] at hhead
  obtain ⟨hT, hM, hN, hV, hroot⟩ := hhead
  cases I₁ with
  | mk T₁ M₁ N₁ V₁ hT₁ hM₁ hN₁ rt₁ st₁ pa₁ pr₁ hsr₁ hez₁ hpr₁ hsp₁ hpp₁ hprr₁ hscp₁
       mc₁ oc₁ uc₁ dm₁ lm₁ al₁ bg₁ hmc₁ hoc₁ huc₁ hdm₁ hlm₁ hal₁ =>
  cases I₂ with
  | mk T₂ M₂ N₂ V₂ hT₂ hM₂ hN₂ rt₂ st₂ pa₂ pr₂ hsr₂ hez₂ hpr₂ hsp₂ hpp₂ hprr₂ hscp₂
       mc₂ oc₂ uc₂ dm₂ lm₂ al₂ bg₂ hmc₂ hoc₂ huc₂ hdm₂ hlm₂ hal₂ =>
  dsimp only at hT hM hN hV hroot hrest1
  subst hT hM hN hV
  have hrt : rt₁ = rt₂ := Fin.ext hroot
  subst hrt
  have hlen_nodes (st : Fin V₁ → Fin T₁) (pa : Fin V₁ → Fin V₁) (pr : Fin V₁ → ℚ) :
      (((List.finRange V₁).flatMap fun n ↦
        [(st n).val, (pa n).val] ++ nonnegRatTok (pr n))).length = V₁ * 4 := by
    rw [length_flatMap_const _ 4 fun n _ ↦ ?_, List.length_finRange]
    rw [List.length_append, nonnegRatTok_length]; rfl
  obtain ⟨hnodes, hrest2⟩ := append_eq_of_length_eq hrest1
    ((hlen_nodes st₁ pa₁ pr₁).trans (hlen_nodes st₂ pa₂ pr₂).symm)
  have hnode_eq := flatMap_eq_of_const_length (m := 4)
    (fun _ _ ↦ by rw [List.length_append, nonnegRatTok_length]; rfl)
    (fun _ _ ↦ by rw [List.length_append, nonnegRatTok_length]; rfl)
    hnodes
  have hst : st₁ = st₂ := funext fun n ↦ Fin.ext <| by
    have hn := (append_eq_of_length_eq (hnode_eq n (List.mem_finRange n)) rfl).1
    exact (List.cons.inj hn).1
  have hpa : pa₁ = pa₂ := funext fun n ↦ Fin.ext <| by
    have hn := (append_eq_of_length_eq (hnode_eq n (List.mem_finRange n)) rfl).1
    exact (List.cons.inj (List.cons.inj hn).2).1
  have hpr : pr₁ = pr₂ := funext fun n ↦ by
    have hn := (append_eq_of_length_eq (hnode_eq n (List.mem_finRange n)) rfl).2
    exact nonnegRatTok_injective (hpp₁ n).le (hpp₂ n).le hn
  subst hst hpa hpr
  have hlen_risk (lm al : Fin T₁ → ℚ) :
      (((List.finRange T₁).flatMap fun t ↦
        nonnegRatTok (lm t) ++ nonnegRatTok (al t))).length = T₁ * 4 := by
    rw [length_flatMap_const _ 4 fun _ _ ↦ ?_, List.length_finRange]
    rw [List.length_append, nonnegRatTok_length, nonnegRatTok_length]
  obtain ⟨hrisk, htail⟩ := append_eq_of_length_eq hrest2
    ((hlen_risk lm₁ al₁).trans (hlen_risk lm₂ al₂).symm)
  have hrisk_eq := flatMap_eq_of_const_length (m := 4)
    (fun _ _ ↦ by rw [List.length_append, nonnegRatTok_length, nonnegRatTok_length])
    (fun _ _ ↦ by rw [List.length_append, nonnegRatTok_length, nonnegRatTok_length])
    hrisk
  have hlm : lm₁ = lm₂ := funext fun t ↦ by
    have ht := (append_eq_of_length_eq (hrisk_eq t (List.mem_finRange t))
      (by rw [nonnegRatTok_length, nonnegRatTok_length])).1
    exact nonnegRatTok_injective (hlm₁ t).1 (hlm₂ t).1 ht
  have hal : al₁ = al₂ := funext fun t ↦ by
    have ht := (append_eq_of_length_eq (hrisk_eq t (List.mem_finRange t))
      (by rw [nonnegRatTok_length, nonnegRatTok_length])).2
    exact nonnegRatTok_injective (hal₁ t).1.le (hal₂ t).1.le ht
  subst hlm hal
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := detCapParamTail_injective
    (fun t i ↦ (huc₁ t i).le) (fun t i ↦ (huc₂ t i).le)
    hmc₁ hmc₂ hoc₁ hoc₂ hdm₁ hdm₂ htail
  rfl

/-! ### Single-Scenario Karp Reduction from Deterministic to Stochastic Capacity Planning -/

/-- Polynomial-time single-scenario Karp reduction embedding a deterministic capacity planning
instance `D` into `StochCapDecisionInstance` on the `D.T`-node chain scenario tree with `λ_t = 0`
and `α_t = 1/2`. -/
def detCapToStochCap (D : DetCapDecisionInstance) : StochCapDecisionInstance where
  T := D.T
  M := D.M
  N := D.N
  numNodes := D.T
  hT := D.hT
  hM := D.hM
  hN := D.hN
  root := ⟨0, D.hT⟩
  stage := id
  parent := fun t ↦ if h : t.val = 0 then ⟨0, D.hT⟩ else ⟨t.val - 1, by omega⟩
  prob := fun _ ↦ 1
  stage_root := rfl
  eq_root_of_stage_zero := fun _ hn ↦ Fin.ext hn
  parent_root := by simp
  stage_parent := fun n hn ↦ by
    have h0 : n.val ≠ 0 := fun h ↦ hn (Fin.ext h)
    simp only [h0, ↓reduceDIte, id_eq]; omega
  prob_pos := fun _ ↦ zero_lt_one
  prob_root := rfl
  sum_children_prob := fun n hn ↦ by
    have hfilt : Finset.univ.filter
        (fun m : Fin D.T ↦ m ≠ ⟨0, D.hT⟩ ∧
          (if h : m.val = 0 then (⟨0, D.hT⟩ : Fin D.T) else ⟨m.val - 1, by omega⟩) = n) =
        {⟨n.val + 1, hn⟩} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hm0 : m.val = 0
      · simp only [hm0, ↓reduceDIte]
        exact ⟨fun ⟨hne, _⟩ ↦ absurd (Fin.ext hm0) hne,
          fun heq ↦ absurd (congrArg Fin.val heq) (by simp [hm0])⟩
      · simp only [hm0, ↓reduceDIte]
        refine ⟨fun ⟨_, hp⟩ ↦ Fin.ext (by have := congrArg Fin.val hp; dsimp at this ⊢; omega),
          fun heq ↦ ⟨fun h ↦ hm0 (congrArg Fin.val h),
            Fin.ext (by have := congrArg Fin.val heq; dsimp at this ⊢; omega)⟩⟩
    rw [hfilt, Finset.sum_singleton]
  maintCost := D.maintCost
  opCost := D.opCost
  unitCap := D.unitCap
  demand := D.demand
  lam := fun _ ↦ 0
  alpha := fun _ ↦ 1 / 2
  budget := D.budget
  maintCost_nonneg := D.maintCost_nonneg
  opCost_nonneg := D.opCost_nonneg
  unitCap_pos := D.unitCap_pos
  demand_nonneg := D.demand_nonneg
  lam_mem := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  alpha_mem := fun _ ↦ ⟨by norm_num, by norm_num⟩

private lemma scenarioTree_ext {T : ℕ} {V : Type*} [Fintype V]
    {t₁ t₂ : ScenarioTree T V} (hroot : t₁.root = t₂.root)
    (hstage : t₁.stage = t₂.stage) (hparent : t₁.parent = t₂.parent)
    (hprob : t₁.prob = t₂.prob) : t₁ = t₂ := by
  cases t₁; cases t₂
  dsimp only at hroot hstage hparent hprob
  subst hroot hstage hparent hprob
  rfl

private lemma zMSR_zTSR_congr_tree {T M N : ℕ} {V : Type*} [Fintype V]
    {t₁ t₂ : ScenarioTree T V} (ht : t₁ = t₂)
    (P₁ : StochCapacityParams T M N t₁) (P₂ : StochCapacityParams T M N t₂)
    (hm : P₁.maintCost = P₂.maintCost) (ho : P₁.opCost = P₂.opCost)
    (hu : P₁.unitCap = P₂.unitCap) (hd : P₁.demand = P₂.demand)
    (hl : P₁.lam = P₂.lam) (ha : P₁.alpha = P₂.alpha) :
    P₁.zMSR = P₂.zMSR ∧ P₁.zTSR = P₂.zTSR := by
  subst ht
  have hP : P₁ = P₂ := by
    cases P₁; cases P₂
    dsimp only at hm ho hu hd hl ha
    subst hm ho hu hd hl ha
    rfl
  rw [hP]
  exact ⟨rfl, rfl⟩

private lemma detCapToStochCap_zMSR_zTSR_eq_detOpt (D : DetCapDecisionInstance) :
    (detCapToStochCap D).toStochCapacityParams.zMSR = D.toDetCapacityParams.detOpt ∧
      (detCapToStochCap D).toStochCapacityParams.zTSR = D.toDetCapacityParams.detOpt := by
  have htree : (detCapToStochCap D).toScenarioTree = chainScenarioTree D.T D.hT :=
    scenarioTree_ext rfl rfl rfl (funext fun _ ↦ Rat.cast_one)
  let P_st := D.toDetCapacityParams.toStochCapacityParams D.hT D.hM D.hN
    (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (fun _ ↦ 1 / 2) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
  obtain ⟨hms, hts⟩ := zMSR_zTSR_congr_tree htree (detCapToStochCap D).toStochCapacityParams P_st
    rfl rfl rfl rfl (funext fun _ ↦ Rat.cast_zero)
    (funext fun _ ↦ by change ((1 / 2 : ℚ) : ℝ) = 1 / 2; norm_num)
  exact ⟨hms.trans (zMSR_chainScenarioTree_eq_detOpt P_st),
    hts.trans (zTSR_chainScenarioTree_eq_detOpt P_st)⟩

/-- Exact soundness and completeness of `detCapToStochCap` for `multistageCapDecisionLanguage`. -/
theorem detCapToStochCap_mem_multistage_iff (D : DetCapDecisionInstance) :
    detCapToStochCap D ∈ multistageCapDecisionLanguage ↔ D ∈ detCapDecisionLanguage := by
  rw [mem_multistageCapDecisionLanguage_iff_zMSR_le, mem_detCapDecisionLanguage_iff_detOpt_le,
    (detCapToStochCap_zMSR_zTSR_eq_detOpt D).1]
  rfl

/-- Exact soundness and completeness of `detCapToStochCap` for `twoStageCapDecisionLanguage`. -/
theorem detCapToStochCap_mem_twoStage_iff (D : DetCapDecisionInstance) :
    detCapToStochCap D ∈ twoStageCapDecisionLanguage ↔ D ∈ detCapDecisionLanguage := by
  rw [mem_twoStageCapDecisionLanguage_iff_zTSR_le, mem_detCapDecisionLanguage_iff_detOpt_le,
    (detCapToStochCap_zMSR_zTSR_eq_detOpt D).2]
  rfl

/-- `detCapToStochCap` is computable in polynomial time from `encodeDetCapDecision` to
`encodeStochCapDecision`. -/
theorem computableInPolyTime_detCapToStochCap :
    ComputableInPolyTime encodeDetCapDecision encodeStochCapDecision detCapToStochCap := by
  let eid := (id : List Bool → List Bool)
  have hfL : ComputableInPolyTime encodeDetCapDecision eid encodeDetCapDecision :=
    (computableInPolyTime_id eid).reencode fun _ ↦ rfl
  have hfB : ComputableInPolyTime encodeDetCapDecision unaryUnit
      (fun D ↦ (encodeDetCapDecision D).length) :=
    computableInPolyTime_length encodeDetCapDecision
  have htail_le : ∀ D : DetCapDecisionInstance,
      3 + (detCapParamTail D.unitCap D.maintCost D.opCost D.demand D.budget).length ≤
        (encodeDetCapDecision D).length ∧
      D.T < (encodeDetCapDecision D).length := fun D ↦ by
    rw [encodeDetCapDecision_def]
    let tail := detCapParamTail D.unitCap D.maintCost D.opCost D.demand D.budget
    change 3 + tail.length ≤ (encodeBinaryNatList ([D.T, D.M, D.N] ++ tail)).length ∧
      D.T < (encodeBinaryNatList ([D.T, D.M, D.N] ++ tail)).length
    have h2 := two_mul_length_le_encodeBinaryNatList ([D.T, D.M, D.N] ++ tail)
    rw [List.length_append] at h2
    simp only [List.length_cons, List.length_nil] at h2
    have hT_le : D.T ≤ tail.length := by
      dsimp only [tail, detCapParamTail]
      rw [List.length_append, List.length_append]
      have hop_len : (((List.finRange D.T).flatMap fun t ↦
          (List.finRange D.M).flatMap fun i ↦
            (List.finRange D.N).flatMap fun j ↦ nonnegRatTok (D.opCost t i j))).length =
          D.T * (D.M * (D.N * 2)) := by
        rw [length_flatMap_const _ (D.M * (D.N * 2)) fun _ _ ↦ ?_, List.length_finRange]
        rw [length_flatMap_const _ (D.N * 2) fun _ _ ↦ ?_, List.length_finRange]
        rw [length_flatMap_const _ 2 fun _ _ ↦ nonnegRatTok_length _, List.length_finRange]
      rw [hop_len]
      have hMN : 1 ≤ D.M * (D.N * 2) := Nat.mul_pos D.hM (Nat.mul_pos D.hN (by decide))
      have hTmul : D.T * 1 ≤ D.T * (D.M * (D.N * 2)) := Nat.mul_le_mul_left D.T hMN
      omega
    omega
  have hT : ComputableInPolyTime encodeDetCapDecision unaryUnit (fun D ↦ D.T) :=
    computableInPolyTime_extractBoundedToken (fun D : DetCapDecisionInstance ↦ D.T) 0
      (fun D ↦ by rw [encodeDetCapDecision_def, flatMap_slicePairStep_eq]; rfl)
      (fun D ↦ (htail_le D).2)
  have hHead := papp (computableInPolyTime_slicePairStep false hfL (pconst 0) (pconst 3))
    (papp (computableInPolyTime_slicePairStep false hfL (pconst 0) (pconst 1))
      (pconst (eb := eid) (encodeBinaryNatList [0])))
  have hNodes := hT.build_flatMap_bool
    (papp (psnd.comp computableInPolyTime_encodeBinaryNatSingleton)
      (papp ((psub psnd (pconst 1)).comp computableInPolyTime_encodeBinaryNatSingleton)
        (pconst (eb := eid) (encodeBinaryNatList [1, 1]))))
  have hRisk := hT.build_flatMap_bool (pconst (eb := eid) (encodeBinaryNatList [0, 1, 1, 2]))
  have hTail := computableInPolyTime_slicePairStep false hfL (pconst 3) hfB
  refine computableInPolyTime_of_encode_eq
    (papp hHead (papp hNodes (papp hRisk hTail)))
    fun D ↦ ?_
  dsimp only [Function.comp_apply]
  rw [encodeStochCapDecision_def, encodeBinaryNatList_append]
  have hHeadEq :
      encodeBinaryNatList
        [(detCapToStochCap D).T, (detCapToStochCap D).M, (detCapToStochCap D).N,
          (detCapToStochCap D).numNodes, (detCapToStochCap D).root.val] =
      (List.range ((encodeDetCapDecision D).length / 2)).flatMap
        (slicePairStep false (encodeDetCapDecision D) 0 3) ++
        ((List.range ((encodeDetCapDecision D).length / 2)).flatMap
          (slicePairStep false (encodeDetCapDecision D) 0 1) ++
          encodeBinaryNatList [0]) := by
    rw [encodeDetCapDecision_def, flatMap_slicePairStep_eq, flatMap_slicePairStep_eq]
    change encodeBinaryNatList ([D.T, D.M, D.N] ++ ([D.T] ++ [0])) = _
    rw [encodeBinaryNatList_append, encodeBinaryNatList_append]
    rfl
  rw [hHeadEq]
  congr 1
  rw [encodeBinaryNatList_append, encodeBinaryNatList_append]
  congr 1
  · rw [encodeBinaryNatList_flatMap]
    change (List.finRange D.T).flatMap (fun n : Fin D.T ↦
        encodeBinaryNatList
          ([n.val, ((detCapToStochCap D).parent n).val] ++ nonnegRatTok 1)) = _
    have hpar_val : ∀ n : Fin D.T, ((detCapToStochCap D).parent n).val = n.val - 1 := fun n ↦ by
      dsimp only [detCapToStochCap]
      by_cases hn0 : n.val = 0 <;> simp only [hn0, ↓reduceDIte, Nat.zero_sub]
    have hnode_step : ∀ n : Fin D.T,
        encodeBinaryNatList ([n.val, ((detCapToStochCap D).parent n).val] ++ nonnegRatTok 1) =
          encodeBinaryNatList [n.val] ++
            (encodeBinaryNatList [n.val - 1] ++ encodeBinaryNatList [1, 1]) := fun n ↦ by
      rw [hpar_val n, nonnegRatTok_one]
      change encodeBinaryNatList ([n.val] ++ ([n.val - 1] ++ [1, 1])) = _
      rw [encodeBinaryNatList_append, encodeBinaryNatList_append]
    simp_rw [hnode_step]
    rw [← map_val_finRange_eq D.T, List.flatMap_map]
  · congr 1
    · dsimp only [detCapToStochCap]
      rw [encodeBinaryNatList_flatMap]
      have hrisk_step :
          encodeBinaryNatList (nonnegRatTok 0 ++ nonnegRatTok (1 / 2)) =
            encodeBinaryNatList [0, 1, 1, 2] := by
        rw [nonnegRatTok_zero, nonnegRatTok_half]
        rfl
      simp_rw [hrisk_step]
      rw [← map_val_finRange_eq D.T, List.flatMap_map]
    · dsimp only [detCapToStochCap]
      rw [encodeDetCapDecision_def, flatMap_slicePairStep_eq]
      let tail := detCapParamTail D.unitCap D.maintCost D.opCost D.demand D.budget
      have hdrop : ([D.T, D.M, D.N] ++ tail).drop 3 = tail := rfl
      rw [hdrop, List.take_of_length_le]
      · congr 1
        exact (flatMap_singleton_eq tail).symm
      · have hbd := (htail_le D).1
        rw [encodeDetCapDecision_def] at hbd
        dsimp only [tail]
        omega

/-- Polynomial-time many-one reduction
`detCapDecisionLanguage ≤_m^p multistageCapDecisionLanguage`. -/
theorem polyTimeManyOneReducible_detCap_multistageCap :
    PolyTimeManyOneReducible encodeDetCapDecision encodeStochCapDecision
      detCapDecisionLanguage multistageCapDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨detCapToStochCap, computableInPolyTime_detCapToStochCap,
      fun D ↦ (detCapToStochCap_mem_multistage_iff D).symm⟩

/-- Polynomial-time many-one reduction
`detCapDecisionLanguage ≤_m^p twoStageCapDecisionLanguage`. -/
theorem polyTimeManyOneReducible_detCap_twoStageCap :
    PolyTimeManyOneReducible encodeDetCapDecision encodeStochCapDecision
      detCapDecisionLanguage twoStageCapDecisionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨detCapToStochCap, computableInPolyTime_detCapToStochCap,
      fun D ↦ (detCapToStochCap_mem_twoStage_iff D).symm⟩

/-- Unconditional $\mathrm{NP}$-hardness of the risk-averse multistage stochastic capacity planning
decision problem (`multistageCapDecisionLanguage`). -/
theorem isNPHard_multistageCapDecisionLanguage :
    IsNPHard encodeStochCapDecision multistageCapDecisionLanguage :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_minKnapsack.trans
      polyTimeManyOneReducible_minKnapsack_detCap).trans
        polyTimeManyOneReducible_detCap_multistageCap)

/-- Unconditional $\mathrm{NP}$-hardness of the risk-averse two-stage stochastic capacity planning
decision problem (`twoStageCapDecisionLanguage`). -/
theorem isNPHard_twoStageCapDecisionLanguage :
    IsNPHard encodeStochCapDecision twoStageCapDecisionLanguage :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_minKnapsack.trans
      polyTimeManyOneReducible_minKnapsack_detCap).trans
        polyTimeManyOneReducible_detCap_twoStageCap)

/-- Joint $\mathrm{NP}$-hardness statement for the deterministic capacity planning problem and its
risk-averse multistage and two-stage stochastic counterparts. -/
theorem isNPHard_capacityPlanningModels :
    IsNPHard encodeDetCapDecision detCapDecisionLanguage ∧
      IsNPHard encodeStochCapDecision multistageCapDecisionLanguage ∧
      IsNPHard encodeStochCapDecision twoStageCapDecisionLanguage :=
  ⟨isNPHard_detCapDecisionLanguage,
    isNPHard_multistageCapDecisionLanguage,
    isNPHard_twoStageCapDecisionLanguage⟩

/-! ### Branching Risk-Averse Separation Witness -/

private def branchingRiskAverseInstance : StochCapDecisionInstance where
  T := 2
  M := 1
  N := 1
  numNodes := 3
  hT := by decide
  hM := Nat.one_pos
  hN := Nat.one_pos
  root := 0
  stage := fun n ↦ if n.val = 0 then 0 else 1
  parent := fun _ ↦ 0
  prob := fun n ↦ if n.val = 0 then 1 else 1 / 2
  stage_root := rfl
  eq_root_of_stage_zero := fun n hn ↦ by
    fin_cases n <;> first | rfl | exact absurd hn (by decide)
  parent_root := rfl
  stage_parent := fun n hn ↦ by
    fin_cases n
    · exact absurd rfl hn
    · rfl
    · rfl
  prob_pos := fun n ↦ by fin_cases n <;> norm_num
  prob_root := rfl
  sum_children_prob := fun n hn ↦ by
    fin_cases n
    · have hflt : Finset.univ.filter (fun m : Fin 3 ↦ m ≠ 0 ∧ (0 : Fin 3) = 0) = {1, 2} := by
        decide
      dsimp
      rw [hflt, Finset.sum_pair (by decide)]
      norm_num
    · exact absurd hn (by decide)
    · exact absurd hn (by decide)
  maintCost := fun _ _ ↦ 100
  opCost := fun _ _ _ ↦ 10
  unitCap := fun _ _ ↦ 50
  demand := fun n _ ↦ if n.val = 0 then 0 else if n.val = 1 then 50 else 150
  lam := fun _ ↦ 1 / 2
  alpha := fun _ ↦ 1 / 2
  budget := 1500
  maintCost_nonneg := fun _ _ ↦ by norm_num
  opCost_nonneg := fun _ _ _ ↦ by norm_num
  unitCap_pos := fun _ _ ↦ by norm_num
  demand_nonneg := fun n _ ↦ by fin_cases n <;> norm_num
  lam_mem := fun _ ↦ ⟨by norm_num, by norm_num⟩
  alpha_mem := fun _ ↦ ⟨by norm_num, by norm_num⟩

private lemma branchingRiskAverseInstance_zMSR_le_and_lt_zTSR :
    branchingRiskAverseInstance.toStochCapacityParams.zMSR ≤ 1500 ∧
      1550 ≤ branchingRiskAverseInstance.toStochCapacityParams.zTSR := by
  let tree : ScenarioTree 2 (Fin 3) := branchingRiskAverseInstance.toScenarioTree
  let P : StochCapacityParams 2 1 1 tree := branchingRiskAverseInstance.toStochCapacityParams
  change P.zMSR ≤ 1500 ∧ 1550 ≤ P.zTSR
  have hroot : tree.root = 0 := rfl
  have hpar : ∀ n : Fin 3, tree.parent n = 0 := fun _ ↦ rfl
  have hp0 : tree.prob 0 = 1 := by change ((1 : ℚ) : ℝ) = 1; norm_num
  have hp1 : tree.prob 1 = 1 / 2 := by change ((1 / 2 : ℚ) : ℝ) = 1 / 2; norm_num
  have hp2 : tree.prob 2 = 1 / 2 := by change ((1 / 2 : ℚ) : ℝ) = 1 / 2; norm_num
  have hmaint : ∀ t i, P.maintCost t i = 100 := fun _ _ ↦ by change ((100 : ℚ) : ℝ) = 100; norm_num
  have hop : ∀ t i j, P.opCost t i j = 10 := fun _ _ _ ↦ by change ((10 : ℚ) : ℝ) = 10; norm_num
  have hcap : ∀ t i, P.unitCap t i = 50 := fun _ _ ↦ by change ((50 : ℚ) : ℝ) = 50; norm_num
  have hdem0 : P.demand 0 0 = 0 := by change ((0 : ℚ) : ℝ) = 0; norm_num
  have hdem1 : P.demand 1 0 = 50 := by change ((50 : ℚ) : ℝ) = 50; norm_num
  have hdem2 : P.demand 2 0 = 150 := by change ((150 : ℚ) : ℝ) = 150; norm_num
  have hlam : ∀ t, P.lam t = 1 / 2 := fun _ ↦ by change ((1 / 2 : ℚ) : ℝ) = 1 / 2; norm_num
  have halp : ∀ t, P.alpha t = 1 / 2 := fun _ ↦ by change ((1 / 2 : ℚ) : ℝ) = 1 / 2; norm_num
  have hanc0 : tree.ancestors 0 = {0} := tree.ancestors_root
  have hanc1 : tree.ancestors 1 = {1, 0} := by
    rw [tree.ancestors_eq_insert_of_ne_root (by decide : (1 : Fin 3) ≠ 0)]
    change insert (1 : Fin 3) (tree.ancestors 0) = {1, 0}
    rw [hanc0]
  have hanc2 : tree.ancestors 2 = {2, 0} := by
    rw [tree.ancestors_eq_insert_of_ne_root (by decide : (2 : Fin 3) ≠ 0)]
    change insert (2 : Fin 3) (tree.ancestors 0) = {2, 0}
    rw [hanc0]
  have hex_eval : ∀ (x : Fin 3 → Fin 1 → ℝ) (eta : Fin 3 → ℝ)
      (y : Fin 3 → Fin 1 → Fin 1 → ℝ) (u : Fin 3 → ℝ),
      P.extensiveObj x eta y u =
        100 * x 0 0 + 10 * y 0 0 0 + (1 / 2) * eta 0 +
          (1 / 2) * (50 * (x 1 0 + x 0 0) + 5 * y 1 0 0 + u 1) +
          (1 / 2) * (50 * (x 2 0 + x 0 0) + 5 * y 2 0 0 + u 2) := fun x eta y u ↦ by
    rw [P.extensiveObj_def, Fin.sum_univ_three]
    have htm0 : P.tildeMaint 0 0 = 100 := by rw [← hroot, P.tildeMaint_root 0, hmaint]
    have htm1 : P.tildeMaint 1 0 = 50 := by
      rw [P.tildeMaint_of_ne_root (by decide : (1 : Fin 3) ≠ 0), hlam, hmaint]; norm_num
    have htm2 : P.tildeMaint 2 0 = 50 := by
      rw [P.tildeMaint_of_ne_root (by decide : (2 : Fin 3) ≠ 0), hlam, hmaint]; norm_num
    have hto0 : P.tildeOp 0 0 0 = 10 := by rw [← hroot, P.tildeOp_root 0 0, hop]
    have hto1 : P.tildeOp 1 0 0 = 5 := by
      rw [P.tildeOp_of_ne_root (by decide : (1 : Fin 3) ≠ 0), hlam, hop]; norm_num
    have hto2 : P.tildeOp 2 0 0 = 5 := by
      rw [P.tildeOp_of_ne_root (by decide : (2 : Fin 3) ≠ 0), hlam, hop]; norm_num
    have htl0 : P.tildeLam 0 = 1 / 2 := by
      rw [P.tildeLam_of_lt (by decide : (tree.stage 0).val + 1 < 2), hlam]
    have htl1 : P.tildeLam 1 = 0 :=
      P.tildeLam_of_mem_leaves (tree.mem_leaves_iff.mpr rfl)
    have htl2 : P.tildeLam 2 = 0 :=
      P.tildeLam_of_mem_leaves (tree.mem_leaves_iff.mpr rfl)
    have hta0 : P.tildeAlpha 0 = 0 := P.tildeAlpha_root
    have hta1 : P.tildeAlpha 1 = 1 := by
      rw [P.tildeAlpha_of_ne_root (by decide : (1 : Fin 3) ≠ 0), hlam, halp]; norm_num
    have hta2 : P.tildeAlpha 2 = 1 := by
      rw [P.tildeAlpha_of_ne_root (by decide : (2 : Fin 3) ≠ 0), hlam, halp]; norm_num
    simp only [Fin.sum_univ_one, hanc0, hanc1, hanc2, Finset.sum_singleton,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 0),
      Finset.sum_pair (by decide : (2 : Fin 3) ≠ 0),
      htm0, htm1, htm2, hto0, hto1, hto2, htl0, htl1, htl2, hta0, hta1, hta2, hp0, hp1, hp2]
    ring
  refine ⟨?_, ?_⟩
  · let xMS : Fin 3 → Fin 1 → ℤ := fun n _ ↦ if n.val = 0 then 0 else if n.val = 1 then 1 else 3
    let etaMS : Fin 3 → ℝ := fun n ↦ if n.val = 0 then 600 else 0
    let y0 : Fin 3 → Fin 1 → Fin 1 → ℝ :=
      fun n _ _ ↦ if n.val = 0 then 0 else if n.val = 1 then 50 else 150
    let uMS : Fin 3 → ℝ := fun n ↦ if n.val = 2 then 1200 else 0
    have hfin3 : ∀ (Q : Fin 3 → Prop), Q 0 → Q 1 → Q 2 → ∀ n, Q n := by
      intro Q h0 h1 h2 n
      fin_cases n
      · exact h0
      · exact h1
      · exact h2
    have hfeas : P.IsMSFeasible xMS etaMS y0 uMS := by
      refine ⟨fun n j ↦ ?_, fun n i ↦ ?_, ?_, fun n _ ↦ ?_, fun n _ _ ↦ ?_,
        fun n _ ↦ ?_⟩
      · rw [Fin.eq_zero j, Fin.sum_univ_one]
        refine hfin3 (fun m ↦ y0 m 0 0 = P.demand m 0)
          hdem0.symm hdem1.symm hdem2.symm n
      · rw [Fin.eq_zero i, P.reqCap_def, Fin.sum_univ_one, hcap]
        refine hfin3 (fun m ↦ y0 m 0 0 / 50 ≤ ∑ k ∈ tree.ancestors m, (xMS k 0 : ℝ)) ?_ ?_ ?_ n
        · rw [hanc0, Finset.sum_singleton]; dsimp [y0, xMS]; norm_num
        · rw [hanc1, Finset.sum_pair (by decide)]; dsimp [y0, xMS]; norm_num
        · rw [hanc2, Finset.sum_pair (by decide)]; dsimp [y0, xMS]; norm_num
      · refine hfin3 (fun m ↦ m ≠ tree.root →
            P.nodeStageCost (fun k i ↦ (xMS k i : ℝ)) y0 m ≤ uMS m + etaMS (tree.parent m))
          ?_ ?_ ?_
        · intro hn; exact absurd rfl hn
        · intro _
          rw [P.nodeStageCost_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
            hmaint, hop, hpar, hanc1, Finset.sum_pair (by decide)]
          dsimp [xMS, y0, uMS, etaMS]
          norm_num
        · intro _
          rw [P.nodeStageCost_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
            hmaint, hop, hpar, hanc2, Finset.sum_pair (by decide)]
          dsimp [xMS, y0, uMS, etaMS]
          norm_num
      · fin_cases n <;> (dsimp [xMS]; norm_num)
      · fin_cases n <;> (dsimp [y0]; norm_num)
      · fin_cases n <;> (dsimp [uMS]; norm_num)
    calc P.zMSR ≤ P.extensiveObj (fun n i ↦ (xMS n i : ℝ)) etaMS y0 uMS :=
          P.zMSR_le_of_feasible hfeas
      _ = 1500 := by rw [hex_eval]; dsimp [xMS, etaMS, y0, uMS]; norm_num
  · obtain ⟨x, eta, y, u, ⟨hfeas, hconst⟩, heq⟩ := P.isLeast_zTSR_set.1
    rw [← heq, hex_eval]
    have hy0 : y 0 0 0 = 0 := by
      have h := hfeas.1 0 0; rw [Fin.sum_univ_one, hdem0] at h; exact h
    have hy1 : y 1 0 0 = 50 := by
      have h := hfeas.1 1 0; rw [Fin.sum_univ_one, hdem1] at h; exact h
    have hy2 : y 2 0 0 = 150 := by
      have h := hfeas.1 2 0; rw [Fin.sum_univ_one, hdem2] at h; exact h
    have hcap2 : (3 : ℝ) ≤ (x 2 0 : ℝ) + (x 0 0 : ℝ) := by
      have hc := hfeas.2.1 2 0
      rw [P.reqCap_def, Fin.sum_univ_one, hy2, hanc2, Finset.sum_pair (by decide), hcap] at hc
      dsimp only at hc
      linarith
    have hx12 : (x 1 0 : ℝ) = (x 2 0 : ℝ) :=
      congrFun (hconst 1 1 2 (tree.mem_stageNodes_iff.mpr rfl)
        (tree.mem_stageNodes_iff.mpr rfl)) 0
    have hcost2 : 100 * ((x 2 0 : ℝ) + (x 0 0 : ℝ)) + 1500 ≤ u 2 + eta 0 := by
      have hc := hfeas.2.2.1 2 (by decide)
      rw [P.nodeStageCost_def, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
        hanc2, Finset.sum_pair (by decide), hy2, hmaint, hop, hpar] at hc
      linarith
    have hx0_nn : (0 : ℝ) ≤ (x 0 0 : ℝ) := hfeas.2.2.2.1 0 0
    have hu1_nn : 0 ≤ u 1 := hfeas.2.2.2.2.2 1 (by decide)
    rw [hy0, hy1, hy2, hx12]
    linarith

/-- Non-vacuity and separation on a genuine two-stage branching scenario tree (`numNodes = 3`) with
strictly risk-averse parameters (`λ_t = 1/2`, `α_t = 1/2`): exhibits an instance belonging to
`multistageCapDecisionLanguage` (`zMSR ≤ budget`) while outside `twoStageCapDecisionLanguage`
(`budget < zTSR`), proving `multistageCapDecisionLanguage ≠ twoStageCapDecisionLanguage`. -/
theorem exists_branching_riskAverse_stochCapDecision_separation :
    (∃ I : StochCapDecisionInstance,
      I.T = 2 ∧ I.numNodes = 3 ∧
      (∀ t, I.lam t = 1 / 2 ∧ I.alpha t = 1 / 2) ∧
      I ∈ multistageCapDecisionLanguage ∧
      I ∉ twoStageCapDecisionLanguage) ∧
    multistageCapDecisionLanguage ≠ twoStageCapDecisionLanguage := by
  let I := branchingRiskAverseInstance
  obtain ⟨hms_le, hts_ge⟩ := branchingRiskAverseInstance_zMSR_le_and_lt_zTSR
  have hb : (I.budget : ℝ) = 1500 := by change ((1500 : ℚ) : ℝ) = 1500; norm_num
  have hmem : I ∈ multistageCapDecisionLanguage := by
    rw [mem_multistageCapDecisionLanguage_iff_zMSR_le, hb]; exact hms_le
  have hnotMem : I ∉ twoStageCapDecisionLanguage := by
    rw [mem_twoStageCapDecisionLanguage_iff_zTSR_le, hb]; linarith
  refine ⟨⟨I, rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩, hmem, hnotMem⟩, fun heq ↦ hnotMem (heq ▸ hmem)⟩

end Papers.arxiv_2411_01370
