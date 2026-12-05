module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Goh, "The Overlap Gap Property limits
   limit swapping in the QAOA", arXiv:2404.06087, https://arxiv.org/abs/2404.06087, DOI:
   https://doi.org/10.2478/qic-2025-0018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06087.Refutation
public import Papers.arxiv_2404_06087.RefutationHelpers

import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case-2 Refutation of Theorem `thm:algo_limit` (Random Signs, Every `q ≥ 2`)

This module constructs the parameter-independent `2`-local isomorphism-invariant algorithm
`regularityGatedActiveMajority` and proves `refute_thm_algo_limit_random_signs`: under i.i.d.
uniform random signs `J_e ∈ {-1, +1}` for every `q ≥ 2` (including even `q ≥ 4`),
`regularityGatedActiveMajority` achieves expected satisfied fraction at least
`1/2 + q / (2^(q+1) √3 √D)` on every `D`-regular hypergraph (`1 ≤ D`), while on `G^q_{ER}(n, p)`
it achieves at most `1/2 + 4 q / λ` (so the spin-glass advantage `√λ (E[Cost] / E[|E|] - 1/2)`
vanishes as `λ → ∞` on ER yet stays bounded away from `0` uniformly in `D` on regular hypergraphs).
-/

open Finset TauCeti Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2404_06087

public section

/-! ### Algorithm 2: `regularityGatedActiveMajority` and Random-Sign Refutation -/

/-- Build a `SignedHypergraph n q` from a hypergraph `H` and a sign table `J : QEdge n q → Bool`. -/
def signedOf {n q : ℕ} (H : UniformHypergraph q (Fin n)) (J : QEdge n q → Bool) :
    SignedHypergraph n q where
  graph := H
  weights := fun e ↦ by
    classical exact if he : e ∈ H.edges then J ⟨e, H.edge_card e he⟩ else false
  weights_off_edges := by classical intro e he; simp [he]

/-- The set of incident edges of `v` whose other `q - 1` vertices are all frozen
(`(ω w).1 = false`). -/
def activeClauseSet {n q : ℕ} (H : UniformHypergraph q (Fin n)) (ω : Fin n → Bool × Bool)
    (v : Fin n) : Finset (Finset (Fin n)) :=
  H.edges.filter (fun e ↦ v ∈ e ∧ ∀ w ∈ e, w ≠ v → (ω w).1 = false)

/-- Majority vote score at vertex `v` over `activeClauseSet G.graph ω v`. -/
noncomputable def activeMajorityScore {n q : ℕ} (G : SignedHypergraph n q)
    (ω : Fin n → Bool × Bool) (v : Fin n) : ℝ :=
  ∑ e ∈ activeClauseSet G.graph ω v,
    spinSign (G.weights e) * ∏ w ∈ e.erase v, spinSign (ω w).2

/-- Deterministic spin output of `regularityGatedActiveMajority` given i.i.d. uniform vertex coins
`ω : Fin n → Bool × Bool` (`(active, base)`). -/
noncomputable def activeMajoritySpin {n q : ℕ} (G : SignedHypergraph n q)
    (ω : Fin n → Bool × Bool) : SpinString n := fun v ↦ by
  classical
  exact if (ω v).1 = true ∧ passesRegGate G.graph v then
    let sc := activeMajorityScore G ω v
    if 0 < sc then true else if sc < 0 then false else (ω v).2
  else (ω v).2

/-- Parameter-independent `2`-local isomorphism-invariant algorithm for random-sign
Max-`q`-XORSAT (`main.tex:329-332`): each vertex flips independent uniform `(active, base)` coins;
an active vertex passing `passesRegGate G.graph v` outputs the majority sign of its frozen-neighbor
clauses, while frozen or non-regular-gate vertices output `base`. -/
noncomputable def regularityGatedActiveMajority {n q : ℕ} (G : SignedHypergraph n q) :
    PMF (SpinString n) :=
  (uniformOfFintype (Fin n → Bool × Bool)).map (activeMajoritySpin G)

/-- `activeMajoritySpin G ω v` depends only on `G.ballSubgraph L 2` (for `v ∈ L`) and on
`(ω w)_{w ∈ pBallVerts G.graph v 1}`. -/
private lemma activeMajoritySpin_ballSubgraph {n q : ℕ} (G : SignedHypergraph n q)
    {L : Finset (Fin n)} {v : Fin n} (hv : v ∈ L) (ω : Fin n → Bool × Bool) :
    activeMajoritySpin (G.ballSubgraph L 2) ω v = activeMajoritySpin G ω v := by
  classical
  have hgate := passesRegGate_ballSubgraph_iff G hv
  have hinc : (G.ballSubgraph L 2).graph.edges.filter (v ∈ ·) = G.graph.edges.filter (v ∈ ·) := by
    ext e; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hve⟩
      obtain ⟨w, _, hw⟩ := (G.mem_ballSubgraph_edges_iff L 2 e).mp he
      exact ⟨((mem_pBallInducedEdges_iff G.graph w 2 e).mp hw).1, hve⟩
    · rintro ⟨he, hve⟩
      exact ⟨(G.mem_ballSubgraph_edges_iff L 2 e).mpr
        ⟨v, hv, mem_pBallInducedEdges_two_of_mem_ball_one G.graph v v
          (self_mem_pBallVerts G.graph v 1) he hve⟩, hve⟩
  have hS : activeClauseSet (G.ballSubgraph L 2).graph ω v = activeClauseSet G.graph ω v := by
    ext e
    simp only [activeClauseSet, Finset.mem_filter]
    have hmem : e ∈ (G.ballSubgraph L 2).graph.edges ∧ v ∈ e ↔ e ∈ G.graph.edges ∧ v ∈ e := by
      simpa only [Finset.mem_filter] using Finset.ext_iff.mp hinc e
    tauto
  have hsc : activeMajorityScore (G.ballSubgraph L 2) ω v = activeMajorityScore G ω v := by
    simp only [activeMajorityScore, hS]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have heG : e ∈ G.graph.edges ∧ v ∈ e :=
      ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩
    have he' : e ∈ (G.ballSubgraph L 2).graph.edges := by
      have := (Finset.ext_iff.mp hinc e).mpr (Finset.mem_filter.mpr heG)
      exact (Finset.mem_filter.mp this).1
    rw [G.ballSubgraph_weights_of_mem L 2 he']
  simp only [activeMajoritySpin, hgate, hsc]

/-- `activeMajoritySpin G ω v` depends on `ω` only at vertices in `pBallVerts G.graph v 1`. -/
private lemma activeMajoritySpin_congr_ball_one {n q : ℕ} (G : SignedHypergraph n q)
    (v : Fin n) {ω₁ ω₂ : Fin n → Bool × Bool}
    (hω : ∀ w ∈ pBallVerts G.graph v 1, ω₁ w = ω₂ w) :
    activeMajoritySpin G ω₁ v = activeMajoritySpin G ω₂ v := by
  classical
  have hself : ω₁ v = ω₂ v := hω v (self_mem_pBallVerts G.graph v 1)
  have hS : activeClauseSet G.graph ω₁ v = activeClauseSet G.graph ω₂ v := by
    ext e
    simp only [activeClauseSet, Finset.mem_filter]
    refine and_congr_right fun he ↦ and_congr_right fun hve ↦ ?_
    refine forall₂_congr fun w hwe ↦ ?_
    have hw1 : w ∈ pBallVerts G.graph v 1 :=
      (mem_pBallVerts_one_iff G.graph v w).mpr (Or.inr ⟨e, he, hve, hwe⟩)
    rw [hω w hw1]
  have hsc : activeMajorityScore G ω₁ v = activeMajorityScore G ω₂ v := by
    simp only [activeMajorityScore, hS]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rcases Finset.mem_filter.mp he with ⟨heG, hve, _⟩
    congr 1
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hwe : w ∈ e := (Finset.mem_erase.mp hw).2
    have hw1 : w ∈ pBallVerts G.graph v 1 :=
      (mem_pBallVerts_one_iff G.graph v w).mpr (Or.inr ⟨e, heG, hve, hwe⟩)
    rw [hω w hw1]
  simp only [activeMajoritySpin, hself, hsc]

/-- `regularityGatedActiveMajority` is a `2`-local algorithm (`IsPLocal 2`). -/
theorem regularityGatedActiveMajority_isPLocal {n q : ℕ} :
    IsPLocal 2 (regularityGatedActiveMajority (n := n) (q := q)) where
  local_dist_det := by
    intro G L
    simp only [regularityGatedActiveMajority, PMF.map_comp]
    congr 1
    funext ω ⟨v, hv⟩
    exact (activeMajoritySpin_ballSubgraph G hv ω).symm
  local_indep := by
    intro G v b y
    classical
    simp only [regularityGatedActiveMajority, PMF.map_comp, PMF.map_apply, uniformOfFintype_apply,
      tsum_fintype]
    let S := pBallVerts G.graph v 1
    let eSplit : (Fin n → Bool × Bool) ≃
        ({w : Fin n // w ∈ S} → Bool × Bool) × ({w : Fin n // w ∉ S} → Bool × Bool) :=
      { toFun := fun ω ↦ (fun a ↦ ω a.1, fun c ↦ ω c.1)
        invFun := fun fg w ↦ if hw : w ∈ S then fg.1 ⟨w, hw⟩ else fg.2 ⟨w, hw⟩
        left_inv := fun ω ↦ by funext w; by_cases hw : w ∈ S <;> simp [hw]
        right_inv := fun ⟨f, g⟩ ↦ by
          refine Prod.ext (by funext ⟨w, hw⟩; simp [hw]) (by funext ⟨w, hw⟩; simp [hw]) }
    let f₁ (a : {w : Fin n // w ∈ S} → Bool × Bool) : Bool :=
      activeMajoritySpin G (eSplit.symm (a, fun _ ↦ (false, false))) v
    let f₂ (c : {w : Fin n // w ∉ S} → Bool × Bool) :
        {u : Fin n // u ∉ pBallVerts G.graph v (2 * 2)} → Bool :=
      fun u ↦ activeMajoritySpin G (eSplit.symm (fun _ ↦ (false, false), c)) u.1
    have hf₁ : ∀ ω, activeMajoritySpin G ω v = f₁ (eSplit ω).1 := fun ω ↦
      activeMajoritySpin_congr_ball_one G v fun w hw ↦ by
        have hwS : w ∈ S := hw
        simp [eSplit, hwS]
    have hf₂ : ∀ ω (u : {u : Fin n // u ∉ pBallVerts G.graph v (2 * 2)}),
        activeMajoritySpin G ω u.1 = f₂ (eSplit ω).2 u := fun ω u ↦
      activeMajoritySpin_congr_ball_one G u.1 fun w hw ↦ by
        have hw_notS : w ∉ S := by
          intro hwS
          have hd1 : hypergraphDist G.graph v w ≤ 1 := (mem_pBallVerts_iff G.graph v w 1).mp hwS
          have hd2 : hypergraphDist G.graph w u.1 ≤ 1 := by
            rw [hypergraphDist_comm]; exact (mem_pBallVerts_iff G.graph u.1 w 1).mp hw
          have htri : hypergraphDist G.graph v u.1 ≤ (4 : ℕ∞) := by
            calc hypergraphDist G.graph v u.1
                ≤ hypergraphDist G.graph v w + hypergraphDist G.graph w u.1 :=
                  hypergraphDist_triangle _ _ _ _
              _ ≤ 1 + 1 := add_le_add hd1 hd2
              _ ≤ (4 : ℕ∞) := by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 4)
          exact u.2 ((mem_pBallVerts_iff G.graph v u.1 (2 * 2)).mpr htri)
        simp [eSplit, hw_notS]
    let A := Finset.univ.filter (fun a : {w : Fin n // w ∈ S} → Bool × Bool ↦ b = f₁ a)
    let C := Finset.univ.filter (fun c : {w : Fin n // w ∉ S} → Bool × Bool ↦ y = f₂ c)
    let N := Fintype.card (Fin n → Bool × Bool)
    let N₁ := Fintype.card ({w : Fin n // w ∈ S} → Bool × Bool)
    let N₂ := Fintype.card ({w : Fin n // w ∉ S} → Bool × Bool)
    have hN : N = N₁ * N₂ := by
      simpa [N, N₁, N₂, Fintype.card_prod] using Fintype.card_congr eSplit
    have hS12 :
        ∑ ω : Fin n → Bool × Bool,
          (if (b, y) = (activeMajoritySpin G ω v, fun u ↦ activeMajoritySpin G ω u.1)
            then ((N : ℝ≥0∞)⁻¹) else 0) =
          (A.card : ℝ≥0∞) * (C.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
      rw [Fintype.sum_equiv eSplit _ (fun ac ↦
        if b = f₁ ac.1 ∧ y = f₂ ac.2 then (N : ℝ≥0∞)⁻¹ else 0) (fun ω ↦ by
          have h2 : (fun u : {u : Fin n // u ∉ pBallVerts G.graph v (2 * 2)} ↦
              activeMajoritySpin G ω u.1) = f₂ (eSplit ω).2 := funext (hf₂ ω)
          simp only [hf₁ ω, h2, Prod.ext_iff])]
      rw [Fintype.sum_prod_type]
      calc ∑ a, ∑ c, (if b = f₁ a ∧ y = f₂ c then (N : ℝ≥0∞)⁻¹ else 0)
          = ∑ a, (if b = f₁ a then (C.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases ha : b = f₁ a
            · simp [ha, C, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
            · simp [ha]
        _ = (A.card : ℝ≥0∞) * (C.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
            simp [A, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hS1 :
        ∑ ω : Fin n → Bool × Bool,
          (if b = activeMajoritySpin G ω v then ((N : ℝ≥0∞)⁻¹) else 0) =
          (A.card : ℝ≥0∞) * (N₂ : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
      rw [Fintype.sum_equiv eSplit _ (fun ac ↦ if b = f₁ ac.1 then (N : ℝ≥0∞)⁻¹ else 0)
        (fun ω ↦ by simp only [hf₁ ω])]
      rw [Fintype.sum_prod_type]
      have hcard2 : (Finset.univ : Finset ({w : Fin n // w ∉ S} → Bool × Bool)).card = N₂ :=
        Finset.card_univ
      calc ∑ a, ∑ _c : {w : Fin n // w ∉ S} → Bool × Bool,
            (if b = f₁ a then (N : ℝ≥0∞)⁻¹ else 0)
          = ∑ a, (if b = f₁ a then (N₂ : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ else 0) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases ha : b = f₁ a
            · simp only [ha, ↓reduceIte, Finset.sum_const, hcard2, nsmul_eq_mul]
            · simp [ha]
        _ = (A.card : ℝ≥0∞) * (N₂ : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
            simp [A, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hS2 :
        ∑ ω : Fin n → Bool × Bool,
          (if y = (fun u : {u : Fin n // u ∉ pBallVerts G.graph v (2 * 2)} ↦
              activeMajoritySpin G ω u.1) then ((N : ℝ≥0∞)⁻¹) else 0) =
          (N₁ : ℝ≥0∞) * (C.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
      rw [Fintype.sum_equiv eSplit _ (fun ac ↦ if y = f₂ ac.2 then (N : ℝ≥0∞)⁻¹ else 0)
        (fun ω ↦ by
          have h2 : (fun u : {u : Fin n // u ∉ pBallVerts G.graph v (2 * 2)} ↦
              activeMajoritySpin G ω u.1) = f₂ (eSplit ω).2 := funext (hf₂ ω)
          simp only [h2])]
      rw [Fintype.sum_prod_type]
      have hcard1 : (Finset.univ : Finset ({w : Fin n // w ∈ S} → Bool × Bool)).card = N₁ :=
        Finset.card_univ
      calc ∑ _a : {w : Fin n // w ∈ S} → Bool × Bool, ∑ c,
            (if y = f₂ c then (N : ℝ≥0∞)⁻¹ else 0)
          = ∑ _a : {w : Fin n // w ∈ S} → Bool × Bool,
              (C.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            simp [C, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
        _ = (N₁ : ℝ≥0∞) * (C.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
            simp only [Finset.sum_const, hcard1, nsmul_eq_mul, mul_assoc]
    simp only [Function.comp_apply]
    change ∑ ω, (if (b, y) = _ then (N : ℝ≥0∞)⁻¹ else 0) =
      (∑ ω, if b = _ then (N : ℝ≥0∞)⁻¹ else 0) * (∑ ω, if y = _ then (N : ℝ≥0∞)⁻¹ else 0)
    rw [hS12, hS1, hS2]
    have hN1_ne : (N₁ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hN2_ne : (N₂ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hN_cast : (N : ℝ≥0∞) = (N₁ : ℝ≥0∞) * (N₂ : ℝ≥0∞) := by exact_mod_cast hN
    rw [hN_cast, ENNReal.mul_inv (Or.inl hN1_ne) (Or.inl (ENNReal.natCast_ne_top _))]
    calc (A.card : ℝ≥0∞) * (C.card : ℝ≥0∞) * ((N₁ : ℝ≥0∞)⁻¹ * (N₂ : ℝ≥0∞)⁻¹)
        = (A.card : ℝ≥0∞) * (N₁ : ℝ≥0∞)⁻¹ * ((C.card : ℝ≥0∞) * (N₂ : ℝ≥0∞)⁻¹) := by ring
      _ = (A.card : ℝ≥0∞) * ((N₂ : ℝ≥0∞) * (N₂ : ℝ≥0∞)⁻¹) * (N₁ : ℝ≥0∞)⁻¹ *
            ((N₁ : ℝ≥0∞) * (N₁ : ℝ≥0∞)⁻¹ * (C.card : ℝ≥0∞) * (N₂ : ℝ≥0∞)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hN2_ne (ENNReal.natCast_ne_top _),
            ENNReal.mul_inv_cancel hN1_ne (ENNReal.natCast_ne_top _), mul_one, one_mul]
      _ = (A.card : ℝ≥0∞) * (N₂ : ℝ≥0∞) * ((N₁ : ℝ≥0∞)⁻¹ * (N₂ : ℝ≥0∞)⁻¹) *
            ((N₁ : ℝ≥0∞) * (C.card : ℝ≥0∞) * ((N₁ : ℝ≥0∞)⁻¹ * (N₂ : ℝ≥0∞)⁻¹)) := by ring

/-- `regularityGatedActiveMajority` is vertex-relabeling (isomorphism) invariant. -/
theorem regularityGatedActiveMajority_isIsoInvariant {n q : ℕ} :
    IsIsoInvariant (regularityGatedActiveMajority (n := n) (q := q)) := by
  rw [isIsoInvariant_iff]
  intro σ G
  classical
  let permCoin : (Fin n → Bool × Bool) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun ω v ↦ ω (σ.symm v)
      invFun := fun ω v ↦ ω (σ v)
      left_inv := fun ω ↦ by funext v; simp
      right_inv := fun ω ↦ by funext v; simp }
  have hcomm : ∀ ω : Fin n → Bool × Bool,
      activeMajoritySpin (G.permute σ) (permCoin ω) = permuteSpin σ (activeMajoritySpin G ω) := by
    intro ω
    ext v
    have hgate : passesRegGate (G.permute σ).graph v ↔ passesRegGate G.graph (σ.symm v) := by
      rw [SignedHypergraph.permute_graph, passesRegGate_permuteHypergraph_iff]
    have hsc : activeMajorityScore (G.permute σ) (permCoin ω) v =
        activeMajorityScore G ω (σ.symm v) := by
      simp only [activeMajorityScore]
      refine Finset.sum_bij (fun e _ ↦ e.map σ.symm.toEmbedding)
        (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Finset.map_injective σ.symm.toEmbedding h)
        (fun e he ↦ ?_) (fun e _ ↦ ?_)
      · rcases Finset.mem_filter.mp he with ⟨heG, hve, hfr⟩
        rw [SignedHypergraph.permute_graph] at heG
        refine Finset.mem_filter.mpr ⟨(mem_permuteHypergraph_edges_iff σ G.graph e).mp heG,
          Finset.mem_map.mpr ⟨v, hve, rfl⟩, fun w hw hne ↦ ?_⟩
        rcases Finset.mem_map.mp hw with ⟨u, hue, rfl⟩
        have huv : u ≠ v := fun h ↦ hne (congrArg σ.symm h)
        simpa [permCoin] using hfr u hue huv
      · rcases Finset.mem_filter.mp he with ⟨heG, hve, hfr⟩
        refine ⟨e.map σ.toEmbedding, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, by ext x; simp⟩
        · rw [SignedHypergraph.permute_graph, mem_permuteHypergraph_edges_iff]
          simpa [Finset.map_map] using heG
        · exact Finset.mem_map.mpr ⟨σ.symm v, hve, σ.apply_symm_apply v⟩
        · intro u hu huv
          rcases Finset.mem_map.mp hu with ⟨w, hwe, rfl⟩
          have hwne : w ≠ σ.symm v := fun h ↦ huv (by simp [h])
          simpa [permCoin] using hfr w hwe hwne
      · rw [SignedHypergraph.permute_weights]
        congr 1
        refine Finset.prod_bij (fun u _ ↦ σ.symm u) (fun u hu ↦ ?_)
          (fun _ _ _ _ h ↦ σ.symm.injective h) (fun w hw ↦ ?_) (fun u _ ↦ by simp [permCoin])
        · rcases Finset.mem_erase.mp hu with ⟨huv, hue⟩
          exact Finset.mem_erase.mpr ⟨fun h ↦ huv (σ.symm.injective h),
            Finset.mem_map.mpr ⟨u, hue, rfl⟩⟩
        · rcases Finset.mem_erase.mp hw with ⟨hwv, hwe⟩
          rcases Finset.mem_map.mp hwe with ⟨u, hue, rfl⟩
          exact ⟨u, Finset.mem_erase.mpr ⟨fun h ↦ hwv (congrArg σ.symm h), hue⟩, rfl⟩
    rw [permuteSpin_apply]
    simp only [activeMajoritySpin, hgate, hsc]
    rfl
  ext z
  simp only [regularityGatedActiveMajority, PMF.map_comp, PMF.map_apply, uniformOfFintype_apply,
    tsum_fintype, Function.comp_apply]
  rw [Fintype.sum_equiv permCoin.symm _ (fun ω ↦
    if z = permuteSpin σ (activeMajoritySpin G ω) then (Fintype.card (Fin n → Bool × Bool) : ℝ≥0∞)⁻¹
    else 0) (fun ω ↦ by
      have := hcomm (permCoin.symm ω)
      rw [Equiv.apply_symm_apply] at this
      simp only [this])]

/-- Exact random-sign expectation identity for `regularityGatedActiveMajority` on any hypergraph
`H`:
`E_{J, ω}[2 * maxQXorsatCost H J (activeMajoritySpin (signedOf H J) ω) - |E(H)|]` equals
`∑ v : Fin n, E_{ω, J}[if (ω v).1 = true ∧ passesRegGate H v then |activeMajorityScore| else 0]`. -/
private lemma activeMajority_exact_advantage {n q : ℕ} (H : UniformHypergraph q (Fin n)) :
    let μJ := uniformOfFintype (QEdge n q → Bool)
    let μω := uniformOfFintype (Fin n → Bool × Bool)
    ∑ J : QEdge n q → Bool, (μJ J).toReal *
      ∑ ω : Fin n → Bool × Bool, (μω ω).toReal *
        (2 * maxQXorsatCost H (signedOf H J).weights (activeMajoritySpin (signedOf H J) ω) -
          (H.edges.card : ℝ)) =
    ∑ v : Fin n,
      ∑ ω : Fin n → Bool × Bool, (μω ω).toReal *
        ∑ J : QEdge n q → Bool, (μJ J).toReal *
          (by classical exact if (ω v).1 = true ∧ passesRegGate H v then
            |activeMajorityScore (signedOf H J) ω v| else 0) := by
  classical
  intro μJ μω
  -- Rewrite `2 * maxQXorsatCost - |E| = ∑ e ∈ H.edges, spinSign (J e) * clauseParity e z`
  have hcost : ∀ (J : QEdge n q → Bool) (z : SpinString n),
      2 * maxQXorsatCost H (signedOf H J).weights z - (H.edges.card : ℝ) =
        ∑ e ∈ H.edges, spinSign ((signedOf H J).weights e) * clauseParity e z := fun J z ↦ by
    rw [maxQXorsatCost_eq_sum, Finset.mul_sum]
    have hcard : (H.edges.card : ℝ) = ∑ _e ∈ H.edges, (1 : ℝ) := by simp
    rw [hcard, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  simp_rw [hcost]
  -- Swap `∑ J` inside `∑ ω` and `∑ e ∈ H.edges`
  have hfixed_ω : ∀ ω : Fin n → Bool × Bool,
      ∑ J : QEdge n q → Bool, (μJ J).toReal *
        ∑ e ∈ H.edges, spinSign ((signedOf H J).weights e) *
          clauseParity e (activeMajoritySpin (signedOf H J) ω) =
      ∑ v : Fin n, ∑ J : QEdge n q → Bool, (μJ J).toReal *
        (if (ω v).1 = true ∧ passesRegGate H v then
          |activeMajorityScore (signedOf H J) ω v| else 0) := by
    intro ω
    -- Partition `H.edges` into `⋃_{v : active ∧ regGate} activeClauseSet H ω v` vs the rest
    let GoodV := Finset.univ.filter (fun v : Fin n ↦ (ω v).1 = true ∧ passesRegGate H v)
    let Covered := GoodV.biUnion (fun v ↦ activeClauseSet H ω v)
    have hdisj : (GoodV : Set (Fin n)).PairwiseDisjoint (fun v ↦ activeClauseSet H ω v) := by
      intro v₁ hv₁ v₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      have hv₁_act : (ω v₁).1 = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2.1
      have hv₁_in : v₁ ∈ e := (Finset.mem_filter.mp he₁).2.1
      have hv₁_fr : (ω v₁).1 = false := (Finset.mem_filter.mp he₂).2.2 v₁ hv₁_in hne
      rw [hv₁_act] at hv₁_fr; cases hv₁_fr
    have hcov_sub : Covered ⊆ H.edges := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨v, _, hv⟩
      exact (Finset.mem_filter.mp hv).1
    have hnot_cov_zero : ∀ e ∈ H.edges \ Covered,
        ∑ J : QEdge n q → Bool, (μJ J).toReal *
          (spinSign ((signedOf H J).weights e) *
            clauseParity e (activeMajoritySpin (signedOf H J) ω)) = 0 := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heH, hnc⟩
      let eQE : QEdge n q := ⟨e, H.edge_card e heH⟩
      let flipJ : (QEdge n q → Bool) ≃ (QEdge n q → Bool) :=
        { toFun := fun J ↦ Function.update J eQE (!J eQE)
          invFun := fun J ↦ Function.update J eQE (!J eQE)
          left_inv := fun J ↦ by ext f; by_cases hf : f = eQE <;> simp [Function.update, hf]
          right_inv := fun J ↦ by ext f; by_cases hf : f = eQE <;> simp [Function.update, hf] }
      have hspin_indep : ∀ J : QEdge n q → Bool,
          activeMajoritySpin (signedOf H (flipJ J)) ω = activeMajoritySpin (signedOf H J) ω := by
        intro J; ext u
        by_cases hu : (ω u).1 = true ∧ passesRegGate H u
        · have he_not_u : e ∉ activeClauseSet H ω u := fun hmem ↦
            hnc (Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, hmem⟩)
          have hsc : activeMajorityScore (signedOf H (flipJ J)) ω u =
              activeMajorityScore (signedOf H J) ω u := by
            simp only [activeMajorityScore]
            refine Finset.sum_congr rfl fun f hf ↦ ?_
            have hfe : f ≠ e := fun h ↦ he_not_u (h ▸ hf)
            have hfH : f ∈ H.edges := (Finset.mem_filter.mp hf).1
            have hqe : (⟨f, H.edge_card f hfH⟩ : QEdge n q) ≠ eQE := fun h ↦
              hfe (congrArg Subtype.val h)
            simp [signedOf, hfH, flipJ, Function.update, hqe]
          have hgr1 : (signedOf H (flipJ J)).graph = H := rfl
          have hgr2 : (signedOf H J).graph = H := rfl
          simp only [activeMajoritySpin, hgr1, hgr2, hu, and_self, ↓reduceIte, hsc]
        · have hgr1 : (signedOf H (flipJ J)).graph = H := rfl
          have hgr2 : (signedOf H J).graph = H := rfl
          simp only [activeMajoritySpin, hgr1, hgr2, hu, ↓reduceIte]
      have hflip_neg : ∀ J : QEdge n q → Bool,
          (μJ (flipJ J)).toReal * (spinSign ((signedOf H (flipJ J)).weights e) *
            clauseParity e (activeMajoritySpin (signedOf H (flipJ J)) ω)) =
          - ((μJ J).toReal * (spinSign ((signedOf H J).weights e) *
            clauseParity e (activeMajoritySpin (signedOf H J) ω))) := by
        intro J
        have hμ : (μJ (flipJ J)).toReal = (μJ J).toReal := by simp [μJ, uniformOfFintype_apply]
        have hnot : spinSign ((signedOf H (flipJ J)).weights e) =
            - spinSign ((signedOf H J).weights e) := by
          simp only [signedOf, heH, ↓reduceDIte, flipJ, eQE, Equiv.coe_fn_mk, Function.update_self]
          cases J ⟨e, H.edge_card e heH⟩ <;> simp
        rw [hμ, hnot, hspin_indep J]; ring
      have hsum :
          ∑ J, (μJ J).toReal * (spinSign ((signedOf H J).weights e) *
            clauseParity e (activeMajoritySpin (signedOf H J) ω)) =
          ∑ J, (μJ (flipJ J)).toReal * (spinSign ((signedOf H (flipJ J)).weights e) *
            clauseParity e (activeMajoritySpin (signedOf H (flipJ J)) ω)) :=
        (Fintype.sum_equiv flipJ _ _ fun _ ↦ rfl).symm
      have hneg : ∑ J, (μJ (flipJ J)).toReal * (spinSign ((signedOf H (flipJ J)).weights e) *
            clauseParity e (activeMajoritySpin (signedOf H (flipJ J)) ω)) =
          - ∑ J, (μJ J).toReal * (spinSign ((signedOf H J).weights e) *
            clauseParity e (activeMajoritySpin (signedOf H J) ω)) := by
        simp_rw [hflip_neg, Finset.sum_neg_distrib]
      linarith
    -- For each `v ∈ GoodV` and fixed `J`, sum over `e ∈ activeClauseSet H ω v` equals `|score|`
    have hcov_val : ∀ (J : QEdge n q → Bool) (v : Fin n), v ∈ GoodV →
        ∑ e ∈ activeClauseSet H ω v,
          spinSign ((signedOf H J).weights e) *
            clauseParity e (activeMajoritySpin (signedOf H J) ω) =
        |activeMajorityScore (signedOf H J) ω v| := by
      intro J v hv
      have hv' : (ω v).1 = true ∧ passesRegGate H v := (Finset.mem_filter.mp hv).2
      have hterm : ∀ e ∈ activeClauseSet H ω v,
          spinSign ((signedOf H J).weights e) *
            clauseParity e (activeMajoritySpin (signedOf H J) ω) =
          spinSign (activeMajoritySpin (signedOf H J) ω v) *
            (spinSign ((signedOf H J).weights e) * ∏ w ∈ e.erase v, spinSign (ω w).2) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨_, hve, hfr⟩
        rw [clauseParity_eq_prod, ← Finset.mul_prod_erase e _ hve]
        have hother : ∏ w ∈ e.erase v, spinSign (activeMajoritySpin (signedOf H J) ω w) =
            ∏ w ∈ e.erase v, spinSign (ω w).2 := by
          refine Finset.prod_congr rfl fun w hw ↦ ?_
          rcases Finset.mem_erase.mp hw with ⟨hwv, hwe⟩
          have hw_fr : (ω w).1 = false := hfr w hwe hwv
          simp [activeMajoritySpin, hw_fr]
        rw [hother]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      change spinSign (activeMajoritySpin (signedOf H J) ω v) *
          activeMajorityScore (signedOf H J) ω v = |activeMajorityScore (signedOf H J) ω v|
      have hgr : (signedOf H J).graph = H := rfl
      simp only [activeMajoritySpin, hgr, hv', and_self, ↓reduceIte]
      set sc := activeMajorityScore (signedOf H J) ω v
      by_cases hpos : 0 < sc
      · simp only [hpos, ↓reduceIte, spinSign_true, one_mul, abs_of_pos hpos]
      · by_cases hneg : sc < 0
        · simp only [hpos, hneg, ↓reduceIte, spinSign_false, neg_one_mul, abs_of_neg hneg]
        · have h0 : sc = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
          simp [h0]
    -- Combine Covered + (H.edges \ Covered)
    have hsplit_e : ∀ J : QEdge n q → Bool,
        ∑ e ∈ H.edges, spinSign ((signedOf H J).weights e) *
          clauseParity e (activeMajoritySpin (signedOf H J) ω) =
        (∑ e ∈ Covered, spinSign ((signedOf H J).weights e) *
          clauseParity e (activeMajoritySpin (signedOf H J) ω)) +
        (∑ e ∈ H.edges \ Covered, spinSign ((signedOf H J).weights e) *
          clauseParity e (activeMajoritySpin (signedOf H J) ω)) := fun J ↦
      (Finset.sum_sdiff hcov_sub).symm.trans (add_comm _ _)
    simp_rw [hsplit_e, mul_add, Finset.sum_add_distrib]
    have hrest0 : ∑ J, (μJ J).toReal * ∑ e ∈ H.edges \ Covered,
        spinSign ((signedOf H J).weights e) *
          clauseParity e (activeMajoritySpin (signedOf H J) ω) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun e he ↦ hnot_cov_zero e he
    rw [hrest0, add_zero]
    have hcov_sum : ∀ J,
        ∑ e ∈ Covered, spinSign ((signedOf H J).weights e) *
          clauseParity e (activeMajoritySpin (signedOf H J) ω) =
        ∑ v : Fin n, if (ω v).1 = true ∧ passesRegGate H v then
          |activeMajorityScore (signedOf H J) ω v| else 0 := fun J ↦ by
      rw [Finset.sum_biUnion hdisj]
      calc ∑ v ∈ GoodV, ∑ e ∈ activeClauseSet H ω v, _
          = ∑ v ∈ GoodV, |activeMajorityScore (signedOf H J) ω v| :=
            Finset.sum_congr rfl fun v hv ↦ hcov_val J v hv
        _ = ∑ v : Fin n, if (ω v).1 = true ∧ passesRegGate H v then
              |activeMajorityScore (signedOf H J) ω v| else 0 := by
            rw [Finset.sum_filter]
    simp_rw [hcov_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  calc ∑ J : QEdge n q → Bool, (μJ J).toReal * ∑ ω : Fin n → Bool × Bool, (μω ω).toReal *
          ∑ e ∈ H.edges, spinSign ((signedOf H J).weights e) *
            clauseParity e (activeMajoritySpin (signedOf H J) ω)
      = ∑ ω : Fin n → Bool × Bool, ∑ J : QEdge n q → Bool,
          (μJ J).toReal * ((μω ω).toReal *
            ∑ e ∈ H.edges, spinSign ((signedOf H J).weights e) *
              clauseParity e (activeMajoritySpin (signedOf H J) ω)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ ω : Fin n → Bool × Bool, (μω ω).toReal *
          ∑ J : QEdge n q → Bool, (μJ J).toReal *
            ∑ e ∈ H.edges, spinSign ((signedOf H J).weights e) *
              clauseParity e (activeMajoritySpin (signedOf H J) ω) := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ by ring
    _ = ∑ ω : Fin n → Bool × Bool, (μω ω).toReal *
          ∑ v : Fin n, ∑ J : QEdge n q → Bool, (μJ J).toReal *
            (if (ω v).1 = true ∧ passesRegGate H v then
              |activeMajorityScore (signedOf H J) ω v| else 0) :=
        Finset.sum_congr rfl fun ω _ ↦ by rw [hfixed_ω ω]
    _ = ∑ v : Fin n, ∑ ω : Fin n → Bool × Bool, (μω ω).toReal *
          ∑ J : QEdge n q → Bool, (μJ J).toReal *
            (if (ω v).1 = true ∧ passesRegGate H v then
              |activeMajorityScore (signedOf H J) ω v| else 0) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]

/-- For fixed `(H, ω, v)`, the expectation of `|activeMajorityScore (signedOf H J) ω v|` over
`J ∼ Unif(QEdge n q → Bool)` satisfies both:
1. Lower bound `≥ √(|activeClauseSet H ω v| / 3)` (via `rademacher_abs_sum_mean_ge`), and
2. Upper bound `≤ √(|activeClauseSet H ω v|)` (via Cauchy–Schwarz). -/
private lemma activeMajorityScore_abs_bounds {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (ω : Fin n → Bool × Bool) (v : Fin n) :
    let μJ := uniformOfFintype (QEdge n q → Bool)
    let m := (activeClauseSet H ω v).card
    Real.sqrt ((m : ℝ) / 3) ≤
      ∑ J : QEdge n q → Bool, (μJ J).toReal * |activeMajorityScore (signedOf H J) ω v| ∧
    ∑ J : QEdge n q → Bool, (μJ J).toReal * |activeMajorityScore (signedOf H J) ω v| ≤
      Real.sqrt (m : ℝ) := by
  classical
  intro μJ m
  let S := activeClauseSet H ω v
  let SQ : Finset (QEdge n q) := Finset.univ.filter (fun e : QEdge n q ↦ e.1 ∈ S)
  have hSQ_card : SQ.card = m := by
    refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
    have heH : e ∈ H.edges := (Finset.mem_filter.mp he).1
    exact ⟨⟨e, H.edge_card e heH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  let eqIdx : {e : QEdge n q // e ∈ SQ} ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hSQ_card])
  -- Bijection factoring `J` into `ξ : Fin m → Bool` (already sign-shifted by frozen spins!) and
  -- `rest`
  let prodSign (e : QEdge n q) : Bool :=
    decide (∏ w ∈ e.1.erase v, spinSign (ω w).2 = 1)
  have hprodSign : ∀ e : QEdge n q,
      spinSign (prodSign e) = ∏ w ∈ e.1.erase v, spinSign (ω w).2 := by
    intro e
    have hpm := clauseParity_eq_one_or_neg_one (e.1.erase v) (fun w ↦ (ω w).2)
    rw [clauseParity_eq_prod] at hpm
    rcases hpm with h1 | hm1
    · simp [prodSign, h1]
    · simp only [prodSign, hm1]; norm_num
  let eSplit : (QEdge n q → Bool) ≃ (Fin m → Bool) × ({e : QEdge n q // e ∉ SQ} → Bool) :=
    { toFun := fun J ↦
        (fun i ↦ let e := (eqIdx.symm i).1; Bool.xor (J e) (!prodSign e),
         fun c ↦ J c.1)
      invFun := fun fg e ↦
        if he : e ∈ SQ then Bool.xor (fg.1 (eqIdx ⟨e, he⟩)) (!prodSign e) else fg.2 ⟨e, he⟩
      left_inv := fun J ↦ by
        ext e; by_cases he : e ∈ SQ
        · simp [he, Equiv.symm_apply_apply]
        · simp [he]
      right_inv := fun ⟨f, g⟩ ↦ by
        ext i
        · simp [Equiv.apply_symm_apply]
        · simp [i.2] }
  have hscore_eq : ∀ J : QEdge n q → Bool,
      activeMajorityScore (signedOf H J) ω v = ∑ i : Fin m, spinSign ((eSplit J).1 i) := by
    intro J
    simp only [activeMajorityScore]
    refine Finset.sum_bij
      (fun e he ↦ eqIdx ⟨⟨e, H.edge_card e (Finset.mem_filter.mp he).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg (fun z : {e : QEdge n q // e ∈ SQ} ↦ z.1.1) (eqIdx.injective h))
      (fun i _ ↦ ⟨(eqIdx.symm i).1.1, (Finset.mem_filter.mp (eqIdx.symm i).2).2, by
        simp⟩)
      (fun e he ↦ ?_)
    have heH : e ∈ H.edges := (Finset.mem_filter.mp he).1
    have hmem : (⟨e, H.edge_card e heH⟩ : QEdge n q) ∈ SQ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    simp only [signedOf, heH, ↓reduceDIte, eSplit, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    rw [← hprodSign ⟨e, H.edge_card e heH⟩]
    cases J ⟨e, H.edge_card e heH⟩ <;> cases prodSign ⟨e, H.edge_card e heH⟩ <;> norm_num
  have hN : (Fintype.card (QEdge n q → Bool) : ℝ) =
      (2 : ℝ) ^ m * (Fintype.card ({e : QEdge n q // e ∉ SQ} → Bool) : ℝ) := by
    have h1 := Fintype.card_congr eSplit
    conv_rhs at h1 => rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast h1
  have havg :
      ∑ J : QEdge n q → Bool, (μJ J).toReal * |activeMajorityScore (signedOf H J) ω v| =
        (∑ ξ : Fin m → Bool, |∑ i : Fin m, spinSign (ξ i)|) / (2 : ℝ) ^ m := by
    have hμ : ∀ J, (μJ J).toReal = (Fintype.card (QEdge n q → Bool) : ℝ)⁻¹ := fun _ ↦ by
      simp [μJ, uniformOfFintype_apply]
    simp_rw [hμ, hscore_eq, ← Finset.mul_sum]
    rw [Fintype.sum_equiv eSplit _ (fun fg ↦ |∑ i : Fin m, spinSign (fg.1 i)|) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, hN, div_eq_mul_inv]
    have hne : (Fintype.card ({e : QEdge n q // e ∉ SQ} → Bool) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hne]
  rw [havg]
  refine ⟨rademacher_abs_sum_mean_ge m, ?_⟩
  -- Upper bound via Cauchy–Schwarz + `E[S^2] = m`
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Bool))
    (fun _ ↦ (1 : ℝ)) (fun ξ ↦ |∑ i : Fin m, spinSign (ξ i)|)
  have hsq_sum : ∑ ξ : Fin m → Bool, |∑ i : Fin m, spinSign (ξ i)| ^ 2 = (m : ℝ) * (2 : ℝ) ^ m := by
    have hexp : ∀ ξ : Fin m → Bool, |∑ i : Fin m, spinSign (ξ i)| ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, spinSign (ξ i) * spinSign (ξ j) := fun ξ ↦ by
      rw [sq_abs, sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ i : Fin m,
        ∑ ξ : Fin m → Bool, ∑ j : Fin m, spinSign (ξ i) * spinSign (ξ j) =
          ∑ j : Fin m, ∑ ξ : Fin m → Bool, spinSign (ξ i) * spinSign (ξ j) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap]
    have hterm : ∀ i j : Fin m,
        ∑ ξ : Fin m → Bool, spinSign (ξ i) * spinSign (ξ j) =
          if i = j then (2 : ℝ) ^ m else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      · simp only [hij, ↓reduceIte]
        let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
          { toFun := fun ξ ↦ Function.update ξ i (!ξ i)
            invFun := fun ξ ↦ Function.update ξ i (!ξ i)
            left_inv := fun ξ ↦ by ext k; by_cases hki : k = i <;> simp [Function.update, hki]
            right_inv := fun ξ ↦ by ext k; by_cases hki : k = i <;> simp [Function.update, hki] }
        have h1 :
            ∑ ξ : Fin m → Bool, spinSign (ξ i) * spinSign (ξ j) =
              ∑ ξ : Fin m → Bool, spinSign (flip ξ i) * spinSign (flip ξ j) :=
          (Fintype.sum_equiv flip _ _ fun _ ↦ rfl).symm
        have h2 : ∑ ξ : Fin m → Bool, spinSign (flip ξ i) * spinSign (flip ξ j) =
            - ∑ ξ : Fin m → Bool, spinSign (ξ i) * spinSign (ξ j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          have hji : j ≠ i := fun h ↦ hij h.symm
          simp only [flip, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hji]
          cases ξ i <;> norm_num
        linarith
    simp_rw [hterm]
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard2 : ∑ _ξ : Fin m → Bool, (1 : ℝ) ^ 2 = (2 : ℝ) ^ m := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [one_mul] at hcs
  rw [hcard2, hsq_sum] at hcs
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ hpow_pos]
  have hsq_le : (∑ ξ : Fin m → Bool, |∑ i : Fin m, spinSign (ξ i)|) ^ 2 ≤
      (Real.sqrt (m : ℝ) * (2 : ℝ) ^ m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; linarith
  have hnn : 0 ≤ ∑ ξ : Fin m → Bool, |∑ i : Fin m, spinSign (ξ i)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrhs_nn : 0 ≤ Real.sqrt (m : ℝ) * (2 : ℝ) ^ m := by positivity
  nlinarith

/-- Expected cardinality of `activeClauseSet H ω v` conditioned on `(ω v).1 = true` (unconditioned
sum `E_ω[1_{(ω v).1 = true} * |activeClauseSet H ω v|]`) equals `vertexDegree H v / 2^q`. -/
private lemma expect_activeClauseSet_card {n q : ℕ} (H : UniformHypergraph q (Fin n)) (v : Fin n) :
    let μω := uniformOfFintype (Fin n → Bool × Bool)
    ∑ ω : Fin n → Bool × Bool, (μω ω).toReal *
      (if (ω v).1 = true then ((activeClauseSet H ω v).card : ℝ) else 0) =
      (vertexDegree H v : ℝ) / (2 : ℝ) ^ q := by
  classical
  intro μω
  have hcard_sum : ∀ ω : Fin n → Bool × Bool,
      (if (ω v).1 = true then ((activeClauseSet H ω v).card : ℝ) else 0) =
        ∑ e ∈ H.edges.filter (v ∈ ·),
          if (ω v).1 = true ∧ ∀ w ∈ e, w ≠ v → (ω w).1 = false then (1 : ℝ) else 0 := by
    intro ω
    by_cases hv : (ω v).1 = true
    · simp only [hv, true_and, ↓reduceIte, activeClauseSet, Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ by
        by_cases hve : v ∈ e <;> by_cases hfr : ∀ w ∈ e, w ≠ v → (ω w).1 = false <;> simp [hve, hfr]
    · have hvf : (ω v).1 = false := Bool.eq_false_iff.mpr hv
      simp [hvf]
  simp_rw [hcard_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hedge_prob : ∀ e ∈ H.edges.filter (v ∈ ·),
      ∑ ω : Fin n → Bool × Bool, (μω ω).toReal *
        (if (ω v).1 = true ∧ ∀ w ∈ e, w ≠ v → (ω w).1 = false then (1 : ℝ) else 0) =
      1 / (2 : ℝ) ^ q := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heH, hve⟩
    let eSplit : (Fin n → Bool × Bool) ≃
        ({w : Fin n // w ∈ e} → Bool × Bool) × ({w : Fin n // w ∉ e} → Bool × Bool) :=
      { toFun := fun ω ↦ (fun a ↦ ω a.1, fun c ↦ ω c.1)
        invFun := fun fg w ↦ if hw : w ∈ e then fg.1 ⟨w, hw⟩ else fg.2 ⟨w, hw⟩
        left_inv := fun ω ↦ by funext w; by_cases hw : w ∈ e <;> simp [hw]
        right_inv := fun ⟨f, g⟩ ↦ by
          refine Prod.ext (by funext ⟨w, hw⟩; simp [hw]) (by funext ⟨w, hw⟩; simp [hw]) }
    have hμ : ∀ ω, (μω ω).toReal = (Fintype.card (Fin n → Bool × Bool) : ℝ)⁻¹ := fun _ ↦ by
      simp [μω, uniformOfFintype_apply]
    simp_rw [hμ, ← Finset.mul_sum]
    let GoodA := Finset.univ.filter (fun a : {w : Fin n // w ∈ e} → Bool × Bool ↦
      (a ⟨v, hve⟩).1 = true ∧ ∀ w : {w : Fin n // w ∈ e}, w.1 ≠ v → (a w).1 = false)
    have hGoodA_card : GoodA.card = 2 ^ q := by
      have hbij : GoodA.card = Fintype.card ({w : Fin n // w ∈ e} → Bool) := by
        refine Finset.card_bij (fun a _ w ↦ (a w).2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 := (Finset.mem_filter.mp ha₁).2
          have h2 := (Finset.mem_filter.mp ha₂).2
          ext w
          · by_cases hwv : w.1 = v
            · have hw : w = ⟨v, hve⟩ := Subtype.ext hwv
              rw [hw, h1.1, h2.1]
            · rw [h1.2 w hwv, h2.2 w hwv]
          · exact congrFun heq w
        · intro b _
          refine ⟨fun w ↦ (decide (w.1 = v), b w), ?_, rfl⟩
          simp only [GoodA, Finset.mem_filter, Finset.mem_univ, true_and, decide_true]
          exact fun w hwv ↦ decide_eq_false hwv
      rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, H.edge_card e heH]
    have hN : (Fintype.card (Fin n → Bool × Bool) : ℝ) =
        (4 : ℝ) ^ q * (Fintype.card ({w : Fin n // w ∉ e} → Bool × Bool) : ℝ) := by
      have h1 := Fintype.card_congr eSplit
      conv_rhs at h1 =>
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_coe, H.edge_card e heH]
      have h4 : (2 * 2) ^ q = 4 ^ q := rfl
      rw [h4] at h1
      exact_mod_cast h1
    rw [Fintype.sum_equiv eSplit _ (fun fg ↦ if fg.1 ∈ GoodA then (1 : ℝ) else 0) (fun ω ↦ by
      have hiff : ((ω v).1 = true ∧ ∀ w ∈ e, w ≠ v → (ω w).1 = false) ↔ (eSplit ω).1 ∈ GoodA := by
        simp only [GoodA, eSplit, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun w hwv ↦ h2 w.1 w.2 hwv⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun w hwe hwv ↦ h2 ⟨w, hwe⟩ hwv⟩
      by_cases h : (ω v).1 = true ∧ ∀ w ∈ e, w ≠ v → (ω w).1 = false
      · have h' := hiff.mp h
        simp only [h', ↓reduceIte]
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      · have h' : (eSplit ω).1 ∉ GoodA := fun hc ↦ h (hiff.mpr hc)
        simp [h, h'])]
    rw [Fintype.sum_prod_type]
    have hinner :
        (∑ a : {w : Fin n // w ∈ e} → Bool × Bool,
          ∑ _c : {w : Fin n // w ∉ e} → Bool × Bool, (if a ∈ GoodA then (1 : ℝ) else 0)) =
        (Fintype.card ({w : Fin n // w ∉ e} → Bool × Bool) : ℝ) * (GoodA.card : ℝ) := by
      calc (∑ a : {w : Fin n // w ∈ e} → Bool × Bool,
            ∑ _c : {w : Fin n // w ∉ e} → Bool × Bool, (if a ∈ GoodA then (1 : ℝ) else 0))
          = ∑ a : {w : Fin n // w ∈ e} → Bool × Bool,
              (Fintype.card ({w : Fin n // w ∉ e} → Bool × Bool) : ℝ) *
                (if a ∈ GoodA then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (Fintype.card ({w : Fin n // w ∉ e} → Bool × Bool) : ℝ) *
              ∑ a : {w : Fin n // w ∈ e} → Bool × Bool, (if a ∈ GoodA then (1 : ℝ) else 0) :=
            (Finset.mul_sum _ _ _).symm
        _ = (Fintype.card ({w : Fin n // w ∉ e} → Bool × Bool) : ℝ) * (GoodA.card : ℝ) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    dsimp only
    rw [hinner, hGoodA_card, hN]
    have hne : (Fintype.card ({w : Fin n // w ∉ e} → Bool × Bool) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h42 : (4 : ℝ) ^ q = (2 : ℝ) ^ q * (2 : ℝ) ^ q := by rw [← mul_pow]; norm_num
    rw [h42]; push_cast
    field_simp [hne]
  calc ∑ e ∈ H.edges.filter (v ∈ ·), ∑ ω, (μω ω).toReal * _
      = ∑ _e ∈ H.edges.filter (v ∈ ·), (1 / (2 : ℝ) ^ q) := Finset.sum_congr rfl hedge_prob
    _ = (vertexDegree H v : ℝ) / (2 : ℝ) ^ q := by
        rw [Finset.sum_const, nsmul_eq_mul, vertexDegree_eq_card_filter]; ring

/-- **Case-2 Refutation 2 of Theorem `thm:algo_limit` (`main.tex:329-332, 92-94`) — I.I.D. Uniform
Random Signs (every `q ≥ 2`, including even `q ≥ 4`)**:
`regularityGatedActiveMajority` is a single parameter-independent `2`-local isomorphism-invariant
algorithm (`IsPLocal 2 ∧ IsIsoInvariant`) such that under i.i.d. uniform random edge signs
`J ∼ Unif(QEdge n q → Bool)`:
1. On **every** `D`-regular `q`-uniform hypergraph `H` (`1 ≤ D`),
   `E_{J, z ∼ A(H, J)}[maxQXorsatCost H J z] ≥ |E(H)| * (1/2 + q / (2^(q+1) * √3 * √D))`
   (normalized spin-glass advantage `√D * (E[Cost] / |E| - 1/2) ≥ q / (2^(q+1) √3) > 0`, bounded
   strictly away from `0` uniformly in `D` and `n`); yet
2. On `G^q_{ER}(n, p)` with `2 ≤ q`, `2 * q ≤ n`, `0 < p ≤ 1/2`, and mean degree
   `λ = (n - 1).choose (q - 1) * p`,
   `E_{H, J, z ∼ A(H, J)}[maxQXorsatCost H J z] ≤ E_H[|E(H)|] * (1/2 + 4 * q / λ)`
   (normalized spin-glass advantage `√λ * (E[Cost] / E[|E|] - 1/2) ≤ 4 * q / √λ → 0` as `λ → ∞`). -/
theorem refute_thm_algo_limit_random_signs {n q : ℕ} (hq : 2 ≤ q) (hn : 2 * q ≤ n)
    (p : ℝ≥0) (hp0 : 0 < p) (hp_half : (p : ℝ) ≤ 1 / 2) :
    let lam : ℝ := ((n - 1).choose (q - 1) : ℝ) * (p : ℝ)
    let μH := pi (fun _ : QEdge n q ↦ bernoulliPMF p (by exact_mod_cast (by linarith : (p : ℝ) ≤
      1)))
    let μJ := uniformOfFintype (QEdge n q → Bool)
    IsPLocal 2 (regularityGatedActiveMajority (n := n) (q := q)) ∧
    IsIsoInvariant (regularityGatedActiveMajority (n := n) (q := q)) ∧
    (∀ (D : ℕ) (H : UniformHypergraph q (Fin n)), 1 ≤ D → IsDRegular H D →
      (H.edges.card : ℝ) *
          (1 / 2 + (q : ℝ) / ((2 : ℝ) ^ (q + 1) * Real.sqrt 3 * Real.sqrt (D : ℝ))) ≤
        ∑ J : QEdge n q → Bool, (μJ J).toReal *
          ∑ z : SpinString n,
            (regularityGatedActiveMajority (signedOf H J) z).toReal *
              maxQXorsatCost H (signedOf H J).weights z) ∧
    (∑ x : QEdge n q → Bool, (μH x).toReal *
      ∑ J : QEdge n q → Bool, (μJ J).toReal *
        ∑ z : SpinString n,
          (regularityGatedActiveMajority (signedOf (indicatorToHypergraph x) J) z).toReal *
            maxQXorsatCost (indicatorToHypergraph x)
              (signedOf (indicatorToHypergraph x) J).weights z ≤
      (∑ x : QEdge n q → Bool, (μH x).toReal * ((indicatorToHypergraph x).edges.card : ℝ)) *
        (1 / 2 + 4 * (q : ℝ) / lam)) := by
  classical
  have hp1 : p < 1 := by exact_mod_cast (by linarith : (p : ℝ) < 1)
  let lam : ℝ := ((n - 1).choose (q - 1) : ℝ) * (p : ℝ)
  let μH := pi (fun _ : QEdge n q ↦ bernoulliPMF p hp1.le)
  let μJ := uniformOfFintype (QEdge n q → Bool)
  let μω := uniformOfFintype (Fin n → Bool × Bool)
  -- Helper rewriting `∑ z, (A(G) z).toReal * f z = ∑ ω, (μω ω).toReal * f (activeMajoritySpin G ω)`
  have hpush : ∀ (G : SignedHypergraph n q) (f : SpinString n → ℝ),
      ∑ z : SpinString n, (regularityGatedActiveMajority G z).toReal * f z =
        ∑ ω : Fin n → Bool × Bool, (μω ω).toReal * f (activeMajoritySpin G ω) := by
    intro G f
    have hterm : ∀ z : SpinString n,
        (regularityGatedActiveMajority G z).toReal =
          ∑ ω : Fin n → Bool × Bool,
            if z = activeMajoritySpin G ω then (μω ω).toReal else 0 := fun z ↦ by
      simp only [regularityGatedActiveMajority, PMF.map_apply, tsum_fintype]
      rw [ENNReal.toReal_sum (fun ω _ ↦ by split_ifs <;> simp)]
      refine Finset.sum_congr rfl fun ω _ ↦ by
        by_cases h : z = activeMajoritySpin G ω <;> simp [h, μω]
    simp_rw [hterm, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.sum_eq_single (activeMajoritySpin G ω)]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsumJ1 : ∑ J : QEdge n q → Bool, (μJ J).toReal = 1 := by
    have h := PMF.tsum_coe μJ
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), h, ENNReal.toReal_one]
  have hsumω1 : ∑ ω : Fin n → Bool × Bool, (μω ω).toReal = 1 := by
    have h := PMF.tsum_coe μω
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), h, ENNReal.toReal_one]
  refine ⟨regularityGatedActiveMajority_isPLocal, regularityGatedActiveMajority_isIsoInvariant, ?_,
    ?_⟩
  · -- Part 1: `D`-regular lower bound
    intro D H hD hreg
    simp_rw [hpush]
    have hadv := activeMajority_exact_advantage H
    have hrel :
        2 * (∑ J, (μJ J).toReal * ∑ ω, (μω ω).toReal *
          maxQXorsatCost H (signedOf H J).weights (activeMajoritySpin (signedOf H J) ω)) -
        (H.edges.card : ℝ) =
        ∑ J, (μJ J).toReal * ∑ ω, (μω ω).toReal *
          (2 * maxQXorsatCost H (signedOf H J).weights (activeMajoritySpin (signedOf H J) ω) -
            (H.edges.card : ℝ)) := by
      have hinner : ∀ J : QEdge n q → Bool,
          ∑ ω, (μω ω).toReal *
            (2 * maxQXorsatCost H (signedOf H J).weights (activeMajoritySpin (signedOf H J) ω) -
              (H.edges.card : ℝ)) =
          2 * (∑ ω, (μω ω).toReal *
            maxQXorsatCost H (signedOf H J).weights (activeMajoritySpin (signedOf H J) ω)) -
            (H.edges.card : ℝ) := fun J ↦ by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ by ring
        · rw [← Finset.sum_mul, hsumω1, one_mul]
      simp_rw [hinner, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ by ring
      · rw [← Finset.sum_mul, hsumJ1, one_mul]
    have hlow_adv :
        (n : ℝ) * Real.sqrt (D : ℝ) / ((2 : ℝ) ^ q * Real.sqrt 3) ≤
          ∑ v : Fin n, ∑ ω, (μω ω).toReal * ∑ J, (μJ J).toReal *
            (if (ω v).1 = true ∧ passesRegGate H v then
              |activeMajorityScore (signedOf H J) ω v| else 0) := by
      have hv_bound : ∀ v : Fin n,
          Real.sqrt (D : ℝ) / ((2 : ℝ) ^ q * Real.sqrt 3) ≤
            ∑ ω, (μω ω).toReal * ∑ J, (μJ J).toReal *
              (if (ω v).1 = true ∧ passesRegGate H v then
                |activeMajorityScore (signedOf H J) ω v| else 0) := by
        intro v
        have hgate : passesRegGate H v := passesRegGate_of_isDRegular hreg hD v
        have hdegv : vertexDegree H v = D := (isDRegular_iff H D).mp hreg v
        have hω_pt : ∀ ω : Fin n → Bool × Bool,
            (if (ω v).1 = true then ((activeClauseSet H ω v).card : ℝ) else 0) /
                (Real.sqrt 3 * Real.sqrt (D : ℝ)) ≤
              ∑ J, (μJ J).toReal *
                (if (ω v).1 = true ∧ passesRegGate H v then
                  |activeMajorityScore (signedOf H J) ω v| else 0) := by
          intro ω
          by_cases hact : (ω v).1 = true
          · simp only [hact, hgate, and_self, ↓reduceIte]
            have hle_D : (activeClauseSet H ω v).card ≤ D := by
              rw [← hdegv, vertexDegree_eq_card_filter]
              exact Finset.card_le_card fun e he ↦
                Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩
            have hle_DR : ((activeClauseSet H ω v).card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hle_D
            have hm_nn : (0 : ℝ) ≤ ((activeClauseSet H ω v).card : ℝ) := Nat.cast_nonneg _
            have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
            have hlin : ((activeClauseSet H ω v).card : ℝ) / (Real.sqrt 3 * Real.sqrt (D : ℝ)) ≤
                Real.sqrt (((activeClauseSet H ω v).card : ℝ) / 3) := by
              rw [Real.sqrt_div hm_nn, div_le_div_iff₀ (by positivity) (by positivity)]
              have hsq : (((activeClauseSet H ω v).card : ℝ)) ^ 2 ≤
                  ((activeClauseSet H ω v).card : ℝ) * (D : ℝ) := by nlinarith
              have hrt : ((activeClauseSet H ω v).card : ℝ) ≤
                  Real.sqrt ((activeClauseSet H ω v).card : ℝ) * Real.sqrt (D : ℝ) := by
                rw [← Real.sqrt_mul hm_nn]
                calc ((activeClauseSet H ω v).card : ℝ)
                    = Real.sqrt ((((activeClauseSet H ω v).card : ℝ)) ^ 2) :=
                      (Real.sqrt_sq hm_nn).symm
                  _ ≤ Real.sqrt (((activeClauseSet H ω v).card : ℝ) * (D : ℝ)) :=
                    Real.sqrt_le_sqrt hsq
              nlinarith [Real.sqrt_nonneg 3]
            exact hlin.trans (activeMajorityScore_abs_bounds H ω v).1
          · simp [hact]
        calc Real.sqrt (D : ℝ) / ((2 : ℝ) ^ q * Real.sqrt 3)
            = ((D : ℝ) / (2 : ℝ) ^ q) / (Real.sqrt 3 * Real.sqrt (D : ℝ)) := by
              have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
              have hsqD := Real.mul_self_sqrt hD_pos.le
              field_simp [(Real.sqrt_pos.mpr hD_pos).ne',
                (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
              nlinarith
          _ = (∑ ω, (μω ω).toReal * (if (ω v).1 =
            true then ((activeClauseSet H ω v).card : ℝ) else 0)) /
                (Real.sqrt 3 * Real.sqrt (D : ℝ)) := by
              rw [expect_activeClauseSet_card H v, hdegv]
          _ = ∑ ω, (μω ω).toReal *
                ((if (ω v).1 = true then ((activeClauseSet H ω v).card : ℝ) else 0) /
                  (Real.sqrt 3 * Real.sqrt (D : ℝ))) := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω _ ↦ by ring
          _ ≤ ∑ ω, (μω ω).toReal * ∑ J, (μJ J).toReal *
                (if (ω v).1 = true ∧ passesRegGate H v then
                  |activeMajorityScore (signedOf H J) ω v| else 0) :=
              Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hω_pt ω) ENNReal.toReal_nonneg
      calc (n : ℝ) * Real.sqrt (D : ℝ) / ((2 : ℝ) ^ q * Real.sqrt 3)
          = ∑ _v : Fin n, Real.sqrt (D : ℝ) / ((2 : ℝ) ^ q * Real.sqrt 3) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun v _ ↦ hv_bound v
    have hhs : (n : ℝ) * (D : ℝ) = (q : ℝ) * (H.edges.card : ℝ) := by
      exact_mod_cast hreg.handshaking
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm_eq :
        (H.edges.card : ℝ) * ((q : ℝ) / ((2 : ℝ) ^ (q + 1) * Real.sqrt 3 * Real.sqrt (D : ℝ))) =
          ((n : ℝ) * Real.sqrt (D : ℝ) / ((2 : ℝ) ^ q * Real.sqrt 3)) / 2 := by
      have hsqD := Real.mul_self_sqrt hD_pos.le
      rw [pow_succ]
      field_simp [(Real.sqrt_pos.mpr hD_pos).ne',
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
      nlinarith
    linarith
  · -- Part 2: `G^q_{ER}(n, p)` upper bound
    simp_rw [hpush]
    -- For each fixed `H`, `E_{J, ω}[2 Cost - |E|] ≤ (1 / 2) * ∑ v, 1_{passesRegGate H v} * √(deg
    -- v)`
    have hpt_H : ∀ H : UniformHypergraph q (Fin n),
        ∑ J, (μJ J).toReal * ∑ ω, (μω ω).toReal *
          maxQXorsatCost H (signedOf H J).weights (activeMajoritySpin (signedOf H J) ω) ≤
        (H.edges.card : ℝ) / 2 + (1 / 4) *
          ∑ v : Fin n, Real.sqrt (vertexDegree H v : ℝ) * (if passesRegGate H v then (1 : ℝ) else 0)
            := by
      intro H
      have hadv := activeMajority_exact_advantage H
      have hrel :
          2 * (∑ J, (μJ J).toReal * ∑ ω, (μω ω).toReal *
            maxQXorsatCost H (signedOf H J).weights (activeMajoritySpin (signedOf H J) ω)) -
          (H.edges.card : ℝ) =
          ∑ J, (μJ J).toReal * ∑ ω, (μω ω).toReal *
            (2 * maxQXorsatCost H (signedOf H J).weights (activeMajoritySpin (signedOf H J) ω) -
              (H.edges.card : ℝ)) := by
        have hinner : ∀ J : QEdge n q → Bool,
            ∑ ω, (μω ω).toReal *
              (2 * maxQXorsatCost H (signedOf H J).weights (activeMajoritySpin (signedOf H J) ω) -
                (H.edges.card : ℝ)) =
            2 * (∑ ω, (μω ω).toReal *
              maxQXorsatCost H (signedOf H J).weights (activeMajoritySpin (signedOf H J) ω)) -
              (H.edges.card : ℝ) := fun J ↦ by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ by ring
          · rw [← Finset.sum_mul, hsumω1, one_mul]
        simp_rw [hinner, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ by ring
        · rw [← Finset.sum_mul, hsumJ1, one_mul]
      have hup_v : ∀ v : Fin n,
          ∑ ω, (μω ω).toReal * ∑ J, (μJ J).toReal *
            (if (ω v).1 = true ∧ passesRegGate H v then
              |activeMajorityScore (signedOf H J) ω v| else 0) ≤
          (1 / 2) * (Real.sqrt (vertexDegree H v : ℝ) * (if passesRegGate H v then (1 : ℝ) else 0))
            := by
        intro v
        by_cases hrg : passesRegGate H v
        · simp only [hrg, and_true, ↓reduceIte, mul_one]
          have hprob_act : ∑ ω : Fin n → Bool × Bool, (μω ω).toReal *
              (if (ω v).1 = true then (1 : ℝ) else 0) = 1 / 2 := by
            let flipV : (Fin n → Bool × Bool) ≃ (Fin n → Bool × Bool) :=
              { toFun := fun ω ↦ Function.update ω v (!(ω v).1, (ω v).2)
                invFun := fun ω ↦ Function.update ω v (!(ω v).1, (ω v).2)
                left_inv := fun ω ↦ by
                  funext u; by_cases huv : u = v
                  · subst huv; simp [Function.update]
                  · simp [Function.update, huv]
                right_inv := fun ω ↦ by
                  funext u; by_cases huv : u = v
                  · subst huv; simp [Function.update]
                  · simp [Function.update, huv] }
            have h1 : ∑ ω, (μω ω).toReal * (if (ω v).1 = true then (1 : ℝ) else 0) =
                ∑ ω, (μω ω).toReal * (if (ω v).1 = false then (1 : ℝ) else 0) := by
              rw [Fintype.sum_equiv flipV _ _ fun ω ↦ ?_]
              have hμ : (μω (flipV ω)).toReal = (μω ω).toReal := by
                simp [μω, uniformOfFintype_apply]
              rw [hμ]; simp only [flipV, Equiv.coe_fn_mk, Function.update_self]
              cases (ω v).1 <;> simp
            have h2 : (∑ ω, (μω ω).toReal * (if (ω v).1 = true then (1 : ℝ) else 0)) +
                (∑ ω, (μω ω).toReal * (if (ω v).1 = false then (1 : ℝ) else 0)) = 1 := by
              rw [← Finset.sum_add_distrib]
              calc ∑ ω, ((μω ω).toReal * (if (ω v).1 = true then (1 : ℝ) else 0) +
                    (μω ω).toReal * (if (ω v).1 = false then (1 : ℝ) else 0))
                  = ∑ ω, (μω ω).toReal := Finset.sum_congr rfl fun ω _ ↦ by
                      cases (ω v).1 <;> simp
                _ = 1 := hsumω1
            linarith
          calc ∑ ω, (μω ω).toReal * ∑ J, (μJ J).toReal *
                (if (ω v).1 = true then |activeMajorityScore (signedOf H J) ω v| else 0)
              ≤ ∑ ω, (μω ω).toReal * (Real.sqrt (vertexDegree H v : ℝ) *
                  (if (ω v).1 = true then (1 : ℝ) else 0)) := by
                refine Finset.sum_le_sum fun ω _ ↦
                  mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                by_cases hact : (ω v).1 = true
                · simp only [hact, ↓reduceIte, mul_one]
                  have hsub : (activeClauseSet H ω v).card ≤ vertexDegree H v := by
                    rw [vertexDegree_eq_card_filter]
                    exact Finset.card_le_card fun e he ↦
                      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
                        (Finset.mem_filter.mp he).2.1⟩
                  exact (activeMajorityScore_abs_bounds H ω v).2.trans
                    (Real.sqrt_le_sqrt (by exact_mod_cast hsub))
                · simp [hact]
            _ = Real.sqrt (vertexDegree H v : ℝ) *
                  ∑ ω, (μω ω).toReal * (if (ω v).1 = true then (1 : ℝ) else 0) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ by ring
            _ = (1 / 2) * Real.sqrt (vertexDegree H v : ℝ) := by rw [hprob_act]; ring
        · simp [hrg]
      have htot := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hup_v v
      rw [← Finset.mul_sum] at htot
      linarith
    -- Take expectation over `H ∼ G^q_{ER}(n, p)` using `er_expect_weight_mul_passesRegGate_le` with
    -- `w d = √d`
    have hlam_pos : 0 < lam := by
      have hch : 0 < (n - 1).choose (q - 1) := Nat.choose_pos (by omega)
      have hp' : (0 : ℝ) < (p : ℝ) := NNReal.coe_pos.mpr hp0
      have hchR : (0 : ℝ) < ((n - 1).choose (q - 1) : ℝ) := Nat.cast_pos.mpr hch
      positivity
    have hfactor :
        8 / Real.sqrt (((n - 2).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤
          16 / Real.sqrt lam := by
      have hch2 : lam / 4 ≤ ((n - 2).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
        have h1 : ((n - 1).choose (q - 1) : ℝ) ≤ 2 * ((n - 2).choose (q - 1) : ℝ) := by
          exact_mod_cast choose_pred_le_two_mul hq hn
        have hp' : (0 : ℝ) ≤ (p : ℝ) := p.coe_nonneg
        have hlam_eq : lam = ((n - 1).choose (q - 1) : ℝ) * (p : ℝ) := rfl
        have h1p : lam ≤ 2 * (((n - 2).choose (q - 1) : ℝ) * (p : ℝ)) := by
          rw [hlam_eq]; nlinarith
        nlinarith
      have hsq : Real.sqrt lam / 2 ≤
          Real.sqrt (((n - 2).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
        have h1 := Real.sqrt_le_sqrt hch2
        rwa [Real.sqrt_div hlam_pos.le, show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      have hsq_pos : 0 < Real.sqrt lam / 2 := div_pos (Real.sqrt_pos.mpr hlam_pos) (by norm_num)
      calc 8 / Real.sqrt (((n - 2).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
          ≤ 8 / (Real.sqrt lam / 2) := div_le_div_of_nonneg_left (by norm_num) hsq_pos hsq
        _ = 16 / Real.sqrt lam := by ring
    have hsumH1 : ∑ x : QEdge n q → Bool, (μH x).toReal = 1 := by
      have h := PMF.tsum_coe μH
      rw [tsum_fintype] at h
      rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), h, ENNReal.toReal_one]
    have hEsqrt_le : ∀ v : Fin n,
        ∑ x : QEdge n q →
          Bool, (μH x).toReal * Real.sqrt (vertexDegree (indicatorToHypergraph x) v : ℝ) ≤
          Real.sqrt lam := by
      intro v
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (QEdge n q → Bool))
        (fun x ↦ Real.sqrt (μH x).toReal)
        (fun x ↦ Real.sqrt (μH x).toReal * Real.sqrt (vertexDegree (indicatorToHypergraph x) v : ℝ))
      have hL : ∑ x, Real.sqrt (μH x).toReal *
          (Real.sqrt (μH x).toReal * Real.sqrt (vertexDegree (indicatorToHypergraph x) v : ℝ)) =
          ∑ x, (μH x).toReal * Real.sqrt (vertexDegree (indicatorToHypergraph x) v : ℝ) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
      have hR1 : ∑ x, Real.sqrt (μH x).toReal ^ 2 = 1 := by
        rw [← hsumH1]
        exact Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg
      have hR2 : ∑ x, (Real.sqrt (μH x).toReal *
          Real.sqrt (vertexDegree (indicatorToHypergraph x) v : ℝ)) ^ 2 = lam := by
        dsimp only [lam]
        rw [← er_expect_vertexDegree (n := n) (q := q) (by omega) (by omega) p hp1.le v]
        refine Finset.sum_congr rfl fun x _ ↦ by
          rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [hL, hR1, hR2, one_mul] at hcs
      have hnn : 0 ≤
        ∑ x, (μH x).toReal * Real.sqrt (vertexDegree (indicatorToHypergraph x) v : ℝ) :=
        Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
      calc ∑ x, (μH x).toReal * Real.sqrt (vertexDegree (indicatorToHypergraph x) v : ℝ)
          = Real.sqrt ((∑ x, (μH x).toReal *
              Real.sqrt (vertexDegree (indicatorToHypergraph x) v : ℝ)) ^ 2) :=
                (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt lam := Real.sqrt_le_sqrt hcs
    have hEedges := er_expect_edges_card (n := n) (q := q) (by omega) (by omega) p hp1.le
    calc ∑ x, (μH x).toReal * ∑ J, (μJ J).toReal * ∑ ω, (μω ω).toReal *
          maxQXorsatCost (indicatorToHypergraph x)
            (signedOf (indicatorToHypergraph x) J).weights
            (activeMajoritySpin (signedOf (indicatorToHypergraph x) J) ω)
        ≤ ∑ x, (μH x).toReal * (((indicatorToHypergraph x).edges.card : ℝ) / 2 + (1 / 4) *
            ∑ v : Fin n, Real.sqrt (vertexDegree (indicatorToHypergraph x) v : ℝ) *
              (if passesRegGate (indicatorToHypergraph x) v then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt_H _) ENNReal.toReal_nonneg
      _ = (∑ x, (μH x).toReal * ((indicatorToHypergraph x).edges.card : ℝ)) / 2 + (1 / 4) *
            ∑ v : Fin n, ∑ x, (μH x).toReal *
              (Real.sqrt (vertexDegree (indicatorToHypergraph x) v : ℝ) *
                (if passesRegGate (indicatorToHypergraph x) v then (1 : ℝ) else 0)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ ↦ by ring
          · simp_rw [← mul_assoc, mul_comm _ ((1 : ℝ) / 4), mul_assoc, ← Finset.mul_sum]
            congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ (∑ x, (μH x).toReal * ((indicatorToHypergraph x).edges.card : ℝ)) / 2 + (1 / 4) *
            ∑ _v : Fin n, (16 : ℝ) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ ?_)
            (by norm_num))
          have h1 := er_expect_weight_mul_passesRegGate_le hq (by omega) p hp0 hp1 v
            (fun d ↦ Real.sqrt (d : ℝ)) (fun d ↦ Real.sqrt_nonneg _)
          have h2 : (8 / Real.sqrt (((n - 2).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) *
              (∑ x, (μH x).toReal * Real.sqrt (vertexDegree (indicatorToHypergraph x) v : ℝ)) ≤
              (16 / Real.sqrt lam) * Real.sqrt lam :=
            mul_le_mul hfactor (hEsqrt_le v)
              (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _))
              (by positivity)
          have h3 : (16 / Real.sqrt lam) * Real.sqrt lam = 16 := by
            field_simp [(Real.sqrt_pos.mpr hlam_pos).ne']
          exact h1.trans (h2.trans_eq h3)
      _ = (∑ x, (μH x).toReal * ((indicatorToHypergraph x).edges.card : ℝ)) *
            (1 / 2 + 4 * (q : ℝ) / lam) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hEq : ∑ x, (μH x).toReal * ((indicatorToHypergraph x).edges.card : ℝ) =
              (n : ℝ) * lam / (q : ℝ) := hEedges
          rw [hEq]
          have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hqne, hlam_pos.ne']
          ring

/-- **Literal negation of random-sign local-algorithm transfer (`thm:algo_limit`,
`main.tex:329-332`, all `q ≥ 2` including even `q ≥ 4`)**: for every `q ≥ 2`, `n ≥ 2 * q`,
`0 < p ≤ 1/2`, and any `c < q / (2^(q+1) * √3)`, it is false that every `2`-local
isomorphism-invariant algorithm `A` achieving expected Max-`q`-XORSAT fraction at most
`1/2 + 4 * q / λ` on `G^q_{ER}(n, p)` under i.i.d. uniform random signs also satisfies
`E_{J, z ∼ A(H, J)}[Cost] ≤ |E(H)| * (1/2 + c / √D)` on every `D`-regular `q`-uniform
hypergraph (`1 ≤ D`). -/
theorem not_thm_algo_limit_random_signs {n q : ℕ} (hq : 2 ≤ q) (hn : 2 * q ≤ n)
    (p : ℝ≥0) (hp0 : 0 < p) (hp_half : (p : ℝ) ≤ 1 / 2)
    {c : ℝ} (hc : c < (q : ℝ) / ((2 : ℝ) ^ (q + 1) * Real.sqrt 3)) :
    let lam : ℝ := ((n - 1).choose (q - 1) : ℝ) * (p : ℝ)
    let μH := pi (fun _ : QEdge n q ↦
      bernoulliPMF p (by exact_mod_cast (by linarith : (p : ℝ) ≤ 1)))
    let μJ := uniformOfFintype (QEdge n q → Bool)
    ¬ (∀ (A : SignedHypergraph n q → PMF (SpinString n)),
        IsPLocal 2 A → IsIsoInvariant A →
        (∑ x : QEdge n q → Bool, (μH x).toReal *
          ∑ J : QEdge n q → Bool, (μJ J).toReal *
            ∑ z : SpinString n,
              (A (signedOf (indicatorToHypergraph x) J) z).toReal *
                maxQXorsatCost (indicatorToHypergraph x)
                  (signedOf (indicatorToHypergraph x) J).weights z ≤
          (∑ x : QEdge n q → Bool,
            (μH x).toReal * ((indicatorToHypergraph x).edges.card : ℝ)) *
            (1 / 2 + 4 * (q : ℝ) / lam)) →
        ∀ (D : ℕ) (H : UniformHypergraph q (Fin n)), 1 ≤ D → IsDRegular H D →
          ∑ J : QEdge n q → Bool, (μJ J).toReal *
            ∑ z : SpinString n,
              (A (signedOf H J) z).toReal * maxQXorsatCost H (signedOf H J).weights z ≤
            (H.edges.card : ℝ) * (1 / 2 + c / Real.sqrt (D : ℝ))) := by
  intro lam μH μJ htrans
  obtain ⟨hloc, hiso, hreg_lb, her⟩ := refute_thm_algo_limit_random_signs hq hn p hp0 hp_half
  have hD : 1 ≤ (n - 1).choose (q - 1) := Nat.choose_pos (by omega)
  have hreg := isDRegular_completeUniformHypergraph (n := n) (q := q) (by omega) (by omega)
  have hup := htrans regularityGatedActiveMajority hloc hiso her
    ((n - 1).choose (q - 1)) (completeUniformHypergraph n q) hD hreg
  have hlo := hreg_lb ((n - 1).choose (q - 1)) (completeUniformHypergraph n q) hD hreg
  have hcard_pos : (0 : ℝ) < ((completeUniformHypergraph n q).edges.card : ℝ) := by
    rw [completeUniformHypergraph_edges_card]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsqrtD : (0 : ℝ) < Real.sqrt (((n - 1).choose (q - 1) : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD)
  have hlt : c / Real.sqrt (((n - 1).choose (q - 1) : ℕ) : ℝ) <
      (q : ℝ) / ((2 : ℝ) ^ (q + 1) * Real.sqrt 3 *
        Real.sqrt (((n - 1).choose (q - 1) : ℕ) : ℝ)) := by
    rw [show (q : ℝ) / ((2 : ℝ) ^ (q + 1) * Real.sqrt 3 *
          Real.sqrt (((n - 1).choose (q - 1) : ℕ) : ℝ)) =
        ((q : ℝ) / ((2 : ℝ) ^ (q + 1) * Real.sqrt 3)) /
          Real.sqrt (((n - 1).choose (q - 1) : ℕ) : ℝ) by ring]
    exact div_lt_div_of_pos_right hc hsqrtD
  nlinarith
end

end Papers.arxiv_2404_06087
