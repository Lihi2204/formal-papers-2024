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

public import Papers.arxiv_2404_06087.EdgeRemoval
public import Papers.arxiv_2404_06087.QAOALocality
public import Papers.arxiv_2404_06087.RandomSignRefutation
public import Papers.arxiv_2404_06087.Refutation

import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intermediate Claim Refutations, Non-Vacuity Witness, and Sharp Repairs

This module formalizes:

1. **Disproofs of intermediate claims (`main.tex:375-380, 489`)**:
   - `refute_p_locally_same`: fraction of degree-`D` vertices is `1` on `D`-regular hypergraphs vs
     at most `12 / √λ` in expectation on `G^q_{ER}(n, p)` uniformly in `D`.
   - `refute_sub_inv_sqrt_edge_modification`: exact deterministic symmetric-difference lower bound
     and Step-2 lower bound `|E(H) \ E(H₀)| ≥ m log λ / √λ` (`main.tex:375-380`).
2. **Public standing-hypothesis non-vacuity witness**:
   - `witnessHypergraph4Reg2`, `nonvacuity_standing_hypotheses`: explicit `q = 4, n = 8, D = 2`
     regular hypergraph inhabiting `IsDRegular`, QAOA `IsPLocal 1 ∧ IsIsoInvariant`, and both
     regularity-gated `IsPLocal 2 ∧ IsIsoInvariant` algorithms.
3. **Sharp repairs**:
   - `repaired_local_transfer_of_ball_agreement`: exact clause-level transfer under `p`-ball
     agreement for every `p`-local algorithm.
   - `localTrimG`, `localTrimWrap`, `localTrimWrap_eq_on_regular`,
     `localTrimWrap_isIsoInvariant`, `localTrimG_er_removed_le`: 1-local excess-degree trimming
     wrapper matching `EdgeRemoval.expect_er_excessIncident_le`.
-/

open Finset TauCeti Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2404_06087

public section

/-! ### Refutations of `main.tex:489` and `main.tex:375-380` -/

/-- **Refutation of `main.tex:489` (`"both graphs are p-locally the same"`)**:
Already at depth `p = 1`, every `D`-regular hypergraph has fraction `1` of degree-`D` vertices,
whereas in `G^q_{ER}(n, p)` (`2 ≤ q ≤ n`, `0 < p ≤ 1/2`, mean degree
`λ = (n - 1).choose (q - 1) * p`),
the expected fraction of degree-`D` vertices is at most `12 / √λ` **uniformly in `D : ℕ`**. -/
theorem refute_p_locally_same {n q : ℕ} (hq : 2 ≤ q) (hqn : q ≤ n)
    (p : ℝ≥0) (hp0 : 0 < p) (hp_half : (p : ℝ) ≤ 1 / 2) (D : ℕ) :
    let lam : ℝ := ((n - 1).choose (q - 1) : ℝ) * (p : ℝ)
    let μ := pi (fun _ : QEdge n q ↦ bernoulliPMF p (by exact_mod_cast (by linarith : (p : ℝ) ≤ 1)))
    (∀ H : UniformHypergraph q (Fin n), IsDRegular H D →
      ((Finset.univ.filter (fun v : Fin n ↦ vertexDegree H v = D)).card : ℝ) / (n : ℝ) = 1) ∧
    (∑ x : QEdge n q → Bool, (μ x).toReal *
      (((Finset.univ.filter (fun v : Fin n ↦
        vertexDegree (indicatorToHypergraph x) v = D)).card : ℝ) / (n : ℝ)) ≤
      12 / Real.sqrt lam) := by
  classical
  have hp1 : p < 1 := by exact_mod_cast (by linarith : (p : ℝ) < 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let lam : ℝ := ((n - 1).choose (q - 1) : ℝ) * (p : ℝ)
  let μ := pi (fun _ : QEdge n q ↦ bernoulliPMF p hp1.le)
  constructor
  · intro H hreg
    have hfilt : Finset.univ.filter (fun v : Fin n ↦ vertexDegree H v = D) = Finset.univ := by
      ext v; simp [(isDRegular_iff H D).mp hreg v]
    rw [hfilt, Finset.card_univ, Fintype.card_fin, div_self hn_pos.ne']
  · have hlam_pos : 0 < lam := by
      have hch : 0 < (n - 1).choose (q - 1) := Nat.choose_pos (by omega)
      have hp' : (0 : ℝ) < (p : ℝ) := NNReal.coe_pos.mpr hp0
      have hchR : (0 : ℝ) < ((n - 1).choose (q - 1) : ℝ) := Nat.cast_pos.mpr hch
      positivity
    have hbound : 8 / Real.sqrt (((n - 1).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤
        12 / Real.sqrt lam := by
      have hhalf : lam / 2 ≤ ((n - 1).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
        simp only [lam]; nlinarith
      have hsq : Real.sqrt lam / Real.sqrt 2 ≤
          Real.sqrt (((n - 1).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
        simpa [Real.sqrt_div hlam_pos.le] using Real.sqrt_le_sqrt hhalf
      have hsq_pos : 0 < Real.sqrt lam / Real.sqrt 2 :=
        div_pos (Real.sqrt_pos.mpr hlam_pos) (Real.sqrt_pos.mpr (by norm_num))
      have h2 : Real.sqrt 2 ≤ 3 / 2 := by
        have hsq2 : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
        calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq2
          _ = 3 / 2 := Real.sqrt_sq (by norm_num)
      calc 8 / Real.sqrt (((n - 1).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
          ≤ 8 / (Real.sqrt lam / Real.sqrt 2) := div_le_div_of_nonneg_left (by norm_num) hsq_pos hsq
        _ = (8 * Real.sqrt 2) / Real.sqrt lam := by
            have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
            field_simp [(Real.sqrt_pos.mpr hlam_pos).ne', h2pos.ne']
        _ ≤ 12 / Real.sqrt lam := div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have hswap :
        ∑ x : QEdge n q → Bool, (μ x).toReal *
          (((Finset.univ.filter (fun v : Fin n ↦
            vertexDegree (indicatorToHypergraph x) v = D)).card : ℝ) / (n : ℝ)) =
        (∑ v : Fin n, (μ.toOuterMeasure
          {x : QEdge n q →
            Bool | vertexDegree (indicatorToHypergraph x) v = D}).toReal) / (n : ℝ) := by
      simp_rw [toOuterMeasure_toReal_eq_sum_ite]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum, mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ by
        by_cases h : vertexDegree (indicatorToHypergraph x) v = D <;>
          simp [Set.mem_ofPred_eq, h]
    rw [hswap]
    calc (∑ v : Fin n, (μ.toOuterMeasure {x | vertexDegree (indicatorToHypergraph x) v =
      D}).toReal) /
          (n : ℝ)
        ≤ (∑ _v : Fin n, (12 / Real.sqrt lam)) / (n : ℝ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ ↦ ?_) hn_pos.le
          exact (er_prob_vertexDegree_eq_le hq hqn p hp0 hp1 v D).trans hbound
      _ = 12 / Real.sqrt lam := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hn_pos.ne']

/-- **Refutation of `main.tex:375-380` (`o_λ(1/√λ)` edge-modification claim)**:
1. (Deterministic degree-variation lower bound) For any `q`-uniform hypergraphs `G, H` on `Fin n`
   with `IsDRegular H D`, `∑ v, |deg_G(v) - D| ≤ q * (|E(G) \ E(H)| + |E(H) \ E(G)|)`.
2. (Step-2 lower bound) Converting any trimmed hypergraph `H₀` (`|E(H₀)| ≤ m`) to a
   `D`-regular hypergraph `H` (`H₀.edges ⊆ H.edges`, `D = excessThreshold lam` where
   `lam = q * m / n ≥ 1`) requires adding at least `m * log lam / √lam` edges — strictly exceeding
   `o_λ(m / √λ)` (and even `m / √λ` for `lam ≥ 3`). -/
theorem refute_sub_inv_sqrt_edge_modification {n q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    (∀ (G H : UniformHypergraph q (Fin n)) (D : ℕ), IsDRegular H D →
      ∑ v : Fin n, Int.natAbs ((vertexDegree G v : ℤ) - (D : ℤ)) ≤
        q * ((G.edges \ H.edges).card + (H.edges \ G.edges).card)) ∧
    (∀ (m : ℕ) (H₀ H : UniformHypergraph q (Fin n)),
      let lam : ℝ := (q : ℝ) * (m : ℝ) / (n : ℝ)
      1 ≤ lam → H₀.edges.card ≤ m → H₀.edges ⊆ H.edges → IsDRegular H (excessThreshold lam) →
      (m : ℝ) * Real.log lam / Real.sqrt lam ≤ ((H.edges \ H₀.edges).card : ℝ)) := by
  classical
  constructor
  · intro G H D hreg
    have hdeg_diff : ∀ v : Fin n,
        Int.natAbs ((vertexDegree G v : ℤ) - (D : ℤ)) ≤
          ((G.edges \ H.edges).filter (v ∈ ·)).card +
            ((H.edges \ G.edges).filter (v ∈ ·)).card := by
      intro v
      have hH : vertexDegree H v = D := (isDRegular_iff H D).mp hreg v
      rw [← hH, vertexDegree_eq_card_filter, vertexDegree_eq_card_filter]
      let A := G.edges.filter (v ∈ ·)
      let B := H.edges.filter (v ∈ ·)
      have hA : A.card = (A ∩ B).card + (A \ B).card := (Finset.card_inter_add_card_sdiff A B).symm
      have hB : B.card = (B ∩ A).card + (B \ A).card := (Finset.card_inter_add_card_sdiff B A).symm
      have hint : (A ∩ B).card = (B ∩ A).card := by rw [Finset.inter_comm]
      have hs1 : A \ B = (G.edges \ H.edges).filter (v ∈ ·) := by
        ext e; simp only [A, B, Finset.mem_sdiff, Finset.mem_filter]; tauto
      have hs2 : B \ A = (H.edges \ G.edges).filter (v ∈ ·) := by
        ext e; simp only [A, B, Finset.mem_sdiff, Finset.mem_filter]; tauto
      rw [← hs1, ← hs2]
      have hZ : (A.card : ℤ) - (B.card : ℤ) = ((A \ B).card : ℤ) - ((B \ A).card : ℤ) := by
        omega
      rw [hZ]; omega
    have hsum_filt : ∀ (E : Finset (Finset (Fin n))), (∀ e ∈ E, e.card = q) →
        ∑ v : Fin n, (E.filter (v ∈ ·)).card = q * E.card := by
      intro E hcard
      let H' : UniformHypergraph q (Fin n) := ⟨E, hcard⟩
      have h := sum_vertexDegree_eq_q_mul_edges H'
      simp only [vertexDegree_eq_card_filter] at h
      exact h
    calc ∑ v : Fin n, Int.natAbs ((vertexDegree G v : ℤ) - (D : ℤ))
        ≤ ∑ v : Fin n, (((G.edges \ H.edges).filter (v ∈ ·)).card +
            ((H.edges \ G.edges).filter (v ∈ ·)).card) := Finset.sum_le_sum fun v _ ↦ hdeg_diff v
      _ = (∑ v : Fin n, ((G.edges \ H.edges).filter (v ∈ ·)).card) +
            (∑ v : Fin n, ((H.edges \ G.edges).filter (v ∈ ·)).card) := Finset.sum_add_distrib
      _ = q * (G.edges \ H.edges).card + q * (H.edges \ G.edges).card := by
          rw [hsum_filt _ (fun e he ↦ G.edge_card e (Finset.mem_sdiff.mp he).1),
            hsum_filt _ (fun e he ↦ H.edge_card e (Finset.mem_sdiff.mp he).1)]
      _ = q * ((G.edges \ H.edges).card + (H.edges \ G.edges).card) := by ring
  · intro m H₀ H lam hlam hH₀_le hsub hreg
    have hhs : (n : ℝ) * (excessThreshold lam : ℝ) = (q : ℝ) * (H.edges.card : ℝ) := by
      exact_mod_cast hreg.handshaking
    have hceil : lam + Real.sqrt lam * Real.log lam ≤ (excessThreshold lam : ℝ) :=
      le_excessThreshold lam
    have hdiff : ((H.edges \ H₀.edges).card : ℝ) = (H.edges.card : ℝ) - (H₀.edges.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlam_pos : 0 < lam := by linarith
    have hH₀R : (H₀.edges.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hH₀_le
    have hqE : (q : ℝ) * (m : ℝ) + (n : ℝ) * Real.sqrt lam * Real.log lam ≤
        (q : ℝ) * (H.edges.card : ℝ) := by
      have h1 : (n : ℝ) * (lam + Real.sqrt lam * Real.log lam) ≤
        (n : ℝ) * (excessThreshold lam : ℝ) :=
        mul_le_mul_of_nonneg_left hceil hn_pos.le
      have hnl : (n : ℝ) * lam = (q : ℝ) * (m : ℝ) := by
        simp only [lam]; field_simp [hn_pos.ne']
      linarith
    have hmain : (n : ℝ) * Real.sqrt lam * Real.log lam / (q : ℝ) ≤
        ((H.edges \ H₀.edges).card : ℝ) := by
      rw [hdiff, div_le_iff₀ hq_pos]
      nlinarith
    have heq : (m : ℝ) * Real.log lam / Real.sqrt lam =
        (n : ℝ) * Real.sqrt lam * Real.log lam / (q : ℝ) := by
      have hnl : (n : ℝ) * lam = (q : ℝ) * (m : ℝ) := by
        simp only [lam]; field_simp [hn_pos.ne']
      field_simp [hq_pos.ne', (Real.sqrt_pos.mpr hlam_pos).ne']
      rw [Real.sq_sqrt hlam_pos.le]
      calc (m : ℝ) * Real.log lam * (q : ℝ)
          = Real.log lam * ((q : ℝ) * (m : ℝ)) := by ring
        _ = Real.log lam * ((n : ℝ) * lam) := by rw [← hnl]
        _ = Real.log lam * lam * (n : ℝ) := by ring
    linarith

/-! ### Public standing-hypothesis non-vacuity witness (`q = 4, n = 8, D = 2`) -/

/-- Explicit non-degenerate `2`-regular `4`-uniform hypergraph on `Fin 8` with `4` hyperedges
`{0,1,2,3}, {2,3,4,5}, {4,5,6,7}, {6,7,0,1}` (even `q = 4`, matching the paper's QAOA regime). -/
def witnessHypergraph4Reg2 : UniformHypergraph 4 (Fin 8) where
  edges := {{0, 1, 2, 3}, {2, 3, 4, 5}, {4, 5, 6, 7}, {6, 7, 0, 1}}
  edge_card := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide

/-- **Public standing-hypothesis non-vacuity witness**: the standing assumptions of
`arXiv:2404.06087`
and of our refutation theorems are jointly inhabited on the non-degenerate intended-domain
`q = 4, n = 8, D = 2` hypergraph `witnessHypergraph4Reg2`, together with depth-`1` QAOA
(`IsPLocal 1 ∧ IsIsoInvariant`) and both `2`-local regularity-gated algorithms
(`IsPLocal 2 ∧ IsIsoInvariant`). -/
theorem nonvacuity_standing_hypotheses :
    IsDRegular witnessHypergraph4Reg2 2 ∧
    witnessHypergraph4Reg2.edges.card = 4 ∧
    (∃ γ β : Fin 1 → ℝ,
      IsPLocal 1 (qaoaMaxQXorsatAlg (n := 8) (q := 4) γ β) ∧
      IsIsoInvariant (qaoaMaxQXorsatAlg (n := 8) (q := 4) γ β)) ∧
    IsPLocal 2 (regularityGatedAllPlus (n := 8) (q := 4)) ∧
    IsIsoInvariant (regularityGatedAllPlus (n := 8) (q := 4)) ∧
    IsPLocal 2 (regularityGatedActiveMajority (n := 8) (q := 4)) ∧
    IsIsoInvariant (regularityGatedActiveMajority (n := 8) (q := 4)) := by
  refine ⟨?_, by decide, ⟨fun _ ↦ 1, fun _ ↦ 1,
      qaoaMaxQXorsatAlg_isPLocal _ _, qaoaMaxQXorsatAlg_isIsoInvariant _ _⟩,
    regularityGatedAllPlus_isPLocal, regularityGatedAllPlus_isIsoInvariant,
    regularityGatedActiveMajority_isPLocal, regularityGatedActiveMajority_isIsoInvariant⟩
  rw [isDRegular_iff]
  intro v
  rw [vertexDegree_eq_card_filter]
  fin_cases v <;> decide

/-! ### Sharp Repairs: Ball-Agreement Transfer and 1-Local Trimming Wrapper -/

/-- **Sharp Repair 1 (Clause-level transfer under signed `p`-ball agreement)**:
For **every** `p`-local algorithm `A` (`IsPLocal p A`) and any two signed hypergraphs
`G₁, G₂ : SignedHypergraph n q`, if an edge `e ∈ G₁.graph.edges ∩ G₂.graph.edges` satisfies
`G₁.ballSubgraph e p = G₂.ballSubgraph e p` and `G₁.weights e = G₂.weights e`, then `A G₁` and
`A G₂` achieve the exact same expected clause satisfaction on `e`. Consequently,
`|E_{A(G₁)}[maxQXorsatCost G₁] - E_{A(G₂)}[maxQXorsatCost G₂]|` is bounded by the symmetric
difference of edge sets plus the number of shared edges whose signed `p`-balls differ. -/
theorem repaired_local_transfer_of_ball_agreement {n q p : ℕ}
    (A : SignedHypergraph n q → PMF (SpinString n)) (hloc : IsPLocal p A)
    (G₁ G₂ : SignedHypergraph n q) :
    |∑ z : SpinString n, (A G₁ z).toReal * maxQXorsatCost G₁.graph G₁.weights z -
      ∑ z : SpinString n, (A G₂ z).toReal * maxQXorsatCost G₂.graph G₂.weights z| ≤
      ((G₁.graph.edges \ G₂.graph.edges).card : ℝ) +
      ((G₂.graph.edges \ G₁.graph.edges).card : ℝ) +
      ((by classical exact
        ((G₁.graph.edges ∩ G₂.graph.edges).filter (fun e ↦
          G₁.ballSubgraph e p ≠ G₂.ballSubgraph e p ∨ G₁.weights e ≠ G₂.weights e)).card
        : ℕ) : ℝ) := by
  classical
  let E₁ := G₁.graph.edges
  let E₂ := G₂.graph.edges
  let Shared := E₁ ∩ E₂
  let Bad := Shared.filter (fun e ↦
    G₁.ballSubgraph e p ≠ G₂.ballSubgraph e p ∨ G₁.weights e ≠ G₂.weights e)
  let Good := Shared.filter (fun e ↦
    ¬(G₁.ballSubgraph e p ≠ G₂.ballSubgraph e p ∨ G₁.weights e ≠ G₂.weights e))
  have hsum_prob : ∀ G : SignedHypergraph n q, ∑ z : SpinString n, (A G z).toReal = 1 := fun G ↦ by
    have h := PMF.tsum_coe (A G)
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), h, ENNReal.toReal_one]
  -- Clause expectation in `[0, 1]`
  have hclause_bounds : ∀ (G : SignedHypergraph n q) (e : Finset (Fin n)),
      0 ≤ ∑ z : SpinString n, (A G z).toReal *
          ((1 + spinSign (G.weights e) * clauseParity e z) / 2) ∧
      ∑ z : SpinString n, (A G z).toReal *
          ((1 + spinSign (G.weights e) * clauseParity e z) / 2) ≤ 1 := by
    intro G e
    have hpt : ∀ z : SpinString n,
        0 ≤ (1 + spinSign (G.weights e) * clauseParity e z) / 2 ∧
        (1 + spinSign (G.weights e) * clauseParity e z) / 2 ≤ 1 := fun z ↦ by
      rcases clauseParity_eq_one_or_neg_one e z with h | h <;>
        cases G.weights e <;> simp [h]
    constructor
    · exact Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (hpt z).1
    · calc ∑ z, (A G z).toReal * ((1 + spinSign (G.weights e) * clauseParity e z) / 2)
          ≤ ∑ z, (A G z).toReal * 1 :=
            Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hpt z).2 ENNReal.toReal_nonneg
        _ = 1 := by simpa using hsum_prob G
  -- Agreement of expected clause satisfaction for `e ∈ Good`
  have hgood_eq : ∀ e ∈ Good,
      ∑ z : SpinString n, (A G₁ z).toReal *
        ((1 + spinSign (G₁.weights e) * clauseParity e z) / 2) =
      ∑ z : SpinString n, (A G₂ z).toReal *
        ((1 + spinSign (G₂.weights e) * clauseParity e z) / 2) := by
    intro e he
    have hcond := (Finset.mem_filter.mp he).2
    push Not at hcond
    rcases hcond with ⟨hbeq, hweq⟩
    have hmar : (A G₁).map (restrictSpin e) = (A G₂).map (restrictSpin e) := by
      rw [hloc.local_dist_det G₁ e, hbeq, ← hloc.local_dist_det G₂ e]
    let eval (y : {u : Fin n // u ∈ e} → Bool) : ℝ :=
      (1 + spinSign (G₁.weights e) * ∏ u : {u : Fin n // u ∈ e}, spinSign (y u)) / 2
    have hpush : ∀ G : SignedHypergraph n q,
        ∑ z : SpinString n, (A G z).toReal * eval (restrictSpin e z) =
          ∑ y : {u : Fin n // u ∈ e} → Bool, ((A G).map (restrictSpin e) y).toReal * eval y := by
      intro G
      have hterm : ∀ y : {u : Fin n // u ∈ e} → Bool,
          ((A G).map (restrictSpin e) y).toReal =
            ∑ z : SpinString n, if y = restrictSpin e z then (A G z).toReal else 0 := fun y ↦ by
        rw [PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun z _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
        refine Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
      simp_rw [hterm, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single (restrictSpin e z)]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have heval_eq : ∀ (G : SignedHypergraph n q), G.weights e = G₁.weights e → ∀ z : SpinString n,
        (1 + spinSign (G.weights e) * clauseParity e z) / 2 = eval (restrictSpin e z) := by
      intro G hw z
      simp only [eval, hw, clauseParity_eq_prod, restrictSpin_apply]
      rw [← Finset.prod_coe_sort e (fun v ↦ spinSign (z v))]
    simp_rw [heval_eq G₁ rfl, heval_eq G₂ hweq.symm, hpush G₁, hpush G₂, hmar]
  -- Swap sums and split `E₁ = (E₁ \ E₂) ∪ Good ∪ Bad`, `E₂ = (E₂ \ E₁) ∪ Good ∪ Bad`
  let c₁ (e : Finset (Fin n)) : ℝ :=
    ∑ z : SpinString n, (A G₁ z).toReal * ((1 + spinSign (G₁.weights e) * clauseParity e z) / 2)
  let c₂ (e : Finset (Fin n)) : ℝ :=
    ∑ z : SpinString n, (A G₂ z).toReal * ((1 + spinSign (G₂.weights e) * clauseParity e z) / 2)
  have hS1 : ∑ z, (A G₁ z).toReal * maxQXorsatCost G₁.graph G₁.weights z = ∑ e ∈ E₁, c₁ e := by
    simp_rw [maxQXorsatCost_eq_sum, Finset.mul_sum]; exact Finset.sum_comm
  have hS2 : ∑ z, (A G₂ z).toReal * maxQXorsatCost G₂.graph G₂.weights z = ∑ e ∈ E₂, c₂ e := by
    simp_rw [maxQXorsatCost_eq_sum, Finset.mul_sum]; exact Finset.sum_comm
  have hpart1 : ∑ e ∈ E₁, c₁ e =
    (∑ e ∈ E₁ \ E₂, c₁ e) + (∑ e ∈ Good, c₁ e) + (∑ e ∈ Bad, c₁ e) := by
    have h1 : E₁ = (E₁ \ E₂) ∪ Shared := (Finset.sdiff_union_inter E₁ E₂).symm
    have hdisj1 : Disjoint (E₁ \ E₂) Shared := Finset.disjoint_sdiff_inter E₁ E₂
    have h2 : ∑ e ∈ Shared, c₁ e = (∑ e ∈ Bad, c₁ e) + (∑ e ∈ Good, c₁ e) :=
      (Finset.sum_filter_add_sum_filter_not Shared _ c₁).symm
    conv_lhs => rw [h1]
    rw [Finset.sum_union hdisj1, h2]; ring
  have hpart2 : ∑ e ∈ E₂, c₂ e =
    (∑ e ∈ E₂ \ E₁, c₂ e) + (∑ e ∈ Good, c₂ e) + (∑ e ∈ Bad, c₂ e) := by
    have h1 : E₂ = (E₂ \ E₁) ∪ Shared := by
      dsimp only [Shared]
      rw [Finset.inter_comm]
      exact (Finset.sdiff_union_inter E₂ E₁).symm
    have hdisj1 : Disjoint (E₂ \ E₁) Shared := by
      dsimp only [Shared]
      rw [Finset.inter_comm]
      exact Finset.disjoint_sdiff_inter E₂ E₁
    have h2 : ∑ e ∈ Shared, c₂ e = (∑ e ∈ Bad, c₂ e) + (∑ e ∈ Good, c₂ e) :=
      (Finset.sum_filter_add_sum_filter_not Shared _ c₂).symm
    conv_lhs => rw [h1]
    rw [Finset.sum_union hdisj1, h2]; ring
  have hgood_sum : ∑ e ∈ Good, c₁ e = ∑ e ∈ Good, c₂ e := Finset.sum_congr rfl hgood_eq
  rw [hS1, hS2, hpart1, hpart2, hgood_sum]
  have hdiff : ((∑ e ∈ E₁ \ E₂, c₁ e) + (∑ e ∈ Good, c₂ e) + (∑ e ∈ Bad, c₁ e)) -
      ((∑ e ∈ E₂ \ E₁, c₂ e) + (∑ e ∈ Good, c₂ e) + (∑ e ∈ Bad, c₂ e)) =
      (∑ e ∈ E₁ \ E₂, c₁ e) - (∑ e ∈ E₂ \ E₁, c₂ e) + ∑ e ∈ Bad, (c₁ e - c₂ e) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hdiff]
  have hb1 : |∑ e ∈ E₁ \ E₂, c₁ e| ≤ ((E₁ \ E₂).card : ℝ) := by
    have hnn : 0 ≤ ∑ e ∈ E₁ \ E₂, c₁ e := Finset.sum_nonneg fun e _ ↦ (hclause_bounds G₁ e).1
    rw [abs_of_nonneg hnn]
    calc ∑ e ∈ E₁ \ E₂, c₁ e ≤ ∑ _e ∈ E₁ \ E₂, (1 : ℝ) :=
          Finset.sum_le_sum fun e _ ↦ (hclause_bounds G₁ e).2
      _ = ((E₁ \ E₂).card : ℝ) := by simp
  have hb2 : |∑ e ∈ E₂ \ E₁, c₂ e| ≤ ((E₂ \ E₁).card : ℝ) := by
    have hnn : 0 ≤ ∑ e ∈ E₂ \ E₁, c₂ e := Finset.sum_nonneg fun e _ ↦ (hclause_bounds G₂ e).1
    rw [abs_of_nonneg hnn]
    calc ∑ e ∈ E₂ \ E₁, c₂ e ≤ ∑ _e ∈ E₂ \ E₁, (1 : ℝ) :=
          Finset.sum_le_sum fun e _ ↦ (hclause_bounds G₂ e).2
      _ = ((E₂ \ E₁).card : ℝ) := by simp
  have hb3 : |∑ e ∈ Bad, (c₁ e - c₂ e)| ≤ (Bad.card : ℝ) := by
    calc |∑ e ∈ Bad, (c₁ e - c₂ e)|
        ≤ ∑ e ∈ Bad, |c₁ e - c₂ e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ Bad, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ by
          rw [abs_le]; constructor <;> linarith [(hclause_bounds G₁ e).1, (hclause_bounds G₁ e).2,
            (hclause_bounds G₂ e).1, (hclause_bounds G₂ e).2]
      _ = (Bad.card : ℝ) := by simp
  calc |(∑ e ∈ E₁ \ E₂, c₁ e) - (∑ e ∈ E₂ \ E₁, c₂ e) + ∑ e ∈ Bad, (c₁ e - c₂ e)|
      ≤ |(∑ e ∈ E₁ \ E₂, c₁ e) - (∑ e ∈ E₂ \ E₁, c₂ e)| + |∑ e ∈ Bad, (c₁ e - c₂ e)| :=
        abs_add_le _ _
    _ ≤ |∑ e ∈ E₁ \ E₂, c₁ e| + |∑ e ∈ E₂ \ E₁, c₂ e| + |∑ e ∈ Bad, (c₁ e - c₂ e)| :=
        add_le_add (abs_sub _ _) le_rfl
    _ ≤ ((E₁ \ E₂).card : ℝ) + ((E₂ \ E₁).card : ℝ) + (Bad.card : ℝ) := by linarith

/-- 1-local excess-degree trimming of a signed hypergraph: retains only edges all of whose
endpoints have degree at most `D`. -/
def localTrimG {n q : ℕ} (D : ℕ) (G : SignedHypergraph n q) : SignedHypergraph n q where
  graph :=
    { edges := G.graph.edges.filter (fun e ↦ ∀ v ∈ e, vertexDegree G.graph v ≤ D)
      edge_card := fun e he ↦ G.graph.edge_card e (Finset.mem_filter.mp he).1 }
  weights := fun e ↦ by
    classical
    exact if e ∈ G.graph.edges ∧ ∀ v ∈ e, vertexDegree G.graph v ≤ D then G.weights e else false
  weights_off_edges := fun e he ↦ by
    classical
    simp only [Finset.mem_filter] at he
    simp [he]

/-- Wrapping any algorithm `A` with 1-local excess-degree trimming at threshold `D`. -/
def localTrimWrap {n q : ℕ} (D : ℕ) (A : SignedHypergraph n q → PMF (SpinString n))
    (G : SignedHypergraph n q) : PMF (SpinString n) :=
  A (localTrimG D G)

/-- `localTrimWrap D A` agrees identically with `A` on every `D`-regular hypergraph. -/
theorem localTrimWrap_eq_on_regular {n q D : ℕ}
    (A : SignedHypergraph n q → PMF (SpinString n)) {G : SignedHypergraph n q}
    (hreg : IsDRegular G.graph D) : localTrimWrap D A G = A G := by
  have htrim : localTrimG D G = G := by
    ext e
    · simp only [localTrimG, Finset.mem_filter]
      constructor
      · exact fun h ↦ h.1
      · intro he; exact ⟨he, fun v _ ↦ by rw [(isDRegular_iff G.graph D).mp hreg v]⟩
    · classical
      simp only [localTrimG]
      by_cases he : e ∈ G.graph.edges
      · have _hcond : e ∈ G.graph.edges ∧ ∀ v ∈ e, vertexDegree G.graph v ≤ D :=
          ⟨he, fun v _ ↦ by rw [(isDRegular_iff G.graph D).mp hreg v]⟩
        split_ifs; rfl
      · simp [he, G.weights_off_edges e he]
  rw [localTrimWrap, htrim]

/-- `localTrimWrap D A` preserves vertex-relabeling invariance. -/
theorem localTrimWrap_isIsoInvariant {n q D : ℕ}
    (A : SignedHypergraph n q → PMF (SpinString n)) (hiso : IsIsoInvariant A) :
    IsIsoInvariant (localTrimWrap D A) := by
  rw [isIsoInvariant_iff] at hiso ⊢
  intro σ G
  have hcomm : localTrimG D (G.permute σ) = (localTrimG D G).permute σ := by
    classical
    ext e
    · simp only [localTrimG, SignedHypergraph.permute_graph, Finset.mem_filter,
        mem_permuteHypergraph_edges_iff]
      constructor
      · rintro ⟨he, hdeg⟩
        refine ⟨he, fun w hw ↦ ?_⟩
        rcases Finset.mem_map.mp hw with ⟨u, hue, rfl⟩
        simpa [vertexDegree_permuteHypergraph] using hdeg u hue
      · rintro ⟨he, hdeg⟩
        refine ⟨he, fun u hue ↦ ?_⟩
        rw [vertexDegree_permuteHypergraph]
        exact hdeg (σ.symm u) (Finset.mem_map.mpr ⟨u, hue, rfl⟩)
    · simp only [localTrimG, SignedHypergraph.permute_weights, SignedHypergraph.permute_graph,
        mem_permuteHypergraph_edges_iff]
      have hiff : (e.map σ.symm.toEmbedding ∈ G.graph.edges ∧
          ∀ v ∈ e, vertexDegree (permuteHypergraph σ G.graph) v ≤ D) ↔
          (e.map σ.symm.toEmbedding ∈ G.graph.edges ∧
          ∀ w ∈ e.map σ.symm.toEmbedding, vertexDegree G.graph w ≤ D) := by
        refine and_congr_right fun _ ↦ ?_
        constructor
        · intro h w hw
          rcases Finset.mem_map.mp hw with ⟨u, hue, rfl⟩
          simpa [vertexDegree_permuteHypergraph] using h u hue
        · intro h u hue
          rw [vertexDegree_permuteHypergraph]
          exact h (σ.symm u) (Finset.mem_map.mpr ⟨u, hue, rfl⟩)
      exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  simp only [localTrimWrap, hcomm, hiso σ (localTrimG D G)]

/-- Expected number of edges removed by `localTrimG (excessThreshold lam)` on `G^q_{ER}(n, p)`
is at most `25 * n * λ^{-(log λ)/6}` (corollary of `EdgeRemoval.expect_er_excessIncident_le`),
valid for any sign assignment on `indicatorToHypergraph x`. -/
theorem localTrimG_er_removed_le {n q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n)
    (p : ℝ≥0) (hp : p ≤ 1) {lam : ℝ} (hlam : 1 ≤ lam)
    (hmean : ((n - 1).choose (q - 1) : ℝ) * (p : ℝ) ≤ lam)
    (signOf : (QEdge n q → Bool) → SignedHypergraph n q)
    (hgraph : ∀ x, (signOf x).graph = indicatorToHypergraph x) :
    let μ := pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)
    ∑ x : QEdge n q → Bool, (μ x).toReal *
      (((indicatorToHypergraph x).edges \
        (localTrimG (excessThreshold lam) (signOf x)).graph.edges).card : ℝ) ≤
      25 * (n : ℝ) * lam ^ (-(Real.log lam / 6)) := by
  classical
  intro μ
  have hpt : ∀ G : SignedHypergraph n q,
      ((G.graph.edges \ (localTrimG (excessThreshold lam) G).graph.edges).card : ℝ) ≤
        ∑ v : Fin n,
          if excessThreshold lam < vertexDegree G.graph v then (vertexDegree G.graph v : ℝ)
          else 0 := by
    intro G
    have hsub : G.graph.edges \ (localTrimG (excessThreshold lam) G).graph.edges ⊆
        (Finset.univ.filter (fun v : Fin n ↦ excessThreshold lam < vertexDegree G.graph v)).biUnion
          (fun v ↦ G.graph.edges.filter (v ∈ ·)) := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heH, hnot⟩
      simp only [localTrimG, Finset.mem_filter] at hnot
      push Not at hnot
      obtain ⟨v, hve, hgt⟩ := hnot heH
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨heH, hve⟩⟩
    have hnat :
        (G.graph.edges \ (localTrimG (excessThreshold lam) G).graph.edges).card ≤
          ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ excessThreshold lam < vertexDegree G.graph v),
            vertexDegree G.graph v := by
      calc (G.graph.edges \ (localTrimG (excessThreshold lam) G).graph.edges).card
          ≤ ((Finset.univ.filter
              (fun v : Fin n ↦ excessThreshold lam < vertexDegree G.graph v)).biUnion
              (fun v ↦ G.graph.edges.filter (v ∈ ·))).card := Finset.card_le_card hsub
        _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ excessThreshold lam < vertexDegree G.graph v),
              (G.graph.edges.filter (v ∈ ·)).card := Finset.card_biUnion_le
        _ = ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ excessThreshold lam < vertexDegree G.graph v),
              vertexDegree G.graph v :=
                Finset.sum_congr rfl fun v _ ↦ (vertexDegree_eq_card_filter G.graph v).symm
    have hR :
        ((G.graph.edges \ (localTrimG (excessThreshold lam) G).graph.edges).card : ℝ) ≤
        ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ excessThreshold lam < vertexDegree G.graph v),
          (vertexDegree G.graph v : ℝ) := by exact_mod_cast hnat
    simpa [Finset.sum_filter] using hR
  calc ∑ x, (μ x).toReal * _
      ≤ ∑ x, (μ x).toReal * ∑ v : Fin n,
          if excessThreshold lam < vertexDegree (indicatorToHypergraph x) v then
            (vertexDegree (indicatorToHypergraph x) v : ℝ) else 0 :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (by simpa [hgraph x] using hpt (signOf x)) ENNReal.toReal_nonneg
    _ = ∑ v : Fin n, ∑ x, (μ x).toReal *
          (if excessThreshold lam < vertexDegree (indicatorToHypergraph x) v then
            (vertexDegree (indicatorToHypergraph x) v : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ _v : Fin n, (25 * lam ^ (-(Real.log lam / 6))) :=
        Finset.sum_le_sum fun v _ ↦ expect_er_excessIncident_le hq hqn p hp hlam hmean v
    _ = 25 * (n : ℝ) * lam ^ (-(Real.log lam / 6)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Explicit `D`-regular `q`-uniform hypergraph on `Fin (q * D)` for every `q ≥ 2` and `D ≥ 1`,
constructed via transversal affine lines `{(i, (a + i * b) mod D) | i : Fin q}`. -/
private lemma exists_isDRegular_hypergraph {q D : ℕ} (hq : 2 ≤ q) (hD : 1 ≤ D) :
    ∃ H : UniformHypergraph q (Fin (q * D)), IsDRegular H D := by
  classical
  have hD0 : 0 < D := by omega
  let ePair : Fin D → Fin D → Finset (Fin (q * D)) := fun a b ↦
    Finset.univ.image fun i : Fin q ↦
      finProdFinEquiv (i, ⟨(a.1 + i.1 * b.1) % D, Nat.mod_lt _ hD0⟩)
  have heCard : ∀ a b, (ePair a b).card = q := by
    intro a b
    rw [Finset.card_image_of_injective]
    · simp
    · intro i₁ i₂ h
      have h' := finProdFinEquiv.injective h
      exact congrArg Prod.fst h'
  have heInj : ∀ a₁ b₁ a₂ b₂, ePair a₁ b₁ = ePair a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ heq
    have hmem0 : finProdFinEquiv (⟨0, by omega⟩, a₁) ∈ ePair a₂ b₂ := by
      rw [← heq]
      refine Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      congr 1; exact Prod.ext rfl (Fin.ext (by simp [Nat.mod_eq_of_lt a₁.2]))
    rcases Finset.mem_image.mp hmem0 with ⟨i₀, _, hi₀⟩
    have hp0 := finProdFinEquiv.injective hi₀
    have hi0_val : i₀.1 = 0 := congrArg (fun x : Fin q ↦ x.1) (congrArg Prod.fst hp0)
    have ha : a₁ = a₂ := by
      have hy := congrArg (fun x : Fin D ↦ x.1) (congrArg Prod.snd hp0)
      simp only [hi0_val, zero_mul, add_zero, Nat.mod_eq_of_lt a₂.2] at hy
      exact Fin.ext hy.symm
    subst ha
    have hmem1 : finProdFinEquiv
        (⟨1, by omega⟩, ⟨(a₁.1 + b₁.1) % D, Nat.mod_lt _ hD0⟩) ∈ ePair a₁ b₂ := by
      rw [← heq]
      refine Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
      simp
    rcases Finset.mem_image.mp hmem1 with ⟨i₁, _, hi₁⟩
    have hp1 := finProdFinEquiv.injective hi₁
    have hi1_val : i₁.1 = 1 := congrArg (fun x : Fin q ↦ x.1) (congrArg Prod.fst hp1)
    have hb_mod : (a₁.1 + b₂.1) % D = (a₁.1 + b₁.1) % D := by
      have hy := congrArg (fun x : Fin D ↦ x.1) (congrArg Prod.snd hp1)
      simpa [hi1_val] using hy
    have hb : b₁ = b₂ := by
      have ha1 := a₁.2; have hb1 := b₁.2; have hb2 := b₂.2
      have hm1 : (a₁.1 + b₁.1) % D = if a₁.1 + b₁.1 < D then a₁.1 + b₁.1 else a₁.1 + b₁.1 - D := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hm2 : (a₁.1 + b₂.1) % D = if a₁.1 + b₂.1 < D then a₁.1 + b₂.1 else a₁.1 + b₂.1 - D := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2] at hb_mod
      apply Fin.ext
      split_ifs at hb_mod <;> omega
    exact ⟨rfl, hb⟩
  let H : UniformHypergraph q (Fin (q * D)) :=
    { edges := (Finset.univ : Finset (Fin D × Fin D)).image fun p ↦ ePair p.1 p.2
      edge_card := fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, _, rfl⟩
        exact heCard a b }
  refine ⟨H, ?_⟩
  rw [isDRegular_iff]
  intro v
  rw [vertexDegree_eq_card_filter]
  set iy := finProdFinEquiv.symm v
  have hv_eq : v = finProdFinEquiv iy := (finProdFinEquiv.apply_symm_apply v).symm
  let aOf : Fin D → Fin D := fun b ↦
    ⟨(iy.2.1 + D - (iy.1.1 * b.1) % D) % D, Nat.mod_lt _ hD0⟩
  have haOf_spec : ∀ b : Fin D, ((aOf b).1 + iy.1.1 * b.1) % D = iy.2.1 := by
    intro b
    have hr : (iy.1.1 * b.1) % D < D := Nat.mod_lt _ hD0
    calc ((aOf b).1 + iy.1.1 * b.1) % D
        = ((iy.2.1 + D - (iy.1.1 * b.1) % D) % D + (iy.1.1 * b.1) % D) % D := by
          rw [Nat.add_mod, Nat.mod_mod]
      _ = (iy.2.1 + D - (iy.1.1 * b.1) % D + (iy.1.1 * b.1) % D) % D := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (iy.2.1 + D) % D := by rw [Nat.sub_add_cancel (by omega)]
      _ = iy.2.1 % D := Nat.add_mod_right _ _
      _ = iy.2.1 := Nat.mod_eq_of_lt iy.2.2
  have hbij : (H.edges.filter (v ∈ ·)).card = (Finset.univ : Finset (Fin D)).card := by
    symm
    refine Finset.card_bij (fun b _ ↦ ePair (aOf b) b) (fun b _ ↦ ?_) ?_ ?_
    · refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(aOf b, b), Finset.mem_univ _, rfl⟩, ?_⟩
      rw [hv_eq]
      refine Finset.mem_image.mpr ⟨iy.1, Finset.mem_univ _, ?_⟩
      congr 1; exact Prod.ext rfl (Fin.ext (haOf_spec b))
    · intro b₁ _ b₂ _ heq
      exact (heInj _ _ _ _ heq).2
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heH, hve⟩
      rcases Finset.mem_image.mp heH with ⟨⟨a, b⟩, _, rfl⟩
      rw [hv_eq] at hve
      rcases Finset.mem_image.mp hve with ⟨i', _, hi'⟩
      have hp := finProdFinEquiv.injective hi'
      have hi'_eq : i' = iy.1 := congrArg Prod.fst hp
      have hmod : (a.1 + iy.1.1 * b.1) % D = iy.2.1 := by
        have hy := congrArg (fun x : Fin D ↦ x.1) (congrArg Prod.snd hp)
        simpa [hi'_eq] using hy
      have ha_eq : a = aOf b := by
        set r := (iy.1.1 * b.1) % D
        have hr : r < D := Nat.mod_lt _ hD0
        have ha_lt := a.2; have hy_lt := iy.2.2
        have h1 : (a.1 + r) % D = iy.2.1 := by
          rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hm1 : (a.1 + r) % D = if a.1 + r < D then a.1 + r else a.1 + r - D := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hm2 : (iy.2.1 + D - r) % D =
            if iy.2.1 + D - r < D then iy.2.1 + D - r else iy.2.1 + D - r - D := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hm1] at h1
        apply Fin.ext
        change a.1 = (iy.2.1 + D - r) % D
        rw [hm2]
        split_ifs at h1 ⊢ <;> omega
      exact ⟨b, Finset.mem_univ _, by rw [← ha_eq]⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- **Literal negation of `main.tex:489` (`"both graphs are p-locally the same"`)**:
whenever `2 ≤ q ≤ n`, `0 < p ≤ 1/2`, and mean degree `λ = (n - 1).choose (q - 1) * p > 144`, it
is false that the expected fraction of degree-`D` vertices in `G^q_{ER}(n, p)` equals the fraction
of degree-`D` vertices in every `D`-regular `q`-uniform hypergraph. -/
theorem not_p_locally_same {n q : ℕ} (hq : 2 ≤ q) (hqn : q ≤ n)
    (p : ℝ≥0) (hp0 : 0 < p) (hp_half : (p : ℝ) ≤ 1 / 2)
    (hlam : 144 < ((n - 1).choose (q - 1) : ℝ) * (p : ℝ)) :
    let μ := pi (fun _ : QEdge n q ↦
      bernoulliPMF p (by exact_mod_cast (by linarith : (p : ℝ) ≤ 1)))
    ¬ (∀ (D : ℕ) (H : UniformHypergraph q (Fin n)), IsDRegular H D →
        ∑ x : QEdge n q → Bool, (μ x).toReal *
          (((Finset.univ.filter (fun v : Fin n ↦
            vertexDegree (indicatorToHypergraph x) v = D)).card : ℝ) / (n : ℝ)) =
        ((Finset.univ.filter (fun v : Fin n ↦ vertexDegree H v = D)).card : ℝ) / (n : ℝ)) := by
  intro μ hsame
  let D := (n - 1).choose (q - 1)
  have hreg := isDRegular_completeUniformHypergraph (n := n) (q := q) (by omega) hqn
  obtain ⟨hreg1, her⟩ := refute_p_locally_same hq hqn p hp0 hp_half D
  have heq := hsame D (completeUniformHypergraph n q) hreg
  rw [hreg1 _ hreg] at heq
  rw [heq] at her
  have hsqrt : (12 : ℝ) < Real.sqrt (((n - 1).choose (q - 1) : ℝ) * (p : ℝ)) := by
    have hsq : (12 : ℝ) ^ 2 < ((n - 1).choose (q - 1) : ℝ) * (p : ℝ) := by linarith
    calc (12 : ℝ) = Real.sqrt ((12 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (((n - 1).choose (q - 1) : ℝ) * (p : ℝ)) := Real.sqrt_lt_sqrt (by norm_num) hsq
  have hlt : (12 : ℝ) / Real.sqrt (((n - 1).choose (q - 1) : ℝ) * (p : ℝ)) < 1 :=
    (div_lt_one (by linarith)).mpr hsqrt
  linarith

/-- **Literal negation of `main.tex:375-380` (`o_λ(1/√λ)` edge-modification claim)**:
for every uniformity `q ≥ 2` and every constant `C : ℝ`, it is false that every trimmed hypergraph
`H₀` (`|E(H₀)| ≤ m`) can be completed to an `(excessThreshold lam)`-regular hypergraph `H`
(`lam = q * m / n ≥ 1`) by adding at most `C * m / √lam` edges. -/
theorem not_sub_inv_sqrt_edge_modification {q : ℕ} (hq : 2 ≤ q) (C : ℝ) :
    ¬ (∀ (n m : ℕ), 1 ≤ n → ∀ (H₀ H : UniformHypergraph q (Fin n)),
        let lam : ℝ := (q : ℝ) * (m : ℝ) / (n : ℝ)
        1 ≤ lam → H₀.edges.card ≤ m → H₀.edges ⊆ H.edges → IsDRegular H (excessThreshold lam) →
        ((H.edges \ H₀.edges).card : ℝ) ≤ C * (m : ℝ) / Real.sqrt lam) := by
  intro hbound
  let k : ℕ := max 2 (Nat.ceil (Real.exp C) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk_gt : Real.exp C < (k : ℝ) := by
    have h1 : Real.exp C ≤ (Nat.ceil (Real.exp C) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (Real.exp C) + 1 ≤ k := le_max_right _ _
    have h2R : (Nat.ceil (Real.exp C) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h2
    linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog : C < Real.log (k : ℝ) := by
    rw [← Real.log_exp C]
    exact Real.log_lt_log (Real.exp_pos C) hk_gt
  let D : ℕ := excessThreshold (k : ℝ)
  have hD1 : 1 ≤ D := by
    have hle := le_excessThreshold (k : ℝ)
    have hnn : 0 ≤ Real.sqrt (k : ℝ) * Real.log (k : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hk1)
    have hDR : (1 : ℝ) ≤ (D : ℝ) := by linarith
    exact_mod_cast hDR
  obtain ⟨H, hHreg⟩ := exists_isDRegular_hypergraph hq hD1
  let n : ℕ := q * D
  let m : ℕ := k * D
  have hn1 : 1 ≤ n := Nat.mul_pos (by omega) hD1
  have hlam_eq : (q : ℝ) * (m : ℝ) / (n : ℝ) = (k : ℝ) := by
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [n, m, Nat.cast_mul]
    field_simp [hqne, hDne]
  let H₀ : UniformHypergraph q (Fin n) := { edges := ∅, edge_card := by simp }
  have hup := hbound n m hn1 H₀ H (by rw [hlam_eq]; exact hk1) (by simp [H₀])
    (by simp [H₀]) (by rw [hlam_eq]; exact hHreg)
  have hlo := (refute_sub_inv_sqrt_edge_modification (n := n) (q := q) hq hn1).2
    m H₀ H (by rw [hlam_eq]; exact hk1) (by simp [H₀])
    (by simp [H₀]) (by rw [hlam_eq]; exact hHreg)
  rw [hlam_eq] at hup hlo
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hD1)
  have hsq_pos : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hstrict : C * (m : ℝ) / Real.sqrt (k : ℝ) < (m : ℝ) * Real.log (k : ℝ) / Real.sqrt (k : ℝ)
    := by
    apply div_lt_div_of_pos_right _ hsq_pos
    nlinarith
  linarith
end

end Papers.arxiv_2404_06087
