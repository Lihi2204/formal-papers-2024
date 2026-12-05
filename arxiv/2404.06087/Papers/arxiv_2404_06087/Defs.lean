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

public import CslibFrontier.Probability.Product
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.InformationTheory.Hamming
public import PaperLib.Combinatorics.Hypergraph.Defs
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for arXiv:2404.06087

Canonical definitions and basic structural identities for Mark Goh,
*The Overlap Gap Property limits limit swapping in the QAOA* (`arXiv:2404.06087`,
`main.tex`), Section 2 (Random hypergraphs, spin glass
Hamiltonians, Max-`q`-XORSAT, Overlap Gap Property, `p`-neighbourhoods, hypertrees,
`(p, ε)`-locally treelike hypergraphs, and `p`-local algorithms) and Section 4 conjectures.

## Main definitions

- `SpinString`, `spinSign`, `skHamiltonian`, `qSpinHamiltonian`, `maxQXorsatCost`,
  `maxQXorsatFraction`: spin assignments `{-1, +1}^n`, mean-field spin-glass Hamiltonians
  (`main.tex:132,136`), and Max-`q`-XORSAT cost function (`main.tex:162`).
- `normalizedOverlap`, `IsEpsOptimal`, `HasOverlapGap`, `HasHammingGap`: Overlap Gap Property
  (`main.tex:187-202`).
- `vertexDegree`, `IsDRegular`, `hypergraphDist`, `pBallVerts`, `pBallInducedEdges`,
  `IsSubHypertree`, `IsTreelikeAt`, `IsLocallyTreelike`: hypergraph neighbourhoods and local
  treelikeness (`main.tex:122-126, 210-221`).
- `erdosRenyiHypergraphPMF`, `erdosRenyiMultiPMF`, `configModelPMF`: random `q`-uniform
  Erdős–Rényi hypergraphs and Bollobás configuration model (`main.tex:122-126`).
- `SignedHypergraph`, `IsPLocal`, `IsIsoInvariant`: `p`-local randomized algorithms
  (`main.tex:223-229`).
- `MonotonicityOfOGPConjecture`: finite-graph OGP edge-monotonicity conjecture
  (`main.tex:500-502, 581-583`).

## Main results

- `maxQXorsatCost_eq_card_satisfied`, `maxQXorsatCost_eq_edges_card_iff`,
  `maxCut_eq_maxQXorsat`: clause-counting and Max-Cut specialization (`main.tex:164-166`).
- `hammingDist_div_eq_half_abs_one_sub_overlap`: exact relation
  `H_{1,2} / n = |1 - R_{1,2}| / 2` (`main.tex:200`).
- `IsDRegular.handshaking`: `n * d = q * |E|` (`main.tex:126`).
- `regular_hypertree_edge_ball_card`: exact vertex count `q * ∑_{r=0}^p ((q-1)D)^r`
  (`main.tex:290`).
-/

public section

namespace Papers.arxiv_2404_06087

open Finset TauCeti Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### Spin strings and spin-glass Hamiltonians (Section 2.2) -/

/-- A binary spin string `z ∈ {-1, +1}^n`, encoded canonically as `Fin n → Bool` (matching
`Cslib.Quantum.Qubits n`) where `true` represents `+1` and `false` represents `-1`. -/
abbrev SpinString (n : ℕ) := Fin n → Bool

/-- Spin value `±1` associated to a Boolean bit (`true ↦ +1`, `false ↦ -1`). -/
@[expose]
def spinSign (b : Bool) : ℝ := if b then 1 else -1

/-- `spinSign true = 1`. -/
@[simp]
theorem spinSign_true : spinSign true = 1 := rfl

/-- `spinSign false = -1`. -/
@[simp]
theorem spinSign_false : spinSign false = -1 := rfl

/-- Every spin has square `1`. -/
@[simp]
theorem spinSign_sq (b : Bool) : spinSign b ^ 2 = 1 := by
  cases b <;> norm_num

/-- Every spin satisfies `spinSign b * spinSign b = 1`. -/
@[simp]
theorem spinSign_mul_self (b : Bool) : spinSign b * spinSign b = 1 := by
  cases b <;> norm_num

/-- Every spin has absolute value `1`. -/
@[simp]
theorem abs_spinSign (b : Bool) : |spinSign b| = 1 := by
  cases b <;> norm_num

/-- The product of two spins equals `1 - 2 * 1_{b₁ ≠ b₂}`. -/
theorem spinSign_mul_eq_one_sub_two_ite (b₁ b₂ : Bool) :
    spinSign b₁ * spinSign b₂ = 1 - 2 * (if b₁ ≠ b₂ then (1 : ℝ) else 0) := by
  cases b₁ <;> cases b₂ <;> norm_num

/-- Product of spins along a hyperedge `e`, i.e. `∏_{v ∈ e} z_v`. -/
def clauseParity {n : ℕ} (e : Finset (Fin n)) (z : SpinString n) : ℝ :=
  ∏ v ∈ e, spinSign (z v)

/-- Product formula for `clauseParity`. -/
theorem clauseParity_eq_prod {n : ℕ} (e : Finset (Fin n)) (z : SpinString n) :
    clauseParity e z = ∏ v ∈ e, spinSign (z v) := by rfl

/-- `clauseParity` is invariant under relabeling vertices by a permutation `σ`. -/
theorem clauseParity_map_permute {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Finset (Fin n))
    (z : SpinString n) :
    clauseParity (e.map σ.toEmbedding) (fun v ↦ z (σ.symm v)) = clauseParity e z := by
  simp [clauseParity]

/-- The clause parity is always `±1`, so its square is `1`. -/
@[simp]
theorem clauseParity_sq {n : ℕ} (e : Finset (Fin n)) (z : SpinString n) :
    clauseParity e z ^ 2 = 1 := by
  rw [clauseParity, ← Finset.prod_pow]
  simp

/-- The clause parity has absolute value `1`. -/
@[simp]
theorem abs_clauseParity {n : ℕ} (e : Finset (Fin n)) (z : SpinString n) :
    |clauseParity e z| = 1 := by
  rw [clauseParity, Finset.abs_prod]
  simp

/-- Clause parity takes values in `{-1, +1}`. -/
theorem clauseParity_eq_one_or_neg_one {n : ℕ} (e : Finset (Fin n)) (z : SpinString n) :
    clauseParity e z = 1 ∨ clauseParity e z = -1 :=
  sq_eq_one_iff.mp (clauseParity_sq e z)

/-- The Sherrington–Kirkpatrick (SK) Hamiltonian (`main.tex:132`):
`H_{SK}(z) = (1 / √n) * ∑_{j < k} J_{j,k} z_j z_k`. -/
noncomputable def skHamiltonian {n : ℕ} (J : Fin n → Fin n → ℝ) (z : SpinString n) : ℝ :=
  (1 / Real.sqrt n) *
    ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (j < ·), J j k * spinSign (z j) * spinSign (z k)

/-- The pure `q`-spin glass Hamiltonian (`main.tex:136`):
`H_q(z) = √(q! / (2 n^{q-1})) * ∑_{|e| = q} J_e ∏_{v ∈ e} z_v`. -/
noncomputable def qSpinHamiltonian {n : ℕ} (q : ℕ) (J : Finset (Fin n) → ℝ)
    (z : SpinString n) : ℝ :=
  Real.sqrt ((Nat.factorial q : ℝ) / (2 * (n : ℝ) ^ (q - 1))) *
    ∑ e ∈ Finset.univ.powersetCard q, J e * clauseParity e z

/-- The Max-`q`-XORSAT cost function on a `q`-uniform hypergraph `H` with edge signs
`J : Finset (Fin n) → Bool` (`main.tex:162`):
`H^q_{XOR}(z) = ∑_{e ∈ E(H)} (1/2) (1 + J_e ∏_{v ∈ e} z_v)`. -/
noncomputable def maxQXorsatCost {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (J : Finset (Fin n) → Bool) (z : SpinString n) : ℝ :=
  ∑ e ∈ H.edges, (1 + spinSign (J e) * clauseParity e z) / 2

/-- Sum formula for `maxQXorsatCost`. -/
theorem maxQXorsatCost_eq_sum {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (J : Finset (Fin n) → Bool) (z : SpinString n) :
    maxQXorsatCost H J z = ∑ e ∈ H.edges, (1 + spinSign (J e) * clauseParity e z) / 2 := by rfl

/-- Normalized fraction of satisfied clauses `H^q_{XOR}(z) / |E|` (`main.tex:177`). -/
noncomputable def maxQXorsatFraction {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (J : Finset (Fin n) → Bool) (z : SpinString n) : ℝ :=
  maxQXorsatCost H J z / (H.edges.card : ℝ)

/-- A hyperedge clause `e` with sign `J e` is satisfied by `z` iff `∏_{v ∈ e} z_v = J_e`. -/
def clauseSatisfied {n : ℕ} (J : Finset (Fin n) → Bool) (e : Finset (Fin n))
    (z : SpinString n) : Prop :=
  clauseParity e z = spinSign (J e)

/-- Decidability of `clauseSatisfied` via parity of `false` spins in `e`. -/
theorem clauseSatisfied_iff_even_false {n : ℕ} (J : Finset (Fin n) → Bool)
    (e : Finset (Fin n)) (z : SpinString n) :
    clauseSatisfied J e z ↔
      (1 + spinSign (J e) * clauseParity e z) / 2 = 1 := by
  rw [clauseSatisfied]
  rcases clauseParity_eq_one_or_neg_one e z with h | h <;> cases hJ : J e <;> simp [h] <;> norm_num

/-- Each clause summand in `maxQXorsatCost` equals `1` if satisfied and `0` otherwise. -/
theorem clause_term_eq_ite {n : ℕ} (J : Finset (Fin n) → Bool)
    (e : Finset (Fin n)) (z : SpinString n) [Decidable (clauseSatisfied J e z)] :
    (1 + spinSign (J e) * clauseParity e z) / 2 =
      if clauseSatisfied J e z then 1 else 0 := by
  split_ifs with hs
  · exact (clauseSatisfied_iff_even_false J e z).mp hs
  · rw [clauseSatisfied] at hs
    rcases clauseParity_eq_one_or_neg_one e z with h | h <;> cases hJ : J e <;> simp_all

/-- `maxQXorsatCost` equals the number of satisfied clauses (`main.tex:164`). -/
theorem maxQXorsatCost_eq_card_satisfied {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (J : Finset (Fin n) → Bool) (z : SpinString n)
    [DecidablePred (fun e ↦ clauseSatisfied J e z)] :
    maxQXorsatCost H J z = ((H.edges.filter (fun e ↦ clauseSatisfied J e z)).card : ℝ) := by
  rw [maxQXorsatCost, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [clause_term_eq_ite]
  split_ifs <;> simp

/-- `maxQXorsatCost` is always nonnegative. -/
theorem maxQXorsatCost_nonneg {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (J : Finset (Fin n) → Bool) (z : SpinString n) :
    0 ≤ maxQXorsatCost H J z := by
  classical
  rw [maxQXorsatCost_eq_card_satisfied]
  positivity

/-- `maxQXorsatCost` is bounded above by the number of hyperedges `|E|`. -/
theorem maxQXorsatCost_le_edges_card {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (J : Finset (Fin n) → Bool) (z : SpinString n) :
    maxQXorsatCost H J z ≤ (H.edges.card : ℝ) := by
  classical
  rw [maxQXorsatCost_eq_card_satisfied]
  exact_mod_cast Finset.card_filter_le H.edges _

/-- A spin assignment achieves `maxQXorsatCost H J z = |E|` iff it satisfies every clause
(`main.tex:166`). -/
theorem maxQXorsatCost_eq_edges_card_iff {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (J : Finset (Fin n) → Bool) (z : SpinString n) :
    maxQXorsatCost H J z = (H.edges.card : ℝ) ↔
      ∀ e ∈ H.edges, clauseSatisfied J e z := by
  classical
  rw [maxQXorsatCost_eq_card_satisfied, Nat.cast_inj, Finset.card_filter_eq_iff]

/-- Max-Cut on a simple graph `G` is the `q = 2, J_e = -1` special case of Max-`q`-XORSAT
(`main.tex:164`): a 2-edge `{u, v}` is satisfied iff `z u ≠ z v`. -/
theorem maxCut_clauseSatisfied_iff {n : ℕ} {u v : Fin n} (huv : u ≠ v) (z : SpinString n) :
    clauseSatisfied (fun _ ↦ false) ({u, v} : Finset (Fin n)) z ↔ z u ≠ z v := by
  rw [clauseSatisfied, clauseParity, Finset.prod_pair huv, spinSign_false]
  cases z u <;> cases z v <;> norm_num

/-! ### Overlap Gap Property and Hamming distance (Section 2.3) -/

/-- Normalized overlap `R_{1,2} = (1 / n) ∑_i z¹_i z²_i` (`main.tex:195`). -/
noncomputable def normalizedOverlap {n : ℕ} (z₁ z₂ : SpinString n) : ℝ :=
  (∑ i : Fin n, spinSign (z₁ i) * spinSign (z₂ i)) / (n : ℝ)

/-- Symmetry of normalized overlap. -/
theorem normalizedOverlap_comm {n : ℕ} (z₁ z₂ : SpinString n) :
    normalizedOverlap z₁ z₂ = normalizedOverlap z₂ z₁ := by
  simp only [normalizedOverlap, mul_comm]

/-- Self-overlap equals `1` when `0 < n`. -/
theorem normalizedOverlap_self {n : ℕ} (hn : 0 < n) (z : SpinString n) :
    normalizedOverlap z z = 1 := by
  simp only [normalizedOverlap, spinSign_mul_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact div_self hn'

/-- The normalized overlap always lies in `[-1, 1]`. -/
theorem abs_normalizedOverlap_le_one {n : ℕ} (z₁ z₂ : SpinString n) :
    |normalizedOverlap z₁ z₂| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [normalizedOverlap]
  · rw [normalizedOverlap, abs_div, Nat.abs_cast]
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_one hpos]
    calc |∑ i : Fin n, spinSign (z₁ i) * spinSign (z₂ i)|
        ≤ ∑ i : Fin n, |spinSign (z₁ i) * spinSign (z₂ i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _i : Fin n, (1 : ℝ) := by simp [abs_mul]
      _ = (n : ℝ) := by simp

/-- Exact identity relating normalized Hamming distance and normalized overlap (`main.tex:200`):
`H_{1,2} / n = (1 / 2) |1 - R_{1,2}|` for every `n > 0`. -/
theorem hammingDist_div_eq_half_abs_one_sub_overlap {n : ℕ} (hn : 0 < n)
    (z₁ z₂ : SpinString n) :
    (hammingDist z₁ z₂ : ℝ) / (n : ℝ) = (1 / 2) * |1 - normalizedOverlap z₁ z₂| := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hle : normalizedOverlap z₁ z₂ ≤ 1 := (abs_le.mp (abs_normalizedOverlap_le_one z₁ z₂)).2
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have hsum :
      ∑ i : Fin n, spinSign (z₁ i) * spinSign (z₂ i) =
        (n : ℝ) - 2 * (hammingDist z₁ z₂ : ℝ) := by
    have h1 : ∀ i : Fin n,
        spinSign (z₁ i) * spinSign (z₂ i) = 1 - 2 * (if z₁ i ≠ z₂ i then (1 : ℝ) else 0) :=
      fun i ↦ spinSign_mul_eq_one_sub_two_ite (z₁ i) (z₂ i)
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    congr 2
    rw [hammingDist, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [normalizedOverlap, hsum]
  field_simp
  ring

/-- Maximum value of an objective function `H : SpinString n → ℝ` over all spin assignments. -/
noncomputable def maxObjective {n : ℕ} (H : SpinString n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty H

/-- `H z ≤ maxObjective H` for every spin assignment `z`. -/
theorem le_maxObjective {n : ℕ} (H : SpinString n → ℝ) (z : SpinString n) :
    H z ≤ maxObjective H :=
  Finset.le_sup' H (Finset.mem_univ z)

/-- Some spin assignment attains `maxObjective H`. -/
theorem exists_eq_maxObjective {n : ℕ} (H : SpinString n → ℝ) :
    ∃ z : SpinString n, H z = maxObjective H := by
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty H
  exact ⟨z, hz.symm⟩

/-- A spin assignment `z` is `ε`-optimal for `H` (`main.tex:191`) if
`H z ≥ max_{w} H w - ε`. -/
def IsEpsOptimal {n : ℕ} (H : SpinString n → ℝ) (ε : ℝ) (z : SpinString n) : Prop :=
  maxObjective H - ε ≤ H z

/-- Single-instance Overlap Gap Property with parameters `(ε, μ₁, μ₂)` (`main.tex:187-197`):
every pair of `ε`-optimal spin assignments has `|R_{1,2}| ∈ [0, μ₁] ∪ [μ₂, 1]`. -/
def HasOverlapGap {n : ℕ} (H : SpinString n → ℝ) (ε μ₁ μ₂ : ℝ) : Prop :=
  0 < ε ∧ 0 ≤ μ₁ ∧ μ₁ < μ₂ ∧ μ₂ ≤ 1 ∧
    ∀ z₁ z₂ : SpinString n, IsEpsOptimal H ε z₁ → IsEpsOptimal H ε z₂ →
      |normalizedOverlap z₁ z₂| ≤ μ₁ ∨ μ₂ ≤ |normalizedOverlap z₁ z₂|

/-- Hamming-distance form of the Overlap Gap Property (`main.tex:200-202`):
every pair of `ε`-optimal assignments satisfies `H_{1,2} / n ∈ [0, a] ∪ [b, 1]`. -/
def HasHammingGap {n : ℕ} (H : SpinString n → ℝ) (ε a b : ℝ) : Prop :=
  0 < ε ∧ 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
    ∀ z₁ z₂ : SpinString n, IsEpsOptimal H ε z₁ → IsEpsOptimal H ε z₂ →
      (hammingDist z₁ z₂ : ℝ) / (n : ℝ) ≤ a ∨ b ≤ (hammingDist z₁ z₂ : ℝ) / (n : ℝ)

/-- Every `(ε, μ₁, μ₂)` overlap gap implies a Hamming gap with `a = (1 - μ₂) / 2` and
`b = (1 - μ₁) / 2` on pairs with nonnegative overlap (`main.tex:200`). -/
theorem hamming_gap_of_overlap_gap_nonneg {n : ℕ} (hn : 0 < n) {H : SpinString n → ℝ}
    {ε μ₁ μ₂ : ℝ} (hogp : HasOverlapGap H ε μ₁ μ₂)
    {z₁ z₂ : SpinString n} (h₁ : IsEpsOptimal H ε z₁) (h₂ : IsEpsOptimal H ε z₂)
    (hr : 0 ≤ normalizedOverlap z₁ z₂) :
    (hammingDist z₁ z₂ : ℝ) / (n : ℝ) ≤ (1 - μ₂) / 2 ∨
      (1 - μ₁) / 2 ≤ (hammingDist z₁ z₂ : ℝ) / (n : ℝ) := by
  have hle : normalizedOverlap z₁ z₂ ≤ 1 := (abs_le.mp (abs_normalizedOverlap_le_one z₁ z₂)).2
  rw [hammingDist_div_eq_half_abs_one_sub_overlap hn, abs_of_nonneg (sub_nonneg.mpr hle)]
  rcases hogp.2.2.2.2 z₁ z₂ h₁ h₂ with hlo | hhi
  · rw [abs_of_nonneg hr] at hlo
    right; linarith
  · rw [abs_of_nonneg hr] at hhi
    left; linarith

/-! ### Hypergraph degrees, `p`-neighbourhoods, and hypertrees (Sections 2.1, 2.4) -/

/-- Degree of vertex `v` in a `q`-uniform hypergraph `H`: number of hyperedges containing `v`. -/
def vertexDegree {n q : ℕ} (H : UniformHypergraph q (Fin n)) (v : Fin n) : ℕ :=
  (H.edges.filter (v ∈ ·)).card

/-- Bridge from `vertexDegree` to `Hypergraph.degree` in `PaperLib`. -/
theorem vertexDegree_eq_hypergraph_degree {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (v : Fin n) : vertexDegree H v = H.toHypergraph.degree v := by
  rw [vertexDegree, TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]

/-- Handshaking identity for `UniformHypergraph`: `∑ v, vertexDegree H v = q * |E(H)|`. -/
theorem sum_vertexDegree_eq_q_mul_edges {n q : ℕ} (H : UniformHypergraph q (Fin n)) :
    ∑ v : Fin n, vertexDegree H v = q * H.edges.card := by
  have h1 : ∀ v : Fin n, vertexDegree H v = ∑ e ∈ H.edges, if v ∈ e then 1 else 0 := by
    intro v
    rw [vertexDegree, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  calc ∑ e ∈ H.edges, ∑ v : Fin n, (if v ∈ e then 1 else 0)
      = ∑ e ∈ H.edges, e.card := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ _e ∈ H.edges, q := Finset.sum_congr rfl fun e he ↦ H.edge_card e he
    _ = q * H.edges.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- A `q`-uniform hypergraph `H` is `d`-regular if every vertex has degree `d` (`main.tex:126`). -/
def IsDRegular {n q : ℕ} (H : UniformHypergraph q (Fin n)) (d : ℕ) : Prop :=
  ∀ v : Fin n, vertexDegree H v = d

/-- Handshaking divisibility for a `d`-regular `q`-uniform hypergraph (`main.tex:126`):
`n * d = q * |E(H)|`. -/
theorem IsDRegular.handshaking {n q d : ℕ} {H : UniformHypergraph q (Fin n)}
    (hreg : IsDRegular H d) : n * d = q * H.edges.card := by
  have hsum := sum_vertexDegree_eq_q_mul_edges H
  have hreg' : ∀ v : Fin n, vertexDegree H v = d := hreg
  simp only [hreg', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  exact hsum

/-- Extended hyperedge distance `edist(u, v) ∈ ℕ∞` in the primal graph of `H`, avoiding totalized
`0` distances between disconnected vertices. -/
noncomputable def hypergraphDist {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (u v : Fin n) : ℕ∞ :=
  H.toHypergraph.primalGraph.edist u v

/-- Self-distance is `0`. -/
@[simp]
theorem hypergraphDist_self {n q : ℕ} (H : UniformHypergraph q (Fin n)) (v : Fin n) :
    hypergraphDist H v v = 0 :=
  SimpleGraph.edist_self

/-- Symmetry of hypergraph distance. -/
theorem hypergraphDist_comm {n q : ℕ} (H : UniformHypergraph q (Fin n)) (u v : Fin n) :
    hypergraphDist H u v = hypergraphDist H v u :=
  SimpleGraph.edist_comm

/-- Triangle inequality for hypergraph distance. -/
theorem hypergraphDist_triangle {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (u v w : Fin n) :
    hypergraphDist H u w ≤ hypergraphDist H u v + hypergraphDist H v w :=
  SimpleGraph.edist_triangle

/-- Vertices sharing a hyperedge have distance at most `1`. -/
theorem hypergraphDist_le_one_of_mem_edge {n q : ℕ} {H : UniformHypergraph q (Fin n)}
    {e : Finset (Fin n)} (he : e ∈ H.edges) {u v : Fin n} (hu : u ∈ e) (hv : v ∈ e) :
    hypergraphDist H u v ≤ 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · have hadj : H.toHypergraph.primalGraph.Adj u v := by
      refine ⟨huv, ?_⟩
      exact ⟨(e : Set (Fin n)), (TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet).mpr he,
        hu, hv⟩
    exact SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)

/-- The vertex set of the `p`-neighbourhood `B_G(v, p)` (`main.tex:210-217`, Definition 2.2):
all vertices within hypergraph distance `p` of `v`. -/
noncomputable def pBallVerts {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (v : Fin n) (p : ℕ) : Finset (Fin n) :=
  by classical exact Finset.univ.filter (fun w ↦ hypergraphDist H v w ≤ p)

/-- Membership in `pBallVerts H v p`. -/
theorem mem_pBallVerts_iff {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (v w : Fin n) (p : ℕ) :
    w ∈ pBallVerts H v p ↔ hypergraphDist H v w ≤ p := by
  classical
  simp [pBallVerts]

/-- Every vertex belongs to its own `p`-neighbourhood. -/
@[simp]
theorem self_mem_pBallVerts {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (v : Fin n) (p : ℕ) : v ∈ pBallVerts H v p := by
  rw [mem_pBallVerts_iff, hypergraphDist_self]
  exact bot_le

/-- Monotonicity of `p`-neighbourhood vertex sets in the radius `p`. -/
theorem pBallVerts_mono {n q : ℕ} (H : UniformHypergraph q (Fin n)) (v : Fin n)
    {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) : pBallVerts H v p₁ ⊆ pBallVerts H v p₂ := by
  intro w hw
  rw [mem_pBallVerts_iff] at hw ⊢
  exact hw.trans (Nat.cast_le.mpr hp)

/-- Hyperedges induced on `pBallVerts H v p` (all edges of `H` contained in `B_G(v, p)`). -/
noncomputable def pBallInducedEdges {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (v : Fin n) (p : ℕ) : Finset (Finset (Fin n)) :=
  by classical exact H.edges.filter (fun e ↦ e ⊆ pBallVerts H v p)

/-- Membership in `pBallInducedEdges H v p`. -/
theorem mem_pBallInducedEdges_iff {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (v : Fin n) (p : ℕ) (e : Finset (Fin n)) :
    e ∈ pBallInducedEdges H v p ↔ e ∈ H.edges ∧ e ⊆ pBallVerts H v p := by
  classical
  simp [pBallInducedEdges]

/-- Every edge incident to a vertex at distance `< p` from `v` lies in `pBallInducedEdges H v p`. -/
theorem mem_pBallInducedEdges_of_dist_lt {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (v : Fin n) (p : ℕ) {e : Finset (Fin n)} (he : e ∈ H.edges)
    {u : Fin n} (hu : u ∈ e) (hdist : hypergraphDist H v u < p) :
    e ∈ pBallInducedEdges H v p := by
  rw [mem_pBallInducedEdges_iff]
  refine ⟨he, fun w hw ↦ ?_⟩
  rw [mem_pBallVerts_iff]
  have hstep : hypergraphDist H u w ≤ 1 := hypergraphDist_le_one_of_mem_edge he hu hw
  have hlt : hypergraphDist H v u + 1 ≤ (p : ℕ∞) := by
    cases hd : hypergraphDist H v u with
    | top =>
      rw [hd] at hdist
      exact absurd hdist (not_lt_of_ge le_top)
    | coe d =>
      rw [hd] at hdist
      have hdlt : d < p := Nat.cast_lt.mp hdist
      exact_mod_cast Nat.succ_le_of_lt hdlt
  exact (hypergraphDist_triangle H v u w).trans
    ((add_le_add_right hstep (hypergraphDist H v u)).trans hlt)

/-- The `p`-ball subhypergraph around a vertex subset `L`: union of `p`-balls over `v ∈ L`
(`main.tex:226`). -/
noncomputable def ballUnion {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (L : Finset (Fin n)) (p : ℕ) : UniformHypergraph q (Fin n) where
  edges := L.biUnion (fun v ↦ pBallInducedEdges H v p)
  edge_card := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨v, _, hv⟩ := he
    exact H.edge_card e ((mem_pBallInducedEdges_iff H v p e).mp hv).1

/-- The Levi bipartite incidence graph of a finite subhypergraph `(S, E)` on `S ⊕ E`. -/
def subLeviGraph {n : ℕ} (S : Finset (Fin n)) (E : Finset (Finset (Fin n))) :
    SimpleGraph ({v : Fin n // v ∈ S} ⊕ {e : Finset (Fin n) // e ∈ E}) where
  Adj
    | Sum.inl v, Sum.inr e => v.1 ∈ e.1
    | Sum.inr e, Sum.inl v => v.1 ∈ e.1
    | _, _ => False
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> exact id⟩
  loopless := ⟨fun x ↦ by cases x <;> exact id⟩

/-- A subhypergraph `(S, E)` of `H` is a *hypertree* if its Levi bipartite incidence graph is a
tree (connected and Berge-acyclic). -/
def IsSubHypertree {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (S : Finset (Fin n)) (E : Finset (Finset (Fin n))) : Prop :=
  E ⊆ H.edges ∧ (∀ e ∈ E, e ⊆ S) ∧ (subLeviGraph S E).IsTree

/-- Vertex `v` has a treelike `p`-neighbourhood in `H` if
`(pBallVerts H v p, pBallInducedEdges H v p)` is a hypertree (`main.tex:219-221`). -/
def IsTreelikeAt {n q : ℕ} (H : UniformHypergraph q (Fin n)) (v : Fin n) (p : ℕ) : Prop :=
  IsSubHypertree H (pBallVerts H v p) (pBallInducedEdges H v p)

/-- A hypergraph `H` is `(p, ε)`-locally treelike (`main.tex:219-221`, Definition 2.3) if at least
`(1 - ε) n` vertices have treelike `p`-neighbourhoods. -/
def IsLocallyTreelike {n q : ℕ} (H : UniformHypergraph q (Fin n)) (p : ℕ) (ε : ℝ) : Prop :=
  by classical
    exact (1 - ε) * (n : ℝ) ≤ ((Finset.univ.filter (fun v ↦ IsTreelikeAt H v p)).card : ℝ)

/-- Exact vertex count of a `(D + 1)`-regular `q`-uniform hypertree of depth `p` rooted at a
hyperedge (`main.tex:290`): `q * [(q - 1)^p D^p + ... + (q - 1) D + 1]`. -/
def regularHypertreeEdgeBallCard (q D p : ℕ) : ℕ :=
  q * ∑ r ∈ Finset.range (p + 1), ((q - 1) * D) ^ r

/-- Step recurrence for `regularHypertreeEdgeBallCard`: adding depth `p + 1` adds
`q * ((q - 1) * D)^(p + 1)` new leaf vertices (`main.tex:290`). -/
theorem regularHypertreeEdgeBallCard_succ (q D p : ℕ) :
    regularHypertreeEdgeBallCard q D (p + 1) =
      regularHypertreeEdgeBallCard q D p + q * ((q - 1) * D) ^ (p + 1) := by
  simp only [regularHypertreeEdgeBallCard, Finset.sum_range_succ, mul_add]

/-- Depth-0 edge ball has exactly `q` vertices. -/
@[simp]
theorem regularHypertreeEdgeBallCard_zero (q D : ℕ) :
    regularHypertreeEdgeBallCard q D 0 = q := by
  simp [regularHypertreeEdgeBallCard]

/-- Lower bound `D^p ≤ regularHypertreeEdgeBallCard q D p` for `q ≥ 2` (`main.tex:290`). -/
theorem pow_le_regularHypertreeEdgeBallCard {q D p : ℕ} (hq : 2 ≤ q) :
    D ^ p ≤ regularHypertreeEdgeBallCard q D p := by
  rw [regularHypertreeEdgeBallCard]
  have hmem : p ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.lt_succ_self p)
  have h1 : ((q - 1) * D) ^ p ≤ ∑ r ∈ Finset.range (p + 1), ((q - 1) * D) ^ r :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  have h2 : D ^ p ≤ ((q - 1) * D) ^ p :=
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_left D (by omega)) p
  have h3 : ((q - 1) * D) ^ p ≤ q * ((q - 1) * D) ^ p :=
    Nat.le_mul_of_pos_left _ (by omega)
  exact h2.trans (h3.trans (Nat.mul_le_mul_left q h1))

/-! ### Random hypergraph distributions (Section 2.1) -/

/-- The finite type of all `q`-element subsets of `Fin n`. -/
abbrev QEdge (n q : ℕ) := {e : Finset (Fin n) // e.card = q}

/-- Cardinality of `QEdge n q` is `n.choose q`. -/
theorem card_qEdge (n q : ℕ) : Fintype.card (QEdge n q) = n.choose q := by
  classical
  have heq : (Finset.univ : Finset (QEdge n q)).card =
      (Finset.univ.powersetCard q : Finset (Finset (Fin n))).card := by
    refine Finset.card_bij (fun e _ ↦ e.1) (fun e _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ?_)
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, e.2⟩
    · rw [Finset.mem_powersetCard] at he
      exact ⟨⟨e, he.2⟩, Finset.mem_univ _, rfl⟩
  rw [← Finset.card_univ, heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Convert a Boolean indicator vector on `QEdge n q` into a `UniformHypergraph q (Fin n)`. -/
def indicatorToHypergraph {n q : ℕ} (x : QEdge n q → Bool) : UniformHypergraph q (Fin n) where
  edges := by
    classical
    exact (Finset.univ.filter (fun e : QEdge n q ↦ x e = true)).map
      ⟨Subtype.val, Subtype.val_injective⟩
  edge_card := by
    classical
    intro e he
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at he
    obtain ⟨e', _, rfl⟩ := he
    exact e'.2

/-- Membership of an edge in `indicatorToHypergraph x`. -/
theorem mem_indicatorToHypergraph_iff {n q : ℕ} (x : QEdge n q → Bool)
    (e : QEdge n q) : e.1 ∈ (indicatorToHypergraph x).edges ↔ x e = true := by
  classical
  simp [indicatorToHypergraph]

/-- A Bernoulli `PMF Bool` taking `true` with probability `p ∈ [0, 1]` and `false` with
probability `1 - p`. -/
noncomputable def bernoulliPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞), by
    have hsum :
        (∑ b : Bool, if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) = 1 := by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Value of `bernoulliPMF` on `true`. -/
@[simp]
theorem bernoulliPMF_true (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp true = (p : ℝ≥0∞) := by rfl

/-- Value of `bernoulliPMF` on `false`. -/
@[simp]
theorem bernoulliPMF_false (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp false = ((1 - p : ℝ≥0) : ℝ≥0∞) := by rfl

/-- The Erdős–Rényi–Gilbert `q`-uniform hypergraph distribution `G^q_{ER}(n, p)`
(`main.tex:124`): each `q`-subset of `Fin n` is included independently with probability `p`. -/
noncomputable def erdosRenyiHypergraphPMF (n q : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    PMF (UniformHypergraph q (Fin n)) :=
  (pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)).map indicatorToHypergraph

/-- An ordered `m`-edge `q`-uniform multi-hypergraph on `Fin n` (`main.tex:124, 390`). -/
abbrev MultiUniformHypergraph (n q m : ℕ) := Fin m → QEdge n q

/-- Vertex degree in an `m`-edge multi-hypergraph. -/
def multiVertexDegree {n q m : ℕ} (G : MultiUniformHypergraph n q m) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin m ↦ v ∈ (G i).1)).card

/-- Handshaking identity for `MultiUniformHypergraph`: `∑ v, multiVertexDegree G v = q * m`. -/
theorem sum_multiVertexDegree {n q m : ℕ} (G : MultiUniformHypergraph n q m) :
    ∑ v : Fin n, multiVertexDegree G v = q * m := by
  simp only [multiVertexDegree, Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ i : Fin m, ∑ v : Fin n, (if v ∈ (G i).1 then 1 else 0)
      = ∑ i : Fin m, (G i).1.card := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ _i : Fin m, q := Finset.sum_congr rfl fun i _ ↦ (G i).2
    _ = q * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- The i.i.d. `m`-edge Erdős–Rényi `q`-uniform hypergraph distribution `G^q_{ER}(n, m)`
(`main.tex:124, 390`), sampling `m` independent uniform `q`-element hyperedges. -/
noncomputable def erdosRenyiMultiPMF (n q m : ℕ) [Nonempty (QEdge n q)] :
    PMF (MultiUniformHypergraph n q m) :=
  pi (fun _ : Fin m ↦ uniformOfFintype (QEdge n q))

/-- Bollobás configuration model (`main.tex:126`): a permutation `σ` of `n * d` half-edges,
grouped into `m = n * d / q` hyperedges of size `q` where half-edge `h` belongs to vertex
`h / d`. -/
noncomputable def configModelPMF (n d : ℕ) : PMF (Equiv.Perm (Fin (n * d))) :=
  uniformOfFintype (Equiv.Perm (Fin (n * d)))

/-- The vertex owning half-edge `h : Fin (n * d)` in the `d`-regular configuration model. -/
def halfEdgeVertex {n d : ℕ} (h : Fin (n * d)) : Fin n :=
  ⟨h.1 / d, Nat.div_lt_of_lt_mul (mul_comm n d ▸ h.2)⟩

/-- Each vertex `v : Fin n` owns exactly `d` half-edges in `Fin (n * d)`. -/
theorem card_halfEdges_of_vertex {n d : ℕ} (hd : 0 < d) (v : Fin n) :
    (Finset.univ.filter (fun h : Fin (n * d) ↦ halfEdgeVertex h = v)).card = d := by
  have hbij :
      (Finset.univ.filter (fun h : Fin (n * d) ↦ halfEdgeVertex h = v)).card =
        (Finset.univ : Finset (Fin d)).card := by
    refine Finset.card_bij (fun h _ ↦ ⟨h.1 % d, Nat.mod_lt _ hd⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro h₁ hh₁ h₂ hh₂ hmod
      have hdiv₁ : h₁.1 / d = v.1 := by
        have h' := (Finset.mem_filter.mp hh₁).2
        exact congrArg Fin.val h'
      have hdiv₂ : h₂.1 / d = v.1 := by
        have h' := (Finset.mem_filter.mp hh₂).2
        exact congrArg Fin.val h'
      have hmod' : h₁.1 % d = h₂.1 % d := congrArg Fin.val hmod
      apply Fin.ext
      have e1 := Nat.div_add_mod h₁.1 d
      have e2 := Nat.div_add_mod h₂.1 d
      rw [hdiv₁] at e1
      rw [hdiv₂] at e2
      omega
    · intro r _
      have hlt : v.1 * d + r.1 < n * d := by
        have hv : v.1 + 1 ≤ n := v.2
        have h1 : (v.1 + 1) * d ≤ n * d := Nat.mul_le_mul_right d hv
        linarith [r.2]
      refine ⟨⟨v.1 * d + r.1, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, halfEdgeVertex, Fin.ext_iff]
        rw [mul_comm v.1 d, Nat.mul_add_div hd, Nat.div_eq_of_lt r.2, add_zero]
      · apply Fin.ext
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-! ### Signed hypergraphs and `p`-local algorithms (Section 2.4, Definition 3.1) -/

/-- A signed `q`-uniform hypergraph `(H, J)` on `Fin n`, normalized so that `J e = false` for
non-edges `e ∉ H.edges`. -/
@[ext]
structure SignedHypergraph (n q : ℕ) where
  /-- The underlying `q`-uniform hypergraph. -/
  graph : UniformHypergraph q (Fin n)
  /-- Signed edge weights (`true ↦ +1`, `false ↦ -1`), normalized to `false` outside `edges`. -/
  weights : Finset (Fin n) → Bool
  /-- Weight normalization off `graph.edges`. -/
  weights_off_edges : ∀ e, e ∉ graph.edges → weights e = false

/-- Restrict a signed hypergraph to a subhypergraph (keeping weights on surviving edges). -/
def SignedHypergraph.restrict {n q : ℕ} (G : SignedHypergraph n q)
    (H' : UniformHypergraph q (Fin n)) : SignedHypergraph n q where
  graph := H'
  weights := fun e ↦ by classical exact if e ∈ H'.edges then G.weights e else false
  weights_off_edges := by
    classical
    intro e he
    simp [he]

/-- The `p`-ball signed subhypergraph of `G` around a vertex subset `L` (`main.tex:226`). -/
noncomputable def SignedHypergraph.ballSubgraph {n q : ℕ} (G : SignedHypergraph n q)
    (L : Finset (Fin n)) (p : ℕ) : SignedHypergraph n q :=
  G.restrict (ballUnion G.graph L p)

/-- Edge membership in `G.ballSubgraph L p`. -/
theorem SignedHypergraph.mem_ballSubgraph_edges_iff {n q : ℕ} (G : SignedHypergraph n q)
    (L : Finset (Fin n)) (p : ℕ) (e : Finset (Fin n)) :
    e ∈ (G.ballSubgraph L p).graph.edges ↔ ∃ v ∈ L, e ∈ pBallInducedEdges G.graph v p := by
  simp [SignedHypergraph.ballSubgraph, SignedHypergraph.restrict, ballUnion]

/-- Weights of `G.ballSubgraph L p` agree with `G.weights` on its edges. -/
theorem SignedHypergraph.ballSubgraph_weights_of_mem {n q : ℕ} (G : SignedHypergraph n q)
    (L : Finset (Fin n)) (p : ℕ) {e : Finset (Fin n)}
    (he : e ∈ (G.ballSubgraph L p).graph.edges) :
    (G.ballSubgraph L p).weights e = G.weights e := by
  classical
  have he' : e ∈ (ballUnion G.graph L p).edges := he
  simp [SignedHypergraph.ballSubgraph, SignedHypergraph.restrict, he']

/-- Relabel a `q`-uniform hypergraph by a vertex permutation `σ : Equiv.Perm (Fin n)`. -/
def permuteHypergraph {n q : ℕ} (σ : Equiv.Perm (Fin n)) (H : UniformHypergraph q (Fin n)) :
    UniformHypergraph q (Fin n) where
  edges := H.edges.map
    ⟨Finset.map σ.toEmbedding, Finset.map_injective σ.toEmbedding⟩
  edge_card := by
    intro e he
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at he
    obtain ⟨e', he', rfl⟩ := he
    rw [Finset.card_map]
    exact H.edge_card e' he'

/-- Relabel a signed hypergraph by a vertex permutation `σ`. -/
def SignedHypergraph.permute {n q : ℕ} (σ : Equiv.Perm (Fin n))
    (G : SignedHypergraph n q) : SignedHypergraph n q where
  graph := permuteHypergraph σ G.graph
  weights := fun e ↦ G.weights (e.map σ.symm.toEmbedding)
  weights_off_edges := by
    intro e he
    apply G.weights_off_edges
    intro hmem
    apply he
    simp only [permuteHypergraph, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨e.map σ.symm.toEmbedding, hmem, ?_⟩
    ext x
    simp

/-- Max-`q`-XORSAT cost is invariant under simultaneous vertex permutation of `(G, z)`. -/
theorem maxQXorsatCost_permute {n q : ℕ} (σ : Equiv.Perm (Fin n)) (G : SignedHypergraph n q)
    (z : SpinString n) :
    maxQXorsatCost (G.permute σ).graph (G.permute σ).weights (fun v ↦ z (σ.symm v)) =
      maxQXorsatCost G.graph G.weights z := by
  simp only [maxQXorsatCost, SignedHypergraph.permute, permuteHypergraph, Finset.sum_map,
    Function.Embedding.coeFn_mk]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hmap : (e.map σ.toEmbedding).map σ.symm.toEmbedding = e := by ext x; simp
  rw [hmap, clauseParity_map_permute]

/-- Relabel a spin string `z` by a vertex permutation `σ`: `(permuteSpin σ z) (σ v) = z v`. -/
@[expose]
def permuteSpin {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : SpinString n) : SpinString n :=
  fun v ↦ z (σ.symm v)

/-- Coordinate characterization of `permuteSpin`. -/
theorem permuteSpin_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : SpinString n) (v : Fin n) :
    permuteSpin σ z v = z (σ.symm v) := rfl

/-- Restrict a spin string to a vertex subset `L`. -/
@[expose]
def restrictSpin {n : ℕ} (L : Finset (Fin n)) (z : SpinString n) :
    {v : Fin n // v ∈ L} → Bool :=
  fun v ↦ z v.1

/-- Coordinate characterization of `restrictSpin`. -/
theorem restrictSpin_apply {n : ℕ} (L : Finset (Fin n)) (z : SpinString n)
    (v : {u : Fin n // u ∈ L}) :
    restrictSpin L z v = z v.1 := rfl

/-- A randomized algorithm `A : SignedHypergraph n q → PMF (SpinString n)` is a `p`-local
algorithm (`main.tex:223-229`, Definition 3.1 of Chou–Love–Sandhu–Shi) if it satisfies:
1. Local distribution determination on `⋃_{v ∈ L} B_G(v, p)` for every `L ⊆ Fin n`.
2. Local statistical independence of `A(G)_v` from `(A(G)_{v'})_{v' ∉ B_G(v, 2p)}`. -/
structure IsPLocal {n q : ℕ} (p : ℕ)
    (A : SignedHypergraph n q → PMF (SpinString n)) : Prop where
  /-- Condition 1 (`main.tex:226`): marginal on `L` is determined by `⋃_{v ∈ L} B_G(v, p)`. -/
  local_dist_det : ∀ (G : SignedHypergraph n q) (L : Finset (Fin n)),
    (A G).map (restrictSpin L) = (A (G.ballSubgraph L p)).map (restrictSpin L)
  /-- Condition 2 (`main.tex:227`): `A(G)_v` is independent of `(A(G)_{v'})_{v' ∉ B_G(v, 2p)}`. -/
  local_indep : ∀ (G : SignedHypergraph n q) (v : Fin n) (b : Bool)
      (y : {u : Fin n // u ∉ pBallVerts G.graph v (2 * p)} → Bool),
    (A G).map (fun z ↦ (z v, fun u : {u : Fin n // u ∉ pBallVerts G.graph v (2 * p)} ↦ z u.1))
      (b, y) =
    (A G).map (fun z ↦ z v) b *
      (A G).map (fun z (u : {u : Fin n // u ∉ pBallVerts G.graph v (2 * p)}) ↦ z u.1) y

/-- Vertex-relabeling (isomorphism) invariance of a randomized algorithm `A`. -/
def IsIsoInvariant {n q : ℕ} (A : SignedHypergraph n q → PMF (SpinString n)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (G : SignedHypergraph n q),
    A (G.permute σ) = (A G).map (permuteSpin σ)

/-- Characterization of `IsIsoInvariant`. -/
theorem isIsoInvariant_iff {n q : ℕ} (A : SignedHypergraph n q → PMF (SpinString n)) :
    IsIsoInvariant A ↔
      ∀ (σ : Equiv.Perm (Fin n)) (G : SignedHypergraph n q),
        A (G.permute σ) = (A G).map (permuteSpin σ) := by rfl

/-- Characterization of `IsDRegular`. -/
theorem isDRegular_iff {n q : ℕ} (H : UniformHypergraph q (Fin n)) (d : ℕ) :
    IsDRegular H d ↔ ∀ v : Fin n, vertexDegree H v = d := by rfl

/-- Characterization of `IsLocallyTreelike`. -/
theorem isLocallyTreelike_iff {n q : ℕ} (H : UniformHypergraph q (Fin n)) (p : ℕ) (ε : ℝ) :
    IsLocallyTreelike H p ε ↔
      (1 - ε) * (n : ℝ) ≤
        ((by classical exact (Finset.univ.filter (fun v ↦ IsTreelikeAt H v p)).card : ℕ) : ℝ) := by
  rfl

/-- Characterization of `IsTreelikeAt`. -/
theorem isTreelikeAt_iff {n q : ℕ} (H : UniformHypergraph q (Fin n)) (v : Fin n) (p : ℕ) :
    IsTreelikeAt H v p ↔ IsSubHypertree H (pBallVerts H v p) (pBallInducedEdges H v p) := by rfl

/-- Characterization of `IsSubHypertree`. -/
theorem isSubHypertree_iff {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (S : Finset (Fin n)) (E : Finset (Finset (Fin n))) :
    IsSubHypertree H S E ↔ E ⊆ H.edges ∧ (∀ e ∈ E, e ⊆ S) ∧ (subLeviGraph S E).IsTree := by rfl

/-- Characterization of `HasOverlapGap`. -/
theorem hasOverlapGap_iff {n : ℕ} (H : SpinString n → ℝ) (ε μ₁ μ₂ : ℝ) :
    HasOverlapGap H ε μ₁ μ₂ ↔
      0 < ε ∧ 0 ≤ μ₁ ∧ μ₁ < μ₂ ∧ μ₂ ≤ 1 ∧
        ∀ z₁ z₂ : SpinString n, IsEpsOptimal H ε z₁ → IsEpsOptimal H ε z₂ →
          |normalizedOverlap z₁ z₂| ≤ μ₁ ∨ μ₂ ≤ |normalizedOverlap z₁ z₂| := by rfl

/-- Characterization of `IsEpsOptimal`. -/
theorem isEpsOptimal_iff {n : ℕ} (H : SpinString n → ℝ) (ε : ℝ) (z : SpinString n) :
    IsEpsOptimal H ε z ↔ maxObjective H - ε ≤ H z := by rfl

/-- Formula for `erdosRenyiMultiPMF`. -/
theorem erdosRenyiMultiPMF_eq (n q m : ℕ) [Nonempty (QEdge n q)] :
    erdosRenyiMultiPMF n q m = pi (fun _ : Fin m ↦ uniformOfFintype (QEdge n q)) := by rfl

/-- Formula for `erdosRenyiHypergraphPMF`. -/
theorem erdosRenyiHypergraphPMF_eq (n q : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    erdosRenyiHypergraphPMF n q p hp =
      (pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)).map indicatorToHypergraph := by rfl

/-- Formula for `configModelPMF`. -/
theorem configModelPMF_eq (n d : ℕ) :
    configModelPMF n d = uniformOfFintype (Equiv.Perm (Fin (n * d))) := by rfl

/-- Formula for `vertexDegree`. -/
theorem vertexDegree_eq_card_filter {n q : ℕ} (H : UniformHypergraph q (Fin n)) (v : Fin n) :
    vertexDegree H v = (H.edges.filter (v ∈ ·)).card := by rfl

/-- Formula for `multiVertexDegree`. -/
theorem multiVertexDegree_eq_card_filter {n q m : ℕ} (G : MultiUniformHypergraph n q m)
    (v : Fin n) :
    multiVertexDegree G v = (Finset.univ.filter (fun i : Fin m ↦ v ∈ (G i).1)).card := by rfl

/-- Formula for `normalizedOverlap`. -/
theorem normalizedOverlap_eq_div {n : ℕ} (z₁ z₂ : SpinString n) :
    normalizedOverlap z₁ z₂ = (∑ i : Fin n, spinSign (z₁ i) * spinSign (z₂ i)) / (n : ℝ) := by rfl

/-- Formula for `maxQXorsatFraction`. -/
theorem maxQXorsatFraction_eq_div {n q : ℕ} (H : UniformHypergraph q (Fin n))
    (J : Finset (Fin n) → Bool) (z : SpinString n) :
    maxQXorsatFraction H J z = maxQXorsatCost H J z / (H.edges.card : ℝ) := by rfl

/-- Edge membership in `permuteHypergraph σ H`. -/
theorem mem_permuteHypergraph_edges_iff {n q : ℕ} (σ : Equiv.Perm (Fin n))
    (H : UniformHypergraph q (Fin n)) (e : Finset (Fin n)) :
    e ∈ (permuteHypergraph σ H).edges ↔ e.map σ.symm.toEmbedding ∈ H.edges := by
  simp only [permuteHypergraph, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨e', he', rfl⟩
    have heq : (e'.map σ.toEmbedding).map σ.symm.toEmbedding = e' := by ext x; simp
    rwa [heq]
  · intro h
    refine ⟨e.map σ.symm.toEmbedding, h, ?_⟩
    ext x; simp

/-- Vertex degree in `permuteHypergraph σ H` equals the degree of `σ.symm v` in `H`. -/
theorem vertexDegree_permuteHypergraph {n q : ℕ} (σ : Equiv.Perm (Fin n))
    (H : UniformHypergraph q (Fin n)) (v : Fin n) :
    vertexDegree (permuteHypergraph σ H) v = vertexDegree H (σ.symm v) := by
  simp only [vertexDegree]
  refine Finset.card_bij (fun e _ ↦ e.map σ.symm.toEmbedding)
    (fun e he ↦ ?_) (fun e₁ _ e₂ _ h ↦ Finset.map_injective σ.symm.toEmbedding h) (fun e he ↦ ?_)
  · simp only [Finset.mem_filter] at he ⊢
    exact ⟨(mem_permuteHypergraph_edges_iff σ H e).mp he.1, Finset.mem_map.mpr ⟨v, he.2, rfl⟩⟩
  · simp only [Finset.mem_filter] at he
    refine ⟨e.map σ.toEmbedding, ?_, by ext x; simp⟩
    simp only [Finset.mem_filter]
    refine ⟨(mem_permuteHypergraph_edges_iff σ H _).mpr (by simpa [Finset.map_map] using he.1), ?_⟩
    exact Finset.mem_map.mpr ⟨σ.symm v, he.2, σ.apply_symm_apply v⟩

/-- `SignedHypergraph.permute` preserves `graph` as `permuteHypergraph`. -/
theorem SignedHypergraph.permute_graph {n q : ℕ} (σ : Equiv.Perm (Fin n))
    (G : SignedHypergraph n q) : (G.permute σ).graph = permuteHypergraph σ G.graph := by rfl

/-- `SignedHypergraph.permute` weights formula. -/
theorem SignedHypergraph.permute_weights {n q : ℕ} (σ : Equiv.Perm (Fin n))
    (G : SignedHypergraph n q) (e : Finset (Fin n)) :
    (G.permute σ).weights e = G.weights (e.map σ.symm.toEmbedding) := by rfl

/-! ### Conjectures stated in Sections 4 and Appendix A -/

/-- Conjecture on monotonicity of the Overlap Gap Property (`main.tex:500-502, 581-583`):
if `H` exhibits `(ε, μ₁, μ₂)`-OGP for Max-`q`-XORSAT, then adding any `q`-edge `e` with sign `s`
preserves `(ε, μ₁, μ₂)`-OGP. -/
def MonotonicityOfOGPConjecture (n q : ℕ) (ε μ₁ μ₂ : ℝ) : Prop :=
  ∀ (G : SignedHypergraph n q) (e : QEdge n q) (s : Bool),
    HasOverlapGap (maxQXorsatCost G.graph G.weights) ε μ₁ μ₂ →
    HasOverlapGap
      (maxQXorsatCost
        ⟨insert e.1 G.graph.edges, fun f hf ↦ by
          rcases Finset.mem_insert.mp hf with rfl | hf'
          · exact e.2
          · exact G.graph.edge_card f hf'⟩
        (fun f ↦ by classical exact if f = e.1 then s else G.weights f))
      ε μ₁ μ₂

/-- Characterization of `MonotonicityOfOGPConjecture`. -/
theorem monotonicityOfOGPConjecture_iff (n q : ℕ) (ε μ₁ μ₂ : ℝ) :
    MonotonicityOfOGPConjecture n q ε μ₁ μ₂ ↔
      ∀ (G : SignedHypergraph n q) (e : QEdge n q) (s : Bool),
        HasOverlapGap (maxQXorsatCost G.graph G.weights) ε μ₁ μ₂ →
        HasOverlapGap
          (maxQXorsatCost
            (UniformHypergraph.mk (r := q) (insert e.1 G.graph.edges) fun f hf ↦ by
              rcases Finset.mem_insert.mp hf with rfl | hf'
              · exact e.2
              · exact G.graph.edge_card f hf')
            (fun f ↦ by classical exact if f = e.1 then s else G.weights f))
          ε μ₁ μ₂ := by rfl

/-- `hypergraphDist` equals primal-graph `edist`. -/
theorem hypergraphDist_eq_edist {n q : ℕ} (H : UniformHypergraph q (Fin n)) (u v : Fin n) :
    hypergraphDist H u v = H.toHypergraph.primalGraph.edist u v := by rfl

/-- Adjacency in `subLeviGraph` between a vertex and an edge. -/
theorem subLeviGraph_adj_inl_inr {n : ℕ} {S : Finset (Fin n)} {E : Finset (Finset (Fin n))}
    (v : {u : Fin n // u ∈ S}) (e : {f : Finset (Fin n) // f ∈ E}) :
    (subLeviGraph S E).Adj (Sum.inl v) (Sum.inr e) ↔ v.1 ∈ e.1 := by rfl

/-- Adjacency in `subLeviGraph` between an edge and a vertex. -/
theorem subLeviGraph_adj_inr_inl {n : ℕ} {S : Finset (Fin n)} {E : Finset (Finset (Fin n))}
    (e : {f : Finset (Fin n) // f ∈ E}) (v : {u : Fin n // u ∈ S}) :
    (subLeviGraph S E).Adj (Sum.inr e) (Sum.inl v) ↔ v.1 ∈ e.1 := by rfl

/-- No two vertices are adjacent in the bipartite Levi graph `subLeviGraph`. -/
theorem subLeviGraph_not_adj_inl_inl {n : ℕ} {S : Finset (Fin n)} {E : Finset (Finset (Fin n))}
    (v w : {u : Fin n // u ∈ S}) :
    ¬ (subLeviGraph S E).Adj (Sum.inl v) (Sum.inl w) := by exact id

/-- No two hyperedges are adjacent in the bipartite Levi graph `subLeviGraph`. -/
theorem subLeviGraph_not_adj_inr_inr {n : ℕ} {S : Finset (Fin n)} {E : Finset (Finset (Fin n))}
    (e₁ e₂ : {f : Finset (Fin n) // f ∈ E}) :
    ¬ (subLeviGraph S E).Adj (Sum.inr e₁) (Sum.inr e₂) := by exact id

/-- Value of `halfEdgeVertex h`. -/
theorem halfEdgeVertex_val {n d : ℕ} (h : Fin (n * d)) :
    (halfEdgeVertex h).1 = h.1 / d := by rfl

end Papers.arxiv_2404_06087
