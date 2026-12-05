module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Dutta, Arnab Bhattacharya, "RSVP:
   Beyond Weisfeiler Lehman Graph Isomorphism Test", arXiv:2409.20157,
   https://arxiv.org/abs/2409.20157. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Prime.Nth
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# Core Definitions for RSVP Graph Isomorphism Testing (`arXiv:2409.20157`)

This module formalizes the mathematical definitions underlying the five algorithmic stages of
**RSVP** (*Reachability-based Signature of Vertices using Primes*) from Section 2.1 of
Sourav Dutta and Arnab Bhattacharya, *"RSVP: Beyond Weisfeiler Lehman Graph Isomorphism Test"*
(`arXiv:2409.20157`, `main.tex`, lines 83–91 and 157–272):

- **Graph isomorphism** (`main.tex:83-91, 157-162`): Mathlib's `SimpleGraph.Iso` (`G₁ ≃g G₂`).
- **Step 1** (`main.tex:169-172`): All-pairs shortest-path hop distance `SimpleGraph.dist`.
- **Step 2 & Step 3** (`main.tex:174-218`): Multi-source modified BFS on the vertex-deleted graph
  `deleteVertex G v₁` from each neighbor `s ∈ N_G(v₁)`, aggregated into the hop-parent sets
  `rsvpParentSet G v₁ vₜ h` and active hop set `rsvpActiveHops G v₁ vₜ`.
- **Step 4** (`main.tex:221-262`): Odd-prime encoding `rsvpPrime` (`IsPrimeEncoding`), average
  pairwise parent distance `avpd` (`avpdQ`), pair signature `rsvpPairSig` (`rsvpPairSigQ`), and
  sorted real-valued vertex signature `rsvpVertexSig` (`rsvpVertexSigQ`).
- **Step 5** (`main.tex:264-272`): Graph certificate `rsvpCertificate` (`rsvpCertificateQ`) and
  certificate equivalence `rsvpEquivalent` (proved equivalent to existence of a signature-preserving
  vertex bijection).

## Main definitions

- `Papers.arxiv_2409_20157.deleteVertex`
- `Papers.arxiv_2409_20157.rsvpParentSet`
- `Papers.arxiv_2409_20157.rsvpActiveHops`
- `Papers.arxiv_2409_20157.IsPrimeEncoding`, `Papers.arxiv_2409_20157.rsvpPrime`
- `Papers.arxiv_2409_20157.avpdQ`, `Papers.arxiv_2409_20157.avpd`
- `Papers.arxiv_2409_20157.rsvpPairSigQ`, `Papers.arxiv_2409_20157.rsvpPairSig`
- `Papers.arxiv_2409_20157.rsvpVertexSigQ`, `Papers.arxiv_2409_20157.rsvpVertexSig`
- `Papers.arxiv_2409_20157.rsvpCertificateQ`, `Papers.arxiv_2409_20157.rsvpCertificate`
- `Papers.arxiv_2409_20157.rsvpEquivalent`
-/

public section

namespace Papers.arxiv_2409_20157

open Finset

variable {V V₁ V₂ : Type*}

/-! ### Step 1–3: Vertex-deleted graph and aggregated hop-parent index -/

/-- The induced subgraph `G - v` obtained by deleting vertex `v` and all its incident edges
(`main.tex:186-187`). -/
def deleteVertex (G : SimpleGraph V) (v : V) : SimpleGraph {u : V // u ≠ v} :=
  G.induce {u : V | u ≠ v}

theorem deleteVertex_adj_iff (G : SimpleGraph V) (v : V) (x y : {u : V // u ≠ v}) :
    (deleteVertex G v).Adj x y ↔ G.Adj x.1 y.1 :=
  Iff.rfl

/-- In a finite graph, the shortest-path distance between any two reachable vertices is strictly
less than the number of vertices. -/
theorem dist_lt_card_of_reachable [Fintype V] {G : SimpleGraph V} {u v : V}
    (hr : G.Reachable u v) : G.dist u v < Fintype.card V := by
  obtain ⟨p, hp_path, hp_len⟩ := hr.exists_path_of_dist
  have hnodup : p.support.Nodup := hp_path.support_nodup
  have hle : p.support.length ≤ Fintype.card V := hnodup.length_le_card
  have hsup : p.support.length = p.length + 1 := p.length_support
  omega

/-- The set of unique immediate parents `pl_{v₁ → vₜ}(h)` via which `vₜ` is reached at hop count
`h` from `v₁` after aggregating multi-source modified BFS on `G - v₁` across all neighbors
`s ∈ N_G(v₁)` (`main.tex:186-216`).

An edge `(p, vₜ)` in `G - v₁` traversed when modified BFS from `s ∈ N_G(v₁)` visits `p` at
distance `d = (deleteVertex G v₁).dist s p` produces hop distance `h = d + 2` from `v₁` (one hop
from `v₁` to `s`, `d` hops from `s` to `p` in `G - v₁`, and one hop from `p` to `vₜ`) with parent
`p`. -/
noncomputable def rsvpParentSet [Fintype V] (G : SimpleGraph V) (v₁ vₜ : V) (h : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun p ↦
    vₜ ≠ v₁ ∧
    ∃ (hp : p ≠ v₁),
      G.Adj p vₜ ∧
      ∃ (s : V) (hs : s ≠ v₁),
        G.Adj v₁ s ∧
        (deleteVertex G v₁).Reachable ⟨s, hs⟩ ⟨p, hp⟩ ∧
        (deleteVertex G v₁).dist ⟨s, hs⟩ ⟨p, hp⟩ + 2 = h

theorem mem_rsvpParentSet_iff [Fintype V] {G : SimpleGraph V} {v₁ vₜ p : V} {h : ℕ} :
    p ∈ rsvpParentSet G v₁ vₜ h ↔
      vₜ ≠ v₁ ∧
      ∃ (hp : p ≠ v₁),
        G.Adj p vₜ ∧
        ∃ (s : V) (hs : s ≠ v₁),
          G.Adj v₁ s ∧
          (deleteVertex G v₁).Reachable ⟨s, hs⟩ ⟨p, hp⟩ ∧
          (deleteVertex G v₁).dist ⟨s, hs⟩ ⟨p, hp⟩ + 2 = h := by
  classical
  simp only [rsvpParentSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem rsvpParentSet_self_eq_empty [Fintype V] (G : SimpleGraph V) (v₁ : V) (h : ℕ) :
    rsvpParentSet G v₁ v₁ h = ∅ := by
  ext p
  simp only [mem_rsvpParentSet_iff, Finset.notMem_empty, iff_false]
  rintro ⟨ht, _⟩
  exact ht rfl

theorem rsvpParentSet_adj_target [Fintype V] {G : SimpleGraph V} {v₁ vₜ p : V} {h : ℕ}
    (hp : p ∈ rsvpParentSet G v₁ vₜ h) : G.Adj p vₜ := by
  obtain ⟨_, _, hadj, _⟩ := mem_rsvpParentSet_iff.mp hp
  exact hadj

theorem rsvpParentSet_subset_neighborFinset [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (v₁ vₜ : V) (h : ℕ) : rsvpParentSet G v₁ vₜ h ⊆ G.neighborFinset vₜ := by
  intro p hp
  rw [SimpleGraph.mem_neighborFinset]
  exact (rsvpParentSet_adj_target hp).symm

/-- Every non-empty RSVP parent set occurs at hop distance `h < |V| + 2` (and `2 ≤ h`). -/
theorem lt_card_add_two_of_mem_rsvpParentSet [Fintype V] {G : SimpleGraph V} {v₁ vₜ p : V} {h : ℕ}
    (hp : p ∈ rsvpParentSet G v₁ vₜ h) : h < Fintype.card V + 2 := by
  classical
  obtain ⟨_, hp', _, s, hs, _, hreach, hdist⟩ := mem_rsvpParentSet_iff.mp hp
  have hlt := dist_lt_card_of_reachable hreach
  have hcard : Fintype.card {u : V // u ≠ v₁} ≤ Fintype.card V := Fintype.card_subtype_le _
  omega

/-- Every two vertices in an RSVP parent set `rsvpParentSet G v₁ vₜ h` are adjacent to `vₜ` and
hence mutually reachable in `G` at distance at most `2`. Thus `SimpleGraph.dist` never encounters
its unreachable default `0` on distinct RSVP parents. -/
theorem rsvpParentSet_reachable_and_dist_le_two [Fintype V] {G : SimpleGraph V} {v₁ vₜ p q : V}
    {h : ℕ} (hp : p ∈ rsvpParentSet G v₁ vₜ h) (hq : q ∈ rsvpParentSet G v₁ vₜ h) :
    G.Reachable p q ∧ G.dist p q ≤ 2 := by
  have hp_adj : G.Adj p vₜ := rsvpParentSet_adj_target hp
  have hq_adj : G.Adj q vₜ := rsvpParentSet_adj_target hq
  let w : G.Walk p q := SimpleGraph.Walk.cons hp_adj (SimpleGraph.Walk.cons hq_adj.symm .nil)
  exact ⟨⟨w⟩, G.dist_le w⟩

/-- The finite set of hop counts `h` at which `vₜ` has at least one parent in `HP_{v₁ → vₜ}`
(`main.tex:213-216`). -/
noncomputable def rsvpActiveHops [Fintype V] (G : SimpleGraph V) (v₁ vₜ : V) : Finset ℕ := by
  classical
  exact (Finset.range (Fintype.card V + 2)).filter fun h ↦ (rsvpParentSet G v₁ vₜ h).Nonempty

theorem mem_rsvpActiveHops_iff [Fintype V] {G : SimpleGraph V} {v₁ vₜ : V} {h : ℕ} :
    h ∈ rsvpActiveHops G v₁ vₜ ↔ (rsvpParentSet G v₁ vₜ h).Nonempty := by
  classical
  simp only [rsvpActiveHops, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨p, hp⟩
  exact lt_card_add_two_of_mem_rsvpParentSet hp

theorem rsvpActiveHops_self_eq_empty [Fintype V] (G : SimpleGraph V) (v₁ : V) :
    rsvpActiveHops G v₁ v₁ = ∅ := by
  ext h
  simp only [mem_rsvpActiveHops_iff, rsvpParentSet_self_eq_empty, Finset.not_nonempty_empty,
    Finset.notMem_empty]

/-! ### Step 4: Odd-prime encoding, `AvPD`, and vertex signatures -/

/-- A prime encoding `P : ℕ → ℕ` maps each hop count injectively to an odd prime (`≥ 3`),
matching `P : ℕ → ℙ_{≥ 3}` in `main.tex:232-233`. -/
def IsPrimeEncoding (P : ℕ → ℕ) : Prop :=
  Function.Injective P ∧ ∀ h, Nat.Prime (P h) ∧ 3 ≤ P h

theorem isPrimeEncoding_iff {P : ℕ → ℕ} :
    IsPrimeEncoding P ↔ Function.Injective P ∧ ∀ h, Nat.Prime (P h) ∧ 3 ≤ P h :=
  Iff.rfl

/-- Canonical odd-prime encoding `h ↦ p_{h+1} ∈ ℙ_{≥ 3}` (`0 ↦ 3, 1 ↦ 5, 2 ↦ 7, ...`). -/
noncomputable def rsvpPrime (h : ℕ) : ℕ :=
  Nat.nth Nat.Prime (h + 1)

theorem rsvpPrime_prime (h : ℕ) : Nat.Prime (rsvpPrime h) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (h + 1)

theorem three_le_rsvpPrime (h : ℕ) : 3 ≤ rsvpPrime h := by
  have hmono : Nat.nth Nat.Prime 1 ≤ Nat.nth Nat.Prime (h + 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.succ_le_succ (Nat.zero_le h))
  rw [Nat.nth_prime_one_eq_three] at hmono
  exact hmono

theorem rsvpPrime_injective : Function.Injective rsvpPrime := fun a b hab ↦ by
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hab
  omega

/-- The canonical encoding `rsvpPrime` satisfies `IsPrimeEncoding`. -/
theorem isPrimeEncoding_rsvpPrime : IsPrimeEncoding rsvpPrime :=
  ⟨rsvpPrime_injective, fun h ↦ ⟨rsvpPrime_prime h, three_le_rsvpPrime h⟩⟩

/-- Unique prime-product encoding (`main.tex:289-291`): under any prime encoding `P`, the prime
product `∏ h ∈ s, P h ^ c h` uniquely determines the exponent `c h` for every `h ∈ s`. -/
theorem prime_prod_factorization_eq {P : ℕ → ℕ} (hP : IsPrimeEncoding P) {s : Finset ℕ}
    {c : ℕ → ℕ} {h : ℕ} (hh : h ∈ s) :
    (∏ k ∈ s, P k ^ c k).factorization (P h) = c h := by
  classical
  have hne : ∀ k ∈ s, P k ^ c k ≠ 0 := fun k _ ↦ pow_ne_zero _ (hP.2 k).1.ne_zero
  rw [Nat.factorization_prod hne]
  have hsum : ∀ (t : Finset ℕ) (f : ℕ → ℕ →₀ ℕ), (∑ x ∈ t, f x) (P h) = ∑ x ∈ t, f x (P h) := by
    intro t f
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Finsupp.coe_zero, Pi.zero_apply]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
  rw [hsum, Finset.sum_eq_single h]
  · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hP.2 h).1.factorization_self,
      mul_one]
  · intro k _ hkh
    have hpne : P k ≠ P h := fun heq ↦ hkh (hP.1 heq)
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hP.2 k).1.factorization,
      Finsupp.single_eq_of_ne hpne.symm, mul_zero]
  · intro hnot
    exact absurd hh hnot

/-- Exact rational average pairwise distance `AvPD(pl)` between vertices in a parent set `pl`
(`main.tex:242`).

For `|pl| ≥ 2`, since `G.dist p p = 0`, the mean of `G.dist p q` over all unordered distinct
pairs `{p, q} ⊆ pl` equals `(∑ p ∈ pl, ∑ q ∈ pl, G.dist p q) / (|pl| * (|pl| - 1))`.
For a singleton parent set (`|pl| = 1`), we return `1` so the multiplicative signature retains
its prime factor `P(h)^1`; for `pl = ∅`, we return `0`. -/
noncomputable def avpdQ (G : SimpleGraph V) (pl : Finset V) : ℚ :=
  if pl.card = 0 then 0
  else if pl.card = 1 then 1
  else (∑ p ∈ pl, ∑ q ∈ pl, (G.dist p q : ℚ)) / ((pl.card * (pl.card - 1) : ℕ) : ℚ)

/-- Real-valued average pairwise distance `AvPD(pl)` (`main.tex:242`), obtained by casting
`avpdQ G pl` to `ℝ`. -/
noncomputable def avpd (G : SimpleGraph V) (pl : Finset V) : ℝ :=
  (avpdQ G pl : ℝ)

theorem avpd_eq_cast (G : SimpleGraph V) (pl : Finset V) :
    avpd G pl = (avpdQ G pl : ℝ) := by
  rw [avpd]

@[simp]
theorem avpdQ_empty (G : SimpleGraph V) : avpdQ G ∅ = 0 := by
  simp only [avpdQ, Finset.card_empty, ↓reduceIte]

@[simp]
theorem avpdQ_singleton (G : SimpleGraph V) (p : V) : avpdQ G {p} = 1 := by
  simp only [avpdQ, Finset.card_singleton, Nat.one_ne_zero, ↓reduceIte]

theorem avpdQ_of_two_le (G : SimpleGraph V) {pl : Finset V} (h : 2 ≤ pl.card) :
    avpdQ G pl =
      (∑ p ∈ pl, ∑ q ∈ pl, (G.dist p q : ℚ)) / ((pl.card * (pl.card - 1) : ℕ) : ℚ) := by
  have h0 : pl.card ≠ 0 := by omega
  have h1 : pl.card ≠ 1 := by omega
  simp only [avpdQ, h0, h1, ↓reduceIte]

/-- For every non-empty RSVP parent set `pl = rsvpParentSet G v₁ vₜ h`, `avpdQ G pl` is at least
`1` (and strictly positive). -/
theorem one_le_avpdQ_rsvpParentSet [Fintype V] {G : SimpleGraph V} {v₁ vₜ : V} {h : ℕ}
    (hne : (rsvpParentSet G v₁ vₜ h).Nonempty) :
    1 ≤ avpdQ G (rsvpParentSet G v₁ vₜ h) := by
  classical
  set pl := rsvpParentSet G v₁ vₜ h
  have hcard_pos : 0 < pl.card := hne.card_pos
  by_cases h1 : pl.card = 1
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    rw [hp, avpdQ_singleton]
  · have h2 : 2 ≤ pl.card := by omega
    rw [avpdQ_of_two_le G h2]
    have hden_pos : (0 : ℚ) < ((pl.card * (pl.card - 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos hcard_pos (by omega : 0 < pl.card - 1)
    rw [le_div_iff₀ hden_pos, one_mul]
    have hterm : ∀ p ∈ pl,
        ((pl.card - 1 : ℕ) : ℚ) ≤ ∑ q ∈ pl, (G.dist p q : ℚ) := by
      intro p hp
      have hcard_erase : (pl.erase p).card = pl.card - 1 := Finset.card_erase_of_mem hp
      have hsplit : ∑ q ∈ pl, (G.dist p q : ℚ) = ∑ q ∈ pl.erase p, (G.dist p q : ℚ) := by
        rw [← Finset.add_sum_erase pl (fun q ↦ (G.dist p q : ℚ)) hp, G.dist_self, Nat.cast_zero,
          zero_add]
      rw [hsplit]
      calc
        ((pl.card - 1 : ℕ) : ℚ) = ∑ _q ∈ pl.erase p, (1 : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_erase]
        _ ≤ ∑ q ∈ pl.erase p, (G.dist p q : ℚ) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hqp : p ≠ q := (Finset.ne_of_mem_erase hq).symm
          have hq_mem : q ∈ pl := Finset.mem_of_mem_erase hq
          have hreach := (rsvpParentSet_reachable_and_dist_le_two hp hq_mem).1
          have hpos : 0 < G.dist p q := hreach.pos_dist_of_ne hqp
          exact_mod_cast hpos
    calc
      ((pl.card * (pl.card - 1) : ℕ) : ℚ)
          = ∑ _p ∈ pl, ((pl.card - 1 : ℕ) : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
      _ ≤ ∑ p ∈ pl, ∑ q ∈ pl, (G.dist p q : ℚ) := Finset.sum_le_sum hterm

theorem avpdQ_pos_of_rsvpParentSet [Fintype V] {G : SimpleGraph V} {v₁ vₜ : V} {h : ℕ}
    (hne : (rsvpParentSet G v₁ vₜ h).Nonempty) :
    0 < avpdQ G (rsvpParentSet G v₁ vₜ h) :=
  lt_of_lt_of_le zero_lt_one (one_le_avpdQ_rsvpParentSet hne)

/-- Exact rational RSVP pair signature element `S(v₁ → vₜ)` (`main.tex:237-240`).
For unreachable/disconnected targets (`rsvpActiveHops G v₁ vₜ = ∅`, including `vₜ = v₁`), this
evaluates to the corner-case value `0` (`main.tex:216`). Otherwise it equals
`∏ h ∈ rsvpActiveHops G v₁ vₜ, avpdQ G pl * (P h) ^ pl.card`. -/
noncomputable def rsvpPairSigQ [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) (v₁ vₜ : V) : ℚ := by
  classical
  exact if (rsvpActiveHops G v₁ vₜ).Nonempty then
    ∏ h ∈ rsvpActiveHops G v₁ vₜ,
      avpdQ G (rsvpParentSet G v₁ vₜ h) * ((P h : ℚ) ^ (rsvpParentSet G v₁ vₜ h).card)
  else 0

/-- Real-valued RSVP pair signature element `S(v₁ → vₜ) ∈ ℝ` (`main.tex:229, 237-240`). -/
noncomputable def rsvpPairSig [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) (v₁ vₜ : V) : ℝ :=
  (rsvpPairSigQ G P v₁ vₜ : ℝ)

theorem rsvpPairSig_eq_cast [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) (v₁ vₜ : V) :
    rsvpPairSig G P v₁ vₜ = (rsvpPairSigQ G P v₁ vₜ : ℝ) := by
  rw [rsvpPairSig]

theorem rsvpPairSigQ_of_activeHops_empty [Fintype V] {G : SimpleGraph V} {P : ℕ → ℕ} {v₁ vₜ : V}
    (h : rsvpActiveHops G v₁ vₜ = ∅) : rsvpPairSigQ G P v₁ vₜ = 0 := by
  classical
  simp only [rsvpPairSigQ, h, Finset.not_nonempty_empty, ↓reduceIte]

theorem rsvpPairSigQ_of_activeHops_nonempty [Fintype V] {G : SimpleGraph V} {P : ℕ → ℕ}
    {v₁ vₜ : V} (h : (rsvpActiveHops G v₁ vₜ).Nonempty) :
    rsvpPairSigQ G P v₁ vₜ =
      ∏ k ∈ rsvpActiveHops G v₁ vₜ,
        avpdQ G (rsvpParentSet G v₁ vₜ k) * ((P k : ℚ) ^ (rsvpParentSet G v₁ vₜ k).card) := by
  classical
  simp only [rsvpPairSigQ, h, ↓reduceIte]

theorem rsvpPairSigQ_self [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) (v₁ : V) :
    rsvpPairSigQ G P v₁ v₁ = 0 :=
  rsvpPairSigQ_of_activeHops_empty (rsvpActiveHops_self_eq_empty G v₁)

theorem rsvpPairSigQ_pos_of_activeHops_nonempty [Fintype V] {G : SimpleGraph V} {P : ℕ → ℕ}
    (hP : ∀ h, 0 < P h) {v₁ vₜ : V} (hne : (rsvpActiveHops G v₁ vₜ).Nonempty) :
    0 < rsvpPairSigQ G P v₁ vₜ := by
  rw [rsvpPairSigQ_of_activeHops_nonempty hne]
  refine Finset.prod_pos fun k hk ↦ mul_pos ?_ ?_
  · exact avpdQ_pos_of_rsvpParentSet (mem_rsvpActiveHops_iff.mp hk)
  · exact pow_pos (by exact_mod_cast hP k) _

/-- Sorted rational RSVP vertex signature `𝕊_ℚ(v₁)` (`main.tex:258-260`). -/
noncomputable def rsvpVertexSigQ [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) (v₁ : V) : List ℚ :=
  ((Finset.univ : Finset V).val.map (rsvpPairSigQ G P v₁)).sort (· ≤ ·)

/-- Sorted real-valued RSVP vertex signature `𝕊(v₁)` (`main.tex:226-230, 258-260`), represented as
a non-decreasing list of `|V|` real numbers. -/
noncomputable def rsvpVertexSig [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) (v₁ : V) : List ℝ :=
  ((Finset.univ : Finset V).val.map (rsvpPairSig G P v₁)).sort (· ≤ ·)

theorem rsvpVertexSigQ_eq_sort [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) (v₁ : V) :
    rsvpVertexSigQ G P v₁ =
      ((Finset.univ : Finset V).val.map (rsvpPairSigQ G P v₁)).sort (· ≤ ·) := by
  rw [rsvpVertexSigQ]

theorem rsvpVertexSigQ_coe_multiset [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) (v₁ : V) :
    (rsvpVertexSigQ G P v₁ : Multiset ℚ) =
      (Finset.univ : Finset V).val.map (rsvpPairSigQ G P v₁) :=
  Multiset.sort_eq _ _

theorem rsvpVertexSigQ_sorted [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) (v₁ : V) :
    (rsvpVertexSigQ G P v₁).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

theorem rsvpVertexSigQ_length [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) (v₁ : V) :
    (rsvpVertexSigQ G P v₁).length = Fintype.card V := by
  rw [rsvpVertexSigQ, Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ]

theorem rsvpVertexSigQ_eq_of_equiv [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {P : ℕ → ℕ} {v₁ : V₁} {v₂ : V₂} (e : V₁ ≃ V₂)
    (he : ∀ u, rsvpPairSigQ G₂ P v₂ (e u) = rsvpPairSigQ G₁ P v₁ u) :
    rsvpVertexSigQ G₂ P v₂ = rsvpVertexSigQ G₁ P v₁ := by
  rw [rsvpVertexSigQ, rsvpVertexSigQ]
  congr 1
  rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
  exact congrArg (Multiset.map · (Finset.univ : Finset V₁).val) (funext he)

theorem rsvpVertexSig_eq_map_cast [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) (v₁ : V) :
    rsvpVertexSig G P v₁ = (rsvpVertexSigQ G P v₁).map (Rat.cast : ℚ → ℝ) := by
  rw [rsvpVertexSig, rsvpVertexSigQ]
  symm
  calc
    (((Finset.univ : Finset V).val.map (rsvpPairSigQ G P v₁)).sort (· ≤ ·)).map
        (Rat.cast : ℚ → ℝ)
      = (((Finset.univ : Finset V).val.map (rsvpPairSigQ G P v₁)).map
          (Rat.cast : ℚ → ℝ)).sort (· ≤ ·) :=
        Multiset.map_sort (r := (· ≤ ·)) (r' := (· ≤ ·)) (Rat.cast : ℚ → ℝ)
          ((Finset.univ : Finset V).val.map (rsvpPairSigQ G P v₁))
          (fun a _ b _ ↦ Rat.cast_le.symm)
    _ = ((Finset.univ : Finset V).val.map (rsvpPairSig G P v₁)).sort (· ≤ ·) := by
        rw [Multiset.map_map]
        rfl

theorem rsvpVertexSig_sorted [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) (v₁ : V) :
    (rsvpVertexSig G P v₁).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

theorem rsvpVertexSig_length [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) (v₁ : V) :
    (rsvpVertexSig G P v₁).length = Fintype.card V := by
  rw [rsvpVertexSig, Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ]

theorem rsvpVertexSig_coe_multiset [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) (v₁ : V) :
    (rsvpVertexSig G P v₁ : Multiset ℝ) =
      (Finset.univ : Finset V).val.map (rsvpPairSig G P v₁) :=
  Multiset.sort_eq _ _

theorem rsvpVertexSig_eq_iff_q [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {P : ℕ → ℕ} {v₁ : V₁} {v₂ : V₂} :
    rsvpVertexSig G₁ P v₁ = rsvpVertexSig G₂ P v₂ ↔
      rsvpVertexSigQ G₁ P v₁ = rsvpVertexSigQ G₂ P v₂ := by
  rw [rsvpVertexSig_eq_map_cast, rsvpVertexSig_eq_map_cast]
  exact (List.map_injective_iff.mpr Rat.cast_injective).eq_iff

/-! ### Step 5: Graph certificates and isomorphism test equivalence -/

/-- Exact rational RSVP graph certificate `𝒞_ℚ(G)` as the multiset of vertex signatures. -/
noncomputable def rsvpCertificateQ [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) :
    Multiset (List ℚ) :=
  (Finset.univ : Finset V).val.map (rsvpVertexSigQ G P)

/-- The RSVP graph certificate `𝒞(G) = {𝕊(v) | v ∈ V}` (`main.tex:265-266`) as the multiset of
sorted real-valued vertex signatures. -/
noncomputable def rsvpCertificate [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) :
    Multiset (List ℝ) :=
  (Finset.univ : Finset V).val.map (rsvpVertexSig G P)

/-- Two finite graphs have equivalent RSVP certificates (`𝒞(G₁) ≡ 𝒞(G₂)`, `main.tex:268-272,
304`). -/
def rsvpEquivalent [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (P : ℕ → ℕ) : Prop :=
  rsvpCertificate G₁ P = rsvpCertificate G₂ P

theorem rsvpEquivalent_iff [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {P : ℕ → ℕ} :
    rsvpEquivalent G₁ G₂ P ↔ rsvpCertificate G₁ P = rsvpCertificate G₂ P :=
  Iff.rfl

theorem rsvpCertificateQ_eq_map [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) :
    rsvpCertificateQ G P = (Finset.univ : Finset V).val.map (rsvpVertexSigQ G P) := by
  rw [rsvpCertificateQ]

theorem rsvpCertificateQ_eq_of_equiv [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {P : ℕ → ℕ} (e : V₁ ≃ V₂)
    (he : ∀ v, rsvpVertexSigQ G₂ P (e v) = rsvpVertexSigQ G₁ P v) :
    rsvpCertificateQ G₁ P = rsvpCertificateQ G₂ P := by
  symm
  rw [rsvpCertificateQ, rsvpCertificateQ, ← Finset.map_univ_equiv e, Finset.map_val,
    Multiset.map_map]
  exact congrArg (Multiset.map · (Finset.univ : Finset V₁).val) (funext he)

theorem rsvpCertificate_eq_map_cast [Fintype V] (G : SimpleGraph V) (P : ℕ → ℕ) :
    rsvpCertificate G P =
      (rsvpCertificateQ G P).map (List.map (Rat.cast : ℚ → ℝ)) := by
  rw [rsvpCertificate, rsvpCertificateQ, Multiset.map_map]
  refine congrArg (Multiset.map · (Finset.univ : Finset V).val) ?_
  funext v
  exact rsvpVertexSig_eq_map_cast G P v

theorem rsvpCertificate_eq_iff_q [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {P : ℕ → ℕ} :
    rsvpCertificate G₁ P = rsvpCertificate G₂ P ↔
      rsvpCertificateQ G₁ P = rsvpCertificateQ G₂ P := by
  rw [rsvpCertificate_eq_map_cast, rsvpCertificate_eq_map_cast]
  have hinj : Function.Injective (List.map (Rat.cast : ℚ → ℝ)) :=
    List.map_injective_iff.mpr Rat.cast_injective
  exact (Multiset.map_injective hinj).eq_iff

/-- **Step 5 bijection equivalence (`main.tex:268-272`)**: two graphs have identical RSVP
certificates if and only if there exists a bijection `π : V₁ ≃ V₂` matching every vertex of `G₁`
to a vertex of `G₂` with the same RSVP signature. -/
theorem rsvpEquivalent_iff_exists_equiv [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {P : ℕ → ℕ} :
    rsvpEquivalent G₁ G₂ P ↔
      ∃ π : V₁ ≃ V₂, ∀ v, rsvpVertexSig G₂ P (π v) = rsvpVertexSig G₁ P v :=
  (Equiv.exists_apply_eq_iff_map_univ_eq (f := rsvpVertexSig G₁ P)
    (g := rsvpVertexSig G₂ P)).symm

end Papers.arxiv_2409_20157
