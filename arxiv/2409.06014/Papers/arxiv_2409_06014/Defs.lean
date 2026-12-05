module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Zhiyi Huang, "Robust Max
   Selection", arXiv:2409.06014, https://arxiv.org/abs/2409.06014. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.RandomizedCost
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Robust Max Selection: Core Model and Definitions

This module formalizes the adversarial comparison model of Trung Dang and Zhiyi Huang,
*"Robust Max Selection"* (`arXiv:2409.06014`, Section 2.1).

## Main definitions

* `Pair n`: unordered pairs `{u, v}` of distinct indices in `Fin n`, canonically stored with
  `fst < snd`.
* `CompGraph n`: complete directed comparison graph (tournament) on `Fin n`, represented as a
  Boolean assignment `Pair n → Bool` where `true` denotes `fst → snd` (`snd` larger than `fst`)
  and `false` denotes `snd → fst` (`fst` larger than `snd`).
* `CompGraph.gt`, `CompGraph.inDeg`, `CompGraph.rank`: pairwise comparison relation and the
  number of elements larger than a given element (`r_i` in the paper).
* `Instance n k`: a comparison graph together with a set of `k` corrupted elements whose
  complement forms a complete directed acyclic graph (equivalently, a transitive tournament).
* `Instance.max`: the unique uncorrupted maximum element of an `Instance n k` (for `k < n`).
* `DetAlg n`, `RandAlg n`, `robustMaxCost`: deterministic and randomized comparison-query
  algorithms modeled directly via `Cslib.DecisionTree`, `PMF`, and `Cslib.RandomizedCost`.

## Main results

* `Instance.existsUnique_max`: existence and uniqueness of the uncorrupted maximum for `k < n`.
* `Instance.ofAcyclic`: equivalence between acyclicity and transitivity on the uncorrupted set.
* `Instance.rank_max_le` and `Instance.card_filter_rank_le_le`: rank bounds for the maximum and
  for all elements of rank at most `k`.
-/

public section

namespace Papers.arxiv_2409_06014

open Cslib

/-- A canonical unordered pair of distinct elements of `Fin n`, stored as `fst < snd`. -/
@[ext]
structure Pair (n : ℕ) where
  /-- The smaller index in the pair. -/
  fst : Fin n
  /-- The larger index in the pair. -/
  snd : Fin n
  /-- Strict ordering invariant ensuring uniqueness of representation. -/
  lt : fst < snd
  deriving DecidableEq

/-- Equivalence between `Pair n` and ordered pairs `(u, v)` with `u < v`. -/
@[expose]
def Pair.equivSubtype (n : ℕ) : Pair n ≃ { p : Fin n × Fin n // p.1 < p.2 } where
  toFun p := ⟨(p.fst, p.snd), p.lt⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Fintype (Pair n) :=
  Fintype.ofEquiv { p : Fin n × Fin n // p.1 < p.2 } (Pair.equivSubtype n).symm

/-- Construct the canonical pair corresponding to two distinct elements `u ≠ v`. -/
@[expose]
def Pair.ofNe {n : ℕ} {u v : Fin n} (h : u ≠ v) : Pair n :=
  if hlt : u < v then ⟨u, v, hlt⟩
  else ⟨v, u, lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

/-- The two-element set of endpoints of a pair. -/
@[expose]
def Pair.endpoints {n : ℕ} (p : Pair n) : Finset (Fin n) :=
  {p.fst, p.snd}

theorem Pair.ofNe_lt {n : ℕ} {u v : Fin n} (h : u < v) :
    Pair.ofNe (ne_of_lt h) = ⟨u, v, h⟩ := by
  simp [Pair.ofNe, h]

theorem Pair.ofNe_gt {n : ℕ} {u v : Fin n} (h : v < u) :
    Pair.ofNe (ne_of_gt h) = ⟨v, u, h⟩ := by
  simp [Pair.ofNe, not_lt.mpr (le_of_lt h)]

theorem Pair.ofNe_symm {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    Pair.ofNe h = Pair.ofNe h.symm := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [Pair.ofNe, hlt, not_lt.mpr (le_of_lt hlt)]
  · simp [Pair.ofNe, hgt, not_lt.mpr (le_of_lt hgt)]

theorem Pair.fst_ne_snd {n : ℕ} (p : Pair n) : p.fst ≠ p.snd :=
  ne_of_lt p.lt

theorem Pair.ofNe_fst_snd {n : ℕ} (p : Pair n) :
    Pair.ofNe p.fst_ne_snd = p := by
  ext <;> simp [Pair.ofNe, p.lt]

theorem Pair.mem_endpoints_iff {n : ℕ} {p : Pair n} {u : Fin n} :
    u ∈ p.endpoints ↔ u = p.fst ∨ u = p.snd := by
  simp [Pair.endpoints]

theorem Pair.endpoints_ofNe {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    (Pair.ofNe h).endpoints = {u, v} := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [Pair.ofNe, Pair.endpoints, hlt]
  · simp [Pair.ofNe, Pair.endpoints, not_lt.mpr (le_of_lt hgt), Finset.pair_comm]

theorem Pair.card_endpoints {n : ℕ} (p : Pair n) : p.endpoints.card = 2 := by
  rw [Pair.endpoints, Finset.card_pair p.fst_ne_snd]

/-- A complete directed comparison graph (tournament) on `Fin n`.
For `p : Pair n`, `G p = true` means `p.snd` is larger than `p.fst` (edge `p.fst → p.snd`),
and `G p = false` means `p.fst` is larger than `p.snd` (edge `p.snd → p.fst`). -/
public abbrev CompGraph (n : ℕ) := Pair n → Bool

/-- `G.gt u v` holds when element `u` is larger than element `v` in the comparison graph `G`
(edge `v → u`). -/
@[expose]
def CompGraph.gt {n : ℕ} (G : CompGraph n) (u v : Fin n) : Prop :=
  if hlt : u < v then G ⟨u, v, hlt⟩ = false
  else if hgt : v < u then G ⟨v, u, hgt⟩ = true
  else False

instance {n : ℕ} (G : CompGraph n) : DecidableRel G.gt := fun u v ↦ by
  unfold CompGraph.gt
  infer_instance

theorem CompGraph.gt_irrefl {n : ℕ} (G : CompGraph n) (u : Fin n) : ¬ G.gt u u := by
  simp [CompGraph.gt]

theorem CompGraph.gt_of_lt_iff {n : ℕ} (G : CompGraph n) {u v : Fin n} (h : u < v) :
    G.gt u v ↔ G ⟨u, v, h⟩ = false := by
  simp [CompGraph.gt, h]

theorem CompGraph.gt_of_gt_iff {n : ℕ} (G : CompGraph n) {u v : Fin n} (h : v < u) :
    G.gt u v ↔ G ⟨v, u, h⟩ = true := by
  simp [CompGraph.gt, h, not_lt.mpr (le_of_lt h)]

theorem CompGraph.gt_asymm {n : ℕ} {G : CompGraph n} {u v : Fin n} (h : G.gt u v) :
    ¬ G.gt v u := by
  by_cases hlt : u < v
  · rw [CompGraph.gt_of_lt_iff G hlt] at h
    rw [CompGraph.gt_of_gt_iff G hlt]
    simp [h]
  · by_cases hgt : v < u
    · rw [CompGraph.gt_of_gt_iff G hgt] at h
      rw [CompGraph.gt_of_lt_iff G hgt]
      simp [h]
    · have heq : u = v := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst heq
      exact G.gt_irrefl u

theorem CompGraph.gt_ne {n : ℕ} {G : CompGraph n} {u v : Fin n} (h : G.gt u v) : u ≠ v := by
  intro heq
  subst heq
  exact G.gt_irrefl u h

theorem CompGraph.gt_or_gt_of_ne {n : ℕ} (G : CompGraph n) {u v : Fin n} (h : u ≠ v) :
    G.gt u v ∨ G.gt v u := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [CompGraph.gt_of_lt_iff G hlt, CompGraph.gt_of_gt_iff G hlt]
    cases G ⟨u, v, hlt⟩ <;> simp
  · rw [CompGraph.gt_of_gt_iff G hgt, CompGraph.gt_of_lt_iff G hgt]
    cases G ⟨v, u, hgt⟩ <;> simp

theorem CompGraph.not_gt_iff_gt_of_ne {n : ℕ} (G : CompGraph n) {u v : Fin n} (h : u ≠ v) :
    ¬ G.gt u v ↔ G.gt v u := by
  constructor
  · intro hnot
    exact (G.gt_or_gt_of_ne h).resolve_left hnot
  · exact G.gt_asymm

theorem CompGraph.gt_congr_of_pair_eq {n : ℕ} {G G' : CompGraph n} {u v : Fin n}
    (h : u ≠ v) (hpair : G (Pair.ofNe h) = G' (Pair.ofNe h)) :
    G.gt u v ↔ G'.gt u v := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [Pair.ofNe_lt hlt] at hpair
    rw [CompGraph.gt_of_lt_iff G hlt, CompGraph.gt_of_lt_iff G' hlt, hpair]
  · rw [Pair.ofNe_gt hgt] at hpair
    rw [CompGraph.gt_of_gt_iff G hgt, CompGraph.gt_of_gt_iff G' hgt, hpair]

theorem CompGraph.ext_gt {n : ℕ} {G G' : CompGraph n}
    (h : ∀ u v : Fin n, G.gt u v ↔ G'.gt u v) : G = G' := by
  funext p
  have hiff := h p.snd p.fst
  rw [CompGraph.gt_of_gt_iff G p.lt, CompGraph.gt_of_gt_iff G' p.lt] at hiff
  cases hG : G p <;> cases hG' : G' p <;> simp_all

/-- Number of elements in `S` that are larger than `u` in comparison graph `G`. -/
def CompGraph.inDeg {n : ℕ} (G : CompGraph n) (S : Finset (Fin n)) (u : Fin n) : ℕ :=
  (S.filter fun v ↦ G.gt v u).card

/-- Global rank `r_u` of element `u` in `G`: the number of elements in `Fin n` larger than `u`. -/
def CompGraph.rank {n : ℕ} (G : CompGraph n) (u : Fin n) : ℕ :=
  G.inDeg Finset.univ u

theorem CompGraph.inDeg_eq_card_filter {n : ℕ} (G : CompGraph n) (S : Finset (Fin n))
    (u : Fin n) : G.inDeg S u = (S.filter fun v ↦ G.gt v u).card := by rfl

theorem CompGraph.rank_eq_inDeg_univ {n : ℕ} (G : CompGraph n) (u : Fin n) :
    G.rank u = G.inDeg Finset.univ u := by rfl

theorem CompGraph.inDeg_mono {n : ℕ} (G : CompGraph n) {S T : Finset (Fin n)} (hST : S ⊆ T)
    (u : Fin n) : G.inDeg S u ≤ G.inDeg T u :=
  Finset.card_le_card (Finset.filter_subset_filter _ hST)

theorem CompGraph.inDeg_le_rank {n : ℕ} (G : CompGraph n) (S : Finset (Fin n)) (u : Fin n) :
    G.inDeg S u ≤ G.rank u :=
  G.inDeg_mono (Finset.subset_univ S) u

theorem CompGraph.inDeg_congr_on {n : ℕ} {G G' : CompGraph n} {S : Finset (Fin n)} {u : Fin n}
    (h : ∀ v ∈ S, G.gt v u ↔ G'.gt v u) : G.inDeg S u = G'.inDeg S u := by
  simp only [CompGraph.inDeg]
  congr 1
  exact Finset.filter_congr h

theorem CompGraph.inDeg_erase_self {n : ℕ} (G : CompGraph n) (S : Finset (Fin n)) (u : Fin n) :
    G.inDeg (S.erase u) u = G.inDeg S u := by
  simp only [CompGraph.inDeg]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hv⟩, hgt⟩
    exact ⟨hv, hgt⟩
  · rintro ⟨hv, hgt⟩
    exact ⟨⟨G.gt_ne hgt, hv⟩, hgt⟩

theorem CompGraph.inDeg_le_card_erase {n : ℕ} (G : CompGraph n) (S : Finset (Fin n))
    (u : Fin n) : G.inDeg S u ≤ (S.erase u).card := by
  rw [← G.inDeg_erase_self S u]
  exact Finset.card_filter_le _ _

/-- Handshaking identity for tournaments: twice the sum of in-degrees on `S` equals
`|S| * (|S| - 1)`. -/
theorem CompGraph.two_mul_sum_inDeg {n : ℕ} (G : CompGraph n) (S : Finset (Fin n)) :
    2 * ∑ u ∈ S, G.inDeg S u = S.card * (S.card - 1) := by
  have hpair : ∀ u ∈ S, ∀ v ∈ S,
      (if G.gt v u then (1 : ℕ) else 0) + (if G.gt u v then 1 else 0) =
      if u = v then 0 else 1 := by
    intro u _ v _
    by_cases huv : u = v
    · subst huv
      simp [G.gt_irrefl]
    · rcases G.gt_or_gt_of_ne huv with h1 | h2
      · simp [huv, h1, G.gt_asymm h1]
      · simp [huv, h2, G.gt_asymm h2]
  have hsum : (∑ u ∈ S, G.inDeg S u) + (∑ u ∈ S, G.inDeg S u) =
      ∑ u ∈ S, ∑ v ∈ S, ((if G.gt v u then (1 : ℕ) else 0) +
        (if G.gt u v then 1 else 0)) := by
    have h1 : ∑ u ∈ S, G.inDeg S u = ∑ u ∈ S, ∑ v ∈ S, if G.gt v u then (1 : ℕ) else 0 := by
      simp only [CompGraph.inDeg, Finset.card_filter]
    have h2 : ∑ u ∈ S, G.inDeg S u = ∑ u ∈ S, ∑ v ∈ S, if G.gt u v then (1 : ℕ) else 0 := by
      rw [h1, Finset.sum_comm]
    rw [congrArg₂ (· + ·) h1 h2]
    simp [Finset.sum_add_distrib]
  have hrhs : ∑ u ∈ S, ∑ v ∈ S, ((if G.gt v u then (1 : ℕ) else 0) +
      (if G.gt u v then 1 else 0)) = S.card * (S.card - 1) := by
    calc ∑ u ∈ S, ∑ v ∈ S, ((if G.gt v u then (1 : ℕ) else 0) + (if G.gt u v then 1 else 0))
        = ∑ u ∈ S, ∑ v ∈ S, (if u = v then (0 : ℕ) else 1) := by
          refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hpair u hu v hv
      _ = ∑ u ∈ S, (S.card - 1) := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hfilt : S.filter (fun v ↦ ¬ u = v) = S.erase u := by
            ext v
            simp [eq_comm, and_comm]
          have : ∑ v ∈ S, (if u = v then (0 : ℕ) else 1) = (S.erase u).card := by
            rw [← hfilt, Finset.card_filter]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases h : u = v <;> simp [h]
          rw [this, Finset.card_erase_of_mem hu]
      _ = S.card * (S.card - 1) := by simp
  omega

/-- Pigeonhole lemma for tournaments: any set `S` of size `2 * k + 2` contains an element
that is smaller than at least `k + 1` other elements of `S`. -/
theorem CompGraph.exists_inDeg_ge {n k : ℕ} (G : CompGraph n) {S : Finset (Fin n)}
    (hcard : S.card = 2 * k + 2) : ∃ u ∈ S, k + 1 ≤ G.inDeg S u := by
  by_contra h
  push Not at h
  have hle : ∑ u ∈ S, G.inDeg S u ≤ ∑ _u ∈ S, k := by
    refine Finset.sum_le_sum fun u hu ↦ ?_
    exact Nat.lt_succ_iff.mp (h u hu)
  have htwo := G.two_mul_sum_inDeg S
  simp only [Finset.sum_const, smul_eq_mul, hcard] at hle htwo
  have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
  rw [hsub] at htwo
  nlinarith

/-- The canonical transitive comparison graph where `v` is larger than `u` iff `u < v`. -/
@[expose]
def CompGraph.transitive (n : ℕ) : CompGraph n :=
  fun _ ↦ true

theorem CompGraph.transitive_apply {n : ℕ} (p : Pair n) :
    CompGraph.transitive n p = true := rfl

theorem CompGraph.transitive_gt_iff {n : ℕ} (u v : Fin n) :
    (CompGraph.transitive n).gt u v ↔ v < u := by
  by_cases hlt : u < v
  · rw [CompGraph.gt_of_lt_iff _ hlt]
    simp [CompGraph.transitive, not_lt.mpr (le_of_lt hlt)]
  · by_cases hgt : v < u
    · rw [CompGraph.gt_of_gt_iff _ hgt]
      simp [CompGraph.transitive, hgt]
    · have heq : u = v := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst heq
      simp [CompGraph.gt_irrefl]

theorem CompGraph.transitive_rank {n : ℕ} (u : Fin n) :
    (CompGraph.transitive n).rank u = n - 1 - u.val := by
  rw [CompGraph.rank_eq_inDeg_univ, CompGraph.inDeg_eq_card_filter]
  have heq : (Finset.univ.filter fun v : Fin n ↦ (CompGraph.transitive n).gt v u) =
      (Finset.Ioo u.val n).attach.map
        ⟨fun x ↦ ⟨x.1, (Finset.mem_Ioo.mp x.2).2⟩,
         fun a b h ↦ Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, CompGraph.transitive_gt_iff,
      Finset.mem_map, Finset.mem_attach, true_and]
    constructor
    · intro hv
      exact ⟨⟨v.val, Finset.mem_Ioo.mpr ⟨hv, v.isLt⟩⟩, Fin.ext rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact (Finset.mem_Ioo.mp hx).1
  rw [heq, Finset.card_map, Finset.card_attach, Nat.card_Ioo]
  omega

/-- A valid instance of the Robust Max Selection problem with `n` elements and `k` corrupted
elements: the comparison graph induced on the `n - k` uncorrupted elements is transitive
(equivalently, a complete directed acyclic graph). -/
@[ext]
structure Instance (n k : ℕ) where
  /-- The full pairwise comparison graph on `Fin n`. -/
  graph : CompGraph n
  /-- The set of `k` corrupted elements. -/
  corrupted : Finset (Fin n)
  /-- Exactly `k` elements are corrupted. -/
  card_corrupted : corrupted.card = k
  /-- The induced tournament on the uncorrupted elements is transitive (acyclic). -/
  uncorrupted_trans : ∀ u ∉ corrupted, ∀ v ∉ corrupted, ∀ w ∉ corrupted,
    graph.gt u v → graph.gt v w → graph.gt u w

/-- A tournament on `corruptedᶜ` with no directed 3-cycles (in particular any acyclic tournament)
is transitive and hence yields a valid `Instance n k`. -/
def Instance.ofNoThreeCycle {n k : ℕ} (G : CompGraph n) (C : Finset (Fin n))
    (hcard : C.card = k)
    (hno3 : ∀ u ∉ C, ∀ v ∉ C, ∀ w ∉ C, ¬ (G.gt u v ∧ G.gt v w ∧ G.gt w u)) :
    Instance n k where
  graph := G
  corrupted := C
  card_corrupted := hcard
  uncorrupted_trans := by
    intro u hu v hv w hw huv hvw
    have huw : u ≠ w := by
      intro heq
      subst heq
      exact G.gt_asymm huv hvw
    by_contra hnot
    have hwu : G.gt w u := (G.not_gt_iff_gt_of_ne huw).mp hnot
    exact hno3 u hu v hv w hw ⟨huv, hvw, hwu⟩

/-- Conversely, every valid `Instance n k` has no directed 3-cycles on its uncorrupted elements. -/
theorem Instance.no_three_cycle {n k : ℕ} (I : Instance n k) {u v w : Fin n}
    (hu : u ∉ I.corrupted) (hv : v ∉ I.corrupted) (hw : w ∉ I.corrupted) :
    ¬ (I.graph.gt u v ∧ I.graph.gt v w ∧ I.graph.gt w u) := by
  rintro ⟨huv, hvw, hwu⟩
  exact I.graph.gt_asymm (I.uncorrupted_trans u hu v hv w hw huv hvw) hwu

/-- The set of uncorrupted elements of an instance. -/
def Instance.uncorrupted {n k : ℕ} (I : Instance n k) : Finset (Fin n) :=
  I.corruptedᶜ

theorem Instance.mem_uncorrupted_iff {n k : ℕ} (I : Instance n k) {u : Fin n} :
    u ∈ I.uncorrupted ↔ u ∉ I.corrupted := by
  simp [Instance.uncorrupted]

theorem Instance.card_uncorrupted {n k : ℕ} (I : Instance n k) :
    I.uncorrupted.card = n - k := by
  rw [Instance.uncorrupted, Finset.card_compl, Fintype.card_fin, I.card_corrupted]

theorem Instance.uncorrupted_nonempty {n k : ℕ} (I : Instance n k) (hkn : k < n) :
    I.uncorrupted.Nonempty := by
  rw [← Finset.card_pos, I.card_uncorrupted]
  omega

/-- Every nonempty subset of uncorrupted elements has a unique maximum under `I.graph.gt`. -/
theorem Instance.exists_max_on_subset {n k : ℕ} (I : Instance n k) {U : Finset (Fin n)}
    (hU : U ⊆ I.uncorrupted) (hne : U.Nonempty) :
    ∃ m ∈ U, ∀ u ∈ U, u ≠ m → I.graph.gt m u := by
  classical
  induction U using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have hsU : s ⊆ I.uncorrupted := fun x hx ↦ hU (Finset.mem_insert_of_mem hx)
      obtain ⟨m, hm, hmmax⟩ := ih hsU hs
      have ham : a ≠ m := fun h ↦ ha (h ▸ hm)
      have ha_unc : a ∉ I.corrupted := (I.mem_uncorrupted_iff).mp (hU (Finset.mem_insert_self a s))
      have hm_unc : m ∉ I.corrupted :=
        (I.mem_uncorrupted_iff).mp (hU (Finset.mem_insert_of_mem hm))
      rcases I.graph.gt_or_gt_of_ne ham with ha_gt | hm_gt
      · refine ⟨a, Finset.mem_insert_self a s, fun u hu hua ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hus
        · exact (hua rfl).elim
        · by_cases hum : u = m
          · exact hum ▸ ha_gt
          · have hu_unc : u ∉ I.corrupted := (I.mem_uncorrupted_iff).mp (hsU hus)
            exact I.uncorrupted_trans a ha_unc m hm_unc u hu_unc ha_gt (hmmax u hus hum)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun u hu hum ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hus
        · exact hm_gt
        · exact hmmax u hus hum
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun u hu hua ↦ (hua (Finset.mem_singleton.mp hu)).elim⟩

/-- Existence and uniqueness of the uncorrupted maximum whenever `k < n`. -/
theorem Instance.existsUnique_max {n k : ℕ} (I : Instance n k) (hkn : k < n) :
    ∃! m : Fin n, m ∉ I.corrupted ∧ ∀ u ∉ I.corrupted, u ≠ m → I.graph.gt m u := by
  obtain ⟨m, hmU, hmmax⟩ :=
    I.exists_max_on_subset (Finset.Subset.refl I.uncorrupted) (I.uncorrupted_nonempty hkn)
  refine ⟨m, ⟨(I.mem_uncorrupted_iff).mp hmU,
    fun u hu hum ↦ hmmax u ((I.mem_uncorrupted_iff).mpr hu) hum⟩, ?_⟩
  rintro m' ⟨hm'_unc, hm'_max⟩
  by_contra hne
  exact I.graph.gt_asymm (hmmax m' ((I.mem_uncorrupted_iff).mpr hm'_unc) hne)
    (hm'_max m ((I.mem_uncorrupted_iff).mp hmU) (Ne.symm hne))

/-- The unique uncorrupted maximum element of an instance `I : Instance n k` with `k < n`. -/
noncomputable def Instance.max {n k : ℕ} (I : Instance n k) (hkn : k < n) : Fin n :=
  (I.existsUnique_max hkn).choose

theorem Instance.max_not_mem_corrupted {n k : ℕ} (I : Instance n k) (hkn : k < n) :
    I.max hkn ∉ I.corrupted :=
  (I.existsUnique_max hkn).choose_spec.1.1

theorem Instance.max_gt_uncorrupted {n k : ℕ} (I : Instance n k) (hkn : k < n)
    {u : Fin n} (hu : u ∉ I.corrupted) (hne : u ≠ I.max hkn) :
    I.graph.gt (I.max hkn) u :=
  (I.existsUnique_max hkn).choose_spec.1.2 u hu hne

theorem Instance.eq_max_of_gt_uncorrupted {n k : ℕ} (I : Instance n k) (hkn : k < n)
    {m : Fin n} (hm : m ∉ I.corrupted) (hgt : ∀ u ∉ I.corrupted, u ≠ m → I.graph.gt m u) :
    m = I.max hkn :=
  (I.existsUnique_max hkn).choose_spec.2 m ⟨hm, hgt⟩

/-- On any subset `S`, at most `k` elements of `S` can be larger than the uncorrupted maximum. -/
theorem Instance.inDeg_max_le {n k : ℕ} (I : Instance n k) (hkn : k < n) (S : Finset (Fin n)) :
    I.graph.inDeg S (I.max hkn) ≤ k := by
  calc I.graph.inDeg S (I.max hkn)
      = (S.filter fun v ↦ I.graph.gt v (I.max hkn)).card := rfl
    _ ≤ I.corrupted.card := by
        refine Finset.card_le_card fun v hv ↦ ?_
        have hgt : I.graph.gt v (I.max hkn) := (Finset.mem_filter.mp hv).2
        by_contra hnot
        have hne : v ≠ I.max hkn := I.graph.gt_ne hgt
        exact I.graph.gt_asymm hgt (I.max_gt_uncorrupted hkn hnot hne)
    _ = k := I.card_corrupted

/-- The global rank `r_m` of the uncorrupted maximum is at most `k`. -/
theorem Instance.rank_max_le {n k : ℕ} (I : Instance n k) (hkn : k < n) :
    I.graph.rank (I.max hkn) ≤ k :=
  I.inDeg_max_le hkn Finset.univ

/-- Any subset `S` of uncorrupted elements has an element with at least `|S| - 1` larger elements
in `S`, so at most `t` uncorrupted elements can have fewer than `t` uncorrupted elements larger
than them. -/
theorem Instance.card_uncorrupted_inDeg_lt_le {n k : ℕ} (I : Instance n k)
    (U : Finset (Fin n)) (hU : U ⊆ I.uncorrupted) (t : ℕ) :
    (U.filter fun u ↦ I.graph.inDeg U u < t).card ≤ t := by
  classical
  have hstep : ∀ A : Finset (Fin n), A ⊆ U →
      A.Nonempty → ∃ m ∈ A, (A.card - 1) ≤ I.graph.inDeg U m := by
    intro A hAU hAne
    -- Find the minimum element of A under I.graph.gt by induction on A.
    induction A using Finset.induction_on with
    | empty => simp at hAne
    | @insert a s ha ih =>
      by_cases hs : s.Nonempty
      · have hsU : s ⊆ U := fun x hx ↦ hAU (Finset.mem_insert_of_mem hx)
        have haU : a ∈ U := hAU (Finset.mem_insert_self a s)
        -- Find element of `insert a s` losing to all others in `insert a s`.
        have hmin : ∃ b ∈ insert a s, ∀ x ∈ insert a s, x ≠ b → I.graph.gt x b := by
          -- Induct on any finite subset of uncorrupted elements to get a minimum.
          clear ih
          generalize hT : insert a s = T
          have hTU : T ⊆ I.uncorrupted := fun x hx ↦ hU (hAU (hT ▸ hx))
          have hTne : T.Nonempty := hT ▸ Finset.insert_nonempty a s
          clear hT
          induction T using Finset.induction_on with
          | empty => simp at hTne
          | @insert x r hx ihT =>
            by_cases hr : r.Nonempty
            · have hrU : r ⊆ I.uncorrupted := fun y hy ↦ hTU (Finset.mem_insert_of_mem hy)
              obtain ⟨b, hb, hbmin⟩ := ihT hrU hr
              have hxb : x ≠ b := fun h ↦ hx (h ▸ hb)
              have hx_unc : x ∉ I.corrupted :=
                (I.mem_uncorrupted_iff).mp (hTU (Finset.mem_insert_self x r))
              have hb_unc : b ∉ I.corrupted :=
                (I.mem_uncorrupted_iff).mp (hTU (Finset.mem_insert_of_mem hb))
              rcases I.graph.gt_or_gt_of_ne hxb with hx_gt | hb_gt
              · refine ⟨b, Finset.mem_insert_of_mem hb, fun y hy hyb ↦ ?_⟩
                rcases Finset.mem_insert.mp hy with rfl | hyr
                · exact hx_gt
                · exact hbmin y hyr hyb
              · refine ⟨x, Finset.mem_insert_self x r, fun y hy hyx ↦ ?_⟩
                rcases Finset.mem_insert.mp hy with rfl | hyr
                · exact (hyx rfl).elim
                · by_cases hyb : y = b
                  · exact hyb ▸ hb_gt
                  · have hy_unc : y ∉ I.corrupted := (I.mem_uncorrupted_iff).mp (hrU hyr)
                    exact I.uncorrupted_trans y hy_unc b hb_unc x hx_unc (hbmin y hyr hyb) hb_gt
            · rw [Finset.not_nonempty_iff_eq_empty] at hr
              subst hr
              exact ⟨x, Finset.mem_singleton_self x,
                fun y hy hyx ↦ (hyx (Finset.mem_singleton.mp hy)).elim⟩
        obtain ⟨b, hb, hbmin⟩ := hmin
        refine ⟨b, hb, ?_⟩
        have hsub : (insert a s).erase b ⊆ U.filter fun v ↦ I.graph.gt v b := by
          intro v hv
          rw [Finset.mem_erase] at hv
          rw [Finset.mem_filter]
          exact ⟨hAU hv.2, hbmin v hv.2 hv.1⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hb] at hcard
        exact hcard
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        exact ⟨a, Finset.mem_singleton_self a, by simp⟩
  set A := U.filter fun u ↦ I.graph.inDeg U u < t
  by_contra hgt
  push Not at hgt
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨m, hmA, hdeg⟩ := hstep A (Finset.filter_subset _ U) hAne
  have hlt : I.graph.inDeg U m < t := (Finset.mem_filter.mp hmA).2
  omega

/-- On any subset `X`, the number of elements in `X` with `inDeg X u ≤ r` is at most
`min X.card (k + r + 1)`. -/
theorem Instance.card_filter_inDeg_le_le {n k : ℕ} (I : Instance n k) (X : Finset (Fin n))
    (r : ℕ) : (X.filter fun u ↦ I.graph.inDeg X u ≤ r).card ≤ min X.card (k + r + 1) := by
  refine le_min (Finset.card_filter_le _ _) ?_
  set U := X ∩ I.uncorrupted
  have hUsub : U ⊆ I.uncorrupted := Finset.inter_subset_right
  have hUsubX : U ⊆ X := Finset.inter_subset_left
  have hsplit : X.filter (fun u ↦ I.graph.inDeg X u ≤ r) ⊆
      I.corrupted ∪ U.filter (fun u ↦ I.graph.inDeg U u < r + 1) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    by_cases hcor : u ∈ I.corrupted
    · exact Finset.mem_union_left _ hcor
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ?_)
      refine ⟨Finset.mem_inter.mpr ⟨hu.1, (I.mem_uncorrupted_iff).mpr hcor⟩, ?_⟩
      exact Nat.lt_succ_of_le (le_trans (I.graph.inDeg_mono hUsubX u) hu.2)
  calc (X.filter fun u ↦ I.graph.inDeg X u ≤ r).card
      ≤ (I.corrupted ∪ U.filter fun u ↦ I.graph.inDeg U u < r + 1).card :=
        Finset.card_le_card hsplit
    _ ≤ I.corrupted.card + (U.filter fun u ↦ I.graph.inDeg U u < r + 1).card :=
        Finset.card_union_le _ _
    _ ≤ k + (r + 1) := by
        rw [I.card_corrupted]
        exact Nat.add_le_add_left (I.card_uncorrupted_inDeg_lt_le U hUsub (r + 1)) k
    _ = k + r + 1 := by omega

/-- At most `min n (2 * k + 1)` elements have global rank at most `k`. -/
theorem Instance.card_filter_rank_le_le {n k : ℕ} (I : Instance n k) :
    (Finset.univ.filter fun u ↦ I.graph.rank u ≤ k).card ≤ min n (2 * k + 1) := by
  have h := I.card_filter_inDeg_le_le Finset.univ k
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have hfilt : (Finset.univ.filter fun u ↦ I.graph.rank u ≤ k) =
      (Finset.univ.filter fun u ↦ I.graph.inDeg Finset.univ u ≤ k) := by
    ext u
    simp [CompGraph.rank_eq_inDeg_univ]
  rw [hfilt]
  omega

/-- A canonical valid instance on the transitive graph, with `{0, ..., k-1}` corrupted. -/
def Instance.transitive (n k : ℕ) (hkn : k ≤ n) : Instance n k where
  graph := CompGraph.transitive n
  corrupted := Finset.univ.filter fun i : Fin n ↦ i.val < k
  card_corrupted := by
    have heq : (Finset.univ.filter fun i : Fin n ↦ i.val < k) =
        (Finset.range k).attach.map
          ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hkn⟩,
           fun a b h ↦ Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, true_and]
      constructor
      · intro hi
        exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, Fin.ext rfl⟩
      · rintro ⟨⟨v, hv⟩, rfl⟩
        exact Finset.mem_range.mp hv
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  uncorrupted_trans := by
    intro u _ v _ w _ huv hvw
    rw [CompGraph.transitive_gt_iff] at huv hvw ⊢
    exact lt_trans hvw huv

theorem Instance.transitive_graph (n k : ℕ) (hkn : k ≤ n) :
    (Instance.transitive n k hkn).graph = CompGraph.transitive n := by rfl

/-- Deterministic comparison-query algorithm outputting a subset of `Fin n`, modeled directly
using `Cslib.DecisionTree`. -/
public abbrev DetAlg (n : ℕ) := DecisionTree (Pair n) (Finset (Fin n))

/-- Randomized comparison-query algorithm modeled as a probability mass function over
deterministic decision trees. -/
public abbrev RandAlg (n : ℕ) := PMF (DetAlg n)

/-- Predicate stating that a deterministic algorithm always outputs a set of exact size `s`. -/
@[expose]
def DetAlg.OutputsSize {n : ℕ} (t : DetAlg n) (s : ℕ) : Prop :=
  ∀ G : CompGraph n, (t.eval G).card = s

/-- Predicate stating that a deterministic algorithm always outputs a set of size at most `s`. -/
@[expose]
def DetAlg.OutputsSizeLe {n : ℕ} (t : DetAlg n) (s : ℕ) : Prop :=
  ∀ G : CompGraph n, (t.eval G).card ≤ s

/-- Predicate stating that a deterministic algorithm includes the uncorrupted maximum on every
valid instance `I : Instance n k`. -/
@[expose]
def DetAlg.Correct {n : ℕ} (t : DetAlg n) (k : ℕ) (hkn : k < n) : Prop :=
  ∀ I : Instance n k, I.max hkn ∈ t.eval I.graph

/-- Predicate stating that every decision tree in the support of a randomized algorithm outputs a
set of exact size `s`. -/
@[expose]
def RandAlg.OutputsSize {n : ℕ} (μ : RandAlg n) (s : ℕ) : Prop :=
  ∀ t ∈ μ.support, t.OutputsSize s

/-- Predicate stating that every decision tree in the support of a randomized algorithm outputs a
set of size at most `s`. -/
@[expose]
def RandAlg.OutputsSizeLe {n : ℕ} (μ : RandAlg n) (s : ℕ) : Prop :=
  ∀ t ∈ μ.support, t.OutputsSizeLe s

/-- Predicate stating that every decision tree in the support of a randomized algorithm has
query depth at most `q`. -/
@[expose]
def RandAlg.DepthLe {n : ℕ} (μ : RandAlg n) (q : ℕ) : Prop :=
  ∀ t ∈ μ.support, t.depth ≤ q

/-- The probability that a randomized algorithm `μ` outputs a set containing the uncorrupted
maximum of `I`. -/
noncomputable def RandAlg.successProb {n k : ℕ} (μ : RandAlg n) (I : Instance n k)
    (hkn : k < n) : ℝ :=
  (μ.toOuterMeasure {t : DetAlg n | I.max hkn ∈ t.eval I.graph}).toReal

/-- The failure probability that a randomized algorithm `μ` omits the uncorrupted maximum of `I`. -/
noncomputable def RandAlg.failProb {n k : ℕ} (μ : RandAlg n) (I : Instance n k)
    (hkn : k < n) : ℝ :=
  (μ.toOuterMeasure {t : DetAlg n | I.max hkn ∉ t.eval I.graph}).toReal

theorem RandAlg.successProb_eq {n k : ℕ} (μ : RandAlg n) (I : Instance n k) (hkn : k < n) :
    μ.successProb I hkn =
      (μ.toOuterMeasure {t : DetAlg n | I.max hkn ∈ t.eval I.graph}).toReal := by rfl

theorem RandAlg.failProb_eq {n k : ℕ} (μ : RandAlg n) (I : Instance n k) (hkn : k < n) :
    μ.failProb I hkn =
      (μ.toOuterMeasure {t : DetAlg n | I.max hkn ∉ t.eval I.graph}).toReal := by rfl

theorem RandAlg.successProb_add_failProb {n k : ℕ} (μ : RandAlg n) (I : Instance n k)
    (hkn : k < n) : μ.successProb I hkn + μ.failProb I hkn = 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
    {t : DetAlg n | I.max hkn ∈ t.eval I.graph}

theorem RandAlg.successProb_nonneg {n k : ℕ} (μ : RandAlg n) (I : Instance n k)
    (hkn : k < n) : 0 ≤ μ.successProb I hkn :=
  ENNReal.toReal_nonneg

theorem RandAlg.successProb_le_one {n k : ℕ} (μ : RandAlg n) (I : Instance n k)
    (hkn : k < n) : μ.successProb I hkn ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one μ _

theorem RandAlg.successProb_eq_one_sub_failProb {n k : ℕ} (μ : RandAlg n) (I : Instance n k)
    (hkn : k < n) : μ.successProb I hkn = 1 - μ.failProb I hkn := by
  linarith [μ.successProb_add_failProb I hkn]

theorem RandAlg.successProb_pure {n k : ℕ} (t : DetAlg n) (I : Instance n k) (hkn : k < n)
    (hmem : I.max hkn ∈ t.eval I.graph) :
    RandAlg.successProb (PMF.pure t) I hkn = 1 := by
  unfold RandAlg.successProb
  rw [PMF.toOuterMeasure_pure_apply]
  simp [hmem]

/-- The `Cslib.RandomizedCost` instance for Robust Max Selection on `Instance n k`. -/
@[expose]
def robustMaxCost (n k : ℕ) : RandomizedCost (DetAlg n) (Instance n k) (Finset (Fin n)) where
  eval t I := t.eval I.graph
  cost t := t.depth

theorem RandAlg.failProb_eq_errorProb {n k : ℕ} (μ : RandAlg n) (I : Instance n k)
    (hkn : k < n) :
    μ.failProb I hkn =
      (robustMaxCost n k).errorProb μ (fun I S ↦ I.max hkn ∈ S) I := by
  rfl

end Papers.arxiv_2409_06014

end
