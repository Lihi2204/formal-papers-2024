module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, Nidhi Rathi, "Fair Division in a Variable Setting", arXiv:2410.14421,
   https://arxiv.org/abs/2410.14421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.BitString.ShortWords
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Permutation

/-!
# Perfect Matching Reconfiguration (`PMR`) Definition and PSPACE Membership

This file formalizes Definition 5.1 (`PMR`, `main.tex:562-564`) of Chandramouleeswaran,
Nimbhorkar, and Rathi ("Fair Division in a Variable Setting", arXiv:2410.14421):

* `PMRInstance`: an undirected bipartite graph `G = (A ⊔ B, E)` with `|A| = |B| = n`, together
  with initial and target perfect matchings `M₀` and `M*` represented as permutations of `0..n-1`.
* `encPMRInstance`: structural bit encoding of `PMRInstance`.
* `PMRInstance.PMRStep`: a single 4-cycle flip replacing `{(a_i, b_{m(i)}), (a_j, b_{m(j)})}`
  with `{(a_i, b_{m(j)}), (a_j, b_{m(i)})}`.
* `PMRLang`: the `PMR` decision language.
* `pmrLang_mem_PSPACE`: `PMRLang ∈ PSPACE encPMRInstance` (proved unconditionally via Savitch).
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.Complexity
open Cslib.BitString
open _root_.Turing.MultiTapeTM

/-- Explicit finite instance of Perfect Matching Reconfiguration (`PMR`, `main.tex:562-564`):
bipartite graph on `A = {a₀, ..., a_{n-1}}` and `B = {b₀, ..., b_{n-1}}`, edge list `edges` of
pairs `(i, j) ∈ A × B`, initial perfect matching `initial`, and target perfect matching `target`. -/
@[ext]
structure PMRInstance where
  /-- Number of vertices on each side of the bipartition (`|A| = |B| = n`). -/
  n : ℕ
  /-- Edge list `(i, j)` representing edges `(a_i, b_j)`. -/
  edges : List (ℕ × ℕ)
  /-- Initial perfect matching `M₀` (`a_i` matched to `b_{initial[i]}`). -/
  initial : List ℕ
  /-- Target perfect matching `M*` (`a_i` matched to `b_{target[i]}`). -/
  target : List ℕ

/-- Bit encoding of `PMRInstance` via framed lists and binary natural numbers. -/
enc_structure encPMRInstance : PMRInstance where
  n : encNat,
  edges : (encList (encPair encNat encNat)),
  initial : (encList encNat),
  target : (encList encNat)

namespace PMRInstance

/-- A list `m : List ℕ` encodes a perfect matching of `I` iff it is a permutation of `0..I.n-1`
and every pair `(i, m[i])` is an edge of `I`. -/
@[expose] def IsPerfectMatching (I : PMRInstance) (m : List ℕ) : Prop :=
  m.Perm (List.range I.n) ∧ ∀ (i : ℕ) (hi : i < m.length), (i, m[i]) ∈ I.edges

/-- Simplified equivalent form of `IsPerfectMatching` avoiding dependent indexing in callers. -/
theorem isPerfectMatching_iff (I : PMRInstance) (m : List ℕ) :
    I.IsPerfectMatching m ↔
      m.Perm (List.range I.n) ∧
        ∀ (i : ℕ) (hi : i < m.length), (i, m[i]) ∈ I.edges :=
  Iff.rfl

/-- Every entry of a perfect matching lies in `0..I.n-1`. -/
theorem IsPerfectMatching.lt_n {I : PMRInstance} {m : List ℕ} (hm : I.IsPerfectMatching m)
    {x : ℕ} (hx : x ∈ m) : x < I.n :=
  List.mem_range.1 (hm.1.subset hx)

/-- Every perfect matching has length `I.n`. -/
theorem IsPerfectMatching.length_eq {I : PMRInstance} {m : List ℕ} (hm : I.IsPerfectMatching m) :
    m.length = I.n := by
  simpa using hm.1.length_eq

/-- Every perfect matching is duplicate-free (`Nodup`), hence injective on indices. -/
theorem IsPerfectMatching.nodup {I : PMRInstance} {m : List ℕ} (hm : I.IsPerfectMatching m) :
    m.Nodup :=
  hm.1.nodup_iff.2 List.nodup_range

/-- A single 4-cycle flip (`PMR` adjacency, `main.tex:563-566`) between perfect matchings `m1` and
`m2`: two distinct vertices `i ≠ j` swap their `B`-partners while all other edges stay fixed. -/
@[expose] def PMRStep (I : PMRInstance) (m1 m2 : List ℕ) : Prop :=
  I.IsPerfectMatching m1 ∧ I.IsPerfectMatching m2 ∧
    ∃ i j : ℕ, i < I.n ∧ j < I.n ∧
      i ≠ j ∧
      m2.getD i 0 = m1.getD j 0 ∧
      m2.getD j 0 = m1.getD i 0 ∧
      ∀ k < I.n, k ≠ i → k ≠ j → m2.getD k 0 = m1.getD k 0

/-- `PMRStep` is symmetric. -/
theorem PMRStep.symm {I : PMRInstance} {m1 m2 : List ℕ} (h : I.PMRStep m1 m2) :
    I.PMRStep m2 m1 := by
  obtain ⟨h1, h2, i, j, hi, hj, hij, hsw1, hsw2, hrest⟩ := h
  exact ⟨h2, h1, i, j, hi, hj, hij, hsw2.symm, hsw1.symm,
    fun k hk hki hkj => (hrest k hk hki hkj).symm⟩

/-- Structural validity of a `PMRInstance`: all listed edges have endpoints `< n`, and both
`initial` and `target` are perfect matchings. -/
@[expose] def Valid (I : PMRInstance) : Prop :=
  (∀ e ∈ I.edges, e.1 < I.n ∧ e.2 < I.n) ∧
  I.IsPerfectMatching I.initial ∧
  I.IsPerfectMatching I.target

end PMRInstance

/-- **The `PMR` decision language (`main.tex:562-564`)**: valid bipartite `PMR` instances where
`target` is reachable from `initial` by a sequence of 4-cycle flips. -/
@[expose] def PMRLang : Set PMRInstance :=
  {I | I.Valid ∧ Relation.ReflTransGen I.PMRStep I.initial I.target}

namespace PMRInstance

/-! ### Executable Checkers and PSPACE Membership -/

/-- A list of length `n` containing every `j < n` is a permutation of `List.range n`. -/
theorem perm_range_iff_length_and_forall_mem (m : List ℕ) (n : ℕ) :
    m.Perm (List.range n) ↔ m.length = n ∧ ∀ j < n, j ∈ m := by
  constructor
  · intro h
    refine ⟨by simpa using h.length_eq, fun j hj => h.symm.subset (List.mem_range.2 hj)⟩
  · rintro ⟨hlen, hmem⟩
    have hnodup : m.Nodup := by
      -- Since `List.range n ⊆ m` and `(List.range n).Nodup` with equal lengths, `m.Nodup` holds!
      have hsub : List.range n ⊆ m := fun j hj => hmem j (List.mem_range.1 hj)
      have hle : (List.range n).length ≤ m.dedup.length := by
        have hsub' : List.range n ⊆ m.dedup := fun j hj => List.mem_dedup.2 (hsub hj)
        have hf : (List.range n).toFinset ⊆ m.dedup.toFinset :=
          fun x hx => List.mem_toFinset.2 (hsub' (List.mem_toFinset.1 hx))
        have hc := Finset.card_le_card hf
        rw [List.toFinset_card_of_nodup List.nodup_range,
          List.toFinset_card_of_nodup (List.nodup_dedup m)] at hc
        exact hc
      have hdedup : m.dedup.length ≤ m.length := List.Sublist.length_le (List.dedup_sublist m)
      have hEq : m.dedup.length = m.length := by simp at hle; omega
      exact List.dedup_eq_self.1 (List.Sublist.eq_of_length (List.dedup_sublist m) hEq)
    refine (List.perm_ext_iff_of_nodup hnodup List.nodup_range).2 fun x => ?_
    constructor
    · intro hx
      by_contra hnot
      have hlt : (List.range n).toFinset ⊂ m.toFinset := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun y hy =>
          List.mem_toFinset.2 (hmem y (List.mem_range.1 (List.mem_toFinset.1 hy))), ?_⟩
        intro hEq
        have : x ∈ (List.range n).toFinset := hEq ▸ List.mem_toFinset.2 hx
        exact hnot (List.mem_toFinset.1 this)
      have hc := Finset.card_lt_card hlt
      rw [List.toFinset_card_of_nodup List.nodup_range,
        List.toFinset_card_of_nodup hnodup, List.length_range, hlen] at hc
      exact lt_irrefl _ hc
    · intro hx; exact hmem x (List.mem_range.1 hx)

/-- Check `I.IsPerfectMatching m`. -/
@[expose] def checkPM (I : PMRInstance) (m : List ℕ) : Bool :=
  decide (m.length = I.n) &&
    (List.range m.length).all (fun j => m.any fun x => decide (x = j)) &&
    (List.range m.length).all fun i =>
      I.edges.any fun e => decide (e.1 = i) && decide (e.2 = m.getD i 0)

theorem checkPM_eq_true_iff (I : PMRInstance) (m : List ℕ) :
    I.checkPM m = true ↔ I.IsPerfectMatching m := by
  rw [isPerfectMatching_iff, perm_range_iff_length_and_forall_mem]
  simp only [checkPM, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.any_eq_true]
  constructor
  · rintro ⟨⟨hlen, hmem⟩, hedges⟩
    refine ⟨⟨hlen, fun j hj => ?_⟩, fun i hi => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hmem j (by omega)
      exact hx
    · obtain ⟨e, he, h1, h2⟩ := hedges i hi
      rw [List.getD_eq_getElem _ _ hi] at h2
      have : e = (i, m[i]) := Prod.ext h1 h2
      exact this ▸ he
  · rintro ⟨⟨hlen, hmem⟩, hedges⟩
    refine ⟨⟨hlen, fun j hj => ⟨j, hmem j (by omega), rfl⟩⟩, fun i hi => ?_⟩
    refine ⟨(i, m[i]), hedges i hi, rfl, ?_⟩
    rw [List.getD_eq_getElem _ _ hi]

/-- Check `I.PMRStep m1 m2`. -/
@[expose] def checkPMRStep (I : PMRInstance) (m1 m2 : List ℕ) : Bool :=
  I.checkPM m1 && I.checkPM m2 &&
    (List.range m1.length).any fun i =>
      (List.range m1.length).any fun j =>
        decide (i ≠ j) &&
        decide (m2.getD i 0 = m1.getD j 0) &&
        decide (m2.getD j 0 = m1.getD i 0) &&
        (List.range m1.length).all fun k =>
          decide (k = i) || decide (k = j) || decide (m2.getD k 0 = m1.getD k 0)

theorem checkPMRStep_eq_true_iff (I : PMRInstance) (m1 m2 : List ℕ) :
    I.checkPMRStep m1 m2 = true ↔ I.PMRStep m1 m2 := by
  simp only [checkPMRStep, PMRStep, Bool.and_eq_true, checkPM_eq_true_iff, List.any_eq_true,
    List.mem_range, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, i, hi, j, hj, ⟨⟨⟨hij, hs1⟩, hs2⟩, hrest⟩⟩
    have hlen : m1.length = I.n := h1.length_eq
    refine ⟨h1, h2, i, j, by omega, by omega, hij, hs1, hs2, fun k hk hki hkj => ?_⟩
    rcases hrest k (by omega) with (h | h) | h
    · exact absurd h hki
    · exact absurd h hkj
    · exact h
  · rintro ⟨h1, h2, i, j, hi, hj, hij, hs1, hs2, hrest⟩
    have hlen : m1.length = I.n := h1.length_eq
    refine ⟨⟨h1, h2⟩, i, by omega, j, by omega, ⟨⟨⟨hij, hs1⟩, hs2⟩, fun k hk => ?_⟩⟩
    by_cases hki : k = i
    · exact Or.inl (Or.inl hki)
    · by_cases hkj : k = j
      · exact Or.inl (Or.inr hkj)
      · exact Or.inr (hrest k (by omega) hki hkj)

/-- Check `I.Valid`. -/
@[expose] def checkValid (I : PMRInstance) : Bool :=
  I.edges.all (fun e => decide (e.1 < I.n) && decide (e.2 < I.n)) &&
    I.checkPM I.initial && I.checkPM I.target

theorem checkValid_eq_true_iff (I : PMRInstance) : I.checkValid = true ↔ I.Valid := by
  simp [checkValid, Valid, List.all_eq_true, checkPM_eq_true_iff, and_assoc]

/-! ### Polynomial-Time Certificates and Savitch PSPACE Membership -/

private theorem range_nat_polyTime {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (f x)) encIn (encList encNat) := by
  have h1 : ComputableInPolyTime (fun x => (List.range (f x)).map id) encIn (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hf)
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encIn encUnary))
  simpa only [List.map_id] using h1

private theorem checkPM_polyTime :
    ComputableInPolyTime (fun p : PMRInstance × List ℕ => p.1.checkPM p.2)
      (encPair encPMRInstance (encList encNat)) encBool := by
  let encP := encPair encPMRInstance (encList encNat)
  unfold checkPM
  have hlenB : ComputableInPolyTime (fun p : PMRInstance × List ℕ => p.2.length) encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hn : ComputableInPolyTime (fun p : PMRInstance × List ℕ => p.1.n) encP encNat := by fun_prop
  have h1 := hlenB.decide_eq' hn
  have hrange : ComputableInPolyTime (fun p : PMRInstance × List ℕ => List.range p.2.length)
      encP (encList encNat) := range_nat_polyTime (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun p : PMRInstance × List ℕ =>
        (List.range p.2.length).all fun j => p.2.any fun x => decide (x = j)) encP encBool := by
    refine ComputableInPolyTime.allWithInput hrange ?_
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    exact (ComputableInPolyTime.snd (encPair encP encNat) encNat).decide_eq' (by fun_prop)
  have h3 : ComputableInPolyTime
      (fun p : PMRInstance × List ℕ =>
        (List.range p.2.length).all fun i =>
          p.1.edges.any fun e => decide (e.1 = i) && decide (e.2 = p.2.getD i 0)) encP encBool := by
    refine ComputableInPolyTime.allWithInput hrange ?_
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    let encR := encPair (encPair encP encNat) (encPair encNat encNat)
    have he1 : ComputableInPolyTime (fun r : ((PMRInstance × List ℕ) × ℕ) × ℕ × ℕ => r.2.1)
        encR encNat := by fun_prop
    have he2 : ComputableInPolyTime (fun r : ((PMRInstance × List ℕ) × ℕ) × ℕ × ℕ => r.2.2)
        encR encNat := by fun_prop
    have hi : ComputableInPolyTime (fun r : ((PMRInstance × List ℕ) × ℕ) × ℕ × ℕ => r.1.2)
        encR encNat := by fun_prop
    have hget : ComputableInPolyTime
        (fun r : ((PMRInstance × List ℕ) × ℕ) × ℕ × ℕ => r.1.1.2.getD r.1.2 0)
        encR encNat :=
      ComputableInPolyTime.listGetD_binary 0 (by fun_prop) hi
    exact (he1.decide_eq' hi).bool_and' (he2.decide_eq' hget)
  exact (h1.bool_and' h2).bool_and' h3

private theorem checkPMRStep_polyTime :
    ComputableInPolyTime (fun p : PMRInstance × List ℕ × List ℕ => p.1.checkPMRStep p.2.1 p.2.2)
      (encPair encPMRInstance (encPair (encList encNat) (encList encNat))) encBool := by
  let encP := encPair encPMRInstance (encPair (encList encNat) (encList encNat))
  unfold checkPMRStep
  have hm1 : ComputableInPolyTime (fun p : PMRInstance × List ℕ × List ℕ => (p.1, p.2.1))
      encP (encPair encPMRInstance (encList encNat)) := by fun_prop
  have hm2 : ComputableInPolyTime (fun p : PMRInstance × List ℕ × List ℕ => (p.1, p.2.2))
      encP (encPair encPMRInstance (encList encNat)) := by fun_prop
  have hv1 := checkPM_polyTime.comp hm1
  have hv2 := checkPM_polyTime.comp hm2
  have hrange : ComputableInPolyTime
      (fun p : PMRInstance × List ℕ × List ℕ => List.range p.2.1.length)
      encP (encList encNat) := range_nat_polyTime (by fun_prop)
  have hany : ComputableInPolyTime
      (fun p : PMRInstance × List ℕ × List ℕ =>
        (List.range p.2.1.length).any fun i =>
          (List.range p.2.1.length).any fun j =>
            decide (i ≠ j) &&
            decide (p.2.2.getD i 0 = p.2.1.getD j 0) &&
            decide (p.2.2.getD j 0 = p.2.1.getD i 0) &&
            (List.range p.2.1.length).all fun k =>
              decide (k = i) || decide (k = j) || decide (p.2.2.getD k 0 = p.2.1.getD k 0))
      encP encBool := by
    refine ComputableInPolyTime.anyWithInput hrange ?_
    have hrange2 : ComputableInPolyTime
        (fun q : (PMRInstance × List ℕ × List ℕ) × ℕ => List.range q.1.2.1.length)
        (encPair encP encNat) (encList encNat) := range_nat_polyTime (by fun_prop)
    refine ComputableInPolyTime.anyWithInput hrange2 ?_
    let encQ := encPair (encPair encP encNat) encNat
    have hi : ComputableInPolyTime
        (fun r : ((PMRInstance × List ℕ × List ℕ) × ℕ) × ℕ => r.1.2) encQ encNat := by fun_prop
    have hj : ComputableInPolyTime
        (fun r : ((PMRInstance × List ℕ × List ℕ) × ℕ) × ℕ => r.2) encQ encNat := by fun_prop
    have hm1i := ComputableInPolyTime.listGetD_binary (encA := encNat) 0
      (by fun_prop : ComputableInPolyTime
        (fun r : ((PMRInstance × List ℕ × List ℕ) × ℕ) × ℕ => r.1.1.2.1) encQ (encList encNat)) hi
    have hm1j := ComputableInPolyTime.listGetD_binary (encA := encNat) 0
      (by fun_prop : ComputableInPolyTime
        (fun r : ((PMRInstance × List ℕ × List ℕ) × ℕ) × ℕ => r.1.1.2.1) encQ (encList encNat)) hj
    have hm2i := ComputableInPolyTime.listGetD_binary (encA := encNat) 0
      (by fun_prop : ComputableInPolyTime
        (fun r : ((PMRInstance × List ℕ × List ℕ) × ℕ) × ℕ => r.1.1.2.2) encQ (encList encNat)) hi
    have hm2j := ComputableInPolyTime.listGetD_binary (encA := encNat) 0
      (by fun_prop : ComputableInPolyTime
        (fun r : ((PMRInstance × List ℕ × List ℕ) × ℕ) × ℕ => r.1.1.2.2) encQ (encList encNat)) hj
    have hrange3 : ComputableInPolyTime
        (fun r : ((PMRInstance × List ℕ × List ℕ) × ℕ) × ℕ => List.range r.1.1.2.1.length)
        encQ (encList encNat) :=
      range_nat_polyTime ((ComputableInPolyTime.length_list encNat).comp (by fun_prop))
    have hall : ComputableInPolyTime
        (fun r : ((PMRInstance × List ℕ × List ℕ) × ℕ) × ℕ =>
          (List.range r.1.1.2.1.length).all fun k =>
            decide (k = r.1.2) || decide (k = r.2) ||
              decide (r.1.1.2.2.getD k 0 = r.1.1.2.1.getD k 0)) encQ encBool := by
      refine ComputableInPolyTime.allWithInput hrange3 ?_
      have hk : ComputableInPolyTime
          (fun s : (((PMRInstance × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => s.2)
          (encPair encQ encNat) encNat := by fun_prop
      have hi' : ComputableInPolyTime
          (fun s : (((PMRInstance × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1.2)
          (encPair encQ encNat) encNat := by fun_prop
      have hj' : ComputableInPolyTime
          (fun s : (((PMRInstance × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => s.1.2)
          (encPair encQ encNat) encNat := by fun_prop
      have h2k : ComputableInPolyTime
          (fun s : (((PMRInstance × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.2.2.getD s.2 0)
          (encPair encQ encNat) encNat :=
        ComputableInPolyTime.listGetD_binary 0 (by fun_prop) hk
      have h1k : ComputableInPolyTime
          (fun s : (((PMRInstance × List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.2.1.getD s.2 0)
          (encPair encQ encNat) encNat :=
        ComputableInPolyTime.listGetD_binary 0 (by fun_prop) hk
      exact ((hk.decide_eq' hi').bool_or' (hk.decide_eq' hj')).bool_or' (h2k.decide_eq' h1k)
    exact (((ComputableInPolyTime.decide_ne hi hj).bool_and' (hm2i.decide_eq' hm1j)).bool_and'
      (hm2j.decide_eq' hm1i)).bool_and' hall
  exact (hv1.bool_and' hv2).bool_and' hany

/-- Polynomial-time computability of `PMRInstance.checkValid`. -/
theorem checkValid_polyTime :
    ComputableInPolyTime checkValid encPMRInstance encBool := by
  unfold checkValid
  have h1 : ComputableInPolyTime
      (fun I : PMRInstance => I.edges.all fun e => decide (e.1 < I.n) && decide (e.2 < I.n))
      encPMRInstance encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    have he1 : ComputableInPolyTime (fun q : PMRInstance × ℕ × ℕ => q.2.1)
        (encPair encPMRInstance (encPair encNat encNat)) encNat := by fun_prop
    have he2 : ComputableInPolyTime (fun q : PMRInstance × ℕ × ℕ => q.2.2)
        (encPair encPMRInstance (encPair encNat encNat)) encNat := by fun_prop
    have hn : ComputableInPolyTime (fun q : PMRInstance × ℕ × ℕ => q.1.n)
        (encPair encPMRInstance (encPair encNat encNat)) encNat := by fun_prop
    exact (ComputableInPolyTime.binary_lt' he1 hn).bool_and'
      (ComputableInPolyTime.binary_lt' he2 hn)
  have hmInit : ComputableInPolyTime (fun I : PMRInstance => (I, I.initial))
      encPMRInstance (encPair encPMRInstance (encList encNat)) := by fun_prop
  have hmTgt : ComputableInPolyTime (fun I : PMRInstance => (I, I.target))
      encPMRInstance (encPair encPMRInstance (encList encNat)) := by fun_prop
  exact (h1.bool_and' (checkPM_polyTime.comp hmInit)).bool_and' (checkPM_polyTime.comp hmTgt)

private def pmDecoder : Decoder (encList encNat) := Decoder.list Decoder.nat

private def decodePM (w : List Bool) : List ℕ := pmDecoder.decode (unframe w)

private def pmBudget (I : PMRInstance) : ℕ :=
  (encPMRInstance I).length * (2 * (encPMRInstance I).length + 1) + 1

private def pmWidth (I : PMRInstance) : ℕ := 2 * pmBudget I + 1

private def pmWord (I : PMRInstance) (m : List ℕ) : List Bool :=
  padWord (pmBudget I) (encList encNat m)

private theorem decodePM_pmWord (I : PMRInstance) (m : List ℕ) :
    decodePM (pmWord I m) = m := by
  simp only [decodePM, pmWord, padWord, unframe_frame_append, pmDecoder.decode_enc]

private theorem encNat_len_le_self (n : ℕ) : (encNat n).length ≤ n := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self

private theorem pm_enc_length_le (I : PMRInstance) {m : List ℕ} (hI : I.Valid)
    (hm : I.IsPerfectMatching m) : (encList encNat m).length ≤ pmBudget I := by
  have hnLe : I.n ≤ (encPMRInstance I).length := by
    have h1 : I.initial.length ≤ (encList encNat I.initial).length :=
      length_le_length_encList _ I.initial
    have h2 : (encList encNat I.initial).length ≤ (encPMRInstance I).length :=
      encPMRInstance_initial_length_le I
    have h3 : I.initial.length = I.n := hI.2.1.length_eq
    omega
  have hsum : (encList encNat m).length ≤ m.length * (2 * (encPMRInstance I).length + 1) := by
    rw [length_encList]
    have hterm : ∀ x ∈ m.map (fun a => 2 * (encNat a).length + 1),
        x ≤ 2 * (encPMRInstance I).length + 1 := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have h1 : a < I.n := hm.lt_n ha
      have h2 : (encNat a).length ≤ a := encNat_len_le_self a
      omega
    simpa [smul_eq_mul] using List.sum_le_length_nsmul _ _ hterm
  have hmul : m.length * (2 * (encPMRInstance I).length + 1) ≤
      (encPMRInstance I).length * (2 * (encPMRInstance I).length + 1) := by
    rw [hm.length_eq]
    exact Nat.mul_le_mul_right _ hnLe
  unfold pmBudget
  omega

private theorem length_pmWord (I : PMRInstance) {m : List ℕ} (hI : I.Valid)
    (hm : I.IsPerfectMatching m) : (pmWord I m).length = pmWidth I := by
  simp only [pmWord, length_padWord (pm_enc_length_le I hI hm), pmWidth]

private def pmEdge (I : PMRInstance) (a b : List Bool) : Bool :=
  decide (a = pmWord I (decodePM a)) &&
    decide (b = pmWord I (decodePM b)) &&
    I.checkPMRStep (decodePM a) (decodePM b)

private def PMCodeStep (I : PMRInstance) (a b : List Bool) : Prop :=
  a.length = pmWidth I ∧ b.length = pmWidth I ∧ pmEdge I a b = true

end PMRInstance

/-- **PSPACE membership for `PMR`**: `PMRLang ∈ PSPACE encPMRInstance`. -/
theorem pmrLang_mem_PSPACE : PMRLang ∈ PSPACE encPMRInstance := by
  let fallback (I : PMRInstance) : List Bool := List.replicate (PMRInstance.pmWidth I) false
  let src (I : PMRInstance) : List Bool :=
    if I.checkValid then PMRInstance.pmWord I I.initial else fallback I
  let tgt (I : PMRInstance) : List Bool :=
    if I.checkValid then PMRInstance.pmWord I I.target else fallback I
  let search (I : PMRInstance) : Bool :=
    Cslib.Reachability.savitch (PMRInstance.pmEdge I) (PMRInstance.pmWidth I)
      (PMRInstance.pmWidth I) (src I) (tgt I)
  have hdecPoly : ComputableInPolyTime PMRInstance.decodePM encBits (encList encNat) := by
    unfold PMRInstance.decodePM; fun_prop
  have hbudPoly : ComputableInPolyTime PMRInstance.pmBudget encPMRInstance encUnary := by
    have hL : ComputableInPolyTime (fun I : PMRInstance => (encPMRInstance I).length)
        encPMRInstance encUnary := ComputableInPolyTime.encoding_length encPMRInstance
    unfold PMRInstance.pmBudget
    exact (hL.unary_mul' ((ComputableInPolyTime.unary_mul' (.const 2) hL).unary_add'
      (.const 1))).unary_add' (.const 1)
  have hwidPoly : ComputableInPolyTime PMRInstance.pmWidth encPMRInstance encUnary :=
    (ComputableInPolyTime.unary_mul' (.const 2) hbudPoly).unary_add' (.const 1)
  have hrawEnc : ComputableInPolyTime (fun m : List ℕ => encList encNat m)
      (encList encNat) encBits := ComputableInPolyTime.of_eq fun _ => rfl
  have hwordPoly : ComputableInPolyTime (fun p : PMRInstance × List ℕ => PMRInstance.pmWord p.1 p.2)
      (encPair encPMRInstance (encList encNat)) encBits :=
    .bitsPadWord (hbudPoly.comp (.fst _ _)) (hrawEnc.comp (.snd _ _))
  have hfbPoly : ComputableInPolyTime fallback encPMRInstance encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hwidPoly
  have hedgePoly : ComputableInPolyTime
      (fun q : PMRInstance × List Bool × List Bool => PMRInstance.pmEdge q.1 q.2.1 q.2.2)
      (Cslib.Reachability.encEdgeArgs encPMRInstance) encBool := by
    have hi : ComputableInPolyTime Prod.fst
        (Cslib.Reachability.encEdgeArgs encPMRInstance) encPMRInstance := by
      unfold Cslib.Reachability.encEdgeArgs; fun_prop
    have ha : ComputableInPolyTime (fun q : PMRInstance × List Bool × List Bool => q.2.1)
        (Cslib.Reachability.encEdgeArgs encPMRInstance) encBits := by
      unfold Cslib.Reachability.encEdgeArgs; fun_prop
    have hb : ComputableInPolyTime (fun q : PMRInstance × List Bool × List Bool => q.2.2)
        (Cslib.Reachability.encEdgeArgs encPMRInstance) encBits := by
      unfold Cslib.Reachability.encEdgeArgs; fun_prop
    have hma := hdecPoly.comp ha
    have hmb := hdecPoly.comp hb
    unfold PMRInstance.pmEdge
    exact ((ha.decide_eq' (hwordPoly.comp (hi.prod hma))).bool_and'
      (hb.decide_eq' (hwordPoly.comp (hi.prod hmb)))).bool_and'
      (PMRInstance.checkPMRStep_polyTime.comp (hi.prod (hma.prod hmb)))
  have hsrcPoly : ComputableInPolyTime src encPMRInstance encBits := by
    have hm : ComputableInPolyTime (fun I : PMRInstance => (I, I.initial))
        encPMRInstance (encPair encPMRInstance (encList encNat)) := by fun_prop
    have hw := hwordPoly.comp hm
    exact ComputableInPolyTime.ite PMRInstance.checkValid_polyTime hw hfbPoly
  have htgtPoly : ComputableInPolyTime tgt encPMRInstance encBits := by
    have hm : ComputableInPolyTime (fun I : PMRInstance => (I, I.target))
        encPMRInstance (encPair encPMRInstance (encList encNat)) := by fun_prop
    have hw := hwordPoly.comp hm
    exact ComputableInPolyTime.ite PMRInstance.checkValid_polyTime hw hfbPoly
  have hargsPoly : ComputableInPolyTime
      (fun I : PMRInstance => (I, PMRInstance.pmWidth I, PMRInstance.pmWidth I, src I, tgt I))
      encPMRInstance (Cslib.Reachability.encArgs encPMRInstance) := by
    unfold Cslib.Reachability.encArgs
    exact ComputableInPolyTime.id'.prod
      (hwidPoly.prod (hwidPoly.prod (hsrcPoly.prod htgtPoly)))
  have hsrcLen : ∀ I : PMRInstance, (src I).length = PMRInstance.pmWidth I := by
    intro I; dsimp [src, fallback]
    split_ifs with h
    · have hv := (I.checkValid_eq_true_iff).1 h
      exact PMRInstance.length_pmWord I hv hv.2.1
    · simp
  have htgtLen : ∀ I : PMRInstance, (tgt I).length = PMRInstance.pmWidth I := by
    intro I; dsimp [tgt, fallback]
    split_ifs with h
    · have hv := (I.checkValid_eq_true_iff).1 h
      exact PMRInstance.length_pmWord I hv hv.2.2
    · simp
  have hSearchSpace : ComputableInPolySpace search encPMRInstance encBool := by
    obtain ⟨time, space, hspace, hc⟩ := Cslib.Reachability.exists_polyBounded_space_savitch
      hedgePoly hargsPoly hsrcLen htgtLen
    apply ComputableInPolySpace.of_inSpace hspace
    refine ⟨time, 1, hc.mono (fun _ => le_rfl) (fun _ => by omega), fun I => ?_⟩
    simp only [encBool_apply, List.length_singleton]; omega
  have hValidMem : {I : PMRInstance | I.checkValid = true} ∈ PSPACE encPMRInstance :=
    ⟨PMRInstance.checkValid, .of_polyTime PMRInstance.checkValid_polyTime, fun _ => Iff.rfl⟩
  have hSearchMem : {I : PMRInstance | search I = true} ∈ PSPACE encPMRInstance :=
    ⟨search, hSearchSpace, fun _ => Iff.rfl⟩
  have hInter := inter_mem_PSPACE hValidMem hSearchMem
  convert hInter using 1
  ext I
  simp only [PMRLang, Set.mem_inter_iff, Set.mem_ofPred_eq, PMRInstance.checkValid_eq_true_iff]
  refine and_congr_right fun hValid => ?_
  have hcv : I.checkValid = true := (I.checkValid_eq_true_iff).2 hValid
  have hsrcEq : src I = PMRInstance.pmWord I I.initial := by simp [src, hcv]
  have htgtEq : tgt I = PMRInstance.pmWord I I.target := by simp [tgt, hcv]
  have hsrcW := PMRInstance.length_pmWord I hValid hValid.2.1
  have htgtW := PMRInstance.length_pmWord I hValid hValid.2.2
  have hcard : {w | Relation.ReflTransGen (PMRInstance.PMCodeStep I)
      (PMRInstance.pmWord I I.initial) w}.encard ≤ 2 ^ PMRInstance.pmWidth I + 1 :=
    (Set.encard_le_encard fun w hw => by
      induction hw with | refl => exact hsrcW | tail _ hst _ => exact hst.2.1).trans
      ((encard_setOf_length_eq _).le.trans le_self_add)
  change Relation.ReflTransGen I.PMRStep I.initial I.target ↔ search I = true
  dsimp only [search]
  rw [hsrcEq, htgtEq, Cslib.Reachability.savitch_iff hsrcW htgtW]
  change _ ↔ Relation.RelatesWithinSteps (PMRInstance.PMCodeStep I)
    (PMRInstance.pmWord I I.initial) (PMRInstance.pmWord I I.target)
    (2 ^ PMRInstance.pmWidth I)
  rw [← Relation.reflTransGen_iff_relatesWithinSteps_of_encard_le hcard]
  constructor
  · intro hR
    have hcode : ∀ {m}, Relation.ReflTransGen I.PMRStep I.initial m →
        Relation.ReflTransGen (PMRInstance.PMCodeStep I)
          (PMRInstance.pmWord I I.initial) (PMRInstance.pmWord I m) := by
      intro m hr
      induction hr with
      | refl => exact .refl
      | @tail a b _ hstep ih =>
        refine ih.tail ⟨PMRInstance.length_pmWord I hValid hstep.1,
          PMRInstance.length_pmWord I hValid hstep.2.1, ?_⟩
        simp only [PMRInstance.pmEdge, PMRInstance.decodePM_pmWord, decide_true, Bool.true_and,
          PMRInstance.checkPMRStep_eq_true_iff]
        exact hstep
    exact hcode hR
  · intro hR
    have hdec : ∀ {w}, Relation.ReflTransGen (PMRInstance.PMCodeStep I)
        (PMRInstance.pmWord I I.initial) w →
        ∃ m, w = PMRInstance.pmWord I m ∧ Relation.ReflTransGen I.PMRStep I.initial m := by
      intro w hr
      induction hr with
      | refl => exact ⟨I.initial, rfl, .refl⟩
      | @tail a b _ hst ih =>
        obtain ⟨m, rfl, hrm⟩ := ih
        have hedge := hst.2.2
        simp only [PMRInstance.pmEdge, PMRInstance.decodePM_pmWord, decide_true, Bool.true_and,
          Bool.and_eq_true, decide_eq_true_eq, PMRInstance.checkPMRStep_eq_true_iff] at hedge
        exact ⟨PMRInstance.decodePM b, hedge.1, hrm.tail hedge.2⟩
    obtain ⟨m, hmEq, hrm⟩ := hdec hR
    have hEq : m = I.target := by
      have := congrArg PMRInstance.decodePM hmEq
      simpa only [PMRInstance.decodePM_pmWord] using this.symm
    exact hEq ▸ hrm

end Papers.arxiv_2410_14421
