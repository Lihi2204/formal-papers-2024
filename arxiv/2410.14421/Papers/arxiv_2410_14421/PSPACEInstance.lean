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

public import Papers.arxiv_2410_14421.Defs
public import Mathlib.Algebra.Order.Group.Int
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Tauto

/-!
# Explicit Monotone Binary EF1-Restoration Instances and Checkers

This file defines the explicit finite input representation `MonotoneBinaryInstance` for
`EF1-Restoration` with monotone binary valuations (specified by each agent's explicit family of
nonempty generator subsets valued at `1`, matching Section 5 of arXiv:2410.14421), together with its
structural bit encoding `encMonotoneBinaryInstance`, the two decision languages:

* `EF1RestorationLang`: Problem 3.4 (`EF1-Restoration` via valid transfers with pointwise
  envy-monotonicity).
* `EF1RestorationExchangeLang`: Section 5 (`EF1-Restoration` via valid transfers and exchanges
  preserving near-EF1).

and executable Boolean checkers with full correctness proofs (`*_eq_true_iff`), used in
`Papers.arxiv_2410_14421.PSPACEMembership` to establish PSPACE membership via Savitch's theorem.
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.GameTheory.FairDivision.Indivisible
open Cslib.Complexity
open _root_.Turing.MultiTapeTM

/-! ### Explicit Monotone Binary Instance Representation and Semantics -/

/-- Explicit finite instance of `EF1-Restoration` with monotone binary valuations:
each agent `i` is specified by a list of nonempty generator item-subsets that she values at `1`,
`initial` lists the initial owning agent of each item `g`, and `unhappy` names the designated
potentially unhappy agent `u`. -/
@[ext]
structure MonotoneBinaryInstance where
  /-- For each agent `i < generators.length`, the list of generator subsets valued at `1`. -/
  generators : List (List (List ℕ))
  /-- For each item `g < initial.length`, the initial owning agent `< generators.length`. -/
  initial : List ℕ
  /-- Designated unhappy agent index `< generators.length`. -/
  unhappy : ℕ

/-- Bit encoding of `MonotoneBinaryInstance` via framed lists and binary natural numbers. -/
enc_structure encMonotoneBinaryInstance : MonotoneBinaryInstance where
  generators : (encList (encList (encList encNat))),
  initial : (encList encNat),
  unhappy : encNat

namespace MonotoneBinaryInstance

/-- Number of agents in the instance. -/
@[expose] def numAgents (I : MonotoneBinaryInstance) : ℕ :=
  I.generators.length

/-- Formula for `numAgents`. -/
theorem numAgents_eq (I : MonotoneBinaryInstance) : I.numAgents = I.generators.length := rfl

/-- Number of items in the instance. -/
@[expose] def numItems (I : MonotoneBinaryInstance) : ℕ :=
  I.initial.length

/-- Formula for `numItems`. -/
theorem numItems_eq (I : MonotoneBinaryInstance) : I.numItems = I.initial.length := rfl

/-- Monotone binary valuation profile defined by `I.generators`: `v_i(S) = 1` iff some nonempty
generator `G ∈ I.generators[i]` satisfies `G ⊆ S`. -/
@[expose] def valuation (I : MonotoneBinaryInstance) :
    MonotoneValuation I.numAgents I.numItems ℤ where
  val i S :=
    if ∃ G ∈ I.generators[i.val], G ≠ [] ∧ ∀ g ∈ G, ∃ h : g < I.numItems, ⟨g, h⟩ ∈ S then
      1
    else
      0
  mono i S T hST := by
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      obtain ⟨G, hG, hne, hall⟩ := h1
      exact h2 ⟨G, hG, hne, fun g hg =>
        let ⟨h, hmem⟩ := hall g hg; ⟨h, hST hmem⟩⟩
    · omega
    · exact le_rfl

/-- Characterization of when an agent values bundle `S` at `1` under `I.valuation`. -/
theorem val_eq_one_iff (I : MonotoneBinaryInstance) (a : Fin I.numAgents)
    (S : Finset (Fin I.numItems)) :
    I.valuation.val a S = 1 ↔
      ∃ G ∈ I.generators[a.val], G ≠ [] ∧ ∀ g ∈ G, ∃ h : g < I.numItems, ⟨g, h⟩ ∈ S := by
  dsimp only [valuation]
  split_ifs with h <;> simp [h]

/-- Every agent values the empty bundle at `0`. -/
theorem valuation_empty (I : MonotoneBinaryInstance) (i : Fin I.numAgents) :
    I.valuation.val i ∅ = 0 := by
  dsimp only [valuation]
  rw [ite_eq_right]
  rintro ⟨G, _, hne, hall⟩
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil G hne
  obtain ⟨_, hmem⟩ := hall g hg
  exact Finset.notMem_empty _ hmem

/-- Every bundle value under `I.valuation` is either `0` or `1`. -/
theorem valuation_zero_or_one (I : MonotoneBinaryInstance) (i : Fin I.numAgents)
    (S : Finset (Fin I.numItems)) :
    I.valuation.val i S = 0 ∨ I.valuation.val i S = 1 := by
  dsimp only [valuation]
  split_ifs <;> simp

/-- Every `MonotoneBinaryInstance.valuation` has binary marginals (`IsBinary`). -/
theorem valuation_isBinary (I : MonotoneBinaryInstance) : IsBinary I.valuation := by
  intro i S g
  have hmono : I.valuation.val i S ≤ I.valuation.val i (insert g S) :=
    I.valuation.mono i (Finset.subset_insert g S)
  rcases I.valuation_zero_or_one i S with h0 | h1 <;>
    rcases I.valuation_zero_or_one i (insert g S) with h0' | h1' <;>
    omega

/-- Validity of an ownership vector `owner : List ℕ` representing a complete allocation. -/
@[expose] def ValidOwner (I : MonotoneBinaryInstance) (owner : List ℕ) : Prop :=
  owner.length = I.numItems ∧ ∀ a ∈ owner, a < I.numAgents

/-- Convert a valid ownership list into a complete `BundleAllocation`. -/
@[expose] def ownerToAlloc (I : MonotoneBinaryInstance) (owner : List ℕ)
    (h : I.ValidOwner owner) : BundleAllocation I.numAgents I.numItems :=
  BundleAllocation.ofAssignment fun g =>
    ⟨owner[g.val]'(by have := h.1; omega), h.2 _ (List.getElem_mem _)⟩

/-- Every allocation constructed via `ownerToAlloc` is complete. -/
theorem ownerToAlloc_isComplete (I : MonotoneBinaryInstance) (owner : List ℕ)
    (h : I.ValidOwner owner) : (I.ownerToAlloc owner h).IsComplete :=
  BundleAllocation.isComplete_ofAssignment _

/-- Membership characterization for `ownerToAlloc`. -/
theorem mem_ownerToAlloc_iff (I : MonotoneBinaryInstance) (owner : List ℕ)
    (h : I.ValidOwner owner) (i : Fin I.numAgents) (g : Fin I.numItems) :
    g ∈ (I.ownerToAlloc owner h).bundle i ↔ owner[g.val]'(by have := h.1; omega) = i.val := by
  simp only [ownerToAlloc, BundleAllocation.mem_ofAssignment, Fin.ext_iff]

/-- Convert any complete `BundleAllocation` back into a valid ownership list. -/
@[expose] noncomputable def allocToOwner (I : MonotoneBinaryInstance)
    (A : BundleAllocation I.numAgents I.numItems) (hComp : A.IsComplete) : List ℕ :=
  List.ofFn fun g : Fin I.numItems => (hComp g).choose.val

/-- `allocToOwner` produces a valid ownership list. -/
theorem allocToOwner_valid (I : MonotoneBinaryInstance)
    (A : BundleAllocation I.numAgents I.numItems) (hComp : A.IsComplete) :
    I.ValidOwner (I.allocToOwner A hComp) := by
  refine ⟨by simp [allocToOwner], fun a ha => ?_⟩
  obtain ⟨g, rfl⟩ := List.mem_ofFn.1 ha
  exact (hComp g).choose.isLt

/-- Round-trip `ownerToAlloc (allocToOwner A) = A` for complete allocations. -/
theorem ownerToAlloc_allocToOwner (I : MonotoneBinaryInstance)
    (A : BundleAllocation I.numAgents I.numItems) (hComp : A.IsComplete) :
    I.ownerToAlloc (I.allocToOwner A hComp) (I.allocToOwner_valid A hComp) = A := by
  ext i g
  rw [mem_ownerToAlloc_iff]
  simp only [allocToOwner, List.getElem_ofFn]
  constructor
  · intro hEq
    have hi : (hComp g).choose = i := Fin.ext hEq
    exact hi ▸ (hComp g).choose_spec
  · intro hg
    have hEq : (hComp g).choose = i := by
      by_contra hne
      exact Finset.disjoint_left.1 (A.pairwiseDisjoint hne) (hComp g).choose_spec hg
    exact congrArg Fin.val hEq

/-- Round-trip `allocToOwner (ownerToAlloc owner) = owner`. -/
theorem allocToOwner_ownerToAlloc (I : MonotoneBinaryInstance) (owner : List ℕ)
    (h : I.ValidOwner owner) :
    I.allocToOwner (I.ownerToAlloc owner h) (I.ownerToAlloc_isComplete owner h) = owner := by
  have hlen : owner.length = I.numItems := h.1
  refine List.ext_getElem (by simp [allocToOwner, hlen]) fun idx hi1 hi2 => ?_
  have hidx : idx < I.numItems := by omega
  simp only [allocToOwner, List.getElem_ofFn]
  have hmem := (I.ownerToAlloc_isComplete owner h ⟨idx, hidx⟩).choose_spec
  exact ((I.mem_ownerToAlloc_iff owner h _ ⟨idx, hidx⟩).1 hmem).symm

/-- Structural validity of a `MonotoneBinaryInstance` (before checking near-EF1). -/
@[expose] def WellFormed (I : MonotoneBinaryInstance) : Prop :=
  I.unhappy < I.numAgents ∧
  (∀ gens ∈ I.generators, ∀ G ∈ gens, G ≠ [] ∧ ∀ g ∈ G, g < I.numItems) ∧
  I.ValidOwner I.initial

end MonotoneBinaryInstance

/-! ### The Two Decision Languages (`EF1-Restoration`) -/

/-- **Problem 3.4 (`EF1-Restoration`, transfers only)**: valid monotone binary instances starting
at a near-EF1 allocation from which an EF1 allocation is reachable via valid transfers (preserving
near-EF1 and not increasing `u`'s EF1-envy toward any agent). -/
@[expose] def EF1RestorationLang : Set MonotoneBinaryInstance :=
  {I | ∃ (hu : I.unhappy < I.numAgents) (hInit : I.ValidOwner I.initial),
    (∀ gens ∈ I.generators, ∀ G ∈ gens, G ≠ [] ∧ ∀ g ∈ G, g < I.numItems) ∧
    IsNearEF1 I.valuation ⟨I.unhappy, hu⟩ (I.ownerToAlloc I.initial hInit) ∧
    EF1Restorable I.valuation ⟨I.unhappy, hu⟩ (I.ownerToAlloc I.initial hInit)}

/-- Membership characterization for `EF1RestorationLang`. -/
theorem mem_ef1RestorationLang_iff (I : MonotoneBinaryInstance) :
    I ∈ EF1RestorationLang ↔
      ∃ (hu : I.unhappy < I.numAgents) (hInit : I.ValidOwner I.initial),
        (∀ gens ∈ I.generators, ∀ G ∈ gens, G ≠ [] ∧ ∀ g ∈ G, g < I.numItems) ∧
        IsNearEF1 I.valuation ⟨I.unhappy, hu⟩ (I.ownerToAlloc I.initial hInit) ∧
        EF1Restorable I.valuation ⟨I.unhappy, hu⟩ (I.ownerToAlloc I.initial hInit) := Iff.rfl

/-- **Section 5 (`EF1-Restoration` with transfers and exchanges)**: valid monotone binary instances
starting at a near-EF1 allocation from which an EF1 allocation is reachable via valid transfers and
exchanges preserving near-EF1. -/
@[expose] def EF1RestorationExchangeLang : Set MonotoneBinaryInstance :=
  {I | ∃ (hu : I.unhappy < I.numAgents) (hInit : I.ValidOwner I.initial),
    (∀ gens ∈ I.generators, ∀ G ∈ gens, G ≠ [] ∧ ∀ g ∈ G, g < I.numItems) ∧
    IsNearEF1 I.valuation ⟨I.unhappy, hu⟩ (I.ownerToAlloc I.initial hInit) ∧
    EF1RestorableWithExchanges I.valuation ⟨I.unhappy, hu⟩ (I.ownerToAlloc I.initial hInit)}

/-- Membership characterization for `EF1RestorationExchangeLang`. -/
theorem mem_ef1RestorationExchangeLang_iff (I : MonotoneBinaryInstance) :
    I ∈ EF1RestorationExchangeLang ↔
      ∃ (hu : I.unhappy < I.numAgents) (hInit : I.ValidOwner I.initial),
        (∀ gens ∈ I.generators, ∀ G ∈ gens, G ≠ [] ∧ ∀ g ∈ G, g < I.numItems) ∧
        IsNearEF1 I.valuation ⟨I.unhappy, hu⟩ (I.ownerToAlloc I.initial hInit) ∧
        EF1RestorableWithExchanges I.valuation ⟨I.unhappy, hu⟩ (I.ownerToAlloc I.initial hInit) :=
  Iff.rfl

/-! ### Executable Boolean Checkers -/

namespace MonotoneBinaryInstance

/-- Check `ValidOwner I owner`. -/
@[expose] def checkValidOwner (I : MonotoneBinaryInstance) (owner : List ℕ) : Bool :=
  decide (owner.length = I.initial.length) &&
    owner.all fun a => decide (a < I.generators.length)

/-- `checkValidOwner` recognizes `ValidOwner`. -/
theorem checkValidOwner_eq_true_iff (I : MonotoneBinaryInstance) (owner : List ℕ) :
    I.checkValidOwner owner = true ↔ I.ValidOwner owner := by
  simp [checkValidOwner, ValidOwner, numItems, numAgents, List.all_eq_true]

/-- Check whether agent `i` values agent `j`'s bundle at `1` under `owner`. -/
@[expose] def checkValBundle (I : MonotoneBinaryInstance) (owner : List ℕ) (i j : ℕ) : Bool :=
  (I.generators.getD i []).any fun G =>
    !G.isEmpty && G.all fun g => decide (g < owner.length) && decide (owner.getD g 0 = j)

/-- Check whether agent `i` values `A_j \ {x}` at `1` under `owner`. -/
@[expose] def checkValBundleWithout (I : MonotoneBinaryInstance) (owner : List ℕ)
    (i j x : ℕ) : Bool :=
  (I.generators.getD i []).any fun G =>
    !G.isEmpty && G.all fun g =>
      decide (g ≠ x) && decide (g < owner.length) && decide (owner.getD g 0 = j)

/-- Check whether `valMinusBest (I.valuation.val i) (A.bundle j) = 1` under `owner`. -/
@[expose] def checkValMinusBest (I : MonotoneBinaryInstance) (owner : List ℕ) (i j : ℕ) : Bool :=
  (List.range owner.length).any (fun x => decide (owner.getD x 0 = j)) &&
    (List.range owner.length).all fun x =>
      !(decide (owner.getD x 0 = j)) || I.checkValBundleWithout owner i j x

/-- Check whether agent `i` EF1-envies agent `j` under `owner`. -/
@[expose] def checkEF1Envies (I : MonotoneBinaryInstance) (owner : List ℕ) (i j : ℕ) : Bool :=
  !(I.checkValBundle owner i i) && I.checkValMinusBest owner i j

/-- Check whether `owner` encodes an EF1 allocation. -/
@[expose] def checkIsEF1 (I : MonotoneBinaryInstance) (owner : List ℕ) : Bool :=
  (List.range I.generators.length).all fun i =>
    (List.range I.generators.length).all fun j =>
      !(I.checkEF1Envies owner i j)

/-- Check whether `owner` encodes a near-EF1 allocation with unhappy agent `u`. -/
@[expose] def checkIsNearEF1 (I : MonotoneBinaryInstance) (owner : List ℕ) (u : ℕ) : Bool :=
  (List.range I.generators.length).all fun i =>
    decide (i = u) ||
      (List.range I.generators.length).all fun j => !(I.checkEF1Envies owner i j)

/-- Check `ef1EnvyAmount I.valuation B u j ≤ ef1EnvyAmount I.valuation A u j` for a single `j`
(using binary values: `b_j - b_u ≤ a_j - a_u` iff `b_j + a_u ≤ a_j + b_u`). -/
@[expose] def checkEnvyLePair (I : MonotoneBinaryInstance) (o1 o2 : List ℕ) (u j : ℕ) : Bool :=
  let aJ := (I.checkValMinusBest o1 u j).toNat
  let aU := (I.checkValBundle o1 u u).toNat
  let bJ := (I.checkValMinusBest o2 u j).toNat
  let bU := (I.checkValBundle o2 u u).toNat
  decide (bJ + aU ≤ aJ + bU)

/-- Check pointwise envy-monotonicity of agent `u` across all `j ≠ u`. -/
@[expose] def checkEnvyMono (I : MonotoneBinaryInstance) (o1 o2 : List ℕ) (u : ℕ) : Bool :=
  (List.range I.generators.length).all fun j =>
    decide (j = u) || I.checkEnvyLePair o1 o2 u j

/-- Check whether `o1 → o2` is a single-item transfer between valid ownership lists. -/
@[expose] def checkSingleTransfer (I : MonotoneBinaryInstance) (o1 o2 : List ℕ) : Bool :=
  I.checkValidOwner o1 && I.checkValidOwner o2 &&
    decide (((List.range I.initial.length).countP fun g =>
      decide (o1.getD g 0 ≠ o2.getD g 0)) = 1)

/-- Check whether `o1 → o2` is a single-item exchange between valid ownership lists. -/
@[expose] def checkSingleExchange (I : MonotoneBinaryInstance) (o1 o2 : List ℕ) : Bool :=
  I.checkValidOwner o1 && I.checkValidOwner o2 &&
    (List.range I.initial.length).any fun g1 =>
      (List.range I.initial.length).any fun g2 =>
        decide (o1.getD g1 0 ≠ o1.getD g2 0) &&
        decide (o2.getD g1 0 = o1.getD g2 0) &&
        decide (o2.getD g2 0 = o1.getD g1 0) &&
        (List.range I.initial.length).all fun x =>
          decide (x = g1) || decide (x = g2) || decide (o2.getD x 0 = o1.getD x 0)

/-- Check whether `o1 → o2` is a valid transfer (`IsValidTransfer`). -/
@[expose] def checkValidTransfer (I : MonotoneBinaryInstance) (o1 o2 : List ℕ) : Bool :=
  I.checkSingleTransfer o1 o2 &&
    I.checkIsNearEF1 o1 I.unhappy &&
    I.checkIsNearEF1 o2 I.unhappy &&
    I.checkEnvyMono o1 o2 I.unhappy

/-- Check whether `o1 → o2` is a valid transfer or exchange (`IsValidOperation`). -/
@[expose] def checkValidOperation (I : MonotoneBinaryInstance) (o1 o2 : List ℕ) : Bool :=
  (I.checkSingleTransfer o1 o2 || I.checkSingleExchange o1 o2) &&
    I.checkIsNearEF1 o1 I.unhappy &&
    I.checkIsNearEF1 o2 I.unhappy

/-- Check structural validity + initial near-EF1 for `I`. -/
@[expose] def checkValidInstance (I : MonotoneBinaryInstance) : Bool :=
  decide (I.unhappy < I.generators.length) &&
    I.generators.all (fun gens =>
      gens.all fun G => !G.isEmpty && G.all fun g => decide (g < I.initial.length)) &&
    I.checkValidOwner I.initial &&
    I.checkIsNearEF1 I.initial I.unhappy

/-! ### Correctness of Executable Checkers -/

theorem checkValBundle_eq_true_iff (I : MonotoneBinaryInstance) (owner : List ℕ)
    (h : I.ValidOwner owner) (i j : Fin I.numAgents) :
    I.checkValBundle owner i.val j.val = true ↔
      I.valuation.val i ((I.ownerToAlloc owner h).bundle j) = 1 := by
  have hget : I.generators.getD i.val [] = I.generators[i.val] :=
    List.getD_eq_getElem _ _ i.isLt
  simp only [checkValBundle, hget, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq, valuation]
  constructor
  · rintro ⟨G, hG, hne, hall⟩
    rw [ite_eq_left]
    refine ⟨G, hG, hne, fun g hg => ?_⟩
    obtain ⟨hglt, hown⟩ := hall g hg
    have hlt : g < I.numItems := by have := h.1; omega
    refine ⟨hlt, (I.mem_ownerToAlloc_iff owner h j ⟨g, hlt⟩).2 ?_⟩
    rwa [List.getD_eq_getElem _ _ hglt] at hown
  · intro h1
    split_ifs at h1 with hex
    · obtain ⟨G, hG, hne, hall⟩ := hex
      refine ⟨G, hG, hne, fun g hg => ?_⟩
      obtain ⟨hlt, hmem⟩ := hall g hg
      have hglt : g < owner.length := by have := h.1; omega
      refine ⟨hglt, ?_⟩
      rw [List.getD_eq_getElem _ _ hglt]
      exact (I.mem_ownerToAlloc_iff owner h j ⟨g, hlt⟩).1 hmem
    · omega

theorem checkValBundleWithout_eq_true_iff (I : MonotoneBinaryInstance) (owner : List ℕ)
    (h : I.ValidOwner owner) (i j : Fin I.numAgents) (x : Fin I.numItems) :
    I.checkValBundleWithout owner i.val j.val x.val = true ↔
      I.valuation.val i ((I.ownerToAlloc owner h).bundle j \ {x}) = 1 := by
  have hget : I.generators.getD i.val [] = I.generators[i.val] :=
    List.getD_eq_getElem _ _ i.isLt
  simp only [checkValBundleWithout, hget, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_true_eq, valuation]
  constructor
  · rintro ⟨G, hG, hne, hall⟩
    rw [ite_eq_left]
    refine ⟨G, hG, hne, fun g hg => ?_⟩
    obtain ⟨⟨hgx, hglt⟩, hown⟩ := hall g hg
    have hlt : g < I.numItems := by have := h.1; omega
    refine ⟨hlt, Finset.mem_sdiff.2 ⟨(I.mem_ownerToAlloc_iff owner h j ⟨g, hlt⟩).2 ?_, ?_⟩⟩
    · rwa [List.getD_eq_getElem _ _ hglt] at hown
    · simp only [Finset.mem_singleton, Fin.ext_iff]; exact hgx
  · intro h1
    split_ifs at h1 with hex
    · obtain ⟨G, hG, hne, hall⟩ := hex
      refine ⟨G, hG, hne, fun g hg => ?_⟩
      obtain ⟨hlt, hmem⟩ := hall g hg
      have hglt : g < owner.length := by have := h.1; omega
      obtain ⟨hmemJ, hnotX⟩ := Finset.mem_sdiff.1 hmem
      refine ⟨⟨fun hEq => hnotX (Finset.mem_singleton.2 (Fin.ext hEq)), hglt⟩, ?_⟩
      rw [List.getD_eq_getElem _ _ hglt]
      exact (I.mem_ownerToAlloc_iff owner h j ⟨g, hlt⟩).1 hmemJ
    · omega

theorem val_eq_ite_checkValBundle (I : MonotoneBinaryInstance) (owner : List ℕ)
    (h : I.ValidOwner owner) (i j : Fin I.numAgents) :
    I.valuation.val i ((I.ownerToAlloc owner h).bundle j) =
      if I.checkValBundle owner i.val j.val then 1 else 0 := by
  rcases I.valuation_zero_or_one i ((I.ownerToAlloc owner h).bundle j) with h0 | h1
  · rw [h0]
    have hf : I.checkValBundle owner i.val j.val = false := by
      cases hc : I.checkValBundle owner i.val j.val
      · rfl
      · exfalso
        have := (I.checkValBundle_eq_true_iff owner h i j).1 hc
        omega
    simp [hf]
  · rw [h1, (I.checkValBundle_eq_true_iff owner h i j).2 h1]
    rfl

theorem checkValMinusBest_eq_true_iff (I : MonotoneBinaryInstance) (owner : List ℕ)
    (h : I.ValidOwner owner) (i j : Fin I.numAgents) :
    I.checkValMinusBest owner i.val j.val = true ↔
      valMinusBest (I.valuation.val i) ((I.ownerToAlloc owner h).bundle j) = 1 := by
  have hne_iff :
      ((List.range owner.length).any fun x => decide (owner.getD x 0 = j.val)) = true ↔
        ((I.ownerToAlloc owner h).bundle j).Nonempty := by
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨x, hxlt, hown⟩
      have hlt : x < I.numItems := by have := h.1; omega
      refine ⟨⟨x, hlt⟩, (I.mem_ownerToAlloc_iff owner h j ⟨x, hlt⟩).2 ?_⟩
      rwa [List.getD_eq_getElem _ _ hxlt] at hown
    · rintro ⟨x, hxmem⟩
      have hxlt : x.val < owner.length := by have := h.1; omega
      refine ⟨x.val, hxlt, ?_⟩
      rw [List.getD_eq_getElem _ _ hxlt]
      exact (I.mem_ownerToAlloc_iff owner h j x).1 hxmem
  have hall_iff :
      ((List.range owner.length).all fun x =>
          !(decide (owner.getD x 0 = j.val)) || I.checkValBundleWithout owner i.val j.val x) =
          true ↔
        ∀ x ∈ (I.ownerToAlloc owner h).bundle j,
          I.valuation.val i ((I.ownerToAlloc owner h).bundle j \ {x}) = 1 := by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · intro hall x hxmem
      have hxlt : x.val < owner.length := by have := h.1; omega
      rcases hall x.val hxlt with hne | htrue
      · exfalso
        rw [List.getD_eq_getElem _ _ hxlt] at hne
        exact hne ((I.mem_ownerToAlloc_iff owner h j x).1 hxmem)
      · exact (I.checkValBundleWithout_eq_true_iff owner h i j x).1 htrue
    · intro hall x hxlt
      by_cases hown : owner.getD x 0 = j.val
      · right
        have hlt : x < I.numItems := by have := h.1; omega
        have hxmem : (⟨x, hlt⟩ : Fin I.numItems) ∈ (I.ownerToAlloc owner h).bundle j := by
          rw [I.mem_ownerToAlloc_iff owner h j ⟨x, hlt⟩]
          rwa [List.getD_eq_getElem _ _ hxlt] at hown
        exact (I.checkValBundleWithout_eq_true_iff owner h i j ⟨x, hlt⟩).2 (hall _ hxmem)
      · exact Or.inl hown
  simp only [checkValMinusBest, Bool.and_eq_true, hne_iff, hall_iff]
  constructor
  · rintro ⟨hne, hall⟩
    obtain ⟨x, hx, hxEq⟩ := exists_mem_valMinusBest_eq (v := I.valuation.val i) hne
    rw [← hxEq, hall x hx]
  · intro hv1
    by_cases hne : ((I.ownerToAlloc owner h).bundle j).Nonempty
    · refine ⟨hne, fun x hx => ?_⟩
      have hle : (1 : ℤ) ≤ I.valuation.val i ((I.ownerToAlloc owner h).bundle j \ {x}) :=
        hv1 ▸ valMinusBest_le hx
      rcases I.valuation_zero_or_one i ((I.ownerToAlloc owner h).bundle j \ {x}) with h0 | h1
      · omega
      · exact h1
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty.1 hne, valMinusBest_empty, I.valuation_empty] at hv1
      omega

theorem valMinusBest_eq_ite_checkValMinusBest (I : MonotoneBinaryInstance) (owner : List ℕ)
    (h : I.ValidOwner owner) (i j : Fin I.numAgents) :
    valMinusBest (I.valuation.val i) ((I.ownerToAlloc owner h).bundle j) =
      if I.checkValMinusBest owner i.val j.val then 1 else 0 := by
  have hbin : valMinusBest (I.valuation.val i) ((I.ownerToAlloc owner h).bundle j) = 0 ∨
      valMinusBest (I.valuation.val i) ((I.ownerToAlloc owner h).bundle j) = 1 := by
    by_cases hne : ((I.ownerToAlloc owner h).bundle j).Nonempty
    · obtain ⟨x, _, hxEq⟩ := exists_mem_valMinusBest_eq (v := I.valuation.val i) hne
      rw [← hxEq]
      exact I.valuation_zero_or_one i _
    · left
      rw [Finset.not_nonempty_iff_eq_empty.1 hne, valMinusBest_empty, I.valuation_empty]
  rcases hbin with h0 | h1
  · rw [h0]
    have hf : I.checkValMinusBest owner i.val j.val = false := by
      cases hc : I.checkValMinusBest owner i.val j.val
      · rfl
      · exfalso
        have := (I.checkValMinusBest_eq_true_iff owner h i j).1 hc
        omega
    simp [hf]
  · rw [h1, (I.checkValMinusBest_eq_true_iff owner h i j).2 h1]
    rfl

theorem checkEF1Envies_eq_true_iff (I : MonotoneBinaryInstance) (owner : List ℕ)
    (h : I.ValidOwner owner) (i j : Fin I.numAgents) :
    I.checkEF1Envies owner i.val j.val = true ↔
      EF1Envies I.valuation (I.ownerToAlloc owner h) i j := by
  rw [← ef1EnvyAmount_pos_iff, ef1EnvyAmount_eq]
  unfold checkEF1Envies
  rw [I.valMinusBest_eq_ite_checkValMinusBest owner h i j,
    I.val_eq_ite_checkValBundle owner h i i]
  cases I.checkValBundle owner i.val i.val <;>
    cases I.checkValMinusBest owner i.val j.val <;> simp

theorem checkIsEF1_eq_true_iff (I : MonotoneBinaryInstance) (owner : List ℕ)
    (h : I.ValidOwner owner) :
    I.checkIsEF1 owner = true ↔ I.valuation.IsEF1 (I.ownerToAlloc owner h) := by
  rw [isEF1_iff_forall_isEF1Happy]
  simp only [checkIsEF1, List.all_eq_true, List.mem_range, Bool.not_eq_true', isEF1Happy_iff]
  constructor
  · intro hall i j hE
    have hf := hall i.val i.isLt j.val j.isLt
    have ht := (I.checkEF1Envies_eq_true_iff owner h i j).2 hE
    rw [hf] at ht
    exact Bool.noConfusion ht
  · intro hall i hi j hj
    cases hc : I.checkEF1Envies owner i j
    · rfl
    · exact absurd ((I.checkEF1Envies_eq_true_iff owner h ⟨i, hi⟩ ⟨j, hj⟩).1 hc)
        (hall ⟨i, hi⟩ ⟨j, hj⟩)

theorem checkIsNearEF1_eq_true_iff (I : MonotoneBinaryInstance) (owner : List ℕ)
    (h : I.ValidOwner owner) (u : Fin I.numAgents) :
    I.checkIsNearEF1 owner u.val = true ↔
      IsNearEF1 I.valuation u (I.ownerToAlloc owner h) := by
  simp only [checkIsNearEF1, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', isNearEF1_iff, isEF1Happy_iff]
  constructor
  · intro hall i hiu j hE
    rcases hall i.val i.isLt with hEq | hno
    · exact hiu (Fin.ext hEq)
    · have hf := hno j.val j.isLt
      have ht := (I.checkEF1Envies_eq_true_iff owner h i j).2 hE
      rw [hf] at ht
      exact Bool.noConfusion ht
  · intro hall i hi
    by_cases hiu : i = u.val
    · exact Or.inl hiu
    · right
      intro j hj
      cases hc : I.checkEF1Envies owner i j
      · rfl
      · exact absurd ((I.checkEF1Envies_eq_true_iff owner h ⟨i, hi⟩ ⟨j, hj⟩).1 hc)
          (hall ⟨i, hi⟩ (fun hEq => hiu (congrArg Fin.val hEq)) ⟨j, hj⟩)

theorem checkEnvyMono_eq_true_iff (I : MonotoneBinaryInstance) (o1 o2 : List ℕ)
    (h1 : I.ValidOwner o1) (h2 : I.ValidOwner o2) (u : Fin I.numAgents) :
    I.checkEnvyMono o1 o2 u.val = true ↔
      ∀ j : Fin I.numAgents, j ≠ u →
        ef1EnvyAmount I.valuation (I.ownerToAlloc o2 h2) u j ≤
          ef1EnvyAmount I.valuation (I.ownerToAlloc o1 h1) u j := by
  have hpair (j : Fin I.numAgents) :
      I.checkEnvyLePair o1 o2 u.val j.val = true ↔
        ef1EnvyAmount I.valuation (I.ownerToAlloc o2 h2) u j ≤
          ef1EnvyAmount I.valuation (I.ownerToAlloc o1 h1) u j := by
    rw [ef1EnvyAmount_eq, ef1EnvyAmount_eq]
    unfold checkEnvyLePair
    rw [I.valMinusBest_eq_ite_checkValMinusBest o1 h1 u j,
      I.val_eq_ite_checkValBundle o1 h1 u u,
      I.valMinusBest_eq_ite_checkValMinusBest o2 h2 u j,
      I.val_eq_ite_checkValBundle o2 h2 u u]
    cases I.checkValMinusBest o1 u.val j.val <;>
      cases I.checkValBundle o1 u.val u.val <;>
      cases I.checkValMinusBest o2 u.val j.val <;>
      cases I.checkValBundle o2 u.val u.val <;> simp
  simp only [checkEnvyMono, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro hall j hju
    rcases hall j.val j.isLt with hEq | hok
    · exact absurd (Fin.ext hEq) hju
    · exact (hpair j).1 hok
  · intro hall j hj
    by_cases hju : j = u.val
    · exact Or.inl hju
    · exact Or.inr ((hpair ⟨j, hj⟩).2 (hall ⟨j, hj⟩ fun hEq => hju (congrArg Fin.val hEq)))

private theorem list_countP_eq_one_iff {α : Type*} {l : List α} (hl : l.Nodup) (p : α → Bool) :
    l.countP p = 1 ↔ ∃ a ∈ l, p a = true ∧ ∀ b ∈ l, p b = true → b = a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hxnot, hxs⟩ := List.nodup_cons.1 hl
    cases hpx : p x
    · simp only [List.countP_cons, hpx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih hxs,
        List.mem_cons]
      constructor
      · rintro ⟨a, ha, hpa, huniq⟩
        refine ⟨a, Or.inr ha, hpa, fun b hb hpb => ?_⟩
        rcases hb with rfl | hb
        · rw [hpx] at hpb; exact Bool.noConfusion hpb
        · exact huniq b hb hpb
      · rintro ⟨a, rfl | ha, hpa, huniq⟩
        · rw [hpx] at hpa; exact Bool.noConfusion hpa
        · exact ⟨a, ha, hpa, fun b hb hpb => huniq b (Or.inr hb) hpb⟩
    · simp only [List.countP_cons, hpx, ↓reduceIte, Nat.add_eq_right, List.countP_eq_zero,
        List.mem_cons]
      constructor
      · intro hzero
        refine ⟨x, Or.inl rfl, hpx, fun b hb hpb => ?_⟩
        rcases hb with rfl | hb
        · rfl
        · exact absurd hpb (hzero b hb)
      · rintro ⟨a, rfl | ha, _, huniq⟩
        · intro b hb hpb
          exact hxnot (huniq b (Or.inr hb) hpb ▸ hb)
        · exact absurd (huniq x (Or.inl rfl) hpx ▸ ha) hxnot

theorem checkSingleTransfer_eq_true_iff (I : MonotoneBinaryInstance) (o1 o2 : List ℕ) :
    I.checkSingleTransfer o1 o2 = true ↔
      ∃ (h1 : I.ValidOwner o1) (h2 : I.ValidOwner o2),
        IsSingleTransfer (I.ownerToAlloc o1 h1) (I.ownerToAlloc o2 h2) := by
  simp only [checkSingleTransfer, Bool.and_eq_true, checkValidOwner_eq_true_iff, decide_eq_true_eq,
    list_countP_eq_one_iff List.nodup_range, List.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, g, hg, hdiff, huniq⟩
    have hg1 : g < o1.length := by have := h1.1; unfold numItems at this; omega
    have hg2 : g < o2.length := by have := h2.1; unfold numItems at this; omega
    let a : Fin I.numAgents := ⟨o1[g], h1.2 _ (List.getElem_mem hg1)⟩
    let b : Fin I.numAgents := ⟨o2[g], h2.2 _ (List.getElem_mem hg2)⟩
    have hab : a ≠ b := by
      intro hEq
      rw [List.getD_eq_getElem _ _ hg1, List.getD_eq_getElem _ _ hg2] at hdiff
      exact hdiff (congrArg Fin.val hEq)
    let gf : Fin I.numItems := ⟨g, hg⟩
    have hgf : gf ∈ (I.ownerToAlloc o1 h1).bundle a :=
      (I.mem_ownerToAlloc_iff o1 h1 a gf).2 rfl
    refine ⟨h1, h2, a, b, gf, hgf, hab, ?_⟩
    ext i x
    rw [I.mem_ownerToAlloc_iff o2 h2 i x]
    by_cases hxg : x = gf
    · subst hxg
      rcases eq_or_ne i b with rfl | hib
      · simp [BundleAllocation.transferGood_bundle_target, b, gf]
      · rcases eq_or_ne i a with rfl | hia
        · rw [BundleAllocation.transferGood_bundle_source _ _ hgf hab]
          simp only [Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false, and_false,
            iff_false, gf]
          exact fun h => hab (Fin.ext h.symm)
        · rw [BundleAllocation.transferGood_bundle_other _ _ hgf hib hia,
            I.mem_ownerToAlloc_iff o1 h1 i gf]
          have h1' : o1[g] ≠ i.val := fun h => hia (Fin.ext h.symm)
          have h2' : o2[g] ≠ i.val := fun h => hib (Fin.ext h.symm)
          simp only [gf]
          exact ⟨fun h => absurd h h2', fun h => absurd h h1'⟩
    · have hxeq : o1[x.val]'(by have := h1.1; omega) = o2[x.val]'(by have := h2.1; omega) := by
        by_contra hne
        have hget : o1.getD x.val 0 ≠ o2.getD x.val 0 := by
          rw [List.getD_eq_getElem _ _ (by have := h1.1; omega),
            List.getD_eq_getElem _ _ (by have := h2.1; omega)]
          exact hne
        exact hxg (Fin.ext (huniq x.val x.isLt hget))
      rcases eq_or_ne i b with rfl | hib
      · rw [BundleAllocation.transferGood_bundle_target, Finset.mem_insert,
          I.mem_ownerToAlloc_iff o1 h1 b x]
        simp [hxg, hxeq]
      · rcases eq_or_ne i a with rfl | hia
        · rw [BundleAllocation.transferGood_bundle_source _ _ hgf hab, Finset.mem_sdiff,
            Finset.mem_singleton, I.mem_ownerToAlloc_iff o1 h1 a x]
          simp [hxg, hxeq]
        · rw [BundleAllocation.transferGood_bundle_other _ _ hgf hib hia,
            I.mem_ownerToAlloc_iff o1 h1 i x, hxeq]
  · rintro ⟨h1, h2, a, b, gf, hgf, hab, hEq⟩
    refine ⟨⟨h1, h2⟩, gf.val, gf.isLt, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by have := h1.1; omega),
        List.getD_eq_getElem _ _ (by have := h2.1; omega)]
      have h1g : o1[gf.val]'(by have := h1.1; omega) = a.val :=
        (I.mem_ownerToAlloc_iff o1 h1 a gf).1 hgf
      have h2g : o2[gf.val]'(by have := h2.1; omega) = b.val := by
        have hmem : gf ∈ (I.ownerToAlloc o2 h2).bundle b := by
          rw [hEq, BundleAllocation.transferGood_bundle_target]
          exact Finset.mem_insert_self _ _
        exact (I.mem_ownerToAlloc_iff o2 h2 b gf).1 hmem
      rw [h1g, h2g]
      exact fun h => hab (Fin.ext h)
    · intro x hx hdiff
      by_contra hne
      have hx1 : x < o1.length := by have := h1.1; unfold numItems at this; omega
      have hx2 : x < o2.length := by have := h2.1; unfold numItems at this; omega
      let xf : Fin I.numItems := ⟨x, hx⟩
      let i : Fin I.numAgents := ⟨o1[x], h1.2 _ (List.getElem_mem hx1)⟩
      have hxi : xf ∈ (I.ownerToAlloc o1 h1).bundle i := (I.mem_ownerToAlloc_iff o1 h1 i xf).2 rfl
      have hxi2 : xf ∈ (I.ownerToAlloc o2 h2).bundle i := by
        rw [hEq]
        rcases eq_or_ne i b with rfl | hib
        · rw [BundleAllocation.transferGood_bundle_target]; exact Finset.mem_insert_of_mem hxi
        · rcases eq_or_ne i a with rfl | hia
          · rw [BundleAllocation.transferGood_bundle_source _ _ hgf hab]
            exact Finset.mem_sdiff.2 ⟨hxi, by simp [Fin.ext_iff, xf, hne]⟩
          · rw [BundleAllocation.transferGood_bundle_other _ _ hgf hib hia]; exact hxi
      have ho2 : o2[x] = i.val := (I.mem_ownerToAlloc_iff o2 h2 i xf).1 hxi2
      rw [List.getD_eq_getElem _ _ hx1, List.getD_eq_getElem _ _ hx2] at hdiff
      exact hdiff ho2.symm

theorem checkSingleExchange_eq_true_iff (I : MonotoneBinaryInstance) (o1 o2 : List ℕ) :
    I.checkSingleExchange o1 o2 = true ↔
      ∃ (h1 : I.ValidOwner o1) (h2 : I.ValidOwner o2),
        IsSingleExchange (I.ownerToAlloc o1 h1) (I.ownerToAlloc o2 h2) := by
  simp only [checkSingleExchange, Bool.and_eq_true, checkValidOwner_eq_true_iff, List.any_eq_true,
    List.mem_range, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, g1, hg1, g2, hg2, ⟨⟨⟨hdiff, hsw1⟩, hsw2⟩, hrest⟩⟩
    have hg1_1 : g1 < o1.length := by have := h1.1; unfold numItems at this; omega
    have hg2_1 : g2 < o1.length := by have := h1.1; unfold numItems at this; omega
    have hg1_2 : g1 < o2.length := by have := h2.1; unfold numItems at this; omega
    have hg2_2 : g2 < o2.length := by have := h2.1; unfold numItems at this; omega
    rw [List.getD_eq_getElem _ _ hg1_1, List.getD_eq_getElem _ _ hg2_1] at hdiff
    rw [List.getD_eq_getElem _ _ hg1_2, List.getD_eq_getElem _ _ hg2_1] at hsw1
    rw [List.getD_eq_getElem _ _ hg2_2, List.getD_eq_getElem _ _ hg1_1] at hsw2
    let a : Fin I.numAgents := ⟨o1[g1], h1.2 _ (List.getElem_mem hg1_1)⟩
    let b : Fin I.numAgents := ⟨o1[g2], h1.2 _ (List.getElem_mem hg2_1)⟩
    have hab : a ≠ b := fun hEq => hdiff (congrArg Fin.val hEq)
    have hg12 : g1 ≠ g2 := fun hEq => hdiff (by subst hEq; rfl)
    let f1 : Fin I.numItems := ⟨g1, hg1⟩
    let f2 : Fin I.numItems := ⟨g2, hg2⟩
    have hf1 : f1 ∈ (I.ownerToAlloc o1 h1).bundle a := (I.mem_ownerToAlloc_iff o1 h1 a f1).2 rfl
    have hf2 : f2 ∈ (I.ownerToAlloc o1 h1).bundle b := (I.mem_ownerToAlloc_iff o1 h1 b f2).2 rfl
    refine ⟨h1, h2, a, b, hab, f1, hf1, f2, hf2, ?_⟩
    ext i x
    rw [I.mem_ownerToAlloc_iff o2 h2 i x]
    by_cases hx1 : x = f1
    · subst hx1
      rcases eq_or_ne i a with rfl | hia
      · rw [exchangeGood_bundle_left]
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false,
          and_false, or_false, Fin.ext_iff, f1, f2, a, hsw1]
        exact ⟨fun h => absurd h.symm hdiff, fun h => absurd h hg12⟩
      · rcases eq_or_ne i b with rfl | hib
        · rw [exchangeGood_bundle_right]
          simp [Finset.mem_insert, hsw1, b, f1]
        · rw [exchangeGood_bundle_other _ hab hf1 hf2 hia hib, I.mem_ownerToAlloc_iff o1 h1 i f1]
          have h1' : o1[g1] ≠ i.val := fun h => hia (Fin.ext h.symm)
          have h2' : o2[g1] ≠ i.val := fun h => hib (Fin.ext (hsw1.symm.trans h).symm)
          simp only [f1]
          exact ⟨fun h => absurd h h2', fun h => absurd h h1'⟩
    · by_cases hx2 : x = f2
      · subst hx2
        rcases eq_or_ne i a with rfl | hia
        · rw [exchangeGood_bundle_left]
          simp [Finset.mem_insert, hsw2, a, f2]
        · rcases eq_or_ne i b with rfl | hib
          · rw [exchangeGood_bundle_right]
            simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false,
              and_false, or_false, Fin.ext_iff, f1, f2, b, hsw2]
            exact ⟨fun h => absurd h hdiff, fun h => absurd h.symm hg12⟩
          · rw [exchangeGood_bundle_other _ hab hf1 hf2 hia hib, I.mem_ownerToAlloc_iff o1 h1 i f2]
            have h1' : o1[g2] ≠ i.val := fun h => hib (Fin.ext h.symm)
            have h2' : o2[g2] ≠ i.val := fun h => hia (Fin.ext (hsw2.symm.trans h).symm)
            simp only [f2]
            exact ⟨fun h => absurd h h2', fun h => absurd h h1'⟩
      · have hxeq : o2[x.val]'(by have := h2.1; omega) = o1[x.val]'(by have := h1.1; omega) := by
          rcases hrest x.val x.isLt with (h | h) | h
          · exact absurd (Fin.ext h) hx1
          · exact absurd (Fin.ext h) hx2
          · rwa [List.getD_eq_getElem _ _ (by have := h2.1; omega),
              List.getD_eq_getElem _ _ (by have := h1.1; omega)] at h
        rcases eq_or_ne i a with rfl | hia
        · rw [exchangeGood_bundle_left, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton,
            I.mem_ownerToAlloc_iff o1 h1 a x]
          simp [hx1, hx2, hxeq]
        · rcases eq_or_ne i b with rfl | hib
          · rw [exchangeGood_bundle_right, Finset.mem_insert, Finset.mem_sdiff,
              Finset.mem_singleton, I.mem_ownerToAlloc_iff o1 h1 b x]
            simp [hx1, hx2, hxeq]
          · rw [exchangeGood_bundle_other _ hab hf1 hf2 hia hib,
              I.mem_ownerToAlloc_iff o1 h1 i x, hxeq]
  · rintro ⟨h1, h2, a, b, hab, f1, hf1, f2, hf2, hEq⟩
    have hf1_1 : o1[f1.val]'(by have := h1.1; omega) = a.val :=
      (I.mem_ownerToAlloc_iff o1 h1 a f1).1 hf1
    have hf2_1 : o1[f2.val]'(by have := h1.1; omega) = b.val :=
      (I.mem_ownerToAlloc_iff o1 h1 b f2).1 hf2
    have hf1_2 : o2[f1.val]'(by have := h2.1; omega) = b.val := by
      have hmem : f1 ∈ (I.ownerToAlloc o2 h2).bundle b := by
        rw [hEq, exchangeGood_bundle_right]; exact Finset.mem_insert_self _ _
      exact (I.mem_ownerToAlloc_iff o2 h2 b f1).1 hmem
    have hf2_2 : o2[f2.val]'(by have := h2.1; omega) = a.val := by
      have hmem : f2 ∈ (I.ownerToAlloc o2 h2).bundle a := by
        rw [hEq, exchangeGood_bundle_left]; exact Finset.mem_insert_self _ _
      exact (I.mem_ownerToAlloc_iff o2 h2 a f2).1 hmem
    refine ⟨⟨h1, h2⟩, f1.val, f1.isLt, f2.val, f2.isLt, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · rw [List.getD_eq_getElem _ _ (by have := h1.1; omega),
        List.getD_eq_getElem _ _ (by have := h1.1; omega), hf1_1, hf2_1]
      exact fun h => hab (Fin.ext h)
    · rw [List.getD_eq_getElem _ _ (by have := h2.1; omega),
        List.getD_eq_getElem _ _ (by have := h1.1; omega), hf1_2, hf2_1]
    · rw [List.getD_eq_getElem _ _ (by have := h2.1; omega),
        List.getD_eq_getElem _ _ (by have := h1.1; omega), hf2_2, hf1_1]
    · intro x hx
      by_cases hx1 : x = f1.val
      · exact Or.inl (Or.inl hx1)
      · by_cases hx2 : x = f2.val
        · exact Or.inl (Or.inr hx2)
        · right
          have hx1' : x < o1.length := by have := h1.1; unfold numItems at this; omega
          have hx2' : x < o2.length := by have := h2.1; unfold numItems at this; omega
          let xf : Fin I.numItems := ⟨x, hx⟩
          let i : Fin I.numAgents := ⟨o1[x], h1.2 _ (List.getElem_mem hx1')⟩
          have hxi : xf ∈ (I.ownerToAlloc o1 h1).bundle i :=
            (I.mem_ownerToAlloc_iff o1 h1 i xf).2 rfl
          have hxi2 : xf ∈ (I.ownerToAlloc o2 h2).bundle i := by
            rw [hEq]
            rcases eq_or_ne i a with rfl | hia
            · rw [exchangeGood_bundle_left]
              exact Finset.mem_insert_of_mem
                (Finset.mem_sdiff.2 ⟨hxi, by simp [Fin.ext_iff, xf, hx1]⟩)
            · rcases eq_or_ne i b with rfl | hib
              · rw [exchangeGood_bundle_right]
                exact Finset.mem_insert_of_mem
                  (Finset.mem_sdiff.2 ⟨hxi, by simp [Fin.ext_iff, xf, hx2]⟩)
              · rw [exchangeGood_bundle_other _ hab hf1 hf2 hia hib]; exact hxi
          rw [List.getD_eq_getElem _ _ hx2', List.getD_eq_getElem _ _ hx1']
          exact (I.mem_ownerToAlloc_iff o2 h2 i xf).1 hxi2

theorem checkValidTransfer_eq_true_iff (I : MonotoneBinaryInstance) (hu : I.unhappy < I.numAgents)
    (o1 o2 : List ℕ) :
    I.checkValidTransfer o1 o2 = true ↔
      ∃ (h1 : I.ValidOwner o1) (h2 : I.ValidOwner o2),
        IsValidTransfer I.valuation ⟨I.unhappy, hu⟩
          (I.ownerToAlloc o1 h1) (I.ownerToAlloc o2 h2) := by
  simp only [checkValidTransfer, Bool.and_eq_true, checkSingleTransfer_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2, hTr⟩, hN1⟩, hN2⟩, hMono⟩
    exact ⟨h1, h2,
      (I.checkIsNearEF1_eq_true_iff o1 h1 ⟨I.unhappy, hu⟩).1 hN1,
      hTr,
      (I.checkIsNearEF1_eq_true_iff o2 h2 ⟨I.unhappy, hu⟩).1 hN2,
      (I.checkEnvyMono_eq_true_iff o1 o2 h1 h2 ⟨I.unhappy, hu⟩).1 hMono⟩
  · rintro ⟨h1, h2, hN1, hTr, hN2, hMono⟩
    exact ⟨⟨⟨⟨h1, h2, hTr⟩, (I.checkIsNearEF1_eq_true_iff o1 h1 ⟨I.unhappy, hu⟩).2 hN1⟩,
      (I.checkIsNearEF1_eq_true_iff o2 h2 ⟨I.unhappy, hu⟩).2 hN2⟩,
      (I.checkEnvyMono_eq_true_iff o1 o2 h1 h2 ⟨I.unhappy, hu⟩).2 hMono⟩

theorem checkValidOperation_eq_true_iff (I : MonotoneBinaryInstance) (hu : I.unhappy < I.numAgents)
    (o1 o2 : List ℕ) :
    I.checkValidOperation o1 o2 = true ↔
      ∃ (h1 : I.ValidOwner o1) (h2 : I.ValidOwner o2),
        IsValidOperation I.valuation ⟨I.unhappy, hu⟩
          (I.ownerToAlloc o1 h1) (I.ownerToAlloc o2 h2) := by
  simp only [checkValidOperation, Bool.and_eq_true, Bool.or_eq_true,
    checkSingleTransfer_eq_true_iff, checkSingleExchange_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2, hTr⟩ | ⟨h1, h2, hEx⟩, hN1⟩, hN2⟩
    · exact ⟨h1, h2,
        (I.checkIsNearEF1_eq_true_iff o1 h1 ⟨I.unhappy, hu⟩).1 hN1,
        Or.inl hTr,
        (I.checkIsNearEF1_eq_true_iff o2 h2 ⟨I.unhappy, hu⟩).1 hN2⟩
    · exact ⟨h1, h2,
        (I.checkIsNearEF1_eq_true_iff o1 h1 ⟨I.unhappy, hu⟩).1 hN1,
        Or.inr hEx,
        (I.checkIsNearEF1_eq_true_iff o2 h2 ⟨I.unhappy, hu⟩).1 hN2⟩
  · rintro ⟨h1, h2, hN1, hTr | hEx, hN2⟩
    · exact ⟨⟨Or.inl ⟨h1, h2, hTr⟩, (I.checkIsNearEF1_eq_true_iff o1 h1 ⟨I.unhappy, hu⟩).2 hN1⟩,
        (I.checkIsNearEF1_eq_true_iff o2 h2 ⟨I.unhappy, hu⟩).2 hN2⟩
    · exact ⟨⟨Or.inr ⟨h1, h2, hEx⟩, (I.checkIsNearEF1_eq_true_iff o1 h1 ⟨I.unhappy, hu⟩).2 hN1⟩,
        (I.checkIsNearEF1_eq_true_iff o2 h2 ⟨I.unhappy, hu⟩).2 hN2⟩

theorem checkValidInstance_eq_true_iff (I : MonotoneBinaryInstance) :
    I.checkValidInstance = true ↔
      ∃ (hu : I.unhappy < I.numAgents) (hInit : I.ValidOwner I.initial),
        (∀ gens ∈ I.generators, ∀ G ∈ gens, G ≠ [] ∧ ∀ g ∈ G, g < I.numItems) ∧
        IsNearEF1 I.valuation ⟨I.unhappy, hu⟩ (I.ownerToAlloc I.initial hInit) := by
  simp only [checkValidInstance, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, checkValidOwner_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨hu, hgens⟩, hInit⟩, hNear⟩
    exact ⟨hu, hInit, hgens, (I.checkIsNearEF1_eq_true_iff I.initial hInit ⟨I.unhappy, hu⟩).1 hNear⟩
  · rintro ⟨hu, hInit, hgens, hNear⟩
    exact ⟨⟨⟨hu, hgens⟩, hInit⟩,
      (I.checkIsNearEF1_eq_true_iff I.initial hInit ⟨I.unhappy, hu⟩).2 hNear⟩

/-! ### Checker Expansion Lemmas for Downstream Complexity Proofs -/

/-- Formula for `checkValidOwner`. -/
theorem checkValidOwner_eq (I : MonotoneBinaryInstance) (owner : List ℕ) :
    I.checkValidOwner owner =
      (decide (owner.length = I.initial.length) &&
        owner.all fun a => decide (a < I.generators.length)) := rfl

/-- Formula for `checkValBundle`. -/
theorem checkValBundle_eq (I : MonotoneBinaryInstance) (owner : List ℕ) (i j : ℕ) :
    I.checkValBundle owner i j =
      ((I.generators.getD i []).any fun G =>
        !G.isEmpty && G.all fun g => decide (g < owner.length) && decide (owner.getD g 0 = j)) :=
  rfl

/-- Formula for `checkValBundleWithout`. -/
theorem checkValBundleWithout_eq (I : MonotoneBinaryInstance) (owner : List ℕ) (i j x : ℕ) :
    I.checkValBundleWithout owner i j x =
      ((I.generators.getD i []).any fun G =>
        !G.isEmpty && G.all fun g =>
          decide (g ≠ x) && decide (g < owner.length) && decide (owner.getD g 0 = j)) := rfl

/-- Formula for `checkValMinusBest`. -/
theorem checkValMinusBest_eq (I : MonotoneBinaryInstance) (owner : List ℕ) (i j : ℕ) :
    I.checkValMinusBest owner i j =
      ((List.range owner.length).any (fun x => decide (owner.getD x 0 = j)) &&
        (List.range owner.length).all fun x =>
          !(decide (owner.getD x 0 = j)) || I.checkValBundleWithout owner i j x) := rfl

/-- Formula for `checkEF1Envies`. -/
theorem checkEF1Envies_eq (I : MonotoneBinaryInstance) (owner : List ℕ) (i j : ℕ) :
    I.checkEF1Envies owner i j =
      (!(I.checkValBundle owner i i) && I.checkValMinusBest owner i j) := rfl

/-- Formula for `checkIsEF1`. -/
theorem checkIsEF1_eq (I : MonotoneBinaryInstance) (owner : List ℕ) :
    I.checkIsEF1 owner =
      ((List.range I.generators.length).all fun i =>
        (List.range I.generators.length).all fun j => !(I.checkEF1Envies owner i j)) := rfl

/-- Formula for `checkIsNearEF1`. -/
theorem checkIsNearEF1_eq (I : MonotoneBinaryInstance) (owner : List ℕ) (u : ℕ) :
    I.checkIsNearEF1 owner u =
      ((List.range I.generators.length).all fun i =>
        decide (i = u) ||
          (List.range I.generators.length).all fun j => !(I.checkEF1Envies owner i j)) := rfl

/-- Formula for `checkEnvyMono`. -/
theorem checkEnvyMono_eq (I : MonotoneBinaryInstance) (o1 o2 : List ℕ) (u : ℕ) :
    I.checkEnvyMono o1 o2 u =
      ((List.range I.generators.length).all fun j =>
        decide (j = u) || I.checkEnvyLePair o1 o2 u j) := rfl

/-- Formula for `checkSingleTransfer`. -/
theorem checkSingleTransfer_eq (I : MonotoneBinaryInstance) (o1 o2 : List ℕ) :
    I.checkSingleTransfer o1 o2 =
      (I.checkValidOwner o1 && I.checkValidOwner o2 &&
        decide (((List.range I.initial.length).countP fun g =>
          decide (o1.getD g 0 ≠ o2.getD g 0)) = 1)) := rfl

/-- Formula for `checkSingleExchange`. -/
theorem checkSingleExchange_eq (I : MonotoneBinaryInstance) (o1 o2 : List ℕ) :
    I.checkSingleExchange o1 o2 =
      (I.checkValidOwner o1 && I.checkValidOwner o2 &&
        (List.range I.initial.length).any fun g1 =>
          (List.range I.initial.length).any fun g2 =>
            decide (o1.getD g1 0 ≠ o1.getD g2 0) &&
            decide (o2.getD g1 0 = o1.getD g2 0) &&
            decide (o2.getD g2 0 = o1.getD g1 0) &&
            (List.range I.initial.length).all fun x =>
              decide (x = g1) || decide (x = g2) || decide (o2.getD x 0 = o1.getD x 0)) := rfl

/-- Formula for `checkValidTransfer`. -/
theorem checkValidTransfer_eq (I : MonotoneBinaryInstance) (o1 o2 : List ℕ) :
    I.checkValidTransfer o1 o2 =
      (I.checkSingleTransfer o1 o2 &&
        I.checkIsNearEF1 o1 I.unhappy &&
        I.checkIsNearEF1 o2 I.unhappy &&
        I.checkEnvyMono o1 o2 I.unhappy) := rfl

/-- Formula for `checkValidOperation`. -/
theorem checkValidOperation_eq (I : MonotoneBinaryInstance) (o1 o2 : List ℕ) :
    I.checkValidOperation o1 o2 =
      ((I.checkSingleTransfer o1 o2 || I.checkSingleExchange o1 o2) &&
        I.checkIsNearEF1 o1 I.unhappy &&
        I.checkIsNearEF1 o2 I.unhappy) := rfl

/-- Formula for `checkValidInstance`. -/
theorem checkValidInstance_eq (I : MonotoneBinaryInstance) :
    I.checkValidInstance =
      (decide (I.unhappy < I.generators.length) &&
        I.generators.all (fun gens =>
          gens.all fun G => !G.isEmpty && G.all fun g => decide (g < I.initial.length)) &&
        I.checkValidOwner I.initial &&
        I.checkIsNearEF1 I.initial I.unhappy) := rfl

end MonotoneBinaryInstance

end Papers.arxiv_2410_14421
