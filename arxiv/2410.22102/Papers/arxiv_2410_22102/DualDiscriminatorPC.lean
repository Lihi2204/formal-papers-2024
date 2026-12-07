module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpitha P. Bharathi, Monaldo Mastrolilli,
   "Ideal Membership Problem for Boolean Minority and Dual Discriminator", arXiv:2410.22102,
   https://arxiv.org/abs/2410.22102, DOI: https://doi.org/10.1137/23m1556010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22102.DualDiscriminatorNet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual Discriminator: Polynomial-Time Path Consistency and Chained Permutation Constraints

This module develops the polynomial-time constraint-propagation and binary-relation structure
theory of Section 4 (including Section 4.1, Algorithm 2 `alg:BuildingCPC`, and Lemma 4.2
`rem:X_CPCi are independent`) of Arpitha P. Bharathi and Monaldo Mastrolilli, *Ideal Membership
Problem for Boolean Minority and Dual Discriminator* (`arXiv:2410.22102`), for an arbitrary
finite domain `D : Finset ℚ` and constraint language `Γ : Language D` closed under the dual
discriminator polymorphism `∇`, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2410_22102.domList`: canonical bit-sorted list enumerating `D : Finset ℚ`.
* `Papers.arxiv_2410_22102.stabilizePC`: executable polynomial-time path-consistency algorithm
  computing the exact unary projections `S_p = π_p(Sol(C))` and binary projections
  `V_{p,q} = π_{p,q}(Sol(C))` of a `CSP(Γ)` instance `C`.
* `Papers.arxiv_2410_22102.buildPermClasses`: executable Algorithm 2 (`alg:BuildingCPC`,
  `main.tex:924–975`) partitioning variables of a chosen domain-size threshold into maximal
  chained-permutation equivalence classes (`CPC_i`).
* `Papers.arxiv_2410_22102.cpcClasses`: the chained permutation constraint variable classes
  `X_i` (`|S_p| ≥ 3`) produced by Algorithm 2 for an instance `C : Instance Γ`.
* `Papers.arxiv_2410_22102.cpcColumnSplit`: partition of a chained permutation class `X_i` into
  equal-column substitutions `S_i = {(j, r_E) | j < r_E}` and sorted distinct-column
  representatives `Y_i` of cardinality `|Y_i| ≤ D.card.factorial`.

## Main results

* `Papers.arxiv_2410_22102.stabilizePC_exact`: soundness and completeness of path consistency via
  Baker–Pixley (`PaperLib.Polymorphism.IsMajorityOp.mem_iff_pairwise_proj`) and global pair
  extension (`PaperLib.Polymorphism.IsMajorityOp.exists_solution_extending_pair`): either some
  unary domain `S_p` is empty and `C.solutions = ∅`, or every `V_{p,q}` equals the exact binary
  projection `π_{p,q}(C.solutions)` and is preserved by `dualDiscriminator` (hence is a
  permutation, a complete relation, or a two-fan).
* `Papers.arxiv_2410_22102.polytime_stabilizePC`: polynomial-time computability of `stabilizePC`
  on deterministic multi-tape Turing machines.
* `Papers.arxiv_2410_22102.lem_X_CPCi_are_independent` (Lemma 4.2, `rem:X_CPCi are independent`,
  `main.tex:885–887`): the variable sets `X_i` of distinct chained permutation constraints are
  pairwise disjoint, every intra-class pair `(p, q) ∈ X_i × X_i` has a permutation projection
  `V_{p,q}` of size `≥ 3`, and no inter-class pair has a permutation projection.
* `Papers.arxiv_2410_22102.cpcColumnSplit_card_le_factorial`: every chained permutation class
  has at most `D.card.factorial` distinct-column representative variables (`|Y_i| ≤ |D|!`).

## References

* Arpitha P. Bharathi, Monaldo Mastrolilli, *Ideal Membership Problem for Boolean Minority and Dual
  Discriminator*, `arXiv:2410.22102`, Sections 4 and 4.1.
* Peter G. Jeavons, David A. Cohen, Martin C. Cooper, *Constraints, consistency and closure*,
  Artificial Intelligence 101 (1998), 251–265.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial Turing.MultiTapeTM PaperLib PaperLib.Polymorphism PaperLib.MonomialOrder
/-! ### Section 4.1: Binary classifiers, Algorithm 2 (`alg:BuildingCPC`), and Lemma 4.2 -/

section ChainedPermutationConstraints

/-- Executable test whether `V_{p,q}` in `net` is a permutation (bijection `S_p → S_q`). -/
@[expose]
def netIsPerm (n m : ℕ) (net : RawNet) (p q : ℕ) : Bool :=
  let sp := netDomIndices n m net p
  let sq := netDomIndices n m net q
  !sp.isEmpty &&
  sp.all (fun a ↦ ((List.range m).filter fun b ↦ netEntry n m net p q a b).length == 1) &&
  sq.all (fun b ↦ ((List.range m).filter fun a ↦ netEntry n m net p q a b).length == 1)

/-- Executable test whether `V_{p,q}` is the identity `{(a, a) | a ∈ S_p}` (`S_p = S_q`). -/
@[expose]
def netIsIdentity (n m : ℕ) (net : RawNet) (p q : ℕ) : Bool :=
  (List.range m).all fun a ↦
    (List.range m).all fun b ↦
      netEntry n m net p q a b == (if a = b then netDomEntry n m net p a else false)

/-- Executable test whether `V_{p,q} = S_p × S_q` is a complete binary relation. -/
@[expose]
def netIsComplete (n m : ℕ) (net : RawNet) (p q : ℕ) : Bool :=
  let sp := netDomIndices n m net p
  let sq := netDomIndices n m net q
  !sp.isEmpty && !sq.isEmpty &&
  sp.all (fun a ↦ sq.all fun b ↦ netEntry n m net p q a b)

/-- Executable finder of a two-fan center `(a, b) ∈ S_p × S_q` with
`V_{p,q} = ({a} × S_q) ∪ (S_p × {b})`. -/
@[expose]
def netFindTwoFan (n m : ℕ) (net : RawNet) (p q : ℕ) : Option (ℕ × ℕ) :=
  let sp := netDomIndices n m net p
  let sq := netDomIndices n m net q
  let cands := sp.flatMap fun a ↦ sq.map fun b ↦ (a, b)
  cands.find? fun ab ↦
    sq.all (fun b ↦ netEntry n m net p q ab.1 b) &&
    sp.all (fun a ↦ netEntry n m net p q a ab.2) &&
    sp.all (fun a ↦ sq.all fun b ↦
      !netEntry n m net p q a b || decide (a = ab.1) || decide (b = ab.2))

/-- Unique partner `b < m` of `a` under a permutation relation `V_{p,q}` (default `0`). -/
@[expose]
def netPermPartner (n m : ℕ) (net : RawNet) (p q a : ℕ) : ℕ :=
  ((List.range m).find? fun b ↦ netEntry n m net p q a b).getD 0

/-- **Algorithm 2** (`alg:BuildingCPC`, `main.tex:924–975`): partition all variables `p < n`
satisfying a domain-size predicate (`minCard ≤ |S_p|` and `(maxCard = 0 ∨ |S_p| ≤ maxCard)`) into
maximal chained-permutation equivalence classes, each in strictly ascending variable order. -/
@[expose]
def buildPermClasses (n m minCard maxCard : ℕ) (net : RawNet) : List (List ℕ) :=
  let active := (List.range n).filter fun p ↦
    let sz := (netDomIndices n m net p).length
    decide (minCard ≤ sz ∧ (maxCard = 0 ∨ sz ≤ maxCard))
  active.foldl
    (fun cls p ↦
      if cls.any (fun c ↦ p ∈ c) then cls
      else cls ++ [active.filter fun q ↦ netIsPerm n m net p q])
    []

/-- The chained permutation constraint classes `X_i` (`|S_p| ≥ 3`) constructed by Algorithm 2. -/
@[expose]
def cpcRawClasses (n m : ℕ) (net : RawNet) : List (List ℕ) :=
  buildPermClasses n m 3 0 net

/-- The size-2 bijection variable classes (`|S_p| = 2`) of `net`. -/
@[expose]
def size2RawClasses (n m : ℕ) (net : RawNet) : List (List ℕ) :=
  buildPermClasses n m 2 2 net

/-- The singleton-domain variables (`|S_p| = 1`) of `net`, paired with their unique value index. -/
@[expose]
def singletonRawVars (n m : ℕ) (net : RawNet) : List (ℕ × ℕ) :=
  ((List.range n).filter fun p ↦ decide ((netDomIndices n m net p).length = 1)).map fun p ↦
    (p, (netDomIndices n m net p).headD 0)

/-- Partition a sorted CPC class `X_i : List ℕ` into equal-column substitutions
`S_i = [(j, r_E), …]` (with `j < r_E = max E` and `V_{j, r_E} = Δ`) and sorted distinct-column
representatives `Y_i : List ℕ` (with `|Y_i| ≤ m!`). -/
@[expose]
def cpcColumnSplit (n m : ℕ) (net : RawNet) (xi : List ℕ) : List (ℕ × ℕ) × List ℕ :=
  let colGroups : List (List ℕ) :=
    xi.foldl
      (fun gs p ↦
        if gs.any (fun g ↦ p ∈ g) then gs
        else gs ++ [xi.filter fun q ↦ netIsIdentity n m net p q])
      []
  let subs : List (ℕ × ℕ) :=
    colGroups.flatMap fun g ↦
      let rep := g.getLastD 0
      (g.filter fun j ↦ decide (j ≠ rep)).map fun j ↦ (j, rep)
  let reps : List ℕ :=
    (List.range n).filter fun r ↦ colGroups.any fun g ↦ decide (g.getLastD n = r)
  (subs, reps)

/-- Typed chained permutation constraint variable sets `X_i : Finset (Fin C.numVars)` produced by
Algorithm 2 for a `CSP(Γ)` instance `C`. -/
@[expose]
noncomputable def cpcClasses {D : Finset ℚ} {Γ : Language D} (C : Instance Γ) :
    List (Finset (Fin C.numVars)) :=
  let n := C.numVars
  let net := stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C)
  (cpcRawClasses n D.card net).map fun xi ↦
    (xi.filterMap fun p ↦ if h : p < n then some ⟨p, h⟩ else none).toFinset

/-- All-quantifier characterization of `netIsIdentity`. -/
theorem netIsIdentity_eq_all (n m : ℕ) (net : RawNet) (p q : ℕ) :
    netIsIdentity n m net p q =
      ((List.range m).all fun a ↦
        (List.range m).all fun b ↦
          netEntry n m net p q a b == (if a = b then netDomEntry n m net p a else false)) := rfl

/-- Conjunction characterization of `netIsComplete`. -/
theorem netIsComplete_eq_and (n m : ℕ) (net : RawNet) (p q : ℕ) :
    netIsComplete n m net p q =
      (!(netDomIndices n m net p).isEmpty && !(netDomIndices n m net q).isEmpty &&
        (netDomIndices n m net p).all (fun a ↦
          (netDomIndices n m net q).all fun b ↦ netEntry n m net p q a b)) := rfl

/-- Finder characterization of `netFindTwoFan`. -/
theorem netFindTwoFan_eq_find (n m : ℕ) (net : RawNet) (p q : ℕ) :
    netFindTwoFan n m net p q =
      let sp := netDomIndices n m net p
      let sq := netDomIndices n m net q
      (sp.flatMap fun a ↦ sq.map fun b ↦ (a, b)).find? fun ab ↦
        sq.all (fun b ↦ netEntry n m net p q ab.1 b) &&
        sp.all (fun a ↦ netEntry n m net p q a ab.2) &&
        sp.all (fun a ↦ sq.all fun b ↦
          !netEntry n m net p q a b || decide (a = ab.1) || decide (b = ab.2)) := rfl

/-- Lookup characterization of `netPermPartner`. -/
theorem netPermPartner_eq_getD (n m : ℕ) (net : RawNet) (p q a : ℕ) :
    netPermPartner n m net p q a =
      ((List.range m).find? fun b ↦ netEntry n m net p q a b).getD 0 := rfl

/-- Over `0` variables, `cpcRawClasses 0 m net = []`. -/
theorem cpcRawClasses_zero (m : ℕ) (net : RawNet) : cpcRawClasses 0 m net = [] := rfl

/-- Over `0` variables, `size2RawClasses 0 m net = []`. -/
theorem size2RawClasses_zero (m : ℕ) (net : RawNet) : size2RawClasses 0 m net = [] := rfl

/-- Map-filter characterization of `singletonRawVars`. -/
theorem singletonRawVars_eq_map_filter (n m : ℕ) (net : RawNet) :
    singletonRawVars n m net =
      ((List.range n).filter fun p ↦ decide ((netDomIndices n m net p).length = 1)).map fun p ↦
        (p, (netDomIndices n m net p).headD 0) := rfl

/-- Pair characterization of `cpcColumnSplit`. -/
theorem cpcColumnSplit_eq_pair (n m : ℕ) (net : RawNet) (xi : List ℕ) :
    cpcColumnSplit n m net xi =
      let colGroups : List (List ℕ) :=
        xi.foldl
          (fun gs p ↦
            if gs.any (fun g ↦ p ∈ g) then gs
            else gs ++ [xi.filter fun q ↦ netIsIdentity n m net p q])
          []
      (colGroups.flatMap (fun g ↦
        let rep := g.getLastD 0
        (g.filter fun j ↦ decide (j ≠ rep)).map fun j ↦ (j, rep)),
       (List.range n).filter fun r ↦ colGroups.any fun g ↦ decide (g.getLastD n = r)) := rfl

/-- Map characterization of `cpcClasses`. -/
theorem cpcClasses_eq_map {D : Finset ℚ} {Γ : Language D} (C : Instance Γ) :
    cpcClasses C =
      (cpcRawClasses C.numVars D.card
        (stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C))).map fun xi ↦
          (xi.filterMap fun p ↦ if h : p < C.numVars then some ⟨p, h⟩ else none).toFinset := rfl

/-! ### Exact equivalences for binary classifiers and proofs of Lemma 4.2 and `|Y_i| ≤ |D|!` -/

/-- In a path-consistent `netRel`, every `x ∈ netDom p` has a right partner in `netDom q`. -/
theorem pc_exists_right {D : Finset ℚ} {n : ℕ} {net : RawNet}
    (hpc : IsPathConsistentNetwork (netRel (D := D) n net)) (p q : Fin n) {x : D}
    (hx : x ∈ netDom n net p) :
    ∃ y ∈ netDom n net q, (x, y) ∈ netRel n net p q := by
  obtain ⟨y, hxy, _⟩ := hpc.comp p q p x x hx
  exact ⟨y, hpc.snd_diag hxy, hxy⟩

/-- Helper: in a path-consistent `netRel`, every `y ∈ netDom q` has a left partner in `netDom p`. -/
theorem pc_exists_left {D : Finset ℚ} {n : ℕ} {net : RawNet}
    (hpc : IsPathConsistentNetwork (netRel (D := D) n net)) (p q : Fin n) {y : D}
    (hy : y ∈ netDom n net q) :
    ∃ x ∈ netDom n net p, (x, y) ∈ netRel n net p q := by
  obtain ⟨x, hyx, _⟩ := hpc.comp q p q y y hy
  exact ⟨x, hpc.snd_diag hyx, hpc.symm q p y x hyx⟩

/-- Equivalence between `netIsPerm` and `IsPermutationBinaryRel` on a path-consistent network. -/
theorem netIsPerm_iff {D : Finset ℚ} {n : ℕ} {net : RawNet}
    (hpc : IsPathConsistentNetwork (netRel (D := D) n net))
    (hdom : ∀ r : Fin n, (netDom (D := D) n net r).Nonempty) (p q : Fin n) :
    netIsPerm n D.card net p.1 q.1 = true ↔
      IsPermutationBinaryRel (netRel (D := D) n net p q) := by
  set m := D.card
  have hsp : ∀ a, a ∈ netDomIndices n m net p.1 ↔
      ∃ ha : a < m, idxToDom ⟨a, ha⟩ ∈ netDom n net p := fun a ↦ by
    simp only [netDomIndices_eq_filter, List.mem_filter, List.mem_range]
    refine ⟨fun ⟨ha, h⟩ ↦ ⟨ha, ?_⟩, fun ⟨ha, h⟩ ↦ ⟨ha, ?_⟩⟩
    · change netDomEntry n m net p.1 (domToIdx (idxToDom ⟨a, ha⟩)).1 = true
      rwa [domToIdx_idxToDom ⟨a, ha⟩]
    · change netDomEntry n m net p.1 (domToIdx (idxToDom ⟨a, ha⟩)).1 = true at h
      rwa [domToIdx_idxToDom ⟨a, ha⟩] at h
  have hsq : ∀ b, b ∈ netDomIndices n m net q.1 ↔
      ∃ hb : b < m, idxToDom ⟨b, hb⟩ ∈ netDom n net q := fun b ↦ by
    simp only [netDomIndices_eq_filter, List.mem_filter, List.mem_range]
    refine ⟨fun ⟨hb, h⟩ ↦ ⟨hb, ?_⟩, fun ⟨hb, h⟩ ↦ ⟨hb, ?_⟩⟩
    · change netDomEntry n m net q.1 (domToIdx (idxToDom ⟨b, hb⟩)).1 = true
      rwa [domToIdx_idxToDom ⟨b, hb⟩]
    · change netDomEntry n m net q.1 (domToIdx (idxToDom ⟨b, hb⟩)).1 = true at h
      rwa [domToIdx_idxToDom ⟨b, hb⟩] at h
  have hlen1_iff : ∀ (l : List ℕ), l.Nodup →
      (l.length = 1 ↔ (∃ z, z ∈ l) ∧ ∀ z₁ ∈ l, ∀ z₂ ∈ l, z₁ = z₂) := by
    intro l hnd
    cases l with
    | nil => simp
    | cons u us =>
      cases us with
      | nil => simp
      | cons v vs =>
        obtain ⟨hu, _⟩ := List.nodup_cons.1 hnd
        have hne : u ≠ v := fun h ↦ hu (h ▸ List.mem_cons_self)
        refine ⟨fun h ↦ by simp at h, fun ⟨_, hall⟩ ↦ absurd (hall u (by simp) v (by simp)) hne⟩
  simp only [netIsPerm, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨_, hrow⟩, hcol⟩
    refine ⟨fun x y₁ y₂ h1 h2 ↦ ?_, fun x₁ x₂ y h1 h2 ↦ ?_⟩
    · have hx : x ∈ netDom n net p := hpc.fst_diag p q x y₁ h1
      have ha : (domToIdx x).1 ∈ netDomIndices n m net p.1 :=
        (hsp _).2 ⟨(domToIdx x).2, by rwa [idxToDom_domToIdx x]⟩
      have hl := (hlen1_iff _ (List.nodup_range.filter _)).1 (hrow _ ha)
      have hb1 : (domToIdx y₁).1 ∈ (List.range m).filter
          (fun b ↦ netEntry n m net p.1 q.1 (domToIdx x).1 b) :=
        List.mem_filter.2 ⟨List.mem_range.2 (domToIdx y₁).2, h1⟩
      have hb2 : (domToIdx y₂).1 ∈ (List.range m).filter
          (fun b ↦ netEntry n m net p.1 q.1 (domToIdx x).1 b) :=
        List.mem_filter.2 ⟨List.mem_range.2 (domToIdx y₂).2, h2⟩
      exact (domEquivFin D).injective (Fin.ext (hl.2 _ hb1 _ hb2))
    · have hy : y ∈ netDom n net q := hpc.snd_diag h1
      have hb : (domToIdx y).1 ∈ netDomIndices n m net q.1 :=
        (hsq _).2 ⟨(domToIdx y).2, by rwa [idxToDom_domToIdx y]⟩
      have hl := (hlen1_iff _ (List.nodup_range.filter _)).1 (hcol _ hb)
      have ha1 : (domToIdx x₁).1 ∈ (List.range m).filter
          (fun a ↦ netEntry n m net p.1 q.1 a (domToIdx y).1) :=
        List.mem_filter.2 ⟨List.mem_range.2 (domToIdx x₁).2, h1⟩
      have ha2 : (domToIdx x₂).1 ∈ (List.range m).filter
          (fun a ↦ netEntry n m net p.1 q.1 a (domToIdx y).1) :=
        List.mem_filter.2 ⟨List.mem_range.2 (domToIdx x₂).2, h2⟩
      exact (domEquivFin D).injective (Fin.ext (hl.2 _ ha1 _ ha2))
  · rintro ⟨hleft, hright⟩
    obtain ⟨x₀, hx₀⟩ := hdom p
    have hne : (netDomIndices n m net p.1).isEmpty = false := by
      have hm0 : (domToIdx x₀).1 ∈ netDomIndices n m net p.1 :=
        (hsp _).2 ⟨(domToIdx x₀).2, by rwa [idxToDom_domToIdx x₀]⟩
      cases hl : netDomIndices n m net p.1 with
      | nil => rw [hl] at hm0; cases hm0
      | cons _ _ => rfl
    refine ⟨⟨hne, fun a ha ↦ ?_⟩, fun b hb ↦ ?_⟩
    · obtain ⟨ham, hxd⟩ := (hsp a).1 ha
      obtain ⟨y, _, hxy⟩ := pc_exists_right hpc p q hxd
      refine (hlen1_iff _ (List.nodup_range.filter _)).2 ⟨⟨(domToIdx y).1, List.mem_filter.2
        ⟨List.mem_range.2 (domToIdx y).2, by
          simpa [mem_netRel_iff, m] using hxy⟩⟩, fun b₁ h1 b₂ h2 ↦ ?_⟩
      obtain ⟨hb1, he1⟩ := List.mem_filter.1 h1
      obtain ⟨hb2, he2⟩ := List.mem_filter.1 h2
      have hr1 : (idxToDom ⟨a, ham⟩, idxToDom ⟨b₁, List.mem_range.1 hb1⟩) ∈
          netRel n net p q := by
        simpa [mem_netRel_iff, domToIdx_idxToDom] using he1
      have hr2 : (idxToDom ⟨a, ham⟩, idxToDom ⟨b₂, List.mem_range.1 hb2⟩) ∈
          netRel n net p q := by
        simpa [mem_netRel_iff, domToIdx_idxToDom] using he2
      have := congrArg (fun d ↦ (domToIdx d).1) (hleft _ _ _ hr1 hr2)
      simpa [domToIdx_idxToDom] using this
    · obtain ⟨hbm, hyd⟩ := (hsq b).1 hb
      obtain ⟨x, _, hxy⟩ := pc_exists_left hpc p q hyd
      refine (hlen1_iff _ (List.nodup_range.filter _)).2 ⟨⟨(domToIdx x).1, List.mem_filter.2
        ⟨List.mem_range.2 (domToIdx x).2, by
          simpa [mem_netRel_iff, m] using hxy⟩⟩, fun a₁ h1 a₂ h2 ↦ ?_⟩
      obtain ⟨ha1, he1⟩ := List.mem_filter.1 h1
      obtain ⟨ha2, he2⟩ := List.mem_filter.1 h2
      have hr1 :
          (idxToDom ⟨a₁, List.mem_range.1 ha1⟩, idxToDom ⟨b, hbm⟩) ∈ netRel n net p q := by
        simpa [mem_netRel_iff, domToIdx_idxToDom] using he1
      have hr2 : (idxToDom ⟨a₂, List.mem_range.1 ha2⟩, idxToDom ⟨b, hbm⟩) ∈ netRel n net p q := by
        simpa [mem_netRel_iff, domToIdx_idxToDom] using he2
      have := congrArg (fun d ↦ (domToIdx d).1) (hright _ _ _ hr1 hr2)
      simpa [domToIdx_idxToDom] using this

/-- On a path-consistent network, `IsPermutationBinaryRel (netRel n net p q)` is an equivalence
relation on `Fin n` and forces `|netDom p| = |netDom q|`. -/
theorem isPermutationRel_equiv_of_pc {D : Finset ℚ} {n : ℕ} {net : RawNet}
    (hpc : IsPathConsistentNetwork (netRel (D := D) n net)) :
    (∀ p : Fin n, IsPermutationBinaryRel (netRel (D := D) n net p p)) ∧
    (∀ p q : Fin n, IsPermutationBinaryRel (netRel (D := D) n net p q) →
      IsPermutationBinaryRel (netRel (D := D) n net q p) ∧
      (netDomIndices n D.card net p.1).length = (netDomIndices n D.card net q.1).length) ∧
    (∀ p q r : Fin n,
      IsPermutationBinaryRel (netRel (D := D) n net p q) →
      IsPermutationBinaryRel (netRel (D := D) n net q r) →
      IsPermutationBinaryRel (netRel (D := D) n net p r)) := by
  refine ⟨fun p ↦ ?_, fun p q hpq ↦ ⟨?_, ?_⟩, fun p q r hpq hqr ↦ ?_⟩
  · exact ⟨fun u y₁ y₂ h1 h2 ↦ (hpc.diag p u y₁ h1).symm.trans (hpc.diag p u y₂ h2),
      fun x₁ x₂ v h1 h2 ↦ (hpc.diag p x₁ v h1).trans (hpc.diag p x₂ v h2).symm⟩
  · obtain ⟨hl, hr⟩ := hpq
    exact ⟨fun b a₁ a₂ h1 h2 ↦ hr a₁ a₂ b (hpc.symm q p b a₁ h1) (hpc.symm q p b a₂ h2),
      fun b₁ b₂ a h1 h2 ↦ hl a b₁ b₂ (hpc.symm q p b₁ a h1) (hpc.symm q p b₂ a h2)⟩
  · set sp := (netDomIndices n D.card net p.1).toFinset
    set sq := (netDomIndices n D.card net q.1).toFinset
    have hnd_p : (netDomIndices n D.card net p.1).Nodup := List.nodup_range.filter _
    have hnd_q : (netDomIndices n D.card net q.1).Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd_p, ← List.toFinset_card_of_nodup hnd_q]
    refine Finset.card_bij (fun a _ ↦ netPermPartner n D.card net p.1 q.1 a)
      (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun b hb ↦ ?_)
    · obtain ⟨ham, hda⟩ := List.mem_filter.1 (List.mem_toFinset.1 ha)
      have ham' := List.mem_range.1 ham
      have hxd : idxToDom ⟨a, ham'⟩ ∈ netDom n net p := by
        simpa [mem_netDom_iff_entry, domToIdx_idxToDom] using hda
      obtain ⟨y, _, hxy⟩ := pc_exists_right hpc p q hxd
      cases hf : (List.range D.card).find?
          (fun b ↦ netEntry n D.card net p.1 q.1 a b) with
      | none =>
        have := List.find?_eq_none.1 hf (domToIdx y).1 (List.mem_range.2 (domToIdx y).2)
        have he : netEntry n D.card net p.1 q.1 a (domToIdx y).1 = true := by
          simpa [mem_netRel_iff] using hxy
        simp [he] at this
      | some b =>
        have hbm := List.mem_range.1 (List.mem_of_find?_eq_some hf)
        have hbe := List.find?_some hf
        have hrel : (idxToDom ⟨a, ham'⟩, idxToDom ⟨b, hbm⟩) ∈ netRel n net p q := by
          simpa [mem_netRel_iff, domToIdx_idxToDom] using hbe
        have hyd := hpc.snd_diag hrel
        dsimp only [netPermPartner]; rw [hf, Option.getD_some]
        exact List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_range.2 hbm,
          by simpa [mem_netRel_iff, netDomEntry_eq_netEntry] using hyd⟩)
    · have hrel_of : ∀ a ∈ sp,
          ∃ (ha : a < D.card) (hb : netPermPartner n D.card net p.1 q.1 a < D.card),
            (idxToDom ⟨a, ha⟩, idxToDom ⟨netPermPartner n D.card net p.1 q.1 a, hb⟩) ∈
              netRel n net p q := fun a ha ↦ by
        obtain ⟨ham, hda⟩ := List.mem_filter.1 (List.mem_toFinset.1 ha)
        have ham' := List.mem_range.1 ham
        have hxd : idxToDom ⟨a, ham'⟩ ∈ netDom n net p := by
          simpa [mem_netDom_iff_entry, domToIdx_idxToDom] using hda
        obtain ⟨y, _, hxy⟩ := pc_exists_right hpc p q hxd
        cases hf : (List.range D.card).find? (fun b ↦ netEntry n D.card net p.1 q.1 a b) with
        | none =>
          have := List.find?_eq_none.1 hf (domToIdx y).1 (List.mem_range.2 (domToIdx y).2)
          have he : netEntry n D.card net p.1 q.1 a (domToIdx y).1 = true := by
            simpa [mem_netRel_iff] using hxy
          simp [he] at this
        | some b =>
          have hbm := List.mem_range.1 (List.mem_of_find?_eq_some hf)
          have hbe := List.find?_some hf
          refine ⟨ham', by simp [netPermPartner, hf, hbm], ?_⟩
          simp only [netPermPartner, hf, Option.getD_some]
          simpa [mem_netRel_iff, domToIdx_idxToDom] using hbe
      obtain ⟨h1a, h1b, hr1⟩ := hrel_of a₁ ha₁
      obtain ⟨h2a, h2b, hr2⟩ := hrel_of a₂ ha₂
      have hsame_b : idxToDom (D := D) ⟨_, h1b⟩ = idxToDom ⟨_, h2b⟩ := by
        congr 1; exact Fin.ext heq
      rw [hsame_b] at hr1
      have := congrArg (fun d ↦ (domToIdx d).1) (hpq.2 _ _ _ hr1 hr2)
      simpa [domToIdx_idxToDom] using this
    · obtain ⟨hbm, hdb⟩ := List.mem_filter.1 (List.mem_toFinset.1 hb)
      have hbm' := List.mem_range.1 hbm
      have hyd : idxToDom ⟨b, hbm'⟩ ∈ netDom n net q := by
        simpa [mem_netDom_iff_entry, domToIdx_idxToDom] using hdb
      obtain ⟨x, hx, hxy⟩ := pc_exists_left hpc p q hyd
      let a := (domToIdx x).1
      have ha_sp : a ∈ sp := List.mem_toFinset.2 (List.mem_filter.2
        ⟨List.mem_range.2 (domToIdx x).2, hx⟩)
      refine ⟨a, ha_sp, ?_⟩
      cases hf : (List.range D.card).find? (fun b' ↦ netEntry n D.card net p.1 q.1 a b') with
      | none =>
        have := List.find?_eq_none.1 hf b hbm
        have he : netEntry n D.card net p.1 q.1 a b = true := by
          simpa [mem_netRel_iff, a, domToIdx_idxToDom] using hxy
        simp [he] at this
      | some b' =>
        have hb'm := List.mem_range.1 (List.mem_of_find?_eq_some hf)
        have hrel' : (x, idxToDom ⟨b', hb'm⟩) ∈ netRel n net p q := by
          simpa [mem_netRel_iff, a, domToIdx_idxToDom, idxToDom_domToIdx] using
            List.find?_some hf
        have := congrArg (fun d ↦ (domToIdx d).1) (hpq.1 x _ _ hrel' hxy)
        simp only [netPermPartner, hf, Option.getD_some]
        simpa [domToIdx_idxToDom] using this
  · refine ⟨fun x z₁ z₂ h1 h2 ↦ ?_, fun x₁ x₂ z h1 h2 ↦ ?_⟩
    · obtain ⟨y₁, hxy₁, hy₁z₁⟩ := hpc.comp p q r x z₁ h1
      obtain ⟨y₂, hxy₂, hy₂z₂⟩ := hpc.comp p q r x z₂ h2
      have hy : y₁ = y₂ := hpq.1 x y₁ y₂ hxy₁ hxy₂
      subst hy
      exact hqr.1 y₁ z₁ z₂ hy₁z₁ hy₂z₂
    · obtain ⟨y₁, hxy₁, hy₁z⟩ := hpc.comp p q r x₁ z h1
      obtain ⟨y₂, hxy₂, hy₂z⟩ := hpc.comp p q r x₂ z h2
      have hy : y₁ = y₂ := hqr.2 y₁ y₂ z hy₁z hy₂z
      subst hy
      exact hpq.2 x₁ x₂ y₁ hxy₁ hxy₂

/-- Greedy equivalence-class partition by `foldl` over an active vertex list. -/
abbrev foldlEquivClasses (active : List ℕ) (rel : ℕ → ℕ → Bool) : List (List ℕ) :=
  active.foldl
    (fun acc p ↦ if acc.any (fun c ↦ p ∈ c) then acc else acc ++ [active.filter (rel p)]) []

/-- General equivalence-class partition lemma for `foldl`-based greedy class grouping. -/
theorem foldl_equivClasses_spec {active : List ℕ} (hsorted : active.Pairwise (· < ·))
    {rel : ℕ → ℕ → Bool}
    (hrefl : ∀ p ∈ active, rel p p = true)
    (hsym : ∀ p ∈ active, ∀ q ∈ active, rel p q = true → rel q p = true)
    (htrans : ∀ p ∈ active, ∀ q ∈ active, ∀ r ∈ active,
      rel p q = true → rel q r = true → rel p r = true) :
    (∀ c ∈ foldlEquivClasses active rel, c ≠ [] ∧ c.Pairwise (· < ·) ∧ ∀ p ∈ c, p ∈ active) ∧
    (∀ p ∈ active, ∃ c ∈ foldlEquivClasses active rel, p ∈ c) ∧
    (foldlEquivClasses active rel).Pairwise (fun c₁ c₂ ↦ ∀ p ∈ c₁, p ∉ c₂) ∧
    (∀ c ∈ foldlEquivClasses active rel,
      ∀ p ∈ c, ∀ q ∈ active, q ∈ c ↔ rel p q = true) := by
  have haux : ∀ pref, pref <+: active →
      let cls := pref.foldl
        (fun acc p ↦ if acc.any (fun c ↦ p ∈ c) then acc else acc ++ [active.filter (rel p)]) []
      (∀ c ∈ cls, ∃ r ∈ active, c = active.filter (rel r) ∧ r ∈ c) ∧
      (∀ p ∈ pref, ∃ c ∈ cls, p ∈ c) ∧
      cls.Pairwise (fun c₁ c₂ ↦ ∀ p ∈ c₁, p ∉ c₂) := by
    intro pref hpref
    induction pref using List.reverseRecOn with
    | nil => exact ⟨by simp, by simp, .nil⟩
    | append_singleton ps p ih =>
      obtain ⟨rest, hact⟩ := hpref
      have hps_pref : ps <+: active := ⟨p :: rest, by simpa using hact⟩
      have hp_act : p ∈ active := by rw [← hact]; simp
      obtain ⟨hrep, hcov, hpw⟩ := ih hps_pref
      set cls := ps.foldl
        (fun acc x ↦ if acc.any (fun c ↦ x ∈ c) then acc else acc ++ [active.filter (rel x)]) []
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change _ ∧ _ ∧ _
      by_cases hany : (cls.any fun c ↦ decide (p ∈ c)) = true
      · rw [ite_eq_left hany]
        obtain ⟨c, hc, hpc⟩ := List.any_eq_true.1 hany
        refine ⟨hrep, fun q hq ↦ ?_, hpw⟩
        rcases List.mem_append.1 hq with h1 | h2
        · exact hcov q h1
        · rw [List.mem_singleton.1 h2]; exact ⟨c, hc, of_decide_eq_true hpc⟩
      · rw [ite_eq_right hany]
        set newC := active.filter (rel p)
        have hp_new : p ∈ newC := List.mem_filter.2 ⟨hp_act, hrefl p hp_act⟩
        refine ⟨fun c hc ↦ ?_, fun q hq ↦ ?_,
          List.pairwise_append.2 ⟨hpw, List.pairwise_singleton _ _, ?_⟩⟩
        · rcases List.mem_append.1 hc with h1 | h2
          · exact hrep c h1
          · rw [List.mem_singleton.1 h2]; exact ⟨p, hp_act, rfl, hp_new⟩
        · rcases List.mem_append.1 hq with h1 | h2
          · obtain ⟨c, hc, hqc⟩ := hcov q h1
            exact ⟨c, List.mem_append_left _ hc, hqc⟩
          · rw [List.mem_singleton.1 h2]
            exact ⟨newC, List.mem_append_right _ (by simp), hp_new⟩
        · intro c₁ hc₁ c₂ hc₂ q hq1 hq2
          rw [List.mem_singleton.1 hc₂] at hq2
          obtain ⟨r, hr_act, rfl, _⟩ := hrep c₁ hc₁
          obtain ⟨hq_act, hrq⟩ := List.mem_filter.1 hq1
          have hpq := (List.mem_filter.1 hq2).2
          have hrp : rel r p = true :=
            htrans r hr_act q hq_act p hp_act hrq (hsym p hp_act q hq_act hpq)
          have hp_c1 : p ∈ active.filter (rel r) := List.mem_filter.2 ⟨hp_act, hrp⟩
          exact hany (List.any_eq_true.2 ⟨_, hc₁, decide_eq_true hp_c1⟩)
  obtain ⟨hrep, hcov, hpw⟩ := haux active (List.prefix_refl active)
  refine ⟨fun c hc ↦ ?_, hcov, hpw, fun c hc p hp q hq ↦ ?_⟩
  · obtain ⟨r, _, rfl, hrm⟩ := hrep c hc
    exact ⟨List.ne_nil_of_mem hrm, hsorted.filter _, fun p hp ↦ (List.mem_filter.1 hp).1⟩
  · obtain ⟨r, hr, rfl, _⟩ := hrep c hc
    obtain ⟨hp_act, hrp⟩ := List.mem_filter.1 hp
    rw [List.mem_filter, and_iff_right hq]
    exact ⟨fun hrq ↦ htrans p hp_act r hr q hq (hsym r hr p hp_act hrp) hrq,
      fun hpq ↦ htrans r hr p hp_act q hq hrp hpq⟩

/-- **Specification of `buildPermClasses`** on any path-consistent network with nonempty domains. -/
theorem buildPermClasses_spec {D : Finset ℚ} {n : ℕ} (minCard maxCard : ℕ) {net : RawNet}
    (hpc : IsPathConsistentNetwork (netRel (D := D) n net))
    (hdom : ∀ r : Fin n, (netDom (D := D) n net r).Nonempty) :
    (∀ c ∈ buildPermClasses n D.card minCard maxCard net,
      c ≠ [] ∧ c.Pairwise (· < ·) ∧
      ∀ p ∈ c, p < n ∧ minCard ≤ (netDomIndices n D.card net p).length ∧
        (maxCard = 0 ∨ (netDomIndices n D.card net p).length ≤ maxCard)) ∧
    (∀ p, p < n ∧ minCard ≤ (netDomIndices n D.card net p).length ∧
        (maxCard = 0 ∨ (netDomIndices n D.card net p).length ≤ maxCard) →
      ∃ c ∈ buildPermClasses n D.card minCard maxCard net, p ∈ c) ∧
    (buildPermClasses n D.card minCard maxCard net).Pairwise (fun c₁ c₂ ↦ ∀ p ∈ c₁, p ∉ c₂) ∧
    (∀ c ∈ buildPermClasses n D.card minCard maxCard net, ∀ p ∈ c, ∀ (q : Fin n),
      q.1 ∈ c ↔ netIsPerm n D.card net p q.1 = true) := by
  set m := D.card
  set cls := buildPermClasses n m minCard maxCard net
  let inRange : ℕ → Prop := fun p ↦ p < n ∧
    minCard ≤ (netDomIndices n m net p).length ∧
    (maxCard = 0 ∨ (netDomIndices n m net p).length ≤ maxCard)
  obtain ⟨hrefl0, hsym0, htrans0⟩ := isPermutationRel_equiv_of_pc hpc
  set active := (List.range n).filter fun p ↦
    let sz := (netDomIndices n m net p).length
    decide (minCard ≤ sz ∧ (maxCard = 0 ∨ sz ≤ maxCard))
  have hact_iff : ∀ p, p ∈ active ↔ inRange p := fun p ↦ by
    simp [active, inRange]
  have hsp := foldl_equivClasses_spec (active := active)
    (List.pairwise_lt_range.filter _)
    (fun p hp ↦ (netIsPerm_iff hpc hdom ⟨p, ((hact_iff p).1 hp).1⟩
      ⟨p, ((hact_iff p).1 hp).1⟩).2 (hrefl0 _))
    (fun p hp q hq h ↦ by
      have hp' := ((hact_iff p).1 hp).1; have hq' := ((hact_iff q).1 hq).1
      exact (netIsPerm_iff hpc hdom ⟨q, hq'⟩ ⟨p, hp'⟩).2
        (hsym0 ⟨p, hp'⟩ ⟨q, hq'⟩ ((netIsPerm_iff hpc hdom ⟨p, hp'⟩ ⟨q, hq'⟩).1 h)).1)
    (fun p hp q hq r hr h1 h2 ↦ by
      have hp' := ((hact_iff p).1 hp).1; have hq' := ((hact_iff q).1 hq).1
      have hr' := ((hact_iff r).1 hr).1
      exact (netIsPerm_iff hpc hdom ⟨p, hp'⟩ ⟨r, hr'⟩).2
        (htrans0 ⟨p, hp'⟩ ⟨q, hq'⟩ ⟨r, hr'⟩
          ((netIsPerm_iff hpc hdom ⟨p, hp'⟩ ⟨q, hq'⟩).1 h1)
          ((netIsPerm_iff hpc hdom ⟨q, hq'⟩ ⟨r, hr'⟩).1 h2)))
  refine ⟨fun c hc ↦ ⟨(hsp.1 c hc).1, (hsp.1 c hc).2.1,
      fun p hp ↦ (hact_iff p).1 ((hsp.1 c hc).2.2 p hp)⟩,
    fun p hp ↦ hsp.2.1 p ((hact_iff p).2 hp),
    hsp.2.2.1,
    fun c hc p hp q ↦ ?_⟩
  have hp_in : inRange p := (hact_iff p).1 ((hsp.1 c hc).2.2 p hp)
  constructor
  · intro hqc
    have hq_act : q.1 ∈ active := (hsp.1 c hc).2.2 q.1 hqc
    exact (hsp.2.2.2 c hc p hp q.1 hq_act).1 hqc
  · intro hperm
    have hpr := (netIsPerm_iff hpc hdom ⟨p, hp_in.1⟩ q).1 hperm
    have hsz_eq := (hsym0 ⟨p, hp_in.1⟩ q hpr).2
    have hq_act : q.1 ∈ active := (hact_iff q.1).2 ⟨q.2, hsz_eq ▸ hp_in.2⟩
    exact (hsp.2.2.2 c hc p hp q.1 hq_act).2 hperm

/-- **Lemma 4.2** (`rem:X_CPCi are independent`, `main.tex:885–887`):
For any finite domain `D : Finset ℚ`, dual-discriminator-closed language `Γ : Language D`, and
satisfiable instance `C : Instance Γ`, the variable sets `X_i ∈ cpcClasses C` of distinct chained
permutation constraints produced by Algorithm 2 (`alg:BuildingCPC`) are nonempty, pairwise
disjoint (`X_i ∩ X_j = ∅` for `i ≠ j`), every `p, q ∈ X_i` have a permutation binary projection of
`C.solutions` of domain size `≥ 3`, and for `p ∈ X_i`, `q ∈ X_j` (`i ≠ j`), the binary projection
of `C.solutions` onto `(p, q)` is NOT a permutation (hence is complete or a two-fan). -/
theorem lem_X_CPCi_are_independent {D : Finset ℚ} {Γ : Language D}
    (hΓ : Γ.IsDualDiscriminatorClosed) (C : Instance Γ) (hsol : C.solutions.Nonempty) :
    (∀ X ∈ cpcClasses C, X.Nonempty) ∧
    (cpcClasses C).Pairwise Disjoint ∧
    (∀ X ∈ cpcClasses C, ∀ p ∈ X, ∀ q ∈ X,
      IsPermutationBinaryRel {pr : D × D | ∃ φ ∈ C.solutions, φ p = pr.1 ∧ φ q = pr.2} ∧
      3 ≤ ({x : D | ∃ φ ∈ C.solutions, φ p = x}).ncard) ∧
    (∀ i j (hi : i < (cpcClasses C).length) (hj : j < (cpcClasses C).length), i ≠ j →
      ∀ p ∈ (cpcClasses C)[i], ∀ q ∈ (cpcClasses C)[j],
        ¬ IsPermutationBinaryRel {pr : D × D | ∃ φ ∈ C.solutions, φ p = pr.1 ∧ φ q = pr.2}) := by
  set n := C.numVars
  set m := D.card
  set net := stabilizePC m (langProjTable Γ) (instanceToRaw Γ C)
  obtain ⟨_, hemp, hnemp⟩ := stabilizePC_exact hΓ C
    (Or.inr (Bool.eq_false_iff.2 fun h ↦ hsol.ne_empty (solutions_eq_empty_of_rawHasEmptyRel h)))
  have hne_b : netHasEmptyDom n m net = false := by
    cases hb : netHasEmptyDom n m net
    · rfl
    · exact absurd (hemp hb) hsol.ne_empty
  obtain ⟨_, hpc, hdom_eq, hrel_eq, _⟩ := hnemp hne_b
  have hdom_ne : ∀ r : Fin n, (netDom n net r).Nonempty := fun r ↦ (hdom_eq r).1
  obtain ⟨hcl_wf, _, hcl_disj, hcl_iff⟩ := buildPermClasses_spec 3 0 hpc hdom_ne
  set raw := cpcRawClasses n m net
  have hmem_map : ∀ (xi : List ℕ) (hxi : xi ∈ raw) (p : Fin n),
      p ∈ (xi.filterMap fun r ↦ if h : r < n then some ⟨r, h⟩ else none).toFinset ↔ p.1 ∈ xi := by
    intro xi hxi p
    simp only [List.mem_toFinset, List.mem_filterMap]
    refine ⟨fun ⟨r, hr, he⟩ ↦ ?_, fun hp ↦ ⟨p.1, hp, by simp [p.2]⟩⟩
    split_ifs at he with h
    · cases he; exact hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨xi, hxi, rfl⟩ := List.mem_map.1 hX
    obtain ⟨hne, _, hlt⟩ := hcl_wf xi hxi
    cases hx : xi with
    | nil => exact absurd hx hne
      | cons p ps =>
        have hpm : p ∈ xi := hx ▸ List.mem_cons_self
        rw [← hx]
        exact ⟨⟨p, (hlt p hpm).1⟩, (hmem_map xi hxi ⟨p, (hlt p hpm).1⟩).2 hpm⟩
  · dsimp only [cpcClasses]
    rw [List.pairwise_map]
    refine hcl_disj.imp fun {c₁ c₂} hd ↦ Finset.disjoint_left.2 fun p hp1 hp2 ↦ ?_
    simp only [List.mem_toFinset, List.mem_filterMap] at hp1 hp2
    obtain ⟨r₁, hr₁, he₁⟩ := hp1; split_ifs at he₁; cases he₁
    obtain ⟨r₂, hr₂, he₂⟩ := hp2; split_ifs at he₂; cases he₂
    exact hd r₁ hr₁ hr₂
  · intro X hX p hp q hq
    obtain ⟨xi, hxi, rfl⟩ := List.mem_map.1 hX
    have hp' := (hmem_map xi hxi p).1 hp
    have hq' := (hmem_map xi hxi q).1 hq
    have hperm := (netIsPerm_iff hpc hdom_ne p q).1 ((hcl_iff xi hxi p.1 hp' q).1 hq')
    rw [← (hrel_eq p q).2, ← (hdom_eq p).2]
    refine ⟨hperm, ?_⟩
    have hsz : 3 ≤ (netDomIndices n m net p.1).length := ((hcl_wf xi hxi).2.2 p.1 hp').2.1
    have hnd : (netDomIndices n m net p.1).Nodup := List.nodup_range.filter _
    let emb : {a // a ∈ netDomIndices n m net p.1} → D := fun a ↦
      idxToDom ⟨a.1, List.mem_range.1 (List.mem_filter.1 a.2).1⟩
    have himg : Set.range emb ⊆ netDom n net p := by
      rintro _ ⟨⟨a, ha⟩, rfl⟩
      obtain ⟨ham, hda⟩ := List.mem_filter.1 ha
      simpa [mem_netDom_iff_entry, emb, domToIdx_idxToDom] using hda
    have hinj : Function.Injective emb := fun a b h ↦ Subtype.ext (by
      have := congrArg (fun d ↦ (domToIdx d).1) h
      simpa [emb, domToIdx_idxToDom] using this)
    have hcard_range : (Set.range emb).ncard = (netDomIndices n m net p.1).length := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
      convert (Fintype.card_ofFinset (p := {x | x ∈ netDomIndices n m net p.1})
        (netDomIndices n m net p.1).toFinset (fun _ ↦ List.mem_toFinset)).trans
        (List.toFinset_card_of_nodup hnd)
    exact hsz.trans (hcard_range ▸ Set.ncard_le_ncard himg (Set.toFinite _))
  · intro i j hi hj hij p hp q hq hperm
    simp only [cpcClasses, List.length_map] at hi hj
    have hxi : raw[i] ∈ raw := List.getElem_mem hi
    have hxj : raw[j] ∈ raw := List.getElem_mem hj
    have hp' : p.1 ∈ raw[i] := (hmem_map raw[i] hxi p).1 (by simpa [cpcClasses] using hp)
    have hq' : q.1 ∈ raw[j] := (hmem_map raw[j] hxj q).1 (by simpa [cpcClasses] using hq)
    rw [← (hrel_eq p q).2] at hperm
    have hq_in_i : q.1 ∈ raw[i] :=
      (hcl_iff raw[i] hxi p.1 hp' q).2 ((netIsPerm_iff hpc hdom_ne p q).2 hperm)
    have hdisj : ∀ r ∈ raw[i], r ∉ raw[j] := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact List.pairwise_iff_getElem.1 hcl_disj i j hi hj hlt
      · exact fun r hri hrj ↦ List.pairwise_iff_getElem.1 hcl_disj j i hj hi hgt r hrj hri
    exact hdisj q.1 hq_in_i hq'

/-- **Specification and `|Y_i| ≤ D.card.factorial` bound for `cpcColumnSplit`** on a chained
permutation class `xi ∈ cpcRawClasses n D.card net`:
- `reps` (`Y_i`) is nonempty, strictly ascending (`reps.Pairwise (· < ·)`), `reps ⊆ xi`, and
  `reps.length ≤ D.card.factorial`;
- `subs` (`S_i`) pairs every non-representative `j ∈ xi \ reps` with a unique `r ∈ reps`
  satisfying `j < r` and `netRel n net j r = {(x, x) | x ∈ netDom n net j}` (equal columns!). -/
theorem cpcColumnSplit_card_le_factorial {D : Finset ℚ} {n : ℕ} {net : RawNet}
    (hpc : IsPathConsistentNetwork (netRel (D := D) n net))
    {xi : List ℕ} (hxi_ne : xi ≠ []) (hxi_sort : xi.Pairwise (· < ·))
    (hxi_lt : ∀ p ∈ xi, p < n)
    (hxi_perm : ∀ (p : ℕ) (hp : p ∈ xi) (q : ℕ) (hq : q ∈ xi),
      IsPermutationBinaryRel (netRel (D := D) n net ⟨p, hxi_lt p hp⟩ ⟨q, hxi_lt q hq⟩)) :
    (cpcColumnSplit n D.card net xi).2 ≠ [] ∧
    (cpcColumnSplit n D.card net xi).2.Pairwise (· < ·) ∧
    (∀ r ∈ (cpcColumnSplit n D.card net xi).2, r ∈ xi) ∧
    (cpcColumnSplit n D.card net xi).2.length ≤ D.card.factorial ∧
    ((cpcColumnSplit n D.card net xi).1.map Prod.fst).Nodup ∧
    (∀ p ∈ xi, p ∈ (cpcColumnSplit n D.card net xi).2 ↔
      p ∉ (cpcColumnSplit n D.card net xi).1.map Prod.fst) ∧
    (∀ jr ∈ (cpcColumnSplit n D.card net xi).1,
      jr.1 ∈ xi ∧ jr.2 ∈ (cpcColumnSplit n D.card net xi).2 ∧ jr.1 < jr.2 ∧
      netIsIdentity n D.card net jr.1 jr.2 = true) ∧
    (∀ (p q : Fin n), netIsIdentity n D.card net p.1 q.1 = true ↔
      ∀ x y : D, (x, y) ∈ netRel (D := D) n net p q ↔ x ∈ netDom n net p ∧ x = y) ∧
    (∀ r₁ ∈ (cpcColumnSplit n D.card net xi).2,
      ∀ r₂ ∈ (cpcColumnSplit n D.card net xi).2, r₁ ≠ r₂ →
        ∃ x ∈ netDom (D := D) n net ⟨xi.head hxi_ne, hxi_lt _ (List.head_mem hxi_ne)⟩,
          netPermPartner n D.card net (xi.head hxi_ne) r₁ (domToIdx x).1 ≠
            netPermPartner n D.card net (xi.head hxi_ne) r₂ (domToIdx x).1) := by
  set m := D.card
  have hid_iff : ∀ (p q : Fin n),
      netIsIdentity n m net p.1 q.1 = true ↔
        ∀ x y : D, (x, y) ∈ netRel n net p q ↔ x ∈ netDom n net p ∧ x = y := by
    intro p q
    simp only [netIsIdentity, List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · intro hall x y
      have h := hall (domToIdx x).1 (domToIdx x).2 (domToIdx y).1 (domToIdx y).2
      change (netEntry n m net p.1 q.1 (domToIdx x).1 (domToIdx y).1 = true) ↔ _
      rw [h]; split_ifs with heq
      · have hxy : x = y := (domEquivFin D).injective (Fin.ext heq)
        subst hxy; simp [mem_netDom_iff_entry, m]
      · have hne : x ≠ y := fun h0 ↦ heq (by rw [h0])
        simp [hne]
    · intro hall a ha b hb
      have h := hall (idxToDom ⟨a, ha⟩) (idxToDom ⟨b, hb⟩)
      simp only [mem_netRel_iff, mem_netDom_iff_entry, domToIdx_idxToDom] at h
      split_ifs with heq
      · subst heq
        cases h1 : netEntry n m net p.1 q.1 a a <;> cases h2 : netDomEntry n m net p.1 a <;>
          simp_all [m]
      · have hne : idxToDom (D := D) ⟨a, ha⟩ ≠ idxToDom ⟨b, hb⟩ := fun h0 ↦ heq (by
          have := congrArg (fun d ↦ (domToIdx d).1) h0
          simpa using this)
        cases h1 : netEntry n m net p.1 q.1 a b <;> simp_all [m]
  have hid_eq_dom : ∀ p q : Fin n, netIsIdentity n m net p.1 q.1 = true →
      netDom (D := D) n net p = netDom n net q := fun p q h ↦ by
    ext x; constructor
    · intro hx
      have hxx : (x, x) ∈ netRel n net p q := ((hid_iff p q).1 h x x).2 ⟨hx, rfl⟩
      exact hpc.snd_diag hxx
    · intro hx
      obtain ⟨w, _, hwx⟩ := pc_exists_left hpc p q hx
      obtain ⟨hw, rfl⟩ := ((hid_iff p q).1 h w x).1 hwx
      exact hw
  have hsp := foldl_equivClasses_spec (rel := netIsIdentity n m net) hxi_sort
    (fun p hp ↦ (hid_iff ⟨p, hxi_lt p hp⟩ ⟨p, hxi_lt p hp⟩).2 fun x y ↦
      ⟨fun hxy ↦ ⟨hpc.fst_diag _ _ x y hxy, hpc.diag _ x y hxy⟩,
        fun ⟨hx, he⟩ ↦ he ▸ hx⟩)
    (fun p hp q hq h ↦ by
      let pf : Fin n := ⟨p, hxi_lt p hp⟩
      let qf : Fin n := ⟨q, hxi_lt q hq⟩
      have hd := hid_eq_dom pf qf h
      refine (hid_iff qf pf).2 fun x y ↦ ?_
      rw [← hd]
      constructor
      · intro hxy
        have hyx := hpc.symm qf pf x y hxy
        obtain ⟨hy, rfl⟩ := ((hid_iff pf qf).1 h y x).1 hyx
        exact ⟨hy, rfl⟩
      · rintro ⟨hx, rfl⟩
        exact hpc.symm pf qf x x (((hid_iff pf qf).1 h x x).2 ⟨hx, rfl⟩))
    (fun p hp q hq r hr h1 h2 ↦ by
      let pf : Fin n := ⟨p, hxi_lt p hp⟩
      let qf : Fin n := ⟨q, hxi_lt q hq⟩
      let rf : Fin n := ⟨r, hxi_lt r hr⟩
      refine (hid_iff pf rf).2 fun x y ↦ ?_
      constructor
      · intro hxy
        obtain ⟨z, hxz, hzy⟩ := hpc.comp pf qf rf x y hxy
        obtain ⟨hx, rfl⟩ := ((hid_iff pf qf).1 h1 x z).1 hxz
        obtain ⟨_, rfl⟩ := ((hid_iff qf rf).1 h2 x y).1 hzy
        exact ⟨hx, rfl⟩
      · rintro ⟨hx, rfl⟩
        obtain ⟨y, _, hxy⟩ := pc_exists_right hpc pf rf hx
        obtain ⟨z, hxz, hzy⟩ := hpc.comp pf qf rf x y hxy
        obtain ⟨_, rfl⟩ := ((hid_iff pf qf).1 h1 x z).1 hxz
        obtain ⟨_, rfl⟩ := ((hid_iff qf rf).1 h2 x y).1 hzy
        exact hxy)
  set colGroups := xi.foldl (fun gs p ↦
    if gs.any (fun g ↦ p ∈ g) then gs else gs ++ [xi.filter fun q ↦ netIsIdentity n m net p q]) []
  set subs := colGroups.flatMap fun g ↦
    let rep := g.getLastD 0
    (g.filter fun j ↦ decide (j ≠ rep)).map fun j ↦ (j, rep)
  set reps := (List.range n).filter fun r ↦ colGroups.any fun g ↦ decide (g.getLastD n = r)
  have hlast_spec : ∀ g ∈ colGroups,
      g.getLastD n = g.getLastD 0 ∧ g.getLastD 0 ∈ g ∧
      ∀ j ∈ g, j ≤ g.getLastD 0 ∧ (j ≠ g.getLastD 0 → j < g.getLastD 0) := by
    intro g hg
    obtain ⟨hgne, hgs, _⟩ := hsp.1 g hg
    have hgd : ∀ d, g.getLastD d = g.getLast hgne := fun d ↦ by
      cases g using List.reverseRecOn with
      | nil => exact absurd rfl hgne
      | append_singleton _ _ => simp
    have h1 : g.getLastD n = g.getLast hgne := hgd n
    have h2 : g.getLastD 0 = g.getLast hgne := hgd 0
    have hmem : g.getLast hgne ∈ g := List.getLast_mem hgne
    refine ⟨h1.trans h2.symm, h2 ▸ hmem, fun j hj ↦ ?_⟩
    rw [h2]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
    have hlast_eq : g.getLast hgne = g[g.length - 1]'(Nat.sub_lt (List.length_pos_iff.2 hgne)
        (by omega)) := List.getLast_eq_getElem hgne
    rw [hlast_eq]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | heq
    · have hl := List.pairwise_iff_getElem.1 hgs i (g.length - 1) hi
        (Nat.sub_lt (List.length_pos_iff.2 hgne) (by omega)) hlt
      exact ⟨hl.le, fun _ ↦ hl⟩
    · subst heq; exact ⟨le_rfl, fun h ↦ absurd rfl h⟩
  have hreps_mem : ∀ r, r ∈ reps ↔ ∃ g ∈ colGroups, g.getLastD 0 = r := fun r ↦ by
    simp only [reps, List.mem_filter, List.mem_range, List.any_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨_, g, hg, he⟩ ↦ ⟨g, hg, (hlast_spec g hg).1.symm.trans he⟩,
      fun ⟨g, hg, he⟩ ↦ ?_⟩
    subst he
    have hm' := (hlast_spec g hg).2.1
    exact ⟨hxi_lt _ ((hsp.1 g hg).2.2 _ hm'), g, hg, (hlast_spec g hg).1⟩
  have hreps_xi : ∀ r ∈ reps, r ∈ xi := fun r hr ↦ by
    obtain ⟨g, hg, rfl⟩ := (hreps_mem r).1 hr
    exact (hsp.1 g hg).2.2 _ (hlast_spec g hg).2.1
  have hreps_ne : reps ≠ [] := by
    obtain ⟨g, hg, _⟩ := hsp.2.1 (xi.head hxi_ne) (List.head_mem hxi_ne)
    exact List.ne_nil_of_mem ((hreps_mem (g.getLastD 0)).2 ⟨g, hg, rfl⟩)
  have hreps_sort : reps.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  -- Distinct representatives induce distinct injections `S_{p₀} ↪ Fin m`, hence `|reps| ≤ m!`!
  set p₀ : ℕ := xi.head hxi_ne
  have hp₀_xi : p₀ ∈ xi := List.head_mem hxi_ne
  set fp₀ : Fin n := ⟨p₀, hxi_lt p₀ hp₀_xi⟩
  have hpartner_spec : ∀ (r : ℕ) (hr : r ∈ xi), ∀ x ∈ netDom (D := D) n net fp₀,
      ∃ hb : netPermPartner n m net p₀ r (domToIdx x).1 < m,
        (x, idxToDom ⟨_, hb⟩) ∈ netRel (D := D) n net fp₀ ⟨r, hxi_lt r hr⟩ := by
    intro r hr x hx
    obtain ⟨y, _, hxy⟩ := pc_exists_right hpc fp₀ ⟨r, hxi_lt r hr⟩ hx
    cases hf : (List.range m).find? (fun b ↦ netEntry n m net p₀ r (domToIdx x).1 b) with
    | none =>
      have := List.find?_eq_none.1 hf (domToIdx y).1 (List.mem_range.2 (domToIdx y).2)
      simp [show netEntry n m net p₀ r (domToIdx x).1 (domToIdx y).1 = true from hxy] at this
    | some b =>
      have hbm := List.mem_range.1 (List.mem_of_find?_eq_some hf)
      refine ⟨by simp [netPermPartner, hf, hbm], ?_⟩
      simp only [netPermPartner, hf, Option.getD_some]
      simpa [mem_netRel_iff, domToIdx_idxToDom] using List.find?_some hf
  have hreps_sep : ∀ r₁ ∈ reps, ∀ r₂ ∈ reps, r₁ ≠ r₂ →
      ∃ x ∈ netDom (D := D) n net fp₀,
        netPermPartner n m net p₀ r₁ (domToIdx x).1 ≠
          netPermPartner n m net p₀ r₂ (domToIdx x).1 := by
    intro r₁ hr₁ r₂ hr₂ hne
    by_contra hall; push Not at hall
    obtain ⟨g₁, hg₁, rfl⟩ := (hreps_mem r₁).1 hr₁
    obtain ⟨g₂, hg₂, rfl⟩ := (hreps_mem r₂).1 hr₂
    set q₁ := g₁.getLastD 0; set q₂ := g₂.getLastD 0
    have hq₁ : q₁ ∈ xi := hreps_xi q₁ hr₁; have hq₂ : q₂ ∈ xi := hreps_xi q₂ hr₂
    have hid12 : netIsIdentity n m net q₁ q₂ = true := by
      refine (hid_iff ⟨q₁, hxi_lt q₁ hq₁⟩ ⟨q₂, hxi_lt q₂ hq₂⟩).2 fun y₁ y₂ ↦ ?_
      constructor
      · intro hy
        have hy₁_dom : y₁ ∈ netDom n net ⟨q₁, hxi_lt q₁ hq₁⟩ := hpc.fst_diag _ _ y₁ y₂ hy
        obtain ⟨x, hx, hxy₁⟩ := pc_exists_left hpc fp₀ ⟨q₁, hxi_lt q₁ hq₁⟩ hy₁_dom
        obtain ⟨hb1, hr1⟩ := hpartner_spec q₁ hq₁ x hx
        obtain ⟨hb2, hr2⟩ := hpartner_spec q₂ hq₂ x hx
        have hy₁_eq : y₁ = idxToDom ⟨_, hb1⟩ :=
          (hxi_perm p₀ hp₀_xi q₁ hq₁).1 x _ _ hxy₁ hr1
        have hsame : idxToDom (D := D) ⟨_, hb1⟩ = idxToDom ⟨_, hb2⟩ :=
          congrArg idxToDom (Fin.ext (hall x hx))
        obtain ⟨u, hy₁u, huy₂⟩ := hpc.comp ⟨q₁, hxi_lt q₁ hq₁⟩ fp₀
          ⟨q₂, hxi_lt q₂ hq₂⟩ y₁ y₂ hy
        have hux : u = x := (hxi_perm p₀ hp₀_xi q₁ hq₁).2 u x y₁
          (hpc.symm _ _ y₁ u hy₁u) hxy₁
        have hxy₂ : (x, y₂) ∈ netRel n net fp₀ ⟨q₂, hxi_lt q₂ hq₂⟩ := hux ▸ huy₂
        have hy₂_eq : y₂ = idxToDom ⟨_, hb2⟩ :=
          (hxi_perm p₀ hp₀_xi q₂ hq₂).1 x _ _ hxy₂ hr2
        exact ⟨hy₁_dom, by rw [hy₁_eq, hsame, hy₂_eq]⟩
      · rintro ⟨hy₁, rfl⟩
        obtain ⟨x, hx, hxy₁⟩ := pc_exists_left hpc fp₀ ⟨q₁, hxi_lt q₁ hq₁⟩ hy₁
        obtain ⟨hb1, hr1⟩ := hpartner_spec q₁ hq₁ x hx
        obtain ⟨hb2, hr2⟩ := hpartner_spec q₂ hq₂ x hx
        have hy₁_eq : y₁ = idxToDom ⟨_, hb1⟩ :=
          (hxi_perm p₀ hp₀_xi q₁ hq₁).1 x _ _ hxy₁ hr1
        have hsame : idxToDom (D := D) ⟨_, hb1⟩ = idxToDom ⟨_, hb2⟩ :=
          congrArg idxToDom (Fin.ext (hall x hx))
        obtain ⟨z, _, hy₁z⟩ := pc_exists_right hpc ⟨q₁, hxi_lt q₁ hq₁⟩ ⟨q₂, hxi_lt q₂ hq₂⟩ hy₁
        obtain ⟨u, hy₁u, huz⟩ := hpc.comp ⟨q₁, hxi_lt q₁ hq₁⟩ fp₀
          ⟨q₂, hxi_lt q₂ hq₂⟩ y₁ z hy₁z
        have hux : u = x := (hxi_perm p₀ hp₀_xi q₁ hq₁).2 u x y₁
          (hpc.symm _ _ y₁ u hy₁u) hxy₁
        subst hux
        have hz_eq : z = y₁ := by
          rw [(hxi_perm p₀ hp₀_xi q₂ hq₂).1 u z _ huz hr2, ← hsame, ← hy₁_eq]
        rwa [hz_eq] at hy₁z
    have hq₂_in_g₁ : q₂ ∈ g₁ :=
      (hsp.2.2.2 g₁ hg₁ q₁ (hlast_spec g₁ hg₁).2.1 q₂ hq₂).2 hid12
    have hq₂_in_g₂ : q₂ ∈ g₂ := (hlast_spec g₂ hg₂).2.1
    have hg_eq : g₁ = g₂ := by
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hg₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hg₂
      by_contra hne_i
      rcases lt_or_gt_of_ne (fun h : i₁ = i₂ ↦ hne_i (by subst h; rfl)) with hlt | hgt
      · exact List.pairwise_iff_getElem.1 hsp.2.2.1 i₁ i₂ hi₁ hi₂ hlt q₂ hq₂_in_g₁ hq₂_in_g₂
      · exact List.pairwise_iff_getElem.1 hsp.2.2.1 i₂ i₁ hi₂ hi₁ hgt q₂ hq₂_in_g₂ hq₂_in_g₁
    exact hne (congrArg (·.getLastD 0) hg_eq)
  -- Bound `reps.length ≤ m!` by extending each injection `S_{p₀} ↪ Fin m` to `Equiv.Perm (Fin m)`!
  have hreps_card : reps.length ≤ m.factorial := by
    classical
    let S0 : Finset (Fin m) := Finset.univ.filter fun a ↦ idxToDom a ∈ netDom (D := D) n net fp₀
    -- Associate to each `r ∈ reps` a permutation `σ_r : Equiv.Perm (Fin m)` agreeing on `S0`!
    have hex_perm : ∀ r ∈ reps, ∃ σ : Equiv.Perm (Fin m),
        ∀ a ∈ S0, (σ a).1 = netPermPartner n m net p₀ r a.1 := by
      intro r hr
      have hr_xi := hreps_xi r hr
      let f0 : S0 → Fin m := fun a ↦
        have hx : idxToDom a.1 ∈ netDom (D := D) n net fp₀ := (Finset.mem_filter.1 a.2).2
        have hax : domToIdx (idxToDom a.1) = a.1 := domToIdx_idxToDom a.1
        ⟨netPermPartner n m net p₀ r a.1.1, by
          obtain ⟨hb, _⟩ := hpartner_spec r hr_xi (idxToDom a.1) hx
          rwa [hax] at hb⟩
      have hf0_inj : Function.Injective f0 := fun a₁ a₂ heq ↦ by
        have hx₁ := (Finset.mem_filter.1 a₁.2).2
        have hx₂ := (Finset.mem_filter.1 a₂.2).2
        obtain ⟨hb₁, hr₁⟩ := hpartner_spec r hr_xi (idxToDom a₁.1) hx₁
        obtain ⟨hb₂, hr₂⟩ := hpartner_spec r hr_xi (idxToDom a₂.1) hx₂
        have hsame : idxToDom (D := D) ⟨_, hb₁⟩ = idxToDom ⟨_, hb₂⟩ := by
          apply congrArg idxToDom; apply Fin.ext
          have := congrArg Fin.val heq
          simpa [f0, domToIdx_idxToDom] using this
        rw [hsame] at hr₁
        have hxeq := (hxi_perm p₀ hp₀_xi r hr_xi).2 _ _ _ hr₁ hr₂
        exact Subtype.ext ((domEquivFin D).symm.injective hxeq)
      let T0 : Finset (Fin m) := Finset.univ.image f0
      have hcard_eq : S0.card = T0.card := by
        rw [Finset.card_image_of_injective _ hf0_inj, Finset.card_univ, Fintype.card_coe]
      have hcompl_card : Fintype.card (S0ᶜ : Finset (Fin m)) =
          Fintype.card (T0ᶜ : Finset (Fin m)) := by
        simp only [Fintype.card_coe, Finset.card_compl, hcard_eq]
      obtain ⟨eCompl⟩ := Fintype.truncEquivOfCardEq hcompl_card |> Trunc.exists_rep
      let toF : Fin m → Fin m := fun a ↦
        if h : a ∈ S0 then f0 ⟨a, h⟩ else (eCompl ⟨a, Finset.mem_compl.2 h⟩).1
      have htoF_inj : Function.Injective toF := fun a₁ a₂ heq ↦ by
        dsimp only [toF] at heq
        split_ifs at heq with h1 h2 h2
        · exact congrArg Subtype.val (hf0_inj heq)
        · have hm2 : (eCompl ⟨a₂, Finset.mem_compl.2 h2⟩).1 ∈ T0 :=
            heq ▸ Finset.mem_image_of_mem f0 (Finset.mem_univ _)
          exact absurd hm2 (Finset.mem_compl.1 (eCompl ⟨a₂, Finset.mem_compl.2 h2⟩).2)
        · have hm1 : (eCompl ⟨a₁, Finset.mem_compl.2 h1⟩).1 ∈ T0 :=
            heq.symm ▸ Finset.mem_image_of_mem f0 (Finset.mem_univ _)
          exact absurd hm1 (Finset.mem_compl.1 (eCompl ⟨a₁, Finset.mem_compl.2 h1⟩).2)
        · exact congrArg Subtype.val (eCompl.injective (Subtype.ext heq))
      refine ⟨Equiv.ofBijective toF (Finite.injective_iff_bijective.1 htoF_inj), fun a ha ↦ ?_⟩
      change (toF a).1 = _
      simp [toF, ha, f0]
    let pickPerm : {r // r ∈ reps} → Equiv.Perm (Fin m) := fun r ↦ (hex_perm r.1 r.2).choose
    have hpick_inj : Function.Injective pickPerm := fun r₁ r₂ heq ↦ by
      by_contra hne
      obtain ⟨x, hx, hdiff⟩ := hreps_sep r₁.1 r₁.2 r₂.1 r₂.2 (fun h ↦ hne (Subtype.ext h))
      have ha : domToIdx x ∈ S0 :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [idxToDom_domToIdx]⟩
      have h1 := (hex_perm r₁.1 r₁.2).choose_spec (domToIdx x) ha
      have h2 := (hex_perm r₂.1 r₂.2).choose_spec (domToIdx x) ha
      have : pickPerm r₁ (domToIdx x) = pickPerm r₂ (domToIdx x) := congrFun (congrArg _ heq) _
      exact hdiff (h1.symm.trans ((congrArg Fin.val this).trans h2))
    have hnd_r : reps.Nodup := hreps_sort.imp ne_of_lt
    have hcard_sub : Fintype.card {r // r ∈ reps} = reps.length := by
      rw [Fintype.card_of_subtype reps.toFinset (fun _ ↦ List.mem_toFinset),
        List.toFinset_card_of_nodup hnd_r]
    calc reps.length = Fintype.card {r // r ∈ reps} := hcard_sub.symm
      _ ≤ Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_le_of_injective pickPerm hpick_inj
      _ = m.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  -- Check `subs` properties!
  have hsubs_fst_nd : (subs.map Prod.fst).Nodup := by
    have heq_map : subs.map Prod.fst =
        colGroups.flatMap fun g ↦ g.filter fun j ↦ decide (j ≠ g.getLastD 0) := by
      simp [subs, List.map_flatMap, List.map_map, Function.comp_def]
    rw [heq_map, List.nodup_flatMap]
    refine ⟨fun g hg ↦ ((hsp.1 g hg).2.1.imp ne_of_lt).filter _, ?_⟩
    refine hsp.2.2.1.imp fun hd ↦ List.disjoint_left.2 fun a ha hb ↦
      hd a (List.mem_filter.1 ha).1 (List.mem_filter.1 hb).1
  have hsubs_compl : ∀ p ∈ xi, p ∈ reps ↔ p ∉ subs.map Prod.fst := fun p hp ↦ by
    obtain ⟨g, hg, hpg⟩ := hsp.2.1 p hp
    constructor
    · intro hpr hps
      obtain ⟨g', hg', rfl⟩ := (hreps_mem p).1 hpr
      simp only [subs, List.mem_map, List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hps
      obtain ⟨_, ⟨g'', hg'', j, ⟨hjg, hjne⟩, rfl⟩, hjeq⟩ := hps
      dsimp at hjeq; subst hjeq
      have hmem1 : g'.getLastD 0 ∈ g' := (hlast_spec g' hg').2.1
      have hsame : g' = g'' := by
        obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hg'
        obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hg''
        by_contra hne
        rcases lt_or_gt_of_ne (fun h : i1 = i2 ↦ hne (by subst h; rfl)) with hlt | hgt
        · exact List.pairwise_iff_getElem.1 hsp.2.2.1 i1 i2 hi1 hi2 hlt _ hmem1 hjg
        · exact List.pairwise_iff_getElem.1 hsp.2.2.1 i2 i1 hi2 hi1 hgt _ hjg hmem1
      subst hsame; exact hjne rfl
    · intro hnot
      by_cases heq : p = g.getLastD 0
      · exact (hreps_mem p).2 ⟨g, hg, heq.symm⟩
      · exfalso; apply hnot
        refine List.mem_map.2 ⟨(p, g.getLastD 0), List.mem_flatMap.2
          ⟨g, hg, List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hpg, decide_eq_true heq⟩, rfl⟩⟩, rfl⟩
  have hsubs_spec : ∀ jr ∈ subs, jr.1 ∈ xi ∧ jr.2 ∈ reps ∧ jr.1 < jr.2 ∧
      netIsIdentity n m net jr.1 jr.2 = true := by
    intro jr hjr
    simp only [subs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hjr
    obtain ⟨g, hg, j, ⟨hjg, hjne⟩, rfl⟩ := hjr
    have hj_xi : j ∈ xi := (hsp.1 g hg).2.2 j hjg
    have hr_rep : g.getLastD 0 ∈ reps := (hreps_mem _).2 ⟨g, hg, rfl⟩
    have hj_lt : j < g.getLastD 0 := (hlast_spec g hg).2.2 j hjg |>.2 hjne
    have hr_g : g.getLastD 0 ∈ g := (hlast_spec g hg).2.1
    have hr_xi : g.getLastD 0 ∈ xi := hreps_xi _ hr_rep
    have hid_jr : netIsIdentity n m net j (g.getLastD 0) = true :=
      (hsp.2.2.2 g hg j hjg (g.getLastD 0) hr_xi).1 hr_g
    exact ⟨hj_xi, hr_rep, hj_lt, hid_jr⟩
  exact ⟨hreps_ne, hreps_sort, hreps_xi, hreps_card, hsubs_fst_nd, hsubs_compl,
    hsubs_spec, hid_iff, hreps_sep⟩

end ChainedPermutationConstraints

end Papers.arxiv_2410_22102
