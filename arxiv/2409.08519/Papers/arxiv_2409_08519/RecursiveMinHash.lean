module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiran Lyu, Raghavendra Sridharamurthy,
   Jeff M. Phillips, Bei Wang, "Fast Comparative Analysis of Merge Trees Using Locality
   Sensitive Hashing", arXiv:2409.08519, https://arxiv.org/abs/2409.08519, DOI:
   https://doi.org/10.1109/TVCG.2024.3456383. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.LocalitySensitiveHash.MinHash
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2409_08519.LSH
public import Papers.arxiv_2409_08519.MergeTree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive MinHash (RMH) for Labeled Merge Trees and Appendix B Verification

This module formalizes the Recursive MinHash (RMH) framework for hierarchical data and labeled
merge trees from Sections 3.4 and 4.2 (`main.tex:301-327, 333-334, 388-419`), the Appendix A
dimension analysis (`main.tex:871-937`), and the Appendix B worked example (`main.tex:984-1095`)
of Lyu, Sridharamurthy, Phillips, and Wang (`arXiv:2409.08519`).

## Main definitions

* `Papers.arxiv_2409_08519.closedMinHashArg`: universe-closed argmin MinHash returning the
  element of least rank under a permutation `σ`, linked directly to `Cslib.Probability.minHash`.
* `Papers.arxiv_2409_08519.qMinHashElem`: `q`-MinHash vector built from `q` permutations.
* `Papers.arxiv_2409_08519.reorganize`: coordinate-wise reorganization of `q`-MinHash vectors
  into `q` finite sets (`main.tex:310`).
* `Papers.arxiv_2409_08519.rmhFingerprintVec` and `Papers.arxiv_2409_08519.rmhFingerprint`:
  bottom-up fixed-width RMH signature on arbitrary `LabeledTree (Finset V)` (`main.tex:394-403`).
* `Papers.arxiv_2409_08519.TreePerm`: unordered rooted tree isomorphism (child-order
  equivalence).
* `Papers.arxiv_2409_08519.exposedLeafCount` and `Papers.arxiv_2409_08519.truncateLeaves`:
  exposed-leaf counting and bottom-up leaf truncation (`main.tex:414-419`).
* `Papers.arxiv_2409_08519.rmhSim` and `Papers.arxiv_2409_08519.rmhDist`: RMH LSH similarity
  `s_R` and distance `d_R = 1 - s_R` (`main.tex:333-334`).
* `Papers.arxiv_2409_08519.alg1RmhDim`: literal Appendix A Algorithm 1 recursion dimension
  (`main.tex:871-901`).
* `Papers.arxiv_2409_08519.firstInOrder`: computable permutation-order MinHash matching
  Appendix B (`main.tex:1051`).

## Main results

* `Papers.arxiv_2409_08519.collisionProb_closedMinHashArg_nonempty` and
  `Papers.arxiv_2409_08519.collisionProb_qMinHashElem_nonempty`: Broder's theorem and `q`-MinHash
  collision probability `J(A, B)^q` for nonempty sets.
* `Papers.arxiv_2409_08519.length_rmhFingerprint`: topology- and height-independent constant
  signature length `k = q * q` (`main.tex:394-396`).
* `Papers.arxiv_2409_08519.card_rmhRootSets_binary_le`: reorganized set size bound
  `≤ 2 * q + 1` (hence `≤ q ^ 2` for `q ≥ 3`) on binary trees (`main.tex:415`).
* `Papers.arxiv_2409_08519.rmhFingerprint_of_treePerm`: exact child-order invariance of RMH
  fingerprints.
* `Papers.arxiv_2409_08519.height_truncateLeaves`,
  `Papers.arxiv_2409_08519.exposedLeafCount_le_min_pow_size`,
  `Papers.arxiv_2409_08519.rmh_runtime_sum_le`, and
  `Papers.arxiv_2409_08519.rmh_total_exposed_leaves_eq`: exact exposed-leaf truncation runtime
  analysis `∑_{z=1}^L min(2^{L-z+1}, n) q^4 ≤ L n q^4` (`main.tex:414-419`) plus exact telescoping
  sum `= n - 1`.
* `Papers.arxiv_2409_08519.rmhDist_triangle`, `Papers.arxiv_2409_08519.rmhDist_l1_isometry`,
  `Papers.arxiv_2409_08519.orCollisionProb_banded_rmh`, and
  `Papers.arxiv_2409_08519.isLocalitySensitive_rmh`: LSHability, pseudometric, and banding
  properties of `(s_R, d_R)`.
* `Papers.arxiv_2409_08519.alg1RmhDim_eq_pow` and `Papers.arxiv_2409_08519.sq_lt_alg1RmhDim`:
  Algorithm 1 per-level concatenation dimension `q ^ r > q ^ 2` for `q ≥ 2, r ≥ 3`.
* `Papers.arxiv_2409_08519.appendixB_h2_S3`, `Papers.arxiv_2409_08519.appendixB_printed_round2`,
  and `Papers.arxiv_2409_08519.appendixB_corrected_fingerprint`: complete machine-checked
  verification of Appendix B (`main.tex:984-1095`), documenting the `h_2(S_3) = 4 ≠ 1` slip at
  `main.tex:1055`.
-/

public section

namespace Papers.arxiv_2409_08519

open Cslib.Probability
open scoped ENNReal

/-! ### Closed Argmin MinHash, `q`-MinHash, and Reorganization -/

section MinHashOps

variable {V : Type*} [LinearOrder V] [OrderTop V]

/-- Universe-closed argmin MinHash: returns the element `s ∈ A` attaining the minimum rank
`min σ(A)` (matching `Cslib.Probability.minHash` via `σ`), or `σ.symm ⊤` when `A` is empty. -/
def closedMinHashArg (σ : Equiv.Perm V) (A : Finset V) : V :=
  σ.symm ((Cslib.Probability.minHash σ A).untopD ⊤)

/-- For a nonempty finite set `A`, `minHash σ A` is the rank `σ s` of `closedMinHashArg σ A`,
which lies in `A`. -/
theorem closedMinHashArg_spec (σ : Equiv.Perm V) {A : Finset V} (hA : A.Nonempty) :
    closedMinHashArg σ A ∈ A ∧
      Cslib.Probability.minHash σ A = (σ (closedMinHashArg σ A) : WithTop V) := by
  obtain ⟨s, hs, hmin⟩ := Finset.exists_mem_eq_inf A hA fun a => (σ a : WithTop V)
  have hmh : Cslib.Probability.minHash σ A = (σ s : WithTop V) := hmin
  have harg : closedMinHashArg σ A = s := by
    simp [closedMinHashArg, hmh]
  rw [harg]
  exact ⟨hs, hmh⟩

/-- On nonempty finite sets, `closedMinHashArg` agrees if and only if `Cslib.Probability.minHash`
agrees. -/
theorem closedMinHashArg_eq_iff (σ : Equiv.Perm V) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    closedMinHashArg σ A = closedMinHashArg σ B ↔
      Cslib.Probability.minHash σ A = Cslib.Probability.minHash σ B := by
  have h1 := (closedMinHashArg_spec σ hA).2
  have h2 := (closedMinHashArg_spec σ hB).2
  rw [h1, h2, WithTop.coe_eq_coe, σ.injective.eq_iff]

/-- **Broder's theorem for universe-closed argmin MinHash**: on nonempty finite sets `A, B`, the
collision probability of `closedMinHashArg` under a uniform random permutation equals `J(A, B)`. -/
theorem collisionProb_closedMinHashArg_nonempty [Fintype V] {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    collisionProb (PMF.uniformOfFintype (Equiv.Perm V)) closedMinHashArg A B = jaccard A B := by
  have hset : {σ : Equiv.Perm V | closedMinHashArg σ A = closedMinHashArg σ B} =
      {σ : Equiv.Perm V | Cslib.Probability.minHash σ A = Cslib.Probability.minHash σ B} := by
    ext σ
    exact closedMinHashArg_eq_iff σ hA hB
  rw [collisionProb, hset]
  exact collisionProb_minHash A B

/-- `q`-MinHash vector obtained by applying `q` independent permutations via `closedMinHashArg`
(`main.tex:309`). -/
def qMinHashElem {q : ℕ} (perms : Fin q → Equiv.Perm V) (A : Finset V) : Fin q → V :=
  andHash closedMinHashArg q perms A

/-- Under `q` i.i.d. uniform random permutations, two nonempty finite sets share the exact same
`q`-MinHash vector with probability `J(A, B) ^ q`. -/
theorem collisionProb_qMinHashElem_nonempty [Fintype V] (q : ℕ) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    collisionProb (PMF.iid (PMF.uniformOfFintype (Equiv.Perm V)) q)
      (qMinHashElem (V := V) (q := q)) A B = (jaccard A B : ℝ) ^ q := by
  change collisionProb (PMF.iid (PMF.uniformOfFintype (Equiv.Perm V)) q)
      (andHash closedMinHashArg q) A B = (jaccard A B : ℝ) ^ q
  rw [collisionProb_andHash, collisionProb_closedMinHashArg_nonempty hA hB]

/-- **RMH Reorganization** (`main.tex:310`, Step 2): given a list of `q`-MinHash vectors, collect
the `i`-th entry of every vector into the `i`-th finite set (`i : Fin q`). -/
def reorganize {β : Type*} [DecidableEq β] (q : ℕ) (vecs : List (Fin q → β)) : Fin q → Finset β :=
  fun i => (vecs.map fun v => v i).toFinset

/-- Membership characterization for `reorganize`. -/
theorem mem_reorganize_iff {β : Type*} [DecidableEq β] {q : ℕ} {vecs : List (Fin q → β)}
    {i : Fin q} {x : β} :
    x ∈ reorganize q vecs i ↔ ∃ v ∈ vecs, v i = x := by
  simp [reorganize]

/-- Every reorganized set has cardinality at most the number of input vectors. -/
theorem card_reorganize_le {β : Type*} [DecidableEq β] (q : ℕ) (vecs : List (Fin q → β))
    (i : Fin q) : (reorganize q vecs i).card ≤ vecs.length := by
  calc
    (reorganize q vecs i).card = (vecs.map fun v => v i).toFinset.card := rfl
    _ ≤ (vecs.map fun v => v i).length := List.toFinset_card_le _
    _ = vecs.length := List.length_map _

/-- Reorganizing a nonempty list of `q`-vectors produces `q` nonempty sets. -/
theorem reorganize_nonempty {β : Type*} [DecidableEq β] {q : ℕ} {vecs : List (Fin q → β)}
    (h : vecs ≠ []) (i : Fin q) : (reorganize q vecs i).Nonempty := by
  cases vecs with
  | nil => exact absurd rfl h
  | cons v vs =>
    exact ⟨v i, mem_reorganize_iff.mpr ⟨v, List.mem_cons_self, rfl⟩⟩

/-- Reorganization is invariant under permutation of the input vector list. -/
theorem reorganize_perm {β : Type*} [DecidableEq β] (q : ℕ) {vecs₁ vecs₂ : List (Fin q → β)}
    (hp : vecs₁.Perm vecs₂) : reorganize q vecs₁ = reorganize q vecs₂ := by
  funext i
  ext x
  simp only [mem_reorganize_iff]
  exact ⟨fun ⟨v, hv, hvi⟩ => ⟨v, hp.subset hv, hvi⟩,
    fun ⟨v, hv, hvi⟩ => ⟨v, hp.symm.subset hv, hvi⟩⟩

end MinHashOps

/-! ### Bottom-Up Fixed-Width RMH on Labeled Merge Trees -/

section TreeRMH

variable {V : Type*} [LinearOrder V] [OrderTop V]

/-- Recursive bottom-up collection of `q`-MinHash vectors at each node of a `LabeledTree (Finset V)`
(`main.tex:394-403`):
- at a leaf `.node S []`, emit the single `q`-MinHash vector `[qMinHashElem perms S]`;
- at an internal node `.node S (c :: cs)`, gather all child vectors (plus `qMinHashElem perms S`
  when the internal node carries a nonempty label set `S`), reorganize coordinate-wise into `q`
  sets, and emit the `q` resulting `q`-MinHash vectors. -/
def rmhNodeVectors (q : ℕ) (perms : Fin q → Equiv.Perm V) :
    LabeledTree (Finset V) → List (Fin q → V)
  | .node S [] => [qMinHashElem perms S]
  | .node S (c :: cs) =>
    let childVecs := rmhNodeVectors q perms c ++ rmhNodeVectorsList q perms cs
    let allVecs := if S.Nonempty then qMinHashElem perms S :: childVecs else childVecs
    let reorg := reorganize q allVecs
    (List.finRange q).map fun i => qMinHashElem perms (reorg i)
where
  /-- Concatenated `rmhNodeVectors` over a list of child subtrees. -/
  rmhNodeVectorsList (q : ℕ) (perms : Fin q → Equiv.Perm V) :
      List (LabeledTree (Finset V)) → List (Fin q → V)
    | [] => []
    | t :: ts => rmhNodeVectors q perms t ++ rmhNodeVectorsList q perms ts

/-- Helper equation relating `rmhNodeVectorsList` to `List.flatten ∘ List.map`. -/
private theorem rmhNodeVectorsList_eq_flatten (q : ℕ) (perms : Fin q → Equiv.Perm V)
    (cs : List (LabeledTree (Finset V))) :
    rmhNodeVectors.rmhNodeVectorsList q perms cs = (cs.map (rmhNodeVectors q perms)).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [rmhNodeVectors.rmhNodeVectorsList, ih]

/-- Unfolding equation for `rmhNodeVectors` at a leaf node. -/
theorem rmhNodeVectors_leaf (q : ℕ) (perms : Fin q → Equiv.Perm V) (S : Finset V) :
    rmhNodeVectors q perms (.node S []) = [qMinHashElem perms S] := by
  rfl

/-- Unfolding equation for `rmhNodeVectors` at an internal node. -/
theorem rmhNodeVectors_cons (q : ℕ) (perms : Fin q → Equiv.Perm V)
    (S : Finset V) (c : LabeledTree (Finset V)) (cs : List (LabeledTree (Finset V))) :
    rmhNodeVectors q perms (.node S (c :: cs)) =
      let childVecs := ((c :: cs).map (rmhNodeVectors q perms)).flatten
      let allVecs := if S.Nonempty then qMinHashElem perms S :: childVecs else childVecs
      (List.finRange q).map fun i => qMinHashElem perms (reorganize q allVecs i) := by
  simp only [rmhNodeVectors, rmhNodeVectorsList_eq_flatten, List.map_cons, List.flatten_cons]

/-- The `q` reorganized sets at the root of `T` prior to the final `q`-MinHash step
(`main.tex:312, 394-396`). -/
def rmhRootSets (q : ℕ) (perms : Fin q → Equiv.Perm V) :
    LabeledTree (Finset V) → Fin q → Finset V
  | .node S [] => reorganize q [qMinHashElem perms S]
  | .node S (c :: cs) =>
    let childVecs := ((c :: cs).map (rmhNodeVectors q perms)).flatten
    let allVecs := if S.Nonempty then qMinHashElem perms S :: childVecs else childVecs
    reorganize q allVecs

/-- The `q × q` matrix of final RMH signature values obtained by applying `q`-MinHash to each of
the `q` root reorganized sets (`main.tex:312, 394-396`). -/
def rmhFingerprintVec (q : ℕ) (perms : Fin q → Equiv.Perm V) (T : LabeledTree (Finset V)) :
    Fin q → Fin q → V :=
  fun i => qMinHashElem perms (rmhRootSets q perms T i)

/-- The concatenated RMH fingerprint of length `k = q ^ 2` (`main.tex:312, 394-396`). -/
def rmhFingerprint (q : ℕ) (perms : Fin q → Equiv.Perm V) (T : LabeledTree (Finset V)) : List V :=
  (List.finRange q).flatMap fun i => (List.finRange q).map (rmhFingerprintVec q perms T i)

/-- **Constant-length RMH signature theorem** (`main.tex:394-396`): for every tree `T` regardless of
height, size, or branching topology, the concatenated RMH fingerprint has exact length `q * q`. -/
theorem length_rmhFingerprint (q : ℕ) (perms : Fin q → Equiv.Perm V) (T : LabeledTree (Finset V)) :
    (rmhFingerprint q perms T).length = q * q := by
  simp [rmhFingerprint, List.length_flatMap]

/-- Two trees have equal flattened RMH fingerprints if and only if their `q × q` fingerprint
matrices coincide. -/
theorem rmhFingerprint_eq_iff (q : ℕ) (perms : Fin q → Equiv.Perm V)
    (T₁ T₂ : LabeledTree (Finset V)) :
    rmhFingerprint q perms T₁ = rmhFingerprint q perms T₂ ↔
      rmhFingerprintVec q perms T₁ = rmhFingerprintVec q perms T₂ := by
  constructor
  · intro h
    funext i j
    have hget : ∀ (T : LabeledTree (Finset V)),
        (rmhFingerprint q perms T)[i.val * q + j.val]'(by
          rw [length_rmhFingerprint]; nlinarith [i.isLt, j.isLt]) =
          rmhFingerprintVec q perms T i j := by
      intro T
      have hflat : ∀ (l : List (Fin q)),
          (l.flatMap fun a => (List.finRange q).map (rmhFingerprintVec q perms T a)).length =
            l.length * q := by
        intro l
        induction l with
        | nil => simp
        | cons a as ih => simp [ih, Nat.succ_mul, Nat.add_comm]
      have hrec : ∀ (l : List (Fin q)) (a : ℕ) (ha : a < l.length) (b : ℕ) (hb : b < q),
          (l.flatMap fun x => (List.finRange q).map (rmhFingerprintVec q perms T x))[a * q + b]'(by
            rw [hflat]; nlinarith) =
            rmhFingerprintVec q perms T (l[a]'ha) ⟨b, hb⟩ := by
        intro l
        induction l with
        | nil => intro a ha; simp at ha
        | cons x xs ih =>
          intro a ha b hb
          cases a with
          | zero =>
            simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
            rw [List.getElem_append_left (by simp [hb])]
            simp
          | succ a' =>
            simp only [List.flatMap_cons, List.getElem_cons_succ]
            have hge : ((List.finRange q).map (rmhFingerprintVec q perms T x)).length ≤
                (a' + 1) * q + b := by
              simp [Nat.succ_mul]
              omega
            rw [List.getElem_append_right hge]
            have hsub : (a' + 1) * q + b -
                ((List.finRange q).map (rmhFingerprintVec q perms T x)).length = a' * q + b := by
              simp [Nat.succ_mul]
              omega
            simpa only [hsub] using ih a' (by simp at ha; omega) b hb
      simpa [rmhFingerprint] using hrec (List.finRange q) i.val (by simp) j.val j.isLt
    have h1 := hget T₁
    have h2 := hget T₂
    rw [← h1, ← h2]
    congr 1
  · intro h
    simp [rmhFingerprint, h]

/-- Each node emits at most `max 1 q` vectors (`1` for a leaf, `q` for an internal node). -/
theorem length_rmhNodeVectors_le (q : ℕ) (perms : Fin q → Equiv.Perm V)
    (T : LabeledTree (Finset V)) :
    (rmhNodeVectors q perms T).length ≤ max 1 q := by
  cases T with
  | node S cs =>
    cases cs with
    | nil => simp [rmhNodeVectors_leaf]
    | cons c rest => simp [rmhNodeVectors_cons]

/-- On a binary tree with `1 ≤ q`, every reorganized set at the root has cardinality at most
`2 * q + 1` (hence `≤ q ^ 2` for `q ≥ 3` and `≤ 3 * q ^ 2` for all `q ≥ 1`, formalizing the
`O(q^2)` reorganized-set bound of `main.tex:415`). -/
theorem card_rmhRootSets_binary_le {q : ℕ} (hq : 1 ≤ q) (perms : Fin q → Equiv.Perm V)
    {T : LabeledTree (Finset V)} (hbin : T.IsBinary) (i : Fin q) :
    (rmhRootSets q perms T i).card ≤ 2 * q + 1 := by
  cases T with
  | node S cs =>
    cases cs with
    | nil =>
      calc
        (rmhRootSets q perms (.node S []) i).card ≤ 1 := card_reorganize_le q _ i
        _ ≤ 2 * q + 1 := by omega
    | cons c rest =>
      have hlen_cs : (c :: rest).length ≤ 2 := (LabeledTree.isBinary_node.mp hbin).1
      have hchild : ∀ t ∈ c :: rest, (rmhNodeVectors q perms t).length ≤ q := fun t _ => by
        have h := length_rmhNodeVectors_le q perms t
        omega
      have hflat_le : (((c :: rest).map (rmhNodeVectors q perms)).flatten).length ≤ 2 * q := by
        rw [List.length_flatten]
        cases rest with
        | nil =>
          have hc := hchild c List.mem_cons_self
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          omega
        | cons c₂ rest₂ =>
          cases rest₂ with
          | nil =>
            have hc1 := hchild c List.mem_cons_self
            have hc2 := hchild c₂ (List.mem_cons_of_mem _ List.mem_cons_self)
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            omega
          | cons _ _ =>
            simp at hlen_cs
      calc
        (rmhRootSets q perms (.node S (c :: rest)) i).card
            ≤ (if S.Nonempty then
                qMinHashElem perms S :: ((c :: rest).map (rmhNodeVectors q perms)).flatten
              else ((c :: rest).map (rmhNodeVectors q perms)).flatten).length :=
          card_reorganize_le q _ i
        _ ≤ 2 * q + 1 := by
          split_ifs
          · simp only [List.length_cons]
            omega
          · omega

/-- Corollary for `q ≥ 3`: every reorganized set on a binary tree has size at most `q ^ 2`
(`main.tex:415`). -/
theorem card_rmhRootSets_binary_le_sq {q : ℕ} (hq : 3 ≤ q) (perms : Fin q → Equiv.Perm V)
    {T : LabeledTree (Finset V)} (hbin : T.IsBinary) (i : Fin q) :
    (rmhRootSets q perms T i).card ≤ q ^ 2 := by
  have h := card_rmhRootSets_binary_le (by omega) perms hbin i
  nlinarith

/-! ### Unordered Rooted Tree Isomorphism and Child-Order Invariance -/

/-- Unordered rooted tree equivalence: `TreePerm T₁ T₂` holds when `T₁` and `T₂` agree up to
reordering of children at arbitrary nodes. -/
inductive TreePerm {α : Type*} : LabeledTree α → LabeledTree α → Prop
  | perm (x : α) {cs₁ cs₂ : List (LabeledTree α)} :
      cs₁.Perm cs₂ → TreePerm (.node x cs₁) (.node x cs₂)
  | head (x : α) {c₁ c₂ : LabeledTree α} {cs : List (LabeledTree α)} :
      TreePerm c₁ c₂ → TreePerm (.node x (c₁ :: cs)) (.node x (c₂ :: cs))
  | trans {T₁ T₂ T₃ : LabeledTree α} :
      TreePerm T₁ T₂ → TreePerm T₂ T₃ → TreePerm T₁ T₃

namespace TreePerm

/-- Reflexivity of `TreePerm`. -/
theorem refl {α : Type*} (T : LabeledTree α) : TreePerm T T := by
  cases T with
  | node x cs => exact perm x (List.Perm.refl cs)

/-- Symmetry of `TreePerm`. -/
theorem symm {α : Type*} {T₁ T₂ : LabeledTree α} (h : TreePerm T₁ T₂) : TreePerm T₂ T₁ := by
  induction h with
  | perm x hp => exact perm x hp.symm
  | head x _ ih => exact head x ih
  | trans _ _ ih₁ ih₂ => exact trans ih₂ ih₁

/-- Congruence of `TreePerm` across an entire child list (`List.Forall₂ TreePerm`). -/
theorem congr {α : Type*} (x : α) {cs₁ cs₂ : List (LabeledTree α)}
    (hfa : List.Forall₂ TreePerm cs₁ cs₂) : TreePerm (.node x cs₁) (.node x cs₂) := by
  induction hfa with
  | nil => exact refl _
  | cons hc _ ih =>
    rename_i c₁ c₂ l₁ l₂ _
    have h1 : TreePerm (.node x (c₁ :: l₁)) (.node x (c₂ :: l₁)) := head x hc
    have h2 : TreePerm (.node x (c₂ :: l₁)) (.node x (l₁ ++ [c₂])) :=
      perm x (List.perm_append_singleton c₂ l₁).symm
    have hlift : ∀ (a : LabeledTree α) {u v : List (LabeledTree α)},
        TreePerm (.node x u) (.node x v) → TreePerm (.node x (u ++ [a])) (.node x (v ++ [a])) := by
      intro a u v huv
      suffices ∀ T₁ T₂, TreePerm T₁ T₂ → ∀ u' v',
          T₁ = .node x u' → T₂ = .node x v' →
          TreePerm (.node x (u' ++ [a])) (.node x (v' ++ [a])) from this _ _ huv u v rfl rfl
      intro T₁ T₂ hT
      induction hT with
      | perm y hp =>
        intro u' v' h1' h2'
        injection h1' with hy1 hu'
        injection h2' with _ hv'
        subst hy1 hu' hv'
        exact perm _ (hp.append_right [a])
      | head y hc' _ =>
        intro u' v' h1' h2'
        injection h1' with hy1 hu'
        injection h2' with _ hv'
        subst hy1 hu' hv'
        exact head _ hc'
      | trans hT₁ _ ih₁ ih₂ =>
        intro u' v' h1' h2'
        rename_i S₁ S₂ S₃ _
        cases S₂ with
        | node z ws =>
          have hzx : z = x := by
            suffices ∀ A B, TreePerm A B → A.rootLabel = B.rootLabel by
              have := this _ _ hT₁
              rw [h1'] at this
              exact this.symm
            intro A B hAB
            induction hAB with
            | perm _ _ => rfl
            | head _ _ _ => rfl
            | trans _ _ i₁ i₂ => exact i₁.trans i₂
          subst hzx
          exact trans (ih₁ u' ws h1' rfl) (ih₂ ws v' rfl h2')
    have h3 := hlift c₂ ih
    have h4 : TreePerm (.node x (l₂ ++ [c₂])) (.node x (c₂ :: l₂)) :=
      perm x (List.perm_append_singleton c₂ l₂)
    exact trans (trans (trans h1 h2) h3) h4

end TreePerm

/-- Helper: flattening preserves `List.Perm`. -/
private theorem perm_flatten {β : Type*} {l₁ l₂ : List (List β)} (h : l₁.Perm l₂) :
    l₁.flatten.Perm l₂.flatten := by
  induction h with
  | nil => exact List.Perm.nil
  | cons a _ ih => exact ih.append_left a
  | swap a b l =>
    simp only [List.flatten_cons, ← List.append_assoc]
    exact (List.perm_append_comm).append_right l.flatten
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `rmhNodeVectors` is strictly invariant under `TreePerm` (reordering children anywhere in the
tree). -/
theorem rmhNodeVectors_of_treePerm (q : ℕ) (perms : Fin q → Equiv.Perm V)
    {T₁ T₂ : LabeledTree (Finset V)} (h : TreePerm T₁ T₂) :
    rmhNodeVectors q perms T₁ = rmhNodeVectors q perms T₂ := by
  induction h with
  | perm S hp =>
    rename_i cs₁ cs₂
    cases cs₁ with
    | nil =>
      have hnil : cs₂ = [] := (List.perm_nil.mp hp.symm)
      subst hnil
      rfl
    | cons c₁ rest₁ =>
      cases cs₂ with
      | nil => exact absurd hp.length_eq (by simp)
      | cons c₂ rest₂ =>
        simp only [rmhNodeVectors_cons]
        have hflat : ((c₁ :: rest₁).map (rmhNodeVectors q perms)).flatten.Perm
            ((c₂ :: rest₂).map (rmhNodeVectors q perms)).flatten :=
          perm_flatten (hp.map (rmhNodeVectors q perms))
        have hall : (if S.Nonempty then
              qMinHashElem perms S :: ((c₁ :: rest₁).map (rmhNodeVectors q perms)).flatten
            else ((c₁ :: rest₁).map (rmhNodeVectors q perms)).flatten).Perm
            (if S.Nonempty then
              qMinHashElem perms S :: ((c₂ :: rest₂).map (rmhNodeVectors q perms)).flatten
            else ((c₂ :: rest₂).map (rmhNodeVectors q perms)).flatten) := by
          split_ifs
          · exact hflat.cons _
          · exact hflat
        rw [reorganize_perm q hall]
  | head S _ ih =>
    simp only [rmhNodeVectors_cons, List.map_cons, ih]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `rmhRootSets` is strictly invariant under `TreePerm`. -/
theorem rmhRootSets_of_treePerm (q : ℕ) (perms : Fin q → Equiv.Perm V)
    {T₁ T₂ : LabeledTree (Finset V)} (h : TreePerm T₁ T₂) :
    rmhRootSets q perms T₁ = rmhRootSets q perms T₂ := by
  induction h with
  | perm S hp =>
    rename_i cs₁ cs₂
    cases cs₁ with
    | nil =>
      have hnil : cs₂ = [] := (List.perm_nil.mp hp.symm)
      subst hnil
      rfl
    | cons c₁ rest₁ =>
      cases cs₂ with
      | nil => exact absurd hp.length_eq (by simp)
      | cons c₂ rest₂ =>
        simp only [rmhRootSets]
        have hflat : ((c₁ :: rest₁).map (rmhNodeVectors q perms)).flatten.Perm
            ((c₂ :: rest₂).map (rmhNodeVectors q perms)).flatten :=
          perm_flatten (hp.map (rmhNodeVectors q perms))
        have hall : (if S.Nonempty then
              qMinHashElem perms S :: ((c₁ :: rest₁).map (rmhNodeVectors q perms)).flatten
            else ((c₁ :: rest₁).map (rmhNodeVectors q perms)).flatten).Perm
            (if S.Nonempty then
              qMinHashElem perms S :: ((c₂ :: rest₂).map (rmhNodeVectors q perms)).flatten
            else ((c₂ :: rest₂).map (rmhNodeVectors q perms)).flatten) := by
          split_ifs
          · exact hflat.cons _
          · exact hflat
        exact reorganize_perm q hall
  | head S hc _ =>
    simp only [rmhRootSets, List.map_cons, rmhNodeVectors_of_treePerm q perms hc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Child-order invariance of RMH**: unordered-isomorphic labeled merge trees produce identical
RMH fingerprint matrices and flattened RMH fingerprints. -/
theorem rmhFingerprintVec_of_treePerm (q : ℕ) (perms : Fin q → Equiv.Perm V)
    {T₁ T₂ : LabeledTree (Finset V)} (h : TreePerm T₁ T₂) :
    rmhFingerprintVec q perms T₁ = rmhFingerprintVec q perms T₂ := by
  funext i
  simp only [rmhFingerprintVec, rmhRootSets_of_treePerm q perms h]

/-- Flattened RMH fingerprint invariance under `TreePerm`. -/
theorem rmhFingerprint_of_treePerm (q : ℕ) (perms : Fin q → Equiv.Perm V)
    {T₁ T₂ : LabeledTree (Finset V)} (h : TreePerm T₁ T₂) :
    rmhFingerprint q perms T₁ = rmhFingerprint q perms T₂ := by
  rw [rmhFingerprint, rmhFingerprint, rmhFingerprintVec_of_treePerm q perms h]

end TreeRMH

/-! ### Exposed-Leaf Truncation and `O(L n q^4)` Runtime Analysis (`main.tex:414-419`) -/

section TruncationRuntime

variable {α : Type*}

/-- Number of exposed leaves (nodes with no children) in a `LabeledTree` (`main.tex:415`). -/
def exposedLeafCount : LabeledTree α → ℕ
  | .node _ [] => 1
  | .node _ (c :: cs) => exposedLeafCount c + exposedLeafCountList cs
where
  /-- Sum of `exposedLeafCount` over a list of subtrees. -/
  exposedLeafCountList : List (LabeledTree α) → ℕ
    | [] => 0
    | t :: ts => exposedLeafCount t + exposedLeafCountList ts

/-- Unfolding equation for `exposedLeafCount` at a leaf. -/
@[simp]
theorem exposedLeafCount_leaf (x : α) : exposedLeafCount (.node x []) = 1 := by
  rfl

/-- Unfolding equation for `exposedLeafCount` at an internal node. -/
theorem exposedLeafCount_cons (x : α) (c : LabeledTree α) (cs : List (LabeledTree α)) :
    exposedLeafCount (.node x (c :: cs)) =
      ((c :: cs).map exposedLeafCount).sum := by
  suffices h : ∀ l : List (LabeledTree α),
      exposedLeafCount.exposedLeafCountList l = (l.map exposedLeafCount).sum by
    simp only [exposedLeafCount, h, List.map_cons, List.sum_cons]
  intro l
  induction l with
  | nil => rfl
  | cons t ts ih => simp [exposedLeafCount.exposedLeafCountList, ih]

/-- Every `LabeledTree` has at least one exposed leaf. -/
theorem exposedLeafCount_pos (T : LabeledTree α) : 0 < exposedLeafCount T := by
  cases T with
  | node x cs =>
    cases cs with
    | nil => simp
    | cons c rest =>
      rw [exposedLeafCount_cons, List.map_cons, List.sum_cons]
      have hc := exposedLeafCount_pos c
      omega
termination_by T.size
decreasing_by
  rw [LabeledTree.size_node]
  simp only [List.map_cons, List.sum_cons]
  omega

/-- Every tree has at most `T.size` exposed leaves. -/
theorem exposedLeafCount_le_size (T : LabeledTree α) : exposedLeafCount T ≤ T.size := by
  cases T with
  | node x cs =>
    cases cs with
    | nil => simp [LabeledTree.size_node]
    | cons c rest =>
      rw [exposedLeafCount_cons, LabeledTree.size_node]
      have hlist : ∀ l : List (LabeledTree α),
          (∀ t ∈ l, exposedLeafCount t ≤ t.size) →
          (l.map exposedLeafCount).sum ≤ (l.map LabeledTree.size).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons t ts ih =>
          have ht := hl t List.mem_cons_self
          have hts := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
          simp only [List.map_cons, List.sum_cons]
          omega
      have hbound := hlist (c :: rest) fun t ht => by
        have hlt : t.size < (LabeledTree.node x (c :: rest)).size := by
          rw [LabeledTree.size_node]
          have hmem : t.size ∈ ((c :: rest).map LabeledTree.size) :=
            List.mem_map.mpr ⟨t, ht, rfl⟩
          have hle := List.le_sum_of_mem hmem
          omega
        exact exposedLeafCount_le_size t
      omega
termination_by T.size

/-- One round of bottom-up exposed-leaf truncation (`main.tex:402, 415`): removes all leaf
children throughout the tree while preserving a 1-node root unchanged. -/
def truncateLeaves : LabeledTree α → LabeledTree α
  | .node x [] => .node x []
  | .node x (c :: cs) => .node x (truncateList (c :: cs))
where
  /-- Keep and recursively truncate all non-leaf subtrees in a child list. -/
  truncateList : List (LabeledTree α) → List (LabeledTree α)
    | [] => []
    | .node _ [] :: ts => truncateList ts
    | .node y (d :: ds) :: ts => truncateLeaves (.node y (d :: ds)) :: truncateList ts

/-- Helper equation for `truncateLeaves.truncateList`. -/
private theorem truncateList_eq_filterMap (l : List (LabeledTree α)) :
    truncateLeaves.truncateList l =
      (l.filter fun t => !t.children.isEmpty).map truncateLeaves := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | node y ds =>
      cases ds with
      | nil => simp [truncateLeaves.truncateList, LabeledTree.children_node, ih]
      | cons d ds' => simp [truncateLeaves.truncateList, LabeledTree.children_node, ih]

/-- Unfolding equation for `truncateLeaves` at a leaf. -/
@[simp]
theorem truncateLeaves_leaf (x : α) : truncateLeaves (.node x []) = .node x [] := by
  rfl

/-- Unfolding equation for `truncateLeaves` at an internal node. -/
theorem truncateLeaves_cons (x : α) (c : LabeledTree α) (cs : List (LabeledTree α)) :
    truncateLeaves (.node x (c :: cs)) =
      .node x (((c :: cs).filter fun t => !t.children.isEmpty).map truncateLeaves) := by
  simp [truncateLeaves, truncateList_eq_filterMap]

/-- Helper: height of a node equals `0` iff its child list is empty. -/
private theorem height_eq_zero_iff_children_nil (T : LabeledTree α) :
    T.height = 0 ↔ T.children = [] := by
  cases T with
  | node x cs =>
    cases cs with
    | nil => simp [LabeledTree.height_leaf, LabeledTree.children_node]
    | cons c rest =>
      simp [LabeledTree.height_node_cons, LabeledTree.children_node]

/-- Helper: `height` of an internal node equals `1 + foldr max 0 (cs.map height)`. -/
private theorem height_node_eq_succ_foldr (x : α) (c : LabeledTree α) (cs : List (LabeledTree α)) :
    (LabeledTree.node x (c :: cs)).height =
      1 + ((c :: cs).map LabeledTree.height).foldr max 0 := by
  rw [LabeledTree.height_node_cons, List.foldr_map]

/-- Helper: `foldr max 0` over a list of `ℕ` satisfies `a ≤ foldr max 0 l` for `a ∈ l` and
`foldr max 0 l ≤ M` whenever every element is `≤ M`. -/
private theorem le_foldr_max_of_mem {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private theorem foldr_max_le {l : List ℕ} {M : ℕ} (h : ∀ a ∈ l, a ≤ M) : l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact max_le (h x List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- **One truncation round decreases tree height by `1`** (`main.tex:415`). -/
theorem height_truncateLeaves (T : LabeledTree α) :
    (truncateLeaves T).height = T.height - 1 := by
  cases T with
  | node x cs =>
    cases cs with
    | nil => simp [LabeledTree.height_leaf]
    | cons c rest =>
      rw [truncateLeaves_cons, height_node_eq_succ_foldr]
      have hih : ∀ t ∈ c :: rest, (truncateLeaves t).height = t.height - 1 := by
        intro t ht
        have hlt : t.size < (LabeledTree.node x (c :: rest)).size := by
          rw [LabeledTree.size_node]
          have hle : t.size ≤ ((c :: rest).map LabeledTree.size).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨t, ht, rfl⟩)
          omega
        exact height_truncateLeaves t
      set kept := (c :: rest).filter fun t => !t.children.isEmpty
      cases hkept : kept with
      | nil =>
        simp only [List.map_nil, LabeledTree.height_leaf]
        have hall0 : ∀ t ∈ c :: rest, t.height = 0 := by
          intro t ht
          have hfilt : (!t.children.isEmpty) = false := by
            by_contra htrue
            have hne : (!t.children.isEmpty) = true := by
              cases h' : !t.children.isEmpty <;> simp_all
            have hmem : t ∈ kept := List.mem_filter.mpr ⟨ht, hne⟩
            rw [hkept] at hmem
            simp at hmem
          have hnil : t.children = [] := by
            cases hch : t.children
            · rfl
            · simp [hch] at hfilt
          exact (height_eq_zero_iff_children_nil t).mpr hnil
        have hmax0 : ((c :: rest).map LabeledTree.height).foldr max 0 ≤ 0 :=
          foldr_max_le fun a ha => by
            rcases List.mem_map.mp ha with ⟨t, ht, rfl⟩
            exact (hall0 t ht).le
        omega
      | cons k ks =>
        rw [List.map_cons, height_node_eq_succ_foldr]
        have hmapEq : (truncateLeaves k :: ks.map truncateLeaves) = (k :: ks).map truncateLeaves :=
          rfl
        rw [hmapEq]
        have hle1 : (((k :: ks).map truncateLeaves).map LabeledTree.height).foldr max 0 + 1 ≤
            ((c :: rest).map LabeledTree.height).foldr max 0 := by
          have hk_mem : k ∈ c :: rest := (List.mem_filter.mp (hkept ▸ List.mem_cons_self)).1
          have hk_ne : k.children ≠ [] := by
            have h := (List.mem_filter.mp (hkept ▸ List.mem_cons_self)).2
            intro hnil; simp [hnil] at h
          have hk_pos : 1 ≤ k.height := by
            by_contra h0
            exact hk_ne ((height_eq_zero_iff_children_nil k).mp (by omega))
          have hmax_le : (((k :: ks).map truncateLeaves).map LabeledTree.height).foldr max 0 ≤
              ((c :: rest).map LabeledTree.height).foldr max 0 - 1 := by
            refine foldr_max_le fun a ha => ?_
            rcases List.mem_map.mp ha with ⟨u, hu, rfl⟩
            rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩
            have ht_mem : t ∈ c :: rest := (List.mem_filter.mp (hkept ▸ ht)).1
            rw [hih t ht_mem]
            have htle : t.height ≤ ((c :: rest).map LabeledTree.height).foldr max 0 :=
              le_foldr_max_of_mem (List.mem_map.mpr ⟨t, ht_mem, rfl⟩)
            omega
          have hkle : k.height ≤ ((c :: rest).map LabeledTree.height).foldr max 0 :=
            le_foldr_max_of_mem (List.mem_map.mpr ⟨k, hk_mem, rfl⟩)
          omega
        have hle2 : ((c :: rest).map LabeledTree.height).foldr max 0 ≤
            (((k :: ks).map truncateLeaves).map LabeledTree.height).foldr max 0 + 1 := by
          refine foldr_max_le fun a ha => ?_
          rcases List.mem_map.mp ha with ⟨t, ht, rfl⟩
          by_cases hch : t.children = []
          · have h0 := (height_eq_zero_iff_children_nil t).mpr hch
            omega
          · have ht_kept : t ∈ k :: ks := by
              rw [← hkept]
              refine List.mem_filter.mpr ⟨ht, ?_⟩
              cases htc : t.children
              · exact absurd htc hch
              · rfl
            have hmem : (truncateLeaves t).height ∈
                ((k :: ks).map truncateLeaves).map LabeledTree.height :=
              List.mem_map.mpr ⟨truncateLeaves t, List.mem_map.mpr ⟨t, ht_kept, rfl⟩, rfl⟩
            have hle := le_foldr_max_of_mem hmem
            rw [hih t ht] at hle
            omega
        omega
termination_by T.size

/-- Iterating `truncateLeaves` `k` times reduces height to `T.height - k`. -/
theorem height_iterate_truncateLeaves (T : LabeledTree α) (k : ℕ) :
    (truncateLeaves^[k] T).height = T.height - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', height_truncateLeaves, ih]
    omega

/-- `truncateLeaves` preserves the binary-tree property `IsBinary`. -/
theorem isBinary_truncateLeaves {T : LabeledTree α} (hbin : T.IsBinary) :
    (truncateLeaves T).IsBinary := by
  cases T with
  | node x cs =>
    cases cs with
    | nil => exact hbin
    | cons c rest =>
      rw [truncateLeaves_cons, LabeledTree.isBinary_node]
      have hbin' := LabeledTree.isBinary_node.mp hbin
      refine ⟨?_, ?_⟩
      · calc
          (((c :: rest).filter fun t => !t.children.isEmpty).map truncateLeaves).length
              = ((c :: rest).filter fun t => !t.children.isEmpty).length := List.length_map _
          _ ≤ (c :: rest).length := List.length_filter_le _ _
          _ ≤ 2 := hbin'.1
      · intro u hu
        rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩
        have ht_mem := (List.mem_filter.mp ht).1
        have hlt : t.size < (LabeledTree.node x (c :: rest)).size := by
          rw [LabeledTree.size_node]
          have hle : t.size ≤ ((c :: rest).map LabeledTree.size).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨t, ht_mem, rfl⟩)
          omega
        exact isBinary_truncateLeaves (hbin'.2 t ht_mem)
termination_by T.size

/-- Iterating `truncateLeaves` preserves `IsBinary`. -/
theorem isBinary_iterate_truncateLeaves {T : LabeledTree α} (hbin : T.IsBinary) (k : ℕ) :
    (truncateLeaves^[k] T).IsBinary := by
  induction k with
  | zero => exact hbin
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isBinary_truncateLeaves ih

/-- Exact size telescoping identity: whenever `T.height ≥ 1` (i.e., `T` is not a single node),
removing all exposed leaves reduces `size` by exactly `exposedLeafCount T`. -/
theorem size_truncateLeaves_add_exposedLeafCount {T : LabeledTree α} (hht : 1 ≤ T.height) :
    (truncateLeaves T).size + exposedLeafCount T = T.size := by
  cases T with
  | node x cs =>
    cases cs with
    | nil =>
      rw [LabeledTree.height_leaf] at hht
      omega
    | cons c rest =>
      rw [truncateLeaves_cons, exposedLeafCount_cons, LabeledTree.size_node, LabeledTree.size_node]
      have hih : ∀ t ∈ c :: rest, 1 ≤ t.height →
          (truncateLeaves t).size + exposedLeafCount t = t.size := by
        intro t ht hth
        have hlt : t.size < (LabeledTree.node x (c :: rest)).size := by
          rw [LabeledTree.size_node]
          have hle : t.size ≤ ((c :: rest).map LabeledTree.size).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨t, ht, rfl⟩)
          omega
        exact size_truncateLeaves_add_exposedLeafCount hth
      let isNonLeaf : LabeledTree α → Bool := fun t => !t.children.isEmpty
      have hsum : ∀ l : List (LabeledTree α),
          (∀ t ∈ l, 1 ≤ t.height → (truncateLeaves t).size + exposedLeafCount t = t.size) →
          (((l.filter isNonLeaf).map truncateLeaves).map LabeledTree.size).sum +
            (l.map exposedLeafCount).sum = (l.map LabeledTree.size).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons t ts ih =>
          have iht := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
          cases t with
          | node y ds =>
            cases ds with
            | nil =>
              have hf : isNonLeaf (.node y []) = false := rfl
              rw [List.filter_cons, hf]
              simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
                exposedLeafCount_leaf, LabeledTree.size_node, List.map_nil, List.sum_nil,
                Nat.add_zero]
              omega
            | cons d ds' =>
              have ht_h : 1 ≤ (LabeledTree.node y (d :: ds')).height := by
                rw [LabeledTree.height_node_cons]
                omega
              have hteq := hl (.node y (d :: ds')) List.mem_cons_self ht_h
              have hf : isNonLeaf (.node y (d :: ds')) = true := rfl
              rw [List.filter_cons, hf]
              simp only [↓reduceIte, List.map_cons, List.sum_cons]
              omega
      have h := hsum (c :: rest) hih
      dsimp only [isNonLeaf] at h
      omega
termination_by T.size

/-- `truncateLeaves` never increases `size`. -/
theorem size_truncateLeaves_le (T : LabeledTree α) : (truncateLeaves T).size ≤ T.size := by
  by_cases h : 1 ≤ T.height
  · have heq := size_truncateLeaves_add_exposedLeafCount h
    omega
  · have h0 : T.height = 0 := by omega
    have hch := (height_eq_zero_iff_children_nil T).mp h0
    cases T with
    | node x cs =>
      simp only [LabeledTree.children_node] at hch
      subst hch
      simp

/-- Iterating `truncateLeaves` never increases `size`. -/
theorem size_iterate_truncateLeaves_le (T : LabeledTree α) (k : ℕ) :
    (truncateLeaves^[k] T).size ≤ T.size := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (size_truncateLeaves_le _) ih

/-- **Binary-tree exposed-leaf upper bound** (`main.tex:415`): a binary tree of height `L` and
size `n` has at most `min (2 ^ L) n` exposed leaves. -/
theorem exposedLeafCount_le_min_pow_size {T : LabeledTree α} (hbin : T.IsBinary) :
    exposedLeafCount T ≤ min (2 ^ T.height) T.size := by
  refine le_min ?_ (exposedLeafCount_le_size T)
  cases T with
  | node x cs =>
    cases cs with
    | nil => simp [LabeledTree.height_leaf]
    | cons c rest =>
      have hbin' := LabeledTree.isBinary_node.mp hbin
      have hlen_cs : (c :: rest).length ≤ 2 := hbin'.1
      have hrec : ∀ t ∈ c :: rest, exposedLeafCount t ≤ 2 ^ t.height := fun t ht => by
        have hlt : t.size < (LabeledTree.node x (c :: rest)).size := by
          rw [LabeledTree.size_node]
          have hle : t.size ≤ ((c :: rest).map LabeledTree.size).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨t, ht, rfl⟩)
          omega
        exact (exposedLeafCount_le_min_pow_size (hbin'.2 t ht)).trans (min_le_left _ _)
      cases rest with
      | nil =>
        rw [exposedLeafCount_cons, height_node_eq_succ_foldr]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
          List.foldr_cons, List.foldr_nil, Nat.max_zero]
        have hc := hrec c List.mem_cons_self
        calc
          exposedLeafCount c ≤ 2 ^ c.height := hc
          _ ≤ 2 ^ (1 + c.height) := Nat.pow_le_pow_right (by omega) (by omega)
      | cons c₂ rest₂ =>
        cases rest₂ with
        | nil =>
          rw [exposedLeafCount_cons, height_node_eq_succ_foldr]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
            List.foldr_cons, List.foldr_nil, Nat.max_zero]
          have hc1 := hrec c List.mem_cons_self
          have hc2 := hrec c₂ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hp1 : 2 ^ c.height ≤ 2 ^ max c.height c₂.height :=
            Nat.pow_le_pow_right (by omega) (le_max_left _ _)
          have hp2 : 2 ^ c₂.height ≤ 2 ^ max c.height c₂.height :=
            Nat.pow_le_pow_right (by omega) (le_max_right _ _)
          rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_two]
          omega
        | cons _ _ =>
          simp at hlen_cs
termination_by T.size

/-- Round-`z` exposed leaf bound (`main.tex:415-417`): for `1 ≤ z ≤ L = T.height`, after `z - 1`
truncation rounds the binary tree has at most `min (2 ^ (L - z + 1)) T.size` exposed leaves. -/
theorem rmh_round_exposedLeafCount_le {T : LabeledTree α} (hbin : T.IsBinary)
    {z : ℕ} (hz1 : 1 ≤ z) (hzL : z ≤ T.height) :
    exposedLeafCount (truncateLeaves^[z - 1] T) ≤ min (2 ^ (T.height - z + 1)) T.size := by
  have hbin' := isBinary_iterate_truncateLeaves hbin (z - 1)
  have hht' := height_iterate_truncateLeaves T (z - 1)
  have hsz' := size_iterate_truncateLeaves_le T (z - 1)
  have hsub : T.height - (z - 1) = T.height - z + 1 := by omega
  have h := exposedLeafCount_le_min_pow_size hbin'
  rw [hht', hsub] at h
  exact le_min (h.trans (min_le_left _ _)) ((h.trans (min_le_right _ _)).trans hsz')

/-- **RMH runtime upper bound** (`main.tex:416-418`): for a binary tree `T` of height `L` and size
`n`, summing per-round work `exposedLeafCount * q^4` over rounds `z = 1, ..., L` obeys the exact
chain of inequalities `∑_{z=1}^L exposedLeafCount(T^{(z-1)}) q^4 ≤ ∑_{z=1}^L min(2^{L-z+1}, n) q^4
≤ L n q^4`. -/
theorem rmh_runtime_sum_le {T : LabeledTree α} (hbin : T.IsBinary) (q : ℕ) :
    (∑ z ∈ Finset.Icc 1 T.height, exposedLeafCount (truncateLeaves^[z - 1] T) * q ^ 4) ≤
      (∑ z ∈ Finset.Icc 1 T.height, min (2 ^ (T.height - z + 1)) T.size * q ^ 4) ∧
    (∑ z ∈ Finset.Icc 1 T.height, min (2 ^ (T.height - z + 1)) T.size * q ^ 4) ≤
      T.height * T.size * q ^ 4 := by
  constructor
  · refine Finset.sum_le_sum fun z hz => ?_
    rcases Finset.mem_Icc.mp hz with ⟨hz1, hzL⟩
    exact Nat.mul_le_mul_right (q ^ 4) (rmh_round_exposedLeafCount_le hbin hz1 hzL)
  · calc
      (∑ z ∈ Finset.Icc 1 T.height, min (2 ^ (T.height - z + 1)) T.size * q ^ 4)
          ≤ ∑ _z ∈ Finset.Icc 1 T.height, T.size * q ^ 4 := by
        refine Finset.sum_le_sum fun z _ => Nat.mul_le_mul_right (q ^ 4) (min_le_right _ _)
      _ = (Finset.Icc 1 T.height).card * (T.size * q ^ 4) := by
        rw [Finset.sum_const, smul_eq_mul]
      _ = T.height * T.size * q ^ 4 := by
        simp [Nat.card_Icc, Nat.mul_assoc]

/-- Exact telescoping identity (sharper than `O(L n)`): across all `L = T.height` truncation rounds
of any tree `T`, every non-root vertex becomes an exposed leaf in exactly one round, so the total
number of exposed-leaf updates equals `T.size - 1`. -/
theorem rmh_total_exposed_leaves_eq (T : LabeledTree α) :
    (∑ z ∈ Finset.Icc 1 T.height, exposedLeafCount (truncateLeaves^[z - 1] T)) = T.size - 1 := by
  suffices h : ∀ k ≤ T.height,
      (truncateLeaves^[k] T).size +
        (∑ z ∈ Finset.Icc 1 k, exposedLeafCount (truncateLeaves^[z - 1] T)) = T.size by
    have hL := h T.height le_rfl
    have hht0 : (truncateLeaves^[T.height] T).height = 0 := by
      rw [height_iterate_truncateLeaves, Nat.sub_self]
    have hch0 := (height_eq_zero_iff_children_nil _).mp hht0
    have hsz1 : (truncateLeaves^[T.height] T).size = 1 := by
      cases htr : truncateLeaves^[T.height] T with
      | node x cs =>
        rw [htr] at hch0
        simp only [LabeledTree.children_node] at hch0
        subst hch0
        simp [LabeledTree.size_node]
    omega
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (by omega)
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, Nat.add_sub_cancel, Function.iterate_succ_apply']
    have hhtk : 1 ≤ (truncateLeaves^[k] T).height := by
      rw [height_iterate_truncateLeaves]
      omega
    have hstep := size_truncateLeaves_add_exposedLeafCount hhtk
    omega

end TruncationRuntime

/-! ### RMH LSH Similarity `s_R`, Distance `d_R = 1 - s_R`, and Banding (`main.tex:333-334`) -/

section RMHLSH

/-- Seed distribution for `q`-MinHash RMH: `q` i.i.d. uniformly random permutations of `V`. -/
noncomputable def rmhSeed (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ) :
    PMF (Fin q → Equiv.Perm V) :=
  PMF.iid (PMF.uniformOfFintype (Equiv.Perm V)) q

variable {V : Type*} [LinearOrder V] [OrderTop V] [Fintype V]

/-- **RMH similarity `s_R(T₁, T₂)`** (`main.tex:333`): collision probability of `rmhFingerprintVec`
under `q` i.i.d. uniform random permutations of `V`. -/
noncomputable def rmhSim (q : ℕ) (T₁ T₂ : LabeledTree (Finset V)) : ℝ :=
  collisionProb (rmhSeed V q) (rmhFingerprintVec q) T₁ T₂

/-- **RMH distance `d_R(T₁, T₂) = 1 - s_R(T₁, T₂)`** (`main.tex:334`). -/
noncomputable def rmhDist (q : ℕ) (T₁ T₂ : LabeledTree (Finset V)) : ℝ :=
  lshDistance (rmhSeed V q) (rmhFingerprintVec q) T₁ T₂

/-- `rmhDist` equals `1 - rmhSim`. -/
theorem rmhDist_eq_one_sub (q : ℕ) (T₁ T₂ : LabeledTree (Finset V)) :
    rmhDist q T₁ T₂ = 1 - rmhSim q T₁ T₂ :=
  lshDistance_eq_one_sub (rmhSeed V q) (rmhFingerprintVec q) T₁ T₂

/-- `rmhSim` agrees with the collision probability of the flattened `rmhFingerprint`. -/
theorem rmhSim_eq_collisionProb_fingerprint (q : ℕ) (T₁ T₂ : LabeledTree (Finset V)) :
    rmhSim q T₁ T₂ = collisionProb (rmhSeed V q) (rmhFingerprint q) T₁ T₂ := by
  have hset : {p : Fin q → Equiv.Perm V | rmhFingerprintVec q p T₁ = rmhFingerprintVec q p T₂} =
      {p : Fin q → Equiv.Perm V | rmhFingerprint q p T₁ = rmhFingerprint q p T₂} := by
    ext p
    exact (rmhFingerprint_eq_iff q p T₁ T₂).symm
  rw [rmhSim, collisionProb, collisionProb, hset]

/-- `rmhDist` is nonnegative. -/
theorem rmhDist_nonneg (q : ℕ) (T₁ T₂ : LabeledTree (Finset V)) : 0 ≤ rmhDist q T₁ T₂ :=
  lshDistance_nonneg _ _ _ _

/-- `rmhDist` is at most `1`. -/
theorem rmhDist_le_one (q : ℕ) (T₁ T₂ : LabeledTree (Finset V)) : rmhDist q T₁ T₂ ≤ 1 :=
  lshDistance_le_one _ _ _ _

/-- `rmhDist` from a tree to itself is `0`. -/
@[simp]
theorem rmhDist_self (q : ℕ) (T : LabeledTree (Finset V)) : rmhDist q T T = 0 :=
  lshDistance_self _ _ _

/-- `rmhDist` is symmetric. -/
theorem rmhDist_comm (q : ℕ) (T₁ T₂ : LabeledTree (Finset V)) :
    rmhDist q T₁ T₂ = rmhDist q T₂ T₁ :=
  lshDistance_comm _ _ _ _

/-- **Triangle inequality for `d_R`** (LSHability Condition 1, `main.tex:270, 334`). -/
theorem rmhDist_triangle (q : ℕ) (T₁ T₂ T₃ : LabeledTree (Finset V)) :
    rmhDist q T₁ T₃ ≤ rmhDist q T₁ T₂ + rmhDist q T₂ T₃ :=
  lshDistance_triangle _ _ _ _ _

/-- **LSHability Condition 2 for `d_R`**: `(LabeledTree (Finset V), d_R)` embeds isometrically into
an `ℓ₁` space (`PiLp 1`, `main.tex:271, 334`). -/
theorem rmhDist_l1_isometry (q : ℕ) :
    ∃ Φ : LabeledTree (Finset V) →
        PiLp 1 (fun _ : (Fin q → Equiv.Perm V) × (Fin q → Fin q → V) => ℝ),
      ∀ T₁ T₂, dist (Φ T₁) (Φ T₂) = rmhDist q T₁ T₂ :=
  exists_l1_isometry_of_lsh (rmhSeed V q) (rmhFingerprintVec q)

/-- Unordered-isomorphic trees have `rmhSim = 1` and `rmhDist = 0`. -/
theorem rmhSim_of_treePerm (q : ℕ) {T₁ T₂ : LabeledTree (Finset V)} (h : TreePerm T₁ T₂) :
    rmhSim q T₁ T₂ = 1 ∧ rmhDist q T₁ T₂ = 0 := by
  have hsim : rmhSim q T₁ T₂ = 1 := by
    have heq : {p : Fin q → Equiv.Perm V |
        rmhFingerprintVec q p T₁ = rmhFingerprintVec q p T₂} =
        {p : Fin q → Equiv.Perm V |
        rmhFingerprintVec q p T₁ = rmhFingerprintVec q p T₁} := by
      ext p
      simp [rmhFingerprintVec_of_treePerm q p h]
    rw [rmhSim, collisionProb, heq]
    exact collisionProb_self (rmhSeed V q) (rmhFingerprintVec q) T₁
  exact ⟨hsim, by rw [rmhDist_eq_one_sub, hsim, sub_self]⟩

/-- **Banded LSH S-curve for RMH** (`main.tex:317, 354`): combining `b` bands of `r` independent
RMH signatures yields collision probability `1 - (1 - s_R(T₁, T₂)^r)^b`. -/
theorem orCollisionProb_banded_rmh (q r b : ℕ) (T₁ T₂ : LabeledTree (Finset V)) :
    orCollisionProb (PMF.iid (rmhSeed V q) r) (andHash (rmhFingerprintVec q) r) b T₁ T₂ =
      sCurve r b (rmhSim q T₁ T₂) :=
  orCollisionProb_andHash (rmhSeed V q) (rmhFingerprintVec q) r b T₁ T₂

/-- RMH is `(d₁, d₂, 1 - d₁, 1 - d₂)`-locality-sensitive with respect to `d_R`. -/
theorem isLocalitySensitive_rmh (q : ℕ) (d₁ d₂ : ℝ) :
    IsLocalitySensitive (rmhSim (V := V) q)
      (fun T₁ T₂ => rmhDist q T₁ T₂ ≤ d₁)
      (fun T₁ T₂ => d₂ ≤ rmhDist q T₁ T₂)
      (1 - d₁) (1 - d₂) := by
  refine ⟨fun T₁ T₂ h => ?_, fun T₁ T₂ h => ?_⟩
  · rw [rmhDist_eq_one_sub] at h
    linarith
  · rw [rmhDist_eq_one_sub] at h
    linarith

end RMHLSH

/-! ### Appendix A Algorithm 1 Dimension Analysis (`main.tex:871-901`) -/

section Algorithm1Dim

/-- Dimension produced by literal Appendix A Algorithm 1 (`main.tex:871-901`), where level `1`
outputs a `q`-MinHash vector of length `q` and every higher level `r + 1` concatenates `q`-MinHash
vectors across all `L = dim(h^{(r)})` coordinates. -/
def alg1RmhDim (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => q
  | r + 2 => alg1RmhDim q (r + 1) * q

/-- Literal Algorithm 1 produces fingerprints of length `q ^ r` at recursion depth `r`. -/
theorem alg1RmhDim_eq_pow (q r : ℕ) : alg1RmhDim q r = q ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    cases r with
    | zero => simp [alg1RmhDim]
    | succ r' =>
      rw [alg1RmhDim, ih, pow_succ]
      ring

/-- At depth `r = 2` (as in Appendix B), Algorithm 1 matches Section 4.2's length `q ^ 2`. -/
theorem alg1RmhDim_two (q : ℕ) : alg1RmhDim q 2 = q ^ 2 :=
  alg1RmhDim_eq_pow q 2

/-- For every `q ≥ 2` and depth `r ≥ 3`, literal Algorithm 1's per-level concatenation produces a
strictly larger dimension `q ^ r > q ^ 2` than Section 3.4 / 4.2's fixed-width `q ^ 2` RMH
(`main.tex:394-396, 871-901`). -/
theorem sq_lt_alg1RmhDim {q r : ℕ} (hq : 2 ≤ q) (hr : 3 ≤ r) : q ^ 2 < alg1RmhDim q r := by
  rw [alg1RmhDim_eq_pow]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

end Algorithm1Dim

/-! ### Appendix B Worked Example Verification (`main.tex:984-1095`) -/

section AppendixB

/-- Computable permutation-order MinHash (`main.tex:1051`): returns the first element of
permutation list `π` belonging to set `S` (matching the 0-1 encoding table definition). -/
def firstInOrder (π : List ℕ) (S : Finset ℕ) : Option ℕ :=
  π.find? fun x => x ∈ S

/-- Permutation `π₁` of `{1, ..., 10}` (`main.tex:1017`). -/
def appendixB_pi1 : List ℕ := [3, 2, 4, 1, 5, 6, 7, 8, 9, 10]

/-- Permutation `π₂` of `{1, ..., 10}` (`main.tex:1020`). -/
def appendixB_pi2 : List ℕ := [4, 5, 3, 6, 8, 9, 10, 2, 1, 7]

/-- Permutation `π₃` of `{1, ..., 10}` (`main.tex:1023`). -/
def appendixB_pi3 : List ℕ := [1, 3, 5, 2, 4, 7, 9, 6, 8, 10]

/-- Permutation `π₄` of `{1, ..., 10}` (`main.tex:1026`). -/
def appendixB_pi4 : List ℕ := [1, 4, 7, 6, 5, 3, 8, 2, 9, 10]

/-- Input set `S₁ = {1, 2, 3}` (`{a, b, c}`, `main.tex:991`). -/
def appendixB_S1 : Finset ℕ := {1, 2, 3}

/-- Input set `S₂ = {2, 5}` (`{b, e}`, `main.tex:991`). -/
def appendixB_S2 : Finset ℕ := {2, 5}

/-- Input set `S₃ = {1, 4, 5}` (`{d, e, a}`, `main.tex:991`). -/
def appendixB_S3 : Finset ℕ := {1, 4, 5}

/-- **Appendix B arithmetic slip witness (`main.tex:1055`)**: under `π₂ = [4,5,3,6,8,9,10,2,1,7]`
and `S₃ = {1, 4, 5}`, the first element of `S₃` occurring in `π₂` is `4` (at position `1`), not
`1` (at position `9`). -/
theorem appendixB_h2_S3 :
    firstInOrder appendixB_pi2 appendixB_S3 = some 4 ∧
      firstInOrder appendixB_pi2 appendixB_S3 ≠ some 1 := by
  decide

/-- All 12 exact Round-1 hashes of Appendix B (`main.tex:1054-1057`), confirming the other 11
printed values verbatim and `h₂(S₃) = 4`. -/
theorem appendixB_round1_exact :
    firstInOrder appendixB_pi1 appendixB_S1 = some 3 ∧
      firstInOrder appendixB_pi1 appendixB_S2 = some 2 ∧
      firstInOrder appendixB_pi1 appendixB_S3 = some 4 ∧
      firstInOrder appendixB_pi2 appendixB_S1 = some 3 ∧
      firstInOrder appendixB_pi2 appendixB_S2 = some 5 ∧
      firstInOrder appendixB_pi2 appendixB_S3 = some 4 ∧
      firstInOrder appendixB_pi3 appendixB_S1 = some 1 ∧
      firstInOrder appendixB_pi3 appendixB_S2 = some 5 ∧
      firstInOrder appendixB_pi3 appendixB_S3 = some 1 ∧
      firstInOrder appendixB_pi4 appendixB_S1 = some 1 ∧
      firstInOrder appendixB_pi4 appendixB_S2 = some 5 ∧
      firstInOrder appendixB_pi4 appendixB_S3 = some 1 := by
  decide

/-- Verification of Round 2 on the printed reorganized sets `S₄ = {3,2,4}`, `S₅ = {3,5,1}`,
`S₆ = {1,5}`, `S₇ = {1,5}` (`main.tex:1061, 1086-1094`): all 16 Round-2 hashes and their
concatenation `[3,4,3,4,3,5,1,1,1,5,1,1,1,5,1,1]` match `main.tex:1094` verbatim. -/
theorem appendixB_printed_round2 :
    let S4 : Finset ℕ := {3, 2, 4}
    let S5_printed : Finset ℕ := {3, 5, 1}
    let S6 : Finset ℕ := {1, 5}
    let S7 : Finset ℕ := {1, 5}
    let pis := [appendixB_pi1, appendixB_pi2, appendixB_pi3, appendixB_pi4]
    ([S4, S5_printed, S6, S7].flatMap fun S =>
      pis.map fun π => (firstInOrder π S).getD 0) =
      [3, 4, 3, 4, 3, 5, 1, 1, 1, 5, 1, 1, 1, 5, 1, 1] := by
  decide

/-- Corrected end-to-end 2-level RMH fingerprint for Appendix B using exact `h₂(S₃) = 4`
(yielding `S₅ = {3, 5, 4}` and final signature `[3,4,3,4,3,4,3,4,1,5,1,1,1,5,1,1]`). -/
theorem appendixB_corrected_fingerprint :
    let pis := [appendixB_pi1, appendixB_pi2, appendixB_pi3, appendixB_pi4]
    let inputs := [appendixB_S1, appendixB_S2, appendixB_S3]
    let reorg : List (Finset ℕ) :=
      pis.map fun π => (inputs.map fun S => (firstInOrder π S).getD 0).toFinset
    (reorg.flatMap fun S => pis.map fun π => (firstInOrder π S).getD 0) =
      [3, 4, 3, 4, 3, 4, 3, 4, 1, 5, 1, 1, 1, 5, 1, 1] := by
  decide

end AppendixB

/-! ### Joint Non-Vacuity Witness -/

/-- Concrete non-degenerate witness verifying `length_rmhFingerprint`, `card_rmhRootSets_binary_le`,
`height_truncateLeaves`, `rmh_runtime_sum_le`, `rmh_total_exposed_leaves_eq`, and
`rmhFingerprint_of_treePerm` on two unordered-isomorphic height-2 binary trees over `Fin 5`. -/
theorem rmh_nonvacuity_witness :
    let T₁ : LabeledTree (Finset (Fin 5)) :=
      .node {0} [.node {1} [.node {2} [], .node {3} []], .node {4} []]
    let T₂ : LabeledTree (Finset (Fin 5)) :=
      .node {0} [.node {4} [], .node {1} [.node {3} [], .node {2} []]]
    let perms : Fin 3 → Equiv.Perm (Fin 5) := fun _ => Equiv.refl (Fin 5)
    T₁.IsBinary ∧
      T₁.size = 5 ∧
      T₁.height = 2 ∧
      (rmhFingerprint 3 perms T₁).length = 9 ∧
      TreePerm T₁ T₂ ∧
      rmhFingerprint 3 perms T₁ = rmhFingerprint 3 perms T₂ ∧
      (truncateLeaves T₁).height = 1 ∧
      (∑ z ∈ Finset.Icc 1 T₁.height, exposedLeafCount (truncateLeaves^[z - 1] T₁)) = 4 := by
  intro T₁ T₂ perms
  have hbin : T₁.IsBinary := by
    simp [T₁, LabeledTree.isBinary_node]
  have hsz : T₁.size = 5 := by
    simp [T₁, LabeledTree.size_node]
  have hht : T₁.height = 2 := by
    simp [T₁, LabeledTree.height_node_cons, LabeledTree.height_leaf]
  have hlen : (rmhFingerprint 3 perms T₁).length = 9 := length_rmhFingerprint 3 perms T₁
  have htp_sub : TreePerm (LabeledTree.node ({1} : Finset (Fin 5)) [.node {2} [], .node {3} []])
      (LabeledTree.node ({1} : Finset (Fin 5)) [.node {3} [], .node {2} []]) :=
    TreePerm.perm {1} (List.Perm.swap _ _ [])
  have htp : TreePerm T₁ T₂ := by
    refine TreePerm.trans (TreePerm.perm {0} (List.Perm.swap _ _ [])) ?_
    exact TreePerm.congr {0} (List.Forall₂.cons (TreePerm.refl _)
      (List.Forall₂.cons htp_sub List.Forall₂.nil))
  have hfp : rmhFingerprint 3 perms T₁ = rmhFingerprint 3 perms T₂ :=
    rmhFingerprint_of_treePerm 3 perms htp
  have htr : (truncateLeaves T₁).height = 1 := by
    rw [height_truncateLeaves, hht]
  have htot : (∑ z ∈ Finset.Icc 1 T₁.height, exposedLeafCount (truncateLeaves^[z - 1] T₁)) = 4 := by
    rw [rmh_total_exposed_leaves_eq, hsz]
  exact ⟨hbin, hsz, hht, hlen, htp, hfp, htr, htot⟩

end Papers.arxiv_2409_08519
