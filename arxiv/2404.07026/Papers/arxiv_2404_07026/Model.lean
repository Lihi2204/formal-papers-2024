module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janani Sundaresan, "Optimal Communication
   Complexity of Chained Index", arXiv:2404.07026, https://arxiv.org/abs/2404.07026. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.RandomizedCost
public import CslibFrontier.Probability.Entropy
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.BigOperators
public import Papers.arxiv_2404_07026.Prelims
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication Complexity Model, `chain`, and `aug-chain`

This module formalizes the number-in-hand multi-party one-way blackboard communication complexity
model (`prelim.tex`, Section 2.1, `def:rand-cc`), the private-message one-way model
(`intro.tex`, `def:informal-chain`), the `chain_{n,k}` problem (`lb.tex`, `def:chain`), the
conjecture of Cormode–Dark–Konrad (`intro.tex`, `conj:open`), and the `aug-chain_{n,k}` problem
(`augchain.tex`, `def:aug-chain`).

## Main definitions

* `Papers.arxiv_2404_07026.MsgTree`: a finite binary decision tree modeling one player's
  possibly variable-length prefix-free message written to the blackboard.
* `Papers.arxiv_2404_07026.BlackboardProtocol`: a deterministic `k`-round one-way blackboard
  protocol with per-player private inputs `X i`, free post-round blackboard revelations `Rev i`,
  and final Boolean output by player `k + 1`.
* `Papers.arxiv_2404_07026.PrivateMessageProtocol`: a deterministic one-way private-message
  protocol (`def:informal-chain`), embedded into `BlackboardProtocol`.
* `Papers.arxiv_2404_07026.blackboardRandomizedCost`,
  `Papers.arxiv_2404_07026.randCommComplexity`: public-coin randomized communication complexity
  (`def:rand-cc`) via `Cslib.RandomizedCost`, plus private+public-coin equivalence.
* `Papers.arxiv_2404_07026.ChainInput`, `Papers.arxiv_2404_07026.ChainPromise`,
  `Papers.arxiv_2404_07026.chainRandCC`, `Papers.arxiv_2404_07026.cormodeDarkKonradConjecture`,
  `Papers.arxiv_2404_07026.augChainRandCC`: `chain_{n,k}` (`def:chain`), Conjecture 1.2
  (`conj:open`), and `aug-chain_{n,k}` (`def:aug-chain`).

## Main results

* `Papers.arxiv_2404_07026.MsgTree.entropy_boundedTranscript_le_expect_len`: Kraft–Gibbs entropy
  bound for every variable-length binary message tree.
* `Papers.arxiv_2404_07026.BlackboardProtocol.sum_condEntropy_msg_le_cost`: for any
  deterministic (possibly non-oblivious) blackboard protocol of worst-case cost `≤ s`, the sum of
  conditional message entropies `∑ j, H(M_j | Γ_{<j})` is at most `s`.
* `Papers.arxiv_2404_07026.PrivatePublicProtocol.maxCost_toPublicCoin_le` and
  `Papers.arxiv_2404_07026.PrivatePublicProtocol.errorProb_toPublicCoin`: private+public-coin
  protocols reduce to public-coin protocols with the same worst-case communication cost and error.
* `Papers.arxiv_2404_07026.augChainRandCC_le_chainRandCC`: `aug-chain_{n,k}` is no harder than
  `chain_{n,k}`.
-/

public section

namespace Papers.arxiv_2404_07026

open Cslib Cslib.Probability.PMF
open scoped ENNReal

universe u u' v v' w

/-! ### Bounded bitstrings (finite alphabet for transcripts) -/

/-- A bitstring of length at most `d`, represented as a dependent pair `(len, bits)` so `Fintype`
and `DecidableEq` are automatic. -/
abbrev BoundedBits (d : ℕ) : Type :=
  Σ m : Fin (d + 1), Fin m.1 → Bool

/-- Convert a `List Bool` of length `≤ d` into `BoundedBits d`. -/
def listToBoundedBits {d : ℕ} (l : List Bool) (hl : l.length ≤ d) : BoundedBits d :=
  ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, fun i => l[i.1]⟩

/-- Recover the underlying `List Bool` from `BoundedBits d`. -/
def boundedBitsToList {d : ℕ} (b : BoundedBits d) : List Bool :=
  List.ofFn b.2

theorem boundedBitsToList_listToBoundedBits {d : ℕ} (l : List Bool) (hl : l.length ≤ d) :
    boundedBitsToList (listToBoundedBits l hl) = l := by
  apply List.ext_getElem
  · simp [boundedBitsToList, listToBoundedBits]
  · intro i h1 h2
    simp [boundedBitsToList, listToBoundedBits]

theorem listToBoundedBits_injective {d : ℕ} {l₁ l₂ : List Bool}
    (h₁ : l₁.length ≤ d) (h₂ : l₂.length ≤ d)
    (heq : listToBoundedBits l₁ h₁ = listToBoundedBits l₂ h₂) : l₁ = l₂ := by
  have h := congrArg boundedBitsToList heq
  rwa [boundedBitsToList_listToBoundedBits, boundedBitsToList_listToBoundedBits] at h

@[simp] theorem listToBoundedBits_fst_val {d : ℕ} (l : List Bool) (hl : l.length ≤ d) :
    (listToBoundedBits l hl).1.1 = l.length := by
  simp [listToBoundedBits]

/-! ### Prefix-free binary message trees (`MsgTree`) -/

/-- A finite binary decision tree representing one player's bit-by-bit message to the blackboard.
At each internal node `branch bit t₀ t₁`, the player writes `bit x : Bool` and continues with `t₀`
or `t₁`; at `leaf val`, the player yields the floor with continuation `val`. -/
inductive MsgTree (X : Type u) (α : Type v) : Type (max u v) where
  | leaf (val : α) : MsgTree X α
  | branch (bit : X → Bool) (ifFalse ifTrue : MsgTree X α) : MsgTree X α

namespace MsgTree

variable {X : Type u} {X' : Type u'} {α : Type v} {β : Type w}

/-- Follow the decision tree on input `x` to obtain the continuation at the reached leaf. -/
def run : MsgTree X α → X → α
  | leaf val, _ => val
  | branch bit t₀ t₁, x => if bit x then t₁.run x else t₀.run x

/-- The bitstring written to the blackboard on input `x`. -/
def transcript : MsgTree X α → X → List Bool
  | leaf _, _ => []
  | branch bit t₀ t₁, x =>
      if bit x then true :: t₁.transcript x else false :: t₀.transcript x

/-- Worst-case tree depth (maximum number of bits written on any branch). -/
def depth : MsgTree X α → ℕ
  | leaf _ => 0
  | branch _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- Follow the tree by a list of bits (returning `some val` iff the path reaches a leaf). -/
def follow : MsgTree X α → List Bool → Option α
  | leaf val, [] => some val
  | leaf _, _ :: _ => none
  | branch _ _ _, [] => none
  | branch _ t₀ t₁, b :: bs => if b then t₁.follow bs else t₀.follow bs

/-- The finite set of all root-to-leaf bitstring paths of `t`. -/
def leafPaths : MsgTree X α → Finset (List Bool)
  | leaf _ => {[]}
  | branch _ t₀ t₁ =>
      t₀.leafPaths.image (false :: ·) ∪ t₁.leafPaths.image (true :: ·)

/-- Precompose inputs and postcompose leaf continuations of a `MsgTree`. -/
def map (f : X' → X) (φ : α → β) : MsgTree X α → MsgTree X' β
  | leaf val => leaf (φ val)
  | branch bit t₀ t₁ => branch (fun x' => bit (f x')) (t₀.map f φ) (t₁.map f φ)

theorem run_map (f : X' → X) (φ : α → β) (t : MsgTree X α) (x' : X') :
    (t.map f φ).run x' = φ (t.run (f x')) := by
  induction t with
  | leaf _ => rfl
  | branch bit t₀ t₁ ih₀ ih₁ =>
    simp only [map, run]
    split_ifs <;> assumption

theorem transcript_map (f : X' → X) (φ : α → β) (t : MsgTree X α) (x' : X') :
    (t.map f φ).transcript x' = t.transcript (f x') := by
  induction t with
  | leaf _ => rfl
  | branch bit t₀ t₁ ih₀ ih₁ =>
    simp only [map, transcript]
    split_ifs <;> simp [*]

theorem transcript_length_le_depth (t : MsgTree X α) (x : X) :
    (t.transcript x).length ≤ t.depth := by
  induction t with
  | leaf _ => simp [transcript, depth]
  | branch bit t₀ t₁ ih₀ ih₁ =>
    simp only [transcript, depth]
    split_ifs
    · have := ih₁; simp only [List.length_cons]; omega
    · have := ih₀; simp only [List.length_cons]; omega

theorem transcript_mem_leafPaths (t : MsgTree X α) (x : X) :
    t.transcript x ∈ t.leafPaths := by
  induction t with
  | leaf _ => simp [transcript, leafPaths]
  | branch bit t₀ t₁ ih₀ ih₁ =>
    simp only [transcript, leafPaths, Finset.mem_union, Finset.mem_image]
    split_ifs
    · exact Or.inr ⟨t₁.transcript x, ih₁, rfl⟩
    · exact Or.inl ⟨t₀.transcript x, ih₀, rfl⟩

theorem follow_transcript (t : MsgTree X α) (x : X) :
    t.follow (t.transcript x) = some (t.run x) := by
  induction t with
  | leaf _ => rfl
  | branch bit t₀ t₁ ih₀ ih₁ =>
    simp only [transcript, run]
    split_ifs with hb
    · simpa [follow] using ih₁
    · simpa [follow] using ih₀

theorem run_eq_of_transcript_eq (t : MsgTree X α) {x₁ x₂ : X}
    (h : t.transcript x₁ = t.transcript x₂) : t.run x₁ = t.run x₂ := by
  have h1 := t.follow_transcript x₁
  have h2 := t.follow_transcript x₂
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

theorem length_le_depth_of_mem_leafPaths {t : MsgTree X α} {l : List Bool}
    (hl : l ∈ t.leafPaths) : l.length ≤ t.depth := by
  induction t generalizing l with
  | leaf _ =>
    simp only [leafPaths, Finset.mem_singleton] at hl
    subst hl
    simp [depth]
  | branch bit t₀ t₁ ih₀ ih₁ =>
    simp only [leafPaths, Finset.mem_union, Finset.mem_image] at hl
    rcases hl with ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩
    · have := ih₀ hl'; simp only [depth, List.length_cons]; omega
    · have := ih₁ hl'; simp only [depth, List.length_cons]; omega

/-- Exact Kraft equality for any finite binary tree: `∑ l ∈ t.leafPaths, 2^(-|l|) = 1`. -/
theorem kraft_sum_eq_one (t : MsgTree X α) :
    ∑ l ∈ t.leafPaths, (2 : ℝ) ^ (-(l.length : ℝ)) = 1 := by
  induction t with
  | leaf _ => simp [leafPaths]
  | branch bit t₀ t₁ ih₀ ih₁ =>
    simp only [leafPaths]
    have hdisj : Disjoint (t₀.leafPaths.image (false :: ·)) (t₁.leafPaths.image (true :: ·)) := by
      rw [Finset.disjoint_left]
      intro l h0 h1
      rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩
      simp at h
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
      Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
    have hstep (b : Bool) (s : Finset (List Bool)) :
        ∑ l ∈ s, (2 : ℝ) ^ (-((b :: l).length : ℝ)) =
          (1 / 2 : ℝ) * ∑ l ∈ s, (2 : ℝ) ^ (-(l.length : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add two_pos]
      norm_num
      ring
    rw [hstep false, hstep true, ih₀, ih₁]
    ring

/-- The transcript encoded in the finite type `BoundedBits bound` when every path has length
`≤ bound`. -/
def boundedTranscriptWith (t : MsgTree X α) (bound : ℕ)
    (hbound : ∀ x, (t.transcript x).length ≤ bound) (x : X) : BoundedBits bound :=
  listToBoundedBits (t.transcript x) (hbound x)

theorem boundedTranscriptWith_injective (t : MsgTree X α) (bound : ℕ)
    (hbound : ∀ x, (t.transcript x).length ≤ bound) {x₁ x₂ : X}
    (heq : t.boundedTranscriptWith bound hbound x₁ = t.boundedTranscriptWith bound hbound x₂) :
    t.transcript x₁ = t.transcript x₂ :=
  listToBoundedBits_injective _ _ heq

/-- Build a fixed-length `MsgTree` that writes all `m` bits of `msg x : Fin m → Bool`. -/
def sendBits : (m : ℕ) → (X → Fin m → Bool) → ((Fin m → Bool) → α) → MsgTree X α
  | 0, _, cont => leaf (cont Fin.elim0)
  | m + 1, msg, cont =>
      branch (fun x => msg x 0)
        (sendBits m (fun x => Fin.tail (msg x)) fun v => cont (Fin.cons false v))
        (sendBits m (fun x => Fin.tail (msg x)) fun v => cont (Fin.cons true v))

theorem run_sendBits (m : ℕ) (msg : X → Fin m → Bool) (cont : (Fin m → Bool) → α) (x : X) :
    (sendBits m msg cont).run x = cont (msg x) := by
  induction m with
  | zero =>
    simp only [sendBits, run]
    congr 1
    exact funext fun i => i.elim0
  | succ m ih =>
    simp only [sendBits, run, ih]
    conv_rhs => rw [← Fin.cons_self_tail (msg x)]
    cases msg x 0 <;> rfl

theorem transcript_length_sendBits (m : ℕ) (msg : X → Fin m → Bool)
    (cont : (Fin m → Bool) → α) (x : X) :
    ((sendBits m msg cont).transcript x).length = m := by
  induction m with
  | zero => simp [sendBits, transcript]
  | succ m ih =>
    simp only [sendBits, transcript]
    split_ifs <;> simp [ih]

theorem depth_sendBits (m : ℕ) (msg : X → Fin m → Bool) (cont : (Fin m → Bool) → α) :
    (sendBits m msg cont).depth = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sendBits, depth, ih]

/-- **Kraft–Gibbs entropy bound for a `MsgTree`**: for any distribution `p : PMF X`, the entropy
of the message transcript written by `t` is at most the expected message length. -/
theorem entropy_boundedTranscriptWith_le_expect_len [Fintype X] (t : MsgTree X α)
    (bound : ℕ) (hbound : ∀ x, (t.transcript x).length ≤ bound) (p : PMF X) :
    entropy (p.map (t.boundedTranscriptWith bound hbound)) ≤
      ∑ x : X, (p x).toReal * ((t.transcript x).length : ℝ) := by
  classical
  let Leaf := { l : List Bool // l ∈ t.leafPaths }
  let toLeaf (x : X) : Leaf := ⟨t.transcript x, t.transcript_mem_leafPaths x⟩
  let toBounded (l : Leaf) : BoundedBits bound :=
    if h : l.1.length ≤ bound then listToBoundedBits l.1 h
    else ⟨⟨0, Nat.zero_lt_succ bound⟩, Fin.elim0⟩
  have hinj : Set.InjOn toBounded (p.map toLeaf).support := by
    intro l₁ hl₁ l₂ hl₂ heq
    obtain ⟨x₁, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hl₁
    obtain ⟨x₂, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hl₂
    simp only [toBounded, toLeaf, hbound x₁, hbound x₂, ↓reduceDIte] at heq
    exact Subtype.ext (listToBoundedBits_injective _ _ heq)
  have hmap_eq : p.map (t.boundedTranscriptWith bound hbound) = (p.map toLeaf).map toBounded := by
    rw [PMF.map_comp]
    congr 1
    funext x
    simp only [Function.comp_apply, boundedTranscriptWith, toBounded, toLeaf, hbound x, ↓reduceDIte]
  rw [hmap_eq, entropy_map_of_injOn _ hinj]
  have hkraft : ∑ l : Leaf, (2 : ℝ) ^ (-(l.1.length : ℝ)) ≤ 1 := by
    rw [Finset.univ_eq_attach,
      Finset.sum_attach t.leafPaths (fun l => (2 : ℝ) ^ (-(l.length : ℝ)))]
    exact (t.kraft_sum_eq_one).le
  have hbound' := entropy_le_expect_len_of_kraft (p.map toLeaf) (fun l : Leaf => l.1.length) hkraft
  refine hbound'.trans_eq ?_
  rw [sum_map_mul]

end MsgTree

/-! ### Multi-party one-way blackboard protocol model (`sec:prelim-cc-model`) -/

/-- A deterministic `k`-round one-way blackboard communication protocol:
* For `k = 0`: player `k + 1` outputs `out : Bool` (lifted to `ULift.{max u v} Bool`).
* For `k + 1`: player `0` runs a binary decision tree `tree : MsgTree (X 0) ...` on its private
  input to write a prefix-free bitstring to the blackboard, after which the free revelation
  `Rev 0` appears on the blackboard and the remaining `k` rounds proceed recursively. -/
@[expose] def BlackboardProtocol :
    (k : ℕ) → (Fin k → Type u) → (Fin k → Type v) → Type (max u v)
  | 0, _, _ => ULift.{max u v} Bool
  | k + 1, X, Rev =>
      MsgTree (X 0) (Rev 0 → BlackboardProtocol k (fun i => X i.succ) (fun i => Rev i.succ))

namespace BlackboardProtocol

/-- Construct a `0`-round blackboard protocol outputting `out : Bool`. -/
@[expose] def finish {X : Fin 0 → Type u} {Rev : Fin 0 → Type v} (out : Bool) :
    BlackboardProtocol 0 X Rev :=
  ⟨out⟩

/-- Construct a `(k + 1)`-round blackboard protocol from player `0`'s message tree. -/
@[expose] def round {k : ℕ} {X : Fin (k + 1) → Type u} {Rev : Fin (k + 1) → Type v}
    (tree : MsgTree (X 0)
      (Rev 0 → BlackboardProtocol k (fun i => X i.succ) (fun i => Rev i.succ))) :
    BlackboardProtocol (k + 1) X Rev :=
  tree

/-- Output bit of the blackboard protocol on private inputs `x` and free revelations `r`. -/
def eval : {k : ℕ} → {X : Fin k → Type u} → {Rev : Fin k → Type v} →
    BlackboardProtocol k X Rev → (∀ i, X i) → (∀ i, Rev i) → Bool
  | 0, _, _, b, _, _ => b.down
  | _ + 1, _, _, t, x, r =>
      eval ((t.run (x 0)) (r 0)) (fun i => x i.succ) (fun i => r i.succ)

@[simp] theorem eval_finish {X : Fin 0 → Type u} {Rev : Fin 0 → Type v}
    (out : Bool) (x : ∀ i, X i) (r : ∀ i, Rev i) :
    (finish out : BlackboardProtocol 0 X Rev).eval x r = out := by rfl

@[simp] theorem eval_round {k : ℕ} {X : Fin (k + 1) → Type u} {Rev : Fin (k + 1) → Type v}
    (t : MsgTree (X 0)
      (Rev 0 → BlackboardProtocol k (fun i => X i.succ) (fun i => Rev i.succ)))
    (x : ∀ i, X i) (r : ∀ i, Rev i) :
    (round t).eval x r = ((t.run (x 0)) (r 0)).eval (fun i => x i.succ) (fun i => r i.succ) := by
  rfl

/-- Total number of bits written by all `k` players on inputs `(x, r)`. -/
def commAt : {k : ℕ} → {X : Fin k → Type u} → {Rev : Fin k → Type v} →
    BlackboardProtocol k X Rev → (∀ i, X i) → (∀ i, Rev i) → ℕ
  | 0, _, _, _, _, _ => 0
  | _ + 1, _, _, t, x, r =>
      (t.transcript (x 0)).length +
        commAt ((t.run (x 0)) (r 0)) (fun i => x i.succ) (fun i => r i.succ)

@[simp] theorem commAt_finish {X : Fin 0 → Type u} {Rev : Fin 0 → Type v}
    (out : Bool) (x : ∀ i, X i) (r : ∀ i, Rev i) :
    (finish out : BlackboardProtocol 0 X Rev).commAt x r = 0 := by rfl

@[simp] theorem commAt_round {k : ℕ} {X : Fin (k + 1) → Type u} {Rev : Fin (k + 1) → Type v}
    (t : MsgTree (X 0)
      (Rev 0 → BlackboardProtocol k (fun i => X i.succ) (fun i => Rev i.succ)))
    (x : ∀ i, X i) (r : ∀ i, Rev i) :
    (round t).commAt x r =
      (t.transcript (x 0)).length +
        ((t.run (x 0)) (r 0)).commAt (fun i => x i.succ) (fun i => r i.succ) := by rfl

/-- The list of messages `(M_0, ..., M_{k-1})` written to the blackboard on inputs `(x, r)`. -/
def messagesAt : {k : ℕ} → {X : Fin k → Type u} → {Rev : Fin k → Type v} →
    BlackboardProtocol k X Rev → (∀ i, X i) → (∀ i, Rev i) → Fin k → List Bool
  | 0, _, _, _, _, _, i => i.elim0
  | _ + 1, _, _, t, x, r, i =>
      Fin.cases (t.transcript (x 0))
        (fun j => messagesAt ((t.run (x 0)) (r 0)) (fun u => x u.succ) (fun u => r u.succ) j) i

@[simp] theorem messagesAt_zero {k : ℕ} {X : Fin (k + 1) → Type u} {Rev : Fin (k + 1) → Type v}
    (t : MsgTree (X 0)
      (Rev 0 → BlackboardProtocol k (fun i => X i.succ) (fun i => Rev i.succ)))
    (x : ∀ i, X i) (r : ∀ i, Rev i) :
    (round t).messagesAt x r 0 = t.transcript (x 0) := by rfl

@[simp] theorem messagesAt_succ {k : ℕ} {X : Fin (k + 1) → Type u} {Rev : Fin (k + 1) → Type v}
    (t : MsgTree (X 0)
      (Rev 0 → BlackboardProtocol k (fun i => X i.succ) (fun i => Rev i.succ)))
    (x : ∀ i, X i) (r : ∀ i, Rev i) (j : Fin k) :
    (round t).messagesAt x r j.succ =
      ((t.run (x 0)) (r 0)).messagesAt (fun u => x u.succ) (fun u => r u.succ) j := by rfl

/-- The full blackboard transcript `Γ = ((M_0, r_0), ..., (M_{k-1}, r_{k-1}))`. -/
def transcriptAt {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    (π : BlackboardProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i) :
    ∀ i : Fin k, List Bool × Rev i :=
  fun i => (π.messagesAt x r i, r i)

/-- Worst-case total communication cost of `π` over all inputs `(x, r)` (`prelim.tex:70`). -/
noncomputable def worstCaseCost {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) : ℕ :=
  Finset.univ.sup fun p : (∀ i, X i) × (∀ i, Rev i) => π.commAt p.1 p.2

theorem commAt_le_worstCaseCost {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i) :
    π.commAt x r ≤ π.worstCaseCost :=
  Finset.le_sup (f := fun p : (∀ i, X i) × (∀ i, Rev i) => π.commAt p.1 p.2)
    (Finset.mem_univ (x, r))

theorem worstCaseCost_le_iff {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (s : ℕ) :
    π.worstCaseCost ≤ s ↔ ∀ x r, π.commAt x r ≤ s := by
  simp only [worstCaseCost, Finset.sup_le_iff, Finset.mem_univ, forall_const, Prod.forall]

/-- Every individual player's message length is at most `commAt`, hence at most `worstCaseCost`. -/
theorem messagesAt_length_le_commAt :
    ∀ {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
      (π : BlackboardProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i) (i : Fin k),
      (π.messagesAt x r i).length ≤ π.commAt x r
  | 0, _, _, _, _, _, i => i.elim0
  | _ + 1, _, _, t, x, r, i => by
    induction i using Fin.cases with
    | zero => simp only [messagesAt, commAt, Fin.cases_zero]; omega
    | succ j =>
      simp only [messagesAt, commAt, Fin.cases_succ]
      have h := messagesAt_length_le_commAt ((t.run (x 0)) (r 0))
        (fun u => x u.succ) (fun u => r u.succ) j
      omega

/-- Sum of individual message lengths equals `commAt`. -/
theorem sum_messagesAt_length :
    ∀ {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
      (π : BlackboardProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i),
      ∑ i : Fin k, (π.messagesAt x r i).length = π.commAt x r
  | 0, _, _, _, _, _ => by simp [commAt]
  | _ + 1, _, _, t, x, r => by
    rw [Fin.sum_univ_succ]
    simp only [messagesAt, commAt, Fin.cases_zero, Fin.cases_succ]
    rw [sum_messagesAt_length]

/-- Bounded-length message tuple `M = (M_0, ..., M_{k-1})` in `Fin k → BoundedBits bound` for any
upper bound `bound ≥ π.worstCaseCost`. -/
def boundedMessagesWith {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (bound : ℕ) (hbound : π.worstCaseCost ≤ bound)
    (x : ∀ i, X i) (r : ∀ i, Rev i) : Fin k → BoundedBits bound :=
  fun i => listToBoundedBits (π.messagesAt x r i)
    (((π.messagesAt_length_le_commAt x r i).trans (π.commAt_le_worstCaseCost x r)).trans hbound)

/-- Bounded-length full transcript `Γ` in `∀ i : Fin k, BoundedBits bound × Rev i`. -/
def boundedTranscriptWith {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (bound : ℕ) (hbound : π.worstCaseCost ≤ bound)
    (x : ∀ i, X i) (r : ∀ i, Rev i) : ∀ i : Fin k, BoundedBits bound × Rev i :=
  fun i => (π.boundedMessagesWith bound hbound x r i, r i)

/-- Bounded-length message tuple `M = (M_0, ..., M_{k-1})` in `BoundedBits π.worstCaseCost`. -/
noncomputable def boundedMessages {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i) :
    Fin k → BoundedBits π.worstCaseCost :=
  π.boundedMessagesWith π.worstCaseCost le_rfl x r

/-- Bounded-length full transcript `Γ = ((M_0, r_0), ..., (M_{k-1}, r_{k-1}))`. -/
noncomputable def boundedTranscript {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i) :
    ∀ i : Fin k, BoundedBits π.worstCaseCost × Rev i :=
  π.boundedTranscriptWith π.worstCaseCost le_rfl x r

theorem boundedMessagesWith_apply {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (bound : ℕ) (hbound : π.worstCaseCost ≤ bound)
    (x : ∀ i, X i) (r : ∀ i, Rev i) (i : Fin k) :
    π.boundedMessagesWith bound hbound x r i =
      listToBoundedBits (π.messagesAt x r i)
        (((π.messagesAt_length_le_commAt x r i).trans
          (π.commAt_le_worstCaseCost x r)).trans hbound) := by rfl

theorem boundedTranscriptWith_apply {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (bound : ℕ) (hbound : π.worstCaseCost ≤ bound)
    (x : ∀ i, X i) (r : ∀ i, Rev i) (i : Fin k) :
    π.boundedTranscriptWith bound hbound x r i =
      (π.boundedMessagesWith bound hbound x r i, r i) := by rfl

theorem boundedMessages_eq {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i) :
    π.boundedMessages x r = π.boundedMessagesWith π.worstCaseCost le_rfl x r := by rfl

theorem boundedTranscript_eq {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i) :
    π.boundedTranscript x r = π.boundedTranscriptWith π.worstCaseCost le_rfl x r := by rfl

theorem boundedMessagesWith_round_zero {k : ℕ} {X : Fin (k + 1) → Type u}
    {Rev : Fin (k + 1) → Type v} [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (tr : MsgTree (X 0)
      (Rev 0 → BlackboardProtocol k (fun i => X i.succ) (fun i => Rev i.succ)))
    (bound : ℕ) (hbound : (round tr).worstCaseCost ≤ bound)
    (hlen0 : ∀ x0 : X 0, (tr.transcript x0).length ≤ bound)
    (x : ∀ i, X i) (r : ∀ i, Rev i) :
    (round tr).boundedMessagesWith bound hbound x r 0 =
      tr.boundedTranscriptWith bound hlen0 (x 0) := by rfl

theorem boundedMessagesWith_round_succ {k : ℕ} {X : Fin (k + 1) → Type u}
    {Rev : Fin (k + 1) → Type v} [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (tr : MsgTree (X 0)
      (Rev 0 → BlackboardProtocol k (fun i => X i.succ) (fun i => Rev i.succ)))
    (bound : ℕ) (hbound : (round tr).worstCaseCost ≤ bound)
    (x : ∀ i, X i) (r : ∀ i, Rev i)
    (hnext : ((tr.run (x 0)) (r 0)).worstCaseCost ≤ bound) (j : Fin k) :
    (round tr).boundedMessagesWith bound hbound x r j.succ =
      ((tr.run (x 0)) (r 0)).boundedMessagesWith bound hnext
        (fun u => x u.succ) (fun u => r u.succ) j := by rfl

/-- The output `π.eval x r` is a deterministic function of the blackboard transcript alone
(player `k + 1` reads only the blackboard). -/
theorem eval_eq_of_transcriptAt_eq :
    ∀ {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
      (π : BlackboardProtocol k X Rev) {x₁ x₂ : ∀ i, X i} {r₁ r₂ : ∀ i, Rev i},
      π.transcriptAt x₁ r₁ = π.transcriptAt x₂ r₂ → π.eval x₁ r₁ = π.eval x₂ r₂
  | 0, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, t, x₁, x₂, r₁, r₂, h => by
    have h0 := congrFun h 0
    simp only [transcriptAt, messagesAt, Fin.cases_zero, Prod.mk.injEq] at h0
    have hrun : t.run (x₁ 0) = t.run (x₂ 0) := t.run_eq_of_transcript_eq h0.1
    simp only [eval, hrun, h0.2]
    refine eval_eq_of_transcriptAt_eq ((t.run (x₂ 0)) (r₂ 0)) ?_
    funext j
    have hj := congrFun h j.succ
    simpa [transcriptAt, messagesAt, hrun, h0.2] using hj

/-- Decoding function `decodeOut π` recovering `π.eval x r` from `π.boundedTranscript x r`. -/
noncomputable def decodeOut {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) :
    (∀ i : Fin k, BoundedBits π.worstCaseCost × Rev i) → Bool := fun γ =>
  let := Classical.decEq (∀ i : Fin k, BoundedBits π.worstCaseCost × Rev i)
  if h : ∃ p : (∀ i, X i) × (∀ i, Rev i), π.boundedTranscript p.1 p.2 = γ then
    π.eval h.choose.1 h.choose.2
  else false

theorem decodeOut_boundedTranscript {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i) :
    π.decodeOut (π.boundedTranscript x r) = π.eval x r := by
  classical
  have hex : ∃ p : (∀ i, X i) × (∀ i, Rev i),
      π.boundedTranscript p.1 p.2 = π.boundedTranscript x r := ⟨(x, r), rfl⟩
  simp only [decodeOut, hex, ↓reduceDIte]
  apply eval_eq_of_transcriptAt_eq
  funext i
  have hi := congrFun hex.choose_spec i
  simp only [boundedTranscript, boundedTranscriptWith, boundedMessagesWith, Prod.mk.injEq] at hi
  exact Prod.ext (listToBoundedBits_injective _ _ hi.1) hi.2

/-- Constant zero-cost protocol always outputting `b`. -/
def const : {k : ℕ} → {X : Fin k → Type u} → {Rev : Fin k → Type v} →
    Bool → BlackboardProtocol k X Rev
  | 0, _, _, b => finish b
  | _ + 1, _, _, b => round (MsgTree.leaf fun _ => const b)

theorem eval_const :
    ∀ {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
      (b : Bool) (x : ∀ i, X i) (r : ∀ i, Rev i),
      (const (X := X) (Rev := Rev) b).eval x r = b
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, b, x, r => eval_const b (fun i => x i.succ) (fun i => r i.succ)

theorem commAt_const :
    ∀ {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
      (b : Bool) (x : ∀ i, X i) (r : ∀ i, Rev i),
      (const (X := X) (Rev := Rev) b).commAt x r = 0
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, b, x, r => by
    simp [const, round, commAt, MsgTree.transcript, MsgTree.run, commAt_const]

theorem worstCaseCost_const {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)] (b : Bool) :
    (const (X := X) (Rev := Rev) b).worstCaseCost = 0 := by
  have h : (const (X := X) (Rev := Rev) b).worstCaseCost ≤ 0 := by
    rw [worstCaseCost_le_iff]
    intro x r
    simp [commAt_const]
  omega

/-- **Precomposing inputs** (`comap`): transform each player's private input via `f i` and each
revelation via `g i` without changing communication cost. -/
def comap : {k : ℕ} → {X : Fin k → Type u} → {X' : Fin k → Type u'} →
    {Rev : Fin k → Type v} → {Rev' : Fin k → Type v'} →
    (∀ i, X' i → X i) → (∀ i, Rev' i → Rev i) →
    BlackboardProtocol k X Rev → BlackboardProtocol k X' Rev'
  | 0, _, _, _, _, _, _, b => finish b.down
  | _ + 1, _, _, _, _, f, g, t =>
      t.map (f 0) fun next r' =>
        comap (fun i => f i.succ) (fun i => g i.succ) (next (g 0 r'))

theorem eval_comap :
    ∀ {k : ℕ} {X : Fin k → Type u} {X' : Fin k → Type u'}
      {Rev : Fin k → Type v} {Rev' : Fin k → Type v'}
      (f : ∀ i, X' i → X i) (g : ∀ i, Rev' i → Rev i)
      (π : BlackboardProtocol k X Rev) (x' : ∀ i, X' i) (r' : ∀ i, Rev' i),
      (π.comap f g).eval x' r' = π.eval (fun i => f i (x' i)) (fun i => g i (r' i))
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, f, g, t, x', r' => by
    let tr : MsgTree _ _ := t
    change (tr.map (f 0) (fun next r' =>
      comap (fun i => f i.succ) (fun i => g i.succ) (next (g 0 r')))).run (x' 0) (r' 0) |>
      fun next => next.eval (fun i => x' i.succ) (fun i => r' i.succ) = _
    rw [MsgTree.run_map]
    exact eval_comap (fun i => f i.succ) (fun i => g i.succ) _ _ _

theorem commAt_comap :
    ∀ {k : ℕ} {X : Fin k → Type u} {X' : Fin k → Type u'}
      {Rev : Fin k → Type v} {Rev' : Fin k → Type v'}
      (f : ∀ i, X' i → X i) (g : ∀ i, Rev' i → Rev i)
      (π : BlackboardProtocol k X Rev) (x' : ∀ i, X' i) (r' : ∀ i, Rev' i),
      (π.comap f g).commAt x' r' = π.commAt (fun i => f i (x' i)) (fun i => g i (r' i))
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, f, g, t, x', r' => by
    let tr : MsgTree _ _ := t
    change ((tr.map (f 0) (fun next r' =>
        comap (fun i => f i.succ) (fun i => g i.succ) (next (g 0 r')))).transcript (x' 0)).length +
      ((tr.map (f 0) (fun next r' =>
        comap (fun i => f i.succ) (fun i => g i.succ) (next (g 0 r')))).run (x' 0) (r' 0)).commAt
        (fun i => x' i.succ) (fun i => r' i.succ) =
      (tr.transcript (f 0 (x' 0))).length +
        (tr.run (f 0 (x' 0)) (g 0 (r' 0))).commAt (fun i => f i.succ (x' i.succ))
          (fun i => g i.succ (r' i.succ))
    rw [MsgTree.transcript_map, MsgTree.run_map,
      commAt_comap (fun i => f i.succ) (fun i => g i.succ)]

theorem messagesAt_comap :
    ∀ {k : ℕ} {X : Fin k → Type u} {X' : Fin k → Type u'}
      {Rev : Fin k → Type v} {Rev' : Fin k → Type v'}
      (f : ∀ i, X' i → X i) (g : ∀ i, Rev' i → Rev i)
      (π : BlackboardProtocol k X Rev) (x' : ∀ i, X' i) (r' : ∀ i, Rev' i) (i : Fin k),
      (π.comap f g).messagesAt x' r' i =
        π.messagesAt (fun j => f j (x' j)) (fun j => g j (r' j)) i
  | 0, _, _, _, _, _, _, _, _, _, i => i.elim0
  | _ + 1, _, _, _, _, f, g, t, x', r', i => by
    let tr : MsgTree _ _ := t
    cases i using Fin.cases with
    | zero =>
      change (tr.map (f 0) _).transcript (x' 0) = tr.transcript (f 0 (x' 0))
      exact MsgTree.transcript_map _ _ tr (x' 0)
    | succ j =>
      change ((tr.map (f 0) (fun next r' =>
          comap (fun u => f u.succ) (fun u => g u.succ) (next (g 0 r')))).run (x' 0)
          (r' 0)).messagesAt (fun u => x' u.succ) (fun u => r' u.succ) j =
        (tr.run (f 0 (x' 0)) (g 0 (r' 0))).messagesAt (fun u => f u.succ (x' u.succ))
          (fun u => g u.succ (r' u.succ)) j
      rw [MsgTree.run_map]
      exact messagesAt_comap (fun u => f u.succ) (fun u => g u.succ) _ _ _ j

private theorem pmf_bind_congr_on_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff p a).mpr ha]

private theorem pmf_map_congr_on_support {α β : Type*} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff p a).mpr ha]

/-- Uniform-bound helper for `sum_condEntropy_msg_le_expect_commAt`: keeping a fixed `bound` across
recursive calls avoids transcript width conversions. -/
private theorem sum_condEntropy_msg_le_expect_commAt_aux :
    ∀ {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
      [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
      (bound : ℕ) (π : BlackboardProtocol k X Rev) (hbound : π.worstCaseCost ≤ bound)
      (ν : PMF ((∀ i, X i) × (∀ i, Rev i))),
      ∑ i : Fin k, conditionalEntropy
        (ν.map fun p => (tuplePrefix (π.boundedTranscriptWith bound hbound p.1 p.2) i,
          π.boundedMessagesWith bound hbound p.1 p.2 i)) ≤
        ∑ p : (∀ i, X i) × (∀ i, Rev i), (ν p).toReal * (π.commAt p.1 p.2 : ℝ)
  | 0, _, _, _, _, _, _, _, _ => by simp [commAt]
  | k + 1, X, Rev, _, _, bound, t, hbound, ν => by
    classical
    let tr : MsgTree (X 0)
        (Rev 0 → BlackboardProtocol k (fun i => X i.succ) (fun i => Rev i.succ)) := t
    rw [Fin.sum_univ_succ]
    -- Round 0: prefix is empty, so conditional entropy equals `H(M_0) ≤ E[|M_0|]`.
    have h0_len : ∀ x0 : X 0, (tr.transcript x0).length ≤ bound := by
      intro x0
      by_cases hne : Nonempty ((∀ i : Fin k, X i.succ) × (∀ i : Fin (k + 1), Rev i))
      · obtain ⟨xTail, r⟩ := hne
        let x : ∀ i : Fin (k + 1), X i := Fin.cases x0 xTail
        have h1 := t.messagesAt_length_le_commAt x r 0
        have h2 := t.commAt_le_worstCaseCost x r
        simpa [messagesAt, tr, x] using (h1.trans h2).trans hbound
      · by_contra _
        exact hne ⟨fun i => (ν.support_nonempty.some.1 i.succ), ν.support_nonempty.some.2⟩
    have h0 : conditionalEntropy
        (ν.map fun p => (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) 0,
          t.boundedMessagesWith bound hbound p.1 p.2 0)) ≤
        ∑ p, (ν p).toReal * ((tr.transcript (p.1 0)).length : ℝ) := by
      let emptyPre : ∀ j : Fin ((0 : Fin (k + 1)).1),
          BoundedBits bound × Rev ⟨j.1, j.2.trans (0 : Fin (k + 1)).2⟩ :=
        fun j => absurd j.2 (Nat.not_lt_zero _)
      have htriv :
          (ν.map fun p => (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) 0,
            t.boundedMessagesWith bound hbound p.1 p.2 0)) =
          (ν.map fun p => t.boundedMessagesWith bound hbound p.1 p.2 0).map
            (fun b => (emptyPre, b)) := by
        rw [PMF.map_comp]
        congr 1; funext p
        exact Prod.ext (funext fun j => absurd j.2 (Nat.not_lt_zero _)) rfl
      rw [htriv, conditionalEntropy_map_const]
      have hmarg :
          (ν.map fun p => t.boundedMessagesWith bound hbound p.1 p.2 0) =
          (ν.map fun p => p.1 0).map (tr.boundedTranscriptWith bound h0_len) := by
        rw [PMF.map_comp]
        rfl
      rw [hmarg]
      have hle := MsgTree.entropy_boundedTranscriptWith_le_expect_len tr bound h0_len
        (ν.map fun p => p.1 0)
      exact hle.trans_eq
        (sum_map_mul ν (fun p => p.1 0) (fun x0 => ((tr.transcript x0).length : ℝ)))
    -- Rounds `1..k`: condition on round 0's `(M_0, r_0)` and apply the induction hypothesis.
    let γ0 (p : (∀ i, X i) × (∀ i, Rev i)) : BoundedBits bound × Rev 0 :=
      (t.boundedMessagesWith bound hbound p.1 p.2 0, p.2 0)
    let tailIn (p : (∀ i, X i) × (∀ i, Rev i)) :
        (∀ i : Fin k, X i.succ) × (∀ i : Fin k, Rev i.succ) :=
      (fun i => p.1 i.succ, fun i => p.2 i.succ)
    let joint0 : PMF ((BoundedBits bound × Rev 0) × ((∀ i, X i) × (∀ i, Rev i))) :=
      ν.map fun p => (γ0 p, p)
    let p0 : PMF (BoundedBits bound × Rev 0) := joint0.map Prod.fst
    let nextOf (g : BoundedBits bound × Rev 0) :
        BlackboardProtocol k (fun i => X i.succ) (fun i => Rev i.succ) :=
      if h : ∃ x0 : X 0, listToBoundedBits (tr.transcript x0) (h0_len x0) = g.1 then
        (tr.run h.choose) g.2
      else const false
    have hnextOf_bound (g : BoundedBits bound × Rev 0) : (nextOf g).worstCaseCost ≤ bound := by
      dsimp only [nextOf]
      split_ifs with h
      · rw [worstCaseCost_le_iff]
        intro xTail rTail
        let x : ∀ i : Fin (k + 1), X i := Fin.cases h.choose xTail
        let r : ∀ i : Fin (k + 1), Rev i := Fin.cases g.2 rTail
        have hc := t.commAt_le_worstCaseCost x r
        have hstep : ((tr.run h.choose) g.2).commAt xTail rTail ≤ t.commAt x r := by
          change ((tr.run h.choose) g.2).commAt xTail rTail ≤
            (tr.transcript (x 0)).length +
              ((tr.run (x 0)) (r 0)).commAt (fun i => x i.succ) (fun i => r i.succ)
          simp only [x, r, Fin.cases_zero, Fin.cases_succ]
          exact Nat.le_add_left _ _
        exact (hstep.trans hc).trans hbound
      · rw [worstCaseCost_const]; exact Nat.zero_le _
    have hnextOf_eq (p : (∀ i, X i) × (∀ i, Rev i)) :
        nextOf (γ0 p) = (tr.run (p.1 0)) (p.2 0) := by
      have hex : ∃ x0 : X 0, listToBoundedBits (tr.transcript x0) (h0_len x0) = (γ0 p).1 :=
        ⟨p.1 0, rfl⟩
      simp only [nextOf, hex, ↓reduceDIte]
      have htr : tr.transcript hex.choose = tr.transcript (p.1 0) :=
        listToBoundedBits_injective (h0_len hex.choose) (h0_len (p.1 0)) hex.choose_spec
      rw [tr.run_eq_of_transcript_eq htr]
    have hreplay : ν = p0.bind (conditionalSnd joint0) := by
      have hp0 : p0 = ν.map γ0 := by
        simp only [p0, joint0, PMF.map_comp, Function.comp_def]
      have h := congrArg (PMF.map Prod.snd) (bind_conditionalSnd joint0)
      simp only [joint0, PMF.map_bind, PMF.map_comp, Function.comp_def,
        show (fun p : (∀ i, X i) × (∀ i, Rev i) => p) = id from rfl, PMF.map_id] at h
      rw [hp0]
      exact h.symm
    have hterm (j : Fin k) :
        conditionalEntropy
          (ν.map fun p => (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) j.succ,
            t.boundedMessagesWith bound hbound p.1 p.2 j.succ)) =
        ∑ g : BoundedBits bound × Rev 0, (p0 g).toReal *
          conditionalEntropy (((conditionalSnd joint0 g).map tailIn).map fun q =>
            (tuplePrefix ((nextOf g).boundedTranscriptWith bound (hnextOf_bound g) q.1 q.2) j,
              (nextOf g).boundedMessagesWith bound (hnextOf_bound g) q.1 q.2 j)) := by
      let PreJ := ∀ u : Fin j.1, BoundedBits bound × Rev ⟨u.1 + 1, by omega⟩
      let PreJSucc := ∀ u : Fin j.succ.1, BoundedBits bound × Rev ⟨u.1, u.2.trans j.succ.2⟩
      let combine (x : (BoundedBits bound × Rev 0) × PreJ) : PreJSucc :=
        fun u =>
          if h0u : u.1 = 0 then
            (x.1.1, (show Rev 0 = Rev ⟨u.1, u.2.trans j.succ.2⟩ from by
              congr 1; ext; simp [h0u]) ▸ x.1.2)
          else
            let v : Fin j.1 := ⟨u.1 - 1, by have := u.2; simp only [Fin.val_succ] at this; omega⟩
            ((x.2 v).1,
              (show Rev ⟨v.1 + 1, by omega⟩ = Rev ⟨u.1, u.2.trans j.succ.2⟩ from by
                congr 1; ext; dsimp only [v]; omega) ▸ (x.2 v).2)
      have hcombine_inj : Function.Injective combine := by
        rintro ⟨g₁, pre₁⟩ ⟨g₂, pre₂⟩ heq
        have h0' := congrFun heq ⟨0, Nat.zero_lt_succ j.1⟩
        simp only [combine, ↓reduceDIte] at h0'
        have hg : g₁ = g₂ := Prod.ext (Prod.mk.inj h0').1 (by simpa using (Prod.mk.inj h0').2)
        refine Prod.ext hg (funext fun v => ?_)
        have hv := congrFun heq ⟨v.1 + 1, Nat.succ_lt_succ v.2⟩
        simp only [combine, Nat.succ_ne_zero, ↓reduceDIte] at hv
        refine Prod.ext (Prod.mk.inj hv).1 ?_
        have h2 := (Prod.mk.inj hv).2
        simpa using h2
      let ker (g : BoundedBits bound × Rev 0) : PMF (PreJ × BoundedBits bound) :=
        ((conditionalSnd joint0 g).map tailIn).map fun q =>
          (tuplePrefix ((nextOf g).boundedTranscriptWith bound (hnextOf_bound g) q.1 q.2) j,
            (nextOf g).boundedMessagesWith bound (hnextOf_bound g) q.1 q.2 j)
      have hsig := conditionalEntropy_bind_sigma p0 (fun g => ker g)
      let bigDist := p0.bind fun g =>
        (ker g).map fun pair => ((g, pair.1), pair.2)
      have hbig_eq : bigDist.map (fun pair => (combine pair.1, pair.2)) =
          ν.map fun p => (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) j.succ,
            t.boundedMessagesWith bound hbound p.1 p.2 j.succ) := by
        conv_rhs => rw [hreplay, PMF.map_bind]
        simp only [bigDist, ker, PMF.map_bind, PMF.map_comp, Function.comp_def]
        refine pmf_bind_congr_on_support p0 _ _ fun g hg => ?_
        refine pmf_map_congr_on_support (conditionalSnd joint0 g) _ _ fun p hp => ?_
        have hpg := (mem_support_conditionalSnd_iff joint0 g hg p).mp hp
        obtain ⟨p', _, hgp⟩ := (PMF.mem_support_map_iff _ _ _).mp hpg
        have hg_eq : γ0 p = g := (Prod.mk.inj hgp).2 ▸ (Prod.mk.inj hgp).1
        refine Prod.ext (funext fun u => ?_) ?_
        · dsimp only [combine]
          split_ifs with h0u
          · have hu0 : (0 : Fin (k + 1)) = ⟨u.1, u.2.trans j.succ.2⟩ := by ext; simp [h0u]
            simp only [tuplePrefix_apply, boundedTranscriptWith, ← hg_eq, γ0]
            have hcast : ∀ (i : Fin (k + 1)) (hRev : Rev 0 = Rev i), (0 : Fin (k + 1)) = i →
                (t.boundedMessagesWith bound hbound p.1 p.2 0, hRev ▸ p.2 0) =
                  (t.boundedMessagesWith bound hbound p.1 p.2 i, p.2 i) := by
              rintro _ _ rfl; rfl
            exact hcast _ _ hu0
          · let v : Fin k := ⟨u.1 - 1, by
              have := u.2; simp only [Fin.val_succ] at this; omega⟩
            have hsu : v.succ = ⟨u.1, u.2.trans j.succ.2⟩ := by
              ext; simp only [Fin.val_succ, v]; omega
            simp only [tuplePrefix_apply, boundedTranscriptWith, boundedMessagesWith, tailIn,
              ← hg_eq, hnextOf_eq]
            have hcast : ∀ (i : Fin (k + 1)) (hRev : Rev v.succ = Rev i)
                (hl : (t.messagesAt p.1 p.2 i).length ≤ bound), v.succ = i →
                (listToBoundedBits
                    ((tr.run (p.1 0) (p.2 0)).messagesAt
                      (fun r => p.1 r.succ) (fun r => p.2 r.succ) v)
                    (((tr.run (p.1 0) (p.2 0)).messagesAt_length_le_commAt
                        (fun r => p.1 r.succ) (fun r => p.2 r.succ) v |>.trans
                      ((tr.run (p.1 0) (p.2 0)).commAt_le_worstCaseCost _ _)).trans
                      (hnextOf_eq p ▸ hnextOf_bound (γ0 p))),
                  hRev ▸ p.2 v.succ) =
                (listToBoundedBits (t.messagesAt p.1 p.2 i) hl, p.2 i) := by
              rintro _ _ _ rfl
              rfl
            exact hcast _ _ _ hsu
        · simp only [boundedMessagesWith, tailIn, ← hg_eq, hnextOf_eq, messagesAt, Fin.cases_succ]
          rfl
      rw [← hbig_eq, condEntropy_map_fst_of_injective _ hcombine_inj]
      let toSig : (BoundedBits bound × Rev 0) × PreJ → Σ _ : BoundedBits bound × Rev 0, PreJ :=
        fun x => ⟨x.1, x.2⟩
      have htoSig_inj : Function.Injective toSig := fun a b h => by
        cases a; cases b
        simp only [toSig, Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      rw [← condEntropy_map_fst_of_injective bigDist htoSig_inj]
      have hsig_lhs :
          bigDist.map (fun x => (toSig x.1, x.2)) =
          p0.bind fun a => (ker a).map fun pair => (⟨a, pair.1⟩, pair.2) := by
        simp only [bigDist, PMF.map_bind, PMF.map_comp, Function.comp_def, toSig]
      rw [hsig_lhs, hsig]
    have hrest : ∑ j : Fin k, conditionalEntropy
        (ν.map fun p => (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) j.succ,
          t.boundedMessagesWith bound hbound p.1 p.2 j.succ)) ≤
        ∑ p, (ν p).toReal * (((tr.run (p.1 0)) (p.2 0)).commAt (tailIn p).1 (tailIn p).2 : ℝ) := by
      calc
        ∑ j : Fin k, conditionalEntropy
            (ν.map fun p =>
              (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) j.succ,
                t.boundedMessagesWith bound hbound p.1 p.2 j.succ))
          = ∑ j : Fin k, ∑ g : BoundedBits bound × Rev 0, (p0 g).toReal *
              conditionalEntropy (((conditionalSnd joint0 g).map tailIn).map fun q =>
                (tuplePrefix ((nextOf g).boundedTranscriptWith bound (hnextOf_bound g) q.1 q.2) j,
                  (nextOf g).boundedMessagesWith bound (hnextOf_bound g) q.1 q.2 j)) :=
            Finset.sum_congr rfl fun j _ => hterm j
        _ = ∑ g : BoundedBits bound × Rev 0, (p0 g).toReal *
              ∑ j : Fin k, conditionalEntropy (((conditionalSnd joint0 g).map tailIn).map fun q =>
                (tuplePrefix ((nextOf g).boundedTranscriptWith bound (hnextOf_bound g) q.1 q.2) j,
                  (nextOf g).boundedMessagesWith bound (hnextOf_bound g) q.1 q.2 j)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ g : BoundedBits bound × Rev 0, (p0 g).toReal *
              ∑ q, (((conditionalSnd joint0 g).map tailIn) q).toReal *
                ((nextOf g).commAt q.1 q.2 : ℝ) := by
            refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            exact sum_condEntropy_msg_le_expect_commAt_aux bound (nextOf g) (hnextOf_bound g)
              ((conditionalSnd joint0 g).map tailIn)
        _ = ∑ g : BoundedBits bound × Rev 0, (p0 g).toReal *
              ∑ p, (conditionalSnd joint0 g p).toReal *
                ((nextOf g).commAt (tailIn p).1 (tailIn p).2 : ℝ) := by
            refine Finset.sum_congr rfl fun g _ => congrArg _ (sum_map_mul _ _ _)
        _ = ∑ p, (ν p).toReal *
              (((tr.run (p.1 0)) (p.2 0)).commAt (tailIn p).1 (tailIn p).2 : ℝ) := by
            have h1 := sum_conditionalSnd_map ν γ0
              (fun g p => ((nextOf g).commAt (tailIn p).1 (tailIn p).2 : ℝ))
            have h2 : ∑ p, (ν p).toReal *
                ∑ y, (conditionalSnd joint0 (γ0 p) y).toReal *
                  ((nextOf (γ0 p)).commAt (tailIn y).1 (tailIn y).2 : ℝ) =
                ∑ g : BoundedBits bound × Rev 0, (p0 g).toReal *
                  ∑ y, (conditionalSnd joint0 g y).toReal *
                    ((nextOf g).commAt (tailIn y).1 (tailIn y).2 : ℝ) := by
              have hp0_eq : p0 = ν.map γ0 := by
                simp only [p0, joint0, PMF.map_comp, Function.comp_def]
              rw [hp0_eq, sum_map_mul]
            rw [← h2]
            refine h1.trans (Finset.sum_congr rfl fun p _ => ?_)
            rw [hnextOf_eq]
    calc
      conditionalEntropy
          (ν.map fun p => (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) 0,
            t.boundedMessagesWith bound hbound p.1 p.2 0)) +
          ∑ j : Fin k, conditionalEntropy
            (ν.map fun p =>
              (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) j.succ,
                t.boundedMessagesWith bound hbound p.1 p.2 j.succ))
        ≤ ∑ p, (ν p).toReal * ((tr.transcript (p.1 0)).length : ℝ) +
            ∑ p, (ν p).toReal *
              (((tr.run (p.1 0)) (p.2 0)).commAt (tailIn p).1 (tailIn p).2 : ℝ) :=
          add_le_add h0 hrest
      _ = ∑ p, (ν p).toReal * (t.commAt p.1 p.2 : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [commAt, Nat.cast_add, mul_add]
          rfl

/-- **Kraft–Gibbs protocol entropy bound**: for ANY deterministic (possibly non-oblivious)
blackboard protocol `π` and ANY input distribution `ν`, the sum of conditional message entropies
is at most the expected total communication cost. -/
theorem sum_condEntropy_msg_le_expect_commAt {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (ν : PMF ((∀ i, X i) × (∀ i, Rev i))) :
    ∑ i : Fin k, conditionalEntropy
      (ν.map fun p => (tuplePrefix (π.boundedTranscript p.1 p.2) i,
        π.boundedMessages p.1 p.2 i)) ≤
      ∑ p : (∀ i, X i) × (∀ i, Rev i), (ν p).toReal * (π.commAt p.1 p.2 : ℝ) :=
  sum_condEntropy_msg_le_expect_commAt_aux π.worstCaseCost π le_rfl ν

/-- For any deterministic (possibly non-oblivious) blackboard protocol `π`, the sum of conditional
message entropies `∑ i, H(M_i | Γ_{< i})` is at most `π.worstCaseCost`. -/
theorem sum_condEntropy_msg_le_cost {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (ν : PMF ((∀ i, X i) × (∀ i, Rev i))) :
    ∑ i : Fin k, conditionalEntropy
      (ν.map fun p => (tuplePrefix (π.boundedTranscript p.1 p.2) i,
        π.boundedMessages p.1 p.2 i)) ≤ (π.worstCaseCost : ℝ) := by
  refine (π.sum_condEntropy_msg_le_expect_commAt ν).trans ?_
  exact sum_mul_le ν (fun p => (π.commAt p.1 p.2 : ℝ)) (π.worstCaseCost : ℝ)
    fun p => Nat.cast_le.mpr (π.commAt_le_worstCaseCost p.1 p.2)

/-- Conditioning on the full transcript reduces message entropy below `H(M)` (`lb.tex:170-173`). -/
theorem sum_condEntropy_msg_le_entropy_messages {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (ν : PMF ((∀ i, X i) × (∀ i, Rev i))) :
    ∑ i : Fin k, conditionalEntropy
      (ν.map fun p => (tuplePrefix (π.boundedTranscript p.1 p.2) i,
        π.boundedMessages p.1 p.2 i)) ≤
      entropy (ν.map fun p => π.boundedMessages p.1 p.2) := by
  rw [entropy_chain_rule (ν.map fun p => π.boundedMessages p.1 p.2)]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := conditionalEntropy_map_fst_ge
    (ν.map fun p => (tuplePrefix (π.boundedTranscript p.1 p.2) i, π.boundedMessages p.1 p.2 i))
    (fun pre (j : Fin i.1) => (pre j).1)
  have hcomp :
      (ν.map fun p => (tuplePrefix (π.boundedTranscript p.1 p.2) i,
        π.boundedMessages p.1 p.2 i)).map (fun t => (fun j : Fin i.1 => (t.1 j).1, t.2)) =
      (ν.map fun p => π.boundedMessages p.1 p.2).map fun m => (tuplePrefix m i, m i) := by
    rw [PMF.map_comp, PMF.map_comp]
    congr 1; funext p
    exact Prod.ext (funext fun j => by
      simp [tuplePrefix_apply, boundedTranscript, boundedTranscriptWith, boundedMessages]) rfl
  rwa [hcomp] at h

end BlackboardProtocol

/-! ### Randomized blackboard communication complexity (`def:rand-cc`) and private-message model -/

/-- `BlackboardProtocol` as a `Cslib.RandomizedCost` model on `(∀ i, X i) × (∀ i, Rev i)`, giving
public-coin randomized protocols, error probabilities, worst-case complexity, and Yao's minimax
averaging principle directly from `CslibFrontier`. -/
noncomputable def blackboardRandomizedCost (k : ℕ) (X : Fin k → Type u) (Rev : Fin k → Type v)
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)] :
    RandomizedCost (BlackboardProtocol k X Rev) ((∀ i, X i) × (∀ i, Rev i)) Bool where
  eval π p := π.eval p.1 p.2
  cost π := π.worstCaseCost

@[simp] theorem blackboardRandomizedCost_eval {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (p : (∀ i, X i) × (∀ i, Rev i)) :
    (blackboardRandomizedCost k X Rev).eval π p = π.eval p.1 p.2 := by rfl

@[simp] theorem blackboardRandomizedCost_cost {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)] (π : BlackboardProtocol k X Rev) :
    (blackboardRandomizedCost k X Rev).cost π = π.worstCaseCost := by rfl

/-- **Definition 2.2** (`def:rand-cc`, `prelim.tex:83-85`): Public-coin randomized communication
complexity of a partial relation `R` on promise set `A` with error probability at most `δ`
(i.e. probability of success at least `1 - δ`). -/
noncomputable def randCommComplexity {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (δ : ℝ) (R : ((∀ i, X i) × (∀ i, Rev i)) → Bool → Prop)
    (A : Set ((∀ i, X i) × (∀ i, Rev i))) : ℕ∞ :=
  (blackboardRandomizedCost k X Rev).ecomplexity δ R A

theorem randCommComplexity_eq {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (δ : ℝ) (R : ((∀ i, X i) × (∀ i, Rev i)) → Bool → Prop)
    (A : Set ((∀ i, X i) × (∀ i, Rev i))) :
    randCommComplexity (X := X) (Rev := Rev) δ R A =
      (blackboardRandomizedCost k X Rev).ecomplexity δ R A := by rfl

/-- A randomized blackboard protocol with BOTH public randomness (a distribution `pub` over
coin-parameterized deterministic protocols) AND per-player private random tapes `Coins i`
(`prelim.tex:63`). -/
structure PrivatePublicProtocol (k : ℕ) (X : Fin k → Type u) (Rev : Fin k → Type v)
    (Coins : Fin k → Type w) [∀ i, Fintype (Coins i)] [∀ i, Nonempty (Coins i)] where
  /-- Public-coin distribution over deterministic protocols that also read private coins. -/
  pub : PMF (BlackboardProtocol k (fun i => X i × Coins i) Rev)

/-- Convert a private+public-coin protocol into an equivalent public-coin protocol by drawing
all private coins from the shared random tape. -/
noncomputable def PrivatePublicProtocol.toPublicCoin {k : ℕ} {X : Fin k → Type u}
    {Rev : Fin k → Type v} {Coins : Fin k → Type w}
    [∀ i, Fintype (Coins i)] [∀ i, Nonempty (Coins i)]
    (P : PrivatePublicProtocol k X Rev Coins) :
    PMF (BlackboardProtocol k X Rev) :=
  P.pub.bind fun π =>
    (uniformOfFintype (∀ i, Coins i)).map fun c =>
      π.comap (fun i x => (x, c i)) (fun _ r => r)

/-- Error probability of a private+public-coin protocol on input `(x, r)`. -/
noncomputable def PrivatePublicProtocol.errorProb {k : ℕ} {X : Fin k → Type u}
    {Rev : Fin k → Type v} {Coins : Fin k → Type w}
    [∀ i, Fintype (Coins i)] [∀ i, Nonempty (Coins i)]
    (P : PrivatePublicProtocol k X Rev Coins)
    (R : ((∀ i, X i) × (∀ i, Rev i)) → Bool → Prop)
    (p : (∀ i, X i) × (∀ i, Rev i)) : ℝ :=
  ((P.pub.bind fun π => (uniformOfFintype (∀ i, Coins i)).map fun c =>
    π.eval (fun i => (p.1 i, c i)) p.2).toOuterMeasure { b | ¬R p b }).toReal

theorem PrivatePublicProtocol.errorProb_toPublicCoin {k : ℕ} {X : Fin k → Type u}
    {Rev : Fin k → Type v} {Coins : Fin k → Type w}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    [∀ i, Fintype (Coins i)] [∀ i, Nonempty (Coins i)]
    (P : PrivatePublicProtocol k X Rev Coins)
    (R : ((∀ i, X i) × (∀ i, Rev i)) → Bool → Prop)
    (p : (∀ i, X i) × (∀ i, Rev i)) :
    (blackboardRandomizedCost k X Rev).errorProb P.toPublicCoin R p = P.errorProb R p := by
  simp only [RandomizedCost.errorProb, Cslib.Probability.PMF.errorProb,
    PrivatePublicProtocol.errorProb, blackboardRandomizedCost, PrivatePublicProtocol.toPublicCoin]
  have hmap :
      (P.pub.bind fun π => (uniformOfFintype (∀ i, Coins i)).map fun c =>
        π.comap (fun i x => (x, c i)) (fun _ r => r)).map (fun π => π.eval p.1 p.2) =
      P.pub.bind fun π => (uniformOfFintype (∀ i, Coins i)).map fun c =>
        π.eval (fun i => (p.1 i, c i)) p.2 := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, BlackboardProtocol.eval_comap]
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  rfl

theorem PrivatePublicProtocol.maxCost_toPublicCoin_le {k : ℕ} {X : Fin k → Type u}
    {Rev : Fin k → Type v} {Coins : Fin k → Type w}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    [∀ i, Fintype (Coins i)] [∀ i, Nonempty (Coins i)]
    (P : PrivatePublicProtocol k X Rev Coins) :
    maxCost (blackboardRandomizedCost k X Rev).cost P.toPublicCoin ≤
      maxCost (blackboardRandomizedCost k (fun i => X i × Coins i) Rev).cost P.pub := by
  refine maxCost_le_iff.mpr fun π' hπ' => ?_
  obtain ⟨π, hπ, hc⟩ := (PMF.mem_support_bind_iff _ _ _).mp hπ'
  obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
  have hle : (π.comap (fun i x => (x, c i)) (fun _ r => r)).worstCaseCost ≤ π.worstCaseCost := by
    rw [BlackboardProtocol.worstCaseCost_le_iff]
    intro x r
    rw [BlackboardProtocol.commAt_comap]
    exact π.commAt_le_worstCaseCost (fun i => (x i, c i)) r
  exact (Nat.cast_le.mpr hle).trans (le_maxCost hπ)

/-- **Definition 1.1** (`def:informal-chain`, `intro.tex:11-16`): A deterministic one-way
private-message protocol where player `i` receives only the single message `m_{i-1}` from
player `i - 1`, together with their own inputs `(X i, r_{i-1})`, and sends a single message `m_i`
to player `i + 1`. -/
structure PrivateMessageProtocol (k : ℕ) (X : Fin k → Type u) (Rev : Fin k → Type v) where
  /-- Message length sent by player `i` to player `i + 1`. -/
  msgLen : Fin k → ℕ
  /-- Player `0` sends `msgLen 0` bits from `X 0`. -/
  firstSend : (h : 0 < k) → X ⟨0, h⟩ → Fin (msgLen ⟨0, h⟩) → Bool
  /-- Player `i + 1` sends `msgLen (i + 1)` bits from `X (i + 1)`, `Rev i`, and `M_i`. -/
  stepSend : (i : ℕ) → (hi : i + 1 < k) →
    X ⟨i + 1, hi⟩ → Rev ⟨i, Nat.lt_of_succ_lt hi⟩ →
    (Fin (msgLen ⟨i, Nat.lt_of_succ_lt hi⟩) → Bool) → Fin (msgLen ⟨i + 1, hi⟩) → Bool
  /-- Player `k + 1` outputs a bit from `Rev (k - 1)` and `M_{k-1}` (when `k > 0`). -/
  finalOut : (hk : 0 < k) → Rev ⟨k - 1, Nat.sub_lt hk one_pos⟩ →
    (Fin (msgLen ⟨k - 1, Nat.sub_lt hk one_pos⟩) → Bool) → Bool

/-- Total communication cost of a private-message protocol (`∑ i, msgLen i`). -/
def PrivateMessageProtocol.totalComm {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    (P : PrivateMessageProtocol k X Rev) : ℕ :=
  ∑ i : Fin k, P.msgLen i

/-- Message sent by player `i` in a private-message protocol on inputs `(x, r)`. -/
def PrivateMessageProtocol.msgAt {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    (P : PrivateMessageProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i) :
    (i : Fin k) → Fin (P.msgLen i) → Bool
  | ⟨0, h0⟩ => P.firstSend h0 (x ⟨0, h0⟩)
  | ⟨m + 1, hm⟩ =>
      P.stepSend m hm (x ⟨m + 1, hm⟩) (r ⟨m, Nat.lt_of_succ_lt hm⟩)
        (P.msgAt x r ⟨m, Nat.lt_of_succ_lt hm⟩)

/-- Output of a private-message protocol on `(x, r)` (defaulting to `false` when `k = 0`). -/
def PrivateMessageProtocol.eval {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    (P : PrivateMessageProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i) : Bool :=
  if hk : 0 < k then
    P.finalOut hk (r ⟨k - 1, Nat.sub_lt hk one_pos⟩) (P.msgAt x r ⟨k - 1, Nat.sub_lt hk one_pos⟩)
  else false

/-- Send function for player `m` in a private-message protocol given the previous message. -/
private def PrivateMessageProtocol.sendAt {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    (P : PrivateMessageProtocol k X Rev) :
    (m : ℕ) → (hlt : m < k) →
    Option (Σ (i : Fin k), Rev i × (Fin (P.msgLen i) → Bool)) →
    X ⟨m, hlt⟩ → Fin (P.msgLen ⟨m, hlt⟩) → Bool
  | 0, h0, _, x => P.firstSend h0 x
  | m' + 1, hm', some ⟨i, r_prev, m_prev⟩, x =>
      if hi : i = ⟨m', Nat.lt_of_succ_lt hm'⟩ then
        P.stepSend m' hm' x (hi ▸ r_prev) (hi ▸ m_prev)
      else fun _ => false
  | _ + 1, _, none, _ => fun _ => false

/-- Helper embedding a suffix of a private-message protocol into `BlackboardProtocol`. -/
def PrivateMessageProtocol.toBlackboardAux {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    (P : PrivateMessageProtocol k X Rev) :
    (d : ℕ) → (hd : d ≤ k) →
    (prev : Option (Σ (i : Fin k), Rev i × (Fin (P.msgLen i) → Bool))) →
    BlackboardProtocol d
      (fun j => X ⟨k - d + j.1, by omega⟩) (fun j => Rev ⟨k - d + j.1, by omega⟩)
  | 0, _, prev =>
      BlackboardProtocol.finish (if hk : 0 < k then
        match prev with
        | some ⟨i, r_prev, m_prev⟩ =>
            if hi : i = ⟨k - 1, Nat.sub_lt hk one_pos⟩ then
              P.finalOut hk (hi ▸ r_prev) (hi ▸ m_prev)
            else false
        | none => false
      else false)
  | d + 1, hd, prev =>
      let m := k - (d + 1)
      have hlt : m < k := by omega
      let idx : Fin k := ⟨m, hlt⟩
      BlackboardProtocol.round (MsgTree.sendBits (P.msgLen idx)
        (fun x => P.sendAt m hlt prev x)
        (fun msg r =>
          let next := P.toBlackboardAux d (by omega) (some ⟨idx, r, msg⟩)
          (by
            have h1 : (fun j : Fin d => X ⟨k - d + j.1, by omega⟩) =
                (fun j : Fin d => X ⟨k - (d + 1) + j.succ.1, by omega⟩) := by
              funext j; congr 1; ext; simp only [Fin.val_succ]; omega
            have h2 : (fun j : Fin d => Rev ⟨k - d + j.1, by omega⟩) =
                (fun j : Fin d => Rev ⟨k - (d + 1) + j.succ.1, by omega⟩) := by
              funext j; congr 1; ext; simp only [Fin.val_succ]; omega
            exact h1 ▸ h2 ▸ next)))

/-- Embed a deterministic private-message protocol into `BlackboardProtocol`. -/
def PrivateMessageProtocol.toBlackboard {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    (P : PrivateMessageProtocol k X Rev) : BlackboardProtocol k X Rev :=
  let raw := P.toBlackboardAux k le_rfl none
  (by
    have h1 : (fun j : Fin k => X ⟨k - k + j.1, by omega⟩) = X := by
      funext j; congr 1; ext; simp
    have h2 : (fun j : Fin k => Rev ⟨k - k + j.1, by omega⟩) = Rev := by
      funext j; congr 1; ext; simp
    exact h1 ▸ h2 ▸ raw)

private theorem blackboard_eval_cast {k : ℕ} {X X' : Fin k → Type u} {Rev Rev' : Fin k → Type v}
    (hX : X = X') (hRev : Rev = Rev') (π : BlackboardProtocol k X Rev)
    (x : ∀ i, X i) (r : ∀ i, Rev i) (x' : ∀ i, X' i) (r' : ∀ i, Rev' i)
    (hx : ∀ i, HEq (x' i) (x i)) (hr : ∀ i, HEq (r' i) (r i)) :
    (hX ▸ hRev ▸ π).eval x' r' = π.eval x r := by
  subst hX; subst hRev
  have hx' : x' = x := funext fun i => eq_of_heq (hx i)
  have hr' : r' = r := funext fun i => eq_of_heq (hr i)
  subst hx'; subst hr'; rfl

private theorem blackboard_commAt_cast {k : ℕ} {X X' : Fin k → Type u}
    {Rev Rev' : Fin k → Type v} (hX : X = X') (hRev : Rev = Rev')
    (π : BlackboardProtocol k X Rev) (x' : ∀ i, X' i) (r' : ∀ i, Rev' i) :
    (hX ▸ hRev ▸ π).commAt x' r' =
      π.commAt (fun i => (congrFun hX i).symm ▸ x' i)
        (fun i => (congrFun hRev i).symm ▸ r' i) := by
  subst hX; subst hRev; rfl

private theorem sigma_prev_eq {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    (P : PrivateMessageProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i)
    (i₁ i₂ : Fin k) (hi : i₁ = i₂) (r₁ : Rev i₁) (m₁ : Fin (P.msgLen i₁) → Bool)
    (hr : HEq r₁ (r i₂)) (hm : HEq m₁ (P.msgAt x r i₂)) :
    (⟨i₁, r₁, m₁⟩ : Σ i : Fin k, Rev i × (Fin (P.msgLen i) → Bool)) =
      ⟨i₂, r i₂, P.msgAt x r i₂⟩ := by
  subst hi; congr 1; exact Prod.ext (eq_of_heq hr) (eq_of_heq hm)

private theorem PrivateMessageProtocol.sendAt_eq_msgAt {k : ℕ}
    {X : Fin k → Type u} {Rev : Fin k → Type v} (P : PrivateMessageProtocol k X Rev)
    (x : ∀ i, X i) (r : ∀ i, Rev i) :
    ∀ (m : ℕ) (hlt : m < k)
      (prev : Option (Σ (i : Fin k), Rev i × (Fin (P.msgLen i) → Bool))),
      (∀ (hm : 0 < m), prev = some ⟨⟨m - 1, by omega⟩,
        r ⟨m - 1, by omega⟩, P.msgAt x r ⟨m - 1, by omega⟩⟩) →
      P.sendAt m hlt prev (x ⟨m, hlt⟩) = P.msgAt x r ⟨m, hlt⟩
  | 0, _, _, _ => by simp [PrivateMessageProtocol.sendAt, PrivateMessageProtocol.msgAt]
  | m' + 1, hm', prev, hprev => by
    rw [hprev (Nat.succ_pos m')]
    simp only [PrivateMessageProtocol.sendAt, PrivateMessageProtocol.msgAt]
    have hi : (⟨m' + 1 - 1, by omega⟩ : Fin k) = ⟨m', Nat.lt_of_succ_lt hm'⟩ :=
      Fin.ext (by simp)
    split_ifs with h'
    · exact (by rintro j rfl; rfl :
        ∀ (j : Fin k) (hj : j = ⟨m', Nat.lt_of_succ_lt hm'⟩),
          P.stepSend m' hm' (x ⟨m' + 1, hm'⟩) (hj ▸ r j) (hj ▸ P.msgAt x r j) =
            P.stepSend m' hm' (x ⟨m' + 1, hm'⟩) (r ⟨m', Nat.lt_of_succ_lt hm'⟩)
              (P.msgAt x r ⟨m', Nat.lt_of_succ_lt hm'⟩)) _ h'
    · exact absurd hi h'

private theorem PrivateMessageProtocol.eval_toBlackboardAux {k : ℕ}
    {X : Fin k → Type u} {Rev : Fin k → Type v} (P : PrivateMessageProtocol k X Rev)
    (x : ∀ i, X i) (r : ∀ i, Rev i) :
    ∀ (d : ℕ) (hd : d ≤ k)
      (prev : Option (Σ (i : Fin k), Rev i × (Fin (P.msgLen i) → Bool))),
      (∀ (hlt : d < k), prev = some ⟨⟨k - d - 1, by omega⟩,
        r ⟨k - d - 1, by omega⟩, P.msgAt x r ⟨k - d - 1, by omega⟩⟩) →
      (P.toBlackboardAux d hd prev).eval
        (fun j => x ⟨k - d + j.1, by omega⟩) (fun j => r ⟨k - d + j.1, by omega⟩) = P.eval x r
  | 0, _, prev, hprev => by
    simp only [PrivateMessageProtocol.toBlackboardAux, BlackboardProtocol.eval_finish,
      PrivateMessageProtocol.eval]
    split_ifs with hk
    · rw [hprev hk]; simp only [Nat.sub_zero]; rfl
    · rfl
  | d + 1, hd, prev, hprev => by
    simp only [PrivateMessageProtocol.toBlackboardAux, BlackboardProtocol.eval_round,
      MsgTree.run_sendBits]
    have hlt : k - (d + 1) < k := by omega
    rw [blackboard_eval_cast
      (by funext j; congr 1; exact Fin.ext (by simp only [Fin.val_succ]; omega))
      (by funext j; congr 1; exact Fin.ext (by simp only [Fin.val_succ]; omega))
      _ (fun j => x ⟨k - d + j.1, by omega⟩) (fun j => r ⟨k - d + j.1, by omega⟩) _ _
      (fun j => by congr 1; exact Fin.ext (by simp only [Fin.val_succ]; omega))
      (fun j => by congr 1; exact Fin.ext (by simp only [Fin.val_succ]; omega))]
    refine P.eval_toBlackboardAux x r d (by omega) _ fun _ => ?_
    congr 1
    refine sigma_prev_eq P x r _ _ (Fin.ext (by simp; omega)) _ _ (by congr 1) ?_
    change HEq (P.sendAt (k - (d + 1)) hlt prev (x ⟨k - (d + 1), hlt⟩))
      (P.msgAt x r ⟨k - d - 1, by omega⟩)
    rw [P.sendAt_eq_msgAt x r (k - (d + 1)) hlt prev fun _ => hprev (by omega)]
    congr 1

/-- **Simulation correctness (`eval`)** for `PrivateMessageProtocol.toBlackboard`
(`def:informal-chain`): the embedded blackboard protocol computes the same bit as `P`. -/
theorem PrivateMessageProtocol.eval_toBlackboard {k : ℕ}
    {X : Fin k → Type u} {Rev : Fin k → Type v} (P : PrivateMessageProtocol k X Rev)
    (x : ∀ i, X i) (r : ∀ i, Rev i) : P.toBlackboard.eval x r = P.eval x r := by
  unfold PrivateMessageProtocol.toBlackboard
  rw [blackboard_eval_cast (by funext j; congr 1; exact Fin.ext (by simp))
    (by funext j; congr 1; exact Fin.ext (by simp)) (P.toBlackboardAux k le_rfl none)
    (fun j => x ⟨k - k + j.1, by omega⟩) (fun j => r ⟨k - k + j.1, by omega⟩) x r
    (fun j => by congr 1; exact Fin.ext (by simp))
    (fun j => by congr 1; exact Fin.ext (by simp))]
  exact P.eval_toBlackboardAux x r k le_rfl none (fun hlt => absurd hlt (lt_irrefl k))

private theorem PrivateMessageProtocol.commAt_toBlackboardAux {k : ℕ}
    {X : Fin k → Type u} {Rev : Fin k → Type v} (P : PrivateMessageProtocol k X Rev) :
    ∀ (d : ℕ) (hd : d ≤ k) (prev : Option (Σ (i : Fin k), Rev i × (Fin (P.msgLen i) → Bool)))
      (x : ∀ j : Fin d, X ⟨k - d + j.1, by omega⟩)
      (r : ∀ j : Fin d, Rev ⟨k - d + j.1, by omega⟩),
      (P.toBlackboardAux d hd prev).commAt x r = ∑ j : Fin d, P.msgLen ⟨k - d + j.1, by omega⟩
  | 0, _, _, _, _ => by
    simp [PrivateMessageProtocol.toBlackboardAux, BlackboardProtocol.commAt_finish]
  | d + 1, hd, prev, x, r => by
    simp only [PrivateMessageProtocol.toBlackboardAux, BlackboardProtocol.commAt_round,
      MsgTree.transcript_length_sendBits, MsgTree.run_sendBits]
    rw [blackboard_commAt_cast, P.commAt_toBlackboardAux d (by omega), Fin.sum_univ_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; exact Fin.ext (by simp only [Fin.val_succ]; omega)

/-- **Communication cost equality (`commAt`)** for `PrivateMessageProtocol.toBlackboard`. -/
theorem PrivateMessageProtocol.commAt_toBlackboard {k : ℕ}
    {X : Fin k → Type u} {Rev : Fin k → Type v} (P : PrivateMessageProtocol k X Rev)
    (x : ∀ i, X i) (r : ∀ i, Rev i) : P.toBlackboard.commAt x r = P.totalComm := by
  unfold PrivateMessageProtocol.toBlackboard PrivateMessageProtocol.totalComm
  rw [blackboard_commAt_cast, P.commAt_toBlackboardAux k le_rfl none]
  refine Finset.sum_congr rfl fun j _ => ?_; congr 1; exact Fin.ext (by simp)

/-- **Worst-case cost bound** for `PrivateMessageProtocol.toBlackboard`. -/
theorem PrivateMessageProtocol.worstCaseCost_toBlackboard_le {k : ℕ}
    {X : Fin k → Type u} {Rev : Fin k → Type v} [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (P : PrivateMessageProtocol k X Rev) : P.toBlackboard.worstCaseCost ≤ P.totalComm :=
  (BlackboardProtocol.worstCaseCost_le_iff _ _).mpr fun x r => (P.commAt_toBlackboard x r).le

/-- **Exact worst-case cost** for `PrivateMessageProtocol.toBlackboard` on nonempty inputs. -/
theorem PrivateMessageProtocol.worstCaseCost_toBlackboard {k : ℕ}
    {X : Fin k → Type u} {Rev : Fin k → Type v} [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (Rev i)] (P : PrivateMessageProtocol k X Rev) :
    P.toBlackboard.worstCaseCost = P.totalComm := by
  apply le_antisymm P.worstCaseCost_toBlackboard_le
  have x : ∀ i, X i := fun i => Classical.arbitrary (X i)
  have r : ∀ i, Rev i := fun i => Classical.arbitrary (Rev i)
  simpa only [P.commAt_toBlackboard x r] using P.toBlackboard.commAt_le_worstCaseCost x r

/-! ### `chain_{n,k}` (`def:chain`), Conjecture 1.2, and `aug-chain_{n,k}` (`def:aug-chain`) -/

/-- Input to the `chain_{n,k}` communication problem (`def:chain`, `lb.tex:18-32`):
`k` binary strings `X_i : Fin n → Bool` (held by players `1, ..., k`) and `k` indices
`σ_i : Fin n` (revealed after player `i` speaks, held by player `i + 1`). -/
abbrev ChainInput (n k : ℕ) : Type :=
  (Fin k → (Fin n → Bool)) × (Fin k → Fin n)

/-- Promise set of valid `chain_{n,k}` inputs: there exists a bit `z : Bool` such that
`X_i(σ_i) = z` for all `i : Fin k` (`lb.tex:25-29`). -/
def ChainPromise (n k : ℕ) : Set (ChainInput n k) :=
  { p | ∃ z : Bool, ∀ i : Fin k, p.1 i (p.2 i) = z }

theorem mem_chainPromise_iff {n k : ℕ} {p : ChainInput n k} :
    p ∈ ChainPromise n k ↔ ∃ z : Bool, ∀ i : Fin k, p.1 i (p.2 i) = z := by rfl

/-- Target relation of `chain_{n,k}`: output `b` agrees with `X_i(σ_i)` for every `i : Fin k`. -/
def ChainRel (n k : ℕ) (p : ChainInput n k) (b : Bool) : Prop :=
  ∀ i : Fin k, p.1 i (p.2 i) = b

theorem chainRel_iff {n k : ℕ} {p : ChainInput n k} {b : Bool} :
    ChainRel n k p b ↔ ∀ i : Fin k, p.1 i (p.2 i) = b := by rfl

/-- Randomized communication complexity of `chain_{n,k}` with error probability `δ`
(success probability at least `1 - δ`) in the blackboard model (`def:chain`, `def:rand-cc`). -/
noncomputable def chainRandCC (n k : ℕ) (δ : ℝ) : ℕ∞ :=
  randCommComplexity (X := fun _ : Fin k => Fin n → Bool) (Rev := fun _ : Fin k => Fin n)
    δ (ChainRel n k) (ChainPromise n k)

theorem chainRandCC_eq (n k : ℕ) (δ : ℝ) :
    chainRandCC n k δ =
      (blackboardRandomizedCost k (fun _ => Fin n → Bool) (fun _ => Fin n)).ecomplexity
        δ (ChainRel n k) (ChainPromise n k) := by rfl

/-- **Conjecture 1.2** (`conj:open`, `intro.tex:35-37`, Cormode–Dark–Konrad 2019):
any protocol solving `chain_{n,k}` with success probability at least `2 / 3` requires `Ω(n)` bits
of communication. -/
def cormodeDarkKonradConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    ∀ μ : PMF (BlackboardProtocol k (fun _ => Fin n → Bool) (fun _ => Fin n)),
      (blackboardRandomizedCost k (fun _ => Fin n → Bool) (fun _ => Fin n)).Solves μ (1 / 3)
        (ChainRel n k) (ChainPromise n k) →
      ∀ s : ℕ, maxCost
        (blackboardRandomizedCost k (fun _ => Fin n → Bool) (fun _ => Fin n)).cost μ ≤ s →
        c * (n : ℝ) ≤ (s : ℝ)

/-- Free revelation in `aug-chain_{n,k}` (`def:aug-chain`, `augchain.tex:10-24`): after player `i`
speaks, both the index `σ_i : Fin n` and the prefix string `X_i(< σ_i) : Fin σ_i.1 → Bool` are
revealed to the blackboard at no cost. -/
abbrev AugRev (n : ℕ) : Type :=
  Σ σ : Fin n, Fin σ.1 → Bool

/-- Prefix string `X(< σ) : Fin σ.1 → Bool` of bits strictly preceding position `σ` in `X`. -/
def stringPrefix {n : ℕ} (X : Fin n → Bool) (σ : Fin n) : Fin σ.1 → Bool :=
  fun j => X ⟨j.1, j.2.trans σ.2⟩

@[simp] theorem stringPrefix_apply {n : ℕ} (X : Fin n → Bool) (σ : Fin n) (j : Fin σ.1) :
    stringPrefix X σ j = X ⟨j.1, j.2.trans σ.2⟩ := by rfl

/-- Pair `(σ, X(< σ))` revealed on the blackboard in `aug-chain_{n,k}`. -/
def augReveal {n : ℕ} (X : Fin n → Bool) (σ : Fin n) : AugRev n :=
  ⟨σ, stringPrefix X σ⟩

@[simp] theorem augReveal_fst {n : ℕ} (X : Fin n → Bool) (σ : Fin n) :
    (augReveal X σ).1 = σ := by rfl

theorem augReveal_eq {n : ℕ} (X : Fin n → Bool) (σ : Fin n) :
    augReveal X σ = ⟨σ, stringPrefix X σ⟩ := by rfl

/-- Input space for `aug-chain_{n,k}`: strings `X_i` and revelations `r_i = (σ_i, pref_i)`. -/
abbrev AugChainInput (n k : ℕ) : Type :=
  (Fin k → (Fin n → Bool)) × (Fin k → AugRev n)

/-- Promise set of valid `aug-chain_{n,k}` inputs (`def:aug-chain`): each revelation matches
`X_i(< σ_i)`, and all `X_i(σ_i)` equal a common bit `z`. -/
def AugChainPromise (n k : ℕ) : Set (AugChainInput n k) :=
  { p | (∀ i : Fin k, p.2 i = augReveal (p.1 i) (p.2 i).1) ∧
      ∃ z : Bool, ∀ i : Fin k, p.1 i (p.2 i).1 = z }

theorem mem_augChainPromise_iff {n k : ℕ} {p : AugChainInput n k} :
    p ∈ AugChainPromise n k ↔
      (∀ i : Fin k, p.2 i = augReveal (p.1 i) (p.2 i).1) ∧
        ∃ z : Bool, ∀ i : Fin k, p.1 i (p.2 i).1 = z := by rfl

/-- Target relation for `aug-chain_{n,k}`: output equals the common bit `X_i(σ_i)`. -/
def AugChainRel (n k : ℕ) (p : AugChainInput n k) (b : Bool) : Prop :=
  ∀ i : Fin k, p.1 i (p.2 i).1 = b

theorem augChainRel_iff {n k : ℕ} {p : AugChainInput n k} {b : Bool} :
    AugChainRel n k p b ↔ ∀ i : Fin k, p.1 i (p.2 i).1 = b := by rfl

/-- Randomized communication complexity of `aug-chain_{n,k}` with error probability `δ`
(`def:aug-chain`, `def:rand-cc`). -/
noncomputable def augChainRandCC (n k : ℕ) (δ : ℝ) : ℕ∞ :=
  randCommComplexity (X := fun _ : Fin k => Fin n → Bool) (Rev := fun _ : Fin k => AugRev n)
    δ (AugChainRel n k) (AugChainPromise n k)

theorem augChainRandCC_eq (n k : ℕ) (δ : ℝ) :
    augChainRandCC n k δ =
      (blackboardRandomizedCost k (fun _ => Fin n → Bool) (fun _ => AugRev n)).ecomplexity
        δ (AugChainRel n k) (AugChainPromise n k) := by rfl

/-- Every `chain_{n,k}` protocol is also an `aug-chain_{n,k}` protocol (ignoring the revealed
prefixes `X_i(< σ_i)`), so `augChainRandCC ≤ chainRandCC`. -/
theorem augChainRandCC_le_chainRandCC (n k : ℕ) (δ : ℝ) :
    augChainRandCC n k δ ≤ chainRandCC n k δ := by
  have hrel : AugChainRel n k = fun p b => ChainRel n k (p.1, fun i => (p.2 i).1) b := rfl
  unfold augChainRandCC chainRandCC randCommComplexity
  rw [hrel]
  exact RandomizedCost.ecomplexity_comap_le
    (φ := fun π => π.comap (fun _ x => x) (fun _ r => r.1))
    (g := fun p : AugChainInput n k => (p.1, fun i => (p.2 i).1))
    (fun π p => BlackboardProtocol.eval_comap _ _ π p.1 p.2)
    (fun π => by
      rw [blackboardRandomizedCost, blackboardRandomizedCost]
      dsimp only
      rw [BlackboardProtocol.worstCaseCost_le_iff]
      intro x r
      rw [BlackboardProtocol.commAt_comap]
      exact π.commAt_le_worstCaseCost x (fun i => (r i).1))
    (fun p hp => hp.2)

end Papers.arxiv_2404_07026
