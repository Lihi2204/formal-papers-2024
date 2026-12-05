module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyla Biabani, Ami Paz, "$k$-Center
   Clustering in Distributed Models", arXiv:2407.18031v1, https://arxiv.org/abs/2407.18031v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KCenter.Gonzalez
public import Papers.arxiv_2407_18031.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: A $2$-Approximation in the `CONGEST` Model (`arXiv:2407.18031`)

Formalization of Section 4 (`sec:congest`) of Leyla Biabani and Ami Paz, *"$k$-Center Clustering
in Distributed Models"* (`arXiv:2407.18031`):

* **Lemma 2 (`lem:greedy:2approx`, Gonzalez 1985, `main.tex:473–476`)**: Any farthest-first greedy
  selection of `k` centers on a finite connected graph (or general symmetric metric satisfying the
  triangle inequality) yields a `2`-approximate `k`-center solution, proved directly via
  `Cslib.Algorithms.Lean.KCenter.IsFarthestFirst.centerDist_le_two_mul`.
* **Algorithm 2 (`alg:congest`) and Theorem 2 (`thm:congest:alg`, `main.tex:434–488`)**: A
  self-terminating deterministic `B`-bit `CongestProtocol` (`congestApproxProtocol k M`) with
  message width `B = congestMsgWidth M = 3 + 4 * Nat.clog 2 (M + 2)` (`O(log n)` bits for unique
  IDs in `{1, ..., M}` with `M ≤ poly(n)`), requiring NO prior knowledge of the graph diameter `D`
  or vertex count `n`, that halts on every finite connected graph `G` in at most
  `4 * k * G.diam + 2` rounds (`O(k * D)`) and outputs a `2`-approximate `k`-center solution.

## Main definitions

* `Papers.«arxiv-2407.18031».congestMsgWidth`: explicit `O(log M)` bit-width per message.
* `Papers.«arxiv-2407.18031».CongestPhase`, `Papers.«arxiv-2407.18031».CongestAlgState`: local
  state of Algorithm 2.
* `Papers.«arxiv-2407.18031».congestApproxBroadcast`,
  `Papers.«arxiv-2407.18031».congestApproxProtocol`:
  deterministic `B`-bit broadcast `CONGEST` / `CongestProtocol` implementing Algorithm 2.

## Main results

* `Papers.«arxiv-2407.18031».lemma_greedy_two_approx_general`: Gonzalez 2-approximation for any
  farthest-first traversal on a symmetric distance with the triangle inequality.
* `Papers.«arxiv-2407.18031».lemma_greedy_two_approx`: Lemma 2 (`lem:greedy:2approx`,
  `main.tex:473–476`) for unweighted simple graphs.
* `Papers.«arxiv-2407.18031».theorem_congest_upper_bound`: Theorem 2 (`thm:congest:alg`,
  `main.tex:483–488`), proving `2`-approximation in at most `4 * k * G.diam + 2` rounds
  (`≤ 6 * k * G.diam` whenever `G.diam ≥ 1`) using `congestMsgWidth M = O(log M)` bits per edge
  per round.

## References

* T. F. Gonzalez, *Clustering to minimize the maximum intercluster distance*, Theoretical Computer
  Science 38 (1985), 293–306.
* L. Biabani and A. Paz, *$k$-Center Clustering in Distributed Models*, `arXiv:2407.18031`, 2024.
-/

public section

namespace Papers.arxiv_2407_18031

open Cslib Cslib.Algorithms.Lean.KCenter Cslib.Distributed.LocalGraph

/-! ### Part 1: Lemma 2 (Gonzalez 2-approximation) -/

section GreedyTwoApprox

/-- **Lemma 2 (general metric form, Gonzalez 1985)**: On any finite nonempty space `V` with a
symmetric distance `d : V → V → ℝ` satisfying the triangle inequality, any farthest-first
traversal `L` of length `k ≥ 1` over a list `P` containing all vertices gives a `2`-approximate
`k`-center solution. -/
theorem lemma_greedy_two_approx_general {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {d : V → V → ℝ} (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) {P L : List V} (hP : ∀ v, v ∈ P)
    {k : ℕ} (hk : 1 ≤ k) (hL : IsFarthestFirst d P L) (hlen : L.length = k) :
    IsKCenterSolution d k 1 2 L.toFinset := by
  have hcard : (L.toFinset.card : ℝ) ≤ 1 * (k : ℝ) := by
    rw [one_mul]
    exact_mod_cast (List.toFinset_card_le L).trans hlen.le
  have hne : L.toFinset.Nonempty := by
    have hLne : L ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L hLne
    exact ⟨x, List.mem_toFinset.mpr hx⟩
  refine isKCenterSolution_of_radius_le hcard hne fun rOpt hrOpt => ?_
  obtain ⟨C, hCcard, hCrad⟩ := exists_radius_eq_optRadius d k
  rw [hrOpt] at hCrad
  have hCcov : ∀ v ∈ P, ∃ c ∈ C, d v c ≤ rOpt := fun v _ =>
    centerDist_le_coe_iff.mp ((centerDist_le_radius v).trans hCrad.le)
  refine radius_le_iff.mpr fun v => ?_
  exact hL.centerDist_le_two_mul hsymm htri (hCcard.trans hlen.ge) hCcov (hP v)

/-- **Lemma 2 (`lem:greedy:2approx`, `main.tex:473–476`)**: Let `G` be a finite connected graph
and `k ≥ 1`. If `v : Fin k → V` starts at an arbitrary vertex `v 0` and each subsequent vertex
`v i` maximizes the graph distance to `{v 0, ..., v (i - 1)}`, then `{v 0, ..., v (k - 1)}` is a
`2`-approximate `k`-center solution for `G`. -/
theorem lemma_greedy_two_approx {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) {k : ℕ} (hk : 1 ≤ k) (v : Fin k → V)
    (hstep : ∀ i : Fin k, 0 < i.val →
      ∀ u : V,
        centerDist G.dist ((List.ofFn v).take i.val).toFinset u ≤
          centerDist G.dist ((List.ofFn v).take i.val).toFinset (v i)) :
    IsKCenterSolution (graphDistReal G) k 1 2 (List.ofFn v).toFinset := by
  let P : List V := Finset.univ.toList
  have hP : ∀ u : V, u ∈ P := fun u => Finset.mem_toList.mpr (Finset.mem_univ u)
  have hff : ∀ m : ℕ, m ≤ k → IsFarthestFirst (graphDistReal G) P ((List.ofFn v).take m) := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.take_zero]
      exact .nil
    | succ m ih =>
      have hm_lt : m < k := by omega
      have htake : (List.ofFn v).take (m + 1) = (List.ofFn v).take m ++ [v ⟨m, hm_lt⟩] := by
        rw [List.take_add_one, List.getElem?_ofFn]
        simp [hm_lt]
      rw [htake]
      refine (ih (by omega)).snoc (hP (v ⟨m, hm_lt⟩)) fun y _ => ?_
      cases m with
      | zero =>
        simp [centerDist]
      | succ m' =>
        have hle := hstep ⟨m' + 1, hm_lt⟩ (Nat.succ_pos m') y
        rw [centerDist_graphDistReal, centerDist_graphDistReal]
        cases h1 : centerDist G.dist ((List.ofFn v).take (m' + 1)).toFinset y with
        | top =>
          rw [h1] at hle
          have h2 : centerDist G.dist ((List.ofFn v).take (m' + 1)).toFinset
              (v ⟨m' + 1, hm_lt⟩) = ⊤ := top_unique hle
          simp [h2]
        | coe a =>
          cases h2 : centerDist G.dist ((List.ofFn v).take (m' + 1)).toFinset
              (v ⟨m' + 1, hm_lt⟩) with
          | top => simp
          | coe b =>
            rw [h1, h2, WithTop.coe_le_coe] at hle
            simp only [WithTop.map_coe, WithTop.coe_le_coe]
            exact_mod_cast hle
  have hfull : (List.ofFn v).take k = List.ofFn v :=
    List.take_of_length_le (by simp)
  exact lemma_greedy_two_approx_general (graphDistReal_comm G) (graphDistReal_triangle G hconn)
    hP hk (hfull ▸ hff k le_rfl) (List.length_ofFn)

end GreedyTwoApprox

/-! ### Part 2: `O(log M)`-bit message codec and Algorithm 2 (`alg:congest`) -/

section CongestCodec

/-- Bit-width for one bounded integer field in `[0, M + 1]`. -/
@[expose] def congestWordBits (M : ℕ) : ℕ :=
  Nat.clog 2 (M + 2)

/-- Message bit-width `B(M) = 3 + 4 * ⌈log₂(M + 2)⌉` of Algorithm 2 (`O(log M)`, hence `O(log n)`
for IDs in `{1, ..., poly(n)}`). -/
@[expose] def congestMsgWidth (M : ℕ) : ℕ :=
  2 + (1 + (congestWordBits M + (congestWordBits M + (congestWordBits M + congestWordBits M))))

theorem congestMsgWidth_eq (M : ℕ) : congestMsgWidth M = 3 + 4 * Nat.clog 2 (M + 2) := by
  simp only [congestMsgWidth, congestWordBits]
  omega

theorem lt_two_pow_wordBits {M x : ℕ} (hx : x ≤ M + 1) :
    x < 2 ^ congestWordBits M := by
  have hle : M + 2 ≤ 2 ^ Nat.clog 2 (M + 2) := Nat.le_pow_clog (by omega) (M + 2)
  dsimp [congestWordBits]
  omega

/-- Encode a natural number `x` modulo `2 ^ w` as a `w`-bit string. -/
@[expose] def encodeWord (w x : ℕ) : BitString w :=
  (BitString.equivFin w).symm ⟨x % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩

/-- Decode a `w`-bit string back into a natural number in `{0, ..., 2 ^ w - 1}`. -/
@[expose] def decodeWord (w : ℕ) (b : BitString w) : ℕ :=
  (BitString.equivFin w b).val

theorem decodeWord_encodeWord {w x : ℕ} (hx : x < 2 ^ w) :
    decodeWord w (encodeWord w x) = x := by
  simp only [decodeWord, encodeWord, Equiv.apply_symm_apply, Nat.mod_eq_of_lt hx]

/-- Decoded structured message sent by a node in Algorithm 2 (`alg:congest`). -/
structure CongestMsg where
  /-- Mode tag: `0` = Phase 1 BFS, `1` = Sync, `2` = Phase 2 BFS, `3` = Phase 2 Argmax. -/
  tag : ℕ
  /-- Boolean flag (`done` in Phase 1). -/
  flag : Bool
  /-- Field 1 (`senderId` / `knownD'` / `myDist` / `bestDist`). -/
  f1 : ℕ
  /-- Field 2 (`root` / `countdown` / `0` / `bestId`). -/
  f2 : ℕ
  /-- Field 3 (`parent` / `0` / `0` / `0`). -/
  f3 : ℕ
  /-- Field 4 (`subMaxDepth` / `0` / `0` / `0`). -/
  f4 : ℕ
  deriving DecidableEq

/-- Encode a `CongestMsg` into a `BitString (congestMsgWidth M)`. -/
@[expose] def encodeCongestMsg (M : ℕ) (m : CongestMsg) : BitString (congestMsgWidth M) :=
  let w := congestWordBits M
  Fin.append (encodeWord 2 m.tag)
    (Fin.append (fun _ : Fin 1 => m.flag)
      (Fin.append (encodeWord w m.f1)
        (Fin.append (encodeWord w m.f2)
          (Fin.append (encodeWord w m.f3) (encodeWord w m.f4)))))

/-- Decode a `BitString (congestMsgWidth M)` back into a `CongestMsg`. -/
@[expose] def decodeCongestMsg (M : ℕ) (bits : BitString (congestMsgWidth M)) : CongestMsg :=
  let w := congestWordBits M
  let tag := decodeWord 2 (BitString.fstBits bits)
  let r1 := BitString.sndBits bits
  let flag := BitString.fstBits r1 ⟨0, Nat.zero_lt_one⟩
  let r2 := BitString.sndBits r1
  let f1 := decodeWord w (BitString.fstBits r2)
  let r3 := BitString.sndBits r2
  let f2 := decodeWord w (BitString.fstBits r3)
  let r4 := BitString.sndBits r3
  let f3 := decodeWord w (BitString.fstBits r4)
  let f4 := decodeWord w (BitString.sndBits r4)
  ⟨tag, flag, f1, f2, f3, f4⟩

theorem decodeCongestMsg_encode {M : ℕ} {m : CongestMsg}
    (htag : m.tag < 4) (h1 : m.f1 ≤ M + 1) (h2 : m.f2 ≤ M + 1)
    (h3 : m.f3 ≤ M + 1) (h4 : m.f4 ≤ M + 1) :
    decodeCongestMsg M (encodeCongestMsg M m) = m := by
  cases m with
  | mk tag flag f1 f2 f3 f4 =>
    simp only [decodeCongestMsg, encodeCongestMsg, BitString.fstBits_append,
      BitString.sndBits_append]
    rw [decodeWord_encodeWord (show tag < 2 ^ 2 by omega),
      decodeWord_encodeWord (lt_two_pow_wordBits h1),
      decodeWord_encodeWord (lt_two_pow_wordBits h2),
      decodeWord_encodeWord (lt_two_pow_wordBits h3),
      decodeWord_encodeWord (lt_two_pow_wordBits h4)]

end CongestCodec

/-! ### Part 3: Algorithm 2 state machine and self-terminating `CONGEST` protocol -/

section CongestAlgorithm

/-- Execution phase of a node running Algorithm 2 (`alg:congest`). -/
inductive CongestPhase where
  /-- Phase 1: simultaneous min-ID BFS and bottom-up convergecast of `D' = ecc(v_min)`. -/
  | bfs
  /-- Phase 1→2 synchronization countdown broadcasting `(D', countdown)` from `v_min`. -/
  | sync
  /-- Phase 2A: multi-source BFS distance relaxation from the current center set `S`. -/
  | phase2Bfs (iter rem : ℕ)
  /-- Phase 2B: global `(maxDist, minId)` flooding to elect the next center `v*`. -/
  | phase2Max (iter rem : ℕ)
  /-- Algorithm has terminated; `inS` is frozen permanently. -/
  | halted
  deriving DecidableEq

/-- Local state of a node executing Algorithm 2 (`alg:congest`). -/
@[ext] structure CongestAlgState where
  /-- Node's own unique identifier. -/
  myId : ℕ
  /-- Current protocol phase. -/
  phase : CongestPhase
  /-- Minimum root ID seen so far in Phase 1. -/
  root : ℕ
  /-- Parent ID in `root`'s BFS tree (`myId` at the root). -/
  parent : ℕ
  /-- Depth in `root`'s BFS tree. -/
  depth : ℕ
  /-- Rounds elapsed since adopting `root` (`0` on adoption round). -/
  age : ℕ
  /-- Convergecast completion flag for `root`'s subtree. -/
  done : Bool
  /-- Maximum depth in `root`'s subtree reported so far. -/
  subMaxDepth : ℕ
  /-- Learned eccentricity `D' = ecc(v_min)`. -/
  knownD' : ℕ
  /-- Synchronization countdown rounds remaining until Phase 2 begins. -/
  countdown : ℕ
  /-- Whether this node belongs to the center set `S`. -/
  inS : Bool
  /-- Current upper bound on distance to `S` (sentinel `M` when unreached). -/
  myDist : ℕ
  /-- Best `(distance, id)` pair seen in the current Phase 2B flooding round. -/
  bestDist : ℕ
  /-- Vertex ID achieving `bestDist`. -/
  bestId : ℕ
  deriving DecidableEq

/-- Lexicographic comparison `(d₁, id₁)` strictly better than `(d₂, id₂)` for choosing the
furthest vertex breaking ties by minimum ID (`main.tex:441, 464`). -/
@[expose] def betterPair (d₁ id₁ d₂ id₂ : ℕ) : Bool :=
  decide (d₂ < d₁ ∨ (d₁ = d₂ ∧ id₁ < id₂))

/-- Commutative, associative merge returning the strictly better `(distance, id)` pair. -/
@[expose] def mergeBestPair (p₁ p₂ : ℕ × ℕ) : ℕ × ℕ :=
  if betterPair p₂.1 p₂.2 p₁.1 p₁.2 then p₂ else p₁

theorem mergeBestPair_comm (a b : ℕ × ℕ) :
    mergeBestPair a b = mergeBestPair b a := by
  rcases a with ⟨d₁, i₁⟩
  rcases b with ⟨d₂, i₂⟩
  simp only [mergeBestPair, betterPair, decide_eq_true_eq]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · rfl
  · ext <;> omega

theorem mergeBestPair_assoc (a b c : ℕ × ℕ) :
    mergeBestPair (mergeBestPair a b) c = mergeBestPair a (mergeBestPair b c) := by
  rcases a with ⟨d₁, i₁⟩
  rcases b with ⟨d₂, i₂⟩
  rcases c with ⟨d₃, i₃⟩
  simp only [mergeBestPair, betterPair, decide_eq_true_eq]
  split_ifs <;> first | rfl | (ext <;> omega)

theorem mergeBestPair_idem (a : ℕ × ℕ) : mergeBestPair a a = a := by
  simp [mergeBestPair, betterPair]

/-- Fold `mergeBestPair` over a multiset of `(distance, id)` pairs starting from `init`. -/
@[expose] def foldBest (init : ℕ × ℕ) (ms : Multiset (ℕ × ℕ)) : ℕ × ℕ :=
  @Multiset.fold _ mergeBestPair ⟨mergeBestPair_comm⟩ ⟨mergeBestPair_assoc⟩ init ms

/-- Total preorder on `(distance, id)` pairs preferring larger distance and then smaller ID. -/
@[expose] def bestLe (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ q.2 ≤ p.2)

theorem bestLe_refl (p : ℕ × ℕ) : bestLe p p :=
  Or.inr ⟨rfl, le_rfl⟩

theorem bestLe_trans {p q r : ℕ × ℕ} (h1 : bestLe p q) (h2 : bestLe q r) :
    bestLe p r := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2a ▸ h1)
  · exact Or.inl (h1a.symm ▸ h2)
  · exact Or.inr ⟨h1a.trans h2a, h2b.trans h1b⟩

theorem bestLe_antisymm {p q : ℕ × ℕ} (h1 : bestLe p q) (h2 : bestLe q p) : p = q := by
  rcases p with ⟨d₁, i₁⟩
  rcases q with ⟨d₂, i₂⟩
  simp only [bestLe] at h1 h2
  ext <;> omega

theorem bestLe_merge_left (a b : ℕ × ℕ) : bestLe a (mergeBestPair a b) := by
  rcases a with ⟨d₁, i₁⟩
  rcases b with ⟨d₂, i₂⟩
  simp only [mergeBestPair, betterPair, decide_eq_true_eq, bestLe]
  split_ifs with h
  · rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2.le⟩
  · exact Or.inr ⟨rfl, le_rfl⟩

theorem bestLe_merge_right (a b : ℕ × ℕ) : bestLe b (mergeBestPair a b) := by
  rw [mergeBestPair_comm]
  exact bestLe_merge_left b a

theorem merge_bestLe {a b c : ℕ × ℕ} (ha : bestLe a c) (hb : bestLe b c) :
    bestLe (mergeBestPair a b) c := by
  simp only [mergeBestPair]
  split_ifs <;> assumption

theorem merge_mem (a b : ℕ × ℕ) :
    mergeBestPair a b = a ∨ mergeBestPair a b = b := by
  simp only [mergeBestPair]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem foldBest_self_le (init : ℕ × ℕ) (ms : Multiset (ℕ × ℕ)) :
    bestLe init (foldBest init ms) := by
  induction ms using Multiset.induction_on with
  | empty => exact bestLe_refl init
  | cons a s ih =>
    simp only [foldBest, Multiset.fold_cons_left]
    exact bestLe_trans ih (bestLe_merge_right a _)

theorem foldBest_mem_le (init : ℕ × ℕ) (ms : Multiset (ℕ × ℕ)) {x : ℕ × ℕ}
    (hx : x ∈ ms) : bestLe x (foldBest init ms) := by
  induction ms using Multiset.induction_on with
  | empty => simp at hx
  | cons a s ih =>
    simp only [foldBest, Multiset.fold_cons_left]
    rcases Multiset.mem_cons.mp hx with rfl | hs
    · exact bestLe_merge_left x _
    · exact bestLe_trans (ih hs) (bestLe_merge_right a _)

theorem foldBest_le_of_forall {init c : ℕ × ℕ} {ms : Multiset (ℕ × ℕ)}
    (hinit : bestLe init c) (hms : ∀ x ∈ ms, bestLe x c) :
    bestLe (foldBest init ms) c := by
  induction ms using Multiset.induction_on with
  | empty => exact hinit
  | cons a s ih =>
    simp only [foldBest, Multiset.fold_cons_left]
    exact merge_bestLe (hms a (Multiset.mem_cons_self a s))
      (ih fun x hx => hms x (Multiset.mem_cons_of_mem hx))

theorem foldBest_mem_or_eq (init : ℕ × ℕ) (ms : Multiset (ℕ × ℕ)) :
    foldBest init ms = init ∨ foldBest init ms ∈ ms := by
  induction ms using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a s ih =>
    simp only [foldBest, Multiset.fold_cons_left]
    change mergeBestPair a (foldBest init s) = init ∨
      mergeBestPair a (foldBest init s) ∈ a ::ₘ s
    rcases merge_mem a (foldBest init s) with h | h
    · rw [h]; exact Or.inr (Multiset.mem_cons_self a s)
    · rw [h]
      rcases ih with h0 | hm
      · exact Or.inl h0
      · exact Or.inr (Multiset.mem_cons_of_mem hm)

/-- Fold `min` over a multiset of natural numbers starting from `init`. -/
@[expose] def foldMin (init : ℕ) (ms : Multiset ℕ) : ℕ :=
  ms.fold min init

theorem foldMin_le_init (init : ℕ) (ms : Multiset ℕ) : foldMin init ms ≤ init := by
  induction ms using Multiset.induction_on with
  | empty => exact le_rfl
  | cons a s ih =>
    simp only [foldMin, Multiset.fold_cons_left]
    exact (min_le_right _ _).trans ih

theorem foldMin_le_mem (init : ℕ) (ms : Multiset ℕ) {x : ℕ} (hx : x ∈ ms) :
    foldMin init ms ≤ x := by
  induction ms using Multiset.induction_on with
  | empty => simp at hx
  | cons a s ih =>
    simp only [foldMin, Multiset.fold_cons_left]
    rcases Multiset.mem_cons.mp hx with rfl | hs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hs)

theorem le_foldMin {init b : ℕ} {ms : Multiset ℕ} (hi : b ≤ init)
    (hms : ∀ x ∈ ms, b ≤ x) : b ≤ foldMin init ms := by
  induction ms using Multiset.induction_on with
  | empty => exact hi
  | cons a s ih =>
    simp only [foldMin, Multiset.fold_cons_left]
    exact le_min (hms a (Multiset.mem_cons_self a s))
      (ih fun x hx => hms x (Multiset.mem_cons_of_mem hx))

theorem foldMin_eq_init_or_mem (init : ℕ) (ms : Multiset ℕ) :
    foldMin init ms = init ∨ foldMin init ms ∈ ms := by
  induction ms using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a s ih =>
    simp only [foldMin, Multiset.fold_cons_left]
    change min a (foldMin init s) = init ∨ min a (foldMin init s) ∈ a ::ₘ s
    rcases min_choice a (foldMin init s) with h | h
    · rw [h]; exact Or.inr (Multiset.mem_cons_self a s)
    · rw [h]
      rcases ih with h0 | hm
      · exact Or.inl h0
      · exact Or.inr (Multiset.mem_cons_of_mem hm)

/-- Fold `max` over a multiset of natural numbers starting from `init`. -/
@[expose] def foldMax (init : ℕ) (ms : Multiset ℕ) : ℕ :=
  ms.fold max init

theorem foldMax_zero (init : ℕ) : foldMax init 0 = init := rfl

theorem init_le_foldMax (init : ℕ) (ms : Multiset ℕ) : init ≤ foldMax init ms := by
  induction ms using Multiset.induction_on with
  | empty => exact le_rfl
  | cons a s ih =>
    simp only [foldMax, Multiset.fold_cons_left]
    exact ih.trans (le_max_right _ _)

theorem mem_le_foldMax (init : ℕ) (ms : Multiset ℕ) {x : ℕ} (hx : x ∈ ms) :
    x ≤ foldMax init ms := by
  induction ms using Multiset.induction_on with
  | empty => simp at hx
  | cons a s ih =>
    simp only [foldMax, Multiset.fold_cons_left]
    rcases Multiset.mem_cons.mp hx with rfl | hs
    · exact le_max_left _ _
    · exact (ih hs).trans (le_max_right _ _)

theorem foldMax_le {init b : ℕ} {ms : Multiset ℕ} (hi : init ≤ b)
    (hms : ∀ x ∈ ms, x ≤ b) : foldMax init ms ≤ b := by
  induction ms using Multiset.induction_on with
  | empty => exact hi
  | cons a s ih =>
    simp only [foldMax, Multiset.fold_cons_left]
    exact max_le (hms a (Multiset.mem_cons_self a s))
      (ih fun x hx => hms x (Multiset.mem_cons_of_mem hx))

/-- Structured message broadcast by a node in state `s`. -/
@[expose] def congestSendMsg (s : CongestAlgState) : CongestMsg :=
  match s.phase with
  | .bfs => ⟨0, s.done, s.myId, s.root, s.parent, s.subMaxDepth⟩
  | .sync => ⟨1, false, s.knownD', s.countdown, 0, 0⟩
  | .phase2Bfs _ _ => ⟨2, false, s.myDist, 0, 0, 0⟩
  | .phase2Max _ _ => ⟨3, false, s.bestDist, s.bestId, 0, 0⟩
  | .halted => ⟨0, true, 0, 0, 0, 0⟩

theorem congestSendMsg_of_bfs {s : CongestAlgState} (h : s.phase = .bfs) :
    congestSendMsg s = ⟨0, s.done, s.myId, s.root, s.parent, s.subMaxDepth⟩ := by
  rw [congestSendMsg, h]

theorem congestSendMsg_of_sync {s : CongestAlgState} (h : s.phase = .sync) :
    congestSendMsg s = ⟨1, false, s.knownD', s.countdown, 0, 0⟩ := by
  rw [congestSendMsg, h]

theorem congestSendMsg_of_phase2Bfs {s : CongestAlgState} {iter rem : ℕ}
    (h : s.phase = .phase2Bfs iter rem) :
    congestSendMsg s = ⟨2, false, s.myDist, 0, 0, 0⟩ := by
  rw [congestSendMsg, h]

theorem congestSendMsg_of_phase2Max {s : CongestAlgState} {iter rem : ℕ}
    (h : s.phase = .phase2Max iter rem) :
    congestSendMsg s = ⟨3, false, s.bestDist, s.bestId, 0, 0⟩ := by
  rw [congestSendMsg, h]

theorem congestSendMsg_of_halted {s : CongestAlgState} (h : s.phase = .halted) :
    congestSendMsg s = ⟨0, true, 0, 0, 0, 0⟩ := by
  rw [congestSendMsg, h]

/-- Helper transitioning a node out of sync countdown `0` into Phase 2 (or `.halted` if `k ≤ 1`).
-/
@[expose] def enterPhase2 (k M d' : ℕ) (s : CongestAlgState) : CongestAlgState :=
  if 2 ≤ k then
    { s with
      phase := .phase2Bfs 0 (2 * d')
      knownD' := d'
      countdown := 0
      myDist := if s.inS then 0 else M }
  else
    { s with phase := .halted, knownD' := d', countdown := 0 }

theorem enterPhase2_of_two_le {k M d' : ℕ} (hk : 2 ≤ k) (s : CongestAlgState) :
    enterPhase2 k M d' s =
      { s with
        phase := .phase2Bfs 0 (2 * d')
        knownD' := d'
        countdown := 0
        myDist := if s.inS then 0 else M } := by
  simp [enterPhase2, hk]

theorem enterPhase2_of_lt_two {k M d' : ℕ} (hk : ¬ 2 ≤ k) (s : CongestAlgState) :
    enterPhase2 k M d' s =
      { s with phase := .halted, knownD' := d', countdown := 0 } := by
  simp [enterPhase2, hk]

/-- State transition function for Algorithm 2 (`alg:congest`). -/
@[expose] def congestRecv (k M r : ℕ) (s : CongestAlgState)
    (rawMsgs : Multiset (BitString (congestMsgWidth M))) : CongestAlgState :=
  let msgs := rawMsgs.map (decodeCongestMsg M)
  match s.phase with
  | .halted => s
  | .sync =>
    if s.countdown ≤ 1 then
      enterPhase2 k M s.knownD' s
    else
      { s with countdown := s.countdown - 1 }
  | .bfs =>
    let syncMsgs := msgs.filter fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)
    let maxCd := foldMax 0 (syncMsgs.map CongestMsg.f2)
    if 1 ≤ maxCd then
      let d' := foldMax 0 (syncMsgs.map CongestMsg.f1)
      if maxCd ≤ 1 then
        enterPhase2 k M d' s
      else
        { s with phase := .sync, knownD' := d', countdown := maxCd - 1 }
    else
      let bfsMsgs := msgs.filter fun m => decide (m.tag = 0)
      let minRoot := foldMin s.root (bfsMsgs.map CongestMsg.f2)
      if minRoot < s.root then
        let srcs := bfsMsgs.filter fun m => decide (m.f2 = minRoot)
        let newParent := foldMin M (srcs.map CongestMsg.f1)
        { s with
          root := minRoot
          parent := newParent
          depth := r + 1
          age := 0
          done := false
          subMaxDepth := r + 1 }
      else if s.done then
        { s with age := s.age + 1 }
      else
        let children := bfsMsgs.filter fun m => decide (m.f2 = s.root ∧ m.f3 = s.myId)
        let newSubMax := foldMax s.depth (children.map CongestMsg.f4)
        let allDone := (children.filter fun m => !m.flag) == 0
        if 1 ≤ s.age ∧ allDone then
          if s.root = s.myId then
            if newSubMax = 0 then
              { s with
                age := s.age + 1
                done := true
                subMaxDepth := 0
                inS := true
                phase := .halted }
            else
              { s with
                age := s.age + 1
                done := true
                subMaxDepth := newSubMax
                knownD' := newSubMax
                countdown := newSubMax
                inS := true
                phase := .sync }
          else
            { s with age := s.age + 1, done := true, subMaxDepth := newSubMax }
        else
          { s with age := s.age + 1, subMaxDepth := newSubMax }
  | .phase2Bfs iter rem =>
    let bfs2Msgs := msgs.filter fun m => decide (m.tag = 2)
    let newDist := foldMin s.myDist (bfs2Msgs.map fun m => min M (m.f1 + 1))
    if rem ≤ 1 then
      { s with
        phase := .phase2Max iter (2 * s.knownD')
        myDist := newDist
        bestDist := newDist
        bestId := s.myId }
    else
      { s with phase := .phase2Bfs iter (rem - 1), myDist := newDist }
  | .phase2Max iter rem =>
    let maxMsgs := msgs.filter fun m => decide (m.tag = 3)
    let best := foldBest (s.bestDist, s.bestId) (maxMsgs.map fun m => (m.f1, m.f2))
    if rem ≤ 1 then
      let newInS := s.inS || decide (s.myId = best.2)
      if iter + 2 < k then
        { s with
          phase := .phase2Bfs (iter + 1) (2 * s.knownD')
          inS := newInS
          myDist := if newInS then 0 else M
          bestDist := best.1
          bestId := best.2 }
      else
        { s with
          phase := .halted
          inS := newInS
          bestDist := best.1
          bestId := best.2 }
    else
      { s with phase := .phase2Max iter (rem - 1), bestDist := best.1, bestId := best.2 }

/-- Deterministic `B`-bit broadcast `CONGEST` protocol implementing Algorithm 2 (`alg:congest`)
for `k`-center clustering with unique node IDs in `{1, ..., M}`. -/
@[expose] def congestApproxBroadcast (k M : ℕ) :
    BroadcastProtocol ℕ CongestAlgState (BitString (congestMsgWidth M)) Bool where
  init id :=
    { myId := id
      phase := .bfs
      root := id
      parent := id
      depth := 0
      age := 0
      done := false
      subMaxDepth := 0
      knownD' := 0
      countdown := 0
      inS := false
      myDist := M
      bestDist := 0
      bestId := id }
  send _ s := encodeCongestMsg M (congestSendMsg s)
  recv := congestRecv k M
  output s := s.inS

/-- Deterministic `B`-bit `CongestProtocol` implementing Algorithm 2 (`alg:congest`), obtained by
lifting `congestApproxBroadcast` to arbitrary port numberings. -/
@[expose] def congestApproxProtocol (k M : ℕ) :
    CongestProtocol ℕ CongestAlgState (congestMsgWidth M) Bool :=
  (congestApproxBroadcast k M).toPortProtocol

theorem congestApproxProtocol_state {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (N : PortNumbering G) (k M : ℕ) (id : V → ℕ) (t : ℕ) (u : V) :
    (congestApproxProtocol k M).state N id t u = (congestApproxBroadcast k M).state G id t u :=
  BroadcastProtocol.toPortProtocol_state _ N id t u

theorem congestApproxProtocol_output (k M : ℕ) (s : CongestAlgState) :
    (congestApproxProtocol k M).output s = s.inS := rfl

theorem congestRecv_of_halted {k M r : ℕ} {s : CongestAlgState} (h : s.phase = .halted)
    (rawMsgs : Multiset (BitString (congestMsgWidth M))) :
    congestRecv k M r s rawMsgs = s := by
  unfold congestRecv; rw [h]

theorem congestRecv_of_sync {k M r : ℕ} {s : CongestAlgState} (h : s.phase = .sync)
    (rawMsgs : Multiset (BitString (congestMsgWidth M))) :
    congestRecv k M r s rawMsgs =
      if s.countdown ≤ 1 then enterPhase2 k M s.knownD' s
      else { s with countdown := s.countdown - 1 } := by
  unfold congestRecv; rw [h]

theorem congestRecv_of_bfs {k M r : ℕ} {s : CongestAlgState} (h : s.phase = .bfs)
    (rawMsgs : Multiset (BitString (congestMsgWidth M))) :
    congestRecv k M r s rawMsgs =
      let msgs := rawMsgs.map (decodeCongestMsg M)
      let syncMsgs := msgs.filter fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)
      let maxCd := foldMax 0 (syncMsgs.map CongestMsg.f2)
      if 1 ≤ maxCd then
        let d' := foldMax 0 (syncMsgs.map CongestMsg.f1)
        if maxCd ≤ 1 then
          enterPhase2 k M d' s
        else
          { s with phase := .sync, knownD' := d', countdown := maxCd - 1 }
      else
        let bfsMsgs := msgs.filter fun m => decide (m.tag = 0)
        let minRoot := foldMin s.root (bfsMsgs.map CongestMsg.f2)
        if minRoot < s.root then
          let srcs := bfsMsgs.filter fun m => decide (m.f2 = minRoot)
          let newParent := foldMin M (srcs.map CongestMsg.f1)
          { s with
            root := minRoot
            parent := newParent
            depth := r + 1
            age := 0
            done := false
            subMaxDepth := r + 1 }
        else if s.done then
          { s with age := s.age + 1 }
        else
          let children := bfsMsgs.filter fun m => decide (m.f2 = s.root ∧ m.f3 = s.myId)
          let newSubMax := foldMax s.depth (children.map CongestMsg.f4)
          let allDone := (children.filter fun m => !m.flag) == 0
          if 1 ≤ s.age ∧ allDone then
            if s.root = s.myId then
              if newSubMax = 0 then
                { s with
                  age := s.age + 1
                  done := true
                  subMaxDepth := 0
                  inS := true
                  phase := .halted }
              else
                { s with
                  age := s.age + 1
                  done := true
                  subMaxDepth := newSubMax
                  knownD' := newSubMax
                  countdown := newSubMax
                  inS := true
                  phase := .sync }
            else
              { s with age := s.age + 1, done := true, subMaxDepth := newSubMax }
          else
            { s with age := s.age + 1, subMaxDepth := newSubMax } := by
  unfold congestRecv; rw [h]

theorem congestRecv_of_phase2Bfs {k M r iter rem : ℕ} {s : CongestAlgState}
    (h : s.phase = .phase2Bfs iter rem)
    (rawMsgs : Multiset (BitString (congestMsgWidth M))) :
    congestRecv k M r s rawMsgs =
      let msgs := rawMsgs.map (decodeCongestMsg M)
      let bfs2Msgs := msgs.filter fun m => decide (m.tag = 2)
      let newDist := foldMin s.myDist (bfs2Msgs.map fun m => min M (m.f1 + 1))
      if rem ≤ 1 then
        { s with
          phase := .phase2Max iter (2 * s.knownD')
          myDist := newDist
          bestDist := newDist
          bestId := s.myId }
      else
        { s with phase := .phase2Bfs iter (rem - 1), myDist := newDist } := by
  unfold congestRecv; rw [h]

theorem congestRecv_of_phase2Max {k M r iter rem : ℕ} {s : CongestAlgState}
    (h : s.phase = .phase2Max iter rem)
    (rawMsgs : Multiset (BitString (congestMsgWidth M))) :
    congestRecv k M r s rawMsgs =
      let msgs := rawMsgs.map (decodeCongestMsg M)
      let maxMsgs := msgs.filter fun m => decide (m.tag = 3)
      let best := foldBest (s.bestDist, s.bestId) (maxMsgs.map fun m => (m.f1, m.f2))
      if rem ≤ 1 then
        let newInS := s.inS || decide (s.myId = best.2)
        if iter + 2 < k then
          { s with
            phase := .phase2Bfs (iter + 1) (2 * s.knownD')
            inS := newInS
            myDist := if newInS then 0 else M
            bestDist := best.1
            bestId := best.2 }
        else
          { s with
            phase := .halted
            inS := newInS
            bestDist := best.1
            bestId := best.2 }
      else
        { s with phase := .phase2Max iter (rem - 1), bestDist := best.1, bestId := best.2 } := by
  unfold congestRecv; rw [h]

/-! ### Part 4: Correctness and `O(k * D)` round-complexity proof of Theorem 2 -/

theorem card_le_of_uniqueIdBound {V : Type*} [Fintype V] {M : ℕ} {id : V → ℕ}
    (hid : UniqueIdBound M id) : Fintype.card V ≤ M := by
  have hsub : Finset.univ.image id ⊆ Finset.Icc 1 M := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
    exact Finset.mem_Icc.mpr (hid.bounds v)
  calc Fintype.card V = (Finset.univ.image id).card :=
        (Finset.card_image_of_injective _ hid.injective).symm
    _ ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
    _ = M := by rw [Nat.card_Icc]; omega

theorem enterPhase2_myId (k M d' : ℕ) (s : CongestAlgState) :
    (enterPhase2 k M d' s).myId = s.myId := by
  unfold enterPhase2
  split_ifs <;> rfl

theorem congestApprox_myId {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (k M : ℕ) (id : V → ℕ) (t : ℕ) (u : V) :
    ((congestApproxBroadcast k M).state G id t u).myId = id u := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    rw [BroadcastProtocol.state_succ]
    change (congestRecv k M t _ _).myId = id u
    unfold congestRecv
    cases hph : ((congestApproxBroadcast k M).state G id t u).phase with
    | halted => exact ih u
    | sync =>
      dsimp only
      split_ifs <;> simp [enterPhase2_myId, ih u]
    | bfs =>
      dsimp only
      split_ifs <;> simp [enterPhase2_myId, ih u]
    | phase2Bfs _ _ =>
      dsimp only
      split_ifs <;> exact ih u
    | phase2Max _ _ =>
      dsimp only
      split_ifs <;> exact ih u

theorem exists_min_id_vertex {V : Type*} [Finite V] [Nonempty V] (id : V → ℕ) :
    ∃ vMin : V, ∀ u : V, id vMin ≤ id u := by
  let _ := Fintype.ofFinite V
  obtain ⟨vMin, _, hvMin⟩ := Finset.exists_min_image Finset.univ id Finset.univ_nonempty
  exact ⟨vMin, fun u => hvMin u (Finset.mem_univ u)⟩

/-- Helper bounding all message fields of a state so `decodeCongestMsg (encodeCongestMsg m) = m`.
-/
@[expose] def StateFieldsBounded (M : ℕ) (s : CongestAlgState) : Prop :=
  s.myId ≤ M ∧ s.root ≤ M ∧ s.parent ≤ M ∧ s.subMaxDepth ≤ M ∧
    s.knownD' ≤ M ∧ s.countdown ≤ M ∧ s.myDist ≤ M ∧ s.bestDist ≤ M ∧ s.bestId ≤ M

theorem congestSendMsg_bounded {M : ℕ} {s : CongestAlgState}
    (hb : StateFieldsBounded M s) :
    (congestSendMsg s).tag < 4 ∧
      (congestSendMsg s).f1 ≤ M + 1 ∧ (congestSendMsg s).f2 ≤ M + 1 ∧
      (congestSendMsg s).f3 ≤ M + 1 ∧ (congestSendMsg s).f4 ≤ M + 1 := by
  rcases hb with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  cases hph : s.phase <;> simp only [congestSendMsg, hph] <;>
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem decode_send_of_bounded {M : ℕ} {s : CongestAlgState}
    (hb : StateFieldsBounded M s) :
    decodeCongestMsg M (encodeCongestMsg M (congestSendMsg s)) = congestSendMsg s := by
  obtain ⟨ht, h1, h2, h3, h4⟩ := congestSendMsg_bounded hb
  exact decodeCongestMsg_encode ht h1 h2 h3 h4

/-- Invariant during Phase 1 (before any vertex leaves `.bfs`): bounds on `root`, `depth`,
`subMaxDepth`, `parent`, and `age`, plus field bounds. -/
structure BfsInv {V : Type*} (G : SimpleGraph V) (M : ℕ) (id : V → ℕ)
    (st : ℕ → V → CongestAlgState) (t : ℕ) : Prop where
  allBfs : ∀ u, (st t u).phase = .bfs
  inS_false : ∀ u, (st t u).inS = false
  fields : ∀ u, StateFieldsBounded M (st t u)
  root_exists : ∀ u, ∃ r : V, id r = (st t u).root ∧ G.dist r u = (st t u).depth ∧
    (st t u).depth ≤ t ∧ (st t u).age = t - (st t u).depth
  root_le_dist : ∀ u r : V, G.dist r u ≤ t → (st t u).root ≤ id r
  parent_spec : ∀ u,
    ((st t u).root = id u → (st t u).parent = id u ∧ (st t u).depth = 0) ∧
    ((st t u).root ≠ id u → ∃ p : V, G.Adj u p ∧ id p = (st t u).parent ∧
      (∀ r : V, id r = (st t u).root → G.dist r p + 1 = G.dist r u))
  subMax_le : ∀ u r : V, id r = (st t u).root → (st t u).subMaxDepth ≤ eccentricity G r
  depth_le_subMax : ∀ u, (st t u).depth ≤ (st t u).subMaxDepth

theorem bfsInv_zero {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) (k M : ℕ) {id : V → ℕ} (hid : UniqueIdBound M id) :
    BfsInv G M id ((congestApproxBroadcast k M).state G id) 0 where
  allBfs _ := rfl
  inS_false _ := rfl
  fields u := by
    have hbd := (hid.bounds u).2
    refine ⟨hbd, hbd, hbd, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, le_rfl, Nat.zero_le _, hbd⟩
  root_exists u := ⟨u, rfl, SimpleGraph.dist_self, le_rfl, rfl⟩
  root_le_dist u r hru := by
    rw [Nat.le_zero, hconn.dist_eq_zero_iff] at hru
    subst hru
    exact le_rfl
  parent_spec u := ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
  subMax_le _ _ _ := Nat.zero_le _
  depth_le_subMax _ := le_rfl

/-- Helper: when every vertex is in `.bfs` with bounded fields at round `t`, decoding neighbor
messages at `u` returns exactly the neighbors' `congestSendMsg` values (all with `tag = 0`). -/
theorem decoded_msgs_eq_of_bounded {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (k M : ℕ) (id : V → ℕ) (t : ℕ) (u : V)
    (hb : ∀ w : V, StateFieldsBounded M ((congestApproxBroadcast k M).state G id t w)) :
    (((G.neighborFinset u).val.map fun w =>
        (congestApproxBroadcast k M).send t ((congestApproxBroadcast k M).state G id t w)).map
      (decodeCongestMsg M)) =
      (G.neighborFinset u).val.map fun w =>
        congestSendMsg ((congestApproxBroadcast k M).state G id t w) := by
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun w _ => ?_
  exact decode_send_of_bounded (hb w)

/-- Helper: monotonicity of `root` while all nodes stay in `.bfs` at round `t`. -/
theorem bfs_step_fields {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (k M : ℕ) {id : V → ℕ}
    {t : ℕ} (hinv : BfsInv G M id ((congestApproxBroadcast k M).state G id) t)
    (u : V) :
    let st := (congestApproxBroadcast k M).state G id
    let s := st t u
    let nbrMsgs := (G.neighborFinset u).val.map fun w => congestSendMsg (st t w)
    let minRoot := foldMin s.root (nbrMsgs.map CongestMsg.f2)
    (∀ w ∈ G.neighborFinset u, (congestSendMsg (st t w)).tag = 0) ∧
    (st (t + 1) u).root = minRoot ∧
    minRoot ≤ s.root ∧
    (∀ w, G.Adj u w → minRoot ≤ (st t w).root) ∧
    (minRoot = s.root ∨ ∃ w, G.Adj u w ∧ (st t w).root = minRoot) := by
  let st := (congestApproxBroadcast k M).state G id
  have htag0 : ∀ w, (congestSendMsg (st t w)).tag = 0 := fun w => by
    rw [congestSendMsg, hinv.allBfs w]
  have hmsgs := decoded_msgs_eq_of_bounded G k M id t u hinv.fields
  have hsync_empty :
      (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).filter
        fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro m hm
    rcases Multiset.mem_map.mp hm with ⟨w, _, rfl⟩
    simp [htag0 w]
  have hbfs_all :
      (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).filter
        fun m => decide (m.tag = 0)) =
      (G.neighborFinset u).val.map fun w => congestSendMsg (st t w) := by
    rw [Multiset.filter_eq_self]
    intro m hm
    rcases Multiset.mem_map.mp hm with ⟨w, _, rfl⟩
    simp [htag0 w]
  have hstep : st (t + 1) u = congestRecv k M t (st t u)
      ((G.neighborFinset u).val.map fun w =>
        (congestApproxBroadcast k M).send t (st t w)) := rfl
  have hmin_le : foldMin (st t u).root
      (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).map CongestMsg.f2) ≤
      (st t u).root := foldMin_le_init _ _
  have hmin_nbr : ∀ w, G.Adj u w →
      foldMin (st t u).root
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).map CongestMsg.f2) ≤
      (st t w).root := by
    intro w hw
    have hmem : (st t w).root ∈
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).map CongestMsg.f2) := by
      rw [Multiset.mem_map]
      refine ⟨congestSendMsg (st t w), Multiset.mem_map.mpr ⟨w, (G.mem_neighborFinset u w).mpr hw,
        rfl⟩, ?_⟩
      rw [congestSendMsg, hinv.allBfs w]
    exact foldMin_le_mem _ _ hmem
  have hmin_or :
      foldMin (st t u).root
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).map CongestMsg.f2) =
        (st t u).root ∨
      ∃ w, G.Adj u w ∧ (st t w).root =
        foldMin (st t u).root
          (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).map CongestMsg.f2) := by
    rcases foldMin_eq_init_or_mem (st t u).root _ with h | h
    · exact Or.inl h
    · right
      rcases Multiset.mem_map.mp h with ⟨m, hm, hm2⟩
      rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
      have hwf2 : (congestSendMsg (st t w)).f2 = (st t w).root := by
        rw [congestSendMsg, hinv.allBfs w]
      exact ⟨w, (G.mem_neighborFinset u w).mp hw, hwf2 ▸ hm2⟩
  have hroot_eq : (st (t + 1) u).root =
      foldMin (st t u).root
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).map CongestMsg.f2) := by
    rw [hstep]
    unfold congestRecv
    rw [hinv.allBfs u]
    dsimp only
    dsimp only [st] at hsync_empty hbfs_all ⊢
    rw [hmsgs, hsync_empty]
    simp only [Multiset.map_zero, foldMax, Multiset.fold_zero, Nat.not_le_of_lt Nat.zero_lt_one,
      ↓reduceIte, hbfs_all]
    split_ifs with hlt
    · rfl
    · exact (le_antisymm hmin_le (Nat.le_of_not_lt hlt)).symm
    · exact (le_antisymm hmin_le (Nat.le_of_not_lt hlt)).symm
    · exact (le_antisymm hmin_le (Nat.le_of_not_lt hlt)).symm
    · exact (le_antisymm hmin_le (Nat.le_of_not_lt hlt)).symm
    · exact (le_antisymm hmin_le (Nat.le_of_not_lt hlt)).symm
  exact ⟨fun w _ => htag0 w, hroot_eq, hmin_le, hmin_nbr, hmin_or⟩

/-- Advancing `BfsInv` from round `t` to `t + 1` whenever no vertex exits `.bfs` at round `t + 1`.
-/
theorem bfsInv_step {V : Type*} [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) (k M : ℕ) {id : V → ℕ} (hid : UniqueIdBound M id)
    {t : ℕ} (hinv : BfsInv G M id ((congestApproxBroadcast k M).state G id) t)
    (hallBfs : ∀ u, ((congestApproxBroadcast k M).state G id (t + 1) u).phase = .bfs) :
    BfsInv G M id ((congestApproxBroadcast k M).state G id) (t + 1) := by
  have : Fintype V := Fintype.ofFinite V
  let st := (congestApproxBroadcast k M).state G id
  have hcardM : Fintype.card V ≤ M := card_le_of_uniqueIdBound hid
  have heccM : ∀ r : V, eccentricity G r ≤ M := fun r =>
    ((eccentricity_le_diam G hconn r).trans (Nat.le_of_lt (diam_lt_card G hconn))).trans hcardM
  have hstep_detail : ∀ u : V,
      (st (t + 1) u).inS = false ∧
      StateFieldsBounded M (st (t + 1) u) ∧
      (∃ r : V, id r = (st (t + 1) u).root ∧ G.dist r u = (st (t + 1) u).depth ∧
        (st (t + 1) u).depth ≤ t + 1 ∧ (st (t + 1) u).age = t + 1 - (st (t + 1) u).depth) ∧
      (∀ r : V, G.dist r u ≤ t + 1 → (st (t + 1) u).root ≤ id r) ∧
      (((st (t + 1) u).root = id u → (st (t + 1) u).parent = id u ∧ (st (t + 1) u).depth = 0) ∧
        ((st (t + 1) u).root ≠ id u → ∃ p : V, G.Adj u p ∧ id p = (st (t + 1) u).parent ∧
          (∀ r : V, id r = (st (t + 1) u).root → G.dist r p + 1 = G.dist r u))) ∧
      (∀ r : V, id r = (st (t + 1) u).root → (st (t + 1) u).subMaxDepth ≤ eccentricity G r) ∧
      (st (t + 1) u).depth ≤ (st (t + 1) u).subMaxDepth := by
    intro u
    obtain ⟨htag0, hroot_eq, hmin_le, hmin_nbr, hmin_or⟩ := bfs_step_fields G k M hinv u
    have hmsgs := decoded_msgs_eq_of_bounded G k M id t u hinv.fields
    have hsync_empty :
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).filter
          fun m => decide (m.tag = 1 ∧ 1 ≤ m.f2)) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro m hm
      rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
      dsimp only [st]
      simp [htag0 w hw]
    have hbfs_all :
        (((G.neighborFinset u).val.map fun w => congestSendMsg (st t w)).filter
          fun m => decide (m.tag = 0)) =
        (G.neighborFinset u).val.map fun w => congestSendMsg (st t w) := by
      rw [Multiset.filter_eq_self]
      intro m hm
      rcases Multiset.mem_map.mp hm with ⟨w, hw, rfl⟩
      dsimp only [st]
      simp [htag0 w hw]
    have hdist_le : ∀ r : V, G.dist r u ≤ t + 1 → (st (t + 1) u).root ≤ id r := by
      intro r hr
      rw [hroot_eq]
      by_cases hle : G.dist r u ≤ t
      · exact hmin_le.trans (hinv.root_le_dist u r hle)
      · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u r
        cases p with
        | nil =>
          simp only [SimpleGraph.Walk.length_nil] at hp
          rw [SimpleGraph.dist_comm] at hle
          omega
        | @cons _ w _ hadj q =>
          have hdw : G.dist r w ≤ t := by
            have hq : G.dist w r ≤ q.length := G.dist_le q
            simp only [SimpleGraph.Walk.length_cons] at hp
            rw [SimpleGraph.dist_comm] at hp ⊢
            omega
          exact (hmin_nbr w hadj).trans (hinv.root_le_dist w r hdw)
    have hrec_eq : st (t + 1) u =
        let bfsMsgs := (G.neighborFinset u).val.map fun w => congestSendMsg (st t w)
        let minRoot := foldMin (st t u).root (bfsMsgs.map CongestMsg.f2)
        if minRoot < (st t u).root then
          let srcs := bfsMsgs.filter fun m => decide (m.f2 = minRoot)
          let newParent := foldMin M (srcs.map CongestMsg.f1)
          { st t u with
            root := minRoot
            parent := newParent
            depth := t + 1
            age := 0
            done := false
            subMaxDepth := t + 1 }
        else if (st t u).done then
          { st t u with age := (st t u).age + 1 }
        else
          let children := bfsMsgs.filter fun m =>
            decide (m.f2 = (st t u).root ∧ m.f3 = (st t u).myId)
          let newSubMax := foldMax (st t u).depth (children.map CongestMsg.f4)
          let allDone := (children.filter fun m => !m.flag) == 0
          if 1 ≤ (st t u).age ∧ allDone then
            if (st t u).root = (st t u).myId then
              if newSubMax = 0 then
                { st t u with
                  age := (st t u).age + 1
                  done := true
                  subMaxDepth := 0
                  inS := true
                  phase := .halted }
              else
                { st t u with
                  age := (st t u).age + 1
                  done := true
                  subMaxDepth := newSubMax
                  knownD' := newSubMax
                  countdown := newSubMax
                  inS := true
                  phase := .sync }
            else
              { st t u with age := (st t u).age + 1, done := true, subMaxDepth := newSubMax }
          else
            { st t u with age := (st t u).age + 1, subMaxDepth := newSubMax } := by
      change congestRecv k M t (st t u) _ = _
      unfold congestRecv
      dsimp only [st] at hsync_empty hbfs_all ⊢
      rw [hmsgs, hsync_empty]
      have hsync0 : foldMax 0 (Multiset.map CongestMsg.f2 (0 : Multiset CongestMsg)) = 0 := by
        simp [foldMax]
      have hph0 : ((congestApproxBroadcast k M).state G id t u).phase = .bfs := hinv.allBfs u
      rw [hph0]
      dsimp only
      rw [hsync0]
      simp only [Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, hbfs_all]
    let bfsMsgs := (G.neighborFinset u).val.map fun w => congestSendMsg (st t w)
    let minRoot := foldMin (st t u).root (bfsMsgs.map CongestMsg.f2)
    by_cases hlt : minRoot < (st t u).root
    · have hst_eq : st (t + 1) u =
          { st t u with
            root := minRoot
            parent := foldMin M ((bfsMsgs.filter fun m => decide (m.f2 = minRoot)).map
              CongestMsg.f1)
            depth := t + 1
            age := 0
            done := false
            subMaxDepth := t + 1 } := by
        rw [hrec_eq]; dsimp only; simp only [show foldMin (st t u).root
          (Multiset.map CongestMsg.f2 (Multiset.map (fun w => congestSendMsg (st t w))
            (G.neighborFinset u).val)) < (st t u).root from hlt, ↓reduceIte]
        rfl
      obtain ⟨w₀, hw₀adj, hw₀root⟩ : ∃ w, G.Adj u w ∧ (st t w).root = minRoot := by
        rcases hmin_or with h | h
        · exact absurd h (ne_of_lt hlt)
        · exact h
      obtain ⟨r, hr_id, hr_dist, hr_le, _⟩ := hinv.root_exists w₀
      have hru_gt : t < G.dist r u := by
        by_contra hle
        push Not at hle
        have h1 := hinv.root_le_dist u r hle
        dsimp only [st] at hw₀root hlt
        rw [hr_id, hw₀root] at h1
        omega
      have hru_le : G.dist r u ≤ t + 1 := by
        have h1 : G.dist w₀ u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hw₀adj.symm
        have htri := hconn.dist_triangle (u := r) (v := w₀) (w := u)
        omega
      have hru_eq : G.dist r u = t + 1 := by omega
      have hr_ne_u : id r ≠ id u := by
        intro heq
        have := hid.injective heq
        subst this
        rw [SimpleGraph.dist_self] at hru_eq
        omega
      let srcs := bfsMsgs.filter fun m => decide (m.f2 = minRoot)
      have hw₀_mem : congestSendMsg (st t w₀) ∈ srcs := by
        refine Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr
          ⟨w₀, (G.mem_neighborFinset u w₀).mpr hw₀adj, rfl⟩, ?_⟩
        rw [congestSendMsg, hinv.allBfs w₀]
        simp [hw₀root]
      have hparent_mem : foldMin M (srcs.map CongestMsg.f1) ∈ srcs.map CongestMsg.f1 := by
        have hle_w₀ : foldMin M (srcs.map CongestMsg.f1) ≤ id w₀ := by
          have hm : id w₀ ∈ srcs.map CongestMsg.f1 := by
            refine Multiset.mem_map.mpr ⟨congestSendMsg (st t w₀), hw₀_mem, ?_⟩
            rw [congestSendMsg, hinv.allBfs w₀]
            exact congestApprox_myId G k M id t w₀
          exact foldMin_le_mem M _ hm
        rcases foldMin_eq_init_or_mem M (srcs.map CongestMsg.f1) with hM | hm
        · have hw₀M : id w₀ ≤ M := (hid.bounds w₀).2
          have hEq : id w₀ = M := by omega
          rw [hM, ← hEq]
          refine Multiset.mem_map.mpr ⟨congestSendMsg (st t w₀), hw₀_mem, ?_⟩
          rw [congestSendMsg, hinv.allBfs w₀]
          exact congestApprox_myId G k M id t w₀
        · exact hm
      rcases Multiset.mem_map.mp hparent_mem with ⟨mp, hmp_src, hmp_f1⟩
      rcases Multiset.mem_filter.mp hmp_src with ⟨hmp_bfs, hmp_f2⟩
      rcases Multiset.mem_map.mp hmp_bfs with ⟨p, hp_nbr, rfl⟩
      have hp_adj : G.Adj u p := (G.mem_neighborFinset u p).mp hp_nbr
      have hp_f1 : (congestSendMsg (st t p)).f1 = id p := by
        rw [congestSendMsg, hinv.allBfs p]
        exact congestApprox_myId G k M id t p
      have hp_f2 : (congestSendMsg (st t p)).f2 = (st t p).root := by
        rw [congestSendMsg, hinv.allBfs p]
      have hp_root : (st t p).root = minRoot := by
        rw [hp_f2] at hmp_f2
        exact decide_eq_true_eq.mp hmp_f2
      obtain ⟨r', hr'_id, hr'_dist, hr'_le, _⟩ := hinv.root_exists p
      have hr'_eq_r : r' = r := hid.injective (by rw [hr'_id, hp_root, ← hw₀root, ← hr_id])
      rw [hr'_eq_r] at hr'_dist
      have hp_dist : G.dist r p = t := by
        have h1 : G.dist p u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hp_adj.symm
        have htri := hconn.dist_triangle (u := r) (v := p) (w := u)
        omega
      have ht1_le_ecc : t + 1 ≤ eccentricity G r := by
        rw [← hru_eq]; exact dist_le_eccentricity G hconn r u
      have ht1_le_M : t + 1 ≤ M := ht1_le_ecc.trans (heccM r)
      have hfu := hinv.fields u
      refine ⟨by rw [hst_eq]; exact hinv.inS_false u, ?_, ?_, hdist_le, ?_, ?_, ?_⟩
      · rw [hst_eq]
        refine ⟨hfu.1, ?_, ?_, ht1_le_M, hfu.2.2.2.2.1, hfu.2.2.2.2.2.1,
          hfu.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.2⟩
        · exact hmin_le.trans hfu.2.1
        · exact foldMin_le_init M _
      · rw [hst_eq]; dsimp only
        exact ⟨r, by rw [hr_id, hw₀root], hru_eq, le_rfl, by omega⟩
      · rw [hst_eq]; dsimp only
        refine ⟨fun heq => absurd (by rw [hr_id, hw₀root]; exact heq) hr_ne_u, fun _ => ?_⟩
        refine ⟨p, hp_adj, by rw [← hp_f1, hmp_f1], fun r₂ hr₂ => ?_⟩
        have hr₂_eq : r₂ = r := hid.injective (by rw [hr₂, ← hw₀root, ← hr_id])
        subst hr₂_eq
        omega
      · intro r₂ hr₂
        rw [hst_eq] at hr₂ ⊢; dsimp only at hr₂ ⊢
        have hr₂_eq : r₂ = r := hid.injective (by rw [hr₂, ← hw₀root, ← hr_id])
        subst hr₂_eq
        exact ht1_le_ecc
      · rw [hst_eq]
    · have hmin_eq : minRoot = (st t u).root := le_antisymm hmin_le (Nat.le_of_not_lt hlt)
      obtain ⟨r, hr_id, hr_dist, hr_le, hr_age⟩ := hinv.root_exists u
      have hfu := hinv.fields u
      have hph_u : (st (t + 1) u).phase = .bfs := hallBfs u
      have hcase :
          ((st t u).done = true ∧ st (t + 1) u = { st t u with age := (st t u).age + 1 }) ∨
          ∃ newSubMax : ℕ,
            newSubMax = foldMax (st t u).depth
              ((bfsMsgs.filter fun m =>
                decide (m.f2 = (st t u).root ∧ m.f3 = (st t u).myId)).map CongestMsg.f4) ∧
            (st (t + 1) u =
                { st t u with
                  age := (st t u).age + 1
                  done := true
                  subMaxDepth := newSubMax } ∨
             st (t + 1) u =
                { st t u with
                  age := (st t u).age + 1
                  subMaxDepth := newSubMax }) := by
        rw [hrec_eq] at hph_u ⊢
        dsimp only at hph_u ⊢
        have hlt' : ¬ foldMin (st t u).root
            (Multiset.map CongestMsg.f2 (Multiset.map (fun w => congestSendMsg (st t w))
              (G.neighborFinset u).val)) < (st t u).root := hlt
        simp only [hlt', ↓reduceIte] at hph_u ⊢
        cases hd : (st t u).done
        · right
          simp only [hd, Bool.false_eq_true, ↓reduceIte] at hph_u ⊢
          refine ⟨_, rfl, ?_⟩
          split_ifs at hph_u ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl
        · exact Or.inl ⟨rfl, by simp only [↓reduceIte]⟩
      have hsub_bound :
          foldMax (st t u).depth
            ((bfsMsgs.filter fun m =>
              decide (m.f2 = (st t u).root ∧ m.f3 = (st t u).myId)).map CongestMsg.f4) ≤
            eccentricity G r := by
        refine foldMax_le (hr_dist ▸ dist_le_eccentricity G hconn r u) fun x hx => ?_
        rcases Multiset.mem_map.mp hx with ⟨m, hm, rfl⟩
        rcases Multiset.mem_filter.mp hm with ⟨hm_bfs, hm_cond⟩
        rcases Multiset.mem_map.mp hm_bfs with ⟨w, _, rfl⟩
        have hwf2 : (congestSendMsg (st t w)).f2 = (st t w).root := by
          rw [congestSendMsg, hinv.allBfs w]
        have hwf4 : (congestSendMsg (st t w)).f4 = (st t w).subMaxDepth := by
          rw [congestSendMsg, hinv.allBfs w]
        rw [hwf2] at hm_cond
        have hw_root : (st t w).root = (st t u).root := (decide_eq_true_eq.mp hm_cond).1
        rw [hwf4]
        exact hinv.subMax_le w r (hr_id.trans hw_root.symm)
      have hdepth_le_new : (st t u).depth ≤
          foldMax (st t u).depth
            ((bfsMsgs.filter fun m =>
              decide (m.f2 = (st t u).root ∧ m.f3 = (st t u).myId)).map CongestMsg.f4) :=
        init_le_foldMax _ _
      rcases hcase with ⟨_, hst_eq⟩ | ⟨newSubMax, hnew_eq, hst_eq | hst_eq⟩
      · refine ⟨by rw [hst_eq]; exact hinv.inS_false u,
          by rw [hst_eq]; exact hfu,
          by rw [hst_eq]; dsimp only [st]; exact ⟨r, hr_id, hr_dist, by omega, by omega⟩,
          hdist_le,
          by rw [hst_eq]; exact hinv.parent_spec u,
          by rw [hst_eq]; exact hinv.subMax_le u,
          by rw [hst_eq]; exact hinv.depth_le_subMax u⟩
      · refine ⟨by rw [hst_eq]; exact hinv.inS_false u,
          by rw [hst_eq]; exact ⟨hfu.1, hfu.2.1, hfu.2.2.1,
              (hnew_eq ▸ hsub_bound).trans (heccM r), hfu.2.2.2.2.1, hfu.2.2.2.2.2.1,
              hfu.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.2⟩,
          by rw [hst_eq]; dsimp only [st]; exact ⟨r, hr_id, hr_dist, by omega, by omega⟩,
          hdist_le,
          by rw [hst_eq]; exact hinv.parent_spec u,
          fun r₂ hr₂ => by
            rw [hst_eq] at hr₂ ⊢; dsimp only at hr₂ ⊢
            have : r₂ = r := hid.injective (hr₂.trans hr_id.symm)
            subst this
            exact hnew_eq ▸ hsub_bound,
          by rw [hst_eq]; exact hnew_eq ▸ hdepth_le_new⟩
      · refine ⟨by rw [hst_eq]; exact hinv.inS_false u,
          by rw [hst_eq]; exact ⟨hfu.1, hfu.2.1, hfu.2.2.1,
              (hnew_eq ▸ hsub_bound).trans (heccM r), hfu.2.2.2.2.1, hfu.2.2.2.2.2.1,
              hfu.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.1, hfu.2.2.2.2.2.2.2.2⟩,
          by rw [hst_eq]; dsimp only [st]; exact ⟨r, hr_id, hr_dist, by omega, by omega⟩,
          hdist_le,
          by rw [hst_eq]; exact hinv.parent_spec u,
          fun r₂ hr₂ => by
            rw [hst_eq] at hr₂ ⊢; dsimp only at hr₂ ⊢
            have : r₂ = r := hid.injective (hr₂.trans hr_id.symm)
            subst this
            exact hnew_eq ▸ hsub_bound,
          by rw [hst_eq]; exact hnew_eq ▸ hdepth_le_new⟩
  exact ⟨hallBfs, fun u => (hstep_detail u).1, fun u => (hstep_detail u).2.1,
    fun u => (hstep_detail u).2.2.1, fun u => (hstep_detail u).2.2.2.1,
    fun u => (hstep_detail u).2.2.2.2.1, fun u => (hstep_detail u).2.2.2.2.2.1,
    fun u => (hstep_detail u).2.2.2.2.2.2⟩


end CongestAlgorithm

end Papers.arxiv_2407_18031
