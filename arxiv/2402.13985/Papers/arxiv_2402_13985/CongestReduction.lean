module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Two-Party Communication Complexity Reduction for `CONGEST` (Theorem 5)

This module formalizes Theorem 5 (`thm:CC_reduction`) from Section 2.3 of *On Distributed
Computation of the Minimum Triangle Edge Transversal* (`arXiv:2402.13985`): given a
`LowerBoundGraphFamily` `{G_{x,y}}` with respect to a two-party Boolean function `f` and graph
predicate `P`, any `T`-round `B`-bit deterministic or randomized `CONGEST` algorithm deciding `P`
(or computing an edge subset whose cardinality determines `P`) yields a two-party communication
protocol in `Cslib.Communication` computing `f` with communication cost bounded linearly in
`T * |C| * B`, where `C = E(V_A, V_B)` is the cut.

## Main definitions

* `Papers.arxiv_2402_13985.simulateCongestDecide`: compiles a `T`-round `B`-bit `CONGEST`
  decision protocol on a `LowerBoundGraphFamily` into a `Cslib.Communication.Protocol` of depth
  at most `2 * T * |C| * B + 1`.
* `Papers.arxiv_2402_13985.simulateCongestCardEq`: compiles a `T`-round `B`-bit `CONGEST`
  edge-selection protocol (such as MTET computation) into a `Cslib.Communication.Protocol`
  deciding whether `|selectedEdges| = M` of depth at most
  `2 * T * |C| * B + |C| + Nat.clog 2 (|V| ^ 2 + 1) + 1`.

## Main results

* `Papers.arxiv_2402_13985.congest_cc_reduction_det` (Theorem 5, deterministic):
  `Protocol.ecomplexityFun f ≤ 2 * T * |C| * B + 1`.
* `Papers.arxiv_2402_13985.congest_cc_reduction_rand` (Theorem 5, randomized):
  `PublicCoin.ecomplexityFun ε f ≤ 2 * T * |C| * B + 1`.
* `Papers.arxiv_2402_13985.congest_cc_reduction_cardEq_det`,
  `Papers.arxiv_2402_13985.congest_cc_reduction_cardEq_rand`: analogous deterministic and
  randomized communication bounds for `CONGEST` algorithms outputting an edge set (MTET).

## References

* Keren Censor-Hillel and Majd Khoury, *On Distributed Computation of the Minimum Triangle Edge
  Transversal*, `arXiv:2402.13985`, 2024, Section 2.3 (Theorem 5).
-/

public section

namespace Papers.arxiv_2402_13985

open Cslib.Communication

/-! ### Bit-level communication protocol combinators -/

section ProtocolCombinators

variable {X Y Z : Type*}

/-- Alice sends a bit-vector of length `B` (`BitVec B`) bit-by-bit and continues with `cont`. -/
private def aliceSendBits : (k : ℕ) → (X → Fin k → Bool) →
    ((Fin k → Bool) → Protocol X Y Z) → Protocol X Y Z
  | 0, _, cont => cont Fin.elim0
  | k + 1, f, cont =>
      Protocol.alice (fun x => f x 0)
        (aliceSendBits k (fun x i => f x i.succ) fun rest =>
          cont (Fin.cons false rest))
        (aliceSendBits k (fun x i => f x i.succ) fun rest =>
          cont (Fin.cons true rest))

private lemma aliceSendBits_run : ∀ (k : ℕ) (f : X → Fin k → Bool)
    (cont : (Fin k → Bool) → Protocol X Y Z) (x : X) (y : Y),
    (aliceSendBits k f cont).run x y = (cont (f x)).run x y
  | 0, f, cont, x, y => by
      have h : Fin.elim0 = f x := by funext i; exact Fin.elim0 i
      simp [aliceSendBits, h]
  | k + 1, f, cont, x, y => by
      simp only [aliceSendBits, Protocol.run_alice]
      cases h0 : f x 0
      · simp only [Bool.cond_false, aliceSendBits_run]
        have hcons : Fin.cons false (fun i : Fin k => f x i.succ) = f x := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [h0]
          · intro j; simp
        rw [hcons]
      · simp only [Bool.cond_true, aliceSendBits_run]
        have hcons : Fin.cons true (fun i : Fin k => f x i.succ) = f x := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [h0]
          · intro j; simp
        rw [hcons]

private lemma aliceSendBits_depth_le : ∀ (k : ℕ) (f : X → Fin k → Bool)
    (cont : (Fin k → Bool) → Protocol X Y Z) (d : ℕ),
    (∀ v, (cont v).depth ≤ d) → (aliceSendBits k f cont).depth ≤ k + d
  | 0, _, cont, d, hd => by simpa [aliceSendBits] using hd Fin.elim0
  | k + 1, f, cont, d, hd => by
      simp only [aliceSendBits, Protocol.depth_alice]
      have h0 := aliceSendBits_depth_le k (fun x i => f x i.succ)
        (fun rest => cont (Fin.cons false rest)) d (fun rest => hd _)
      have h1 := aliceSendBits_depth_le k (fun x i => f x i.succ)
        (fun rest => cont (Fin.cons true rest)) d (fun rest => hd _)
      omega

/-- Bob sends a bit-vector of length `k` bit-by-bit and continues with `cont`. -/
private def bobSendBits : (k : ℕ) → (Y → Fin k → Bool) →
    ((Fin k → Bool) → Protocol X Y Z) → Protocol X Y Z
  | 0, _, cont => cont Fin.elim0
  | k + 1, g, cont =>
      Protocol.bob (fun y => g y 0)
        (bobSendBits k (fun y i => g y i.succ) fun rest =>
          cont (Fin.cons false rest))
        (bobSendBits k (fun y i => g y i.succ) fun rest =>
          cont (Fin.cons true rest))

private lemma bobSendBits_run : ∀ (k : ℕ) (g : Y → Fin k → Bool)
    (cont : (Fin k → Bool) → Protocol X Y Z) (x : X) (y : Y),
    (bobSendBits k g cont).run x y = (cont (g y)).run x y
  | 0, g, cont, x, y => by
      have h : Fin.elim0 = g y := by funext i; exact Fin.elim0 i
      simp [bobSendBits, h]
  | k + 1, g, cont, x, y => by
      simp only [bobSendBits, Protocol.run_bob]
      cases h0 : g y 0
      · simp only [Bool.cond_false, bobSendBits_run]
        have hcons : Fin.cons false (fun i : Fin k => g y i.succ) = g y := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [h0]
          · intro j; simp
        rw [hcons]
      · simp only [Bool.cond_true, bobSendBits_run]
        have hcons : Fin.cons true (fun i : Fin k => g y i.succ) = g y := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [h0]
          · intro j; simp
        rw [hcons]

private lemma bobSendBits_depth_le : ∀ (k : ℕ) (g : Y → Fin k → Bool)
    (cont : (Fin k → Bool) → Protocol X Y Z) (d : ℕ),
    (∀ v, (cont v).depth ≤ d) → (bobSendBits k g cont).depth ≤ k + d
  | 0, _, cont, d, hd => by simpa [bobSendBits] using hd Fin.elim0
  | k + 1, g, cont, d, hd => by
      simp only [bobSendBits, Protocol.depth_bob]
      have h0 := bobSendBits_depth_le k (fun y i => g y i.succ)
        (fun rest => cont (Fin.cons false rest)) d (fun rest => hd _)
      have h1 := bobSendBits_depth_le k (fun y i => g y i.succ)
        (fun rest => cont (Fin.cons true rest)) d (fun rest => hd _)
      omega

/-- Send a natural number `n < 2 ^ k` from Alice to Bob in `k` bits. -/
private def aliceSendNat (k : ℕ) (f : X → ℕ) (cont : ℕ → Protocol X Y Z) : Protocol X Y Z :=
  aliceSendBits k (fun x i => Nat.testBit (f x) i.val)
    (fun bits => cont (Finset.univ.sum fun i : Fin k => if bits i then 2 ^ i.val else 0))

private lemma sum_testBit_eq : ∀ (k n : ℕ), n < 2 ^ k →
    (∑ i : Fin k, if Nat.testBit n i.val then 2 ^ i.val else 0) = n
  | 0, n, hn => by simp at hn ⊢; omega
  | k + 1, n, hn => by
      rw [Fin.sum_univ_succ]
      have hdiv : n / 2 < 2 ^ k := by
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have ih := sum_testBit_eq k (n / 2) hdiv
      have hsucc : (∑ i : Fin k, if Nat.testBit n (i.succ : ℕ) then 2 ^ (i.succ : ℕ) else 0) =
          2 * ∑ i : Fin k, if Nat.testBit (n / 2) i.val then 2 ^ i.val else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have htb : Nat.testBit n (i.val + 1) = Nat.testBit (n / 2) i.val := by
          rw [Nat.testBit_succ]
        simp only [Fin.val_succ, htb, pow_succ', mul_ite, mul_zero]
      rw [hsucc, ih]
      simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
      by_cases hmod : n % 2 = 1
      · simp [hmod]; omega
      · have h0 : n % 2 = 0 := by omega
        simp [h0]; omega

private lemma aliceSendNat_run {k : ℕ} (f : X → ℕ) (hf : ∀ x, f x < 2 ^ k)
    (cont : ℕ → Protocol X Y Z) (x : X) (y : Y) :
    (aliceSendNat k f cont).run x y = (cont (f x)).run x y := by
  rw [aliceSendNat, aliceSendBits_run, sum_testBit_eq k (f x) (hf x)]

private lemma aliceSendNat_depth_le {k : ℕ} (f : X → ℕ) (cont : ℕ → Protocol X Y Z) {d : ℕ}
    (hd : ∀ n, (cont n).depth ≤ d) : (aliceSendNat k f cont).depth ≤ k + d :=
  aliceSendBits_depth_le k _ _ d (fun _ => hd _)

/-- Send a natural number `n < 2 ^ k` from Bob to Alice in `k` bits. -/
private def bobSendNat (k : ℕ) (g : Y → ℕ) (cont : ℕ → Protocol X Y Z) : Protocol X Y Z :=
  bobSendBits k (fun y i => Nat.testBit (g y) i.val)
    (fun bits => cont (Finset.univ.sum fun i : Fin k => if bits i then 2 ^ i.val else 0))

private lemma bobSendNat_run {k : ℕ} (g : Y → ℕ) (hg : ∀ y, g y < 2 ^ k)
    (cont : ℕ → Protocol X Y Z) (x : X) (y : Y) :
    (bobSendNat k g cont).run x y = (cont (g y)).run x y := by
  rw [bobSendNat, bobSendBits_run, sum_testBit_eq k (g y) (hg y)]

private lemma bobSendNat_depth_le {k : ℕ} (g : Y → ℕ) (cont : ℕ → Protocol X Y Z) {d : ℕ}
    (hd : ∀ n, (cont n).depth ≤ d) : (bobSendNat k g cont).depth ≤ k + d :=
  bobSendBits_depth_le k _ _ d (fun _ => hd _)

/-- Alice sends a `BitVec B` and continues with `cont`. -/
private def aliceSendBitVec {B : ℕ} (f : X → BitVec B) (cont : BitVec B → Protocol X Y Z) :
    Protocol X Y Z :=
  aliceSendNat B (fun x => (f x).toNat) (fun n => cont (BitVec.ofNat B n))

private lemma aliceSendBitVec_run {B : ℕ} (f : X → BitVec B)
    (cont : BitVec B → Protocol X Y Z) (x : X) (y : Y) :
    (aliceSendBitVec f cont).run x y = (cont (f x)).run x y := by
  simp [aliceSendBitVec, aliceSendNat_run _ (fun x' => (f x').isLt)]

private lemma aliceSendBitVec_depth_le {B : ℕ} (f : X → BitVec B)
    (cont : BitVec B → Protocol X Y Z) {d : ℕ} (hd : ∀ v, (cont v).depth ≤ d) :
    (aliceSendBitVec f cont).depth ≤ B + d :=
  aliceSendNat_depth_le _ _ (fun _ => hd _)

/-- Bob sends a `BitVec B` and continues with `cont`. -/
private def bobSendBitVec {B : ℕ} (g : Y → BitVec B) (cont : BitVec B → Protocol X Y Z) :
    Protocol X Y Z :=
  bobSendNat B (fun y => (g y).toNat) (fun n => cont (BitVec.ofNat B n))

private lemma bobSendBitVec_run {B : ℕ} (g : Y → BitVec B)
    (cont : BitVec B → Protocol X Y Z) (x : X) (y : Y) :
    (bobSendBitVec g cont).run x y = (cont (g y)).run x y := by
  simp [bobSendBitVec, bobSendNat_run _ (fun y' => (g y').isLt)]

private lemma bobSendBitVec_depth_le {B : ℕ} (g : Y → BitVec B)
    (cont : BitVec B → Protocol X Y Z) {d : ℕ} (hd : ∀ v, (cont v).depth ≤ d) :
    (bobSendBitVec g cont).depth ≤ B + d :=
  bobSendNat_depth_le _ _ (fun _ => hd _)

/-- Exchange a list of pairs of `B`-bit messages (one from Alice and one from Bob per cut edge),
returning the received list of message pairs to the continuation. -/
private noncomputable def exchangeList {α : Type*} {B : ℕ} :
    (l : List α) → (α → X → BitVec B) → (α → Y → BitVec B) →
    ((α → Option (BitVec B × BitVec B)) → Protocol X Y Z) → Protocol X Y Z
  | [], _, _, cont => cont (fun _ => none)
  | a :: rest, fA, fB, cont =>
      aliceSendBitVec (fA a) fun mA =>
        bobSendBitVec (fB a) fun mB =>
          exchangeList rest fA fB fun tbl =>
            cont (fun z =>
              let _ := Classical.decEq α
              if z = a then some (mA, mB) else tbl z)

private lemma exchangeList_run {α : Type*} {B : ℕ} :
    ∀ (l : List α) (fA : α → X → BitVec B) (fB : α → Y → BitVec B)
      (cont : (α → Option (BitVec B × BitVec B)) → Protocol X Y Z) (x : X) (y : Y),
      (exchangeList l fA fB cont).run x y =
        (cont (fun z =>
          let _ := Classical.dec (z ∈ l)
          if z ∈ l then some (fA z x, fB z y) else none)).run x y
  | [], _, _, cont, x, y => by
      simp [exchangeList]
  | a :: rest, fA, fB, cont, x, y => by
      simp only [exchangeList, aliceSendBitVec_run, bobSendBitVec_run, exchangeList_run]
      congr 2
      funext z
      by_cases hz : z = a
      · subst hz; simp
      · by_cases hmem : z ∈ rest <;> simp [hz, hmem]

private lemma exchangeList_depth_le {α : Type*} {B : ℕ} :
    ∀ (l : List α) (fA : α → X → BitVec B) (fB : α → Y → BitVec B)
      (cont : (α → Option (BitVec B × BitVec B)) → Protocol X Y Z) (d : ℕ),
      (∀ tbl, (cont tbl).depth ≤ d) →
      (exchangeList l fA fB cont).depth ≤ 2 * l.length * B + d
  | [], _, _, cont, d, hd => by simpa [exchangeList] using hd _
  | a :: rest, fA, fB, cont, d, hd => by
      simp only [exchangeList, List.length_cons]
      have h1 := aliceSendBitVec_depth_le (fA a) (fun mA =>
        bobSendBitVec (fB a) fun mB =>
          exchangeList rest fA fB fun tbl =>
            cont (fun z => let _ := Classical.decEq α; if z = a then some (mA, mB) else tbl z))
        (d := B + (2 * rest.length * B + d))
        (fun mA => bobSendBitVec_depth_le (fB a) _ (fun mB =>
          exchangeList_depth_le rest fA fB _ d (fun tbl => hd _)))
      linarith

/-- Post-process the output of a two-party `Protocol` without increasing its depth. -/
private def mapProtocol {Z' : Type*} (g : Z → Z') : Protocol X Y Z → Protocol X Y Z'
  | Protocol.output z => Protocol.output (g z)
  | Protocol.alice s p₀ p₁ => Protocol.alice s (mapProtocol g p₀) (mapProtocol g p₁)
  | Protocol.bob s p₀ p₁ => Protocol.bob s (mapProtocol g p₀) (mapProtocol g p₁)

private lemma mapProtocol_run {Z' : Type*} (g : Z → Z') (p : Protocol X Y Z) (x : X) (y : Y) :
    (mapProtocol g p).run x y = g (p.run x y) := by
  induction p with
  | output z => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
      simp only [mapProtocol, Protocol.run_alice]
      cases s x <;> simp [ih₀, ih₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
      simp only [mapProtocol, Protocol.run_bob]
      cases s y <;> simp [ih₀, ih₁]

private lemma mapProtocol_depth {Z' : Type*} (g : Z → Z') (p : Protocol X Y Z) :
    (mapProtocol g p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [mapProtocol, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [mapProtocol, ih₀, ih₁]

end ProtocolCombinators

/-! ### Simulation of a `CONGEST` protocol over a `LowerBoundGraphFamily` -/

section Simulation

variable {K B : ℕ} {V ID Input State Out : Type*} [Fintype V] [DecidableEq V] [DecidableEq ID]

/-- The canonical ordered list of cut pairs `(u, v)` with `u ∈ V_A`, `v ∈ V_B`, and `{u, v}` an
edge of `F.graph x₀ y₀`. Its length equals `F.cutEdges.card`. -/
private noncomputable def orderedCutPairs
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P) : Finset (V × V) :=
  let _ := Classical.decRel (F.graph (fun _ => false) (fun _ => false)).Adj
  Finset.univ.filter fun p : V × V =>
    F.inA p.1 = true ∧ F.inA p.2 = false ∧
      (F.graph (fun _ => false) (fun _ => false)).Adj p.1 p.2

private lemma card_orderedCutPairs_eq_cutEdges
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P) :
    (orderedCutPairs F).card = F.cutEdges.card := by
  classical
  have himg : (orderedCutPairs F).image (fun p : V × V => s(p.1, p.2)) = F.cutEdges := by
    ext e
    simp only [Finset.mem_image, orderedCutPairs, LowerBoundGraphFamily.mem_cutEdges_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv, hadj⟩, rfl⟩
      refine ⟨hadj, ?_⟩
      simp [hu, hv]
    · rintro ⟨hadj, hne⟩
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.lift_mk] at hne
        cases hu : F.inA u <;> cases hv : F.inA v
        · exact (hne (hu.trans hv.symm)).elim
        · exact ⟨(v, u), ⟨hv, hu, hadj.symm⟩, Sym2.eq_swap⟩
        · exact ⟨(u, v), ⟨hu, hv, hadj⟩, rfl⟩
        · exact (hne (hu.trans hv.symm)).elim
  rw [← himg]
  symm
  apply Finset.card_image_of_injOn
  intro p₁ hp₁ p₂ hp₂ heq
  rcases Finset.mem_filter.mp hp₁ with ⟨_, hu₁, hv₁, _⟩
  rcases Finset.mem_filter.mp hp₂ with ⟨_, hu₂, hv₂, _⟩
  simp only [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso; rw [h1] at hu₁; rw [hu₁] at hv₂; exact Bool.noConfusion hv₂

/-- State-simulating two-party protocol that runs `T` synchronous rounds of a `B`-bit `CONGEST`
protocol `prot` on `F.graph x y`, passing Alice's final states `stA` (depending only on `x` and
the transcript) and Bob's final states `stB` (depending only on `y` and the transcript) to a
continuation protocol `cont`. -/
private noncomputable def simulateRounds {Z : Type*}
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P)
    (prot : CongestProtocol ID Input State Out B)
    (id : V → ID) (inp : V → Input)
    (cutList : List (V × V)) :
    (r : ℕ) →
    (((Fin K → Bool) → V → State) → ((Fin K → Bool) → V → State) →
      Protocol (Fin K → Bool) (Fin K → Bool) Z) →
    Protocol (Fin K → Bool) (Fin K → Bool) Z
  | 0, cont =>
      let stA₀ : (Fin K → Bool) → V → State := fun x u =>
        prot.state (F.graph x (fun _ => false)) id inp 0 u
      let stB₀ : (Fin K → Bool) → V → State := fun y v =>
        prot.state (F.graph (fun _ => false) y) id inp 0 v
      cont stA₀ stB₀
  | r + 1, cont =>
      simulateRounds F prot id inp cutList r fun stA stB =>
        exchangeList cutList
          (fun p x => prot.send r (stA x p.1) (id p.2))
          (fun p y => prot.send r (stB y p.2) (id p.1))
          fun tbl =>
            let stA' : (Fin K → Bool) → V → State := fun x u =>
              prot.recv r (stA x u) fun senderId =>
                let _ : Decidable (∃ w : V, (F.graph x (fun _ => false)).Adj u w ∧
                    id w = senderId) := Classical.dec _
                if h : ∃ w : V, (F.graph x (fun _ => false)).Adj u w ∧ id w = senderId then
                  let w := Classical.choose h
                  if F.inA w = true then
                    some (prot.send r (stA x w) (id u))
                  else
                    (tbl (u, w)).map Prod.snd
                else none
            let stB' : (Fin K → Bool) → V → State := fun y v =>
              prot.recv r (stB y v) fun senderId =>
                let _ : Decidable (∃ w : V, (F.graph (fun _ => false) y).Adj v w ∧
                    id w = senderId) := Classical.dec _
                if h : ∃ w : V, (F.graph (fun _ => false) y).Adj v w ∧ id w = senderId then
                  let w := Classical.choose h
                  if F.inA w = false then
                    some (prot.send r (stB y w) (id v))
                  else
                    (tbl (w, v)).map Prod.fst
                else none
            cont stA' stB'

private lemma adj_A_eq {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P) {x y : Fin K → Bool} {u w : V} (hu : F.inA u = true) :
    (F.graph x y).Adj u w ↔ (F.graph x (fun _ => false)).Adj u w := by
  cases hw : F.inA w
  · exact F.adj_cut_indep x y x (fun _ => false) u w (by simp [hu, hw])
  · exact F.adj_A_indep x y (fun _ => false) u w hu hw

private lemma adj_B_eq {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P) {x y : Fin K → Bool} {v w : V} (hv : F.inA v = false) :
    (F.graph x y).Adj v w ↔ (F.graph (fun _ => false) y).Adj v w := by
  cases hw : F.inA w
  · exact F.adj_B_indep x (fun _ => false) y v w hv hw
  · exact F.adj_cut_indep x y (fun _ => false) y v w (by simp [hv, hw])

private lemma simulateRounds_run {Z : Type*}
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P)
    (prot : CongestProtocol ID Input State Out B)
    {id : V → ID} (hid : Function.Injective id) (inp : V → Input)
    (cutList : List (V × V))
    (hcut : ∀ p : V × V, p ∈ cutList ↔ p ∈ orderedCutPairs F) :
    ∀ (r : ℕ)
      (cont : ((Fin K → Bool) → V → State) → ((Fin K → Bool) → V → State) →
        Protocol (Fin K → Bool) (Fin K → Bool) Z)
      (x y : Fin K → Bool),
      ∃ stA stB : (Fin K → Bool) → V → State,
        (∀ u, F.inA u = true → stA x u = prot.state (F.graph x y) id inp r u) ∧
        (∀ v, F.inA v = false → stB y v = prot.state (F.graph x y) id inp r v) ∧
        (simulateRounds F prot id inp cutList r cont).run x y = (cont stA stB).run x y := by
  intro r
  induction r with
  | zero =>
    intro cont x y
    refine ⟨fun x' u => prot.state (F.graph x' (fun _ => false)) id inp 0 u,
      fun y' v => prot.state (F.graph (fun _ => false) y') id inp 0 v, ?_, ?_, rfl⟩
    · intro u hu
      simp only [LocalProtocol.state_zero]
      congr 1; ext cid
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact exists_congr fun w => and_congr_left fun _ => (adj_A_eq F hu).symm
    · intro v hv
      simp only [LocalProtocol.state_zero]
      congr 1; ext cid
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact exists_congr fun w => and_congr_left fun _ => (adj_B_eq F hv).symm
  | succ r ih =>
    intro cont x y
    obtain ⟨stA, stB, hA, hB, hrun⟩ := ih (fun stA stB =>
      exchangeList cutList
        (fun p x => prot.send r (stA x p.1) (id p.2))
        (fun p y => prot.send r (stB y p.2) (id p.1))
        fun tbl =>
          let stA' : (Fin K → Bool) → V → State := fun x u =>
            prot.recv r (stA x u) fun senderId =>
              let _ : Decidable (∃ w : V, (F.graph x (fun _ => false)).Adj u w ∧
                  id w = senderId) := Classical.dec _
              if h : ∃ w : V, (F.graph x (fun _ => false)).Adj u w ∧ id w = senderId then
                let w := Classical.choose h
                if F.inA w = true then
                  some (prot.send r (stA x w) (id u))
                else
                  (tbl (u, w)).map Prod.snd
              else none
          let stB' : (Fin K → Bool) → V → State := fun y v =>
            prot.recv r (stB y v) fun senderId =>
              let _ : Decidable (∃ w : V, (F.graph (fun _ => false) y).Adj v w ∧
                  id w = senderId) := Classical.dec _
              if h : ∃ w : V, (F.graph (fun _ => false) y).Adj v w ∧ id w = senderId then
                let w := Classical.choose h
                if F.inA w = false then
                  some (prot.send r (stB y w) (id v))
                else
                  (tbl (w, v)).map Prod.fst
              else none
          cont stA' stB') x y
    let tbl₀ : V × V → Option (BitVec B × BitVec B) := fun p =>
      let _ := Classical.dec (p ∈ cutList)
      if p ∈ cutList then
        some (prot.send r (stA x p.1) (id p.2), prot.send r (stB y p.2) (id p.1))
      else none
    let stA' : (Fin K → Bool) → V → State := fun x' u =>
      prot.recv r (stA x' u) fun senderId =>
        let _ : Decidable (∃ w : V, (F.graph x' (fun _ => false)).Adj u w ∧
            id w = senderId) := Classical.dec _
        if h : ∃ w : V, (F.graph x' (fun _ => false)).Adj u w ∧ id w = senderId then
          let w := Classical.choose h
          if F.inA w = true then
            some (prot.send r (stA x' w) (id u))
          else
            (tbl₀ (u, w)).map Prod.snd
        else none
    let stB' : (Fin K → Bool) → V → State := fun y' v =>
      prot.recv r (stB y' v) fun senderId =>
        let _ : Decidable (∃ w : V, (F.graph (fun _ => false) y').Adj v w ∧
            id w = senderId) := Classical.dec _
        if h : ∃ w : V, (F.graph (fun _ => false) y').Adj v w ∧ id w = senderId then
          let w := Classical.choose h
          if F.inA w = false then
            some (prot.send r (stB y' w) (id v))
          else
            (tbl₀ (w, v)).map Prod.fst
        else none
    refine ⟨stA', stB', ?_, ?_, ?_⟩
    · intro u hu
      dsimp only [stA']
      rw [LocalProtocol.state_succ, hA u hu]
      congr 1
      funext senderId
      have hex_iff : (∃ w, (F.graph x (fun _ => false)).Adj u w ∧ id w = senderId) ↔
          (∃ w, (F.graph x y).Adj u w ∧ id w = senderId) :=
        exists_congr fun w => and_congr_left fun _ => (adj_A_eq F hu).symm
      by_cases h1 : ∃ w, (F.graph x (fun _ => false)).Adj u w ∧ id w = senderId
      · have h2 : ∃ w, (F.graph x y).Adj u w ∧ id w = senderId := hex_iff.mp h1
        have hw_eq : Classical.choose h1 = Classical.choose h2 :=
          hid ((Classical.choose_spec h1).2.trans (Classical.choose_spec h2).2.symm)
        simp only [h1, ↓reduceDIte]
        rw [hw_eq]
        have hw_adj : (F.graph x y).Adj u (Classical.choose h2) := (Classical.choose_spec h2).1
        have hw_id : id (Classical.choose h2) = senderId := (Classical.choose_spec h2).2
        set w := Classical.choose h2
        rw [← hw_id, prot.incoming_eq_some_of_adj (F.graph x y) hid r _ hw_adj]
        cases hwA : F.inA w
        · simp only [Bool.false_eq_true, ↓reduceIte, tbl₀]
          have hcut_mem : (u, w) ∈ cutList := by
            classical
            rw [hcut, orderedCutPairs, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, hu, hwA, ?_⟩
            exact (F.adj_cut_indep x y (fun _ => false) (fun _ => false) u w
              (by simp [hu, hwA])).mp hw_adj
          simp [hcut_mem, hB w hwA]
        · simp [hA w hwA]
      · have h2 : ¬ ∃ w, (F.graph x y).Adj u w ∧ id w = senderId := fun h => h1 (hex_iff.mpr h)
        rw [dite_eq_right h1,
          prot.incoming_eq_none_of_not_exists (F.graph x y) id r _ u senderId h2]
    · intro v hv
      dsimp only [stB']
      rw [LocalProtocol.state_succ, hB v hv]
      congr 1
      funext senderId
      have hex_iff : (∃ w, (F.graph (fun _ => false) y).Adj v w ∧ id w = senderId) ↔
          (∃ w, (F.graph x y).Adj v w ∧ id w = senderId) :=
        exists_congr fun w => and_congr_left fun _ => (adj_B_eq F hv).symm
      by_cases h1 : ∃ w, (F.graph (fun _ => false) y).Adj v w ∧ id w = senderId
      · have h2 : ∃ w, (F.graph x y).Adj v w ∧ id w = senderId := hex_iff.mp h1
        have hw_eq : Classical.choose h1 = Classical.choose h2 :=
          hid ((Classical.choose_spec h1).2.trans (Classical.choose_spec h2).2.symm)
        simp only [h1, ↓reduceDIte]
        rw [hw_eq]
        have hw_adj : (F.graph x y).Adj v (Classical.choose h2) := (Classical.choose_spec h2).1
        have hw_id : id (Classical.choose h2) = senderId := (Classical.choose_spec h2).2
        set w := Classical.choose h2
        rw [← hw_id, prot.incoming_eq_some_of_adj (F.graph x y) hid r _ hw_adj]
        cases hwA : F.inA w
        · simp [hB w hwA]
        · simp only [Bool.true_eq_false, ↓reduceIte, tbl₀]
          have hcut_mem : (w, v) ∈ cutList := by
            classical
            rw [hcut, orderedCutPairs, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, hwA, hv, ?_⟩
            exact (F.adj_cut_indep x y (fun _ => false) (fun _ => false) w v
              (by simp [hwA, hv])).mp hw_adj.symm
          simp [hcut_mem, hA w hwA]
      · have h2 : ¬ ∃ w, (F.graph x y).Adj v w ∧ id w = senderId := fun h => h1 (hex_iff.mpr h)
        rw [dite_eq_right h1,
          prot.incoming_eq_none_of_not_exists (F.graph x y) id r _ v senderId h2]
    · simp only [simulateRounds]
      rw [hrun, exchangeList_run]

private lemma simulateRounds_depth_le {Z : Type*}
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P)
    (prot : CongestProtocol ID Input State Out B)
    (id : V → ID) (inp : V → Input)
    (cutList : List (V × V)) :
    ∀ (r : ℕ)
      (cont : ((Fin K → Bool) → V → State) → ((Fin K → Bool) → V → State) →
        Protocol (Fin K → Bool) (Fin K → Bool) Z)
      (d : ℕ),
      (∀ stA stB, (cont stA stB).depth ≤ d) →
      (simulateRounds F prot id inp cutList r cont).depth ≤ 2 * r * cutList.length * B + d
  | 0, cont, d, hd => by simpa [simulateRounds] using hd _ _
  | r + 1, cont, d, hd => by
      simp only [simulateRounds]
      refine (simulateRounds_depth_le F prot id inp cutList r _ (2 * cutList.length * B + d)
        (fun stA stB => exchangeList_depth_le cutList _ _ _ d (fun _ => hd _ _))).trans ?_
      have hmul : 2 * (r + 1) * cutList.length * B + d =
          2 * r * cutList.length * B + (2 * cutList.length * B + d) := by ring
      omega

/-- Compile a `T`-round `B`-bit `CONGEST` decision protocol on `F` (deciding at vertex `v₀`) into
a two-party `Cslib.Communication.Protocol` of depth at most `2 * T * F.cutEdges.card * B + 1`. -/
noncomputable def simulateCongestDecide
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P)
    (prot : CongestProtocol ID Input State Bool B)
    (id : V → ID) (inp : V → Input) (T : ℕ) (v₀ : V) :
    Protocol (Fin K → Bool) (Fin K → Bool) Bool :=
  let cutList := (orderedCutPairs F).toList
  simulateRounds F prot id inp cutList T fun stA stB =>
    if F.inA v₀ = true then
      Protocol.alice (fun x => prot.output (stA x v₀))
        (Protocol.output false) (Protocol.output true)
    else
      Protocol.bob (fun y => prot.output (stB y v₀))
        (Protocol.output false) (Protocol.output true)

/-- Exact simulation correctness of `simulateCongestDecide`. -/
theorem simulateCongestDecide_run
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P)
    (prot : CongestProtocol ID Input State Bool B)
    {id : V → ID} (hid : Function.Injective id) (inp : V → Input) (T : ℕ) (v₀ : V)
    (x y : Fin K → Bool) :
    (simulateCongestDecide F prot id inp T v₀).run x y =
      prot.run (F.graph x y) id inp T v₀ := by
  let cutList := (orderedCutPairs F).toList
  have hcut : ∀ p, p ∈ cutList ↔ p ∈ orderedCutPairs F := fun p => Finset.mem_toList
  obtain ⟨stA, stB, hA, hB, hrun⟩ := simulateRounds_run F prot hid inp cutList hcut T _ x y
  dsimp only [simulateCongestDecide]
  rw [hrun]
  cases hv : F.inA v₀
  · simp only [Bool.false_eq_true, ↓reduceIte, Protocol.run_bob, Protocol.run_output,
      hB v₀ hv, LocalProtocol.run_eq]
    cases prot.output (prot.state (F.graph x y) id inp T v₀) <;> rfl
  · simp only [↓reduceIte, Protocol.run_alice, Protocol.run_output, hA v₀ hv, LocalProtocol.run_eq]
    cases prot.output (prot.state (F.graph x y) id inp T v₀) <;> rfl

/-- Depth bound of `simulateCongestDecide`. -/
theorem simulateCongestDecide_depth_le
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P)
    (prot : CongestProtocol ID Input State Bool B)
    (id : V → ID) (inp : V → Input) (T : ℕ) (v₀ : V) :
    (simulateCongestDecide F prot id inp T v₀).depth ≤ 2 * T * F.cutEdges.card * B + 1 := by
  let cutList := (orderedCutPairs F).toList
  have hlen : cutList.length = F.cutEdges.card := by
    rw [Finset.length_toList, card_orderedCutPairs_eq_cutEdges]
  have h := simulateRounds_depth_le F prot id inp cutList T
    (fun stA stB =>
      if F.inA v₀ = true then
        Protocol.alice (fun x => prot.output (stA x v₀))
          (Protocol.output false) (Protocol.output true)
      else
        Protocol.bob (fun y => prot.output (stB y v₀))
          (Protocol.output false) (Protocol.output true))
    1 (fun _ _ => by split_ifs <;> simp)
  simpa [simulateCongestDecide, cutList, hlen] using h

/-- **Theorem 5 (`thm:CC_reduction`), deterministic form**: if a deterministic `T`-round `B`-bit
`CONGEST` protocol decides `P` at node `v₀` on every `G_{x,y}` of a `LowerBoundGraphFamily` for
`f`, then `Protocol.ecomplexityFun f ≤ 2 * T * |C| * B + 1`. -/
theorem congest_cc_reduction_det
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P)
    (prot : CongestProtocol ID Input State Bool B)
    {id : V → ID} (hid : Function.Injective id) (inp : V → Input) (T : ℕ) (v₀ : V)
    (hdec : ∀ x y, DecidesAt prot (F.graph x y) id inp T v₀ (f x y)) :
    Protocol.ecomplexityFun f ≤ ((2 * T * F.cutEdges.card * B + 1 : ℕ) : ℕ∞) := by
  have hrun : (simulateCongestDecide F prot id inp T v₀).run = f := by
    funext x y
    rw [simulateCongestDecide_run F prot hid inp T v₀ x y]
    exact decidesAt_iff.mp (hdec x y)
  calc Protocol.ecomplexityFun f
      ≤ ((simulateCongestDecide F prot id inp T v₀).depth : ℕ∞) :=
        Protocol.ecomplexityFun_le_depth hrun
    _ ≤ ((2 * T * F.cutEdges.card * B + 1 : ℕ) : ℕ∞) := by
        exact_mod_cast simulateCongestDecide_depth_le F prot id inp T v₀

/-- **Theorem 5 (`thm:CC_reduction`), randomized form**: if a randomized `T`-round `B`-bit
`CONGEST` protocol decides `P` at node `v₀` on every `G_{x,y}` with error probability at most `ε`,
then `PublicCoin.ecomplexityFun ε f ≤ 2 * T * |C| * B + 1`. -/
theorem congest_cc_reduction_rand
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P)
    (μ : RandCongestProtocol ID Input State Bool B)
    {id : V → ID} (hid : Function.Injective id) (inp : V → Input) (T : ℕ) (v₀ : V)
    {ε : ℝ}
    (herr : ∀ x y : Fin K → Bool,
      (μ.toOuterMeasure {prot | ¬ DecidesAt prot (F.graph x y) id inp T v₀ (f x y)}).toReal ≤ ε) :
    PublicCoin.ecomplexityFun ε f ≤ ((2 * T * F.cutEdges.card * B + 1 : ℕ) : ℕ∞) := by
  classical
  let sim : CongestProtocol ID Input State Bool B → Protocol (Fin K → Bool) (Fin K → Bool) Bool :=
    fun prot => simulateCongestDecide F prot id inp T v₀
  let ν : PublicCoin (Fin K → Bool) (Fin K → Bool) Bool := μ.map sim
  have hdepth : ν.depth ≤ ((2 * T * F.cutEdges.card * B + 1 : ℕ) : ℕ∞) := by
    rw [PublicCoin.depth_le_iff]
    intro p hp
    rcases (PMF.mem_support_map_iff _ _ _).mp hp with ⟨prot, _, rfl⟩
    exact_mod_cast simulateCongestDecide_depth_le F prot id inp T v₀
  have hsolves : ν.Solves ε (fun x y z => f x y = z) Set.univ Set.univ := by
    intro x _ y _
    -- Compare ν.errorProb with μ.toOuterMeasure on the failure set
    have hpre : sim ⁻¹' {p | ¬ f x y = p.run x y} =
        {prot | ¬ DecidesAt prot (F.graph x y) id inp T v₀ (f x y)} := by
      ext prot
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, sim,
        simulateCongestDecide_run F prot hid inp T v₀ x y, decidesAt_iff, eq_comm]
    have hprob : ν.errorProb (fun x y z => f x y = z) x y =
        (μ.toOuterMeasure {prot | ¬ DecidesAt prot (F.graph x y) id inp T v₀ (f x y)}).toReal := by
      rw [PublicCoin.errorProb, Cslib.Probability.PMF.errorProb]
      simp only [ν]
      rw [PMF.toOuterMeasure_map_apply, hpre]
    rw [hprob]
    exact herr x y
  exact (PublicCoin.ecomplexity_le_depth hsolves).trans hdepth

/-! ### Edge-selection (MTET computation) simulation -/

/-- Compile a `T`-round `B`-bit `CONGEST` edge-selection protocol `prot` into a two-party
`Protocol` deciding whether the cardinality of `selectedEdges (F.graph x y) id (prot.run ...)`
equals `M`. Alice sends the count of selected `V_A`-internal edges (in `Nat.clog 2 (|V|^2 + 1)`
bits) plus 1 bit per cut edge indicating Alice's endpoint selection; Bob adds the selected
`V_B`-internal and cut edges and sends the final 1-bit decision `total = M`. -/
noncomputable def simulateCongestCardEq
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P)
    (prot : CongestProtocol ID Input State (ID → Bool) B)
    (id : V → ID) (inp : V → Input) (T M : ℕ) :
    Protocol (Fin K → Bool) (Fin K → Bool) Bool :=
  let cutList := (orderedCutPairs F).toList
  let countBits := Nat.clog 2 (Fintype.card V * Fintype.card V + 1)
  simulateRounds F prot id inp cutList T fun stA stB =>
    let countA : (Fin K → Bool) → ℕ := fun x =>
      let _ := Classical.decRel (F.graph x (fun _ => false)).Adj
      ((F.graph x (fun _ => false)).edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => F.inA u && F.inA v &&
          (prot.output (stA x u) (id v) || prot.output (stA x v) (id u)),
          fun u v => by
            cases hu : F.inA u <;> cases hv : F.inA v <;> simp [hu, hv, Bool.or_comm]⟩ e).card
    aliceSendNat countBits countA fun cA =>
      aliceSendBits cutList.length
        (fun x i =>
          let p := cutList.get i
          prot.output (stA x p.1) (id p.2))
        fun cutBitsA =>
          Protocol.bob
            (fun y =>
              let _ := Classical.decRel (F.graph (fun _ => false) y).Adj
              let cB := ((F.graph (fun _ => false) y).edgeFinset.filter fun e =>
                Sym2.lift ⟨fun u v => (!F.inA u) && (!F.inA v) &&
                  (prot.output (stB y u) (id v) || prot.output (stB y v) (id u)),
                  fun u v => by
                    cases hu : F.inA u <;> cases hv : F.inA v <;>
                      simp [hu, hv, Bool.or_comm]⟩ e).card
              let cCut := (Finset.univ.filter fun i : Fin cutList.length =>
                let p := cutList.get i
                cutBitsA i || prot.output (stB y p.2) (id p.1)).card
              decide (cA + cB + cCut = M))
            (Protocol.output false) (Protocol.output true)

/-- Exact correctness of `simulateCongestCardEq`: its output is
`decide ((selectedEdges (F.graph x y) id (prot.run ...)).card = M)`. -/
theorem simulateCongestCardEq_run
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P)
    (prot : CongestProtocol ID Input State (ID → Bool) B)
    {id : V → ID} (hid : Function.Injective id) (inp : V → Input) (T M : ℕ)
    (x y : Fin K → Bool) :
    let _ := Classical.decRel (F.graph x y).Adj
    (simulateCongestCardEq F prot id inp T M).run x y =
      decide ((selectedEdges (F.graph x y) id (prot.run (F.graph x y) id inp T)).card = M) := by
  classical
  let cutList := (orderedCutPairs F).toList
  have hcut : ∀ p, p ∈ cutList ↔ p ∈ orderedCutPairs F := fun p => Finset.mem_toList
  have hnodup : cutList.Nodup := Finset.nodup_toList _
  obtain ⟨stA, stB, hA, hB, hrun⟩ := simulateRounds_run F prot hid inp cutList hcut T _ x y
  let countBits := Nat.clog 2 (Fintype.card V * Fintype.card V + 1)
  have hcount_lt : ∀ x' : Fin K → Bool,
      ((F.graph x' (fun _ => false)).edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => F.inA u && F.inA v &&
          (prot.output (stA x' u) (id v) || prot.output (stA x' v) (id u)),
          fun u v => by
            cases hu : F.inA u <;> cases hv : F.inA v <;> simp [hu, hv, Bool.or_comm]⟩ e).card <
      2 ^ countBits := by
    intro x'
    have hcard_sym2 : Fintype.card (Sym2 V) ≤ Fintype.card V * Fintype.card V := by
      rw [Sym2.card, Nat.choose_two_right]
      cases hn : Fintype.card V with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have : (m + 1 + 1) * (m + 1) ≤ 2 * ((m + 1) * (m + 1)) := by nlinarith
        omega
    have h2 : Fintype.card V * Fintype.card V + 1 ≤ 2 ^ countBits :=
      Nat.le_pow_clog (by decide) _
    exact (Finset.card_le_univ _).trans_lt (by omega)
  dsimp only [simulateCongestCardEq]
  rw [hrun, aliceSendNat_run _ hcount_lt, aliceSendBits_run]
  simp only [Protocol.run_bob, Protocol.run_output]
  -- Partition `selectedEdges (F.graph x y)` into AA, BB, and cut pieces
  let S := selectedEdges (F.graph x y) id (prot.run (F.graph x y) id inp T)
  let SA := S.filter fun e =>
    Sym2.lift ⟨fun u v => F.inA u && F.inA v, fun u v => Bool.and_comm _ _⟩ e
  let SB := S.filter fun e =>
    Sym2.lift ⟨fun u v => (!F.inA u) && (!F.inA v), fun u v => Bool.and_comm _ _⟩ e
  let SC := S.filter fun e =>
    Sym2.lift ⟨fun u v => decide (F.inA u ≠ F.inA v), fun u v => by simp [ne_comm]⟩ e
  have hSA_eq : SA = (F.graph x (fun _ => false)).edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => F.inA u && F.inA v &&
        (prot.output (stA x u) (id v) || prot.output (stA x v) (id u)),
        fun u v => by
          cases hu : F.inA u <;> cases hv : F.inA v <;> simp [hu, hv, Bool.or_comm]⟩ e := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SA, S, Finset.mem_filter, mk_mem_selectedEdges_iff, SimpleGraph.mem_edgeFinset,
        Sym2.lift_mk, Bool.and_eq_true, Bool.or_eq_true, LocalProtocol.run_eq]
      constructor
      · rintro ⟨⟨hadj, hout⟩, hu, hv⟩
        exact ⟨(adj_A_eq F hu).mp hadj, ⟨hu, hv⟩, by simpa [hA u hu, hA v hv] using hout⟩
      · rintro ⟨hadj, ⟨hu, hv⟩, hout⟩
        exact ⟨⟨(adj_A_eq F hu).mpr hadj, by simpa [hA u hu, hA v hv] using hout⟩, hu, hv⟩
  have hSB_eq : SB = (F.graph (fun _ => false) y).edgeFinset.filter fun e =>
      Sym2.lift ⟨fun u v => (!F.inA u) && (!F.inA v) &&
        (prot.output (stB y u) (id v) || prot.output (stB y v) (id u)),
        fun u v => by
          cases hu : F.inA u <;> cases hv : F.inA v <;> simp [hu, hv, Bool.or_comm]⟩ e := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SB, S, Finset.mem_filter, mk_mem_selectedEdges_iff, SimpleGraph.mem_edgeFinset,
        Sym2.lift_mk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', LocalProtocol.run_eq]
      constructor
      · rintro ⟨⟨hadj, hout⟩, hu, hv⟩
        exact ⟨(adj_B_eq F hu).mp hadj, ⟨hu, hv⟩, by simpa [hB u hu, hB v hv] using hout⟩
      · rintro ⟨hadj, ⟨hu, hv⟩, hout⟩
        exact ⟨⟨(adj_B_eq F hu).mpr hadj, by simpa [hB u hu, hB v hv] using hout⟩, hu, hv⟩
  have hSC_card : SC.card = (Finset.univ.filter fun i : Fin cutList.length =>
      let p := cutList.get i
      prot.output (stA x p.1) (id p.2) || prot.output (stB y p.2) (id p.1)).card := by
    let idxSet := Finset.univ.filter fun i : Fin cutList.length =>
      let p := cutList.get i
      prot.output (stA x p.1) (id p.2) || prot.output (stB y p.2) (id p.1)
    have himg : idxSet.image (fun i => let p := cutList.get i; s(p.1, p.2)) = SC := by
      ext e
      simp only [Finset.mem_image, idxSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hout, rfl⟩
        have hmem : cutList.get i ∈ orderedCutPairs F := (hcut _).mp (List.get_mem cutList i)
        rcases Finset.mem_filter.mp hmem with ⟨_, hu, hv, hadj0⟩
        have hadj : (F.graph x y).Adj (cutList.get i).1 (cutList.get i).2 :=
          (F.adj_cut_indep (fun _ => false) (fun _ => false) x y _ _
            (by rw [hu, hv]; decide)).mp hadj0
        simp only [SC, S, Finset.mem_filter, mk_mem_selectedEdges_iff, Sym2.lift_mk,
          decide_eq_true_eq, LocalProtocol.run_eq, Bool.or_eq_true] at hout ⊢
        refine ⟨⟨hadj, ?_⟩, by rw [hu, hv]; decide⟩
        rw [← hA _ hu, ← hB _ hv]
        exact hout
      · intro he
        induction e using Sym2.ind with
        | _ u v =>
          simp only [SC, S, Finset.mem_filter, mk_mem_selectedEdges_iff, Sym2.lift_mk,
            decide_eq_true_eq, LocalProtocol.run_eq] at he
          rcases he with ⟨⟨hadj, hout⟩, hne⟩
          cases hu : F.inA u <;> cases hv : F.inA v
          · exact (hne (hu.trans hv.symm)).elim
          · have hmem : (v, u) ∈ cutList := by
              rw [hcut, orderedCutPairs, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hv, hu,
                (F.adj_cut_indep x y (fun _ => false) (fun _ => false) v u
                  (by simp [hu, hv])).mp hadj.symm⟩
            obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
            refine ⟨i, ?_, by rw [hi]; exact Sym2.eq_swap⟩
            rw [hi, Bool.or_eq_true]
            simpa [hA v hv, hB u hu, or_comm] using hout
          · have hmem : (u, v) ∈ cutList := by
              rw [hcut, orderedCutPairs, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hu, hv,
                (F.adj_cut_indep x y (fun _ => false) (fun _ => false) u v
                  (by simp [hu, hv])).mp hadj⟩
            obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
            refine ⟨i, ?_, by rw [hi]⟩
            rw [hi, Bool.or_eq_true]
            simpa [hA u hu, hB v hv] using hout
          · exact (hne (hu.trans hv.symm)).elim
    rw [← himg, Finset.card_image_of_injOn]
    intro i _ j _ heq
    have hi : cutList.get i ∈ orderedCutPairs F := (hcut _).mp (List.get_mem cutList i)
    have hj : cutList.get j ∈ orderedCutPairs F := (hcut _).mp (List.get_mem cutList j)
    rcases Finset.mem_filter.mp hi with ⟨_, hui, hvi, _⟩
    rcases Finset.mem_filter.mp hj with ⟨_, huj, hvj, _⟩
    simp only [Sym2.eq_iff] at heq
    have hp : cutList.get i = cutList.get j := by
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; rw [h1] at hui; rw [hui] at hvj; exact Bool.noConfusion hvj
    exact (List.nodup_iff_injective_get.mp hnodup) hp
  have hpart : S = (SA ∪ SB) ∪ SC := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, SA, SB, SC, Finset.mem_filter, Sym2.lift_mk,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      cases F.inA u <;> cases F.inA v <;> simp
  have hdAB : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SA, SB, Finset.mem_filter, Sym2.lift_mk, Bool.and_eq_true,
        Bool.not_eq_true'] at h1 h2
      rw [h1.2.1] at h2
      exact Bool.noConfusion h2.2.1
  have hdABC : Disjoint (SA ∪ SB) SC := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, SA, SB, SC, Finset.mem_filter, Sym2.lift_mk,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1 h2
      rcases h1 with ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩ <;> exact h2.2 (hu.trans hv.symm)
  have htotal : S.card = SA.card + SB.card + SC.card := by
    rw [hpart, Finset.card_union_of_disjoint hdABC, Finset.card_union_of_disjoint hdAB]
  rw [← hSA_eq, ← hSB_eq, ← hSC_card, ← htotal]
  cases decide (S.card = M) <;> rfl

/-- Depth bound of `simulateCongestCardEq`. -/
theorem simulateCongestCardEq_depth_le
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P)
    (prot : CongestProtocol ID Input State (ID → Bool) B)
    (id : V → ID) (inp : V → Input) (T M : ℕ) :
    (simulateCongestCardEq F prot id inp T M).depth ≤
      2 * T * F.cutEdges.card * B + F.cutEdges.card +
        Nat.clog 2 (Fintype.card V * Fintype.card V + 1) + 1 := by
  let cutList := (orderedCutPairs F).toList
  have hlen : cutList.length = F.cutEdges.card := by
    rw [Finset.length_toList, card_orderedCutPairs_eq_cutEdges]
  let countBits := Nat.clog 2 (Fintype.card V * Fintype.card V + 1)
  dsimp only [simulateCongestCardEq]
  refine (simulateRounds_depth_le F prot id inp cutList T _ (countBits + (cutList.length + 1))
    (fun stA stB => aliceSendNat_depth_le _ _ fun cA =>
      aliceSendBits_depth_le cutList.length _ _ 1 fun _ => by simp)).trans ?_
  rw [hlen]
  omega

/-- Deterministic communication complexity bound for a `CONGEST` protocol computing an edge set
whose cardinality equals `M` iff `f x y = true` (or `false`, via `flip`). -/
theorem congest_cc_reduction_cardEq_det
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P)
    (prot : CongestProtocol ID Input State (ID → Bool) B)
    {id : V → ID} (hid : Function.Injective id) (inp : V → Input) (T M : ℕ) (flip : Bool)
    (hcard : ∀ x y,
      let _ := Classical.decRel (F.graph x y).Adj
      (selectedEdges (F.graph x y) id (prot.run (F.graph x y) id inp T)).card = M ↔
        (f x y != flip) = true) :
    Protocol.ecomplexityFun f ≤
      ((2 * T * F.cutEdges.card * B + F.cutEdges.card +
        Nat.clog 2 (Fintype.card V * Fintype.card V + 1) + 1 : ℕ) : ℕ∞) := by
  classical
  let p := mapProtocol (fun b => b != flip) (simulateCongestCardEq F prot id inp T M)
  have hrun : p.run = f := by
    funext x y
    dsimp only [p]
    rw [mapProtocol_run, simulateCongestCardEq_run F prot hid inp T M x y]
    have hxy := hcard x y
    cases hfx : f x y <;> cases flip <;> simp_all
  calc Protocol.ecomplexityFun f ≤ (p.depth : ℕ∞) := Protocol.ecomplexityFun_le_depth hrun
    _ = ((simulateCongestCardEq F prot id inp T M).depth : ℕ∞) := by
        simp [p, mapProtocol_depth]
    _ ≤ _ := by exact_mod_cast simulateCongestCardEq_depth_le F prot id inp T M

/-- Randomized communication complexity bound for a `RandCongestProtocol` computing an edge set
whose cardinality equals `M` iff `(f x y != flip) = true`, with error at most `ε`. -/
theorem congest_cc_reduction_cardEq_rand
    {f : (Fin K → Bool) → (Fin K → Bool) → Bool} {P : SimpleGraph V → Prop}
    (F : LowerBoundGraphFamily K V f P)
    (μ : RandCongestProtocol ID Input State (ID → Bool) B)
    {id : V → ID} (hid : Function.Injective id) (inp : V → Input) (T M : ℕ) (flip : Bool)
    {ε : ℝ}
    (herr : ∀ x y : Fin K → Bool,
      let _ := Classical.decRel (F.graph x y).Adj
      (μ.toOuterMeasure {prot |
        decide ((selectedEdges (F.graph x y) id
          (prot.run (F.graph x y) id inp T)).card = M) ≠ (f x y != flip)}).toReal ≤ ε) :
    PublicCoin.ecomplexityFun ε f ≤
      ((2 * T * F.cutEdges.card * B + F.cutEdges.card +
        Nat.clog 2 (Fintype.card V * Fintype.card V + 1) + 1 : ℕ) : ℕ∞) := by
  classical
  let sim : CongestProtocol ID Input State (ID → Bool) B →
      Protocol (Fin K → Bool) (Fin K → Bool) Bool :=
    fun prot => mapProtocol (fun b => b != flip) (simulateCongestCardEq F prot id inp T M)
  let ν : PublicCoin (Fin K → Bool) (Fin K → Bool) Bool := μ.map sim
  have hdepth : ν.depth ≤
      ((2 * T * F.cutEdges.card * B + F.cutEdges.card +
        Nat.clog 2 (Fintype.card V * Fintype.card V + 1) + 1 : ℕ) : ℕ∞) := by
    rw [PublicCoin.depth_le_iff]
    intro p hp
    rcases (PMF.mem_support_map_iff _ _ _).mp hp with ⟨prot, _, rfl⟩
    dsimp only [sim]
    rw [mapProtocol_depth]
    exact_mod_cast simulateCongestCardEq_depth_le F prot id inp T M
  have hsolves : ν.Solves ε (fun x y z => f x y = z) Set.univ Set.univ := by
    intro x _ y _
    have hpre : sim ⁻¹' {p | ¬ f x y = p.run x y} =
        {prot | decide ((selectedEdges (F.graph x y) id
          (prot.run (F.graph x y) id inp T)).card = M) ≠ (f x y != flip)} := by
      ext prot
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, sim, mapProtocol_run,
        simulateCongestCardEq_run F prot hid inp T M x y]
      cases decide ((selectedEdges (F.graph x y) id
        (prot.run (F.graph x y) id inp T)).card = M) <;> cases f x y <;> cases flip <;> simp
    have hprob : ν.errorProb (fun x y z => f x y = z) x y =
        (μ.toOuterMeasure {prot | decide ((selectedEdges (F.graph x y) id
          (prot.run (F.graph x y) id inp T)).card = M) ≠ (f x y != flip)}).toReal := by
      rw [PublicCoin.errorProb, Cslib.Probability.PMF.errorProb]
      simp only [ν]
      rw [PMF.toOuterMeasure_map_apply, hpre]
    rw [hprob]
    exact herr x y
  exact (PublicCoin.ecomplexity_le_depth hsolves).trans hdepth

end Simulation

end Papers.arxiv_2402_13985
