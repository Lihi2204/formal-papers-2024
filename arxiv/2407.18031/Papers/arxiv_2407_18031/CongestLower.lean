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

public import Papers.arxiv_2407_18031.CongestLowerGraph
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Communication.Disjointness
import CslibFrontier.Probability.PMF
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: `CONGEST` Lower Bounds for `< 4/3`-Approximate `$k$`-Center (`arXiv:2407.18031`)

This module formalizes the two-party set-disjointness simulation and the randomized and
deterministic `CONGEST` lower bounds of Section 5 of Leyla Biabani and Ami Paz, *"$k$-Center
Clustering in Distributed Models"* (`arXiv:2407.18031`), building on the lower-bound graph families
`G_{x,y}` and `G^k_{x,y}` in `Papers.«arxiv-2407.18031».CongestLowerGraph` and the upstream
randomized set-disjointness lower bound in `Cslib.Communication.PublicCoin`.

## Main definitions

* `Papers.«arxiv-2407.18031».gkxyPortNumbering`: canonical Alice/Bob-local port numbering of
  `G^k_{x,y}`.
* `Papers.«arxiv-2407.18031».gkxyId`: canonical unique vertex IDs in `{1, ..., |V|}` for
  `G^k_{x,y}`.
* `Papers.«arxiv-2407.18031».simCongestToComm`: explicit Alice–Bob two-party communication protocol
  simulating a `T`-round `B`-bit `CONGEST` protocol on `G^k_{x,y}` and deciding set disjointness.

## Main results

* `Papers.«arxiv-2407.18031».theorem_congest_lower_bound_k`: **Theorem 4 (`main.tex:646–688`)**,
  `Ω(n / (k^2 * B * log n))` round lower bound (`Ω(n / (k^2 * log^2 n))` for `B = O(log n)`) for
  any `< 4/3`-approximate `$k$`-center algorithm in `CONGEST` on constant-diameter graphs
  (`D ≤ 14`), for public-coin randomized (error `≤ 1/3`), private-coin randomized, and
  deterministic protocols.
* `Papers.«arxiv-2407.18031».theorem_congest_lower_bound_one`: **Theorem 3 (`thm:lb-for-1-cntr`,
  `main.tex:580–625`)**, the `$1$`-center specialization (`Ω(n / (B * log n))`, i.e.
  `Ω(n / log^2 n)` for `B = O(log n)`).
-/

public section

namespace Papers.arxiv_2407_18031

open Cslib Cslib.Algorithms.Lean.KCenter Cslib.Communication Cslib.Distributed.LocalGraph

section PortAndCut

/-! ### Alice/Bob locality of neighborhoods and port numberings on `G^k_{x,y}` -/

/-- Alice's local view of `G^k_{x,y}` (obtained by setting `y = 0`): agrees with `gkxyGraph x y`
on all edges incident to `V_A`. -/
@[expose] def aliceViewGraph {k r ℓ : ℕ} (x : BitString ℓ) : SimpleGraph (GkxyVert k r ℓ) :=
  gkxyGraph (k := k) (r := r) x (fun _ => false)

/-- Bob's local view of `G^k_{x,y}` (obtained by setting `x = 0`): agrees with `gkxyGraph x y`
on all edges incident to `V_B`. -/
@[expose] def bobViewGraph {k r ℓ : ℕ} (y : BitString ℓ) : SimpleGraph (GkxyVert k r ℓ) :=
  gkxyGraph (k := k) (r := r) (fun _ => false) y

instance instDecidableRelAliceView {k r ℓ : ℕ} (x : BitString ℓ) :
    DecidableRel (aliceViewGraph (k := k) (r := r) x).Adj :=
  instDecidableRelGkxyGraph x (fun _ => false)

instance instDecidableRelBobView {k r ℓ : ℕ} (y : BitString ℓ) :
    DecidableRel (bobViewGraph (k := k) (r := r) y).Adj :=
  instDecidableRelGkxyGraph (fun _ => false) y

private theorem aliceView_neighborSet_eq {k r ℓ : ℕ} (x y : BitString ℓ)
    {u : GkxyVert k r ℓ} (hu : gkxyIsAlice u = true) :
    (gkxyGraph (k := k) (r := r) x y).neighborSet u =
      (aliceViewGraph (k := k) (r := r) x).neighborSet u := by
  ext v
  exact gkxyGraph_adj_eq_of_isAlice x y (fun _ => false) hu v

private theorem bobView_neighborSet_eq {k r ℓ : ℕ} (x y : BitString ℓ)
    {u : GkxyVert k r ℓ} (hu : gkxyIsAlice u = false) :
    (gkxyGraph (k := k) (r := r) x y).neighborSet u =
      (bobViewGraph (k := k) (r := r) y).neighborSet u := by
  ext v
  exact gkxyGraph_adj_eq_of_isBob x (fun _ => false) y hu v

private theorem aliceView_degree_eq {k r ℓ : ℕ} (x y : BitString ℓ)
    {u : GkxyVert k r ℓ} (hu : gkxyIsAlice u = true) :
    (gkxyGraph (k := k) (r := r) x y).degree u = (aliceViewGraph (k := k) (r := r) x).degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp only [SimpleGraph.mem_neighborFinset]
  exact gkxyGraph_adj_eq_of_isAlice x y (fun _ => false) hu v

private theorem bobView_degree_eq {k r ℓ : ℕ} (x y : BitString ℓ)
    {u : GkxyVert k r ℓ} (hu : gkxyIsAlice u = false) :
    (gkxyGraph (k := k) (r := r) x y).degree u = (bobViewGraph (k := k) (r := r) y).degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp only [SimpleGraph.mem_neighborFinset]
  exact gkxyGraph_adj_eq_of_isBob x (fun _ => false) y hu v

/-- Arbitrary canonical `PortNumbering` of any finite decidable graph `G`. -/
noncomputable def defaultPortNumbering {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : PortNumbering G where
  port u := Fintype.equivFinOfCardEq (by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.toFinset_card]
    rfl)

/-- Alice's local port numbering on `aliceViewGraph x` (depends only on `x`). -/
noncomputable def aliceViewPort {k r ℓ : ℕ} (x : BitString ℓ) :
    PortNumbering (aliceViewGraph (k := k) (r := r) x) :=
  defaultPortNumbering (aliceViewGraph x)

/-- Bob's local port numbering on `bobViewGraph y` (depends only on `y`). -/
noncomputable def bobViewPort {k r ℓ : ℕ} (y : BitString ℓ) :
    PortNumbering (bobViewGraph (k := k) (r := r) y) :=
  defaultPortNumbering (bobViewGraph y)

/-- Canonical `PortNumbering` of `G^k_{x,y}` whose local ports at `V_A` depend only on `x` and
whose local ports at `V_B` depend only on `y`. -/
noncomputable def gkxyPortNumbering {k r ℓ : ℕ} (x y : BitString ℓ) :
    PortNumbering (gkxyGraph (k := k) (r := r) x y) where
  port u :=
    if hu : gkxyIsAlice u = true then
      let eNbr : (gkxyGraph (k := k) (r := r) x y).neighborSet u ≃
          (aliceViewGraph (k := k) (r := r) x).neighborSet u :=
        { toFun := fun w =>
            ⟨w.1, (gkxyGraph_adj_eq_of_isAlice x y (fun _ => false) hu w.1).mp w.2⟩
          invFun := fun w =>
            ⟨w.1, (gkxyGraph_adj_eq_of_isAlice x y (fun _ => false) hu w.1).mpr w.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      eNbr.trans
        (((aliceViewPort x).port u).trans
          (Fin.castOrderIso (aliceView_degree_eq x y hu).symm).toEquiv)
    else
      let hu' := Bool.eq_false_iff.mpr hu
      let eNbr : (gkxyGraph (k := k) (r := r) x y).neighborSet u ≃
          (bobViewGraph (k := k) (r := r) y).neighborSet u :=
        { toFun := fun w =>
            ⟨w.1, (gkxyGraph_adj_eq_of_isBob x (fun _ => false) y hu' w.1).mp w.2⟩
          invFun := fun w =>
            ⟨w.1, (gkxyGraph_adj_eq_of_isBob x (fun _ => false) y hu' w.1).mpr w.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      eNbr.trans
        (((bobViewPort y).port u).trans
          (Fin.castOrderIso (bobView_degree_eq x y hu').symm).toEquiv)

private theorem gkxyPort_alice_val {k r ℓ : ℕ} (x y : BitString ℓ)
    {u : GkxyVert k r ℓ} (hu : gkxyIsAlice u = true)
    (w : (gkxyGraph (k := k) (r := r) x y).neighborSet u) :
    ((gkxyPortNumbering x y).port u w).val =
      ((aliceViewPort x).port u
        ⟨w.1, (gkxyGraph_adj_eq_of_isAlice x y (fun _ => false) hu w.1).mp w.2⟩).val := by
  simp [gkxyPortNumbering, hu]

private theorem gkxyPort_bob_val {k r ℓ : ℕ} (x y : BitString ℓ)
    {u : GkxyVert k r ℓ} (hu : gkxyIsAlice u = false)
    (w : (gkxyGraph (k := k) (r := r) x y).neighborSet u) :
    ((gkxyPortNumbering x y).port u w).val =
      ((bobViewPort y).port u
        ⟨w.1, (gkxyGraph_adj_eq_of_isBob x (fun _ => false) y hu w.1).mp w.2⟩).val := by
  have hne : ¬ gkxyIsAlice u = true := by rw [hu]; decide
  simp [gkxyPortNumbering, hne]

private theorem gkxyPort_symm_alice_val {k r ℓ : ℕ} (x y : BitString ℓ)
    {u : GkxyVert k r ℓ} (hu : gkxyIsAlice u = true)
    (i : Fin ((gkxyGraph (k := k) (r := r) x y).degree u)) :
    (((gkxyPortNumbering x y).port u).symm i).1 =
      (((aliceViewPort x).port u).symm (i.cast (aliceView_degree_eq x y hu))).1 := by
  simp [gkxyPortNumbering, hu]

private theorem gkxyPort_symm_bob_val {k r ℓ : ℕ} (x y : BitString ℓ)
    {u : GkxyVert k r ℓ} (hu : gkxyIsAlice u = false)
    (i : Fin ((gkxyGraph (k := k) (r := r) x y).degree u)) :
    (((gkxyPortNumbering x y).port u).symm i).1 =
      (((bobViewPort y).port u).symm (i.cast (bobView_degree_eq x y hu))).1 := by
  have hne : ¬ gkxyIsAlice u = true := by rw [hu]; decide
  simp [gkxyPortNumbering, hne]

/-- Canonical unique vertex IDs in `{1, ..., Fintype.card (GkxyVert k r ℓ)}`, independent of
`(x, y)`. -/
noncomputable def gkxyId {k r ℓ : ℕ} : GkxyVert k r ℓ → ℕ :=
  fun u => (Fintype.equivFin (GkxyVert k r ℓ) u).val + 1

theorem gkxyId_uniqueIn (k r ℓ : ℕ) :
    UniqueIdIn (Fintype.card (GkxyVert k r ℓ)) (gkxyId (k := k) (r := r) (ℓ := ℓ)) := by
  refine UniqueIdIn.mk (fun u v h => ?_) (fun u => ?_)
  · apply (Fintype.equivFin (GkxyVert k r ℓ)).injective
    apply Fin.ext
    dsimp [gkxyId] at h
    omega
  · dsimp [gkxyId]
    have hlt := (Fintype.equivFin (GkxyVert k r ℓ) u).isLt
    omega

theorem gkxyId_uniqueBound {k r ℓ M : ℕ} (hM : Fintype.card (GkxyVert k r ℓ) ≤ M) :
    UniqueIdBound M (gkxyId (k := k) (r := r) (ℓ := ℓ)) :=
  UniqueIdBound.mk (gkxyId_uniqueIn k r ℓ).injective fun u =>
    ⟨((gkxyId_uniqueIn k r ℓ).bounds u).1, ((gkxyId_uniqueIn k r ℓ).bounds u).2.trans hM⟩

/-! ### Exact cut edges between `V_A` and `V_B` (`k * (2 * b + 1)` edges) -/

/-- Index type of cut edges between `V_A` and `V_B` in `G^k_{x,y}`: for each of the `k` copies,
the bridge `(\bar{c}_A, \bar{c}_B)` plus `b` edges `(f_A^h, t_B^h)` and `b` edges `(t_A^h, f_B^h)`.
-/
abbrev CutEdge (k ℓ : ℕ) : Type :=
  Fin k × (Unit ⊕ Fin (Nat.clog 2 ℓ) ⊕ Fin (Nat.clog 2 ℓ))

/-- Number of cut edges between `V_A` and `V_B` in `G^k_{x,y}`: `k * (2 * ⌈log₂ ℓ⌉ + 1)`. -/
@[expose] def cutSize (k ℓ : ℕ) : ℕ :=
  k * (2 * Nat.clog 2 ℓ + 1)

/-- Explicit bijection `CutEdge k ℓ ≃ Fin (cutSize k ℓ)`. -/
def cutEdgeEquiv (k ℓ : ℕ) : CutEdge k ℓ ≃ Fin (cutSize k ℓ) :=
  let b := Nat.clog 2 ℓ
  let e1 : Unit ⊕ Fin b ⊕ Fin b ≃ Fin (2 * b + 1) :=
    { toFun := fun s =>
        match s with
        | .inl () => ⟨0, by omega⟩
        | .inr (.inl h) => ⟨h.val + 1, by omega⟩
        | .inr (.inr h) => ⟨b + h.val + 1, by omega⟩
      invFun := fun i =>
        if h0 : i.val = 0 then .inl ()
        else if h1 : i.val ≤ b then .inr (.inl ⟨i.val - 1, by omega⟩)
        else .inr (.inr ⟨i.val - b - 1, by omega⟩)
      left_inv := fun s => by
        rcases s with ⟨⟩ | (h | h)
        · simp
        · simp [show h.val + 1 ≤ b by omega]
        · simp [show ¬ b + h.val + 1 ≤ b by omega,
            show b + h.val + 1 - b - 1 = h.val by omega]
      right_inv := fun i => by
        by_cases h0 : i.val = 0
        · apply Fin.ext; simp [h0]
        · by_cases h1 : i.val ≤ b
          · apply Fin.ext; simp [h0, h1]; omega
          · apply Fin.ext; simp [h0, h1]; omega }
  (Equiv.prodCongr (Equiv.refl (Fin k)) e1).trans finProdFinEquiv

/-- Alice-side endpoint of cut edge `e`. -/
@[expose] def cutAlice {k r ℓ : ℕ} : CutEdge k ℓ → GkxyVert k r ℓ
  | (j, .inl ()) => .copy j .cAbar
  | (j, .inr (.inl h)) => .copy j (.fA h)
  | (j, .inr (.inr h)) => .copy j (.tA h)

/-- Bob-side endpoint of cut edge `e`. -/
@[expose] def cutBob {k r ℓ : ℕ} : CutEdge k ℓ → GkxyVert k r ℓ
  | (j, .inl ()) => .copy j .cBbar
  | (j, .inr (.inl h)) => .copy j (.tB h)
  | (j, .inr (.inr h)) => .copy j (.fB h)

private theorem cutAlice_isAlice {k r ℓ : ℕ} (e : CutEdge k ℓ) :
    gkxyIsAlice (cutAlice (r := r) e) = true := by
  rcases e with ⟨j, ⟨⟩ | (h | h)⟩ <;> rfl

private theorem cutBob_isBob {k r ℓ : ℕ} (e : CutEdge k ℓ) :
    gkxyIsAlice (cutBob (r := r) e) = false := by
  rcases e with ⟨j, ⟨⟩ | (h | h)⟩ <;> rfl

private theorem cutEdge_adj {k r ℓ : ℕ} (x y : BitString ℓ) (e : CutEdge k ℓ) :
    (gkxyGraph (k := k) (r := r) x y).Adj (cutAlice e) (cutBob e) := by
  rw [gkxyGraph_adj_cut_iff x y (cutAlice_isAlice e) (cutBob_isBob e)]
  rcases e with ⟨j, ⟨⟩ | (h | h)⟩
  · exact ⟨j, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨j, Or.inr ⟨h, Or.inl ⟨rfl, rfl⟩⟩⟩
  · exact ⟨j, Or.inr ⟨h, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- Lookup the cut edge index `(u, v)` for `u ∈ V_A`, `v ∈ V_B`. -/
@[expose] def cutEdgeOf {k r ℓ : ℕ} : GkxyVert k r ℓ → GkxyVert k r ℓ → Option (CutEdge k ℓ)
  | .copy j₁ .cAbar, .copy j₂ .cBbar => if j₁ = j₂ then some (j₁, .inl ()) else none
  | .copy j₁ (.fA h₁), .copy j₂ (.tB h₂) =>
      if j₁ = j₂ ∧ h₁ = h₂ then some (j₁, .inr (.inl h₁)) else none
  | .copy j₁ (.tA h₁), .copy j₂ (.fB h₂) =>
      if j₁ = j₂ ∧ h₁ = h₂ then some (j₁, .inr (.inr h₁)) else none
  | _, _ => none

private theorem cutEdgeOf_cut {k r ℓ : ℕ} (e : CutEdge k ℓ) :
    cutEdgeOf (cutAlice (r := r) e) (cutBob (r := r) e) = some e := by
  rcases e with ⟨j, ⟨⟩ | (h | h)⟩ <;> simp [cutAlice, cutBob, cutEdgeOf]

private theorem exists_cutEdge_of_adj_cut {k r ℓ : ℕ} {x y : BitString ℓ}
    {u v : GkxyVert k r ℓ} (h : (gkxyGraph (k := k) (r := r) x y).Adj u v)
    (hu : gkxyIsAlice u = true) (hv : gkxyIsAlice v = false) :
    ∃ e : CutEdge k ℓ, cutEdgeOf u v = some e ∧ cutAlice e = u ∧ cutBob e = v := by
  rcases (gkxyGraph_adj_cut_iff x y hu hv).mp h with
    ⟨j, ⟨rfl, rfl⟩ | ⟨b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
  · exact ⟨(j, .inl ()), by simp [cutEdgeOf], rfl, rfl⟩
  · exact ⟨(j, .inr (.inl b)), by simp [cutEdgeOf], rfl, rfl⟩
  · exact ⟨(j, .inr (.inr b)), by simp [cutEdgeOf], rfl, rfl⟩

end PortAndCut

section Simulation

/-! ### Bitstring encoding helpers and `CONGEST`-to-Communication simulation -/

private def packCutMsgs {C B : ℕ} (f : Fin C → BitString B) : BitString (C * B) :=
  fun idx => let p := finProdFinEquiv.symm idx; f p.1 p.2

private def unpackCutMsgs {C B : ℕ} (bs : BitString (C * B)) : Fin C → BitString B :=
  fun e b => bs (finProdFinEquiv (e, b))

private theorem unpackCutMsgs_packCutMsgs {C B : ℕ} (f : Fin C → BitString B) :
    unpackCutMsgs (packCutMsgs f) = f := by
  funext e b
  simp [packCutMsgs, unpackCutMsgs]

private def natToBits : (w : ℕ) → ℕ → BitString w
  | 0, _ => Fin.elim0
  | w + 1, n => Fin.cons (decide (n % 2 = 1)) (natToBits w (n / 2))

private def bitsToNat : (w : ℕ) → BitString w → ℕ
  | 0, _ => 0
  | w + 1, bs => (if bs 0 then 1 else 0) + 2 * bitsToNat w (Fin.tail bs)

private theorem bitsToNat_natToBits (w n : ℕ) (hn : n < 2 ^ w) :
    bitsToNat w (natToBits w n) = n := by
  induction w generalizing n with
  | zero => simp [bitsToNat] at hn ⊢; omega
  | succ w ih =>
    simp only [bitsToNat, natToBits, Fin.cons_zero, Fin.tail_cons]
    have hdiv : n / 2 < 2 ^ w := by
      have : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
      omega
    rw [ih (n / 2) hdiv]
    by_cases hodd : n % 2 = 1 <;> simp [hodd] <;> omega

private def encodeOptFin {ℓ : ℕ} (o : Option (Fin ℓ)) : BitString (Nat.clog 2 ℓ + 1) :=
  match o with
  | none => Fin.cons false (fun _ => false)
  | some i => Fin.cons true (natToBits (Nat.clog 2 ℓ) i.val)

private def decodeOptFin {ℓ : ℕ} (bs : BitString (Nat.clog 2 ℓ + 1)) : Option (Fin ℓ) :=
  if bs 0 then
    let n := bitsToNat (Nat.clog 2 ℓ) (Fin.tail bs)
    if h : n < ℓ then some ⟨n, h⟩ else none
  else none

private theorem decodeOptFin_encodeOptFin {ℓ : ℕ} (o : Option (Fin ℓ)) :
    decodeOptFin (encodeOptFin o) = o := by
  cases o with
  | none => simp [encodeOptFin, decodeOptFin]
  | some i =>
    have hlt : i.val < 2 ^ Nat.clog 2 ℓ := lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by omega) ℓ)
    simp [encodeOptFin, decodeOptFin, bitsToNat_natToBits _ _ hlt, i.isLt]

private theorem portRecv_congr {I S M O : Type*} (P : PortProtocol I S M O)
    (r : ℕ) {d₁ d₂ : ℕ} (hd : d₁ = d₂) {s₁ s₂ : S} (hs : s₁ = s₂)
    {f₁ : Fin d₁ → M} {f₂ : Fin d₂ → M}
    (hf : ∀ i : Fin d₁, f₁ i = f₂ (i.cast hd)) :
    P.recv r d₁ s₁ f₁ = P.recv r d₂ s₂ f₂ := by
  subst hd; subst hs; congr 1; funext i; exact hf i

private theorem portSend_congr {I S M O : Type*} (P : PortProtocol I S M O)
    (r : ℕ) {d₁ d₂ : ℕ} (hd : d₁ = d₂) {s₁ s₂ : S} (hs : s₁ = s₂)
    {p₁ : Fin d₁} {p₂ : Fin d₂} (hp : p₁.val = p₂.val) :
    P.send r d₁ s₁ p₁ = P.send r d₂ s₂ p₂ := by
  subst hd; subst hs; congr 1; exact Fin.ext hp

/-- Alice's outgoing messages across the `cutSize k ℓ` cut edges in round `r`, computed purely from
Alice's input `x` and current Alice-side states `stA`. -/
private noncomputable def aliceCutOutgoing {k r ℓ B : ℕ} {S : Type*}
    (P : CongestProtocol ℕ S B Bool) (rnd : ℕ)
    (stA : GkxyVert k r ℓ → S) (x : BitString ℓ) : Fin (cutSize k ℓ) → BitString B :=
  fun idx =>
    let e := (cutEdgeEquiv k ℓ).symm idx
    let u := cutAlice (r := r) e
    let v := cutBob (r := r) e
    have hadj : (aliceViewGraph (k := k) (r := r) x).Adj u v :=
      cutEdge_adj x (fun _ => false) e
    P.send rnd ((aliceViewGraph x).degree u) (stA u) ((aliceViewPort x).port u ⟨v, hadj⟩)

/-- Bob's outgoing messages across the `cutSize k ℓ` cut edges in round `r`, computed purely from
Bob's input `y` and current Bob-side states `stB`. -/
private noncomputable def bobCutOutgoing {k r ℓ B : ℕ} {S : Type*}
    (P : CongestProtocol ℕ S B Bool) (rnd : ℕ)
    (stB : GkxyVert k r ℓ → S) (y : BitString ℓ) : Fin (cutSize k ℓ) → BitString B :=
  fun idx =>
    let e := (cutEdgeEquiv k ℓ).symm idx
    let u := cutAlice (r := r) e
    let v := cutBob (r := r) e
    have hadj : (bobViewGraph (k := k) (r := r) y).Adj v u :=
      (cutEdge_adj (fun _ => false) y e).symm
    P.send rnd ((bobViewGraph y).degree v) (stB v) ((bobViewPort y).port v ⟨u, hadj⟩)

/-- One round of Alice's local state update on `V_A`, given Bob's cut messages `mBtoA`. -/
private noncomputable def aliceStep {k r ℓ B : ℕ} {S : Type*}
    (P : CongestProtocol ℕ S B Bool) (rnd : ℕ)
    (stA : GkxyVert k r ℓ → S) (mBtoA : Fin (cutSize k ℓ) → BitString B)
    (x : BitString ℓ) : GkxyVert k r ℓ → S :=
  fun u =>
    P.recv rnd ((aliceViewGraph x).degree u) (stA u) fun i =>
      let w := ((aliceViewPort x).port u).symm i
      if gkxyIsAlice w.1 then
        P.send rnd ((aliceViewGraph x).degree w.1) (stA w.1)
          ((aliceViewPort x).port w.1 ⟨u, (show (aliceViewGraph x).Adj u w.1 from w.2).symm⟩)
      else
        match cutEdgeOf u w.1 with
        | some e => mBtoA (cutEdgeEquiv k ℓ e)
        | none => fun _ => false

/-- One round of Bob's local state update on `V_B`, given Alice's cut messages `mAtoB`. -/
private noncomputable def bobStep {k r ℓ B : ℕ} {S : Type*}
    (P : CongestProtocol ℕ S B Bool) (rnd : ℕ)
    (stB : GkxyVert k r ℓ → S) (mAtoB : Fin (cutSize k ℓ) → BitString B)
    (y : BitString ℓ) : GkxyVert k r ℓ → S :=
  fun u =>
    P.recv rnd ((bobViewGraph y).degree u) (stB u) fun i =>
      let w := ((bobViewPort y).port u).symm i
      if !gkxyIsAlice w.1 then
        P.send rnd ((bobViewGraph y).degree w.1) (stB w.1)
          ((bobViewPort y).port w.1 ⟨u, (show (bobViewGraph y).Adj u w.1 from w.2).symm⟩)
      else
        match cutEdgeOf w.1 u with
        | some e => mAtoB (cutEdgeEquiv k ℓ e)
        | none => fun _ => false

/-- Post-simulation protocol (`main.tex:597–600, 657–659`): Alice inspects `a^i` in each copy
`j : Fin k` (all in `V_A`), finds an index `i` (if any) marked as a center with `x i = true`, and
sends those `k` optional indices in `k * (⌈log₂ ℓ⌉ + 1)` bits; Bob checks whether any received
index satisfies `y i = true` and outputs the disjointness decision in `1` bit. -/
private noncomputable def postSimProtocol {k r ℓ : ℕ} {S : Type*}
    (outputFn : S → Bool) (stA : BitString ℓ → GkxyVert k r ℓ → S) :
    Protocol (BitString ℓ) (BitString ℓ) Bool := by
  classical
  let pickCopy : BitString ℓ → Fin k → Option (Fin ℓ) := fun x j =>
    let hits := Finset.univ.filter fun i : Fin ℓ =>
      outputFn (stA x (.copy j (.a i))) = true ∧ x i = true
    if h : hits.Nonempty then some h.choose else none
  let aliceMsg : BitString ℓ → BitString (k * (Nat.clog 2 ℓ + 1)) := fun x =>
    packCutMsgs fun j => encodeOptFin (pickCopy x j)
  exact Protocol.aliceSend (k * (Nat.clog 2 ℓ + 1)) aliceMsg fun bs =>
    let decoded : Fin k → Option (Fin ℓ) := fun j => decodeOptFin (unpackCutMsgs bs j)
    Protocol.bob (fun y =>
      decide (∀ j : Fin k, match decoded j with
        | none => true
        | some i => !y i))
      (Protocol.output false) (Protocol.output true)

private theorem depth_postSimProtocol_le {k r ℓ : ℕ} {S : Type*}
    (outputFn : S → Bool) (stA : BitString ℓ → GkxyVert k r ℓ → S) :
    (postSimProtocol (k := k) (r := r) (ℓ := ℓ) outputFn stA).depth ≤
      k * (Nat.clog 2 ℓ + 1) + 1 := by
  unfold postSimProtocol
  exact Protocol.depth_aliceSend_le fun _ => by simp

/-- Recursive round-by-round simulation of `rem` remaining rounds of `P` starting from round `rnd`
with current Alice/Bob local state tables `stA`, `stB`. -/
private noncomputable def simRounds {k r ℓ B : ℕ} {S : Type*}
    (P : CongestProtocol ℕ S B Bool) :
    (rem : ℕ) → (rnd : ℕ) →
    (BitString ℓ → GkxyVert k r ℓ → S) →
    (BitString ℓ → GkxyVert k r ℓ → S) →
    Protocol (BitString ℓ) (BitString ℓ) Bool
  | 0, _, stA, _ => postSimProtocol P.output stA
  | rem + 1, rnd, stA, stB =>
    Protocol.aliceSend (cutSize k ℓ * B)
      (fun x => packCutMsgs (aliceCutOutgoing P rnd (stA x) x))
      fun bsA =>
        Protocol.bobSend (cutSize k ℓ * B)
          (fun y => packCutMsgs (bobCutOutgoing P rnd (stB y) y))
          fun bsB =>
            let mA := unpackCutMsgs bsA
            let mB := unpackCutMsgs bsB
            simRounds P rem (rnd + 1)
              (fun x => aliceStep P rnd (stA x) mB x)
              (fun y => bobStep P rnd (stB y) mA y)

private theorem depth_simRounds_le {k r ℓ B : ℕ} {S : Type*}
    (P : CongestProtocol ℕ S B Bool) (rem rnd : ℕ)
    (stA stB : BitString ℓ → GkxyVert k r ℓ → S) :
    (simRounds P rem rnd stA stB).depth ≤
      2 * rem * cutSize k ℓ * B + k * (Nat.clog 2 ℓ + 1) + 1 := by
  induction rem generalizing rnd stA stB with
  | zero =>
    simpa [simRounds] using depth_postSimProtocol_le P.output stA
  | succ rem ih =>
    unfold simRounds
    refine (Protocol.depth_aliceSend_le fun _ =>
      Protocol.depth_bobSend_le fun _ => ih (rnd + 1) _ _).trans ?_
    have hmul : 2 * (rem + 1) * cutSize k ℓ * B =
        cutSize k ℓ * B + (cutSize k ℓ * B + 2 * rem * cutSize k ℓ * B) := by ring
    omega

/-- Full two-party communication protocol simulating `T` rounds of a deterministic `B`-bit
`CONGEST` protocol `P` on `G^k_{x,y}` with canonical port numbering `gkxyPortNumbering x y` and
canonical IDs `gkxyId`. -/
noncomputable def simCongestToComm {k r ℓ B : ℕ} {S : Type*}
    (P : CongestProtocol ℕ S B Bool) (T : ℕ) :
    Protocol (BitString ℓ) (BitString ℓ) Bool :=
  simRounds (k := k) (r := r) P T 0
    (fun x u => P.init ((aliceViewGraph x).degree u) (gkxyId u))
    (fun y u => P.init ((bobViewGraph y).degree u) (gkxyId u))

/-- Total communication cost (tree depth) of `simCongestToComm P T`. -/
theorem depth_simCongestToComm_le {k r ℓ B : ℕ} {S : Type*}
    (P : CongestProtocol ℕ S B Bool) (T : ℕ) :
    (simCongestToComm (k := k) (r := r) (ℓ := ℓ) P T).depth ≤
      2 * T * k * (2 * Nat.clog 2 ℓ + 1) * B + k * (Nat.clog 2 ℓ + 1) + 1 := by
  unfold simCongestToComm
  have h := depth_simRounds_le (k := k) (r := r) (ℓ := ℓ) P T 0
    (fun x u => P.init ((aliceViewGraph x).degree u) (gkxyId u))
    (fun y u => P.init ((bobViewGraph y).degree u) (gkxyId u))
  have hmul : 2 * T * cutSize k ℓ * B = 2 * T * k * (2 * Nat.clog 2 ℓ + 1) * B := by
    simp only [cutSize]; ring
  omega

/-- Exact state tracking invariant for `simRounds`: when `stA x` matches `P.state` on `V_A` and
`stB y` matches `P.state` on `V_B` at round `rnd`, the final `postSimProtocol` inspects the exact
round-`(rnd + rem)` states of `P` on `V_A`! -/
private theorem simRounds_run_eq {k r ℓ B : ℕ} {S : Type*}
    (P : CongestProtocol ℕ S B Bool) (x y : BitString ℓ)
    (rem rnd : ℕ) (stA stB : BitString ℓ → GkxyVert k r ℓ → S)
    (hA : ∀ u, gkxyIsAlice u = true →
      stA x u = P.state (gkxyPortNumbering (k := k) (r := r) x y) gkxyId rnd u)
    (hB : ∀ u, gkxyIsAlice u = false →
      stB y u = P.state (gkxyPortNumbering (k := k) (r := r) x y) gkxyId rnd u) :
    ∃ stFinal : BitString ℓ → GkxyVert k r ℓ → S,
      (∀ u, gkxyIsAlice u = true →
        stFinal x u = P.state (gkxyPortNumbering (k := k) (r := r) x y) gkxyId (rnd + rem) u) ∧
      (simRounds P rem rnd stA stB).run x y =
        (postSimProtocol P.output stFinal).run x y := by
  let G := gkxyGraph (k := k) (r := r) x y
  let N := gkxyPortNumbering (k := k) (r := r) x y
  induction rem generalizing rnd stA stB with
  | zero =>
    exact ⟨stA, by simpa using hA, rfl⟩
  | succ rem ih =>
    have hA_next : ∀ u, gkxyIsAlice u = true →
        aliceStep P rnd (stA x) (bobCutOutgoing P rnd (stB y) y) x u =
          P.state N gkxyId (rnd + 1) u := by
      intro u hu
      rw [PortProtocol.state_succ]
      unfold aliceStep
      refine portRecv_congr P rnd (aliceView_degree_eq x y hu).symm (hA u hu) fun i => ?_
      let wA := ((aliceViewPort x).port u).symm i
      let wG := (N.port u).symm (i.cast (aliceView_degree_eq x y hu).symm)
      have hw_eq : wG.1 = wA.1 := by
        have hsym := gkxyPort_symm_alice_val x y hu (i.cast (aliceView_degree_eq x y hu).symm)
        simpa [wG, wA, N] using hsym
      change (if gkxyIsAlice wA.1 then
          P.send rnd ((aliceViewGraph x).degree wA.1) (stA x wA.1)
            ((aliceViewPort x).port wA.1 ⟨u, (show (aliceViewGraph x).Adj u wA.1 from wA.2).symm⟩)
        else
          match cutEdgeOf u wA.1 with
          | some e => bobCutOutgoing P rnd (stB y) y (cutEdgeEquiv k ℓ e)
          | none => fun _ => false) =
        P.send rnd (G.degree wG.1) (P.state N gkxyId rnd wG.1)
          (N.port wG.1 ⟨u, (show G.Adj u wG.1 from wG.2).symm⟩)
      cases hwA : gkxyIsAlice wA.1 with
      | true =>
        simp only [↓reduceIte]
        have hwG : gkxyIsAlice wG.1 = true := hw_eq ▸ hwA
        refine portSend_congr P rnd
          ((aliceView_degree_eq x y hwA).symm.trans (by rw [hw_eq]))
          ((hA wA.1 hwA).trans (congrArg (P.state N gkxyId rnd) hw_eq.symm)) ?_
        have hp := gkxyPort_alice_val x y hwG ⟨u, (show G.Adj u wG.1 from wG.2).symm⟩
        have hsubst : ∀ (a b : GkxyVert k r ℓ) (hab : a = b) (ha : (aliceViewGraph x).Adj a u)
            (hb : (aliceViewGraph x).Adj b u),
            ((aliceViewPort x).port a ⟨u, ha⟩).val = ((aliceViewPort x).port b ⟨u, hb⟩).val := by
          intro a b hab ha hb; subst hab; rfl
        rw [hp]
        exact hsubst wA.1 wG.1 hw_eq.symm (show (aliceViewGraph x).Adj u wA.1 from wA.2).symm _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hwG : gkxyIsAlice wG.1 = false := hw_eq ▸ hwA
        have hadj : G.Adj u wA.1 :=
          (gkxyGraph_adj_eq_of_isAlice x y (fun _ => false) hu wA.1).mpr wA.2
        obtain ⟨e, he_of, heA, heB⟩ := exists_cutEdge_of_adj_cut hadj hu hwA
        rw [he_of]
        dsimp only
        have hbob_e : bobCutOutgoing P rnd (stB y) y (cutEdgeEquiv k ℓ e) =
            P.send rnd ((bobViewGraph y).degree (cutBob (r := r) e)) (stB y (cutBob (r := r) e))
              ((bobViewPort y).port (cutBob (r := r) e)
                ⟨cutAlice (r := r) e, (cutEdge_adj (fun _ => false) y e).symm⟩) := by
          let F : CutEdge k ℓ → BitString B := fun e' =>
            P.send rnd ((bobViewGraph y).degree (cutBob (r := r) e')) (stB y (cutBob (r := r) e'))
              ((bobViewPort y).port (cutBob (r := r) e')
                ⟨cutAlice (r := r) e', (cutEdge_adj (fun _ => false) y e').symm⟩)
          exact congrArg F (Equiv.symm_apply_apply (cutEdgeEquiv k ℓ) e)
        rw [hbob_e]
        have heqB : cutBob (r := r) e = wG.1 := heB.trans hw_eq.symm
        have heqA : cutAlice (r := r) e = u := heA
        refine portSend_congr P rnd (by rw [heqB]; exact (bobView_degree_eq x y hwG).symm)
          (by rw [heqB]; exact hB wG.1 hwG) ?_
        have hp := gkxyPort_bob_val x y hwG ⟨u, (show G.Adj u wG.1 from wG.2).symm⟩
        rw [hp]
        have hsubst : ∀ (a b : GkxyVert k r ℓ) (c d : GkxyVert k r ℓ)
            (hab : a = b) (hcd : c = d)
            (h1 : (bobViewGraph y).Adj a c) (h2 : (bobViewGraph y).Adj b d),
            ((bobViewPort y).port a ⟨c, h1⟩).val = ((bobViewPort y).port b ⟨d, h2⟩).val := by
          intro a b c d hab hcd h1 h2; subst hab; subst hcd; rfl
        exact hsubst (cutBob e) wG.1 (cutAlice e) u heqB heqA _ _
    have hB_next : ∀ u, gkxyIsAlice u = false →
        bobStep P rnd (stB y) (aliceCutOutgoing P rnd (stA x) x) y u =
          P.state N gkxyId (rnd + 1) u := by
      intro u hu
      rw [PortProtocol.state_succ]
      unfold bobStep
      refine portRecv_congr P rnd (bobView_degree_eq x y hu).symm (hB u hu) fun i => ?_
      let wB := ((bobViewPort y).port u).symm i
      let wG := (N.port u).symm (i.cast (bobView_degree_eq x y hu).symm)
      have hw_eq : wG.1 = wB.1 := by
        have hsym := gkxyPort_symm_bob_val x y hu (i.cast (bobView_degree_eq x y hu).symm)
        simpa [wG, wB, N] using hsym
      change (if !gkxyIsAlice wB.1 then
          P.send rnd ((bobViewGraph y).degree wB.1) (stB y wB.1)
            ((bobViewPort y).port wB.1 ⟨u, (show (bobViewGraph y).Adj u wB.1 from wB.2).symm⟩)
        else
          match cutEdgeOf wB.1 u with
          | some e => aliceCutOutgoing P rnd (stA x) x (cutEdgeEquiv k ℓ e)
          | none => fun _ => false) =
        P.send rnd (G.degree wG.1) (P.state N gkxyId rnd wG.1)
          (N.port wG.1 ⟨u, (show G.Adj u wG.1 from wG.2).symm⟩)
      cases hwB : gkxyIsAlice wB.1 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        have hwG : gkxyIsAlice wG.1 = false := hw_eq ▸ hwB
        refine portSend_congr P rnd
          ((bobView_degree_eq x y hwB).symm.trans (by rw [hw_eq]))
          ((hB wB.1 hwB).trans (congrArg (P.state N gkxyId rnd) hw_eq.symm)) ?_
        have hp := gkxyPort_bob_val x y hwG ⟨u, (show G.Adj u wG.1 from wG.2).symm⟩
        have hsubst : ∀ (a b : GkxyVert k r ℓ) (hab : a = b) (ha : (bobViewGraph y).Adj a u)
            (hb : (bobViewGraph y).Adj b u),
            ((bobViewPort y).port a ⟨u, ha⟩).val = ((bobViewPort y).port b ⟨u, hb⟩).val := by
          intro a b hab ha hb; subst hab; rfl
        rw [hp]
        exact hsubst wB.1 wG.1 hw_eq.symm (show (bobViewGraph y).Adj u wB.1 from wB.2).symm _
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hwG : gkxyIsAlice wG.1 = true := hw_eq ▸ hwB
        have hadj : G.Adj wB.1 u :=
          ((gkxyGraph_adj_eq_of_isBob x (fun _ => false) y hu wB.1).mpr wB.2).symm
        obtain ⟨e, he_of, heA, heB⟩ := exists_cutEdge_of_adj_cut hadj hwB hu
        rw [he_of]
        dsimp only
        have halice_e : aliceCutOutgoing P rnd (stA x) x (cutEdgeEquiv k ℓ e) =
            P.send rnd ((aliceViewGraph x).degree (cutAlice (r := r) e))
              (stA x (cutAlice (r := r) e))
              ((aliceViewPort x).port (cutAlice (r := r) e)
                ⟨cutBob (r := r) e, cutEdge_adj x (fun _ => false) e⟩) := by
          let F : CutEdge k ℓ → BitString B := fun e' =>
            P.send rnd ((aliceViewGraph x).degree (cutAlice (r := r) e'))
              (stA x (cutAlice (r := r) e'))
              ((aliceViewPort x).port (cutAlice (r := r) e')
                ⟨cutBob (r := r) e', cutEdge_adj x (fun _ => false) e'⟩)
          exact congrArg F (Equiv.symm_apply_apply (cutEdgeEquiv k ℓ) e)
        rw [halice_e]
        have heqA : cutAlice (r := r) e = wG.1 := heA.trans hw_eq.symm
        have heqB : cutBob (r := r) e = u := heB
        refine portSend_congr P rnd (by rw [heqA]; exact (aliceView_degree_eq x y hwG).symm)
          (by rw [heqA]; exact hA wG.1 hwG) ?_
        have hp := gkxyPort_alice_val x y hwG ⟨u, (show G.Adj u wG.1 from wG.2).symm⟩
        rw [hp]
        have hsubst : ∀ (a b : GkxyVert k r ℓ) (c d : GkxyVert k r ℓ)
            (hab : a = b) (hcd : c = d)
            (h1 : (aliceViewGraph x).Adj a c) (h2 : (aliceViewGraph x).Adj b d),
            ((aliceViewPort x).port a ⟨c, h1⟩).val = ((aliceViewPort x).port b ⟨d, h2⟩).val := by
          intro a b c d hab hcd h1 h2; subst hab; subst hcd; rfl
        exact hsubst (cutAlice e) wG.1 (cutBob e) u heqA heqB _ _
    obtain ⟨stF, hF_st, hF_run⟩ := ih (rnd + 1)
      (fun x' => aliceStep P rnd (stA x') (bobCutOutgoing P rnd (stB y) y) x')
      (fun y' => bobStep P rnd (stB y') (aliceCutOutgoing P rnd (stA x) x) y')
      hA_next hB_next
    refine ⟨stF, by rw [show rnd + (rem + 1) = rnd + 1 + rem by omega]; exact hF_st, ?_⟩
    simp only [simRounds, Protocol.run_aliceSend, Protocol.run_bobSend, unpackCutMsgs_packCutMsgs]
    exact hF_run

/-- **Correctness of `simCongestToComm`**: whenever `P` outputs an `α`-approximate `k`-center
solution (`α < 4 / 3`) on `G^k_{x,y}` in `T` rounds, `(simCongestToComm P T).run x y` equals
`disjointness x y`. -/
theorem simCongestToComm_correct {k r ℓ B : ℕ} {S : Type*} {α : ℝ}
    (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ) (hα : α < 4 / 3)
    (P : CongestProtocol ℕ S B Bool) (T : ℕ) (x y : BitString ℓ)
    (hsol : IsKCenterSolution (graphDistReal (gkxyGraph (k := k) (r := r) x y)) k 1 α
      (portCenters P (gkxyPortNumbering (k := k) (r := r) x y) gkxyId T)) :
    (simCongestToComm (k := k) (r := r) P T).run x y = disjointness x y := by
  classical
  let N := gkxyPortNumbering (k := k) (r := r) x y
  let C := portCenters P N gkxyId T
  have hinitA : ∀ u, gkxyIsAlice u = true →
      P.init ((aliceViewGraph x).degree u) (gkxyId u) = P.state N gkxyId 0 u := fun u hu => by
    rw [PortProtocol.state_zero, aliceView_degree_eq x y hu]
  have hinitB : ∀ u, gkxyIsAlice u = false →
      P.init ((bobViewGraph y).degree u) (gkxyId u) = P.state N gkxyId 0 u := fun u hu => by
    rw [PortProtocol.state_zero, bobView_degree_eq x y hu]
  obtain ⟨stF, hF_st, hF_run⟩ := simRounds_run_eq (k := k) (r := r) P x y T 0
    (fun x u => P.init ((aliceViewGraph x).degree u) (gkxyId u))
    (fun y u => P.init ((bobViewGraph y).degree u) (gkxyId u))
    hinitA hinitB
  rw [Nat.zero_add] at hF_st
  rw [simCongestToComm, hF_run]
  -- Evaluate `postSimProtocol`:
  have hpost :
      (postSimProtocol P.output stF).run x y =
        decide (∀ j : Fin k,
          match (let hits := Finset.univ.filter fun i : Fin ℓ =>
                  P.output (stF x (.copy j (.a i))) = true ∧ x i = true
                if h : hits.Nonempty then some h.choose else none) with
          | none => true
          | some i => !y i) := by
    unfold postSimProtocol
    simp only [Protocol.run_aliceSend, Protocol.run_bob, Protocol.run_output,
      unpackCutMsgs_packCutMsgs, decodeOptFin_encodeOptFin]
    simp
  rw [hpost]
  -- Relate `P.output (stF x (.copy j (.a i))) = true` to `.copy j (.a i) ∈ C`:
  have hmemA : ∀ (j : Fin k) (i : Fin ℓ),
      P.output (stF x (.copy j (.a i))) = true ↔ .copy j (.a i) ∈ C := by
    intro j i
    rw [hF_st (.copy j (.a i)) rfl]
    simp [C, N, mem_portCenters, PortProtocol.run]
  -- Split on whether the post-sim check returns `true` or `false`:
  cases hout : decide (∀ j : Fin k,
      match (let hits := Finset.univ.filter fun i : Fin ℓ =>
              P.output (stF x (.copy j (.a i))) = true ∧ x i = true
            if h : hits.Nonempty then some h.choose else none) with
      | none => true
      | some i => !y i) with
  | false =>
    -- Some copy `j` found `i` with `copy j (a i) ∈ C`, `x i = true`, and `y i = true`!
    simp only [decide_eq_false_iff_not, not_forall] at hout
    rcases hout with ⟨j, hj⟩
    let hits := Finset.univ.filter fun i : Fin ℓ =>
      P.output (stF x (.copy j (.a i))) = true ∧ x i = true
    by_cases hne : hits.Nonempty
    · have hspec := (Finset.mem_filter.mp hne.choose_spec).2
      have hy : y hne.choose = true := by
        cases h : y hne.choose with
        | false =>
          exfalso
          apply hj
          simp [hits, hne, h]
        | true => rfl
      symm
      simp only [disjointness, decide_eq_false_iff_not, not_forall]
      exact ⟨hne.choose, by simp [hspec.2, hy]⟩
    · simp [hits, hne] at hj
  | true =>
    -- No copy `j` produced a witness `(x i = true ∧ y i = true)`. By `claim_lb_one_in_each_copy`,
    -- each copy has at most ONE center in `C`, so no `.copy j (.a i) ∈ C` has `x i ∧ y i`.
    simp only [decide_eq_true_eq] at hout
    obtain ⟨_, hone⟩ := claim_lb_one_in_each_copy hk hℓ (by linarith) x y hsol
    symm
    refine gkxy_disjoint_of_no_common_a hk hℓ hα x y hsol fun j i hiC ⟨hxi, hyi⟩ => ?_
    let hits := Finset.univ.filter fun i' : Fin ℓ =>
      P.output (stF x (.copy j (.a i'))) = true ∧ x i' = true
    have hi_hit : i ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hmemA j i).mpr hiC, hxi⟩
    have hne : hits.Nonempty := ⟨i, hi_hit⟩
    have hspec := (Finset.mem_filter.mp hne.choose_spec).2
    have hchC : .copy j (.a hne.choose) ∈ C := (hmemA j hne.choose).mp hspec.1
    have heq_vert : .copy j (.a hne.choose) = (.copy j (.a i) : GkxyVert k r ℓ) :=
      (hone j).unique ⟨hchC, rfl⟩ ⟨hiC, rfl⟩
    have heq_i : hne.choose = i := by
      injection heq_vert with _ hv
      injection hv
    have hj := hout j
    simp only [hits, hne, ↓reduceDIte, heq_i, hyi, Bool.not_true] at hj
    exact Bool.false_ne_true hj

end Simulation

section MainLowerBounds

/-! ### Theorems 4 and 3 (`main.tex:580–688`) -/

/-- **Theorem 4 (`main.tex:646–688`, parameterized by `(k, ℓ, r)`)**:
Let `k ≥ 1`, `ℓ ≥ 2`, `r : ℕ`, `B : ℕ`, and `α < 4 / 3`. For any public-coin randomized `B`-bit
`CONGEST` protocol `μ` that in `T` rounds computes an `α`-approximate `$k$`-center solution on
every graph `G^k_{x,y}` (`x, y : BitString ℓ`, vertex count
`n = 1 + k * (2 * ℓ + 4 * ⌈log₂ ℓ⌉ + 6) + r`, diameter `≤ 14`) with error probability at most
`1 / 3` (with canonical port numbering `gkxyPortNumbering x y` and unique IDs `gkxyId` in
`{1, ..., n}`), we have
`ℓ ≤ 2 ^ 16 * (2 * T * k * (2 * ⌈log₂ ℓ⌉ + 1) * B + k * (⌈log₂ ℓ⌉ + 1) + 1) + 2 ^ 12`.
Consequently `T = Ω(n / (k^2 * B * log n))` (and `T = Ω(n / (k^2 * log^2 n))` when `B = O(log n)`).
-/
theorem theorem_congest_lower_bound_k_param {k r ℓ B T : ℕ} {S : Type*} {α : ℝ}
    (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ) (hα : α < 4 / 3)
    (μ : RandCongestProtocol ℕ S B Bool)
    (hcorr : ∀ x y : BitString ℓ,
      μ.errorProb (gkxyPortNumbering (k := k) (r := r) x y) gkxyId T
        (fun out => IsKCenterSolution (graphDistReal (gkxyGraph (k := k) (r := r) x y))
          k 1 α (centerSet out)) ≤ 1 / 3) :
    ℓ ≤ 2 ^ 16 * (2 * T * k * (2 * Nat.clog 2 ℓ + 1) * B +
      k * (Nat.clog 2 ℓ + 1) + 1) + 2 ^ 12 := by
  let cost : ℕ := 2 * T * k * (2 * Nat.clog 2 ℓ + 1) * B + k * (Nat.clog 2 ℓ + 1) + 1
  let μComm : PublicCoin (BitString ℓ) (BitString ℓ) Bool :=
    μ.map fun P => simCongestToComm (k := k) (r := r) P T
  have hdepth : μComm.depth ≤ (cost : ℕ∞) := by
    rw [PublicCoin.depth_le_iff]
    intro p hp
    rcases (PMF.mem_support_map_iff _ _ _).mp hp with ⟨P, _, rfl⟩
    exact_mod_cast depth_simCongestToComm_le (k := k) (r := r) (ℓ := ℓ) P T
  have hsolves : μComm.Solves (1 / 3) (fun x y z => disjointness x y = z) Set.univ Set.univ := by
    intro x _ y _
    refine le_trans ?_ (hcorr x y)
    unfold PublicCoin.errorProb Cslib.Probability.PMF.errorProb
    exact RandCongestProtocol.toOuterMeasure_map_le_errorProb μ
      (gkxyPortNumbering (k := k) (r := r) x y) gkxyId T
      (fun P => simCongestToComm (k := k) (r := r) P T)
      (fun P hgood => (simCongestToComm_correct hk hℓ hα P T x y hgood).symm)
  have hcomp : PublicCoin.ecomplexityFun (1 / 3)
      (disjointness : BitString ℓ → BitString ℓ → Bool) ≤ (cost : ℕ∞) :=
    (PublicCoin.ecomplexity_le_depth hsolves).trans hdepth
  have hlb := PublicCoin.le_mul_ecomplexityFun_disjointness_add ℓ
  have hbound : (ℓ : ℕ∞) ≤ ((2 ^ 16 * cost + 2 ^ 12 : ℕ) : ℕ∞) := by
    refine hlb.trans ?_
    calc (2 ^ 16 : ℕ∞) * PublicCoin.ecomplexityFun (1 / 3)
            (disjointness : BitString ℓ → BitString ℓ → Bool) + 2 ^ 12
        ≤ (2 ^ 16 : ℕ∞) * (cost : ℕ∞) + 2 ^ 12 := by gcongr
      _ = ((2 ^ 16 * cost + 2 ^ 12 : ℕ) : ℕ∞) := by push_cast; rfl
  exact_mod_cast hbound

/-- Helper: `Nat.clog 2 m ≤ m` for every `m : ℕ`. -/
private theorem clog_two_le_self (m : ℕ) : Nat.clog 2 m ≤ m := by
  rw [Nat.clog_le_iff_le_pow (by omega)]
  exact Nat.lt_two_pow_self.le

/-- **Theorem 4 (`main.tex:646–688`, exact-`n` form for all `n ≥ 1 + 18 * k`)**:
For every `k ≥ 1`, every graph size `n ≥ 1 + 18 * k`, every bandwidth `B`, and every `α < 4 / 3`,
there is a family of connected `n`-vertex graphs of diameter `≤ 14` (on `GkxyVert k r ℓ` with
`ℓ = (n - 1 - 6 * k) / (6 * k) ≥ 2` and `Fintype.card = n`) with unique IDs in `{1, ..., n}` such
that any public-coin randomized `B`-bit `CONGEST` protocol achieving `α`-approximate `$k$`-center
with error `≤ 1 / 3` in `T` rounds satisfies
`n ≤ 1 + 12 * k + 6 * k * (2 ^ 16 * (2 * T * k * (2 * ⌈log₂ n⌉ + 1) * B + k * (⌈log₂ n⌉ + 1) + 1)`
`+ 2 ^ 12)`,
hence `T = Ω(n / (k^2 * B * log n))` (and `T = Ω(n / (k^2 * log^2 n))` for `B = O(log n)`). -/
theorem theorem_congest_lower_bound_k {k n B T : ℕ} {S : Type*} {α : ℝ}
    (hk : 1 ≤ k) (hn : 1 + 18 * k ≤ n) (hα : α < 4 / 3)
    (μ : RandCongestProtocol ℕ S B Bool)
    (hcorr : ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite],
      G.Connected → Fintype.card V = n → G.diam ≤ 14 →
      ∀ (N : PortNumbering G) (id : V → ℕ), UniqueIdIn n id →
        μ.errorProb N id T
          (fun out => IsKCenterSolution (graphDistReal G) k 1 α (centerSet out)) ≤ 1 / 3) :
    n ≤ 1 + 12 * k +
      6 * k * (2 ^ 16 * (2 * T * k * (2 * Nat.clog 2 n + 1) * B +
        k * (Nat.clog 2 n + 1) + 1) + 2 ^ 12) := by
  let ℓ : ℕ := (n - 1 - 6 * k) / (6 * k)
  have h6k_pos : 0 < 6 * k := by omega
  have hℓ_ge2 : 2 ≤ ℓ := by
    dsimp only [ℓ]
    rw [Nat.le_div_iff_mul_le h6k_pos]
    omega
  have hℓ_le_n : ℓ ≤ n := by
    have : ℓ * (6 * k) ≤ n - 1 - 6 * k := Nat.div_mul_le_self _ _
    have : ℓ ≤ ℓ * (6 * k) := Nat.le_mul_of_pos_right ℓ h6k_pos
    omega
  have hbase_le : 1 + k * (2 * ℓ + 4 * Nat.clog 2 ℓ + 6) ≤ n := by
    have hcl : Nat.clog 2 ℓ ≤ ℓ := clog_two_le_self ℓ
    have hmul : 6 * k * ℓ ≤ n - 1 - 6 * k := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    have h1 : k * (2 * ℓ + 4 * Nat.clog 2 ℓ + 6) ≤ k * (6 * ℓ + 6) :=
      Nat.mul_le_mul_left k (by omega)
    have h2 : k * (6 * ℓ + 6) = 6 * k * ℓ + 6 * k := by ring
    omega
  let r : ℕ := n - (1 + k * (2 * ℓ + 4 * Nat.clog 2 ℓ + 6))
  have hcard : Fintype.card (GkxyVert k r ℓ) = n := by
    rw [card_gkxyVert]
    dsimp only [r]
    omega
  have hid : UniqueIdIn n (gkxyId (k := k) (r := r) (ℓ := ℓ)) := by
    rw [← hcard]; exact gkxyId_uniqueIn k r ℓ
  have hlb := theorem_congest_lower_bound_k_param (r := r) hk hℓ_ge2 hα μ fun x y => by
    have hcd := gkxyGraph_connected_and_diam (k := k) (r := r) hk hℓ_ge2 x y
    exact hcorr (gkxyGraph x y) hcd.1 hcard hcd.2 (gkxyPortNumbering x y) gkxyId hid
  have hclog_mono : Nat.clog 2 ℓ ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hℓ_le_n
  have hlb_n : ℓ ≤ 2 ^ 16 * (2 * T * k * (2 * Nat.clog 2 n + 1) * B +
      k * (Nat.clog 2 n + 1) + 1) + 2 ^ 12 := by
    refine hlb.trans ?_
    gcongr
  have hn_le_ℓ : n ≤ 1 + 12 * k + 6 * k * ℓ := by
    have hdiv : n - 1 - 6 * k < (ℓ + 1) * (6 * k) := by
      have h1 : n - 1 - 6 * k < ℓ * (6 * k) + 6 * k := Nat.lt_div_mul_add h6k_pos
      have h2 : ℓ * (6 * k) + 6 * k = (ℓ + 1) * (6 * k) := by ring
      omega
    have hmul : (ℓ + 1) * (6 * k) = 6 * k * ℓ + 6 * k := by ring
    omega
  have hstep : 6 * k * ℓ ≤
      6 * k * (2 ^ 16 * (2 * T * k * (2 * Nat.clog 2 n + 1) * B +
        k * (Nat.clog 2 n + 1) + 1) + 2 ^ 12) :=
    Nat.mul_le_mul_left (6 * k) hlb_n
  omega

/-- Private-coin randomized version of **Theorem 4 (`main.tex:646–688`)**: follows immediately via
`PrivateRandCongestProtocol.errorProb_toPublicCoin`. -/
theorem theorem_congest_lower_bound_k_private {k n a B T : ℕ} {S : Type*} {α : ℝ}
    (hk : 1 ≤ k) (hn : 1 + 18 * k ≤ n) (hα : α < 4 / 3)
    (P : PrivateRandCongestProtocol a ℕ S B Bool)
    (hcorr : ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite],
      G.Connected → Fintype.card V = n → G.diam ≤ 14 →
      ∀ (N : PortNumbering G) (id : V → ℕ), UniqueIdIn n id →
        P.errorProb N id T
          (fun out => IsKCenterSolution (graphDistReal G) k 1 α (centerSet out)) ≤ 1 / 3) :
    n ≤ 1 + 12 * k +
      6 * k * (2 ^ 16 * (2 * T * k * (2 * Nat.clog 2 n + 1) * B +
        k * (Nat.clog 2 n + 1) + 1) + 2 ^ 12) := by
  let ℓ : ℕ := (n - 1 - 6 * k) / (6 * k)
  have h6k_pos : 0 < 6 * k := by omega
  have hℓ_ge2 : 2 ≤ ℓ := by
    dsimp only [ℓ]; rw [Nat.le_div_iff_mul_le h6k_pos]; omega
  have hℓ_le_n : ℓ ≤ n := by
    have : ℓ * (6 * k) ≤ n - 1 - 6 * k := Nat.div_mul_le_self _ _
    have : ℓ ≤ ℓ * (6 * k) := Nat.le_mul_of_pos_right ℓ h6k_pos
    omega
  have hbase_le : 1 + k * (2 * ℓ + 4 * Nat.clog 2 ℓ + 6) ≤ n := by
    have hcl : Nat.clog 2 ℓ ≤ ℓ := clog_two_le_self ℓ
    have hmul : 6 * k * ℓ ≤ n - 1 - 6 * k := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    have h1 : k * (2 * ℓ + 4 * Nat.clog 2 ℓ + 6) ≤ k * (6 * ℓ + 6) :=
      Nat.mul_le_mul_left k (by omega)
    have h2 : k * (6 * ℓ + 6) = 6 * k * ℓ + 6 * k := by ring
    omega
  let r : ℕ := n - (1 + k * (2 * ℓ + 4 * Nat.clog 2 ℓ + 6))
  have hcard : Fintype.card (GkxyVert k r ℓ) = n := by
    rw [card_gkxyVert]; dsimp only [r]; omega
  have hid : UniqueIdIn n (gkxyId (k := k) (r := r) (ℓ := ℓ)) := by
    rw [← hcard]; exact gkxyId_uniqueIn k r ℓ
  let μ : RandCongestProtocol ℕ S B Bool := P.toPublicCoin (gkxyId (k := k) (r := r) (ℓ := ℓ))
  have hlb := theorem_congest_lower_bound_k_param (r := r) hk hℓ_ge2 hα μ fun x y => by
    have hcd := gkxyGraph_connected_and_diam (k := k) (r := r) hk hℓ_ge2 x y
    rw [P.errorProb_toPublicCoin (gkxyPortNumbering x y) gkxyId hid.injective T]
    exact hcorr (gkxyGraph x y) hcd.1 hcard hcd.2 (gkxyPortNumbering x y) gkxyId hid
  have hclog_mono : Nat.clog 2 ℓ ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hℓ_le_n
  have hlb_n : ℓ ≤ 2 ^ 16 * (2 * T * k * (2 * Nat.clog 2 n + 1) * B +
      k * (Nat.clog 2 n + 1) + 1) + 2 ^ 12 := hlb.trans (by gcongr)
  have hn_le_ℓ : n ≤ 1 + 12 * k + 6 * k * ℓ := by
    have hdiv : n - 1 - 6 * k < (ℓ + 1) * (6 * k) := by
      have h1 : n - 1 - 6 * k < ℓ * (6 * k) + 6 * k := Nat.lt_div_mul_add h6k_pos
      have h2 : ℓ * (6 * k) + 6 * k = (ℓ + 1) * (6 * k) := by ring
      omega
    have hmul : (ℓ + 1) * (6 * k) = 6 * k * ℓ + 6 * k := by ring
    omega
  have hstep := Nat.mul_le_mul_left (6 * k) hlb_n
  omega

/-- Deterministic version of **Theorem 4 (`main.tex:646–688`)**: immediate corollary via
`PMF.pure P` (zero error probability). -/
theorem theorem_congest_lower_bound_k_det {k n B T : ℕ} {S : Type*} {α : ℝ}
    (hk : 1 ≤ k) (hn : 1 + 18 * k ≤ n) (hα : α < 4 / 3)
    (P : CongestProtocol ℕ S B Bool)
    (hcorr : ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite],
      G.Connected → Fintype.card V = n → G.diam ≤ 14 →
      ∀ (N : PortNumbering G) (id : V → ℕ), UniqueIdIn n id →
        IsKCenterSolution (graphDistReal G) k 1 α (portCenters P N id T)) :
    n ≤ 1 + 12 * k +
      6 * k * (2 ^ 16 * (2 * T * k * (2 * Nat.clog 2 n + 1) * B +
        k * (Nat.clog 2 n + 1) + 1) + 2 ^ 12) := by
  refine theorem_congest_lower_bound_k hk hn hα (PMF.pure P)
    fun G _ hconn hcard hdiam N id hid => ?_
  have hgood := hcorr G hconn hcard hdiam N id hid
  rw [RandCongestProtocol.errorProb_pure_of_good P N id T hgood]
  norm_num

/-- **Theorem 3 (`thm:lb-for-1-cntr`, `main.tex:580–625`)**:
For every `n ≥ 19`, bandwidth `B`, and approximation factor `α < 4 / 3`, any public-coin
randomized `B`-bit `CONGEST` protocol solving `α`-approximate `$1$`-center on all connected
`n`-vertex graphs of diameter `≤ 14` with error `≤ 1 / 3` in `T` rounds satisfies
`n ≤ 13 + 6 * (2 ^ 16 * (2 * T * (2 * ⌈log₂ n⌉ + 1) * B + (⌈log₂ n⌉ + 1) + 1) + 2 ^ 12)`,
hence `T = Ω(n / (B * log n))` (and `T = Ω(n / log^2 n)` when `B = O(log n)`). -/
theorem theorem_congest_lower_bound_one {n B T : ℕ} {S : Type*} {α : ℝ}
    (hn : 19 ≤ n) (hα : α < 4 / 3)
    (μ : RandCongestProtocol ℕ S B Bool)
    (hcorr : ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite],
      G.Connected → Fintype.card V = n → G.diam ≤ 14 →
      ∀ (N : PortNumbering G) (id : V → ℕ), UniqueIdIn n id →
        μ.errorProb N id T
          (fun out => IsKCenterSolution (graphDistReal G) 1 1 α (centerSet out)) ≤ 1 / 3) :
    n ≤ 13 + 6 * (2 ^ 16 * (2 * T * (2 * Nat.clog 2 n + 1) * B +
      (Nat.clog 2 n + 1) + 1) + 2 ^ 12) := by
  have h := theorem_congest_lower_bound_k (k := 1) le_rfl (by omega) hα μ hcorr
  simpa using h

/-- Private-coin randomized version of **Theorem 3 (`thm:lb-for-1-cntr`)**. -/
theorem theorem_congest_lower_bound_one_private {n a B T : ℕ} {S : Type*} {α : ℝ}
    (hn : 19 ≤ n) (hα : α < 4 / 3)
    (P : PrivateRandCongestProtocol a ℕ S B Bool)
    (hcorr : ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite],
      G.Connected → Fintype.card V = n → G.diam ≤ 14 →
      ∀ (N : PortNumbering G) (id : V → ℕ), UniqueIdIn n id →
        P.errorProb N id T
          (fun out => IsKCenterSolution (graphDistReal G) 1 1 α (centerSet out)) ≤ 1 / 3) :
    n ≤ 13 + 6 * (2 ^ 16 * (2 * T * (2 * Nat.clog 2 n + 1) * B +
      (Nat.clog 2 n + 1) + 1) + 2 ^ 12) := by
  have h := theorem_congest_lower_bound_k_private (k := 1) le_rfl (by omega) hα P hcorr
  simpa using h

/-- Deterministic version of **Theorem 3 (`thm:lb-for-1-cntr`)**. -/
theorem theorem_congest_lower_bound_one_det {n B T : ℕ} {S : Type*} {α : ℝ}
    (hn : 19 ≤ n) (hα : α < 4 / 3)
    (P : CongestProtocol ℕ S B Bool)
    (hcorr : ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite],
      G.Connected → Fintype.card V = n → G.diam ≤ 14 →
      ∀ (N : PortNumbering G) (id : V → ℕ), UniqueIdIn n id →
        IsKCenterSolution (graphDistReal G) 1 1 α (portCenters P N id T)) :
    n ≤ 13 + 6 * (2 ^ 16 * (2 * T * (2 * Nat.clog 2 n + 1) * B +
      (Nat.clog 2 n + 1) + 1) + 2 ^ 12) := by
  have h := theorem_congest_lower_bound_k_det (k := 1) le_rfl (by omega) hα P hcorr
  simpa using h

end MainLowerBounds

end Papers.arxiv_2407_18031
