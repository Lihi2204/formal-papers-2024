module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, Rachel Yun Zhang, "List
   Decoding Bounds for Binary Codes with Noiseless Feedback", arXiv:2410.01951 (v1),
   https://arxiv.org/abs/2410.01951. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.Ring.Defs

/-!
# Binary List-Decodable Feedback Codes and Coin-Game Dynamics

This module defines deterministic binary list-decodable error-correcting codes with noiseless
feedback and the two-player `(ℓ, r; K, n)` coin game between Bob and Eve, together with the
sequential game-tree winning predicate `EveWinsIn`, prefix extension against adaptive Bob
strategies, and subgame restriction along coin embeddings.

## Main declarations

* `Papers.arxiv_2410_01951.FeedbackEncoder`, `Papers.arxiv_2410_01951.FeedbackProtocol`,
  `Papers.arxiv_2410_01951.FeedbackCode`: deterministic binary feedback encoding schemes,
  list-decoding protocols, and families indexed by message length `k`.
* `Papers.arxiv_2410_01951.IsListDecodableProtocol`,
  `Papers.arxiv_2410_01951.IsListFeedbackCode`,
  `Papers.arxiv_2410_01951.IsAsymptoticListFeedbackCode`: `(ℓ, r)`-list decodability of single
  protocols and protocol families.
* `Papers.arxiv_2410_01951.stepPos`, `Papers.arxiv_2410_01951.playCoinGame`,
  `Papers.arxiv_2410_01951.BobWinsCoinGame`, `Papers.arxiv_2410_01951.EveWinsCoinGame`,
  `Papers.arxiv_2410_01951.EveWinsIn`: coin-game board evolution and winning conditions.

## Source correspondence

* `coingame.tex:5-14` (`(ℓ, r)`-List Decodable Feedback Code) → `FeedbackEncoder`,
  `FeedbackProtocol`, `FeedbackCode`, `IsListDecodableProtocol`, `IsListFeedbackCode`
* `coingame.tex:21-25` (`(ℓ, r; K, n)`-Coin Game) → `stepPos`, `playCoinGame`, `EveWinsAtEnd`,
  `BobWinsAtEnd`, `EveWinsCoinGame`, `BobWinsCoinGame`, `EveWinsIn`
-/

public section

namespace Papers.arxiv_2410_01951

open Finset

/-! ### Section 1: Binary Feedback Codes and List Decodability -/

/-- A deterministic binary feedback encoding scheme for `k`-bit messages over `rounds` channel
uses. In round `t`, Alice observes her message `x : Fin k → Bool` and the noiseless feedback prefix
`Fin t.val → Bool` of bits received by Bob in earlier rounds, and transmits a single bit. -/
@[ext]
structure FeedbackEncoder (k : ℕ) where
  /-- Number `n` of forward bit transmissions in the protocol. -/
  rounds : ℕ
  /-- Deterministic next-bit encoding map given Alice's message and prior received bits. -/
  encode : (Fin k → Bool) → (t : Fin rounds) → (Fin t.val → Bool) → Bool

/-- A deterministic binary feedback list-decoding protocol for `k`-bit messages, pairing a
`FeedbackEncoder` with Bob's final list-decoding function on the received `n`-bit transcript. -/
@[ext]
structure FeedbackProtocol (k : ℕ) extends FeedbackEncoder k where
  /-- Bob's output candidate list computed from the `rounds`-bit received transcript. -/
  decode : (Fin rounds → Bool) → List (Fin k → Bool)

/-- A family `{π_k}_{k ∈ ℕ}` of binary feedback list-decoding protocols indexed by input bit-length
`k`. -/
@[ext]
structure FeedbackCode where
  /-- The protocol used for `k`-bit messages. -/
  protocol : ∀ k : ℕ, FeedbackProtocol k

/-- Number of bit flips indicated by an adversarial flip vector `flips : Fin n → Bool`. -/
def flipCount {n : ℕ} (flips : Fin n → Bool) : ℕ :=
  #{t : Fin n | flips t = true}

theorem flipCount_def {n : ℕ} (flips : Fin n → Bool) :
    flipCount flips = #{t : Fin n | flips t = true} := by rfl

@[simp]
theorem flipCount_false (n : ℕ) : flipCount (fun _ : Fin n ↦ false) = 0 := by
  simp [flipCount]

/-- Transcript of bits received by Bob when Alice encodes `x` under `E` and the adversary flips
round `t` precisely when `flips t = true`. -/
def receivedTranscript {k : ℕ} (E : FeedbackEncoder k) (x : Fin k → Bool)
    (flips : Fin E.rounds → Bool) (t : Fin E.rounds) : Bool :=
  bne (E.encode x t (fun s : Fin t.val ↦
    receivedTranscript E x flips ⟨s.val, s.isLt.trans t.isLt⟩)) (flips t)
termination_by t.val

theorem receivedTranscript_apply {k : ℕ} (E : FeedbackEncoder k) (x : Fin k → Bool)
    (flips : Fin E.rounds → Bool) (t : Fin E.rounds) :
    receivedTranscript E x flips t =
      bne (E.encode x t (fun s : Fin t.val ↦
        receivedTranscript E x flips ⟨s.val, s.isLt.trans t.isLt⟩)) (flips t) := by
  rw [receivedTranscript]

/-- Number of rounds in which a candidate message `x` disagrees with a received transcript `y`, i.e.
the number of adversarial bit flips required for Bob to observe `y` if Alice's input were `x`. -/
def corruptionCount {k : ℕ} (E : FeedbackEncoder k) (x : Fin k → Bool)
    (y : Fin E.rounds → Bool) : ℕ :=
  #{t : Fin E.rounds |
    E.encode x t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) ≠ y t}

theorem corruptionCount_def {k : ℕ} (E : FeedbackEncoder k) (x : Fin k → Bool)
    (y : Fin E.rounds → Bool) :
    corruptionCount E x y =
      #{t : Fin E.rounds |
        E.encode x t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) ≠ y t} := by rfl

@[simp]
theorem corruptionCount_receivedTranscript {k : ℕ} (E : FeedbackEncoder k) (x : Fin k → Bool)
    (flips : Fin E.rounds → Bool) :
    corruptionCount E x (receivedTranscript E x flips) = flipCount flips := by
  unfold corruptionCount flipCount
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and]
  rw [receivedTranscript_apply]
  cases E.encode x t (fun s ↦ receivedTranscript E x flips ⟨s.val, s.isLt.trans t.isLt⟩) <;>
    cases flips t <;> decide

/-- Flip vector forcing Bob to observe target transcript `y` when Alice's message is `x`. -/
def flipsForTranscript {k : ℕ} (E : FeedbackEncoder k) (x : Fin k → Bool)
    (y : Fin E.rounds → Bool) (t : Fin E.rounds) : Bool :=
  bne (E.encode x t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)) (y t)

@[simp]
theorem receivedTranscript_flipsForTranscript {k : ℕ} (E : FeedbackEncoder k) (x : Fin k → Bool)
    (y : Fin E.rounds → Bool) :
    receivedTranscript E x (flipsForTranscript E x y) = y := by
  funext t
  induction h : t.val using Nat.strong_induction_on generalizing t with
  | _ m ih =>
    subst h
    rw [receivedTranscript_apply, flipsForTranscript]
    have hprefix :
        (fun s : Fin t.val ↦
          receivedTranscript E x (flipsForTranscript E x y) ⟨s.val, s.isLt.trans t.isLt⟩) =
        (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) := by
      funext s
      exact ih s.val s.isLt ⟨s.val, s.isLt.trans t.isLt⟩ rfl
    rw [hprefix]
    cases E.encode x t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) <;>
      cases y t <;> rfl

@[simp]
theorem flipCount_flipsForTranscript {k : ℕ} (E : FeedbackEncoder k) (x : Fin k → Bool)
    (y : Fin E.rounds → Bool) :
    flipCount (flipsForTranscript E x y) = corruptionCount E x y := by
  rw [← corruptionCount_receivedTranscript E x (flipsForTranscript E x y),
    receivedTranscript_flipsForTranscript]

/-- A single `k`-bit feedback protocol `π` is `(ℓ, r)`-list decodable if Bob always outputs a list
of size at most `ℓ` and `x` lies in Bob's output list whenever at most `r * n` forward bits are
flipped. -/
def IsListDecodableProtocol {k : ℕ} (ℓ : ℕ) (r : ℝ) (π : FeedbackProtocol k) : Prop :=
  (∀ y : Fin π.rounds → Bool, (π.decode y).length ≤ ℓ) ∧
    ∀ (x : Fin k → Bool) (flips : Fin π.rounds → Bool),
      (flipCount flips : ℝ) ≤ r * (π.rounds : ℝ) →
        x ∈ π.decode (receivedTranscript π.toFeedbackEncoder x flips)

theorem isListDecodableProtocol_def {k : ℕ} (ℓ : ℕ) (r : ℝ) (π : FeedbackProtocol k) :
    IsListDecodableProtocol ℓ r π =
      ((∀ y : Fin π.rounds → Bool, (π.decode y).length ≤ ℓ) ∧
        ∀ (x : Fin k → Bool) (flips : Fin π.rounds → Bool),
          (flipCount flips : ℝ) ≤ r * (π.rounds : ℝ) →
            x ∈ π.decode (receivedTranscript π.toFeedbackEncoder x flips)) := by rfl

@[simp]
theorem isListDecodableProtocol_iff {k : ℕ} {ℓ : ℕ} {r : ℝ} {π : FeedbackProtocol k} :
    IsListDecodableProtocol ℓ r π ↔
      (∀ y : Fin π.rounds → Bool, (π.decode y).length ≤ ℓ) ∧
        ∀ (x : Fin k → Bool) (flips : Fin π.rounds → Bool),
          (flipCount flips : ℝ) ≤ r * (π.rounds : ℝ) →
            x ∈ π.decode (receivedTranscript π.toFeedbackEncoder x flips) := by rfl

/-- Transcript characterization of `(ℓ, r)`-list decodability in terms of `corruptionCount`. -/
theorem isListDecodableProtocol_iff_corruptionCount {k : ℕ} {ℓ : ℕ} {r : ℝ}
    {π : FeedbackProtocol k} :
    IsListDecodableProtocol ℓ r π ↔
      (∀ y : Fin π.rounds → Bool, (π.decode y).length ≤ ℓ) ∧
        ∀ (x : Fin k → Bool) (y : Fin π.rounds → Bool),
          (corruptionCount π.toFeedbackEncoder x y : ℝ) ≤ r * (π.rounds : ℝ) →
            x ∈ π.decode y := by
  rw [isListDecodableProtocol_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y hcorr ↦ ?_, fun h x flips hflips ↦ ?_⟩
  · have := h x (flipsForTranscript π.toFeedbackEncoder x y) (by simpa using hcorr)
    simpa using this
  · exact h x (receivedTranscript π.toFeedbackEncoder x flips) (by simpa using hflips)

/-- Monotonicity of `(ℓ, r)`-list decodability in the error radius `r`. -/
theorem IsListDecodableProtocol.mono_radius {k : ℕ} {ℓ : ℕ} {r₁ r₂ : ℝ} {π : FeedbackProtocol k}
    (h : IsListDecodableProtocol ℓ r₂ π) (hr : r₁ ≤ r₂) :
    IsListDecodableProtocol ℓ r₁ π := by
  rw [isListDecodableProtocol_iff] at h ⊢
  refine ⟨h.1, fun x flips hflips ↦ h.2 x flips (hflips.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)

/-- Exact-length-`ℓ` list-decodability is equivalent to at-most-`ℓ` list-decodability for every
list size `ℓ`, by padding shorter lists with a default message. -/
theorem exists_exact_length_decoder_iff {k ℓ : ℕ} {r : ℝ} (E : FeedbackEncoder k) :
    (∃ decode : (Fin E.rounds → Bool) → List (Fin k → Bool),
      (∀ y, (decode y).length = ℓ) ∧
        ∀ x flips, (flipCount flips : ℝ) ≤ r * (E.rounds : ℝ) →
          x ∈ decode (receivedTranscript E x flips)) ↔
      ∃ decode : (Fin E.rounds → Bool) → List (Fin k → Bool),
        IsListDecodableProtocol ℓ r ⟨E, decode⟩ := by
  constructor
  · rintro ⟨decode, hlen, hmem⟩
    exact ⟨decode, isListDecodableProtocol_iff.mpr ⟨fun y ↦ (hlen y).le, hmem⟩⟩
  · rintro ⟨decode, hdec⟩
    obtain ⟨hlen, hmem⟩ := isListDecodableProtocol_iff.mp hdec
    refine ⟨fun y ↦ decode y ++ List.replicate (ℓ - (decode y).length) (fun _ ↦ false),
      fun y ↦ ?_, fun x flips hflips ↦ List.mem_append_left _ (hmem x flips hflips)⟩
    have hly : (decode y).length ≤ ℓ := hlen y
    simp only [List.length_append, List.length_replicate]
    omega

/-- An online adaptive adversary observes Alice's current sent bit and the prior received bits in
each round and decides whether to flip the current bit. -/
abbrev OnlineAdversary (n : ℕ) : Type :=
  (t : Fin n) → Bool → (Fin t.val → Bool) → Bool

/-- `(ℓ, r)`-list decodability against arbitrary online adaptive adversaries is equivalent to
`IsListDecodableProtocol`, since every online execution realizes a flip vector and every flip vector
is a memoryless online adversary. -/
theorem isListDecodableProtocol_iff_online {k ℓ : ℕ} {r : ℝ} {π : FeedbackProtocol k} :
    IsListDecodableProtocol ℓ r π ↔
      (∀ y : Fin π.rounds → Bool, (π.decode y).length ≤ ℓ) ∧
        ∀ (x : Fin k → Bool) (adv : OnlineAdversary π.rounds) (flips : Fin π.rounds → Bool),
          (∀ t : Fin π.rounds,
            let prev : Fin t.val → Bool := fun s ↦
              receivedTranscript π.toFeedbackEncoder x flips ⟨s.val, s.isLt.trans t.isLt⟩
            flips t = adv t (π.encode x t prev) prev) →
          (flipCount flips : ℝ) ≤ r * (π.rounds : ℝ) →
            x ∈ π.decode (receivedTranscript π.toFeedbackEncoder x flips) := by
  rw [isListDecodableProtocol_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h x _ flips _ hflips ↦ h x flips hflips, fun h x flips hf ↦ ?_⟩
  exact h x (fun t _ _ ↦ flips t) flips (fun _ ↦ rfl) hf

/-- A family `C : FeedbackCode` is an `(ℓ, r)`-list feedback code if for every message length
`k ∈ ℕ`, the protocol `C.protocol k` is `(ℓ, r)`-list decodable. -/
def IsListFeedbackCode (ℓ : ℕ) (r : ℝ) (C : FeedbackCode) : Prop :=
  ∀ k : ℕ, IsListDecodableProtocol ℓ r (C.protocol k)

theorem isListFeedbackCode_def (ℓ : ℕ) (r : ℝ) (C : FeedbackCode) :
    IsListFeedbackCode ℓ r C = ∀ k : ℕ, IsListDecodableProtocol ℓ r (C.protocol k) := by rfl

@[simp]
theorem isListFeedbackCode_iff {ℓ : ℕ} {r : ℝ} {C : FeedbackCode} :
    IsListFeedbackCode ℓ r C ↔ ∀ k : ℕ, IsListDecodableProtocol ℓ r (C.protocol k) := by rfl

/-- Asymptotic variant requiring `(ℓ, r)`-list decodability for all sufficiently large `k`. -/
def IsAsymptoticListFeedbackCode (ℓ : ℕ) (r : ℝ) (C : FeedbackCode) : Prop :=
  ∃ k₀ : ℕ, ∀ k ≥ k₀, IsListDecodableProtocol ℓ r (C.protocol k)

theorem isAsymptoticListFeedbackCode_def (ℓ : ℕ) (r : ℝ) (C : FeedbackCode) :
    IsAsymptoticListFeedbackCode ℓ r C =
      (∃ k₀ : ℕ, ∀ k ≥ k₀, IsListDecodableProtocol ℓ r (C.protocol k)) := by rfl

@[simp]
theorem isAsymptoticListFeedbackCode_iff {ℓ : ℕ} {r : ℝ} {C : FeedbackCode} :
    IsAsymptoticListFeedbackCode ℓ r C ↔
      ∃ k₀ : ℕ, ∀ k ≥ k₀, IsListDecodableProtocol ℓ r (C.protocol k) := by rfl

theorem IsListFeedbackCode.toAsymptotic {ℓ : ℕ} {r : ℝ} {C : FeedbackCode}
    (h : IsListFeedbackCode ℓ r C) : IsAsymptoticListFeedbackCode ℓ r C :=
  ⟨0, fun k _ ↦ h k⟩

/-! ### Section 2: The Coin Game and Sequential Strategies -/

/-- Initial coin-game board on `K` coins, with all coins at position `0`. -/
def initPos (K : ℕ) : Fin K → ℕ := fun _ ↦ 0

@[simp]
theorem initPos_apply (K : ℕ) (x : Fin K) : initPos K x = 0 := by rfl

/-- Single-round coin-game update: Bob partitions `Fin K` into `(S, Sᶜ)` and Eve chooses whether to
increment `S` (`choice = true`) or `Sᶜ` (`choice = false`) by `1`. -/
def stepPos {K : ℕ} (pos : Fin K → ℕ) (S : Finset (Fin K)) (choice : Bool) (x : Fin K) : ℕ :=
  pos x + if decide (x ∈ S) == choice then 1 else 0

@[simp]
theorem stepPos_true {K : ℕ} (pos : Fin K → ℕ) (S : Finset (Fin K)) (x : Fin K) :
    stepPos pos S true x = pos x + if x ∈ S then 1 else 0 := by
  simp [stepPos]

@[simp]
theorem stepPos_false {K : ℕ} (pos : Fin K → ℕ) (S : Finset (Fin K)) (x : Fin K) :
    stepPos pos S false x = pos x + if x ∉ S then 1 else 0 := by
  by_cases hx : x ∈ S <;> simp [stepPos, hx]

theorem le_stepPos {K : ℕ} (pos : Fin K → ℕ) (S : Finset (Fin K)) (choice : Bool) (x : Fin K) :
    pos x ≤ stepPos pos S choice x :=
  Nat.le_add_right _ _

theorem stepPos_le_succ {K : ℕ} (pos : Fin K → ℕ) (S : Finset (Fin K)) (choice : Bool)
    (x : Fin K) : stepPos pos S choice x ≤ pos x + 1 := by
  unfold stepPos
  split_ifs <;> omega

theorem sum_stepPos_true {K : ℕ} (pos : Fin K → ℕ) (S : Finset (Fin K)) :
    ∑ x : Fin K, stepPos pos S true x = (∑ x : Fin K, pos x) + S.card := by
  simp [sum_add_distrib]

theorem sum_stepPos_false {K : ℕ} (pos : Fin K → ℕ) (S : Finset (Fin K)) :
    ∑ x : Fin K, stepPos pos S false x = (∑ x : Fin K, pos x) + (K - S.card) := by
  have htot : (∑ x : Fin K, stepPos pos S true x) + (∑ x : Fin K, stepPos pos S false x) =
      (∑ x : Fin K, pos x) + (∑ x : Fin K, pos x) + K := by
    rw [← sum_add_distrib]
    have hcongr : (∑ x : Fin K, (stepPos pos S true x + stepPos pos S false x)) =
        ∑ x : Fin K, (pos x + pos x + 1) := by
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ S <;> simp [hx] <;> omega
    rw [hcongr, sum_add_distrib, sum_add_distrib]
    simp
  have hle : S.card ≤ K := by simpa using S.card_le_univ
  have htrue := sum_stepPos_true pos S
  omega

/-- A deterministic adaptive Bob strategy in an `n`-round coin game on `K` coins specifies a subset
`S_t ⊆ Fin K` at each round `t` given Eve's prior choices. -/
abbrev BobStrategy (K n : ℕ) : Type :=
  (t : Fin n) → (Fin t.val → Bool) → Finset (Fin K)

/-- Board trajectory `pos_0, ..., pos_n` produced by Bob strategy `bob` and Eve choice sequence
`choices : Fin n → Bool`. -/
def playCoinGame {K n : ℕ} (bob : BobStrategy K n) (choices : Fin n → Bool) :
    Fin (n + 1) → Fin K → ℕ :=
  Fin.induction (initPos K) fun t prevPos ↦
    stepPos prevPos (bob t (fun s ↦ choices ⟨s.val, s.isLt.trans t.isLt⟩)) (choices t)

@[simp]
theorem playCoinGame_zero {K n : ℕ} (bob : BobStrategy K n) (choices : Fin n → Bool) :
    playCoinGame bob choices 0 = initPos K := by
  simp [playCoinGame]

@[simp]
theorem playCoinGame_castSucc_succ {K n : ℕ} (bob : BobStrategy K n) (choices : Fin n → Bool)
    (t : Fin n) :
    playCoinGame bob choices t.succ =
      stepPos (playCoinGame bob choices t.castSucc)
        (bob t (fun s ↦ choices ⟨s.val, s.isLt.trans t.isLt⟩)) (choices t) := by
  simp [playCoinGame]

/-- Eve's terminal winning condition in the `(ℓ, r; K, n)` coin game: at least `ℓ + 1` coins have
position at most `r * n`. -/
def EveWinsAtEnd {K : ℕ} (ℓ : ℕ) (r : ℝ) (n : ℕ) (pos : Fin K → ℕ) : Prop :=
  ℓ + 1 ≤ #{x : Fin K | (pos x : ℝ) ≤ r * (n : ℝ)}

/-- Bob's terminal winning condition in the `(ℓ, r; K, n)` coin game: at most `ℓ` coins have
position at most `r * n`. -/
def BobWinsAtEnd {K : ℕ} (ℓ : ℕ) (r : ℝ) (n : ℕ) (pos : Fin K → ℕ) : Prop :=
  #{x : Fin K | (pos x : ℝ) ≤ r * (n : ℝ)} ≤ ℓ

theorem eveWinsAtEnd_def {K : ℕ} (ℓ : ℕ) (r : ℝ) (n : ℕ) (pos : Fin K → ℕ) :
    EveWinsAtEnd ℓ r n pos = (ℓ + 1 ≤ #{x : Fin K | (pos x : ℝ) ≤ r * (n : ℝ)}) := by rfl

theorem bobWinsAtEnd_def {K : ℕ} (ℓ : ℕ) (r : ℝ) (n : ℕ) (pos : Fin K → ℕ) :
    BobWinsAtEnd ℓ r n pos = (#{x : Fin K | (pos x : ℝ) ≤ r * (n : ℝ)} ≤ ℓ) := by rfl

@[simp]
theorem not_bobWinsAtEnd_iff {K : ℕ} {ℓ : ℕ} {r : ℝ} {n : ℕ} {pos : Fin K → ℕ} :
    ¬ BobWinsAtEnd ℓ r n pos ↔ EveWinsAtEnd ℓ r n pos := by
  simp only [BobWinsAtEnd, EveWinsAtEnd, not_le]
  omega

@[simp]
theorem not_eveWinsAtEnd_iff {K : ℕ} {ℓ : ℕ} {r : ℝ} {n : ℕ} {pos : Fin K → ℕ} :
    ¬ EveWinsAtEnd ℓ r n pos ↔ BobWinsAtEnd ℓ r n pos := by
  simp only [BobWinsAtEnd, EveWinsAtEnd, not_le]
  omega

/-- Bob wins the `(ℓ, r; K, n)` coin game with strategy `bob` if Bob wins at round `n` against every
sequence of Eve choices. -/
def BobWinsCoinGame {K n : ℕ} (ℓ : ℕ) (r : ℝ) (bob : BobStrategy K n) : Prop :=
  ∀ choices : Fin n → Bool, BobWinsAtEnd ℓ r n (playCoinGame bob choices (Fin.last n))

/-- Eve wins against Bob strategy `bob` in the `(ℓ, r; K, n)` coin game if there exists a sequence
of Eve choices reaching `EveWinsAtEnd ℓ r n` at round `n`. -/
def EveWinsCoinGame {K n : ℕ} (ℓ : ℕ) (r : ℝ) (bob : BobStrategy K n) : Prop :=
  ∃ choices : Fin n → Bool, EveWinsAtEnd ℓ r n (playCoinGame bob choices (Fin.last n))

theorem bobWinsCoinGame_def {K n : ℕ} (ℓ : ℕ) (r : ℝ) (bob : BobStrategy K n) :
    BobWinsCoinGame ℓ r bob =
      ∀ choices : Fin n → Bool, BobWinsAtEnd ℓ r n (playCoinGame bob choices (Fin.last n)) := by
  rfl

theorem eveWinsCoinGame_def {K n : ℕ} (ℓ : ℕ) (r : ℝ) (bob : BobStrategy K n) :
    EveWinsCoinGame ℓ r bob =
      ∃ choices : Fin n → Bool, EveWinsAtEnd ℓ r n (playCoinGame bob choices (Fin.last n)) := by
  rfl

@[simp]
theorem not_bobWinsCoinGame_iff {K n : ℕ} {ℓ : ℕ} {r : ℝ} {bob : BobStrategy K n} :
    ¬ BobWinsCoinGame ℓ r bob ↔ EveWinsCoinGame ℓ r bob := by
  simp [BobWinsCoinGame, EveWinsCoinGame]

/-- Sequential game-tree predicate stating that from current board `pos`, Eve has an adaptive
strategy over `rem` remaining rounds ensuring terminal predicate `P` against every adaptive Bob
partition choice in every remaining round. -/
def EveWinsIn {K : ℕ} : ℕ → (Fin K → ℕ) → ((Fin K → ℕ) → Prop) → Prop
  | 0, pos, P => P pos
  | rem + 1, pos, P =>
      ∀ S : Finset (Fin K),
        EveWinsIn rem (stepPos pos S true) P ∨ EveWinsIn rem (stepPos pos S false) P

@[simp]
theorem eveWinsIn_zero {K : ℕ} (pos : Fin K → ℕ) (P : (Fin K → ℕ) → Prop) :
    EveWinsIn 0 pos P ↔ P pos := by rfl

@[simp]
theorem eveWinsIn_succ {K : ℕ} (rem : ℕ) (pos : Fin K → ℕ) (P : (Fin K → ℕ) → Prop) :
    EveWinsIn (rem + 1) pos P ↔
      ∀ S : Finset (Fin K),
        EveWinsIn rem (stepPos pos S true) P ∨ EveWinsIn rem (stepPos pos S false) P := by rfl

theorem EveWinsIn.mono {K : ℕ} {rem : ℕ} {pos : Fin K → ℕ} {P Q : (Fin K → ℕ) → Prop}
    (h : EveWinsIn rem pos P) (hPQ : ∀ p, P p → Q p) : EveWinsIn rem pos Q := by
  induction rem generalizing pos with
  | zero => exact hPQ pos h
  | succ rem ih =>
    intro S
    exact (h S).imp (fun h1 ↦ ih h1) (fun h2 ↦ ih h2)

theorem EveWinsIn.trans {K : ℕ} {r₁ r₂ : ℕ} {pos : Fin K → ℕ} {Q P : (Fin K → ℕ) → Prop}
    (h₁ : EveWinsIn r₁ pos Q) (h₂ : ∀ pos', Q pos' → EveWinsIn r₂ pos' P) :
    EveWinsIn (r₁ + r₂) pos P := by
  induction r₁ generalizing pos with
  | zero =>
    simpa using h₂ pos h₁
  | succ r₁ ih =>
    rw [Nat.succ_add, eveWinsIn_succ]
    intro S
    exact (h₁ S).imp (fun h ↦ ih h) (fun h ↦ ih h)

private lemma exists_extension_aux {K : ℕ} :
    ∀ (rem m : ℕ) (bob : BobStrategy K (m + rem)) (prefixChoices : Fin m → Bool)
      {P : (Fin K → ℕ) → Prop},
      EveWinsIn rem (playCoinGame (n := m)
        (fun t hist ↦ bob ⟨t.val, by omega⟩ hist) prefixChoices (Fin.last m)) P →
      ∃ choices : Fin (m + rem) → Bool,
        (∀ t : Fin m, choices ⟨t.val, by omega⟩ = prefixChoices t) ∧
          P (playCoinGame bob choices (Fin.last (m + rem)))
  | 0, m, bob, prefixChoices, _, hEve =>
    ⟨prefixChoices, fun _ ↦ rfl, hEve⟩
  | rem + 1, m, bob, prefixChoices, P, hEve => by
    classical
    let pos₀ := playCoinGame (n := m)
      (fun t hist ↦ bob ⟨t.val, by omega⟩ hist) prefixChoices (Fin.last m)
    let S₀ := bob ⟨m, by omega⟩ prefixChoices
    let nextChoice : Bool := decide (EveWinsIn rem (stepPos pos₀ S₀ true) P)
    let prefix' : Fin (m + 1) → Bool := fun s ↦
      if hs : s.val < m then prefixChoices ⟨s.val, hs⟩ else nextChoice
    have hplay_step :
        playCoinGame (n := m + 1) (fun t hist ↦ bob ⟨t.val, by omega⟩ hist) prefix'
          (Fin.last (m + 1)) =
        stepPos pos₀ S₀ nextChoice := by
      have hcongr :
          ∀ u : Fin (m + 1),
            playCoinGame (n := m + 1) (fun t hist ↦ bob ⟨t.val, by omega⟩ hist) prefix'
              u.castSucc =
            playCoinGame (n := m) (fun t hist ↦ bob ⟨t.val, by omega⟩ hist) prefixChoices u := by
        intro u
        induction u using Fin.induction with
        | zero => simp
        | succ u ihu =>
          rw [Fin.castSucc_succ, playCoinGame_castSucc_succ, playCoinGame_castSucc_succ, ihu]
          have hhist :
              (fun s : Fin u.val ↦ prefix' ⟨s.val, by omega⟩) =
              (fun s : Fin u.val ↦ prefixChoices ⟨s.val, s.isLt.trans u.isLt⟩) := by
            funext s
            simp [prefix', s.isLt.trans u.isLt]
          have hcur : prefix' u.castSucc = prefixChoices u := by
            simp [prefix', u.isLt]
          simp [hhist, hcur]
      rw [← Fin.succ_last m, playCoinGame_castSucc_succ, hcongr (Fin.last m)]
      have hhist :
          (fun s : Fin m ↦ prefix' ⟨s.val, by omega⟩) = prefixChoices := by
        funext s
        simp [prefix', s.isLt]
      have hcur : prefix' (Fin.last m) = nextChoice := by
        simp [prefix']
      simp [pos₀, S₀, hhist, hcur]
    have hEve' : EveWinsIn rem
        (playCoinGame (n := m + 1) (fun t hist ↦ bob ⟨t.val, by omega⟩ hist) prefix'
          (Fin.last (m + 1))) P := by
      rw [hplay_step]
      by_cases ht : EveWinsIn rem (stepPos pos₀ S₀ true) P
      · have hnc : nextChoice = true := decide_eq_true ht
        rw [hnc]
        exact ht
      · have hnc : nextChoice = false := decide_eq_false ht
        rw [hnc]
        exact (hEve S₀).resolve_left ht
    have hm_assoc : m + (rem + 1) = (m + 1) + rem := by omega
    let bob' : BobStrategy K ((m + 1) + rem) := fun t hist ↦ bob (t.cast hm_assoc.symm) hist
    obtain ⟨choices', hpre', hP'⟩ := exists_extension_aux rem (m + 1) bob' prefix' hEve'
    refine ⟨fun t ↦ choices' (t.cast hm_assoc), fun t ↦ ?_, ?_⟩
    · have ht := hpre' ⟨t.val, by omega⟩
      simpa [prefix', t.isLt] using ht
    · have hcast : ∀ (u : ℕ) (hu₁ : u < m + (rem + 1) + 1) (hu₂ : u < (m + 1) + rem + 1),
          playCoinGame bob (fun t ↦ choices' (t.cast hm_assoc)) ⟨u, hu₁⟩ =
          playCoinGame bob' choices' ⟨u, hu₂⟩ := by
        intro u
        induction u with
        | zero =>
          intro _ _
          rfl
        | succ u ihu =>
          intro hu₁ hu₂
          have hs₁ : (⟨u, by omega⟩ : Fin (m + (rem + 1))).succ = ⟨u + 1, hu₁⟩ := rfl
          have hs₂ : (⟨u, by omega⟩ : Fin ((m + 1) + rem)).succ = ⟨u + 1, hu₂⟩ := rfl
          rw [← hs₁, ← hs₂, playCoinGame_castSucc_succ, playCoinGame_castSucc_succ]
          change stepPos (playCoinGame bob _ ⟨u, _⟩) _ _ =
            stepPos (playCoinGame bob' _ ⟨u, _⟩) _ _
          rw [ihu (by omega) (by omega)]
          rfl
      rw [show Fin.last (m + (rem + 1)) = ⟨m + (rem + 1), by omega⟩ from rfl,
        hcast (m + (rem + 1)) (by omega) (by omega)]
      convert hP' using 2
      ext
      simp [hm_assoc]

/-- Any `EveWinsIn (n - m)` strategy starting from a partially played `m`-round board extends the
`m`-round prefix choices to a full `n`-round sequence against any adaptive `BobStrategy K n`. -/
theorem EveWinsIn.exists_extension {K n m : ℕ} (hm : m ≤ n) (bob : BobStrategy K n)
    (prefixChoices : Fin m → Bool) {P : (Fin K → ℕ) → Prop}
    (hEve : EveWinsIn (n - m)
      (playCoinGame (n := m)
        (fun t hist ↦ bob ⟨t.val, t.isLt.trans_le hm⟩ hist) prefixChoices (Fin.last m)) P) :
    ∃ choices : Fin n → Bool,
      (∀ t : Fin m, choices ⟨t.val, t.isLt.trans_le hm⟩ = prefixChoices t) ∧
        P (playCoinGame bob choices (Fin.last n)) := by
  obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hsub : m + rem - m = rem := Nat.add_sub_cancel_left m rem
  rw [hsub] at hEve
  exact exists_extension_aux rem m bob prefixChoices hEve

/-- Specialization of `EveWinsIn.exists_extension` at `m = 0`. -/
theorem EveWinsIn.exists_choices {K n : ℕ} (bob : BobStrategy K n) {P : (Fin K → ℕ) → Prop}
    (hEve : EveWinsIn n (initPos K) P) :
    ∃ choices : Fin n → Bool, P (playCoinGame bob choices (Fin.last n)) := by
  obtain ⟨choices, _, hP⟩ := hEve.exists_extension (Nat.zero_le n) bob Fin.elim0
  exact ⟨choices, hP⟩

/-- Restriction of a strategy on a subgame of `K'` embedded coins `emb : Fin K' ↪ Fin K` lifts to
the full `K`-coin game while keeping every coin's growth bounded by `rem`. -/
theorem EveWinsIn.lift_embedding {K' K rem : ℕ} (emb : Fin K' ↪ Fin K) (pos : Fin K → ℕ)
    {Q : (Fin K' → ℕ) → Prop} (hsub : EveWinsIn rem (pos ∘ emb) Q) :
    EveWinsIn rem pos (fun finalPos ↦
      Q (finalPos ∘ emb) ∧ ∀ x : Fin K, finalPos x ≤ pos x + rem) := by
  induction rem generalizing pos with
  | zero =>
    exact ⟨hsub, fun x ↦ by simp⟩
  | succ rem ih =>
    intro S
    let S' : Finset (Fin K') := univ.filter fun j ↦ emb j ∈ S
    have hcomp : ∀ choice : Bool,
        (stepPos pos S choice) ∘ emb = stepPos (pos ∘ emb) S' choice := by
      intro choice
      funext j
      cases choice <;> simp [Function.comp, S']
    rcases hsub S' with ht | hf
    · left
      rw [← hcomp true] at ht
      refine (ih (stepPos pos S true) ht).mono fun finalPos h ↦ ⟨h.1, fun x ↦ ?_⟩
      have h1 := h.2 x
      have h2 := stepPos_le_succ pos S true x
      omega
    · right
      rw [← hcomp false] at hf
      refine (ih (stepPos pos S false) hf).mono fun finalPos h ↦ ⟨h.1, fun x ↦ ?_⟩
      have h1 := h.2 x
      have h2 := stepPos_le_succ pos S false x
      omega

end Papers.arxiv_2410_01951
