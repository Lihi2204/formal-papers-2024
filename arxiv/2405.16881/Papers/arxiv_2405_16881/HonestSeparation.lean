module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Dektiarev, Nikolay Vereshchagin,
   "Half-duplex communication complexity with adversary can be less than the classical
   communication complexity", arXiv:2405.16881, https://arxiv.org/abs/2405.16881, DOI:
   https://doi.org/10.4213/sm10159e. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.HalfDuplexProtocol
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators

/-!
# Separation of Honest-Adversary Half-Duplex Complexity from Classical Complexity

Total-function separation between deterministic half-duplex communication complexity against an
honest adversary and deterministic classical communication complexity:

1. **Five-element alphabet and $3$-round honest protocol**: `HonestInput`, `honestDecode`,
   `honestSepFun : HonestInput × HonestInput → Fin 3`, and the depth-$3$ protocol
   `honestSepProtocol` computing `some ∘ honestSepFun` against every honest adversary while
   failing against a malicious adversary (`not_computesMalicious_honestSepProtocol`).
2. **Ten-element cross-fooling set and exact classical complexity $4$**: `honestFoolingFinset`
   (`card_honestFoolingFinset`, `isCrossFoolingSet_honestFoolingFinset`), impossibility of
   depth-$3$ classical trees (`not_hasClassicalComplexity_honestSepFun_three`), explicit depth-$4$
   classical tree `honestClassicalTree`, and the single-copy separation `honestSepFun_separation`
   (`classicalComplexity = 4`, `honestHalfDuplexComplexity ≤ 3`).
3. **$n$-fold direct product and linear asymptotic gap**: `honestSepPower n`, sequential
   $3n$-round honest half-duplex upper bound (`honestHalfDuplexComplexity_honestSepPower_le`),
   sequential $4n$-bit classical tree `honestPowerTree n`, $10^n$-element cross-fooling set
   `honestPowerFoolingFinset n`, and linear logarithmic lower bound `honestSepPower_separation`
   (`n * log₂ 10 ≤ classicalComplexity` vs `honestHalfDuplexComplexity ≤ 3 * n`).

## Main declarations

* `Papers.arxiv_2405_16881.HonestInput`
* `Papers.arxiv_2405_16881.honestDecode`
* `Papers.arxiv_2405_16881.honestSepFun`
* `Papers.arxiv_2405_16881.honestSepProtocol`
* `Papers.arxiv_2405_16881.honestFoolingFinset`
* `Papers.arxiv_2405_16881.honestClassicalTree`
* `Papers.arxiv_2405_16881.honestSepFun_separation`
* `Papers.arxiv_2405_16881.exists_total_classical_four_honestHalfDuplex_le_three`
* `Papers.arxiv_2405_16881.honestSepPower`
* `Papers.arxiv_2405_16881.honestPowerFoolingFinset`
* `Papers.arxiv_2405_16881.honestSepPower_separation`
* `Papers.arxiv_2405_16881.linear_gap_honestSepPower`
* `Papers.arxiv_2405_16881.honestHalfDuplexComplexity_lt_classicalComplexity_honestSepPower`

## Source correspondence

`main-eng.tex` (`arXiv:2405.16881`, lines 941–1106).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_16881

open CommunicationComplexity

/-! ### Five-Element Input Alphabet and 2–3-Transcript Decoder -/

/-- Five-element input alphabet $\{r, 00, 01, 10, 11\}$ for the honest-adversary separation
protocol, where `r` instructs the player to listen in round $1$ and `b00`, `b01`, `b10`, `b11`
encode two-bit inputs whose first bit is transmitted in round $1$. -/
inductive HonestInput where
  /-- Special listening symbol $r$ selecting `receive` in round $1$. -/
  | r
  /-- Two-bit symbol $00$ (`false`, `false`). -/
  | b00
  /-- Two-bit symbol $01$ (`false`, `true`). -/
  | b01
  /-- Two-bit symbol $10$ (`true`, `false`). -/
  | b10
  /-- Two-bit symbol $11$ (`true`, `true`). -/
  | b11
  deriving DecidableEq, Repr

/-- Default inhabitant `r` of `HonestInput`. -/
instance instInhabitedHonestInput : Inhabited HonestInput := ⟨.r⟩

/-- Explicit finite enumeration of all five symbols in `HonestInput`. -/
instance instFintypeHonestInput : Fintype HonestInput where
  elems := {.r, .b00, .b01, .b10, .b11}
  complete x := by cases x <;> decide

/-- The alphabet `HonestInput` has cardinality $5$. -/
@[simp] theorem card_honestInput : Fintype.card HonestInput = 5 := by decide

/-- Two-bit payload of a non-`r` symbol in `HonestInput`, returning `none` on `r`. -/
def HonestInput.bits? : HonestInput → Option (Bool × Bool)
  | .r => none | .b00 => some (false, false) | .b01 => some (false, true)
  | .b10 => some (true, false) | .b11 => some (true, true)

lemma HonestInput.bits?_def (x : HonestInput) : x.bits? = match x with
  | .r => none | .b00 => some (false, false) | .b01 => some (false, true)
  | .b10 => some (true, false) | .b11 => some (true, true) := by cases x <;> rfl
@[simp] lemma HonestInput.bits?_r : HonestInput.r.bits? = none := by rfl
@[simp] lemma HonestInput.bits?_b00 : HonestInput.b00.bits? = some (false, false) := by rfl
@[simp] lemma HonestInput.bits?_b01 : HonestInput.b01.bits? = some (false, true) := by rfl
@[simp] lemma HonestInput.bits?_b10 : HonestInput.b10.bits? = some (true, false) := by rfl
@[simp] lemma HonestInput.bits?_b11 : HonestInput.b11.bits? = some (true, true) := by rfl

/-- Round-$1$ half-duplex action chosen from `x : HonestInput`: `receive` on `r`, `send false` on
`b00` or `b01`, and `send true` on `b10` or `b11`. -/
def honestRound1Action : HonestInput → HalfDuplexAction
  | .r => .receive | .b00 | .b01 => .send false | .b10 | .b11 => .send true

lemma honestRound1Action_def (x : HonestInput) : honestRound1Action x = match x with
  | .r => .receive | .b00 | .b01 => .send false | .b10 | .b11 => .send true := by cases x <;> rfl
@[simp] lemma honestRound1Action_r : honestRound1Action .r = .receive := by rfl
@[simp] lemma honestRound1Action_b00 : honestRound1Action .b00 = .send false := by rfl
@[simp] lemma honestRound1Action_b01 : honestRound1Action .b01 = .send false := by rfl
@[simp] lemma honestRound1Action_b10 : honestRound1Action .b10 = .send true := by rfl
@[simp] lemma honestRound1Action_b11 : honestRound1Action .b11 = .send true := by rfl

/-- Second bit of a two-bit symbol in `HonestInput` (defaulting to `false` on `r`). -/
def honestSecondBit : HonestInput → Bool
  | .r | .b00 | .b10 => false | .b01 | .b11 => true

lemma honestSecondBit_def (x : HonestInput) : honestSecondBit x = match x with
  | .r | .b00 | .b10 => false | .b01 | .b11 => true := by cases x <;> rfl
@[simp] lemma honestSecondBit_r : honestSecondBit .r = false := by rfl
@[simp] lemma honestSecondBit_b00 : honestSecondBit .b00 = false := by rfl
@[simp] lemma honestSecondBit_b01 : honestSecondBit .b01 = true := by rfl
@[simp] lemma honestSecondBit_b10 : honestSecondBit .b10 = false := by rfl
@[simp] lemma honestSecondBit_b11 : honestSecondBit .b11 = true := by rfl

/-- Underlying Boolean bit carried by an observed `HalfDuplexEvent`. -/
def eventBit : HalfDuplexEvent → Bool
  | .sent b => b | .received b => b

lemma eventBit_def (e : HalfDuplexEvent) :
    eventBit e = match e with | .sent b => b | .received b => b := by cases e <;> rfl
@[simp] lemma eventBit_sent (b : Bool) : eventBit (.sent b) = b := by rfl
@[simp] lemma eventBit_received (b : Bool) : eventBit (.received b) = b := by rfl

/-- Bit transmitted by a player during their classical forwarding round (round $2$ for Bob,
round $3$ for Alice) given input `x` and round-$1$ event `e₁`: forward `eventBit e₁` when `x = r`,
and send `honestSecondBit x` otherwise. -/
def honestForwardBit (x : HonestInput) (e₁ : HalfDuplexEvent) : Bool :=
  match x with
  | .r => eventBit e₁ | .b00 | .b01 | .b10 | .b11 => honestSecondBit x

lemma honestForwardBit_def (x : HonestInput) (e₁ : HalfDuplexEvent) :
    honestForwardBit x e₁ = match x with
      | .r => eventBit e₁ | .b00 | .b01 | .b10 | .b11 => honestSecondBit x := by cases x <;> rfl
@[simp] lemma honestForwardBit_r (e₁ : HalfDuplexEvent) :
    honestForwardBit .r e₁ = eventBit e₁ := by rfl

/-- Decoder mapping the 2–3-transcript `(b₂, b₃)` to `Fin 3`, identifying `00` and `11` to `0` and
sending `01 ↦ 1` and `10 ↦ 2`. -/
def honestDecode : Bool → Bool → Fin 3
  | false, false => 0 | false, true => 1 | true, false => 2 | true, true => 0

lemma honestDecode_def (b₂ b₃ : Bool) : honestDecode b₂ b₃ = match b₂, b₃ with
  | false, false => 0 | false, true => 1
  | true, false => 2 | true, true => 0 := by cases b₂ <;> cases b₃ <;> rfl
@[simp] lemma honestDecode_false_false : honestDecode false false = 0 := by rfl
@[simp] lemma honestDecode_false_true : honestDecode false true = 1 := by rfl
@[simp] lemma honestDecode_true_false : honestDecode true false = 2 := by rfl
@[simp] lemma honestDecode_true_true : honestDecode true true = 0 := by rfl

/-! ### The $5 \times 5$ Separation Function and $3$-Round Honest Half-Duplex Protocol -/

/-- Total function $f : \{r, 00, 01, 10, 11\}^2 \to \mathrm{Fin}\,3$ obtained by applying
`honestDecode` to the 2–3-transcript of the honest half-duplex protocol. -/
def honestSepFun (p : HonestInput × HonestInput) : Fin 3 :=
  match p.1.bits?, p.2.bits? with
  | none, none => 0
  | some (a₁, a₂), none => honestDecode a₁ a₂
  | none, some (b₁, b₂) => honestDecode b₂ b₁
  | some (_, a₂), some (_, b₂) => honestDecode b₂ a₂

lemma honestSepFun_def (p : HonestInput × HonestInput) :
    honestSepFun p = match p.1.bits?, p.2.bits? with
      | none, none => 0 | some (a₁, a₂), none => honestDecode a₁ a₂
      | none, some (b₁, b₂) => honestDecode b₂ b₁
      | some (_, a₂), some (_, b₂) => honestDecode b₂ a₂ := by rfl
@[simp] lemma honestSepFun_r_r : honestSepFun (.r, .r) = 0 := by rfl

/-- Explicit $5 \times 5$ value matrix of `honestSepFun` along `[r, b00, b01, b10, b11]`. -/
theorem honestSepFun_matrix :
    ([.r, .b00, .b01, .b10, .b11] : List HonestInput).map
      (fun x ↦ ([.r, .b00, .b01, .b10, .b11] : List HonestInput).map
        (fun y ↦ honestSepFun (x, y))) =
      [[0, 0, 2, 1, 0], [0, 0, 2, 0, 2], [1, 1, 0, 1, 0],
       [2, 0, 2, 0, 2], [0, 1, 0, 1, 0]] := by rfl

/-- Alice's $3$-round half-duplex tree: choose `honestRound1Action` in round $1$, `receive` in
round $2$, `send (honestForwardBit x e₁)` in round $3$, and decode `(e₂, e₃)`. -/
def honestAliceTree : HalfDuplexTree HonestInput (Fin 3) :=
  .node honestRound1Action fun e₁ ↦ .node (fun _ ↦ .receive) fun e₂ ↦
    .node (fun x ↦ .send (honestForwardBit x e₁)) fun e₃ ↦
      .leaf (honestDecode (eventBit e₂) (eventBit e₃))

lemma honestAliceTree_def : honestAliceTree = .node honestRound1Action fun e₁ ↦
  .node (fun _ ↦ .receive) fun e₂ ↦ .node (fun x ↦ .send (honestForwardBit x e₁)) fun e₃ ↦
    .leaf (honestDecode (eventBit e₂) (eventBit e₃)) := by rfl

/-- Alice's tree `honestAliceTree` has round depth $3$. -/
@[simp] theorem honestAliceTree_depth : honestAliceTree.depth = 3 := by rfl

/-- Bob's $3$-round half-duplex tree: choose `honestRound1Action` in round $1$,
`send (honestForwardBit y e₁)` in round $2$, `receive` in round $3$, and decode `(e₂, e₃)`. -/
def honestBobTree : HalfDuplexTree HonestInput (Fin 3) :=
  .node honestRound1Action fun e₁ ↦
    .node (fun y ↦ .send (honestForwardBit y e₁)) fun e₂ ↦
      .node (fun _ ↦ .receive) fun e₃ ↦ .leaf (honestDecode (eventBit e₂) (eventBit e₃))

lemma honestBobTree_def : honestBobTree = .node honestRound1Action fun e₁ ↦
  .node (fun y ↦ .send (honestForwardBit y e₁)) fun e₂ ↦
    .node (fun _ ↦ .receive) fun e₃ ↦ .leaf (honestDecode (eventBit e₂) (eventBit e₃)) := by rfl

/-- Bob's tree `honestBobTree` has round depth $3$. -/
@[simp] theorem honestBobTree_depth : honestBobTree.depth = 3 := by rfl

/-- Three-round half-duplex protocol computing `honestSepFun` against every honest adversary. -/
def honestSepProtocol : HalfDuplexProtocol HonestInput HonestInput (Fin 3) (Fin 3) where
  alice := honestAliceTree
  bob := honestBobTree

lemma honestSepProtocol_def : honestSepProtocol = ⟨honestAliceTree, honestBobTree⟩ := by rfl

/-- The half-duplex protocol `honestSepProtocol` has worst-case round depth $3$. -/
@[simp] theorem honestSepProtocol_depth : honestSepProtocol.depth = 3 := by rfl

/-- The $3$-round protocol `honestSepProtocol` computes `some ∘ honestSepFun` against every honest
adversary. -/
theorem honestSepProtocol_computesHonest :
    honestSepProtocol.ComputesHonest (some ∘ honestSepFun) := by
  rw [HalfDuplexProtocol.computesHonest_iff]
  have hall : ∀ x y : HonestInput,
      honestSepProtocol.alice.alwaysOutputsHonest (honestSepFun (x, y))
        honestSepProtocol.bob x y = true := by decide
  intro x y z hz adv
  obtain rfl : honestSepFun (x, y) = z := Option.some.inj hz
  exact honestSepProtocol.runGlobal_eq_some_of_alwaysOutputsHonest (hall x y) adv

/-- Against a malicious adversary supplying asymmetric silent bits `(false, true)` on `(r, r)`,
`honestSepProtocol` outputs `2` rather than `0`, so it fails in the malicious model. -/
theorem not_computesMalicious_honestSepProtocol :
    ¬ honestSepProtocol.ComputesMalicious (some ∘ honestSepFun) := by
  rw [HalfDuplexProtocol.computesMalicious_iff]
  intro h
  have h0 := (honestSepProtocol.runGlobal_eq_some_iff (fun _ ↦ (false, true)) .r .r 0).mp
    (h .r .r 0 rfl (fun _ ↦ (false, true)))
  have h2 : honestSepProtocol.runPair (fun _ ↦ (false, true)) .r .r = some (2, 2) := rfl
  rw [h2] at h0; revert h0; decide

/-- `honestSepFun` is computed in $3$ rounds against an honest adversary. -/
theorem hasHonestHalfDuplexComplexity_honestSepFun :
    HasHonestHalfDuplexComplexity (some ∘ honestSepFun) 3 :=
  ⟨honestSepProtocol, honestSepProtocol_depth.le, honestSepProtocol_computesHonest⟩

/-- The honest-adversary half-duplex complexity of `honestSepFun` is at most $3$. -/
theorem honestHalfDuplexComplexity_honestSepFun_le :
    honestHalfDuplexComplexity (some ∘ honestSepFun) ≤ 3 :=
  honestHalfDuplexComplexity_le_of_exists hasHonestHalfDuplexComplexity_honestSepFun

/-- Since `honestSepFun` is non-constant, its honest-adversary half-duplex complexity is at least
$1$. -/
theorem one_le_honestHalfDuplexComplexity_honestSepFun :
    1 ≤ honestHalfDuplexComplexity (some ∘ honestSepFun) :=
  one_le_honestHalfDuplexComplexity_of_ne hasHonestHalfDuplexComplexity_honestSepFun
    (p₁ := (.r, .r)) (p₂ := (.b01, .r)) rfl rfl (by decide)

/-! ### Ten-Element Cross-Fooling Set and Exact Classical Complexity $4$ -/

/-- Ten-element subset of `HonestInput × HonestInput` forming a cross-fooling set for
`honestSepFun`. -/
def honestFoolingFinset : Finset (HonestInput × HonestInput) :=
  {(.r, .b01), (.r, .b10), (.r, .b11), (.b00, .r), (.b00, .b11),
   (.b01, .r), (.b10, .r), (.b10, .b00), (.b11, .b00), (.b11, .b01)}

lemma honestFoolingFinset_def : honestFoolingFinset =
  {(.r, .b01), (.r, .b10), (.r, .b11), (.b00, .r), (.b00, .b11),
   (.b01, .r), (.b10, .r), (.b10, .b00), (.b11, .b00), (.b11, .b01)} := by rfl

/-- The cross-fooling witness `honestFoolingFinset` has cardinality $10$. -/
@[simp] theorem card_honestFoolingFinset : honestFoolingFinset.card = 10 := by decide

/-- No two distinct cells of `honestFoolingFinset` lie in a common `honestSepFun`-monochromatic
combinatorial rectangle. -/
theorem isCrossFoolingSet_honestFoolingFinset :
    IsCrossFoolingSet honestSepFun
      (honestFoolingFinset : Set (HonestInput × HonestInput)) := by
  rw [isCrossFoolingSet_iff]
  have hall : ∀ p₁ ∈ honestFoolingFinset, ∀ p₂ ∈ honestFoolingFinset, p₁ ≠ p₂ →
      ¬ (honestSepFun p₁ = honestSepFun p₂ ∧
        honestSepFun (p₁.1, p₂.2) = honestSepFun p₁ ∧
        honestSepFun (p₂.1, p₁.2) = honestSepFun p₁) := by decide
  exact fun p₁ p₂ hp₁ hp₂ hne ↦
    hall p₁ (Finset.mem_coe.mp hp₁) p₂ (Finset.mem_coe.mp hp₂) hne

/-- Because `honestFoolingFinset` is a cross-fooling set of size $10 > 2^3$, no classical
communication tree of depth at most $3$ computes `honestSepFun`. -/
theorem not_hasClassicalComplexity_honestSepFun_three :
    ¬ HasClassicalComplexity (some ∘ honestSepFun) 3 := by
  intro h3
  have hle := card_crossFoolingSet_le_two_pow h3 isCrossFoolingSet_honestFoolingFinset
  rw [card_honestFoolingFinset] at hle; omega

/-- Explicit depth-$4$ classical communication tree computing `honestSepFun`:
Alice first announces whether `x = r`; if `x = r`, Bob encodes `honestSepFun (r, y)` in $2$ bits;
if `x ≠ r`, Bob announces whether `y = r`, followed either by $2$ Alice bits encoding
`honestSepFun (x, r)` or by exchanging `(honestSecondBit y, honestSecondBit x)`. -/
def honestClassicalTree : CommTree HonestInput HonestInput (Fin 3) :=
  .alice (fun x ↦ decide (x = .r))
    (.bob (fun y ↦ decide (y = .r))
      (.bob honestSecondBit
        (.alice honestSecondBit (.leaf 0) (.leaf 1))
        (.alice honestSecondBit (.leaf 2) (.leaf 0)))
      (.alice (fun x ↦ decide (honestSepFun (x, .r) = 2))
        (.alice (fun x ↦ decide (honestSepFun (x, .r) = 1)) (.leaf 0) (.leaf 1))
        (.leaf 2)))
    (.bob (fun y ↦ decide (honestSepFun (.r, y) = 2))
      (.bob (fun y ↦ decide (honestSepFun (.r, y) = 1)) (.leaf 0) (.leaf 1))
      (.leaf 2))

lemma honestClassicalTree_def : honestClassicalTree =
  .alice (fun x ↦ decide (x = .r))
    (.bob (fun y ↦ decide (y = .r))
      (.bob honestSecondBit
        (.alice honestSecondBit (.leaf 0) (.leaf 1))
        (.alice honestSecondBit (.leaf 2) (.leaf 0)))
      (.alice (fun x ↦ decide (honestSepFun (x, .r) = 2))
        (.alice (fun x ↦ decide (honestSepFun (x, .r) = 1)) (.leaf 0) (.leaf 1))
        (.leaf 2)))
    (.bob (fun y ↦ decide (honestSepFun (.r, y) = 2))
      (.bob (fun y ↦ decide (honestSepFun (.r, y) = 1)) (.leaf 0) (.leaf 1))
      (.leaf 2)) := by rfl

/-- The classical tree `honestClassicalTree` has worst-case bit depth $4$. -/
@[simp] theorem honestClassicalTree_depth : honestClassicalTree.depth = 4 := by rfl

/-- The depth-$4$ tree `honestClassicalTree` computes `honestSepFun` on all $25$ input pairs. -/
theorem honestClassicalTree_computes : honestClassicalTree.Computes honestSepFun := by
  rw [CommTree.computes_iff]
  have hall : ∀ x y : HonestInput,
      honestClassicalTree.reachLabel x y = honestSepFun (x, y) := by decide
  intro x y; rw [CommTree.runGlobal_eq]; exact hall x y

/-- `honestSepFun` has a depth-$4$ classical communication tree. -/
theorem hasClassicalComplexity_honestSepFun :
    HasClassicalComplexity (some ∘ honestSepFun) 4 :=
  ⟨honestClassicalTree, honestClassicalTree_depth.le,
    CommTree.computes_iff_computesPartial.mp honestClassicalTree_computes⟩

/-- Every classical communication tree computing `honestSepFun` has depth at least $4$. -/
theorem four_le_classicalComplexity_honestSepFun :
    4 ≤ classicalComplexity (some ∘ honestSepFun) :=
  le_classicalComplexity_of_forall_not hasClassicalComplexity_honestSepFun fun _ _ hc ↦
    not_hasClassicalComplexity_honestSepFun_three (hc.mono (by omega))

/-- Exact classical communication complexity of `honestSepFun`: $4$ bits. -/
@[simp] theorem classicalComplexity_honestSepFun :
    classicalComplexity (some ∘ honestSepFun) = 4 :=
  le_antisymm (classicalComplexity_le_of_exists hasClassicalComplexity_honestSepFun)
    four_le_classicalComplexity_honestSepFun

/-- Single-copy total-function separation: `honestSepFun` has classical complexity $4$ and
honest-adversary half-duplex complexity at most $3$. -/
theorem honestSepFun_separation :
    classicalComplexity (some ∘ honestSepFun) = 4 ∧
      honestHalfDuplexComplexity (some ∘ honestSepFun) ≤ 3 :=
  ⟨classicalComplexity_honestSepFun, honestHalfDuplexComplexity_honestSepFun_le⟩

/-- There exists a finite total function with classical communication complexity $4$ and
honest-adversary half-duplex complexity at most $3$. -/
theorem exists_total_classical_four_honestHalfDuplex_le_three :
    ∃ (X Y Z : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Z) (f : X × Y → Z),
      classicalComplexity (some ∘ f) = 4 ∧ honestHalfDuplexComplexity (some ∘ f) ≤ 3 :=
  ⟨HonestInput, HonestInput, Fin 3, inferInstance, inferInstance, inferInstance, honestSepFun,
    honestSepFun_separation⟩

/-! ### $n$-Fold Direct Product and Linear Asymptotic Separation -/

/-- Direct product $f^n : (\mathrm{Fin}\,n \to \mathrm{HonestInput})^2 \to (\mathrm{Fin}\,n \to
\mathrm{Fin}\,3)$ evaluating `honestSepFun` independently on each coordinate. -/
def honestSepPower (n : ℕ)
    (p : (Fin n → HonestInput) × (Fin n → HonestInput)) (i : Fin n) : Fin 3 :=
  honestSepFun (p.1 i, p.2 i)

lemma honestSepPower_def (n : ℕ) (p : (Fin n → HonestInput) × (Fin n → HonestInput)) :
    honestSepPower n p = fun i ↦ honestSepFun (p.1 i, p.2 i) := by rfl
@[simp] lemma honestSepPower_apply (n : ℕ)
    (p : (Fin n → HonestInput) × (Fin n → HonestInput)) (i : Fin n) :
    honestSepPower n p i = honestSepFun (p.1 i, p.2 i) := by rfl

/-- Sequential repetition of `honestSepProtocol` across all $n$ coordinates computes
`honestSepPower n` in $3n$ half-duplex rounds against every honest adversary. -/
theorem hasHonestHalfDuplexComplexity_honestSepPower (n : ℕ) :
    HasHonestHalfDuplexComplexity (some ∘ honestSepPower n) (3 * n) := by
  have hpi := HasHonestHalfDuplexComplexity.pi
    (X := fun _ ↦ HonestInput) (Y := fun _ ↦ HonestInput) (Z := fun _ ↦ Fin 3) (n := n)
    (f := fun _ ↦ honestSepFun) (d := fun _ ↦ 3)
    (fun _ ↦ hasHonestHalfDuplexComplexity_honestSepFun)
  have hsum : (∑ _ : Fin n, 3) = 3 * n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
  rwa [hsum] at hpi

/-- Honest-adversary half-duplex complexity upper bound for `honestSepPower n`: $\le 3n$. -/
theorem honestHalfDuplexComplexity_honestSepPower_le (n : ℕ) :
    honestHalfDuplexComplexity (some ∘ honestSepPower n) ≤ 3 * n :=
  honestHalfDuplexComplexity_le_of_exists (hasHonestHalfDuplexComplexity_honestSepPower n)

private def commTreeBind {X Y Λ Λ' : Type*} :
    CommTree X Y Λ → (Λ → CommTree X Y Λ') → CommTree X Y Λ'
  | .leaf l, k => k l
  | .alice d z o, k => .alice d (commTreeBind z k) (commTreeBind o k)
  | .bob d z o, k => .bob d (commTreeBind z k) (commTreeBind o k)

private lemma depth_commTreeBind_le {X Y Λ Λ' : Type*} (P : CommTree X Y Λ)
    (k : Λ → CommTree X Y Λ') {d₂ : ℕ} (hk : ∀ l, (k l).depth ≤ d₂) :
    (commTreeBind P k).depth ≤ P.depth + d₂ := by
  induction P with
  | leaf l => simpa [commTreeBind] using hk l
  | alice _ _ _ _ _ => simp only [commTreeBind, CommTree.depth_alice]; omega
  | bob _ _ _ _ _ => simp only [commTreeBind, CommTree.depth_bob]; omega

private lemma reachLabel_commTreeBind {X Y Λ Λ' : Type*} (P : CommTree X Y Λ)
    (k : Λ → CommTree X Y Λ') (x : X) (y : Y) :
    (commTreeBind P k).reachLabel x y = (k (P.reachLabel x y)).reachLabel x y := by
  induction P with
  | leaf _ => rfl
  | alice d _ _ ihz iho => cases hx : d x <;> simp [commTreeBind, hx, ihz, iho]
  | bob d _ _ ihz iho => cases hy : d y <;> simp [commTreeBind, hy, ihz, iho]

/-- Sequential classical communication tree of depth $4n$ computing `honestSepPower n` by running
`honestClassicalTree` coordinate-by-coordinate. -/
def honestPowerTree :
    ∀ n : ℕ, CommTree (Fin n → HonestInput) (Fin n → HonestInput) (Fin n → Fin 3)
  | 0 => .leaf Fin.elim0
  | n + 1 =>
    commTreeBind (honestClassicalTree.restrict (fun x ↦ x 0) (fun y ↦ y 0)) fun z₀ ↦
      ((honestPowerTree n).restrict (fun x i ↦ x i.succ) (fun y i ↦ y i.succ)).mapLeaves
        (Fin.cons (α := fun _ ↦ Fin 3) z₀)

lemma honestPowerTree_zero : honestPowerTree 0 = .leaf Fin.elim0 := by rfl

/-- The sequential classical tree `honestPowerTree n` has depth at most $4n$. -/
theorem honestPowerTree_depth_le : ∀ n : ℕ, (honestPowerTree n).depth ≤ 4 * n
  | 0 => by simp [honestPowerTree]
  | n + 1 => by
    rw [honestPowerTree]
    refine (depth_commTreeBind_le _ _ (d₂ := 4 * n) fun _ ↦ ?_).trans ?_
    · rw [CommTree.depth_mapLeaves, CommTree.depth_restrict]; exact honestPowerTree_depth_le n
    · rw [CommTree.depth_restrict, honestClassicalTree_depth]; omega

/-- The sequential classical tree `honestPowerTree n` computes `honestSepPower n`. -/
theorem honestPowerTree_computes : ∀ n : ℕ, (honestPowerTree n).Computes (honestSepPower n)
  | 0 => by rw [CommTree.computes_iff]; intro _ _; ext i; exact Fin.elim0 i
  | n + 1 => by
    rw [CommTree.computes_iff]; intro x y
    have ih := (CommTree.computes_iff.mp (honestPowerTree_computes n))
      (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    have h0 := (CommTree.computes_iff.mp honestClassicalTree_computes) (x 0) (y 0)
    rw [CommTree.runGlobal_eq] at ih h0 ⊢
    rw [honestPowerTree, reachLabel_commTreeBind, CommTree.reachLabel_mapLeaves,
      CommTree.reachLabel_restrict, CommTree.reachLabel_restrict, ih, h0]
    ext j; exact Fin.cases (by simp) (fun _ ↦ by simp) j

/-- `honestSepPower n` has a classical communication tree of depth at most $4n$. -/
theorem hasClassicalComplexity_honestSepPower (n : ℕ) :
    HasClassicalComplexity (some ∘ honestSepPower n) (4 * n) :=
  ⟨honestPowerTree n, honestPowerTree_depth_le n,
    CommTree.computes_iff_computesPartial.mp (honestPowerTree_computes n)⟩

/-- Classical communication complexity upper bound for `honestSepPower n`: at most $4n$ bits. -/
theorem classicalComplexity_honestSepPower_le (n : ℕ) :
    classicalComplexity (some ∘ honestSepPower n) ≤ 4 * n :=
  classicalComplexity_le_of_exists (hasClassicalComplexity_honestSepPower n)

/-- Since a depth-$4n$ classical tree exists, the infimum `classicalComplexity` of
`some ∘ honestSepPower n` is attained by a witnessing classical tree. -/
theorem hasClassicalComplexity_classicalComplexity_honestSepPower (n : ℕ) :
    HasClassicalComplexity (some ∘ honestSepPower n)
      (classicalComplexity (some ∘ honestSepPower n)) := by
  rw [classicalComplexity_def]
  exact Nat.sInf_mem (s := {d | HasClassicalComplexity (some ∘ honestSepPower n) d})
    ⟨4 * n, hasClassicalComplexity_honestSepPower n⟩

/-- Cartesian $n$-th power of `honestFoolingFinset`, transported into
`Finset ((Fin n → HonestInput) × (Fin n → HonestInput))` via `Equiv.arrowProdEquivProdArrow`. -/
def honestPowerFoolingFinset (n : ℕ) :
    Finset ((Fin n → HonestInput) × (Fin n → HonestInput)) :=
  (Fintype.piFinset fun _ : Fin n ↦ honestFoolingFinset).map
    (Equiv.arrowProdEquivProdArrow (Fin n)
      (fun _ ↦ HonestInput) (fun _ ↦ HonestInput)).toEmbedding

lemma honestPowerFoolingFinset_def (n : ℕ) : honestPowerFoolingFinset n =
  (Fintype.piFinset fun _ : Fin n ↦ honestFoolingFinset).map
    (Equiv.arrowProdEquivProdArrow (Fin n)
      (fun _ ↦ HonestInput) (fun _ ↦ HonestInput)).toEmbedding := by rfl

/-- A tuple pair belongs to `honestPowerFoolingFinset n` iff every coordinate pair belongs to
`honestFoolingFinset`. -/
@[simp] theorem mem_honestPowerFoolingFinset (n : ℕ)
    (p : (Fin n → HonestInput) × (Fin n → HonestInput)) :
    p ∈ honestPowerFoolingFinset n ↔ ∀ i : Fin n, (p.1 i, p.2 i) ∈ honestFoolingFinset := by
  rw [honestPowerFoolingFinset_def, Finset.mem_map_equiv, Fintype.mem_piFinset]
  rfl

/-- The $n$-fold Cartesian power `honestPowerFoolingFinset n` has cardinality $10^n$. -/
@[simp] theorem card_honestPowerFoolingFinset (n : ℕ) :
    (honestPowerFoolingFinset n).card = 10 ^ n := by
  rw [honestPowerFoolingFinset_def, Finset.card_map, Fintype.card_piFinset_const,
    card_honestFoolingFinset]

/-- The $10^n$-element set `honestPowerFoolingFinset n` is a cross-fooling set for
`honestSepPower n`. -/
theorem isCrossFoolingSet_honestPowerFoolingFinset (n : ℕ) :
    IsCrossFoolingSet (honestSepPower n)
      (honestPowerFoolingFinset n : Set ((Fin n → HonestInput) × (Fin n → HonestInput))) := by
  have hset :
      (honestPowerFoolingFinset n : Set ((Fin n → HonestInput) × (Fin n → HonestInput))) =
        {p | ∀ i : Fin n,
          (p.1 i, p.2 i) ∈ (honestFoolingFinset : Set (HonestInput × HonestInput))} :=
    Set.ext fun p ↦ by simp only [Finset.mem_coe, mem_honestPowerFoolingFinset, Set.mem_ofPred_eq]
  rw [hset]; exact isCrossFoolingSet_honestFoolingFinset.piProd n

/-- Exponential lower bound on the classical communication complexity of `honestSepPower n`:
$10^n \le 2^{D(f^n)}$. -/
theorem ten_pow_le_two_pow_classicalComplexity_honestSepPower (n : ℕ) :
    10 ^ n ≤ 2 ^ classicalComplexity (some ∘ honestSepPower n) := by
  have hle := card_crossFoolingSet_le_two_pow
    (hasClassicalComplexity_classicalComplexity_honestSepPower n)
    (isCrossFoolingSet_honestPowerFoolingFinset n)
  rwa [card_honestPowerFoolingFinset] at hle

/-- Logarithmic lower bound on the classical communication complexity of `honestSepPower n`:
$n \log_2 10 \le D(f^n)$. -/
theorem log_lower_bound_classicalComplexity_honestSepPower (n : ℕ) :
    (n : ℝ) * Real.logb 2 10 ≤ (classicalComplexity (some ∘ honestSepPower n) : ℝ) := by
  set c := classicalComplexity (some ∘ honestSepPower n)
  have hpow : (10 : ℝ) ^ n ≤ (2 : ℝ) ^ c := by
    exact_mod_cast ten_pow_le_two_pow_classicalComplexity_honestSepPower n
  have hlog := (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity)).mpr hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  exact hlog

/-- Linear asymptotic separation for `honestSepPower n`: its classical communication complexity is
at least $n \log_2 10$ while its honest-adversary half-duplex complexity is at most $3n$. -/
theorem honestSepPower_separation (n : ℕ) :
    (n : ℝ) * Real.logb 2 10 ≤ (classicalComplexity (some ∘ honestSepPower n) : ℝ) ∧
      honestHalfDuplexComplexity (some ∘ honestSepPower n) ≤ 3 * n :=
  ⟨log_lower_bound_classicalComplexity_honestSepPower n,
    honestHalfDuplexComplexity_honestSepPower_le n⟩

private lemma three_lt_logb_two_ten : (3 : ℝ) < Real.logb 2 10 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num

/-- Quantitative linear separation gap for `honestSepPower n`: for every $n \ge 1$, the additive
gap between classical and honest-adversary half-duplex complexity is at least
$n (\log_2 10 - 3) > 0$. -/
theorem linear_gap_honestSepPower {n : ℕ} (hn : 1 ≤ n) :
    0 < (n : ℝ) * (Real.logb 2 10 - 3) ∧
      (honestHalfDuplexComplexity (some ∘ honestSepPower n) : ℝ) +
        (n : ℝ) * (Real.logb 2 10 - 3) ≤
          (classicalComplexity (some ∘ honestSepPower n) : ℝ) := by
  have h3 := three_lt_logb_two_ten
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hhd : (honestHalfDuplexComplexity (some ∘ honestSepPower n) : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast honestHalfDuplexComplexity_honestSepPower_le n
  have hcc := log_lower_bound_classicalComplexity_honestSepPower n
  exact ⟨mul_pos hnR (by linarith), by linarith⟩

/-- For every positive block length $n \ge 1$, the classical communication complexity of
`honestSepPower n` strictly exceeds $3n$. -/
theorem three_mul_lt_classicalComplexity_honestSepPower {n : ℕ} (hn : 1 ≤ n) :
    3 * n < classicalComplexity (some ∘ honestSepPower n) := by
  set c := classicalComplexity (some ∘ honestSepPower n)
  have h8 : 2 ^ (3 * n) < 10 ^ n := by
    rw [Nat.pow_mul]; exact Nat.pow_lt_pow_left (by omega : 2 ^ 3 < 10) (by omega : n ≠ 0)
  have hlt : 2 ^ (3 * n) < 2 ^ c :=
    lt_of_lt_of_le h8 (ten_pow_le_two_pow_classicalComplexity_honestSepPower n)
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt

/-- For every $n \ge 1$, the honest-adversary half-duplex complexity of `honestSepPower n` is
strictly smaller than its classical communication complexity. -/
theorem honestHalfDuplexComplexity_lt_classicalComplexity_honestSepPower {n : ℕ} (hn : 1 ≤ n) :
    honestHalfDuplexComplexity (some ∘ honestSepPower n) <
      classicalComplexity (some ∘ honestSepPower n) :=
  lt_of_le_of_lt (honestHalfDuplexComplexity_honestSepPower_le n)
    (three_mul_lt_classicalComplexity_honestSepPower hn)

end Papers.arxiv_2405_16881
