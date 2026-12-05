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
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Separations of Half-Duplex, Classical, and Local Complexity for Partial Functions

Formalization of Sections 2 and 3 of Dektiarev and Vereshchagin (`arXiv:2405.16881`), proving
linear and logarithmic separations between malicious half-duplex, global classical, and local
classical communication complexities for partial functions:

1. **Preliminaries and protocol examples**: concrete depth-3 classical communication tree
   `figPi4Tree` on `(Fin 3 → Bool) × (Fin 3 → Bool) → Fin 4`, classical-to-half-duplex embedding,
   and complexity hierarchy bounds.
2. **Base partial separation (`partialSepBase`)**: 3-symbol partial function `g₁` with malicious
   half-duplex complexity `1` and global classical complexity `2`.
3. **Linear global separation (`partialSepFun`)**: `n`-fold consistent partial function `g_n` with
   malicious half-duplex complexity `n` and global classical complexity `2 * n`.
4. **Partial diagonal and total-function collapse**: `0` vs `n` local-versus-global gap on
   `partialDiag (Fin n → Bool)`, contrasted with local-equals-global collapse for total functions
   in classical and half-duplex models.
5. **Local classical complexity of `partialSepFun`**: adaptive upper bound
   `n + Nat.clog 2 (n + 1)`, partially monochromatic rectangle partition, green/blue simple input
   counting and Cauchy–Schwarz inequality
   `((n + 1) * 2 ^ n) ^ 2 ≤ 2 ^ c * ((3 * n - 1) * 2 ^ n + 2)`, strict lower bound
   `(n : ℝ) + Real.logb 2 n - Real.logb 2 3 < localClassicalComplexity (partialSepFun n)` for
   `1 ≤ n` (with an explicit `o(1)` residual tending to `0`), logarithmic separation from
   `halfDuplexComplexity (partialSepFun n)`, and infinite-family refutation of the ceiling typo
   `⌈log₂ n⌉` in the theorem display.

## Main declarations

- `Papers.arxiv_2405_16881.figPi4Tree`: depth-3 classical communication tree from the
  preliminaries example, outputting `3 : Fin 4` (label `4`) on `(010, 110)` along `1, 0, 1`.
- `Papers.arxiv_2405_16881.TernarySym`, `Papers.arxiv_2405_16881.ConsistentOut`,
  `Papers.arxiv_2405_16881.partialSepBase`, `Papers.arxiv_2405_16881.partialSepFun`:
  ternary input alphabet `{0, 1, r}`, consistent output alphabet `{0r, 1r, r0, r1}`, base partial
  function `g₁`, and `n`-coordinate partial function `g_n`.
- `Papers.arxiv_2405_16881.halfDuplexComplexity_partialSepBase`,
  `Papers.arxiv_2405_16881.classicalComplexity_partialSepBase`,
  `Papers.arxiv_2405_16881.halfDuplexComplexity_partialSepFun`,
  `Papers.arxiv_2405_16881.classicalComplexity_partialSepFun`: exact global complexities of
  `g₁` (`1` vs `2`) and `g_n` (`n` vs `2 * n`).
- `Papers.arxiv_2405_16881.localClassicalComplexity_partialSepFun_le`,
  `Papers.arxiv_2405_16881.sq_green_le_two_pow_mul_of_hasLocalClassicalComplexity`,
  `Papers.arxiv_2405_16881.lt_localClassicalComplexity_partialSepFun`,
  `Papers.arxiv_2405_16881.exists_tendsto_zero_localClassicalComplexity_partialSepFun`,
  `Papers.arxiv_2405_16881.halfDuplex_lt_localClassicalComplexity_partialSepFun`: upper and
  lower bounds on the local classical complexity of `g_n` and separation from half-duplex.
- `Papers.arxiv_2405_16881.errata_local_bound_ceiling_infinite_family`,
  `Papers.arxiv_2405_16881.errata_local_bound_ceiling_counterexample`: refutation of replacing
  `log₂ n` by `⌈log₂ n⌉` for `n = 2 ^ k + 1, c = 2 ^ k + k` (`3 ≤ k`), including `n = 9, c = 11`.

## Source correspondence

- `main-eng.tex` (`arXiv:2405.16881`):
  - Section 2 (`\label{s2}`, lines 328–552): Figure `\label{pi-4}` (`mp/pi-4.pdf`, lines 370–381;
    line 341 omits the exponent `3` on `{0, 1}³ × {0, 1}³`), Definition `\label{def-hd}`
    (lines 428–483), Figure `\label{pi-5}` (lines 486–503), and Remark (lines 524–552).
  - Section 3.1 (`\label{s31}`, lines 557–639): base separation lemma (lines 558–591) and `n`-fold
    global separation theorem (lines 604–639).
  - Sections 3.2–3.4 (lines 645–834): local protocols, partial diagonal (lines 708–734), and
    local-equals-global lemmas for total functions (lines 739–834).
  - Section 3.5 (lines 838–930): local classical complexity theorem (lines 849–853), rectangle
    partition lemma (lines 857–866), and green/blue simple counting (`\label{pic1}`, 868–924).

## Formalization Notes

- **Section 3.5 Theorem part (b) (`main-eng.tex:852` vs `main-eng.tex:920–923`)**: Line 852 prints
  `n + ⌈log₂ n⌉ - log₂ 3 + o(1)` with a ceiling, whereas lines 920–923 derive the unrounded bound
  `n + log₂ n - log₂ 3 + o(1)` from `(n + 1)² · 2^{2n} ≤ 2^c · ((3n - 1) · 2^n + 2)`. Along
  `n = 2^k + 1` (`k ≥ 3`), depths `c = 2^k + k` satisfy the line-920 inequality while violating
  `n + ⌈log₂ n⌉ - log₂ 3` by more than `2 / 5` bits (`errata_local_bound_ceiling_infinite_family`,
  `errata_local_bound_ceiling_counterexample`), whereas the unrounded bound holds strictly for all
  `n ≥ 1`.
-/

public section

namespace Papers.arxiv_2405_16881

open CommunicationComplexity

/-! ### Section 2: Preliminaries Examples and Hierarchy Connections -/

/-- Three-bit input vector `(b₀, b₁, b₂)` on `Fin 3 → Bool`. -/
def bitTriple (b₀ b₁ b₂ : Bool) : Fin 3 → Bool
  | 0 => b₀ | 1 => b₁ | 2 => b₂

lemma bitTriple_def (b₀ b₁ b₂ : Bool) :
    bitTriple b₀ b₁ b₂ = fun i : Fin 3 ↦ match i with | 0 => b₀ | 1 => b₁ | 2 => b₂ := by rfl

@[simp] lemma bitTriple_zero (b₀ b₁ b₂ : Bool) : bitTriple b₀ b₁ b₂ 0 = b₀ := by rfl
@[simp] lemma bitTriple_one (b₀ b₁ b₂ : Bool) : bitTriple b₀ b₁ b₂ 1 = b₁ := by rfl
@[simp] lemma bitTriple_two (b₀ b₁ b₂ : Bool) : bitTriple b₀ b₁ b₂ 2 = b₂ := by rfl

/-- Concrete depth-3 classical communication tree on `(Fin 3 → Bool) × (Fin 3 → Bool)` with four
output labels `0, 1, 2, 3 : Fin 4` (representing `{1, 2, 3, 4}`) and 1-indexed coordinates
`(x 0, x 1, x 2) = (x₁, x₂, x₃)`. -/
def figPi4Tree : CommTree (Fin 3 → Bool) (Fin 3 → Bool) (Fin 4) :=
  .alice (fun x ↦ x 1)
    (.alice (fun x ↦ x 0)
      (.bob (fun y ↦ bne (y 0) (y 1)) (.leaf 0) (.leaf 1))
      (.leaf 2))
    (.alice (fun x ↦ x 2)
      (.bob (fun y ↦ y 1) (.leaf 0) (.leaf 3))
      (.alice (fun x ↦ bne (x 0) (x 1)) (.leaf 1) (.leaf 2)))

lemma figPi4Tree_def :
    figPi4Tree = .alice (fun x ↦ x 1)
      (.alice (fun x ↦ x 0)
        (.bob (fun y ↦ bne (y 0) (y 1)) (.leaf 0) (.leaf 1))
        (.leaf 2))
      (.alice (fun x ↦ x 2)
        (.bob (fun y ↦ y 1) (.leaf 0) (.leaf 3))
        (.alice (fun x ↦ bne (x 0) (x 1)) (.leaf 1) (.leaf 2))) := by rfl

/-- `figPi4Tree` has depth `3`. -/
@[simp] theorem figPi4Tree_depth : figPi4Tree.depth = 3 := by rfl

/-- `figPi4Tree` partitions the input cube into `7` leaf rectangles. -/
@[simp] theorem figPi4Tree_numLeaves : figPi4Tree.numLeaves = 7 := by rfl

/-- On `x = 010` and `y = 110`, `figPi4Tree` sends bits `1, 0, 1` (`x₂ = 1`, `x₃ = 0`, `y₂ = 1`)
and outputs `3 : Fin 4` (representing label `4` in `{1, 2, 3, 4}`). -/
theorem figPi4Tree_runGlobal_010_110 :
    figPi4Tree.runGlobal (bitTriple false true false) (bitTriple true true false) = 3 := by rfl

/-- Embedding `figPi4Tree` into a half-duplex protocol via `CommTree.toHalfDuplex` preserves
depth `3` and computes the same total function against every malicious adversary. -/
theorem figPi4Tree_toHalfDuplex_depth_and_computes :
    figPi4Tree.toHalfDuplex.depth = 3 ∧
      figPi4Tree.toHalfDuplex.ComputesMalicious
        (some ∘ fun p : (Fin 3 → Bool) × (Fin 3 → Bool) ↦ figPi4Tree.runGlobal p.1 p.2) :=
  ⟨by simp, fun x y z hz adv ↦ by simp [Option.some.inj hz.symm]⟩

/-- Honest-adversary, malicious-adversary, and classical complexities satisfy the chain
`honestHalfDuplexComplexity f ≤ halfDuplexComplexity f ≤ classicalComplexity f` whenever `f`
admits a finite-depth classical protocol. -/
theorem complexity_chain_of_hasClassicalComplexity {X Y Z : Type*} {f : X × Y → Option Z}
    (hEx : ∃ d, HasClassicalComplexity f d) :
    honestHalfDuplexComplexity f ≤ halfDuplexComplexity f ∧
      halfDuplexComplexity f ≤ classicalComplexity f := by
  rcases hEx with ⟨d, hd⟩
  exact ⟨honestHalfDuplexComplexity_le_halfDuplexComplexity ⟨d, hd.hasHalfDuplexComplexity⟩,
    halfDuplexComplexity_le_classicalComplexity ⟨d, hd⟩⟩

/-! ### Section 3.1: Base Partial Function `g₁` and `n`-Fold Product `g_n` -/

/-- Three-element input alphabet `{0, 1, r}` for the partial separation construction. -/
inductive TernarySym where
  /-- Binary symbol `0`. -/
  | zero
  /-- Binary symbol `1`. -/
  | one
  /-- Receive / wildcard marker `r`. -/
  | r
  deriving DecidableEq, Repr

instance instFintypeTernarySym : Fintype TernarySym where
  elems := {.zero, .one, .r}
  complete x := by cases x <;> decide

@[simp] lemma card_ternarySym : Fintype.card TernarySym = 3 := by rfl

/-- Four-element consistent output alphabet `{0r, 1r, r0, r1}` for `partialSepBase`. -/
inductive ConsistentOut where
  /-- Alice holds `0` and Bob holds `r` (`0r`). -/
  | zeroR
  /-- Alice holds `1` and Bob holds `r` (`1r`). -/
  | oneR
  /-- Alice holds `r` and Bob holds `0` (`r0`). -/
  | rZero
  /-- Alice holds `r` and Bob holds `1` (`r1`). -/
  | rOne
  deriving DecidableEq, Repr

instance instFintypeConsistentOut : Fintype ConsistentOut where
  elems := {.zeroR, .oneR, .rZero, .rOne}
  complete z := by cases z <;> decide

instance instInhabitedConsistentOut : Inhabited ConsistentOut := ⟨.zeroR⟩

@[simp] lemma card_consistentOut : Fintype.card ConsistentOut = 4 := by rfl

/-- Base partial function `g₁ : TernarySym × TernarySym → Option ConsistentOut`, defined on pairs
where exactly one player holds `r` and the other holds `0` or `1`. -/
def partialSepBase : TernarySym × TernarySym → Option ConsistentOut
  | (.zero, .r) => some .zeroR | (.one, .r) => some .oneR
  | (.r, .zero) => some .rZero | (.r, .one) => some .rOne
  | _ => none

lemma partialSepBase_def (p : TernarySym × TernarySym) :
    partialSepBase p = match p with
      | (.zero, .r) => some .zeroR | (.one, .r) => some .oneR
      | (.r, .zero) => some .rZero | (.r, .one) => some .rOne
      | _ => none := by rfl

@[simp] lemma partialSepBase_zero_r : partialSepBase (.zero, .r) = some .zeroR := by rfl
@[simp] lemma partialSepBase_one_r : partialSepBase (.one, .r) = some .oneR := by rfl
@[simp] lemma partialSepBase_r_zero : partialSepBase (.r, .zero) = some .rZero := by rfl
@[simp] lemma partialSepBase_r_one : partialSepBase (.r, .one) = some .rOne := by rfl
@[simp] lemma partialSepBase_r_r : partialSepBase (.r, .r) = none := by rfl
@[simp] lemma partialSepBase_zero_zero : partialSepBase (.zero, .zero) = none := by rfl
@[simp] lemma partialSepBase_zero_one : partialSepBase (.zero, .one) = none := by rfl
@[simp] lemma partialSepBase_one_zero : partialSepBase (.one, .zero) = none := by rfl
@[simp] lemma partialSepBase_one_one : partialSepBase (.one, .one) = none := by rfl

/-- One-round half-duplex protocol computing `partialSepBase`: each player sends `0` or `1` on
binary inputs and listens on `r`. -/
def partialSepBaseProtocol :
    HalfDuplexProtocol TernarySym TernarySym ConsistentOut ConsistentOut where
  alice := .node (fun x ↦ match x with
    | .zero => .send false | .one => .send true | .r => .receive) fun e ↦ match e with
    | .sent false => .leaf .zeroR | .sent true => .leaf .oneR
    | .received false => .leaf .rZero | .received true => .leaf .rOne
  bob := .node (fun y ↦ match y with
    | .zero => .send false | .one => .send true | .r => .receive) fun e ↦ match e with
    | .sent false => .leaf .rZero | .sent true => .leaf .rOne
    | .received false => .leaf .zeroR | .received true => .leaf .oneR

lemma partialSepBaseProtocol_def :
    partialSepBaseProtocol = {
      alice := .node (fun x ↦ match x with
        | .zero => .send false | .one => .send true | .r => .receive) fun e ↦ match e with
        | .sent false => .leaf .zeroR | .sent true => .leaf .oneR
        | .received false => .leaf .rZero | .received true => .leaf .rOne
      bob := .node (fun y ↦ match y with
        | .zero => .send false | .one => .send true | .r => .receive) fun e ↦ match e with
        | .sent false => .leaf .rZero | .sent true => .leaf .rOne
        | .received false => .leaf .zeroR | .received true => .leaf .oneR } := by rfl

@[simp] lemma partialSepBaseProtocol_depth : partialSepBaseProtocol.depth = 1 := by rfl

/-- `partialSepBaseProtocol` computes `partialSepBase` against every malicious adversary. -/
theorem partialSepBaseProtocol_computesMalicious :
    partialSepBaseProtocol.ComputesMalicious partialSepBase := by
  have hall : ∀ x y : TernarySym, (match partialSepBase (x, y) with
      | none => true
      | some z =>
        partialSepBaseProtocol.alice.alwaysOutputsMalicious z partialSepBaseProtocol.bob x y) =
      true := by decide
  intro x y z hz adv
  have hxy := hall x y; rw [hz] at hxy
  exact partialSepBaseProtocol.runGlobal_eq_some_of_alwaysOutputsMalicious hxy adv

/-- `partialSepBase` has malicious half-duplex complexity at most `1`. -/
theorem hasHalfDuplexComplexity_partialSepBase : HasHalfDuplexComplexity partialSepBase 1 :=
  ⟨partialSepBaseProtocol, partialSepBaseProtocol_depth.le,
    partialSepBaseProtocol_computesMalicious⟩

/-- The malicious half-duplex complexity of `partialSepBase` is equal to `1`. -/
@[simp] theorem halfDuplexComplexity_partialSepBase : halfDuplexComplexity partialSepBase = 1 :=
  le_antisymm (halfDuplexComplexity_le_of_exists hasHalfDuplexComplexity_partialSepBase)
    (one_le_halfDuplexComplexity_of_ne hasHalfDuplexComplexity_partialSepBase
      (p₁ := (.zero, .r)) (p₂ := (.one, .r)) (by rfl) (by rfl) (by decide))

/-- Depth-2 classical communication tree computing `partialSepBase`: Alice indicates whether her
symbol is `r`; if not she sends her bit, otherwise Bob sends his bit. -/
def partialSepBaseTree : CommTree TernarySym TernarySym ConsistentOut :=
  .alice (fun x ↦ decide (x = .r))
    (.alice (fun x ↦ decide (x = .one)) (.leaf .zeroR) (.leaf .oneR))
    (.bob (fun y ↦ decide (y = .one)) (.leaf .rZero) (.leaf .rOne))

lemma partialSepBaseTree_def :
    partialSepBaseTree = .alice (fun x ↦ decide (x = .r))
      (.alice (fun x ↦ decide (x = .one)) (.leaf .zeroR) (.leaf .oneR))
      (.bob (fun y ↦ decide (y = .one)) (.leaf .rZero) (.leaf .rOne)) := by rfl

@[simp] lemma partialSepBaseTree_depth : partialSepBaseTree.depth = 2 := by rfl

/-- `partialSepBaseTree` globally computes `partialSepBase`. -/
theorem partialSepBaseTree_computesPartial :
    partialSepBaseTree.ComputesPartial partialSepBase := by
  intro x y z hz
  cases x <;> cases y <;> cases z <;> simp [partialSepBase, partialSepBaseTree] at hz ⊢

/-- `partialSepBase` has classical communication complexity at most `2`. -/
theorem hasClassicalComplexity_partialSepBase : HasClassicalComplexity partialSepBase 2 :=
  ⟨partialSepBaseTree, partialSepBaseTree_depth.le, partialSepBaseTree_computesPartial⟩

private lemma eq_leaf_of_depth_zero {X Y Λ : Type*} {P : CommTree X Y Λ} (h : P.depth = 0) :
    ∃ l, P = .leaf l := by
  cases P <;> simp at h; exact ⟨_, rfl⟩

/-- No classical tree of depth at most `1` computes `partialSepBase`: if Alice speaks at the root
she confuses `(r, 0)` with `(r, 1)`, whereas if Bob speaks he confuses `(0, r)` with `(1, r)`. -/
theorem not_hasClassicalComplexity_one_partialSepBase :
    ¬ HasClassicalComplexity partialSepBase 1 := by
  rintro ⟨P, hPd, hP⟩
  cases P with
  | leaf l =>
    have h0 := hP .zero .r .zeroR (by rfl); have h1 := hP .one .r .oneR (by rfl)
    simp only [CommTree.runGlobal_eq, CommTree.reachLabel_leaf] at h0 h1
    exact absurd (h0.symm.trans h1) (by decide)
  | alice d z o =>
    obtain ⟨lz, rfl⟩ := eq_leaf_of_depth_zero (P := z) (by simp at hPd; omega)
    obtain ⟨lo, rfl⟩ := eq_leaf_of_depth_zero (P := o) (by simp at hPd; omega)
    have h0 := hP .r .zero .rZero (by rfl); have h1 := hP .r .one .rOne (by rfl)
    cases hdr : d .r <;> simp only [CommTree.runGlobal_eq, CommTree.reachLabel_alice, hdr,
      Bool.false_eq_true, ↓reduceIte, CommTree.reachLabel_leaf] at h0 h1 <;>
      exact absurd (h0.symm.trans h1) (by decide)
  | bob d z o =>
    obtain ⟨lz, rfl⟩ := eq_leaf_of_depth_zero (P := z) (by simp at hPd; omega)
    obtain ⟨lo, rfl⟩ := eq_leaf_of_depth_zero (P := o) (by simp at hPd; omega)
    have h0 := hP .zero .r .zeroR (by rfl); have h1 := hP .one .r .oneR (by rfl)
    cases hdr : d .r <;> simp only [CommTree.runGlobal_eq, CommTree.reachLabel_bob, hdr,
      Bool.false_eq_true, ↓reduceIte, CommTree.reachLabel_leaf] at h0 h1 <;>
      exact absurd (h0.symm.trans h1) (by decide)

/-- The classical communication complexity of `partialSepBase` is at least `2`. -/
theorem two_le_classicalComplexity_partialSepBase : 2 ≤ classicalComplexity partialSepBase := by
  refine le_classicalComplexity_of_forall_not hasClassicalComplexity_partialSepBase ?_
  intro d hd h
  exact not_hasClassicalComplexity_one_partialSepBase (h.mono (by omega))

/-- The classical communication complexity of `partialSepBase` is equal to `2`. -/
@[simp] theorem classicalComplexity_partialSepBase : classicalComplexity partialSepBase = 2 :=
  le_antisymm (classicalComplexity_le_of_exists hasClassicalComplexity_partialSepBase)
    two_le_classicalComplexity_partialSepBase

/-- `partialSepBase` witnesses a partial function of half-duplex complexity `1` and classical
complexity at least `2`. -/
theorem exists_partial_halfDuplex_one_classical_ge_two :
    halfDuplexComplexity partialSepBase = 1 ∧ 2 ≤ classicalComplexity partialSepBase :=
  ⟨halfDuplexComplexity_partialSepBase, two_le_classicalComplexity_partialSepBase⟩

/-- `n`-fold coordinatewise partial function `g_n` on
`(Fin n → TernarySym) × (Fin n → TernarySym)`: defined when `(x i, y i)` is consistent at every
coordinate `i : Fin n`. -/
def partialSepFun (n : ℕ) (p : (Fin n → TernarySym) × (Fin n → TernarySym)) :
    Option (Fin n → ConsistentOut) :=
  if h : ∀ i : Fin n, (partialSepBase (p.1 i, p.2 i)).isSome then
    some (fun i ↦ (partialSepBase (p.1 i, p.2 i)).get (h i))
  else none

lemma partialSepFun_def (n : ℕ) (p : (Fin n → TernarySym) × (Fin n → TernarySym)) :
    partialSepFun n p =
      if h : ∀ i : Fin n, (partialSepBase (p.1 i, p.2 i)).isSome then
        some (fun i ↦ (partialSepBase (p.1 i, p.2 i)).get (h i))
      else none := by rfl

/-- `partialSepFun n (x, y) = some z` iff `partialSepBase (x i, y i) = some (z i)` for all `i`. -/
@[simp] theorem partialSepFun_eq_some_iff {n : ℕ} {x y : Fin n → TernarySym}
    {z : Fin n → ConsistentOut} :
    partialSepFun n (x, y) = some z ↔ ∀ i : Fin n, partialSepBase (x i, y i) = some (z i) := by
  rw [partialSepFun_def]
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun hz i ↦ by rw [← hz, Option.some_get], fun hall ↦ funext fun i ↦ by simp [hall i]⟩
  · refine ⟨fun hn ↦ by simp at hn, fun hall ↦ (h fun i ↦ ?_).elim⟩
    rw [hall i]; rfl

/-- `partialSepFun n (x, y) = none` iff some coordinate `(x i, y i)` is inconsistent. -/
theorem partialSepFun_eq_none_iff {n : ℕ} {x y : Fin n → TernarySym} :
    partialSepFun n (x, y) = none ↔ ∃ i : Fin n, partialSepBase (x i, y i) = none := by
  rw [partialSepFun_def]
  split_ifs with h
  · refine ⟨fun hn ↦ by simp at hn, fun ⟨i, hi⟩ ↦ ?_⟩
    have hi' := h i; rw [hi] at hi'; simp at hi'
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    push Not at h; rcases h with ⟨i, hi⟩
    cases hp : partialSepBase (x i, y i) with
    | none => exact ⟨i, hp⟩
    | some _ => rw [hp] at hi; simp at hi

/-- Sequential `n`-round half-duplex protocol computing `partialSepFun n` by executing
`partialSepBaseProtocol` coordinate by coordinate. -/
def partialSepFunProtocol (n : ℕ) :
    HalfDuplexProtocol (Fin n → TernarySym) (Fin n → TernarySym)
      (Fin n → ConsistentOut) (Fin n → ConsistentOut) :=
  HalfDuplexProtocol.pi (X := fun _ ↦ TernarySym) (Y := fun _ ↦ TernarySym)
    (ΛA := fun _ ↦ ConsistentOut) (ΛB := fun _ ↦ ConsistentOut)
    (fun _ : Fin n ↦ partialSepBaseProtocol)

lemma partialSepFunProtocol_def (n : ℕ) :
    partialSepFunProtocol n = HalfDuplexProtocol.pi (X := fun _ ↦ TernarySym)
      (Y := fun _ ↦ TernarySym) (ΛA := fun _ ↦ ConsistentOut) (ΛB := fun _ ↦ ConsistentOut)
      (fun _ : Fin n ↦ partialSepBaseProtocol) := by rfl

lemma partialSepFunProtocol_depth_le (n : ℕ) : (partialSepFunProtocol n).depth ≤ n := by
  refine (HalfDuplexProtocol.depth_pi_le _).trans ?_; simp

/-- `partialSepFunProtocol n` computes `partialSepFun n` against every malicious adversary. -/
theorem partialSepFunProtocol_computesMalicious (n : ℕ) :
    (partialSepFunProtocol n).ComputesMalicious (partialSepFun n) := by
  intro x y z hz adv
  have hall := partialSepFun_eq_some_iff.mp hz
  rw [HalfDuplexProtocol.runGlobal_eq_some_iff, partialSepFunProtocol]
  refine HalfDuplexProtocol.runPair_pi (X := fun _ ↦ TernarySym) (Y := fun _ ↦ TernarySym)
    (ΛA := fun _ ↦ ConsistentOut) (ΛB := fun _ ↦ ConsistentOut)
    (fun _ : Fin n ↦ partialSepBaseProtocol) adv x y z z fun i adv' ↦ ?_
  rw [← HalfDuplexProtocol.runGlobal_eq_some_iff]
  exact partialSepBaseProtocol_computesMalicious (x i) (y i) (z i) (hall i) adv'

/-- `partialSepFun n` has malicious half-duplex complexity at most `n`. -/
theorem hasHalfDuplexComplexity_partialSepFun (n : ℕ) :
    HasHalfDuplexComplexity (partialSepFun n) n :=
  ⟨partialSepFunProtocol n, partialSepFunProtocol_depth_le n,
    partialSepFunProtocol_computesMalicious n⟩

/-- The malicious half-duplex complexity of `partialSepFun n` is at most `n`. -/
theorem halfDuplexComplexity_partialSepFun_le (n : ℕ) :
    halfDuplexComplexity (partialSepFun n) ≤ n :=
  halfDuplexComplexity_le_of_exists (hasHalfDuplexComplexity_partialSepFun n)

/-- Sequential classical communication tree of depth `2 * n` computing `partialSepFun n` by
running `partialSepBaseTree` at each coordinate. -/
def partialSepFunTree : ∀ (n : ℕ),
    CommTree (Fin n → TernarySym) (Fin n → TernarySym) (Fin n → ConsistentOut)
  | 0 => .leaf Fin.elim0
  | n + 1 =>
    let sub := (partialSepFunTree n).restrict (fun x i ↦ x i.succ) (fun y i ↦ y i.succ)
    .alice (fun x ↦ decide (x 0 = .r))
      (.alice (fun x ↦ decide (x 0 = .one))
        (sub.mapLeaves (Fin.cons (α := fun _ ↦ ConsistentOut) .zeroR))
        (sub.mapLeaves (Fin.cons (α := fun _ ↦ ConsistentOut) .oneR)))
      (.bob (fun y ↦ decide (y 0 = .one))
        (sub.mapLeaves (Fin.cons (α := fun _ ↦ ConsistentOut) .rZero))
        (sub.mapLeaves (Fin.cons (α := fun _ ↦ ConsistentOut) .rOne)))

@[simp] lemma partialSepFunTree_depth (n : ℕ) : (partialSepFunTree n).depth = 2 * n := by
  induction n with
  | zero => simp [partialSepFunTree]
  | succ n ih =>
    rw [partialSepFunTree]
    simp only [CommTree.depth_alice, CommTree.depth_bob, CommTree.depth_mapLeaves,
      CommTree.depth_restrict, ih]
    omega

private lemma partialSepFunTree_reachLabel : ∀ (n : ℕ) (x y : Fin n → TernarySym)
    (z : Fin n → ConsistentOut),
    (∀ i : Fin n, partialSepBase (x i, y i) = some (z i)) →
    (partialSepFunTree n).reachLabel x y = z
  | 0, _, _, z, _ => funext fun i ↦ Fin.elim0 i
  | n + 1, x, y, z, hall => by
    have h0 := hall 0
    have htail : (partialSepFunTree n).reachLabel (fun i ↦ x i.succ) (fun i ↦ y i.succ) =
        fun i ↦ z i.succ := partialSepFunTree_reachLabel n _ _ _ (fun i ↦ hall i.succ)
    have hcons (c : ConsistentOut) (hc : c = z 0) :
        Fin.cons c (fun i : Fin n ↦ z i.succ) = z := hc ▸ Fin.cons_self_tail z
    cases hx : x 0 <;> cases hy : y 0 <;> rw [hx, hy] at h0 <;> simp [partialSepBase] at h0
    · rw [partialSepFunTree]; simp [hx, htail, hcons .zeroR h0]
    · rw [partialSepFunTree]; simp [hx, htail, hcons .oneR h0]
    · rw [partialSepFunTree]; simp [hx, hy, htail, hcons .rZero h0]
    · rw [partialSepFunTree]; simp [hx, hy, htail, hcons .rOne h0]

/-- `partialSepFun n` has global classical complexity at most `2 * n`. -/
theorem hasClassicalComplexity_partialSepFun (n : ℕ) :
    HasClassicalComplexity (partialSepFun n) (2 * n) :=
  ⟨partialSepFunTree n, (partialSepFunTree_depth n).le, fun x y z hz ↦
    partialSepFunTree_reachLabel n x y z (partialSepFun_eq_some_iff.mp hz)⟩

/-- Canonical Alice witness realizing a prescribed output symbol `c : ConsistentOut`. -/
def aliceWitnessSym : ConsistentOut → TernarySym
  | .zeroR => .zero | .oneR => .one | .rZero | .rOne => .r

/-- Canonical Bob witness realizing a prescribed output symbol `c : ConsistentOut`. -/
def bobWitnessSym : ConsistentOut → TernarySym
  | .zeroR | .oneR => .r | .rZero => .zero | .rOne => .one

@[simp] lemma partialSepBase_witnessSym (c : ConsistentOut) :
    partialSepBase (aliceWitnessSym c, bobWitnessSym c) = some c := by cases c <;> rfl

/-- `partialSepFun n` is surjective onto `some '' Set.univ`: every `z : Fin n → ConsistentOut` is
attained on `(aliceWitnessSym ∘ z, bobWitnessSym ∘ z)`. -/
theorem partialSepFun_surjective (n : ℕ) (z : Fin n → ConsistentOut) :
    partialSepFun n (fun i ↦ aliceWitnessSym (z i), fun i ↦ bobWitnessSym (z i)) = some z :=
  partialSepFun_eq_some_iff.mpr fun i ↦ partialSepBase_witnessSym (z i)

private def hdLeafFinset {X Λ : Type*} [DecidableEq Λ] : HalfDuplexTree X Λ → Finset Λ
  | .leaf l => {l}
  | .node _ c =>
    hdLeafFinset (c (.sent false)) ∪ hdLeafFinset (c (.sent true)) ∪
      hdLeafFinset (c (.received false)) ∪ hdLeafFinset (c (.received true))

private lemma card_hdLeafFinset_le {X Λ : Type*} [DecidableEq Λ] :
    ∀ T : HalfDuplexTree X Λ, (hdLeafFinset T).card ≤ 4 ^ T.depth
  | .leaf _ => by simp [hdLeafFinset]
  | .node _ c => by
    rw [hdLeafFinset, HalfDuplexTree.depth_node]
    set M := max (max (c (.sent false)).depth (c (.sent true)).depth)
      (max (c (.received false)).depth (c (.received true)).depth)
    have hc (e : HalfDuplexEvent) (he : (c e).depth ≤ M) : (hdLeafFinset (c e)).card ≤ 4 ^ M :=
      (card_hdLeafFinset_le _).trans (Nat.pow_le_pow_right (by omega) he)
    have hsf := hc (.sent false) (by omega); have hst := hc (.sent true) (by omega)
    have hrf := hc (.received false) (by omega); have hrt := hc (.received true) (by omega)
    have hu1 := Finset.card_union_le (hdLeafFinset (c (.sent false)))
      (hdLeafFinset (c (.sent true)))
    have hu2 := Finset.card_union_le
      (hdLeafFinset (c (.sent false)) ∪ hdLeafFinset (c (.sent true)))
      (hdLeafFinset (c (.received false)))
    have hu3 := Finset.card_union_le
      (hdLeafFinset (c (.sent false)) ∪ hdLeafFinset (c (.sent true)) ∪
        hdLeafFinset (c (.received false))) (hdLeafFinset (c (.received true)))
    rw [Nat.add_comm 1 M, Nat.pow_succ]; omega

private lemma mem_hdLeafFinset_of_runStep {X Y ΛA ΛB : Type*} [DecidableEq ΛA] :
    ∀ {tA : HalfDuplexTree X ΛA} {tB : HalfDuplexTree Y ΛB}
      {adv : ℕ → Bool × Bool} {r r' : ℕ} {x : X} {y : Y} {a : ΛA} {b : ΛB},
      runHalfDuplexStepFrom tA tB adv r x y = some (a, b, r') → a ∈ hdLeafFinset tA
  | .leaf _, .leaf _, _, _, _, _, _, _, _, h => by
    rcases Option.some.inj h with ⟨rfl, _, _⟩; simp [hdLeafFinset]
  | .leaf _, .node _ _, _, _, _, _, _, _, _, h => by simp at h
  | .node _ _, .leaf _, _, _, _, _, _, _, _, h => by simp at h
  | .node fA cA, .node fB cB, adv, r, _, x, y, _, _, h => by
    simp only [runHalfDuplexStepFrom_node_node] at h
    have hm := mem_hdLeafFinset_of_runStep h
    simp only [hdLeafFinset, Finset.mem_union]
    rcases ev : (stepHalfDuplex (fA x) (fB y) (adv r)).1 with (_ | _) | (_ | _) <;>
      rw [ev] at hm <;> simp [hm]

/-- Every honest-adversary half-duplex protocol computing `partialSepFun n` has depth at least
`n`, since Alice's 4-ary decision tree must have at least `4 ^ n` leaves. -/
theorem le_of_hasHonestHalfDuplexComplexity_partialSepFun {n d : ℕ}
    (hd : HasHonestHalfDuplexComplexity (partialSepFun n) d) : n ≤ d := by
  rcases hd with ⟨P, hPd, hP⟩
  have hsub : (Finset.univ : Finset (Fin n → ConsistentOut)) ⊆ hdLeafFinset P.alice := by
    intro z _
    have hz := hP _ _ z (partialSepFun_surjective n z) (fun _ ↦ false)
    rw [HalfDuplexProtocol.runGlobal_eq_some_iff, HalfDuplexProtocol.runPair_def] at hz
    cases hst : runHalfDuplexStepFrom P.alice P.bob (fun _ ↦ (false, false)) 0
        (fun i ↦ aliceWitnessSym (z i)) (fun i ↦ bobWitnessSym (z i)) with
    | none => simp [hst] at hz
    | some t =>
      rcases t with ⟨a, b, r'⟩
      simp only [hst, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hz
      exact hz.1 ▸ mem_hdLeafFinset_of_runStep hst
  have hcard := (Finset.card_le_card hsub).trans (card_hdLeafFinset_le P.alice)
  simp only [Finset.card_univ, Fintype.card_fun, card_consistentOut, Fintype.card_fin] at hcard
  have hAd : P.alice.depth ≤ d := (le_max_left _ _).trans hPd
  have hle : 4 ^ n ≤ 4 ^ d := hcard.trans (Nat.pow_le_pow_right (by omega) hAd)
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 4)).mp hle

/-- The malicious half-duplex complexity of `partialSepFun n` is equal to `n`. -/
@[simp] theorem halfDuplexComplexity_partialSepFun (n : ℕ) :
    halfDuplexComplexity (partialSepFun n) = n :=
  le_antisymm (halfDuplexComplexity_partialSepFun_le n)
    (le_halfDuplexComplexity_of_forall_not (hasHalfDuplexComplexity_partialSepFun n)
      fun _ _ hc ↦ absurd
        (le_of_hasHonestHalfDuplexComplexity_partialSepFun hc.hasHonestHalfDuplexComplexity)
        (by omega))

/-- Every global classical protocol computing `partialSepFun n` has depth at least `2 * n`,
since `partialSepFun n` attains all `4 ^ n = 2 ^ (2 * n)` outputs. -/
theorem two_mul_le_of_hasClassicalComplexity_partialSepFun {n d : ℕ}
    (hd : HasClassicalComplexity (partialSepFun n) d) : 2 * n ≤ d := by
  have hle := card_range_le_two_pow_of_hasClassicalComplexity hd
    (S := (Finset.univ : Finset (Fin n → ConsistentOut)))
    fun z _ ↦ ⟨_, _, partialSepFun_surjective n z⟩
  simp only [Finset.card_univ, Fintype.card_fun, card_consistentOut, Fintype.card_fin] at hle
  have h4 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← Nat.pow_mul]
  rw [h4] at hle
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle

/-- The global classical complexity of `partialSepFun n` is at least `2 * n`. -/
theorem two_mul_le_classicalComplexity_partialSepFun (n : ℕ) :
    2 * n ≤ classicalComplexity (partialSepFun n) :=
  le_classicalComplexity_of_forall_not (hasClassicalComplexity_partialSepFun n)
    fun _ _ hc ↦ absurd (two_mul_le_of_hasClassicalComplexity_partialSepFun hc) (by omega)

/-- The global classical complexity of `partialSepFun n` is equal to `2 * n`. -/
@[simp] theorem classicalComplexity_partialSepFun (n : ℕ) :
    classicalComplexity (partialSepFun n) = 2 * n :=
  le_antisymm (classicalComplexity_le_of_exists (hasClassicalComplexity_partialSepFun n))
    (two_mul_le_classicalComplexity_partialSepFun n)

/-! ### Sections 3.3 and 3.4: Partial Diagonal Separation and Total-Function Collapse -/

/-- On `n`-bit strings, the partial diagonal `partialDiag (Fin n → Bool)` has local classical
complexity `0` and global classical complexity `n`. -/
theorem partialDiag_local_zero_classical_eq (n : ℕ) :
    localClassicalComplexity (partialDiag (Fin n → Bool)) = 0 ∧
      classicalComplexity (partialDiag (Fin n → Bool)) = n :=
  ⟨localClassicalComplexity_partialDiag (Fin n → Bool), classicalComplexity_partialDiag n⟩

/-- For every `1 ≤ n`, `partialDiag (Fin n → Bool)` strictly separates local classical complexity
from global classical complexity (`0 < n`). -/
theorem partialDiag_local_lt_classical {n : ℕ} (hn : 1 ≤ n) :
    localClassicalComplexity (partialDiag (Fin n → Bool)) <
      classicalComplexity (partialDiag (Fin n → Bool)) := by
  simp only [localClassicalComplexity_partialDiag, classicalComplexity_partialDiag]; omega

/-- For every total function `f : X × Y → Z` into a nonempty codomain, local and global
complexities coincide across classical, malicious half-duplex, and honest half-duplex models. -/
theorem local_eq_global_complexities_total {X Y Z : Type*} [Nonempty Z] (f : X × Y → Z) :
    localClassicalComplexity (some ∘ f) = classicalComplexity (some ∘ f) ∧
      localHalfDuplexComplexity (some ∘ f) = halfDuplexComplexity (some ∘ f) ∧
      localHonestHalfDuplexComplexity (some ∘ f) = honestHalfDuplexComplexity (some ∘ f) :=
  ⟨localClassicalComplexity_eq_classicalComplexity_total,
    localHalfDuplexComplexity_eq_halfDuplexComplexity_total,
    localHonestHalfDuplexComplexity_eq_honestHalfDuplexComplexity_total⟩

/-! ### Section 3.5(a): Adaptive Local Classical Protocol for `partialSepFun` -/

/-- Number of `r` symbols in `x : Fin n → TernarySym`. -/
def rCount {n : ℕ} (x : Fin n → TernarySym) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = .r).card

lemma rCount_def {n : ℕ} (x : Fin n → TernarySym) :
    rCount x = (Finset.univ.filter fun i : Fin n ↦ x i = .r).card := by rfl

lemma rCount_le (n : ℕ) (x : Fin n → TernarySym) : rCount x ≤ n := by
  simpa [rCount] using Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ x i = .r)

/-- Number of indices `j < i` with `x j = .r`. -/
def rRank {n : ℕ} (x : Fin n → TernarySym) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = .r).card

lemma rRank_def {n : ℕ} (x : Fin n → TernarySym) (i : Fin n) :
    rRank x i = (Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j = .r).card := by rfl

/-- Number of indices `j < i` with `x j ≠ .r`. -/
def nonRRank {n : ℕ} (x : Fin n → TernarySym) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j ≠ .r).card

lemma nonRRank_def {n : ℕ} (x : Fin n → TernarySym) (i : Fin n) :
    nonRRank x i = (Finset.univ.filter fun j : Fin n ↦ j < i ∧ x j ≠ .r).card := by rfl

private lemma nonRRank_strictMono {n : ℕ} {x : Fin n → TernarySym} {i₁ i₂ : Fin n}
    (hlt : i₁ < i₂) (h₁ : x i₁ ≠ .r) : nonRRank x i₁ < nonRRank x i₂ := by
  refine Finset.card_lt_card ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1.trans hlt, hj.2⟩
  · have hm' := hsub (by simp [hlt, h₁] : i₁ ∈ Finset.univ.filter fun j ↦ j < i₂ ∧ x j ≠ .r)
    simp at hm'

private lemma nonRRank_inj {n : ℕ} {x : Fin n → TernarySym} {i₁ i₂ : Fin n}
    (h₁ : x i₁ ≠ .r) (h₂ : x i₂ ≠ .r) (heq : nonRRank x i₁ = nonRRank x i₂) : i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd heq (nonRRank_strictMono hlt h₁).ne
  · rfl
  · exact absurd heq.symm (nonRRank_strictMono hgt h₂).ne

private lemma nonR_card_eq {n : ℕ} (x : Fin n → TernarySym) :
    (Finset.univ.filter fun j : Fin n ↦ x j ≠ .r).card = n - rCount x := by
  let sr := Finset.univ.filter fun j : Fin n ↦ x j = .r
  let snr := Finset.univ.filter fun j : Fin n ↦ x j ≠ .r
  have hunion : sr ∪ snr = Finset.univ := by
    ext j; simp only [sr, snr, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ em (x j = .r)⟩
  have hdisj : Disjoint sr snr := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
  change snr.card = n - sr.card; omega

private lemma rRank_lt_rCount {n : ℕ} {x : Fin n → TernarySym} {i : Fin n}
    (hi : x i = .r) : rRank x i < rCount x := by
  rw [rCount_def]
  refine Finset.card_lt_card ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2
  · have hm' := hsub (by simp [hi] : i ∈ Finset.univ.filter fun j : Fin n ↦ x j = .r)
    simp at hm'

private def nthNonRBit {n : ℕ} (x : Fin n → TernarySym) (t : ℕ) : Bool :=
  decide (∃ i : Fin n, x i = .one ∧ nonRRank x i = t)

private lemma nthNonRBit_eq_decide {n : ℕ} {x : Fin n → TernarySym} {i : Fin n} (hi : x i ≠ .r) :
    nthNonRBit x (nonRRank x i) = decide (x i = .one) := by
  rw [nthNonRBit]
  by_cases h1 : x i = .one
  · simp only [h1, decide_true, decide_eq_true_eq]; exact ⟨i, h1, rfl⟩
  · simp only [h1, decide_false, decide_eq_false_iff_not, not_exists, not_and]
    exact fun j hj1 hrank ↦ h1 (nonRRank_inj (by rw [hj1]; decide) hi hrank ▸ hj1)

private def aliceLocalDecode {n k : ℕ} (v : Fin k → Bool) (x : Fin n → TernarySym)
    (i : Fin n) : ConsistentOut :=
  match x i with
  | .zero => .zeroR | .one => .oneR
  | .r => if h : rRank x i < k then (if v ⟨rRank x i, h⟩ then .rOne else .rZero) else .rZero

private def bobLocalDecode {n m : ℕ} (u : Fin m → Bool) (y : Fin n → TernarySym)
    (i : Fin n) : ConsistentOut :=
  match y i with
  | .zero => .rZero | .one => .rOne
  | .r => if h : rRank y i < m then (if u ⟨rRank y i, h⟩ then .oneR else .zeroR) else .zeroR

private def sendNatBitsTree {X Y Λ : Type*} :
    ℕ → (X → ℕ) → (ℕ → CommTree X Y Λ) → CommTree X Y Λ
  | 0, _, cont => cont 0
  | d + 1, f, cont =>
    .alice (fun x ↦ decide (f x % 2 = 1))
      (sendNatBitsTree d (fun x ↦ f x / 2) (fun q ↦ cont (2 * q)))
      (sendNatBitsTree d (fun x ↦ f x / 2) (fun q ↦ cont (2 * q + 1)))

private lemma depth_sendNatBitsTree_le {X Y Λ : Type*} :
    ∀ (d : ℕ) (f : X → ℕ) (cont : ℕ → CommTree X Y Λ) {m : ℕ},
      (∀ q, (cont q).depth ≤ m) → (sendNatBitsTree d f cont).depth ≤ d + m
  | 0, _, cont, _, hm => by simpa [sendNatBitsTree] using hm 0
  | d + 1, f, cont, m, hm => by
    rw [sendNatBitsTree, CommTree.depth_alice]
    have h0 := depth_sendNatBitsTree_le d (fun x ↦ f x / 2) _ (fun q ↦ hm (2 * q))
    have h1 := depth_sendNatBitsTree_le d (fun x ↦ f x / 2) _ (fun q ↦ hm (2 * q + 1))
    omega

private lemma two_mul_div_mod_pow (a d : ℕ) :
    2 * (a / 2 % 2 ^ d) + a % 2 = a % 2 ^ (d + 1) := by
  have h1 : a / 2 = 2 ^ d * (a / 2 / 2 ^ d) + a / 2 % 2 ^ d :=
    (Nat.div_add_mod (a / 2) (2 ^ d)).symm
  have h2 : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have hlt : 2 * (a / 2 % 2 ^ d) + a % 2 < 2 ^ (d + 1) := by
    have hm1 : a / 2 % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
    have hm2 : a % 2 < 2 := Nat.mod_lt _ (by omega)
    rw [Nat.pow_succ, Nat.mul_comm _ 2]; omega
  have heq : a = 2 ^ (d + 1) * (a / 2 / 2 ^ d) + (2 * (a / 2 % 2 ^ d) + a % 2) := by
    calc a = 2 * (2 ^ d * (a / 2 / 2 ^ d) + a / 2 % 2 ^ d) + a % 2 := by rw [← h1, ← h2]
      _ = 2 ^ (d + 1) * (a / 2 / 2 ^ d) + (2 * (a / 2 % 2 ^ d) + a % 2) := by
        rw [Nat.pow_succ]; ring
  conv_rhs => rw [heq]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma reachLabel_sendNatBitsTree {X Y Λ : Type*} :
    ∀ (d : ℕ) (f : X → ℕ) (cont : ℕ → CommTree X Y Λ) (x : X) (y : Y),
      (sendNatBitsTree d f cont).reachLabel x y = (cont (f x % 2 ^ d)).reachLabel x y
  | 0, f, cont, x, y => by simp [sendNatBitsTree, Nat.mod_one]
  | d + 1, f, cont, x, y => by
    rw [sendNatBitsTree, CommTree.reachLabel_alice]
    rcases (by omega : f x % 2 = 0 ∨ f x % 2 = 1) with h0 | h1
    · have hm := two_mul_div_mod_pow (f x) d; rw [h0, Nat.add_zero] at hm
      simp [h0, reachLabel_sendNatBitsTree, hm]
    · have hm := two_mul_div_mod_pow (f x) d; rw [h1] at hm
      simp [h1, reachLabel_sendNatBitsTree, hm]

private def sendAliceBitsTree {X Y Λ : Type*} :
    ∀ (m : ℕ), (X → Fin m → Bool) → ((Fin m → Bool) → CommTree X Y Λ) → CommTree X Y Λ
  | 0, _, cont => cont Fin.elim0
  | m + 1, g, cont =>
    .alice (fun x ↦ g x 0)
      (sendAliceBitsTree m (fun x i ↦ g x i.succ)
        (fun tail ↦ cont (Fin.cons (α := fun _ ↦ Bool) false tail)))
      (sendAliceBitsTree m (fun x i ↦ g x i.succ)
        (fun tail ↦ cont (Fin.cons (α := fun _ ↦ Bool) true tail)))

private lemma depth_sendAliceBitsTree_le {X Y Λ : Type*} :
    ∀ (m : ℕ) (g : X → Fin m → Bool) (cont : (Fin m → Bool) → CommTree X Y Λ) {r : ℕ},
      (∀ u, (cont u).depth ≤ r) → (sendAliceBitsTree m g cont).depth ≤ m + r
  | 0, _, cont, _, hr => by simpa [sendAliceBitsTree] using hr Fin.elim0
  | m + 1, g, cont, _, hr => by
    rw [sendAliceBitsTree, CommTree.depth_alice]
    have h0 := depth_sendAliceBitsTree_le m (fun x i ↦ g x i.succ)
      (fun tail ↦ cont (Fin.cons (α := fun _ ↦ Bool) false tail)) (fun _ ↦ hr _)
    have h1 := depth_sendAliceBitsTree_le m (fun x i ↦ g x i.succ)
      (fun tail ↦ cont (Fin.cons (α := fun _ ↦ Bool) true tail)) (fun _ ↦ hr _)
    omega

private lemma reachLabel_sendAliceBitsTree {X Y Λ : Type*} :
    ∀ (m : ℕ) (g : X → Fin m → Bool) (cont : (Fin m → Bool) → CommTree X Y Λ) (x : X) (y : Y),
      (sendAliceBitsTree m g cont).reachLabel x y = (cont (g x)).reachLabel x y
  | 0, g, _, x, _ => by
    rw [sendAliceBitsTree, show (Fin.elim0 : Fin 0 → Bool) = g x from funext fun i ↦ Fin.elim0 i]
  | m + 1, g, cont, x, y => by
    rw [sendAliceBitsTree, CommTree.reachLabel_alice]
    have hcons (b : Bool) (hb : b = g x 0) :
        Fin.cons (α := fun _ ↦ Bool) b (fun i : Fin m ↦ g x i.succ) = g x :=
      hb ▸ Fin.cons_self_tail (g x)
    cases h0 : g x 0 <;>
      simp [reachLabel_sendAliceBitsTree, hcons _ h0.symm]

private def sendBobBitsTree {X Y Λ : Type*} :
    ∀ (m : ℕ), (Y → Fin m → Bool) → ((Fin m → Bool) → CommTree X Y Λ) → CommTree X Y Λ
  | 0, _, cont => cont Fin.elim0
  | m + 1, g, cont =>
    .bob (fun y ↦ g y 0)
      (sendBobBitsTree m (fun y i ↦ g y i.succ)
        (fun tail ↦ cont (Fin.cons (α := fun _ ↦ Bool) false tail)))
      (sendBobBitsTree m (fun y i ↦ g y i.succ)
        (fun tail ↦ cont (Fin.cons (α := fun _ ↦ Bool) true tail)))

private lemma depth_sendBobBitsTree_le {X Y Λ : Type*} :
    ∀ (m : ℕ) (g : Y → Fin m → Bool) (cont : (Fin m → Bool) → CommTree X Y Λ) {r : ℕ},
      (∀ v, (cont v).depth ≤ r) → (sendBobBitsTree m g cont).depth ≤ m + r
  | 0, _, cont, _, hr => by simpa [sendBobBitsTree] using hr Fin.elim0
  | m + 1, g, cont, _, hr => by
    rw [sendBobBitsTree, CommTree.depth_bob]
    have h0 := depth_sendBobBitsTree_le m (fun y i ↦ g y i.succ)
      (fun tail ↦ cont (Fin.cons (α := fun _ ↦ Bool) false tail)) (fun _ ↦ hr _)
    have h1 := depth_sendBobBitsTree_le m (fun y i ↦ g y i.succ)
      (fun tail ↦ cont (Fin.cons (α := fun _ ↦ Bool) true tail)) (fun _ ↦ hr _)
    omega

private lemma reachLabel_sendBobBitsTree {X Y Λ : Type*} :
    ∀ (m : ℕ) (g : Y → Fin m → Bool) (cont : (Fin m → Bool) → CommTree X Y Λ) (x : X) (y : Y),
      (sendBobBitsTree m g cont).reachLabel x y = (cont (g y)).reachLabel x y
  | 0, g, _, _, y => by
    rw [sendBobBitsTree, show (Fin.elim0 : Fin 0 → Bool) = g y from funext fun i ↦ Fin.elim0 i]
  | m + 1, g, cont, x, y => by
    rw [sendBobBitsTree, CommTree.reachLabel_bob]
    have hcons (b : Bool) (hb : b = g y 0) :
        Fin.cons (α := fun _ ↦ Bool) b (fun i : Fin m ↦ g y i.succ) = g y :=
      hb ▸ Fin.cons_self_tail (g y)
    cases h0 : g y 0 <;>
      simp [reachLabel_sendBobBitsTree, hcons _ h0.symm]

/-- Adaptive local classical communication tree of depth at most `n + Nat.clog 2 (n + 1)`
computing `partialSepFun n`: Alice sends `k = rCount x` in `⌈log₂(n + 1)⌉` bits, then sends her
`n - k` binary symbols in order, and Bob replies with his `k` binary symbols in order. -/
def partialSepFunLocalTree (n : ℕ) :
    CommTree (Fin n → TernarySym) (Fin n → TernarySym)
      (((Fin n → TernarySym) → Fin n → ConsistentOut) ×
        ((Fin n → TernarySym) → Fin n → ConsistentOut)) :=
  sendNatBitsTree (Nat.clog 2 (n + 1)) rCount fun k ↦
    if k ≤ n then
      sendAliceBitsTree (n - k) (fun x t ↦ nthNonRBit x t.1) fun u ↦
        sendBobBitsTree k (fun y t ↦ nthNonRBit y t.1) fun v ↦
          .leaf (aliceLocalDecode v, bobLocalDecode u)
    else .leaf (fun _ _ ↦ .zeroR, fun _ _ ↦ .zeroR)

lemma partialSepFunLocalTree_depth_le (n : ℕ) :
    (partialSepFunLocalTree n).depth ≤ n + Nat.clog 2 (n + 1) := by
  rw [partialSepFunLocalTree]
  refine (depth_sendNatBitsTree_le _ _ _ (m := n) fun k ↦ ?_).trans (by omega)
  split_ifs with hk
  · refine (depth_sendAliceBitsTree_le (n - k) _ _ (r := k) fun _ ↦ ?_).trans (by omega)
    exact (depth_sendBobBitsTree_le k _ _ (r := 0) fun _ ↦ by simp).trans (by omega)
  · simp

private lemma consistent_r_iff {a b : TernarySym} {c : ConsistentOut}
    (h : partialSepBase (a, b) = some c) :
    (a = .r ↔ b ≠ .r) ∧ (b = .r ↔ a ≠ .r) := by
  cases a <;> cases b <;> simp [partialSepBase] at h <;> decide

/-- `partialSepFunLocalTree n` locally computes `partialSepFun n`. -/
theorem partialSepFunLocalTree_computesLocal (n : ℕ) :
    (partialSepFunLocalTree n).ComputesLocal (partialSepFun n) := by
  intro x y z hz
  have hall := partialSepFun_eq_some_iff.mp hz
  have hlt_pow : rCount x < 2 ^ Nat.clog 2 (n + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (rCount_le n x))
      (Nat.le_pow_clog (by omega : 1 < 2) (n + 1))
  have hmod : rCount x % 2 ^ Nat.clog 2 (n + 1) = rCount x := Nat.mod_eq_of_lt hlt_pow
  have hk_le : rCount x ≤ n := rCount_le n x
  rw [CommTree.runLocal_eq_some_iff, partialSepFunLocalTree, reachLabel_sendNatBitsTree, hmod]
  simp only [hk_le, ↓reduceIte, reachLabel_sendAliceBitsTree, reachLabel_sendBobBitsTree,
    CommTree.reachLabel_leaf]
  have hRankXY (i : Fin n) : rRank x i = nonRRank y i :=
    congrArg Finset.card (Finset.filter_congr fun j _ ↦
      and_congr_right fun _ ↦ (consistent_r_iff (hall j)).1)
  have hRankYX (i : Fin n) : rRank y i = nonRRank x i :=
    congrArg Finset.card (Finset.filter_congr fun j _ ↦
      and_congr_right fun _ ↦ (consistent_r_iff (hall j)).2)
  have hCountXY : rCount x + rCount y = n := by
    have heq : (Finset.univ.filter fun j : Fin n ↦ x j = .r) =
        (Finset.univ.filter fun j : Fin n ↦ y j ≠ .r) :=
      Finset.filter_congr fun j _ ↦ (consistent_r_iff (hall j)).1
    rw [rCount_def, heq, nonR_card_eq y]
    have hy := rCount_le n y; omega
  constructor <;> ext i <;> have hi := hall i
  · cases hx : x i <;> cases hy : y i <;> rw [hx, hy] at hi <;> simp [partialSepBase] at hi
    · simp [aliceLocalDecode, hx, hi]
    · simp [aliceLocalDecode, hx, hi]
    · have hbit : nthNonRBit y (rRank x i) = false := by
        rw [hRankXY i, nthNonRBit_eq_decide (by rw [hy]; decide), hy]; rfl
      simp [aliceLocalDecode, hx, rRank_lt_rCount hx, hbit, hi]
    · have hbit : nthNonRBit y (rRank x i) = true := by
        rw [hRankXY i, nthNonRBit_eq_decide (by rw [hy]; decide), hy]; rfl
      simp [aliceLocalDecode, hx, rRank_lt_rCount hx, hbit, hi]
  · cases hx : x i <;> cases hy : y i <;> rw [hx, hy] at hi <;> simp [partialSepBase] at hi
    · have hlt : rRank y i < n - rCount x := by have := rRank_lt_rCount hy; omega
      have hbit : nthNonRBit x (rRank y i) = false := by
        rw [hRankYX i, nthNonRBit_eq_decide (by rw [hx]; decide), hx]; rfl
      simp [bobLocalDecode, hy, hlt, hbit, hi]
    · have hlt : rRank y i < n - rCount x := by have := rRank_lt_rCount hy; omega
      have hbit : nthNonRBit x (rRank y i) = true := by
        rw [hRankYX i, nthNonRBit_eq_decide (by rw [hx]; decide), hx]; rfl
      simp [bobLocalDecode, hy, hlt, hbit, hi]
    · simp [bobLocalDecode, hy, hi]
    · simp [bobLocalDecode, hy, hi]

/-- `partialSepFun n` has local classical communication complexity at most
`n + Nat.clog 2 (n + 1)`. -/
theorem hasLocalClassicalComplexity_partialSepFun (n : ℕ) :
    HasLocalClassicalComplexity (partialSepFun n) (n + Nat.clog 2 (n + 1)) :=
  ⟨partialSepFunLocalTree n, partialSepFunLocalTree_depth_le n,
    partialSepFunLocalTree_computesLocal n⟩

/-- The local classical communication complexity of `partialSepFun n` is at most
`n + Nat.clog 2 (n + 1)`. -/
theorem localClassicalComplexity_partialSepFun_le (n : ℕ) :
    localClassicalComplexity (partialSepFun n) ≤ n + Nat.clog 2 (n + 1) :=
  localClassicalComplexity_le_of_exists (hasLocalClassicalComplexity_partialSepFun n)

/-! ### Section 3.5(b): Green/Blue Simple Inputs and Cauchy–Schwarz Partition Bound -/

/-- Any local classical protocol of depth at most `c` for `partialSepFun n` partitions the input
matrix into at most `2 ^ c` pairwise disjoint partially monochromatic rectangles. -/
theorem partialSepFun_exists_partialMono_partition {n c : ℕ}
    (hc : HasLocalClassicalComplexity (partialSepFun n) c) :
    ∃ L ≤ 2 ^ c, ∃ (A : Fin L → Set (Fin n → TernarySym))
      (B : Fin L → Set (Fin n → TernarySym)),
      (Pairwise fun i j ↦ Disjoint (A i ×ˢ B i) (A j ×ˢ B j)) ∧
      (∀ x y, ∃! i, (x, y) ∈ A i ×ˢ B i) ∧
      ∀ i, IsPartialMono (partialSepFun n) (A i ×ˢ B i) :=
  exists_leafPartition_isPartialMono_of_hasLocalClassicalComplexity hc

/-- Embed `Bool` into the binary symbols `{.zero, .one}` of `TernarySym`. -/
def boolToTernary : Bool → TernarySym
  | false => .zero | true => .one

private lemma boolToTernary_injective : Function.Injective boolToTernary := by
  intro a b h; cases a <;> cases b <;> simp [boolToTernary] at h ⊢

private lemma boolToTernary_ne_r (b : Bool) : boolToTernary b ≠ .r := by cases b <;> decide

/-- Simple Alice input of level `k : Fin (n + 1)` with prefix `u : Fin k.1 → Bool` followed by
`n - k` copies of `.r`. -/
def simpleAlice {n : ℕ} (k : Fin (n + 1)) (u : Fin k.1 → Bool) (i : Fin n) : TernarySym :=
  if hi : i.1 < k.1 then boolToTernary (u ⟨i.1, hi⟩) else .r

lemma simpleAlice_def {n : ℕ} (k : Fin (n + 1)) (u : Fin k.1 → Bool) (i : Fin n) :
    simpleAlice k u i = if hi : i.1 < k.1 then boolToTernary (u ⟨i.1, hi⟩) else .r := by rfl

/-- Simple Bob input of threshold `m : Fin (n + 1)` with `m` leading copies of `.r` followed by
suffix `v : Fin (n - m.1) → Bool`. -/
def simpleBob {n : ℕ} (m : Fin (n + 1)) (v : Fin (n - m.1) → Bool) (i : Fin n) : TernarySym :=
  if hi : i.1 < m.1 then .r else boolToTernary (v ⟨i.1 - m.1, by omega⟩)

lemma simpleBob_def {n : ℕ} (m : Fin (n + 1)) (v : Fin (n - m.1) → Bool) (i : Fin n) :
    simpleBob m v i =
      if hi : i.1 < m.1 then .r else boolToTernary (v ⟨i.1 - m.1, by omega⟩) := by rfl

private abbrev AliceSimpleParam (n : ℕ) := Σ k : Fin (n + 1), (Fin k.1 → Bool)
private abbrev BobSimpleParam (n : ℕ) := Σ m : Fin (n + 1), (Fin (n - m.1) → Bool)
private abbrev GreenParam (n : ℕ) :=
  Σ k : Fin (n + 1), (Fin k.1 → Bool) × (Fin (n - k.1) → Bool)

private def simpleAliceMap (n : ℕ) (p : AliceSimpleParam n) : Fin n → TernarySym :=
  simpleAlice p.1 p.2

private def simpleBobMap (n : ℕ) (q : BobSimpleParam n) : Fin n → TernarySym :=
  simpleBob q.1 q.2

private lemma simpleAliceMap_injective (n : ℕ) : Function.Injective (simpleAliceMap n) := by
  rintro ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ heq
  have hk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hi := congrFun heq ⟨k₁.1, lt_of_lt_of_le hlt (Nat.le_of_lt_succ k₂.2)⟩
      simp only [simpleAliceMap, simpleAlice, lt_irrefl _, show k₁.1 < k₂.1 from hlt,
        ↓reduceDIte] at hi
      exact absurd hi.symm (boolToTernary_ne_r _)
    · rfl
    · have hi := congrFun heq ⟨k₂.1, lt_of_lt_of_le hgt (Nat.le_of_lt_succ k₁.2)⟩
      simp only [simpleAliceMap, simpleAlice, show k₂.1 < k₁.1 from hgt, lt_irrefl _,
        ↓reduceDIte] at hi
      exact absurd hi (boolToTernary_ne_r _)
  subst hk; congr 1; ext j
  have hj := congrFun heq ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ k₁.2)⟩
  simp only [simpleAliceMap, simpleAlice, j.2, ↓reduceDIte] at hj
  exact boolToTernary_injective hj

private lemma simpleBobMap_injective (n : ℕ) : Function.Injective (simpleBobMap n) := by
  rintro ⟨m₁, v₁⟩ ⟨m₂, v₂⟩ heq
  have hm : m₁ = m₂ := by
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have hi := congrFun heq ⟨m₁.1, lt_of_lt_of_le hlt (Nat.le_of_lt_succ m₂.2)⟩
      simp only [simpleBobMap, simpleBob, lt_irrefl _, show m₁.1 < m₂.1 from hlt,
        ↓reduceDIte] at hi
      exact absurd hi (boolToTernary_ne_r _)
    · rfl
    · have hi := congrFun heq ⟨m₂.1, lt_of_lt_of_le hgt (Nat.le_of_lt_succ m₁.2)⟩
      simp only [simpleBobMap, simpleBob, show m₂.1 < m₁.1 from hgt, lt_irrefl _,
        ↓reduceDIte] at hi
      exact absurd hi.symm (boolToTernary_ne_r _)
  subst hm; congr 1; ext j
  have hj := congrFun heq ⟨m₁.1 + j.1, by omega⟩
  simp only [simpleBobMap, simpleBob, show ¬ (m₁.1 + j.1 < m₁.1) by omega, ↓reduceDIte] at hj
  rw [show (⟨m₁.1 + j.1 - m₁.1, by omega⟩ : Fin (n - m₁.1)) = j from Fin.ext (by simp)] at hj
  exact boolToTernary_injective hj

private def greenSimpleMap (n : ℕ) (g : GreenParam n) :
    (Fin n → TernarySym) × (Fin n → TernarySym) :=
  (simpleAlice g.1 g.2.1, simpleBob g.1 g.2.2)

private lemma greenSimpleMap_injective (n : ℕ) : Function.Injective (greenSimpleMap n) := by
  rintro ⟨k₁, u₁, v₁⟩ ⟨k₂, u₂, v₂⟩ heq
  rcases Prod.mk.inj heq with ⟨ha, hb⟩
  rcases Sigma.mk.inj_iff.mp (simpleAliceMap_injective n (a₁ := ⟨k₁, u₁⟩) (a₂ := ⟨k₂, u₂⟩) ha)
    with ⟨rfl, hu⟩
  rcases Sigma.mk.inj_iff.mp (simpleBobMap_injective n (a₁ := ⟨k₁, v₁⟩) (a₂ := ⟨k₁, v₂⟩) hb)
    with ⟨_, hv⟩
  rw [eq_of_heq hu, eq_of_heq hv]

/-- Finite set of all green simple inputs `(x, y)` (`[x] + [y] = n`) of length `n`. -/
def greenSimpleFinset (n : ℕ) : Finset ((Fin n → TernarySym) × (Fin n → TernarySym)) :=
  Finset.univ.image (greenSimpleMap n)

/-- Finite set of all blue simple inputs `(x, y)` (`[x] + [y] < n`, i.e., `k < m`) of length
`n`. -/
def blueSimpleFinset (n : ℕ) : Finset ((Fin n → TernarySym) × (Fin n → TernarySym)) :=
  (Finset.univ.filter fun p : AliceSimpleParam n × BobSimpleParam n ↦ p.1.1 < p.2.1).image
    fun p ↦ (simpleAliceMap n p.1, simpleBobMap n p.2)

/-- The number of green simple inputs of length `n` is `(n + 1) * 2 ^ n`. -/
@[simp] theorem card_greenSimpleFinset (n : ℕ) :
    (greenSimpleFinset n).card = (n + 1) * 2 ^ n := by
  rw [greenSimpleFinset, Finset.card_image_of_injective _ (greenSimpleMap_injective n)]
  simp only [Finset.card_univ, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  have hmul (k : Fin (n + 1)) : 2 ^ k.1 * 2 ^ (n - k.1) = 2 ^ n := by
    rw [← Nat.pow_add, show k.1 + (n - k.1) = n by omega]
  simp [hmul]

private def greenSimpleOut {n : ℕ} (k : Fin (n + 1)) (u : Fin k.1 → Bool)
    (v : Fin (n - k.1) → Bool) (i : Fin n) : ConsistentOut :=
  if hi : i.1 < k.1 then (if u ⟨i.1, hi⟩ then .oneR else .zeroR)
  else (if v ⟨i.1 - k.1, by omega⟩ then .rOne else .rZero)

private lemma partialSepFun_simpleAlice_simpleBob {n : ℕ} (k : Fin (n + 1))
    (u : Fin k.1 → Bool) (v : Fin (n - k.1) → Bool) :
    partialSepFun n (simpleAlice k u, simpleBob k v) = some (greenSimpleOut k u v) := by
  rw [partialSepFun_eq_some_iff]; intro i
  simp only [simpleAlice, simpleBob, greenSimpleOut]
  by_cases hi : i.1 < k.1 <;> simp only [hi, ↓reduceDIte]
  · cases u ⟨i.1, hi⟩ <;> rfl
  · cases v ⟨i.1 - k.1, by omega⟩ <;> rfl

private lemma greenSimpleOut_inj {n : ℕ} {k : Fin (n + 1)} {u₁ u₂ : Fin k.1 → Bool}
    {v₁ v₂ : Fin (n - k.1) → Bool}
    (h : greenSimpleOut k u₁ v₁ = greenSimpleOut k u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  constructor <;> ext j
  · have hj := congrFun h ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ k.2)⟩
    simp only [greenSimpleOut, j.2, ↓reduceDIte] at hj
    cases hu1 : u₁ j <;> cases hu2 : u₂ j <;> rw [hu1, hu2] at hj <;> simp at hj ⊢
  · have hj := congrFun h ⟨k.1 + j.1, by omega⟩
    simp only [greenSimpleOut, show ¬ (k.1 + j.1 < k.1) by omega, ↓reduceDIte] at hj
    rw [show (⟨k.1 + j.1 - k.1, by omega⟩ : Fin (n - k.1)) = j from Fin.ext (by simp)] at hj
    cases hv1 : v₁ j <;> cases hv2 : v₂ j <;> rw [hv1, hv2] at hj <;> simp at hj ⊢

/-- `partialSepFun n` is undefined (`none`) on every blue simple input. -/
theorem partialSepFun_eq_none_of_mem_blueSimpleFinset {n : ℕ}
    {p : (Fin n → TernarySym) × (Fin n → TernarySym)} (hp : p ∈ blueSimpleFinset n) :
    partialSepFun n p = none := by
  rcases Finset.mem_image.mp hp with ⟨⟨⟨k, u⟩, ⟨m, v⟩⟩, hkm, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkm
  rw [partialSepFun_eq_none_iff]
  have hkn : k.1 < n := lt_of_lt_of_le hkm (Nat.le_of_lt_succ m.2)
  refine ⟨⟨k.1, hkn⟩, ?_⟩
  have hm_lt : k.1 < m.1 := hkm
  simp [simpleAliceMap, simpleBobMap, simpleAlice, simpleBob, hm_lt]

private lemma sum_two_pow_fin : ∀ M : ℕ, (∑ k : Fin M, (2 : ℕ) ^ k.1) + 1 = 2 ^ M
  | 0 => by simp
  | M + 1 => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have hM := sum_two_pow_fin M; rw [Nat.pow_succ]; omega

private lemma sum_blue_aux : ∀ {n : ℕ}, 1 ≤ n →
    (∑ k : Fin (n + 1), ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ k < m),
      2 ^ k.1 * 2 ^ (n - m.1)) = (n - 1) * 2 ^ n + 1
  | 0, hn => by omega
  | 1, _ => by decide
  | n + 2, _ => by
    have ih := sum_blue_aux (n := n + 1) (by omega)
    let N := n + 1
    change (∑ k : Fin (N + 2), ∑ m ∈ Finset.univ.filter (fun m : Fin (N + 2) ↦ k < m),
      2 ^ k.1 * 2 ^ (N + 1 - m.1)) = N * 2 ^ (N + 1) + 1
    rw [Fin.sum_univ_castSucc]
    have hlast : (Finset.univ.filter fun m : Fin (N + 2) ↦ Fin.last (N + 1) < m) = ∅ := by
      ext m; simp [Fin.le_last]
    rw [hlast, Finset.sum_empty, Nat.add_zero]
    have hinner (k : Fin (N + 1)) :
        (∑ m ∈ Finset.univ.filter (fun m : Fin (N + 2) ↦ k.castSucc < m),
          2 ^ (k.castSucc).1 * 2 ^ (N + 1 - m.1)) =
        2 * (∑ m₀ ∈ Finset.univ.filter (fun m₀ : Fin (N + 1) ↦ k < m₀),
          2 ^ k.1 * 2 ^ (N - m₀.1)) + 2 ^ k.1 := by
      simp only [Fin.val_castSucc]
      have hsplit : (Finset.univ.filter fun m : Fin (N + 2) ↦ k.castSucc < m) =
          insert (Fin.last (N + 1))
            ((Finset.univ.filter fun m₀ : Fin (N + 1) ↦ k < m₀).image Fin.castSucc) := by
        ext m; refine Fin.lastCases (by simp [Fin.castSucc_lt_last]) (fun m₀ ↦ ?_) m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_lt_castSucc_iff,
          Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_image,
          Fin.castSucc_inj, exists_eq_right]
      have hnotmem : Fin.last (N + 1) ∉
          (Finset.univ.filter fun m₀ : Fin (N + 1) ↦ k < m₀).image Fin.castSucc := by
        simp [Fin.castSucc_ne_last]
      rw [hsplit, Finset.sum_insert hnotmem,
        Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
      have hsum2 : (∑ x ∈ Finset.univ.filter (fun m₀ : Fin (N + 1) ↦ k < m₀),
          2 ^ k.1 * 2 ^ (N + 1 - (x.castSucc).1)) =
          2 * ∑ x ∈ Finset.univ.filter (fun m₀ : Fin (N + 1) ↦ k < m₀),
            2 ^ k.1 * 2 ^ (N - x.1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m₀ _ ↦ ?_
        simp only [Fin.val_castSucc]
        have hm₀ : m₀.1 ≤ N := Nat.le_of_lt_succ m₀.2
        rw [show N + 1 - m₀.1 = (N - m₀.1) + 1 by omega, Nat.pow_succ]; ring
      rw [hsum2]; simp only [Fin.val_last, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.add_comm]
    have hsum_eq : (∑ i : Fin (N + 1),
        ∑ m ∈ Finset.univ.filter (fun m : Fin (N + 2) ↦ i.castSucc < m),
          2 ^ (i.castSucc).1 * 2 ^ (N + 1 - m.1)) =
        2 * (∑ k : Fin (N + 1), ∑ m₀ ∈ Finset.univ.filter (fun m₀ : Fin (N + 1) ↦ k < m₀),
          2 ^ k.1 * 2 ^ (N - m₀.1)) + ∑ k : Fin (N + 1), 2 ^ k.1 := by
      calc _ = ∑ k : Fin (N + 1),
            (2 * (∑ m₀ ∈ Finset.univ.filter (fun m₀ : Fin (N + 1) ↦ k < m₀),
              2 ^ k.1 * 2 ^ (N - m₀.1)) + 2 ^ k.1) := Finset.sum_congr rfl fun k _ ↦ hinner k
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_eq, ih]
    have hg := sum_two_pow_fin (N + 1); dsimp only [N] at hg ⊢
    rw [Nat.add_sub_cancel n 1]
    have hring : 2 * (n * 2 ^ (n + 1) + 1) + 2 ^ (n + 1 + 1) =
        (n + 1) * 2 ^ (n + 1 + 1) + 2 := by rw [Nat.pow_succ (2 : ℕ) (n + 1)]; ring
    omega

/-- For `1 ≤ n`, the number of blue simple inputs of length `n` is `(n - 1) * 2 ^ n + 1`. -/
theorem card_blueSimpleFinset {n : ℕ} (hn : 1 ≤ n) :
    (blueSimpleFinset n).card = (n - 1) * 2 ^ n + 1 := by
  have hinj : Function.Injective (fun p : AliceSimpleParam n × BobSimpleParam n ↦
      (simpleAliceMap n p.1, simpleBobMap n p.2)) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (simpleAliceMap_injective n (Prod.mk.inj h).1)
      (simpleBobMap_injective n (Prod.mk.inj h).2)
  rw [blueSimpleFinset, Finset.card_image_of_injective _ hinj]
  have hprod : (Finset.univ.filter fun p : AliceSimpleParam n × BobSimpleParam n ↦
      p.1.1 < p.2.1).card =
      ∑ k : Fin (n + 1), ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) ↦ k < m),
        2 ^ k.1 * 2 ^ (n - m.1) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    calc ∑ y : Fin (n + 1), ∑ _ : Fin k.1 → Bool, ∑ _ : Fin (n - y.1) → Bool,
          (if k < y then 1 else 0)
      _ = ∑ y : Fin (n + 1), (if k < y then 2 ^ k.1 * 2 ^ (n - y.1) else 0) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hkm : k < m
          · simp_rw [show (if k < m then (1 : ℕ) else 0) = 1 by simp [hkm]]; simp [hkm]
          · simp_rw [show (if k < m then (1 : ℕ) else 0) = 0 by simp [hkm]]; simp [hkm]
      _ = _ := by rw [Finset.sum_filter]
  rw [hprod, sum_blue_aux hn]

private lemma greenParam_level_inj_of_isPartialMono {n : ℕ}
    {A B : Set (Fin n → TernarySym)} (hmono : IsPartialMono (partialSepFun n) (A ×ˢ B))
    {g₁ g₂ : GreenParam n}
    (h₁ : greenSimpleMap n g₁ ∈ A ×ˢ B) (h₂ : greenSimpleMap n g₂ ∈ A ×ˢ B)
    (hk : g₁.1 = g₂.1) : g₁ = g₂ := by
  rcases g₁ with ⟨k₁, u₁, v₁⟩; rcases g₂ with ⟨k₂, u₂, v₂⟩
  dsimp only at hk; subst hk
  have hcross : (simpleAlice k₁ u₁, simpleBob k₁ v₂) ∈ A ×ˢ B := ⟨h₁.1, h₂.2⟩
  have eq1 := hmono.1 h₁ hcross (partialSepFun_simpleAlice_simpleBob k₁ u₁ v₁)
    (partialSepFun_simpleAlice_simpleBob k₁ u₁ v₂)
  have eq2 := hmono.2 hcross h₂ (partialSepFun_simpleAlice_simpleBob k₁ u₁ v₂)
    (partialSepFun_simpleAlice_simpleBob k₁ u₂ v₂)
  rcases greenSimpleOut_inj (eq1.trans eq2) with ⟨rfl, rfl⟩; rfl

/-- If a combinatorial rectangle `A ×ˢ B` is partially monochromatic for `partialSepFun n` and
contains `k` green simple inputs and `b` blue simple inputs, then `k * (k - 1) ≤ 2 * b`
(equivalently `k ^ 2 ≤ 2 * b + k`). -/
theorem sq_green_le_two_mul_blue_add_green_of_isPartialMono {n : ℕ}
    {A B : Set (Fin n → TernarySym)} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hmono : IsPartialMono (partialSepFun n) (A ×ˢ B)) :
    ((greenSimpleFinset n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ B)).card ^ 2 ≤
      2 * ((blueSimpleFinset n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ B)).card +
        ((greenSimpleFinset n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ B)).card := by
  let gp := Finset.univ.filter fun g : GreenParam n ↦
    (greenSimpleMap n g).1 ∈ A ∧ (greenSimpleMap n g).2 ∈ B
  have hgp_mem {g : GreenParam n} (hg : g ∈ gp) : greenSimpleMap n g ∈ A ×ˢ B :=
    (Finset.mem_filter.mp hg).2
  have hgp_img : gp.image (greenSimpleMap n) =
      (greenSimpleFinset n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ B) := by
    ext p; simp only [gp, greenSimpleFinset, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨g, hg, hgp⟩ ↦ ⟨⟨g, hgp⟩, hgp ▸ hg⟩,
      fun ⟨⟨g, hgp⟩, hp⟩ ↦ ⟨g, hgp.symm ▸ hp, hgp⟩⟩
  have hgp_card : gp.card = ((greenSimpleFinset n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ B)).card := by
    rw [← hgp_img, Finset.card_image_of_injective _ (greenSimpleMap_injective n)]
  let ltPairs := gp.offDiag.filter fun pq ↦ pq.1.1 < pq.2.1
  let gtPairs := gp.offDiag.filter fun pq ↦ pq.2.1 < pq.1.1
  have hunion : ltPairs ∪ gtPairs = gp.offDiag := by
    ext ⟨g₁, g₂⟩
    simp only [ltPairs, gtPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨fun h ↦ h.elim And.left And.left, fun ⟨hg₁, hg₂, hne⟩ ↦ ?_⟩
    rcases lt_trichotomy g₁.1 g₂.1 with hlt | heq | hgt
    · exact Or.inl ⟨⟨hg₁, hg₂, hne⟩, hlt⟩
    · exact (hne (greenParam_level_inj_of_isPartialMono hmono (hgp_mem hg₁) (hgp_mem hg₂)
        heq)).elim
    · exact Or.inr ⟨⟨hg₁, hg₂, hne⟩, hgt⟩
  have hdisj : Disjoint ltPairs gtPairs := Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hswap : gtPairs = ltPairs.image Prod.swap := by
    ext ⟨g₁, g₂⟩
    simp only [gtPairs, ltPairs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    exact ⟨fun ⟨⟨h1, h2, hne⟩, hlt⟩ ↦ ⟨g₂, g₁, ⟨⟨h2, h1, hne.symm⟩, hlt⟩, rfl, rfl⟩,
      fun ⟨_, _, ⟨⟨ha, hb, hne⟩, hlt⟩, ha', hb'⟩ ↦
        ha' ▸ hb' ▸ ⟨⟨hb, ha, hne.symm⟩, hlt⟩⟩
  have hgt_card : gtPairs.card = ltPairs.card := by
    rw [hswap, Finset.card_image_of_injective _ Prod.swap_injective]
  have hoff : gp.card * gp.card - gp.card = 2 * ltPairs.card := by
    rw [← Finset.offDiag_card, ← hunion, Finset.card_union_of_disjoint hdisj, hgt_card]; omega
  let crossMap : GreenParam n × GreenParam n → (Fin n → TernarySym) × (Fin n → TernarySym) :=
    fun pq ↦ ((greenSimpleMap n pq.1).1, (greenSimpleMap n pq.2).2)
  have hcross_sub : ltPairs.image crossMap ⊆
      (blueSimpleFinset n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ B) := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨⟨g₁, g₂⟩, hg, rfl⟩
    have hg' := Finset.mem_filter.mp hg
    have hg1 := hgp_mem (Finset.mem_offDiag.mp hg'.1).1
    have hg2 := hgp_mem (Finset.mem_offDiag.mp hg'.1).2.1
    simp only [Finset.mem_filter, blueSimpleFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨(⟨g₁.1, g₁.2.1⟩, ⟨g₂.1, g₂.2.2⟩), hg'.2, rfl⟩, hg1.1, hg2.2⟩
  have hcross_inj : Set.InjOn crossMap (ltPairs : Set (GreenParam n × GreenParam n)) := by
    rintro ⟨g₁, g₂⟩ hg ⟨g₁', g₂'⟩ hg' heq
    have hg1 := hgp_mem (Finset.mem_offDiag.mp (Finset.mem_filter.mp hg).1).1
    have hg2 := hgp_mem (Finset.mem_offDiag.mp (Finset.mem_filter.mp hg).1).2.1
    have hg1' := hgp_mem (Finset.mem_offDiag.mp (Finset.mem_filter.mp hg').1).1
    have hg2' := hgp_mem (Finset.mem_offDiag.mp (Finset.mem_filter.mp hg').1).2.1
    rcases Prod.mk.inj heq with ⟨ha, hb⟩
    have hk₁ : g₁.1 = g₁'.1 :=
      (Sigma.mk.inj_iff.mp (simpleAliceMap_injective n (a₁ := ⟨g₁.1, g₁.2.1⟩)
        (a₂ := ⟨g₁'.1, g₁'.2.1⟩) ha)).1
    have hk₂ : g₂.1 = g₂'.1 :=
      (Sigma.mk.inj_iff.mp (simpleBobMap_injective n (a₁ := ⟨g₂.1, g₂.2.2⟩)
        (a₂ := ⟨g₂'.1, g₂'.2.2⟩) hb)).1
    exact Prod.ext (greenParam_level_inj_of_isPartialMono hmono hg1 hg1' hk₁)
      (greenParam_level_inj_of_isPartialMono hmono hg2 hg2' hk₂)
  have hlt_le : ltPairs.card ≤
      ((blueSimpleFinset n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ B)).card := by
    rw [← Finset.card_image_of_injOn hcross_inj]; exact Finset.card_le_card hcross_sub
  rw [← hgp_card, sq]
  have hge : gp.card ≤ gp.card * gp.card := Nat.le_mul_self gp.card
  omega

/-- **Exact Partition Lower Bound**: for every `1 ≤ n`, if `partialSepFun n` has local classical
communication complexity at most `c`, then
`((n + 1) * 2 ^ n) ^ 2 ≤ 2 ^ c * ((3 * n - 1) * 2 ^ n + 2)`. -/
theorem sq_green_le_two_pow_mul_of_hasLocalClassicalComplexity {n c : ℕ} (hn : 1 ≤ n)
    (hc : HasLocalClassicalComplexity (partialSepFun n) c) :
    ((n + 1) * 2 ^ n) ^ 2 ≤ 2 ^ c * ((3 * n - 1) * 2 ^ n + 2) := by
  classical
  rcases partialSepFun_exists_partialMono_partition hc with
    ⟨L, hLc, A, B, hdisj, huniq, hmono⟩
  let gCell (i : Fin L) := (greenSimpleFinset n).filter (fun p ↦ p.1 ∈ A i ∧ p.2 ∈ B i)
  let bCell (i : Fin L) := (blueSimpleFinset n).filter (fun p ↦ p.1 ∈ A i ∧ p.2 ∈ B i)
  have hPart (S : Finset ((Fin n → TernarySym) × (Fin n → TernarySym))) :
      (∑ i : Fin L, (S.filter (fun p ↦ p.1 ∈ A i ∧ p.2 ∈ B i)).card) = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨x, y⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      refine ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ ?_⟩
      obtain ⟨i, hi, _⟩ := huniq x y; exact ⟨i, hp, hi⟩
    · intro i _ j _ hij; dsimp only [Function.onFun]
      exact Finset.disjoint_left.mpr fun ⟨x, y⟩ hi hj ↦ Set.disjoint_left.mp (hdisj hij)
        (show (x, y) ∈ A i ×ˢ B i from (Finset.mem_filter.mp hi).2)
        (show (x, y) ∈ A j ×ˢ B j from (Finset.mem_filter.mp hj).2)
  have hsumG : (∑ i : Fin L, (gCell i).card) = (n + 1) * 2 ^ n := by
    simpa [gCell] using hPart (greenSimpleFinset n)
  have hsumB : (∑ i : Fin L, (bCell i).card) = (n - 1) * 2 ^ n + 1 := by
    rw [show (∑ i : Fin L, (bCell i).card) = (blueSimpleFinset n).card from
      hPart (blueSimpleFinset n), card_blueSimpleFinset hn]
  have hsumSq : (∑ i : Fin L, (gCell i).card ^ 2) ≤ (3 * n - 1) * 2 ^ n + 2 := by
    calc ∑ i : Fin L, (gCell i).card ^ 2
      _ ≤ ∑ i : Fin L, (2 * (bCell i).card + (gCell i).card) := Finset.sum_le_sum fun i _ ↦
          sq_green_le_two_mul_blue_add_green_of_isPartialMono (hmono i)
      _ = 2 * (∑ i : Fin L, (bCell i).card) + ∑ i : Fin L, (gCell i).card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * ((n - 1) * 2 ^ n + 1) + (n + 1) * 2 ^ n := by rw [hsumB, hsumG]
      _ = (3 * n - 1) * 2 ^ n + 2 := by
          calc 2 * ((n - 1) * 2 ^ n + 1) + (n + 1) * 2 ^ n
            _ = (2 * (n - 1) + (n + 1)) * 2 ^ n + 2 := by ring
            _ = (3 * n - 1) * 2 ^ n + 2 := by rw [show 2 * (n - 1) + (n + 1) = 3 * n - 1 by omega]
  have hcs_real : ((∑ i : Fin L, ((gCell i).card : ℝ) * 1) ^ 2) ≤
      (∑ i : Fin L, ((gCell i).card : ℝ) ^ 2) * (∑ _ : Fin L, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ((gCell i).card : ℝ)) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcs_real
  have hcs_nat : (∑ i : Fin L, (gCell i).card) ^ 2 ≤ (∑ i : Fin L, (gCell i).card ^ 2) * L := by
    exact_mod_cast hcs_real
  rw [hsumG, Nat.mul_comm _ L] at hcs_nat
  exact hcs_nat.trans (Nat.mul_le_mul hLc hsumSq)

/-! ### Section 3.5(b): Logarithmic Lower Bound, Asymptotics, and Ceiling Discrepancy -/

/-- Explicit positive logarithmic residual in the local classical complexity lower bound for
`partialSepFun`. -/
noncomputable def partialSepLocalExcess (n : ℕ) : ℝ :=
  if n = 0 then 0
  else Real.logb 2 (3 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n /
    ((n : ℝ) * ((3 * (n : ℝ) - 1) * (2 : ℝ) ^ n + 2)))

lemma partialSepLocalExcess_def (n : ℕ) :
    partialSepLocalExcess n = if n = 0 then 0
      else Real.logb 2 (3 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n /
        ((n : ℝ) * ((3 * (n : ℝ) - 1) * (2 : ℝ) ^ n + 2))) := by rfl

private lemma ratio_gt_one_and_le {n : ℕ} (hn : 1 ≤ n) :
    1 < 3 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n /
        ((n : ℝ) * ((3 * (n : ℝ) - 1) * (2 : ℝ) ^ n + 2)) ∧
      3 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n /
        ((n : ℝ) * ((3 * (n : ℝ) - 1) * (2 : ℝ) ^ n + 2)) ≤ 1 + 5 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow_gt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set D : ℝ := (n : ℝ) * ((3 * (n : ℝ) - 1) * (2 : ℝ) ^ n + 2)
  have hD_gt : 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n < D := by
    have h3 : 2 * (n : ℝ) ≤ 3 * (n : ℝ) - 1 := by linarith
    have hmul : 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤
        (n : ℝ) * ((3 * (n : ℝ) - 1) * (2 : ℝ) ^ n) := by
      calc 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n = (n : ℝ) * (2 * (n : ℝ)) * (2 : ℝ) ^ n := by ring
        _ ≤ (n : ℝ) * (3 * (n : ℝ) - 1) * (2 : ℝ) ^ n := by gcongr
        _ = (n : ℝ) * ((3 * (n : ℝ) - 1) * (2 : ℝ) ^ n) := by ring
    dsimp only [D]; linarith
  have hD_pos : 0 < D := lt_trans (by positivity) hD_gt
  have hdiff : 3 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n - D =
      (7 * (n : ℝ) + 3) * (2 : ℝ) ^ n - 2 * (n : ℝ) := by dsimp only [D]; ring
  refine ⟨by rw [one_lt_div hD_pos]; nlinarith, ?_⟩
  rw [div_le_iff₀ hD_pos]
  have h5 : 5 / (n : ℝ) * (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) = 10 * (n : ℝ) * (2 : ℝ) ^ n := by
    field_simp; norm_num
  have hle5 : 5 / (n : ℝ) * (2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) ≤ 5 / (n : ℝ) * D :=
    mul_le_mul_of_nonneg_left hD_gt.le (by positivity)
  have h7 : (7 * (n : ℝ) + 3) * (2 : ℝ) ^ n ≤ 10 * (n : ℝ) * (2 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_right (by linarith) hpow_pos.le
  linarith [show (1 + 5 / (n : ℝ)) * D = D + 5 / (n : ℝ) * D by ring]

/-- For every `1 ≤ n` and every `c` with `HasLocalClassicalComplexity (partialSepFun n) c`,
`(n : ℝ) + Real.logb 2 n - Real.logb 2 3 + partialSepLocalExcess n ≤ c` and
`0 < partialSepLocalExcess n`. -/
theorem le_of_hasLocalClassicalComplexity_partialSepFun {n c : ℕ} (hn : 1 ≤ n)
    (hc : HasLocalClassicalComplexity (partialSepFun n) c) :
    0 < partialSepLocalExcess n ∧
      (n : ℝ) + Real.logb 2 n - Real.logb 2 3 + partialSepLocalExcess n ≤ (c : ℝ) := by
  have hsq : (((n : ℝ) + 1) * (2 : ℝ) ^ n) ^ 2 ≤
      (2 : ℝ) ^ c * ((3 * (n : ℝ) - 1) * (2 : ℝ) ^ n + 2) := by
    have hnat := sq_green_le_two_pow_mul_of_hasLocalClassicalComplexity hn hc
    have hsub : ((3 * n - 1 : ℕ) : ℝ) = 3 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hcast : ((((n + 1) * 2 ^ n) ^ 2 : ℕ) : ℝ) ≤
        ((2 ^ c * ((3 * n - 1) * 2 ^ n + 2) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [hsub] at hcast; simpa [hsub] using hcast
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hden_pos : (0 : ℝ) < (3 * (n : ℝ) - 1) * (2 : ℝ) ^ n + 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ 3 * (n : ℝ) - 1 := by linarith
    positivity
  have hex_pos : 0 < partialSepLocalExcess n := by
    simp only [partialSepLocalExcess, hn0, ↓reduceIte]
    exact Real.logb_pos (by norm_num) (ratio_gt_one_and_le hn).1
  refine ⟨hex_pos, ?_⟩
  have hprod_le : ((n : ℝ) * (2 : ℝ) ^ n / 3) *
      (3 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n /
        ((n : ℝ) * ((3 * (n : ℝ) - 1) * (2 : ℝ) ^ n + 2))) ≤ (2 : ℝ) ^ c := by
    have heq : ((n : ℝ) * (2 : ℝ) ^ n / 3) *
        (3 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n /
          ((n : ℝ) * ((3 * (n : ℝ) - 1) * (2 : ℝ) ^ n + 2))) =
        (((n : ℝ) + 1) * (2 : ℝ) ^ n) ^ 2 / ((3 * (n : ℝ) - 1) * (2 : ℝ) ^ n + 2) := by
      field_simp
    rw [heq, div_le_iff₀ hden_pos]; linarith
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hprod_le
  have hlhs : Real.logb 2 (((n : ℝ) * (2 : ℝ) ^ n / 3) *
      (3 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n /
        ((n : ℝ) * ((3 * (n : ℝ) - 1) * (2 : ℝ) ^ n + 2)))) =
      (n : ℝ) + Real.logb 2 n - Real.logb 2 3 + partialSepLocalExcess n := by
    simp only [partialSepLocalExcess, hn0, ↓reduceIte]
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_div (by positivity) (by norm_num),
      Real.logb_mul hn_pos.ne' hpow_pos.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  have hrhs : Real.logb 2 ((2 : ℝ) ^ c) = (c : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  linarith

private lemma hasLocalClassicalComplexity_self (n : ℕ) :
    HasLocalClassicalComplexity (partialSepFun n)
      (localClassicalComplexity (partialSepFun n)) := by
  rw [localClassicalComplexity_def]
  exact Nat.sInf_mem (s := {d | HasLocalClassicalComplexity (partialSepFun n) d})
    ⟨_, hasLocalClassicalComplexity_partialSepFun n⟩

/-- **Strict Logarithmic Lower Bound**: for every `1 ≤ n`,
`(n : ℝ) + Real.logb 2 n - Real.logb 2 3 < localClassicalComplexity (partialSepFun n)`. -/
theorem lt_localClassicalComplexity_partialSepFun {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) + Real.logb 2 n - Real.logb 2 3 <
      (localClassicalComplexity (partialSepFun n) : ℝ) := by
  rcases le_of_hasLocalClassicalComplexity_partialSepFun hn
    (hasLocalClassicalComplexity_self n) with ⟨hpos, hle⟩
  linarith

/-- **Asymptotic Lower Bound**: `partialSepLocalExcess` tends to `0` at infinity and satisfies
`(n : ℝ) + Real.logb 2 n - Real.logb 2 3 + partialSepLocalExcess n ≤
  localClassicalComplexity (partialSepFun n)` for all `1 ≤ n`. -/
theorem exists_tendsto_zero_localClassicalComplexity_partialSepFun :
    Filter.Tendsto partialSepLocalExcess Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) + Real.logb 2 n - Real.logb 2 3 + partialSepLocalExcess n ≤
          (localClassicalComplexity (partialSepFun n) : ℝ) := by
  refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, fun n hn ↦
    (le_of_hasLocalClassicalComplexity_partialSepFun hn (hasLocalClassicalComplexity_self n)).2⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (5 / (Real.log 2 * ε))
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rcases ratio_gt_one_and_le hn1 with ⟨hgt1, hle5⟩
  have hex_pos : 0 < partialSepLocalExcess n :=
    (le_of_hasLocalClassicalComplexity_partialSepFun hn1
      (hasLocalClassicalComplexity_partialSepFun n)).1
  have hex_le : partialSepLocalExcess n ≤ 5 / (Real.log 2 * (n : ℝ)) := by
    simp only [partialSepLocalExcess, hn0, ↓reduceIte, Real.logb]
    have hlog_le : Real.log (3 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n /
        ((n : ℝ) * ((3 * (n : ℝ) - 1) * (2 : ℝ) ^ n + 2))) ≤ 5 / (n : ℝ) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    rw [div_le_iff₀ hlog2]
    calc Real.log _ ≤ 5 / (n : ℝ) := hlog_le
      _ = 5 / (Real.log 2 * (n : ℝ)) * Real.log 2 := by field_simp
  have hN_lt : 5 / (Real.log 2 * ε) < (n : ℝ) :=
    hN.trans_le (by exact_mod_cast (show N ≤ n by omega))
  have hlt_eps : 5 / (Real.log 2 * (n : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ (by positivity)] at hN_lt; linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos hex_pos]
  exact hex_le.trans_lt hlt_eps

/-- For every `3 ≤ n`, the local classical complexity of `partialSepFun n` strictly exceeds its
malicious half-duplex complexity `n`, growing by more than `Real.logb 2 n - Real.logb 2 3`. -/
theorem halfDuplex_lt_localClassicalComplexity_partialSepFun {n : ℕ} (hn : 3 ≤ n) :
    halfDuplexComplexity (partialSepFun n) < localClassicalComplexity (partialSepFun n) ∧
      (halfDuplexComplexity (partialSepFun n) : ℝ) + Real.logb 2 n - Real.logb 2 3 <
        (localClassicalComplexity (partialSepFun n) : ℝ) := by
  have hlt := lt_localClassicalComplexity_partialSepFun (by omega : 1 ≤ n)
  have hlog : Real.logb 2 3 ≤ Real.logb 2 n :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hn)
  rw [halfDuplexComplexity_partialSepFun]
  have hcast : (n : ℝ) < (localClassicalComplexity (partialSepFun n) : ℝ) := by linarith
  exact ⟨by exact_mod_cast hcast, hlt⟩

/-- **Infinite-Family Ceiling Refutation**: for every `3 ≤ k`, setting `n = 2 ^ k + 1` and
`c = 2 ^ k + k` satisfies the partition inequality
`((n + 1) * 2 ^ n) ^ 2 ≤ 2 ^ c * ((3 * n - 1) * 2 ^ n + 2)` while violating the rounded expression
`n + ⌈log₂ n⌉ - log₂ 3` by more than `2 / 5` bits. -/
theorem errata_local_bound_ceiling_infinite_family {k : ℕ} (hk : 3 ≤ k) :
    let n : ℕ := 2 ^ k + 1
    let c : ℕ := 2 ^ k + k
    ((n + 1) * 2 ^ n) ^ 2 ≤ 2 ^ c * ((3 * n - 1) * 2 ^ n + 2) ∧
      (c : ℝ) + 2 / 5 < (n : ℝ) + (Nat.clog 2 n : ℝ) - Real.logb 2 3 := by
  intro n c; constructor
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have hp : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
    have hc_pow : 2 ^ c = 2 ^ n * (4 * 2 ^ m) := by
      dsimp only [c, n]
      calc 2 ^ (2 ^ (m + 3) + (m + 3)) = 2 ^ (2 ^ (m + 3)) * 2 ^ (m + 3) := by rw [Nat.pow_add]
        _ = (2 ^ (2 ^ (m + 3)) * 2) * (4 * 2 ^ m) := by rw [hp]; ring
        _ = 2 ^ (2 ^ (m + 3) + 1) * (4 * 2 ^ m) := by rw [← Nat.pow_succ]
    have hsub : 3 * n - 1 = 24 * 2 ^ m + 2 := by dsimp only [n]; rw [hp]; omega
    have hn1 : n + 1 = 8 * 2 ^ m + 2 := by dsimp only [n]; rw [hp]
    rw [hn1, hsub, hc_pow]
    set P : ℕ := 2 ^ n; set Q : ℕ := 2 ^ m
    have hQ : 1 ≤ Q := Nat.one_le_pow m 2 (by omega)
    have hQP : ((8 * Q + 2) * P) ^ 2 ≤ (96 * Q ^ 2 + 8 * Q) * P ^ 2 := by
      calc ((8 * Q + 2) * P) ^ 2 = (8 * Q + 2) ^ 2 * P ^ 2 := by ring
        _ ≤ (96 * Q ^ 2 + 8 * Q) * P ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
    have hrhs : (96 * Q ^ 2 + 8 * Q) * P ^ 2 ≤ P * (4 * Q) * ((24 * Q + 2) * P + 2) := by
      calc (96 * Q ^ 2 + 8 * Q) * P ^ 2 = P * (4 * Q) * ((24 * Q + 2) * P) := by ring
        _ ≤ P * (4 * Q) * ((24 * Q + 2) * P + 2) := Nat.mul_le_mul_left _ (by omega)
    exact hQP.trans hrhs
  · have hclog : Nat.clog 2 n = k + 1 := by
      refine le_antisymm (Nat.clog_le_of_le_pow ?_)
        (Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mpr ?_))
      · dsimp only [n]; rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by omega); omega
      · dsimp only [n]; omega
    have hlog3 : Real.logb 2 3 < 8 / 5 := by
      have hlt := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity)
        (show (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) by norm_num)
      rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlt
      norm_num at hlt; linarith
    rw [hclog]; dsimp only [n, c]; push_cast; linarith

/-- **Concrete Ceiling Counterexample (`n = 9, c = 11`)**: at `n = 9` and `c = 11`, the partition
inequality holds whereas `11 + 2 / 5 < 9 + Nat.clog 2 9 - Real.logb 2 3`. -/
theorem errata_local_bound_ceiling_counterexample :
    ((9 + 1) * 2 ^ 9) ^ 2 ≤ 2 ^ 11 * ((3 * 9 - 1) * 2 ^ 9 + 2) ∧
      (11 : ℝ) + 2 / 5 < (9 : ℝ) + (Nat.clog 2 9 : ℝ) - Real.logb 2 3 := by
  simpa using errata_local_bound_ceiling_infinite_family (k := 3) le_rfl

end Papers.arxiv_2405_16881
