module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Core Definitions: Tiling Systems, Bounded CI Implication, and $\mathrm{coNEXPTIME}$-Hardness

Foundational definitions, decision languages, base-2 Shannon information measures, complexity
classes ($\mathrm{NEXPTIME}$, $\mathrm{coNEXPTIME}$), and canonical binary list encodings for the
formalization of Michał Makowski's paper *On the Complexity of the Conditional Independence
Implication Problem With Bounded Cardinalities* (`arXiv:2408.02550v1`).

## Main declarations

- **Tiling systems & problems**: `TilingSystem`, `IsWangSystem`, `IsValidTiling`,
  `IsPeriodicTiling`, `BinaryBoundedTilingInst`, `binaryBoundedTilingLang`,
  `PeriodicBoundedTilingInst`, `periodicBoundedTilingLang`, `PowTwoPeriodicTilingInst`,
  `powTwoPeriodicTilingLang`.
- **Finite discrete random variables & Bounded CI Implication**: `CITriple`,
  `CITriple.IsDisjoint`, `BoundedCIInst`, `BoundedCIInst.IsDisjoint`,
  `BoundedCIInst.IsConstantBounded`, `JointDiscreteTuple`, `JointDiscreteTuple.supportCard`,
  `JointDiscreteTuple.proj`, `entropyBits`, `condEntropyBits`, `condMutualInfoBits`,
  `mutualInfoBits`, `BoundedCIInst.Holds`, `boundedCILang`, `constantBoundedCILang`,
  `disjointBoundedCILang`, `disjointConstantBoundedCILang`.
- **Complexity classes & encodings**: `InNEXPTIME`, `InCoNEXPTIME`, `IsNEXPTIMEHard`,
  `IsCoNEXPTIMEHard`, `isCoNEXPTIMEHard_compl_of_isNEXPTIMEHard`,
  `IsCoNEXPTIMEHard.of_manyOneReducible_compl`, `encodeTilingSystem`,
  `encodeBinaryBoundedTilingInst`, `encodePeriodicBoundedTilingInst`,
  `encodePowTwoPeriodicTilingInst`, `encodeBoundedCIInst`.

## Source correspondence

- `ci-conexptime.tex`, Section 2 (`Problem statement`) and
  Section 3: decision problems `Bounded CI Implication`,
  `Constant-bounded CI Implication`, `Binary Bounded Tiling`, `Periodic Bounded Tiling`,
  `Power-of-two Periodic Bounded Tiling`, tiling systems, and Wang tile characterization.
- `ci-conexptime.tex`, Section 4.1 (`Preliminaries`): base-2
  Shannon entropy, conditional entropy, mutual information, and conditional mutual information.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open Computability InformationTheory

/-! ### Section 1: Tiling Systems and Tiling Decision Problems -/

/-- A finite tiling system $\mathcal{D} = (D, H, V)$ with tile set `Fin numTiles` and horizontal
and vertical neighbor compatibility predicates `horiz` and `vert`. -/
structure TilingSystem where
  /-- Number of distinct tile types. -/
  numTiles : ℕ
  /-- Horizontal adjacency: `horiz a b = true` iff `b` may appear immediately right of `a`. -/
  horiz : Fin numTiles → Fin numTiles → Bool
  /-- Vertical adjacency: `vert a b = true` iff `b` may appear immediately above `a`. -/
  vert : Fin numTiles → Fin numTiles → Bool
  deriving DecidableEq

/-- Wang tile characterization (van Emde Boas 1997): a tiling system is realizable by colored-edge
Wang tiles iff both `horiz` and `vert` satisfy the rectangular closure condition
$(a\,R\,b \land a\,R\,c \land d\,R\,b) \implies d\,R\,c$. -/
def IsWangSystem (D : TilingSystem) : Prop :=
  (∀ a b c d : Fin D.numTiles,
    D.horiz a b = true → D.horiz a c = true → D.horiz d b = true → D.horiz d c = true) ∧
  (∀ a b c d : Fin D.numTiles,
    D.vert a b = true → D.vert a c = true → D.vert d b = true → D.vert d c = true)

/-- Definitional unfolding of `IsWangSystem`. -/
lemma isWangSystem_def (D : TilingSystem) :
    IsWangSystem D =
      ((∀ a b c d : Fin D.numTiles,
        D.horiz a b = true → D.horiz a c = true → D.horiz d b = true → D.horiz d c = true) ∧
      (∀ a b c d : Fin D.numTiles,
        D.vert a b = true → D.vert a c = true → D.vert d b = true → D.vert d c = true)) := by
  unfold IsWangSystem; rfl

/-- A `k × l` tiling `f : Fin k → Fin l → Fin D.numTiles` is valid for `D` if all interior
horizontal and vertical adjacent pairs satisfy `D.horiz` and `D.vert`. -/
def IsValidTiling (D : TilingSystem) {k l : ℕ} (f : Fin k → Fin l → Fin D.numTiles) : Prop :=
  (∀ (m : ℕ) (hm : m + 1 < k) (n : Fin l),
    D.horiz (f ⟨m, by omega⟩ n) (f ⟨m + 1, hm⟩ n) = true) ∧
  (∀ (m : Fin k) (n : ℕ) (hn : n + 1 < l),
    D.vert (f m ⟨n, by omega⟩) (f m ⟨n + 1, hn⟩) = true)

/-- Definitional unfolding of `IsValidTiling`. -/
lemma isValidTiling_def (D : TilingSystem) {k l : ℕ} (f : Fin k → Fin l → Fin D.numTiles) :
    IsValidTiling D f =
      ((∀ (m : ℕ) (hm : m + 1 < k) (n : Fin l),
        D.horiz (f ⟨m, by omega⟩ n) (f ⟨m + 1, hm⟩ n) = true) ∧
      (∀ (m : Fin k) (n : ℕ) (hn : n + 1 < l),
        D.vert (f m ⟨n, by omega⟩) (f m ⟨n + 1, hn⟩) = true)) := by
  unfold IsValidTiling; rfl

/-- A `k × l` tiling `f` is periodic for `D` if it is valid and additionally satisfies wrap-around
horizontal compatibility `(f(k-1, n), f(0, n)) ∈ H` and vertical compatibility
`(f(m, l-1), f(m, 0)) ∈ V`. -/
def IsPeriodicTiling (D : TilingSystem) {k l : ℕ} (f : Fin k → Fin l → Fin D.numTiles) : Prop :=
  IsValidTiling D f ∧
  (∀ (hk : 0 < k) (n : Fin l),
    D.horiz (f ⟨k - 1, by omega⟩ n) (f ⟨0, hk⟩ n) = true) ∧
  (∀ (m : Fin k) (hl : 0 < l),
    D.vert (f m ⟨l - 1, by omega⟩) (f m ⟨0, hl⟩) = true)

/-- Definitional unfolding of `IsPeriodicTiling`. -/
lemma isPeriodicTiling_def (D : TilingSystem) {k l : ℕ}
    (f : Fin k → Fin l → Fin D.numTiles) :
    IsPeriodicTiling D f =
      (IsValidTiling D f ∧
      (∀ (hk : 0 < k) (n : Fin l),
        D.horiz (f ⟨k - 1, by omega⟩ n) (f ⟨0, hk⟩ n) = true) ∧
      (∀ (m : Fin k) (hl : 0 < l),
        D.vert (f m ⟨l - 1, by omega⟩) (f m ⟨0, hl⟩) = true)) := by
  unfold IsPeriodicTiling; rfl

/-- Instance of `Binary Bounded Tiling`: tiling system `D`, starting tile `startTile`, and target
square side length `size` (given in binary). -/
structure BinaryBoundedTilingInst where
  /-- The tiling system. -/
  D : TilingSystem
  /-- Starting tile placed at `(0, 0)`. -/
  startTile : Fin D.numTiles
  /-- Side length `k` of the square tiling (encoded in binary). -/
  size : ℕ
  deriving DecidableEq

/-- Language of positive instances of `Binary Bounded Tiling`: `0 < size` and there exists a
valid `size × size` tiling `f` by `D` with `f(0, 0) = startTile`. -/
def binaryBoundedTilingLang : Set BinaryBoundedTilingInst :=
  {inst | ∃ (hk : 0 < inst.size) (f : Fin inst.size → Fin inst.size → Fin inst.D.numTiles),
    IsValidTiling inst.D f ∧ f ⟨0, hk⟩ ⟨0, hk⟩ = inst.startTile}

/-- Membership characterization for `binaryBoundedTilingLang`. -/
@[simp] lemma mem_binaryBoundedTilingLang_iff (inst : BinaryBoundedTilingInst) :
    inst ∈ binaryBoundedTilingLang ↔
      ∃ (hk : 0 < inst.size) (f : Fin inst.size → Fin inst.size → Fin inst.D.numTiles),
        IsValidTiling inst.D f ∧ f ⟨0, hk⟩ ⟨0, hk⟩ = inst.startTile := by
  unfold binaryBoundedTilingLang; rfl

/-- Instance of `Periodic Bounded Tiling`: tiling system `D`, designated tile `targetTile`, and
upper bounds `maxWidth`, `maxHeight` (given in binary). -/
structure PeriodicBoundedTilingInst where
  /-- The tiling system. -/
  D : TilingSystem
  /-- Designated tile required to appear in the periodic tiling. -/
  targetTile : Fin D.numTiles
  /-- Maximum width `m` (encoded in binary). -/
  maxWidth : ℕ
  /-- Maximum height `n` (encoded in binary). -/
  maxHeight : ℕ
  deriving DecidableEq

/-- Language of positive instances of `Periodic Bounded Tiling`: there exist `1 ≤ k ≤ maxWidth`
and `1 ≤ l ≤ maxHeight` and a periodic `k × l` tiling `f` by `D` containing `targetTile`. -/
def periodicBoundedTilingLang : Set PeriodicBoundedTilingInst :=
  {inst | ∃ (k l : ℕ), 0 < k ∧ k ≤ inst.maxWidth ∧ 0 < l ∧ l ≤ inst.maxHeight ∧
    ∃ (f : Fin k → Fin l → Fin inst.D.numTiles),
      IsPeriodicTiling inst.D f ∧ ∃ (i : Fin k) (j : Fin l), f i j = inst.targetTile}

/-- Membership characterization for `periodicBoundedTilingLang`. -/
@[simp] lemma mem_periodicBoundedTilingLang_iff (inst : PeriodicBoundedTilingInst) :
    inst ∈ periodicBoundedTilingLang ↔
      ∃ (k l : ℕ), 0 < k ∧ k ≤ inst.maxWidth ∧ 0 < l ∧ l ≤ inst.maxHeight ∧
        ∃ (f : Fin k → Fin l → Fin inst.D.numTiles),
          IsPeriodicTiling inst.D f ∧ ∃ (i : Fin k) (j : Fin l), f i j = inst.targetTile := by
  unfold periodicBoundedTilingLang; rfl

/-- Instance of `Power-of-two Periodic Bounded Tiling`: exponents `expWidth`, `expHeight` (given
in unary), tiling system `D`, and designated tile `targetTile`. -/
structure PowTwoPeriodicTilingInst where
  /-- Exponent `m` (encoded in unary), bounding width by `2 ^ m`. -/
  expWidth : ℕ
  /-- Exponent `n` (encoded in unary), bounding height by `2 ^ n`. -/
  expHeight : ℕ
  /-- The tiling system. -/
  D : TilingSystem
  /-- Designated tile required to appear in the periodic tiling. -/
  targetTile : Fin D.numTiles
  deriving DecidableEq

/-- Language of positive instances of `Power-of-two Periodic Bounded Tiling`. -/
def powTwoPeriodicTilingLang : Set PowTwoPeriodicTilingInst :=
  {inst | ⟨inst.D, inst.targetTile, 2 ^ inst.expWidth, 2 ^ inst.expHeight⟩ ∈
    periodicBoundedTilingLang}

/-- Membership characterization for `powTwoPeriodicTilingLang`. -/
@[simp] lemma mem_powTwoPeriodicTilingLang_iff (inst : PowTwoPeriodicTilingInst) :
    inst ∈ powTwoPeriodicTilingLang ↔
      ⟨inst.D, inst.targetTile, 2 ^ inst.expWidth, 2 ^ inst.expHeight⟩ ∈
        periodicBoundedTilingLang := by
  unfold powTwoPeriodicTilingLang; rfl

/-! ### Section 2: Finite Discrete Random Variables, Base-2 Information Measures, & Bounded CI -/

/-- A conditional independence triple `(A, B, C)` of variable-index subsets of `Fin n`,
representing the statement $I(X_A; X_B \mid X_C) = 0$. -/
structure CITriple (n : ℕ) where
  /-- Left variable index subset `A`. -/
  A : Finset (Fin n)
  /-- Right variable index subset `B`. -/
  B : Finset (Fin n)
  /-- Conditioning variable index subset `C`. -/
  C : Finset (Fin n)
  deriving DecidableEq

/-- Pairwise disjointness of a CI triple `(A, B, C)`. -/
def CITriple.IsDisjoint {n : ℕ} (t : CITriple n) : Prop :=
  Disjoint t.A t.B ∧ Disjoint t.B t.C ∧ Disjoint t.A t.C

/-- Definitional unfolding of `CITriple.IsDisjoint`. -/
lemma ciTriple_isDisjoint_def {n : ℕ} (t : CITriple n) :
    t.IsDisjoint = (Disjoint t.A t.B ∧ Disjoint t.B t.C ∧ Disjoint t.A t.C) := by
  unfold CITriple.IsDisjoint; rfl

/-- An instance of `Bounded CI Implication`: `numPremises` premise triples and one conclusion
triple over `numVars` random variables with per-variable cardinality bounds `bounds`. -/
structure BoundedCIInst where
  /-- Number `m` of premise CI statements (given in unary). -/
  numPremises : ℕ
  /-- Number `n` of random variables (given in unary). -/
  numVars : ℕ
  /-- The `m` premise CI triples `(A_i, B_i, C_i)`. -/
  premises : Fin numPremises → CITriple numVars
  /-- The conclusion CI triple `(A_{m+1}, B_{m+1}, C_{m+1})`. -/
  conclusion : CITriple numVars
  /-- Cardinality upper bounds `K_j` for each variable `j : Fin numVars` (given in binary). -/
  bounds : Fin numVars → ℕ
  deriving DecidableEq

/-- A `BoundedCIInst` is disjoint if every premise triple and the conclusion triple are
pairwise disjoint. -/
def BoundedCIInst.IsDisjoint (inst : BoundedCIInst) : Prop :=
  (∀ i : Fin inst.numPremises, (inst.premises i).IsDisjoint) ∧ inst.conclusion.IsDisjoint

/-- Definitional unfolding of `BoundedCIInst.IsDisjoint`. -/
lemma boundedCIInst_isDisjoint_def (inst : BoundedCIInst) :
    inst.IsDisjoint =
      ((∀ i : Fin inst.numPremises, (inst.premises i).IsDisjoint) ∧
        inst.conclusion.IsDisjoint) := by
  unfold BoundedCIInst.IsDisjoint; rfl

/-- A `BoundedCIInst` is constant-bounded (binary) if every variable has cardinality bound `2`. -/
def BoundedCIInst.IsConstantBounded (inst : BoundedCIInst) : Prop :=
  ∀ j : Fin inst.numVars, inst.bounds j = 2

/-- Definitional unfolding of `BoundedCIInst.IsConstantBounded`. -/
lemma boundedCIInst_isConstantBounded_def (inst : BoundedCIInst) :
    inst.IsConstantBounded = (∀ j : Fin inst.numVars, inst.bounds j = 2) := by
  unfold BoundedCIInst.IsConstantBounded; rfl

/-- A joint distribution of `n` finite discrete random variables over a nonempty finite sample
space `Fin cardΩ` taking values in `Fin valBound`. -/
structure JointDiscreteTuple (n : ℕ) where
  /-- Cardinality of the finite sample space `Ω = Fin cardΩ`. -/
  cardΩ : ℕ
  /-- Nonemptiness of the sample space `Ω`. -/
  cardΩ_pos : 0 < cardΩ
  /-- Finite codomain size `valBound` for the discrete random variables. -/
  valBound : ℕ
  /-- Joint probability mass function on `Fin cardΩ`. -/
  pmf : PMF (Fin cardΩ)
  /-- The `n` discrete random variables `X_0, ..., X_{n-1} : Fin cardΩ → Fin valBound`. -/
  var : Fin n → Fin cardΩ → Fin valBound

/-- Support cardinality $\mathrm{card}(X_j)$ of the `j`-th random variable in a joint tuple. -/
noncomputable def JointDiscreteTuple.supportCard {n : ℕ} (T : JointDiscreteTuple n)
    (j : Fin n) : ℕ :=
  ((Finset.univ.filter fun ω : Fin T.cardΩ ↦ T.pmf ω ≠ 0).image (T.var j)).card

/-- Sub-tuple projection $X_S(\omega) = (X_i(\omega))_{i \in S}$ for `S : Finset (Fin n)`. -/
def JointDiscreteTuple.proj {n : ℕ} (T : JointDiscreteTuple n) (S : Finset (Fin n))
    (ω : Fin T.cardΩ) : S → Fin T.valBound :=
  fun i ↦ T.var i.1 ω

/-- Base-2 Shannon entropy $H(X)$ in bits of a finite discrete random variable `X : Ω → α` under
probability mass function `p : PMF Ω`. -/
noncomputable def entropyBits {Ω α : Type*} [Fintype α]
    (p : PMF Ω) (X : Ω → α) : ℝ :=
  pmfShannonEntropyReal (p.map X) / Real.log 2

/-- Definitional unfolding of `entropyBits`. -/
lemma entropyBits_def {Ω α : Type*} [Fintype α] (p : PMF Ω) (X : Ω → α) :
    entropyBits p X = pmfShannonEntropyReal (p.map X) / Real.log 2 := by
  unfold entropyBits; rfl

/-- Base-2 conditional Shannon entropy $H(X \mid Y) = H(X, Y) - H(Y)$ in bits under `p : PMF Ω`. -/
noncomputable def condEntropyBits {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  entropyBits p (fun ω ↦ (X ω, Y ω)) - entropyBits p Y

/-- Definitional unfolding of `condEntropyBits`. -/
lemma condEntropyBits_def {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropyBits p X Y = entropyBits p (fun ω ↦ (X ω, Y ω)) - entropyBits p Y := by
  unfold condEntropyBits; rfl

/-- Base-2 conditional mutual information $I(X; Y \mid Z) = H(X \mid Z) + H(Y \mid Z) -
H(X, Y \mid Z)$ in bits under `p : PMF Ω`. -/
noncomputable def condMutualInfoBits {Ω α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  condEntropyBits p X Z + condEntropyBits p Y Z - condEntropyBits p (fun ω ↦ (X ω, Y ω)) Z

/-- Definitional unfolding of `condMutualInfoBits`. -/
lemma condMutualInfoBits_def {Ω α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoBits p X Y Z =
      condEntropyBits p X Z + condEntropyBits p Y Z -
        condEntropyBits p (fun ω ↦ (X ω, Y ω)) Z := by
  unfold condMutualInfoBits; rfl

/-- Base-2 mutual information $I(X; Y) = I(X; Y \mid \bot)$ in bits under `p : PMF Ω`. -/
noncomputable def mutualInfoBits {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  condMutualInfoBits p X Y (fun _ ↦ ())

/-- Definitional unfolding of `mutualInfoBits`. -/
lemma mutualInfoBits_def {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfoBits p X Y = condMutualInfoBits p X Y (fun _ ↦ ()) := by
  unfold mutualInfoBits; rfl

/-- A `BoundedCIInst` holds if for every joint discrete random variable tuple `T` satisfying
`T.supportCard j ≤ inst.bounds j` for all `j`, satisfaction of all premise CI equations
`I(X_{A_i}; X_{B_i} | X_{C_i}) = 0` implies `I(X_{A_{m+1}}; X_{B_{m+1}} | X_{C_{m+1}}) = 0`. -/
def BoundedCIInst.Holds (inst : BoundedCIInst) : Prop :=
  ∀ T : JointDiscreteTuple inst.numVars,
    (∀ j : Fin inst.numVars, T.supportCard j ≤ inst.bounds j) →
    (∀ i : Fin inst.numPremises,
      condMutualInfoBits T.pmf (T.proj (inst.premises i).A)
        (T.proj (inst.premises i).B) (T.proj (inst.premises i).C) = 0) →
    condMutualInfoBits T.pmf (T.proj inst.conclusion.A)
      (T.proj inst.conclusion.B) (T.proj inst.conclusion.C) = 0

/-- Language of valid `Bounded CI Implication` instances. -/
def boundedCILang : Set BoundedCIInst :=
  {inst | inst.Holds}

/-- Membership characterization for `boundedCILang`. -/
@[simp] lemma mem_boundedCILang_iff (inst : BoundedCIInst) :
    inst ∈ boundedCILang ↔ inst.Holds := by
  unfold boundedCILang; rfl

/-- Language of valid `Constant-bounded CI Implication` instances (all bounds equal `2`). -/
def constantBoundedCILang : Set BoundedCIInst :=
  {inst | inst.IsConstantBounded ∧ inst.Holds}

/-- Membership characterization for `constantBoundedCILang`. -/
@[simp] lemma mem_constantBoundedCILang_iff (inst : BoundedCIInst) :
    inst ∈ constantBoundedCILang ↔ inst.IsConstantBounded ∧ inst.Holds := by
  unfold constantBoundedCILang; rfl

/-- Language of valid disjoint `Bounded CI Implication` instances. -/
def disjointBoundedCILang : Set BoundedCIInst :=
  {inst | inst.IsDisjoint ∧ inst.Holds}

/-- Membership characterization for `disjointBoundedCILang`. -/
@[simp] lemma mem_disjointBoundedCILang_iff (inst : BoundedCIInst) :
    inst ∈ disjointBoundedCILang ↔ inst.IsDisjoint ∧ inst.Holds := by
  unfold disjointBoundedCILang; rfl

/-- Language of valid disjoint `Constant-bounded CI Implication` instances. -/
def disjointConstantBoundedCILang : Set BoundedCIInst :=
  {inst | inst.IsDisjoint ∧ inst.IsConstantBounded ∧ inst.Holds}

/-- Membership characterization for `disjointConstantBoundedCILang`. -/
@[simp] lemma mem_disjointConstantBoundedCILang_iff (inst : BoundedCIInst) :
    inst ∈ disjointConstantBoundedCILang ↔
      inst.IsDisjoint ∧ inst.IsConstantBounded ∧ inst.Holds := by
  unfold disjointConstantBoundedCILang; rfl

/-! ### Section 3: Exponential-Time Complexity Classes and Canonical Encodings -/

/-- Nondeterministic exponential-time decision class ($\mathrm{NEXPTIME}_{e_\alpha}$): `L : Set α`
admits a polynomial `p : Polynomial ℕ` and a deterministic verifier `V : α × List Bool → Bool`
computed in time $2^{p(|e_\alpha(x)|)}$ on witnesses `w` of length $\le 2^{p(|e_\alpha(x)|)}$. -/
def InNEXPTIME {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ (p : Polynomial ℕ) (M : Turing.TM2ComputableAux (αΓ ⊕ Bool) Bool)
    (V : α × List Bool → Bool),
    (∀ x w, w.length ≤ 2 ^ p.eval (ea x).length →
      Nonempty (Turing.TM2OutputsInTime M.tm
        ((encodeProdList ea id (x, w)).map M.inputAlphabet.invFun)
        (some ((encodeBool (V (x, w))).map M.outputAlphabet.invFun))
        (2 ^ p.eval (ea x).length))) ∧
    ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ 2 ^ p.eval (ea x).length ∧ V (x, w) = true

/-- Co-nondeterministic exponential-time decision class ($\mathrm{coNEXPTIME}_{e_\alpha}$):
`L : Set α` belongs to $\mathrm{coNEXPTIME}$ iff its complement `Lᶜ` belongs to
$\mathrm{NEXPTIME}$. -/
def InCoNEXPTIME {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  InNEXPTIME ea Lᶜ

/-- $\mathrm{NEXPTIME}$-hardness of `L : Set α` under encoding `ea`: every language `L' : Set β`
in `InNEXPTIME eb` over any finite alphabet `βΓ` is polynomial-time many-one reducible to `L`. -/
def IsNEXPTIMEHard {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ {β βΓ : Type} [Finite βΓ] (eb : β → List βΓ) (L' : Set β),
    InNEXPTIME eb L' → PolyTimeManyOneReducible eb ea L' L

/-- $\mathrm{coNEXPTIME}$-hardness of `L : Set α` under encoding `ea`: every language `L' : Set β`
in `InCoNEXPTIME eb` over any finite alphabet `βΓ` is polynomial-time many-one reducible to `L`. -/
def IsCoNEXPTIMEHard {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ {β βΓ : Type} [Finite βΓ] (eb : β → List βΓ) (L' : Set β),
    InCoNEXPTIME eb L' → PolyTimeManyOneReducible eb ea L' L

/-- If `L` is $\mathrm{NEXPTIME}$-hard, then its complement `Lᶜ` is
$\mathrm{coNEXPTIME}$-hard. -/
theorem isCoNEXPTIMEHard_compl_of_isNEXPTIMEHard {α αΓ : Type} {ea : α → List αΓ} {L : Set α}
    (hL : IsNEXPTIMEHard ea L) : IsCoNEXPTIMEHard ea Lᶜ := by
  intro β βΓ _ eb L' hL'
  rcases polyTimeManyOneReducible_iff.mp (hL eb L'ᶜ hL') with ⟨f, hf, hred⟩
  refine polyTimeManyOneReducible_iff.mpr ⟨f, hf, fun x ↦ ?_⟩
  have hx := hred x
  simp only [Set.mem_compl_iff] at hx ⊢
  tauto

/-- Upward transfer of $\mathrm{coNEXPTIME}$-hardness via a polynomial-time many-one reduction
into the complement `L₂ᶜ` of a target language `L₂`. -/
theorem IsCoNEXPTIMEHard.of_manyOneReducible_compl {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (h₁ : IsNEXPTIMEHard ea L₁) (hred : PolyTimeManyOneReducible ea eb L₁ L₂ᶜ) :
    IsCoNEXPTIMEHard eb L₂ := by
  intro γ γΓ _ ec L' hL'
  rcases polyTimeManyOneReducible_iff.mp (isCoNEXPTIMEHard_compl_of_isNEXPTIMEHard h₁ ec L' hL')
    with ⟨f, hf, hfred⟩
  rcases polyTimeManyOneReducible_iff.mp hred with ⟨g, hg, hgred⟩
  refine polyTimeManyOneReducible_iff.mpr ⟨g ∘ f, hf.comp hg, fun x ↦ ?_⟩
  have h1 := hfred x
  have h2 := hgred (f x)
  simp only [Set.mem_compl_iff, Function.comp_apply] at h1 h2 ⊢
  tauto

/-- Upward transfer of $\mathrm{coNEXPTIME}$-hardness along a polynomial-time many-one reduction. -/
theorem IsCoNEXPTIMEHard.of_manyOneReducible {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set β} {L₂ : Set α}
    (h₁ : IsCoNEXPTIMEHard eb L₁) (hred : PolyTimeManyOneReducible eb ea L₁ L₂) :
    IsCoNEXPTIMEHard ea L₂ :=
  fun ec L' hL' ↦ (h₁ ec L' hL').trans hred

/-- Canonical `List Bool` encoding of a `TilingSystem` via its tile count and flattened `horiz`
and `vert` adjacency tables. -/
def encodeTilingSystem (D : TilingSystem) : List Bool :=
  encodeBinaryNatList [D.numTiles] ++
    ((List.finRange D.numTiles).flatMap fun a ↦
      (List.finRange D.numTiles).map fun b ↦ D.horiz a b) ++
    ((List.finRange D.numTiles).flatMap fun a ↦
      (List.finRange D.numTiles).map fun b ↦ D.vert a b)

/-- Definitional unfolding of `encodeTilingSystem`. -/
lemma encodeTilingSystem_def (D : TilingSystem) :
    encodeTilingSystem D =
      encodeBinaryNatList [D.numTiles] ++
        ((List.finRange D.numTiles).flatMap fun a ↦
          (List.finRange D.numTiles).map fun b ↦ D.horiz a b) ++
        ((List.finRange D.numTiles).flatMap fun a ↦
          (List.finRange D.numTiles).map fun b ↦ D.vert a b) := by
  unfold encodeTilingSystem; rfl

/-- Canonical `List Bool` encoding of a `BinaryBoundedTilingInst` (`D`, `startTile` in binary,
`size` in binary). -/
def encodeBinaryBoundedTilingInst (inst : BinaryBoundedTilingInst) : List Bool :=
  encodeTilingSystem inst.D ++
    encodeBinaryNatList [inst.startTile.1, inst.size]

/-- Definitional unfolding of `encodeBinaryBoundedTilingInst`. -/
lemma encodeBinaryBoundedTilingInst_def (inst : BinaryBoundedTilingInst) :
    encodeBinaryBoundedTilingInst inst =
      encodeTilingSystem inst.D ++
        encodeBinaryNatList [inst.startTile.1, inst.size] := by
  unfold encodeBinaryBoundedTilingInst; rfl

/-- Canonical `List Bool` encoding of a `PeriodicBoundedTilingInst` (`D`, `targetTile` in binary,
`maxWidth` and `maxHeight` in binary). -/
def encodePeriodicBoundedTilingInst (inst : PeriodicBoundedTilingInst) : List Bool :=
  encodeTilingSystem inst.D ++
    encodeBinaryNatList [inst.targetTile.1, inst.maxWidth, inst.maxHeight]

/-- Definitional unfolding of `encodePeriodicBoundedTilingInst`. -/
lemma encodePeriodicBoundedTilingInst_def (inst : PeriodicBoundedTilingInst) :
    encodePeriodicBoundedTilingInst inst =
      encodeTilingSystem inst.D ++
        encodeBinaryNatList [inst.targetTile.1, inst.maxWidth, inst.maxHeight] := by
  unfold encodePeriodicBoundedTilingInst; rfl

/-- Canonical `List Bool` encoding of a `PowTwoPeriodicTilingInst` (`expWidth` and `expHeight` in
unary via `List.replicate · true`, `D`, `targetTile` in binary). -/
def encodePowTwoPeriodicTilingInst (inst : PowTwoPeriodicTilingInst) : List Bool :=
  List.replicate inst.expWidth true ++ [false] ++
    List.replicate inst.expHeight true ++ [false] ++
    encodeTilingSystem inst.D ++
    encodeBinaryNatList [inst.targetTile.1]

/-- Definitional unfolding of `encodePowTwoPeriodicTilingInst`. -/
lemma encodePowTwoPeriodicTilingInst_def (inst : PowTwoPeriodicTilingInst) :
    encodePowTwoPeriodicTilingInst inst =
      List.replicate inst.expWidth true ++ [false] ++
        List.replicate inst.expHeight true ++ [false] ++
        encodeTilingSystem inst.D ++
        encodeBinaryNatList [inst.targetTile.1] := by
  unfold encodePowTwoPeriodicTilingInst; rfl

/-- Canonical `List Bool` encoding of a `Finset (Fin n)` as an `n`-bit indicator vector. -/
def encodeFinsetFin {n : ℕ} (S : Finset (Fin n)) : List Bool :=
  (List.finRange n).map fun j ↦ decide (j ∈ S)

/-- Definitional unfolding of `encodeFinsetFin`. -/
lemma encodeFinsetFin_def {n : ℕ} (S : Finset (Fin n)) :
    encodeFinsetFin S = (List.finRange n).map fun j ↦ decide (j ∈ S) := by
  unfold encodeFinsetFin; rfl

/-- Canonical `List Bool` encoding of a `CITriple n`. -/
def encodeCITriple {n : ℕ} (t : CITriple n) : List Bool :=
  encodeFinsetFin t.A ++ encodeFinsetFin t.B ++ encodeFinsetFin t.C

/-- Definitional unfolding of `encodeCITriple`. -/
lemma encodeCITriple_def {n : ℕ} (t : CITriple n) :
    encodeCITriple t = encodeFinsetFin t.A ++ encodeFinsetFin t.B ++ encodeFinsetFin t.C := by
  unfold encodeCITriple; rfl

/-- Canonical `List Bool` encoding of a `BoundedCIInst`: `numPremises` and `numVars` in unary,
premises and conclusion as indicator vectors, and `bounds` as a delimited binary nat list. -/
def encodeBoundedCIInst (inst : BoundedCIInst) : List Bool :=
  List.replicate inst.numPremises true ++ [false] ++
    List.replicate inst.numVars true ++ [false] ++
    ((List.finRange inst.numPremises).flatMap fun i ↦ encodeCITriple (inst.premises i)) ++
    encodeCITriple inst.conclusion ++
    encodeBinaryNatList ((List.finRange inst.numVars).map fun j ↦ inst.bounds j)

/-- Definitional unfolding of `encodeBoundedCIInst`. -/
lemma encodeBoundedCIInst_def (inst : BoundedCIInst) :
    encodeBoundedCIInst inst =
      List.replicate inst.numPremises true ++ [false] ++
        List.replicate inst.numVars true ++ [false] ++
        ((List.finRange inst.numPremises).flatMap fun i ↦ encodeCITriple (inst.premises i)) ++
        encodeCITriple inst.conclusion ++
        encodeBinaryNatList ((List.finRange inst.numVars).map fun j ↦ inst.bounds j) := by
  unfold encodeBoundedCIInst; rfl

end Papers.arxiv_2408_02550
