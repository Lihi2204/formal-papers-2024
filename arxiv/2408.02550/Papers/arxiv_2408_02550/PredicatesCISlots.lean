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

public import Papers.arxiv_2408_02550.PredicatesTorusLift
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# AEIP-to-CI Slot Layout and Compiler (`Section 4.7` & `Section 5`)

Compiles the expanded quantifier-free AEIP formula for $\mathrm{Ttori}'_{\mathcal{D}}$ together
with $\mathrm{Unif}_=(F, B)$ and the designated-tile conditional entropy conclusion
$H(F \mid V_S, \bar{V}_{\bar{S}}, W) = 0$ into a flat fixed-stride `BoundedCIInst`, supporting
both variable cardinality bounds (`isConst = false`) and binary constant-bounded bit-splitting
(`isConst = true`).

Inactive quantifier branches (excluded `(j₁, j₂)` pairs and excluded face quadruples in
$\mathcal{D}_{11}, \mathcal{D}_{12}, \mathcal{D}_{21}$) emit the vacuous CI tautology
$I(\emptyset; \emptyset \mid \emptyset) = 0$ on dummy binary variables so every region and
premise block sits at a closed-form polynomial-time computable offset.

## Main declarations

- **Block & bit widths**: `constWidth`, `varBound`, `Blk`, `blkMem`.
- **Gadget premise/bound evaluators**: `triplePredHas`, `unifPredHas`, `unifEqPredHas`,
  `powPredHas`, `prod2PredHas`, `gesqrtPredHas`, `lePredHas`, `unifKPredHas`, `flipPredHas`,
  `satBasePredHas` and their variable/premise counts and bound maps.
- **Full compiler**: `aeipNumVars`, `aeipBoundAt`, `aeipNumPrems`, `aeipPremBit`, `aeipConclBit`,
  `compileAEIP`, `isConstantBounded_compileAEIP`.
- **Information-theoretic congruence helpers**: `condEntropyBits_eq_zero_of_eq_iff`,
  `cmi_congr_of_eq_iff`, `ce_congr_of_eq_iff`, `mi_congr_of_eq_iff`, `cmi_proj_empty`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.7 (`Final construction`,
  `Enforcing the usage of a designated tile`, Theorem `\label{thm:repr}`) and Section 5.

## Formalization Notes

- Uses the repaired vertical-seam predicate `inD21Quad` (see `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

section InfoHelpers

/-- If `Y ω₁ = Y ω₂ → X ω₁ = X ω₂` everywhere, then `H(X | Y) = 0`. -/
lemma condEntropyBits_eq_zero_of_eq_iff {Ω α β : Type*} [Fintype α] [Fintype β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (h : ∀ ω₁ ω₂, Y ω₁ = Y ω₂ → X ω₁ = X ω₂) :
    condEntropyBits p X Y = 0 := by
  classical
  obtain ⟨ω₀, _⟩ := p.support_nonempty
  let g : β → α := fun b ↦
    if hb : ∃ ω : Ω, Y ω = b then X (Classical.choose hb) else X ω₀
  refine (condEntropyBits_eq_zero_iff_exists_fun p X Y).2 ⟨g, fun ω _ ↦ ?_⟩
  have hex : ∃ ω' : Ω, Y ω' = Y ω := ⟨ω, rfl⟩
  dsimp only [g]
  rw [dite_eq_left hex]
  exact h ω (Classical.choose hex) (Classical.choose_spec hex).symm

/-- `condMutualInfoBits` is invariant under coordinatewise fiber-equivalence. -/
lemma cmi_congr_of_eq_iff {Ω α₁ α₂ β₁ β₂ γ₁ γ₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [Fintype γ₁] [Fintype γ₂]
    {p : PMF Ω} {A₁ : Ω → α₁} {A₂ : Ω → α₂} {B₁ : Ω → β₁} {B₂ : Ω → β₂}
    {C₁ : Ω → γ₁} {C₂ : Ω → γ₂}
    (hA : ∀ ω₁ ω₂, A₁ ω₁ = A₁ ω₂ ↔ A₂ ω₁ = A₂ ω₂)
    (hB : ∀ ω₁ ω₂, B₁ ω₁ = B₁ ω₂ ↔ B₂ ω₁ = B₂ ω₂)
    (hC : ∀ ω₁ ω₂, C₁ ω₁ = C₁ ω₂ ↔ C₂ ω₁ = C₂ ω₂) :
    condMutualInfoBits p A₁ B₁ C₁ = condMutualInfoBits p A₂ B₂ C₂ := by
  have hA1 := condEntropyBits_eq_zero_of_eq_iff p A₁ A₂ fun ω₁ ω₂ h ↦ (hA ω₁ ω₂).2 h
  have hA2 := condEntropyBits_eq_zero_of_eq_iff p A₂ A₁ fun ω₁ ω₂ h ↦ (hA ω₁ ω₂).1 h
  have hB1 := condEntropyBits_eq_zero_of_eq_iff p B₁ B₂ fun ω₁ ω₂ h ↦ (hB ω₁ ω₂).2 h
  have hB2 := condEntropyBits_eq_zero_of_eq_iff p B₂ B₁ fun ω₁ ω₂ h ↦ (hB ω₁ ω₂).1 h
  have hC1 := condEntropyBits_eq_zero_of_eq_iff p C₁ C₂ fun ω₁ ω₂ h ↦ (hC ω₁ ω₂).2 h
  have hC2 := condEntropyBits_eq_zero_of_eq_iff p C₂ C₁ fun ω₁ ω₂ h ↦ (hC ω₁ ω₂).1 h
  rw [condMutualInfoBits_congr_func_left hA1 hA2 B₁ C₁,
    condMutualInfoBits_comm p A₂ B₁ C₁,
    condMutualInfoBits_congr_func_left hB1 hB2 A₂ C₁,
    condMutualInfoBits_comm p B₂ A₂ C₁,
    condMutualInfoBits_congr_func_cond hC1 hC2 A₂ B₂]

/-- `condEntropyBits` is invariant under fiber-equivalence in both arguments. -/
lemma ce_congr_of_eq_iff {Ω α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    {p : PMF Ω} {A₁ : Ω → α₁} {A₂ : Ω → α₂} {B₁ : Ω → β₁} {B₂ : Ω → β₂}
    (hA : ∀ ω₁ ω₂, A₁ ω₁ = A₁ ω₂ ↔ A₂ ω₁ = A₂ ω₂)
    (hB : ∀ ω₁ ω₂, B₁ ω₁ = B₁ ω₂ ↔ B₂ ω₁ = B₂ ω₂) :
    condEntropyBits p A₁ B₁ = condEntropyBits p A₂ B₂ := by
  rw [condEntropyBits_eq_condMutualInfoBits_self, condEntropyBits_eq_condMutualInfoBits_self]
  exact cmi_congr_of_eq_iff hA hA hB

/-- `mutualInfoBits` is invariant under fiber-equivalence in both arguments. -/
lemma mi_congr_of_eq_iff {Ω α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    {p : PMF Ω} {A₁ : Ω → α₁} {A₂ : Ω → α₂} {B₁ : Ω → β₁} {B₂ : Ω → β₂}
    (hA : ∀ ω₁ ω₂, A₁ ω₁ = A₁ ω₂ ↔ A₂ ω₁ = A₂ ω₂)
    (hB : ∀ ω₁ ω₂, B₁ ω₁ = B₁ ω₂ ↔ B₂ ω₁ = B₂ ω₂) :
    mutualInfoBits p A₁ B₁ = mutualInfoBits p A₂ B₂ := by
  rw [mutualInfoBits_def, mutualInfoBits_def]
  exact cmi_congr_of_eq_iff hA hB fun _ _ ↦ Iff.rfl

/-- Conditional mutual information of empty variable projections is identically zero. -/
lemma cmi_proj_empty {n : ℕ} (T : JointDiscreteTuple n) :
    condMutualInfoBits T.pmf (T.proj ∅) (T.proj ∅) (T.proj ∅) = 0 := by
  refine condMutualInfoBits_eq_zero_of_condEntropyBits_eq_zero_left ?_ (T.proj ∅)
  exact condEntropyBits_eq_zero_of_eq_iff T.pmf (T.proj ∅) (T.proj ∅) fun _ _ _ ↦
    Subsingleton.elim _ _

end InfoHelpers

section SlotBlocks

/-- Width of a constant-bounded variable block (`1` if `isConst = false`, else `max 1 ⌈log₂ b⌉`). -/
@[expose] def constWidth (isConst : Bool) (bound : ℕ) : ℕ :=
  if isConst then max 1 (Nat.clog 2 bound) else 1

/-- Per-variable cardinality bound (`bound` if `isConst = false`, else `2`). -/
@[expose] def varBound (isConst : Bool) (bound : ℕ) : ℕ :=
  if isConst then 2 else bound

lemma constWidth_pos (isConst : Bool) (bound : ℕ) : 0 < constWidth isConst bound := by
  cases isConst <;> simp [constWidth]

lemma bound_le_two_pow_constWidth (bound : ℕ) : bound ≤ 2 ^ constWidth true bound := by
  simp only [constWidth, ↓reduceIte]
  rcases Nat.eq_zero_or_pos bound with rfl | hb
  · simp
  · exact (Nat.le_pow_clog (by decide : 1 < 2) bound).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

/-- A contiguous variable index block `(start, len)`. -/
abbrev Blk : Type := ℕ × ℕ

/-- Decidable membership of variable index `j` in block `b = (start, len)`. -/
@[expose] def blkMem (b : Blk) (j : ℕ) : Bool :=
  decide (b.1 ≤ j ∧ j < b.1 + b.2)

/-- `Triple(Y₁, Y₂, Y₃)`: 6 premises (`t ∈ 0..5`). -/
def triplePredHas (Y₁ Y₂ Y₃ : Blk) (t s j : ℕ) : Bool :=
  if t = 0 then if s < 2 then blkMem Y₁ j else blkMem Y₂ j || blkMem Y₃ j
  else if t = 1 then if s < 2 then blkMem Y₂ j else blkMem Y₁ j || blkMem Y₃ j
  else if t = 2 then if s < 2 then blkMem Y₃ j else blkMem Y₁ j || blkMem Y₂ j
  else if t = 3 then
    if s = 0 then blkMem Y₁ j else if s = 1 then blkMem Y₂ j else false
  else if t = 4 then
    if s = 0 then blkMem Y₁ j else if s = 1 then blkMem Y₃ j else false
  else
    if s = 0 then blkMem Y₂ j else if s = 1 then blkMem Y₃ j else false

/-- Number of variables allocated by `Unif(bound)` (`2 * w`). -/
@[expose] def unifVars (isConst : Bool) (bound : ℕ) : ℕ :=
  2 * constWidth isConst bound

/-- Number of premises in `Unif`. -/
@[expose] def unifPrems : ℕ := 6

/-- Bound at local index `j < unifVars isConst bound`. -/
def unifBoundAt (isConst : Bool) (bound : ℕ) : ℕ :=
  varBound isConst bound

/-- Premise bit for `Unif(bound, Y)` at local offset `off`. -/
def unifPredHas (isConst : Bool) (bound : ℕ) (Y : Blk) (off t s j : ℕ) : Bool :=
  let w := constWidth isConst bound
  triplePredHas Y (off, w) (off + w, w) t s j

/-- Number of variables allocated by `UnifEq(boundY)` (`3 * w`). -/
@[expose] def unifEqVars (isConst : Bool) (boundY : ℕ) : ℕ :=
  3 * constWidth isConst boundY

/-- Number of premises in `UnifEq`. -/
@[expose] def unifEqPrems : ℕ := 12

/-- Bound at local index in `UnifEq(boundY)`. -/
def unifEqBoundAt (isConst : Bool) (boundY : ℕ) : ℕ :=
  varBound isConst boundY

/-- Premise bit for `UnifEq(boundY, Y, Z)` at local offset `off`. -/
def unifEqPredHas (isConst : Bool) (boundY : ℕ) (Y Z : Blk) (off t s j : ℕ) : Bool :=
  let w := constWidth isConst boundY
  let U₁ : Blk := (off, w)
  let U₂ : Blk := (off + w, w)
  let U₃ : Blk := (off + 2 * w, w)
  if t < 6 then triplePredHas Y U₁ U₂ t s j
  else triplePredHas Z U₁ U₃ (t - 6) s j

/-- Number of variables allocated by `Pow(l, bY, bG)`: `Z[0..l-1]`, `U`, `UnifEq G U`,
and `l` copies of `UnifEq Y Z[i]`. -/
@[expose] def powVars (isConst : Bool) (l bY bG : ℕ) : ℕ :=
  4 * l * constWidth isConst bY + 4 * constWidth isConst bG

/-- Number of premises in `Pow(l)`. -/
@[expose] def powPrems (l : ℕ) : ℕ :=
  14 + 13 * l

/-- Bound at local index `j` in `Pow(l, bY, bG)`. -/
def powBoundAt (isConst : Bool) (l bY bG j : ℕ) : ℕ :=
  let wY := constWidth isConst bY
  let wG := constWidth isConst bG
  if j < l * wY then varBound isConst bY
  else if j < l * wY + 4 * wG then varBound isConst bG
  else varBound isConst bY

/-- Premise bit for `Pow(l, bY, bG, Y, G)` at local offset `off`. -/
def powPredHas (isConst : Bool) (l bY bG : ℕ) (Y G : Blk) (off t s j : ℕ) : Bool :=
  let wY := constWidth isConst bY
  let wG := constWidth isConst bG
  let Zall : Blk := (off, l * wY)
  let U : Blk := (off + l * wY, wG)
  let offEqGU := off + l * wY + wG
  let offEqYZ := offEqGU + 3 * wG
  if t < 12 then unifEqPredHas isConst bG G U offEqGU t s j
  else if t = 12 then if s < 2 then blkMem U j else blkMem Zall j
  else if t = 13 then if s < 2 then blkMem Zall j else blkMem U j
  else
    let q := (t - 14) / 13
    let r := (t - 14) % 13
    let Zq : Blk := (off + q * wY, wY)
    if r < 12 then unifEqPredHas isConst bY Y Zq (offEqYZ + q * (3 * wY)) r s j
    else
      let Zlt : Blk := (off, q * wY)
      if s = 0 then blkMem Zq j else if s = 1 then blkMem Zlt j else false

/-- Number of variables allocated by `Prod2(b₀, b₁, bG)`. -/
@[expose] def prod2Vars (isConst : Bool) (b₀ b₁ bG : ℕ) : ℕ :=
  4 * constWidth isConst b₀ + 4 * constWidth isConst b₁ + 4 * constWidth isConst bG

/-- Number of premises in `Prod2`. -/
@[expose] def prod2Prems : ℕ := 40

/-- Bound at local index `j` in `Prod2(b₀, b₁, bG)`. -/
def prod2BoundAt (isConst : Bool) (b₀ b₁ bG j : ℕ) : ℕ :=
  let w₀ := constWidth isConst b₀
  let w₁ := constWidth isConst b₁
  let wG := constWidth isConst bG
  if j < w₀ then varBound isConst b₀
  else if j < w₀ + w₁ then varBound isConst b₁
  else if j < w₀ + w₁ + 4 * wG then varBound isConst bG
  else if j < 4 * w₀ + w₁ + 4 * wG then varBound isConst b₀
  else varBound isConst b₁

/-- Premise bit for `Prod2(b₀, b₁, bG, Y₀, Y₁, G)` at local offset `off`. -/
def prod2PredHas (isConst : Bool) (b₀ b₁ bG : ℕ) (Y₀ Y₁ G : Blk) (off t s j : ℕ) : Bool :=
  let w₀ := constWidth isConst b₀
  let w₁ := constWidth isConst b₁
  let wG := constWidth isConst bG
  let Z₀ : Blk := (off, w₀)
  let Z₁ : Blk := (off + w₀, w₁)
  let U : Blk := (off + w₀ + w₁, wG)
  let Zall : Blk := (off, w₀ + w₁)
  let offEqGU := off + w₀ + w₁ + wG
  let offEq0 := offEqGU + 3 * wG
  let offEq1 := offEq0 + 3 * w₀
  if t < 12 then unifEqPredHas isConst bG G U offEqGU t s j
  else if t = 12 then if s < 2 then blkMem U j else blkMem Zall j
  else if t = 13 then if s < 2 then blkMem Zall j else blkMem U j
  else if t < 26 then unifEqPredHas isConst b₀ Y₀ Z₀ offEq0 (t - 14) s j
  else if t = 26 then false
  else if t < 39 then unifEqPredHas isConst b₁ Y₁ Z₁ offEq1 (t - 27) s j
  else if s = 0 then blkMem Z₁ j else if s = 1 then blkMem Z₀ j else false

/-- Number of variables allocated by `Gesqrt(bY, bG)`. -/
@[expose] def gesqrtVars (isConst : Bool) (bY bG : ℕ) : ℕ :=
  8 * constWidth isConst bY + 7 * constWidth isConst bG

/-- Number of premises in `Gesqrt`. -/
@[expose] def gesqrtPrems : ℕ := 46

/-- Bound at local index `j` in `Gesqrt(bY, bG)`. -/
def gesqrtBoundAt (isConst : Bool) (bY bG j : ℕ) : ℕ :=
  let wY := constWidth isConst bY
  let wG := constWidth isConst bG
  if j < 2 * wG then varBound isConst bG
  else if j < 2 * wG + 5 * wY then varBound isConst bY
  else if j < 7 * wG + 5 * wY then varBound isConst bG
  else varBound isConst bY

/-- Premise bit for `Gesqrt(bY, bG, Y, G)` at local offset `off`. -/
def gesqrtPredHas (isConst : Bool) (bY bG : ℕ) (Y G : Blk) (off t s j : ℕ) : Bool :=
  let wY := constWidth isConst bY
  let wG := constWidth isConst bG
  let W : Blk := (off, wG)
  let U : Blk := (off + wG, wG)
  let V : Blk := (off + 2 * wG, wY)
  let Z : Blk := (off + 2 * wG + wY, wY)
  let offEqYZ := off + 2 * wG + 2 * wY
  let offUnifW := offEqYZ + 3 * wY
  let offEqGU := offUnifW + 2 * wG
  let offEqZV := offEqGU + 3 * wG
  if t < 12 then unifEqPredHas isConst bY Y Z offEqYZ t s j
  else if t < 18 then unifPredHas isConst bG W offUnifW (t - 12) s j
  else if t = 18 then
    if s = 0 then blkMem W j else if s = 1 then blkMem Z j else false
  else if t < 31 then unifEqPredHas isConst bG G U offEqGU (t - 19) s j
  else if t = 31 then if s < 2 then blkMem U j else blkMem Z j || blkMem W j
  else if t = 32 then if s < 2 then blkMem Z j || blkMem W j else blkMem U j
  else if t < 45 then unifEqPredHas isConst bY Z V offEqZV (t - 33) s j
  else if s < 2 then blkMem U j else blkMem Z j || blkMem V j

/-- Number of variables allocated by `Le(bY, bZ)`. -/
@[expose] def leVars (isConst : Bool) (bY bZ : ℕ) : ℕ :=
  constWidth isConst (bY * bZ) + prod2Vars isConst bY bZ (bY * bZ) +
    gesqrtVars isConst bZ (bY * bZ)

/-- Number of premises in `Le`. -/
@[expose] def lePrems : ℕ :=
  prod2Prems + gesqrtPrems

/-- Bound at local index `j` in `Le(bY, bZ)`. -/
def leBoundAt (isConst : Bool) (bY bZ j : ℕ) : ℕ :=
  let bU := bY * bZ
  let wU := constWidth isConst bU
  let vP := prod2Vars isConst bY bZ bU
  if j < wU then varBound isConst bU
  else if j < wU + vP then prod2BoundAt isConst bY bZ bU (j - wU)
  else gesqrtBoundAt isConst bZ bU (j - wU - vP)

/-- Premise bit for `Le(bY, bZ, Y, Z)` at local offset `off`. -/
def lePredHas (isConst : Bool) (bY bZ : ℕ) (Y Z : Blk) (off t s j : ℕ) : Bool :=
  let bU := bY * bZ
  let wU := constWidth isConst bU
  let U : Blk := (off, wU)
  let offP := off + wU
  let offG := offP + prod2Vars isConst bY bZ bU
  if t < prod2Prems then prod2PredHas isConst bY bZ bU Y Z U offP t s j
  else gesqrtPredHas isConst bZ bU Z U offG (t - prod2Prems) s j

/-- Number of variables allocated by `UnifK(k, p₁, q₁, p₂, q₂)`. -/
@[expose] def unifKVars (isConst : Bool) (k p₁ q₁ p₂ q₂ : ℕ) : ℕ :=
  let bV1 := 2 ^ p₁; let bV2 := 2 ^ p₂; let bW1 := k ^ q₁; let bW2 := k ^ q₂
  constWidth isConst 2 + constWidth isConst bV1 + constWidth isConst bV2 +
    constWidth isConst bW1 + constWidth isConst bW2 +
    unifEqVars isConst 2 + unifVars isConst k +
    powVars isConst p₁ 2 bV1 + powVars isConst q₁ k bW1 + leVars isConst bV1 bW1 +
    powVars isConst p₂ 2 bV2 + powVars isConst q₂ k bW2 + leVars isConst bW2 bV2

/-- Number of premises in `UnifK(p₁, q₁, p₂, q₂)`. -/
@[expose] def unifKPrems (p₁ q₁ p₂ q₂ : ℕ) : ℕ :=
  unifEqPrems + unifPrems +
    powPrems p₁ + powPrems q₁ + lePrems +
    powPrems p₂ + powPrems q₂ + lePrems

/-- Bound at local index `j` in `UnifK(k, p₁, q₁, p₂, q₂)`. -/
def unifKBoundAt (isConst : Bool) (k p₁ q₁ p₂ q₂ j : ℕ) : ℕ :=
  let bV1 := 2 ^ p₁; let bV2 := 2 ^ p₂; let bW1 := k ^ q₁; let bW2 := k ^ q₂
  let w2 := constWidth isConst 2
  let wV1 := constWidth isConst bV1; let wV2 := constWidth isConst bV2
  let wW1 := constWidth isConst bW1; let wW2 := constWidth isConst bW2
  let c0 := w2 + wV1 + wV2 + wW1 + wW2
  let c1 := c0 + unifEqVars isConst 2
  let c2 := c1 + unifVars isConst k
  let c3 := c2 + powVars isConst p₁ 2 bV1
  let c4 := c3 + powVars isConst q₁ k bW1
  let c5 := c4 + leVars isConst bV1 bW1
  let c6 := c5 + powVars isConst p₂ 2 bV2
  let c7 := c6 + powVars isConst q₂ k bW2
  if j < w2 then varBound isConst 2
  else if j < w2 + wV1 then varBound isConst bV1
  else if j < w2 + wV1 + wV2 then varBound isConst bV2
  else if j < w2 + wV1 + wV2 + wW1 then varBound isConst bW1
  else if j < c0 then varBound isConst bW2
  else if j < c1 then unifEqBoundAt isConst 2
  else if j < c2 then unifBoundAt isConst k
  else if j < c3 then powBoundAt isConst p₁ 2 bV1 (j - c2)
  else if j < c4 then powBoundAt isConst q₁ k bW1 (j - c3)
  else if j < c5 then leBoundAt isConst bV1 bW1 (j - c4)
  else if j < c6 then powBoundAt isConst p₂ 2 bV2 (j - c5)
  else if j < c7 then powBoundAt isConst q₂ k bW2 (j - c6)
  else leBoundAt isConst bW2 bV2 (j - c7)

/-- Premise bit for `UnifK(k, p₁, q₁, p₂, q₂, B, Y)` at local offset `off`. -/
def unifKPredHas (isConst : Bool) (k p₁ q₁ p₂ q₂ : ℕ) (B Y : Blk) (off t s j : ℕ) : Bool :=
  let bV1 := 2 ^ p₁; let bV2 := 2 ^ p₂; let bW1 := k ^ q₁; let bW2 := k ^ q₂
  let w2 := constWidth isConst 2
  let wV1 := constWidth isConst bV1; let wV2 := constWidth isConst bV2
  let wW1 := constWidth isConst bW1; let wW2 := constWidth isConst bW2
  let U : Blk := (off, w2)
  let V₁ : Blk := (off + w2, wV1)
  let V₂ : Blk := (off + w2 + wV1, wV2)
  let W₁ : Blk := (off + w2 + wV1 + wV2, wW1)
  let W₂ : Blk := (off + w2 + wV1 + wV2 + wW1, wW2)
  let o0 := off + w2 + wV1 + wV2 + wW1 + wW2
  let o1 := o0 + unifEqVars isConst 2
  let o2 := o1 + unifVars isConst k
  let o3 := o2 + powVars isConst p₁ 2 bV1
  let o4 := o3 + powVars isConst q₁ k bW1
  let o5 := o4 + leVars isConst bV1 bW1
  let o6 := o5 + powVars isConst p₂ 2 bV2
  let o7 := o6 + powVars isConst q₂ k bW2
  let t1 := unifEqPrems
  let t2 := t1 + unifPrems
  let t3 := t2 + powPrems p₁
  let t4 := t3 + powPrems q₁
  let t5 := t4 + lePrems
  let t6 := t5 + powPrems p₂
  let t7 := t6 + powPrems q₂
  if t < t1 then unifEqPredHas isConst 2 U B o0 t s j
  else if t < t2 then unifPredHas isConst k Y o1 (t - t1) s j
  else if t < t3 then powPredHas isConst p₁ 2 bV1 U V₁ o2 (t - t2) s j
  else if t < t4 then powPredHas isConst q₁ k bW1 Y W₁ o3 (t - t3) s j
  else if t < t5 then lePredHas isConst bV1 bW1 V₁ W₁ o4 (t - t4) s j
  else if t < t6 then powPredHas isConst p₂ 2 bV2 U V₂ o5 (t - t5) s j
  else if t < t7 then powPredHas isConst q₂ k bW2 Y W₂ o6 (t - t6) s j
  else lePredHas isConst bW2 bV2 W₂ V₂ o7 (t - t7) s j

/-- Number of variables allocated by `Flip`. -/
@[expose] def flipVars (isConst : Bool) : ℕ :=
  constWidth isConst 4 + constWidth isConst 3 + constWidth isConst 3 +
    unifKVars isConst 4 5 3 9 4 +
    unifKVars isConst 2 1 2 3 2 +
    unifKVars isConst 3 3 2 5 3 +
    unifKVars isConst 3 3 2 5 3

/-- Number of premises in `Flip`. -/
@[expose] def flipPrems : ℕ :=
  unifKPrems 5 3 9 4 + unifKPrems 1 2 3 2 + 2 +
    (unifKPrems 3 2 5 3 + 2) + (unifKPrems 3 2 5 3 + 2)

/-- Bound at local index `j` in `Flip`. -/
def flipBoundAt (isConst : Bool) (j : ℕ) : ℕ :=
  let w4 := constWidth isConst 4; let w3 := constWidth isConst 3
  let c0 := w4 + w3 + w3
  let c1 := c0 + unifKVars isConst 4 5 3 9 4
  let c2 := c1 + unifKVars isConst 2 1 2 3 2
  let c3 := c2 + unifKVars isConst 3 3 2 5 3
  if j < w4 then varBound isConst 4
  else if j < c0 then varBound isConst 3
  else if j < c1 then unifKBoundAt isConst 4 5 3 9 4 (j - c0)
  else if j < c2 then unifKBoundAt isConst 2 1 2 3 2 (j - c1)
  else if j < c3 then unifKBoundAt isConst 3 3 2 5 3 (j - c2)
  else unifKBoundAt isConst 3 3 2 5 3 (j - c3)

/-- Premise bit for `Flip(B, F, G₁, G₂)` at local offset `off`. -/
def flipPredHas (isConst : Bool) (B F G₁ G₂ : Blk) (off t s j : ℕ) : Bool :=
  let w4 := constWidth isConst 4; let w3 := constWidth isConst 3
  let U : Blk := (off, w4)
  let Z₁ : Blk := (off + w4, w3)
  let Z₂ : Blk := (off + w4 + w3, w3)
  let o0 := off + w4 + w3 + w3
  let o1 := o0 + unifKVars isConst 4 5 3 9 4
  let o2 := o1 + unifKVars isConst 2 1 2 3 2
  let o3 := o2 + unifKVars isConst 3 3 2 5 3
  let t1 := unifKPrems 5 3 9 4
  let t2 := t1 + unifKPrems 1 2 3 2
  let t3 := t2 + 2
  let t4 := t3 + unifKPrems 3 2 5 3 + 2
  if t < t1 then unifKPredHas isConst 4 5 3 9 4 B U o0 t s j
  else if t < t2 then unifKPredHas isConst 2 1 2 3 2 B F o1 (t - t1) s j
  else if t = t2 then
    if s < 2 then blkMem F j || blkMem G₁ j || blkMem G₂ j else blkMem U j
  else if t = t2 + 1 then
    if s = 0 then blkMem G₁ j else if s = 1 then blkMem G₂ j else blkMem F j
  else if t < t4 then
    let dt := t - t3
    let uPre := unifKPrems 3 2 5 3
    if dt < uPre then unifKPredHas isConst 3 3 2 5 3 B Z₁ o2 dt s j
    else if dt = uPre then
      if s = 0 then blkMem Z₁ j else if s = 1 then blkMem G₁ j else false
    else if s < 2 then blkMem U j else blkMem G₁ j || blkMem Z₁ j
  else
    let dt := t - t4
    let uPre := unifKPrems 3 2 5 3
    if dt < uPre then unifKPredHas isConst 3 3 2 5 3 B Z₂ o3 dt s j
    else if dt = uPre then
      if s = 0 then blkMem Z₂ j else if s = 1 then blkMem G₂ j else false
    else if s < 2 then blkMem U j else blkMem G₂ j || blkMem Z₂ j

/-- Number of variables allocated by `SatBase(kU, p₁, q₁, p₂, q₂)`. -/
@[expose] def satBaseVars (isConst : Bool) (kU p₁ q₁ p₂ q₂ : ℕ) : ℕ :=
  constWidth isConst kU + unifKVars isConst kU p₁ q₁ p₂ q₂

/-- Number of premises in `SatBase(p₁, q₁, p₂, q₂)`. -/
@[expose] def satBasePrems (p₁ q₁ p₂ q₂ : ℕ) : ℕ :=
  unifKPrems p₁ q₁ p₂ q₂ + 2

/-- Bound at local index `j` in `SatBase(kU, p₁, q₁, p₂, q₂)`. -/
def satBaseBoundAt (isConst : Bool) (kU p₁ q₁ p₂ q₂ j : ℕ) : ℕ :=
  let wU := constWidth isConst kU
  if j < wU then varBound isConst kU
  else unifKBoundAt isConst kU p₁ q₁ p₂ q₂ (j - wU)

/-- Premise bit for `SatBase` given mask membership callbacks `eHas, sHas, sbHas`. -/
def satBasePredHas (isConst : Bool) (kU p₁ q₁ p₂ q₂ : ℕ) (B F : Blk)
    (eHas sHas sbHas : ℕ → Bool) (off t s j : ℕ) : Bool :=
  let wU := constWidth isConst kU
  let U : Blk := (off, wU)
  let o0 := off + wU
  let t1 := unifKPrems p₁ q₁ p₂ q₂
  if t < t1 then unifKPredHas isConst kU p₁ q₁ p₂ q₂ B U o0 t s j
  else if t = t1 then
    if s = 0 then blkMem U j else if s = 1 then eHas j || sHas j || sbHas j else false
  else if s < 2 then blkMem F j
  else sHas j || sbHas j || eHas j || blkMem U j

end SlotBlocks

section AEIPCompiler

/-- Width per `X`-bounded variable slot (`wX` when `isConst`, else `1`). -/
@[expose] def aeipXW (isConst : Bool) (wX : ℕ) : ℕ :=
  if isConst then wX else 1

/-- Width per `Y`-bounded variable slot (`wY` when `isConst`, else `1`). -/
@[expose] def aeipYW (isConst : Bool) (wY : ℕ) : ℕ :=
  if isConst then wY else 1

/-- Total number of variables emitted by `compileAEIP`. -/
@[expose] def aeipNumVars (N : ℕ) (isConst : Bool) (wX wY : ℕ) : ℕ :=
  let k := 4 * N
  let xW := aeipXW isConst wX
  let yW := aeipYW isConst wY
  let reg6 := 6 * xW + 6 * yW + 9 + 3 * (k + 1) +
    (k + 4) * unifKVars isConst 2 1 2 3 2 +
    2 * (k + 1) * flipVars isConst
  let reg7 := reg6 + 4 * satBaseVars isConst 2 1 2 3 2
  let reg8 := reg7 + (8 * k * k + 2) * satBaseVars isConst 3 3 2 5 3
  reg8 + 6 * N ^ 4 * satBaseVars isConst 105 114 17 47 7

/-- Cardinality bound `bounds j` for variable index `j < aeipNumVars`. -/
def aeipBoundAt (N m n : ℕ) (isConst : Bool) (wX wY j : ℕ) : ℕ :=
  if isConst then 2
  else
    let k := 4 * N
    let r1 := 6 * aeipXW false wX
    let r2 := r1 + 6 * aeipYW false wY
    let r3 := r2 + 9
    let r4 := r3 + 3 * (k + 1)
    let vU2 := unifKVars false 2 1 2 3 2
    let r5 := r4 + (k + 4) * vU2
    let vFl := flipVars false
    let r6 := r5 + 2 * (k + 1) * vFl
    let vS2 := satBaseVars false 2 1 2 3 2
    let r7 := r6 + 4 * vS2
    let vS3 := satBaseVars false 3 3 2 5 3
    let r8 := r7 + (8 * k * k + 2) * vS3
    let vS105 := satBaseVars false 105 114 17 47 7
    if j < r1 then m
    else if j < r2 then n
    else if j < r4 then 2
    else if j < r5 then unifKBoundAt false 2 1 2 3 2 ((j - r4) % vU2)
    else if j < r6 then flipBoundAt false ((j - r5) % vFl)
    else if j < r7 then satBaseBoundAt false 2 1 2 3 2 ((j - r6) % vS2)
    else if j < r8 then satBaseBoundAt false 3 3 2 5 3 ((j - r7) % vS3)
    else satBaseBoundAt false 105 114 17 47 7 ((j - r8) % vS105)

/-- Total number of premise CI triples emitted by `compileAEIP`. -/
@[expose] def aeipNumPrems (N : ℕ) : ℕ :=
  let k := 4 * N
  let pU2 := unifKPrems 1 2 3 2
  let pFl := flipPrems
  let pS2 := satBasePrems 1 2 3 2
  let pS3 := satBasePrems 3 2 5 3
  let pS105 := satBasePrems 114 17 47 7
  54 + 2 * (k + 1) + 2 * k * k + (k + 4) * pU2 + 2 * (k + 1) * pFl +
    4 * pS2 + (8 * k * k + 2) * pS3 + 6 * N ^ 4 * pS105

/-- Helper testing `j ∈ W` for `0..k`. -/
def aeipIsW (N : ℕ) (isConst : Bool) (wX wY j : ℕ) : Bool :=
  let reg3 := 6 * aeipXW isConst wX + 6 * aeipYW isConst wY + 9
  let k := 4 * N
  decide (reg3 ≤ j ∧ j < reg3 + 3 * (k + 1) ∧ (j - reg3) % 3 = 0)

/-- Helper testing `j ∈ V` with coordinate filter `coordOk : ℕ → Bool`. -/
def aeipVFilter (N : ℕ) (isConst : Bool) (wX wY : ℕ) (coordOk : ℕ → Bool) (j : ℕ) : Bool :=
  let reg3 := 6 * aeipXW isConst wX + 6 * aeipYW isConst wY + 9
  let k := 4 * N
  decide (reg3 ≤ j ∧ j < reg3 + 3 * (k + 1) ∧ (j - reg3) % 3 = 1) && coordOk ((j - reg3) / 3)

/-- Helper testing `j ∈ Vb` with coordinate filter `coordOk : ℕ → Bool`. -/
def aeipVbFilter (N : ℕ) (isConst : Bool) (wX wY : ℕ) (coordOk : ℕ → Bool) (j : ℕ) : Bool :=
  let reg3 := 6 * aeipXW isConst wX + 6 * aeipYW isConst wY + 9
  let k := 4 * N
  decide (reg3 ≤ j ∧ j < reg3 + 3 * (k + 1) ∧ (j - reg3) % 3 = 2) && coordOk ((j - reg3) / 3)

/-- Helper testing `j ∈ (V, Vb, F)` (`predCold` left argument). -/
def aeipIsVVbF (N : ℕ) (isConst : Bool) (wX wY j : ℕ) : Bool :=
  let r2 := 6 * aeipXW isConst wX + 6 * aeipYW isConst wY
  let r3 := r2 + 9
  let k := 4 * N
  decide (j = r2 + 1) ||
    decide (r3 ≤ j ∧ j < r3 + 3 * (k + 1) ∧ ((j - r3) % 3 = 1 ∨ (j - r3) % 3 = 2))

/-- Helper testing subset membership among `(X₁, X₂, Y₁, Y₂, Z)`. -/
def aeipEHas (isConst : Bool) (wX wY : ℕ) (uX1 uX2 uY1 uY2 uZ : Bool) (j : ℕ) : Bool :=
  let xW := aeipXW isConst wX
  let yW := aeipYW isConst wY
  let r1 := 6 * xW
  let r2 := r1 + 6 * yW
  (uX1 && blkMem (0, xW) j) ||
  (uX2 && blkMem (xW, xW) j) ||
  (uY1 && blkMem (r1, yW) j) ||
  (uY2 && blkMem (r1 + yW, yW) j) ||
  (uZ && blkMem (r2 + 2, 1) j)

/-- Premise bit `aeipPremBit` for the fixed `54`-triple preamble (`t < 54`). -/
def aeipPreambleBit (isConst : Bool) (wX wY t s j : ℕ) : Bool :=
  let xW := aeipXW isConst wX
  let yW := aeipYW isConst wY
  let r1 := 6 * xW
  let r2 := r1 + 6 * yW
  let blkX1 : Blk := (0, xW); let blkX2 : Blk := (xW, xW)
  let blkY1 : Blk := (r1, yW); let blkY2 : Blk := (r1 + yW, yW)
  let blkB : Blk := (r2, 1); let blkF : Blk := (r2 + 1, 1); let blkZ : Blk := (r2 + 2, 1)
  let blkUX : Blk := (r2 + 3, 1); let blkUY : Blk := (r2 + 4, 1)
  if t < 6 then triplePredHas blkX1 (2 * xW, xW) (3 * xW, xW) t s j
  else if t < 12 then triplePredHas blkX2 (4 * xW, xW) (5 * xW, xW) (t - 6) s j
  else if t < 18 then triplePredHas blkY1 (r1 + 2 * yW, yW) (r1 + 3 * yW, yW) (t - 12) s j
  else if t < 24 then triplePredHas blkY2 (r1 + 4 * yW, yW) (r1 + 5 * yW, yW) (t - 18) s j
  else if t = 24 then if s = 0 then blkMem blkX1 j else if s = 1 then blkMem blkUX j else false
  else if t = 25 then if s = 0 then blkMem blkX2 j else if s = 1 then blkMem blkUX j else false
  else if t = 26 then
    if s < 2 then blkMem blkX1 j else blkMem blkX2 j || blkMem blkUX j
  else if t = 27 then
    if s < 2 then blkMem blkX2 j else blkMem blkX1 j || blkMem blkUX j
  else if t = 28 then
    if s < 2 then blkMem blkUX j else blkMem blkX1 j || blkMem blkX2 j
  else if t = 29 then if s = 0 then blkMem blkY1 j else if s = 1 then blkMem blkUY j else false
  else if t = 30 then if s = 0 then blkMem blkY2 j else if s = 1 then blkMem blkUY j else false
  else if t = 31 then
    if s < 2 then blkMem blkY1 j else blkMem blkY2 j || blkMem blkUY j
  else if t = 32 then
    if s < 2 then blkMem blkY2 j else blkMem blkY1 j || blkMem blkUY j
  else if t = 33 then
    if s < 2 then blkMem blkUY j else blkMem blkY1 j || blkMem blkY2 j
  else if t = 34 then
    if s = 0 then blkMem blkX1 j || blkMem blkX2 j || blkMem blkY1 j || blkMem blkY2 j
    else if s = 1 then blkMem blkZ j else false
  else if t = 35 then
    if s = 0 then blkMem blkX1 j || blkMem blkX2 j || blkMem blkZ j
    else if s = 1 then blkMem blkY1 j || blkMem blkY2 j else false
  else if t = 36 then
    if s = 0 then blkMem blkY1 j || blkMem blkY2 j || blkMem blkZ j
    else if s = 1 then blkMem blkX1 j || blkMem blkX2 j else false
  else if t < 49 then unifEqPredHas isConst 2 blkF blkB (r2 + 6) (t - 37) s j
  else false

/-- Premise bit `aeipPremBit D isConst wX wY t s j` for premise `t < aeipNumPrems D.numTiles`,
set `s ∈ {0, 1, 2}` (`A, B, C`), variable `j < aeipNumVars D.numTiles isConst wX wY`. -/
def aeipPremBit (D : TilingSystem) (isConst : Bool) (wX wY t s j : ℕ) : Bool :=
  let N := D.numTiles
  let k := 4 * N
  let xW := aeipXW isConst wX
  let yW := aeipYW isConst wY
  let r1 := 6 * xW
  let r2 := r1 + 6 * yW
  let r3 := r2 + 9
  let vU2 := unifKVars isConst 2 1 2 3 2
  let r4 := r3 + 3 * (k + 1)
  let r5 := r4 + (k + 4) * vU2
  let vFl := flipVars isConst
  let r6 := r5 + 2 * (k + 1) * vFl
  let vS2 := satBaseVars isConst 2 1 2 3 2
  let r7 := r6 + 4 * vS2
  let vS3 := satBaseVars isConst 3 3 2 5 3
  let r8 := r7 + (8 * k * k + 2) * vS3
  let vS105 := satBaseVars isConst 105 114 17 47 7
  let blkB : Blk := (r2, 1); let blkF : Blk := (r2 + 1, 1); let blkZ : Blk := (r2 + 2, 1)
  let blkUX : Blk := (r2 + 3, 1); let blkUY : Blk := (r2 + 4, 1); let blkG : Blk := (r2 + 5, 1)
  let pU2 := unifKPrems 1 2 3 2
  let pFl := flipPrems
  let pS2 := satBasePrems 1 2 3 2
  let pS3 := satBasePrems 3 2 5 3
  let pS105 := satBasePrems 114 17 47 7
  let c0 := 54
  let c1 := c0 + 2 * (k + 1)
  let c2 := c1 + 2 * k * k
  let c3 := c2 + (k + 4) * pU2
  let c4 := c3 + 2 * (k + 1) * pFl
  let c5 := c4 + 4 * pS2
  let c6 := c5 + (8 * k * k + 2) * pS3
  if t < 49 then aeipPreambleBit isConst wX wY t s j
  else if t = 49 then
    if s = 0 then aeipIsW N isConst wX wY j
    else if s = 1 then blkMem blkF j || blkMem blkG j else false
  else if t = 50 then
    if s < 2 then aeipIsW N isConst wX wY j
    else aeipEHas isConst wX wY true true true true true j
  else if t = 51 then
    if s = 0 then aeipIsVVbF N isConst wX wY j
    else if s = 1 then aeipEHas isConst wX wY true true true true true j
    else aeipIsW N isConst wX wY j
  else if t = 52 then
    if s < 2 then blkMem blkF j
    else aeipVFilter N isConst wX wY (fun _ ↦ true) j || aeipIsW N isConst wX wY j
  else if t = 53 then
    if s < 2 then blkMem blkF j
    else aeipVbFilter N isConst wX wY (fun _ ↦ true) j || aeipIsW N isConst wX wY j
  else if t < c1 then
    let dt := t - c0
    let idx := dt / 2
    let Wi : Blk := (r3 + 3 * idx, 1)
    let Vi : Blk := (r3 + 3 * idx + 1, 1)
    let Vbi : Blk := (r3 + 3 * idx + 2, 1)
    if dt % 2 = 0 then
      if s < 2 then blkMem Vi j || blkMem Vbi j else blkMem Wi j || blkMem blkF j
    else
      if s = 0 then blkMem Vi j else if s = 1 then blkMem Vbi j else blkMem Wi j
  else if t < c2 then
    let dt := t - c1
    let neg := k * k ≤ dt
    let qr := if neg then dt - k * k else dt
    let i := qr / k
    let l := qr % k
    if i < l then
      if s < 2 then blkMem blkF j
      else if neg then
        aeipVFilter N isConst wX wY (fun x ↦ decide (x = k)) j ||
        aeipVbFilter N isConst wX wY (fun x ↦ decide (x = i ∨ x = l)) j ||
        aeipIsW N isConst wX wY j
      else
        aeipVFilter N isConst wX wY (fun x ↦ decide (x = i ∨ x = l)) j ||
        aeipVbFilter N isConst wX wY (fun x ↦ decide (x = k)) j ||
        aeipIsW N isConst wX wY j
    else false
  else if t < c3 then
    let dt := t - c2
    let idx := dt / pU2
    let lt := dt % pU2
    let target : Blk :=
      if idx = 0 then blkUX else if idx = 1 then blkUY
      else if idx = 2 then blkZ else (r3 + 3 * (idx - 3), 1)
    unifKPredHas isConst 2 1 2 3 2 blkB target (r4 + idx * vU2) lt s j
  else if t < c4 then
    let dt := t - c3
    let idx := dt / pFl
    let lt := dt % pFl
    let i := idx / 2
    let target : Blk :=
      if idx % 2 = 0 then (r3 + 3 * i + 1, 1) else (r3 + 3 * i + 2, 1)
    flipPredHas isConst blkB blkF blkG target (r5 + idx * vFl) lt s j
  else if t < c5 then
    let dt := t - c4
    let idx := dt / pS2
    let lt := dt % pS2
    let eHas :=
      if idx = 0 then aeipEHas isConst wX wY true true true false true
      else if idx = 1 then aeipEHas isConst wX wY true true false true true
      else if idx = 2 then aeipEHas isConst wX wY true false true true true
      else aeipEHas isConst wX wY false true true true true
    satBasePredHas isConst 2 1 2 3 2 blkB blkF eHas
      (aeipVFilter N isConst wX wY (fun x ↦ decide (x = k))) (fun _ ↦ false)
      (r6 + idx * vS2) lt s j
  else if t < c6 then
    let dt := t - c5
    let idx := dt / pS3
    let lt := dt % pS3
    let off := r7 + idx * vS3
    if idx < 8 * k * k then
      let isH := 4 * k * k ≤ idx
      let idx' := if isH then idx - 4 * k * k else idx
      let j₁ := idx' / (4 * k)
      let j₂ := (idx' / 4) % k
      let side := idx' % 4
      let active := if isH then !isHorizGroupPair (j₁ % 4) (j₂ % 4)
        else !isVertGroupPair (j₁ % 4) (j₂ % 4)
      if active then
        let c2Has := fun x : ℕ ↦ decide (x ≠ j₁ ∧ x ≠ j₂)
        let sHas := if side < 2 then fun _ ↦ false
          else aeipVFilter N isConst wX wY c2Has
        let sbHas := if side < 2 then aeipVbFilter N isConst wX wY c2Has
          else fun _ ↦ false
        let eHas :=
          if isH then
            if side % 2 = 0 then aeipEHas isConst wX wY true false true true true
            else aeipEHas isConst wX wY false true true true true
          else
            if side % 2 = 0 then aeipEHas isConst wX wY true true true false true
            else aeipEHas isConst wX wY true true false true true
        satBasePredHas isConst 3 3 2 5 3 blkB blkF eHas sHas sbHas off lt s j
      else false
    else
      let neg := idx = 8 * k * k + 1
      let sHas := if neg then aeipVFilter N isConst wX wY (fun x ↦ decide (x = k))
        else fun _ ↦ false
      let sbHas := if neg then fun _ ↦ false
        else aeipVbFilter N isConst wX wY (fun x ↦ decide (x = k))
      satBasePredHas isConst 3 3 2 5 3 blkB blkF
        (aeipEHas isConst wX wY true true true true false) sHas sbHas off lt s j
  else
    let dt := t - c6
    let idx := dt / pS105
    let lt := dt % pS105
    let off := r8 + idx * vS105
    let block := idx / (2 * N ^ 4)
    let rem := idx % (2 * N ^ 4)
    let q := rem / 2
    let neg := rem % 2 = 1
    let t0 := q / N ^ 3
    let t1 := (q / N ^ 2) % N
    let t2 := (q / N) % N
    let t3 := q % N
    let active : Bool :=
      if h0 : t0 < N then if h1 : t1 < N then if h2 : t2 < N then if h3 : t3 < N then
        if block = 0 then !inD11Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
        else if block = 1 then !inD12Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
        else !inD21Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
      else false else false else false else false
    if active then
      let c4Has := fun x : ℕ ↦
        decide (x ≠ 4 * t0 ∧ x ≠ 4 * t1 + 1 ∧ x ≠ 4 * t2 + 2 ∧ x ≠ 4 * t3 + 3)
      let sHas := if neg then aeipVFilter N isConst wX wY c4Has else fun _ ↦ false
      let sbHas := if neg then fun _ ↦ false else aeipVbFilter N isConst wX wY c4Has
      let eHas :=
        if block = 0 then aeipEHas isConst wX wY true false true false true
        else if block = 1 then aeipEHas isConst wX wY true false false true true
        else aeipEHas isConst wX wY false true true false true
      satBasePredHas isConst 105 114 17 47 7 blkB blkF eHas sHas sbHas off lt s j
    else false

/-- Conclusion bit `aeipConclBit` enforcing the appearance of `targetTile` (`Section 4.7`):
`H(F | V_{S}, Vb_{Sbar}, W) = 0` for `w₀ = labelBitVec 0 (gTile targetTile 0)`. -/
def aeipConclBit (N tIdx : ℕ) (isConst : Bool) (wX wY s j : ℕ) : Bool :=
  let r2 := 6 * aeipXW isConst wX + 6 * aeipYW isConst wY
  if s < 2 then decide (j = r2 + 1)
  else
    aeipIsW N isConst wX wY j ||
    aeipVFilter N isConst wX wY (fun x ↦ decide (x = 4 * tIdx)) j ||
    aeipVbFilter N isConst wX wY (fun x ↦ decide (x ≠ 4 * tIdx)) j

/-- Compiled `BoundedCIInst` for `(D, targetTile, m, n, isConst, wX, wY)`. -/
@[expose] def compileAEIP (D : TilingSystem) (targetTile : Fin D.numTiles) (m n : ℕ)
    (isConst : Bool) (wX wY : ℕ) : BoundedCIInst where
  numPremises := aeipNumPrems D.numTiles
  numVars := aeipNumVars D.numTiles isConst wX wY
  premises i :=
    ⟨Finset.univ.filter fun j ↦ aeipPremBit D isConst wX wY i.1 0 j.1 = true,
     Finset.univ.filter fun j ↦ aeipPremBit D isConst wX wY i.1 1 j.1 = true,
     Finset.univ.filter fun j ↦ aeipPremBit D isConst wX wY i.1 2 j.1 = true⟩
  conclusion :=
    ⟨Finset.univ.filter fun j ↦ aeipConclBit D.numTiles targetTile.1 isConst wX wY 0 j.1 = true,
     Finset.univ.filter fun j ↦ aeipConclBit D.numTiles targetTile.1 isConst wX wY 1 j.1 = true,
     Finset.univ.filter fun j ↦ aeipConclBit D.numTiles targetTile.1 isConst wX wY 2 j.1 = true⟩
  bounds j := aeipBoundAt D.numTiles m n isConst wX wY j.1

lemma isConstantBounded_compileAEIP (D : TilingSystem) (targetTile : Fin D.numTiles)
    (m n wX wY : ℕ) :
    (compileAEIP D targetTile m n true wX wY).IsConstantBounded := by
  rw [boundedCIInst_isConstantBounded_def]
  intro j
  simp only [compileAEIP, aeipBoundAt, ↓reduceIte]

private lemma map_three_blocks (f : ℕ → ℕ → Bool) (nv : ℕ) :
    (List.range nv).map (f 0) ++ (List.range nv).map (f 1) ++ (List.range nv).map (f 2) =
      (List.range (3 * nv)).map fun c ↦ f (c / nv) (c % nv) := by
  rcases Nat.eq_zero_or_pos nv with rfl | hnv
  · simp
  rw [show 3 * nv = nv + nv + nv by omega, List.range_add, List.range_add,
    List.map_append, List.map_append, List.map_map, List.map_map]
  congr 1
  · congr 1
    · refine List.map_congr_left fun j hj ↦ ?_
      rw [List.mem_range] at hj
      rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
    · refine List.map_congr_left fun j hj ↦ ?_
      rw [List.mem_range] at hj
      simp only [Function.comp_apply]
      rw [show nv + j = j + nv * 1 by omega, Nat.add_mul_div_left _ _ hnv,
        Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]
  · refine List.map_congr_left fun j hj ↦ ?_
    rw [List.mem_range] at hj
    simp only [Function.comp_apply]
    rw [show nv + nv + j = j + nv * 2 by omega, Nat.add_mul_div_left _ _ hnv,
      Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]

/-- Encoding lemma: `encodeCITriple` of any premise in `compileAEIP` matches flat range map. -/
lemma encodeCITriple_compileAEIP_premise (D : TilingSystem) (targetTile : Fin D.numTiles)
    (m n : ℕ) (isConst : Bool) (wX wY : ℕ) (i : Fin (aeipNumPrems D.numTiles)) :
    encodeCITriple ((compileAEIP D targetTile m n isConst wX wY).premises i) =
      (List.range (3 * aeipNumVars D.numTiles isConst wX wY)).map fun c ↦
        aeipPremBit D isConst wX wY i.1
          (c / aeipNumVars D.numTiles isConst wX wY)
          (c % aeipNumVars D.numTiles isConst wX wY) := by
  let nv := aeipNumVars D.numTiles isConst wX wY
  have henc (s : ℕ) :
      encodeFinsetFin (Finset.univ.filter fun j : Fin nv ↦
          aeipPremBit D isConst wX wY i.1 s j.1 = true) =
        (List.range nv).map fun j ↦ aeipPremBit D isConst wX wY i.1 s j := by
    refine List.ext_getElem (by simp [encodeFinsetFin_def]) fun idx h1 _ ↦ ?_
    simp only [encodeFinsetFin_def, List.length_map, List.length_finRange] at h1
    simp only [encodeFinsetFin_def, List.getElem_map, List.getElem_finRange, List.getElem_range,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast]
    cases h : aeipPremBit D isConst wX wY i.1 s idx <;> simp
  rw [encodeCITriple_def]
  dsimp only [compileAEIP]
  rw [henc 0, henc 1, henc 2]
  exact map_three_blocks (aeipPremBit D isConst wX wY i.1) nv

/-- Encoding lemma: `encodeCITriple` of `conclusion` in `compileAEIP` matches flat range map. -/
lemma encodeCITriple_compileAEIP_conclusion (D : TilingSystem) (targetTile : Fin D.numTiles)
    (m n : ℕ) (isConst : Bool) (wX wY : ℕ) :
    encodeCITriple (compileAEIP D targetTile m n isConst wX wY).conclusion =
      (List.range (3 * aeipNumVars D.numTiles isConst wX wY)).map fun c ↦
        aeipConclBit D.numTiles targetTile.1 isConst wX wY
          (c / aeipNumVars D.numTiles isConst wX wY)
          (c % aeipNumVars D.numTiles isConst wX wY) := by
  let nv := aeipNumVars D.numTiles isConst wX wY
  have henc (s : ℕ) :
      encodeFinsetFin (Finset.univ.filter fun j : Fin nv ↦
          aeipConclBit D.numTiles targetTile.1 isConst wX wY s j.1 = true) =
        (List.range nv).map fun j ↦ aeipConclBit D.numTiles targetTile.1 isConst wX wY s j := by
    refine List.ext_getElem (by simp [encodeFinsetFin_def]) fun idx h1 _ ↦ ?_
    simp only [encodeFinsetFin_def, List.length_map, List.length_finRange] at h1
    simp only [encodeFinsetFin_def, List.getElem_map, List.getElem_finRange, List.getElem_range,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast]
    cases h : aeipConclBit D.numTiles targetTile.1 isConst wX wY s idx <;> simp
  rw [encodeCITriple_def]
  dsimp only [compileAEIP]
  rw [henc 0, henc 1, henc 2]
  exact map_three_blocks (aeipConclBit D.numTiles targetTile.1 isConst wX wY) nv

end AEIPCompiler

section SlotDefAPI

lemma triplePredHas_def (Y₁ Y₂ Y₃ : Blk) (t s j : ℕ) :
    triplePredHas Y₁ Y₂ Y₃ t s j =
      (if t = 0 then if s < 2 then blkMem Y₁ j else blkMem Y₂ j || blkMem Y₃ j
      else if t = 1 then if s < 2 then blkMem Y₂ j else blkMem Y₁ j || blkMem Y₃ j
      else if t = 2 then if s < 2 then blkMem Y₃ j else blkMem Y₁ j || blkMem Y₂ j
      else if t = 3 then
        if s = 0 then blkMem Y₁ j else if s = 1 then blkMem Y₂ j else false
      else if t = 4 then
        if s = 0 then blkMem Y₁ j else if s = 1 then blkMem Y₃ j else false
      else
        if s = 0 then blkMem Y₂ j else if s = 1 then blkMem Y₃ j else false) := by
  unfold triplePredHas; rfl

lemma unifPrems_eq : unifPrems = 6 := rfl
lemma unifEqPrems_eq : unifEqPrems = 12 := rfl
lemma powPrems_eq (l : ℕ) : powPrems l = 14 + 13 * l := rfl
lemma prod2Prems_eq : prod2Prems = 40 := rfl
lemma gesqrtPrems_eq : gesqrtPrems = 46 := rfl
lemma lePrems_eq : lePrems = 86 := rfl

lemma unifKPrems_eq (p₁ q₁ p₂ q₂ : ℕ) :
    unifKPrems p₁ q₁ p₂ q₂ = 246 + 13 * (p₁ + q₁ + p₂ + q₂) := by
  unfold unifKPrems unifEqPrems unifPrems powPrems lePrems prod2Prems gesqrtPrems
  omega

lemma unifKPrems_pos (p₁ q₁ p₂ q₂ : ℕ) : 0 < unifKPrems p₁ q₁ p₂ q₂ := by
  rw [unifKPrems_eq]; omega

lemma flipPrems_eq :
    flipPrems =
      unifKPrems 5 3 9 4 + unifKPrems 1 2 3 2 + 2 +
        (unifKPrems 3 2 5 3 + 2) + (unifKPrems 3 2 5 3 + 2) := rfl

lemma flipPrems_val : flipPrems = 1705 := by
  rw [flipPrems_eq, unifKPrems_eq, unifKPrems_eq, unifKPrems_eq]

lemma satBasePrems_eq (p₁ q₁ p₂ q₂ : ℕ) :
    satBasePrems p₁ q₁ p₂ q₂ = unifKPrems p₁ q₁ p₂ q₂ + 2 := rfl

lemma satBasePrems_pos (p₁ q₁ p₂ q₂ : ℕ) : 0 < satBasePrems p₁ q₁ p₂ q₂ := by
  rw [satBasePrems_eq]; exact Nat.succ_pos _

lemma unifEqPredHas_def (isConst : Bool) (boundY : ℕ) (Y Z : Blk) (off t s j : ℕ) :
    unifEqPredHas isConst boundY Y Z off t s j =
      (let w := constWidth isConst boundY
      if t < 6 then triplePredHas Y (off, w) (off + w, w) t s j
      else triplePredHas Z (off, w) (off + 2 * w, w) (t - 6) s j) := by
  unfold unifEqPredHas; rfl

lemma powPredHas_def (isConst : Bool) (l bY bG : ℕ) (Y G : Blk) (off t s j : ℕ) :
    powPredHas isConst l bY bG Y G off t s j =
      (let wY := constWidth isConst bY
      let wG := constWidth isConst bG
      let Zall : Blk := (off, l * wY)
      let U : Blk := (off + l * wY, wG)
      let offEqGU := off + l * wY + wG
      let offEqYZ := offEqGU + 3 * wG
      if t < 12 then unifEqPredHas isConst bG G U offEqGU t s j
      else if t = 12 then if s < 2 then blkMem U j else blkMem Zall j
      else if t = 13 then if s < 2 then blkMem Zall j else blkMem U j
      else
        let q := (t - 14) / 13
        let r := (t - 14) % 13
        let Zq : Blk := (off + q * wY, wY)
        if r < 12 then unifEqPredHas isConst bY Y Zq (offEqYZ + q * (3 * wY)) r s j
        else
          let Zlt : Blk := (off, q * wY)
          if s = 0 then blkMem Zq j else if s = 1 then blkMem Zlt j else false) := by
  unfold powPredHas; rfl

lemma prod2PredHas_def (isConst : Bool) (b₀ b₁ bG : ℕ) (Y₀ Y₁ G : Blk) (off t s j : ℕ) :
    prod2PredHas isConst b₀ b₁ bG Y₀ Y₁ G off t s j =
      (let w₀ := constWidth isConst b₀
      let w₁ := constWidth isConst b₁
      let wG := constWidth isConst bG
      let Z₀ : Blk := (off, w₀)
      let Z₁ : Blk := (off + w₀, w₁)
      let U : Blk := (off + w₀ + w₁, wG)
      let Zall : Blk := (off, w₀ + w₁)
      let offEqGU := off + w₀ + w₁ + wG
      let offEq0 := offEqGU + 3 * wG
      let offEq1 := offEq0 + 3 * w₀
      if t < 12 then unifEqPredHas isConst bG G U offEqGU t s j
      else if t = 12 then if s < 2 then blkMem U j else blkMem Zall j
      else if t = 13 then if s < 2 then blkMem Zall j else blkMem U j
      else if t < 26 then unifEqPredHas isConst b₀ Y₀ Z₀ offEq0 (t - 14) s j
      else if t = 26 then false
      else if t < 39 then unifEqPredHas isConst b₁ Y₁ Z₁ offEq1 (t - 27) s j
      else if s = 0 then blkMem Z₁ j else if s = 1 then blkMem Z₀ j else false) := by
  unfold prod2PredHas; rfl

lemma gesqrtPredHas_def (isConst : Bool) (bY bG : ℕ) (Y G : Blk) (off t s j : ℕ) :
    gesqrtPredHas isConst bY bG Y G off t s j =
      (let wY := constWidth isConst bY
      let wG := constWidth isConst bG
      let W : Blk := (off, wG)
      let U : Blk := (off + wG, wG)
      let V : Blk := (off + 2 * wG, wY)
      let Z : Blk := (off + 2 * wG + wY, wY)
      let offEqYZ := off + 2 * wG + 2 * wY
      let offUnifW := offEqYZ + 3 * wY
      let offEqGU := offUnifW + 2 * wG
      let offEqZV := offEqGU + 3 * wG
      if t < 12 then unifEqPredHas isConst bY Y Z offEqYZ t s j
      else if t < 18 then unifPredHas isConst bG W offUnifW (t - 12) s j
      else if t = 18 then
        if s = 0 then blkMem W j else if s = 1 then blkMem Z j else false
      else if t < 31 then unifEqPredHas isConst bG G U offEqGU (t - 19) s j
      else if t = 31 then if s < 2 then blkMem U j else blkMem Z j || blkMem W j
      else if t = 32 then if s < 2 then blkMem Z j || blkMem W j else blkMem U j
      else if t < 45 then unifEqPredHas isConst bY Z V offEqZV (t - 33) s j
      else if s < 2 then blkMem U j else blkMem Z j || blkMem V j) := by
  unfold gesqrtPredHas; rfl

lemma lePredHas_def (isConst : Bool) (bY bZ : ℕ) (Y Z : Blk) (off t s j : ℕ) :
    lePredHas isConst bY bZ Y Z off t s j =
      (let bU := bY * bZ
      let wU := constWidth isConst bU
      let U : Blk := (off, wU)
      let offP := off + wU
      let offG := offP + prod2Vars isConst bY bZ bU
      if t < prod2Prems then prod2PredHas isConst bY bZ bU Y Z U offP t s j
      else gesqrtPredHas isConst bZ bU Z U offG (t - prod2Prems) s j) := by
  unfold lePredHas; rfl

lemma unifKPredHas_def (isConst : Bool) (k p₁ q₁ p₂ q₂ : ℕ) (B Y : Blk) (off t s j : ℕ) :
    unifKPredHas isConst k p₁ q₁ p₂ q₂ B Y off t s j =
      (let bV1 := 2 ^ p₁; let bV2 := 2 ^ p₂; let bW1 := k ^ q₁; let bW2 := k ^ q₂
      let w2 := constWidth isConst 2
      let wV1 := constWidth isConst bV1; let wV2 := constWidth isConst bV2
      let wW1 := constWidth isConst bW1; let wW2 := constWidth isConst bW2
      let U : Blk := (off, w2)
      let V₁ : Blk := (off + w2, wV1)
      let V₂ : Blk := (off + w2 + wV1, wV2)
      let W₁ : Blk := (off + w2 + wV1 + wV2, wW1)
      let W₂ : Blk := (off + w2 + wV1 + wV2 + wW1, wW2)
      let o0 := off + w2 + wV1 + wV2 + wW1 + wW2
      let o1 := o0 + unifEqVars isConst 2
      let o2 := o1 + unifVars isConst k
      let o3 := o2 + powVars isConst p₁ 2 bV1
      let o4 := o3 + powVars isConst q₁ k bW1
      let o5 := o4 + leVars isConst bV1 bW1
      let o6 := o5 + powVars isConst p₂ 2 bV2
      let o7 := o6 + powVars isConst q₂ k bW2
      let t1 := unifEqPrems
      let t2 := t1 + unifPrems
      let t3 := t2 + powPrems p₁
      let t4 := t3 + powPrems q₁
      let t5 := t4 + lePrems
      let t6 := t5 + powPrems p₂
      let t7 := t6 + powPrems q₂
      if t < t1 then unifEqPredHas isConst 2 U B o0 t s j
      else if t < t2 then unifPredHas isConst k Y o1 (t - t1) s j
      else if t < t3 then powPredHas isConst p₁ 2 bV1 U V₁ o2 (t - t2) s j
      else if t < t4 then powPredHas isConst q₁ k bW1 Y W₁ o3 (t - t3) s j
      else if t < t5 then lePredHas isConst bV1 bW1 V₁ W₁ o4 (t - t4) s j
      else if t < t6 then powPredHas isConst p₂ 2 bV2 U V₂ o5 (t - t5) s j
      else if t < t7 then powPredHas isConst q₂ k bW2 Y W₂ o6 (t - t6) s j
      else lePredHas isConst bW2 bV2 W₂ V₂ o7 (t - t7) s j) := by
  unfold unifKPredHas; rfl

lemma flipPredHas_def (isConst : Bool) (B F G₁ G₂ : Blk) (off t s j : ℕ) :
    flipPredHas isConst B F G₁ G₂ off t s j =
      (let w4 := constWidth isConst 4; let w3 := constWidth isConst 3
      let U : Blk := (off, w4)
      let Z₁ : Blk := (off + w4, w3)
      let Z₂ : Blk := (off + w4 + w3, w3)
      let o0 := off + w4 + w3 + w3
      let o1 := o0 + unifKVars isConst 4 5 3 9 4
      let o2 := o1 + unifKVars isConst 2 1 2 3 2
      let o3 := o2 + unifKVars isConst 3 3 2 5 3
      let t1 := unifKPrems 5 3 9 4
      let t2 := t1 + unifKPrems 1 2 3 2
      let t3 := t2 + 2
      let t4 := t3 + unifKPrems 3 2 5 3 + 2
      if t < t1 then unifKPredHas isConst 4 5 3 9 4 B U o0 t s j
      else if t < t2 then unifKPredHas isConst 2 1 2 3 2 B F o1 (t - t1) s j
      else if t = t2 then
        if s < 2 then blkMem F j || blkMem G₁ j || blkMem G₂ j else blkMem U j
      else if t = t2 + 1 then
        if s = 0 then blkMem G₁ j else if s = 1 then blkMem G₂ j else blkMem F j
      else if t < t4 then
        let dt := t - t3
        let uPre := unifKPrems 3 2 5 3
        if dt < uPre then unifKPredHas isConst 3 3 2 5 3 B Z₁ o2 dt s j
        else if dt = uPre then
          if s = 0 then blkMem Z₁ j else if s = 1 then blkMem G₁ j else false
        else if s < 2 then blkMem U j else blkMem G₁ j || blkMem Z₁ j
      else
        let dt := t - t4
        let uPre := unifKPrems 3 2 5 3
        if dt < uPre then unifKPredHas isConst 3 3 2 5 3 B Z₂ o3 dt s j
        else if dt = uPre then
          if s = 0 then blkMem Z₂ j else if s = 1 then blkMem G₂ j else false
        else if s < 2 then blkMem U j else blkMem G₂ j || blkMem Z₂ j) := by
  unfold flipPredHas; rfl

lemma satBasePredHas_def (isConst : Bool) (kU p₁ q₁ p₂ q₂ : ℕ) (B F : Blk)
    (eHas sHas sbHas : ℕ → Bool) (off t s j : ℕ) :
    satBasePredHas isConst kU p₁ q₁ p₂ q₂ B F eHas sHas sbHas off t s j =
      (let wU := constWidth isConst kU
      let U : Blk := (off, wU)
      let o0 := off + wU
      let t1 := unifKPrems p₁ q₁ p₂ q₂
      if t < t1 then unifKPredHas isConst kU p₁ q₁ p₂ q₂ B U o0 t s j
      else if t = t1 then
        if s = 0 then blkMem U j else if s = 1 then eHas j || sHas j || sbHas j else false
      else if s < 2 then blkMem F j
      else sHas j || sbHas j || eHas j || blkMem U j) := by
  unfold satBasePredHas; rfl

lemma aeipNumPrems_eq (N : ℕ) :
    aeipNumPrems N =
      54 + 2 * (4 * N + 1) + 2 * (4 * N) * (4 * N) +
        (4 * N + 4) * unifKPrems 1 2 3 2 + 2 * (4 * N + 1) * flipPrems +
        4 * satBasePrems 1 2 3 2 + (8 * (4 * N) * (4 * N) + 2) * satBasePrems 3 2 5 3 +
        6 * N ^ 4 * satBasePrems 114 17 47 7 := rfl

lemma aeipBoundAt_def (N m n : ℕ) (isConst : Bool) (wX wY j : ℕ) :
    aeipBoundAt N m n isConst wX wY j =
      if isConst then 2
      else
        let k := 4 * N
        let r1 := 6 * aeipXW false wX
        let r2 := r1 + 6 * aeipYW false wY
        let r3 := r2 + 9
        let r4 := r3 + 3 * (k + 1)
        let vU2 := unifKVars false 2 1 2 3 2
        let r5 := r4 + (k + 4) * vU2
        let vFl := flipVars false
        let r6 := r5 + 2 * (k + 1) * vFl
        let vS2 := satBaseVars false 2 1 2 3 2
        let r7 := r6 + 4 * vS2
        let vS3 := satBaseVars false 3 3 2 5 3
        let r8 := r7 + (8 * k * k + 2) * vS3
        let vS105 := satBaseVars false 105 114 17 47 7
        if j < r1 then m
        else if j < r2 then n
        else if j < r4 then 2
        else if j < r5 then unifKBoundAt false 2 1 2 3 2 ((j - r4) % vU2)
        else if j < r6 then flipBoundAt false ((j - r5) % vFl)
        else if j < r7 then satBaseBoundAt false 2 1 2 3 2 ((j - r6) % vS2)
        else if j < r8 then satBaseBoundAt false 3 3 2 5 3 ((j - r7) % vS3)
        else satBaseBoundAt false 105 114 17 47 7 ((j - r8) % vS105) := by
  unfold aeipBoundAt; rfl

lemma aeipIsW_def (N : ℕ) (isConst : Bool) (wX wY j : ℕ) :
    aeipIsW N isConst wX wY j =
      (let reg3 := 6 * aeipXW isConst wX + 6 * aeipYW isConst wY + 9
      let k := 4 * N
      decide (reg3 ≤ j ∧ j < reg3 + 3 * (k + 1) ∧ (j - reg3) % 3 = 0)) := by
  unfold aeipIsW; rfl

lemma aeipVFilter_def (N : ℕ) (isConst : Bool) (wX wY : ℕ) (coordOk : ℕ → Bool) (j : ℕ) :
    aeipVFilter N isConst wX wY coordOk j =
      (let reg3 := 6 * aeipXW isConst wX + 6 * aeipYW isConst wY + 9
      let k := 4 * N
      decide (reg3 ≤ j ∧ j < reg3 + 3 * (k + 1) ∧ (j - reg3) % 3 = 1) &&
        coordOk ((j - reg3) / 3)) := by
  unfold aeipVFilter; rfl

lemma aeipVbFilter_def (N : ℕ) (isConst : Bool) (wX wY : ℕ) (coordOk : ℕ → Bool) (j : ℕ) :
    aeipVbFilter N isConst wX wY coordOk j =
      (let reg3 := 6 * aeipXW isConst wX + 6 * aeipYW isConst wY + 9
      let k := 4 * N
      decide (reg3 ≤ j ∧ j < reg3 + 3 * (k + 1) ∧ (j - reg3) % 3 = 2) &&
        coordOk ((j - reg3) / 3)) := by
  unfold aeipVbFilter; rfl

lemma aeipIsVVbF_def (N : ℕ) (isConst : Bool) (wX wY j : ℕ) :
    aeipIsVVbF N isConst wX wY j =
      (let r2 := 6 * aeipXW isConst wX + 6 * aeipYW isConst wY
      let r3 := r2 + 9
      let k := 4 * N
      decide (j = r2 + 1) ||
        decide (r3 ≤ j ∧ j < r3 + 3 * (k + 1) ∧ ((j - r3) % 3 = 1 ∨ (j - r3) % 3 = 2))) := by
  unfold aeipIsVVbF; rfl

lemma aeipEHas_def (isConst : Bool) (wX wY : ℕ) (uX1 uX2 uY1 uY2 uZ : Bool) (j : ℕ) :
    aeipEHas isConst wX wY uX1 uX2 uY1 uY2 uZ j =
      (let xW := aeipXW isConst wX
      let yW := aeipYW isConst wY
      let r1 := 6 * xW
      let r2 := r1 + 6 * yW
      (uX1 && blkMem (0, xW) j) || (uX2 && blkMem (xW, xW) j) ||
      (uY1 && blkMem (r1, yW) j) || (uY2 && blkMem (r1 + yW, yW) j) ||
      (uZ && blkMem (r2 + 2, 1) j)) := by
  unfold aeipEHas; rfl

lemma aeipPreambleBit_def (isConst : Bool) (wX wY t s j : ℕ) :
    aeipPreambleBit isConst wX wY t s j =
      (let xW := aeipXW isConst wX; let yW := aeipYW isConst wY
      let r1 := 6 * xW; let r2 := r1 + 6 * yW
      let blkX1 : Blk := (0, xW); let blkX2 : Blk := (xW, xW)
      let blkY1 : Blk := (r1, yW); let blkY2 : Blk := (r1 + yW, yW)
      let blkB : Blk := (r2, 1); let blkF : Blk := (r2 + 1, 1); let blkZ : Blk := (r2 + 2, 1)
      let blkUX : Blk := (r2 + 3, 1); let blkUY : Blk := (r2 + 4, 1)
      if t < 6 then triplePredHas blkX1 (2 * xW, xW) (3 * xW, xW) t s j
      else if t < 12 then triplePredHas blkX2 (4 * xW, xW) (5 * xW, xW) (t - 6) s j
      else if t < 18 then triplePredHas blkY1 (r1 + 2 * yW, yW) (r1 + 3 * yW, yW) (t - 12) s j
      else if t < 24 then triplePredHas blkY2 (r1 + 4 * yW, yW) (r1 + 5 * yW, yW) (t - 18) s j
      else if t = 24 then if s = 0 then blkMem blkX1 j else if s = 1 then blkMem blkUX j else false
      else if t = 25 then if s = 0 then blkMem blkX2 j else if s = 1 then blkMem blkUX j else false
      else if t = 26 then
        if s < 2 then blkMem blkX1 j else blkMem blkX2 j || blkMem blkUX j
      else if t = 27 then
        if s < 2 then blkMem blkX2 j else blkMem blkX1 j || blkMem blkUX j
      else if t = 28 then
        if s < 2 then blkMem blkUX j else blkMem blkX1 j || blkMem blkX2 j
      else if t = 29 then if s = 0 then blkMem blkY1 j else if s = 1 then blkMem blkUY j else false
      else if t = 30 then if s = 0 then blkMem blkY2 j else if s = 1 then blkMem blkUY j else false
      else if t = 31 then
        if s < 2 then blkMem blkY1 j else blkMem blkY2 j || blkMem blkUY j
      else if t = 32 then
        if s < 2 then blkMem blkY2 j else blkMem blkY1 j || blkMem blkUY j
      else if t = 33 then
        if s < 2 then blkMem blkUY j else blkMem blkY1 j || blkMem blkY2 j
      else if t = 34 then
        if s = 0 then blkMem blkX1 j || blkMem blkX2 j || blkMem blkY1 j || blkMem blkY2 j
        else if s = 1 then blkMem blkZ j else false
      else if t = 35 then
        if s = 0 then blkMem blkX1 j || blkMem blkX2 j || blkMem blkZ j
        else if s = 1 then blkMem blkY1 j || blkMem blkY2 j else false
      else if t = 36 then
        if s = 0 then blkMem blkY1 j || blkMem blkY2 j || blkMem blkZ j
        else if s = 1 then blkMem blkX1 j || blkMem blkX2 j else false
      else if t < 49 then unifEqPredHas isConst 2 blkF blkB (r2 + 6) (t - 37) s j
      else false) := by
  unfold aeipPreambleBit; rfl

lemma aeipPremBit_def (D : TilingSystem) (isConst : Bool) (wX wY t s j : ℕ) :
    aeipPremBit D isConst wX wY t s j =
      (let N := D.numTiles; let k := 4 * N
      let xW := aeipXW isConst wX; let yW := aeipYW isConst wY
      let r1 := 6 * xW; let r2 := r1 + 6 * yW; let r3 := r2 + 9
      let vU2 := unifKVars isConst 2 1 2 3 2; let r4 := r3 + 3 * (k + 1)
      let r5 := r4 + (k + 4) * vU2; let vFl := flipVars isConst
      let r6 := r5 + 2 * (k + 1) * vFl; let vS2 := satBaseVars isConst 2 1 2 3 2
      let r7 := r6 + 4 * vS2; let vS3 := satBaseVars isConst 3 3 2 5 3
      let r8 := r7 + (8 * k * k + 2) * vS3; let vS105 := satBaseVars isConst 105 114 17 47 7
      let blkB : Blk := (r2, 1); let blkF : Blk := (r2 + 1, 1); let blkZ : Blk := (r2 + 2, 1)
      let blkUX : Blk := (r2 + 3, 1); let blkUY : Blk := (r2 + 4, 1); let blkG : Blk := (r2 + 5, 1)
      let pU2 := unifKPrems 1 2 3 2; let pFl := flipPrems; let pS2 := satBasePrems 1 2 3 2
      let pS3 := satBasePrems 3 2 5 3; let pS105 := satBasePrems 114 17 47 7
      let c0 := 54; let c1 := c0 + 2 * (k + 1); let c2 := c1 + 2 * k * k
      let c3 := c2 + (k + 4) * pU2; let c4 := c3 + 2 * (k + 1) * pFl
      let c5 := c4 + 4 * pS2; let c6 := c5 + (8 * k * k + 2) * pS3
      if t < 49 then aeipPreambleBit isConst wX wY t s j
      else if t = 49 then
        if s = 0 then aeipIsW N isConst wX wY j
        else if s = 1 then blkMem blkF j || blkMem blkG j else false
      else if t = 50 then
        if s < 2 then aeipIsW N isConst wX wY j
        else aeipEHas isConst wX wY true true true true true j
      else if t = 51 then
        if s = 0 then aeipIsVVbF N isConst wX wY j
        else if s = 1 then aeipEHas isConst wX wY true true true true true j
        else aeipIsW N isConst wX wY j
      else if t = 52 then
        if s < 2 then blkMem blkF j
        else aeipVFilter N isConst wX wY (fun _ ↦ true) j || aeipIsW N isConst wX wY j
      else if t = 53 then
        if s < 2 then blkMem blkF j
        else aeipVbFilter N isConst wX wY (fun _ ↦ true) j || aeipIsW N isConst wX wY j
      else if t < c1 then
        let dt := t - c0; let idx := dt / 2
        let Wi : Blk := (r3 + 3 * idx, 1); let Vi : Blk := (r3 + 3 * idx + 1, 1)
        let Vbi : Blk := (r3 + 3 * idx + 2, 1)
        if dt % 2 = 0 then
          if s < 2 then blkMem Vi j || blkMem Vbi j else blkMem Wi j || blkMem blkF j
        else if s = 0 then blkMem Vi j else if s = 1 then blkMem Vbi j else blkMem Wi j
      else if t < c2 then
        let dt := t - c1; let neg := k * k ≤ dt
        let qr := if neg then dt - k * k else dt; let i := qr / k; let l := qr % k
        if i < l then
          if s < 2 then blkMem blkF j
          else if neg then
            aeipVFilter N isConst wX wY (fun x ↦ decide (x = k)) j ||
            aeipVbFilter N isConst wX wY (fun x ↦ decide (x = i ∨ x = l)) j ||
            aeipIsW N isConst wX wY j
          else
            aeipVFilter N isConst wX wY (fun x ↦ decide (x = i ∨ x = l)) j ||
            aeipVbFilter N isConst wX wY (fun x ↦ decide (x = k)) j ||
            aeipIsW N isConst wX wY j
        else false
      else if t < c3 then
        let dt := t - c2; let idx := dt / pU2; let lt := dt % pU2
        let target : Blk :=
          if idx = 0 then blkUX else if idx = 1 then blkUY
          else if idx = 2 then blkZ else (r3 + 3 * (idx - 3), 1)
        unifKPredHas isConst 2 1 2 3 2 blkB target (r4 + idx * vU2) lt s j
      else if t < c4 then
        let dt := t - c3; let idx := dt / pFl; let lt := dt % pFl; let i := idx / 2
        let target : Blk :=
          if idx % 2 = 0 then (r3 + 3 * i + 1, 1) else (r3 + 3 * i + 2, 1)
        flipPredHas isConst blkB blkF blkG target (r5 + idx * vFl) lt s j
      else if t < c5 then
        let dt := t - c4; let idx := dt / pS2; let lt := dt % pS2
        let eHas :=
          if idx = 0 then aeipEHas isConst wX wY true true true false true
          else if idx = 1 then aeipEHas isConst wX wY true true false true true
          else if idx = 2 then aeipEHas isConst wX wY true false true true true
          else aeipEHas isConst wX wY false true true true true
        satBasePredHas isConst 2 1 2 3 2 blkB blkF eHas
          (aeipVFilter N isConst wX wY (fun x ↦ decide (x = k))) (fun _ ↦ false)
          (r6 + idx * vS2) lt s j
      else if t < c6 then
        let dt := t - c5; let idx := dt / pS3; let lt := dt % pS3; let off := r7 + idx * vS3
        if idx < 8 * k * k then
          let isH := 4 * k * k ≤ idx; let idx' := if isH then idx - 4 * k * k else idx
          let j₁ := idx' / (4 * k); let j₂ := (idx' / 4) % k; let side := idx' % 4
          let active := if isH then !isHorizGroupPair (j₁ % 4) (j₂ % 4)
            else !isVertGroupPair (j₁ % 4) (j₂ % 4)
          if active then
            let c2Has := fun x : ℕ ↦ decide (x ≠ j₁ ∧ x ≠ j₂)
            let sHas := if side < 2 then fun _ ↦ false else aeipVFilter N isConst wX wY c2Has
            let sbHas := if side < 2 then aeipVbFilter N isConst wX wY c2Has else fun _ ↦ false
            let eHas :=
              if isH then
                if side % 2 = 0 then aeipEHas isConst wX wY true false true true true
                else aeipEHas isConst wX wY false true true true true
              else
                if side % 2 = 0 then aeipEHas isConst wX wY true true true false true
                else aeipEHas isConst wX wY true true false true true
            satBasePredHas isConst 3 3 2 5 3 blkB blkF eHas sHas sbHas off lt s j
          else false
        else
          let neg := idx = 8 * k * k + 1
          let sHas := if neg then aeipVFilter N isConst wX wY (fun x ↦ decide (x = k))
            else fun _ ↦ false
          let sbHas := if neg then fun _ ↦ false
            else aeipVbFilter N isConst wX wY (fun x ↦ decide (x = k))
          satBasePredHas isConst 3 3 2 5 3 blkB blkF
            (aeipEHas isConst wX wY true true true true false) sHas sbHas off lt s j
      else
        let dt := t - c6; let idx := dt / pS105; let lt := dt % pS105; let off := r8 + idx * vS105
        let block := idx / (2 * N ^ 4); let rem := idx % (2 * N ^ 4)
        let q := rem / 2; let neg := rem % 2 = 1
        let t0 := q / N ^ 3; let t1 := (q / N ^ 2) % N; let t2 := (q / N) % N; let t3 := q % N
        let active : Bool :=
          if h0 : t0 < N then if h1 : t1 < N then if h2 : t2 < N then if h3 : t3 < N then
            if block = 0 then !inD11Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
            else if block = 1 then !inD12Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
            else !inD21Quad D ⟨t0, h0⟩ ⟨t1, h1⟩ ⟨t2, h2⟩ ⟨t3, h3⟩
          else false else false else false else false
        if active then
          let c4Has := fun x : ℕ ↦
            decide (x ≠ 4 * t0 ∧ x ≠ 4 * t1 + 1 ∧ x ≠ 4 * t2 + 2 ∧ x ≠ 4 * t3 + 3)
          let sHas := if neg then aeipVFilter N isConst wX wY c4Has else fun _ ↦ false
          let sbHas := if neg then fun _ ↦ false else aeipVbFilter N isConst wX wY c4Has
          let eHas :=
            if block = 0 then aeipEHas isConst wX wY true false true false true
            else if block = 1 then aeipEHas isConst wX wY true false false true true
            else aeipEHas isConst wX wY false true true false true
          satBasePredHas isConst 105 114 17 47 7 blkB blkF eHas sHas sbHas off lt s j
        else false) := by
  unfold aeipPremBit; rfl

lemma aeipConclBit_def (N tIdx : ℕ) (isConst : Bool) (wX wY s j : ℕ) :
    aeipConclBit N tIdx isConst wX wY s j =
      (let r2 := 6 * aeipXW isConst wX + 6 * aeipYW isConst wY
      if s < 2 then decide (j = r2 + 1)
      else
        aeipIsW N isConst wX wY j ||
        aeipVFilter N isConst wX wY (fun x ↦ decide (x = 4 * tIdx)) j ||
        aeipVbFilter N isConst wX wY (fun x ↦ decide (x ≠ 4 * tIdx)) j) := by
  unfold aeipConclBit; rfl

end SlotDefAPI

end Papers.arxiv_2408_02550
