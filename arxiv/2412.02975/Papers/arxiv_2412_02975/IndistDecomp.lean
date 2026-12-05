module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Binghui Peng, Hongxun Wu,
   "Theoretical limitations of multi-layer Transformer", arXiv:2412.02975,
   https://arxiv.org/abs/2412.02975. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02975.Defs
public import Papers.arxiv_2412_02975.Params
public import Papers.arxiv_2412_02975.Combinatorics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Indistinguishable Decompositions & Inductive Transcript Fixing (`arXiv:2412.02975`, §4.1–§4.2)

This module formalizes the core structural machinery of Section 4:

- Player assignment splits (`LowAssign`, `HighAssign`, `glueAssign`, `splitHighEquiv`,
  `highAssignLEquiv`, `extendLow`, `extendZ`) and monotone message-bit padding
  (`AutoregressiveProtocol.padBits`).
- **Definition 4.2** (`IsIndistinguishableDecomp`) and the partial-composition image
  `partialCompImage` (`ℐ_{ℓ-1}(Z_{< ℓ})`).
- **Lemma 4.3** (`lemma_id_suffices`): a large-entropy, large-cover indistinguishable
  decomposition at `ℓ = L` refutes any protocol solving `L-FuncComp`.
- **Lemmas 4.8–4.13 & 4.16** (`lem_step1`, `lem_key_observation`, `lem_count1`,
  `lem_size1_and_step2`, `lem_size2_and_step3`): all inductive transcript-fixing steps for
  advancing an indistinguishable decomposition from level `ℓ` to `ℓ + 1`.
-/

public section

namespace Papers.arxiv_2412_02975

/-! ## Monotone Bit-Budget Padding for Autoregressive Communication Protocols -/

/-- Truncate an `ARState` of bit budget `B₂` down to `B₁ ≤ B₂` bits per token. -/
private def truncARState {N B₁ B₂ : ℕ} {tokenCount : Fin N → ℕ} {Input : Fin N → Type*}
    (hB : B₁ ≤ B₂) (i : Fin N) :
    (ℓ : ℕ) → ARState B₂ tokenCount Input i ℓ → ARState B₁ tokenCount Input i ℓ
  | 0, st => st
  | ℓ + 1, (prev, msgs) =>
    (truncARState hB i ℓ prev, fun j k ↦ msgs j ⟨k.val, by have := k.isLt; nlinarith⟩)

/-- Pad a `B₁`-bit autoregressive communication protocol to a `B₂`-bit protocol (`B₁ ≤ B₂`)
by appending zero (`false`) bits to every message, preserving exact input-output behavior. -/
def AutoregressiveProtocol.padBits {N L B₁ B₂ : ℕ} [NeZero N]
    {tokenCount : Fin N → ℕ} {Input : Fin N → Type*} {Output : Type*}
    (P : AutoregressiveProtocol N L B₁ tokenCount Input Output) (hB : B₁ ≤ B₂) :
    AutoregressiveProtocol N L B₂ tokenCount Input Output where
  msg ℓ i j hij stI stJ k :=
    if hk : k.val < 2 * B₁ * tokenCount i then
      P.msg ℓ i j hij (truncARState hB i ℓ.val stI) (truncARState hB j ℓ.val stJ) ⟨k.val, hk⟩
    else false
  output st0 := P.output (truncARState hB 0 L st0)

private theorem truncARState_padBits {N L B₁ B₂ : ℕ} [NeZero N]
    {tokenCount : Fin N → ℕ} {Input : Fin N → Type*} {Output : Type*}
    (P : AutoregressiveProtocol N L B₁ tokenCount Input Output) (hB : B₁ ≤ B₂)
    (x : ∀ i, Input i) (ℓ : ℕ) (hℓ : ℓ ≤ L) (i : Fin N) :
    truncARState hB i ℓ ((P.padBits hB).state x ℓ hℓ i) = P.state x ℓ hℓ i := by
  induction ℓ generalizing i with
  | zero =>
    rw [AutoregressiveProtocol.state_zero, AutoregressiveProtocol.state_zero]
    rfl
  | succ s ih =>
    conv_lhs => rw [AutoregressiveProtocol.state_succ]
    conv_rhs => rw [AutoregressiveProtocol.state_succ]
    refine Prod.ext (ih (by omega) i) ?_
    funext ⟨j, hij⟩ k
    change (P.padBits hB).transcript x ⟨s, hℓ⟩ i j hij ⟨k.val, _⟩ = P.transcript x ⟨s, hℓ⟩ i j hij k
    rw [AutoregressiveProtocol.transcript_eq, AutoregressiveProtocol.transcript_eq]
    change (if hk : k.val < 2 * B₁ * tokenCount i then
        P.msg ⟨s, hℓ⟩ i j hij
          (truncARState hB i s ((P.padBits hB).state x s (by omega) i))
          (truncARState hB j s ((P.padBits hB).state x s (by omega) j)) ⟨k.val, hk⟩
      else false) = _
    simp only [k.isLt, ↓reduceDIte, ih (by omega) i, ih (by omega) j]

/-- Padding message bits (`B₁ ≤ B₂`) preserves exact protocol evaluation. -/
theorem AutoregressiveProtocol.eval_padBits {N L B₁ B₂ : ℕ} [NeZero N]
    {tokenCount : Fin N → ℕ} {Input : Fin N → Type*} {Output : Type*}
    (P : AutoregressiveProtocol N L B₁ tokenCount Input Output) (hB : B₁ ≤ B₂)
    (x : ∀ i, Input i) :
    (P.padBits hB).eval x = P.eval x := by
  rw [AutoregressiveProtocol.eval_eq, AutoregressiveProtocol.eval_eq]
  change P.output (truncARState hB 0 L ((P.padBits hB).state x L le_rfl 0)) = _
  rw [truncARState_padBits]

/-- Padding message bits (`B₁ ≤ B₂`) preserves solving a target function `f`. -/
theorem AutoregressiveProtocol.solves_padBits {N L B₁ B₂ : ℕ} [NeZero N]
    {tokenCount : Fin N → ℕ} {Input : Fin N → Type*} {Output : Type*}
    (P : AutoregressiveProtocol N L B₁ tokenCount Input Output) (hB : B₁ ≤ B₂)
    {f : (∀ i, Input i) → Output} (h : P.Solves f) :
    (P.padBits hB).Solves f := by
  rw [AutoregressiveProtocol.solves_iff] at h ⊢
  intro x
  rw [P.eval_padBits hB x]
  exact h x

/-! ## Low/High Player Assignment Splits & Indistinguishable Decompositions (Definition 4.2) -/

/-- Input assignment to players `[-1 : ℓ - 1]`, i.e. indices `i : Fin (L + 2)` with `i.val ≤ ℓ`. -/
abbrev LowAssign {L : ℕ} (P : SeqCompParams L) (ℓ : ℕ) : Type :=
  (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → P.PlayerInput i.1

/-- Input assignment to players `[ℓ : L]`, i.e. indices `j : Fin (L + 2)` with `ℓ < j.val`. -/
abbrev HighAssign {L : ℕ} (P : SeqCompParams L) (ℓ : ℕ) : Type :=
  (j : {j : Fin (L + 2) // ℓ < j.val}) → P.PlayerInput j.1

/-- Combine a low assignment `lo` (`i.val ≤ ℓ`) and high assignment `hi` (`ℓ < j.val`) into a
full input assignment across all `L + 2` players. -/
def glueAssign {L : ℕ} (P : SeqCompParams L) (ℓ : ℕ)
    (lo : LowAssign P ℓ) (hi : HighAssign P ℓ) : P.FullInput :=
  fun k ↦ if h : k.val ≤ ℓ then lo ⟨k, h⟩ else hi ⟨k, by omega⟩

/-- Evaluating `glueAssign` at a low player `k.val ≤ ℓ` recovers `lo`. -/
theorem glueAssign_of_le {L : ℕ} (P : SeqCompParams L) (ℓ : ℕ)
    (lo : LowAssign P ℓ) (hi : HighAssign P ℓ) {k : Fin (L + 2)} (hk : k.val ≤ ℓ) :
    glueAssign P ℓ lo hi k = lo ⟨k, hk⟩ := by
  unfold glueAssign; simp [hk]

/-- Evaluating `glueAssign` at a high player `ℓ < k.val` recovers `hi`. -/
theorem glueAssign_of_gt {L : ℕ} (P : SeqCompParams L) (ℓ : ℕ)
    (lo : LowAssign P ℓ) (hi : HighAssign P ℓ) {k : Fin (L + 2)} (hk : ℓ < k.val) :
    glueAssign P ℓ lo hi k = hi ⟨k, hk⟩ := by
  unfold glueAssign
  have hnot : ¬ k.val ≤ ℓ := by omega
  simp [hnot]

/-- Equivalence `HighAssign P ℓ ≃ HighAssign P (ℓ + 1) × A_ℓ` peeling off player `ℓ`
(`index = ℓ + 1 = (ℓ - 1) + 2`) for `2 ≤ ℓ < L`. -/
def splitHighEquiv {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L) :
    HighAssign P ℓ ≃
      HighAssign P (ℓ + 1) × (Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))) where
  toFun hi :=
    (fun ⟨j, hj⟩ ↦ hi ⟨j, by omega⟩,
     hi ⟨⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩, by dsimp only; omega⟩)
  invFun p := fun ⟨j, hj⟩ ↦
    if hgt : ℓ + 1 < j.val then
      p.1 ⟨j, hgt⟩
    else
      have hjeq : (⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩ : Fin (L + 2)) = j :=
        Fin.ext (by dsimp only; omega)
      cast (congrArg P.PlayerInput hjeq) p.2
  left_inv hi := by
    funext ⟨j, hj⟩
    dsimp only
    by_cases hgt : ℓ + 1 < j.val
    · simp [hgt]
    · simp only [hgt, ↓reduceDIte]
      have hjeq : j = ⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      subst hjeq
      rfl
  right_inv := fun ⟨hi', b⟩ ↦ by
    apply Prod.ext
    · funext ⟨j, hj⟩
      simp [hj]
    · dsimp only
      have hnot : ¬ ℓ + 1 < (ℓ - 1) + 2 := by omega
      simp only [hnot, ↓reduceDIte]
      exact cast_eq _ b

/-- Equivalence `HighAssign P L ≃ A_L` (player `L` is the sole player with `L < j.val`). -/
def highAssignLEquiv {L : ℕ} (P : SeqCompParams L) (hL : 1 ≤ L) :
    HighAssign P L ≃ (Fin (P.N (L - 1)) → Fin (P.N (L - 1))) where
  toFun hi := hi ⟨⟨(L - 1) + 2, by clear * - hL; omega⟩, by dsimp only; omega⟩
  invFun f := fun ⟨j, hj⟩ ↦
    have hjeq : (⟨(L - 1) + 2, by clear * - hL; omega⟩ : Fin (L + 2)) = j :=
      Fin.ext (by dsimp only; omega)
    cast (congrArg P.PlayerInput hjeq) f
  left_inv hi := by
    funext ⟨j, hj⟩
    dsimp only
    have hjeq : j = ⟨(L - 1) + 2, by clear * - hL; omega⟩ := Fin.ext (by dsimp only; omega)
    subst hjeq
    rfl
  right_inv f := by dsimp only; exact cast_eq _ f

/-- Extend a low assignment `lo` on `[-1 : ℓ - 1]` by `b ∈ A_ℓ` to get an assignment on
`[-1 : ℓ]`. -/
def extendLow {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (lo : LowAssign P ℓ) (b : Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))) :
    LowAssign P (ℓ + 1) :=
  fun ⟨i, hi⟩ ↦
    if hle : i.val ≤ ℓ then
      lo ⟨i, hle⟩
    else
      have hieq : (⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩ : Fin (L + 2)) = i :=
        Fin.ext (by dsimp only; omega)
      cast (congrArg P.PlayerInput hieq) b

/-- Extend a family of low subsets `Z` on `[-1 : ℓ - 1]` by `Z_ℓ ⊆ A_ℓ` to `[-1 : ℓ]`. -/
def extendZ {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1))
    (Zℓ : Finset (Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1)))) :
    (i : {i : Fin (L + 2) // i.val ≤ ℓ + 1}) → Finset (P.PlayerInput i.1) :=
  fun ⟨i, hi⟩ ↦
    if hle : i.val ≤ ℓ then
      Z ⟨i, hle⟩
    else
      have hieq : (⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩ : Fin (L + 2)) = i :=
        Fin.ext (by dsimp only; omega)
      cast (congrArg (fun k ↦ Finset (P.PlayerInput k)) hieq) Zℓ

/-- On indices `i ≤ ℓ`, `extendZ` agrees with `Z`. -/
theorem extendZ_apply_le {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1))
    (Zℓ : Finset (Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))))
    {i : Fin (L + 2)} (hi : i.val ≤ ℓ + 1) (hle : i.val ≤ ℓ) :
    extendZ P hℓ2 hℓL Z Zℓ ⟨i, hi⟩ = Z ⟨i, hle⟩ := by
  simp [extendZ, hle]

/-- On the new index `i = ℓ + 1`, the cardinality of `extendZ` equals `Zℓ.card`. -/
theorem extendZ_card_last {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1))
    (Zℓ : Finset (Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))))
    {i : Fin (L + 2)} (hi : i.val ≤ ℓ + 1) (hgt : ¬ i.val ≤ ℓ) :
    (extendZ P hℓ2 hℓL Z Zℓ ⟨i, hi⟩).card = Zℓ.card := by
  unfold extendZ
  simp only [hgt, ↓reduceDIte]
  have hieq : i = ⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩ := Fin.ext (by dsimp only; omega)
  subst hieq
  rfl

/-- Gluing `(lo, (hi', b))` at level `ℓ` equals gluing `((lo, b), hi')` at level `ℓ + 1`. -/
theorem glueAssign_splitHigh {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (lo : LowAssign P ℓ) (hi' : HighAssign P (ℓ + 1))
    (b : Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))) :
    glueAssign P ℓ lo ((splitHighEquiv P hℓ2 hℓL).symm (hi', b)) =
      glueAssign P (ℓ + 1) (extendLow P hℓ2 hℓL lo b) hi' := by
  funext k
  unfold glueAssign extendLow splitHighEquiv
  dsimp only
  by_cases h1 : k.val ≤ ℓ
  · have h2 : k.val ≤ ℓ + 1 := by omega
    simp [h1, h2]
  · by_cases h2 : k.val ≤ ℓ + 1
    · have hnot : ¬ ℓ + 1 < k.val := by omega
      simp [h1, h2, hnot]
    · have hgt : ℓ + 1 < k.val := by omega
      simp [h1, h2, hgt]

/-- Extending `lo ∈ ∏ Z` by `b ∈ Z_ℓ` stays in `∏ (extendZ Z Z_ℓ)`. -/
theorem extendLow_mem_piFinset_extendZ {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ}
    (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1))
    (Zℓ : Finset (Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))))
    {lo : LowAssign P ℓ} {b : Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))}
    (hlo : lo ∈ Fintype.piFinset Z) (hb : b ∈ Zℓ) :
    extendLow P hℓ2 hℓL lo b ∈ Fintype.piFinset (extendZ P hℓ2 hℓL Z Zℓ) := by
  rw [Fintype.mem_piFinset] at hlo ⊢
  intro ⟨i, hi⟩
  unfold extendLow extendZ
  by_cases hle : i.val ≤ ℓ
  · simp only [hle, ↓reduceDIte]; exact hlo ⟨i, hle⟩
  · simp only [hle, ↓reduceDIte]
    have hieq : i = ⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩ := Fin.ext (by dsimp only; omega)
    subst hieq
    exact hb

/-- Restrict a low assignment on `[-1 : ℓ]` to `[-1 : ℓ - 1]`. -/
def restrictLow {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ} (lo : LowAssign P (ℓ + 1)) :
    LowAssign P ℓ :=
  fun ⟨i, hi⟩ ↦ lo ⟨i, by omega⟩

/-- Extract player `ℓ`'s assignment `b ∈ A_ℓ` from a low assignment on `[-1 : ℓ]`. -/
def lowLast {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (lo : LowAssign P (ℓ + 1)) : Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1)) :=
  lo ⟨⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩, by dsimp only; omega⟩

/-- Extending the restriction and last coordinate of `lo` recovers `lo`. -/
theorem extendLow_restrictLow {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (lo : LowAssign P (ℓ + 1)) :
    extendLow P hℓ2 hℓL (restrictLow P lo) (lowLast P hℓ2 hℓL lo) = lo := by
  funext ⟨i, hi⟩
  unfold extendLow restrictLow lowLast
  by_cases hle : i.val ≤ ℓ
  · simp [hle]
  · simp only [hle, ↓reduceDIte]
    have hieq : i = ⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩ := Fin.ext (by dsimp only; omega)
    subst hieq
    rfl

/-- Membership in `∏ (extendZ Z Z_ℓ)` splits into restriction in `∏ Z` and last coordinate
in `Z_ℓ`. -/
theorem mem_piFinset_extendZ_iff {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ}
    (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1))
    (Zℓ : Finset (Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))))
    (lo : LowAssign P (ℓ + 1)) :
    lo ∈ Fintype.piFinset (extendZ P hℓ2 hℓL Z Zℓ) ↔
      restrictLow P lo ∈ Fintype.piFinset Z ∧ lowLast P hℓ2 hℓL lo ∈ Zℓ := by
  constructor
  · intro hmem
    rw [Fintype.mem_piFinset] at hmem
    refine ⟨Fintype.mem_piFinset.mpr fun ⟨i, hi⟩ ↦ ?_, ?_⟩
    · have h1 := hmem ⟨i, by omega⟩
      unfold extendZ at h1
      simp only [hi, ↓reduceDIte] at h1
      exact h1
    · have h1 := hmem ⟨⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩, by dsimp only; omega⟩
      unfold extendZ at h1
      have hnot : ¬ (ℓ - 1) + 2 ≤ ℓ := by omega
      simp only [hnot, ↓reduceDIte] at h1
      exact h1
  · rintro ⟨hlo, hb⟩
    rw [← extendLow_restrictLow P hℓ2 hℓL lo]
    exact extendLow_mem_piFinset_extendZ P hℓ2 hℓL Z Zℓ hlo hb

/-- **Definition 4.2** (Indistinguishable decomposition, `main.tex:626-641`):
`(R_{≥ ℓ}, Z_{< ℓ})` is an indistinguishable decomposition for `proto` at level `ℓ ∈ [2 : L]`
when `Z_{-1} = A_{-1}` and for every `lo ∈ Z_{< ℓ}` and `α, β ∈ R_{≥ ℓ}`, all transcripts from
players `j ∈ [ℓ : L]` to players `i ∈ [-1 : ℓ - 1]` during the first `ℓ` epochs agree on
`(lo, α)` and `(lo, β)`. -/
def IsIndistinguishableDecomp {L B : ℕ} {P : SeqCompParams L}
    (proto : AutoregressiveProtocol (L + 2) L B P.tokenCount P.PlayerInput (Fin (P.N (L - 1))))
    (ℓ : ℕ) (R : Finset (HighAssign P ℓ))
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1)) : Prop :=
  Z ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le ℓ⟩ = Finset.univ ∧
  ∀ lo ∈ Fintype.piFinset Z, ∀ α ∈ R, ∀ β ∈ R,
    ∀ (j : Fin (L + 2)), ℓ < j.val → ∀ (i : Fin (L + 2)), i.val ≤ ℓ → ∀ (hij : i < j),
      ∀ (ℓ' : Fin L), ℓ'.val < ℓ →
        proto.transcript (glueAssign P ℓ lo α) ℓ' i j hij =
          proto.transcript (glueAssign P ℓ lo β) ℓ' i j hij

/-- An indistinguishable decomposition always has full query set `Z_{-1} = Finset.univ`. -/
theorem IsIndistinguishableDecomp.z_zero {L B : ℕ} {P : SeqCompParams L}
    {proto : AutoregressiveProtocol (L + 2) L B P.tokenCount P.PlayerInput (Fin (P.N (L - 1)))}
    {ℓ : ℕ} {R : Finset (HighAssign P ℓ)}
    {Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1)}
    (hid : IsIndistinguishableDecomp proto ℓ R Z) :
    Z ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le ℓ⟩ = Finset.univ :=
  hid.1

/-- Characterization of `IsIndistinguishableDecomp`. -/
theorem isIndistinguishableDecomp_iff {L B : ℕ} {P : SeqCompParams L}
    {proto : AutoregressiveProtocol (L + 2) L B P.tokenCount P.PlayerInput (Fin (P.N (L - 1)))}
    {ℓ : ℕ} {R : Finset (HighAssign P ℓ)}
    {Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1)} :
    IsIndistinguishableDecomp proto ℓ R Z ↔
      Z ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le ℓ⟩ = Finset.univ ∧
      ∀ lo ∈ Fintype.piFinset Z, ∀ α ∈ R, ∀ β ∈ R,
        ∀ (j : Fin (L + 2)), ℓ < j.val → ∀ (i : Fin (L + 2)), i.val ≤ ℓ → ∀ (hij : i < j),
          ∀ (ℓ' : Fin L), ℓ'.val < ℓ →
            proto.transcript (glueAssign P ℓ lo α) ℓ' i j hij =
              proto.transcript (glueAssign P ℓ lo β) ℓ' i j hij :=
  Iff.rfl

/-- Default high assignment used purely to evaluate `partialComp` (which is independent of
players `≥ ℓ`). -/
private noncomputable def defaultHigh {L : ℕ} (P : SeqCompParams L) (ℓ : ℕ) : HighAssign P ℓ :=
  fun j ↦ Classical.arbitrary (P.PlayerInput j.1)

/-- The set `ℐ_{ℓ-1}(Z_{< ℓ})` of all partial composition values `i_{ℓ-1}(lo)` attained as
`lo` ranges over `Z_{< ℓ}` (`main.tex:649`). -/
noncomputable def partialCompImage {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ)
    (hℓL : ℓ ≤ L)
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1)) :
    Finset (Fin (P.N (ℓ - 2))) :=
  (Fintype.piFinset Z).image fun lo ↦
    P.partialComp (glueAssign P ℓ lo (defaultHigh P ℓ)) (ℓ - 1) (by omega)

/-- Membership in `partialCompImage`: `v ∈ ℐ_{ℓ-1}(Z)` iff `v = i_{ℓ-1}(lo, hi)` for some
`lo ∈ ∏ Z` and any `hi : HighAssign P ℓ`. -/
theorem mem_partialCompImage_of_mem {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ)
    (hℓL : ℓ ≤ L)
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1))
    {lo : LowAssign P ℓ} (hlo : lo ∈ Fintype.piFinset Z) (hi : HighAssign P ℓ) :
    P.partialComp (glueAssign P ℓ lo hi) (ℓ - 1) (by omega) ∈ partialCompImage P hℓ2 hℓL Z := by
  rw [partialCompImage, Finset.mem_image]
  refine ⟨lo, hlo, P.partialComp_eq_of_agree _ _ (ℓ - 1) (by omega)
    (fun j _ hj ↦ ?_) (fun r _ ↦ ?_)⟩
  · rw [glueAssign_of_le P ℓ lo _ (by omega), glueAssign_of_le P ℓ lo _ (by omega)]
  · rw [SeqCompParams.getQuery_eq, SeqCompParams.getQuery_eq,
        glueAssign_of_le P ℓ lo _ (Nat.zero_le ℓ), glueAssign_of_le P ℓ lo _ (Nat.zero_le ℓ)]

/-- Clean step equation for `partialComp` at any index `ℓ ≥ 2` using `Fin.cast`. -/
private theorem partialComp_of_ge_two {L : ℕ} (P : SeqCompParams L) (x : P.FullInput)
    {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ ≤ L) :
    P.partialComp x ℓ hℓL =
      P.getFn x (ℓ - 1) (by omega)
        (Fin.cast (congrArg P.N (by omega))
          (P.pairIdx (ℓ - 2) (by omega)
            (P.partialComp x (ℓ - 1) (by omega), P.getQuery x ⟨ℓ - 2, by omega⟩))) := by
  cases ℓ with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ k =>
      simp only [Fin.cast_refl]
      exact P.partialComp_succ_succ x k hℓL

/-- `partialComp` at depth `ℓ - 1` depends only on the low assignment `lo`. -/
theorem partialComp_glueAssign_indep {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ L)
    (lo : LowAssign P ℓ) (hi₁ hi₂ : HighAssign P ℓ) :
    P.partialComp (glueAssign P ℓ lo hi₁) (ℓ - 1) (by omega) =
      P.partialComp (glueAssign P ℓ lo hi₂) (ℓ - 1) (by omega) := by
  refine P.partialComp_eq_of_agree _ _ (ℓ - 1) (by omega) (fun j _ hj ↦ ?_) (fun r _ ↦ ?_)
  · rw [glueAssign_of_le P ℓ lo hi₁ (by omega), glueAssign_of_le P ℓ lo hi₂ (by omega)]
  · rw [SeqCompParams.getQuery_eq, SeqCompParams.getQuery_eq,
        glueAssign_of_le P ℓ lo hi₁ (Nat.zero_le ℓ), glueAssign_of_le P ℓ lo hi₂ (Nat.zero_le ℓ)]

/-- Recursive characterization of `partialCompImage`:
`ℐ_ℓ(Z_{< ℓ} × Z_ℓ) = ⋃_{b ∈ Z_ℓ} I(b)` (`main.tex:1184`). -/
theorem partialCompImage_extendZ {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ}
    (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1))
    (hZ0 : Z ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le ℓ⟩ = Finset.univ)
    (Zℓ : Finset (Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1)))) :
    partialCompImage P (ℓ := ℓ + 1) (by omega) (by omega) (extendZ P hℓ2 hℓL Z Zℓ) =
      Zℓ.biUnion fun b ↦ fnImage P hℓ2 hℓL (partialCompImage P hℓ2 (le_of_lt hℓL) Z) b := by
  classical
  ext v
  simp only [partialCompImage, Finset.mem_image, Finset.mem_biUnion, fnImage_eq, Finset.mem_product,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨lo', hlo', rfl⟩
    rw [mem_piFinset_extendZ_iff] at hlo'
    refine ⟨lowLast P hℓ2 hℓL lo', hlo'.2,
      (P.partialComp (glueAssign P ℓ (restrictLow P lo') (defaultHigh P ℓ)) (ℓ - 1) (by omega),
        P.getQuery (glueAssign P (ℓ + 1) lo' (defaultHigh P (ℓ + 1))) ⟨ℓ - 2, by omega⟩),
      ⟨restrictLow P lo', hlo'.1, rfl⟩, ?_⟩
    have hfn_eq : P.getFn (glueAssign P (ℓ + 1) lo' (defaultHigh P (ℓ + 1))) (ℓ - 1) (by omega) =
        lowLast P hℓ2 hℓL lo' := by
      rw [SeqCompParams.getFn_eq]
      unfold lowLast
      rw [glueAssign_of_le P (ℓ + 1) lo' (defaultHigh P (ℓ + 1)) (by dsimp only; omega)]
    have hprev_eq :
        P.partialComp (glueAssign P (ℓ + 1) lo' (defaultHigh P (ℓ + 1))) (ℓ - 1) (by omega) =
          P.partialComp (glueAssign P ℓ (restrictLow P lo') (defaultHigh P ℓ))
            (ℓ - 1) (by omega) := by
      refine P.partialComp_eq_of_agree _ _ (ℓ - 1) (by omega) (fun j _ hj ↦ ?_) (fun r _ ↦ ?_)
      · rw [glueAssign_of_le P (ℓ + 1) lo' _ (by omega),
            glueAssign_of_le P ℓ (restrictLow P lo') _ (by omega)]
        rfl
      · rw [SeqCompParams.getQuery_eq, SeqCompParams.getQuery_eq,
            glueAssign_of_le P (ℓ + 1) lo' _ (Nat.zero_le _),
            glueAssign_of_le P ℓ (restrictLow P lo') _ (Nat.zero_le _)]
        rfl
    have hstep := partialComp_of_ge_two P (glueAssign P (ℓ + 1) lo' (defaultHigh P (ℓ + 1)))
      hℓ2 (le_of_lt hℓL)
    rw [hfn_eq, hprev_eq] at hstep
    exact hstep.symm
  · rintro ⟨b, hbZ, ⟨ip, wStep⟩, ⟨lo, hlo, rfl⟩, rfl⟩
    let w₀ : (r : Fin (L - 1)) → Fin (P.nStep r) :=
      lo ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le ℓ⟩
    let w' : (r : Fin (L - 1)) → Fin (P.nStep r) :=
      Function.update w₀ ⟨ℓ - 2, by clear * - hℓ2 hℓL; omega⟩ wStep
    let loMod : LowAssign P ℓ := fun i ↦
      if hi0 : i.1.val = 0 then
        have h0eq : (⟨0, Nat.zero_lt_succ _⟩ : Fin (L + 2)) = i.1 := Fin.ext hi0.symm
        cast (congrArg P.PlayerInput h0eq) (w' : P.PlayerInput ⟨0, Nat.zero_lt_succ _⟩)
      else lo i
    have hloMod_mem : loMod ∈ Fintype.piFinset Z := by
      rw [Fintype.mem_piFinset] at hlo ⊢
      intro ⟨i, hi⟩
      dsimp only [loMod]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte]
        have h0eq : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
        subst h0eq
        rw [hZ0]; exact Finset.mem_univ _
      · simp only [hi0, ↓reduceDIte]; exact hlo ⟨i, hi⟩
    let lo' : LowAssign P (ℓ + 1) := extendLow P hℓ2 hℓL loMod b
    refine ⟨lo', extendLow_mem_piFinset_extendZ P hℓ2 hℓL Z Zℓ hloMod_mem hbZ, ?_⟩
    have hprev :
        P.partialComp (glueAssign P (ℓ + 1) lo' (defaultHigh P (ℓ + 1))) (ℓ - 1) (by omega) =
        P.partialComp (glueAssign P ℓ lo (defaultHigh P ℓ)) (ℓ - 1) (by omega) := by
      refine P.partialComp_eq_of_agree _ _ (ℓ - 1) (by omega) (fun j hj1 hj2 ↦ ?_) (fun r hr ↦ ?_)
      · rw [glueAssign_of_le P (ℓ + 1) lo' _ (by omega), glueAssign_of_le P ℓ lo _ (by omega)]
        unfold lo' extendLow
        have hjle : j.val ≤ ℓ := by omega
        simp only [hjle, ↓reduceDIte]
        dsimp only [loMod]
        have hjne : j.val ≠ 0 := by omega
        simp [hjne]
      · rw [SeqCompParams.getQuery_eq, SeqCompParams.getQuery_eq,
            glueAssign_of_le P (ℓ + 1) lo' _ (Nat.zero_le _),
            glueAssign_of_le P ℓ lo _ (Nat.zero_le _)]
        have hne : r ≠ ⟨ℓ - 2, by clear * - hℓ2 hℓL; omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        change w' r = w₀ r
        dsimp only [w']
        exact Function.update_of_ne hne wStep w₀
    have hw_eq : P.getQuery (glueAssign P (ℓ + 1) lo' (defaultHigh P (ℓ + 1))) ⟨ℓ - 2, by omega⟩ =
        wStep := by
      rw [SeqCompParams.getQuery_eq, glueAssign_of_le P (ℓ + 1) lo' _ (Nat.zero_le _)]
      change w' ⟨ℓ - 2, by clear * - hℓ2 hℓL; omega⟩ = wStep
      dsimp only [w']
      exact Function.update_self ⟨ℓ - 2, by clear * - hℓ2 hℓL; omega⟩ wStep w₀
    have hfn_eq :
        P.getFn (glueAssign P (ℓ + 1) lo' (defaultHigh P (ℓ + 1))) (ℓ - 1) (by omega) = b := by
      rw [SeqCompParams.getFn_eq, glueAssign_of_le P (ℓ + 1) lo' _ (by dsimp only; omega)]
      unfold lo' extendLow
      have hnot : ¬ (ℓ - 1) + 2 ≤ ℓ := by omega
      simp only [hnot, ↓reduceDIte]
      exact cast_eq _ b
    have hstep := partialComp_of_ge_two P (glueAssign P (ℓ + 1) lo' (defaultHigh P (ℓ + 1)))
      hℓ2 (le_of_lt hℓL)
    rw [hfn_eq, hprev, hw_eq] at hstep
    exact hstep

/-- Upper bound `|ℐ_{ℓ-1}(Z_{< ℓ})| ≤ (x_0 ⋯ x_{ℓ-1}) * (n_1 ⋯ n_{ℓ-2})` (`main.tex:1399`). -/
theorem card_partialCompImage_le {L B ℓ : ℕ} (hL : 2 ≤ L) (hB : 1 ≤ B) (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ ≤ L)
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) →
      Finset ((SeqCompParams.canonical L B (by omega) hB).PlayerInput i.1))
    (hZcard : ∀ i : {i : Fin (L + 2) // i.val ≤ ℓ}, 1 ≤ i.1.val →
      (Z i).card = paramX L B (i.1.val - 1)) :
    (partialCompImage (SeqCompParams.canonical L B (by omega) hB) hℓ2 hℓL Z).card ≤
      (∏ j ∈ Finset.range ℓ, paramX L B j) *
        (∏ j ∈ Finset.Icc 1 (ℓ - 2), paramNStep L B j) := by
  classical
  let P := SeqCompParams.canonical L B (by omega) hB
  let WPref := ∀ r : Fin (ℓ - 2), Fin (P.nStep ⟨r.val, by omega⟩)
  let zIdx (j : Fin ℓ) : {i : Fin (L + 2) // i.val ≤ ℓ} :=
    ⟨⟨j.val + 1, by omega⟩, Nat.succ_le_of_lt j.isLt⟩
  let ZVals := ∀ j : Fin ℓ, {v : P.PlayerInput (zIdx j).1 // v ∈ Z (zIdx j)}
  let mkFull : WPref × ZVals → P.FullInput := fun ⟨wp, zv⟩ k ↦
    if hk0 : k.val = 0 then
      have hk_eq : (⟨0, Nat.zero_lt_succ _⟩ : Fin (L + 2)) = k := Fin.ext hk0.symm
      cast (congrArg P.PlayerInput hk_eq) (fun r : Fin (L - 1) ↦
        if hr : r.val < ℓ - 2 then wp ⟨r.val, hr⟩ else ⟨0, P.hnStep r⟩)
    else if hkℓ : k.val ≤ ℓ then
      have hk_eq : (zIdx ⟨k.val - 1, by omega⟩).1 = k := Fin.ext (by dsimp only [zIdx]; omega)
      cast (congrArg P.PlayerInput hk_eq) (zv ⟨k.val - 1, by omega⟩).1
    else
      Classical.arbitrary (P.PlayerInput k)
  let evalMap : WPref × ZVals → Fin (P.N (ℓ - 2)) := fun p ↦
    P.partialComp (mkFull p) (ℓ - 1) (by omega)
  have hsub : partialCompImage P hℓ2 hℓL Z ⊆ Finset.univ.image evalMap := by
    intro v hv
    rw [partialCompImage, Finset.mem_image] at hv
    obtain ⟨lo, hlo, rfl⟩ := hv
    rw [Fintype.mem_piFinset] at hlo
    rw [Finset.mem_image]
    let wp : WPref := fun r ↦ lo ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le ℓ⟩ ⟨r.val, by omega⟩
    let zv : ZVals := fun j ↦ ⟨lo (zIdx j), hlo (zIdx j)⟩
    refine ⟨(wp, zv), Finset.mem_univ _, ?_⟩
    refine P.partialComp_eq_of_agree _ _ (ℓ - 1) (by omega) (fun j hj1 hj2 ↦ ?_) (fun r hr ↦ ?_)
    · rw [glueAssign_of_le P ℓ lo _ (by omega)]
      dsimp only [mkFull]
      have hne0 : j.val ≠ 0 := by omega
      have hleℓ : j.val ≤ ℓ := by omega
      simp only [hne0, ↓reduceDIte, hleℓ]
      have hcast_eq : ∀ {i₁ i₂ : Fin (L + 2)} (h₁ : i₁.val ≤ ℓ) (h₂ : i₂.val ≤ ℓ) (h : i₁ = i₂),
          cast (congrArg P.PlayerInput h) (lo ⟨i₁, h₁⟩) = lo ⟨i₂, h₂⟩ := by
        rintro i₁ _ h₁ h₂ rfl; rfl
      exact hcast_eq (zIdx ⟨j.val - 1, by omega⟩).2 hleℓ
        (Fin.ext (by dsimp only [zIdx]; omega))
    · rw [SeqCompParams.getQuery_eq, SeqCompParams.getQuery_eq,
          glueAssign_of_le P ℓ lo _ (Nat.zero_le ℓ)]
      have hr' : r.val < ℓ - 2 := by omega
      simp only [mkFull, ↓reduceDIte]
      change (if hr : r.val < ℓ - 2 then wp ⟨r.val, hr⟩ else ⟨0, P.hnStep r⟩) =
        (lo ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le ℓ⟩ : P.Query) r
      simp [wp, hr']
  have hle := le_trans (Finset.card_le_card hsub) Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_prod] at hle
  have hWcard : Fintype.card WPref = ∏ j ∈ Finset.Icc 1 (ℓ - 2), paramNStep L B j := by
    simp only [WPref, Fintype.card_pi, Fintype.card_fin]
    refine Finset.prod_bij (fun r _ ↦ r.val + 1) ?_ ?_ ?_ ?_
    · intro r _; rw [Finset.mem_Icc]; omega
    · intro r₁ _ r₂ _ h; exact Fin.ext (by omega)
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro r _; rfl
  have hZcard_prod : Fintype.card ZVals = ∏ j ∈ Finset.range ℓ, paramX L B j := by
    simp only [ZVals, Fintype.card_pi, Fintype.card_coe]
    refine Finset.prod_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr j.isLt
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro j hj; exact ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩
    · intro j _
      have := hZcard ⟨⟨j.val + 1, by omega⟩, by dsimp only; omega⟩ (by dsimp only; omega)
      simpa using this
  rw [hWcard, hZcard_prod, mul_comm] at hle
  exact hle

/-! ## General Pigeonhole / Fiber-Averaging Helper -/

/-- Pigeonhole averaging: for any map `f : α → β` into a nonempty finite type `β`, some fiber
`{a ∈ S | f a = b}` satisfies `S.card ≤ fiber.card * Fintype.card β`. -/
theorem exists_fiber_card_ge {α β : Type*} [Fintype β] [DecidableEq β]
    (S : Finset α) (f : α → β) (hβ : 0 < Fintype.card β) :
    ∃ b : β, S.card ≤ (S.filter fun a ↦ f a = b).card * Fintype.card β := by
  classical
  have hne : (Finset.univ : Finset β).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hβ)
  have hsum : ∑ b : β, (S.filter fun a ↦ f a = b).card = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp
    · intro b₁ _ b₂ _ hne'
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha₁ ha₂
      exact hne' ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  by_contra hno
  push Not at hno
  have hlt : ∑ b : β, (S.filter fun a ↦ f a = b).card * Fintype.card β <
      ∑ _b : β, S.card := Finset.sum_lt_sum_of_nonempty hne fun b _ ↦ hno b
  rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hlt
  exact lt_irrefl _ hlt

/-! ## Lemma 4.3 (`lemma:id-suffices`) -/

/-- **Lemma 4.3** (`lemma:id-suffices`): If an `L`-epoch, `B`-bit autoregressive communication
protocol `proto` (`L ≥ 2, B ≥ 1`) admits an indistinguishable decomposition `(R_{≥ L}, Z_{< L})`
with `|A_L| ≤ |R_{≥ L}| * Δ_L` and `Θ_{L-1} ≤ |ℐ_{L-1}(Z_{< L})|`, then `proto` does not solve
`L-FuncComp`. -/
theorem lemma_id_suffices {L B : ℕ} (hL : 2 ≤ L) (hB : 1 ≤ B)
    (proto : AutoregressiveProtocol (L + 2) L B
      (SeqCompParams.canonical L B (by omega) hB).tokenCount
      (SeqCompParams.canonical L B (by omega) hB).PlayerInput
      (Fin ((SeqCompParams.canonical L B (by omega) hB).N (L - 1))))
    (R : Finset (HighAssign (SeqCompParams.canonical L B (by omega) hB) L))
    (Z : (i : {i : Fin (L + 2) // i.val ≤ L}) →
      Finset ((SeqCompParams.canonical L B (by omega) hB).PlayerInput i.1))
    (hid : IsIndistinguishableDecomp proto L R Z)
    (hR : Fintype.card (HighAssign (SeqCompParams.canonical L B (by omega) hB) L) ≤
      R.card * paramDelta L B L)
    (hI : paramTheta L B (L - 1) ≤
      (partialCompImage (SeqCompParams.canonical L B (by omega) hB) hL le_rfl Z).card) :
    ¬ proto.Solves (SeqCompParams.canonical L B (by omega) hB).seqComp := by
  classical
  intro hsolves
  rw [AutoregressiveProtocol.solves_iff] at hsolves
  let P := SeqCompParams.canonical L B (by omega) hB
  let N := P.N (L - 1)
  have hN_eq : N = paramN L B (L - 1) := SeqCompParams.canonical_N (by omega) hB le_rfl
  let I := partialCompImage P hL le_rfl Z
  let pairToN : Fin (P.N (L - 2)) × Fin (P.nStep ⟨L - 2, by omega⟩) → Fin N :=
    fun p ↦ Fin.cast (congrArg P.N (by omega)) (P.pairIdx (L - 2) (by omega) p)
  have hpair_inj : Function.Injective pairToN := by
    intro p₁ p₂ h
    have h' : P.pairIdx (L - 2) (by omega) p₁ = P.pairIdx (L - 2) (by omega) p₂ :=
      Fin.ext (by simpa [pairToN, Fin.ext_iff] using h)
    exact (P.pairIdx (L - 2) (by omega)).injective h'
  set Ipair : Finset (Fin N) :=
    (I ×ˢ (Finset.univ : Finset (Fin (P.nStep ⟨L - 2, by omega⟩)))).image pairToN
  have hIpair_card : Ipair.card = paramNStep L B (L - 1) * I.card := by
    rw [Finset.card_image_of_injective _ hpair_inj,
      Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    dsimp only [P]
    rw [SeqCompParams.canonical_nStep]
    congr 2; dsimp only; omega
  have hagree : ∀ α ∈ R, ∀ β ∈ R, ∀ u ∈ Ipair,
      highAssignLEquiv P (by omega) α u = highAssignLEquiv P (by omega) β u := by
    intro α hα β hβ u hu
    rw [Finset.mem_image] at hu
    obtain ⟨⟨ip, wLast⟩, hpair, rfl⟩ := hu
    obtain ⟨hip, _⟩ := Finset.mem_product.mp hpair
    simp only [I, partialCompImage, Finset.mem_image] at hip
    obtain ⟨lo, hlo, rfl⟩ := hip
    let w₀ : (r : Fin (L - 1)) → Fin (P.nStep r) :=
      lo ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le L⟩
    let w' : (r : Fin (L - 1)) → Fin (P.nStep r) :=
      Function.update w₀ ⟨L - 2, by clear * - hL; omega⟩ wLast
    let loMod : LowAssign P L := fun i ↦
      if hi0 : i.1.val = 0 then
        have h0eq : (⟨0, Nat.zero_lt_succ _⟩ : Fin (L + 2)) = i.1 := Fin.ext hi0.symm
        cast (congrArg P.PlayerInput h0eq) (w' : P.PlayerInput ⟨0, Nat.zero_lt_succ _⟩)
      else lo i
    have hloMod_mem : loMod ∈ Fintype.piFinset Z := by
      rw [Fintype.mem_piFinset] at hlo ⊢
      intro ⟨i, hi⟩
      dsimp only [loMod]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte]
        have h0eq : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
        subst h0eq
        rw [hid.1]; exact Finset.mem_univ _
      · simp only [hi0, ↓reduceDIte]; exact hlo ⟨i, hi⟩
    have hst : proto.state (glueAssign P L loMod α) L le_rfl 0 =
        proto.state (glueAssign P L loMod β) L le_rfl 0 := by
      refine proto.state_eq_of_transcript_eq (L + 1) L le_rfl 0
        (fun r _ hrc ↦ ?_) (fun ℓ' _ r j hrj _ hrc hjc ↦ ?_) 0 le_rfl (by simp)
      · rw [glueAssign_of_le P L loMod α (by omega), glueAssign_of_le P L loMod β (by omega)]
      · exact hid.2 loMod hloMod_mem α hα β hβ j (by omega) r (by omega) hrj ℓ' ℓ'.isLt
    have heval : P.seqComp (glueAssign P L loMod α) = P.seqComp (glueAssign P L loMod β) := by
      rw [← hsolves, ← hsolves, AutoregressiveProtocol.eval_eq, AutoregressiveProtocol.eval_eq, hst]
    have hcomp : ∀ hi : HighAssign P L,
        P.seqComp (glueAssign P L loMod hi) =
          highAssignLEquiv P (by omega) hi
            (pairToN (P.partialComp (glueAssign P L lo (defaultHigh P L)) (L - 1) (by omega),
              wLast)) := by
      intro hi
      rw [SeqCompParams.seqComp_eq_partialComp]
      have hprev : P.partialComp (glueAssign P L loMod hi) (L - 1) (by omega) =
          P.partialComp (glueAssign P L lo (defaultHigh P L)) (L - 1) (by omega) := by
        refine P.partialComp_eq_of_agree _ _ (L - 1) (by omega)
          (fun j hj1 hj2 ↦ ?_) (fun r hr ↦ ?_)
        · rw [glueAssign_of_le P L loMod hi (by omega), glueAssign_of_le P L lo _ (by omega)]
          dsimp only [loMod]
          have hne0 : j.val ≠ 0 := by omega
          simp [hne0]
        · rw [SeqCompParams.getQuery_eq, SeqCompParams.getQuery_eq,
              glueAssign_of_le P L loMod hi (Nat.zero_le L),
              glueAssign_of_le P L lo _ (Nat.zero_le L)]
          have hne : r ≠ ⟨L - 2, by clear * - hL; omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          change w' r = w₀ r
          dsimp only [w']
          exact Function.update_of_ne hne wLast w₀
      have hw : P.getQuery (glueAssign P L loMod hi) ⟨L - 2, by omega⟩ = wLast := by
        rw [SeqCompParams.getQuery_eq, glueAssign_of_le P L loMod hi (Nat.zero_le L)]
        change w' ⟨L - 2, by clear * - hL; omega⟩ = wLast
        dsimp only [w']
        exact Function.update_self ⟨L - 2, by clear * - hL; omega⟩ wLast w₀
      have hfn : P.getFn (glueAssign P L loMod hi) (L - 1) (by omega) =
          highAssignLEquiv P (by omega) hi := by
        rw [SeqCompParams.getFn_eq, glueAssign_of_gt P L loMod hi (by dsimp only; omega)]
        rfl
      have hstep := partialComp_of_ge_two P (glueAssign P L loMod hi) hL le_rfl
      rw [hfn, hprev, hw] at hstep
      exact hstep
    rw [hcomp α, hcomp β] at heval
    exact heval
  have hR_le : R.card ≤ N ^ (N - Ipair.card) := by
    let proj : HighAssign P L → ({u : Fin N // u ∉ Ipair} → Fin N) :=
      fun α u ↦ highAssignLEquiv P (by omega) α u.1
    have hinj : Set.InjOn proj (R : Set (HighAssign P L)) := by
      intro α hα β hβ hpeq
      apply (highAssignLEquiv P (by omega)).injective
      funext u
      by_cases hu : u ∈ Ipair
      · exact hagree α hα β hβ u hu
      · exact congrFun hpeq ⟨u, hu⟩
    have hle := Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_fin] at hle
    exact hle
  have hcard_eq : Fintype.card (HighAssign P L) = N ^ N := by
    rw [Fintype.card_congr (highAssignLEquiv P (by omega)), Fintype.card_fun, Fintype.card_fin]
  have hΔ_lt : paramDelta L B L < 2 ^ Ipair.card := by
    rw [paramDelta_eq]
    refine Nat.pow_lt_pow_right (by norm_num) ?_
    calc deltaExp L B L
        < paramNStep L B (L - 1) * paramTheta L B (L - 1) := deltaExp_L_lt_nStep_mul_theta hL hB
      _ ≤ paramNStep L B (L - 1) * I.card := Nat.mul_le_mul_left _ hI
      _ = Ipair.card := hIpair_card.symm
  have hN2 : 2 ≤ N := by
    rw [hN_eq, paramN_eq_pow (by omega) le_rfl]
    have hK := paramK_ge_64 (L := L) (B := B) (by omega) hB
    have hle : paramK L B ≤ (paramK L B) ^ (((∑ u ∈ Finset.range L, 8 ^ u) + 1) +
        4 * ∑ u ∈ Finset.Ico (L - (L - 1) - 1) (L - 1), 8 ^ u) :=
      le_trans (by simp) (Nat.pow_le_pow_right (paramK_pos (by omega) hB) (by omega : 1 ≤ _))
    omega
  have hIpair_le_N : Ipair.card ≤ N := by
    calc Ipair.card ≤ (Finset.univ : Finset (Fin N)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = N := by simp
  have hNpos : 0 < N ^ (N - Ipair.card) := pow_pos (by omega) _
  have hcontra : R.card * paramDelta L B L < N ^ N := by
    calc R.card * paramDelta L B L
        ≤ N ^ (N - Ipair.card) * paramDelta L B L := Nat.mul_le_mul_right _ hR_le
      _ < N ^ (N - Ipair.card) * 2 ^ Ipair.card := Nat.mul_lt_mul_of_pos_left hΔ_lt hNpos
      _ ≤ N ^ (N - Ipair.card) * N ^ Ipair.card :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN2 _)
      _ = N ^ N := by rw [← pow_add, Nat.sub_add_cancel hIpair_le_N]
  rw [hcard_eq] at hR
  omega

/-! ## Inductive Step Transcript-Fixing Lemmas (Lemmas 4.8–4.13 & 4.16) -/

/-- **Lemma 4.8** (`lem:step1`): Fixing the transcript to players `[-1 : ℓ - 1]` in the first `ℓ`
epochs is automatically inherited by `S_1 × (Z_{< ℓ} × S_2)` whenever `S_1 × S_2 ⊆ R` and
`(R, Z)` is an indistinguishable decomposition at level `ℓ`. -/
theorem lem_step1 {L B ℓ : ℕ} {P : SeqCompParams L} (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (proto : AutoregressiveProtocol (L + 2) L B P.tokenCount P.PlayerInput (Fin (P.N (L - 1))))
    (R : Finset (HighAssign P ℓ))
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1))
    (hid : IsIndistinguishableDecomp proto ℓ R Z)
    {S₁ : Finset (HighAssign P (ℓ + 1))}
    {S₂ : Finset (Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1)))}
    (hrect : ∀ hi' ∈ S₁, ∀ b ∈ S₂, (splitHighEquiv P hℓ2 hℓL).symm (hi', b) ∈ R)
    {lo' : LowAssign P (ℓ + 1)} (hlo' : lo' ∈ Fintype.piFinset (extendZ P hℓ2 hℓL Z S₂))
    {α β : HighAssign P (ℓ + 1)} (hα : α ∈ S₁) (hβ : β ∈ S₁)
    {j i : Fin (L + 2)} (hj : ℓ + 1 < j.val) (hi : i.val ≤ ℓ) (hij : i < j)
    (ℓ' : Fin L) (hℓ' : ℓ'.val < ℓ) :
    proto.transcript (glueAssign P (ℓ + 1) lo' α) ℓ' i j hij =
      proto.transcript (glueAssign P (ℓ + 1) lo' β) ℓ' i j hij := by
  rw [mem_piFinset_extendZ_iff] at hlo'
  rw [← extendLow_restrictLow P hℓ2 hℓL lo',
      ← glueAssign_splitHigh P hℓ2 hℓL (restrictLow P lo') α (lowLast P hℓ2 hℓL lo'),
      ← glueAssign_splitHigh P hℓ2 hℓL (restrictLow P lo') β (lowLast P hℓ2 hℓL lo')]
  exact hid.2 (restrictLow P lo') hlo'.1 _ (hrect α hα _ hlo'.2) _ (hrect β hβ _ hlo'.2)
    j (by omega) i hi hij ℓ' hℓ'

/-- **Lemma 4.9** (`lem:key-observation`) — independence of epoch-`(ℓ+1)` transcripts from
`z_ℓ ∈ Z_ℓ`: if `(S₁ × S₂) ⊆ R` where `(R, Z)` is an indistinguishable decomposition at level `ℓ`,
then for any `hi' ∈ S₁`, `lo ∈ Z_{< ℓ}`, `j > ℓ`, `i < ℓ`, and any `b₁, b₂ ∈ S₂`, the epoch-`(ℓ+1)`
transcript `Π_{j,i}^{(ℓ+1)}(lo, b, hi')` is identical for `b₁` and `b₂`. -/
theorem lem_key_observation {L B ℓ : ℕ} {P : SeqCompParams L} (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (proto : AutoregressiveProtocol (L + 2) L B P.tokenCount P.PlayerInput (Fin (P.N (L - 1))))
    (R : Finset (HighAssign P ℓ))
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1))
    (hid : IsIndistinguishableDecomp proto ℓ R Z)
    {S₁ : Finset (HighAssign P (ℓ + 1))}
    {S₂ : Finset (Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1)))}
    (hrect : ∀ hi' ∈ S₁, ∀ b ∈ S₂, (splitHighEquiv P hℓ2 hℓL).symm (hi', b) ∈ R)
    {hi' : HighAssign P (ℓ + 1)} (hhi' : hi' ∈ S₁)
    {lo : LowAssign P ℓ} (hlo : lo ∈ Fintype.piFinset Z)
    {b₁ b₂ : Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))} (hb₁ : b₁ ∈ S₂) (hb₂ : b₂ ∈ S₂)
    {j i : Fin (L + 2)} (hj : ℓ + 1 < j.val) (hi : i.val ≤ ℓ) (hij : i < j) :
    proto.transcript (glueAssign P (ℓ + 1) (extendLow P hℓ2 hℓL lo b₁) hi') ⟨ℓ, hℓL⟩ i j hij =
      proto.transcript (glueAssign P (ℓ + 1) (extendLow P hℓ2 hℓL lo b₂) hi') ⟨ℓ, hℓL⟩ i j hij := by
  let x₁ := glueAssign P (ℓ + 1) (extendLow P hℓ2 hℓL lo b₁) hi'
  let x₂ := glueAssign P (ℓ + 1) (extendLow P hℓ2 hℓL lo b₂) hi'
  have hx₁_eq : x₁ = glueAssign P ℓ lo ((splitHighEquiv P hℓ2 hℓL).symm (hi', b₁)) :=
    (glueAssign_splitHigh P hℓ2 hℓL lo hi' b₁).symm
  have hx₂_eq : x₂ = glueAssign P ℓ lo ((splitHighEquiv P hℓ2 hℓL).symm (hi', b₂)) :=
    (glueAssign_splitHigh P hℓ2 hℓL lo hi' b₂).symm
  rw [AutoregressiveProtocol.transcript_eq, AutoregressiveProtocol.transcript_eq]
  have hst_j : proto.state x₁ ℓ (le_of_lt hℓL) j = proto.state x₂ ℓ (le_of_lt hℓL) j := by
    refine proto.state_eq_of_eq_ge ℓ (le_of_lt hℓL) j fun k hk ↦ ?_
    have hkgt : ℓ + 1 < k.val := lt_of_lt_of_le hj (Fin.le_def.mp hk)
    dsimp only [x₁, x₂]
    rw [glueAssign_of_gt P (ℓ + 1) _ hi' hkgt, glueAssign_of_gt P (ℓ + 1) _ hi' hkgt]
  have hst_i : proto.state x₁ ℓ (le_of_lt hℓL) i = proto.state x₂ ℓ (le_of_lt hℓL) i := by
    refine proto.state_eq_of_transcript_eq (ℓ + 1) ℓ (le_of_lt hℓL) i
      (fun r _ hrc ↦ ?_) (fun ℓ' hℓ' r t hrt _ hrc htc ↦ ?_) i le_rfl (by omega)
    · rw [hx₁_eq, hx₂_eq, glueAssign_of_le P ℓ lo _ (by omega),
          glueAssign_of_le P ℓ lo _ (by omega)]
    · rw [hx₁_eq, hx₂_eq]
      exact hid.2 lo hlo _ (hrect hi' hhi' b₁ hb₁) _ (hrect hi' hhi' b₂ hb₂)
        t (by omega) r (by omega) hrt ℓ' hℓ'
  rw [hst_i, hst_j]

/-- Transcript domain for `Φ^{(ℓ+1)}` in Step 2.2 (§4.2.2): for each `j ∈ [ℓ+1 : L]` and
`i ∈ [-1 : ℓ-1]`, assigns a message in `Fin (2 * B * tokenCount i) → Bool` to each tuple of
inputs for players in `[i : ℓ - 1]` (independent of `z_ℓ ∈ Z_ℓ`!). -/
abbrev PhiTable {L B : ℕ} (P : SeqCompParams L) (ℓ : ℕ)
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1)) : Type :=
  (j : {j : Fin (L + 2) // ℓ + 1 < j.val}) →
  (i : {i : Fin (L + 2) // i.val ≤ ℓ}) →
  ((k : {k : Fin (L + 2) // i.1 ≤ k ∧ k.val ≤ ℓ}) → Z ⟨k.1, k.2.2⟩) →
  (Fin (2 * B * P.tokenCount i.1) → Bool)

/-- **Lemma 4.16** (`lem:count1`): The total number of possible `Φ^{(ℓ+1)}` tables is at most
`2 ^ (sqrtK * (x_0 ⋯ x_{ℓ-1}) * (n_1 ⋯ n_{L-1}))`. -/
theorem lem_count1 {L B ℓ : ℕ} (hL : 3 ≤ L) (hB : 1 ≤ B) (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) →
      Finset ((SeqCompParams.canonical L B (by omega) hB).PlayerInput i.1))
    (hZ0 : Z ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le ℓ⟩ = Finset.univ)
    (hZcard : ∀ i : {i : Fin (L + 2) // i.val ≤ ℓ}, 1 ≤ i.1.val →
      (Z i).card = paramX L B (i.1.val - 1)) :
    Fintype.card (PhiTable (B := B) (SeqCompParams.canonical L B (by omega) hB) ℓ Z) ≤
      2 ^ (sqrtK L B * (∏ j ∈ Finset.range ℓ, paramX L B j) *
        (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j)) := by
  classical
  let P := SeqCompParams.canonical L B (by omega) hB
  let Xprod := ∏ j ∈ Finset.range ℓ, paramX L B j
  let Nprod := ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j
  have hcard_eq : Fintype.card (PhiTable (B := B) P ℓ Z) =
      2 ^ (∑ _j : {j : Fin (L + 2) // ℓ + 1 < j.val},
            ∑ i : {i : Fin (L + 2) // i.val ≤ ℓ},
              (∏ k : {k : Fin (L + 2) // i.1 ≤ k ∧ k.val ≤ ℓ}, (Z ⟨k.1, k.2.2⟩).card) *
                (2 * B * P.tokenCount i.1)) := by
    simp only [PhiTable, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_coe]
    have hstep1 : ∀ i : {i : Fin (L + 2) // i.val ≤ ℓ},
        (2 ^ (2 * B * P.tokenCount i.1)) ^
          (∏ k : {k : Fin (L + 2) // i.1 ≤ k ∧ k.val ≤ ℓ}, (Z ⟨k.1, k.2.2⟩).card) =
          2 ^ ((∏ k : {k : Fin (L + 2) // i.1 ≤ k ∧ k.val ≤ ℓ}, (Z ⟨k.1, k.2.2⟩).card) *
            (2 * B * P.tokenCount i.1)) := by
      intro i; rw [← pow_mul, mul_comm]
    simp_rw [hstep1, Finset.prod_pow_eq_pow_sum]
    rw [← pow_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hcard_eq]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have hterm : ∀ i : {i : Fin (L + 2) // i.val ≤ ℓ},
      (∏ k : {k : Fin (L + 2) // i.1 ≤ k ∧ k.val ≤ ℓ}, (Z ⟨k.1, k.2.2⟩).card) * P.tokenCount i.1 ≤
        Xprod * Nprod := by
    intro ⟨i, hi⟩
    have hZ0_card : (Z ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le ℓ⟩).card = Nprod := by
      rw [hZ0, Finset.card_univ]
      change Fintype.card P.Query = Nprod
      rw [P.card_query_eq]
      dsimp only [Nprod]
      refine Finset.prod_bij (fun r _ ↦ r.val + 1) ?_ ?_ ?_ ?_
      · intro r _; rw [Finset.mem_Icc]; omega
      · intro r₁ _ r₂ _ h; exact Fin.ext (by omega)
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro r _; rfl
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
      subst hi_eq
      have htc : P.tokenCount ⟨0, Nat.zero_lt_succ _⟩ = 1 := rfl
      rw [htc, mul_one]
      have hsplit :
          (∏ k : {k : Fin (L + 2) // (⟨0, Nat.zero_lt_succ _⟩ : Fin (L + 2)) ≤ k ∧ k.val ≤ ℓ},
            (Z ⟨k.1, k.2.2⟩).card) = Nprod * Xprod := by
        let k0 : {k : Fin (L + 2) // (⟨0, Nat.zero_lt_succ _⟩ : Fin (L + 2)) ≤ k ∧ k.val ≤ ℓ} :=
          ⟨⟨0, Nat.zero_lt_succ _⟩, le_rfl, Nat.zero_le ℓ⟩
        have hk_pos : ∀ k ∈ Finset.univ.erase k0, 1 ≤ k.1.val := by
          intro k hk
          by_contra h0
          exact (Finset.mem_erase.mp hk).1 (Subtype.ext (Fin.ext (show k.1.val = 0 by omega)))
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
        refine congrArg₂ (· * ·) hZ0_card ?_
        refine Finset.prod_bij (fun k _ ↦ k.1.val - 1) ?_ ?_ ?_ ?_
        · intro k hk
          have hkpos := hk_pos k hk
          exact Finset.mem_range.mpr (by have := k.2.2; omega)
        · intro k₁ hk₁ k₂ hk₂ heq
          have hk₁p := hk_pos k₁ hk₁
          have hk₂p := hk_pos k₂ hk₂
          exact Subtype.ext (Fin.ext (by omega))
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨⟨⟨j + 1, by omega⟩, by simp, by dsimp only; omega⟩, ?_, by simp⟩
          rw [Finset.mem_erase]
          exact ⟨fun h ↦ by
              have := congrArg (fun t ↦ t.1.val) h
              dsimp only [k0] at this; omega,
            Finset.mem_univ _⟩
        · intro k hk
          exact hZcard ⟨k.1, k.2.2⟩ (hk_pos k hk)
      rw [hsplit, mul_comm]
    · by_cases hi1 : i.val = 1
      · have hi_eq : i = ⟨1, by clear * - hL; omega⟩ := Fin.ext hi1
        subst hi_eq
        have htc : P.tokenCount ⟨1, by clear * - hL; omega⟩ = 1 := rfl
        rw [htc, mul_one]
        have hprod :
            (∏ k : {k : Fin (L + 2) // (⟨1, by clear * - hL; omega⟩ : Fin (L + 2)) ≤ k ∧ k.val ≤ ℓ},
              (Z ⟨k.1, k.2.2⟩).card) = Xprod := by
          refine Finset.prod_bij (fun k _ ↦ k.1.val - 1) ?_ ?_ ?_ ?_
          · intro k _
            have hk1 : 1 ≤ k.1.val := Fin.le_def.mp k.2.1
            exact Finset.mem_range.mpr (by have := k.2.2; omega)
          · intro k₁ _ k₂ _ heq
            have hk₁ : 1 ≤ k₁.1.val := Fin.le_def.mp k₁.2.1
            have hk₂ : 1 ≤ k₂.1.val := Fin.le_def.mp k₂.2.1
            exact Subtype.ext (Fin.ext (by omega))
          · intro j hj
            rw [Finset.mem_range] at hj
            exact ⟨⟨⟨j + 1, by omega⟩, by simp [Fin.le_def], by dsimp only; omega⟩,
              Finset.mem_univ _, by simp⟩
          · intro k _
            exact hZcard ⟨k.1, k.2.2⟩ (Fin.le_def.mp k.2.1)
        rw [hprod]
        exact Nat.le_mul_of_pos_right _ (prod_paramNStep_pos (by omega) hB _ _)
      · have hi2 : 2 ≤ i.val := by omega
        have htc : P.tokenCount i = paramN L B (i.val - 2) := by
          have hi_eq : i = ⟨(i.val - 2) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hi_eq]
          change P.N (i.val - 2) = paramN L B (i.val - 2)
          exact SeqCompParams.canonical_N (by omega) hB (by omega)
        rw [htc]
        have hprod : (∏ k : {k : Fin (L + 2) // i ≤ k ∧ k.val ≤ ℓ}, (Z ⟨k.1, k.2.2⟩).card) =
            ∏ j ∈ Finset.Ico (i.val - 1) ℓ, paramX L B j := by
          refine Finset.prod_bij (fun k _ ↦ k.1.val - 1) ?_ ?_ ?_ ?_
          · intro k _
            have hk1 : i.val ≤ k.1.val := Fin.le_def.mp k.2.1
            exact Finset.mem_Ico.mpr ⟨by omega, by have := k.2.2; omega⟩
          · intro k₁ _ k₂ _ heq
            have hk₁ : i.val ≤ k₁.1.val := Fin.le_def.mp k₁.2.1
            have hk₂ : i.val ≤ k₂.1.val := Fin.le_def.mp k₂.2.1
            exact Subtype.ext (Fin.ext (by omega))
          · intro j hj
            rw [Finset.mem_Ico] at hj
            exact ⟨⟨⟨j + 1, by omega⟩, by rw [Fin.le_def]; dsimp only; omega, by dsimp only; omega⟩,
              Finset.mem_univ _, by simp⟩
          · intro k _
            have hk1 : i.val ≤ k.1.val := Fin.le_def.mp k.2.1
            exact hZcard ⟨k.1, k.2.2⟩ (by dsimp only; omega)
        rw [hprod, mul_comm]
        have hsub : i.val - 1 - 1 = i.val - 2 := by omega
        rw [← hsub]
        exact count1_term_le hL hB hℓL (by omega) (by omega)
  have hcard_i : Fintype.card {i : Fin (L + 2) // i.val ≤ ℓ} ≤ L := by
    have hsub : (Finset.univ.filter (fun i : Fin (L + 2) ↦ i.val ≤ ℓ)).card ≤ ℓ + 1 := by
      have hinj : Finset.univ.filter (fun i : Fin (L + 2) ↦ i.val ≤ ℓ) ⊆
          (Finset.range (ℓ + 1)).attach.image fun x ↦
            ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ := by
        intro i hi
        rw [Finset.mem_image]
        have hle := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.val, Finset.mem_range.mpr (by omega)⟩, Finset.mem_univ _, Fin.ext rfl⟩
      exact le_trans (Finset.card_le_card hinj) (le_trans Finset.card_image_le (by simp))
    rw [Fintype.card_subtype]
    omega
  have hcard_j : Fintype.card {j : Fin (L + 2) // ℓ + 1 < j.val} ≤ L := by
    rw [Fintype.card_subtype]
    have hinj : (Finset.univ.filter (fun j : Fin (L + 2) ↦ ℓ + 1 < j.val)) ⊆
        (Finset.Ico (ℓ + 2) (L + 2)).attach.image fun x ↦
          ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩ := by
      intro j hj
      rw [Finset.mem_image]
      have hgt := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val, Finset.mem_Ico.mpr ⟨by omega, j.isLt⟩⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hle1 : (Finset.univ.filter (fun j : Fin (L + 2) ↦ ℓ + 1 < j.val)).card ≤
        (Finset.Ico (ℓ + 2) (L + 2)).attach.card :=
      le_trans (Finset.card_le_card hinj) Finset.card_image_le
    rw [Finset.card_attach, Nat.card_Ico] at hle1
    omega
  calc ∑ _j : {j : Fin (L + 2) // ℓ + 1 < j.val},
        ∑ i : {i : Fin (L + 2) // i.val ≤ ℓ},
          (∏ k : {k : Fin (L + 2) // i.1 ≤ k ∧ k.val ≤ ℓ}, (Z ⟨k.1, k.2.2⟩).card) *
            (2 * B * P.tokenCount i.1)
      ≤ ∑ _j : {j : Fin (L + 2) // ℓ + 1 < j.val},
          ∑ _i : {i : Fin (L + 2) // i.val ≤ ℓ}, (2 * B * (Xprod * Nprod)) := by
        refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        have h := hterm i
        calc (∏ k : {k : Fin (L + 2) // i.1 ≤ k ∧ k.val ≤ ℓ}, (Z ⟨k.1, k.2.2⟩).card) *
              (2 * B * P.tokenCount i.1)
            = 2 * B * ((∏ k : {k : Fin (L + 2) // i.1 ≤ k ∧ k.val ≤ ℓ}, (Z ⟨k.1, k.2.2⟩).card) *
                P.tokenCount i.1) := by ring
          _ ≤ 2 * B * (Xprod * Nprod) := Nat.mul_le_mul_left _ h
    _ = Fintype.card {j : Fin (L + 2) // ℓ + 1 < j.val} *
          (Fintype.card {i : Fin (L + 2) // i.val ≤ ℓ} * (2 * B * (Xprod * Nprod))) := by
        simp [Finset.sum_const, smul_eq_mul]
    _ ≤ L * (L * (2 * B * (Xprod * Nprod))) :=
        Nat.mul_le_mul hcard_j (Nat.mul_le_mul_right _ hcard_i)
    _ = (2 * B * L ^ 2) * (Xprod * Nprod) := by ring
    _ ≤ sqrtK L B * (Xprod * Nprod) :=
        Nat.mul_le_mul_right _ (two_mul_B_mul_L_sq_le_sqrtK (by omega) hB)
    _ = sqrtK L B * Xprod * Nprod := by ring

/-- **Lemma 4.10** (`lem:size1`) and **Lemma 4.11** (`lem:step2`): Given `S₁ × S₂ ⊆ R` from
Lemma 4.7 with `|HighAssign (ℓ+1)| ≤ |S₁| * Δ_ℓ^(2 x_ℓ)` and `|S₂| = x_ℓ`, there exists
`T ⊆ S₁` satisfying `|HighAssign (ℓ+1)| ≤ |T| * 2^(2 * sqrtK * Xprodℓ * Nprod)` such that all
transcripts from players `j > ℓ` to players `i < ℓ` during the first `ℓ + 1` epochs agree on
`T × extendZ Z S₂`. -/
theorem lem_size1_and_step2 {L B ℓ : ℕ} (hL : 3 ≤ L) (hB : 1 ≤ B) (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (proto : AutoregressiveProtocol (L + 2) L B
      (SeqCompParams.canonical L B (by omega) hB).tokenCount
      (SeqCompParams.canonical L B (by omega) hB).PlayerInput
      (Fin ((SeqCompParams.canonical L B (by omega) hB).N (L - 1))))
    (R : Finset (HighAssign (SeqCompParams.canonical L B (by omega) hB) ℓ))
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) →
      Finset ((SeqCompParams.canonical L B (by omega) hB).PlayerInput i.1))
    (hZcard : ∀ i : {i : Fin (L + 2) // i.val ≤ ℓ}, 1 ≤ i.1.val →
      (Z i).card = paramX L B (i.1.val - 1))
    (hid : IsIndistinguishableDecomp proto ℓ R Z)
    (S₁ : Finset (HighAssign (SeqCompParams.canonical L B (by omega) hB) (ℓ + 1)))
    (S₂ : Finset (Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1)) →
      Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1))))
    (hrect : ∀ hi' ∈ S₁, ∀ b ∈ S₂,
      (splitHighEquiv (SeqCompParams.canonical L B (by omega) hB) hℓ2 hℓL).symm (hi', b) ∈ R)
    (hS₁ : Fintype.card (HighAssign (SeqCompParams.canonical L B (by omega) hB) (ℓ + 1)) ≤
      S₁.card * (paramDelta L B ℓ) ^ (2 * paramX L B ℓ))
    (hS₂_ne : S₂.Nonempty) :
    let P := SeqCompParams.canonical L B (by omega) hB
    ∃ T : Finset (HighAssign P (ℓ + 1)),
      T ⊆ S₁ ∧
      Fintype.card (HighAssign P (ℓ + 1)) ≤
        T.card * 2 ^ (2 * sqrtK L B * (∏ j ∈ Finset.range ℓ, paramX L B j) *
          (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j)) ∧
      (∀ lo' ∈ Fintype.piFinset (extendZ P hℓ2 hℓL Z S₂), ∀ α ∈ T, ∀ β ∈ T,
        ∀ (j : Fin (L + 2)), ℓ + 1 < j.val → ∀ (i : Fin (L + 2)), i.val ≤ ℓ → ∀ (hij : i < j),
          ∀ (ℓ' : Fin L), ℓ'.val < ℓ + 1 →
            proto.transcript (glueAssign P (ℓ + 1) lo' α) ℓ' i j hij =
              proto.transcript (glueAssign P (ℓ + 1) lo' β) ℓ' i j hij) := by
  classical
  dsimp only
  let P := SeqCompParams.canonical L B (by omega) hB
  let Xprodℓ := ∏ j ∈ Finset.range ℓ, paramX L B j
  let Nprod := ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j
  obtain ⟨b₀, hb₀⟩ := hS₂_ne
  have hZ_ne : ∀ i : {i : Fin (L + 2) // i.val ≤ ℓ}, (Z i).Nonempty := by
    intro ⟨i, hi⟩
    by_cases h0 : i.val = 0
    · have hi_eq : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
      subst hi_eq
      rw [hid.1]; exact Finset.univ_nonempty
    · refine Finset.card_pos.mp ?_
      rw [hZcard ⟨i, hi⟩ (by dsimp only; omega)]
      exact paramX_pos (by omega) hB _
  let phiOf (hi' : HighAssign P (ℓ + 1)) : PhiTable (B := B) P ℓ Z :=
    fun j i slice ↦
      let lo : LowAssign P ℓ := fun k ↦
        if hk : i.1 ≤ k.1 then (slice ⟨k.1, hk, k.2⟩).1
        else (hZ_ne k).choose
      proto.transcript (glueAssign P (ℓ + 1) (extendLow P hℓ2 hℓL lo b₀) hi')
        ⟨ℓ, hℓL⟩ i.1 j.1 (by rw [Fin.lt_def]; have := i.2; have := j.2; omega)
  have hphi_pos : 0 < Fintype.card (PhiTable (B := B) P ℓ Z) := by
    simp only [PhiTable, Fintype.card_pi, Fintype.card_bool]
    positivity
  obtain ⟨φTilde, hφTilde⟩ := exists_fiber_card_ge S₁ phiOf hphi_pos
  set T : Finset (HighAssign P (ℓ + 1)) := S₁.filter fun hi' ↦ phiOf hi' = φTilde
  have hcount1 := lem_count1 hL hB hℓ2 hℓL Z hid.1 hZcard
  have hT_size : Fintype.card (HighAssign P (ℓ + 1)) ≤
      T.card * 2 ^ (2 * sqrtK L B * Xprodℓ * Nprod) := by
    have hΔpow : (paramDelta L B ℓ) ^ (2 * paramX L B ℓ) ≤ 2 ^ (sqrtK L B * Xprodℓ * Nprod) := by
      rw [paramDelta_eq, ← pow_mul, mul_comm (deltaExp L B ℓ)]
      exact Nat.pow_le_pow_right (by norm_num) (two_x_mul_deltaExp_le hL hB hℓ2 hℓL)
    calc Fintype.card (HighAssign P (ℓ + 1))
        ≤ S₁.card * (paramDelta L B ℓ) ^ (2 * paramX L B ℓ) := hS₁
      _ ≤ (T.card * Fintype.card (PhiTable (B := B) P ℓ Z)) *
            (paramDelta L B ℓ) ^ (2 * paramX L B ℓ) := Nat.mul_le_mul_right _ hφTilde
      _ ≤ (T.card * 2 ^ (sqrtK L B * Xprodℓ * Nprod)) * 2 ^ (sqrtK L B * Xprodℓ * Nprod) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hcount1) hΔpow
      _ = T.card * 2 ^ (2 * sqrtK L B * Xprodℓ * Nprod) := by
          rw [mul_assoc, ← pow_add]; congr 2; ring
  refine ⟨T, Finset.filter_subset _ _, hT_size, ?_⟩
  intro lo' hlo' α hα β hβ j hj i hi hij ℓ' hℓ'
  have hαS₁ : α ∈ S₁ := (Finset.mem_filter.mp hα).1
  have hβS₁ : β ∈ S₁ := (Finset.mem_filter.mp hβ).1
  by_cases hℓ'_lt : ℓ'.val < ℓ
  · exact lem_step1 hℓ2 hℓL proto R Z hid hrect hlo' hαS₁ hβS₁ hj hi hij ℓ' hℓ'_lt
  · have hℓ'_eq : ℓ' = ⟨ℓ, hℓL⟩ := Fin.ext (by dsimp only; omega)
    subst hℓ'_eq
    rw [mem_piFinset_extendZ_iff] at hlo'
    set lo := restrictLow P lo'
    set b := lowLast P hℓ2 hℓL lo'
    have hlo_eq : lo' = extendLow P hℓ2 hℓL lo b := (extendLow_restrictLow P hℓ2 hℓL lo').symm
    rw [hlo_eq]
    rw [lem_key_observation hℓ2 hℓL proto R Z hid hrect hαS₁ hlo'.1 hlo'.2 hb₀ hj hi hij,
        lem_key_observation hℓ2 hℓL proto R Z hid hrect hβS₁ hlo'.1 hlo'.2 hb₀ hj hi hij]
    let slice_lo : (k : {k : Fin (L + 2) // i ≤ k ∧ k.val ≤ ℓ}) → Z ⟨k.1, k.2.2⟩ :=
      fun k ↦ ⟨lo ⟨k.1, k.2.2⟩, (Fintype.mem_piFinset.mp hlo'.1) ⟨k.1, k.2.2⟩⟩
    have hmatch : ∀ γ ∈ T,
        proto.transcript (glueAssign P (ℓ + 1) (extendLow P hℓ2 hℓL lo b₀) γ)
          ⟨ℓ, hℓL⟩ i j hij = φTilde ⟨j, hj⟩ ⟨i, hi⟩ slice_lo := by
      intro γ hγ
      have hφ := congrFun (congrFun (congrFun (Finset.mem_filter.mp hγ).2 ⟨j, hj⟩)
        ⟨i, hi⟩) slice_lo
      rw [← hφ]
      refine proto.transcript_eq_of_eq_ge ⟨ℓ, hℓL⟩ i j hij fun k hk ↦ ?_
      by_cases hkℓ : k.val ≤ ℓ
      · rw [glueAssign_of_le P (ℓ + 1) _ γ (by omega),
            glueAssign_of_le P (ℓ + 1) _ γ (by omega)]
        simp [extendLow, hkℓ, hk, slice_lo]
      · by_cases hkℓ1 : k.val ≤ ℓ + 1
        · rw [glueAssign_of_le P (ℓ + 1) _ γ hkℓ1, glueAssign_of_le P (ℓ + 1) _ γ hkℓ1]
          simp [extendLow, hkℓ]
        · rw [glueAssign_of_gt P (ℓ + 1) _ γ (by omega),
              glueAssign_of_gt P (ℓ + 1) _ γ (by omega)]
    rw [hmatch α hα, hmatch β hβ]

/-- **Lemma 4.12** (`lem:size2`) and **Lemma 4.13** (`lem:step3`): Fixing all transcripts from
players `j > ℓ` to player `ℓ` during epochs `1 .. (ℓ + 1)` extracts `R' ⊆ T` such that
`(R', extendZ Z S₂)` is a full indistinguishable decomposition at level `ℓ + 1` with
`|HighAssign (ℓ + 1)| ≤ |R'| * Δ_{ℓ+1}`. -/
theorem lem_size2_and_step3 {L B ℓ : ℕ} (hL : 3 ≤ L) (hB : 1 ≤ B) (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (proto : AutoregressiveProtocol (L + 2) L B
      (SeqCompParams.canonical L B (by omega) hB).tokenCount
      (SeqCompParams.canonical L B (by omega) hB).PlayerInput
      (Fin ((SeqCompParams.canonical L B (by omega) hB).N (L - 1))))
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) →
      Finset ((SeqCompParams.canonical L B (by omega) hB).PlayerInput i.1))
    (hZ0 : Z ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le ℓ⟩ = Finset.univ)
    (hZcard : ∀ i : {i : Fin (L + 2) // i.val ≤ ℓ}, 1 ≤ i.1.val →
      (Z i).card = paramX L B (i.1.val - 1))
    (S₂ : Finset (Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1)) →
      Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1))))
    (hS₂_card : S₂.card = paramX L B ℓ)
    (T : Finset (HighAssign (SeqCompParams.canonical L B (by omega) hB) (ℓ + 1)))
    (hT_size : Fintype.card (HighAssign (SeqCompParams.canonical L B (by omega) hB) (ℓ + 1)) ≤
      T.card * 2 ^ (2 * sqrtK L B * (∏ j ∈ Finset.range ℓ, paramX L B j) *
        (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j)))
    (hT_ind : ∀ (lo' : LowAssign (SeqCompParams.canonical L B (by omega) hB) (ℓ + 1)),
      lo' ∈ Fintype.piFinset
        (extendZ (SeqCompParams.canonical L B (by omega) hB) hℓ2 hℓL Z S₂) →
      ∀ α ∈ T, ∀ β ∈ T,
        ∀ (j : Fin (L + 2)), ℓ + 1 < j.val → ∀ (i : Fin (L + 2)), i.val ≤ ℓ → ∀ (hij : i < j),
          ∀ (ℓ' : Fin L), ℓ'.val < ℓ + 1 →
            proto.transcript (glueAssign (SeqCompParams.canonical L B (by omega) hB)
              (ℓ + 1) lo' α) ℓ' i j hij =
              proto.transcript (glueAssign (SeqCompParams.canonical L B (by omega) hB)
                (ℓ + 1) lo' β) ℓ' i j hij) :
    let P := SeqCompParams.canonical L B (by omega) hB
    ∃ R' : Finset (HighAssign P (ℓ + 1)),
      R' ⊆ T ∧
      IsIndistinguishableDecomp proto (ℓ + 1) R' (extendZ P hℓ2 hℓL Z S₂) ∧
      Fintype.card (HighAssign P (ℓ + 1)) ≤ R'.card * paramDelta L B (ℓ + 1) := by
  classical
  dsimp only
  let P := SeqCompParams.canonical L B (by omega) hB
  let Xprodℓ := ∏ j ∈ Finset.range ℓ, paramX L B j
  let Nprod := ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j
  have hZ_ne : ∀ i : {i : Fin (L + 2) // i.val ≤ ℓ}, (Z i).Nonempty := by
    intro ⟨i, hi⟩
    by_cases h0 : i.val = 0
    · have hi_eq : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
      subst hi_eq
      rw [hZ0]; exact Finset.univ_nonempty
    · refine Finset.card_pos.mp ?_
      rw [hZcard ⟨i, hi⟩ (by dsimp only; omega)]
      exact paramX_pos (by omega) hB _
  let PsiTable :=
    {j : Fin (L + 2) // ℓ + 1 < j.val} →
    Fin (ℓ + 1) →
    S₂ →
    (Fin (2 * B * P.tokenCount ⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩) → Bool)
  let defaultLo : LowAssign P ℓ := fun k ↦ (hZ_ne k).choose
  let psiOf (hi' : HighAssign P (ℓ + 1)) : PsiTable :=
    fun j ℓ' b ↦
      proto.transcript (glueAssign P (ℓ + 1) (extendLow P hℓ2 hℓL defaultLo b.1) hi')
        ⟨ℓ'.val, by omega⟩ ⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩ j.1
        (by rw [Fin.lt_def]; dsimp only; have := j.2; omega)
  have hpsi_pos : 0 < Fintype.card PsiTable := by
    dsimp only [PsiTable]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    positivity
  obtain ⟨ψTilde, hψTilde⟩ := exists_fiber_card_ge T psiOf hpsi_pos
  set R' : Finset (HighAssign P (ℓ + 1)) := T.filter fun hi' ↦ psiOf hi' = ψTilde
  have hcard_psi : Fintype.card PsiTable ≤ 2 ^ (sqrtK L B * Xprodℓ * Nprod) := by
    have htc : P.tokenCount ⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩ = paramN L B (ℓ - 1) := by
      change P.N (ℓ - 1) = paramN L B (ℓ - 1)
      exact SeqCompParams.canonical_N (by omega) hB (by omega)
    have hcard_j : Fintype.card {j : Fin (L + 2) // ℓ + 1 < j.val} ≤ L := by
      rw [Fintype.card_subtype]
      have hinj : (Finset.univ.filter (fun j : Fin (L + 2) ↦ ℓ + 1 < j.val)) ⊆
          (Finset.Ico (ℓ + 2) (L + 2)).attach.image fun x ↦
            ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩ := by
        intro j hj; rw [Finset.mem_image]
        exact ⟨⟨j.val, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hj).2; omega, j.isLt⟩⟩,
          Finset.mem_univ _, Fin.ext rfl⟩
      have hle1 : (Finset.univ.filter (fun j : Fin (L + 2) ↦ ℓ + 1 < j.val)).card ≤
          (Finset.Ico (ℓ + 2) (L + 2)).attach.card :=
        le_trans (Finset.card_le_card hinj) Finset.card_image_le
      rw [Finset.card_attach, Nat.card_Ico] at hle1
      omega
    dsimp only [PsiTable]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_coe, htc, hS₂_card, ← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hℓ1_le : ℓ + 1 ≤ L := by omega
    calc 2 * B * paramN L B (ℓ - 1) * paramX L B ℓ * (ℓ + 1) *
          Fintype.card {j : Fin (L + 2) // ℓ + 1 < j.val}
        ≤ 2 * B * paramN L B (ℓ - 1) * paramX L B ℓ * L * L :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hℓ1_le) hcard_j
      _ = 2 * B * L ^ 2 * paramN L B (ℓ - 1) * paramX L B ℓ := by ring
      _ ≤ sqrtK L B * Xprodℓ * Nprod := size2_exp_le hL hB hℓ2 hℓL
  refine ⟨R', Finset.filter_subset _ _, ?_, ?_⟩
  · have hZ'_0 :
        extendZ P hℓ2 hℓL Z S₂ ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le (ℓ + 1)⟩ = Finset.univ := by
      unfold extendZ
      simpa only [Nat.zero_le, ↓reduceDIte] using hZ0
    refine ⟨hZ'_0, fun lo' hlo' α hα β hβ j hj i hi hij ℓ' hℓ' ↦ ?_⟩
    have hαT : α ∈ T := (Finset.mem_filter.mp hα).1
    have hβT : β ∈ T := (Finset.mem_filter.mp hβ).1
    by_cases hi_le : i.val ≤ ℓ
    · exact hT_ind lo' hlo' α hαT β hβT j hj i hi_le hij ℓ' hℓ'
    · rw [mem_piFinset_extendZ_iff] at hlo'
      set lo := restrictLow P lo'
      set b := lowLast P hℓ2 hℓL lo'
      have hlo_eq : lo' = extendLow P hℓ2 hℓL lo b := (extendLow_restrictLow P hℓ2 hℓL lo').symm
      have hi_eq : i = ⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩ := Fin.ext (by dsimp only; omega)
      subst hi_eq
      rw [hlo_eq]
      have hmatch : ∀ γ ∈ R',
          proto.transcript (glueAssign P (ℓ + 1) (extendLow P hℓ2 hℓL lo b) γ) ℓ'
            ⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩ j hij =
            ψTilde ⟨j, hj⟩ ⟨ℓ'.val, hℓ'⟩ ⟨b, hlo'.2⟩ := by
        intro γ hγ
        have hψ := congrFun (congrFun (congrFun (Finset.mem_filter.mp hγ).2 ⟨j, hj⟩)
          ⟨ℓ'.val, hℓ'⟩) ⟨b, hlo'.2⟩
        rw [← hψ]
        refine proto.transcript_eq_of_eq_ge ℓ'
          ⟨(ℓ - 1) + 2, by clear * - hℓ2 hℓL; omega⟩ j hij fun k hk ↦ ?_
        have hkgt : ℓ < k.val := by have := Fin.le_def.mp hk; dsimp only at this; omega
        by_cases hkℓ1 : k.val ≤ ℓ + 1
        · rw [glueAssign_of_le P (ℓ + 1) _ γ hkℓ1, glueAssign_of_le P (ℓ + 1) _ γ hkℓ1]
          unfold extendLow
          have hnot : ¬ k.val ≤ ℓ := by omega
          simp [hnot]
        · rw [glueAssign_of_gt P (ℓ + 1) _ γ (by omega),
              glueAssign_of_gt P (ℓ + 1) _ γ (by omega)]
      rw [hmatch α hα, hmatch β hβ]
  · have h3le4 : 3 * sqrtK L B * Xprodℓ * Nprod ≤ deltaExp L B (ℓ + 1) := by
      rw [deltaExp_eq]
      simp only [Nat.add_sub_cancel]
      change 3 * sqrtK L B * Xprodℓ * Nprod ≤ 4 * sqrtK L B * Xprodℓ * Nprod
      have h34 : 3 ≤ 4 := by norm_num
      have hmul := Nat.mul_le_mul_right (sqrtK L B * Xprodℓ * Nprod) h34
      linarith
    calc Fintype.card (HighAssign P (ℓ + 1))
        ≤ T.card * 2 ^ (2 * sqrtK L B * Xprodℓ * Nprod) := hT_size
      _ ≤ (R'.card * Fintype.card PsiTable) * 2 ^ (2 * sqrtK L B * Xprodℓ * Nprod) :=
          Nat.mul_le_mul_right _ hψTilde
      _ ≤ (R'.card * 2 ^ (sqrtK L B * Xprodℓ * Nprod)) * 2 ^ (2 * sqrtK L B * Xprodℓ * Nprod) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard_psi)
      _ = R'.card * 2 ^ (3 * sqrtK L B * Xprodℓ * Nprod) := by
          rw [mul_assoc, ← pow_add]; congr 2; ring
      _ ≤ R'.card * paramDelta L B (ℓ + 1) := by
          rw [paramDelta_eq]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h3le4)

end Papers.arxiv_2412_02975
end
