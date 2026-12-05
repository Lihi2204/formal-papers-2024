module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Adar, Eldar Fischer, Amit Levi,
   "Improved Bounds for High-Dimensional Equivalence and Product Testing using Subcube Queries",
   arXiv:2408.02347, https://arxiv.org/abs/2408.02347. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02347.Defs
public import Papers.arxiv_2408_02347.Equivalence

import Papers.arxiv_2408_02347.Divergences
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Alphabet Binary Form and Equivalence Testing (Section 6 & Theorem 3.4)

This file formalizes Section 6 of `arXiv:2408.02347`:
* Lemma 6.5 (`lemma:simulation-of-binary-form`): injective binary representation of distributions
  over `∏_{i=1}^n Ω_i` with `∑_{i=1}^n ⌈log₂ |Ω_i|⌉` bits and single-query simulation for all
  four oracle models (subcube, prefix, marginal subcube, marginal prefix).
* Theorem 3.4 (`th:closeness-omegas`): `Õ((∑_i log₂ |Ω_i|) / ε²)` equivalence tester over general
  finite alphabets using prefix and marginal prefix queries.

## Main definitions

* `Papers.arxiv_2408_02347.totalBitLen`, `Papers.arxiv_2408_02347.binaryEncode`,
  `Papers.arxiv_2408_02347.binaryForm`: binary-form relabeling over `∏_i Ω_i` (Lemma 6.5).
* `Papers.arxiv_2408_02347.simBinSubcubeByGeneral`,
  `Papers.arxiv_2408_02347.simBinPrefixByGeneral`,
  `Papers.arxiv_2408_02347.simBinMargSubcubeByGeneral`,
  `Papers.arxiv_2408_02347.simBinMargPrefixByGeneral`: single-query oracle simulations.
* `Papers.arxiv_2408_02347.generalEquivTest`, `Papers.arxiv_2408_02347.generalEquivBudget`:
  general-alphabet equivalence tester (Theorem 3.4).

## Main results

* `Papers.arxiv_2408_02347.simulation_of_binary_form`:
  Lemma 6.5 (`lemma:simulation-of-binary-form`).
* `Papers.arxiv_2408_02347.closeness_omegas`: Theorem 3.4 (`th:closeness-omegas`).
-/

public section

namespace Papers.arxiv_2408_02347

open Cslib

/-! ### Bit-block concatenation indexing and Lemma 6.5 (`lemma:simulation-of-binary-form`) -/

/-- Cumulative prefix sum of block widths `w : Fin n → ℕ`. -/
def blockOffset {n : ℕ} (w : Fin n → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockOffset w k + if h : k < n then w ⟨k, h⟩ else 0

private theorem blockOffset_mono {n : ℕ} (w : Fin n → ℕ) : Monotone (blockOffset w) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (Nat.le_add_right _ _)

private theorem blockOffset_succ_lt {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    blockOffset w (i.val + 1) = blockOffset w i.val + w i := by
  simp [blockOffset, i.isLt]

private theorem blockOffset_eq_sum {n : ℕ} (w : Fin n → ℕ) :
    blockOffset w n = ∑ i : Fin n, w i := by
  have hgen : ∀ k ≤ n, blockOffset w k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), w i := by
    intro k hk
    induction k with
    | zero => simp [blockOffset]
    | succ k ih =>
      have hk_lt : k < n := by omega
      have hfilt : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
          insert ⟨k, hk_lt⟩ (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨k, hk_lt⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by
        simp
      rw [hfilt, Finset.sum_insert hnot, ← ih (by omega), blockOffset, dite_eq_left hk_lt,
        add_comm]
  rw [hgen n le_rfl]
  congr 1
  ext i
  simp

/-- Bit width `⌈log₂ |Ω_i|⌉` of coordinate `i`. -/
def coordWidth {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] (i : Fin n) : ℕ :=
  Nat.clog 2 (Fintype.card (Ω i))

/-- Equation lemma for `coordWidth`. -/
theorem coordWidth_eq {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] (i : Fin n) :
    coordWidth Ω i = Nat.clog 2 (Fintype.card (Ω i)) := by rfl

/-- Total binary encoding length `∑_{i=1}^n ⌈log₂ |Ω_i|⌉` (`main.tex:829`). -/
def totalBitLen {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] : ℕ :=
  blockOffset (coordWidth Ω) n

/-- `totalBitLen Ω = ∑ i : Fin n, Nat.clog 2 (Fintype.card (Ω i))`. -/
theorem totalBitLen_eq_sum {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] :
    totalBitLen Ω = ∑ i : Fin n, Nat.clog 2 (Fintype.card (Ω i)) :=
  blockOffset_eq_sum (coordWidth Ω)

private def encodeBlockPos {n : ℕ} (w : Fin n → ℕ) (p : Σ i : Fin n, Fin (w i)) :
    Fin (blockOffset w n) :=
  ⟨blockOffset w p.1.val + p.2.val, by
    have h1 : blockOffset w p.1.val + p.2.val < blockOffset w (p.1.val + 1) := by
      rw [blockOffset_succ_lt]; omega
    exact lt_of_lt_of_le h1 (blockOffset_mono w p.1.isLt)⟩

private theorem encodeBlockPos_injective {n : ℕ} (w : Fin n → ℕ) :
    Function.Injective (encodeBlockPos w) := by
  rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h
  have hval : blockOffset w i₁.val + r₁.val = blockOffset w i₂.val + r₂.val :=
    congrArg Fin.val h
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : blockOffset w i₁.val + r₁.val < blockOffset w (i₁.val + 1) := by
        rw [blockOffset_succ_lt]; omega
      have h2 : blockOffset w (i₁.val + 1) ≤ blockOffset w i₂.val := blockOffset_mono w hlt
      omega
    · have h1 : blockOffset w i₂.val + r₂.val < blockOffset w (i₂.val + 1) := by
        rw [blockOffset_succ_lt]; omega
      have h2 : blockOffset w (i₂.val + 1) ≤ blockOffset w i₁.val := blockOffset_mono w hgt
      omega
  subst hi
  have hr : r₁ = r₂ := by ext; omega
  subst hr
  rfl

private theorem encodeBlockPos_bijective {n : ℕ} (w : Fin n → ℕ) :
    Function.Bijective (encodeBlockPos w) := by
  have hcard : Fintype.card (Σ i : Fin n, Fin (w i)) = Fintype.card (Fin (blockOffset w n)) := by
    rw [Fintype.card_sigma, Fintype.card_fin, blockOffset_eq_sum]
    simp
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨encodeBlockPos_injective w, hcard⟩

/-- Bijection between coordinate-bit pairs `(i, r)` and concatenated bit positions
`Fin (totalBitLen Ω)`. -/
noncomputable def coordBitEquiv {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] :
    (Σ i : Fin n, Fin (coordWidth Ω i)) ≃ Fin (totalBitLen Ω) :=
  Equiv.ofBijective (encodeBlockPos (coordWidth Ω)) (encodeBlockPos_bijective (coordWidth Ω))

private theorem coordBitEquiv_val {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (i : Fin n) (r : Fin (coordWidth Ω i)) :
    (coordBitEquiv Ω ⟨i, r⟩).val = blockOffset (coordWidth Ω) i.val + r.val := rfl

private theorem coordBitEquiv_lt_iff {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (i₁ i₂ : Fin n) (r₁ : Fin (coordWidth Ω i₁)) (r₂ : Fin (coordWidth Ω i₂)) :
    (coordBitEquiv Ω ⟨i₁, r₁⟩).val < (coordBitEquiv Ω ⟨i₂, r₂⟩).val ↔
      i₁.val < i₂.val ∨ (i₁ = i₂ ∧ r₁.val < r₂.val) := by
  simp only [coordBitEquiv_val]
  constructor
  · intro hlt
    rcases lt_trichotomy i₁.val i₂.val with h1 | h2 | h3
    · exact Or.inl h1
    · have hi : i₁ = i₂ := Fin.ext h2
      subst hi
      exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have hb1 : blockOffset (coordWidth Ω) i₂.val + r₂.val <
          blockOffset (coordWidth Ω) (i₂.val + 1) := by
        rw [blockOffset_succ_lt]; omega
      have hb2 : blockOffset (coordWidth Ω) (i₂.val + 1) ≤
          blockOffset (coordWidth Ω) i₁.val := blockOffset_mono (coordWidth Ω) h3
      omega
  · rintro (hlt | ⟨rfl, hr⟩)
    · have hb1 : blockOffset (coordWidth Ω) i₁.val + r₁.val <
          blockOffset (coordWidth Ω) (i₁.val + 1) := by
        rw [blockOffset_succ_lt]; omega
      have hb2 : blockOffset (coordWidth Ω) (i₁.val + 1) ≤
          blockOffset (coordWidth Ω) i₂.val := blockOffset_mono (coordWidth Ω) hlt
      omega
    · omega

/-- Lexicographically earlier coordinate-bit pairs map to strictly smaller bit indices. -/
theorem coordBitEquiv_lt_val {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (m : Fin (totalBitLen Ω)) (i : Fin n) (r : Fin (coordWidth Ω i))
    (hord : i.val < ((coordBitEquiv Ω).symm m).1.val ∨
      (i = ((coordBitEquiv Ω).symm m).1 ∧ r.val < ((coordBitEquiv Ω).symm m).2.val)) :
    (coordBitEquiv Ω ⟨i, r⟩).val < m.val := by
  set p := (coordBitEquiv Ω).symm m
  have h1 := (coordBitEquiv_lt_iff Ω i p.1 r p.2).mpr hord
  have h2 : (coordBitEquiv Ω ⟨p.1, p.2⟩).val = m.val := by
    change (coordBitEquiv Ω p).val = m.val
    simp [p]
  omega

/-- Strictly smaller bit indices correspond to lexicographically earlier coordinate-bit pairs. -/
theorem coordBitEquiv_lt_of_val_lt {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (m : Fin (totalBitLen Ω)) (i : Fin n) (r : Fin (coordWidth Ω i))
    (hlt : (coordBitEquiv Ω ⟨i, r⟩).val < m.val) :
    i.val < ((coordBitEquiv Ω).symm m).1.val ∨
      (i = ((coordBitEquiv Ω).symm m).1 ∧ r.val < ((coordBitEquiv Ω).symm m).2.val) := by
  set p := (coordBitEquiv Ω).symm m
  have h2 : (coordBitEquiv Ω ⟨p.1, p.2⟩).val = m.val := by
    change (coordBitEquiv Ω p).val = m.val
    simp [p]
  exact (coordBitEquiv_lt_iff Ω i p.1 r p.2).mp (by omega)

/-- Injective encoding of coordinate `Ω i` into `{0, 1}^{⌈log₂ |Ω_i|⌉}` (`main.tex:829`). -/
noncomputable def encodeCoord {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (i : Fin n) (a : Ω i) : Fin (coordWidth Ω i) → Bool :=
  bin (coordWidth Ω i) (Fintype.equivFin (Ω i) a).val

/-- `encodeCoord Ω i` is injective on `Ω i`. -/
theorem encodeCoord_injective {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] (i : Fin n) :
    Function.Injective (encodeCoord Ω i) := by
  intro a b h
  have hle : Fintype.card (Ω i) ≤ 2 ^ coordWidth Ω i := Nat.le_pow_clog one_lt_two _
  have ha := unbin_bin (coordWidth Ω i) (lt_of_lt_of_le (Fintype.equivFin (Ω i) a).isLt hle)
  have hb := unbin_bin (coordWidth Ω i) (lt_of_lt_of_le (Fintype.equivFin (Ω i) b).isLt hle)
  apply (Fintype.equivFin (Ω i)).injective
  ext
  rw [← ha, ← hb]
  exact congrArg (unbin (coordWidth Ω i)) h

/-- Concatenated injective binary encoding `∏_i Ω_i → {0, 1}^M` (`main.tex:829`). -/
noncomputable def binaryEncode {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (x : ∀ i : Fin n, Ω i) : Fin (totalBitLen Ω) → Bool :=
  fun m =>
    let p := (coordBitEquiv Ω).symm m
    encodeCoord Ω p.1 (x p.1) p.2

/-- Evaluating `binaryEncode` at block position `⟨i, r⟩` recovers bit `r` of
`encodeCoord Ω i (x i)`. -/
theorem binaryEncode_apply_block {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (x : ∀ i : Fin n, Ω i) (i : Fin n) (r : Fin (coordWidth Ω i)) :
    binaryEncode Ω x (coordBitEquiv Ω ⟨i, r⟩) = encodeCoord Ω i (x i) r := by
  unfold binaryEncode
  dsimp only
  generalize hq : (coordBitEquiv Ω).symm (coordBitEquiv Ω ⟨i, r⟩) = q
  have h : q = ⟨i, r⟩ := hq ▸ (coordBitEquiv Ω).symm_apply_apply ⟨i, r⟩
  subst h
  rfl

/-- `binaryEncode Ω` is injective on `∀ i, Ω i`. -/
theorem binaryEncode_injective {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] :
    Function.Injective (binaryEncode Ω) := by
  intro x y h
  funext i
  apply encodeCoord_injective Ω i
  funext r
  have hm := congrFun h (coordBitEquiv Ω ⟨i, r⟩)
  simpa only [binaryEncode_apply_block] using hm

/-- Binary form `μ*` of a composite distribution `μ` over `∏_i Ω_i` (`main.tex:835`). -/
noncomputable def binaryForm {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (μ : PMF (∀ i : Fin n, Ω i)) : PMF (Fin (totalBitLen Ω) → Bool) :=
  μ.map (binaryEncode Ω)

/-- Equation lemma for `binaryForm`. -/
theorem binaryForm_eq_map {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (μ : PMF (∀ i : Fin n, Ω i)) :
    binaryForm Ω μ = μ.map (binaryEncode Ω) := by rfl

/-- Translate a binary subcube query on `{0, 1}^M` into a general-alphabet subcube query on
`∏_i Ω_i` (`main.tex:837-839`). -/
noncomputable def simBinSubcubeQuery {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (q : BinSubcubeQuery (totalBitLen Ω)) : SubcubeQuery Ω where
  sets i := by
    classical
    exact Finset.univ.filter fun a : Ω i =>
      ∀ (r : Fin (coordWidth Ω i)) (b : Bool),
        q (coordBitEquiv Ω ⟨i, r⟩) = some b → encodeCoord Ω i a r = b

private theorem mem_simBinSubcubeQuery_iff {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (q : BinSubcubeQuery (totalBitLen Ω)) (x : ∀ i : Fin n, Ω i) :
    x ∈ subcubeEvent (simBinSubcubeQuery Ω q) ↔ binaryEncode Ω x ∈ binSubcubeEvent q := by
  classical
  simp only [mem_subcubeEvent_iff, simBinSubcubeQuery, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_binSubcubeEvent_iff]
  constructor
  · intro h m b hm
    obtain ⟨⟨i, r⟩, rfl⟩ := (coordBitEquiv Ω).surjective m
    rw [binaryEncode_apply_block]
    exact h i r b hm
  · intro h i r b hm
    rw [← binaryEncode_apply_block]
    exact h (coordBitEquiv Ω ⟨i, r⟩) b hm

/-- Simulate a binary subcube query to `binaryForm Ω μ` using 1 subcube query to `μ`. -/
noncomputable def simBinSubcubeByGeneral {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (q : BinSubcubeQuery (totalBitLen Ω)) :
    ProbOracleComp (subcubeSpec Ω) (Option (Fin (totalBitLen Ω) → Bool)) := do
  let res ← ProbOracleComp.query (spec := subcubeSpec Ω) (simBinSubcubeQuery Ω q)
  pure (res.map (binaryEncode Ω))

/-- Simulate a binary marginal subcube query to `binaryForm Ω μ` using 1 marginal subcube query
to `μ`. -/
noncomputable def simBinMargSubcubeByGeneral {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (q : BinMargSubcubeQuery (totalBitLen Ω)) :
    ProbOracleComp (margSubcubeSpec Ω) (Option Bool) :=
  let p := (coordBitEquiv Ω).symm q.idx
  do
    let res ← ProbOracleComp.query (spec := margSubcubeSpec Ω) ⟨p.1, simBinSubcubeQuery Ω q.cond⟩
    pure (res.map fun a => encodeCoord Ω p.1 a p.2)

/-- Conditioning subset `A ⊆ Ω_{p.1}` matching the partial bit prefix of coordinate `p.1` strictly
before bit offset `p.2`, where `p = (coordBitEquiv Ω).symm m`. -/
noncomputable def binPrefixCondSet {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (m : Fin (totalBitLen Ω)) (vals : Fin m.val → Bool) :
    Finset (Ω ((coordBitEquiv Ω).symm m).1) := by
  classical
  exact Finset.univ.filter fun a =>
    ∀ (r : Fin (coordWidth Ω ((coordBitEquiv Ω).symm m).1))
      (hr : r.val < ((coordBitEquiv Ω).symm m).2.val),
      encodeCoord Ω ((coordBitEquiv Ω).symm m).1 a r =
        vals ⟨(coordBitEquiv Ω ⟨((coordBitEquiv Ω).symm m).1, r⟩).val,
          coordBitEquiv_lt_val Ω m _ r (Or.inr ⟨rfl, hr⟩)⟩

/-- Membership characterization for `binPrefixCondSet`. -/
theorem mem_binPrefixCondSet_iff {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (m : Fin (totalBitLen Ω)) (vals : Fin m.val → Bool)
    (a : Ω ((coordBitEquiv Ω).symm m).1) :
    a ∈ binPrefixCondSet Ω m vals ↔
      ∀ (r : Fin (coordWidth Ω ((coordBitEquiv Ω).symm m).1))
        (hr : r.val < ((coordBitEquiv Ω).symm m).2.val),
        encodeCoord Ω ((coordBitEquiv Ω).symm m).1 a r =
          vals ⟨(coordBitEquiv Ω ⟨((coordBitEquiv Ω).symm m).1, r⟩).val,
            coordBitEquiv_lt_val Ω m _ r (Or.inr ⟨rfl, hr⟩)⟩ := by
  classical
  simp [binPrefixCondSet]

/-- Decode the fully constrained prefix coordinates strictly before `((coordBitEquiv Ω).symm m).1`
for a binary prefix `(m, vals)`, returning `none` if any prefix block is not a valid codeword. -/
noncomputable def binPrefixPrefVals {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (m : Fin (totalBitLen Ω)) (vals : Fin m.val → Bool) :
    Option (∀ j : Fin ((coordBitEquiv Ω).symm m).1.val,
      Ω ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩) := by
  classical
  exact if hpref : ∀ j : Fin ((coordBitEquiv Ω).symm m).1.val,
      ∃ a : Ω ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩,
        ∀ r : Fin (coordWidth Ω ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩),
          encodeCoord Ω ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩ a r =
            vals ⟨(coordBitEquiv Ω ⟨⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩,
              r⟩).val, coordBitEquiv_lt_val Ω m _ r (Or.inl j.isLt)⟩ then
    some fun j => (hpref j).choose
  else
    none

/-- If every coordinate strictly before `((coordBitEquiv Ω).symm m).1` matches a codeword `x j`,
then `binPrefixPrefVals` decodes to `fun j => x j`. -/
theorem binPrefixPrefVals_of_match {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (m : Fin (totalBitLen Ω)) (vals : Fin m.val → Bool) (x : ∀ i : Fin n, Ω i)
    (hmatch : ∀ j : Fin ((coordBitEquiv Ω).symm m).1.val,
      ∀ r : Fin (coordWidth Ω ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩),
        encodeCoord Ω ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩
          (x ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩) r =
          vals ⟨(coordBitEquiv Ω ⟨⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩,
            r⟩).val, coordBitEquiv_lt_val Ω m _ r (Or.inl j.isLt)⟩) :
    binPrefixPrefVals Ω m vals =
      some (fun j : Fin ((coordBitEquiv Ω).symm m).1.val =>
        x ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩) := by
  classical
  have hpref : ∀ j : Fin ((coordBitEquiv Ω).symm m).1.val,
      ∃ a : Ω ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩,
        ∀ r : Fin (coordWidth Ω ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩),
          encodeCoord Ω ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩ a r =
            vals ⟨(coordBitEquiv Ω ⟨⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩,
              r⟩).val, coordBitEquiv_lt_val Ω m _ r (Or.inl j.isLt)⟩ :=
    fun j => ⟨x ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩, hmatch j⟩
  unfold binPrefixPrefVals
  rw [dite_eq_left hpref]
  congr 1
  funext j
  apply encodeCoord_injective Ω ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩
  funext r
  rw [(hpref j).choose_spec r, hmatch j r]

/-- Build the `PrefixQuery Ω` at break-off coordinate `((coordBitEquiv Ω).symm m).1` from decoded
prefix values `pv`. -/
noncomputable def mkPrefixQueryLt {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (m : Fin (totalBitLen Ω)) (vals : Fin m.val → Bool)
    (pv : ∀ j : Fin ((coordBitEquiv Ω).symm m).1.val,
      Ω ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm m).1.isLt⟩) : PrefixQuery Ω where
  idx := ((coordBitEquiv Ω).symm m).1
  prefixVals := pv
  condSet := binPrefixCondSet Ω m vals

/-- Build the general-alphabet `PrefixQuery Ω` (or `none` if some fully constrained prefix block is
not a valid codeword) corresponding to a binary prefix `(len, vals)` when `0 < n`. -/
noncomputable def binPrefixToGeneral {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (hn : 0 < n) (len : ℕ) (hlen : len ≤ totalBitLen Ω) (vals : Fin len → Bool) :
    Option (PrefixQuery Ω) := by
  classical
  exact if hlt : len < totalBitLen Ω then
    (binPrefixPrefVals Ω ⟨len, hlt⟩ vals).map (mkPrefixQueryLt Ω ⟨len, hlt⟩ vals)
  else
    let iLast : Fin n := ⟨n - 1, by omega⟩
    if hpref : ∀ j : Fin iLast.val,
        ∃ a : Ω ⟨j.val, lt_trans j.isLt iLast.isLt⟩,
          ∀ r : Fin (coordWidth Ω ⟨j.val, lt_trans j.isLt iLast.isLt⟩),
            encodeCoord Ω ⟨j.val, lt_trans j.isLt iLast.isLt⟩ a r =
              vals ⟨(coordBitEquiv Ω ⟨⟨j.val, lt_trans j.isLt iLast.isLt⟩, r⟩).val, by
                have h1 := (coordBitEquiv Ω ⟨⟨j.val, lt_trans j.isLt iLast.isLt⟩, r⟩).isLt
                omega⟩ then
      some
        { idx := iLast
          prefixVals := fun j => (hpref j).choose
          condSet := Finset.univ.filter fun a : Ω iLast =>
            ∀ r : Fin (coordWidth Ω iLast),
              encodeCoord Ω iLast a r =
                vals ⟨(coordBitEquiv Ω ⟨iLast, r⟩).val, by
                  have h1 := (coordBitEquiv Ω ⟨iLast, r⟩).isLt
                  omega⟩ }
    else
      none

private theorem binPrefixToGeneral_some_event {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (hn : 0 < n) (len : ℕ) (hlen : len ≤ totalBitLen Ω) (vals : Fin len → Bool)
    {pq : PrefixQuery Ω} (hpq : binPrefixToGeneral Ω hn len hlen vals = some pq)
    (x : ∀ i : Fin n, Ω i) :
    x ∈ subcubeEvent pq.toSubcube ↔
      ∀ m : Fin len, binaryEncode Ω x ⟨m.val, lt_of_lt_of_le m.isLt hlen⟩ = vals m := by
  classical
  unfold binPrefixToGeneral at hpq
  by_cases hlt : len < totalBitLen Ω
  · rw [dite_eq_left hlt] at hpq
    set m0 : Fin (totalBitLen Ω) := ⟨len, hlt⟩
    set p := (coordBitEquiv Ω).symm m0
    unfold binPrefixPrefVals at hpq
    by_cases hpref : ∀ j : Fin p.1.val,
        ∃ a : Ω ⟨j.val, lt_trans j.isLt p.1.isLt⟩,
          ∀ r : Fin (coordWidth Ω ⟨j.val, lt_trans j.isLt p.1.isLt⟩),
            encodeCoord Ω ⟨j.val, lt_trans j.isLt p.1.isLt⟩ a r =
              vals ⟨(coordBitEquiv Ω ⟨⟨j.val, lt_trans j.isLt p.1.isLt⟩, r⟩).val,
                coordBitEquiv_lt_val Ω m0 _ r (Or.inl j.isLt)⟩
    · rw [dite_eq_left hpref, Option.map_some] at hpq
      injection hpq with hpq_eq
      subst hpq_eq
      have hm0 : m0.val = len := rfl
      unfold mkPrefixQueryLt
      dsimp only
      constructor
      · intro hx m
        obtain ⟨⟨i, r⟩, hmir⟩ := (coordBitEquiv Ω).surjective
          ⟨m.val, lt_of_lt_of_le m.isLt hlen⟩
        have hmir_val : (coordBitEquiv Ω ⟨i, r⟩).val = m.val := congrArg Fin.val hmir
        have hlt_ord := coordBitEquiv_lt_of_val_lt Ω m0 i r (by omega)
        have hbin : binaryEncode Ω x ⟨m.val, lt_of_lt_of_le m.isLt hlen⟩ =
            encodeCoord Ω i (x i) r := by
          rw [← hmir, binaryEncode_apply_block]
        rw [hbin]
        rcases hlt_ord with hilt | ⟨rfl, hrlt⟩
        · have hxi := (mem_subcubeEvent_iff _ _).mp hx i
          rw [prefixQuery_toSubcube_sets_lt _ hilt, Finset.mem_singleton] at hxi
          rw [hxi]
          have hspec := (hpref ⟨i.val, hilt⟩).choose_spec r
          dsimp only at hspec ⊢
          convert hspec using 2
          ext; exact hmir_val.symm
        · have hxi := (mem_subcubeEvent_iff _ _).mp hx p.1
          rw [prefixQuery_toSubcube_sets_eq] at hxi
          have hspec := (mem_binPrefixCondSet_iff Ω m0 vals (x p.1)).mp hxi r hrlt
          convert hspec using 2
          ext; exact hmir_val.symm
      · intro hbin
        rw [mem_subcubeEvent_iff]
        intro i
        rcases lt_trichotomy i.val p.1.val with hilt | hieq | higt
        · rw [prefixQuery_toSubcube_sets_lt _ hilt, Finset.mem_singleton]
          apply encodeCoord_injective Ω i
          funext r
          have hspec := (hpref ⟨i.val, hilt⟩).choose_spec r
          have hltm := coordBitEquiv_lt_val Ω m0 i r (Or.inl hilt)
          have hb := hbin ⟨(coordBitEquiv Ω ⟨i, r⟩).val, hltm⟩
          dsimp only at hspec ⊢
          rw [hspec]
          simpa only [← binaryEncode_apply_block] using hb
        · have hi : i = p.1 := Fin.ext hieq
          subst hi
          rw [prefixQuery_toSubcube_sets_eq, mem_binPrefixCondSet_iff]
          intro r hrlt
          have hltm := coordBitEquiv_lt_val Ω m0 p.1 r (Or.inr ⟨rfl, hrlt⟩)
          have hb := hbin ⟨(coordBitEquiv Ω ⟨p.1, r⟩).val, hltm⟩
          exact (binaryEncode_apply_block Ω x p.1 r).symm.trans hb
        · rw [prefixQuery_toSubcube_sets_gt _ higt]
          exact Finset.mem_univ _
    · rw [dite_eq_right hpref, Option.map_none] at hpq
      cases hpq
  · rw [dite_eq_right hlt] at hpq
    have hleneq : len = totalBitLen Ω := by omega
    let iLast : Fin n := ⟨n - 1, by omega⟩
    have hiLast : iLast.val = n - 1 := rfl
    dsimp only at hpq
    by_cases hpref2 : ∀ j : Fin iLast.val,
        ∃ a : Ω ⟨j.val, lt_trans j.isLt iLast.isLt⟩,
          ∀ r : Fin (coordWidth Ω ⟨j.val, lt_trans j.isLt iLast.isLt⟩),
            encodeCoord Ω ⟨j.val, lt_trans j.isLt iLast.isLt⟩ a r =
              vals ⟨(coordBitEquiv Ω ⟨⟨j.val, lt_trans j.isLt iLast.isLt⟩, r⟩).val, by
                have h1 := (coordBitEquiv Ω ⟨⟨j.val, lt_trans j.isLt iLast.isLt⟩, r⟩).isLt
                omega⟩
    · rw [dite_eq_left hpref2] at hpq
      injection hpq with hpq_eq
      subst hpq_eq
      constructor
      · intro hx m
        obtain ⟨⟨i, r⟩, hmir⟩ := (coordBitEquiv Ω).surjective
          ⟨m.val, lt_of_lt_of_le m.isLt hlen⟩
        have hmir_val : (coordBitEquiv Ω ⟨i, r⟩).val = m.val := congrArg Fin.val hmir
        have hbin : binaryEncode Ω x ⟨m.val, lt_of_lt_of_le m.isLt hlen⟩ =
            encodeCoord Ω i (x i) r := by
          rw [← hmir, binaryEncode_apply_block]
        rw [hbin]
        by_cases hilt : i.val < iLast.val
        · have hxi := (mem_subcubeEvent_iff _ _).mp hx i
          rw [prefixQuery_toSubcube_sets_lt _ hilt, Finset.mem_singleton] at hxi
          rw [hxi]
          have hspec := (hpref2 ⟨i.val, hilt⟩).choose_spec r
          convert hspec using 2
          ext; exact hmir_val.symm
        · have hi : i = iLast := by ext; omega
          subst hi
          have hxi := (mem_subcubeEvent_iff _ _).mp hx iLast
          rw [prefixQuery_toSubcube_sets_eq] at hxi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi
          have hspec := hxi r
          convert hspec using 2
          ext; exact hmir_val.symm
      · intro hbin
        rw [mem_subcubeEvent_iff]
        intro i
        by_cases hilt : i.val < iLast.val
        · rw [prefixQuery_toSubcube_sets_lt _ hilt, Finset.mem_singleton]
          apply encodeCoord_injective Ω i
          funext r
          have hspec := (hpref2 ⟨i.val, hilt⟩).choose_spec r
          have hltm : (coordBitEquiv Ω ⟨i, r⟩).val < len := by
            have h1 := (coordBitEquiv Ω ⟨i, r⟩).isLt; omega
          have hb := hbin ⟨(coordBitEquiv Ω ⟨i, r⟩).val, hltm⟩
          rw [hspec]
          simpa only [← binaryEncode_apply_block] using hb
        · have hi : i = iLast := by ext; omega
          subst hi
          rw [prefixQuery_toSubcube_sets_eq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro r
          have hltm : (coordBitEquiv Ω ⟨iLast, r⟩).val < len := by
            have h1 := (coordBitEquiv Ω ⟨iLast, r⟩).isLt; omega
          have hb := hbin ⟨(coordBitEquiv Ω ⟨iLast, r⟩).val, hltm⟩
          exact (binaryEncode_apply_block Ω x iLast r).symm.trans hb
    · rw [dite_eq_right hpref2] at hpq
      cases hpq

private theorem binPrefixToGeneral_none_no_match {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (hn : 0 < n) (len : ℕ) (hlen : len ≤ totalBitLen Ω) (vals : Fin len → Bool)
    (hnone : binPrefixToGeneral Ω hn len hlen vals = none) (x : ∀ i : Fin n, Ω i) :
    ¬∀ m : Fin len, binaryEncode Ω x ⟨m.val, lt_of_lt_of_le m.isLt hlen⟩ = vals m := by
  classical
  intro hmatch
  unfold binPrefixToGeneral at hnone
  by_cases hlt : len < totalBitLen Ω
  · rw [dite_eq_left hlt] at hnone
    set m0 : Fin (totalBitLen Ω) := ⟨len, hlt⟩
    set p := (coordBitEquiv Ω).symm m0
    have hok := binPrefixPrefVals_of_match Ω m0 vals x (fun j r => by
      have hltm := coordBitEquiv_lt_val Ω m0 ⟨j.val, lt_trans j.isLt p.1.isLt⟩ r (Or.inl j.isLt)
      have hb := hmatch ⟨(coordBitEquiv Ω ⟨⟨j.val, lt_trans j.isLt p.1.isLt⟩, r⟩).val, hltm⟩
      simpa only [← binaryEncode_apply_block] using hb)
    rw [hok] at hnone
    cases hnone
  · rw [dite_eq_right hlt] at hnone
    have hleneq : len = totalBitLen Ω := by omega
    let iLast : Fin n := ⟨n - 1, by omega⟩
    dsimp only at hnone
    have hpref2 : ∀ j : Fin iLast.val,
        ∃ a : Ω ⟨j.val, lt_trans j.isLt iLast.isLt⟩,
          ∀ r : Fin (coordWidth Ω ⟨j.val, lt_trans j.isLt iLast.isLt⟩),
            encodeCoord Ω ⟨j.val, lt_trans j.isLt iLast.isLt⟩ a r =
              vals ⟨(coordBitEquiv Ω ⟨⟨j.val, lt_trans j.isLt iLast.isLt⟩, r⟩).val, by
                have h1 := (coordBitEquiv Ω ⟨⟨j.val, lt_trans j.isLt iLast.isLt⟩, r⟩).isLt
                omega⟩ := by
      intro j
      refine ⟨x ⟨j.val, lt_trans j.isLt iLast.isLt⟩, fun r => ?_⟩
      have hltm : (coordBitEquiv Ω ⟨⟨j.val, lt_trans j.isLt iLast.isLt⟩, r⟩).val < len := by
        have h1 := (coordBitEquiv Ω ⟨⟨j.val, lt_trans j.isLt iLast.isLt⟩, r⟩).isLt; omega
      have hb := hmatch ⟨(coordBitEquiv Ω ⟨⟨j.val, lt_trans j.isLt iLast.isLt⟩, r⟩).val, hltm⟩
      simpa only [← binaryEncode_apply_block] using hb
    rw [dite_eq_left hpref2] at hnone
    cases hnone

/-- Simulate a binary prefix query to `binaryForm Ω μ` using at most 1 general-alphabet prefix
query to `μ` (`main.tex:841`). -/
noncomputable def simBinPrefixByGeneral {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (q : BinPrefixQuery (totalBitLen Ω)) :
    ProbOracleComp (prefixSpec Ω) (Option (Fin (totalBitLen Ω) → Bool)) :=
  if hn : 0 < n then
    match binPrefixToGeneral Ω hn q.len q.hlen q.vals with
    | none => pure none
    | some pq => do
      let res ← ProbOracleComp.query (spec := prefixSpec Ω) pq
      pure (res.map (binaryEncode Ω))
  else
    pure (some (fun m =>
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      have hm0 : totalBitLen Ω = 0 := by rw [totalBitLen_eq_sum]; subst hn0; simp
      Fin.elim0 (m.cast hm0)))

/-- Simulate a binary marginal prefix query to `binaryForm Ω μ` using at most 1 general-alphabet
marginal prefix query to `μ` (`main.tex:841`). -/
noncomputable def simBinMargPrefixByGeneral {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (q : BinMargPrefixQuery (totalBitLen Ω)) :
    ProbOracleComp (margPrefixSpec Ω) (Option Bool) :=
  match binPrefixPrefVals Ω q.idx q.vals with
  | none => pure none
  | some pv => do
    let res ← ProbOracleComp.query (spec := margPrefixSpec Ω) (mkPrefixQueryLt Ω q.idx q.vals pv)
    pure (res.map fun a => encodeCoord Ω ((coordBitEquiv Ω).symm q.idx).1 a
      ((coordBitEquiv Ω).symm q.idx).2)

private theorem evalOracle_simBinSubcubeByGeneral {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (μ : PMF (∀ i : Fin n, Ω i)) (q : BinSubcubeQuery (totalBitLen Ω)) :
    evalOracle (subcubeOracle μ) (simBinSubcubeByGeneral Ω q) =
      binSubcubeOracle (binaryForm Ω μ) q := by
  simp only [simBinSubcubeByGeneral, evalOracle_bind, evalOracle_query, evalOracle_pure]
  change (subcubeOracle μ (simBinSubcubeQuery Ω q)).map (Option.map (binaryEncode Ω)) =
    binSubcubeOracle (binaryForm Ω μ) q
  by_cases hex : ∃ x ∈ subcubeEvent (simBinSubcubeQuery Ω q), x ∈ μ.support
  · have hex' : ∃ y ∈ binSubcubeEvent q, y ∈ (binaryForm Ω μ).support := by
      obtain ⟨x, hx, hxs⟩ := hex
      exact ⟨binaryEncode Ω x, (mem_simBinSubcubeQuery_iff Ω q x).mp hx,
        (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hxs, rfl⟩⟩
    rw [subcubeOracle_of_exists μ _ hex, binSubcubeOracle_of_exists (binaryForm Ω μ) q hex',
      PMF.map_comp]
    have hcomp : Option.map (binaryEncode Ω) ∘ some = some ∘ binaryEncode Ω := rfl
    rw [hcomp, ← PMF.map_comp]
    congr 1
    exact condDist_map_of_injective μ (binaryEncode_injective Ω)
      (mem_simBinSubcubeQuery_iff Ω q) hex hex'
  · have hex' : ¬∃ y ∈ binSubcubeEvent q, y ∈ (binaryForm Ω μ).support := by
      rintro ⟨y, hy, hys⟩
      obtain ⟨x, hxs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hys
      exact hex ⟨x, (mem_simBinSubcubeQuery_iff Ω q x).mpr hy, hxs⟩
    rw [subcubeOracle_of_not_exists μ _ hex, binSubcubeOracle_of_not_exists (binaryForm Ω μ) q hex']
    simp [PMF.map]

private theorem evalOracle_simBinMargSubcubeByGeneral {n : ℕ} (Ω : Fin n → Type)
    [∀ i, Fintype (Ω i)] (μ : PMF (∀ i : Fin n, Ω i))
    (q : BinMargSubcubeQuery (totalBitLen Ω)) :
    evalOracle (margSubcubeOracle μ) (simBinMargSubcubeByGeneral Ω q) =
      binMargSubcubeOracle (binaryForm Ω μ) q := by
  set p := (coordBitEquiv Ω).symm q.idx
  simp only [simBinMargSubcubeByGeneral, evalOracle_bind, evalOracle_query, evalOracle_pure,
    margSubcubeOracle_eq_map, PMF.bind_map, binMargSubcubeOracle_eq_map]
  have hsub := evalOracle_simBinSubcubeByGeneral Ω μ q.cond
  simp only [simBinSubcubeByGeneral, evalOracle_bind, evalOracle_query, evalOracle_pure] at hsub
  change (subcubeOracle μ (simBinSubcubeQuery Ω q.cond)).map (Option.map (binaryEncode Ω)) =
    binSubcubeOracle (binaryForm Ω μ) q.cond at hsub
  rw [← hsub, PMF.map_comp]
  change (subcubeOracle μ (simBinSubcubeQuery Ω q.cond)).map
      (fun o => (o.map (· p.1)).map (fun a => encodeCoord Ω p.1 a p.2)) = _
  congr 1
  funext o
  cases o with
  | none => rfl
  | some x =>
    simp only [Option.map_some, Function.comp_apply]
    rfl

private theorem mem_binPrefixSubcube_iff {n : ℕ} (q : BinPrefixQuery n) (y : Fin n → Bool) :
    y ∈ binSubcubeEvent q.toSubcube ↔
      ∀ m : Fin q.len, y ⟨m.val, lt_of_lt_of_le m.isLt q.hlen⟩ = q.vals m := by
  simp only [mem_binSubcubeEvent_iff, binPrefixQuery_toSubcube_apply]
  constructor
  · intro h m
    exact h ⟨m.val, lt_of_lt_of_le m.isLt q.hlen⟩ (q.vals m) (by simp [m.isLt])
  · intro h j b hj
    split_ifs at hj with hjlt
    · injection hj with hval; rw [← hval]; exact h ⟨j.val, hjlt⟩

/-- Exact simulation of `binPrefixOracle (binaryForm Ω μ)` by `simBinPrefixByGeneral`. -/
theorem evalOracle_simBinPrefixByGeneral {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (μ : PMF (∀ i : Fin n, Ω i)) (q : BinPrefixQuery (totalBitLen Ω)) :
    evalOracle (prefixOracle μ) (simBinPrefixByGeneral Ω q) =
      binPrefixOracle (binaryForm Ω μ) q := by
  unfold simBinPrefixByGeneral
  split_ifs with hn
  · cases hpg : binPrefixToGeneral Ω hn q.len q.hlen q.vals with
    | none =>
      simp only [evalOracle_pure]
      have hex' : ¬∃ y ∈ binSubcubeEvent q.toSubcube, y ∈ (binaryForm Ω μ).support := by
        rintro ⟨y, hy, hys⟩
        obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hys
        exact binPrefixToGeneral_none_no_match Ω hn q.len q.hlen q.vals hpg x
          ((mem_binPrefixSubcube_iff q _).mp hy)
      rw [binPrefixOracle_eq_subcube, binSubcubeOracle_of_not_exists (binaryForm Ω μ) _ hex']
    | some pq =>
      simp only [evalOracle_bind, evalOracle_query, evalOracle_pure]
      change (prefixOracle μ pq).map (Option.map (binaryEncode Ω)) =
        binPrefixOracle (binaryForm Ω μ) q
      have hiff : ∀ x : ∀ i : Fin n, Ω i,
          x ∈ subcubeEvent pq.toSubcube ↔ binaryEncode Ω x ∈ binSubcubeEvent q.toSubcube := by
        intro x
        rw [binPrefixToGeneral_some_event Ω hn q.len q.hlen q.vals hpg x,
          mem_binPrefixSubcube_iff]
      by_cases hex : ∃ x ∈ subcubeEvent pq.toSubcube, x ∈ μ.support
      · have hex' : ∃ y ∈ binSubcubeEvent q.toSubcube, y ∈ (binaryForm Ω μ).support := by
          obtain ⟨x, hx, hxs⟩ := hex
          exact ⟨binaryEncode Ω x, (hiff x).mp hx,
            (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hxs, rfl⟩⟩
        rw [prefixOracle_eq_subcube, subcubeOracle_of_exists μ _ hex,
          binPrefixOracle_eq_subcube, binSubcubeOracle_of_exists (binaryForm Ω μ) _ hex',
          PMF.map_comp]
        have hcomp : Option.map (binaryEncode Ω) ∘ some = some ∘ binaryEncode Ω := rfl
        rw [hcomp, ← PMF.map_comp]
        congr 1
        exact condDist_map_of_injective μ (binaryEncode_injective Ω) hiff hex hex'
      · have hex' : ¬∃ y ∈ binSubcubeEvent q.toSubcube, y ∈ (binaryForm Ω μ).support := by
          rintro ⟨y, hy, hys⟩
          obtain ⟨x, hxs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hys
          exact hex ⟨x, (hiff x).mpr hy, hxs⟩
        rw [prefixOracle_eq_subcube, subcubeOracle_of_not_exists μ _ hex,
          binPrefixOracle_eq_subcube, binSubcubeOracle_of_not_exists (binaryForm Ω μ) _ hex']
        simp [PMF.map]
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    have hm0 : totalBitLen Ω = 0 := by rw [totalBitLen_eq_sum]; subst hn0; simp
    have hsub : Subsingleton (Fin (totalBitLen Ω) → Bool) :=
      ⟨fun a b => funext fun m => Fin.elim0 (m.cast hm0)⟩
    have hq_univ : ∀ y : Fin (totalBitLen Ω) → Bool, y ∈ binSubcubeEvent q.toSubcube := by
      intro y
      rw [mem_binPrefixSubcube_iff]
      intro m
      exact Fin.elim0 ((⟨m.val, lt_of_lt_of_le m.isLt q.hlen⟩ : Fin (totalBitLen Ω)).cast hm0)
    obtain ⟨y₀, hy₀⟩ := (binaryForm Ω μ).support_nonempty
    have hex : ∃ y ∈ binSubcubeEvent q.toSubcube, y ∈ (binaryForm Ω μ).support :=
      ⟨y₀, hq_univ y₀, hy₀⟩
    rw [evalOracle_pure, binPrefixOracle_eq_subcube,
      binSubcubeOracle_of_exists (binaryForm Ω μ) _ hex]
    ext o
    cases o with
    | none => simp [PMF.map_apply]
    | some y =>
      have hy_eq : y = fun m => Fin.elim0 (m.cast hm0) := Subsingleton.elim _ _
      subst hy_eq
      have h1 : (condDist (binaryForm Ω μ) (binSubcubeEvent q.toSubcube) hex)
          (fun m => Fin.elim0 (m.cast hm0)) = 1 := by
        have hts := PMF.tsum_coe (condDist (binaryForm Ω μ) (binSubcubeEvent q.toSubcube) hex)
        rw [tsum_eq_single (fun m => Fin.elim0 (m.cast hm0))
          (fun z hz => False.elim (hz (Subsingleton.elim z _)))] at hts
        exact hts
      simp [PMF.map_apply, h1]

/-- Exact simulation of `binMargPrefixOracle (binaryForm Ω μ)` by `simBinMargPrefixByGeneral`. -/
theorem evalOracle_simBinMargPrefixByGeneral {n : ℕ} (Ω : Fin n → Type)
    [∀ i, Fintype (Ω i)] (μ : PMF (∀ i : Fin n, Ω i))
    (q : BinMargPrefixQuery (totalBitLen Ω)) :
    evalOracle (margPrefixOracle μ) (simBinMargPrefixByGeneral Ω q) =
      binMargPrefixOracle (binaryForm Ω μ) q := by
  set p := (coordBitEquiv Ω).symm q.idx
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 => by
    subst hn0; exact Fin.elim0 p.1
  let qbp : BinPrefixQuery (totalBitLen Ω) :=
    ⟨q.idx.val, le_of_lt q.idx.isLt, fun _ => q.idx.isLt, q.vals⟩
  have hbp := evalOracle_simBinPrefixByGeneral Ω μ qbp
  have hmarg_eq : binMargPrefixOracle (binaryForm Ω μ) q =
      (binPrefixOracle (binaryForm Ω μ) qbp).map (Option.map (· q.idx)) := by
    rw [binPrefixOracle_eq_subcube, binMargPrefixOracle_eq_margSubcube,
      binMargSubcubeOracle_eq_map, binMargPrefixQuery_toMargSubcube_idx]
    congr 2
    ext j
    rw [binPrefixQuery_toSubcube_apply, binMargPrefixQuery_toMargSubcube_cond]
  rw [hmarg_eq, ← hbp]
  unfold simBinMargPrefixByGeneral simBinPrefixByGeneral binPrefixToGeneral
  rw [dite_eq_left hn]
  dsimp only [qbp]
  rw [dite_eq_left q.idx.isLt]
  cases hpv : binPrefixPrefVals Ω q.idx q.vals with
  | none => simp [PMF.map]
  | some pv =>
    simp only [Option.map_some, evalOracle_bind, evalOracle_query, evalOracle_pure,
      margPrefixOracle_eq_map, PMF.bind_map]
    change (prefixOracle μ (mkPrefixQueryLt Ω q.idx q.vals pv)).map
        (fun o => (o.map (· p.1)).map (fun a => encodeCoord Ω p.1 a p.2)) =
      ((prefixOracle μ (mkPrefixQueryLt Ω q.idx q.vals pv)).map
        (Option.map (binaryEncode Ω))).map (Option.map (· q.idx))
    rw [PMF.map_comp]
    congr 1
    funext o
    cases o with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Function.comp_apply]
      rfl

/-- Equation lemma evaluating `simBinMargPrefixByGeneral` when `binPrefixPrefVals` decodes to
`some pv`. -/
theorem evalOracle_simBinMargPrefixByGeneral_of_some {n : ℕ} (Ω : Fin n → Type)
    [∀ i, Fintype (Ω i)] (μ : PMF (∀ i : Fin n, Ω i))
    (q : BinMargPrefixQuery (totalBitLen Ω))
    (pv : ∀ j : Fin ((coordBitEquiv Ω).symm q.idx).1.val,
      Ω ⟨j.val, lt_trans j.isLt ((coordBitEquiv Ω).symm q.idx).1.isLt⟩)
    (hpv : binPrefixPrefVals Ω q.idx q.vals = some pv) :
    binMargPrefixOracle (binaryForm Ω μ) q =
      (margPrefixOracle μ
        { idx := ((coordBitEquiv Ω).symm q.idx).1
          prefixVals := pv
          condSet := binPrefixCondSet Ω q.idx q.vals }).map
        (Option.map fun a =>
          encodeCoord Ω ((coordBitEquiv Ω).symm q.idx).1 a ((coordBitEquiv Ω).symm q.idx).2) := by
  rw [← evalOracle_simBinMargPrefixByGeneral Ω μ q]
  unfold simBinMargPrefixByGeneral
  rw [hpv]
  simp only [evalOracle_bind, evalOracle_query, evalOracle_pure]
  rfl

/-- **Lemma 6.5** (`lemma:simulation-of-binary-form`, `main.tex:825-842`):
every composite distribution `μ` over `∏_i Ω_i` admits an injective relabeling `binaryForm Ω μ`
over `{0, 1}^{∑_i ⌈log₂ |Ω_i|⌉}` preserving total variation distance, such that every binary
subcube, prefix, marginal subcube, or marginal prefix query to `binaryForm Ω μ` is simulated with
at most 1 query of the corresponding general-alphabet oracle to `μ`. -/
theorem simulation_of_binary_form {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] :
    Function.Injective (binaryEncode Ω) ∧
      (∀ τ μ : PMF (∀ i : Fin n, Ω i),
        tvDist (binaryForm Ω τ) (binaryForm Ω μ) = tvDist τ μ) ∧
      (∀ q, (simBinSubcubeByGeneral Ω q).IsQueryBounded 1 ∧
        ∀ μ, evalOracle (subcubeOracle μ) (simBinSubcubeByGeneral Ω q) =
          binSubcubeOracle (binaryForm Ω μ) q) ∧
      (∀ q, (simBinPrefixByGeneral Ω q).IsQueryBounded 1 ∧
        ∀ μ, evalOracle (prefixOracle μ) (simBinPrefixByGeneral Ω q) =
          binPrefixOracle (binaryForm Ω μ) q) ∧
      (∀ q, (simBinMargSubcubeByGeneral Ω q).IsQueryBounded 1 ∧
        ∀ μ, evalOracle (margSubcubeOracle μ) (simBinMargSubcubeByGeneral Ω q) =
          binMargSubcubeOracle (binaryForm Ω μ) q) ∧
      (∀ q, (simBinMargPrefixByGeneral Ω q).IsQueryBounded 1 ∧
        ∀ μ, evalOracle (margPrefixOracle μ) (simBinMargPrefixByGeneral Ω q) =
          binMargPrefixOracle (binaryForm Ω μ) q) := by
  refine ⟨binaryEncode_injective Ω,
    fun τ μ => tvDist_map_of_injective τ μ (binaryEncode_injective Ω),
    fun q => ⟨(ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0,
      fun μ => evalOracle_simBinSubcubeByGeneral Ω μ q⟩,
    fun q => ⟨?_, fun μ => evalOracle_simBinPrefixByGeneral Ω μ q⟩,
    fun q => ⟨(ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0,
      fun μ => evalOracle_simBinMargSubcubeByGeneral Ω μ q⟩,
    fun q => ⟨?_, fun μ => evalOracle_simBinMargPrefixByGeneral Ω μ q⟩⟩
  · unfold simBinPrefixByGeneral
    split_ifs with hn
    · cases binPrefixToGeneral Ω hn q.len q.hlen q.vals
      · exact .pure none 1
      · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  · unfold simBinMargPrefixByGeneral
    cases binPrefixPrefVals Ω q.idx q.vals
    · exact .pure none 1
    · exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-! ### Theorem 3.4 (`th:closeness-omegas`): General-Alphabet Equivalence Testing -/

/-- Handler translating `binPrefixSpec M ⊕ₒ binMargPrefixSpec M` into
`prefixSpec Ω ⊕ₒ margPrefixSpec Ω`. -/
noncomputable def generalEquivHandler {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] :
    (q : BinPrefixQuery (totalBitLen Ω) ⊕ BinMargPrefixQuery (totalBitLen Ω)) →
      ProbOracleComp (prefixSpec Ω ⊕ₒ margPrefixSpec Ω)
        ((binPrefixSpec (totalBitLen Ω) ⊕ₒ binMargPrefixSpec (totalBitLen Ω)) q)
  | .inl q =>
    simProg (fun pq => ProbOracleComp.query (spec := prefixSpec Ω ⊕ₒ margPrefixSpec Ω) (Sum.inl pq))
      (simBinPrefixByGeneral Ω q)
  | .inr q =>
    simProg (fun pq => ProbOracleComp.query (spec := prefixSpec Ω ⊕ₒ margPrefixSpec Ω) (Sum.inr pq))
      (simBinMargPrefixByGeneral Ω q)

/-- General-alphabet equivalence tester (`th:closeness-omegas`, `main.tex:260-262, 844-854`). -/
noncomputable def generalEquivTest {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] (ε : ℝ) :
    ProbOracleComp (prefixSpec Ω ⊕ₒ margPrefixSpec Ω) Bool :=
  simProg (generalEquivHandler Ω) (binEquivTest (totalBitLen Ω) ε)

/-- Worst-case query budget of `generalEquivTest Ω ε`. -/
noncomputable def generalEquivBudget {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] (ε : ℝ) : ℕ :=
  binEquivBudget (totalBitLen Ω) ε

private theorem totalBitLen_le_two_sum_logb {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    (hcard : ∀ i, 2 ≤ Fintype.card (Ω i)) :
    (totalBitLen Ω : ℝ) ≤ 2 * ∑ i : Fin n, Real.logb 2 (Fintype.card (Ω i) : ℝ) := by
  rw [totalBitLen_eq_sum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : 2 ≤ Fintype.card (Ω i) := hcard i
  have h2R : (2 : ℝ) ≤ (Fintype.card (Ω i) : ℝ) := by exact_mod_cast h2
  have hclog_pos : 0 < Nat.clog 2 (Fintype.card (Ω i)) := Nat.clog_pos one_lt_two (by omega)
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (Fintype.card (Ω i) : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    norm_num; linarith
  have hlt : 2 ^ (Nat.clog 2 (Fintype.card (Ω i)) - 1) < Fintype.card (Ω i) :=
    (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
  have hltR : (2 : ℝ) ^ (Nat.clog 2 (Fintype.card (Ω i)) - 1) < (Fintype.card (Ω i) : ℝ) := by
    exact_mod_cast hlt
  have hlog_lt : ((Nat.clog 2 (Fintype.card (Ω i)) - 1 : ℕ) : ℝ) <
      Real.logb 2 (Fintype.card (Ω i) : ℝ) := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)]
    simpa [Real.rpow_natCast] using hltR
  have hcast : ((Nat.clog 2 (Fintype.card (Ω i)) - 1 : ℕ) : ℝ) =
      (Nat.clog 2 (Fintype.card (Ω i)) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  linarith

/-- Complexity bound relating `binEquivBudget (totalBitLen Ω) ε` to
`∑ i, log₂ |Ω_i|`. -/
theorem binEquivBudget_le_sum_logb {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hn : 0 < n) (hcard : ∀ i, 2 ≤ Fintype.card (Ω i)) :
    (binEquivBudget (totalBitLen Ω) ε : ℝ) ≤
      (40781958240 : ℝ) *
        (((∑ i : Fin n, Real.logb 2 (Fintype.card (Ω i) : ℝ)) / ε ^ 2) *
          Real.logb 2 (4 * (∑ i : Fin n, Real.logb 2 (Fintype.card (Ω i) : ℝ)) / ε) ^ 2) := by
  set M := totalBitLen Ω
  set L := ∑ i : Fin n, Real.logb 2 (Fintype.card (Ω i) : ℝ)
  have hMpos : 0 < M := by
    have hi0 : Fin n := ⟨0, hn⟩
    have h1 : 0 < Nat.clog 2 (Fintype.card (Ω hi0)) :=
      Nat.clog_pos one_lt_two (by have := hcard hi0; omega)
    rw [show M = ∑ i : Fin n, Nat.clog 2 (Fintype.card (Ω i)) from totalBitLen_eq_sum Ω]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨hi0, Finset.mem_univ _, h1⟩
  have hB := (closeness_linearithmic M hε).2.2 hMpos hε1
  have hML : (M : ℝ) ≤ 2 * L := totalBitLen_le_two_sum_logb Ω hcard
  have hLpos : (0 : ℝ) < L := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hMpos
    linarith
  have hlog_mono : Real.logb 2 (2 * (M : ℝ) / ε) ≤ Real.logb 2 (4 * L / ε) := by
    refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hε)
  have hlog_nn : 0 ≤ Real.logb 2 (2 * (M : ℝ) / ε) := by
    apply Real.logb_nonneg one_lt_two
    have h1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hMpos
    rw [le_div_iff₀ hε]; nlinarith
  have hsq : Real.logb 2 (2 * (M : ℝ) / ε) ^ 2 ≤ Real.logb 2 (4 * L / ε) ^ 2 := by nlinarith
  have hdiv : (M : ℝ) / ε ^ 2 ≤ 2 * (L / ε ^ 2) := by
    rw [show 2 * (L / ε ^ 2) = (2 * L) / ε ^ 2 by ring]
    exact div_le_div_of_nonneg_right hML (sq_nonneg ε)
  have hprod : ((M : ℝ) / ε ^ 2) * Real.logb 2 (2 * (M : ℝ) / ε) ^ 2 ≤
      2 * ((L / ε ^ 2) * Real.logb 2 (4 * L / ε) ^ 2) := by
    calc _ ≤ (2 * (L / ε ^ 2)) * Real.logb 2 (4 * L / ε) ^ 2 :=
        mul_le_mul hdiv hsq (sq_nonneg _) (by positivity)
      _ = 2 * ((L / ε ^ 2) * Real.logb 2 (4 * L / ε) ^ 2) := by ring
  linarith

/-- **Theorem 3.4** (`th:closeness-omegas`, `main.tex:260-262, 844-854`):
for every finite product domain `∏_i Ω_i` and `ε > 0`, `generalEquivTest Ω ε` is an
`ε`-equivalence tester using `prefixOracle` for `τ` and `margPrefixOracle` for `μ`, with worst-case
query complexity `Õ((∑_i log₂ |Ω_i|) / ε²)`. -/
theorem closeness_omegas {n : ℕ} (Ω : Fin n → Type) [∀ i, Fintype (Ω i)]
    {ε : ℝ} (hε : 0 < ε) :
    IsEquivTester (prefixOracle (Ω := Ω)) (margPrefixOracle (Ω := Ω))
        ε (generalEquivTest Ω ε) ∧
      (generalEquivTest Ω ε).IsQueryBounded (generalEquivBudget Ω ε) ∧
      (0 < n → (∀ i, 2 ≤ Fintype.card (Ω i)) → ε ≤ 1 →
        (generalEquivBudget Ω ε : ℝ) ≤
          (40781958240 : ℝ) *
            (((∑ i : Fin n, Real.logb 2 (Fintype.card (Ω i) : ℝ)) / ε ^ 2) *
              Real.logb 2 (4 * (∑ i : Fin n, Real.logb 2 (Fintype.card (Ω i) : ℝ)) / ε) ^ 2)) := by
  have hbin := closeness_linearithmic (totalBitLen Ω) hε
  have hsim := simulation_of_binary_form Ω
  have heval : ∀ (τ μ : PMF (∀ i : Fin n, Ω i)) (q),
      evalOracle (OracleComp.sumHandler (prefixOracle τ) (margPrefixOracle μ))
          (generalEquivHandler Ω q) =
        OracleComp.sumHandler (binPrefixOracle (binaryForm Ω τ))
          (binMargPrefixOracle (binaryForm Ω μ)) q := by
    intro τ μ q
    cases q with
    | inl q =>
      simp only [generalEquivHandler, evalOracle_simProg, evalOracle_query, OracleComp.sumHandler]
      exact (hsim.2.2.2.1 q).2 τ
    | inr q =>
      simp only [generalEquivHandler, evalOracle_simProg, evalOracle_query, OracleComp.sumHandler]
      exact (hsim.2.2.2.2.2 q).2 μ
  refine ⟨⟨?_, ?_⟩, ?_, fun hn hcard hε1 => binEquivBudget_le_sum_logb Ω hε hε1 hn hcard⟩
  · intro τ
    unfold generalEquivTest
    rw [acceptProb_eq_toReal, evalOracle_simProg, evalOracle_congr (heval τ τ),
      ← acceptProb_eq_toReal]
    exact hbin.1.1 (binaryForm Ω τ)
  · intro τ μ hfar
    unfold generalEquivTest
    rw [acceptProb_eq_toReal, evalOracle_simProg, evalOracle_congr (heval τ μ),
      ← acceptProb_eq_toReal]
    have hfar' : ε < tvDist (binaryForm Ω τ) (binaryForm Ω μ) := by
      rwa [hsim.2.1 τ μ]
    exact hbin.1.2 (binaryForm Ω τ) (binaryForm Ω μ) hfar'
  · refine isQueryBounded_simProg hbin.2.1 fun q => ?_
    cases q with
    | inl q =>
      exact isQueryBounded_simProg (hsim.2.2.2.1 q).1
        fun pq => ProbOracleComp.IsQueryBounded.query
          (spec := prefixSpec Ω ⊕ₒ margPrefixSpec Ω) (Sum.inl pq)
    | inr q =>
      exact isQueryBounded_simProg (hsim.2.2.2.2.2 q).1
        fun pq => ProbOracleComp.IsQueryBounded.query
          (spec := prefixSpec Ω ⊕ₒ margPrefixSpec Ω) (Sum.inr pq)

end Papers.arxiv_2408_02347
