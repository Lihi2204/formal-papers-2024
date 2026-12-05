module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "Generating trees growing
   on the left for pattern-avoiding inversion sequences", arXiv:2411.05726,
   https://arxiv.org/abs/2411.05726, DOI: https://doi.org/10.46298/dmtcs.14716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05726.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Tactic.FinCases

/-!
# Generating Tree and Push Bijection for `(010, 102)`-Avoiding Inversion Sequences

Formalization of Sections 4, 4.1, and 4.2 (through Proposition 9) of Benjamin Testart,
*Generating trees growing on the left for pattern-avoiding inversion sequences* (`arXiv:2411.05726`,
DMTCS 27:1, 2025), proved under standard Lean axioms.

## Main declarations

- Section 4: `prop010_zeros`, `zeros_eq_Iio`,
  `val_eq_zero_iff_lt_card_zeros`, `pos_of_card_zeros_le`, `prop010_ones`, `prop010`.
- Section 4.1 (`\Omega_{\{010,102\}}`, Figure `\label{GT010+102}`): `JumpingSuccessionRule`,
  `Omega010_102Label`, `omega010_102`, `onesCount`, `jumpingMeasure`, `unpush`,
  `jumpingParent010_102`, `jumpingParent010_102_avoids`, `jumpingParent010_102_measure_lt`,
  `example_GT_010_102_omega_rules`, `example_GT_010_102_parents`.
- Section 4.2 (`\mathfrak A`, `\push`,
  `\Sites`): `IsAvoid010102NoOne`, `avoid010102NoOneFinset`, `push`,
  `pushEquiv`, `propImgPush_mem`, `propImgPush`, `corolPushBijection`, `insertOne`, `sites`,
  `propSitesA`, `sliceMin`, `sliceMax`, `propSitesA_inf_ge_sup`, `propSitesA_slice_guarded`.

## Source correspondence

Corresponds to `main.tex` (lines 258–405) and `GT_010_102.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05726

open Finset

/-! ### 1. Consecutiveness of zeros and ones in `I(010)` (Proposition 6) -/

section Prop010

/-- In a `010`-avoiding inversion sequence, any entry strictly before a `0` must be `0`. -/
theorem prop010_zeros {n : ℕ} {σ : InversionSeq n} (h010 : Avoids σ pat010) {i j : Fin n}
    (hij : i < j) (hj : (σ j).val = 0) : (σ i).val = 0 := by
  by_contra hi
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hle := val_le_coe σ i; omega
  · let z0 : Fin n := ⟨0, lt_trans hipos i.isLt⟩
    have hle := val_le_coe σ z0; change (σ z0).val ≤ 0 at hle
    exact h010 ((hasOccurrence_pat010_iff σ).mpr ⟨z0, i, j, hipos, hij, by omega, by omega⟩)

/-- In a `010`-avoiding `σ`, `Zeros(σ)` consists of all indices `< (zeros σ).card`. -/
theorem zeros_eq_Iio {n : ℕ} {σ : InversionSeq n} (h010 : Avoids σ pat010) :
    zeros σ = Finset.univ.filter (fun i : Fin n ↦ i.val < (zeros σ).card) := by
  ext i; simp only [mem_zeros, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi; by_contra hge
    have hsub : Finset.Iic i ⊆ zeros σ := fun k hk ↦ by
      rw [mem_zeros]
      rcases eq_or_lt_of_le (Finset.mem_Iic.mp hk) with rfl | hlt
      · exact hi
      · exact prop010_zeros h010 hlt hi
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iic] at hcard; omega
  · intro hlt; by_contra hi
    have hsub : zeros σ ⊆ Finset.Iio i := fun k hk ↦ by
      rw [Finset.mem_Iio]; by_contra hge
      rcases eq_or_lt_of_le (Fin.not_lt.mp hge) with rfl | hlt'
      · exact hi (mem_zeros.mp hk)
      · exact hi (prop010_zeros h010 hlt' (mem_zeros.mp hk))
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iio] at hcard; omega

/-- Index `i : Fin n` holds a zero of a `010`-avoiding `σ` iff `i.val < (zeros σ).card`. -/
theorem val_eq_zero_iff_lt_card_zeros {n : ℕ} {σ : InversionSeq n} (h010 : Avoids σ pat010)
    (i : Fin n) : (σ i).val = 0 ↔ i.val < (zeros σ).card := by
  simpa [mem_zeros] using Finset.ext_iff.mp (zeros_eq_Iio h010) i

/-- In a `010`-avoiding `σ`, any index `i` with `(zeros σ).card ≤ i.val` has positive value. -/
theorem pos_of_card_zeros_le {n : ℕ} {σ : InversionSeq n} (h010 : Avoids σ pat010) {i : Fin n}
    (hi : (zeros σ).card ≤ i.val) : 0 < (σ i).val := by
  have hne : (σ i).val ≠ 0 := fun h0 ↦ by
    have := (val_eq_zero_iff_lt_card_zeros h010 i).mp h0; omega
  omega

/-- In a `010`-avoiding inversion sequence, entries of value `1` are consecutive. -/
theorem prop010_ones {n : ℕ} {σ : InversionSeq n} (h010 : Avoids σ pat010) {i k j : Fin n}
    (hik : i < k) (hkj : k < j) (hi : (σ i).val = 1) (hj : (σ j).val = 1) :
    (σ k).val = 1 := by
  have hk0 : (σ k).val ≠ 0 := fun h0 ↦ by have := prop010_zeros h010 hik h0; omega
  by_contra hk1
  exact h010 ((hasOccurrence_pat010_iff σ).mpr ⟨i, k, j, hik, hkj, hi.trans hj.symm, by omega⟩)

/-- Proposition 6 (`prop010`): in any `010`-avoiding inversion sequence, zeros form a prefix and
ones are consecutive. -/
theorem prop010 {n : ℕ} {σ : InversionSeq n} (h010 : Avoids σ pat010) :
    (∀ {i j : Fin n}, i < j → (σ j).val = 0 → (σ i).val = 0) ∧
      (∀ {i k j : Fin n}, i < k → k < j → (σ i).val = 1 → (σ j).val = 1 → (σ k).val = 1) :=
  ⟨fun hij hj ↦ prop010_zeros h010 hij hj, fun hik hkj hi hj ↦ prop010_ones h010 hik hkj hi hj⟩

end Prop010

/-! ### 2. Modified jumping generating tree for `I(010, 102)` (Section 4.1) -/

section JumpingTree

/-- A jumping succession rule on label type `L` with `(edgeLength, childLabel)` productions. -/
structure JumpingSuccessionRule (L : Type*) where
  /-- The root (axiom) label of the tree. -/
  axiomLabel : L
  /-- Children of each label tagged with their jump length in `ℕ`. -/
  children : L → Multiset (ℕ × L)

/-- The six label families of `\Omega_{\{010, 102\}}` in Section 4.1: constant (`C`),
binary (`B`), pushed (`P`), left ones (`L`), right ones (`R`), and middle ones (`M`). -/
inductive Omega010_102Label : Type
  | C (z : ℕ) | B (z s : ℕ) | P (z s : ℕ) | L (z : ℕ) | R (z s : ℕ) | M (z s : ℕ)
  deriving DecidableEq, Repr

/-- The jumping succession rule `\Omega_{\{010,102\}}` of Section 4.1 (`main.tex:300-316`). -/
def omega010_102 : JumpingSuccessionRule Omega010_102Label where
  axiomLabel := .C 0
  children
    | .C z => {(1, .C (z + 1))} + if 2 ≤ z then {(0, .B (z - 1) 2)} else 0
    | .B z s => {(1, .P (z + 1) s)} + if 2 ≤ z then {(0, .B (z - 1) (s + 1))} else 0
    | .P z s => {(1, .P (z + 1) s), (1, .R z (s + 1)), (0, .L (z - 1))} +
        (Finset.Icc 3 s).val.map (fun i ↦ (1, .M z i))
    | .L z => {(1, .P (z + 1) 2)} + if 2 ≤ z then {(0, .L (z - 1))} else 0
    | .R z s => {(1, .P (z + 1) s), (1, .R z (s + 1))}
    | .M z s => {(1, .P (z + 1) s), (1, .M z s)}

@[simp] theorem omega010_102_axiomLabel : omega010_102.axiomLabel = .C 0 := by rfl
@[simp] theorem omega010_102_children_C (z : ℕ) : omega010_102.children (.C z) =
    {(1, .C (z + 1))} + if 2 ≤ z then {(0, .B (z - 1) 2)} else 0 := by rfl
@[simp] theorem omega010_102_children_B (z s : ℕ) : omega010_102.children (.B z s) =
    {(1, .P (z + 1) s)} + if 2 ≤ z then {(0, .B (z - 1) (s + 1))} else 0 := by rfl
@[simp] theorem omega010_102_children_P (z s : ℕ) : omega010_102.children (.P z s) =
    {(1, .P (z + 1) s), (1, .R z (s + 1)), (0, .L (z - 1))} +
      (Finset.Icc 3 s).val.map (fun i ↦ (1, .M z i)) := by rfl
@[simp] theorem omega010_102_children_L (z : ℕ) : omega010_102.children (.L z) =
    {(1, .P (z + 1) 2)} + if 2 ≤ z then {(0, .L (z - 1))} else 0 := by rfl
@[simp] theorem omega010_102_children_R (z s : ℕ) :
    omega010_102.children (.R z s) = {(1, .P (z + 1) s), (1, .R z (s + 1))} := by rfl
@[simp] theorem omega010_102_children_M (z s : ℕ) :
    omega010_102.children (.M z s) = {(1, .P (z + 1) s), (1, .M z s)} := by rfl

/-- The number of entries equal to `1` in an inversion sequence `σ`. -/
def onesCount {n : ℕ} (σ : InversionSeq n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (σ i).val = 1).card

/-- Definitional unfolding of `onesCount`. -/
theorem onesCount_def {n : ℕ} (σ : InversionSeq n) :
    onesCount σ = (Finset.univ.filter fun i : Fin n ↦ (σ i).val = 1).card := by rfl

/-- Lexicographic termination measure `(n, onesCount σ)` on `TotalInversionSeq`. -/
def jumpingMeasure (p : TotalInversionSeq) : ℕ ×ₗ ℕ := toLex (p.1, onesCount p.2)

/-- Definitional unfolding of `jumpingMeasure`. -/
theorem jumpingMeasure_def (p : TotalInversionSeq) :
    jumpingMeasure p = toLex (p.1, onesCount p.2) := by rfl

/-- Drops the leading `0` of `τ : InversionSeq (n + 1)` and subtracts `1` from positive entries
(matching the standard left-tree parent map and `\push⁻¹` on `\mathfrak A`). -/
def unpush {n : ℕ} (τ : InversionSeq (n + 1)) : InversionSeq n :=
  fun i ↦ ⟨(τ i.succ).val - 1, by
    have hi := val_le_coe τ i.succ; simp only [Fin.val_succ] at hi; omega⟩

/-- Definitional unfolding of `unpush`. -/
theorem unpush_def {n : ℕ} (τ : InversionSeq (n + 1)) :
    unpush τ = fun i : Fin n ↦ ⟨(τ i.succ).val - 1, by
      have hi := val_le_coe τ i.succ; simp only [Fin.val_succ] at hi; omega⟩ := by rfl

@[simp, grind =] theorem val_unpush {n : ℕ} (τ : InversionSeq (n + 1)) (i : Fin n) :
    (unpush τ i).val = (τ i.succ).val - 1 := by rfl

/-- When `1 ∉ vals τ`, `unpush τ` preserves avoidance of every pattern `ρ`. -/
theorem unpush_avoids_of_notMem_one {n : ℕ} {τ : InversionSeq (n + 1)} (h1 : 1 ∉ vals τ)
    {k : ℕ} {ρ : Fin k → ℕ} (hρ : Avoids τ ρ) : Avoids (unpush τ) ρ := by
  rintro ⟨q, hq⟩
  have h1' : ∀ j : Fin (n + 1), (τ j).val ≠ 1 := fun j hj ↦ h1 (mem_vals.mpr ⟨j, hj⟩)
  refine hρ ⟨q.trans (OrderEmbedding.ofStrictMono Fin.succ fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h),
    fun u v ↦ ?_⟩
  have hqu := h1' (q u).succ; have hqv := h1' (q v).succ
  have huv := hq u v; simp only [val_unpush] at huv
  exact (by omega : (τ (q u).succ).val < (τ (q v).succ).val ↔
    (τ (q u).succ).val - 1 < (τ (q v).succ).val - 1).trans huv

private def setZeroAt {n : ℕ} (σ : InversionSeq (n + 1)) (i₀ : Fin (n + 1)) :
    InversionSeq (n + 1) := fun i ↦ if i = i₀ then 0 else σ i

private theorem val_setZeroAt {n : ℕ} (σ : InversionSeq (n + 1)) (i₀ i : Fin (n + 1)) :
    (setZeroAt σ i₀ i).val = if i = i₀ then 0 else (σ i).val := by
  dsimp [setZeroAt]; split_ifs <;> rfl

private theorem onesCount_setZeroAt {n : ℕ} {σ : InversionSeq (n + 1)} {i₀ : Fin (n + 1)}
    (hi₀ : (σ i₀).val = 1) : onesCount (setZeroAt σ i₀) < onesCount σ := by
  rw [onesCount_def, onesCount_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, val_setZeroAt] at hi ⊢
    split_ifs at hi
    exact hi
  · have hmem : i₀ ∈ Finset.univ.filter fun i : Fin (n + 1) ↦ (σ i).val = 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, val_setZeroAt, ite_true] at hmem
    omega

private theorem setZeroAt_avoids {n : ℕ} {σ : InversionSeq (n + 1)}
    (h010 : Avoids σ pat010) (h102 : Avoids σ pat102) {i₀ : Fin (n + 1)}
    (hi₀ : (σ i₀).val = 1) (hleft : ∀ j : Fin (n + 1), j < i₀ → (σ j).val ≠ 1)
    (hno : ∀ j : Fin (n + 1), j < i₀ → (σ j).val ≤ 1) :
    Avoids (setZeroAt σ i₀) pat010 ∧ Avoids (setZeroAt σ i₀) pat102 := by
  have hjz : ∀ j : Fin (n + 1), j < i₀ → (σ j).val = 0 := fun j hj ↦ by
    have := hleft j hj; have := hno j hj; omega
  have hkp : ∀ k : Fin (n + 1), i₀ < k → 0 < (σ k).val := fun k hk ↦ by
    by_contra hk0; have := prop010_zeros h010 hk (by omega); omega
  constructor
  · rw [avoids_iff, hasOccurrence_pat010_iff]; rintro ⟨a, b, c, hab, hbc, hac, hba⟩
    simp only [val_setZeroAt] at hac hba
    by_cases ha : a = i₀
    · have := hkp c (lt_trans (ha ▸ hab) hbc)
      simp only [ha, ite_true, ne_of_gt (lt_trans (ha ▸ hab) hbc), ite_false] at hac; omega
    · by_cases hb : b = i₀
      · simp only [hb, ite_true] at hba; omega
      · by_cases hc : c = i₀
        · have := hjz a (lt_trans hab (hc ▸ hbc)); have := hjz b (hc ▸ hbc)
          simp only [ha, hb, ite_false] at hba; omega
        · simp only [ha, hb, hc, ite_false] at hac hba
          exact h010 ((hasOccurrence_pat010_iff σ).mpr ⟨a, b, c, hab, hbc, hac, hba⟩)
  · rw [avoids_iff, hasOccurrence_pat102_iff]; rintro ⟨a, b, c, hab, hbc, hba, hac⟩
    simp only [val_setZeroAt] at hba hac
    by_cases ha : a = i₀
    · simp only [ha, ite_true] at hba; omega
    · by_cases hc : c = i₀
      · have := hjz a (lt_trans hab (hc ▸ hbc)); simp only [ha, ite_false] at hba; omega
      · by_cases hb : b = i₀
        · have := hjz a (hb ▸ hab); simp only [ha, ite_false] at hba; omega
        · simp only [ha, hb, hc, ite_false] at hba hac
          exact h102 ((hasOccurrence_pat102_iff σ).mpr ⟨a, b, c, hab, hbc, hba, hac⟩)

private def removeAt {n : ℕ} (σ : InversionSeq (n + 1)) (i₀ : Fin (n + 1))
    (hi₀ : ∀ k : Fin n, i₀.val ≤ k.val → (σ k.succ).val ≤ k.val) : InversionSeq n :=
  fun k ↦ ⟨(σ (i₀.succAbove k)).val, by
    by_cases hk : k.val < i₀.val
    · rw [Fin.succAbove_of_castSucc_lt i₀ k hk]; exact (σ k.castSucc).isLt
    · rw [Fin.succAbove_of_le_castSucc i₀ k (Fin.not_lt.mp hk)]
      exact Nat.lt_succ_of_le (hi₀ k (Nat.not_lt.mp hk))⟩

private theorem removeAt_avoids {n : ℕ} {σ : InversionSeq (n + 1)} (i₀ : Fin (n + 1))
    (hi₀ : ∀ k : Fin n, i₀.val ≤ k.val → (σ k.succ).val ≤ k.val) {m : ℕ} {ρ : Fin m → ℕ}
    (hρ : Avoids σ ρ) : Avoids (removeAt σ i₀ hi₀) ρ := fun ⟨q, hq⟩ ↦
  hρ ⟨q.trans (OrderEmbedding.ofStrictMono (Fin.succAbove i₀)
    fun _ _ h ↦ Fin.succAbove_lt_succAbove_iff.mpr h), fun u v ↦ hq u v⟩

private theorem val_succ_le_of_avoids_pat102 {n : ℕ} {σ : InversionSeq (n + 1)}
    (h102 : Avoids σ pat102) {i₀ j : Fin (n + 1)} (hi₀ : (σ i₀).val = 1) (hji : j < i₀)
    (hjgt : 1 < (σ j).val) (k : Fin n) (hk : i₀.val ≤ k.val) : (σ k.succ).val ≤ k.val := by
  by_contra hlt
  have hle := val_le_coe σ k.succ; simp only [Fin.val_succ] at hle
  have hjle := val_le_coe σ j
  have hik : i₀ < k.succ := by change i₀.val < k.val + 1; omega
  have hj_lt_k : (σ j).val < (σ k.succ).val := by have : j.val < i₀.val := hji; omega
  exact h102 ((hasOccurrence_pat102_iff σ).mpr ⟨j, i₀, k.succ, hji, hik, by omega, hj_lt_k⟩)

private def onesFinset {n : ℕ} (σ : InversionSeq n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (σ i).val = 1

/-- The modified jumping parent map on nonempty inversion sequences (`main.tex:285-293`):
1. Decrement leftmost `1` to `0` if `1` appears without a `> 1` to its left (edge length `0`).
2. Else remove a `1` if `1` appears right of a `> 1` and stays subexceedant (always true in
   `I(102)`) (edge length `1`).
3. Else apply `unpush σ` (standard left-tree parent map, edge length `1`). -/
def jumpingParent010_102 {n : ℕ} (σ : InversionSeq (n + 1)) : TotalInversionSeq :=
  if h1 : (onesFinset σ).Nonempty then
    let i₀ := (onesFinset σ).min' h1
    if ∀ j : Fin (n + 1), j < i₀ → (σ j).val ≤ 1 then ⟨n + 1, setZeroAt σ i₀⟩
    else if hsub : ∀ k : Fin n, i₀.val ≤ k.val → (σ k.succ).val ≤ k.val then
      ⟨n, removeAt σ i₀ hsub⟩
    else ⟨n, unpush σ⟩
  else ⟨n, unpush σ⟩

/-- When `1 ∉ vals σ`, `jumpingParent010_102 σ` coincides with `⟨n, unpush σ⟩`. -/
theorem jumpingParent010_102_of_notMem_one {n : ℕ} {σ : InversionSeq (n + 1)} (h1 : 1 ∉ vals σ) :
    jumpingParent010_102 σ = ⟨n, unpush σ⟩ := by
  dsimp [jumpingParent010_102]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h fun ⟨i, hi⟩ ↦
    h1 (mem_vals.mpr ⟨i, (Finset.mem_filter.mp hi).2⟩)

/-- `jumpingParent010_102` preserves avoidance of `010` and `102`. -/
theorem jumpingParent010_102_avoids {n : ℕ} {σ : InversionSeq (n + 1)}
    (h010 : Avoids σ pat010) (h102 : Avoids σ pat102) :
    Avoids (jumpingParent010_102 σ).2 pat010 ∧ Avoids (jumpingParent010_102 σ).2 pat102 := by
  dsimp [jumpingParent010_102]
  by_cases h1 : (onesFinset σ).Nonempty
  · rw [dite_eq_left h1]
    have hi₀ : (σ ((onesFinset σ).min' h1)).val = 1 :=
      (Finset.mem_filter.mp (Finset.min'_mem _ h1)).2
    by_cases hno : ∀ j : Fin (n + 1), j < (onesFinset σ).min' h1 → (σ j).val ≤ 1
    · rw [ite_eq_left hno]
      exact setZeroAt_avoids h010 h102 hi₀ (fun j hj hj1 ↦ absurd (Finset.min'_le _ j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩)) (not_le_of_gt hj)) hno
    · rw [ite_eq_right hno]
      by_cases hsub : ∀ k : Fin n, ((onesFinset σ).min' h1).val ≤ k.val → (σ k.succ).val ≤ k.val
      · rw [dite_eq_left hsub]
        exact ⟨removeAt_avoids _ hsub h010, removeAt_avoids _ hsub h102⟩
      · exfalso
        push Not at hno; obtain ⟨j, hji, hjgt⟩ := hno
        exact hsub (fun k hk ↦ val_succ_le_of_avoids_pat102 h102 hi₀ hji hjgt k hk)
  · rw [dite_eq_right h1]
    have hnot : 1 ∉ vals σ := fun hmem ↦ by
      obtain ⟨i, hi⟩ := mem_vals.mp hmem
      exact h1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    exact ⟨unpush_avoids_of_notMem_one hnot h010, unpush_avoids_of_notMem_one hnot h102⟩

/-- `jumpingParent010_102` strictly decreases `(n + 1, onesCount σ)` lexicographically. -/
theorem jumpingParent010_102_measure_lt {n : ℕ} (σ : InversionSeq (n + 1)) :
    jumpingMeasure (jumpingParent010_102 σ) < jumpingMeasure ⟨n + 1, σ⟩ := by
  dsimp [jumpingParent010_102]
  by_cases h1 : (onesFinset σ).Nonempty
  · rw [dite_eq_left h1]
    have hi₀ : (σ ((onesFinset σ).min' h1)).val = 1 :=
      (Finset.mem_filter.mp (Finset.min'_mem _ h1)).2
    by_cases hno : ∀ j : Fin (n + 1), j < (onesFinset σ).min' h1 → (σ j).val ≤ 1
    · rw [ite_eq_left hno, jumpingMeasure_def, jumpingMeasure_def, Prod.Lex.lt_iff]
      exact Or.inr ⟨rfl, onesCount_setZeroAt hi₀⟩
    · rw [ite_eq_right hno]
      by_cases hsub : ∀ k : Fin n, ((onesFinset σ).min' h1).val ≤ k.val → (σ k.succ).val ≤ k.val
      · rw [dite_eq_left hsub, jumpingMeasure_def, jumpingMeasure_def, Prod.Lex.lt_iff]
        exact Or.inl (Nat.lt_succ_self n)
      · rw [dite_eq_right hsub, jumpingMeasure_def, jumpingMeasure_def, Prod.Lex.lt_iff]
        exact Or.inl (Nat.lt_succ_self n)
  · rw [dite_eq_right h1, jumpingMeasure_def, jumpingMeasure_def, Prod.Lex.lt_iff]
    exact Or.inl (Nat.lt_succ_self n)

/-- Spot-check of the jumping succession rule `omega010_102` matching `main.tex:300-316`. -/
theorem example_GT_010_102_omega_rules :
    omega010_102.axiomLabel = .C 0 ∧
    omega010_102.children (.C 2) = {(1, .C 3), (0, .B 1 2)} ∧
    omega010_102.children (.B 2 2) = {(1, .P 3 2), (0, .B 1 3)} ∧
    omega010_102.children (.P 2 2) = {(1, .P 3 2), (1, .R 2 3), (0, .L 1)} ∧
    omega010_102.children (.P 2 3) = {(1, .P 3 3), (1, .R 2 4), (0, .L 1), (1, .M 2 3)} ∧
    omega010_102.children (.L 2) = {(1, .P 3 2), (0, .L 1)} ∧
    omega010_102.children (.R 2 3) = {(1, .P 3 3), (1, .R 2 4)} ∧
    omega010_102.children (.M 2 3) = {(1, .P 3 3), (1, .M 2 3)} := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> decide

private theorem jumpingParent_eq_of_eq {n m : ℕ} {σ : InversionSeq (n + 1)} {τ : InversionSeq m}
    (hm : (jumpingParent010_102 σ).1 = m)
    (hv : ∀ i : Fin m, ((jumpingParent010_102 σ).2 (i.cast hm.symm)).val = (τ i).val) :
    jumpingParent010_102 σ = ⟨m, τ⟩ := by
  revert hm hv
  cases jumpingParent010_102 σ with
  | mk k ρ =>
    intro hm hv; dsimp at hm; subst hm
    congr 1; ext i; exact hv i

/-- Verification of representative parent edges from Figure `GT010+102` (`GT_010_102.tex`). -/
theorem example_GT_010_102_parents :
    let s01 : InversionSeq 2 := ofTuple ![0, 1] (by decide)
    let s00 : InversionSeq 2 := ofTuple ![0, 0] (by decide)
    let s011 : InversionSeq 3 := ofTuple ![0, 1, 1] (by decide)
    let s001 : InversionSeq 3 := ofTuple ![0, 0, 1] (by decide)
    let s002 : InversionSeq 3 := ofTuple ![0, 0, 2] (by decide)
    let s012 : InversionSeq 3 := ofTuple ![0, 1, 2] (by decide)
    let s0021 : InversionSeq 4 := ofTuple ![0, 0, 2, 1] (by decide)
    let s0022 : InversionSeq 4 := ofTuple ![0, 0, 2, 2] (by decide)
    let s00212 : InversionSeq 5 := ofTuple ![0, 0, 2, 1, 2] (by decide)
    jumpingParent010_102 s01 = ⟨2, s00⟩ ∧ jumpingParent010_102 s011 = ⟨3, s001⟩ ∧
    jumpingParent010_102 s002 = ⟨2, s01⟩ ∧ jumpingParent010_102 s012 = ⟨3, s002⟩ ∧
    jumpingParent010_102 s0021 = ⟨3, s002⟩ ∧ jumpingParent010_102 s00212 = ⟨4, s0022⟩ := by
  intro s01 s00 s011 s001 s002 s012 s0021 s0022 s00212
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact jumpingParent_eq_of_eq (by decide) (fun i ↦ by fin_cases i <;> decide)

end JumpingTree

/-! ### 3. The class `\mathfrak A` and the `\push` bijection (Proposition 7, Corollary 8) -/

section PushBijection

/-- Membership in `\mathfrak A_n`: `(010, 102)`-avoiding sequences with no entry equal to `1`. -/
def IsAvoid010102NoOne {n : ℕ} (σ : InversionSeq n) : Prop :=
  Avoids σ pat010 ∧ Avoids σ pat102 ∧ 1 ∉ vals σ

@[simp, grind =] theorem isAvoid010102NoOne_iff {n : ℕ} (σ : InversionSeq n) :
    IsAvoid010102NoOne σ ↔ Avoids σ pat010 ∧ Avoids σ pat102 ∧ 1 ∉ vals σ := by rfl

instance instDecidablePredIsAvoid010102NoOne {n : ℕ} :
    DecidablePred (@IsAvoid010102NoOne n) := fun σ ↦
  inferInstanceAs (Decidable (Avoids σ pat010 ∧ Avoids σ pat102 ∧ 1 ∉ vals σ))

/-- The finset `\mathfrak A_n` of size-`n` inversion sequences in `\mathfrak A`. -/
def avoid010102NoOneFinset (n : ℕ) : Finset (InversionSeq n) :=
  Finset.univ.filter IsAvoid010102NoOne

/-- Definitional unfolding of `avoid010102NoOneFinset`. -/
theorem avoid010102NoOneFinset_def (n : ℕ) :
    avoid010102NoOneFinset n = Finset.univ.filter IsAvoid010102NoOne := by rfl

@[simp, grind =] theorem mem_avoid010102NoOneFinset {n : ℕ} {σ : InversionSeq n} :
    σ ∈ avoid010102NoOneFinset n ↔ IsAvoid010102NoOne σ := by
  simp [avoid010102NoOneFinset_def]

/-- Prepends `0` to `σ : InversionSeq n` and increments every positive entry by `1`. -/
def push {n : ℕ} (σ : InversionSeq n) : InversionSeq (n + 1) :=
  Fin.cases 0 (fun i ↦ ⟨if (σ i).val = 0 then 0 else (σ i).val + 1, by
    have hi := val_le_coe σ i; simp only [Fin.val_succ]; split_ifs; all_goals omega⟩)

/-- Definitional unfolding of `push`. -/
theorem push_def {n : ℕ} (σ : InversionSeq n) :
    push σ = Fin.cases 0 (fun i ↦ ⟨if (σ i).val = 0 then 0 else (σ i).val + 1, by
      have hi := val_le_coe σ i; simp only [Fin.val_succ]; split_ifs; all_goals omega⟩) := by rfl

theorem push_zero {n : ℕ} (σ : InversionSeq n) : (push σ 0).val = 0 := by simp [push_def]

@[simp] theorem push_succ {n : ℕ} (σ : InversionSeq n) (i : Fin n) :
    (push σ i.succ).val = if (σ i).val = 0 then 0 else (σ i).val + 1 := by simp [push_def]

@[simp] theorem unpush_push {n : ℕ} (σ : InversionSeq n) : unpush (push σ) = σ := by
  ext i; simp only [val_unpush, push_succ]; split_ifs; all_goals omega

/-- `push` is injective. -/
theorem push_inj {n : ℕ} : Function.Injective (push (n := n)) := fun _ _ h ↦ by
  simpa [unpush_push] using congrArg unpush h

/-- `push σ` never contains the value `1`. -/
theorem one_notMem_vals_push {n : ℕ} (σ : InversionSeq n) : 1 ∉ vals (push σ) := by
  intro hmem; obtain ⟨j, hj⟩ := mem_vals.mp hmem
  cases j using Fin.cases with
  | zero => rw [push_zero] at hj; omega
  | succ i => rw [push_succ] at hj; split_ifs at hj; omega

/-- On any `τ : InversionSeq (n + 1)` with `1 ∉ vals τ`, `push (unpush τ) = τ`. -/
theorem push_unpush {n : ℕ} {τ : InversionSeq (n + 1)} (h1 : 1 ∉ vals τ) :
    push (unpush τ) = τ := by
  ext j
  cases j using Fin.cases with
  | zero => simp [val_zero_eq_zero]
  | succ i =>
    have hne : (τ i.succ).val ≠ 1 := fun h ↦ h1 (mem_vals.mpr ⟨i.succ, h⟩)
    rw [push_succ, val_unpush]; split_ifs; all_goals omega

/-- `push` preserves avoidance of `010`. -/
theorem push_avoids_pat010 {n : ℕ} {σ : InversionSeq n} (h010 : Avoids σ pat010) :
    Avoids (push σ) pat010 := by
  rw [avoids_iff, hasOccurrence_pat010_iff]; rintro ⟨a, b, c, hab, hbc, hac, hba⟩
  cases a using Fin.cases with
  | zero =>
    obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp hab)
    obtain ⟨c', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp (lt_trans hab hbc))
    simp only [push_zero, push_succ] at hac hba
    have hc0 : (σ c').val = 0 := by split_ifs at hac; omega
    have hbpos : 0 < (σ b').val := by split_ifs at hba; all_goals omega
    have := prop010_zeros h010 (Fin.succ_lt_succ_iff.mp hbc) hc0; omega
  | succ a' =>
    obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp (lt_trans a'.succ_pos hab))
    obtain ⟨c', rfl⟩ := Fin.exists_succ_eq.mpr
      (Fin.pos_iff_ne_zero.mp (lt_trans (lt_trans a'.succ_pos hab) hbc))
    simp only [push_succ] at hac hba
    have hac' : (σ a').val = (σ c').val := by split_ifs at hac <;> omega
    have hba' : (σ a').val < (σ b').val := by split_ifs at hba <;> omega
    exact h010 ((hasOccurrence_pat010_iff σ).mpr ⟨a', b', c',
      Fin.succ_lt_succ_iff.mp hab, Fin.succ_lt_succ_iff.mp hbc, hac', hba'⟩)

/-- `push` preserves avoidance of `102`. -/
theorem push_avoids_pat102 {n : ℕ} {σ : InversionSeq n} (h102 : Avoids σ pat102) :
    Avoids (push σ) pat102 := by
  rw [avoids_iff, hasOccurrence_pat102_iff]; rintro ⟨a, b, c, hab, hbc, hba, hac⟩
  cases a using Fin.cases with
  | zero => rw [push_zero] at hba; omega
  | succ a' =>
    obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp (lt_trans a'.succ_pos hab))
    obtain ⟨c', rfl⟩ := Fin.exists_succ_eq.mpr
      (Fin.pos_iff_ne_zero.mp (lt_trans (lt_trans a'.succ_pos hab) hbc))
    simp only [push_succ] at hba hac
    have hba' : (σ b').val < (σ a').val := by split_ifs at hba <;> omega
    have hac' : (σ a').val < (σ c').val := by split_ifs at hac <;> omega
    exact h102 ((hasOccurrence_pat102_iff σ).mpr ⟨a', b', c',
      Fin.succ_lt_succ_iff.mp hab, Fin.succ_lt_succ_iff.mp hbc, hba', hac'⟩)

/-- For `σ ∈ \I_n(010, 102)`, `push σ ∈ \mathfrak A_{n+1}`. -/
theorem isAvoid010102NoOne_push {n : ℕ} {σ : InversionSeq n}
    (h010 : Avoids σ pat010) (h102 : Avoids σ pat102) : IsAvoid010102NoOne (push σ) :=
  ⟨push_avoids_pat010 h010, push_avoids_pat102 h102, one_notMem_vals_push σ⟩

/-- Bijection between `\I_n(010, 102)` and `\mathfrak A_{n+1}`. -/
def pushEquiv (n : ℕ) :
    {σ : InversionSeq n // Avoids σ pat010 ∧ Avoids σ pat102} ≃
      {τ : InversionSeq (n + 1) // IsAvoid010102NoOne τ} where
  toFun s := ⟨push s.1, isAvoid010102NoOne_push s.2.1 s.2.2⟩
  invFun t := ⟨unpush t.1, unpush_avoids_of_notMem_one t.2.2.2 t.2.1,
    unpush_avoids_of_notMem_one t.2.2.2 t.2.2.1⟩
  left_inv s := Subtype.ext (unpush_push s.1)
  right_inv t := Subtype.ext (push_unpush t.2.2.2)

@[simp] theorem pushEquiv_apply {n : ℕ}
    (s : {σ : InversionSeq n // Avoids σ pat010 ∧ Avoids σ pat102}) :
    (pushEquiv n s).1 = push s.1 := by rfl

@[simp] theorem pushEquiv_symm_apply {n : ℕ}
    (t : {τ : InversionSeq (n + 1) // IsAvoid010102NoOne τ}) :
    ((pushEquiv n).symm t).1 = unpush t.1 := by rfl

/-- Fixed-size image characterization of `push`. -/
theorem propImgPush_mem {n : ℕ} (τ : InversionSeq (n + 1)) :
    (∃ σ : InversionSeq n, Avoids σ pat010 ∧ Avoids σ pat102 ∧ push σ = τ) ↔
      IsAvoid010102NoOne τ :=
  ⟨fun ⟨_, h010, h102, h⟩ ↦ h ▸ isAvoid010102NoOne_push h010 h102,
   fun hτ ↦ ⟨unpush τ, unpush_avoids_of_notMem_one hτ.2.2 hτ.1,
     unpush_avoids_of_notMem_one hτ.2.2 hτ.2.1, push_unpush hτ.2.2⟩⟩

/-- Proposition 7 (`propImgPush`, `main.tex:340-347`): the image of `\I(010, 102)` under `push` is
precisely `\mathfrak A \ {ε}`. -/
theorem propImgPush (p : TotalInversionSeq) :
    (∃ q : TotalInversionSeq,
        Avoids q.2 pat010 ∧ Avoids q.2 pat102 ∧ (⟨q.1 + 1, push q.2⟩ : TotalInversionSeq) = p) ↔
      IsAvoid010102NoOne p.2 ∧ p ≠ ⟨0, emptySeq⟩ := by
  rcases p with ⟨m, τ⟩
  cases m with
  | zero =>
    constructor
    · rintro ⟨_, _, _, h⟩; exact absurd (congrArg Sigma.fst h) (Nat.succ_ne_zero _)
    · rintro ⟨_, hne⟩; have hτ := eq_emptySeq τ; subst hτ; exact absurd rfl hne
  | succ n =>
    have hne : (⟨n + 1, τ⟩ : TotalInversionSeq) ≠ ⟨0, emptySeq⟩ := fun h ↦
      Nat.succ_ne_zero n (congrArg Sigma.fst h)
    simp only [hne, ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨⟨k, σ⟩, h010, h102, hmk⟩
      have hk : k = n := Nat.succ.inj (congrArg Sigma.fst hmk); subst hk
      have hσ : push σ = τ := by cases hmk; rfl
      exact (propImgPush_mem τ).mp ⟨σ, h010, h102, hσ⟩
    · intro hτ; obtain ⟨σ, h010, h102, hσ⟩ := (propImgPush_mem τ).mpr hτ
      exact ⟨⟨n, σ⟩, h010, h102, by simp [hσ]⟩

/-- Corollary 8 (`corolPushBijection`, `main.tex:349-354`):
`|\I_n(010, 102)| = |\mathfrak A_{n+1}|`. -/
theorem corolPushBijection (n : ℕ) :
    (Finset.univ.filter fun σ : InversionSeq n ↦ Avoids σ pat010 ∧ Avoids σ pat102).card =
      (avoid010102NoOneFinset (n + 1)).card := by
  rw [avoid010102NoOneFinset_def, ← Fintype.card_coe, ← Fintype.card_coe]
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Fintype.card_congr (pushEquiv n)

end PushBijection

/-! ### 4. Active sites and Proposition 9 (`\Sites`, `propSitesA`, Section 4.2) -/

section ActiveSites

/-- Inserts `1` at `0`-based index `p` (`1 ≤ p ≤ n`, `1`-based position `p + 1 ∈ [2, n + 1]`). -/
def insertOne {n : ℕ} (σ : InversionSeq n) (p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) :
    InversionSeq (n + 1) :=
  fun j ↦
    if hlt : j.val < p then
      ⟨(σ ⟨j.val, lt_of_lt_of_le hlt hpn⟩).val,
        by have h := val_le_coe σ ⟨j.val, lt_of_lt_of_le hlt hpn⟩; dsimp at h; omega⟩
    else if j.val = p then ⟨1, by omega⟩
    else ⟨(σ ⟨j.val - 1, by omega⟩).val,
      by have h := val_le_coe σ ⟨j.val - 1, by omega⟩; dsimp at h; omega⟩

/-- Definitional unfolding of `insertOne`. -/
theorem insertOne_def {n : ℕ} (σ : InversionSeq n) (p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) :
    insertOne σ p hp hpn = fun j : Fin (n + 1) ↦
      if hlt : j.val < p then
        ⟨(σ ⟨j.val, lt_of_lt_of_le hlt hpn⟩).val,
          by have h := val_le_coe σ ⟨j.val, lt_of_lt_of_le hlt hpn⟩; dsimp at h; omega⟩
      else if j.val = p then ⟨1, by omega⟩
      else ⟨(σ ⟨j.val - 1, by omega⟩).val,
        by have h := val_le_coe σ ⟨j.val - 1, by omega⟩; dsimp at h; omega⟩ := by rfl

@[simp] theorem insertOne_lt {n : ℕ} (σ : InversionSeq n) {p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {j : Fin (n + 1)} (hj : j.val < p) :
    (insertOne σ p hp hpn j).val = (σ ⟨j.val, lt_of_lt_of_le hj hpn⟩).val := by
  dsimp [insertOne]; split_ifs; rfl

@[simp] theorem insertOne_eq {n : ℕ} (σ : InversionSeq n) {p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {j : Fin (n + 1)} (hj : j.val = p) : (insertOne σ p hp hpn j).val = 1 := by
  dsimp [insertOne]; split_ifs
  · omega
  · rfl

@[simp] theorem insertOne_gt {n : ℕ} (σ : InversionSeq n) {p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {j : Fin (n + 1)} (hj : p < j.val) :
    (insertOne σ p hp hpn j).val = (σ ⟨j.val - 1, by omega⟩).val := by
  dsimp [insertOne]; split_ifs
  · omega
  · omega
  · rfl

@[simp] theorem insertOne_succAbove {n : ℕ} (σ : InversionSeq n) {p : ℕ} (hp : 1 ≤ p)
    (hpn : p ≤ n) (k : Fin n) :
    (insertOne σ p hp hpn (Fin.succAbove ⟨p, Nat.lt_succ_of_le hpn⟩ k)).val = (σ k).val := by
  by_cases hk : k.val < p
  · rw [Fin.succAbove_of_castSucc_lt _ k hk, insertOne_lt σ hp hpn hk]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ k (Fin.not_lt.mp hk),
      insertOne_gt σ hp hpn (by simp only [Fin.val_succ]; omega)]; rfl

/-- The finset `\Sites(σ)` of active sites of `σ : InversionSeq n`, indexed by `0`-based
insertion position `p ∈ [1, n]` (`1`-based position `p + 1 ∈ [2, n + 1]`). -/
def sites {n : ℕ} (σ : InversionSeq n) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun p ↦
    if h : 1 ≤ p ∧ p ≤ n then
      Avoids (insertOne σ p h.1 h.2) pat010 ∧ Avoids (insertOne σ p h.1 h.2) pat102
    else False

/-- Definitional unfolding of `sites`. -/
theorem sites_def {n : ℕ} (σ : InversionSeq n) :
    sites σ = (Finset.Icc 1 n).filter fun p ↦
      if h : 1 ≤ p ∧ p ≤ n then
        Avoids (insertOne σ p h.1 h.2) pat010 ∧ Avoids (insertOne σ p h.1 h.2) pat102
      else False := by rfl

/-- Membership characterization of `sites σ`. -/
theorem mem_sites {n : ℕ} {σ : InversionSeq n} {p : ℕ} :
    p ∈ sites σ ↔ ∃ h : 1 ≤ p ∧ p ≤ n,
      Avoids (insertOne σ p h.1 h.2) pat010 ∧ Avoids (insertOne σ p h.1 h.2) pat102 := by
  rw [sites_def, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨hp, hc⟩ ↦ ⟨hp, by simpa [hp] using hc⟩, fun ⟨hp, hc⟩ ↦ ⟨hp, by simpa [hp] using hc⟩⟩

@[simp] theorem sites_emptySeq : sites emptySeq = ∅ := by simp [sites_def]

/-- Proposition 9 (`propSitesA`, index-pair form, `main.tex:362-368`). -/
theorem propSitesA {n : ℕ} (hn : 1 ≤ n) {σ : InversionSeq n} (hσ : IsAvoid010102NoOne σ)
    (p : ℕ) :
    p ∈ sites σ ↔
      (zeros σ).card ≤ p ∧ p ≤ n ∧
        ∀ j₁ j₂ : Fin n, (zeros σ).card ≤ j₁.val → j₁.val < p → p ≤ j₂.val →
          (σ j₂).val ≤ (σ j₁).val := by
  have hz_pos : 1 ≤ (zeros σ).card := Finset.card_pos.mpr ⟨⟨0, hn⟩, by
    rw [mem_zeros]; have h := val_le_coe σ ⟨0, hn⟩; change (σ ⟨0, hn⟩).val ≤ 0 at h; omega⟩
  have h1' : ∀ j : Fin n, (σ j).val ≠ 1 := fun j hj ↦ hσ.2.2 (mem_vals.mpr ⟨j, hj⟩)
  rw [mem_sites]
  constructor
  · rintro ⟨⟨hp1, hpn⟩, h010τ, h102τ⟩
    have hzp : (zeros σ).card ≤ p := by
      by_contra hpz
      have hlt : p < (zeros σ).card := Nat.lt_of_not_le hpz
      have hzn : (zeros σ).card ≤ n := by simpa using Finset.card_le_univ (zeros σ)
      have ha0 : (insertOne σ p hp1 hpn ⟨0, Nat.succ_pos n⟩).val = 0 := by
        rw [insertOne_lt σ hp1 hpn (by dsimp; omega)]
        have h := val_le_coe σ ⟨0, lt_of_lt_of_le hp1 hpn⟩
        change (σ ⟨0, lt_of_lt_of_le hp1 hpn⟩).val ≤ 0 at h
        have heq : (⟨(⟨0, Nat.succ_pos n⟩ : Fin (n + 1)).val,
            lt_of_lt_of_le (by dsimp; omega) hpn⟩ : Fin n) = ⟨0, lt_of_lt_of_le hp1 hpn⟩ := rfl
        rw [heq]; omega
      have hb1 : (insertOne σ p hp1 hpn ⟨p, Nat.lt_succ_of_le hpn⟩).val = 1 :=
        insertOne_eq σ hp1 hpn (j := ⟨p, Nat.lt_succ_of_le hpn⟩) rfl
      have hc0 : (insertOne σ p hp1 hpn ⟨p + 1, by omega⟩).val = 0 := by
        rw [insertOne_gt σ hp1 hpn (Nat.lt_succ_self p)]
        exact (val_eq_zero_iff_lt_card_zeros hσ.1 ⟨p, lt_of_lt_of_le hlt hzn⟩).mpr hlt
      exact h010τ ((hasOccurrence_pat010_iff _).mpr ⟨⟨0, Nat.succ_pos n⟩,
        ⟨p, Nat.lt_succ_of_le hpn⟩, ⟨p + 1, by omega⟩, hp1, Nat.lt_succ_self p,
        by omega, by omega⟩)
    refine ⟨hzp, hpn, fun j₁ j₂ hj₁z hj₁p hj₂p ↦ ?_⟩; by_contra hlt
    have hj₁_pos := pos_of_card_zeros_le hσ.1 hj₁z; have hj₁_ne := h1' j₁
    have ha_val : (insertOne σ p hp1 hpn ⟨j₁.val, by omega⟩).val = (σ j₁).val :=
      insertOne_lt σ hp1 hpn hj₁p
    have hb_val : (insertOne σ p hp1 hpn ⟨p, Nat.lt_succ_of_le hpn⟩).val = 1 :=
      insertOne_eq σ hp1 hpn (j := ⟨p, Nat.lt_succ_of_le hpn⟩) rfl
    have hc_val : (insertOne σ p hp1 hpn ⟨j₂.val + 1, by omega⟩).val = (σ j₂).val :=
      insertOne_gt σ hp1 hpn (Nat.lt_succ_of_le hj₂p)
    exact h102τ ((hasOccurrence_pat102_iff _).mpr ⟨⟨j₁.val, by omega⟩,
      ⟨p, Nat.lt_succ_of_le hpn⟩, ⟨j₂.val + 1, by omega⟩, hj₁p, Nat.lt_succ_of_le hj₂p,
      by omega, by omega⟩)
  · rintro ⟨hzp, hpn, hord⟩
    have hp1 : 1 ≤ p := le_trans hz_pos hzp
    let q : Fin (n + 1) := ⟨p, Nat.lt_succ_of_le hpn⟩
    have hq_val : (insertOne σ p hp1 hpn q).val = 1 := insertOne_eq σ hp1 hpn (j := q) rfl
    have hsucc : ∀ k : Fin n, (insertOne σ p hp1 hpn (q.succAbove k)).val = (σ k).val :=
      insertOne_succAbove σ hp1 hpn
    refine ⟨⟨hp1, hpn⟩, ?_, ?_⟩
    · rw [avoids_iff, hasOccurrence_pat010_iff]; rintro ⟨a, b, c, hab, hbc, hac, hba⟩
      by_cases haq : a = q
      · obtain ⟨c', hc'⟩ := Fin.exists_succAbove_eq (ne_of_gt (lt_trans hab hbc))
        rw [haq] at hc' hac; rw [hq_val, ← hc', hsucc] at hac; exact h1' c' hac.symm
      · by_cases hcq : c = q
        · obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq (ne_of_lt (lt_trans hab hbc))
          rw [hcq] at ha' hac; rw [hq_val, ← ha', hsucc] at hac; exact h1' a' hac
        · by_cases hbq : b = q
          · have hcp : p < c.val := by rw [hbq] at hbc; exact hbc
            rw [hbq, hq_val] at hba
            rw [insertOne_gt σ hp1 hpn hcp] at hac
            have := (val_eq_zero_iff_lt_card_zeros hσ.1 ⟨c.val - 1, by omega⟩).mp (by omega)
            dsimp at this; omega
          · obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq haq
            obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hbq
            obtain ⟨c', hc'⟩ := Fin.exists_succAbove_eq hcq
            rw [← ha', ← hb'] at hab hba; rw [← hb', ← hc'] at hbc
            rw [← ha', ← hc'] at hac
            rw [Fin.succAbove_lt_succAbove_iff] at hab hbc; rw [hsucc, hsucc] at hac hba
            exact hσ.1 ((hasOccurrence_pat010_iff σ).mpr ⟨a', b', c', hab, hbc, hac, hba⟩)
    · rw [avoids_iff, hasOccurrence_pat102_iff]; rintro ⟨a, b, c, hab, hbc, hba, hac⟩
      by_cases haq : a = q
      · have hbp : p < b.val := by rw [haq] at hab; exact hab
        rw [haq, hq_val, insertOne_gt σ hp1 hpn hbp] at hba
        have := (val_eq_zero_iff_lt_card_zeros hσ.1 ⟨b.val - 1, by omega⟩).mp (by omega)
        dsimp at this; omega
      · by_cases hcq : c = q
        · rw [hcq, hq_val] at hac; omega
        · by_cases hbq : b = q
          · have hap : a.val < p := by rw [hbq] at hab; exact hab
            have hcp : p < c.val := by rw [hbq] at hbc; exact hbc
            let j₁ : Fin n := ⟨a.val, lt_of_lt_of_le hap hpn⟩
            let j₂ : Fin n := ⟨c.val - 1, by omega⟩
            rw [hbq, hq_val, insertOne_lt σ hp1 hpn hap] at hba
            rw [insertOne_lt σ hp1 hpn hap, insertOne_gt σ hp1 hpn hcp] at hac
            have hj₁z : (zeros σ).card ≤ j₁.val := by
              by_contra hlt
              have h0 := (val_eq_zero_iff_lt_card_zeros hσ.1 j₁).mpr (Nat.lt_of_not_le hlt)
              dsimp [j₁] at h0; omega
            have hle := hord j₁ j₂ hj₁z hap (by dsimp [j₂]; omega)
            dsimp [j₁, j₂] at hle hac; omega
          · obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq haq
            obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hbq
            obtain ⟨c', hc'⟩ := Fin.exists_succAbove_eq hcq
            rw [← ha', ← hb'] at hab hba; rw [← hb', ← hc'] at hbc
            rw [← ha', ← hc'] at hac
            rw [Fin.succAbove_lt_succAbove_iff] at hab hbc; rw [hsucc, hsucc] at hba hac
            exact hσ.2.1 ((hasOccurrence_pat102_iff σ).mpr ⟨a', b', c', hab, hbc, hba, hac⟩)

/-- `WithTop ℕ`-valued minimum of `(σ_j)_{j ∈ [a, b)}`, defaulting to `⊤` (`+∞`) when empty. -/
def sliceMin {n : ℕ} (σ : InversionSeq n) (a b : ℕ) : WithTop ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ a ≤ j.val ∧ j.val < b).inf
    (fun j ↦ ((σ j).val : WithTop ℕ))

/-- Definitional unfolding of `sliceMin`. -/
theorem sliceMin_def {n : ℕ} (σ : InversionSeq n) (a b : ℕ) : sliceMin σ a b =
    (Finset.univ.filter fun j : Fin n ↦ a ≤ j.val ∧ j.val < b).inf
      (fun j ↦ ((σ j).val : WithTop ℕ)) := by rfl

/-- `WithBot ℤ`-valued maximum of `(σ_j)_{j ∈ [a, b)}`, defaulting to `⊥` (`-∞`) when empty. -/
def sliceMax {n : ℕ} (σ : InversionSeq n) (a b : ℕ) : WithBot ℤ :=
  (Finset.univ.filter fun j : Fin n ↦ a ≤ j.val ∧ j.val < b).sup
    (fun j ↦ (((σ j).val : ℤ) : WithBot ℤ))

/-- Definitional unfolding of `sliceMax`. -/
theorem sliceMax_def {n : ℕ} (σ : InversionSeq n) (a b : ℕ) : sliceMax σ a b =
    (Finset.univ.filter fun j : Fin n ↦ a ≤ j.val ∧ j.val < b).sup
      (fun j ↦ (((σ j).val : ℤ) : WithBot ℤ)) := by rfl

private theorem sliceMin_attained {n : ℕ} {σ : InversionSeq n} {a b m : ℕ}
    (h : sliceMin σ a b = (m : WithTop ℕ)) :
    (∃ j : Fin n, a ≤ j.val ∧ j.val < b ∧ (σ j).val = m) ∧
      ∀ j : Fin n, a ≤ j.val → j.val < b → m ≤ (σ j).val := by
  let S := Finset.univ.filter fun j : Fin n ↦ a ≤ j.val ∧ j.val < b
  rw [sliceMin_def] at h
  have hne : S.Nonempty := by
    by_contra hem
    change S.inf (fun j ↦ ((σ j).val : WithTop ℕ)) = _ at h
    rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.inf_empty] at h
    exact WithTop.top_ne_coe h
  obtain ⟨j₀, hj₀S, hj₀min⟩ := S.exists_min_image (fun j : Fin n ↦ (σ j).val) hne
  have hinf : S.inf (fun j ↦ ((σ j).val : WithTop ℕ)) = ((σ j₀).val : WithTop ℕ) :=
    le_antisymm (Finset.inf_le hj₀S) (Finset.le_inf fun j hj ↦ WithTop.coe_le_coe.mpr (hj₀min j hj))
  have hm : (σ j₀).val = m := WithTop.coe_injective (hinf.symm.trans h)
  have hj₀ := (Finset.mem_filter.mp hj₀S).2
  exact ⟨⟨j₀, hj₀.1, hj₀.2, hm⟩, fun j hja hjb ↦
    hm ▸ hj₀min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hja, hjb⟩)⟩

private theorem sliceMax_attained {n : ℕ} {σ : InversionSeq n} {a b : ℕ} {m : ℤ}
    (h : sliceMax σ a b = (m : WithBot ℤ)) :
    (∃ j : Fin n, a ≤ j.val ∧ j.val < b ∧ ((σ j).val : ℤ) = m) ∧
      ∀ j : Fin n, a ≤ j.val → j.val < b → ((σ j).val : ℤ) ≤ m := by
  let S := Finset.univ.filter fun j : Fin n ↦ a ≤ j.val ∧ j.val < b
  rw [sliceMax_def] at h
  have hne : S.Nonempty := by
    by_contra hem
    change S.sup (fun j ↦ (((σ j).val : ℤ) : WithBot ℤ)) = _ at h
    rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.sup_empty] at h
    exact WithBot.bot_ne_coe h
  obtain ⟨j₀, hj₀S, hj₀max⟩ := S.exists_max_image (fun j : Fin n ↦ ((σ j).val : ℤ)) hne
  have hsup : S.sup (fun j ↦ (((σ j).val : ℤ) : WithBot ℤ)) = (((σ j₀).val : ℤ) : WithBot ℤ) :=
    le_antisymm (Finset.sup_le fun j hj ↦ WithBot.coe_le_coe.mpr (hj₀max j hj))
      (Finset.le_sup (f := fun j : Fin n ↦ (((σ j).val : ℤ) : WithBot ℤ)) hj₀S)
  have hm : ((σ j₀).val : ℤ) = m := WithBot.coe_injective (hsup.symm.trans h)
  have hj₀ := (Finset.mem_filter.mp hj₀S).2
  exact ⟨⟨j₀, hj₀.1, hj₀.2, hm⟩, fun j hja hjb ↦
    hm ▸ hj₀max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hja, hjb⟩)⟩

/-- Proposition 9 (`propSitesA`, `WithTop (WithBot ℤ)` `inf ≥ sup` formulation matching
`main.tex:364`). -/
theorem propSitesA_inf_ge_sup {n : ℕ} (hn : 1 ≤ n) {σ : InversionSeq n}
    (hσ : IsAvoid010102NoOne σ) (p : ℕ) :
    p ∈ sites σ ↔
      (zeros σ).card ≤ p ∧ p ≤ n ∧
        (sliceMax σ p n : WithTop (WithBot ℤ)) ≤
          (sliceMin σ (zeros σ).card p).map (fun x : ℕ ↦ ((x : ℤ) : WithBot ℤ)) := by
  rw [propSitesA hn hσ p]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  cases hmin : sliceMin σ (zeros σ).card p with
  | top =>
    simp only [WithTop.map_top, le_top, iff_true]
    intro j₁ _ hj₁z hj₁p _
    have hle : sliceMin σ (zeros σ).card p ≤ ((σ j₁).val : WithTop ℕ) :=
      Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁z, hj₁p⟩)
    rw [hmin] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top _))
  | coe m₁ =>
    cases hmax : sliceMax σ p n with
    | bot =>
      simp only [WithTop.map_coe, WithTop.coe_le_coe, bot_le, iff_true]
      intro _ j₂ _ _ hj₂p
      have hle : (((σ j₂).val : ℤ) : WithBot ℤ) ≤ sliceMax σ p n :=
        Finset.le_sup (f := fun j ↦ (((σ j).val : ℤ) : WithBot ℤ))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hj₂p, j₂.isLt⟩)
      rw [hmax] at hle; exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe _))
    | coe m₂ =>
      simp only [WithTop.map_coe, WithTop.coe_le_coe, WithBot.coe_le_coe]
      obtain ⟨⟨j₁₀, hj₁₀z, hj₁₀p, hj₁₀val⟩, hm₁le⟩ := sliceMin_attained hmin
      obtain ⟨⟨j₂₀, hj₂₀p, _, hj₂₀val⟩, hm₂ge⟩ := sliceMax_attained hmax
      refine ⟨fun h ↦ by have := h j₁₀ j₂₀ hj₁₀z hj₁₀p hj₂₀p; omega,
        fun h j₁ j₂ hj₁z hj₁p hj₂p ↦ ?_⟩
      have := hm₁le j₁ hj₁z hj₁p; have := hm₂ge j₂ hj₂p j₂.isLt; omega

/-- Proposition 9 (`propSitesA`, empty-guarded `WithTop ℕ` / `WithBot ℤ` formulation). -/
theorem propSitesA_slice_guarded {n : ℕ} (hn : 1 ≤ n) {σ : InversionSeq n}
    (hσ : IsAvoid010102NoOne σ) (p : ℕ) :
    p ∈ sites σ ↔
      (zeros σ).card ≤ p ∧ p ≤ n ∧
        ∀ m₁ : ℕ, sliceMin σ (zeros σ).card p = (m₁ : WithTop ℕ) →
          ∀ m₂ : ℤ, sliceMax σ p n = (m₂ : WithBot ℤ) → m₂ ≤ (m₁ : ℤ) := by
  rw [propSitesA_inf_ge_sup hn hσ p]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  cases hmin : sliceMin σ (zeros σ).card p with
  | top => simp
  | coe m₁ =>
    cases hmax : sliceMax σ p n with
    | bot => simp
    | coe m₂ =>
      simp only [WithTop.map_coe, WithTop.coe_le_coe, WithBot.coe_le_coe]
      exact ⟨fun h _ hm₁ _ hm₂ ↦ by
          rcases WithTop.coe_injective hm₁ with rfl
          rcases WithBot.coe_injective hm₂ with rfl; exact h,
        fun h ↦ h m₁ rfl m₂ rfl⟩

/-- For `n ≥ 1` and `σ ∈ \mathfrak A_n`, `|(Zeros σ)|` is always an active site. -/
theorem card_zeros_mem_sites {n : ℕ} (hn : 1 ≤ n) {σ : InversionSeq n}
    (hσ : IsAvoid010102NoOne σ) : (zeros σ).card ∈ sites σ := by
  rw [propSitesA hn hσ]
  exact ⟨le_rfl, by simpa using Finset.card_le_univ (zeros σ), fun _ _ hj₁z hj₁p _ ↦ by omega⟩

/-- For `n ≥ 1` and `σ ∈ \mathfrak A_n`, `n` is always an active site. -/
theorem length_mem_sites {n : ℕ} (hn : 1 ≤ n) {σ : InversionSeq n}
    (hσ : IsAvoid010102NoOne σ) : n ∈ sites σ := by
  rw [propSitesA hn hσ]
  exact ⟨by simpa using Finset.card_le_univ (zeros σ), le_rfl, fun _ j₂ _ _ hj₂p ↦ by omega⟩

/-- For `n ≥ 1` and `σ ∈ \mathfrak A_n`, `sites σ ⊆ Finset.Icc (zeros σ).card n`. -/
theorem sites_subset_Icc {n : ℕ} (hn : 1 ≤ n) {σ : InversionSeq n}
    (hσ : IsAvoid010102NoOne σ) : sites σ ⊆ Finset.Icc (zeros σ).card n := fun _ hp ↦ by
  rw [propSitesA hn hσ] at hp; exact Finset.mem_Icc.mpr ⟨hp.1, hp.2.1⟩

/-- Every non-constant `σ ∈ \mathfrak A_n` (`|(Zeros σ)| < n`) has at least two active sites. -/
theorem two_le_card_sites {n : ℕ} (hn : 1 ≤ n) {σ : InversionSeq n}
    (hσ : IsAvoid010102NoOne σ) (hlt : (zeros σ).card < n) : 2 ≤ (sites σ).card := by
  have hsub : {(zeros σ).card, n} ⊆ sites σ := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact card_zeros_mem_sites hn hσ
    · exact length_mem_sites hn hσ
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_pair (ne_of_lt hlt)] at hcard

end ActiveSites

end Papers.arxiv_2411_05726
