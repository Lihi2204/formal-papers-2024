module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Abbe, Colin Sandon, Vladyslav
   Shashkov, Maryna Viazovska, "Polynomial Freiman-Ruzsa, Reed-Muller codes and Shannon
   capacity", arXiv:2411.13493 (v1), https://arxiv.org/abs/2411.13493. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.EntropicRuzsa
public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction
public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.Hamming

import TauCeti.InformationTheory.Hamming
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Reed–Muller Code Setup, Binary Symmetric Channel Entropies, and General Linear Symmetries

Foundational definitions, bridges to `TauCeti.reedMullerCode` and `TauCeti.reedMullerQuotient`,
BSC noise and conditional entropy calculus (`Additive.pmfCondEnt`, `Additive.uniformSubgroupPMF`),
maximum-likelihood error bounds, compact layer-entropy identities, and
$\mathrm{GL}_m(\mathbb{F}_2)$ symmetries (`prop:automorph`, `corr:automorph`,
`weighted_noise_invariance`) from `arXiv:2411.13493v1` (Sections 1, 2, 5.1, and 6.1.1).

## Main declarations

- **Layers and projections**: `layerSet`, `layerSetLE`, `layerSetGT`, `inclVec`, `projVec`,
  `inclFull`, `projFull`, `splitEquiv`, `inclFull_le_add_inclFull_gt`.
- **Reed–Muller bridge**: `finsetEquivReducedExp`, `layerSetLEEquivReducedExpLE`,
  `layerSetEquivReducedExpOfSum`, `monomialEval`, `rmEncoder`, `range_rmEncoder_comp_inclFull`,
  `rmQuotientEquiv`, `rmQuotientEquiv_apply`, `rmQuotientEquiv_symm_mk`.
- **BSC, entropy, and error bounds**: `bernoulliZMod2`, `bscNoisePMF`,
  `bscNoisePMF_toReal_eq_pow_hammingNorm`, `bscNoisePMF_map_perm`, `binEntBase2`,
  `errProb`, `condErrProb`, `errProb_le_pmfEntropyBase_two`, `condErrProb_le_pmfCondEnt`,
  `codeChannelJointPMF`, `codeCondEntropy`, `bitErrorProbAt`, `bitErrorProb`, `blockErrorProb`,
  `codeRate`, `AchievesWeakCapacity`, `AchievesStrongCapacity`.
- **Layer entropies**: `rmNoisePMF`, `rmFullJointPMF`, `rmLayerCumEntropy`, `rmLayerEntropy`,
  `rmLayerAvgEntropy`, `rmLayerCumEntropy_neg`, `rmLayerCumEntropy_ge`, `rmLayerCumEntropy_sub`,
  `rmLayerCumEntropy_bounds`, `rmLayerEntropy_eq_fullJoint`, `rmLayerCumEntropy_eq_fullJoint`,
  `codeCondEntropy_reedMullerCode`.
- **General linear symmetries**: `glTranspose`, `gEval`, `gCoef`, `gCoefLE`, `gCoefGT`, `gCoefR`,
  `gCoefRHom`, `piZeroGT`, `piGT`, `rmQuotientEquiv_gCoefR`, `rmNoisePMF_map_gCoef`,
  `rmNoisePMF_gt_apply_gCoefGT`, `rmNoisePMF_layer_gt_apply_gCoef`,
  `rmNoisePMF_cond_layer_apply_gCoef`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix Submodule
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2411_13493

/-! ### 1. Layer sets, inclusions, and projections -/

section LayerSets

/-- Subsets of `Fin m` of exact cardinality `r`, corresponding to $\binom{[m]}{r}$. -/
def layerSet (m r : ℕ) : Finset (Finset (Fin m)) := Finset.powersetCard r Finset.univ

theorem layerSet_def (m r : ℕ) : layerSet m r = Finset.powersetCard r Finset.univ := (rfl)

@[simp, grind =] theorem mem_layerSet_iff {m r : ℕ} {S : Finset (Fin m)} :
    S ∈ layerSet m r ↔ S.card = r := by simp [layerSet]

@[simp] theorem card_layerSet (m r : ℕ) : #(layerSet m r) = Nat.choose m r := by simp [layerSet]

/-- Subsets of `Fin m` of cardinality at most `r : ℤ`, corresponding to $\binom{[m]}{\le r}$. -/
def layerSetLE (m : ℕ) (r : ℤ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun S ↦ (S.card : ℤ) ≤ r

theorem layerSetLE_def (m : ℕ) (r : ℤ) :
    layerSetLE m r = Finset.univ.filter fun S ↦ (S.card : ℤ) ≤ r := (rfl)

@[simp, grind =] theorem mem_layerSetLE_iff {m : ℕ} {r : ℤ} {S : Finset (Fin m)} :
    S ∈ layerSetLE m r ↔ (S.card : ℤ) ≤ r := by simp [layerSetLE]

theorem layerSetLE_mono {m : ℕ} {r₁ r₂ : ℤ} (h : r₁ ≤ r₂) : layerSetLE m r₁ ⊆ layerSetLE m r₂ :=
  fun _ hS ↦ mem_layerSetLE_iff.mpr ((mem_layerSetLE_iff.mp hS).trans h)

theorem layerSet_subset_layerSetLE (m r : ℕ) : layerSet m r ⊆ layerSetLE m (r : ℤ) :=
  fun _ hS ↦ mem_layerSetLE_iff.mpr (by rw [mem_layerSet_iff.mp hS])

theorem layerSetLE_of_neg {m : ℕ} {r : ℤ} (hr : r < 0) : layerSetLE m r = ∅ := by
  ext S; simp only [mem_layerSetLE_iff, Finset.notMem_empty, iff_false]; omega

theorem layerSetLE_of_ge {m : ℕ} {r : ℤ} (hr : (m : ℤ) ≤ r) : layerSetLE m r = Finset.univ := by
  ext S; have hle : S.card ≤ m := by simpa using Finset.card_le_univ S
  simp only [mem_layerSetLE_iff, Finset.mem_univ, iff_true]; omega

/-- Cardinality of `layerSetLE m r` as a sum of binomial coefficients. -/
theorem card_layerSetLE (m : ℕ) (r : ℤ) :
    #(layerSetLE m r) =
      ∑ i ∈ (Finset.range (m + 1)).filter (fun (i : ℕ) ↦ (i : ℤ) ≤ r), Nat.choose m i := by
  have hmaps : ∀ S ∈ layerSetLE m r,
      S.card ∈ (Finset.range (m + 1)).filter fun (i : ℕ) ↦ (i : ℤ) ≤ r := fun S hS ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)), mem_layerSetLE_iff.mp hS⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [show (layerSetLE m r).filter (fun S ↦ S.card = i) = layerSet m i by
    ext S; simp only [Finset.mem_filter, mem_layerSetLE_iff, mem_layerSet_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hi).2, h⟩⟩, card_layerSet]

/-- Subsets of `Fin m` of cardinality strictly greater than `r : ℤ`. -/
def layerSetGT (m : ℕ) (r : ℤ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun S ↦ r < (S.card : ℤ)

theorem layerSetGT_def (m : ℕ) (r : ℤ) :
    layerSetGT m r = Finset.univ.filter fun S ↦ r < (S.card : ℤ) := (rfl)
@[simp, grind =] theorem mem_layerSetGT_iff {m : ℕ} {r : ℤ} {S : Finset (Fin m)} :
    S ∈ layerSetGT m r ↔ r < (S.card : ℤ) := by simp [layerSetGT]
theorem disjoint_layerSetLE_layerSetGT (m : ℕ) (r : ℤ) :
    Disjoint (layerSetLE m r) (layerSetGT m r) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := mem_layerSetLE_iff.mp h1; have := mem_layerSetGT_iff.mp h2; omega
theorem layerSetLE_union_layerSetGT (m : ℕ) (r : ℤ) :
    layerSetLE m r ∪ layerSetGT m r = Finset.univ := by
  ext S; simp only [Finset.mem_union, mem_layerSetLE_iff, mem_layerSetGT_iff, Finset.mem_univ,
    iff_true]; omega
theorem disjoint_layerSetLE_pred_layerSet (m r : ℕ) :
    Disjoint (layerSetLE m ((r : ℤ) - 1)) (layerSet m r) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := mem_layerSetLE_iff.mp h1; have := mem_layerSet_iff.mp h2; omega
theorem disjoint_layerSet_layerSetGT (m r : ℕ) :
    Disjoint (layerSet m r) (layerSetGT m (r : ℤ)) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := mem_layerSet_iff.mp h1; have := mem_layerSetGT_iff.mp h2; omega
theorem layerSetLE_pred_union_layerSet (m r : ℕ) :
    layerSetLE m ((r : ℤ) - 1) ∪ layerSet m r = layerSetLE m (r : ℤ) := by
  ext S; simp only [Finset.mem_union, mem_layerSetLE_iff, mem_layerSet_iff]; omega
theorem layerSetGT_pred_eq_union (m r : ℕ) :
    layerSetGT m ((r : ℤ) - 1) = layerSet m r ∪ layerSetGT m (r : ℤ) := by
  ext S; simp only [Finset.mem_union, mem_layerSetGT_iff, mem_layerSet_iff]; omega

/-- Zero-extension inclusion $\mathrm{incl}_{S_1, S_2} : \mathbb{F}_2^{S_1} \to \mathbb{F}_2^{S_2}$
for $S_1 \subseteq S_2$. -/
def inclVec {α : Type*} [DecidableEq α] {S₁ S₂ : Finset α} (_ : S₁ ⊆ S₂) :
    (S₁ → ZMod 2) →ₗ[ZMod 2] (S₂ → ZMod 2) where
  toFun x s := if hs : s.1 ∈ S₁ then x ⟨s.1, hs⟩ else 0
  map_add' x y := by ext s; by_cases hs : s.1 ∈ S₁ <;> simp [hs]
  map_smul' c x := by ext s; by_cases hs : s.1 ∈ S₁ <;> simp [hs]

@[simp, grind =] theorem inclVec_apply {α : Type*} [DecidableEq α] {S₁ S₂ : Finset α}
    (h : S₁ ⊆ S₂) (x : S₁ → ZMod 2) (s : S₂) :
    inclVec h x s = if hs : s.1 ∈ S₁ then x ⟨s.1, hs⟩ else 0 := (rfl)

/-- Coordinate projection $\mathrm{proj}_{S_2, S_1} : \mathbb{F}_2^{S_2} \to \mathbb{F}_2^{S_1}$
for $S_1 \subseteq S_2$. -/
def projVec {α : Type*} {S₁ S₂ : Finset α} (h : S₁ ⊆ S₂) :
    (S₂ → ZMod 2) →ₗ[ZMod 2] (S₁ → ZMod 2) where
  toFun x s := x ⟨s.1, h s.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem projVec_apply {α : Type*} {S₁ S₂ : Finset α} (h : S₁ ⊆ S₂)
    (x : S₂ → ZMod 2) (s : S₁) : projVec h x s = x ⟨s.1, h s.2⟩ := (rfl)

@[simp] theorem projVec_comp_inclVec {α : Type*} [DecidableEq α] {S₁ S₂ : Finset α} (h : S₁ ⊆ S₂) :
    (projVec h).comp (inclVec h) = LinearMap.id :=
  LinearMap.ext fun _ ↦ funext fun s ↦ by simp [s.2]

/-- Zero-extension inclusion $\mathbb{F}_2^S \to \mathbb{F}_2^\alpha$ into the full space. -/
def inclFull {α : Type*} [DecidableEq α] (S : Finset α) :
    (S → ZMod 2) →ₗ[ZMod 2] (α → ZMod 2) where
  toFun x a := if ha : a ∈ S then x ⟨a, ha⟩ else 0
  map_add' x y := by ext a; by_cases ha : a ∈ S <;> simp [ha]
  map_smul' c x := by ext a; by_cases ha : a ∈ S <;> simp [ha]

@[simp, grind =] theorem inclFull_apply {α : Type*} [DecidableEq α] (S : Finset α)
    (x : S → ZMod 2) (a : α) :
    inclFull S x a = if ha : a ∈ S then x ⟨a, ha⟩ else 0 := (rfl)

/-- Coordinate projection $\mathbb{F}_2^\alpha \to \mathbb{F}_2^S$ onto a subset $S$. -/
def projFull {α : Type*} (S : Finset α) : (α → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2) where
  toFun x s := x s.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem projFull_apply {α : Type*} (S : Finset α) (x : α → ZMod 2) (s : S) :
    projFull S x s = x s.1 := (rfl)

@[simp] theorem projFull_comp_inclFull {α : Type*} [DecidableEq α] (S : Finset α) :
    (projFull S).comp (inclFull S) = LinearMap.id :=
  LinearMap.ext fun _ ↦ funext fun s ↦ by simp [s.2]

@[simp] theorem projFull_inclFull_apply {α : Type*} [DecidableEq α] (S : Finset α)
    (x : S → ZMod 2) : projFull S (inclFull S x) = x := funext fun s ↦ by simp [s.2]

theorem inclFull_injective {α : Type*} [DecidableEq α] (S : Finset α) :
    Function.Injective (inclFull S) := Function.LeftInverse.injective (projFull_inclFull_apply S)

theorem projFull_inclFull_of_disjoint {α : Type*} [DecidableEq α]
    {S₁ S₂ : Finset α} (h : Disjoint S₁ S₂) (x : S₂ → ZMod 2) :
    projFull S₁ (inclFull S₂ x) = 0 :=
  funext fun s ↦ by simp [Finset.disjoint_left.mp h s.2]

/-- Direct-sum decomposition `u = inclFull S₁ (projFull S₁ u) + inclFull S₂ (projFull S₂ u)`. -/
theorem inclFull_projFull_add_compl {α : Type*} [Fintype α] [DecidableEq α]
    {S₁ S₂ : Finset α} (hd : Disjoint S₁ S₂) (hu : S₁ ∪ S₂ = Finset.univ) (u : α → ZMod 2) :
    inclFull S₁ (projFull S₁ u) + inclFull S₂ (projFull S₂ u) = u := by
  ext a
  rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ a) with h1 | h2
  · simp [h1, Finset.disjoint_left.mp hd h1]
  · simp [h2, Finset.disjoint_right.mp hd h2]

/-- Partition identity `inclFull (layerSetLE m r) (projFull _ u) +
inclFull (layerSetGT m r) (projFull _ u) = u`. -/
theorem inclFull_le_add_inclFull_gt (m : ℕ) (r : ℤ) (u : Finset (Fin m) → ZMod 2) :
    inclFull (layerSetLE m r) (projFull (layerSetLE m r) u) +
      inclFull (layerSetGT m r) (projFull (layerSetGT m r) u) = u :=
  inclFull_projFull_add_compl (disjoint_layerSetLE_layerSetGT m r)
    (layerSetLE_union_layerSetGT m r) u

/-- Linear equivalence splitting `(α → ZMod 2)` along a disjoint partition `S₁ ∪ S₂ = univ`. -/
def splitEquiv {α : Type*} [Fintype α] [DecidableEq α] {S₁ S₂ : Finset α}
    (hd : Disjoint S₁ S₂) (hu : S₁ ∪ S₂ = Finset.univ) :
    (α → ZMod 2) ≃ₗ[ZMod 2] (S₁ → ZMod 2) × (S₂ → ZMod 2) where
  toFun u := (projFull S₁ u, projFull S₂ u)
  invFun p := inclFull S₁ p.1 + inclFull S₂ p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := inclFull_projFull_add_compl hd hu u
  right_inv p := Prod.ext
    (by dsimp only; rw [map_add, projFull_inclFull_apply, projFull_inclFull_of_disjoint hd,
      add_zero])
    (by dsimp only; rw [map_add, projFull_inclFull_of_disjoint hd.symm, projFull_inclFull_apply,
      zero_add])

@[simp] theorem splitEquiv_apply {α : Type*} [Fintype α] [DecidableEq α] {S₁ S₂ : Finset α}
    (hd : Disjoint S₁ S₂) (hu : S₁ ∪ S₂ = Finset.univ) (u : α → ZMod 2) :
    splitEquiv hd hu u = (projFull S₁ u, projFull S₂ u) := (rfl)

@[simp] theorem splitEquiv_symm_apply {α : Type*} [Fintype α] [DecidableEq α] {S₁ S₂ : Finset α}
    (hd : Disjoint S₁ S₂) (hu : S₁ ∪ S₂ = Finset.univ) (p : (S₁ → ZMod 2) × (S₂ → ZMod 2)) :
    (splitEquiv hd hu).symm p = inclFull S₁ p.1 + inclFull S₂ p.2 := (rfl)

end LayerSets

/-! ### 2. Reed–Muller encoder and canonical bridge to `TauCeti.reedMullerCode` -/

section ReedMullerBridge

/-- Bijection between subsets `S : Finset (Fin m)` and binary reduced exponent tuples in
`TauCeti.reducedExponents (Fintype.card (ZMod 2)) m`, sending `S` to its `{0, 1}` indicator. -/
def finsetEquivReducedExp (m : ℕ) :
    Finset (Fin m) ≃ {i // i ∈ TauCeti.reducedExponents (Fintype.card (ZMod 2)) m} where
  toFun S := ⟨fun j ↦ if j ∈ S then 1 else 0, by
    rw [TauCeti.mem_reducedExponents_iff, ZMod.card]; intro j; split_ifs <;> omega⟩
  invFun i := Finset.univ.filter fun j ↦ i.1 j = 1
  left_inv S := by ext j; simp
  right_inv i := by
    ext j; have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    have hlt := TauCeti.mem_reducedExponents_iff.mp i.2 j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> omega

@[simp, grind =]
theorem finsetEquivReducedExp_apply_val (m : ℕ) (S : Finset (Fin m)) (j : Fin m) :
    (finsetEquivReducedExp m S).1 j = if j ∈ S then 1 else 0 := (rfl)

theorem sum_finsetEquivReducedExp (m : ℕ) (S : Finset (Fin m)) :
    ∑ j : Fin m, (finsetEquivReducedExp m S).1 j = S.card := by
  simp [finsetEquivReducedExp_apply_val]

/-- Restricted bijection between `layerSetLE m r` and `TauCeti.reducedExponentsLE 2 r m`. -/
def layerSetLEEquivReducedExpLE (m : ℕ) (r : ℤ) :
    ↥(layerSetLE m r) ≃ {i // i ∈ TauCeti.reducedExponentsLE (Fintype.card (ZMod 2)) r m} where
  toFun S := ⟨(finsetEquivReducedExp m S.1).1, TauCeti.mem_reducedExponentsLE_iff.mpr
    ⟨TauCeti.mem_reducedExponents_iff.mp (finsetEquivReducedExp m S.1).2, by
      rw [← Nat.cast_sum, sum_finsetEquivReducedExp]; exact mem_layerSetLE_iff.mp S.2⟩⟩
  invFun i := ⟨(finsetEquivReducedExp m).symm
    ⟨i.1, TauCeti.mem_reducedExponents_iff.mpr (TauCeti.mem_reducedExponentsLE_iff.mp i.2).1⟩, by
    rw [mem_layerSetLE_iff, ← sum_finsetEquivReducedExp,
      show (finsetEquivReducedExp m ((finsetEquivReducedExp m).symm
        ⟨i.1, TauCeti.mem_reducedExponents_iff.mpr
          (TauCeti.mem_reducedExponentsLE_iff.mp i.2).1⟩)).1 = i.1 from
        congrArg Subtype.val ((finsetEquivReducedExp m).apply_symm_apply _),
      Nat.cast_sum]
    exact (TauCeti.mem_reducedExponentsLE_iff.mp i.2).2⟩
  left_inv S := Subtype.ext ((finsetEquivReducedExp m).symm_apply_apply S.1)
  right_inv i := Subtype.ext <| by
    dsimp only; exact congrArg Subtype.val ((finsetEquivReducedExp m).apply_symm_apply
      ⟨i.1, TauCeti.mem_reducedExponents_iff.mpr (TauCeti.mem_reducedExponentsLE_iff.mp i.2).1⟩)

/-- Restricted bijection between `layerSet m r` and `TauCeti.reducedExponentsOfSum 2 m r`. -/
def layerSetEquivReducedExpOfSum (m r : ℕ) :
    ↥(layerSet m r) ≃ {i // i ∈ TauCeti.reducedExponentsOfSum (Fintype.card (ZMod 2)) m r} where
  toFun S := ⟨(finsetEquivReducedExp m S.1).1, TauCeti.mem_reducedExponentsOfSum_iff.mpr
    ⟨TauCeti.mem_reducedExponents_iff.mp (finsetEquivReducedExp m S.1).2,
      (sum_finsetEquivReducedExp m S.1).trans (mem_layerSet_iff.mp S.2)⟩⟩
  invFun i := ⟨(finsetEquivReducedExp m).symm
    ⟨i.1, TauCeti.mem_reducedExponents_iff.mpr (TauCeti.mem_reducedExponentsOfSum_iff.mp i.2).1⟩, by
    rw [mem_layerSet_iff, ← sum_finsetEquivReducedExp,
      show (finsetEquivReducedExp m ((finsetEquivReducedExp m).symm
        ⟨i.1, TauCeti.mem_reducedExponents_iff.mpr
          (TauCeti.mem_reducedExponentsOfSum_iff.mp i.2).1⟩)).1 = i.1 from
        congrArg Subtype.val ((finsetEquivReducedExp m).apply_symm_apply _)]
    exact (TauCeti.mem_reducedExponentsOfSum_iff.mp i.2).2⟩
  left_inv S := Subtype.ext ((finsetEquivReducedExp m).symm_apply_apply S.1)
  right_inv i := Subtype.ext <| by
    dsimp only; exact congrArg Subtype.val ((finsetEquivReducedExp m).apply_symm_apply
      ⟨i.1, TauCeti.mem_reducedExponents_iff.mpr (TauCeti.mem_reducedExponentsOfSum_iff.mp i.2).1⟩)

@[simp] theorem layerSetEquivReducedExpOfSum_apply_val (m r : ℕ) (S : layerSet m r) :
    (layerSetEquivReducedExpOfSum m r S).1 = (finsetEquivReducedExp m S.1).1 := (rfl)

/-- Evaluation of the multilinear monomial $x_S = \prod_{i \in S} x_i$ on `Fin m → ZMod 2`. -/
def monomialEval {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ZMod 2) : ZMod 2 := ∏ i ∈ S, x i

theorem monomialEval_def {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    monomialEval S x = ∏ i ∈ S, x i := (rfl)

/-- `monomialEval S` coincides with `TauCeti.monomialFun (ZMod 2) (finsetEquivReducedExp m S).1`. -/
theorem monomialEval_eq_monomialFun {m : ℕ} (S : Finset (Fin m)) :
    monomialEval S = TauCeti.monomialFun (ZMod 2) (finsetEquivReducedExp m S).1 := by
  ext x; rw [monomialEval_def, TauCeti.monomialFun_apply, ← Finset.prod_subset S.subset_univ]
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [finsetEquivReducedExp_apply_val, hj]
  · intro j _ hj; simp [finsetEquivReducedExp_apply_val, hj]

theorem monomialEval_mem_reedMullerCode {m : ℕ} {r : ℤ} {S : Finset (Fin m)}
    (hS : S ∈ layerSetLE m r) : monomialEval S ∈ TauCeti.reedMullerCode (ZMod 2) r m := by
  rw [monomialEval_eq_monomialFun]
  refine TauCeti.monomialFun_mem_reedMullerCode (ZMod 2) (finsetEquivReducedExp m S).2 ?_
  rw [← Nat.cast_sum, sum_finsetEquivReducedExp]; exact mem_layerSetLE_iff.mp hS

/-- Full Reed–Muller encoder $f_{RM} : \mathbb{F}_2^{2^{[m]}} \xrightarrow{\sim}
\mathbb{F}_2^{\mathbb{F}_2^m}$ mapping $u$ to $x \mapsto \sum_S u_S \prod_{i \in S} x_i$. -/
def rmEncoder (m : ℕ) : (Finset (Fin m) → ZMod 2) ≃ₗ[ZMod 2] ((Fin m → ZMod 2) → ZMod 2) :=
  ((TauCeti.monomialFunBasis (ZMod 2) m).reindex (finsetEquivReducedExp m).symm).equivFun.symm

@[simp, grind =] theorem rmEncoder_apply (m : ℕ) (u : Finset (Fin m) → ZMod 2)
    (x : Fin m → ZMod 2) : rmEncoder m u x = ∑ S : Finset (Fin m), u S * monomialEval S x := by
  rw [rmEncoder, Module.Basis.equivFun_symm_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun S _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Module.Basis.reindex_apply, Equiv.symm_symm,
      TauCeti.monomialFunBasis_apply, ← monomialEval_eq_monomialFun]

@[simp] theorem rmEncoder_single (m : ℕ) (S : Finset (Fin m)) :
    rmEncoder m (Pi.single S 1) = monomialEval S := by
  classical
  ext x; rw [rmEncoder_apply, Fintype.sum_eq_single S (fun T hT ↦ by simp [Pi.single_eq_of_ne hT])]
  simp

@[simp] theorem rmEncoder_symm_monomialEval (m : ℕ) (S : Finset (Fin m)) :
    (rmEncoder m).symm (monomialEval S) = Pi.single S 1 := by
  rw [← rmEncoder_single, LinearEquiv.symm_apply_apply]

/-- A Boolean function belongs to `TauCeti.reedMullerCode (ZMod 2) r m` iff all degree-`> r`
coefficients of `(rmEncoder m).symm f` vanish. -/
theorem mem_reedMullerCode_iff_rmEncoder_symm {m : ℕ} {r : ℤ} {f : (Fin m → ZMod 2) → ZMod 2} :
    f ∈ TauCeti.reedMullerCode (ZMod 2) r m ↔
      projFull (layerSetGT m r) ((rmEncoder m).symm f) = 0 := by
  constructor
  · intro hf; rw [TauCeti.reedMullerCode_def] at hf
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
      (fun _ _ _ hx ↦ by simp [hx]) hf
    rintro _ ⟨i, hi, rfl⟩
    let S : Finset (Fin m) := (finsetEquivReducedExp m).symm
      ⟨i, TauCeti.mem_reducedExponents_iff.mpr (TauCeti.mem_reducedExponentsLE_iff.mp hi).1⟩
    have hi_eq : (finsetEquivReducedExp m S).1 = i :=
      congrArg Subtype.val ((finsetEquivReducedExp m).apply_symm_apply _)
    rw [show TauCeti.monomialFun (ZMod 2) i = monomialEval S by
      rw [monomialEval_eq_monomialFun, hi_eq], rmEncoder_symm_monomialEval]
    ext T
    have hne : T.1 ≠ S := fun heq ↦ by
      have := mem_layerSetGT_iff.mp T.2; have hle := (TauCeti.mem_reducedExponentsLE_iff.mp hi).2
      rw [← hi_eq, ← Nat.cast_sum, sum_finsetEquivReducedExp, ← heq] at hle; omega
    simp [Pi.single_eq_of_ne hne]
  · intro hzero
    have hdecomp := inclFull_le_add_inclFull_gt m r ((rmEncoder m).symm f)
    rw [hzero, map_zero, add_zero] at hdecomp
    have hf_eq : f = ∑ S ∈ layerSetLE m r, ((rmEncoder m).symm f S) • monomialEval S := by
      ext x; have hx := congrFun (congrArg (rmEncoder m) hdecomp.symm) x
      rw [LinearEquiv.apply_symm_apply, rmEncoder_apply] at hx
      rw [hx, Finset.sum_apply, ← Finset.sum_subset (Finset.subset_univ (layerSetLE m r))]
      · exact Finset.sum_congr rfl fun S hS ↦ by simp [hS]
      · intro S _ hS; simp [hS]
    rw [hf_eq]
    exact Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _ (monomialEval_mem_reedMullerCode hS)

/-- The range of `rmEncoder m ∘ₗ inclFull (layerSetLE m r)` equals `TauCeti.reedMullerCode`. -/
theorem range_rmEncoder_comp_inclFull (m : ℕ) (r : ℤ) :
    LinearMap.range ((rmEncoder m).toLinearMap.comp (inclFull (layerSetLE m r))) =
      TauCeti.reedMullerCode (ZMod 2) r m := by
  ext f; rw [LinearMap.mem_range, mem_reedMullerCode_iff_rmEncoder_symm]
  constructor
  · rintro ⟨v, rfl⟩
    change projFull (layerSetGT m r)
      ((rmEncoder m).symm (rmEncoder m (inclFull (layerSetLE m r) v))) = 0
    rw [LinearEquiv.symm_apply_apply]
    exact projFull_inclFull_of_disjoint (disjoint_layerSetLE_layerSetGT m r).symm v
  · intro hzero
    refine ⟨projFull (layerSetLE m r) ((rmEncoder m).symm f), ?_⟩
    have h := inclFull_le_add_inclFull_gt m r ((rmEncoder m).symm f)
    rw [hzero, map_zero, add_zero] at h
    change rmEncoder m (inclFull (layerSetLE m r) (projFull (layerSetLE m r) _)) = f
    rw [h, LinearEquiv.apply_symm_apply]

/-- Linear equivalence between degree-`r` coefficient vectors `layerSet m r → ZMod 2` and the
homogeneous Reed–Muller quotient `TauCeti.reedMullerQuotient (ZMod 2) r m`. -/
def rmQuotientEquiv (m r : ℕ) :
    (layerSet m r → ZMod 2) ≃ₗ[ZMod 2] TauCeti.reedMullerQuotient (ZMod 2) r m :=
  ((TauCeti.reedMullerQuotientBasis (ZMod 2) r m).reindex
    (layerSetEquivReducedExpOfSum m r).symm).equivFun.symm

/-- `rmQuotientEquiv m r` sends `u` to the quotient class of
`rmEncoder m (inclFull (layerSet m r) u)`. -/
theorem rmQuotientEquiv_apply (m r : ℕ) (u : layerSet m r → ZMod 2) :
    rmQuotientEquiv m r u =
      Submodule.Quotient.mk
        ⟨rmEncoder m (inclFull (layerSet m r) u), by
          rw [mem_reedMullerCode_iff_rmEncoder_symm, LinearEquiv.symm_apply_apply]
          exact projFull_inclFull_of_disjoint (disjoint_layerSet_layerSetGT m r).symm u⟩ := by
  rw [rmQuotientEquiv, Module.Basis.equivFun_symm_apply]
  let p := Submodule.comap (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m).subtype
    (TauCeti.reedMullerCode (ZMod 2) ((r : ℤ) - 1) m)
  have hmk : ∀ S : layerSet m r,
      ((TauCeti.reedMullerQuotientBasis (ZMod 2) r m).reindex
        (layerSetEquivReducedExpOfSum m r).symm S) =
      p.mkQ ⟨monomialEval S.1,
        monomialEval_mem_reedMullerCode (layerSet_subset_layerSetLE m r S.2)⟩ := fun S ↦ by
    simp only [Module.Basis.reindex_apply, Equiv.symm_symm, TauCeti.reedMullerQuotientBasis_apply,
      TauCeti.reedMullerQuotientMonomial_def, Submodule.mkQ_apply]
    congr 1; apply Subtype.ext; dsimp only
    rw [layerSetEquivReducedExpOfSum_apply_val]; exact (monomialEval_eq_monomialFun S.1).symm
  simp_rw [hmk, ← map_smul, ← map_sum, Submodule.mkQ_apply]
  congr 1; apply Subtype.ext; ext x
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, rmEncoder_apply]
  symm; rw [← Finset.sum_subset (Finset.subset_univ (layerSet m r)),
    ← Finset.sum_coe_sort (layerSet m r)]
  · exact Finset.sum_congr rfl fun S _ ↦ by simp [S.2]
  · intro S _ hS; simp [hS]

/-- Inverse formula for `rmQuotientEquiv`: extracts the degree-`r` coefficients of a representative
in `TauCeti.reedMullerCode (ZMod 2) r m`. -/
theorem rmQuotientEquiv_symm_mk (m r : ℕ) (f : TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) :
    (rmQuotientEquiv m r).symm (Submodule.Quotient.mk f) =
      projFull (layerSet m r) ((rmEncoder m).symm f.1) := by
  apply (rmQuotientEquiv m r).injective
  rw [LinearEquiv.apply_symm_apply, rmQuotientEquiv_apply, Submodule.Quotient.eq,
    Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
    mem_reedMullerCode_iff_rmEncoder_symm, map_sub, LinearEquiv.symm_apply_apply]
  have hf_gt : projFull (layerSetGT m (r : ℤ)) ((rmEncoder m).symm f.1) = 0 :=
    mem_reedMullerCode_iff_rmEncoder_symm.mp f.2
  ext ⟨T, hT⟩; simp only [projFull_apply, Pi.sub_apply, Pi.zero_apply, inclFull_apply]
  rw [layerSetGT_pred_eq_union] at hT
  rcases Finset.mem_union.mp hT with hSr | hSgt
  · simp [hSr]
  · have hnot : T ∉ layerSet m r :=
      Finset.disjoint_right.mp (disjoint_layerSet_layerSetGT m r) hSgt
    have h0 : (rmEncoder m).symm f.1 T = 0 := congrFun hf_gt ⟨T, hSgt⟩
    simp [hnot, h0]

end ReedMullerBridge

/-! ### 3. BSC noise, entropy, error bounds, and compact layer-entropy notation -/

section EntropyAndBSC

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ b : ZMod 2, f b = f 0 + f 1 := Fin.sum_univ_two f

private lemma pmf_map_injective_apply {α β : Type*} (p : PMF α) {f : α → β}
    (hf : Function.Injective f) (a : α) : (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro x hx; rw [ite_eq_right (fun h ↦ hx (hf h.symm))]

/-- Bernoulli($\delta$) PMF on `ZMod 2`, with mass `δ` at `1` and `1 - δ` at `0`. -/
def bernoulliZMod2 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : PMF (ZMod 2) :=
  PMF.ofFintype (fun b : ZMod 2 ↦ ENNReal.ofReal (if b = 1 then δ else 1 - δ)) (by
    rw [sum_zmod2]; simp only [zero_ne_one, ↓reduceIte]
    rw [← ENNReal.ofReal_add (by linarith) h0, sub_add_cancel, ENNReal.ofReal_one])

@[simp] theorem bernoulliZMod2_apply_zero (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    bernoulliZMod2 δ h0 h1 0 = ENNReal.ofReal (1 - δ) := by simp [bernoulliZMod2]

@[simp] theorem bernoulliZMod2_apply_one (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    bernoulliZMod2 δ h0 h1 1 = ENNReal.ofReal δ := by simp [bernoulliZMod2]

theorem bernoulliZMod2_toReal_zero (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (bernoulliZMod2 δ h0 h1 0).toReal = 1 - δ := by
  rw [bernoulliZMod2_apply_zero, ENNReal.toReal_ofReal (by linarith)]

theorem bernoulliZMod2_toReal_one (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (bernoulliZMod2 δ h0 h1 1).toReal = δ := by
  rw [bernoulliZMod2_apply_one, ENNReal.toReal_ofReal h0]

/-- Independent Bernoulli($\delta$) BSC noise distribution on `ι → ZMod 2`. -/
def bscNoisePMF (ι : Type*) [Fintype ι] (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : PMF (ι → ZMod 2) :=
  PMF.pi fun _ ↦ bernoulliZMod2 δ h0 h1

theorem bscNoisePMF_def (ι : Type*) [Fintype ι] (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    bscNoisePMF ι δ h0 h1 = PMF.pi fun _ ↦ bernoulliZMod2 δ h0 h1 := (rfl)

@[simp, grind =] theorem bscNoisePMF_apply (ι : Type*) [Fintype ι] (δ : ℝ) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) (z : ι → ZMod 2) :
    bscNoisePMF ι δ h0 h1 z = ∏ i : ι, bernoulliZMod2 δ h0 h1 (z i) := (rfl)

/-- Exact Hamming-weight formula for `bscNoisePMF`:
$\mathbb{P}(Z = z) = \delta^{\mathrm{wt}(z)} (1 - \delta)^{|\iota| - \mathrm{wt}(z)}$. -/
theorem bscNoisePMF_toReal_eq_pow_hammingNorm (ι : Type*) [Fintype ι] (δ : ℝ)
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (z : ι → ZMod 2) :
    (bscNoisePMF ι δ h0 h1 z).toReal =
      δ ^ hammingNorm z * (1 - δ) ^ (Fintype.card ι - hammingNorm z) := by
  classical
  rw [bscNoisePMF_apply, ENNReal.toReal_prod]
  let S : Finset ι := Finset.univ.filter fun i ↦ z i ≠ 0
  have hcard : S.card = hammingNorm z := rfl
  rw [← Finset.prod_mul_prod_compl S]
  have h1' : ∏ i ∈ S, (bernoulliZMod2 δ h0 h1 (z i)).toReal = δ ^ hammingNorm z := by
    rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hz1 : z i = 1 := by
      have hne := (Finset.mem_filter.mp hi).2; generalize hb : z i = b at hne ⊢
      fin_cases b <;> first | exact absurd rfl hne | rfl
    rw [hz1, bernoulliZMod2_toReal_one]
  have h2' : ∏ i ∈ Sᶜ, (bernoulliZMod2 δ h0 h1 (z i)).toReal =
      (1 - δ) ^ (Fintype.card ι - hammingNorm z) := by
    rw [← hcard, ← Finset.card_compl S, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [show z i = 0 by simpa [S] using Finset.mem_compl.mp hi, bernoulliZMod2_toReal_zero]
  rw [h1', h2']

/-- Coordinate permutations preserve `bscNoisePMF`. -/
theorem bscNoisePMF_map_perm {ι : Type*} [Fintype ι] (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (σ : Equiv.Perm ι) :
    (bscNoisePMF ι δ h0 h1).map (fun z ↦ z ∘ σ) = bscNoisePMF ι δ h0 h1 := by
  have hinj : Function.Injective (fun z : ι → ZMod 2 ↦ z ∘ σ) :=
    fun _ _ h ↦ funext fun i ↦ by simpa using congrFun h (σ.symm i)
  ext w; conv_lhs => rw [show w = (w ∘ σ.symm) ∘ σ by ext i; simp]
  rw [pmf_map_injective_apply _ hinj, bscNoisePMF_apply, bscNoisePMF_apply]
  exact σ.symm.prod_comp fun i ↦ bernoulliZMod2 δ h0 h1 (w i)

/-- Base-2 binary entropy $H(\delta) = -\delta \log_2 \delta - (1 - \delta) \log_2 (1 - \delta)$. -/
def binEntBase2 (δ : ℝ) : ℝ := Real.qaryEntropyBase 2 δ

theorem binEntBase2_def (δ : ℝ) : binEntBase2 δ = Real.qaryEntropyBase 2 δ := (rfl)

/-- `binEntBase2 δ` equals `Real.binEntropy δ / Real.log 2`. -/
theorem binEntBase2_eq_binEntropy_div_log_two (δ : ℝ) :
    binEntBase2 δ = Real.binEntropy δ / Real.log 2 := by
  rw [binEntBase2_def, Real.qaryEntropyBase_eq_logb,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Nat.cast_ofNat, Real.negMulLog_def, Real.logb]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, zero_div, mul_zero, zero_sub]; ring

/-- Base-2 entropy of `bernoulliZMod2 δ` equals `binEntBase2 δ`. -/
theorem pmfEntropyBase_bernoulliZMod2 (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    InformationTheory.pmfEntropyBase 2 (bernoulliZMod2 δ h0 h1) = binEntBase2 δ := by
  rw [InformationTheory.pmfEntropyBase_def, binEntBase2_eq_binEntropy_div_log_two,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, sum_zmod2,
    bernoulliZMod2_toReal_zero, bernoulliZMod2_toReal_one, Nat.cast_ofNat, add_comm]

/-- Base-2 entropy of `bscNoisePMF ι δ` equals `|ι| * binEntBase2 δ`. -/
theorem pmfEntropyBase_bscNoisePMF (ι : Type*) [Fintype ι] [DecidableEq ι]
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    InformationTheory.pmfEntropyBase 2 (bscNoisePMF ι δ h0 h1) =
      (Fintype.card ι : ℝ) * binEntBase2 δ := by
  rw [bscNoisePMF_def, InformationTheory.pmfEntropyBase_pi, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, pmfEntropyBase_bernoulliZMod2]

private lemma pmfEntropyBase_two_eq_div {α : Type*} [Fintype α] (p : PMF α) :
    InformationTheory.pmfEntropyBase 2 p = InformationTheory.pmfShannonEntropyReal p / Real.log 2 :=
  Additive.pmfEntropyBase_two_eq_div_log p

/-- `Additive.pmfCondEnt ρ` is bounded above by $\log_2 |\alpha|$. -/
theorem pmfCondEnt_le_logb_card {α β : Type*} [Fintype α] [Fintype β]
    (ρ : PMF (α × β)) : Additive.pmfCondEnt ρ ≤ Real.logb 2 (Fintype.card α) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Additive.pmfCondEnt_eq_sum_fiberCond]
  calc _ ≤ ∑ b : β, (ρ.map Prod.snd b).toReal * Real.logb 2 (Fintype.card α) := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        split_ifs with hb
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [pmfEntropyBase_two_eq_div, Real.logb]
          exact div_le_div_of_nonneg_right
            (InformationTheory.pmfShannonEntropyReal_le_log_card _) hlog2.le
        · push Not at hb; simp [hb]
    _ = Real.logb 2 (Fintype.card α) := by
        rw [← Finset.sum_mul, (ρ.map Prod.snd).sum_toReal_eq_one, one_mul]

/-- Maximum-likelihood decoding error probability $err(p) = 1 - \max_{a} p(a)$. -/
def errProb {α : Type*} [Fintype α] [Nonempty α] (p : PMF α) : ℝ :=
  1 - Finset.sup' Finset.univ Finset.univ_nonempty fun a ↦ (p a).toReal

theorem errProb_def {α : Type*} [Fintype α] [Nonempty α] (p : PMF α) :
    errProb p = 1 - Finset.sup' Finset.univ Finset.univ_nonempty fun a ↦ (p a).toReal := (rfl)

/-- Conditional maximum-likelihood error probability $\mathbb{E}_b[err(A \mid B = b)]$. -/
def condErrProb {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] (ρ : PMF (α × β)) : ℝ :=
  ∑ b : β, if hb : ρ.map Prod.snd b ≠ 0 then
    (ρ.map Prod.snd b).toReal * errProb ((ρ.fiberCond Prod.snd b hb).map Prod.fst) else 0

theorem condErrProb_def {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] (ρ : PMF (α × β)) :
    condErrProb ρ = ∑ b : β, if hb : ρ.map Prod.snd b ≠ 0 then
      (ρ.map Prod.snd b).toReal * errProb ((ρ.fiberCond Prod.snd b hb).map Prod.fst) else 0 := (rfl)

/-- Unconditional maximum-likelihood error bound: $err(p) \le H_2(p)$. -/
theorem errProb_le_pmfEntropyBase_two {α : Type*} [Fintype α] [Nonempty α] (p : PMF α) :
    errProb p ≤ InformationTheory.pmfEntropyBase 2 p := by
  set q : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty fun a ↦ (p a).toReal
  have hq_le_one : q ≤ 1 := Finset.sup'_le _ _ fun a _ ↦
    ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)
  obtain ⟨a₀, ha₀⟩ := p.support_nonempty
  have hq_pos : 0 < q :=
    lt_of_lt_of_le (ENNReal.toReal_pos ((p.mem_support_iff a₀).mp ha₀) (p.apply_ne_top a₀))
      (Finset.le_sup' (f := fun a ↦ (p a).toReal) (Finset.mem_univ a₀))
  have hlog_le : 1 - q ≤ -Real.log q := by linarith [Real.log_le_sub_one_of_pos hq_pos]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hsum_le : -Real.log q ≤ InformationTheory.pmfShannonEntropyReal p := by
    calc -Real.log q = ∑ a : α, (p a).toReal * (-Real.log q) := by
          rw [← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
      _ ≤ ∑ a : α, Real.negMulLog (p a).toReal := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          by_cases hpa : p a = 0
          · simp [hpa]
          · have hpa_pos : 0 < (p a).toReal := ENNReal.toReal_pos hpa (p.apply_ne_top a)
            have hlog := Real.log_le_log hpa_pos
              (Finset.le_sup' (f := fun x ↦ (p x).toReal) (Finset.mem_univ a))
            rw [Real.negMulLog_def]; nlinarith
      _ = InformationTheory.pmfShannonEntropyReal p := rfl
  rw [errProb_def, pmfEntropyBase_two_eq_div]
  have h1 : 1 - q ≤ (1 - q) / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr (by nlinarith)
  exact h1.trans (div_le_div_of_nonneg_right (hlog_le.trans hsum_le) hlog2_pos.le)

/-- Conditional maximum-likelihood error bound: $err(A \mid B) \le H_2(A \mid B)$. -/
theorem condErrProb_le_pmfCondEnt {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    (ρ : PMF (α × β)) : condErrProb ρ ≤ Additive.pmfCondEnt ρ := by
  rw [condErrProb_def, Additive.pmfCondEnt_eq_sum_fiberCond]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  split_ifs with hb
  · exact mul_le_mul_of_nonneg_left (errProb_le_pmfEntropyBase_two _) ENNReal.toReal_nonneg
  · exact le_rfl

/-- Joint law of `(X, Y)` for a binary linear code `C` transmitted over BSC($\delta$). -/
def codeChannelJointPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2))
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : PMF ((ι → ZMod 2) × (ι → ZMod 2)) :=
  (Additive.uniformSubgroupPMF C.toAddSubgroup).bind fun x ↦
    (bscNoisePMF ι δ h0 h1).map fun z ↦ (x, x + z)

theorem codeChannelJointPMF_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    codeChannelJointPMF C δ h0 h1 =
      (Additive.uniformSubgroupPMF C.toAddSubgroup).bind fun x ↦
        (bscNoisePMF ι δ h0 h1).map fun z ↦ (x, x + z) := (rfl)

/-- Base-2 conditional entropy $H(X \mid Y)$ of a binary linear code `C` on BSC($\delta$). -/
def codeCondEntropy {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Submodule (ZMod 2) (ι → ZMod 2))
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : ℝ :=
  Additive.pmfCondEnt (codeChannelJointPMF C δ h0 h1)

theorem codeCondEntropy_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    codeCondEntropy C δ h0 h1 = Additive.pmfCondEnt (codeChannelJointPMF C δ h0 h1) := (rfl)

/-- Maximum-likelihood bit-error probability $P_{\mathrm{bit}, i}(C, \delta)$ at coordinate `i`. -/
def bitErrorProbAt {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Submodule (ZMod 2) (ι → ZMod 2))
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (i : ι) : ℝ :=
  condErrProb ((codeChannelJointPMF C δ h0 h1).map fun p ↦ (p.1 i, p.2))

theorem bitErrorProbAt_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (i : ι) :
    bitErrorProbAt C δ h0 h1 i =
      condErrProb ((codeChannelJointPMF C δ h0 h1).map fun p ↦ (p.1 i, p.2)) := (rfl)

/-- Maximum-likelihood bit-error probability $P_{\mathrm{bit}}(C, \delta)$. -/
def bitErrorProb {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (bitErrorProbAt C δ h0 h1)

theorem bitErrorProb_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    bitErrorProb C δ h0 h1 =
      Finset.sup' Finset.univ Finset.univ_nonempty (bitErrorProbAt C δ h0 h1) := (rfl)

/-- Maximum-likelihood block-error probability $P_{\mathrm{block}}(C, \delta)$. -/
def blockErrorProb {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Submodule (ZMod 2) (ι → ZMod 2))
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : ℝ :=
  condErrProb (codeChannelJointPMF C δ h0 h1)

theorem blockErrorProb_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    blockErrorProb C δ h0 h1 = condErrProb (codeChannelJointPMF C δ h0 h1) := (rfl)

/-- Rate $k / n$ of a binary linear code `C` of blocklength `Fintype.card ι`. -/
def codeRate {ι : Type*} [Fintype ι] (C : Submodule (ZMod 2) (ι → ZMod 2)) : ℝ :=
  (Module.finrank (ZMod 2) C : ℝ) / (Fintype.card ι : ℝ)
theorem codeRate_def {ι : Type*} [Fintype ι] (C : Submodule (ZMod 2) (ι → ZMod 2)) :
    codeRate C = (Module.finrank (ZMod 2) C : ℝ) / (Fintype.card ι : ℝ) := (rfl)
/-- A family of binary linear codes achieves BSC capacity in the weak sense at rate `R`. -/
def AchievesWeakCapacity {ι : ℕ → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ j, Nonempty (ι j)] (C : ∀ j, Submodule (ZMod 2) (ι j → ZMod 2)) (R : ℝ) : Prop :=
  Filter.Tendsto (fun j ↦ codeRate (C j)) Filter.atTop (nhds R) ∧
    ∀ (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1 / 2), binEntBase2 δ < 1 - R →
      Filter.Tendsto (fun j ↦ bitErrorProb (C j) δ h0 (by linarith)) Filter.atTop (nhds 0)
theorem achievesWeakCapacity_def {ι : ℕ → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ j, Nonempty (ι j)] (C : ∀ j, Submodule (ZMod 2) (ι j → ZMod 2)) (R : ℝ) :
    AchievesWeakCapacity C R ↔
      Filter.Tendsto (fun j ↦ codeRate (C j)) Filter.atTop (nhds R) ∧
        ∀ (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1 / 2), binEntBase2 δ < 1 - R →
          Filter.Tendsto (fun j ↦ bitErrorProb (C j) δ h0 (by linarith)) Filter.atTop (nhds 0) :=
  Iff.rfl
/-- A family of binary linear codes achieves BSC capacity in the strong sense at rate `R`. -/
def AchievesStrongCapacity {ι : ℕ → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (C : ∀ j, Submodule (ZMod 2) (ι j → ZMod 2)) (R : ℝ) : Prop :=
  Filter.Tendsto (fun j ↦ codeRate (C j)) Filter.atTop (nhds R) ∧
    ∀ (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1 / 2), binEntBase2 δ < 1 - R →
      Filter.Tendsto (fun j ↦ blockErrorProb (C j) δ h0 (by linarith)) Filter.atTop (nhds 0)

/-- Transformed noise vector $W = f_{RM}^{-1}(Z)$ for BSC($\delta$) noise $Z$. -/
def rmNoisePMF (m : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : PMF (Finset (Fin m) → ZMod 2) :=
  (bscNoisePMF (Fin m → ZMod 2) δ h0 h1).map (rmEncoder m).symm

theorem rmNoisePMF_def (m : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmNoisePMF m δ h0 h1 = (bscNoisePMF (Fin m → ZMod 2) δ h0 h1).map (rmEncoder m).symm := (rfl)

/-- Joint law of `(U, Y)` where $U \sim \mathrm{Unif}$ and $Y = f_{RM}(U) + Z$. -/
def rmFullJointPMF (m : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    PMF ((Finset (Fin m) → ZMod 2) × ((Fin m → ZMod 2) → ZMod 2)) :=
  (PMF.uniformFintype (Finset (Fin m) → ZMod 2)).bind fun u ↦
    (bscNoisePMF (Fin m → ZMod 2) δ h0 h1).map fun z ↦ (u, rmEncoder m u + z)

theorem rmFullJointPMF_def (m : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmFullJointPMF m δ h0 h1 =
      (PMF.uniformFintype (Finset (Fin m) → ZMod 2)).bind fun u ↦
        (bscNoisePMF (Fin m → ZMod 2) δ h0 h1).map fun z ↦ (u, rmEncoder m u + z) := (rfl)

/-- Cumulative layer entropy $a_{m, r} = H(W_{\le r} \mid W_{> r})$. -/
def rmLayerCumEntropy (m : ℕ) (r : ℤ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : ℝ :=
  Additive.pmfCondEnt ((rmNoisePMF m δ h0 h1).map fun w ↦
    (projFull (layerSetLE m r) w, projFull (layerSetGT m r) w))

theorem rmLayerCumEntropy_def (m : ℕ) (r : ℤ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerCumEntropy m r δ h0 h1 =
      Additive.pmfCondEnt ((rmNoisePMF m δ h0 h1).map fun w ↦
        (projFull (layerSetLE m r) w, projFull (layerSetGT m r) w)) := (rfl)

/-- Single-layer conditional entropy $f_{m, r} = H(W_r \mid W_{> r})$. -/
def rmLayerEntropy (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : ℝ :=
  Additive.pmfCondEnt ((rmNoisePMF m δ h0 h1).map fun w ↦
    (projFull (layerSet m r) w, projFull (layerSetGT m (r : ℤ)) w))

theorem rmLayerEntropy_def (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerEntropy m r δ h0 h1 =
      Additive.pmfCondEnt ((rmNoisePMF m δ h0 h1).map fun w ↦
        (projFull (layerSet m r) w, projFull (layerSetGT m (r : ℤ)) w)) := (rfl)

/-- Average per-coordinate layer entropy $f_{m, r} / \binom{m}{r}$. -/
def rmLayerAvgEntropy (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : ℝ :=
  rmLayerEntropy m r δ h0 h1 / (Nat.choose m r : ℝ)
theorem rmLayerAvgEntropy_def (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerAvgEntropy m r δ h0 h1 = rmLayerEntropy m r δ h0 h1 / (Nat.choose m r : ℝ) := (rfl)

/-- Base-2 entropy of `rmNoisePMF m δ` equals $2^m H(\delta)$. -/
theorem pmfEntropyBase_rmNoisePMF (m : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    InformationTheory.pmfEntropyBase 2 (rmNoisePMF m δ h0 h1) = (2 : ℝ) ^ m * binEntBase2 δ := by
  rw [rmNoisePMF_def, Additive.pmfEntropyBase_two_map_of_injective _ (rmEncoder m).symm.injective,
    pmfEntropyBase_bscNoisePMF]; simp [Fintype.card_pi, ZMod.card]

/-- Difference identity $a_{m, r} = 2^m H(\delta) - H(W_{> r})$. -/
theorem rmLayerCumEntropy_eq_sub (m : ℕ) (r : ℤ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerCumEntropy m r δ h0 h1 =
      (2 : ℝ) ^ m * binEntBase2 δ -
        InformationTheory.pmfEntropyBase 2
          ((rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m r))) := by
  rw [rmLayerCumEntropy_def, Additive.pmfCondEnt_def, PMF.map_comp]
  have hinj : Function.Injective (fun w : Finset (Fin m) → ZMod 2 ↦
      (projFull (layerSetLE m r) w, projFull (layerSetGT m r) w)) :=
    (splitEquiv (disjoint_layerSetLE_layerSetGT m r) (layerSetLE_union_layerSetGT m r)).injective
  rw [Additive.pmfEntropyBase_two_map_of_injective _ hinj, pmfEntropyBase_rmNoisePMF]; rfl

/-- For `r < 0`, $a_{m, r} = 0$. -/
theorem rmLayerCumEntropy_neg {m : ℕ} {r : ℤ} (hr : r < 0) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerCumEntropy m r δ h0 h1 = 0 := by
  rw [rmLayerCumEntropy_eq_sub, Additive.pmfEntropyBase_two_map_of_injective _ (fun _ _ huv ↦
    funext fun S ↦ congrFun huv ⟨S, mem_layerSetGT_iff.mpr (by omega)⟩),
    pmfEntropyBase_rmNoisePMF, sub_self]

/-- For `m ≤ r`, $a_{m, r} = 2^m H(\delta)$. -/
theorem rmLayerCumEntropy_ge {m : ℕ} {r : ℤ} (hr : (m : ℤ) ≤ r) (δ : ℝ)
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerCumEntropy m r δ h0 h1 = (2 : ℝ) ^ m * binEntBase2 δ := by
  rw [rmLayerCumEntropy_eq_sub]
  have hempty : layerSetGT m r = ∅ := by
    ext S; have hle : S.card ≤ m := by simpa using Finset.card_le_univ S
    simp only [mem_layerSetGT_iff, Finset.notMem_empty, iff_false]; omega
  have hsub : Subsingleton (↥(layerSetGT m r) → ZMod 2) :=
    ⟨fun _ _ ↦ funext fun s ↦ absurd (hempty ▸ s.2) (Finset.notMem_empty s.1)⟩
  have hpure : (rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m r)) = PMF.pure 0 := by
    ext x; obtain rfl : x = 0 := Subsingleton.elim x 0
    have htsum := ((rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m r))).tsum_coe
    rw [tsum_eq_single (0 : ↥(layerSetGT m r) → ZMod 2)
      (fun y hy ↦ absurd (Subsingleton.elim y 0) hy)] at htsum; simp [htsum]
  rw [hpure, InformationTheory.pmfEntropyBase_pure, sub_zero]

/-- Telescoping identity $f_{m, r} = a_{m, r} - a_{m, r - 1}$. -/
theorem rmLayerCumEntropy_sub (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    rmLayerEntropy m r δ h0 h1 =
      rmLayerCumEntropy m (r : ℤ) δ h0 h1 - rmLayerCumEntropy m ((r : ℤ) - 1) δ h0 h1 := by
  rw [rmLayerEntropy_def, Additive.pmfCondEnt_def, PMF.map_comp, rmLayerCumEntropy_eq_sub,
    rmLayerCumEntropy_eq_sub]
  let e : (↥(layerSet m r) → ZMod 2) × (↥(layerSetGT m (r : ℤ)) → ZMod 2) ≃
      (↥(layerSetGT m ((r : ℤ) - 1)) → ZMod 2) :=
    { toFun := fun p s ↦
        if hs : s.1 ∈ layerSet m r then p.1 ⟨s.1, hs⟩
        else p.2 ⟨s.1, (Finset.mem_union.mp (layerSetGT_pred_eq_union m r ▸ s.2)).resolve_left hs⟩
      invFun := fun g ↦
        (fun s ↦ g ⟨s.1, layerSetGT_pred_eq_union m r ▸ Finset.mem_union_left _ s.2⟩,
         fun s ↦ g ⟨s.1, layerSetGT_pred_eq_union m r ▸ Finset.mem_union_right _ s.2⟩)
      left_inv := fun p ↦ Prod.ext (funext fun s ↦ by simp [s.2])
        (funext fun s ↦ by simp [Finset.disjoint_right.mp (disjoint_layerSet_layerSetGT m r) s.2])
      right_inv := fun g ↦ funext fun s ↦ by by_cases hs : s.1 ∈ layerSet m r <;> simp [hs] }
  rw [← Additive.pmfEntropyBase_two_map_of_injective _ e.injective,
    show ((rmNoisePMF m δ h0 h1).map fun w ↦
      (projFull (layerSet m r) w, projFull (layerSetGT m (r : ℤ)) w)).map e =
      (rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m ((r : ℤ) - 1))) by
      rw [PMF.map_comp]; congr 1
      exact funext fun w ↦ funext fun s ↦ by by_cases hs : s.1 ∈ layerSet m r <;> simp [e]]
  change _ - InformationTheory.pmfEntropyBase 2
    ((rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m (r : ℤ)))) = _; ring

/-- Bounds $0 \le a_{m, r} \le \sum_{i \le r} \binom{m}{i}$. -/
theorem rmLayerCumEntropy_bounds (m : ℕ) (r : ℤ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    0 ≤ rmLayerCumEntropy m r δ h0 h1 ∧
      rmLayerCumEntropy m r δ h0 h1 ≤
        ((∑ i ∈ (Finset.range (m + 1)).filter (fun (i : ℕ) ↦ (i : ℤ) ≤ r),
          Nat.choose m i : ℕ) : ℝ) := by
  refine ⟨Additive.pmfCondEnt_nonneg _, (pmfCondEnt_le_logb_card _).trans_eq ?_⟩
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, card_layerSetLE, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private lemma pmfCondEnt_drop_indep {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (ρ : PMF (α × β)) (q : PMF γ) :
    Additive.pmfCondEnt (ρ.bind fun p ↦ q.map fun c ↦ (p.1, (p.2, c))) =
      Additive.pmfCondEnt ρ := by
  classical
  rw [Additive.pmfCondEnt_def, Additive.pmfCondEnt_def]
  have h1 : (ρ.bind fun p ↦ q.map fun c ↦ (p.1, (p.2, c))) =
      (ρ.prod q).map fun x ↦ (x.1.1, (x.1.2, x.2)) := by
    ext ⟨a, b, c⟩
    rw [PMF.bind_apply, PMF.map_apply, tsum_eq_single (a, b)]
    · rw [PMF.map_apply, tsum_eq_single c, tsum_eq_single ((a, b), c)]
      · simp [PMF.prod_apply]
      · rintro ⟨⟨a', b'⟩, c'⟩ hne
        rw [ite_eq_right]; intro h; simp only [Prod.mk.injEq] at h
        exact hne (Prod.ext (Prod.ext h.1.symm h.2.1.symm) h.2.2.symm)
      · intro c' hc'; rw [ite_eq_right]; intro h; simp only [Prod.mk.injEq] at h
        exact hc' h.2.2.symm
    · rintro ⟨a', b'⟩ hne; refine mul_eq_zero_of_right _ (by
        rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun c' ↦ ite_eq_right fun h ↦ by
          simp only [Prod.mk.injEq] at h
          exact hne (Prod.ext h.1.symm h.2.1.symm))
  have h2 : (ρ.bind fun p ↦ q.map fun c ↦ (p.1, (p.2, c))).map Prod.snd =
      (ρ.map Prod.snd).prod q := by
    ext ⟨b, c⟩
    rw [PMF.map_bind, PMF.bind_apply, PMF.prod_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun p ↦ ?_
    rw [PMF.map_comp, PMF.map_apply, tsum_eq_single c]
    · by_cases hb : b = p.2 <;> simp [hb]
    · intro c' hc'; rw [ite_eq_right]; intro h; exact hc' (congrArg Prod.snd h).symm
  have hinj : Function.Injective (fun x : (α × β) × γ ↦ (x.1.1, (x.1.2, x.2))) := by
    rintro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩ h
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  rw [h2, h1, Additive.pmfEntropyBase_two_map_of_injective _ hinj, Additive.pmfEntropyBase_two_prod,
    Additive.pmfEntropyBase_two_prod]
  ring

private lemma uniformFintype_add_indep {G α : Type*} [AddCommGroup G] [Fintype G]
    (μ : PMF (G × α)) :
    ((PMF.uniformFintype G).bind fun u ↦ μ.map fun p ↦ (p.1, p.2, u + p.1)) =
      (μ.bind fun p ↦ (PMF.uniformFintype G).map fun v ↦ (p.1, p.2, v)) := by
  classical
  ext ⟨g, a, v⟩
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformFintype_apply]
  trans ((Fintype.card G : ℝ≥0∞)⁻¹ * μ (g, a))
  · rw [tsum_eq_single (v - g)]
    · congr 1; rw [tsum_eq_single (g, a)]
      · simp
      · rintro ⟨p1, p2⟩ hp
        rw [ite_eq_right (show (g, a, v) ≠ (p1, p2, v - g + p1) from fun h ↦ by
          simp only [Prod.mk.injEq] at h; exact hp (Prod.ext h.1.symm h.2.1.symm))]
    · intro u hu
      exact mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun ⟨p1, p2⟩ ↦ ite_eq_right fun h ↦ by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, _, h3⟩
        exact hu (by rw [h3, add_sub_cancel_right]))
  · symm; rw [tsum_eq_single (g, a)]
    · rw [tsum_eq_single v]
      · simp [mul_comm]
      · intro u hu; rw [ite_eq_right (show (g, a, v) ≠ (g, a, u) from fun h ↦ by
          simp only [Prod.mk.injEq] at h; exact hu h.2.2.symm)]
    · rintro ⟨p1, p2⟩ hp
      exact mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun u ↦ ite_eq_right fun h ↦ by
        simp only [Prod.mk.injEq] at h; exact hp (Prod.ext h.1.symm h.2.1.symm))

private lemma rmFullJoint_cond_eq_rmNoise {m : ℕ} (S : Finset (Finset (Fin m))) (r : ℤ)
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Additive.pmfCondEnt ((rmFullJointPMF m δ h0 h1).map fun p ↦
      (projFull S p.1, (p.2, projFull (layerSetGT m r) p.1))) =
      Additive.pmfCondEnt ((rmNoisePMF m δ h0 h1).map fun w ↦
        (projFull S w, projFull (layerSetGT m r) w)) := by
  let e_split := splitEquiv (disjoint_layerSetLE_layerSetGT m r) (layerSetLE_union_layerSetGT m r)
  let Φ_cond : ((Fin m → ZMod 2) → ZMod 2) × (↥(layerSetGT m r) → ZMod 2) ≃
      (↥(layerSetGT m r) → ZMod 2) ×
        ((↥(layerSetLE m r) → ZMod 2) × (↥(layerSetGT m r) → ZMod 2)) :=
    { toFun := fun q ↦
        (projFull (layerSetGT m r) ((rmEncoder m).symm q.1) + q.2,
         (projFull (layerSetLE m r) ((rmEncoder m).symm q.1), q.2))
      invFun := fun t ↦ (rmEncoder m (e_split.symm (t.2.1, t.1 + t.2.2)), t.2.2)
      left_inv := fun q ↦ Prod.ext (by
        have hadd : projFull (layerSetGT m r) ((rmEncoder m).symm q.1) + q.2 + q.2 =
            projFull (layerSetGT m r) ((rmEncoder m).symm q.1) := funext fun s ↦ by
          simp only [Pi.add_apply]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        simp only [e_split, splitEquiv_symm_apply, hadd, inclFull_le_add_inclFull_gt,
          LinearEquiv.apply_symm_apply]) rfl
      right_inv := fun t ↦ Prod.ext (funext fun s ↦ by
        simp only [LinearEquiv.symm_apply_apply, e_split, splitEquiv_symm_apply, map_add,
          projFull_inclFull_apply,
          projFull_inclFull_of_disjoint (disjoint_layerSetLE_layerSetGT m r).symm, zero_add,
          Pi.add_apply]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero])
        (Prod.ext (by
          simp [e_split, projFull_inclFull_of_disjoint (disjoint_layerSetLE_layerSetGT m r)]) rfl) }
  let Ψ : (↥S → ZMod 2) × (((Fin m → ZMod 2) → ZMod 2) × (↥(layerSetGT m r) → ZMod 2)) ≃
      (↥S → ZMod 2) × ((↥(layerSetGT m r) → ZMod 2) ×
        ((↥(layerSetLE m r) → ZMod 2) × (↥(layerSetGT m r) → ZMod 2))) :=
    { toFun := fun x ↦ (x.1 + projFull S ((rmEncoder m).symm x.2.1), Φ_cond x.2)
      invFun := fun y ↦
        (y.1 + projFull S ((rmEncoder m).symm (Φ_cond.symm y.2).1), Φ_cond.symm y.2)
      left_inv := fun x ↦ Prod.ext (funext fun s ↦ by
        simp only [Equiv.symm_apply_apply, Pi.add_apply]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]) (Φ_cond.symm_apply_apply x.2)
      right_inv := fun y ↦ Prod.ext (funext fun s ↦ by
        simp only [Pi.add_apply]; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero])
        (Φ_cond.apply_symm_apply y.2) }
  have hstep1 : Additive.pmfCondEnt ((rmFullJointPMF m δ h0 h1).map fun p ↦
      (projFull S p.1, (p.2, projFull (layerSetGT m r) p.1))) =
      Additive.pmfCondEnt (((rmFullJointPMF m δ h0 h1).map fun p ↦
        (projFull S p.1, (p.2, projFull (layerSetGT m r) p.1))).map Ψ) := by
    rw [Additive.pmfCondEnt_def, Additive.pmfCondEnt_def,
      Additive.pmfEntropyBase_two_map_of_injective _ Ψ.injective,
      show (((rmFullJointPMF m δ h0 h1).map fun p ↦
        (projFull S p.1, (p.2, projFull (layerSetGT m r) p.1))).map Ψ).map Prod.snd =
        (((rmFullJointPMF m δ h0 h1).map fun p ↦
          (projFull S p.1, (p.2, projFull (layerSetGT m r) p.1))).map Prod.snd).map Φ_cond by
        simp [PMF.map_comp, Function.comp_def, Ψ],
      Additive.pmfEntropyBase_two_map_of_injective _ Φ_cond.injective]
  rw [hstep1]
  have hsplit_unif : PMF.uniformFintype (Finset (Fin m) → ZMod 2) =
      (PMF.uniformFintype ((↥(layerSetLE m r) → ZMod 2) × (↥(layerSetGT m r) → ZMod 2))).map
        e_split.symm := by
    ext u; conv_rhs => rw [show u = e_split.symm (e_split u) from (e_split.symm_apply_apply u).symm]
    rw [pmf_map_injective_apply _ e_split.symm.injective, PMF.uniformFintype_apply,
      PMF.uniformFintype_apply, Fintype.card_congr e_split.toEquiv]
  let μ : PMF (((↥(layerSetLE m r) → ZMod 2) × (↥(layerSetGT m r) → ZMod 2)) ×
      ((↥S → ZMod 2) × (↥(layerSetGT m r) → ZMod 2))) :=
    (rmNoisePMF m δ h0 h1).map fun w ↦
      ((projFull (layerSetLE m r) w, 0), (projFull S w, projFull (layerSetGT m r) w))
  have hL : (((rmFullJointPMF m δ h0 h1).map fun p ↦
      (projFull S p.1, (p.2, projFull (layerSetGT m r) p.1))).map Ψ) =
      ((PMF.uniformFintype ((↥(layerSetLE m r) → ZMod 2) × (↥(layerSetGT m r) → ZMod 2))).bind
        fun u ↦ μ.map fun p ↦ (p.1, p.2, u + p.1)).map fun x ↦ (x.2.1.1, (x.2.1.2, x.2.2)) := by
    rw [rmFullJointPMF_def, hsplit_unif]
    simp only [μ, rmNoisePMF_def, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1; funext u; congr 1; funext z
    have hu1 : projFull (layerSetLE m r) (e_split.symm u) = u.1 := by
      simp [e_split, projFull_inclFull_of_disjoint (disjoint_layerSetLE_layerSetGT m r)]
    have hu2 : projFull (layerSetGT m r) (e_split.symm u) = u.2 := by
      simp [e_split, projFull_inclFull_of_disjoint (disjoint_layerSetLE_layerSetGT m r).symm]
    refine Prod.ext (funext fun s ↦ by
      dsimp only [Ψ, Equiv.coe_fn_mk]
      simp only [map_add, LinearEquiv.symm_apply_apply, Pi.add_apply]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add])
      (Prod.ext (funext fun s ↦ by
        dsimp only [Ψ, Φ_cond, Equiv.coe_fn_mk]
        simp only [map_add, LinearEquiv.symm_apply_apply, Pi.add_apply]
        rw [add_comm (projFull (layerSetGT m r) (e_split.symm u) s), add_assoc,
          CharTwo.add_self_eq_zero, add_zero])
        (Prod.ext (by simp [Ψ, Φ_cond, hu1]) (by simp [Ψ, Φ_cond, hu2])))
  rw [← pmfCondEnt_drop_indep
    ((rmNoisePMF m δ h0 h1).map fun w ↦ (projFull S w, projFull (layerSetGT m r) w))
    (PMF.uniformFintype ((↥(layerSetLE m r) → ZMod 2) × (↥(layerSetGT m r) → ZMod 2)))]
  congr 1; rw [hL, uniformFintype_add_indep μ]
  simp only [μ, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- Compact notation identity: $H(U_r \mid Y, U_{> r}) = f_{m, r}$. -/
theorem rmLayerEntropy_eq_fullJoint (m r : ℕ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Additive.pmfCondEnt ((rmFullJointPMF m δ h0 h1).map fun p ↦
      (projFull (layerSet m r) p.1, (p.2, projFull (layerSetGT m (r : ℤ)) p.1))) =
      rmLayerEntropy m r δ h0 h1 :=
  rmFullJoint_cond_eq_rmNoise (layerSet m r) (r : ℤ) δ h0 h1

/-- Compact notation identity: $H(U_{\le r} \mid Y, U_{> r}) = a_{m, r}$. -/
theorem rmLayerCumEntropy_eq_fullJoint (m : ℕ) (r : ℤ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Additive.pmfCondEnt ((rmFullJointPMF m δ h0 h1).map fun p ↦
      (projFull (layerSetLE m r) p.1, (p.2, projFull (layerSetGT m r) p.1))) =
      rmLayerCumEntropy m r δ h0 h1 :=
  rmFullJoint_cond_eq_rmNoise (layerSetLE m r) r δ h0 h1

/-- Code conditional entropy of `TauCeti.reedMullerCode (ZMod 2) r m` equals $a_{m, r}$. -/
theorem codeCondEntropy_reedMullerCode (m : ℕ) (r : ℤ) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    codeCondEntropy (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1 =
      rmLayerCumEntropy m r δ h0 h1 := by
  let encLE : (↥(layerSetLE m r) → ZMod 2) ≃ₗ[ZMod 2] TauCeti.reedMullerCode (ZMod 2) r m :=
    (LinearEquiv.ofInjective ((rmEncoder m).toLinearMap.comp (inclFull (layerSetLE m r)))
      ((rmEncoder m).injective.comp (inclFull_injective (layerSetLE m r)))).trans
      (LinearEquiv.ofEq _ _ (range_rmEncoder_comp_inclFull m r))
  have hunif : Additive.uniformSubgroupPMF (TauCeti.reedMullerCode (ZMod 2) r m).toAddSubgroup =
      (PMF.uniformFintype (↥(layerSetLE m r) → ZMod 2)).map
        fun u ↦ rmEncoder m (inclFull (layerSetLE m r) u) := by
    classical
    ext x
    by_cases hx : x ∈ TauCeti.reedMullerCode (ZMod 2) r m
    · rw [Additive.uniformSubgroupPMF_apply_of_mem _ hx]
      have hu₀ : rmEncoder m (inclFull (layerSetLE m r) (encLE.symm ⟨x, hx⟩)) = x :=
        congrArg Subtype.val (encLE.apply_symm_apply ⟨x, hx⟩)
      conv_rhs => rw [← hu₀]
      rw [pmf_map_injective_apply (f := fun u ↦ rmEncoder m (inclFull (layerSetLE m r) u)) _
        (fun _ _ h ↦ inclFull_injective _ ((rmEncoder m).injective h)), PMF.uniformFintype_apply,
        ← Nat.card_eq_fintype_card, Nat.card_congr encLE.toEquiv]; rfl
    · rw [Additive.uniformSubgroupPMF_apply_of_notMem _ hx, PMF.map_apply, tsum_eq_zero_iff.mpr]
      intro u
      have hmem : rmEncoder m (inclFull (layerSetLE m r) u) ∈
          TauCeti.reedMullerCode (ZMod 2) r m := by
        rw [← range_rmEncoder_comp_inclFull]; exact ⟨u, rfl⟩
      rw [ite_eq_right (show x ≠ rmEncoder m (inclFull (layerSetLE m r) u) from
        fun h ↦ hx (h ▸ hmem))]
  let e_split := splitEquiv (disjoint_layerSetLE_layerSetGT m r) (layerSetLE_union_layerSetGT m r)
  let eY : ((Fin m → ZMod 2) → ZMod 2) ≃
      (↥(layerSetGT m r) → ZMod 2) × (↥(layerSetLE m r) → ZMod 2) :=
    (rmEncoder m).symm.toEquiv.trans (e_split.toEquiv.trans (Equiv.prodComm _ _))
  have h1' : codeCondEntropy (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1 =
      Additive.pmfCondEnt ((codeChannelJointPMF (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1).map
        fun p ↦ (projFull (layerSetLE m r) ((rmEncoder m).symm p.1 + (rmEncoder m).symm p.2),
          eY p.2)) := by
    rw [codeCondEntropy_def, Additive.pmfCondEnt_def, Additive.pmfCondEnt_def,
      show ((codeChannelJointPMF (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1).map
        fun p ↦ (projFull (layerSetLE m r) ((rmEncoder m).symm p.1 + (rmEncoder m).symm p.2),
          eY p.2)).map Prod.snd =
        ((codeChannelJointPMF (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1).map Prod.snd).map eY
        by simp [PMF.map_comp, Function.comp_def],
      Additive.pmfEntropyBase_two_map_of_injective _ eY.injective]
    congr 1; rw [pmfEntropyBase_two_eq_div, pmfEntropyBase_two_eq_div]; congr 1
    refine ((InformationTheory.pmfShannonEntropyReal_map_eq_iff _ _).mpr ?_).symm
    intro p₁ hp₁ p₂ hp₂ heq
    have hp2 : p₁.2 = p₂.2 := eY.injective (congrArg Prod.snd heq)
    have hmem : ∀ p ∈ (codeChannelJointPMF (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1).support,
        p.1 ∈ TauCeti.reedMullerCode (ZMod 2) r m := fun p hp ↦ by
      classical
      by_contra hnot
      apply ((codeChannelJointPMF _ δ h0 h1).mem_support_iff p).mp hp
      rw [codeChannelJointPMF_def, PMF.bind_apply]
      refine tsum_eq_zero_iff.mpr fun x ↦ ?_
      by_cases hx : x = p.1
      · subst hx; rw [Additive.uniformSubgroupPMF_apply_of_notMem _ hnot, zero_mul]
      · exact mul_eq_zero_of_right _ (by
          rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun z ↦
            ite_eq_right (show p ≠ (x, x + z) from fun h ↦ hx (congrArg Prod.fst h).symm))
    have hfst : projFull (layerSetLE m r) ((rmEncoder m).symm p₁.1) =
        projFull (layerSetLE m r) ((rmEncoder m).symm p₂.1) := by
      have h := congrArg Prod.fst heq; dsimp only at h
      rw [hp2, map_add, map_add] at h; exact add_right_cancel h
    exact Prod.ext ((rmEncoder m).symm.injective (e_split.injective (Prod.ext hfst
      ((mem_reedMullerCode_iff_rmEncoder_symm.mp (hmem p₁ hp₁)).trans
        (mem_reedMullerCode_iff_rmEncoder_symm.mp (hmem p₂ hp₂)).symm)))) hp2
  rw [h1']
  let μ : PMF ((↥(layerSetLE m r) → ZMod 2) × (↥(layerSetGT m r) → ZMod 2)) :=
    (rmNoisePMF m δ h0 h1).map fun w ↦ (projFull (layerSetLE m r) w, projFull (layerSetGT m r) w)
  have hlaw : ((codeChannelJointPMF (TauCeti.reedMullerCode (ZMod 2) r m) δ h0 h1).map fun p ↦
      (projFull (layerSetLE m r) ((rmEncoder m).symm p.1 + (rmEncoder m).symm p.2), eY p.2)) =
      (μ.bind fun q ↦ (PMF.uniformFintype (↥(layerSetLE m r) → ZMod 2)).map
        fun v ↦ (q.1, (q.2, v))) := by
    rw [codeChannelJointPMF_def, hunif, ← uniformFintype_add_indep μ]
    simp only [μ, rmNoisePMF_def, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1; funext u; congr 1; funext z
    simp only [map_add, LinearEquiv.symm_apply_apply, eY, Equiv.trans_apply,
      LinearEquiv.coe_toEquiv, Equiv.prodComm_apply, e_split, splitEquiv_apply,
      projFull_inclFull_apply,
      projFull_inclFull_of_disjoint (disjoint_layerSetLE_layerSetGT m r).symm]
    refine Prod.ext (funext fun s ↦ by
      simp only [Pi.add_apply]; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add])
      (Prod.ext (by simp) rfl)
  rw [hlaw, pmfCondEnt_drop_indep, rmLayerCumEntropy_def]

end EntropyAndBSC

/-! ### 4. General linear symmetries and noise invariance -/

section GeneralLinearSymmetries

/-- Transpose anti-involution on `GL (Fin m) (ZMod 2)` via
`Matrix.GeneralLinearGroup.transposeMulEquiv`. -/
def glTranspose {m : ℕ} (A : GL (Fin m) (ZMod 2)) : GL (Fin m) (ZMod 2) :=
  (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin m) A).unop

@[simp] theorem glTranspose_val {m : ℕ} (A : GL (Fin m) (ZMod 2)) : (glTranspose A).val = A.valᵀ :=
  Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv (n := Fin m) A

@[simp] theorem glTranspose_glTranspose {m : ℕ} (A : GL (Fin m) (ZMod 2)) :
    glTranspose (glTranspose A) = A := by ext i j; simp

@[simp] theorem glTranspose_one {m : ℕ} : glTranspose (1 : GL (Fin m) (ZMod 2)) = 1 := by
  ext i j; simp [Matrix.one_apply, eq_comm]

theorem glTranspose_mul {m : ℕ} (A B : GL (Fin m) (ZMod 2)) :
    glTranspose (A * B) = glTranspose B * glTranspose A :=
  Units.ext <| by simp [Matrix.transpose_mul]

@[simp] theorem glTranspose_inv {m : ℕ} (A : GL (Fin m) (ZMod 2)) :
    glTranspose A⁻¹ = (glTranspose A)⁻¹ := by
  apply mul_left_cancel (a := glTranspose A)
  rw [← glTranspose_mul, inv_mul_cancel, glTranspose_one, mul_inv_cancel]

/-- Evaluation-side linear action $g_A^{\mathrm{eval}}(f)(x) = f(A x)$, constructed via
`TauCeti.glFuncRep (ZMod 2) m (glTranspose A)`. -/
def gEval (m : ℕ) (A : GL (Fin m) (ZMod 2)) :
    ((Fin m → ZMod 2) → ZMod 2) ≃ₗ[ZMod 2] ((Fin m → ZMod 2) → ZMod 2) :=
  LinearEquiv.ofLinearMap
    (TauCeti.glFuncRep (ZMod 2) m (glTranspose A))
    (TauCeti.glFuncRep (ZMod 2) m (glTranspose A⁻¹))
    (by rw [← Module.End.mul_eq_comp, ← map_mul, ← glTranspose_mul, inv_mul_cancel,
      glTranspose_one, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, ← glTranspose_mul, mul_inv_cancel,
      glTranspose_one, map_one]; rfl)

@[simp, grind =] theorem gEval_apply (m : ℕ) (A : GL (Fin m) (ZMod 2))
    (f : (Fin m → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) : gEval m A f x = f (A.val *ᵥ x) := by
  change TauCeti.glFuncRep (ZMod 2) m (glTranspose A) f x = f (A.val *ᵥ x)
  rw [TauCeti.glFuncRep_apply, glTranspose_val, Matrix.vecMul_transpose]

theorem gEval_toLinearMap (m : ℕ) (A : GL (Fin m) (ZMod 2)) :
    (gEval m A).toLinearMap = TauCeti.glFuncRep (ZMod 2) m (glTranspose A) := (rfl)

@[simp] theorem gEval_symm (m : ℕ) (A : GL (Fin m) (ZMod 2)) : (gEval m A).symm = gEval m A⁻¹ := by
  ext f x; simp [gEval, glTranspose_inv]

/-- `gEval m A` acts as a coordinate permutation `f ↦ f ∘ σ` on `Fin m → ZMod 2`. -/
theorem gEval_eq_comp_perm (m : ℕ) (A : GL (Fin m) (ZMod 2)) :
    ∃ σ : Equiv.Perm (Fin m → ZMod 2), ∀ f, gEval m A f = f ∘ σ :=
  ⟨{ toFun := fun x ↦ A.val *ᵥ x, invFun := fun x ↦ (A⁻¹).val *ᵥ x
     left_inv := fun x ↦ by simp [Matrix.mulVec_mulVec]
     right_inv := fun x ↦ by simp [Matrix.mulVec_mulVec] },
    fun f ↦ funext fun x ↦ gEval_apply m A f x⟩

/-- `gEval m A` preserves every Reed–Muller code `TauCeti.reedMullerCode (ZMod 2) r m`. -/
theorem gEval_mem_reedMullerCode {m : ℕ} {r : ℤ} (A : GL (Fin m) (ZMod 2))
    {f : (Fin m → ZMod 2) → ZMod 2} (hf : f ∈ TauCeti.reedMullerCode (ZMod 2) r m) :
    gEval m A f ∈ TauCeti.reedMullerCode (ZMod 2) r m :=
  TauCeti.glFuncRep_mem_reedMullerCode (ZMod 2) (glTranspose A) hf

/-- Coefficient-side linear action $g_A^{\mathrm{coef}} = f_{RM}^{-1} \circ g_A^{\mathrm{eval}}
\circ f_{RM}$ on $\mathbb{F}_2^{2^{[m]}}$. -/
def gCoef (m : ℕ) (A : GL (Fin m) (ZMod 2)) :
    (Finset (Fin m) → ZMod 2) ≃ₗ[ZMod 2] (Finset (Fin m) → ZMod 2) :=
  (rmEncoder m).trans ((gEval m A).trans (rmEncoder m).symm)

theorem gCoef_apply (m : ℕ) (A : GL (Fin m) (ZMod 2)) (u : Finset (Fin m) → ZMod 2) :
    gCoef m A u = (rmEncoder m).symm (gEval m A (rmEncoder m u)) := (rfl)

@[simp] theorem gCoef_symm (m : ℕ) (A : GL (Fin m) (ZMod 2)) : (gCoef m A).symm = gCoef m A⁻¹ := by
  ext u S; simp [gCoef]

theorem gCoef_one (m : ℕ) : gCoef m 1 = LinearEquiv.refl (ZMod 2) _ :=
  LinearEquiv.ext fun u ↦ by
    have h1 : gEval m 1 (rmEncoder m u) = rmEncoder m u := funext fun x ↦ by simp [gEval_apply]
    rw [gCoef_apply, h1, LinearEquiv.symm_apply_apply]; rfl

theorem gCoef_mul (m : ℕ) (A B : GL (Fin m) (ZMod 2)) (u : Finset (Fin m) → ZMod 2) :
    gCoef m (B * A) u = gCoef m A (gCoef m B u) := by
  simp only [gCoef, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  congr 1; ext x; simp [gEval_apply, Matrix.mulVec_mulVec]

/-- Upper-triangular vanishing: `gCoef m A` sends degree-`≤ r` vectors into degree-`≤ r` vectors. -/
theorem projFull_gt_gCoef_inclFull_le (m : ℕ) (r : ℤ) (A : GL (Fin m) (ZMod 2))
    (v : layerSetLE m r → ZMod 2) :
    projFull (layerSetGT m r) (gCoef m A (inclFull (layerSetLE m r) v)) = 0 :=
  mem_reedMullerCode_iff_rmEncoder_symm.mp <| gEval_mem_reedMullerCode A <| by
    rw [← range_rmEncoder_comp_inclFull]; exact ⟨v, rfl⟩

private lemma gCoefLE_cancel (m : ℕ) (r : ℤ) (A B : GL (Fin m) (ZMod 2)) (hAB : A * B = 1)
    (v : layerSetLE m r → ZMod 2) :
    projFull (layerSetLE m r) (gCoef m B (inclFull (layerSetLE m r)
      (projFull (layerSetLE m r) (gCoef m A (inclFull (layerSetLE m r) v))))) = v := by
  have hd := inclFull_le_add_inclFull_gt m r (gCoef m A (inclFull (layerSetLE m r) v))
  rw [projFull_gt_gCoef_inclFull_le, map_zero, add_zero] at hd
  rw [hd, ← gCoef_mul, hAB, gCoef_one]; simp

/-- Restricted automorphism $g_{A, \le r}^{\mathrm{coef}}$ on $\mathbb{F}_2^{\binom{[m]}{\le r}}$
(Property `\label{prop:automorph}`). -/
def gCoefLE (m : ℕ) (r : ℤ) (A : GL (Fin m) (ZMod 2)) :
    (layerSetLE m r → ZMod 2) ≃ₗ[ZMod 2] (layerSetLE m r → ZMod 2) :=
  LinearEquiv.ofLinearMap
    ((projFull (layerSetLE m r)).comp ((gCoef m A).toLinearMap.comp (inclFull (layerSetLE m r))))
    ((projFull (layerSetLE m r)).comp ((gCoef m A⁻¹).toLinearMap.comp (inclFull (layerSetLE m r))))
    (LinearMap.ext fun v ↦ gCoefLE_cancel m r A⁻¹ A (inv_mul_cancel A) v)
    (LinearMap.ext fun v ↦ gCoefLE_cancel m r A A⁻¹ (mul_inv_cancel A) v)

@[simp]
theorem gCoefLE_apply (m : ℕ) (r : ℤ) (A : GL (Fin m) (ZMod 2)) (v : layerSetLE m r → ZMod 2) :
    gCoefLE m r A v = projFull (layerSetLE m r) (gCoef m A (inclFull (layerSetLE m r) v)) := (rfl)

private lemma gCoefGT_cancel (m : ℕ) (r : ℤ) (A B : GL (Fin m) (ZMod 2)) (hAB : A * B = 1)
    (v : layerSetGT m r → ZMod 2) :
    projFull (layerSetGT m r) (gCoef m B (inclFull (layerSetGT m r)
      (projFull (layerSetGT m r) (gCoef m A (inclFull (layerSetGT m r) v))))) = v := by
  have h := congrArg (fun x ↦ projFull (layerSetGT m r) (gCoef m B x))
    (inclFull_le_add_inclFull_gt m r (gCoef m A (inclFull (layerSetGT m r) v)))
  rw [map_add, map_add, projFull_gt_gCoef_inclFull_le, zero_add, ← gCoef_mul, hAB, gCoef_one] at h
  simpa using h

/-- Induced quotient automorphism $g_{A, > r}^{\mathrm{coef}}$ on $\mathbb{F}_2^{\binom{[m]}{> r}}$
(Corollary `\label{corr:automorph}`). -/
def gCoefGT (m : ℕ) (r : ℤ) (A : GL (Fin m) (ZMod 2)) :
    (layerSetGT m r → ZMod 2) ≃ₗ[ZMod 2] (layerSetGT m r → ZMod 2) :=
  LinearEquiv.ofLinearMap
    ((projFull (layerSetGT m r)).comp ((gCoef m A).toLinearMap.comp (inclFull (layerSetGT m r))))
    ((projFull (layerSetGT m r)).comp ((gCoef m A⁻¹).toLinearMap.comp (inclFull (layerSetGT m r))))
    (LinearMap.ext fun v ↦ gCoefGT_cancel m r A⁻¹ A (inv_mul_cancel A) v)
    (LinearMap.ext fun v ↦ gCoefGT_cancel m r A A⁻¹ (mul_inv_cancel A) v)

@[simp]
theorem gCoefGT_apply (m : ℕ) (r : ℤ) (A : GL (Fin m) (ZMod 2)) (v : layerSetGT m r → ZMod 2) :
    gCoefGT m r A v = projFull (layerSetGT m r) (gCoef m A (inclFull (layerSetGT m r) v)) := (rfl)

/-- Projection of `gCoef m A w` onto `layerSetGT m r` depends only on `projFull (layerSetGT m r) w`
(Corollary `\label{corr:automorph}`). -/
theorem projFull_gt_gCoef (m : ℕ) (r : ℤ) (A : GL (Fin m) (ZMod 2))
    (w : Finset (Fin m) → ZMod 2) :
    projFull (layerSetGT m r) (gCoef m A w) = gCoefGT m r A (projFull (layerSetGT m r) w) := by
  conv_lhs => rw [← inclFull_le_add_inclFull_gt m r w]
  rw [map_add, map_add, projFull_gt_gCoef_inclFull_le, zero_add, gCoefGT_apply]

private lemma inclFull_three_way (m r : ℕ) (w : Finset (Fin m) → ZMod 2) :
    inclFull (layerSetLE m ((r : ℤ) - 1)) (projFull (layerSetLE m ((r : ℤ) - 1)) w) +
      inclFull (layerSet m r) (projFull (layerSet m r) w) +
      inclFull (layerSetGT m (r : ℤ)) (projFull (layerSetGT m (r : ℤ)) w) = w := by
  ext S
  by_cases h1 : S ∈ layerSetLE m ((r : ℤ) - 1)
  · simp [h1, Finset.disjoint_left.mp (disjoint_layerSetLE_pred_layerSet m r) h1,
      Finset.disjoint_left.mp (disjoint_layerSetLE_layerSetGT m (r : ℤ))
        (layerSetLE_pred_union_layerSet m r ▸ Finset.mem_union_left _ h1)]
  · by_cases h2 : S ∈ layerSet m r
    · simp [h1, h2, Finset.disjoint_left.mp (disjoint_layerSet_layerSetGT m r) h2]
    · have h3 : S ∈ layerSetGT m (r : ℤ) := by
        have := mem_layerSetLE_iff.not.mp h1; have := mem_layerSet_iff.not.mp h2
        exact mem_layerSetGT_iff.mpr (by omega)
      simp [h1, h2, h3]

private lemma projFull_gt_gCoef_inclFull_layer (m r : ℕ) (A : GL (Fin m) (ZMod 2))
    (v : layerSet m r → ZMod 2) :
    projFull (layerSetGT m (r : ℤ)) (gCoef m A (inclFull (layerSet m r) v)) = 0 := by
  have hsub : inclFull (layerSet m r) v =
      inclFull (layerSetLE m (r : ℤ))
        (projFull (layerSetLE m (r : ℤ)) (inclFull (layerSet m r) v)) := by
    ext S; by_cases hS : S ∈ layerSet m r
    · simp [hS, layerSet_subset_layerSetLE m r hS]
    · by_cases hSle : S ∈ layerSetLE m (r : ℤ) <;> simp [hS, hSle]
  rw [hsub]; exact projFull_gt_gCoef_inclFull_le m (r : ℤ) A _

private lemma gCoefR_cancel (m r : ℕ) (A B : GL (Fin m) (ZMod 2)) (hAB : A * B = 1)
    (v : layerSet m r → ZMod 2) :
    projFull (layerSet m r) (gCoef m B (inclFull (layerSet m r)
      (projFull (layerSet m r) (gCoef m A (inclFull (layerSet m r) v))))) = v := by
  have hdec := inclFull_three_way m r (gCoef m A (inclFull (layerSet m r) v))
  rw [projFull_gt_gCoef_inclFull_layer, map_zero, add_zero] at hdec
  have h := congrArg (fun x ↦ projFull (layerSet m r) (gCoef m B x)) hdec
  have hkill : projFull (layerSet m r) (gCoef m B (inclFull (layerSetLE m ((r : ℤ) - 1))
      (projFull (layerSetLE m ((r : ℤ) - 1)) (gCoef m A (inclFull (layerSet m r) v))))) = 0 :=
    funext fun T ↦ congrFun (projFull_gt_gCoef_inclFull_le m ((r : ℤ) - 1) B _)
      ⟨T.1, layerSetGT_pred_eq_union m r ▸ Finset.mem_union_left _ T.2⟩
  rw [map_add, map_add, hkill, zero_add, ← gCoef_mul, hAB, gCoef_one] at h; simpa using h

/-- Single-layer automorphism $g_{A, r}^{\mathrm{coef}}$ on $\mathbb{F}_2^{\binom{[m]}{r}}$
(Corollary `\label{corr:automorph}`). -/
def gCoefR (m r : ℕ) (A : GL (Fin m) (ZMod 2)) :
    (layerSet m r → ZMod 2) ≃ₗ[ZMod 2] (layerSet m r → ZMod 2) :=
  LinearEquiv.ofLinearMap
    ((projFull (layerSet m r)).comp ((gCoef m A).toLinearMap.comp (inclFull (layerSet m r))))
    ((projFull (layerSet m r)).comp ((gCoef m A⁻¹).toLinearMap.comp (inclFull (layerSet m r))))
    (LinearMap.ext fun v ↦ gCoefR_cancel m r A⁻¹ A (inv_mul_cancel A) v)
    (LinearMap.ext fun v ↦ gCoefR_cancel m r A A⁻¹ (mul_inv_cancel A) v)

@[simp]
theorem gCoefR_apply (m r : ℕ) (A : GL (Fin m) (ZMod 2)) (v : layerSet m r → ZMod 2) :
    gCoefR m r A v = projFull (layerSet m r) (gCoef m A (inclFull (layerSet m r) v)) := (rfl)

/-- `gCoefR m r A` conjugates via `rmQuotientEquiv m r` to
`TauCeti.glReedMullerQuotientRep (ZMod 2) r m (glTranspose A)`. -/
theorem rmQuotientEquiv_gCoefR (m r : ℕ) (A : GL (Fin m) (ZMod 2)) (v : layerSet m r → ZMod 2) :
    rmQuotientEquiv m r (gCoefR m r A v) =
      TauCeti.glReedMullerQuotientRep (ZMod 2) r m (glTranspose A) (rmQuotientEquiv m r v) := by
  rw [rmQuotientEquiv_apply, rmQuotientEquiv_apply, TauCeti.glReedMullerQuotientRep_apply_mk,
    Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
    TauCeti.coe_glReedMullerRep_apply, ← gEval_toLinearMap,
    mem_reedMullerCode_iff_rmEncoder_symm, map_sub, LinearEquiv.symm_apply_apply]
  have hgt_rhs := projFull_gt_gCoef_inclFull_layer m r A v
  ext ⟨T, hT⟩
  change inclFull (layerSet m r) (gCoefR m r A v) T - gCoef m A (inclFull (layerSet m r) v) T = 0
  rw [layerSetGT_pred_eq_union] at hT
  rcases Finset.mem_union.mp hT with hSr | hSgt
  · simp [hSr]
  · have hnot : T ∉ layerSet m r :=
      Finset.disjoint_right.mp (disjoint_layerSet_layerSetGT m r) hSgt
    have h0 : gCoef m A (inclFull (layerSet m r) v) T = 0 := congrFun hgt_rhs ⟨T, hSgt⟩
    simp [hnot, h0]

/-- Group homomorphism `(GL (Fin m) (ZMod 2))ᵐᵒᵖ →* ((layerSet m r → ZMod 2) ≃ₗ[ZMod 2] _)`
sending `op A` to `gCoefR m r A`. -/
def gCoefRHom (m r : ℕ) :
    (GL (Fin m) (ZMod 2))ᵐᵒᵖ →* ((layerSet m r → ZMod 2) ≃ₗ[ZMod 2] (layerSet m r → ZMod 2)) where
  toFun A := gCoefR m r A.unop
  map_one' := LinearEquiv.ext fun v ↦ by
    change gCoefR m r 1 v = v; rw [gCoefR_apply, gCoef_one]; simp
  map_mul' A B := LinearEquiv.ext fun v ↦ (rmQuotientEquiv m r).injective <| by
    change rmQuotientEquiv m r (gCoefR m r (B.unop * A.unop) v) =
      rmQuotientEquiv m r (gCoefR m r A.unop (gCoefR m r B.unop v))
    rw [rmQuotientEquiv_gCoefR, rmQuotientEquiv_gCoefR, rmQuotientEquiv_gCoefR, glTranspose_mul,
      map_mul, mul_apply_eq_comp]

@[simp]
theorem gCoefRHom_apply (m r : ℕ) (A : GL (Fin m) (ZMod 2)) :
    gCoefRHom m r (MulOpposite.op A) = gCoefR m r A := (rfl)

/-- Cross-block map $\pi_{0, > r} = \mathrm{proj}_{\le r} \circ g_A^{\mathrm{coef}} \circ
\mathrm{incl}_{> r}$. -/
def piZeroGT (m : ℕ) (r : ℤ) (A : GL (Fin m) (ZMod 2)) :
    (layerSetGT m r → ZMod 2) →ₗ[ZMod 2] (layerSetLE m r → ZMod 2) :=
  (projFull (layerSetLE m r)).comp ((gCoef m A).toLinearMap.comp (inclFull (layerSetGT m r)))

/-- Cross-block map $\pi_{> r} = \mathrm{proj}_r \circ g_A^{\mathrm{coef}} \circ
\mathrm{incl}_{> r}$. -/
def piGT (m r : ℕ) (A : GL (Fin m) (ZMod 2)) :
    (layerSetGT m (r : ℤ) → ZMod 2) →ₗ[ZMod 2] (layerSet m r → ZMod 2) :=
  (projFull (layerSet m r)).comp ((gCoef m A).toLinearMap.comp (inclFull (layerSetGT m (r : ℤ))))

/-- Block decomposition of `(gCoef m A w)_{≤ r}`. -/
theorem projFull_le_gCoef (m : ℕ) (r : ℤ) (A : GL (Fin m) (ZMod 2))
    (w : Finset (Fin m) → ZMod 2) :
    projFull (layerSetLE m r) (gCoef m A w) =
      gCoefLE m r A (projFull (layerSetLE m r) w) +
        piZeroGT m r A (projFull (layerSetGT m r) w) := by
  conv_lhs => rw [← inclFull_le_add_inclFull_gt m r w]
  rw [map_add, map_add]; rfl

/-- Block decomposition of `(gCoef m A w)_r`. -/
theorem projFull_layer_gCoef (m r : ℕ) (A : GL (Fin m) (ZMod 2))
    (w : Finset (Fin m) → ZMod 2) :
    projFull (layerSet m r) (gCoef m A w) =
      gCoefR m r A (projFull (layerSet m r) w) +
        piGT m r A (projFull (layerSetGT m (r : ℤ)) w) := by
  conv_lhs => rw [← inclFull_three_way m r w]
  rw [map_add, map_add, map_add, map_add]
  have hkill : projFull (layerSet m r) (gCoef m A (inclFull (layerSetLE m ((r : ℤ) - 1))
      (projFull (layerSetLE m ((r : ℤ) - 1)) w))) = 0 :=
    funext fun T ↦ congrFun (projFull_gt_gCoef_inclFull_le m ((r : ℤ) - 1) A _)
      ⟨T.1, layerSetGT_pred_eq_union m r ▸ Finset.mem_union_left _ T.2⟩
  rw [hkill, zero_add]; rfl

/-- Noise invariance under `gCoef m A`:
`(rmNoisePMF m δ).map (gCoef m A) = rmNoisePMF m δ`. -/
theorem rmNoisePMF_map_gCoef (m : ℕ) (A : GL (Fin m) (ZMod 2))
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (rmNoisePMF m δ h0 h1).map (gCoef m A) = rmNoisePMF m δ h0 h1 := by
  obtain ⟨σ, hσ⟩ := gEval_eq_comp_perm m A
  rw [rmNoisePMF, PMF.map_comp]
  have hfun : (gCoef m A : _ → _) ∘ (rmEncoder m).symm = (rmEncoder m).symm ∘ (fun z ↦ z ∘ σ) :=
    funext fun z ↦ by simp [gCoef, hσ]
  rw [hfun, ← PMF.map_comp, bscNoisePMF_map_perm]

/-- Marginal invariance of `rmNoisePMF` on `layerSetGT m r`. -/
theorem rmNoisePMF_gt_apply_gCoefGT (m : ℕ) (r : ℤ) (A : GL (Fin m) (ZMod 2))
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (wgt : layerSetGT m r → ZMod 2) :
    ((rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m r))) (gCoefGT m r A wgt) =
      ((rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m r))) wgt := by
  have hpush : (((rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m r))).map (gCoefGT m r A)) =
      (rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m r)) := by
    rw [PMF.map_comp, show (gCoefGT m r A : _ → _) ∘ projFull (layerSetGT m r) =
      projFull (layerSetGT m r) ∘ gCoef m A from funext fun w ↦ (projFull_gt_gCoef m r A w).symm,
      ← PMF.map_comp, rmNoisePMF_map_gCoef]
  conv_lhs => rw [← hpush]
  exact pmf_map_injective_apply _ (gCoefGT m r A).injective wgt

/-- Joint layer invariance: the law of `(W_r, W_{> r})` is invariant under
`(w_r, w_{> r}) ↦ (gCoefR m r A w_r + piGT m r A w_{> r}, gCoefGT m r A w_{> r})`. -/
theorem rmNoisePMF_layer_gt_apply_gCoef (m r : ℕ) (A : GL (Fin m) (ZMod 2))
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (wr : layerSet m r → ZMod 2) (wgt : layerSetGT m (r : ℤ) → ZMod 2) :
    ((rmNoisePMF m δ h0 h1).map fun w ↦
        (projFull (layerSet m r) w, projFull (layerSetGT m (r : ℤ)) w))
      (gCoefR m r A wr + piGT m r A wgt, gCoefGT m (r : ℤ) A wgt) =
      ((rmNoisePMF m δ h0 h1).map fun w ↦
        (projFull (layerSet m r) w, projFull (layerSetGT m (r : ℤ)) w)) (wr, wgt) := by
  let ψ : (layerSet m r → ZMod 2) × (layerSetGT m (r : ℤ) → ZMod 2) →
      (layerSet m r → ZMod 2) × (layerSetGT m (r : ℤ) → ZMod 2) :=
    fun p ↦ (gCoefR m r A p.1 + piGT m r A p.2, gCoefGT m (r : ℤ) A p.2)
  have hψ_inj : Function.Injective ψ := fun p₁ p₂ h ↦ by
    have h2 : p₁.2 = p₂.2 := (gCoefGT m (r : ℤ) A).injective (congrArg Prod.snd h)
    have hf := congrArg Prod.fst h; dsimp only [ψ] at hf; rw [h2] at hf
    exact Prod.ext ((gCoefR m r A).injective (add_right_cancel hf)) h2
  have hpush : (((rmNoisePMF m δ h0 h1).map fun w ↦
        (projFull (layerSet m r) w, projFull (layerSetGT m (r : ℤ)) w)).map ψ) =
      ((rmNoisePMF m δ h0 h1).map fun w ↦
        (projFull (layerSet m r) w, projFull (layerSetGT m (r : ℤ)) w)) := by
    rw [PMF.map_comp,
      show ψ ∘ (fun w ↦ (projFull (layerSet m r) w, projFull (layerSetGT m (r : ℤ)) w)) =
        (fun w ↦ (projFull (layerSet m r) w, projFull (layerSetGT m (r : ℤ)) w)) ∘ gCoef m A from
        funext fun w ↦ Prod.ext (projFull_layer_gCoef m r A w).symm
          (projFull_gt_gCoef m (r : ℤ) A w).symm,
      ← PMF.map_comp, rmNoisePMF_map_gCoef]
  conv_lhs => rw [← hpush]
  exact pmf_map_injective_apply _ hψ_inj (wr, wgt)

/-- Conditional layer invariance:
$\mathbb{P}(W_r = g_{A,r}(w_r) + \pi_{>r}(w_{>r}) \mid W_{>r} = g_{A,>r}(w_{>r})) =
\mathbb{P}(W_r = w_r \mid W_{>r} = w_{>r})$. -/
theorem rmNoisePMF_cond_layer_apply_gCoef (m r : ℕ) (A : GL (Fin m) (ZMod 2))
    (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (wr : layerSet m r → ZMod 2) (wgt : layerSetGT m (r : ℤ) → ZMod 2)
    (hgt : ((rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m (r : ℤ)))) wgt ≠ 0) :
    let ρ := (rmNoisePMF m δ h0 h1).map fun w ↦
      (projFull (layerSet m r) w, projFull (layerSetGT m (r : ℤ)) w)
    have hgt0 : ρ.map Prod.snd wgt ≠ 0 := by
      rwa [show ρ.map Prod.snd = (rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m (r : ℤ))) by
        simp [ρ, PMF.map_comp, Function.comp_def]]
    have hgt' : ρ.map Prod.snd (gCoefGT m (r : ℤ) A wgt) ≠ 0 := by
      rw [show ρ.map Prod.snd = (rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m (r : ℤ))) by
        simp [ρ, PMF.map_comp, Function.comp_def], rmNoisePMF_gt_apply_gCoefGT]
      exact hgt
    ((ρ.fiberCond Prod.snd (gCoefGT m (r : ℤ) A wgt) hgt').map Prod.fst)
        (gCoefR m r A wr + piGT m r A wgt) =
      ((ρ.fiberCond Prod.snd wgt hgt0).map Prod.fst) wr := by
  intro ρ hgt0 hgt'; classical
  have hfiber_eval : ∀ (y : layerSetGT m (r : ℤ) → ZMod 2) (hy : ρ.map Prod.snd y ≠ 0)
      (x : layerSet m r → ZMod 2),
      ((ρ.fiberCond Prod.snd y hy).map Prod.fst) x = ρ (x, y) * (ρ.map Prod.snd y)⁻¹ := by
    intro y hy x; rw [PMF.map_apply, tsum_eq_single (x, y)]
    · simp [PMF.fiberCond_apply]
    · intro p hp; by_cases h1' : x = p.1
      · simp [PMF.fiberCond_apply, show p.2 ≠ y from fun h ↦ hp (Prod.ext h1'.symm h)]
      · rw [ite_eq_right h1']
  rw [hfiber_eval _ hgt', hfiber_eval _ hgt0, rmNoisePMF_layer_gt_apply_gCoef,
    show ρ.map Prod.snd = (rmNoisePMF m δ h0 h1).map (projFull (layerSetGT m (r : ℤ))) by
      simp [ρ, PMF.map_comp, Function.comp_def],
    rmNoisePMF_gt_apply_gCoefGT]

end GeneralLinearSymmetries

end Papers.arxiv_2411_13493
