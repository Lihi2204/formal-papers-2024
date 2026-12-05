module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, Hilal Hama Karim, Gaurav
   Kucheriya, "On Turán-Type Problems and the Abstract Chromatic Number", arXiv:2410.09617v1,
   https://arxiv.org/abs/2410.09617v1, DOI: https://doi.org/10.37236/13541. Original paper
   copyright (c) 2024 Dániel Gerbner, Hilal Hama Karim, Gaurav Kucheriya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09617.AbstractChromatic
public import Mathlib.Combinatorics.SimpleGraph.Copy

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity

/-!
# Labeled Copy Counts and `k`-ESS Supersaturation Transfer

Formalization of Section 2 Theorem 2.3 (`k`-ESS-supersat transfer) and the edge-count
supersaturation benchmark from Section 3 (line 275) of Dániel Gerbner, Hilal Hama Karim, and Gaurav
Kucheriya, *On Turán-type problems and the abstract chromatic number*
(`main.tex`, lines 202–212 and 275), under standard Lean axioms.

## Main declarations

- **Labeled copy counts (`Papers.«arxiv-2410.09617»`)**: `copyCount`, `copyCount_def`,
  `copyCount_eq_zero_iff_free`, `copyCount_eq_zero_of_free`, `copyCount_pos_iff_isContained`,
  `copyCount_turan_le_mul_subsetCount`.
- **`k`-ESS supersaturation (Section 2, Theorem 2.3 & Section 3, line 275)**:
  `GraphParameter.IsESSSupersat`, `GraphParameter.IsESSSupersatWrt`,
  `exists_counterexample_essSupersat_suitable`, `GraphParameter.IsESSSupersat.wrt_of_isHereditary`,
  `GraphParameter.IsESSSupersat.wrt_of_isStronglyESS`, `isESSSupersat_edgeCountParameter`.

## Source correspondence

Corresponds to `main.tex` (in `Papers.«arxiv-2410.09617»`):
- Lines 202–212 (`Theorem 2.3`): `copyCount`, `GraphParameter.IsESSSupersat`,
  `GraphParameter.IsESSSupersatWrt`, `exists_counterexample_essSupersat_suitable`,
  `GraphParameter.IsESSSupersat.wrt_of_isHereditary`,
  `GraphParameter.IsESSSupersat.wrt_of_isStronglyESS`.
- Line 225 (double-counting Turán copies): `copyCount_turan_le_mul_subsetCount`.
- Line 275 (Section 3, edge-count supersaturation): `isESSSupersat_edgeCountParameter`.
-/

public section

namespace Papers.arxiv_2410_09617

open Filter Asymptotics SimpleGraph Finset

/-! ### 1. Labeled Copy Counts and Double-Counting Bound -/

section LabeledCopyCount

/-- The number of labeled copies of `F` in `G` (injective graph homomorphisms `F →g G`),
wrapping `SimpleGraph.labelledCopyCount G F`. -/
@[expose] noncomputable def copyCount {W V : Type*} [Fintype W] [Fintype V]
    (F : SimpleGraph W) (G : SimpleGraph V) : ℕ :=
  G.labelledCopyCount F

theorem copyCount_def {W V : Type*} [Fintype W] [Fintype V]
    (F : SimpleGraph W) (G : SimpleGraph V) :
    copyCount F G = G.labelledCopyCount F := rfl

/-- `copyCount F G = 0` if and only if `G` is `F`-free. -/
@[simp] theorem copyCount_eq_zero_iff_free {W V : Type*} [Fintype W] [Fintype V]
    (F : SimpleGraph W) (G : SimpleGraph V) :
    copyCount F G = 0 ↔ F.Free G :=
  G.labelledCopyCount_eq_zero

/-- If `G` is `F`-free, then `copyCount F G = 0`. -/
theorem copyCount_eq_zero_of_free {W V : Type*} [Fintype W] [Fintype V]
    {F : SimpleGraph W} {G : SimpleGraph V} (h : F.Free G) :
    copyCount F G = 0 :=
  (copyCount_eq_zero_iff_free F G).mpr h

/-- `0 < copyCount F G` if and only if `F` is contained in `G`. -/
@[simp] theorem copyCount_pos_iff_isContained {W V : Type*} [Fintype W] [Fintype V]
    (F : SimpleGraph W) (G : SimpleGraph V) :
    0 < copyCount F G ↔ F ⊑ G :=
  G.labelledCopyCount_pos

private lemma copyCount_eq_card_copy {W V : Type*} [Fintype W] [Fintype V]
    (F : SimpleGraph W) (G : SimpleGraph V) (inst : Fintype (F.Copy G)) :
    copyCount F G = @Fintype.card (F.Copy G) inst := by
  rw [copyCount_def, SimpleGraph.labelledCopyCount]
  exact Subsingleton.elim _ inst ▸ rfl

private lemma card_copy_image_eq_le_factorial {W : Type*} [Fintype W] {F : SimpleGraph W}
    {n : ℕ} {G : SimpleGraph (Fin n)} (S : Finset (Fin n)) (hS : S.card = Fintype.card W)
    [Fintype (F.Copy G)]
    [DecidablePred fun f : F.Copy G ↦ Finset.univ.image f = S] :
    #(Finset.univ.filter fun f : F.Copy G ↦ Finset.univ.image f = S) ≤
      (Fintype.card W).factorial := by
  classical
  let eSW : S ≃ W := Fintype.equivOfCardEq (by simpa using hS)
  let α := {f : F.Copy G // Finset.univ.image f = S}
  let φ : α → Equiv.Perm W := fun ⟨f, hf⟩ ↦
    (Equiv.ofBijective (fun w ↦ ⟨f w, hf ▸ Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩)
      ⟨fun _ _ h ↦ f.injective (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (hf ▸ hy); exact ⟨w, rfl⟩⟩).trans eSW
  have hφ : Function.Injective φ := fun ⟨f₁, _⟩ ⟨f₂, _⟩ h ↦ Subtype.ext <|
    Copy.ext fun w ↦ Subtype.ext_iff.mp (eSW.injective (DFunLike.congr_fun h w))
  have hcard : Fintype.card α ≤ Fintype.card (Equiv.Perm W) := Fintype.card_le_of_injective φ hφ
  rwa [Fintype.card_subtype, Fintype.card_perm] at hcard

private lemma card_superset_card_eq_choose {n r m : ℕ} (hrm : r ≤ m) (_hmn : m ≤ n)
    (U : Finset (Fin n)) (hU : U.card = r)
    [DecidablePred fun S : Finset (Fin n) ↦ U ⊆ S] :
    #((Finset.univ.powersetCard m).filter fun S : Finset (Fin n) ↦ U ⊆ S) =
      (n - r).choose (m - r) := by
  have hcard_rhs : ((Finset.univ \ U).powersetCard (m - r)).card = (n - r).choose (m - r) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ U),
      Finset.card_univ, Fintype.card_fin, hU]
  rw [← hcard_rhs]
  refine Finset.card_bij (fun S _ ↦ S \ U) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ h ↦ ?_)
    (fun T hT ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) Finset.Subset.rfl,
        by rw [Finset.card_sdiff_of_subset hS.2, hS.1.2, hU]⟩
  · rw [Finset.mem_filter] at hS₁ hS₂
    rw [← Finset.sdiff_union_of_subset hS₁.2, h, Finset.sdiff_union_of_subset hS₂.2]
  · rw [Finset.mem_powersetCard] at hT
    have hdisj : Disjoint T U := Disjoint.mono_left hT.1 disjoint_sdiff_self_left
    refine ⟨T ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
    rw [Finset.card_union_of_disjoint hdisj, hT.2, hU, Nat.sub_add_cancel hrm]

private lemma card_superset_card_eq_le_choose {n r m : ℕ} (hrm : r ≤ m) (hmn : m ≤ n)
    (U : Finset (Fin n)) (hU : U.card = r)
    [DecidablePred fun S : Finset (Fin n) ↦ U ⊆ S] :
    #((Finset.univ.powersetCard m).filter fun S : Finset (Fin n) ↦ U ⊆ S) ≤
      (n - r).choose (m - r) :=
  (card_superset_card_eq_choose hrm hmn U hU).le

/-- **Turán-copy double-counting bound**: if every labeled copy `g : (turanGraph m k).Copy G`
contains an `r`-element subset `U` of its image satisfying `Q_sub U`, then the total number of
labeled copies of `turanGraph m k` in `G` is at most
`#(Finset.univ.filter Q_sub) * (n - r).choose (m - r) * m.factorial`. -/
theorem copyCount_turan_le_mul_subsetCount {m k r n : ℕ} {G : SimpleGraph (Fin n)}
    (Q_sub : Finset (Fin n) → Prop) [DecidablePred Q_sub]
    (hcover : ∀ g : (turanGraph m k).Copy G,
      ∃ U : Finset (Fin n), U.card = r ∧ U ⊆ Finset.univ.image g ∧ Q_sub U) :
    copyCount (turanGraph m k) G ≤
      #(Finset.univ.filter Q_sub) * (n - r).choose (m - r) * m.factorial := by
  classical
  by_cases hempty : IsEmpty ((turanGraph m k).Copy G)
  · rw [copyCount_eq_card_copy _ _ inferInstance, Fintype.card_eq_zero]; exact Nat.zero_le _
  obtain ⟨g₀⟩ := not_isEmpty_iff.mp hempty
  obtain ⟨U₀, hU₀_card, hU₀_sub, _⟩ := hcover g₀
  have hrm : r ≤ m := by
    have h1 := (Finset.card_le_card hU₀_sub).trans
      ((Finset.card_image_le).trans_eq (Fintype.card_fin m))
    omega
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective g₀ g₀.injective
  let validU : Finset (Finset (Fin n)) := Finset.univ.filter fun U ↦ U.card = r ∧ Q_sub U
  let validSets : Finset (Finset (Fin n)) :=
    (Finset.univ.powersetCard m).filter fun S ↦ ∃ U ∈ validU, U ⊆ S
  have hvalidU_le : validU.card ≤ #(Finset.univ.filter Q_sub) :=
    Finset.card_le_card fun U hU ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ U, (Finset.mem_filter.mp hU).2.2⟩
  have hvalid_sub : validSets ⊆
      validU.biUnion fun U ↦ (Finset.univ.powersetCard m).filter fun S ↦ U ⊆ S := fun S hS ↦ by
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨U, hU, hUS⟩ := hS.2
    exact Finset.mem_biUnion.mpr ⟨U, hU,
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr hS.1, hUS⟩⟩
  have hvalid_card : validSets.card ≤ #(Finset.univ.filter Q_sub) * (n - r).choose (m - r) := by
    calc validSets.card
        ≤ ∑ U ∈ validU, ((Finset.univ.powersetCard m).filter fun S ↦ U ⊆ S).card :=
          (Finset.card_le_card hvalid_sub).trans Finset.card_biUnion_le
      _ ≤ ∑ _U ∈ validU, (n - r).choose (m - r) := Finset.sum_le_sum fun U hU ↦
          card_superset_card_eq_le_choose hrm hmn U (Finset.mem_filter.mp hU).2.1
      _ = validU.card * (n - r).choose (m - r) := by simp
      _ ≤ #(Finset.univ.filter Q_sub) * (n - r).choose (m - r) :=
          Nat.mul_le_mul_right _ hvalidU_le
  have hcopy_sub : (Finset.univ : Finset ((turanGraph m k).Copy G)) ⊆
      validSets.biUnion fun S ↦
        Finset.univ.filter fun g : (turanGraph m k).Copy G ↦ Finset.univ.image g = S := by
    intro g _
    obtain ⟨U, hUr, hUg, hQU⟩ := hcover g
    have hinj : Function.Injective (g : Fin m → Fin n) := g.injective
    exact Finset.mem_biUnion.mpr ⟨Finset.univ.image g, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩,
        U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUr, hQU⟩, hUg⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [copyCount_eq_card_copy _ _ inferInstance, ← Finset.card_univ]
  calc (Finset.univ : Finset ((turanGraph m k).Copy G)).card
      ≤ ∑ S ∈ validSets,
          (Finset.univ.filter fun g : (turanGraph m k).Copy G ↦ Finset.univ.image g = S).card :=
        (Finset.card_le_card hcopy_sub).trans Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ validSets, m.factorial := Finset.sum_le_sum fun S hS ↦ by
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        exact (card_copy_image_eq_le_factorial S (by rw [hS.1.2, Fintype.card_fin])).trans_eq
          (by simp)
    _ = validSets.card * m.factorial := by simp
    _ ≤ #(Finset.univ.filter Q_sub) * (n - r).choose (m - r) * m.factorial :=
        Nat.mul_le_mul_right _ hvalid_card

end LabeledCopyCount

/-! ### 2. `k`-ESS Supersaturation and Transfer -/

section ESSSupersaturation

/-- A graph parameter `h` is **`k`-ESS-supersat** if for every finite `k`-chromatic graph `F` and
every `ε > 0`, there exists `δ > 0` such that eventually every `n`-vertex graph `G` with
`h G > (1 + ε) * turanTypeFun h n F` contains at least `δ * n ^ |V(F)|` labeled copies of `F`. -/
def GraphParameter.IsESSSupersat (h : GraphParameter) (k : ℕ) : Prop :=
  ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
        (1 + ε) * turanTypeFun h n F < h G →
          δ * (n : ℝ) ^ Fintype.card W ≤ (copyCount F G : ℝ)

theorem GraphParameter.isESSSupersat_def (h : GraphParameter) (k : ℕ) :
    h.IsESSSupersat k ↔
      ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
            (1 + ε) * turanTypeFun h n F < h G →
              δ * (n : ℝ) ^ Fintype.card W ≤ (copyCount F G : ℝ) := Iff.rfl

/-- A graph parameter `h` is **`k`-ESS-supersat with respect to a partition `P`** if for every
`ε > 0`, there exists `δ > 0` such that eventually every `n`-vertex graph `G` with
`h G > (1 + ε) * partitionTuranFun h n P` contains at least `δ * n ^ |V(F)|` labeled copies of
some forbidden graph `F ∈ P.forbidden`. -/
def GraphParameter.IsESSSupersatWrt (h : GraphParameter) (_k : ℕ) (P : GraphPartition) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (1 + ε) * partitionTuranFun h n P < h G →
        ∃ (W : Type) (_ : Fintype W) (F : SimpleGraph W),
          P.forbidden F ∧ δ * (n : ℝ) ^ Fintype.card W ≤ (copyCount F G : ℝ)

theorem GraphParameter.isESSSupersatWrt_def (h : GraphParameter) (k : ℕ) (P : GraphPartition) :
    h.IsESSSupersatWrt k P ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
          (1 + ε) * partitionTuranFun h n P < h G →
            ∃ (W : Type) (_ : Fintype W) (F : SimpleGraph W),
              P.forbidden F ∧ δ * (n : ℝ) ^ Fintype.card W ≤ (copyCount F G : ℝ) := Iff.rfl

private lemma copyCount_le_two_mul_pow_of_maxDegree_two {W : Type*} [Fintype W]
    {F : SimpleGraph W} (hF : F ≠ ⊥) {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, (G.neighborFinset v).card ≤ 2) :
    copyCount F G ≤ 2 * n ^ (Fintype.card W - 1) := by
  classical
  have hedge : ∃ w₁ w₂ : W, F.Adj w₁ w₂ := by
    by_contra! hno
    exact hF (SimpleGraph.ext (funext fun u ↦ funext fun v ↦
      propext ⟨fun h ↦ (hno u v h).elim, False.elim⟩))
  obtain ⟨w₁, w₂, hadj⟩ := hedge
  have hw12 : w₁ ≠ w₂ := F.ne_of_adj hadj
  let R := {u : W // u ≠ w₁ ∧ u ≠ w₂}
  let Ω := (v₁ : Fin n) × (G.neighborFinset v₁) × (R → Fin n)
  let φ : F.Copy G → Ω := fun f ↦
    ⟨f w₁, ⟨f w₂, (mem_neighborFinset _ _ _).mpr (f.toHom.map_adj hadj)⟩, fun u ↦ f u.1⟩
  have hφ : Function.Injective φ := fun f g h ↦ Copy.ext fun u ↦ by
    by_cases hu1 : u = w₁
    · exact hu1 ▸ congrArg Sigma.fst h
    · by_cases hu2 : u = w₂
      · exact hu2 ▸ congrArg (fun x : Ω ↦ x.2.1.1) h
      · exact congrFun (congrArg (fun x : Ω ↦ x.2.2) h) ⟨u, hu1, hu2⟩
  have hR : Fintype.card R + 1 = Fintype.card W - 1 := by
    have heq : Fintype.card R = #(Finset.univ \ ({w₁, w₂} : Finset W)) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr ⟨fun u ↦ ⟨u.1, by simp [u.2.1, u.2.2]⟩,
        fun u ↦ ⟨u.1, by have hm := u.2; simp only [Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hm; exact hm⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have h2le : 2 ≤ Fintype.card W := by
      simpa [Finset.card_pair hw12] using Finset.card_le_univ ({w₁, w₂} : Finset W)
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair hw12]; omega
  rw [copyCount_eq_card_copy _ _ inferInstance]
  refine (Fintype.card_le_of_injective φ hφ).trans ?_
  rw [Fintype.card_sigma]
  calc ∑ v₁ : Fin n, Fintype.card ((G.neighborFinset v₁) × (R → Fin n))
      = ∑ v₁ : Fin n, (G.neighborFinset v₁).card * n ^ Fintype.card R := by
          simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    _ ≤ ∑ _v₁ : Fin n, 2 * n ^ Fintype.card R :=
          Finset.sum_le_sum fun v₁ _ ↦ Nat.mul_le_mul_right _ (hdeg v₁)
    _ = 2 * n ^ (Fintype.card W - 1) := by simp [← hR, pow_succ']; ring

private lemma card_neighborFinset_cycleGraph_le_two {m : ℕ} (v : Fin (m + 5)) :
    ((cycleGraph (m + 5)).neighborFinset v).card ≤ 2 := by
  rw [card_neighborFinset_eq_degree]; exact (cycleGraph_degree_three_le (n := m + 2) (v := v)).le

private lemma not_isCompleteMultipartite_cycleGraph_aux (m : ℕ) :
    ¬ (cycleGraph (m + 5)).IsCompleteMultipartite := by
  rw [not_isCompleteMultipartite_iff_exists_isPathGraph3Compl]
  refine ⟨0, 2, 3, ?_, ?_, ?_⟩
  · rw [cycleGraph_adj]; right; rw [sub_eq_iff_eq_add]; ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 5),
      Nat.mod_eq_of_lt (by omega : 2 < m + 5), Nat.mod_eq_of_lt (by omega : 3 < m + 5)]
  · rw [cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
    rintro (h | h) <;> have hv := congrArg Fin.val h <;>
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 5),
        Nat.mod_eq_of_lt (by omega : 2 < m + 5), Nat.mod_eq_of_lt (by omega : 3 < m + 5)] at hv
  · rw [cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
    rintro (h | h) <;> have hv := congrArg Fin.val h <;>
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 5),
        Nat.mod_eq_of_lt (by omega : 3 < m + 5), Nat.mod_eq_of_lt (by omega : 4 < m + 5)] at hv

private lemma not_two_le_degree_star_aux {V : Type} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (e : G ≃g completeBipartiteGraph (Fin 1) (Fin k))
    (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) : False := by
  let w : Fin 1 ⊕ Fin k := Sum.inr ⟨0, hk⟩
  have hnc : (G.neighborSet (e.symm w)).ncard =
      ((completeBipartiteGraph (Fin 1) (Fin k)).neighborSet w).ncard := by
    rw [← Set.ncard_image_of_injective _ e.injective, e.image_neighborSet, e.apply_symm_apply]
  have hnb : (completeBipartiteGraph (Fin 1) (Fin k)).neighborSet w = {Sum.inl 0} := by
    ext x; cases x with | inl a => simp [w, Fin.ext_iff] | inr b => simp [w]
  rw [hnb, Set.ncard_singleton] at hnc; have := hdeg (e.symm w); omega

/-- **Supersaturation transfer counterexample**: there exist a `GraphParameter` `h` and a suitable
`GraphPartition` `P` of abstract chromatic number `3` such that `h` is `3`-ESS-supersat, yet `h`
is not `3`-ESS-supersat with respect to `P`. -/
theorem exists_counterexample_essSupersat_suitable :
    ∃ (h : GraphParameter) (P : GraphPartition),
      h.IsESSSupersat 3 ∧ P.IsSuitable ∧ P.abstractChromaticNumber = 3 ∧
        ¬ h.IsESSSupersatWrt 3 P := by
  classical
  let isStar {V : Type} (G : SimpleGraph V) : Prop :=
    ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (m - 1)))
  let isLongCycle {V : Type} (G : SimpleGraph V) : Prop :=
    ∃ m : ℕ, Nonempty (G ≃g cycleGraph (m + 5))
  have isStar_congr : ∀ ⦃V W : Type⦄ {G : SimpleGraph V} {H : SimpleGraph W},
      G ≃g H → (isStar G ↔ isStar H) := fun _ _ _ _ e ↦
    ⟨fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨e.symm.trans f⟩⟩, fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨e.trans f⟩⟩⟩
  have isLongCycle_congr : ∀ ⦃V W : Type⦄ {G : SimpleGraph V} {H : SimpleGraph W},
      G ≃g H → (isLongCycle G ↔ isLongCycle H) := fun _ _ _ _ e ↦
    ⟨fun ⟨m, ⟨f⟩⟩ ↦ ⟨m, ⟨e.symm.trans f⟩⟩, fun ⟨m, ⟨f⟩⟩ ↦ ⟨m, ⟨e.trans f⟩⟩⟩
  let h : GraphParameter :=
    { toFun := fun {V} _ G ↦ if isStar G ∨ isLongCycle G then 2 * (Fintype.card V : ℝ)
        else if IsCompleteMultipartiteWithParts 2 G then 1 else (Fintype.card V : ℝ)
      congr_iso := fun {V W} _ _ G H e ↦ by
        simp only [isStar_congr e, isLongCycle_congr e, Fintype.card_congr e.toEquiv,
          isCompleteMultipartiteWithParts_congr e] }
  let A : GraphClass := fun {V} G ↦
    G.CliqueFree 3 ∧ (G = ⊥ ∨ ∀ v : V, 2 ≤ (G.neighborSet v).ncard) ∧ ¬ isLongCycle G
  have hA_iso : IsGraphClass A := fun V W G H e ⟨hcf, hdeg, hncyc⟩ ↦
    ⟨hcf.comap e.symm.isContained,
      hdeg.elim (fun hbot ↦ Or.inl (SimpleGraph.ext (funext fun u ↦ funext fun v ↦
        propext (by simpa [hbot] using e.symm.map_rel_iff))))
        (fun hd ↦ Or.inr fun w ↦ by
          have hnc : (G.neighborSet (e.symm w)).ncard = (H.neighborSet w).ncard := by
            rw [← Set.ncard_image_of_injective _ e.injective, e.image_neighborSet,
              e.apply_symm_apply]
          exact hnc ▸ hd (e.symm w)),
      fun hc ↦ hncyc ((isLongCycle_congr e).mpr hc)⟩
  let P := GraphPartition.ofAllowed A hA_iso
  have hSupersat : h.IsESSSupersat 3 := by
    intro W _ F hF ε hε
    have hnot2 : ¬ F.Colorable 2 := by rw [← chromaticNumber_le_iff_colorable, hF]; decide
    let T : ∀ n, SimpleGraph (Fin n) := fun n ↦ if hn : 1 ≤ n then
      (completeBipartiteGraph (Fin 1) (Fin (n - 1))).comap
        (finSumFinEquiv.trans (finCongr (by omega : 1 + (n - 1) = n))).symm else ⊥
    have hT_iso : ∀ {n : ℕ}, 1 ≤ n →
        Nonempty (T n ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1))) := fun {n} hn ↦ by
      simp only [T, hn, ↓reduceDIte]; exact ⟨Iso.comap _ _⟩
    have hT_free : ∀ {n : ℕ}, 1 ≤ n → F.Free (T n) := fun {n} hn ↦ by
      obtain ⟨e⟩ := hT_iso hn; rw [free_congr .refl e]
      exact free_of_colorable hnot2 (CompleteBipartiteGraph.bicoloring _ _).colorable
    refine ⟨1, zero_lt_one, eventually_atTop.mpr ⟨2, fun n hn G hG_gt ↦ ?_⟩⟩
    have histar : isStar (T n) := ⟨n, hn, hT_iso (by omega)⟩
    have hTn_val : h (T n) = 2 * (n : ℝ) := by
      change (if isStar (T n) ∨ isLongCycle (T n) then _ else _) = _
      simp only [histar, true_or, ↓reduceIte, Fintype.card_fin]
    have hlow : 2 * (n : ℝ) ≤ turanTypeFun h n F :=
      hTn_val ▸ le_turanTypeFun h (hT_free (by omega))
    have hG_le : h G ≤ 2 * (n : ℝ) := by
      change (if isStar G ∨ isLongCycle G then _ else if IsCompleteMultipartiteWithParts 2 G
        then _ else _) ≤ _
      split_ifs <;> try simp only [Fintype.card_fin]
      all_goals linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    change (1 + ε) * turanTypeFun h n F < h G at hG_gt; nlinarith
  have hSuitAt : P.IsSuitableAt 3 := by
    refine ⟨by omega, eventually_atTop.mpr ⟨2, fun n hn W _ G hG ↦ ?_⟩,
      eventually_atTop.mpr ⟨3, fun n hn W _ G hG ⟨f⟩ ↦ ?_⟩⟩
    · obtain ⟨V, _, hcard, ⟨e⟩⟩ := hG
      refine ⟨(cliqueFree_completeMultipartiteGraph V (by simp)).comap e.isContained,
        Or.inr fun w ↦ ?_, fun ⟨m, ⟨ec⟩⟩ ↦ not_isCompleteMultipartite_cycleGraph_aux m
          ((completeMultipartiteGraph.isCompleteMultipartite V).comap
            (RelIso.toRelEmbedding (ec.symm.trans e)))⟩
      rw [← Set.ncard_image_of_injective _ e.injective, e.image_neighborSet]
      rcases e w with ⟨i, vi⟩; let j : Fin 2 := if i = 0 then 1 else 0
      have hij : i ≠ j := by fin_cases i <;> simp [j]
      have hsub : (fun x : V j ↦ (⟨j, x⟩ : Σ k, V k)) '' Set.univ ⊆
          (completeMultipartiteGraph V).neighborSet ⟨i, vi⟩ := by
        rintro _ ⟨x, -, rfl⟩; simp [hij]
      have himg : ((fun x : V j ↦ (⟨j, x⟩ : Σ k, V k)) '' Set.univ).ncard =
          Fintype.card (V j) := by
        rw [Set.ncard_image_of_injective _ (fun _ _ hxy ↦ by
          simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at hxy; exact hxy),
          Set.ncard_univ, Nat.card_eq_fintype_card]
      exact (hn.trans (hcard j)).trans (himg ▸ Set.ncard_le_ncard hsub (Set.toFinite _))
    · rw [GraphPartition.ofAllowed_allowed] at hG
      have htop3 : (⊤ : SimpleGraph (Fin 3)) ⊑ turanGraph n 3 :=
        ⟨⟨⟨Fin.castLEEmb hn, fun {a b} hab ↦ by
          simp only [Fin.castLEEmb_apply, turanGraph_adj, Fin.val_castLE,
            Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2, top_adj, ne_eq, Fin.ext_iff] at hab ⊢
          exact hab⟩, (Fin.castLEEmb hn).injective⟩⟩
      exact (not_cliqueFree_iff_top_isContained 3).mpr (htop3.trans ⟨f⟩) hG.1
  refine ⟨h, P, hSupersat, Or.inr ⟨3, hSuitAt⟩, hSuitAt.abstractChromaticNumber_eq, fun hWrt ↦ ?_⟩
  obtain ⟨δ, hδ, hev⟩ := hWrt (1 / 2) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let m : ℕ := max N₀ (Nat.ceil (2 / δ) + 1)
  let n : ℕ := m + 5
  have bot_not_longCycle : ∀ {V : Type}, ¬ isLongCycle (⊥ : SimpleGraph V) := fun ⟨m, ⟨ec⟩⟩ ↦
    ec.symm.map_rel_iff.mpr (show (cycleGraph (m + 5)).Adj 0 1 by
      rw [cycleGraph_adj]; right; simp)
  have hP_le : partitionTuranFun h n P ≤ (n : ℝ) := by
    rw [partitionTuranFun_def]
    refine csSup_le ⟨h ⊥, ⊥, ⟨cliqueFree_bot (by omega), Or.inl rfl, bot_not_longCycle⟩, rfl⟩ ?_
    rintro _ ⟨G, hGP, rfl⟩
    rw [GraphPartition.ofAllowed_allowed] at hGP
    have hG_ns : ¬ isStar G := by
      rintro ⟨k, hk, ⟨e⟩⟩
      have hcard_eq : n = 1 + (k - 1) := by simpa using Fintype.card_congr e.toEquiv
      rcases hGP.2.1 with rfl | hdeg
      · exact e.symm.map_rel_iff.mpr
          (by simp : (completeBipartiteGraph (Fin 1) (Fin (k - 1))).Adj
            (Sum.inl 0) (Sum.inr ⟨0, by omega⟩))
      · exact not_two_le_degree_star_aux (by omega) e hdeg
    change (if isStar G ∨ isLongCycle G then _
      else if IsCompleteMultipartiteWithParts 2 G then _ else _) ≤ _
    rw [ite_eq_right_iff.mpr fun hc ↦ (hc.elim hG_ns hGP.2.2).elim]
    split_ifs
    · exact_mod_cast (by omega : 1 ≤ n)
    · simp only [Fintype.card_fin]; exact le_rfl
  have hn_gt : (1 + 1 / 2) * partitionTuranFun h n P < h (cycleGraph n) := by
    have hcyc_val : h (cycleGraph n) = 2 * (n : ℝ) := by
      have hlc : isLongCycle (cycleGraph n) := ⟨m, ⟨SimpleGraph.Iso.refl⟩⟩
      change (if isStar _ ∨ isLongCycle _ then _ else _) = _
      simp only [hlc, or_true, ↓reduceIte, Fintype.card_fin]
    linarith [show (0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 0 < n)]
  obtain ⟨W, _, F, hF_forb, hF_cnt⟩ := hN₀ n (by omega) (cycleGraph n) hn_gt
  have hF_ne_bot : F ≠ ⊥ := fun hbot ↦ (P.forbidden_iff_not_allowed F).mp hF_forb
    (hbot ▸ ⟨cliqueFree_bot (by omega), Or.inl rfl, bot_not_longCycle⟩)
  have hW_pos : 1 ≤ Fintype.card W := by
    by_contra! h0; have : IsEmpty W := Fintype.card_eq_zero_iff.mp (by omega)
    exact hF_ne_bot (SimpleGraph.ext (funext fun u ↦ isEmptyElim u))
  have hcnt_le_r : (copyCount F (cycleGraph n) : ℝ) ≤ 2 * (n : ℝ) ^ (Fintype.card W - 1) := by
    exact_mod_cast copyCount_le_two_mul_pow_of_maxDegree_two hF_ne_bot
      (fun v ↦ card_neighborFinset_cycleGraph_le_two (m := m) v)
  have h2_lt : (2 : ℝ) < δ * (n : ℝ) := by
    have hceil : 2 / δ ≤ (m : ℝ) :=
      (Nat.le_ceil (2 / δ)).trans (by exact_mod_cast (by omega : Nat.ceil (2 / δ) ≤ m))
    have h2_le := (div_le_iff₀ hδ).mp hceil
    nlinarith [show (m : ℝ) < (n : ℝ) by exact_mod_cast (by omega : m < n)]
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (Fintype.card W - 1) :=
    pow_pos (by exact_mod_cast (by omega : 0 < n)) _
  have hpow_eq : (n : ℝ) ^ Fintype.card W = (n : ℝ) * (n : ℝ) ^ (Fintype.card W - 1) := by
    conv_lhs => rw [show Fintype.card W = (Fintype.card W - 1) + 1 by omega, pow_succ']
  nlinarith

private lemma chromaticNumber_turanGraph_eq_aux {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (turanGraph m k).chromaticNumber = (k : ℕ∞) := by
  have hnz : NeZero k := ⟨by omega⟩
  apply le_antisymm (Colorable.turanGraph m k).chromaticNumber_le
  simpa using chromaticNumber_mono_of_hom
    (⟨Fin.castLEEmb hkm, fun {a b} hab ↦ by
      dsimp; simp only [turanGraph_adj, Fin.val_castLE,
        Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2]
      exact Fin.val_ne_of_ne hab⟩ : (⊤ : SimpleGraph (Fin k)) →g turanGraph m k)

/-- Internal witness lemma extracting a forbidden Turán graph `turanGraph m k` from
`IsSuitableAt`. -/
lemma exists_turanGraph_witness_aux {P : GraphPartition} {k : ℕ}
    (hk2 : 2 ≤ k) (hSk : P.IsSuitableAt k) :
    ∃ m : ℕ, (turanGraph m k).chromaticNumber = (k : ℕ∞) ∧
      P.forbidden (turanGraph m k) ∧
      ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), P.allowed G → (turanGraph m k).Free G := by
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hSk.2.2
  let m := max m₁ k
  have hfree : ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V),
      P.allowed G → (turanGraph m k).Free G :=
    fun _ _ G hG ↦ hm₁ m (le_max_left m₁ k) G hG
  exact ⟨m, chromaticNumber_turanGraph_eq_aux (by omega) (le_max_right m₁ k),
    (P.forbidden_iff_not_allowed _).mpr fun hall ↦ hfree _ hall (IsContained.refl _), hfree⟩

/-- Internal bridge extracting a single common `(k - 1)`-partite sequence for all `k`-chromatic
`F`. -/
lemma exists_common_weakESS_witness {h : GraphParameter} {k : ℕ}
    (hWeak : h.IsWeaklyESS k) :
    ∃ T : ∀ n, SimpleGraph (Fin n),
      (∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (T n)) ∧
      ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
        (fun n ↦ turanTypeFun h n F - h (T n)) =o[atTop] (fun n ↦ h (T n)) := by
  have hk2 : 2 ≤ k := hWeak.two_le
  have hF₀_chi : (turanGraph k k).chromaticNumber = (k : ℕ∞) :=
    chromaticNumber_turanGraph_eq_aux (by omega) le_rfl
  obtain ⟨T, hT_parts, hT_o⟩ := hWeak (turanGraph k k) hF₀_chi
  refine ⟨T, hT_parts, fun W _ F hF ↦ ?_⟩
  obtain ⟨T', hT'_parts, hT'_o⟩ := hWeak F hF
  have free_of_parts : ∀ {U : Type} [Fintype U] {H : SimpleGraph U},
      H.chromaticNumber = (k : ℕ∞) → ∀ {S : ∀ n, SimpleGraph (Fin n)},
      (∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (S n)) →
      ∀ᶠ n in atTop, H.Free (S n) := fun {U _ H} hH {S} hS_parts ↦ by
    have hnot : ¬ H.Colorable (k - 1) := by
      rw [← chromaticNumber_le_iff_colorable, hH]
      exact fun hle ↦ absurd (Nat.cast_le.mp hle) (by omega)
    exact hS_parts.mono fun n ⟨V, _, ⟨e⟩⟩ ↦ (free_congr .refl e).mpr <|
      free_of_colorable hnot (by simpa using completeMultipartiteGraph.colorable V)
  have hT_le_F₀ := (free_of_parts hF₀_chi hT_parts).mono fun _ hf ↦ le_turanTypeFun h hf
  have hT'_le_F₀ := (free_of_parts hF₀_chi hT'_parts).mono fun _ hf ↦ le_turanTypeFun h hf
  have hT_le_F := (free_of_parts hF hT_parts).mono fun _ hf ↦ le_turanTypeFun h hf
  have hT'_le_F := (free_of_parts hF hT'_parts).mono fun _ hf ↦ le_turanTypeFun h hf
  have hT'_bigO_T : (fun n ↦ h (T' n)) =O[atTop] (fun n ↦ h (T n)) := by
    rw [isBigO_iff]; refine ⟨2, ?_⟩
    filter_upwards [hT'_le_F₀, hT_le_F,
      hT_o.bound (show (0 : ℝ) < 1 / 2 by norm_num),
      hT'_o.bound (show (0 : ℝ) < 1 / 2 by norm_num)] with n hT'F₀ hTF hbT hbT'
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbT hbT' ⊢
    have h1 : h (T' n) ≤ h (T n) + (1 / 2) * |h (T n)| := by linarith [(abs_le.mp hbT).2]
    have h2 : h (T n) ≤ h (T' n) + (1 / 2) * |h (T' n)| := by linarith [(abs_le.mp hbT').2]
    rcases le_total 0 (h (T' n)) with h0 | h0
    · rw [abs_of_nonneg h0]
      linarith [le_abs_self (h (T n)), abs_nonneg (h (T n))]
    · rw [abs_of_nonpos h0] at h2 ⊢
      linarith [neg_le_abs (h (T n))]
  have hdiff_o : (fun n ↦ h (T' n) - h (T n)) =o[atTop] (fun n ↦ h (T n)) := by
    rw [isLittleO_iff]; intro c hc
    let c' := min (c / 2) (1 / 2)
    have hc' : 0 < c' := by positivity
    filter_upwards [hT'_le_F₀, hT_le_F, hT_o.bound hc', hT'_o.bound hc'] with
      n hT'F₀ hTF hbT hbT'
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbT hbT' ⊢
    have hc'_half : c' ≤ 1 / 2 := min_le_right _ _
    have hc'_c : c' ≤ c / 2 := min_le_left _ _
    have h1 : h (T' n) ≤ h (T n) + (1 / 2) * |h (T n)| := by
      linarith [(abs_le.mp hbT).2, mul_le_mul_of_nonneg_right hc'_half (abs_nonneg (h (T n)))]
    have h2 : h (T n) ≤ h (T' n) + (1 / 2) * |h (T' n)| := by
      linarith [(abs_le.mp hbT').2, mul_le_mul_of_nonneg_right hc'_half (abs_nonneg (h (T' n)))]
    have hy_le : |h (T' n)| ≤ 2 * |h (T n)| := by
      rcases le_total 0 (h (T' n)) with h0 | h0
      · rw [abs_of_nonneg h0]; linarith [le_abs_self (h (T n)), abs_nonneg (h (T n))]
      · rw [abs_of_nonpos h0] at h2 ⊢; linarith [neg_le_abs (h (T n))]
    have hmul_y : c' * |h (T' n)| ≤ c * |h (T n)| :=
      (mul_le_mul_of_nonneg_right hc'_c (abs_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hy_le (by positivity)).trans_eq (by ring))
    have hmul_x : c' * |h (T n)| ≤ c * |h (T n)| :=
      mul_le_mul_of_nonneg_right (hc'_c.trans (by linarith)) (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hbT').2], by linarith [(abs_le.mp hbT).2]⟩
  simpa [sub_add_sub_cancel] using (hT'_o.trans_isBigO hT'_bigO_T).add hdiff_o

/-- Internal Turán-copy supersaturation lemma derived from an allowed asymptotic witness `T`. -/
lemma exists_turan_supersat_of_witness {h : GraphParameter} {k : ℕ} {P : GraphPartition}
    (hESS : h.IsESSSupersat k) (hk2 : 2 ≤ k) (hSk : P.IsSuitableAt k)
    (T : ∀ n, SimpleGraph (Fin n))
    (hT_parts : ∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (T n))
    (hT_all : ∀ᶠ n in atTop, P.allowed (T n))
    (hT_ess : ∀ ⦃W : Type⦄ [Fintype W] (F : SimpleGraph W), F.chromaticNumber = (k : ℕ∞) →
      (fun n ↦ turanTypeFun h n F - h (T n)) =o[atTop] (fun n ↦ h (T n))) :
    ∃ m : ℕ, P.forbidden (turanGraph m k) ∧
      (∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), P.allowed G → (turanGraph m k).Free G) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
          (1 + ε) * partitionTuranFun h n P < h G →
            δ * (n : ℝ) ^ m ≤ (copyCount (turanGraph m k) G : ℝ) := by
  obtain ⟨m, hF_chi, hF_forb, hF_free⟩ := exists_turanGraph_witness_aux hk2 hSk
  have hF_not_col : ¬ (turanGraph m k).Colorable (k - 1) := by
    rw [← chromaticNumber_le_iff_colorable, hF_chi]
    exact fun hle ↦ absurd (Nat.cast_le.mp hle) (by omega)
  have hF_ne_bot : turanGraph m k ≠ ⊥ := fun hbot ↦ hF_not_col (by
    rw [hbot]; exact Colorable.mono (by omega : 1 ≤ k - 1) (by simp))
  have hF_nonneg : ∀ᶠ n in atTop, 0 ≤ turanTypeFun h n (turanGraph m k) := by
    obtain ⟨δ₀, hδ₀, hsup₀⟩ := hESS (turanGraph m k) hF_chi 1 one_pos
    filter_upwards [hsup₀, eventually_ge_atTop 1] with n hn_sup hn1
    obtain ⟨G₀, hG₀_free, hG₀_eq⟩ := exists_eq_turanTypeFun h n hF_ne_bot
    by_contra! hneg
    have hgt : (1 + 1) * turanTypeFun h n (turanGraph m k) < h G₀ := by linarith
    have hpos : 0 < δ₀ * (n : ℝ) ^ Fintype.card (Fin m) := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      positivity
    have h0 := hn_sup G₀ hgt
    rw [copyCount_eq_zero_of_free hG₀_free, Nat.cast_zero] at h0
    linarith
  refine ⟨m, hF_forb, hF_free, fun ε hε ↦ ?_⟩
  let ε' : ℝ := min (ε / 4) 1
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hsup⟩ := hESS (turanGraph m k) hF_chi ε' hε'
  refine ⟨δ, hδ, ?_⟩
  have hT_le_P := hT_all.mono fun _ hn ↦ le_partitionTuranFun h hn
  have hT_le_F : ∀ᶠ n in atTop, h (T n) ≤ turanTypeFun h n (turanGraph m k) :=
    hT_parts.mono fun n ⟨V, _, ⟨e⟩⟩ ↦ le_turanTypeFun h <| (free_congr .refl e).mpr <|
      free_of_colorable hF_not_col (by simpa using completeMultipartiteGraph.colorable V)
  have ho_bound := (hT_ess (turanGraph m k) hF_chi).bound (show 0 < min (1 / 2) ε' by positivity)
  filter_upwards [hsup, hT_le_P, hT_le_F, hF_nonneg, ho_bound] with
    n hn_sup hn_TP hn_TF hn_F0 hn_o G hG_gt
  have hT_nonneg : 0 ≤ h (T n) := by
    by_contra! hneg
    rw [Real.norm_of_nonpos hneg.le, Real.norm_eq_abs] at hn_o
    linarith [le_abs_self (turanTypeFun h n (turanGraph m k) - h (T n)),
      mul_le_mul_of_nonneg_right (min_le_left (1 / 2) ε') (by linarith : 0 ≤ -h (T n))]
  have hF_le_T : turanTypeFun h n (turanGraph m k) ≤ (1 + ε') * h (T n) := by
    rw [Real.norm_of_nonneg hT_nonneg, Real.norm_eq_abs] at hn_o
    linarith [le_abs_self (turanTypeFun h n (turanGraph m k) - h (T n)),
      mul_le_mul_of_nonneg_right (min_le_right (1 / 2) ε') hT_nonneg]
  have hF_le_P : turanTypeFun h n (turanGraph m k) ≤ (1 + ε') * partitionTuranFun h n P :=
    hF_le_T.trans (mul_le_mul_of_nonneg_left hn_TP (by positivity))
  have hsq : (1 + ε') * (1 + ε') ≤ 1 + ε := by
    have := min_le_right (ε / 4) 1; have := min_le_left (ε / 4) 1; nlinarith
  have hn_P0 : 0 ≤ partitionTuranFun h n P := hT_nonneg.trans hn_TP
  have hG_gt_F : (1 + ε') * turanTypeFun h n (turanGraph m k) < h G :=
    (by linarith [mul_le_mul_of_nonneg_left hF_le_P (by positivity : 0 ≤ 1 + ε')] :
      (1 + ε') * turanTypeFun h n (turanGraph m k) ≤
        ((1 + ε') * (1 + ε')) * partitionTuranFun h n P).trans_lt
      ((mul_le_mul_of_nonneg_right hsq hn_P0).trans_lt hG_gt)
  simpa using hn_sup G hG_gt_F

/-- **Hereditary `k`-ESS supersaturation transfer**: if `h` is `k`-ESS-supersat and weakly
`k`-ESS, and `P` is a hereditary suitable `GraphPartition` of abstract chromatic number `k`,
then `h` is `k`-ESS-supersat with respect to `P`. -/
theorem GraphParameter.IsESSSupersat.wrt_of_isHereditary {h : GraphParameter} {k : ℕ}
    {P : GraphPartition} (hESS : h.IsESSSupersat k) (hWeak : h.IsWeaklyESS k)
    (hHer : P.IsHereditary) (hSuit : P.IsSuitable)
    (hChi : P.abstractChromaticNumber = (k : ℕ∞)) :
    h.IsESSSupersatWrt k P := by
  have hSk : P.IsSuitableAt k := (hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi
  obtain ⟨T, hT_parts, hT_ess⟩ := exists_common_weakESS_witness hWeak
  have hT_all := hT_parts.mono fun _ hTn ↦ hHer.allowed_completeMultipartite_of_isSuitableAt hSk hTn
  obtain ⟨m, hF_forb, _, hmain⟩ :=
    exists_turan_supersat_of_witness hESS hWeak.two_le hSk T hT_parts hT_all hT_ess
  exact fun ε hε ↦ let ⟨δ, hδ, hev⟩ := hmain ε hε
    ⟨δ, hδ, hev.mono fun n hn G hG ↦
      ⟨Fin m, inferInstance, turanGraph m k, hF_forb, by simpa using hn G hG⟩⟩

/-- **Strong `k`-ESS supersaturation transfer**: if `h` is `k`-ESS-supersat and strongly `k`-ESS,
and `P` is any suitable `GraphPartition` of abstract chromatic number `k`, then `h` is
`k`-ESS-supersat with respect to `P`. -/
theorem GraphParameter.IsESSSupersat.wrt_of_isStronglyESS {h : GraphParameter} {k : ℕ}
    {P : GraphPartition} (hESS : h.IsESSSupersat k) (hStrong : h.IsStronglyESS k)
    (hSuit : P.IsSuitable) (hChi : P.abstractChromaticNumber = (k : ℕ∞)) :
    h.IsESSSupersatWrt k P := by
  have hk2 : 2 ≤ k := hStrong.two_le
  have hSk : P.IsSuitableAt k := (hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hSk.2.1
  have hT_all : ∀ᶠ n in atTop, P.allowed (turanGraph n (k - 1)) :=
    eventually_atTop.mpr ⟨(k - 1) * m₀, fun n hn ↦ hm₀ m₀ le_rfl (turanGraph n (k - 1))
      (isCompleteMultipartiteWithMinPart_turanGraph (by omega) hn)⟩
  obtain ⟨m, hF_forb, _, hmain⟩ := exists_turan_supersat_of_witness hESS hk2 hSk
    (fun n ↦ turanGraph n (k - 1)) hStrong.1 hT_all hStrong.2
  exact fun ε hε ↦ let ⟨δ, hδ, hev⟩ := hmain ε hε
    ⟨δ, hδ, hev.mono fun n hn G hG ↦
      ⟨Fin m, inferInstance, turanGraph m k, hF_forb, by simpa using hn G hG⟩⟩

private lemma pow_sub_le_factorial_mul_choose (n k : ℕ) :
    (n - k) ^ k ≤ k.factorial * n.choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc (n - k) ^ k
      = ∏ _i ∈ Finset.range k, (n - k) := by simp
    _ ≤ ∏ i ∈ Finset.range k, (n - i) :=
        Finset.prod_le_prod fun i hi ↦ Nat.sub_le_sub_left (Finset.mem_range.mp hi).le n

private lemma twice_card_edgeFinset_eq_sum_adj {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    2 * H.edgeFinset.card = ∑ u : V, ∑ v : V, if H.Adj u v then 1 else 0 := by
  classical
  rw [← H.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hnf : H.neighborFinset u = Finset.univ.filter fun v ↦ H.Adj u v := by
    ext v; simp [mem_neighborFinset]
  rw [← H.card_neighborFinset_eq_degree, hnf, Finset.card_filter]

private lemma sum_powersetCard_card_edgeFinset_induce {n s : ℕ} (hs2 : 2 ≤ s) (hsn : s ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (G.induce (S : Set (Fin n))).edgeFinset.card =
      G.edgeFinset.card * (n - 2).choose (s - 2) := by
  classical
  let Ps := (Finset.univ : Finset (Fin n)).powersetCard s
  have hind : ∀ S : Finset (Fin n),
      2 * (G.induce (S : Set (Fin n))).edgeFinset.card =
        ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v ∧ ({u, v} : Finset (Fin n)) ⊆ S then 1 else 0 := by
    intro S
    have hunivS : (Finset.univ : Finset ↥(S : Set (Fin n))) = S.attach := by ext; simp
    have hfiltS : S = Finset.univ.filter fun x : Fin n ↦ x ∈ S := by ext; simp
    rw [twice_card_edgeFinset_eq_sum_adj]
    calc ∑ u : ↥(S : Set (Fin n)), ∑ v : ↥(S : Set (Fin n)), (if G.Adj u.1 v.1 then 1 else 0)
        = ∑ u ∈ S.attach, ∑ v ∈ S.attach, (if G.Adj u.1 v.1 then 1 else 0) := by
          simp only [hunivS]; rfl
      _ = ∑ u ∈ S, ∑ v ∈ S, (if G.Adj u v then 1 else 0) := by
          have h1 : ∀ u : Fin n, (∑ v ∈ S.attach, if G.Adj u v.1 then 1 else 0) =
              ∑ v ∈ S, if G.Adj u v then 1 else 0 := fun u ↦
            Finset.sum_attach S (fun v ↦ if G.Adj u v then 1 else 0)
          simp_rw [h1]; exact Finset.sum_attach S (fun u ↦ ∑ v ∈ S, if G.Adj u v then 1 else 0)
      _ = ∑ u : Fin n, ∑ v : Fin n,
            (if u ∈ S then if v ∈ S then if G.Adj u v then 1 else 0 else 0 else 0) := by
          conv_lhs =>
            rw [hfiltS, Finset.sum_filter]
            arg 2; ext u
            rw [ite_congr rfl (fun _ ↦ by rw [hfiltS, Finset.sum_filter]) (fun _ ↦ rfl)]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      _ = ∑ u : Fin n, ∑ v : Fin n,
            (if G.Adj u v ∧ ({u, v} : Finset (Fin n)) ⊆ S then 1 else 0) :=
          Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
            by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, Finset.insert_subset_iff]
  apply Nat.mul_left_cancel two_pos
  calc 2 * ∑ S ∈ Ps, (G.induce (S : Set (Fin n))).edgeFinset.card
      = ∑ u : Fin n, ∑ v : Fin n, ∑ S ∈ Ps,
          (if G.Adj u v ∧ ({u, v} : Finset (Fin n)) ⊆ S then 1 else 0) := by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun S _ ↦ hind S, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then (n - 2).choose (s - 2) else 0) :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
          by_cases hadj : G.Adj u v
          · simp only [hadj, true_and, Finset.sum_boole, Nat.cast_id]
            exact card_superset_card_eq_choose hs2 hsn {u, v} (Finset.card_pair (G.ne_of_adj hadj))
          · simp [hadj]
    _ = (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then 1 else 0) * (n - 2).choose (s - 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    _ = 2 * (G.edgeFinset.card * (n - 2).choose (s - 2)) := by
        rw [← twice_card_edgeFinset_eq_sum_adj, mul_assoc]

/-- **Intended-domain benchmark (Erdős–Simonovits edge supersaturation)**: for every `k ≥ 3`,
counting edges (`edgeCountParameter`) is `k`-ESS-supersat under standard Lean axioms. -/
theorem isESSSupersat_edgeCountParameter {k : ℕ} (hk : 3 ≤ k) :
    edgeCountParameter.IsESSSupersat k := by
  classical
  intro W _ F hF ε hε
  let r : ℕ := Fintype.card W
  have hkr : k ≤ r := Nat.cast_le.mp (hF ▸ F.colorable_of_fintype.chromaticNumber_le)
  have hF_col : F.Colorable k := chromaticNumber_le_iff_colorable.mp hF.le
  have hF_not_col : ¬ F.Colorable (k - 1) := by
    rw [← chromaticNumber_le_iff_colorable, hF]
    exact fun hle ↦ absurd (Nat.cast_le.mp hle) (by omega)
  have hF_ce : F ⊑ completeEquipartiteGraph k r :=
    isContained_completeEquipartiteGraph_of_colorable hF_col.some r
      fun _ ↦ Fintype.card_le_of_injective _ Subtype.val_injective
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := by positivity
  let γ : ℝ := 1 - 1 / ((k - 1 : ℕ) : ℝ)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hγ_half : 1 / 2 ≤ γ := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast (by omega : 2 ≤ k - 1) : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ))
    dsimp [γ]; linarith
  let η : ℝ := min (ε' / 16) (1 / (4 * ((k - 1 : ℕ) : ℝ)))
  have hη : 0 < η := by positivity
  have hγ_add_2η : γ + 2 * η ≤ 1 := by
    have hη_le : η ≤ 1 / (4 * ((k - 1 : ℕ) : ℝ)) := min_le_right _ _
    have hle_div : 1 / (2 * ((k - 1 : ℕ) : ℝ)) ≤ 1 / ((k - 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hk1_pos (by linarith)
    have hmul : 2 * (1 / (4 * ((k - 1 : ℕ) : ℝ))) = 1 / (2 * ((k - 1 : ℕ) : ℝ)) := by ring
    dsimp [γ]; linarith
  obtain ⟨s₀, hs₀⟩ := erdos_stone_of_density (r := k - 1) (by omega) r hη
  let s : ℕ := max (max s₀ r) (⌈1 / η⌉₊ + 2)
  have hs_r : r ≤ s := (le_max_right s₀ r).trans (le_max_left _ _)
  have hs_s₀ : s₀ ≤ s := (le_max_left s₀ r).trans (le_max_left _ _)
  have hs2 : 2 ≤ s := (by omega : 2 ≤ r).trans hs_r
  have hs_η : 1 / η + 1 ≤ (s : ℝ) := by
    linarith [Nat.le_ceil (1 / η),
      (by exact_mod_cast (le_max_right _ _ : ⌈1 / η⌉₊ + 2 ≤ s) : (⌈1 / η⌉₊ : ℝ) + 2 ≤ (s : ℝ))]
  have hs_choose_pos : (0 : ℝ) < (s.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hs2
  let δ : ℝ := 2 * η / ((2 : ℝ) ^ s * (s.factorial : ℝ))
  have hδ : 0 < δ := by
    have : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
    positivity
  let N₀ : ℕ := max (2 * s) (⌈((k - 1 : ℕ) : ℝ) / (8 * η)⌉₊ + 2)
  refine ⟨δ, hδ, eventually_atTop.mpr ⟨N₀, fun n hn G hG_gt ↦ ?_⟩⟩
  have h2s_n : 2 * s ≤ n := (le_max_left _ _).trans hn
  have hsn : s ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2c_n : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hchoose2_le_sq : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have hnat : 2 * n.choose 2 ≤ n ^ 2 := by
      rw [h2c_n, sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have hr : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  have hn_le_2c : (n : ℝ) / 2 ≤ (n.choose 2 : ℝ) := by
    have hnat : n ≤ 2 * n.choose 2 := by
      rw [h2c_n]; simpa using Nat.mul_le_mul_left n (by omega : 1 ≤ n - 1)
    have hr : (n : ℝ) ≤ 2 * (n.choose 2 : ℝ) := by exact_mod_cast hnat
    linarith
  have hG_edges : (γ + 4 * η) * (n.choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
    have hnz : NeZero (k - 1) := ⟨by omega⟩
    have ht_le : edgeCountParameter (turanGraph n (k - 1)) ≤
        turanTypeFun edgeCountParameter n F :=
      le_turanTypeFun edgeCountParameter
        (free_of_colorable hF_not_col (Colorable.turanGraph n (k - 1)))
    have ht_nonneg : 0 ≤ turanTypeFun edgeCountParameter n F := by
      have h0 : 0 ≤ edgeCountParameter (turanGraph n (k - 1)) := by
        rw [edgeCountParameter_apply]; exact Nat.cast_nonneg _
      exact h0.trans ht_le
    have hsub := sub_le_card_edgeFinset_turanGraph_real n (k - 1) (by omega)
    rw [edgeCountParameter_apply] at ht_le hG_gt
    have ht_low : γ * (n.choose 2 : ℝ) - ((k - 1 : ℕ) : ℝ) / 8 ≤
        turanTypeFun edgeCountParameter n F := by
      have := mul_le_mul_of_nonneg_left hchoose2_le_sq (by linarith : 0 ≤ γ)
      dsimp [γ] at this ⊢; linarith
    have h1 : (1 + ε') * turanTypeFun edgeCountParameter n F ≤ (G.edgeFinset.card : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1]) ht_nonneg).trans hG_gt.le
    have hk_n : ((k - 1 : ℕ) : ℝ) / (8 * η) ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : ⌈((k - 1 : ℕ) : ℝ) / (8 * η)⌉₊ ≤ n))
    have hsurp : ((k - 1 : ℕ) : ℝ) / 4 ≤ 4 * η * (n.choose 2 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hk_n (show (0 : ℝ) ≤ 2 * η by positivity)
      have hcanc : 2 * η * (((k - 1 : ℕ) : ℝ) / (8 * η)) = ((k - 1 : ℕ) : ℝ) / 4 := by
        field_simp [hη.ne']; ring
      have hle4 : 2 * η * (n : ℝ) ≤ 4 * η * (n.choose 2 : ℝ) := by nlinarith
      linarith
    have hε'1 : ε' ≤ 1 := min_le_right ε 1
    have hηε' : η ≤ ε' / 16 := min_le_left _ _
    have h_mul_pos : 0 ≤ γ * (n.choose 2 : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    nlinarith
  let Ps : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard s
  let goodS := Ps.filter fun S : Finset (Fin n) ↦ F ⊑ G.induce (S : Set (Fin n))
  let badS := Ps.filter fun S : Finset (Fin n) ↦ ¬ F ⊑ G.induce (S : Set (Fin n))
  have hbad_ub : ∀ S ∈ badS,
      ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤ (γ + 2 * η) * (s.choose 2 : ℝ) := by
    intro S hS
    rw [Finset.mem_filter] at hS
    have hScard : Fintype.card ↥(S : Set (Fin n)) = s := by
      rw [show Fintype.card ↥(S : Set (Fin n)) = S.card from Fintype.card_coe S]
      exact (Finset.mem_powersetCard.mp hS.1).2
    have hlt : ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) <
        (γ + η) * ((s : ℝ) ^ 2 / 2) := by
      by_contra! hge
      have hce : completeEquipartiteGraph (k - 1 + 1) r ⊑ G.induce (S : Set (Fin n)) :=
        hs₀ (G.induce (S : Set (Fin n))) (hScard ▸ hs_s₀)
          (by simpa only [hScard, γ, one_div] using hge)
      rw [show k - 1 + 1 = k by omega] at hce
      exact hS.2 (hF_ce.trans hce)
    have h2cs : 2 * s.choose 2 = s * (s - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd]
    have hsc_eq : (s.choose 2 : ℝ) = (s : ℝ) * ((s : ℝ) - 1) / 2 := by
      have hc : (2 : ℝ) * (s.choose 2 : ℝ) = ((s * (s - 1) : ℕ) : ℝ) := by exact_mod_cast h2cs
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at hc; linarith
    have hs_half : (s : ℝ) / 2 ≤ η * (s.choose 2 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left (by linarith : 1 / η ≤ (s : ℝ) - 1) hη.le
      rw [mul_one_div_cancel hη.ne'] at hm
      have hm2 := mul_le_mul_of_nonneg_right hm (show (0 : ℝ) ≤ (s : ℝ) / 2 by positivity)
      rw [hsc_eq]; linarith
    have hs2_eq : (s : ℝ) ^ 2 / 2 = (s.choose 2 : ℝ) + (s : ℝ) / 2 := by rw [hsc_eq]; ring
    nlinarith [show (0 : ℝ) ≤ (s : ℝ) / 2 by positivity]
  have hgood_ub : ∀ S ∈ goodS,
      ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤ (s.choose 2 : ℝ) := fun S hS ↦ by
    rw [Finset.mem_filter] at hS
    have hle_top : (G.induce (S : Set (Fin n))).edgeFinset.card ≤
        (⊤ : SimpleGraph ↥(S : Set (Fin n))).edgeFinset.card :=
      Finset.card_le_card (edgeFinset_mono le_top)
    rw [card_edgeFinset_top_eq_card_choose_two,
      show Fintype.card ↥(S : Set (Fin n)) = S.card from Fintype.card_coe S,
      (Finset.mem_powersetCard.mp hS.1).2] at hle_top
    exact_mod_cast hle_top
  have hgood_lb : 2 * η * (n.choose s : ℝ) ≤ (goodS.card : ℝ) := by
    have hsum_r : ((G.edgeFinset.card : ℝ) * ((n - 2).choose (s - 2) : ℝ)) =
        (∑ S ∈ Ps, ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ)) := by
      exact_mod_cast (sum_powersetCard_card_edgeFinset_induce hs2 hsn G).symm
    have hsplit : (∑ S ∈ Ps, ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ)) =
        (∑ S ∈ goodS, ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ)) +
        (∑ S ∈ badS, ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not Ps _ _).symm
    have hsg : (∑ S ∈ goodS, ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ)) ≤
        (goodS.card : ℝ) * (s.choose 2 : ℝ) :=
      (Finset.sum_le_sum hgood_ub).trans_eq (by simp)
    have hbc : (badS.card : ℝ) ≤ (n.choose s : ℝ) := by
      have hle : badS.card ≤ Ps.card := Finset.card_filter_le _ _
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
      exact_mod_cast hle
    have hsb : (∑ S ∈ badS, ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ)) ≤
        (n.choose s : ℝ) * ((γ + 2 * η) * (s.choose 2 : ℝ)) :=
      ((Finset.sum_le_sum hbad_ub).trans_eq (by simp)).trans
        (mul_le_mul_of_nonneg_right hbc (by positivity))
    have hcm : (n.choose s : ℝ) * (s.choose 2 : ℝ) =
        (n.choose 2 : ℝ) * ((n - 2).choose (s - 2) : ℝ) := by
      exact_mod_cast @Nat.choose_mul n s 2 hs2
    have hlow_prod : (γ + 4 * η) * ((n.choose s : ℝ) * (s.choose 2 : ℝ)) ≤
        (G.edgeFinset.card : ℝ) * ((n - 2).choose (s - 2) : ℝ) := by
      rw [hcm, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hG_edges (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_right (by linarith) hs_choose_pos
  have hgood_le_copy : goodS.card ≤ copyCount F G * (n - r).choose (s - r) := by
    have hsub : goodS ⊆ (Finset.univ : Finset (F.Copy G)).biUnion
        fun f ↦ Ps.filter fun S : Finset (Fin n) ↦ Finset.univ.image f ⊆ S := fun S hS ↦ by
      rw [Finset.mem_filter] at hS
      obtain ⟨f₀⟩ := hS.2
      refine Finset.mem_biUnion.mpr ⟨(Copy.induce G (S : Set (Fin n))).comp f₀,
        Finset.mem_univ _, Finset.mem_filter.mpr ⟨hS.1, fun v hv ↦ ?_⟩⟩
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hv; exact (f₀ w).2
    rw [copyCount_eq_card_copy _ _ inferInstance]
    calc goodS.card
        ≤ ∑ f : F.Copy G, (Ps.filter fun S : Finset (Fin n) ↦ Finset.univ.image f ⊆ S).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _f : F.Copy G, (n - r).choose (s - r) := Finset.sum_le_sum fun f _ ↦
          card_superset_card_eq_le_choose hs_r hsn _
            (by simpa [r] using Finset.card_image_of_injective (Finset.univ : Finset W) f.injective)
      _ = Fintype.card (F.Copy G) * (n - r).choose (s - r) := by simp
  have hchoose_s_lb : (n : ℝ) ^ s / ((2 : ℝ) ^ s * (s.factorial : ℝ)) ≤ (n.choose s : ℝ) := by
    have hns : (n : ℝ) / 2 ≤ ((n - s : ℕ) : ℝ) := by
      have h2 : 2 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2s_n
      rw [Nat.cast_sub hsn]; linarith
    have hp1 : ((n : ℝ) / 2) ^ s ≤ ((n - s : ℕ) : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hns s
    have hp2 : ((n - s : ℕ) : ℝ) ^ s ≤ (s.factorial : ℝ) * (n.choose s : ℝ) := by
      exact_mod_cast pow_sub_le_factorial_mul_choose n s
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ s * (s.factorial : ℝ) := by
      have : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
      positivity
    rw [div_le_iff₀ hden_pos]
    calc (n : ℝ) ^ s = ((n : ℝ) / 2) ^ s * (2 : ℝ) ^ s := by
          rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      _ ≤ ((s.factorial : ℝ) * (n.choose s : ℝ)) * (2 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right (hp1.trans hp2) (by positivity)
      _ = (n.choose s : ℝ) * ((2 : ℝ) ^ s * (s.factorial : ℝ)) := by ring
  have hchoose_sr_ub : ((n - r).choose (s - r) : ℝ) ≤ (n : ℝ) ^ (s - r) := by
    exact_mod_cast (Nat.choose_le_pow (n - r) (s - r)).trans
      (Nat.pow_le_pow_left (Nat.sub_le n r) (s - r))
  have hpow_split : (n : ℝ) ^ s = (n : ℝ) ^ r * (n : ℝ) ^ (s - r) := by
    rw [← pow_add, Nat.add_sub_of_le hs_r]
  have hmain_mul : (δ * (n : ℝ) ^ r) * (n : ℝ) ^ (s - r) ≤
      (copyCount F G : ℝ) * (n : ℝ) ^ (s - r) := by
    calc (δ * (n : ℝ) ^ r) * (n : ℝ) ^ (s - r)
        = 2 * η * ((n : ℝ) ^ s / ((2 : ℝ) ^ s * (s.factorial : ℝ))) := by
          rw [mul_assoc, ← hpow_split]; dsimp [δ]; ring
      _ ≤ 2 * η * (n.choose s : ℝ) := mul_le_mul_of_nonneg_left hchoose_s_lb (by positivity)
      _ ≤ (goodS.card : ℝ) := hgood_lb
      _ ≤ (copyCount F G : ℝ) * ((n - r).choose (s - r) : ℝ) := by exact_mod_cast hgood_le_copy
      _ ≤ (copyCount F G : ℝ) * (n : ℝ) ^ (s - r) := by gcongr
  exact le_of_mul_le_mul_right hmain_mul (pow_pos hn_pos _)

end ESSSupersaturation

end Papers.arxiv_2410_09617
