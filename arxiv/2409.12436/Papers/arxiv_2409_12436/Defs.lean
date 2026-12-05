module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Zhang, Yun Hui Lin, Gerardo
   Berbeglia, "Approximate Resolution of Stochastic Choice-based Discrete Planning",
   arXiv:2409.12436, https://arxiv.org/abs/2409.12436. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Stochastic Choice-based Discrete Planning (`[DPP]`) Definitions

Core definitions and foundational properties for the general stochastic choice-based discrete
planning problem (`[DPP]`) from Section 2.1 of Jiajie Zhang, Yun Hui Lin, and Gerardo Berbeglia,
*Approximate Resolution of Stochastic Choice-based Discrete Planning* (`arXiv:2409.12436`).

## Main declarations

- **Decision space and LP relaxation**: `polyhedralBinarySet`, `polyhedralRelaxSet`,
  `polyhedralBinarySet_subset_polyhedralRelaxSet`, `convex_polyhedralRelaxSet`,
  `finite_isBinaryVec`, `finite_polyhedralBinarySet`.
- **Offer set, utility maximization, and canonical choice**: `offerSet`,
  `card_offerSet_eq_sum`, `offerSet_nonempty_of_sum_pos`, `IsUtilityMaximizer`,
  `IsUniqueUtilityMaximizer`, `utilityMaximizers`, `chosenOption`, `chosenOption_eq_some_iff`,
  `chosenOption_isSome_iff`, `exists_chosenOption_eq_some`, `chosenOption_eq_some_of_unique`,
  `measurableSet_chosenOption_eq_some`, `choiceIndicator`, `choiceIndicator_le_x`,
  `sum_choiceIndicator_eq_one`, `choiceIndicator_eq_of_unique`.
- **Scenario revenue and `[DPP]` objective**: `scenarioRevenue`,
  `scenarioRevenue_eq_of_chosenOption`, `scenarioRevenue_eq_of_unique`,
  `measurable_scenarioRevenue`, `scenarioRevenue_mem_Icc`, `scenarioRevenue_card_bounds`,
  `integrable_scenarioRevenue`, `dppObjective`, `dppOptVal`, `exists_dppOptVal_attained`,
  `dppObjective_eq_integral_unique`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2409.12436`):
- Section 2.1, Eq. `(1)`: `polyhedralBinarySet`, `polyhedralRelaxSet`,
  `finite_polyhedralBinarySet`.
- Section 2.1, Eqs. `(2)`–`(4)` and bounded-reward integrability: `offerSet`,
  `IsUtilityMaximizer`, `IsUniqueUtilityMaximizer`, `chosenOption`, `choiceIndicator`,
  `scenarioRevenue`, `scenarioRevenue_mem_Icc`, `scenarioRevenue_card_bounds`,
  `integrable_scenarioRevenue`, `dppObjective`, `dppOptVal`, `exists_dppOptVal_attained`,
  `dppObjective_eq_integral_unique`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_12436

open MeasureTheory

/-! ### Decision space and polyhedral relaxation -/

section DecisionSpace

variable {𝒥 : Type*} {m₁ m₂ : ℕ}

/-- Binary polyhedral decision space
`{x ∈ {0, 1}^𝒥 : ∀ i, ∑ j, C i j * x j ≤ d i ∧ ∀ k, ∑ j, H k j * x j = g k}`. -/
def polyhedralBinarySet [Fintype 𝒥] (C : Fin m₁ → 𝒥 → ℝ) (d : Fin m₁ → ℝ)
    (H : Fin m₂ → 𝒥 → ℝ) (g : Fin m₂ → ℝ) : Set (𝒥 → ℝ) :=
  {x | Optimization.IsBinaryVec x ∧
    (∀ i : Fin m₁, ∑ j : 𝒥, C i j * x j ≤ d i) ∧
    (∀ k : Fin m₂, ∑ j : 𝒥, H k j * x j = g k)}

lemma polyhedralBinarySet_def [Fintype 𝒥] (C : Fin m₁ → 𝒥 → ℝ) (d : Fin m₁ → ℝ)
    (H : Fin m₂ → 𝒥 → ℝ) (g : Fin m₂ → ℝ) :
    polyhedralBinarySet C d H g =
      {x | Optimization.IsBinaryVec x ∧
        (∀ i : Fin m₁, ∑ j : 𝒥, C i j * x j ≤ d i) ∧
        (∀ k : Fin m₂, ∑ j : 𝒥, H k j * x j = g k)} := by
  simp only [polyhedralBinarySet]

@[simp, grind =]
lemma mem_polyhedralBinarySet_iff [Fintype 𝒥] {C : Fin m₁ → 𝒥 → ℝ} {d : Fin m₁ → ℝ}
    {H : Fin m₂ → 𝒥 → ℝ} {g : Fin m₂ → ℝ} {x : 𝒥 → ℝ} :
    x ∈ polyhedralBinarySet C d H g ↔
      Optimization.IsBinaryVec x ∧
      (∀ i : Fin m₁, ∑ j : 𝒥, C i j * x j ≤ d i) ∧
      (∀ k : Fin m₂, ∑ j : 𝒥, H k j * x j = g k) := Iff.rfl

/-- Continuous polyhedral relaxation `[0, 1]^𝒥` of `polyhedralBinarySet`. -/
def polyhedralRelaxSet [Fintype 𝒥] (C : Fin m₁ → 𝒥 → ℝ) (d : Fin m₁ → ℝ)
    (H : Fin m₂ → 𝒥 → ℝ) (g : Fin m₂ → ℝ) : Set (𝒥 → ℝ) :=
  {x | Optimization.IsUnitIntervalVec x ∧
    (∀ i : Fin m₁, ∑ j : 𝒥, C i j * x j ≤ d i) ∧
    (∀ k : Fin m₂, ∑ j : 𝒥, H k j * x j = g k)}

lemma polyhedralRelaxSet_def [Fintype 𝒥] (C : Fin m₁ → 𝒥 → ℝ) (d : Fin m₁ → ℝ)
    (H : Fin m₂ → 𝒥 → ℝ) (g : Fin m₂ → ℝ) :
    polyhedralRelaxSet C d H g =
      {x | Optimization.IsUnitIntervalVec x ∧
        (∀ i : Fin m₁, ∑ j : 𝒥, C i j * x j ≤ d i) ∧
        (∀ k : Fin m₂, ∑ j : 𝒥, H k j * x j = g k)} := by
  simp only [polyhedralRelaxSet]

@[simp, grind =]
lemma mem_polyhedralRelaxSet_iff [Fintype 𝒥] {C : Fin m₁ → 𝒥 → ℝ} {d : Fin m₁ → ℝ}
    {H : Fin m₂ → 𝒥 → ℝ} {g : Fin m₂ → ℝ} {x : 𝒥 → ℝ} :
    x ∈ polyhedralRelaxSet C d H g ↔
      Optimization.IsUnitIntervalVec x ∧
      (∀ i : Fin m₁, ∑ j : 𝒥, C i j * x j ≤ d i) ∧
      (∀ k : Fin m₂, ∑ j : 𝒥, H k j * x j = g k) := Iff.rfl

/-- Every binary feasible decision lies in the continuous polyhedral relaxation. -/
theorem polyhedralBinarySet_subset_polyhedralRelaxSet [Fintype 𝒥] (C : Fin m₁ → 𝒥 → ℝ)
    (d : Fin m₁ → ℝ) (H : Fin m₂ → 𝒥 → ℝ) (g : Fin m₂ → ℝ) :
    polyhedralBinarySet C d H g ⊆ polyhedralRelaxSet C d H g :=
  fun _ hx ↦ ⟨hx.1.isUnitIntervalVec, hx.2⟩

/-- The continuous polyhedral relaxation `polyhedralRelaxSet C d H g` is convex over `ℝ`. -/
theorem convex_polyhedralRelaxSet [Fintype 𝒥] (C : Fin m₁ → 𝒥 → ℝ) (d : Fin m₁ → ℝ)
    (H : Fin m₂ → 𝒥 → ℝ) (g : Fin m₂ → ℝ) :
    Convex ℝ (polyhedralRelaxSet C d H g) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_polyhedralRelaxSet_iff, Optimization.isUnitIntervalVec_iff] at hx hy ⊢
  refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun k ↦ ?_⟩
  · have hxj := hx.1 j
    have hyj := hy.1 j
    refine ⟨add_nonneg (mul_nonneg ha hxj.1) (mul_nonneg hb hyj.1), ?_⟩
    have hle : a * x j + b * y j ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hxj.2 ha) (mul_le_mul_of_nonneg_left hyj.2 hb)
    simpa [mul_one, hab] using hle
  · have hlin :
        ∑ j : 𝒥, C i j * (a • x + b • y) j =
          a * (∑ j : 𝒥, C i j * x j) + b * (∑ j : 𝒥, C i j * y j) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
        (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hlin]
    calc a * (∑ j : 𝒥, C i j * x j) + b * (∑ j : 𝒥, C i j * y j)
        ≤ a * d i + b * d i :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 i) ha)
            (mul_le_mul_of_nonneg_left (hy.2.1 i) hb)
      _ = d i := by rw [← add_mul, hab, one_mul]
  · have hlin :
        ∑ j : 𝒥, H k j * (a • x + b • y) j =
          a * (∑ j : 𝒥, H k j * x j) + b * (∑ j : 𝒥, H k j * y j) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
        (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hlin, hx.2.2 k, hy.2.2 k, ← add_mul, hab, one_mul]

/-- The set of binary vectors on a finite index type `𝒥` is finite. -/
theorem finite_isBinaryVec [Finite 𝒥] : ({x : 𝒥 → ℝ | Optimization.IsBinaryVec x}).Finite := by
  classical
  let embed : (𝒥 → Bool) → (𝒥 → ℝ) := fun b j ↦ if b j then 1 else 0
  refine (Set.finite_range embed).subset fun x hx ↦ ?_
  refine ⟨fun j ↦ decide (x j = 1), funext fun j ↦ ?_⟩
  rcases Optimization.isBinary_iff (x j) |>.mp (hx j) with h0 | h1
  · simp [embed, h0]
  · simp [embed, h1]

/-- The binary polyhedral decision space `polyhedralBinarySet C d H g` is finite. -/
theorem finite_polyhedralBinarySet [Fintype 𝒥] (C : Fin m₁ → 𝒥 → ℝ) (d : Fin m₁ → ℝ)
    (H : Fin m₂ → 𝒥 → ℝ) (g : Fin m₂ → ℝ) :
    (polyhedralBinarySet C d H g).Finite :=
  finite_isBinaryVec.subset fun _ hx ↦ hx.1

end DecisionSpace

/-! ### Offer sets, utility maximizers, and canonical choice selector -/

section OfferSetAndChoice

variable {𝒥 : Type*}

/-- The offer set (choice set) `𝒞(x) = {j ∈ 𝒥 : x j = 1}` induced by `x : 𝒥 → ℝ`. -/
noncomputable def offerSet [Fintype 𝒥] (x : 𝒥 → ℝ) : Finset 𝒥 :=
  @Finset.filter 𝒥 (fun j ↦ x j = 1) (Classical.decPred _) Finset.univ

lemma offerSet_def [Fintype 𝒥] (x : 𝒥 → ℝ) :
    offerSet x = @Finset.filter 𝒥 (fun j ↦ x j = 1) (Classical.decPred _) Finset.univ := by
  simp only [offerSet]

@[simp, grind =]
lemma mem_offerSet_iff [Fintype 𝒥] {x : 𝒥 → ℝ} {j : 𝒥} :
    j ∈ offerSet x ↔ x j = 1 := by
  simp [offerSet]

/-- For a binary vector `x`, the cardinality of `offerSet x` equals `∑ j, x j`. -/
theorem card_offerSet_eq_sum [Fintype 𝒥] {x : 𝒥 → ℝ} (hx : Optimization.IsBinaryVec x) :
    ((offerSet x).card : ℝ) = ∑ j : 𝒥, x j := by
  classical
  have hsum : ∑ j : 𝒥, x j = ∑ j : 𝒥, if j ∈ offerSet x then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Optimization.isBinary_iff (x j) |>.mp (hx j) with h0 | h1
    · have hnot : j ∉ offerSet x := by simp [h0]
      simp [h0, hnot]
    · have hmem : j ∈ offerSet x := by simp [h1]
      simp [h1, hmem]
  rw [hsum, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- If a binary vector `x` has strictly positive sum, its offer set is nonempty. -/
theorem offerSet_nonempty_of_sum_pos [Fintype 𝒥] {x : 𝒥 → ℝ}
    (hx : Optimization.IsBinaryVec x) (hpos : 0 < ∑ j : 𝒥, x j) :
    (offerSet x).Nonempty := by
  rw [← card_offerSet_eq_sum hx] at hpos
  exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)

/-- Option `j` maximizes utility `u` over finite offer set `S`. -/
def IsUtilityMaximizer (u : 𝒥 → ℝ) (S : Finset 𝒥) (j : 𝒥) : Prop :=
  j ∈ S ∧ ∀ k ∈ S, u k ≤ u j

lemma isUtilityMaximizer_def (u : 𝒥 → ℝ) (S : Finset 𝒥) (j : 𝒥) :
    IsUtilityMaximizer u S j = (j ∈ S ∧ ∀ k ∈ S, u k ≤ u j) := by
  simp only [IsUtilityMaximizer]

@[simp, grind =]
lemma isUtilityMaximizer_iff {u : 𝒥 → ℝ} {S : Finset 𝒥} {j : 𝒥} :
    IsUtilityMaximizer u S j ↔ j ∈ S ∧ ∀ k ∈ S, u k ≤ u j := Iff.rfl

/-- Option `j` strictly maximizes utility `u` over finite offer set `S`. -/
def IsUniqueUtilityMaximizer (u : 𝒥 → ℝ) (S : Finset 𝒥) (j : 𝒥) : Prop :=
  j ∈ S ∧ ∀ k ∈ S, k ≠ j → u k < u j

lemma isUniqueUtilityMaximizer_def (u : 𝒥 → ℝ) (S : Finset 𝒥) (j : 𝒥) :
    IsUniqueUtilityMaximizer u S j = (j ∈ S ∧ ∀ k ∈ S, k ≠ j → u k < u j) := by
  simp only [IsUniqueUtilityMaximizer]

@[simp, grind =]
lemma isUniqueUtilityMaximizer_iff {u : 𝒥 → ℝ} {S : Finset 𝒥} {j : 𝒥} :
    IsUniqueUtilityMaximizer u S j ↔ j ∈ S ∧ ∀ k ∈ S, k ≠ j → u k < u j := Iff.rfl

/-- Every unique utility maximizer is a utility maximizer. -/
theorem IsUniqueUtilityMaximizer.isUtilityMaximizer {u : 𝒥 → ℝ} {S : Finset 𝒥} {j : 𝒥}
    (h : IsUniqueUtilityMaximizer u S j) : IsUtilityMaximizer u S j := by
  classical
  exact ⟨h.1, fun k hk ↦ if hkj : k = j then hkj ▸ le_rfl else (h.2 k hk hkj).le⟩

/-- Uniqueness of a strict utility maximizer within `S`. -/
theorem IsUniqueUtilityMaximizer.eq_of_isUtilityMaximizer {u : 𝒥 → ℝ} {S : Finset 𝒥} {j₁ j₂ : 𝒥}
    (h₁ : IsUniqueUtilityMaximizer u S j₁) (h₂ : IsUtilityMaximizer u S j₂) : j₁ = j₂ := by
  by_contra hne
  have hlt : u j₂ < u j₁ := h₁.2 j₂ h₂.1 (Ne.symm hne)
  have hle : u j₁ ≤ u j₂ := h₂.2 j₁ h₁.1
  linarith

/-- If `u` is injective on `(S : Set 𝒥)`, any utility maximizer in `S` is a unique utility
maximizer. -/
theorem isUniqueUtilityMaximizer_of_injOn {u : 𝒥 → ℝ} {S : Finset 𝒥} {j : 𝒥}
    (hInj : (S : Set 𝒥).InjOn u) (hMax : IsUtilityMaximizer u S j) :
    IsUniqueUtilityMaximizer u S j := by
  refine ⟨hMax.1, fun k hk hkj ↦ lt_of_le_of_ne (hMax.2 k hk) fun heq ↦ hkj ?_⟩
  exact hInj hk hMax.1 heq

/-- Finite set of all utility maximizers of `u` inside `S`. -/
noncomputable def utilityMaximizers (u : 𝒥 → ℝ) (S : Finset 𝒥) : Finset 𝒥 :=
  @Finset.filter 𝒥 (fun j ↦ IsUtilityMaximizer u S j) (Classical.decPred _) S

lemma utilityMaximizers_def (u : 𝒥 → ℝ) (S : Finset 𝒥) :
    utilityMaximizers u S =
      @Finset.filter 𝒥 (fun j ↦ IsUtilityMaximizer u S j) (Classical.decPred _) S := by
  simp only [utilityMaximizers]

@[simp, grind =]
lemma mem_utilityMaximizers_iff {u : 𝒥 → ℝ} {S : Finset 𝒥} {j : 𝒥} :
    j ∈ utilityMaximizers u S ↔ IsUtilityMaximizer u S j := by
  simp only [utilityMaximizers, Finset.mem_filter, isUtilityMaximizer_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every utility maximizer in `utilityMaximizers u S` belongs to `S`. -/
theorem utilityMaximizers_subset (u : 𝒥 → ℝ) (S : Finset 𝒥) :
    utilityMaximizers u S ⊆ S :=
  fun _ hj ↦ (mem_utilityMaximizers_iff.mp hj).1

/-- Any nonempty finite offer set has at least one utility maximizer. -/
theorem utilityMaximizers_nonempty {u : 𝒥 → ℝ} {S : Finset 𝒥} (hS : S.Nonempty) :
    (utilityMaximizers u S).Nonempty := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image S u hS
  exact ⟨j, mem_utilityMaximizers_iff.mpr ⟨hj, hmax⟩⟩

/-- Canonical measurable deterministic utility-maximizer selector on finite `𝒥`, breaking utility
ties by minimizing `(Fintype.equivFin 𝒥) j` (returning `none` if `S = ∅`). -/
noncomputable def chosenOption [Fintype 𝒥] (u : 𝒥 → ℝ) (S : Finset 𝒥) : Option 𝒥 :=
  let M := utilityMaximizers u S
  @dite (Option 𝒥) M.Nonempty (Classical.propDecidable _)
    (fun hM ↦ some ((Fintype.equivFin 𝒥).symm ((M.image (Fintype.equivFin 𝒥)).min' (hM.image _))))
    (fun _ ↦ none)

lemma chosenOption_def [Fintype 𝒥] (u : 𝒥 → ℝ) (S : Finset 𝒥) :
    chosenOption u S =
      let M := utilityMaximizers u S
      @dite (Option 𝒥) M.Nonempty (Classical.propDecidable _)
        (fun hM ↦
          some ((Fintype.equivFin 𝒥).symm ((M.image (Fintype.equivFin 𝒥)).min' (hM.image _))))
        (fun _ ↦ none) := by
  simp only [chosenOption]

/-- Exact characterization of `chosenOption u S = some j`: `j` maximizes `u` over `S` and strictly
beats every element of `S` with smaller `Fintype.equivFin 𝒥` index. -/
theorem chosenOption_eq_some_iff [Fintype 𝒥] {u : 𝒥 → ℝ} {S : Finset 𝒥} {j : 𝒥} :
    chosenOption u S = some j ↔
      j ∈ S ∧ (∀ k ∈ S, u k ≤ u j) ∧
      (∀ k ∈ S, (Fintype.equivFin 𝒥) k < (Fintype.equivFin 𝒥) j → u k < u j) := by
  classical
  let e := Fintype.equivFin 𝒥
  let M := utilityMaximizers u S
  rw [chosenOption_def]
  constructor
  · intro h
    by_cases hM : M.Nonempty
    · rw [dite_eq_left hM] at h
      simp only [Option.some.injEq] at h
      have heq : (M.image e).min' (hM.image e) = e j := by
        simpa [e] using congrArg e h
      have hjM : j ∈ M := by
        have hmem : e j ∈ M.image e := heq ▸ Finset.min'_mem (M.image e) (hM.image e)
        rcases Finset.mem_image.mp hmem with ⟨j', hj', he⟩
        exact e.injective he ▸ hj'
      have hjMax : IsUtilityMaximizer u S j := mem_utilityMaximizers_iff.mp hjM
      refine ⟨hjMax.1, hjMax.2, fun k hk hlt ↦ lt_of_le_of_ne (hjMax.2 k hk) fun hequ ↦ ?_⟩
      have hkM : k ∈ M := mem_utilityMaximizers_iff.mpr
        ⟨hk, fun l hl ↦ hequ ▸ hjMax.2 l hl⟩
      have hmin : e j ≤ e k :=
        heq ▸ Finset.min'_le (M.image e) (e k) (Finset.mem_image_of_mem e hkM)
      exact absurd hmin (not_le_of_gt hlt)
    · rw [dite_eq_right hM] at h
      simp at h
  · rintro ⟨hjS, hmax, htie⟩
    have hjM : j ∈ M := mem_utilityMaximizers_iff.mpr ⟨hjS, hmax⟩
    have hM : M.Nonempty := ⟨j, hjM⟩
    rw [dite_eq_left hM]
    congr 1
    apply e.injective
    rw [e.apply_symm_apply]
    refine le_antisymm ?_ ?_
    · exact Finset.min'_le (M.image e) (e j) (Finset.mem_image_of_mem e hjM)
    · have hmem : (M.image e).min' (hM.image e) ∈ M.image e :=
        Finset.min'_mem (M.image e) (hM.image e)
      rcases Finset.mem_image.mp hmem with ⟨k, hkM, hke⟩
      have hkMax : IsUtilityMaximizer u S k := mem_utilityMaximizers_iff.mp hkM
      by_contra hgt
      have hlt : e k < e j := hke ▸ not_le.mp hgt
      have huk : u k < u j := htie k hkMax.1 hlt
      have huj : u j ≤ u k := hkMax.2 j hjS
      linarith

/-- `chosenOption u S` returns `some _` if and only if `S` is nonempty. -/
theorem chosenOption_isSome_iff [Fintype 𝒥] {u : 𝒥 → ℝ} {S : Finset 𝒥} :
    (chosenOption u S).isSome ↔ S.Nonempty := by
  classical
  rw [chosenOption_def]
  constructor
  · intro h
    by_cases hM : (utilityMaximizers u S).Nonempty
    · obtain ⟨j, hj⟩ := hM
      exact ⟨j, (mem_utilityMaximizers_iff.mp hj).1⟩
    · rw [dite_eq_right hM] at h
      simp at h
  · intro hS
    have hM : (utilityMaximizers u S).Nonempty := utilityMaximizers_nonempty hS
    rw [dite_eq_left hM]
    rfl

/-- Every nonempty finite offer set `S` admits a chosen utility maximizer `j ∈ S`. -/
theorem exists_chosenOption_eq_some [Fintype 𝒥] {u : 𝒥 → ℝ} {S : Finset 𝒥} (hS : S.Nonempty) :
    ∃ j ∈ S, chosenOption u S = some j ∧ IsUtilityMaximizer u S j := by
  have hs : (chosenOption u S).isSome := chosenOption_isSome_iff.mpr hS
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
  have hchar := chosenOption_eq_some_iff.mp hj
  exact ⟨j, hchar.1, hj, hchar.1, hchar.2.1⟩

/-- If `j` is the unique utility maximizer of `u` over `S`, then `chosenOption u S = some j`. -/
theorem chosenOption_eq_some_of_unique [Fintype 𝒥] {u : 𝒥 → ℝ} {S : Finset 𝒥} {j : 𝒥}
    (h : IsUniqueUtilityMaximizer u S j) : chosenOption u S = some j := by
  refine chosenOption_eq_some_iff.mpr ⟨h.1, h.isUtilityMaximizer.2, fun k hk hlt ↦ ?_⟩
  exact h.2 k hk fun heq ↦ absurd (congrArg (Fintype.equivFin 𝒥) heq) hlt.ne

/-- For fixed `S` and `j`, the event `{u : 𝒥 → ℝ | chosenOption u S = some j}` is measurable
with respect to the product `MeasurableSpace` on `𝒥 → ℝ`. -/
theorem measurableSet_chosenOption_eq_some [Fintype 𝒥] (S : Finset 𝒥) (j : 𝒥) :
    MeasurableSet {u : 𝒥 → ℝ | chosenOption u S = some j} := by
  classical
  by_cases hjS : j ∈ S
  · have heq :
        {u : 𝒥 → ℝ | chosenOption u S = some j} =
          (⋂ k ∈ S, {u : 𝒥 → ℝ | u k ≤ u j}) ∩
            (⋂ k ∈ S.filter (fun k ↦ (Fintype.equivFin 𝒥) k < (Fintype.equivFin 𝒥) j),
              {u : 𝒥 → ℝ | u k < u j}) := by
      ext u
      simp only [Set.mem_ofPred_eq, chosenOption_eq_some_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_filter, and_imp]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hjS, h1, h2⟩⟩
    rw [heq]
    refine MeasurableSet.inter ?_ ?_
    · exact Finset.measurableSet_biInter S fun k _ ↦
        measurableSet_le (measurable_pi_apply k) (measurable_pi_apply j)
    · exact Finset.measurableSet_biInter _ fun k _ ↦
        measurableSet_lt (measurable_pi_apply k) (measurable_pi_apply j)
  · have hempty : {u : 𝒥 → ℝ | chosenOption u S = some j} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, chosenOption_eq_some_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hjS h.1
    rw [hempty]
    exact MeasurableSet.empty

/-- Deterministic choice indicator `I{j = argmax_{k ∈ 𝒞(x)} u_k}` induced by `chosenOption`. -/
noncomputable def choiceIndicator [Fintype 𝒥] (u : 𝒥 → ℝ) (x : 𝒥 → ℝ) (j : 𝒥) : ℝ :=
  @ite ℝ (chosenOption u (offerSet x) = some j) (Classical.propDecidable _) 1 0

lemma choiceIndicator_def [Fintype 𝒥] (u x : 𝒥 → ℝ) :
    choiceIndicator u x =
      fun j ↦ @ite ℝ (chosenOption u (offerSet x) = some j) (Classical.propDecidable _) 1 0 := by
  ext j
  simp only [choiceIndicator]

@[simp, grind =]
lemma choiceIndicator_apply [Fintype 𝒥] (u x : 𝒥 → ℝ) (j : 𝒥) :
    choiceIndicator u x j =
      @ite ℝ (chosenOption u (offerSet x) = some j) (Classical.propDecidable _) 1 0 := by
  simp only [choiceIndicator]

/-- `choiceIndicator` is binary (`0` or `1`). -/
theorem isBinary_choiceIndicator [Fintype 𝒥] (u x : 𝒥 → ℝ) (j : 𝒥) :
    Optimization.IsBinary (choiceIndicator u x j) := by
  classical
  change Optimization.IsBinary
    (@ite ℝ (chosenOption u (offerSet x) = some j) (Classical.propDecidable _) 1 0)
  by_cases h : chosenOption u (offerSet x) = some j
  · rw [ite_eq_left h]
    exact Optimization.isBinary_one
  · rw [ite_eq_right h]
    exact Optimization.isBinary_zero

/-- `choiceIndicator` is nonnegative. -/
theorem choiceIndicator_nonneg [Fintype 𝒥] (u x : 𝒥 → ℝ) (j : 𝒥) :
    0 ≤ choiceIndicator u x j :=
  (isBinary_choiceIndicator u x j).nonneg

/-- `choiceIndicator` is at most `1`. -/
theorem choiceIndicator_le_one [Fintype 𝒥] (u x : 𝒥 → ℝ) (j : 𝒥) :
    choiceIndicator u x j ≤ 1 :=
  (isBinary_choiceIndicator u x j).le_one

/-- An option outside `offerSet x` has `choiceIndicator u x j = 0`. -/
theorem choiceIndicator_eq_zero_of_notMem [Fintype 𝒥] {u x : 𝒥 → ℝ} {j : 𝒥}
    (hj : j ∉ offerSet x) : choiceIndicator u x j = 0 := by
  rw [choiceIndicator_apply]
  refine ite_eq_right fun h ↦ ?_
  exact absurd (chosenOption_eq_some_iff.mp h).1 hj

/-- For any binary vector `x`, `choiceIndicator u x j ≤ x j`. -/
theorem choiceIndicator_le_x [Fintype 𝒥] {u x : 𝒥 → ℝ} (hx : Optimization.IsBinaryVec x)
    (j : 𝒥) : choiceIndicator u x j ≤ x j := by
  classical
  rw [choiceIndicator_apply]
  by_cases h : chosenOption u (offerSet x) = some j
  · rw [ite_eq_left h]
    have hj : j ∈ offerSet x := (chosenOption_eq_some_iff.mp h).1
    rw [mem_offerSet_iff.mp hj]
  · rw [ite_eq_right h]
    exact (hx j).nonneg

/-- When `offerSet x` is nonempty, `choiceIndicator u x` sums to `1` over `𝒥`. -/
theorem sum_choiceIndicator_eq_one [Fintype 𝒥] (u : 𝒥 → ℝ) {x : 𝒥 → ℝ}
    (hx : (offerSet x).Nonempty) : ∑ j : 𝒥, choiceIndicator u x j = 1 := by
  classical
  obtain ⟨j₀, _, hj₀, _⟩ := exists_chosenOption_eq_some (u := u) hx
  have hsum : ∑ j : 𝒥, choiceIndicator u x j = ∑ j : 𝒥, if j = j₀ then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [choiceIndicator_apply, hj₀]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Option.some.inj h1).symm h2
    · exact absurd (congrArg some h2.symm) h1
    · rfl
  rw [hsum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j₀)]

/-- Under a unique utility maximizer `j₀`, `choiceIndicator u x` is the Kronecker delta at `j₀`. -/
theorem choiceIndicator_eq_of_unique [Fintype 𝒥] {u x : 𝒥 → ℝ} {j₀ : 𝒥}
    (h : IsUniqueUtilityMaximizer u (offerSet x) j₀) (j : 𝒥) :
    choiceIndicator u x j = @ite ℝ (j = j₀) (Classical.propDecidable _) 1 0 := by
  classical
  rw [choiceIndicator_apply, chosenOption_eq_some_of_unique h]
  by_cases hjj : j = j₀
  · have h1 : some j₀ = some j := congrArg some hjj.symm
    rw [ite_eq_left h1, ite_eq_left hjj]
  · have h1 : some j₀ ≠ some j := fun heq ↦ hjj (Option.some.inj heq).symm
    rw [ite_eq_right h1, ite_eq_right hjj]

/-- Under `InjOn u (offerSet x)`, `choiceIndicator u x j` agrees with the indicator of
`IsUniqueUtilityMaximizer u (offerSet x) j`. -/
theorem choiceIndicator_eq_ite_isUnique [Fintype 𝒥] {u x : 𝒥 → ℝ}
    (hInj : ((offerSet x : Finset 𝒥) : Set 𝒥).InjOn u) (j : 𝒥) :
    choiceIndicator u x j =
      @ite ℝ (IsUniqueUtilityMaximizer u (offerSet x) j) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases huniq : IsUniqueUtilityMaximizer u (offerSet x) j
  · have hch : choiceIndicator u x j = 1 := by
      rw [choiceIndicator_eq_of_unique huniq, ite_eq_left rfl]
    rw [hch, ite_eq_left huniq]
  · have hch : choiceIndicator u x j = 0 := by
      rw [choiceIndicator_apply]
      refine ite_eq_right fun hsome ↦ ?_
      have hch_some := chosenOption_eq_some_iff.mp hsome
      exact huniq (isUniqueUtilityMaximizer_of_injOn hInj ⟨hch_some.1, hch_some.2.1⟩)
    rw [hch, ite_eq_right huniq]

end OfferSetAndChoice

/-! ### Scenario revenue and `[DPP]` expected reward objective -/

section DPPObjective

variable {𝒥 Ξ : Type*} [Fintype 𝒥]

/-- Random scenario revenue `Q(x, ξ) = ∑ j, R j ξ * choiceIndicator (fun k ↦ U k ξ) x j`. -/
noncomputable def scenarioRevenue (R U : 𝒥 → Ξ → ℝ) (x : 𝒥 → ℝ) (ξ : Ξ) : ℝ :=
  ∑ j : 𝒥, R j ξ * choiceIndicator (fun k ↦ U k ξ) x j

lemma scenarioRevenue_def (R U : 𝒥 → Ξ → ℝ) (x : 𝒥 → ℝ) :
    scenarioRevenue R U x = fun ξ ↦ ∑ j : 𝒥, R j ξ * choiceIndicator (fun k ↦ U k ξ) x j := by
  ext ξ
  simp only [scenarioRevenue]

@[simp, grind =]
lemma scenarioRevenue_apply (R U : 𝒥 → Ξ → ℝ) (x : 𝒥 → ℝ) (ξ : Ξ) :
    scenarioRevenue R U x ξ = ∑ j : 𝒥, R j ξ * choiceIndicator (fun k ↦ U k ξ) x j := by
  simp only [scenarioRevenue]

/-- When `chosenOption (fun k ↦ U k ξ) (offerSet x) = some j₀`,
`scenarioRevenue R U x ξ = R j₀ ξ`. -/
theorem scenarioRevenue_eq_of_chosenOption {R U : 𝒥 → Ξ → ℝ} {x : 𝒥 → ℝ} {ξ : Ξ} {j₀ : 𝒥}
    (h : chosenOption (fun k ↦ U k ξ) (offerSet x) = some j₀) :
    scenarioRevenue R U x ξ = R j₀ ξ := by
  classical
  have hsum : scenarioRevenue R U x ξ = ∑ j : 𝒥, if j = j₀ then R j ξ else 0 := by
    rw [scenarioRevenue_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [choiceIndicator_apply, h]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd (Option.some.inj h1).symm h2
    · exact absurd (congrArg some h2.symm) h1
    · simp
  rw [hsum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j₀)]

/-- Under a unique utility maximizer `j₀` at `ξ`, `scenarioRevenue R U x ξ = R j₀ ξ`. -/
theorem scenarioRevenue_eq_of_unique {R U : 𝒥 → Ξ → ℝ} {x : 𝒥 → ℝ} {ξ : Ξ} {j₀ : 𝒥}
    (h : IsUniqueUtilityMaximizer (fun k ↦ U k ξ) (offerSet x) j₀) :
    scenarioRevenue R U x ξ = R j₀ ξ :=
  scenarioRevenue_eq_of_chosenOption (chosenOption_eq_some_of_unique h)

/-- Under `InjOn` of `ξ`-utilities on `offerSet x`, `scenarioRevenue` is independent of
tie-breaking and equals the unique-maximizer sum. -/
theorem scenarioRevenue_eq_sum_unique_of_injOn (R : 𝒥 → Ξ → ℝ) {U : 𝒥 → Ξ → ℝ} {x : 𝒥 → ℝ}
    {ξ : Ξ} (hInj : ((offerSet x : Finset 𝒥) : Set 𝒥).InjOn (fun j ↦ U j ξ)) :
    scenarioRevenue R U x ξ =
      ∑ j : 𝒥, R j ξ *
        @ite ℝ (IsUniqueUtilityMaximizer (fun k ↦ U k ξ) (offerSet x) j)
          (Classical.propDecidable _) 1 0 := by
  classical
  rw [scenarioRevenue_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [choiceIndicator_eq_ite_isUnique hInj j]

/-- Measurability of `scenarioRevenue R U x` when each `R j` and `U j` is measurable. -/
theorem measurable_scenarioRevenue [MeasurableSpace Ξ] {R U : 𝒥 → Ξ → ℝ}
    (hR : ∀ j : 𝒥, Measurable (R j)) (hU : ∀ j : 𝒥, Measurable (U j)) (x : 𝒥 → ℝ) :
    Measurable (scenarioRevenue R U x) := by
  classical
  rw [show scenarioRevenue R U x =
      fun ξ ↦ ∑ j : 𝒥, R j ξ * choiceIndicator (fun k ↦ U k ξ) x j from rfl]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ (hR j).mul ?_
  have hpi : Measurable (fun ξ (k : 𝒥) ↦ U k ξ) := measurable_pi_iff.mpr hU
  have hset :
      MeasurableSet {ξ : Ξ | chosenOption (fun k ↦ U k ξ) (offerSet x) = some j} :=
    (measurableSet_chosenOption_eq_some (offerSet x) j).preimage hpi
  exact Measurable.ite hset measurable_const measurable_const

/-- For a nonempty offer set and rewards bounded in `[R_underbar, R_bar]`, `scenarioRevenue`
lies in `[R_underbar, R_bar]`. -/
theorem scenarioRevenue_mem_Icc {R U : 𝒥 → Ξ → ℝ} {x : 𝒥 → ℝ} {ξ : Ξ} {R_underbar R_bar : ℝ}
    (hx : (offerSet x).Nonempty) (hR : ∀ j : 𝒥, R_underbar ≤ R j ξ ∧ R j ξ ≤ R_bar) :
    R_underbar ≤ scenarioRevenue R U x ξ ∧ scenarioRevenue R U x ξ ≤ R_bar := by
  obtain ⟨j₀, _, hj₀, _⟩ := exists_chosenOption_eq_some (u := fun k ↦ U k ξ) hx
  rw [scenarioRevenue_eq_of_chosenOption hj₀]
  exact hR j₀

/-- When `R_underbar ≤ 0 ≤ R_bar` and `R j ξ ∈ [R_underbar, R_bar]`, `scenarioRevenue` satisfies
`R_underbar * |𝒥| ≤ scenarioRevenue R U x ξ ≤ R_bar * |𝒥|`. -/
theorem scenarioRevenue_card_bounds {R U : 𝒥 → Ξ → ℝ} {x : 𝒥 → ℝ} {ξ : Ξ}
    {R_underbar R_bar : ℝ} (hR : ∀ j : 𝒥, R_underbar ≤ R j ξ ∧ R j ξ ≤ R_bar)
    (hlo : R_underbar ≤ 0) (hhi : 0 ≤ R_bar) :
    R_underbar * (Fintype.card 𝒥 : ℝ) ≤ scenarioRevenue R U x ξ ∧
      scenarioRevenue R U x ξ ≤ R_bar * (Fintype.card 𝒥 : ℝ) := by
  by_cases hx : (offerSet x).Nonempty
  · obtain ⟨j₀, _, hj₀, _⟩ := exists_chosenOption_eq_some (u := fun k ↦ U k ξ) hx
    rw [scenarioRevenue_eq_of_chosenOption hj₀]
    have hcard : (1 : ℝ) ≤ (Fintype.card 𝒥 : ℝ) := by
      have hne : Nonempty 𝒥 := ⟨j₀⟩
      exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
    have h1 : R_underbar * (Fintype.card 𝒥 : ℝ) ≤ R_underbar := by
      have := mul_le_mul_of_nonpos_left hcard hlo
      simpa using this
    have h2 : R_bar ≤ R_bar * (Fintype.card 𝒥 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hcard hhi
      simpa using this
    exact ⟨h1.trans (hR j₀).1, (hR j₀).2.trans h2⟩
  · have hzero : scenarioRevenue R U x ξ = 0 := by
      rw [scenarioRevenue_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : j ∉ offerSet x := fun hm ↦ hx ⟨j, hm⟩
      rw [choiceIndicator_eq_zero_of_notMem hj, mul_zero]
    rw [hzero]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg hlo (Nat.cast_nonneg _),
      mul_nonneg hhi (Nat.cast_nonneg _)⟩

/-- On a finite measure space, measurable bounded rewards and measurable utilities imply Bochner
integrability of `scenarioRevenue R U x`. -/
theorem integrable_scenarioRevenue [MeasurableSpace Ξ] {ℙ : Measure Ξ} [IsFiniteMeasure ℙ]
    {R U : 𝒥 → Ξ → ℝ} (hR_meas : ∀ j : 𝒥, Measurable (R j))
    (hU_meas : ∀ j : 𝒥, Measurable (U j)) {R_underbar R_bar : ℝ}
    (hR_bdd : ∀ (j : 𝒥) (ξ : Ξ), R_underbar ≤ R j ξ ∧ R j ξ ≤ R_bar) (x : 𝒥 → ℝ) :
    Integrable (scenarioRevenue R U x) ℙ := by
  refine Integrable.of_bound (measurable_scenarioRevenue hR_meas hU_meas x).aestronglyMeasurable
    (max |R_underbar| |R_bar|) (ae_of_all ℙ fun ξ ↦ ?_)
  by_cases hx : (offerSet x).Nonempty
  · obtain ⟨j₀, _, hj₀, _⟩ := exists_chosenOption_eq_some (u := fun k ↦ U k ξ) hx
    rw [scenarioRevenue_eq_of_chosenOption hj₀, Real.norm_eq_abs]
    have hb := hR_bdd j₀ ξ
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le R_underbar, le_max_left |R_underbar| |R_bar|]
    · linarith [le_abs_self R_bar, le_max_right |R_underbar| |R_bar|]
  · have hzero : scenarioRevenue R U x ξ = 0 := by
      rw [scenarioRevenue_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : j ∉ offerSet x := fun hm ↦ hx ⟨j, hm⟩
      rw [choiceIndicator_eq_zero_of_notMem hj, mul_zero]
    rw [hzero, norm_zero]
    exact le_trans (abs_nonneg _) (le_max_left _ _)

/-- Expected reward objective `𝔼_{ξ ~ ℙ}[Q(x, ξ)]` for `[DPP]`. -/
noncomputable def dppObjective [MeasurableSpace Ξ] (ℙ : Measure Ξ) (R U : 𝒥 → Ξ → ℝ)
    (x : 𝒥 → ℝ) : ℝ :=
  ∫ ξ, scenarioRevenue R U x ξ ∂ℙ

lemma dppObjective_def [MeasurableSpace Ξ] (ℙ : Measure Ξ) (R U : 𝒥 → Ξ → ℝ) :
    dppObjective ℙ R U = fun x ↦ ∫ ξ, scenarioRevenue R U x ξ ∂ℙ := by
  ext x
  simp only [dppObjective]

@[simp, grind =]
lemma dppObjective_apply [MeasurableSpace Ξ] (ℙ : Measure Ξ) (R U : 𝒥 → Ξ → ℝ) (x : 𝒥 → ℝ) :
    dppObjective ℙ R U x = ∫ ξ, scenarioRevenue R U x ξ ∂ℙ := by
  simp only [dppObjective]

/-- Optimal value `v* = sup_{x ∈ Ω} 𝔼_{ξ ~ ℙ}[Q(x, ξ)]` of `[DPP]`. -/
noncomputable def dppOptVal [MeasurableSpace Ξ] (Ω : Set (𝒥 → ℝ)) (ℙ : Measure Ξ)
    (R U : 𝒥 → Ξ → ℝ) : ℝ :=
  sSup (dppObjective ℙ R U '' Ω)

lemma dppOptVal_def [MeasurableSpace Ξ] (Ω : Set (𝒥 → ℝ)) (ℙ : Measure Ξ) (R U : 𝒥 → Ξ → ℝ) :
    dppOptVal Ω ℙ R U = sSup (dppObjective ℙ R U '' Ω) := by
  simp only [dppOptVal]

/-- Any nonempty binary decision space `Ω` attains `dppOptVal Ω ℙ R U`. -/
theorem exists_dppOptVal_attained [MeasurableSpace Ξ] {Ω : Set (𝒥 → ℝ)} (ℙ : Measure Ξ)
    (R U : 𝒥 → Ξ → ℝ) (hΩ_ne : Ω.Nonempty)
    (hΩ_bin : ∀ x ∈ Ω, Optimization.IsBinaryVec x) :
    ∃ x ∈ Ω, dppObjective ℙ R U x = dppOptVal Ω ℙ R U := by
  have hΩ_fin : Ω.Finite := finite_isBinaryVec.subset hΩ_bin
  have himg_fin : (dppObjective ℙ R U '' Ω).Finite := hΩ_fin.image (dppObjective ℙ R U)
  have himg_ne : (dppObjective ℙ R U '' Ω).Nonempty := hΩ_ne.image (dppObjective ℙ R U)
  have hmem : dppOptVal Ω ℙ R U ∈ dppObjective ℙ R U '' Ω :=
    Set.Nonempty.csSup_mem himg_ne himg_fin
  rcases hmem with ⟨x, hxΩ, hxeq⟩
  exact ⟨x, hxΩ, hxeq⟩

/-- Almost-sure uniqueness invariance: if utilities are `ℙ`-a.s. injective on `offerSet x`, then
`dppObjective ℙ R U x` agrees with the tie-breaking-free unique-maximizer integral. -/
theorem dppObjective_eq_integral_unique [MeasurableSpace Ξ] {ℙ : Measure Ξ} {R U : 𝒥 → Ξ → ℝ}
    {x : 𝒥 → ℝ} (hInj : ∀ᵐ ξ ∂ℙ, ((offerSet x : Finset 𝒥) : Set 𝒥).InjOn (fun j ↦ U j ξ)) :
    dppObjective ℙ R U x =
      ∫ ξ, ∑ j : 𝒥, R j ξ *
        @ite ℝ (IsUniqueUtilityMaximizer (fun k ↦ U k ξ) (offerSet x) j)
          (Classical.propDecidable _) 1 0 ∂ℙ := by
  rw [dppObjective_apply]
  refine integral_congr_ae (hInj.mono fun ξ hξ ↦ ?_)
  exact scenarioRevenue_eq_sum_unique_of_injOn R hξ

end DPPObjective

end Papers.arxiv_2409_12436
