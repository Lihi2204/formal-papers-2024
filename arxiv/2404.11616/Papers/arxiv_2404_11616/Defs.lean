module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdul Awal Hadi Ahmed, Bipan Hazarika, "On
   Abstract Nonlinear Integro-Dynamic Equations in Time Scale", arXiv:2404.11616 (v1),
   https://arxiv.org/abs/2404.11616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TimeScales.Gronwall
public import PaperLib.Analysis.Semigroups.Spectral

import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Definitions for Abstract Nonlinear Integro-Dynamic Equations on Time Scales

Core definitions, structures, and hypothesis predicates for `arXiv:2404.11616v1` (*"On Abstract
Nonlinear Integro-Dynamic Equations in Time Scale"* by Abdul Awal Hadi Ahmed and Bipan Hazarika):

1. **Compact and completely continuous maps** (`IsCompactMap`, `IsCompletelyContinuous`).
2. **Semigroup, symmetric, and translation-invariant time scales** (`IsSemigroupTimeScale`,
   `IsSymmetricTimeScale`, `translationPeriods`, `IsTranslationInvariant`, `tsIio`, `tsIci`).
3. **$C_0$-semigroups on time scales** (`TimeScaleSemigroup`, `IsUniformlyContinuous`,
   `IsContraction`, `HasExpStability`, `IsExponentiallyStable`, `ofStronglyContinuousSemigroup`,
   `expShiftRealSemigroup`).
4. **Multivariate `rd`-continuity and mild solutions** (`IsRdContinuous2`, `IsRdContinuous2Y`,
   `IsRdContinuous3`, `IsRdContinuous2_3`, `IsLinearMildSolution`, `IsMildSolutionOnInterval`,
   `IsMildSolution`, `IsImproperMildSolution`).
5. **Almost automorphic, asymptotically almost automorphic, and bi-almost automorphic spaces**
   (`IsAlmostAutomorphic`, `IsAlmostAutomorphic2Y`, `IsAlmostAutomorphic3`, `IsCrdZero`,
   `IsCrdZero3`, `IsAsymptoticallyAlmostAutomorphic`, `IsAsymptoticallyAlmostAutomorphic3`,
   `IsBiAlmostAutomorphic`, `IsBiAlmostAutomorphic3`, `IsCrdZero2`, `IsCrdZero2_3`,
   `IsBiAsymptoticallyAlmostAutomorphic`, `IsBiAsymptoticallyAlmostAutomorphic3`).
6. **Standing hypotheses `(H1)-(H4)` and `(H1')-(H4')`** (`HasH1`, `HasH2`, `HasH4`, `HasH1'`,
   `HasH2'`, `HasH4'`, `IsF0BoundedOn`, `supF0On`).

## Source correspondence

* `main.tex` (`\label{defn-2.6}` through `H4'`, lines 134–495).
-/

public section

namespace Papers.arxiv_2404_11616

open Filter MeasureTheory Set Metric TauCeti.Semigroups TimeScale
open scoped Topology

/-! ### 1. Compact and Completely Continuous Operators -/

section CompactMaps

/-- A map between a pseudo-metric space and a topological space is compact if bounded sets map
to relatively compact sets (`main.tex`, `defn-2.6`). -/
def IsCompactMap {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (T : X → Y) : Prop :=
  ∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (T '' s))

/-- Definitional expansion of `IsCompactMap`. -/
theorem isCompactMap_def {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (T : X → Y) :
    IsCompactMap T =
      (∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (T '' s))) := by
  rw [IsCompactMap]

/-- Characterization of `IsCompactMap`. -/
@[simp]
theorem isCompactMap_iff {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {T : X → Y} :
    IsCompactMap T ↔ ∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (T '' s)) := by
  rw [isCompactMap_def]

/-- An operator is completely continuous if it is continuous and maps bounded sets to relatively
compact sets (`main.tex`, line 187). -/
def IsCompletelyContinuous {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (T : X → Y) : Prop :=
  Continuous T ∧ IsCompactMap T

/-- Definitional expansion of `IsCompletelyContinuous`. -/
theorem isCompletelyContinuous_def {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    (T : X → Y) :
    IsCompletelyContinuous T = (Continuous T ∧ IsCompactMap T) := by
  rw [IsCompletelyContinuous]

/-- Characterization of `IsCompletelyContinuous`. -/
@[simp]
theorem isCompletelyContinuous_iff {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace Y]
    {T : X → Y} :
    IsCompletelyContinuous T ↔ Continuous T ∧ IsCompactMap T := by
  rw [isCompletelyContinuous_def]

end CompactMaps

/-! ### 2. Semigroup, Symmetric, and Translation-Invariant Time Scales -/

section TimeScaleStructure

/-- Half-infinite interval `(-∞, s) ∩ 𝕋`. -/
def tsIio (𝕋 : TimeScale) (s : ℝ) : Set ℝ := Set.Iio s ∩ 𝕋

/-- Definitional expansion of `tsIio`. -/
theorem tsIio_def (𝕋 : TimeScale) (s : ℝ) : tsIio 𝕋 s = Set.Iio s ∩ 𝕋 := by
  rw [tsIio]

/-- Membership characterization for `tsIio`. -/
@[simp]
theorem mem_tsIio {𝕋 : TimeScale} {s t : ℝ} : t ∈ tsIio 𝕋 s ↔ t < s ∧ t ∈ 𝕋 := by
  rw [tsIio_def]
  rfl

/-- Borel measurability of `tsIio 𝕋 s`. -/
theorem measurableSet_tsIio (𝕋 : TimeScale) (s : ℝ) : MeasurableSet (tsIio 𝕋 s) := by
  rw [tsIio_def]
  exact _root_.measurableSet_Iio.inter 𝕋.measurableSet

/-- Half-infinite interval `[a, ∞) ∩ 𝕋`. -/
def tsIci (𝕋 : TimeScale) (a : ℝ) : Set ℝ := Set.Ici a ∩ 𝕋

/-- Definitional expansion of `tsIci`. -/
theorem tsIci_def (𝕋 : TimeScale) (a : ℝ) : tsIci 𝕋 a = Set.Ici a ∩ 𝕋 := by
  rw [tsIci]

/-- Membership characterization for `tsIci`. -/
@[simp]
theorem mem_tsIci {𝕋 : TimeScale} {a t : ℝ} : t ∈ tsIci 𝕋 a ↔ a ≤ t ∧ t ∈ 𝕋 := by
  rw [tsIci_def]
  rfl

/-- Nonemptiness of `𝕋.Icc s₀ S` from `s₀ ∈ 𝕋` and `s₀ ≤ S`. -/
theorem nonempty_Icc_of_le {𝕋 : TimeScale} {s₀ S : ℝ} (hs₀ : s₀ ∈ 𝕋) (hs₀S : s₀ ≤ S) :
    (𝕋.Icc s₀ S).Nonempty :=
  ⟨s₀, mem_Icc.mpr ⟨le_rfl, hs₀S, hs₀⟩⟩

/-- A time scale `𝕋` has the semigroup property if `a - b ∈ 𝕋` for all `a, b ∈ 𝕋` with `b < a`
(`main.tex`, line 213). -/
def IsSemigroupTimeScale (𝕋 : TimeScale) : Prop :=
  ∀ ⦃a b : ℝ⦄, a ∈ 𝕋 → b ∈ 𝕋 → b < a → a - b ∈ 𝕋

/-- Definitional expansion of `IsSemigroupTimeScale`. -/
theorem isSemigroupTimeScale_def (𝕋 : TimeScale) :
    IsSemigroupTimeScale 𝕋 = (∀ ⦃a b : ℝ⦄, a ∈ 𝕋 → b ∈ 𝕋 → b < a → a - b ∈ 𝕋) := by
  rw [IsSemigroupTimeScale]

/-- Characterization of `IsSemigroupTimeScale`. -/
@[simp]
theorem isSemigroupTimeScale_iff {𝕋 : TimeScale} :
    IsSemigroupTimeScale 𝕋 ↔ ∀ ⦃a b : ℝ⦄, a ∈ 𝕋 → b ∈ 𝕋 → b < a → a - b ∈ 𝕋 := by
  rw [isSemigroupTimeScale_def]

/-- A time scale `𝕋` is symmetric if `-t ∈ 𝕋` for all `t ∈ 𝕋`. -/
def IsSymmetricTimeScale (𝕋 : TimeScale) : Prop :=
  ∀ ⦃t : ℝ⦄, t ∈ 𝕋 → -t ∈ 𝕋

/-- Definitional expansion of `IsSymmetricTimeScale`. -/
theorem isSymmetricTimeScale_def (𝕋 : TimeScale) :
    IsSymmetricTimeScale 𝕋 = (∀ ⦃t : ℝ⦄, t ∈ 𝕋 → -t ∈ 𝕋) := by
  rw [IsSymmetricTimeScale]

/-- Characterization of `IsSymmetricTimeScale`. -/
@[simp]
theorem isSymmetricTimeScale_iff {𝕋 : TimeScale} :
    IsSymmetricTimeScale 𝕋 ↔ ∀ ⦃t : ℝ⦄, t ∈ 𝕋 → -t ∈ 𝕋 := by
  rw [isSymmetricTimeScale_def]

/-- The set of translation periods `Π = {τ ∈ ℝ | ∀ s ∈ 𝕋, s + τ ∈ 𝕋 ∧ s - τ ∈ 𝕋}`
(`main.tex`, line 246). -/
def translationPeriods (𝕋 : TimeScale) : Set ℝ :=
  {τ : ℝ | ∀ s ∈ 𝕋, s + τ ∈ 𝕋 ∧ s - τ ∈ 𝕋}

/-- Definitional expansion of `translationPeriods`. -/
theorem translationPeriods_def (𝕋 : TimeScale) :
    translationPeriods 𝕋 = {τ : ℝ | ∀ s ∈ 𝕋, s + τ ∈ 𝕋 ∧ s - τ ∈ 𝕋} := by
  rw [translationPeriods]

/-- Membership characterization for `translationPeriods`. -/
@[simp]
theorem mem_translationPeriods {𝕋 : TimeScale} {τ : ℝ} :
    τ ∈ translationPeriods 𝕋 ↔ ∀ s ∈ 𝕋, s + τ ∈ 𝕋 ∧ s - τ ∈ 𝕋 := by
  rw [translationPeriods_def]
  rfl

/-- Zero is always a translation period of any time scale. -/
theorem zero_mem_translationPeriods (𝕋 : TimeScale) : (0 : ℝ) ∈ translationPeriods 𝕋 := by
  intro s hs
  simp [hs]

/-- Translation periods are closed under negation. -/
theorem neg_mem_translationPeriods {𝕋 : TimeScale} {τ : ℝ} (hτ : τ ∈ translationPeriods 𝕋) :
    -τ ∈ translationPeriods 𝕋 := by
  intro s hs
  simpa [sub_eq_add_neg, add_comm] using (hτ s hs).symm

/-- Translation periods are closed under addition. -/
theorem add_mem_translationPeriods {𝕋 : TimeScale} {τ₁ τ₂ : ℝ}
    (h₁ : τ₁ ∈ translationPeriods 𝕋) (h₂ : τ₂ ∈ translationPeriods 𝕋) :
    τ₁ + τ₂ ∈ translationPeriods 𝕋 := by
  intro s hs
  refine ⟨?_, ?_⟩
  · have hs1 : s + τ₁ ∈ 𝕋 := (h₁ s hs).1
    simpa [add_assoc] using (h₂ (s + τ₁) hs1).1
  · have hs1 : s - τ₁ ∈ 𝕋 := (h₁ s hs).2
    simpa [sub_add_eq_sub_sub] using (h₂ (s - τ₁) hs1).2

/-- Translation periods are closed under subtraction. -/
theorem sub_mem_translationPeriods {𝕋 : TimeScale} {τ₁ τ₂ : ℝ}
    (h₁ : τ₁ ∈ translationPeriods 𝕋) (h₂ : τ₂ ∈ translationPeriods 𝕋) :
    τ₁ - τ₂ ∈ translationPeriods 𝕋 := by
  rw [sub_eq_add_neg]
  exact add_mem_translationPeriods h₁ (neg_mem_translationPeriods h₂)

/-- Translation periods are closed under natural-number scalar multiplication. -/
theorem nsmul_mem_translationPeriods {𝕋 : TimeScale} {τ : ℝ}
    (hτ : τ ∈ translationPeriods 𝕋) (n : ℕ) :
    (n : ℝ) * τ ∈ translationPeriods 𝕋 := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul]
    exact add_mem_translationPeriods ih hτ

/-- Translation periods are closed under integer scalar multiplication. -/
theorem zsmul_mem_translationPeriods {𝕋 : TimeScale} {τ : ℝ}
    (hτ : τ ∈ translationPeriods 𝕋) (n : ℤ) :
    (n : ℝ) * τ ∈ translationPeriods 𝕋 := by
  cases n with
  | ofNat k => simpa using nsmul_mem_translationPeriods hτ k
  | negSucc k =>
    simp only [Int.cast_negSucc, neg_mul]
    exact neg_mem_translationPeriods (nsmul_mem_translationPeriods hτ (k + 1))

/-- A time scale `𝕋` is invariant under translations when `Π ≠ {0}` (`main.tex`, line 245). -/
def IsTranslationInvariant (𝕋 : TimeScale) : Prop :=
  ∃ τ ∈ translationPeriods 𝕋, τ ≠ 0

/-- Definitional expansion of `IsTranslationInvariant`. -/
theorem isTranslationInvariant_def (𝕋 : TimeScale) :
    IsTranslationInvariant 𝕋 = (∃ τ ∈ translationPeriods 𝕋, τ ≠ 0) := by
  rw [IsTranslationInvariant]

/-- Characterization of `IsTranslationInvariant`. -/
@[simp]
theorem isTranslationInvariant_iff {𝕋 : TimeScale} :
    IsTranslationInvariant 𝕋 ↔ ∃ τ ∈ translationPeriods 𝕋, τ ≠ 0 := by
  rw [isTranslationInvariant_def]

/-- A symmetric semigroup time scale containing `0` is closed under subtraction everywhere. -/
theorem sub_mem_of_symmetric_semigroup {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋)
    (hsym : IsSymmetricTimeScale 𝕋) (hsemi : IsSemigroupTimeScale 𝕋)
    {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) : a - b ∈ 𝕋 := by
  rcases lt_trichotomy b a with hlt | rfl | hgt
  · exact hsemi ha hb hlt
  · simpa using h0
  · have hba : b - a ∈ 𝕋 := hsemi hb ha hgt
    simpa [neg_sub] using hsym hba

/-- A symmetric semigroup time scale containing `0` is closed under addition everywhere. -/
theorem add_mem_of_symmetric_semigroup {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋)
    (hsym : IsSymmetricTimeScale 𝕋) (hsemi : IsSemigroupTimeScale 𝕋)
    {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) : a + b ∈ 𝕋 := by
  have hnb : -b ∈ 𝕋 := hsym hb
  simpa [sub_neg_eq_add] using sub_mem_of_symmetric_semigroup h0 hsym hsemi ha hnb

/-- For a symmetric semigroup time scale containing `0`, every element of `𝕋` is a translation
period, and in fact `translationPeriods 𝕋 = 𝕋`. -/
theorem translationPeriods_eq_of_symmetric_semigroup {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋)
    (hsym : IsSymmetricTimeScale 𝕋) (hsemi : IsSemigroupTimeScale 𝕋) :
    translationPeriods 𝕋 = (𝕋 : Set ℝ) := by
  ext τ
  refine ⟨fun hτ ↦ by simpa using (hτ 0 h0).1, fun hτ s hs ↦ ?_⟩
  exact ⟨add_mem_of_symmetric_semigroup h0 hsym hsemi hs hτ,
    sub_mem_of_symmetric_semigroup h0 hsym hsemi hs hτ⟩

/-- Every translation-invariant time scale admits arbitrarily large positive translation periods. -/
theorem exists_pos_translationPeriod_gt {𝕋 : TimeScale} (h𝕋 : IsTranslationInvariant 𝕋)
    (B : ℝ) : ∃ τ ∈ translationPeriods 𝕋, B < τ := by
  obtain ⟨τ₀, hτ₀, hne⟩ := h𝕋
  have hpos : ∃ τ₁ ∈ translationPeriods 𝕋, 0 < τ₁ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨-τ₀, neg_mem_translationPeriods hτ₀, neg_pos.mpr hlt⟩
    · exact ⟨τ₀, hτ₀, hgt⟩
  obtain ⟨τ₁, hτ₁, hτ₁_pos⟩ := hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (B / τ₁)
  refine ⟨(n : ℝ) * τ₁, nsmul_mem_translationPeriods hτ₁ n, ?_⟩
  exact (div_lt_iff₀ hτ₁_pos).mp hn

end TimeScaleStructure

/-! ### 3. $C_0$-Semigroups on Time Scales -/

section Semigroups

/-- A strongly continuous ($C_0$-)semigroup of bounded linear operators on a semigroup time scale
`𝕋` containing `0` (`main.tex`, `def-2.9`, lines 219–225). -/
structure TimeScaleSemigroup (𝕋 : TimeScale) (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- The underlying operator family `s ↦ T(s) ∈ L(Y)`. -/
  toFun : ℝ → Y →L[ℝ] Y
  /-- `0 ∈ 𝕋`. -/
  zero_mem' : (0 : ℝ) ∈ 𝕋
  /-- `𝕋` satisfies the semigroup time-scale property. -/
  isSemigroup' : IsSemigroupTimeScale 𝕋
  /-- Identity at `0`: `T(0) = id`. -/
  map_zero' : toFun 0 = ContinuousLinearMap.id ℝ Y
  /-- Semigroup composition law `T(s + t) = T(s) ∘ T(t)` on `𝕋 ∩ [0, ∞)`. -/
  map_add' : ∀ ⦃s t : ℝ⦄, s ∈ 𝕋 → 0 ≤ s → t ∈ 𝕋 → 0 ≤ t → s + t ∈ 𝕋 →
    toFun (s + t) = (toFun s).comp (toFun t)
  /-- Strong continuity at `0` from the right within `𝕋 ∩ [0, ∞)`. -/
  continuousAt_zero' : ∀ y : Y,
    ContinuousWithinAt (fun s ↦ toFun s y) ((𝕋 : Set ℝ) ∩ Set.Ici 0) 0

namespace TimeScaleSemigroup

section

variable {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

instance instFunLike : FunLike (TimeScaleSemigroup 𝕋 Y) ℝ (Y →L[ℝ] Y) where
  coe := toFun
  coe_injective := by
    rintro ⟨⟩ ⟨⟩ h
    congr

@[ext]
theorem ext {S T : TimeScaleSemigroup 𝕋 Y} (h : ∀ s, S s = T s) : S = T :=
  DFunLike.ext _ _ h

/-- `0 ∈ 𝕋` for any `TimeScaleSemigroup 𝕋 Y`. -/
theorem zero_mem (T : TimeScaleSemigroup 𝕋 Y) : (0 : ℝ) ∈ 𝕋 :=
  T.zero_mem'

/-- `𝕋` has the semigroup property for any `TimeScaleSemigroup 𝕋 Y`. -/
theorem isSemigroup (T : TimeScaleSemigroup 𝕋 Y) : IsSemigroupTimeScale 𝕋 :=
  T.isSemigroup'

/-- `T 0 = id`. -/
@[simp]
theorem map_zero (T : TimeScaleSemigroup 𝕋 Y) : T 0 = ContinuousLinearMap.id ℝ Y :=
  T.map_zero'

/-- Pointwise evaluation `T 0 y = y`. -/
theorem map_zero_apply (T : TimeScaleSemigroup 𝕋 Y) (y : Y) : T 0 y = y := by
  rw [T.map_zero]; rfl

/-- Semigroup law `T (s + t) = (T s).comp (T t)` for `s, t, s + t ∈ 𝕋 ∩ [0, ∞)`. -/
theorem map_add (T : TimeScaleSemigroup 𝕋 Y) {s t : ℝ}
    (hs : s ∈ 𝕋) (hs0 : 0 ≤ s) (ht : t ∈ 𝕋) (ht0 : 0 ≤ t) (hst : s + t ∈ 𝕋) :
    T (s + t) = (T s).comp (T t) :=
  T.map_add' hs hs0 ht ht0 hst

/-- Pointwise semigroup law `T (s + t) y = T s (T t y)`. -/
theorem map_add_apply (T : TimeScaleSemigroup 𝕋 Y) {s t : ℝ}
    (hs : s ∈ 𝕋) (hs0 : 0 ≤ s) (ht : t ∈ 𝕋) (ht0 : 0 ≤ t) (hst : s + t ∈ 𝕋) (y : Y) :
    T (s + t) y = T s (T t y) := by
  rw [T.map_add hs hs0 ht ht0 hst]; rfl

/-- Strong right-continuity at `0` within `𝕋 ∩ [0, ∞)`. -/
theorem continuousWithinAt_zero (T : TimeScaleSemigroup 𝕋 Y) (y : Y) :
    ContinuousWithinAt (fun s ↦ T s y) ((𝕋 : Set ℝ) ∩ Set.Ici 0) 0 :=
  T.continuousAt_zero' y

/-- Uniform continuity of a time-scale semigroup at `0` (`main.tex`, line 227). -/
def IsUniformlyContinuous (T : TimeScaleSemigroup 𝕋 Y) : Prop :=
  Tendsto (fun t ↦ T t) (nhdsWithin 0 ((𝕋 : Set ℝ) ∩ Set.Ici 0))
    (𝓝 (ContinuousLinearMap.id ℝ Y))

/-- Definitional expansion of `TimeScaleSemigroup.IsUniformlyContinuous`. -/
theorem isUniformlyContinuous_def (T : TimeScaleSemigroup 𝕋 Y) :
    T.IsUniformlyContinuous =
      Tendsto (fun t ↦ T t) (nhdsWithin 0 ((𝕋 : Set ℝ) ∩ Set.Ici 0))
        (𝓝 (ContinuousLinearMap.id ℝ Y)) := by rw [IsUniformlyContinuous]

/-- Contraction property `‖T s‖ ≤ 1` on `𝕋 ∩ [0, ∞)` (`main.tex`, line 227). -/
def IsContraction (T : TimeScaleSemigroup 𝕋 Y) : Prop :=
  ∀ ⦃s : ℝ⦄, s ∈ 𝕋 → 0 ≤ s → ‖T s‖ ≤ 1

/-- Definitional expansion of `TimeScaleSemigroup.IsContraction`. -/
theorem isContraction_def (T : TimeScaleSemigroup 𝕋 Y) :
    T.IsContraction = (∀ ⦃s : ℝ⦄, s ∈ 𝕋 → 0 ≤ s → ‖T s‖ ≤ 1) := by rw [IsContraction]

/-- Exponential stability with constants `(M, α)` (`1 ≤ M`, `0 < α`):
`‖T(s - s₀)‖ ≤ M e_{⊖α}(s, s₀)` for all `s₀ ≤ s` in `𝕋` (`main.tex`, lines 231, 349–351). -/
def HasExpStability (T : TimeScaleSemigroup 𝕋 Y) (M α : ℝ) : Prop :=
  1 ≤ M ∧ 0 < α ∧ ∀ ⦃s s₀ : ℝ⦄, s ∈ 𝕋 → s₀ ∈ 𝕋 → s₀ ≤ s →
    ‖T (s - s₀)‖ ≤ M * 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s s₀

/-- Definitional expansion of `TimeScaleSemigroup.HasExpStability`. -/
theorem hasExpStability_def (T : TimeScaleSemigroup 𝕋 Y) (M α : ℝ) :
    T.HasExpStability M α =
      (1 ≤ M ∧ 0 < α ∧ ∀ ⦃s s₀ : ℝ⦄, s ∈ 𝕋 → s₀ ∈ 𝕋 → s₀ ≤ s →
        ‖T (s - s₀)‖ ≤ M * 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s s₀) := by
  rw [HasExpStability]

/-- Characterization of `TimeScaleSemigroup.HasExpStability`. -/
@[simp]
theorem hasExpStability_iff {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ} :
    T.HasExpStability M α ↔
      1 ≤ M ∧ 0 < α ∧ ∀ ⦃s s₀ : ℝ⦄, s ∈ 𝕋 → s₀ ∈ 𝕋 → s₀ ≤ s →
        ‖T (s - s₀)‖ ≤ M * 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s s₀ := by
  rw [hasExpStability_def]

/-- Uniform bound `‖T (s - s₀)‖ ≤ M` for `s₀ ≤ s` in `𝕋` from `HasExpStability`. -/
theorem norm_sub_le_of_hasExpStability {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ}
    (hT : T.HasExpStability M α) {s s₀ : ℝ} (hs : s ∈ 𝕋) (hs₀ : s₀ ∈ 𝕋) (hss₀ : s₀ ≤ s) :
    ‖T (s - s₀)‖ ≤ M := by
  have hM : 0 ≤ M := by linarith [hT.1]
  have hexp := timeScaleExp_circleNeg_le_one (𝕋 := 𝕋) hT.2.1.le hs hs₀ hss₀
  exact (hT.2.2 hs hs₀ hss₀).trans (by nlinarith)

/-- Uniform bound `‖T h‖ ≤ M` for `h ∈ 𝕋 ∩ [0, ∞)` from `HasExpStability`. -/
theorem norm_le_of_hasExpStability {T : TimeScaleSemigroup 𝕋 Y} {M α : ℝ}
    (hT : T.HasExpStability M α) {h : ℝ} (hh : h ∈ 𝕋) (hh0 : 0 ≤ h) :
    ‖T h‖ ≤ M := by
  simpa using T.norm_sub_le_of_hasExpStability hT hh T.zero_mem hh0

/-- Existence of exponential stability constants (`main.tex`, line 231). -/
def IsExponentiallyStable (T : TimeScaleSemigroup 𝕋 Y) : Prop :=
  ∃ M α : ℝ, T.HasExpStability M α

/-- Definitional expansion of `TimeScaleSemigroup.IsExponentiallyStable`. -/
theorem isExponentiallyStable_def (T : TimeScaleSemigroup 𝕋 Y) :
    T.IsExponentiallyStable = (∃ M α : ℝ, T.HasExpStability M α) := by
  rw [IsExponentiallyStable]

/-- Lift any `TauCeti.Semigroups.StronglyContinuousSemigroup Y` on `ℝ≥0` to a
`TimeScaleSemigroup TimeScale.real Y` on `TimeScale.real`. -/
noncomputable def ofStronglyContinuousSemigroup
    (S : StronglyContinuousSemigroup Y) : TimeScaleSemigroup TimeScale.real Y where
  toFun := S.realOperator
  zero_mem' := TimeScale.mem_real 0
  isSemigroup' := fun _ _ _ _ _ ↦ TimeScale.mem_real _
  map_zero' := S.realOperator_zero
  map_add' := fun _ _ _ hs _ ht _ ↦ S.realOperator_add _ _ hs ht
  continuousAt_zero' := fun y ↦ (S.realOperator_continuousAt_zero y).continuousWithinAt

/-- Evaluation lemma for `ofStronglyContinuousSemigroup`. -/
@[simp]
theorem ofStronglyContinuousSemigroup_apply (S : StronglyContinuousSemigroup Y) (t : ℝ) :
    ofStronglyContinuousSemigroup S t = S.realOperator t := by
  rw [ofStronglyContinuousSemigroup]; rfl

end

/-- The exponentially decaying scalar-multiple semigroup `T(t) = e^{-α t} id` on
`TimeScale.real`, constructed from `TauCeti`'s `expShift` of `StronglyContinuousSemigroup.id`. -/
noncomputable def expShiftRealSemigroup (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (α : ℝ) : TimeScaleSemigroup TimeScale.real Y :=
  ofStronglyContinuousSemigroup ((StronglyContinuousSemigroup.id Y).expShift α)

/-- Evaluation lemma for `expShiftRealSemigroup` at `t ≥ 0`. -/
@[simp]
theorem expShiftRealSemigroup_apply_of_nonneg (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    expShiftRealSemigroup Y α t = Real.exp (-(α * t)) • ContinuousLinearMap.id ℝ Y := by
  have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
  rw [expShiftRealSemigroup, ofStronglyContinuousSemigroup_apply,
    StronglyContinuousSemigroup.expShift_realOperator_of_nonneg _ _ _ ht, ← ht_coe,
    StronglyContinuousSemigroup.realOperator_coe, StronglyContinuousSemigroup.id_apply]

/-- `expShiftRealSemigroup Y α` satisfies `HasExpStability 1 α` for any `α > 0`. -/
theorem expShiftRealSemigroup_hasExpStability (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {α : ℝ} (hα : 0 < α) :
    (expShiftRealSemigroup Y α).HasExpStability 1 α := by
  refine ⟨le_rfl, hα, fun s s₀ _ _ hss₀ ↦ ?_⟩
  have hsub : 0 ≤ s - s₀ := sub_nonneg.mpr hss₀
  rw [expShiftRealSemigroup_apply_of_nonneg Y α hsub, one_mul, norm_smul, Real.norm_of_nonneg
    (Real.exp_pos _).le]
  have hexp_eq :
      TimeScale.real.timeScaleExp (TimeScale.real.circleNeg (fun _ ↦ α)) s s₀ =
        Real.exp (-(α * (s - s₀))) := by
    have hcongr : TimeScale.real.circleNeg (fun _ ↦ α) = fun _ ↦ -α := by
      ext t
      simp [circleNeg_def]
    rw [hcongr, timeScaleExp_real_const (-α) s s₀, neg_mul]
  rw [hexp_eq]
  exact mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le

end TimeScaleSemigroup

end Semigroups

/-! ### 4. Multivariate `rd`-Continuity and Mild Solutions -/

section RdContinuityAndMild

/-- A function `f : ℝ → ℝ → Z` is `rd`-continuous in both time variables on `𝕋` if it is
`rd`-continuous in each variable separately and bounded on every compact time-scale rectangle
`𝕋.Icc a b ×ˢ 𝕋.Icc a b` (`main.tex`, lines 358, 456, 478). -/
def IsRdContinuous2 (𝕋 : TimeScale) {Z : Type*} [NormedAddCommGroup Z]
    (f : ℝ → ℝ → Z) : Prop :=
  (∀ s ∈ 𝕋, 𝕋.IsRdContinuous (fun t ↦ f s t)) ∧
  (∀ t ∈ 𝕋, 𝕋.IsRdContinuous (fun s ↦ f s t)) ∧
  (∀ ⦃a b : ℝ⦄, a ∈ 𝕋 → b ∈ 𝕋 →
    ∃ C : ℝ, ∀ s ∈ 𝕋.Icc a b, ∀ t ∈ 𝕋.Icc a b, ‖f s t‖ ≤ C)

/-- Definitional expansion of `IsRdContinuous2`. -/
theorem isRdContinuous2_def (𝕋 : TimeScale) {Z : Type*} [NormedAddCommGroup Z]
    (f : ℝ → ℝ → Z) :
    IsRdContinuous2 𝕋 f =
      ((∀ s ∈ 𝕋, 𝕋.IsRdContinuous (fun t ↦ f s t)) ∧
        (∀ t ∈ 𝕋, 𝕋.IsRdContinuous (fun s ↦ f s t)) ∧
        (∀ ⦃a b : ℝ⦄, a ∈ 𝕋 → b ∈ 𝕋 →
          ∃ C : ℝ, ∀ s ∈ 𝕋.Icc a b, ∀ t ∈ 𝕋.Icc a b, ‖f s t‖ ≤ C)) := by
  rw [IsRdContinuous2]

/-- Characterization of `IsRdContinuous2`. -/
@[simp]
theorem isRdContinuous2_iff {𝕋 : TimeScale} {Z : Type*} [NormedAddCommGroup Z]
    {f : ℝ → ℝ → Z} :
    IsRdContinuous2 𝕋 f ↔
      (∀ s ∈ 𝕋, 𝕋.IsRdContinuous (fun t ↦ f s t)) ∧
      (∀ t ∈ 𝕋, 𝕋.IsRdContinuous (fun s ↦ f s t)) ∧
      (∀ ⦃a b : ℝ⦄, a ∈ 𝕋 → b ∈ 𝕋 →
        ∃ C : ℝ, ∀ s ∈ 𝕋.Icc a b, ∀ t ∈ 𝕋.Icc a b, ‖f s t‖ ≤ C) := by rw [isRdContinuous2_def]

/-- Jointly continuous functions into a normed group satisfy `IsRdContinuous2`. -/
theorem continuous_isRdContinuous2 (𝕋 : TimeScale) {Z : Type*} [NormedAddCommGroup Z]
    {f : ℝ → ℝ → Z} (hf : Continuous (Function.uncurry f)) : IsRdContinuous2 𝕋 f := by
  refine ⟨fun s _ ↦ continuousOn_isRdContinuous
      ((hf.comp (continuous_const.prodMk continuous_id)).continuousOn),
    fun t _ ↦ continuousOn_isRdContinuous
      ((hf.comp (continuous_id.prodMk continuous_const)).continuousOn),
    fun a b _ _ ↦ ?_⟩
  have hcomp : IsCompact (𝕋.Icc a b ×ˢ 𝕋.Icc a b) :=
    (𝕋.isCompact_Icc a b).prod (𝕋.isCompact_Icc a b)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    (hf.continuousOn : ContinuousOn (Function.uncurry f) (𝕋.Icc a b ×ˢ 𝕋.Icc a b))
  exact ⟨C, fun s hs t ht ↦ hC (s, t) ⟨hs, ht⟩⟩

/-- `rd`-continuity for functions `𝕋 × X → Z` (`main.tex`, line 274). -/
def IsRdContinuous2Y (𝕋 : TimeScale) {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (f : ℝ → X → Z) : Prop :=
  (∀ s ∈ 𝕋, Continuous (f s)) ∧
  (∀ x : X, 𝕋.IsRdContinuous (fun s ↦ f s x))

/-- Definitional expansion of `IsRdContinuous2Y`. -/
theorem isRdContinuous2Y_def (𝕋 : TimeScale) {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] (f : ℝ → X → Z) :
    IsRdContinuous2Y 𝕋 f =
      ((∀ s ∈ 𝕋, Continuous (f s)) ∧ (∀ x : X, 𝕋.IsRdContinuous (fun s ↦ f s x))) := by
  rw [IsRdContinuous2Y]

/-- Characterization of `IsRdContinuous2Y`. -/
@[simp]
theorem isRdContinuous2Y_iff {𝕋 : TimeScale} {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : ℝ → X → Z} :
    IsRdContinuous2Y 𝕋 f ↔
      (∀ s ∈ 𝕋, Continuous (f s)) ∧ (∀ x : X, 𝕋.IsRdContinuous (fun s ↦ f s x)) := by
  rw [isRdContinuous2Y_def]

/-- `rd`-continuity for functions `𝕋 × X × Y → Z` (`main.tex`, lines 165–168). -/
def IsRdContinuous3 (𝕋 : TimeScale) {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : ℝ → X → Y → Z) : Prop :=
  (∀ s ∈ 𝕋, Continuous (fun p : X × Y ↦ f s p.1 p.2)) ∧
  (∀ (x : X) (y : Y), 𝕋.IsRdContinuous (fun s ↦ f s x y))

/-- Definitional expansion of `IsRdContinuous3`. -/
theorem isRdContinuous3_def (𝕋 : TimeScale) {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : ℝ → X → Y → Z) :
    IsRdContinuous3 𝕋 f =
      ((∀ s ∈ 𝕋, Continuous (fun p : X × Y ↦ f s p.1 p.2)) ∧
        (∀ (x : X) (y : Y), 𝕋.IsRdContinuous (fun s ↦ f s x y))) := by rw [IsRdContinuous3]

/-- Characterization of `IsRdContinuous3`. -/
@[simp]
theorem isRdContinuous3_iff {𝕋 : TimeScale} {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : ℝ → X → Y → Z} :
    IsRdContinuous3 𝕋 f ↔
      (∀ s ∈ 𝕋, Continuous (fun p : X × Y ↦ f s p.1 p.2)) ∧
      (∀ (x : X) (y : Y), 𝕋.IsRdContinuous (fun s ↦ f s x y)) := by rw [isRdContinuous3_def]

/-- `rd`-continuity for integral kernels `H : 𝕋 × 𝕋 × Y → Z` (`main.tex`, lines 358, 467). -/
def IsRdContinuous2_3 (𝕋 : TimeScale) {Y Z : Type*}
    [TopologicalSpace Y] [NormedAddCommGroup Z] (H : ℝ → ℝ → Y → Z) : Prop :=
  (∀ s ∈ 𝕋, ∀ t ∈ 𝕋, Continuous (H s t)) ∧
  (∀ y : Y, IsRdContinuous2 𝕋 (fun s t ↦ H s t y))

/-- Definitional expansion of `IsRdContinuous2_3`. -/
theorem isRdContinuous2_3_def (𝕋 : TimeScale) {Y Z : Type*}
    [TopologicalSpace Y] [NormedAddCommGroup Z] (H : ℝ → ℝ → Y → Z) :
    IsRdContinuous2_3 𝕋 H =
      ((∀ s ∈ 𝕋, ∀ t ∈ 𝕋, Continuous (H s t)) ∧
        (∀ y : Y, IsRdContinuous2 𝕋 (fun s t ↦ H s t y))) := by rw [IsRdContinuous2_3]

/-- Characterization of `IsRdContinuous2_3`. -/
@[simp]
theorem isRdContinuous2_3_iff {𝕋 : TimeScale} {Y Z : Type*}
    [TopologicalSpace Y] [NormedAddCommGroup Z] {H : ℝ → ℝ → Y → Z} :
    IsRdContinuous2_3 𝕋 H ↔
      (∀ s ∈ 𝕋, ∀ t ∈ 𝕋, Continuous (H s t)) ∧
      (∀ y : Y, IsRdContinuous2 𝕋 (fun s t ↦ H s t y)) := by rw [isRdContinuous2_3_def]

/-- Linear mild solution on `[s₀, S]_𝕋` (`main.tex`, `defn-2.4`, lines 233–235). -/
def IsLinearMildSolutionOnInterval {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : TimeScaleSemigroup 𝕋 Y) (f : ℝ → Y)
    {s₀ S : ℝ} (hne : (𝕋.Icc s₀ S).Nonempty) (y₀ : Y)
    (y : BoundedRdContinuous (𝕋.restrictIcc s₀ S hne) Y) : Prop :=
  ∀ s ∈ 𝕋.Icc s₀ S,
    (𝕋.restrictIcc s₀ S hne).extendZero y s =
      T (s - s₀) y₀ + ∫ t in 𝕋.Ico s₀ s, T (s - 𝕋.sigma t) (f t) ∂𝕋.deltaMeasure

/-- Definitional expansion of `IsLinearMildSolutionOnInterval`. -/
theorem isLinearMildSolutionOnInterval_def {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : TimeScaleSemigroup 𝕋 Y) (f : ℝ → Y)
    {s₀ S : ℝ} (hne : (𝕋.Icc s₀ S).Nonempty) (y₀ : Y)
    (y : BoundedRdContinuous (𝕋.restrictIcc s₀ S hne) Y) :
    IsLinearMildSolutionOnInterval T f hne y₀ y =
      (∀ s ∈ 𝕋.Icc s₀ S,
        (𝕋.restrictIcc s₀ S hne).extendZero y s =
          T (s - s₀) y₀ + ∫ t in 𝕋.Ico s₀ s, T (s - 𝕋.sigma t) (f t) ∂𝕋.deltaMeasure) := by
  rw [IsLinearMildSolutionOnInterval]

/-- Characterization of `IsLinearMildSolutionOnInterval`. -/
@[simp]
theorem isLinearMildSolutionOnInterval_iff {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : TimeScaleSemigroup 𝕋 Y} {f : ℝ → Y}
    {s₀ S : ℝ} {hne : (𝕋.Icc s₀ S).Nonempty} {y₀ : Y}
    {y : BoundedRdContinuous (𝕋.restrictIcc s₀ S hne) Y} :
    IsLinearMildSolutionOnInterval T f hne y₀ y ↔
      ∀ s ∈ 𝕋.Icc s₀ S,
        (𝕋.restrictIcc s₀ S hne).extendZero y s =
          T (s - s₀) y₀ + ∫ t in 𝕋.Ico s₀ s, T (s - 𝕋.sigma t) (f t) ∂𝕋.deltaMeasure := by
  rw [isLinearMildSolutionOnInterval_def]

/-- Mild solution of the nonlinear integro-dynamic IVP (3.1)–(3.2) on `[s₀, S]_𝕋`
(`main.tex`, `defn-2.15`, lines 237–241 and `thm-3.1`). -/
def IsMildSolutionOnInterval {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : TimeScaleSemigroup 𝕋 Y) (F : ℝ → Y → Y → Y) (H : ℝ → ℝ → Y → Y)
    {s₀ S : ℝ} (hne : (𝕋.Icc s₀ S).Nonempty) (y₀ : Y)
    (y : BoundedRdContinuous (𝕋.restrictIcc s₀ S hne) Y) : Prop :=
  ∀ s ∈ 𝕋.Icc s₀ S,
    (𝕋.restrictIcc s₀ S hne).extendZero y s =
      T (s - s₀) y₀ +
        ∫ t in 𝕋.Ico s₀ s,
          T (s - 𝕋.sigma t)
            (F t ((𝕋.restrictIcc s₀ S hne).extendZero y t)
              (∫ τ in 𝕋.Ico s₀ t,
                H t τ ((𝕋.restrictIcc s₀ S hne).extendZero y τ) ∂𝕋.deltaMeasure))
          ∂𝕋.deltaMeasure

/-- Definitional expansion of `IsMildSolutionOnInterval`. -/
theorem isMildSolutionOnInterval_def {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : TimeScaleSemigroup 𝕋 Y) (F : ℝ → Y → Y → Y) (H : ℝ → ℝ → Y → Y)
    {s₀ S : ℝ} (hne : (𝕋.Icc s₀ S).Nonempty) (y₀ : Y)
    (y : BoundedRdContinuous (𝕋.restrictIcc s₀ S hne) Y) :
    IsMildSolutionOnInterval T F H hne y₀ y =
      (∀ s ∈ 𝕋.Icc s₀ S,
        (𝕋.restrictIcc s₀ S hne).extendZero y s =
          T (s - s₀) y₀ +
            ∫ t in 𝕋.Ico s₀ s,
              T (s - 𝕋.sigma t)
                (F t ((𝕋.restrictIcc s₀ S hne).extendZero y t)
                  (∫ τ in 𝕋.Ico s₀ t,
                    H t τ ((𝕋.restrictIcc s₀ S hne).extendZero y τ) ∂𝕋.deltaMeasure))
              ∂𝕋.deltaMeasure) := by rw [IsMildSolutionOnInterval]

/-- Characterization of `IsMildSolutionOnInterval`. -/
@[simp]
theorem isMildSolutionOnInterval_iff {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : TimeScaleSemigroup 𝕋 Y} {F : ℝ → Y → Y → Y} {H : ℝ → ℝ → Y → Y}
    {s₀ S : ℝ} {hne : (𝕋.Icc s₀ S).Nonempty} {y₀ : Y}
    {y : BoundedRdContinuous (𝕋.restrictIcc s₀ S hne) Y} :
    IsMildSolutionOnInterval T F H hne y₀ y ↔
      ∀ s ∈ 𝕋.Icc s₀ S,
        (𝕋.restrictIcc s₀ S hne).extendZero y s =
          T (s - s₀) y₀ +
            ∫ t in 𝕋.Ico s₀ s,
              T (s - 𝕋.sigma t)
                (F t ((𝕋.restrictIcc s₀ S hne).extendZero y t)
                  (∫ τ in 𝕋.Ico s₀ t,
                    H t τ ((𝕋.restrictIcc s₀ S hne).extendZero y τ) ∂𝕋.deltaMeasure))
              ∂𝕋.deltaMeasure := by rw [isMildSolutionOnInterval_def]

/-- Global mild solution `y ∈ BC_rd(𝕋, Y)` of the integro-dynamic IVP (3.1)–(3.2) for `s ≥ s₀`
(`main.tex`, `defn-2.15`, line 238, and `lemma-3.2`). -/
def IsMildSolution {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : TimeScaleSemigroup 𝕋 Y) (F : ℝ → Y → Y → Y) (H : ℝ → ℝ → Y → Y)
    (s₀ : ℝ) (y₀ : Y) (y : BoundedRdContinuous 𝕋 Y) : Prop :=
  ∀ s ∈ 𝕋, s₀ ≤ s →
    𝕋.extendZero y s =
      T (s - s₀) y₀ +
        ∫ t in 𝕋.Ico s₀ s,
          T (s - 𝕋.sigma t)
            (F t (𝕋.extendZero y t)
              (∫ τ in 𝕋.Ico s₀ t, H t τ (𝕋.extendZero y τ) ∂𝕋.deltaMeasure))
          ∂𝕋.deltaMeasure

/-- Definitional expansion of `IsMildSolution`. -/
theorem isMildSolution_def {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : TimeScaleSemigroup 𝕋 Y) (F : ℝ → Y → Y → Y) (H : ℝ → ℝ → Y → Y)
    (s₀ : ℝ) (y₀ : Y) (y : BoundedRdContinuous 𝕋 Y) :
    IsMildSolution T F H s₀ y₀ y =
      (∀ s ∈ 𝕋, s₀ ≤ s →
        𝕋.extendZero y s =
          T (s - s₀) y₀ +
            ∫ t in 𝕋.Ico s₀ s,
              T (s - 𝕋.sigma t)
                (F t (𝕋.extendZero y t)
                  (∫ τ in 𝕋.Ico s₀ t, H t τ (𝕋.extendZero y τ) ∂𝕋.deltaMeasure))
              ∂𝕋.deltaMeasure) := by rw [IsMildSolution]

/-- Characterization of `IsMildSolution`. -/
@[simp]
theorem isMildSolution_iff {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : TimeScaleSemigroup 𝕋 Y} {F : ℝ → Y → Y → Y} {H : ℝ → ℝ → Y → Y}
    {s₀ : ℝ} {y₀ : Y} {y : BoundedRdContinuous 𝕋 Y} :
    IsMildSolution T F H s₀ y₀ y ↔
      ∀ s ∈ 𝕋, s₀ ≤ s →
        𝕋.extendZero y s =
          T (s - s₀) y₀ +
            ∫ t in 𝕋.Ico s₀ s,
              T (s - 𝕋.sigma t)
                (F t (𝕋.extendZero y t)
                  (∫ τ in 𝕋.Ico s₀ t, H t τ (𝕋.extendZero y τ) ∂𝕋.deltaMeasure))
              ∂𝕋.deltaMeasure := by rw [isMildSolution_def]

/-- Improper $\Delta$-integral equation `(3.8)` (`main.tex`, `lemma-3.2`, line 493). -/
def IsImproperMildSolution {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : TimeScaleSemigroup 𝕋 Y) (F : ℝ → Y → Y → Y) (H : ℝ → ℝ → Y → Y)
    (y : BoundedRdContinuous 𝕋 Y) : Prop :=
  ∀ s ∈ 𝕋,
    IntegrableOn
      (fun t ↦ T (s - 𝕋.sigma t)
        (F t (𝕋.extendZero y t)
          (∫ τ in tsIio 𝕋 t, H t τ (𝕋.extendZero y τ) ∂𝕋.deltaMeasure)))
      (tsIio 𝕋 s) 𝕋.deltaMeasure ∧
    𝕋.extendZero y s =
      ∫ t in tsIio 𝕋 s,
        T (s - 𝕋.sigma t)
          (F t (𝕋.extendZero y t)
            (∫ τ in tsIio 𝕋 t, H t τ (𝕋.extendZero y τ) ∂𝕋.deltaMeasure))
        ∂𝕋.deltaMeasure

/-- Definitional expansion of `IsImproperMildSolution`. -/
theorem isImproperMildSolution_def {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : TimeScaleSemigroup 𝕋 Y) (F : ℝ → Y → Y → Y) (H : ℝ → ℝ → Y → Y)
    (y : BoundedRdContinuous 𝕋 Y) :
    IsImproperMildSolution T F H y =
      (∀ s ∈ 𝕋,
        IntegrableOn
          (fun t ↦ T (s - 𝕋.sigma t)
            (F t (𝕋.extendZero y t)
              (∫ τ in tsIio 𝕋 t, H t τ (𝕋.extendZero y τ) ∂𝕋.deltaMeasure)))
          (tsIio 𝕋 s) 𝕋.deltaMeasure ∧
        𝕋.extendZero y s =
          ∫ t in tsIio 𝕋 s,
            T (s - 𝕋.sigma t)
              (F t (𝕋.extendZero y t)
                (∫ τ in tsIio 𝕋 t, H t τ (𝕋.extendZero y τ) ∂𝕋.deltaMeasure))
            ∂𝕋.deltaMeasure) := by rw [IsImproperMildSolution]

/-- Characterization of `IsImproperMildSolution`. -/
@[simp]
theorem isImproperMildSolution_iff {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : TimeScaleSemigroup 𝕋 Y} {F : ℝ → Y → Y → Y} {H : ℝ → ℝ → Y → Y}
    {y : BoundedRdContinuous 𝕋 Y} :
    IsImproperMildSolution T F H y ↔
      ∀ s ∈ 𝕋,
        IntegrableOn
          (fun t ↦ T (s - 𝕋.sigma t)
            (F t (𝕋.extendZero y t)
              (∫ τ in tsIio 𝕋 t, H t τ (𝕋.extendZero y τ) ∂𝕋.deltaMeasure)))
          (tsIio 𝕋 s) 𝕋.deltaMeasure ∧
        𝕋.extendZero y s =
          ∫ t in tsIio 𝕋 s,
            T (s - 𝕋.sigma t)
              (F t (𝕋.extendZero y t)
                (∫ τ in tsIio 𝕋 t, H t τ (𝕋.extendZero y τ) ∂𝕋.deltaMeasure))
            ∂𝕋.deltaMeasure := by rw [isImproperMildSolution_def]

end RdContinuityAndMild

/-! ### 5. Almost Automorphic, Asymptotically, and Bi-Almost Automorphic Spaces -/

section AlmostAutomorphic

/-- Almost automorphic function `f ∈ AA(𝕋, Y)` (`main.tex`, lines 261–265). -/
def IsAlmostAutomorphic (𝕋 : TimeScale) {Y : Type*} [TopologicalSpace Y]
    (f : ℝ → Y) : Prop :=
  𝕋.IsRdContinuous f ∧
  ∀ s : ℕ → ℝ, (∀ n, s n ∈ translationPeriods 𝕋) →
    ∃ (φ : ℕ → ℕ) (fbar : ℝ → Y), StrictMono φ ∧
      (∀ t ∈ 𝕋, Tendsto (fun n ↦ f (t + s (φ n))) atTop (𝓝 (fbar t))) ∧
      (∀ t ∈ 𝕋, Tendsto (fun n ↦ fbar (t - s (φ n))) atTop (𝓝 (f t)))

/-- Definitional expansion of `IsAlmostAutomorphic`. -/
theorem isAlmostAutomorphic_def (𝕋 : TimeScale) {Y : Type*} [TopologicalSpace Y]
    (f : ℝ → Y) :
    IsAlmostAutomorphic 𝕋 f =
      (𝕋.IsRdContinuous f ∧
        ∀ s : ℕ → ℝ, (∀ n, s n ∈ translationPeriods 𝕋) →
          ∃ (φ : ℕ → ℕ) (fbar : ℝ → Y), StrictMono φ ∧
            (∀ t ∈ 𝕋, Tendsto (fun n ↦ f (t + s (φ n))) atTop (𝓝 (fbar t))) ∧
            (∀ t ∈ 𝕋, Tendsto (fun n ↦ fbar (t - s (φ n))) atTop (𝓝 (f t)))) := by
  rw [IsAlmostAutomorphic]

/-- Characterization of `IsAlmostAutomorphic`. -/
@[simp]
theorem isAlmostAutomorphic_iff {𝕋 : TimeScale} {Y : Type*} [TopologicalSpace Y]
    {f : ℝ → Y} :
    IsAlmostAutomorphic 𝕋 f ↔
      𝕋.IsRdContinuous f ∧
      ∀ s : ℕ → ℝ, (∀ n, s n ∈ translationPeriods 𝕋) →
        ∃ (φ : ℕ → ℕ) (fbar : ℝ → Y), StrictMono φ ∧
          (∀ t ∈ 𝕋, Tendsto (fun n ↦ f (t + s (φ n))) atTop (𝓝 (fbar t))) ∧
          (∀ t ∈ 𝕋, Tendsto (fun n ↦ fbar (t - s (φ n))) atTop (𝓝 (f t))) := by
  rw [isAlmostAutomorphic_def]

/-- Parameter-dependent almost automorphic function `f ∈ AA(𝕋 × X, Z)`
(`main.tex`, `eq-2.1`–`eq-2.2`, lines 274–285). -/
def IsAlmostAutomorphic2Y (𝕋 : TimeScale) {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] (f : ℝ → X → Z) : Prop :=
  IsRdContinuous2Y 𝕋 f ∧
  ∀ s : ℕ → ℝ, (∀ n, s n ∈ translationPeriods 𝕋) →
    ∃ (φ : ℕ → ℕ) (fbar : ℝ → X → Z), StrictMono φ ∧
      (∀ t ∈ 𝕋, ∀ x : X, Tendsto (fun n ↦ f (t + s (φ n)) x) atTop (𝓝 (fbar t x))) ∧
      (∀ t ∈ 𝕋, ∀ x : X, Tendsto (fun n ↦ fbar (t - s (φ n)) x) atTop (𝓝 (f t x)))

/-- Definitional expansion of `IsAlmostAutomorphic2Y`. -/
theorem isAlmostAutomorphic2Y_def (𝕋 : TimeScale) {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] (f : ℝ → X → Z) :
    IsAlmostAutomorphic2Y 𝕋 f =
      (IsRdContinuous2Y 𝕋 f ∧
        ∀ s : ℕ → ℝ, (∀ n, s n ∈ translationPeriods 𝕋) →
          ∃ (φ : ℕ → ℕ) (fbar : ℝ → X → Z), StrictMono φ ∧
            (∀ t ∈ 𝕋, ∀ x : X, Tendsto (fun n ↦ f (t + s (φ n)) x) atTop (𝓝 (fbar t x))) ∧
            (∀ t ∈ 𝕋, ∀ x : X, Tendsto (fun n ↦ fbar (t - s (φ n)) x) atTop (𝓝 (f t x)))) := by
  rw [IsAlmostAutomorphic2Y]

/-- Characterization of `IsAlmostAutomorphic2Y`. -/
@[simp]
theorem isAlmostAutomorphic2Y_iff {𝕋 : TimeScale} {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : ℝ → X → Z} :
    IsAlmostAutomorphic2Y 𝕋 f ↔
      IsRdContinuous2Y 𝕋 f ∧
      ∀ s : ℕ → ℝ, (∀ n, s n ∈ translationPeriods 𝕋) →
        ∃ (φ : ℕ → ℕ) (fbar : ℝ → X → Z), StrictMono φ ∧
          (∀ t ∈ 𝕋, ∀ x : X, Tendsto (fun n ↦ f (t + s (φ n)) x) atTop (𝓝 (fbar t x))) ∧
          (∀ t ∈ 𝕋, ∀ x : X, Tendsto (fun n ↦ fbar (t - s (φ n)) x) atTop (𝓝 (f t x))) := by
  rw [isAlmostAutomorphic2Y_def]

/-- Parameter-dependent almost automorphic function `f ∈ AA(𝕋 × X × Y, Z)`
(`main.tex`, `eq-2.4`–`eq-2.5`, lines 287–300). -/
def IsAlmostAutomorphic3 (𝕋 : TimeScale) {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : ℝ → X → Y → Z) : Prop :=
  IsRdContinuous3 𝕋 f ∧
  ∀ s : ℕ → ℝ, (∀ n, s n ∈ translationPeriods 𝕋) →
    ∃ (φ : ℕ → ℕ) (ftilde : ℝ → X → Y → Z), StrictMono φ ∧
      (∀ t ∈ 𝕋, ∀ (x : X) (y : Y),
        Tendsto (fun n ↦ f (t + s (φ n)) x y) atTop (𝓝 (ftilde t x y))) ∧
      (∀ t ∈ 𝕋, ∀ (x : X) (y : Y),
        Tendsto (fun n ↦ ftilde (t - s (φ n)) x y) atTop (𝓝 (f t x y)))

/-- Definitional expansion of `IsAlmostAutomorphic3`. -/
theorem isAlmostAutomorphic3_def (𝕋 : TimeScale) {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : ℝ → X → Y → Z) :
    IsAlmostAutomorphic3 𝕋 f =
      (IsRdContinuous3 𝕋 f ∧
        ∀ s : ℕ → ℝ, (∀ n, s n ∈ translationPeriods 𝕋) →
          ∃ (φ : ℕ → ℕ) (ftilde : ℝ → X → Y → Z), StrictMono φ ∧
            (∀ t ∈ 𝕋, ∀ (x : X) (y : Y),
              Tendsto (fun n ↦ f (t + s (φ n)) x y) atTop (𝓝 (ftilde t x y))) ∧
            (∀ t ∈ 𝕋, ∀ (x : X) (y : Y),
              Tendsto (fun n ↦ ftilde (t - s (φ n)) x y) atTop (𝓝 (f t x y)))) := by
  rw [IsAlmostAutomorphic3]

/-- Characterization of `IsAlmostAutomorphic3`. -/
@[simp]
theorem isAlmostAutomorphic3_iff {𝕋 : TimeScale} {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : ℝ → X → Y → Z} :
    IsAlmostAutomorphic3 𝕋 f ↔
      IsRdContinuous3 𝕋 f ∧
      ∀ s : ℕ → ℝ, (∀ n, s n ∈ translationPeriods 𝕋) →
        ∃ (φ : ℕ → ℕ) (ftilde : ℝ → X → Y → Z), StrictMono φ ∧
          (∀ t ∈ 𝕋, ∀ (x : X) (y : Y),
            Tendsto (fun n ↦ f (t + s (φ n)) x y) atTop (𝓝 (ftilde t x y))) ∧
          (∀ t ∈ 𝕋, ∀ (x : X) (y : Y),
            Tendsto (fun n ↦ ftilde (t - s (φ n)) x y) atTop (𝓝 (f t x y))) := by
  rw [isAlmostAutomorphic3_def]

/-- Vanishing `rd`-continuous functions `φ ∈ C_{rd_0}(𝕋^+, Y)`. -/
def IsCrdZero (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y] (φ : ℝ → Y) : Prop :=
  ∀ hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty,
    (𝕋.nonneg hne).IsRdContinuous φ ∧
    Tendsto (fun s ↦ ‖φ s‖) (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) (𝓝 0)

/-- Definitional expansion of `IsCrdZero`. -/
theorem isCrdZero_def (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y] (φ : ℝ → Y) :
    IsCrdZero 𝕋 φ =
      (∀ hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty,
        (𝕋.nonneg hne).IsRdContinuous φ ∧
        Tendsto (fun s ↦ ‖φ s‖) (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) (𝓝 0)) := by
  rw [IsCrdZero]

/-- Characterization of `IsCrdZero`. -/
@[simp]
theorem isCrdZero_iff {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y] {φ : ℝ → Y} :
    IsCrdZero 𝕋 φ ↔
      ∀ hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty,
        (𝕋.nonneg hne).IsRdContinuous φ ∧
        Tendsto (fun s ↦ ‖φ s‖) (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) (𝓝 0) := by
  rw [isCrdZero_def]

/-- Vanishing `rd`-continuous parameter-dependent functions `φ ∈ C_{rd_0}(𝕋^+ × X × Y, Z)`
(`main.tex`, line 312). -/
def IsCrdZero3 (𝕋 : TimeScale) {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup Z]
    (φ : ℝ → X → Y → Z) : Prop :=
  ∀ hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty,
    IsRdContinuous3 (𝕋.nonneg hne) φ ∧
    ∀ (x : X) (y : Y),
      Tendsto (fun s ↦ ‖φ s x y‖) (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) (𝓝 0)

/-- Definitional expansion of `IsCrdZero3`. -/
theorem isCrdZero3_def (𝕋 : TimeScale) {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup Z]
    (φ : ℝ → X → Y → Z) :
    IsCrdZero3 𝕋 φ =
      (∀ hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty,
        IsRdContinuous3 (𝕋.nonneg hne) φ ∧
        ∀ (x : X) (y : Y),
          Tendsto (fun s ↦ ‖φ s x y‖) (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) (𝓝 0)) := by
  rw [IsCrdZero3]

/-- Characterization of `IsCrdZero3`. -/
@[simp]
theorem isCrdZero3_iff {𝕋 : TimeScale} {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup Z]
    {φ : ℝ → X → Y → Z} :
    IsCrdZero3 𝕋 φ ↔
      ∀ hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty,
        IsRdContinuous3 (𝕋.nonneg hne) φ ∧
        ∀ (x : X) (y : Y),
          Tendsto (fun s ↦ ‖φ s x y‖) (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) (𝓝 0) := by
  rw [isCrdZero3_def]

/-- Asymptotically almost automorphic function `f ∈ AAA(𝕋^+, Y)` (`main.tex`, lines 307–315). -/
def IsAsymptoticallyAlmostAutomorphic (𝕋 : TimeScale) {Y : Type*}
    [NormedAddCommGroup Y] (f : ℝ → Y) : Prop :=
  ∃ (g φ : ℝ → Y),
    IsAlmostAutomorphic 𝕋 g ∧ IsCrdZero 𝕋 φ ∧ ∀ s ∈ 𝕋, 0 ≤ s → f s = g s + φ s

/-- Definitional expansion of `IsAsymptoticallyAlmostAutomorphic`. -/
theorem isAsymptoticallyAlmostAutomorphic_def (𝕋 : TimeScale) {Y : Type*}
    [NormedAddCommGroup Y] (f : ℝ → Y) :
    IsAsymptoticallyAlmostAutomorphic 𝕋 f =
      (∃ (g φ : ℝ → Y),
        IsAlmostAutomorphic 𝕋 g ∧ IsCrdZero 𝕋 φ ∧ ∀ s ∈ 𝕋, 0 ≤ s → f s = g s + φ s) := by
  rw [IsAsymptoticallyAlmostAutomorphic]

/-- Characterization of `IsAsymptoticallyAlmostAutomorphic`. -/
@[simp]
theorem isAsymptoticallyAlmostAutomorphic_iff {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] {f : ℝ → Y} :
    IsAsymptoticallyAlmostAutomorphic 𝕋 f ↔
      ∃ (g φ : ℝ → Y),
        IsAlmostAutomorphic 𝕋 g ∧ IsCrdZero 𝕋 φ ∧ ∀ s ∈ 𝕋, 0 ≤ s → f s = g s + φ s := by
  rw [isAsymptoticallyAlmostAutomorphic_def]

/-- Parameter-dependent asymptotically almost automorphic function `f ∈ AAA(𝕋^+ × X × Y, Z)`
(`main.tex`, lines 307–311). -/
def IsAsymptoticallyAlmostAutomorphic3 (𝕋 : TimeScale) {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup Z]
    (f : ℝ → X → Y → Z) : Prop :=
  ∃ (g φ : ℝ → X → Y → Z),
    IsAlmostAutomorphic3 𝕋 g ∧ IsCrdZero3 𝕋 φ ∧
    ∀ s ∈ 𝕋, 0 ≤ s → ∀ (x : X) (y : Y), f s x y = g s x y + φ s x y

/-- Definitional expansion of `IsAsymptoticallyAlmostAutomorphic3`. -/
theorem isAsymptoticallyAlmostAutomorphic3_def (𝕋 : TimeScale) {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup Z]
    (f : ℝ → X → Y → Z) :
    IsAsymptoticallyAlmostAutomorphic3 𝕋 f =
      (∃ (g φ : ℝ → X → Y → Z),
        IsAlmostAutomorphic3 𝕋 g ∧ IsCrdZero3 𝕋 φ ∧
        ∀ s ∈ 𝕋, 0 ≤ s → ∀ (x : X) (y : Y), f s x y = g s x y + φ s x y) := by
  rw [IsAsymptoticallyAlmostAutomorphic3]

/-- Characterization of `IsAsymptoticallyAlmostAutomorphic3`. -/
@[simp]
theorem isAsymptoticallyAlmostAutomorphic3_iff {𝕋 : TimeScale} {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup Z]
    {f : ℝ → X → Y → Z} :
    IsAsymptoticallyAlmostAutomorphic3 𝕋 f ↔
      ∃ (g φ : ℝ → X → Y → Z),
        IsAlmostAutomorphic3 𝕋 g ∧ IsCrdZero3 𝕋 φ ∧
        ∀ s ∈ 𝕋, 0 ≤ s → ∀ (x : X) (y : Y), f s x y = g s x y + φ s x y := by
  rw [isAsymptoticallyAlmostAutomorphic3_def]

/-- Bi-almost automorphic function `H ∈ bAA(𝕋 × 𝕋, Y)` (`main.tex`, lines 456–463). -/
def IsBiAlmostAutomorphic (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    (H : ℝ → ℝ → Y) : Prop :=
  IsRdContinuous2 𝕋 H ∧
  ∀ s : ℕ → ℝ, (∀ n, s n ∈ translationPeriods 𝕋) →
    ∃ (φ : ℕ → ℕ) (Htilde : ℝ → ℝ → Y), StrictMono φ ∧
      (∀ u ∈ 𝕋, ∀ v ∈ 𝕋, Tendsto (fun n ↦ H (u + s (φ n)) (v + s (φ n))) atTop (𝓝 (Htilde u v))) ∧
      (∀ u ∈ 𝕋, ∀ v ∈ 𝕋, Tendsto (fun n ↦ Htilde (u - s (φ n)) (v - s (φ n))) atTop (𝓝 (H u v)))

/-- Definitional expansion of `IsBiAlmostAutomorphic`. -/
theorem isBiAlmostAutomorphic_def (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    (H : ℝ → ℝ → Y) :
    IsBiAlmostAutomorphic 𝕋 H =
      (IsRdContinuous2 𝕋 H ∧
        ∀ s : ℕ → ℝ, (∀ n, s n ∈ translationPeriods 𝕋) →
          ∃ (φ : ℕ → ℕ) (Htilde : ℝ → ℝ → Y), StrictMono φ ∧
            (∀ u ∈ 𝕋, ∀ v ∈ 𝕋,
              Tendsto (fun n ↦ H (u + s (φ n)) (v + s (φ n))) atTop (𝓝 (Htilde u v))) ∧
            (∀ u ∈ 𝕋, ∀ v ∈ 𝕋,
              Tendsto (fun n ↦ Htilde (u - s (φ n)) (v - s (φ n))) atTop (𝓝 (H u v)))) := by
  rw [IsBiAlmostAutomorphic]

/-- Characterization of `IsBiAlmostAutomorphic`. -/
@[simp]
theorem isBiAlmostAutomorphic_iff {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    {H : ℝ → ℝ → Y} :
    IsBiAlmostAutomorphic 𝕋 H ↔
      IsRdContinuous2 𝕋 H ∧
      ∀ s : ℕ → ℝ, (∀ n, s n ∈ translationPeriods 𝕋) →
        ∃ (φ : ℕ → ℕ) (Htilde : ℝ → ℝ → Y), StrictMono φ ∧
          (∀ u ∈ 𝕋, ∀ v ∈ 𝕋,
            Tendsto (fun n ↦ H (u + s (φ n)) (v + s (φ n))) atTop (𝓝 (Htilde u v))) ∧
          (∀ u ∈ 𝕋, ∀ v ∈ 𝕋,
            Tendsto (fun n ↦ Htilde (u - s (φ n)) (v - s (φ n))) atTop (𝓝 (H u v))) := by
  rw [isBiAlmostAutomorphic_def]

/-- Parameter-dependent bi-almost automorphic function `H ∈ bAA(𝕋 × 𝕋 × Y, Z)` uniformly in `Y`
(`main.tex`, lines 467–476). -/
def IsBiAlmostAutomorphic3 (𝕋 : TimeScale) {Y Z : Type*}
    [TopologicalSpace Y] [NormedAddCommGroup Z] (H : ℝ → ℝ → Y → Z) : Prop :=
  IsRdContinuous2_3 𝕋 H ∧
  ∀ s : ℕ → ℝ, (∀ n, s n ∈ translationPeriods 𝕋) →
    ∃ (φ : ℕ → ℕ) (Htilde : ℝ → ℝ → Y → Z), StrictMono φ ∧
      (∀ u ∈ 𝕋, ∀ v ∈ 𝕋,
        TendstoUniformly (fun n y ↦ H (u + s (φ n)) (v + s (φ n)) y) (Htilde u v) atTop) ∧
      (∀ u ∈ 𝕋, ∀ v ∈ 𝕋,
        TendstoUniformly (fun n y ↦ Htilde (u - s (φ n)) (v - s (φ n)) y) (H u v) atTop)

/-- Definitional expansion of `IsBiAlmostAutomorphic3`. -/
theorem isBiAlmostAutomorphic3_def (𝕋 : TimeScale) {Y Z : Type*}
    [TopologicalSpace Y] [NormedAddCommGroup Z] (H : ℝ → ℝ → Y → Z) :
    IsBiAlmostAutomorphic3 𝕋 H =
      (IsRdContinuous2_3 𝕋 H ∧
        ∀ s : ℕ → ℝ, (∀ n, s n ∈ translationPeriods 𝕋) →
          ∃ (φ : ℕ → ℕ) (Htilde : ℝ → ℝ → Y → Z), StrictMono φ ∧
            (∀ u ∈ 𝕋, ∀ v ∈ 𝕋,
              TendstoUniformly (fun n y ↦ H (u + s (φ n)) (v + s (φ n)) y) (Htilde u v) atTop) ∧
            (∀ u ∈ 𝕋, ∀ v ∈ 𝕋,
              TendstoUniformly (fun n y ↦ Htilde (u - s (φ n)) (v - s (φ n)) y)
                (H u v) atTop)) := by
  rw [IsBiAlmostAutomorphic3]

/-- Characterization of `IsBiAlmostAutomorphic3`. -/
@[simp]
theorem isBiAlmostAutomorphic3_iff {𝕋 : TimeScale} {Y Z : Type*}
    [TopologicalSpace Y] [NormedAddCommGroup Z] {H : ℝ → ℝ → Y → Z} :
    IsBiAlmostAutomorphic3 𝕋 H ↔
      IsRdContinuous2_3 𝕋 H ∧
      ∀ s : ℕ → ℝ, (∀ n, s n ∈ translationPeriods 𝕋) →
        ∃ (φ : ℕ → ℕ) (Htilde : ℝ → ℝ → Y → Z), StrictMono φ ∧
          (∀ u ∈ 𝕋, ∀ v ∈ 𝕋,
            TendstoUniformly (fun n y ↦ H (u + s (φ n)) (v + s (φ n)) y) (Htilde u v) atTop) ∧
          (∀ u ∈ 𝕋, ∀ v ∈ 𝕋,
            TendstoUniformly (fun n y ↦ Htilde (u - s (φ n)) (v - s (φ n)) y)
              (H u v) atTop) := by
  rw [isBiAlmostAutomorphic3_def]

/-- Two-variable vanishing `rd`-continuous functions `h ∈ C_{rd_0}(𝕋^+ × 𝕋^+, Y)`
(`main.tex`, line 478). -/
def IsCrdZero2 (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y] (h : ℝ → ℝ → Y) : Prop :=
  ∀ hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty,
    IsRdContinuous2 (𝕋.nonneg hne) h ∧
    Tendsto (fun p : ℝ × ℝ ↦ ‖h p.1 p.2‖)
      ((atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) ×ˢ (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0))) (𝓝 0)

/-- Definitional expansion of `IsCrdZero2`. -/
theorem isCrdZero2_def (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y] (h : ℝ → ℝ → Y) :
    IsCrdZero2 𝕋 h =
      (∀ hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty,
        IsRdContinuous2 (𝕋.nonneg hne) h ∧
        Tendsto (fun p : ℝ × ℝ ↦ ‖h p.1 p.2‖)
          ((atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) ×ˢ (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)))
          (𝓝 0)) := by
  rw [IsCrdZero2]

/-- Parameter-dependent two-variable vanishing `rd`-continuous functions
`h ∈ C_{rd_0}(𝕋^+ × 𝕋^+ × Y, Z)`. -/
def IsCrdZero2_3 (𝕋 : TimeScale) {Y Z : Type*}
    [TopologicalSpace Y] [NormedAddCommGroup Z] (h : ℝ → ℝ → Y → Z) : Prop :=
  ∀ hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty,
    IsRdContinuous2_3 (𝕋.nonneg hne) h ∧
    ∀ y : Y, Tendsto (fun p : ℝ × ℝ ↦ ‖h p.1 p.2 y‖)
      ((atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) ×ˢ (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0))) (𝓝 0)

/-- Definitional expansion of `IsCrdZero2_3`. -/
theorem isCrdZero2_3_def (𝕋 : TimeScale) {Y Z : Type*}
    [TopologicalSpace Y] [NormedAddCommGroup Z] (h : ℝ → ℝ → Y → Z) :
    IsCrdZero2_3 𝕋 h =
      (∀ hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty,
        IsRdContinuous2_3 (𝕋.nonneg hne) h ∧
        ∀ y : Y, Tendsto (fun p : ℝ × ℝ ↦ ‖h p.1 p.2 y‖)
          ((atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) ×ˢ (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)))
          (𝓝 0)) := by
  rw [IsCrdZero2_3]

/-- Bi-asymptotically almost automorphic function `f ∈ bAAA(𝕋^+ × 𝕋^+, Y)`
(`main.tex`, lines 477–479). -/
def IsBiAsymptoticallyAlmostAutomorphic (𝕋 : TimeScale) {Y : Type*}
    [NormedAddCommGroup Y] (f : ℝ → ℝ → Y) : Prop :=
  ∃ (g h : ℝ → ℝ → Y),
    IsBiAlmostAutomorphic 𝕋 g ∧ IsCrdZero2 𝕋 h ∧
    ∀ s ∈ 𝕋, 0 ≤ s → ∀ t ∈ 𝕋, 0 ≤ t → f s t = g s t + h s t

/-- Definitional expansion of `IsBiAsymptoticallyAlmostAutomorphic`. -/
theorem isBiAsymptoticallyAlmostAutomorphic_def (𝕋 : TimeScale) {Y : Type*}
    [NormedAddCommGroup Y] (f : ℝ → ℝ → Y) :
    IsBiAsymptoticallyAlmostAutomorphic 𝕋 f =
      (∃ (g h : ℝ → ℝ → Y),
        IsBiAlmostAutomorphic 𝕋 g ∧ IsCrdZero2 𝕋 h ∧
        ∀ s ∈ 𝕋, 0 ≤ s → ∀ t ∈ 𝕋, 0 ≤ t → f s t = g s t + h s t) := by
  rw [IsBiAsymptoticallyAlmostAutomorphic]

/-- Parameter-dependent bi-asymptotically almost automorphic function
`H ∈ bAAA(𝕋^+ × 𝕋^+ × Y, Z)` (`main.tex`, line 485). -/
def IsBiAsymptoticallyAlmostAutomorphic3 (𝕋 : TimeScale) {Y Z : Type*}
    [TopologicalSpace Y] [NormedAddCommGroup Z] (H : ℝ → ℝ → Y → Z) : Prop :=
  ∃ (J K : ℝ → ℝ → Y → Z),
    IsBiAlmostAutomorphic3 𝕋 J ∧ IsCrdZero2_3 𝕋 K ∧
    ∀ s ∈ 𝕋, 0 ≤ s → ∀ t ∈ 𝕋, 0 ≤ t → ∀ y : Y, H s t y = J s t y + K s t y

/-- Definitional expansion of `IsBiAsymptoticallyAlmostAutomorphic3`. -/
theorem isBiAsymptoticallyAlmostAutomorphic3_def (𝕋 : TimeScale) {Y Z : Type*}
    [TopologicalSpace Y] [NormedAddCommGroup Z] (H : ℝ → ℝ → Y → Z) :
    IsBiAsymptoticallyAlmostAutomorphic3 𝕋 H =
      (∃ (J K : ℝ → ℝ → Y → Z),
        IsBiAlmostAutomorphic3 𝕋 J ∧ IsCrdZero2_3 𝕋 K ∧
        ∀ s ∈ 𝕋, 0 ≤ s → ∀ t ∈ 𝕋, 0 ≤ t → ∀ y : Y, H s t y = J s t y + K s t y) := by
  rw [IsBiAsymptoticallyAlmostAutomorphic3]

end AlmostAutomorphic

/-! ### 6. Standing Hypotheses `(H1)–(H4)` and `(H1')–(H4')` -/

section Hypotheses

/-- Boundedness of `sup {‖F s 0 z‖ | s ∈ S, z ∈ Y}` (`M_F < ∞`, `main.tex`, lines 362, 487,
738). -/
def IsF0BoundedOn (S : Set ℝ) {Y : Type*} [NormedAddCommGroup Y]
    (F : ℝ → Y → Y → Y) : Prop :=
  BddAbove {r : ℝ | ∃ s ∈ S, ∃ z : Y, r = ‖F s 0 z‖}

/-- Definitional expansion of `IsF0BoundedOn`. -/
theorem isF0BoundedOn_def (S : Set ℝ) {Y : Type*} [NormedAddCommGroup Y]
    (F : ℝ → Y → Y → Y) :
    IsF0BoundedOn S F = BddAbove {r : ℝ | ∃ s ∈ S, ∃ z : Y, r = ‖F s 0 z‖} := by
  rw [IsF0BoundedOn]

/-- Characterization of `IsF0BoundedOn`. -/
@[simp]
theorem isF0BoundedOn_iff {S : Set ℝ} {Y : Type*} [NormedAddCommGroup Y]
    {F : ℝ → Y → Y → Y} :
    IsF0BoundedOn S F ↔ BddAbove {r : ℝ | ∃ s ∈ S, ∃ z : Y, r = ‖F s 0 z‖} := by
  rw [isF0BoundedOn_def]

/-- The supremum `M_F = sup {‖F s 0 z‖ | s ∈ S, z ∈ Y}` (`main.tex`, lines 362, 487, 738). -/
noncomputable def supF0On (S : Set ℝ) {Y : Type*} [NormedAddCommGroup Y]
    (F : ℝ → Y → Y → Y) : ℝ :=
  sSup {r : ℝ | ∃ s ∈ S, ∃ z : Y, r = ‖F s 0 z‖}

/-- Definitional expansion of `supF0On`. -/
theorem supF0On_def (S : Set ℝ) {Y : Type*} [NormedAddCommGroup Y]
    (F : ℝ → Y → Y → Y) :
    supF0On S F = sSup {r : ℝ | ∃ s ∈ S, ∃ z : Y, r = ‖F s 0 z‖} := by
  rw [supF0On]

/-- Pointwise norm bound by `supF0On S F` under `IsF0BoundedOn S F`. -/
theorem norm_F0_le_supF0On {S : Set ℝ} {Y : Type*} [NormedAddCommGroup Y]
    {F : ℝ → Y → Y → Y} (hbdd : IsF0BoundedOn S F) {s : ℝ} (hs : s ∈ S) (z : Y) :
    ‖F s 0 z‖ ≤ supF0On S F := by
  rw [isF0BoundedOn_def] at hbdd
  rw [supF0On_def]
  exact le_csSup hbdd ⟨s, hs, z, rfl⟩

/-- `supF0On S F` is nonnegative whenever `S` and `Y` are nonempty. -/
theorem supF0On_nonneg {S : Set ℝ} (hS : S.Nonempty) {Y : Type*} [NormedAddCommGroup Y]
    [Nonempty Y] (F : ℝ → Y → Y → Y) :
    0 ≤ supF0On S F := by
  by_cases hbdd : IsF0BoundedOn S F
  · obtain ⟨s, hs⟩ := hS
    obtain ⟨z⟩ := ‹Nonempty Y›
    exact (norm_nonneg (F s 0 z)).trans (norm_F0_le_supF0On hbdd hs z)
  · simp [supF0On_def, Real.sSup_of_not_bddAbove hbdd]

/-- Supremum of `f` on `𝕋.Icc s₀ S`. -/
noncomputable def supOnIcc (𝕋 : TimeScale) (f : ℝ → ℝ) (s₀ S : ℝ) : ℝ :=
  sSup (f '' 𝕋.Icc s₀ S)

/-- Definitional expansion of `supOnIcc`. -/
theorem supOnIcc_def (𝕋 : TimeScale) (f : ℝ → ℝ) (s₀ S : ℝ) :
    supOnIcc 𝕋 f s₀ S = sSup (f '' 𝕋.Icc s₀ S) := by rw [supOnIcc]

/-- Pointwise bound on `𝕋.Icc s₀ S` for `rd`-continuous `f`. -/
theorem le_supOnIcc {𝕋 : TimeScale} {f : ℝ → ℝ} (hf : 𝕋.IsRdContinuous f)
    {s₀ S t : ℝ} (hs₀ : s₀ ∈ 𝕋) (hS : S ∈ 𝕋) (ht : t ∈ 𝕋.Icc s₀ S) :
    f t ≤ supOnIcc 𝕋 f s₀ S := by
  obtain ⟨C, hC⟩ := hf.exists_bound_on_Icc hs₀ hS
  have hbdd : BddAbove (f '' 𝕋.Icc s₀ S) :=
    ⟨C, by rintro _ ⟨u, hu, rfl⟩; exact (le_abs_self _).trans (hC u hu)⟩
  rw [supOnIcc_def]
  exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Supremum of `f` on `𝕋 ∩ [0, ∞)`. -/
noncomputable def supOnNonneg (𝕋 : TimeScale) (f : ℝ → ℝ) : ℝ :=
  sSup (f '' tsIci 𝕋 0)

/-- Definitional expansion of `supOnNonneg`. -/
theorem supOnNonneg_def (𝕋 : TimeScale) (f : ℝ → ℝ) :
    supOnNonneg 𝕋 f = sSup (f '' tsIci 𝕋 0) := by rw [supOnNonneg]

/-- Supremum `μtilde = sup_{t ∈ 𝕋} 𝕋.mu t`. -/
noncomputable def supMu (𝕋 : TimeScale) : ℝ :=
  sSup (𝕋.mu '' (𝕋 : Set ℝ))

/-- Definitional expansion of `supMu`. -/
theorem supMu_def (𝕋 : TimeScale) :
    supMu 𝕋 = sSup (𝕋.mu '' (𝕋 : Set ℝ)) := by rw [supMu]

/-- `L_H^1(s) = ∫_{-∞}^s L_H(τ) Δτ`. -/
noncomputable def lh1 (𝕋 : TimeScale) (L_H : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ τ in tsIio 𝕋 s, L_H τ ∂𝕋.deltaMeasure

/-- Definitional expansion of `lh1`. -/
theorem lh1_def (𝕋 : TimeScale) (L_H : ℝ → ℝ) (s : ℝ) :
    lh1 𝕋 L_H s = ∫ τ in tsIio 𝕋 s, L_H τ ∂𝕋.deltaMeasure := by rw [lh1]

/-- Supremum `(L_H^1)^* = sup_{s ∈ 𝕋^+} L_H^1(s)`. -/
noncomputable def supLH1 (𝕋 : TimeScale) (L_H : ℝ → ℝ) : ℝ :=
  supOnNonneg 𝕋 (lh1 𝕋 L_H)

/-- Definitional expansion of `supLH1`. -/
theorem supLH1_def (𝕋 : TimeScale) (L_H : ℝ → ℝ) :
    supLH1 𝕋 L_H = supOnNonneg 𝕋 (lh1 𝕋 L_H) := by rw [supLH1]

/-- Hypothesis `(H1)` (`main.tex`, line 357). -/
def HasH1 (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    (F : ℝ → Y → Y → Y) (L_F : ℝ → ℝ) : Prop :=
  IsRdContinuous3 𝕋 F ∧
  𝕋.IsPosRegressive L_F ∧
  (∀ t ∈ 𝕋, 0 ≤ L_F t) ∧
  ∀ s ∈ 𝕋, ∀ x₁ x₂ y₁ y₂ : Y,
    ‖F s x₁ y₁ - F s x₂ y₂‖ ≤ L_F s * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)

/-- Definitional expansion of `HasH1`. -/
theorem hasH1_def (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    (F : ℝ → Y → Y → Y) (L_F : ℝ → ℝ) :
    HasH1 𝕋 F L_F =
      (IsRdContinuous3 𝕋 F ∧
        𝕋.IsPosRegressive L_F ∧
        (∀ t ∈ 𝕋, 0 ≤ L_F t) ∧
        ∀ s ∈ 𝕋, ∀ x₁ x₂ y₁ y₂ : Y,
          ‖F s x₁ y₁ - F s x₂ y₂‖ ≤ L_F s * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) := by rw [HasH1]

/-- Characterization of `HasH1`. -/
@[simp]
theorem hasH1_iff {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    {F : ℝ → Y → Y → Y} {L_F : ℝ → ℝ} :
    HasH1 𝕋 F L_F ↔
      IsRdContinuous3 𝕋 F ∧
      𝕋.IsPosRegressive L_F ∧
      (∀ t ∈ 𝕋, 0 ≤ L_F t) ∧
      ∀ s ∈ 𝕋, ∀ x₁ x₂ y₁ y₂ : Y,
        ‖F s x₁ y₁ - F s x₂ y₂‖ ≤ L_F s * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by rw [hasH1_def]

/-- Hypothesis `(H2)` (`main.tex`, line 358). -/
def HasH2 (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    (H : ℝ → ℝ → Y → Y) (L_H : ℝ → ℝ) : Prop :=
  IsRdContinuous2_3 𝕋 H ∧
  𝕋.IsPosRegressive L_H ∧
  (∀ t ∈ 𝕋, 0 ≤ L_H t) ∧
  ∀ t ∈ 𝕋, ∀ s ∈ 𝕋, ∀ y₁ y₂ : Y,
    ‖H t s y₁ - H t s y₂‖ ≤ L_H s * ‖y₁ - y₂‖

/-- Definitional expansion of `HasH2`. -/
theorem hasH2_def (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    (H : ℝ → ℝ → Y → Y) (L_H : ℝ → ℝ) :
    HasH2 𝕋 H L_H =
      (IsRdContinuous2_3 𝕋 H ∧
        𝕋.IsPosRegressive L_H ∧
        (∀ t ∈ 𝕋, 0 ≤ L_H t) ∧
        ∀ t ∈ 𝕋, ∀ s ∈ 𝕋, ∀ y₁ y₂ : Y,
          ‖H t s y₁ - H t s y₂‖ ≤ L_H s * ‖y₁ - y₂‖) := by rw [HasH2]

/-- Characterization of `HasH2`. -/
@[simp]
theorem hasH2_iff {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    {H : ℝ → ℝ → Y → Y} {L_H : ℝ → ℝ} :
    HasH2 𝕋 H L_H ↔
      IsRdContinuous2_3 𝕋 H ∧
      𝕋.IsPosRegressive L_H ∧
      (∀ t ∈ 𝕋, 0 ≤ L_H t) ∧
      ∀ t ∈ 𝕋, ∀ s ∈ 𝕋, ∀ y₁ y₂ : Y,
        ‖H t s y₁ - H t s y₂‖ ≤ L_H s * ‖y₁ - y₂‖ := by rw [hasH2_def]

/-- Hypothesis `(H4)` (`main.tex`, line 360). -/
def HasH4 (𝕋 : TimeScale) (M s₀ S : ℝ) (L_F L_H : ℝ → ℝ) : Prop :=
  M * (S - s₀) * supOnIcc 𝕋 L_F s₀ S * (1 + supOnIcc 𝕋 L_H s₀ S * (S - s₀)) < 1

/-- Definitional expansion of `HasH4`. -/
theorem hasH4_def (𝕋 : TimeScale) (M s₀ S : ℝ) (L_F L_H : ℝ → ℝ) :
    HasH4 𝕋 M s₀ S L_F L_H =
      (M * (S - s₀) * supOnIcc 𝕋 L_F s₀ S *
        (1 + supOnIcc 𝕋 L_H s₀ S * (S - s₀)) < 1) := by rw [HasH4]

/-- Characterization of `HasH4`. -/
@[simp]
theorem hasH4_iff {𝕋 : TimeScale} {M s₀ S : ℝ} {L_F L_H : ℝ → ℝ} :
    HasH4 𝕋 M s₀ S L_F L_H ↔
      M * (S - s₀) * supOnIcc 𝕋 L_F s₀ S *
        (1 + supOnIcc 𝕋 L_H s₀ S * (S - s₀)) < 1 := by rw [hasH4_def]

/-- Hypothesis `(H1')` (`main.tex`, lines 483–484). -/
def HasH1' (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    (F : ℝ → Y → Y → Y) (L_F : ℝ → ℝ) : Prop :=
  IsAsymptoticallyAlmostAutomorphic3 𝕋 F ∧
  IsAlmostAutomorphic 𝕋 L_F ∧
  (∀ t ∈ 𝕋, 0 ≤ L_F t) ∧
  ∀ s ∈ 𝕋, ∀ x₁ x₂ y₁ y₂ : Y,
    ‖F s x₁ y₁ - F s x₂ y₂‖ ≤ L_F s * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)

/-- Definitional expansion of `HasH1'`. -/
theorem hasH1'_def (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    (F : ℝ → Y → Y → Y) (L_F : ℝ → ℝ) :
    HasH1' 𝕋 F L_F =
      (IsAsymptoticallyAlmostAutomorphic3 𝕋 F ∧
        IsAlmostAutomorphic 𝕋 L_F ∧
        (∀ t ∈ 𝕋, 0 ≤ L_F t) ∧
        ∀ s ∈ 𝕋, ∀ x₁ x₂ y₁ y₂ : Y,
          ‖F s x₁ y₁ - F s x₂ y₂‖ ≤ L_F s * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) := by rw [HasH1']

/-- Characterization of `HasH1'`. -/
@[simp]
theorem hasH1'_iff {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    {F : ℝ → Y → Y → Y} {L_F : ℝ → ℝ} :
    HasH1' 𝕋 F L_F ↔
      IsAsymptoticallyAlmostAutomorphic3 𝕋 F ∧
      IsAlmostAutomorphic 𝕋 L_F ∧
      (∀ t ∈ 𝕋, 0 ≤ L_F t) ∧
      ∀ s ∈ 𝕋, ∀ x₁ x₂ y₁ y₂ : Y,
        ‖F s x₁ y₁ - F s x₂ y₂‖ ≤ L_F s * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by rw [hasH1'_def]

/-- Hypothesis `(H2')` (`main.tex`, line 485). -/
def HasH2' (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : ℝ → ℝ → Y → Y) (L_H : ℝ → ℝ) : Prop :=
  (∃ (J K : ℝ → ℝ → Y → Y),
    IsBiAlmostAutomorphic3 𝕋 J ∧ IsCrdZero2_3 𝕋 K ∧
    (∀ s ∈ 𝕋, 0 ≤ s → ∀ t ∈ 𝕋, 0 ≤ t → ∀ y : Y, H s t y = J s t y + K s t y) ∧
    ∀ y : BoundedRdContinuous 𝕋 Y,
      (∀ s ∈ 𝕋, IntegrableOn (fun τ ↦ K s τ (𝕋.extendZero y τ)) (tsIio 𝕋 s) 𝕋.deltaMeasure) ∧
      Tendsto (fun s ↦ ∫ τ in tsIio 𝕋 s, K s τ (𝕋.extendZero y τ) ∂𝕋.deltaMeasure)
        (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) (𝓝 0)) ∧
  IsAlmostAutomorphic 𝕋 L_H ∧
  (∀ t ∈ 𝕋, 0 ≤ L_H t) ∧
  (∀ s ∈ 𝕋, IntegrableOn L_H (tsIio 𝕋 s) 𝕋.deltaMeasure) ∧
  ∀ t ∈ 𝕋, ∀ s ∈ 𝕋, ∀ y₁ y₂ : Y,
    ‖H t s y₁ - H t s y₂‖ ≤ L_H s * ‖y₁ - y₂‖

/-- Definitional expansion of `HasH2'`. -/
theorem hasH2'_def (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (H : ℝ → ℝ → Y → Y) (L_H : ℝ → ℝ) :
    HasH2' 𝕋 H L_H =
      ((∃ (J K : ℝ → ℝ → Y → Y),
          IsBiAlmostAutomorphic3 𝕋 J ∧ IsCrdZero2_3 𝕋 K ∧
          (∀ s ∈ 𝕋, 0 ≤ s → ∀ t ∈ 𝕋, 0 ≤ t → ∀ y : Y, H s t y = J s t y + K s t y) ∧
          ∀ y : BoundedRdContinuous 𝕋 Y,
            (∀ s ∈ 𝕋,
              IntegrableOn (fun τ ↦ K s τ (𝕋.extendZero y τ)) (tsIio 𝕋 s) 𝕋.deltaMeasure) ∧
            Tendsto (fun s ↦ ∫ τ in tsIio 𝕋 s, K s τ (𝕋.extendZero y τ) ∂𝕋.deltaMeasure)
              (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) (𝓝 0)) ∧
        IsAlmostAutomorphic 𝕋 L_H ∧
        (∀ t ∈ 𝕋, 0 ≤ L_H t) ∧
        (∀ s ∈ 𝕋, IntegrableOn L_H (tsIio 𝕋 s) 𝕋.deltaMeasure) ∧
        ∀ t ∈ 𝕋, ∀ s ∈ 𝕋, ∀ y₁ y₂ : Y,
          ‖H t s y₁ - H t s y₂‖ ≤ L_H s * ‖y₁ - y₂‖) := by rw [HasH2']

/-- Characterization of `HasH2'`. -/
@[simp]
theorem hasH2'_iff {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : ℝ → ℝ → Y → Y} {L_H : ℝ → ℝ} :
    HasH2' 𝕋 H L_H ↔
      (∃ (J K : ℝ → ℝ → Y → Y),
        IsBiAlmostAutomorphic3 𝕋 J ∧ IsCrdZero2_3 𝕋 K ∧
        (∀ s ∈ 𝕋, 0 ≤ s → ∀ t ∈ 𝕋, 0 ≤ t → ∀ y : Y, H s t y = J s t y + K s t y) ∧
        ∀ y : BoundedRdContinuous 𝕋 Y,
          (∀ s ∈ 𝕋, IntegrableOn (fun τ ↦ K s τ (𝕋.extendZero y τ)) (tsIio 𝕋 s) 𝕋.deltaMeasure) ∧
          Tendsto (fun s ↦ ∫ τ in tsIio 𝕋 s, K s τ (𝕋.extendZero y τ) ∂𝕋.deltaMeasure)
            (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) (𝓝 0)) ∧
      IsAlmostAutomorphic 𝕋 L_H ∧
      (∀ t ∈ 𝕋, 0 ≤ L_H t) ∧
      (∀ s ∈ 𝕋, IntegrableOn L_H (tsIio 𝕋 s) 𝕋.deltaMeasure) ∧
      ∀ t ∈ 𝕋, ∀ s ∈ 𝕋, ∀ y₁ y₂ : Y,
        ‖H t s y₁ - H t s y₂‖ ≤ L_H s * ‖y₁ - y₂‖ := by rw [hasH2'_def]

/-- Hypothesis `(H2')` implies `H ∈ bAAA(𝕋^+ × 𝕋^+ × Y, Y)`. -/
theorem HasH2'.isBiAsymptoticallyAlmostAutomorphic3 {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {H : ℝ → ℝ → Y → Y} {L_H : ℝ → ℝ}
    (h : HasH2' 𝕋 H L_H) :
    IsBiAsymptoticallyAlmostAutomorphic3 𝕋 H := by
  rw [hasH2'_iff] at h
  rw [isBiAsymptoticallyAlmostAutomorphic3_def]
  obtain ⟨⟨J, K, hJ, hK, heq, _⟩, _⟩ := h
  exact ⟨J, K, hJ, hK, heq⟩

/-- Hypothesis `(H4')` (`main.tex`, line 487), guarded with `BddAbove` hypotheses on the
suprema `supMu 𝕋`, `supOnNonneg 𝕋 L_F`, `supOnNonneg 𝕋 (lh1 𝕋 L_H)`, and
`IsF0BoundedOn (tsIci 𝕋 0) F`. -/
def HasH4' (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    (M α : ℝ) (F : ℝ → Y → Y → Y) (L_F L_H : ℝ → ℝ) : Prop :=
  BddAbove (𝕋.mu '' (𝕋 : Set ℝ)) ∧
  BddAbove (L_F '' tsIci 𝕋 0) ∧
  BddAbove (lh1 𝕋 L_H '' tsIci 𝕋 0) ∧
  IsF0BoundedOn (tsIci 𝕋 0) F ∧
  ∃ r : ℝ, 0 < r ∧
    (1 + supMu 𝕋 * α) * supF0On (tsIci 𝕋 0) F <
      α * r / M - r * (1 + supMu 𝕋 * α) * (supOnNonneg 𝕋 L_F + supLH1 𝕋 L_H)

/-- Definitional expansion of `HasH4'`. -/
theorem hasH4'_def (𝕋 : TimeScale) {Y : Type*} [NormedAddCommGroup Y]
    (M α : ℝ) (F : ℝ → Y → Y → Y) (L_F L_H : ℝ → ℝ) :
    HasH4' 𝕋 M α F L_F L_H =
      (BddAbove (𝕋.mu '' (𝕋 : Set ℝ)) ∧
        BddAbove (L_F '' tsIci 𝕋 0) ∧
        BddAbove (lh1 𝕋 L_H '' tsIci 𝕋 0) ∧
        IsF0BoundedOn (tsIci 𝕋 0) F ∧
        ∃ r : ℝ, 0 < r ∧
          (1 + supMu 𝕋 * α) * supF0On (tsIci 𝕋 0) F <
            α * r / M - r * (1 + supMu 𝕋 * α) *
              (supOnNonneg 𝕋 L_F + supLH1 𝕋 L_H)) := by rw [HasH4']

/-- Characterization of `HasH4'`. -/
@[simp]
theorem hasH4'_iff {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    {M α : ℝ} {F : ℝ → Y → Y → Y} {L_F L_H : ℝ → ℝ} :
    HasH4' 𝕋 M α F L_F L_H ↔
      BddAbove (𝕋.mu '' (𝕋 : Set ℝ)) ∧
      BddAbove (L_F '' tsIci 𝕋 0) ∧
      BddAbove (lh1 𝕋 L_H '' tsIci 𝕋 0) ∧
      IsF0BoundedOn (tsIci 𝕋 0) F ∧
      ∃ r : ℝ, 0 < r ∧
        (1 + supMu 𝕋 * α) * supF0On (tsIci 𝕋 0) F <
          α * r / M - r * (1 + supMu 𝕋 * α) *
            (supOnNonneg 𝕋 L_F + supLH1 𝕋 L_H) := by rw [hasH4'_def]

end Hypotheses

end Papers.arxiv_2404_11616
