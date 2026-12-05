module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkurşun-Özcan,
   Svetlana Gorokhova, "Relatively uniformly continuous semigroups on ordered vector spaces",
   arXiv:2412.21074, https://arxiv.org/abs/2412.21074v1, DOI:
   https://doi.org/10.1016/j.jmaa.2026.130556. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.OrderedVectorSpace.RelativelyUniform
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Identity

import PaperLib.Analysis.Normed.BanachLattice.ConeIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semigroup Continuity Predicates and Closed-Cone Bridges (`arXiv:2412.21074v1`)

Core definitions (`Def 2.1`) and shared localization/resolvent infrastructure for E. Emelyanov,
N. Erkurşun-Özcan, and S. Gorokhova, *Relatively uniformly continuous semigroups on ordered vector
spaces* (`arXiv:2412.21074v1`):

1. **Relatively uniform and order continuity of operator semigroups (`Def 2.1`)**:
   - `IsRucAtZero`, `IsRuc` (with two-sided `δ_n` characterization `isRuc_iff_two_sided`),
     `IsRightRuc`.
   - `IsOrderContinuousAtZero`, `IsOrderContinuousSemigroup`, `IsRightOrderContinuous`.
   - `IsOrderBoundedAtZero` and its automatic satisfaction under `IsRucAtZero` or
     `IsOrderContinuousAtZero` on directed ordered vector spaces.
2. **Compact-interval `[0, ε] → [0, M]` localization helpers**:
   - `semigroup_Icc_uniform_extend`: extends collective symmetric-interval boundedness from `[0, ε]`
     to any `[0, M]`.
   - `IsUniformlyOrderContinuousOn`, `IsUniformlyOrderContinuousOn.of_orderTendsto` (Kelley lift),
     and `IsUniformlyOrderContinuousOn.semigroup_extend`.
3. **Closed-cone `C₀`-semigroup and norm-summable regulator bridges**:
   - `toRealLinearSemigroup`: views `S : StronglyContinuousSemigroup X` as a family
     `ℝ → (X →ₗ[ℝ] X)`.
   - `resolvent_nonneg_of_pos`, `resolvent_commute_realOperator`, and
     `realOperator_eq_add_integral_map_generator`.
   - `exists_tsum_scaled_bound`: constructs a nonnegative series majorant in an ordered Banach space
     with a closed positive cone.

## Main declarations

- `Papers.arxiv_2412_21074.IsRucAtZero`, `Papers.arxiv_2412_21074.IsRuc`,
  `Papers.arxiv_2412_21074.isRuc_iff_two_sided`, `Papers.arxiv_2412_21074.IsRightRuc`
- `Papers.arxiv_2412_21074.IsOrderContinuousAtZero`,
  `Papers.arxiv_2412_21074.IsOrderContinuousSemigroup`,
  `Papers.arxiv_2412_21074.IsRightOrderContinuous`,
  `Papers.arxiv_2412_21074.IsOrderBoundedAtZero`
- `Papers.arxiv_2412_21074.semigroup_Icc_uniform_extend`,
  `Papers.arxiv_2412_21074.IsUniformlyOrderContinuousOn`,
  `Papers.arxiv_2412_21074.IsUniformlyOrderContinuousOn.of_orderTendsto`,
  `Papers.arxiv_2412_21074.IsUniformlyOrderContinuousOn.semigroup_extend`
- `Papers.arxiv_2412_21074.toRealLinearSemigroup`,
  `Papers.arxiv_2412_21074.resolvent_nonneg_of_pos`,
  `Papers.arxiv_2412_21074.resolvent_commute_realOperator`,
  `Papers.arxiv_2412_21074.realOperator_eq_add_integral_map_generator`,
  `Papers.arxiv_2412_21074.exists_tsum_scaled_bound`

## Source correspondence (`main.tex`, `arXiv:2412.21074v1`)

- `\label{def of r-cont semigroup}` (`main.tex:145`): `IsRuc`, `IsRucAtZero`, `IsRightRuc`,
  `IsOrderContinuousSemigroup`, `IsOrderContinuousAtZero`, `IsRightOrderContinuous`,
  `IsOrderBoundedAtZero`.
- Shared helper bridges supporting Sections 2 and 4 (`Localization`, `DomainRegularity`,
  `PositiveOBS`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 4 discrepancies).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_21074

open scoped NNReal Topology
open Filter MeasureTheory OrderedVectorSpace PaperLib PaperLib.OrderedVectorSpace
  TauCeti.Semigroups

/-! ### Semigroup Continuity and Boundedness Predicates (`Def 2.1`) -/

section SemigroupDefs

/-- An operator semigroup `(T s)_{s ≥ 0}` on `X` is *relatively uniformly continuous (`ruc`) at
zero* if `T h x →^{ru} x` as `h ↓ 0` for every `x : X`. -/
def IsRucAtZero {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) : Prop :=
  ∀ x : X, RuTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (OrderDual.ofDual h).1 x) x

/-- Definitional unfolding of `IsRucAtZero`. -/
lemma isRucAtZero_def {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) :
    IsRucAtZero T =
      (∀ x : X, RuTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (OrderDual.ofDual h).1 x) x) := by
  rfl

@[simp]
lemma isRucAtZero_iff {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)} :
    IsRucAtZero T ↔
      ∀ x : X, RuTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (OrderDual.ofDual h).1 x) x := by
  rfl

/-- An operator semigroup `(T s)_{s ≥ 0}` on `X` is *relatively uniformly continuous (`ruc`)* if
at every `s ≥ 0` and `x : X`, `t ↦ T t x` is right `ru`-continuous at `s`, and for `s > 0` also
left `ru`-continuous at `s`. -/
def IsRuc {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ x : X,
    RuTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (s + (OrderDual.ofDual h).1) x) (T s x) ∧
      (0 < s → RuTendsto (fun h : (Set.Ioc (0 : ℝ) s)ᵒᵈ ↦ T (s - (OrderDual.ofDual h).1) x)
        (T s x))

/-- Definitional unfolding of `IsRuc`. -/
lemma isRuc_def {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) :
    IsRuc T =
      (∀ s : ℝ, 0 ≤ s → ∀ x : X,
        RuTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (s + (OrderDual.ofDual h).1) x) (T s x) ∧
          (0 < s → RuTendsto (fun h : (Set.Ioc (0 : ℝ) s)ᵒᵈ ↦ T (s - (OrderDual.ofDual h).1) x)
            (T s x))) := by
  rfl

@[simp]
lemma isRuc_iff {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)} :
    IsRuc T ↔
      ∀ s : ℝ, 0 ≤ s → ∀ x : X,
        RuTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (s + (OrderDual.ofDual h).1) x) (T s x) ∧
          (0 < s → RuTendsto (fun h : (Set.Ioc (0 : ℝ) s)ᵒᵈ ↦ T (s - (OrderDual.ofDual h).1) x)
            (T s x)) := by
  rfl

/-- Two-sided `δ_n`-neighborhood characterization of `IsRuc`. -/
theorem isRuc_iff_two_sided {X : Type*} [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] {T : ℝ → (X →ₗ[ℝ] X)} :
    IsRuc T ↔
      ∀ s : ℝ, 0 ≤ s → ∀ x : X, ∃ u : X, ∃ δ : ℕ → ℝ, Antitone δ ∧ (∀ n, 0 < δ n) ∧
        ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → |t - s| ≤ δ n →
          -(((n + 1 : ℕ) : ℝ)⁻¹ • u) ≤ T t x - T s x ∧
            T t x - T s x ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u := by
  refine ⟨fun h s hs x ↦ ?_, fun h s hs x ↦ ?_⟩
  · obtain ⟨⟨u₁, h₁, hm₁, hbd₁⟩, hL⟩ := h s hs x
    rcases hs.eq_or_lt with rfl | hs_pos
    · refine ⟨u₁, fun n ↦ (OrderDual.ofDual (h₁ n)).1, fun _ _ hmn ↦ hm₁ hmn,
        fun n ↦ (OrderDual.ofDual (h₁ n)).2, fun n t ht hts ↦ ?_⟩
      rcases ht.eq_or_lt with rfl | ht_pos
      · have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u₁ :=
          smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (n + 1)))
            (RuTendstoWith.nonneg ⟨h₁, hm₁, hbd₁⟩)
        simpa [sub_self] using And.intro (neg_nonpos.mpr hnn) hnn
      · have hmem : h₁ n ≤ OrderDual.toDual ⟨t, ht_pos⟩ :=
          show t ≤ (OrderDual.ofDual (h₁ n)).1 by simpa [abs_of_pos ht_pos] using hts
        simpa using hbd₁ n (OrderDual.toDual ⟨t, ht_pos⟩) hmem
    · obtain ⟨u₂, h₂, hm₂, hbd₂⟩ := hL hs_pos
      have hu₁ : 0 ≤ u₁ := RuTendstoWith.nonneg ⟨h₁, hm₁, hbd₁⟩
      have hu₂ : 0 ≤ u₂ := RuTendstoWith.nonneg ⟨h₂, hm₂, hbd₂⟩
      let δ : ℕ → ℝ := fun n ↦ min (OrderDual.ofDual (h₁ n)).1 (OrderDual.ofDual (h₂ n)).1
      refine ⟨u₁ + u₂, δ, fun _ _ hmn ↦ min_le_min (hm₁ hmn) (hm₂ hmn),
        fun n ↦ lt_min (OrderDual.ofDual (h₁ n)).2 (OrderDual.ofDual (h₂ n)).2.1,
        fun n t ht hts ↦ ?_⟩
      have hr : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg (n + 1))
      rcases lt_trichotomy t s with hlt | rfl | hgt
      · have hk_pos : 0 < s - t := sub_pos.mpr hlt
        have hk_le_s : s - t ≤ s := sub_le_self s ht
        have hk_le_h2 : h₂ n ≤ OrderDual.toDual ⟨s - t, hk_pos, hk_le_s⟩ :=
          show s - t ≤ (OrderDual.ofDual (h₂ n)).1 from
            (by rwa [abs_sub_comm, abs_of_pos hk_pos] at hts : s - t ≤ δ n).trans
              (min_le_right _ _)
        obtain ⟨hlo, hhi⟩ := hbd₂ n (OrderDual.toDual ⟨s - t, hk_pos, hk_le_s⟩) hk_le_h2
        dsimp only [OrderDual.ofDual_toDual] at hlo hhi
        rw [show s - (s - t) = t by ring] at hlo hhi
        refine ⟨(neg_le_neg (by
          rw [smul_add]; exact le_add_of_nonneg_left (smul_nonneg hr hu₁))).trans hlo,
          hhi.trans (by rw [smul_add]; exact le_add_of_nonneg_left (smul_nonneg hr hu₁))⟩
      · have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • (u₁ + u₂) := smul_nonneg hr (add_nonneg hu₁ hu₂)
        simpa [sub_self] using And.intro (neg_nonpos.mpr hnn) hnn
      · have hk_pos : 0 < t - s := sub_pos.mpr hgt
        have hk_le_h1 : h₁ n ≤ OrderDual.toDual ⟨t - s, hk_pos⟩ :=
          show t - s ≤ (OrderDual.ofDual (h₁ n)).1 from
            (by rwa [abs_of_pos hk_pos] at hts : t - s ≤ δ n).trans (min_le_left _ _)
        obtain ⟨hlo, hhi⟩ := hbd₁ n (OrderDual.toDual ⟨t - s, hk_pos⟩) hk_le_h1
        dsimp only [OrderDual.ofDual_toDual] at hlo hhi
        rw [show s + (t - s) = t by ring] at hlo hhi
        refine ⟨(neg_le_neg (by
          rw [smul_add]; exact le_add_of_nonneg_right (smul_nonneg hr hu₂))).trans hlo,
          hhi.trans (by rw [smul_add]; exact le_add_of_nonneg_right (smul_nonneg hr hu₂))⟩
  · obtain ⟨u, δ, hanti, hpos, hbd⟩ := h s hs x
    refine ⟨⟨u, fun n ↦ OrderDual.toDual ⟨δ n, hpos n⟩, fun _ _ hmn ↦ hanti hmn,
      fun n k hk ↦ ?_⟩, fun hs_pos ↦ ⟨u, fun n ↦ OrderDual.toDual
        ⟨min s (δ n), lt_min hs_pos (hpos n), min_le_left _ _⟩,
        fun _ _ hmn ↦ min_le_min le_rfl (hanti hmn), fun n k hk ↦ ?_⟩⟩
    · have hk_le : (OrderDual.ofDual k).1 ≤ δ n := hk
      exact hbd n (s + (OrderDual.ofDual k).1) (add_nonneg hs (OrderDual.ofDual k).2.le)
        (by simpa [abs_of_pos (OrderDual.ofDual k).2] using hk_le)
    · have hk_le : (OrderDual.ofDual k).1 ≤ δ n :=
        (show (OrderDual.ofDual k).1 ≤ min s (δ n) from hk).trans (min_le_right _ _)
      exact hbd n (s - (OrderDual.ofDual k).1) (sub_nonneg.mpr (OrderDual.ofDual k).2.2)
        (by simpa [abs_neg, abs_of_pos (OrderDual.ofDual k).2.1] using hk_le)

/-- Every `ruc` semigroup (`T 0 = id`) is `ruc` at zero. -/
theorem IsRuc.isRucAtZero {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)} (hT : IsRuc T) (hT0 : T 0 = LinearMap.id) : IsRucAtZero T :=
  fun x ↦ by simpa [hT0] using (hT 0 le_rfl x).1

/-- An operator family `(T s)_{s ≥ 0}` on `X` is *order continuous at zero* if `T h x →^o x` as
`h ↓ 0` for every `x : X`. -/
def IsOrderContinuousAtZero {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) : Prop :=
  ∀ x : X, OrderTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (OrderDual.ofDual h).1 x) x

/-- Definitional unfolding of `IsOrderContinuousAtZero`. -/
lemma isOrderContinuousAtZero_def {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) :
    IsOrderContinuousAtZero T =
      (∀ x : X, OrderTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (OrderDual.ofDual h).1 x) x) := by
  rfl

@[simp]
lemma isOrderContinuousAtZero_iff {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)} :
    IsOrderContinuousAtZero T ↔
      ∀ x : X, OrderTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (OrderDual.ofDual h).1 x) x := by
  rfl

/-- An operator family `(T s)_{s ≥ 0}` on `X` is *order continuous* if for every `s ≥ 0` and
`x : X`, `T (s + h) x →^o T s x` as `h ↓ 0` and (when `s > 0`) `T (s - h) x →^o T s x` as
`h ↓ 0` in `(0, s]`. -/
def IsOrderContinuousSemigroup {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ x : X,
    OrderTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (s + (OrderDual.ofDual h).1) x) (T s x) ∧
      (0 < s → OrderTendsto (fun h : (Set.Ioc (0 : ℝ) s)ᵒᵈ ↦ T (s - (OrderDual.ofDual h).1) x)
        (T s x))

/-- Definitional unfolding of `IsOrderContinuousSemigroup`. -/
lemma isOrderContinuousSemigroup_def {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) :
    IsOrderContinuousSemigroup T =
      (∀ s : ℝ, 0 ≤ s → ∀ x : X,
        OrderTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (s + (OrderDual.ofDual h).1) x) (T s x) ∧
          (0 < s → OrderTendsto (fun h : (Set.Ioc (0 : ℝ) s)ᵒᵈ ↦ T (s - (OrderDual.ofDual h).1) x)
            (T s x))) := by
  rfl

@[simp]
lemma isOrderContinuousSemigroup_iff {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)} :
    IsOrderContinuousSemigroup T ↔
      ∀ s : ℝ, 0 ≤ s → ∀ x : X,
        OrderTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (s + (OrderDual.ofDual h).1) x) (T s x) ∧
          (0 < s → OrderTendsto (fun h : (Set.Ioc (0 : ℝ) s)ᵒᵈ ↦ T (s - (OrderDual.ofDual h).1) x)
            (T s x)) := by
  rfl

/-- Every order-continuous semigroup (`T 0 = id`) is order continuous at zero. -/
theorem IsOrderContinuousSemigroup.isOrderContinuousAtZero {X : Type*} [AddCommGroup X]
    [PartialOrder X] [Module ℝ X] {T : ℝ → (X →ₗ[ℝ] X)} (hT : IsOrderContinuousSemigroup T)
    (hT0 : T 0 = LinearMap.id) : IsOrderContinuousAtZero T :=
  fun x ↦ by simpa [hT0] using (hT 0 le_rfl x).1

/-- An operator family `(T s)_{s ≥ 0}` on `X` is *right `ru`-continuous* if `T (s + h) x →^{ru}
T s x` as `h ↓ 0` for every `s ≥ 0` and `x : X`. -/
def IsRightRuc {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ x : X,
    RuTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (s + (OrderDual.ofDual h).1) x) (T s x)

/-- Definitional unfolding of `IsRightRuc`. -/
lemma isRightRuc_def {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) :
    IsRightRuc T =
      (∀ s : ℝ, 0 ≤ s → ∀ x : X,
        RuTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (s + (OrderDual.ofDual h).1) x) (T s x)) := by
  rfl

@[simp]
lemma isRightRuc_iff {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)} :
    IsRightRuc T ↔
      ∀ s : ℝ, 0 ≤ s → ∀ x : X,
        RuTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (s + (OrderDual.ofDual h).1) x) (T s x) := by
  rfl

/-- Every `ruc` semigroup is right `ru`-continuous. -/
theorem IsRuc.isRightRuc {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)} (hT : IsRuc T) : IsRightRuc T :=
  fun s hs x ↦ (hT s hs x).1

/-- An operator family `(T s)_{s ≥ 0}` on `X` is *right order continuous* if `T (s + h) x →^o
T s x` as `h ↓ 0` for every `s ≥ 0` and `x : X`. -/
def IsRightOrderContinuous {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ x : X,
    OrderTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (s + (OrderDual.ofDual h).1) x) (T s x)

/-- Definitional unfolding of `IsRightOrderContinuous`. -/
lemma isRightOrderContinuous_def {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) :
    IsRightOrderContinuous T =
      (∀ s : ℝ, 0 ≤ s → ∀ x : X,
        OrderTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (s + (OrderDual.ofDual h).1) x) (T s x)) := by
  rfl

@[simp]
lemma isRightOrderContinuous_iff {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)} :
    IsRightOrderContinuous T ↔
      ∀ s : ℝ, 0 ≤ s → ∀ x : X,
        OrderTendsto (fun h : (Set.Ioi (0 : ℝ))ᵒᵈ ↦ T (s + (OrderDual.ofDual h).1) x) (T s x) := by
  rfl

/-- Every order-continuous semigroup is right order continuous. -/
theorem IsOrderContinuousSemigroup.isRightOrderContinuous {X : Type*} [AddCommGroup X]
    [PartialOrder X] [Module ℝ X] {T : ℝ → (X →ₗ[ℝ] X)} (hT : IsOrderContinuousSemigroup T) :
    IsRightOrderContinuous T :=
  fun s hs x ↦ (hT s hs x).1

/-- An operator family `(T s)_{s ≥ 0}` on `X` is *order bounded at zero* if for every `x : X` there
exists `ε > 0` such that `{T h x | h ∈ [0, ε]}` is order bounded. -/
def IsOrderBoundedAtZero {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) : Prop :=
  ∀ x : X, ∃ ε : ℝ, 0 < ε ∧
    BddBelow ((fun h : ℝ ↦ T h x) '' Set.Icc 0 ε) ∧
    BddAbove ((fun h : ℝ ↦ T h x) '' Set.Icc 0 ε)

/-- Definitional unfolding of `IsOrderBoundedAtZero`. -/
lemma isOrderBoundedAtZero_def {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) :
    IsOrderBoundedAtZero T =
      (∀ x : X, ∃ ε : ℝ, 0 < ε ∧
        BddBelow ((fun h : ℝ ↦ T h x) '' Set.Icc 0 ε) ∧
        BddAbove ((fun h : ℝ ↦ T h x) '' Set.Icc 0 ε)) := by
  rfl

@[simp]
lemma isOrderBoundedAtZero_iff {X : Type*} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)} :
    IsOrderBoundedAtZero T ↔
      ∀ x : X, ∃ ε : ℝ, 0 < ε ∧
        BddBelow ((fun h : ℝ ↦ T h x) '' Set.Icc 0 ε) ∧
        BddAbove ((fun h : ℝ ↦ T h x) '' Set.Icc 0 ε) := by
  rfl

/-- On an Archimedean OVS, every `ruc` semigroup is order continuous. -/
theorem IsRuc.isOrderContinuousSemigroup {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsArchimedeanOVS X]
    {T : ℝ → (X →ₗ[ℝ] X)} (hT : IsRuc T) : IsOrderContinuousSemigroup T :=
  fun s hs x ↦
    let ⟨hR, hL⟩ := hT s hs x
    ⟨let ⟨_, hu⟩ := hR; hu.orderTendsto_of_isArchimedeanOVS,
     fun hs_pos ↦ let ⟨_, hu⟩ := hL hs_pos; hu.orderTendsto_of_isArchimedeanOVS⟩

/-- Every semigroup on a directed OVS (`T 0 = id`) that is `ruc` at zero is order bounded at zero.
-/
theorem IsRucAtZero.isOrderBoundedAtZero {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [IsDirectedOrder X] [Module ℝ X] [PosSMulMono ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)} (hT : IsRucAtZero T) (hT0 : T 0 = LinearMap.id) :
    IsOrderBoundedAtZero T := by
  intro x
  obtain ⟨u, h₀, hmono, hbd⟩ := hT x
  have hu0 : 0 ≤ u := RuTendstoWith.nonneg ⟨h₀, hmono, hbd⟩
  obtain ⟨w, _, hwl, hwh⟩ := exists_nonneg_neg_le_le x
  let ε : ℝ := (OrderDual.ofDual (h₀ 0)).1
  refine ⟨ε, (OrderDual.ofDual (h₀ 0)).2, ⟨-(u + w), ?_⟩, ⟨u + w, ?_⟩⟩
  · rintro _ ⟨s, ⟨hs0, hsε⟩, rfl⟩
    dsimp only
    rcases hs0.eq_or_lt with rfl | hs_pos
    · rw [hT0, LinearMap.id_apply]
      exact (neg_le_neg (le_add_of_nonneg_left hu0)).trans hwl
    · obtain ⟨hlo, _⟩ := hbd 0 (OrderDual.toDual ⟨s, hs_pos⟩) (show s ≤ ε from hsε)
      dsimp only at hlo
      simp only [zero_add, Nat.cast_one, inv_one, one_smul] at hlo
      exact (neg_add u w).trans_le ((add_le_add hlo hwl).trans_eq (sub_add_cancel _ _))
  · rintro _ ⟨s, ⟨hs0, hsε⟩, rfl⟩
    dsimp only
    rcases hs0.eq_or_lt with rfl | hs_pos
    · rw [hT0, LinearMap.id_apply]
      exact hwh.trans (le_add_of_nonneg_left hu0)
    · obtain ⟨_, hhi⟩ := hbd 0 (OrderDual.toDual ⟨s, hs_pos⟩) (show s ≤ ε from hsε)
      dsimp only at hhi
      simp only [zero_add, Nat.cast_one, inv_one, one_smul] at hhi
      exact (sub_add_cancel (T s x) x).symm.trans_le (add_le_add hhi hwh)

/-- Every semigroup on a directed OVS (`T 0 = id`) that is order continuous at zero is order
bounded at zero. -/
theorem IsOrderContinuousAtZero.isOrderBoundedAtZero {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [IsDirectedOrder X] [Module ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)} (hT : IsOrderContinuousAtZero T) (hT0 : T 0 = LinearMap.id) :
    IsOrderBoundedAtZero T := by
  intro x
  obtain ⟨S, ⟨g₀, hg₀⟩, _, hSglb, hbound⟩ := hT x
  obtain ⟨h₀, hbd⟩ := hbound g₀ hg₀
  obtain ⟨w, _, hwl, hwh⟩ := exists_nonneg_neg_le_le x
  let ε : ℝ := (OrderDual.ofDual h₀).1
  refine ⟨ε, (OrderDual.ofDual h₀).2, ⟨-(g₀ + w), ?_⟩, ⟨g₀ + w, ?_⟩⟩
  · rintro _ ⟨s, ⟨hs0, hsε⟩, rfl⟩
    dsimp only
    rcases hs0.eq_or_lt with rfl | hs_pos
    · rw [hT0, LinearMap.id_apply]
      exact (neg_le_neg (le_add_of_nonneg_left (hSglb.1 hg₀))).trans hwl
    · obtain ⟨hlo, _⟩ := hbd (OrderDual.toDual ⟨s, hs_pos⟩) (show s ≤ ε from hsε)
      dsimp only at hlo
      exact (neg_add g₀ w).trans_le ((add_le_add hlo hwl).trans_eq (sub_add_cancel _ _))
  · rintro _ ⟨s, ⟨hs0, hsε⟩, rfl⟩
    dsimp only
    rcases hs0.eq_or_lt with rfl | hs_pos
    · rw [hT0, LinearMap.id_apply]
      exact hwh.trans (le_add_of_nonneg_left (hSglb.1 hg₀))
    · obtain ⟨_, hhi⟩ := hbd (OrderDual.toDual ⟨s, hs_pos⟩) (show s ≤ ε from hsε)
      dsimp only at hhi
      exact (sub_add_cancel (T s x) x).symm.trans_le (add_le_add hhi hwh)

end SemigroupDefs

/-! ### Localization Extension Helpers from `[0, ε]` to Compact Intervals `[0, M]` -/

section SemigroupLocalization

universe u

/-- Extending uniform symmetric-interval boundedness of a semigroup from `[0, ε]` (`ε > 0`) to any
compact interval `[0, M]`: if every `[-b, b]` (`b ≥ 0`) has `⋃ s ∈ [0, ε], T s '' [-b, b] ⊆ [-v, v]`
for some `v ≥ 0`, then the same holds on `[0, M]` for every `M : ℝ`. -/
theorem semigroup_Icc_uniform_extend {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] {T : ℝ → (X →ₗ[ℝ] X)}
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    {ε : ℝ} (hε : 0 < ε)
    (hloc : ∀ b : X, 0 ≤ b → ∃ v : X, 0 ≤ v ∧
      ∀ s ∈ Set.Icc 0 ε, ∀ y : X, -b ≤ y → y ≤ b → -v ≤ T s y ∧ T s y ≤ v)
    (M : ℝ) {b : X} (hb : 0 ≤ b) :
    ∃ v : X, 0 ≤ v ∧ ∀ s ∈ Set.Icc 0 M, ∀ y : X, -b ≤ y → y ≤ b → -v ≤ T s y ∧ T s y ≤ v := by
  have hstep : ∀ k : ℕ, ∃ v : X, 0 ≤ v ∧
      ∀ s ∈ Set.Icc 0 (((k + 1 : ℕ) : ℝ) * ε),
        ∀ y : X, -b ≤ y → y ≤ b → -v ≤ T s y ∧ T s y ≤ v := by
    intro k
    induction k with
    | zero =>
      obtain ⟨v, hv0, hv⟩ := hloc b hb
      exact ⟨v, hv0, fun s hs y hyl hyr ↦ hv s (by simpa using hs) y hyl hyr⟩
    | succ m ih =>
      obtain ⟨v_m, hvm0, hvm⟩ := ih
      obtain ⟨u, hu0, hu⟩ := hloc v_m hvm0
      refine ⟨v_m + u, add_nonneg hvm0 hu0, fun s ⟨hs0, hsle⟩ y hyl hyr ↦ ?_⟩
      rcases le_or_gt s (((m + 1 : ℕ) : ℝ) * ε) with hs_le | hs_gt
      · obtain ⟨hlo, hhi⟩ := hvm s ⟨hs0, hs_le⟩ y hyl hyr
        exact ⟨(neg_le_neg (le_add_of_nonneg_right hu0)).trans hlo,
          hhi.trans (le_add_of_nonneg_right hu0)⟩
      · have hsε_gt : 0 < s - ε := by
          have h1 : ε ≤ ((m + 1 : ℕ) : ℝ) * ε :=
            le_mul_of_one_le_left hε.le (by exact_mod_cast Nat.succ_pos m)
          linarith
        have hsε_le : s - ε ≤ ((m + 1 : ℕ) : ℝ) * ε := by
          have hEq : ((m + 1 + 1 : ℕ) : ℝ) * ε = ((m + 1 : ℕ) : ℝ) * ε + ε := by push_cast; ring
          linarith
        obtain ⟨hlo_m, hhi_m⟩ := hvm (s - ε) ⟨hsε_gt.le, hsε_le⟩ y hyl hyr
        obtain ⟨hlo_u, hhi_u⟩ := hu ε ⟨hε.le, le_rfl⟩ (T (s - ε) y) hlo_m hhi_m
        have hEq : T s y = T ε (T (s - ε) y) := by
          conv_lhs => rw [show s = ε + (s - ε) by ring, hTadd hε.le hsε_gt.le, LinearMap.comp_apply]
        rw [hEq]
        exact ⟨(neg_le_neg (le_add_of_nonneg_left hvm0)).trans hlo_u,
          hhi_u.trans (le_add_of_nonneg_left hvm0)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
  have hMN : M ≤ ((N + 1 : ℕ) : ℝ) * ε :=
    ((div_lt_iff₀ hε).mp (hN.trans (by push_cast; linarith))).le
  obtain ⟨v, hv0, hv⟩ := hstep N
  exact ⟨v, hv0, fun s ⟨hs0, hsM⟩ y hyl hyr ↦ hv s ⟨hs0, hsM.trans hMN⟩ y hyl hyr⟩

/-- Collective `[0, M]` order-continuity preservation of an operator family `(T s)_{s ≥ 0}`:
every order-null net indexed in the universe `u` of `X` admits a decreasing net `g ↓ 0` in `X`
controlling `± T s (x α)` eventually in `α` and uniformly for `s ∈ [0, M]`. -/
def IsUniformlyOrderContinuousOn {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) (M : ℝ) : Prop :=
  ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X),
    OrderTendsto x 0 →
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirectedOrder Λ) (g : Λ → X),
      VectorLattice.TendstoDown g 0 ∧
      ∀ β : Λ, ∃ α₀ : Γ, ∀ α ≥ α₀, ∀ s ∈ Set.Icc 0 M, -(g β) ≤ T s (x α) ∧ T s (x α) ≤ g β

/-- Definitional unfolding of `IsUniformlyOrderContinuousOn`. -/
lemma isUniformlyOrderContinuousOn_def {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (T : ℝ → (X →ₗ[ℝ] X)) (M : ℝ) :
    IsUniformlyOrderContinuousOn T M =
      (∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X),
        OrderTendsto x 0 →
        ∃ (Λ : Type u) (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirectedOrder Λ) (g : Λ → X),
          VectorLattice.TendstoDown g 0 ∧
          ∀ β : Λ, ∃ α₀ : Γ, ∀ α ≥ α₀, ∀ s ∈ Set.Icc 0 M,
            -(g β) ≤ T s (x α) ∧ T s (x α) ≤ g β) := by
  rfl

@[simp]
lemma isUniformlyOrderContinuousOn_iff {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)} {M : ℝ} :
    IsUniformlyOrderContinuousOn T M ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X),
        OrderTendsto x 0 →
        ∃ (Λ : Type u) (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirectedOrder Λ) (g : Λ → X),
          VectorLattice.TendstoDown g 0 ∧
          ∀ β : Λ, ∃ α₀ : Γ, ∀ α ≥ α₀, ∀ s ∈ Set.Icc 0 M,
            -(g β) ≤ T s (x α) ∧ T s (x α) ≤ g β := by
  rfl

private structure KelleySemigroupIndex {X : Type u} (S : Set X) (P : ↥S → X → Prop) : Type u where
  bound : ↥S
  val : X
  mem : P bound val

/-- Universe-polymorphic Kelley lift for `IsUniformlyOrderContinuousOn`: if `T` is collectively
order continuous on `[0, M]` for nets in the universe of `X`, the same conclusion holds for every
order-null net indexed in *any* universe `w`. -/
theorem IsUniformlyOrderContinuousOn.of_orderTendsto.{u', w} {X : Type u'} {Γ : Type w}
    [Preorder Γ] [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X]
    {T : ℝ → (X →ₗ[ℝ] X)} {M : ℝ} (hT : IsUniformlyOrderContinuousOn T M)
    {x : Γ → X} (hx : OrderTendsto x 0) :
    ∃ (Λ : Type u') (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirectedOrder Λ) (g : Λ → X),
      VectorLattice.TendstoDown g 0 ∧
      ∀ β : Λ, ∃ α₀ : Γ, ∀ α ≥ α₀, ∀ s ∈ Set.Icc 0 M, -(g β) ≤ T s (x α) ∧ T s (x α) ≤ g β := by
  obtain ⟨S, ⟨s₀, hs₀⟩, hdir, hSglb, hSbound⟩ := hx
  let α₀ : ↥S → Γ := fun s ↦ (hSbound s.1 s.2).choose
  have hα₀ : ∀ s : ↥S, ∀ α ≥ α₀ s, -s.1 ≤ x α - 0 ∧ x α - 0 ≤ s.1 :=
    fun s ↦ (hSbound s.1 s.2).choose_spec
  let Δ : Type u' := KelleySemigroupIndex S (fun s e ↦ ∃ α : Γ, α₀ s ≤ α ∧ x α = e)
  let _ : Preorder Δ :=
    { le := fun δ₁ δ₂ ↦ δ₂.bound.1 ≤ δ₁.bound.1
      le_refl := fun _ ↦ le_rfl
      le_trans := fun _ _ _ h₁ h₂ ↦ h₂.trans h₁ }
  have hneΔ : Nonempty Δ := ⟨⟨⟨s₀, hs₀⟩, x (α₀ ⟨s₀, hs₀⟩), α₀ ⟨s₀, hs₀⟩, le_rfl, rfl⟩⟩
  have hdirΔ : IsDirectedOrder Δ := ⟨fun δ₁ δ₂ ↦ by
    obtain ⟨s₃, hs₃, h₁, h₂⟩ := hdir _ δ₁.bound.2 _ δ₂.bound.2
    exact ⟨⟨⟨s₃, hs₃⟩, x (α₀ ⟨s₃, hs₃⟩), α₀ ⟨s₃, hs₃⟩, le_rfl, rfl⟩, h₁, h₂⟩⟩
  let y : Δ → X := fun δ ↦ δ.val
  have hy : OrderTendsto y 0 := by
    refine ⟨S, ⟨s₀, hs₀⟩, hdir, hSglb, fun s hs ↦ ?_⟩
    refine ⟨⟨⟨s, hs⟩, x (α₀ ⟨s, hs⟩), α₀ ⟨s, hs⟩, le_rfl, rfl⟩, fun δ hδ ↦ ?_⟩
    obtain ⟨α, hα, hEq⟩ := δ.mem
    have hbd := hEq ▸ hα₀ δ.bound α hα
    exact ⟨(neg_le_neg hδ).trans hbd.1, hbd.2.trans hδ⟩
  obtain ⟨Λ, _, _, _, g, hg, hTbound⟩ := hT y hy
  refine ⟨Λ, ‹_›, ‹_›, ‹_›, g, hg, fun β ↦ ?_⟩
  obtain ⟨δ₀, hδ₀⟩ := hTbound β
  exact ⟨α₀ δ₀.bound, fun α hα s hs ↦
    hδ₀ ⟨δ₀.bound, x α, α, hα, rfl⟩ le_rfl s hs⟩

private theorem tendstoDown_add_prod {Λ₁ Λ₂ X : Type*} [Preorder Λ₁] [Preorder Λ₂]
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
    {g₁ : Λ₁ → X} {g₂ : Λ₂ → X}
    (hg₁ : VectorLattice.TendstoDown g₁ 0) (hg₂ : VectorLattice.TendstoDown g₂ 0) :
    VectorLattice.TendstoDown (fun p : Λ₁ × Λ₂ ↦ g₁ p.1 + g₂ p.2) 0 := by
  refine VectorLattice.tendstoDown_iff.mpr
    ⟨fun _ _ h ↦ add_le_add (hg₁.antitone h.1) (hg₂.antitone h.2), ⟨?_, fun w hw ↦ ?_⟩⟩
  · rintro _ ⟨p, rfl⟩
    exact add_nonneg (hg₁.isGLB.1 ⟨p.1, rfl⟩) (hg₂.isGLB.1 ⟨p.2, rfl⟩)
  · have h₁ : ∀ β₂ : Λ₂, w - g₂ β₂ ≤ 0 := fun β₂ ↦
      hg₁.isGLB.2 (by rintro _ ⟨β₁, rfl⟩; exact sub_le_iff_le_add.mpr (hw ⟨(β₁, β₂), rfl⟩))
    exact hg₂.isGLB.2 (by rintro _ ⟨β₂, rfl⟩; exact sub_nonpos.mp (h₁ β₂))

private structure FstIcc (Γ : Type u) (a b : ℝ) : Type u where
  fst : Γ
  snd : Set.Icc a b

/-- Extending collective uniform order-continuity preservation of a semigroup from `[0, ε]`
(`ε > 0`) to any compact interval `[0, M]` (`M : ℝ`). -/
theorem IsUniformlyOrderContinuousOn.semigroup_extend {X : Type u} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] {T : ℝ → (X →ₗ[ℝ] X)}
    (hTadd : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
    {ε : ℝ} (hε : 0 < ε) (hloc : IsUniformlyOrderContinuousOn T ε) (M : ℝ) :
    IsUniformlyOrderContinuousOn T M := by
  have hstep : ∀ k : ℕ, IsUniformlyOrderContinuousOn T ((k : ℝ) * ε) := fun k ↦ by
    induction k with
    | zero =>
      intro Γ _ _ _ x hx
      rw [Nat.cast_zero, zero_mul]
      obtain ⟨Λ, _, _, _, g, hg, hb⟩ := hloc x hx
      exact ⟨Λ, ‹_›, ‹_›, ‹_›, g, hg, fun β ↦
        let ⟨α₀, hα₀⟩ := hb β
        ⟨α₀, fun α hα s hs ↦ hα₀ α hα s ⟨hs.1, hs.2.trans hε.le⟩⟩⟩
    | succ m ih =>
      intro Γ _ _ _ x hx
      obtain ⟨Λ₁, _, _, _, g₁, hg₁, hbd₁⟩ := ih x hx
      let hmε : 0 ≤ (m : ℝ) * ε := mul_nonneg (Nat.cast_nonneg m) hε.le
      let Γ' : Type u := FstIcc Γ 0 ((m : ℝ) * ε)
      let _ : Preorder Γ' := Preorder.lift FstIcc.fst
      let y : Γ' → X := fun p ↦ T p.snd.1 (x p.fst)
      have hy : OrderTendsto y 0 := by
        refine OrderTendsto.of_net g₁ hg₁ fun β₁ ↦ ?_
        obtain ⟨α₁, hα₁⟩ := hbd₁ β₁
        refine ⟨⟨α₁, ⟨0, le_rfl, hmε⟩⟩, fun p hp ↦ ?_⟩
        simpa [y, sub_zero] using hα₁ p.fst hp p.snd.1 p.snd.2
      obtain ⟨Λ₂, _, _, _, g₂, hg₂, hbd₂⟩ := hloc.of_orderTendsto hy
      have hdirProd : IsDirectedOrder (Λ₁ × Λ₂) := ⟨fun p q ↦ by
        obtain ⟨a, ha1, ha2⟩ := exists_ge_ge p.1 q.1
        obtain ⟨b, hb1, hb2⟩ := exists_ge_ge p.2 q.2
        exact ⟨(a, b), ⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩⟩
      refine ⟨Λ₁ × Λ₂, inferInstance, inferInstance, hdirProd,
        fun p ↦ g₁ p.1 + g₂ p.2, tendstoDown_add_prod hg₁ hg₂, fun p ↦ ?_⟩
      obtain ⟨α₁, hα₁⟩ := hbd₁ p.1
      obtain ⟨p₂, hp₂⟩ := hbd₂ p.2
      obtain ⟨α₀, hα₀1, hα₀2⟩ := exists_ge_ge α₁ p₂.fst
      refine ⟨α₀, fun α hα s ⟨hs0, hs_le⟩ ↦ ?_⟩
      rcases le_or_gt s ((m : ℝ) * ε) with hsm | hsm
      · obtain ⟨hlo, hhi⟩ := hα₁ α (hα₀1.trans hα) s ⟨hs0, hsm⟩
        have hg2_nn : 0 ≤ g₂ p.2 := hg₂.isGLB.1 ⟨p.2, rfl⟩
        exact ⟨(neg_le_neg (le_add_of_nonneg_right hg2_nn)).trans hlo,
          hhi.trans (le_add_of_nonneg_right hg2_nn)⟩
      · have ht0 : 0 ≤ s - (m : ℝ) * ε := sub_nonneg.mpr hsm.le
        have htε : s - (m : ℝ) * ε ≤ ε := by
          have hEq : ((m + 1 : ℕ) : ℝ) * ε = (m : ℝ) * ε + ε := by push_cast; ring
          linarith
        have hEq : T s (x α) = T (s - (m : ℝ) * ε) (y ⟨α, ⟨(m : ℝ) * ε, hmε, le_rfl⟩⟩) := by
          dsimp [y]
          rw [← LinearMap.comp_apply, ← hTadd ht0 hmε, sub_add_cancel]
        obtain ⟨hlo, hhi⟩ :=
          hp₂ ⟨α, ⟨(m : ℝ) * ε, hmε, le_rfl⟩⟩ (hα₀2.trans hα) (s - (m : ℝ) * ε) ⟨ht0, htε⟩
        have hg1_nn : 0 ≤ g₁ p.1 := hg₁.isGLB.1 ⟨p.1, rfl⟩
        rw [hEq]
        exact ⟨(neg_le_neg (le_add_of_nonneg_left hg1_nn)).trans hlo,
          hhi.trans (le_add_of_nonneg_left hg1_nn)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
  have hMN : M ≤ (N : ℝ) * ε := ((div_lt_iff₀ hε).mp hN).le
  intro Γ _ _ _ x hx
  obtain ⟨Λ, _, _, _, g, hg, hb⟩ := hstep N x hx
  exact ⟨Λ, ‹_›, ‹_›, ‹_›, g, hg, fun β ↦
    let ⟨α₀, hα₀⟩ := hb β
    ⟨α₀, fun α hα s ⟨hs0, hsM⟩ ↦ hα₀ α hα s ⟨hs0, hsM.trans hMN⟩⟩⟩

end SemigroupLocalization

/-! ### Strongly Continuous Semigroup and Closed-Cone Bridges -/

section SemigroupLinearBridge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- View a strongly continuous semigroup `S` as the `ℝ`-indexed family of `ℝ`-linear maps
`s ↦ (S.realOperator s).toLinearMap` for compatibility with ordered-vector-space semigroup
predicates. -/
def toRealLinearSemigroup (S : StronglyContinuousSemigroup X) (s : ℝ) : X →ₗ[ℝ] X :=
  (S.realOperator s).toLinearMap

/-- Definitional unfolding of `toRealLinearSemigroup`. -/
theorem toRealLinearSemigroup_def (S : StronglyContinuousSemigroup X) (s : ℝ) :
    toRealLinearSemigroup S s = (S.realOperator s).toLinearMap := by
  rfl

@[simp]
theorem toRealLinearSemigroup_apply (S : StronglyContinuousSemigroup X) (s : ℝ) (x : X) :
    toRealLinearSemigroup S s x = S.realOperator s x := by
  rfl

@[simp]
theorem toRealLinearSemigroup_zero (S : StronglyContinuousSemigroup X) :
    toRealLinearSemigroup S 0 = LinearMap.id := by
  ext x
  simp [toRealLinearSemigroup_apply]

/-- The linear-map semigroup law for `toRealLinearSemigroup S` on `0 ≤ s, t`. -/
theorem toRealLinearSemigroup_add (S : StronglyContinuousSemigroup X) ⦃s t : ℝ⦄
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    toRealLinearSemigroup S (s + t) =
      (toRealLinearSemigroup S s).comp (toRealLinearSemigroup S t) := by
  ext x
  simpa [toRealLinearSemigroup_apply] using S.realOperator_add_apply s t hs ht x

end SemigroupLinearBridge

section ClosedConeResolvent

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- In an ordered Banach space with a norm-closed positive cone, the Laplace-transform resolvent
`S.resolvent` of a positive `C₀`-semigroup maps nonnegative vectors to nonnegative vectors. -/
theorem resolvent_nonneg_of_pos [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (S : StronglyContinuousSemigroup X)
    (hpos : ∀ s : ℝ, 0 ≤ s → ∀ x : X, 0 ≤ x → 0 ≤ S.realOperator s x)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) (lambda : ℝ) (hlam : ω < lambda)
    {x : X} (hx : 0 ≤ x) :
    0 ≤ S.resolvent hb lambda hlam x := by
  suffices CompleteSpace X → 0 ≤ S.resolvent hb lambda hlam x from this inferInstance
  intro _
  rw [S.resolvent_apply]
  refine MeasureTheory.setIntegral_nonneg_closedCone hclosed measurableSet_Ioi fun t ht ↦ ?_
  exact smul_nonneg (Real.exp_pos _).le (hpos t (Set.mem_Ioi.mp ht).le x hx)

/-- The Laplace-transform resolvent `S.resolvent` commutes with every semigroup operator
`S.realOperator s` (`s : ℝ`). -/
theorem resolvent_commute_realOperator (S : StronglyContinuousSemigroup X) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (lambda : ℝ) (hlam : ω < lambda) (s : ℝ) (x : X) :
    S.realOperator s (S.resolvent hb lambda hlam x) =
      S.resolvent hb lambda hlam (S.realOperator s x) := by
  rw [S.resolvent_apply, S.resolvent_apply]
  rw [← ContinuousLinearMap.integral_comp_comm _
    (S.integrableOn_resolvent_integrand hb lambda hlam x).integrable]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  rw [ContinuousLinearMap.map_smul]
  rcases le_or_gt 0 s with hs | hs
  · rw [← S.realOperator_add_apply s t hs ht0, add_comm s t,
      S.realOperator_add_apply t s ht0 hs]
  · rw [S.realOperator_of_nonpos_apply hs.le, S.realOperator_of_nonpos_apply hs.le]

/-- Orbit integral formula for vectors in the generator domain of a `C₀`-semigroup:
`S(s) x = x + ∫₀ˢ S(u) (A x) du` for all `s ≥ 0`. -/
theorem realOperator_eq_add_integral_map_generator (S : StronglyContinuousSemigroup X)
    (x : S.domain) {s : ℝ} (hs : 0 ≤ s) :
    S.realOperator s (x : X) = (x : X) + ∫ u in (0 : ℝ)..s,
      S.realOperator u (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) := by
  let z : X := S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩
  have hzint : IntervalIntegrable (fun u : ℝ ↦ S.realOperator u z)
      MeasureTheory.volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le hs] using
      (S.realOperator_continuousOn_Ici z).mono (fun _ (hu : _ ∈ Set.Icc 0 s) ↦ hu.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
    ((S.realOperator_continuousOn_Ici x).mono Set.Icc_subset_Ici_self)
    (fun u hu ↦ (S.realOperator_hasDerivWithinAt_map_generator x hu.1.le).mono
      Set.Ioi_subset_Ici_self) hzint
  rw [hftc, S.realOperator_zero_apply]
  abel

end ClosedConeResolvent

section ScaledTsum

/-- Given a sequence `(v n)` of nonnegative vectors in an ordered Banach space `X` with a closed
positive cone, the norm-convergent series `∑' n, (2 ^ (n + 1) * (‖v n‖ + 1))⁻¹ • v n` yields a
nonnegative common majorant dominating each rescaled term. -/
theorem exists_tsum_scaled_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    (hclosed : IsClosed {x : X | 0 ≤ x}) {v : ℕ → X} (hv : ∀ n : ℕ, 0 ≤ v n) :
    ∃ s : X, 0 ≤ s ∧
      ∀ n : ℕ, (((2 : ℝ) ^ (n + 1) * (‖v n‖ + 1))⁻¹ : ℝ) • v n ≤ s := by
  let term : ℕ → X := fun n ↦ (((2 : ℝ) ^ (n + 1) * (‖v n‖ + 1))⁻¹ : ℝ) • v n
  have hc_pos : ∀ n : ℕ, (0 : ℝ) < (2 : ℝ) ^ (n + 1) * (‖v n‖ + 1) := fun n ↦ by positivity
  have hterm_nn : ∀ n : ℕ, 0 ≤ term n := fun n ↦
    smul_nonneg (inv_nonneg.mpr (hc_pos n).le) (hv n)
  have hsummable : Summable term := by
    refine Summable.of_norm_bounded summable_geometric_two fun n ↦ ?_
    dsimp only [term]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hc_pos n))]
    have hdiv : ‖v n‖ / (‖v n‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc ((2 : ℝ) ^ (n + 1) * (‖v n‖ + 1))⁻¹ * ‖v n‖
        = ((2 : ℝ) ^ (n + 1))⁻¹ * (‖v n‖ / (‖v n‖ + 1)) := by field_simp
      _ ≤ ((2 : ℝ) ^ (n + 1))⁻¹ * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ n := by
          rw [mul_one, one_div, inv_pow, pow_succ]
          have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          exact inv_anti₀ hpow (by linarith)
  let s : X := ∑' n, term n
  refine ⟨s, hclosed.mem_of_tendsto hsummable.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦ hterm_nn k), fun n ↦ ?_⟩
  have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + n + 1), term k - term n)
      atTop (𝓝 (s - term n)) :=
    (hsummable.hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat (n + 1))).sub tendsto_const_nhds
  have hmem : ∀ N : ℕ,
      ∑ k ∈ Finset.range (N + n + 1), term k - term n ∈ {z : X | 0 ≤ z} := fun N ↦ by
    change 0 ≤ _
    have hmem_n : n ∈ Finset.range (N + n + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem_n, add_sub_cancel_left]
    exact Finset.sum_nonneg fun k _ ↦ hterm_nn k
  exact sub_nonneg.mp (hclosed.mem_of_tendsto hlim (Eventually.of_forall hmem))

end ScaledTsum

end Papers.arxiv_2412_21074
