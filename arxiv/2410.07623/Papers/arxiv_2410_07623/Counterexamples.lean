module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn, "Projections in an order
   unit space and orthogonality", arXiv:2410.07623, https://arxiv.org/abs/2410.07623. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2410_07623.AdjunctionProjections

/-!
# Counterexamples to Unguarded Statements in `arXiv:2410.07623`

This module provides compiling counterexamples on genuine order-unit spaces for all four
statement discrepancies documented in `README.md#formalization-notes`:

- `Papers.arxiv_2410_07623.erratum_oup_missing_le_unit`: in `(ℝ, 1)`, `u = 2` satisfies
  `0 ≤ u`, `u ≠ 0`, `u ≠ 1`, and `HasOrderUnitProperty ℝ u`, yet fails `u ≤ 1`, `‖u‖ = 1`,
  `‖‖(1 : ℝ)‖ • (1 - u) + 1‖ = ‖(1 : ℝ)‖`, and `u ∈ unitPos ℝ`.
- `Papers.arxiv_2410_07623.erratum_orderIdealSum_not_closed_without_completeSpace`: in the
  incomplete order-unit subspace `erratum2Subspace ⊆ WithLp ∞ ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))`,
  `erratum2Proj = ((1, 0))` is an order projection on `unitOrderSphere` whose sum ideal `[u]` is
  not norm-closed.
- `Papers.arxiv_2410_07623.erratum_remark_sum_converse_false`: in the 4-dimensional order-unit
  subspace `erratum3Subspace ⊆ WithLp ∞ (Fin 6 → ℝ)`, `erratum3U = erratum3V + erratum3W` is an
  order projection on `unitOrderSphere` with `erratum3V, erratum3W ∈ unitOrderSphere` and
  `erratum3V ⊥∞ᵉ erratum3W`, yet neither `erratum3V` nor `erratum3W` is an order projection.
- `Papers.arxiv_2410_07623.erratum_remark_adjunction_not_order_unit`: in `AdjunctionSpace ℝ`,
  `u = ⟨2⁻¹, 2⁻¹⟩` satisfies `‖u.snd‖ = 2⁻¹` and has the order unit property, yet is not an order
  unit (`⟨0, -1⟩` is not dominated by `r • u` for any `r : ℝ`).

## Main declarations

- `Papers.arxiv_2410_07623.erratum_oup_missing_le_unit`
- `Papers.arxiv_2410_07623.erratum2Subspace`, `Papers.arxiv_2410_07623.erratum2Unit`,
  `Papers.arxiv_2410_07623.erratum2Proj`,
  `Papers.arxiv_2410_07623.erratum_orderIdealSum_not_closed_without_completeSpace`
- `Papers.arxiv_2410_07623.erratum3VVec`, `Papers.arxiv_2410_07623.erratum3WVec`,
  `Papers.arxiv_2410_07623.erratum3QVec`, `Papers.arxiv_2410_07623.erratum3HVec`,
  `Papers.arxiv_2410_07623.erratum3Subspace`, `Papers.arxiv_2410_07623.erratum3_unit_eq`,
  `Papers.arxiv_2410_07623.erratum3Unit`, `Papers.arxiv_2410_07623.erratum3V`,
  `Papers.arxiv_2410_07623.erratum3W`, `Papers.arxiv_2410_07623.erratum3U`,
  `Papers.arxiv_2410_07623.erratum3H`,
  `Papers.arxiv_2410_07623.erratum_remark_sum_converse_false`
- `Papers.arxiv_2410_07623.erratum_remark_adjunction_not_order_unit`

## Source correspondence

- Counterexamples for `OUP-ortho.tex`:
  - Erratum 1 (Thm. `\ref{oup}`, Lem. `\ref{oupl}`, Sec. 1 Rem. 2): `erratum_oup_missing_le_unit`
  - Erratum 2 (Sec. 4 Rem. 1): `erratum_orderIdealSum_not_closed_without_completeSpace`
  - Erratum 3 (Sec. 4 Rem. 2): `erratum_remark_sum_converse_false`
  - Erratum 4 (Sec. 5 Rem. 2): `erratum_remark_adjunction_not_order_unit`

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology PaperLib.OrderUnitSpace
open scoped BoundedContinuousFunction ENNReal NNReal PaperLib.OrderUnitSpace

namespace Papers.arxiv_2410_07623

/-! ### Auxiliary Local Order and Order-Unit Instances -/

/-- Pointwise partial order lifted to `WithLp p V`. -/
local instance instPartialOrderWithLpCounterexample {p : ℝ≥0∞} {V : Type*} [PartialOrder V] :
    PartialOrder (WithLp p V) :=
  PartialOrder.lift WithLp.ofLp (WithLp.ofLp_injective p)

@[local simp]
private theorem withLp_le_iff {p : ℝ≥0∞} {V : Type*} [PartialOrder V] (x y : WithLp p V) :
    x ≤ y ↔ x.ofLp ≤ y.ofLp := Iff.rfl

/-- Translation-invariant ordered additive monoid structure on `WithLp p V`. -/
local instance instIsOrderedAddMonoidWithLpCounterexample {p : ℝ≥0∞} {V : Type*}
    [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] :
    IsOrderedAddMonoid (WithLp p V) where
  add_le_add_left a b h c := _root_.add_le_add_left (show a.ofLp ≤ b.ofLp from h) c.ofLp

/-- Positive scalar monotonicity on `WithLp p V`. -/
local instance instPosSMulMonoWithLpCounterexample {p : ℝ≥0∞} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [PartialOrder V] [PosSMulMono ℝ V] : PosSMulMono ℝ (WithLp p V) where
  smul_le_smul_of_nonneg_left _ hr x _ hxy :=
    smul_le_smul_of_nonneg_left (b₁ := x.ofLp) hxy hr

/-- Ordered real module structure on `WithLp p V`. -/
local instance instIsOrderedModuleWithLpCounterexample {p : ℝ≥0∞} {V : Type*} [AddCommGroup V]
    [Module ℝ V] [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] :
    IsOrderedModule ℝ (WithLp p V) where
  toPosSMulMono := instPosSMulMonoWithLpCounterexample
  toSMulPosMono := PosSMulMono.toSMulPosMono

/-- Positive scalar monotonicity on `Submodule ℝ W`. -/
local instance instPosSMulMonoSubmoduleCounterexample {W : Type*} [AddCommGroup W] [Module ℝ W]
    [PartialOrder W] [PosSMulMono ℝ W] (S : Submodule ℝ W) : PosSMulMono ℝ S where
  smul_le_smul_of_nonneg_left _ hr x _ hxy :=
    smul_le_smul_of_nonneg_left (b₁ := (x : W)) hxy hr

/-- Ordered real module structure on `Submodule ℝ W`. -/
local instance instIsOrderedModuleSubmoduleCounterexample {W : Type*} [AddCommGroup W]
    [Module ℝ W] [PartialOrder W] [IsOrderedAddMonoid W] [IsOrderedModule ℝ W]
    (S : Submodule ℝ W) : IsOrderedModule ℝ S where
  toPosSMulMono := instPosSMulMonoSubmoduleCounterexample S
  toSMulPosMono := PosSMulMono.toSMulPosMono

/-- Pointwise ordered additive monoid structure on `A × B`. -/
local instance instIsOrderedAddMonoidProdCounterexample {A B : Type*} [AddCommMonoid A]
    [PartialOrder A] [IsOrderedAddMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] : IsOrderedAddMonoid (A × B) where
  add_le_add_left _ _ h c := ⟨_root_.add_le_add_left h.1 c.1, _root_.add_le_add_left h.2 c.2⟩

/-- Positive scalar monotonicity on `A × B`. -/
local instance instPosSMulMonoProdCounterexample {A B : Type*} [AddCommMonoid A] [Module ℝ A]
    [PartialOrder A] [PosSMulMono ℝ A] [AddCommMonoid B] [Module ℝ B] [PartialOrder B]
    [PosSMulMono ℝ B] : PosSMulMono ℝ (A × B) where
  smul_le_smul_of_nonneg_left _ hr _ _ hxy :=
    ⟨smul_le_smul_of_nonneg_left hxy.1 hr, smul_le_smul_of_nonneg_left hxy.2 hr⟩

/-- Ordered real module structure on `A × B`. -/
local instance instIsOrderedModuleProdCounterexample {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [PartialOrder A] [IsOrderedAddMonoid A] [IsOrderedModule ℝ A] [AddCommGroup B] [Module ℝ B]
    [PartialOrder B] [IsOrderedAddMonoid B] [IsOrderedModule ℝ B] :
    IsOrderedModule ℝ (A × B) where
  toPosSMulMono := instPosSMulMonoProdCounterexample
  toSMulPosMono := PosSMulMono.toSMulPosMono

/-- Order-unit space structure on `WithLp ∞ (A × B)` induced by `(eA, eB)`. -/
local instance instIsOrderUnitSpaceWithLpProdCounterexample {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [PartialOrder A] [IsOrderedAddMonoid A]
    [IsOrderedModule ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [PartialOrder B]
    [IsOrderedAddMonoid B] [IsOrderedModule ℝ B] {eA : A} {eB : B}
    [IsOrderUnitSpace A eA] [IsOrderUnitSpace B eB] :
    IsOrderUnitSpace (WithLp ∞ (A × B)) (WithLp.toLp ∞ (eA, eB)) where
  unit_nonneg := ⟨IsOrderUnitSpace.unit_nonneg (e := eA), IsOrderUnitSpace.unit_nonneg (e := eB)⟩
  norm_le_iff v {r} hr := by
    rw [WithLp.prod_norm_eq_sup, sup_le_iff,
      IsOrderUnitSpace.norm_le_iff (e := eA) v.fst hr,
      IsOrderUnitSpace.norm_le_iff (e := eB) v.snd hr,
      withLp_le_iff, withLp_le_iff]
    simp only [Prod.le_def, WithLp.ofLp_neg, WithLp.ofLp_smul,
      Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd]
    tauto

/-- Order-unit space structure on `WithLp ∞ (ι → ℝ)` for a finite index type `ι`. -/
local instance instIsOrderUnitSpacePiLpCounterexample {ι : Type*} [Fintype ι] :
    IsOrderUnitSpace (WithLp ∞ (ι → ℝ)) (WithLp.toLp ∞ (fun _ : ι ↦ (1 : ℝ))) where
  unit_nonneg _ := zero_le_one
  norm_le_iff v {r} hr := by
    rw [← PiLp.norm_ofLp v, pi_norm_le_iff_of_nonneg hr]
    simp only [Real.norm_eq_abs, abs_le, withLp_le_iff, Pi.le_def, WithLp.ofLp_neg,
      WithLp.ofLp_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩

/-- Positive scalar monotonicity on `α →ᵇ ℝ`. -/
local instance instPosSMulMonoBoundedContinuousFunctionCounterexample {α : Type*}
    [TopologicalSpace α] : PosSMulMono ℝ (α →ᵇ ℝ) where
  smul_le_smul_of_nonneg_left _ hr _ _ hxy x := mul_le_mul_of_nonneg_left (hxy x) hr

/-- Ordered real module structure on `α →ᵇ ℝ`. -/
local instance instIsOrderedModuleBoundedContinuousFunctionCounterexample {α : Type*}
    [TopologicalSpace α] : IsOrderedModule ℝ (α →ᵇ ℝ) where
  toPosSMulMono := instPosSMulMonoBoundedContinuousFunctionCounterexample
  toSMulPosMono := PosSMulMono.toSMulPosMono

/-- Order-unit space structure on `α →ᵇ ℝ` with constant unit `1`. -/
local instance instIsOrderUnitSpaceBoundedContinuousFunctionCounterexample {α : Type*}
    [TopologicalSpace α] : IsOrderUnitSpace (α →ᵇ ℝ) (1 : α →ᵇ ℝ) where
  unit_nonneg _ := zero_le_one
  norm_le_iff f {r} hr := by
    rw [BoundedContinuousFunction.norm_le hr]
    change (∀ x, ‖f x‖ ≤ r) ↔
      (∀ x, (-(r • (1 : α →ᵇ ℝ))) x ≤ f x) ∧ (∀ x, f x ≤ (r • (1 : α →ᵇ ℝ)) x)
    simp only [Real.norm_eq_abs, abs_le, neg_apply, smul_apply, one_apply, smul_eq_mul, mul_one]
    exact ⟨fun h ↦ ⟨fun x ↦ (h x).1, fun x ↦ (h x).2⟩, fun ⟨h1, h2⟩ x ↦ ⟨h1 x, h2 x⟩⟩

private lemma prodLp_fst_hasOrderUnitProperty {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [PartialOrder A] [IsOrderedAddMonoid A] [IsOrderedModule ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [PartialOrder B]
    {eA : A} [IsOrderUnitSpace A eA] :
    HasOrderUnitProperty (WithLp ∞ (A × B)) (WithLp.toLp ∞ (eA, (0 : B))) := by
  refine ⟨⟨IsOrderUnitSpace.unit_nonneg (e := eA), le_rfl⟩, fun v r hlo hhi ↦ ?_⟩
  rw [withLp_le_iff, Prod.le_def] at hlo hhi
  simp only [WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.fst_neg, Prod.snd_neg,
    Prod.smul_fst, Prod.smul_snd, smul_zero, neg_zero] at hlo hhi
  have hvsnd : v.snd = 0 := le_antisymm hhi.2 hlo.2
  have hvsnd' : v.ofLp.2 = 0 := hvsnd
  have hvnorm : ‖v‖ = ‖v.fst‖ := by
    rw [WithLp.prod_norm_eq_sup, hvsnd, norm_zero, sup_eq_left.mpr (norm_nonneg v.fst)]
  rw [withLp_le_iff, withLp_le_iff, Prod.le_def, Prod.le_def]
  simp only [WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.fst_neg, Prod.snd_neg,
    Prod.smul_fst, Prod.smul_snd, smul_zero, neg_zero, hvnorm]
  rw [hvsnd']
  exact ⟨⟨neg_norm_smul_unit_le (e := eA) v.fst, le_rfl⟩,
    ⟨le_norm_smul_unit (e := eA) v.fst, le_rfl⟩⟩

private lemma prodLp_snd_hasOrderUnitProperty {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [PartialOrder A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [PartialOrder B] [IsOrderedAddMonoid B]
    [IsOrderedModule ℝ B] {eB : B} [IsOrderUnitSpace B eB] :
    HasOrderUnitProperty (WithLp ∞ (A × B)) (WithLp.toLp ∞ ((0 : A), eB)) := by
  refine ⟨⟨le_rfl, IsOrderUnitSpace.unit_nonneg (e := eB)⟩, fun v r hlo hhi ↦ ?_⟩
  rw [withLp_le_iff, Prod.le_def] at hlo hhi
  simp only [WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.fst_neg, Prod.snd_neg,
    Prod.smul_fst, Prod.smul_snd, smul_zero, neg_zero] at hlo hhi
  have hvfst : v.fst = 0 := le_antisymm hhi.1 hlo.1
  have hvfst' : v.ofLp.1 = 0 := hvfst
  have hvnorm : ‖v‖ = ‖v.snd‖ := by
    rw [WithLp.prod_norm_eq_sup, hvfst, norm_zero, sup_eq_right.mpr (norm_nonneg v.snd)]
  rw [withLp_le_iff, withLp_le_iff, Prod.le_def, Prod.le_def]
  simp only [WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.fst_neg, Prod.snd_neg,
    Prod.smul_fst, Prod.smul_snd, smul_zero, neg_zero, hvnorm]
  rw [hvfst']
  exact ⟨⟨le_rfl, neg_norm_smul_unit_le (e := eB) v.snd⟩,
    ⟨le_rfl, le_norm_smul_unit (e := eB) v.snd⟩⟩

/-! ### Erratum 1: Missing `u ≤ e` Hypothesis in the OUP Characterization -/

/-- Counterexample showing that `u ≤ e` is essential for the order-unit sphere and norm
identities of elements with the order unit property: in `(ℝ, 1)`, `u = 2` satisfies `0 ≤ u`,
`u ≠ 0`, `u ≠ 1`, and `HasOrderUnitProperty ℝ u`, yet fails `u ≤ 1`, `‖u‖ = 1`,
`‖‖(1 : ℝ)‖ • (1 - u) + 1‖ = ‖(1 : ℝ)‖`, and `u ∈ unitPos ℝ`. -/
theorem erratum_oup_missing_le_unit :
    let u : ℝ := 2
    0 ≤ u ∧ u ≠ 0 ∧ u ≠ 1 ∧ HasOrderUnitProperty ℝ u ∧
      ¬ (u ≤ 1) ∧ ‖u‖ ≠ 1 ∧
      ‖‖(1 : ℝ)‖ • ((1 : ℝ) - u) + 1‖ ≠ ‖(1 : ℝ)‖ ∧
      u ∉ unitPos ℝ := by
  intro u
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · rw [hasOrderUnitProperty_def]
    refine ⟨by norm_num, fun v r _ _ ↦ ?_⟩
    rw [smul_eq_mul, Real.norm_eq_abs]
    constructor <;> linarith [neg_abs_le v, le_abs_self v, abs_nonneg v]
  · rw [mem_unitPos_iff]
    norm_num

/-! ### Erratum 2: Non-Closedness of `[u]` Without Completeness -/

/-- The incomplete order-unit subspace of `WithLp ∞ ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))` consisting of pairs
`(f, g)` eventually equal to `(c₁ + a / (n + 1), c₂ + a / (n + 1))`. -/
def erratum2Subspace : Submodule ℝ (WithLp ∞ ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))) where
  carrier := {p | ∃ (c₁ c₂ a : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
    p.ofLp.1 n = c₁ + a / (n + 1 : ℝ) ∧ p.ofLp.2 n = c₂ + a / (n + 1 : ℝ)}
  zero_mem' := ⟨0, 0, 0, 0, fun n _ ↦ by simp⟩
  add_mem' := by
    rintro p q ⟨c₁, c₂, a, N₁, h₁⟩ ⟨d₁, d₂, b, N₂, h₂⟩
    refine ⟨c₁ + d₁, c₂ + d₂, a + b, max N₁ N₂, fun n hn ↦ ?_⟩
    obtain ⟨hp1, hp2⟩ := h₁ n ((le_max_left N₁ N₂).trans hn)
    obtain ⟨hq1, hq2⟩ := h₂ n ((le_max_right N₁ N₂).trans hn)
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_apply, hp1, hp2, hq1, hq2]
    constructor <;> ring
  smul_mem' := by
    rintro r p ⟨c₁, c₂, a, N, h⟩
    refine ⟨r * c₁, r * c₂, r * a, N, fun n hn ↦ ?_⟩
    obtain ⟨hp1, hp2⟩ := h n hn
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_apply, smul_eq_mul, hp1, hp2]
    constructor <;> ring

/-- Pointwise partial order on `erratum2Subspace`. -/
instance instPartialOrderErratum2 : PartialOrder erratum2Subspace :=
  PartialOrder.lift (fun x : erratum2Subspace ↦ x.1) Subtype.val_injective

/-- Translation-invariant ordered additive monoid structure on `erratum2Subspace`. -/
instance instIsOrderedAddMonoidErratum2 : IsOrderedAddMonoid erratum2Subspace where
  add_le_add_left a b h c := _root_.add_le_add_left (show a.1 ≤ b.1 from h) c.1

/-- Ordered real module structure on `erratum2Subspace`. -/
instance instIsOrderedModuleErratum2 : IsOrderedModule ℝ erratum2Subspace :=
  IsOrderedModule.of_smul_nonneg fun _ hr x hx ↦
    smul_nonneg hr (show (0 : WithLp ∞ ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))) ≤ x.1 from hx)

/-- Order unit `((1, 1))` in `erratum2Subspace`. -/
def erratum2Unit : erratum2Subspace :=
  ⟨WithLp.toLp ∞ (1, 1), ⟨1, 1, 0, 0, fun n _ ↦ by simp⟩⟩

/-- Order-unit space instance on `erratum2Subspace`. -/
instance instIsOrderUnitSpaceErratum2 : IsOrderUnitSpace erratum2Subspace erratum2Unit where
  unit_nonneg :=
    IsOrderUnitSpace.unit_nonneg (e := WithLp.toLp ∞ ((1 : ℕ →ᵇ ℝ), (1 : ℕ →ᵇ ℝ)))
  norm_le_iff w {r} hr :=
    IsOrderUnitSpace.norm_le_iff (e := WithLp.toLp ∞ ((1 : ℕ →ᵇ ℝ), (1 : ℕ →ᵇ ℝ)))
      (w : WithLp ∞ ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))) (r := r) hr

/-- Order projection `((1, 0))` in `erratum2Subspace`. -/
def erratum2Proj : erratum2Subspace :=
  ⟨WithLp.toLp ∞ (1, 0), ⟨1, 0, 0, 0, fun n _ ↦ by simp⟩⟩

private lemma erratum2Proj_nonneg : (0 : erratum2Subspace) ≤ erratum2Proj := by
  change (0 : WithLp ∞ ((ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ))) ≤ erratum2Proj.1
  rw [withLp_le_iff, Prod.le_def]
  exact ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩

private lemma erratum2Proj_le_unit : erratum2Proj ≤ erratum2Unit := by
  change erratum2Proj.1 ≤ erratum2Unit.1
  rw [withLp_le_iff, Prod.le_def]
  exact ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩

private lemma erratum2_invSucc_bound (n : ℕ) : ‖((n + 1 : ℕ) : ℝ)⁻¹‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)

private def erratum2InvSuccBCF : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) 1 erratum2_invSucc_bound

private def erratum2TruncBCF (k : ℕ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℕ ↦ if n ≤ k then ((n + 1 : ℕ) : ℝ)⁻¹ else 0) 1
    (fun n ↦ by
      split_ifs
      · exact erratum2_invSucc_bound n
      · simp)

private lemma eq_zero_of_const_add_div_eq_zero {c a : ℝ} {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → (0 : ℝ) = c + a / (n + 1 : ℝ)) : a = 0 := by
  have hN := h N le_rfl
  have hN1 := h (N + 1) (Nat.le_succ N)
  have hdiff : (1 : ℝ) / (N + 1 : ℝ) - 1 / ((N + 1 : ℕ) + 1 : ℝ) ≠ 0 := by
    rw [sub_ne_zero]
    intro heq
    rw [one_div, one_div] at heq
    have hinv := inv_injective heq
    push_cast at hinv
    linarith
  have hsub : a / (N + 1 : ℝ) - a / ((N + 1 : ℕ) + 1 : ℝ) = 0 := by
    push_cast at hN1 ⊢
    linarith
  rw [div_eq_mul_one_div a (N + 1 : ℝ), div_eq_mul_one_div a ((N + 1 : ℕ) + 1 : ℝ),
    ← mul_sub] at hsub
  exact (mul_eq_zero.mp hsub).resolve_right hdiff

private lemma mem_orderIdealSum_erratum2_eventually_const
    {hu : (0 : erratum2Subspace) ≤ erratum2Proj} {hue : erratum2Proj ≤ erratum2Unit}
    {z : erratum2Subspace} (hz : z ∈ orderIdealSum erratum2Subspace erratum2Unit hu hue) :
    ∃ (c : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n → z.1.ofLp.1 n = c := by
  rw [mem_orderIdealSum_iff] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  rw [mem_orderIdeal_iff] at hx hy
  obtain ⟨r₁, _, hxlo, hxhi⟩ := hx
  obtain ⟨r₂, _, hylo, hyhi⟩ := hy
  obtain ⟨cx₁, cx₂, ax, Nx, hxmem⟩ := x.2
  obtain ⟨cy₁, cy₂, ay, Ny, hymem⟩ := y.2
  have hx2_zero : ∀ n : ℕ, x.1.ofLp.2 n = 0 := fun n ↦ by
    have hlo' : -(r₁ • erratum2Proj.1) ≤ x.1 := hxlo
    have hhi' : x.1 ≤ r₁ • erratum2Proj.1 := hxhi
    rw [withLp_le_iff, Prod.le_def] at hlo' hhi'
    have h1 : (0 : ℝ) ≤ x.1.ofLp.2 n := by simpa [erratum2Proj] using hlo'.2 n
    have h2 : x.1.ofLp.2 n ≤ 0 := by simpa [erratum2Proj] using hhi'.2 n
    exact le_antisymm h2 h1
  have hy1_zero : ∀ n : ℕ, y.1.ofLp.1 n = 0 := fun n ↦ by
    have hlo' : -(r₂ • (erratum2Unit.1 - erratum2Proj.1)) ≤ y.1 := hylo
    have hhi' : y.1 ≤ r₂ • (erratum2Unit.1 - erratum2Proj.1) := hyhi
    rw [withLp_le_iff, Prod.le_def] at hlo' hhi'
    have h1 : (0 : ℝ) ≤ y.1.ofLp.1 n := by
      simpa [erratum2Unit, erratum2Proj] using hlo'.1 n
    have h2 : y.1.ofLp.1 n ≤ 0 := by
      simpa [erratum2Unit, erratum2Proj] using hhi'.1 n
    exact le_antisymm h2 h1
  have hax : ax = 0 := eq_zero_of_const_add_div_eq_zero fun n hn ↦ by
    rw [← hx2_zero n]
    exact (hxmem n hn).2
  refine ⟨cx₁, Nx, fun n hn ↦ ?_⟩
  simp only [Submodule.coe_add, WithLp.ofLp_add, Prod.fst_add, add_apply,
    hy1_zero n, add_zero, (hxmem n hn).1, hax, zero_div]

/-- Counterexample showing that `[u]` need not be norm-closed in an incomplete order-unit space:
`erratum2Subspace` is an order-unit space with unit `erratum2Unit`, `erratum2Proj` is an order
projection on `unitOrderSphere erratum2Subspace erratum2Unit`, yet `orderIdealSum` is not
norm-closed (and `erratum2Subspace` is not complete). -/
theorem erratum_orderIdealSum_not_closed_without_completeSpace :
    IsOrderUnitSpace erratum2Subspace erratum2Unit ∧
      erratum2Proj ∈ unitOrderSphere erratum2Subspace erratum2Unit ∧
      IsOrderProjection erratum2Subspace erratum2Unit erratum2Proj ∧
      (∀ (hu : (0 : erratum2Subspace) ≤ erratum2Proj)
        (hue : erratum2Proj ≤ erratum2Unit),
        ¬ IsClosed
          (orderIdealSum erratum2Subspace erratum2Unit hu hue : Set erratum2Subspace)) ∧
      ¬ CompleteSpace erratum2Subspace := by
  have hunit_sp : IsOrderUnitSpace erratum2Subspace erratum2Unit := inferInstance
  have hsphere : erratum2Proj ∈ unitOrderSphere erratum2Subspace erratum2Unit := by
    rw [mem_unitOrderSphere_iff]
    refine ⟨erratum2Proj_nonneg, ?_, ?_⟩
    · change ‖erratum2Proj.1‖ = 1
      rw [WithLp.prod_norm_eq_sup]
      simp [erratum2Proj]
    · change ‖erratum2Unit.1 - erratum2Proj.1‖ = 1
      rw [show erratum2Unit.1 - erratum2Proj.1 =
          WithLp.toLp ∞ ((0 : ℕ →ᵇ ℝ), (1 : ℕ →ᵇ ℝ)) from
        WithLp.ofLp_injective ∞ (by ext <;> simp [erratum2Unit, erratum2Proj])]
      rw [WithLp.prod_norm_eq_sup]
      simp
  have hproj : IsOrderProjection erratum2Subspace erratum2Unit erratum2Proj := by
    rw [isOrderProjection_def]
    refine ⟨⟨erratum2Proj_nonneg, fun v r hlo hhi ↦ ?_⟩,
        ⟨sub_nonneg.mpr erratum2Proj_le_unit, fun v r hlo hhi ↦ ?_⟩⟩
    · exact prodLp_fst_hasOrderUnitProperty.2 v.1 r hlo hhi
    · have heq : (erratum2Unit - erratum2Proj).1 =
          WithLp.toLp ∞ ((0 : ℕ →ᵇ ℝ), (1 : ℕ →ᵇ ℝ)) :=
        WithLp.ofLp_injective ∞ (by ext <;> simp [erratum2Unit, erratum2Proj])
      change -(‖v.1‖ • (erratum2Unit - erratum2Proj).1) ≤ v.1 ∧
        v.1 ≤ ‖v.1‖ • (erratum2Unit - erratum2Proj).1
      rw [heq]
      refine prodLp_snd_hasOrderUnitProperty.2 v.1 r ?_ ?_
      · rw [← heq]; exact hlo
      · rw [← heq]; exact hhi
  have hnot_closed : ∀ (hu : (0 : erratum2Subspace) ≤ erratum2Proj)
      (hue : erratum2Proj ≤ erratum2Unit),
      ¬ IsClosed
        (orderIdealSum erratum2Subspace erratum2Unit hu hue : Set erratum2Subspace) := by
    intro hu hue hclosed
    let h_lim : erratum2Subspace :=
      ⟨WithLp.toLp ∞ (erratum2InvSuccBCF, erratum2InvSuccBCF),
        ⟨0, 0, 1, 0, fun n _ ↦ by simp [erratum2InvSuccBCF, one_div]⟩⟩
    have hnot_mem : h_lim ∉ orderIdealSum erratum2Subspace erratum2Unit hu hue := by
      intro hmem
      obtain ⟨c, N, hc⟩ := mem_orderIdealSum_erratum2_eventually_const hmem
      have h1 : ((N + 1 : ℕ) : ℝ)⁻¹ = c := by
        simpa [h_lim, erratum2InvSuccBCF] using hc N le_rfl
      have h2 : ((N + 2 : ℕ) : ℝ)⁻¹ = c := by
        have hc' := hc (N + 1) (Nat.le_succ N)
        simp only [h_lim, erratum2InvSuccBCF,
          BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete] at hc'
        convert hc' using 2
      have hnat : N + 1 = N + 2 := Nat.cast_injective (inv_injective (h1.trans h2.symm))
      omega
    have hmem_clos : h_lim ∈ closure
        (orderIdealSum erratum2Subspace erratum2Unit hu hue : Set erratum2Subspace) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      let z₁ : erratum2Subspace :=
        ⟨WithLp.toLp ∞ (erratum2TruncBCF k, 0),
          ⟨0, 0, 0, k + 1, fun n hn ↦ by simp [erratum2TruncBCF, show ¬ (n ≤ k) by omega]⟩⟩
      let z₂ : erratum2Subspace :=
        ⟨WithLp.toLp ∞ (0, erratum2TruncBCF k),
          ⟨0, 0, 0, k + 1, fun n hn ↦ by simp [erratum2TruncBCF, show ¬ (n ≤ k) by omega]⟩⟩
      have hz₁_mem : z₁ ∈ orderIdeal erratum2Subspace hu := by
        refine ⟨1, zero_lt_one, ?_, ?_⟩
        · change -(1 • erratum2Proj.1) ≤ z₁.1
          rw [withLp_le_iff, Prod.le_def]
          refine ⟨fun n ↦ ?_, fun n ↦ by simp [z₁, erratum2Proj]⟩
          change -(1 * (1 : ℝ)) ≤ erratum2TruncBCF k n
          simp only [erratum2TruncBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
          split_ifs <;> linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ))]
        · change z₁.1 ≤ 1 • erratum2Proj.1
          rw [withLp_le_iff, Prod.le_def]
          refine ⟨fun n ↦ ?_, fun n ↦ by simp [z₁, erratum2Proj]⟩
          change erratum2TruncBCF k n ≤ 1 * (1 : ℝ)
          simp only [erratum2TruncBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
          split_ifs
          · rw [mul_one]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 1))
          · norm_num
      have hz₂_mem : z₂ ∈ orderIdeal erratum2Subspace (sub_nonneg.mpr hue) := by
        refine ⟨1, zero_lt_one, ?_, ?_⟩
        · change -(1 • (erratum2Unit.1 - erratum2Proj.1)) ≤ z₂.1
          rw [withLp_le_iff, Prod.le_def]
          refine ⟨fun n ↦ by simp [z₂, erratum2Unit, erratum2Proj], fun n ↦ ?_⟩
          change -(1 * ((1 : ℝ) - 0)) ≤ erratum2TruncBCF k n
          simp only [erratum2TruncBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
          split_ifs <;> linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ))]
        · change z₂.1 ≤ 1 • (erratum2Unit.1 - erratum2Proj.1)
          rw [withLp_le_iff, Prod.le_def]
          refine ⟨fun n ↦ by simp [z₂, erratum2Unit, erratum2Proj], fun n ↦ ?_⟩
          change erratum2TruncBCF k n ≤ 1 * ((1 : ℝ) - 0)
          simp only [erratum2TruncBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
          split_ifs
          · rw [sub_zero, mul_one]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n + 1))
          · norm_num
      refine ⟨z₁ + z₂, (mem_orderIdealSum_iff erratum2Unit hu hue).mpr
          ⟨z₁, hz₁_mem, z₂, hz₂_mem, rfl⟩, ?_⟩
      rw [Subtype.dist_eq, dist_eq_norm]
      have hdiff_eq : h_lim.1 - (z₁ + z₂).1 =
          WithLp.toLp ∞ (erratum2InvSuccBCF - erratum2TruncBCF k,
            erratum2InvSuccBCF - erratum2TruncBCF k) :=
        WithLp.ofLp_injective ∞ (by ext <;> simp [h_lim, z₁, z₂, sub_eq_add_neg])
      rw [hdiff_eq, WithLp.prod_norm_eq_sup]
      change max ‖erratum2InvSuccBCF - erratum2TruncBCF k‖
        ‖erratum2InvSuccBCF - erratum2TruncBCF k‖ < ε
      rw [sup_idem]
      have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      have hbound : ‖erratum2InvSuccBCF - erratum2TruncBCF k‖ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
        rw [BoundedContinuousFunction.norm_le (inv_nonneg.mpr hk_pos.le)]
        intro n
        simp only [sub_apply, erratum2InvSuccBCF, erratum2TruncBCF,
          BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
        split_ifs with hnk
        · rw [sub_self, norm_zero]
          exact inv_nonneg.mpr hk_pos.le
        · have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
          rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
          exact inv_anti₀ hk_pos (by exact_mod_cast Nat.succ_le_succ (by omega : k ≤ n))
      have hk_inv : ((k + 1 : ℕ) : ℝ)⁻¹ < ε := by
        simpa only [one_div, Nat.cast_add, Nat.cast_one] using hk
      exact hbound.trans_lt hk_inv
    rw [hclosed.closure_eq] at hmem_clos
    exact hnot_mem hmem_clos
  refine ⟨hunit_sp, hsphere, hproj, hnot_closed, fun _ ↦ ?_⟩
  exact hnot_closed hproj.nonneg hproj.le_unit hproj.isClosed_orderIdealSum

/-! ### Erratum 3: Converse Failure for Sums of Projections -/

/-- First generator `v = (1, 0, 2⁻¹, 2⁻¹, 0, 0)` for `erratum3Subspace`. -/
def erratum3VVec : WithLp ∞ (Fin 6 → ℝ) :=
  WithLp.toLp ∞ ![1, 0, 2⁻¹, 2⁻¹, 0, 0]

/-- Second generator `w = (0, 1, 2⁻¹, 2⁻¹, 0, 0)` for `erratum3Subspace`. -/
def erratum3WVec : WithLp ∞ (Fin 6 → ℝ) :=
  WithLp.toLp ∞ ![0, 1, 2⁻¹, 2⁻¹, 0, 0]

/-- Third generator `q = (0, 0, 0, 0, 1, 1)` for `erratum3Subspace`. -/
def erratum3QVec : WithLp ∞ (Fin 6 → ℝ) :=
  WithLp.toLp ∞ ![0, 0, 0, 0, 1, 1]

/-- Fourth generator `h = (0, 0, 2⁻¹, 2⁻¹, 2⁻¹, -2⁻¹)` for `erratum3Subspace`. -/
def erratum3HVec : WithLp ∞ (Fin 6 → ℝ) :=
  WithLp.toLp ∞ ![0, 0, 2⁻¹, 2⁻¹, 2⁻¹, -2⁻¹]

/-- The 4-dimensional order-unit subspace of `WithLp ∞ (Fin 6 → ℝ)` spanned by
`v = (1, 0, 2⁻¹, 2⁻¹, 0, 0)`, `w = (0, 1, 2⁻¹, 2⁻¹, 0, 0)`, `q = (0, 0, 0, 0, 1, 1)`, and
`h = (0, 0, 2⁻¹, 2⁻¹, 2⁻¹, -2⁻¹)`. -/
def erratum3Subspace : Submodule ℝ (WithLp ∞ (Fin 6 → ℝ)) :=
  Submodule.span ℝ {erratum3VVec, erratum3WVec, erratum3QVec, erratum3HVec}

/-- Pointwise partial order on `erratum3Subspace`. -/
instance instPartialOrderErratum3 : PartialOrder erratum3Subspace :=
  PartialOrder.lift (fun x : erratum3Subspace ↦ x.1) Subtype.val_injective

/-- Translation-invariant ordered additive monoid structure on `erratum3Subspace`. -/
instance instIsOrderedAddMonoidErratum3 : IsOrderedAddMonoid erratum3Subspace where
  add_le_add_left a b h c := _root_.add_le_add_left (show a.1 ≤ b.1 from h) c.1

/-- Ordered real module structure on `erratum3Subspace`. -/
instance instIsOrderedModuleErratum3 : IsOrderedModule ℝ erratum3Subspace :=
  IsOrderedModule.of_smul_nonneg fun _ hr x hx ↦
    smul_nonneg hr (show (0 : WithLp ∞ (Fin 6 → ℝ)) ≤ x.1 from hx)

private lemma mem_erratum3Subspace_iff {x : WithLp ∞ (Fin 6 → ℝ)} :
    x ∈ erratum3Subspace ↔ ∃ α β γ δ : ℝ,
      x = α • erratum3VVec + β • erratum3WVec + γ • erratum3QVec + δ • erratum3HVec := by
  let S : Submodule ℝ (WithLp ∞ (Fin 6 → ℝ)) :=
    { carrier := {y | ∃ α β γ δ : ℝ,
        y = α • erratum3VVec + β • erratum3WVec + γ • erratum3QVec + δ • erratum3HVec}
      zero_mem' := ⟨0, 0, 0, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨α₁, β₁, γ₁, δ₁, h₁⟩ ⟨α₂, β₂, γ₂, δ₂, h₂⟩
        exact ⟨α₁ + α₂, β₁ + β₂, γ₁ + γ₂, δ₁ + δ₂, by rw [h₁, h₂]; module⟩
      smul_mem' := by
        rintro c _ ⟨α, β, γ, δ, h⟩
        exact ⟨c * α, c * β, c * γ, c * δ, by rw [h]; module⟩ }
  change x ∈ erratum3Subspace ↔ x ∈ S
  refine ⟨fun hx ↦ (Submodule.span_le.mpr ?_) hx, fun ⟨α, β, γ, δ, h⟩ ↦ ?_⟩
  · intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨1, 0, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, 0, by simp⟩
    · exact ⟨0, 0, 1, 0, by simp⟩
    · exact ⟨0, 0, 0, 1, by simp⟩
  · rw [h]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- The sum `v + w + q` equals the all-ones unit vector `(1, 1, 1, 1, 1, 1)`. -/
theorem erratum3_unit_eq :
    erratum3VVec + erratum3WVec + erratum3QVec =
      WithLp.toLp ∞ (fun _ : Fin 6 ↦ (1 : ℝ)) := by
  ext i
  fin_cases i <;> norm_num [erratum3VVec, erratum3WVec, erratum3QVec]

/-- Order unit `e = v + w + q = (1, 1, 1, 1, 1, 1)` in `erratum3Subspace`. -/
def erratum3Unit : erratum3Subspace :=
  ⟨WithLp.toLp ∞ (fun _ : Fin 6 ↦ (1 : ℝ)),
    erratum3_unit_eq ▸ Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
      (Submodule.subset_span (by simp))⟩

/-- Order-unit space instance on `erratum3Subspace`. -/
instance instIsOrderUnitSpaceErratum3 : IsOrderUnitSpace erratum3Subspace erratum3Unit where
  unit_nonneg :=
    IsOrderUnitSpace.unit_nonneg (e := WithLp.toLp ∞ (fun _ : Fin 6 ↦ (1 : ℝ)))
  norm_le_iff w {r} hr :=
    IsOrderUnitSpace.norm_le_iff (e := WithLp.toLp ∞ (fun _ : Fin 6 ↦ (1 : ℝ)))
      (w : WithLp ∞ (Fin 6 → ℝ)) (r := r) hr

/-- Element `v = (1, 0, 2⁻¹, 2⁻¹, 0, 0)` in `erratum3Subspace`. -/
def erratum3V : erratum3Subspace :=
  ⟨erratum3VVec, Submodule.subset_span (by simp)⟩

/-- Element `w = (0, 1, 2⁻¹, 2⁻¹, 0, 0)` in `erratum3Subspace`. -/
def erratum3W : erratum3Subspace :=
  ⟨erratum3WVec, Submodule.subset_span (by simp)⟩

/-- Sum projection `u = v + w = (1, 1, 1, 1, 0, 0)` in `erratum3Subspace`. -/
def erratum3U : erratum3Subspace := erratum3V + erratum3W

/-- Witness element `h = (0, 0, 2⁻¹, 2⁻¹, 2⁻¹, -2⁻¹)` in `erratum3Subspace`. -/
def erratum3H : erratum3Subspace :=
  ⟨erratum3HVec, Submodule.subset_span (by simp)⟩

private lemma erratum3_norm_eq_one {x : WithLp ∞ (Fin 6 → ℝ)}
    (h1 : ∀ i : Fin 6, |x i| ≤ 1) (i₀ : Fin 6) (hi₀ : |x i₀| = 1) : ‖x‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← PiLp.norm_ofLp x, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simpa only [Real.norm_eq_abs] using h1 i
  · calc (1 : ℝ) = ‖x.ofLp i₀‖ := by rw [Real.norm_eq_abs, hi₀]
      _ ≤ ‖x.ofLp‖ := norm_le_pi_norm x.ofLp i₀
      _ = ‖x‖ := PiLp.norm_ofLp x

private lemma erratum3_coord_le_norm (x : WithLp ∞ (Fin 6 → ℝ)) (i : Fin 6) : |x i| ≤ ‖x‖ := by
  calc |x i| = ‖x.ofLp i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖x.ofLp‖ := norm_le_pi_norm x.ofLp i
    _ = ‖x‖ := PiLp.norm_ofLp x

private lemma erratum3_combo_apply (α β γ δ : ℝ) :
    (α • erratum3VVec + β • erratum3WVec + γ • erratum3QVec + δ • erratum3HVec :
      WithLp ∞ (Fin 6 → ℝ)) =
      WithLp.toLp ∞ ![α, β, 2⁻¹ * (α + β + δ), 2⁻¹ * (α + β + δ),
        γ + 2⁻¹ * δ, γ - 2⁻¹ * δ] := by
  ext i
  fin_cases i <;>
    simp [erratum3VVec, erratum3WVec, erratum3QVec, erratum3HVec] <;> ring

private lemma erratum3_norm_combo_vw (a b : ℝ) :
    ‖a • erratum3VVec + b • erratum3WVec‖ = max |a| |b| := by
  have heq : a • erratum3VVec + b • erratum3WVec =
      WithLp.toLp ∞ ![a, b, 2⁻¹ * (a + b), 2⁻¹ * (a + b), 0, 0] := by
    simpa using erratum3_combo_apply a b 0 0
  rw [heq]
  set y : WithLp ∞ (Fin 6 → ℝ) :=
    WithLp.toLp ∞ ![a, b, 2⁻¹ * (a + b), 2⁻¹ * (a + b), 0, 0]
  refine le_antisymm ?_ ?_
  · rw [← PiLp.norm_ofLp y, pi_norm_le_iff_of_nonneg (le_max_iff.mpr (Or.inl (abs_nonneg a)))]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
    · change |2⁻¹ * (a + b)| ≤ max |a| |b|
      rw [abs_le]
      constructor <;>
        linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b,
          le_max_left |a| |b|, le_max_right |a| |b|]
    · change |2⁻¹ * (a + b)| ≤ max |a| |b|
      rw [abs_le]
      constructor <;>
        linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b,
          le_max_left |a| |b|, le_max_right |a| |b|]
    · simp [y]
    · simp [y]
  · refine max_le ?_ ?_
    · simpa [y] using erratum3_coord_le_norm y 0
    · simpa [y] using erratum3_coord_le_norm y 1

/-- Counterexample showing that `v ⊥∞ᵉ w` with `u = v + w` an order projection and
`u, v, w ∈ unitOrderSphere V e` does not imply that `v` or `w` is an order projection. -/
theorem erratum_remark_sum_converse_false :
    IsOrderUnitSpace erratum3Subspace erratum3Unit ∧
      erratum3U ∈ unitOrderSphere erratum3Subspace erratum3Unit ∧
      erratum3V ∈ unitOrderSphere erratum3Subspace erratum3Unit ∧
      erratum3W ∈ unitOrderSphere erratum3Subspace erratum3Unit ∧
      erratum3U = erratum3V + erratum3W ∧
      IsOrderProjection erratum3Subspace erratum3Unit erratum3U ∧
      erratum3V ⊥∞ᵉ erratum3W ∧
      ¬ IsOrderProjection erratum3Subspace erratum3Unit erratum3V ∧
      ¬ IsOrderProjection erratum3Subspace erratum3Unit erratum3W := by
  have hunit_sp : IsOrderUnitSpace erratum3Subspace erratum3Unit := inferInstance
  have hu_sphere : erratum3U ∈ unitOrderSphere erratum3Subspace erratum3Unit := by
    rw [mem_unitOrderSphere_iff]
    refine ⟨?_, ?_, ?_⟩
    · change (0 : WithLp ∞ (Fin 6 → ℝ)) ≤ erratum3U.1
      rw [withLp_le_iff, Pi.le_def]
      intro i
      fin_cases i <;> norm_num [erratum3U, erratum3V, erratum3W, erratum3VVec, erratum3WVec]
    · change ‖erratum3U.1‖ = 1
      refine erratum3_norm_eq_one (fun i ↦ ?_) 0 (by
        norm_num [erratum3U, erratum3V, erratum3W, erratum3VVec, erratum3WVec])
      fin_cases i <;> norm_num [erratum3U, erratum3V, erratum3W, erratum3VVec, erratum3WVec]
    · change ‖erratum3Unit.1 - erratum3U.1‖ = 1
      refine erratum3_norm_eq_one (fun i ↦ ?_) 4 (by
        norm_num [erratum3Unit, erratum3U, erratum3V, erratum3W, erratum3VVec, erratum3WVec])
      fin_cases i <;>
        norm_num [erratum3Unit, erratum3U, erratum3V, erratum3W, erratum3VVec, erratum3WVec]
  have hv_sphere : erratum3V ∈ unitOrderSphere erratum3Subspace erratum3Unit := by
    rw [mem_unitOrderSphere_iff]
    refine ⟨?_, ?_, ?_⟩
    · change (0 : WithLp ∞ (Fin 6 → ℝ)) ≤ erratum3V.1
      rw [withLp_le_iff, Pi.le_def]
      intro i
      fin_cases i <;> norm_num [erratum3V, erratum3VVec]
    · change ‖erratum3V.1‖ = 1
      refine erratum3_norm_eq_one (fun i ↦ ?_) 0 (by norm_num [erratum3V, erratum3VVec])
      fin_cases i <;> norm_num [erratum3V, erratum3VVec]
    · change ‖erratum3Unit.1 - erratum3V.1‖ = 1
      refine erratum3_norm_eq_one (fun i ↦ ?_) 1 (by
        norm_num [erratum3Unit, erratum3V, erratum3VVec])
      fin_cases i <;> norm_num [erratum3Unit, erratum3V, erratum3VVec]
  have hw_sphere : erratum3W ∈ unitOrderSphere erratum3Subspace erratum3Unit := by
    rw [mem_unitOrderSphere_iff]
    refine ⟨?_, ?_, ?_⟩
    · change (0 : WithLp ∞ (Fin 6 → ℝ)) ≤ erratum3W.1
      rw [withLp_le_iff, Pi.le_def]
      intro i
      fin_cases i <;> norm_num [erratum3W, erratum3WVec]
    · change ‖erratum3W.1‖ = 1
      refine erratum3_norm_eq_one (fun i ↦ ?_) 1 (by norm_num [erratum3W, erratum3WVec])
      fin_cases i <;> norm_num [erratum3W, erratum3WVec]
    · change ‖erratum3Unit.1 - erratum3W.1‖ = 1
      refine erratum3_norm_eq_one (fun i ↦ ?_) 0 (by
        norm_num [erratum3Unit, erratum3W, erratum3WVec])
      fin_cases i <;> norm_num [erratum3Unit, erratum3W, erratum3WVec]
  have hu_proj : IsOrderProjection erratum3Subspace erratum3Unit erratum3U := by
    rw [isOrderProjection_def]
    refine ⟨⟨(mem_unitOrderSphere_iff.mp hu_sphere).1, fun x r hlo hhi ↦ ?_⟩,
        ⟨sub_nonneg.mpr ((mem_unitPos_iff_le (e := erratum3Unit)).mp
          (unitOrderSphere_subset_unitPos hu_sphere)).2, fun x r hlo hhi ↦ ?_⟩⟩
    · obtain ⟨α, β, γ, δ, hx⟩ := mem_erratum3Subspace_iff.mp x.2
      change -(r • erratum3U.1) ≤ x.1 at hlo
      change x.1 ≤ r • erratum3U.1 at hhi
      rw [hx, erratum3_combo_apply, withLp_le_iff, Pi.le_def] at hlo hhi
      have hlo4 := hlo 4
      have hhi4 := hhi 4
      have hlo5 := hlo 5
      have hhi5 := hhi 5
      simp [erratum3U, erratum3V, erratum3W, erratum3VVec, erratum3WVec] at hlo4 hhi4 hlo5 hhi5
      have hγ : γ = 0 := by linarith
      have hδ : δ = 0 := by linarith
      set nx : ℝ := ‖x.1‖
      have hα : -nx ≤ α ∧ α ≤ nx := by
        have h : |x.1 0| ≤ nx := erratum3_coord_le_norm x.1 0
        rw [hx, erratum3_combo_apply] at h
        simp only [Matrix.cons_val_zero] at h
        exact abs_le.mp h
      have hβ : -nx ≤ β ∧ β ≤ nx := by
        have h : |x.1 1| ≤ nx := erratum3_coord_le_norm x.1 1
        rw [hx, erratum3_combo_apply] at h
        simp only [Matrix.cons_val_one] at h
        exact abs_le.mp h
      change -(nx • erratum3U.1) ≤ x.1 ∧ x.1 ≤ nx • erratum3U.1
      rw [hx, erratum3_combo_apply, hγ, hδ, withLp_le_iff, withLp_le_iff, Pi.le_def, Pi.le_def]
      constructor <;> intro i <;> fin_cases i <;>
        simp [erratum3U, erratum3V, erratum3W, erratum3VVec, erratum3WVec] <;>
        linarith [hα.1, hα.2, hβ.1, hβ.2]
    · obtain ⟨α, β, γ, δ, hx⟩ := mem_erratum3Subspace_iff.mp x.2
      change -(r • (erratum3Unit.1 - erratum3U.1)) ≤ x.1 at hlo
      change x.1 ≤ r • (erratum3Unit.1 - erratum3U.1) at hhi
      rw [hx, erratum3_combo_apply, withLp_le_iff, Pi.le_def] at hlo hhi
      have hlo0 := hlo 0
      have hhi0 := hhi 0
      have hlo1 := hlo 1
      have hhi1 := hhi 1
      have hlo2 := hlo 2
      have hhi2 := hhi 2
      simp [erratum3Unit, erratum3U, erratum3V, erratum3W, erratum3VVec, erratum3WVec] at hlo0
      simp [erratum3Unit, erratum3U, erratum3V, erratum3W, erratum3VVec, erratum3WVec] at hhi0
      simp [erratum3Unit, erratum3U, erratum3V, erratum3W, erratum3VVec, erratum3WVec] at hlo1
      simp [erratum3Unit, erratum3U, erratum3V, erratum3W, erratum3VVec, erratum3WVec] at hhi1
      simp [erratum3Unit, erratum3U, erratum3V, erratum3W, erratum3VVec, erratum3WVec] at hlo2
      simp [erratum3Unit, erratum3U, erratum3V, erratum3W, erratum3VVec, erratum3WVec] at hhi2
      have hα : α = 0 := by linarith
      have hβ : β = 0 := by linarith
      have hδ : δ = 0 := by linarith
      set nx : ℝ := ‖x.1‖
      have hγ : -nx ≤ γ ∧ γ ≤ nx := by
        have h : |x.1 4| ≤ nx := erratum3_coord_le_norm x.1 4
        have h' : |γ| ≤ nx := by
          simpa [hx, erratum3_combo_apply, erratum3QVec, hα, hβ, hδ] using h
        exact abs_le.mp h'
      change -(nx • (erratum3Unit.1 - erratum3U.1)) ≤ x.1 ∧
        x.1 ≤ nx • (erratum3Unit.1 - erratum3U.1)
      rw [hx, erratum3_combo_apply, hα, hβ, hδ, withLp_le_iff, withLp_le_iff, Pi.le_def, Pi.le_def]
      constructor <;> intro i <;> fin_cases i <;>
        simp [erratum3Unit, erratum3U, erratum3V, erratum3W, erratum3VVec, erratum3WVec] <;>
        linarith [hγ.1, hγ.2]
  have horth : erratum3V ⊥∞ᵉ erratum3W := by
    rw [extInftyOrthogonal_def]
    intro x hx y hy
    obtain ⟨α₁, β₁, γ₁, δ₁, hx_eq⟩ := mem_erratum3Subspace_iff.mp x.2
    obtain ⟨α₂, β₂, γ₂, δ₂, hy_eq⟩ := mem_erratum3Subspace_iff.mp y.2
    have hxlo : -erratum3V.1 ≤ x.1 := hx.1
    have hxhi : x.1 ≤ erratum3V.1 := hx.2
    rw [hx_eq, erratum3_combo_apply, withLp_le_iff, Pi.le_def] at hxlo hxhi
    have hxlo1 : -(0 : ℝ) ≤ β₁ := by simpa [erratum3V, erratum3VVec] using hxlo 1
    have hxhi1 : β₁ ≤ 0 := by simpa [erratum3V, erratum3VVec] using hxhi 1
    have hxlo4 : -(0 : ℝ) ≤ γ₁ + 2⁻¹ * δ₁ := by simpa [erratum3V, erratum3VVec] using hxlo 4
    have hxhi4 : γ₁ + 2⁻¹ * δ₁ ≤ 0 := by simpa [erratum3V, erratum3VVec] using hxhi 4
    have hxlo5 : -(0 : ℝ) ≤ γ₁ - 2⁻¹ * δ₁ := by simpa [erratum3V, erratum3VVec] using hxlo 5
    have hxhi5 : γ₁ - 2⁻¹ * δ₁ ≤ 0 := by simpa [erratum3V, erratum3VVec] using hxhi 5
    have hβ₁ : β₁ = 0 := by linarith
    have hγ₁ : γ₁ = 0 := by linarith
    have hδ₁ : δ₁ = 0 := by linarith
    have hylo : -erratum3W.1 ≤ y.1 := hy.1
    have hyhi : y.1 ≤ erratum3W.1 := hy.2
    rw [hy_eq, erratum3_combo_apply, withLp_le_iff, Pi.le_def] at hylo hyhi
    have hylo0 : -(0 : ℝ) ≤ α₂ := by simpa [erratum3W, erratum3WVec] using hylo 0
    have hyhi0 : α₂ ≤ 0 := by simpa [erratum3W, erratum3WVec] using hyhi 0
    have hylo4 : -(0 : ℝ) ≤ γ₂ + 2⁻¹ * δ₂ := by simpa [erratum3W, erratum3WVec] using hylo 4
    have hyhi4 : γ₂ + 2⁻¹ * δ₂ ≤ 0 := by simpa [erratum3W, erratum3WVec] using hyhi 4
    have hylo5 : -(0 : ℝ) ≤ γ₂ - 2⁻¹ * δ₂ := by simpa [erratum3W, erratum3WVec] using hylo 5
    have hyhi5 : γ₂ - 2⁻¹ * δ₂ ≤ 0 := by simpa [erratum3W, erratum3WVec] using hyhi 5
    have hα₂ : α₂ = 0 := by linarith
    have hγ₂ : γ₂ = 0 := by linarith
    have hδ₂ : δ₂ = 0 := by linarith
    rw [isInftyOrthogonal_def]
    intro k
    change ‖x.1 + k • y.1‖ = max ‖x.1‖ ‖k • y.1‖
    rw [hx_eq, hy_eq, hβ₁, hγ₁, hδ₁, hα₂, hγ₂, hδ₂]
    simp only [zero_smul, add_zero, zero_add, smul_smul]
    rw [erratum3_norm_combo_vw α₁ (k * β₂),
      show α₁ • erratum3VVec = α₁ • erratum3VVec + (0 : ℝ) • erratum3WVec by simp,
      erratum3_norm_combo_vw α₁ 0, _root_.abs_zero, max_eq_left (_root_.abs_nonneg α₁),
      show (k * β₂) • erratum3WVec = (0 : ℝ) • erratum3VVec + (k * β₂) • erratum3WVec by simp,
      erratum3_norm_combo_vw 0 (k * β₂), _root_.abs_zero,
      max_eq_right (_root_.abs_nonneg (k * β₂))]
  have hh_norm : ‖erratum3H‖ = 2⁻¹ := by
    change ‖erratum3H.1‖ = 2⁻¹
    refine le_antisymm ?_ ?_
    · rw [← PiLp.norm_ofLp erratum3H.1, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      fin_cases i <;> norm_num [erratum3H, erratum3HVec]
    · calc (2⁻¹ : ℝ) = ‖erratum3H.1.ofLp 2‖ := by norm_num [erratum3H, erratum3HVec]
        _ ≤ ‖erratum3H.1.ofLp‖ := norm_le_pi_norm erratum3H.1.ofLp 2
        _ = ‖erratum3H.1‖ := PiLp.norm_ofLp erratum3H.1
  have hnot_v : ¬ IsOrderProjection erratum3Subspace erratum3Unit erratum3V := by
    intro hproj_v
    have hh_mem :
        erratum3H ∈ Set.Icc (-(erratum3Unit - erratum3V)) (erratum3Unit - erratum3V) := by
      change -(erratum3Unit.1 - erratum3V.1) ≤ erratum3H.1 ∧
        erratum3H.1 ≤ erratum3Unit.1 - erratum3V.1
      rw [withLp_le_iff, withLp_le_iff, Pi.le_def, Pi.le_def]
      constructor <;> intro i <;>
        fin_cases i <;> norm_num [erratum3H, erratum3HVec, erratum3Unit, erratum3V, erratum3VVec]
    have hle := (((hasOrderUnitProperty_iff_mem_Icc erratum3Subspace
      (erratum3Unit - erratum3V)).mp hproj_v.2).2 erratum3H hh_mem).2
    change erratum3H.1 ≤ ‖erratum3H‖ • (erratum3Unit.1 - erratum3V.1) at hle
    rw [hh_norm, withLp_le_iff, Pi.le_def] at hle
    have h2 := hle 2
    norm_num [erratum3H, erratum3HVec, erratum3Unit, erratum3V, erratum3VVec] at h2
  have hnot_w : ¬ IsOrderProjection erratum3Subspace erratum3Unit erratum3W := by
    intro hproj_w
    have hh_mem :
        erratum3H ∈ Set.Icc (-(erratum3Unit - erratum3W)) (erratum3Unit - erratum3W) := by
      change -(erratum3Unit.1 - erratum3W.1) ≤ erratum3H.1 ∧
        erratum3H.1 ≤ erratum3Unit.1 - erratum3W.1
      rw [withLp_le_iff, withLp_le_iff, Pi.le_def, Pi.le_def]
      constructor <;> intro i <;>
        fin_cases i <;> norm_num [erratum3H, erratum3HVec, erratum3Unit, erratum3W, erratum3WVec]
    have hle := (((hasOrderUnitProperty_iff_mem_Icc erratum3Subspace
      (erratum3Unit - erratum3W)).mp hproj_w.2).2 erratum3H hh_mem).2
    change erratum3H.1 ≤ ‖erratum3H‖ • (erratum3Unit.1 - erratum3W.1) at hle
    rw [hh_norm, withLp_le_iff, Pi.le_def] at hle
    have h2 := hle 2
    norm_num [erratum3H, erratum3HVec, erratum3Unit, erratum3W, erratum3WVec] at h2
  exact ⟨hunit_sp, hu_sphere, hv_sphere, hw_sphere, rfl, hu_proj, horth, hnot_v, hnot_w⟩

/-! ### Erratum 4: `⟨2⁻¹, x⟩` in `AdjunctionSpace ℝ` Is Not an Order Unit -/

/-- Counterexample showing that in `AdjunctionSpace ℝ`, `x = 2⁻¹` satisfies `‖x‖ = 2⁻¹` and
`u = ⟨2⁻¹, x⟩` has the order unit property, yet `u` is not an order unit of `AdjunctionSpace ℝ`:
`⟨0, -1⟩` is not dominated by `r • u` for any `r : ℝ`. -/
theorem erratum_remark_adjunction_not_order_unit :
    let x : ℝ := 2⁻¹
    let u : AdjunctionSpace ℝ := ⟨2⁻¹, x⟩
    ‖x‖ = 2⁻¹ ∧
      HasOrderUnitProperty (AdjunctionSpace ℝ) u ∧
      ∀ r : ℝ, ¬ ((⟨0, -1⟩ : AdjunctionSpace ℝ) ≤ r • u) := by
  intro x u
  have hx : ‖x‖ = 2⁻¹ := by norm_num [x]
  have hu_oup : HasOrderUnitProperty (AdjunctionSpace ℝ) u :=
    (prop_strict (X := ℝ)).mpr inferInstance x hx
  refine ⟨hx, hu_oup, fun r hle ↦ ?_⟩
  rw [AdjunctionSpace.le_def, AdjunctionSpace.smul_fst, AdjunctionSpace.smul_snd,
    AdjunctionSpace.mk_fst, AdjunctionSpace.mk_snd, smul_eq_mul, sub_zero, sub_neg_eq_add,
    Real.norm_eq_abs] at hle
  linarith [le_abs_self (r * 2⁻¹ + 1)]

end Papers.arxiv_2410_07623
