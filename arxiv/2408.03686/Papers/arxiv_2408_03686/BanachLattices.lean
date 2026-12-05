module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "On collectively
   sigma-Levi sets of operators", arXiv:2408.03686 (v1, 2024-08-07),
   https://arxiv.org/abs/2408.03686v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import PaperLib.Analysis.SequenceSpace.Basic
public import PaperLib.Topology.ContinuousMap.Cocompact.Order
public import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Lattice
public import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Banach Lattice Instances, Sequence Spaces, and Counterexample Witnesses

This module establishes the foundational Banach-lattice infrastructure used throughout the
formalization of Emelyanov's paper on collectively $\sigma$-Levi sets of operators:

1. **Positive unit ball**: `Papers.arxiv_2408_03686.posUnitBall` and its membership, boundedness,
   and rescaling API (`exists_posUnitBall_rescale`, `isBounded_range_of_mem_posUnitBall`).
2. **Scoped Banach-lattice instances** (inside `namespace Papers.arxiv_2408_03686`, reusing
   `ContinuousMap.instIsOrderedAddMonoid` and `ContinuousMap.abs_apply` from
   `Mathlib.Topology.ContinuousMap.Lattice`, `Prod.instIsOrderedAddMonoid`, `Prod.instPosSMulMono`,
   `MeasureTheory.Lp`'s `PosSMulMono` from `TauCeti.MeasureTheory.Function.Lp.Order`, and
   `ZeroAtInftyContinuousMap` from `PaperLib.Topology.ContinuousMap.Cocompact.Order`):
   - `ContinuousMap`: `instPosSMulMonoContinuousMap`, `instHasSolidNormContinuousMap`.
   - `Prod`: `instHasSolidNormProd`.
   - `lp`: pointwise `instPartialOrderLp`, `lp_coeFn_le`, `lp_le_iff`, `lp_nonneg_iff`,
     `instSupLp`, `instInfLp`, `lp_coeFn_sup`, `lp_sup_apply`, `lp_coeFn_inf`, `lp_inf_apply`,
     `instLatticeLp`, `lp_coeFn_abs`, `lp_abs_apply`, `lp_coeFn_posPart`, `lp_posPart_apply`,
     `lp_coeFn_negPart`, `lp_negPart_apply`, `instIsOrderedAddMonoidLp`, `instPosSMulMonoLp`,
     `instHasSolidNormLp`, `lp_single_nonneg`.
   - `SequenceSpace.ConvergentSeq ℝ`: `instSupConvergentSeq`, `instInfConvergentSeq`,
     `instLatticeConvergentSeq`, `instPosSMulMonoConvergentSeq`, `instHasSolidNormConvergentSeq`,
     together with order and positivity API (`convergentSeq_le_iff`, `convergentSeq_nonneg_iff`,
     `convergentSeq_abs_apply`, `convergentSeq_sup_apply`, `convergentSeq_inf_apply`,
     `cConstOne_nonneg`, `cSingle_nonneg`, `cLimCLM_nonneg`, `cLimCLM_mono`,
     `c0ToConvergentSeqLI_nonneg`, `c0ToConvergentSeqLI_mono`, `le_cConstOne_of_mem_posUnitBall`,
     `eq_of_even_odd_apply`).
3. **Canonical sequence witnesses and example spaces**:
   - `Papers.arxiv_2408_03686.c0PrefixSum` in `ZeroAtInftyContinuousMap ℕ ℝ` (`C₀(ℕ, ℝ)`).
   - `Papers.arxiv_2408_03686.cOddCumSum` and `Papers.arxiv_2408_03686.cEvenPrefixSum` in
     `SequenceSpace.ConvergentSeq ℝ` (`c`).
   - `Papers.arxiv_2408_03686.ContinuousPlusL1`, `Papers.arxiv_2408_03686.toL1UnitInterval`, and
     `Papers.arxiv_2408_03686.continuousToL1ProdCLM` on $C([0, 1], \mathbb{R}) \oplus L^1([0,
     1])$.

## Main declarations

- `Papers.arxiv_2408_03686.posUnitBall`, `Papers.arxiv_2408_03686.posUnitBall_def`,
  `Papers.arxiv_2408_03686.mem_posUnitBall_iff`,
  `Papers.arxiv_2408_03686.nonneg_of_mem_posUnitBall`,
  `Papers.arxiv_2408_03686.norm_le_one_of_mem_posUnitBall`,
  `Papers.arxiv_2408_03686.zero_mem_posUnitBall`,
  `Papers.arxiv_2408_03686.posUnitBall_nonempty`,
  `Papers.arxiv_2408_03686.posUnitBall_subset_closedBall`,
  `Papers.arxiv_2408_03686.exists_posUnitBall_rescale`,
  `Papers.arxiv_2408_03686.isBounded_range_of_mem_posUnitBall`
- `Papers.arxiv_2408_03686.instPosSMulMonoContinuousMap`,
  `Papers.arxiv_2408_03686.instHasSolidNormContinuousMap`,
  `Papers.arxiv_2408_03686.instHasSolidNormProd`
- `Papers.arxiv_2408_03686.instPartialOrderLp`, `Papers.arxiv_2408_03686.lp_coeFn_le`,
  `Papers.arxiv_2408_03686.lp_le_iff`, `Papers.arxiv_2408_03686.lp_nonneg_iff`,
  `Papers.arxiv_2408_03686.instSupLp`, `Papers.arxiv_2408_03686.instInfLp`,
  `Papers.arxiv_2408_03686.lp_coeFn_sup`, `Papers.arxiv_2408_03686.lp_sup_apply`,
  `Papers.arxiv_2408_03686.lp_coeFn_inf`, `Papers.arxiv_2408_03686.lp_inf_apply`,
  `Papers.arxiv_2408_03686.instLatticeLp`, `Papers.arxiv_2408_03686.lp_coeFn_abs`,
  `Papers.arxiv_2408_03686.lp_abs_apply`, `Papers.arxiv_2408_03686.lp_coeFn_posPart`,
  `Papers.arxiv_2408_03686.lp_posPart_apply`, `Papers.arxiv_2408_03686.lp_coeFn_negPart`,
  `Papers.arxiv_2408_03686.lp_negPart_apply`, `Papers.arxiv_2408_03686.instHasSolidNormLp`,
  `Papers.arxiv_2408_03686.instIsOrderedAddMonoidLp`,
  `Papers.arxiv_2408_03686.instPosSMulMonoLp`,
  `Papers.arxiv_2408_03686.lp_single_nonneg`
- `Papers.arxiv_2408_03686.convergentSeq_sup_mem`,
  `Papers.arxiv_2408_03686.convergentSeq_inf_mem`,
  `Papers.arxiv_2408_03686.instSupConvergentSeq`,
  `Papers.arxiv_2408_03686.instInfConvergentSeq`,
  `Papers.arxiv_2408_03686.instLatticeConvergentSeq`,
  `Papers.arxiv_2408_03686.instPosSMulMonoConvergentSeq`,
  `Papers.arxiv_2408_03686.instHasSolidNormConvergentSeq`,
  `Papers.arxiv_2408_03686.convergentSeq_le_iff`,
  `Papers.arxiv_2408_03686.convergentSeq_nonneg_iff`,
  `Papers.arxiv_2408_03686.convergentSeq_abs_apply`,
  `Papers.arxiv_2408_03686.convergentSeq_sup_apply`,
  `Papers.arxiv_2408_03686.convergentSeq_inf_apply`, `Papers.arxiv_2408_03686.cConstOne_nonneg`,
  `Papers.arxiv_2408_03686.cSingle_nonneg`, `Papers.arxiv_2408_03686.cLimCLM_nonneg`,
  `Papers.arxiv_2408_03686.cLimCLM_mono`, `Papers.arxiv_2408_03686.c0ToConvergentSeqLI_nonneg`,
  `Papers.arxiv_2408_03686.c0ToConvergentSeqLI_mono`,
  `Papers.arxiv_2408_03686.le_cConstOne_of_mem_posUnitBall`,
  `Papers.arxiv_2408_03686.eq_of_even_odd_apply`
- `Papers.arxiv_2408_03686.c0PrefixSum`, `Papers.arxiv_2408_03686.c0PrefixSum_def`,
  `Papers.arxiv_2408_03686.c0PrefixSum_apply`, `Papers.arxiv_2408_03686.monotone_c0PrefixSum`,
  `Papers.arxiv_2408_03686.c0PrefixSum_mem_posUnitBall`
- `Papers.arxiv_2408_03686.cOddCumSum`, `Papers.arxiv_2408_03686.cOddCumSum_def`,
  `Papers.arxiv_2408_03686.cOddCumSum_apply_even`,
  `Papers.arxiv_2408_03686.cOddCumSum_apply_odd`,
  `Papers.arxiv_2408_03686.cOddCumSum_nonneg`,
  `Papers.arxiv_2408_03686.cOddCumSum_le_cConstOne`,
  `Papers.arxiv_2408_03686.monotone_cOddCumSum`,
  `Papers.arxiv_2408_03686.cOddCumSum_mem_posUnitBall`
- `Papers.arxiv_2408_03686.cEvenPrefixSum`, `Papers.arxiv_2408_03686.cEvenPrefixSum_def`,
  `Papers.arxiv_2408_03686.cEvenPrefixSum_apply`,
  `Papers.arxiv_2408_03686.monotone_cEvenPrefixSum`,
  `Papers.arxiv_2408_03686.cEvenPrefixSum_mem_posUnitBall`
- `Papers.arxiv_2408_03686.ContinuousPlusL1`, `Papers.arxiv_2408_03686.toL1UnitInterval`,
  `Papers.arxiv_2408_03686.toL1UnitInterval_def`,
  `Papers.arxiv_2408_03686.coeFn_toL1UnitInterval`,
  `Papers.arxiv_2408_03686.isPositive_toL1UnitInterval`,
  `Papers.arxiv_2408_03686.norm_toL1UnitInterval_le`,
  `Papers.arxiv_2408_03686.continuousToL1ProdCLM`,
  `Papers.arxiv_2408_03686.continuousToL1ProdCLM_def`,
  `Papers.arxiv_2408_03686.continuousToL1ProdCLM_apply`

## Source correspondence

- `main.tex`:
  - Section 1, notation $B_X$ (`line 70`): `Papers.arxiv_2408_03686.posUnitBall`
  - Section 1, Example `\label{quasi KB yet not KB}` (`lines 115--140`):
    `Papers.arxiv_2408_03686.ContinuousPlusL1`, `Papers.arxiv_2408_03686.toL1UnitInterval`,
    `Papers.arxiv_2408_03686.continuousToL1ProdCLM`, `SequenceSpace.ConvergentSeq`,
    `Papers.arxiv_2408_03686.cOddCumSum`
  - Section 1, Example `\label{Example1 c_0}` (`lines 208--244`):
    `Papers.arxiv_2408_03686.cEvenPrefixSum`
  - Section 3 (`lines 522--531`): `Papers.arxiv_2408_03686.c0PrefixSum`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal ZeroAtInfty unitInterval

namespace Papers.arxiv_2408_03686

/-! ### Positive Unit Ball -/

/-- The positive part of the closed unit ball of a seminormed partially ordered additive
commutative group `E`: `(B_E)_+ = {x ∈ E | 0 ≤ x ∧ ‖x‖ ≤ 1}`. -/
def posUnitBall (E : Type*) [SeminormedAddCommGroup E] [PartialOrder E] : Set E :=
  {x : E | 0 ≤ x ∧ ‖x‖ ≤ 1}

section PosUnitBall

variable {E : Type*} [SeminormedAddCommGroup E] [PartialOrder E]

/-- Definitional unfolding of `Papers.arxiv_2408_03686.posUnitBall`. -/
theorem posUnitBall_def : posUnitBall E = {x : E | 0 ≤ x ∧ ‖x‖ ≤ 1} :=
  rfl

@[simp, grind =]
theorem mem_posUnitBall_iff {x : E} : x ∈ posUnitBall E ↔ 0 ≤ x ∧ ‖x‖ ≤ 1 :=
  Iff.rfl

/-- Any element of `posUnitBall E` is nonnegative. -/
theorem nonneg_of_mem_posUnitBall {x : E} (hx : x ∈ posUnitBall E) : 0 ≤ x :=
  hx.1

/-- Any element of `posUnitBall E` has norm at most `1`. -/
theorem norm_le_one_of_mem_posUnitBall {x : E} (hx : x ∈ posUnitBall E) : ‖x‖ ≤ 1 :=
  hx.2

/-- Zero belongs to `posUnitBall E`. -/
theorem zero_mem_posUnitBall : (0 : E) ∈ posUnitBall E :=
  ⟨le_rfl, by simp⟩

/-- `posUnitBall E` is always nonempty. -/
theorem posUnitBall_nonempty : (posUnitBall E).Nonempty :=
  ⟨0, zero_mem_posUnitBall⟩

/-- `posUnitBall E` is a subset of `Metric.closedBall 0 1`. -/
theorem posUnitBall_subset_closedBall : posUnitBall E ⊆ Metric.closedBall 0 1 := fun _ hx ↦ by
  simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2

/-- Any sequence lying in `posUnitBall E` has norm-bounded range. -/
theorem isBounded_range_of_mem_posUnitBall {x : ℕ → E} (hx_ball : ∀ n, x n ∈ posUnitBall E) :
    Bornology.IsBounded (Set.range x) := by
  have hball : Bornology.IsBounded (Metric.closedBall (0 : E) 1) := Metric.isBounded_closedBall
  refine hball.subset ?_
  rintro _ ⟨n, rfl⟩
  exact posUnitBall_subset_closedBall (hx_ball n)

/-- Any norm-bounded monotone sequence in `E_+` can be positively rescaled into `posUnitBall E`. -/
theorem exists_posUnitBall_rescale [NormedSpace ℝ E] [PosSMulMono ℝ E]
    {x : ℕ → E} (hx_mono : Monotone x) (hx0 : ∀ n, 0 ≤ x n)
    (hbdd : Bornology.IsBounded (Set.range x)) :
    ∃ M : ℝ, 0 < M ∧ Monotone (fun n ↦ M⁻¹ • x n) ∧
      ∀ n, M⁻¹ • x n ∈ posUnitBall E := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := 0).mp hbdd
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨M, hM_pos, fun _ _ hmn ↦
    smul_le_smul_of_nonneg_left (hx_mono hmn) (inv_nonneg.mpr hM_pos.le), fun n ↦ ?_⟩
  refine mem_posUnitBall_iff.mpr ⟨smul_nonneg (inv_nonneg.mpr hM_pos.le) (hx0 n), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
  have hxn : ‖x n‖ ≤ M :=
    (mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)).trans (le_max_left C 1)
  exact (mul_le_mul_of_nonneg_left hxn (inv_nonneg.mpr hM_pos.le)).trans_eq
    (inv_mul_cancel₀ hM_pos.ne')

end PosUnitBall

/-! ### Scoped Banach-Lattice Instances on `ContinuousMap` and `Prod` -/

section ContinuousMapAndProdInstances

variable {α R E E₁ E₂ : Type*} [TopologicalSpace α]

/-- Pointwise nonnegative scalar monotonicity on `C(α, E)`. -/
scoped instance instPosSMulMonoContinuousMap [Zero R] [Preorder R] [TopologicalSpace E]
    [PartialOrder E] [SMul R E] [ContinuousConstSMul R E] [PosSMulMono R E] :
    PosSMulMono R C(α, E) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg x := smul_le_smul_of_nonneg_left (hfg x) hc

/-- Solid supremum norm on `C(α, E)` for compact `α`. -/
scoped instance instHasSolidNormContinuousMap [CompactSpace α] [NormedAddCommGroup E] [Lattice E]
    [TopologicalLattice E] [HasSolidNorm E] : HasSolidNorm C(α, E) where
  solid _ g hfg :=
    (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x ↦
      (HasSolidNorm.solid (hfg x)).trans (g.norm_coe_le_norm x)

/-- Solid `max`-product norm on `E₁ × E₂`. -/
scoped instance instHasSolidNormProd [NormedAddCommGroup E₁] [Lattice E₁] [HasSolidNorm E₁]
    [NormedAddCommGroup E₂] [Lattice E₂] [HasSolidNorm E₂] :
    HasSolidNorm (E₁ × E₂) where
  solid _ _ hxy := max_le_max (HasSolidNorm.solid hxy.1) (HasSolidNorm.solid hxy.2)

end ContinuousMapAndProdInstances

/-! ### Scoped Banach-Lattice Structure on `lp` -/

section LpLattice

variable {α : Type*} {E : α → Type*} {p : ℝ≥0∞}
variable [∀ i, NormedAddCommGroup (E i)]

/-- Pointwise partial order on `lp E p`. -/
scoped instance instPartialOrderLp [∀ i, PartialOrder (E i)] : PartialOrder (lp E p) :=
  PartialOrder.lift (fun f : lp E p ↦ (f : ∀ i, E i)) Subtype.coe_injective

/-- Coercion to functions respects `≤` on `lp E p`. -/
@[simp]
theorem lp_coeFn_le [∀ i, PartialOrder (E i)] (f g : lp E p) : (f : ∀ i, E i) ≤ g ↔ f ≤ g :=
  Iff.rfl

/-- Pointwise characterization of `≤` on `lp E p`. -/
theorem lp_le_iff [∀ i, PartialOrder (E i)] {f g : lp E p} : f ≤ g ↔ ∀ i, f i ≤ g i :=
  Iff.rfl

/-- Pointwise characterization of `0 ≤ f` on `lp E p`. -/
theorem lp_nonneg_iff [∀ i, PartialOrder (E i)] {f : lp E p} : 0 ≤ f ↔ ∀ i, 0 ≤ f i :=
  Iff.rfl

section LatticeOps

variable [∀ i, Lattice (E i)] [∀ i, IsOrderedAddMonoid (E i)] [∀ i, HasSolidNorm (E i)]

/-- Pointwise binary supremum on `lp E p`. -/
scoped instance instSupLp : Max (lp E p) where
  max f g :=
    ⟨(⇑f ⊔ ⇑g : ∀ i, E i), (f.2.norm.add g.2.norm).mono fun i ↦ norm_sup_le_add (f i) (g i)⟩

/-- Pointwise binary infimum on `lp E p`. -/
scoped instance instInfLp : Min (lp E p) where
  min f g :=
    ⟨(⇑f ⊓ ⇑g : ∀ i, E i), (f.2.norm.add g.2.norm).mono fun i ↦ norm_inf_le_add (f i) (g i)⟩

/-- Coercion of `f ⊔ g` in `lp E p` to a function equals `⇑f ⊔ ⇑g`. -/
@[simp, norm_cast]
theorem lp_coeFn_sup (f g : lp E p) : ⇑(f ⊔ g) = ⇑f ⊔ ⇑g :=
  rfl

/-- Coordinatewise evaluation of `f ⊔ g` in `lp E p`. -/
theorem lp_sup_apply (f g : lp E p) (i : α) : (f ⊔ g) i = f i ⊔ g i :=
  rfl

/-- Coercion of `f ⊓ g` in `lp E p` to a function equals `⇑f ⊓ ⇑g`. -/
@[simp, norm_cast]
theorem lp_coeFn_inf (f g : lp E p) : ⇑(f ⊓ g) = ⇑f ⊓ ⇑g :=
  rfl

/-- Coordinatewise evaluation of `f ⊓ g` in `lp E p`. -/
theorem lp_inf_apply (f g : lp E p) (i : α) : (f ⊓ g) i = f i ⊓ g i :=
  rfl

/-- Pointwise lattice structure on `lp E p`. -/
scoped instance instLatticeLp : Lattice (lp E p) :=
  Subtype.coe_injective.lattice (fun f : lp E p ↦ (f : ∀ i, E i))
    .rfl .rfl lp_coeFn_sup lp_coeFn_inf

/-- Coercion of `|f|` in `lp E p` to a function equals `|⇑f|`. -/
@[simp, norm_cast]
theorem lp_coeFn_abs (f : lp E p) : ⇑|f| = |⇑f| :=
  rfl

/-- Coordinatewise evaluation of `|f|` in `lp E p`. -/
theorem lp_abs_apply (f : lp E p) (i : α) : |f| i = |f i| :=
  rfl

/-- Coercion of `f⁺` in `lp E p` to a function equals `(⇑f)⁺`. -/
@[simp, norm_cast]
theorem lp_coeFn_posPart (f : lp E p) : ⇑f⁺ = (⇑f)⁺ :=
  rfl

/-- Coordinatewise evaluation of `f⁺` in `lp E p`. -/
theorem lp_posPart_apply (f : lp E p) (i : α) : f⁺ i = (f i)⁺ :=
  rfl

/-- Coercion of `f⁻` in `lp E p` to a function equals `(⇑f)⁻`. -/
@[simp, norm_cast]
theorem lp_coeFn_negPart (f : lp E p) : ⇑f⁻ = (⇑f)⁻ :=
  rfl

/-- Coordinatewise evaluation of `f⁻` in `lp E p`. -/
theorem lp_negPart_apply (f : lp E p) (i : α) : f⁻ i = (f i)⁻ :=
  rfl

/-- Solid norm instance on `lp E p` for `1 ≤ p`. -/
scoped instance instHasSolidNormLp [Fact (1 ≤ p)] : HasSolidNorm (lp E p) where
  solid _ _ hxy :=
    lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun i ↦
      HasSolidNorm.solid (lp_le_iff.mp hxy i)

end LatticeOps

/-- Pointwise ordered additive monoid structure on `lp E p`. -/
scoped instance instIsOrderedAddMonoidLp [∀ i, PartialOrder (E i)]
    [∀ i, IsOrderedAddMonoid (E i)] : IsOrderedAddMonoid (lp E p) :=
  Function.Injective.isOrderedAddMonoid (fun f : lp E p ↦ (f : ∀ i, E i))
    (fun _ _ ↦ rfl) .rfl

/-- Nonnegative scalar monotonicity on `lp E p`. -/
scoped instance instPosSMulMonoLp {𝕜 : Type*} [NormedRing 𝕜] [PartialOrder 𝕜]
    [∀ i, Module 𝕜 (E i)] [∀ i, IsBoundedSMul 𝕜 (E i)]
    [∀ i, PartialOrder (E i)] [∀ i, PosSMulMono 𝕜 (E i)] : PosSMulMono 𝕜 (lp E p) where
  smul_le_smul_of_nonneg_left _ ha _ _ hxy i := smul_le_smul_of_nonneg_left (hxy i) ha

/-- A single-coordinate vector `lp.single p i a` is nonnegative whenever `0 ≤ a`. -/
theorem lp_single_nonneg [DecidableEq α] [∀ i, PartialOrder (E i)] {i : α} {a : E i}
    (ha : 0 ≤ a) : 0 ≤ lp.single p i a := by
  intro j
  simp only [lp.coeFn_zero, Pi.zero_apply, lp.single_apply]
  exact Pi.single_nonneg.mpr ha j

end LpLattice

/-! ### Scoped Banach-Lattice Structure on `SequenceSpace.ConvergentSeq ℝ` -/

section ConvergentSeqLattice

open SequenceSpace

/-- `SequenceSpace.ConvergentSeq ℝ` is closed under pointwise supremum. -/
theorem convergentSeq_sup_mem {x y : lp (fun _ : ℕ ↦ ℝ) ∞}
    (hx : x ∈ ConvergentSeq ℝ) (hy : y ∈ ConvergentSeq ℝ) : x ⊔ y ∈ ConvergentSeq ℝ := by
  rw [mem_convergentSeq_iff, memConvergentSeq_def] at hx hy ⊢
  obtain ⟨lx, hx⟩ := hx
  obtain ⟨ly, hy⟩ := hy
  exact ⟨lx ⊔ ly, (hx.max hy).congr fun n ↦ by rw [lp_sup_apply]⟩

/-- `SequenceSpace.ConvergentSeq ℝ` is closed under pointwise infimum. -/
theorem convergentSeq_inf_mem {x y : lp (fun _ : ℕ ↦ ℝ) ∞}
    (hx : x ∈ ConvergentSeq ℝ) (hy : y ∈ ConvergentSeq ℝ) : x ⊓ y ∈ ConvergentSeq ℝ := by
  rw [mem_convergentSeq_iff, memConvergentSeq_def] at hx hy ⊢
  obtain ⟨lx, hx⟩ := hx
  obtain ⟨ly, hy⟩ := hy
  exact ⟨lx ⊓ ly, (hx.min hy).congr fun n ↦ by rw [lp_inf_apply]⟩

/-- Pointwise binary supremum on `SequenceSpace.ConvergentSeq ℝ`. -/
noncomputable scoped instance instSupConvergentSeq : Max (ConvergentSeq ℝ) where
  max x y := ⟨x.1 ⊔ y.1, convergentSeq_sup_mem x.2 y.2⟩

/-- Pointwise binary infimum on `SequenceSpace.ConvergentSeq ℝ`. -/
noncomputable scoped instance instInfConvergentSeq : Min (ConvergentSeq ℝ) where
  min x y := ⟨x.1 ⊓ y.1, convergentSeq_inf_mem x.2 y.2⟩

/-- Pointwise lattice structure on `SequenceSpace.ConvergentSeq ℝ`, compatible with
`Subtype.partialOrder` and `Submodule.toIsOrderedAddMonoid`. -/
noncomputable scoped instance instLatticeConvergentSeq : Lattice (ConvergentSeq ℝ) :=
  Subtype.coe_injective.lattice (Subtype.val : ConvergentSeq ℝ → lp (fun _ : ℕ ↦ ℝ) ∞)
    .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Nonnegative scalar monotonicity on `SequenceSpace.ConvergentSeq ℝ`. -/
scoped instance instPosSMulMonoConvergentSeq : PosSMulMono ℝ (ConvergentSeq ℝ) where
  smul_le_smul_of_nonneg_left _ hc _ _ hxy :=
    Subtype.coe_le_coe.mp (smul_le_smul_of_nonneg_left (Subtype.coe_le_coe.mpr hxy) hc)

/-- Solid supremum norm on `SequenceSpace.ConvergentSeq ℝ`. -/
scoped instance instHasSolidNormConvergentSeq : HasSolidNorm (ConvergentSeq ℝ) where
  solid _ _ hxy := HasSolidNorm.solid (α := lp (fun _ : ℕ ↦ ℝ) ∞) hxy

/-- Coordinatewise characterization of `≤` on `SequenceSpace.ConvergentSeq ℝ`. -/
theorem convergentSeq_le_iff {x y : ConvergentSeq ℝ} : x ≤ y ↔ ∀ n, x.1 n ≤ y.1 n :=
  Iff.rfl

/-- Coordinatewise characterization of `0 ≤ x` on `SequenceSpace.ConvergentSeq ℝ`. -/
theorem convergentSeq_nonneg_iff {x : ConvergentSeq ℝ} : 0 ≤ x ↔ ∀ n, 0 ≤ x.1 n :=
  Iff.rfl

@[simp]
theorem convergentSeq_abs_apply (x : ConvergentSeq ℝ) (n : ℕ) : |x|.1 n = |x.1 n| :=
  rfl

@[simp]
theorem convergentSeq_sup_apply (x y : ConvergentSeq ℝ) (n : ℕ) :
    (x ⊔ y).1 n = x.1 n ⊔ y.1 n :=
  rfl

@[simp]
theorem convergentSeq_inf_apply (x y : ConvergentSeq ℝ) (n : ℕ) :
    (x ⊓ y).1 n = x.1 n ⊓ y.1 n :=
  rfl

/-- The constant-one sequence `cConstOne ℝ` is nonnegative. -/
theorem cConstOne_nonneg : 0 ≤ cConstOne ℝ :=
  convergentSeq_nonneg_iff.mpr fun n ↦ by rw [cConstOne_apply]; exact zero_le_one

/-- Every coordinate vector `cSingle ℝ k a` with `0 ≤ a` is nonnegative. -/
theorem cSingle_nonneg (k : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ cSingle ℝ k a :=
  convergentSeq_nonneg_iff.mpr fun n ↦ by
    rw [cSingle_apply]
    split_ifs
    · exact ha
    · exact le_rfl

/-- The limit functional `cLimCLM ℝ` is positive. -/
theorem cLimCLM_nonneg {x : ConvergentSeq ℝ} (hx : 0 ≤ x) : 0 ≤ cLimCLM ℝ x :=
  ge_of_tendsto (tendsto_cLimCLM ℝ x) (Eventually.of_forall fun n ↦ hx n)

/-- The limit functional `cLimCLM ℝ` is monotone. -/
theorem cLimCLM_mono : Monotone (cLimCLM ℝ) := by
  intro x y hxy
  rw [← sub_nonneg, ← map_sub]
  exact cLimCLM_nonneg (sub_nonneg.mpr hxy)

/-- The canonical embedding `c0ToConvergentSeqLI ℝ` preserves nonnegativity. -/
theorem c0ToConvergentSeqLI_nonneg {f : C₀(ℕ, ℝ)} (hf : 0 ≤ f) :
    0 ≤ c0ToConvergentSeqLI ℝ f :=
  convergentSeq_nonneg_iff.mpr fun n ↦ by
    rw [c0ToConvergentSeqLI_apply]
    exact ZeroAtInftyContinuousMap.le_def.mp hf n

/-- The canonical embedding `c0ToConvergentSeqLI ℝ` is monotone. -/
theorem c0ToConvergentSeqLI_mono : Monotone (c0ToConvergentSeqLI ℝ) :=
  fun _ _ h n ↦ by
    change (c0ToConvergentSeqLI ℝ _).1 n ≤ (c0ToConvergentSeqLI ℝ _).1 n
    rw [c0ToConvergentSeqLI_apply, c0ToConvergentSeqLI_apply]
    exact ZeroAtInftyContinuousMap.le_def.mp h n

/-- Every element of `posUnitBall (ConvergentSeq ℝ)` is bounded above by `cConstOne ℝ`. -/
theorem le_cConstOne_of_mem_posUnitBall {x : ConvergentSeq ℝ}
    (hx : x ∈ posUnitBall (ConvergentSeq ℝ)) : x ≤ cConstOne ℝ := by
  refine convergentSeq_le_iff.mpr fun n ↦ ?_
  rw [cConstOne_apply]
  exact (le_abs_self (x.1 n)).trans
    ((Real.norm_eq_abs _).symm.trans_le
      ((lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 n).trans (norm_le_one_of_mem_posUnitBall hx)))

/-- If a convergent sequence `x : SequenceSpace.ConvergentSeq ℝ` takes constant value `a` on even
indices and constant value `b` on odd indices, then `a = b`. -/
theorem eq_of_even_odd_apply {x : ConvergentSeq ℝ} {a b : ℝ}
    (he : ∀ k : ℕ, x.1 (2 * k) = a) (ho : ∀ k : ℕ, x.1 (2 * k + 1) = b) : a = b := by
  have hL := tendsto_cLimCLM ℝ x
  have heven : Tendsto (fun k : ℕ ↦ x.1 (2 * k)) atTop (𝓝 (cLimCLM ℝ x)) :=
    hL.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun m ↦ ⟨m, by omega⟩)
  have hodd : Tendsto (fun k : ℕ ↦ x.1 (2 * k + 1)) atTop (𝓝 (cLimCLM ℝ x)) :=
    hL.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun m ↦ ⟨m, by omega⟩)
  simp only [he] at heven
  simp only [ho] at hodd
  exact (tendsto_nhds_unique tendsto_const_nhds heven).trans
    (tendsto_nhds_unique hodd tendsto_const_nhds)

end ConvergentSeqLattice

/-! ### Canonical Sequence Witnesses and Example Spaces -/

section SequenceWitnesses

/-- The `n`-th prefix sum `∑ k < n, e_k` in `C₀(ℕ, ℝ)`. -/
noncomputable def c0PrefixSum (n : ℕ) : C₀(ℕ, ℝ) :=
  ∑ k ∈ Finset.range n, ZeroAtInftyContinuousMap.single k 1

/-- Definitional unfolding of `Papers.arxiv_2408_03686.c0PrefixSum`. -/
theorem c0PrefixSum_def (n : ℕ) :
    c0PrefixSum n = ∑ k ∈ Finset.range n, ZeroAtInftyContinuousMap.single k 1 :=
  rfl

@[simp]
theorem c0PrefixSum_apply (n m : ℕ) : c0PrefixSum n m = if m < n then 1 else 0 := by
  rw [c0PrefixSum_def, ZeroAtInftyContinuousMap.sum_single_apply]
  simp only [Finset.mem_range]

/-- The sequence `c0PrefixSum` is monotone in `C₀(ℕ, ℝ)`. -/
theorem monotone_c0PrefixSum : Monotone c0PrefixSum := by
  intro m n hmn
  refine ZeroAtInftyContinuousMap.le_def.mpr fun k ↦ ?_
  rw [c0PrefixSum_apply, c0PrefixSum_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · norm_num
  · exact le_rfl

/-- Every term `c0PrefixSum n` lies in `posUnitBall C₀(ℕ, ℝ)`. -/
theorem c0PrefixSum_mem_posUnitBall (n : ℕ) : c0PrefixSum n ∈ posUnitBall C₀(ℕ, ℝ) := by
  refine mem_posUnitBall_iff.mpr ⟨ZeroAtInftyContinuousMap.le_def.mpr fun k ↦ ?_, ?_⟩
  · rw [c0PrefixSum_apply]
    split_ifs <;> norm_num
  · refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun k ↦ ?_
    rw [c0PrefixSum_apply]
    split_ifs <;> simp

/-- The `n`-th odd-coordinate cumulative sum `∑ k < n, e_{2k+1}` in
`SequenceSpace.ConvergentSeq ℝ`. -/
noncomputable def cOddCumSum (n : ℕ) : SequenceSpace.ConvergentSeq ℝ :=
  ∑ k ∈ Finset.range n, SequenceSpace.cSingle ℝ (2 * k + 1) 1

/-- Definitional unfolding of `Papers.arxiv_2408_03686.cOddCumSum`. -/
theorem cOddCumSum_def (n : ℕ) :
    cOddCumSum n = ∑ k ∈ Finset.range n, SequenceSpace.cSingle ℝ (2 * k + 1) 1 :=
  rfl

@[simp]
theorem cOddCumSum_apply_even (n m : ℕ) : (cOddCumSum n).1 (2 * m) = 0 := by
  rw [cOddCumSum_def, Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [SequenceSpace.cSingle_apply, ite_eq_right_iff]
  intro h
  omega

@[simp]
theorem cOddCumSum_apply_odd (n m : ℕ) :
    (cOddCumSum n).1 (2 * m + 1) = if m < n then 1 else 0 := by
  rw [cOddCumSum_def, Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
  split_ifs with hm
  · rw [Finset.sum_eq_single m]
    · simp [SequenceSpace.cSingle_apply]
    · intro k _ hk
      rw [SequenceSpace.cSingle_apply, ite_eq_right_iff]
      intro h
      omega
    · intro hmem
      exact (hmem (Finset.mem_range.mpr hm)).elim
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : k < n := Finset.mem_range.mp hk
    rw [SequenceSpace.cSingle_apply, ite_eq_right_iff]
    intro h
    omega

/-- Every term `cOddCumSum n` is nonnegative. -/
theorem cOddCumSum_nonneg (n : ℕ) : 0 ≤ cOddCumSum n :=
  Finset.sum_nonneg fun k _ ↦ cSingle_nonneg (2 * k + 1) zero_le_one

/-- Every term `cOddCumSum n` is bounded above by `SequenceSpace.cConstOne ℝ`. -/
theorem cOddCumSum_le_cConstOne (n : ℕ) : cOddCumSum n ≤ SequenceSpace.cConstOne ℝ := by
  refine convergentSeq_le_iff.mpr fun j ↦ ?_
  rw [SequenceSpace.cConstOne_apply]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [cOddCumSum_apply_even]
    exact zero_le_one
  · rw [cOddCumSum_apply_odd]
    split_ifs <;> norm_num

/-- The sequence `cOddCumSum` is monotone in `SequenceSpace.ConvergentSeq ℝ`. -/
theorem monotone_cOddCumSum : Monotone cOddCumSum := fun _ _ hmn ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun k _ _ ↦
    cSingle_nonneg (2 * k + 1) zero_le_one

/-- Every term `cOddCumSum n` lies in `posUnitBall (SequenceSpace.ConvergentSeq ℝ)`. -/
theorem cOddCumSum_mem_posUnitBall (n : ℕ) :
    cOddCumSum n ∈ posUnitBall (SequenceSpace.ConvergentSeq ℝ) :=
  mem_posUnitBall_iff.mpr ⟨cOddCumSum_nonneg n,
    (norm_le_norm_of_nonneg_of_le (cOddCumSum_nonneg n) (cOddCumSum_le_cConstOne n)).trans_eq
      (SequenceSpace.norm_cConstOne ℝ)⟩

/-- The `n`-th even-coordinate prefix sum `∑ k < n, e_{2k}` in `SequenceSpace.ConvergentSeq ℝ`. -/
noncomputable def cEvenPrefixSum (n : ℕ) : SequenceSpace.ConvergentSeq ℝ :=
  ∑ k ∈ Finset.range n, SequenceSpace.cSingle ℝ (2 * k) 1

/-- Definitional unfolding of `Papers.arxiv_2408_03686.cEvenPrefixSum`. -/
theorem cEvenPrefixSum_def (n : ℕ) :
    cEvenPrefixSum n = ∑ k ∈ Finset.range n, SequenceSpace.cSingle ℝ (2 * k) 1 :=
  rfl

@[simp]
theorem cEvenPrefixSum_apply (n j : ℕ) :
    (cEvenPrefixSum n).1 j = if j % 2 = 0 ∧ j / 2 < n then 1 else 0 := by
  rw [cEvenPrefixSum_def, Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single (j / 2)]
    · rw [SequenceSpace.cSingle_apply, ite_eq_left_iff]
      intro h
      omega
    · intro k _ hk
      rw [SequenceSpace.cSingle_apply, ite_eq_right_iff]
      intro h
      omega
    · intro hmem
      exact (hmem (Finset.mem_range.mpr hj.2)).elim
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : k < n := Finset.mem_range.mp hk
    rw [SequenceSpace.cSingle_apply, ite_eq_right_iff]
    intro h
    omega

/-- The sequence `cEvenPrefixSum` is monotone in `SequenceSpace.ConvergentSeq ℝ`. -/
theorem monotone_cEvenPrefixSum : Monotone cEvenPrefixSum := fun _ _ hmn ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun k _ _ ↦
    cSingle_nonneg (2 * k) zero_le_one

/-- Every term `cEvenPrefixSum n` lies in `posUnitBall (SequenceSpace.ConvergentSeq ℝ)`. -/
theorem cEvenPrefixSum_mem_posUnitBall (n : ℕ) :
    cEvenPrefixSum n ∈ posUnitBall (SequenceSpace.ConvergentSeq ℝ) := by
  refine mem_posUnitBall_iff.mpr ⟨Finset.sum_nonneg fun k _ ↦
    cSingle_nonneg (2 * k) zero_le_one, ?_⟩
  refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
  change ‖(cEvenPrefixSum n).1 j‖ ≤ 1
  rw [cEvenPrefixSum_apply]
  split_ifs <;> simp

end SequenceWitnesses

section ContinuousPlusL1Space

/-- The Banach lattice $E = C([0, 1], \mathbb{R}) \oplus L^1([0, 1])$. -/
abbrev ContinuousPlusL1 : Type :=
  C(unitInterval, ℝ) × Lp ℝ 1 (volume : Measure unitInterval)

/-- The canonical continuous linear inclusion $C([0, 1], \mathbb{R}) \to_L L^1([0, 1])$. -/
noncomputable def toL1UnitInterval :
    C(unitInterval, ℝ) →L[ℝ] Lp ℝ 1 (volume : Measure unitInterval) :=
  ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ

/-- Definitional unfolding of `Papers.arxiv_2408_03686.toL1UnitInterval`. -/
theorem toL1UnitInterval_def :
    toL1UnitInterval = ContinuousMap.toLp 1 (volume : Measure unitInterval) ℝ :=
  rfl

/-- `toL1UnitInterval φ` equals `φ` almost everywhere with respect to `volume` on `[0, 1]`. -/
theorem coeFn_toL1UnitInterval (φ : C(unitInterval, ℝ)) :
    (toL1UnitInterval φ : unitInterval → ℝ) =ᵐ[volume] φ := by
  rw [toL1UnitInterval_def]
  exact ContinuousMap.coeFn_toLp (volume : Measure unitInterval) φ

/-- The inclusion `toL1UnitInterval` is a positive operator. -/
theorem isPositive_toL1UnitInterval :
    ∀ φ : C(unitInterval, ℝ), 0 ≤ φ → 0 ≤ toL1UnitInterval φ := by
  intro φ hφ
  rw [← Lp.coeFn_nonneg]
  filter_upwards [coeFn_toL1UnitInterval φ] with t ht
  rw [ht]
  exact hφ t

/-- The inclusion `toL1UnitInterval` is norm-contractive. -/
theorem norm_toL1UnitInterval_le : ∀ φ : C(unitInterval, ℝ), ‖toL1UnitInterval φ‖ ≤ ‖φ‖ := by
  intro φ
  have hae : ∀ᵐ t ∂(volume : Measure unitInterval), ‖toL1UnitInterval φ t‖ ≤ ‖φ‖ := by
    filter_upwards [coeFn_toL1UnitInterval φ] with t ht
    rw [ht]
    exact φ.norm_coe_le_norm t
  exact (Lp.norm_le_of_ae_bound (norm_nonneg φ) hae).trans_eq (by simp [measureUnivNNReal])

/-- The continuous linear operator $(\phi, \psi) \mapsto (0, \iota(\phi))$ on
`ContinuousPlusL1`. -/
noncomputable def continuousToL1ProdCLM : ContinuousPlusL1 →L[ℝ] ContinuousPlusL1 :=
  ContinuousLinearMap.prod 0
    (toL1UnitInterval.comp
      (ContinuousLinearMap.fst ℝ C(unitInterval, ℝ) (Lp ℝ 1 (volume : Measure unitInterval))))

/-- Definitional unfolding of `Papers.arxiv_2408_03686.continuousToL1ProdCLM`. -/
theorem continuousToL1ProdCLM_def :
    continuousToL1ProdCLM =
      ContinuousLinearMap.prod 0
        (toL1UnitInterval.comp
          (ContinuousLinearMap.fst ℝ C(unitInterval, ℝ)
            (Lp ℝ 1 (volume : Measure unitInterval)))) :=
  rfl

@[simp]
theorem continuousToL1ProdCLM_apply (φ : C(unitInterval, ℝ))
    (ψ : Lp ℝ 1 (volume : Measure unitInterval)) :
    continuousToL1ProdCLM (φ, ψ) = (0, toL1UnitInterval φ) :=
  rfl

end ContinuousPlusL1Space

end Papers.arxiv_2408_03686
