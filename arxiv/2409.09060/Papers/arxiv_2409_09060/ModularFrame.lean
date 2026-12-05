module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
"Noncommutative Donoho-Elad-Gribonval-Nielsen-Fuchs Sparsity Theorem",
arXiv:2409.09060 (v1), https://arxiv.org/abs/2409.09060 (DOI: 10.7153/mia-2025-28-33).
Original paper copyright (c) 2024 K. Mahesh Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2409_09060/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Left Hilbert `C*`-Modules, Standard Modules, and Frank--Larson Modular Frames

This module develops the Hilbert `C*`-module and Frank--Larson modular frame infrastructure for
K. Mahesh Krishna's noncommutative Donoho--Elad--Gribonval--Nielsen--Fuchs sparsity theorem
(`arXiv:2409.09060v1`).

In Mathlib, `CStarModule A E` equips a left `A`-module `E` with an `A`-valued sesquilinear inner
product `⟪x, y⟫_A` that is `A`-linear in the second variable (`⟪x, a • y⟫_A = a * ⟪x, y⟫_A`),
conjugate-symmetric (`star ⟪x, y⟫_A = ⟪y, x⟫_A`), and satisfies `⟪x, y⟫_A = y * star x` on `A`
itself (`WithCStarModule.inner_def`) and `⟪x, y⟫_A = ∑ j, y j * star (x j)` on the standard module
`C⋆ᵐᵒᵈ(A, ι → A)` (`WithCStarModule.pi_inner`). Consequently, the source paper's left-linear
inner product `⟨u, v⟩` is directly `⟪v, u⟫_A` (`inner A v u`), with zero opposite-ring wrappers.

## Main declarations

All declarations live in `namespace Papers.arxiv_2409_09060.CStarModule`.

* `one_op_smul`, `norm_inner_symm`, `pi_inner_apply_eq_sum_mul_star`,
  `pi_norm_eq_sqrt_norm_sum_mul_star`: unital action, inner-product norm symmetry, and
  standard-module `A`-inner-product and `ℓ₂`-norm identities on `C⋆ᵐᵒᵈ(A, ι → A)`.
* `stdBasis`, `l1Norm`, `l0Count`, `restrict`: canonical coordinate basis `e_j`, coordinate `ℓ₁`
  norm `∑ j, ‖d j‖`, support cardinality `‖d‖₀`, and coordinate restriction `d_M` on
  `C⋆ᵐᵒᵈ(A, ι → A)`, together with norm-comparison, support-decomposition, and
  complement-disjointness lemmas.
* `modularAnalysisLinearMap`, `modularSynthesisLinearMap`, `modularAnalysisAdjointableMap`,
  `modularFrameEnd`, `mutualCoherence`: modular analysis morphism
  `θ_τ : E →ₗ[A] C⋆ᵐᵒᵈ(A, ι → A)`, modular synthesis morphism `θ_τ* : C⋆ᵐᵒᵈ(A, ι → A) →ₗ[A] E`,
  their `A`-adjointness, bundled frame operator `S_τ : AdjointableEnd A E`, and off-diagonal
  mutual coherence `max_{j ≠ k} ‖⟪τ j, τ k⟫_A‖`.
* `HasModularFrameBounds`, `IsModularFrame`, `HasUnitInnerProduct`, `IsUnitInnerProductFrame`:
  Frank--Larson modular frame predicates, invertibility of the frame operator
  (`IsModularFrame.isUnit_modularFrameEnd`), surjectivity of synthesis
  (`IsModularFrame.surjective_modularSynthesisLinearMap`), automatic finite generation
  (`IsModularFrame.module_finite`), and exact equivalence at `A = ℂ` with `FiniteFrame.HasBounds`
  and `FiniteFrame.IsFrame`.

## Source correspondence

* `DONOHOELAD.tex`, Section 1, Definition 1.4 (lines 142--151, left Hilbert `C*`-module over a
  unital `C*`-algebra): Mathlib's `CStarModule A E` together with `one_op_smul` and
  `norm_inner_symm`.
* `DONOHOELAD.tex`, Section 2, Definition 2.1 and unit inner product (lines 160--169):
  `HasModularFrameBounds`, `IsModularFrame`, `isModularFrame_iff_exists_pos`,
  `HasUnitInnerProduct`, `IsUnitInnerProductFrame`, `HasUnitInnerProduct.norm_eq_one`,
  `IsModularFrame.isUnit_modularFrameEnd`, `IsModularFrame.surjective_modularSynthesisLinearMap`,
  `IsModularFrame.module_finite`, `hasModularFrameBounds_complex_iff`,
  `isModularFrame_complex_iff`, `hasUnitInnerProduct_complex_iff`.
* `DONOHOELAD.tex`, Section 2, standard left Hilbert `C*`-module `𝒜ⁿ`, `ℓ₂`/`ℓ₁`/`ℓ₀` quantities,
  canonical basis `e_j`, and coordinate restriction `d_M` (lines 170--181, 203--206):
  `pi_inner_apply_eq_sum_mul_star`, `pi_norm_eq_sqrt_norm_sum_mul_star`, `stdBasis`, `l1Norm`,
  `l0Count`, `restrict`.
* `DONOHOELAD.tex`, Section 2, modular analysis and synthesis morphisms `θ_τ`, `θ_τ*` and mutual
  coherence (lines 182--189, 266--268): `modularAnalysisLinearMap`, `modularSynthesisLinearMap`,
  `isAdjointPair_modularAnalysis_modularSynthesis`, `modularAnalysisAdjointableMap`,
  `modularFrameEnd`, `mutualCoherence`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder WithCStarModule ENNReal CStarAlgebra
open CStarModule

namespace Papers.arxiv_2409_09060.CStarModule

/-! ### Left Hilbert `C*`-Module Unital, Symmetry, and Standard-Module Helpers -/

section AlgebraicAndNormHelpers

/-- Unital scalar identity `(1 : A) • x = x` on a Hilbert `C*`-module over a unital ring `A`. -/
@[simp, grind =]
theorem one_op_smul {A E : Type*} [Ring A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
    [PartialOrder A] [Norm A] [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]
    (x : E) : (1 : A) • x = x :=
  ext_inner_left A fun _ ↦ by rw [inner_op_smul_right, one_mul]

/-- Symmetry `‖⟪x, y⟫_A‖ = ‖⟪y, x⟫_A‖` of the `C*`-norm of the `A`-valued inner product. -/
theorem norm_inner_symm {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E] (x y : E) :
    ‖⟪x, y⟫_A‖ = ‖⟪y, x⟫_A‖ := by
  rw [← star_inner, norm_star]

/-- On the standard left Hilbert `C*`-module `C⋆ᵐᵒᵈ(A, ι → A)`, the `A`-valued inner product
satisfies `⟪b, a⟫_A = ∑ j, a j * star (b j)`. -/
theorem pi_inner_apply_eq_sum_mul_star {A ι : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype ι] (b a : C⋆ᵐᵒᵈ(A, ι → A)) :
    ⟪b, a⟫_A = ∑ j, a j * star (b j) :=
  rfl

/-- On the standard left Hilbert `C*`-module `C⋆ᵐᵒᵈ(A, ι → A)`, the Hilbert `C*`-module norm
satisfies `‖a‖ = √‖∑ j, a j * star (a j)‖`. -/
theorem pi_norm_eq_sqrt_norm_sum_mul_star {A ι : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype ι] (a : C⋆ᵐᵒᵈ(A, ι → A)) :
    ‖a‖ = √‖∑ j, a j * star (a j)‖ :=
  WithCStarModule.pi_norm a

end AlgebraicAndNormHelpers

/-! ### Canonical Basis, `ℓ₁` Norm, `ℓ₀` Support Count, and Coordinate Restriction -/

section StdBasis

/-- The `j`-th canonical basis element `e_j` of the standard module `C⋆ᵐᵒᵈ(A, ι → A)`, taking
value `1` at coordinate `j` and `0` elsewhere. -/
noncomputable def stdBasis (A : Type*) [Zero A] [One A] {ι : Type*} [DecidableEq ι] (j : ι) :
    C⋆ᵐᵒᵈ(A, ι → A) :=
  (WithCStarModule.equiv A (ι → A)).symm (Pi.single j 1)

/-- Definitional equation for `CStarModule.stdBasis`. -/
theorem stdBasis_def (A : Type*) [Zero A] [One A] {ι : Type*} [DecidableEq ι] (j : ι) :
    stdBasis A j = (WithCStarModule.equiv A (ι → A)).symm (Pi.single j 1) :=
  rfl

@[simp, grind =]
theorem stdBasis_apply {A ι : Type*} [Zero A] [One A] [DecidableEq ι] (j k : ι) :
    stdBasis A j k = (Pi.single j 1 : ι → A) k :=
  rfl

/-- Coordinate evaluation `stdBasis A j j = 1` on the diagonal. -/
theorem stdBasis_apply_self {A ι : Type*} [Zero A] [One A] [DecidableEq ι] (j : ι) :
    stdBasis A j j = 1 :=
  Pi.single_eq_same j 1

/-- Coordinate evaluation `stdBasis A j k = 0` off the diagonal (`k ≠ j`). -/
theorem stdBasis_apply_of_ne {A ι : Type*} [Zero A] [One A] [DecidableEq ι] {j k : ι}
    (h : k ≠ j) : stdBasis A j k = 0 :=
  Pi.single_eq_of_ne h 1

/-- Pairing against the `k`-th canonical basis element extracts the `k`-th coordinate:
`⟪stdBasis A k, a⟫_A = a k`. -/
@[simp, grind =]
theorem inner_stdBasis_left {A ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Fintype ι] [DecidableEq ι] (k : ι) (a : C⋆ᵐᵒᵈ(A, ι → A)) :
    ⟪stdBasis A k, a⟫_A = a k := by
  rw [stdBasis_def, WithCStarModule.inner_single_left, WithCStarModule.inner_def, star_one,
    mul_one]

private lemma pi_sum_apply {A ι κ : Type*} [AddCommGroup A] (s : Finset κ)
    (f : κ → C⋆ᵐᵒᵈ(A, ι → A)) (k : ι) :
    (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := by
  change (WithCStarModule.addEquiv A (ι → A)) (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k
  rw [map_sum, Finset.sum_apply]
  rfl

/-- Coordinate expansion `∑ j, a j • stdBasis A j = a` in `C⋆ᵐᵒᵈ(A, ι → A)`. -/
theorem sum_smul_stdBasis {A ι : Type*} [Ring A] [Fintype ι] [DecidableEq ι]
    (a : C⋆ᵐᵒᵈ(A, ι → A)) : ∑ j, a j • stdBasis A j = a := by
  refine WithCStarModule.ext fun k ↦ ?_
  rw [pi_sum_apply, Finset.sum_eq_single k]
  · rw [WithCStarModule.smul_apply, stdBasis_apply_self, smul_eq_mul, mul_one]
  · intro j _ hjk
    rw [WithCStarModule.smul_apply, stdBasis_apply_of_ne hjk.symm, smul_eq_mul, mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

end StdBasis

section L1Norm

/-- Coordinate `ℓ₁` norm `‖d‖₁ := ∑ j, ‖d j‖` on `C⋆ᵐᵒᵈ(A, ι → A)`. -/
noncomputable def l1Norm {A ι : Type*} [SeminormedAddCommGroup A] [Fintype ι]
    (d : C⋆ᵐᵒᵈ(A, ι → A)) : ℝ :=
  ∑ j, ‖d j‖

/-- Definitional equation for `CStarModule.l1Norm`. -/
theorem l1Norm_def {A ι : Type*} [SeminormedAddCommGroup A] [Fintype ι]
    (d : C⋆ᵐᵒᵈ(A, ι → A)) : l1Norm d = ∑ j, ‖d j‖ :=
  rfl

@[simp, grind =]
theorem l1Norm_zero {A ι : Type*} [SeminormedAddCommGroup A] [Fintype ι] :
    l1Norm (0 : C⋆ᵐᵒᵈ(A, ι → A)) = 0 := by
  simp [l1Norm_def]

@[simp, grind =]
theorem l1Norm_neg {A ι : Type*} [SeminormedAddCommGroup A] [Fintype ι]
    (d : C⋆ᵐᵒᵈ(A, ι → A)) : l1Norm (-d) = l1Norm d := by
  simp [l1Norm_def]

/-- Nonnegativity `0 ≤ l1Norm d` of the coordinate `ℓ₁` norm. -/
theorem l1Norm_nonneg {A ι : Type*} [SeminormedAddCommGroup A] [Fintype ι]
    (d : C⋆ᵐᵒᵈ(A, ι → A)) : 0 ≤ l1Norm d :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp, grind =]
theorem l1Norm_eq_zero_iff {A ι : Type*} [NormedAddCommGroup A] [Fintype ι]
    {d : C⋆ᵐᵒᵈ(A, ι → A)} : l1Norm d = 0 ↔ d = 0 := by
  refine ⟨fun h ↦ WithCStarModule.ext fun j ↦ ?_, fun hd ↦ by rw [hd, l1Norm_zero]⟩
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ norm_nonneg (d i))).mp h j
    (Finset.mem_univ j)
  exact norm_eq_zero.mp hj

/-- Strict positivity `0 < l1Norm d` for any nonzero tuple `d ≠ 0`. -/
theorem l1Norm_pos_of_ne_zero {A ι : Type*} [NormedAddCommGroup A] [Fintype ι]
    {d : C⋆ᵐᵒᵈ(A, ι → A)} (hd : d ≠ 0) : 0 < l1Norm d :=
  lt_of_le_of_ne (l1Norm_nonneg d) (Ne.symm (mt l1Norm_eq_zero_iff.mp hd))

/-- Triangle inequality `l1Norm (c + d) ≤ l1Norm c + l1Norm d`. -/
theorem l1Norm_add_le {A ι : Type*} [SeminormedAddCommGroup A] [Fintype ι]
    (c d : C⋆ᵐᵒᵈ(A, ι → A)) : l1Norm (c + d) ≤ l1Norm c + l1Norm d := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ norm_add_le (c j) (d j)

/-- Triangle inequality `l1Norm (c - d) ≤ l1Norm c + l1Norm d`. -/
theorem l1Norm_sub_le {A ι : Type*} [SeminormedAddCommGroup A] [Fintype ι]
    (c d : C⋆ᵐᵒᵈ(A, ι → A)) : l1Norm (c - d) ≤ l1Norm c + l1Norm d := by
  rw [sub_eq_add_neg, ← l1Norm_neg d]
  exact l1Norm_add_le c (-d)

/-- Reverse triangle inequality `l1Norm c - l1Norm d ≤ l1Norm (c - d)`. -/
theorem sub_l1Norm_le {A ι : Type*} [SeminormedAddCommGroup A] [Fintype ι]
    (c d : C⋆ᵐᵒᵈ(A, ι → A)) : l1Norm c - l1Norm d ≤ l1Norm (c - d) := by
  have h : l1Norm c ≤ l1Norm (c - d) + l1Norm d := by
    simpa only [sub_add_cancel] using l1Norm_add_le (c - d) d
  linarith

/-- Comparison `‖d‖ ≤ l1Norm d` between the Hilbert `C*`-module norm and the coordinate `ℓ₁`
norm on `C⋆ᵐᵒᵈ(A, ι → A)`. -/
theorem norm_le_l1Norm {A ι : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Fintype ι] (d : C⋆ᵐᵒᵈ(A, ι → A)) : ‖d‖ ≤ l1Norm d :=
  WithCStarModule.pi_norm_le_sum_norm d

end L1Norm

section L0Count

/-- Coordinate `ℓ₀` support count `‖d‖₀ := (Function.support ⇑d).ncard` counting nonzero entries of
`d : C⋆ᵐᵒᵈ(A, ι → A)`. -/
noncomputable def l0Count {A ι : Type*} [Zero A] (d : C⋆ᵐᵒᵈ(A, ι → A)) : ℕ :=
  (Function.support (⇑d : ι → A)).ncard

/-- Definitional equation for `CStarModule.l0Count`. -/
theorem l0Count_def {A ι : Type*} [Zero A] (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    l0Count d = (Function.support (⇑d : ι → A)).ncard :=
  rfl

@[simp, grind =]
theorem l0Count_zero {A ι : Type*} [Zero A] : l0Count (0 : C⋆ᵐᵒᵈ(A, ι → A)) = 0 := by
  have h0 : (⇑(0 : C⋆ᵐᵒᵈ(A, ι → A)) : ι → A) = 0 := rfl
  rw [l0Count_def, h0, Function.support_zero, Set.ncard_empty]

@[simp, grind =]
theorem l0Count_neg {A ι : Type*} [AddGroup A] (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    l0Count (-d) = l0Count d := by
  have hneg : (⇑(-d) : ι → A) = -⇑d := rfl
  rw [l0Count_def, l0Count_def, hneg, Function.support_neg]

/-- On a finite index type with decidable equality on `A`, `l0Count d` equals the cardinality of
`Finset.univ.filter (fun j ↦ (⇑d : ι → A) j ≠ 0)`. -/
theorem l0Count_eq_card_filter {A ι : Type*} [Zero A] [Fintype ι] [DecidableEq A]
    (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    l0Count d = (Finset.univ.filter fun j ↦ (⇑d : ι → A) j ≠ 0).card := by
  have hset :
      Function.support (⇑d : ι → A) = ↑(Finset.univ.filter fun j ↦ (⇑d : ι → A) j ≠ 0) := by
    ext j
    simp only [Function.mem_support, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
  rw [l0Count_def, hset, Set.ncard_coe_finset]

@[simp, grind =]
theorem l0Count_eq_zero_iff {A ι : Type*} [Zero A] [Finite ι] {d : C⋆ᵐᵒᵈ(A, ι → A)} :
    l0Count d = 0 ↔ d = 0 := by
  rw [l0Count_def, Set.ncard_eq_zero (Set.toFinite _), Function.support_eq_empty_iff]
  exact ⟨fun h ↦ WithCStarModule.ext (congrFun h), fun hd ↦ funext fun j ↦ by rw [hd]; rfl⟩

/-- Strict positivity `0 < l0Count d` for any nonzero tuple `d ≠ 0` on a finite index type. -/
theorem l0Count_pos_of_ne_zero {A ι : Type*} [Zero A] [Finite ι] {d : C⋆ᵐᵒᵈ(A, ι → A)}
    (hd : d ≠ 0) : 0 < l0Count d :=
  Nat.pos_of_ne_zero (mt l0Count_eq_zero_iff.mp hd)

/-- Upper bound `l0Count d ≤ Fintype.card ι` on a finite index type. -/
theorem l0Count_le_card {A ι : Type*} [Zero A] [Fintype ι] (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    l0Count d ≤ Fintype.card ι := by
  calc l0Count d ≤ (Set.univ : Set ι).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card ι := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Subadditivity `l0Count (c + d) ≤ l0Count c + l0Count d` on a finite index type. -/
theorem l0Count_add_le {A ι : Type*} [AddZeroClass A] [Finite ι]
    (c d : C⋆ᵐᵒᵈ(A, ι → A)) : l0Count (c + d) ≤ l0Count c + l0Count d := by
  have hadd : (⇑(c + d) : ι → A) = ⇑c + ⇑d := rfl
  rw [l0Count_def, l0Count_def, l0Count_def, hadd]
  exact (Set.ncard_le_ncard (Function.support_add ⇑c ⇑d) (Set.toFinite _)).trans
    (Set.ncard_union_le _ _)

end L0Count

section Restrict

/-- Coordinate restriction `restrict s d` (`d_M` in the source paper), agreeing with `d` on `s`
and vanishing outside `s`. -/
noncomputable def restrict {A ι : Type*} [Zero A] (s : Set ι) (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    C⋆ᵐᵒᵈ(A, ι → A) :=
  (WithCStarModule.equiv A (ι → A)).symm (s.indicator ⇑d)

/-- Definitional equation for `CStarModule.restrict`. -/
theorem restrict_def {A ι : Type*} [Zero A] (s : Set ι) (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    restrict s d = (WithCStarModule.equiv A (ι → A)).symm (s.indicator ⇑d) :=
  rfl

@[simp, grind =]
theorem restrict_apply {A ι : Type*} [Zero A] (s : Set ι) (d : C⋆ᵐᵒᵈ(A, ι → A)) (j : ι) :
    restrict s d j = s.indicator (⇑d) j :=
  rfl

/-- Coordinate evaluation `restrict s d j = d j` for `j ∈ s`. -/
theorem restrict_of_mem {A ι : Type*} [Zero A] {s : Set ι} {j : ι} (hj : j ∈ s)
    (d : C⋆ᵐᵒᵈ(A, ι → A)) : restrict s d j = d j :=
  Set.indicator_of_mem hj ⇑d

/-- Coordinate evaluation `restrict s d j = 0` for `j ∉ s`. -/
theorem restrict_of_notMem {A ι : Type*} [Zero A] {s : Set ι} {j : ι} (hj : j ∉ s)
    (d : C⋆ᵐᵒᵈ(A, ι → A)) : restrict s d j = 0 :=
  Set.indicator_of_notMem hj ⇑d

@[simp, grind =]
theorem restrict_empty {A ι : Type*} [Zero A] (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    restrict (∅ : Set ι) d = 0 :=
  congrArg (WithCStarModule.equiv A (ι → A)).symm (Set.indicator_empty ⇑d)

@[simp, grind =]
theorem restrict_univ {A ι : Type*} [Zero A] (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    restrict (Set.univ : Set ι) d = d :=
  congrArg (WithCStarModule.equiv A (ι → A)).symm (Set.indicator_univ ⇑d)

@[simp, grind =]
theorem restrict_zero {A ι : Type*} [Zero A] (s : Set ι) :
    restrict s (0 : C⋆ᵐᵒᵈ(A, ι → A)) = 0 :=
  congrArg (WithCStarModule.equiv A (ι → A)).symm (Set.indicator_zero (M := A) (s := s))

@[simp, grind =]
theorem restrict_add {A ι : Type*} [AddCommGroup A] (s : Set ι) (c d : C⋆ᵐᵒᵈ(A, ι → A)) :
    restrict s (c + d) = restrict s c + restrict s d :=
  congrArg (WithCStarModule.equiv A (ι → A)).symm (Set.indicator_add s ⇑c ⇑d)

@[simp, grind =]
theorem restrict_neg {A ι : Type*} [AddCommGroup A] (s : Set ι) (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    restrict s (-d) = -restrict s d :=
  congrArg (WithCStarModule.equiv A (ι → A)).symm (Set.indicator_neg s ⇑d)

@[simp, grind =]
theorem restrict_sub {A ι : Type*} [AddCommGroup A] (s : Set ι) (c d : C⋆ᵐᵒᵈ(A, ι → A)) :
    restrict s (c - d) = restrict s c - restrict s d :=
  congrArg (WithCStarModule.equiv A (ι → A)).symm (Set.indicator_sub s ⇑c ⇑d)

@[simp, grind =]
theorem restrict_idem {A ι : Type*} [Zero A] (s : Set ι) (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    restrict s (restrict s d) = restrict s d := by
  have heq : s.indicator (⇑(restrict s d)) = (s ∩ s).indicator ⇑d :=
    Set.indicator_indicator s s ⇑d
  rw [Set.inter_self] at heq
  exact congrArg (WithCStarModule.equiv A (ι → A)).symm heq

/-- Decomposition `restrict s d + restrict sᶜ d = d` into complementary coordinate restrictions. -/
theorem restrict_add_restrict_compl {A ι : Type*} [AddCommGroup A] (s : Set ι)
    (d : C⋆ᵐᵒᵈ(A, ι → A)) : restrict s d + restrict sᶜ d = d :=
  congrArg (WithCStarModule.equiv A (ι → A)).symm (Set.indicator_self_add_compl s ⇑d)

/-- The `ℓ₁` norm of the restriction to a finite set `M` equals `∑ j ∈ M, ‖d j‖`. -/
theorem l1Norm_restrict_eq_sum_finset {A ι : Type*} [SeminormedAddCommGroup A] [Fintype ι]
    (M : Finset ι) (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    l1Norm (restrict (↑M : Set ι) d) = ∑ j ∈ M, ‖d j‖ := by
  classical
  rw [l1Norm_def]
  have hterm : ∀ j : ι, ‖restrict (↑M : Set ι) d j‖ = if j ∈ M then ‖d j‖ else 0 := fun j ↦ by
    by_cases hj : j ∈ M
    · rw [restrict_of_mem hj]
      simp only [hj, ↓reduceIte]
    · rw [restrict_of_notMem hj, norm_zero]
      simp only [hj, ↓reduceIte]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Additivity `l1Norm (restrict s d) + l1Norm (restrict sᶜ d) = l1Norm d` of the `ℓ₁` norm across
complementary coordinate subsets. -/
theorem l1Norm_restrict_add_l1Norm_restrict_compl {A ι : Type*} [SeminormedAddCommGroup A]
    [Fintype ι] (s : Set ι) (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    l1Norm (restrict s d) + l1Norm (restrict sᶜ d) = l1Norm d := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ s
  · rw [restrict_of_mem hj, restrict_of_notMem (Set.notMem_compl_iff.mpr hj), norm_zero, add_zero]
  · rw [restrict_of_notMem hj, restrict_of_mem (Set.mem_compl hj), norm_zero, zero_add]

/-- Expansion `restrict (↑M : Set ι) d = ∑ j ∈ M, d j • stdBasis A j` in the canonical basis. -/
theorem restrict_finset_eq_sum_stdBasis {A ι : Type*} [Ring A] [DecidableEq ι] (M : Finset ι)
    (d : C⋆ᵐᵒᵈ(A, ι → A)) : restrict (↑M : Set ι) d = ∑ j ∈ M, d j • stdBasis A j := by
  refine WithCStarModule.ext fun k ↦ ?_
  rw [pi_sum_apply]
  by_cases hk : k ∈ M
  · rw [restrict_of_mem hk, Finset.sum_eq_single k]
    · rw [WithCStarModule.smul_apply, stdBasis_apply_self, smul_eq_mul, mul_one]
    · intro j _ hjk
      rw [WithCStarModule.smul_apply, stdBasis_apply_of_ne hjk.symm, smul_eq_mul, mul_zero]
    · intro hk'
      exact absurd hk hk'
  · rw [restrict_of_notMem hk, Finset.sum_eq_zero]
    intro j hj
    have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
    rw [WithCStarModule.smul_apply, stdBasis_apply_of_ne hkj, smul_eq_mul, mul_zero]

/-- Support cardinality bound `l0Count (restrict s d) ≤ s.ncard` on a finite index type. -/
theorem l0Count_restrict_le_ncard {A ι : Type*} [Zero A] [Finite ι] (s : Set ι)
    (d : C⋆ᵐᵒᵈ(A, ι → A)) : l0Count (restrict s d) ≤ s.ncard :=
  Set.ncard_le_ncard Set.support_indicator_subset (Set.toFinite s)

/-- Support cardinality bound `l0Count (restrict (↑M : Set ι) d) ≤ M.card` for a `Finset` `M`. -/
theorem l0Count_restrict_finset_le_card {A ι : Type*} [Zero A] (M : Finset ι)
    (d : C⋆ᵐᵒᵈ(A, ι → A)) : l0Count (restrict (↑M : Set ι) d) ≤ M.card :=
  (Set.ncard_le_ncard Set.support_indicator_subset M.finite_toSet).trans_eq (Set.ncard_coe_finset M)

/-- Restricting a tuple `c` to its own support leaves `c` unchanged. -/
theorem restrict_support_self {A ι : Type*} [Zero A] (c : C⋆ᵐᵒᵈ(A, ι → A)) :
    restrict (Function.support ⇑c) c = c :=
  congrArg (WithCStarModule.equiv A (ι → A)).symm (Set.indicator_support (f := ⇑c))

/-- Restricting a tuple `c` to the complement of its support yields `0`. -/
theorem restrict_compl_support_self {A ι : Type*} [Zero A] (c : C⋆ᵐᵒᵈ(A, ι → A)) :
    restrict (Function.support ⇑c)ᶜ c = 0 := by
  ext j
  by_cases hj : c j = 0
  · have hmem : j ∈ (Function.support ⇑c)ᶜ := by simp [Function.mem_support, hj]
    rw [restrict_of_mem hmem, hj]
    rfl
  · have hnot : j ∉ (Function.support ⇑c)ᶜ := by simp [Function.mem_support, hj]
    rw [restrict_of_notMem hnot]
    rfl

/-- For any nonzero tuple `d ≠ 0`, `restrict s d` cannot equal `-restrict sᶜ d`. -/
theorem restrict_ne_neg_restrict_compl_of_ne_zero {A ι : Type*} [AddCommGroup A] (s : Set ι)
    {d : C⋆ᵐᵒᵈ(A, ι → A)} (hd : d ≠ 0) : restrict s d ≠ -restrict sᶜ d := by
  intro h
  apply hd
  rw [← restrict_add_restrict_compl s d, h, neg_add_cancel]

end Restrict

/-! ### Modular Analysis and Synthesis Morphisms, Adjointness, and Mutual Coherence -/

section AnalysisAndSynthesis

/-- The modular analysis `A`-linear morphism `θ_τ : E →ₗ[A] C⋆ᵐᵒᵈ(A, ι → A)` sending `x` to the
coordinate tuple `j ↦ ⟪τ j, x⟫_A`. -/
noncomputable def modularAnalysisLinearMap (A : Type*) {E ι : Type*} [CStarAlgebra A]
    [PartialOrder A] [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
    (τ : ι → E) : E →ₗ[A] C⋆ᵐᵒᵈ(A, ι → A) where
  toFun x := (WithCStarModule.equiv A (ι → A)).symm fun j ↦ ⟪τ j, x⟫_A
  map_add' _ _ := WithCStarModule.ext fun _ ↦ inner_add_right
  map_smul' _ _ := WithCStarModule.ext fun _ ↦ inner_op_smul_right

/-- Definitional equation for `CStarModule.modularAnalysisLinearMap`. -/
theorem modularAnalysisLinearMap_def (A : Type*) {E ι : Type*} [CStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E] (τ : ι → E) (x : E) :
    modularAnalysisLinearMap A τ x =
      (WithCStarModule.equiv A (ι → A)).symm fun j ↦ ⟪τ j, x⟫_A :=
  rfl

@[simp, grind =]
theorem modularAnalysisLinearMap_apply {A E ι : Type*} [CStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E] (τ : ι → E) (x : E)
    (j : ι) : modularAnalysisLinearMap A τ x j = ⟪τ j, x⟫_A :=
  rfl

/-- The modular synthesis `A`-linear morphism `θ_τ* : C⋆ᵐᵒᵈ(A, ι → A) →ₗ[A] E` sending a
coordinate tuple `d` to `∑ j, d j • τ j`. -/
noncomputable def modularSynthesisLinearMap (A : Type*) {E ι : Type*} [Ring A] [AddCommGroup E]
    [Module A E] [Fintype ι] (τ : ι → E) : C⋆ᵐᵒᵈ(A, ι → A) →ₗ[A] E where
  toFun d := ∑ j, d j • τ j
  map_add' c d := by
    simp only [WithCStarModule.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a d := by
    simp only [RingHom.id_apply, WithCStarModule.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum]

/-- Definitional equation for `CStarModule.modularSynthesisLinearMap`. -/
theorem modularSynthesisLinearMap_def (A : Type*) {E ι : Type*} [Ring A] [AddCommGroup E]
    [Module A E] [Fintype ι] (τ : ι → E) :
    ⇑(modularSynthesisLinearMap A τ) = fun d : C⋆ᵐᵒᵈ(A, ι → A) ↦ ∑ j, d j • τ j :=
  rfl

@[simp, grind =]
theorem modularSynthesisLinearMap_apply {A E ι : Type*} [Ring A] [AddCommGroup E]
    [Module A E] [Fintype ι] (τ : ι → E) (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    modularSynthesisLinearMap A τ d = ∑ j, d j • τ j :=
  rfl

/-- Synthesis evaluated at the `k`-th canonical basis vector yields `τ k`. -/
@[grind =]
theorem modularSynthesisLinearMap_stdBasis {A E ι : Type*} [Ring A] [AddCommGroup E] [Module A E]
    [Fintype ι] [DecidableEq ι] (τ : ι → E) (k : ι) :
    modularSynthesisLinearMap A τ (stdBasis A k) = τ k := by
  rw [modularSynthesisLinearMap_apply]
  simp only [stdBasis_apply, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Right-slot inner product formula
`⟪y, modularSynthesisLinearMap A τ d⟫_A = ∑ j, d j * ⟪y, τ j⟫_A`. -/
theorem inner_modularSynthesisLinearMap_right {A E ι : Type*} [CStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E] [Fintype ι]
    (τ : ι → E) (y : E) (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    ⟪y, modularSynthesisLinearMap A τ d⟫_A = ∑ j, d j * ⟪y, τ j⟫_A := by
  rw [modularSynthesisLinearMap_apply, inner_sum_right]
  exact Finset.sum_congr rfl fun _ _ ↦ inner_op_smul_right

section AdjointAndFrameEnd

variable {A E ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E] [Fintype ι]

/-- The modular analysis map `θ_τ` and modular synthesis map `θ_τ*` form an `A`-adjoint pair:
`⟪modularAnalysisLinearMap A τ x, d⟫_A = ⟪x, modularSynthesisLinearMap A τ d⟫_A`. -/
theorem isAdjointPair_modularAnalysis_modularSynthesis (τ : ι → E) :
    IsAdjointPair A (modularAnalysisLinearMap A τ) (modularSynthesisLinearMap A τ) := by
  intro x d
  rw [pi_inner_apply_eq_sum_mul_star, inner_modularSynthesisLinearMap_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [modularAnalysisLinearMap_apply, star_inner]

/-- Self-inner-product identity for the modular analysis map:
`⟪modularAnalysisLinearMap A τ x, modularAnalysisLinearMap A τ x⟫_A` equals
`∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A`. -/
theorem inner_modularAnalysisLinearMap_self (τ : ι → E) (x : E) :
    ⟪modularAnalysisLinearMap A τ x, modularAnalysisLinearMap A τ x⟫_A =
      ∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A := by
  rw [pi_inner_apply_eq_sum_mul_star]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [modularAnalysisLinearMap_apply, star_inner]

section Complete

variable [CompleteSpace E]

variable (A) in
/-- Bundled adjointable modular analysis operator `θ_τ : AdjointableMap A E C⋆ᵐᵒᵈ(A, ι → A)` on a
complete Hilbert `C*`-module `E`, with adjoint `modularSynthesisLinearMap A τ`. -/
noncomputable def modularAnalysisAdjointableMap (τ : ι → E) :
    AdjointableMap A E C⋆ᵐᵒᵈ(A, ι → A) :=
  AdjointableMap.ofIsAdjointPair (modularAnalysisLinearMap A τ) (modularSynthesisLinearMap A τ)
    (isAdjointPair_modularAnalysis_modularSynthesis τ)

variable (A) in
/-- Definitional equation for `CStarModule.modularAnalysisAdjointableMap`. -/
theorem modularAnalysisAdjointableMap_def (τ : ι → E) :
    modularAnalysisAdjointableMap A τ =
      AdjointableMap.ofIsAdjointPair (modularAnalysisLinearMap A τ) (modularSynthesisLinearMap A τ)
        (isAdjointPair_modularAnalysis_modularSynthesis τ) :=
  rfl

@[simp, grind =]
theorem modularAnalysisAdjointableMap_apply (τ : ι → E) (x : E) :
    modularAnalysisAdjointableMap A τ x = modularAnalysisLinearMap A τ x :=
  rfl

@[simp, grind =]
theorem adjoint_modularAnalysisAdjointableMap_apply (τ : ι → E) (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    (modularAnalysisAdjointableMap A τ).adjoint d = modularSynthesisLinearMap A τ d :=
  rfl

@[simp, grind =]
theorem symm_modularAnalysisAdjointableMap_apply (τ : ι → E) (d : C⋆ᵐᵒᵈ(A, ι → A)) :
    (modularAnalysisAdjointableMap A τ).symm d = modularSynthesisLinearMap A τ d :=
  rfl

variable (A) in
/-- Bundled adjointable frame endomorphism `S_τ := θ_τ* ∘ θ_τ : AdjointableEnd A E` sending `x` to
`∑ j, ⟪τ j, x⟫_A • τ j`. -/
noncomputable def modularFrameEnd (τ : ι → E) : AdjointableEnd A E :=
  (modularAnalysisAdjointableMap A τ).symm.comp (modularAnalysisAdjointableMap A τ)

variable (A) in
/-- Definitional equation for `CStarModule.modularFrameEnd`. -/
theorem modularFrameEnd_def (τ : ι → E) :
    modularFrameEnd A τ =
      (modularAnalysisAdjointableMap A τ).symm.comp (modularAnalysisAdjointableMap A τ) :=
  rfl

@[simp, grind =]
theorem modularFrameEnd_apply (τ : ι → E) (x : E) :
    modularFrameEnd A τ x = ∑ j, ⟪τ j, x⟫_A • τ j :=
  rfl

/-- Right-slot quadratic form identity
`⟪x, modularFrameEnd A τ x⟫_A = ∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A`. -/
theorem inner_modularFrameEnd_right (τ : ι → E) (x : E) :
    ⟪x, modularFrameEnd A τ x⟫_A = ∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A := by
  rw [modularFrameEnd_def, AdjointableMap.comp_apply, AdjointableMap.symm_apply,
    ← (modularAnalysisAdjointableMap A τ).inner_map_left, modularAnalysisAdjointableMap_apply,
    inner_modularAnalysisLinearMap_self]

/-- The bundled modular frame endomorphism `modularFrameEnd A τ` is self-adjoint in the unital
`C*`-algebra `AdjointableEnd A E`. -/
theorem isSelfAdjoint_modularFrameEnd (τ : ι → E) :
    IsSelfAdjoint (modularFrameEnd A τ) := by
  rw [IsSelfAdjoint, AdjointableMap.star_def, modularFrameEnd_def, AdjointableMap.symm_comp,
    AdjointableMap.symm_symm]

end Complete
end AdjointAndFrameEnd
end AnalysisAndSynthesis

section MutualCoherence

/-- Off-diagonal mutual coherence `sSup ((fun p ↦ ‖⟪τ p.1, τ p.2⟫_A‖) '' {p | p.1 ≠ p.2})` of an
indexed family `τ : ι → E`. -/
noncomputable def mutualCoherence (A : Type*) {E ι : Type*} [Norm A] [Inner A E] (τ : ι → E) : ℝ :=
  sSup ((fun p : ι × ι ↦ ‖⟪τ p.1, τ p.2⟫_A‖) '' {p : ι × ι | p.1 ≠ p.2})

/-- Definitional equation for `CStarModule.mutualCoherence`. -/
theorem mutualCoherence_def (A : Type*) {E ι : Type*} [Norm A] [Inner A E] (τ : ι → E) :
    mutualCoherence A τ =
      sSup ((fun p : ι × ι ↦ ‖⟪τ p.1, τ p.2⟫_A‖) '' {p : ι × ι | p.1 ≠ p.2}) :=
  rfl

/-- Nonnegativity `0 ≤ mutualCoherence A τ` of the mutual coherence. -/
theorem mutualCoherence_nonneg {A E ι : Type*} [SeminormedAddCommGroup A] [Inner A E]
    (τ : ι → E) : 0 ≤ mutualCoherence A τ := by
  rw [mutualCoherence_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, rfl⟩
  exact norm_nonneg _

/-- Any distinct pair `j ≠ k` satisfies `‖⟪τ j, τ k⟫_A‖ ≤ mutualCoherence A τ` on a finite index
type. -/
theorem norm_inner_le_mutualCoherence {A E ι : Type*} [Norm A] [Inner A E] [Finite ι]
    (τ : ι → E) {j k : ι} (hjk : j ≠ k) : ‖⟪τ j, τ k⟫_A‖ ≤ mutualCoherence A τ := by
  rw [mutualCoherence_def]
  exact le_csSup (Set.toFinite _).bddAbove ⟨(j, k), hjk, rfl⟩

/-- On a finite index type, `mutualCoherence A τ ≤ c` (for `0 ≤ c`) holds if and only if
`‖⟪τ j, τ k⟫_A‖ ≤ c` for all `j ≠ k`. -/
theorem mutualCoherence_le_iff {A E ι : Type*} [Norm A] [Inner A E] [Finite ι] (τ : ι → E)
    {c : ℝ} (hc : 0 ≤ c) :
    mutualCoherence A τ ≤ c ↔ ∀ j k : ι, j ≠ k → ‖⟪τ j, τ k⟫_A‖ ≤ c := by
  refine ⟨fun h j k hjk ↦ (norm_inner_le_mutualCoherence τ hjk).trans h, fun h ↦ ?_⟩
  rw [mutualCoherence_def]
  refine Real.sSup_le ?_ hc
  rintro _ ⟨⟨j, k⟩, hjk, rfl⟩
  exact h j k hjk

/-- On a finite index type with at least two distinct indices, the mutual coherence is attained by
some off-diagonal pair `j ≠ k`. -/
theorem exists_ne_norm_inner_eq_mutualCoherence {A E ι : Type*} [Norm A] [Inner A E] [Finite ι]
    [Nontrivial ι] (τ : ι → E) :
    ∃ j k : ι, j ≠ k ∧ ‖⟪τ j, τ k⟫_A‖ = mutualCoherence A τ := by
  obtain ⟨j₀, k₀, hne⟩ := exists_pair_ne ι
  let S : Set ℝ := (fun p : ι × ι ↦ ‖⟪τ p.1, τ p.2⟫_A‖) '' {p : ι × ι | p.1 ≠ p.2}
  have hS : S.Nonempty := ⟨‖⟪τ j₀, τ k₀⟫_A‖, (j₀, k₀), hne, rfl⟩
  have hmem : sSup S ∈ S := hS.csSup_mem (Set.toFinite S)
  rcases hmem with ⟨⟨j, k⟩, hjk, heq⟩
  exact ⟨j, k, hjk, heq⟩

/-- On a subsingleton index type, `mutualCoherence A τ = 0` since there are no off-diagonal
pairs. -/
theorem mutualCoherence_eq_zero_of_subsingleton {A E ι : Type*} [Norm A] [Inner A E]
    [Subsingleton ι] (τ : ι → E) : mutualCoherence A τ = 0 := by
  have hempty : {p : ι × ι | p.1 ≠ p.2} = ∅ := by
    ext ⟨j, k⟩
    simp [Subsingleton.elim j k]
  rw [mutualCoherence_def, hempty, Set.image_empty, Real.sSup_empty]

end MutualCoherence

/-! ### Frank--Larson Modular Frames, Invertibility, Surjectivity, Finite Generation, and `A = ℂ` -/

section ModularFramePredicates

/-- A finite family `τ : ι → E` has Frank--Larson modular frame bounds `(a, b)` over `A` if
`0 < a ≤ b` and `a • ⟪x, x⟫_A ≤ ∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A ≤ b • ⟪x, x⟫_A` for every `x : E`. -/
def HasModularFrameBounds (A : Type*) {E ι : Type*} [NonUnitalSemiring A] [PartialOrder A]
    [SMul ℝ A] [Inner A E] [Fintype ι] (a b : ℝ) (τ : ι → E) : Prop :=
  0 < a ∧ a ≤ b ∧ ∀ x : E,
    a • ⟪x, x⟫_A ≤ ∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A ∧
      ∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A ≤ b • ⟪x, x⟫_A

/-- Definitional equation for `CStarModule.HasModularFrameBounds`. -/
theorem hasModularFrameBounds_def (A : Type*) {E ι : Type*} [NonUnitalSemiring A] [PartialOrder A]
    [SMul ℝ A] [Inner A E] [Fintype ι] (a b : ℝ) (τ : ι → E) :
    HasModularFrameBounds A a b τ =
      (0 < a ∧ a ≤ b ∧ ∀ x : E,
        a • ⟪x, x⟫_A ≤ ∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A ∧
          ∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A ≤ b • ⟪x, x⟫_A) :=
  rfl

@[simp, grind =]
theorem hasModularFrameBounds_iff {A E ι : Type*} [NonUnitalSemiring A] [PartialOrder A]
    [SMul ℝ A] [Inner A E] [Fintype ι] {a b : ℝ} {τ : ι → E} :
    HasModularFrameBounds A a b τ ↔
      0 < a ∧ a ≤ b ∧ ∀ x : E,
        a • ⟪x, x⟫_A ≤ ∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A ∧
          ∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A ≤ b • ⟪x, x⟫_A :=
  Iff.rfl

/-- Strict positivity `0 < a` of the lower modular frame bound. -/
theorem HasModularFrameBounds.pos_lower {A E ι : Type*} [NonUnitalSemiring A] [PartialOrder A]
    [SMul ℝ A] [Inner A E] [Fintype ι] {a b : ℝ} {τ : ι → E}
    (h : HasModularFrameBounds A a b τ) : 0 < a :=
  h.1

/-- Ordering `a ≤ b` between the lower and upper modular frame bounds. -/
theorem HasModularFrameBounds.lower_le_upper {A E ι : Type*} [NonUnitalSemiring A] [PartialOrder A]
    [SMul ℝ A] [Inner A E] [Fintype ι] {a b : ℝ} {τ : ι → E}
    (h : HasModularFrameBounds A a b τ) : a ≤ b :=
  h.2.1

/-- Strict positivity `0 < b` of the upper modular frame bound. -/
theorem HasModularFrameBounds.pos_upper {A E ι : Type*} [NonUnitalSemiring A] [PartialOrder A]
    [SMul ℝ A] [Inner A E] [Fintype ι] {a b : ℝ} {τ : ι → E}
    (h : HasModularFrameBounds A a b τ) : 0 < b :=
  h.1.trans_le h.2.1

/-- Lower modular frame inequality `a • ⟪x, x⟫_A ≤ ∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A`. -/
theorem HasModularFrameBounds.lower_bound {A E ι : Type*} [NonUnitalSemiring A] [PartialOrder A]
    [SMul ℝ A] [Inner A E] [Fintype ι] {a b : ℝ} {τ : ι → E}
    (h : HasModularFrameBounds A a b τ) (x : E) :
    a • ⟪x, x⟫_A ≤ ∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A :=
  (h.2.2 x).1

/-- Upper modular frame inequality `∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A ≤ b • ⟪x, x⟫_A`. -/
theorem HasModularFrameBounds.upper_bound {A E ι : Type*} [NonUnitalSemiring A] [PartialOrder A]
    [SMul ℝ A] [Inner A E] [Fintype ι] {a b : ℝ} {τ : ι → E}
    (h : HasModularFrameBounds A a b τ) (x : E) :
    ∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A ≤ b • ⟪x, x⟫_A :=
  (h.2.2 x).2

/-- A finite family `τ : ι → E` is a Frank--Larson modular frame over `A` if it admits modular
frame bounds `(a, b)`. -/
def IsModularFrame (A : Type*) {E ι : Type*} [NonUnitalSemiring A] [PartialOrder A] [SMul ℝ A]
    [Inner A E] [Fintype ι] (τ : ι → E) : Prop :=
  ∃ a b : ℝ, HasModularFrameBounds A a b τ

/-- Definitional equation for `CStarModule.IsModularFrame`. -/
theorem isModularFrame_def (A : Type*) {E ι : Type*} [NonUnitalSemiring A] [PartialOrder A]
    [SMul ℝ A] [Inner A E] [Fintype ι] (τ : ι → E) :
    IsModularFrame A τ = ∃ a b : ℝ, HasModularFrameBounds A a b τ :=
  rfl

@[simp, grind =]
theorem isModularFrame_iff {A E ι : Type*} [NonUnitalSemiring A] [PartialOrder A] [SMul ℝ A]
    [Inner A E] [Fintype ι] {τ : ι → E} :
    IsModularFrame A τ ↔ ∃ a b : ℝ, HasModularFrameBounds A a b τ :=
  Iff.rfl

/-- Every family with modular frame bounds `(a, b)` is a modular frame. -/
theorem HasModularFrameBounds.isModularFrame {A E ι : Type*} [NonUnitalSemiring A] [PartialOrder A]
    [SMul ℝ A] [Inner A E] [Fintype ι] {a b : ℝ} {τ : ι → E}
    (h : HasModularFrameBounds A a b τ) : IsModularFrame A τ :=
  ⟨a, b, h⟩

/-- Equivalence of `IsModularFrame A τ` with the existence of positive real constants `a, b > 0`
satisfying the two-sided `A`-valued frame inequality without assuming `a ≤ b` upfront. -/
theorem isModularFrame_iff_exists_pos {A E ι : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]
    [Fintype ι] {τ : ι → E} :
    IsModularFrame A τ ↔
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ x : E,
        a • ⟪x, x⟫_A ≤ ∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A ∧
          ∑ j, ⟪τ j, x⟫_A * ⟪x, τ j⟫_A ≤ b • ⟪x, x⟫_A := by
  refine ⟨fun ⟨a, b, h⟩ ↦ ⟨a, h.pos_lower, b, h.pos_upper, h.2.2⟩, ?_⟩
  rintro ⟨a, ha, b, _, hbounds⟩
  refine ⟨a, max a b, ha, le_max_left a b, fun x ↦ ⟨(hbounds x).1, (hbounds x).2.trans ?_⟩⟩
  exact smul_le_smul_of_nonneg_right (le_max_right a b) inner_self_nonneg

/-- An indexed family `τ : ι → E` has unit inner product over `A` if `⟪τ j, τ j⟫_A = 1` for every
`j : ι`. -/
def HasUnitInnerProduct (A : Type*) {E ι : Type*} [One A] [Inner A E] (τ : ι → E) : Prop :=
  ∀ j : ι, ⟪τ j, τ j⟫_A = 1

/-- Definitional equation for `CStarModule.HasUnitInnerProduct`. -/
theorem hasUnitInnerProduct_def (A : Type*) {E ι : Type*} [One A] [Inner A E] (τ : ι → E) :
    HasUnitInnerProduct A τ = ∀ j : ι, ⟪τ j, τ j⟫_A = 1 :=
  rfl

@[simp, grind =]
theorem hasUnitInnerProduct_iff {A E ι : Type*} [One A] [Inner A E] {τ : ι → E} :
    HasUnitInnerProduct A τ ↔ ∀ j : ι, ⟪τ j, τ j⟫_A = 1 :=
  Iff.rfl

/-- A finite family `τ : ι → E` is a unit inner product modular frame over `A` if it is a modular
frame and satisfies `⟪τ j, τ j⟫_A = 1` for every `j`. -/
def IsUnitInnerProductFrame (A : Type*) {E ι : Type*} [Semiring A] [PartialOrder A] [SMul ℝ A]
    [Inner A E] [Fintype ι] (τ : ι → E) : Prop :=
  IsModularFrame A τ ∧ HasUnitInnerProduct A τ

/-- Definitional equation for `CStarModule.IsUnitInnerProductFrame`. -/
theorem isUnitInnerProductFrame_def (A : Type*) {E ι : Type*} [Semiring A] [PartialOrder A]
    [SMul ℝ A] [Inner A E] [Fintype ι] (τ : ι → E) :
    IsUnitInnerProductFrame A τ = (IsModularFrame A τ ∧ HasUnitInnerProduct A τ) :=
  rfl

@[simp, grind =]
theorem isUnitInnerProductFrame_iff {A E ι : Type*} [Semiring A] [PartialOrder A] [SMul ℝ A]
    [Inner A E] [Fintype ι] {τ : ι → E} :
    IsUnitInnerProductFrame A τ ↔ IsModularFrame A τ ∧ HasUnitInnerProduct A τ :=
  Iff.rfl

/-- Projection to `IsModularFrame A τ` from `IsUnitInnerProductFrame A τ`. -/
theorem IsUnitInnerProductFrame.isModularFrame {A E ι : Type*} [Semiring A] [PartialOrder A]
    [SMul ℝ A] [Inner A E] [Fintype ι] {τ : ι → E} (h : IsUnitInnerProductFrame A τ) :
    IsModularFrame A τ :=
  h.1

/-- Projection to `HasUnitInnerProduct A τ` from `IsUnitInnerProductFrame A τ`. -/
theorem IsUnitInnerProductFrame.hasUnitInnerProduct {A E ι : Type*} [Semiring A] [PartialOrder A]
    [SMul ℝ A] [Inner A E] [Fintype ι] {τ : ι → E} (h : IsUnitInnerProductFrame A τ) :
    HasUnitInnerProduct A τ :=
  h.2

/-- Over a nontrivial unital `C*`-algebra `A`, every member of a unit-inner-product family has
norm `‖τ j‖ = 1`. -/
theorem HasUnitInnerProduct.norm_eq_one {A E ι : Type*} [CStarAlgebra A] [Nontrivial A]
    [PartialOrder A] [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]
    {τ : ι → E} (h : HasUnitInnerProduct A τ) (j : ι) : ‖τ j‖ = 1 := by
  rw [norm_eq_sqrt_norm_inner_self (A := A), h j, norm_one, Real.sqrt_one]

end ModularFramePredicates

section FrameInvertibilityAndFiniteGeneration

private lemma nonneg_spectralOrder_of_forall_inner_nonneg {A E : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E]
    [CStarModule A E] [CompleteSpace E] (Q : AdjointableEnd A E) (hQ : IsSelfAdjoint Q)
    (hpos : ∀ x : E, 0 ≤ ⟪x, Q x⟫_A) :
    @LE.le (AdjointableEnd A E) (CStarAlgebra.spectralOrder (AdjointableEnd A E)).toLE 0 Q := by
  let _ : PartialOrder (AdjointableEnd A E) := CStarAlgebra.spectralOrder (AdjointableEnd A E)
  have _ : StarOrderedRing (AdjointableEnd A E) :=
    CStarAlgebra.spectralOrderedRing (AdjointableEnd A E)
  rw [← CFC.negPart_eq_zero_iff Q hQ]
  have hQm_nonneg : (0 : AdjointableEnd A E) ≤ Q⁻ := CFC.negPart_nonneg Q
  let R : AdjointableEnd A E := CFC.sqrt (Q⁻)
  have hR_star : star R = R := (CFC.sqrt_nonneg (Q⁻)).star_eq
  have hR_sq : R * R = Q⁻ := CFC.sqrt_mul_sqrt_self (Q⁻) hQm_nonneg
  have hmul : Q * Q⁻ = -(Q⁻ * Q⁻) := by
    calc Q * Q⁻ = (Q⁺ - Q⁻) * Q⁻ := by rw [CFC.posPart_sub_negPart Q hQ]
      _ = Q⁺ * Q⁻ - Q⁻ * Q⁻ := sub_mul (Q⁺) (Q⁻) (Q⁻)
      _ = -(Q⁻ * Q⁻) := by rw [CFC.posPart_mul_negPart Q, zero_sub]
  have hRQm : R * Q⁻ = 0 := by
    ext x
    have hinner_le : ⟪R (Q⁻ x), R (Q⁻ x)⟫_A ≤ 0 := by
      have h1 : 0 ≤ ⟪Q⁻ x, Q (Q⁻ x)⟫_A := hpos (Q⁻ x)
      have h2 : ⟪Q⁻ x, Q (Q⁻ x)⟫_A = -⟪R (Q⁻ x), R (Q⁻ x)⟫_A := by
        calc ⟪Q⁻ x, Q (Q⁻ x)⟫_A
            = ⟪Q⁻ x, (Q * Q⁻) x⟫_A := rfl
          _ = ⟪Q⁻ x, -((Q⁻ * Q⁻) x)⟫_A := by rw [hmul, AdjointableMap.neg_apply]
          _ = -⟪Q⁻ x, Q⁻ (Q⁻ x)⟫_A := by
            rw [_root_.CStarModule.inner_neg_right, AdjointableMap.mul_apply]
          _ = -⟪Q⁻ x, (star R * R) (Q⁻ x)⟫_A := by rw [hR_star, hR_sq]
          _ = -⟪R (Q⁻ x), R (Q⁻ x)⟫_A := by
            rw [AdjointableMap.mul_apply, AdjointableMap.star_apply, ← R.inner_map_left]
      rw [h2, Left.nonneg_neg_iff] at h1
      exact h1
    exact inner_self.mp (le_antisymm hinner_le inner_self_nonneg)
  have hQm_sq : star (Q⁻) * Q⁻ = 0 := by
    rw [hQm_nonneg.isSelfAdjoint.star_eq]
    calc Q⁻ * Q⁻ = (R * R) * Q⁻ := by rw [hR_sq]
      _ = R * (R * Q⁻) := mul_assoc R R (Q⁻)
      _ = 0 := by rw [hRQm, mul_zero]
  exact star_mul_self_eq_zero.mp hQm_sq

variable {A E ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E] [CompleteSpace E]
  [Fintype ι]

/-- For any modular frame `τ : ι → E` on a complete Hilbert `C*`-module `E`, the bundled frame
operator `modularFrameEnd A τ : AdjointableEnd A E` is invertible. -/
theorem IsModularFrame.isUnit_modularFrameEnd {τ : ι → E} (hτ : IsModularFrame A τ) :
    IsUnit (modularFrameEnd A τ) := by
  obtain ⟨a, b, hab⟩ := hτ
  let _ : PartialOrder (AdjointableEnd A E) := CStarAlgebra.spectralOrder (AdjointableEnd A E)
  have _ : StarOrderedRing (AdjointableEnd A E) :=
    CStarAlgebra.spectralOrderedRing (AdjointableEnd A E)
  let c : AdjointableEnd A E := algebraMap ℝ (AdjointableEnd A E) a
  have hc_sa : IsSelfAdjoint c :=
    IsSelfAdjoint.algebraMap (AdjointableEnd A E) (IsSelfAdjoint.all a)
  have hQ_sa : IsSelfAdjoint (modularFrameEnd A τ - c) :=
    (isSelfAdjoint_modularFrameEnd τ).sub hc_sa
  have hQ_pos : ∀ x : E, 0 ≤ ⟪x, (modularFrameEnd A τ - c) x⟫_A := fun x ↦ by
    have hc_apply : c x = a • x := by
      change (algebraMap ℝ (AdjointableEnd A E) a) x = a • x
      rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, AdjointableMap.smul_apply',
        AdjointableMap.one_apply, Complex.coe_smul]
    rw [AdjointableMap.sub_apply', _root_.CStarModule.inner_sub_right, inner_modularFrameEnd_right,
      hc_apply, inner_smul_right_real, sub_nonneg]
    exact hab.lower_bound x
  have hle : c ≤ modularFrameEnd A τ :=
    sub_nonneg.mp (nonneg_spectralOrder_of_forall_inner_nonneg (modularFrameEnd A τ - c) hQ_sa
      hQ_pos)
  have hc_unit : IsUnit c :=
    ((Units.mk0 a hab.pos_lower.ne').map (algebraMap ℝ (AdjointableEnd A E)).toMonoidHom).isUnit
  have hc_nonneg : 0 ≤ c := algebraMap_nonneg (AdjointableEnd A E) hab.pos_lower.le
  exact CStarAlgebra.isUnit_of_le c hle (hc_unit.isStrictlyPositive hc_nonneg)

/-- For any modular frame `τ : ι → E` on a complete Hilbert `C*`-module `E`, the modular synthesis
morphism `modularSynthesisLinearMap A τ : C⋆ᵐᵒᵈ(A, ι → A) →ₗ[A] E` is surjective. -/
theorem IsModularFrame.surjective_modularSynthesisLinearMap {τ : ι → E} (hτ : IsModularFrame A τ) :
    Function.Surjective (modularSynthesisLinearMap A τ) := by
  obtain ⟨u, hu⟩ := hτ.isUnit_modularFrameEnd
  intro x
  refine ⟨modularAnalysisLinearMap A τ ((↑u⁻¹ : AdjointableEnd A E) x), ?_⟩
  change modularFrameEnd A τ ((↑u⁻¹ : AdjointableEnd A E) x) = x
  rw [← hu, ← AdjointableMap.mul_apply, Units.mul_inv, AdjointableMap.one_apply]

/-- Every complete Hilbert `C*`-module admitting a finite modular frame `τ : ι → E` is finitely
generated as a left `A`-module (`Module.Finite A E`). -/
theorem IsModularFrame.module_finite {τ : ι → E} (hτ : IsModularFrame A τ) :
    Module.Finite A E :=
  Module.Finite.of_surjective (modularSynthesisLinearMap A τ)
    hτ.surjective_modularSynthesisLinearMap

end FrameInvertibilityAndFiniteGeneration

section ComplexBridge

/-- Over `A = ℂ`, `HasModularFrameBounds ℂ a b τ` coincides with `FiniteFrame.HasBounds ℂ a b τ`. -/
theorem hasModularFrameBounds_complex_iff {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι] {a b : ℝ} {τ : ι → H} :
    HasModularFrameBounds ℂ a b τ ↔ FiniteFrame.HasBounds ℂ a b τ := by
  rw [hasModularFrameBounds_iff, FiniteFrame.hasBounds_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  have hxx : ∀ r : ℝ, r • ⟪x, x⟫_ℂ = ((r * ‖x‖ ^ 2 : ℝ) : ℂ) := fun r ↦ by
    rw [inner_self_eq_norm_sq_to_K, Complex.real_smul]
    push_cast
    rfl
  have hsum : ∑ j, ⟪τ j, x⟫_ℂ * ⟪x, τ j⟫_ℂ = ((∑ j, ‖⟪τ j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← inner_conj_symm x (τ j), RCLike.mul_conj]
    norm_cast
  rw [hxx a, hxx b, hsum, Complex.real_le_real, Complex.real_le_real]

/-- Over `A = ℂ`, `IsModularFrame ℂ τ` coincides with `FiniteFrame.IsFrame ℂ τ`. -/
theorem isModularFrame_complex_iff {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] {τ : ι → H} :
    IsModularFrame ℂ τ ↔ FiniteFrame.IsFrame ℂ τ := by
  simp only [isModularFrame_iff, FiniteFrame.isFrame_iff, hasModularFrameBounds_complex_iff]

/-- Over `A = ℂ`, `HasUnitInnerProduct ℂ τ` is equivalent to unit norm `∀ j, ‖τ j‖ = 1`. -/
theorem hasUnitInnerProduct_complex_iff {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {τ : ι → H} :
    HasUnitInnerProduct ℂ τ ↔ ∀ j : ι, ‖τ j‖ = 1 := by
  rw [hasUnitInnerProduct_iff]
  refine forall_congr' fun j ↦ ?_
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_one, RCLike.ofReal_inj,
    sq_eq_one_iff]
  exact ⟨fun h ↦ h.resolve_right (by linarith [norm_nonneg (τ j)]), fun h ↦ Or.inl h⟩

end ComplexBridge

end Papers.arxiv_2409_09060.CStarModule
