module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Eisaei, M. J. Mehdipour, Gh. R. Moghimi,
   "Jordan left $\alpha$-centralizer on certain algebras", arXiv:2410.02553,
   https://arxiv.org/abs/2410.02553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02553.BanachCentralizer
public import Papers.arxiv_2410_02553.GroupAlgebra

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Jordan Left $\alpha$-Centralizers on the Group Algebra $L^1(G)$

This module formalizes Section 3 (Theorem 3.1, Corollary 3.2, and Proposition 3.3) of Eisaei,
Mehdipour, and Moghimi, *Jordan left $\alpha$-centralizer on certain algebras*
(`arXiv:2410.02553`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2410_02553.IsGroupLeftAlphaCentralizer`,
  `Papers.arxiv_2410_02553.IsGroupJordanLeftAlphaCentralizer`: left $\alpha$-centralizers and
  Jordan left $\alpha$-centralizers on `Lp ℂ 1 μ` with respect to Haar convolution
  `MeasureTheory.Lp.convolutionL`.
- `Papers.arxiv_2410_02553.GroupL1Algebra`,
  `Papers.arxiv_2410_02553.hasBoundedApproxIdentity_groupL1Algebra`,
  `Papers.arxiv_2410_02553.isGroupLeftAlphaCentralizer_of_isGroupJordanLeftAlphaCentralizer`:
  Banach algebra structure on `L¹(G)` equipped with the bounded approximate identity induced by
  `approxIdLp`, upgrading every bounded Jordan left $\alpha$-centralizer on `L¹(G)` to a left
  $\alpha$-centralizer via Theorem 2.4.
- `Papers.arxiv_2410_02553.exists_measure_of_isGroupJordanLeftAlphaCentralizer`: Wendel-type
  representation (Theorem 3.1) representing any bounded Jordan left $\alpha$-centralizer on
  `L¹(G)` as `T φ = ν * α φ` for a bounded measure `ν ∈ StrongDual ℂ C₀(G, ℂ)`.
- `Papers.arxiv_2410_02553.exists_lp_of_compact_isGroupJordanLeftAlphaCentralizer`:
  Akemann–Sakai representation (Corollary 3.2) showing that when `α` is surjective and `T` is
  compact, `T φ = ψ * α φ` for some `ψ ∈ Lp ℂ 1 μ`.
- `Papers.arxiv_2410_02553.isCompactOperator_convolutionL_of_compactSpace`,
  `Papers.arxiv_2410_02553.compactSpace_of_isCompactOperator_convolutionL`: Sakai–Akemann
  compactness characterization of left convolution operators on `L¹(G)`.
- `Papers.arxiv_2410_02553.
  exists_nonzero_compact_isGroupJordanLeftAlphaCentralizer_iff_compactSpace`
  (equivalence `(a) ↔ (c)` of Proposition 3.3).
- `Papers.arxiv_2410_02553.forall_lp_compact_isGroupLeftAlphaCentralizer_iff_compactSpace`,
  `Papers.arxiv_2410_02553.prop_3_3_repaired`: corrected three-way equivalence
  `(a) ↔ (b') ↔ (c)` for `L¹(G)`-induced left $\alpha$-centralizers.

## Source correspondence

- `main.tex`:
  - Section 3 opening remark (line 340): `GroupL1Algebra`,
    `hasBoundedApproxIdentity_groupL1Algebra`,
    `isGroupLeftAlphaCentralizer_of_isGroupJordanLeftAlphaCentralizer`.
  - Section 3, Theorem 3.1 (lines 344–361):
    `exists_measure_of_isGroupJordanLeftAlphaCentralizer`.
  - Section 3, Corollary 3.2 (lines 369–378):
    `exists_lp_of_compact_isGroupJordanLeftAlphaCentralizer`.
  - Section 3, Proposition 3.3 (lines 385–399):
    `exists_nonzero_compact_isGroupJordanLeftAlphaCentralizer_iff_compactSpace`,
    `forall_lp_compact_isGroupLeftAlphaCentralizer_iff_compactSpace`, `prop_3_3_repaired`.

## Formalization Notes

- In Proposition 3.3(b) (`main.tex:390`), the universal quantification over *all* Jordan left
  $\alpha$-centralizers on `L¹(G)` fails when `G` is an infinite compact group (for instance
  `T = α` is a non-compact left $\alpha$-centralizer on `L¹(G)`). The valid characterization is
  (b'): every `L¹(G)`-induced left $\alpha$-centralizer `φ ↦ ψ * α(φ)` (`ψ ∈ L¹(G)`) is
  compact (`forall_lp_compact_isGroupLeftAlphaCentralizer_iff_compactSpace`, `prop_3_3_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2410_02553

open Filter Function MeasureTheory MeasureTheory.Measure Topology TopologicalSpace TauCeti
open scoped ENNReal ZeroAtInfty CompactlySupported Pointwise BoundedContinuousFunction

/-! ### 1. Convolution Centralizers on `Lp ℂ 1 μ` and `GroupL1Algebra` -/

section GroupCentralizerDefs

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

/-- An additive endomorphism `T : Lp ℂ 1 μ →+ Lp ℂ 1 μ` is a *left `α`-centralizer* on `L¹(G)` if
`T (φ ⋆ ψ) = T φ ⋆ α ψ` for all `φ, ψ : Lp ℂ 1 μ`. -/
def IsGroupLeftAlphaCentralizer (α : Lp ℂ 1 μ → Lp ℂ 1 μ)
    (T : Lp ℂ 1 μ →+ Lp ℂ 1 μ) : Prop :=
  ∀ φ ψ : Lp ℂ 1 μ,
    T (Lp.convolutionL μ 1 ENNReal.one_ne_top φ ψ) =
      Lp.convolutionL μ 1 ENNReal.one_ne_top (T φ) (α ψ)

/-- Characterization of `IsGroupLeftAlphaCentralizer`. -/
@[simp, grind =]
theorem isGroupLeftAlphaCentralizer_iff (α : Lp ℂ 1 μ → Lp ℂ 1 μ)
    (T : Lp ℂ 1 μ →+ Lp ℂ 1 μ) :
    IsGroupLeftAlphaCentralizer α T ↔
      ∀ φ ψ : Lp ℂ 1 μ,
        T (Lp.convolutionL μ 1 ENNReal.one_ne_top φ ψ) =
          Lp.convolutionL μ 1 ENNReal.one_ne_top (T φ) (α ψ) :=
  Iff.rfl

/-- An additive endomorphism `T : Lp ℂ 1 μ →+ Lp ℂ 1 μ` is a *Jordan left `α`-centralizer* on
`L¹(G)` if `T (φ ⋆ φ) = T φ ⋆ α φ` for all `φ : Lp ℂ 1 μ`. -/
def IsGroupJordanLeftAlphaCentralizer (α : Lp ℂ 1 μ → Lp ℂ 1 μ)
    (T : Lp ℂ 1 μ →+ Lp ℂ 1 μ) : Prop :=
  ∀ φ : Lp ℂ 1 μ,
    T (Lp.convolutionL μ 1 ENNReal.one_ne_top φ φ) =
      Lp.convolutionL μ 1 ENNReal.one_ne_top (T φ) (α φ)

/-- Characterization of `IsGroupJordanLeftAlphaCentralizer`. -/
@[simp, grind =]
theorem isGroupJordanLeftAlphaCentralizer_iff (α : Lp ℂ 1 μ → Lp ℂ 1 μ)
    (T : Lp ℂ 1 μ →+ Lp ℂ 1 μ) :
    IsGroupJordanLeftAlphaCentralizer α T ↔
      ∀ φ : Lp ℂ 1 μ,
        T (Lp.convolutionL μ 1 ENNReal.one_ne_top φ φ) =
          Lp.convolutionL μ 1 ENNReal.one_ne_top (T φ) (α φ) :=
  Iff.rfl

/-- Every left `α`-centralizer on `L¹(G)` is a Jordan left `α`-centralizer. -/
theorem IsGroupLeftAlphaCentralizer.toIsGroupJordanLeftAlphaCentralizer
    {α : Lp ℂ 1 μ → Lp ℂ 1 μ} {T : Lp ℂ 1 μ →+ Lp ℂ 1 μ}
    (hT : IsGroupLeftAlphaCentralizer α T) :
    IsGroupJordanLeftAlphaCentralizer α T :=
  fun φ ↦ hT φ φ

end GroupCentralizerDefs

section GroupL1AlgebraDef

variable {G : Type*} [MeasurableSpace G] (μ : Measure G)

/-- Wrapper around `Lp ℂ 1 μ` equipped with Haar convolution as multiplication so that `L¹(G)`
instantiates `NonUnitalNormedRing` and `NormedSpace ℂ` without installing an orphan global `Mul`
instance on `Lp ℂ 1 μ`. -/
@[ext]
structure GroupL1Algebra where
  /-- Construct an element of `GroupL1Algebra μ` from an element of `Lp ℂ 1 μ`. -/
  ofLp ::
  /-- Underlying `L¹` class. -/
  toLp : Lp ℂ 1 μ

namespace GroupL1Algebra

variable {μ}

noncomputable instance instZero : Zero (GroupL1Algebra μ) := ⟨⟨0⟩⟩
noncomputable instance instAdd : Add (GroupL1Algebra μ) := ⟨fun a b ↦ ⟨a.toLp + b.toLp⟩⟩
noncomputable instance instNeg : Neg (GroupL1Algebra μ) := ⟨fun a ↦ ⟨-a.toLp⟩⟩
noncomputable instance instSub : Sub (GroupL1Algebra μ) := ⟨fun a b ↦ ⟨a.toLp - b.toLp⟩⟩
noncomputable instance instSMulNat : SMul ℕ (GroupL1Algebra μ) := ⟨fun n a ↦ ⟨n • a.toLp⟩⟩
noncomputable instance instSMulInt : SMul ℤ (GroupL1Algebra μ) := ⟨fun n a ↦ ⟨n • a.toLp⟩⟩
noncomputable instance instSMulComplex : SMul ℂ (GroupL1Algebra μ) := ⟨fun c a ↦ ⟨c • a.toLp⟩⟩
noncomputable instance instNorm : Norm (GroupL1Algebra μ) := ⟨fun a ↦ ‖a.toLp‖⟩

@[simp] theorem zero_toLp : (0 : GroupL1Algebra μ).toLp = 0 := rfl
@[simp] theorem add_toLp (a b : GroupL1Algebra μ) : (a + b).toLp = a.toLp + b.toLp := rfl
@[simp] theorem neg_toLp (a : GroupL1Algebra μ) : (-a).toLp = -a.toLp := rfl
@[simp] theorem sub_toLp (a b : GroupL1Algebra μ) : (a - b).toLp = a.toLp - b.toLp := rfl
@[simp] theorem nsmul_toLp (n : ℕ) (a : GroupL1Algebra μ) : (n • a).toLp = n • a.toLp := rfl
@[simp] theorem zsmul_toLp (n : ℤ) (a : GroupL1Algebra μ) : (n • a).toLp = n • a.toLp := rfl
@[simp] theorem smul_toLp (c : ℂ) (a : GroupL1Algebra μ) : (c • a).toLp = c • a.toLp := rfl
@[simp] theorem norm_def (a : GroupL1Algebra μ) : ‖a‖ = ‖a.toLp‖ := rfl

noncomputable instance instAddCommGroup : AddCommGroup (GroupL1Algebra μ) where
  add_assoc a b c := GroupL1Algebra.ext (add_assoc a.toLp b.toLp c.toLp)
  zero_add a := GroupL1Algebra.ext (zero_add a.toLp)
  add_zero a := GroupL1Algebra.ext (add_zero a.toLp)
  nsmul := (· • ·)
  nsmul_zero a := GroupL1Algebra.ext (zero_nsmul a.toLp)
  nsmul_succ n a := GroupL1Algebra.ext (succ_nsmul a.toLp n)
  neg_add_cancel a := GroupL1Algebra.ext (neg_add_cancel a.toLp)
  sub_eq_add_neg a b := GroupL1Algebra.ext (sub_eq_add_neg a.toLp b.toLp)
  zsmul := (· • ·)
  zsmul_zero' a := GroupL1Algebra.ext (zero_zsmul a.toLp)
  zsmul_succ' n a := GroupL1Algebra.ext (SubNegMonoid.zsmul_succ' n a.toLp)
  zsmul_neg' n a := GroupL1Algebra.ext (SubNegMonoid.zsmul_neg' n a.toLp)
  add_comm a b := GroupL1Algebra.ext (add_comm a.toLp b.toLp)

noncomputable instance instMetricSpace : MetricSpace (GroupL1Algebra μ) :=
  MetricSpace.induced GroupL1Algebra.toLp (fun _ _ h ↦ GroupL1Algebra.ext h) inferInstance

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (GroupL1Algebra μ) where
  dist_eq a b :=
    (dist_eq_norm a.toLp b.toLp).trans
      ((norm_sub_rev a.toLp b.toLp).trans
        (by rw [sub_eq_add_neg, add_comm b.toLp (-a.toLp)]; rfl))

noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (GroupL1Algebra μ) where
  one_smul a := GroupL1Algebra.ext (one_smul ℂ a.toLp)
  mul_smul c d a := GroupL1Algebra.ext (mul_smul c d a.toLp)
  smul_zero c := GroupL1Algebra.ext (smul_zero c)
  smul_add c a b := GroupL1Algebra.ext (smul_add c a.toLp b.toLp)
  add_smul c d a := GroupL1Algebra.ext (add_smul c d a.toLp)
  zero_smul a := GroupL1Algebra.ext (zero_smul ℂ a.toLp)
  norm_smul_le c a := norm_smul_le c a.toLp

end GroupL1Algebra

end GroupL1AlgebraDef

section GroupL1AlgebraRing

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

namespace GroupL1Algebra

variable {μ}

noncomputable instance instMul : Mul (GroupL1Algebra μ) :=
  ⟨fun a b ↦ ⟨Lp.convolutionL μ 1 ENNReal.one_ne_top a.toLp b.toLp⟩⟩

@[simp]
theorem mul_toLp (a b : GroupL1Algebra μ) :
    (a * b).toLp = Lp.convolutionL μ 1 ENNReal.one_ne_top a.toLp b.toLp :=
  rfl

noncomputable instance instNonUnitalNormedRing : NonUnitalNormedRing (GroupL1Algebra μ) where
  mul_assoc a b c := GroupL1Algebra.ext (Lp.convolutionL_assoc a.toLp b.toLp c.toLp)
  zero_mul a := by
    refine GroupL1Algebra.ext ?_
    change Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top 0 a.toLp = 0
    rw [map_zero, zero_apply]
  mul_zero a :=
    GroupL1Algebra.ext
      (map_zero (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top a.toLp))
  left_distrib a b c :=
    GroupL1Algebra.ext
      (map_add (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top a.toLp) _ _)
  right_distrib a b c :=
    GroupL1Algebra.ext
      ((Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top).map_add₂ a.toLp b.toLp c.toLp)
  dist_eq := NormedAddCommGroup.dist_eq
  norm_mul_le a b := Lp.norm_convolutionL_apply_le a.toLp b.toLp

instance instIsScalarTower :
    IsScalarTower ℂ (GroupL1Algebra μ) (GroupL1Algebra μ) where
  smul_assoc c a b :=
    GroupL1Algebra.ext
      ((Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top).map_smul₂ c a.toLp b.toLp)

instance instSMulCommClass :
    SMulCommClass ℂ (GroupL1Algebra μ) (GroupL1Algebra μ) where
  smul_comm c a b :=
    GroupL1Algebra.ext
      (map_smul (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top a.toLp) c b.toLp).symm

end GroupL1Algebra

/-- Canonical isometric `ℂ`-linear equivalence between `GroupL1Algebra μ` and `Lp ℂ 1 μ`. -/
noncomputable def groupL1AlgebraEquivLp : GroupL1Algebra μ ≃ₗᵢ[ℂ] Lp ℂ 1 μ where
  toFun := GroupL1Algebra.toLp
  invFun := GroupL1Algebra.ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- The complexified approximate identity `approxIdLp` defines a bounded approximate identity on
`GroupL1Algebra μ`. -/
theorem hasBoundedApproxIdentity_groupL1Algebra :
    HasBoundedApproxIdentity
      (Filter.map (fun U : OpenNhdsOf (1 : G) ↦ GroupL1Algebra.ofLp (approxIdLp μ U)) atBot) := by
  have hau :
      Filter.IsApproximateUnit
        (Filter.map (fun U : OpenNhdsOf (1 : G) ↦ GroupL1Algebra.ofLp (approxIdLp μ U)) atBot) :=
    { neBot := inferInstance
      tendsto_mul_left := fun a ↦ by
        rw [(groupL1AlgebraEquivLp μ).toHomeomorph.isInducing.tendsto_nhds_iff, tendsto_map'_iff]
        exact tendsto_convolutionL_approxIdLp_right a.toLp
      tendsto_mul_right := fun a ↦ by
        rw [(groupL1AlgebraEquivLp μ).toHomeomorph.isInducing.tendsto_nhds_iff, tendsto_map'_iff]
        exact tendsto_convolutionL_approxIdLp_left a.toLp }
  exact ⟨hau, 1,
    Filter.eventually_map.mpr (Filter.Eventually.of_forall fun U ↦ (norm_approxIdLp U).le)⟩

/-- Since `L¹(G)` possesses a bounded approximate identity, every bounded Jordan left
`α`-centralizer on `L¹(G)` for a continuous algebra endomorphism `α` is a left `α`-centralizer. -/
theorem isGroupLeftAlphaCentralizer_of_isGroupJordanLeftAlphaCentralizer
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {α : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ}
    (hα : ∀ φ ψ, α (Lp.convolutionL μ 1 ENNReal.one_ne_top φ ψ) =
      Lp.convolutionL μ 1 ENNReal.one_ne_top (α φ) (α ψ))
    {T : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ}
    (hT : IsGroupJordanLeftAlphaCentralizer (μ := μ) α (T : Lp ℂ 1 μ →+ Lp ℂ 1 μ)) :
    IsGroupLeftAlphaCentralizer (μ := μ) α (T : Lp ℂ 1 μ →+ Lp ℂ 1 μ) := by
  let e := groupL1AlgebraEquivLp μ
  let αA : GroupL1Algebra μ →L[ℂ] GroupL1Algebra μ :=
    e.symm.toLinearIsometry.toContinuousLinearMap.comp
      (α.comp e.toLinearIsometry.toContinuousLinearMap)
  let TA : GroupL1Algebra μ →L[ℂ] GroupL1Algebra μ :=
    e.symm.toLinearIsometry.toContinuousLinearMap.comp
      (T.comp e.toLinearIsometry.toContinuousLinearMap)
  have hαA : ∀ a b : GroupL1Algebra μ, αA (a * b) = αA a * αA b := fun a b ↦
    GroupL1Algebra.ext (hα a.toLp b.toLp)
  have hTA : IsJordanLeftAlphaCentralizer αA (TA : GroupL1Algebra μ →+ GroupL1Algebra μ) :=
    fun a ↦ GroupL1Algebra.ext (hT a.toLp)
  have hLA := isLeftAlphaCentralizer_of_hasBoundedApproxIdentity
    (hasBoundedApproxIdentity_groupL1Algebra μ) hαA hTA
  intro φ ψ
  exact congrArg GroupL1Algebra.toLp (hLA ⟨φ⟩ ⟨ψ⟩)

end GroupL1AlgebraRing

/-! ### 2. Theorem 3.1 (Wendel-Type Representation) and Corollary 3.2 -/

section RepresentationTheorems

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

/-- Wendel-type representation: for a continuous algebra endomorphism `α` on `L¹(G)`, every bounded
Jordan left `α`-centralizer `T` on `L¹(G)` is represented by left convolution with a bounded
complex Radon measure `ν ∈ StrongDual ℂ C₀(G, ℂ)`: `T φ = ν * α φ` for all `φ ∈ L¹(G)`. -/
theorem exists_measure_of_isGroupJordanLeftAlphaCentralizer
    {α : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ}
    (hα : ∀ φ ψ, α (Lp.convolutionL μ 1 ENNReal.one_ne_top φ ψ) =
      Lp.convolutionL μ 1 ENNReal.one_ne_top (α φ) (α ψ))
    {T : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ}
    (hT : IsGroupJordanLeftAlphaCentralizer (μ := μ) α (T : Lp ℂ 1 μ →+ Lp ℂ 1 μ)) :
    ∃ ν : StrongDual ℂ C₀(G, ℂ),
      ∀ φ : Lp ℂ 1 μ, toMeasureDual μ (T φ) = measureConv ν (toMeasureDual μ (α φ)) := by
  classical
  have hT_left := isGroupLeftAlphaCentralizer_of_isGroupJordanLeftAlphaCentralizer hα hT
  let ϕ : OpenNhdsOf (1 : G) → WeakDual ℂ C₀(G, ℂ) :=
    fun U ↦ StrongDual.toWeakDual (toMeasureDual μ (T (approxIdLp μ U)))
  let K : Set (WeakDual ℂ C₀(G, ℂ)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ C₀(G, ℂ)) ‖T‖
  have hK_cpt : IsCompact K := WeakDual.isCompact_closedBall 0 ‖T‖
  have hK_mem : Filter.map ϕ atBot ≤ 𝓟 K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    refine Filter.Eventually.of_forall fun U ↦ ?_
    simp only [K, ϕ, Set.mem_preimage, StrongDual.toStrongDual_toWeakDual,
      mem_closedBall_zero_iff, LinearIsometry.norm_map]
    exact (T.le_opNorm (approxIdLp μ U)).trans_eq (by rw [norm_approxIdLp, mul_one])
  obtain ⟨w, _, hw_cl⟩ := hK_cpt.exists_mapClusterPt hK_mem
  let l' : Filter (OpenNhdsOf (1 : G)) := atBot ⊓ Filter.comap ϕ (𝓝 w)
  have hl'_ne : l'.NeBot := by
    rw [Filter.inf_neBot_iff]
    intro s hs t ht
    obtain ⟨u₀, hu₀, hsub⟩ := Filter.mem_comap.mp ht
    obtain ⟨z, hz, U, hU, rfl⟩ :=
      (clusterPt_iff_nonempty.mp hw_cl) hu₀ (Filter.image_mem_map hs)
    exact ⟨U, hU, hsub hz⟩
  have hl'_w : Tendsto ϕ l' (𝓝 w) := Filter.tendsto_comap.mono_left inf_le_right
  refine ⟨w.toStrongDual, fun φ ↦ ?_⟩
  have h1 :
      Tendsto
        (fun U ↦ StrongDual.toWeakDual
          (toMeasureDual μ (T (Lp.convolutionL μ 1 ENNReal.one_ne_top (approxIdLp μ U) φ))))
        l' (𝓝 (StrongDual.toWeakDual (measureConv w.toStrongDual (toMeasureDual μ (α φ))))) := by
    have hc := (continuous_measureConv_left_weakDual μ (α φ)).tendsto w
    refine (hc.comp hl'_w).congr fun U ↦ ?_
    have hT_eq :
        Lp.convolutionL μ 1 ENNReal.one_ne_top (T (approxIdLp μ U)) (α φ) =
          T (Lp.convolutionL μ 1 ENNReal.one_ne_top (approxIdLp μ U) φ) :=
      (hT_left (approxIdLp μ U) φ).symm
    change StrongDual.toWeakDual
        (measureConv (ϕ U).toStrongDual (toMeasureDual μ (α φ))) = _
    rw [StrongDual.toStrongDual_toWeakDual, ← toMeasureDual_convolutionL, hT_eq]
  have h2 :
      Tendsto
        (fun U ↦ StrongDual.toWeakDual
          (toMeasureDual μ (T (Lp.convolutionL μ 1 ENNReal.one_ne_top (approxIdLp μ U) φ))))
        l' (𝓝 (StrongDual.toWeakDual (toMeasureDual μ (T φ)))) := by
    have hcont : Continuous fun u : Lp ℂ 1 μ ↦ StrongDual.toWeakDual (toMeasureDual μ (T u)) :=
      NormedSpace.Dual.toWeakDual_continuous.comp ((toMeasureDual μ).continuous.comp T.continuous)
    exact (hcont.tendsto φ).comp ((tendsto_convolutionL_approxIdLp_left φ).mono_left inf_le_left)
  exact StrongDual.toWeakDual.injective (tendsto_nhds_unique h2 h1)

/-- Akemann–Sakai compact centralizer representation: if `α` is a continuous surjective algebra
endomorphism of `L¹(G)` and `T` is a compact Jordan left `α`-centralizer on `L¹(G)`, then there
exists `ψ ∈ Lp ℂ 1 μ` such that `T φ = ψ * α φ` for all `φ ∈ Lp ℂ 1 μ`. -/
theorem exists_lp_of_compact_isGroupJordanLeftAlphaCentralizer
    {α : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ}
    (hα : ∀ φ ψ, α (Lp.convolutionL μ 1 ENNReal.one_ne_top φ ψ) =
      Lp.convolutionL μ 1 ENNReal.one_ne_top (α φ) (α ψ))
    (hsurj : Function.Surjective α)
    {T : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ}
    (hT_cpt : IsCompactOperator T)
    (hT : IsGroupJordanLeftAlphaCentralizer (μ := μ) α (T : Lp ℂ 1 μ →+ Lp ℂ 1 μ)) :
    ∃ ψ : Lp ℂ 1 μ, ∀ φ : Lp ℂ 1 μ,
      T φ = Lp.convolutionL μ 1 ENNReal.one_ne_top ψ (α φ) := by
  classical
  obtain ⟨ν, hν⟩ := exists_measure_of_isGroupJordanLeftAlphaCentralizer hα hT
  have hT_eq_of_α : ∀ x₁ x₂ : Lp ℂ 1 μ, α x₁ = α x₂ → T x₁ = T x₂ := by
    intro x₁ x₂ hx
    apply toMeasureDual_injective
    rw [hν x₁, hν x₂, hx]
  let pre : Lp ℂ 1 μ → Lp ℂ 1 μ := fun ξ ↦ Classical.choose (hsurj ξ)
  have hpre_spec (ξ : Lp ℂ 1 μ) : α (pre ξ) = ξ := Classical.choose_spec (hsurj ξ)
  have hS_α (x : Lp ℂ 1 μ) : T (pre (α x)) = T x := hT_eq_of_α _ _ (hpre_spec (α x))
  obtain ⟨C, hC_pos, hopen⟩ := α.exists_preimage_norm_le hsurj
  let S : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
    LinearMap.mkContinuous
      { toFun := fun ξ ↦ T (pre ξ)
        map_add' := fun ξ₁ ξ₂ ↦ by
          have h1 : α (pre ξ₁ + pre ξ₂) = ξ₁ + ξ₂ := by
            rw [map_add, hpre_spec, hpre_spec]
          rw [← hpre_spec (ξ₁ + ξ₂)] at h1
          exact (hT_eq_of_α _ _ h1).symm.trans (map_add T _ _)
        map_smul' := fun c ξ ↦ by
          have h1 : α (c • pre ξ) = c • ξ := by rw [map_smul, hpre_spec]
          rw [← hpre_spec (c • ξ)] at h1
          exact (hT_eq_of_α _ _ h1).symm.trans (map_smul T c _) }
      (‖T‖ * C) fun ξ ↦ by
        obtain ⟨x, hxα, hxnorm⟩ := hopen ξ
        have hTpre : T (pre ξ) = T x := by rw [← hxα, hS_α]
        change ‖T (pre ξ)‖ ≤ ‖T‖ * C * ‖ξ‖
        rw [hTpre]
        calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
          _ ≤ ‖T‖ * (C * ‖ξ‖) := mul_le_mul_of_nonneg_left hxnorm (norm_nonneg T)
          _ = ‖T‖ * C * ‖ξ‖ := (mul_assoc _ _ _).symm
  have hS_meas (ξ : Lp ℂ 1 μ) : toMeasureDual μ (S ξ) = measureConv ν (toMeasureDual μ ξ) := by
    obtain ⟨x, rfl⟩ := hsurj ξ
    change toMeasureDual μ (T (pre (α x))) = _
    rw [hS_α, hν]
  have hS_cpt : IsCompactOperator S := by
    obtain ⟨K, hK_cpt, hTK⟩ :=
      IsCompactOperator.image_closedBall_subset_compact (f := (T : Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ))
        hT_cpt C
    refine (isCompactOperator_iff_image_closedBall_subset_compact
      (f := (S : Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ)) zero_lt_one).mpr ⟨K, hK_cpt, ?_⟩
    rintro z ⟨ξ, hξ, rfl⟩
    obtain ⟨x, rfl, hx⟩ := hopen ξ
    have hx_mem : x ∈ Metric.closedBall (0 : Lp ℂ 1 μ) C := by
      rw [mem_closedBall_zero_iff] at hξ ⊢
      exact hx.trans (by simpa using mul_le_mul_of_nonneg_left hξ hC_pos.le)
    refine hTK ⟨x, hx_mem, ?_⟩
    change T x = T (pre (α x))
    exact (hS_α x).symm
  let K_S : Set (Lp ℂ 1 μ) := closure (S '' Metric.closedBall (0 : Lp ℂ 1 μ) 1)
  have hKS_cpt : IsCompact K_S :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall
      (f := (S : Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ)) zero_lt_one).mp hS_cpt
  have hKS_mem : Filter.map (fun U ↦ S (approxIdLp μ U)) atBot ≤ 𝓟 K_S := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    refine Filter.Eventually.of_forall fun U ↦ subset_closure ⟨approxIdLp μ U, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, norm_approxIdLp]
  obtain ⟨ψ, _, hψ_cl⟩ := hKS_cpt.exists_mapClusterPt hKS_mem
  let l' : Filter (OpenNhdsOf (1 : G)) :=
    atBot ⊓ Filter.comap (fun U ↦ S (approxIdLp μ U)) (𝓝 ψ)
  have hl'_ne : l'.NeBot := by
    rw [Filter.inf_neBot_iff]
    intro s hs t ht
    obtain ⟨u₀, hu₀, hsub⟩ := Filter.mem_comap.mp ht
    obtain ⟨z, hz, U, hU, rfl⟩ :=
      (clusterPt_iff_nonempty.mp hψ_cl) hu₀ (Filter.image_mem_map hs)
    exact ⟨U, hU, hsub hz⟩
  have hl'_ψ : Tendsto (fun U ↦ S (approxIdLp μ U)) l' (𝓝 ψ) :=
    Filter.tendsto_comap.mono_left inf_le_right
  have hν_eq : ν = toMeasureDual μ ψ := by
    have h1 :
        Tendsto (fun U ↦ StrongDual.toWeakDual (toMeasureDual μ (S (approxIdLp μ U)))) l'
          (𝓝 (StrongDual.toWeakDual (toMeasureDual μ ψ))) :=
      ((NormedSpace.Dual.toWeakDual_continuous.comp (toMeasureDual μ).continuous).tendsto ψ).comp
        hl'_ψ
    have h2 :
        Tendsto (fun U ↦ StrongDual.toWeakDual (toMeasureDual μ (S (approxIdLp μ U)))) l'
          (𝓝 (StrongDual.toWeakDual ν)) := by
      refine ((tendsto_measureConv_approxIdLp_weakDual (μ := μ) ν).mono_left inf_le_left).congr
        fun U ↦ ?_
      rw [hS_meas]
    exact StrongDual.toWeakDual.injective (tendsto_nhds_unique h2 h1)
  refine ⟨ψ, fun φ ↦ toMeasureDual_injective ?_⟩
  rw [hν φ, hν_eq, toMeasureDual_convolutionL]

end RepresentationTheorems

/-! ### 3. Sakai–Akemann Compactness Characterization and Proposition 3.3 -/

section CompactnessCharacterization

private noncomputable def continuousToZeroAtInftyOfCompact
    {G : Type*} [TopologicalSpace G] [CompactSpace G]
    (h : C(G, ℂ)) : C₀(G, ℂ) where
  toFun := h
  continuous_toFun := h.continuous
  zero_at_infty' := by simp [Filter.cocompact_eq_bot]

private lemma norm_zeroAtInfty_coe_le {G : Type*} [TopologicalSpace G] (f : C₀(G, ℂ)) (x : G) :
    ‖f x‖ ≤ ‖f‖ :=
  f.toBCF.norm_coe_le_norm x

private lemma integrable_comp_mul_inv_mul_lp
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    (h : C(G, ℂ)) (x : G) (φ : Lp ℂ 1 μ) :
    Integrable (fun y ↦ h (x * y⁻¹) * φ y) μ := by
  let h₀ := continuousToZeroAtInftyOfCompact h
  refine (L1.integrable_coeFn φ).bdd_mul (c := ‖h₀‖)
    (h.continuous.comp (continuous_const.mul continuous_inv)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  exact norm_zeroAtInfty_coe_le h₀ (x * y⁻¹)

private lemma norm_integral_conv_diff_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    (h : C(G, ℂ)) (x₁ x₂ : G) (φ : Lp ℂ 1 μ) :
    ‖(∫ y, h (x₁ * y⁻¹) * φ y ∂μ) - (∫ y, h (x₂ * y⁻¹) * φ y ∂μ)‖ ≤
      ‖leftShiftZeroAtInfty x₁ (continuousToZeroAtInftyOfCompact h) -
        leftShiftZeroAtInfty x₂ (continuousToZeroAtInftyOfCompact h)‖ * ‖φ‖ := by
  let h₀ := continuousToZeroAtInftyOfCompact h
  let c : ℝ := ‖leftShiftZeroAtInfty x₁ h₀ - leftShiftZeroAtInfty x₂ h₀‖
  rw [← integral_sub (integrable_comp_mul_inv_mul_lp h x₁ φ)
    (integrable_comp_mul_inv_mul_lp h x₂ φ)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono :
      ∫ y, ‖h (x₁ * y⁻¹) * φ y - h (x₂ * y⁻¹) * φ y‖ ∂μ ≤
        ∫ y, c * ‖φ y‖ ∂μ := by
    refine integral_mono
      ((integrable_comp_mul_inv_mul_lp h x₁ φ).sub
        (integrable_comp_mul_inv_mul_lp h x₂ φ)).norm
      ((L1.integrable_coeFn φ).norm.const_mul c) fun y ↦ ?_
    rw [← sub_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact norm_zeroAtInfty_coe_le (leftShiftZeroAtInfty x₁ h₀ - leftShiftZeroAtInfty x₂ h₀) y⁻¹
  exact hmono.trans_eq
    (by rw [MeasureTheory.integral_const_mul c (fun y ↦ ‖φ y‖), L1.norm_eq_integral_norm (f := φ)])

private lemma isCompactOperator_convolutionL_continuous_of_compactSpace
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    (h : C(G, ℂ)) :
    IsCompactOperator
      (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top (ContinuousMap.toLp 1 μ ℂ h)) := by
  have : μ.IsInvInvariant :=
    MeasureTheory.Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  let h₀ := continuousToZeroAtInftyOfCompact h
  let eBC := ContinuousMap.linearIsometryBoundedOfCompact G ℂ ℂ
  let M_lin : Lp ℂ 1 μ →ₗ[ℂ] (G →ᵇ ℂ) :=
    { toFun := fun φ ↦ eBC
        { toFun := fun x ↦ ∫ y, h (x * y⁻¹) * φ y ∂μ
          continuous_toFun := by
            rw [continuous_iff_continuousAt]
            intro x₀
            rw [Metric.continuousAt_iff']
            intro ε hε
            by_cases hφ0 : ‖φ‖ = 0
            · filter_upwards with x
              have h0 :
                  ‖(∫ y, h (x * y⁻¹) * φ y ∂μ) - (∫ y, h (x₀ * y⁻¹) * φ y ∂μ)‖ ≤ 0 :=
                (norm_integral_conv_diff_le h x x₀ φ).trans_eq (by simp [hφ0])
              rw [dist_eq_norm]
              exact lt_of_le_of_lt h0 hε
            · have hφ_pos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ0)
              have hcont := (continuous_leftShiftZeroAtInfty h₀).tendsto x₀
              have hmem := (Metric.tendsto_nhds.mp hcont) (ε / ‖φ‖) (div_pos hε hφ_pos)
              filter_upwards [hmem] with x hx
              rw [dist_eq_norm] at hx ⊢
              calc ‖(∫ y, h (x * y⁻¹) * φ y ∂μ) - (∫ y, h (x₀ * y⁻¹) * φ y ∂μ)‖
                  ≤ ‖leftShiftZeroAtInfty x h₀ - leftShiftZeroAtInfty x₀ h₀‖ * ‖φ‖ :=
                    norm_integral_conv_diff_le h x x₀ φ
                _ < (ε / ‖φ‖) * ‖φ‖ := mul_lt_mul_of_pos_right hx hφ_pos
                _ = ε := div_mul_cancel₀ ε hφ0 }
      map_add' := fun φ₁ φ₂ ↦ by
        ext x
        change (∫ y, h (x * y⁻¹) * (φ₁ + φ₂) y ∂μ) =
          (∫ y, h (x * y⁻¹) * φ₁ y ∂μ) + (∫ y, h (x * y⁻¹) * φ₂ y ∂μ)
        have hcongr :
            ∫ y, h (x * y⁻¹) * (φ₁ + φ₂) y ∂μ =
              ∫ y, (h (x * y⁻¹) * φ₁ y + h (x * y⁻¹) * φ₂ y) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add φ₁ φ₂] with y hy
          rw [hy, Pi.add_apply, mul_add]
        rw [hcongr]
        exact integral_add (integrable_comp_mul_inv_mul_lp h x φ₁)
          (integrable_comp_mul_inv_mul_lp h x φ₂)
      map_smul' := fun c φ ↦ by
        ext x
        change (∫ y, h (x * y⁻¹) * (c • φ) y ∂μ) = c * (∫ y, h (x * y⁻¹) * φ y ∂μ)
        have hcongr :
            ∫ y, h (x * y⁻¹) * (c • φ) y ∂μ = ∫ y, c * (h (x * y⁻¹) * φ y) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c φ] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul, mul_left_comm]
        rw [hcongr, MeasureTheory.integral_const_mul c (fun y ↦ h (x * y⁻¹) * φ y)] }
  have hM_pt_le (φ : Lp ℂ 1 μ) (x : G) : ‖M_lin φ x‖ ≤ ‖h₀‖ * ‖φ‖ := by
    change ‖∫ y, h (x * y⁻¹) * φ y ∂μ‖ ≤ ‖h₀‖ * ‖φ‖
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : ∫ y, ‖h (x * y⁻¹) * φ y‖ ∂μ ≤ ∫ y, ‖h₀‖ * ‖φ y‖ ∂μ := by
      refine integral_mono (integrable_comp_mul_inv_mul_lp h x φ).norm
        ((L1.integrable_coeFn φ).norm.const_mul ‖h₀‖) fun y ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_zeroAtInfty_coe_le h₀ (x * y⁻¹)) (norm_nonneg _)
    exact hmono.trans_eq
      (by rw [MeasureTheory.integral_const_mul ‖h₀‖ (fun y ↦ ‖φ y‖),
        L1.norm_eq_integral_norm (f := φ)])
  let M : Lp ℂ 1 μ →L[ℂ] (G →ᵇ ℂ) :=
    M_lin.mkContinuous ‖h₀‖ fun φ ↦
      (BoundedContinuousFunction.norm_le (by positivity)).mpr (hM_pt_le φ)
  have hM_cpt : IsCompactOperator M := by
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall
      (f := (M : Lp ℂ 1 μ →ₗ[ℂ] (G →ᵇ ℂ))) zero_lt_one).mpr ?_
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) ‖h₀‖)
      (isCompact_closedBall 0 ‖h₀‖) (M '' Metric.closedBall (0 : Lp ℂ 1 μ) 1) ?_ ?_
    · rintro _ x ⟨φ, hφ, rfl⟩
      rw [mem_closedBall_zero_iff] at hφ ⊢
      exact (hM_pt_le φ x).trans (mul_le_of_le_one_right (norm_nonneg h₀) hφ)
    · intro x₀
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      have hcont := (continuous_leftShiftZeroAtInfty h₀).tendsto x₀
      have hmem := (Metric.tendsto_nhds.mp hcont) ε hε
      filter_upwards [hmem] with x hx
      rintro ⟨_, φ, hφ, rfl⟩
      rw [mem_closedBall_zero_iff] at hφ
      rw [dist_comm, dist_eq_norm] at hx ⊢
      calc ‖M φ x - M φ x₀‖
          ≤ ‖leftShiftZeroAtInfty x h₀ - leftShiftZeroAtInfty x₀ h₀‖ * ‖φ‖ :=
            norm_integral_conv_diff_le h x x₀ φ
        _ ≤ ‖leftShiftZeroAtInfty x h₀ - leftShiftZeroAtInfty x₀ h₀‖ * 1 :=
            mul_le_mul_of_nonneg_left hφ (norm_nonneg _)
        _ < ε := by
          rw [mul_one, norm_sub_rev]
          exact hx
  let J : (G →ᵇ ℂ) →L[ℂ] Lp ℂ 1 μ :=
    (ContinuousMap.toLp 1 μ ℂ).comp eBC.symm.toLinearIsometry.toContinuousLinearMap
  have hJM :
      J.comp M =
        Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top (ContinuousMap.toLp 1 μ ℂ h) := by
    have hdense := ContinuousMap.toLp_denseRange (μ := μ) (E := ℂ) (𝕜 := ℂ) ENNReal.one_ne_top
    refine DFunLike.coe_injective (Continuous.ext_on hdense (J.comp M).continuous
      (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top
        (ContinuousMap.toLp 1 μ ℂ h)).continuous ?_)
    rintro _ ⟨g, rfl⟩
    have hhs : HasCompactSupport (h : G → ℂ) := HasCompactSupport.of_compactSpace _
    have hgs : HasCompactSupport (g : G → ℂ) := HasCompactSupport.of_compactSpace _
    have hhi := h.continuous.integrable_of_hasCompactSupport (μ := μ) hhs
    have hgi := g.continuous.integrable_of_hasCompactSupport (μ := μ) hgs
    have h_eq : ContinuousMap.toLp 1 μ ℂ h = hhi.toL1 h :=
      Lp.ext ((ContinuousMap.coeFn_toLp (μ := μ) h).trans hhi.coeFn_toL1.symm)
    have g_eq : ContinuousMap.toLp 1 μ ℂ g = hgi.toL1 g :=
      Lp.ext ((ContinuousMap.coeFn_toLp (μ := μ) g).trans hgi.coeFn_toL1.symm)
    rw [h_eq, g_eq]
    refine Lp.ext ?_
    have hx1_ae :
        ContinuousMap.toLp 1 μ ℂ (eBC.symm (M (hgi.toL1 g))) =ᵐ[μ] eBC.symm (M (hgi.toL1 g)) :=
      ContinuousMap.coeFn_toLp μ (eBC.symm (M (hgi.toL1 g)))
    filter_upwards [hx1_ae,
      Lp.convolutionL_toL1_ae_eq (μ := μ) h.continuous hhs g.continuous hgs] with x hx1 hx2
    change (ContinuousMap.toLp 1 μ ℂ (eBC.symm (M (hgi.toL1 g)))) x =
      (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top (hhi.toL1 h) (hgi.toL1 g)) x
    rw [hx1, hx2]
    have hsymm : (eBC.symm (M (hgi.toL1 g))) x = ∫ y, h (x * y⁻¹) * (hgi.toL1 g) y ∂μ := rfl
    rw [hsymm]
    have hcongr : ∫ y, h (x * y⁻¹) * (hgi.toL1 g) y ∂μ = ∫ y, h (x * y⁻¹) * g y ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hgi.coeFn_toL1] with y hy; rw [hy]
    rw [hcongr]
    simp_rw [smul_eq_mul]
    rw [← integral_inv_eq_self (fun y ↦ h (x * y⁻¹) * g y) μ,
      ← integral_mul_left_eq_self (fun y ↦ h (x * y⁻¹⁻¹) * g y⁻¹) x⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [inv_inv, mul_inv_cancel_left, mul_inv_rev]
  rw [← hJM]
  exact hM_cpt.clm_comp J

/-- **Sakai–Akemann compactness (compact group direction)**: if `G` is compact, then for every
`ψ ∈ Lp ℂ 1 μ`, the left convolution operator `φ ↦ ψ * φ` on `Lp ℂ 1 μ` is compact. -/
theorem isCompactOperator_convolutionL_of_compactSpace
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    (ψ : Lp ℂ 1 μ) :
    IsCompactOperator (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top ψ) := by
  let L_conv : Lp ℂ 1 μ →L[ℂ] (Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) :=
    Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top
  let S : Set (Lp ℂ 1 μ) := L_conv ⁻¹' {T : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ | IsCompactOperator T}
  have hS_closed : IsClosed S :=
    isClosed_setOfPred_isCompactOperator.preimage L_conv.continuous
  have hdense := ContinuousMap.toLp_denseRange (μ := μ) (E := ℂ) (𝕜 := ℂ) ENNReal.one_ne_top
  have hsub : Set.range (ContinuousMap.toLp 1 μ ℂ) ⊆ S := by
    rintro _ ⟨h, rfl⟩
    exact isCompactOperator_convolutionL_continuous_of_compactSpace h
  have hcl : closure S = Set.univ :=
    Set.eq_univ_of_subset (closure_mono hsub) hdense.closure_eq
  exact hS_closed.closure_subset (hcl.symm ▸ Set.mem_univ ψ)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

private lemma norm_sub_eq_add_of_disjoint_right_translate
    {g : G → ℂ} {g_lp : Lp ℂ 1 μ} (hg_eq : g_lp =ᵐ[μ] g)
    {x₁ x₂ : G} (hdisj : Disjoint ((tsupport g) * ({x₁} : Set G)) ((tsupport g) * {x₂})) :
    ‖Lp.rightTranslation μ 1 ℂ x₁⁻¹ g_lp - Lp.rightTranslation μ 1 ℂ x₂⁻¹ g_lp‖ =
      2 * ‖g_lp‖ := by
  let u₁ := Lp.rightTranslation μ 1 ℂ x₁⁻¹ g_lp
  let u₂ := Lp.rightTranslation μ 1 ℂ x₂⁻¹ g_lp
  have hvan (x : G) : ∀ᵐ z ∂μ, z ∉ (tsupport g) * ({x} : Set G) →
      (Lp.rightTranslation μ 1 ℂ x⁻¹ g_lp) z = 0 := by
    filter_upwards [Lp.coeFn_rightTranslation (𝕜 := ℂ) x⁻¹ g_lp,
      (quasiMeasurePreserving_mul_right_of_regular μ x⁻¹).ae hg_eq] with z hz1 hz2 hz_not
    rw [hz1, hz2]
    have hzx : z * x⁻¹ ∉ tsupport g := fun hmem ↦
      hz_not ⟨z * x⁻¹, hmem, x, Set.mem_singleton x, inv_mul_cancel_right z x⟩
    rw [image_eq_zero_of_notMem_tsupport hzx, smul_zero]
  rw [L1.norm_eq_integral_norm]
  have hcongr : ∫ z, ‖(u₁ - u₂) z‖ ∂μ = ∫ z, (‖u₁ z‖ + ‖u₂ z‖) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u₁ u₂, hvan x₁, hvan x₂] with z hsub h1 h2
    rw [hsub, Pi.sub_apply]
    by_cases hz₁ : z ∈ (tsupport g) * ({x₁} : Set G)
    · have hz₂ : z ∉ (tsupport g) * ({x₂} : Set G) :=
        Set.disjoint_left.mp hdisj hz₁
      rw [h2 hz₂, sub_zero, norm_zero, add_zero]
    · rw [h1 hz₁, zero_sub, norm_neg, norm_zero, zero_add]
  rw [hcongr, integral_add (L1.integrable_coeFn u₁).norm (L1.integrable_coeFn u₂).norm,
    ← L1.norm_eq_integral_norm (f := u₁), ← L1.norm_eq_integral_norm (f := u₂),
    (Lp.rightTranslation μ 1 ℂ x₁⁻¹).norm_map, (Lp.rightTranslation μ 1 ℂ x₂⁻¹).norm_map,
    two_mul]

/-- **Sakai–Akemann compactness (non-compact group direction)**: if `ψ ∈ Lp ℂ 1 μ` is nonzero and
the left convolution operator `φ ↦ ψ * φ` on `Lp ℂ 1 μ` is compact, then `G` is compact. -/
theorem compactSpace_of_isCompactOperator_convolutionL
    {ψ : Lp ℂ 1 μ} (hψ : ψ ≠ 0)
    (hcpt : IsCompactOperator (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top ψ)) :
    CompactSpace G := by
  classical
  by_contra hnc
  have hnot_univ : ¬ IsCompact (Set.univ : Set G) := fun hc ↦ hnc (isCompact_univ_iff.mp hc)
  have hlim := tendsto_convolutionL_approxIdLp_right (μ := μ) ψ
  have hev : ∀ᶠ U in (atBot : Filter (OpenNhdsOf (1 : G))),
      Lp.convolutionL μ 1 ENNReal.one_ne_top ψ (approxIdLp μ U) ≠ 0 :=
    hlim.eventually_ne hψ
  obtain ⟨U₀, hU₀⟩ := hev.exists
  let φ₀ : Lp ℂ 1 μ := approxIdLp μ U₀
  let f : Lp ℂ 1 μ := Lp.convolutionL μ 1 ENNReal.one_ne_top ψ φ₀
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hU₀
  obtain ⟨g_lp, hg_ball, g, _, hgs, hg_eq⟩ :=
    Metric.dense_iff.mp
      (Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μ) ENNReal.one_ne_top)
      f (‖f‖ / 4) (by positivity)
  have hg_dist : ‖f - g_lp‖ < ‖f‖ / 4 := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact Metric.mem_ball.mp hg_ball
  have hg_norm_gt : 3 * ‖f‖ / 4 < ‖g_lp‖ := by
    have := norm_sub_norm_le f g_lp
    linarith
  let K : Set G := tsupport g
  have hK_inv_mul : IsCompact (K⁻¹ * K) := hgs.inv.mul hgs
  have hstep : ∀ s : Finset G, ∃ y : G, ∀ x ∈ s, y ∉ (K⁻¹ * K) * ({x} : Set G) := by
    intro s
    have hfin_cpt : IsCompact (⋃ x ∈ s, (K⁻¹ * K) * ({x} : Set G)) :=
      s.isCompact_biUnion fun x _ ↦ hK_inv_mul.mul isCompact_singleton
    have hne_univ : (⋃ x ∈ s, (K⁻¹ * K) * ({x} : Set G)) ≠ Set.univ := fun heq ↦
      hnot_univ (heq ▸ hfin_cpt)
    obtain ⟨y, hy⟩ := Set.ne_univ_iff_exists_notMem _ |>.mp hne_univ
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hy
    exact ⟨y, hy⟩
  let seq : ℕ → G := fun n ↦ Nat.strongRecOn (motive := fun _ ↦ G) n fun k ih ↦
    Classical.choose
      (hstep ((Finset.range k).attach.image fun j ↦ ih j.1 (Finset.mem_range.mp j.2)))
  have hseq_sep : ∀ m n : ℕ, m < n → seq n ∉ (K⁻¹ * K) * ({seq m} : Set G) := by
    intro m n hmn
    have heq : seq n = Classical.choose
        (hstep ((Finset.range n).attach.image fun k ↦ seq k.1)) := by
      dsimp only [seq]
      rw [Nat.strongRecOn_eq]
    rw [heq]
    refine Classical.choose_spec
      (hstep ((Finset.range n).attach.image fun k ↦ seq k.1)) (seq m) ?_
    exact Finset.mem_image.mpr
      ⟨⟨m, Finset.mem_range.mpr hmn⟩, Finset.mem_attach _ _, rfl⟩
  have hdisj_of_lt : ∀ m n : ℕ, m < n →
      Disjoint (K * ({seq m} : Set G)) (K * ({seq n} : Set G)) := by
    intro m n hmn
    rw [Set.disjoint_left]
    rintro z ⟨k₁, hk₁, y₁, hy₁, rfl⟩ ⟨k₂, hk₂, y₂, hy₂, h_eq⟩
    simp only [Set.mem_singleton_iff] at hy₁ hy₂
    subst hy₁ hy₂
    dsimp only at h_eq
    apply hseq_sep m n hmn
    refine ⟨k₂⁻¹ * k₁, ⟨k₂⁻¹, Set.mem_inv.mpr (by simpa using hk₂), k₁, hk₁, rfl⟩,
      seq m, Set.mem_singleton _, ?_⟩
    calc (k₂⁻¹ * k₁) * seq m = k₂⁻¹ * (k₁ * seq m) := mul_assoc _ _ _
      _ = k₂⁻¹ * (k₂ * seq n) := by rw [h_eq]
      _ = seq n := inv_mul_cancel_left k₂ (seq n)
  have hdist_gt : ∀ m n : ℕ, m ≠ n →
      ‖f‖ < dist (Lp.rightTranslation μ 1 ℂ (seq m)⁻¹ f)
        (Lp.rightTranslation μ 1 ℂ (seq n)⁻¹ f) := by
    suffices hlt : ∀ m n : ℕ, m < n →
        ‖f‖ < dist (Lp.rightTranslation μ 1 ℂ (seq m)⁻¹ f)
          (Lp.rightTranslation μ 1 ℂ (seq n)⁻¹ f) by
      intro m n hne
      rcases lt_trichotomy m n with h | rfl | h
      · exact hlt m n h
      · exact absurd rfl hne
      · rw [dist_comm]
        exact hlt n m h
    intro m n hmn
    let u₁ := Lp.rightTranslation μ 1 ℂ (seq m)⁻¹ g_lp
    let u₂ := Lp.rightTranslation μ 1 ℂ (seq n)⁻¹ g_lp
    let v₁ := Lp.rightTranslation μ 1 ℂ (seq m)⁻¹ f
    let v₂ := Lp.rightTranslation μ 1 ℂ (seq n)⁻¹ f
    have hu_norm : ‖u₁ - u₂‖ = 2 * ‖g_lp‖ :=
      norm_sub_eq_add_of_disjoint_right_translate hg_eq (hdisj_of_lt m n hmn)
    have hv₁u₁ : ‖v₁ - u₁‖ < ‖f‖ / 4 := by
      rw [← map_sub, (Lp.rightTranslation μ 1 ℂ (seq m)⁻¹).norm_map]
      exact hg_dist
    have hv₂u₂ : ‖u₂ - v₂‖ < ‖f‖ / 4 := by
      rw [norm_sub_rev, ← map_sub, (Lp.rightTranslation μ 1 ℂ (seq n)⁻¹).norm_map]
      exact hg_dist
    have htri : ‖u₁ - u₂‖ ≤ ‖u₁ - v₁‖ + ‖v₁ - v₂‖ + ‖v₂ - u₂‖ := by
      calc ‖u₁ - u₂‖ = ‖(u₁ - v₁) + (v₁ - v₂) + (v₂ - u₂)‖ := by
            congr 1; abel
        _ ≤ ‖(u₁ - v₁) + (v₁ - v₂)‖ + ‖v₂ - u₂‖ := norm_add_le _ _
        _ ≤ ‖u₁ - v₁‖ + ‖v₁ - v₂‖ + ‖v₂ - u₂‖ := by
            gcongr; exact norm_add_le _ _
    rw [norm_sub_rev u₁ v₁, norm_sub_rev v₂ u₂] at htri
    rw [dist_eq_norm]
    change ‖f‖ < ‖v₁ - v₂‖
    linarith
  let K_cpt : Set (Lp ℂ 1 μ) :=
    closure ((Lp.convolutionL μ 1 ENNReal.one_ne_top ψ) '' Metric.closedBall (0 : Lp ℂ 1 μ) 1)
  have hK_cpt : IsCompact K_cpt :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall
      (f := (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top ψ :
        Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ)) zero_lt_one).mp hcpt
  have hmem_K (n : ℕ) : Lp.rightTranslation μ 1 ℂ (seq n)⁻¹ f ∈ K_cpt := by
    refine subset_closure ⟨Lp.rightTranslation μ 1 ℂ (seq n)⁻¹ φ₀, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, (Lp.rightTranslation μ 1 ℂ (seq n)⁻¹).norm_map,
        norm_approxIdLp]
    · exact (Lp.rightTranslation_convolutionL (seq n)⁻¹ ψ φ₀).symm
  obtain ⟨y, _, φ_sub, hφ_mono, hφ_tendsto⟩ := hK_cpt.tendsto_subseq hmem_K
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_tendsto.cauchySeq (‖f‖ / 2) (by positivity)
  have hlt_half := hN N le_rfl (N + 1) (Nat.le_succ N)
  dsimp only [Function.comp_apply] at hlt_half
  have hgt_full := hdist_gt (φ_sub N) (φ_sub (N + 1))
    (hφ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N)))
  linarith

private lemma isCompactOperator_convolutionL_of_comp_surjective
    {α : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ} (hsurj : Function.Surjective α)
    {ψ : Lp ℂ 1 μ}
    (hcpt : IsCompactOperator
      ((Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top ψ).comp α)) :
    IsCompactOperator (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top ψ) := by
  obtain ⟨C, hC_pos, hopen⟩ := α.exists_preimage_norm_le hsurj
  let T := (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top ψ).comp α
  let L := Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top ψ
  obtain ⟨K, hK_cpt, hTK⟩ :=
    IsCompactOperator.image_closedBall_subset_compact (f := (T : Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ))
      hcpt C
  refine (isCompactOperator_iff_image_closedBall_subset_compact
    (f := (L : Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ)) zero_lt_one).mpr ⟨K, hK_cpt, ?_⟩
  rintro z ⟨ξ, hξ, rfl⟩
  obtain ⟨x, rfl, hx⟩ := hopen ξ
  have hx_mem : x ∈ Metric.closedBall (0 : Lp ℂ 1 μ) C := by
    rw [mem_closedBall_zero_iff] at hξ ⊢
    exact hx.trans (by simpa using mul_le_mul_of_nonneg_left hξ hC_pos.le)
  exact hTK ⟨x, hx_mem, rfl⟩

/-- For a continuous surjective algebra endomorphism `α` on `L¹(G)`, there exists a nonzero compact
Jordan left `α`-centralizer on `L¹(G)` if and only if `G` is compact. -/
theorem exists_nonzero_compact_isGroupJordanLeftAlphaCentralizer_iff_compactSpace
    {α : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ}
    (hα : ∀ φ ψ, α (Lp.convolutionL μ 1 ENNReal.one_ne_top φ ψ) =
      Lp.convolutionL μ 1 ENNReal.one_ne_top (α φ) (α ψ))
    (hsurj : Function.Surjective α) :
    (∃ T : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ,
        T ≠ 0 ∧ IsCompactOperator T ∧
          IsGroupJordanLeftAlphaCentralizer (μ := μ) α (T : Lp ℂ 1 μ →+ Lp ℂ 1 μ)) ↔
      CompactSpace G := by
  constructor
  · rintro ⟨T, hT_ne, hT_cpt, hT⟩
    obtain ⟨ψ, hψ_eq⟩ := exists_lp_of_compact_isGroupJordanLeftAlphaCentralizer hα hsurj hT_cpt hT
    have hψ_ne : ψ ≠ 0 := by
      intro h0
      apply hT_ne
      ext1 φ
      rw [hψ_eq φ, h0, map_zero, zero_apply, zero_apply]
    have hcomp_eq :
        (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top ψ).comp α = T := by
      ext1 φ
      exact (hψ_eq φ).symm
    have hL_cpt :
        IsCompactOperator (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top ψ) :=
      isCompactOperator_convolutionL_of_comp_surjective hsurj (hcomp_eq ▸ hT_cpt)
    exact compactSpace_of_isCompactOperator_convolutionL hψ_ne hL_cpt
  · intro _
    let U₀ : OpenNhdsOf (1 : G) := ⟨⊤, Set.mem_univ 1⟩
    let ψ₀ : Lp ℂ 1 μ := approxIdLp μ U₀
    have hψ₀_ne : ψ₀ ≠ 0 := by
      intro h0
      have h1 : ‖ψ₀‖ = 1 := norm_approxIdLp U₀
      rw [h0, norm_zero] at h1
      norm_num at h1
    let T : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
      (Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top ψ₀).comp α
    refine ⟨T, ?_, (isCompactOperator_convolutionL_of_compactSpace ψ₀).comp_clm α, ?_⟩
    · intro hzero
      have hlim := tendsto_convolutionL_approxIdLp_right (μ := μ) ψ₀
      obtain ⟨U, hU⟩ := (hlim.eventually_ne hψ₀_ne).exists
      obtain ⟨φ₀, hφ₀⟩ := hsurj (approxIdLp μ U)
      have hTφ₀ : T φ₀ = 0 := DFunLike.congr_fun hzero φ₀
      change Lp.convolutionL μ 1 ENNReal.one_ne_top ψ₀ (α φ₀) = 0 at hTφ₀
      rw [hφ₀] at hTφ₀
      exact hU hTφ₀
    · intro φ
      change Lp.convolutionL μ 1 ENNReal.one_ne_top ψ₀
          (α (Lp.convolutionL μ 1 ENNReal.one_ne_top φ φ)) =
        Lp.convolutionL μ 1 ENNReal.one_ne_top
          (Lp.convolutionL μ 1 ENNReal.one_ne_top ψ₀ (α φ)) (α φ)
      rw [hα φ φ, ← Lp.convolutionL_assoc ψ₀ (α φ) (α φ)]

/-- For a continuous surjective algebra endomorphism `α` on `L¹(G)`, every `L¹(G)`-induced left
`α`-centralizer `φ ↦ ψ * α φ` (`ψ ∈ Lp ℂ 1 μ`) is compact if and only if `G` is compact. -/
theorem forall_lp_compact_isGroupLeftAlphaCentralizer_iff_compactSpace
    {α : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ} (hsurj : Function.Surjective α) :
    (∀ ψ : Lp ℂ 1 μ,
        IsCompactOperator
          ((Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top ψ).comp α)) ↔
      CompactSpace G := by
  constructor
  · intro hall
    let U₀ : OpenNhdsOf (1 : G) := ⟨⊤, Set.mem_univ 1⟩
    let ψ₀ : Lp ℂ 1 μ := approxIdLp μ U₀
    have hψ₀_ne : ψ₀ ≠ 0 := by
      intro h0
      have h1 : ‖ψ₀‖ = 1 := norm_approxIdLp U₀
      rw [h0, norm_zero] at h1
      norm_num at h1
    exact compactSpace_of_isCompactOperator_convolutionL hψ₀_ne
      (isCompactOperator_convolutionL_of_comp_surjective hsurj (hall ψ₀))
  · intro _ ψ
    exact (isCompactOperator_convolutionL_of_compactSpace ψ).comp_clm α

/-- Three-way compactness equivalence on `L¹(G)` for a continuous surjective algebra endomorphism
`α`:
(a) there exists a nonzero compact Jordan left `α`-centralizer on `L¹(G)`;
(b') for every `ψ ∈ Lp ℂ 1 μ`, the left `α`-centralizer `φ ↦ ψ * α φ` is compact;
(c) `G` is compact. -/
theorem prop_3_3_repaired
    {α : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ}
    (hα : ∀ φ ψ, α (Lp.convolutionL μ 1 ENNReal.one_ne_top φ ψ) =
      Lp.convolutionL μ 1 ENNReal.one_ne_top (α φ) (α ψ))
    (hsurj : Function.Surjective α) :
    ((∃ T : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ,
        T ≠ 0 ∧ IsCompactOperator T ∧
          IsGroupJordanLeftAlphaCentralizer (μ := μ) α (T : Lp ℂ 1 μ →+ Lp ℂ 1 μ)) ↔
      (∀ ψ : Lp ℂ 1 μ,
        IsCompactOperator
          ((Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top ψ).comp α))) ∧
    ((∀ ψ : Lp ℂ 1 μ,
        IsCompactOperator
          ((Lp.convolutionL (𝕜 := ℂ) (E := ℂ) μ 1 ENNReal.one_ne_top ψ).comp α)) ↔
      CompactSpace G) :=
  ⟨(exists_nonzero_compact_isGroupJordanLeftAlphaCentralizer_iff_compactSpace hα hsurj).trans
    (forall_lp_compact_isGroupLeftAlphaCentralizer_iff_compactSpace hsurj).symm,
   forall_lp_compact_isGroupLeftAlphaCentralizer_iff_compactSpace hsurj⟩

end CompactnessCharacterization

end Papers.arxiv_2410_02553
