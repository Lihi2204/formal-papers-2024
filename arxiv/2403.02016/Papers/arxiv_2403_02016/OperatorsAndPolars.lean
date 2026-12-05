module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, "Limited type subsets of
   locally convex spaces", arXiv:2403.02016v1, https://arxiv.org/abs/2403.02016. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_02016/README.md.
-/

public import Papers.arxiv_2403_02016.Defs

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Barrelledness, Operator Classes, Polar Topologies, and Schur Preliminaries

Space, operator, and polar-topology definitions together with preliminary results from Saak
Gabriyelyan, *Limited type subsets of locally convex spaces*, `arXiv:2403.02016v1` (Sections 2
and 5):

1. **Weak barrelledness, sequence adjoint `S_p`, and compact-type operators**: `p`-barrelled and
   `p`-quasibarrelled spaces (`IsPBarrelled`, `IsPQuasibarrelled`, `IsC0Barrelled`,
   `IsC0Quasibarrelled`), coordinate sequence adjoints `seqAdjointLp` and `seqAdjointC0`, and the
   eight compact-type operator classes between locally convex spaces.
2. **Polar topologies, feral spaces, and Grothendieck spaces**: polar topologies
   `pqVStarPolarTopology`, `pqEVStarPolarTopology`, `pqLimitedPolarTopology`,
   `pqELimitedPolarTopology`, and `coarsePLimitedPolarTopology` on `StrongDual 𝕜 E` (where in
   Mathlib's `TopologicalSpace` order, `t₁ ≤ t₂` means `t₁` is *finer* than `t₂`), `IsFeralSpace`,
   and `IsGrothendieckSpace`.
3. **Preliminary Schur and `ℓ_p / c₀` compactness lemmas**: relative sequential compactness and
   weak sequential completeness under the Schur property, and relative compactness criteria in
   `ℓ_p(ℕ, 𝕜)` and `C₀(ℕ, 𝕜)`.

## Main declarations

- `Papers.arxiv_2403_02016.IsPBarrelled`, `Papers.arxiv_2403_02016.IsPQuasibarrelled`,
  `Papers.arxiv_2403_02016.seqAdjointLp`, `Papers.arxiv_2403_02016.seqAdjointC0`,
  `Papers.arxiv_2403_02016.IsCompactLCSOp`, `Papers.arxiv_2403_02016.IsSeqCompactOp`,
  `Papers.arxiv_2403_02016.IsPrecompactOp`, `Papers.arxiv_2403_02016.IsSeqPrecompactOp`,
  `Papers.arxiv_2403_02016.IsWeaklyCompactLCSOp`,
  `Papers.arxiv_2403_02016.IsWeaklySeqCompactOp`,
  `Papers.arxiv_2403_02016.IsWeaklySeqPrecompactOp`, `Papers.arxiv_2403_02016.IsBoundedLCSOp`
- `Papers.arxiv_2403_02016.pqVStarPolarTopology`,
  `Papers.arxiv_2403_02016.pqLimitedPolarTopology`,
  `Papers.arxiv_2403_02016.coarsePLimitedPolarTopology`,
  `Papers.arxiv_2403_02016.IsFeralSpace`, `Papers.arxiv_2403_02016.IsGrothendieckSpace`
- `Papers.arxiv_2403_02016.hasSchurProperty_iff_isRelSeqCompact_eq`,
  `Papers.arxiv_2403_02016.isSeqPrecompact_of_isWeaklySeqPrecompact_of_hasSchurProperty`,
  `Papers.arxiv_2403_02016.isSeqComplete_weakSpace_of_hasSchurProperty`,
  `Papers.arxiv_2403_02016.isRelCompact_lp_iff`, `Papers.arxiv_2403_02016.isRelCompact_c0_iff`

## Source correspondence

`main.tex` (`arXiv:2403.02016v1`):
- `\label{l:Schur-rel-seq-comp}`: `hasSchurProperty_iff_isRelSeqCompact_eq`,
  `hasSchurProperty_iff_isRelSeqCompact_of_locallyConvex`
- `\label{l:seq-precom-Schur}`: `isSeqPrecompact_of_isWeaklySeqPrecompact_of_hasSchurProperty`,
  `isSeqComplete_weakSpace_of_hasSchurProperty`, `isWeaklySeqPComplete_top_of_hasSchurProperty`
- `\label{def:operators}`: `IsCompactLCSOp`, `IsSeqCompactOp`, `IsPrecompactOp`,
  `IsSeqPrecompactOp`, `IsWeaklyCompactLCSOp`, `IsWeaklySeqCompactOp`,
  `IsWeaklySeqPrecompactOp`, `IsBoundedLCSOp`
- `\label{p:compact-ell-p}`: `isRelCompact_lp_iff`, `isRelCompact_c0_iff`
- `\label{def:V-L-topology}`: `pqVStarPolarTopology`, `pqEVStarPolarTopology`,
  `pqLimitedPolarTopology`, `pqELimitedPolarTopology`, `coarsePLimitedPolarTopology`
- `\label{rem:Lw-Eb-cont}`: `IsFeralSpace`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02016

open Bornology Filter Function LocallyConvex Metric Set TopologicalSpace Topology
open scoped BigOperators ComplexOrder ENNReal NNReal Pointwise UniformConvergenceCLM ZeroAtInfty

/-! ### 1. Weak Barrelledness, Sequence Adjoint `S_p`, and Compact-Type Operators -/

section BarrelledAndOperators

/-- Every weakly `p`-summable sequence in `StrongDual 𝕜 E` is weak-`*` `p`-summable when `E` has
continuous scalar multiplication. -/
theorem isWeakStarPSummable_of_isWeaklyPSummable_strongDual {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    {p : ℝ≥0∞} {χ : ℕ → StrongDual 𝕜 E} (hχ : WeakSpace.IsWeaklyPSummable 𝕜 p χ) :
    WeakDual.IsWeakStarPSummable 𝕜 p χ := fun x ↦
  hχ ⟨⟨⟨fun φ ↦ φ x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, continuous_eval_const x⟩

/-- A space `E` is *`p`-barrelled* if every weak-`*` `p`-summable sequence in `StrongDual 𝕜 E` is
equicontinuous. -/
class IsPBarrelled (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (E : Type*) [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop where
  equicontinuous_of_isWeakStarPSummable :
    ∀ χ : ℕ → StrongDual 𝕜 E, WeakDual.IsWeakStarPSummable 𝕜 p χ →
      Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x)

/-- A space `E` is *`p`-quasibarrelled* if every weakly `p`-summable sequence in `StrongDual 𝕜 E`
is equicontinuous. -/
class IsPQuasibarrelled (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (E : Type*) [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop where
  equicontinuous_of_isWeaklyPSummable :
    ∀ χ : ℕ → StrongDual 𝕜 E, WeakSpace.IsWeaklyPSummable 𝕜 p χ →
      Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x)

/-- A space `E` is *`c₀`-barrelled* if every weak-`*` null sequence in `StrongDual 𝕜 E` is
equicontinuous (`∞`-barrelled). -/
abbrev IsC0Barrelled (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop := IsPBarrelled 𝕜 ∞ E

/-- A space `E` is *`c₀`-quasibarrelled* if every `(E'_β)_w`-null sequence in `StrongDual 𝕜 E` is
equicontinuous (`∞`-quasibarrelled). -/
abbrev IsC0Quasibarrelled (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop := IsPQuasibarrelled 𝕜 ∞ E

theorem isPBarrelled_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (E : Type*) [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] : IsPBarrelled 𝕜 p E =
      (∀ χ : ℕ → StrongDual 𝕜 E, WeakDual.IsWeakStarPSummable 𝕜 p χ →
        Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x)) := propext ⟨(·.1), (⟨·⟩)⟩

theorem isPQuasibarrelled_def (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (E : Type*) [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] : IsPQuasibarrelled 𝕜 p E =
      (∀ χ : ℕ → StrongDual 𝕜 E, WeakSpace.IsWeaklyPSummable 𝕜 p χ →
        Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x)) := propext ⟨(·.1), (⟨·⟩)⟩

section BarrelledAPI
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {p q : ℝ≥0∞}

theorem isPBarrelled_iff : IsPBarrelled 𝕜 p E ↔
    ∀ χ : ℕ → StrongDual 𝕜 E, WeakDual.IsWeakStarPSummable 𝕜 p χ →
      Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x) := ⟨(·.1), (⟨·⟩)⟩

theorem isPQuasibarrelled_iff : IsPQuasibarrelled 𝕜 p E ↔
    ∀ χ : ℕ → StrongDual 𝕜 E, WeakSpace.IsWeaklyPSummable 𝕜 p χ →
      Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x) := ⟨(·.1), (⟨·⟩)⟩

/-- Antitonicity of `IsPBarrelled` in `p ≤ q`. -/
theorem IsPBarrelled.mono (h : IsPBarrelled 𝕜 q E) (hpq : p ≤ q) : IsPBarrelled 𝕜 p E :=
  ⟨fun χ hχ ↦ h.equicontinuous_of_isWeakStarPSummable χ (hχ.mono hpq)⟩

/-- Antitonicity of `IsPQuasibarrelled` in `p ≤ q`. -/
theorem IsPQuasibarrelled.mono (h : IsPQuasibarrelled 𝕜 q E) (hpq : p ≤ q) :
    IsPQuasibarrelled 𝕜 p E :=
  ⟨fun χ hχ ↦ h.equicontinuous_of_isWeaklyPSummable χ (hχ.mono hpq)⟩

/-- Every `p`-barrelled space with continuous scalar multiplication is `p`-quasibarrelled. -/
theorem IsPBarrelled.isPQuasibarrelled [ContinuousSMul 𝕜 E] (h : IsPBarrelled 𝕜 p E) :
    IsPQuasibarrelled 𝕜 p E :=
  ⟨fun χ hχ ↦ h.equicontinuous_of_isWeakStarPSummable χ
    (isWeakStarPSummable_of_isWeaklyPSummable_strongDual hχ)⟩

/-- Every barrelled topological vector space is `p`-barrelled for every `p : ℝ≥0∞`. -/
instance instIsPBarrelledOfBarrelledSpace [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [BarrelledSpace 𝕜 E] (p : ℝ≥0∞) : IsPBarrelled 𝕜 p E where
  equicontinuous_of_isWeakStarPSummable χ hχ := by
    let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
    have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
    have hbdd : ∀ x : E, IsVonNBounded 𝕜 (Set.range fun n ↦ χ n x) := fun x ↦ by
      obtain ⟨C, hC⟩ := (hχ x).bddAbove
      exact (NormedSpace.isVonNBounded_iff 𝕜).2
        (isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨n, rfl⟩; exact hC ⟨n, rfl⟩⟩)
    exact (PolynormableSpace.banach_steinhaus (σ₁₂ := RingHom.id 𝕜) hbdd).equicontinuous

/-- Every quasibarrelled topological vector space is `p`-quasibarrelled for every `p : ℝ≥0∞`. -/
instance instIsPQuasibarrelledOfQuasibarrelledSpace [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [QuasibarrelledSpace 𝕜 E] (p : ℝ≥0∞) : IsPQuasibarrelled 𝕜 p E where
  equicontinuous_of_isWeaklyPSummable χ hχ := by
    have : IsScalarTower ℝ 𝕜 (StrongDual 𝕜 E) := ⟨fun c a φ ↦ by ext x; exact smul_assoc c a (φ x)⟩
    obtain ⟨U, hU, hsub⟩ := StrongDual.exists_mem_nhds_polar_of_isVonNBounded hχ.isVonNBounded
    exact equicontinuous_seq_iff_exists_mem_nhds_polar.2 ⟨U, hU, fun n ↦ hsub ⟨n, rfl⟩⟩
end BarrelledAPI

section SeqAdjoint
variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Coordinate sequence adjoint `S_p(T) = (T^*(e_n^*))_{n ∈ ℕ}` of `T : E →L[𝕜] ℓ_p(ℕ, 𝕜)`. -/
noncomputable def seqAdjointLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p)
    (n : ℕ) : StrongDual 𝕜 E :=
  (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n).comp T

theorem seqAdjointLp_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ) :
    seqAdjointLp T n = (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p n).comp T := by rfl

@[simp, grind =] theorem seqAdjointLp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ) (x : E) : seqAdjointLp T n x = T x n := by
  simp [seqAdjointLp]

/-- For `1 ≤ p < ∞`, `seqAdjointLp T` is weak-`*` `p`-summable. -/
theorem isWeakStarPSummable_seqAdjointLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p) : WeakDual.IsWeakStarPSummable 𝕜 p (seqAdjointLp T) :=
  fun x ↦ lp.IsSeqInLpOrC0.of_ne_top hp (by simpa using lp.memℓp (T x))

/-- Coordinate sequence adjoint `S_∞(T) = (T^*(e_n^*))_{n ∈ ℕ}` of `T : E →L[𝕜] C₀(ℕ, 𝕜)`. -/
noncomputable def seqAdjointC0 (T : E →L[𝕜] C₀(ℕ, 𝕜)) (n : ℕ) : StrongDual 𝕜 E :=
  (ZeroAtInftyContinuousMap.evalCLM 𝕜 n).comp T

theorem seqAdjointC0_def (T : E →L[𝕜] C₀(ℕ, 𝕜)) (n : ℕ) :
    seqAdjointC0 T n = (ZeroAtInftyContinuousMap.evalCLM 𝕜 n).comp T := by rfl

@[simp, grind =] theorem seqAdjointC0_apply (T : E →L[𝕜] C₀(ℕ, 𝕜)) (n : ℕ) (x : E) :
    seqAdjointC0 T n x = T x n := by simp [seqAdjointC0]

/-- For `T : E →L[𝕜] C₀(ℕ, 𝕜)`, `seqAdjointC0 T` is weak-`*` `∞`-summable (weak-`*` null). -/
theorem isWeakStarPSummable_seqAdjointC0 (T : E →L[𝕜] C₀(ℕ, 𝕜)) :
    WeakDual.IsWeakStarPSummable 𝕜 ∞ (seqAdjointC0 T) := fun x ↦ by
  rw [lp.isSeqInLpOrC0_top_iff]
  simpa only [seqAdjointC0_apply, Nat.cofinite_eq_atTop, Filter.cocompact_eq_cofinite] using
    zero_at_infty (T x)
end SeqAdjoint

section CompactTypeOperators
variable {𝕜 E L : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]

/-- `T : E →L[𝕜] L` is a *compact operator* if some `0`-neighborhood `U` in `E` has relatively
compact image `T '' U` in `L`. -/
def IsCompactLCSOp (T : E →L[𝕜] L) : Prop := ∃ U ∈ 𝓝 (0 : E), IsCompact (closure (T '' U))

/-- `T : E →L[𝕜] L` is a *sequentially compact operator* if some `0`-neighborhood `U` in `E` has
relatively sequentially compact image `T '' U` in `L`. -/
def IsSeqCompactOp (T : E →L[𝕜] L) : Prop := ∃ U ∈ 𝓝 (0 : E), IsRelSeqCompact (T '' U)

/-- `T : E →L[𝕜] L` is a *precompact operator* if some `0`-neighborhood `U` in `E` has totally
bounded image `T '' U` in the additive-group uniformity of `L`. -/
def IsPrecompactOp [IsTopologicalAddGroup L] (T : E →L[𝕜] L) : Prop :=
  ∃ U ∈ 𝓝 (0 : E), @TotallyBounded L (IsTopologicalAddGroup.rightUniformSpace L) (T '' U)

/-- `T : E →L[𝕜] L` is a *sequentially precompact operator* if some `0`-neighborhood `U` in `E` has
sequentially precompact image `T '' U` in the additive-group uniformity of `L`. -/
def IsSeqPrecompactOp [IsTopologicalAddGroup L] (T : E →L[𝕜] L) : Prop :=
  ∃ U ∈ 𝓝 (0 : E), @IsSeqPrecompact L (IsTopologicalAddGroup.rightUniformSpace L) (T '' U)

/-- `T : E →L[𝕜] L` is a *weakly compact operator* if some `0`-neighborhood `U` in `E` has
relatively weakly compact image `T '' U` in `L`. -/
def IsWeaklyCompactLCSOp (T : E →L[𝕜] L) : Prop :=
  ∃ U ∈ 𝓝 (0 : E), IsCompact (closure (toWeakSpace 𝕜 L '' (T '' U)))

/-- `T : E →L[𝕜] L` is a *weakly sequentially compact operator* if some `0`-neighborhood `U` in `E`
has relatively weakly sequentially compact image `T '' U` in `L`. -/
def IsWeaklySeqCompactOp (T : E →L[𝕜] L) : Prop :=
  ∃ U ∈ 𝓝 (0 : E), IsRelSeqCompact (toWeakSpace 𝕜 L '' (T '' U))

/-- `T : E →L[𝕜] L` is a *weakly sequentially precompact operator* if some `0`-neighborhood `U` in
`E` has weakly sequentially precompact image `T '' U` in `L`. -/
def IsWeaklySeqPrecompactOp (T : E →L[𝕜] L) : Prop :=
  ∃ U ∈ 𝓝 (0 : E), WeakSpace.IsWeaklySeqPPrecompact 𝕜 ∞ (T '' U)

/-- `T : E →L[𝕜] L` is a *bounded operator* if some `0`-neighborhood `U` in `E` has von Neumann
bounded image `T '' U` in `L`. -/
def IsBoundedLCSOp (T : E →L[𝕜] L) : Prop := ∃ U ∈ 𝓝 (0 : E), IsVonNBounded 𝕜 (T '' U)

theorem isCompactLCSOp_iff {T : E →L[𝕜] L} :
    IsCompactLCSOp T ↔ ∃ U ∈ 𝓝 (0 : E), IsCompact (closure (T '' U)) := Iff.rfl
theorem isSeqCompactOp_iff {T : E →L[𝕜] L} :
    IsSeqCompactOp T ↔ ∃ U ∈ 𝓝 (0 : E), IsRelSeqCompact (T '' U) := Iff.rfl
theorem isWeaklyCompactLCSOp_iff {T : E →L[𝕜] L} : IsWeaklyCompactLCSOp T ↔
    ∃ U ∈ 𝓝 (0 : E), IsCompact (closure (toWeakSpace 𝕜 L '' (T '' U))) := Iff.rfl
theorem isWeaklySeqCompactOp_iff {T : E →L[𝕜] L} :
    IsWeaklySeqCompactOp T ↔ ∃ U ∈ 𝓝 (0 : E), IsRelSeqCompact (toWeakSpace 𝕜 L '' (T '' U)) :=
  Iff.rfl
theorem isWeaklySeqPrecompactOp_iff {T : E →L[𝕜] L} : IsWeaklySeqPrecompactOp T ↔
    ∃ U ∈ 𝓝 (0 : E), WeakSpace.IsWeaklySeqPPrecompact 𝕜 ∞ (T '' U) := Iff.rfl
theorem isBoundedLCSOp_iff {T : E →L[𝕜] L} :
    IsBoundedLCSOp T ↔ ∃ U ∈ 𝓝 (0 : E), IsVonNBounded 𝕜 (T '' U) := Iff.rfl
end CompactTypeOperators

/-- On a uniform additive group `L`, `IsPrecompactOp T` uses the ambient `TotallyBounded`. -/
theorem isPrecompactOp_iff_of_uniformSpace {𝕜 E L : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup L] [Module 𝕜 L] [UniformSpace L]
    [IsUniformAddGroup L] {T : E →L[𝕜] L} :
    IsPrecompactOp T ↔ ∃ U ∈ 𝓝 (0 : E), TotallyBounded (T '' U) := by
  rw [IsPrecompactOp, IsUniformAddGroup.rightUniformSpace_eq]

/-- On a uniform additive group `L`, `IsSeqPrecompactOp T` uses the ambient `IsSeqPrecompact`. -/
theorem isSeqPrecompactOp_iff_of_uniformSpace {𝕜 E L : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [AddCommGroup L] [Module 𝕜 L] [UniformSpace L]
    [IsUniformAddGroup L] {T : E →L[𝕜] L} :
    IsSeqPrecompactOp T ↔ ∃ U ∈ 𝓝 (0 : E), IsSeqPrecompact (T '' U) := by
  rw [IsSeqPrecompactOp, IsUniformAddGroup.rightUniformSpace_eq]
end BarrelledAndOperators

/-! ### 2. Polar Topologies, Feral Spaces, and Grothendieck Spaces -/

section PolarTopologiesAndSpaces
section PolarDefs
variable (𝕜 : Type*) [RCLike 𝕜] (p q : ℝ≥0∞) (E : Type*) [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- Polar topology `V*_{(p,q)}(E', E)` on `StrongDual 𝕜 E` of uniform convergence on
`(p, q)`-`(V*)` subsets of `E`. In Mathlib's `TopologicalSpace` lattice, `t₁ ≤ t₂` means `t₁` is
*finer* than `t₂`. -/
@[expose, instance_reducible] def pqVStarPolarTopology : TopologicalSpace (StrongDual 𝕜 E) :=
  UniformConvergenceCLM.instTopologicalSpace (RingHom.id 𝕜) 𝕜 {A : Set E | IsPQVStarSet 𝕜 p q A}

/-- Polar topology `EV*_{(p,q)}(E', E)` on `StrongDual 𝕜 E` of uniform convergence on
`(p, q)`-`(EV*)` subsets of `E`. -/
@[expose, instance_reducible] def pqEVStarPolarTopology : TopologicalSpace (StrongDual 𝕜 E) :=
  UniformConvergenceCLM.instTopologicalSpace (RingHom.id 𝕜) 𝕜 {A : Set E | IsPQEVStarSet 𝕜 p q A}

/-- Polar topology `L_{(p,q)}(E', E)` on `StrongDual 𝕜 E` of uniform convergence on
`(p, q)`-limited subsets of `E`. -/
@[expose, instance_reducible] def pqLimitedPolarTopology : TopologicalSpace (StrongDual 𝕜 E) :=
  UniformConvergenceCLM.instTopologicalSpace (RingHom.id 𝕜) 𝕜 {A : Set E | IsPQLimited 𝕜 p q A}

/-- Polar topology `EL_{(p,q)}(E', E)` on `StrongDual 𝕜 E` of uniform convergence on
`(p, q)`-`ℰ`-limited subsets of `E`. -/
@[expose, instance_reducible] def pqELimitedPolarTopology : TopologicalSpace (StrongDual 𝕜 E) :=
  UniformConvergenceCLM.instTopologicalSpace (RingHom.id 𝕜) 𝕜 {A : Set E | IsPQELimited 𝕜 p q A}

/-- Polar topology `CL_p(E', E)` on `StrongDual 𝕜 E` of uniform convergence on coarse `p`-limited
subsets of `E`. -/
@[expose, instance_reducible] def coarsePLimitedPolarTopology [Fact (1 ≤ p)] :
    TopologicalSpace (StrongDual 𝕜 E) :=
  UniformConvergenceCLM.instTopologicalSpace (RingHom.id 𝕜) 𝕜 {A : Set E | IsCoarsePLimited 𝕜 p A}

/-- Type synonym for `StrongDual 𝕜 E` endowed with the polar topology `V*_{(p,q)}(E', E)`. -/
abbrev PQVStarDual : Type _ :=
  UniformConvergenceCLM (RingHom.id 𝕜) (E := E) 𝕜 {A : Set E | IsPQVStarSet 𝕜 p q A}

/-- Type synonym for `StrongDual 𝕜 E` endowed with the polar topology `L_{(p,q)}(E', E)`. -/
abbrev PQLimitedDual : Type _ :=
  UniformConvergenceCLM (RingHom.id 𝕜) (E := E) 𝕜 {A : Set E | IsPQLimited 𝕜 p q A}

theorem pqVStarPolarTopology_def : pqVStarPolarTopology 𝕜 p q E =
    UniformConvergenceCLM.instTopologicalSpace (RingHom.id 𝕜) 𝕜
      {A : Set E | IsPQVStarSet 𝕜 p q A} := by rfl

theorem pqEVStarPolarTopology_def : pqEVStarPolarTopology 𝕜 p q E =
    UniformConvergenceCLM.instTopologicalSpace (RingHom.id 𝕜) 𝕜
      {A : Set E | IsPQEVStarSet 𝕜 p q A} := by rfl

theorem pqLimitedPolarTopology_def : pqLimitedPolarTopology 𝕜 p q E =
    UniformConvergenceCLM.instTopologicalSpace (RingHom.id 𝕜) 𝕜
      {A : Set E | IsPQLimited 𝕜 p q A} := by rfl

theorem pqELimitedPolarTopology_def : pqELimitedPolarTopology 𝕜 p q E =
    UniformConvergenceCLM.instTopologicalSpace (RingHom.id 𝕜) 𝕜
      {A : Set E | IsPQELimited 𝕜 p q A} := by rfl

theorem coarsePLimitedPolarTopology_def [Fact (1 ≤ p)] : coarsePLimitedPolarTopology 𝕜 p E =
    UniformConvergenceCLM.instTopologicalSpace (RingHom.id 𝕜) 𝕜
      {A : Set E | IsCoarsePLimited 𝕜 p A} := by rfl
end PolarDefs

/-- A topological vector space `E` is *feral* if every von Neumann bounded subset `B ⊆ E` spans a
finite-dimensional `𝕜`-submodule. -/
class IsFeralSpace (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    Prop where
  finiteDimensional_span_of_isVonNBounded :
    ∀ B : Set E, IsVonNBounded 𝕜 B → FiniteDimensional 𝕜 (Submodule.span 𝕜 B)

theorem isFeralSpace_def (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : IsFeralSpace 𝕜 E =
      (∀ B : Set E, IsVonNBounded 𝕜 B → FiniteDimensional 𝕜 (Submodule.span 𝕜 B)) :=
  propext ⟨(·.1), (⟨·⟩)⟩

theorem isFeralSpace_iff {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : IsFeralSpace 𝕜 E ↔
      ∀ B : Set E, IsVonNBounded 𝕜 B → FiniteDimensional 𝕜 (Submodule.span 𝕜 B) :=
  ⟨(·.1), (⟨·⟩)⟩

/-- Every finite-dimensional space is feral. -/
instance instIsFeralSpaceOfFiniteDimensional {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [FiniteDimensional 𝕜 E] : IsFeralSpace 𝕜 E where
  finiteDimensional_span_of_isVonNBounded _ _ := inferInstance

/-- A space `E` has the *Grothendieck property* if the canonical identity map
`WeakDual 𝕜 E → WeakSpace 𝕜 (StrongDual 𝕜 E)` (`E'_{w*} → (E'_β)_w`) is sequentially continuous. -/
class IsGrothendieckSpace (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop where
  seqContinuous_weakDual_to_weakSpace :
    SeqContinuous (fun φ : WeakDual 𝕜 E ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (WeakDual.toStrongDual φ))

theorem isGrothendieckSpace_def (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : IsGrothendieckSpace 𝕜 E = SeqContinuous
      (fun φ : WeakDual 𝕜 E ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (WeakDual.toStrongDual φ)) :=
  propext ⟨(·.1), (⟨·⟩)⟩

theorem isGrothendieckSpace_iff {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : IsGrothendieckSpace 𝕜 E ↔ SeqContinuous
      (fun φ : WeakDual 𝕜 E ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (WeakDual.toStrongDual φ)) :=
  ⟨(·.1), (⟨·⟩)⟩

/-- Characterization of `IsGrothendieckSpace 𝕜 E` via weak-`*` null sequences converging weakly in
`StrongDual 𝕜 E`. -/
theorem isGrothendieckSpace_iff_isWeaklyPSummable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] : IsGrothendieckSpace 𝕜 E ↔
      ∀ χ : ℕ → StrongDual 𝕜 E, WeakDual.IsWeakStarPSummable 𝕜 ∞ χ →
        WeakSpace.IsWeaklyPSummable 𝕜 ∞ χ := by
  rw [isGrothendieckSpace_iff]
  refine ⟨fun h χ hχ ↦ ?_, fun h u a hu ↦ ?_⟩
  · rw [WeakSpace.isWeaklyPSummable_top_iff]
    simpa [Function.comp_def, map_zero] using h (WeakDual.isWeakStarPSummable_top_iff.1 hχ)
  · have h0 : WeakDual.IsWeakStarPSummable 𝕜 ∞ (fun n ↦ WeakDual.toStrongDual (u n - a)) :=
      WeakDual.isWeakStarPSummable_top_iff.2 (tendsto_sub_nhds_zero_iff.2 hu)
    have hw := WeakSpace.isWeaklyPSummable_top_iff.1 (h _ h0)
    exact tendsto_sub_nhds_zero_iff.1 (by simpa [Function.comp_def, map_sub] using hw)
end PolarTopologiesAndSpaces

/-! ### 3. Preliminary Schur and `ℓ_p / c₀` Compactness Lemmas -/

section PreliminaryLemmas

/-- A space with Hausdorff weak topology has the Schur property if and only if `E` and
`WeakSpace 𝕜 E` share the same family of relatively sequentially compact subsets. -/
theorem hasSchurProperty_iff_isRelSeqCompact_eq {𝕜 E : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalAddGroup 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space (WeakSpace 𝕜 E)] :
    HasSchurProperty 𝕜 E ↔
      {A : Set E | IsRelSeqCompact A} = {A : Set E | IsRelSeqCompact (toWeakSpace 𝕜 E '' A)} := by
  rw [hasSchurProperty_iff_isRelSeqCompact, Set.ext_iff]; rfl

/-- In a Hausdorff locally convex space `E` over `𝕜 ∈ {ℝ, ℂ}`, `E` has the Schur property iff `E`
and `WeakSpace 𝕜 E` share the same relatively sequentially compact subsets. -/
theorem hasSchurProperty_iff_isRelSeqCompact_of_locallyConvex {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E] :
    HasSchurProperty 𝕜 E ↔
      ∀ A : Set E, IsRelSeqCompact A ↔ IsRelSeqCompact (toWeakSpace 𝕜 E '' A) := by
  have : SeparatingDual 𝕜 E := LocallyConvex.separatingDual_of_locallyConvex_t1
  exact hasSchurProperty_iff_isRelSeqCompact

/-- Every weakly sequentially precompact subset `A` of a topological vector space `E` with the
Schur property is sequentially precompact in `E`. -/
theorem isSeqPrecompact_of_isWeaklySeqPrecompact_of_hasSchurProperty {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [HasSchurProperty 𝕜 E] {A : Set E} (hA : WeakSpace.IsWeaklySeqPPrecompact 𝕜 ∞ A) :
    @IsSeqPrecompact E (IsTopologicalAddGroup.rightUniformSpace E) A := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact hA.isSeqPrecompact_of_hasSchurProperty

/-- If `E` has the Schur property and is sequentially complete, then its weak space
`WeakSpace 𝕜 E` is sequentially complete. -/
theorem isSeqComplete_weakSpace_of_hasSchurProperty {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (hseq : @IsSeqComplete E (IsTopologicalAddGroup.rightUniformSpace E)) [HasSchurProperty 𝕜 E] :
    @IsSeqComplete (WeakSpace 𝕜 E)
      (IsTopologicalAddGroup.rightUniformSpace (WeakSpace 𝕜 E)) := by
  let uE : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have huE : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let uW : UniformSpace (WeakSpace 𝕜 E) :=
    IsTopologicalAddGroup.rightUniformSpace (WeakSpace 𝕜 E)
  have huW : IsUniformAddGroup (WeakSpace 𝕜 E) := isUniformAddGroup_of_addCommGroup
  refine ⟨fun w hw ↦ ?_⟩
  let x : ℕ → E := fun n ↦ (toWeakSpace 𝕜 E).symm (w n)
  have hwc : WeakSpace.IsWeaklyCauchySeq 𝕜 x := by
    rw [WeakSpace.isWeaklyCauchySeq_iff_tendsto_toWeakSpace]
    intro k j hk hj
    have hlim : Tendsto (fun p : ℕ × ℕ ↦ w p.1 - w p.2) (atTop ×ˢ atTop) (𝓝 0) :=
      ((IsUniformAddGroup.cauchy_map_iff_tendsto atTop w).1 hw).2
    simpa [x, Function.comp_def, map_sub] using hlim.comp (hk.tendsto_atTop.prodMk hj.tendsto_atTop)
  obtain ⟨a, ha⟩ := @HasSchurProperty.tendsto_toWeakSpace_of_isWeaklyCauchySeq 𝕜 E _ _ _ uE huE
    hseq _ x hwc
  exact ⟨toWeakSpace 𝕜 E a, by simpa [x, Function.comp_def] using ha⟩

/-- A sequentially complete uniform topological vector space over `𝕜 ∈ {ℝ, ℂ}` with the Schur
property is weakly sequentially `∞`-complete. -/
theorem isWeaklySeqPComplete_top_of_hasSchurProperty {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [IsSeqComplete E] [HasSchurProperty 𝕜 E] :
    WeakSpace.IsWeaklySeqPComplete 𝕜 ∞ E where
  isWeaklyPConvergent_of_isWeaklyPCauchySeq _ hx :=
    let ⟨a, ha⟩ := HasSchurProperty.tendsto_toWeakSpace_of_isWeaklyCauchySeq
      (WeakSpace.isWeaklyPCauchySeq_top_iff.1 hx)
    ⟨a, WeakSpace.isWeaklyPConvergent_top_iff.2 ha⟩

/-- A bounded subset `A` of `ℓ_p(ℕ, 𝕜)` (`1 ≤ p < ∞`) is relatively compact if and only if
`lim_{m → ∞} sup_{x ∈ A} ∑_{n ≥ 0} ‖x (n + m)‖^p = 0` (covering both `A.Nonempty` and `A = ∅`). -/
theorem isRelCompact_lp_iff {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {A : Set (lp (fun _ : ℕ ↦ 𝕜) p)} (hAbdd : IsBounded A) :
    IsCompact (closure A) ↔
      Tendsto (fun m : ℕ ↦
        sSup ((fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ ∑' n : ℕ, ‖x (n + m)‖ ^ p.toReal) '' A))
        atTop (𝓝 0) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [Real.sSup_empty]
  · exact lp.isCompact_closure_iff_tendsto_tail hp hAne hAbdd

/-- A bounded subset `A` of `C₀(ℕ, 𝕜)` is relatively compact if and only if
`lim_{n → ∞} sup_{x ∈ A} ‖x n‖ = 0` (covering both `A.Nonempty` and `A = ∅`). -/
theorem isRelCompact_c0_iff {𝕜 : Type*} [RCLike 𝕜] {A : Set C₀(ℕ, 𝕜)} (hAbdd : IsBounded A) :
    IsCompact (closure A) ↔
      Tendsto (fun n : ℕ ↦ sSup ((fun x : C₀(ℕ, 𝕜) ↦ ‖x n‖) '' A)) atTop (𝓝 0) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [Real.sSup_empty]
  · exact ZeroAtInftyContinuousMap.isCompact_closure_iff_tendsto_coord hAne hAbdd

end PreliminaryLemmas

end Papers.arxiv_2403_02016
