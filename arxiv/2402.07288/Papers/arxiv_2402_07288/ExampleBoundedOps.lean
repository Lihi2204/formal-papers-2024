module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "On large submodules in
   Hilbert C⁎-modules", arXiv:2402.07288, https://arxiv.org/abs/2402.07288, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128781. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HilbertCStarModule.Basic
public import PaperLib.Analysis.HilbertCStarModule.L2
public import PaperLib.Analysis.KasparovAssembly.Adjointable.Compact
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2402_07288.Defs
public import Papers.arxiv_2402_07288.InnerProductExtension
public import TauCeti.Analysis.CStarAlgebra.Module.Self

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.MeanInequalities

/-!
# Example 1: Bounded Operator Algebras Containing the Compact Operators

This module formalizes Section 8, Example 1 of V. Manuilov, "On large submodules in Hilbert
$C^*$-modules", using only standard Lean axioms.

Let `H` be a complex Hilbert space and `A` a (possibly non-unital) $C^*$-algebra faithfully
represented in `𝔹(H) = CStarModule.AdjointableEnd ℂ H` via an injective `*`-algebra homomorphism
`ι : A →⋆ₙₐ[ℂ] 𝔹(H)` whose range contains the compact operators `𝕂(H)` (equivalently, a closed
`*`-subalgebra `𝕂(H) ⊆ A ⊆ 𝔹(H)`). We prove:

1. `𝕂(H)` forms a closed essential right ideal in `A` (both for a concrete closed
   `NonUnitalStarSubalgebra ℂ (AdjointableEnd ℂ H)` via `compactInSubalgebra`, and for any
   faithful representation `ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H` via `compactInRep`).
2. For the standard Hilbert $C^*$-module `M = l₂(A) = CStarModule.L2 ℕ Aᵐᵒᵖ A`, every bounded
   anti-$A$-linear functional belongs to `M₁`, i.e., `M1 A M = Set.univ` (`example1_M1_eq_univ`).
3. When `A = 𝔹(H)`, the series `∑ᵢ gᵢ* fᵢ` converges weakly to a bounded operator in `𝔹(H)` for
   any `f, g ∈ M'`, yielding `M0 𝔹(H) M = Set.univ` and `Mtilde 𝔹(H) M = Set.univ`.
4. For the separable Hilbert space `H = l₂(ℕ)`, `Mtilde 𝔹(H) M` strictly extends `M`: the sequence
   of rank-one projections onto the standard orthonormal basis defines a functional in `Mtilde`
   outside `Set.range DualModule.embed`.
-/

public section

open MulOpposite Filter Topology CStarModule
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2402_07288

section CompactEssential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The compact operators inside a closed `*`-subalgebra `A ⊆ 𝔹(H)`, viewed as a right ideal of
`A`. -/
def compactInSubalgebra (A : NonUnitalStarSubalgebra ℂ (AdjointableEnd ℂ H))
    [IsClosed (A : Set (AdjointableEnd ℂ H))] : RightIdeal A where
  toSubmodule :=
    { carrier := {T : A | T.1 ∈ AdjointableEnd.compactIdeal ℂ H}
      add_mem' := fun hx hy ↦ TwoSidedIdeal.add_mem _ hx hy
      zero_mem' := TwoSidedIdeal.zero_mem _
      smul_mem' := fun c _ hx ↦
        AdjointableEnd.mem_compactSubalgebra_iff.mp
          (SMulMemClass.smul_mem c (AdjointableEnd.mem_compactSubalgebra_iff.mpr hx)) }
  mul_mem_right' := fun {x} hx a ↦ (AdjointableEnd.compactIdeal ℂ H).mul_mem_right x.1 a.1 hx

@[simp]
lemma mem_compactInSubalgebra {A : NonUnitalStarSubalgebra ℂ (AdjointableEnd ℂ H)}
    [IsClosed (A : Set (AdjointableEnd ℂ H))] {T : A} :
    T ∈ compactInSubalgebra A ↔ T.1 ∈ AdjointableEnd.compactIdeal ℂ H := by rfl

/-- The right ideal of compact operators in `A` is closed. -/
theorem isClosed_compactInSubalgebra (A : NonUnitalStarSubalgebra ℂ (AdjointableEnd ℂ H))
    [IsClosed (A : Set (AdjointableEnd ℂ H))] :
    IsClosed ((compactInSubalgebra A : RightIdeal A) : Set A) :=
  (AdjointableEnd.isClosed_compactIdeal ℂ H).preimage continuous_subtype_val

/-- The ideal of compact operators is an essential right ideal in any closed `*`-subalgebra
`A ⊆ 𝔹(H)` containing `𝕂(H)`. -/
theorem isEssential_compactInSubalgebra (A : NonUnitalStarSubalgebra ℂ (AdjointableEnd ℂ H))
    [IsClosed (A : Set (AdjointableEnd ℂ H))]
    (hK : ∀ T ∈ AdjointableEnd.compactIdeal ℂ H, T ∈ A) :
    IsEssentialRightIdeal (compactInSubalgebra A) := by
  rw [isEssentialRightIdeal_iff_prime, isEssentialRightIdeal'_def]
  intro T hT
  have hT1 : T.1 ≠ 0 := fun h ↦ hT (Subtype.ext h)
  have hex : ∃ v : H, T.1 v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hT1 (AdjointableMap.ext fun v ↦ by simp [hall v])
  obtain ⟨v, hv⟩ := hex
  have hv0 : v ≠ 0 := fun h ↦ hv (by simp [h])
  let P : A := ⟨AdjointableMap.rankOne ℂ v v, hK _ (AdjointableEnd.rankOne_mem_compactIdeal v v)⟩
  refine ⟨P, ?_, ?_⟩
  · rw [mem_compactInSubalgebra]
    change T.1 * AdjointableMap.rankOne ℂ v v ∈ AdjointableEnd.compactIdeal ℂ H
    rw [AdjointableMap.mul_rankOne]
    exact AdjointableEnd.rankOne_mem_compactIdeal (T.1 v) v
  · intro hTP
    have hval : (T * P).1 v = 0 := by rw [hTP]; rfl
    change (T.1 * AdjointableMap.rankOne ℂ v v) v = 0 at hval
    rw [AdjointableMap.mul_rankOne, AdjointableMap.rankOne_apply] at hval
    exact smul_ne_zero (inner_self_ne_zero.mpr hv0) hv hval

/-- The preimage of the compact operators `𝕂(H)` under a `*`-representation
`ι : A →⋆ₙₐ[ℂ] 𝔹(H)`, viewed as a right ideal of `A`. -/
def compactInRep {A : Type*} [NonUnitalCStarAlgebra A]
    (ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H) : RightIdeal A where
  toSubmodule :=
    { carrier := {a : A | ι a ∈ AdjointableEnd.compactIdeal ℂ H}
      add_mem' := fun {x y} hx hy ↦ by
        change ι (x + y) ∈ AdjointableEnd.compactIdeal ℂ H
        rw [map_add]
        exact TwoSidedIdeal.add_mem _ hx hy
      zero_mem' := by
        change ι 0 ∈ AdjointableEnd.compactIdeal ℂ H
        rw [map_zero]
        exact TwoSidedIdeal.zero_mem _
      smul_mem' := fun c {x} hx ↦ by
        change ι (c • x) ∈ AdjointableEnd.compactIdeal ℂ H
        rw [map_smul]
        exact AdjointableEnd.mem_compactSubalgebra_iff.mp
          (SMulMemClass.smul_mem c (AdjointableEnd.mem_compactSubalgebra_iff.mpr hx)) }
  mul_mem_right' := fun {x} hx a ↦ by
    change ι (x * a) ∈ AdjointableEnd.compactIdeal ℂ H
    rw [map_mul]
    exact (AdjointableEnd.compactIdeal ℂ H).mul_mem_right (ι x) (ι a) hx

omit [CompleteSpace H] in
@[simp]
lemma mem_compactInRep {A : Type*} [NonUnitalCStarAlgebra A]
    (ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H) {a : A} :
    a ∈ compactInRep ι ↔ ι a ∈ AdjointableEnd.compactIdeal ℂ H := by rfl

private lemma isometry_of_injective_rep {A : Type*} [NonUnitalCStarAlgebra A]
    (ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H) (hι : Function.Injective ι) : Isometry ι := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact NonUnitalStarAlgHom.norm_map ι hι (a - b)

/-- The compact right ideal `compactInRep ι` is closed for any injective `*`-representation
`ι : A →⋆ₙₐ[ℂ] 𝔹(H)`. -/
theorem isClosed_compactInRep {A : Type*} [NonUnitalCStarAlgebra A]
    (ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H) (hι : Function.Injective ι) :
    IsClosed ((compactInRep ι : RightIdeal A) : Set A) :=
  (AdjointableEnd.isClosed_compactIdeal ℂ H).preimage (isometry_of_injective_rep ι hι).continuous

omit [CompleteSpace H] in
/-- The compact right ideal `compactInRep ι` is essential whenever `ι : A →⋆ₙₐ[ℂ] 𝔹(H)` is
injective and its range contains `𝕂(H)`. -/
theorem isEssential_compactInRep {A : Type*} [NonUnitalCStarAlgebra A]
    (ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H) (hι : Function.Injective ι)
    (hK : ∀ T ∈ AdjointableEnd.compactIdeal ℂ H, T ∈ Set.range ι) :
    IsEssentialRightIdeal (compactInRep ι) := by
  rw [isEssentialRightIdeal_iff_prime, isEssentialRightIdeal'_def]
  intro a ha
  have hιa : ι a ≠ 0 := fun h ↦ ha (hι (h.trans (map_zero ι).symm))
  have hex : ∃ v : H, ι a v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hιa (AdjointableMap.ext fun v ↦ by simp [hall v])
  obtain ⟨v, hv⟩ := hex
  have hv0 : v ≠ 0 := fun h ↦ hv (by simp [h])
  obtain ⟨p, hp⟩ := hK (AdjointableMap.rankOne ℂ v v) (AdjointableEnd.rankOne_mem_compactIdeal v v)
  refine ⟨p, ?_, ?_⟩
  · rw [mem_compactInRep, map_mul, hp, AdjointableMap.mul_rankOne]
    exact AdjointableEnd.rankOne_mem_compactIdeal (ι a v) v
  · intro hap
    have hval : ι (a * p) v = 0 := by rw [hap, map_zero]; rfl
    rw [map_mul, hp, AdjointableMap.mul_rankOne, AdjointableMap.rankOne_apply] at hval
    exact smul_ne_zero (inner_self_ne_zero.mpr hv0) hv hval

end CompactEssential

section L2GeneralHelpers

private lemma op_smul_L2_single {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (i : ℕ) (a b : A) :
    op b • CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i a =
      CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i (a * b) := by
  ext j
  rw [CStarModule.L2.smul_op_apply]
  by_cases hji : j = i
  · subst hji
    simp [CStarModule.L2.single_apply_self]
  · simp [CStarModule.L2.single_apply_of_ne hji]

private lemma cstarInner_L2_single_left {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (i : ℕ) (a : A) (m : CStarModule.L2 ℕ Aᵐᵒᵖ A) :
    cstarInner A (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i a) m = star a * m i := by
  rw [cstarInner_def (A := A) (N := CStarModule.L2 ℕ Aᵐᵒᵖ A),
    CStarModule.L2.inner_single_left, CStarModule.unop_inner_mulOpposite]

private lemma cstarInner_L2_sum_left {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (s : Finset ℕ) (g : ℕ → CStarModule.L2 ℕ Aᵐᵒᵖ A)
    (w : CStarModule.L2 ℕ Aᵐᵒᵖ A) :
    cstarInner A (∑ i ∈ s, g i) w = ∑ i ∈ s, cstarInner A (g i) w := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact cstarInner_zero_left (A := A) (N := CStarModule.L2 ℕ Aᵐᵒᵖ A) w
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons,
      cstarInner_add_left (A := A) (N := CStarModule.L2 ℕ Aᵐᵒᵖ A), ih]

private lemma cstarInner_L2_sum_right {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (s : Finset ℕ) (g : ℕ → CStarModule.L2 ℕ Aᵐᵒᵖ A)
    (w : CStarModule.L2 ℕ Aᵐᵒᵖ A) :
    cstarInner A w (∑ i ∈ s, g i) = ∑ i ∈ s, cstarInner A w (g i) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact cstarInner_zero_right (A := A) (N := CStarModule.L2 ℕ Aᵐᵒᵖ A) w
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons,
      cstarInner_add_right (A := A) (N := CStarModule.L2 ℕ Aᵐᵒᵖ A), ih]

private lemma dualModule_eq_of_single {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {g₁ g₂ : DualModule A (CStarModule.L2 ℕ Aᵐᵒᵖ A)}
    (h : ∀ (i : ℕ) (a : A),
      g₁ (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i a) =
        g₂ (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i a)) :
    g₁ = g₂ := by
  ext x
  have hx := CStarModule.L2.hasSum_single (I := ℕ) (A := Aᵐᵒᵖ) x
  have h1 : HasSum (fun i ↦ g₁ (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i (x i))) (g₁ x) :=
    hx.map g₁.toContinuousLinearMap.toAddMonoidHom g₁.continuous
  have h2 : HasSum (fun i ↦ g₂ (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i (x i))) (g₂ x) :=
    hx.map g₂.toContinuousLinearMap.toAddMonoidHom g₂.continuous
  have hfun : (fun i ↦ g₁ (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i (x i))) =
      (fun i ↦ g₂ (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i (x i))) := by
    funext i; exact h i (x i)
  rw [hfun] at h1
  exact h1.unique h2

private lemma dualModule_continuous_op_smul_right {A N : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup N] [NormedSpace ℂ N]
    [SMul Aᵐᵒᵖ N] [CStarModule Aᵐᵒᵖ N] (f : DualModule A N) :
    Continuous (fun a : A ↦ op a • f) := by
  refine continuous_iff_continuousAt.mpr fun a ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (‖f‖ + 1), div_pos hε (by positivity), fun b hb ↦ ?_⟩
  rw [dist_eq_norm] at hb ⊢
  have hsub : op b • f - op a • f = op (b - a) • f := by
    ext x
    simp only [DualModule.sub_apply, DualModule.op_smul_apply, mul_sub]
  rw [hsub]
  calc ‖op (b - a) • f‖ ≤ ‖f‖ * ‖b - a‖ := DualModule.norm_op_smul_le (b - a) f
    _ ≤ (‖f‖ + 1) * ‖b - a‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (‖f‖ + 1) * (ε / (‖f‖ + 1)) := mul_lt_mul_of_pos_left hb (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma isClosed_range_embed {A N : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup N] [NormedSpace ℂ N] [SMul Aᵐᵒᵖ N]
    [CStarModule Aᵐᵒᵖ N] [CompleteSpace N] :
    IsClosed (Set.range (DualModule.embed (A := A) (N := N))) :=
  (completeSpace_iff_isComplete_range
    DualModule.isometry_embed.isUniformInducing).mp inferInstance |>.isClosed

private lemma single_add {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (i : ℕ) (a b : A) :
    CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i (a + b) =
      CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i a +
        CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i b := by
  ext j
  rw [CStarModule.L2.add_apply]
  by_cases hji : j = i
  · subst hji; simp [CStarModule.L2.single_apply_self]
  · simp [CStarModule.L2.single_apply_of_ne hji]

private lemma single_smul {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (i : ℕ) (c : ℂ) (a : A) :
    CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i (c • a) =
      c • CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i a := by
  ext j
  rw [CStarModule.L2.smul_complex_apply]
  by_cases hji : j = i
  · subst hji; simp [CStarModule.L2.single_apply_self]
  · simp [CStarModule.L2.single_apply_of_ne hji]

private lemma finset_sum_adjointableEnd_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s : Finset ℕ) (T : ℕ → AdjointableEnd ℂ H) (z : H) :
    (∑ i ∈ s, T i) z = ∑ i ∈ s, T i z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    change T a z + (∑ i ∈ t, T i) z = T a z + ∑ i ∈ t, T i z
    rw [ih]

end L2GeneralHelpers

section Example1SubalgebraM1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma star_adjointableEnd_apply (T : AdjointableEnd ℂ H) (z : H) :
    (star T) z = T.adjoint z := by rfl

omit [CompleteSpace H] in
private lemma inner_eq_inner_star_rankOne_mul {e : H} (he : ‖e‖ = 1)
    (T : AdjointableEnd ℂ H) (y z : H) :
    ⟪y, T z⟫_ℂ = ⟪e, (star (AdjointableMap.rankOne ℂ y e) * T) z⟫_ℂ := by
  have hee : ⟪e, e⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he]; simp
  rw [AdjointableMap.star_rankOne]
  change ⟪y, T z⟫_ℂ = ⟪e, AdjointableMap.rankOne ℂ e y (T z)⟫_ℂ
  rw [AdjointableMap.rankOne_apply, inner_smul_right, hee, mul_one]

private noncomputable def rankOneInRep {A : Type*} [NonUnitalCStarAlgebra A]
    (ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H)
    (hK : ∀ T ∈ AdjointableEnd.compactIdeal ℂ H, T ∈ Set.range ι) (u v : H) : A :=
  Classical.choose (hK _ (AdjointableEnd.rankOne_mem_compactIdeal u v))

omit [CompleteSpace H] in
private lemma map_rankOneInRep {A : Type*} [NonUnitalCStarAlgebra A]
    (ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H)
    (hK : ∀ T ∈ AdjointableEnd.compactIdeal ℂ H, T ∈ Set.range ι) (u v : H) :
    ι (rankOneInRep ι hK u v) = AdjointableMap.rankOne ℂ u v :=
  Classical.choose_spec (hK _ (AdjointableEnd.rankOne_mem_compactIdeal u v))

omit [CompleteSpace H] in
private lemma rankOneInRep_add_left {A : Type*} [NonUnitalCStarAlgebra A]
    (ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H) (hι : Function.Injective ι)
    (hK : ∀ T ∈ AdjointableEnd.compactIdeal ℂ H, T ∈ Set.range ι) (u₁ u₂ v : H) :
    rankOneInRep ι hK (u₁ + u₂) v = rankOneInRep ι hK u₁ v + rankOneInRep ι hK u₂ v := by
  apply hι
  rw [map_add, map_rankOneInRep, map_rankOneInRep, map_rankOneInRep,
    AdjointableMap.rankOne_add_left]

omit [CompleteSpace H] in
private lemma rankOneInRep_smul_left {A : Type*} [NonUnitalCStarAlgebra A]
    (ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H) (hι : Function.Injective ι)
    (hK : ∀ T ∈ AdjointableEnd.compactIdeal ℂ H, T ∈ Set.range ι) (c : ℂ) (u v : H) :
    rankOneInRep ι hK (c • u) v = c • rankOneInRep ι hK u v := by
  apply hι
  rw [map_smul, map_rankOneInRep, map_rankOneInRep, AdjointableMap.rankOne_smul_left]

omit [CompleteSpace H] in
private lemma mul_rankOneInRep {A : Type*} [NonUnitalCStarAlgebra A]
    (ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H) (hι : Function.Injective ι)
    (hK : ∀ T ∈ AdjointableEnd.compactIdeal ℂ H, T ∈ Set.range ι) (a : A) (u v : H) :
    a * rankOneInRep ι hK u v = rankOneInRep ι hK (ι a u) v := by
  apply hι
  rw [map_mul, map_rankOneInRep, map_rankOneInRep, AdjointableMap.mul_rankOne]

/-- Given `f ∈ l₂(A)'` and a unit vector `e ∈ H`, extract the bounded operator `f_i ∈ 𝔹(H)` for
each `i : ℕ` via Riesz representation, characterized by
`⟪y, f_i z⟫ = ⟪e, ι(f(single i (θ_{y, e}))) z⟫`. -/
private noncomputable def coordOpOfDual {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H) (hι : Function.Injective ι)
    (hK : ∀ T ∈ AdjointableEnd.compactIdeal ℂ H, T ∈ Set.range ι)
    {e : H} (he : ‖e‖ = 1)
    (f : DualModule A (CStarModule.L2 ℕ Aᵐᵒᵖ A)) (i : ℕ) : AdjointableEnd ℂ H :=
  let ψ : H → StrongDual ℂ H := fun z ↦
    LinearMap.mkContinuous
      { toFun := fun y ↦ ⟪ι (f (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i
            (rankOneInRep ι hK y e))) z, e⟫_ℂ
        map_add' := fun y₁ y₂ ↦ by
          rw [rankOneInRep_add_left ι hι hK, single_add, f.map_add, map_add]
          change ⟪ι _ z + ι _ z, e⟫_ℂ = _
          rw [_root_.inner_add_left]
        map_smul' := fun c y ↦ by
          rw [rankOneInRep_smul_left ι hι hK, single_smul, f.map_smul_complex, map_smul]
          change ⟪star c • ι _ z, e⟫_ℂ = _
          simp [mul_comm] }
      (‖f‖ * ‖z‖)
      (fun y ↦ by
        calc ‖⟪ι (f (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i
                (rankOneInRep ι hK y e))) z, e⟫_ℂ‖
            ≤ ‖ι (f (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i
                (rankOneInRep ι hK y e))) z‖ * ‖e‖ := norm_inner_le_norm _ _
          _ = ‖ι (f (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i
                (rankOneInRep ι hK y e))) z‖ := by rw [he, mul_one]
          _ ≤ ‖ι (f (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i
                (rankOneInRep ι hK y e)))‖ * ‖z‖ :=
              ContinuousLinearMap.le_opNorm _ z
          _ = ‖f (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i
                (rankOneInRep ι hK y e))‖ * ‖z‖ := by
              rw [NonUnitalStarAlgHom.norm_map ι hι]
          _ ≤ (‖f‖ * ‖CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i
                (rankOneInRep ι hK y e)‖) * ‖z‖ := by
              gcongr; exact f.norm_apply_le _
          _ = (‖f‖ * ‖rankOneInRep ι hK y e‖) * ‖z‖ := by
              rw [CStarModule.L2.norm_single]
          _ = (‖f‖ * ‖AdjointableMap.rankOne ℂ y e‖) * ‖z‖ := by
              rw [← NonUnitalStarAlgHom.norm_map ι hι, map_rankOneInRep]
          _ ≤ (‖f‖ * (‖y‖ * ‖e‖)) * ‖z‖ := by
              gcongr; exact AdjointableMap.norm_rankOne_le y e
          _ = ‖f‖ * ‖z‖ * ‖y‖ := by rw [he, mul_one]; ring)
  let T : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ (InnerProductSpace.toDual ℂ H).symm (ψ z)
        map_add' := fun z₁ z₂ ↦ by
          apply _root_.ext_inner_left ℂ
          intro y
          have hpair : ∀ w : H,
              ⟪y, (InnerProductSpace.toDual ℂ H).symm (ψ w)⟫_ℂ =
                ⟪e, ι (f (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i
                  (rankOneInRep ι hK y e))) w⟫_ℂ := fun w ↦ by
            rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
            exact inner_conj_symm _ _
          rw [_root_.inner_add_right, hpair, hpair, hpair, map_add, _root_.inner_add_right]
        map_smul' := fun c z ↦ by
          apply _root_.ext_inner_left ℂ
          intro y
          have hpair : ∀ w : H,
              ⟪y, (InnerProductSpace.toDual ℂ H).symm (ψ w)⟫_ℂ =
                ⟪e, ι (f (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i
                  (rankOneInRep ι hK y e))) w⟫_ℂ := fun w ↦ by
            rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
            exact inner_conj_symm _ _
          rw [inner_smul_right, hpair, hpair, map_smul, inner_smul_right, RingHom.id_apply] }
      ‖f‖
      (fun z ↦ by
        change ‖(InnerProductSpace.toDual ℂ H).symm (ψ z)‖ ≤ ‖f‖ * ‖z‖
        rw [LinearIsometryEquiv.norm_map]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg f) (norm_nonneg z)) _)
  AdjointableEnd.complexToCLMStarAlgEquiv.symm T

private lemma inner_coordOpOfDual {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H) (hι : Function.Injective ι)
    (hK : ∀ T ∈ AdjointableEnd.compactIdeal ℂ H, T ∈ Set.range ι)
    {e : H} (he : ‖e‖ = 1)
    (f : DualModule A (CStarModule.L2 ℕ Aᵐᵒᵖ A)) (i : ℕ) (y z : H) :
    ⟪y, coordOpOfDual ι hι hK he f i z⟫_ℂ =
      ⟪e, ι (f (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i
        (rankOneInRep ι hK y e))) z⟫_ℂ := by
  change ⟪y, ((InnerProductSpace.toDual ℂ H).symm _)⟫_ℂ = _
  rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
  exact inner_conj_symm _ _

private lemma dual_single_eq_star_mul_coordOp {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H)
    (hι : Function.Injective ι)
    (hK : ∀ T ∈ AdjointableEnd.compactIdeal ℂ H, T ∈ Set.range ι)
    {e : H} (he : ‖e‖ = 1)
    (f : DualModule A (CStarModule.L2 ℕ Aᵐᵒᵖ A)) (i : ℕ) (a : A) :
    ι (f (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i a)) =
      star (ι a) * coordOpOfDual ι hι hK he f i := by
  apply AdjointableMap.ext
  intro z
  apply _root_.ext_inner_left ℂ
  intro y
  calc ⟪y, ι (f (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i a)) z⟫_ℂ
      = ⟪e, (star (AdjointableMap.rankOne ℂ y e) *
          ι (f (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i a))) z⟫_ℂ :=
        inner_eq_inner_star_rankOne_mul he _ y z
    _ = ⟪e, ι (f (op (rankOneInRep ι hK y e) •
          CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i a)) z⟫_ℂ := by
        rw [f.map_op_smul, map_mul, map_star, map_rankOneInRep]
    _ = ⟪e, ι (f (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i
          (rankOneInRep ι hK (ι a y) e))) z⟫_ℂ := by
        rw [op_smul_L2_single, mul_rankOneInRep ι hι hK]
    _ = ⟪ι a y, coordOpOfDual ι hι hK he f i z⟫_ℂ :=
        (inner_coordOpOfDual ι hι hK he f i (ι a y) z).symm
    _ = ⟪y, (ι a).adjoint (coordOpOfDual ι hι hK he f i z)⟫_ℂ :=
        AdjointableMap.inner_map_left (ι a) y _
    _ = ⟪y, (star (ι a) * coordOpOfDual ι hι hK he f i) z⟫_ℂ := rfl

private lemma sum_norm_sq_coordOpOfDual_le {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H)
    (hι : Function.Injective ι)
    (hK : ∀ T ∈ AdjointableEnd.compactIdeal ℂ H, T ∈ Set.range ι)
    {e : H} (he : ‖e‖ = 1)
    (f : DualModule A (CStarModule.L2 ℕ Aᵐᵒᵖ A)) (s : Finset ℕ) (z : H) :
    ∑ i ∈ s, ‖coordOpOfDual ι hι hK he f i z‖ ^ 2 ≤ ‖f‖ ^ 2 * ‖z‖ ^ 2 := by
  let S : ℝ := ∑ i ∈ s, ‖coordOpOfDual ι hι hK he f i z‖ ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let x : CStarModule.L2 ℕ Aᵐᵒᵖ A :=
    ∑ i ∈ s, CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i
      (rankOneInRep ι hK (coordOpOfDual ι hι hK he f i z) e)
  have hx_inner : ι (cstarInner A x x) = ((S : ℂ) • AdjointableMap.rankOne ℂ e e) := by
    have hsum_inner : cstarInner A x x =
        ∑ i ∈ s, star (rankOneInRep ι hK (coordOpOfDual ι hι hK he f i z) e) *
          rankOneInRep ι hK (coordOpOfDual ι hι hK he f i z) e := by
      dsimp only [x]
      rw [cstarInner_L2_sum_left]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [cstarInner_L2_sum_right]
      have hterm : ∀ j ∈ s,
          cstarInner A
            (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i
              (rankOneInRep ι hK (coordOpOfDual ι hι hK he f i z) e))
            (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) j
              (rankOneInRep ι hK (coordOpOfDual ι hι hK he f j z) e)) =
          if j = i then
            star (rankOneInRep ι hK (coordOpOfDual ι hι hK he f i z) e) *
              rankOneInRep ι hK (coordOpOfDual ι hι hK he f i z) e
          else 0 := fun j _ ↦ by
        rw [cstarInner_L2_single_left]
        by_cases hji : j = i
        · subst hji; simp [CStarModule.L2.single_apply_self]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h)),
            CStarModule.L2.single_apply_of_ne (Ne.symm hji), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i,
        ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    rw [hsum_inner, map_sum]
    have hcoe : ∀ i ∈ s,
        ι (star (rankOneInRep ι hK (coordOpOfDual ι hι hK he f i z) e) *
          rankOneInRep ι hK (coordOpOfDual ι hι hK he f i z) e) =
        ((‖coordOpOfDual ι hι hK he f i z‖ ^ 2 : ℝ) : ℂ) • AdjointableMap.rankOne ℂ e e :=
      fun i _ ↦ by
        rw [map_mul, map_star, map_rankOneInRep, AdjointableMap.star_rankOne]
        change (AdjointableMap.rankOne ℂ e (coordOpOfDual ι hι hK he f i z)).comp
          (AdjointableMap.rankOne ℂ (coordOpOfDual ι hι hK he f i z) e) = _
        rw [AdjointableMap.rankOne_comp_rankOne, AdjointableMap.rankOne_smul_left,
          inner_self_eq_norm_sq_to_K]
        push_cast; rfl
    rw [Finset.sum_congr rfl hcoe, ← Finset.sum_smul]
    simp [S]
  have hx_norm_sq : ‖x‖ ^ 2 ≤ S := by
    rw [norm_sq_eq_norm_cstarInner (A := A) x, ← NonUnitalStarAlgHom.norm_map ι hι, hx_inner,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hS_nonneg]
    calc S * ‖AdjointableMap.rankOne ℂ e e‖ ≤ S * (‖e‖ * ‖e‖) := by
          gcongr; exact AdjointableMap.norm_rankOne_le e e
      _ = S := by rw [he]; ring
  have hfx_inner : ⟪e, ι (f x) z⟫_ℂ = (S : ℂ) := by
    have hfx : f x = ∑ i ∈ s,
        f (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i
          (rankOneInRep ι hK (coordOpOfDual ι hι hK he f i z) e)) :=
      map_sum f.toContinuousLinearMap.toAddMonoidHom _ s
    rw [hfx, map_sum, finset_sum_adjointableEnd_apply, inner_sum]
    have hterm : ∀ i ∈ s,
        ⟪e, ι (f (CStarModule.L2.single (I := ℕ) (A := Aᵐᵒᵖ) i
          (rankOneInRep ι hK (coordOpOfDual ι hι hK he f i z) e))) z⟫_ℂ =
        ((‖coordOpOfDual ι hι hK he f i z‖ ^ 2 : ℝ) : ℂ) := fun i _ ↦ by
      rw [← inner_coordOpOfDual ι hι hK he f i, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [Finset.sum_congr rfl hterm]
    simp [S]
  have hS_le : S ≤ ‖f‖ * ‖x‖ * ‖z‖ := by
    calc S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS_nonneg]
      _ = ‖⟪e, ι (f x) z⟫_ℂ‖ := by rw [hfx_inner]
      _ ≤ ‖e‖ * ‖ι (f x) z‖ := norm_inner_le_norm _ _
      _ = ‖ι (f x) z‖ := by rw [he, one_mul]
      _ ≤ ‖ι (f x)‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
      _ = ‖f x‖ * ‖z‖ := by rw [NonUnitalStarAlgHom.norm_map ι hι]
      _ ≤ (‖f‖ * ‖x‖) * ‖z‖ := by gcongr; exact f.norm_apply_le x
  have hS_sq : S ^ 2 ≤ ‖f‖ ^ 2 * ‖z‖ ^ 2 * S := by
    calc S ^ 2 ≤ (‖f‖ * ‖x‖ * ‖z‖) ^ 2 := by nlinarith
      _ = ‖f‖ ^ 2 * ‖z‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ ≤ ‖f‖ ^ 2 * ‖z‖ ^ 2 * S := by gcongr
  change S ≤ ‖f‖ ^ 2 * ‖z‖ ^ 2
  rcases eq_or_lt_of_le hS_nonneg with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

/-- **Section 8, Example 1 (part 1)**: For any $C^*$-algebra `A` faithfully represented in `𝔹(H)`
via an injective `*`-homomorphism `ι : A →⋆ₙₐ[ℂ] 𝔹(H)` whose range contains the compact operators
`𝕂(H)`, and `M = l₂(A)`, every bounded functional `f ∈ M'` lies in `M₁`, i.e.,
`M1 A M = Set.univ`. -/
theorem example1_M1_eq_univ {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ι : A →⋆ₙₐ[ℂ] AdjointableEnd ℂ H) (hι : Function.Injective ι)
    (hK : ∀ T ∈ AdjointableEnd.compactIdeal ℂ H, T ∈ Set.range ι) :
    M1 A (CStarModule.L2 ℕ Aᵐᵒᵖ A) = Set.univ := by
  ext f
  simp only [Set.mem_univ, iff_true]
  by_cases hH : Subsingleton H
  · have hA : Subsingleton A :=
      ⟨fun a b ↦ hι (AdjointableMap.ext fun x ↦ Subsingleton.elim _ _)⟩
    have hM : Subsingleton (CStarModule.L2 ℕ Aᵐᵒᵖ A) :=
      ⟨fun x y ↦ CStarModule.L2.ext fun i ↦ Subsingleton.elim _ _⟩
    have hf0 : f = DualModule.embed (A := A) (0 : CStarModule.L2 ℕ Aᵐᵒᵖ A) := by
      ext x; exact Subsingleton.elim _ _
    rw [hf0]
    exact embed_mem_M1 0
  · rw [not_subsingleton_iff_nontrivial] at hH
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
    let e : H := (‖v₀‖⁻¹ : ℝ) • v₀
    have he : ‖e‖ = 1 := by
      simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
    rw [mem_M1_iff]
    refine ⟨compactInRep ι, isClosed_compactInRep ι hι, isEssential_compactInRep ι hι hK, ?_⟩
    let liftSub : Submodule ℂ A :=
      { carrier := {X : A | ∃ m : CStarModule.L2 ℕ Aᵐᵒᵖ A, op X • f = DualModule.embed m}
        zero_mem' := ⟨0, by rw [DualModule.zero_op_smul, DualModule.embed_zero]⟩
        add_mem' := by
          rintro X Y ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
          exact ⟨m₁ + m₂, by rw [DualModule.add_op_smul, hm₁, hm₂, DualModule.embed_add]⟩
        smul_mem' := by
          rintro c X ⟨m, hm⟩
          refine ⟨c • m, ?_⟩
          have hsmul : op (c • X) • f = c • (op X • f) := by
            ext x
            simp only [DualModule.op_smul_apply, DualModule.smul_complex_apply, mul_smul_comm]
          rw [hsmul, hm, DualModule.embed_smul_complex] }
    have hlift_closed : IsClosed (liftSub : Set A) := by
      have hpre : (liftSub : Set A) =
          (fun X : A ↦ op X • f) ⁻¹'
            Set.range (DualModule.embed (A := A) (N := CStarModule.L2 ℕ Aᵐᵒᵖ A)) := by
        ext X
        simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_range, liftSub]
        exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩
      rw [hpre]
      exact (isClosed_range_embed (A := A) (N := CStarModule.L2 ℕ Aᵐᵒᵖ A)).preimage
        (dualModule_continuous_op_smul_right f)
    have hrank1 : ∀ u v : H, rankOneInRep ι hK u v ∈ liftSub := fun u v ↦ by
      let mfun : ℕ → A := fun i ↦
        rankOneInRep ι hK (coordOpOfDual ι hι hK he f i u) v
      have hsum_norm : Summable (fun i ↦ ‖coordOpOfDual ι hι hK he f i u‖ ^ 2) :=
        summable_of_sum_le (fun _ ↦ sq_nonneg _)
          (fun s ↦ sum_norm_sq_coordOpOfDual_le ι hι hK he f s u)
      have hsum_inner : Summable (fun i ↦ inner Aᵐᵒᵖ (mfun i) (mfun i)) := by
        refine Summable.of_norm ?_
        have hle : ∀ i : ℕ, ‖inner Aᵐᵒᵖ (mfun i) (mfun i)‖ ≤
            (‖v‖ * ‖v‖) * ‖coordOpOfDual ι hι hK he f i u‖ ^ 2 := fun i ↦ by
          rw [CStarModule.inner_mulOpposite, MulOpposite.norm_op,
            ← NonUnitalStarAlgHom.norm_map ι hι]
          have hmul : ι (star (mfun i) * mfun i) =
              ((‖coordOpOfDual ι hι hK he f i u‖ ^ 2 : ℝ) : ℂ) •
                AdjointableMap.rankOne ℂ v v := by
            rw [map_mul, map_star, map_rankOneInRep, AdjointableMap.star_rankOne]
            change (AdjointableMap.rankOne ℂ v (coordOpOfDual ι hι hK he f i u)).comp
              (AdjointableMap.rankOne ℂ (coordOpOfDual ι hι hK he f i u) v) = _
            rw [AdjointableMap.rankOne_comp_rankOne, AdjointableMap.rankOne_smul_left,
              inner_self_eq_norm_sq_to_K]
            push_cast; rfl
          rw [hmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          calc ‖coordOpOfDual ι hι hK he f i u‖ ^ 2 * ‖AdjointableMap.rankOne ℂ v v‖
              ≤ ‖coordOpOfDual ι hι hK he f i u‖ ^ 2 * (‖v‖ * ‖v‖) := by
                gcongr; exact AdjointableMap.norm_rankOne_le v v
            _ = (‖v‖ * ‖v‖) * ‖coordOpOfDual ι hι hK he f i u‖ ^ 2 := mul_comm _ _
        exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
          (hsum_norm.mul_left (‖v‖ * ‖v‖))
      let m : CStarModule.L2 ℕ Aᵐᵒᵖ A := ⟨mfun, hsum_inner⟩
      refine ⟨m, dualModule_eq_of_single fun i a ↦ hι ?_⟩
      rw [DualModule.op_smul_apply, DualModule.embed_apply, cstarInner_L2_single_left,
        map_mul, map_mul, map_star, map_rankOneInRep,
        dual_single_eq_star_mul_coordOp ι hι hK he f i a, mul_assoc,
        AdjointableMap.mul_rankOne]
      exact congrArg (star (ι a) * ·) (map_rankOneInRep ι hK _ v).symm
    have hfin : ∀ T : AdjointableEnd ℂ H, (hT : T ∈ AdjointableEnd.finiteRankSubmodule ℂ H) →
        ∃ Y ∈ liftSub, ι Y = T := by
      intro T hT
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hT
      · rintro _ ⟨⟨u, v⟩, rfl⟩
        exact ⟨rankOneInRep ι hK u v, hrank1 u v, map_rankOneInRep ι hK u v⟩
      · exact ⟨0, liftSub.zero_mem, map_zero ι⟩
      · rintro x y _ _ ⟨X₁, hX₁, rfl⟩ ⟨X₂, hX₂, rfl⟩
        exact ⟨X₁ + X₂, liftSub.add_mem hX₁ hX₂, map_add ι X₁ X₂⟩
      · rintro c x _ ⟨X, hX, rfl⟩
        exact ⟨c • X, liftSub.smul_mem c hX, map_smul ι c X⟩
    intro X hX
    rw [mem_compactInRep, AdjointableEnd.mem_compactIdeal_iff] at hX
    have hX_cl : X ∈ closure (liftSub : Set A) := by
      rw [Metric.mem_closure_iff] at hX ⊢
      intro ε hε
      obtain ⟨T, hT, hdist⟩ := hX ε hε
      obtain ⟨Y, hY, rfl⟩ := hfin T hT
      refine ⟨Y, hY, ?_⟩
      rwa [(isometry_of_injective_rep ι hι).dist_eq X Y] at hdist
    rwa [hlift_closed.closure_eq] at hX_cl

end Example1SubalgebraM1

/-- The compact operators viewed as a right ideal of `𝔹(H) = AdjointableEnd ℂ H`. -/
noncomputable def compactIdealBH (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : RightIdeal (AdjointableEnd ℂ H) where
  toSubmodule := (AdjointableEnd.compactSubalgebra ℂ H).toSubmodule
  mul_mem_right' := fun {x} hx a ↦
    AdjointableEnd.mem_compactSubalgebra_iff.mpr
      ((AdjointableEnd.compactIdeal ℂ H).mul_mem_right x a
        (AdjointableEnd.mem_compactSubalgebra_iff.mp hx))

section Example1BH

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp]
lemma mem_compactIdealBH {T : AdjointableEnd ℂ H} :
    T ∈ compactIdealBH H ↔ T ∈ AdjointableEnd.compactIdeal ℂ H := by
  exact AdjointableEnd.mem_compactSubalgebra_iff

/-- `compactIdealBH H` is a closed right ideal of `𝔹(H)`. -/
theorem isClosed_compactIdealBH :
    IsClosed ((compactIdealBH H : RightIdeal (AdjointableEnd ℂ H)) : Set (AdjointableEnd ℂ H)) := by
  have heq : ((compactIdealBH H : RightIdeal (AdjointableEnd ℂ H)) : Set (AdjointableEnd ℂ H)) =
      (AdjointableEnd.compactIdeal ℂ H : Set (AdjointableEnd ℂ H)) := by
    ext T; exact mem_compactIdealBH
  rw [heq]
  exact AdjointableEnd.isClosed_compactIdeal ℂ H

/-- `compactIdealBH H` is an essential right ideal of `𝔹(H)`. -/
theorem isEssential_compactIdealBH : IsEssentialRightIdeal (compactIdealBH H) := by
  rw [isEssentialRightIdeal_iff_prime, isEssentialRightIdeal'_def]
  intro T hT
  have hex : ∃ v : H, T v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hT (AdjointableMap.ext fun v ↦ by simp [hall v])
  obtain ⟨v, hv⟩ := hex
  have hv0 : v ≠ 0 := fun h ↦ hv (by simp [h])
  refine ⟨AdjointableMap.rankOne ℂ v v, ?_, ?_⟩
  · rw [mem_compactIdealBH, AdjointableMap.mul_rankOne]
    exact AdjointableEnd.rankOne_mem_compactIdeal (T v) v
  · intro h0
    have hval : (T * AdjointableMap.rankOne ℂ v v) v = 0 := by rw [h0]; rfl
    rw [AdjointableMap.mul_rankOne, AdjointableMap.rankOne_apply] at hval
    exact smul_ne_zero (inner_self_ne_zero.mpr hv0) hv hval

private lemma dualBH_single_eq
    (f : DualModule (AdjointableEnd ℂ H)
      (CStarModule.L2 ℕ (AdjointableEnd ℂ H)ᵐᵒᵖ (AdjointableEnd ℂ H)))
    (i : ℕ) (a : AdjointableEnd ℂ H) :
    f (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i a) =
      star a * f (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i 1) := by
  have h1 : CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i a =
      op a • CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i 1 := by
    rw [op_smul_L2_single, one_mul]
  rw [h1, f.map_op_smul]

private lemma sum_norm_sq_dualBH_le
    (f : DualModule (AdjointableEnd ℂ H)
      (CStarModule.L2 ℕ (AdjointableEnd ℂ H)ᵐᵒᵖ (AdjointableEnd ℂ H)))
    (s : Finset ℕ) (z : H) :
    ∑ i ∈ s,
        ‖f (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i 1) z‖ ^ 2 ≤
      ‖f‖ ^ 2 * ‖z‖ ^ 2 := by
  by_cases hz : z = 0
  · simp [hz]
  · let fi : ℕ → AdjointableEnd ℂ H := fun i ↦
      f (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i 1)
    let S : ℝ := ∑ i ∈ s, ‖fi i z‖ ^ 2
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let x : CStarModule.L2 ℕ (AdjointableEnd ℂ H)ᵐᵒᵖ (AdjointableEnd ℂ H) :=
      ∑ i ∈ s, CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i
        (AdjointableMap.rankOne ℂ (fi i z) z)
    have hx_inner : cstarInner (AdjointableEnd ℂ H) x x =
        ((S : ℂ) • AdjointableMap.rankOne ℂ z z) := by
      dsimp only [x]
      rw [cstarInner_L2_sum_left]
      have hstep : ∀ i ∈ s,
          cstarInner (AdjointableEnd ℂ H)
            (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i
              (AdjointableMap.rankOne ℂ (fi i z) z))
            (∑ j ∈ s, CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) j
              (AdjointableMap.rankOne ℂ (fi j z) z)) =
          ((‖fi i z‖ ^ 2 : ℝ) : ℂ) • AdjointableMap.rankOne ℂ z z := fun i hi ↦ by
        rw [cstarInner_L2_sum_right]
        have hterm : ∀ j ∈ s,
            cstarInner (AdjointableEnd ℂ H)
              (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i
                (AdjointableMap.rankOne ℂ (fi i z) z))
              (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) j
                (AdjointableMap.rankOne ℂ (fi j z) z)) =
            if j = i then ((‖fi i z‖ ^ 2 : ℝ) : ℂ) • AdjointableMap.rankOne ℂ z z else 0 :=
          fun j _ ↦ by
            rw [cstarInner_L2_single_left]
            by_cases hji : j = i
            · subst hji
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), CStarModule.L2.single_apply_self,
                AdjointableMap.star_rankOne]
              change (AdjointableMap.rankOne ℂ z (fi j z)).comp
                (AdjointableMap.rankOne ℂ (fi j z) z) = _
              rw [AdjointableMap.rankOne_comp_rankOne, AdjointableMap.rankOne_smul_left,
                inner_self_eq_norm_sq_to_K]
              push_cast; rfl
            · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h)),
                CStarModule.L2.single_apply_of_ne (Ne.symm hji), mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i,
          ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_smul]
      simp [S]
    have hx_norm_sq : ‖x‖ ^ 2 ≤ S * ‖z‖ ^ 2 := by
      rw [norm_sq_eq_norm_cstarInner (A := AdjointableEnd ℂ H) x, hx_inner, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hS_nonneg]
      calc S * ‖AdjointableMap.rankOne ℂ z z‖ ≤ S * (‖z‖ * ‖z‖) := by
            gcongr; exact AdjointableMap.norm_rankOne_le z z
        _ = S * ‖z‖ ^ 2 := by ring
    have hfx_z : (f x) z = (S : ℂ) • z := by
      have hfx : f x = ∑ i ∈ s,
          f (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i
            (AdjointableMap.rankOne ℂ (fi i z) z)) :=
        map_sum f.toContinuousLinearMap.toAddMonoidHom _ s
      rw [hfx, finset_sum_adjointableEnd_apply]
      have hterm : ∀ i ∈ s,
          f (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i
            (AdjointableMap.rankOne ℂ (fi i z) z)) z =
          ((‖fi i z‖ ^ 2 : ℝ) : ℂ) • z := fun i _ ↦ by
        rw [dualBH_single_eq, AdjointableMap.star_rankOne]
        change AdjointableMap.rankOne ℂ z (fi i z) (fi i z) = _
        rw [AdjointableMap.rankOne_apply, inner_self_eq_norm_sq_to_K]
        push_cast; rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
      simp [S]
    have hSz_le : S * ‖z‖ ≤ ‖f‖ * ‖x‖ * ‖z‖ := by
      calc S * ‖z‖ = ‖(S : ℂ) • z‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hS_nonneg]
        _ = ‖(f x) z‖ := by rw [hfx_z]
        _ ≤ ‖f x‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
        _ ≤ (‖f‖ * ‖x‖) * ‖z‖ := by gcongr; exact f.norm_apply_le x
    have hS_le : S ≤ ‖f‖ * ‖x‖ := by
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      nlinarith
    have hS_sq : S ^ 2 ≤ ‖f‖ ^ 2 * ‖z‖ ^ 2 * S := by
      calc S ^ 2 ≤ (‖f‖ * ‖x‖) ^ 2 := by nlinarith
        _ = ‖f‖ ^ 2 * ‖x‖ ^ 2 := by ring
        _ ≤ ‖f‖ ^ 2 * (S * ‖z‖ ^ 2) := by gcongr
        _ = ‖f‖ ^ 2 * ‖z‖ ^ 2 * S := by ring
    change S ≤ ‖f‖ ^ 2 * ‖z‖ ^ 2
    rcases eq_or_lt_of_le hS_nonneg with h0 | hpos
    · rw [← h0]; positivity
    · nlinarith

private lemma dualBH_compact_lift
    (f : DualModule (AdjointableEnd ℂ H)
      (CStarModule.L2 ℕ (AdjointableEnd ℂ H)ᵐᵒᵖ (AdjointableEnd ℂ H)))
    {X : AdjointableEnd ℂ H} (hX : X ∈ compactIdealBH H) :
    ∃ m : CStarModule.L2 ℕ (AdjointableEnd ℂ H)ᵐᵒᵖ (AdjointableEnd ℂ H),
      op X • f = DualModule.embed m := by
  let B := AdjointableEnd ℂ H
  let M := CStarModule.L2 ℕ Bᵐᵒᵖ B
  let fi : ℕ → B := fun i ↦ f (CStarModule.L2.single (I := ℕ) (A := Bᵐᵒᵖ) i 1)
  let liftSub : Submodule ℂ B :=
    { carrier := {Y : B | ∃ m : M, op Y • f = DualModule.embed m}
      zero_mem' := ⟨0, by rw [DualModule.zero_op_smul, DualModule.embed_zero]⟩
      add_mem' := by
        rintro Y₁ Y₂ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
        exact ⟨m₁ + m₂, by rw [DualModule.add_op_smul, hm₁, hm₂, DualModule.embed_add]⟩
      smul_mem' := by
        rintro c Y ⟨m, hm⟩
        refine ⟨c • m, ?_⟩
        have hsmul : op (c • Y) • f = c • (op Y • f) := by
          ext x
          simp only [DualModule.op_smul_apply, DualModule.smul_complex_apply, mul_smul_comm]
        rw [hsmul, hm, DualModule.embed_smul_complex] }
  have hlift_closed : IsClosed (liftSub : Set B) := by
    have hpre : (liftSub : Set B) =
        (fun Y : B ↦ op Y • f) ⁻¹' Set.range (DualModule.embed (A := B) (N := M)) := by
      ext Y
      simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_range, liftSub]
      exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩
    rw [hpre]
    exact (isClosed_range_embed (A := B) (N := M)).preimage
      (dualModule_continuous_op_smul_right f)
  have hrank1 : ∀ u v : H, AdjointableMap.rankOne ℂ u v ∈ liftSub := fun u v ↦ by
    let mfun : ℕ → B := fun i ↦ AdjointableMap.rankOne ℂ (fi i u) v
    have hsum_norm : Summable (fun i ↦ ‖fi i u‖ ^ 2) :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) (fun s ↦ sum_norm_sq_dualBH_le f s u)
    have hsum_inner : Summable (fun i ↦ inner Bᵐᵒᵖ (mfun i) (mfun i)) := by
      refine Summable.of_norm ?_
      have hle : ∀ i : ℕ, ‖inner Bᵐᵒᵖ (mfun i) (mfun i)‖ ≤ (‖v‖ * ‖v‖) * ‖fi i u‖ ^ 2 :=
        fun i ↦ by
          rw [CStarModule.inner_mulOpposite, MulOpposite.norm_op]
          have hmul : star (mfun i) * mfun i =
              ((‖fi i u‖ ^ 2 : ℝ) : ℂ) • AdjointableMap.rankOne ℂ v v := by
            change star (AdjointableMap.rankOne ℂ (fi i u) v) *
              AdjointableMap.rankOne ℂ (fi i u) v = _
            rw [AdjointableMap.star_rankOne]
            change (AdjointableMap.rankOne ℂ v (fi i u)).comp
              (AdjointableMap.rankOne ℂ (fi i u) v) = _
            rw [AdjointableMap.rankOne_comp_rankOne, AdjointableMap.rankOne_smul_left,
              inner_self_eq_norm_sq_to_K]
            push_cast; rfl
          rw [hmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          calc ‖fi i u‖ ^ 2 * ‖AdjointableMap.rankOne ℂ v v‖
              ≤ ‖fi i u‖ ^ 2 * (‖v‖ * ‖v‖) := by gcongr; exact AdjointableMap.norm_rankOne_le v v
            _ = (‖v‖ * ‖v‖) * ‖fi i u‖ ^ 2 := mul_comm _ _
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
        (hsum_norm.mul_left (‖v‖ * ‖v‖))
    refine ⟨⟨mfun, hsum_inner⟩, dualModule_eq_of_single fun i a ↦ ?_⟩
    rw [DualModule.op_smul_apply, DualModule.embed_apply, cstarInner_L2_single_left,
      dualBH_single_eq, mul_assoc, AdjointableMap.mul_rankOne]
  have hfin : (AdjointableEnd.finiteRankSubmodule ℂ H : Set B) ⊆ (liftSub : Set B) := by
    intro T hT
    refine Submodule.span_induction ?_ liftSub.zero_mem
      (fun _ _ _ _ hx hy ↦ liftSub.add_mem hx hy)
      (fun c _ _ hx ↦ liftSub.smul_mem c hx) hT
    rintro _ ⟨⟨u, v⟩, rfl⟩
    exact hrank1 u v
  rw [mem_compactIdealBH, AdjointableEnd.mem_compactIdeal_iff] at hX
  exact hlift_closed.closure_subset_iff.mpr hfin hX

/-- For `A = 𝔹(H)` and `M = l₂(𝔹(H))`, `M₁ = M'`. -/
theorem example1_BH_M1_eq_univ :
    M1 (AdjointableEnd ℂ H)
      (CStarModule.L2 ℕ (AdjointableEnd ℂ H)ᵐᵒᵖ (AdjointableEnd ℂ H)) = Set.univ :=
  example1_M1_eq_univ (NonUnitalStarAlgHom.id ℂ (AdjointableEnd ℂ H)) Function.injective_id
    (fun T _ ↦ ⟨T, rfl⟩)

private noncomputable def weakProductOp
    (f g : DualModule (AdjointableEnd ℂ H)
      (CStarModule.L2 ℕ (AdjointableEnd ℂ H)ᵐᵒᵖ (AdjointableEnd ℂ H))) :
    AdjointableEnd ℂ H :=
  let B := AdjointableEnd ℂ H
  let fi : ℕ → B := fun i ↦ f (CStarModule.L2.single (I := ℕ) (A := Bᵐᵒᵖ) i 1)
  let gi : ℕ → B := fun i ↦ g (CStarModule.L2.single (I := ℕ) (A := Bᵐᵒᵖ) i 1)
  have hsum_fg : ∀ u w : H, Summable (fun i ↦ ⟪fi i w, gi i u⟫_ℂ) := fun u w ↦ by
    refine Summable.of_norm ?_
    have hsf : Summable (fun i ↦ ‖fi i w‖ ^ 2) :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) (fun s ↦ sum_norm_sq_dualBH_le f s w)
    have hsg : Summable (fun i ↦ ‖gi i u‖ ^ 2) :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) (fun s ↦ sum_norm_sq_dualBH_le g s u)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      ((hsf.add hsg).mul_left (1 / 2 : ℝ))
    calc ‖⟪fi i w, gi i u⟫_ℂ‖ ≤ ‖fi i w‖ * ‖gi i u‖ := norm_inner_le_norm _ _
      _ ≤ 1 / 2 * (‖fi i w‖ ^ 2 + ‖gi i u‖ ^ 2) := by nlinarith [sq_nonneg (‖fi i w‖ - ‖gi i u‖)]
  have hbound : ∀ u w : H, ‖∑' i, ⟪fi i w, gi i u⟫_ℂ‖ ≤ ‖f‖ * ‖g‖ * ‖w‖ * ‖u‖ := fun u w ↦ by
    have htend : Tendsto (fun s : Finset ℕ ↦ ‖∑ i ∈ s, ⟪fi i w, gi i u⟫_ℂ‖)
        atTop (𝓝 ‖∑' i, ⟪fi i w, gi i u⟫_ℂ‖) :=
      (hsum_fg u w).hasSum.norm
    refine le_of_tendsto htend (Eventually.of_forall fun s ↦ ?_)
    calc ‖∑ i ∈ s, ⟪fi i w, gi i u⟫_ℂ‖
        ≤ ∑ i ∈ s, ‖⟪fi i w, gi i u⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, ‖fi i w‖ * ‖gi i u‖ := Finset.sum_le_sum fun i _ ↦ norm_inner_le_norm _ _
      _ ≤ Real.sqrt (∑ i ∈ s, ‖fi i w‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖gi i u‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ ≤ Real.sqrt (‖f‖ ^ 2 * ‖w‖ ^ 2) * Real.sqrt (‖g‖ ^ 2 * ‖u‖ ^ 2) := by
          gcongr
          · exact sum_norm_sq_dualBH_le f s w
          · exact sum_norm_sq_dualBH_le g s u
      _ = (‖f‖ * ‖w‖) * (‖g‖ * ‖u‖) := by
          rw [← mul_pow, ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg f) (norm_nonneg w)),
            Real.sqrt_sq (mul_nonneg (norm_nonneg g) (norm_nonneg u))]
      _ = ‖f‖ * ‖g‖ * ‖w‖ * ‖u‖ := by ring
  let ψ : H → StrongDual ℂ H := fun w ↦
    LinearMap.mkContinuous
      { toFun := fun u ↦ ∑' i, ⟪fi i w, gi i u⟫_ℂ
        map_add' := fun u₁ u₂ ↦ by
          simp_rw [map_add, _root_.inner_add_right]
          exact (hsum_fg u₁ w).tsum_add (hsum_fg u₂ w)
        map_smul' := fun c u ↦ by
          simp_rw [map_smul, inner_smul_right, RingHom.id_apply]
          exact tsum_mul_left }
      (‖f‖ * ‖g‖ * ‖w‖)
      (fun u ↦ hbound u w)
  have hψ_apply : ∀ w u : H, ψ w u = ∑' i, ⟪fi i w, gi i u⟫_ℂ := fun _ _ ↦ rfl
  let T : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ (InnerProductSpace.toDual ℂ H).symm (ψ w)
        map_add' := fun w₁ w₂ ↦ by
          apply _root_.ext_inner_right ℂ
          intro u
          rw [_root_.inner_add_left, InnerProductSpace.toDual_symm_apply,
            InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply,
            hψ_apply, hψ_apply, hψ_apply]
          simp_rw [map_add, _root_.inner_add_left]
          exact (hsum_fg u w₁).tsum_add (hsum_fg u w₂)
        map_smul' := fun c w ↦ by
          apply _root_.ext_inner_right ℂ
          intro u
          rw [inner_smul_left, InnerProductSpace.toDual_symm_apply,
            InnerProductSpace.toDual_symm_apply, hψ_apply, hψ_apply]
          simp_rw [map_smul, inner_smul_left]
          exact tsum_mul_left }
      (‖f‖ * ‖g‖)
      (fun w ↦ by
        change ‖(InnerProductSpace.toDual ℂ H).symm (ψ w)‖ ≤ ‖f‖ * ‖g‖ * ‖w‖
        rw [LinearIsometryEquiv.norm_map]
        exact LinearMap.mkContinuous_norm_le _
          (mul_nonneg (mul_nonneg (norm_nonneg f) (norm_nonneg g)) (norm_nonneg w)) _)
  AdjointableEnd.complexToCLMStarAlgEquiv.symm T

private lemma hasSum_inner_weakProductOp
    (f g : DualModule (AdjointableEnd ℂ H)
      (CStarModule.L2 ℕ (AdjointableEnd ℂ H)ᵐᵒᵖ (AdjointableEnd ℂ H)))
    (u w : H) :
    HasSum
      (fun i ↦ ⟪g (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i 1) u,
        f (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i 1) w⟫_ℂ)
      ⟪u, weakProductOp f g w⟫_ℂ := by
  let B := AdjointableEnd ℂ H
  let fi : ℕ → B := fun i ↦ f (CStarModule.L2.single (I := ℕ) (A := Bᵐᵒᵖ) i 1)
  let gi : ℕ → B := fun i ↦ g (CStarModule.L2.single (I := ℕ) (A := Bᵐᵒᵖ) i 1)
  have hsum : Summable (fun i ↦ ⟪fi i w, gi i u⟫_ℂ) := by
    refine Summable.of_norm ?_
    have hsf : Summable (fun i ↦ ‖fi i w‖ ^ 2) :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) (fun s ↦ sum_norm_sq_dualBH_le f s w)
    have hsg : Summable (fun i ↦ ‖gi i u‖ ^ 2) :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) (fun s ↦ sum_norm_sq_dualBH_le g s u)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      ((hsf.add hsg).mul_left (1 / 2 : ℝ))
    calc ‖⟪fi i w, gi i u⟫_ℂ‖ ≤ ‖fi i w‖ * ‖gi i u‖ := norm_inner_le_norm _ _
      _ ≤ 1 / 2 * (‖fi i w‖ ^ 2 + ‖gi i u‖ ^ 2) := by nlinarith [sq_nonneg (‖fi i w‖ - ‖gi i u‖)]
  have hconj : HasSum (fun i ↦ star ⟪fi i w, gi i u⟫_ℂ) (star (∑' i, ⟪fi i w, gi i u⟫_ℂ)) :=
    hsum.hasSum.star
  have hval : ⟪weakProductOp f g w, u⟫_ℂ = ∑' i, ⟪fi i w, gi i u⟫_ℂ := by
    change ⟪(InnerProductSpace.toDual ℂ H).symm _, u⟫_ℂ = _
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  rw [← hval, Complex.star_def, inner_conj_symm] at hconj
  convert hconj using 1
  funext i
  exact (inner_conj_symm _ _).symm

/-- **Section 8, Example 1 (part 2)**: For `A = 𝔹(H)` and `M = l₂(𝔹(H))`, `M₀ = M'`. -/
theorem example1_BH_M0_eq_univ :
    M0 (AdjointableEnd ℂ H)
      (CStarModule.L2 ℕ (AdjointableEnd ℂ H)ᵐᵒᵖ (AdjointableEnd ℂ H)) = Set.univ := by
  ext f
  simp only [Set.mem_univ, iff_true]
  rw [mem_M0_iff_exists]
  refine ⟨by rw [example1_BH_M1_eq_univ]; trivial, fun g _ ↦ ?_⟩
  refine ⟨compactIdealBH H, isClosed_compactIdealBH, isEssential_compactIdealBH,
    fun _ hX ↦ dualBH_compact_lift g hX, weakProductOp f g, fun x y ↦ ?_⟩
  rw [BForm_apply, iotaMap_apply]
  congr 1
  set m := liftElem g (fun _ hX ↦ dualBH_compact_lift g hX) x.2
  have hm_coord : ∀ i : ℕ, m i =
      g (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i 1) * x.1 := fun i ↦ by
    have h1 := congrArg (fun φ : DualModule (AdjointableEnd ℂ H)
        (CStarModule.L2 ℕ (AdjointableEnd ℂ H)ᵐᵒᵖ (AdjointableEnd ℂ H)) ↦
        φ (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i 1))
      (embed_liftElem g (fun _ hX ↦ dualBH_compact_lift g hX) x.2)
    simpa [DualModule.embed_apply, cstarInner_L2_single_left, DualModule.op_smul_apply] using h1
  apply AdjointableMap.ext
  intro w
  apply _root_.ext_inner_left ℂ
  intro u
  have hm_sum := CStarModule.L2.hasSum_single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) m
  have hfm_sum : HasSum
      (fun i ↦ f (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i (m i))) (f m) :=
    hm_sum.map f.toContinuousLinearMap.toAddMonoidHom f.continuous
  let evalInnerCLM : AdjointableEnd ℂ H →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ ⟪u, T w⟫_ℂ
        map_add' := fun T₁ T₂ ↦ by
          change ⟪u, T₁ w + T₂ w⟫_ℂ = _
          rw [_root_.inner_add_right]
        map_smul' := fun c T ↦ by
          change ⟪u, c • T w⟫_ℂ = _
          rw [inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      (‖u‖ * ‖w‖)
      (fun T ↦ by
        calc ‖⟪u, T w⟫_ℂ‖ ≤ ‖u‖ * ‖T w‖ := norm_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖T‖ * ‖w‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ w
          _ = ‖u‖ * ‖w‖ * ‖T‖ := by ring)
  have hhs1 : HasSum
      (fun i ↦ ⟪u, f (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i (m i)) w⟫_ℂ)
      ⟪u, (f m) w⟫_ℂ :=
    hfm_sum.map evalInnerCLM.toAddMonoidHom evalInnerCLM.continuous
  have hterm : ∀ i : ℕ,
      ⟪u, f (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i (m i)) w⟫_ℂ =
      ⟪g (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i 1) (x.1 u),
        f (CStarModule.L2.single (I := ℕ) (A := (AdjointableEnd ℂ H)ᵐᵒᵖ) i 1) w⟫_ℂ := fun i ↦ by
    rw [hm_coord i, dualBH_single_eq, star_mul, mul_assoc]
    change ⟪u, (star x.1) ((star (g _) * f _) w)⟫_ℂ = _
    rw [star_adjointableEnd_apply, ← AdjointableMap.inner_map_left]
    change ⟪x.1 u, (star (g _)) (f _ w)⟫_ℂ = _
    rw [star_adjointableEnd_apply, ← AdjointableMap.inner_map_left]
  simp_rw [hterm] at hhs1
  have hhs2 := hasSum_inner_weakProductOp f g (x.1 u) w
  have heq := hhs1.unique hhs2
  rw [heq]
  change ⟪x.1 u, weakProductOp f g w⟫_ℂ = ⟪u, (star x.1) (weakProductOp f g w)⟫_ℂ
  rw [star_adjointableEnd_apply, ← AdjointableMap.inner_map_left]

/-- **Section 8, Example 1 (part 3)**: For `A = 𝔹(H)` and `M = l₂(𝔹(H))`, `M̃ = M'`. -/
theorem example1_BH_Mtilde_eq_univ :
    Mtilde (AdjointableEnd ℂ H)
      (CStarModule.L2 ℕ (AdjointableEnd ℂ H)ᵐᵒᵖ (AdjointableEnd ℂ H)) = Set.univ := by
  rw [Mtilde_def, example1_BH_M0_eq_univ, closure_univ]

end Example1BH

noncomputable section Example1StrictExtension

private abbrev H0 := lp (fun _ : ℕ ↦ ℂ) 2
private abbrev B0 := AdjointableEnd ℂ H0
private abbrev M0L2 := CStarModule.L2 ℕ B0ᵐᵒᵖ B0

private def basisVec (i : ℕ) : H0 := lp.single 2 i (1 : ℂ)

private lemma norm_basisVec (i : ℕ) : ‖basisVec i‖ = 1 := by
  simp [basisVec, lp.norm_single]

private lemma inner_basisVec_left (i : ℕ) (z : H0) : ⟪basisVec i, z⟫_ℂ = z i := by
  rw [lp.inner_eq_tsum]
  have hterm : ∀ j : ℕ, ⟪(basisVec i) j, z j⟫_ℂ = if j = i then z i else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [basisVec]
    · simp [basisVec, lp.single_apply, hji]
  simp_rw [hterm]
  simp

private lemma inner_basisVec (i j : ℕ) :
    ⟪basisVec i, basisVec j⟫_ℂ = if i = j then 1 else 0 := by
  rw [inner_basisVec_left]
  by_cases hij : i = j
  · subst hij; simp [basisVec]
  · simp [basisVec, lp.single_apply, hij]

private def basisProj (i : ℕ) : B0 :=
  AdjointableMap.rankOne ℂ (basisVec i) (basisVec i)

private lemma star_basisProj (i : ℕ) : star (basisProj i) = basisProj i :=
  AdjointableMap.star_rankOne (basisVec i) (basisVec i)

private lemma basisProj_mul_self (i : ℕ) : basisProj i * basisProj i = basisProj i := by
  change (AdjointableMap.rankOne ℂ (basisVec i) (basisVec i)).comp
    (AdjointableMap.rankOne ℂ (basisVec i) (basisVec i)) = _
  rw [AdjointableMap.rankOne_comp_rankOne, inner_basisVec,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_smul]
  rfl

private lemma norm_basisProj (i : ℕ) : ‖basisProj i‖ = 1 := by
  apply le_antisymm
  · calc ‖basisProj i‖ ≤ ‖basisVec i‖ * ‖basisVec i‖ :=
          AdjointableMap.norm_rankOne_le (basisVec i) (basisVec i)
      _ = 1 := by rw [norm_basisVec, mul_one]
  · have h1 : ‖basisProj i (basisVec i)‖ ≤ ‖basisProj i‖ * ‖basisVec i‖ :=
      ContinuousLinearMap.le_opNorm _ (basisVec i)
    have hval : basisProj i (basisVec i) = basisVec i := by
      simp [basisProj, AdjointableMap.rankOne_apply, norm_basisVec]
    rw [hval, norm_basisVec, mul_one] at h1
    exact h1

private lemma norm_sum_star_mul_basisProj_le (x : M0L2) (s : Finset ℕ) :
    ‖∑ i ∈ s, star (x i) * basisProj i‖ ≤ Real.sqrt ‖∑ i ∈ s, star (x i) * x i‖ := by
  have hstar_eq : star (∑ i ∈ s, star (x i) * basisProj i) = ∑ i ∈ s, basisProj i * x i := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul, star_star, star_basisProj]
  have hstar_norm : ‖∑ i ∈ s, star (x i) * basisProj i‖ = ‖∑ i ∈ s, basisProj i * x i‖ := by
    rw [← norm_star, hstar_eq]
  rw [hstar_norm]
  change ‖(∑ i ∈ s, basisProj i * x i).toContinuousLinearMap‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  have heval : (∑ i ∈ s, basisProj i * x i) u =
      ∑ i ∈ s, ⟪basisVec i, x i u⟫_ℂ • basisVec i := by
    rw [finset_sum_adjointableEnd_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change basisProj i (x i u) = _
    simp [basisProj, AdjointableMap.rankOne_apply]
  have hnorm_sq : ‖(∑ i ∈ s, basisProj i * x i) u‖ ^ 2 =
      ∑ i ∈ s, ‖⟪basisVec i, x i u⟫_ℂ‖ ^ 2 := by
    rw [heval]
    have hinner : ⟪∑ i ∈ s, ⟪basisVec i, x i u⟫_ℂ • basisVec i,
        ∑ j ∈ s, ⟪basisVec j, x j u⟫_ℂ • basisVec j⟫_ℂ =
        ∑ i ∈ s, ((‖⟪basisVec i, x i u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum]
      have hterm : ∀ j ∈ s,
          ⟪⟪basisVec i, x i u⟫_ℂ • basisVec i, ⟪basisVec j, x j u⟫_ℂ • basisVec j⟫_ℂ =
          if j = i then ((‖⟪basisVec i, x i u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) else 0 := fun j _ ↦ by
        rw [inner_smul_left, inner_smul_right, inner_basisVec]
        by_cases hji : j = i
        · subst hji
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hji h.symm)), mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s i,
        ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    have hre := congrArg Complex.re hinner
    have hlhs : ⟪∑ i ∈ s, ⟪basisVec i, x i u⟫_ℂ • basisVec i,
        ∑ j ∈ s, ⟪basisVec j, x j u⟫_ℂ • basisVec j⟫_ℂ =
        ((‖∑ i ∈ s, ⟪basisVec i, x i u⟫_ℂ • basisVec i‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [hlhs, Complex.ofReal_re, Complex.re_sum] at hre
    simpa only [Complex.ofReal_re] using hre
  have hinner_sum : ⟪u, (∑ i ∈ s, star (x i) * x i) u⟫_ℂ =
      ∑ i ∈ s, ((‖x i u‖ ^ 2 : ℝ) : ℂ) := by
    rw [finset_sum_adjointableEnd_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪u, (star (x i)) (x i u)⟫_ℂ = _
    rw [star_adjointableEnd_apply, ← AdjointableMap.inner_map_left, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hsq_le : ‖(∑ i ∈ s, basisProj i * x i) u‖ ^ 2 ≤
      ‖∑ i ∈ s, star (x i) * x i‖ * ‖u‖ ^ 2 := by
    calc ‖(∑ i ∈ s, basisProj i * x i) u‖ ^ 2
        = ∑ i ∈ s, ‖⟪basisVec i, x i u⟫_ℂ‖ ^ 2 := hnorm_sq
      _ ≤ ∑ i ∈ s, ‖x i u‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hcs : ‖⟪basisVec i, x i u⟫_ℂ‖ ≤ ‖x i u‖ := by
            simpa [norm_basisVec] using norm_inner_le_norm (basisVec i) (x i u)
          nlinarith [norm_nonneg (⟪basisVec i, x i u⟫_ℂ)]
      _ = (⟪u, (∑ i ∈ s, star (x i) * x i) u⟫_ℂ).re := by
          rw [hinner_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Complex.ofReal_re]
      _ ≤ ‖⟪u, (∑ i ∈ s, star (x i) * x i) u⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖(∑ i ∈ s, star (x i) * x i) u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖∑ i ∈ s, star (x i) * x i‖ * ‖u‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ u
      _ = ‖∑ i ∈ s, star (x i) * x i‖ * ‖u‖ ^ 2 := by ring
  have h1 : ‖(∑ i ∈ s, basisProj i * x i) u‖ ≤
      Real.sqrt (‖∑ i ∈ s, star (x i) * x i‖ * ‖u‖ ^ 2) :=
    Real.le_sqrt_of_sq_le hsq_le
  rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg u)] at h1
  exact h1

private lemma summable_star_mul_self_M0L2 (x : M0L2) :
    Summable (fun i ↦ star (x i) * x i) := by
  have h1 := x.summable_inner.map (MulOpposite.opAddEquiv (α := B0)).symm continuous_unop
  exact h1.congr fun i ↦ CStarModule.unop_inner_mulOpposite (x i) (x i)

private lemma summable_star_mul_basisProj (x : M0L2) :
    Summable (fun i ↦ star (x i) * basisProj i) := by
  have hsum_x := summable_star_mul_self_M0L2 x
  rw [summable_iff_vanishing_norm] at hsum_x ⊢
  intro ε hε
  obtain ⟨s, hs⟩ := hsum_x (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t ht ↦ ?_⟩
  have hbd := norm_sum_star_mul_basisProj_le x t
  have hlt : ‖∑ i ∈ t, star (x i) * x i‖ < ε ^ 2 := hs t ht
  calc ‖∑ i ∈ t, star (x i) * basisProj i‖
      ≤ Real.sqrt ‖∑ i ∈ t, star (x i) * x i‖ := hbd
    _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (norm_nonneg _) hlt
    _ = ε := Real.sqrt_sq hε.le

private lemma norm_tsum_star_mul_basisProj_le (x : M0L2) :
    ‖∑' i, star (x i) * basisProj i‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  have htend1 : Tendsto (fun s : Finset ℕ ↦ ‖∑ i ∈ s, star (x i) * basisProj i‖)
      atTop (𝓝 ‖∑' i, star (x i) * basisProj i‖) :=
    (summable_star_mul_basisProj x).hasSum.norm
  have hsum_x := summable_star_mul_self_M0L2 x
  have htend2 : Tendsto (fun s : Finset ℕ ↦ Real.sqrt ‖∑ i ∈ s, star (x i) * x i‖)
      atTop (𝓝 (Real.sqrt ‖∑' i, star (x i) * x i‖)) :=
    (Real.continuous_sqrt.tendsto _).comp hsum_x.hasSum.norm
  have hle := le_of_tendsto_of_tendsto htend1 htend2
    (Eventually.of_forall (norm_sum_star_mul_basisProj_le x))
  have hnorm_x : ‖x‖ = Real.sqrt ‖∑' i, star (x i) * x i‖ := by
    rw [CStarModule.L2.norm_def]
    congr 1
    have h1 := x.summable_inner.hasSum.map (MulOpposite.opAddEquiv (α := B0)).symm continuous_unop
    have h2 : HasSum (fun i ↦ star (x i) * x i) (unop (∑' i, inner B0ᵐᵒᵖ (x i) (x i))) :=
      h1.congr_fun fun i ↦ CStarModule.unop_inner_mulOpposite (x i) (x i)
    rw [← MulOpposite.norm_unop, ← h2.tsum_eq]
  rwa [hnorm_x]

private def basisProjDual : DualModule B0 M0L2 where
  toContinuousLinearMap :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ∑' i, star (x i) * basisProj i
        map_add' := fun x y ↦ by
          simp_rw [CStarModule.L2.add_apply, star_add, add_mul]
          exact (summable_star_mul_basisProj x).tsum_add (summable_star_mul_basisProj y)
        map_smul' := fun c x ↦ by
          simp_rw [CStarModule.L2.smul_complex_apply, star_smul, smul_mul_assoc]
          exact (summable_star_mul_basisProj x).tsum_const_smul (star c) }
      1 norm_tsum_star_mul_basisProj_le
  map_op_smul' := fun a x ↦ by
    change ∑' i, star ((op a • x) i) * basisProj i =
      star a * ∑' i, star (x i) * basisProj i
    simp_rw [CStarModule.L2.smul_op_apply]
    have h1 : ∀ i : ℕ, star (op a • x i) * basisProj i =
        star a * (star (x i) * basisProj i) := fun i ↦ by
      change star (x i * a) * basisProj i = _
      rw [star_mul, mul_assoc]
    simp_rw [h1]
    exact ((summable_star_mul_basisProj x).hasSum.mul_left (star a)).tsum_eq

/-- **Section 8, Example 1 (strict extension witness)**: For the separable Hilbert space `l₂(ℕ)`
and `M = l₂(𝔹(l₂(ℕ)))`, the enlarged module `M̃ = M'` strictly contains `j(M)`. Witnessed by the
functional `f(x) = ∑' i, (x i)* * p_i` where `p_i` is the rank-one projection onto the `i`-th
standard basis vector. -/
theorem example1_BH_strict_extension :
    ∃ f : DualModule (AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
      (CStarModule.L2 ℕ (AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2))ᵐᵒᵖ
        (AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2))),
      f ∈ Mtilde _ _ ∧ f ∉ Set.range DualModule.embed := by
  refine ⟨basisProjDual, by rw [example1_BH_Mtilde_eq_univ]; trivial, ?_⟩
  rintro ⟨m, hm⟩
  have hm_eq : ∀ i : ℕ, m i = basisProj i := fun i ↦ by
    have h1 := congrArg (fun φ : DualModule B0 M0L2 ↦
      φ (CStarModule.L2.single (I := ℕ) (A := B0ᵐᵒᵖ) i 1)) hm
    rw [DualModule.embed_apply, cstarInner_L2_single_left, star_one, one_mul] at h1
    rw [h1]
    change ∑' j, star (CStarModule.L2.single (I := ℕ) (A := B0ᵐᵒᵖ) i 1 j) * basisProj j =
      basisProj i
    have hterm : ∀ j : ℕ,
        star (CStarModule.L2.single (I := ℕ) (A := B0ᵐᵒᵖ) i 1 j) * basisProj j =
        if j = i then basisProj i else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [CStarModule.L2.single_apply_self]
      · simp [hji]
    simp_rw [hterm]
    simp
  have htend : Tendsto (fun i : ℕ ↦ ‖inner B0ᵐᵒᵖ (m i) (m i)‖) atTop (𝓝 0) := by
    have h0 := m.summable_inner.tendsto_atTop_zero
    simpa using h0.norm
  have hconst : (fun i : ℕ ↦ ‖inner B0ᵐᵒᵖ (m i) (m i)‖) = fun _ ↦ (1 : ℝ) := by
    funext i
    rw [hm_eq i, CStarModule.inner_mulOpposite, MulOpposite.norm_op, star_basisProj,
      basisProj_mul_self, norm_basisProj]
  rw [hconst] at htend
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (f := fun _ : ℕ ↦ (1 : ℝ)) tendsto_const_nhds htend
  norm_num at h10

end Example1StrictExtension

end Papers.arxiv_2402_07288
