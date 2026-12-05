module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Petrov, "The Essence of de Rham
   Cohomology", arXiv:2411.06296, https://arxiv.org/abs/2411.06296. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DeRham.DegreeZero
public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.DeRham.MayerVietoris
public import TauCeti.Geometry.Manifold.Instances.Sigma

import PaperLib.Geometry.Manifold.DeRham.DisjointUnion
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
import TauCeti.Algebra.Homology.ModuleCat.Biprod
import TauCeti.Geometry.Manifold.ContMDiff.Sigma
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.LinearAlgebra.Exact

/-!
# Mayer–Vietoris Theorem and Cohomology of the Circle

This module formalizes Section 2.1 (`sections/tools/mayer_vietoris.tex`) and Section 3.1
(`sections/proofs/mayer_vietoris_proof.tex`) of Alice Petrov, *The Essence of de Rham Cohomology*
(`arXiv:2411.06296`), using canonical manifold, differential form, de Rham complex, and
homological algebra carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

## Main declarations

### Lemma 4.1 (The Zigzag Lemma)
* `Papers.arxiv_2411_06296.zigzagDelta`: connecting morphism `H^k(C*) ⟶ H^{k+1}(A*)`.
* `Papers.arxiv_2411_06296.zigzag_mono_zero`, `zigzag_exactAt_X₂`, `zigzag_exactAt_X₃`,
  `zigzag_exactAt_X₁_succ`, `lemma_4_1_zigzag_lemma`: exactness of the long exact cohomology
  sequence attached to a short exact sequence of cochain complexes.

### Theorem 3.1 (Mayer–Vietoris Theorem and Parts 1–3 of its Proof)
* `Papers.arxiv_2411_06296.mayerVietorisFormI`, `mayerVietorisFormJ`: restriction map
  `ω ↦ (ω|_U, ω|_V)` and difference map `(ω, η) ↦ ω|_{U ∩ V} - η|_{U ∩ V}`.
* `Papers.arxiv_2411_06296.mayerVietoris_part1_injective`, `mayerVietoris_part2_exact`,
  `mayerVietoris_part3_surjective`: Parts 1–3 of the degreewise short exactness proof.
* `Papers.arxiv_2411_06296.mayerVietorisShortComplexOnCover`,
  `thm_3_1_mayer_vietoris_shortExact`: the short exact sequence of de Rham complexes on a cover
  `U ⊔ V = ⊤`.
* `Papers.arxiv_2411_06296.mayerVietorisCoverI`, `mayerVietorisCoverJ`,
  `mayerVietorisCoverδ`, `thm_3_1_mayer_vietoris_zero_injective`,
  `thm_3_1_mayer_vietoris_longExact`: the Mayer–Vietoris long exact sequence in cohomology.

### Example: Cohomology of the Circle `S¹`
* `Papers.arxiv_2411_06296.circleOpenArcPos`, `circleOpenArcNeg`: open arc cover of `Circle`.
* `Papers.arxiv_2411_06296.circleOpenArcPosDiffeomorphReal`,
  `circleOpenArcNegDiffeomorphReal`, `circleOpenArcInterDiffeomorphSigma`: `C^∞` diffeomorphisms
  identifying `U ≃ₘ ℝ`, `V ≃ₘ ℝ`, and `U ∩ V ≃ₘ ℝ ∐ ℝ`.
* `Papers.arxiv_2411_06296.exact4_euler_finrank`: rank-nullity alternating sum for a 4-term
  exact sequence `0 → A → B → C → D → 0`.
* `Papers.arxiv_2411_06296.example_circle_cohomology`, `example_circle_finrank`:
  `H^0(S¹) ≃ₗ[ℝ] ℝ`, `H^1(S¹) ≃ₗ[ℝ] ℝ`, and `H^k(S¹) = 0` for `k ≥ 2`.

## Source correspondence

- `sections/proofs/mayer_vietoris_proof.tex`: Lemma 4.1 (Zigzag
  Lemma, lines 6–19) and Parts 1–3 of the proof of Theorem 3.1 (lines 29–114).
- `sections/tools/mayer_vietoris.tex`: Theorem 3.1 (Mayer–Vietoris
  theorem, lines 6–81) and the circle cohomology example (lines 86–153).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06296

open CategoryTheory Limits TopologicalSpace Topology TauCeti
open scoped ContDiff Manifold

/-! ### Lemma 4.1: The Zigzag Lemma -/

section ZigzagLemma

variable {V : Type*} [Category* V] [Abelian V]

/-- The connecting morphism `δ : H^k(C*) ⟶ H^{k+1}(A*)` associated to a short exact sequence
`0 ⟶ A* ⟶ B* ⟶ C* ⟶ 0` of cochain complexes.

While `sections/proofs/mayer_vietoris_proof.tex:11` states the Zigzag Lemma for positive integers
`k`, the connecting morphism and long exact sequence hold for every `k : ℕ` (including `k = 0`,
used in the Mayer–Vietoris calculation for `S¹`). -/
@[expose] def zigzagDelta (S : ShortComplex (CochainComplex V ℕ)) (hS : S.ShortExact) (k : ℕ) :
    S.X₃.homology k ⟶ S.X₁.homology (k + 1) :=
  hS.δ k (k + 1) rfl

/-- Unapplied definitional equation for `zigzagDelta`. -/
theorem zigzagDelta_def (S : ShortComplex (CochainComplex V ℕ)) (hS : S.ShortExact) (k : ℕ) :
    zigzagDelta S hS k = hS.δ k (k + 1) rfl :=
  rfl

/-- At degree `0`, the induced map `f* : H⁰(A*) ⟶ H⁰(B*)` is a monomorphism. -/
theorem zigzag_mono_zero (S : ShortComplex (CochainComplex V ℕ)) (hS : S.ShortExact) :
    Mono (HomologicalComplex.homologyMap S.f 0) := by
  have := hS.mono_f
  exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel S.f 0 fun i hi ↦
    Nat.succ_ne_zero i hi

/-- Exactness at `H^k(B*)`: `H^k(A*) ⟶[f*] H^k(B*) ⟶[g*] H^k(C*)` is exact for every `k : ℕ`. -/
theorem zigzag_exactAt_X₂ (S : ShortComplex (CochainComplex V ℕ)) (hS : S.ShortExact) (k : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap S.f k)
      (HomologicalComplex.homologyMap S.g k)
      (by rw [← HomologicalComplex.homologyMap_comp, S.zero,
        HomologicalComplex.homologyMap_zero])).Exact :=
  hS.homology_exact₂ k

/-- Exactness at `H^k(C*)`: `H^k(B*) ⟶[g*] H^k(C*) ⟶[δ] H^{k+1}(A*)` is exact for every `k : ℕ`.
-/
theorem zigzag_exactAt_X₃ (S : ShortComplex (CochainComplex V ℕ)) (hS : S.ShortExact) (k : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap S.g k) (zigzagDelta S hS k)
      (hS.comp_δ k (k + 1) rfl)).Exact :=
  hS.homology_exact₃ k (k + 1) rfl

/-- Exactness at `H^{k+1}(A*)`: `H^k(C*) ⟶[δ] H^{k+1}(A*) ⟶[f*] H^{k+1}(B*)` is exact for every
`k : ℕ`. -/
theorem zigzag_exactAt_X₁_succ (S : ShortComplex (CochainComplex V ℕ)) (hS : S.ShortExact)
    (k : ℕ) :
    (ShortComplex.mk (zigzagDelta S hS k) (HomologicalComplex.homologyMap S.f (k + 1))
      (hS.δ_comp k (k + 1) rfl)).Exact :=
  hS.homology_exact₁ k (k + 1) rfl

/-- **Lemma 4.1 (The Zigzag Lemma)** for cochain complexes of `ℝ`-modules (`ModuleCat ℝ`): a short
exact sequence `0 ⟶ A* ⟶[f] B* ⟶[g] C* ⟶ 0` yields connecting maps `δ : H^k(C*) → H^{k+1}(A*)`
making `0 → H⁰(A*) → H⁰(B*) → H⁰(C*) → H¹(A*) → ⋯` exact in every degree `k : ℕ`.

Note: `sections/proofs/mayer_vietoris_proof.tex:11` phrases this for positive integers `k`, whereas
the connecting map and exactness hold for all `k : ℕ` including `k = 0`. -/
theorem lemma_4_1_zigzag_lemma (S : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ))
    (hS : S.ShortExact) :
    Function.Injective (HomologicalComplex.homologyMap S.f 0).hom ∧
      ∀ k : ℕ,
        Function.Exact (HomologicalComplex.homologyMap S.f k).hom
          (HomologicalComplex.homologyMap S.g k).hom ∧
        Function.Exact (HomologicalComplex.homologyMap S.g k).hom
          (zigzagDelta S hS k).hom ∧
        Function.Exact (zigzagDelta S hS k).hom
          (HomologicalComplex.homologyMap S.f (k + 1)).hom := by
  refine ⟨(ModuleCat.mono_iff_injective _).mp (zigzag_mono_zero S hS), fun k ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (zigzag_exactAt_X₂ S hS k)
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (zigzag_exactAt_X₃ S hS k)
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (zigzag_exactAt_X₁_succ S hS k)

end ZigzagLemma

/-! ### Theorem 3.1: The Mayer–Vietoris Theorem and Parts 1–3 -/

section MayerVietoris

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

section FormsExactness

variable [IsManifold I 1 M]

/-- The degree-`k` Mayer–Vietoris restriction map `i(α) = (α|_U, α|_V)` from `Ω^k(M)` to
`Ω^k(U) × Ω^k(V)`. -/
def mayerVietorisFormI (U V : Opens M) (k : ℕ) :
    SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I U ℝ k × SmoothForm I V ℝ k :=
  (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val).prod
    (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtype_val)

/-- Evaluating `mayerVietorisFormI` restricts a `k`-form to `U` and to `V`. -/
@[simp]
theorem mayerVietorisFormI_apply (U V : Opens M) (k : ℕ) (α : SmoothForm I M ℝ k) :
    mayerVietorisFormI I U V k α =
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val α,
        SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtype_val α) := by
  rw [mayerVietorisFormI]; rfl

/-- The degree-`k` Mayer–Vietoris difference map `j(α, β) = α|_{U ∩ V} - β|_{U ∩ V}` from
`Ω^k(U) × Ω^k(V)` to `Ω^k(U ∩ V)`. -/
def mayerVietorisFormJ (U V : Opens M) (k : ℕ) :
    SmoothForm I U ℝ k × SmoothForm I V ℝ k →ₗ[ℝ] SmoothForm I (U ⊓ V : Opens M) ℝ k :=
  (SmoothForm.mpullback (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
      (contMDiff_inclusion _)).coprod
    (-SmoothForm.mpullback (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
      (contMDiff_inclusion _))

/-- Evaluating `mayerVietorisFormJ` takes the difference of restrictions to `U ∩ V`. -/
@[simp]
theorem mayerVietorisFormJ_apply (U V : Opens M) (k : ℕ)
    (p : SmoothForm I U ℝ k × SmoothForm I V ℝ k) :
    mayerVietorisFormJ I U V k p =
      SmoothForm.mpullback (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
          (contMDiff_inclusion _) p.1 -
        SmoothForm.mpullback (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion _) p.2 := by
  rw [mayerVietorisFormJ, LinearMap.coprod_apply, LinearMap.neg_apply, sub_eq_add_neg]

private theorem mayerVietorisFormI_comp_ofTop {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ)
    (α : SmoothForm I M ℝ k) :
    mayerVietorisFormI I U V k α =
      ((SmoothForm.mpullback (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
            (contMDiff_inclusion _)).prod
          (SmoothForm.mpullback (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
            (contMDiff_inclusion _)))
        (SmoothForm.mpullback (Diffeomorph.ofTop (I := I) (n := ∞) (U ⊔ V) hUV)
          (Diffeomorph.ofTop (I := I) (n := ∞) (U ⊔ V) hUV).contMDiff α) := by
  rw [mayerVietorisFormI_apply, LinearMap.prod_apply, Function.prod_apply]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
    have hfun : (Diffeomorph.ofTop (I := I) (n := ∞) (U ⊔ V) hUV : (U ⊔ V : Opens M) → M) ∘
        Opens.inclusion le_sup_left = Subtype.val := by
      funext x; rw [Function.comp_apply, Diffeomorph.coe_ofTop]
    simp only [hfun]
  · rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
    have hfun : (Diffeomorph.ofTop (I := I) (n := ∞) (U ⊔ V) hUV : (U ⊔ V : Opens M) → M) ∘
        Opens.inclusion le_sup_right = Subtype.val := by
      funext x; rw [Function.comp_apply, Diffeomorph.coe_ofTop]
    simp only [hfun]

/-- **Theorem 3.1, Proof Part 1**: exactness at `Ω^k(M)`. When `{U, V}` covers `M`, a form on `M`
whose restrictions to `U` and `V` both vanish is zero. -/
theorem mayerVietoris_part1_injective {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Injective (mayerVietorisFormI I U V k) := by
  refine (injective_iff_map_eq_zero _).mpr fun α hα ↦ ?_
  let e : (U ⊔ V : Opens M) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop (U ⊔ V) hUV
  have hα' :
      ((SmoothForm.mpullback (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
            (contMDiff_inclusion _)).prod
          (SmoothForm.mpullback (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
            (contMDiff_inclusion _)))
        (SmoothForm.mpullback e e.contMDiff α) = 0 := by
    simpa only [mayerVietorisFormI_comp_ofTop I hUV k α] using hα
  have hpull : SmoothForm.mpullback e e.contMDiff α = 0 :=
    SmoothForm.injective_mayerVietoris U V (by simpa using hα')
  have hid :
      SmoothForm.mpullback e.symm e.symm.contMDiff (SmoothForm.mpullback e e.contMDiff α) =
        α := by
    rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
    have hcomp : (e : (U ⊔ V : Opens M) → M) ∘ e.symm = id := funext e.apply_symm_apply
    simpa only [hcomp, LinearMap.id_apply] using LinearMap.congr_fun SmoothForm.mpullback_id α
  rw [hpull, map_zero] at hid
  exact hid.symm

/-- `j ∘ i = 0`: restricting a global `k`-form to `U` and `V` and then subtracting on `U ∩ V`
vanishes (`α|_{U ∩ V} - α|_{U ∩ V} = 0`). -/
theorem mayerVietorisFormJ_comp_mayerVietorisFormI (U V : Opens M) (k : ℕ)
    (α : SmoothForm I M ℝ k) :
    mayerVietorisFormJ I U V k (mayerVietorisFormI I U V k α) = 0 := by
  rw [mayerVietorisFormI_apply, mayerVietorisFormJ_apply, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp, ← SmoothForm.mpullback_comp]
  exact sub_self _

/-- **Theorem 3.1, Proof Part 2**: exactness at `Ω^k(U) × Ω^k(V)`. Forms `α ∈ Ω^k(U)` and
`β ∈ Ω^k(V)` satisfy `α|_{U ∩ V} - β|_{U ∩ V} = 0` if and only if they are restrictions of a
global smooth `k`-form on `M`. -/
theorem mayerVietoris_part2_exact {U V : Opens M} (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Exact (mayerVietorisFormI I U V k) (mayerVietorisFormJ I U V k) := by
  rintro ⟨α, β⟩
  constructor
  · intro hker
    have hex := (SmoothForm.exact_mayerVietoris (I := I) (F := ℝ) (k := k) U V (α, β)).mp
      (by simpa [mayerVietorisFormJ_apply, LinearMap.coprod_apply, sub_eq_add_neg] using hker)
    obtain ⟨σ, hσ⟩ := hex
    let e : (U ⊔ V : Opens M) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop (U ⊔ V) hUV
    refine ⟨SmoothForm.mpullback e.symm e.symm.contMDiff σ, ?_⟩
    have hcomp :
        SmoothForm.mpullback e e.contMDiff
            (SmoothForm.mpullback e.symm e.symm.contMDiff σ) = σ := by
      rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
      have hfun : (e.symm : M → (U ⊔ V : Opens M)) ∘ e = id := funext e.symm_apply_apply
      simpa only [hfun, LinearMap.id_apply] using LinearMap.congr_fun SmoothForm.mpullback_id σ
    rw [mayerVietorisFormI_comp_ofTop I hUV k, hcomp]
    exact hσ
  · rintro ⟨σ, hσ⟩
    rw [← hσ]
    exact mayerVietorisFormJ_comp_mayerVietorisFormI I U V k σ

end FormsExactness

section FormsSurjectivity

/-- **Theorem 3.1, Proof Part 3**: exactness at `Ω^k(U ∩ V)`. On a Hausdorff σ-compact
finite-dimensional smooth manifold, every smooth `k`-form on `U ∩ V` is of the form
`α|_{U ∩ V} - β|_{U ∩ V}` via a smooth partition of unity subordinate to `{U, V}`. -/
theorem mayerVietoris_part3_surjective [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] (U V : Opens M) (k : ℕ) :
    Function.Surjective (mayerVietorisFormJ I U V k) :=
  SmoothForm.surjective_mayerVietoris U V

end FormsSurjectivity

section ComplexAndCohomology2

variable [IsManifold I 2 M]

/-- The Mayer–Vietoris short complex of de Rham complexes on two open subsets `U, V`:
`0 ⟶ Ω*(M) ⟶ Ω*(U) ⊞ Ω*(V) ⟶ Ω*(U ∩ V) ⟶ 0`. -/
@[expose] def mayerVietorisShortComplexOnCover (U V : Opens M) :
    ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk
    (biprod.lift
      (deRhamComplex.map (I := I) (I' := I) (Subtype.val : U → M) contMDiff_subtype_val)
      (deRhamComplex.map (I := I) (I' := I) (Subtype.val : V → M) contMDiff_subtype_val))
    (biprod.desc
      (deRhamComplex.map (I := I) (I' := I)
        (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) (contMDiff_inclusion _))
      (-deRhamComplex.map (I := I) (I' := I)
        (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion _)))
    (by
      rw [biprod.lift_desc, Preadditive.comp_neg, ← deRhamComplex.map_comp,
        ← deRhamComplex.map_comp]
      exact add_neg_cancel _)

/-- The cohomology restriction map `i*([α]) = ([α|_U], [α|_V]) : H^k(M) → H^k(U) × H^k(V)`. -/
def mayerVietorisCoverI (U V : Opens M) (k : ℕ) :
    deRhamCohomology I M k →ₗ[ℝ] deRhamCohomology I U k × deRhamCohomology I V k :=
  (deRhamCohomology.map (Subtype.val : U → M) contMDiff_subtype_val k).prod
    (deRhamCohomology.map (Subtype.val : V → M) contMDiff_subtype_val k)

/-- Evaluating `mayerVietorisCoverI` returns the pair of cohomology restrictions. -/
@[simp]
theorem mayerVietorisCoverI_apply (U V : Opens M) (k : ℕ) (c : deRhamCohomology I M k) :
    mayerVietorisCoverI I U V k c =
      (deRhamCohomology.map (Subtype.val : U → M) contMDiff_subtype_val k c,
        deRhamCohomology.map (Subtype.val : V → M) contMDiff_subtype_val k c) := by
  rw [mayerVietorisCoverI]; rfl

/-- The cohomology difference map `j*([α], [β]) = [α|_{U∩V}] - [β|_{U∩V}]`. -/
def mayerVietorisCoverJ (U V : Opens M) (k : ℕ) :
    deRhamCohomology I U k × deRhamCohomology I V k →ₗ[ℝ]
      deRhamCohomology I (U ⊓ V : Opens M) k :=
  (deRhamCohomology.map (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
      (contMDiff_inclusion _) k).coprod
    (-deRhamCohomology.map (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
      (contMDiff_inclusion _) k)

/-- Evaluating `mayerVietorisCoverJ` takes the difference of cohomology restrictions. -/
@[simp]
theorem mayerVietorisCoverJ_apply (U V : Opens M) (k : ℕ)
    (p : deRhamCohomology I U k × deRhamCohomology I V k) :
    mayerVietorisCoverJ I U V k p =
      deRhamCohomology.map (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
          (contMDiff_inclusion _) k p.1 -
        deRhamCohomology.map (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion _) k p.2 := by
  rw [mayerVietorisCoverJ, LinearMap.coprod_apply, LinearMap.neg_apply, sub_eq_add_neg]

private theorem homologyMap_coverF_eq (U V : Opens M) (k : ℕ) :
    HomologicalComplex.homologyMap (mayerVietorisShortComplexOnCover I U V).f k ≫
        (HomologicalComplex.homologyBiprodIso (deRhamComplex I U) (deRhamComplex I V) k ≪≫
          ModuleCat.biprodIsoProd _ _).hom =
      ModuleCat.ofHom (mayerVietorisCoverI I U V k) := by
  unfold mayerVietorisShortComplexOnCover
  dsimp only
  rw [Iso.trans_hom, ← Category.assoc,
    HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom, ← Iso.eq_comp_inv]
  apply biprod.hom_ext
  · rw [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst, biprod.lift_fst,
      deRhamComplex.homologyMap_map, ← ModuleCat.ofHom_comp]
    apply ModuleCat.hom_ext
    ext c
    simp [mayerVietorisCoverI_apply]
  · rw [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_snd, biprod.lift_snd,
      deRhamComplex.homologyMap_map, ← ModuleCat.ofHom_comp]
    apply ModuleCat.hom_ext
    ext c
    simp [mayerVietorisCoverI_apply]

private theorem homologyMap_coverG_eq (U V : Opens M) (k : ℕ) :
    (HomologicalComplex.homologyBiprodIso (deRhamComplex I U) (deRhamComplex I V) k ≪≫
        ModuleCat.biprodIsoProd _ _).hom ≫ ModuleCat.ofHom (mayerVietorisCoverJ I U V k) =
      HomologicalComplex.homologyMap (mayerVietorisShortComplexOnCover I U V).g k := by
  unfold mayerVietorisShortComplexOnCover
  dsimp only
  rw [← HomologicalComplex.homologyBiprodIso_hom_comp_biprod_desc_homologyMap, Iso.trans_hom,
    Category.assoc]
  congr 1
  apply biprod.hom_ext'
  · rw [reassoc_of% ModuleCat.inl_comp_biprodIsoProd_hom, biprod.inl_desc, ← ModuleCat.ofHom_comp,
      deRhamComplex.homologyMap_map]
    apply ModuleCat.hom_ext
    ext p
    simp [mayerVietorisCoverJ_apply]
  · rw [reassoc_of% ModuleCat.inr_comp_biprodIsoProd_hom, biprod.inr_desc, ← ModuleCat.ofHom_comp]
    have hneg : HomologicalComplex.homologyMap (-deRhamComplex.map (I := I) (I' := I)
        (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion _)) k =
        -ModuleCat.ofHom (deRhamCohomology.map (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion _) k) := by
      rw [HomologicalComplex.homologyMap_neg, deRhamComplex.homologyMap_map]
    rw [hneg]
    apply ModuleCat.hom_ext
    ext p
    simp [mayerVietorisCoverJ_apply]

end ComplexAndCohomology2

private theorem moduleCat_eqToHom_heq {A B : ModuleCat ℝ} (h : A = B) (x : A) :
    HEq ((eqToHom h) x) x := by
  subst h; simp

private theorem moduleCat_eqToHom_inj {A B : ModuleCat ℝ} (h : A = B) {x y : A}
    (hxy : (eqToHom h) x = (eqToHom h) y) : x = y := by
  subst h; simpa using hxy

private theorem homologyMap_eqToHom {C₁ C₂ : CochainComplex (ModuleCat ℝ) ℕ}
    (h : C₁ = C₂) (m : ℕ) :
    HomologicalComplex.homologyMap (eqToHom h) m =
      eqToHom (congrArg (fun C : CochainComplex (ModuleCat ℝ) ℕ ↦ C.homology m) h) := by
  subst h; simp

section ComplexAndCohomologyInf

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Theorem 3.1 (Short Exact Sequence of de Rham Complexes)**: on a Hausdorff σ-compact
finite-dimensional smooth manifold covered by open sets `U ⊔ V = ⊤`, the Mayer–Vietoris sequence of
de Rham complexes `0 ⟶ Ω*(M) ⟶ Ω*(U) ⊞ Ω*(V) ⟶ Ω*(U ∩ V) ⟶ 0` is short exact. -/
theorem thm_3_1_mayer_vietoris_shortExact (U V : Opens M) (hUV : U ⊔ V = ⊤) :
    (mayerVietorisShortComplexOnCover I U V).ShortExact := by
  exact HomologicalComplex.moduleCat_shortExact_biprod _
    (fun k ↦ deRhamComplexXIso I k) (fun k ↦ deRhamComplexXIso I k)
    (fun k ↦ deRhamComplexXIso I k) (fun k ↦ deRhamComplexXIso I k) _ _ _
    (fun k ↦ -SmoothForm.mpullback (k := k) (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
      (contMDiff_inclusion _))
    (fun k ↦ deRhamComplex.map_f _ _ k) (fun k ↦ deRhamComplex.map_f _ _ k)
    (fun k ↦ deRhamComplex.map_f _ _ k)
    (fun k ↦ by
      rw [HomologicalComplex.neg_f_apply, Preadditive.neg_comp, deRhamComplex.map_f,
        ← Preadditive.comp_neg]
      ext x
      simp)
    (fun k ↦ mayerVietoris_part2_exact I hUV k)
    (fun k ↦ mayerVietoris_part1_injective I hUV k)
    (fun k ↦ mayerVietoris_part3_surjective I U V k)

/-- The Mayer–Vietoris connecting homomorphism `δ : H^k(U ∩ V) → H^{k+1}(M)` for a cover
`U ⊔ V = ⊤`. -/
def mayerVietorisCoverδ (U V : Opens M) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    deRhamCohomology I (U ⊓ V : Opens M) k →ₗ[ℝ] deRhamCohomology I M (k + 1) :=
  (zigzagDelta (mayerVietorisShortComplexOnCover I U V)
    (thm_3_1_mayer_vietoris_shortExact I U V hUV) k).hom

/-- Unapplied definitional equation for `mayerVietorisCoverδ`. -/
theorem mayerVietorisCoverδ_def (U V : Opens M) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    mayerVietorisCoverδ I U V hUV k =
      (zigzagDelta (mayerVietorisShortComplexOnCover I U V)
        (thm_3_1_mayer_vietoris_shortExact I U V hUV) k).hom := by
  rfl

/-- Compatibility between `mayerVietorisCoverδ` on `M` and `TauCeti.deRhamCohomology.mayerVietorisδ`
on `U ⊔ V` via `Diffeomorph.ofTop (U ⊔ V) hUV`. -/
theorem mayerVietorisCoverδ_eq_map_ofTop_mayerVietorisδ (U V : Opens M) (hUV : U ⊔ V = ⊤)
    (k : ℕ) (c : deRhamCohomology I (U ⊓ V : Opens M) k) :
    mayerVietorisCoverδ I U V hUV k c =
      deRhamCohomology.map (Diffeomorph.ofTop (U ⊔ V) hUV).symm
        (Diffeomorph.ofTop (U ⊔ V) hUV).symm.contMDiff (k + 1)
        (TauCeti.deRhamCohomology.mayerVietorisδ I U V k c) := by
  let e : (U ⊔ V : Opens M) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop (U ⊔ V) hUV
  have hU : (e : (U ⊔ V : Opens M) → M) ∘ Opens.inclusion le_sup_left = Subtype.val := by
    dsimp [e]; rw [Diffeomorph.coe_ofTop]; rfl
  have hV : (e : (U ⊔ V : Opens M) → M) ∘ Opens.inclusion le_sup_right = Subtype.val := by
    dsimp [e]; rw [Diffeomorph.coe_ofTop]; rfl
  let hX1c : (mayerVietorisShortComplexOnCover I U V).X₁ = deRhamComplex I M := rfl
  let hX2c : (mayerVietorisShortComplexOnCover I U V).X₂ =
      (deRhamComplex I U ⊞ deRhamComplex I V) := rfl
  let hX3c : (mayerVietorisShortComplexOnCover I U V).X₃ =
      deRhamComplex I (U ⊓ V : Opens M) := rfl
  let hX1t : (TauCeti.mayerVietorisShortComplex I U V).X₁ =
      deRhamComplex I (U ⊔ V : Opens M) :=
    TauCeti.mayerVietorisShortComplex_X₁ U V
  let hX2t : (TauCeti.mayerVietorisShortComplex I U V).X₂ =
      (deRhamComplex I U ⊞ deRhamComplex I V) :=
    TauCeti.mayerVietorisShortComplex_X₂ U V
  let hX3t : (TauCeti.mayerVietorisShortComplex I U V).X₃ =
      deRhamComplex I (U ⊓ V : Opens M) :=
    TauCeti.mayerVietorisShortComplex_X₃ U V
  have hfc : (mayerVietorisShortComplexOnCover I U V).f =
      eqToHom hX1c ≫
        biprod.lift
          (deRhamComplex.map (I := I) (I' := I) (Subtype.val : U → M) contMDiff_subtype_val)
          (deRhamComplex.map (I := I) (I' := I) (Subtype.val : V → M) contMDiff_subtype_val) ≫
        eqToHom hX2c.symm :=
    (conj_eqToHom_iff_heq _ _ hX1c hX2c).mpr HEq.rfl
  have hgc : (mayerVietorisShortComplexOnCover I U V).g =
      eqToHom hX2c ≫
        biprod.desc
          (deRhamComplex.map (I := I) (I' := I)
            (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) (contMDiff_inclusion _))
          (-deRhamComplex.map (I := I) (I' := I)
            (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion _)) ≫
        eqToHom hX3c.symm :=
    (conj_eqToHom_iff_heq _ _ hX2c hX3c).mpr HEq.rfl
  have hft : (TauCeti.mayerVietorisShortComplex I U V).f =
      eqToHom hX1t ≫
        biprod.lift
          (deRhamComplex.map (I := I) (I' := I)
            (Opens.inclusion (le_sup_left : U ≤ U ⊔ V)) (contMDiff_inclusion _))
          (deRhamComplex.map (I := I) (I' := I)
            (Opens.inclusion (le_sup_right : V ≤ U ⊔ V)) (contMDiff_inclusion _)) ≫
        eqToHom hX2t.symm :=
    (conj_eqToHom_iff_heq _ _ hX1t hX2t).mpr (heq_of_eq (TauCeti.mayerVietorisShortComplex_f U V))
  have hgt : (TauCeti.mayerVietorisShortComplex I U V).g =
      eqToHom hX2t ≫
        biprod.desc
          (deRhamComplex.map (I := I) (I' := I)
            (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) (contMDiff_inclusion _))
          (-deRhamComplex.map (I := I) (I' := I)
            (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion _)) ≫
        eqToHom hX3t.symm :=
    (conj_eqToHom_iff_heq _ _ hX2t hX3t).mpr (heq_of_eq (TauCeti.mayerVietorisShortComplex_g U V))
  let φ : mayerVietorisShortComplexOnCover I U V ⟶ TauCeti.mayerVietorisShortComplex I U V :=
    ShortComplex.homMk
      (eqToHom hX1c ≫ deRhamComplex.map (e : (U ⊔ V : Opens M) → M) e.contMDiff ≫ eqToHom hX1t.symm)
      (eqToHom (hX2c.trans hX2t.symm)) (eqToHom (hX3c.trans hX3t.symm))
      (by
        rw [hft, hfc]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have hcomp : deRhamComplex.map (e : (U ⊔ V : Opens M) → M) e.contMDiff ≫
            biprod.lift
              (deRhamComplex.map (I := I) (I' := I)
                (Opens.inclusion (le_sup_left : U ≤ U ⊔ V)) (contMDiff_inclusion _))
              (deRhamComplex.map (I := I) (I' := I)
                (Opens.inclusion (le_sup_right : V ≤ U ⊔ V)) (contMDiff_inclusion _)) =
            biprod.lift
              (deRhamComplex.map (I := I) (I' := I)
                (Subtype.val : U → M) contMDiff_subtype_val)
              (deRhamComplex.map (I := I) (I' := I)
                (Subtype.val : V → M) contMDiff_subtype_val) := by
          apply biprod.hom_ext
          · simp only [Category.assoc, biprod.lift_fst, ← deRhamComplex.map_comp, hU]
          · simp only [Category.assoc, biprod.lift_snd, ← deRhamComplex.map_comp, hV]
        rw [← Category.assoc _ _ (eqToHom hX2t.symm), hcomp]
        simp only [eqToHom_trans])
      (by
        rw [hgt, hgc]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans])
  have hnat := HomologicalComplex.HomologySequence.δ_naturality φ
    (thm_3_1_mayer_vietoris_shortExact I U V hUV)
    (TauCeti.mayerVietorisShortComplex_shortExact (I := I) U V) k (k + 1) rfl
  let H (m : ℕ) (C : CochainComplex (ModuleCat ℝ) ℕ) : ModuleCat ℝ := C.homology m
  let h1c : H (k + 1) (mayerVietorisShortComplexOnCover I U V).X₁ =
      ModuleCat.of ℝ (deRhamCohomology I M (k + 1)) := rfl
  let h1t : H (k + 1) (TauCeti.mayerVietorisShortComplex I U V).X₁ =
      ModuleCat.of ℝ (deRhamCohomology I (U ⊔ V : Opens M) (k + 1)) :=
    congrArg (H (k + 1)) hX1t
  let h3c : H k (mayerVietorisShortComplexOnCover I U V).X₃ =
      ModuleCat.of ℝ (deRhamCohomology I (U ⊓ V : Opens M) k) := rfl
  let h3t : H k (TauCeti.mayerVietorisShortComplex I U V).X₃ =
      ModuleCat.of ℝ (deRhamCohomology I (U ⊓ V : Opens M) k) :=
    congrArg (H k) hX3t
  have hδ_tau :
      (TauCeti.mayerVietorisShortComplex_shortExact (I := I) U V).δ k (k + 1) rfl =
        eqToHom h3t ≫
        ModuleCat.ofHom (TauCeti.deRhamCohomology.mayerVietorisδ I U V k) ≫
        eqToHom h1t.symm :=
    (conj_eqToHom_iff_heq _ _ h3t h1t).mpr
      (heq_of_eq (TauCeti.deRhamCohomology.ofHom_mayerVietorisδ U V k).symm)
  have hτ1 : HomologicalComplex.homologyMap φ.τ₁ (k + 1) =
      eqToHom h1c ≫
        ModuleCat.ofHom (deRhamCohomology.map (e : (U ⊔ V : Opens M) → M) e.contMDiff (k + 1)) ≫
        eqToHom h1t.symm := by
    have hφ1 : φ.τ₁ =
        eqToHom hX1c ≫ deRhamComplex.map (e : (U ⊔ V : Opens M) → M) e.contMDiff ≫
          eqToHom hX1t.symm := rfl
    rw [hφ1, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
      homologyMap_eqToHom, homologyMap_eqToHom, deRhamComplex.homologyMap_map]
  have hτ3 : HomologicalComplex.homologyMap φ.τ₃ k =
      eqToHom (h3c.trans h3t.symm) := by
    have hφ3 : φ.τ₃ = eqToHom (hX3c.trans hX3t.symm) := rfl
    rw [hφ3, homologyMap_eqToHom]
  let c' : (mayerVietorisShortComplexOnCover I U V).X₃.homology k := c
  have h0 := ConcreteCategory.congr_hom hnat c'
  rw [hτ1, hτ3, hδ_tau] at h0
  simp only [ModuleCat.comp_apply] at h0
  have hc' : (eqToHom h3t) ((eqToHom (h3c.trans h3t.symm)) c') = c :=
    eq_of_heq ((moduleCat_eqToHom_heq h3t _).trans (moduleCat_eqToHom_heq _ c'))
  have hδ' : (eqToHom h1c)
      (((thm_3_1_mayer_vietoris_shortExact I U V hUV).δ k (k + 1) rfl) c') =
      mayerVietorisCoverδ I U V hUV k c :=
    eq_of_heq (moduleCat_eqToHom_heq _ _)
  rw [hc', hδ'] at h0
  replace h0 := moduleCat_eqToHom_inj h1t.symm h0
  rw [ModuleCat.ofHom_apply, ModuleCat.ofHom_apply] at h0
  have hid := congrArg (deRhamCohomology.map e.symm e.symm.contMDiff (k + 1)) h0
  have hcomp : (deRhamCohomology.map e.symm e.symm.contMDiff (k + 1)).comp
      (deRhamCohomology.map (e : (U ⊔ V : Opens M) → M) e.contMDiff (k + 1)) =
      LinearMap.id := by
    rw [← deRhamCohomology.map_comp]
    convert deRhamCohomology.map_id (k + 1)
    exact funext e.apply_symm_apply
  rw [← LinearMap.comp_apply, hcomp, LinearMap.id_apply] at hid
  exact hid

/-- **Theorem 3.1 (Degree-Zero Injectivity)**: `i* : H⁰(M) → H⁰(U) × H⁰(V)` is injective. -/
theorem thm_3_1_mayer_vietoris_zero_injective (U V : Opens M) (hUV : U ⊔ V = ⊤) :
    Function.Injective (mayerVietorisCoverI I U V 0) := by
  have hinj := (lemma_4_1_zigzag_lemma (mayerVietorisShortComplexOnCover I U V)
    (thm_3_1_mayer_vietoris_shortExact I U V hUV)).1
  let e : ((mayerVietorisShortComplexOnCover I U V).X₂.homology 0) ≃ₗ[ℝ]
      deRhamCohomology I U 0 × deRhamCohomology I V 0 :=
    (HomologicalComplex.homologyBiprodIso (deRhamComplex I U) (deRhamComplex I V) 0 ≪≫
      ModuleCat.biprodIsoProd _ _).toLinearEquiv
  have hfun : mayerVietorisCoverI I U V 0 =
      e.toLinearMap.comp
        ((HomologicalComplex.homologyMap (mayerVietorisShortComplexOnCover I U V).f 0).hom) := by
    ext1 c
    exact (ConcreteCategory.congr_hom (homologyMap_coverF_eq I U V 0) c).symm
  rw [hfun]
  exact e.injective.comp hinj

/-- **Theorem 3.1 (Mayer–Vietoris Long Exact Sequence in Cohomology)**: for an open cover
`U ⊔ V = ⊤` of a Hausdorff σ-compact finite-dimensional smooth manifold `M`,
`0 → H⁰(M) →[i*] H⁰(U) × H⁰(V) →[j*] H⁰(U ∩ V) →[δ] H¹(M) → ⋯` is exact at every degree `k : ℕ`.
-/
theorem thm_3_1_mayer_vietoris_longExact (U V : Opens M) (hUV : U ⊔ V = ⊤) :
    Function.Injective (mayerVietorisCoverI I U V 0) ∧
      ∀ k : ℕ,
        Function.Exact (mayerVietorisCoverI I U V k) (mayerVietorisCoverJ I U V k) ∧
        Function.Exact (mayerVietorisCoverJ I U V k) (mayerVietorisCoverδ I U V hUV k) ∧
        Function.Exact (mayerVietorisCoverδ I U V hUV k) (mayerVietorisCoverI I U V (k + 1)) := by
  refine ⟨thm_3_1_mayer_vietoris_zero_injective I U V hUV, fun k ↦ ?_⟩
  have hzig := (lemma_4_1_zigzag_lemma (mayerVietorisShortComplexOnCover I U V)
    (thm_3_1_mayer_vietoris_shortExact I U V hUV)).2
  let e (m : ℕ) : ((mayerVietorisShortComplexOnCover I U V).X₂.homology m) ≃ₗ[ℝ]
      deRhamCohomology I U m × deRhamCohomology I V m :=
    (HomologicalComplex.homologyBiprodIso (deRhamComplex I U) (deRhamComplex I V) m ≪≫
      ModuleCat.biprodIsoProd _ _).toLinearEquiv
  have hf (m : ℕ) (c : deRhamCohomology I M m) :
      mayerVietorisCoverI I U V m c =
        e m ((HomologicalComplex.homologyMap
          (mayerVietorisShortComplexOnCover I U V).f m).hom c) :=
    (ConcreteCategory.congr_hom (homologyMap_coverF_eq I U V m) c).symm
  have hg (m : ℕ) (w : (mayerVietorisShortComplexOnCover I U V).X₂.homology m) :
      mayerVietorisCoverJ I U V m (e m w) =
        (HomologicalComplex.homologyMap (mayerVietorisShortComplexOnCover I U V).g m).hom w :=
    ConcreteCategory.congr_hom (homologyMap_coverG_eq I U V m) w
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hx₂, -, -⟩ := hzig k
    intro y
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hy' : (HomologicalComplex.homologyMap
          (mayerVietorisShortComplexOnCover I U V).g k).hom ((e k).symm y) = 0 := by
        rw [← hg k, LinearEquiv.apply_symm_apply]; exact hy
      obtain ⟨x, hx⟩ := (hx₂ ((e k).symm y)).mp hy'
      refine ⟨x, ?_⟩
      rw [hf k x, hx, LinearEquiv.apply_symm_apply]
    · rw [← hx, hf k x, hg k]
      exact (hx₂ _).mpr ⟨x, rfl⟩
  · obtain ⟨-, hx₃, -⟩ := hzig k
    intro z
    refine ⟨fun hz ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · have hz' : (zigzagDelta (mayerVietorisShortComplexOnCover I U V)
          (thm_3_1_mayer_vietoris_shortExact I U V hUV) k).hom z = 0 := hz
      obtain ⟨y, hy⟩ := (hx₃ z).mp hz'
      refine ⟨e k y, ?_⟩
      rw [hg k y]
      exact hy
    · rw [← hp, ← LinearEquiv.apply_symm_apply (e k) p, hg k ((e k).symm p)]
      exact (hx₃ _).mpr ⟨(e k).symm p, rfl⟩
  · obtain ⟨-, -, hx₁⟩ := hzig k
    intro c
    refine ⟨fun hc ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · have hc' : (HomologicalComplex.homologyMap
          (mayerVietorisShortComplexOnCover I U V).f (k + 1)).hom c = 0 := by
        apply (e (k + 1)).injective
        rw [← hf (k + 1) c, map_zero]
        exact hc
      exact (hx₁ c).mp hc'
    · rw [← hz, hf (k + 1)]
      have h0 : (HomologicalComplex.homologyMap
          (mayerVietorisShortComplexOnCover I U V).f (k + 1)).hom
          ((zigzagDelta (mayerVietorisShortComplexOnCover I U V)
            (thm_3_1_mayer_vietoris_shortExact I U V hUV) k).hom z) = 0 :=
        (hx₁ _).mpr ⟨z, rfl⟩
      have h0' : (HomologicalComplex.homologyMap
          (mayerVietorisShortComplexOnCover I U V).f (k + 1)).hom
          (mayerVietorisCoverδ I U V hUV k z) = 0 := h0
      rw [h0', map_zero]

end ComplexAndCohomologyInf

end MayerVietoris

/-! ### Example: De Rham Cohomology of the Circle `S¹` -/

section CircleExample

attribute [local instance] finrank_real_complex_fact'

/-- The open arc `U = S¹ \ {-1}` of the unit circle. -/
def circleOpenArcPos : Opens Circle :=
  ⟨{(-1 : Circle)}ᶜ, isOpen_compl_singleton⟩

/-- The open arc `V = S¹ \ {1}` of the unit circle. -/
def circleOpenArcNeg : Opens Circle :=
  ⟨{(1 : Circle)}ᶜ, isOpen_compl_singleton⟩

/-- The two open arcs `U` and `V` cover the circle (`U ⊔ V = ⊤`). -/
theorem circleOpenArcPos_sup_circleOpenArcNeg : circleOpenArcPos ⊔ circleOpenArcNeg = ⊤ := by
  ext z
  simp only [circleOpenArcPos, circleOpenArcNeg, Opens.coe_sup, Opens.coe_top, Set.mem_union,
    Set.mem_univ, iff_true]
  by_cases hz : z = -1
  · right
    rw [hz]
    intro h
    have hc := congrArg (fun w : Circle ↦ (w : ℂ)) h
    norm_num at hc
  · exact Or.inl hz

private def euclideanSpaceFinOneDiffeomorphReal :
    EuclideanSpace ℝ (Fin 1) ≃ₘ⟮𝓡 1, 𝓘(ℝ, ℝ)⟯ ℝ :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toDiffeomorph

/-- The open arc `U = S¹ \ {-1}` is `C^∞` diffeomorphic to `ℝ`. -/
def circleOpenArcPosDiffeomorphReal : ↥circleOpenArcPos ≃ₘ⟮𝓡 1, 𝓘(ℝ, ℝ)⟯ ℝ :=
  (TauCeti.stereographicDiffeomorph (-1 : Metric.sphere (0 : ℂ) 1)).trans
    euclideanSpaceFinOneDiffeomorphReal

/-- The open arc `V = S¹ \ {1}` is `C^∞` diffeomorphic to `ℝ`. -/
def circleOpenArcNegDiffeomorphReal : ↥circleOpenArcNeg ≃ₘ⟮𝓡 1, 𝓘(ℝ, ℝ)⟯ ℝ :=
  (TauCeti.stereographicDiffeomorph (1 : Metric.sphere (0 : ℂ) 1)).trans
    euclideanSpaceFinOneDiffeomorphReal

private def openInterDiffeomorphPunctured :
    ↥(circleOpenArcPos ⊓ circleOpenArcNeg) ≃ₘ⟮𝓡 1, 𝓡 1⟯
      (⟨{(-1 : Metric.sphere (0 : ℂ) 1)}ᶜ ∩ {-(-1 : Metric.sphere (0 : ℂ) 1)}ᶜ,
        isOpen_compl_singleton.inter isOpen_compl_singleton⟩ :
          Opens (Metric.sphere (0 : ℂ) 1)) where
  toFun x :=
    let z : Metric.sphere (0 : ℂ) 1 := x.1
    ⟨z, ⟨fun h ↦ x.2.1 (Set.mem_singleton_iff.mpr (Subtype.ext (by
      have hz := Set.mem_singleton_iff.mp h
      simpa [z] using congrArg Subtype.val hz))),
      fun h ↦ x.2.2 (Set.mem_singleton_iff.mpr (Subtype.ext (by
        have hz := Set.mem_singleton_iff.mp h
        rw [neg_neg] at hz
        simpa [z] using congrArg Subtype.val hz)))⟩⟩
  invFun y :=
    let z : Circle := y.1
    ⟨z, ⟨fun h ↦ y.2.1 (Set.mem_singleton_iff.mpr (Subtype.ext (by
      have hz := Set.mem_singleton_iff.mp h
      simpa [z] using congrArg Subtype.val hz))),
      fun h ↦ y.2.2 (Set.mem_singleton_iff.mpr (Subtype.ext (by
        have hz := Set.mem_singleton_iff.mp h
        simpa [z, neg_neg] using congrArg Subtype.val hz)))⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val

private def puncturedEuclideanFinOneDiffeomorphPuncturedReal :
    (⟨{(0 : EuclideanSpace ℝ (Fin 1))}ᶜ, isOpen_compl_singleton⟩ :
        Opens (EuclideanSpace ℝ (Fin 1))) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)), 𝓘(ℝ, ℝ)⟯
      (⟨{(0 : ℝ)}ᶜ, isOpen_compl_singleton⟩ : Opens ℝ) where
  toFun x := ⟨euclideanSpaceFinOneDiffeomorphReal x.1, fun h ↦ x.2 (by
    apply euclideanSpaceFinOneDiffeomorphReal.injective
    simpa [euclideanSpaceFinOneDiffeomorphReal] using h)⟩
  invFun y := ⟨euclideanSpaceFinOneDiffeomorphReal.symm y.1, fun h ↦ y.2 (by
    have hy : y.1 = euclideanSpaceFinOneDiffeomorphReal
        (euclideanSpaceFinOneDiffeomorphReal.symm y.1) :=
      (euclideanSpaceFinOneDiffeomorphReal.apply_symm_apply y.1).symm
    rw [hy, h]
    simp [euclideanSpaceFinOneDiffeomorphReal])⟩
  left_inv x := Subtype.ext (euclideanSpaceFinOneDiffeomorphReal.symm_apply_apply x.1)
  right_inv y := Subtype.ext (euclideanSpaceFinOneDiffeomorphReal.apply_symm_apply y.1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    (euclideanSpaceFinOneDiffeomorphReal.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp
    (euclideanSpaceFinOneDiffeomorphReal.symm.contMDiff.comp contMDiff_subtype_val)

private def puncturedRealDiffeomorphSigma :
    (⟨{(0 : ℝ)}ᶜ, isOpen_compl_singleton⟩ : Opens ℝ) ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ (Σ _ : Bool, ℝ) where
  toFun x := if 0 < (x : ℝ) then ⟨true, Real.log (x : ℝ)⟩ else ⟨false, Real.log (-(x : ℝ))⟩
  invFun p := match p with
    | ⟨true, t⟩ => ⟨Real.exp t, ne_of_gt (Real.exp_pos t)⟩
    | ⟨false, t⟩ => ⟨-Real.exp t, neg_ne_zero.mpr (ne_of_gt (Real.exp_pos t))⟩
  left_inv x := by
    have hx : (x : ℝ) ≠ 0 := x.2
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hnot : ¬ (0 < (x : ℝ)) := not_lt_of_gt hlt
      simp only [hnot, ↓reduceIte]
      apply Subtype.ext
      dsimp only
      rw [Real.exp_log (neg_pos.mpr hlt), neg_neg]
    · simp only [hgt, ↓reduceIte]
      exact Subtype.ext (Real.exp_log hgt)
  right_inv p := by
    rcases p with ⟨b, t⟩
    cases b with
    | false =>
      have hnot : ¬ (0 < -Real.exp t) := not_lt_of_gt (neg_lt_zero.mpr (Real.exp_pos t))
      simp [hnot, Real.log_exp]
    | true =>
      simp [Real.exp_pos t, Real.log_exp]
  contMDiff_toFun x := by
    have hx : (x : ℝ) ≠ 0 := x.2
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hne : -(x : ℝ) ≠ 0 := neg_ne_zero.mpr hx
      have hsub : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
          (fun y : (⟨{(0 : ℝ)}ᶜ, isOpen_compl_singleton⟩ : Opens ℝ) ↦
            (⟨false, Real.log (-(y : ℝ))⟩ : Σ _ : Bool, ℝ)) x :=
        ((TauCeti.contMDiff_sigmaMk (M := fun _ : Bool ↦ ℝ) false).contMDiffAt).comp x
          (((Real.contDiffAt_log.mpr hne).comp (x : ℝ)
            contDiff_neg.contDiffAt).contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt)
      have hev : (fun y : (⟨{(0 : ℝ)}ᶜ, isOpen_compl_singleton⟩ : Opens ℝ) ↦
            if 0 < (y : ℝ) then (⟨true, Real.log (y : ℝ)⟩ : Σ _ : Bool, ℝ)
            else ⟨false, Real.log (-(y : ℝ))⟩) =ᶠ[𝓝 x]
          fun y ↦ ⟨false, Real.log (-(y : ℝ))⟩ :=
        Filter.Eventually.mono
          ((isOpen_lt continuous_subtype_val continuous_const).mem_nhds hlt)
          fun y (hy : (y : ℝ) < 0) ↦ by simp [not_lt_of_gt hy]
      exact hsub.congr_of_eventuallyEq hev
    · have hsub : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
          (fun y : (⟨{(0 : ℝ)}ᶜ, isOpen_compl_singleton⟩ : Opens ℝ) ↦
            (⟨true, Real.log (y : ℝ)⟩ : Σ _ : Bool, ℝ)) x :=
        ((TauCeti.contMDiff_sigmaMk (M := fun _ : Bool ↦ ℝ) true).contMDiffAt).comp x
          ((Real.contDiffAt_log.mpr hx).contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt)
      have hev : (fun y : (⟨{(0 : ℝ)}ᶜ, isOpen_compl_singleton⟩ : Opens ℝ) ↦
            if 0 < (y : ℝ) then (⟨true, Real.log (y : ℝ)⟩ : Σ _ : Bool, ℝ)
            else ⟨false, Real.log (-(y : ℝ))⟩) =ᶠ[𝓝 x]
          fun y ↦ ⟨true, Real.log (y : ℝ)⟩ :=
        Filter.Eventually.mono
          ((isOpen_lt continuous_const continuous_subtype_val).mem_nhds hgt)
          fun y (hy : 0 < (y : ℝ)) ↦ by simp [hy]
      exact hsub.congr_of_eventuallyEq hev
  contMDiff_invFun := by
    refine contMDiff_sigma_iff.mpr fun b ↦ ?_
    cases b with
    | false =>
      exact (ContMDiff.subtypeVal_comp_iff _ _).mp Real.contDiff_exp.neg.contMDiff
    | true =>
      exact (ContMDiff.subtypeVal_comp_iff _ _).mp Real.contDiff_exp.contMDiff

/-- The intersection `U ∩ V = S¹ \ {-1, 1}` is `C^∞` diffeomorphic to the disjoint union
`ℝ ∐ ℝ` (`Σ _ : Bool, ℝ`). -/
def circleOpenArcInterDiffeomorphSigma :
    ↥(circleOpenArcPos ⊓ circleOpenArcNeg) ≃ₘ⟮𝓡 1, 𝓘(ℝ, ℝ)⟯ (Σ _ : Bool, ℝ) :=
  ((openInterDiffeomorphPunctured.trans
    (TauCeti.stereographicPuncturedDiffeomorph (-1 : Metric.sphere (0 : ℂ) 1))).trans
    puncturedEuclideanFinOneDiffeomorphPuncturedReal).trans
    puncturedRealDiffeomorphSigma

/-- Cohomology of the open arc `U`: `H^k(U) ≃ₗ[ℝ] H^k(ℝ)`. -/
def circleOpenArcPos_cohomology (k : ℕ) :
    deRhamCohomology (𝓡 1) ↥circleOpenArcPos k ≃ₗ[ℝ] deRhamCohomology 𝓘(ℝ, ℝ) ℝ k :=
  (deRhamCohomology.equivOfDiffeomorph circleOpenArcPosDiffeomorphReal k).symm

/-- Cohomology of the open arc `V`: `H^k(V) ≃ₗ[ℝ] H^k(ℝ)`. -/
def circleOpenArcNeg_cohomology (k : ℕ) :
    deRhamCohomology (𝓡 1) ↥circleOpenArcNeg k ≃ₗ[ℝ] deRhamCohomology 𝓘(ℝ, ℝ) ℝ k :=
  (deRhamCohomology.equivOfDiffeomorph circleOpenArcNegDiffeomorphReal k).symm

/-- Cohomology of the intersection `U ∩ V`: `H^k(U ∩ V) ≃ₗ[ℝ] H^k(ℝ) × H^k(ℝ)`. -/
def circleOpenArcInter_cohomology (k : ℕ) :
    deRhamCohomology (𝓡 1) ↥(circleOpenArcPos ⊓ circleOpenArcNeg) k ≃ₗ[ℝ]
      deRhamCohomology 𝓘(ℝ, ℝ) ℝ k × deRhamCohomology 𝓘(ℝ, ℝ) ℝ k :=
  ((deRhamCohomology.equivOfDiffeomorph circleOpenArcInterDiffeomorphSigma k).symm ≪≫ₗ
    Manifold.DeRham.deRhamCohomologySigmaEquiv (fun _ : Bool ↦ ℝ) k) ≪≫ₗ
    { toFun := fun f ↦ (f true, f false)
      invFun := fun p b ↦ Bool.rec p.2 p.1 b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ funext fun b ↦ by cases b <;> rfl
      right_inv := fun _ ↦ rfl }

private def connectedDegreeZeroEquiv {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M] [ConnectedSpace M] :
    deRhamCohomology I M 0 ≃ₗ[ℝ] ℝ :=
  (LinearEquiv.ofBijective (deRhamCohomology.const I M)
    ⟨deRhamCohomology.const_injective,
      fun c ↦ (deRhamCohomology.exists_eq_const c).imp fun _ h ↦ h.symm⟩).symm

/-- **Rank-nullity Euler characteristic for a 4-term exact sequence**: if
`0 → A →[f] B →[g] C →[h] D → 0` is an exact sequence of finite-dimensional vector spaces, then
`dim A - dim B + dim C - dim D = 0` (equivalently `dim B + dim D = dim A + dim C`). -/
theorem exact4_euler_finrank {k A B C D : Type*} [DivisionRing k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    [FiniteDimensional k B] [FiniteDimensional k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : C →ₗ[k] D)
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) (hh : Function.Surjective h) :
    Module.finrank k B + Module.finrank k D = Module.finrank k A + Module.finrank k C ∧
      (Module.finrank k A : ℤ) - Module.finrank k B + Module.finrank k C -
        Module.finrank k D = 0 := by
  have hA : Module.finrank k A = Module.finrank k (LinearMap.range f) :=
    (LinearMap.finrank_range_of_inj hf).symm
  have hB : Module.finrank k B =
      Module.finrank k (LinearMap.range f) + Module.finrank k (LinearMap.range g) :=
    f.finrank_eq_finrank_range_add_finrank_range_of_exact g hfg
  have hC : Module.finrank k C =
      Module.finrank k (LinearMap.range g) + Module.finrank k (LinearMap.range h) :=
    g.finrank_eq_finrank_range_add_finrank_range_of_exact h hgh
  have hD : Module.finrank k D = Module.finrank k (LinearMap.range h) := by
    rw [LinearMap.range_eq_top.mpr hh, finrank_top]
  omega

private theorem circle_mayerVietorisCoverδ_surjective :
    Function.Surjective (mayerVietorisCoverδ (𝓡 1) circleOpenArcPos circleOpenArcNeg
      circleOpenArcPos_sup_circleOpenArcNeg 0) := by
  have h0 := (thm_3_1_mayer_vietoris_longExact (𝓡 1) circleOpenArcPos circleOpenArcNeg
    circleOpenArcPos_sup_circleOpenArcNeg).2 0
  have hR1 : Subsingleton (deRhamCohomology 𝓘(ℝ, ℝ) ℝ 1) :=
    TauCeti.subsingleton_deRhamCohomology_normedSpace ℝ 0
  have hU1 : Subsingleton (deRhamCohomology (𝓡 1) ↥circleOpenArcPos 1) :=
    (circleOpenArcPos_cohomology 1).toEquiv.subsingleton_congr.mpr hR1
  have hV1 : Subsingleton (deRhamCohomology (𝓡 1) ↥circleOpenArcNeg 1) :=
    (circleOpenArcNeg_cohomology 1).toEquiv.subsingleton_congr.mpr hR1
  exact fun y ↦ (h0.2.2 y).mp (Subsingleton.elim _ 0)

/-- The first de Rham cohomology `H¹(S¹)` is finite-dimensional, as a quotient of
`H⁰(U ∩ V) ≃ ℝ ⊕ ℝ` via the connecting map `δ`. -/
theorem finite_deRhamCohomology_circle_one :
    Module.Finite ℝ (deRhamCohomology (𝓡 1) Circle 1) := by
  have hfin : Module.Finite ℝ (deRhamCohomology (𝓡 1) ↥(circleOpenArcPos ⊓ circleOpenArcNeg) 0) :=
    ((circleOpenArcInter_cohomology 0).trans
      (LinearEquiv.prodCongr (connectedDegreeZeroEquiv 𝓘(ℝ, ℝ) ℝ)
        (connectedDegreeZeroEquiv 𝓘(ℝ, ℝ) ℝ))).symm.finiteDimensional
  exact Module.Finite.of_surjective _ circle_mayerVietorisCoverδ_surjective

/-- The first de Rham cohomology `H¹(S¹)` has dimension `1`, computed from the exact sequence
`0 → H⁰(S¹) → H⁰(U) × H⁰(V) → H⁰(U ∩ V) → H¹(S¹) → 0`. -/
theorem finrank_deRhamCohomology_circle_one :
    Module.finrank ℝ (deRhamCohomology (𝓡 1) Circle 1) = 1 := by
  have hLES := thm_3_1_mayer_vietoris_longExact (𝓡 1) circleOpenArcPos circleOpenArcNeg
    circleOpenArcPos_sup_circleOpenArcNeg
  have h0 := hLES.2 0
  have hfinR0 : Module.Finite ℝ (deRhamCohomology 𝓘(ℝ, ℝ) ℝ 0) :=
    (connectedDegreeZeroEquiv 𝓘(ℝ, ℝ) ℝ).symm.finiteDimensional
  have hfinU0 : Module.Finite ℝ (deRhamCohomology (𝓡 1) ↥circleOpenArcPos 0) :=
    ((circleOpenArcPos_cohomology 0).trans
      (connectedDegreeZeroEquiv 𝓘(ℝ, ℝ) ℝ)).symm.finiteDimensional
  have hfinV0 : Module.Finite ℝ (deRhamCohomology (𝓡 1) ↥circleOpenArcNeg 0) :=
    ((circleOpenArcNeg_cohomology 0).trans
      (connectedDegreeZeroEquiv 𝓘(ℝ, ℝ) ℝ)).symm.finiteDimensional
  have hfinUV0 : Module.Finite ℝ
      (deRhamCohomology (𝓡 1) ↥(circleOpenArcPos ⊓ circleOpenArcNeg) 0) :=
    ((circleOpenArcInter_cohomology 0).trans
      (LinearEquiv.prodCongr (connectedDegreeZeroEquiv 𝓘(ℝ, ℝ) ℝ)
        (connectedDegreeZeroEquiv 𝓘(ℝ, ℝ) ℝ))).symm.finiteDimensional
  have heuler := (exact4_euler_finrank
    (mayerVietorisCoverI (𝓡 1) circleOpenArcPos circleOpenArcNeg 0)
    (mayerVietorisCoverJ (𝓡 1) circleOpenArcPos circleOpenArcNeg 0)
    (mayerVietorisCoverδ (𝓡 1) circleOpenArcPos circleOpenArcNeg
      circleOpenArcPos_sup_circleOpenArcNeg 0)
    hLES.1 h0.1 h0.2.1 circle_mayerVietorisCoverδ_surjective).1
  have hd0 : Module.finrank ℝ (deRhamCohomology (𝓡 1) Circle 0) = 1 :=
    TauCeti.finrank_deRhamCohomology_zero (I := 𝓡 1) Circle
  have hdU0 : Module.finrank ℝ (deRhamCohomology (𝓡 1) ↥circleOpenArcPos 0) = 1 := by
    rw [(circleOpenArcPos_cohomology 0).finrank_eq,
      TauCeti.finrank_deRhamCohomology_zero (I := 𝓘(ℝ, ℝ)) ℝ]
  have hdV0 : Module.finrank ℝ (deRhamCohomology (𝓡 1) ↥circleOpenArcNeg 0) = 1 := by
    rw [(circleOpenArcNeg_cohomology 0).finrank_eq,
      TauCeti.finrank_deRhamCohomology_zero (I := 𝓘(ℝ, ℝ)) ℝ]
  have hdUV0 : Module.finrank ℝ
      (deRhamCohomology (𝓡 1) ↥(circleOpenArcPos ⊓ circleOpenArcNeg) 0) = 2 := by
    rw [(circleOpenArcInter_cohomology 0).finrank_eq, Module.finrank_prod,
      TauCeti.finrank_deRhamCohomology_zero (I := 𝓘(ℝ, ℝ)) ℝ]
  rw [Module.finrank_prod, hd0, hdU0, hdV0, hdUV0] at heuler
  change 1 + 1 + Module.finrank ℝ (deRhamCohomology (𝓡 1) Circle 1) = 1 + 2 at heuler
  omega

/-- The first de Rham cohomology of the circle is linearly isomorphic to `ℝ` (`H¹(S¹) ≃ₗ[ℝ] ℝ`). -/
theorem example_circle_H1 : Nonempty (deRhamCohomology (𝓡 1) Circle 1 ≃ₗ[ℝ] ℝ) := by
  have hfin1 := finite_deRhamCohomology_circle_one
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [finrank_deRhamCohomology_circle_one,
    Module.finrank_self])⟩

/-- **De Rham cohomology of the circle `S¹`**: `H⁰(S¹) ≃ₗ[ℝ] ℝ`, `H¹(S¹) ≃ₗ[ℝ] ℝ`, and
`H^k(S¹) = 0` for all `k ≥ 2`. -/
theorem example_circle_cohomology (k : ℕ) :
    (k = 0 → Nonempty (deRhamCohomology (𝓡 1) Circle k ≃ₗ[ℝ] ℝ)) ∧
      (k = 1 → Nonempty (deRhamCohomology (𝓡 1) Circle k ≃ₗ[ℝ] ℝ)) ∧
      (2 ≤ k → Subsingleton (deRhamCohomology (𝓡 1) Circle k)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact ⟨connectedDegreeZeroEquiv (𝓡 1) Circle⟩
  · rintro rfl
    exact example_circle_H1
  · intro hk
    have hlt : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) < k := by
      rw [finrank_euclideanSpace_fin]
      exact hk
    exact TauCeti.subsingleton_deRhamCohomology_of_finrank_lt (𝓡 1) Circle hlt

/-- **Dimension formula for the de Rham cohomology of the circle**:
`dim H^k(S¹) = 1` if `k = 0` or `k = 1`, and `0` otherwise. -/
theorem example_circle_finrank (k : ℕ) :
    Module.finrank ℝ (deRhamCohomology (𝓡 1) Circle k) = if k = 0 ∨ k = 1 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [true_or, ↓reduceIte]
    exact TauCeti.finrank_deRhamCohomology_zero (I := 𝓡 1) Circle
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp only [or_true, ↓reduceIte]
      exact finrank_deRhamCohomology_circle_one
    · have hk2 : 2 ≤ k := by omega
      simp only [hk0, hk1, or_self, ↓reduceIte]
      have := (example_circle_cohomology k).2.2 hk2
      exact Module.finrank_zero_of_subsingleton

end CircleExample

end Papers.arxiv_2411_06296
