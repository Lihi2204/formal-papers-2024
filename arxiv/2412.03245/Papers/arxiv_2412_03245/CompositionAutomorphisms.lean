module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanha Behera, Rahul Maurya, P. Muthukumar,
   "Automorphisms of subalgebras of bounded analytic functions", arXiv:2412.03245,
   https://arxiv.org/abs/2412.03245v2, DOI: https://doi.org/10.1016/j.jmaa.2025.129804. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Automorphisms of subalgebras of bounded analytic functions
Authors: Kanha Behera, Rahul Maurya, P. Muthukumar
Source: arXiv:2412.03245 (v2), https://arxiv.org/abs/2412.03245v2
Journal / DOI: J. Math. Anal. Appl. (2025), https://doi.org/10.1016/j.jmaa.2025.129804
Copyright © 2024–2025 Kanha Behera, Rahul Maurya, P. Muthukumar (retained under CC BY 4.0).
Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer of warranties: provided without warranties per Section 5 of CC BY 4.0.
Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from the source
paper above; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2412_03245.DiscAutomorphisms

open scoped NonUnitalAlgEquiv


/-!
# Composition Operators and Automorphism Groups of $H^\infty(\mathbb{D})$ and $A(\mathbb{D})$

This module formalizes composition operators and the full algebra automorphism classifications of
$H^\infty(\mathbb{D})$ and the disc algebra $A(\mathbb{D})$ from Section 1 of Behera, Maurya,
and Muthukumar (`arXiv:2412.03245v2`):

1. **Composition endomorphisms**: contractive composition operators `hInftyCompHom` on
   $H^\infty(\mathbb{D})$ and injectivity for nonconstant analytic self-maps of $\mathbb{D}$ via
   the open mapping and identity theorems.
2. **Isometric composition automorphisms**: `hInftyCompAut` on $H^\infty(\mathbb{D})$ and
   `diskAlgebraCompAut` on $A(\mathbb{D})$ associated to $\varphi \in \mathrm{Aut}(\mathbb{D})$.
3. **Full automorphism classifications**: every algebra automorphism of $H^\infty(\mathbb{D})$ or
   $A(\mathbb{D})$ (both unital `AlgEquiv` and non-unital `NonUnitalAlgEquiv`) is a composition
   operator $C_\varphi$ for a unique $\varphi \in \mathrm{Aut}(\mathbb{D})$.

## Main declarations

* `hInftyCompHom`, `hInftyCompHom_injective_of_not_const`.
* `hInftyCompAut`, `existsUnique_discAut_of_hInfty_aut`,
  `existsUnique_discAut_of_hInfty_nonUnitalAut`, `range_hInftyCompAut_nonUnital`.
* `diskAlgebraCompAut`, `existsUnique_discAut_of_diskAlgebra_aut`,
  `existsUnique_discAut_of_diskAlgebra_nonUnitalAut`, `range_diskAlgebraCompAut_nonUnital`.

## Source correspondence

* `KRM_JMAA_Final.tex` (Section 1 `\label{Introprelim}`,
  `arXiv:2412.03245v2`):
  - Composition operators $C_\varphi(f) = f \circ \varphi$ and injectivity for nonconstant
    analytic self-maps $\varphi$ (lines 170–173):
    `hInftyCompHom`, `hInftyCompHom_injective_of_not_const`.
  - Automorphisms of $H^\infty(\mathbb{D})$ (`\cite[Lemma 4.2.1]{Monograph}`, lines 188–191):
    `hInftyCompAut`, `existsUnique_discAut_of_hInfty_aut`,
    `existsUnique_discAut_of_hInfty_nonUnitalAut`, `range_hInftyCompAut_nonUnital`.
  - Proposition 1.1 (`\label{autoAD}`, lines 195–199, automorphisms of $A(\mathbb{D})$):
    `diskAlgebraCompAut`, `existsUnique_discAut_of_diskAlgebra_aut`,
    `existsUnique_discAut_of_diskAlgebra_nonUnitalAut`, `range_diskAlgebraCompAut_nonUnital`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_03245

open Complex Set Metric Filter
open scoped ComplexConjugate Topology

/-! ### 4. Composition operators and automorphisms of $H^\infty(\mathbb{D})$ and $A(\mathbb{D})$ -/

section CompositionAndAutomorphisms

/-- Composition operator $C_\varphi(f) = f \circ \varphi$ on $H^\infty(\mathbb{D})$ associated to a
holomorphic self-map $\varphi : B(0, 1) \to B(0, 1)$, bundled as a unital $\mathbb{C}$-algebra
endomorphism. -/
noncomputable def hInftyCompHom {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hm : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    HInftyBanachAlg (ball (0 : ℂ) 1) →ₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1) where
  toFun f :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup
        (fun z : ball (0 : ℂ) 1 ↦ f.1 ⟨φ z.1, hm z.2⟩)
        (f.1.continuous.comp
          ((hφ.continuousOn.comp_continuous continuous_subtype_val fun z ↦ z.2).subtype_mk
            fun z ↦ hm z.2))
        ‖f‖ (fun z ↦ BoundedContinuousFunction.norm_coe_le_norm f.1 ⟨φ z.1, hm z.2⟩), by
      rw [mem_HInftyBanachAlg_iff]
      refine (f.2.comp hφ hm).congr fun z hz ↦ ?_
      rw [Function.comp_apply, bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem f.1 (hm hz)]
      rfl⟩
  map_one' := Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ rfl
  map_mul' _ _ := Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ rfl
  map_zero' := Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ rfl
  map_add' _ _ := Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ rfl
  commutes' c := Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ by
    simp [Algebra.algebraMap_eq_smul_one]

lemma hInftyCompHom_def {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hm : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ((hInftyCompHom hφ hm f).1 : ball (0 : ℂ) 1 → ℂ) =
      fun z ↦ f.1 ⟨φ z.1, hm z.2⟩ := rfl

@[simp, grind =]
lemma coe_hInftyCompHom_apply {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hm : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ball (0 : ℂ) 1) :
    (hInftyCompHom hφ hm f).1 z = f.1 ⟨φ z.1, hm z.2⟩ := rfl

lemma bcfZeroExtend_hInftyCompHom_of_mem {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hm : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend (hInftyCompHom hφ hm f).1 z = bcfZeroExtend f.1 (φ z) := by
  rw [bcfZeroExtend_of_mem _ hz, coe_hInftyCompHom_apply, bcfZeroExtend_of_mem f.1 (hm hz)]

lemma hInftyCompHom_hInftyCoord {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hm : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    hInftyCompHom hφ hm hInftyCoord =
      toHInftyBanachAlg ⟨hφ, 1, zero_le_one, fun _ hz ↦ (mem_ball_zero_iff.mp (hm hz)).le⟩ :=
  Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ rfl

/-- Every composition endomorphism `hInftyCompHom` on $H^\infty(\mathbb{D})$ is contractive:
$\|C_\varphi f\| \le \|f\|$. -/
theorem norm_hInftyCompHom_le {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hm : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ‖hInftyCompHom hφ hm f‖ ≤ ‖f‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun z ↦ ?_
  change ‖(hInftyCompHom hφ hm f).1 z‖ ≤ ‖f‖
  rw [coe_hInftyCompHom_apply]
  exact BoundedContinuousFunction.norm_coe_le_norm f.1 ⟨φ z.1, hm z.2⟩

/-- If $\varphi : B(0, 1) \to B(0, 1)$ is holomorphic and not constant on $B(0, 1)$, then the
composition operator $C_\varphi$ is injective on $H^\infty(\mathbb{D})$. -/
theorem hInftyCompHom_injective_of_not_const {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hm : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hnc : ¬ ∃ c : ℂ, EqOn φ (fun _ ↦ c) (ball (0 : ℂ) 1)) :
    Function.Injective (hInftyCompHom hφ hm) := by
  rw [injective_iff_map_eq_zero]
  intro f hf0
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hφ_ana : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) := hφ.analyticOnNhd isOpen_ball
  have hfreq_z : ∃ᶠ z in 𝓝 (0 : ℂ), φ z ≠ φ 0 := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have hev : φ =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ φ 0 := hnot.mono fun _ hx ↦ not_not.mp hx
    exact hnc ⟨φ 0, hφ_ana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 1).isPreconnected h0 hev⟩
  have hfreq_ball : ∃ᶠ z in 𝓝 (0 : ℂ), φ z ≠ φ 0 ∧ z ∈ ball (0 : ℂ) 1 :=
    hfreq_z.and_eventually (isOpen_ball.mem_nhds h0)
  let F := bcfZeroExtend f.1
  have hfreq_w : ∃ᶠ w in 𝓝[≠] (φ 0), F w = 0 := by
    rw [Filter.frequently_iff]
    intro W hW
    rw [mem_nhdsWithin_iff_eventually] at hW
    have hpull : ∀ᶠ z in 𝓝 (0 : ℂ), φ z ∈ ({φ 0}ᶜ : Set ℂ) → φ z ∈ W :=
      (hφ_ana 0 h0).continuousAt.eventually hW
    obtain ⟨z, ⟨hz_ne, hz_ball⟩, hz_imp⟩ := (hfreq_ball.and_eventually hpull).exists
    refine ⟨φ z, hz_imp hz_ne, ?_⟩
    dsimp only [F]
    rw [← bcfZeroExtend_hInftyCompHom_of_mem hφ hm f hz_ball, hf0, bcfZeroExtend_of_mem _ hz_ball]
    rfl
  have hF_zero : EqOn F 0 (ball (0 : ℂ) 1) :=
    (f.2.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected (hm h0) hfreq_w
  apply Subtype.ext; ext z
  have hz := hF_zero z.2
  dsimp only [F] at hz
  rw [bcfZeroExtend_of_mem f.1 z.2] at hz
  exact hz

/-- Composition automorphism $C_\varphi(f) = f \circ \varphi$ on $H^\infty(\mathbb{D})$ induced by
a disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$. -/
noncomputable def hInftyCompAut (φ : TauCeti.unitDiscAut) :
    HInftyBanachAlg (ball (0 : ℂ) 1) ≃ₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1) where
  toFun := hInftyCompHom (differentiableOn_discAutMap_ball φ) (mapsTo_discAutMap_ball φ)
  invFun := hInftyCompHom (differentiableOn_discAutMap_ball φ⁻¹) (mapsTo_discAutMap_ball φ⁻¹)
  left_inv f := Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ by
    simp only [coe_hInftyCompHom_apply]
    congr 1; apply Subtype.ext
    exact discAutMap_apply_inv_of_mem_ball φ z.2
  right_inv f := Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ by
    simp only [coe_hInftyCompHom_apply]
    congr 1; apply Subtype.ext
    exact discAutMap_inv_apply_of_mem_ball φ z.2
  map_mul' := map_mul
    (hInftyCompHom (differentiableOn_discAutMap_ball φ) (mapsTo_discAutMap_ball φ))
  map_add' := map_add
    (hInftyCompHom (differentiableOn_discAutMap_ball φ) (mapsTo_discAutMap_ball φ))
  commutes' :=
    (hInftyCompHom (differentiableOn_discAutMap_ball φ) (mapsTo_discAutMap_ball φ)).commutes

lemma hInftyCompAut_def (φ : TauCeti.unitDiscAut) :
    (hInftyCompAut φ : HInftyBanachAlg (ball (0 : ℂ) 1) →ₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1)) =
      hInftyCompHom (differentiableOn_discAutMap_ball φ) (mapsTo_discAutMap_ball φ) :=
  AlgHom.ext fun _ ↦ rfl

@[simp, grind =]
lemma coe_hInftyCompAut_apply (φ : TauCeti.unitDiscAut)
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ball (0 : ℂ) 1) :
    (hInftyCompAut φ f).1 z = f.1 ⟨discAutMap φ z.1, mapsTo_discAutMap_ball φ z.2⟩ := rfl

lemma bcfZeroExtend_hInftyCompAut_of_mem (φ : TauCeti.unitDiscAut)
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend (hInftyCompAut φ f).1 z = bcfZeroExtend f.1 (discAutMap φ z) := by
  rw [bcfZeroExtend_of_mem _ hz, coe_hInftyCompAut_apply,
    bcfZeroExtend_of_mem f.1 (mapsTo_discAutMap_ball φ hz)]

@[simp, grind =]
lemma hInftyCompAut_one :
    hInftyCompAut 1 = AlgEquiv.refl := by
  ext f : 1
  apply Subtype.ext; ext z
  simp

lemma hInftyCompAut_mul (φ ψ : TauCeti.unitDiscAut) :
    hInftyCompAut (φ * ψ) = (hInftyCompAut φ).trans (hInftyCompAut ψ) := by
  ext f : 1
  apply Subtype.ext; ext z
  simp only [AlgEquiv.trans_apply, coe_hInftyCompAut_apply]
  congr 1; apply Subtype.ext
  exact discAutMap_mul_of_mem_ball φ ψ z.2

lemma hInftyCompAut_mul_apply (φ ψ : TauCeti.unitDiscAut)
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hInftyCompAut (φ * ψ) f = hInftyCompAut ψ (hInftyCompAut φ f) := by
  rw [hInftyCompAut_mul, AlgEquiv.trans_apply]

@[simp, grind =]
lemma hInftyCompAut_symm (φ : TauCeti.unitDiscAut) :
    (hInftyCompAut φ).symm = hInftyCompAut φ⁻¹ :=
  AlgEquiv.ext fun _ ↦ rfl

/-- Composition automorphisms $C_\varphi$ on $H^\infty(\mathbb{D})$ are isometries. -/
@[grind =]
theorem norm_hInftyCompAut (φ : TauCeti.unitDiscAut)
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ‖hInftyCompAut φ f‖ = ‖f‖ := by
  refine le_antisymm
    (norm_hInftyCompHom_le (differentiableOn_discAutMap_ball φ) (mapsTo_discAutMap_ball φ) f) ?_
  calc ‖f‖ = ‖hInftyCompAut φ⁻¹ (hInftyCompAut φ f)‖ := by
        rw [← hInftyCompAut_symm, AlgEquiv.symm_apply_apply]
    _ ≤ ‖hInftyCompAut φ f‖ :=
        norm_hInftyCompHom_le (differentiableOn_discAutMap_ball φ⁻¹)
          (mapsTo_discAutMap_ball φ⁻¹) (hInftyCompAut φ f)

/-- A disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ is uniquely determined by its
induced composition automorphism `hInftyCompAut φ` on $H^\infty(\mathbb{D})$. -/
theorem hInftyCompAut_injective : Function.Injective hInftyCompAut := by
  intro φ ψ h
  rw [← discAutMap_eqOn_ball_iff]
  intro z hz
  have hval := congrArg
    (fun E : HInftyBanachAlg (ball (0 : ℂ) 1) ≃ₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1) ↦
      (E hInftyCoord).1 ⟨z, hz⟩) h
  simpa only [coe_hInftyCompAut_apply, coe_hInftyCoord_apply] using hval

@[simp, grind =]
theorem hInftyCompAut_eq_iff {φ ψ : TauCeti.unitDiscAut} :
    hInftyCompAut φ = hInftyCompAut ψ ↔ φ = ψ :=
  hInftyCompAut_injective.eq_iff

/-- Composition endomorphism $C_\varphi(f) = f \circ \varphi$ on $A(\mathbb{D})$ induced by a disc
automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$. -/
noncomputable def diskAlgebraCompHom (φ : TauCeti.unitDiscAut) :
    DiskAlgebra →ₐ[ℂ] DiskAlgebra where
  toFun f :=
    ⟨⟨fun z : closedBall (0 : ℂ) 1 ↦ f.1 ⟨discAutMap φ z.1, mapsTo_discAutMap_closedBall φ z.2⟩,
        f.1.continuous.comp
          (((continuousOn_discAutMap_closedBall φ).comp_continuous continuous_subtype_val
            fun z ↦ z.2).subtype_mk fun z ↦ mapsTo_discAutMap_closedBall φ z.2)⟩, by
      rw [mem_diskAlgebra_iff]
      refine (f.2.comp (differentiableOn_discAutMap_ball φ)
        (mapsTo_discAutMap_ball φ)).congr fun z hz ↦ ?_
      rw [Function.comp_apply, diskZeroExtend_of_mem _ (ball_subset_closedBall hz),
        diskZeroExtend_of_mem f.1 (ball_subset_closedBall (mapsTo_discAutMap_ball φ hz))]
      rfl⟩
  map_one' := Subtype.ext <| ContinuousMap.ext fun _ ↦ rfl
  map_mul' _ _ := Subtype.ext <| ContinuousMap.ext fun _ ↦ rfl
  map_zero' := Subtype.ext <| ContinuousMap.ext fun _ ↦ rfl
  map_add' _ _ := Subtype.ext <| ContinuousMap.ext fun _ ↦ rfl
  commutes' c := Subtype.ext <| ContinuousMap.ext fun _ ↦ by
    simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =]
lemma coe_diskAlgebraCompHom_apply (φ : TauCeti.unitDiscAut) (f : DiskAlgebra)
    (z : closedBall (0 : ℂ) 1) :
    (diskAlgebraCompHom φ f).1 z = f.1 ⟨discAutMap φ z.1, mapsTo_discAutMap_closedBall φ z.2⟩ :=
  rfl

/-- Composition automorphism $C_\varphi(f) = f \circ \varphi$ on the disc algebra $A(\mathbb{D})$
induced by a disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$. -/
noncomputable def diskAlgebraCompAut (φ : TauCeti.unitDiscAut) :
    DiskAlgebra ≃ₐ[ℂ] DiskAlgebra where
  toFun := diskAlgebraCompHom φ
  invFun := diskAlgebraCompHom φ⁻¹
  left_inv f := Subtype.ext <| ContinuousMap.ext fun z ↦ by
    simp only [coe_diskAlgebraCompHom_apply]
    congr 1; apply Subtype.ext
    exact discAutMap_apply_inv_of_mem_closedBall φ z.2
  right_inv f := Subtype.ext <| ContinuousMap.ext fun z ↦ by
    simp only [coe_diskAlgebraCompHom_apply]
    congr 1; apply Subtype.ext
    exact discAutMap_inv_apply_of_mem_closedBall φ z.2
  map_mul' := map_mul (diskAlgebraCompHom φ)
  map_add' := map_add (diskAlgebraCompHom φ)
  commutes' := (diskAlgebraCompHom φ).commutes

lemma diskAlgebraCompAut_def (φ : TauCeti.unitDiscAut) :
    (diskAlgebraCompAut φ : DiskAlgebra →ₐ[ℂ] DiskAlgebra) = diskAlgebraCompHom φ :=
  AlgHom.ext fun _ ↦ rfl

@[simp, grind =]
lemma coe_diskAlgebraCompAut_apply (φ : TauCeti.unitDiscAut) (f : DiskAlgebra)
    (z : closedBall (0 : ℂ) 1) :
    (diskAlgebraCompAut φ f).1 z = f.1 ⟨discAutMap φ z.1, mapsTo_discAutMap_closedBall φ z.2⟩ := rfl

lemma diskZeroExtend_diskAlgebraCompAut_of_mem (φ : TauCeti.unitDiscAut) (f : DiskAlgebra)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskZeroExtend (diskAlgebraCompAut φ f).1 z = diskZeroExtend f.1 (discAutMap φ z) := by
  rw [diskZeroExtend_of_mem _ hz, coe_diskAlgebraCompAut_apply,
    diskZeroExtend_of_mem f.1 (mapsTo_discAutMap_closedBall φ hz)]

@[simp, grind =]
lemma diskAlgebraToHInfty_diskAlgebraCompAut (φ : TauCeti.unitDiscAut) (f : DiskAlgebra) :
    diskAlgebraToHInfty (diskAlgebraCompAut φ f) = hInftyCompAut φ (diskAlgebraToHInfty f) := by
  apply Subtype.ext; ext z
  simp

@[simp, grind =]
lemma diskAlgebraCompAut_one : diskAlgebraCompAut 1 = AlgEquiv.refl := by
  ext f : 1
  apply Subtype.ext; ext z
  simp

lemma diskAlgebraCompAut_mul (φ ψ : TauCeti.unitDiscAut) :
    diskAlgebraCompAut (φ * ψ) = (diskAlgebraCompAut φ).trans (diskAlgebraCompAut ψ) := by
  ext f : 1
  apply Subtype.ext; ext z
  simp only [AlgEquiv.trans_apply, coe_diskAlgebraCompAut_apply]
  congr 1; apply Subtype.ext
  exact discAutMap_mul_of_mem_closedBall φ ψ z.2

lemma diskAlgebraCompAut_mul_apply (φ ψ : TauCeti.unitDiscAut) (f : DiskAlgebra) :
    diskAlgebraCompAut (φ * ψ) f = diskAlgebraCompAut ψ (diskAlgebraCompAut φ f) := by
  rw [diskAlgebraCompAut_mul, AlgEquiv.trans_apply]

@[simp, grind =]
lemma diskAlgebraCompAut_symm (φ : TauCeti.unitDiscAut) :
    (diskAlgebraCompAut φ).symm = diskAlgebraCompAut φ⁻¹ :=
  AlgEquiv.ext fun _ ↦ rfl

/-- Composition automorphisms $C_\varphi$ on $A(\mathbb{D})$ are isometries. -/
@[grind =]
theorem norm_diskAlgebraCompAut (φ : TauCeti.unitDiscAut) (f : DiskAlgebra) :
    ‖diskAlgebraCompAut φ f‖ = ‖f‖ := by
  rw [← norm_diskAlgebraToHInfty, diskAlgebraToHInfty_diskAlgebraCompAut, norm_hInftyCompAut,
    norm_diskAlgebraToHInfty]

/-- A disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ is uniquely determined by its
induced composition automorphism `diskAlgebraCompAut φ` on $A(\mathbb{D})$. -/
theorem diskAlgebraCompAut_injective : Function.Injective diskAlgebraCompAut := by
  intro φ ψ h
  rw [← discAutMap_eqOn_closedBall_iff]
  intro z hz
  have hval := congrArg
    (fun E : DiskAlgebra ≃ₐ[ℂ] DiskAlgebra ↦ (E diskCoord).1 ⟨z, hz⟩) h
  simpa only [coe_diskAlgebraCompAut_apply, coe_diskCoord_apply] using hval

@[simp, grind =]
theorem diskAlgebraCompAut_eq_iff {φ ψ : TauCeti.unitDiscAut} :
    diskAlgebraCompAut φ = diskAlgebraCompAut ψ ↔ φ = ψ :=
  diskAlgebraCompAut_injective.eq_iff

/-! #### Automorphism classification on $H^\infty(\mathbb{D})$ and $A(\mathbb{D})$ -/

private lemma apply_not_isUnit_sub_hInfty (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    (z : ball (0 : ℂ) 1) :
    ¬ IsUnit (f - algebraMap ℂ _ (f.1 z)) := by
  rw [isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound]
  rintro ⟨δ, hδ, hlow⟩
  have hz := hlow z
  simp [Algebra.algebraMap_eq_smul_one] at hz
  linarith

private lemma norm_le_of_not_isUnit_sub_hInfty {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {c : ℂ}
    (h : ¬ IsUnit (f - algebraMap ℂ _ c)) :
    ‖c‖ ≤ ‖f‖ := by
  by_contra! hlt
  apply h
  rw [isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound]
  refine ⟨‖c‖ - ‖f‖, sub_pos.mpr hlt, fun z ↦ ?_⟩
  have htri : ‖c‖ - ‖f.1 z‖ ≤ ‖f.1 z - c‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le c (f.1 z)
  have hfz : ‖f.1 z‖ ≤ ‖f‖ := BoundedContinuousFunction.norm_coe_le_norm f.1 z
  have heval : (f - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c).1 z = f.1 z - c := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [heval]
  linarith

private lemma norm_algEquiv_hInfty_le
    (T : HInftyBanachAlg (ball (0 : ℂ) 1) ≃ₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1))
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ‖T f‖ ≤ ‖f‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun z ↦ ?_
  refine norm_le_of_not_isUnit_sub_hInfty fun hu ↦ ?_
  have hmap : T (f - algebraMap ℂ _ ((T f).1 z)) = T f - algebraMap ℂ _ ((T f).1 z) := by
    rw [map_sub, AlgEquiv.commutes]
  exact apply_not_isUnit_sub_hInfty (T f) z (hmap ▸ hu.map T.toRingHom.toMonoidHom)

private lemma mapsTo_ball_bcfZeroExtend_algEquiv_coord
    (T : HInftyBanachAlg (ball (0 : ℂ) 1) ≃ₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1)) :
    MapsTo (bcfZeroExtend (T hInftyCoord).1) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  let Φ := T hInftyCoord
  have hnorm_le : ‖Φ‖ ≤ 1 := (norm_algEquiv_hInfty_le T hInftyCoord).trans_eq norm_hInftyCoord
  intro z hz
  rw [mem_ball_zero_iff]
  have hle : ‖bcfZeroExtend Φ.1 z‖ ≤ 1 := (norm_bcfZeroExtend_le_norm Φ z).trans hnorm_le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmax : IsMaxOn (norm ∘ bcfZeroExtend Φ.1) (ball (0 : ℂ) 1) z := fun w _ ↦ by
    change ‖bcfZeroExtend Φ.1 w‖ ≤ ‖bcfZeroExtend Φ.1 z‖
    rw [show ‖bcfZeroExtend Φ.1 z‖ = 1 from heq]
    exact (norm_bcfZeroExtend_le_norm Φ w).trans hnorm_le
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball Φ.2 hz hmax
  have hΦ_eq : Φ = algebraMap ℂ _ (bcfZeroExtend Φ.1 z) := by
    apply Subtype.ext; ext w
    have hw := hconst w.2
    rw [bcfZeroExtend_of_mem Φ.1 w.2] at hw
    simpa [Algebra.algebraMap_eq_smul_one] using hw
  have hcoord : hInftyCoord = algebraMap ℂ _ (bcfZeroExtend Φ.1 z) := by
    apply T.injective
    rw [AlgEquiv.commutes]
    exact hΦ_eq
  have h0 := congrArg (fun G : HInftyBanachAlg (ball (0 : ℂ) 1) ↦
    G.1 ⟨0, mem_ball_self zero_lt_one⟩) hcoord
  have hhalf := congrArg (fun G : HInftyBanachAlg (ball (0 : ℂ) 1) ↦
    G.1 ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num⟩) hcoord
  simp [Algebra.algebraMap_eq_smul_one] at h0 hhalf
  norm_num [← h0] at hhalf

private lemma algEquiv_hInfty_apply_eq_comp
    (T : HInftyBanachAlg (ball (0 : ℂ) 1) ≃ₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1))
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ball (0 : ℂ) 1) :
    (T f).1 z =
      f.1 ⟨bcfZeroExtend (T hInftyCoord).1 z.1,
        mapsTo_ball_bcfZeroExtend_algEquiv_coord T z.2⟩ := by
  let hw := mapsTo_ball_bcfZeroExtend_algEquiv_coord T z.2
  obtain ⟨g, hg⟩ := exists_hInfty_sub_eq_coord_sub_mul f hw
  have hT := congrArg (fun H : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ (T H).1 z) hg
  simp only [map_sub, map_mul, AlgEquiv.commutes] at hT
  have hsub : ((T f).1 z - f.1 ⟨bcfZeroExtend (T hInftyCoord).1 z.1, hw⟩) =
      ((T hInftyCoord).1 z - bcfZeroExtend (T hInftyCoord).1 z.1) * (T g).1 z := by
    simpa [Algebra.algebraMap_eq_smul_one] using hT
  have hzero : (T hInftyCoord).1 z - bcfZeroExtend (T hInftyCoord).1 z.1 = 0 := by
    rw [bcfZeroExtend_of_mem (T hInftyCoord).1 z.2, sub_self]
  rw [hzero, zero_mul] at hsub
  exact sub_eq_zero.mp hsub

/-- **Classification of algebra automorphisms of $H^\infty(\mathbb{D})$**: every unital
$\mathbb{C}$-algebra automorphism of $H^\infty(\mathbb{D})$ is the composition operator
`hInftyCompAut φ` for a unique disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$. -/
theorem existsUnique_discAut_of_hInfty_aut
    (T : HInftyBanachAlg (ball (0 : ℂ) 1) ≃ₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∃! φ : TauCeti.unitDiscAut, T = hInftyCompAut φ := by
  let f₀ := bcfZeroExtend (T hInftyCoord).1
  let g₀ := bcfZeroExtend (T.symm hInftyCoord).1
  have hf_diff : DifferentiableOn ℂ f₀ (ball (0 : ℂ) 1) := (T hInftyCoord).2
  have hg_diff : DifferentiableOn ℂ g₀ (ball (0 : ℂ) 1) := (T.symm hInftyCoord).2
  have hf_maps : MapsTo f₀ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    mapsTo_ball_bcfZeroExtend_algEquiv_coord T
  have hg_maps : MapsTo g₀ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    mapsTo_ball_bcfZeroExtend_algEquiv_coord T.symm
  have hgf : LeftInvOn g₀ f₀ (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hval := algEquiv_hInfty_apply_eq_comp T (T.symm hInftyCoord) ⟨z, hz⟩
    rw [AlgEquiv.apply_symm_apply, coe_hInftyCoord_apply] at hval
    dsimp only [f₀, g₀]
    rw [bcfZeroExtend_of_mem (T.symm hInftyCoord).1 (hf_maps hz)]
    exact hval.symm
  have hfg : RightInvOn g₀ f₀ (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hval := algEquiv_hInfty_apply_eq_comp T.symm (T hInftyCoord) ⟨z, hz⟩
    rw [AlgEquiv.symm_apply_apply, coe_hInftyCoord_apply] at hval
    dsimp only [f₀, g₀]
    rw [bcfZeroExtend_of_mem (T hInftyCoord).1 (hg_maps hz)]
    exact hval.symm
  obtain ⟨u, a, -, hua⟩ :=
    TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
      hf_diff hg_diff hf_maps hg_maps hgf hfg
  let φ : TauCeti.unitDiscAut :=
    ⟨TauCeti.unitDiscStandardAutomorphismEquiv u a,
      TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut u a⟩
  have hφ_eq : ∀ z : ball (0 : ℂ) 1, f₀ z.1 = discAutMap φ z.1 := fun z ↦ by
    let w : Complex.UnitDisc := Complex.UnitDisc.mk z.1 (mem_ball_zero_iff.mp z.2)
    have hw : (w : ℂ) = z.1 := Complex.UnitDisc.coe_mk z.1 _
    rw [← hw, hua w, discAutMap_coe_unitDisc]
  have hT_eq : T = hInftyCompAut φ := by
    ext F : 1
    apply Subtype.ext; ext z
    rw [algEquiv_hInfty_apply_eq_comp T F z, coe_hInftyCompAut_apply]
    congr 1; apply Subtype.ext
    exact hφ_eq z
  exact ⟨φ, hT_eq, fun ψ hψ ↦ hInftyCompAut_injective (hψ.symm.trans hT_eq)⟩

/-- Every algebra automorphism
$T \in H^\infty(\mathbb{D}) \simeq_{\mathrm{na}} H^\infty(\mathbb{D})$ (bijective,
$\mathbb{C}$-linear, multiplicative self-map) is induced by a unique
$\varphi \in \mathrm{Aut}(\mathbb{D})$. -/
theorem existsUnique_discAut_of_hInfty_nonUnitalAut
    (T : HInftyBanachAlg (ball (0 : ℂ) 1) ≃ₙₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∃! φ : TauCeti.unitDiscAut, T = toNonUnitalAlgEquiv (hInftyCompAut φ) := by
  obtain ⟨φ, hφ, huniq⟩ :=
    existsUnique_discAut_of_hInfty_aut (toAlgEquivOfUnital T)
  refine ⟨φ, ?_, fun ψ hψ ↦ huniq ψ ?_⟩
  · dsimp only
    rw [← hφ, toNonUnitalAlgEquiv_toAlgEquivOfUnital]
  · dsimp only at hψ ⊢
    rw [hψ, toAlgEquivOfUnital_toNonUnitalAlgEquiv]

/-- The set of all algebra automorphisms of $H^\infty(\mathbb{D})$ equals
$\{C_\varphi : \varphi \in \mathrm{Aut}(\mathbb{D})\}$. -/
theorem range_hInftyCompAut_nonUnital :
    Set.range (fun φ : TauCeti.unitDiscAut ↦
      toNonUnitalAlgEquiv (hInftyCompAut φ)) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun T ↦
    let ⟨φ, hφ, _⟩ := existsUnique_discAut_of_hInfty_nonUnitalAut T
    ⟨φ, hφ.symm⟩

private lemma norm_algEquiv_diskAlgebra_le (T : DiskAlgebra ≃ₐ[ℂ] DiskAlgebra) (f : DiskAlgebra) :
    ‖T f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun z ↦ ?_
  have hnot_unit : ¬ IsUnit (T f - algebraMap ℂ _ ((T f).1 z)) := by
    rw [isUnit_diskAlgebra_iff]
    intro hall
    exact hall z (by simp [Algebra.algebraMap_eq_smul_one])
  have hnot_dom : ¬ IsUnit (f - algebraMap ℂ _ ((T f).1 z)) := fun hu ↦ by
    have hmap : T (f - algebraMap ℂ _ ((T f).1 z)) = T f - algebraMap ℂ _ ((T f).1 z) := by
      rw [map_sub, AlgEquiv.commutes]
    exact hnot_unit (hmap ▸ hu.map T.toRingHom.toMonoidHom)
  rw [isUnit_diskAlgebra_iff] at hnot_dom
  push Not at hnot_dom
  rcases hnot_dom with ⟨w, hw⟩
  have hval : f.1 w = (T f).1 z := by
    have hsub : f.1 w - (T f).1 z = 0 := by simpa [Algebra.algebraMap_eq_smul_one] using hw
    exact sub_eq_zero.mp hsub
  change ‖(T f).1 z‖ ≤ ‖f‖
  rw [← hval]
  exact norm_diskAlgebra_apply_le f w

private lemma mapsTo_ball_diskZeroExtend_algEquiv_coord (T : DiskAlgebra ≃ₐ[ℂ] DiskAlgebra) :
    MapsTo (diskZeroExtend (T diskCoord).1) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  let Φ := T diskCoord
  have hnorm_le : ‖Φ‖ ≤ 1 := (norm_algEquiv_diskAlgebra_le T diskCoord).trans_eq norm_diskCoord
  intro z hz
  rw [mem_ball_zero_iff]
  have hle : ‖diskZeroExtend Φ.1 z‖ ≤ 1 := (norm_diskZeroExtend_le Φ.1 z).trans hnorm_le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmax : IsMaxOn (norm ∘ diskZeroExtend Φ.1) (ball (0 : ℂ) 1) z := fun w _ ↦ by
    change ‖diskZeroExtend Φ.1 w‖ ≤ ‖diskZeroExtend Φ.1 z‖
    rw [show ‖diskZeroExtend Φ.1 z‖ = 1 from heq]
    exact (norm_diskZeroExtend_le Φ.1 w).trans hnorm_le
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball Φ.2 hz hmax
  have hΦ_eq : Φ = algebraMap ℂ _ (diskZeroExtend Φ.1 z) := by
    refine eq_of_eqOn_ball_diskAlgebra fun w ↦ ?_
    have hw := hconst w.2
    rw [diskZeroExtend_of_mem Φ.1 (ball_subset_closedBall w.2)] at hw
    simpa [Algebra.algebraMap_eq_smul_one] using hw
  have hcoord : diskCoord = algebraMap ℂ _ (diskZeroExtend Φ.1 z) := by
    apply T.injective
    rw [AlgEquiv.commutes]
    exact hΦ_eq
  have h0 := congrArg (fun G : DiskAlgebra ↦ G.1 ⟨0, mem_closedBall_self zero_le_one⟩) hcoord
  have h1 := congrArg (fun G : DiskAlgebra ↦ G.1 ⟨1, by simp⟩) hcoord
  simp [Algebra.algebraMap_eq_smul_one] at h0 h1
  exact zero_ne_one (h0.trans h1.symm)

private lemma algEquiv_diskAlgebra_apply_eq_comp (T : DiskAlgebra ≃ₐ[ℂ] DiskAlgebra)
    (f : DiskAlgebra) (z : ball (0 : ℂ) 1) :
    (T f).1 ⟨z.1, ball_subset_closedBall z.2⟩ =
      f.1 ⟨diskZeroExtend (T diskCoord).1 z.1,
        ball_subset_closedBall (mapsTo_ball_diskZeroExtend_algEquiv_coord T z.2)⟩ := by
  let hw := mapsTo_ball_diskZeroExtend_algEquiv_coord T z.2
  obtain ⟨g, hg⟩ := exists_diskAlgebra_sub_eq_coord_sub_mul f hw
  have hT := congrArg (fun H : DiskAlgebra ↦ (T H).1 ⟨z.1, ball_subset_closedBall z.2⟩) hg
  simp only [map_sub, map_mul, AlgEquiv.commutes] at hT
  have hsub :
      (T f).1 ⟨z.1, ball_subset_closedBall z.2⟩ -
          f.1 ⟨diskZeroExtend (T diskCoord).1 z.1, ball_subset_closedBall hw⟩ =
        ((T diskCoord).1 ⟨z.1, ball_subset_closedBall z.2⟩ -
          diskZeroExtend (T diskCoord).1 z.1) *
          (T g).1 ⟨z.1, ball_subset_closedBall z.2⟩ := by
    simpa [Algebra.algebraMap_eq_smul_one] using hT
  have hzero : (T diskCoord).1 ⟨z.1, ball_subset_closedBall z.2⟩ -
      diskZeroExtend (T diskCoord).1 z.1 = 0 := by
    rw [diskZeroExtend_of_mem (T diskCoord).1 (ball_subset_closedBall z.2), sub_self]
  rw [hzero, zero_mul] at hsub
  exact sub_eq_zero.mp hsub

/-- **Classification of algebra automorphisms of $A(\mathbb{D})$**: every unital
$\mathbb{C}$-algebra automorphism of the disc algebra $A(\mathbb{D})$ is the composition operator
`diskAlgebraCompAut φ` for a unique disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$. -/
theorem existsUnique_discAut_of_diskAlgebra_aut (T : DiskAlgebra ≃ₐ[ℂ] DiskAlgebra) :
    ∃! φ : TauCeti.unitDiscAut, T = diskAlgebraCompAut φ := by
  let f₀ := diskZeroExtend (T diskCoord).1
  let g₀ := diskZeroExtend (T.symm diskCoord).1
  have hf_diff : DifferentiableOn ℂ f₀ (ball (0 : ℂ) 1) := (T diskCoord).2
  have hg_diff : DifferentiableOn ℂ g₀ (ball (0 : ℂ) 1) := (T.symm diskCoord).2
  have hf_maps : MapsTo f₀ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    mapsTo_ball_diskZeroExtend_algEquiv_coord T
  have hg_maps : MapsTo g₀ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    mapsTo_ball_diskZeroExtend_algEquiv_coord T.symm
  have hgf : LeftInvOn g₀ f₀ (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hval := algEquiv_diskAlgebra_apply_eq_comp T (T.symm diskCoord) ⟨z, hz⟩
    rw [AlgEquiv.apply_symm_apply, coe_diskCoord_apply] at hval
    dsimp only [f₀, g₀]
    rw [diskZeroExtend_of_mem (T.symm diskCoord).1 (ball_subset_closedBall (hf_maps hz))]
    exact hval.symm
  have hfg : RightInvOn g₀ f₀ (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hval := algEquiv_diskAlgebra_apply_eq_comp T.symm (T diskCoord) ⟨z, hz⟩
    rw [AlgEquiv.symm_apply_apply, coe_diskCoord_apply] at hval
    dsimp only [f₀, g₀]
    rw [diskZeroExtend_of_mem (T diskCoord).1 (ball_subset_closedBall (hg_maps hz))]
    exact hval.symm
  obtain ⟨u, a, -, hua⟩ :=
    TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
      hf_diff hg_diff hf_maps hg_maps hgf hfg
  let φ : TauCeti.unitDiscAut :=
    ⟨TauCeti.unitDiscStandardAutomorphismEquiv u a,
      TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut u a⟩
  have hφ_eq : ∀ z : ball (0 : ℂ) 1, f₀ z.1 = discAutMap φ z.1 := fun z ↦ by
    let w : Complex.UnitDisc := Complex.UnitDisc.mk z.1 (mem_ball_zero_iff.mp z.2)
    have hw : (w : ℂ) = z.1 := Complex.UnitDisc.coe_mk z.1 _
    rw [← hw, hua w, discAutMap_coe_unitDisc]
  have hT_eq : T = diskAlgebraCompAut φ := by
    ext F : 1
    refine eq_of_eqOn_ball_diskAlgebra fun z ↦ ?_
    rw [algEquiv_diskAlgebra_apply_eq_comp T F z, coe_diskAlgebraCompAut_apply]
    congr 1; apply Subtype.ext
    exact hφ_eq z
  exact ⟨φ, hT_eq, fun ψ hψ ↦ diskAlgebraCompAut_injective (hψ.symm.trans hT_eq)⟩

/-- Every algebra automorphism $T \in A(\mathbb{D}) \simeq_{\mathrm{na}} A(\mathbb{D})$ (bijective,
$\mathbb{C}$-linear, multiplicative self-map) is induced by a unique
$\varphi \in \mathrm{Aut}(\mathbb{D})$. -/
theorem existsUnique_discAut_of_diskAlgebra_nonUnitalAut (T : DiskAlgebra ≃ₙₐ[ℂ] DiskAlgebra) :
    ∃! φ : TauCeti.unitDiscAut, T = toNonUnitalAlgEquiv (diskAlgebraCompAut φ) := by
  obtain ⟨φ, hφ, huniq⟩ :=
    existsUnique_discAut_of_diskAlgebra_aut (toAlgEquivOfUnital T)
  refine ⟨φ, ?_, fun ψ hψ ↦ huniq ψ ?_⟩
  · dsimp only
    rw [← hφ, toNonUnitalAlgEquiv_toAlgEquivOfUnital]
  · dsimp only at hψ ⊢
    rw [hψ, toAlgEquivOfUnital_toNonUnitalAlgEquiv]

/-- The set of all algebra automorphisms of $A(\mathbb{D})$ equals
$\{C_\varphi : \varphi \in \mathrm{Aut}(\mathbb{D})\}$. -/
theorem range_diskAlgebraCompAut_nonUnital :
    Set.range (fun φ : TauCeti.unitDiscAut ↦ toNonUnitalAlgEquiv (diskAlgebraCompAut φ)) =
      Set.univ :=
  Set.eq_univ_iff_forall.mpr fun T ↦
    let ⟨φ, hφ, _⟩ := existsUnique_discAut_of_diskAlgebra_nonUnitalAut T
    ⟨φ, hφ.symm⟩

end CompositionAndAutomorphisms

end Papers.arxiv_2412_03245
