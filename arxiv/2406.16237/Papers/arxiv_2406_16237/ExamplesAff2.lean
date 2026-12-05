module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Matheus Cavalheiro, Alexandre José
   Santana, Eduardo Celso Viscovini, "An accessibility condition for discrete-time linear
   systems on Lie groups", arXiv:2406.16237, https://arxiv.org/abs/2406.16237. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16237.AdRank
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Example 2: Discrete-Time Linear Systems on `Aff(2, ℝ)`

Formalization of Section 3.2, Example 2 (`main.tex` lines 880–958) of Cavalheiro, Santana, and
Viscovini, *An accessibility condition for discrete-time linear systems on Lie groups*
(`arXiv:2406.16237v1`):
* connected 2-dimensional affine Lie group `Aff2Pos = ℝ⁺ ⋉ ℝ` embedded into
  `(TauCeti.AffineGroup ℝ)ᵐᵒᵖ`, with global logarithmic Lie group structure
  `LieGroup 𝓘(ℝ, ℝ × ℝ) ∞ Aff2Pos`;
* tangent adjoint action and Lie brackets on `aff(2, ℝ)` (`lines 885–889`);
* continuous automorphisms `φ_{a,d}(x, y) = (x, a(x - 1) + d y)` and their differentials
  (`lines 891–894`);
* general affine linear step formula (`line 897`) and right-invariant derivative formula
  `d̂ F_u(X) = (h'(u)/h(u) X, g'(u)/h(u) X)` (`lines 916–930`);
* concrete system `(h(u), g(u)) = (e^u, u²)` (`lines 932–957`): `d̂ F_u(X) = (X, 2 X u e^{-u})`,
  `dim W = 2`, `accessibilitySubalgebra = ⊤`, `IsAccessible`, `SatisfiesAdRank ↔ a ≠ 0`,
  regular pair, openness of `R(1)` and `C(1)`, and control set `cl(R(1)) ∩ C(1)` when `a ≠ 0`.

## Main declarations

* `Papers.arxiv_2406_16237.Aff2Pos`, `Papers.arxiv_2406_16237.aff2ToAffineGroupOp`,
  `Papers.arxiv_2406_16237.aff2_lie_bracket`, `Papers.arxiv_2406_16237.aff2Aut`:
  the connected affine Lie group, Lie bracket, and continuous automorphisms.
* `Papers.arxiv_2406_16237.aff2_general_addHatDeriv`,
  `Papers.arxiv_2406_16237.addHatDeriv_F_aff2`:
  right-invariant derivative formulas on `Aff(2, ℝ)`.
* `Papers.arxiv_2406_16237.controlDerivSpan_F_aff2_Icc`,
  `Papers.arxiv_2406_16237.accessibilitySubalgebra_F_aff2_eq_top`,
  `Papers.arxiv_2406_16237.isAccessible_F_aff2`,
  `Papers.arxiv_2406_16237.satisfiesAdRank_F_aff2_iff`,
  `Papers.arxiv_2406_16237.aff2_system_properties`:
  accessibility, ad-rank equivalence `a ≠ 0`, and control-set properties.

## Source correspondence

Compiled `main.tex` (`arXiv:2406.16237v1`):
* Section 3.2, Example 2: lines 880–958.
-/

@[expose] public section

noncomputable section

open Filter Function Manifold Set TauCeti.Lie
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2406_16237

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold


section AffineGroupExample

/-- The connected affine Lie group `Aff(2, ℝ) = ℝ⁺ ⋉ ℝ` (`main.tex` lines 880–883), with
multiplication `(x₁, y₁) * (x₂, y₂) = (x₁ x₂, y₂ + x₂ y₁)`. -/
@[ext]
structure Aff2Pos : Type where
  /-- Positive dilation coordinate `x ∈ ℝ⁺`. -/
  x : ℝ
  /-- Real translation coordinate `y ∈ ℝ`. -/
  y : ℝ
  x_pos : 0 < x

instance instAff2PosTopologicalSpace : TopologicalSpace Aff2Pos :=
  TopologicalSpace.induced (fun p : Aff2Pos ↦ (p.x, p.y)) inferInstance

private lemma continuous_aff2Pos_xy : Continuous (fun p : Aff2Pos ↦ (p.x, p.y)) :=
  continuous_induced_dom

/-- Global homeomorphism `(x, y) ↦ (log x, y)` from `Aff2Pos` onto `ℝ × ℝ`. -/
def aff2ToProdHomeo : Aff2Pos ≃ₜ (ℝ × ℝ) where
  toFun p := (Real.log p.x, p.y)
  invFun q := ⟨Real.exp q.1, q.2, Real.exp_pos q.1⟩
  left_inv p := by
    ext <;> simp [Real.exp_log p.x_pos]
  right_inv q := by
    ext <;> simp
  continuous_toFun := by
    have hxy : Continuous (fun p : Aff2Pos ↦ (p.x, p.y)) := continuous_induced_dom
    exact (Real.continuousOn_log.comp_continuous (continuous_fst.comp hxy)
      fun (p : Aff2Pos) ↦ p.x_pos.ne').prodMk (continuous_snd.comp hxy)
  continuous_invFun :=
    continuous_induced_rng.mpr ((Real.continuous_exp.comp continuous_fst).prodMk continuous_snd)

@[simp]
theorem aff2ToProdHomeo_apply (p : Aff2Pos) :
    aff2ToProdHomeo p = (Real.log p.x, p.y) := rfl

@[simp]
theorem aff2ToProdHomeo_symm_apply (q : ℝ × ℝ) :
    aff2ToProdHomeo.symm q = ⟨Real.exp q.1, q.2, Real.exp_pos q.1⟩ := rfl

instance instAff2PosT2Space : T2Space Aff2Pos :=
  aff2ToProdHomeo.isEmbedding.t2Space

instance instAff2PosMul : Mul Aff2Pos where
  mul p q := ⟨p.x * q.x, q.y + q.x * p.y, mul_pos p.x_pos q.x_pos⟩

instance instAff2PosOne : One Aff2Pos where
  one := ⟨1, 0, zero_lt_one⟩

instance instAff2PosInv : Inv Aff2Pos where
  inv p := ⟨p.x⁻¹, -p.y / p.x, inv_pos.mpr p.x_pos⟩

@[simp] theorem Aff2Pos.mul_x (p q : Aff2Pos) : (p * q).x = p.x * q.x := rfl
@[simp] theorem Aff2Pos.mul_y (p q : Aff2Pos) : (p * q).y = q.y + q.x * p.y := rfl
@[simp] theorem Aff2Pos.one_x : (1 : Aff2Pos).x = 1 := rfl
@[simp] theorem Aff2Pos.one_y : (1 : Aff2Pos).y = 0 := rfl
@[simp] theorem Aff2Pos.inv_x (p : Aff2Pos) : p⁻¹.x = p.x⁻¹ := rfl
@[simp] theorem Aff2Pos.inv_y (p : Aff2Pos) : p⁻¹.y = -p.y / p.x := rfl

instance instAff2PosGroup : Group Aff2Pos where
  mul_assoc p q r := by
    apply Aff2Pos.ext
    · simp [mul_assoc]
    · simp only [Aff2Pos.mul_y, Aff2Pos.mul_x]
      ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by
    have hx : p.x ≠ 0 := p.x_pos.ne'
    apply Aff2Pos.ext
    · simp [hx]
    · simp only [Aff2Pos.mul_y, Aff2Pos.inv_y, Aff2Pos.one_y]
      field_simp [hx]
      ring

/-- Canonical embedding of `Aff2Pos` into the opposite group of `TauCeti.AffineGroup ℝ`, whose
image is the connected component `{g | 0 < (g.unop.right : ℝ)}`. -/
def aff2ToAffineGroupOp : Aff2Pos →* (TauCeti.AffineGroup ℝ)ᵐᵒᵖ where
  toFun p := MulOpposite.op ⟨Multiplicative.ofAdd p.y, Units.mk0 p.x p.x_pos.ne'⟩
  map_one' := by
    apply MulOpposite.unop_injective
    apply SemidirectProduct.ext <;> simp
  map_mul' p q := by
    apply MulOpposite.unop_injective
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      simp [SemidirectProduct.mul_left]
    · apply Units.ext
      simp [SemidirectProduct.mul_right, mul_comm]

theorem aff2ToAffineGroupOp_injective : Function.Injective aff2ToAffineGroupOp := by
  intro p q h
  have hu := congrArg MulOpposite.unop h
  ext
  · simpa [aff2ToAffineGroupOp] using congrArg (fun g : TauCeti.AffineGroup ℝ ↦ (g.right : ℝ)) hu
  · simpa [aff2ToAffineGroupOp] using congrArg (fun g : TauCeti.AffineGroup ℝ ↦ g.left.toAdd) hu

theorem range_aff2ToAffineGroupOp :
    Set.range aff2ToAffineGroupOp =
      {g : (TauCeti.AffineGroup ℝ)ᵐᵒᵖ | 0 < (g.unop.right : ℝ)} := by
  ext g
  constructor
  · rintro ⟨p, rfl⟩
    simpa [aff2ToAffineGroupOp] using p.x_pos
  · intro hg
    refine ⟨⟨(g.unop.right : ℝ), g.unop.left.toAdd, hg⟩, ?_⟩
    apply MulOpposite.unop_injective
    apply SemidirectProduct.ext
    · exact Multiplicative.ext (by simp [aff2ToAffineGroupOp])
    · apply Units.ext
      simp [aff2ToAffineGroupOp]

@[instance_reducible]
instance instAff2PosChartedSpace : ChartedSpace (ℝ × ℝ) Aff2Pos :=
  aff2ToProdHomeo.pullbackChartedSpace

instance instAff2PosIsManifold : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ Aff2Pos :=
  aff2ToProdHomeo.pullback_isManifold 𝓘(ℝ, ℝ × ℝ) ∞

/-- Global `C^∞` coordinate diffeomorphism `Aff2Pos ≃ₘ^∞ (ℝ × ℝ)`. -/
def aff2ToProdDiffeo : Aff2Pos ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
  aff2ToProdHomeo.pullbackDiffeomorph 𝓘(ℝ, ℝ × ℝ) ∞

instance instAff2PosLieGroup : LieGroup 𝓘(ℝ, ℝ × ℝ) ∞ Aff2Pos where
  contMDiff_mul := by
    let φ := aff2ToProdDiffeo
    have hφ1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : Aff2Pos × Aff2Pos ↦ φ p.1) :=
      φ.contMDiff.comp contMDiff_fst
    have hφ2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : Aff2Pos × Aff2Pos ↦ φ p.2) :=
      φ.contMDiff.comp contMDiff_snd
    have hx1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Aff2Pos × Aff2Pos ↦ (φ p.1).1) :=
      (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.comp hφ1
    have hy1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Aff2Pos × Aff2Pos ↦ (φ p.1).2) :=
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.comp hφ1
    have hx2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Aff2Pos × Aff2Pos ↦ (φ p.2).1) :=
      (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.comp hφ2
    have hy2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Aff2Pos × Aff2Pos ↦ (φ p.2).2) :=
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.comp hφ2
    have hpair : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : Aff2Pos × Aff2Pos ↦
          ((φ p.1).1 + (φ p.2).1, (φ p.2).2 + Real.exp (φ p.2).1 * (φ p.1).2)) :=
      (hx1.add hx2).prodMk_space (hy2.add ((Real.contDiff_exp.contMDiff.comp hx2).mul hy1))
    have hcomp : (fun p : Aff2Pos × Aff2Pos ↦ p.1 * p.2) =
        fun p : Aff2Pos × Aff2Pos ↦
          φ.symm ((φ p.1).1 + (φ p.2).1, (φ p.2).2 + Real.exp (φ p.2).1 * (φ p.1).2) := by
      funext ⟨p, q⟩
      ext <;>
        simp [φ, aff2ToProdDiffeo, Homeomorph.coe_pullbackDiffeomorph,
          Homeomorph.coe_pullbackDiffeomorph_symm, Real.exp_add, Real.exp_log p.x_pos,
          Real.exp_log q.x_pos]
    rw [hcomp]
    exact φ.symm.contMDiff.comp hpair
  contMDiff_inv := by
    let φ := aff2ToProdDiffeo
    let ι : ℝ × ℝ → ℝ × ℝ := fun q ↦ (-q.1, -(Real.exp (-q.1)) * q.2)
    have hι : ContDiff ℝ ∞ ι :=
      contDiff_fst.neg.prodMk ((Real.contDiff_exp.comp contDiff_fst.neg).neg.mul contDiff_snd)
    have hcomp : (fun p : Aff2Pos ↦ p⁻¹) = φ.symm ∘ ι ∘ φ := by
      funext p
      ext
      · simp [ι, φ, aff2ToProdDiffeo, Homeomorph.coe_pullbackDiffeomorph,
          Homeomorph.coe_pullbackDiffeomorph_symm, Real.exp_neg, Real.exp_log p.x_pos]
      · simp [ι, φ, aff2ToProdDiffeo, Homeomorph.coe_pullbackDiffeomorph,
          Homeomorph.coe_pullbackDiffeomorph_symm, Real.exp_neg, Real.exp_log p.x_pos,
          div_eq_inv_mul, neg_mul]
    rw [hcomp]
    exact φ.symm.contMDiff.comp (hι.contMDiff.comp φ.contMDiff)

private lemma mfderiv_aff2ToProdHomeo (p : Aff2Pos) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (aff2ToProdHomeo : Aff2Pos → ℝ × ℝ) p v : ℝ × ℝ) =
      (v : ℝ × ℝ) := by
  have hφ : (aff2ToProdDiffeo : Aff2Pos → ℝ × ℝ) = aff2ToProdHomeo :=
    Homeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, ℝ × ℝ) ∞ aff2ToProdHomeo
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (aff2ToProdHomeo : Aff2Pos → ℝ × ℝ) p :=
    hφ ▸ (aff2ToProdDiffeo.contMDiff.mdifferentiable (by simp)) p
  rw [← mvfderiv_apply_eq_mfderiv_apply, hdiff.mvfderiv]
  have hwr : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) p aff2ToProdHomeo = id := by
    ext q <;> simp [writtenInExtChartAt]
  rw [hwr, (𝓘(ℝ, ℝ × ℝ)).range_eq_univ, fderivWithin_univ, fderiv_id]
  rfl

private lemma mfderiv_aff2ToProdHomeo_symm (q : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (aff2ToProdHomeo.symm : ℝ × ℝ → Aff2Pos) q v : ℝ × ℝ) =
      (v : ℝ × ℝ) := by
  have hφ : (aff2ToProdDiffeo : Aff2Pos → ℝ × ℝ) = aff2ToProdHomeo :=
    Homeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, ℝ × ℝ) ∞ aff2ToProdHomeo
  have hφ_symm : (aff2ToProdDiffeo.symm : ℝ × ℝ → Aff2Pos) = aff2ToProdHomeo.symm :=
    Homeomorph.coe_pullbackDiffeomorph_symm 𝓘(ℝ, ℝ × ℝ) ∞ aff2ToProdHomeo
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (aff2ToProdHomeo : Aff2Pos → ℝ × ℝ) (aff2ToProdHomeo.symm q) :=
    hφ ▸ (aff2ToProdDiffeo.contMDiff.mdifferentiable (by simp)) _
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (aff2ToProdHomeo.symm : ℝ × ℝ → Aff2Pos) q :=
    hφ_symm ▸ (aff2ToProdDiffeo.symm.contMDiff.mdifferentiable (by simp)) q
  have hcomp := mfderiv_comp_apply q h1 h2 v
  have hid : ((aff2ToProdHomeo : Aff2Pos → ℝ × ℝ) ∘ aff2ToProdHomeo.symm) = id := by
    ext x <;> simp
  rw [hid, mfderiv_id] at hcomp
  have hself := mfderiv_aff2ToProdHomeo (aff2ToProdHomeo.symm q)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) aff2ToProdHomeo.symm q v)
  refine hself.symm.trans ?_
  rw [← hcomp]
  rfl

private lemma aff2_mfderiv_conj (f : ℝ × ℝ → ℝ × ℝ) (p : Aff2Pos)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun q : Aff2Pos ↦ aff2ToProdHomeo.symm (f (aff2ToProdHomeo q))) p v : ℝ × ℝ) =
      fderiv ℝ f (aff2ToProdHomeo p) (v : ℝ × ℝ) := by
  have hφ : (aff2ToProdDiffeo : Aff2Pos → ℝ × ℝ) = aff2ToProdHomeo :=
    Homeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, ℝ × ℝ) ∞ aff2ToProdHomeo
  have hφ_symm : (aff2ToProdDiffeo.symm : ℝ × ℝ → Aff2Pos) = aff2ToProdHomeo.symm :=
    Homeomorph.coe_pullbackDiffeomorph_symm 𝓘(ℝ, ℝ × ℝ) ∞ aff2ToProdHomeo
  by_cases hf : DifferentiableAt ℝ f (aff2ToProdHomeo p)
  · have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (aff2ToProdHomeo : Aff2Pos → ℝ × ℝ) p :=
      hφ ▸ (aff2ToProdDiffeo.contMDiff.mdifferentiable (by simp)) p
    have hB : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (aff2ToProdHomeo.symm : ℝ × ℝ → Aff2Pos) (f (aff2ToProdHomeo p)) :=
      hφ_symm ▸ (aff2ToProdDiffeo.symm.contMDiff.mdifferentiable (by simp)) _
    have hc1 := mfderiv_comp_apply p hB (hf.mdifferentiableAt.comp p hA) v
    have hc2 := mfderiv_comp_apply p hf.mdifferentiableAt hA v
    change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (aff2ToProdHomeo.symm ∘ (f ∘ aff2ToProdHomeo)) p v : ℝ × ℝ) = _
    rw [hc1, hc2, mfderiv_aff2ToProdHomeo_symm, mfderiv_eq_fderiv]
    exact congrArg (fderiv ℝ f (aff2ToProdHomeo p)) (mfderiv_aff2ToProdHomeo p v)
  · have hnd : ¬ MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun q : Aff2Pos ↦ aff2ToProdHomeo.symm (f (aff2ToProdHomeo q))) p := by
      intro hF
      have hf_eq : f = (aff2ToProdHomeo : Aff2Pos → ℝ × ℝ) ∘
          (fun q ↦ aff2ToProdHomeo.symm (f (aff2ToProdHomeo q))) ∘ aff2ToProdHomeo.symm := by
        ext x <;> simp
      have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
          (aff2ToProdHomeo.symm : ℝ × ℝ → Aff2Pos) (aff2ToProdHomeo p) :=
        hφ_symm ▸ (aff2ToProdDiffeo.symm.contMDiff.mdifferentiable (by simp)) _
      have hB : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
          (aff2ToProdHomeo : Aff2Pos → ℝ × ℝ)
          (aff2ToProdHomeo.symm (f (aff2ToProdHomeo (aff2ToProdHomeo.symm
            (aff2ToProdHomeo p))))) :=
        hφ ▸ (aff2ToProdDiffeo.contMDiff.mdifferentiable (by simp)) _
      have hF' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
          (fun q : Aff2Pos ↦ aff2ToProdHomeo.symm (f (aff2ToProdHomeo q)))
          (aff2ToProdHomeo.symm (aff2ToProdHomeo p)) := by
        rw [aff2ToProdHomeo.symm_apply_apply p]
        exact hF
      have hf_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f (aff2ToProdHomeo p) := by
        rw [hf_eq]
        exact hB.comp (aff2ToProdHomeo p) (hF'.comp (aff2ToProdHomeo p) hA)
      exact hf hf_md.differentiableAt
    rw [mfderiv_zero_of_not_mdifferentiableAt hnd, fderiv_zero_of_not_differentiableAt hf]
    rfl

private def aff2ToVec : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos ≃ₗ[ℝ] ℝ × ℝ :=
  LinearEquiv.refl ℝ (ℝ × ℝ)

/-- Explicit tangent adjoint `Ad(g)(Z)` on `Aff2Pos` in logarithmic identity coordinates. -/
theorem aff2_tangentAd (g : Aff2Pos) (Z : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos) :
    (TauCeti.Lie.tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) g Z : ℝ × ℝ) =
      (Z.1, g.x⁻¹ * (Z.2 + g.y * Z.1)) := by
  let f : ℝ × ℝ → ℝ × ℝ :=
    fun vw ↦ (vw.1, g.x⁻¹ * vw.2 + g.x⁻¹ * (Real.exp vw.1 - 1) * g.y)
  have hfun : (conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) g : Aff2Pos → Aff2Pos) =
      fun q ↦ aff2ToProdHomeo.symm (f (aff2ToProdHomeo q)) := by
    funext q
    have hx : g.x ≠ 0 := g.x_pos.ne'
    ext
    · simp [f, TauCeti.Lie.conjDiffeomorph_apply, Real.exp_log q.x_pos]
      field_simp [hx]
    · simp [f, TauCeti.Lie.conjDiffeomorph_apply, Real.exp_log q.x_pos]
      field_simp [hx]
      ring
  have h1 : aff2ToProdHomeo (1 : Aff2Pos) = (0, 0) := by simp
  have hf_deriv : HasFDerivAt f
      ({ toFun := fun z : ℝ × ℝ ↦ (z.1, g.x⁻¹ * (z.2 + g.y * z.1))
         map_add' := fun a b ↦ by ext <;> simp; ring
         map_smul' := fun c a ↦ by ext <;> simp; ring } : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (0, 0) := by
    have hf1 : HasFDerivAt (fun vw : ℝ × ℝ ↦ vw.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
    have hterm1 : HasFDerivAt (fun vw : ℝ × ℝ ↦ g.x⁻¹ * vw.2)
        (g.x⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul g.x⁻¹
    have hexp0 : HasFDerivAt (fun vw : ℝ × ℝ ↦ Real.exp vw.1 - 1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
      have he := ((Real.hasDerivAt_exp 0).hasFDerivAt.comp (0, 0)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).sub_const 1
      refine he.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro z
      simp
    have hterm2 := (hexp0.const_mul g.x⁻¹).mul_const g.y
    convert hf1.prodMk (hterm1.add hterm2) using 1
    ext <;> simp; ring
  rw [TauCeti.Lie.tangentAd_apply, TauCeti.Lie.adjointContinuousLinearMap_apply]
  change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
    (conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) g) 1 Z : ℝ × ℝ) = _
  rw [hfun, aff2_mfderiv_conj, h1, hf_deriv.fderiv]
  rfl

/-- Left-invariant and right-invariant Lie brackets on `Aff2Pos` (`main.tex` line 887):
the Mathlib left-invariant bracket is `⁅(x, y), (z, w)⁆ = (0, y z - x w)`, while the
right-invariant bracket of the paper is `-⁅(x, y), (z, w)⁆ = (0, x w - y z)`. -/
theorem aff2_lie_bracket (X Y : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos) :
    (show ℝ × ℝ from (⁅X, Y⁆ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos)) =
        (0, X.2 * Y.1 - X.1 * Y.2) ∧
      (show ℝ × ℝ from (-⁅X, Y⁆ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos)) =
        (0, X.1 * Y.2 - X.2 * Y.1) := by
  let y1 : ℝ := (aff2ToVec Y).1
  let y2 : ℝ := (aff2ToVec Y).2
  have had_eq :
      (fun g : Aff2Pos ↦ show ℝ × ℝ from TauCeti.Lie.tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) g Y) =
      fun q ↦ (fun uw : ℝ × ℝ ↦ (y1, Real.exp (-uw.1) * (y2 + uw.2 * y1)))
        (aff2ToProdHomeo q) := by
    funext q
    rw [aff2_tangentAd]
    change (Y.1, q.x⁻¹ * (Y.2 + q.y * Y.1)) =
      (Y.1, Real.exp (-Real.log q.x) * (Y.2 + q.y * Y.1))
    simp [Real.exp_neg, Real.exp_log q.x_pos]
  let ψ : ℝ × ℝ → ℝ × ℝ := fun uw ↦ (y1, Real.exp (-uw.1) * (y2 + uw.2 * y1))
  have hψ_deriv : HasFDerivAt ψ
      ({ toFun := fun v : ℝ × ℝ ↦ (0, v.2 * y1 - v.1 * y2)
         map_add' := fun a b ↦ by ext <;> simp; ring
         map_smul' := fun c a ↦ by ext <;> simp; ring } : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (0, 0) := by
    have he1 : HasFDerivAt (fun uw : ℝ × ℝ ↦ Real.exp (-uw.1))
        (-ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
      have h1 := (Real.hasDerivAt_exp (-(0 : ℝ))).hasFDerivAt.comp (0, 0)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).neg
      refine h1.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro z
      simp
    have he2 : HasFDerivAt (fun uw : ℝ × ℝ ↦ y2 + uw.2 * y1)
        (y1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      have h1 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (0, 0))).mul_const y1).const_add
        y2
      simpa [smul_apply, smul_eq_mul, mul_comm] using h1
    have hprod := he1.mul he2
    convert (hasFDerivAt_const y1 (0, 0)).prodMk hprod using 1
    ext <;> simp
  have hleft :
      (show ℝ × ℝ from (⁅X, Y⁆ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos)) =
        (0, X.2 * Y.1 - X.1 * Y.2) := by
    have hmv := (TauCeti.Lie.mvfderiv_tangentAd_apply_one (I := 𝓘(ℝ, ℝ × ℝ)) X Y).symm
    change (show ℝ × ℝ from LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos) X Y) = _
    rw [hmv, had_eq]
    have h1 : aff2ToProdHomeo (1 : Aff2Pos) = (0, 0) := by simp
    have hφ : (aff2ToProdDiffeo : Aff2Pos → ℝ × ℝ) = aff2ToProdHomeo :=
      Homeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, ℝ × ℝ) ∞ aff2ToProdHomeo
    have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := 𝓘(ℝ, ℝ × ℝ))
      (g := (aff2ToProdHomeo : Aff2Pos → ℝ × ℝ)) (φ := ψ) (x := (1 : Aff2Pos))
      (h1 ▸ hψ_deriv.differentiableAt)
      (hφ ▸ (aff2ToProdDiffeo.contMDiff.mdifferentiable (by simp)) 1) X
    have hX0 : mvfderiv 𝓘(ℝ, ℝ × ℝ) (aff2ToProdHomeo : Aff2Pos → ℝ × ℝ) 1 X = aff2ToVec X := by
      rw [mvfderiv_apply_eq_mfderiv_apply]
      exact mfderiv_aff2ToProdHomeo 1 X
    change mvfderiv 𝓘(ℝ, ℝ × ℝ) (ψ ∘ aff2ToProdHomeo) 1 X = _
    rw [hcomp, h1, hψ_deriv.fderiv, hX0]
    rfl
  refine ⟨hleft, ?_⟩
  have hneg :
      (show ℝ × ℝ from (-⁅X, Y⁆ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos)) =
        -(show ℝ × ℝ from (⁅X, Y⁆ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos)) := rfl
  rw [hneg, hleft]
  ext <;> simp

/-- Continuous group automorphisms `φ_{a,d}(x, y) = (x, a(x - 1) + d y)` of `Aff2Pos`
(`main.tex` line 893) for `a : ℝ` and `d ≠ 0`. -/
def aff2Aut (a d : ℝ) (hd : d ≠ 0) : Aff2Pos ≃* Aff2Pos where
  toFun p := ⟨p.x, a * (p.x - 1) + d * p.y, p.x_pos⟩
  invFun p := ⟨p.x, (-a / d) * (p.x - 1) + d⁻¹ * p.y, p.x_pos⟩
  left_inv p := by
    apply Aff2Pos.ext
    · rfl
    · dsimp only
      field_simp [hd]
      ring
  right_inv p := by
    apply Aff2Pos.ext
    · rfl
    · dsimp only
      field_simp [hd]
      ring
  map_mul' p q := by
    apply Aff2Pos.ext
    · rfl
    · simp only [Aff2Pos.mul_x, Aff2Pos.mul_y]
      ring

@[simp]
theorem aff2Aut_x (a d : ℝ) (hd : d ≠ 0) (p : Aff2Pos) : (aff2Aut a d hd p).x = p.x := rfl

@[simp]
theorem aff2Aut_y (a d : ℝ) (hd : d ≠ 0) (p : Aff2Pos) :
    (aff2Aut a d hd p).y = a * (p.x - 1) + d * p.y := rfl

theorem continuous_aff2Aut (a d : ℝ) (hd : d ≠ 0) : Continuous (aff2Aut a d hd) :=
  continuous_induced_rng.mpr
    ((continuous_fst.comp continuous_aff2Pos_xy).prodMk
      ((continuous_const.mul
          ((continuous_fst.comp continuous_aff2Pos_xy).sub continuous_const)).add
        (continuous_const.mul (continuous_snd.comp continuous_aff2Pos_xy))))

theorem continuous_aff2Aut_symm (a d : ℝ) (hd : d ≠ 0) : Continuous (aff2Aut a d hd).symm :=
  continuous_induced_rng.mpr
    ((continuous_fst.comp continuous_aff2Pos_xy).prodMk
      ((continuous_const.mul
          ((continuous_fst.comp continuous_aff2Pos_xy).sub continuous_const)).add
        (continuous_const.mul (continuous_snd.comp continuous_aff2Pos_xy))))

/-- Infinitesimal differential of `φ_{a,d}` at `(1, 0)`:
`d(φ_{a,d})_1 (v₁, v₂) = (v₁, a v₁ + d v₂)`. -/
theorem groupLieAlgebraMap_aff2Aut (a d : ℝ) (hd : d ≠ 0)
    (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos) :
    ((aff2Aut a d hd).toMonoidHom.groupLieAlgebraMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) v : ℝ × ℝ) =
      (v.1, a * v.1 + d * v.2) := by
  let f : ℝ × ℝ → ℝ × ℝ := fun uw ↦ (uw.1, a * (Real.exp uw.1 - 1) + d * uw.2)
  have hfun : ((aff2Aut a d hd).toMonoidHom : Aff2Pos → Aff2Pos) =
      fun q ↦ aff2ToProdHomeo.symm (f (aff2ToProdHomeo q)) := by
    funext q
    ext <;> simp [f, Real.exp_log q.x_pos]
  have hf_deriv : HasFDerivAt f
      ({ toFun := fun z : ℝ × ℝ ↦ (z.1, a * z.1 + d * z.2)
         map_add' := fun p q ↦ by ext <;> simp; ring
         map_smul' := fun c p ↦ by ext <;> simp; ring } : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (0, 0) := by
    have he : HasFDerivAt (fun uw : ℝ × ℝ ↦ Real.exp uw.1 - 1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
      have h0 := ((Real.hasDerivAt_exp 0).hasFDerivAt.comp (0, 0)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).sub_const 1
      refine h0.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro z
      simp
    convert (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk
      ((he.const_mul a).add ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul d)) using 1
    ext <;> simp
  have h1 : aff2ToProdHomeo (1 : Aff2Pos) = (0, 0) := by simp
  rw [MonoidHom.groupLieAlgebraMap_apply]
  change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
    ((aff2Aut a d hd).toMonoidHom : Aff2Pos → Aff2Pos) 1 v : ℝ × ℝ) = _
  rw [hfun, aff2_mfderiv_conj, h1, hf_deriv.fderiv]
  rfl

/-- Right-invariant derivative formula `d̂ F_u(X) = (h'(u)/h(u) X, g'(u)/h(u) X)` for a general
differentiable control curve `F(u) = (h(u), g(u))` on `Aff(2, ℝ)` (`main.tex` lines 896–930). -/
theorem aff2_general_addHatDeriv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h g : V → ℝ} (hpos : ∀ w, 0 < h w) {u : V}
    (hh : DifferentiableAt ℝ h u) (hg : DifferentiableAt ℝ g u) (X : V) :
    let F : V → Aff2Pos := fun w ↦ ⟨h w, g w, hpos w⟩
    (addHatDeriv 𝓘(ℝ, ℝ × ℝ) F u X : ℝ × ℝ) =
      (fderiv ℝ h u X / h u, fderiv ℝ g u X / h u) := by
  intro F
  have hφ_symm : (aff2ToProdDiffeo.symm : ℝ × ℝ → Aff2Pos) = aff2ToProdHomeo.symm :=
    Homeomorph.coe_pullbackDiffeomorph_symm 𝓘(ℝ, ℝ × ℝ) ∞ aff2ToProdHomeo
  let cF : V → ℝ × ℝ := fun w ↦ (Real.log (h w), g w)
  have hlog : DifferentiableAt ℝ (fun w ↦ Real.log (h w)) u :=
    (Real.hasDerivAt_log (hpos u).ne').differentiableAt.comp u hh
  have hcF_diff : DifferentiableAt ℝ cF u := hlog.prodMk hg
  have hF_eq : F = fun w ↦ aff2ToProdHomeo.symm (cF w) := by
    funext w; ext <;> simp [cF, F, Real.exp_log (hpos w)]
  have hF_diff : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) F u := by
    rw [hF_eq]
    exact (hφ_symm ▸ (aff2ToProdDiffeo.symm.contMDiff.mdifferentiable (by simp)) (cF u)).comp u
      hcF_diff.mdifferentiableAt
  let φ : ℝ × ℝ → ℝ × ℝ :=
    fun uw ↦ (uw.1 - Real.log (h u), (uw.2 - g u) / h u)
  have hcomp_eq : (fun w ↦ F w * (F u)⁻¹) =
      fun w ↦ aff2ToProdHomeo.symm (φ (cF w)) := by
    funext w
    have hhu : h u ≠ 0 := (hpos u).ne'
    ext
    · simp [φ, cF, F, Real.exp_sub, Real.exp_log (hpos w), Real.exp_log (hpos u), div_eq_mul_inv]
    · simp [φ, cF, F]
      field_simp [hhu]
      ring
  have hφ_deriv : HasFDerivAt φ
      ({ toFun := fun z : ℝ × ℝ ↦ (z.1, z.2 / h u)
         map_add' := fun a b ↦ by ext <;> simp; ring
         map_smul' := fun c a ↦ by ext <;> simp; ring } : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (cF u) := by
    have h1 : HasFDerivAt (fun uw : ℝ × ℝ ↦ uw.1 - Real.log (h u))
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (cF u) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).sub_const _
    have h2 : HasFDerivAt (fun uw : ℝ × ℝ ↦ (uw.2 - g u) / h u)
        ((h u)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (cF u) := by
      have hdiv : HasFDerivAt (fun uw : ℝ × ℝ ↦ (uw.2 - g u) * (h u)⁻¹)
          (((h u)⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (cF u) := by
        simpa [smul_comm] using
          ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).sub_const (g u)).mul_const (h u)⁻¹
      simpa [div_eq_mul_inv] using hdiv
    convert h1.prodMk h2 using 1
    ext <;> simp [div_eq_inv_mul]
  let _ : ContMDiffMul 𝓘(ℝ, ℝ × ℝ) 1 Aff2Pos := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  have hR_diff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (· * (F u)⁻¹) (F u) :=
    ((contMDiff_mul_right (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1)
      (a := (F u)⁻¹)).mdifferentiable one_ne_zero) (F u)
  rw [addHatDeriv_apply]
  let X' : TangentSpace 𝓘(ℝ, V) u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm X
  have hX' : (X' : V) = X := NormedSpace.fromTangentSpace_symm_apply u X
  have hc_top : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (· * (F u)⁻¹) (F u)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) F u X') =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) (fun w ↦ F w * (F u)⁻¹) u X' :=
    (mfderiv_comp_apply u hR_diff hF_diff X').symm
  change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (· * (F u)⁻¹) (F u)
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) F u X') : ℝ × ℝ) = _
  rw [hc_top, hcomp_eq]
  change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ × ℝ) (aff2ToProdHomeo.symm ∘ (φ ∘ cF)) u X' : ℝ × ℝ) = _
  have hc_aff := mfderiv_comp_apply u
    (hφ_symm ▸ (aff2ToProdDiffeo.symm.contMDiff.mdifferentiable (by simp)) (φ (cF u)))
    (hφ_deriv.differentiableAt.mdifferentiableAt.comp u hcF_diff.mdifferentiableAt) X'
  rw [hc_aff, mfderiv_aff2ToProdHomeo_symm, mfderiv_eq_fderiv]
  have hf_chain :
      (↑((NormedSpace.fromTangentSpace (𝕜 := ℝ) ((φ ∘ cF) u)).symm
        (fderiv ℝ (φ ∘ cF) u (NormedSpace.fromTangentSpace (𝕜 := ℝ) u X'))) : ℝ × ℝ) =
        fderiv ℝ (φ ∘ cF) u X := by
    exact congrArg (fderiv ℝ (φ ∘ cF) u) hX'
  change (↑((NormedSpace.fromTangentSpace (𝕜 := ℝ) ((φ ∘ cF) u)).symm
    (fderiv ℝ (φ ∘ cF) u (NormedSpace.fromTangentSpace (𝕜 := ℝ) u X'))) : ℝ × ℝ) = _
  rw [hf_chain, fderiv_comp u hφ_deriv.differentiableAt hcF_diff, hφ_deriv.fderiv,
    ContinuousLinearMap.comp_apply]
  have hf_cF : fderiv ℝ cF u X = (fderiv ℝ h u X / h u, fderiv ℝ g u X) := by
    have hc_log := (Real.hasDerivAt_log (hpos u).ne').hasFDerivAt.comp u hh.hasFDerivAt
    have hprod := (hc_log.prodMk hg.hasFDerivAt).fderiv
    change fderiv ℝ cF u = _ at hprod
    rw [hprod]
    ext <;> simp [div_eq_inv_mul, mul_comm]
  change ((fderiv ℝ cF u X).1, (fderiv ℝ cF u X).2 / h u) = _
  rw [hf_cF]

/-- Explicit affine linear system step map (`main.tex` line 897):
`f_u(x, y) = (h(u) x, a(x - 1) + d y + g(u) x)`. -/
theorem aff2Step_apply {V : Type*} {h g : V → ℝ} (hpos : ∀ w, 0 < h w)
    (a d : ℝ) (hd : d ≠ 0) (u : V) (p : Aff2Pos) :
    let F : V → Aff2Pos := fun w ↦ ⟨h w, g w, hpos w⟩
    (linearStep F (aff2Aut a d hd) u p).x = h u * p.x ∧
      (linearStep F (aff2Aut a d hd) u p).y = a * (p.x - 1) + d * p.y + g u * p.x := by
  refine ⟨rfl, ?_⟩
  change a * (p.x - 1) + d * p.y + p.x * g u = _
  ring

/-- Control curve `F(u) = (e^u, u²)` for the `Aff(2, ℝ)` system (`main.tex` line 932). -/
def F_aff2 (u : ℝ) : Aff2Pos :=
  ⟨Real.exp u, u ^ 2, Real.exp_pos u⟩

theorem F_aff2_zero : F_aff2 0 = 1 := by
  ext <;> simp [F_aff2]

theorem contMDiff_F_aff2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ F_aff2 := by
  have hcomp : F_aff2 = fun u : ℝ ↦ aff2ToProdDiffeo.symm (u, u ^ 2) := by
    funext u
    ext <;> simp [F_aff2, aff2ToProdDiffeo, Homeomorph.coe_pullbackDiffeomorph_symm]
  rw [hcomp]
  exact aff2ToProdDiffeo.symm.contMDiff.comp
    ((contDiff_id.prodMk (contDiff_id.pow 2)).contMDiff)

/-- Right-invariant derivative formula `d̂ F_u(X) = (X, 2 X u e^{-u})` (`main.tex` line 935). -/
theorem addHatDeriv_F_aff2 (u X : ℝ) :
    (addHatDeriv 𝓘(ℝ, ℝ × ℝ) F_aff2 u X : ℝ × ℝ) = (X, 2 * X * u * Real.exp (-u)) := by
  have hg_diff : DifferentiableAt ℝ (fun w : ℝ ↦ w ^ 2) u := differentiableAt_id.pow 2
  have h := aff2_general_addHatDeriv Real.exp_pos (Real.differentiableAt_exp (x := u)) hg_diff X
  change (addHatDeriv 𝓘(ℝ, ℝ × ℝ) F_aff2 u X : ℝ × ℝ) = _ at h
  rw [h]
  have he : fderiv ℝ Real.exp u X = X * Real.exp u := by
    rw [(Real.hasDerivAt_exp u).hasFDerivAt.fderiv]
    simp
  have hg : fderiv ℝ (fun w : ℝ ↦ w ^ 2) u X = 2 * u * X := by
    have hp := ((hasDerivAt_pow 2 u).hasFDerivAt).fderiv
    change fderiv ℝ (fun w : ℝ ↦ w ^ 2) u = _ at hp
    rw [hp]
    simp
    ring
  rw [he, hg, Real.exp_neg]
  have hexp : Real.exp u ≠ 0 := Real.exp_ne_zero u
  refine Prod.ext ?_ ?_
  · field_simp [hexp]
  · field_simp [hexp]

/-- Whenever `0 ∈ U` and `U` contains a nonzero element, `W = controlDerivSpan 𝓘(ℝ, ℝ × ℝ) F_aff2 U`
equals `⊤` (`dim W = 2`, `main.tex` lines 940–943). -/
theorem controlDerivSpan_F_aff2_eq_top {U : Set ℝ} (h0 : (0 : ℝ) ∈ U)
    {u₀ : ℝ} (hu₀ : u₀ ∈ U) (hne : u₀ ≠ 0) :
    controlDerivSpan 𝓘(ℝ, ℝ × ℝ) F_aff2 U = ⊤ := by
  let W := controlDerivSpan 𝓘(ℝ, ℝ × ℝ) F_aff2 U
  let e₁ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos := aff2ToVec.symm (1, 0)
  let v₂ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos :=
    aff2ToVec.symm (1, 2 * u₀ * Real.exp (-u₀))
  let d₀ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos :=
    aff2ToVec.symm (0, 2 * u₀ * Real.exp (-u₀))
  let e₂ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos := aff2ToVec.symm (0, 1)
  have hv1 : e₁ ∈ W := by
    have hmem := mem_controlDerivSpan_of_mem 𝓘(ℝ, ℝ × ℝ) (F := F_aff2) h0 1
    have heq : addHatDeriv 𝓘(ℝ, ℝ × ℝ) F_aff2 0 1 = e₁ := by
      apply aff2ToVec.injective
      simp only [e₁, LinearEquiv.apply_symm_apply]
      exact (addHatDeriv_F_aff2 0 1).trans (Prod.ext rfl (by norm_num))
    exact heq ▸ hmem
  have hv2 : v₂ ∈ W := by
    have hmem := mem_controlDerivSpan_of_mem 𝓘(ℝ, ℝ × ℝ) (F := F_aff2) hu₀ 1
    have heq : addHatDeriv 𝓘(ℝ, ℝ × ℝ) F_aff2 u₀ 1 = v₂ := by
      apply aff2ToVec.injective
      simp only [v₂, LinearEquiv.apply_symm_apply]
      exact (addHatDeriv_F_aff2 u₀ 1).trans (Prod.ext rfl (by ring))
    exact heq ▸ hmem
  have hdiff : d₀ ∈ W := by
    have hs := W.sub_mem hv2 hv1
    have heq : v₂ - e₁ = d₀ := by
      apply aff2ToVec.injective
      simp only [map_sub, v₂, e₁, d₀, LinearEquiv.apply_symm_apply]
      ext <;> simp
    exact heq ▸ hs
  have hcne : 2 * u₀ * Real.exp (-u₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hne) (Real.exp_ne_zero _)
  have he2 : e₂ ∈ W := by
    have hs := W.smul_mem (2 * u₀ * Real.exp (-u₀))⁻¹ hdiff
    have heq : (2 * u₀ * Real.exp (-u₀))⁻¹ • d₀ = e₂ := by
      apply aff2ToVec.injective
      simp only [map_smul, d₀, e₂, LinearEquiv.apply_symm_apply]
      refine Prod.ext (by simp) ?_
      simpa [smul_eq_mul, mul_assoc] using inv_mul_cancel₀ hcne
    exact heq ▸ hs
  rw [eq_top_iff]
  rintro z _
  have hz : z = (aff2ToVec z).1 • e₁ + (aff2ToVec z).2 • e₂ := by
    apply aff2ToVec.injective
    simp only [map_add, map_smul, e₁, e₂, LinearEquiv.apply_symm_apply]
    ext <;> simp
  rw [hz]
  exact W.add_mem (W.smul_mem _ hv1) (W.smul_mem _ he2)

/-- For `U = [-1, 1]`, `W` is spanned by `(1, 0)` and `(1, 2)` and has dimension `2`
(`main.tex` lines 940–943). -/
theorem controlDerivSpan_F_aff2_Icc :
    controlDerivSpan 𝓘(ℝ, ℝ × ℝ) F_aff2 (Set.Icc (-1 : ℝ) 1) =
        Submodule.span ℝ {((1, 0) : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos), (1, 2)} ∧
      Module.finrank ℝ (controlDerivSpan 𝓘(ℝ, ℝ × ℝ) F_aff2 (Set.Icc (-1 : ℝ) 1)) = 2 := by
  have hW : controlDerivSpan 𝓘(ℝ, ℝ × ℝ) F_aff2 (Set.Icc (-1 : ℝ) 1) = ⊤ :=
    controlDerivSpan_F_aff2_eq_top (u₀ := 1) (by norm_num) (by norm_num) one_ne_zero
  have hS : Submodule.span ℝ
      {((1, 0) : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos), (1, 2)} = ⊤ := by
    rw [eq_top_iff]
    rintro z _
    let e₁ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos := ((1, 0) : ℝ × ℝ)
    let w₂ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos := ((1, 2) : ℝ × ℝ)
    let e₂ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2Pos := aff2ToVec.symm (0, 1)
    have he₁ : e₁ ∈ Submodule.span ℝ {e₁, w₂} := Submodule.subset_span (by simp)
    have hw₂ : w₂ ∈ Submodule.span ℝ {e₁, w₂} := Submodule.subset_span (by simp)
    have he₂ : e₂ ∈ Submodule.span ℝ {e₁, w₂} := by
      have hs := (Submodule.span ℝ {e₁, w₂}).smul_mem (1 / 2 : ℝ)
        ((Submodule.span ℝ {e₁, w₂}).sub_mem hw₂ he₁)
      have heq : (1 / 2 : ℝ) • (w₂ - e₁) = e₂ := by
        apply aff2ToVec.injective
        simp only [map_smul, map_sub, e₂, LinearEquiv.apply_symm_apply]
        change (1 / 2 : ℝ) • (((1, 2) : ℝ × ℝ) - ((1, 0) : ℝ × ℝ)) = (0, 1)
        ext <;> norm_num
      exact heq ▸ hs
    have hz : z = (aff2ToVec z).1 • e₁ + (aff2ToVec z).2 • e₂ := by
      apply aff2ToVec.injective
      simp only [map_add, map_smul, e₂, LinearEquiv.apply_symm_apply]
      change aff2ToVec z = (aff2ToVec z).1 • ((1, 0) : ℝ × ℝ) + (aff2ToVec z).2 • ((0, 1) : ℝ × ℝ)
      ext <;> simp
    rw [hz]
    exact (Submodule.span ℝ {e₁, w₂}).add_mem
      ((Submodule.span ℝ {e₁, w₂}).smul_mem _ he₁)
      ((Submodule.span ℝ {e₁, w₂}).smul_mem _ he₂)
  refine ⟨hW.trans hS.symm, ?_⟩
  rw [hW, finrank_top]
  change Module.finrank ℝ (ℝ × ℝ) = 2
  simp [Module.finrank_prod]

/-- The accessibility Lie subalgebra of the `Aff(2, ℝ)` system equals `aff(2, ℝ)`
(`main.tex` line 943). -/
theorem accessibilitySubalgebra_F_aff2_eq_top (a d : ℝ) (hd : d ≠ 0) {U : Set ℝ}
    (h0 : (0 : ℝ) ∈ U) {u₀ : ℝ} (hu₀ : u₀ ∈ U) (hne : u₀ ≠ 0) :
    accessibilitySubalgebra 𝓘(ℝ, ℝ × ℝ) F_aff2 (aff2Aut a d hd) U = ⊤ := by
  have hW : controlDerivSpan 𝓘(ℝ, ℝ × ℝ) F_aff2 U = ⊤ :=
    controlDerivSpan_F_aff2_eq_top h0 hu₀ hne
  have hV : controlAdSpan 𝓘(ℝ, ℝ × ℝ) F_aff2 (aff2Aut a d hd) U = ⊤ := by
    apply top_le_iff.mp
    rw [← hW]
    exact le_smallestInvariantSubspace _ _
  rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.top_toSubmodule]
  apply top_le_iff.mp
  rw [← hV]
  exact LieSubalgebra.subset_lieSpan

/-- Accessibility of the `Aff(2, ℝ)` system for every neighborhood `U` of `0`
(`main.tex` line 943). -/
theorem isAccessible_F_aff2 (a d : ℝ) (hd : d ≠ 0) {U : Set ℝ} (h0 : (0 : ℝ) ∈ interior U) :
    IsAccessible (linearStep F_aff2 (aff2Aut a d hd)) U := by
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  let B := Metric.ball (0 : ℝ) r
  have h0B : (0 : ℝ) ∈ B := Metric.mem_ball_self hr
  have hr2B : r / 2 ∈ B := by
    simp [B, Real.norm_eq_abs, abs_of_pos hr]
    linarith
  have htop : accessibilitySubalgebra 𝓘(ℝ, ℝ × ℝ) F_aff2 (aff2Aut a d hd) B = ⊤ :=
    accessibilitySubalgebra_F_aff2_eq_top a d hd h0B hr2B (div_ne_zero hr.ne' two_ne_zero)
  have haccB : IsAccessible (linearStep F_aff2 (aff2Aut a d hd)) B :=
    (isAccessible_linearStep_iff_accessibilitySubalgebra_eq_top 𝓘(ℝ, ℝ × ℝ) F_aff2
      (aff2Aut a d hd) (continuous_aff2Aut a d hd) (continuous_aff2Aut_symm a d hd)
      Metric.isOpen_ball (convex_ball 0 r).isPreconnected h0B
      (contMDiff_F_aff2.of_le (by simp)).contMDiffOn F_aff2_zero).mpr htop
  have hBU : B ⊆ U := hrsub.trans interior_subset
  refine ⟨fun g ↦ (haccB.1 g).mono (interior_mono ?_), fun g ↦ (haccB.2 g).mono (interior_mono ?_)⟩
  · refine Set.iUnion₂_mono fun k _ ↦ ?_
    rintro y ⟨u, hu, rfl⟩
    exact ⟨u, fun i ↦ hBU (hu i), rfl⟩
  · refine Set.iUnion₂_mono fun k _ ↦ ?_
    rintro y ⟨u, hu, rfl⟩
    exact ⟨u, fun i ↦ hBU (hu i), rfl⟩

/-- Compact convex specialization `U = [-1, 1]` of accessibility on `Aff(2, ℝ)`
via `Theorem \ref{howToApplyToCompact}` (`main.tex` lines 932–943). -/
theorem isAccessible_F_aff2_Icc (a d : ℝ) (hd : d ≠ 0) :
    IsAccessible (linearStep F_aff2 (aff2Aut a d hd)) (Set.Icc (-1 : ℝ) 1) := by
  have h0 : (0 : ℝ) ∈ interior (Set.Icc (-1 : ℝ) 1) := by
    rw [interior_Icc]
    norm_num
  have htop :
      accessibilitySubalgebra 𝓘(ℝ, ℝ × ℝ) F_aff2 (aff2Aut a d hd)
        (interior (Set.Icc (-1 : ℝ) 1)) = ⊤ :=
    accessibilitySubalgebra_F_aff2_eq_top a d hd h0
      (u₀ := (1 / 2 : ℝ)) (by rw [interior_Icc]; norm_num) (by norm_num)
  exact (isAccessible_linearStep_iff_of_compact_convex 𝓘(ℝ, ℝ × ℝ) F_aff2 (aff2Aut a d hd)
    (continuous_aff2Aut a d hd) (continuous_aff2Aut_symm a d hd) (convex_Icc (-1) 1) h0
    contMDiff_F_aff2.continuous.continuousOn
    (contMDiff_F_aff2.of_le (by simp)).contMDiffOn F_aff2_zero).mpr htop

/-- Explicit ad-rank columns `X₀ = (1, 0)` and `T X₀ = (1, a)` matching `main.tex` lines 946–955. -/
theorem aff2_kalman_vecs (a d : ℝ) (hd : d ≠ 0) :
    let X₀ := addHatDeriv 𝓘(ℝ, ℝ × ℝ) F_aff2 0 1
    let T := ((aff2Aut a d hd).toMonoidHom.groupLieAlgebraMap
      𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)).toLinearMap
    (X₀ : ℝ × ℝ) = (1, 0) ∧ (T X₀ : ℝ × ℝ) = (1, a) := by
  intro X₀ T
  have h0 : (X₀ : ℝ × ℝ) = (1, 0) := by
    simpa [X₀] using addHatDeriv_F_aff2 0 1
  have h1 : (T X₀ : ℝ × ℝ) = (1, a) := by
    change ((aff2Aut a d hd).toMonoidHom.groupLieAlgebraMap
      𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) X₀ : ℝ × ℝ) = (1, a)
    rw [groupLieAlgebraMap_aff2Aut, h0]
    exact Prod.ext (by simp) (by simp)
  exact ⟨h0, h1⟩

/-- **Ad-rank equivalence for `Aff(2, ℝ)` (`main.tex` line 957)**: the `Aff(2, ℝ)` system
satisfies the ad-rank condition if and only if `a ≠ 0`. -/
theorem satisfiesAdRank_F_aff2_iff (a d : ℝ) (hd : d ≠ 0) :
    SatisfiesAdRank 𝓘(ℝ, ℝ × ℝ) F_aff2 (aff2Aut a d hd) ↔ a ≠ 0 := by
  let X₀ := addHatDeriv 𝓘(ℝ, ℝ × ℝ) F_aff2 0 1
  let T := ((aff2Aut a d hd).toMonoidHom.groupLieAlgebraMap
    𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)).toLinearMap
  have hX₀ : aff2ToVec X₀ = (1, 0) := (aff2_kalman_vecs a d hd).1
  have hTX₀ : aff2ToVec (T X₀) = (1, a) := (aff2_kalman_vecs a d hd).2
  have hrange :
      LinearMap.range (addHatDeriv 𝓘(ℝ, ℝ × ℝ) F_aff2 0).toLinearMap =
        Submodule.span ℝ {X₀} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : addHatDeriv 𝓘(ℝ, ℝ × ℝ) F_aff2 0 v = v • X₀ := by
        apply aff2ToVec.injective
        simp only [map_smul, hX₀]
        exact (addHatDeriv_F_aff2 0 v).trans (Prod.ext (by simp) (by simp))
      change addHatDeriv 𝓘(ℝ, ℝ × ℝ) F_aff2 0 v ∈ Submodule.span ℝ {X₀}
      rw [hv]
      exact Submodule.smul_mem _ v (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨1, rfl⟩
  constructor
  · intro had heq
    subst heq
    have hinv : (Submodule.span ℝ {X₀}).map T ≤ Submodule.span ℝ {X₀} := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, rfl, rfl⟩
      have hfix : T X₀ = X₀ := aff2ToVec.injective (by simp [hTX₀, hX₀])
      rw [hfix]
      exact Submodule.subset_span rfl
    have hle : smallestInvariantSubspace T
        (LinearMap.range (addHatDeriv 𝓘(ℝ, ℝ × ℝ) F_aff2 0).toLinearMap) ≤
        Submodule.span ℝ {X₀} := by
      rw [hrange]
      exact smallestInvariantSubspace_le le_rfl hinv
    have htop : smallestInvariantSubspace T
        (LinearMap.range (addHatDeriv 𝓘(ℝ, ℝ × ℝ) F_aff2 0).toLinearMap) = ⊤ := had
    rw [htop, top_le_iff] at hle
    have hmem : aff2ToVec.symm (0, 1) ∈ Submodule.span ℝ {X₀} := by
      rw [hle]
      trivial
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc' := congrArg aff2ToVec hc
    simp only [map_smul, hX₀, aff2ToVec.apply_symm_apply] at hc'
    have hc1 := congrArg Prod.fst hc'
    have hc2 := congrArg Prod.snd hc'
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero] at hc1 hc2
    linarith
  · intro ha
    let S := smallestInvariantSubspace T
      (LinearMap.range (addHatDeriv 𝓘(ℝ, ℝ × ℝ) F_aff2 0).toLinearMap)
    have hmemX₀ : X₀ ∈ S := le_smallestInvariantSubspace _ _ ⟨1, rfl⟩
    have hmemTX₀ : T X₀ ∈ S := map_smallestInvariantSubspace_le _ _ ⟨X₀, hmemX₀, rfl⟩
    change S = ⊤
    rw [eq_top_iff]
    rintro z _
    have hz : z = ((aff2ToVec z).1 - (aff2ToVec z).2 / a) • X₀ +
        ((aff2ToVec z).2 / a) • T X₀ := by
      apply aff2ToVec.injective
      simp only [map_add, map_smul, hX₀, hTX₀]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> [ring; (field_simp [ha]; ring)]
    rw [hz]
    exact S.add_mem (S.smul_mem _ hmemX₀) (S.smul_mem _ hmemTX₀)

theorem isRegularPair_F_aff2_zero {a d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) {U : Set ℝ}
    (h0 : (0 : ℝ) ∈ interior U) :
    IsRegularPair 𝓘(ℝ, ℝ × ℝ) (linearStep F_aff2 (aff2Aut a d hd)) U 2 1 0 := by
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  rw [← hfin]
  exact isRegularPair_trajFin_zero_of_satisfiesAdRank 𝓘(ℝ, ℝ × ℝ) F_aff2 (aff2Aut a d hd)
    (continuous_aff2Aut a d hd) (continuous_aff2Aut_symm a d hd) h0
    ((contMDiff_F_aff2.mdifferentiable (by simp)) 0) F_aff2_zero
    ((satisfiesAdRank_F_aff2_iff a d hd).mpr ha) (by simp [Module.finrank_prod])

/-- Local reachability, local controllability, openness, accessibility, and control set existence
for the `Aff(2, ℝ)` system whenever `a ≠ 0`, `d ≠ 0`, and `0 ∈ int U`
(`main.tex` lines 943–957). -/
theorem aff2_system_properties (a d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) {U : Set ℝ}
    (h0 : (0 : ℝ) ∈ interior U) :
    (1 : Aff2Pos) ∈
        hatReachableSetAt 𝓘(ℝ, ℝ × ℝ) (linearStep F_aff2 (aff2Aut a d hd)) U 2 1 ∧
      (1 : Aff2Pos) ∈ interior (reachableSet (linearStep F_aff2 (aff2Aut a d hd)) U 1) ∧
      (1 : Aff2Pos) ∈ interior (controllableSet (linearStep F_aff2 (aff2Aut a d hd)) U 1) ∧
      IsOpen (reachableSet (linearStep F_aff2 (aff2Aut a d hd)) U 1) ∧
      IsOpen (controllableSet (linearStep F_aff2 (aff2Aut a d hd)) U 1) ∧
      IsAccessible (linearStep F_aff2 (aff2Aut a d hd)) U ∧
      ∃ D : Set Aff2Pos,
        IsControlSet (linearStep F_aff2 (aff2Aut a d hd)) U D ∧
          (1 : Aff2Pos) ∈ interior D ∧
          D = closure (reachableSet (linearStep F_aff2 (aff2Aut a d hd)) U 1) ∩
            controllableSet (linearStep F_aff2 (aff2Aut a d hd)) U 1 := by
  have hψ := continuous_aff2Aut a d hd
  have hψ_inv := continuous_aff2Aut_symm a d hd
  have hF_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 F_aff2 (interior U) :=
    (contMDiff_F_aff2.of_le (by simp)).contMDiffOn
  have had := (satisfiesAdRank_F_aff2_iff a d hd).mpr ha
  refine ⟨⟨0, isRegularPair_F_aff2_zero ha hd h0, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [linearStep_apply, F_aff2_zero]
  · exact one_mem_interior_reachableSet_of_satisfiesAdRank 𝓘(ℝ, ℝ × ℝ) F_aff2 (aff2Aut a d hd)
      hψ hψ_inv h0 hF_c1 F_aff2_zero had
  · exact one_mem_interior_controllableSet_of_satisfiesAdRank 𝓘(ℝ, ℝ × ℝ) F_aff2 (aff2Aut a d hd)
      hψ hψ_inv h0 hF_c1 F_aff2_zero had
  · exact isOpen_reachableSet_of_satisfiesAdRank 𝓘(ℝ, ℝ × ℝ) F_aff2 (aff2Aut a d hd)
      hψ hψ_inv h0 hF_c1 F_aff2_zero had
  · exact isOpen_controllableSet_of_satisfiesAdRank 𝓘(ℝ, ℝ × ℝ) F_aff2 (aff2Aut a d hd)
      hψ hψ_inv h0 hF_c1 F_aff2_zero had
  · exact isAccessible_linearStep_of_satisfiesAdRank 𝓘(ℝ, ℝ × ℝ) F_aff2 (aff2Aut a d hd)
      hψ hψ_inv h0 hF_c1 F_aff2_zero had
  · obtain ⟨hcs, h1⟩ := isControlSet_closure_reachableSet_inter_controllableSet 𝓘(ℝ, ℝ × ℝ)
      F_aff2 (aff2Aut a d hd) hψ hψ_inv h0 hF_c1 F_aff2_zero had
    exact ⟨_, hcs, h1, rfl⟩

end AffineGroupExample

end Papers.arxiv_2406_16237
