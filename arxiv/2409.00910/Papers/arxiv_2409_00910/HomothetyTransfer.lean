module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bahuaud, Sharmila Gunasekaran, Hari K
   Kunduri, Eric Woolgar, "Extreme 5-dimensional black holes with SU(2)-symmetric horizons",
   arXiv:2409.00910 (v1), https://arxiv.org/abs/2409.00910. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import Papers.arxiv_2409_00910.QuasiEinsteinLie

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic

/-!
# Homothety and Pullback Invariance of Near-Horizon Geometries

This module establishes the invariance of the Levi-Civita connection, Ricci tensor, metric Lie
derivative, Killing vector fields, isometry-group homomorphisms (`TauCeti.Isom`), and the
near-horizon geometry equation `\label{eq1.1}` under constant positive rescaling
(`Bundle.ContMDiffRiemannianMetric.rescale`) and diffeomorphism pullback.

## Main declarations

* `Papers.arxiv_2409_00910.leviCivitaConnection_rescale`: constant positive rescaling preserves
  the Levi-Civita connection.
* `Papers.arxiv_2409_00910.ricciTensor_eq_of_inner_eq_const_mul`: constant positive rescaling
  preserves the Ricci tensor ($\mathrm{Ric}(c g_0) = \mathrm{Ric}(g_0)$).
* `Papers.arxiv_2409_00910.lieDerivMetric_eq_of_inner_eq_const_mul`,
  `Papers.arxiv_2409_00910.isKillingField_iff_of_inner_eq_const_mul`,
  `Papers.arxiv_2409_00910.isNearHorizonGeometry_iff_of_inner_eq_const_mul`: homothety transfer
  of Killing vector fields and `\label{eq1.1}` with $(X, \Lambda) \mapsto (c X, c \Lambda)$.
* `Papers.arxiv_2409_00910.pushforwardBilin`,
  `Papers.arxiv_2409_00910.isNearHorizonGeometry_pullback_iff`,
  `Papers.arxiv_2409_00910.isKillingField_pullback_iff`,
  `Papers.arxiv_2409_00910.exists_isomGroup_conj_of_homothety_pullback`: diffeomorphism pullback
  transfer of `\label{eq1.1}`, Killing vector fields, and isometry groups.

## Source correspondence

In `main.tex` (`arXiv:2409.00910v1`):
* Section 2.1 (line 147, "Up to homothety"): `ricciTensor_eq_of_inner_eq_const_mul`,
  `isNearHorizonGeometry_iff_of_inner_eq_const_mul`, `isNearHorizonGeometry_pullback_iff`,
  `isKillingField_pullback_iff`.

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_00910

section HomothetyAndPullbackTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private abbrev leviCivitaOf
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have _ := Bundle.instIsContMDiffRiemannianBundle g
  CovariantDerivative.leviCivitaConnection I M

omit [FiniteDimensional ℝ E] in
private theorem eq_rescale_of_inner_eq_const_mul
    (g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c)
    (hg : ∀ (x : M) (u v : TangentSpace I x), g₁.inner x u v = c * g₀.inner x u v) :
    g₁ = g₀.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc) := by
  refine Bundle.ContMDiffRiemannianMetric.ext fun y a b ↦ ?_
  rw [hg y a b, g₀.rescale_inner]

/-- Constant positive rescaling preserves the Levi-Civita connection. -/
theorem leviCivitaConnection_rescale
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    let g₁ := g₀.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g₁
     CovariantDerivative.leviCivitaConnection I M X x) =
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g₀
     CovariantDerivative.leviCivitaConnection I M X x) := by
  intro g₁
  let instRB₀ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
  let instCB₀ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g₀
  let instRB₁ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩
  let instCB₁ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g₁
  let cov₀ := leviCivitaOf g₀
  let cov₁ := leviCivitaOf g₁
  change cov₁ X x = cov₀ X x
  have hcov₀ :
      let _ := instRB₀
      CovariantDerivative.IsLeviCivitaConnection I cov₀ :=
    let _ := instRB₀
    have _ := instCB₀
    CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I
  have hcov₀_rescaled :
      let _ := instRB₁
      CovariantDerivative.IsLeviCivitaConnection I cov₀ := by
    let _ := instRB₁
    have _ := instCB₁.of_le (n' := 1) (by simp)
    rw [CovariantDerivative.isLeviCivitaConnection_iff]
    intro y A B C hA hB hC
    have hk₀ :
        (let _ := instRB₀
         2 * inner ℝ (cov₀ B y (A y)) (C y)) =
        (let _ := instRB₀
         TauCeti.Manifold.koszul I A B C y) :=
      let _ := instRB₀
      have _ := instCB₀.of_le (n' := 1) (by simp)
      CovariantDerivative.IsLeviCivitaConnection.two_inner_eq_koszul hcov₀ hA hB hC
    have hinner₁ (z : M) (u v : TangentSpace I z) :
        (let _ := instRB₁; inner ℝ u v) = c * (let _ := instRB₀; inner ℝ u v) := by
      have hi1 : (let _ := instRB₁; inner ℝ u v) = g₁.inner z u v :=
        let _ := instRB₁; Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g₁ z u v
      have hi0 : (let _ := instRB₀; inner ℝ u v) = g₀.inner z u v :=
        let _ := instRB₀; Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g₀ z u v
      rw [hi1, hi0, g₀.rescale_inner]
    have hmvf (U V : Π z : M, TangentSpace I z) (hU : MDiffAt (T% U) y) (hV : MDiffAt (T% V) y) :
        mvfderiv I (fun z ↦ (let _ := instRB₁; inner ℝ (U z) (V z))) y =
          c • mvfderiv I (fun z ↦ (let _ := instRB₀; inner ℝ (U z) (V z))) y := by
      have hfn :
          (fun z ↦ (let _ := instRB₁; inner ℝ (U z) (V z))) =
            fun z ↦ c • (let _ := instRB₀; inner ℝ (U z) (V z)) := by
        ext z
        simp only [smul_eq_mul, hinner₁]
      rw [hfn]
      have hmd : MDiffAt (fun z ↦ (let _ := instRB₀; inner ℝ (U z) (V z))) y :=
        let _ := instRB₀
        have _ := instCB₀.of_le (n' := 1) (by simp)
        TauCeti.Manifold.mdifferentiableAt_inner hU hV
      exact TauCeti.mvfderiv_const_smul hmd c
    have hkos :
        (let _ := instRB₁; TauCeti.Manifold.koszul I A B C y) =
          c * (let _ := instRB₀; TauCeti.Manifold.koszul I A B C y) := by
      have hk1 := let _ := instRB₁; TauCeti.Manifold.koszul_apply (I := I) A B C y
      have hk0 := let _ := instRB₀; TauCeti.Manifold.koszul_apply (I := I) A B C y
      rw [hk1, hk0, hmvf B C hB hC, hmvf C A hC hA, hmvf A B hA hB]
      simp only [smul_apply, smul_eq_mul, hinner₁]
      ring
    dsimp only at hkos hk₀ ⊢
    rw [hkos, hinner₁ y (cov₀ B y (A y)) (C y)]
    linear_combination c * hk₀
  have hcov₁ :
      let _ := instRB₁
      CovariantDerivative.IsLeviCivitaConnection I cov₁ :=
    let _ := instRB₁
    have _ := instCB₁
    CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I
  exact ContinuousLinearMap.ext fun v ↦
    let _ := instRB₁
    have _ := instCB₁.of_le (n' := 1) (by simp)
    CovariantDerivative.IsLeviCivitaConnection.uniqueness I hcov₁ hcov₀_rescaled
      (hX.mdifferentiableAt (by simp)) v

/-- Constant positive rescaling preserves the Ricci tensor identically
($\mathrm{Ric}(c\,g_0) = \mathrm{Ric}(g_0)$). -/
theorem ricciTensor_eq_of_inner_eq_const_mul [T2Space M]
    (g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c)
    (hg : ∀ (x : M) (u v : TangentSpace I x), g₁.inner x u v = c * g₀.inner x u v)
    (x : M) (u v : TangentSpace I x) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g₁
     (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) =
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g₀
     (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v) := by
  have hg₁ := eq_rescale_of_inner_eq_const_mul g₀ g₁ hc hg
  subst hg₁
  let g_r := g₀.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  have hcm₀ : (leviCivitaOf g₀).ContMDiffCovariantDerivative ∞ :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle g₀
    inferInstance
  have hcm₁ : (leviCivitaOf g_r).ContMDiffCovariantDerivative ∞ :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g_r.toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle g_r
    inferInstance
  have hcurv : (leviCivitaOf g_r).curvatureTensor x = (leviCivitaOf g₀).curvatureTensor x :=
    CovariantDerivative.curvatureTensor_congr (leviCivitaOf g_r)
      (fun σ hσ y ↦ leviCivitaConnection_rescale g₀ hc hσ y) x
  change (leviCivitaOf g_r).ricciTensor x u v = (leviCivitaOf g₀).ricciTensor x u v
  simp only [CovariantDerivative.ricciTensor_apply, hcurv]

/-- Constant positive rescaling scales the metric Lie derivative:
$(\mathcal{L}_X g_1)(u, v) = (\mathcal{L}_{c X} g_0)(u, v)$ when $g_1 = c g_0$. -/
theorem lieDerivMetric_eq_of_inner_eq_const_mul
    (g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c)
    (hg : ∀ (x : M) (u v : TangentSpace I x), g₁.inner x u v = c * g₀.inner x u v)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X))
    (x : M) (u v : TangentSpace I x) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g₁
     TauCeti.Manifold.lieDerivMetric I X x u v) =
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g₀
     TauCeti.Manifold.lieDerivMetric I (c • X) x u v) := by
  have hg₁ := eq_rescale_of_inner_eq_const_mul g₀ g₁ hc hg
  subst hg₁
  let instRB₀ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
  let g_r := g₀.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  let instRB₁ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g_r.toRiemannianMetric⟩
  let cov₀ := leviCivitaOf g₀
  let cov₁ := leviCivitaOf g_r
  have h1 :
      (let _ := instRB₁; have _ := Bundle.instIsContMDiffRiemannianBundle g_r
       TauCeti.Manifold.lieDerivMetric I X x u v) =
        (let _ := instRB₁; inner ℝ (cov₁ X x u) v + inner ℝ u (cov₁ X x v)) :=
    let _ := instRB₁; have _ := Bundle.instIsContMDiffRiemannianBundle g_r
    TauCeti.Manifold.lieDerivMetric_apply X x u v
  have h0 :
      (let _ := instRB₀; have _ := Bundle.instIsContMDiffRiemannianBundle g₀
       TauCeti.Manifold.lieDerivMetric I (c • X) x u v) =
        (let _ := instRB₀; inner ℝ (cov₀ (c • X) x u) v + inner ℝ u (cov₀ (c • X) x v)) :=
    let _ := instRB₀; have _ := Bundle.instIsContMDiffRiemannianBundle g₀
    TauCeti.Manifold.lieDerivMetric_apply (c • X) x u v
  have hcov_eq : cov₁ X x = cov₀ X x := leviCivitaConnection_rescale g₀ hc hX x
  have hc_smul : cov₀ (c • X) x = c • cov₀ X x := by
    have hf : (fun _ : M ↦ c) • X = c • X := by ext y; rfl
    have hsm := CovariantDerivative.covariantDerivative_smul_section_apply cov₀
      (f := fun _ : M ↦ c) (σ := X) (x := x) mdifferentiableAt_const
      (hX.mdifferentiableAt (by simp))
    ext w
    have hsm_w := hsm w
    have hmf0 : d% (fun _ : M ↦ c) x = 0 := mfderiv_const
    rw [hmf0, zero_apply, zero_smul, add_zero] at hsm_w
    simpa only [← hf, smul_apply] using hsm_w
  have hi (a b : TangentSpace I x) :
      (let _ := instRB₁; inner ℝ a b) = c * (let _ := instRB₀; inner ℝ a b) := by
    have hi1 : (let _ := instRB₁; inner ℝ a b) = g_r.inner x a b :=
      let _ := instRB₁; Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g_r x a b
    have hi0 : (let _ := instRB₀; inner ℝ a b) = g₀.inner x a b :=
      let _ := instRB₀; Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g₀ x a b
    rw [hi1, hi0, g₀.rescale_inner]
  rw [h1, h0, hcov_eq, hc_smul]
  have hi1 := hi (cov₀ X x u) v
  have hi2 := hi u (cov₀ X x v)
  dsimp only at hi1 hi2 ⊢
  rw [hi1, hi2]
  simp only [smul_apply]
  have hs1 :
      (let _ := instRB₀; inner ℝ (c • cov₀ X x u) v) =
        c * (let _ := instRB₀; inner ℝ (cov₀ X x u) v) :=
    let _ := instRB₀; real_inner_smul_left (cov₀ X x u) v c
  have hs2 :
      (let _ := instRB₀; inner ℝ u (c • cov₀ X x v)) =
        c * (let _ := instRB₀; inner ℝ u (cov₀ X x v)) :=
    let _ := instRB₀; real_inner_smul_right u (cov₀ X x v) c
  dsimp only at hs1 hs2
  rw [hs1, hs2]

/-- Killing property is preserved under constant positive rescaling ($X$ for $g_1 = c g_0$ iff
$c X$ for $g_0$). -/
theorem isKillingField_iff_of_inner_eq_const_mul [T2Space M]
    (g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c)
    (hg : ∀ (x : M) (u v : TangentSpace I x), g₁.inner x u v = c * g₀.inner x u v)
    {X : Π x : M, TangentSpace I x} :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g₁
     TauCeti.Manifold.IsKillingField I X) ↔
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g₀
     TauCeti.Manifold.IsKillingField I (c • X)) := by
  have hk1 :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩
       have _ := Bundle.instIsContMDiffRiemannianBundle g₁
       TauCeti.Manifold.IsKillingField I X) ↔
        CMDiff ∞ (T% X) ∧
          ∀ y : M,
            (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₁.toRiemannianMetric⟩
             have _ := Bundle.instIsContMDiffRiemannianBundle g₁
             TauCeti.Manifold.lieDerivMetric I X y) = 0 :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle g₁
    TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero
  have hk0 :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
       have _ := Bundle.instIsContMDiffRiemannianBundle g₀
       TauCeti.Manifold.IsKillingField I (c • X)) ↔
        CMDiff ∞ (T% (c • X)) ∧
          ∀ y : M,
            (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
             have _ := Bundle.instIsContMDiffRiemannianBundle g₀
             TauCeti.Manifold.lieDerivMetric I (c • X) y) = 0 :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle g₀
    TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero
  have hsm_iff : CMDiff ∞ (T% X) ↔ CMDiff ∞ (T% (c • X)) := by
    constructor
    · exact fun hX ↦ contMDiff_const.smul_section hX
    · intro hcX
      have heq : X = c⁻¹ • (c • X) := by
        ext y
        simp [smul_smul, hc.ne']
      rw [heq]
      exact contMDiff_const.smul_section hcX
  rw [hk1, hk0]
  constructor
  · rintro ⟨hX, hlie⟩
    refine ⟨hsm_iff.mp hX, fun x ↦ ?_⟩
    ext u v
    have hld := lieDerivMetric_eq_of_inner_eq_const_mul g₀ g₁ hc hg hX x u v
    have hzx := DFunLike.congr_fun (DFunLike.congr_fun (hlie x) u) v
    dsimp only at hld hzx ⊢
    rw [← hld, hzx]
  · rintro ⟨hcX, hlie⟩
    have hX := hsm_iff.mpr hcX
    refine ⟨hX, fun x ↦ ?_⟩
    ext u v
    have hld := lieDerivMetric_eq_of_inner_eq_const_mul g₀ g₁ hc hg hX x u v
    have hzx := DFunLike.congr_fun (DFunLike.congr_fun (hlie x) u) v
    dsimp only at hld hzx ⊢
    rw [hld, hzx]

/-- Near-horizon geometry equation `\label{eq1.1}` transfers under constant positive rescaling
$g_1 = c g_0$: $(g_1, X, m, \Lambda, \kappa, B)$ solves `\label{eq1.1}` iff
$(g_0, c X, m, c \Lambda, \kappa, B)$ does. -/
theorem isNearHorizonGeometry_iff_of_inner_eq_const_mul [T2Space M]
    (g₀ g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c)
    (hg : ∀ (x : M) (u v : TangentSpace I x), g₁.inner x u v = c * g₀.inner x u v)
    (X : Π x : M, TangentSpace I x) (m Λ κ : ℝ)
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g₁
     IsNearHorizonGeometry I X m Λ κ B) ↔
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g₀
     IsNearHorizonGeometry I (c • X) m (c * Λ) κ B) := by
  have hsm_iff : CMDiff ∞ (T% X) ↔ CMDiff ∞ (T% (c • X)) := by
    constructor
    · exact fun hX ↦ contMDiff_const.smul_section hX
    · intro hcX
      have heq : X = c⁻¹ • (c • X) := by ext y; simp [smul_smul, hc.ne']
      rw [heq]
      exact contMDiff_const.smul_section hcX
  have hi (y : M) (a b : TangentSpace I y) :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₁.toRiemannianMetric⟩
       inner ℝ a b) =
      c * (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
           inner ℝ a b) := by
    have hi1 :
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₁.toRiemannianMetric⟩
         inner ℝ a b) = g₁.inner y a b :=
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₁.toRiemannianMetric⟩
      Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g₁ y a b
    have hi0 :
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
         inner ℝ a b) = g₀.inner y a b :=
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
      Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g₀ y a b
    rw [hi1, hi0, hg y a b]
  constructor
  · intro h
    rcases h with ⟨hm, hX, hsymm, heq_all⟩
    let instRB₀ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₀.toRiemannianMetric⟩
    let _ := instRB₀
    have _ := Bundle.instIsContMDiffRiemannianBundle g₀
    refine ⟨hm, hsm_iff.mp hX, hsymm, fun x u v ↦ ?_⟩
    have heq := heq_all x u v
    have hric := ricciTensor_eq_of_inner_eq_const_mul g₀ g₁ hc hg x u v
    have hlie := lieDerivMetric_eq_of_inner_eq_const_mul g₀ g₁ hc hg hX x u v
    dsimp only at heq hric hlie
    rw [hric, hlie] at heq
    have h1 := hi x (X x) u
    have h2 := hi x (X x) v
    have h3 := hi x u v
    dsimp only at h1 h2 h3
    rw [h1, h2, h3] at heq
    have hsm1 : inner ℝ ((c • X) x) u = c * inner ℝ (X x) u := by
      simpa only [Pi.smul_apply] using real_inner_smul_left (X x) u c
    have hsm2 : inner ℝ ((c • X) x) v = c * inner ℝ (X x) v := by
      simpa only [Pi.smul_apply] using real_inner_smul_left (X x) v c
    rw [hsm1, hsm2]
    linear_combination heq
  · intro h
    rcases h with ⟨hm, hcX, hsymm, heq_all⟩
    have hX := hsm_iff.mpr hcX
    let instRB₁ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩
    let _ := instRB₁
    have _ := Bundle.instIsContMDiffRiemannianBundle g₁
    refine ⟨hm, hX, hsymm, fun x u v ↦ ?_⟩
    have heq := heq_all x u v
    have hric := ricciTensor_eq_of_inner_eq_const_mul g₀ g₁ hc hg x u v
    have hlie := lieDerivMetric_eq_of_inner_eq_const_mul g₀ g₁ hc hg hX x u v
    dsimp only at heq hric hlie
    rw [← hric, ← hlie] at heq
    have h1 := hi x (X x) u
    have h2 := hi x (X x) v
    have h3 := hi x u v
    dsimp only at h1 h2 h3
    rw [h1, h2, h3]
    have hsm1 :
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
         inner ℝ ((c • X) x) u) =
        c * (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
             inner ℝ (X x) u) := by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
      simpa only [Pi.smul_apply] using real_inner_smul_left (X x) u c
    have hsm2 :
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
         inner ℝ ((c • X) x) v) =
        c * (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
             inner ℝ (X x) v) := by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₀.toRiemannianMetric⟩
      simpa only [Pi.smul_apply] using real_inner_smul_left (X x) v c
    dsimp only at hsm1 hsm2
    rw [hsm1, hsm2] at heq
    linear_combination heq

section PullbackTransfer

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Pullback of a bilinear tensor field along `Φ.symm` (pushforward along `Φ`). -/
@[expose]
def pushforwardBilin (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (y : N) : TangentSpace J y →ₗ[ℝ] TangentSpace J y →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ B (Φ.symm y) (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v))
    (fun u₁ u₂ v ↦ by simp only [map_add, LinearMap.add_apply])
    (fun r u v ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun u v₁ v₂ ↦ by simp only [map_add])
    (fun r u v ↦ by simp only [map_smul, smul_eq_mul])

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp]
theorem pushforwardBilin_apply (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (y : N) (u v : TangentSpace J y) :
    pushforwardBilin Φ B y u v =
      B (Φ.symm y) (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v) :=
  rfl

variable [FiniteDimensional ℝ F] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
private theorem tangent_bin_eq {α : Type*} {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ F' H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
    (fn : ∀ z : P, TangentSpace K z → TangentSpace K z → α)
    {y z : P} (hyz : y = z)
    {u₁ : TangentSpace K y} {v₁ : TangentSpace K y}
    {u₂ : TangentSpace K z} {v₂ : TangentSpace K z}
    (hu : u₁ = u₂) (hv : v₁ = v₂) :
    fn y u₁ v₁ = fn z u₂ v₂ := by
  subst hyz; rw [hu, hv]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
private theorem tangent_vec_congr {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ F' H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
    (V : Π z : P, TangentSpace K z) {x z : P} (hxz : x = z) :
    V x = V z := by
  subst hxz; rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
/-- The differential of any smooth diffeomorphism is bijective at every point. -/
theorem mfderiv_diffeomorph_bijective (Φ : M ≃ₘ^∞⟮I, J⟯ N) (x : M) :
    Function.Bijective (mfderiv I J Φ x) :=
  (Φ.isInvertible_mfderiv (by simp)).bijective

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
private theorem mpullback_symm_mpullback_vectorField (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (X : Π x : M, TangentSpace I x) :
    VectorField.mpullback I J Φ (VectorField.mpullback J I Φ.symm X) = X := by
  ext x
  have h1 :
      mfderiv I J Φ x (VectorField.mpullback I J Φ (VectorField.mpullback J I Φ.symm X) x) =
        VectorField.mpullback J I Φ.symm X (Φ x) :=
    Diffeomorph.mfderiv_apply_mpullback Φ (by simp) (VectorField.mpullback J I Φ.symm X) x
  have h2 : mfderiv J I Φ.symm (Φ x) (VectorField.mpullback J I Φ.symm X (Φ x)) =
      X (Φ.symm (Φ x)) :=
    Diffeomorph.mfderiv_apply_mpullback Φ.symm (by simp) X (Φ x)
  have h3 : mfderiv J I Φ.symm (Φ x) (VectorField.mpullback J I Φ.symm X (Φ x)) =
      VectorField.mpullback I J Φ (VectorField.mpullback J I Φ.symm X) x := by
    rw [← h1]
    exact Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x _
  exact h3.symm.trans (h2.trans (tangent_vec_congr X (Φ.symm_apply_apply x)))

/-- Transfer of `IsNearHorizonGeometry` across a diffeomorphism `Φ` under which
$g_1 = \Phi^* g_0$ (general manifold pullback invariance). -/
theorem isNearHorizonGeometry_pullback_iff [T2Space M] [T2Space N]
    (g₀ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (X : Π x : M, TangentSpace I x) (m Λ κ : ℝ)
    (B : ∀ x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    have hinj : ∀ x : M, Function.Injective (mfderiv I J Φ x) :=
      fun x ↦ (mfderiv_diffeomorph_bijective Φ x).1
    let g₁ := g₀.pullback Φ (Φ.contMDiff.of_le (by simp)) hinj
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g₁
     IsNearHorizonGeometry I X m Λ κ B) ↔
    (let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₀.toRiemannianMetric⟩
     have _ := Bundle.instIsContMDiffRiemannianBundle g₀
     IsNearHorizonGeometry J (VectorField.mpullback J I Φ.symm X) m Λ κ
       (pushforwardBilin Φ B)) := by
  intro hinj g₁
  let instRBM : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let instCBM := Bundle.instIsContMDiffRiemannianBundle g₁
  let instRBN : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₀.toRiemannianMetric⟩
  let instCBN := Bundle.instIsContMDiffRiemannianBundle g₀
  have hΦ_iso :
      let _ := instRBM
      let _ := instRBN
      TauCeti.IsLocalRiemannianIsometry I J (Φ : M → N) :=
    let _ := instRBM
    let _ := instRBN
    Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_pullback_of_isInvertible g₀
      (Φ.contMDiff.of_le (by simp)) (fun _ ↦ Φ.isInvertible_mfderiv (by simp))
  let Φinv := (Φ.symm : N → M)
  have hΦinv_iso :
      let _ := instRBN
      let _ := instRBM
      TauCeti.IsLocalRiemannianIsometry J I Φinv := by
    let _ := instRBN
    let _ := instRBM
    refine ⟨Φ.symm.contMDiff, fun y ↦ Φ.symm.isInvertible_mfderiv (by simp), fun y u v ↦ ?_⟩
    have hiM : (let _ := instRBM; inner ℝ (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v)) =
        g₁.inner (Φ.symm y) (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v) :=
      let _ := instRBM; Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g₁ _ _ _
    have hiN : (let _ := instRBN; inner ℝ u v) = g₀.inner y u v :=
      let _ := instRBN; Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g₀ y u v
    have hg₁ :
        g₁.inner (Φ.symm y) (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v) =
          g₀.inner (Φ (Φ.symm y))
            (mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y u))
            (mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y v)) :=
      g₀.pullback_inner Φ (Φ.contMDiff.of_le (by simp)) hinj (Φ.symm y)
        (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v)
    have hu : mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y u) = u :=
      Φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) y u
    have hv : mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y v) = v :=
      Φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) y v
    dsimp only at hiM hiN ⊢
    rw [hiM, hiN, hg₁]
    exact tangent_bin_eq (fun z a b ↦ g₀.inner z a b) (Φ.apply_symm_apply y) hu hv
  let Y := VectorField.mpullback J I Φ.symm X
  have hXY : VectorField.mpullback I J Φ Y = X := mpullback_symm_mpullback_vectorField Φ X
  have hY_smooth_iff : CMDiff ∞ (T% X) ↔ CMDiff ∞ (T% Y) := by
    constructor
    · intro hX
      exact
        (let _ := instRBN
         let _ := instRBM
         hΦinv_iso.contMDiff_mpullback hX)
    · intro hY
      rw [← hXY]
      exact
        (let _ := instRBM
         let _ := instRBN
         hΦ_iso.contMDiff_mpullback hY)
  have hlie (hX : CMDiff ∞ (T% X)) (x : M) (u v : TangentSpace I x) :
      (let _ := instRBM; have _ := instCBM; TauCeti.Manifold.lieDerivMetric I X x u v) =
        (let _ := instRBN; have _ := instCBN
         TauCeti.Manifold.lieDerivMetric J Y (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x v)) := by
    have hY : CMDiff ∞ (T% Y) := hY_smooth_iff.mp hX
    have hlm :
        (let _ := instRBM; have _ := instCBM; TauCeti.Manifold.lieDerivMetric I X x u v) =
          (let _ := instRBM; have _ := instCBM
           inner ℝ (CovariantDerivative.leviCivitaConnection I M X x u) v +
             inner ℝ u (CovariantDerivative.leviCivitaConnection I M X x v)) :=
      let _ := instRBM; have _ := instCBM; TauCeti.Manifold.lieDerivMetric_apply X x u v
    have hln :
        (let _ := instRBN; have _ := instCBN
         TauCeti.Manifold.lieDerivMetric J Y (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x v)) =
          (let _ := instRBN; have _ := instCBN
           inner ℝ (CovariantDerivative.leviCivitaConnection J N Y (Φ x) (mfderiv I J Φ x u))
               (mfderiv I J Φ x v) +
             inner ℝ (mfderiv I J Φ x u)
               (CovariantDerivative.leviCivitaConnection J N Y (Φ x) (mfderiv I J Φ x v))) :=
      let _ := instRBN; have _ := instCBN
      TauCeti.Manifold.lieDerivMetric_apply Y (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x v)
    have hlc_u :
        mfderiv I J Φ x
            ((let _ := instRBM; have _ := instCBM
              CovariantDerivative.leviCivitaConnection I M) X x u) =
          (let _ := instRBN; have _ := instCBN
           CovariantDerivative.leviCivitaConnection J N) Y (Φ x) (mfderiv I J Φ x u) := by
      conv_lhs => rw [← hXY]
      exact
        (let _ := instRBM; let _ := instCBM; let _ := instRBN; let _ := instCBN
         hΦ_iso.mfderiv_leviCivitaConnection_mpullback (hY.mdifferentiableAt (by simp)) u)
    have hlc_v :
        mfderiv I J Φ x
            ((let _ := instRBM; have _ := instCBM
              CovariantDerivative.leviCivitaConnection I M) X x v) =
          (let _ := instRBN; have _ := instCBN
           CovariantDerivative.leviCivitaConnection J N) Y (Φ x) (mfderiv I J Φ x v) := by
      conv_lhs => rw [← hXY]
      exact
        (let _ := instRBM; let _ := instCBM; let _ := instRBN; let _ := instCBN
         hΦ_iso.mfderiv_leviCivitaConnection_mpullback (hY.mdifferentiableAt (by simp)) v)
    have h1 :=
      (let _ := instRBM; let _ := instRBN
       hΦ_iso.inner_mfderiv x
         ((let _ := instRBM; have _ := instCBM
           CovariantDerivative.leviCivitaConnection I M) X x u) v)
    have h2 :=
      (let _ := instRBM; let _ := instRBN
       hΦ_iso.inner_mfderiv x u
         ((let _ := instRBM; have _ := instCBM
           CovariantDerivative.leviCivitaConnection I M) X x v))
    dsimp only at hlm hln hlc_u hlc_v h1 h2 ⊢
    rw [hlm, hln, ← h1, ← h2, hlc_u, hlc_v]
  constructor
  · intro h
    rcases h with ⟨hm, hX, hsymm, heq_all⟩
    let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₀.toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle g₀
    refine ⟨hm, hY_smooth_iff.mp hX, fun y u v ↦ ?_, fun y u v ↦ ?_⟩
    · simp only [pushforwardBilin_apply]
      exact hsymm (Φ.symm y) (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v)
    · have hu' : mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y u) = u :=
        Φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) y u
      have hv' : mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y v) = v :=
        Φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) y v
      have heq := heq_all (Φ.symm y) (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v)
      have hric :=
        (let _ := instRBM; let _ := instCBM; let _ := instRBN; let _ := instCBN
         hΦ_iso.ricciTensor_mfderiv (Φ.symm y)
           (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v))
      have hlie_y := hlie hX (Φ.symm y) (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v)
      have hX_y : mfderiv I J Φ (Φ.symm y) (X (Φ.symm y)) = Y y := by
        have hinv :=
          (let _ := instRBM; let _ := instRBN
           hΦ_iso.mfderiv_apply_mpullback Y (Φ.symm y))
        rw [hXY] at hinv
        exact hinv.trans (tangent_vec_congr Y (Φ.apply_symm_apply y))
      have hXi_u :=
        (let _ := instRBM; let _ := instRBN
         hΦ_iso.inner_mfderiv (Φ.symm y) (X (Φ.symm y)) (mfderiv J I Φ.symm y u))
      have hXi_v :=
        (let _ := instRBM; let _ := instRBN
         hΦ_iso.inner_mfderiv (Φ.symm y) (X (Φ.symm y)) (mfderiv J I Φ.symm y v))
      have hu_v :=
        (let _ := instRBM; let _ := instRBN
         hΦ_iso.inner_mfderiv (Φ.symm y) (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v))
      dsimp only at heq hric hlie_y hXi_u hXi_v hu_v
      have hric' :
          ((let _ := instRBN; have _ := instCBN
            CovariantDerivative.leviCivitaConnection J N).ricciTensor y u v) =
          ((let _ := instRBM; have _ := instCBM
            CovariantDerivative.leviCivitaConnection I M).ricciTensor (Φ.symm y)
            (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v)) :=
        (tangent_bin_eq
          (fun z a b ↦ (let _ := instRBN; have _ := instCBN
            CovariantDerivative.leviCivitaConnection J N).ricciTensor z a b)
          (Φ.apply_symm_apply y) hu' hv').symm.trans hric
      have hlie_y' :
          (let _ := instRBM; have _ := instCBM
           TauCeti.Manifold.lieDerivMetric I X (Φ.symm y)
             (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v)) =
          (let _ := instRBN; have _ := instCBN
           TauCeti.Manifold.lieDerivMetric J Y y u v) :=
        hlie_y.trans (tangent_bin_eq
          (fun z a b ↦ let _ := instRBN; have _ := instCBN
            TauCeti.Manifold.lieDerivMetric J Y z a b)
          (Φ.apply_symm_apply y) hu' hv')
      have hXi_u' :
          (let _ := instRBN; inner ℝ (Y y) u) =
          (let _ := instRBM; inner ℝ (X (Φ.symm y)) (mfderiv J I Φ.symm y u)) :=
        (tangent_bin_eq (fun (z : N) (a b : TangentSpace J z) ↦ let _ := instRBN; inner ℝ a b)
          (Φ.apply_symm_apply y) hX_y hu').symm.trans hXi_u
      have hXi_v' :
          (let _ := instRBN; inner ℝ (Y y) v) =
          (let _ := instRBM; inner ℝ (X (Φ.symm y)) (mfderiv J I Φ.symm y v)) :=
        (tangent_bin_eq (fun (z : N) (a b : TangentSpace J z) ↦ let _ := instRBN; inner ℝ a b)
          (Φ.apply_symm_apply y) hX_y hv').symm.trans hXi_v
      have hu_v' :
          (let _ := instRBN; inner ℝ u v) =
          (let _ := instRBM; inner ℝ (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v)) :=
        (tangent_bin_eq (fun (z : N) (a b : TangentSpace J z) ↦ let _ := instRBN; inner ℝ a b)
          (Φ.apply_symm_apply y) hu' hv').symm.trans hu_v
      rw [← hric', hlie_y', ← hXi_u', ← hXi_v', ← hu_v'] at heq
      simpa only [pushforwardBilin_apply] using heq
  · intro h
    rcases h with ⟨hm, hY, hsymm, heq_all⟩
    have hX := hY_smooth_iff.mpr hY
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    have _ := Bundle.instIsContMDiffRiemannianBundle g₁
    refine ⟨hm, hX, fun x u v ↦ ?_, fun x u v ↦ ?_⟩
    · have hu' : mfderiv J I Φ.symm (Φ x) (mfderiv I J Φ x u) = u :=
        Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x u
      have hv' : mfderiv J I Φ.symm (Φ x) (mfderiv I J Φ x v) = v :=
        Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x v
      have hs := hsymm (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x v)
      simp only [pushforwardBilin_apply] at hs
      exact (tangent_bin_eq (fun z a b ↦ B z a b) (Φ.symm_apply_apply x) hu' hv').symm.trans
        (hs.trans (tangent_bin_eq (fun z a b ↦ B z a b) (Φ.symm_apply_apply x) hv' hu'))
    · have hu' : mfderiv J I Φ.symm (Φ x) (mfderiv I J Φ x u) = u :=
        Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x u
      have hv' : mfderiv J I Φ.symm (Φ x) (mfderiv I J Φ x v) = v :=
        Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x v
      have heq := heq_all (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x v)
      simp only [pushforwardBilin_apply] at heq
      rw [tangent_bin_eq (fun z a b ↦ B z a b) (Φ.symm_apply_apply x) hu' hv'] at heq
      have hric :=
        (let _ := instRBM; let _ := instCBM; let _ := instRBN; let _ := instCBN
         hΦ_iso.ricciTensor_mfderiv x u v)
      have hlie_x := hlie hX x u v
      have hX_x : mfderiv I J Φ x (X x) = Y (Φ x) := by
        have hinv :=
          (let _ := instRBM; let _ := instRBN
           hΦ_iso.mfderiv_apply_mpullback Y x)
        rw [hXY] at hinv
        exact hinv
      have hXi_u :=
        (let _ := instRBM; let _ := instRBN
         hΦ_iso.inner_mfderiv x (X x) u)
      have hXi_v :=
        (let _ := instRBM; let _ := instRBN
         hΦ_iso.inner_mfderiv x (X x) v)
      have hu_v :=
        (let _ := instRBM; let _ := instRBN
         hΦ_iso.inner_mfderiv x u v)
      dsimp only at heq hric hlie_x hXi_u hXi_v hu_v
      rw [hX_x] at hXi_u hXi_v
      rw [hric, ← hlie_x, hXi_u, hXi_v, hu_v] at heq
      exact heq

/-- Transfer of `IsKillingField` across a homothetic diffeomorphism `Φ` satisfying
$g_1 = c\,\Phi^* g_0$ ($c > 0$): $X$ is Killing on $(M, g_1)$ iff
$\Phi_*(c X) = (\Phi^{-1})^*(c X)$ is Killing on $(N, g_0)$. -/
theorem isKillingField_pullback_iff [T2Space M] [T2Space N]
    (g₀ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (hg : ∀ (x : M) (u v : TangentSpace I x),
      g₁.inner x u v = c * g₀.inner (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x v))
    (X : Π x : M, TangentSpace I x) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
     TauCeti.Manifold.IsKillingField I X) ↔
    (let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₀.toRiemannianMetric⟩
     TauCeti.Manifold.IsKillingField J (VectorField.mpullback J I Φ.symm (c • X))) := by
  have hinj : ∀ x : M, Function.Injective (mfderiv I J Φ x) :=
    fun x ↦ (mfderiv_diffeomorph_bijective Φ x).1
  let gpull := g₀.pullback Φ (Φ.contMDiff.of_le (by simp)) hinj
  have hgp_eq : ∀ (x : M) (u v : TangentSpace I x), g₁.inner x u v = c * gpull.inner x u v :=
    fun x u v ↦ by rw [hg x u v, g₀.pullback_inner Φ (Φ.contMDiff.of_le (by simp)) hinj x u v]
  let instRBM : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gpull.toRiemannianMetric⟩
  let instCBM := Bundle.instIsContMDiffRiemannianBundle gpull
  let instRBN : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₀.toRiemannianMetric⟩
  let instCBN := Bundle.instIsContMDiffRiemannianBundle g₀
  let Y := VectorField.mpullback J I Φ.symm (c • X)
  have hkill_c :
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
       TauCeti.Manifold.IsKillingField I X) ↔
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gpull.toRiemannianMetric⟩
       TauCeti.Manifold.IsKillingField I (c • X)) :=
    let _ := instCBM
    let _ := Bundle.instIsContMDiffRiemannianBundle g₁
    isKillingField_iff_of_inner_eq_const_mul gpull g₁ hc hgp_eq
  have hΦ_iso :
      let _ := instRBM
      let _ := instRBN
      TauCeti.IsLocalRiemannianIsometry I J (Φ : M → N) :=
    let _ := instRBM
    let _ := instRBN
    Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_pullback_of_isInvertible g₀
      (Φ.contMDiff.of_le (by simp)) (fun _ ↦ Φ.isInvertible_mfderiv (by simp))
  let Φinv := (Φ.symm : N → M)
  have hΦinv_iso :
      let _ := instRBN
      let _ := instRBM
      TauCeti.IsLocalRiemannianIsometry J I Φinv := by
    let _ := instRBN
    let _ := instRBM
    refine ⟨Φ.symm.contMDiff, fun y ↦ Φ.symm.isInvertible_mfderiv (by simp), fun y u v ↦ ?_⟩
    have hiM :
        (let _ := instRBM; inner ℝ (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v)) =
          gpull.inner (Φ.symm y) (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v) :=
      let _ := instRBM; Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle gpull _ _ _
    have hiN : (let _ := instRBN; inner ℝ u v) = g₀.inner y u v :=
      let _ := instRBN; Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g₀ y u v
    have hgp := g₀.pullback_inner Φ (Φ.contMDiff.of_le (by simp)) hinj (Φ.symm y)
      (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v)
    have hu := Φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) y u
    have hv := Φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) y v
    dsimp only at hiM hiN ⊢
    rw [hiM, hiN, hgp]
    exact tangent_bin_eq (fun z a b ↦ g₀.inner z a b) (Φ.apply_symm_apply y) hu hv
  have hXY : VectorField.mpullback I J Φ Y = c • X := by
    ext x
    have h1 := Diffeomorph.mfderiv_apply_mpullback Φ (by simp) Y x
    have h2 := Diffeomorph.mfderiv_apply_mpullback Φ.symm (by simp) (c • X) (Φ x)
    have h3 := Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x (VectorField.mpullback I J Φ Y x)
    have h4 : (c • X) (Φ.symm (Φ x)) = (c • X) x :=
      tangent_vec_congr (c • X) (Φ.symm_apply_apply x)
    exact h3.symm.trans ((congrArg _ h1).trans (h2.trans h4))
  have hsm_iff : CMDiff ∞ (T% (c • X)) ↔ CMDiff ∞ (T% Y) := by
    constructor
    · exact fun hX ↦ let _ := instRBN; let _ := instRBM; hΦinv_iso.contMDiff_mpullback hX
    · intro hY
      rw [← hXY]
      exact let _ := instRBM; let _ := instRBN; hΦ_iso.contMDiff_mpullback hY
  have hlie (hcX : CMDiff ∞ (T% (c • X))) (x : M) (u v : TangentSpace I x) :
      (let _ := instRBM; have _ := instCBM
       TauCeti.Manifold.lieDerivMetric I (c • X) x u v) =
      (let _ := instRBN; have _ := instCBN
       TauCeti.Manifold.lieDerivMetric J Y (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x v)) := by
    have hY : CMDiff ∞ (T% Y) := hsm_iff.mp hcX
    have hlm :
        (let _ := instRBM; have _ := instCBM
         TauCeti.Manifold.lieDerivMetric I (c • X) x u v) =
          (let _ := instRBM; have _ := instCBM
           inner ℝ (CovariantDerivative.leviCivitaConnection I M (c • X) x u) v +
             inner ℝ u (CovariantDerivative.leviCivitaConnection I M (c • X) x v)) :=
      let _ := instRBM; have _ := instCBM; TauCeti.Manifold.lieDerivMetric_apply (c • X) x u v
    have hln :
        (let _ := instRBN; have _ := instCBN
         TauCeti.Manifold.lieDerivMetric J Y (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x v)) =
          (let _ := instRBN; have _ := instCBN
           inner ℝ (CovariantDerivative.leviCivitaConnection J N Y (Φ x) (mfderiv I J Φ x u))
             (mfderiv I J Φ x v) +
             inner ℝ (mfderiv I J Φ x u)
               (CovariantDerivative.leviCivitaConnection J N Y (Φ x) (mfderiv I J Φ x v))) :=
      let _ := instRBN; have _ := instCBN
      TauCeti.Manifold.lieDerivMetric_apply Y (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x v)
    have hlc_u :
        mfderiv I J Φ x
            ((let _ := instRBM; have _ := instCBM
              CovariantDerivative.leviCivitaConnection I M) (c • X) x u) =
          (let _ := instRBN; have _ := instCBN
           CovariantDerivative.leviCivitaConnection J N) Y (Φ x) (mfderiv I J Φ x u) := by
      conv_lhs => rw [← hXY]
      exact let _ := instRBM; let _ := instCBM; let _ := instRBN; let _ := instCBN
        hΦ_iso.mfderiv_leviCivitaConnection_mpullback (hY.mdifferentiableAt (by simp)) u
    have hlc_v :
        mfderiv I J Φ x
            ((let _ := instRBM; have _ := instCBM
              CovariantDerivative.leviCivitaConnection I M) (c • X) x v) =
          (let _ := instRBN; have _ := instCBN
           CovariantDerivative.leviCivitaConnection J N) Y (Φ x) (mfderiv I J Φ x v) := by
      conv_lhs => rw [← hXY]
      exact let _ := instRBM; let _ := instCBM; let _ := instRBN; let _ := instCBN
        hΦ_iso.mfderiv_leviCivitaConnection_mpullback (hY.mdifferentiableAt (by simp)) v
    have h1 :=
      (let _ := instRBM; let _ := instRBN
       hΦ_iso.inner_mfderiv x
         ((let _ := instRBM; have _ := instCBM
           CovariantDerivative.leviCivitaConnection I M) (c • X) x u) v)
    have h2 :=
      (let _ := instRBM; let _ := instRBN
       hΦ_iso.inner_mfderiv x u
         ((let _ := instRBM; have _ := instCBM
           CovariantDerivative.leviCivitaConnection I M) (c • X) x v))
    dsimp only at hlm hln hlc_u hlc_v h1 h2 ⊢
    rw [hlm, hln, ← h1, ← h2, hlc_u, hlc_v]
  refine hkill_c.trans ?_
  have hk_pull :
      (let _ := instRBM; TauCeti.Manifold.IsKillingField I (c • X)) ↔
      CMDiff ∞ (T% (c • X)) ∧ ∀ x : M,
        (let _ := instRBM; have _ := instCBM
         TauCeti.Manifold.lieDerivMetric I (c • X) x) = 0 :=
    let _ := instRBM; let _ := instCBM; TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero
  have hk_0 :
      (let _ := instRBN; TauCeti.Manifold.IsKillingField J Y) ↔
      CMDiff ∞ (T% Y) ∧ ∀ y : N,
        (let _ := instRBN; have _ := instCBN; TauCeti.Manifold.lieDerivMetric J Y y) = 0 :=
    let _ := instRBN; let _ := instCBN; TauCeti.Manifold.isKillingField_iff_lieDerivMetric_eq_zero
  rw [hk_pull, hk_0]
  constructor
  · rintro ⟨hcX, hzero⟩
    refine ⟨hsm_iff.mp hcX, fun y ↦ ?_⟩
    ext u v
    have hu := Φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) y u
    have hv := Φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) y v
    have hpt := hlie hcX (Φ.symm y) (mfderiv J I Φ.symm y u) (mfderiv J I Φ.symm y v)
    have hzx := DFunLike.congr_fun (DFunLike.congr_fun (hzero (Φ.symm y))
      (mfderiv J I Φ.symm y u)) (mfderiv J I Φ.symm y v)
    dsimp only at hpt hzx
    rw [hzx] at hpt
    have htarget :
        (let _ := instRBN; have _ := instCBN
         TauCeti.Manifold.lieDerivMetric J Y (Φ (Φ.symm y))
           (mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y u))
           (mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y v))) =
        (let _ := instRBN; have _ := instCBN
         TauCeti.Manifold.lieDerivMetric J Y y u v) :=
      tangent_bin_eq
        (fun z a b ↦ let _ := instRBN; have _ := instCBN
          TauCeti.Manifold.lieDerivMetric J Y z a b)
        (Φ.apply_symm_apply y) hu hv
    exact htarget.symm.trans hpt.symm
  · rintro ⟨hY, hzero⟩
    have hcX := hsm_iff.mpr hY
    refine ⟨hcX, fun x ↦ ?_⟩
    ext u v
    have hpt := hlie hcX x u v
    have hzy := DFunLike.congr_fun (DFunLike.congr_fun (hzero (Φ x))
      (mfderiv I J Φ x u)) (mfderiv I J Φ x v)
    dsimp only at hpt hzy
    exact hpt.trans hzy

private def conjRiemannianIsometry
    {K : Type*} [Group K]
    (g₀ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (hg : ∀ (x : M) (u v : TangentSpace I x),
      g₁.inner x u v = c * g₀.inner (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x v))
    (Ψ :
      let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₀.toRiemannianMetric⟩
      K →* TauCeti.Isom J N)
    (k : K) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    TauCeti.RiemannianIsometry I I M M :=
  let instRBN : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₀.toRiemannianMetric⟩
  let f : N → N := fun y ↦ (let _ := instRBN; Ψ k y)
  let finv : N → N := fun y ↦ (let _ := instRBN; (Ψ k)⁻¹ y)
  have hf_left : ∀ y : N, finv (f y) = y := fun y ↦ by
    let _ := instRBN
    simpa only [f, finv, TauCeti.RiemannianIsometry.inv_apply] using
      (Ψ k).symm_apply_apply y
  have hf_right : ∀ y : N, f (finv y) = y := fun y ↦ by
    let _ := instRBN
    simpa only [f, finv, TauCeti.RiemannianIsometry.inv_apply] using
      (Ψ k).apply_symm_apply y
  have hf_diff : ContMDiff J J ∞ f := by
    let _ := instRBN
    exact (Ψ k).toDiffeomorph.contMDiff
  have hfinv_diff : ContMDiff J J ∞ finv := by
    let _ := instRBN
    exact ((Ψ k)⁻¹).toDiffeomorph.contMDiff
  have hf_inner : ∀ (y : N) (a b : TangentSpace J y),
      g₀.inner (f y) (mfderiv J J f y a) (mfderiv J J f y b) = g₀.inner y a b := fun y a b ↦ by
    let _ := instRBN
    have hi0 (z : N) (u' v' : TangentSpace J z) : inner ℝ u' v' = g₀.inner z u' v' :=
      Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g₀ z u' v'
    have hiso := (Ψ k).inner_mfderiv y a b
    rwa [hi0, hi0] at hiso
  have hconj_inner (x : M) (u v : TangentSpace I x) :
      g₁.inner (Φ.symm (f (Φ x))) (mfderiv I I (fun y ↦ Φ.symm (f (Φ y))) x u)
          (mfderiv I I (fun y ↦ Φ.symm (f (Φ y))) x v) =
        g₁.inner x u v := by
    rw [hg, hg]
    congr 1
    have hd1 : MDiffAt (f ∘ Φ : M → N) x :=
      (hf_diff.contMDiffAt.mdifferentiableAt (by simp)).comp x
        (Φ.contMDiffAt.mdifferentiableAt (by simp))
    have hd2 : MDiffAt Φ.symm (f (Φ x)) :=
      Φ.symm.contMDiffAt.mdifferentiableAt (by simp)
    have hcomp1 :
        mfderiv I I (fun y ↦ Φ.symm (f (Φ y))) x =
          (mfderiv J I Φ.symm (f (Φ x))).comp
            ((mfderiv J J f (Φ x)).comp (mfderiv I J Φ x)) := by
      have h1 :
          mfderiv I I (fun y ↦ Φ.symm (f (Φ y))) x =
            (mfderiv J I Φ.symm ((f ∘ Φ) x)).comp (mfderiv I J (f ∘ Φ) x) :=
        mfderiv_comp x hd2 hd1
      have h2 := mfderiv_comp x
        (hf_diff.contMDiffAt.mdifferentiableAt (by simp))
        (Φ.contMDiffAt.mdifferentiableAt (by simp))
      rw [h1, h2]
      rfl
    have hR (w : TangentSpace J (f (Φ x))) :
        mfderiv I J Φ (Φ.symm (f (Φ x))) (mfderiv J I Φ.symm (f (Φ x)) w) = w :=
      Φ.symm.mfderiv_symm_apply_mfderiv_apply (by simp) (f (Φ x)) w
    rw [hcomp1]
    simp only [ContinuousLinearMap.comp_apply]
    rw [tangent_bin_eq (fun z a b ↦ g₀.inner z a b) (Φ.apply_symm_apply (f (Φ x)))
      (hR _) (hR _)]
    exact hf_inner (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x v)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  { toFun := fun x ↦ Φ.symm (f (Φ x))
    invFun := fun x ↦ Φ.symm (finv (Φ x))
    left_inv := fun x ↦ by simp only [Φ.apply_symm_apply, hf_left, Φ.symm_apply_apply]
    right_inv := fun x ↦ by simp only [Φ.apply_symm_apply, hf_right, Φ.symm_apply_apply]
    contMDiff_toFun := Φ.symm.contMDiff.comp (hf_diff.comp Φ.contMDiff)
    contMDiff_invFun := Φ.symm.contMDiff.comp (hfinv_diff.comp Φ.contMDiff)
    inner_mfderiv' := fun x u v ↦ by
      have hi1 (z : M) (a b : TangentSpace I z) : inner ℝ a b = g₁.inner z a b :=
        Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle g₁ z a b
      rw [hi1, hi1]
      exact hconj_inner x u v }

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem conjRiemannianIsometry_apply
    {K : Type*} [Group K]
    (g₀ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (hg : ∀ (x : M) (u v : TangentSpace I x),
      g₁.inner x u v = c * g₀.inner (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x v))
    (Ψ :
      let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₀.toRiemannianMetric⟩
      K →* TauCeti.Isom J N)
    (k : K) (x : M) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
     conjRiemannianIsometry g₀ g₁ Φ hg Ψ k x) =
      Φ.symm ((let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₀.toRiemannianMetric⟩
               Ψ k (Φ x))) :=
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Transfer of an isometry-group homomorphism $K \to^* \mathrm{Isom}(N, g_0)$ along a
homothetic diffeomorphism $\Phi : M \simeq N$ satisfying $g_1 = c\,\Phi^* g_0$ ($c > 0$). -/
theorem exists_isomGroup_conj_of_homothety_pullback
    {K : Type*} [Group K]
    (g₀ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (hg : ∀ (x : M) (u v : TangentSpace I x),
      g₁.inner x u v = c * g₀.inner (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x v))
    (Ψ :
      let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₀.toRiemannianMetric⟩
      K →* TauCeti.Isom J N) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    ∃ Ψ' : K →* TauCeti.Isom I M,
      (∀ (k : K) (x : M), Ψ' k x = Φ.symm (Ψ k (Φ x))) ∧
      (Function.Injective Ψ → Function.Injective Ψ') := by
  let instRBN : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g₀.toRiemannianMetric⟩
  have hΨ1 (y : N) : (let _ := instRBN; Ψ 1 y) = y := by
    let _ := instRBN
    rw [map_one, TauCeti.RiemannianIsometry.one_apply]
  have hΨmul (k₁ k₂ : K) (y : N) :
      (let _ := instRBN; Ψ (k₁ * k₂) y) = (let _ := instRBN; Ψ k₁ (Ψ k₂ y)) := by
    let _ := instRBN
    rw [map_mul, TauCeti.RiemannianIsometry.mul_apply]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  refine ⟨{ toFun := conjRiemannianIsometry g₀ g₁ Φ hg Ψ
            map_one' := TauCeti.RiemannianIsometry.ext fun x ↦ by
              rw [conjRiemannianIsometry_apply, hΨ1, Φ.symm_apply_apply,
                TauCeti.RiemannianIsometry.one_apply]
            map_mul' := fun k₁ k₂ ↦ TauCeti.RiemannianIsometry.ext fun x ↦ by
              rw [conjRiemannianIsometry_apply, hΨmul, TauCeti.RiemannianIsometry.mul_apply,
                conjRiemannianIsometry_apply, conjRiemannianIsometry_apply,
                Φ.apply_symm_apply] },
    fun k x ↦ conjRiemannianIsometry_apply g₀ g₁ Φ hg Ψ k x, ?_⟩
  intro hΨ k₁ k₂ hk
  apply hΨ
  let _ := instRBN
  refine TauCeti.RiemannianIsometry.ext fun y ↦ ?_
  have h1 := DFunLike.congr_fun hk (Φ.symm y)
  change conjRiemannianIsometry g₀ g₁ Φ hg Ψ k₁ (Φ.symm y) =
    conjRiemannianIsometry g₀ g₁ Φ hg Ψ k₂ (Φ.symm y) at h1
  rw [conjRiemannianIsometry_apply, conjRiemannianIsometry_apply, Φ.apply_symm_apply] at h1
  exact Φ.symm.injective h1

end PullbackTransfer

end HomothetyAndPullbackTransfer

end Papers.arxiv_2409_00910
