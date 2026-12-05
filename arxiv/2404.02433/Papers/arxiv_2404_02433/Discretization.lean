module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changqing Ye, Shubin Fu, Eric T. Chung, "A
   fast cosine transformation accelerated method for predicting effective thermal conductivity",
   arXiv:2404.02433, https://arxiv.org/abs/2404.02433. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_02433.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous RVE Model and Mixed RT₀/TPFA Discretization

Section 2 (`main-text.tex`, lines 96–368): continuous 3D RVE flux
conservation (`continuous_boundary_flux_conservation`), mixed variational integration by parts
(`mixed_variational_integration_by_parts`), affine homogeneous benchmark and
`README.md#formalization-notes` sign check
(`homogeneousAffinePressure_effectiveConductivity`,
`homogeneousAffinePressure_unnegated_effectiveConductivity`), active structured-grid faces
(`ActiveFace`), `RT₀` trapezoidal quadrature (`trapezoidal_quadrature_rt0_x`), global mass lumping
and discrete divergence (`sum_voxelTrapezoidalMass_eq_activeFace`,
`sum_mul_voxelBoundaryFlux_eq_activeFace`), local flux elimination and TPFA reduction
(`forall_sum_reconstructedFaceFlux_eq_zero_iff_tpfaMatrix_mulVec`), discrete boundary flux
conservation (`sum_outletFaceFlux_eq_sum_inletFaceFlux`), and exact homogeneous RVE conductivity
(`discreteEffectiveConductivityZ_homogeneousCellPressure`).
-/

public section

namespace Papers.arxiv_2404_02433

open Matrix MeasureTheory NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. Continuous 3D RVE Model, Mixed Variational Identity, and Homogeneous Benchmark -/

/-- Partial derivative `\partial_x f(x, y, z)` of a 3D scalar field. -/
noncomputable abbrev partialX (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := deriv (fun x' ↦ f x' y z) x
/-- Partial derivative `\partial_y f(x, y, z)` of a 3D scalar field. -/
noncomputable abbrev partialY (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := deriv (fun y' ↦ f x y' z) y
/-- Partial derivative `\partial_z f(x, y, z)` of a 3D scalar field. -/
noncomputable abbrev partialZ (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ := deriv (fun z' ↦ f x y z') z
/-- Spatial divergence `\nabla \cdot \bm{v} = \partial_x v^x + \partial_y v^y + \partial_z v^z`. -/
noncomputable abbrev divergence3D (vx vy vz : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  partialX vx x y z + partialY vy x y z + partialZ vz x y z

private abbrev IsC1 (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2

private lemma hasDerivAt_partialX {f : ℝ → ℝ → ℝ → ℝ} (hf : IsC1 f) (x y z : ℝ) :
    HasDerivAt (fun x' ↦ f x' y z)
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2) (x, y, z) (1, 0, 0)) x := by
  have hc : HasDerivAt (fun x' : ℝ ↦ (x', y, z)) (1, 0, 0) x :=
    (hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_const x z))
  exact (hf.differentiable_one (x, y, z)).hasFDerivAt.comp_hasDerivAt x hc

private lemma continuous_partialX {f : ℝ → ℝ → ℝ → ℝ} (hf : IsC1 f) :
    Continuous fun q : ℝ × ℝ × ℝ ↦ partialX f q.1 q.2.1 q.2.2 := by
  have heq : (fun q : ℝ × ℝ × ℝ ↦ partialX f q.1 q.2.1 q.2.2) =
      fun q ↦ fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ f r.1 r.2.1 r.2.2) q (1, 0, 0) :=
    funext fun ⟨x, y, z⟩ ↦ (hasDerivAt_partialX hf x y z).deriv
  exact heq ▸ (hf.continuous_fderiv_apply one_ne_zero).comp (continuous_id.prodMk continuous_const)

private lemma isC1_swapXY {f : ℝ → ℝ → ℝ → ℝ} (hf : IsC1 f) : IsC1 fun y x z ↦ f x y z :=
  hf.comp ((contDiff_snd (E := ℝ) (F := ℝ × ℝ)).fst.prodMk
    ((contDiff_fst (E := ℝ) (F := ℝ × ℝ)).prodMk (contDiff_snd (E := ℝ) (F := ℝ × ℝ)).snd))
private lemma isC1_cycleZ {f : ℝ → ℝ → ℝ → ℝ} (hf : IsC1 f) : IsC1 fun z x y ↦ f x y z :=
  hf.comp ((contDiff_snd (E := ℝ) (F := ℝ × ℝ)).fst.prodMk
    ((contDiff_snd (E := ℝ) (F := ℝ × ℝ)).snd.prodMk (contDiff_fst (E := ℝ) (F := ℝ × ℝ))))

private lemma integral_partialX_eq_sub {f : ℝ → ℝ → ℝ → ℝ} (hf : IsC1 f) (Lx y z : ℝ) :
    (∫ x in 0..Lx, partialX f x y z) = f Lx y z - f 0 y z :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ f x y z)
    (f' := fun x ↦ partialX f x y z)
    (fun x _ ↦ by have hd := hasDerivAt_partialX hf x y z; rwa [← hd.deriv] at hd)
    (((continuous_partialX hf).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))).intervalIntegrable 0 Lx)

private lemma partialX_mul {p w : ℝ → ℝ → ℝ → ℝ} (hp : IsC1 p) (hw : IsC1 w) (x y z : ℝ) :
    partialX (fun x' y' z' ↦ p x' y' z' * w x' y' z') x y z =
      partialX p x y z * w x y z + p x y z * partialX w x y z := by
  have hp1 := hasDerivAt_partialX hp x y z; have hw1 := hasDerivAt_partialX hw x y z
  rw [← hp1.deriv] at hp1; rw [← hw1.deriv] at hw1; exact (hp1.mul hw1).deriv

private lemma swap_int_cont {g : ℝ → ℝ → ℝ} (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2)
    (a b c d : ℝ) : (∫ x in a..b, ∫ y in c..d, g x y) = ∫ y in c..d, ∫ x in a..b, g x y :=
  MeasureTheory.intervalIntegral_intervalIntegral_swap
    ((hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

private lemma cont_param_int {α : Type*} [TopologicalSpace α] {g : α → ℝ → ℝ}
    (hg : Continuous fun p : α × ℝ ↦ g p.1 p.2) (a b : ℝ) :
    Continuous fun x ↦ ∫ y in a..b, g x y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg a b

private lemma double_int_add {f g : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2)
    (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2) (Lx Ly : ℝ) :
    (∫ x in 0..Lx, ∫ y in 0..Ly, (f x y + g x y)) =
      (∫ x in 0..Lx, ∫ y in 0..Ly, f x y) + ∫ x in 0..Lx, ∫ y in 0..Ly, g x y := by
  simp_rw [show ∀ x, (∫ y in 0..Ly, (f x y + g x y)) = (∫ y in 0..Ly, f x y) + ∫ y in 0..Ly, g x y
    from fun x ↦ intervalIntegral.integral_add
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Ly)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Ly)]
  exact intervalIntegral.integral_add ((cont_param_int hf 0 Ly).intervalIntegrable 0 Lx)
    ((cont_param_int hg 0 Ly).intervalIntegrable 0 Lx)

private lemma triple_int_add {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1 q.2.2)
    (hg : Continuous fun q : ℝ × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2) (Lx Ly Lz : ℝ) :
    (∫ x in 0..Lx, ∫ y in 0..Ly, ∫ z in 0..Lz, (f x y z + g x y z)) =
      (∫ x in 0..Lx, ∫ y in 0..Ly, ∫ z in 0..Lz, f x y z) +
        ∫ x in 0..Lx, ∫ y in 0..Ly, ∫ z in 0..Lz, g x y z := by
  have cz (x y : ℝ) : Continuous fun z : ℝ ↦ (x, y, z) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  simp_rw [show ∀ x y, (∫ z in 0..Lz, (f x y z + g x y z)) =
    (∫ z in 0..Lz, f x y z) + ∫ z in 0..Lz, g x y z from fun x y ↦ intervalIntegral.integral_add
      ((hf.comp (cz x y)).intervalIntegrable 0 Lz) ((hg.comp (cz x y)).intervalIntegrable 0 Lz)]
  have cp : Continuous fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1, p.1.2, p.2) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  exact double_int_add (cont_param_int (α := ℝ × ℝ) (g := fun p z ↦ f p.1 p.2 z) (hf.comp cp) 0 Lz)
    (cont_param_int (α := ℝ × ℝ) (g := fun p z ↦ g p.1 p.2 z) (hg.comp cp) 0 Lz) Lx Ly

private lemma triple_int_congr {Lx Ly Lz : ℝ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (hLz : 0 ≤ Lz)
    {f g : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ z ∈ Set.Icc 0 Lz, f x y z = g x y z) :
    (∫ x in 0..Lx, ∫ y in 0..Ly, ∫ z in 0..Lz, f x y z) =
      ∫ x in 0..Lx, ∫ y in 0..Ly, ∫ z in 0..Lz, g x y z :=
  intervalIntegral.integral_congr fun x hx ↦ intervalIntegral.integral_congr fun y hy ↦
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [Set.uIcc_of_le hLx] at hx; rw [Set.uIcc_of_le hLy] at hy; rw [Set.uIcc_of_le hLz] at hz
      exact h x hx y hy z hz

private lemma triple_divergence_eq_boundary_flux {Lx Ly Lz : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz) {Fx Fy Fz : ℝ → ℝ → ℝ → ℝ}
    (hFx : IsC1 Fx) (hFy : IsC1 Fy) (hFz : IsC1 Fz)
    (hFx0 : ∀ y ∈ Set.Icc 0 Ly, ∀ z ∈ Set.Icc 0 Lz, Fx 0 y z = 0)
    (hFxL : ∀ y ∈ Set.Icc 0 Ly, ∀ z ∈ Set.Icc 0 Lz, Fx Lx y z = 0)
    (hFy0 : ∀ x ∈ Set.Icc 0 Lx, ∀ z ∈ Set.Icc 0 Lz, Fy x 0 z = 0)
    (hFyL : ∀ x ∈ Set.Icc 0 Lx, ∀ z ∈ Set.Icc 0 Lz, Fy x Ly z = 0) :
    (∫ x in 0..Lx, ∫ y in 0..Ly, ∫ z in 0..Lz, divergence3D Fx Fy Fz x y z) =
      (∫ x in 0..Lx, ∫ y in 0..Ly, Fz x y Lz) + ∫ x in 0..Lx, ∫ y in 0..Ly, -Fz x y 0 := by
  have hcx := continuous_partialX hFx
  have hcy : Continuous fun q : ℝ × ℝ × ℝ ↦ partialY Fy q.1 q.2.1 q.2.2 :=
    (continuous_partialX (f := fun y x z ↦ Fy x y z) (isC1_swapXY hFy)).comp
      (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))
  have hcz : Continuous fun q : ℝ × ℝ × ℝ ↦ partialZ Fz q.1 q.2.1 q.2.2 :=
    (continuous_partialX (f := fun z x y ↦ Fz x y z) (isC1_cycleZ hFz)).comp
      (continuous_snd.snd.prodMk (continuous_fst.prodMk continuous_snd.fst))
  rw [triple_int_add (hcx.add hcy) hcz, triple_int_add hcx hcy]
  have hX : (∫ x in 0..Lx, ∫ y in 0..Ly, ∫ z in 0..Lz, partialX Fx x y z) = 0 := by
    rw [swap_int_cont (cont_param_int (α := ℝ × ℝ) (g := fun p z ↦ partialX Fx p.1 p.2 z)
      (hcx.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))) 0 Lz)]
    refine (intervalIntegral.integral_congr fun y hy ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hLy.le] at hy
    rw [swap_int_cont (hcx.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))]
    refine (intervalIntegral.integral_congr fun z hz ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hLz.le] at hz
    rw [integral_partialX_eq_sub hFx Lx y z, hFxL y hy z hz, hFx0 y hy z hz, sub_self]
  have hY : (∫ x in 0..Lx, ∫ y in 0..Ly, ∫ z in 0..Lz, partialY Fy x y z) = 0 := by
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hLx.le] at hx
    rw [swap_int_cont (hcy.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))]
    refine (intervalIntegral.integral_congr fun z hz ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hLz.le] at hz
    exact (integral_partialX_eq_sub (f := fun y' x' z' ↦ Fy x' y' z')
      (isC1_swapXY hFy) Ly x z).trans (by rw [hFyL x hx z hz, hFy0 x hx z hz, sub_self])
  have hZ : (∫ x in 0..Lx, ∫ y in 0..Ly, ∫ z in 0..Lz, partialZ Fz x y z) =
      (∫ x in 0..Lx, ∫ y in 0..Ly, Fz x y Lz) + ∫ x in 0..Lx, ∫ y in 0..Ly, -Fz x y 0 := by
    simp_rw [show ∀ x y, (∫ z in 0..Lz, partialZ Fz x y z) = Fz x y Lz + -Fz x y 0 from fun x y ↦
      (integral_partialX_eq_sub (f := fun z' x' y' ↦ Fz x' y' z') (isC1_cycleZ hFz) Lz x y).trans
        (sub_eq_add_neg _ _)]
    exact double_int_add
      (hFz.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
      ((hFz.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).neg)
      Lx Ly
  rw [hX, hY, hZ]; ring

/-- Continuous boundary flux conservation on `[0, Lx] × [0, Ly] × [0, Lz]` for a `C¹`
divergence-free flux field `(vx, vy, vz)` with homogeneous Neumann BCs on `\Gamma_{\mathrm{N}}`. -/
theorem continuous_boundary_flux_conservation {Lx Ly Lz : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hLz : 0 < Lz) {vx vy vz : ℝ → ℝ → ℝ → ℝ}
    (hvx : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ ↦ vx q.1 q.2.1 q.2.2)
    (hvy : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ ↦ vy q.1 q.2.1 q.2.2)
    (hvz : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ ↦ vz q.1 q.2.1 q.2.2)
    (hdiv : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ z ∈ Set.Icc 0 Lz,
      divergence3D vx vy vz x y z = 0)
    (hvx0 : ∀ y ∈ Set.Icc 0 Ly, ∀ z ∈ Set.Icc 0 Lz, vx 0 y z = 0)
    (hvxL : ∀ y ∈ Set.Icc 0 Ly, ∀ z ∈ Set.Icc 0 Lz, vx Lx y z = 0)
    (hvy0 : ∀ x ∈ Set.Icc 0 Lx, ∀ z ∈ Set.Icc 0 Lz, vy x 0 z = 0)
    (hvyL : ∀ x ∈ Set.Icc 0 Lx, ∀ z ∈ Set.Icc 0 Lz, vy x Ly z = 0) :
    (∫ x in 0..Lx, ∫ y in 0..Ly, vz x y Lz) + (∫ x in 0..Lx, ∫ y in 0..Ly, -vz x y 0) = 0 := by
  rw [← triple_divergence_eq_boundary_flux hLx hLy hLz hvx hvy hvz hvx0 hvxL hvy0 hvyL,
    triple_int_congr hLx.le hLy.le hLz.le (g := fun _ _ _ ↦ 0) hdiv]; simp

/-- Mixed variational integration-by-parts identity on `[0, Lx] × [0, Ly] × [0, Lz]`. -/
theorem mixed_variational_integration_by_parts {Lx Ly Lz pIn pOut : ℝ} (hLx : 0 < Lx)
    (hLy : 0 < Ly) (hLz : 0 < Lz) {κx κy κz p wx wy wz : ℝ → ℝ → ℝ → ℝ}
    (hκx : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ z ∈ Set.Icc 0 Lz, κx x y z ≠ 0)
    (hκy : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ z ∈ Set.Icc 0 Lz, κy x y z ≠ 0)
    (hκz : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ z ∈ Set.Icc 0 Lz, κz x y z ≠ 0)
    (hp : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ ↦ p q.1 q.2.1 q.2.2)
    (hwx : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ ↦ wx q.1 q.2.1 q.2.2)
    (hwy : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ ↦ wy q.1 q.2.1 q.2.2)
    (hwz : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ ↦ wz q.1 q.2.1 q.2.2)
    (hpIn : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, p x y 0 = pIn)
    (hpOut : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, p x y Lz = pOut)
    (hwx0 : ∀ y ∈ Set.Icc 0 Ly, ∀ z ∈ Set.Icc 0 Lz, wx 0 y z = 0)
    (hwxL : ∀ y ∈ Set.Icc 0 Ly, ∀ z ∈ Set.Icc 0 Lz, wx Lx y z = 0)
    (hwy0 : ∀ x ∈ Set.Icc 0 Lx, ∀ z ∈ Set.Icc 0 Lz, wy x 0 z = 0)
    (hwyL : ∀ x ∈ Set.Icc 0 Lx, ∀ z ∈ Set.Icc 0 Lz, wy x Ly z = 0) :
    (∫ x in 0..Lx, ∫ y in 0..Ly, ∫ z in 0..Lz,
      (((κx x y z)⁻¹ * (-κx x y z * partialX p x y z) * wx x y z +
        (κy x y z)⁻¹ * (-κy x y z * partialY p x y z) * wy x y z +
        (κz x y z)⁻¹ * (-κz x y z * partialZ p x y z) * wz x y z) -
        p x y z * divergence3D wx wy wz x y z)) =
      -pOut * (∫ x in 0..Lx, ∫ y in 0..Ly, wz x y Lz) -
        pIn * (∫ x in 0..Lx, ∫ y in 0..Ly, -wz x y 0) := by
  let Fx := fun x y z ↦ p x y z * wx x y z; let Fy := fun x y z ↦ p x y z * wy x y z
  let Fz := fun x y z ↦ p x y z * wz x y z
  rw [triple_int_congr hLx.le hLy.le hLz.le (g := fun x y z ↦ -divergence3D Fx Fy Fz x y z)
    fun x hx y hy z hz ↦ by
      have hdx : partialX Fx x y z = partialX p x y z * wx x y z + p x y z * partialX wx x y z :=
        partialX_mul hp hwx x y z
      have hdy : partialY Fy x y z = partialY p x y z * wy x y z + p x y z * partialY wy x y z :=
        partialX_mul (p := fun y' x' z' ↦ p x' y' z') (w := fun y' x' z' ↦ wy x' y' z')
          (isC1_swapXY hp) (isC1_swapXY hwy) y x z
      have hdz : partialZ Fz x y z = partialZ p x y z * wz x y z + p x y z * partialZ wz x y z :=
        partialX_mul (p := fun z' x' y' ↦ p x' y' z') (w := fun z' x' y' ↦ wz x' y' z')
          (isC1_cycleZ hp) (isC1_cycleZ hwz) z x y
      have := hκx x hx y hy z hz; have := hκy x hx y hy z hz; have := hκz x hx y hy z hz
      dsimp only [divergence3D]; rw [hdx, hdy, hdz]; field_simp; ring]
  have hneg : (∫ x in 0..Lx, ∫ y in 0..Ly, ∫ z in 0..Lz, -divergence3D Fx Fy Fz x y z) =
      -(∫ x in 0..Lx, ∫ y in 0..Ly, ∫ z in 0..Lz, divergence3D Fx Fy Fz x y z) := by
    simp_rw [intervalIntegral.integral_neg]
  rw [hneg, triple_divergence_eq_boundary_flux hLx hLy hLz (hp.mul hwx) (hp.mul hwy) (hp.mul hwz)
    (fun y hy z hz ↦ by simp [Fx, hwx0 y hy z hz]) (fun y hy z hz ↦ by simp [Fx, hwxL y hy z hz])
    (fun x hx z hz ↦ by simp [Fy, hwy0 x hx z hz]) (fun x hx z hz ↦ by simp [Fy, hwyL x hx z hz])]
  have hsc (f g : ℝ → ℝ → ℝ) (c : ℝ)
      (hfg : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, f x y = c * g x y) :
      (∫ x in 0..Lx, ∫ y in 0..Ly, f x y) = c * ∫ x in 0..Lx, ∫ y in 0..Ly, g x y := by
    simp_rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x hx ↦ intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le hLx.le] at hx; rw [Set.uIcc_of_le hLy.le] at hy; exact hfg x hx y hy
  rw [hsc (fun x y ↦ Fz x y Lz) (fun x y ↦ wz x y Lz) pOut
      fun x hx y hy ↦ by simp [Fz, hpOut x hx y hy],
    hsc (fun x y ↦ -Fz x y 0) (fun x y ↦ -wz x y 0) pIn
      fun x hx y hy ↦ by simp [Fz, hpIn x hx y hy]]; ring

/-- Exact affine pressure profile `p(z) = pIn + ((pOut - pIn) / Lz) z` on a homogeneous RVE. -/
noncomputable def homogeneousAffinePressure (Lz pIn pOut z : ℝ) : ℝ := pIn + (pOut - pIn) / Lz * z
theorem homogeneousAffinePressure_def (Lz pIn pOut z : ℝ) :
    homogeneousAffinePressure Lz pIn pOut z = pIn + (pOut - pIn) / Lz * z := by rfl
@[simp, grind =] theorem homogeneousAffinePressure_apply (Lz pIn pOut z : ℝ) :
    homogeneousAffinePressure Lz pIn pOut z = pIn + (pOut - pIn) / Lz * z := by rfl
theorem homogeneousAffinePressure_zero (Lz pIn pOut : ℝ) :
    homogeneousAffinePressure Lz pIn pOut 0 = pIn := by simp
theorem homogeneousAffinePressure_at_length {Lz : ℝ} (hLz : Lz ≠ 0) (pIn pOut : ℝ) :
    homogeneousAffinePressure Lz pIn pOut Lz = pOut := by
  rw [homogeneousAffinePressure_apply]; field_simp; ring
@[simp] theorem deriv_homogeneousAffinePressure (Lz pIn pOut z : ℝ) :
    deriv (homogeneousAffinePressure Lz pIn pOut) z = (pOut - pIn) / Lz := by
  have heq : homogeneousAffinePressure Lz pIn pOut = fun z' ↦ pIn + (pOut - pIn) / Lz * z' := rfl
  have hmul := (hasDerivAt_id z).const_mul ((pOut - pIn) / Lz); rw [mul_one] at hmul
  have hadd := (hasDerivAt_const z pIn).add hmul; rw [zero_add] at hadd; exact heq ▸ hadd.deriv
@[simp] theorem second_deriv_homogeneousAffinePressure (Lz pIn pOut z : ℝ) :
    deriv (deriv (homogeneousAffinePressure Lz pIn pOut)) z = 0 := by
  rw [funext (deriv_homogeneousAffinePressure Lz pIn pOut), deriv_const]

/-- Outward-flux effective conductivity formula recovers `\kappa^z` on a homogeneous RVE. -/
theorem homogeneousAffinePressure_effectiveConductivity {Lx Ly Lz κz pIn pOut : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz) (hp : pIn ≠ pOut) :
    Lz * (∫ _x in 0..Lx, ∫ _y in 0..Ly, (-κz * deriv (homogeneousAffinePressure Lz pIn pOut) Lz)) /
      (Lx * Ly * (pIn - pOut)) = κz := by
  have := hLx.ne'; have := hLy.ne'; have := hLz.ne'; have := sub_ne_zero.mpr hp
  simp only [deriv_homogeneousAffinePressure, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]; field_simp; ring

/-- Un-negated boundary expression evaluates to `-\kappa^z` on a homogeneous RVE. -/
theorem homogeneousAffinePressure_unnegated_effectiveConductivity {Lx Ly Lz κz pIn pOut : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hLz : 0 < Lz) (hp : pIn ≠ pOut) :
    Lz * (∫ _x in 0..Lx, ∫ _y in 0..Ly, (κz * deriv (homogeneousAffinePressure Lz pIn pOut) Lz)) /
      (Lx * Ly * (pIn - pOut)) = -κz := by
  have := hLx.ne'; have := hLy.ne'; have := hLz.ne'; have := sub_ne_zero.mpr hp
  simp only [deriv_homogeneousAffinePressure, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]; field_simp; ring

/-! ### 2. Active Structured-Grid Faces, RT₀ Quadrature, and Face Operators -/

/-- Active structured-grid faces `\mathcal{F}_h^\circ` excluding `\Gamma_{\mathrm{N}}`. -/
inductive ActiveFace (Nx Ny Nz : ℕ) : Type
  | internalX (i : Fin (Nx - 1)) (j : Fin Ny) (k : Fin Nz)
  | internalY (i : Fin Nx) (j : Fin (Ny - 1)) (k : Fin Nz)
  | internalZ (i : Fin Nx) (j : Fin Ny) (k : Fin (Nz - 1))
  | inlet (i : Fin Nx) (j : Fin Ny) (h : Fin (min Nz 1))
  | outlet (i : Fin Nx) (j : Fin Ny) (h : Fin (min Nz 1))
  deriving DecidableEq

/-- Sum-of-products decomposition equivalence for `ActiveFace Nx Ny Nz`. -/
def activeFaceEquiv (Nx Ny Nz : ℕ) : ActiveFace Nx Ny Nz ≃
    (Fin (Nx - 1) × Fin Ny × Fin Nz) ⊕ (Fin Nx × Fin (Ny - 1) × Fin Nz) ⊕
    (Fin Nx × Fin Ny × Fin (Nz - 1)) ⊕ (Fin Nx × Fin Ny × Fin (min Nz 1)) ⊕
    (Fin Nx × Fin Ny × Fin (min Nz 1)) where
  toFun | .internalX i j k => .inl (i, j, k) | .internalY i j k => .inr (.inl (i, j, k))
        | .internalZ i j k => .inr (.inr (.inl (i, j, k)))
        | .inlet i j h => .inr (.inr (.inr (.inl (i, j, h))))
        | .outlet i j h => .inr (.inr (.inr (.inr (i, j, h))))
  invFun | .inl (i, j, k) => .internalX i j k | .inr (.inl (i, j, k)) => .internalY i j k
         | .inr (.inr (.inl (i, j, k))) => .internalZ i j k
         | .inr (.inr (.inr (.inl (i, j, h)))) => .inlet i j h
         | .inr (.inr (.inr (.inr (i, j, h)))) => .outlet i j h
  left_inv F := by cases F <;> rfl
  right_inv s := by rcases s with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl

instance instFintypeActiveFace (Nx Ny Nz : ℕ) : Fintype (ActiveFace Nx Ny Nz) :=
  Fintype.ofEquiv _ (activeFaceEquiv Nx Ny Nz).symm

/-- Partition of a sum over `ActiveFace Nx Ny Nz` into internal, inlet, and outlet faces. -/
theorem sum_activeFace {Nx Ny Nz : ℕ} (g : ActiveFace Nx Ny Nz → ℝ) :
    (∑ F : ActiveFace Nx Ny Nz, g F) =
      ((∑ i : Fin (Nx - 1), ∑ j : Fin Ny, ∑ k : Fin Nz, g (.internalX i j k)) +
        (∑ i : Fin Nx, ∑ j : Fin (Ny - 1), ∑ k : Fin Nz, g (.internalY i j k)) +
        (∑ i : Fin Nx, ∑ j : Fin Ny, ∑ k : Fin (Nz - 1), g (.internalZ i j k))) +
      (if hNz : 0 < Nz then
        ∑ i : Fin Nx, ∑ j : Fin Ny, g (.inlet i j ⟨0, Nat.lt_min.mpr ⟨hNz, zero_lt_one⟩⟩) else 0) +
      (if hNz : 0 < Nz then
        ∑ i : Fin Nx, ∑ j : Fin Ny, g (.outlet i j ⟨0, Nat.lt_min.mpr ⟨hNz, zero_lt_one⟩⟩)
      else 0) := by
  rw [← Equiv.sum_comp (activeFaceEquiv Nx Ny Nz).symm g]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, activeFaceEquiv, Equiv.coe_fn_symm_mk]
  by_cases hNz : 0 < Nz
  · simp only [hNz, ↓reduceDIte]; simp_rw [show ∀ f : Fin (min Nz 1) → ℝ,
      (∑ h, f h) = f ⟨0, Nat.lt_min.mpr ⟨hNz, zero_lt_one⟩⟩ from fun f ↦ Finset.sum_eq_single _
        (fun h _ hh ↦ (hh (Fin.ext (by have := h.isLt; omega))).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]; ring
  · have : IsEmpty (Fin (min Nz 1)) := ⟨fun h ↦ by have := h.isLt; omega⟩; simp [hNz, add_assoc]

/-- Elementwise one-dimensional `\mathrm{RT}_0` linear flux component on `[x_0, x_0 + h]`. -/
noncomputable def rt0AxisInterp (vLeft vRight x0 h x : ℝ) : ℝ :=
  vLeft + (vRight - vLeft) * ((x - x0) / h)
@[simp, grind =] theorem rt0AxisInterp_apply (vLeft vRight x0 h x : ℝ) :
    rt0AxisInterp vLeft vRight x0 h x = vLeft + (vRight - vLeft) * ((x - x0) / h) := by rfl
/-- Affine `a * x + b` representation of `rt0AxisInterp`. -/
theorem rt0AxisInterp_eq_affine (vLeft vRight x0 h x : ℝ) : rt0AxisInterp vLeft vRight x0 h x =
    ((vRight - vLeft) / h) * x + (vLeft - (vRight - vLeft) * x0 / h) := by
  rw [rt0AxisInterp_apply]; ring

/-- Coordinates `(x_0 + b_x h^x, y_0 + b_y h^y, z_0 + b_z h^z)` of the 8 voxel vertices. -/
noncomputable def voxelVertex (x0 y0 z0 hx hy hz : ℝ) (b : Fin 2 × Fin 2 × Fin 2) : ℝ × ℝ × ℝ :=
  (x0 + (b.1.1 : ℝ) * hx, y0 + (b.2.1.1 : ℝ) * hy, z0 + (b.2.2.1 : ℝ) * hz)
@[simp, grind =] theorem voxelVertex_apply (x0 y0 z0 hx hy hz : ℝ) (b : Fin 2 × Fin 2 × Fin 2) :
    voxelVertex x0 y0 z0 hx hy hz b =
      (x0 + (b.1.1 : ℝ) * hx, y0 + (b.2.1.1 : ℝ) * hy, z0 + (b.2.2.1 : ℝ) * hz) := by rfl

/-- Nodal evaluation of an `\mathrm{RT}_0` `x`-component at the 8 voxel vertices. -/
theorem rt0AxisInterp_voxelVertex_x {hx : ℝ} (hhx : hx ≠ 0)
    (vLeft vRight x0 y0 z0 hy hz : ℝ) (b : Fin 2 × Fin 2 × Fin 2) :
    rt0AxisInterp vLeft vRight x0 hx (voxelVertex x0 y0 z0 hx hy hz b).1 =
      if b.1 = 0 then vLeft else vRight := by
  rcases b with ⟨bx, _, _⟩; fin_cases bx; · simp
  simp only [voxelVertex_apply, rt0AxisInterp_apply, Nat.cast_one, one_mul]
  split_ifs with h; · exact absurd h (by decide)
  field_simp; ring

/-- Exact 8-node trapezoidal quadrature rule for `\mathrm{RT}_0` `x`-flux components on a voxel. -/
theorem trapezoidal_quadrature_rt0_x {hx : ℝ} (hhx : hx ≠ 0)
    (vLeft vRight wLeft wRight x0 y0 z0 hy hz : ℝ) :
    (hx * hy * hz / 8) * (∑ b : Fin 2 × Fin 2 × Fin 2,
      rt0AxisInterp vLeft vRight x0 hx (voxelVertex x0 y0 z0 hx hy hz b).1 *
        rt0AxisInterp wLeft wRight x0 hx (voxelVertex x0 y0 z0 hx hy hz b).1) =
      (hx * hy * hz / 2) * (vLeft * wLeft + vRight * wRight) := by
  simp_rw [rt0AxisInterp_voxelVertex_x hhx]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte]; ring

/-- Unscaled face conductivity `\kappa_F` (`harmonicMean` internally, `2 \kappa^z` on boundary). -/
noncomputable def faceConductivity {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) : ActiveFace Nx Ny Nz → ℝ
  | .internalX i j k => harmonicFaceX κx i j k | .internalY i j k => harmonicFaceY κy i j k
  | .internalZ i j k => harmonicFaceZ κz i j k
  | .inlet i j h => 2 * κz (i, j, ⟨0, by have := h.isLt; omega⟩)
  | .outlet i j h => 2 * κz (i, j, ⟨Nz - 1, by have := h.isLt; omega⟩)
theorem faceConductivity_def {Nx Ny Nz : ℕ} (κx κy κz : GridIndex Nx Ny Nz → ℝ)
    (F : ActiveFace Nx Ny Nz) : faceConductivity κx κy κz F = match F with
      | .internalX i j k => harmonicFaceX κx i j k | .internalY i j k => harmonicFaceY κy i j k
      | .internalZ i j k => harmonicFaceZ κz i j k
      | .inlet i j h => 2 * κz (i, j, ⟨0, by have := h.isLt; omega⟩)
      | .outlet i j h => 2 * κz (i, j, ⟨Nz - 1, by have := h.isLt; omega⟩) := by cases F <;> rfl
/-- Strict positivity of `faceConductivity` when element conductivities are strictly positive. -/
theorem faceConductivity_pos {Nx Ny Nz : ℕ} {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx)
    (F : ActiveFace Nx Ny Nz) : 0 < faceConductivity κx κy κz F := by
  cases F <;> simp only [faceConductivity, harmonicFaceX_apply, harmonicFaceY_apply,
    harmonicFaceZ_apply]
  · exact harmonicMean_pos (hκx _) (hκx _)
  · exact harmonicMean_pos (hκy _) (hκy _)
  · exact harmonicMean_pos (hκz _) (hκz _)
  · exact mul_pos two_pos (hκz _)
  · exact mul_pos two_pos (hκz _)

/-- Divided pressure difference `p_F^\delta` across an active face `F` with zero ghost cells. -/
noncomputable def facePressureDiff {Nx Ny Nz : ℕ} (hx hy hz : ℝ)
    (p : GridIndex Nx Ny Nz → ℝ) : ActiveFace Nx Ny Nz → ℝ
  | .internalX i j k => (p (⟨i.1 + 1, by omega⟩, j, k) - p (⟨i.1, by omega⟩, j, k)) / hx
  | .internalY i j k => (p (i, ⟨j.1 + 1, by omega⟩, k) - p (i, ⟨j.1, by omega⟩, k)) / hy
  | .internalZ i j k => (p (i, j, ⟨k.1 + 1, by omega⟩) - p (i, j, ⟨k.1, by omega⟩)) / hz
  | .inlet i j h => p (i, j, ⟨0, by have := h.isLt; omega⟩) / hz
  | .outlet i j h => -p (i, j, ⟨Nz - 1, by have := h.isLt; omega⟩) / hz
theorem facePressureDiff_def {Nx Ny Nz : ℕ} (hx hy hz : ℝ) (p : GridIndex Nx Ny Nz → ℝ)
    (F : ActiveFace Nx Ny Nz) : facePressureDiff hx hy hz p F = match F with
      | .internalX i j k => (p (⟨i.1 + 1, by omega⟩, j, k) - p (⟨i.1, by omega⟩, j, k)) / hx
      | .internalY i j k => (p (i, ⟨j.1 + 1, by omega⟩, k) - p (i, ⟨j.1, by omega⟩, k)) / hy
      | .internalZ i j k => (p (i, j, ⟨k.1 + 1, by omega⟩) - p (i, j, ⟨k.1, by omega⟩)) / hz
      | .inlet i j h => p (i, j, ⟨0, by have := h.isLt; omega⟩) / hz
      | .outlet i j h => -p (i, j, ⟨Nz - 1, by have := h.isLt; omega⟩) / hz := by cases F <;> rfl

/-- Boundary Dirichlet pressure term `\tilde{p}_F` (`pOut`, `-pIn`, or `0` internally). -/
def faceBoundaryTerm {Nx Ny Nz : ℕ} (pIn pOut : ℝ) : ActiveFace Nx Ny Nz → ℝ
  | .internalX .. | .internalY .. | .internalZ .. => 0 | .inlet .. => -pIn | .outlet .. => pOut
theorem faceBoundaryTerm_def {Nx Ny Nz : ℕ} (pIn pOut : ℝ) (F : ActiveFace Nx Ny Nz) :
    faceBoundaryTerm pIn pOut F = match F with
      | .internalX .. | .internalY .. | .internalZ .. => 0
      | .inlet .. => -pIn | .outlet .. => pOut := by cases F <;> rfl

/-- Locally eliminated TPFA face flux `v_F = -\kappa_F (p_F^\delta + \tilde{p}_F / hz)`. -/
noncomputable def reconstructedFaceFlux {Nx Ny Nz : ℕ} (κx κy κz : GridIndex Nx Ny Nz → ℝ)
    (hx hy hz pIn pOut : ℝ) (p : GridIndex Nx Ny Nz → ℝ) (F : ActiveFace Nx Ny Nz) : ℝ :=
  -faceConductivity κx κy κz F * (facePressureDiff hx hy hz p F + faceBoundaryTerm pIn pOut F / hz)
@[simp, grind =] theorem reconstructedFaceFlux_apply {Nx Ny Nz : ℕ}
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (hx hy hz pIn pOut : ℝ)
    (p : GridIndex Nx Ny Nz → ℝ) (F : ActiveFace Nx Ny Nz) :
    reconstructedFaceFlux κx κy κz hx hy hz pIn pOut p F = -faceConductivity κx κy κz F *
      (facePressureDiff hx hy hz p F + faceBoundaryTerm pIn pOut F / hz) := by rfl

/-! ### 3. Global Mass Lumping, Discrete Divergence, and Reduction to Scaled TPFA -/

private def vLeftX {Nx Ny Nz} (v : ActiveFace Nx Ny Nz → ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) :
    ℝ := if h : 0 < i.1 then v (.internalX ⟨i.1 - 1, by omega⟩ j k) else 0
private def vRightX {Nx Ny Nz} (v : ActiveFace Nx Ny Nz → ℝ) (i : Fin Nx) (j : Fin Ny)
    (k : Fin Nz) : ℝ := if h : i.1 + 1 < Nx then v (.internalX ⟨i.1, by omega⟩ j k) else 0
private def vLeftY {Nx Ny Nz} (v : ActiveFace Nx Ny Nz → ℝ) (i : Fin Nx) (j : Fin Ny) (k : Fin Nz) :
    ℝ := if h : 0 < j.1 then v (.internalY i ⟨j.1 - 1, by omega⟩ k) else 0
private def vRightY {Nx Ny Nz} (v : ActiveFace Nx Ny Nz → ℝ) (i : Fin Nx) (j : Fin Ny)
    (k : Fin Nz) : ℝ := if h : j.1 + 1 < Ny then v (.internalY i ⟨j.1, by omega⟩ k) else 0
private def vLeftZ {Nx Ny Nz} (v : ActiveFace Nx Ny Nz → ℝ) (i : Fin Nx) (j : Fin Ny)
    (k : Fin Nz) : ℝ :=
  if h : 0 < k.1 then v (.internalZ i j ⟨k.1 - 1, by omega⟩) else v (.inlet i j ⟨0, by omega⟩)
private def vRightZ {Nx Ny Nz} (v : ActiveFace Nx Ny Nz → ℝ) (i : Fin Nx) (j : Fin Ny)
    (k : Fin Nz) : ℝ :=
  if h : k.1 + 1 < Nz then v (.internalZ i j ⟨k.1, by omega⟩) else v (.outlet i j ⟨0, by omega⟩)

/-- Voxel trapezoidal mass contribution on `T_{i,j,k}` with homogeneous Neumann BCs. -/
noncomputable def voxelTrapezoidalMass {Nx Ny Nz : ℕ} (hx hy hz : ℝ)
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (v w : ActiveFace Nx Ny Nz → ℝ)
    (idx : GridIndex Nx Ny Nz) : ℝ :=
  let (i, j, k) := idx; (hx * hy * hz / 2) *
    ((κx idx)⁻¹ * (vLeftX v i j k * vLeftX w i j k + vRightX v i j k * vRightX w i j k) +
      (κy idx)⁻¹ * (vLeftY v i j k * vLeftY w i j k + vRightY v i j k * vRightY w i j k) +
      (κz idx)⁻¹ * (vLeftZ v i j k * vLeftZ w i j k + vRightZ v i j k * vRightZ w i j k))

/-- Outward boundary flux `\int_{\partial T_{i,j,k}} \bm{n} \cdot \bm{w}_h \, dA` on `T_{i,j,k}`. -/
def voxelBoundaryFlux {Nx Ny Nz : ℕ} (hx hy hz : ℝ) (w : ActiveFace Nx Ny Nz → ℝ)
    (idx : GridIndex Nx Ny Nz) : ℝ :=
  let (i, j, k) := idx
  hy * hz * (vRightX w i j k - vLeftX w i j k) + hx * hz * (vRightY w i j k - vLeftY w i j k) +
    hx * hy * (vRightZ w i j k - vLeftZ w i j k)

private lemma sum_fin_dirichlet {N : ℕ} (a b : Fin N → ℝ) (g : Fin (N - 1) → ℝ)
    (gIn gOut : Fin (min N 1) → ℝ) :
    (∑ k : Fin N, (a k * (if h : 0 < k.1 then g ⟨k.1 - 1, by omega⟩ else gIn ⟨0, by omega⟩) +
        b k * (if h : k.1 + 1 < N then g ⟨k.1, by omega⟩ else gOut ⟨0, by omega⟩))) =
      (∑ m : Fin (N - 1), (a ⟨m.1 + 1, by omega⟩ + b ⟨m.1, by omega⟩) * g m) +
        (if hN : 0 < N then a ⟨0, hN⟩ * gIn ⟨0, Nat.lt_min.mpr ⟨hN, zero_lt_one⟩⟩ else 0) +
        (if hN : 0 < N then b ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ *
          gOut ⟨0, Nat.lt_min.mpr ⟨hN, zero_lt_one⟩⟩ else 0) := by
  rcases N with _ | n; · simp
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
    dite_eq_right_of_eq_false (eq_false (by simp)),
    dite_eq_right_of_eq_false (eq_false (by simp [Fin.val_last]))]
  simp only [Nat.zero_lt_succ, ↓reduceDIte]
  have hInt : (∑ m : Fin n, a m.succ * (if h : 0 < m.succ.1 then g ⟨m.succ.1 - 1, by omega⟩
        else gIn ⟨0, by omega⟩)) + (∑ m : Fin n, b m.castSucc * (if h : m.castSucc.1 + 1 < n + 1
        then g ⟨m.castSucc.1, by omega⟩ else gOut ⟨0, by omega⟩)) =
      ∑ m : Fin (n + 1 - 1), (a ⟨m.1 + 1, by omega⟩ + b ⟨m.1, by omega⟩) * g m := by
    change _ = ∑ m : Fin n, (a ⟨m.1 + 1, by omega⟩ + b ⟨m.1, by omega⟩) * g m
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dite_eq_left_of_eq_true (eq_true (by simp [Fin.val_succ])),
      dite_eq_left_of_eq_true (eq_true (by simp [Fin.val_castSucc]))]
    change a ⟨m.1 + 1, by omega⟩ * g m + b ⟨m.1, by omega⟩ * g m = _; ring
  have h0 : a 0 * gIn ⟨0, by omega⟩ =
    a ⟨0, Nat.zero_lt_succ n⟩ * gIn ⟨0, Nat.lt_min.mpr ⟨Nat.zero_lt_succ n, zero_lt_one⟩⟩ := rfl
  have hn : b (Fin.last n) * gOut ⟨0, by omega⟩ = b ⟨n + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ n)
    zero_lt_one⟩ * gOut ⟨0, Nat.lt_min.mpr ⟨Nat.zero_lt_succ n, zero_lt_one⟩⟩ := rfl
  rw [h0, hn]; linarith

private lemma sum_fin_neumann {N : ℕ} (a b : Fin N → ℝ) (g : Fin (N - 1) → ℝ) :
    (∑ i : Fin N, (a i * (if h : 0 < i.1 then g ⟨i.1 - 1, by omega⟩ else 0) +
        b i * (if h : i.1 + 1 < N then g ⟨i.1, by omega⟩ else 0))) =
      ∑ m : Fin (N - 1), (a ⟨m.1 + 1, by omega⟩ + b ⟨m.1, by omega⟩) * g m := by
  simpa using sum_fin_dirichlet a b g (fun _ ↦ 0) (fun _ ↦ 0)

private lemma sum_swap3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)

private lemma sum_grid_voxelFlux_linear {Nx Ny Nz : ℕ}
    (ax bx ay by_ az bz : GridIndex Nx Ny Nz → ℝ) (φ : ActiveFace Nx Ny Nz → ℝ) :
    (∑ idx : GridIndex Nx Ny Nz,
      ((ax idx * vLeftX φ idx.1 idx.2.1 idx.2.2 + bx idx * vRightX φ idx.1 idx.2.1 idx.2.2) +
        (ay idx * vLeftY φ idx.1 idx.2.1 idx.2.2 + by_ idx * vRightY φ idx.1 idx.2.1 idx.2.2) +
        (az idx * vLeftZ φ idx.1 idx.2.1 idx.2.2 + bz idx * vRightZ φ idx.1 idx.2.1 idx.2.2))) =
    ∑ F : ActiveFace Nx Ny Nz, (match F with
      | .internalX m j k => ax (⟨m.1 + 1, by omega⟩, j, k) + bx (⟨m.1, by omega⟩, j, k)
      | .internalY i m k => ay (i, ⟨m.1 + 1, by omega⟩, k) + by_ (i, ⟨m.1, by omega⟩, k)
      | .internalZ i j m => az (i, j, ⟨m.1 + 1, by omega⟩) + bz (i, j, ⟨m.1, by omega⟩)
      | .inlet i j h => az (i, j, ⟨0, by have := h.isLt; omega⟩)
      | .outlet i j h => bz (i, j, ⟨Nz - 1, by have := h.isLt; omega⟩)) * φ F := by
  simp only [Fintype.sum_prod_type]; rw [sum_activeFace]; dsimp only
  have hX : (∑ i, ∑ j, ∑ k, (ax (i, j, k) * vLeftX φ i j k + bx (i, j, k) * vRightX φ i j k)) =
      ∑ m, ∑ j, ∑ k, (ax (⟨m.1 + 1, by omega⟩, j, k) + bx (⟨m.1, by omega⟩, j, k)) *
        φ (.internalX m j k) := by
    rw [sum_swap3, sum_swap3 (fun m j k ↦ _ * φ (.internalX m j k))]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      sum_fin_neumann (fun i ↦ ax (i, j, k)) (fun i ↦ bx (i, j, k)) (fun m ↦ φ (.internalX m j k))
  have hY : (∑ i, ∑ j, ∑ k, (ay (i, j, k) * vLeftY φ i j k + by_ (i, j, k) * vRightY φ i j k)) =
      ∑ i, ∑ m, ∑ k, (ay (i, ⟨m.1 + 1, by omega⟩, k) + by_ (i, ⟨m.1, by omega⟩, k)) *
        φ (.internalY i m k) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans <|
      (Finset.sum_congr rfl fun k _ ↦ sum_fin_neumann (fun j ↦ ay (i, j, k))
        (fun j ↦ by_ (i, j, k)) (fun m ↦ φ (.internalY i m k))).trans Finset.sum_comm
  simp only [Finset.sum_add_distrib] at hX hY ⊢
  rw [hX, hY, add_assoc (_ + _), add_assoc (_ + _)]; refine congrArg₂ (· + ·) rfl ?_
  simp_rw [← Finset.sum_add_distrib, show ∀ i j,
    (∑ k, (az (i, j, k) * vLeftZ φ i j k + bz (i, j, k) * vRightZ φ i j k)) = _ from fun i j ↦
    sum_fin_dirichlet (fun k ↦ az (i, j, k)) (fun k ↦ bz (i, j, k))
      (fun m ↦ φ (.internalZ i j m)) (fun h ↦ φ (.inlet i j h)) (fun h ↦ φ (.outlet i j h)),
    Finset.sum_add_distrib]
  by_cases hNz : 0 < Nz <;> simp [hNz, add_assoc]

/-- Global trapezoidal mass quadrature identity over active faces. -/
theorem sum_voxelTrapezoidalMass_eq_activeFace {Nx Ny Nz : ℕ} (hx hy hz : ℝ)
    {κx κy κz : GridIndex Nx Ny Nz → ℝ} (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx)
    (hκz : ∀ idx, 0 < κz idx) (v w : ActiveFace Nx Ny Nz → ℝ) :
    (∑ idx : GridIndex Nx Ny Nz, voxelTrapezoidalMass hx hy hz κx κy κz v w idx) =
      hx * hy * hz * ∑ F : ActiveFace Nx Ny Nz, (faceConductivity κx κy κz F)⁻¹ * v F * w F := by
  have hhm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (harmonicMean a b)⁻¹ = (a⁻¹ + b⁻¹) / 2 := by
    rw [harmonicMean_eq_two_div_inv_add_inv ha.ne' hb.ne' (add_pos ha hb).ne']; simp [inv_div]
  let φ : ActiveFace Nx Ny Nz → ℝ := fun F ↦ v F * w F; let c := hx * hy * hz / 2
  refine (Finset.sum_congr rfl fun ⟨i, j, k⟩ _ ↦ ?_).trans
    ((sum_grid_voxelFlux_linear (fun idx ↦ c * (κx idx)⁻¹) (fun idx ↦ c * (κx idx)⁻¹)
      (fun idx ↦ c * (κy idx)⁻¹) (fun idx ↦ c * (κy idx)⁻¹) (fun idx ↦ c * (κz idx)⁻¹)
      (fun idx ↦ c * (κz idx)⁻¹) φ).trans ?_)
  · dsimp [voxelTrapezoidalMass, φ, c, vLeftX, vRightX, vLeftY, vRightY, vLeftZ, vRightZ]
    split_ifs <;> ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun F _ ↦ ?_
    cases F <;> simp only [faceConductivity, harmonicFaceX_apply, harmonicFaceY_apply,
      harmonicFaceZ_apply, hhm (hκx _) (hκx _), hhm (hκy _) (hκy _), hhm (hκz _) (hκz _),
      mul_inv, φ, c] <;> ring

/-- Global discrete divergence summation-by-parts identity over active faces. -/
theorem sum_mul_voxelBoundaryFlux_eq_activeFace {Nx Ny Nz : ℕ} {hx hy hz : ℝ}
    (hhx : hx ≠ 0) (hhy : hy ≠ 0) (hhz : hz ≠ 0)
    (p : GridIndex Nx Ny Nz → ℝ) (w : ActiveFace Nx Ny Nz → ℝ) :
    (∑ idx : GridIndex Nx Ny Nz, p idx * voxelBoundaryFlux hx hy hz w idx) =
      hx * hy * hz * ∑ F : ActiveFace Nx Ny Nz, -facePressureDiff hx hy hz p F * w F := by
  refine (Finset.sum_congr rfl fun ⟨i, j, k⟩ _ ↦ by dsimp [voxelBoundaryFlux]; ring).trans
    ((sum_grid_voxelFlux_linear (fun idx ↦ -hy * hz * p idx) (fun idx ↦ hy * hz * p idx)
      (fun idx ↦ -hx * hz * p idx) (fun idx ↦ hx * hz * p idx) (fun idx ↦ -hx * hy * p idx)
      (fun idx ↦ hx * hy * p idx) w).trans ?_)
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun F _ ↦ ?_
  cases F <;> simp only [facePressureDiff] <;> field_simp <;> ring

/-- Equivalence of the trapezoidal mixed equation and local flux elimination. -/
theorem trapezoidal_variational_iff_reconstructedFaceFlux {Nx Ny Nz : ℕ} {hx hy hz : ℝ}
    (hhx : hx ≠ 0) (hhy : hy ≠ 0) (hhz : hz ≠ 0) {κx κy κz : GridIndex Nx Ny Nz → ℝ}
    (hκx : ∀ idx, 0 < κx idx) (hκy : ∀ idx, 0 < κy idx) (hκz : ∀ idx, 0 < κz idx)
    (pIn pOut : ℝ) (p : GridIndex Nx Ny Nz → ℝ) (v : ActiveFace Nx Ny Nz → ℝ) :
    (∀ w : ActiveFace Nx Ny Nz → ℝ,
      hx * hy * hz * (∑ F, (faceConductivity κx κy κz F)⁻¹ * v F * w F) -
        hx * hy * hz * (∑ F, -facePressureDiff hx hy hz p F * w F) =
        -hx * hy * ∑ F, faceBoundaryTerm pIn pOut F * w F) ↔
      v = reconstructedFaceFlux κx κy κz hx hy hz pIn pOut p := by
  have hsingle (f : ActiveFace Nx Ny Nz → ℝ) (F : ActiveFace Nx Ny Nz) :
      (∑ F', f F' * (Pi.single F (1 : ℝ) : ActiveFace Nx Ny Nz → ℝ) F') = f F :=
    (Finset.sum_eq_single F (fun F' _ hne ↦ by simp [Pi.single_eq_of_ne hne])
      (fun h ↦ (h (Finset.mem_univ F)).elim)).trans (by simp)
  refine ⟨fun hvar ↦ funext fun F ↦ ?_, ?_⟩
  · have hF := hvar (Pi.single F 1); rw [hsingle, hsingle, hsingle] at hF
    have hκF := (faceConductivity_pos hκx hκy hκz F).ne'
    have hz_eq := (mul_eq_zero.mp (show (hx * hy) * (hz * ((faceConductivity κx κy κz F)⁻¹ * v F +
      facePressureDiff hx hy hz p F) + faceBoundaryTerm pIn pOut F) = 0 by linarith)).resolve_left
      (mul_ne_zero hhx hhy)
    rw [reconstructedFaceFlux_apply]; field_simp at hz_eq ⊢; linarith
  · rintro rfl w; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    have := (faceConductivity_pos hκx hκy hκz F).ne'
    rw [reconstructedFaceFlux_apply]; field_simp; ring

/-- Reduction of `∑_F \kappa_F p_F^\delta q_F^\delta` to `tpfaBilinear` under mesh scaling. -/
theorem sum_faceConductivity_mul_facePressureDiff_eq_tpfaBilinear {Nx Ny Nz : ℕ}
    {hx hy hz : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0) (hhz : hz ≠ 0)
    (κx κy κz p q : GridIndex Nx Ny Nz → ℝ) :
    (∑ F : ActiveFace Nx Ny Nz, faceConductivity κx κy κz F *
        facePressureDiff hx hy hz p F * facePressureDiff hx hy hz q F) =
      tpfaBilinear (scaledConductivity κx hx) (scaledConductivity κy hy)
        (scaledConductivity κz hz) p q := by
  have hsc {h : ℝ} (hh : h ≠ 0) (a b x y : ℝ) :
      harmonicMean a b * (x / h) * (y / h) = harmonicMean (a / h ^ 2) (b / h ^ 2) * x * y := by
    have hm := harmonicMean_mul_left (inv_ne_zero (pow_ne_zero 2 hh)) a b
    simp only [← div_eq_inv_mul] at hm; rw [hm]; ring
  have hbd (k x y : ℝ) : (2 * k) * (x / hz) * (y / hz) = 2 * (k / hz ^ 2) * x * y := by ring
  rw [sum_activeFace, tpfaBilinear_def, tpfaBilinearStar_def, tpfaBilinearIn_def,
    tpfaBilinearOut_def]
  simp only [faceConductivity, facePressureDiff, harmonicFaceX_apply, harmonicFaceY_apply,
    harmonicFaceZ_apply, scaledConductivity_apply, hsc hhx, hsc hhy, hsc hhz, hbd, neg_div, mul_neg,
    neg_mul, neg_neg]

/-- Reduction of the boundary-flux elimination source term to `dotProduct (tpfaRhs ...) q`. -/
theorem sum_neg_faceBoundaryTerm_eq_dotProduct_tpfaRhs {Nx Ny Nz : ℕ}
    (hx hy hz pIn pOut : ℝ) (κx κy κz q : GridIndex Nx Ny Nz → ℝ) :
    (∑ F : ActiveFace Nx Ny Nz, -(faceConductivity κx κy κz F * (faceBoundaryTerm pIn pOut F / hz) *
        facePressureDiff hx hy hz q F)) =
      dotProduct (tpfaRhs (scaledConductivity κz hz) pIn pOut) q := by
  have hbd (k x y : ℝ) : (2 * k) * (x / hz) * (y / hz) = 2 * (k / hz ^ 2) * x * y := by ring
  rw [sum_activeFace, dotProduct_tpfaRhs]
  simp only [faceBoundaryTerm, faceConductivity, facePressureDiff, scaledConductivity_apply,
    zero_div, mul_zero, zero_mul, neg_zero, Finset.sum_const_zero, add_zero, zero_add, neg_div,
    mul_neg, neg_mul, neg_neg, hbd]

/-- Equivalence between `∀ q, ∑_F v_F q_F^\delta = 0` and `tpfaMatrix *ᵥ p = tpfaRhs`. -/
theorem forall_sum_reconstructedFaceFlux_eq_zero_iff_tpfaMatrix_mulVec {Nx Ny Nz : ℕ}
    {hx hy hz : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0) (hhz : hz ≠ 0)
    (κx κy κz : GridIndex Nx Ny Nz → ℝ) (pIn pOut : ℝ) (p : GridIndex Nx Ny Nz → ℝ) :
    (∀ q : GridIndex Nx Ny Nz → ℝ, (∑ F : ActiveFace Nx Ny Nz,
      reconstructedFaceFlux κx κy κz hx hy hz pIn pOut p F * facePressureDiff hx hy hz q F) = 0) ↔
      tpfaMatrix (scaledConductivity κx hx) (scaledConductivity κy hy)
        (scaledConductivity κz hz) *ᵥ p = tpfaRhs (scaledConductivity κz hz) pIn pOut := by
  have hident (q : GridIndex Nx Ny Nz → ℝ) :
      (∑ F : ActiveFace Nx Ny Nz,
        reconstructedFaceFlux κx κy κz hx hy hz pIn pOut p F * facePressureDiff hx hy hz q F) =
      -tpfaBilinear (scaledConductivity κx hx) (scaledConductivity κy hy)
          (scaledConductivity κz hz) p q +
        dotProduct (tpfaRhs (scaledConductivity κz hz) pIn pOut) q := by
    simp_rw [show ∀ F, reconstructedFaceFlux κx κy κz hx hy hz pIn pOut p F *
        facePressureDiff hx hy hz q F = -(faceConductivity κx κy κz F *
          facePressureDiff hx hy hz p F * facePressureDiff hx hy hz q F) +
        -(faceConductivity κx κy κz F * (faceBoundaryTerm pIn pOut F / hz) *
          facePressureDiff hx hy hz q F) from fun F ↦ by rw [reconstructedFaceFlux_apply]; ring]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
      sum_faceConductivity_mul_facePressureDiff_eq_tpfaBilinear hhx hhy hhz,
      sum_neg_faceBoundaryTerm_eq_dotProduct_tpfaRhs]
  refine ⟨fun hzero ↦ funext fun idx ↦ ?_, fun hmat q ↦ ?_⟩
  · have hidx := hzero (Pi.single idx 1)
    rw [hident, dotProduct_single, mul_one] at hidx; rw [tpfaMatrix_mulVec_apply]; linarith
  · rw [hident, tpfaBilinear_comm, ← dotProduct_tpfaMatrix_mulVec, hmat, dotProduct_comm]; ring

/-! ### 4. Discrete Boundary Flux Conservation and Exact Homogeneous RVE Conductivity -/

/-- Discrete boundary flux conservation for solutions of `tpfaMatrix *ᵥ p = tpfaRhs`. -/
theorem sum_outletFaceFlux_eq_sum_inletFaceFlux {Nx Ny Nz : ℕ} [NeZero Nz]
    {hz : ℝ} (hhz : hz ≠ 0) (hx hy pIn pOut : ℝ) (κx κy κz p : GridIndex Nx Ny Nz → ℝ)
    (hp : tpfaMatrix (scaledConductivity κx hx) (scaledConductivity κy hy)
        (scaledConductivity κz hz) *ᵥ p = tpfaRhs (scaledConductivity κz hz) pIn pOut) :
    (∑ i : Fin Nx, ∑ j : Fin Ny, outletFaceFlux κz hz pOut p i j) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, inletFaceFlux κz hz pIn p i j := by
  let q1 : GridIndex Nx Ny Nz → ℝ := fun _ ↦ 1
  have htest : dotProduct q1 (tpfaMatrix (scaledConductivity κx hx) (scaledConductivity κy hy)
      (scaledConductivity κz hz) *ᵥ p) =
      dotProduct (tpfaRhs (scaledConductivity κz hz) pIn pOut) q1 := by rw [hp, dotProduct_comm]
  have hstar : tpfaBilinearStar (scaledConductivity κx hx) (scaledConductivity κy hy)
      (scaledConductivity κz hz) p q1 = 0 := by simp [tpfaBilinearStar_def, q1]
  rw [dotProduct_tpfaMatrix_mulVec, tpfaBilinear_comm, tpfaBilinear_def, hstar, zero_add] at htest
  have hrel : (∑ i : Fin Nx, ∑ j : Fin Ny,
      (outletFaceFlux κz hz pOut p i j - inletFaceFlux κz hz pIn p i j)) =
      hz * ((tpfaBilinearIn (scaledConductivity κz hz) p q1 +
        tpfaBilinearOut (scaledConductivity κz hz) p q1) -
        dotProduct (tpfaRhs (scaledConductivity κz hz) pIn pOut) q1) := by
    rw [tpfaBilinearIn_of_neZero, tpfaBilinearOut_of_neZero, dotProduct_tpfaRhs]
    simp only [NeZero.pos Nz, ↓reduceDIte, q1, mul_one, scaledConductivity_apply,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [outletFaceFlux_def, inletFaceFlux_def]; field_simp; ring
  rw [htest, sub_self, mul_zero] at hrel; simp_rw [Finset.sum_sub_distrib] at hrel; linarith

/-- Cell-centered linear pressure profile `p_{i,j,k} = pIn - ((k + 1/2) / Nz) (pIn - pOut)`. -/
noncomputable def homogeneousCellPressure {Nx Ny Nz : ℕ} (pIn pOut : ℝ)
    (idx : GridIndex Nx Ny Nz) : ℝ := pIn - ((idx.2.2.1 : ℝ) + 1 / 2) / (Nz : ℝ) * (pIn - pOut)
@[simp, grind =] theorem homogeneousCellPressure_apply {Nx Ny Nz : ℕ} (pIn pOut : ℝ)
    (idx : GridIndex Nx Ny Nz) : homogeneousCellPressure pIn pOut idx =
      pIn - ((idx.2.2.1 : ℝ) + 1 / 2) / (Nz : ℝ) * (pIn - pOut) := by rfl

/-- On a homogeneous RVE, `homogeneousCellPressure` solves `tpfaMatrix *ᵥ p = tpfaRhs`. -/
theorem tpfaMatrix_mulVec_homogeneousCellPressure {Nx Ny Nz : ℕ} [NeZero Nz]
    {κ0z hx hy hz : ℝ} (hκ0z : κ0z ≠ 0) (hhx : hx ≠ 0) (hhy : hy ≠ 0) (hhz : hz ≠ 0)
    (κ0x κ0y pIn pOut : ℝ) :
    tpfaMatrix (scaledConductivity (fun _ : GridIndex Nx Ny Nz ↦ κ0x) hx)
        (scaledConductivity (fun _ : GridIndex Nx Ny Nz ↦ κ0y) hy)
        (scaledConductivity (fun _ : GridIndex Nx Ny Nz ↦ κ0z) hz) *ᵥ
      homogeneousCellPressure pIn pOut =
      tpfaRhs (scaledConductivity (fun _ : GridIndex Nx Ny Nz ↦ κ0z) hz) pIn pOut := by
  have hNz_pos : 0 < Nz := NeZero.pos Nz
  have hNzR : (Nz : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNz_pos.ne'
  have hcast : ((Nz - 1 : ℕ) : ℝ) = (Nz : ℝ) - 1 := by simp [Nat.cast_sub hNz_pos]
  let v := reconstructedFaceFlux (fun _ : GridIndex Nx Ny Nz ↦ κ0x) (fun _ ↦ κ0y) (fun _ ↦ κ0z)
    hx hy hz pIn pOut (homogeneousCellPressure pIn pOut)
  have hvF (F : ActiveFace Nx Ny Nz) : v F = match F with
      | .internalX .. | .internalY .. => 0 | _ => κ0z * (pIn - pOut) / ((Nz : ℝ) * hz) := by
    cases F <;> simp only [v, reconstructedFaceFlux_apply, faceConductivity, harmonicFaceZ_apply,
      harmonicMean_self hκ0z, facePressureDiff, faceBoundaryTerm, homogeneousCellPressure_apply,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, hcast] <;> (field_simp; ring)
  have hvox0 (idx : GridIndex Nx Ny Nz) : voxelBoundaryFlux hx hy hz v idx = 0 := by
    rcases idx with ⟨i, j, k⟩
    dsimp [voxelBoundaryFlux, vLeftX, vRightX, vLeftY, vRightY, vLeftZ, vRightZ]
    split_ifs <;> simp [hvF]
  refine (forall_sum_reconstructedFaceFlux_eq_zero_iff_tpfaMatrix_mulVec hhx hhy hhz _ _ _ pIn pOut
    (homogeneousCellPressure pIn pOut)).mp fun q ↦ ?_
  have hbp := sum_mul_voxelBoundaryFlux_eq_activeFace hhx hhy hhz q v
  simp only [hvox0, mul_zero, Finset.sum_const_zero] at hbp
  have hsum0 := (mul_eq_zero.mp hbp.symm).resolve_left (mul_ne_zero (mul_ne_zero hhx hhy) hhz)
  rw [show (∑ F, v F * facePressureDiff hx hy hz q F) =
    -∑ F, -facePressureDiff hx hy hz q F * v F from by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum0, neg_zero]

/-- Unique characterization of the TPFA solution on a homogeneous orthotropic RVE. -/
theorem tpfaMatrix_mulVec_eq_tpfaRhs_iff_homogeneousCellPressure {Nx Ny Nz : ℕ}
    [NeZero Nx] [NeZero Ny] [NeZero Nz] {Lx Ly Lz κ0x κ0y κ0z : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hLz : 0 < Lz) (hκ0x : 0 < κ0x) (hκ0y : 0 < κ0y) (hκ0z : 0 < κ0z) (pIn pOut : ℝ)
    (p : GridIndex Nx Ny Nz → ℝ) :
    tpfaMatrix (scaledConductivity (fun _ ↦ κ0x) (meshStep Lx Nx))
        (scaledConductivity (fun _ ↦ κ0y) (meshStep Ly Ny))
        (scaledConductivity (fun _ ↦ κ0z) (meshStep Lz Nz)) *ᵥ p =
      tpfaRhs (scaledConductivity (fun _ ↦ κ0z) (meshStep Lz Nz)) pIn pOut ↔
      p = homogeneousCellPressure pIn pOut := by
  have hsol := tpfaMatrix_mulVec_homogeneousCellPressure (Nx := Nx) (Ny := Ny) (Nz := Nz)
    hκ0z.ne' (meshStep_pos (N := Nx) hLx).ne' (meshStep_pos (N := Ny) hLy).ne'
    (meshStep_pos (N := Nz) hLz).ne' κ0x κ0y pIn pOut
  refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ hsol⟩
  have hpd := posDef_tpfaMatrix (Nx := Nx) (Ny := Ny) (Nz := Nz)
    (fun idx ↦ scaledConductivity_pos (κ := fun _ ↦ κ0x) (idx := idx) hκ0x
      (meshStep_pos (N := Nx) hLx).ne')
    (fun idx ↦ scaledConductivity_pos (κ := fun _ ↦ κ0y) (idx := idx) hκ0y
      (meshStep_pos (N := Ny) hLy).ne')
    (fun idx ↦ scaledConductivity_pos (κ := fun _ ↦ κ0z) (idx := idx) hκ0z
      (meshStep_pos (N := Nz) hLz).ne')
  by_contra hne; have hpos := (posDef_iff_dotProduct_mulVec.mp hpd).2 (sub_ne_zero.mpr hne)
  rw [mulVec_sub, hp, hsol, sub_self, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

/-- Exact discrete effective thermal conductivity on a homogeneous orthotropic RVE. -/
theorem discreteEffectiveConductivityZ_homogeneousCellPressure {Nx Ny Nz : ℕ}
    [NeZero Nx] [NeZero Ny] [NeZero Nz] {Lz κ0z pIn pOut : ℝ} (hLz : 0 < Lz) (hp : pIn ≠ pOut) :
    discreteEffectiveConductivityZ Lz pIn pOut
      (outletFaceFlux (fun _ : GridIndex Nx Ny Nz ↦ κ0z) (meshStep Lz Nz) pOut
        (homogeneousCellPressure pIn pOut)) = κ0z := by
  have hNz_pos : 0 < Nz := NeZero.pos Nz
  have := Nat.cast_ne_zero (R := ℝ).mpr (NeZero.pos Nx).ne'
  have := Nat.cast_ne_zero (R := ℝ).mpr (NeZero.pos Ny).ne'
  have := Nat.cast_ne_zero (R := ℝ).mpr hNz_pos.ne'
  have := hLz.ne'; have := sub_ne_zero.mpr hp
  have hcast : ((Nz - 1 : ℕ) : ℝ) = (Nz : ℝ) - 1 := by simp [Nat.cast_sub hNz_pos]
  rw [discreteEffectiveConductivityZ_def]
  simp_rw [show ∀ i : Fin Nx, ∀ j : Fin Ny,
    outletFaceFlux (fun _ : GridIndex Nx Ny Nz ↦ κ0z) (meshStep Lz Nz) pOut
      (homogeneousCellPressure pIn pOut) i j = κ0z * (pIn - pOut) / Lz from fun _ _ ↦ by
    rw [outletFaceFlux_def, homogeneousCellPressure_apply, meshStep_apply, hcast]; field_simp; ring]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

end Papers.arxiv_2404_02433
