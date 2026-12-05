module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikishan, Sneh Lata, Dinesh Singh, "A
   several variables Kowalski-S\lodkowski theorem for topological spaces", arXiv:2410.04131,
   https://arxiv.org/abs/2410.04131. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.Maouche
public import PaperLib.Analysis.Complex.DiskAlgebra
public import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit
public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ContinuousMap.Compact

/-!
# A Multiplicative GKZ Theorem for Hardy Spaces (`arXiv:2410.04131`, Section 4)

This module formalizes Section 4 (*"A Multiplicative GKZ Theorem for Hardy spaces"*,
`KS-several-variables-3.tex`, lines 475–503) of Jaikishan, Sneh Lata, and Dinesh Singh,
*"A several variables Kowalski-Słodkowski theorem for topological spaces"* (`arXiv:2410.04131`):

1. **Maouche's theorem (`maouche_thm`, Theorem 4.1 / `\label{Mao}`)**: every multiplicative
   spectrum-preserving map on a unital complex Banach algebra agrees on the identity component
   `connectedComponent (1 : Aˣ)` with a unique unital algebra character.
2. **Connectedness of the unit group `(Complex.DiskAlgebra)ˣ`**
   (`isConnected_units_diskAlgebra`, `mem_connectedComponent_one_diskAlgebra`): every invertible
   element of the disc algebra $A(\mathbb{D})$ lies in the connected component of $1$ via the
   radial-contraction homotopy $t \mapsto (z \mapsto u(tz))$ and the exponential path in
   $\mathbb{C}^\times$.
3. **Disc algebra embedding and radial dilation convergence in $H^p(\mathbb{D})$
   ($0 < p < \infty$)** (`diskAlgebraToPolydiscHardy`, `tendsto_radDil_polydiscHardy_one`,
   `polydiscHardyRadDilToDiskAlgebra`): continuous embedding of $A(\mathbb{D})$ into
   `PolydiscHardy p 1`, convergence $f_r \to f$ in `PolydiscHardy p 1` as $r \to 1^-$ for all
   $0 < p < \infty$ via `Complex.DiskHardySpace.tendsto_integral_radialLimit_sub_rpow`, and
   invertibility in $A(\mathbb{D})$ of radial dilations of nowhere-vanishing Hardy functions.
4. **Multiplicative GKZ theorem for Hardy spaces (`multiplicative_gkz_hardy`, Theorem 4.2, and
   `multiplicative_gkz_diskHardySpace`)**: a continuous map $F : H^p(\mathbb{D}) \to \mathbb{C}$
   ($0 < p < \infty$) with $F(f) \in f(\mathbb{D})$ and $F(fg) = F(f) F(g)$ whenever
   $f, g, fg \in H^p(\mathbb{D})$ agrees with point evaluation at some $w \in \mathbb{D}$ on all
   nowhere-vanishing $f \in H^p(\mathbb{D})$.

All proofs use only standard Lean axioms.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped unitInterval

namespace Papers.arxiv_2410_04131

/-! ### 1. Maouche's Theorem (Theorem 4.1 / `\label{Mao}`) -/

/-- **Maouche's theorem** (Theorem 4.1): let `A` be a unital complex Banach algebra
and `φ : A → ℂ` satisfy `φ x ∈ spectrum ℂ x` and `φ (x * y) = φ x * φ y` for all `x, y : A`. Then
there exists a unique unital algebra character `ψ : A →ₐ[ℂ] ℂ` such that `φ u = ψ u` for every `u`
in the connected component of `1` in `Aˣ`. -/
theorem maouche_thm {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (φ : A → ℂ)
    (hspec : ∀ x : A, φ x ∈ spectrum ℂ x)
    (hmul : ∀ x y : A, φ (x * y) = φ x * φ y) :
    ∃! ψ : A →ₐ[ℂ] ℂ, ∀ u ∈ connectedComponent (1 : Aˣ), φ u = ψ u := by
  have hφ : NormedAlgebra.IsMultiplicativeSpectral φ :=
    (NormedAlgebra.isMultiplicativeSpectral_iff φ).mpr ⟨hspec, hmul⟩
  obtain ⟨ψ, hψ, huniq⟩ := NormedAlgebra.maouche_theorem hφ
  refine ⟨ψ, fun u hu ↦ (hψ u hu).symm, fun ψ' hψ' ↦ huniq ψ' fun u hu ↦ (hψ' u hu).symm⟩

/-! ### 2. Connectedness of the Unit Group `(Complex.DiskAlgebra)ˣ` -/

private lemma ofReal_mul_mem_closedBall_of_mem_Icc {t : ℝ} (ht : t ∈ I)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (t : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff] at hz ⊢
  calc ‖(t : ℂ) * z‖ = ‖(t : ℂ)‖ * ‖z‖ := norm_mul _ _
    _ = |t| * ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = t * ‖z‖ := by rw [abs_of_nonneg ht.1]
    _ ≤ 1 * 1 := mul_le_mul ht.2 hz (norm_nonneg z) zero_le_one
    _ = 1 := one_mul 1

private lemma ofReal_mul_mem_ball_of_mem_Icc {t : ℝ} (ht : t ∈ I)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  calc ‖(t : ℂ) * z‖ = ‖(t : ℂ)‖ * ‖z‖ := norm_mul _ _
    _ = |t| * ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = t * ‖z‖ := by rw [abs_of_nonneg ht.1]
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
    _ = ‖z‖ := one_mul _
    _ < 1 := hz

/-- Radial contraction of a disc algebra element along `t ∈ [0, 1]`. -/
private noncomputable def diskAlgebraScale (f : Complex.DiskAlgebra) (t : I) :
    Complex.DiskAlgebra :=
  ⟨{ toFun := fun z : closedBall (0 : ℂ) 1 ↦
      f.1 ⟨(t.1 : ℂ) * z.1, ofReal_mul_mem_closedBall_of_mem_Icc t.2 z.2⟩
     continuous_toFun := by
      refine f.1.continuous.comp (Continuous.subtype_mk ?_ _)
      exact continuous_const.mul continuous_subtype_val }, by
    rw [Complex.mem_diskAlgebra_iff]
    have hdiff_f : DifferentiableOn ℂ (Complex.diskZeroExtend f.1) (ball (0 : ℂ) 1) :=
      Complex.mem_diskAlgebra_iff.mp f.2
    have hmul_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (t.1 : ℂ) * z) (ball (0 : ℂ) 1) :=
      (differentiable_const _ |>.mul differentiable_id).differentiableOn
    have hcomp : DifferentiableOn ℂ
        (fun z : ℂ ↦ Complex.diskZeroExtend f.1 ((t.1 : ℂ) * z)) (ball (0 : ℂ) 1) :=
      hdiff_f.comp hmul_diff (fun z hz ↦ ofReal_mul_mem_ball_of_mem_Icc t.2 hz)
    refine hcomp.congr fun z hz ↦ ?_
    have hzb : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have htzb : (t.1 : ℂ) * z ∈ closedBall (0 : ℂ) 1 :=
      ofReal_mul_mem_closedBall_of_mem_Icc t.2 hzb
    rw [Complex.diskZeroExtend_of_mem _ hzb, Complex.diskZeroExtend_of_mem _ htzb]
    rfl⟩

private lemma continuous_diskAlgebraScale (f : Complex.DiskAlgebra) :
    Continuous (diskAlgebraScale f) := by
  refine Continuous.subtype_mk ?_ _
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hmap : Continuous (fun p : I × closedBall (0 : ℂ) 1 ↦
      (⟨((p.1.1 : ℂ) * p.2.1),
        ofReal_mul_mem_closedBall_of_mem_Icc p.1.2 p.2.2⟩ : closedBall (0 : ℂ) 1)) := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)
  exact f.1.continuous.comp hmap

private lemma diskAlgebraScale_mul (f g : Complex.DiskAlgebra) (t : I) :
    diskAlgebraScale (f * g) t = diskAlgebraScale f t * diskAlgebraScale g t := by
  apply Subtype.ext
  ext z
  rfl

private lemma diskAlgebraScale_one (t : I) :
    diskAlgebraScale (1 : Complex.DiskAlgebra) t = 1 := by
  apply Subtype.ext
  ext z
  rfl

private noncomputable def diskAlgebraScaleUnit (u : Complex.DiskAlgebraˣ) (t : I) :
    Complex.DiskAlgebraˣ where
  val := diskAlgebraScale (u : Complex.DiskAlgebra) t
  inv := diskAlgebraScale ((u⁻¹ : Complex.DiskAlgebraˣ) : Complex.DiskAlgebra) t
  val_inv := by
    rw [← diskAlgebraScale_mul, Units.mul_inv, diskAlgebraScale_one]
  inv_val := by
    rw [← diskAlgebraScale_mul, Units.inv_mul, diskAlgebraScale_one]

private lemma continuous_diskAlgebraScaleUnit (u : Complex.DiskAlgebraˣ) :
    Continuous (diskAlgebraScaleUnit u) := by
  rw [Units.isInducing_embedProduct.continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · exact continuous_diskAlgebraScale (u : Complex.DiskAlgebra)
  · exact MulOpposite.continuous_op.comp
      (continuous_diskAlgebraScale ((u⁻¹ : Complex.DiskAlgebraˣ) : Complex.DiskAlgebra))

private lemma diskAlgebraScaleUnit_zero (u : Complex.DiskAlgebraˣ) :
    diskAlgebraScaleUnit u 0 =
      Units.map (algebraMap ℂ Complex.DiskAlgebra).toMonoidHom
        (Units.mk0 (u.1.1 ⟨0, mem_closedBall_self zero_le_one⟩)
          (Complex.isUnit_diskAlgebra_iff.mp u.isUnit ⟨0, mem_closedBall_self zero_le_one⟩)) := by
  apply Units.ext
  apply Subtype.ext
  ext z
  change (u : Complex.DiskAlgebra).1 ⟨((0 : ℝ) : ℂ) * z.1, _⟩ =
    (u : Complex.DiskAlgebra).1 ⟨0, mem_closedBall_self zero_le_one⟩
  congr 1
  apply Subtype.ext
  simp

private lemma diskAlgebraScaleUnit_one (u : Complex.DiskAlgebraˣ) :
    diskAlgebraScaleUnit u 1 = u := by
  apply Units.ext
  apply Subtype.ext
  ext z
  change (u : Complex.DiskAlgebra).1 ⟨((1 : ℝ) : ℂ) * z.1, _⟩ = (u : Complex.DiskAlgebra).1 z
  congr 1
  apply Subtype.ext
  simp

private noncomputable def expComplexUnitPath (c : ℂ) (t : I) :
    Complex.DiskAlgebraˣ :=
  Units.map (algebraMap ℂ Complex.DiskAlgebra).toMonoidHom
    (Units.mk0 (Complex.exp ((t.1 : ℂ) * Complex.log c)) (Complex.exp_ne_zero _))

private lemma continuous_expComplexUnitPath (c : ℂ) :
    Continuous (expComplexUnitPath c) := by
  rw [Units.isInducing_embedProduct.continuous_iff]
  have halg : Continuous (algebraMap ℂ Complex.DiskAlgebra) := by
    have hEq : (algebraMap ℂ Complex.DiskAlgebra : ℂ → Complex.DiskAlgebra) =
        fun z : ℂ ↦ z • (1 : Complex.DiskAlgebra) := by
      funext z
      exact Algebra.algebraMap_eq_smul_one z
    rw [hEq]
    exact continuous_id.smul continuous_const
  have h1 : Continuous (fun t : I ↦ Complex.exp ((t.1 : ℂ) * Complex.log c)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  have h2 : Continuous (fun t : I ↦ (Complex.exp ((t.1 : ℂ) * Complex.log c))⁻¹) :=
    h1.inv₀ (fun _ ↦ Complex.exp_ne_zero _)
  exact Continuous.prodMk (halg.comp h1) (MulOpposite.continuous_op.comp (halg.comp h2))

/-- The unit group `(Complex.DiskAlgebra)ˣ` is path-connected. -/
theorem isPathConnected_units_diskAlgebra :
    IsPathConnected (Set.univ : Set Complex.DiskAlgebraˣ) := by
  refine ⟨1, trivial, fun u _ ↦ ?_⟩
  let c : ℂ := u.1.1 ⟨0, mem_closedBall_self zero_le_one⟩
  have hc : c ≠ 0 :=
    Complex.isUnit_diskAlgebra_iff.mp u.isUnit ⟨0, mem_closedBall_self zero_le_one⟩
  let u₀ : Complex.DiskAlgebraˣ :=
    Units.map (algebraMap ℂ Complex.DiskAlgebra).toMonoidHom (Units.mk0 c hc)
  have hjoin₁ : Joined (1 : Complex.DiskAlgebraˣ) u₀ := by
    refine ⟨{ toFun := expComplexUnitPath c
              continuous_toFun := continuous_expComplexUnitPath c
              source' := by
                apply Units.ext
                simp [expComplexUnitPath]
              target' := by
                apply Units.ext
                simp [expComplexUnitPath, u₀, Complex.exp_log hc] }⟩
  have hjoin₂ : Joined u₀ u := by
    refine ⟨{ toFun := diskAlgebraScaleUnit u
              continuous_toFun := continuous_diskAlgebraScaleUnit u
              source' := diskAlgebraScaleUnit_zero u
              target' := diskAlgebraScaleUnit_one u }⟩
  obtain ⟨γ⟩ := hjoin₁.trans hjoin₂
  exact ⟨γ, fun _ ↦ trivial⟩

/-- The unit group `(Complex.DiskAlgebra)ˣ` is connected. -/
theorem isConnected_units_diskAlgebra :
    IsConnected (Set.univ : Set Complex.DiskAlgebraˣ) :=
  isPathConnected_units_diskAlgebra.isConnected

/-- Every invertible element of the disc algebra `Complex.DiskAlgebra` lies in the connected
component of `1` in `(Complex.DiskAlgebra)ˣ`. -/
theorem mem_connectedComponent_one_diskAlgebra (u : Complex.DiskAlgebraˣ) :
    u ∈ connectedComponent (1 : Complex.DiskAlgebraˣ) := by
  have hsub : (Set.univ : Set Complex.DiskAlgebraˣ) ⊆
      connectedComponent (1 : Complex.DiskAlgebraˣ) :=
    isConnected_units_diskAlgebra.isPreconnected.subset_connectedComponent (mem_univ 1)
  exact hsub (mem_univ u)

/-! ### 3. Embedding `Complex.DiskAlgebra → PolydiscHardy p 1` and Radial Dilations -/

private lemma mem_ball_of_mem_unitPolydisc_one {z : Fin 1 → ℂ} (hz : z ∈ unitPolydisc 1) :
    z 0 ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  exact (mem_unitPolydisc_iff.mp hz) 0

private lemma satisfiesPolydiscHardyBound_diskAlgebra (p : ℝ) [Fact (0 < p)]
    (f : Complex.DiskAlgebra) :
    SatisfiesPolydiscHardyBound p 1 (fun z : Fin 1 → ℂ ↦ Complex.diskZeroExtend f.1 (z 0)) := by
  have hp : 0 < p := Fact.out
  rw [satisfiesPolydiscHardyBound_iff]
  refine ⟨‖f‖ ^ p, fun r hr ↦ ?_⟩
  rw [polydiscRadialMean_def]
  have hcont : Continuous (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
      ‖Complex.diskZeroExtend f.1 (polydiscRadialPoint r θ 0)‖ ^ p) := by
    have hdiff : DifferentiableOn ℂ (Complex.diskZeroExtend f.1) (ball (0 : ℂ) 1) :=
      Complex.mem_diskAlgebra_iff.mp f.2
    have hcomp : Continuous (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦
        Complex.diskZeroExtend f.1 (polydiscRadialPoint r θ 0)) :=
      hdiff.continuousOn.comp_continuous
        ((continuous_apply 0).comp (continuous_polydiscRadialPoint r))
        (fun θ ↦ mem_ball_of_mem_unitPolydisc_one (polydiscRadialPoint_mem_unitPolydisc hr θ))
    exact hcomp.norm.rpow_const fun _ ↦ Or.inr hp.le
  calc ∫ θ, ‖Complex.diskZeroExtend f.1 (polydiscRadialPoint r θ 0)‖ ^ p
        ∂polydiscTorusMeasure 1
      ≤ ∫ _ : Fin 1 → AddCircle (1 : ℝ), ‖f‖ ^ p ∂polydiscTorusMeasure 1 :=
        integral_mono
          (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _)
          (fun θ ↦ Real.rpow_le_rpow (norm_nonneg _)
            (Complex.norm_diskZeroExtend_le f.1 _) hp.le)
    _ = ‖f‖ ^ p := by simp [MeasureTheory.probReal_univ]

/-- Canonical embedding of the disc algebra `Complex.DiskAlgebra` into `PolydiscHardy p 1` for
any `0 < p < ∞`. -/
noncomputable def diskAlgebraToPolydiscHardy (p : ℝ) [Fact (0 < p)]
    (f : Complex.DiskAlgebra) : PolydiscHardy p 1 :=
  PolydiscHardy.mkOfDifferentiableOn
    (fun z : Fin 1 → ℂ ↦ Complex.diskZeroExtend f.1 (z 0))
    ((Complex.mem_diskAlgebra_iff.mp f.2).comp (differentiable_apply 0).differentiableOn
      fun _ hz ↦ mem_ball_of_mem_unitPolydisc_one hz)
    (satisfiesPolydiscHardyBound_diskAlgebra p f)

@[simp, grind =]
theorem diskAlgebraToPolydiscHardy_apply_of_mem {p : ℝ} [Fact (0 < p)]
    (f : Complex.DiskAlgebra) {z : Fin 1 → ℂ} (hz : z ∈ unitPolydisc 1) :
    diskAlgebraToPolydiscHardy p f z =
      f.1 ⟨z 0, ball_subset_closedBall
        (mem_ball_zero_iff.mpr ((mem_unitPolydisc_iff.mp hz) 0))⟩ := by
  rw [diskAlgebraToPolydiscHardy, PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hz,
    Complex.diskZeroExtend_of_mem _
      (ball_subset_closedBall (mem_ball_zero_iff.mpr ((mem_unitPolydisc_iff.mp hz) 0)))]

@[simp]
theorem diskAlgebraToPolydiscHardy_apply_of_notMem {p : ℝ} [Fact (0 < p)]
    (f : Complex.DiskAlgebra) {z : Fin 1 → ℂ} (hz : z ∉ unitPolydisc 1) :
    diskAlgebraToPolydiscHardy p f z = 0 :=
  PolydiscHardy.eq_zero_of_notMem _ hz

theorem diskAlgebraToPolydiscHardy_def (p : ℝ) [Fact (0 < p)] (f : Complex.DiskAlgebra) :
    (diskAlgebraToPolydiscHardy p f : (Fin 1 → ℂ) → ℂ) =
      Set.indicator (unitPolydisc 1) (fun z ↦ Complex.diskZeroExtend f.1 (z 0)) := by
  funext z
  by_cases hz : z ∈ unitPolydisc 1
  · rw [Set.indicator_of_mem hz, diskAlgebraToPolydiscHardy_apply_of_mem f hz,
      Complex.diskZeroExtend_of_mem _
        (ball_subset_closedBall (mem_ball_of_mem_unitPolydisc_one hz))]
  · rw [Set.indicator_of_notMem hz, diskAlgebraToPolydiscHardy_apply_of_notMem f hz]

theorem diskAlgebraToPolydiscHardy_apply_const_of_mem {p : ℝ} [Fact (0 < p)]
    (f : Complex.DiskAlgebra) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    diskAlgebraToPolydiscHardy p f (fun _ ↦ z) = f.1 ⟨z, ball_subset_closedBall hz⟩ := by
  have hz1 : (fun _ : Fin 1 ↦ z) ∈ unitPolydisc 1 :=
    Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mpr hz
  rw [diskAlgebraToPolydiscHardy_apply_of_mem f hz1]

@[simp]
theorem diskAlgebraToPolydiscHardy_zero (p : ℝ) [Fact (0 < p)] :
    diskAlgebraToPolydiscHardy p 0 = 0 := by
  apply PolydiscHardy.ext
  intro z hz
  rw [diskAlgebraToPolydiscHardy_apply_of_mem _ hz, PolydiscHardy.zero_apply]
  rfl

theorem diskAlgebraToPolydiscHardy_one_apply {p : ℝ} [Fact (0 < p)]
    {z : Fin 1 → ℂ} (hz : z ∈ unitPolydisc 1) :
    diskAlgebraToPolydiscHardy p 1 z = 1 := by
  rw [diskAlgebraToPolydiscHardy_apply_of_mem _ hz]
  rfl

@[simp]
theorem diskAlgebraToPolydiscHardy_add (p : ℝ) [Fact (0 < p)]
    (f g : Complex.DiskAlgebra) :
    diskAlgebraToPolydiscHardy p (f + g) =
      diskAlgebraToPolydiscHardy p f + diskAlgebraToPolydiscHardy p g := by
  apply PolydiscHardy.ext
  intro z hz
  rw [diskAlgebraToPolydiscHardy_apply_of_mem _ hz, PolydiscHardy.add_apply,
    diskAlgebraToPolydiscHardy_apply_of_mem _ hz, diskAlgebraToPolydiscHardy_apply_of_mem _ hz]
  rfl

@[simp]
theorem diskAlgebraToPolydiscHardy_sub (p : ℝ) [Fact (0 < p)]
    (f g : Complex.DiskAlgebra) :
    diskAlgebraToPolydiscHardy p (f - g) =
      diskAlgebraToPolydiscHardy p f - diskAlgebraToPolydiscHardy p g := by
  apply PolydiscHardy.ext
  intro z hz
  rw [diskAlgebraToPolydiscHardy_apply_of_mem _ hz, PolydiscHardy.sub_apply,
    diskAlgebraToPolydiscHardy_apply_of_mem _ hz, diskAlgebraToPolydiscHardy_apply_of_mem _ hz]
  rfl

@[simp]
theorem diskAlgebraToPolydiscHardy_smul (p : ℝ) [Fact (0 < p)]
    (c : ℂ) (f : Complex.DiskAlgebra) :
    diskAlgebraToPolydiscHardy p (c • f) = c • diskAlgebraToPolydiscHardy p f := by
  apply PolydiscHardy.ext
  intro z hz
  rw [diskAlgebraToPolydiscHardy_apply_of_mem _ hz, PolydiscHardy.smul_apply,
    diskAlgebraToPolydiscHardy_apply_of_mem _ hz]
  rfl

theorem diskAlgebraToPolydiscHardy_mul_apply {p : ℝ} [Fact (0 < p)]
    (f g : Complex.DiskAlgebra) {z : Fin 1 → ℂ} (hz : z ∈ unitPolydisc 1) :
    diskAlgebraToPolydiscHardy p (f * g) z =
      diskAlgebraToPolydiscHardy p f z * diskAlgebraToPolydiscHardy p g z := by
  rw [diskAlgebraToPolydiscHardy_apply_of_mem _ hz, diskAlgebraToPolydiscHardy_apply_of_mem _ hz,
    diskAlgebraToPolydiscHardy_apply_of_mem _ hz]
  rfl

theorem norm_diskAlgebraToPolydiscHardy_le (p : ℝ) [Fact (0 < p)]
    (f : Complex.DiskAlgebra) :
    ‖diskAlgebraToPolydiscHardy p f‖ ≤ ‖f‖ := by
  refine PolydiscHardy.norm_le_of_forall_apply_le_one_dim _ (norm_nonneg f) fun z hz ↦ ?_
  rw [diskAlgebraToPolydiscHardy_apply_of_mem f hz]
  exact Complex.norm_diskAlgebra_apply_le f _

theorem continuous_diskAlgebraToPolydiscHardy (p : ℝ) [Fact (0 < p)] :
    Continuous (diskAlgebraToPolydiscHardy p) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, (PolydiscHardy.nhds_hasBasis _).tendsto_right_iff]
  intro ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε, hε, fun g hg ↦ ?_⟩
  change ‖diskAlgebraToPolydiscHardy p f - diskAlgebraToPolydiscHardy p g‖ < ε
  rw [← diskAlgebraToPolydiscHardy_sub]
  calc ‖diskAlgebraToPolydiscHardy p (f - g)‖
      ≤ ‖f - g‖ := norm_diskAlgebraToPolydiscHardy_le p (f - g)
    _ = dist g f := by rw [dist_eq_norm, norm_sub_rev]
    _ < ε := hg

/-- Radial dilation convergence in `PolydiscHardy p 1` for all `0 < p < ∞`:
`radDil r f → f` as `r → 1⁻`. -/
theorem tendsto_radDil_polydiscHardy_one {p : ℝ} [Fact (0 < p)] (f : PolydiscHardy p 1) :
    Tendsto
      (fun r : ℝ ↦ if hr : r ∈ Ico (0 : ℝ) 1 then PolydiscHardy.radDil hr.1 hr.2 f else f)
      (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  have hp : 0 < p := Fact.out
  rw [(PolydiscHardy.nhds_hasBasis f).tendsto_right_iff]
  intro ε hε
  have hlim_int :=
    Complex.DiskHardySpace.tendsto_integral_radialLimit_sub_rpow
      (Complex.DiskHardySpace.ofPolydisc f)
  have hev_int : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      (∫ θ, ‖Complex.DiskHardySpace.ofPolydisc f ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
          Complex.DiskHardySpace.radialLimit (Complex.DiskHardySpace.ofPolydisc f) θ‖ ^ p
        ∂PolydiscHardyCore.unitCircleMeasure) < ε ^ p :=
    hlim_int.eventually (Iio_mem_nhds (Real.rpow_pos_of_pos hε p))
  filter_upwards [Ico_mem_nhdsLT zero_lt_one, hev_int] with r hr hlt
  simp only [hr, ↓reduceDIte]
  rw [PolydiscHardy.norm_sub_rev]
  set d : PolydiscHardy p 1 := PolydiscHardy.radDil hr.1 hr.2 f - f
  have hnorm_rpow : ‖d‖ ^ p =
      ∫ θ, ‖Complex.DiskHardySpace.ofPolydisc f ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
          Complex.DiskHardySpace.radialLimit (Complex.DiskHardySpace.ofPolydisc f) θ‖ ^ p
        ∂PolydiscHardyCore.unitCircleMeasure := by
    rw [← Complex.DiskHardySpace.norm_ofPolydisc d,
      Complex.DiskHardySpace.norm_rpow_eq_integral_radialLimit]
    refine integral_congr_ae ?_
    filter_upwards [Complex.DiskHardySpace.ae_tendsto_radialLimit
      (Complex.DiskHardySpace.ofPolydisc f)] with θ hθ
    have hrad_tendsto : Tendsto
        (fun s : ℝ ↦ Complex.DiskHardySpace.ofPolydisc (PolydiscHardy.radDil hr.1 hr.2 f)
          ((s : ℂ) * PolydiscHardyCore.circleChar θ))
        (𝓝[<] (1 : ℝ))
        (𝓝 (Complex.DiskHardySpace.ofPolydisc f ((r : ℂ) * PolydiscHardyCore.circleChar θ))) := by
      have hmem_ball : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr.1, PolydiscHardyCore.norm_circleChar, mul_one]
        exact hr.2
      have hcont_at : ContinuousAt (Complex.DiskHardySpace.ofPolydisc f)
          ((r : ℂ) * PolydiscHardyCore.circleChar θ) :=
        (Complex.DiskHardySpace.ofPolydisc f).continuousOn.continuousAt
          (isOpen_ball.mem_nhds hmem_ball)
      have hpath : Tendsto (fun s : ℝ ↦ (r : ℂ) * ((s : ℂ) * PolydiscHardyCore.circleChar θ))
          (𝓝[<] (1 : ℝ)) (𝓝 ((r : ℂ) * PolydiscHardyCore.circleChar θ)) := by
        have h1 : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
        simpa [one_mul] using
          (tendsto_const_nhds.mul (h1.mul tendsto_const_nhds))
      refine (hcont_at.tendsto.comp hpath).congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with s hs
      have hs_mem : (fun _ : Fin 1 ↦ (s : ℂ) * PolydiscHardyCore.circleChar θ) ∈
          unitPolydisc 1 := by
        rw [Complex.DiskHardySpace.mem_unitPolydisc_one_iff, mem_ball_zero_iff, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1,
          PolydiscHardyCore.norm_circleChar, mul_one]
        exact hs.2
      simp only [Function.comp_apply, Complex.DiskHardySpace.ofPolydisc_apply,
        PolydiscHardy.radDil_apply_of_mem hr.1 hr.2 f hs_mem]
    have hd_tendsto : Tendsto
        (fun s : ℝ ↦
          Complex.DiskHardySpace.ofPolydisc d ((s : ℂ) * PolydiscHardyCore.circleChar θ))
        (𝓝[<] (1 : ℝ))
        (𝓝 (Complex.DiskHardySpace.ofPolydisc f ((r : ℂ) * PolydiscHardyCore.circleChar θ) -
          Complex.DiskHardySpace.radialLimit (Complex.DiskHardySpace.ofPolydisc f) θ)) := by
      refine (hrad_tendsto.sub hθ).congr fun s ↦ ?_
      simp [d, Complex.DiskHardySpace.ofPolydisc_apply, PolydiscHardy.sub_apply]
    rw [Complex.DiskHardySpace.radialLimit_eq_of_tendsto hd_tendsto]
  have hlt' : ‖d‖ ^ p < ε ^ p := hnorm_rpow.trans_lt hlt
  exact (Real.rpow_lt_rpow_iff (PolydiscHardy.norm_nonneg d) hε.le hp).mp hlt'

/-- For `f : PolydiscHardy p 1` and `r ∈ [0, 1)`, the radial dilation `z ↦ f (r * z)` belongs to
the disc algebra `Complex.DiskAlgebra`. -/
noncomputable def polydiscHardyRadDilToDiskAlgebra {p : ℝ}
    (f : PolydiscHardy p 1) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : Complex.DiskAlgebra :=
  ⟨{ toFun := fun z : closedBall (0 : ℂ) 1 ↦ f (fun _ ↦ (r : ℂ) * z.1)
     continuous_toFun := by
      have hcont : Continuous (fun z : closedBall (0 : ℂ) 1 ↦ (fun _ : Fin 1 ↦ (r : ℂ) * z.1)) :=
        continuous_pi fun _ ↦ continuous_const.mul continuous_subtype_val
      refine f.continuousOn.comp_continuous hcont fun z ↦ ?_
      exact Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mpr
        (Complex.ofReal_mul_mem_ball_of_mem_Ico hr z.2) }, by
    rw [Complex.mem_diskAlgebra_iff]
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ f (fun _ ↦ (r : ℂ) * z)) (ball (0 : ℂ) 1) := by
      have hmap : DifferentiableOn ℂ (fun z : ℂ ↦ (fun _ : Fin 1 ↦ (r : ℂ) * z))
          (ball (0 : ℂ) 1) :=
        (differentiable_pi.mpr fun _ ↦
          (differentiable_const _).mul differentiable_id).differentiableOn
      refine f.differentiableOn.comp hmap fun z hz ↦ ?_
      exact Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mpr
        (Complex.ofReal_mul_mem_ball_of_mem_Ico hr (ball_subset_closedBall hz))
    refine hdiff.congr fun z hz ↦ ?_
    rw [Complex.diskZeroExtend_of_mem _ (ball_subset_closedBall hz)]
    rfl⟩

@[simp]
theorem polydiscHardyRadDilToDiskAlgebra_apply {p : ℝ}
    (f : PolydiscHardy p 1) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (z : closedBall (0 : ℂ) 1) :
    (polydiscHardyRadDilToDiskAlgebra f hr).1 z = f (fun _ ↦ (r : ℂ) * z.1) := by
  rfl

theorem diskAlgebraToPolydiscHardy_radDil {p : ℝ} [Fact (0 < p)]
    (f : PolydiscHardy p 1) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    diskAlgebraToPolydiscHardy p (polydiscHardyRadDilToDiskAlgebra f hr) =
      PolydiscHardy.radDil hr.1 hr.2 f := by
  apply PolydiscHardy.ext
  intro z hz
  rw [diskAlgebraToPolydiscHardy_apply_of_mem _ hz, polydiscHardyRadDilToDiskAlgebra_apply,
    PolydiscHardy.radDil_apply_of_mem hr.1 hr.2 f hz]
  congr 1
  ext i
  fin_cases i
  rfl

/-- If `f : PolydiscHardy p 1` is nowhere-vanishing on `ball (0 : ℂ) 1`, then its radial dilation
`polydiscHardyRadDilToDiskAlgebra f hr` is a unit in `Complex.DiskAlgebra`. -/
theorem isUnit_polydiscHardyRadDilToDiskAlgebra {p : ℝ}
    (f : PolydiscHardy p 1) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hf : ∀ z ∈ ball (0 : ℂ) 1, f (fun _ ↦ z) ≠ 0) :
    IsUnit (polydiscHardyRadDilToDiskAlgebra f hr) := by
  rw [Complex.isUnit_diskAlgebra_iff]
  intro z
  rw [polydiscHardyRadDilToDiskAlgebra_apply]
  exact hf _ (Complex.ofReal_mul_mem_ball_of_mem_Ico hr z.2)

/-! ### 4. Multiplicative GKZ Theorem for Hardy Spaces (Theorem 4.2) -/

/-- **Theorem 4.2** (`KS-several-variables-3.tex`, lines 493–503): for `0 < p < ∞`, let
`F : PolydiscHardy p 1 → ℂ` be a continuous function such that `F f ∈ f (ball 0 1)` for every
`f : PolydiscHardy p 1` and `F (f * g) = F f * F g` whenever `f, g, f * g ∈ H^p(𝔻)`. Then there
exists `w ∈ ball (0 : ℂ) 1` such that `F f = f (fun _ ↦ w)` for every nowhere-vanishing
`f : PolydiscHardy p 1`. -/
theorem multiplicative_gkz_hardy {p : ℝ} [Fact (0 < p)]
    (F : PolydiscHardy p 1 → ℂ)
    (hcont : Continuous F)
    (himg : ∀ f : PolydiscHardy p 1, ∃ z ∈ ball (0 : ℂ) 1, F f = f (fun _ ↦ z))
    (hmul : ∀ f g h : PolydiscHardy p 1,
      (∀ z ∈ ball (0 : ℂ) 1, h (fun _ ↦ z) = f (fun _ ↦ z) * g (fun _ ↦ z)) →
        F h = F f * F g) :
    ∃ w ∈ ball (0 : ℂ) 1, ∀ f : PolydiscHardy p 1,
      (∀ z ∈ ball (0 : ℂ) 1, f (fun _ ↦ z) ≠ 0) → F f = f (fun _ ↦ w) := by
  let φ : Complex.DiskAlgebra → ℂ := fun f ↦ F (diskAlgebraToPolydiscHardy p f)
  have hspec : ∀ f : Complex.DiskAlgebra, φ f ∈ spectrum ℂ f := by
    intro f
    obtain ⟨z, hz, hFz⟩ := himg (diskAlgebraToPolydiscHardy p f)
    have hval : φ f = Complex.diskAlgebraEvalCharacter ⟨z, ball_subset_closedBall hz⟩ f := by
      change F (diskAlgebraToPolydiscHardy p f) = f.1 ⟨z, ball_subset_closedBall hz⟩
      rw [hFz, diskAlgebraToPolydiscHardy_apply_const_of_mem f hz]
    rw [hval]
    exact WeakDual.CharacterSpace.apply_mem_spectrum _ f
  have hmul_φ : ∀ f g : Complex.DiskAlgebra, φ (f * g) = φ f * φ g := by
    intro f g
    refine hmul (diskAlgebraToPolydiscHardy p f) (diskAlgebraToPolydiscHardy p g)
      (diskAlgebraToPolydiscHardy p (f * g)) fun z hz ↦ ?_
    have hz1 : (fun _ : Fin 1 ↦ z) ∈ unitPolydisc 1 :=
      Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mpr hz
    exact diskAlgebraToPolydiscHardy_mul_apply f g hz1
  obtain ⟨ψ, hψ, -⟩ := maouche_thm φ hspec hmul_φ
  let ψ_char : WeakDual.characterSpace ℂ Complex.DiskAlgebra :=
    ⟨⟨ψ.toLinearMap, map_continuous ψ⟩, by
      rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
      exact ⟨ψ.map_one, ψ.map_mul⟩⟩
  obtain ⟨w₀, hw₀⟩ := Complex.diskAlgebraEvalCharacter_surjective ψ_char
  have hψ_eval : ∀ f : Complex.DiskAlgebra, ψ f = f.1 w₀ := by
    intro f
    have h := congrArg (fun χ : WeakDual.characterSpace ℂ Complex.DiskAlgebra ↦ χ f) hw₀
    have h' : ψ_char f = f.1 w₀ := by
      simpa only [Complex.diskAlgebraEvalCharacter_apply] using h.symm
    exact h'
  have hF_unit : ∀ u : Complex.DiskAlgebraˣ,
      F (diskAlgebraToPolydiscHardy p (u : Complex.DiskAlgebra)) =
        (u : Complex.DiskAlgebra).1 w₀ := by
    intro u
    change φ u = _
    rw [hψ u (mem_connectedComponent_one_diskAlgebra u), hψ_eval]
  have hw₀_ball : w₀.1 ∈ ball (0 : ℂ) 1 := by
    let g : Complex.DiskAlgebra := 2 + Complex.diskCoord
    have hg_eval : ∀ z : closedBall (0 : ℂ) 1, g.1 z = 2 + z.1 := by
      intro z
      have htwo : ((2 : Complex.DiskAlgebra).1 z) = 2 := by
        have h2 : (2 : Complex.DiskAlgebra) = 1 + 1 := by norm_num
        rw [h2]
        change (1 : ℂ) + 1 = 2
        norm_num
      change (2 : Complex.DiskAlgebra).1 z + Complex.diskCoord.1 z = 2 + z.1
      rw [htwo, Complex.coe_diskCoord_apply]
    have hg_unit : IsUnit g := Complex.isUnit_two_add_diskCoord
    have hFg1 : F (diskAlgebraToPolydiscHardy p g) = 2 + w₀.1 := by
      have h := hF_unit hg_unit.unit
      rw [IsUnit.unit_spec, hg_eval] at h
      exact h
    obtain ⟨a, ha, hFg2⟩ := himg (diskAlgebraToPolydiscHardy p g)
    have hFg2' : F (diskAlgebraToPolydiscHardy p g) = 2 + a := by
      rw [hFg2, diskAlgebraToPolydiscHardy_apply_const_of_mem g ha, hg_eval]
    have heq : (2 : ℂ) + w₀.1 = 2 + a := hFg1.symm.trans hFg2'
    have hwa : w₀.1 = a := add_left_cancel heq
    rwa [hwa]
  refine ⟨w₀.1, hw₀_ball, fun f hf ↦ ?_⟩
  have hlim_left : Tendsto
      (fun r : ℝ ↦ F (if hr : r ∈ Ico (0 : ℝ) 1 then PolydiscHardy.radDil hr.1 hr.2 f else f))
      (𝓝[<] (1 : ℝ)) (𝓝 (F f)) :=
    (hcont.tendsto f).comp (tendsto_radDil_polydiscHardy_one f)
  have hlim_right : Tendsto
      (fun r : ℝ ↦ F (if hr : r ∈ Ico (0 : ℝ) 1 then PolydiscHardy.radDil hr.1 hr.2 f else f))
      (𝓝[<] (1 : ℝ)) (𝓝 (f (fun _ ↦ w₀.1))) := by
    have hcont_at : ContinuousAt (Complex.DiskHardySpace.ofPolydisc f) w₀.1 :=
      (Complex.DiskHardySpace.ofPolydisc f).continuousOn.continuousAt
        (isOpen_ball.mem_nhds hw₀_ball)
    have hpath : Tendsto (fun r : ℝ ↦ (r : ℂ) * w₀.1) (𝓝[<] (1 : ℝ)) (𝓝 w₀.1) := by
      have h1 : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
      simpa [one_mul] using h1.mul tendsto_const_nhds
    refine (hcont_at.tendsto.comp hpath).congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    simp only [Function.comp_apply, Complex.DiskHardySpace.ofPolydisc_apply, hr, ↓reduceDIte]
    have hu : IsUnit (polydiscHardyRadDilToDiskAlgebra f hr) :=
      isUnit_polydiscHardyRadDilToDiskAlgebra f hr hf
    have hF_r := hF_unit hu.unit
    rw [IsUnit.unit_spec, diskAlgebraToPolydiscHardy_radDil f hr,
      polydiscHardyRadDilToDiskAlgebra_apply] at hF_r
    exact hF_r.symm
  exact tendsto_nhds_unique hlim_left hlim_right

/-- **Theorem 4.2 on `Complex.DiskHardySpace p`** (`1 ≤ p < ∞`): Banach-space corollary of
`multiplicative_gkz_hardy` on the one-variable Hardy space `Complex.DiskHardySpace p`. -/
theorem multiplicative_gkz_diskHardySpace {p : ℝ} [Fact (1 ≤ p)]
    (F : Complex.DiskHardySpace p → ℂ)
    (hcont : Continuous F)
    (himg : ∀ f : Complex.DiskHardySpace p, ∃ z ∈ ball (0 : ℂ) 1, F f = f z)
    (hmul : ∀ f g h : Complex.DiskHardySpace p,
      (∀ z ∈ ball (0 : ℂ) 1, h z = f z * g z) → F h = F f * F g) :
    ∃ w ∈ ball (0 : ℂ) 1, ∀ f : Complex.DiskHardySpace p,
      (∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0) → F f = f w := by
  let _ : Fact (0 < p) := ⟨lt_of_lt_of_le zero_lt_one Fact.out⟩
  have hcont_ofPoly : Continuous (Complex.DiskHardySpace.ofPolydisc (p := p)) := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    rw [(PolydiscHardy.nhds_hasBasis f).eventually_iff]
    refine ⟨ε, hε, fun g hg ↦ ?_⟩
    rw [dist_eq_norm]
    change ‖Complex.DiskHardySpace.ofPolydisc g - Complex.DiskHardySpace.ofPolydisc f‖ < ε
    rw [Complex.DiskHardySpace.norm_eq_toPolydisc]
    change ‖g - f‖ < ε
    rw [PolydiscHardy.norm_sub_rev]
    exact hg
  obtain ⟨w, hw, hF⟩ := multiplicative_gkz_hardy
    (fun f : PolydiscHardy p 1 ↦ F (Complex.DiskHardySpace.ofPolydisc f))
    (hcont.comp hcont_ofPoly)
    (fun f ↦ himg (Complex.DiskHardySpace.ofPolydisc f))
    (fun f g h hEq ↦ hmul (Complex.DiskHardySpace.ofPolydisc f)
      (Complex.DiskHardySpace.ofPolydisc g) (Complex.DiskHardySpace.ofPolydisc h) hEq)
  refine ⟨w, hw, fun f hf ↦ ?_⟩
  simpa only [Complex.DiskHardySpace.ofPolydisc_toPolydisc,
    Complex.DiskHardySpace.apply_eq_toPolydisc] using hF f.toPolydisc hf

end Papers.arxiv_2410_04131
