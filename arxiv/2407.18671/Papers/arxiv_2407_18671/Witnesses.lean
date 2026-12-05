module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose C. Garay, Hannah Mohr, Daniel
   Peterseim, Christoph Zimmer, "Hierarchical Super-Localized Orthogonal Decomposition Method",
   arXiv:2407.18671v1, https://arxiv.org/abs/2407.18671v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.SharpPoincare
public import Papers.arxiv_2407_18671.CompressionError
public import Papers.arxiv_2407_18671.CompressionStages
public import Papers.arxiv_2407_18671.HSLODBasis
public import Papers.arxiv_2407_18671.Localization
public import Papers.arxiv_2407_18671.SLODBasis
public import Papers.arxiv_2407_18671.SLODStability
public import Papers.arxiv_2407_18671.StiffnessConditioning
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.TestFunction
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Non-Vacuity Witnesses on $(0, 1)^1$ and $(0, 1)^2$

Constructs concrete intended-domain witnesses on $(0, 1)^1$ and $(0, 1)^2$ with genuine nonzero
$H^1_0(\Omega)$ hat functions, a rough piecewise-constant diffusion coefficient $\mathbf{A}$, and
a dyadic mesh hierarchy, verifying joint non-vacuity of the Galerkin, Riesz-basis, condition-number,
SLOD/HSLOD saddle-point and localization bounds, and four-stage compression bounds in
`arXiv:2407.18671`.

## Main declarations

* `unitIntervalDomain`, `unitSquareDomainBox`, `unitIntervalStepCoeff`, `unitIntervalStepElliptic`,
  `dyadicUnitIntervalHierarchy`, `unitIntervalHierarchy`: concrete 1D and 2D domains, rough
  piecewise-constant diffusion coefficient, and dyadic mesh hierarchy.
* `hat1DLeft`, `hat1DRight`, `hat1DBasis`, `hat1DOsc`, `hat2D`: explicit nonzero piecewise-linear
  $H^1_0(\Omega)$ hat functions on $(0, 1)^1$ and $(0, 1)^2$.
* `unitInterval_galerkin_riesz_cond_nonvacuous`, `dyadicInterval_lodSchurMatrix_posDef`,
  `unitInterval_slod_saddlePoint_and_localization_nonvacuous`, and
  `hat1DOsc_projMatrix_minEigenvalue_pos`: joint non-vacuity of the main Galerkin,
  Riesz-basis, condition-number, SLOD saddle-point, localization, and Theorem 3.8 eigenvalue
  bounds.

## Source correspondence

Verifies joint non-vacuity of Sections 1–4 of `arXiv:2407.18671` under standard Lean axioms and
provides concrete Sobolev and dyadic-hierarchy witnesses supporting the formalization notes in
`Papers/arxiv-2407.18671/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2407_18671

open scoped Real InnerProductSpace ENNReal NNReal Matrix Matrix.Norms.L2Operator Distributions
open scoped Topology
open MeasureTheory Metric Set TopologicalSpace Function TauCeti TauCeti.PDE FiniteElement

/-! ### Private Sobolev, measure, and piecewise-linear helpers -/

private lemma volume_coord_eq_zero {d : ℕ} (i : Fin d) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x.ofLp i = c} = 0 := by
  classical
  let H : Set (EuclideanSpace ℝ (Fin d)) := {x | x.ofLp i = c}
  have hconv : Convex ℝ H := fun x hx y hy a b _ _ hab ↦ by
    have hx' : x.ofLp i = c := hx; have hy' : y.ofLp i = c := hy
    change a * x.ofLp i + b * y.ofLp i = c; rw [hx', hy']; linear_combination c * hab
  refine hconv.addHaar_eq_zero_iff_interior_eq_empty.mpr ?_
  rw [Set.eq_empty_iff_forall_notMem]; intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let y : EuclideanSpace ℝ (Fin d) := x + (ε / 2) • EuclideanSpace.single i (1 : ℝ)
  have hy_dist : dist y x < ε := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      PiLp.norm_single, norm_one, mul_one]; linarith
  have hyH : y ∈ H := hball (Metric.mem_ball.mpr hy_dist)
  have hxH : x ∈ H := interior_subset hx
  have hcoord : y.ofLp i = x.ofLp i + ε / 2 := by
    change (x + (ε / 2) • EuclideanSpace.single i (1 : ℝ)).ofLp i = x.ofLp i + ε / 2
    simp
  have hxH' : x.ofLp i = c := hxH
  have hyH' : y.ofLp i = c := hyH
  linarith

private lemma exists_coord_eq_endpoint_of_mem_frontier {d : ℕ} {a b : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ i : Fin d, x i = a i ∨ x i = b i := by
  rw [frontier_eq_closure_inter_closure, Set.mem_inter_iff] at hx
  by_contra hno; push Not at hno
  have hin : x ∈ (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff]; intro i
    have hcl : IsClosed {y : EuclideanSpace ℝ (Fin d) | a i ≤ y i ∧ y i ≤ b i} := by
      change IsClosed ((fun y : EuclideanSpace ℝ (Fin d) ↦ y i) ⁻¹' Icc (a i) (b i))
      exact isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hsub : (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) ⊆
        {y | a i ≤ y i ∧ y i ≤ b i} := fun y hy ↦ by
      rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hy; exact ⟨(hy i).1.le, (hy i).2.le⟩
    obtain ⟨hle1, hle2⟩ := closure_minimal hsub hcl hx.1
    exact ⟨lt_of_le_of_ne hle1 (Ne.symm (hno i).1), lt_of_le_of_ne hle2 (hno i).2⟩
  exact (mem_closure_iff_nhds.mp hx.2 _
    ((FiniteElement.openBox a b).isOpen.mem_nhds hin)).elim fun _ hy ↦ hy.2 hy.1

private lemma value_ne_zero_of_ae_eq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : W1p volume Ω 2} {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : Continuous g)
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))] g)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ Ω) (hgx₀ : g x₀ ≠ 0) :
    W1p.value u ≠ 0 := by
  intro hval0
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), g x = 0 := by
    filter_upwards [hu, Lp.coeFn_zero ℝ 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
      with x h1 h2; rw [← h1, hval0, h2, Pi.zero_apply]
  have hopen : IsOpen ({x | g x ≠ 0} ∩ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (isOpen_ne.preimage hg).inter Ω.isOpen
  have hpos := hopen.measure_pos volume ⟨x₀, hgx₀, hx₀⟩
  rw [ae_restrict_iff' Ω.isOpen.measurableSet] at hae
  exact hpos.ne' (measure_mono_null (fun _ hx ↦ not_imp.mpr ⟨hx.2, hx.1⟩) hae)

private lemma w1p0_ne_zero_of_value_ae_eq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : W1p0 volume Ω 2} {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg : Continuous g)
    (hu : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n +
      1))))] g)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ Ω) (hgx₀ : g x₀ ≠ 0) : u ≠ 0 :=
  fun h0 ↦ value_ne_zero_of_ae_eq hg hu hx₀ hgx₀
    (by
      have hcoe : (u : W1p volume Ω 2) = 0 := by rw [h0]; rfl
      rw [hcoe, ← W1p.valueL_apply, map_zero])

private lemma integrableOn_openBox_of_continuous {d : ℕ} {a b : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn f (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) volume :=
  (hf.continuousOn.integrableOn_compact
    (FiniteElement.isBounded_openBox a b).isCompact_closure).mono_set subset_closure

private lemma proj_opNorm_le_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul]; exact PiLp.norm_apply_le y i

private lemma isFiniteMeasure_restrict_openBox {d : ℕ} (a b : Fin d → ℝ) :
    IsFiniteMeasure (volume.restrict
      (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact lt_top_iff_ne_top.mpr (FiniteElement.volume_openBox_ne_top a b)⟩

/-- One-dimensional piecewise-linear tent function $\max(0, 1 - s |x_i - c|)$. -/
noncomputable def tentFun {d : ℕ} (i : Fin d) (c s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (1 - s * |x.ofLp i - c|)

theorem tentFun_nonneg {d : ℕ} (i : Fin d) (c s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ tentFun i c s x :=
  le_max_left _ _

private noncomputable def tentDeriv {d : ℕ} (i : Fin d) (c s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
  if c - s⁻¹ < x.ofLp i ∧ x.ofLp i < c then s • EuclideanSpace.proj (𝕜 := ℝ) i
  else if c < x.ofLp i ∧ x.ofLp i < c + s⁻¹ then (-s) • EuclideanSpace.proj (𝕜 := ℝ) i
  else 0

private lemma lipschitzWith_tentFun {d : ℕ} (i : Fin d) (c s : ℝ) (hs : 0 ≤ s) :
    LipschitzWith ⟨s, hs⟩ (tentFun i c s) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  have hm : |tentFun i c s x - tentFun i c s y| ≤
      |(1 - s * |x.ofLp i - c|) - (1 - s * |y.ofLp i - c|)| := by
    dsimp [tentFun]
    rcases le_total 0 (1 - s * |x.ofLp i - c|) with hx | hx <;>
      rcases le_total 0 (1 - s * |y.ofLp i - c|) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · have hdiff : 0 ≤ (1 - s * |x.ofLp i - c|) - (1 - s * |y.ofLp i - c|) := by linarith
      rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg hdiff]
      linarith
    · have hdiff : 0 ≤ (1 - s * |y.ofLp i - c|) - (1 - s * |x.ofLp i - c|) := by linarith
      rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_sub_comm (1 - s * |x.ofLp i - c|), abs_of_nonneg hdiff]; linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  have h1 : |(1 - s * |x.ofLp i - c|) - (1 - s * |y.ofLp i - c|)| =
      s * abs (|x.ofLp i - c| - |y.ofLp i - c|) := by
    have : (1 - s * |x.ofLp i - c|) - (1 - s * |y.ofLp i - c|) =
        -s * (|x.ofLp i - c| - |y.ofLp i - c|) := by ring
    rw [this, abs_mul, abs_neg, abs_of_nonneg hs]
  have hcoord : |x.ofLp i - y.ofLp i| ≤ dist x y := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).le_opNorm (x - y)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (proj_opNorm_le_one i))
  exact hm.trans <| h1.trans_le <| mul_le_mul_of_nonneg_left
    ((abs_abs_sub_abs_le_abs_sub (x.ofLp i - c) (y.ofLp i - c)).trans (by simpa using hcoord)) hs

private lemma hasFDerivAt_tentFun {d : ℕ} (i : Fin d) {c s : ℝ} (hs : 0 < s)
    {x : EuclideanSpace ℝ (Fin d)}
    (h1 : x.ofLp i ≠ c - s⁻¹) (h2 : x.ofLp i ≠ c) (h3 : x.ofLp i ≠ c + s⁻¹) :
    HasFDerivAt (tentFun i c s) (tentDeriv i c s x) x := by
  let p : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.proj (𝕜 := ℝ) i
  have hp : ∀ y, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) p y :=
    fun y ↦ p.hasFDerivAt
  have hs_inv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
  · have hev : tentFun i c s =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem ((isOpen_lt p.continuous continuous_const).mem_nhds hlt1)
        fun y (hy : y.ofLp i < c - s⁻¹) ↦ by
          dsimp [tentFun]; rw [abs_of_neg (by linarith [inv_pos.mpr hs])]
          have hmul : s * y.ofLp i < s * (c - s⁻¹) := mul_lt_mul_of_pos_left hy hs
          exact max_eq_left (by linarith [hmul, hs_inv])
    have hder : tentDeriv i c s x = 0 := by
      dsimp [tentDeriv]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by linarith),
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by linarith [inv_pos.mpr hs])]
    rw [hder]; exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
    · have hev : tentFun i c s =ᶠ[𝓝 x]
          fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + s * (y.ofLp i - c) :=
        Filter.eventuallyEq_of_mem (((isOpen_lt continuous_const p.continuous).inter
          (isOpen_lt p.continuous continuous_const)).mem_nhds ⟨hgt1, hlt2⟩) fun y hy ↦ by
            obtain ⟨hy1, hy2⟩ := hy
            change c - s⁻¹ < y.ofLp i at hy1; change y.ofLp i < c at hy2
            dsimp [tentFun]; rw [abs_of_neg (by linarith)]
            have hmul : s * (c - s⁻¹) < s * y.ofLp i := mul_lt_mul_of_pos_left hy1 hs
            have hsc : s * (c - s⁻¹) = s * c - 1 := by
              calc s * (c - s⁻¹) = s * c - s * s⁻¹ := mul_sub s c s⁻¹
                _ = s * c - 1 := by rw [hs_inv]
            have hsy : s * (y.ofLp i - c) = s * y.ofLp i - s * c := by ring
            rw [mul_neg, sub_neg_eq_add]
            exact max_eq_right (by linarith)
      have hder : tentDeriv i c s x = s • p := by
        dsimp [tentDeriv]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hgt1, hlt2⟩ h]
      rw [hder]
      have hdf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + s * (y.ofLp i - c))
          (s • p) x := by
        have hraw := (hasFDerivAt_const (1 : ℝ) x).add
          (((hp x).sub (hasFDerivAt_const c x)).const_smul s)
        convert hraw using 1; ext y; simp [smul_eq_mul]
      exact hdf.congr_of_eventuallyEq hev
    · rcases lt_or_gt_of_ne h3 with hlt3 | hgt3
      · have hev : tentFun i c s =ᶠ[𝓝 x]
            fun y : EuclideanSpace ℝ (Fin d) ↦ 1 - s * (y.ofLp i - c) :=
          Filter.eventuallyEq_of_mem (((isOpen_lt continuous_const p.continuous).inter
            (isOpen_lt p.continuous continuous_const)).mem_nhds ⟨hgt2, hlt3⟩) fun y hy ↦ by
              obtain ⟨hy1, hy2⟩ := hy
              change c < y.ofLp i at hy1; change y.ofLp i < c + s⁻¹ at hy2
              dsimp [tentFun]; rw [abs_of_pos (by linarith)]
              have hmul : s * y.ofLp i < s * (c + s⁻¹) := mul_lt_mul_of_pos_left hy2 hs
              have hsc : s * (c + s⁻¹) = s * c + 1 := by
                calc s * (c + s⁻¹) = s * c + s * s⁻¹ := mul_add s c s⁻¹
                  _ = s * c + 1 := by rw [hs_inv]
              have hsy : s * y.ofLp i = s * c + s * (y.ofLp i - c) := by ring
              exact max_eq_right (by linarith)
        have hder : tentDeriv i c s x = (-s) • p := by
          dsimp [tentDeriv]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by linarith),
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hgt2, hlt3⟩ h]
        rw [hder]
        have hdf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 - s * (y.ofLp i - c))
            ((-s) • p) x := by
          have hraw := (hasFDerivAt_const (1 : ℝ) x).sub
            (((hp x).sub (hasFDerivAt_const c x)).const_smul s)
          convert hraw using 1; ext y; simp [smul_eq_mul]
        exact hdf.congr_of_eventuallyEq hev
      · have hev : tentFun i c s =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const p.continuous).mem_nhds hgt3)
            fun y (hy : c + s⁻¹ < y.ofLp i) ↦ by
              dsimp [tentFun]; rw [abs_of_pos (by linarith [inv_pos.mpr hs])]
              have hmul : s * (c + s⁻¹) < s * y.ofLp i := mul_lt_mul_of_pos_left hy hs
              have hsc : s * (c + s⁻¹) = s * c + 1 := by
                calc s * (c + s⁻¹) = s * c + s * s⁻¹ := mul_add s c s⁻¹
                  _ = s * c + 1 := by rw [hs_inv]
              have hsy : s * y.ofLp i = s * c + s * (y.ofLp i - c) := by ring
              exact max_eq_left (by linarith)
        have hder : tentDeriv i c s x = 0 := by
          dsimp [tentDeriv]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by linarith [inv_pos.mpr hs]),
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by linarith)]
        rw [hder]; exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev

private noncomputable def mkW1p0OfLipschitz {d : ℕ} (a b : Fin (d + 1) → ℝ)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {K : ℝ≥0} (hlip : LipschitzWith K g)
    {Mg : ℝ} (hMg : ∀ x, ‖g x‖ ≤ Mg)
    (D : EuclideanSpace ℝ (Fin (d + 1)) → StrongDual ℝ (EuclideanSpace ℝ (Fin (d + 1))))
    (hD_meas : Measurable D) {MD : ℝ} (hMD : ∀ x, ‖D x‖ ≤ MD)
    (hae_der : ∀ᵐ x ∂volume,
      x ∈ (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin (d + 1)))) →
        HasFDerivAt g (D x) x)
    (hg0 : ∀ x ∈ frontier (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      g x = 0) :
    {u : W1p0 volume (FiniteElement.openBox a b) 2 //
      W1p.value (u : W1p volume (FiniteElement.openBox a b) 2) =ᵐ[
          volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin (d + 1))))] g ∧
      W1p.gradient (u : W1p volume (FiniteElement.openBox a b) 2) =ᵐ[
          volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin (d + 1))))]
        fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm (D x)} := by
  have : IsFiniteMeasure (volume.restrict (FiniteElement.openBox a b :
      Set (EuclideanSpace ℝ (Fin (d + 1))))) := isFiniteMeasure_restrict_openBox a b
  have hu_mem : MemLp g 2 (volume.restrict (FiniteElement.openBox a b :
      Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    MemLp.of_bound hlip.continuous.aestronglyMeasurable Mg (Filter.Eventually.of_forall hMg)
  have hD_mem : MemLp D 2 (volume.restrict (FiniteElement.openBox a b :
      Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    MemLp.of_bound hD_meas.aestronglyMeasurable MD (Filter.Eventually.of_forall hMD)
  let hex := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hu_mem hD_mem (hlip.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn hae_der)
  have hv_zero : hex.choose ∈ w1p0Submodule volume (FiniteElement.openBox a b) 2 :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num)
      (FiniteElement.isBounded_openBox a b) hlip.continuous.continuousOn hg0 hex.choose_spec.1
  exact ⟨⟨hex.choose, hv_zero⟩, hex.choose_spec⟩

/-! ### Section 1: Intended-Domain Non-Vacuity Witnesses on $(0, 1)^1$ and $(0, 1)^2$ -/

/-- Piecewise-constant scalar diffusion coefficient taking value $1$ on $(0, 1/2)$ and $2$ on
$[1/2, 1)$. -/
noncomputable def unitIntervalStepScalar (x : EuclideanSpace ℝ (Fin (0 + 1))) : ℝ :=
  if x 0 < (1 / 2 : ℝ) then 1 else 2

theorem unitIntervalStepScalar_def (x : EuclideanSpace ℝ (Fin (0 + 1))) :
    unitIntervalStepScalar x = if x 0 < (1 / 2 : ℝ) then 1 else 2 := by rfl

/-- Rough piecewise-constant $1 \times 1$ matrix diffusion field $\mathbf{A}(x)$ on $(0, 1)$ with
jump discontinuity at $x_0 = 1/2$. -/
noncomputable def unitIntervalStepCoeff (x : EuclideanSpace ℝ (Fin (0 + 1))) :
    Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ :=
  unitIntervalStepScalar x • (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ)

theorem unitIntervalStepCoeff_def (x : EuclideanSpace ℝ (Fin (0 + 1))) :
    unitIntervalStepCoeff x =
      unitIntervalStepScalar x • (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ) := by rfl

/-- Concrete elliptic boundary-value problem on $\Omega = (0, 1) \subset \mathbb{R}^1$ with
rough diffusion $\mathbf{A}(x) \in \{1, 2\}$ and ellipticity constants $\alpha = 1$, $\beta = 2$. -/
noncomputable def unitIntervalStepElliptic : EllipticCoefficient 0 where
  domain := FiniteElement.openBox (0 : Fin (0 + 1) → ℝ) (1 : Fin (0 + 1) → ℝ)
  isBounded := FiniteElement.isBounded_openBox 0 1
  coeff := unitIntervalStepCoeff
  alpha := 1
  beta := 2
  measurable := by
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin (0 + 1)) | x 0 < (1 / 2 : ℝ)} :=
      measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable measurable_const
    have hsc : Measurable unitIntervalStepScalar := by
      have h : unitIntervalStepScalar = fun x ↦ if x 0 < (1 / 2 : ℝ) then 1 else 2 :=
        funext unitIntervalStepScalar_def
      rw [h]; exact Measurable.ite hset measurable_const measurable_const
    have hcoe : unitIntervalStepCoeff =
        unitIntervalStepScalar •
          fun _ : EuclideanSpace ℝ (Fin (0 + 1)) ↦ (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ) :=
      funext unitIntervalStepCoeff_def
    rw [hcoe]; exact hsc.aestronglyMeasurable.smul continuous_const.aestronglyMeasurable
  symm := Filter.Eventually.of_forall fun x ↦ by
    rw [unitIntervalStepCoeff_def]; exact (Matrix.isSymm_one).smul (unitIntervalStepScalar x)
  elliptic := by
    rw [funext unitIntervalStepCoeff_def]
    refine uniformlyEllipticOn_smul_one (n := Fin (0 + 1))
      (FiniteElement.openBox (0 : Fin (0 + 1) → ℝ) (1 : Fin (0 + 1) → ℝ))
      unitIntervalStepScalar (lam := 1) (Lam := 2) zero_lt_one
      (by norm_num) (fun x _ ↦ ?_)
    rw [unitIntervalStepScalar_def]; split_ifs <;> norm_num

/-- The unit interval $\Omega = (0, 1) \subset \mathbb{R}^1$ as an open box. -/
noncomputable abbrev unitIntervalDomain : Opens (EuclideanSpace ℝ (Fin (0 + 1))) :=
  unitIntervalStepElliptic.domain

theorem unitIntervalDomain_def :
    unitIntervalDomain = FiniteElement.openBox (0 : Fin (0 + 1) → ℝ) (1 : Fin (0 + 1) → ℝ) := by
  rfl

theorem unitIntervalStepElliptic_domain :
    unitIntervalStepElliptic.domain = unitIntervalDomain := by rfl

/-- The unit square $\Omega = (0, 1)^2 \subset \mathbb{R}^2$ as an open box. -/
noncomputable abbrev unitSquareDomainBox : Opens (EuclideanSpace ℝ (Fin (1 + 1))) :=
  FiniteElement.openBox (0 : Fin (1 + 1) → ℝ) (1 : Fin (1 + 1) → ℝ)

theorem unitSquareDomainBox_def :
    unitSquareDomainBox = FiniteElement.openBox (0 : Fin (1 + 1) → ℝ) (1 : Fin (1 + 1) → ℝ) := by
  rfl

private noncomputable def dyadicIntervalLo (ℓ : ℕ) (k : Fin (2 ^ ℓ)) : Fin (0 + 1) → ℝ :=
  fun _ ↦ (k.1 : ℝ) / (2 : ℝ) ^ ℓ

private noncomputable def dyadicIntervalHi (ℓ : ℕ) (k : Fin (2 ^ ℓ)) : Fin (0 + 1) → ℝ :=
  fun _ ↦ ((k.1 : ℝ) + 1) / (2 : ℝ) ^ ℓ

/-- Uniform dyadic mesh of level $\ell$ on $\Omega = (0, 1) \subset \mathbb{R}^1$ with $2^\ell$
intervals. -/
noncomputable def dyadicIntervalMesh (ℓ : ℕ) :
    CartesianMesh unitIntervalDomain ((1 : ℝ) / (2 : ℝ) ^ ℓ) (Fin (2 ^ ℓ)) where
  meshSize_pos := by positivity
  lo := dyadicIntervalLo ℓ
  hi := dyadicIntervalHi ℓ
  side_eq k _ := by dsimp [dyadicIntervalLo, dyadicIntervalHi]; ring
  cell_le k x hx := by
    rw [unitIntervalDomain_def] at *; rw [FiniteElement.mem_openBox_iff] at hx ⊢
    intro i; obtain ⟨hlo, hhi⟩ := hx i
    have hk_lt : (k.1 : ℝ) + 1 ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast Nat.succ_le_of_lt k.2
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    dsimp [dyadicIntervalLo, dyadicIntervalHi] at hlo hhi
    simp only [Pi.zero_apply, Pi.one_apply]
    exact ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hpow_pos.le) hlo,
      hhi.trans_le ((div_le_one hpow_pos).mpr hk_lt)⟩
  pairwise_disjoint k₁ k₂ hne := by
    rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hx₁ hx₂
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 := (hx₁ 0).2; have h2 := (hx₂ 0).1
      dsimp [dyadicIntervalLo, dyadicIntervalHi] at h1 h2
      have : ((k₁.1 : ℝ) + 1) / (2 : ℝ) ^ ℓ ≤ (k₂.1 : ℝ) / (2 : ℝ) ^ ℓ :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hpow_pos.le
      linarith
    · have h1 := (hx₂ 0).2; have h2 := (hx₁ 0).1
      dsimp [dyadicIntervalLo, dyadicIntervalHi] at h1 h2
      have : ((k₂.1 : ℝ) + 1) / (2 : ℝ) ^ ℓ ≤ (k₁.1 : ℝ) / (2 : ℝ) ^ ℓ :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hpow_pos.le
      linarith
  ae_cover := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    have hsub : (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1)))) \
        ⋃ k : Fin (2 ^ ℓ), (FiniteElement.openBox (dyadicIntervalLo ℓ k)
          (dyadicIntervalHi ℓ k) : Set (EuclideanSpace ℝ (Fin (0 + 1)))) ⊆
        ⋃ k : Fin (2 ^ ℓ),
          {x : EuclideanSpace ℝ (Fin (0 + 1)) | x 0 = (k.1 : ℝ) / (2 : ℝ) ^ ℓ} := by
      intro x hx; rw [Set.mem_sdiff, Set.mem_iUnion] at hx; obtain ⟨hxΩ, hnot⟩ := hx
      rw [unitIntervalDomain_def, SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hxΩ
      have hx0 := hxΩ 0; set m : ℕ := ⌊x 0 * (2 : ℝ) ^ ℓ⌋₊
      have hm_le : (m : ℝ) ≤ x 0 * (2 : ℝ) ^ ℓ := Nat.floor_le (mul_nonneg hx0.1.le hpow_pos.le)
      have hm_lt_real : (m : ℝ) < (2 : ℝ) ^ ℓ :=
        hm_le.trans_lt (mul_lt_of_lt_one_left hpow_pos hx0.2)
      have hm_lt_pow : m < 2 ^ ℓ := by exact_mod_cast hm_lt_real
      let k : Fin (2 ^ ℓ) := ⟨m, hm_lt_pow⟩
      have hnotk : ¬ ∀ i : Fin (0 + 1),
          dyadicIntervalLo ℓ k i < x i ∧ x i < dyadicIntervalHi ℓ k i :=
        fun h ↦ hnot ⟨k, FiniteElement.mem_openBox_iff.mpr h⟩
      push Not at hnotk
      obtain ⟨i, hi⟩ := hnotk; fin_cases i
      have hle_x : dyadicIntervalLo ℓ k 0 ≤ x 0 := (div_le_iff₀ hpow_pos).mpr hm_le
      have hx_lt_hi : x 0 < dyadicIntervalHi ℓ k 0 := by
        dsimp [dyadicIntervalHi]
        exact (lt_div_iff₀ hpow_pos).mpr (Nat.lt_floor_add_one (x 0 * (2 : ℝ) ^ ℓ))
      have hnot_lt : ¬ dyadicIntervalLo ℓ k 0 < x 0 := fun hlt ↦ (hi hlt).not_gt hx_lt_hi
      exact Set.mem_iUnion.mpr ⟨k, le_antisymm (not_lt.mp hnot_lt) hle_x⟩
    exact measure_mono_null hsub
      (measure_iUnion_null fun k ↦ volume_coord_eq_zero 0 ((k.1 : ℝ) / (2 : ℝ) ^ ℓ))

/-- Concrete $L$-level dyadic mesh hierarchy $\{\mathcal{T}_\ell\}_{\ell=0}^L$ on
$\Omega = (0, 1) \subset \mathbb{R}^1$ with initial mesh size $H_0 = 1$ and $2^\ell$ cells at
level $\ell$. -/
noncomputable def dyadicUnitIntervalHierarchy (L : ℕ) :
    DyadicMeshHierarchy unitIntervalDomain 1 L where
  Idx ℓ := Fin (2 ^ (ℓ : ℕ))
  fintypeIdx _ := inferInstance
  decEqIdx _ := inferInstance
  mesh ℓ := dyadicIntervalMesh ℓ
  parent ℓ K := ⟨K.1 / 2, Nat.div_lt_of_lt_mul (by
    have hlt := K.2; simp only [Fin.val_succ, pow_succ'] at hlt; exact hlt)⟩
  child_le_parent ℓ K x hx := by
    rw [CartesianMesh.cell_def, FiniteElement.mem_openBox_iff] at hx ⊢
    intro i; fin_cases i; obtain ⟨hlo, hhi⟩ := hx 0
    dsimp [dyadicIntervalMesh, dyadicIntervalLo, dyadicIntervalHi] at hlo hhi ⊢
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (ℓ : ℕ) := by positivity
    simp only [pow_succ'] at hlo hhi
    have h1 : 2 * ((K.1 / 2 : ℕ) : ℝ) ≤ (K.1 : ℝ) := by exact_mod_cast Nat.mul_div_le K.1 2
    have h2 : (K.1 : ℝ) + 1 ≤ 2 * (((K.1 / 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (by omega : K.1 + 1 ≤ 2 * (K.1 / 2 + 1))
    exact ⟨((div_le_div_iff₀ hpow_pos (by positivity)).mpr (by nlinarith)).trans_lt hlo,
      hhi.trans_le ((div_le_div_iff₀ (by positivity) hpow_pos).mpr (by nlinarith))⟩
  card_children ℓ T := by
    have hT : T.1 < 2 ^ (ℓ : ℕ) := T.2
    let K₀ : Fin (2 ^ ((ℓ.succ : Fin (L + 1)) : ℕ)) :=
      ⟨2 * T.1, by simp only [Fin.val_succ, pow_succ']; omega⟩
    let K₁ : Fin (2 ^ ((ℓ.succ : Fin (L + 1)) : ℕ)) :=
      ⟨2 * T.1 + 1, by simp only [Fin.val_succ, pow_succ']; omega⟩
    have hfilt : (Finset.univ.filter fun K : Fin (2 ^ ((ℓ.succ : Fin (L + 1)) : ℕ)) ↦
        (⟨K.1 / 2, Nat.div_lt_of_lt_mul (by
          have hlt := K.2; simp only [Fin.val_succ, pow_succ'] at hlt; exact hlt)⟩ :
          Fin (2 ^ (ℓ : ℕ))) = T) = {K₀, K₁} := by
      ext K; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, K₀, K₁]; omega
    rw [hfilt, Finset.card_pair (by simp only [ne_eq, Fin.ext_iff, K₀, K₁]; omega)]; norm_num
  ae_cover_parent ℓ T := by
    have hT : T.1 < 2 ^ (ℓ : ℕ) := T.2
    let K₀ : Fin (2 ^ ((ℓ.succ : Fin (L + 1)) : ℕ)) :=
      ⟨2 * T.1, by simp only [Fin.val_succ, pow_succ']; omega⟩
    let K₁ : Fin (2 ^ ((ℓ.succ : Fin (L + 1)) : ℕ)) :=
      ⟨2 * T.1 + 1, by simp only [Fin.val_succ, pow_succ']; omega⟩
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (ℓ : ℕ) := by positivity
    let mid : ℝ := (2 * (T.1 : ℝ) + 1) / (2 * (2 : ℝ) ^ (ℓ : ℕ))
    refine measure_mono_null (fun x hx ↦ ?_) (volume_coord_eq_zero 0 mid)
    rw [Set.mem_sdiff, Set.mem_iUnion] at hx; obtain ⟨hxT, hnot⟩ := hx
    rw [SetLike.mem_coe, CartesianMesh.cell_def, FiniteElement.mem_openBox_iff] at hxT
    obtain ⟨hTlo, hThi⟩ := hxT 0
    dsimp [dyadicIntervalMesh, dyadicIntervalLo, dyadicIntervalHi] at hTlo hThi
    have hnot0 : ¬ x ∈ (dyadicIntervalMesh ℓ.succ).cell K₀ := fun h0 ↦
      hnot ⟨K₀, Set.mem_iUnion.mpr ⟨by ext; dsimp [K₀]; omega, h0⟩⟩
    have hnot1 : ¬ x ∈ (dyadicIntervalMesh ℓ.succ).cell K₁ := fun h1 ↦
      hnot ⟨K₁, Set.mem_iUnion.mpr ⟨by ext; dsimp [K₁]; omega, h1⟩⟩
    rw [CartesianMesh.cell_def, FiniteElement.mem_openBox_iff] at hnot0 hnot1
    push Not at hnot0 hnot1
    obtain ⟨i₀, hi₀⟩ := hnot0; obtain ⟨i₁, hi₁⟩ := hnot1; fin_cases i₀; fin_cases i₁
    dsimp [dyadicIntervalMesh, dyadicIntervalLo, dyadicIntervalHi, K₀, K₁] at hi₀ hi₁
    simp only [pow_succ'] at hi₀ hi₁
    have hlo_eq : ((2 * T.1 : ℕ) : ℝ) / (2 * (2 : ℝ) ^ (ℓ : ℕ)) =
        (T.1 : ℝ) / (2 : ℝ) ^ (ℓ : ℕ) := by push_cast; field_simp [hpow_pos.ne']
    have hhi_eq : (((2 * T.1 + 1 : ℕ) : ℝ) + 1) / (2 * (2 : ℝ) ^ (ℓ : ℕ)) =
        ((T.1 : ℝ) + 1) / (2 : ℝ) ^ (ℓ : ℕ) := by push_cast; field_simp [hpow_pos.ne']; ring
    have hmid0 : ((2 * T.1 : ℕ) : ℝ) + 1 = 2 * (T.1 : ℝ) + 1 := by push_cast; ring
    have hmid1 : ((2 * T.1 + 1 : ℕ) : ℝ) = 2 * (T.1 : ℝ) + 1 := by push_cast; ring
    have hge : mid ≤ x 0 := by have := hi₀ (hlo_eq.symm ▸ hTlo); rwa [hmid0] at this
    have hle : x 0 ≤ mid := by
      by_contra hgt; push Not at hgt
      have hgt1 : ((2 * T.1 + 1 : ℕ) : ℝ) / (2 * (2 : ℝ) ^ (ℓ : ℕ)) < x 0 := by
        rwa [hmid1]
      have hle_hi : (((2 * T.1 + 1 : ℕ) : ℝ) + 1) / (2 * (2 : ℝ) ^ (ℓ : ℕ)) ≤ x 0 :=
        hi₁ hgt1
      linarith
    exact le_antisymm hle hge

/-- Two-level ($L = 1$, $H_0 = 1$, $H_1 = 1/2$) dyadic mesh hierarchy on $\Omega = (0, 1)$. -/
noncomputable def unitIntervalHierarchy : DyadicMeshHierarchy unitIntervalDomain 1 1 :=
  dyadicUnitIntervalHierarchy 1

theorem unitIntervalHierarchy_def :
    unitIntervalHierarchy = dyadicUnitIntervalHierarchy 1 := by rfl

theorem unitIntervalHierarchy_idx (ℓ : Fin 2) :
    unitIntervalHierarchy.Idx ℓ = Fin (2 ^ (ℓ : ℕ)) := by rfl

theorem dyadicUnitIntervalHierarchy_idx (L : ℕ) (ℓ : Fin (L + 1)) :
    (dyadicUnitIntervalHierarchy L).Idx ℓ = Fin (2 ^ (ℓ : ℕ)) := by rfl

theorem dyadicUnitIntervalHierarchy_mesh (L : ℕ) (ℓ : Fin (L + 1)) :
    HEq ((dyadicUnitIntervalHierarchy L).mesh ℓ) (dyadicIntervalMesh (ℓ : ℕ)) := by
  dsimp [dyadicUnitIntervalHierarchy]
  exact HEq.rfl

theorem dyadicIntervalMesh_cell (ℓ : ℕ) (k : Fin (2 ^ ℓ)) :
    (dyadicIntervalMesh ℓ).cell k =
      FiniteElement.openBox (fun _ ↦ (k.1 : ℝ) / (2 : ℝ) ^ ℓ)
        (fun _ ↦ ((k.1 : ℝ) + 1) / (2 : ℝ) ^ ℓ) := by
  rw [CartesianMesh.cell_def]; rfl

/-! ### Explicit nonzero piecewise-linear $H^1_0(\Omega)$ hat functions on $(0, 1)^1$ and $(0, 1)^2$
-/

private noncomputable def mkHat1D {c : ℝ} (hc1 : 1 / 4 ≤ c) (hc2 : c ≤ 3 / 4) :
    {u : W1p0 volume unitIntervalDomain 2 //
      W1p.value (u : W1p volume unitIntervalDomain 2) =ᵐ[volume.restrict unitIntervalDomain]
        tentFun 0 c 4 ∧
      W1p.gradient (u : W1p volume unitIntervalDomain 2) =ᵐ[volume.restrict unitIntervalDomain]
        fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (0 + 1)))).symm
          (tentDeriv 0 c 4 x)} := by
  have hD_meas : Measurable (tentDeriv 0 c 4 : EuclideanSpace ℝ (Fin (0 + 1)) → _) := by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (0 + 1))).continuous.measurable
    exact Measurable.ite ((measurableSet_lt measurable_const hp).inter
      (measurableSet_lt hp measurable_const)) measurable_const
      (Measurable.ite ((measurableSet_lt measurable_const hp).inter
        (measurableSet_lt hp measurable_const)) measurable_const measurable_const)
  have hae_der : ∀ᵐ x ∂volume, x ∈ (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1)))) →
      HasFDerivAt (tentFun 0 c 4) (tentDeriv 0 c 4 x) x := by
    have hnull : volume ({x : EuclideanSpace ℝ (Fin (0 + 1)) | x 0 = c - (4 : ℝ)⁻¹} ∪
        {x : EuclideanSpace ℝ (Fin (0 + 1)) | x 0 = c} ∪
        {x : EuclideanSpace ℝ (Fin (0 + 1)) | x 0 = c + (4 : ℝ)⁻¹}) = 0 :=
      measure_union_null (measure_union_null (volume_coord_eq_zero 0 _) (volume_coord_eq_zero 0 _))
        (volume_coord_eq_zero 0 _)
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hnull; push Not at hx; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
    exact hx.2 (hasFDerivAt_tentFun 0 (by norm_num) hnot.1.1 hnot.1.2 hnot.2)
  have hg0 : ∀ x ∈ frontier (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1)))),
      tentFun 0 c 4 x = 0 := fun x hx ↦ by
    obtain ⟨i, hi⟩ := exists_coord_eq_endpoint_of_mem_frontier hx; fin_cases i; dsimp [tentFun]
    rcases hi with h0 | h1
    · have h0' : x.ofLp 0 = 0 := by simpa using h0
      rw [h0', zero_sub, abs_neg, abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
    · have h1' : x.ofLp 0 = 1 := by simpa using h1
      rw [h1', abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
  exact mkW1p0OfLipschitz (0 : Fin (0 + 1) → ℝ) (1 : Fin (0 + 1) → ℝ)
    (lipschitzWith_tentFun 0 c 4 (by norm_num))
    (Mg := 1) (fun x ↦ by
      dsimp [tentFun]; rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith [abs_nonneg (x 0 - c)]))
    (tentDeriv 0 c 4) hD_meas (MD := 4) (fun x ↦ by
      have hp_norm := proj_opNorm_le_one (0 : Fin (0 + 1))
      dsimp [tentDeriv]; split_ifs
      · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
      · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]; linarith
      · simp) hae_der hg0

/-- Left piecewise-linear hat function $\phi_{\mathrm{left}}(x) = \max(0, 1 - 4|x_0 - 1/4|)$ in
$H^1_0((0, 1))$, supported in $[0, 1/2]$. -/
noncomputable def hat1DLeft : W1p0 volume unitIntervalDomain 2 :=
  (mkHat1D (by norm_num : (1 / 4 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)).1

/-- Right piecewise-linear hat function $\phi_{\mathrm{right}}(x) = \max(0, 1 - 4|x_0 - 3/4|)$ in
$H^1_0((0, 1))$, supported in $[1/2, 1]$. -/
noncomputable def hat1DRight : W1p0 volume unitIntervalDomain 2 :=
  (mkHat1D (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 3 / 4)).1

private lemma hat1DLeft_value_ae :
    W1p.value (hat1DLeft : W1p volume unitIntervalDomain 2) =ᵐ[volume.restrict unitIntervalDomain]
      tentFun 0 (1 / 4) 4 :=
  (mkHat1D (by norm_num : (1 / 4 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)).2.1

private lemma hat1DRight_value_ae :
    W1p.value (hat1DRight : W1p volume unitIntervalDomain 2) =ᵐ[volume.restrict unitIntervalDomain]
      tentFun 0 (3 / 4) 4 :=
  (mkHat1D (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 3 / 4)).2.1

private lemma hat1DLeft_gradient_ae :
    W1p.gradient (hat1DLeft : W1p volume unitIntervalDomain 2) =ᵐ[
        volume.restrict unitIntervalDomain]
      fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (0 + 1)))).symm
        (tentDeriv 0 (1 / 4) 4 x) :=
  (mkHat1D (by norm_num : (1 / 4 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)).2.2

private lemma hat1DRight_gradient_ae :
    W1p.gradient (hat1DRight : W1p volume unitIntervalDomain 2) =ᵐ[
        volume.restrict unitIntervalDomain]
      fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (0 + 1)))).symm
        (tentDeriv 0 (3 / 4) 4 x) :=
  (mkHat1D (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 3 / 4)).2.2

theorem hat1DLeft_ne_zero : hat1DLeft ≠ 0 := by
  let x₀ : EuclideanSpace ℝ (Fin (0 + 1)) := WithLp.toLp 2 (fun _ ↦ (1 / 4 : ℝ))
  have hx₀ : x₀ ∈ unitIntervalDomain := by
    rw [unitIntervalDomain_def, FiniteElement.mem_openBox_iff]
    intro i; fin_cases i; simp [x₀]; norm_num
  exact w1p0_ne_zero_of_value_ae_eq (lipschitzWith_tentFun 0 (1 / 4) 4 (by norm_num)).continuous
    hat1DLeft_value_ae hx₀ (by dsimp [tentFun, x₀]; norm_num)

theorem hat1DRight_ne_zero : hat1DRight ≠ 0 := by
  let x₀ : EuclideanSpace ℝ (Fin (0 + 1)) := WithLp.toLp 2 (fun _ ↦ (3 / 4 : ℝ))
  have hx₀ : x₀ ∈ unitIntervalDomain := by
    rw [unitIntervalDomain_def, FiniteElement.mem_openBox_iff]
    intro i; fin_cases i; simp [x₀]; norm_num
  exact w1p0_ne_zero_of_value_ae_eq (lipschitzWith_tentFun 0 (3 / 4) 4 (by norm_num)).continuous
    hat1DRight_value_ae hx₀ (by dsimp [tentFun, x₀]; norm_num)

theorem energyForm_hat1DLeft_hat1DRight :
    unitIntervalStepElliptic.energyForm (hat1DLeft : W1p volume unitIntervalDomain 2)
      (hat1DRight : W1p volume unitIntervalDomain 2) = 0 := by
  refine energyForm_eq_zero_of_ae_disjoint_gradient unitIntervalStepElliptic _ _ ?_
  have hmid : ∀ᵐ x ∂volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1)))),
      x 0 ≠ (1 / 2 : ℝ) :=
    ae_restrict_of_ae (by
      rw [ae_iff]; exact measure_mono_null (fun _ hx ↦ not_ne_iff.mp hx)
        (volume_coord_eq_zero 0 (1 / 2)))
  filter_upwards [hat1DLeft_gradient_ae, hat1DRight_gradient_ae, hmid] with x hxL hxR hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    rw [hxR]
    have h0 : tentDeriv 0 (3 / 4) 4 x = 0 := by
      dsimp [tentDeriv]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by norm_num; linarith),
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by linarith)]
    rw [h0, map_zero]
  · left
    rw [hxL]
    have h0 : tentDeriv 0 (1 / 4) 4 x = 0 := by
      dsimp [tentDeriv]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by linarith),
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 (by norm_num; linarith)]
    rw [h0, map_zero]

/-- Energy-orthonormal two-function piecewise-linear hat basis on $\Omega = (0, 1)$. -/
noncomputable def hat1DBasis : Fin 2 → W1p0 volume unitIntervalDomain 2 :=
  ![(unitIntervalStepElliptic.energyNorm (hat1DLeft : W1p volume unitIntervalDomain 2))⁻¹ •
      hat1DLeft,
    (unitIntervalStepElliptic.energyNorm (hat1DRight : W1p volume unitIntervalDomain 2))⁻¹ •
      hat1DRight]

theorem energyNorm_hat1DBasis (i : Fin 2) :
    unitIntervalStepElliptic.energyNorm (hat1DBasis i : W1p volume unitIntervalDomain 2) = 1 := by
  have hposL : 0 < unitIntervalStepElliptic.energyNorm
      (hat1DLeft : W1p volume unitIntervalDomain 2) :=
    lt_of_le_of_ne (unitIntervalStepElliptic.energyNorm_nonneg _)
      (Ne.symm (mt (unitIntervalStepElliptic.energyNorm_eq_zero_iff hat1DLeft).mp
        hat1DLeft_ne_zero))
  have hposR : 0 < unitIntervalStepElliptic.energyNorm
      (hat1DRight : W1p volume unitIntervalDomain 2) :=
    lt_of_le_of_ne (unitIntervalStepElliptic.energyNorm_nonneg _)
      (Ne.symm (mt (unitIntervalStepElliptic.energyNorm_eq_zero_iff hat1DRight).mp
        hat1DRight_ne_zero))
  fin_cases i
  · change unitIntervalStepElliptic.energyNorm (hat1DBasis 0 : W1p volume unitIntervalDomain 2) = 1
    have hcoe : (hat1DBasis 0 : W1p volume unitIntervalDomain 2) =
        (unitIntervalStepElliptic.energyNorm (hat1DLeft : W1p volume unitIntervalDomain 2))⁻¹ •
          (hat1DLeft : W1p volume unitIntervalDomain 2) := by dsimp [hat1DBasis]
    rw [hcoe, unitIntervalStepElliptic.energyNorm_smul, abs_of_pos (inv_pos.mpr hposL),
      inv_mul_cancel₀ hposL.ne']
  · change unitIntervalStepElliptic.energyNorm (hat1DBasis 1 : W1p volume unitIntervalDomain 2) = 1
    have hcoe : (hat1DBasis 1 : W1p volume unitIntervalDomain 2) =
        (unitIntervalStepElliptic.energyNorm (hat1DRight : W1p volume unitIntervalDomain 2))⁻¹ •
          (hat1DRight : W1p volume unitIntervalDomain 2) := by dsimp [hat1DBasis]
    rw [hcoe, unitIntervalStepElliptic.energyNorm_smul, abs_of_pos (inv_pos.mpr hposR),
      inv_mul_cancel₀ hposR.ne']

theorem stiffnessMatrix_hat1DBasis :
    stiffnessMatrix unitIntervalStepElliptic hat1DBasis = 1 := by
  ext i j
  rw [stiffnessMatrix_apply]
  have hoff : unitIntervalStepElliptic.energyForm (hat1DBasis 0 : W1p volume unitIntervalDomain 2)
      (hat1DBasis 1 : W1p volume unitIntervalDomain 2) = 0 := by
    have h0 : (hat1DBasis 0 : W1p volume unitIntervalDomain 2) =
        (unitIntervalStepElliptic.energyNorm (hat1DLeft : W1p volume unitIntervalDomain 2))⁻¹ •
          (hat1DLeft : W1p volume unitIntervalDomain 2) := by dsimp [hat1DBasis]
    have h1 : (hat1DBasis 1 : W1p volume unitIntervalDomain 2) =
        (unitIntervalStepElliptic.energyNorm (hat1DRight : W1p volume unitIntervalDomain 2))⁻¹ •
          (hat1DRight : W1p volume unitIntervalDomain 2) := by dsimp [hat1DBasis]
    rw [h0, h1, unitIntervalStepElliptic.energyForm_smul_left,
      unitIntervalStepElliptic.energyForm_smul_right, energyForm_hat1DLeft_hat1DRight]
    exact mul_eq_zero_of_right _ (mul_zero _)
  fin_cases i <;> fin_cases j
  · change unitIntervalStepElliptic.energyForm (hat1DBasis 0 : W1p volume unitIntervalDomain 2)
        (hat1DBasis 0 : W1p volume unitIntervalDomain 2) = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    simp only [Matrix.one_apply_eq]
    rw [← unitIntervalStepElliptic.energyNorm_sq, energyNorm_hat1DBasis 0, one_pow]
  · change unitIntervalStepElliptic.energyForm (hat1DBasis 0 : W1p volume unitIntervalDomain 2)
        (hat1DBasis 1 : W1p volume unitIntervalDomain 2) = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    simp only [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]; exact hoff
  · change unitIntervalStepElliptic.energyForm (hat1DBasis 1 : W1p volume unitIntervalDomain 2)
        (hat1DBasis 0 : W1p volume unitIntervalDomain 2) = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    simp only [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    rw [unitIntervalStepElliptic.energyForm_symm]; exact hoff
  · change unitIntervalStepElliptic.energyForm (hat1DBasis 1 : W1p volume unitIntervalDomain 2)
        (hat1DBasis 1 : W1p volume unitIntervalDomain 2) = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    simp only [Matrix.one_apply_eq]
    rw [← unitIntervalStepElliptic.energyNorm_sq, energyNorm_hat1DBasis 1, one_pow]

theorem linearIndependent_hat1DBasis : LinearIndependent ℝ hat1DBasis := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hcoe : (∑ i : Fin 2, g i • (hat1DBasis i : W1p volume unitIntervalDomain 2)) = 0 := by
    have hval := congrArg (fun u : W1p0 volume unitIntervalDomain 2 ↦
      (u : W1p volume unitIntervalDomain 2)) hg
    have h1 : ((∑ i : Fin 2, g i • hat1DBasis i : W1p0 volume unitIntervalDomain 2) :
        W1p volume unitIntervalDomain 2) =
        ∑ i : Fin 2, g i • (hat1DBasis i : W1p volume unitIntervalDomain 2) :=
      Submodule.coe_sum (W1p0 volume unitIntervalDomain 2) _ Finset.univ
    exact h1.symm.trans hval
  have hsq := energyNorm_sum_smul_sq_eq_dotProduct unitIntervalStepElliptic hat1DBasis g
  have hzero : unitIntervalStepElliptic.energyNorm
      (∑ i : Fin 2, g i • (hat1DBasis i : W1p volume unitIntervalDomain 2)) = 0 := by
    rw [hcoe]; exact unitIntervalStepElliptic.energyNorm_zero
  rw [hzero, zero_pow (by norm_num), stiffnessMatrix_hat1DBasis, Matrix.one_mulVec] at hsq
  have hsum : g 0 ^ 2 + g 1 ^ 2 = 0 := by
    simpa [Fin.sum_univ_two, dotProduct, sq] using hsq.symm
  intro i; fin_cases i
  · change g 0 = 0; nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
  · change g 1 = 0; nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]

theorem posDef_stiffnessMatrix_hat1DBasis :
    (stiffnessMatrix unitIntervalStepElliptic hat1DBasis).PosDef :=
  stiffnessMatrix_posDef_of_linearIndependent unitIntervalStepElliptic linearIndependent_hat1DBasis

/-- Energy-normalized zero-coarse-average oscillatory hat mode
$\hat{\psi}_{\mathrm{osc}} = \|\phi_{\mathrm{left}} - \phi_{\mathrm{right}}\|_a^{-1}
(\phi_{\mathrm{left}} - \phi_{\mathrm{right}}) \in H^1_0((0, 1))$. -/
noncomputable def hat1DOsc : Fin 1 → W1p0 volume unitIntervalDomain 2 :=
  fun _ ↦ (unitIntervalStepElliptic.energyNorm
    ((hat1DLeft - hat1DRight : W1p0 volume unitIntervalDomain 2) :
      W1p volume unitIntervalDomain 2))⁻¹ • (hat1DLeft - hat1DRight)

private lemma hat1DDiff_ne_zero :
    (hat1DLeft - hat1DRight : W1p0 volume unitIntervalDomain 2) ≠ 0 := by
  let x₀ : EuclideanSpace ℝ (Fin (0 + 1)) := WithLp.toLp 2 (fun _ ↦ (1 / 4 : ℝ))
  have hx₀ : x₀ ∈ unitIntervalDomain := by
    rw [unitIntervalDomain_def, FiniteElement.mem_openBox_iff]
    intro i; fin_cases i; simp [x₀]; norm_num
  have hval : W1p.value ((hat1DLeft - hat1DRight : W1p0 volume unitIntervalDomain 2) :
        W1p volume unitIntervalDomain 2) =ᵐ[volume.restrict unitIntervalDomain]
      fun x ↦ tentFun 0 (1 / 4) 4 x - tentFun 0 (3 / 4) 4 x := by
    have hsub : W1p.value ((hat1DLeft : W1p volume unitIntervalDomain 2) -
          (hat1DRight : W1p volume unitIntervalDomain 2)) =
        W1p.value (hat1DLeft : W1p volume unitIntervalDomain 2) -
          W1p.value (hat1DRight : W1p volume unitIntervalDomain 2) := by
      simp only [← W1p.valueL_apply, map_sub]
    change W1p.value ((hat1DLeft : W1p volume unitIntervalDomain 2) -
      (hat1DRight : W1p volume unitIntervalDomain 2)) =ᵐ[_] _
    rw [hsub]
    filter_upwards [Lp.coeFn_sub (W1p.value (hat1DLeft : W1p volume unitIntervalDomain 2))
      (W1p.value (hat1DRight : W1p volume unitIntervalDomain 2)),
      hat1DLeft_value_ae, hat1DRight_value_ae] with x hs hl hr
    rw [hs, Pi.sub_apply, hl, hr]
  exact w1p0_ne_zero_of_value_ae_eq
    ((lipschitzWith_tentFun 0 (1 / 4) 4 (by norm_num)).continuous.sub
      (lipschitzWith_tentFun 0 (3 / 4) 4 (by norm_num)).continuous) hval hx₀
    (by dsimp [tentFun, x₀]; norm_num)

theorem energyNorm_hat1DOsc (i : Fin 1) :
    unitIntervalStepElliptic.energyNorm (hat1DOsc i : W1p volume unitIntervalDomain 2) = 1 := by
  have hpos : 0 < unitIntervalStepElliptic.energyNorm
      ((hat1DLeft - hat1DRight : W1p0 volume unitIntervalDomain 2) :
        W1p volume unitIntervalDomain 2) :=
    lt_of_le_of_ne (unitIntervalStepElliptic.energyNorm_nonneg _)
      (Ne.symm (mt (unitIntervalStepElliptic.energyNorm_eq_zero_iff _).mp hat1DDiff_ne_zero))
  have hcoe : (hat1DOsc i : W1p volume unitIntervalDomain 2) =
      (unitIntervalStepElliptic.energyNorm
        ((hat1DLeft - hat1DRight : W1p0 volume unitIntervalDomain 2) :
          W1p volume unitIntervalDomain 2))⁻¹ •
        ((hat1DLeft - hat1DRight : W1p0 volume unitIntervalDomain 2) :
          W1p volume unitIntervalDomain 2) := by dsimp [hat1DOsc]
  rw [hcoe, unitIntervalStepElliptic.energyNorm_smul, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

theorem linearIndependent_hat1DOsc : LinearIndependent ℝ hat1DOsc := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hne : hat1DOsc 0 ≠ 0 := fun h0 ↦ by
    have h1 := energyNorm_hat1DOsc 0
    have h0' : (hat1DOsc 0 : W1p volume unitIntervalDomain 2) = 0 :=
      congrArg Subtype.val h0
    rw [h0', unitIntervalStepElliptic.energyNorm_zero] at h1
    exact zero_ne_one h1
  have hsum : g 0 • hat1DOsc 0 = 0 := by simpa using hg
  intro i; fin_cases i; exact (smul_eq_zero.mp hsum).resolve_right hne

theorem l2Proj_hat1DOsc_zero (i : Fin 1) :
    (unitIntervalHierarchy.mesh (0 : Fin 1).castSucc).l2Proj
      (W1p.value (hat1DOsc i : W1p volume unitIntervalDomain 2)) = 0 := by
  rw [CartesianMesh.l2Proj_eq_zero_iff]; intro T
  have hcell : ((unitIntervalHierarchy.mesh (0 : Fin 1).castSucc).cell T :
      Set (EuclideanSpace ℝ (Fin (0 + 1)))) =
      (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
    have hidx : unitIntervalHierarchy.Idx (0 : Fin 1).castSucc = Fin (2 ^ 0) :=
      dyadicUnitIntervalHierarchy_idx 1 (0 : Fin 1).castSucc
    have hcell_heq :
        ((unitIntervalHierarchy.mesh (0 : Fin 1).castSucc).cell T :
          Set (EuclideanSpace ℝ (Fin (0 + 1)))) =
        ((dyadicIntervalMesh 0).cell (cast hidx T) :
          Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
      refine eq_of_heq ?_
      congr 1
    have hcell0 : ((dyadicIntervalMesh 0).cell (cast hidx T) :
        Set (EuclideanSpace ℝ (Fin (0 + 1)))) =
        (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
      have hT0 : cast hidx T = ⟨0, by norm_num⟩ :=
        Fin.ext (by have := (cast hidx T).2; omega)
      rw [hT0, CartesianMesh.cell_def]
      have hlo : (dyadicIntervalMesh 0).lo ⟨0, by norm_num⟩ = 0 := by
        ext j; fin_cases j; simp [dyadicIntervalMesh, dyadicIntervalLo]
      have hhi : (dyadicIntervalMesh 0).hi ⟨0, by norm_num⟩ = 1 := by
        ext j; fin_cases j; simp [dyadicIntervalMesh, dyadicIntervalHi]
      rw [hlo, hhi, unitIntervalDomain_def]
    exact hcell_heq.trans hcell0
  rw [hcell]
  let c : EuclideanSpace ℝ (Fin (0 + 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let refl : EuclideanSpace ℝ (Fin (0 + 1)) ≃ₜ EuclideanSpace ℝ (Fin (0 + 1)) :=
    (Homeomorph.neg _).trans (Homeomorph.addRight c)
  have hmp : MeasurePreserving refl volume volume :=
    (measurePreserving_add_right volume c).comp (Measure.measurePreserving_neg volume)
  have hrefl_apply : ∀ (x : EuclideanSpace ℝ (Fin (0 + 1))) (j : Fin (0 + 1)),
      refl x j = -x j + 1 := by
    intro x j; change (-x + c) j = -x j + 1; simp [c]
  have hpre : refl ⁻¹' (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1)))) =
      (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe, unitIntervalDomain_def,
      FiniteElement.mem_openBox_iff, Pi.zero_apply, Pi.one_apply, hrefl_apply]
    constructor <;> intro hx j <;> have hj := hx j <;> fin_cases j <;> constructor <;> linarith
  have hrefl_eq : (fun x ↦ tentFun 0 (3 / 4) 4 (refl x)) = tentFun 0 (1 / 4) 4 := by
    ext x; dsimp [tentFun]; rw [hrefl_apply]
    have : (-x 0 + (1 : ℝ)) - 3 / 4 = -(x 0 - 1 / 4) := by ring
    rw [this, abs_neg]
  have hint_eq : ∫ x in (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1)))),
        tentFun 0 (3 / 4) 4 x =
      ∫ x in (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 +
        1)))), tentFun 0 (1 / 4) 4 x := by
    have hcov := hmp.setIntegral_preimage_emb refl.measurableEmbedding (tentFun 0 (3 / 4) 4)
      (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1))))
    rw [hpre, hrefl_eq] at hcov; exact hcov.symm
  let α := (unitIntervalStepElliptic.energyNorm
    ((hat1DLeft - hat1DRight : W1p0 volume unitIntervalDomain 2) :
      W1p volume unitIntervalDomain 2))⁻¹
  have hval : W1p.value (hat1DOsc i : W1p volume unitIntervalDomain 2) =ᵐ[
      volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1))))]
      fun x ↦ α * (tentFun 0 (1 / 4) 4 x - tentFun 0 (3 / 4) 4 x) := by
    have hcoe : (hat1DOsc i : W1p volume unitIntervalDomain 2) =
        α • ((hat1DLeft : W1p volume unitIntervalDomain 2) -
          (hat1DRight : W1p volume unitIntervalDomain 2)) := by dsimp [hat1DOsc, α]
    rw [hcoe, ← W1p.valueL_apply, map_smul, map_sub]
    filter_upwards [Lp.coeFn_smul α (W1p.valueL (hat1DLeft : W1p volume unitIntervalDomain 2) -
        W1p.valueL (hat1DRight : W1p volume unitIntervalDomain 2)),
      Lp.coeFn_sub (W1p.valueL (hat1DLeft : W1p volume unitIntervalDomain 2))
        (W1p.valueL (hat1DRight : W1p volume unitIntervalDomain 2)),
      hat1DLeft_value_ae, hat1DRight_value_ae] with x hsm hsb hl hr
    rw [hsm, Pi.smul_apply, hsb, Pi.sub_apply, W1p.valueL_apply, W1p.valueL_apply, hl, hr,
      smul_eq_mul]
  have : IsFiniteMeasure (volume.restrict
      (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1))))) :=
    isFiniteMeasure_restrict_openBox 0 1
  have hintL := integrableOn_openBox_of_continuous (a := (0 : Fin (0 + 1) → ℝ)) (b := 1)
    (lipschitzWith_tentFun (0 : Fin (0 + 1)) (1 / 4) 4 (by norm_num)).continuous
  have hintR := integrableOn_openBox_of_continuous (a := (0 : Fin (0 + 1) → ℝ)) (b := 1)
    (lipschitzWith_tentFun (0 : Fin (0 + 1)) (3 / 4) 4 (by norm_num)).continuous
  rw [← unitIntervalDomain_def] at hintL hintR
  rw [integral_congr_ae hval, integral_const_mul, integral_sub hintL hintR, hint_eq,
    sub_self, mul_zero]

private noncomputable def hat2DFun (x : EuclideanSpace ℝ (Fin (1 + 1))) : ℝ :=
  tentFun 0 (1 / 2) 2 x * tentFun 1 (1 / 2) 2 x

private noncomputable def hat2DDeriv (x : EuclideanSpace ℝ (Fin (1 + 1))) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin (1 + 1))) :=
  tentFun 0 (1 / 2) 2 x • tentDeriv 1 (1 / 2) 2 x +
    tentFun 1 (1 / 2) 2 x • tentDeriv 0 (1 / 2) 2 x

private lemma lipschitzWith_hat2DFun : LipschitzWith 4 hat2DFun := by
  have h1d : ∀ i : Fin (1 + 1), LipschitzWith 2 (tentFun i (1 / 2) 2) :=
    fun i ↦ lipschitzWith_tentFun i (1 / 2) 2 (by norm_num)
  have hle1 : ∀ (i : Fin (1 + 1)) (x : EuclideanSpace ℝ (Fin (1 + 1))),
      |tentFun i (1 / 2) 2 x| ≤ 1 := by
    intro i x; dsimp [tentFun]; rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [abs_nonneg (x i - 1 / 2)])
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  have hsplit : hat2DFun x - hat2DFun y =
      (tentFun 0 (1 / 2) 2 x - tentFun 0 (1 / 2) 2 y) * tentFun 1 (1 / 2) 2 x +
        tentFun 0 (1 / 2) 2 y * (tentFun 1 (1 / 2) 2 x - tentFun 1 (1 / 2) 2 y) := by
    dsimp [hat2DFun]; ring
  have hd0 : |tentFun 0 (1 / 2) 2 x - tentFun 0 (1 / 2) 2 y| ≤ 2 * dist x y := by
    simpa [Real.dist_eq] using (h1d 0).dist_le_mul x y
  have hd1 : |tentFun 1 (1 / 2) 2 x - tentFun 1 (1 / 2) 2 y| ≤ 2 * dist x y := by
    simpa [Real.dist_eq] using (h1d 1).dist_le_mul x y
  calc |hat2DFun x - hat2DFun y|
      ≤ |tentFun 0 (1 / 2) 2 x - tentFun 0 (1 / 2) 2 y| * |tentFun 1 (1 / 2) 2 x| +
          |tentFun 0 (1 / 2) 2 y| * |tentFun 1 (1 / 2) 2 x - tentFun 1 (1 / 2) 2 y| := by
        rw [hsplit]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ |tentFun 0 (1 / 2) 2 x - tentFun 0 (1 / 2) 2 y| * 1 +
          1 * |tentFun 1 (1 / 2) 2 x - tentFun 1 (1 / 2) 2 y| :=
        add_le_add (mul_le_mul_of_nonneg_left (hle1 1 x) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hle1 0 y) (abs_nonneg _))
    _ ≤ ((4 : NNReal) : ℝ) * dist x y := by simp only [NNReal.coe_ofNat]; linarith

private noncomputable def hat2DAux :
    {u : W1p0 volume unitSquareDomainBox 2 //
      W1p.value (u : W1p volume unitSquareDomainBox 2) =ᵐ[volume.restrict unitSquareDomainBox]
        hat2DFun} := by
  have hb : ∀ (i : Fin (1 + 1)) (x : EuclideanSpace ℝ (Fin (1 + 1))),
      0 ≤ tentFun i (1 / 2) 2 x ∧ tentFun i (1 / 2) 2 x ≤ 1 := fun i x ↦ by
    dsimp [tentFun]
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg (x i - 1 / 2)])⟩
  have hcoord_meas : ∀ i : Fin (1 + 1), Measurable (tentFun i (1 / 2) 2) := fun i ↦
    (continuous_const.max (continuous_const.sub (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).abs))).measurable
  have hg_meas : ∀ i : Fin (1 + 1), Measurable (tentDeriv i (1 / 2) 2) := fun i ↦ by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    exact Measurable.ite ((measurableSet_lt measurable_const hp).inter
      (measurableSet_lt hp measurable_const)) measurable_const
      (Measurable.ite ((measurableSet_lt measurable_const hp).inter
        (measurableSet_lt hp measurable_const)) measurable_const measurable_const)
  have hae_der : ∀ᵐ x ∂volume, x ∈ (unitSquareDomainBox : Set (EuclideanSpace ℝ (Fin (1 + 1)))) →
      HasFDerivAt hat2DFun (hat2DDeriv x) x := by
    have hnull : volume ({x : EuclideanSpace ℝ (Fin (1 + 1)) | x 0 = 1 / 2} ∪
        {x : EuclideanSpace ℝ (Fin (1 + 1)) | x 1 = 1 / 2}) = 0 :=
      measure_union_null (volume_coord_eq_zero 0 (1 / 2)) (volume_coord_eq_zero 1 (1 / 2))
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hnull; push Not at hx
    obtain ⟨hxΩ, hnot⟩ := hx
    rw [SetLike.mem_coe, unitSquareDomainBox_def, FiniteElement.mem_openBox_iff] at hxΩ
    by_contra hmid; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hmid
    have hd0 := hasFDerivAt_tentFun 0 (c := 1 / 2) (by norm_num : (0 : ℝ) < 2)
      (by norm_num; exact (hxΩ 0).1.ne') hmid.1 (by norm_num; exact (hxΩ 0).2.ne)
    have hd1 := hasFDerivAt_tentFun 1 (c := 1 / 2) (by norm_num : (0 : ℝ) < 2)
      (by norm_num; exact (hxΩ 1).1.ne') hmid.2 (by norm_num; exact (hxΩ 1).2.ne)
    exact hnot (hd0.mul hd1)
  have hg0 : ∀ x ∈ frontier (unitSquareDomainBox : Set (EuclideanSpace ℝ (Fin (1 + 1)))),
      hat2DFun x = 0 := fun x hx ↦ by
    rw [unitSquareDomainBox_def] at hx
    obtain ⟨i, hi⟩ := exists_coord_eq_endpoint_of_mem_frontier hx
    dsimp [hat2DFun, tentFun]; fin_cases i
    · rcases hi with h0 | h1
      · have h0' : x.ofLp 0 = 0 := by simpa using h0
        rw [h0']; norm_num
      · have h1' : x.ofLp 0 = 1 := by simpa using h1
        rw [h1']; norm_num
    · rcases hi with h0 | h1
      · have h0' : x.ofLp 1 = 0 := by simpa using h0
        rw [h0']; norm_num
      · have h1' : x.ofLp 1 = 1 := by simpa using h1
        rw [h1']; norm_num
  have h1 : {u : W1p0 volume (FiniteElement.openBox (0 : Fin (1 + 1) → ℝ) 1) 2 //
      W1p.value (u : W1p volume (FiniteElement.openBox (0 : Fin (1 + 1) → ℝ) 1) 2) =ᵐ[
        volume.restrict (FiniteElement.openBox (0 : Fin (1 + 1) → ℝ) 1 :
          Set (EuclideanSpace ℝ (Fin (1 + 1))))] hat2DFun ∧
      W1p.gradient (u : W1p volume (FiniteElement.openBox (0 : Fin (1 + 1) → ℝ) 1) 2) =ᵐ[
        volume.restrict (FiniteElement.openBox (0 : Fin (1 + 1) → ℝ) 1 :
          Set (EuclideanSpace ℝ (Fin (1 + 1))))]
        fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (1 + 1)))).symm
          (hat2DDeriv x)} := by
    refine mkW1p0OfLipschitz (0 : Fin (1 + 1) → ℝ) (1 : Fin (1 + 1) → ℝ) lipschitzWith_hat2DFun
      (Mg := 1) (fun x ↦ ?_)
      hat2DDeriv (((hcoord_meas 0).smul (hg_meas 1)).add ((hcoord_meas 1).smul (hg_meas 0)))
      (MD := 4) (fun x ↦ ?_) hae_der hg0
    · dsimp [hat2DFun]; rw [abs_of_nonneg (mul_nonneg (hb 0 x).1 (hb 1 x).1)]
      exact (mul_le_mul_of_nonneg_right (hb 0 x).2 (hb 1 x).1).trans
        (by rw [one_mul]; exact (hb 1 x).2)
    · have hg_norm : ∀ i : Fin (1 + 1), ‖tentDeriv i (1 / 2) 2 x‖ ≤ 2 := fun i ↦ by
        have hp_norm := proj_opNorm_le_one i
        dsimp [tentDeriv]; split_ifs
        · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
        · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]; linarith
        · simp
      dsimp [hat2DDeriv]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hb 0 x).1, Real.norm_of_nonneg (hb 1 x).1]
      linarith [mul_le_mul (hb 0 x).2 (hg_norm 1) (norm_nonneg _) zero_le_one,
        mul_le_mul (hb 1 x).2 (hg_norm 0) (norm_nonneg _) zero_le_one]
  exact ⟨h1.1, h1.2.1⟩

/-- Explicit nonzero 2D bilinear-product hat function
$\phi_{2\mathrm{D}}(x) = \max(0, 1 - 2|x_0 - 1/2|)\max(0, 1 - 2|x_1 - 1/2|) \in
H^1_0((0, 1)^2)$. -/
noncomputable def hat2D : W1p0 volume unitSquareDomainBox 2 := hat2DAux.1

theorem hat2D_ne_zero : hat2D ≠ 0 := by
  let x₀ : EuclideanSpace ℝ (Fin (1 + 1)) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  have hx₀ : x₀ ∈ unitSquareDomainBox := by
    rw [unitSquareDomainBox_def, FiniteElement.mem_openBox_iff]
    intro i; fin_cases i <;> (simp [x₀]; norm_num)
  exact w1p0_ne_zero_of_value_ae_eq lipschitzWith_hat2DFun.continuous hat2DAux.2 hx₀
    (by dsimp [hat2DFun, tentFun, x₀]; norm_num)

/-! ### Joint non-vacuity of the main Galerkin, Riesz, conditioning, SLOD,
  and localization bounds -/

theorem hat1DBasis0_value_ae :
    W1p.value (hat1DBasis 0 : W1p volume unitIntervalDomain 2) =ᵐ[
        volume.restrict unitIntervalDomain]
      fun x ↦ (unitIntervalStepElliptic.energyNorm
        (hat1DLeft : W1p volume unitIntervalDomain 2))⁻¹ * tentFun 0 (1 / 4) 4 x := by
  set a : ℝ := (unitIntervalStepElliptic.energyNorm
    (hat1DLeft : W1p volume unitIntervalDomain 2))⁻¹
  have hcoe : (hat1DBasis 0 : W1p volume unitIntervalDomain 2) =
      a • (hat1DLeft : W1p volume unitIntervalDomain 2) := by dsimp [hat1DBasis, a]
  have hval : W1p.value (hat1DBasis 0 : W1p volume unitIntervalDomain 2) =
      a • W1p.value (hat1DLeft : W1p volume unitIntervalDomain 2) := by
    rw [hcoe, ← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  rw [hval]
  refine (Lp.coeFn_smul a (W1p.value (hat1DLeft : W1p volume unitIntervalDomain 2))).trans ?_
  filter_upwards [hat1DLeft_value_ae] with x hl
  change a * _ = a * _
  exact congrArg (a * ·) hl

theorem hat1DBasis1_value_ae :
    W1p.value (hat1DBasis 1 : W1p volume unitIntervalDomain 2) =ᵐ[
        volume.restrict unitIntervalDomain]
      fun x ↦ (unitIntervalStepElliptic.energyNorm
        (hat1DRight : W1p volume unitIntervalDomain 2))⁻¹ * tentFun 0 (3 / 4) 4 x := by
  set a : ℝ := (unitIntervalStepElliptic.energyNorm
    (hat1DRight : W1p volume unitIntervalDomain 2))⁻¹
  have hcoe : (hat1DBasis 1 : W1p volume unitIntervalDomain 2) =
      a • (hat1DRight : W1p volume unitIntervalDomain 2) := by dsimp [hat1DBasis, a]
  have hval : W1p.value (hat1DBasis 1 : W1p volume unitIntervalDomain 2) =
      a • W1p.value (hat1DRight : W1p volume unitIntervalDomain 2) := by
    rw [hcoe, ← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  rw [hval]
  refine (Lp.coeFn_smul a (W1p.value (hat1DRight : W1p volume unitIntervalDomain 2))).trans ?_
  filter_upwards [hat1DRight_value_ae] with x hr
  change a * _ = a * _
  exact congrArg (a * ·) hr

theorem hat1DBasis0_value_ne_zero :
    W1p.value (hat1DBasis 0 : W1p volume unitIntervalDomain 2) ≠ 0 := by
  let x₀ : EuclideanSpace ℝ (Fin (0 + 1)) := WithLp.toLp 2 (fun _ ↦ (1 / 4 : ℝ))
  have hx₀ : x₀ ∈ unitIntervalDomain := by
    rw [unitIntervalDomain_def, FiniteElement.mem_openBox_iff]
    intro i; fin_cases i; simp [x₀]; norm_num
  have hposL : 0 < unitIntervalStepElliptic.energyNorm
      (hat1DLeft : W1p volume unitIntervalDomain 2) :=
    lt_of_le_of_ne (unitIntervalStepElliptic.energyNorm_nonneg _)
      (Ne.symm (mt (unitIntervalStepElliptic.energyNorm_eq_zero_iff hat1DLeft).mp
        hat1DLeft_ne_zero))
  refine value_ne_zero_of_ae_eq
    (continuous_const.mul (lipschitzWith_tentFun 0 (1 / 4) 4 (by norm_num)).continuous)
    hat1DBasis0_value_ae hx₀ ?_
  exact (mul_pos (inv_pos.mpr hposL) (by dsimp [tentFun, x₀]; norm_num)).ne'

/-- Joint non-vacuity witness on $\Omega = (0, 1)$ with rough piecewise-constant diffusion:
the two-function hat basis and zero-coarse-average oscillatory mode simultaneously satisfy
the hypotheses of Céa's lemma, the Riesz basis inequality, positive-definiteness of the
stiffness matrix, and the mesh-independent $L^2$ condition-number bound. -/
theorem unitInterval_galerkin_riesz_cond_nonvacuous :
    let E := unitIntervalStepElliptic
    let ℋ := unitIntervalHierarchy
    let W : Submodule ℝ (W1p volume E.domain 2) :=
      Submodule.span ℝ (Set.range fun i : Fin 2 ↦ (hat1DBasis i : W1p volume E.domain 2))
    let hW : W ≤ W1p0 volume E.domain 2 := span_basis_le_w1p0 hat1DBasis
    let hW_cl : IsClosed (W : Set (W1p volume E.domain 2)) := isClosed_span_basis hat1DBasis
    let f : Lp ℝ 2 (volume.restrict E.domSet) :=
      W1p.value (hat1DBasis 0 : W1p volume E.domain 2)
    E.galerkinSolOp W hW hW_cl f ≠ 0 ∧
      E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
        (E.galerkinSolOp W hW hW_cl f).1) ≤
        E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
          (hat1DBasis 0 : W1p volume E.domain 2)) ∧
      (stiffnessMatrix E hat1DBasis).PosDef ∧
      (∀ i : Fin 1, (ℋ.mesh (0 : Fin 1).castSucc).l2Proj
        (W1p.value (hat1DOsc i : W1p volume E.domain 2)) = 0) ∧
      (stiffnessMatrix E hat1DOsc).PosDef := by
  dsimp only
  let W : Submodule ℝ (W1p volume unitIntervalDomain 2) :=
    Submodule.span ℝ (Set.range fun i : Fin 2 ↦ (hat1DBasis i : W1p volume unitIntervalDomain 2))
  let hW : W ≤ W1p0 volume unitIntervalDomain 2 := span_basis_le_w1p0 hat1DBasis
  let hW_cl : IsClosed (W : Set (W1p volume unitIntervalDomain 2)) := isClosed_span_basis hat1DBasis
  let f : Lp ℝ 2 (volume.restrict unitIntervalStepElliptic.domSet) :=
    W1p.value (hat1DBasis 0 : W1p volume unitIntervalDomain 2)
  have hgal_ne : unitIntervalStepElliptic.galerkinSolOp W hW hW_cl f ≠ 0 := fun h0 ↦ by
    have heq := unitIntervalStepElliptic.energyForm_galerkinSolOp_eq W hW hW_cl f
      (v := (hat1DBasis 0 : W1p volume unitIntervalDomain 2)) (Submodule.subset_span ⟨0, rfl⟩)
    rw [h0, Submodule.coe_zero, unitIntervalStepElliptic.energyForm_zero_left,
      real_inner_self_eq_norm_sq] at heq
    exact hat1DBasis0_value_ne_zero (norm_eq_zero.mp (sq_eq_zero_iff.mp heq.symm))
  exact ⟨hgal_ne,
    unitIntervalStepElliptic.cea_energyNorm_le W hW hW_cl f (Submodule.subset_span ⟨0, rfl⟩),
    posDef_stiffnessMatrix_hat1DBasis, l2Proj_hat1DOsc_zero,
    stiffnessMatrix_posDef_of_linearIndependent unitIntervalStepElliptic
      linearIndependent_hat1DOsc⟩

private lemma l2Proj_valueL_smul_lodNormalized {n : ℕ} {H : ℝ} {ι : Type}
    [Fintype ι] [DecidableEq ι] (E : EllipticCoefficient n) (M : CartesianMesh E.domain H ι)
    (S : ι → Finset ι) (hmem : ∀ T, T ∈ S T)
    (Vtilde : ∀ T, Submodule ℝ (W1p volume (M.patchDomain (S T)) 2))
    (hclosed : ∀ T, IsClosed (Vtilde T : Set (W1p volume (M.patchDomain (S T)) 2)))
    (hD : ∀ T, (lodSchurMatrix E M (S T) (Vtilde T) (hclosed T)).PosDef) (r : ℝ) (T : ι) :
    M.l2Proj (W1p.valueL (r • (lodNormalized E M S hmem Vtilde hclosed T :
      W1p volume E.domain 2))) =
    (r * (E.energyNorm (slodUnnorm E M (S T) (Vtilde T) (hclosed T)
      ⟨T, hmem T⟩ 0 : W1p volume E.domain 2))⁻¹) • M.cellIndicator T := by
  have hcoeT : (lodNormalized E M S hmem Vtilde hclosed T : W1p volume E.domain 2) =
      (E.energyNorm (slodUnnorm E M (S T) (Vtilde T) (hclosed T)
        ⟨T, hmem T⟩ 0 : W1p volume E.domain 2))⁻¹ •
      (slodUnnorm E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩ 0 : W1p volume E.domain 2) :=
    (congrArg Subtype.val (lodNormalized_def E M S hmem Vtilde hclosed T)).trans
      (coe_slodNormalized E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩ 0)
  have hproj0 : M.l2Proj (W1p.value (slodUnnorm E M (S T) (Vtilde T) (hclosed T)
      ⟨T, hmem T⟩ 0 : W1p volume E.domain 2)) = M.cellIndicator T := by
    rw [l2Proj_slodUnnorm E M (S T) (Vtilde T) (hclosed T) (hD T) ⟨T, hmem T⟩ 0]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  have h1 : W1p.valueL (r • (lodNormalized E M S hmem Vtilde hclosed T :
      W1p volume E.domain 2)) =
      r • ((E.energyNorm (slodUnnorm E M (S T) (Vtilde T) (hclosed T)
        ⟨T, hmem T⟩ 0 : W1p volume E.domain 2))⁻¹ •
        W1p.value (slodUnnorm E M (S T) (Vtilde T) (hclosed T)
          ⟨T, hmem T⟩ 0 : W1p volume E.domain 2)) := by
    refine (W1p.valueL.map_smul r _).trans (congrArg (r • ·) ?_)
    exact ((congrArg W1p.valueL hcoeT).trans (W1p.valueL.map_smul _ _)).trans
      (congrArg (_ • ·) (W1p.valueL_apply _))
  exact (congrArg M.l2Proj h1).trans <|
    (M.l2Proj_smul r _).trans <|
      (congrArg (r • ·) ((M.l2Proj_smul _ _).trans (congrArg (_ • ·) hproj0))).trans
        (smul_smul r _ _)

private lemma linearIndependent_lodNormalized_of_schur_posDef {n : ℕ} {H : ℝ} {ι : Type}
    [Fintype ι] [DecidableEq ι] (E : EllipticCoefficient n) (M : CartesianMesh E.domain H ι)
    (S : ι → Finset ι) (hmem : ∀ T, T ∈ S T)
    (Vtilde : ∀ T, Submodule ℝ (W1p volume (M.patchDomain (S T)) 2))
    (hclosed : ∀ T, IsClosed (Vtilde T : Set (W1p volume (M.patchDomain (S T)) 2)))
    (hD : ∀ T, (lodSchurMatrix E M (S T) (Vtilde T) (hclosed T)).PosDef) :
    LinearIndependent ℝ (lodNormalized E M S hmem Vtilde hclosed) := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  have hproj_sum : M.l2Proj (W1p.value
      ((∑ T, a T • lodNormalized E M S hmem Vtilde hclosed T :
        W1p0 volume E.domain 2) : W1p volume E.domain 2)) = 0 := by
    rw [ha, Submodule.coe_zero, ← W1p.valueL_apply, map_zero, M.l2Proj_zero]
  have hcoe_sum : ((∑ T, a T • lodNormalized E M S hmem Vtilde hclosed T :
        W1p0 volume E.domain 2) : W1p volume E.domain 2) =
      ∑ T, a T • (lodNormalized E M S hmem Vtilde hclosed T : W1p volume E.domain 2) :=
    Submodule.coe_sum (W1p0 volume E.domain 2) _ Finset.univ
  rw [hcoe_sum, ← W1p.valueL_apply, map_sum, M.l2Proj_sum] at hproj_sum
  have hsum_eq :
      (∑ T : ι, M.l2Proj (W1p.valueL (a T • (lodNormalized E M S hmem Vtilde hclosed T :
        W1p volume E.domain 2)))) =
      ∑ T : ι, (a T * (E.energyNorm (slodUnnorm E M (S T) (Vtilde T) (hclosed T)
        ⟨T, hmem T⟩ 0 : W1p volume E.domain 2))⁻¹) • M.cellIndicator T :=
    Finset.sum_congr rfl fun T _ ↦
      l2Proj_valueL_smul_lodNormalized E M S hmem Vtilde hclosed hD (a T) T
  rw [hsum_eq] at hproj_sum
  have hcoord := Fintype.linearIndependent_iff.mp M.linearIndependent_cellIndicator _ hproj_sum
  intro T
  have hpos := energyNorm_slodUnnorm_pos E M (S T) (Vtilde T) (hclosed T) (hD T) ⟨T, hmem T⟩ 0
  exact (mul_eq_zero.mp (hcoord T)).resolve_right (inv_ne_zero hpos.ne')

/-- Positive-definiteness of the singleton-patch LOD Schur matrix on every cell of
`unitIntervalHierarchy` at level $\ell \in \{0, 1\}$. -/
theorem dyadicInterval_lodSchurMatrix_posDef (ℓ : Fin 2)
    (T : unitIntervalHierarchy.Idx ℓ) :
    (lodSchurMatrix unitIntervalStepElliptic (unitIntervalHierarchy.mesh ℓ) {T} ⊤
      isClosed_univ).PosDef := by
  let E := unitIntervalStepElliptic
  let M := unitIntervalHierarchy.mesh ℓ
  let H : ℝ := 1 / (2 : ℝ) ^ (ℓ : ℕ)
  have hH_pos : 0 < H := by positivity
  have hside : M.hi T 0 - M.lo T 0 = H := M.side_eq T 0
  let c₀ : EuclideanSpace ℝ (Fin (0 + 1)) := WithLp.toLp 2 (fun _ ↦ (M.lo T 0 + M.hi T 0) / 2)
  let b : ContDiffBump c₀ := ⟨H / 8, H / 4, by positivity, by linarith⟩
  have hball_cell : ∀ r ≤ H / 4, Metric.closedBall c₀ r ⊆
      (M.cell T : Set (EuclideanSpace ℝ (Fin (0 + 1)))) := fun r hr x hx ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hcoord : |x 0 - c₀ 0| ≤ r :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (0 + 1))).le_opNorm (x - c₀)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (proj_opNorm_le_one 0))).trans hx
    rw [SetLike.mem_coe, CartesianMesh.cell_def, FiniteElement.mem_openBox_iff]
    intro i; fin_cases i; dsimp [c₀] at hcoord; rw [abs_le] at hcoord
    change M.lo T 0 < x.ofLp 0 ∧ x.ofLp 0 < M.hi T 0
    constructor <;> linarith
  rw [lodSchurMatrix_posDef_iff]; intro d hd
  let ω := M.patchDomain ({T} : Finset (unitIntervalHierarchy.Idx ℓ))
  have hcell_le : M.cell T ≤ ω := M.cell_le_patchDomain (Finset.mem_singleton_self T)
  let φ : 𝓓(ω, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport,
    (b.tsupport_eq ▸ hball_cell (H / 4) le_rfl).trans (SetLike.coe_subset_coe.mpr hcell_le)⟩
  let v : W1p volume ω 2 := W1p.ofTestFunctionₗ volume ω 2 φ
  have hd_T := hd v (by rw [localZeroSpace_def]; exact ⟨Submodule.mem_top,
    W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩)
  rw [Finset.sum_eq_single ⟨T, Finset.mem_singleton_self T⟩
    (fun K _ hne ↦ absurd (Subtype.ext (Finset.mem_singleton.mp K.2)) hne)
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)] at hd_T
  have : IsFiniteMeasure (volume.restrict (M.cell T : Set (EuclideanSpace ℝ (Fin (0 + 1))))) :=
    M.isFiniteMeasure_cell T
  have hv_ae : W1p.value v =ᵐ[volume.restrict (M.cell T : Set (EuclideanSpace ℝ (Fin (0 + 1))))]
      (b : EuclideanSpace ℝ (Fin (0 + 1)) → ℝ) :=
    (W1p.value_ofTestFunctionₗ_ae φ).filter_mono (MeasureTheory.ae_mono
      (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hcell_le)))
  have hb_int : IntegrableOn (b : EuclideanSpace ℝ (Fin (0 + 1)) → ℝ)
      (M.cell T : Set (EuclideanSpace ℝ (Fin (0 + 1)))) volume := by
    rw [CartesianMesh.cell_def]; exact integrableOn_openBox_of_continuous b.continuous
  have hball_int : ∫ x in Metric.closedBall c₀ (H / 8),
      (b : EuclideanSpace ℝ (Fin (0 + 1)) → ℝ) x = volume.real (Metric.closedBall c₀ (H / 8)) := by
    rw [setIntegral_congr_fun measurableSet_closedBall (fun _ hx ↦ b.one_of_mem_closedBall hx),
      setIntegral_const, smul_eq_mul, mul_one]
  have hpos_ball : 0 < volume.real (Metric.closedBall c₀ (H / 8)) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨lt_of_lt_of_le (Metric.measure_ball_pos volume c₀ (by positivity))
      (measure_mono Metric.ball_subset_closedBall),
      (ProperSpace.isCompact_closedBall c₀ (H / 8)).measure_lt_top⟩
  have hpos_int : 0 < ∫ x in (M.cell T : Set (EuclideanSpace ℝ (Fin (0 + 1)))),
      W1p.value v x := by
    rw [integral_congr_ae hv_ae]
    exact hpos_ball.trans_le (hball_int ▸ setIntegral_mono_set hb_int
      (Filter.Eventually.of_forall fun _ ↦ b.nonneg)
      (Filter.Eventually.of_forall (hball_cell (H / 8) (by linarith))))
  ext ⟨K, hK⟩; obtain rfl := Finset.mem_singleton.mp hK
  exact (mul_eq_zero.mp hd_T).resolve_right hpos_int.ne'

/-- Joint non-vacuity witness on $\Omega = (0, 1)$ at mesh level $\ell = 1$ ($2$ fine elements):
the local LOD Schur complement matrix $\mathcal{D}$, saddle-point elimination, global LOD stiffness
matrix, and localization conormal-derivative estimate are simultaneously inhabited on genuine
Sobolev spaces. -/
theorem unitInterval_slod_saddlePoint_and_localization_nonvacuous :
    let E := unitIntervalStepElliptic
    let M := unitIntervalHierarchy.mesh 1
    let S : unitIntervalHierarchy.Idx 1 → Finset (unitIntervalHierarchy.Idx 1) := fun T ↦ {T}
    let hmem : ∀ T, T ∈ S T := fun T ↦ Finset.mem_singleton_self T
    let Vtilde : ∀ T, Submodule ℝ (W1p volume (M.patchDomain (S T)) 2) := fun _ ↦ ⊤
    let hclosed : ∀ T, IsClosed (Vtilde T : Set (W1p volume (M.patchDomain (S T)) 2)) :=
      fun _ ↦ isClosed_univ
    (∀ T, (lodSchurMatrix E M (S T) (Vtilde T) (hclosed T)).PosDef) ∧
      (∀ T, ∃! p : localZeroSpace (Vtilde T) × ({K // K ∈ S T} → ℝ),
        IsLODSaddlePointSol E M (S T) (Vtilde T) ⟨T, hmem T⟩ p.1 p.2) ∧
      (lodStiffness E M S hmem Vtilde hclosed).PosDef ∧
      (∀ T₀ : unitIntervalHierarchy.Idx 1,
        ∀ g : Lp ℝ 2 (volume.restrict (M.patchDomain (S T₀) :
            Set (EuclideanSpace ℝ (Fin (0 + 1))))),
        let _instS :
            SeminormedAddCommGroup (TraceSpace (M.patchDomain (S T₀)) (Vtilde T₀)) :=
          inferInstance
        let _instN :
            NormedSpace ℝ (TraceSpace (M.patchDomain (S T₀)) (Vtilde T₀)) :=
          inferInstance
        E.energyNorm
          (((E.extendW1p0 (M.patchDomain_le_dom (S T₀))
              (E.localSolW1p0 (M.patchDomain_le_dom (S T₀)) (Vtilde T₀)
                (hclosed T₀) g) :
              W1p0 volume E.domain 2) : W1p volume E.domain 2) -
            (E.galerkinSolOp (W1p0 volume E.domain 2) le_rfl
              (w1p0Submodule volume E.domain 2).isClosed
              (E.extendL2 (M.patchDomain_le_dom (S T₀)) g)).1) ≤
          ((1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha) *
            ‖E.conormalFunctional (M.patchDomain_le_dom (S T₀)) (Vtilde T₀)
              (hclosed T₀) g‖) := by
  dsimp only
  let E := unitIntervalStepElliptic
  let M := unitIntervalHierarchy.mesh 1
  let S : unitIntervalHierarchy.Idx 1 → Finset (unitIntervalHierarchy.Idx 1) := fun T ↦ {T}
  let hmem : ∀ T, T ∈ S T := fun T ↦ Finset.mem_singleton_self T
  let Vtilde : ∀ T, Submodule ℝ (W1p volume (M.patchDomain (S T)) 2) := fun _ ↦ ⊤
  let hclosed : ∀ T, IsClosed (Vtilde T : Set (W1p volume (M.patchDomain (S T)) 2)) :=
    fun _ ↦ isClosed_univ
  have hD : ∀ T, (lodSchurMatrix E M (S T) (Vtilde T) (hclosed T)).PosDef :=
    dyadicInterval_lodSchurMatrix_posDef 1
  have hlin_lod : LinearIndependent ℝ (lodNormalized E M S hmem Vtilde hclosed) :=
    linearIndependent_lodNormalized_of_schur_posDef E M S hmem Vtilde hclosed hD
  refine ⟨hD, fun T ↦ existsUnique_isLODSaddlePointSol E M (S T) (Vtilde T) (hclosed T)
    (hD T) ⟨T, hmem T⟩, ?_, fun T₀ g ↦ ?_⟩
  · rw [lodStiffness_def]; exact stiffnessMatrix_posDef_of_linearIndependent E hlin_lod
  · exact localization_error_bound_conormalDer E (M.patchDomain_le_dom (S T₀))
      (W1p0 volume E.domain 2) le_rfl (w1p0Submodule volume E.domain 2).isClosed
      (Vtilde T₀) (hclosed T₀) (fun _ _ ↦ Submodule.mem_top)
      (fun u hu ↦ (E.extendW1p0 (M.patchDomain_le_dom (S T₀))
        ⟨u, localZeroSpace_le_right _ hu⟩).2) g

/-- Strict positivity of $\lambda_{\min}(\hat{\mathbf{P}}^T \hat{\mathbf{P}})$ for the
zero-coarse-average oscillatory hat mode `hat1DOsc` on `unitIntervalHierarchy` at level $1$,
establishing non-vacuity of `l2CondNumber_stiffnessMatrix_le_of_l2Proj_eq_zero` (Theorem 3.8). -/
theorem hat1DOsc_projMatrix_minEigenvalue_pos :
    0 < (transpose_mul_self_isHermitian
      (scaledProjMatrix unitIntervalHierarchy 1 hat1DOsc)).minEigenvalue := by
  let P := scaledProjMatrix unitIntervalHierarchy 1 hat1DOsc
  let T₀ : unitIntervalHierarchy.Idx 1 :=
    cast (dyadicUnitIntervalHierarchy_idx 1 1).symm (0 : Fin (2 ^ 1))
  have hcell_eq : ((unitIntervalHierarchy.mesh 1).cell T₀ :
      Set (EuclideanSpace ℝ (Fin (0 + 1)))) =
      ((dyadicIntervalMesh 1).cell (0 : Fin 2) : Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
    refine congrArg (fun (U : Opens (EuclideanSpace ℝ (Fin (0 + 1)))) ↦
      (U : Set (EuclideanSpace ℝ (Fin (0 + 1))))) ?_
    refine eq_of_heq ?_; congr 1
  have hbox0 : ((unitIntervalHierarchy.mesh 1).cell T₀ :
      Set (EuclideanSpace ℝ (Fin (0 + 1)))) =
      (FiniteElement.openBox (0 : Fin 1 → ℝ) (fun _ ↦ (1 / 2 : ℝ)) :
        Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
    rw [hcell_eq, dyadicIntervalMesh_cell]; congr 1; ext i; simp
  have hle_dom : (unitIntervalHierarchy.mesh 1).cell T₀ ≤ unitIntervalDomain :=
    (unitIntervalHierarchy.mesh 1).cell_le_dom T₀
  let α := (unitIntervalStepElliptic.energyNorm
    ((hat1DLeft - hat1DRight : W1p0 volume unitIntervalDomain 2) :
      W1p volume unitIntervalDomain 2))⁻¹
  have hα_pos : 0 < α := inv_pos.mpr <| lt_of_le_of_ne
    (unitIntervalStepElliptic.energyNorm_nonneg _)
    (Ne.symm (mt (unitIntervalStepElliptic.energyNorm_eq_zero_iff _).mp hat1DDiff_ne_zero))
  have hval_ae : W1p.value (hat1DOsc 0 : W1p volume unitIntervalDomain 2) =ᵐ[
      volume.restrict ((unitIntervalHierarchy.mesh 1).cell T₀ :
        Set (EuclideanSpace ℝ (Fin (0 + 1))))] fun x ↦ α * tentFun 0 (1 / 4) 4 x := by
    have hcoe : (hat1DOsc 0 : W1p volume unitIntervalDomain 2) =
        α • ((hat1DLeft : W1p volume unitIntervalDomain 2) -
          (hat1DRight : W1p volume unitIntervalDomain 2)) := by dsimp [hat1DOsc, α]
    have h1 : W1p.value (hat1DOsc 0 : W1p volume unitIntervalDomain 2) =ᵐ[
        volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin (0 + 1))))]
        fun x ↦ α * (tentFun 0 (1 / 4) 4 x - tentFun 0 (3 / 4) 4 x) := by
      rw [hcoe, ← W1p.valueL_apply, map_smul, map_sub]
      filter_upwards [Lp.coeFn_smul α (W1p.valueL (hat1DLeft : W1p volume unitIntervalDomain 2) -
          W1p.valueL (hat1DRight : W1p volume unitIntervalDomain 2)),
        Lp.coeFn_sub (W1p.valueL (hat1DLeft : W1p volume unitIntervalDomain 2))
          (W1p.valueL (hat1DRight : W1p volume unitIntervalDomain 2)),
        hat1DLeft_value_ae, hat1DRight_value_ae] with x hsm hsb hl hr
      rw [hsm, Pi.smul_apply, hsb, Pi.sub_apply, W1p.valueL_apply, W1p.valueL_apply, hl, hr,
        smul_eq_mul]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hle_dom) h1,
      ae_restrict_mem ((unitIntervalHierarchy.mesh 1).cell T₀).isOpen.measurableSet] with x hx hxT
    rw [hbox0, SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hxT
    have h0R : tentFun 0 (3 / 4) 4 x = 0 := by
      have hxlt : x 0 < 1 / 2 := (hxT 0).2
      dsimp [tentFun]; rw [abs_of_neg (by linarith)]; exact max_eq_left (by linarith)
    rw [hx, h0R, sub_zero]
  let c₀ : EuclideanSpace ℝ (Fin (0 + 1)) := WithLp.toLp 2 (fun _ ↦ (1 / 4 : ℝ))
  have hball_sub : Metric.closedBall c₀ (1 / 8) ⊆
      ((unitIntervalHierarchy.mesh 1).cell T₀ : Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
    intro x hx; rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hcoord : |x 0 - 1 / 4| ≤ 1 / 8 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (0 + 1))).le_opNorm (x - c₀)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (proj_opNorm_le_one 0))).trans hx
    rw [hbox0, SetLike.mem_coe, FiniteElement.mem_openBox_iff]
    intro i; fin_cases i; rw [abs_le] at hcoord; simp only [Pi.zero_apply]
    change 0 < x.ofLp 0 ∧ x.ofLp 0 < 1 / 2
    constructor <;> linarith
  have : IsFiniteMeasure (volume.restrict
      ((unitIntervalHierarchy.mesh 1).cell T₀ : Set (EuclideanSpace ℝ (Fin (0 + 1))))) :=
    (unitIntervalHierarchy.mesh 1).isFiniteMeasure_cell T₀
  have hint_ball : IntegrableOn (fun x ↦ α * tentFun 0 (1 / 4) 4 x)
      ((unitIntervalHierarchy.mesh 1).cell T₀ : Set (EuclideanSpace ℝ (Fin (0 + 1)))) volume := by
    rw [hbox0]
    exact integrableOn_openBox_of_continuous
      (continuous_const.mul (lipschitzWith_tentFun 0 (1 / 4) 4 (by norm_num)).continuous)
  have hpos_ball : 0 < ∫ x in Metric.closedBall c₀ (1 / 8), α * tentFun 0 (1 / 4) 4 x := by
    have hge : ∀ x ∈ Metric.closedBall c₀ (1 / 8), (α / 2) ≤ α * tentFun 0 (1 / 4) 4 x := by
      intro x hx; rw [Metric.mem_closedBall, dist_eq_norm] at hx
      have hcoord : |x 0 - 1 / 4| ≤ 1 / 8 :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (0 + 1))).le_opNorm (x - c₀)).trans
          (mul_le_of_le_one_left (norm_nonneg _) (proj_opNorm_le_one 0))).trans hx
      have htent : (1 / 2 : ℝ) ≤ tentFun 0 (1 / 4) 4 x := by
        dsimp [tentFun]; exact le_max_of_le_right (by linarith)
      linarith [mul_le_mul_of_nonneg_left htent hα_pos.le]
    have hvol : 0 < volume.real (Metric.closedBall c₀ (1 / 8)) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨lt_of_lt_of_le (Metric.measure_ball_pos volume c₀ (by norm_num))
        (measure_mono Metric.ball_subset_closedBall),
        (ProperSpace.isCompact_closedBall c₀ (1 / 8)).measure_lt_top⟩
    have hconst_pos : 0 < ∫ _ in Metric.closedBall c₀ (1 / 8), (α / 2) := by
      rw [setIntegral_const, smul_eq_mul]; positivity
    exact hconst_pos.trans_le (setIntegral_mono_on
      (integrableOn_const (hs := (ProperSpace.isCompact_closedBall c₀ (1 / 8)).measure_lt_top.ne))
      (hint_ball.mono_set hball_sub) measurableSet_closedBall hge)
  have hpos_int : 0 < ∫ x in ((unitIntervalHierarchy.mesh 1).cell T₀ :
      Set (EuclideanSpace ℝ (Fin (0 + 1)))),
      W1p.value (hat1DOsc 0 : W1p volume unitIntervalDomain 2) x := by
    rw [integral_congr_ae hval_ae]
    exact hpos_ball.trans_le (setIntegral_mono_set hint_ball
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hα_pos.le (tentFun_nonneg _ _ _ _))
      (Filter.Eventually.of_forall hball_sub))
  have hP_pos : 0 < P T₀ 0 := by
    dsimp [P]; rw [scaledProjMatrix_apply, projMatrix_apply, setAverage_eq, smul_eq_mul]
    have hH : 0 < unitIntervalHierarchy.meshSize 1 := unitIntervalHierarchy.meshSize_pos 1
    have hV : 0 < volume.real ((unitIntervalHierarchy.mesh 1).cell T₀ :
        Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
      rw [(unitIntervalHierarchy.mesh 1).volume_real_cell T₀]
      exact pow_pos (unitIntervalHierarchy.mesh 1).meshSize_pos 1
    exact mul_pos (Real.rpow_pos_of_pos hH _) (mul_pos (inv_pos.mpr hV) hpos_int)
  have hM00_pos : 0 < (Pᵀ * P) 0 0 := by
    rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply]
    exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨T₀, Finset.mem_univ T₀, mul_self_pos.mpr hP_pos.ne'⟩
  have hpd : (Pᵀ * P).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨transpose_mul_self_isHermitian P, fun c hc ↦ ?_⟩
    have hc0 : c 0 ≠ 0 := fun h0 ↦ hc (funext fun i ↦ by fin_cases i; exact h0)
    have hquad : c ⬝ᵥ (Pᵀ * P) *ᵥ c = (Pᵀ * P) 0 0 * (c 0) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one]; ring
    rw [star_trivial, hquad]; exact mul_pos hM00_pos (sq_pos_of_ne_zero hc0)
  exact (transpose_mul_self_isHermitian P).posDef_iff_minEigenvalue_pos.mp hpd

end Papers.arxiv_2407_18671
