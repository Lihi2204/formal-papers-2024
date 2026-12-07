module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younes Belkouchi, Jean-Christophe Pesquet,
   Audrey Repetti, Hugues Talbot, "Learning truly monotone operators with applications to
   nonlinear inverse problems", arXiv:2404.00390 (v2), https://arxiv.org/abs/2404.00390v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.TsengArmijo
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Papers.arxiv_2404_00390.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tseng's Forward–Backward–Forward Algorithm and Convergence Analysis

Formalization of Section 2 (Tseng's algorithms for monotone inclusion problems) and Section 1
variational-analysis bridges for Belkouchi, Pesquet, Repetti, and Talbot, *Learning truly monotone
operators with applications to nonlinear inverse problems* (`arXiv:2404.00390v2`), under standard
Lean axioms.

## Main declarations

- Indicator, normal cone, subdifferential, and proximal operator bridges:
  `Papers.arxiv_2404_00390.subdifferential_charIndicator_eq_convexNormalCone`,
  `Papers.arxiv_2404_00390.proximalOp_charIndicator_eq_nearestPointProj`,
  `Papers.arxiv_2404_00390.subdifferential_coe_eq_singleton_gradient`,
  `Papers.arxiv_2404_00390.isMonotoneOperatorOn_gradient`,
  `Papers.arxiv_2404_00390.isMainInclusionSol_iff_isTsengInclusionSol`,
  `Papers.arxiv_2404_00390.isProjectedFBFSeq_iff_isTsengFBFSeq`.
- Maximal monotonicity and local boundedness of the minimal-norm selection:
  `Papers.arxiv_2404_00390.exists_isMaximalMonotone_extension_and_opAdd_eq`,
  `Papers.arxiv_2404_00390.opAdd_ofFun_subdifferential_convexNormalCone_eq`,
  `Papers.arxiv_2404_00390.isMaximalMonotone_mainInclusion_op`,
  `Papers.arxiv_2404_00390.isMaximalMonotone_mainInclusion_op_ofFun`,
  `Papers.arxiv_2404_00390.minimalNorm`,
  `Papers.arxiv_2404_00390.minimalNorm_le_norm_of_mem_convexNormalCone`,
  `Papers.arxiv_2404_00390.locallyBounded_minimalNorm_opAdd_convexNormalCone`.
- Convergence theorems and non-vacuity witness:
  `Papers.arxiv_2404_00390.tendsto_of_isTsengFBFSeq_armijo_euclidean`,
  `Papers.arxiv_2404_00390.tendsto_of_isProjectedFBFSeq_armijo`,
  `Papers.arxiv_2404_00390.exists_nontrivial_projectedFBF_witness`.

## Source correspondence

Corresponds to `arXiv:2404.00390v2` (`main_learning_monotone.tex`):
- Section 1 Notation (lines 443–455): `subdifferential_charIndicator_eq_convexNormalCone`,
  `proximalOp_charIndicator_eq_nearestPointProj`, `subdifferential_coe_eq_singleton_gradient`,
  `isMonotoneOperatorOn_gradient`.
- Section 2.1:
  `tendsto_of_isTsengFBFSeq_armijo_euclidean`.
- Section 2.2 (`\label{a:FBF}`, `\eqref{e:defvarphi}`, eq. (2.6)):
  `isMainInclusionSol_iff_isTsengInclusionSol`, `isProjectedFBFSeq_iff_isTsengFBFSeq`,
  `exists_isMaximalMonotone_extension_and_opAdd_eq`, `isMaximalMonotone_mainInclusion_op`,
  `minimalNorm`, `minimalNorm_le_norm_of_mem_convexNormalCone`,
  `locallyBounded_minimalNorm_opAdd_convexNormalCone`, `tendsto_of_isProjectedFBFSeq_armijo`.

## Formalization Notes

None for Section 2.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2404_00390

/-! ### Indicator, Normal Cone, Subdifferential, and Proximal Bridges -/

section VariationalBridges

/-- The Moreau subdifferential of the characteristic indicator function $\iota_C$ equals the convex
normal cone $N_C$. -/
theorem subdifferential_charIndicator_eq_convexNormalCone {n : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (VariationalAnalysis.charIndicator C) =
      VariationalAnalysis.convexNormalCone C := by
  funext x
  ext v
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff,
    VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [innerₗ_apply_apply, real_inner_comm]

/-- For a nonempty closed convex set $C \subseteq \mathbb{R}^n$ and any step size $\gamma > 0$,
the proximity operator $\mathrm{prox}_{\gamma \iota_C}$ equals the metric projection $P_C$. -/
theorem proximalOp_charIndicator_eq_nearestPointProj {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator C) (Real.toNNReal γ) x =
      Metric.nearestPointProj C x := by
  have hprop : VariationalAnalysis.IsProperPotential (VariationalAnalysis.charIndicator C) := by
    obtain ⟨x₀, hx₀⟩ := hC_ne
    exact ⟨VariationalAnalysis.charIndicator_ne_bot C, x₀, by simp [hx₀]⟩
  have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ |
      VariationalAnalysis.charIndicator C q.1 ≤ (q.2 : EReal)} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hC_conv
  have hlsc : LowerSemicontinuous (VariationalAnalysis.charIndicator C) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hC_closed
  have hτ : (0 : ℝ≥0) < Real.toNNReal γ := Real.toNNReal_pos.mpr hγ
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop hconv hlsc hτ,
    subdifferential_charIndicator_eq_convexNormalCone, Real.coe_toNNReal γ hγ.le]
  exact VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.mpr hγ.le)
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hC_ne hC_closed hC_conv x)

private lemma hasDerivAt_ray_of_hasGradientAt {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {g x d : EuclideanSpace ℝ (Fin n)} (hg : HasGradientAt h g x) :
    HasDerivAt (fun t : ℝ ↦ h (x + t • d)) ⟪g, d⟫_ℝ (0 : ℝ) := by
  have hray : HasDerivAt (fun t : ℝ ↦ x + t • d) d (0 : ℝ) := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    rwa [one_smul] at h1
  have hfg : HasFDerivAt h (innerSL ℝ g) (x + (0 : ℝ) • d) := by
    simpa only [zero_smul, add_zero] using
      PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp hg
  simpa only [Function.comp_def, innerSL_apply_apply] using hfg.comp_hasDerivAt (0 : ℝ) hray

/-- If $h : \mathbb{R}^n \to \mathbb{R}$ is convex everywhere and Fréchet differentiable at $x$,
then its Moreau subdifferential at $x$ is the singleton $\{\nabla h(x)\}$. -/
theorem subdifferential_coe_eq_singleton_gradient {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_conv : ConvexOn ℝ Set.univ h)
    {x : EuclideanSpace ℝ (Fin n)} (hh_diff : DifferentiableAt ℝ h x) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun y ↦ (h y : EReal)) x =
      {gradient h x} := by
  have hg : HasGradientAt h (gradient h x) x := hh_diff.hasGradientAt
  ext v
  rw [TauCeti.mem_subdifferential_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, hsub⟩
    have hle : ∀ d : EuclideanSpace ℝ (Fin n), ⟪d, v⟫_ℝ ≤ ⟪gradient h x, d⟫_ℝ := fun d ↦ by
      have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (h (x + t • d) - h x)) (𝓝[>] (0 : ℝ))
          (𝓝 ⟪gradient h x, d⟫_ℝ) := by
        simpa [slope_def_field, zero_smul, add_zero, div_eq_inv_mul] using
          (hasDerivAt_ray_of_hasGradientAt hg (d := d)).tendsto_slope_zero_right
      have hge : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ⟪d, v⟫_ℝ ≤ t⁻¹ * (h (x + t • d) - h x) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hstep := hsub (x + t • d)
        simp only [innerₗ_apply_apply, add_sub_cancel_left, real_inner_smul_left,
          ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
        rw [← div_eq_inv_mul, le_div_iff₀ ht]
        linarith
      exact ge_of_tendsto hslope hge
    have h0 := hle (v - gradient h x)
    rw [real_inner_comm (v - gradient h x) (gradient h x), ← sub_nonpos, ← inner_sub_right,
      real_inner_self_eq_norm_sq] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v - gradient h x)]))
  · rintro rfl
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
    simp only [innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (h (x + t • (y - x)) - h x)) (𝓝[>] (0 : ℝ))
        (𝓝 ⟪gradient h x, y - x⟫_ℝ) := by
      simpa [slope_def_field, zero_smul, add_zero, div_eq_inv_mul] using
        (hasDerivAt_ray_of_hasGradientAt hg (d := y - x)).tendsto_slope_zero_right
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        t⁻¹ * (h (x + t • (y - x)) - h x) ≤ h y - h x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hconv := hh_conv.2 (Set.mem_univ x) (Set.mem_univ y)
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hpt : (1 - t) • x + t • y = x + t • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
      rw [← div_eq_inv_mul, div_le_iff₀ ht.1]
      linarith
    have hlim := le_of_tendsto hslope hbound
    rw [real_inner_comm] at hlim
    linarith

/-- The gradient of a globally convex function $h : \mathbb{R}^n \to \mathbb{R}$ is monotone on any
subset $C$ on which $h$ is differentiable. -/
theorem isMonotoneOperatorOn_gradient {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_conv : ConvexOn ℝ Set.univ h)
    (hh_diff : ∀ x ∈ C, DifferentiableAt ℝ h x) :
    GameTheory.IsMonotoneOperatorOn C (gradient h) := by
  rw [GameTheory.isMonotoneOperatorOn_iff]
  intro x hx y hy
  have hx_mem : gradient h x ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun u ↦ (h u : EReal)) x := by
    rw [subdifferential_coe_eq_singleton_gradient hh_conv (hh_diff x hx)]
    exact Set.mem_singleton _
  have hy_mem : gradient h y ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun u ↦ (h u : EReal)) y := by
    rw [subdifferential_coe_eq_singleton_gradient hh_conv (hh_diff y hy)]
    exact Set.mem_singleton _
  rw [real_inner_comm]
  exact MonotoneOperator.isSetMonotone_subdifferential (fun u ↦ (h u : EReal)) hx_mem hy_mem

/-- Equivalence between the constrained monotone inclusion $0 \in A(\hat{x}) + \partial h(\hat{x}) +
N_C(\hat{x})$ and Tseng's composite inclusion with $f = \iota_C$ and $B = A + \nabla h$. -/
theorem isMainInclusionSol_iff_isTsengInclusionSol {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_conv : ConvexOn ℝ Set.univ h)
    (hh_diff : ∀ x ∈ C, DifferentiableAt ℝ h x)
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xHat : EuclideanSpace ℝ (Fin n)} :
    IsMainInclusionSol C h A xHat ↔
      IsTsengInclusionSol C (VariationalAnalysis.charIndicator C)
        (fun x ↦ A x + gradient h x) xHat := by
  rw [isMainInclusionSol_iff, isTsengInclusionSol_iff,
    subdifferential_charIndicator_eq_convexNormalCone]
  simp only [MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]
  constructor
  · rintro ⟨_, ⟨a, rfl, g, hg, rfl⟩, v, hv, h0⟩
    have hxC : xHat ∈ C := hv.1
    rw [subdifferential_coe_eq_singleton_gradient hh_conv (hh_diff xHat hxC),
      Set.mem_singleton_iff] at hg
    subst hg
    exact ⟨hxC, A xHat + gradient h xHat, rfl, v, hv, h0⟩
  · rintro ⟨hxC, _, rfl, v, hv, h0⟩
    refine ⟨A xHat + gradient h xHat, ⟨A xHat, rfl, gradient h xHat, ?_, rfl⟩, v, hv, h0⟩
    rw [subdifferential_coe_eq_singleton_gradient hh_conv (hh_diff xHat hxC)]
    exact Set.mem_singleton _

/-- For a nonempty closed convex set $C$ and positive step sizes $\gamma_k > 0$, the projected
forward–backward–forward iteration agrees with Tseng's FBF iteration for $f = \iota_C$ and
$B = A + \nabla h$. -/
theorem isProjectedFBFSeq_iff_isTsengFBFSeq {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {γ : ℕ → ℝ} (hγ : ∀ k : ℕ, 0 < γ k)
    {x z : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsProjectedFBFSeq C h A γ x z ↔
      MonotoneOperator.IsTsengFBFSeq C (VariationalAnalysis.charIndicator C)
        (fun u ↦ A u + gradient h u) γ x z := by
  rw [isProjectedFBFSeq_iff, MonotoneOperator.isTsengFBFSeq_iff]
  refine forall_congr' fun k ↦ ?_
  rw [proximalOp_charIndicator_eq_nearestPointProj hC_ne hC_closed hC_conv (hγ k)]

end VariationalBridges

/-! ### Maximal Monotonicity and Minimal-Norm Local Boundedness -/

section MaximalMonotonicityAndMinimalNorm

/-- Equality between the composite operator $(A + \partial h) + N_C$ and the restricted sum
$(A + \nabla h)|_C + N_C$ when $h$ is globally convex and differentiable on $C$. -/
theorem opAdd_ofFun_subdifferential_convexNormalCone_eq {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_diff : ∀ x ∈ C, DifferentiableAt ℝ h x)
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    MonotoneOperator.opAdd
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun A)
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun u ↦ (h u : EReal))))
        (VariationalAnalysis.convexNormalCone C) =
      MonotoneOperator.opAdd
        (MonotoneOperator.restrictOp C (fun u ↦ A u + gradient h u))
        (VariationalAnalysis.convexNormalCone C) := by
  funext x; ext w
  simp only [MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff,
    MonotoneOperator.mem_restrictOp_iff]
  constructor
  · rintro ⟨_, ⟨a, rfl, g, hg, rfl⟩, v, hv, rfl⟩
    have hxC : x ∈ C := hv.1
    rw [subdifferential_coe_eq_singleton_gradient hh_conv (hh_diff x hxC),
      Set.mem_singleton_iff] at hg
    subst hg
    exact ⟨A x + gradient h x, ⟨hxC, rfl⟩, v, hv, rfl⟩
  · rintro ⟨_, ⟨hxC, rfl⟩, v, hv, rfl⟩
    refine ⟨A x + gradient h x, ⟨A x, rfl, gradient h x, ?_, rfl⟩, v, hv, rfl⟩
    rw [subdifferential_coe_eq_singleton_gradient hh_conv (hh_diff x hxC)]
    exact Set.mem_singleton _

/-- Zorn's maximal monotone extension of $A|_C$ preserves the composite inclusion operator when
added to $\partial h + N_C$: there exists a maximally monotone extension $\widetilde{A}$ of
`restrictOp C A` such that $(\widetilde{A} + \partial h) + N_C = (A + \nabla h)|_C + N_C$. -/
theorem exists_isMaximalMonotone_extension_and_opAdd_eq {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_conv : Convex ℝ C)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_conv : ConvexOn ℝ Set.univ h)
    (hh_diff : ∀ x ∈ C, DifferentiableAt ℝ h x)
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hA_mono : GameTheory.IsMonotoneOperatorOn C A) (hA_cont : ContinuousOn A C) :
    ∃ A' : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)),
      MonotoneOperator.IsMaximalMonotone A' ∧
      MonotoneOperator.graph (MonotoneOperator.restrictOp C A) ⊆ MonotoneOperator.graph A' ∧
      MonotoneOperator.opAdd
        (MonotoneOperator.opAdd A'
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun u ↦ (h u : EReal))))
        (VariationalAnalysis.convexNormalCone C) =
        MonotoneOperator.opAdd
          (MonotoneOperator.restrictOp C (fun u ↦ A u + gradient h u))
          (VariationalAnalysis.convexNormalCone C) := by
  obtain ⟨A', hA'_max, hext⟩ :=
    MonotoneOperator.exists_isMaximalMonotone_extension
      (MonotoneOperator.isSetMonotone_restrictOp_iff.mpr hA_mono)
  have hAN := MonotoneOperator.opAdd_extension_convexNormalCone_eq
    hC_conv hA_cont hA'_max.isSetMonotone hext
  refine ⟨A', hA'_max, hext, ?_⟩
  funext x; ext w
  have hAN_x : ∀ z, z ∈ MonotoneOperator.opAdd A' (VariationalAnalysis.convexNormalCone C) x ↔
      z ∈ MonotoneOperator.opAdd (MonotoneOperator.restrictOp C A)
        (VariationalAnalysis.convexNormalCone C) x := fun z ↦ by rw [hAN]
  simp only [MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_restrictOp_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, g, hg, rfl⟩, v, hv, rfl⟩
    have hav : a + v ∈ MonotoneOperator.opAdd A' (VariationalAnalysis.convexNormalCone C) x :=
      ⟨a, ha, v, hv, rfl⟩
    obtain ⟨a', ⟨hxC, rfl⟩, v', hv', hav_eq⟩ := (hAN_x (a + v)).mp hav
    rw [subdifferential_coe_eq_singleton_gradient hh_conv (hh_diff x hxC),
      Set.mem_singleton_iff] at hg
    subst hg
    refine ⟨A x + gradient h x, ⟨hxC, rfl⟩, v', hv', ?_⟩
    calc (A x + gradient h x) + v' = (A x + v') + gradient h x := by abel
      _ = (a + v) + gradient h x := by rw [hav_eq]
      _ = (a + gradient h x) + v := by abel
  · rintro ⟨_, ⟨hxC, rfl⟩, v, hv, rfl⟩
    have hA_mem : A x ∈ A' x := hext (a := (x, A x)) ⟨hxC, rfl⟩
    have hg_mem : gradient h x ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun u ↦ (h u : EReal)) x := by
      rw [subdifferential_coe_eq_singleton_gradient hh_conv (hh_diff x hxC)]
      exact Set.mem_singleton _
    exact ⟨A x + gradient h x, ⟨A x, hA_mem, gradient h x, hg_mem, rfl⟩, v, hv, rfl⟩

/-- Maximal monotonicity of the composite inclusion operator $(A + \nabla h)|_C + N_C$ for a
nonempty closed convex set $C$, globally convex function $h$ with continuous gradient on $C$, and
continuous monotone operator $A$ on $C$. -/
theorem isMaximalMonotone_mainInclusion_op {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_conv : ConvexOn ℝ Set.univ h)
    (hh_diff : ∀ x ∈ C, DifferentiableAt ℝ h x) (hgrad_cont : ContinuousOn (gradient h) C)
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hA_mono : GameTheory.IsMonotoneOperatorOn C A) (hA_cont : ContinuousOn A C) :
    MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd
        (MonotoneOperator.restrictOp C (fun u ↦ A u + gradient h u))
        (VariationalAnalysis.convexNormalCone C)) := by
  have hB_mono : GameTheory.IsMonotoneOperatorOn C (fun u ↦ A u + gradient h u) := by
    rw [GameTheory.isMonotoneOperatorOn_iff]
    intro x hx y hy
    have hAxy := (GameTheory.isMonotoneOperatorOn_iff.mp hA_mono) x hx y hy
    have hGxy := (GameTheory.isMonotoneOperatorOn_iff.mp
      (isMonotoneOperatorOn_gradient hh_conv hh_diff)) x hx y hy
    have hrew : (A x + gradient h x) - (A y + gradient h y) =
        (A x - A y) + (gradient h x - gradient h y) := by abel
    rw [hrew, inner_add_left]
    exact add_nonneg hAxy hGxy
  exact MonotoneOperator.isMaximalMonotone_opAdd_restrictOp_convexNormalCone
    hC_ne hC_closed hC_conv hB_mono (hA_cont.add hgrad_cont)

/-- Maximal monotonicity of the un-restricted composite inclusion operator
$(A + \partial h) + N_C$ under the same assumptions as `isMaximalMonotone_mainInclusion_op`. -/
theorem isMaximalMonotone_mainInclusion_op_ofFun {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_conv : ConvexOn ℝ Set.univ h)
    (hh_diff : ∀ x ∈ C, DifferentiableAt ℝ h x) (hgrad_cont : ContinuousOn (gradient h) C)
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hA_mono : GameTheory.IsMonotoneOperatorOn C A) (hA_cont : ContinuousOn A C) :
    MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun A)
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun u ↦ (h u : EReal))))
        (VariationalAnalysis.convexNormalCone C)) := by
  rw [opAdd_ofFun_subdifferential_convexNormalCone_eq hh_conv hh_diff A]
  exact isMaximalMonotone_mainInclusion_op hC_ne hC_closed hC_conv
    hh_conv hh_diff hgrad_cont hA_mono hA_cont

/-- Minimal norm $\varrho_T(x) = \inf_{w \in T(x)} \|w\|$ of a set-valued operator $T$ on
$\mathbb{R}^n$ at a point $x$. -/
@[expose] noncomputable def minimalNorm {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ w ∈ T x, r = ‖w‖}

/-- Definitional unfolding of `minimalNorm`. -/
theorem minimalNorm_def {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    minimalNorm T x = sInf {r : ℝ | ∃ w ∈ T x, r = ‖w‖} := rfl

/-- The minimal norm of any set-valued operator is nonnegative. -/
theorem minimalNorm_nonneg {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ minimalNorm T x := by
  rw [minimalNorm_def]
  exact Real.sInf_nonneg fun r ⟨w, _, hr⟩ ↦ hr ▸ norm_nonneg w

/-- For every $x \in C$, the minimal norm $\varrho(x) = \inf_{t \in N_C(x)} \|B(x) + t\|$ satisfies
$\varrho(x) \le \|B(x)\| + \inf_{t \in N_C(x)} \|t\| \le \|B(x)\| + \|x - P_C(x)\| = \|B(x)\|$. -/
theorem minimalNorm_le_norm_of_mem_convexNormalCone {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    minimalNorm
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun B)
          (VariationalAnalysis.convexNormalCone C)) x ≤
      ‖B x‖ := by
  have hset_eq : {r : ℝ | ∃ w ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFun B)
        (VariationalAnalysis.convexNormalCone C) x, r = ‖w‖} =
      {r : ℝ | ∃ t ∈ VariationalAnalysis.convexNormalCone C x, r = ‖B x + t‖} := by
    ext r
    simp only [Set.mem_ofPred_eq, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]
    constructor
    · rintro ⟨w, ⟨u, rfl, t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨B x + t, ⟨B x, rfl, t, ht, rfl⟩, rfl⟩
  have hbdd_sum : BddBelow
      {r : ℝ | ∃ t ∈ VariationalAnalysis.convexNormalCone C x, r = ‖B x + t‖} :=
    ⟨0, fun r ⟨t, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩
  have hbdd_cone : BddBelow
      {r : ℝ | ∃ t ∈ VariationalAnalysis.convexNormalCone C x, r = ‖t‖} :=
    ⟨0, fun r ⟨t, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩
  have hne_cone : {r : ℝ | ∃ t ∈ VariationalAnalysis.convexNormalCone C x, r = ‖t‖}.Nonempty :=
    ⟨‖(0 : EuclideanSpace ℝ (Fin n))‖, 0, VariationalAnalysis.zero_mem_convexNormalCone hx, rfl⟩
  have hstep1 :
      sInf {r : ℝ | ∃ t ∈ VariationalAnalysis.convexNormalCone C x, r = ‖B x + t‖} ≤
        ‖B x‖ + sInf {r : ℝ | ∃ t ∈ VariationalAnalysis.convexNormalCone C x, r = ‖t‖} := by
    have hle :
        sInf {r : ℝ | ∃ t ∈ VariationalAnalysis.convexNormalCone C x, r = ‖B x + t‖} - ‖B x‖ ≤
          sInf {r : ℝ | ∃ t ∈ VariationalAnalysis.convexNormalCone C x, r = ‖t‖} := by
      refine le_csInf hne_cone ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 : sInf {r : ℝ | ∃ t ∈ VariationalAnalysis.convexNormalCone C x, r = ‖B x + t‖} ≤
          ‖B x + t‖ := csInf_le hbdd_sum ⟨t, ht, rfl⟩
      linarith [norm_add_le (B x) t]
    linarith
  have hproj_mem : x - Metric.nearestPointProj C x ∈ VariationalAnalysis.convexNormalCone C x := by
    rw [Metric.nearestPointProj_of_mem hx, sub_self]
    exact VariationalAnalysis.zero_mem_convexNormalCone hx
  have hstep2 :
      sInf {r : ℝ | ∃ t ∈ VariationalAnalysis.convexNormalCone C x, r = ‖t‖} ≤
        ‖x - Metric.nearestPointProj C x‖ :=
    csInf_le hbdd_cone ⟨x - Metric.nearestPointProj C x, hproj_mem, rfl⟩
  calc minimalNorm
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun B)
            (VariationalAnalysis.convexNormalCone C)) x
      = sInf {r : ℝ | ∃ t ∈ VariationalAnalysis.convexNormalCone C x, r = ‖B x + t‖} := by
          rw [minimalNorm_def, hset_eq]
    _ ≤ ‖B x‖ + sInf {r : ℝ | ∃ t ∈ VariationalAnalysis.convexNormalCone C x, r = ‖t‖} := hstep1
    _ ≤ ‖B x‖ + ‖x - Metric.nearestPointProj C x‖ := add_le_add le_rfl hstep2
    _ = ‖B x‖ := by rw [Metric.nearestPointProj_of_mem hx, sub_self, norm_zero, add_zero]

/-- If $B : \mathbb{R}^n \to \mathbb{R}^n$ is continuous on $C$, then the minimal-norm function
$\varrho(x) = \inf_{t \in N_C(x)} \|B(x) + t\|$ is locally bounded on $C$. -/
theorem locallyBounded_minimalNorm_opAdd_convexNormalCone {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hB_cont : ContinuousOn B C) :
    ∀ x₀ ∈ C, ∃ r > (0 : ℝ), ∃ M : ℝ, ∀ x ∈ C ∩ Metric.closedBall x₀ r,
      minimalNorm
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun B)
          (VariationalAnalysis.convexNormalCone C)) x ≤ M := by
  intro x₀ hx₀
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hB_cont x₀ hx₀) 1 zero_lt_one
  refine ⟨δ / 2, half_pos hδ_pos, ‖B x₀‖ + 1, fun x ⟨hxC, hx_ball⟩ ↦ ?_⟩
  have hdist_lt : dist x x₀ < δ := by
    have hle : dist x x₀ ≤ δ / 2 := Metric.mem_closedBall.mp hx_ball
    linarith
  have hB_dist : ‖B x - B x₀‖ < 1 := by
    simpa only [dist_eq_norm] using hδ hxC hdist_lt
  have hB_le : ‖B x‖ ≤ ‖B x₀‖ + 1 := by
    calc ‖B x‖ = ‖(B x - B x₀) + B x₀‖ := by abel_nf
      _ ≤ ‖B x - B x₀‖ + ‖B x₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖B x₀‖ := by linarith
      _ = ‖B x₀‖ + 1 := add_comm _ _
  exact (minimalNorm_le_norm_of_mem_convexNormalCone B hxC).trans hB_le

end MaximalMonotonicityAndMinimalNorm

/-! ### Convergence of Tseng's FBF and Projected FBF Algorithms -/

section Convergence

/-- Convergence of Tseng's forward–backward–forward algorithm with Armijo–Goldstein backtracking
on $\mathbb{R}^n$.

On finite-dimensional Euclidean space $\mathbb{R}^n$, single-valued maximal monotonicity of $B$
automatically implies continuity of $B$ (`MonotoneOperator.continuous_of_isMaximalMonotone_ofFun`),
monotonicity of $B|_C + \partial f$, and local boundedness of the minimal-norm selection. -/
theorem tendsto_of_isTsengFBFSeq_armijo_euclidean {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | f q.1 ≤ q.2})
    (hf_lsc : LowerSemicontinuous f)
    (hdom : MonotoneOperator.effectiveDomain
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f) ⊆ C)
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hB_max : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun B))
    (hsol : ∃ xStar, IsTsengInclusionSol C f B xStar)
    {σ β θ : ℝ} (hσ : 0 < σ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {γ : ℕ → ℝ} {x z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : MonotoneOperator.IsTsengFBFSeq C f B γ x z)
    (harm : ∀ k : ℕ, γ k = MonotoneOperator.tsengArmijoStepsize f B σ β θ (x k)) :
    ∃ xStar, IsTsengInclusionSol C f B xStar ∧ Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨x₀, hx₀⟩ := hsol
  rw [isTsengInclusionSol_iff] at hx₀
  obtain ⟨xStar, hxStar_C, hxStar_sol, hlim⟩ :=
    MonotoneOperator.tendsto_of_isTsengFBFSeq_armijo_of_isMaximalMonotone
      hC_closed hC_conv hf_prop hf_conv hf_lsc hdom hB_max ⟨x₀, hx₀.1, hx₀.2⟩
      hσ hβ₀ hβ₁ hθ₀ hθ₁ hseq harm
  exact ⟨xStar, isTsengInclusionSol_iff.mpr ⟨hxStar_C, hxStar_sol⟩, hlim⟩

/-- Convergence of the projected forward–backward–forward algorithm with Armijo–Goldstein
backtracking for the constrained monotone inclusion $0 \in A(\hat{x}) + \partial h(\hat{x}) +
N_C(\hat{x})$ on $\mathbb{R}^n$.

Unlike the classical sum-rule proof via nonempty interior of $C$, maximal monotonicity of
$(A + \nabla h)|_C + N_C$ holds for every nonempty closed convex $C \subseteq \mathbb{R}^n$
(`isMaximalMonotone_mainInclusion_op`), and convergence holds from any initial iterate $x_0$. -/
theorem tendsto_of_isProjectedFBFSeq_armijo {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_conv : ConvexOn ℝ Set.univ h)
    (hh_diff : ∀ x ∈ C, DifferentiableAt ℝ h x) (hgrad_cont : ContinuousOn (gradient h) C)
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hA_mono : GameTheory.IsMonotoneOperatorOn C A) (hA_cont : ContinuousOn A C)
    (hsol : ∃ xHat, IsMainInclusionSol C h A xHat)
    {σ β θ : ℝ} (hσ : 0 < σ) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {γ : ℕ → ℝ} {x z : ℕ → EuclideanSpace ℝ (Fin n)}
    (hseq : IsProjectedFBFSeq C h A γ x z)
    (harm : ∀ k : ℕ, γ k = MonotoneOperator.tsengArmijoStepsize
      (VariationalAnalysis.charIndicator C) (fun u ↦ A u + gradient h u) σ β θ (x k)) :
    ∃ xHat, IsMainInclusionSol C h A xHat ∧ xHat ∈ C ∧ Tendsto x atTop (𝓝 xHat) := by
  obtain ⟨x₀, hx₀⟩ := hsol
  have hx₀_tseng : IsTsengInclusionSol C (VariationalAnalysis.charIndicator C)
      (fun u ↦ A u + gradient h u) x₀ :=
    (isMainInclusionSol_iff_isTsengInclusionSol hh_conv hh_diff).mp hx₀
  have hx₀_C : x₀ ∈ C := hx₀_tseng.1
  have hC_ne : C.Nonempty := ⟨x₀, hx₀_C⟩
  have hf_prop : VariationalAnalysis.IsProperPotential (VariationalAnalysis.charIndicator C) :=
    ⟨VariationalAnalysis.charIndicator_ne_bot C, x₀, by simp [hx₀_C]⟩
  have hf_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ |
      VariationalAnalysis.charIndicator C q.1 ≤ (q.2 : EReal)} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hC_conv
  have hf_lsc : LowerSemicontinuous (VariationalAnalysis.charIndicator C) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hC_closed
  have hdom : MonotoneOperator.effectiveDomain
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (VariationalAnalysis.charIndicator C)) ⊆ C := by
    rw [subdifferential_charIndicator_eq_convexNormalCone]
    rintro u ⟨v, hv⟩
    exact hv.1
  have hmax := isMaximalMonotone_mainInclusion_op hC_ne hC_closed hC_conv
    hh_conv hh_diff hgrad_cont hA_mono hA_cont
  have hmono : MonotoneOperator.IsSetMonotone
      (MonotoneOperator.opAdd
        (MonotoneOperator.restrictOp C (fun u ↦ A u + gradient h u))
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (VariationalAnalysis.charIndicator C))) := by
    rw [subdifferential_charIndicator_eq_convexNormalCone]
    exact hmax.isSetMonotone
  have hγ_pos : ∀ k : ℕ, 0 < γ k := fun k ↦ by
    rw [harm k]
    exact MonotoneOperator.tsengArmijoStepsize_pos hσ hβ₀ (x k)
  have hseq_tseng : MonotoneOperator.IsTsengFBFSeq C (VariationalAnalysis.charIndicator C)
      (fun u ↦ A u + gradient h u) γ x z :=
    (isProjectedFBFSeq_iff_isTsengFBFSeq hC_ne hC_closed hC_conv hγ_pos).mp hseq
  obtain ⟨xHat, hxHat_C, hxHat_sol, hlim⟩ :=
    MonotoneOperator.tendsto_of_isTsengFBFSeq_armijo
      hC_closed hC_conv hf_prop hf_conv hf_lsc hdom hmono (hA_cont.add hgrad_cont)
      ⟨x₀, hx₀_C, hx₀_tseng.2⟩ hσ hβ₀ hβ₁ hθ₀ hθ₁ hseq_tseng harm
  have hxHat_main : IsMainInclusionSol C h A xHat :=
    (isMainInclusionSol_iff_isTsengInclusionSol hh_conv hh_diff).mpr ⟨hxHat_C, hxHat_sol⟩
  exact ⟨xHat, hxHat_main, hxHat_C, hlim⟩

end Convergence

/-! ### Non-Vacuity Witness -/

section Witness

private lemma not_exists_hasGradientAt_quarterTurn :
    let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-(x.ofLp 1), x.ofLp 0]
    ¬ ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ∀ x, HasGradientAt φ (A x) x := by
  intro A
  rintro ⟨φ, hφ⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hline : ∀ (p d : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ φ (p + s • d)) ⟪A (p + t • d), d⟫_ℝ t := fun p d t ↦ by
    have hray : HasDerivAt (fun s : ℝ ↦ p + s • d) d t := by
      have h1 := ((hasDerivAt_id t).smul_const d).const_add p
      rwa [one_smul] at h1
    have hfg : HasFDerivAt φ (innerSL ℝ (A (p + t • d))) (p + t • d) :=
      PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hφ (p + t • d))
    simpa only [Function.comp_def, innerSL_apply_apply] using hfg.comp_hasDerivAt t hray
  have hbot : φ (0 + (1 : ℝ) • e₀) = φ (0 + (0 : ℝ) • e₀) :=
    is_const_of_deriv_eq_zero (fun t ↦ (hline 0 e₀ t).differentiableAt) (fun t ↦ by
      rw [(hline 0 e₀ t).deriv, PiLp.inner_apply, Fin.sum_univ_two]
      simp [A, e₀]) 1 0
  have hleft : φ (0 + (1 : ℝ) • e₁) = φ (0 + (0 : ℝ) • e₁) :=
    is_const_of_deriv_eq_zero (fun t ↦ (hline 0 e₁ t).differentiableAt) (fun t ↦ by
      rw [(hline 0 e₁ t).deriv, PiLp.inner_apply, Fin.sum_univ_two]
      simp [A, e₁]) 1 0
  have hright : φ (e₀ + (1 : ℝ) • e₁) - 1 = φ (e₀ + (0 : ℝ) • e₁) - 0 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ φ (e₀ + s • e₁) - s) 0 t := fun t ↦ by
      have hval : ⟪A (e₀ + t • e₁), e₁⟫_ℝ - 1 = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [A, e₀, e₁]
      rw [← hval]
      exact (hline e₀ e₁ t).sub (hasDerivAt_id t)
    exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) 1 0
  have htop : φ (e₁ + (1 : ℝ) • e₀) + 1 = φ (e₁ + (0 : ℝ) • e₀) + 0 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ φ (e₁ + s • e₀) + s) 0 t := fun t ↦ by
      have hval : ⟪A (e₁ + t • e₀), e₀⟫_ℝ + 1 = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [A, e₀, e₁]
      rw [← hval]
      exact (hline e₁ e₀ t).add (hasDerivAt_id t)
    exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) 1 0
  simp only [zero_add, zero_smul, one_smul, add_zero, sub_zero] at hbot hleft hright htop
  rw [add_comm e₀ e₁] at hright
  linarith

/-- Joint non-vacuity witness on $\mathbb{R}^2$: for the compact convex ball
$C = \overline{B}(0, 2)$, quadratic potential $h(x) = \frac{1}{2}\|x\|^2$, and non-gradient
skew-symmetric quarter-turn operator $A(u, v) = (-v, u)$, all hypotheses of
`tendsto_of_isProjectedFBFSeq_armijo` hold jointly and the projected FBF sequence starting at
$(1, 0)$ converges to the unique solution $0$. -/
theorem exists_nontrivial_projectedFBF_witness :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-(x.ofLp 1), x.ofLp 0]
    IsCompact C ∧ IsClosed C ∧ Convex ℝ C ∧
    ConvexOn ℝ Set.univ h ∧ (∀ x ∈ C, DifferentiableAt ℝ h x) ∧
    ContinuousOn (gradient h) C ∧
    GameTheory.IsMonotoneOperatorOn C A ∧ ContinuousOn A C ∧
    (¬ ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ∀ x, HasGradientAt φ (A x) x) ∧
    IsMainInclusionSol C h A 0 ∧
    ∃ (γ : ℕ → ℝ) (x z : ℕ → EuclideanSpace ℝ (Fin 2)),
      x 0 = WithLp.toLp 2 ![(1 : ℝ), 0] ∧
      IsProjectedFBFSeq C h A γ x z ∧
      (∀ k : ℕ, γ k = MonotoneOperator.tsengArmijoStepsize
        (VariationalAnalysis.charIndicator C) (fun u ↦ A u + gradient h u)
        (1 / 2) (1 / 2) (1 / 2) (x k)) ∧
      Tendsto x atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
  intro C h A
  have hC_comp : IsCompact C := isCompact_closedBall 0 2
  have hC_closed : IsClosed C := isClosed_closedBall
  have hC_conv : Convex ℝ C := convex_closedBall 0 2
  have hh_grad : ∀ x : EuclideanSpace ℝ (Fin 2), HasGradientAt h x x := fun x ↦ by
    rw [PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL]
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hh_diff : ∀ x : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ h x := fun x ↦
    (hh_grad x).differentiableAt
  have hh_grad_eq : gradient h = id := funext fun x ↦ (hh_grad x).gradient
  have hh_conv : ConvexOn ℝ Set.univ h :=
    (PaperLib.Optimization.FirstOrder.convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun x _ ↦ hh_grad x)).mpr fun x _ y _ ↦ real_inner_self_nonneg
  have hgrad_cont : ContinuousOn (gradient h) C := by
    rw [hh_grad_eq]
    exact continuous_id.continuousOn
  have hA_inner_zero : ∀ u : EuclideanSpace ℝ (Fin 2), ⟪A u, u⟫_ℝ = 0 := fun u ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [A]
    ring
  have hA_mono : GameTheory.IsMonotoneOperatorOn C A := by
    rw [GameTheory.isMonotoneOperatorOn_iff]
    intro x _ y _
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [A]
    ring_nf
    exact le_rfl
  have hA_cont : ContinuousOn A C := by
    let Alin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := A
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [A, add_comm]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [A] }
    exact Alin.continuous_of_finiteDimensional.continuousOn
  have h0_mem_C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C := by
    simp [C]
  have hA0 : A 0 = 0 := by
    ext i; fin_cases i <;> simp [A]
  have h0_sol : IsMainInclusionSol C h A 0 := by
    rw [isMainInclusionSol_iff_isTsengInclusionSol hh_conv (fun x _ ↦ hh_diff x),
      isTsengInclusionSol_iff, subdifferential_charIndicator_eq_convexNormalCone]
    refine ⟨h0_mem_C, 0, ?_, 0, VariationalAnalysis.zero_mem_convexNormalCone h0_mem_C, add_zero 0⟩
    rw [MonotoneOperator.mem_ofFun_iff, hA0, hh_grad_eq, id_eq, add_zero]
  let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ A u + gradient h u
  let step : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦
    let g := MonotoneOperator.tsengArmijoStepsize
      (VariationalAnalysis.charIndicator C) B (1 / 2) (1 / 2) (1 / 2) u
    let w := Metric.nearestPointProj C (u - g • B u)
    Metric.nearestPointProj C (w - g • (B w - B u))
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (WithLp.toLp 2 ![(1 : ℝ), 0]) (fun _ prev ↦ step prev)
  let γ : ℕ → ℝ := fun k ↦
    MonotoneOperator.tsengArmijoStepsize
      (VariationalAnalysis.charIndicator C) B (1 / 2) (1 / 2) (1 / 2) (x k)
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    Metric.nearestPointProj C (x k - γ k • B (x k))
  obtain ⟨xHat, hxHat_sol, _, hlim⟩ :=
    tendsto_of_isProjectedFBFSeq_armijo hC_closed hC_conv hh_conv (fun u _ ↦ hh_diff u)
      hgrad_cont hA_mono hA_cont ⟨0, h0_sol⟩
      (σ := 1 / 2) (β := 1 / 2) (θ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (γ := γ) (x := x) (z := z) (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ rfl)
  have hxHat_zero : xHat = 0 := by
    rw [isMainInclusionSol_iff_isTsengInclusionSol hh_conv (fun u _ ↦ hh_diff u),
      isTsengInclusionSol_iff, subdifferential_charIndicator_eq_convexNormalCone] at hxHat_sol
    obtain ⟨_, _, hv_fun, v, hv_cone, hv0⟩ := hxHat_sol
    rw [MonotoneOperator.mem_ofFun_iff] at hv_fun
    subst hv_fun
    have hv_eq : v = -(A xHat + xHat) := by
      rw [hh_grad_eq, id_eq] at hv0
      exact eq_neg_of_add_eq_zero_right hv0
    have hcone0 := hv_cone.2 0 h0_mem_C
    rw [hv_eq, zero_sub, inner_neg_left, inner_neg_right, neg_neg, inner_add_left,
      hA_inner_zero xHat, zero_add, real_inner_self_eq_norm_sq] at hcone0
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg xHat])
  subst hxHat_zero
  exact ⟨hC_comp, hC_closed, hC_conv, hh_conv, fun u _ ↦ hh_diff u, hgrad_cont, hA_mono, hA_cont,
    not_exists_hasGradientAt_quarterTurn, h0_sol, γ, x, z, rfl, fun _ ↦ ⟨rfl, rfl⟩,
    fun _ ↦ rfl, hlim⟩

end Witness

end Papers.arxiv_2404_00390
