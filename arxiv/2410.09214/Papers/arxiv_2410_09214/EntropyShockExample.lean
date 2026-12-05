module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \\ the Gauss-Green Formula\\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.ConservationLaws
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Two-Dimensional Stationary Burgers Entropy Shock & Collar Intersection Counterexamples

This module provides explicit two-dimensional (`n = 2 ≥ 2`) counterexamples under standard Lean
axioms documenting source discrepancies in `arXiv:2410.09214v1`:

1. **`exists_burgers_stationary_shock_sign_and_subset_counterexample_dim_two` (`main.tex` lines
   5106–5132, Definition 12.3, Eq. 12.16, and Theorem 12.4)**: a stationary Lax entropy shock for
   inviscid Burgers $u_t + (u^2 / 2)_x = 0$ on $\Omega = (-2, 2)^2 \subset \mathbb{R}^2$ showing
   both the extra minus sign in Eq. (12.16) (`cauchyEntropyFluxLiteral` vs. `cauchyEntropyFlux`) and
   opposite-sign entropy fluxes $\pm 1$ on the initial-time and final-time faces of
   $U = (-1, 1)^2 \Subset \Omega$.
2. **`exists_collarWeakStarLimit_inter_gt_sum_dim2` (`main.tex` lines 2598–2605, Lemma 7.3)**: a
   two-dimensional lift of `exists_collarWeakStarLimit_inter_gt_sum` (`CollarIntersection.lean`)
   demonstrating that parallel-set boundary atoms can violate the sequential collar intersection
   inequality in dimension $n = 2 \ge 2$ without the boundary-null sequence condition.
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric Set
  TopologicalSpace
open scoped ContDiff Distributions ENNReal MeasureTheory NNReal RealInnerProductSpace Topology
  Papers.arxiv_2410_09214

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

section BurgersShockAndCollarDim2

private lemma integrable_grad_vecM_cons {n : ℕ} (F : VecM n) {φ : Euc (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) : F.Integrable (gradient φ) :=
  ((InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
    (hφ.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
    (hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (by
        rw [tsupport]
        exact closure_minimal (fun x hx ↦ by_contra fun hx' ↦
          mem_support.mp hx (by
            simp [(notMem_tsupport_iff_eventuallyEq.mp hx').fderiv_eq (𝕜 := ℝ)]))
          (isClosed_tsupport φ)))

private noncomputable def prodToEuc2 : (ℝ × ℝ) ≃ᵐ Euc (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toHomeomorph.toMeasurableEquiv

private lemma prodToEuc2_apply (p : ℝ × ℝ) : prodToEuc2 p = !₂[p.1, p.2] := by
  ext i; fin_cases i <;> rfl

private lemma measurePreserving_prodToEuc2 : MeasurePreserving prodToEuc2 volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma integral_euc2_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Euc (Fin 2) → E) : ∫ y : Euc (Fin 2), f y = ∫ p : ℝ × ℝ, f !₂[p.1, p.2] := by
  rw [← measurePreserving_prodToEuc2.integral_comp prodToEuc2.measurableEmbedding f]
  simp_rw [prodToEuc2_apply]

private lemma volume_rect2_eq {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ ≤ b₁) (_h2 : a₂ ≤ b₂) :
    volume {y : Euc (Fin 2) | y.ofLp 0 ∈ Ioo a₁ b₁ ∧ y.ofLp 1 ∈ Ioo a₂ b₂} =
      ENNReal.ofReal ((b₁ - a₁) * (b₂ - a₂)) := by
  have heq : {y : Euc (Fin 2) | y.ofLp 0 ∈ Ioo a₁ b₁ ∧ y.ofLp 1 ∈ Ioo a₂ b₂} =
      prodToEuc2.symm ⁻¹' (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) := rfl
  rw [heq, measurePreserving_prodToEuc2.symm.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr h1)]

private lemma setIntegral_Ioo_line_grad2 {φ : Euc (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (p u : Euc (Fin 2)) {a b : ℝ} (hab : a ≤ b) :
    ∫ s in Ioo a b, ⟪gradient φ (p + s • u), u⟫ = φ (p + b • u) - φ (p + a • u) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ φ (p + r • u)) ⟪gradient φ (p + s • u), u⟫ s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ p + r • u) u s :=
      (((hasDerivAt_id s).smul_const u).const_add p).congr_deriv (by simp)
    have h2 := HasFDerivAt.comp_hasDerivAt s
      ((hφ.differentiable one_ne_zero (p + s • u)).hasFDerivAt) h1
    rwa [← inner_gradient_left] at h2
  have hcont_g : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (Euc (Fin 2))).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((continuous_inner.comp ((hcont_g.comp
      (continuous_const.add (continuous_id.smul continuous_const))).prodMk
      continuous_const)).intervalIntegrable a b)

private lemma setIntegral_rect2_gradient {φ : Euc (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (v : Euc (Fin 2)) :
    ∫ y in {y : Euc (Fin 2) | y.ofLp 0 ∈ Ioo a₁ b₁ ∧ y.ofLp 1 ∈ Ioo a₂ b₂},
        ⟪gradient φ y, v⟫ =
      v.ofLp 0 * (∫ x in Ioo a₂ b₂, (φ !₂[b₁, x] - φ !₂[a₁, x])) +
      v.ofLp 1 * (∫ t in Ioo a₁ b₁, (φ !₂[t, b₂] - φ !₂[t, a₂])) := by
  let R : Set (Euc (Fin 2)) := {y | y.ofLp 0 ∈ Ioo a₁ b₁ ∧ y.ofLp 1 ∈ Ioo a₂ b₂}
  have hR_open : IsOpen R :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
  have hcont_g : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (Euc (Fin 2))).symm.continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  rw [← integral_indicator hR_open.measurableSet, integral_euc2_eq_prod]
  have hind_eq : (fun p : ℝ × ℝ ↦ R.indicator (fun y ↦ ⟪gradient φ y, v⟫) !₂[p.1, p.2]) =
      (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂).indicator (fun p : ℝ × ℝ ↦ ⟪gradient φ !₂[p.1, p.2], v⟫) := by
    funext p
    by_cases hp : p.1 ∈ Ioo a₁ b₁ ∧ p.2 ∈ Ioo a₂ b₂
    · have hpR : (!₂[p.1, p.2] : Euc (Fin 2)) ∈ R := hp
      have hpP : p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ := hp
      simp only [indicator_of_mem hpR, indicator_of_mem hpP]
    · have hpR : (!₂[p.1, p.2] : Euc (Fin 2)) ∉ R := hp
      have hpP : p ∉ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ := hp
      simp only [indicator_of_notMem hpR, indicator_of_notMem hpP]
  rw [hind_eq, integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hv_split : v = v.ofLp 0 • (!₂[1, 0] : Euc (Fin 2)) +
      v.ofLp 1 • (!₂[0, 1] : Euc (Fin 2)) := by
    ext i; fin_cases i <;> simp
  have hcont_pair : Continuous (fun p : ℝ × ℝ ↦ !₂[p.1, p.2] : ℝ × ℝ → Euc (Fin 2)) :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  have hint_prod (u : Euc (Fin 2)) : IntegrableOn (fun p : ℝ × ℝ ↦ ⟪gradient φ !₂[p.1, p.2], u⟫)
      (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      ((continuous_inner.comp ((hcont_g.comp hcont_pair).prodMk continuous_const)).continuousOn))
      |>.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hinner_eq (p : ℝ × ℝ) : ⟪gradient φ !₂[p.1, p.2], v⟫ =
      v.ofLp 0 * ⟪gradient φ !₂[p.1, p.2], !₂[1, 0]⟫ +
      v.ofLp 1 * ⟪gradient φ !₂[p.1, p.2], !₂[0, 1]⟫ := by
    conv_lhs => rw [hv_split]
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  simp_rw [hinner_eq]
  rw [Measure.volume_eq_prod, integral_add ((hint_prod _).const_mul _) ((hint_prod _).const_mul _),
    integral_const_mul, integral_const_mul,
    ← setIntegral_prod_swap (Ioo a₁ b₁) (Ioo a₂ b₂)
      (fun p ↦ ⟪gradient φ !₂[p.1, p.2], !₂[1, 0]⟫),
    setIntegral_prod (fun z : ℝ × ℝ ↦ ⟪gradient φ !₂[z.swap.1, z.swap.2], !₂[1, 0]⟫)
      (hint_prod !₂[1, 0]).swap,
    setIntegral_prod _ (hint_prod !₂[0, 1])]
  have hline1 (x : ℝ) : ∫ t in Ioo a₁ b₁, ⟪gradient φ !₂[t, x], !₂[1, 0]⟫ =
      φ !₂[b₁, x] - φ !₂[a₁, x] := by
    have heq_pt (t : ℝ) : (!₂[0, x] : Euc (Fin 2)) + t • (!₂[1, 0] : Euc (Fin 2)) = !₂[t, x] := by
      ext i; fin_cases i <;> simp
    simpa only [heq_pt] using setIntegral_Ioo_line_grad2 hφ !₂[0, x] !₂[1, 0] h1
  have hline2 (t : ℝ) : ∫ x in Ioo a₂ b₂, ⟪gradient φ !₂[t, x], !₂[0, 1]⟫ =
      φ !₂[t, b₂] - φ !₂[t, a₂] := by
    have heq_pt (x : ℝ) : (!₂[t, 0] : Euc (Fin 2)) + x • (!₂[0, 1] : Euc (Fin 2)) = !₂[t, x] := by
      ext i; fin_cases i <;> simp
    simpa only [heq_pt] using setIntegral_Ioo_line_grad2 hφ !₂[t, 0] !₂[0, 1] h2
  dsimp only [Prod.swap]
  simp_rw [hline1, hline2]

/-- **Two-dimensional ($n = 2$, $m = 1$, $N = 1$) stationary Burgers shock counterexample for
Definition 12.3 and Theorem 12.4** (`main.tex` lines 5106–5132, `\label{12E-4}`, `\label{def:12-2}`,
`\label{def:12-3}`):
on $\Omega = (-2, 2)^2 \subset \mathbb{R}^2$, for inviscid Burgers $u_t + (u^2/2)_x = 0$ (`f 0 v =
v^2/2`), the stationary shock $u(t, x) = 1$ ($x < 0$), $-1$ ($x \ge 0$) and quadratic convex
entropy pair $(\eta(v), q(v)) = (v^2/2, v^3/3)$ satisfy:
1. $u$ is a genuine `IsEntropySolution` of $u_t + (u^2/2)_x = 0$ on $\Omega$ for **all** $C^2$
   convex entropy pairs on $\mathbb{R}$;
2. $(\eta, q)$ is a strictly convex entropy pair on $\mathbb{R}$, $G_\eta :=
   \mathrm{entropySpaceTimeField}\,\Omega\,\eta\,q\,u \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$, and
   $\sigma_\eta := -\mathrm{div}\,G_\eta$ has positive dissipation $\sigma_\eta(U) = 4 / 3 > 0$ on
   $U = (-1, 1)^2 \Subset \Omega$ with $U \in \mathcal{O}_{|G_\eta|}$;
3. Under literal Eq. (12.16)'s minus sign, $\mathcal{F}_{\mathrm{lit}, U}^\eta(\partial U) = -4 / 3
   \neq \sigma_\eta(U)$ (refuting Theorem 12.4 under literal Eq. 12.16), whereas repaired
   `cauchyEntropyFlux` satisfies $\mathcal{F}_U^\eta(\partial U) = 4 / 3 = \sigma_\eta(U)$;
4. On the initial-time and final-time faces $S_{\mathrm{init}} = \{-1\} \times (-1, 1) \subseteq
   \partial U$ and $S_{\mathrm{final}} = \{+1\} \times (-1, 1) \subseteq \partial U$,
   $\mathcal{F}_U^\eta(S_{\mathrm{init}}) = +1 > 0$ and $\mathcal{F}_U^\eta(S_{\mathrm{final}}) =
   -1 < 0$ (and $\mathcal{F}_{\mathrm{lit}, U}^\eta$ takes $-1 < 0$ and $+1 > 0$), refuting line
   5124's pointwise Borel-subset nonnegativity claim under both sign conventions. -/
theorem exists_burgers_stationary_shock_sign_and_subset_counterexample_dim_two :
    let Ω : Opens (Euc (Fin 2)) :=
      ⟨{y | y.ofLp 0 ∈ Ioo (-2) 2 ∧ y.ofLp 1 ∈ Ioo (-2) 2},
        (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
          (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)⟩
    let U : Set (Euc (Fin 2)) := {y | y.ofLp 0 ∈ Ioo (-1) 1 ∧ y.ofLp 1 ∈ Ioo (-1) 1}
    let f : Fin 1 → Euc (Fin 1) → Euc (Fin 1) :=
      fun _ v ↦ EuclideanSpace.single 0 ((v.ofLp 0) ^ 2 / 2)
    let η : Euc (Fin 1) → ℝ := fun v ↦ (v.ofLp 0) ^ 2 / 2
    let q : Euc (Fin 1) → Euc (Fin 1) :=
      fun v ↦ EuclideanSpace.single 0 ((v.ofLp 0) ^ 3 / 3)
    ∃ (u : Euc (Fin 2) → Euc (Fin 1)) (S_init S_final : Set (Euc (Fin 2))),
      IsEntropySolution (Ω : Set (Euc (Fin 2))) univ f u ∧
      IsStrictlyConvexEntropyPair univ f η q ∧
      IsOpen U ∧ IsCompactlyContained U (Ω : Set (Euc (Fin 2))) ∧
      IsExtendedDivMeasure (Ω : Set (Euc (Fin 2)))
        (entropySpaceTimeField (Ω : Set (Euc (Fin 2))) η q u) ∧
      U ∈ adaptedOpenClass (Ω : Set (Euc (Fin 2)))
        (entropySpaceTimeField (Ω : Set (Euc (Fin 2))) η q u).variation ∧
      (-divMeasure (Ω : Set (Euc (Fin 2)))
        (entropySpaceTimeField (Ω : Set (Euc (Fin 2))) η q u)) U = 4 / 3 ∧
      cauchyEntropyFlux Ω (entropySpaceTimeField (Ω : Set (Euc (Fin 2))) η q u)
        U (frontier U) = 4 / 3 ∧
      cauchyEntropyFluxLiteral Ω (entropySpaceTimeField (Ω : Set (Euc (Fin 2))) η q u)
        U (frontier U) = -4 / 3 ∧
      cauchyEntropyFluxLiteral Ω (entropySpaceTimeField (Ω : Set (Euc (Fin 2))) η q u)
        U (frontier U) ≠ (-divMeasure (Ω : Set (Euc (Fin 2)))
          (entropySpaceTimeField (Ω : Set (Euc (Fin 2))) η q u)) U ∧
      MeasurableSet S_init ∧ S_init ⊆ frontier U ∧
      MeasurableSet S_final ∧ S_final ⊆ frontier U ∧
      cauchyEntropyFlux Ω (entropySpaceTimeField (Ω : Set (Euc (Fin 2))) η q u)
        U S_init = 1 ∧
      cauchyEntropyFlux Ω (entropySpaceTimeField (Ω : Set (Euc (Fin 2))) η q u)
        U S_final = -1 ∧
      cauchyEntropyFluxLiteral Ω (entropySpaceTimeField (Ω : Set (Euc (Fin 2))) η q u)
        U S_init < 0 ∧
      cauchyEntropyFlux Ω (entropySpaceTimeField (Ω : Set (Euc (Fin 2))) η q u)
        U S_final < 0 := by
  intro Ω U f η q
  let e1 : Euc (Fin 1) := EuclideanSpace.single 0 1
  let u : Euc (Fin 2) → Euc (Fin 1) := fun y ↦ if y.ofLp 1 < 0 then e1 else -e1
  have hrect_open (a₁ b₁ a₂ b₂ : ℝ) :
      IsOpen {y : Euc (Fin 2) | y.ofLp 0 ∈ Ioo a₁ b₁ ∧ y.ofLp 1 ∈ Ioo a₂ b₂} :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
  have hU_open : IsOpen U := hrect_open (-1) 1 (-1) 1
  have hΩ_bdd : Bornology.IsBounded (Ω : Set (Euc (Fin 2))) := by
    refine (isBounded_closedBall (x := (0 : Euc (Fin 2))) (r := 4)).subset fun y ⟨hy0, hy1⟩ ↦ ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0sq : y.ofLp 0 ^ 2 ≤ 4 := by nlinarith [hy0.1, hy0.2]
    have h1sq : y.ofLp 1 ^ 2 ≤ 4 := by nlinarith [hy1.1, hy1.2]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by simp only [Real.norm_eq_abs, sq_abs]; linarith⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Euc (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hU_cc : IsCompactlyContained U (Ω : Set (Euc (Fin 2))) := by
    let K : Set (Euc (Fin 2)) := closedBall 0 3 ∩
      {y | y.ofLp 0 ∈ Icc (-1) 1 ∧ y.ofLp 1 ∈ Icc (-1) 1}
    have hK_closed : IsClosed K := isClosed_closedBall.inter
      ((isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous))
    have hK_cpt : IsCompact K := isCompact_closedBall 0 3 |>.inter_right
      ((isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous))
    have hsub_K : U ⊆ K := fun y ⟨hy0, hy1⟩ ↦ ⟨by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0sq : y.ofLp 0 ^ 2 ≤ 1 := by nlinarith [hy0.1, hy0.2]
      have h1sq : y.ofLp 1 ^ 2 ≤ 1 := by nlinarith [hy1.1, hy1.2]
      exact Real.sqrt_le_iff.mpr
        ⟨by positivity, by simp only [Real.norm_eq_abs, sq_abs]; linarith⟩,
      ⟨Ioo_subset_Icc_self hy0, Ioo_subset_Icc_self hy1⟩⟩
    have hK_Ω : K ⊆ (Ω : Set (Euc (Fin 2))) := fun y ⟨_, hy0, hy1⟩ ↦
      ⟨⟨by linarith [hy0.1], by linarith [hy0.2]⟩, ⟨by linarith [hy1.1], by linarith [hy1.2]⟩⟩
    exact isCompactlyContained_iff.mpr
      ⟨hK_cpt.of_isClosed_subset isClosed_closure (closure_minimal hsub_K hK_closed),
        (closure_minimal hsub_K hK_closed).trans hK_Ω⟩
  have hshock_vol0 : volume {y : Euc (Fin 2) | y.ofLp 1 = 0} = 0 := by
    let S0 : Set (Euc (Fin 2)) := {y | y.ofLp 1 = 0}
    have hS0_m : MeasurableSet S0 :=
      (isClosed_eq (EuclideanSpace.proj 1).continuous continuous_const).measurableSet
    have h1 : (volume : Measure (ℝ × ℝ)) (univ ×ˢ ({0} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    change volume S0 = 0
    rw [← measurePreserving_prodToEuc2.measure_preimage hS0_m.nullMeasurableSet]
    refine measure_mono_null (fun p hp ↦ ?_) h1
    simp only [S0, mem_preimage, prodToEuc2_apply, Set.mem_ofPred_eq] at hp
    exact ⟨trivial, hp⟩
  have hsplit_rect {a b : ℝ} (hab : a ≤ b) {c : ℝ} (hc : 0 < c) {φ : Euc (Fin 2) → ℝ}
      (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) (vL vR : Euc (Fin 2)) :
      ∫ y in {y : Euc (Fin 2) | y.ofLp 0 ∈ Ioo a b ∧ y.ofLp 1 ∈ Ioo (-c) c},
          ⟪gradient φ y, if y.ofLp 1 < 0 then vL else vR⟫ =
        (∫ y in {y : Euc (Fin 2) | y.ofLp 0 ∈ Ioo a b ∧ y.ofLp 1 ∈ Ioo (-c) 0},
          ⟪gradient φ y, vL⟫) +
        (∫ y in {y : Euc (Fin 2) | y.ofLp 0 ∈ Ioo a b ∧ y.ofLp 1 ∈ Ioo 0 c},
          ⟪gradient φ y, vR⟫) := by
    let R := {y : Euc (Fin 2) | y.ofLp 0 ∈ Ioo a b ∧ y.ofLp 1 ∈ Ioo (-c) c}
    let RL := {y : Euc (Fin 2) | y.ofLp 0 ∈ Ioo a b ∧ y.ofLp 1 ∈ Ioo (-c) 0}
    let RR := {y : Euc (Fin 2) | y.ofLp 0 ∈ Ioo a b ∧ y.ofLp 1 ∈ Ioo 0 c}
    have hcont_g : Continuous (gradient φ) :=
      (InnerProductSpace.toDual ℝ (Euc (Fin 2))).symm.continuous.comp
        (hφ.continuous_fderiv one_ne_zero)
    have hmeas_piece : Measurable (fun y : Euc (Fin 2) ↦ if y.ofLp 1 < 0 then vL else vR) :=
      Measurable.ite (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const).measurableSet
        measurable_const measurable_const
    have hsupp_g : IsCompact (tsupport (gradient φ)) :=
      hcφ.isCompact.of_isClosed_subset (isClosed_tsupport (gradient φ))
        (closure_minimal (fun x hx ↦ by_contra fun hx' ↦ mem_support.mp hx (by
          rw [gradient, (notMem_tsupport_iff_eventuallyEq.mp hx').fderiv_eq (𝕜 := ℝ), fderiv_zero]
          simp))
          (isClosed_tsupport φ))
    obtain ⟨Mg, hMg⟩ := hsupp_g.bddAbove_image hcont_g.norm.continuousOn
    have hR_fin : volume R < ⊤ := by
      rw [volume_rect2_eq hab (by linarith : -c ≤ c)]
      exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict R) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hint_on : Integrable (fun y ↦ ⟪gradient φ y, if y.ofLp 1 < 0 then vL else vR⟫)
        (volume.restrict R) :=
      Integrable.of_bound (continuous_inner.comp_aestronglyMeasurable
        (hcont_g.aestronglyMeasurable.prodMk hmeas_piece.aestronglyMeasurable))
        (max Mg 0 * max ‖vL‖ ‖vR‖) (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]
          refine (abs_real_inner_le_norm _ _).trans
            (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
          · by_cases hy : y ∈ tsupport (gradient φ)
            · exact (hMg ⟨y, hy, rfl⟩).trans (le_max_left Mg 0)
            · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact le_max_right Mg 0
          · split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _])
    have hae_eq : (R : Set (Euc (Fin 2))) =ᵐ[volume] (RL ∪ RR : Set (Euc (Fin 2))) := by
      refine Filter.eventuallyEqSet_iff.mpr ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hshock_vol0] with y hy0
      simp only [R, RL, RR, mem_union, Set.mem_ofPred_eq, mem_Ioo]
      have hne : y.ofLp 1 ≠ 0 := hy0
      exact ⟨fun ⟨h0, h1, h2⟩ ↦ (lt_or_gt_of_ne hne).imp
        (fun hlt ↦ ⟨h0, h1, hlt⟩) (fun hgt ↦ ⟨h0, hgt, h2⟩),
        fun h ↦ h.elim (fun ⟨h0, h1, hlt⟩ ↦ ⟨h0, h1, hlt.trans hc⟩)
          (fun ⟨h0, hgt, h2⟩ ↦ ⟨h0, (neg_lt_zero.mpr hc).trans hgt, h2⟩)⟩
    have hd_LR : Disjoint RL RR := disjoint_left.mpr fun y hyL hyR ↦
      lt_irrefl (0 : ℝ) (hyR.2.1.trans hyL.2.2)
    have hRL_sub : RL ⊆ R := fun _ hy ↦ ⟨hy.1, hy.2.1, hy.2.2.trans hc⟩
    have hRR_sub : RR ⊆ R := fun _ hy ↦ ⟨hy.1, (neg_lt_zero.mpr hc).trans hy.2.1, hy.2.2⟩
    rw [setIntegral_congr_set hae_eq,
      setIntegral_union hd_LR (hrect_open a b 0 c).measurableSet
        (hint_on.mono_measure (Measure.restrict_mono hRL_sub le_rfl))
        (hint_on.mono_measure (Measure.restrict_mono hRR_sub le_rfl))]
    congr 1
    · exact setIntegral_congr_fun (hrect_open a b (-c) 0).measurableSet fun y hy ↦ by
        simp only [hy.2.2, ↓reduceIte]
    · exact setIntegral_congr_fun (hrect_open a b 0 c).measurableSet fun y hy ↦ by
        simp only [not_lt.mpr hy.2.1.le, ↓reduceIte]
  let proj0 : Euc (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hproj0 (z : Euc (Fin 1)) : proj0 z = z.ofLp 0 := rfl
  have hf_eq (j : Fin 1) : f j = fun v ↦ ((proj0 v) ^ 2 * (1 / 2 : ℝ)) • e1 := by
    funext v; ext i; rw [Subsingleton.elim i 0]
    simp [f, proj0, e1, EuclideanSpace.single]; ring
  have hq_eq : q = fun v ↦ ((proj0 v) ^ 3 * (1 / 3 : ℝ)) • e1 := by
    funext v; ext i; rw [Subsingleton.elim i 0]
    simp [q, proj0, e1, EuclideanSpace.single]; ring
  have hf_diff : ∀ j : Fin 1, Differentiable ℝ (f j) := fun j ↦ by
    rw [hf_eq j]
    exact ((proj0.differentiable.pow 2).mul_const (1 / 2 : ℝ)).smul_const e1
  have hfderiv_f (v : Euc (Fin 1)) : fderiv ℝ (f 0) v = proj0.smulRight (v.ofLp 0 • e1) := by
    have h1 := ((proj0.hasFDerivAt (x := v)).pow 2).const_smul (1 / 2 : ℝ) |>.smul_const e1
    have h2 : HasFDerivAt (f 0) (proj0.smulRight (v.ofLp 0 • e1)) v := by
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        rw [hf_eq 0]; dsimp; congr 1; ring)).congr_fderiv ?_
      ext w i; rw [Subsingleton.elim i 0]
      change (((1 / 2 : ℝ) • ((2 • proj0 v ^ (2 - 1)) • proj0)) w • e1).ofLp 0 =
        (proj0 w • (v.ofLp 0 • e1)).ofLp 0
      simp only [smul_apply, Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
        PiLp.smul_apply, hproj0]
      ring
    exact h2.fderiv
  -- 1. Strict convexity of quadratic entropy pair `(η, q)`:
  have hηq_strict : IsStrictlyConvexEntropyPair univ f η q := by
    have hη_cd : ContDiff ℝ 2 η := by
      have hη_eq : η = fun v : Euc (Fin 1) ↦ (proj0 v) ^ 2 * (1 / 2 : ℝ) := by
        funext z; dsimp [η, proj0]; ring
      rw [hη_eq]
      exact (proj0.contDiff.pow 2).mul contDiff_const
    have hq_diff : Differentiable ℝ q := by
      rw [hq_eq]
      exact ((proj0.differentiable.pow 3).mul_const (1 / 3 : ℝ)).smul_const e1
    have hfderiv_η (v : Euc (Fin 1)) : fderiv ℝ η v = v.ofLp 0 • proj0 := by
      have h1 := ((proj0.hasFDerivAt (x := v)).pow 2).const_smul (1 / 2 : ℝ)
      refine ((h1.congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by dsimp [η, proj0]; ring)).congr_fderiv ?_).fderiv
      ext w
      change ((1 / 2 : ℝ) • ((2 • proj0 v ^ (2 - 1)) • proj0)) w = (v.ofLp 0 • proj0) w
      simp only [smul_apply, Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
        hproj0]
      ring
    have hfderiv_q (v : Euc (Fin 1)) :
        fderiv ℝ (fun z ↦ (q z).ofLp 0) v = (v.ofLp 0) ^ 2 • proj0 := by
      have h1 := ((proj0.hasFDerivAt (x := v)).pow 3).const_smul (1 / 3 : ℝ)
      refine ((h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        change (q z).ofLp 0 = (1 / 3 : ℝ) * (proj0 z) ^ 3
        rw [hq_eq]; dsimp only [proj0]; simp [e1, EuclideanSpace.single]; ring)).congr_fderiv
          ?_).fderiv
      ext w
      change ((1 / 3 : ℝ) • ((3 • proj0 v ^ (3 - 1)) • proj0)) w = ((v.ofLp 0) ^ 2 • proj0) w
      simp only [smul_apply, Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, hproj0]
      ring
    have hhess (v w : Euc (Fin 1)) : fderiv ℝ (fderiv ℝ η) v w w = (w.ofLp 0) ^ 2 := by
      have heq_fn : fderiv ℝ η = ⇑(proj0.smulRight proj0) :=
        funext fun z ↦ by rw [hfderiv_η, ContinuousLinearMap.smulRight_apply, hproj0]
      rw [heq_fn, ContinuousLinearMap.fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, hproj0, sq]
    refine ⟨⟨⟨hη_cd.differentiable (by simp), hq_diff, hf_diff, fun j v ↦ ?_⟩, hη_cd,
      fun v _ w ↦ by rw [hhess]; positivity⟩, fun v _ w hw ↦ ?_⟩
    · rw [Subsingleton.elim j 0, hfderiv_q v, hfderiv_η v, hfderiv_f v]
      ext w
      change ((v.ofLp 0) ^ 2 • proj0) w =
        (v.ofLp 0 • proj0) (proj0.smulRight (v.ofLp 0 • e1) w)
      dsimp only [proj0]
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, e1,
        EuclideanSpace.single]
      simp [sq]; ring
    · rw [hhess]
      have hw0 : w.ofLp 0 ≠ 0 := fun h0 ↦ hw (by ext k; fin_cases k; exact h0)
      positivity
  -- 2. `u` is a Lax entropy solution for ALL C^2 convex entropy pairs on `ℝ`:
  have hu_meas : Measurable u :=
    Measurable.ite
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
        continuous_const).measurableSet
      measurable_const measurable_const
  have hint_pair_u {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : Euc (Fin 1) → E) : Integrable (fun y ↦ g (u y)) (volume.restrict (Ω : Set _)) := by
    have hm : StronglyMeasurable (fun y ↦ g (u y)) := by
      have heq : (fun y ↦ g (u y)) = fun y ↦ if y.ofLp 1 < 0 then g e1 else g (-e1) :=
        funext fun y ↦ by dsimp only [u]; split_ifs <;> rfl
      rw [heq]
      exact StronglyMeasurable.ite
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          continuous_const).measurableSet
        stronglyMeasurable_const stronglyMeasurable_const
    exact Integrable.of_bound hm.aestronglyMeasurable (max ‖g e1‖ ‖g (-e1)‖)
      (ae_of_all _ fun y ↦ by
        dsimp only [u]; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _])
  have hconc_wd (g : Euc (Fin 2) → Euc (Fin 2)) :
      IsConcentratedOn ((volume.restrict (Ω : Set _)).withDensityᵥ g) (Ω : Set _) := by
    rw [isConcentratedOn_iff]
    refine nonpos_iff_eq_zero.mp ((Measure.variation_withDensityᵥ_le _ _ _).trans_eq ?_)
    rw [withDensity_apply _ Ω.isOpen.measurableSet.compl,
      Measure.restrict_restrict Ω.isOpen.measurableSet.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have heval_Ω_piece (vL vR : Euc (Fin 2)) {φ : Euc (Fin 2) → ℝ} (hφ : ContDiff ℝ 1 φ)
      (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ (Ω : Set _)) :
      ∫ y in (Ω : Set _), ⟪gradient φ y, if y.ofLp 1 < 0 then vL else vR⟫ =
        (vL.ofLp 1 - vR.ofLp 1) * ∫ t in Ioo (-2) 2, φ !₂[t, 0] := by
    have hbd0_t (t : ℝ) : φ !₂[t, 2] = 0 ∧ φ !₂[t, -2] = 0 :=
      ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ by have h := hsφ hm; simp [Ω] at h,
       image_eq_zero_of_notMem_tsupport fun hm ↦ by have h := hsφ hm; simp [Ω] at h⟩
    have hbd0_x (x : ℝ) : φ !₂[2, x] = 0 ∧ φ !₂[-2, x] = 0 :=
      ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ by have h := hsφ hm; simp [Ω] at h,
       image_eq_zero_of_notMem_tsupport fun hm ↦ by have h := hsφ hm; simp [Ω] at h⟩
    change ∫ y in {y : Euc (Fin 2) | y.ofLp 0 ∈ Ioo (-2) 2 ∧ y.ofLp 1 ∈ Ioo (-2) 2},
      ⟪gradient φ y, if y.ofLp 1 < 0 then vL else vR⟫ = _
    rw [hsplit_rect (by norm_num : (-2 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 2) hφ hcφ vL vR,
      setIntegral_rect2_gradient hφ (by norm_num) (by norm_num) vL,
      setIntegral_rect2_gradient hφ (by norm_num) (by norm_num) vR]
    simp_rw [(hbd0_x _).1, (hbd0_x _).2, (hbd0_t _).1, (hbd0_t _).2, sub_zero, zero_sub,
      integral_zero, integral_neg, mul_zero, zero_add, mul_neg]
    ring
  have hsol : IsEntropySolution (Ω : Set (Euc (Fin 2))) univ f u := by
    refine ⟨Ω.isOpen, hf_diff, ae_of_all _ fun _ ↦ trivial, fun i ↦ hint_pair_u _,
      fun η₀ q₀ hconv hint_ηq ↦ ⟨Ω.isOpen, hconc_wd _, fun φ hφ hc hs hφ_nn ↦ ?_⟩⟩
    obtain ⟨⟨hη₀_diff, hq₀_diff, _, hcompat⟩, hη₀_cd, hhess_nn⟩ := hconv
    let emb : ℝ → Euc (Fin 1) := fun s ↦ s • e1
    have hemb_hd (s : ℝ) : HasDerivAt emb e1 s :=
      ((hasDerivAt_id s).smul_const e1).congr_deriv (by simp)
    let H : ℝ → ℝ := fun s ↦ η₀ (emb s)
    let H1 : ℝ → ℝ := fun s ↦ fderiv ℝ η₀ (emb s) e1
    let Q0 : ℝ → ℝ := fun s ↦ (q₀ (emb s)).ofLp 0
    have hH1_hd (s : ℝ) : HasDerivAt H1 (fderiv ℝ (fderiv ℝ η₀) (emb s) e1 e1) s := by
      have hf2_diff : Differentiable ℝ (fderiv ℝ η₀) :=
        (hη₀_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
      have hcomp := (hf2_diff (emb s)).hasFDerivAt.comp_hasDerivAt s (hemb_hd s)
      exact (ContinuousLinearMap.apply ℝ ℝ e1).hasFDerivAt.comp_hasDerivAt s hcomp
    have hQ0_hd (s : ℝ) : HasDerivAt Q0 (s * H1 s) s := by
      have hq_coord : Differentiable ℝ (fun v : Euc (Fin 1) ↦ (q₀ v).ofLp 0) :=
        proj0.differentiable.comp hq₀_diff
      have hcomp := (hq_coord (emb s)).hasFDerivAt.comp_hasDerivAt s (hemb_hd s)
      refine hcomp.congr_deriv ?_
      rw [hcompat 0 (emb s), ContinuousLinearMap.comp_apply, hfderiv_f (emb s)]
      change fderiv ℝ η₀ (emb s) ((proj0 e1) • ((emb s).ofLp 0 • e1)) = s * H1 s
      dsimp only [proj0]
      simp only [H1, emb, map_smul, smul_eq_mul, PiLp.smul_apply, e1, EuclideanSpace.single]
      simp
    let g : ℝ → ℝ := fun s ↦ Q0 s - H1 s * ((s ^ 2 - 1) / 2)
    have hg_hd (s : ℝ) : HasDerivAt g
        (fderiv ℝ (fderiv ℝ η₀) (emb s) e1 e1 * ((1 - s ^ 2) / 2)) s := by
      have hp : HasDerivAt (fun r : ℝ ↦ (r ^ 2 - 1) / 2) s s := by
        have h1 := ((hasDerivAt_id s).pow 2).sub_const 1 |>.div_const 2
        exact h1.congr_deriv (by
          simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, id_eq]; ring)
      have hmul := (hH1_hd s).mul hp
      exact (hQ0_hd s).sub hmul |>.congr_deriv (by ring)
    have hg_mono : MonotoneOn g (Icc (-1) 1) := by
      have hg_diff : Differentiable ℝ g := fun s ↦ (hg_hd s).differentiableAt
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1) hg_diff.continuous.continuousOn
        hg_diff.differentiableOn fun s hsI ↦ ?_
      rw [interior_Icc] at hsI
      rw [(hg_hd s).deriv]
      exact mul_nonneg (hhess_nn (emb s) trivial e1)
        (div_nonneg (by nlinarith [hsI.1, hsI.2]) (by positivity))
    have hQ_nonneg : 0 ≤ Q0 1 - Q0 (-1) := by
      have hle := hg_mono (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)
        (by norm_num : (1 : ℝ) ∈ Icc (-1) 1) (by norm_num)
      dsimp only [g] at hle
      norm_num at hle
      linarith
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    rw [entropySpaceTimeField_def,
      VectorMeasure.integral_withDensityᵥ (innerSL ℝ) hint_ηq
        (integrable_grad_vecM_cons _ hφ1 hc)]
    let vL0 : Euc (Fin 2) := spaceTimeVec (η₀ e1) (q₀ e1)
    let vR0 : Euc (Fin 2) := spaceTimeVec (η₀ (-e1)) (q₀ (-e1))
    have hfun_eq : (fun y : Euc (Fin 2) ↦ innerSL ℝ (gradient φ y)
        (spaceTimeVec (η₀ (u y)) (q₀ (u y)))) =
        fun y ↦ ⟪gradient φ y, if y.ofLp 1 < 0 then vL0 else vR0⟫ := by
      funext y; dsimp only [u, vL0, vR0, innerSL_apply_apply]; split_ifs <;> rfl
    rw [hfun_eq, heval_Ω_piece vL0 vR0 hφ1 hc hs]
    have hv_diff : vL0.ofLp 1 - vR0.ofLp 1 = Q0 1 - Q0 (-1) := by
      have he1_pos : (1 : ℝ) • e1 = e1 := one_smul ℝ e1
      have he1_neg : (-1 : ℝ) • e1 = -e1 := neg_one_smul ℝ e1
      change (q₀ e1).ofLp 0 - (q₀ (-e1)).ofLp 0 =
        (q₀ ((1 : ℝ) • e1)).ofLp 0 - (q₀ ((-1 : ℝ) • e1)).ofLp 0
      rw [he1_pos, he1_neg]
    rw [hv_diff]
    exact mul_nonneg hQ_nonneg (setIntegral_nonneg measurableSet_Ioo fun t _ ↦ hφ_nn !₂[t, 0])
  -- 3. Explicit divergence of `G_η = entropySpaceTimeField Ω η q u`:
  let G_η : VecM 2 := entropySpaceTimeField (Ω : Set _) η q u
  let vL : Euc (Fin 2) := !₂[1 / 2, 1 / 3]
  let vR : Euc (Fin 2) := !₂[1 / 2, -1 / 3]
  have hG_vec_eq (y : Euc (Fin 2)) :
      spaceTimeVec (η (u y)) (q (u y)) = if y.ofLp 1 < 0 then vL else vR := by
    dsimp only [u, η, q, vL, vR]
    split_ifs <;> (ext k; fin_cases k <;> norm_num [e1, spaceTimeVec_def, EuclideanSpace.single])
  have hint_G : Integrable (fun y ↦ spaceTimeVec (η (u y)) (q (u y)))
      (volume.restrict (Ω : Set _)) := hint_pair_u (fun v ↦ spaceTimeVec (η v) (q v))
  let γ_shock : ℝ → Euc (Fin 2) := fun t ↦ !₂[t, 0]
  have hγ_shock_cont : Continuous γ_shock :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  let μ_shock : Measure (Euc (Fin 2)) := (volume.restrict (Ioo (-2 : ℝ) 2)).map γ_shock
  have : IsFiniteMeasure (volume.restrict (Ioo (-2 : ℝ) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have : IsFiniteMeasure μ_shock := Measure.isFiniteMeasure_map _ _
  let σ_η : SignM 2 := (2 / 3 : ℝ) • μ_shock.toSignedMeasure
  have hσ_η_conc : IsConcentratedOn σ_η (Ω : Set _) := by
    refine (?_ : IsConcentratedOn μ_shock.toSignedMeasure (Ω : Set _)).smul (2 / 3 : ℝ)
    rw [isConcentratedOn_iff, Measure.variation_toSignedMeasure,
      Measure.map_apply hγ_shock_cont.measurable Ω.isOpen.measurableSet.compl]
    have hemp : Ioo (-2 : ℝ) 2 ∩ γ_shock ⁻¹' (Ω : Set _)ᶜ = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Ioo, mem_preimage, mem_compl_iff, mem_empty_iff_false,
        iff_false, not_and, not_not]
      intro ht; exact ⟨ht, by norm_num [γ_shock]⟩
    rw [Measure.restrict_apply (hγ_shock_cont.measurable Ω.isOpen.measurableSet.compl),
      inter_comm, hemp, measure_empty]
  have hσ_η_int {φ : Euc (Fin 2) → ℝ} (hφ_cont : Continuous φ) :
      ∫ᵛ y, φ y ∂[mulRR; σ_η] = (2 / 3 : ℝ) * ∫ t in Ioo (-2) 2, φ !₂[t, 0] := by
    rw [VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_mul_toSignedMeasure,
      integral_map hγ_shock_cont.measurable.aemeasurable hφ_cont.aestronglyMeasurable,
      smul_eq_mul]
  have hG_div_pair : IsExtendedDivMeasure (Ω : Set _) G_η ∧
      divMeasure (Ω : Set _) G_η = -σ_η := by
    refine isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq Ω.isOpen
      (hconc_wd _) hσ_η_conc.neg fun φ hφ hc hs ↦ ?_
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    rw [VectorMeasure.integral_neg_vectorMeasure, hσ_η_int hφ.continuous,
      VectorMeasure.integral_withDensityᵥ (innerSL ℝ) hint_G (integrable_grad_vecM_cons _ hφ1 hc)]
    have hfun_eq : (fun y : Euc (Fin 2) ↦ innerSL ℝ (gradient φ y)
        (spaceTimeVec (η (u y)) (q (u y)))) =
        fun y ↦ ⟪gradient φ y, if y.ofLp 1 < 0 then vL else vR⟫ := by
      funext y; rw [hG_vec_eq y]; rfl
    rw [hfun_eq, heval_Ω_piece vL vR hφ1 hc hs]
    have hv : vL.ofLp 1 - vR.ofLp 1 = 2 / 3 := by norm_num [vL, vR]
    rw [hv]
  have hG_dm : IsExtendedDivMeasure (Ω : Set _) G_η := hG_div_pair.1
  have hneg_div_eq : -divMeasure (Ω : Set _) G_η = σ_η := by
    rw [hG_div_pair.2, neg_neg]
  have hσ_U : (-divMeasure (Ω : Set _) G_η) U = 4 / 3 := by
    rw [hneg_div_eq]
    simp only [σ_η, _root_.smul_apply, Measure.toSignedMeasure_apply_measurable
      hU_open.measurableSet, Measure.real_def, smul_eq_mul, μ_shock,
      Measure.map_apply hγ_shock_cont.measurable hU_open.measurableSet,
      Measure.restrict_apply (hγ_shock_cont.measurable hU_open.measurableSet)]
    have hpre : γ_shock ⁻¹' U ∩ Ioo (-2 : ℝ) 2 = Ioo (-1 : ℝ) 1 := by
      ext t; simp only [U, γ_shock, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, mem_Ioo]
      exact ⟨fun ⟨⟨h1, _⟩, _⟩ ↦ h1,
        fun ⟨h1, h2⟩ ↦ ⟨⟨⟨h1, h2⟩, by norm_num⟩, ⟨by linarith, by linarith⟩⟩⟩
    rw [hpre, Real.volume_Ioo]
    norm_num
  -- 4. `U ∈ adaptedOpenClass (Ω : Set _) G_η.variation`:
  have hvar_G_le : G_η.variation ≤ volume.restrict (Ω : Set _) := fun B ↦ by
    dsimp only [G_η]; rw [entropySpaceTimeField_def]
    refine (Measure.variation_withDensityᵥ_le _ _ B).trans ?_
    refine ((withDensity_mono (Eventually.of_forall fun y ↦ ?_)) B).trans_eq
      (by rw [withDensity_one])
    rw [Pi.one_apply, hG_vec_eq y]
    have hnormL : ‖vL‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      exact Real.sqrt_le_one.mpr (by norm_num [vL])
    have hnormR : ‖vR‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      exact Real.sqrt_le_one.mpr (by norm_num [vR])
    split_ifs
    · rw [← ENNReal.ofReal_toReal eNorm_ne_top, toReal_eNorm]
      exact ENNReal.ofReal_le_one.mpr hnormL
    · rw [← ENNReal.ofReal_toReal eNorm_ne_top, toReal_eNorm]
      exact ENNReal.ofReal_le_one.mpr hnormR
  have hU_ad : U ∈ adaptedOpenClass (Ω : Set _) G_η.variation := by
    refine mem_adaptedOpenClass.mpr ⟨hU_open, hU_cc, ?_⟩
    refine (collarLimInf_le_collarLimSup _ _).trans_lt ?_
    rw [collarLimSup_eq_limsup_sdiff_parallelSet]
    refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) ?_) (by norm_num : (8 : ℝ≥0∞) < ⊤)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε_pos, hε_lt⟩
    let U_in : Set (Euc (Fin 2)) :=
      {y | y.ofLp 0 ∈ Ioo (-(1 - ε)) (1 - ε) ∧ y.ofLp 1 ∈ Ioo (-(1 - ε)) (1 - ε)}
    have hU_in_open : IsOpen U_in := hrect_open _ _ _ _
    have hU_in_sub_par : U_in ⊆ parallelSet U ε := fun y ⟨hy0, hy1⟩ ↦ by
      have hyU : y ∈ U := ⟨⟨by linarith [hy0.1], by linarith [hy0.2]⟩,
        ⟨by linarith [hy1.1], by linarith [hy1.2]⟩⟩
      rw [parallelSet_of_pos U hε_pos]
      refine ⟨hyU, ?_⟩
      have hfr_ne : (frontier U).Nonempty := by
        refine ⟨!₂[1, 0], ?_⟩
        rw [hU_open.frontier_eq]
        refine ⟨mem_closure_iff_seq_limit.mpr ⟨fun k : ℕ ↦ !₂[1 - 1 / ((k : ℝ) + 2), 0],
          fun k ↦ ⟨⟨?_, ?_⟩, by norm_num⟩, ?_⟩, fun h ↦ by norm_num [U] at h⟩
        · change -1 < 1 - 1 / ((k : ℝ) + 2)
          have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have hle : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hk.le
          linarith
        · change 1 - 1 / ((k : ℝ) + 2) < 1
          have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
          linarith
        · refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
          fin_cases i
          · dsimp
            have ht := tendsto_const_nhds (x := (1 : ℝ)).sub
              ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
            rw [sub_zero] at ht
            exact ht.congr fun k ↦ by dsimp only [Function.comp_apply]; push_cast; ring
          · exact tendsto_const_nhds
      have hfr_cpt : IsCompact (frontier U) :=
        hU_cc.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
      obtain ⟨z, hz_fr, hz_eq⟩ := hfr_cpt.exists_infEDist_eq_edist hfr_ne y
      rw [hz_eq, edist_dist]
      refine ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε_pos.le |>.mpr ?_
      have hz_notU : z ∉ U := (hU_open.frontier_eq ▸ hz_fr).2
      have hcoord : ε < |y.ofLp 0 - z.ofLp 0| ∨ ε < |y.ofLp 1 - z.ofLp 1| := by
        by_contra! hle
        apply hz_notU
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          linarith [(abs_le.mp hle.1).1, (abs_le.mp hle.1).2,
            (abs_le.mp hle.2).1, (abs_le.mp hle.2).2, hy0.1, hy0.2, hy1.1, hy1.2]
      rcases hcoord with hc0 | hc1
      · refine hc0.trans_le ?_
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (by simp only [Real.dist_eq, sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))
      · refine hc1.trans_le ?_
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (by simp only [Real.dist_eq, sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _))
    have hU_in_sub_U : U_in ⊆ U := fun y ⟨hy0, hy1⟩ ↦
      ⟨⟨by linarith [hy0.1], by linarith [hy0.2]⟩, ⟨by linarith [hy1.1], by linarith [hy1.2]⟩⟩
    have hvol_diff : volume (U \ U_in) = ENNReal.ofReal (8 * ε - 4 * ε ^ 2) := by
      have hunion : U_in ∪ (U \ U_in) = U := union_sdiff_cancel hU_in_sub_U
      have hm : volume (U_in ∪ (U \ U_in)) = volume U_in + volume (U \ U_in) :=
        measure_union disjoint_sdiff_self_right
          (hU_open.measurableSet.diff hU_in_open.measurableSet)
      rw [hunion, volume_rect2_eq (by norm_num) (by norm_num),
        volume_rect2_eq (by linarith : -(1 - ε) ≤ 1 - ε) (by linarith : -(1 - ε) ≤ 1 - ε)] at hm
      have hcalc : (1 - (-1) : ℝ) * (1 - (-1)) =
          (1 - ε - -(1 - ε)) * (1 - ε - -(1 - ε)) + (8 * ε - 4 * ε ^ 2) := by ring
      rw [hcalc, ENNReal.ofReal_add (by nlinarith) (by nlinarith)] at hm
      exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hm.symm
    have hmeas_le : G_η.variation (U \ parallelSet U ε) ≤ ENNReal.ofReal (8 * ε) :=
      ((hvar_G_le _).trans (Measure.restrict_le_self _)).trans
        ((measure_mono (sdiff_subset_sdiff subset_rfl hU_in_sub_par)).trans
          (hvol_diff.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith))))
    refine (mul_le_mul_right hmeas_le _).trans ?_
    have h8 : ε⁻¹ * (8 * ε) = 8 := by field_simp [hε_pos.ne']
    rw [← ENNReal.ofReal_mul (by positivity), h8]
    simp
  -- 5. Explicit normal-trace measure `ν_U` on `frontier U` and evaluations on `S_init`, `S_final`:
  let γ_init : ℝ → Euc (Fin 2) := fun x ↦ !₂[-1, x]
  let γ_final : ℝ → Euc (Fin 2) := fun x ↦ !₂[1, x]
  let γ_left : ℝ → Euc (Fin 2) := fun t ↦ !₂[t, -1]
  let γ_right : ℝ → Euc (Fin 2) := fun t ↦ !₂[t, 1]
  have hcont_init : Continuous γ_init :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  have hcont_final : Continuous γ_final :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  have hcont_left : Continuous γ_left :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  have hcont_right : Continuous γ_right :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  let μI : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  have : IsFiniteMeasure μI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  let m_init : Measure (Euc (Fin 2)) := μI.map γ_init
  let m_final : Measure (Euc (Fin 2)) := μI.map γ_final
  let m_left : Measure (Euc (Fin 2)) := μI.map γ_left
  let m_right : Measure (Euc (Fin 2)) := μI.map γ_right
  have : IsFiniteMeasure m_init := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure m_final := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure m_left := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure m_right := Measure.isFiniteMeasure_map _ _
  let ν_U : SignM 2 :=
    (1 / 2 : ℝ) • m_init.toSignedMeasure -
    (1 / 2 : ℝ) • m_final.toSignedMeasure +
    (1 / 3 : ℝ) • m_left.toSignedMeasure +
    (1 / 3 : ℝ) • m_right.toSignedMeasure
  have hconc_edge {γ : ℝ → Euc (Fin 2)} (hγ : Continuous γ)
      (hsub : ∀ s ∈ Ioo (-1 : ℝ) 1, γ s ∈ (Ω : Set _)) (c : ℝ) :
      IsConcentratedOn (c • (μI.map γ).toSignedMeasure) (Ω : Set _) := by
    have : IsFiniteMeasure (μI.map γ) := Measure.isFiniteMeasure_map _ _
    refine (?_ : IsConcentratedOn (μI.map γ).toSignedMeasure (Ω : Set _)).smul c
    rw [isConcentratedOn_iff, Measure.variation_toSignedMeasure,
      Measure.map_apply hγ.measurable Ω.isOpen.measurableSet.compl,
      Measure.restrict_apply (hγ.measurable Ω.isOpen.measurableSet.compl)]
    have hemp : γ ⁻¹' (Ω : Set _)ᶜ ∩ Ioo (-1 : ℝ) 1 = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun s ⟨hnot, hs⟩ ↦ hnot (hsub s hs)
    rw [hemp, measure_empty]
  have hν_U_conc : IsConcentratedOn ν_U (Ω : Set _) :=
    (((hconc_edge hcont_init (fun x hx ↦ ⟨by norm_num [γ_init],
        by change x ∈ Ioo (-2 : ℝ) 2; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩) _).sub
      (hconc_edge hcont_final (fun x hx ↦ ⟨by norm_num [γ_final],
        by change x ∈ Ioo (-2 : ℝ) 2; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩) _)).add
      (hconc_edge hcont_left (fun t ht ↦
        ⟨by change t ∈ Ioo (-2 : ℝ) 2; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          by norm_num [γ_left]⟩) _)).add
      (hconc_edge hcont_right (fun t ht ↦
        ⟨by change t ∈ Ioo (-2 : ℝ) 2; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          by norm_num [γ_right]⟩) _)
  have hν_U_nt : HasNormalTraceMeasure (Ω : Set _) G_η U ν_U := by
    refine hasNormalTraceMeasure_iff.mpr ⟨hν_U_conc, fun φ hφ hcφ _ ↦ ?_⟩
    have hφ_int (σ : SignM 2) : σ.Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hcφ
    have hedge_int {γ : ℝ → Euc (Fin 2)} (hγ : Continuous γ) (c : ℝ) :
        ∫ᵛ y, φ y ∂[mulRR; c • (μI.map γ).toSignedMeasure] =
          c * ∫ s in Ioo (-1) 1, φ (γ s) := by
      have : IsFiniteMeasure (μI.map γ) := Measure.isFiniteMeasure_map _ _
      rw [VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_mul_toSignedMeasure,
        integral_map hγ.measurable.aemeasurable hφ.continuous.aestronglyMeasurable,
        smul_eq_mul]
    have hrhs : ∫ᵛ y, φ y ∂[mulRR; ν_U] =
        (1 / 2 : ℝ) * (∫ x in Ioo (-1) 1, φ !₂[-1, x]) -
        (1 / 2 : ℝ) * (∫ x in Ioo (-1) 1, φ !₂[1, x]) +
        (1 / 3 : ℝ) * (∫ t in Ioo (-1) 1, φ !₂[t, -1]) +
        (1 / 3 : ℝ) * (∫ t in Ioo (-1) 1, φ !₂[t, 1]) := by
      simp only [ν_U]
      rw [VectorMeasure.integral_add_vectorMeasure (hφ_int _) (hφ_int _),
        VectorMeasure.integral_add_vectorMeasure (hφ_int _) (hφ_int _),
        VectorMeasure.integral_sub_vectorMeasure (hφ_int _) (hφ_int _),
        hedge_int hcont_init, hedge_int hcont_final, hedge_int hcont_left, hedge_int hcont_right]
    rw [hrhs, normalTraceC1_def]
    have hgrad_U : ∫ᵛ y, U.indicator (gradient φ) y ∂[innerSL ℝ; G_η] =
        ∫ y in U, ⟪gradient φ y, if y.ofLp 1 < 0 then vL else vR⟫ := by
      dsimp only [G_η]; rw [entropySpaceTimeField_def,
        VectorMeasure.integral_withDensityᵥ (innerSL ℝ) hint_G
          ((integrable_grad_vecM_cons _ hφ hcφ).indicator hU_open.measurableSet)]
      have hsub_ind : ∀ y ∈ (Ω : Set _),
          innerSL ℝ (U.indicator (gradient φ) y) (spaceTimeVec (η (u y)) (q (u y))) =
            U.indicator (fun z ↦ ⟪gradient φ z, if z.ofLp 1 < 0 then vL else vR⟫) y := fun y _ ↦ by
        by_cases hyU : y ∈ U
        · simp only [indicator_of_mem hyU, hG_vec_eq y, innerSL_apply_apply]
        · simp [hyU]
      rw [setIntegral_congr_fun Ω.isOpen.measurableSet hsub_ind,
        integral_indicator hU_open.measurableSet,
        Measure.restrict_restrict hU_open.measurableSet,
        inter_eq_self_of_subset_left hU_cc.subset]
    have hcont_f1 : Continuous (fun x : ℝ ↦ φ !₂[1, x]) := hφ.continuous.comp hcont_final
    have hcont_fm1 : Continuous (fun x : ℝ ↦ φ !₂[-1, x]) := hφ.continuous.comp hcont_init
    have hcont_t1 : Continuous (fun t : ℝ ↦ φ !₂[t, 1]) := hφ.continuous.comp hcont_right
    have hcont_tm1 : Continuous (fun t : ℝ ↦ φ !₂[t, -1]) := hφ.continuous.comp hcont_left
    have hcont_t0 : Continuous (fun t : ℝ ↦ φ !₂[t, 0]) := hφ.continuous.comp hγ_shock_cont
    have hint_I {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} : IntegrableOn g (Ioo a b) :=
      hg.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
    have hsplit_I (g : ℝ → ℝ) (hg : Continuous g) :
        (∫ x in Ioo (-1 : ℝ) 0, g x) + (∫ x in Ioo (0 : ℝ) 1, g x) =
          ∫ x in Ioo (-1 : ℝ) 1, g x := by
      have hae_I : (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1 : Set ℝ) =ᵐ[volume] Ioo (-1 : ℝ) 1 := by
        refine Filter.eventuallyEqSet_iff.mpr ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp
          (Real.volume_singleton : volume ({0} : Set ℝ) = 0)] with x hx0
        simp only [mem_union, mem_Ioo]
        have hne : x ≠ 0 := hx0
        exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩),
          fun ⟨h1, h2⟩ ↦ (lt_or_gt_of_ne hne).imp (fun hlt ↦ ⟨h1, hlt⟩) (fun hgt ↦ ⟨hgt, h2⟩)⟩
      rw [setIntegral_congr_set hae_I.symm,
        setIntegral_union (disjoint_left.mpr fun x (h1 : x ∈ Ioo (-1 : ℝ) 0)
            (h2 : x ∈ Ioo (0 : ℝ) 1) ↦ lt_irrefl (0 : ℝ) (h2.1.trans h1.2))
          measurableSet_Ioo (hint_I hg) (hint_I hg)]
    have hgrad_eval : ∫ y in U, ⟪gradient φ y, if y.ofLp 1 < 0 then vL else vR⟫ =
        (1 / 2 : ℝ) * ((∫ x in Ioo (-1) 1, φ !₂[1, x]) - (∫ x in Ioo (-1) 1, φ !₂[-1, x])) +
        (2 / 3 : ℝ) * (∫ t in Ioo (-1) 1, φ !₂[t, 0]) -
        (1 / 3 : ℝ) * (∫ t in Ioo (-1) 1, φ !₂[t, -1]) -
        (1 / 3 : ℝ) * (∫ t in Ioo (-1) 1, φ !₂[t, 1]) := by
      change ∫ y in {y : Euc (Fin 2) | y.ofLp 0 ∈ Ioo (-1) 1 ∧ y.ofLp 1 ∈ Ioo (-1) 1},
        ⟪gradient φ y, if y.ofLp 1 < 0 then vL else vR⟫ = _
      rw [hsplit_rect (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1) hφ hcφ vL vR,
        setIntegral_rect2_gradient hφ (by norm_num) (by norm_num) vL,
        setIntegral_rect2_gradient hφ (by norm_num) (by norm_num) vR,
        integral_sub (hint_I hcont_f1) (hint_I hcont_fm1),
        integral_sub (hint_I hcont_f1) (hint_I hcont_fm1),
        integral_sub (hint_I hcont_t0) (hint_I hcont_tm1),
        integral_sub (hint_I hcont_t1) (hint_I hcont_t0)]
      have hs1 := hsplit_I _ hcont_f1
      have hs2 := hsplit_I _ hcont_fm1
      have hv0L : vL.ofLp 0 = 1 / 2 := rfl
      have hv1L : vL.ofLp 1 = 1 / 3 := rfl
      have hv0R : vR.ofLp 0 = 1 / 2 := rfl
      have hv1R : vR.ofLp 1 = -1 / 3 := rfl
      rw [hv0L, hv1L, hv0R, hv1R]
      linarith
    have hdiv_U : ∫ᵛ y, U.indicator φ y ∂[mulRR; divMeasure (Ω : Set _) G_η] =
        -(2 / 3 : ℝ) * ∫ t in Ioo (-1) 1, φ !₂[t, 0] := by
      rw [hG_div_pair.2, VectorMeasure.integral_neg_vectorMeasure,
        VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_mul_toSignedMeasure,
        integral_map hγ_shock_cont.measurable.aemeasurable
          (hφ.continuous.aestronglyMeasurable.indicator hU_open.measurableSet),
        smul_eq_mul]
      have hind_shock : (fun t : ℝ ↦ U.indicator φ (γ_shock t)) =
          (Ioo (-1 : ℝ) 1).indicator (fun t ↦ φ !₂[t, 0]) := by
        funext t
        by_cases ht : t ∈ Ioo (-1 : ℝ) 1
        · have htU : γ_shock t ∈ U := ⟨ht, by norm_num [γ_shock]⟩
          simp only [indicator_of_mem htU, indicator_of_mem ht, γ_shock]
        · have htU : γ_shock t ∉ U := fun h ↦ ht h.1
          simp only [indicator_of_notMem htU, indicator_of_notMem ht]
      rw [hind_shock, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo (by norm_num) (by norm_num))]
      ring
    rw [hgrad_U, hgrad_eval, hdiv_U]
    ring
  let S_init : Set (Euc (Fin 2)) := {y | y.ofLp 0 = -1 ∧ y.ofLp 1 ∈ Ioo (-1) 1}
  let S_final : Set (Euc (Fin 2)) := {y | y.ofLp 0 = 1 ∧ y.ofLp 1 ∈ Ioo (-1) 1}
  have hS_init_meas : MeasurableSet S_init :=
    (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      continuous_const).measurableSet.inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet
  have hS_final_meas : MeasurableSet S_final :=
    (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      continuous_const).measurableSet.inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet
  have hS_init_fr : S_init ⊆ frontier U := fun y ⟨hy0, hy1⟩ ↦ by
    rw [hU_open.frontier_eq]
    refine ⟨mem_closure_iff_seq_limit.mpr ⟨fun k : ℕ ↦ !₂[-1 + 1 / ((k : ℝ) + 2), y.ofLp 1],
      fun k ↦ ⟨⟨?_, ?_⟩, hy1⟩, ?_⟩, fun h ↦ by linarith [h.1.1]⟩
    · change -1 < -1 + 1 / ((k : ℝ) + 2)
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    · change -1 + 1 / ((k : ℝ) + 2) < 1
      have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hle : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hk.le
      linarith
    · change Tendsto _ atTop (𝓝 (WithLp.toLp 2 y.ofLp))
      refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
      fin_cases i
      · dsimp; rw [hy0]
        have ht := (tendsto_const_nhds (x := (-1 : ℝ))).add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
        rw [add_zero] at ht
        exact ht.congr fun k ↦ by dsimp only [Function.comp_apply]; push_cast; ring
      · exact tendsto_const_nhds
  have hS_final_fr : S_final ⊆ frontier U := fun y ⟨hy0, hy1⟩ ↦ by
    rw [hU_open.frontier_eq]
    refine ⟨mem_closure_iff_seq_limit.mpr ⟨fun k : ℕ ↦ !₂[1 - 1 / ((k : ℝ) + 2), y.ofLp 1],
      fun k ↦ ⟨⟨?_, ?_⟩, hy1⟩, ?_⟩, fun h ↦ by linarith [h.1.2]⟩
    · change -1 < 1 - 1 / ((k : ℝ) + 2)
      have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hle : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hk.le
      linarith
    · change 1 - 1 / ((k : ℝ) + 2) < 1
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    · change Tendsto _ atTop (𝓝 (WithLp.toLp 2 y.ofLp))
      refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
      fin_cases i
      · dsimp; rw [hy0]
        have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
        rw [sub_zero] at ht
        exact ht.congr fun k ↦ by dsimp only [Function.comp_apply]; push_cast; ring
      · exact tendsto_const_nhds
  have hflux_fr : cauchyEntropyFlux Ω G_η U (frontier U) = 4 / 3 := by
    rw [cauchyEntropyFlux_def, normalTraceCauchyFlux_frontier Ω hG_dm hU_open hU_cc,
      ← _root_.neg_apply, hσ_U]
  have hlit_fr : cauchyEntropyFluxLiteral Ω G_η U (frontier U) = -4 / 3 := by
    rw [cauchyEntropyFluxLiteral_def, ← cauchyEntropyFlux_def, hflux_fr]; ring
  have hflux_S_init : cauchyEntropyFlux Ω G_η U S_init = 1 := by
    rw [cauchyEntropyFlux_def, normalTraceCauchyFlux_eq_of_hasNormalTraceMeasure Ω hν_U_nt]
    simp only [ν_U, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
      Measure.toSignedMeasure_apply_measurable hS_init_meas, Measure.real_def,
      m_init, m_final, m_left, m_right, Measure.map_apply hcont_init.measurable hS_init_meas,
      Measure.map_apply hcont_final.measurable hS_init_meas,
      Measure.map_apply hcont_left.measurable hS_init_meas,
      Measure.map_apply hcont_right.measurable hS_init_meas, μI,
      Measure.restrict_apply (hcont_init.measurable hS_init_meas),
      Measure.restrict_apply (hcont_final.measurable hS_init_meas),
      Measure.restrict_apply (hcont_left.measurable hS_init_meas),
      Measure.restrict_apply (hcont_right.measurable hS_init_meas)]
    have hp1 : γ_init ⁻¹' S_init ∩ Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
      ext x; simp [S_init, γ_init]
    have hp2 : γ_final ⁻¹' S_init ∩ Ioo (-1 : ℝ) 1 = ∅ := by
      ext x; simp [S_init, γ_final]; norm_num
    have hp3 : γ_left ⁻¹' S_init ∩ Ioo (-1 : ℝ) 1 = ∅ := by
      ext t; simp only [S_init, γ_left, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, mem_Ioo,
        mem_empty_iff_false, iff_false, not_and]
      intro ⟨ht1, _⟩ htI1 _; norm_num at ht1; linarith
    have hp4 : γ_right ⁻¹' S_init ∩ Ioo (-1 : ℝ) 1 = ∅ := by
      ext t; simp only [S_init, γ_right, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, mem_Ioo,
        mem_empty_iff_false, iff_false, not_and]
      intro ⟨ht1, _⟩ htI1 _; norm_num at ht1; linarith
    rw [hp1, hp2, hp3, hp4, Real.volume_Ioo, measure_empty]
    norm_num
  have hflux_S_final : cauchyEntropyFlux Ω G_η U S_final = -1 := by
    rw [cauchyEntropyFlux_def, normalTraceCauchyFlux_eq_of_hasNormalTraceMeasure Ω hν_U_nt]
    simp only [ν_U, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
      Measure.toSignedMeasure_apply_measurable hS_final_meas, Measure.real_def,
      m_init, m_final, m_left, m_right, Measure.map_apply hcont_init.measurable hS_final_meas,
      Measure.map_apply hcont_final.measurable hS_final_meas,
      Measure.map_apply hcont_left.measurable hS_final_meas,
      Measure.map_apply hcont_right.measurable hS_final_meas, μI,
      Measure.restrict_apply (hcont_init.measurable hS_final_meas),
      Measure.restrict_apply (hcont_final.measurable hS_final_meas),
      Measure.restrict_apply (hcont_left.measurable hS_final_meas),
      Measure.restrict_apply (hcont_right.measurable hS_final_meas)]
    have hp1 : γ_init ⁻¹' S_final ∩ Ioo (-1 : ℝ) 1 = ∅ := by
      ext x; simp [S_final, γ_init]; norm_num
    have hp2 : γ_final ⁻¹' S_final ∩ Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
      ext x; simp [S_final, γ_final]
    have hp3 : γ_left ⁻¹' S_final ∩ Ioo (-1 : ℝ) 1 = ∅ := by
      ext t; simp only [S_final, γ_left, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, mem_Ioo,
        mem_empty_iff_false, iff_false, not_and]
      intro ⟨ht1, _⟩ _ htI2; norm_num at ht1; linarith
    have hp4 : γ_right ⁻¹' S_final ∩ Ioo (-1 : ℝ) 1 = ∅ := by
      ext t; simp only [S_final, γ_right, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq, mem_Ioo,
        mem_empty_iff_false, iff_false, not_and]
      intro ⟨ht1, _⟩ _ htI2; norm_num at ht1; linarith
    rw [hp1, hp2, hp3, hp4, Real.volume_Ioo, measure_empty]
    norm_num
  refine ⟨u, S_init, S_final, hsol, hηq_strict, hU_open, hU_cc, hG_dm, hU_ad, hσ_U, hflux_fr,
    hlit_fr, by rw [hlit_fr, hσ_U]; norm_num, hS_init_meas, hS_init_fr, hS_final_meas,
    hS_final_fr, hflux_S_init, hflux_S_final, ?_, by linarith⟩
  rw [cauchyEntropyFluxLiteral_def, ← cauchyEntropyFlux_def, hflux_S_init]
  norm_num


/-- **Two-dimensional (`n = 2 ≥ 2`) counterexample to the sequential collar intersection bound in
Lemma 7.3 (`main.tex` lines 2598–2605) in the presence of parallel-set boundary atoms**: on an open
domain `Ω ⊆ ℝ^2`, there exist a finite nonnegative Borel measure `μ` concentrated on `Ω`, open sets
`U₁, U₂ ∈ adaptedOpenClass Ω μ` with `U₁ ∩ U₂ ∈ adaptedOpenClass Ω μ`, and a sequence `ε_k → 0^+`
along which `collarScaledMeasure Ω μ U₁ (ε_k) → ν₁`, `collarScaledMeasure Ω μ U₂ (ε_k) → ν₂`, and
`collarScaledMeasure Ω μ (U₁ ∩ U₂) (ε_k) → ν₁₂` weakly-* on `Ω`, together with a Borel subset
`S ⊆ frontier (U₁ ∩ U₂)` such that
`ν₁ (S ∩ frontier U₁ ∩ closure U₂) + ν₂ (S ∩ frontier U₂ ∩ closure U₁) < ν₁₂ S`. -/
theorem exists_collarWeakStarLimit_inter_gt_sum_dim2 :
    ∃ (Ω U₁ U₂ : Set (Euc (Fin 2))) (μ ν₁ ν₂ ν₁₂ : Measure (Euc (Fin 2)))
      (ε : ℕ → ℝ) (S : Set (Euc (Fin 2))),
      IsOpen Ω ∧ IsFiniteMeasure μ ∧ IsMeasureConcentratedOn μ Ω ∧
      U₁ ∈ adaptedOpenClass Ω μ ∧ U₂ ∈ adaptedOpenClass Ω μ ∧
      (U₁ ∩ U₂) ∈ adaptedOpenClass Ω μ ∧
      (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ U₁ (ε k)) ν₁ ∧
      TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ U₂ (ε k)) ν₂ ∧
      TendstoWeakStarOn Ω atTop (fun k ↦ collarScaledMeasure Ω μ (U₁ ∩ U₂) (ε k)) ν₁₂ ∧
      MeasurableSet S ∧ S ⊆ frontier (U₁ ∩ U₂) ∧
      ν₁ (S ∩ frontier U₁ ∩ closure U₂) + ν₂ (S ∩ frontier U₂ ∩ closure U₁) < ν₁₂ S := by
  obtain ⟨Ω₁, U₁, U₂, μ₁, ν₁, ν₂, ν₁₂, ε, S₁, hΩ₁, hμ₁_fin, hμ₁_conc, hU₁_ad, hU₂_ad,
    hU₁₂_ad, hε_pos, hε_lim, hweak₁, hweak₂, hweak₁₂, hS₁_m, hS₁_sub, hstrict⟩ :=
    exists_collarWeakStarLimit_inter_gt_sum
  let ι : Euc (Fin 1) → Euc (Fin 2) := fun x ↦ WithLp.toLp 2 ![x.ofLp 0, 0]
  let π : Euc (Fin 2) → Euc (Fin 1) := fun y ↦ WithLp.toLp 2 fun _ ↦ y.ofLp 0
  let emb : Euc (Fin 1) × ℝ → Euc (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.1.ofLp 0, p.2]
  have hι_cont : Continuous ι := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> [exact (EuclideanSpace.proj 0).continuous; exact continuous_const])
  have hπ_cont : Continuous π :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ (EuclideanSpace.proj 0).continuous)
  have hemb_cont : Continuous emb := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact (EuclideanSpace.proj 0).continuous.comp continuous_fst
    · exact continuous_snd)
  have hπι (x : Euc (Fin 1)) : π (ι x) = x := by ext i; rw [Subsingleton.elim i 0]; rfl
  have hπ_dist (y y' : Euc (Fin 2)) : dist (π y) (π y') ≤ dist y y' := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_one, Fin.sum_univ_two]
    refine Real.sqrt_le_sqrt ?_
    have hnn : 0 ≤ dist (y.ofLp 1) (y'.ofLp 1) ^ 2 := sq_nonneg _
    simp only [π]; linarith
  have hemb_dist (y : Euc (Fin 2)) (z : Euc (Fin 1)) :
      dist y (emb (z, y.ofLp 1)) = dist (π y) z := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [emb, π]
  let Ω₂ : Set (Euc (Fin 2)) := π ⁻¹' Ω₁ ∩ {y | y.ofLp 1 ∈ Ioo (-2 : ℝ) 2}
  let liftSet : Set (Euc (Fin 1)) → Set (Euc (Fin 2)) :=
    fun W ↦ π ⁻¹' W ∩ {y | y.ofLp 1 ∈ Ioo (-1 : ℝ) 1}
  have hΩ₂_open : IsOpen Ω₂ :=
    (hΩ₁.preimage hπ_cont).inter (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
  have hlift_open {W : Set (Euc (Fin 1))} (hW : IsOpen W) : IsOpen (liftSet W) :=
    (hW.preimage hπ_cont).inter (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
  have hlift_inter : liftSet U₁ ∩ liftSet U₂ = liftSet (U₁ ∩ U₂) := by
    ext y; simp only [liftSet, mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]; tauto
  have hpre_Ω : ι ⁻¹' Ω₂ = Ω₁ := by
    ext x; simp only [Ω₂, mem_preimage, mem_inter_iff, hπι, Set.mem_ofPred_eq, ι]; norm_num
  have hpre_lift (W : Set (Euc (Fin 1))) : ι ⁻¹' liftSet W = W := by
    ext x; simp only [liftSet, mem_preimage, mem_inter_iff, hπι, Set.mem_ofPred_eq, ι]; norm_num
  have hcl_lift_π (W : Set (Euc (Fin 1))) : closure (liftSet W) ⊆ π ⁻¹' closure W :=
    (closure_mono inter_subset_left).trans (hπ_cont.closure_preimage_subset W)
  have hι_cl_lift (W : Set (Euc (Fin 1))) : ι '' closure W ⊆ closure (liftSet W) :=
    (image_closure_subset_closure_image hι_cont).trans (closure_mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨by simpa [hπι] using hx, by norm_num [ι]⟩))
  have hpre_cl_par {W : Set (Euc (Fin 1))} (hW : IsOpen W) {r : ℝ} (hr0 : 0 < r)
      (hr1 : r < 1 / 2) :
      ι ⁻¹' closure (parallelSet (liftSet W) r) = closure (parallelSet W r) := by
    have hsub1 : parallelSet (liftSet W) r ⊆ π ⁻¹' parallelSet W r := fun y hy ↦ by
      obtain ⟨hy_mem, hy_dist⟩ := parallelSet_of_pos _ hr0 ▸ hy
      rw [mem_preimage, parallelSet_of_pos W hr0]
      refine ⟨hy_mem.1, ?_⟩
      rw [infEDist_frontier_eq_infEDist_compl (hlift_open hW) hy_mem] at hy_dist
      rw [infEDist_frontier_eq_infEDist_compl hW hy_mem.1]
      refine hy_dist.trans_le (le_iInf₂ fun z hz ↦ ?_)
      have hπ_emb : π (emb (z, y.ofLp 1)) = z := by ext i; rw [Subsingleton.elim i 0]; rfl
      have hz_compl : emb (z, y.ofLp 1) ∈ (liftSet W)ᶜ := fun hc ↦ hz (hπ_emb ▸ hc.1)
      exact (Metric.infEDist_le_edist_of_mem hz_compl).trans_eq
        (by rw [edist_dist, edist_dist, hemb_dist])
    have hsub2 : ι '' parallelSet W r ⊆ parallelSet (liftSet W) r := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hx_W, hx_dist⟩ := parallelSet_of_pos W hr0 ▸ hx
      have hx_mem : ι x ∈ liftSet W := ⟨by simpa [hπι] using hx_W, by norm_num [ι]⟩
      rw [parallelSet_of_pos _ hr0]
      refine ⟨hx_mem, ?_⟩
      rw [infEDist_frontier_eq_infEDist_compl hW hx_W] at hx_dist
      rw [infEDist_frontier_eq_infEDist_compl (hlift_open hW) hx_mem]
      refine (lt_min hx_dist
          ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith))).trans_le
        (le_iInf₂ fun y hy ↦ ?_)
      by_cases hyW : π y ∈ W
      · have hy1 : 1 ≤ |y.ofLp 1| := by_contra fun hlt ↦
          hy ⟨hyW, abs_lt.mp (not_le.mp hlt)⟩
        have hd1 : 1 ≤ dist (ι x) y := by
          refine hy1.trans ?_
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, ← Real.sqrt_sq_eq_abs]
          refine Real.sqrt_le_sqrt ?_
          have hι1 : (ι x).ofLp 1 = 0 := rfl
          simp only [Real.dist_eq, sq_abs, hι1, zero_sub, neg_sq]
          exact le_add_of_nonneg_left (sq_nonneg _)
        exact (min_le_right _ _).trans (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hd1)
      · have hd2 : edist x (π y) ≤ edist (ι x) y := by
          rw [← hπι x, edist_dist, edist_dist]
          exact ENNReal.ofReal_le_ofReal (hπ_dist (ι x) y)
        exact (min_le_left _ _).trans ((Metric.infEDist_le_edist_of_mem hyW).trans hd2)
    refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have h1 := (closure_mono hsub1).trans (hπ_cont.closure_preimage_subset _) hx
      simpa [hπι] using h1
    · exact (image_closure_subset_closure_image hι_cont).trans (closure_mono hsub2) ⟨x, hx, rfl⟩
  let μ₂ : Measure (Euc (Fin 2)) := μ₁.map ι
  have hfin_map (m : Measure (Euc (Fin 1))) [IsFiniteMeasure m] : IsFiniteMeasure (m.map ι) :=
    ⟨by rw [Measure.map_apply hι_cont.measurable MeasurableSet.univ]; exact measure_lt_top m _⟩
  have hconc_map {m : Measure (Euc (Fin 1))} (hm : IsMeasureConcentratedOn m Ω₁) :
      IsMeasureConcentratedOn (m.map ι) Ω₂ := by
    rw [isMeasureConcentratedOn_iff,
      Measure.map_apply hι_cont.measurable hΩ₂_open.measurableSet.compl,
      preimage_compl, hpre_Ω]
    exact isMeasureConcentratedOn_iff.mp hm
  have hμ₂_fin : IsFiniteMeasure μ₂ := hfin_map μ₁
  have hμ₂_conc : IsMeasureConcentratedOn μ₂ Ω₂ := hconc_map hμ₁_conc
  have hcol_eq {W : Set (Euc (Fin 1))} (hW : IsOpen W) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
      collarScaledMeasure Ω₂ μ₂ (liftSet W) r = (collarScaledMeasure Ω₁ μ₁ W r).map ι := by
    have hm₂ : MeasurableSet (Ω₂ ∩ (liftSet W \ closure (parallelSet (liftSet W) r))) :=
      hΩ₂_open.measurableSet.inter ((hlift_open hW).sdiff isClosed_closure).measurableSet
    ext B hB
    rw [Measure.map_apply hι_cont.measurable hB, collarScaledMeasure_def, collarScaledMeasure_def,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.restrict_apply hB,
      Measure.restrict_apply (hι_cont.measurable hB),
      Measure.map_apply hι_cont.measurable (hB.inter hm₂)]
    congr 2
    simp only [preimage_inter, preimage_sdiff, hpre_Ω, hpre_lift, hpre_cl_par hW hr0 hr1]
  have hlift_ad {W : Set (Euc (Fin 1))} (hW_ad : W ∈ adaptedOpenClass Ω₁ μ₁) :
      liftSet W ∈ adaptedOpenClass Ω₂ μ₂ := by
    obtain ⟨hW, hW_cc, hW_lim⟩ := mem_adaptedOpenClass.mp hW_ad
    refine mem_adaptedOpenClass.mpr ⟨hlift_open hW, ?_, ?_⟩
    · let K : Set (Euc (Fin 2)) := emb '' (closure W ×ˢ Icc (-1 : ℝ) 1)
      have hK_comp : IsCompact K := (hW_cc.isCompact_closure.prod isCompact_Icc).image hemb_cont
      have hsub_K : liftSet W ⊆ K := fun y ⟨hyW, hyI⟩ ↦
        ⟨(π y, y.ofLp 1), ⟨subset_closure hyW, Ioo_subset_Icc_self hyI⟩,
          by ext i; fin_cases i <;> rfl⟩
      have hcl_K : closure (liftSet W) ⊆ K := closure_minimal hsub_K hK_comp.isClosed
      have hK_Ω₂ : K ⊆ Ω₂ := by
        rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        have hπ_emb : π (emb (x, t)) = x := by ext i; rw [Subsingleton.elim i 0]; rfl
        refine ⟨by rw [mem_preimage, hπ_emb]; exact hW_cc.closure_subset hx, ?_⟩
        change t ∈ Ioo (-2 : ℝ) 2
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact isCompactlyContained_iff.mpr
        ⟨hK_comp.of_isClosed_subset isClosed_closure hcl_K, hcl_K.trans hK_Ω₂⟩
    · rw [collarLimInf_eq_liminf_sdiff_closure_parallelSet]
      rw [collarLimInf_eq_liminf_sdiff_closure_parallelSet] at hW_lim
      have hev_eq : (fun r : ℝ ↦ ENNReal.ofReal r⁻¹ *
          μ₂ (liftSet W \ closure (parallelSet (liftSet W) r))) =ᶠ[𝓝[>] 0]
          (fun r : ℝ ↦ ENNReal.ofReal r⁻¹ *
            μ₁ (W \ closure (parallelSet W r))) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r ⟨hr0, hr1⟩
        have hmL : MeasurableSet (liftSet W \ closure (parallelSet (liftSet W) r)) :=
          ((hlift_open hW).sdiff isClosed_closure).measurableSet
        rw [Measure.map_apply hι_cont.measurable hmL]
        congr 2
        simp only [preimage_sdiff, hpre_lift, hpre_cl_par hW hr0 hr1]
      rwa [Filter.liminf_congr hev_eq]
  have hweak_lift {W : Set (Euc (Fin 1))} (hW : IsOpen W) {ν : Measure (Euc (Fin 1))}
      (hw : TendstoWeakStarOn Ω₁ atTop (fun k ↦ collarScaledMeasure Ω₁ μ₁ W (ε k)) ν) :
      TendstoWeakStarOn Ω₂ atTop (fun k ↦ collarScaledMeasure Ω₂ μ₂ (liftSet W) (ε k))
        (ν.map ι) := by
    have _ := hw.isFiniteMeasure
    refine tendstoWeakStarOn_iff.mpr ⟨hconc_map hw.isMeasureConcentratedOn, hfin_map ν,
      fun φ hφ hc hs ↦ ?_⟩
    have hc_comp : HasCompactSupport (φ ∘ ι) :=
      HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image hπ_cont) fun x hx ↦
        ⟨ι x, subset_tsupport φ (Function.mem_support.mp hx), hπι x⟩
    have hs_comp : tsupport (φ ∘ ι) ⊆ Ω₁ :=
      (tsupport_comp_subset_preimage φ hι_cont).trans (hpre_Ω ▸ preimage_mono hs)
    have ht := hw.tendsto_integral (hφ.comp hι_cont) hc_comp hs_comp
    change Tendsto (fun i ↦ ∫ x, φ (ι x) ∂collarScaledMeasure Ω₁ μ₁ W (ε i)) atTop
      (𝓝 (∫ x, φ (ι x) ∂ν)) at ht
    rw [← integral_map hι_cont.aemeasurable hφ.aestronglyMeasurable] at ht
    refine ht.congr' ?_
    filter_upwards [hε_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
    rw [hcol_eq hW (hε_pos k) hk, integral_map hι_cont.aemeasurable hφ.aestronglyMeasurable]
  let S₂ : Set (Euc (Fin 2)) := π ⁻¹' S₁ ∩ {y | y.ofLp 1 = 0}
  have hS₂_m : MeasurableSet S₂ :=
    (hπ_cont.measurable hS₁_m).inter
      (isClosed_eq (EuclideanSpace.proj 1).continuous continuous_const).measurableSet
  have hU₁_open := (mem_adaptedOpenClass.mp hU₁_ad).1
  have hU₂_open := (mem_adaptedOpenClass.mp hU₂_ad).1
  have hS₂_sub : S₂ ⊆ frontier (liftSet U₁ ∩ liftSet U₂) := by
    rw [hlift_inter]
    intro y ⟨hyS, hy0⟩
    have hy_eq : ι (π y) = y := by ext i; fin_cases i <;> [rfl; exact hy0.symm]
    have hx_fr := hS₁_sub hyS
    rw [(hU₁_open.inter hU₂_open).frontier_eq] at hx_fr
    rw [(hlift_open (hU₁_open.inter hU₂_open)).frontier_eq]
    exact ⟨hy_eq ▸ hι_cl_lift (U₁ ∩ U₂) ⟨π y, hx_fr.1, rfl⟩, fun hmem ↦ hx_fr.2 hmem.1⟩
  have hpre_S₂ : ι ⁻¹' S₂ = S₁ := by
    ext x; simp [S₂, hπι, ι]
  have hpre_fr_cl {A B : Set (Euc (Fin 1))} (hA : IsOpen A) :
      ι ⁻¹' (S₂ ∩ frontier (liftSet A) ∩ closure (liftSet B)) =
        S₁ ∩ frontier A ∩ closure B := by
    rw [preimage_inter, preimage_inter, hpre_S₂]
    ext x
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨⟨hxS, hxfr⟩, hxcl⟩
      rw [(hlift_open hA).frontier_eq] at hxfr
      refine ⟨⟨hxS, ?_⟩, ?_⟩
      · rw [hA.frontier_eq]
        exact ⟨by simpa [hπι] using hcl_lift_π A hxfr.1,
          fun hxA ↦ hxfr.2 ⟨by simpa [hπι] using hxA, by norm_num [ι]⟩⟩
      · simpa [hπι] using hcl_lift_π B hxcl
    · rintro ⟨⟨hxS, hxfr⟩, hxcl⟩
      rw [hA.frontier_eq] at hxfr
      refine ⟨⟨hxS, ?_⟩, hι_cl_lift B ⟨x, hxcl, rfl⟩⟩
      rw [(hlift_open hA).frontier_eq]
      exact ⟨hι_cl_lift A ⟨x, hxfr.1, rfl⟩, fun hmem ↦ hxfr.2 (by simpa [hπι] using hmem.1)⟩
  refine ⟨Ω₂, liftSet U₁, liftSet U₂, μ₂, ν₁.map ι, ν₂.map ι, ν₁₂.map ι, ε, S₂,
    hΩ₂_open, hμ₂_fin, hμ₂_conc, hlift_ad hU₁_ad, hlift_ad hU₂_ad,
    hlift_inter.symm ▸ hlift_ad hU₁₂_ad, hε_pos, hε_lim,
    hweak_lift hU₁_open hweak₁, hweak_lift hU₂_open hweak₂,
    by simpa only [hlift_inter] using hweak_lift (hU₁_open.inter hU₂_open) hweak₁₂,
    hS₂_m, hS₂_sub, ?_⟩
  have hm_piece (A B : Set (Euc (Fin 2))) :
      MeasurableSet (S₂ ∩ frontier A ∩ closure B) :=
    (hS₂_m.inter isClosed_frontier.measurableSet).inter isClosed_closure.measurableSet
  rw [Measure.map_apply hι_cont.measurable (hm_piece _ _),
    Measure.map_apply hι_cont.measurable (hm_piece _ _),
    Measure.map_apply hι_cont.measurable hS₂_m,
    hpre_fr_cl hU₁_open, hpre_fr_cl hU₂_open, hpre_S₂]
  exact hstrict

end BurgersShockAndCollarDim2

end Papers.arxiv_2410_09214
