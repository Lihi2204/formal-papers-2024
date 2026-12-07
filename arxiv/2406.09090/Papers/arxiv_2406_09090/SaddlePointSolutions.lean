module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petru Jebelean, "Potential systems with
   singular $\Phi$-Laplacian", arXiv:2406.09090, https://arxiv.org/abs/2406.09090, DOI:
   https://doi.org/10.1142/s0219199725500415. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2406_09090.VariationalApproach
public import Papers.arxiv_2406_09090.StripSteklov

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Saddle-Point Solutions under Ahmad–Lazer–Paul Semi-Coercivity and Coercivity

Compactness of mean-bounded subsets of $\mathcal{K}$ (Proposition 4.11), direct-sum mean-value
projection $C([0, T]; \mathbb{R}^N) = \mathbb{R}^N \oplus \widetilde{C}$, Ahmad–Lazer–Paul
saddle-point existence theorem (Theorem 4.12), trigonometric/strip–Steklov application
(Example 4.13), and coercive existence without gradient bounds (Theorem 4.14) from Section 4
(Part II) of Petru Jebelean, *Potential systems with singular $\phi$-Laplacian*,
`arXiv:2406.09090v2` (`main.tex`, lines 945–1038). All
declarations are proved under standard Lean axioms.

## Main declarations

- **Proposition 4.11 (`\label{convK}`)**: `prop_4_11_convK`.
- **Mean-value direct-sum projection**: `meanValProj`, `meanValProj_def`, `meanValProj_apply`,
  `meanValProj_idem`, `mem_range_meanValProj_iff`, `ker_meanValProj_iff`,
  `finiteDimensional_range_meanValProj`.
- **Theorem 4.12 (`\label{talp2}`, `\label{ALP2}`)**: `thm_4_12_talp2`.
- **Example 4.13 (`\label{triex}`)**: `example_4_13_triex`.
- **Theorem 4.14 (`\label{talpcoerc}`, `\label{lessc}`, `\label{ALP2coer}`)**:
  `thm_4_14_talpcoerc_min`, `thm_4_14_talpcoerc_saddle`, `thm_4_14_talpcoerc`.

## Source correspondence

- Proposition 4.11 `\label{convK}` (`main.tex` lines 945–952): `prop_4_11_convK`.
- Direct-sum splitting $C = \mathbb{R}^N \oplus \widetilde{C}$ (`main.tex` line 962):
  `meanValProj`, `meanValProj_apply`, `meanValProj_idem`, `mem_range_meanValProj_iff`,
  `ker_meanValProj_iff`, `finiteDimensional_range_meanValProj`.
- Theorem 4.12 `\label{talp2}`, `\label{ALP2}` (`main.tex` lines 954–991): `thm_4_12_talp2`.
- Example 4.13 `\label{triex}` (`main.tex` lines 994–999): `example_4_13_triex`.
- Theorem 4.14 `\label{talpcoerc}`, `\label{lessc}`, `\label{ALP2coer}` (`main.tex` lines
  1009–1038): `thm_4_14_talpcoerc_min`, `thm_4_14_talpcoerc_saddle`, `thm_4_14_talpcoerc`.
-/

public section

namespace Papers.arxiv_2406_09090

open Bornology Filter MeasureTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Compactness of Mean-Bounded Subsets of $\mathcal{K}$ (Proposition 4.11) -/

private lemma nonneg_of_mem_admissibleSet' {N : ℕ} {T a : ℝ} (hT : 0 < T) {v : PathSpace T N}
    (hv : v ∈ admissibleSet T a) : 0 ≤ a := by
  obtain ⟨dv, _, hdv_ae, _⟩ := (isAdmissiblePath_def T a v).mp (mem_admissibleSet_iff.mp hv)
  have hne : (volume.restrict (Set.Ioc 0 T)) ≠ 0 := by
    simp [Measure.restrict_eq_zero, not_le.mpr hT]
  have : (ae (volume.restrict (Set.Ioc 0 T))).NeBot := MeasureTheory.ae_neBot.mpr hne
  obtain ⟨t, ht⟩ := hdv_ae.exists
  exact (norm_nonneg (dv t)).trans ht

private lemma norm_le_norm_meanVal_add_osc {N : ℕ} {T a : ℝ} (hT : 0 < T) {u : PathSpace T N}
    (hu : u ∈ admissibleSet T a) : ‖u‖ ≤ ‖meanVal T u‖ + T * Real.sqrt N * a := by
  have ha : 0 ≤ a := nonneg_of_mem_admissibleSet' hT hu
  have hnonneg : 0 ≤ ‖meanVal T u‖ + T * Real.sqrt N * a :=
    add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hT.le (Real.sqrt_nonneg _)) ha)
  refine (ContinuousMap.norm_le u hnonneg).mpr fun t ↦ ?_
  have heq : u t = meanVal T u + extIcc T (oscPart T u) (t : ℝ) := by
    calc u t = extIcc T u (t : ℝ) := (extIcc_coe hT.le u t).symm
      _ = extIcc T (constPath T (meanVal T u) + oscPart T u) (t : ℝ) := by rw [add_oscPart]
      _ = meanVal T u + extIcc T (oscPart T u) (t : ℝ) := by
          rw [extIcc_add, extIcc_const hT.le]
  rw [heq]
  exact (norm_add_le _ _).trans
    (add_le_add le_rfl (oscPart_norm_le_of_mem_admissibleSet hT hu t.2))

/-- **Proposition 4.11** (`\label{convK}`): if $\{u_n\} \subset \mathcal{K}$ has bounded mean
values $\{\overline{u}_n\}$ in $\mathbb{R}^N$, then $\{u_n\}$ admits a uniformly convergent
subsequence in $C([0, T]; \mathbb{R}^N)$ whose limit lies in $\mathcal{K}$. -/
theorem prop_4_11_convK {N : ℕ} {T a : ℝ} (hT : 0 < T) {u : ℕ → PathSpace T N}
    (hu : ∀ n, u n ∈ admissibleSet T a) {M : ℝ} (hbdd : ∀ n, ‖meanVal T (u n)‖ ≤ M) :
    ∃ (v : PathSpace T N) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) ∧ v ∈ admissibleSet T a :=
  exists_subseq_tendsto_of_mem_admissibleSet_bdd hT.le hu (M := M + T * Real.sqrt N * a) fun n ↦
    (norm_le_norm_meanVal_add_osc hT (hu n)).trans (add_le_add (hbdd n) le_rfl)

/-! ### 2. Direct-Sum Mean-Value Projection
$C([0, T]; \mathbb{R}^N) = \mathbb{R}^N \oplus \widetilde{C}$ -/

private lemma meanVal_add {N : ℕ} {T : ℝ} (hT : 0 < T) (u v : PathSpace T N) :
    meanVal T (u + v) = meanVal T u + meanVal T v := by
  rw [meanVal_def, meanVal_def, meanVal_def, ← smul_add]
  congr 1
  have heq : (fun t ↦ extIcc T (u + v) t) = fun t ↦ extIcc T u t + extIcc T v t :=
    funext (extIcc_add T u v)
  rw [heq, intervalIntegral.integral_add ((continuous_extIcc hT.le u).intervalIntegrable 0 T)
    ((continuous_extIcc hT.le v).intervalIntegrable 0 T)]

private lemma meanVal_smul {N : ℕ} (T c : ℝ) (u : PathSpace T N) :
    meanVal T (c • u) = c • meanVal T u := by
  rw [meanVal_def, meanVal_def]
  have heq : (fun t ↦ extIcc T (c • u) t) = fun t ↦ c • extIcc T u t :=
    funext (extIcc_smul T c u)
  rw [heq, intervalIntegral.integral_smul, smul_comm]

private lemma norm_meanVal_le {N : ℕ} {T : ℝ} (hT : 0 < T) (u : PathSpace T N) :
    ‖meanVal T u‖ ≤ ‖u‖ := by
  rw [meanVal_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := ‖u‖) (a := 0) (b := T)
    (Filter.Eventually.of_forall fun t _ ↦ norm_extIcc_le_norm hT.le u t)
  rw [sub_zero, abs_of_pos hT] at hint
  calc T⁻¹ * ‖∫ t in (0 : ℝ)..T, extIcc T u t‖ ≤ T⁻¹ * (‖u‖ * T) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hT.le)
    _ = ‖u‖ := by field_simp [hT.ne']

private lemma norm_constPath_le {N : ℕ} (T : ℝ) (x : VecN N) : ‖constPath T x‖ ≤ ‖x‖ :=
  (ContinuousMap.norm_le (constPath T x) (norm_nonneg x)).mpr fun _ ↦ le_rfl

private lemma norm_constPath_eq {N : ℕ} {T : ℝ} (hT : 0 < T) (x : VecN N) :
    ‖constPath T x‖ = ‖x‖ := by
  refine le_antisymm (norm_constPath_le T x) ?_
  have h0 : constPath T x ⟨0, Set.left_mem_Icc.mpr hT.le⟩ = x := rfl
  rw [← h0]
  exact ContinuousMap.norm_coe_le_norm (constPath T x) _

/-- Bounded linear projection $P : C([0, T]; \mathbb{R}^N) \to C([0, T]; \mathbb{R}^N)$ onto the
subspace of constant paths $\mathbb{R}^N$ along $\widetilde{C} = \ker P$, sending
$u \mapsto \overline{u}$. -/
noncomputable def meanValProj {N : ℕ} {T : ℝ} (hT : 0 < T) : PathSpace T N →L[ℝ] PathSpace T N :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ constPath T (meanVal T u)
      map_add' := fun u v ↦ by rw [meanVal_add hT, constPath_add]
      map_smul' := fun c u ↦ by simp [meanVal_smul T c u, constPath_smul] }
    1
    fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact (norm_constPath_le T (meanVal T u)).trans (norm_meanVal_le hT u)

theorem meanValProj_def {N : ℕ} {T : ℝ} (hT : 0 < T) (u : PathSpace T N) :
    meanValProj hT u = constPath T (meanVal T u) := by
  unfold meanValProj; simp

@[simp, grind =] theorem meanValProj_apply {N : ℕ} {T : ℝ} (hT : 0 < T) (u : PathSpace T N) :
    meanValProj hT u = constPath T (meanVal T u) :=
  meanValProj_def hT u

/-- Idempotence $P \circ P = P$ of `meanValProj`. -/
theorem meanValProj_idem {N : ℕ} {T : ℝ} (hT : 0 < T) :
    (meanValProj (N := N) hT).comp (meanValProj (N := N) hT) = meanValProj (N := N) hT := by
  ext u t; simp [meanValProj_apply, meanVal_const hT]

/-- Fixed-point / range characterization: $P v = v \iff \exists x \in \mathbb{R}^N,\, v = x$. -/
theorem mem_range_meanValProj_iff {N : ℕ} {T : ℝ} (hT : 0 < T) (v : PathSpace T N) :
    meanValProj hT v = v ↔ ∃ x : VecN N, v = constPath T x :=
  ⟨fun h ↦ ⟨meanVal T v, h.symm⟩, fun ⟨x, hx⟩ ↦ by simp [hx, meanValProj_apply, meanVal_const hT]⟩

/-- Kernel characterization: $P w = 0 \iff \overline{w} = 0$. -/
theorem ker_meanValProj_iff {N : ℕ} {T : ℝ} (hT : 0 < T) (w : PathSpace T N) :
    meanValProj hT w = 0 ↔ meanVal T w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [meanValProj_apply, h, constPath_zero]⟩
  have h1 := congrArg (meanVal T) h
  simpa [meanValProj_apply, meanVal_const hT] using h1

/-- Finite-dimensionality of $\mathrm{ran}\, P \cong \mathbb{R}^N$. -/
theorem finiteDimensional_range_meanValProj {N : ℕ} {T : ℝ} (hT : 0 < T) :
    FiniteDimensional ℝ
      (LinearMap.range (meanValProj (N := N) hT : PathSpace T N →ₗ[ℝ] PathSpace T N)) := by
  let φ : VecN N →ₗ[ℝ]
      LinearMap.range (meanValProj (N := N) hT : PathSpace T N →ₗ[ℝ] PathSpace T N) :=
    { toFun := fun x ↦ ⟨constPath T x, ⟨constPath T x, by
        change meanValProj hT (constPath T x) = constPath T x
        simp [meanValProj_apply, meanVal_const hT]⟩⟩
      map_add' := fun x y ↦ by ext1; simp [constPath_add]
      map_smul' := fun c x ↦ by ext1; simp [constPath_smul] }
  have hsurj : Function.Surjective φ := by
    rintro ⟨v, u, hu⟩
    refine ⟨meanVal T u, ?_⟩
    ext1
    change constPath T (meanVal T u) = v
    rw [← meanValProj_apply hT]
    exact hu
  exact FiniteDimensional.of_surjective φ hsurj

/-! ### 3. Ahmad–Lazer–Paul Saddle-Point Existence Theorem (Theorem 4.12) -/

private lemma intervalIntegrable_potential_sub_pathWeakDeriv {N : ℕ} {T a : ℝ} (hT : 0 < T)
    {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ)
    (u : PathSpace T N) :
    IntervalIntegrable (fun t ↦ Φ (pathWeakDeriv T a u t) - Φ 0) volume 0 T := by
  let ρ : VecN N → VecN N := fun y ↦ (a / max a ‖y‖) • y
  have hρ_cont : Continuous ρ := (continuous_const.div (continuous_const.max continuous_norm)
    fun y ↦ (lt_of_lt_of_le hΦ.1 (le_max_left _ _)).ne').smul continuous_id
  have hρ_mem : ∀ y : VecN N, ρ y ∈ Metric.closedBall 0 a := fun y ↦ by
    have hm : 0 < max a ‖y‖ := lt_of_lt_of_le hΦ.1 (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (div_nonneg hΦ.1.le hm.le)]
    calc (a / max a ‖y‖) * ‖y‖ ≤ (a / max a ‖y‖) * max a ‖y‖ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hΦ.1.le hm.le)
      _ = a := div_mul_cancel₀ _ hm.ne'
  have hρ_id : ∀ y : VecN N, ‖y‖ ≤ a → ρ y = y := fun y hy ↦ by
    dsimp [ρ]; rw [max_eq_left hy, div_self hΦ.1.ne', one_smul]
  let g : VecN N → ℝ := fun y ↦ Φ (ρ y) - Φ 0
  have hg_cont : Continuous g :=
    (hΦ.2.2.2.2.1.comp_continuous hρ_cont hρ_mem).sub continuous_const
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : VecN N) a).exists_bound_of_continuousOn
    hg_cont.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  have hae_eq : (fun t ↦ Φ (pathWeakDeriv T a u t) - Φ 0) =ᵐ[volume.restrict (Set.Ioc 0 T)]
      (g ∘ pathWeakDeriv T a u) := by
    filter_upwards [norm_pathWeakDeriv_ae_le hΦ.1.le u] with t ht
    dsimp [g]; rw [hρ_id _ ht]
  refine (Integrable.mono' (g := fun _ ↦ M) (integrableOn_const (by simp))
    (hg_cont.comp_aestronglyMeasurable
      (intervalIntegrable_pathWeakDeriv T a u).1.aestronglyMeasurable) ?_).congr hae_eq.symm
  filter_upwards [norm_pathWeakDeriv_ae_le hΦ.1.le u] with t ht
  exact hM _ (by rwa [Metric.mem_closedBall, dist_zero_right])

private lemma psiFunctional_toReal_le_of_mem {N : ℕ} {T a : ℝ} (hT : 0 < T)
    {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ)
    {u : PathSpace T N} (hu : u ∈ admissibleSet T a) :
    (psiFunctional T a Φ u).toReal ≤ T * (-Φ 0) := by
  rw [psiFunctional_of_mem hu, EReal.toReal_coe]
  have hint : (∫ t in (0 : ℝ)..T, (Φ (pathWeakDeriv T a u t) - Φ 0)) ≤
      ∫ _ in (0 : ℝ)..T, (-Φ 0) := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    refine MeasureTheory.integral_mono_ae ?_ (integrableOn_const (by simp)) ?_
    · change IntegrableOn _ (Set.Ioc 0 T)
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact intervalIntegrable_potential_sub_pathWeakDeriv hT hΦ u
    · filter_upwards [norm_pathWeakDeriv_ae_le hΦ.1.le u] with t ht
      have hmem : pathWeakDeriv T a u t ∈ Metric.closedBall 0 a := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have hnonpos : Φ (pathWeakDeriv T a u t) ≤ 0 := hΦ.2.2.2.1 hmem
      linarith
  simpa using hint

private lemma energyFunctional_constPath_eq {N : ℕ} {T a : ℝ} (hT : 0 < T)
    {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ)
    {j : EndpointSpace N → EReal} (hj_diag : ∀ z ∈ diagSubspace N, j z = 0)
    (F : ℝ → VecN N → ℝ) (x : VecN N) :
    energyFunctional hT.le a Φ j F (constPath T x) =
      ((-∫ t in (0 : ℝ)..T, F t x : ℝ) : EReal) := by
  have hpsi : psiFunctional T a Φ (constPath T x) = 0 := by
    rw [psiFunctional_eq_of_mem hT.le (dv := fun _ ↦ 0) intervalIntegrable_const
      (Filter.Eventually.of_forall fun _ ↦ by simpa using hΦ.1.le)
      (fun t _ ↦ by simp [extIcc_const hT.le])]
    simp
  have hjx : jFunctional hT.le j (constPath T x) = 0 := by
    rw [jFunctional_apply]
    exact hj_diag _ rfl
  have hpot : potentialFunctional T F (constPath T x) = -∫ t in (0 : ℝ)..T, F t x := by
    rw [potentialFunctional_apply]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [extIcc_const hT.le]
  rw [energyFunctional_apply, hpsi, hjx, hpot, zero_add, zero_add]

private lemma abs_integral_sub_integral_meanVal_le {N : ℕ} {T a : ℝ} (hT : 0 < T)
    {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F)
    {c₁ : ℝ} (hc₁ : ∀ t ∈ Set.Icc 0 T, ∀ x : VecN N, ‖gradient (F t) x‖ ≤ c₁)
    {u : PathSpace T N} (hu : u ∈ admissibleSet T a) :
    |(∫ t in (0 : ℝ)..T, F t (extIcc T u t)) - (∫ t in (0 : ℝ)..T, F t (meanVal T u))| ≤
      max c₁ 0 * T ^ 2 * Real.sqrt N * a := by
  let c₁' : ℝ := max c₁ 0
  have hc₁'_nn : 0 ≤ c₁' := le_max_right _ _
  have hcont1 : ContinuousOn (fun t ↦ F t (extIcc T u t)) (Set.Icc 0 T) :=
    hF.1.comp (continuousOn_id.prodMk (continuous_extIcc hT.le u).continuousOn)
      fun _ ht ↦ ⟨ht, trivial⟩
  have hcont2 : ContinuousOn (fun t : ℝ ↦ F t (meanVal T u)) (Set.Icc 0 T) :=
    hF.1.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, trivial⟩
  rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable_of_Icc hT.le)
    (hcont2.intervalIntegrable_of_Icc hT.le), ← Real.norm_eq_abs]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (f := fun t ↦ F t (extIcc T u t) - F t (meanVal T u))
    (C := c₁' * (T * Real.sqrt N * a)) (a := 0) (b := T) (Filter.Eventually.of_forall fun t ht ↦ by
      rw [Set.uIoc_of_le hT.le] at ht
      have ht_icc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
      let x₀ := meanVal T u
      let w₀ := extIcc T (oscPart T u) t
      let g : ℝ → ℝ := fun s ↦ F t (x₀ + s • w₀)
      have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt g (⟪gradient (F t) (x₀ + s • w₀), w₀⟫_ℝ) (Set.Icc 0 1) s := fun s _ ↦ by
        have hgf : HasFDerivAt (F t)
            (InnerProductSpace.toDual ℝ (VecN N) (gradient (F t) (x₀ + s • w₀))) (x₀ + s • w₀) :=
          hasGradientAt_iff_hasFDerivAt.mp (hF.2.1 t ht_icc (x₀ + s • w₀)).hasGradientAt
        have hline : HasDerivAt (fun r : ℝ ↦ x₀ + r • w₀) w₀ s := by
          simpa using ((hasDerivAt_id s).smul_const w₀).const_add x₀
        have hd : HasDerivAt g ⟪gradient (F t) (x₀ + s • w₀), w₀⟫_ℝ s := by
          simpa [g, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
            hgf.comp_hasDerivAt s hline
        exact hd.hasDerivWithinAt
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv (fun s _ ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
            ((hc₁ t ht_icc _).trans (le_max_left _ _))
            (oscPart_norm_le_of_mem_admissibleSet hT hu ht_icc) (norm_nonneg _) hc₁'_nn))
        (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      have hg10 : g 1 - g 0 = F t (extIcc T u t) - F t (meanVal T u) := by
        dsimp [g, x₀, w₀]
        have hu_eq : meanVal T u + (1 : ℝ) • extIcc T (oscPart T u) t = extIcc T u t := by
          rw [one_smul, ← extIcc_const hT.le (meanVal T u) t, ← extIcc_add, add_oscPart]
        rw [hu_eq, zero_smul, add_zero]
      rw [Real.norm_eq_abs, hg10, sub_zero, norm_one, mul_one] at hmvt
      rwa [Real.norm_eq_abs])
  rw [sub_zero, abs_of_pos hT] at hb
  calc ‖∫ t in (0 : ℝ)..T, (F t (extIcc T u t) - F t (meanVal T u))‖
      ≤ c₁' * (T * Real.sqrt N * a) * T := hb
    _ = c₁' * T ^ 2 * Real.sqrt N * a := by ring

private lemma hasBasis_cobounded_gt_norm {N : ℕ} {P : VecN N → Prop} :
    (∀ᶠ x in cobounded (VecN N), P x) ↔ ∃ R₀ : ℝ, ∀ x : VecN N, R₀ < ‖x‖ → P x := by
  rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : VecN N)).eventually_iff]
  simp only [true_and, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]

private lemma exists_problemSolution_of_saddle_bounds {N : ℕ} {T a : ℝ}
    {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ)
    {F : ℝ → VecN N → ℝ} (hF : IsPotentialNonlinearity T F)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) (hT : 0 < T)
    (hj_diag : ∀ z ∈ diagSubspace N, j z = 0)
    (hF_coerc : Tendsto (fun x : VecN N ↦ ∫ t in (0 : ℝ)..T, F t x) (cobounded (VecN N)) atTop)
    {β : ℝ} (hker : ∀ w : PathSpace T N, meanValProj hT w = 0 →
      (β : EReal) ≤ TauCeti.szulkinAction (potentialFunctional T F)
        (fun v ↦ psiFunctional T a Φ v + jFunctional hT.le j v) w)
    (hps : IsEnergyPSCondition hT.le a Φ j F) :
    ∃ u : PathSpace T N, IsProblemSolution T a ϕ F j u := by
  let P : PathSpace T N →L[ℝ] PathSpace T N := meanValProj hT
  let φ := potentialFunctional T F
  let ψ : PathSpace T N → EReal := fun v ↦ psiFunctional T a Φ v + jFunctional hT.le j v
  have := finiteDimensional_range_meanValProj (N := N) hT
  let α : ℝ := β - 1
  have hαβ : α < β := by linarith
  obtain ⟨R₀, hR₀⟩ := hasBasis_cobounded_gt_norm.mp
    (Filter.tendsto_atTop.mp hF_coerc (-α))
  let R : ℝ := max (R₀ + 1) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR₀_lt : R₀ < R := lt_of_lt_of_le (lt_add_one R₀) (le_max_left _ _)
  have hS : ∀ v : PathSpace T N, P v = v → ‖v‖ = R →
      TauCeti.szulkinAction φ ψ v ≤ (α : EReal) := by
    intro v hv hnorm
    obtain ⟨x, rfl⟩ := (mem_range_meanValProj_iff hT v).mp hv
    rw [← energyFunctional_eq_szulkinAction, energyFunctional_constPath_eq hT hΦ hj_diag,
      EReal.coe_le_coe_iff]
    rw [norm_constPath_eq hT] at hnorm
    linarith [hR₀ x (hnorm ▸ hR₀_lt)]
  have hcont_int : Continuous (fun x : VecN N ↦ -∫ t in (0 : ℝ)..T, F t x) := by
    have heq : (fun x : VecN N ↦ -∫ t in (0 : ℝ)..T, F t x) =
        fun x ↦ potentialFunctional T F (constPath T x) := funext fun x ↦ by
      rw [potentialFunctional_apply]
      congr 1
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [extIcc_const hT.le]
    rw [heq]
    let constL : VecN N →ₗ[ℝ] PathSpace T N :=
      { toFun := constPath T
        map_add' := constPath_add T
        map_smul' := fun c x ↦ by simp }
    exact (continuous_potentialFunctional hT.le hF).comp
      (LinearMap.continuous_of_finiteDimensional constL)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : VecN N) R).exists_bound_of_continuousOn
    hcont_int.continuousOn
  let M₀ : ℝ := max M₁ β
  have hB : ∀ v : PathSpace T N, P v = v → ‖v‖ ≤ R →
      TauCeti.szulkinAction φ ψ v ≤ (M₀ : EReal) := by
    intro v hv hnorm
    obtain ⟨x, rfl⟩ := (mem_range_meanValProj_iff hT v).mp hv
    rw [← energyFunctional_eq_szulkinAction, energyFunctional_constPath_eq hT hΦ hj_diag,
      EReal.coe_le_coe_iff]
    rw [norm_constPath_eq hT] at hnorm
    have hmem : x ∈ Metric.closedBall (0 : VecN N) R := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    exact (le_abs_self _).trans ((hM₁ x hmem).trans (le_max_left _ _))
  have hps_sz : VariationalAnalysis.IsSzulkinPalaisSmaleAt φ ψ
      (VariationalAnalysis.szulkinSaddleLevel φ ψ P R).toReal := by
    rw [VariationalAnalysis.isSzulkinPalaisSmaleAt_iff]
    intro u hu
    obtain ⟨v, k, hk, htend⟩ := (isEnergyPSCondition_def hT.le a Φ j F).mp hps u
      (isEnergyPSSeq_of_isSzulkinPalaisSmaleSeqAt hT.le Φ hF hj hu)
    exact ⟨v, k, hk, htend⟩
  obtain ⟨u_star, hcrit, _⟩ := VariationalAnalysis.szulkin_saddle_point (meanValProj_idem hT)
    (contDiff_one_potentialFunctional hT.le hF)
    (isProper_psiFunctional_add_jFunctional hT.le hΦ.1.le Φ hj)
    (convex_epigraph_psiFunctional_add_jFunctional hT.le hΦ.2.2.2.2.1
      hΦ.2.2.2.2.2.1.convexOn hj)
    (lowerSemicontinuous_psiFunctional_add_jFunctional hT.le hΦ hj)
    hR_pos hαβ hS hB hker hps_sz
  rw [isSzulkinCriticalPointAt_energy_iff hT.le Φ hF hj] at hcrit
  exact ⟨u_star, thm_3_2_critpoint hΦ hF hj hT hcrit.1⟩

/-- **Theorem 4.12** (`\label{talp2}`, `\label{ALP2}`, `main.tex` lines 954–991): if
$j|_{d_N^1} \equiv 0$, $j|_{D(j)}$ is bounded, $\nabla_u F$ is bounded on
$[0, T] \times \mathbb{R}^N$, and $\lim_{\|x\| \to \infty} \int_0^T F(t, x)\,dt = +\infty$, then
problem (1.1)–(1.2) admits at least one solution. -/
theorem thm_4_12_talp2 {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T)
    (hj_diag : ∀ z ∈ diagSubspace N, j z = 0)
    (hj_bdd : ∃ Mj : ℝ, ∀ z ∈ {w | j w ≠ ⊤}, (j z).toReal ≤ Mj)
    (hgrad_bdd : ∃ c₁ : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : VecN N, ‖gradient (F t) x‖ ≤ c₁)
    (hF_coerc : Tendsto (fun x : VecN N ↦ ∫ t in (0 : ℝ)..T, F t x) (cobounded (VecN N)) atTop) :
    ∃ u : PathSpace T N, IsProblemSolution T a ϕ F j u := by
  obtain ⟨Mj, hMj⟩ := hj_bdd
  obtain ⟨c₁, hc₁⟩ := hgrad_bdd
  let Cosc : ℝ := max c₁ 0 * T ^ 2 * Real.sqrt N * a
  have hker : ∀ w : PathSpace T N, meanValProj hT w = 0 →
      ((-Cosc : ℝ) : EReal) ≤ TauCeti.szulkinAction (potentialFunctional T F)
        (fun v ↦ psiFunctional T a Φ v + jFunctional hT.le j v) w := by
    intro w hw
    rw [← energyFunctional_eq_szulkinAction]
    by_cases hw_dom : w ∈ admissibleSet T a
    · have hm0 : meanVal T w = 0 := (ker_meanValProj_iff hT w).mp hw
      have habs := abs_integral_sub_integral_meanVal_le hT hF hc₁ hw_dom
      rw [hm0] at habs
      have hint0 : (∫ t in (0 : ℝ)..T, F t 0) = 0 := by
        have heq : Set.EqOn (fun t ↦ F t (0 : VecN N)) 0 (Set.uIcc 0 T) := fun t ht ↦ by
          rw [Set.uIcc_of_le hT.le] at ht; exact hF.2.2.2 t ht
        rw [intervalIntegral.integral_congr heq]; simp
      rw [hint0, sub_zero] at habs
      have hF_le : (∫ t in (0 : ℝ)..T, F t (extIcc T w t)) ≤ Cosc :=
        (le_abs_self _).trans habs
      have hpot_ge : ((-Cosc : ℝ) : EReal) ≤ (potentialFunctional T F w : EReal) := by
        rw [EReal.coe_le_coe_iff, potentialFunctional_apply]; linarith
      have hnonneg : (0 : EReal) ≤ psiFunctional T a Φ w + jFunctional hT.le j w :=
        add_nonneg (psiFunctional_nonneg hT.le hΦ w) (jFunctional_nonneg hT.le hj w)
      rw [energyFunctional_apply]
      calc ((-Cosc : ℝ) : EReal) = 0 + ((-Cosc : ℝ) : EReal) := by simp
        _ ≤ (psiFunctional T a Φ w + jFunctional hT.le j w) +
              (potentialFunctional T F w : EReal) :=
            add_le_add hnonneg hpot_ge
    · rw [energyFunctional_apply, psiFunctional_of_not_mem hw_dom, jFunctional_apply,
        EReal.top_add_of_ne_bot ((TauCeti.isProper_iff.mp hj.1).1 _), EReal.top_add_coe]
      exact le_top
  refine exists_problemSolution_of_saddle_bounds hΦ hF hj hT hj_diag hF_coerc hker ?_
  rw [isEnergyPSCondition_def]
  intro u hu
  obtain ⟨hdom, ⟨c, hc⟩, _, _, _⟩ := isEnergyPSSeq_def hT.le a Φ j F u ▸ hu
  have hu_adm : ∀ n, u n ∈ admissibleSet T a := fun n ↦
    ((domain_psi_add_j_eq hT.le Φ hj).subset (hdom n)).1
  have hu_jdom : ∀ n, endpointTrace hT.le (u n) ∈ {z | j z ≠ ⊤} := fun n ↦
    ((domain_psi_add_j_eq hT.le Φ hj).subset (hdom n)).2
  have hc_real : Tendsto (fun n ↦ (energyFunctional hT.le a Φ j F (u n)).toReal) atTop (𝓝 c) :=
    (EReal.tendsto_toReal (EReal.coe_ne_top c) (EReal.coe_ne_bot c)).comp hc
  obtain ⟨ME, hME⟩ := (Metric.isBounded_range_of_tendsto _ hc_real).exists_norm_le
  let K₃ : ℝ := T * (-Φ 0) + Mj + ME + Cosc
  obtain ⟨R_mean, hR_mean⟩ := hasBasis_cobounded_gt_norm.mp
    (Filter.tendsto_atTop.mp hF_coerc (K₃ + 1))
  have hmean_bdd : ∀ n, ‖meanVal T (u n)‖ ≤ max R_mean 0 := fun n ↦ by
    by_contra hgt
    push Not at hgt
    have hr1 : R_mean < ‖meanVal T (u n)‖ := lt_of_le_of_lt (le_max_left _ _) hgt
    have hbig : K₃ + 1 ≤ ∫ t in (0 : ℝ)..T, F t (meanVal T (u n)) := hR_mean _ hr1
    have hpsi_top : psiFunctional T a Φ (u n) ≠ ⊤ := by
      have hmem : u n ∈ {w | psiFunctional T a Φ w ≠ ⊤} := by
        rw [effectiveDomain_psiFunctional]; exact hu_adm n
      exact hmem
    have hj_top : jFunctional hT.le j (u n) ≠ ⊤ := by
      rw [jFunctional_apply]; exact hu_jdom n
    have hE_eq : (energyFunctional hT.le a Φ j F (u n)).toReal =
        (psiFunctional T a Φ (u n)).toReal + (jFunctional hT.le j (u n)).toReal -
          ∫ t in (0 : ℝ)..T, F t (extIcc T (u n) t) := by
      rw [energyFunctional_apply, potentialFunctional_apply,
        ← EReal.coe_toReal hpsi_top (psiFunctional_ne_bot T a Φ (u n)),
        ← EReal.coe_toReal hj_top
          (by rw [jFunctional_apply]; exact (TauCeti.isProper_iff.mp hj.1).1 _),
        ← EReal.coe_add, ← EReal.coe_add]
      simp only [EReal.toReal_coe]
      ring
    have hE_ge : -ME ≤ (energyFunctional hT.le a Φ j F (u n)).toReal := by
      have h1 := hME _ ⟨n, rfl⟩
      rw [Real.norm_eq_abs] at h1
      linarith [neg_abs_le (energyFunctional hT.le a Φ j F (u n)).toReal]
    have hpsi_le := psiFunctional_toReal_le_of_mem hT hΦ (hu_adm n)
    have hj_le : (jFunctional hT.le j (u n)).toReal ≤ Mj := by
      rw [jFunctional_apply]; exact hMj _ (hu_jdom n)
    have habs := abs_integral_sub_integral_meanVal_le hT hF hc₁ (hu_adm n)
    have hdiff_le : (∫ t in (0 : ℝ)..T, F t (meanVal T (u n))) -
        (∫ t in (0 : ℝ)..T, F t (extIcc T (u n) t)) ≤ Cosc := by
      rw [abs_sub_comm] at habs
      exact (le_abs_self _).trans habs
    linarith
  obtain ⟨v, φ, hφ, htend, _⟩ := prop_4_11_convK hT hu_adm hmean_bdd
  exact ⟨v, φ, hφ, htend⟩

/-! ### 4. Trigonometric and Strip–Steklov Example (Example 4.13) -/

private lemma hasDerivAt_trigRadial (ρ β r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ρ * (Real.cos (s - β) - Real.cos β - Real.sin β * s))
      (ρ * (Real.sin (β - r) - Real.sin β)) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - β) (1 : ℝ) r := (hasDerivAt_id r).sub_const β
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (s - β)) (-Real.sin (r - β)) r := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (r - β)).comp r h1
  have h3 : HasDerivAt (fun s : ℝ ↦ Real.sin β * s) (Real.sin β) r := by
    simpa using (hasDerivAt_id r).const_mul (Real.sin β)
  have h4 := ((h2.sub_const (Real.cos β)).sub h3).const_mul ρ
  refine h4.congr_deriv ?_
  have hsin : -Real.sin (r - β) = Real.sin (β - r) := by
    rw [← Real.sin_neg, neg_sub]
  rw [hsin]

private lemma hasFDerivAt_norm_of_ne_zero {N : ℕ} {x : VecN N} (hx : x ≠ 0) :
    HasFDerivAt (fun y : VecN N ↦ ‖y‖) ((‖x‖)⁻¹ • innerSL ℝ x) x := by
  have hsq_ne : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
  have h1 : HasFDerivAt (fun y : VecN N ↦ Real.sqrt (‖y‖ ^ 2)) _ x :=
    ((hasFDerivAt_id x).norm_sq).sqrt hsq_ne
  have heq : (fun y : VecN N ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : VecN N ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [heq] at h1
  refine h1.congr_fderiv ?_
  ext v
  simp only [id_eq, ContinuousLinearMap.comp_id, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat, Real.sqrt_sq (norm_nonneg x), smul_eq_mul]
  ring

private noncomputable def trigRadialGrad {N : ℕ} (ρ β : ℝ) (x : VecN N) : VecN N := by
  classical
  exact if x = 0 then 0 else ((ρ * (Real.sin (β - ‖x‖) - Real.sin β)) / ‖x‖) • x

private lemma hasGradientAt_trigPotential {N : ℕ} (ρ β : ℝ) (x : VecN N) :
    HasGradientAt (fun y : VecN N ↦ ρ * (Real.cos (‖y‖ - β) - Real.cos β - Real.sin β * ‖y‖))
      (trigRadialGrad ρ β x) x := by
  classical
  let ψ' : ℝ → ℝ := fun s ↦ ρ * (Real.sin (β - s) - Real.sin β)
  have hψ'0 : ψ' 0 = 0 := by simp [ψ']
  by_cases hx : x = 0
  · subst hx
    simp only [trigRadialGrad, ↓reduceIte]
    rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have h0 := hasDerivAt_iff_isLittleO_nhds_zero.mp (hψ'0 ▸ hasDerivAt_trigRadial ρ β 0)
    rw [Asymptotics.isLittleO_iff] at h0
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (h0 hc)
    filter_upwards [Metric.ball_mem_nhds (0 : VecN N) hδ_pos] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hnorm_lt : dist ‖y‖ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg y)]; exact hy
    have hbound := hδ hnorm_lt
    simp only [zero_add, norm_zero, hψ'0, sub_self, mul_zero, sub_zero, smul_zero,
      inner_zero_left, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)] at hbound ⊢
    exact hbound
  · simp only [trigRadialGrad, hx, ↓reduceIte, hasGradientAt_iff_hasFDerivAt]
    have hcomp := (hasDerivAt_trigRadial ρ β ‖x‖).comp_hasFDerivAt x
      (hasFDerivAt_norm_of_ne_zero hx)
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    ring

private lemma continuous_trigRadialGrad {N : ℕ} (ρ β : ℝ) :
    Continuous (trigRadialGrad (N := N) ρ β) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    let L : ℝ := |ρ| + 1
    have hL_pos : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL_pos, fun x hx ↦ ?_⟩
    rw [dist_eq_norm] at hx ⊢
    simp only [trigRadialGrad, ↓reduceIte, sub_zero] at hx ⊢
    by_cases hx0 : x = 0
    · simp [hx0, hε]
    · simp only [hx0, ↓reduceIte]
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hsin_le : |Real.sin (β - ‖x‖) - Real.sin β| ≤ ‖x‖ := by
        let g : ℝ → ℝ := fun s ↦ Real.sin (β - s)
        have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) ‖x‖,
            HasDerivWithinAt g (-Real.cos (β - s)) (Set.Icc 0 ‖x‖) s := fun s _ ↦ by
          have hd1 : HasDerivAt (fun r : ℝ ↦ β - r) (-1 : ℝ) s := (hasDerivAt_id s).const_sub β
          have hd2 : HasDerivAt g (-Real.cos (β - s)) s :=
            ((Real.hasDerivAt_sin (β - s)).comp s hd1).congr_deriv (by ring)
          exact hd2.hasDerivWithinAt
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv (fun s _ ↦ by
            rw [Real.norm_eq_abs, abs_neg]; exact Real.abs_cos_le_one _)
          (convex_Icc 0 ‖x‖) (Set.left_mem_Icc.mpr hnx.le) (Set.right_mem_Icc.mpr hnx.le)
        simpa [g, Real.norm_eq_abs, abs_of_nonneg hnx.le] using hmvt
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hnx,
        div_mul_cancel₀ _ hnx.ne']
      calc |ρ| * |Real.sin (β - ‖x‖) - Real.sin β|
          ≤ |ρ| * ‖x‖ := mul_le_mul_of_nonneg_left hsin_le (abs_nonneg ρ)
        _ ≤ L * ‖x‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg x)
        _ < L * (ε / L) := mul_lt_mul_of_pos_left hx hL_pos
        _ = ε := mul_div_cancel₀ _ hL_pos.ne'
  · let g : VecN N → VecN N := fun x ↦ ((ρ * (Real.sin (β - ‖x‖) - Real.sin β)) / ‖x‖) • x
    have hg_cont : ContinuousAt g x₀ := by
      have hnum : ContinuousAt (fun x : VecN N ↦ ρ * (Real.sin (β - ‖x‖) - Real.sin β)) x₀ :=
        continuousAt_const.mul ((Real.continuous_sin.comp
          (continuous_const.sub continuous_norm)).sub continuous_const).continuousAt
      exact (hnum.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx₀)).smul continuousAt_id
    refine hg_cont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx₀] with x hx
    simp [g, trigRadialGrad, hx]

/-- **Example 4.13** (`\label{triex}`, `main.tex` lines 994–999): for $g(x, y) = f(x - y)$ with
$f \in C^1(\mathbb{R}^N; \mathbb{R})$ convex, $f(0) = 0$, $\nabla f(0) = 0$, and
$j = g + I_{S_\sigma}$ ($0 \le \sigma < \infty$), $j$ satisfies $j|_{d_N^1} \equiv 0$ and is
bounded on $D(j)$. Consequently, for $\rho > 0$, $-\pi < \beta < 0$, and
$h \in C([0, T]; \mathbb{R}^N)$ with $\overline{h} = 0$, the forced trigonometric system (4.20)
with boundary potential $j$ admits a solution $u$ satisfying the strip–Steklov boundary
condition of Proposition 4.7. -/
theorem example_4_13_triex {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) (hT : 0 < T)
    {f : VecN N → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_c1 : ContDiff ℝ 1 f)
    (hf0 : f 0 = 0) (hgrad_f0 : gradient f 0 = 0) (σ : ℝ≥0)
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ_gt : -Real.pi < β) (hβ_lt : β < 0)
    {h : PathSpace T N} (hh_mean : meanVal T h = 0) :
    let g : EndpointSpace N → ℝ := fun z ↦ f (z.ofLp.1 - z.ofLp.2)
    let j : EndpointSpace N → EReal :=
      fun z ↦ (g z : EReal) + MonotoneOperator.indicatorEReal (stripSet N (σ : ℝ≥0∞)) z
    let F : ℝ → VecN N → ℝ :=
      fun _ x ↦ ρ * (Real.cos (‖x‖ - β) - Real.cos β - Real.sin β * ‖x‖)
    (∀ z ∈ diagSubspace N, j z = 0) ∧
      (∃ Mj : ℝ, ∀ z ∈ {w | j w ≠ ⊤}, (j z).toReal ≤ Mj) ∧
      ∃ u : PathSpace T N,
        IsForcedProblemSolution T a ϕ F h j u ∧
        IsStripSteklovBC hT a ϕ g (σ : ℝ≥0∞) u ∧
        IsDiffStripSteklovBC hT a ϕ (gradient f) (σ : ℝ≥0∞) u := by
  intro g j F
  have hf_diff : Differentiable ℝ f := hf_c1.differentiable one_ne_zero
  let diffL : EndpointSpace N →L[ℝ] VecN N :=
    (WithLp.fstL 2 ℝ (VecN N) (VecN N)) - (WithLp.sndL 2 ℝ (VecN N) (VecN N))
  have hg_eq : g = f ∘ diffL := rfl
  have hg_conv : ConvexOn ℝ Set.univ g := by
    rw [hg_eq]
    exact hf_conv.comp_linearMap diffL.toLinearMap
  have hg_diff : Differentiable ℝ g := hf_diff.comp diffL.differentiable
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hgrad_g0 : gradient g 0 = 0 := by
    have hf0_fd : fderiv ℝ f 0 = 0 := by
      have h1 := hasGradientAt_iff_hasFDerivAt.mp (hf_diff 0).hasGradientAt
      rw [hgrad_f0, map_zero] at h1
      exact h1.fderiv
    have hg0_fd : fderiv ℝ g 0 = 0 := by
      have h1 := (hf_diff (diffL 0)).hasFDerivAt.comp (0 : EndpointSpace N) diffL.hasFDerivAt
      rw [map_zero, hf0_fd, ContinuousLinearMap.zero_comp] at h1
      exact h1.fderiv
    have h2 : HasGradientAt g 0 0 := by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]
      exact hg0_fd ▸ (hg_diff 0).hasFDerivAt
    exact h2.gradient
  have hj : IsBoundaryPotential j :=
    isBoundaryPotential_add_indicatorEReal_stripSet hg_conv hg_diff hg0 hgrad_g0 (σ : ℝ≥0∞)
  have hj_diag : ∀ z ∈ diagSubspace N, j z = 0 := by
    intro z hz
    have hz_eq : z.ofLp.1 = z.ofLp.2 := mem_diagSubspace_iff.mp hz
    have hz_strip : z ∈ stripSet N (σ : ℝ≥0∞) := by
      rw [mem_stripSet_iff, hz_eq, sub_self, norm_zero, ENNReal.ofReal_zero]
      exact bot_le
    dsimp only [j, g]
    rw [hz_eq, sub_self, hf0, EReal.coe_zero, zero_add]
    exact MonotoneOperator.indicatorEReal_of_mem hz_strip
  obtain ⟨Mj, hMj_ball⟩ := (isCompact_closedBall (0 : VecN N) (σ : ℝ)).exists_bound_of_continuousOn
    hf_diff.continuous.continuousOn
  have hj_bdd : ∃ Mj : ℝ, ∀ z ∈ {w | j w ≠ ⊤}, (j z).toReal ≤ Mj := by
    refine ⟨Mj, fun z hz ↦ ?_⟩
    have hz_strip : z ∈ stripSet N (σ : ℝ≥0∞) := by
      by_contra hnot
      have htop : j z = ⊤ := by simp [j, hnot]
      exact hz htop
    have hz_mem : z.ofLp.1 - z.ofLp.2 ∈ Metric.closedBall (0 : VecN N) (σ : ℝ) := by
      rw [mem_stripSet_iff, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg σ)] at hz_strip
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hjz : j z = (g z : EReal) := by simp [j, hz_strip]
    rw [hjz, EReal.toReal_coe]
    exact (le_abs_self _).trans (hMj_ball _ hz_mem)
  refine ⟨hj_diag, hj_bdd, ?_⟩
  have hF0 : IsPotentialNonlinearity T F := by
    refine ⟨?_, fun _ _ ↦ fun x ↦ (hasGradientAt_trigPotential ρ β x).differentiableAt, ?_,
      fun _ _ ↦ by simp [F]⟩
    · have hcont : Continuous (Function.uncurry F) :=
        continuous_const.mul (((Real.continuous_cos.comp
          ((continuous_norm.comp continuous_snd).sub continuous_const)).sub continuous_const).sub
          (continuous_const.mul (continuous_norm.comp continuous_snd)))
      exact hcont.continuousOn
    · have hgrad_eq : (fun p : ℝ × VecN N ↦ gradient (F p.1) p.2) =
          fun p : ℝ × VecN N ↦ trigRadialGrad (N := N) ρ β p.2 :=
        funext fun p ↦ (hasGradientAt_trigPotential ρ β p.2).gradient
      rw [hgrad_eq]
      exact ((continuous_trigRadialGrad (N := N) ρ β).comp continuous_snd).continuousOn
  let Fh := forcedPotential T F h
  have hFh : IsPotentialNonlinearity T Fh := hF0.forcedPotential hT.le h
  have hgrad_bdd : ∃ c₁ : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x : VecN N, ‖gradient (Fh t) x‖ ≤ c₁ := by
    refine ⟨2 * ρ + ‖h‖, fun t ht x ↦ ?_⟩
    have hgrad_fh : gradient (Fh t) x = trigRadialGrad ρ β x + extIcc T h t := by
      have h1 := ((hF0.2.1 t ht) x).hasGradientAt
      rw [(hasGradientAt_trigPotential ρ β x).gradient] at h1
      have h2 : HasGradientAt (fun y : VecN N ↦ ⟪extIcc T h t, y⟫_ℝ) (extIcc T h t) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        exact (innerSL ℝ (extIcc T h t)).hasFDerivAt.congr_fderiv
          (ContinuousLinearMap.ext fun y ↦ by simp [InnerProductSpace.toDual_apply_apply])
      have hsum := h1.add h2
      rw [← map_add] at hsum
      have hsum' : HasGradientAt (Fh t) (trigRadialGrad ρ β x + extIcc T h t) x :=
        HasGradientAt.congr_of_eventuallyEq (f := F t + fun y : VecN N ↦ ⟪extIcc T h t, y⟫_ℝ) hsum
          (Filter.Eventually.of_forall fun y : VecN N ↦ forcedPotential_apply T F h t y)
      exact hsum'.gradient
    rw [hgrad_fh]
    have hg0_le : ‖trigRadialGrad ρ β x‖ ≤ 2 * ρ := by
      classical
      dsimp only [trigRadialGrad]
      split_ifs with hx0
      · simp; linarith
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hρ, abs_of_pos hnx,
          div_mul_cancel₀ _ hnx.ne']
        have hsin2 : |Real.sin (β - ‖x‖) - Real.sin β| ≤ 2 := by
          calc |Real.sin (β - ‖x‖) - Real.sin β|
              ≤ |Real.sin (β - ‖x‖)| + |Real.sin β| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
            _ = 2 := by norm_num
        nlinarith
    exact (norm_add_le _ _).trans (add_le_add hg0_le (norm_extIcc_le_norm hT.le h t))
  have hFh_coerc : Tendsto (fun x : VecN N ↦ ∫ t in (0 : ℝ)..T, Fh t x)
      (cobounded (VecN N)) atTop := by
    have hsin_neg : Real.sin β < 0 := by
      have hpos : 0 < Real.sin (-β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hpos; linarith
    let s : ℝ := -Real.sin β
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hint_eq : ∀ x : VecN N, (∫ t in (0 : ℝ)..T, Fh t x) = T * F 0 x := fun x ↦ by
      have heq_f : (fun t ↦ Fh t x) = fun t ↦ F 0 x + ⟪extIcc T h t, x⟫_ℝ :=
        funext fun t ↦ by simp [Fh, F]
      have hsum : (∫ t in (0 : ℝ)..T, Fh t x) =
          (∫ _ in (0 : ℝ)..T, F 0 x) + ∫ t in (0 : ℝ)..T, ⟪extIcc T h t, x⟫_ℝ := by
        rw [heq_f]
        exact intervalIntegral.integral_add intervalIntegrable_const
          (((continuous_extIcc hT.le h).inner continuous_const).intervalIntegrable 0 T)
      have hh0 : (∫ t in (0 : ℝ)..T, ⟪extIcc T h t, x⟫_ℝ) = 0 := by
        have hcomm := (innerSL ℝ x).intervalIntegral_comp_comm (μ := volume)
          ((continuous_extIcc hT.le h).intervalIntegrable 0 T)
        simp only [innerSL_apply_apply] at hcomm
        have hint_h : (∫ t in (0 : ℝ)..T, extIcc T h t) = 0 := by
          have hm := hh_mean
          rw [meanVal_def, smul_eq_zero] at hm
          exact hm.resolve_left (inv_ne_zero hT.ne')
        have hint_swap : (∫ t in (0 : ℝ)..T, ⟪extIcc T h t, x⟫_ℝ) =
            ∫ t in (0 : ℝ)..T, ⟪x, extIcc T h t⟫_ℝ :=
          intervalIntegral.integral_congr fun t _ ↦ real_inner_comm _ _
        rw [hint_swap, hcomm, hint_h, inner_zero_right]
      rw [hsum, hh0, add_zero]
      simp
    have hlower : ∀ x : VecN N, (T * ρ * s) * ‖x‖ - 2 * T * ρ ≤ ∫ t in (0 : ℝ)..T, Fh t x := by
      intro x
      rw [hint_eq]
      dsimp only [F]
      have hcos1 : -1 ≤ Real.cos (‖x‖ - β) := Real.neg_one_le_cos _
      have hcos2 : Real.cos β ≤ 1 := Real.cos_le_one _
      have hbracket : s * ‖x‖ - 2 ≤ Real.cos (‖x‖ - β) - Real.cos β - Real.sin β * ‖x‖ := by
        dsimp [s]; linarith
      have hmul := mul_le_mul_of_nonneg_left hbracket (mul_pos hT hρ).le
      linarith [show T * ρ * (s * ‖x‖ - 2) = (T * ρ * s) * ‖x‖ - 2 * T * ρ by ring]
    have htend_lin : Tendsto (fun x : VecN N ↦ (T * ρ * s) * ‖x‖ - 2 * T * ρ)
        (cobounded (VecN N)) atTop :=
      ((tendsto_norm_cobounded_atTop (E := VecN N)).const_mul_atTop (by positivity)).atTop_add
        tendsto_const_nhds
    exact tendsto_atTop_mono hlower htend_lin
  obtain ⟨u, hu⟩ := thm_4_12_talp2 hΦ hFh hj hT hj_diag hj_bdd hgrad_bdd hFh_coerc
  have hu_forced : IsForcedProblemSolution T a ϕ F h j u :=
    (isForcedProblemSolution_iff_isProblemSolution hF0.2.1 h j u).mpr hu
  have hbc := prop_4_7_condsigma_forced hT hg_conv hg_diff hu_forced
  exact ⟨u, hu_forced, hbc, hbc.to_isDiffStripSteklovBC hT hf_diff (fun _ ↦ rfl) hgrad_f0⟩

/-! ### 5. Coercive Existence Without Boundedness of $\nabla_u F$ (Theorem 4.14) -/

/-- **Theorem 4.14 (First Branch)** (`\label{talpcoerc}`, `\label{lessc}`, `main.tex` lines
1009–1026): if $\limsup_{\|x\| \to \infty} F(t, x) < \min_{\overline{B}_a} \Phi - \Phi(0)$
uniformly in $t \in [0, T]$, then problem (1.1)–(1.2) has at least one solution (attaining the
global infimum of $\mathcal{E}$ on $D_\delta(\Psi + J)$). -/
theorem thm_4_14_talpcoerc_min {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T)
    (hless : ∃ ε > 0, ∃ ρ > 0, ∀ t ∈ Set.Icc 0 T, ∀ x : VecN N, ρ < ‖x‖ →
      F t x < sInf (Φ '' Metric.closedBall 0 a) - Φ 0 - ε) :
    ∃ u : PathSpace T N, IsProblemSolution T a ϕ F j u := by
  obtain ⟨ε, hε, ρ, hρ, hF_lt⟩ := hless
  let m : ℝ := sInf (Φ '' Metric.closedBall 0 a)
  have hm_bdd : BddBelow (Φ '' Metric.closedBall 0 a) :=
    (isCompact_closedBall (0 : VecN N) a).bddBelow_image hΦ.2.2.2.2.1
  have hm_le : ∀ y ∈ Metric.closedBall (0 : VecN N) a, m ≤ Φ y := fun y hy ↦
    csInf_le hm_bdd (Set.mem_image_of_mem Φ hy)
  let δ : ℝ := ρ + T * Real.sqrt N * a
  have hTNa_nn : 0 ≤ T * Real.sqrt N * a :=
    mul_nonneg (mul_nonneg hT.le (Real.sqrt_nonneg _)) hΦ.1.le
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let K₀ : Set (PathSpace T N) :=
    {v | v ∈ admissibleSet T a ∧ ‖meanVal T v‖ ≤ δ ∧ energyFunctional hT.le a Φ j F v ≤ 0}
  have hE0 : energyFunctional hT.le a Φ j F 0 = 0 := by
    rw [energyFunctional_apply, psiFunctional_zero hT.le hΦ.1.le Φ,
      jFunctional_zero hT.le hj.2.2.2.1, potentialFunctional_zero hT.le hF.2.2.2]
    simp
  have h0_mem : (0 : PathSpace T N) ∈ K₀ :=
    ⟨zero_mem_admissibleSet hΦ.1.le, by simp [hδ_pos.le], hE0.le⟩
  have hmean_cont : Continuous (meanVal T : PathSpace T N → VecN N) := by
    let L : PathSpace T N →L[ℝ] VecN N := LinearMap.mkContinuous
      { toFun := meanVal T
        map_add' := meanVal_add hT
        map_smul' := fun c u ↦ by simp [meanVal_smul T c u] }
      1 (fun u ↦ by simpa using norm_meanVal_le hT u)
    exact L.continuous
  have hK₀_closed : IsClosed K₀ := by
    have heq : K₀ = admissibleSet T a ∩
        ({v : PathSpace T N | ‖meanVal T v‖ ≤ δ} ∩
          {v : PathSpace T N | energyFunctional hT.le a Φ j F v ≤ 0}) := by
      ext v; simp only [K₀, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [heq]
    exact (isClosed_admissibleSet T a).inter
      ((isClosed_le (continuous_norm.comp hmean_cont) continuous_const).inter
        ((lowerSemicontinuous_energyFunctional hT.le hΦ hF hj).isClosed_preimage 0))
  have hK₀_compact : IsCompact K₀ := by
    rw [isCompact_iff_isSeqCompact]
    intro u hu
    obtain ⟨v, φ, hφ, htend, _⟩ := prop_4_11_convK hT (fun n ↦ (hu n).1) (fun n ↦ (hu n).2.1)
    exact ⟨v, hK₀_closed.mem_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ hu (φ n)),
      φ, hφ, htend⟩
  obtain ⟨u, _, hu_min⟩ :=
    ((lowerSemicontinuous_energyFunctional hT.le hΦ hF hj).lowerSemicontinuousOn K₀).exists_isMinOn
      ⟨0, h0_mem⟩ hK₀_compact
  have hu_le0 : energyFunctional hT.le a Φ j F u ≤ 0 := (hu_min h0_mem).trans_eq hE0
  have hu_univ : IsMinOn (energyFunctional hT.le a Φ j F) Set.univ u := by
    rw [isMinOn_iff]
    intro v _
    by_cases hvK : v ∈ K₀
    · exact hu_min hvK
    · by_cases hv_adm : v ∈ admissibleSet T a
      · by_cases hv_le0 : energyFunctional hT.le a Φ j F v ≤ 0
        · have hv_mean : δ < ‖meanVal T v‖ := by
            by_contra hle; push Not at hle; exact hvK ⟨hv_adm, hle, hv_le0⟩
          have hpsi_top : psiFunctional T a Φ v ≠ ⊤ := by
            have hmem : v ∈ {w | psiFunctional T a Φ w ≠ ⊤} := by
              rw [effectiveDomain_psiFunctional]; exact hv_adm
            exact hmem
          have hj_top : jFunctional hT.le j v ≠ ⊤ := by
            by_contra htop
            have hEtop : energyFunctional hT.le a Φ j F v = ⊤ := by
              rw [energyFunctional_apply, htop,
                EReal.add_top_of_ne_bot (psiFunctional_ne_bot T a Φ v), EReal.top_add_coe]
            rw [hEtop] at hv_le0
            exact not_le_of_gt (EReal.coe_lt_top 0) hv_le0
          have hpsi_ge : T * (m - Φ 0) ≤ (psiFunctional T a Φ v).toReal := by
            rw [psiFunctional_of_mem hv_adm, EReal.toReal_coe]
            have hint : (∫ _ in (0 : ℝ)..T, (m - Φ 0)) ≤
                ∫ t in (0 : ℝ)..T, (Φ (pathWeakDeriv T a v t) - Φ 0) := by
              rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
              refine MeasureTheory.integral_mono_ae (integrableOn_const (by simp)) ?_ ?_
              · change IntegrableOn _ (Set.Ioc 0 T)
                rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
                exact intervalIntegrable_potential_sub_pathWeakDeriv hT hΦ v
              · filter_upwards [norm_pathWeakDeriv_ae_le hΦ.1.le v] with t ht
                have hmem : pathWeakDeriv T a v t ∈ Metric.closedBall 0 a := by
                  rwa [Metric.mem_closedBall, dist_zero_right]
                linarith [hm_le _ hmem]
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
            linarith [show T * (m - Φ 0) = T * m - T * Φ 0 by ring]
          have hF_int_le : (∫ t in (0 : ℝ)..T, F t (extIcc T v t)) ≤ T * (m - Φ 0 - ε) := by
            have hint : (∫ t in (0 : ℝ)..T, F t (extIcc T v t)) ≤
                ∫ _ in (0 : ℝ)..T, (m - Φ 0 - ε) := by
              have hcont : ContinuousOn (fun t ↦ F t (extIcc T v t)) (Set.Icc 0 T) :=
                hF.1.comp (continuousOn_id.prodMk (continuous_extIcc hT.le v).continuousOn)
                  fun _ ht ↦ ⟨ht, trivial⟩
              refine intervalIntegral.integral_mono_on hT.le
                (hcont.intervalIntegrable_of_Icc hT.le) intervalIntegrable_const fun t ht ↦ ?_
              have hvt : ρ < ‖extIcc T v t‖ := by
                have h1 : meanVal T v + extIcc T (oscPart T v) t = extIcc T v t := by
                  have h0 : extIcc T (constPath T (meanVal T v) + oscPart T v) t =
                      extIcc T v t := by rw [add_oscPart]
                  rwa [extIcc_add, extIcc_const hT.le] at h0
                have heq : meanVal T v = extIcc T v t - extIcc T (oscPart T v) t :=
                  eq_sub_of_add_eq h1
                have htri : ‖meanVal T v‖ ≤ ‖extIcc T v t‖ + ‖extIcc T (oscPart T v) t‖ := by
                  rw [heq]; exact norm_sub_le _ _
                have hosc := oscPart_norm_le_of_mem_admissibleSet hT hv_adm ht
                dsimp [δ] at hv_mean
                linarith
              exact (hF_lt t ht _ hvt).le
            simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
            linarith [show T * (m - Φ 0 - ε) = T * m - T * Φ 0 - T * ε by ring]
          have hj_nonneg : 0 ≤ (jFunctional hT.le j v).toReal :=
            EReal.toReal_nonneg (jFunctional_nonneg hT.le hj v)
          have hE_real : (energyFunctional hT.le a Φ j F v).toReal =
              (psiFunctional T a Φ v).toReal + (jFunctional hT.le j v).toReal -
                ∫ t in (0 : ℝ)..T, F t (extIcc T v t) := by
            rw [energyFunctional_apply, potentialFunctional_apply,
              ← EReal.coe_toReal hpsi_top (psiFunctional_ne_bot T a Φ v),
              ← EReal.coe_toReal hj_top
                (by rw [jFunctional_apply]; exact (TauCeti.isProper_iff.mp hj.1).1 _),
              ← EReal.coe_add, ← EReal.coe_add]
            simp only [EReal.toReal_coe]
            ring
          have hE_pos : 0 < (energyFunctional hT.le a Φ j F v).toReal := by
            have hTε : 0 < T * ε := mul_pos hT hε
            linarith [show T * (m - Φ 0) - T * (m - Φ 0 - ε) = T * ε by ring]
          have hE_top : energyFunctional hT.le a Φ j F v ≠ ⊤ := by
            rw [energyFunctional_apply,
              ← EReal.coe_toReal hpsi_top (psiFunctional_ne_bot T a Φ v),
              ← EReal.coe_toReal hj_top
                (by rw [jFunctional_apply]; exact (TauCeti.isProper_iff.mp hj.1).1 _),
              ← EReal.coe_add, ← EReal.coe_add]
            exact EReal.coe_ne_top _
          have hE_gt0 : (0 : EReal) < energyFunctional hT.le a Φ j F v := by
            rw [← EReal.coe_toReal hE_top (energyFunctional_ne_bot hT.le a Φ hj F v),
              EReal.coe_pos]
            exact hE_pos
          exact False.elim (not_lt_of_ge hv_le0 hE_gt0)
        · push Not at hv_le0
          exact hu_le0.trans hv_le0.le
      · rw [energyFunctional_apply (v := v), psiFunctional_of_not_mem hv_adm, jFunctional_apply,
          EReal.top_add_of_ne_bot ((TauCeti.isProper_iff.mp hj.1).1 _), EReal.top_add_coe]
        exact le_top
  exact ⟨u, thm_3_2_critpoint hΦ hF hj hT
    (isEnergyCriticalPoint_of_isMinOn_energyFunctional hT.le hΦ hF hj hu_univ)⟩

/-- **Theorem 4.14 (Second Branch)** (`\label{talpcoerc}`, `\label{ALP2coer}`, `main.tex` lines
1013–1038): if $j|_{d_N^1} \equiv 0$, $j|_{D(j)}$ is bounded, and
$\lim_{\|x\| \to \infty} F(t, x) = +\infty$ uniformly in $t \in [0, T]$, then problem (1.1)–(1.2)
admits at least one solution without requiring boundedness of $\nabla_u F$. -/
theorem thm_4_14_talpcoerc_saddle {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T)
    (hj_diag : ∀ z ∈ diagSubspace N, j z = 0)
    (hj_bdd : ∃ Mj : ℝ, ∀ z ∈ {w | j w ≠ ⊤}, (j z).toReal ≤ Mj)
    (hF_unif : ∀ M : ℝ, ∃ ρ > 0, ∀ t ∈ Set.Icc 0 T, ∀ x : VecN N, ρ < ‖x‖ → M ≤ F t x) :
    ∃ u : PathSpace T N, IsProblemSolution T a ϕ F j u := by
  obtain ⟨Mj, hMj⟩ := hj_bdd
  have hF_coerc : Tendsto (fun x : VecN N ↦ ∫ t in (0 : ℝ)..T, F t x)
      (cobounded (VecN N)) atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    obtain ⟨ρ, _, hρ⟩ := hF_unif (B / T)
    rw [hasBasis_cobounded_gt_norm]
    refine ⟨ρ, fun x hx ↦ ?_⟩
    have hint : (∫ _ in (0 : ℝ)..T, (B / T)) ≤ ∫ t in (0 : ℝ)..T, F t x :=
      intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
        ((hF.1.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ ht ↦ ⟨ht, trivial⟩).intervalIntegrable_of_Icc hT.le)
        fun t ht ↦ hρ t ht x hx
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    rwa [mul_div_cancel₀ _ hT.ne'] at hint
  let Rosc : ℝ := T * Real.sqrt N * a
  obtain ⟨MF, hMF⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : VecN N) Rosc)).exists_bound_of_continuousOn
      (hF.1.mono (Set.prod_mono_right fun _ _ ↦ trivial))
  let Cker : ℝ := T * max MF 0
  have hker : ∀ w : PathSpace T N, meanValProj hT w = 0 →
      ((-Cker : ℝ) : EReal) ≤ TauCeti.szulkinAction (potentialFunctional T F)
        (fun v ↦ psiFunctional T a Φ v + jFunctional hT.le j v) w := by
    intro w hw
    rw [← energyFunctional_eq_szulkinAction]
    by_cases hw_dom : w ∈ admissibleSet T a
    · have hm0 : meanVal T w = 0 := (ker_meanValProj_iff hT w).mp hw
      have hF_le : (∫ t in (0 : ℝ)..T, F t (extIcc T w t)) ≤ Cker := by
        have hint : (∫ t in (0 : ℝ)..T, F t (extIcc T w t)) ≤ ∫ _ in (0 : ℝ)..T, max MF 0 := by
          have hcont : ContinuousOn (fun t ↦ F t (extIcc T w t)) (Set.Icc 0 T) :=
            hF.1.comp (continuousOn_id.prodMk (continuous_extIcc hT.le w).continuousOn)
              fun _ ht ↦ ⟨ht, trivial⟩
          refine intervalIntegral.integral_mono_on hT.le
            (hcont.intervalIntegrable_of_Icc hT.le) intervalIntegrable_const fun t ht ↦ ?_
          have hw_osc : extIcc T w t = extIcc T (oscPart T w) t := by
            have h1 : extIcc T (constPath T (meanVal T w) + oscPart T w) t = extIcc T w t := by
              rw [add_oscPart]
            rw [extIcc_add, hm0, constPath_zero, extIcc_zero, zero_add] at h1
            exact h1.symm
          have hmem : (t, extIcc T w t) ∈ Set.Icc 0 T ×ˢ Metric.closedBall (0 : VecN N) Rosc := by
            refine ⟨ht, ?_⟩
            rw [Metric.mem_closedBall, dist_zero_right, hw_osc]
            exact oscPart_norm_le_of_mem_admissibleSet hT hw_dom ht
          exact (le_abs_self _).trans ((hMF (t, extIcc T w t) hmem).trans (le_max_left _ _))
        simpa [Cker] using hint
      have hpot_ge : ((-Cker : ℝ) : EReal) ≤ (potentialFunctional T F w : EReal) := by
        rw [EReal.coe_le_coe_iff, potentialFunctional_apply]; linarith
      have hnonneg : (0 : EReal) ≤ psiFunctional T a Φ w + jFunctional hT.le j w :=
        add_nonneg (psiFunctional_nonneg hT.le hΦ w) (jFunctional_nonneg hT.le hj w)
      rw [energyFunctional_apply]
      calc ((-Cker : ℝ) : EReal) = 0 + ((-Cker : ℝ) : EReal) := by simp
        _ ≤ (psiFunctional T a Φ w + jFunctional hT.le j w) +
              (potentialFunctional T F w : EReal) :=
            add_le_add hnonneg hpot_ge
    · rw [energyFunctional_apply, psiFunctional_of_not_mem hw_dom, jFunctional_apply,
        EReal.top_add_of_ne_bot ((TauCeti.isProper_iff.mp hj.1).1 _), EReal.top_add_coe]
      exact le_top
  refine exists_problemSolution_of_saddle_bounds hΦ hF hj hT hj_diag hF_coerc hker ?_
  rw [isEnergyPSCondition_def]
  intro u hu
  obtain ⟨hdom, ⟨c, hc⟩, _, _, _⟩ := isEnergyPSSeq_def hT.le a Φ j F u ▸ hu
  have hu_adm : ∀ n, u n ∈ admissibleSet T a := fun n ↦
    ((domain_psi_add_j_eq hT.le Φ hj).subset (hdom n)).1
  have hu_jdom : ∀ n, endpointTrace hT.le (u n) ∈ {z | j z ≠ ⊤} := fun n ↦
    ((domain_psi_add_j_eq hT.le Φ hj).subset (hdom n)).2
  have hc_real : Tendsto (fun n ↦ (energyFunctional hT.le a Φ j F (u n)).toReal) atTop (𝓝 c) :=
    (EReal.tendsto_toReal (EReal.coe_ne_top c) (EReal.coe_ne_bot c)).comp hc
  obtain ⟨ME, hME⟩ := (Metric.isBounded_range_of_tendsto _ hc_real).exists_norm_le
  let K₃ : ℝ := T * (-Φ 0) + Mj + ME
  obtain ⟨ρ, _, hρ⟩ := hF_unif ((K₃ + 1) / T)
  have hmean_bdd : ∀ n, ‖meanVal T (u n)‖ ≤ ρ + Rosc := fun n ↦ by
    by_contra hgt
    push Not at hgt
    have hF_int_ge : K₃ + 1 ≤ ∫ t in (0 : ℝ)..T, F t (extIcc T (u n) t) := by
      have hint : (∫ _ in (0 : ℝ)..T, ((K₃ + 1) / T)) ≤
          ∫ t in (0 : ℝ)..T, F t (extIcc T (u n) t) := by
        have hcont : ContinuousOn (fun t ↦ F t (extIcc T (u n) t)) (Set.Icc 0 T) :=
          hF.1.comp (continuousOn_id.prodMk (continuous_extIcc hT.le (u n)).continuousOn)
            fun _ ht ↦ ⟨ht, trivial⟩
        refine intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
          (hcont.intervalIntegrable_of_Icc hT.le) fun t ht ↦ ?_
        have hut : ρ < ‖extIcc T (u n) t‖ := by
          have h1 : meanVal T (u n) + extIcc T (oscPart T (u n)) t = extIcc T (u n) t := by
            have h0 : extIcc T (constPath T (meanVal T (u n)) + oscPart T (u n)) t =
                extIcc T (u n) t := by rw [add_oscPart]
            rwa [extIcc_add, extIcc_const hT.le] at h0
          have heq : meanVal T (u n) = extIcc T (u n) t - extIcc T (oscPart T (u n)) t :=
            eq_sub_of_add_eq h1
          have htri : ‖meanVal T (u n)‖ ≤
              ‖extIcc T (u n) t‖ + ‖extIcc T (oscPart T (u n)) t‖ := by
            rw [heq]; exact norm_sub_le _ _
          have hosc := oscPart_norm_le_of_mem_admissibleSet hT (hu_adm n) ht
          linarith
        exact hρ t ht _ hut
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
      rwa [mul_div_cancel₀ _ hT.ne'] at hint
    have hpsi_top : psiFunctional T a Φ (u n) ≠ ⊤ := by
      have hmem : u n ∈ {w | psiFunctional T a Φ w ≠ ⊤} := by
        rw [effectiveDomain_psiFunctional]; exact hu_adm n
      exact hmem
    have hj_top : jFunctional hT.le j (u n) ≠ ⊤ := by
      rw [jFunctional_apply]; exact hu_jdom n
    have hE_eq : (energyFunctional hT.le a Φ j F (u n)).toReal =
        (psiFunctional T a Φ (u n)).toReal + (jFunctional hT.le j (u n)).toReal -
          ∫ t in (0 : ℝ)..T, F t (extIcc T (u n) t) := by
      rw [energyFunctional_apply, potentialFunctional_apply,
        ← EReal.coe_toReal hpsi_top (psiFunctional_ne_bot T a Φ (u n)),
        ← EReal.coe_toReal hj_top
          (by rw [jFunctional_apply]; exact (TauCeti.isProper_iff.mp hj.1).1 _),
        ← EReal.coe_add, ← EReal.coe_add]
      simp only [EReal.toReal_coe]
      ring
    have hE_ge : -ME ≤ (energyFunctional hT.le a Φ j F (u n)).toReal := by
      have h1 := hME _ ⟨n, rfl⟩
      rw [Real.norm_eq_abs] at h1
      linarith [neg_abs_le (energyFunctional hT.le a Φ j F (u n)).toReal]
    have hpsi_le := psiFunctional_toReal_le_of_mem hT hΦ (hu_adm n)
    have hj_le : (jFunctional hT.le j (u n)).toReal ≤ Mj := by
      rw [jFunctional_apply]; exact hMj _ (hu_jdom n)
    linarith
  obtain ⟨v, φ, hφ, htend, _⟩ := prop_4_11_convK hT hu_adm hmean_bdd
  exact ⟨v, φ, hφ, htend⟩

/-- **Theorem 4.14** (`\label{talpcoerc}`, `main.tex` lines 1009–1038): if either
$\limsup_{\|x\| \to \infty} F(t, x) < \min_{\overline{B}_a} \Phi - \Phi(0)$ uniformly on
$[0, T]$, or $j|_{d_N^1} \equiv 0$, $j|_{D(j)}$ is bounded, and
$\lim_{\|x\| \to \infty} F(t, x) = +\infty$ uniformly on $[0, T]$, then problem (1.1)–(1.2)
admits at least one solution. -/
theorem thm_4_14_talpcoerc {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T)
    (hcoerc :
      (∃ ε > 0, ∃ ρ > 0, ∀ t ∈ Set.Icc 0 T, ∀ x : VecN N, ρ < ‖x‖ →
        F t x < sInf (Φ '' Metric.closedBall 0 a) - Φ 0 - ε) ∨
      ((∀ z ∈ diagSubspace N, j z = 0) ∧
        (∃ Mj : ℝ, ∀ z ∈ {w | j w ≠ ⊤}, (j z).toReal ≤ Mj) ∧
        (∀ M : ℝ, ∃ ρ > 0, ∀ t ∈ Set.Icc 0 T, ∀ x : VecN N, ρ < ‖x‖ → M ≤ F t x))) :
    ∃ u : PathSpace T N, IsProblemSolution T a ϕ F j u := by
  rcases hcoerc with hmin | ⟨hj_diag, hj_bdd, hF_unif⟩
  · exact thm_4_14_talpcoerc_min hΦ hF hj hT hmin
  · exact thm_4_14_talpcoerc_saddle hΦ hF hj hT hj_diag hj_bdd hF_unif

end Papers.arxiv_2406_09090
