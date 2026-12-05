module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15532.ParabolicComparison
public import Papers.arxiv_2405_15532.ParabolicSystem
public import Papers.arxiv_2405_15532.ParabolicUniqueness

import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Clamped Contraction Invariants, Non-Negativity, and `L^∞` Mass-Dissipation Bounds

This module proves the reusable clamped global existence, Stampacchia non-negativity, `L^∞`
mass-dissipation upper bounds, and exponential lower bounds for general 2D homogeneous Neumann
`m`-compartment quasi-positive dissipative quadratic-Lipschitz reaction-diffusion systems under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.15532».ae_ge_parabolicCylinder_of_slice`: slices-to-cylinder `L²(Ω_b)`
  lower bound transfer.
- `Papers.«arxiv-2405.15532».exists_wkp_sum_bound_le`: automatic `H²(𝒰) ↪ L^∞(𝒰)` sum bound.
- `Papers.«arxiv-2405.15532».exists_clamped_strong_and_global`,
  `existsUnique_global_of_clamped`, `global_invariants_of_clamped`,
  `global_exp_lower_of_clamped`: clamped global existence, uniqueness, non-negativity,
  `L^∞` mass-dissipation bounds, and exponential lower bounds.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 3 (`\label{S3}`, Theorems 1 and 2) and Section 7.1 (Theorem 5).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Interval NNReal Topology

private lemma isFiniteMeasure_restrict_Ioo_inv (b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma continuousOn_sum_inv {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {ι : Type*} (S : Finset ι) {f : ι → X → E}
    {s : Set X} (hf : ∀ i ∈ S, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a r ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a r)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (S : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun s ↦ ∑ i ∈ S, f i s) volume a b ∧
      (∫ s in a..b, ∑ i ∈ S, f i s) = ∑ i ∈ S, ∫ s in a..b, f i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j r hj ih =>
    have h1 := hf j (Finset.mem_insert_self j r)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hj]
    exact ⟨h1.add h2.1, by rw [intervalIntegral.integral_add h1 h2.1, h2.2]⟩

private lemma memLp_sum_inv {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {ι : Type*} (S : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ S, MemLp (f i) 2 μ) : MemLp (fun x ↦ ∑ i ∈ S, f i x) 2 μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp_rw [Finset.sum_empty]; exact MemLp.zero
  | @insert a r ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a r, f i x) = fun x ↦ f a x + ∑ i ∈ r, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a r)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def clampedReaction {m : ℕ} (F : (Fin m → ℝ) → Fin m → ℝ) (η_min K : ℝ)
    (y : Fin m → ℝ) (i : Fin m) : ℝ :=
  F (fun j ↦ max 0 (min K (y j))) i - η_min * max 0 (y i - K)

private lemma abs_max_zero_sub_le (r s : ℝ) : |max 0 r - max 0 s| ≤ |r - s| := by
  rcases le_total 0 r with hr | hr <;> rcases le_total 0 s with hs | hs <;>
    simp [hr, hs, abs_le] <;> constructor <;> linarith [le_abs_self (r - s), neg_le_abs (r - s)]

private lemma abs_clamp_sub_le (K r s : ℝ) : |max 0 (min K r) - max 0 (min K s)| ≤ |r - s| := by
  refine (abs_max_zero_sub_le _ _).trans ?_
  rcases le_total K r with hr | hr <;> rcases le_total K s with hs | hs <;>
    simp [hr, hs, abs_le] <;> constructor <;> linarith [le_abs_self (r - s), neg_le_abs (r - s)]

private lemma clampedReaction_lipschitz {m : ℕ} {F : (Fin m → ℝ) → Fin m → ℝ} {η_min K : ℝ}
    (hQuadLip : ∃ L₀ L₁ : ℝ, 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ∀ (y z : Fin m → ℝ) (i : Fin m),
      |F y i - F z i| ≤ (L₀ + L₁ * (∑ j, |y j| + ∑ j, |z j|)) * ∑ j, |y j - z j|)
    (hη : 0 < η_min) (hK : 0 < K) :
    ∃ K_lip : ℝ, 0 ≤ K_lip ∧ ∀ (y z : Fin m → ℝ) (i : Fin m),
      |clampedReaction F η_min K y i - clampedReaction F η_min K z i| ≤
        K_lip * ∑ j, |y j - z j| := by
  obtain ⟨L₀, L₁, hL₀, hL₁, hQuad⟩ := hQuadLip
  refine ⟨L₀ + L₁ * (2 * (m : ℝ) * K) + η_min, by positivity, fun y z i ↦ ?_⟩
  let cy : Fin m → ℝ := fun j ↦ max 0 (min K (y j))
  let cz : Fin m → ℝ := fun j ↦ max 0 (min K (z j))
  have hcb : ∀ w : Fin m → ℝ, ∑ j : Fin m, |max 0 (min K (w j))| ≤ (m : ℝ) * K := fun w ↦ by
    calc ∑ j : Fin m, |max 0 (min K (w j))|
        ≤ ∑ _ : Fin m, K := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_of_nonneg (le_max_left 0 _)]
          exact max_le hK.le (min_le_left K (w j))
      _ = (m : ℝ) * K := by simp [Finset.sum_const, nsmul_eq_mul]
  have hdiff_F : |F cy i - F cz i| ≤ (L₀ + L₁ * (2 * (m : ℝ) * K)) * ∑ j, |y j - z j| := by
    have h2 : L₀ + L₁ * (∑ j, |cy j| + ∑ j, |cz j|) ≤ L₀ + L₁ * (2 * (m : ℝ) * K) := by
      have := add_le_add (hcb y) (hcb z)
      linarith [mul_le_mul_of_nonneg_left this hL₁]
    exact (hQuad cy cz i).trans (mul_le_mul h2
      (Finset.sum_le_sum fun j _ ↦ abs_clamp_sub_le K (y j) (z j))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
  have hdiff_tail : |η_min * max 0 (y i - K) - η_min * max 0 (z i - K)| ≤
      η_min * ∑ j, |y j - z j| := by
    rw [← mul_sub, abs_mul, abs_of_pos hη]
    refine mul_le_mul_of_nonneg_left ((abs_max_zero_sub_le _ _).trans ?_) hη.le
    rw [sub_sub_sub_cancel_right]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (y j - z j)) (Finset.mem_univ i)
  calc |clampedReaction F η_min K y i - clampedReaction F η_min K z i|
      = |(F cy i - F cz i) - (η_min * max 0 (y i - K) - η_min * max 0 (z i - K))| := by
        dsimp only [clampedReaction, cy, cz]
        ring_nf
    _ ≤ |F cy i - F cz i| + |η_min * max 0 (y i - K) - η_min * max 0 (z i - K)| := abs_sub _ _
    _ ≤ (L₀ + L₁ * (2 * (m : ℝ) * K) + η_min) * ∑ j, |y j - z j| := by linarith

private lemma coeFn_sum_spatialL2 {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {ι : Type*} (S : Finset ι) (w : ι → SpatialL2 𝒰) :
    ((∑ i ∈ S, w i : SpatialL2 𝒰) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ ∑ i ∈ S, (w i : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ 2 _).mono fun x hx ↦ by
      rw [hx]; exact (Finset.sum_empty (f := fun i ↦ (w i : EuclideanSpace ℝ (Fin 2) → ℝ) x)).symm
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (w a) (∑ i ∈ s, w i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private lemma isLinearNeumannParabolicSolution_sum {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {b κ : ℝ} {m : ℕ} {u₀ : Fin m → W1p volume 𝒰 2}
    {h u' : Fin m → ℝ → SpatialL2 𝒰} {u : Fin m → ℝ → W1p volume 𝒰 2}
    (hsol : ∀ i : Fin m,
      IsLinearNeumannParabolicSolution 𝒰 b κ (u₀ i) (fun t ↦ κ • h i t) (u i) (u' i)) :
    IsLinearNeumannParabolicSolution 𝒰 b κ (∑ i, u₀ i) (fun t ↦ κ • ∑ i, h i t)
      (fun t ↦ ∑ i, u i t) (fun t ↦ ∑ i, u' i t) := by
  have := isFiniteMeasure_restrict_Ioo_inv b
  have hv_sum : ∀ w : Fin m → W1p volume 𝒰 2, W1p.value (∑ i, w i) = ∑ i, W1p.value (w i) :=
    fun w ↦ by simp_rw [← W1p.valueL_apply]; exact map_sum _ _ _
  refine isLinearNeumannParabolicSolution_iff.mpr
    ⟨continuousOn_sum_inv _ fun i _ ↦ (isLinearNeumannParabolicSolution_iff.mp (hsol i)).1,
      Finset.sum_congr rfl fun i _ ↦ (isLinearNeumannParabolicSolution_iff.mp (hsol i)).2.1,
      memLp_sum_inv Finset.univ fun i _ ↦
        (isLinearNeumannParabolicSolution_iff.mp (hsol i)).2.2.1, fun t ht ↦ ?_, ?_⟩
  · have hi : ∀ i : Fin m, IntervalIntegrable (u' i) volume 0 t := fun i ↦
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        (IntegrableOn.mono_set
          ((isLinearNeumannParabolicSolution_iff.mp (hsol i)).2.2.1.integrable one_le_two)
          (Ioo_subset_Ioo_right ht.2))
    rw [hv_sum, hv_sum, (intervalIntegral_sum_inv Finset.univ fun i _ ↦ hi i).2,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      (isLinearNeumannParabolicSolution_iff.mp (hsol i)).2.2.2.1 t ht
  · filter_upwards [ae_all_iff.mpr fun i ↦
      (isLinearNeumannParabolicSolution_iff.mp (hsol i)).2.2.2.2] with t ht v
    have hg_sum : W1p.gradient (∑ i, u i t) = ∑ i, W1p.gradient (u i t) := by
      simp_rw [← W1p.gradientL_apply]; exact map_sum _ _ _
    rw [hg_sum, Finset.smul_sum, sum_inner, sum_inner, sum_inner, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ ht i v

/-- Transfers a uniform constant lower bound from time-slice functions `v t` to the parabolic
cylinder class `f : Lp ℝ 2 (parabolicCylinderMeasure 𝒰 b)`. -/
theorem ae_ge_parabolicCylinder_of_slice {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))} {b c : ℝ}
    (f : Lp ℝ 2 (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b))
    {v : ℝ → SpatialL2 𝒰}
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b),
      (v t : _ → ℝ) =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ f (x, t))
    (hge : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b),
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] v t) :
    (fun _ : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c)
      ≤ᵐ[parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b] f := by
  have heq : (fun _ : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c)
      =ᵐ[parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b] fun z ↦ min c (f z) :=
    ae_eq_parabolicCylinderMeasure_of_slice_ae aestronglyMeasurable_const
      ((continuous_const.min continuous_id).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
      (by
        filter_upwards [hslice, hge] with t ht1 ht2
        filter_upwards [ht1, ht2] with x hx1 hx2
        exact (min_eq_left (hx1 ▸ hx2)).symm)
  filter_upwards [heq] with z hz
  change c = min c (f z) at hz
  rw [hz]
  exact min_le_right c (f z)

private lemma memLp_top_parabolicCylinder_of_slice {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    {b K : ℝ} (f : Lp ℝ 2 (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b))
    {v : ℝ → SpatialL2 𝒰}
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b),
      (v t : _ → ℝ) =ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ f (x, t))
    (hbds : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) b),
      ∀ᵐ x ∂volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2))),
        0 ≤ (v t : EuclideanSpace ℝ (Fin 2) → ℝ) x ∧
          (v t : EuclideanSpace ℝ (Fin 2) → ℝ) x ≤ K) :
    MemLp f ∞ (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b) := by
  have h0 :=
    ae_ge_parabolicCylinder_of_slice f hslice (hbds.mono fun _ ht ↦ ht.mono fun _ hx ↦ hx.1)
  have hle_eq : f =ᵐ[parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b]
      fun z ↦ min K (f z) :=
    ae_eq_parabolicCylinderMeasure_of_slice_ae (Lp.aestronglyMeasurable f)
      ((continuous_const.min continuous_id).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
      (by
        filter_upwards [hslice, hbds] with t ht1 ht2
        filter_upwards [ht1, ht2] with x hx1 hx2
        exact (min_eq_right (hx1 ▸ hx2.2)).symm)
  refine memLp_top_of_bound (Lp.aestronglyMeasurable f) K ?_
  filter_upwards [h0, hle_eq] with z hz0 hzK
  rw [Real.norm_eq_abs, abs_of_nonneg hz0, hzK]
  exact min_le_left K (f z)

private lemma clamped_on_interval_bounds {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b d Λ η_min M₀ : ℝ} (hb : 0 < b) (hd : 0 < d) (hη : 0 < η_min) (hM₀ : 0 ≤ M₀)
    {m : ℕ} {F : (Fin m → ℝ) → Fin m → ℝ}
    (hQP : ∀ (y : Fin m → ℝ) (i : Fin m), (∀ j, 0 ≤ y j) → y i = 0 → 0 ≤ F y i)
    (hDiss : ∀ y : Fin m → ℝ, (∀ j, 0 ≤ y j) → ∑ i, F y i ≤ Λ - η_min * ∑ i, y i)
    (hΛ : 0 < Λ) (ψ₀ : Fin m → Wkp volume 𝒰 2 2)
    (hψ₀ : ∀ i : Fin m, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hsum₀ : (fun x ↦ ∑ i : Fin m, (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ Λ / η_min + M₀)
    {U_sp : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b))}
    {U_tm : Fin m → BochnerW1p b 2 (SpatialL2 𝒰)} {u : Fin m → ℝ → W1p volume 𝒰 2}
    {u_cyl v_dt : Fin m → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)}
    (hs_c : IsStrongReactionDiffusionSolution 𝒰 b m d
      (clampedReaction F η_min (Λ / η_min + M₀ + 1)) (fun i ↦ Wkp.firstOrder 1 (ψ₀ i))
      U_sp U_tm u u_cyl v_dt) :
    (∀ t ∈ Icc 0 b,
      (∀ i : Fin m, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      (fun x ↦ ∑ i : Fin m, (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        fun _ ↦ Λ / η_min + M₀ * Real.exp (-η_min * t)) ∧
    IsStrongReactionDiffusionSolution 𝒰 b m d F (fun i ↦ Wkp.firstOrder 1 (ψ₀ i))
      U_sp U_tm u u_cyl v_dt ∧
    (∀ i : Fin m, MemLp (u i) ∞ (volume.restrict (Ioo (0 : ℝ) b))) ∧
    ∀ i : Fin m, MemLp (u_cyl i) ∞
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b) := by
  have := isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  have := isFiniteMeasure_restrict_Ioo_inv b
  let μ := volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))
  let u₀ : Fin m → W1p volume 𝒰 2 := fun i ↦ Wkp.firstOrder 1 (ψ₀ i)
  let K : ℝ := Λ / η_min + M₀ + 1
  have hK : 0 < K := by positivity
  obtain ⟨hc, _, _, hsol_c, hF_c, _⟩ :=
    exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb hd hs_c
  have hnn : ∀ i : Fin m, ∀ t ∈ Icc 0 b, 0 ≤ᵐ[μ] (W1p.value (u i t) : _ → ℝ) := fun i t ht ↦ by
    have hu0_i : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) ≤ᵐ[μ] W1p.value (u₀ i) := by
      dsimp only [u₀]
      rw [Wkp.value_firstOrder 1 (ψ₀ i)]
      exact hψ₀ i
    refine (ae_ge_const_of_isLinearNeumannParabolicSolution hb.le (inv_pos.mpr hd) 0
      (hsol_c i) hu0_i ?_ ht).2
    filter_upwards [hF_c i] with s hs
    filter_upwards [hs, Lp.coeFn_smul d⁻¹ (hc i s)] with x hFx hsm hx_lt
    rw [hsm, Pi.smul_apply, smul_eq_mul, hFx]
    dsimp only [clampedReaction]
    rw [max_eq_left (by linarith : W1p.value (u i s) x - K ≤ 0), mul_zero, sub_zero]
    exact mul_nonneg (inv_pos.mpr hd).le (hQP _ i (fun j ↦ le_max_left 0 _)
      (max_eq_left ((min_le_right K _).trans hx_lt.le)))
  have hv_sum_ae : ∀ w : Fin m → W1p volume 𝒰 2,
      (W1p.value (∑ i, w i) : _ → ℝ) =ᵐ[μ] fun x ↦ ∑ i : Fin m, W1p.value (w i) x := fun w ↦ by
    have : W1p.value (∑ i, w i) = ∑ i, W1p.value (w i) := by
      simp_rw [← W1p.valueL_apply]
      exact map_sum _ _ _
    rw [this]
    exact coeFn_sum_spatialL2 Finset.univ (fun i ↦ W1p.value (w i))
  have hsum_bd : ∀ t ∈ Icc 0 b, (fun x ↦ ∑ i : Fin m, (W1p.value (u i t) : _ → ℝ) x) ≤ᵐ[μ]
      fun _ ↦ Λ / η_min + M₀ * Real.exp (-η_min * t) := fun t ht ↦ by
    have hu0_sum : (W1p.value (∑ i, u₀ i) : _ → ℝ) ≤ᵐ[μ] fun _ ↦ Λ / η_min + M₀ := by
      filter_upwards [hv_sum_ae u₀, hsum₀] with x hx1 hx2
      rw [hx1]
      have : (∑ i : Fin m, W1p.value (u₀ i) x) = ∑ i : Fin m, Wkp.value 2 (ψ₀ i) x :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [u₀]; rw [Wkp.value_firstOrder 1 (ψ₀ i)]
      rwa [this]
    have hcmp := ae_le_const_add_exp_of_linear_reaction h𝒰.isBounded hb.le hd hη
      (isLinearNeumannParabolicSolution_sum hsol_c) hu0_sum ?_ ht
    · filter_upwards [hv_sum_ae (fun i ↦ u i t), hcmp] with x hx1 hx2; rwa [← hx1]
    · filter_upwards [ae_all_iff.mpr hF_c, ae_restrict_mem measurableSet_Ioo] with s hs_F hs
      filter_upwards [coeFn_sum_spatialL2 Finset.univ (fun i ↦ hc i s), ae_all_iff.mpr hs_F,
        hv_sum_ae (fun i ↦ u i s),
        ae_all_iff.mpr fun j ↦ hnn j s (Ioo_subset_Icc_self hs)] with x hcs hFx hvs hnnx
      rw [hcs, hvs, show (∑ i : Fin m, hc i s x) =
        ∑ i : Fin m, clampedReaction F η_min K (fun j ↦ W1p.value (u j s) x) i from
          Finset.sum_congr rfl fun i _ ↦ hFx i]
      have hF := hDiss (fun j ↦ max 0 (min K (W1p.value (u j s) x))) fun j ↦ le_max_left 0 _
      have hsum : (∑ i : Fin m, max 0 (min K (W1p.value (u i s) x))) +
          ∑ i : Fin m, max 0 (W1p.value (u i s) x - K) = ∑ i : Fin m, W1p.value (u i s) x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [max_eq_right (le_min hK.le (hnnx j))]
        rcases le_total K (W1p.value (u j s) x) with hle | hle
        · rw [min_eq_left hle, max_eq_right (sub_nonneg.mpr hle)]; ring
        · rw [min_eq_right hle, max_eq_left (sub_nonpos.mpr hle), add_zero]
      rw [Finset.mul_sum] at hF
      have hmul := congrArg (η_min * ·) hsum
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum] at hmul
      simp only [clampedReaction, Finset.sum_sub_distrib, Finset.mul_sum]
      linarith
  have hbds_K : ∀ t ∈ Icc 0 b, ∀ᵐ x ∂μ, ∀ j : Fin m,
      0 ≤ W1p.value (u j t) x ∧ W1p.value (u j t) x ≤ K := fun t ht ↦ by
    filter_upwards [ae_all_iff.mpr fun j ↦ hnn j t ht, hsum_bd t ht] with x hnnx hsumx j
    refine ⟨hnnx j, ?_⟩
    have h1 := Finset.single_le_sum (fun i _ ↦ hnnx i) (Finset.mem_univ j)
    have h2 : M₀ * Real.exp (-η_min * t) ≤ M₀ * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])) hM₀
    dsimp only [K]
    linarith [hsumx]
  rcases isStrongReactionDiffusionSolution_iff.mp hs_c with
    ⟨hc0, hsp, htm, hcyl, hvdt, htr, hftc, hneum, hpde_c⟩
  have hs_F : IsStrongReactionDiffusionSolution 𝒰 b m d F u₀ U_sp U_tm u u_cyl v_dt := by
    refine isStrongReactionDiffusionSolution_iff.mpr
      ⟨hc0, hsp, htm, hcyl, hvdt, htr, hftc, hneum, fun i ↦ ?_⟩
    filter_upwards [hpde_c i, ae_restrict_mem measurableSet_Ioo] with t ht_pde ht
    filter_upwards [ht_pde, hbds_K t (Ioo_subset_Icc_self ht)] with x hx hbdsx
    rw [hx]
    dsimp only [clampedReaction]
    have hcl : (fun j ↦ max 0 (min K (W1p.value (u j t) x))) =
        fun j ↦ W1p.value (u j t) x := funext fun j ↦ by
      rw [min_eq_right (hbdsx j).2, max_eq_right (hbdsx j).1]
    rw [hcl, max_eq_left (sub_nonpos.mpr (hbdsx i).2), mul_zero, sub_zero]
  exact ⟨fun t ht ↦ ⟨fun i ↦ hnn i t ht, hsum_bd t ht⟩, hs_F,
    fun i ↦ (hc0 i).1.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self ∞,
    fun i ↦ memLp_top_parabolicCylinder_of_slice (u_cyl i) (hcyl i) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hbds_K t (Ioo_subset_Icc_self ht)).mono fun x hx ↦ hx i⟩

/-- Automatic `H²(𝒰) ↪ L^∞(𝒰)` sum bound `∑ i, ψ₀ i ≤ Λ / η_min + M₀` with `M₀ ≥ 0`. -/
theorem exists_wkp_sum_bound_le {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {Λ η_min : ℝ} (hΛ : 0 < Λ) (hη : 0 < η_min) {m : ℕ} (ψ₀ : Fin m → Wkp volume 𝒰 2 2) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      (fun x ↦ ∑ i : Fin m, (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ Λ / η_min + M₀ := by
  obtain ⟨C, hC, hSob⟩ := exists_ae_abs_le_of_wkp_two_dim2 h𝒰
  refine ⟨C * ∑ i : Fin m, ‖ψ₀ i‖, by positivity, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ hSob (ψ₀ i)] with x hx
  have h1 : ∑ i : Fin m, Wkp.value 2 (ψ₀ i) x ≤ C * ∑ i : Fin m, ‖ψ₀ i‖ := by
    calc ∑ i : Fin m, Wkp.value 2 (ψ₀ i) x
        ≤ ∑ i : Fin m, |Wkp.value 2 (ψ₀ i) x| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ ≤ ∑ i : Fin m, C * ‖ψ₀ i‖ := Finset.sum_le_sum fun i _ ↦ hx i
      _ = C * ∑ i : Fin m, ‖ψ₀ i‖ := by rw [Finset.mul_sum]
  linarith [div_pos hΛ hη]

/-- Global strong existence, invariants, and finite-horizon `L^∞` regularity for quasi-positive
dissipative 2D quadratic-Lipschitz systems via clamped Picard approximation. -/
theorem exists_clamped_strong_and_global {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {d Λ η_min M₀ : ℝ} (hd : 0 < d) (hΛ : 0 < Λ) (hη : 0 < η_min) (hM₀ : 0 ≤ M₀)
    {m : ℕ} {F : (Fin m → ℝ) → Fin m → ℝ}
    (hQuadLip : ∃ L₀ L₁ : ℝ, 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ∀ (y z : Fin m → ℝ) (i : Fin m),
      |F y i - F z i| ≤ (L₀ + L₁ * (∑ j, |y j| + ∑ j, |z j|)) * ∑ j, |y j - z j|)
    (hQP : ∀ (y : Fin m → ℝ) (i : Fin m), (∀ j, 0 ≤ y j) → y i = 0 → 0 ≤ F y i)
    (hDiss : ∀ y : Fin m → ℝ, (∀ j, 0 ≤ y j) → ∑ i, F y i ≤ Λ - η_min * ∑ i, y i)
    (ψ₀ : Fin m → Wkp volume 𝒰 2 2)
    (hψ₀ : ∀ i : Fin m, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hsum₀ : (fun x ↦ ∑ i : Fin m, (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ Λ / η_min + M₀) :
    ∃ u : Fin m → ℝ → W1p volume 𝒰 2,
      IsGlobalStrongReactionDiffusionSolution 𝒰 m d F (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u ∧
      (∀ t : ℝ, 0 ≤ t →
        (∀ i : Fin m, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
        (fun x ↦ ∑ i : Fin m, (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
          ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          fun _ ↦ Λ / η_min + M₀ * Real.exp (-η_min * t)) ∧
      ∀ b : ℝ, 0 < b →
        ∃ (U_sp : Fin m → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b)))
          (U_tm : Fin m → BochnerW1p b 2 (SpatialL2 𝒰))
          (u_cyl v_dt : Fin m → Lp ℝ 2
            (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)),
          IsStrongReactionDiffusionSolution 𝒰 b m d F (fun i ↦ Wkp.firstOrder 1 (ψ₀ i))
            U_sp U_tm u u_cyl v_dt ∧
          (∀ i : Fin m, MemLp (u i) ∞ (volume.restrict (Ioo (0 : ℝ) b))) ∧
          ∀ i : Fin m, MemLp (u_cyl i) ∞
            (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b) := by
  obtain ⟨u, hu_clamped, _⟩ := existsUnique_globalStrongReactionDiffusion_of_lipschitz h𝒰 hd
    (clampedReaction F η_min (Λ / η_min + M₀ + 1))
    (clampedReaction_lipschitz hQuadLip hη (by positivity)) (fun i ↦ Wkp.firstOrder 1 (ψ₀ i))
  refine ⟨u, isGlobalStrongReactionDiffusionSolution_iff.mpr fun b hb ↦ ?_, fun t ht ↦ ?_,
    fun b hb ↦ ?_⟩
  · obtain ⟨U_sp, U_tm, u_cyl, v_dt, hs_c⟩ :=
      isGlobalStrongReactionDiffusionSolution_iff.mp hu_clamped b hb
    exact ⟨U_sp, U_tm, u_cyl, v_dt,
      (clamped_on_interval_bounds h𝒰 hb hd hη hM₀ hQP hDiss hΛ ψ₀ hψ₀ hsum₀ hs_c).2.1⟩
  · obtain ⟨U_sp, U_tm, u_cyl, v_dt, hs_c⟩ :=
      isGlobalStrongReactionDiffusionSolution_iff.mp hu_clamped (t + 1) (by linarith)
    exact (clamped_on_interval_bounds h𝒰 (by linarith : 0 < t + 1) hd hη hM₀ hQP hDiss hΛ
      ψ₀ hψ₀ hsum₀ hs_c).1 t ⟨ht, by linarith⟩
  · obtain ⟨U_sp, U_tm, u_cyl, v_dt, hs_c⟩ :=
      isGlobalStrongReactionDiffusionSolution_iff.mp hu_clamped b hb
    have hbd := clamped_on_interval_bounds h𝒰 hb hd hη hM₀ hQP hDiss hΛ ψ₀ hψ₀ hsum₀ hs_c
    exact ⟨U_sp, U_tm, u_cyl, v_dt, hbd.2.1, hbd.2.2.1, hbd.2.2.2⟩

/-- Global existence and unconditional uniqueness for quasi-positive dissipative 2D
quadratic-Lipschitz systems. -/
theorem existsUnique_global_of_clamped {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {d Λ η_min : ℝ} (hd : 0 < d) (hΛ : 0 < Λ) (hη : 0 < η_min)
    {m : ℕ} {F : (Fin m → ℝ) → Fin m → ℝ}
    (hQuadLip : ∃ L₀ L₁ : ℝ, 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ∀ (y z : Fin m → ℝ) (i : Fin m),
      |F y i - F z i| ≤ (L₀ + L₁ * (∑ j, |y j| + ∑ j, |z j|)) * ∑ j, |y j - z j|)
    (hQP : ∀ (y : Fin m → ℝ) (i : Fin m), (∀ j, 0 ≤ y j) → y i = 0 → 0 ≤ F y i)
    (hDiss : ∀ y : Fin m → ℝ, (∀ j, 0 ≤ y j) → ∑ i, F y i ≤ Λ - η_min * ∑ i, y i)
    (ψ₀ : Fin m → Wkp volume 𝒰 2 2)
    (hψ₀ : ∀ i : Fin m, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) :
    ∃ u : Fin m → ℝ → W1p volume 𝒰 2,
      IsGlobalStrongReactionDiffusionSolution 𝒰 m d F (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u ∧
      ∀ v : Fin m → ℝ → W1p volume 𝒰 2,
        IsGlobalStrongReactionDiffusionSolution 𝒰 m d F (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) v →
        ∀ i : Fin m, EqOn (v i) (u i) (Ici 0) := by
  obtain ⟨M₀, hM₀, hsum₀⟩ := exists_wkp_sum_bound_le h𝒰 hΛ hη ψ₀
  obtain ⟨u, hu, _, _⟩ :=
    exists_clamped_strong_and_global h𝒰 hd hΛ hη hM₀ hQuadLip hQP hDiss ψ₀ hψ₀ hsum₀
  refine ⟨u, hu, fun v hv i t ht ↦ ?_⟩
  have hb : 0 < t + 1 := by linarith [mem_Ici.mp ht]
  obtain ⟨_, _, _, _, hs₁⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hv _ hb
  obtain ⟨_, _, _, _, hs₂⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu _ hb
  exact eqOn_of_isStrongReactionDiffusionSolution_of_quadratic_lip h𝒰 hb hd hQuadLip hs₁ hs₂
    i ⟨ht, by linarith⟩

/-- Non-negativity and exponential `L^∞` mass-dissipation invariant for any global strong
solution of a quasi-positive dissipative 2D quadratic-Lipschitz system. -/
theorem global_invariants_of_clamped {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {d Λ η_min M₀ : ℝ} (hd : 0 < d) (hΛ : 0 < Λ) (hη : 0 < η_min) (hM₀ : 0 ≤ M₀)
    {m : ℕ} {F : (Fin m → ℝ) → Fin m → ℝ}
    (hQuadLip : ∃ L₀ L₁ : ℝ, 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ∀ (y z : Fin m → ℝ) (i : Fin m),
      |F y i - F z i| ≤ (L₀ + L₁ * (∑ j, |y j| + ∑ j, |z j|)) * ∑ j, |y j - z j|)
    (hQP : ∀ (y : Fin m → ℝ) (i : Fin m), (∀ j, 0 ≤ y j) → y i = 0 → 0 ≤ F y i)
    (hDiss : ∀ y : Fin m → ℝ, (∀ j, 0 ≤ y j) → ∑ i, F y i ≤ Λ - η_min * ∑ i, y i)
    (ψ₀ : Fin m → Wkp volume 𝒰 2 2)
    (hψ₀ : ∀ i : Fin m, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hsum₀ : (fun x ↦ ∑ i : Fin m, (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ Λ / η_min + M₀)
    {u : Fin m → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 m d F (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u) :
    ∀ t : ℝ, 0 ≤ t →
      (∀ i : Fin m, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      (fun x ↦ ∑ i : Fin m, (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        fun _ ↦ Λ / η_min + M₀ * Real.exp (-η_min * t) := by
  obtain ⟨u_ref, hu_ref, hinv, _⟩ :=
    exists_clamped_strong_and_global h𝒰 hd hΛ hη hM₀ hQuadLip hQP hDiss ψ₀ hψ₀ hsum₀
  intro t ht
  have hb_pos : 0 < t + 1 := by linarith
  obtain ⟨_, _, _, _, hs₁⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu _ hb_pos
  obtain ⟨_, _, _, _, hs₂⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu_ref _ hb_pos
  have heq :=
    eqOn_of_isStrongReactionDiffusionSolution_of_quadratic_lip h𝒰 hb_pos hd hQuadLip hs₁ hs₂
  have h1 := hinv t ht
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [heq i ⟨ht, by linarith⟩]
    exact h1.1 i
  · have hfn : (fun x ↦ ∑ i : Fin m, (W1p.value (u i t) : _ → ℝ) x) =
        fun x ↦ ∑ i : Fin m, (W1p.value (u_ref i t) : _ → ℝ) x :=
      funext fun x ↦ Finset.sum_congr rfl fun i _ ↦ by rw [heq i ⟨ht, by linarith⟩]
    rw [hfn]
    exact h1.2

/-- Exponential lower bound on `[0, T]` from uniform positive initial lower bounds `c₀ ≤ ψ₀ i` a.e.
for global strong solutions of dissipative 2D quadratic-Lipschitz systems. -/
theorem global_exp_lower_of_clamped {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {d Λ η_min : ℝ} (hd : 0 < d) (hΛ : 0 < Λ) (hη : 0 < η_min)
    {m : ℕ} {F : (Fin m → ℝ) → Fin m → ℝ}
    (hQuadLip : ∃ L₀ L₁ : ℝ, 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ∀ (y z : Fin m → ℝ) (i : Fin m),
      |F y i - F z i| ≤ (L₀ + L₁ * (∑ j, |y j| + ∑ j, |z j|)) * ∑ j, |y j - z j|)
    (hQP : ∀ (y : Fin m → ℝ) (i : Fin m), (∀ j, 0 ≤ y j) → y i = 0 → 0 ≤ F y i)
    (hDiss : ∀ y : Fin m → ℝ, (∀ j, 0 ≤ y j) → ∑ i, F y i ≤ Λ - η_min * ∑ i, y i)
    (hLow : ∀ K : ℝ, 0 ≤ K → ∃ α : ℝ, 0 < α ∧ ∀ (y : Fin m → ℝ) (i : Fin m),
      (∀ j, 0 ≤ y j ∧ y j ≤ K) → -α * y i ≤ F y i)
    {ψ₀ : Fin m → Wkp volume 𝒰 2 2}
    (hψ₀ : ∀ i : Fin m, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    {u : Fin m → ℝ → W1p volume 𝒰 2}
    (hu : IsGlobalStrongReactionDiffusionSolution 𝒰 m d F (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) u)
    {T c₀ : ℝ} (hT : 0 < T)
    (hc₀ : ∀ i : Fin m, (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) :
    ∃ α : ℝ, 0 < α ∧ ∀ i : Fin m, ∀ t ∈ Icc 0 T,
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀ * Real.exp (-α * t))
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  have := isFiniteMeasure_restrict_of_isBounded h𝒰.isBounded
  obtain ⟨M₀, hM₀, hsum₀⟩ := exists_wkp_sum_bound_le h𝒰 hΛ hη ψ₀
  have hinv := global_invariants_of_clamped h𝒰 hd hΛ hη hM₀ hQuadLip hQP hDiss ψ₀ hψ₀ hsum₀ hu
  obtain ⟨α, hα, hF_low⟩ := hLow (Λ / η_min + M₀) (by positivity)
  obtain ⟨_, _, _, _, hs⟩ := isGlobalStrongReactionDiffusionSolution_iff.mp hu T hT
  obtain ⟨_, _, _, hsol, hF, _⟩ := exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hT hd hs
  refine ⟨α, hα, fun i t ht ↦ ?_⟩
  have hu0_i : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀) ≤ᵐ[volume.restrict (𝒰 : Set _)]
      (W1p.value (Wkp.firstOrder 1 (ψ₀ i)) : _ → ℝ) := by
    rw [Wkp.value_firstOrder 1 (ψ₀ i)]
    exact hc₀ i
  refine ae_ge_exp_mul_of_linear_lower h𝒰.isBounded hT.le hd (hsol i) hu0_i ?_ ht
  filter_upwards [hF i, ae_restrict_mem measurableSet_Ioo] with s hs_F hs_oo
  filter_upwards [hs_F, ae_all_iff.mpr (hinv s hs_oo.1.le).1,
    (hinv s hs_oo.1.le).2] with x hx_F hnnx hsumx
  rw [hx_F]
  refine hF_low (fun j ↦ W1p.value (u j s) x) i fun j ↦ ⟨hnnx j, ?_⟩
  have h1 := Finset.single_le_sum (fun k _ ↦ hnnx k) (Finset.mem_univ j)
  have h2 : M₀ * Real.exp (-η_min * s) ≤ M₀ * 1 :=
    mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [hs_oo.1])) hM₀
  linarith [hsumx]

end Papers.arxiv_2405_15532
