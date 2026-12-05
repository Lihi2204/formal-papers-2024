module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ting Chen, "Stochastic motions of the
   two-dimensional many-body delta-Bose gas, IV: Transformations of relative motions",
   arXiv:2401.17243v2, https://arxiv.org/abs/2401.17243v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.PathwiseStieltjes
public import Papers.arxiv_2401_17243.Algebra
public import TauCeti.Probability.BrownianMotion.QuadraticVariation

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.Process.Indistinguishable

/-!
# Brownian Transformations and Quadratic Covariation (`arXiv:2401.17243`)

Brownian transformation theory for Yu-Ting Chen, *Stochastic motions of the two-dimensional
many-body delta-Bose gas, IV: Transformations of relative motions*
(`SDBG4_arXiv_v2.tex`), formalized under standard Lean axioms:

1. **Relative-motion and center-of-mass Brownian transformations**: `relMotionBM`,
   `centerOfMassBM`, and their coordinate representations as `directionalBrownianProj`.
2. **Quadratic covariation and Gaussian path-law determination**: `quadCovarSum`,
   `HasQuadCovariationEq` (polarization, uniqueness under probability measures, `IdentDistrib`
   invariance), `HasLawOfLinearTransformBM`, `aemeasurable_process_of_ae_continuous`,
   `identDistrib_of_isGaussianProcess`, and `identDistrib_piGluedWienerProcess`.
3. **Forward Brownian properties (Remark 2.4 (`2°`) & `[ℰ_N]`)**: `centerOfMassBM` independence
   from `relMotionBM`, `√N • centerOfMassBM` as `IsIndepBrownian`, `relMotionBM` coordinates as
   `IsIndepBrownian`, `HasLawOfLinearTransformBM (relMotionBM W) P`, and exact quadratic
   covariations $\langle W^{\mathbf{i}, \ell}, W^{\mathbf{j}, \ell}\rangle_t =
   \sigma(\mathbf{i})\cdot\sigma(\mathbf{j}) t/2$ and $0$ for $k \neq \ell$.
4. **Backward Brownian reconstruction (Proposition 2.2 Step 1 & Step 2)**: recovering the
   exact joint law of `(WRel, WSigma)` from `(relMotionBM W_can, centerOfMassBM W_can)`, proving
   a.s. pathwise difference-consistency `∀ᵐ ω ∂P, ∀ t, IsDiffConsistent (fun i ↦ WRel i t ω)`,
   and showing that $\mathsf{R}^{-1}$ reconstructs `IsIndepBrownian` particle Brownian motions.

## Main declarations

* `relMotionBM`, `centerOfMassBM`, `quadCovarSum`, `HasQuadCovariationEq`,
  `HasLawOfLinearTransformBM`.
* `aemeasurable_process_of_ae_continuous`, `identDistrib_of_isGaussianProcess`,
  `identDistrib_piGluedWienerProcess`, `hasQuadCovariationEq_directionalBrownianProj`,
  `HasQuadCovariationEq.eq_of_isProbabilityMeasure`.
* `isIndepBrownian_centerOfMassBM_scaled`, `indepFun_relMotionBM_centerOfMassBM`,
  `isIndepBrownian_relMotionBM`, `hasLawOfLinearTransformBM_relMotionBM`,
  `hasQuadCovariationEq_relMotionBM_same`, `hasQuadCovariationEq_relMotionBM_ne`.
* `identDistrib_relMotionBM_of_hasQuadCovariationEq`,
  `identDistrib_relMotionBM_prod_centerOfMassBM`,
* `ae_isDiffConsistent_of_hasQuadCovariationEq`, `isIndepBrownian_invVec_of_hasQuadCovariationEq`.

## Source correspondence

* `SDBG4_arXiv_v2.tex`: `\label{prop:RM}` (`2°`, `[\mathcal{E}_N]`,
  `\eqref{def:dc-invB}`, Step 1, Step 2 `\eqref{dcfamilies}`), `\label{rmk:com}` (`2°`,
  `\eqref{eq:com}`).

-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2401_17243

section PrivateHelpers

private lemma sum_fin_erase_two {N : ℕ} {V : Type*} [AddCommMonoid V] (a b : Fin N)
    (hab : a ≠ b) (f : Fin N → V) (hf : ∀ k, k ≠ a → k ≠ b → f k = 0) :
    ∑ k : Fin N, f k = f a + f b := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hb,
    Finset.sum_eq_zero fun k hk ↦
      hf k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1,
    add_zero]

private lemma tendstoInMeasure_sub_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ι : Type*} {l : Filter ι} {f₁ f₂ : ι → Ω → ℝ} {c₁ c₂ : ℝ}
    (h₁ : TendstoInMeasure P f₁ l (fun _ ↦ c₁))
    (h₂ : TendstoInMeasure P f₂ l (fun _ ↦ c₂)) :
    TendstoInMeasure P (fun k ω ↦ f₁ k ω - f₂ k ω) l (fun _ ↦ c₁ - c₂) := by
  rw [tendstoInMeasure_iff_norm] at h₁ h₂ ⊢
  intro ε hε
  have h1 := h₁ (ε / 2) (half_pos hε)
  have h2 := h₂ (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using h1.add h2) (fun _ ↦ zero_le) fun k ↦ ?_
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Real.norm_eq_abs, Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_contra! hnot
  have htri : |(f₁ k ω - f₂ k ω) - (c₁ - c₂)| ≤ |f₁ k ω - c₁| + |f₂ k ω - c₂| := by
    rw [show (f₁ k ω - f₂ k ω) - (c₁ - c₂) = (f₁ k ω - c₁) - (f₂ k ω - c₂) by ring]
    exact abs_sub _ _
  linarith [hnot.1, hnot.2]

private lemma tendstoInMeasure_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ι : Type*} {l : Filter ι} {f : ι → Ω → ℝ} {g : Ω → ℝ} (c : ℝ)
    (hf : TendstoInMeasure P f l g) :
    TendstoInMeasure P (fun k ω ↦ c * f k ω) l (fun ω ↦ c * g ω) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : ∀ k, {ω | ε ≤ ‖0 * f k ω - 0 * g ω‖} = (∅ : Set Ω) := fun k ↦ by
      ext ω; simp [hε.not_ge]
    simp_rw [h0, measure_empty]
    exact tendsto_const_nhds
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine (hf (ε / |c|) (div_pos hε hc_pos)).congr' (.of_forall fun k ↦ ?_)
    congr 2; ext ω
    simp only [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact div_le_iff₀' hc_pos

private lemma measurable_euclideanSpace_iff {α : Type*} [MeasurableSpace α] {d : ℕ}
    (f : α → EuclideanSpace ℝ (Fin d)) :
    Measurable f ↔ ∀ k : Fin d, Measurable (fun a ↦ f a k) :=
  ⟨fun h k ↦ (measurable_pi_apply k).comp
    ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable.comp h),
  fun h ↦ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp (measurable_pi_iff.mpr h)⟩

private lemma measurable_euclideanSpace_apply {d : ℕ} (k : Fin d) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) :=
  (measurable_euclideanSpace_iff id).mp measurable_id k

private lemma covariance_congr_ae_pair {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    cov[X, Y; P] = cov[X', Y'; P] := by
  have hiX : ∫ ω, X ω ∂P = ∫ ω, X' ω ∂P := integral_congr_ae hX
  have hiY : ∫ ω, Y ω ∂P = ∫ ω, Y' ω ∂P := integral_congr_ae hY
  simp only [covariance, hiX, hiY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω hx hy
  rw [hx, hy]

private lemma covariance_map_of_identDistrib {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ Y₁ : Ω₁ → ℝ} {X₂ Y₂ : Ω₂ → ℝ} (hX : IdentDistrib X₁ X₂ P₁ P₂)
    (hY : IdentDistrib Y₁ Y₂ P₁ P₂) (hXY : IdentDistrib (fun ω ↦ (X₁ ω, Y₁ ω))
      (fun ω ↦ (X₂ ω, Y₂ ω)) P₁ P₂) :
    cov[X₁, Y₁; P₁] = cov[X₂, Y₂; P₂] := by
  have hiX : ∫ ω, X₁ ω ∂P₁ = ∫ ω, X₂ ω ∂P₂ := hX.integral_eq
  have hiY : ∫ ω, Y₁ ω ∂P₁ = ∫ ω, Y₂ ω ∂P₂ := hY.integral_eq
  simp only [covariance, hiX, hiY]
  let f : ℝ × ℝ → ℝ := fun p ↦ (p.1 - ∫ ω, X₂ ω ∂P₂) * (p.2 - ∫ ω, Y₂ ω ∂P₂)
  have hf : Measurable f := (measurable_fst.sub_const _).mul (measurable_snd.sub_const _)
  exact (hXY.comp hf).integral_eq

end PrivateHelpers

section Definitions

/-- Normalized relative-motion Brownian motion
$W^{\mathbf{i}}_t = (W^{i'}_t - W^i_t)/\sqrt{2}$ for $\mathbf{i} = (i', i) \in \mathcal{E}_N$. -/
def relMotionBM {N d : ℕ} {Ω : Type*}
    (W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (i : PairIdx N) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt 2)⁻¹ • (W i.hi t ω - W i.lo t ω)

/-- Defining formula for `relMotionBM`. -/
theorem relMotionBM_def {N d : ℕ} {Ω : Type*}
    (W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    relMotionBM W = fun i t ω ↦ (Real.sqrt 2)⁻¹ • (W i.hi t ω - W i.lo t ω) := rfl

@[simp, grind =]
theorem relMotionBM_apply {N d : ℕ} {Ω : Type*}
    (W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (i : PairIdx N) (t : ℝ≥0) (ω : Ω) :
    relMotionBM W i t ω = (Real.sqrt 2)⁻¹ • (W i.hi t ω - W i.lo t ω) := rfl

/-- Center-of-mass Brownian process $W^\Sigma_t = N^{-1} \sum_{i=1}^N W^i_t$. -/
def centerOfMassBM {N d : ℕ} {Ω : Type*}
    (W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, W i t ω

/-- Defining formula for `centerOfMassBM`. -/
theorem centerOfMassBM_def {N d : ℕ} {Ω : Type*}
    (W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    centerOfMassBM W = fun t ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, W i t ω := rfl

@[simp, grind =]
theorem centerOfMassBM_apply {N d : ℕ} {Ω : Type*}
    (W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    centerOfMassBM W t ω = (N : ℝ)⁻¹ • ∑ i : Fin N, W i t ω := rfl

/-- Finite-grid cross-variation sum $\sum_r (X_{\tau_{r+1}} - X_{\tau_r})(Y_{\tau_{r+1}} -
Y_{\tau_r})$. -/
def quadCovarSum {Ω : Type*} {n : ℕ} (X Y : ℝ≥0 → Ω → ℝ)
    (τ : Fin (n + 1) → ℝ≥0) (ω : Ω) : ℝ :=
  ∑ r : Fin n, (X (τ r.succ) ω - X (τ r.castSucc) ω) * (Y (τ r.succ) ω - Y (τ r.castSucc) ω)

/-- Defining formula for `quadCovarSum`. -/
theorem quadCovarSum_def {Ω : Type*} {n : ℕ} (X Y : ℝ≥0 → Ω → ℝ) (τ : Fin (n + 1) → ℝ≥0) :
    quadCovarSum X Y τ = fun ω ↦ ∑ r : Fin n,
      (X (τ r.succ) ω - X (τ r.castSucc) ω) * (Y (τ r.succ) ω - Y (τ r.castSucc) ω) := rfl

@[simp, grind =]
theorem quadCovarSum_apply {Ω : Type*} {n : ℕ} (X Y : ℝ≥0 → Ω → ℝ)
    (τ : Fin (n + 1) → ℝ≥0) (ω : Ω) :
    quadCovarSum X Y τ ω = ∑ r : Fin n,
      (X (τ r.succ) ω - X (τ r.castSucc) ω) * (Y (τ r.succ) ω - Y (τ r.castSucc) ω) := rfl

/-- Symmetry of `quadCovarSum` in the two processes. -/
theorem quadCovarSum_comm {Ω : Type*} {n : ℕ} (X Y : ℝ≥0 → Ω → ℝ) (τ : Fin (n + 1) → ℝ≥0) :
    quadCovarSum X Y τ = quadCovarSum Y X τ := by
  ext ω; simp only [quadCovarSum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Polarization identity for `quadCovarSum` in terms of `TauCeti.Probability.quadraticSum`. -/
theorem quadCovarSum_eq_polarization {Ω : Type*} {n : ℕ} (X Y : ℝ≥0 → Ω → ℝ)
    (τ : Fin (n + 1) → ℝ≥0) (ω : Ω) :
    quadCovarSum X Y τ ω =
      (4 : ℝ)⁻¹ * (quadraticSum (X + Y) τ ω - quadraticSum (X - Y) τ ω) := by
  simp only [quadCovarSum_apply, quadraticSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Predicate asserting $\langle X, Y \rangle_t = c t$ in probability along every vanishing-mesh
sequence of partitions of `[0, T]`. -/
def HasQuadCovariationEq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X Y : ℝ≥0 → Ω → ℝ) (c : ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  ∀ (T : ℝ≥0) (M : ℕ → ℕ) (τ : ∀ k, Fin (M k + 1) → ℝ≥0),
    (∀ k, IsGridPartition T (τ k)) →
    Tendsto (fun k ↦ partitionMesh (τ k)) atTop (𝓝 0) →
    TendstoInMeasure P (fun k ↦ quadCovarSum X Y (τ k)) atTop (fun _ ↦ c * (T : ℝ))

/-- Definitional expansion of `HasQuadCovariationEq`. -/
theorem hasQuadCovariationEq_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X Y : ℝ≥0 → Ω → ℝ) (c : ℝ) (P : Measure Ω) :
    HasQuadCovariationEq X Y c P =
      ∀ (T : ℝ≥0) (M : ℕ → ℕ) (τ : ∀ k, Fin (M k + 1) → ℝ≥0),
        (∀ k, IsGridPartition T (τ k)) →
        Tendsto (fun k ↦ partitionMesh (τ k)) atTop (𝓝 0) →
        TendstoInMeasure P (fun k ↦ quadCovarSum X Y (τ k)) atTop (fun _ ↦ c * (T : ℝ)) := rfl

@[simp low, grind =]
theorem hasQuadCovariationEq_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X Y : ℝ≥0 → Ω → ℝ} {c : ℝ} {P : Measure Ω} :
    HasQuadCovariationEq X Y c P ↔
      ∀ (T : ℝ≥0) (M : ℕ → ℕ) (τ : ∀ k, Fin (M k + 1) → ℝ≥0),
        (∀ k, IsGridPartition T (τ k)) →
        Tendsto (fun k ↦ partitionMesh (τ k)) atTop (𝓝 0) →
        TendstoInMeasure P (fun k ↦ quadCovarSum X Y (τ k)) atTop (fun _ ↦ c * (T : ℝ)) := Iff.rfl

/-- Symmetry of `HasQuadCovariationEq`. -/
theorem HasQuadCovariationEq.comm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X Y : ℝ≥0 → Ω → ℝ} {c : ℝ} {P : Measure Ω} (h : HasQuadCovariationEq X Y c P) :
    HasQuadCovariationEq Y X c P := by
  intro T M τ hτ hm
  simpa only [quadCovarSum_comm] using h T M τ hτ hm

/-- Transfer of `HasQuadCovariationEq` along processes agreeing at each time almost surely. -/
theorem HasQuadCovariationEq.congr {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X X' Y Y' : ℝ≥0 → Ω → ℝ} {c : ℝ} {P : Measure Ω}
    (h : HasQuadCovariationEq X Y c P) (hX : ∀ t, X t =ᵐ[P] X' t) (hY : ∀ t, Y t =ᵐ[P] Y' t) :
    HasQuadCovariationEq X' Y' c P := by
  intro T M τ hτ hm
  refine (h T M τ hτ hm).congr (fun k ↦ ?_) .rfl
  have h1 : ∀ᵐ ω ∂P, ∀ r : Fin (M k),
      X (τ k r.succ) ω = X' (τ k r.succ) ω ∧ X (τ k r.castSucc) ω = X' (τ k r.castSucc) ω ∧
      Y (τ k r.succ) ω = Y' (τ k r.succ) ω ∧ Y (τ k r.castSucc) ω = Y' (τ k r.castSucc) ω :=
    ae_all_iff.mpr fun r ↦
      (hX _).and ((hX _).and ((hY _).and (hY _)))
  filter_upwards [h1] with ω hω
  simp only [quadCovarSum_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hω r; rw [h1, h2, h3, h4]

/-- Uniqueness of the quadratic-covariation slope `c` on a probability space. -/
theorem HasQuadCovariationEq.eq_of_isProbabilityMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ} {c₁ c₂ : ℝ}
    (h₁ : HasQuadCovariationEq X Y c₁ P) (h₂ : HasQuadCovariationEq X Y c₂ P) : c₁ = c₂ := by
  by_contra hne
  let ε : ℝ := |c₁ - c₂| / 2
  have hε : 0 < ε := half_pos (abs_sub_pos.mpr hne)
  have ht1 := ((tendstoInMeasure_iff_norm.mp (h₁ 1 (fun k ↦ 2 ^ k) (uniformNNRealGrid 1)
    (isGridPartition_uniformNNRealGrid 1) (tendsto_partitionMesh_uniformNNRealGrid 1))) ε hε)
  have ht2 := ((tendstoInMeasure_iff_norm.mp (h₂ 1 (fun k ↦ 2 ^ k) (uniformNNRealGrid 1)
    (isGridPartition_uniformNNRealGrid 1) (tendsto_partitionMesh_uniformNNRealGrid 1))) ε hε)
  have hqtr : (0 : ℝ≥0∞) < (1 / 4 : ℝ≥0∞) := by norm_num
  obtain ⟨N₁, hN₁⟩ := ENNReal.tendsto_atTop_zero.mp ht1 (1 / 4) hqtr
  obtain ⟨N₂, hN₂⟩ := ENNReal.tendsto_atTop_zero.mp ht2 (1 / 4) hqtr
  let N := max N₁ N₂
  let A : Set Ω := {ω | ε ≤ ‖quadCovarSum X Y (uniformNNRealGrid 1 N) ω - c₁ * (1 : ℝ≥0)‖}
  let B : Set Ω := {ω | ε ≤ ‖quadCovarSum X Y (uniformNNRealGrid 1 N) ω - c₂ * (1 : ℝ≥0)‖}
  have hA : P A ≤ 1 / 4 := hN₁ N (le_max_left _ _)
  have hB : P B ≤ 1 / 4 := hN₂ N (le_max_right _ _)
  have hAB : P (A ∪ B) < 1 := by
    calc P (A ∪ B) ≤ P A + P B := measure_union_le A B
      _ ≤ (1 / 4 : ℝ≥0∞) + 1 / 4 := add_le_add hA hB
      _ = ((1 / 4 + 1 / 4 : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
      _ < ((1 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr (by norm_num)
      _ = 1 := by simp
  have hne_univ : ¬ ∀ ω, ω ∈ A ∪ B := fun h ↦ by
    rw [Set.eq_univ_of_forall h, measure_univ] at hAB
    exact lt_irrefl 1 hAB
  push Not at hne_univ
  obtain ⟨ω, hω_not⟩ := hne_univ
  have hlt1 : |quadCovarSum X Y (uniformNNRealGrid 1 N) ω - c₁| < ε := by
    have hnA : ω ∉ A := fun h ↦ hω_not (Or.inl h)
    change ¬ ε ≤ ‖quadCovarSum X Y (uniformNNRealGrid 1 N) ω - c₁ * (1 : ℝ≥0)‖ at hnA
    simpa [Real.norm_eq_abs] using not_le.mp hnA
  have hlt2 : |quadCovarSum X Y (uniformNNRealGrid 1 N) ω - c₂| < ε := by
    have hnB : ω ∉ B := fun h ↦ hω_not (Or.inr h)
    change ¬ ε ≤ ‖quadCovarSum X Y (uniformNNRealGrid 1 N) ω - c₂ * (1 : ℝ≥0)‖ at hnB
    simpa [Real.norm_eq_abs] using not_le.mp hnB
  have htri : |c₁ - c₂| ≤ |quadCovarSum X Y (uniformNNRealGrid 1 N) ω - c₁| +
      |quadCovarSum X Y (uniformNNRealGrid 1 N) ω - c₂| := by
    rw [show c₁ - c₂ = -(quadCovarSum X Y (uniformNNRealGrid 1 N) ω - c₁) +
      (quadCovarSum X Y (uniformNNRealGrid 1 N) ω - c₂) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have h2ε : 2 * ε = |c₁ - c₂| := mul_div_cancel₀ _ two_ne_zero
  linarith

/-- `HasLawOfLinearTransformBM WRel P` states that `WRel : PairIdx N → ℝ≥0 → Ω → E` has the same
path-space law as a finite-dimensional linear transformation of standard Brownian motions. -/
def HasLawOfLinearTransformBM {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (P : Measure Ω := by volume_tac) : Prop :=
  ∃ (M : ℕ) (L : (Fin M → ℝ) →ₗ[ℝ] (PairIdx N → EuclideanSpace ℝ (Fin d))),
    IdentDistrib (fun ω i t ↦ WRel i t ω)
      (fun ω₀ i t ↦ L (fun m ↦ piGluedWienerProcess (Fin M) m t ω₀) i) P
      (piGluedWienerMeasure (Fin M))

/-- Definitional expansion of `HasLawOfLinearTransformBM`. -/
theorem hasLawOfLinearTransformBM_def {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) :
    HasLawOfLinearTransformBM WRel P =
      (∃ (M : ℕ) (L : (Fin M → ℝ) →ₗ[ℝ] (PairIdx N → EuclideanSpace ℝ (Fin d))),
        IdentDistrib (fun ω i t ↦ WRel i t ω)
          (fun ω₀ i t ↦ L (fun m ↦ piGluedWienerProcess (Fin M) m t ω₀) i) P
          (piGluedWienerMeasure (Fin M))) := rfl

@[simp low, grind =]
theorem hasLawOfLinearTransformBM_iff {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} :
    HasLawOfLinearTransformBM WRel P ↔
      ∃ (M : ℕ) (L : (Fin M → ℝ) →ₗ[ℝ] (PairIdx N → EuclideanSpace ℝ (Fin d))),
        IdentDistrib (fun ω i t ↦ WRel i t ω)
          (fun ω₀ i t ↦ L (fun m ↦ piGluedWienerProcess (Fin M) m t ω₀) i) P
          (piGluedWienerMeasure (Fin M)) := Iff.rfl

/-- Transfer of `HasLawOfLinearTransformBM` along indistinguishable processes. -/
theorem HasLawOfLinearTransformBM.congr {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {WRel WRel' : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (h : HasLawOfLinearTransformBM WRel P) (heq : ∀ i, WRel i ≡ᵐ[P] WRel' i) :
    HasLawOfLinearTransformBM WRel' P := by
  obtain ⟨M, L, hident⟩ := h
  refine ⟨M, L, (IdentDistrib.of_ae_eq hident.aemeasurable_fst ?_).symm.trans hident⟩
  filter_upwards [ae_all_iff.mpr heq] with ω hω
  ext i t k; exact (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) (hω i t))

end Definitions

section GaussianLaws

/-- Joint measurability of sample paths `(fun ω t ↦ X t ω)` for an a.s.-continuous process with
measurable fixed-time evaluations. -/
theorem aemeasurable_process_of_ae_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hmeas : ∀ t, AEMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    AEMeasurable (fun ω t ↦ X t ω) P := by
  let qVal : ℕ × ℕ → ℝ≥0 := fun q ↦ (q.1 : ℝ≥0) / ((q.2 : ℝ≥0) + 1)
  let Y : ℕ × ℕ → Ω → ℝ := fun q ↦ (hmeas (qVal q)).mk (X (qVal q))
  have hY_meas : ∀ q : ℕ × ℕ, StronglyMeasurable (Y q) :=
    fun q ↦ (hmeas _).measurable_mk.stronglyMeasurable
  let r : ℕ → ℝ≥0 → ℕ × ℕ := fun n t ↦ (⌈(t : ℝ) * (n + 1)⌉₊, n)
  have hr_tendsto : ∀ t : ℝ≥0, Tendsto (fun n ↦ qVal (r n t)) atTop (𝓝 t) := fun t ↦ by
    apply NNReal.tendsto_coe.mp
    convert (tendsto_nat_ceil_mul_div_atTop t.coe_nonneg).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)) using 1
    ext n; simp [qVal, r, Nat.cast_add, Nat.cast_one]
  let X' : Ω → ℝ≥0 → ℝ := fun ω t ↦ limUnder atTop (fun n ↦ Y (r n t) ω)
  have hX'_meas : Measurable X' := measurable_pi_iff.mpr fun t ↦
    (StronglyMeasurable.limUnder fun n ↦ hY_meas (r n t)).measurable
  refine hX'_meas.aemeasurable.congr ?_
  have hae_rat : ∀ᵐ ω ∂P, ∀ q : ℕ × ℕ, X (qVal q) ω = Y q ω :=
    ae_all_iff.mpr fun q ↦ (hmeas (qVal q)).ae_eq_mk
  filter_upwards [hc, hae_rat] with ω hωc hωq
  ext t
  have hlim : Tendsto (fun n ↦ Y (r n t) ω) atTop (𝓝 (X t ω)) := by
    have heq : (fun n ↦ Y (r n t) ω) = fun n ↦ X (qVal (r n t)) ω :=
      funext fun n ↦ (hωq (r n t)).symm
    rw [heq]
    exact (hωc.tendsto t).comp (hr_tendsto t)
  exact hlim.limUnder_eq

/-- Joint path-space `AEMeasurable` for any `IsBrownianReal`. -/
theorem aemeasurable_process_of_isBrownianReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    AEMeasurable (fun ω t ↦ B t ω) P :=
  aemeasurable_process_of_ae_continuous hB.toIsPreBrownianReal.aemeasurable hB.cont

/-- Two path-a.e.-measurable Gaussian processes over any index type `T` with identical mean and
covariance functions are identically distributed. -/
theorem identDistrib_of_isGaussianProcess {T Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : T → Ω₁ → ℝ} {Y : T → Ω₂ → ℝ}
    (hX_meas : AEMeasurable (fun ω t ↦ X t ω) P₁) (hY_meas : AEMeasurable (fun ω t ↦ Y t ω) P₂)
    (hX_gauss : IsGaussianProcess X P₁) (hY_gauss : IsGaussianProcess Y P₂)
    (hm : ∀ t, ∫ ω, X t ω ∂P₁ = ∫ ω, Y t ω ∂P₂)
    (hcov : ∀ s t, cov[X s, X t; P₁] = cov[Y s, Y t; P₂]) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P₁ P₂ := by
  have := hX_gauss.isProbabilityMeasure
  have := hY_gauss.isProbabilityMeasure
  have hXt : ∀ t, AEMeasurable (X t) P₁ := fun t ↦ (measurable_pi_apply t).comp_aemeasurable hX_meas
  have hYt : ∀ t, AEMeasurable (Y t) P₂ := fun t ↦ (measurable_pi_apply t).comp_aemeasurable hY_meas
  let X' : T → Ω₁ → ℝ := fun t ↦ (hXt t).mk (X t)
  let Y' : T → Ω₂ → ℝ := fun t ↦ (hYt t).mk (Y t)
  have hX'_meas : ∀ t, Measurable (X' t) := fun t ↦ (hXt t).measurable_mk
  have hY'_meas : ∀ t, Measurable (Y' t) := fun t ↦ (hYt t).measurable_mk
  have hX'_gauss : IsGaussianProcess X' P₁ := hX_gauss.congr fun t ↦ (hXt t).ae_eq_mk
  have hY'_gauss : IsGaussianProcess Y' P₂ := hY_gauss.congr fun t ↦ (hYt t).ae_eq_mk
  have hm' : ∀ t, ∫ ω, Y' t ω ∂P₂ = ∫ ω, X t ω ∂P₁ := fun t ↦
    (integral_congr_ae (hYt t).ae_eq_mk.symm).trans (hm t).symm
  have hcovX' : ∀ s t, cov[X' s, X' t; P₁] = cov[X s, X t; P₁] := fun s t ↦
    covariance_congr_ae_pair (hXt s).ae_eq_mk.symm (hXt t).ae_eq_mk.symm
  have hcovY' : ∀ s t, cov[Y' s, Y' t; P₂] = cov[X s, X t; P₁] := fun s t ↦
    (covariance_congr_ae_pair (hYt s).ae_eq_mk.symm (hYt t).ae_eq_mk.symm).trans (hcov s t).symm
  obtain ⟨hK₁, hP₁⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hX'_meas hX'_gauss
    (fun t ↦ integral_congr_ae (hXt t).ae_eq_mk.symm) hcovX'
  obtain ⟨hK₂, hP₂⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hY'_meas hY'_gauss hm' hcovY'
  refine ⟨hX_meas, hY_meas, ?_⟩
  rw [map_eq_of_forall_ae_eq hX_meas (measurable_pi_iff.mpr hX'_meas).aemeasurable
      (fun t ↦ (hXt t).ae_eq_mk),
    map_eq_of_forall_ae_eq hY_meas (measurable_pi_iff.mpr hY'_meas).aemeasurable
      (fun t ↦ (hYt t).ae_eq_mk), hP₁, hP₂]

/-- Uniqueness of law for any finite family of independent real Brownian motions against
`piGluedWienerProcess`. -/
theorem identDistrib_piGluedWienerProcess {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) :
    IdentDistrib (fun ω i t ↦ W i t ω) (fun ω₀ i t ↦ piGluedWienerProcess ι i t ω₀) P
      (piGluedWienerMeasure ι) := by
  classical
  have hW₀ := isIndepBrownian_piGluedWienerProcess ι
  have hmW : ∀ i : ι, AEMeasurable (fun ω t ↦ W i t ω) P :=
    fun i ↦ aemeasurable_process_of_isBrownianReal (hW.coord_isBrownianReal i)
  let mkW : Ω → (ι × ℝ≥0 → ℝ) := fun ω p ↦ (hmW p.1).mk _ ω p.2
  have hmkW_meas : Measurable mkW := measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply p.2).comp (hmW p.1).measurable_mk
  have hm₁ : AEMeasurable (fun ω (p : ι × ℝ≥0) ↦ W p.1 p.2 ω) P := by
    refine hmkW_meas.aemeasurable.congr ?_
    have hae : ∀ᵐ ω ∂P, ∀ i : ι, (fun t ↦ W i t ω) = (hmW i).mk _ ω :=
      ae_all_iff.mpr fun i ↦ (hmW i).ae_eq_mk
    exact hae.mono fun ω hω ↦ funext fun p ↦ congrFun (hω p.1).symm p.2
  have hmW₀ : ∀ i : ι, AEMeasurable (fun ω₀ t ↦ piGluedWienerProcess ι i t ω₀)
      (piGluedWienerMeasure ι) :=
    fun i ↦ aemeasurable_process_of_isBrownianReal (hW₀.coord_isBrownianReal i)
  let mkW₀ : (ι → ℕ → C(unitInterval, ℝ)) → (ι × ℝ≥0 → ℝ) :=
    fun ω₀ p ↦ (hmW₀ p.1).mk _ ω₀ p.2
  have hmkW₀_meas : Measurable mkW₀ := measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply p.2).comp (hmW₀ p.1).measurable_mk
  have hm₂ : AEMeasurable
      (fun ω₀ (p : ι × ℝ≥0) ↦ piGluedWienerProcess ι p.1 p.2 ω₀) (piGluedWienerMeasure ι) := by
    refine hmkW₀_meas.aemeasurable.congr ?_
    have hae : ∀ᵐ ω₀ ∂(piGluedWienerMeasure ι),
        ∀ i : ι, (fun t ↦ piGluedWienerProcess ι i t ω₀) = (hmW₀ i).mk _ ω₀ :=
      ae_all_iff.mpr fun i ↦ (hmW₀ i).ae_eq_mk
    exact hae.mono fun ω₀ hω₀ ↦ funext fun p ↦ congrFun (hω₀ p.1).symm p.2
  have hident := identDistrib_of_isGaussianProcess hm₁ hm₂
    hW.toIsIndepPreBrownian.isGaussianProcess_uncurry
    hW₀.toIsIndepPreBrownian.isGaussianProcess_uncurry
    (fun p ↦ by rw [(hW.toIsIndepPreBrownian.coord p.1).integral_eval,
      (hW₀.toIsIndepPreBrownian.coord p.1).integral_eval])
    (fun p q ↦ by
      by_cases hpq : p.1 = q.1
      · rw [hpq, (hW.toIsIndepPreBrownian.coord q.1).covariance_eval,
          (hW₀.toIsIndepPreBrownian.coord q.1).covariance_eval]
      · rw [hW.toIsIndepPreBrownian.covariance_eval_of_ne hpq,
          hW₀.toIsIndepPreBrownian.covariance_eval_of_ne hpq])
  let F : (ι × ℝ≥0 → ℝ) → (ι → ℝ≥0 → ℝ) := fun f i t ↦ f (i, t)
  have hF : Measurable F := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦
    measurable_pi_apply (i, t)
  exact hident.comp hF

/-- Transfer of `HasLawOfLinearTransformBM` from any finite-dimensional `IsIndepBrownian` on
an arbitrary probability space. -/
theorem hasLawOfLinearTransformBM_of_isIndepBrownian {N d M : ℕ} {Ω Ω₀ : Type*}
    {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀} {P : Measure Ω} {P₀ : Measure Ω₀}
    {B : Fin M → ℝ≥0 → Ω₀ → ℝ} (hB : IsIndepBrownian B P₀)
    (L : (Fin M → ℝ) →ₗ[ℝ] (PairIdx N → EuclideanSpace ℝ (Fin d)))
    {WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hident : IdentDistrib (fun ω i t ↦ WRel i t ω)
      (fun ω₀ i t ↦ L (fun m ↦ B m t ω₀) i) P P₀) :
    HasLawOfLinearTransformBM WRel P := by
  let F : (Fin M → ℝ≥0 → ℝ) → (PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
    fun f i t ↦ L (fun m ↦ f m t) i
  have hF_meas : Measurable F := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦
      (measurable_euclideanSpace_iff _).mpr fun k ↦ ?_
    let c : Fin M → ℝ := fun m ↦ L (Pi.single m 1) i k
    have heq : (fun f : Fin M → ℝ≥0 → ℝ ↦ L (fun m ↦ f m t) i k) =
        fun f ↦ ∑ m : Fin M, f m t * c m := by
      ext f
      have hdecomp : (fun m : Fin M ↦ f m t) = ∑ m : Fin M, f m t • Pi.single m (1 : ℝ) := by
        ext m'; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul, c]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun m _ ↦
      ((measurable_pi_apply t).comp (measurable_pi_apply m)).mul_const _
  refine ⟨M, L, hident.trans ((identDistrib_piGluedWienerProcess hB).comp hF_meas)⟩

private lemma tendstoInMeasure_quadraticSum_directional {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (w : EuclideanSpace ℝ ι)
    (T : ℝ≥0) {M : ℕ → ℕ} (τ : ∀ k, Fin (M k + 1) → ℝ≥0)
    (hτ : ∀ k, IsGridPartition T (τ k)) (hm : Tendsto (fun k ↦ partitionMesh (τ k)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ↦ quadraticSum (directionalBrownianProj w W) (τ k)) atTop
      (fun _ ↦ ‖w‖ ^ 2 * (T : ℝ)) := by
  rcases eq_or_ne w 0 with rfl | hw
  · have hzero : ∀ k,
        quadraticSum (directionalBrownianProj (0 : EuclideanSpace ℝ ι) W) (τ k) = 0 :=
      fun k ↦ by ext ω; simp [quadraticSum_def, directionalBrownianProj_apply]
    rw [norm_zero, zero_pow two_ne_zero, zero_mul]
    simp_rw [hzero]
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have heq : {ω | ε ≤ ‖(0 : Ω → ℝ) ω - 0‖} = (∅ : Set Ω) := by
      ext ω; simp [hε.not_ge]
    simp_rw [heq, measure_empty]
    exact tendsto_const_nhds
  · have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    let u : EuclideanSpace ℝ ι := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw]
    have hB := hW.isPreBrownianReal_directionalBrownianProj hu
    have hlim := hB.tendstoInMeasure_quadraticSum (fun k ↦ (hτ k).monotone) (fun k ↦ (hτ k).zero_eq)
      (fun k ↦ (hτ k).last_eq) (fun k i ↦ coe_sub_coe_le_partitionMesh (hτ k).monotone i)
      (NNReal.tendsto_coe.mpr hm)
    simp only [NNReal.coe_zero, sub_zero] at hlim
    have hscale : ∀ k ω, quadraticSum (directionalBrownianProj w W) (τ k) ω =
        ‖w‖ ^ 2 * quadraticSum (directionalBrownianProj u W) (τ k) ω := fun k ω ↦ by
      simp only [quadraticSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hdir (t : ℝ≥0) : directionalBrownianProj w W t ω =
          ‖w‖ * directionalBrownianProj u W t ω := by
        simp only [directionalBrownianProj_apply, u, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc w i * W i t ω = (‖w‖ * ‖w‖⁻¹) * (w i * W i t ω) := by
              rw [mul_inv_cancel₀ hnw, one_mul]
          _ = ‖w‖ * (‖w‖⁻¹ * w i * W i t ω) := by ring
      rw [hdir, hdir, ← mul_sub, mul_pow]
    exact (tendstoInMeasure_const_mul (‖w‖ ^ 2) hlim).congr
      (fun k ↦ .of_forall fun ω ↦ (hscale k ω).symm) .rfl

/-- Quadratic covariation of two directional projections of an `IsIndepPreBrownian` family. -/
theorem hasQuadCovariationEq_directionalBrownianProj {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepPreBrownian W P) (u v : EuclideanSpace ℝ ι) :
    HasQuadCovariationEq (directionalBrownianProj u W) (directionalBrownianProj v W) ⟪u, v⟫ P := by
  intro T M τ hτ hm
  have hadd_dir : directionalBrownianProj u W + directionalBrownianProj v W =
      directionalBrownianProj (u + v) W := by
    ext t ω; simp [directionalBrownianProj_apply, add_mul, Finset.sum_add_distrib]
  have hsub_dir : directionalBrownianProj u W - directionalBrownianProj v W =
      directionalBrownianProj (u - v) W := by
    ext t ω; simp [directionalBrownianProj_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 := tendstoInMeasure_quadraticSum_directional hW (u + v) T τ hτ hm
  have h2 := tendstoInMeasure_quadraticSum_directional hW (u - v) T τ hτ hm
  rw [← hadd_dir] at h1
  rw [← hsub_dir] at h2
  have hsub := tendstoInMeasure_const_mul (4 : ℝ)⁻¹ (tendstoInMeasure_sub_const h1 h2)
  have hconst : (4 : ℝ)⁻¹ * (‖u + v‖ ^ 2 * (T : ℝ) - ‖u - v‖ ^ 2 * (T : ℝ)) = ⟪u, v⟫ * (T : ℝ) := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  exact hsub.congr (fun k ↦ .of_forall fun ω ↦ (quadCovarSum_eq_polarization _ _ (τ k) ω).symm)
    (.of_forall fun _ ↦ hconst)

end GaussianLaws

section ForwardTransform

private def relCoordVec {N d : ℕ} (i : PairIdx N) (k : Fin d) :
    EuclideanSpace ℝ (Fin N × Fin d) :=
  WithLp.toLp 2 fun p ↦ if p.2 = k then (Real.sqrt 2)⁻¹ * pairVec i p.1 else 0

private def centerCoordVec (N : ℕ) {d : ℕ} (k : Fin d) :
    EuclideanSpace ℝ (Fin N × Fin d) :=
  WithLp.toLp 2 fun p ↦ if p.2 = k then (N : ℝ)⁻¹ else 0

private def scaledCenterCoordVec (N : ℕ) {d : ℕ} (k : Fin d) :
    EuclideanSpace ℝ (Fin N × Fin d) :=
  Real.sqrt N • centerCoordVec N k

private lemma relMotionBM_eq_directionalBrownianProj {N d : ℕ} {Ω : Type*}
    (W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (i : PairIdx N) (k : Fin d) (t : ℝ≥0)
    (ω : Ω) :
    relMotionBM W i t ω k =
      directionalBrownianProj (relCoordVec i k) (fun p t' ω' ↦ W p.1 t' ω' p.2) t ω := by
  classical
  simp only [relMotionBM_apply, directionalBrownianProj_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, relCoordVec, Fintype.sum_prod_type]
  have hrow : ∀ r : Fin N,
      (∑ l : Fin d, (WithLp.toLp 2 (fun p : Fin N × Fin d ↦
        if p.2 = k then (Real.sqrt 2)⁻¹ * pairVec i p.1 else 0)) (r, l) * W r t ω l) =
      (Real.sqrt 2)⁻¹ * (pairVec i r * W r t ω k) := fun r ↦ by
    rw [Finset.sum_eq_single k
      (fun l _ hlk ↦ by simp only [hlk, ite_false, zero_mul])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [↓reduceIte, mul_assoc]
  simp_rw [hrow, ← Finset.mul_sum]
  congr 1
  rw [sum_fin_erase_two i.hi i.lo i.lo_lt_hi.ne' _ (fun r hr1 hr2 ↦ by
    rw [pairVec_of_ne i hr1 hr2, zero_mul]), pairVec_hi, pairVec_lo, one_mul, neg_one_mul,
    sub_eq_add_neg]

private lemma centerOfMassBM_eq_directionalBrownianProj {N d : ℕ} {Ω : Type*}
    (W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (k : Fin d) (t : ℝ≥0) (ω : Ω) :
    centerOfMassBM W t ω k =
      directionalBrownianProj (centerCoordVec N k) (fun p t' ω' ↦ W p.1 t' ω' p.2) t ω := by
  classical
  simp only [centerOfMassBM_apply, directionalBrownianProj_apply, PiLp.smul_apply, smul_eq_mul,
    centerCoordVec, Fintype.sum_prod_type]
  have hrow : ∀ r : Fin N,
      (∑ l : Fin d, (WithLp.toLp 2 (fun p : Fin N × Fin d ↦
        if p.2 = k then (N : ℝ)⁻¹ else 0)) (r, l) * W r t ω l) =
      (N : ℝ)⁻¹ * (W r t ω k) := fun r ↦ by
    rw [Finset.sum_eq_single k
      (fun l _ hlk ↦ by simp only [hlk, ite_false, zero_mul])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [↓reduceIte]
  simp_rw [hrow, ← Finset.mul_sum, WithLp.ofLp_sum, Finset.sum_apply]

private lemma inner_relCoordVec {N d : ℕ} (i j : PairIdx N) (k l : Fin d) :
    ⟪relCoordVec i k, relCoordVec j l⟫ =
      if k = l then dotProduct (pairVec i) (pairVec j) / 2 else 0 := by
  classical
  simp only [PiLp.inner_apply, Real.inner_apply, relCoordVec, Fintype.sum_prod_type]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    have hrow : ∀ r : Fin N,
        (∑ m : Fin d, (if m = k then (Real.sqrt 2)⁻¹ * pairVec i r else 0) *
          (if m = k then (Real.sqrt 2)⁻¹ * pairVec j r else 0)) =
        pairVec i r * pairVec j r / 2 := fun r ↦ by
      rw [Finset.sum_eq_single k
        (fun m _ hm ↦ by simp only [hm, ite_false, zero_mul])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp only [↓reduceIte]
      have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
      calc ((Real.sqrt 2)⁻¹ * pairVec i r) * ((Real.sqrt 2)⁻¹ * pairVec j r)
          = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (pairVec i r * pairVec j r) := by ring
        _ = 2⁻¹ * (pairVec i r * pairVec j r) := by rw [hsq]
        _ = pairVec i r * pairVec j r / 2 := by ring
    simp_rw [hrow, ← Finset.sum_div, dotProduct]
  · simp only [hkl, ite_false]
    exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun m _ ↦ by
      split_ifs with h1 h2
      · exfalso; exact hkl (h1.symm.trans h2)
      all_goals simp

private lemma norm_relCoordVec {N d : ℕ} (i : PairIdx N) (k : Fin d) :
    ‖relCoordVec i k‖ = 1 := by
  have hsq : ‖relCoordVec i k‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_relCoordVec]
    simp [dotProduct_pairVec_self]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp hsq

private lemma inner_relCoordVec_centerCoordVec {N d : ℕ} (i : PairIdx N) (k l : Fin d) :
    ⟪relCoordVec i k, centerCoordVec N l⟫ = 0 := by
  classical
  simp only [PiLp.inner_apply, Real.inner_apply, relCoordVec, centerCoordVec, Fintype.sum_prod_type]
  by_cases hkl : k = l
  · subst hkl
    have hrow : ∀ r : Fin N,
        (∑ m : Fin d, (if m = k then (Real.sqrt 2)⁻¹ * pairVec i r else 0) *
          (if m = k then (N : ℝ)⁻¹ else 0)) =
        ((Real.sqrt 2)⁻¹ * (N : ℝ)⁻¹) * pairVec i r := fun r ↦ by
      rw [Finset.sum_eq_single k
        (fun m _ hm ↦ by simp only [hm, ite_false, zero_mul])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp only [↓reduceIte]; ring
    simp_rw [hrow, ← Finset.mul_sum, sum_pairVec, mul_zero]
  · exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun m _ ↦ by
      split_ifs with h1 h2
      · exfalso; exact hkl (h1.symm.trans h2)
      all_goals simp

private lemma inner_scaledCenterCoordVec {N d : ℕ} (hN : 1 ≤ N) (k l : Fin d) :
    ⟪scaledCenterCoordVec N k, scaledCenterCoordVec N l⟫ = if k = l then 1 else 0 := by
  classical
  simp only [PiLp.inner_apply, Real.inner_apply, scaledCenterCoordVec, centerCoordVec,
    PiLp.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    have hrow : ∀ r : Fin N,
        (∑ m : Fin d, (Real.sqrt N * (if m = k then (N : ℝ)⁻¹ else 0)) *
          (Real.sqrt N * (if m = k then (N : ℝ)⁻¹ else 0))) =
        (Real.sqrt N * (N : ℝ)⁻¹) * (Real.sqrt N * (N : ℝ)⁻¹) := fun r ↦ by
      rw [Finset.sum_eq_single k
        (fun m _ hm ↦ by simp only [hm, ite_false, mul_zero])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp only [↓reduceIte]
    rw [Finset.sum_congr rfl fun r _ ↦ hrow r, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc (N : ℝ) * ((Real.sqrt N * (N : ℝ)⁻¹) * (Real.sqrt N * (N : ℝ)⁻¹))
        = (Real.sqrt N * Real.sqrt N) * ((N : ℝ) * (N : ℝ)⁻¹ * (N : ℝ)⁻¹) := by ring
      _ = (N : ℝ) * ((N : ℝ) * (N : ℝ)⁻¹ * (N : ℝ)⁻¹) := by rw [Real.mul_self_sqrt hNp.le]
      _ = 1 := by field_simp [hNp.ne']
  · simp only [hkl, ite_false]
    exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun m _ ↦ by
      split_ifs with h1 h2
      · exfalso; exact hkl (h1.symm.trans h2)
      all_goals simp

private lemma norm_scaledCenterCoordVec {N d : ℕ} (hN : 1 ≤ N) (k : Fin d) :
    ‖scaledCenterCoordVec N k‖ = 1 := by
  have hsq : ‖scaledCenterCoordVec N k‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_scaledCenterCoordVec hN]
    simp
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp hsq

private lemma isGaussianProcess_relMotionBM_sum_centerOfMassBM {N d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsIndepPreBrownian (fun (p : Fin N × Fin d) t ω ↦ W p.1 t ω p.2) P) :
    IsGaussianProcess (Sum.elim
      (fun (p : (PairIdx N × Fin d) × ℝ≥0) ω ↦ relMotionBM W p.1.1 p.2 ω p.1.2)
      (fun (q : Fin d × ℝ≥0) ω ↦ centerOfMassBM W q.2 ω q.1)) P := by
  classical
  refine hW.isGaussianProcess_uncurry.of_isGaussianProcess ?_
  rintro (⟨⟨i, k⟩, t⟩ | ⟨k, t⟩)
  · refine ⟨Finset.univ.product {t},
      { toFun := fun x ↦ ∑ p : Fin N × Fin d, relCoordVec i k p *
          x ⟨(p, t), Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_singleton_self _⟩⟩
        map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }, fun ω ↦ ?_⟩
    simp only [Sum.elim_inl, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Finset.restrict]
    rw [relMotionBM_eq_directionalBrownianProj, directionalBrownianProj_apply]
  · refine ⟨Finset.univ.product {t},
      { toFun := fun x ↦ ∑ p : Fin N × Fin d, centerCoordVec N k p *
          x ⟨(p, t), Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_singleton_self _⟩⟩
        map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }, fun ω ↦ ?_⟩
    simp only [Sum.elim_inr, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Finset.restrict]
    rw [centerOfMassBM_eq_directionalBrownianProj, directionalBrownianProj_apply]

/-- When `1 ≤ N` and `W` consists of independent $d$-dimensional standard Brownian motions,
$\sqrt{N} W^\Sigma_t$ is a $d$-dimensional standard Brownian motion. -/
theorem isIndepBrownian_centerOfMassBM_scaled {N d : ℕ} (hN : 1 ≤ N) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsIndepBrownian (fun (p : Fin N × Fin d) t ω ↦ W p.1 t ω p.2) P) :
    IsIndepBrownian (fun (k : Fin d) t ω ↦ Real.sqrt N * centerOfMassBM W t ω k) P := by
  classical
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  have heq : (fun (k : Fin d) t ω ↦ Real.sqrt N * centerOfMassBM W t ω k) =
      fun k ↦ directionalBrownianProj (scaledCenterCoordVec N k)
        (fun p t ω ↦ W p.1 t ω p.2) := by
    ext k t ω
    rw [centerOfMassBM_eq_directionalBrownianProj, directionalBrownianProj_apply,
      directionalBrownianProj_apply, scaledCenterCoordVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
  rw [heq]
  have hcoord : ∀ k : Fin d, IsBrownianReal
      (directionalBrownianProj (scaledCenterCoordVec N k) (fun p t ω ↦ W p.1 t ω p.2)) P :=
    fun k ↦ hW.isBrownianReal_directionalBrownianProj (norm_scaledCenterCoordVec hN k)
  refine isIndepBrownian_iff.mpr ⟨isIndepPreBrownian_iff.mpr
    ⟨this, fun k ↦ (hcoord k).toIsPreBrownianReal, ?_⟩, fun k ↦ (hcoord k).cont⟩
  have hjoint : IsGaussianProcess (fun (p : (_ : Fin d) × ℝ≥0) ω ↦
      directionalBrownianProj (scaledCenterCoordVec N p.1)
        (fun q t ω' ↦ W q.1 t ω' q.2) p.2 ω) P :=
    hW.toIsIndepPreBrownian.isGaussianProcess_uncurry.of_isGaussianProcess fun p ↦
      ⟨Finset.univ.product {p.2},
        { toFun := fun x ↦ ∑ q : Fin N × Fin d,
            scaledCenterCoordVec N p.1 q * x ⟨(q, p.2), by simp⟩
          map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring },
        fun _ ↦ by simp [directionalBrownianProj_apply, Finset.restrict]⟩
  refine hjoint.iIndepFun_of_covariance_eq_zero (fun k t ↦ (hcoord k).aemeasurable t)
    fun k l hkl s t ↦ ?_
  rw [hW.toIsIndepPreBrownian.covariance_directionalBrownianProj, inner_scaledCenterCoordVec hN]
  simp [hkl]

/-- The relative-motion Brownian processes `{W^{\mathbf{i}}}_{\mathbf{i} \in \mathcal{E}_N}` are
independent of the center-of-mass Brownian motion `W^\Sigma`. -/
theorem indepFun_relMotionBM_centerOfMassBM {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsIndepBrownian (fun (p : Fin N × Fin d) t ω ↦ W p.1 t ω p.2) P) :
    IndepFun (fun ω i t ↦ relMotionBM W i t ω) (fun ω t ↦ centerOfMassBM W t ω) P := by
  classical
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  have hjoint := isGaussianProcess_relMotionBM_sum_centerOfMassBM hW.toIsIndepPreBrownian
  have hmX : ∀ p : (PairIdx N × Fin d) × ℝ≥0,
      AEMeasurable (fun ω ↦ relMotionBM W p.1.1 p.2 ω p.1.2) P := fun p ↦ by
    rw [show (fun ω ↦ relMotionBM W p.1.1 p.2 ω p.1.2) =
      directionalBrownianProj (relCoordVec p.1.1 p.1.2)
        (fun q t ω ↦ W q.1 t ω q.2) p.2 from
      funext fun ω ↦ relMotionBM_eq_directionalBrownianProj W p.1.1 p.1.2 p.2 ω]
    exact (hW.toIsIndepPreBrownian.isPreBrownianReal_directionalBrownianProj
      (norm_relCoordVec p.1.1 p.1.2)).aemeasurable p.2
  have hmY : ∀ q : Fin d × ℝ≥0,
      AEMeasurable (fun ω ↦ centerOfMassBM W q.2 ω q.1) P := fun q ↦ by
    have hW_ae : ∀ r : Fin N, AEMeasurable (fun ω ↦ W r q.2 ω q.1) P :=
      fun r ↦ (hW.toIsIndepPreBrownian.coord (r, q.1)).aemeasurable q.2
    have hsum : AEMeasurable (fun ω ↦ ∑ r : Fin N, W r q.2 ω q.1) P := by
      rw [show (fun ω ↦ ∑ r : Fin N, W r q.2 ω q.1) = ∑ r : Fin N, (fun ω ↦ W r q.2 ω q.1) by
        ext ω; simp]
      exact Finset.aemeasurable_sum Finset.univ fun r _ ↦ hW_ae r
    simpa only [centerOfMassBM_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      smul_eq_mul] using hsum.const_mul (N : ℝ)⁻¹
  have hind_scalar := hjoint.indepFun_of_covariance_eq_zero hmX hmY fun p q ↦ by
    have hp : (fun ω ↦ relMotionBM W p.1.1 p.2 ω p.1.2) =
        directionalBrownianProj (relCoordVec p.1.1 p.1.2)
          (fun r t ω ↦ W r.1 t ω r.2) p.2 :=
      funext fun ω ↦ relMotionBM_eq_directionalBrownianProj W p.1.1 p.1.2 p.2 ω
    have hq : (fun ω ↦ centerOfMassBM W q.2 ω q.1) =
        directionalBrownianProj (centerCoordVec N q.1)
          (fun r t ω ↦ W r.1 t ω r.2) q.2 :=
      funext fun ω ↦ centerOfMassBM_eq_directionalBrownianProj W q.1 q.2 ω
    rw [hp, hq, hW.toIsIndepPreBrownian.covariance_directionalBrownianProj,
      inner_relCoordVec_centerCoordVec, zero_mul]
  let φ₁ : (((PairIdx N × Fin d) × ℝ≥0) → ℝ) → (PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
    fun f i t ↦ WithLp.toLp 2 (fun k ↦ f ((i, k), t))
  let φ₂ : ((Fin d × ℝ≥0) → ℝ) → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
    fun g t ↦ WithLp.toLp 2 (fun k ↦ g (k, t))
  have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦
    (measurable_euclideanSpace_iff _).mpr fun k ↦ measurable_pi_apply ((i, k), t)
  have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun t ↦
    (measurable_euclideanSpace_iff _).mpr fun k ↦ measurable_pi_apply (k, t)
  exact hind_scalar.comp hφ₁ hφ₂

/-- For each pair `i : PairIdx N`, `relMotionBM W i` is a $d$-dimensional standard Brownian
motion. -/
theorem isIndepBrownian_relMotionBM {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsIndepBrownian (fun (p : Fin N × Fin d) t ω ↦ W p.1 t ω p.2) P) (i : PairIdx N) :
    IsIndepBrownian (fun (k : Fin d) t ω ↦ relMotionBM W i t ω k) P := by
  classical
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  have heq : (fun (k : Fin d) t ω ↦ relMotionBM W i t ω k) =
      fun k ↦ directionalBrownianProj (relCoordVec i k) (fun p t ω ↦ W p.1 t ω p.2) :=
    funext fun k ↦ funext fun t ↦ funext fun ω ↦
      relMotionBM_eq_directionalBrownianProj W i k t ω
  rw [heq]
  have hcoord : ∀ k : Fin d, IsBrownianReal
      (directionalBrownianProj (relCoordVec i k) (fun p t ω ↦ W p.1 t ω p.2)) P :=
    fun k ↦ hW.isBrownianReal_directionalBrownianProj (norm_relCoordVec i k)
  refine isIndepBrownian_iff.mpr ⟨isIndepPreBrownian_iff.mpr
    ⟨this, fun k ↦ (hcoord k).toIsPreBrownianReal, ?_⟩, fun k ↦ (hcoord k).cont⟩
  have hjoint : IsGaussianProcess (fun (p : (_ : Fin d) × ℝ≥0) ω ↦
      directionalBrownianProj (relCoordVec i p.1) (fun q t ω' ↦ W q.1 t ω' q.2) p.2 ω) P :=
    hW.toIsIndepPreBrownian.isGaussianProcess_uncurry.of_isGaussianProcess fun p ↦
      ⟨Finset.univ.product {p.2},
        { toFun := fun x ↦ ∑ q : Fin N × Fin d, relCoordVec i p.1 q * x ⟨(q, p.2), by simp⟩
          map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring },
        fun _ ↦ by simp [directionalBrownianProj_apply, Finset.restrict]⟩
  refine hjoint.iIndepFun_of_covariance_eq_zero (fun k t ↦ (hcoord k).aemeasurable t)
    fun k l hkl s t ↦ ?_
  rw [hW.toIsIndepPreBrownian.covariance_directionalBrownianProj, inner_relCoordVec]
  simp [hkl]

/-- `relMotionBM W` has the law of a linear transformation of standard Brownian motions. -/
theorem hasLawOfLinearTransformBM_relMotionBM {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsIndepBrownian (fun (p : Fin N × Fin d) t ω ↦ W p.1 t ω p.2) P) :
    HasLawOfLinearTransformBM (relMotionBM W) P := by
  let e : Fin N × Fin d ≃ Fin (N * d) := finProdFinEquiv
  let L : (Fin (N * d) → ℝ) →ₗ[ℝ] (PairIdx N → EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun x i ↦
        (Real.sqrt 2)⁻¹ • (WithLp.toLp 2 (fun k ↦ x (e (i.hi, k))) -
          WithLp.toLp 2 (fun k ↦ x (e (i.lo, k))))
      map_add' := fun _ _ ↦ by ext i k; simp; ring
      map_smul' := fun _ _ ↦ by ext i k; simp; ring }
  have hW_can := isIndepBrownian_piGluedWienerProcess (Fin (N * d))
  have hident_base : IdentDistrib (fun ω (p : Fin N × Fin d) t ↦ W p.1 t ω p.2)
      (fun ω₀ (p : Fin N × Fin d) t ↦ piGluedWienerProcess (Fin (N * d)) (e p) t ω₀)
      P (piGluedWienerMeasure (Fin (N * d))) := by
    have hW_e : IsIndepBrownian (fun (p : Fin N × Fin d) t ω₀ ↦
        piGluedWienerProcess (Fin (N * d)) (e p) t ω₀) (piGluedWienerMeasure (Fin (N * d))) := by
      refine isIndepBrownian_iff.mpr ⟨isIndepPreBrownian_iff.mpr
        ⟨inferInstance, fun p ↦ (hW_can.toIsIndepPreBrownian.coord (e p)), ?_⟩,
        fun p ↦ hW_can.ae_continuous (e p)⟩
      exact hW_can.toIsIndepPreBrownian.iIndepFun.precomp e.injective
    exact (identDistrib_piGluedWienerProcess hW).trans (identDistrib_piGluedWienerProcess hW_e).symm
  let Φ : ((Fin N × Fin d) → ℝ≥0 → ℝ) → (PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
    fun f i t ↦ L (fun m ↦ f (e.symm m) t) i
  have hΦ_meas : Measurable Φ := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦
      (measurable_euclideanSpace_iff _).mpr fun k ↦ ?_
    have heq : (fun f : (Fin N × Fin d) → ℝ≥0 → ℝ ↦ Φ f i t k) = fun f ↦
        (Real.sqrt 2)⁻¹ * (f (i.hi, k) t - f (i.lo, k) t) := by
      ext f
      simp only [Φ, L, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul, Equiv.symm_apply_apply]
    rw [heq]
    have hm : ∀ p : Fin N × Fin d, Measurable (fun f : (Fin N × Fin d) → ℝ≥0 → ℝ ↦ f p t) :=
      fun p ↦ (measurable_pi_apply t).comp (measurable_pi_apply p)
    exact ((hm (i.hi, k)).sub (hm (i.lo, k))).const_mul _
  refine ⟨N * d, L, ?_⟩
  have hL_eq : (fun ω₀ i t ↦ L (fun m ↦ piGluedWienerProcess (Fin (N * d)) m t ω₀) i) =
      Φ ∘ fun ω₀ (p : Fin N × Fin d) t ↦ piGluedWienerProcess (Fin (N * d)) (e p) t ω₀ := by
    ext ω₀ i t; simp [Φ]
  have hW_eq : (fun ω i t ↦ relMotionBM W i t ω) =
      Φ ∘ fun ω (p : Fin N × Fin d) t ↦ W p.1 t ω p.2 := by
    ext ω i t k; simp [Φ, L, relMotionBM_apply]
  rw [hW_eq, hL_eq]
  exact hident_base.comp hΦ_meas

/-- Quadratic covariation of matching components of `relMotionBM W` equals
$\sigma(\mathbf{i}) \cdot \sigma(\mathbf{j}) / 2$. -/
theorem hasQuadCovariationEq_relMotionBM_same {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsIndepPreBrownian (fun (p : Fin N × Fin d) t ω ↦ W p.1 t ω p.2) P)
    (i j : PairIdx N) (k : Fin d) :
    HasQuadCovariationEq (fun t ω ↦ relMotionBM W i t ω k) (fun t ω ↦ relMotionBM W j t ω k)
      (dotProduct (pairVec i) (pairVec j) / 2) P := by
  have h1 : (fun t ω ↦ relMotionBM W i t ω k) =
      directionalBrownianProj (relCoordVec i k) (fun p t ω ↦ W p.1 t ω p.2) :=
    funext fun t ↦ funext fun ω ↦ relMotionBM_eq_directionalBrownianProj W i k t ω
  have h2 : (fun t ω ↦ relMotionBM W j t ω k) =
      directionalBrownianProj (relCoordVec j k) (fun p t ω ↦ W p.1 t ω p.2) :=
    funext fun t ↦ funext fun ω ↦ relMotionBM_eq_directionalBrownianProj W j k t ω
  rw [h1, h2]
  simpa only [inner_relCoordVec, ↓reduceIte] using
    hasQuadCovariationEq_directionalBrownianProj hW (relCoordVec i k) (relCoordVec j k)

/-- Quadratic covariation of distinct spatial components of `relMotionBM W` vanishes identically. -/
theorem hasQuadCovariationEq_relMotionBM_ne {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsIndepPreBrownian (fun (p : Fin N × Fin d) t ω ↦ W p.1 t ω p.2) P)
    (i j : PairIdx N) {k l : Fin d} (hkl : k ≠ l) :
    HasQuadCovariationEq (fun t ω ↦ relMotionBM W i t ω k) (fun t ω ↦ relMotionBM W j t ω l)
      0 P := by
  have h1 : (fun t ω ↦ relMotionBM W i t ω k) =
      directionalBrownianProj (relCoordVec i k) (fun p t ω ↦ W p.1 t ω p.2) :=
    funext fun t ↦ funext fun ω ↦ relMotionBM_eq_directionalBrownianProj W i k t ω
  have h2 : (fun t ω ↦ relMotionBM W j t ω l) =
      directionalBrownianProj (relCoordVec j l) (fun p t ω ↦ W p.1 t ω p.2) :=
    funext fun t ↦ funext fun ω ↦ relMotionBM_eq_directionalBrownianProj W j l t ω
  rw [h1, h2]
  simpa only [inner_relCoordVec, hkl, ite_false] using
    hasQuadCovariationEq_directionalBrownianProj hW (relCoordVec i k) (relCoordVec j l)

end ForwardTransform

section BackwardTransform

private lemma hasQuadCovariationEq_of_identDistrib {N d : ℕ} {Ω Ω₀ : Type*}
    {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀} {P : Measure Ω} {P₀ : Measure Ω₀}
    {X : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {Y : PairIdx N → ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hident : IdentDistrib (fun ω i t ↦ X i t ω) (fun ω₀ i t ↦ Y i t ω₀) P P₀)
    {i j : PairIdx N} {k l : Fin d} {c : ℝ}
    (hcov : HasQuadCovariationEq (fun t ω₀ ↦ Y i t ω₀ k) (fun t ω₀ ↦ Y j t ω₀ l) c P₀) :
    HasQuadCovariationEq (fun t ω ↦ X i t ω k) (fun t ω ↦ X j t ω l) c P := by
  intro T N_n τ hτ hm
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have ht := (tendstoInMeasure_iff_norm.mp (hcov T N_n τ hτ hm)) ε hε
  refine ht.congr' (.of_forall fun n ↦ ?_)
  let g : (PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) → ℝ := fun f ↦
    ∑ r : Fin (N_n n),
      (f i (τ n r.succ) k - f i (τ n r.castSucc) k) *
      (f j (τ n r.succ) l - f j (τ n r.castSucc) l)
  have hg_meas : Measurable g := Finset.measurable_sum Finset.univ fun r _ ↦
    (((measurable_euclideanSpace_apply k).comp
        ((measurable_pi_apply (τ n r.succ)).comp (measurable_pi_apply i))).sub
      ((measurable_euclideanSpace_apply k).comp
        ((measurable_pi_apply (τ n r.castSucc)).comp (measurable_pi_apply i)))).mul
    (((measurable_euclideanSpace_apply l).comp
        ((measurable_pi_apply (τ n r.succ)).comp (measurable_pi_apply j))).sub
      ((measurable_euclideanSpace_apply l).comp
        ((measurable_pi_apply (τ n r.castSucc)).comp (measurable_pi_apply j))))
  have hg_eq₁ : (fun ω ↦ quadCovarSum (fun t ω ↦ X i t ω k) (fun t ω ↦ X j t ω l) (τ n) ω) =
      g ∘ fun ω i' t' ↦ X i' t' ω := rfl
  have hg_eq₂ : (fun ω₀ ↦ quadCovarSum (fun t ω₀ ↦ Y i t ω₀ k) (fun t ω₀ ↦ Y j t ω₀ l) (τ n) ω₀) =
      g ∘ fun ω₀ i' t' ↦ Y i' t' ω₀ := rfl
  have hS : MeasurableSet {x : ℝ | ε ≤ ‖x - c * (T : ℝ)‖} :=
    measurableSet_le measurable_const
      (continuous_norm.measurable.comp (measurable_id.sub_const _))
  have hid := (hident.comp hg_meas).measure_mem_eq hS
  change P₀ {ω₀ | ε ≤ ‖(g ∘ fun ω₀ i' t' ↦ Y i' t' ω₀) ω₀ - c * (T : ℝ)‖} =
    P {ω | ε ≤ ‖(g ∘ fun ω i' t' ↦ X i' t' ω) ω - c * (T : ℝ)‖}
  simpa only [← hg_eq₁, ← hg_eq₂, Set.preimage_ofPred_eq] using hid.symm

/-- Canonical particle Brownian motions on `(Fin N × Fin d) → ℕ → C(unitInterval, ℝ)`. -/
def canonicalParticleBM (N d : ℕ) (i : Fin N) (t : ℝ≥0)
    (ω₀ : (Fin N × Fin d) → ℕ → C(unitInterval, ℝ)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ piGluedWienerProcess (Fin N × Fin d) (i, k) t ω₀

/-- Defining formula for `canonicalParticleBM`. -/
theorem canonicalParticleBM_def (N d : ℕ) :
    canonicalParticleBM N d = fun i t ω₀ ↦
      WithLp.toLp 2 fun k ↦ piGluedWienerProcess (Fin N × Fin d) (i, k) t ω₀ := rfl

@[simp, grind =]
theorem canonicalParticleBM_apply (N d : ℕ) (i : Fin N) (t : ℝ≥0)
    (ω₀ : (Fin N × Fin d) → ℕ → C(unitInterval, ℝ)) (k : Fin d) :
    canonicalParticleBM N d i t ω₀ k = piGluedWienerProcess (Fin N × Fin d) (i, k) t ω₀ := rfl

/-- **Step 1 law identification for relative-motion Brownian motions**: any process `WRel` that
has the law of a linear transformation of Brownian motion, componentwise Brownian marginals,
and exact quadratic covariations $\sigma(\mathbf{i})\cdot\sigma(\mathbf{j})t/2$ has the same
path-space law as `relMotionBM (canonicalParticleBM N d)` under
`piGluedWienerMeasure (Fin N × Fin d)`. -/
theorem identDistrib_relMotionBM_of_hasQuadCovariationEq {N d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hLin : HasLawOfLinearTransformBM WRel P)
    (hSame : ∀ i j k, HasQuadCovariationEq (fun t ω ↦ WRel i t ω k)
      (fun t ω ↦ WRel j t ω k) (dotProduct (pairVec i) (pairVec j) / 2) P)
    (hNe : ∀ i j k l, k ≠ l → HasQuadCovariationEq (fun t ω ↦ WRel i t ω k)
      (fun t ω ↦ WRel j t ω l) 0 P) :
    IdentDistrib (fun ω i t ↦ WRel i t ω)
      (fun ω₀ i t ↦ relMotionBM (canonicalParticleBM N d) i t ω₀) P
      (piGluedWienerMeasure (Fin N × Fin d)) := by
  classical
  obtain ⟨M, L, hidentL⟩ := hLin
  let B₀ := piGluedWienerProcess (Fin M)
  let Q₀ := piGluedWienerMeasure (Fin M)
  have hB₀ := isIndepBrownian_piGluedWienerProcess (Fin M)
  let u : PairIdx N → Fin d → EuclideanSpace ℝ (Fin M) :=
    fun i k ↦ WithLp.toLp 2 fun m ↦ L (Pi.single m 1) i k
  have hYL : ∀ i k t ω₀, L (fun m ↦ B₀ m t ω₀) i k = directionalBrownianProj (u i k) B₀ t ω₀ :=
    fun i k t ω₀ ↦ by
      have hdecomp : (fun m : Fin M ↦ B₀ m t ω₀) =
          ∑ m : Fin M, B₀ m t ω₀ • Pi.single m (1 : ℝ) := by
        ext m'; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum, Finset.sum_apply, directionalBrownianProj_apply, WithLp.ofLp_sum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [u, mul_comm]
  have hinner : ∀ i j k l, ⟪u i k, u j l⟫ =
      if k = l then dotProduct (pairVec i) (pairVec j) / 2 else 0 := fun i j k l ↦ by
    have hcov_Y : HasQuadCovariationEq (fun t ω₀ ↦ L (fun m ↦ B₀ m t ω₀) i k)
        (fun t ω₀ ↦ L (fun m ↦ B₀ m t ω₀) j l) ⟪u i k, u j l⟫ Q₀ := by
      simpa only [hYL] using
        hasQuadCovariationEq_directionalBrownianProj hB₀.toIsIndepPreBrownian (u i k) (u j l)
    have hcov_X := hasQuadCovariationEq_of_identDistrib hidentL hcov_Y
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte]; exact hcov_X.eq_of_isProbabilityMeasure (hSame i j k)
    · simp only [hkl, ite_false]; exact hcov_X.eq_of_isProbabilityMeasure (hNe i j k l hkl)
  have hWcan := isIndepBrownian_piGluedWienerProcess (Fin N × Fin d)
  have hYcan : IsIndepBrownian
      (fun (p : Fin N × Fin d) t ω₀ ↦ canonicalParticleBM N d p.1 t ω₀ p.2)
      (piGluedWienerMeasure (Fin N × Fin d)) := by
    simpa only [canonicalParticleBM_apply] using hWcan
  let X_un : ((PairIdx N × Fin d) × ℝ≥0) → Ω → ℝ := fun p ω ↦ WRel p.1.1 p.2 ω p.1.2
  let Y_un : ((PairIdx N × Fin d) × ℝ≥0) →
      ((Fin N × Fin d) → ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun p ω₀ ↦ relMotionBM (canonicalParticleBM N d) p.1.1 p.2 ω₀ p.1.2
  let Z_un : ((PairIdx N × Fin d) × ℝ≥0) →
      ((Fin M) → ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun p ω₀ ↦ directionalBrownianProj (u p.1.1 p.1.2) B₀ p.2 ω₀
  have hZ_gauss : IsGaussianProcess Z_un Q₀ :=
    hB₀.toIsIndepPreBrownian.isGaussianProcess_uncurry.of_isGaussianProcess fun p ↦
      ⟨Finset.univ.product {p.2},
        { toFun := fun x ↦ ∑ m : Fin M, u p.1.1 p.1.2 m *
            x ⟨(m, p.2), Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_singleton_self _⟩⟩
          map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring },
        fun _ ↦ by
          simp only [Z_un, directionalBrownianProj_apply, ContinuousLinearMap.coe_mk',
            LinearMap.coe_mk, AddHom.coe_mk, Finset.restrict, B₀, piGluedWienerProcess_apply]⟩
  have hX_gauss : IsGaussianProcess X_un P := by
    refine ⟨fun J ↦ ?_⟩
    let φ : (PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) → (J → ℝ) :=
      fun f p ↦ f p.1.1.1 p.1.2 p.1.1.2
    have hφ : Measurable φ := measurable_pi_iff.mpr fun p ↦
      (measurable_euclideanSpace_apply p.1.1.2).comp
        ((measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1.1))
    have hidJ := hidentL.comp hφ
    have hZ_law := hZ_gauss.hasGaussianLaw J
    have heq_f : (fun ω₀ ↦ J.restrict (Z_un · ω₀)) =
        φ ∘ fun ω₀ i t ↦ L (fun m ↦ B₀ m t ω₀) i := by
      ext ω₀ p; exact (hYL p.1.1.1 p.1.1.2 p.1.2 ω₀).symm
    have heq_X : (fun ω ↦ J.restrict (X_un · ω)) = φ ∘ fun ω i t ↦ WRel i t ω := rfl
    rw [heq_f] at hZ_law
    rw [heq_X]
    exact ⟨hidJ.aemeasurable_fst, by rw [hidJ.map_eq]; exact hZ_law.isGaussian_map⟩
  have hY_gauss : IsGaussianProcess Y_un (piGluedWienerMeasure (Fin N × Fin d)) :=
    hYcan.toIsIndepPreBrownian.isGaussianProcess_uncurry.of_isGaussianProcess fun p ↦
      ⟨Finset.univ.product {p.2},
        { toFun := fun x ↦ ∑ q : Fin N × Fin d, relCoordVec p.1.1 p.1.2 q *
            x ⟨(q, p.2), Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_singleton_self _⟩⟩
          map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring },
        fun ω₀ ↦ by
          simp only [Y_un, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
            Finset.restrict]
          exact relMotionBM_eq_directionalBrownianProj _ _ _ _ _⟩
  let ψ : (PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) → (((PairIdx N × Fin d) × ℝ≥0) → ℝ) :=
    fun f p ↦ f p.1.1 p.2 p.1.2
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun p ↦
    (measurable_euclideanSpace_apply p.1.2).comp
      ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1.1))
  have heq_XZ : (fun ω₀ p ↦ Z_un p ω₀) = ψ ∘ fun ω₀ i t ↦ L (fun m ↦ B₀ m t ω₀) i := by
    ext ω₀ p; exact (hYL p.1.1 p.1.2 p.2 ω₀).symm
  have hident_un_XZ : IdentDistrib (fun ω p ↦ X_un p ω) (fun ω₀ p ↦ Z_un p ω₀) P Q₀ := by
    rw [heq_XZ]; exact hidentL.comp hψ
  have hmY_un : AEMeasurable (fun ω₀ p ↦ Y_un p ω₀) (piGluedWienerMeasure (Fin N × Fin d)) := by
    refine (measurable_pi_iff.mpr fun p ↦ ?_).aemeasurable
    simp only [Y_un, relMotionBM_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      canonicalParticleBM_apply, piGluedWienerProcess_apply]
    exact ((measurable_gluedWienerProcess p.2).comp (measurable_pi_apply _)).sub
      ((measurable_gluedWienerProcess p.2).comp (measurable_pi_apply _)) |>.const_mul _
  have hcov_XY : ∀ s t, cov[X_un s, X_un t; P] =
      cov[Y_un s, Y_un t; piGluedWienerMeasure (Fin N × Fin d)] := fun s t ↦ by
    let ψ₂ : (PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) → ℝ × ℝ :=
      fun f ↦ (f s.1.1 s.2 s.1.2, f t.1.1 t.2 t.1.2)
    have hψ₂ : Measurable ψ₂ :=
      ((measurable_euclideanSpace_apply s.1.2).comp
          ((measurable_pi_apply s.2).comp (measurable_pi_apply s.1.1))).prodMk
        ((measurable_euclideanSpace_apply t.1.2).comp
          ((measurable_pi_apply t.2).comp (measurable_pi_apply t.1.1)))
    have hs_xz : IdentDistrib (X_un s) (Z_un s) P Q₀ :=
      hident_un_XZ.comp (measurable_pi_apply s)
    have ht_xz : IdentDistrib (X_un t) (Z_un t) P Q₀ :=
      hident_un_XZ.comp (measurable_pi_apply t)
    have hst_eq : (fun ω₀ ↦ (Z_un s ω₀, Z_un t ω₀)) =
        ψ₂ ∘ fun ω₀ i t' ↦ L (fun m ↦ B₀ m t' ω₀) i := by
      ext ω₀ <;> simp [ψ₂, Z_un, hYL]
    have hst_xz : IdentDistrib (fun ω ↦ (X_un s ω, X_un t ω))
        (fun ω₀ ↦ (Z_un s ω₀, Z_un t ω₀)) P Q₀ := by
      rw [hst_eq]; exact hidentL.comp hψ₂
    have hcov_eq := covariance_map_of_identDistrib hs_xz ht_xz hst_xz
    rw [hcov_eq, show cov[Z_un s, Z_un t; Q₀] = ⟪u s.1.1 s.1.2, u t.1.1 t.1.2⟫ * min s.2 t.2 from
      hB₀.toIsIndepPreBrownian.covariance_directionalBrownianProj _ _ _ _]
    have hY_s : Y_un s = directionalBrownianProj (relCoordVec s.1.1 s.1.2)
        (fun q t' ω₀ ↦ canonicalParticleBM N d q.1 t' ω₀ q.2) s.2 :=
      funext fun ω₀ ↦ relMotionBM_eq_directionalBrownianProj _ _ _ _ _
    have hY_t : Y_un t = directionalBrownianProj (relCoordVec t.1.1 t.1.2)
        (fun q t' ω₀ ↦ canonicalParticleBM N d q.1 t' ω₀ q.2) t.2 :=
      funext fun ω₀ ↦ relMotionBM_eq_directionalBrownianProj _ _ _ _ _
    rw [hY_s, hY_t, hYcan.toIsIndepPreBrownian.covariance_directionalBrownianProj,
      inner_relCoordVec, hinner, NNReal.coe_min]
  have hmean_XY : ∀ p, ∫ ω, X_un p ω ∂P =
      ∫ ω₀, Y_un p ω₀ ∂(piGluedWienerMeasure (Fin N × Fin d)) := fun p ↦ by
    have hp_xz : IdentDistrib (X_un p) (Z_un p) P Q₀ := hident_un_XZ.comp (measurable_pi_apply p)
    rw [hp_xz.integral_eq]
    have hZ0 : ∫ ω₀, Z_un p ω₀ ∂Q₀ = 0 := by
      simp only [Z_un, directionalBrownianProj_apply]
      rw [integral_finsetSum _ fun m _ ↦
        ((hB₀.toIsIndepPreBrownian.coord m).integrable_eval p.2).const_mul _]
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [integral_const_mul, (hB₀.toIsIndepPreBrownian.coord m).integral_eval, mul_zero]
    have hY0 : ∫ ω₀, Y_un p ω₀ ∂(piGluedWienerMeasure (Fin N × Fin d)) = 0 := by
      simp only [Y_un, relMotionBM_eq_directionalBrownianProj, directionalBrownianProj_apply]
      rw [integral_finsetSum _ fun q _ ↦
        ((hYcan.toIsIndepPreBrownian.coord q).integrable_eval p.2).const_mul _]
      exact Finset.sum_eq_zero fun q _ ↦ by
        rw [integral_const_mul, (hYcan.toIsIndepPreBrownian.coord q).integral_eval, mul_zero]
    rw [hZ0, hY0]
  have hident_un := identDistrib_of_isGaussianProcess hident_un_XZ.aemeasurable_fst hmY_un
    hX_gauss hY_gauss hmean_XY hcov_XY
  let χ : (((PairIdx N × Fin d) × ℝ≥0) → ℝ) → (PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
    fun g i t ↦ WithLp.toLp 2 (fun k ↦ g ((i, k), t))
  have hχ : Measurable χ := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦
    (measurable_euclideanSpace_iff _).mpr fun k ↦ measurable_pi_apply ((i, k), t)
  exact hident_un.comp hχ

/-- Joint `IdentDistrib` of `(WRel, WSigma)` with `(relMotionBM (canonicalParticleBM N d),
centerOfMassBM (canonicalParticleBM N d))`. -/
theorem identDistrib_relMotionBM_prod_centerOfMassBM {N d : ℕ} (hN : 2 ≤ N) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {WSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hLin : HasLawOfLinearTransformBM WRel P)
    (hSame : ∀ i j k, HasQuadCovariationEq (fun t ω ↦ WRel i t ω k)
      (fun t ω ↦ WRel j t ω k) (dotProduct (pairVec i) (pairVec j) / 2) P)
    (hNe : ∀ i j k l, k ≠ l → HasQuadCovariationEq (fun t ω ↦ WRel i t ω k)
      (fun t ω ↦ WRel j t ω l) 0 P)
    (hSig : IsIndepBrownian (fun k t ω ↦ Real.sqrt N * WSigma t ω k) P)
    (hIndep : IndepFun (fun ω i t ↦ WRel i t ω) (fun ω t ↦ WSigma t ω) P) :
    IdentDistrib (fun ω ↦ (fun i t ↦ WRel i t ω, fun t ↦ WSigma t ω))
      (fun ω₀ ↦ (fun i t ↦ relMotionBM (canonicalParticleBM N d) i t ω₀,
        fun t ↦ centerOfMassBM (canonicalParticleBM N d) t ω₀))
      P (piGluedWienerMeasure (Fin N × Fin d)) := by
  have hW_can := isIndepBrownian_piGluedWienerProcess (Fin N × Fin d)
  have hYcan : IsIndepBrownian
      (fun (p : Fin N × Fin d) t ω₀ ↦ canonicalParticleBM N d p.1 t ω₀ p.2)
      (piGluedWienerMeasure (Fin N × Fin d)) := by
    simpa only [canonicalParticleBM_apply] using hW_can
  have hident_rel := identDistrib_relMotionBM_of_hasQuadCovariationEq hLin hSame hNe
  have hSig_can := isIndepBrownian_centerOfMassBM_scaled (by omega : 1 ≤ N) hYcan
  have hident_sig_scaled : IdentDistrib (fun ω k t ↦ Real.sqrt N * WSigma t ω k)
      (fun ω₀ k t ↦ Real.sqrt N * centerOfMassBM (canonicalParticleBM N d) t ω₀ k)
      P (piGluedWienerMeasure (Fin N × Fin d)) :=
    (identDistrib_piGluedWienerProcess hSig).trans
      (identDistrib_piGluedWienerProcess hSig_can).symm
  let ψ : (Fin d → ℝ≥0 → ℝ) → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
    fun f t ↦ WithLp.toLp 2 fun k ↦ (Real.sqrt N)⁻¹ * f k t
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun t ↦
    (measurable_euclideanSpace_iff _).mpr fun k ↦
      ((measurable_pi_apply t).comp (measurable_pi_apply (X := fun _ ↦ ℝ≥0 → ℝ) k)).const_mul _
  have hsr : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hsig_eq₁ : (fun ω t ↦ WSigma t ω) = ψ ∘ fun ω k t ↦ Real.sqrt N * WSigma t ω k := by
    ext ω t k; simp [ψ, ← mul_assoc, inv_mul_cancel₀ hsr]
  have hsig_eq₂ : (fun ω₀ t ↦ centerOfMassBM (canonicalParticleBM N d) t ω₀) =
      ψ ∘ fun ω₀ k t ↦ Real.sqrt N * centerOfMassBM (canonicalParticleBM N d) t ω₀ k := by
    ext ω₀ t k; simp [ψ, ← mul_assoc, inv_mul_cancel₀ hsr]
  have hident_sig : IdentDistrib (fun ω t ↦ WSigma t ω)
      (fun ω₀ t ↦ centerOfMassBM (canonicalParticleBM N d) t ω₀)
      P (piGluedWienerMeasure (Fin N × Fin d)) := by
    rw [hsig_eq₁, hsig_eq₂]; exact hident_sig_scaled.comp hψ
  have hind_can := indepFun_relMotionBM_centerOfMassBM hYcan
  refine ⟨hident_rel.aemeasurable_fst.prodMk hident_sig.aemeasurable_fst,
    hident_rel.aemeasurable_snd.prodMk hident_sig.aemeasurable_snd, ?_⟩
  rw [hIndep.map_prod_eq_prod_map_map hident_rel.aemeasurable_fst hident_sig.aemeasurable_fst,
    hind_can.map_prod_eq_prod_map_map hident_rel.aemeasurable_snd hident_sig.aemeasurable_snd,
    hident_rel.map_eq, hident_sig.map_eq]

/-- **Step 2 (noise pathwise difference-consistency)**: if `WRel` satisfies condition `(ii)` of
$[\mathcal{E}_N]$, then `P`-almost surely, `t ↦ WRel · t ω` is difference-consistent at every
`t : ℝ≥0` simultaneously. -/
theorem ae_isDiffConsistent_of_hasQuadCovariationEq {N d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hBM : ∀ i : PairIdx N, IsIndepBrownian (fun k t ω ↦ WRel i t ω k) P)
    (hLin : HasLawOfLinearTransformBM WRel P)
    (hSame : ∀ i j k, HasQuadCovariationEq (fun t ω ↦ WRel i t ω k)
      (fun t ω ↦ WRel j t ω k) (dotProduct (pairVec i) (pairVec j) / 2) P)
    (hNe : ∀ i j k l, k ≠ l → HasQuadCovariationEq (fun t ω ↦ WRel i t ω k)
      (fun t ω ↦ WRel j t ω l) 0 P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IsDiffConsistent (fun i ↦ WRel i t ω) := by
  have hident := identDistrib_relMotionBM_of_hasQuadCovariationEq hLin hSame hNe
  let qVal : ℕ × ℕ → ℝ≥0 := fun q ↦ (q.1 : ℝ≥0) / ((q.2 : ℝ≥0) + 1)
  let D : Set (PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
    ⋂ q : ℕ × ℕ, {w | IsDiffConsistent (fun i ↦ w i (qVal q))}
  have hD_meas : MeasurableSet D := by
    refine MeasurableSet.iInter fun q ↦ ?_
    rw [show {w : PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d) |
        IsDiffConsistent (fun i ↦ w i (qVal q))} =
        ⋂ (i : PairIdx N) (j : PairIdx N) (h : i.lo = j.hi),
          {w | w i (qVal q) + w j (qVal q) = w (i.oplus j h) (qVal q)} by
      ext w; simp [isDiffConsistent_iff]]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun h ↦ ?_
    have heq : {w : PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d) |
        w i (qVal q) + w j (qVal q) = w (i.oplus j h) (qVal q)} =
        (fun w ↦ (w i (qVal q) + w j (qVal q)) - w (i.oplus j h) (qVal q)) ⁻¹' {0} := by
      ext w; simp [sub_eq_zero]
    rw [heq]
    have hm : Measurable (fun w : PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦
        (w i (qVal q) + w j (qVal q)) - w (i.oplus j h) (qVal q)) := by
      let ev : PairIdx N → (PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) →
          EuclideanSpace ℝ (Fin d) := fun p w ↦ w p (qVal q)
      have hev : ∀ p, Measurable (ev p) := fun p ↦
        (measurable_pi_apply (qVal q)).comp
          (measurable_pi_apply (X := fun _ ↦ ℝ≥0 → EuclideanSpace ℝ (Fin d)) p)
      exact ((hev i).add (hev j)).sub (hev (i.oplus j h))
    exact hm (measurableSet_singleton 0)
  have hcan : ∀ᵐ ω₀ ∂(piGluedWienerMeasure (Fin N × Fin d)),
      (fun i t ↦ relMotionBM (canonicalParticleBM N d) i t ω₀) ∈ D := by
    refine Eventually.of_forall fun ω₀ ↦ Set.mem_iInter.mpr fun q ↦ ?_
    exact isDiffConsistent_relDiff (fun r ↦ canonicalParticleBM N d r (qVal q) ω₀)
  have hae_rat := hident.symm.ae_mem_snd hD_meas hcan
  have hae_cont : ∀ᵐ ω ∂P, ∀ i : PairIdx N, Continuous (fun t ↦ WRel i t ω) := by
    have hae_k : ∀ i : PairIdx N, ∀ᵐ ω ∂P, Continuous (fun t ↦ WRel i t ω) := fun i ↦ by
      filter_upwards [ae_all_iff.mpr fun k ↦ (hBM i).ae_continuous k] with ω hω
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp
        (continuous_pi hω)
    exact ae_all_iff.mpr hae_k
  let r : ℕ → ℝ≥0 → ℕ × ℕ := fun n t ↦ (⌈(t : ℝ) * (n + 1)⌉₊, n)
  have hr_tendsto : ∀ t : ℝ≥0, Tendsto (fun n ↦ qVal (r n t)) atTop (𝓝 t) := fun t ↦ by
    apply NNReal.tendsto_coe.mp
    convert (tendsto_nat_ceil_mul_div_atTop t.coe_nonneg).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)) using 1
    ext n; simp [qVal, r, Nat.cast_add, Nat.cast_one]
  filter_upwards [hae_rat, hae_cont] with ω hω_rat hω_cont t i j hij
  have hq : ∀ q : ℕ × ℕ,
      WRel i (qVal q) ω + WRel j (qVal q) ω = WRel (i.oplus j hij) (qVal q) ω :=
    fun q ↦ Set.mem_iInter.mp hω_rat q i j hij
  have hlim1 : Tendsto (fun n ↦ WRel i (qVal (r n t)) ω + WRel j (qVal (r n t)) ω) atTop
      (𝓝 (WRel i t ω + WRel j t ω)) :=
    ((hω_cont i).tendsto t |>.comp (hr_tendsto t)).add
      ((hω_cont j).tendsto t |>.comp (hr_tendsto t))
  have hlim2 : Tendsto (fun n ↦ WRel (i.oplus j hij) (qVal (r n t)) ω) atTop
      (𝓝 (WRel (i.oplus j hij) t ω)) :=
    (hω_cont (i.oplus j hij)).tendsto t |>.comp (hr_tendsto t)
  simp_rw [hq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Step 1 particle Brownian reconstruction**: given `(WRel, WSigma)` satisfying
$[\mathcal{E}_N]$, the $\mathsf{R}^{-1}$-reconstructed processes
`invVec (fun k ↦ WRel (PairIdx.adj k) t ω) (WSigma t ω)` form an independent family of
$d$-dimensional standard Brownian motions under `P`. -/
theorem isIndepBrownian_invVec_of_hasQuadCovariationEq {N d : ℕ} (hN : 2 ≤ N) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {WRel : PairIdx N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {WSigma : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hBM : ∀ i : PairIdx N, IsIndepBrownian (fun k t ω ↦ WRel i t ω k) P)
    (hLin : HasLawOfLinearTransformBM WRel P)
    (hSame : ∀ i j k, HasQuadCovariationEq (fun t ω ↦ WRel i t ω k)
      (fun t ω ↦ WRel j t ω k) (dotProduct (pairVec i) (pairVec j) / 2) P)
    (hNe : ∀ i j k l, k ≠ l → HasQuadCovariationEq (fun t ω ↦ WRel i t ω k)
      (fun t ω ↦ WRel j t ω l) 0 P)
    (hSig : IsIndepBrownian (fun k t ω ↦ Real.sqrt N * WSigma t ω k) P)
    (hIndep : IndepFun (fun ω i t ↦ WRel i t ω) (fun ω t ↦ WSigma t ω) P) :
    IsIndepBrownian (fun (p : Fin N × Fin d) t ω ↦
      invVec (fun k : Fin (N - 1) ↦ WRel (PairIdx.adj k) t ω) (WSigma t ω) p.1 p.2) P := by
  have hident := identDistrib_relMotionBM_prod_centerOfMassBM hN hLin hSame hNe hSig hIndep
  let Ψ : (PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) × (ℝ≥0 → EuclideanSpace ℝ (Fin d)) →
      ((Fin N × Fin d) → ℝ≥0 → ℝ) :=
    fun q p t ↦ invVec (fun k : Fin (N - 1) ↦ q.1 (PairIdx.adj k) t) (q.2 t) p.1 p.2
  have hΨ_meas : Measurable Ψ := by
    refine measurable_pi_iff.mpr fun p ↦ measurable_pi_iff.mpr fun t ↦ ?_
    simp only [Ψ, invVec_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have hfst_i : ∀ k : Fin (N - 1), Measurable
        (fun q : (PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) ×
            (ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦
          q.1 (PairIdx.adj k) t p.2) := fun k ↦
      (measurable_euclideanSpace_apply p.2).comp
        ((measurable_pi_apply t).comp ((measurable_pi_apply (PairIdx.adj k)).comp measurable_fst))
    have hsnd : Measurable
        (fun q : (PairIdx N → ℝ≥0 → EuclideanSpace ℝ (Fin d)) ×
            (ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦
          q.2 t p.2) :=
      (measurable_euclideanSpace_apply p.2).comp ((measurable_pi_apply t).comp measurable_snd)
    exact (Finset.measurable_sum Finset.univ fun k _ ↦ (hfst_i k).const_mul _).add hsnd
  have hΨ_can :
      (Ψ ∘ fun ω₀ ↦ (fun i t ↦ relMotionBM (canonicalParticleBM N d) i t ω₀,
        fun t ↦ centerOfMassBM (canonicalParticleBM N d) t ω₀)) =
      fun ω₀ p t ↦ canonicalParticleBM N d p.1 t ω₀ p.2 := by
    ext ω₀ p t
    have heq : invVec (fun k : Fin (N - 1) ↦
        relMotionBM (canonicalParticleBM N d) (PairIdx.adj k) t ω₀)
        (centerOfMassBM (canonicalParticleBM N d) t ω₀) =
        fun r ↦ canonicalParticleBM N d r t ω₀ := by
      simpa only [relMotionBM_apply, centerOfMassBM_apply, PairIdx.adj_hi, PairIdx.adj_lo] using
        invVec_relDiff_mean (by omega : 1 ≤ N) (fun r ↦ canonicalParticleBM N d r t ω₀)
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v p.2) (congrFun heq p.1)
  have hident_inv : IdentDistrib
      (fun ω (p : Fin N × Fin d) t ↦
        invVec (fun k : Fin (N - 1) ↦ WRel (PairIdx.adj k) t ω) (WSigma t ω) p.1 p.2)
      (fun ω₀ (p : Fin N × Fin d) t ↦ canonicalParticleBM N d p.1 t ω₀ p.2)
      P (piGluedWienerMeasure (Fin N × Fin d)) := by
    rw [← hΨ_can]; exact hident.comp hΨ_meas
  have hW_can := isIndepBrownian_piGluedWienerProcess (Fin N × Fin d)
  have hcoord : ∀ p : Fin N × Fin d, IsPreBrownianReal
      (fun t ω ↦ invVec (fun k ↦ WRel (PairIdx.adj k) t ω) (WSigma t ω) p.1 p.2) P := fun p ↦ by
    refine ⟨fun I ↦ ?_⟩
    let φ : ((Fin N × Fin d) → ℝ≥0 → ℝ) → (I → ℝ) := fun f t ↦ f p t.1
    have hφ : Measurable φ := measurable_pi_iff.mpr fun t ↦
      (measurable_pi_apply t.1).comp (measurable_pi_apply p)
    have hidI := hident_inv.comp hφ
    have hlaw_can : HasLaw (fun ω₀ ↦ I.restrict
        (fun t ↦ piGluedWienerProcess (Fin N × Fin d) p t ω₀))
        (BrownianReal.projectiveFamily I) (piGluedWienerMeasure (Fin N × Fin d)) :=
      (hW_can.toIsIndepPreBrownian.coord p).hasLaw I
    have heq₁ : (fun ω ↦ I.restrict fun x ↦
          invVec (fun k ↦ WRel (PairIdx.adj k) x ω) (WSigma x ω) p.1 p.2) =
        φ ∘ fun ω (p' : Fin N × Fin d) t ↦
          invVec (fun k ↦ WRel (PairIdx.adj k) t ω) (WSigma t ω) p'.1 p'.2 := rfl
    have heq₂ : (φ ∘ fun ω₀ (p' : Fin N × Fin d) t ↦ canonicalParticleBM N d p'.1 t ω₀ p'.2) =
        fun ω₀ ↦ I.restrict (fun t ↦ piGluedWienerProcess (Fin N × Fin d) p t ω₀) := rfl
    rw [heq₁]
    exact ⟨hidI.aemeasurable_fst, by rw [hidI.map_eq, heq₂]; exact hlaw_can.map_eq⟩
  have hind : iIndepFun (fun (p : Fin N × Fin d) ω t ↦
      invVec (fun k ↦ WRel (PairIdx.adj k) t ω) (WSigma t ω) p.1 p.2) P := by
    have hind_can : iIndepFun (fun (p : Fin N × Fin d) ω₀ t ↦
        canonicalParticleBM N d p.1 t ω₀ p.2) (piGluedWienerMeasure (Fin N × Fin d)) :=
      hW_can.toIsIndepPreBrownian.iIndepFun
    rw [iIndepFun_iff_iIndep] at hind_can ⊢
    refine (iIndep_iff _ P).mpr fun s {f} hs ↦ ?_
    have hmeas_set : ∀ i ∈ s, ∃ t : Set (ℝ≥0 → ℝ), MeasurableSet t ∧
        (fun ω x ↦ invVec (fun k ↦ WRel (PairIdx.adj k) x ω) (WSigma x ω) i.1 i.2) ⁻¹' t =
          f i :=
      fun i hi ↦ (MeasurableSpace.measurableSet_comap.mp (hs i hi))
    choose t ht_meas ht_eq using hmeas_set
    let t' : Fin N × Fin d → Set (ℝ≥0 → ℝ) := fun i ↦ if hi : i ∈ s then t i hi else Set.univ
    have ht'_meas : ∀ i ∈ s, MeasurableSet (t' i) := fun i hi ↦ by
      simp only [t', hi, ↓reduceDIte]; exact ht_meas i hi
    have ht'_eq : ∀ i ∈ s,
        (fun ω x ↦ invVec (fun k ↦ WRel (PairIdx.adj k) x ω) (WSigma x ω) i.1 i.2) ⁻¹' t' i =
          f i := fun i hi ↦ by
      simp only [t', hi, ↓reduceDIte]; exact ht_eq i hi
    let S : Set ((Fin N × Fin d) → ℝ≥0 → ℝ) := ⋂ i ∈ s, {g | g i ∈ t' i}
    have hS : MeasurableSet S := MeasurableSet.biInter (Finset.countable_toSet s) fun i hi ↦
      (measurable_pi_apply i) (ht'_meas i hi)
    have hpre_X : (⋂ i ∈ s, f i) = (fun ω p x ↦
        invVec (fun k ↦ WRel (PairIdx.adj k) x ω) (WSigma x ω) p.1 p.2) ⁻¹' S := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, S]
      exact forall₂_congr fun i hi ↦ by
        rw [← ht'_eq i hi]; rfl
    have hpre_Y : (⋂ i ∈ s, (fun ω₀ x ↦ canonicalParticleBM N d i.1 x ω₀ i.2) ⁻¹' t' i) =
        (fun ω₀ p x ↦ canonicalParticleBM N d p.1 x ω₀ p.2) ⁻¹' S := by
      ext ω₀; simp [S]
    rw [hpre_X, hident_inv.measure_mem_eq hS, ← hpre_Y]
    have hprods := (iIndep_iff _ _).mp hind_can s fun i hi ↦
      MeasurableSpace.measurableSet_comap.mpr ⟨t' i, ht'_meas i hi, rfl⟩
    rw [hprods]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← ht'_eq i hi]
    exact ((hident_inv.comp (measurable_pi_apply i)).measure_mem_eq (ht'_meas i hi)).symm
  have hcont : ∀ p : Fin N × Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦
      invVec (fun k ↦ WRel (PairIdx.adj k) t ω) (WSigma t ω) p.1 p.2) := fun p ↦ by
    have hae_rel : ∀ᵐ ω ∂P, ∀ k : Fin (N - 1),
        Continuous (fun t ↦ WRel (PairIdx.adj k) t ω p.2) :=
      ae_all_iff.mpr fun k ↦ (hBM (PairIdx.adj k)).ae_continuous p.2
    have hsr : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    filter_upwards [hae_rel, hSig.ae_continuous p.2] with ω hω_rel hω_sig
    have hsum_eq : (fun t ↦ invVec (fun k ↦ WRel (PairIdx.adj k) t ω) (WSigma t ω) p.1 p.2) =
        fun t ↦ (∑ k : Fin (N - 1), diffCenterInvMatrix N p.1 ⟨k.1, by have := k.isLt; omega⟩ *
          WRel (PairIdx.adj k) t ω p.2) + (Real.sqrt N)⁻¹ * (Real.sqrt N * WSigma t ω p.2) := by
      ext t
      simp only [invVec_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hsr, one_mul]
    rw [hsum_eq]
    exact (continuous_finsetSum Finset.univ fun k _ ↦
      (hω_rel k).const_mul _).add (hω_sig.const_mul _)
  exact isIndepBrownian_iff.mpr ⟨isIndepPreBrownian_iff.mpr ⟨inferInstance, hcoord, hind⟩, hcont⟩

end BackwardTransform

end Papers.arxiv_2401_17243
