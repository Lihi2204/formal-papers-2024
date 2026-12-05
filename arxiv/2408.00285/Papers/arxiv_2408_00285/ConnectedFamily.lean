module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Liang, Xiankun Ren, Wenxiang Sun,
   Edson Vargas, "On the phenomenon of topological chaos and statistical triviality",
   arXiv:2408.00285, https://arxiv.org/abs/2408.00285, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129229. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00285.AttractingCenter
public import Papers.arxiv_2408_00285.Defs
public import Papers.arxiv_2408_00285.SmoothBump
public import Papers.arxiv_2408_00285.TimeReparam
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Connected.Basic

/-!
# Connected Infinite-Dimensional Families of Chaotic and Statistically Trivial Vector Fields

This module formalizes Section 3, Step 2 of `arXiv:2408.00285` inside `Papers.«arxiv-2408.00285»`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on any compact
boundaryless smooth Riemannian manifold $M$ of positive finite dimension:

1. **Smoothness restriction** (`restrictSmoothFun`, `restrictVectorField`,
   `toFlow_restrictVectorField`, `mem_chaoticStatTrivialSet_restrictVectorField`).
2. **Normal coordinates $(\tilde{V}, V, \xi)$ and even-power fields $Y_{2(k+1)}$**
   (`normalCoordRadius`, `normalCoordMap`, `evenPowMultiplier`, `evenPowVectorField`,
   `linearIndependent_evenPowVectorField`).
3. **Uniform hitting-time lower bound $> 2$**
   (`exists_inner_radius_hitting_time_gt_two_of_norm_le_sq`,
   `exists_inner_radius_frontier_hitting_time_gt_two_of_norm_le_sq`).
4. **Reparameterization bounds and singleton attracting-center transfer**
   (`one_le_liminf_ereal_integralReparam_div`, `limsup_div_integralReparam_le_one`,
   `exists_const_pos_integralReparam_le_mul_of_disjoint_ball`,
   `isAttractingCenter_singleton_toFlow_smul`, `mem_chaoticStatTrivialSet_smul`).
5. **Connected infinite-dimensional subsets of $\mathcal{T}^r(M)$**
   (`dominatedMultiplierFamily`, `connectedChaoticFamily`,
   `isConnected_and_coveringDim_eq_top_connectedChaoticFamily`,
   `exists_connected_infiniteDim_chaoticStatTrivial_of_smooth`).

## Source correspondence

* Source file: `main.tex` (`arXiv:2408.00285`)
* Section 3, Step 2, lines 605–715: `normalCoordRadius`, `normalCoordMap`, `evenPowMultiplier`,
  `evenPowVectorField`, `linearIndependent_evenPowVectorField`, `dominatedMultiplierFamily`,
  `connectedChaoticFamily`, `isConnected_and_coveringDim_eq_top_connectedChaoticFamily`.
* `\label{claim. hit time }` (lines 725–741), `\label{est4}`–`\label{est5}` (lines 774–780), and
  `\label{claim.attracting center}` (lines 743–906):
  `exists_inner_radius_frontier_hitting_time_gt_two_of_norm_le_sq`,
  `one_le_liminf_ereal_integralReparam_div`, `isAttractingCenter_singleton_toFlow_smul`,
  `mem_chaoticStatTrivialSet_smul`, `exists_connected_infiniteDim_chaoticStatTrivial_of_smooth`.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_00285

open Bundle ContMDiffSection Filter Flow Function MeasureTheory Metric Set Topology
  TopologicalSpace
open scoped Bundle ContDiff Manifold NNReal

/-! ### 1. Smoothness restriction of vector fields and scalar multipliers -/

section VectorFieldRestriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Restrict a $C^\infty$ real-valued function on $M$ to $C^r$ ($r \in \mathbb{N}_\infty$). -/
def restrictSmoothFun (r : ℕ∞) (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯ :=
  ⟨f, f.contMDiff.of_le (by exact_mod_cast (le_top : r ≤ ⊤))⟩

lemma restrictSmoothFun_def (r : ℕ∞) (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) :
    restrictSmoothFun r f = ⟨f, f.contMDiff.of_le (by exact_mod_cast (le_top : r ≤ ⊤))⟩ := by rfl

@[simp, grind =]
lemma restrictSmoothFun_apply (r : ℕ∞) (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (x : M) :
    restrictSmoothFun r f x = f x := by rfl

section TangentVectorFieldRestriction
variable [IsManifold I 1 M]

/-- Restrict a $C^s$ vector field on $M$ to a $C^r$ vector field when $r \le s$. -/
def restrictVectorField {r s : ℕ∞} (hrs : r ≤ s)
    (X : Cₛ^(s : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨X, X.contMDiff.of_le (by exact_mod_cast hrs)⟩

lemma restrictVectorField_def {r s : ℕ∞} (hrs : r ≤ s)
    (X : Cₛ^(s : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    restrictVectorField hrs X = ⟨X, X.contMDiff.of_le (by exact_mod_cast hrs)⟩ := by rfl

@[simp, grind =]
lemma restrictVectorField_apply {r s : ℕ∞} (hrs : r ≤ s)
    (X : Cₛ^(s : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    restrictVectorField hrs X x = X x := by rfl

section GlobalFlowRestriction
variable [CompleteSpace E] [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- Restricting the differentiability order of a vector field preserves its global flow. -/
theorem toFlow_restrictVectorField {r s : ℕ∞} (hr : 1 ≤ r) (hrs : r ≤ s)
    (X : Cₛ^(s : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    toFlow (restrictVectorField hrs X) hr = toFlow X (hr.trans hrs) := by
  ext t x
  simpa using toFlow_eq_of_isMIntegralCurve (restrictVectorField hrs X) hr
    (isMIntegralCurve_toFlow X (hr.trans hrs) x) t

/-- Membership in `chaoticStatTrivialSet` is preserved under restriction $1 \le r \le s$. -/
theorem mem_chaoticStatTrivialSet_restrictVectorField [MeasurableSpace M] {r s : ℕ∞}
    (hr : 1 ≤ r) (hrs : r ≤ s) {X : Cₛ^(s : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : X ∈ chaoticStatTrivialSet (I := I) (M := M) (hr.trans hrs)) :
    restrictVectorField hrs X ∈ chaoticStatTrivialSet (I := I) (M := M) hr := by
  rwa [mem_chaoticStatTrivialSet_iff, toFlow_restrictVectorField hr hrs X]

end GlobalFlowRestriction
end TangentVectorFieldRestriction
end VectorFieldRestriction

/-! ### 2. Geodesic normal coordinate chart and even-power perturbed vector fields -/

section NormalCoordinateMultipliers

private lemma eball_ofReal_eq_ball {M : Type*} [PseudoMetricSpace M] (p : M) (r : ℝ) :
    Metric.eball p (ENNReal.ofReal r) = Metric.ball p r := by ext q; simp [Metric.mem_ball]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- Geodesic normal coordinate scale $r_0 > 0$ at $p \in M$ inside a normal ball of $T_p M$. -/
def normalCoordRadius (p : M) : ℝ :=
  Classical.choose (TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) p) / 3

lemma normalCoordRadius_def (p : M) :
    normalCoordRadius I p =
      Classical.choose (TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) p) / 3 := by
  rfl

/-- Strict positivity $0 < r_0$ of `normalCoordRadius`. -/
theorem normalCoordRadius_pos (p : M) : 0 < normalCoordRadius I p := by
  have hR := (Classical.choose_spec
    (TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) p)).1
  rw [normalCoordRadius_def]; linarith

/-- The tangent ball $B_{T_p M}(0, 2 r_0)$ of radius $2 r_0$ is a geodesic normal domain at $p$. -/
theorem isNormalDomain_ball_two_mul_normalCoordRadius (p : M) :
    TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 (2 * normalCoordRadius I p)) := by
  have hspec := Classical.choose_spec
    (TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) p)
  exact hspec.2.ball (Metric.ball_subset_ball (by rw [normalCoordRadius_def]; linarith [hspec.1]))
    (by linarith [normalCoordRadius_pos (I := I) p])

variable (I) in
/-- Rescaled geodesic normal coordinate map $\xi \colon M \to \mathbb{R}^m$ ($m = \dim T_p M$) at
$p$, mapping $B(p, r_0)$ onto $B^m(1)$ and $B(p, 2 r_0)$ onto $B^m(2)$. -/
def normalCoordMap (p : M) (q : M) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))) :=
  (normalCoordRadius I p)⁻¹ • (stdOrthonormalBasis ℝ (TangentSpace I p)).repr
    (TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 (2 * normalCoordRadius I p)) q)

lemma normalCoordMap_def (p : M) (q : M) :
    normalCoordMap I p q =
      (normalCoordRadius I p)⁻¹ • (stdOrthonormalBasis ℝ (TangentSpace I p)).repr
        (TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 (2 * normalCoordRadius I p)) q) := by
  rfl

/-- Normalization $\xi(p) = 0$ at the center $p$. -/
@[simp, grind =]
theorem normalCoordMap_self (p : M) : normalCoordMap I p p = 0 := by
  rw [normalCoordMap_def,
    (isNormalDomain_ball_two_mul_normalCoordRadius (I := I) p).riemannianLog_self,
    _root_.map_zero, smul_zero]

section WithRiemannianDistance
variable [IsRiemannianManifold I M]

/-- For $r \le 2 r_0$, the exponential image of $B_{T_p M}(0, r)$ equals $B_M(p, r)$. -/
theorem image_riemannianExp_ball_eq_ball (p : M) {r : ℝ} (hr : r ≤ 2 * normalCoordRadius I p) :
    TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r = Metric.ball p r := by
  rw [(isNormalDomain_ball_two_mul_normalCoordRadius (I := I) p).image_riemannianExp_ball
    (Metric.ball_subset_ball hr), eball_ofReal_eq_ball]

private lemma normalCoordMap_riemannianExp_of_norm_lt_two (p : M)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p)))} (hz : ‖z‖ < 2) :
    let v := normalCoordRadius I p • (stdOrthonormalBasis ℝ (TangentSpace I p)).repr.symm z
    TauCeti.Manifold.riemannianExp I M p v ∈ Metric.ball p (2 * normalCoordRadius I p) ∧
      dist p (TauCeti.Manifold.riemannianExp I M p v) = normalCoordRadius I p * ‖z‖ ∧
      normalCoordMap I p (TauCeti.Manifold.riemannianExp I M p v) = z := by
  intro v
  have hr₀ : 0 < normalCoordRadius I p := normalCoordRadius_pos (I := I) p
  have hv_norm : ‖v‖ = normalCoordRadius I p * ‖z‖ := by simp [v, norm_smul, abs_of_pos hr₀]
  have hv_mem : v ∈ Metric.ball (0 : TangentSpace I p) (2 * normalCoordRadius I p) := by
    rw [Metric.mem_ball, dist_zero_right, hv_norm]; nlinarith
  have hdom := isNormalDomain_ball_two_mul_normalCoordRadius (I := I) p
  have hdist : dist p (TauCeti.Manifold.riemannianExp I M p v) = normalCoordRadius I p * ‖z‖ := by
    rw [hdom.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv_mem, hv_norm]
  refine ⟨by rw [Metric.mem_ball, dist_comm, hdist]; nlinarith, hdist, ?_⟩
  rw [normalCoordMap_def, hdom.riemannianLog_riemannianExp hv_mem]
  simp [v, smul_smul, inv_mul_cancel₀ hr₀.ne']

/-- On $\tilde{V} = B(p, 2 r_0)$, $\|\xi(q)\| = d(p, q) / r_0$. -/
theorem norm_normalCoordMap_of_mem_ball {p q : M}
    (hq : q ∈ Metric.ball p (2 * normalCoordRadius I p)) :
    ‖normalCoordMap I p q‖ = dist p q / normalCoordRadius I p := by
  have hr₀ : 0 < normalCoordRadius I p := normalCoordRadius_pos (I := I) p
  have hdom := isNormalDomain_ball_two_mul_normalCoordRadius (I := I) p
  have hq_img : q ∈ TauCeti.Manifold.riemannianExp I M p ''
      Metric.ball 0 (2 * normalCoordRadius I p) := by
    rwa [image_riemannianExp_ball_eq_ball (I := I) p le_rfl]
  have hdist : dist p q =
      ‖TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 (2 * normalCoordRadius I p)) q‖ := by
    conv_lhs => rw [← TauCeti.Manifold.riemannianExp_riemannianLog hq_img]
    exact hdom.dist_riemannianExp_eq_of_mem_ball Subset.rfl
      (TauCeti.Manifold.riemannianLog_mem hq_img)
  rw [normalCoordMap_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀,
    LinearIsometryEquiv.norm_map, ← hdist, inv_mul_eq_div]

/-- $\xi$ maps $V = B(p, r_0)$ onto the open unit Euclidean ball $B^m(1)$. -/
theorem normalCoordMap_image_ball_eq (p : M) :
    normalCoordMap I p '' Metric.ball p (normalCoordRadius I p) = Metric.ball 0 1 := by
  have hr₀ : 0 < normalCoordRadius I p := normalCoordRadius_pos (I := I) p
  ext z; refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨q, hq, rfl⟩
    have hq2 : q ∈ Metric.ball p (2 * normalCoordRadius I p) :=
      Metric.ball_subset_ball (by linarith) hq
    rwa [Metric.mem_ball, dist_zero_right, norm_normalCoordMap_of_mem_ball (I := I) hq2,
      div_lt_one hr₀, dist_comm]
  · obtain ⟨_, hdist, hmap⟩ := normalCoordMap_riemannianExp_of_norm_lt_two (I := I) p
      ((mem_ball_zero_iff.mp hz).trans (by norm_num))
    exact ⟨_, by rw [Metric.mem_ball, dist_comm, hdist]; nlinarith [mem_ball_zero_iff.mp hz], hmap⟩

/-- $\xi$ maps $\tilde{V} = B(p, 2 r_0)$ onto the Euclidean ball $B^m(2)$. -/
theorem normalCoordMap_image_outer_ball_eq (p : M) :
    normalCoordMap I p '' Metric.ball p (2 * normalCoordRadius I p) = Metric.ball 0 2 := by
  have hr₀ : 0 < normalCoordRadius I p := normalCoordRadius_pos (I := I) p
  ext z; refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨q, hq, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, norm_normalCoordMap_of_mem_ball (I := I) hq,
      div_lt_iff₀ hr₀, dist_comm]
    exact Metric.mem_ball.mp hq
  · obtain ⟨hmem, _, hmap⟩ :=
      normalCoordMap_riemannianExp_of_norm_lt_two (I := I) p (mem_ball_zero_iff.mp hz)
    exact ⟨_, hmem, hmap⟩

/-- `normalCoordMap I p` is $C^\infty$ on $\tilde{V} = B(p, 2 r_0)$. -/
theorem contMDiffOn_normalCoordMap (p : M) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p)))) ∞
      (normalCoordMap I p) (Metric.ball p (2 * normalCoordRadius I p)) := by
  have hlog : ContMDiffOn I 𝓘(ℝ, TangentSpace I p) ∞
      (TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 (2 * normalCoordRadius I p)))
      (Metric.ball p (2 * normalCoordRadius I p)) := by
    rw [← image_riemannianExp_ball_eq_ball (I := I) p le_rfl]
    exact (isNormalDomain_ball_two_mul_normalCoordRadius (I := I) p).contMDiffOn_riemannianLog
  let L : TangentSpace I p →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))) :=
    (normalCoordRadius I p)⁻¹ •
      (stdOrthonormalBasis ℝ (TangentSpace I p)).repr.toLinearIsometry.toContinuousLinearMap
  exact L.contDiff.contMDiff.comp_contMDiffOn hlog

private def extendNormalCutoff (p : M)
    (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))) → ℝ) (q : M) : ℝ := by
  classical
  exact if q ∈ Metric.ball p (2 * normalCoordRadius I p) then φ (normalCoordMap I p q) else 1

private lemma contMDiff_extendNormalCutoff (p : M)
    {φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ (TangentSpace I p))) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hone : ∀ z, 1 ≤ ‖z‖ → φ z = 1) :
    ContMDiff I 𝓘(ℝ) ∞ (extendNormalCutoff (I := I) p φ) := by
  classical
  intro q
  have hr₀ : 0 < normalCoordRadius I p := normalCoordRadius_pos (I := I) p
  by_cases hq : q ∈ Metric.ball p (2 * normalCoordRadius I p)
  · refine ((hφ.contMDiff.comp_contMDiffOn (contMDiffOn_normalCoordMap p)).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hq)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with y hy; simp [extendNormalCutoff, hy]
  · have hgt : normalCoordRadius I p < dist p q := by
      linarith [show 2 * normalCoordRadius I p ≤ dist p q by
        simpa [Metric.mem_ball, dist_comm] using hq]
    have hopen : IsOpen {y : M | normalCoordRadius I p < dist p y} :=
      isOpen_lt continuous_const (continuous_const.dist continuous_id)
    refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hgt] with y hy
    by_cases hy2 : y ∈ Metric.ball p (2 * normalCoordRadius I p)
    · simp only [extendNormalCutoff, hy2, ↓reduceIte]
      exact hone _ (by
        rw [norm_normalCoordMap_of_mem_ball (I := I) hy2, one_le_div hr₀]; exact hy.le)
    · simp [extendNormalCutoff, hy2]

variable (I) in
/-- Smooth global multiplier $\alpha_{2(k+1)} \in C^\infty(M, [0, 1])$ equal to
`smoothEvenPowRadial m (k + 1) (normalCoordMap I p q)` on $B(p, 2 r_0)$ and $1$ outside
$B(p, r_0)$. -/
def evenPowMultiplier (p : M) (k : ℕ) : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ :=
  ⟨extendNormalCutoff (I := I) p
      (smoothEvenPowRadial (Module.finrank ℝ (TangentSpace I p)) (k + 1)),
    contMDiff_extendNormalCutoff p (contDiff_smoothEvenPowRadial _ (k + 1))
      fun _ ↦ smoothEvenPowRadial_eq_one_of_one_le_norm⟩

/-- On $\tilde{V} = B(p, 2 r_0)$, `evenPowMultiplier` agrees with `smoothEvenPowRadial`. -/
theorem evenPowMultiplier_apply_of_mem_ball {p q : M} (k : ℕ)
    (hq : q ∈ Metric.ball p (2 * normalCoordRadius I p)) :
    evenPowMultiplier I p k q =
      smoothEvenPowRadial (Module.finrank ℝ (TangentSpace I p)) (k + 1) (normalCoordMap I p q) := by
  classical
  change extendNormalCutoff (I := I) p _ q = _; simp [extendNormalCutoff, hq]

/-- Outside $V = B(p, r_0)$, `evenPowMultiplier I p k q = 1`. -/
theorem evenPowMultiplier_eq_one_of_le_dist {p q : M} (k : ℕ)
    (hq : normalCoordRadius I p ≤ dist p q) :
    evenPowMultiplier I p k q = 1 := by
  classical
  have hr₀ : 0 < normalCoordRadius I p := normalCoordRadius_pos (I := I) p
  change extendNormalCutoff (I := I) p _ q = 1
  by_cases hq2 : q ∈ Metric.ball p (2 * normalCoordRadius I p)
  · simp only [extendNormalCutoff, hq2, ↓reduceIte]
    exact smoothEvenPowRadial_eq_one_of_one_le_norm
      (by rwa [norm_normalCoordMap_of_mem_ball (I := I) hq2, one_le_div hr₀])
  · simp [extendNormalCutoff, hq2]

/-- For all $q \in M$, `evenPowMultiplier I p k q ∈ [0, 1]`. -/
theorem evenPowMultiplier_mem_Icc (p : M) (k : ℕ) (q : M) :
    evenPowMultiplier I p k q ∈ Icc 0 1 := by
  classical
  change extendNormalCutoff (I := I) p _ q ∈ Icc 0 1
  by_cases hq : q ∈ Metric.ball p (2 * normalCoordRadius I p)
  · simp only [extendNormalCutoff, hq, ↓reduceIte]; exact smoothEvenPowRadial_mem_Icc _ (k + 1) _
  · simp [extendNormalCutoff, hq]

/-- Nonnegativity $0 \le \alpha_{2(k+1)}(q)$. -/
theorem evenPowMultiplier_nonneg (p : M) (k : ℕ) (q : M) : 0 ≤ evenPowMultiplier I p k q :=
  (evenPowMultiplier_mem_Icc p k q).1

/-- Upper bound $\alpha_{2(k+1)}(q) \le 1$. -/
theorem evenPowMultiplier_le_one (p : M) (k : ℕ) (q : M) : evenPowMultiplier I p k q ≤ 1 :=
  (evenPowMultiplier_mem_Icc p k q).2

@[simp, grind =]
theorem evenPowMultiplier_self (p : M) (k : ℕ) : evenPowMultiplier I p k p = 0 := by
  rw [evenPowMultiplier_apply_of_mem_ball k
    (Metric.mem_ball_self (by linarith [normalCoordRadius_pos (I := I) p])),
    normalCoordMap_self, smoothEvenPowRadial_succ_zero]

/-- `evenPowMultiplier I p k q = 0` if and only if $q = p$. -/
@[grind =]
theorem evenPowMultiplier_eq_zero_iff {p q : M} {k : ℕ} :
    evenPowMultiplier I p k q = 0 ↔ q = p := by
  refine ⟨fun h0 ↦ ?_, fun hqp ↦ hqp ▸ evenPowMultiplier_self (I := I) p k⟩
  have hr₀ : 0 < normalCoordRadius I p := normalCoordRadius_pos (I := I) p
  by_cases hq : q ∈ Metric.ball p (2 * normalCoordRadius I p)
  · rw [evenPowMultiplier_apply_of_mem_ball k hq,
      smoothEvenPowRadial_eq_zero_iff (Nat.le_add_left 1 k)] at h0
    have hnorm : ‖normalCoordMap I p q‖ = 0 := by simp [h0]
    rw [norm_normalCoordMap_of_mem_ball (I := I) hq, div_eq_zero_iff] at hnorm
    exact (dist_eq_zero.mp (hnorm.resolve_right hr₀.ne')).symm
  · have hge : normalCoordRadius I p ≤ dist p q := by
      linarith [show 2 * normalCoordRadius I p ≤ dist p q by
        simpa [Metric.mem_ball, dist_comm] using hq]
    exact absurd (evenPowMultiplier_eq_one_of_le_dist k hge ▸ h0) one_ne_zero

/-- Strict positivity $0 < \alpha_{2(k+1)}(q)$ holds if and only if $q \ne p$. -/
theorem evenPowMultiplier_pos_iff {p q : M} {k : ℕ} :
    0 < evenPowMultiplier I p k q ↔ q ≠ p := by
  rw [ne_eq, ← evenPowMultiplier_eq_zero_iff (I := I) (k := k)]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (evenPowMultiplier_nonneg p k q) (Ne.symm h)⟩

/-- `evenPowMultiplier I p k q` is antitone in $k$. -/
theorem evenPowMultiplier_anti {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (p q : M) :
    evenPowMultiplier I p k₂ q ≤ evenPowMultiplier I p k₁ q := by
  by_cases hq : q ∈ Metric.ball p (2 * normalCoordRadius I p)
  · rw [evenPowMultiplier_apply_of_mem_ball k₂ hq, evenPowMultiplier_apply_of_mem_ball k₁ hq]
    exact smoothEvenPowRadial_anti (Nat.add_le_add_right hk 1) _
  · have hge : normalCoordRadius I p ≤ dist p q := by
      linarith [normalCoordRadius_pos (I := I) p, show 2 * normalCoordRadius I p ≤ dist p q by
        simpa [Metric.mem_ball, dist_comm] using hq]
    simp [evenPowMultiplier_eq_one_of_le_dist _ hge]

/-- Global quadratic upper bound $\alpha_{2(k+1)}(q) \le (4 / r_0^2)\, d(p, q)^2$ on all of $M$. -/
theorem evenPowMultiplier_le_quadratic (p : M) (k : ℕ) (q : M) :
    evenPowMultiplier I p k q ≤ (4 / (normalCoordRadius I p) ^ 2) * (dist p q) ^ 2 := by
  have hr₀ : 0 < normalCoordRadius I p := normalCoordRadius_pos (I := I) p
  by_cases hq : q ∈ Metric.ball p (2 * normalCoordRadius I p)
  · rw [evenPowMultiplier_apply_of_mem_ball k hq]
    calc smoothEvenPowRadial (Module.finrank ℝ (TangentSpace I p)) (k + 1) (normalCoordMap I p q)
        ≤ 4 * ‖normalCoordMap I p q‖ ^ 2 :=
          smoothEvenPowRadial_le_four_mul_norm_sq (Nat.le_add_left 1 k) _
      _ = 4 * (dist p q / normalCoordRadius I p) ^ 2 := by
          rw [norm_normalCoordMap_of_mem_ball (I := I) hq]
      _ = (4 / (normalCoordRadius I p) ^ 2) * (dist p q) ^ 2 := by ring
  · have hge : 2 * normalCoordRadius I p ≤ dist p q := by
      simpa [Metric.mem_ball, dist_comm] using hq
    have hsq : (2 * normalCoordRadius I p) ^ 2 ≤ (dist p q) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    have hcalc : (4 / (normalCoordRadius I p) ^ 2) * (2 * normalCoordRadius I p) ^ 2 = 16 := by
      field_simp [hr₀.ne']; ring
    have h16 : 16 ≤ (4 / (normalCoordRadius I p) ^ 2) * (dist p q) ^ 2 :=
      hcalc ▸ mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith [evenPowMultiplier_le_one (I := I) p k q]

/-- The $C^r$ even-power perturbed vector field $Y_{2(k+1)} = \alpha_{2(k+1)} \bullet X$. -/
def evenPowVectorField {r : ℕ∞} (p : M)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  restrictSmoothFun r (evenPowMultiplier I p k) • X

lemma evenPowVectorField_def {r : ℕ∞} (p : M)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    evenPowVectorField p X k = restrictSmoothFun r (evenPowMultiplier I p k) • X := by rfl

@[simp, grind =]
lemma evenPowVectorField_apply {r : ℕ∞} (p : M)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) (q : M) :
    evenPowVectorField p X k q = evenPowMultiplier I p k q • X q := by
  rw [evenPowVectorField_def, ContMDiffSection.smul_apply, restrictSmoothFun_apply]

/-- Outside $B(p, r_0)$, `evenPowVectorField p X k` coincides with $X$. -/
theorem evenPowVectorField_eq_self_of_le_dist {r : ℕ∞} {p q : M}
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ)
    (hq : normalCoordRadius I p ≤ dist p q) :
    evenPowVectorField p X k q = X q := by
  rw [evenPowVectorField_apply, evenPowMultiplier_eq_one_of_le_dist k hq, one_smul]

/-- Pointwise norm contraction $\|Y_{2(k+1)}(q)\| \le \|X(q)\|$. -/
theorem norm_evenPowVectorField_le_norm {r : ℕ∞} (p : M)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) (q : M) :
    ‖evenPowVectorField p X k q‖ ≤ ‖X q‖ := by
  rw [evenPowVectorField_apply, norm_smul,
    Real.norm_of_nonneg (evenPowMultiplier_nonneg (I := I) p k q)]
  exact mul_le_of_le_one_left (norm_nonneg _) (evenPowMultiplier_le_one (I := I) p k q)

/-- Linear independence over $\mathbb{R}$ of $k \mapsto Y_{2(k+1)}$ when $\dim E \ge 1$ and
$X(q) \ne 0$ for $q \ne p$. -/
theorem linearIndependent_evenPowVectorField_of_ne_zero {r : ℕ∞}
    (hdim : 1 ≤ Module.finrank ℝ E) (p : M)
    {X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯} (hX : ∀ q : M, q ≠ p → X q ≠ 0) :
    LinearIndependent ℝ (evenPowVectorField p X) := by
  have hfin_eq : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E :=
    ((trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ p
      (mem_baseSet_trivializationAt E (TangentSpace I) p)).toLinearEquiv.finrank_eq
  have : NeZero (Module.finrank ℝ (TangentSpace I p)) := ⟨by omega⟩
  rw [linearIndependent_iff']
  intro s c hsum
  refine eq_zero_of_sum_smoothEvenPowRadial_eq_zero
    (m := Module.finrank ℝ (TangentSpace I p)) fun z hz_pos hz_lt ↦ ?_
  obtain ⟨hq_mem, hdist, hmap⟩ := normalCoordMap_riemannianExp_of_norm_lt_two (I := I) p
    (hz_lt.trans (by norm_num))
  set q : M := TauCeti.Manifold.riemannianExp I M p
    (normalCoordRadius I p • (stdOrthonormalBasis ℝ (TangentSpace I p)).repr.symm z)
  have hqp : q ≠ p := fun heq ↦ by
    rw [heq, dist_self] at hdist
    linarith [mul_pos (normalCoordRadius_pos (I := I) p) hz_pos]
  have heval : (∑ k ∈ s, c k • evenPowVectorField p X k) q = 0 := by rw [hsum]; rfl
  have hsum_eval : (∑ k ∈ s, c k • evenPowVectorField p X k) q =
      (∑ k ∈ s, c k * smoothEvenPowRadial (Module.finrank ℝ (TangentSpace I p)) (k + 1) z) •
        X q := by
    rw [← evalLinearMap_apply q (∑ k ∈ s, c k • evenPowVectorField p X k), map_sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_smul, evalLinearMap_apply, evenPowVectorField_apply,
      evenPowMultiplier_apply_of_mem_ball k hq_mem, hmap, mul_smul]
  rw [hsum_eval, smul_eq_zero] at heval
  exact heval.resolve_right (hX q hqp)

/-- Linear independence over $\mathbb{R}$ of $k \mapsto Y_{2(k+1)}$ when $\dim E \ge 1$ and
$\mathrm{Fix}(\mathrm{toFlow}\;X\;hr) = \{p\}$. -/
theorem linearIndependent_evenPowVectorField [CompactSpace M] {r : ℕ∞} (hr : 1 ≤ r)
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M}
    {X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hp : (toFlow X hr).stationarySet = {p}) :
    LinearIndependent ℝ (evenPowVectorField p X) :=
  linearIndependent_evenPowVectorField_of_ne_zero hdim p fun _ hqp hXq ↦
    hqp (mem_singleton_iff.mp (hp ▸ (stationarySet_toFlow X hr).symm ▸ hXq))

end WithRiemannianDistance
end NormalCoordinateMultipliers

/-! ### 3. Hitting-time lower bound $> 2$ across concentric metric spheres -/

section HittingTimeClaim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [CompactSpace M]
  [BoundarylessManifold I M] {r : ℕ∞} [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- Uniform hitting-time lower bound $> 2$: if a $C^r$ ($1 \le r$) vector field $Y$ satisfies
$\|Y(q)\| \le C_0\, d(p, q)^2$, then for every $\delta_2 > 0$ there exists $0 < \delta_1 < \delta_2$
such that every trajectory of `toFlow Y hr` starting in $\overline{B}(p, \delta_1)$ requires time
$s > 2$ to reach $M \setminus B(p, \delta_2)$. -/
theorem exists_inner_radius_hitting_time_gt_two_of_norm_le_sq
    (Y : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r) (p : M)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hY : ∀ q : M, ‖Y q‖ ≤ C₀ * (dist p q) ^ 2)
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < δ₂ ∧
      ∀ (x : M) (s : ℝ), dist p x ≤ δ₁ → 0 ≤ s →
        δ₂ ≤ dist p (toFlow Y hr s x) → 2 < s := by
  let η : ℝ := min δ₂ (1 / (4 * C₀ + 1))
  have hη_pos : 0 < η := lt_min hδ₂ (by positivity)
  refine ⟨η / 2, half_pos hη_pos, (half_lt_self hη_pos).trans_le (min_le_left _ _), ?_⟩
  intro x s hx hs hds
  let γ : ℝ → M := fun t ↦ toFlow Y hr t x
  let d : ℝ → ℝ := fun t ↦ dist p (γ t)
  have hd_cont : Continuous d :=
    continuous_const.dist ((toFlow Y hr).continuous continuous_id continuous_const)
  let S : Set ℝ := Icc 0 s ∩ {t : ℝ | η ≤ d t}
  have hS_cpt : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_le continuous_const hd_cont)) inter_subset_left
  let s' : ℝ := sInf S
  have hs'_mem : s' ∈ S := hS_cpt.sInf_mem ⟨s, ⟨hs, le_rfl⟩, (min_le_left _ _).trans hds⟩
  have hd0_le : dist p (γ 0) ≤ η / 2 := by simpa [γ] using hx
  have hs'_eta : η ≤ dist p (γ s') := hs'_mem.2
  have hs'_pos : 0 < s' := lt_of_le_of_ne hs'_mem.1.1 fun h0 ↦ by
    have h1 : η ≤ dist p (γ 0) := h0 ▸ hs'_eta
    linarith [hd0_le, half_lt_self hη_pos]
  have hd_le_on : ∀ t ∈ Icc 0 s', d t ≤ η := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · by_contra hgt; push Not at hgt
      obtain ⟨r₀, hr₀_pos, hball⟩ :=
        Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hd_cont).mem_nhds hgt)
      let u : ℝ := max (s' / 2) (s' - r₀ / 2)
      have hu_lt : u < s' := max_lt (half_lt_self hs'_pos) (by linarith)
      have hu_ball : u ∈ Metric.ball s' r₀ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt), neg_sub]
        linarith [le_max_right (s' / 2) (s' - r₀ / 2)]
      have hu_eta : η < d u := hball hu_ball
      have hu_S : u ∈ S := ⟨⟨(half_pos hs'_pos).le.trans (le_max_left _ _),
        hu_lt.le.trans hs'_mem.1.2⟩, hu_eta.le⟩
      exact not_le_of_gt hu_lt (csInf_le hS_cpt.bddBelow hu_S)
    · by_contra hgt; push Not at hgt
      exact not_le_of_gt hlt
        (csInf_le hS_cpt.bddBelow ⟨⟨ht.1, hlt.le.trans hs'_mem.1.2⟩, hgt.le⟩)
  let Y₁ : Cₛ^(1 : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯ := restrictVectorField hr Y
  have hγ_cmdiff : ∀ t : ℝ, ContMDiffAt 𝓘(ℝ) I 1 γ t := by
    have hflow_eq : γ = fun t ↦ toFlow Y₁ le_rfl t x := by
      ext t; dsimp only [γ, Y₁]; rw [toFlow_restrictVectorField le_rfl hr Y]
    rw [hflow_eq]
    exact fun t ↦ ((isCrFlow_toFlow Y₁ le_rfl).comp
      ((contMDiff_const (c := x)).prodMk contMDiff_id)).contMDiffAt
  let K : ℝ≥0 := (C₀ * η ^ 2).toNNReal
  have hK_coe : (K : ℝ) = C₀ * η ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hlip : LipschitzOnWith K γ (Icc 0 s') := by
    refine TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le (I := I)
      ordConnected_Icc (fun t _ ↦ hγ_cmdiff t) fun t ht ↦ ?_
    have hvel : TauCeti.Manifold.curveVelocity I γ t = Y (γ t) :=
      TauCeti.Manifold.curveVelocityWithin_univ (I := I) (γ := γ) ▸
        TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
          (isMIntegralCurve_toFlow Y hr x t).hasMFDerivWithinAt uniqueDiffWithinAt_univ
    rw [hvel, hK_coe]
    exact (hY (γ t)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (hd_le_on t ht) 2) hC₀.le)
  have hdist_γ : dist (γ 0) (γ s') ≤ C₀ * η ^ 2 * s' := by
    have h1 := hlip.dist_le_mul 0 ⟨le_rfl, hs'_pos.le⟩ s' ⟨hs'_pos.le, le_rfl⟩
    rwa [hK_coe, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hs'_pos] at h1
  have hineq1 : η / 2 ≤ C₀ * η ^ 2 * s' := by
    linarith [hs'_eta, hd0_le, dist_triangle p (γ 0) (γ s'), hdist_γ]
  have hineq2 : 1 / 2 ≤ C₀ * η * s' := le_of_mul_le_mul_left
    (by calc η * (1 / 2) = η / 2 := by ring
          _ ≤ C₀ * η ^ 2 * s' := hineq1
          _ = η * (C₀ * η * s') := by ring) hη_pos
  have hCη_lt : C₀ * η < 1 / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le).trans_lt
      (by rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
  linarith [hineq2, mul_lt_mul_of_pos_right hCη_lt hs'_pos, hs'_mem.1.2]

/-- Boundary-sphere formulation of the hitting-time lower bound: for every $\delta_2 > 0$, there
exists $0 < \delta_1 < \delta_2$ such that every trajectory starting on $\partial B(p, \delta_1)$
hits $\partial B(p, \delta_2)$ only at times $s > 2$. -/
theorem exists_inner_radius_frontier_hitting_time_gt_two_of_norm_le_sq
    (Y : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r) (p : M)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hY : ∀ q : M, ‖Y q‖ ≤ C₀ * (dist p q) ^ 2)
    {δ₂ : ℝ} (hδ₂ : 0 < δ₂) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < δ₂ ∧
      ∀ x ∈ frontier (Metric.ball p δ₁), ∀ s : ℝ, 0 ≤ s →
        toFlow Y hr s x ∈ frontier (Metric.ball p δ₂) → 2 < s := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hhit⟩ :=
    exists_inner_radius_hitting_time_gt_two_of_norm_le_sq Y hr p hC₀ hY hδ₂
  refine ⟨δ₁, hδ₁_pos, hδ₁_lt, fun x hx s hs hψs ↦ hhit x s ?_ hs ?_⟩
  · simpa [Metric.mem_closedBall, dist_comm] using Metric.closure_ball_subset_closedBall hx.1
  · rw [frontier, Metric.isOpen_ball.interior_eq] at hψs
    simpa [Metric.mem_ball, dist_comm] using hψs.2

end HittingTimeClaim

/-! ### 4. Reparameterization bounds, singleton attracting center, and $\mathcal{T}^r(M)$ -/

section AttractingCenterTimeChange

section ReparamGrowth

variable {M : Type*} [TopologicalSpace M]

/-- For $t > 0$ along an orbit where $0 < \alpha \le 1$, $\theta(x, t) / t \ge 1$. -/
theorem one_le_integralReparam_div {ϕ : Flow ℝ M} {α : M → ℝ} (hα : Continuous α) {x : M}
    (hpos : ∀ u : ℝ, 0 < α (ϕ u x)) (hle : ∀ u : ℝ, α (ϕ u x) ≤ 1) {t : ℝ} (ht : 0 < t) :
    1 ≤ integralReparam ϕ α x t / t :=
  (one_le_div ht).mpr (self_le_integralReparam_of_nonneg hα hpos hle ht.le)

/-- Asymptotic lower bound $\liminf_{t \to +\infty} \theta(x, t) / t \ge 1$ in
$\overline{\mathbb{R}}$ (`EReal`), valid even when $\theta(x, t) / t \to +\infty$. -/
theorem one_le_liminf_ereal_integralReparam_div {ϕ : Flow ℝ M} {α : M → ℝ} (hα : Continuous α)
    {x : M} (hpos : ∀ u : ℝ, 0 < α (ϕ u x)) (hle : ∀ u : ℝ, α (ϕ u x) ≤ 1) :
    (1 : EReal) ≤ liminf (fun t : ℝ ↦ ((integralReparam ϕ α x t / t : ℝ) : EReal)) atTop := by
  refine le_liminf_of_le (by isBoundedDefault) (Filter.eventually_map.mpr ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact_mod_cast one_le_integralReparam_div hα hpos hle ht

/-- Reciprocal asymptotic bound $\limsup_{t \to +\infty} t / \theta(x, t) \le 1$ in $\mathbb{R}$. -/
theorem limsup_div_integralReparam_le_one {ϕ : Flow ℝ M} {α : M → ℝ} (hα : Continuous α) {x : M}
    (hpos : ∀ u : ℝ, 0 < α (ϕ u x)) (hle : ∀ u : ℝ, α (ϕ u x) ≤ 1) :
    limsup (fun t : ℝ ↦ t / integralReparam ϕ α x t) atTop ≤ 1 := by
  have hbnd : IsBoundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ t / integralReparam ϕ α x t) :=
    ⟨0, Filter.eventually_map.mpr (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_nonneg ht.le (ht.le.trans (self_le_integralReparam_of_nonneg hα hpos hle ht.le)))⟩
  refine limsup_le_of_le hbnd.isCobounded_le ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hθ_ge := self_le_integralReparam_of_nonneg hα hpos hle ht.le
  exact (div_le_one (ht.trans_le hθ_ge)).mpr hθ_ge

end ReparamGrowth

section CompactManifoldTimeChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [CompactSpace M]
  [BoundarylessManifold I M] {r : ℕ∞} [IsManifold I 1 M]

private lemma exists_inv_upper_bound_compl_ball {α : M → ℝ} (hα : Continuous α) {p : M}
    (hpos : ∀ q : M, q ≠ p → 0 < α q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q ∉ Metric.ball p δ, (α q)⁻¹ ≤ C := by
  have hinv_cont : ContinuousOn (fun q : M ↦ (α q)⁻¹) (Metric.ball p δ)ᶜ :=
    hα.continuousOn.inv₀ fun q hq ↦ (hpos q fun hqp ↦ hq (hqp ▸ Metric.mem_ball_self hδ)).ne'
  obtain ⟨B, hB⟩ := Metric.isOpen_ball.isClosed_compl.isCompact.bddAbove_image hinv_cont
  exact ⟨max 1 B, le_max_left 1 B, fun q hq ↦ (hB (mem_image_of_mem _ hq)).trans (le_max_right 1 B)⟩

/-- Linear upper bound on `integralReparam` outside $B(p, \delta_1)$: for every $\delta_1 > 0$
there exists $C > 0$ such that $\theta(x, \tau) \le C \tau$ whenever $\tau \ge 0$ and
$\varphi_{[0, \tau)}(x) \subseteq M \setminus B(p, \delta_1)$. -/
theorem exists_const_pos_integralReparam_le_mul_of_disjoint_ball
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r)
    (α : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯) {p : M}
    (hα_pos : ∀ q : M, q ≠ p → 0 < α q) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : M) {τ : ℝ}, 0 ≤ τ →
      (∀ u ∈ Ico 0 τ, toFlow X hr u x ∉ Metric.ball p δ₁) →
      integralReparam (toFlow X hr) α x τ ≤ C * τ := by
  obtain ⟨C, hC1, hC_bound⟩ := exists_inv_upper_bound_compl_ball α.contMDiff.continuous hα_pos hδ₁
  refine ⟨C, zero_lt_one.trans_le hC1, fun x {τ} hτ hdisj ↦ ?_⟩
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp
  · let ϕ := toFlow X hr
    have hIcc : ∀ u ∈ Icc 0 τ, ϕ u x ∉ Metric.ball p δ₁ := by
      have hcl := (show MapsTo (fun u : ℝ ↦ ϕ u x) (Ico 0 τ) (Metric.ball p δ₁)ᶜ from hdisj).closure
        (ϕ.continuous continuous_id continuous_const)
      rwa [closure_Ico hτ_pos.ne, Metric.isOpen_ball.isClosed_compl.closure_eq] at hcl
    have hcont_on : ContinuousOn (fun u : ℝ ↦ (α (ϕ u x))⁻¹) (Icc 0 τ) :=
      (α.contMDiff.continuous.comp (ϕ.continuous continuous_id continuous_const)).continuousOn.inv₀
        fun u hu ↦ (hα_pos (ϕ u x) fun hqp ↦ hIcc u hu (hqp ▸ Metric.mem_ball_self hδ₁)).ne'
    have hint : IntervalIntegrable (fun u : ℝ ↦ (α (ϕ u x))⁻¹) volume 0 τ :=
      (hcont_on.mono (by rw [uIcc_of_le hτ])).intervalIntegrable
    calc integralReparam ϕ α x τ
        ≤ ∫ _ in (0 : ℝ)..τ, C :=
          intervalIntegral.integral_mono_on hτ hint intervalIntegrable_const
            fun u hu ↦ hC_bound (ϕ u x) (hIcc u hu)
      _ = C * τ := by simp [mul_comm]

private lemma one_sub_empiricalThickeningAvg_eq {N : Type*} [PseudoMetricSpace N]
    (φ : Flow ℝ N) (p : N) (δ : ℝ) (x : N) {T : ℝ} (hT : 0 < T) :
    1 - empiricalThickeningAvg φ {p} δ x T =
      T⁻¹ * ∫ s in (0 : ℝ)..T, (openThickening ({p} : Set N) δ)ᶜ.indicator (1 : N → ℝ) (φ s x) := by
  let B : Set N := openThickening ({p} : Set N) δ
  have hcompl_eq : (fun s : ℝ ↦ Bᶜ.indicator (1 : N → ℝ) (φ s x)) =
      fun s : ℝ ↦ 1 - B.indicator (1 : N → ℝ) (φ s x) := by
    ext s; by_cases hs : φ s x ∈ B <;> simp [hs]
  rw [hcompl_eq, intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegrable_indicator_openThickening φ {p} δ x 0 T),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, mul_sub,
    inv_mul_cancel₀ hT.ne', empiricalThickeningAvg_def]

/-- Preservation of the singleton attracting center $\{p\}$ under positive scalar multiplication
$\alpha \bullet X$: if $\mathrm{Fix}(\varphi) = \{p\}$, $\{p\}$ is an attracting center for
$\varphi = \mathrm{toFlow}\;X\;hr$, $0 \le \alpha \le 1$, and $\alpha(q) = 0 \iff q = p$, then
$\{p\}$ is an attracting center for $\psi = \mathrm{toFlow}(\alpha \bullet X)\;hr$. -/
theorem isAttractingCenter_singleton_toFlow_smul
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r)
    (α : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯) {p : M}
    (hp : (toFlow X hr).stationarySet = {p}) (hattr : IsAttractingCenter (toFlow X hr) {p})
    (hα_Icc : ∀ q : M, 0 ≤ α q ∧ α q ≤ 1) (hα_zero : ∀ q : M, α q = 0 ↔ q = p) :
    IsAttractingCenter (toFlow (α • X) hr) {p} := by
  let ϕ := toFlow X hr
  let ψ := toFlow (α • X) hr
  have hα_pos : ∀ q : M, q ≠ p → 0 < α q := fun q hqp ↦
    lt_of_le_of_ne (hα_Icc q).1 fun h0 ↦ hqp ((hα_zero q).mp h0.symm)
  rw [isAttractingCenter_iff_forall_pos_tendsto]
  intro x δ hδ
  rcases eq_or_ne x p with rfl | hxp
  · have hp_stat : x ∈ ψ.stationarySet :=
      (stationarySet_toFlow_smul α X hr).symm ▸ Or.inl ((hα_zero x).mpr rfl)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have heq : (fun s : ℝ ↦ (Metric.ball x δ).indicator (1 : M → ℝ) (ψ s x)) = fun _ ↦ 1 := by
      ext s; rw [hp_stat s, indicator_of_mem (Metric.mem_ball_self hδ)]; rfl
    rw [empiricalThickeningAvg_def, openThickening_singleton, heq, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one, inv_mul_cancel₀ hT.ne']
  · have hx_nonstat : x ∉ ϕ.stationarySet := by rwa [hp, mem_singleton_iff]
    have hpos_orb : ∀ u : ℝ, 0 < α (ϕ u x) := fun u ↦ hα_pos (ϕ u x) fun hup ↦
      isInvariant_compl_stationarySet ϕ u hx_nonstat (by rwa [hp, mem_singleton_iff])
    have hle_orb : ∀ u : ℝ, α (ϕ u x) ≤ 1 := fun u ↦ (hα_Icc (ϕ u x)).2
    have hα_cont : Continuous α := α.contMDiff.continuous
    let θ : ℝ → ℝ := integralReparam ϕ α x
    let e : ℝ ≃o ℝ := (strictMono_integralReparam hα_cont hpos_orb).orderIsoOfSurjective _
      (surjective_integralReparam hα_cont hpos_orb hle_orb)
    let σ : ℝ → ℝ := e.symm
    have hσ0 : σ 0 = 0 := e.symm_apply_eq.mpr (integralReparam_zero ϕ α x).symm
    have hσ_atTop : Tendsto σ atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
      ⟨θ b, fun T hT ↦ (e.symm_apply_apply b).symm.trans_le (e.symm.monotone hT)⟩
    obtain ⟨C, _, hC_bound⟩ := exists_inv_upper_bound_compl_ball hα_cont hα_pos hδ
    let B : Set M := openThickening ({p} : Set M) δ
    let Eset : Set M := Bᶜ
    have hEset_mem : ∀ {q : M}, q ∈ Eset → q ∉ Metric.ball p δ := by
      simp [Eset, B, openThickening_singleton]
    have hbound : ∀ T : ℝ, 0 < T →
        1 - empiricalThickeningAvg ψ {p} δ x T ≤
          C * (1 - empiricalThickeningAvg ϕ {p} δ x (σ T)) := by
      intro T hT
      let U : ℝ := σ T
      have hU_pos : 0 < U := by have hlt : σ 0 < U := e.symm.strictMono hT; rwa [hσ0] at hlt
      have hU_le_T : U ≤ T := (self_le_integralReparam_of_nonneg hα_cont hpos_orb hle_orb
        hU_pos.le).trans_eq (e.apply_symm_apply T)
      let g : ℝ → ℝ := fun s ↦ Eset.indicator (1 : M → ℝ) (ψ s x)
      have hjac := MeasureTheory.integral_Icc_deriv_smul_of_deriv_nonneg (g := g)
        (continuous_integralReparam_apply hα_cont hpos_orb).continuousOn
        (fun u _ ↦ hasDerivAt_integralReparam hα_cont hpos_orb u)
        (fun u _ ↦ inv_nonneg.mpr (hpos_orb u).le) hU_pos.le
      have hθU : integralReparam ϕ α x U = T := e.apply_symm_apply T
      rw [integralReparam_zero ϕ α x, hθU] at hjac
      have hint_ψ_eq : (∫ s in (0 : ℝ)..T, g s) =
          ∫ u in Icc 0 U, (α (ϕ u x))⁻¹ * Eset.indicator (1 : M → ℝ) (ϕ u x) := by
        rw [intervalIntegral.integral_of_le hT.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← hjac]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
        dsimp only [g, ψ, θ, ϕ]
        rw [smul_eq_mul, toFlow_smul_integralReparam α X hr hpos_orb hle_orb u]
      have hind_ϕ_int :
          IntegrableOn (fun u : ℝ ↦ Eset.indicator (1 : M → ℝ) (ϕ u x)) (Icc 0 U) := by
        have h1 :
            IntervalIntegrable (fun u : ℝ ↦ Eset.indicator (1 : M → ℝ) (ϕ u x)) volume 0 U := by
          have heq : (fun u : ℝ ↦ Eset.indicator (1 : M → ℝ) (ϕ u x)) =
              fun u : ℝ ↦ 1 - B.indicator (1 : M → ℝ) (ϕ u x) := by
            ext u; by_cases hu : ϕ u x ∈ B <;> simp [Eset, hu]
          exact heq ▸ intervalIntegrable_const.sub
            (intervalIntegrable_indicator_openThickening ϕ {p} δ x 0 U)
        rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hU_pos.le] at h1
      have hprod_int : IntegrableOn
          (fun u : ℝ ↦ (α (ϕ u x))⁻¹ * Eset.indicator (1 : M → ℝ) (ϕ u x)) (Icc 0 U) := by
        have hinv_cont : Continuous (fun u : ℝ ↦ (α (ϕ u x))⁻¹) :=
          (hα_cont.comp (ϕ.continuous continuous_id continuous_const)).inv₀ fun u ↦ (hpos_orb u).ne'
        have hpre_meas : MeasurableSet ((fun u : ℝ ↦ ϕ u x) ⁻¹' Eset) :=
          ((isOpen_openThickening ({p} : Set M) δ).isClosed_compl.preimage
            (ϕ.continuous continuous_id continuous_const)).measurableSet
        have heq_ind : (fun u : ℝ ↦ (α (ϕ u x))⁻¹ * Eset.indicator (1 : M → ℝ) (ϕ u x)) =
            ((fun u : ℝ ↦ ϕ u x) ⁻¹' Eset).indicator (fun u ↦ (α (ϕ u x))⁻¹) := by
          ext u; by_cases hu : ϕ u x ∈ Eset <;> simp [hu]
        exact heq_ind ▸ hinv_cont.continuousOn.integrableOn_Icc.indicator hpre_meas
      have hint_le : (∫ s in (0 : ℝ)..T, g s) ≤
          C * ∫ u in (0 : ℝ)..U, Eset.indicator (1 : M → ℝ) (ϕ u x) := by
        rw [hint_ψ_eq, intervalIntegral.integral_of_le hU_pos.le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_mono_on hprod_int (hind_ϕ_int.const_mul C)
          measurableSet_Icc fun u _ ↦ ?_
        by_cases hu : ϕ u x ∈ Eset
        · simp only [hu, indicator_of_mem, Pi.one_apply, mul_one]
          exact hC_bound (ϕ u x) (hEset_mem hu)
        · simp [hu]
      have hint_ψ_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, g s :=
        intervalIntegral.integral_nonneg hT.le fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
      rw [one_sub_empiricalThickeningAvg_eq ψ p δ x hT,
        one_sub_empiricalThickeningAvg_eq ϕ p δ x hU_pos]
      calc T⁻¹ * ∫ s in (0 : ℝ)..T, g s
          ≤ U⁻¹ * ∫ s in (0 : ℝ)..T, g s :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hU_pos hU_le_T) hint_ψ_nonneg
        _ ≤ U⁻¹ * (C * ∫ u in (0 : ℝ)..U, Eset.indicator (1 : M → ℝ) (ϕ u x)) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hU_pos.le)
        _ = C * (U⁻¹ * ∫ u in (0 : ℝ)..U, Eset.indicator (1 : M → ℝ) (ϕ u x)) := by ring
    have htend_ϕ : Tendsto (fun T : ℝ ↦ C * (1 - empiricalThickeningAvg ϕ {p} δ x (σ T)))
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun U : ℝ ↦ 1 - empiricalThickeningAvg ϕ {p} δ x U) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((isAttractingCenter_iff_forall_pos_tendsto.mp hattr) x hδ)
      simpa using (h2.comp hσ_atTop).const_mul C
    have htend_sub : Tendsto (fun T : ℝ ↦ 1 - empiricalThickeningAvg ψ {p} δ x T) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_ϕ
        (eventually_atTop.mpr ⟨0, fun T hT ↦ sub_nonneg.mpr
          (empiricalThickeningAvg_le_one ψ {p} δ x hT)⟩)
        (eventually_atTop.mpr ⟨1, fun T hT ↦ hbound T (zero_lt_one.trans_le hT)⟩)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend_sub

/-- On a compact Borel metric manifold $M$, if $\mathrm{Fix}(\mathrm{toFlow}\;X\;hr) = \{p\}$,
$\mathcal{M}_{\mathrm{erg},\mathrm{toFlow}\;X\;hr} = \{\delta_p\}$, $0 \le \alpha \le 1$, and
$\alpha(q) = 0 \iff q = p$, then $\{p\}$ is the minimal attracting center of `toFlow (α • X) hr`
and $\delta_p$ is its unique ergodic probability measure. -/
theorem isMinimalAttractingCenter_and_ergodicFlowMeasures_toFlow_smul
    [MeasurableSpace M] [BorelSpace M]
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (hr : 1 ≤ r)
    (α : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯) {p : M}
    (hp : (toFlow X hr).stationarySet = {p})
    (herg : ergodicFlowMeasures (toFlow X hr) = {Measure.dirac p})
    (hα_Icc : ∀ q : M, 0 ≤ α q ∧ α q ≤ 1) (hα_zero : ∀ q : M, α q = 0 ↔ q = p) :
    IsMinimalAttractingCenter (toFlow (α • X) hr) {p} ∧
      ergodicFlowMeasures (toFlow (α • X) hr) = {Measure.dirac p} :=
  ergodicFlowMeasures_eq_singleton_dirac_of_isAttractingCenter_singleton
    ((stationarySet_toFlow_smul α X hr).symm ▸ Or.inl ((hα_zero p).mpr rfl))
    (isAttractingCenter_singleton_toFlow_smul X hr α hp
      (isAttractingCenter_singleton_of_ergodicFlowMeasures_eq_singleton_dirac herg).2
      hα_Icc hα_zero)

/-- Preservation of `chaoticStatTrivialSet` ($\mathcal{T}^r(M)$) under positive scalar
multiplication vanishing exclusively at the unique stationary point $p$ of $X$. -/
theorem mem_chaoticStatTrivialSet_smul [MeasurableSpace M] [BorelSpace M]
    {X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯} (hr : 1 ≤ r)
    (hX : X ∈ chaoticStatTrivialSet hr) (α : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯) {p : M}
    (hp : (toFlow X hr).stationarySet = {p})
    (hα_Icc : ∀ q : M, 0 ≤ α q ∧ α q ≤ 1) (hα_zero : ∀ q : M, α q = 0 ↔ q = p) :
    α • X ∈ chaoticStatTrivialSet hr := by
  rcases hX with ⟨hdense, p', hp', herg'⟩
  obtain rfl : p' = p := singleton_eq_singleton_iff.mp (hp'.symm.trans hp)
  have hα_compl : ∀ q ∉ (toFlow X hr).stationarySet, 0 < α q ∧ α q ≤ 1 := fun q hq ↦ by
    rw [hp, mem_singleton_iff] at hq
    exact ⟨lt_of_le_of_ne (hα_Icc q).1 fun h0 ↦ hq ((hα_zero q).mp h0.symm), (hα_Icc q).2⟩
  refine ⟨exists_dense_orbit_toFlow_smul_of_pos_on_compl α X hr hα_compl hdense, p', ?_,
    (isMinimalAttractingCenter_and_ergodicFlowMeasures_toFlow_smul X hr α hp herg'
      hα_Icc hα_zero).2⟩
  rw [stationarySet_toFlow_smul, hp]; ext q; simp [hα_zero q]

end CompactManifoldTimeChange
end AttractingCenterTimeChange

/-! ### 5. Connected infinite-dimensional subsets $\mathcal{A}(X) \subseteq \mathcal{T}^r(M)$ -/

section ConnectedInfiniteDimFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- The convex scalar-multiplier cone inside $\mathcal{A}_1(X)$: all $C^r$ vector fields
$\alpha \bullet X$ where $0 \le \alpha \le \alpha_{2(k+1)}$ for some $k$ and
$\alpha(q) = 0 \iff q = p$. -/
def dominatedMultiplierFamily {r : ℕ∞} (p : M)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Set Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  {Y | ∃ α : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯, (∀ q : M, 0 ≤ α q) ∧
    (∃ k : ℕ, ∀ q : M, α q ≤ evenPowMultiplier I p k q) ∧ (∀ q : M, α q = 0 ↔ q = p) ∧ Y = α • X}

lemma dominatedMultiplierFamily_def {r : ℕ∞} (p : M)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    dominatedMultiplierFamily p X =
      {Y | ∃ α : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯, (∀ q : M, 0 ≤ α q) ∧
        (∃ k : ℕ, ∀ q : M, α q ≤ evenPowMultiplier I p k q) ∧
        (∀ q : M, α q = 0 ↔ q = p) ∧ Y = α • X} := by rfl

@[simp, grind =]
lemma mem_dominatedMultiplierFamily_iff {r : ℕ∞} {p : M}
    {X Y : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯} :
    Y ∈ dominatedMultiplierFamily p X ↔
      ∃ α : C^(r : ℕ∞ω)⟮I, M; 𝓘(ℝ), ℝ⟯, (∀ q : M, 0 ≤ α q) ∧
        (∃ k : ℕ, ∀ q : M, α q ≤ evenPowMultiplier I p k q) ∧
        (∀ q : M, α q = 0 ↔ q = p) ∧ Y = α • X := by rfl

/-- The connected infinite-dimensional family
$\mathcal{A}(X) := \mathrm{conv}\{Y_{2(k+1)} \mid k \in \mathbb{N}\}$. -/
def connectedChaoticFamily {r : ℕ∞} (p : M)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Set Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  convexHull ℝ (Set.range (evenPowVectorField p X))

lemma connectedChaoticFamily_def {r : ℕ∞} (p : M)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    connectedChaoticFamily p X = convexHull ℝ (Set.range (evenPowVectorField p X)) := by rfl

/-- Every $Y_{2(k+1)}$ belongs to `dominatedMultiplierFamily p X`. -/
theorem evenPowVectorField_mem_dominatedMultiplierFamily {r : ℕ∞} (p : M)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    evenPowVectorField p X k ∈ dominatedMultiplierFamily p X :=
  ⟨restrictSmoothFun r (evenPowMultiplier I p k), fun q ↦ evenPowMultiplier_nonneg p k q,
    ⟨k, fun _ ↦ le_rfl⟩, fun _ ↦ evenPowMultiplier_eq_zero_iff, rfl⟩

/-- Every $Y_{2(k+1)}$ belongs to `connectedChaoticFamily p X`. -/
theorem evenPowVectorField_mem_connectedChaoticFamily {r : ℕ∞} (p : M)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    evenPowVectorField p X k ∈ connectedChaoticFamily p X :=
  subset_convexHull ℝ _ ⟨k, rfl⟩

/-- `dominatedMultiplierFamily p X` is convex over $\mathbb{R}$. -/
theorem convex_dominatedMultiplierFamily {r : ℕ∞} (p : M)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Convex ℝ (dominatedMultiplierFamily p X) := by
  rintro _ ⟨α₁, h0₁, ⟨k₁, hk₁⟩, hz₁, rfl⟩ _ ⟨α₂, h0₂, ⟨k₂, hk₂⟩, hz₂, rfl⟩ a b ha hb hab
  refine ⟨a • α₁ + b • α₂, fun q ↦ add_nonneg (mul_nonneg ha (h0₁ q)) (mul_nonneg hb (h0₂ q)),
    ⟨0, fun q ↦ ?_⟩, fun q ↦ ?_, by rw [add_smul, smul_assoc, smul_assoc]⟩
  · have h1 := (hk₁ q).trans (evenPowMultiplier_anti (Nat.zero_le k₁) p q)
    have h2 := (hk₂ q).trans (evenPowMultiplier_anti (Nat.zero_le k₂) p q)
    calc (a • α₁ + b • α₂) q = a * α₁ q + b * α₂ q := rfl
      _ ≤ a * evenPowMultiplier I p 0 q + b * evenPowMultiplier I p 0 q :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = evenPowMultiplier I p 0 q := by rw [← add_mul, hab, one_mul]
  · change a * α₁ q + b * α₂ q = 0 ↔ q = p
    refine ⟨fun hsum ↦ ?_, fun hqp ↦ by rw [(hz₁ q).mpr hqp, (hz₂ q).mpr hqp]; ring⟩
    rcases lt_or_eq_of_le ha with ha_pos | rfl
    · have hterm1 : a * α₁ q = 0 :=
        le_antisymm (by linarith [mul_nonneg hb (h0₂ q)]) (mul_nonneg ha_pos.le (h0₁ q))
      exact (hz₁ q).mp ((mul_eq_zero.mp hterm1).resolve_left ha_pos.ne')
    · obtain rfl : b = 1 := by linarith
      exact (hz₂ q).mp (by simpa using hsum)

/-- `connectedChaoticFamily p X` is contained in `dominatedMultiplierFamily p X`. -/
theorem connectedChaoticFamily_subset_dominatedMultiplierFamily {r : ℕ∞} (p : M)
    (X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    connectedChaoticFamily p X ⊆ dominatedMultiplierFamily p X :=
  convexHull_min (range_subset_iff.mpr (evenPowVectorField_mem_dominatedMultiplierFamily p X))
    (convex_dominatedMultiplierFamily p X)

section CompactRiemannianFamily

variable [CompactSpace M]

private lemma exists_quadratic_norm_bound_of_mem_dominatedMultiplierFamily {r : ℕ∞} {p : M}
    {X Y : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hY : Y ∈ dominatedMultiplierFamily p X) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ q : M, ‖Y q‖ ≤ C₀ * (dist p q) ^ 2 := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rcases hY with ⟨α, hα0, ⟨k, hk⟩, _, rfl⟩
  obtain ⟨K, hK⟩ := isCompact_univ.bddAbove_image
    ((TauCeti.continuous_norm_bundle E (fun z : M ↦ TangentSpace I z)).comp
      X.contMDiff.continuous).continuousOn
  have hr₀ : 0 < normalCoordRadius I p := normalCoordRadius_pos (I := I) p
  let C₀ : ℝ := max K 1 * (4 / (normalCoordRadius I p) ^ 2)
  refine ⟨C₀, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right K 1)) (by positivity), fun q ↦ ?_⟩
  rw [ContMDiffSection.smul_apply, norm_smul, Real.norm_of_nonneg (hα0 q)]
  calc α q * ‖X q‖
      ≤ ((4 / (normalCoordRadius I p) ^ 2) * (dist p q) ^ 2) * max K 1 :=
        mul_le_mul ((hk q).trans (evenPowMultiplier_le_quadratic p k q))
          ((hK ⟨q, mem_univ q, rfl⟩).trans (le_max_left K 1)) (norm_nonneg _) (by positivity)
    _ = C₀ * (dist p q) ^ 2 := by ring

/-- Every $Y \in \mathrm{dominatedMultiplierFamily}\;p\;X$ satisfies the hitting-time lower bound
$> 2$ across concentric metric spheres around $p$. -/
theorem exists_inner_radius_frontier_hitting_time_gt_two_of_mem_dominatedMultiplierFamily
    {r : ℕ∞} (hr : 1 ≤ r) {p : M}
    {X Y : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hY : Y ∈ dominatedMultiplierFamily p X) {δ₂ : ℝ} (hδ₂ : 0 < δ₂) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < δ₂ ∧
      ∀ x ∈ frontier (Metric.ball p δ₁), ∀ s : ℝ, 0 ≤ s →
        toFlow Y hr s x ∈ frontier (Metric.ball p δ₂) → 2 < s := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_quadratic_norm_bound_of_mem_dominatedMultiplierFamily hY
  exact exists_inner_radius_frontier_hitting_time_gt_two_of_norm_le_sq Y hr p hC₀ hbound hδ₂

/-- Every $Y \in \mathcal{A}(X)$ (`connectedChaoticFamily p X`) satisfies the hitting-time lower
bound $> 2$ across concentric metric spheres around $p$. -/
theorem exists_inner_radius_frontier_hitting_time_gt_two_of_mem_connectedChaoticFamily
    {r : ℕ∞} (hr : 1 ≤ r) {p : M}
    {X Y : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hY : Y ∈ connectedChaoticFamily p X) {δ₂ : ℝ} (hδ₂ : 0 < δ₂) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < δ₂ ∧
      ∀ x ∈ frontier (Metric.ball p δ₁), ∀ s : ℝ, 0 ≤ s →
        toFlow Y hr s x ∈ frontier (Metric.ball p δ₂) → 2 < s :=
  exists_inner_radius_frontier_hitting_time_gt_two_of_mem_dominatedMultiplierFamily hr
    (connectedChaoticFamily_subset_dominatedMultiplierFamily p X hY) hδ₂

/-- For every $Y \in \mathrm{dominatedMultiplierFamily}\;p\;X$, $\{p\}$ is an attracting center of
`toFlow Y hr` whenever $\mathrm{Fix}(\mathrm{toFlow}\;X\;hr) = \{p\}$ and $\{p\}$ is an attracting
center of `toFlow X hr`. -/
theorem isAttractingCenter_singleton_of_mem_dominatedMultiplierFamily {r : ℕ∞} (hr : 1 ≤ r)
    {p : M} {X Y : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hp : (toFlow X hr).stationarySet = {p}) (hattr : IsAttractingCenter (toFlow X hr) {p})
    (hY : Y ∈ dominatedMultiplierFamily p X) :
    IsAttractingCenter (toFlow Y hr) {p} := by
  rcases hY with ⟨α, hα0, ⟨k, hk⟩, hz, rfl⟩
  exact isAttractingCenter_singleton_toFlow_smul X hr α hp hattr
    (fun q ↦ ⟨hα0 q, (hk q).trans (evenPowMultiplier_le_one p k q)⟩) hz

/-- For every $Y \in \mathcal{A}(X)$ (`connectedChaoticFamily p X`), $\{p\}$ is an attracting
center of `toFlow Y hr` when $\mathrm{Fix}(\mathrm{toFlow}\;X\;hr) = \{p\}$ and $\{p\}$ is an
attracting center of `toFlow X hr`. -/
theorem isAttractingCenter_singleton_of_mem_connectedChaoticFamily {r : ℕ∞} (hr : 1 ≤ r)
    {p : M} {X Y : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hp : (toFlow X hr).stationarySet = {p}) (hattr : IsAttractingCenter (toFlow X hr) {p})
    (hY : Y ∈ connectedChaoticFamily p X) :
    IsAttractingCenter (toFlow Y hr) {p} :=
  isAttractingCenter_singleton_of_mem_dominatedMultiplierFamily hr hp hattr
    (connectedChaoticFamily_subset_dominatedMultiplierFamily p X hY)

/-- `dominatedMultiplierFamily p X` is contained in `chaoticStatTrivialSet hr` ($\mathcal{T}^r(M)$)
when $X \in \mathcal{T}^r(M)$ has unique stationary point $p$. -/
theorem dominatedMultiplierFamily_subset_chaoticStatTrivialSet [MeasurableSpace M] [BorelSpace M]
    {r : ℕ∞} (hr : 1 ≤ r) {p : M}
    {X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : X ∈ chaoticStatTrivialSet hr) (hp : (toFlow X hr).stationarySet = {p}) :
    dominatedMultiplierFamily p X ⊆ chaoticStatTrivialSet hr := by
  rintro Y ⟨α, hα0, ⟨k, hk⟩, hz, rfl⟩
  exact mem_chaoticStatTrivialSet_smul hr hX α hp
    (fun q ↦ ⟨hα0 q, (hk q).trans (evenPowMultiplier_le_one p k q)⟩) hz

/-- `connectedChaoticFamily p X` is contained in `chaoticStatTrivialSet hr` ($\mathcal{T}^r(M)$)
when $X \in \mathcal{T}^r(M)$ has unique stationary point $p$. -/
theorem connectedChaoticFamily_subset_chaoticStatTrivialSet [MeasurableSpace M] [BorelSpace M]
    {r : ℕ∞} (hr : 1 ≤ r) {p : M}
    {X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : X ∈ chaoticStatTrivialSet hr) (hp : (toFlow X hr).stationarySet = {p}) :
    connectedChaoticFamily p X ⊆ chaoticStatTrivialSet hr :=
  (connectedChaoticFamily_subset_dominatedMultiplierFamily p X).trans
    (dominatedMultiplierFamily_subset_chaoticStatTrivialSet hr hX hp)

/-- Under `canonicalTopology`, when $\dim E \ge 1$ and
$\mathrm{Fix}(\mathrm{toFlow}\;X\;hr) = \{p\}$, `connectedChaoticFamily p X` is connected, has
covering dimension $\top$, and spans an infinite-dimensional real subspace. -/
theorem isConnected_and_coveringDim_eq_top_connectedChaoticFamily {r : ℕ∞} (hr : 1 ≤ r)
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M}
    {X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hp : (toFlow X hr).stationarySet = {p}) :
    let _ := canonicalTopology (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (r : ℕ∞ω))
    IsConnected (connectedChaoticFamily p X) ∧
      coveringDim ↥(connectedChaoticFamily p X) = ⊤ ∧
      ¬ FiniteDimensional ℝ (Submodule.span ℝ (connectedChaoticFamily p X)) := by
  let _ := canonicalTopology (I := I) (F := E) (V := (TangentSpace I : M → Type _))
    (n := (r : ℕ∞ω))
  have _ : IsTopologicalAddGroup Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    isTopologicalAddGroup_canonicalTopology
  have _ : ContinuousSMul ℝ Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    continuousSMul_canonicalTopology
  have _ : T2Space Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    t2Space_canonicalTopology
  rw [connectedChaoticFamily_def]
  exact isConnected_and_coveringDim_eq_top_convexHull_of_linearIndependent
    ⟨evenPowVectorField p X, linearIndependent_evenPowVectorField hr hdim hp,
      fun k ↦ mem_range_self k⟩

/-- Under `canonicalTopology`, `dominatedMultiplierFamily p X` is also connected, has covering
dimension $\top$, and spans an infinite-dimensional real subspace when $\dim E \ge 1$ and
$\mathrm{Fix}(\mathrm{toFlow}\;X\;hr) = \{p\}$. -/
theorem isConnected_and_coveringDim_eq_top_dominatedMultiplierFamily {r : ℕ∞} (hr : 1 ≤ r)
    (hdim : 1 ≤ Module.finrank ℝ E) {p : M}
    {X : Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hp : (toFlow X hr).stationarySet = {p}) :
    let _ := canonicalTopology (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (r : ℕ∞ω))
    IsConnected (dominatedMultiplierFamily p X) ∧
      coveringDim ↥(dominatedMultiplierFamily p X) = ⊤ ∧
      ¬ FiniteDimensional ℝ (Submodule.span ℝ (dominatedMultiplierFamily p X)) := by
  let _ := canonicalTopology (I := I) (F := E) (V := (TangentSpace I : M → Type _))
    (n := (r : ℕ∞ω))
  have _ : IsTopologicalAddGroup Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    isTopologicalAddGroup_canonicalTopology
  have _ : ContinuousSMul ℝ Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    continuousSMul_canonicalTopology
  have _ : T2Space Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    t2Space_canonicalTopology
  have heq : convexHull ℝ (dominatedMultiplierFamily p X) = dominatedMultiplierFamily p X :=
    (convex_dominatedMultiplierFamily p X).convexHull_eq
  have hmain := isConnected_and_coveringDim_eq_top_convexHull_of_linearIndependent
    (S := dominatedMultiplierFamily p X)
    ⟨evenPowVectorField p X, linearIndependent_evenPowVectorField hr hdim hp,
      evenPowVectorField_mem_dominatedMultiplierFamily p X⟩
  rwa [heq] at hmain

/-- Complete Step 2 theorem for $C^\infty$ chaotic statistically trivial vector fields: given any
$C^\infty$ vector field $X$ on a compact boundaryless smooth Riemannian manifold $M$ of positive
dimension $\dim E \ge 1$ whose flow is topologically chaotic and statistically trivial, for every
$r \in \mathbb{N}_\infty$ with $1 \le r$ there exists $\mathcal{A} \subseteq \mathcal{T}^r(M)$
that is connected under `canonicalTopology`, has covering dimension $\top$, and spans an
infinite-dimensional real subspace. -/
theorem exists_connected_infiniteDim_chaoticStatTrivial_of_smooth
    [MeasurableSpace M] [BorelSpace M] (hdim : 1 ≤ Module.finrank ℝ E)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : IsTopChaoticStatTrivial (toFlow X (le_top : (1 : ℕ∞) ≤ ⊤)))
    {r : ℕ∞} (hr : 1 ≤ r) :
    let _ := canonicalTopology (I := I) (F := E) (V := (TangentSpace I : M → Type _))
      (n := (r : ℕ∞ω))
    ∃ 𝒜 : Set Cₛ^(r : ℕ∞ω)⟮I; E, (TangentSpace I : M → Type _)⟯,
      𝒜 ⊆ chaoticStatTrivialSet hr ∧ IsConnected 𝒜 ∧
      coveringDim ↥𝒜 = ⊤ ∧ ¬ FiniteDimensional ℝ (Submodule.span ℝ 𝒜) := by
  let _ := canonicalTopology (I := I) (F := E) (V := (TangentSpace I : M → Type _))
    (n := (r : ℕ∞ω))
  let Xr := restrictVectorField (le_top : r ≤ ⊤) X
  have hXr : Xr ∈ chaoticStatTrivialSet hr :=
    mem_chaoticStatTrivialSet_restrictVectorField hr (le_top : r ≤ ⊤) hX
  rcases hXr with ⟨hdense, p, hp, herg⟩
  obtain ⟨hconn, hdim_top, hnfin⟩ :=
    isConnected_and_coveringDim_eq_top_connectedChaoticFamily hr hdim hp
  exact ⟨connectedChaoticFamily p Xr,
    connectedChaoticFamily_subset_chaoticStatTrivialSet hr ⟨hdense, p, hp, herg⟩ hp,
    hconn, hdim_top, hnfin⟩

end CompactRiemannianFamily
end ConnectedInfiniteDimFamily

end Papers.arxiv_2408_00285

end
