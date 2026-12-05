/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Ouyang, Jane Ye, Binbin Zhang, "New
   Second-Order Optimality Conditions for Directional Optimality of a General Set-Constrained
   Optimization Problem", arXiv:2404.17696, https://arxiv.org/abs/2404.17696, DOI:
   https://doi.org/10.1137/24m1657493. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17696.Defs

import PaperLib.Optimization.Minimax.SionMinimax
import PaperLib.Optimization.TrustRegion.ProjectedGradient
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Papers.arxiv_2404_17696.AbstractOptimality
import Papers.arxiv_2404_17696.DirMSCQOfFOSCMS
import Papers.arxiv_2404_17696.NecessaryConditions
import Papers.arxiv_2404_17696.SecondOrderGeometry
import Papers.arxiv_2404_17696.SecondOrderSubregularity

/-!
# Directional Clarke Multiplier Duality and Nondegenerate Optimality Conditions

Formalizes Section 4 directional Clarke multiplier duality and nondegenerate second-order
necessary optimality conditions of Ouyang, Ye, and Zhang (`arXiv:2404.17696`, lines 871–953).
All proofs use standard Lean axioms only, deriving finite-dimensional conic duality and
Sion minimax steps from first principles.

## Main declarations

- `Papers.arxiv_2404_17696.dirMMultiplierSet_subset_dirClarkeMultiplierSet`,
  `Papers.arxiv_2404_17696.isClosed_dirMMultiplierSet`,
  `Papers.arxiv_2404_17696.isClosed_dirClarkeMultiplierSet`,
  `Papers.arxiv_2404_17696.convex_dirClarkeMultiplierSet`,
  `Papers.arxiv_2404_17696.isCompact_dirClarkeMultiplierSet_of_hasDirRCQ`:
  structural properties of the directional M- and Clarke multiplier sets, including compactness
  of $\Lambda^c(\bar x; d)$ under DirRCQ.
- `Papers.arxiv_2404_17696.dirClarkeMultiplier_tfae`: equivalence of primal asymptotic
  second-order optimality, pointwise directional Clarke multiplier duality, and convex-subset
  support-function duality under DirRCQ.
- `Papers.arxiv_2404_17696.second_order_necessary_dirClarke_asymp`,
  `Papers.arxiv_2404_17696.second_order_necessary_dirClarke_tangent`:
  asymptotic and parabolic second-order necessary conditions with directional Clarke multipliers.
- `dirMMultiplierSet_eq_dirClarkeMultiplierSet_singleton_of_hasDirNondegeneracy`:
  uniqueness and coincidence $\Lambda(\bar x; d) = \Lambda^c(\bar x; d) = \{\lambda\}$ under
  directional nondegeneracy.
- `Papers.arxiv_2404_17696.second_order_necessary_nondegenerate`: sharper second-order
  necessary conditions for the unique multiplier under directional nondegeneracy.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.17696`, §4, lines 871–953):
- Lines 871–877, `[ye22, Lemma 6]`: `isClosed_dirClarkeMultiplierSet`,
  `convex_dirClarkeMultiplierSet`, `isCompact_dirClarkeMultiplierSet_of_hasDirRCQ`.
- Proposition 4.9: `dirClarkeMultiplier_tfae` (omitting the unused blanket
  minimality hypotheses `hf`, `hmin`, `hgrad`, which are used only in the corollaries).
- Corollary 4.10: `second_order_necessary_dirClarke_asymp`,
  `second_order_necessary_dirClarke_tangent`.
- Line 940, `[ye22, Lemma 7]`:
  `dirMMultiplierSet_eq_dirClarkeMultiplierSet_singleton_of_hasDirNondegeneracy`.
- Corollary 4.11: `second_order_necessary_nondegenerate`.
-/

public section

open Filter Set VariationalAnalysis Optimization
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2404_17696

/-! ### Structural Properties of Directional Multiplier Sets -/

section MultiplierStructure

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Every directional M-multiplier is a directional Clarke multiplier:
$\Lambda(\bar x; d) \subseteq \Lambda^c(\bar x; d)$. -/
theorem dirMMultiplierSet_subset_dirClarkeMultiplierSet
    (f : E → ℝ) (g : E → F) (K : Set F) (xBar d : E) :
    dirMMultiplierSet f g K xBar d ⊆ dirClarkeMultiplierSet f g K xBar d := fun _ hlam ↦
  let ⟨hmem, hstat⟩ := mem_dirMMultiplierSet_iff.1 hlam
  mem_dirClarkeMultiplierSet_iff.2
    ⟨dirLimitingNormalCone_subset_dirClarkeNormalCone K (g xBar) (fderiv ℝ g xBar d) hmem, hstat⟩

/-- The directional M-multiplier set $\Lambda(\bar x; d)$ is closed. -/
theorem isClosed_dirMMultiplierSet (f : E → ℝ) (g : E → F) (K : Set F) (xBar d : E) :
    IsClosed (dirMMultiplierSet f g K xBar d) := by
  have hEq : dirMMultiplierSet f g K xBar d =
      dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d) ∩
      (fun lam : F ↦ gradient f xBar + (fderiv ℝ g xBar).adjoint lam) ⁻¹' {0} := by
    ext lam; simp [mem_dirMMultiplierSet_iff]
  rw [hEq]
  exact (isClosed_dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d)).inter
    (isClosed_singleton.preimage (continuous_const.add (fderiv ℝ g xBar).adjoint.continuous))

/-- The directional Clarke multiplier set $\Lambda^c(\bar x; d)$ is closed. -/
theorem isClosed_dirClarkeMultiplierSet (f : E → ℝ) (g : E → F) (K : Set F) (xBar d : E) :
    IsClosed (dirClarkeMultiplierSet f g K xBar d) := by
  have hEq : dirClarkeMultiplierSet f g K xBar d =
      dirClarkeNormalCone K (g xBar) (fderiv ℝ g xBar d) ∩
      (fun lam : F ↦ gradient f xBar + (fderiv ℝ g xBar).adjoint lam) ⁻¹' {0} := by
    ext lam; simp [mem_dirClarkeMultiplierSet_iff]
  rw [hEq]
  exact (isClosed_dirClarkeNormalCone K (g xBar) (fderiv ℝ g xBar d)).inter
    (isClosed_singleton.preimage (continuous_const.add (fderiv ℝ g xBar).adjoint.continuous))

/-- The directional Clarke multiplier set $\Lambda^c(\bar x; d)$ is convex. -/
theorem convex_dirClarkeMultiplierSet (f : E → ℝ) (g : E → F) (K : Set F) (xBar d : E) :
    Convex ℝ (dirClarkeMultiplierSet f g K xBar d) := by
  intro lam₁ h₁ lam₂ h₂ a b ha hb hab
  obtain ⟨hN₁, hS₁⟩ := mem_dirClarkeMultiplierSet_iff.1 h₁
  obtain ⟨hN₂, hS₂⟩ := mem_dirClarkeMultiplierSet_iff.1 h₂
  refine mem_dirClarkeMultiplierSet_iff.2
    ⟨convex_dirClarkeNormalCone K (g xBar) (fderiv ℝ g xBar d) hN₁ hN₂ ha hb hab, ?_⟩
  rw [map_add, map_smul, map_smul]
  calc gradient f xBar + (a • (fderiv ℝ g xBar).adjoint lam₁ +
          b • (fderiv ℝ g xBar).adjoint lam₂)
      = a • (gradient f xBar + (fderiv ℝ g xBar).adjoint lam₁) +
          b • (gradient f xBar + (fderiv ℝ g xBar).adjoint lam₂) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    _ = 0 := by rw [hS₁, hS₂, smul_zero, smul_zero, add_zero]

/-- Under directional Robinson's constraint qualification (`HasDirRCQ`), the directional Clarke
multiplier set $\Lambda^c(\bar x; d)$ is compact. -/
theorem isCompact_dirClarkeMultiplierSet_of_hasDirRCQ
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hrcq : HasDirRCQ g K xBar d) :
    IsCompact (dirClarkeMultiplierSet f g K xBar d) := by
  refine Metric.isCompact_iff_isClosed_bounded.2
    ⟨isClosed_dirClarkeMultiplierSet f g K xBar d, ?_⟩
  by_contra hunb
  rw [Metric.isBounded_iff_subset_closedBall (0 : F)] at hunb
  push Not at hunb
  have hex : ∀ n : ℕ, ∃ lam ∈ dirClarkeMultiplierSet f g K xBar d,
      ((n : ℝ) + 1) < ‖lam‖ := fun n ↦ by
    obtain ⟨lam, hlam, hnot⟩ := Set.not_subset.1 (hunb ((n : ℝ) + 1))
    exact ⟨lam, hlam, by simpa [Metric.mem_closedBall, dist_zero_right] using hnot⟩
  choose lam hlam_mem hlam_gt using hex
  have hnorm_pos : ∀ n, 0 < ‖lam n‖ := fun n ↦ lt_trans (by positivity) (hlam_gt n)
  let u : ℕ → F := fun n ↦ ‖lam n‖⁻¹ • lam n
  have hu_sph : ∀ n, u n ∈ Metric.sphere (0 : F) 1 := fun n ↦ by
    simp [u, norm_smul, inv_mul_cancel₀ (hnorm_pos n).ne']
  obtain ⟨uBar, huBar_sph, φ, hφ, hu_lim⟩ := (isCompact_sphere (0 : F) 1).tendsto_subseq hu_sph
  have huBar_cone : uBar ∈ dirClarkeNormalCone K (g xBar) (fderiv ℝ g xBar d) :=
    (isClosed_dirClarkeNormalCone K (g xBar) (fderiv ℝ g xBar d)).mem_of_tendsto hu_lim
      (Eventually.of_forall fun m ↦ smul_mem_dirClarkeNormalCone
        (inv_nonneg.2 (hnorm_pos (φ m)).le) (mem_dirClarkeMultiplierSet_iff.1 (hlam_mem (φ m))).1)
  have hinv_lim : Tendsto (fun n : ℕ ↦ (‖lam n‖)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun n ↦ inv_nonneg.2 (hnorm_pos n).le)
      (fun n ↦ by rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) (hlam_gt n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hadj_lim_zero : Tendsto (fun n ↦ (fderiv ℝ g xBar).adjoint (u n)) atTop (𝓝 (0 : E)) := by
    have h1 : Tendsto (fun n ↦ (‖lam n‖)⁻¹ • (-gradient f xBar)) atTop
        (𝓝 ((0 : ℝ) • (-gradient f xBar))) := hinv_lim.smul tendsto_const_nhds
    rw [zero_smul] at h1
    refine h1.congr fun n ↦ ?_
    have hstat := eq_neg_of_add_eq_zero_right (mem_dirClarkeMultiplierSet_iff.1 (hlam_mem n)).2
    simp [u, map_smul, hstat]
  have hadj_zero : (fderiv ℝ g xBar).adjoint uBar = 0 :=
    tendsto_nhds_unique (((fderiv ℝ g xBar).adjoint.continuous.tendsto uBar).comp hu_lim)
      (hadj_lim_zero.comp hφ.tendsto_atTop)
  have huBar_zero : uBar = 0 := hasDirRCQ_iff.1 hrcq uBar hadj_zero huBar_cone
  rw [Metric.mem_sphere, dist_zero_right, huBar_zero, norm_zero] at huBar_sph
  norm_num at huBar_sph

end MultiplierStructure

/-! ### Conic Range-Subtraction Surjectivity and Slater Duality -/

section ConicDuality

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
private lemma mem_of_mem_posTangentConeAt_preimage
    {g : E → F} {K : Set F} {xBar d : E}
    (hg : ContinuousAt g xBar) (hK : IsClosed K) (hd : d ∈ posTangentConeAt (g ⁻¹' K) xBar) :
    g xBar ∈ K := by
  obtain ⟨t, dk, _, ht₀, hdk, hmem⟩ := mem_posTangentConeAt_iff_exists_seq_pos.1 hd
  have hx_lim : Tendsto (fun k ↦ xBar + t k • dk k) atTop (𝓝 xBar) := by
    simpa using (tendsto_const_nhds (x := xBar)).add (ht₀.smul hdk)
  exact hK.mem_of_tendsto (hg.tendsto.comp hx_lim) (Eventually.of_forall hmem)

omit [FiniteDimensional ℝ E] in
private lemma eq_zero_of_forall_inner_ge {a : E} {C : ℝ} (h : ∀ v : E, C ≤ ⟪a, v⟫_ℝ) : a = 0 := by
  by_contra ha
  have hpos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 ha)
  have h1 := h (-((|C| + 1) / ‖a‖ ^ 2) • a)
  rw [inner_smul_right, real_inner_self_eq_norm_sq,
    show -((|C| + 1) / ‖a‖ ^ 2) * ‖a‖ ^ 2 = -(|C| + 1) by field_simp [hpos.ne']] at h1
  linarith [neg_abs_le C]

private lemma smul_mem_dirClarkeTangentCone {K : Set F} (hK : IsClosed K) {yBar u z : F} {c : ℝ}
    (hc : 0 ≤ c) (hz : z ∈ dirClarkeTangentCone K yBar u) :
    c • z ∈ dirClarkeTangentCone K yBar u := by
  rw [dirClarkeTangentCone_eq_polarCone_dirLimitingNormalCone hK] at hz ⊢
  exact smul_mem_polarCone hc hz

private lemma add_mem_dirClarkeTangentCone {K : Set F} (hK : IsClosed K) {yBar u z₁ z₂ : F}
    (hz₁ : z₁ ∈ dirClarkeTangentCone K yBar u) (hz₂ : z₂ ∈ dirClarkeTangentCone K yBar u) :
    z₁ + z₂ ∈ dirClarkeTangentCone K yBar u := by
  rw [dirClarkeTangentCone_eq_polarCone_dirLimitingNormalCone hK] at hz₁ hz₂ ⊢
  exact add_mem_polarCone hz₁ hz₂

omit [FiniteDimensional ℝ F] in
private lemma sum_mem_convex_cone {ι : Type*} {S : Set F}
    (h0 : (0 : F) ∈ S) (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ S, c • x ∈ S)
    (s : Finset ι) {f : ι → F} {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hf : ∀ i ∈ s, f i ∈ S) :
    ∑ i ∈ s, c i • f i ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact hadd _ (hsmul _ (hc a (Finset.mem_insert_self a t)) _
        (hf a (Finset.mem_insert_self a t))) _
      (ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma exists_frame_ball_of_closure_eq_univ
    {S : Set F} (hS_dense : closure S = Set.univ) (hm : 0 < Module.finrank ℝ F) :
    ∃ (p : Fin (Module.finrank ℝ F) → F) (p_neg : F),
      (∀ i, p i ∈ S) ∧ p_neg ∈ S ∧
      ∀ w ∈ Metric.ball (0 : F) (1 / 4),
        ∃ c : Fin (Module.finrank ℝ F) → ℝ,
          (∀ i, 0 ≤ c i ∧ c i ≤ 2) ∧ w = p_neg + ∑ i, c i • p i := by
  let m := Module.finrank ℝ F
  let b : OrthonormalBasis (Fin m) ℝ F := stdOrthonormalBasis ℝ F
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hp_ex : ∀ i : Fin m, ∃ q ∈ S, ‖q - b i‖ < 1 / (2 * (m : ℝ)) := fun i ↦ by
    obtain ⟨q, hq, hdist⟩ := Metric.mem_closure_iff.1 (hS_dense ▸ Set.mem_univ (b i))
      (1 / (2 * (m : ℝ))) (by positivity)
    exact ⟨q, hq, by simpa [dist_eq_norm'] using hdist⟩
  choose p hpS hp_close using hp_ex
  let A : F →ₗ[ℝ] F :=
    { toFun := fun x ↦ ∑ i : Fin m, ⟪b i, x⟫_ℝ • p i
      map_add' := fun x y ↦ by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [real_inner_smul_right, RingHom.id_apply, smul_smul, Finset.smul_sum] }
  have hinner_le : ∀ (i : Fin m) (x : F), |⟪b i, x⟫_ℝ| ≤ ‖x‖ := fun i x ↦ by
    simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) x
  have hA_diff : ∀ x : F, ‖A x - x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := fun x ↦ by
    have hsub : A x - x = ∑ i : Fin m, ⟪b i, x⟫_ℝ • (p i - b i) := by
      change (∑ i : Fin m, ⟪b i, x⟫_ℝ • p i) - x = _
      conv_lhs => arg 2; rw [← b.sum_repr' x]
      simp [← Finset.sum_sub_distrib, smul_sub]
    rw [hsub]
    calc ‖∑ i : Fin m, ⟪b i, x⟫_ℝ • (p i - b i)‖
        ≤ ∑ i : Fin m, ‖⟪b i, x⟫_ℝ • (p i - b i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, ‖x‖ * (1 / (2 * (m : ℝ))) := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hinner_le i x) (hp_close i).le (norm_nonneg _) (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖x‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  have hA_low : ∀ x : F, (1 / 2 : ℝ) * ‖x‖ ≤ ‖A x‖ := fun x ↦ by
    have htri : ‖x‖ ≤ ‖A x‖ + ‖A x - x‖ := by
      simpa [sub_eq_add_neg, add_assoc] using norm_sub_le (A x) (A x - x)
    linarith [hA_diff x]
  have hA_inj : Function.Injective A := fun x y hxy ↦ by
    have hle := hA_low (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  let eA : F ≃ₗ[ℝ] F := LinearEquiv.ofBijective A
    ⟨hA_inj, LinearMap.injective_iff_surjective.1 hA_inj⟩
  have heA_symm_norm : ∀ y : F, ‖eA.symm y‖ ≤ 2 * ‖y‖ := fun y ↦ by
    have h1 := hA_low (eA.symm y)
    change (1 / 2 : ℝ) * ‖eA.symm y‖ ≤ ‖eA (eA.symm y)‖ at h1
    rw [eA.apply_symm_apply] at h1; linarith
  obtain ⟨p_neg, hp_negS, hp_neg_dist⟩ := Metric.mem_closure_iff.1
    (hS_dense ▸ Set.mem_univ (-(∑ i : Fin m, p i))) (1 / 4 : ℝ) (by norm_num)
  let r₀ : F := p_neg + ∑ i : Fin m, p i
  have hr₀_lt : ‖r₀‖ < 1 / 4 := by
    have h1 : ‖p_neg - (-(∑ i : Fin m, p i))‖ < 1 / 4 := by simpa [dist_eq_norm'] using hp_neg_dist
    simpa [r₀, sub_neg_eq_add] using h1
  let y₀ : F := eA.symm r₀
  have hy₀_lt : ‖y₀‖ < 1 / 2 := (heA_symm_norm r₀).trans_lt (by linarith)
  refine ⟨p, p_neg, hpS, hp_negS, fun w hw ↦ ?_⟩
  have hw_lt : ‖w‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  let y : F := eA.symm w
  have hy_lt : ‖y‖ < 1 / 2 := (heA_symm_norm w).trans_lt (by linarith)
  refine ⟨fun i ↦ 1 + ⟪b i, y⟫_ℝ - ⟪b i, y₀⟫_ℝ, fun i ↦ ?_, ?_⟩
  · have ⟨h1, h2⟩ := abs_lt.1 ((hinner_le i y).trans_lt hy_lt)
    have ⟨h3, h4⟩ := abs_lt.1 ((hinner_le i y₀).trans_lt hy₀_lt)
    constructor <;> linarith
  · have hAy : ∑ i : Fin m, ⟪b i, y⟫_ℝ • p i = w := eA.apply_symm_apply w
    have hAy₀ : ∑ i : Fin m, ⟪b i, y₀⟫_ℝ • p i = p_neg + ∑ i : Fin m, p i := eA.apply_symm_apply r₀
    have hsum : ∑ i : Fin m, (1 + ⟪b i, y⟫_ℝ - ⟪b i, y₀⟫_ℝ) • p i =
        (∑ i : Fin m, p i) + (∑ i : Fin m, ⟪b i, y⟫_ℝ • p i) -
          (∑ i : Fin m, ⟪b i, y₀⟫_ℝ • p i) := by
      simp only [sub_smul, add_smul, one_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsum, hAy, hAy₀]; abel

private lemma convex_cone_eq_univ_of_closure_eq_univ
    {S : Set F} (h0 : (0 : F) ∈ S) (hconv : Convex ℝ S)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ z ∈ S, c • z ∈ S) (hdense : closure S = Set.univ) :
    S = Set.univ := by
  have hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := fun x hx y hy ↦ by
    simpa [smul_add, smul_smul] using hcone 2 (by norm_num) _
      (hconv hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ F) with hm0 | hm_pos
  · have : Subsingleton F := Module.finrank_zero_iff.1 hm0
    ext w; simp [Subsingleton.elim w 0, h0]
  · obtain ⟨p, p_neg, hpS, hp_negS, hball⟩ := exists_frame_ball_of_closure_eq_univ hdense hm_pos
    ext w; simp only [Set.mem_univ, iff_true]
    let t : ℝ := 8 * (‖w‖ + 1)
    have ht_pos : 0 < t := by positivity
    have hw_ball : t⁻¹ • w ∈ Metric.ball (0 : F) (1 / 4) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le)]
      have h1 : ‖w‖ < 2 * (‖w‖ + 1) := by linarith [norm_nonneg w]
      calc t⁻¹ * ‖w‖ = ‖w‖ / (8 * (‖w‖ + 1)) := by dsimp [t]; ring
        _ < (2 * (‖w‖ + 1)) / (8 * (‖w‖ + 1)) := div_lt_div_of_pos_right h1 (by positivity)
        _ = 1 / 4 := by field_simp [(show (0 : ℝ) < ‖w‖ + 1 by positivity).ne']; ring
    obtain ⟨c, hc, hrepr⟩ := hball (t⁻¹ • w) hw_ball
    have hmem : t⁻¹ • w ∈ S := hrepr ▸ hadd _ hp_negS _
      (sum_mem_convex_cone h0 hadd hcone Finset.univ (fun i _ ↦ (hc i).1) (fun i _ ↦ hpS i))
    simpa [smul_smul, mul_inv_cancel₀ ht_pos.ne'] using hcone t ht_pos.le _ hmem

private lemma range_sub_dirClarkeTangentCone_eq_univ_of_hasDirRCQ
    {g : E → F} {K : Set F} {xBar d : E} (hK : IsClosed K)
    (hdK : fderiv ℝ g xBar d ∈ posTangentConeAt K (g xBar)) (hrcq : HasDirRCQ g K xBar d) :
    Set.range (fderiv ℝ g xBar) - dirClarkeTangentCone K (g xBar) (fderiv ℝ g xBar d) =
      Set.univ := by
  let L := fderiv ℝ g xBar
  let T := dirClarkeTangentCone K (g xBar) (L d)
  let S : Set F := Set.range L - T
  have h0S : (0 : F) ∈ S := ⟨0, ⟨0, map_zero L⟩, 0, zero_mem_dirClarkeTangentCone K _ _, sub_zero 0⟩
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨_, ⟨v₁, rfl⟩, z₁, hz₁, rfl⟩ _ ⟨_, ⟨v₂, rfl⟩, z₂, hz₂, rfl⟩ a b ha hb hab
    exact ⟨L (a • v₁ + b • v₂), ⟨a • v₁ + b • v₂, rfl⟩, a • z₁ + b • z₂,
      convex_dirClarkeTangentCone hK _ _ hz₁ hz₂ ha hb hab, by
        simp only [map_add, map_smul, smul_sub]; abel⟩
  have hS_cone : ∀ c : ℝ, 0 ≤ c → ∀ y ∈ S, c • y ∈ S := by
    rintro c hc _ ⟨_, ⟨v, rfl⟩, z, hz, rfl⟩
    exact ⟨L (c • v), ⟨c • v, rfl⟩, c • z, smul_mem_dirClarkeTangentCone hK hc hz, by
      simp [map_smul, smul_sub]⟩
  refine convex_cone_eq_univ_of_closure_eq_univ h0S hS_conv hS_cone ?_
  by_contra hne
  have hex : ∃ y₀ : F, y₀ ∉ closure S := by
    by_contra hall; push Not at hall; exact hne (Set.eq_univ_of_forall hall)
  obtain ⟨y₀, hy₀⟩ := hex
  obtain ⟨φ, u, v, hu, huv, hv⟩ := geometric_hahn_banach_compact_closed
    (convex_singleton y₀) isCompact_singleton hS_conv.closure isClosed_closure
    (Set.disjoint_singleton_left.2 hy₀)
  let μ : F := (InnerProductSpace.toDual ℝ F).symm φ
  have hφ_eq : ∀ y : F, ⟪μ, y⟫_ℝ = φ y := fun _ ↦ InnerProductSpace.toDual_symm_apply
  have hv_neg : v < 0 := by have h0 := hv 0 (subset_closure h0S); rwa [map_zero] at h0
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    have hy := hu y₀ rfl; rw [← hφ_eq y₀, h0, inner_zero_left] at hy; linarith
  have hμ_nonneg : ∀ y ∈ S, 0 ≤ ⟪μ, y⟫_ℝ := fun y hy ↦ by
    by_contra hlt; push Not at hlt
    let t : ℝ := (|v| + 1) / (-⟪μ, y⟫_ℝ)
    have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.2 hlt)
    have h1 := hv (t • y) (subset_closure (hS_cone t ht_pos.le y hy))
    rw [← hφ_eq, real_inner_smul_right,
      show t * ⟪μ, y⟫_ℝ = -(|v| + 1) by dsimp [t]; field_simp [hlt.ne]] at h1
    linarith [neg_abs_le v]
  have hadj_zero : L.adjoint μ = 0 := eq_zero_of_forall_inner_ge (C := 0) fun w ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact hμ_nonneg (L w) ⟨L w, ⟨w, rfl⟩, 0, zero_mem_dirClarkeTangentCone K _ _, sub_zero _⟩
  have hμ_polar : μ ∈ polarCone T := mem_polarCone_iff.2 fun z hz ↦ by
    have h1 := hμ_nonneg (-z) ⟨0, ⟨0, map_zero L⟩, z, hz, zero_sub z⟩
    rw [inner_neg_right] at h1; linarith
  rw [polarCone_dirClarkeTangentCone hK hdK] at hμ_polar
  exact hμ_ne (hasDirRCQ_iff.1 hrcq μ hadj_zero hμ_polar)

private lemma exists_dirClarkeMultiplier_inner_le
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E} (hK : IsClosed K)
    (hdK : fderiv ℝ g xBar d ∈ posTangentConeAt K (g xBar))
    (hrcq : HasDirRCQ g K xBar d) (u' : F) (H : ℝ)
    (hprimal : ∀ v : E,
      fderiv ℝ g xBar v - u' ∈ dirClarkeTangentCone K (g xBar) (fderiv ℝ g xBar d) →
      -H ≤ ⟪gradient f xBar, v⟫_ℝ) :
    ∃ lam ∈ dirClarkeMultiplierSet f g K xBar d, ⟪lam, u'⟫_ℝ ≤ H := by
  let L := fderiv ℝ g xBar
  let T := dirClarkeTangentCone K (g xBar) (L d)
  let g₀ := gradient f xBar
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ F) with hm0 | hm_pos
  · have : Subsingleton F := Module.finrank_zero_iff.1 hm0
    have hall : ∀ v : E, -H ≤ ⟪g₀, v⟫_ℝ := fun v ↦
      hprimal v (Subsingleton.elim (L v - u') 0 ▸ zero_mem_dirClarkeTangentCone K _ _)
    have hg₀ : g₀ = 0 := eq_zero_of_forall_inner_ge hall
    have hH : 0 ≤ H := by have := hall 0; rw [inner_zero_right] at this; linarith
    refine ⟨0, mem_dirClarkeMultiplierSet_iff.2 ⟨?_, by simp [g₀] at hg₀; simp [hg₀]⟩,
      by simpa using hH⟩
    exact dirLimitingNormalCone_subset_dirClarkeNormalCone K _ _
      (zero_mem_dirLimitingNormalCone_of_mem_posTangentConeAt hdK)
  · have hsurj : Set.range L - T = Set.univ :=
      range_sub_dirClarkeTangentCone_eq_univ_of_hasDirRCQ hK hdK hrcq
    rcases (hsurj ▸ Set.mem_univ u' : u' ∈ Set.range L - T) with
      ⟨_, ⟨v_u, rfl⟩, z_u, hz_u, hv_u_eq⟩
    obtain ⟨p, p_neg, hpS, hp_negS, hball⟩ :=
      exists_frame_ball_of_closure_eq_univ (S := Set.range L - T) (by rw [hsurj, closure_univ])
        hm_pos
    choose v_p z_p hz_p hv_p_eq using fun i ↦ show ∃ v : E, ∃ z ∈ T, L v - z = p i from by
      rcases hpS i with ⟨_, ⟨v, rfl⟩, z, hz, hEq⟩; exact ⟨v, z, hz, hEq⟩
    rcases hp_negS with ⟨_, ⟨v_neg, rfl⟩, z_neg, hz_neg, hv_neg_eq⟩
    let E_set : Set (ℝ × F) :=
      {q | ∃ v : E, ∃ z ∈ T, ⟪g₀, v⟫_ℝ + H ≤ q.1 ∧ L v - u' - z = q.2}
    have hE_conv : Convex ℝ E_set := by
      rintro ⟨r₁, w₁⟩ ⟨v₁, z₁, hz₁, hr₁, hw₁⟩ ⟨r₂, w₂⟩ ⟨v₂, z₂, hz₂, hr₂, hw₂⟩ a b ha hb hab
      refine ⟨a • v₁ + b • v₂, a • z₁ + b • z₂,
        convex_dirClarkeTangentCone hK _ _ hz₁ hz₂ ha hb hab, ?_, ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        dsimp at hr₁ hr₂
        have hH : H = a * H + b * H := by linear_combination -H * hab
        nlinarith [mul_le_mul_of_nonneg_left hr₁ ha, mul_le_mul_of_nonneg_left hr₂ hb]
      · rw [map_add, map_smul, map_smul]
        have hu_split : u' = a • u' + b • u' := by rw [← add_smul, hab, one_smul]
        calc a • L v₁ + b • L v₂ - u' - (a • z₁ + b • z₂)
            = a • (L v₁ - u' - z₁) + b • (L v₂ - u' - z₂) := by
              conv_lhs => rw [hu_split]
              simp only [smul_sub]; abel
          _ = a • w₁ + b • w₂ := by rw [hw₁, hw₂]
    let V₀ : ℝ := ‖v_u‖ + ‖v_neg‖ + 2 * ∑ i, ‖v_p i‖
    let R : ℝ := max 0 (‖g₀‖ * V₀ + H) + 1
    have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_left 0 (‖g₀‖ * V₀ + H)]
    have hprod_sub : Set.Ioi R ×ˢ Metric.ball (0 : F) (1 / 4) ⊆ E_set := by
      rintro ⟨r, w⟩ ⟨hr, hw⟩
      obtain ⟨c, hc, hw_eq⟩ := hball w hw
      let v : E := v_u + v_neg + ∑ i, c i • v_p i
      let z : F := z_u + z_neg + ∑ i, c i • z_p i
      have hzT : z ∈ T :=
        add_mem_dirClarkeTangentCone hK (add_mem_dirClarkeTangentCone hK hz_u hz_neg)
          (sum_mem_convex_cone (zero_mem_dirClarkeTangentCone K _ _)
            (fun _ hx _ hy ↦ add_mem_dirClarkeTangentCone hK hx hy)
            (fun r' hr' _ hx ↦ smul_mem_dirClarkeTangentCone hK hr' hx)
            Finset.univ (fun i _ ↦ (hc i).1) (fun i _ ↦ hz_p i))
      have hv_norm : ‖v‖ ≤ V₀ := by
        have hsum_le : ‖∑ i, c i • v_p i‖ ≤ 2 * ∑ i, ‖v_p i‖ := by
          calc ‖∑ i, c i • v_p i‖
              ≤ ∑ i, ‖c i • v_p i‖ := norm_sum_le _ _
            _ ≤ ∑ i, 2 * ‖v_p i‖ := Finset.sum_le_sum fun i _ ↦ by
                rw [norm_smul, Real.norm_of_nonneg (hc i).1]
                exact mul_le_mul_of_nonneg_right (hc i).2 (norm_nonneg _)
            _ = 2 * ∑ i, ‖v_p i‖ := (Finset.mul_sum _ _ _).symm
        calc ‖v‖ ≤ ‖v_u + v_neg‖ + ‖∑ i, c i • v_p i‖ := norm_add_le _ _
          _ ≤ ‖v_u‖ + ‖v_neg‖ + 2 * ∑ i, ‖v_p i‖ := by linarith [norm_add_le v_u v_neg]
      have hinner_le : ⟪g₀, v⟫_ℝ + H ≤ r := by
        have hmul : ‖g₀‖ * ‖v‖ ≤ ‖g₀‖ * V₀ := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
        have hR : ‖g₀‖ * V₀ + H < R := by dsimp [R]; linarith [le_max_right 0 (‖g₀‖ * V₀ + H)]
        linarith [real_inner_le_norm g₀ v, Set.mem_Ioi.1 hr]
      have hLv : L v - u' - z = w := by
        have hsumL : L (∑ i, c i • v_p i) - ∑ i, c i • z_p i = ∑ i, c i • p i := by
          rw [map_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, ← smul_sub, hv_p_eq i]
        rw [hw_eq, ← hv_u_eq, ← hv_neg_eq, ← hsumL]; simp only [v, z, map_add]; abel
      exact ⟨v, z, hzT, hinner_le, hLv⟩
    have hprod_int : Set.Ioi R ×ˢ Metric.ball (0 : F) (1 / 4) ⊆ interior E_set :=
      interior_maximal hprod_sub (isOpen_Ioi.prod Metric.isOpen_ball)
    have hR1_int : ((R + 1 : ℝ), (0 : F)) ∈ interior E_set :=
      hprod_int ⟨by simp, Metric.mem_ball_self (by norm_num)⟩
    have h00_not_int : ((0 : ℝ), (0 : F)) ∉ interior E_set := fun hmem ↦ by
      have hline : Tendsto (fun t : ℝ ↦ (t, (0 : F))) (𝓝 0) (𝓝 ((0 : ℝ), (0 : F))) :=
        (continuous_id.prodMk continuous_const).tendsto 0
      obtain ⟨δ, hδ, hball_t⟩ :=
        Metric.eventually_nhds_iff.1 (hline.eventually (mem_interior_iff_mem_nhds.1 hmem))
      rcases hball_t (by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ) with
        ⟨v, z, hzT, hle, hEq⟩
      linarith [hprimal v (sub_eq_zero.1 hEq ▸ hzT), half_pos hδ]
    obtain ⟨φ, hφ_sep⟩ :=
      geometric_hahn_banach_point_open hE_conv.interior isOpen_interior h00_not_int
    let α : ℝ := φ (1, 0)
    let μ : F := (InnerProductSpace.toDual ℝ F).symm (φ.comp (ContinuousLinearMap.inr ℝ ℝ F))
    have hφ_decomp : ∀ p : ℝ × F, φ p = α * p.1 + ⟪μ, p.2⟫_ℝ := fun ⟨r, w⟩ ↦ by
      have hsplit : (r, w) = r • ((1 : ℝ), (0 : F)) + ContinuousLinearMap.inr ℝ ℝ F w := by
        ext <;> simp
      have h1 : φ (ContinuousLinearMap.inr ℝ ℝ F w) = ⟪μ, w⟫_ℝ :=
        (InnerProductSpace.toDual_symm_apply (y := φ.comp (ContinuousLinearMap.inr ℝ ℝ F))).symm
      change φ (r, w) = α * r + ⟪μ, w⟫_ℝ
      rw [hsplit, map_add, map_smul, smul_eq_mul, mul_comm, h1]
    have hα_pos : 0 < α := by
      have hpos := hφ_sep (R + 1, 0) hR1_int
      change φ (0 : ℝ × F) < φ (R + 1, 0) at hpos
      rw [map_zero, hφ_decomp, inner_zero_right, add_zero] at hpos
      exact pos_of_mul_pos_left hpos (by linarith)
    have hφ_nonneg : ∀ q ∈ E_set, 0 ≤ φ q := fun q hq ↦ by
      have hseg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          (1 - t) • q + t • (R + 1, (0 : F)) ∈ interior E_set := fun t ht ↦ by
        let U : Set (ℝ × F) :=
          (fun p : ℝ × F ↦ t⁻¹ • (p - (1 - t) • q)) ⁻¹' (Set.Ioi R ×ˢ Metric.ball (0 : F) (1 / 4))
        refine mem_interior.2 ⟨U, fun p hp ↦ ?_, (isOpen_Ioi.prod Metric.isOpen_ball).preimage
          ((continuous_id.sub continuous_const).const_smul t⁻¹), ?_⟩
        · have hcomb := hE_conv hq (hprod_sub hp) (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
          rwa [smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul, add_sub_cancel] at hcomb
        · simp only [U, Set.mem_preimage, add_sub_cancel_left, smul_smul,
            inv_mul_cancel₀ ht.1.ne', one_smul]
          exact ⟨by simp, Metric.mem_ball_self (by norm_num)⟩
      have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * φ q + t * φ (R + 1, 0)) (𝓝[>] 0) (𝓝 (φ q)) := by
        have hc : Continuous (fun t : ℝ ↦ (1 - t) * φ q + t * φ (R + 1, 0)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have h1 := hφ_sep _ (hseg t ht)
      change φ (0 : ℝ × F) < φ ((1 - t) • q + t • (R + 1, (0 : F))) at h1
      rw [map_zero, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1; exact h1.le
    let lam : F := α⁻¹ • μ
    have hkey : ∀ v : E, ∀ z ∈ T,
        0 ≤ ⟪g₀ + L.adjoint lam, v⟫_ℝ + (H - ⟪lam, u'⟫_ℝ) - ⟪lam, z⟫_ℝ := fun v z hz ↦ by
      have h1 := hφ_nonneg (⟪g₀, v⟫_ℝ + H, L v - u' - z) ⟨v, z, hz, le_rfl, rfl⟩
      rw [hφ_decomp] at h1
      have h2 := mul_nonneg (inv_nonneg.2 hα_pos.le) h1
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul] at h2
      have hdiv : 0 ≤ (⟪g₀, v⟫_ℝ + H) + ⟪lam, L v - u' - z⟫_ℝ := by
        simpa [lam, real_inner_smul_left] using h2
      rw [inner_sub_right, inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left] at hdiv
      rw [inner_add_left]; linarith
    have hinner_u' : ⟪lam, u'⟫_ℝ ≤ H := by
      have h1 := hkey 0 0 (zero_mem_dirClarkeTangentCone K _ _)
      simp only [inner_zero_right, zero_add, sub_zero] at h1; linarith
    have hstat : g₀ + L.adjoint lam = 0 := eq_zero_of_forall_inner_ge (C := -(H - ⟪lam, u'⟫_ℝ))
      fun v ↦ by
        have h1 := hkey v 0 (zero_mem_dirClarkeTangentCone K _ _)
        simp only [inner_zero_right, sub_zero] at h1; linarith
    have hlam_polar : lam ∈ polarCone T := mem_polarCone_iff.2 fun z hz ↦ by
      by_contra hpos; push Not at hpos
      let t : ℝ := (|H - ⟪lam, u'⟫_ℝ| + 1) / ⟪lam, z⟫_ℝ
      have ht_pos : 0 < t := div_pos (by positivity) hpos
      have h1 := hkey 0 (t • z) (smul_mem_dirClarkeTangentCone hK ht_pos.le hz)
      rw [inner_zero_right, zero_add, real_inner_smul_right,
        show t * ⟪lam, z⟫_ℝ = |H - ⟪lam, u'⟫_ℝ| + 1 by dsimp [t]; field_simp [hpos.ne']] at h1
      linarith [le_abs_self (H - ⟪lam, u'⟫_ℝ)]
    rw [polarCone_dirClarkeTangentCone hK hdK] at hlam_polar
    exact ⟨lam, mem_dirClarkeMultiplierSet_iff.2 ⟨hlam_polar, hstat⟩, hinner_u'⟩

private lemma exists_dirClarkeMultiplier_forall_le_of_pointwise
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hrcq : HasDirRCQ g K xBar d) (a : ℝ) (b : F) {Kd : Set F}
    (hKd_ne : Kd.Nonempty) (hKd_conv : Convex ℝ Kd)
    (hpt : ∀ u ∈ Kd, ∃ lam ∈ dirClarkeMultiplierSet f g K xBar d, ⟪lam, u⟫_ℝ ≤ a + ⟪lam, b⟫_ℝ) :
    ∃ lam ∈ dirClarkeMultiplierSet f g K xBar d, ∀ u ∈ Kd, ⟪lam, u⟫_ℝ ≤ a + ⟪lam, b⟫_ℝ := by
  obtain ⟨u₀, hu₀⟩ := hKd_ne
  obtain ⟨lam₀, hlam₀, -⟩ := hpt u₀ hu₀
  let Y : Set F := dirClarkeMultiplierSet f g K xBar d
  have hY_conv : Convex ℝ Y := convex_dirClarkeMultiplierSet f g K xBar d
  have hswap := Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
    (X := Kd) (Y := Y) (L := fun u lam ↦ a + ⟪lam, b - u⟫_ℝ) (c := (0 : ℝ))
    ⟨lam₀, hlam₀⟩ hY_conv (isCompact_dirClarkeMultiplierSet_of_hasDirRCQ hrcq)
    (fun lam _ ↦ (continuous_const.add
      (continuous_const.inner (continuous_const.sub continuous_id))).continuousOn)
    (fun lam _ ↦ by
      have hEq : (fun u : F ↦ a + ⟪lam, b - u⟫_ℝ) =
          fun u ↦ (a + ⟪lam, b⟫_ℝ) + (-(innerSL ℝ lam).toLinearMap) u := by
        ext u
        simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          inner_sub_right]
        ring
      rw [hEq]
      exact (convexOn_const _ hKd_conv).add ((-(innerSL ℝ lam).toLinearMap).convexOn hKd_conv))
    (fun u _ ↦ (continuous_const.add (continuous_id.inner continuous_const)).continuousOn)
    (fun u _ ↦ by
      have hEq : (fun lam : F ↦ a + ⟪lam, b - u⟫_ℝ) =
          fun lam ↦ a + (innerSL ℝ (b - u)).toLinearMap lam := by
        ext lam; simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply]
        rw [real_inner_comm]
      rw [hEq]
      exact (concaveOn_const _ hY_conv).add ((innerSL ℝ (b - u)).toLinearMap.concaveOn hY_conv))
  obtain ⟨lam, hlamY, hlam_le⟩ := hswap.1 fun u hu ↦ by
    obtain ⟨lam, hlam, hle⟩ := hpt u hu
    exact ⟨lam, hlam, by rw [inner_sub_right]; linarith⟩
  exact ⟨lam, hlamY, fun u hu ↦ by have := hlam_le u hu; rw [inner_sub_right] at this; linarith⟩

private lemma zero_le_coe_sub_of_le_coe {c : ℝ} {x : EReal} (hx : x ≤ (c : EReal)) :
    (0 : EReal) ≤ (c : EReal) - x := by
  induction x using EReal.rec with
  | bot => simp
  | top => exact absurd hx (not_le_of_gt (EReal.coe_lt_top c))
  | coe s =>
    rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith [EReal.coe_le_coe_iff.1 hx]

omit [FiniteDimensional ℝ F] in
private lemma supportFn_singleton (u lam : F) :
    supportFn ({u} : Set F) lam = (⟪lam, u⟫_ℝ : EReal) :=
  le_antisymm (supportFn_le_iff.2 fun _ h ↦ h ▸ le_rfl) (le_supportFn rfl lam)

end ConicDuality

/-! ### Directional Clarke Multiplier Equivalence and Necessary Conditions -/

section ClarkeDualityTheorems

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Directional Clarke multiplier duality equivalence: under $C^2$ smoothness of $g$, closedness
of $K$, $d \in T_{g^{-1}(K)}(\bar x)$, and directional Robinson's constraint qualification
(`HasDirRCQ`), the primal asymptotic second-order condition, pointwise directional Clarke
multiplier duality, and convex-subset support-function duality are equivalent. Note that
directional local optimality and $\langle \nabla f(\bar x), d \rangle = 0$ are not needed for the
equivalence itself. -/
theorem dirClarkeMultiplier_tfae
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hg : ContDiffAt ℝ 2 g xBar) (hK : IsClosed K)
    (hd : d ∈ posTangentConeAt (g ⁻¹' K) xBar) (hrcq : HasDirRCQ g K xBar d) :
    List.TFAE [
      ∀ v ∈ asympSecondOrderTangentCone (g ⁻¹' K) xBar d, 0 ≤ ⟪gradient f xBar, v⟫_ℝ,
      ∀ u ∈ asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d),
        ∃ lam ∈ dirClarkeMultiplierSet f g K xBar d, ⟪lam, u⟫_ℝ ≤ 0,
      ∀ Kd : Set F, Kd.Nonempty → Convex ℝ Kd →
        Kd ⊆ asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d) →
        ∃ lam ∈ dirClarkeMultiplierSet f g K xBar d, supportFn Kd lam ≤ 0
    ] := by
  have hx : g xBar ∈ K := mem_of_mem_posTangentConeAt_preimage hg.continuousAt hK hd
  have hdK : fderiv ℝ g xBar d ∈ posTangentConeAt K (g xBar) :=
    mem_posTangentConeAt_fderiv_of_mem_preimage (hg.differentiableAt (by norm_num)) hd
  have hmscq : HasDirMSCQ g K xBar d := hrcq.hasDirMSCQ (hg.of_le (by norm_num)) hK hx
  have hTC'' := asympSecondOrderTangentCone_preimage_eq_of_hasDirMSCQ hg hmscq
  tfae_have 1 → 2 := by
    intro h1 u hu
    refine exists_dirClarkeMultiplier_inner_le hK hdK hrcq u 0 fun v hv ↦ ?_
    have hadd : u + (fderiv ℝ g xBar v - u) ∈
        asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d) +
          dirClarkeTangentCone K (g xBar) (fderiv ℝ g xBar d) := Set.add_mem_add hu hv
    rw [asympSecondOrderTangentCone_add_dirClarkeTangentCone hK, add_sub_cancel] at hadd
    simpa using h1 v (hTC''.symm ▸ hadd)
  tfae_have 2 → 3 := by
    intro h2 Kd hKd_ne hKd_conv hKd_sub
    obtain ⟨lam, hlam, hle⟩ := exists_dirClarkeMultiplier_forall_le_of_pointwise
      hrcq 0 0 hKd_ne hKd_conv fun u hu ↦ by simpa using h2 u (hKd_sub hu)
    refine ⟨lam, hlam, supportFn_le_iff.2 fun u hu ↦ ?_⟩
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; simpa using hle u hu
  tfae_have 3 → 2 := by
    intro h3 u hu
    obtain ⟨lam, hlam, hsup⟩ := h3 {u} (Set.singleton_nonempty u) (convex_singleton u)
      (Set.singleton_subset_iff.2 hu)
    rw [supportFn_singleton, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hsup
    exact ⟨lam, hlam, hsup⟩
  tfae_have 2 → 1 := by
    intro h2 v hv
    obtain ⟨lam, hlam, hle⟩ := h2 (fderiv ℝ g xBar v)
      (asympSecondOrderTangentCone_preimage_subset hg hv)
    have hadj : (fderiv ℝ g xBar).adjoint lam = -gradient f xBar :=
      eq_neg_of_add_eq_zero_right (mem_dirClarkeMultiplierSet_iff.1 hlam).2
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj, inner_neg_left] at hle; linarith
  tfae_finish

/-- Asymptotic second-order necessary optimality condition with directional Clarke multipliers:
under `HasDirRCQ` at a directional local minimizer $\bar x$ in a critical direction
$d \in T_{g^{-1}(K)}(\bar x)$ with $\langle \nabla f(\bar x), d \rangle = 0$, every nonempty convex
subset $K(d) \subseteq T_K''(g(\bar x); Dg(\bar x) d)$ admits a directional Clarke multiplier
$\lambda \in \Lambda^c(\bar x; d)$ with $\sigma_{K(d)}(\lambda) \le 0$. -/
theorem second_order_necessary_dirClarke_asymp
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) (hK : IsClosed K)
    (hd : d ∈ posTangentConeAt (g ⁻¹' K) xBar)
    (hmin : IsDirLocalMinOn f (g ⁻¹' K) xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hrcq : HasDirRCQ g K xBar d) :
    ∀ Kd : Set F, Kd.Nonempty → Convex ℝ Kd →
      Kd ⊆ asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d) →
      ∃ lam ∈ dirClarkeMultiplierSet f g K xBar d, supportFn Kd lam ≤ 0 :=
  ((dirClarkeMultiplier_tfae hg hK hd hrcq).out 1 3).1 (second_order_necessary_asymp hf hmin hgrad)

/-- Parabolic second-order necessary optimality condition with directional Clarke multipliers:
under `HasDirRCQ` at a directional local minimizer $\bar x$ in a critical direction
$d \in T_{g^{-1}(K)}(\bar x)$ with $\langle \nabla f(\bar x), d \rangle = 0$, every nonempty convex
subset $K(d) \subseteq T_K^2(g(\bar x); Dg(\bar x) d)$ admits a directional Clarke multiplier
$\lambda \in \Lambda^c(\bar x; d)$ with
$\nabla_{xx}^2 L(\bar x, \lambda)(d, d) - \sigma_{K(d)}(\lambda) \ge 0$. (Nonemptiness of
$T_K^2(g(\bar x); Dg(\bar x) d)$ follows automatically from `Kd.Nonempty` and
`Kd ⊆ secondOrderTangentSet ...`.) -/
theorem second_order_necessary_dirClarke_tangent
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) (hK : IsClosed K)
    (hd : d ∈ posTangentConeAt (g ⁻¹' K) xBar)
    (hmin : IsDirLocalMinOn f (g ⁻¹' K) xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hrcq : HasDirRCQ g K xBar d) :
    ∀ Kd : Set F, Kd.Nonempty → Convex ℝ Kd →
      Kd ⊆ VariationalAnalysis.secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d) →
      ∃ lam ∈ dirClarkeMultiplierSet f g K xBar d,
        (0 : EReal) ≤ (lagrangianHess f g xBar lam d : EReal) - supportFn Kd lam := by
  have hx : g xBar ∈ K := mem_of_mem_posTangentConeAt_preimage hg.continuousAt hK hd
  have hdK : fderiv ℝ g xBar d ∈ posTangentConeAt K (g xBar) :=
    mem_posTangentConeAt_fderiv_of_mem_preimage (hg.differentiableAt (by norm_num)) hd
  have hmscq : HasDirMSCQ g K xBar d := hrcq.hasDirMSCQ (hg.of_le (by norm_num)) hK hx
  have hTC2 := secondOrderTangentSet_preimage_eq_of_hasDirMSCQ hg hmscq
  let d2f : ℝ := fderiv ℝ (fderiv ℝ f) xBar d d
  let d2g : F := fderiv ℝ (fderiv ℝ g) xBar d d
  have hpt : ∀ u ∈ VariationalAnalysis.secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d),
      ∃ lam ∈ dirClarkeMultiplierSet f g K xBar d, ⟪lam, u⟫_ℝ ≤ d2f + ⟪lam, d2g⟫_ℝ := fun u hu ↦ by
    obtain ⟨lam, hlam, hle⟩ := exists_dirClarkeMultiplier_inner_le hK hdK hrcq (u - d2g) d2f
      fun v hv ↦ by
        have hadd : u + (fderiv ℝ g xBar v - (u - d2g)) ∈
            VariationalAnalysis.secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d) +
              dirClarkeTangentCone K (g xBar) (fderiv ℝ g xBar d) := Set.add_mem_add hu hv
        rw [secondOrderTangentSet_add_dirClarkeTangentCone hK,
          show u + (fderiv ℝ g xBar v - (u - d2g)) = fderiv ℝ g xBar v + d2g by abel] at hadd
        linarith [second_order_necessary_tangent hf hmin hgrad v (hTC2.symm ▸ hadd)]
    rw [inner_sub_right] at hle
    exact ⟨lam, hlam, by linarith⟩
  intro Kd hKd_ne hKd_conv hKd_sub
  obtain ⟨lam, hlam, hle⟩ := exists_dirClarkeMultiplier_forall_le_of_pointwise
    hrcq d2f d2g hKd_ne hKd_conv fun u hu ↦ hpt u (hKd_sub hu)
  refine ⟨lam, hlam, zero_le_coe_sub_of_le_coe (supportFn_le_iff.2 fun u hu ↦ ?_)⟩
  rw [EReal.coe_le_coe_iff, lagrangianHess_apply]; exact hle u hu

/-! ### Directional Nondegeneracy and Unique Multiplier Necessary Conditions -/

/-- Under the directional nondegeneracy condition at a directional local minimizer $\bar x$ in a
critical direction $d \in T_{g^{-1}(K)}(\bar x)$ with $\langle \nabla f(\bar x), d \rangle = 0$,
the directional M-multiplier set and the directional Clarke multiplier set coincide and reduce to a
unique singleton $\{\lambda\}$. -/
theorem dirMMultiplierSet_eq_dirClarkeMultiplierSet_singleton_of_hasDirNondegeneracy
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hf : ContDiffAt ℝ 1 f xBar) (hg : ContDiffAt ℝ 1 g xBar) (hK : IsClosed K)
    (hd : d ∈ posTangentConeAt (g ⁻¹' K) xBar)
    (hmin : IsDirLocalMinOn f (g ⁻¹' K) xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hnd : HasDirNondegeneracy g K xBar d) :
    ∃ lam : F, dirMMultiplierSet f g K xBar d = {lam} ∧
      dirClarkeMultiplierSet f g K xBar d = {lam} := by
  have hx : g xBar ∈ K := mem_of_mem_posTangentConeAt_preimage hg.continuousAt hK hd
  have hmscq : HasDirMSCQ g K xBar d := hnd.hasDirRCQ.hasDirMSCQ hg hK hx
  obtain ⟨lam, hlam_M⟩ :=
    dirMMultiplierSet_nonempty_of_hasDirMSCQ hf hg hK hd hmin hgrad hmscq
  have hlam_C : lam ∈ dirClarkeMultiplierSet f g K xBar d :=
    dirMMultiplierSet_subset_dirClarkeMultiplierSet f g K xBar d hlam_M
  let S := Submodule.span ℝ (dirLimitingNormalCone K (g xBar) (fderiv ℝ g xBar d))
  have hcl_sub : dirClarkeNormalCone K (g xBar) (fderiv ℝ g xBar d) ⊆ (S : Set F) :=
    dirClarkeNormalCone_def K _ _ ▸ closure_minimal (convexHull_min Submodule.subset_span S.convex)
      (Submodule.isClosed_of_finiteDimensional S)
  have huniq : ∀ lam' ∈ dirClarkeMultiplierSet f g K xBar d, lam' = lam := fun lam' hlam' ↦ by
    obtain ⟨hN, hS⟩ := mem_dirClarkeMultiplierSet_iff.1 hlam_C
    obtain ⟨hN', hS'⟩ := mem_dirClarkeMultiplierSet_iff.1 hlam'
    have hadj : (fderiv ℝ g xBar).adjoint (lam' - lam) = 0 := by
      rw [map_sub, eq_neg_of_add_eq_zero_right hS', eq_neg_of_add_eq_zero_right hS, sub_self]
    exact sub_eq_zero.1 <|
      hasDirNondegeneracy_iff.1 hnd _ hadj (S.sub_mem (hcl_sub hN') (hcl_sub hN))
  exact ⟨lam, Set.Subset.antisymm (fun lam' h ↦ Set.mem_singleton_iff.2
      (huniq lam' (dirMMultiplierSet_subset_dirClarkeMultiplierSet f g K xBar d h)))
      (Set.singleton_subset_iff.2 hlam_M),
    Set.Subset.antisymm (fun lam' h ↦ Set.mem_singleton_iff.2 (huniq lam' h))
      (Set.singleton_subset_iff.2 hlam_C)⟩

/-- Second-order necessary optimality conditions under directional nondegeneracy: at a directional
local minimizer $\bar x$ in a critical direction $d \in T_{g^{-1}(K)}(\bar x)$ with
$\langle \nabla f(\bar x), d \rangle = 0$, the unique directional multiplier $\lambda$ satisfies
$\sigma_{T_K''(g(\bar x); Dg(\bar x) d)}(\lambda) \le 0$ and, whenever
$T_K^2(g(\bar x); Dg(\bar x) d)$ is nonempty,
$\nabla_{xx}^2 L(\bar x, \lambda)(d, d) - \sigma_{T_K^2(g(\bar x); Dg(\bar x) d)}(\lambda) \ge 0$.
-/
theorem second_order_necessary_nondegenerate
    {f : E → ℝ} {g : E → F} {K : Set F} {xBar d : E}
    (hf : ContDiffAt ℝ 2 f xBar) (hg : ContDiffAt ℝ 2 g xBar) (hK : IsClosed K)
    (hd : d ∈ posTangentConeAt (g ⁻¹' K) xBar)
    (hmin : IsDirLocalMinOn f (g ⁻¹' K) xBar d) (hgrad : ⟪gradient f xBar, d⟫_ℝ = 0)
    (hnd : HasDirNondegeneracy g K xBar d) :
    ∃ lam : F,
      dirMMultiplierSet f g K xBar d = {lam} ∧
      dirClarkeMultiplierSet f g K xBar d = {lam} ∧
      supportFn (asympSecondOrderTangentCone K (g xBar) (fderiv ℝ g xBar d)) lam ≤ 0 ∧
      ((VariationalAnalysis.secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d)).Nonempty →
        (0 : EReal) ≤ (lagrangianHess f g xBar lam d : EReal) -
          supportFn (VariationalAnalysis.secondOrderTangentSet K (g xBar) (fderiv ℝ g xBar d))
            lam) := by
  obtain ⟨lam, hM, hC⟩ :=
    dirMMultiplierSet_eq_dirClarkeMultiplierSet_singleton_of_hasDirNondegeneracy
      (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) hK hd hmin hgrad hnd
  have hrcq : HasDirRCQ g K xBar d := hnd.hasDirRCQ
  refine ⟨lam, hM, hC, ?_, fun _ ↦ ?_⟩
  · refine supportFn_le_iff.2 fun u hu ↦ ?_
    obtain ⟨lam', hlam', hsup⟩ :=
      second_order_necessary_dirClarke_asymp hf hg hK hd hmin hgrad hrcq {u}
        (Set.singleton_nonempty u) (convex_singleton u) (Set.singleton_subset_iff.2 hu)
    rw [hC, Set.mem_singleton_iff] at hlam'; subst hlam'
    rwa [supportFn_singleton] at hsup
  · refine zero_le_coe_sub_of_le_coe (supportFn_le_iff.2 fun u hu ↦ ?_)
    obtain ⟨lam', hlam', hge⟩ :=
      second_order_necessary_dirClarke_tangent hf hg hK hd hmin hgrad hrcq {u}
        (Set.singleton_nonempty u) (convex_singleton u) (Set.singleton_subset_iff.2 hu)
    rw [hC, Set.mem_singleton_iff] at hlam'; subst hlam'
    rw [supportFn_singleton, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hge
    rw [EReal.coe_le_coe_iff]; linarith

end ClarkeDualityTheorems

end Papers.arxiv_2404_17696
