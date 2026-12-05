module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Pozharskiy, Armin Nurkanović, Moritz
   Diehl, "Finite Elements with Switch Detection for Numerical Optimal Control of Projected
   Dynamical Systems", arXiv:2404.05367, https://arxiv.org/abs/2404.05367. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2404_05367.Defs
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Equivalence of PDS, Minimum-Norm FOSwP, and DCS under LICQ

This module proves the cone characterizations under the Linear Independence Constraint
Qualification (LICQ) and the three-way equivalence between Projected Dynamical Systems (PDS),
minimum-norm First-Order Sweeping Processes (FOSwP), and Dynamic Complementarity Systems (DCS),
all over an arbitrary complete real inner product space under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_05367.eq_metricProj_iff_minNorm_sub_polarCone`: Moreau minimum-norm
  characterization of projection onto a nonempty closed convex cone.
- `Papers.arxiv_2404_05367.zero_mem_linearizedTangentCone`,
  `Papers.arxiv_2404_05367.isClosed_linearizedTangentCone`,
  `Papers.arxiv_2404_05367.convex_linearizedTangentCone`,
  `Papers.arxiv_2404_05367.smul_mem_linearizedTangentCone`: closed convex cone structure of the
  linearized tangent cone.
- `Papers.arxiv_2404_05367.posTangentConeAt_feasibleSet_eq_linearized`: equality of the
  Bouligand tangent cone and the linearized tangent cone under LICQ.
- `Papers.arxiv_2404_05367.mem_regularNormalCone_feasibleSet_iff`,
  `Papers.arxiv_2404_05367.unique_multiplier_of_hasLICQAt`: multiplier representation of the
  regular normal cone and uniqueness of complementarity multipliers under LICQ.
- `Papers.arxiv_2404_05367.isPDSVelocity_iff_isMinNormSweepingVelocity`,
  `Papers.arxiv_2404_05367.isPDSVelocity_iff_exists_isDCSVelocity_of_tangent`,
  `Papers.arxiv_2404_05367.isMinNormSweepingVelocity_iff_exists_isDCSVelocity_of_tangent`:
  pointwise equivalences of the three velocity formulations.
- `Papers.arxiv_2404_05367.isPDSTrajectory_iff_isMinNormFOSwPTrajectory`,
  `Papers.arxiv_2404_05367.isPDSTrajectory_iff_exists_isDCSTrajectory`,
  `Papers.arxiv_2404_05367.pds_minNormFOSwP_dcs_equiv`,
  `Papers.arxiv_2404_05367.prop1_systems_tfae`: trajectory-level three-way equivalence of PDS,
  minimum-norm FOSwP, and DCS.

## Source correspondence

Corresponds to Section II-A (LICQ tangent cone representation, `cdc2024_fesd_pds.tex:230`) and
Proposition 1 (`cdc2024_fesd_pds.tex:261-273`) of `cdc2024_fesd_pds.tex` (`arXiv:2404.05367`).
-/

public section

namespace Papers.arxiv_2404_05367

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

section HilbertEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {nc : ℕ}

/-! ### Moreau minimum-norm characterization for closed convex cones -/

/-- A vector `v` equals the metric projection of `y` onto a nonempty closed convex cone `K` if and
only if `v` has minimum norm among all elements of `y - K°`. -/
theorem eq_metricProj_iff_minNorm_sub_polarCone {K : Set H} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (hcone : ∀ r : ℝ, 0 ≤ r → ∀ u ∈ K, r • u ∈ K) (y v : H) :
    v = Optimization.metricProj K y ↔
      v ∈ (fun n ↦ y - n) '' Optimization.polarCone K ∧
        ∀ w ∈ (fun n ↦ y - n) '' Optimization.polarCone K, ‖v‖ ≤ ‖w‖ := by
  set p := Optimization.metricProj K y
  set n := Optimization.metricProj (Optimization.polarCone K) y
  have hmoreau :
      p ∈ K ∧ n ∈ Optimization.polarCone K ∧ ⟪p, n⟫_ℝ = 0 ∧ y = p + n :=
    (Optimization.moreau_decomp_metricProj_iff hne hclosed hconv hcone).1 ⟨rfl, rfl⟩
  obtain ⟨hpK, hnP, hpn, hy⟩ := hmoreau
  have hp_eq : y - n = p := by rw [hy]; abel
  have hnorm_ge : ∀ m ∈ Optimization.polarCone K, ‖p‖ ^ 2 + ‖n - m‖ ^ 2 ≤ ‖y - m‖ ^ 2 := by
    intro m hm
    have hw : y - m = p + (n - m) := by rw [hy]; abel
    have hpm : ⟪p, m⟫_ℝ ≤ 0 := by
      rw [real_inner_comm]
      exact (Optimization.mem_polarCone_iff.1 hm) p hpK
    rw [hw, norm_add_sq_real, inner_sub_right, hpn, zero_sub]
    nlinarith
  constructor
  · rintro rfl
    refine ⟨⟨n, hnP, hp_eq⟩, ?_⟩
    rintro w ⟨m, hm, rfl⟩
    have hsq : ‖p‖ ^ 2 ≤ ‖y - m‖ ^ 2 := by
      have h1 := hnorm_ge m hm
      have h2 : 0 ≤ ‖n - m‖ ^ 2 := sq_nonneg _
      linarith
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  · rintro ⟨⟨m, hm, hvm⟩, hmin⟩
    dsimp only at hvm
    have hle : ‖v‖ ≤ ‖p‖ := hmin p ⟨n, hnP, hp_eq⟩
    have hsq : ‖v‖ ^ 2 ≤ ‖p‖ ^ 2 := by
      have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
      nlinarith
    have hge : ‖p‖ ^ 2 + ‖n - m‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← hvm]
      exact hnorm_ge m hm
    have hnm_sq : ‖n - m‖ ^ 2 ≤ 0 := by linarith
    have hnm0 : ‖n - m‖ = 0 := by nlinarith [norm_nonneg (n - m)]
    have hnm : n = m := sub_eq_zero.mp (norm_eq_zero.mp hnm0)
    rw [← hvm, ← hnm, hp_eq]

/-! ### Cone structure of the linearized tangent cone -/

/-- Zero always belongs to the linearized tangent cone. -/
theorem zero_mem_linearizedTangentCone (c : Fin nc → H → ℝ) (x : H) :
    (0 : H) ∈ linearizedTangentCone c x := by
  rw [mem_linearizedTangentCone_iff]
  intro i _
  simp

/-- The linearized tangent cone is closed. -/
theorem isClosed_linearizedTangentCone (c : Fin nc → H → ℝ) (x : H) :
    IsClosed (linearizedTangentCone c x) := by
  have hEq :
      linearizedTangentCone c x =
        ⋂ i : Fin nc, ⋂ (_ : c i x = 0), {v : H | 0 ≤ ⟪gradient (c i) x, v⟫_ℝ} := by
    ext v
    simp [mem_linearizedTangentCone_iff]
  rw [hEq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- The linearized tangent cone is convex. -/
theorem convex_linearizedTangentCone (c : Fin nc → H → ℝ) (x : H) :
    Convex ℝ (linearizedTangentCone c x) := by
  intro u hu v hv a b ha hb _
  rw [mem_linearizedTangentCone_iff] at hu hv ⊢
  intro i hi
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha (hu i hi)) (mul_nonneg hb (hv i hi))

/-- The linearized tangent cone is closed under nonnegative scalar multiplication. -/
theorem smul_mem_linearizedTangentCone {c : Fin nc → H → ℝ} {x v : H} {r : ℝ} (hr : 0 ≤ r)
    (hv : v ∈ linearizedTangentCone c x) : r • v ∈ linearizedTangentCone c x := by
  rw [mem_linearizedTangentCone_iff] at hv ⊢
  intro i hi
  rw [real_inner_smul_right]
  exact mul_nonneg hr (hv i hi)

/-! ### LICQ tangent cone and regular normal cone characterizations -/

private lemma inner_gradient_eq_fderiv (g : H → ℝ) (x v : H) :
    ⟪gradient g x, v⟫_ℝ = fderiv ℝ g x v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

omit [CompleteSpace H] in
private lemma tendsto_inv_mul_sub_of_hasFDerivAt {g : H → ℝ} {x v : H}
    (hg : HasFDerivAt g (fderiv ℝ g x) x) {h : ℕ → ℝ} {w : ℕ → H}
    (hhpos : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n ↦ (h n)⁻¹ * (g (x + h n • w n) - g x)) atTop (𝓝 (fderiv ℝ g x v)) := by
  have hhw0 : Tendsto (fun n ↦ h n • w n) atTop (𝓝 (0 : H)) := by
    simpa using hh0.smul hw
  have hy : Tendsto (fun n ↦ x + h n • w n) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add hhw0
  have ho := hg.isLittleO.comp_tendsto hy
  have hrem0 :
      Tendsto (fun n ↦ (h n)⁻¹ * (g (x + h n • w n) - g x) - fderiv ℝ g x (w n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M := ‖v‖ + 1
    have hMpos : 0 < M := by positivity
    have hw_bd : ∀ᶠ n in atTop, ‖w n‖ ≤ M := by
      have hnorm : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 ‖v‖) := hw.norm
      filter_upwards [hnorm.eventually (gt_mem_nhds (by linarith : ‖v‖ < M))] with n hn using hn.le
    have hbound := ho.bound (by positivity : 0 < ε / (2 * M))
    filter_upwards [hw_bd, hbound] with n hwn hn
    have hhne : h n ≠ 0 := (hhpos n).ne'
    have hdiff :
        (h n)⁻¹ * (g (x + h n • w n) - g x) - fderiv ℝ g x (w n) =
          (h n)⁻¹ * (g (x + h n • w n) - g x - fderiv ℝ g x (h n • w n)) := by
      rw [map_smul, smul_eq_mul]
      field_simp [hhne]
    rw [dist_zero_right, hdiff, norm_mul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (hhpos n)]
    have hn' :
        ‖g (x + h n • w n) - g x - fderiv ℝ g x (h n • w n)‖ ≤
          ε / (2 * M) * (h n * ‖w n‖) := by
      simpa [Function.comp_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hhpos n)] using hn
    calc (h n)⁻¹ * ‖g (x + h n • w n) - g x - fderiv ℝ g x (h n • w n)‖
        ≤ (h n)⁻¹ * (ε / (2 * M) * (h n * ‖w n‖)) :=
          mul_le_mul_of_nonneg_left hn' (inv_nonneg.2 (hhpos n).le)
      _ = ε / (2 * M) * ‖w n‖ := by field_simp [hhne]
      _ ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_left hwn (by positivity)
      _ = ε / 2 := by field_simp [hMpos.ne']
      _ < ε := half_lt_self hε
  have hlin : Tendsto (fun n ↦ fderiv ℝ g x (w n)) atTop (𝓝 (fderiv ℝ g x v)) :=
    (fderiv ℝ g x).continuous.continuousAt.tendsto.comp hw
  have hsum := hrem0.add hlin
  simpa [sub_add_cancel] using hsum

/-- Under `C¹` regularity and LICQ at a feasible point `x`, the Bouligand tangent cone of
`feasibleSet c` coincides with the linearized tangent cone. -/
theorem posTangentConeAt_feasibleSet_eq_linearized {c : Fin nc → H → ℝ} {x : H}
    (hx : x ∈ feasibleSet c) (hc : ∀ i : Fin nc, ContDiffAt ℝ 1 (c i) x)
    (hlicq : HasLICQAt c x) :
    posTangentConeAt (feasibleSet c) x = linearizedTangentCone c x := by
  apply Set.Subset.antisymm
  · intro v hv
    rw [mem_linearizedTangentCone_iff]
    rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos] at hv
    obtain ⟨h, w, hhpos, hh0, hw, hmem⟩ := hv
    intro i hi
    have hg : HasFDerivAt (c i) (fderiv ℝ (c i) x) x :=
      ((hc i).differentiableAt one_ne_zero).hasFDerivAt
    have htend := tendsto_inv_mul_sub_of_hasFDerivAt hg hhpos hh0 hw
    have hnonneg : ∀ n, 0 ≤ (h n)⁻¹ * (c i (x + h n • w n) - c i x) := by
      intro n
      have hci : 0 ≤ c i (x + h n • w n) := (mem_feasibleSet_iff.1 (hmem n)) i
      rw [hi, sub_zero]
      exact mul_nonneg (inv_nonneg.2 (hhpos n).le) hci
    have hfderiv : 0 ≤ fderiv ℝ (c i) x v := ge_of_tendsto htend (Eventually.of_forall hnonneg)
    rwa [inner_gradient_eq_fderiv]
  · intro v hv
    have hineq : ∀ j : Fin nc, (constraintNLP c).ineqCon j = c j := fun j ↦
      funext (constraintNLP_ineqCon c j)
    have hv_nlp : v ∈ (constraintNLP c).linearizedFeasibleCone x := by
      rw [Optimization.NonlinearProgram.mem_linearizedFeasibleCone_iff]
      refine ⟨fun i ↦ i.elim, fun j hj ↦ ?_⟩
      rw [constraintNLP_activeSet, mem_activeSet_iff] at hj
      rw [hineq j, ← inner_gradient_eq_fderiv]
      exact (mem_linearizedTangentCone_iff.1 hv) j hj
    have hstrict : ∀ j : Fin nc,
        HasStrictFDerivAt ((constraintNLP c).ineqCon j)
          (fderiv ℝ ((constraintNLP c).ineqCon j) x) x := by
      intro j
      rw [hineq j]
      exact (hc j).hasStrictFDerivAt_fderiv one_ne_zero
    obtain ⟨γ, hγ0, hγd, hγf⟩ :=
      Optimization.NonlinearProgram.exists_feasible_curve_of_hasLICQ (constraintNLP c)
        ((constraintNLP_isFeasible_iff c x).2 hx)
        (fun i ↦ i.elim) hstrict ((hasLICQAt_iff_constraintNLP c x).1 hlicq) hv_nlp
    have hγf_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ feasibleSet c := by
      have hsub := hγf.filter_mono (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
      filter_upwards [hsub] with t ht
      rwa [constraintNLP_feasibleSet] at ht
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ t - x)) (𝓝[>] 0) (𝓝 v) := by
      have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
      have h0 := (hasDerivAt_iff_tendsto_slope_zero.1 hγd).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
      simpa [hγ0] using h0
    exact VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi hγf_pos hslope

/-- Under `C¹` regularity and LICQ at a feasible point `x`, a vector belongs to the regular normal
cone of `feasibleSet c` if and only if it equals `-∇ c(x) λ` for some complementarity multiplier
`λ`. -/
theorem mem_regularNormalCone_feasibleSet_iff {c : Fin nc → H → ℝ} {x : H}
    (hx : x ∈ feasibleSet c) (hc : ∀ i : Fin nc, ContDiffAt ℝ 1 (c i) x)
    (hlicq : HasLICQAt c x) (v : H) :
    v ∈ regularNormalCone (feasibleSet c) x ↔
      ∃ lam : Fin nc → ℝ, (∀ i : Fin nc, complementarity (c i x) (lam i)) ∧
        v = -gradSum c x lam := by
  classical
  rw [mem_regularNormalCone_iff, posTangentConeAt_feasibleSet_eq_linearized hx hc hlicq]
  constructor
  · rintro ⟨_, hv⟩
    let A := {i : Fin nc // c i x = 0}
    let fA : A → StrongDual ℝ H := fun j ↦ InnerProductSpace.toDual ℝ H (gradient (c j.1) x)
    let g : StrongDual ℝ H := InnerProductSpace.toDual ℝ H (-v)
    have hfarkas : ∀ d : H, (∀ j : A, 0 ≤ fA j d) → 0 ≤ g d := by
      intro d hd
      have hd_lin : d ∈ linearizedTangentCone c x := by
        rw [mem_linearizedTangentCone_iff]
        intro i hi
        simpa [fA, InnerProductSpace.toDual_apply_apply] using hd ⟨i, hi⟩
      have hvd : ⟪v, d⟫_ℝ ≤ 0 := hv d hd_lin
      simpa [g, InnerProductSpace.toDual_apply_apply, inner_neg_left] using neg_nonneg.2 hvd
    obtain ⟨μ, hμ_nonneg, hμ_sum⟩ :=
      Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg fA g hfarkas
    have hvec_sum : ∑ j : A, μ j • gradient (c j.1) x = -v := by
      apply (InnerProductSpace.toDual ℝ H).injective
      simpa [fA, g, map_sum, map_smul] using hμ_sum
    let lam : Fin nc → ℝ := fun i ↦ if h : c i x = 0 then μ ⟨i, h⟩ else 0
    refine ⟨lam, ?_, ?_⟩
    · intro i
      rw [complementarity_iff]
      refine ⟨(mem_feasibleSet_iff.1 hx) i, ?_, ?_⟩
      · by_cases hi : c i x = 0
        · simp [lam, hi, hμ_nonneg ⟨i, hi⟩]
        · simp [lam, hi]
      · by_cases hi : c i x = 0
        · simp [hi]
        · simp [lam, hi]
    · have hgrad : gradSum c x lam = ∑ j : A, μ j • gradient (c j.1) x := by
        rw [gradSum_apply]
        calc ∑ i : Fin nc, lam i • gradient (c i) x
            = ∑ i ∈ Finset.univ.filter (fun i : Fin nc ↦ c i x = 0),
                lam i • gradient (c i) x := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) ?_
              intro i _ hi
              have hne : c i x ≠ 0 := by simpa using hi
              simp [lam, hne]
          _ = ∑ j : A, μ j • gradient (c j.1) x := by
              refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.1 hi).2⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
                (fun j _ ↦ ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
                (fun i hi ↦ ?_)
              have hci : c i x = 0 := (Finset.mem_filter.1 hi).2
              simp [lam, hci]
      rw [hgrad, hvec_sum, neg_neg]
  · rintro ⟨lam, hcomp, rfl⟩
    refine ⟨hx, fun d hd ↦ ?_⟩
    rw [mem_linearizedTangentCone_iff] at hd
    rw [gradSum_apply, inner_neg_left, sum_inner]
    have hsum_nonneg : 0 ≤ ∑ i : Fin nc, ⟪lam i • gradient (c i) x, d⟫_ℝ := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [real_inner_smul_left]
      obtain ⟨_, hlam, hmul⟩ := complementarity_iff.1 (hcomp i)
      by_cases hi : c i x = 0
      · exact mul_nonneg hlam (hd i hi)
      · have hlam0 : lam i = 0 := (mul_eq_zero.mp hmul).resolve_left hi
        simp [hlam0]
    linarith

/-- Under LICQ at `x`, complementarity multipliers yielding the same weighted constraint gradient
sum are uniquely determined. -/
theorem unique_multiplier_of_hasLICQAt {c : Fin nc → H → ℝ} {x : H} {lam₁ lam₂ : Fin nc → ℝ}
    (hlicq : HasLICQAt c x)
    (hcomp₁ : ∀ i : Fin nc, complementarity (c i x) (lam₁ i))
    (hcomp₂ : ∀ i : Fin nc, complementarity (c i x) (lam₂ i))
    (heq : gradSum c x lam₁ = gradSum c x lam₂) :
    lam₁ = lam₂ := by
  classical
  have hzero_inact : ∀ i : Fin nc, c i x ≠ 0 → lam₁ i = 0 ∧ lam₂ i = 0 := by
    intro i hi
    exact ⟨(mul_eq_zero.mp (complementarity_iff.1 (hcomp₁ i)).2.2).resolve_left hi,
      (mul_eq_zero.mp (complementarity_iff.1 (hcomp₂ i)).2.2).resolve_left hi⟩
  let A := {j : Fin nc // c j x = 0}
  have hsum0 : ∑ j : A, (lam₁ j.1 - lam₂ j.1) • gradient (c j.1) x = 0 := by
    have hdiff : ∑ i : Fin nc, (lam₁ i - lam₂ i) • gradient (c i) x = 0 := by
      have h1 :
          ∑ i : Fin nc, (lam₁ i - lam₂ i) • gradient (c i) x =
            gradSum c x lam₁ - gradSum c x lam₂ := by
        simp [gradSum_apply, sub_smul, Finset.sum_sub_distrib]
      rw [h1, heq, sub_self]
    rw [← hdiff]
    symm
    calc ∑ i : Fin nc, (lam₁ i - lam₂ i) • gradient (c i) x
        = ∑ i ∈ Finset.univ.filter (fun i : Fin nc ↦ c i x = 0),
            (lam₁ i - lam₂ i) • gradient (c i) x := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro i _ hi
          have hne : c i x ≠ 0 := by simpa using hi
          obtain ⟨h1, h2⟩ := hzero_inact i hne
          simp [h1, h2]
      _ = ∑ j : A, (lam₁ j.1 - lam₂ j.1) • gradient (c j.1) x := by
          refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.1 hi).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
            (fun j _ ↦ ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
            (fun _ _ ↦ rfl)
  have hlin := Fintype.linearIndependent_iff.1 ((hasLICQAt_iff c x).1 hlicq)
    (fun j : A ↦ lam₁ j.1 - lam₂ j.1) hsum0
  funext i
  by_cases hi : c i x = 0
  · exact sub_eq_zero.mp (hlin ⟨i, hi⟩)
  · obtain ⟨h1, h2⟩ := hzero_inact i hi
    rw [h1, h2]

/-! ### Pointwise equivalence of PDS, minimum-norm FOSwP, and DCS -/

/-- Pointwise equivalence between PDS velocity and minimum-norm FOSwP velocity at any feasible
point satisfying `C¹` regularity and LICQ. -/
theorem isPDSVelocity_iff_isMinNormSweepingVelocity {c : Fin nc → H → ℝ} {f : H → H} {x v : H}
    (hx : x ∈ feasibleSet c) (hc : ∀ i : Fin nc, ContDiffAt ℝ 1 (c i) x)
    (hlicq : HasLICQAt c x) :
    IsPDSVelocity c f x v ↔ IsMinNormSweepingVelocity c f x v := by
  have htan := posTangentConeAt_feasibleSet_eq_linearized hx hc hlicq
  have hne : (posTangentConeAt (feasibleSet c) x).Nonempty := by
    rw [htan]; exact ⟨0, zero_mem_linearizedTangentCone c x⟩
  have hclosed : IsClosed (posTangentConeAt (feasibleSet c) x) := by
    rw [htan]; exact isClosed_linearizedTangentCone c x
  have hconv : Convex ℝ (posTangentConeAt (feasibleSet c) x) := by
    rw [htan]; exact convex_linearizedTangentCone c x
  have hcone : ∀ r : ℝ, 0 ≤ r → ∀ u ∈ posTangentConeAt (feasibleSet c) x,
      r • u ∈ posTangentConeAt (feasibleSet c) x := by
    rw [htan]; intro r hr u hu; exact smul_mem_linearizedTangentCone hr hu
  rw [isPDSVelocity_iff, isMinNormSweepingVelocity_iff, regularNormalCone_of_mem hx]
  simp only [hx, true_and]
  exact eq_metricProj_iff_minNorm_sub_polarCone hne hclosed hconv hcone (f x) v

/-- Pointwise equivalence between PDS velocity and existence of a DCS multiplier for any velocity
vector `v` orthogonal to all active constraint gradients at a feasible LICQ point. -/
theorem isPDSVelocity_iff_exists_isDCSVelocity_of_tangent {c : Fin nc → H → ℝ} {f : H → H}
    {x v : H} (hx : x ∈ feasibleSet c) (hc : ∀ i : Fin nc, ContDiffAt ℝ 1 (c i) x)
    (hlicq : HasLICQAt c x)
    (htang : ∀ i : Fin nc, c i x = 0 → ⟪gradient (c i) x, v⟫_ℝ = 0) :
    IsPDSVelocity c f x v ↔ ∃ lam : Fin nc → ℝ, IsDCSVelocity c f x lam v := by
  have htan := posTangentConeAt_feasibleSet_eq_linearized hx hc hlicq
  have hne : (posTangentConeAt (feasibleSet c) x).Nonempty := by
    rw [htan]; exact ⟨0, zero_mem_linearizedTangentCone c x⟩
  have hclosed : IsClosed (posTangentConeAt (feasibleSet c) x) := by
    rw [htan]; exact isClosed_linearizedTangentCone c x
  have hconv : Convex ℝ (posTangentConeAt (feasibleSet c) x) := by
    rw [htan]; exact convex_linearizedTangentCone c x
  have hcone : ∀ r : ℝ, 0 ≤ r → ∀ u ∈ posTangentConeAt (feasibleSet c) x,
      r • u ∈ posTangentConeAt (feasibleSet c) x := by
    rw [htan]; intro r hr u hu; exact smul_mem_linearizedTangentCone hr hu
  constructor
  · intro hpds
    have hsweep := (isPDSVelocity_iff_isMinNormSweepingVelocity hx hc hlicq).1 hpds
    obtain ⟨⟨n, hn, hvn⟩, _⟩ := isMinNormSweepingVelocity_iff.1 hsweep
    obtain ⟨lam, hcomp, rfl⟩ := (mem_regularNormalCone_feasibleSet_iff hx hc hlicq n).1 hn
    dsimp only at hvn
    refine ⟨lam, isDCSVelocity_iff.2 ⟨?_, hcomp⟩⟩
    rw [← hvn, sub_neg_eq_add]
  · rintro ⟨lam, hdcs⟩
    obtain ⟨hv_eq, hcomp⟩ := isDCSVelocity_iff.1 hdcs
    have hn_mem :
        -gradSum c x lam ∈ Optimization.polarCone (posTangentConeAt (feasibleSet c) x) := by
      rw [← regularNormalCone_of_mem hx]
      exact (mem_regularNormalCone_feasibleSet_iff hx hc hlicq (-gradSum c x lam)).2
        ⟨lam, hcomp, rfl⟩
    have hv_mem : v ∈ posTangentConeAt (feasibleSet c) x := by
      rw [htan, mem_linearizedTangentCone_iff]
      intro i hi
      rw [htang i hi]
    have horth : ⟪v, -gradSum c x lam⟫_ℝ = 0 := by
      rw [gradSum_apply, inner_neg_right, inner_sum]
      have hzero : ∑ i : Fin nc, ⟪v, lam i • gradient (c i) x⟫_ℝ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [real_inner_smul_right, real_inner_comm]
        by_cases hi : c i x = 0
        · rw [htang i hi, mul_zero]
        · have hlam0 : lam i = 0 :=
            (mul_eq_zero.mp (complementarity_iff.1 (hcomp i)).2.2).resolve_left hi
          rw [hlam0, zero_mul]
      rw [hzero, neg_zero]
    have hdecomp : f x = v + (-gradSum c x lam) := by
      rw [hv_eq]
      abel
    have hproj :=
      (Optimization.moreau_decomp_metricProj_iff hne hclosed hconv hcone).2
        ⟨hv_mem, hn_mem, horth, hdecomp⟩
    exact isPDSVelocity_iff.2 ⟨hx, hproj.1⟩

/-- Pointwise equivalence between minimum-norm FOSwP velocity and existence of a DCS multiplier
for any velocity vector `v` orthogonal to all active constraint gradients at a feasible LICQ
point. -/
theorem isMinNormSweepingVelocity_iff_exists_isDCSVelocity_of_tangent {c : Fin nc → H → ℝ}
    {f : H → H} {x v : H} (hx : x ∈ feasibleSet c) (hc : ∀ i : Fin nc, ContDiffAt ℝ 1 (c i) x)
    (hlicq : HasLICQAt c x)
    (htang : ∀ i : Fin nc, c i x = 0 → ⟪gradient (c i) x, v⟫_ℝ = 0) :
    IsMinNormSweepingVelocity c f x v ↔ ∃ lam : Fin nc → ℝ, IsDCSVelocity c f x lam v :=
  (isPDSVelocity_iff_isMinNormSweepingVelocity hx hc hlicq).symm.trans
    (isPDSVelocity_iff_exists_isDCSVelocity_of_tangent hx hc hlicq htang)

/-! ### Trajectory-level equivalence (PDS, minimum-norm FOSwP, and DCS) -/

private lemma inner_gradient_eq_zero_of_feasible_trajectory {c : Fin nc → H → ℝ} {T : ℝ}
    {x : ℝ → H} {t : ℝ} {v : H}
    (hfeas : ∀ s ∈ Icc 0 T, x s ∈ feasibleSet c) (ht : t ∈ Ioo 0 T)
    (hderiv : HasDerivAt x v t) (hc : ∀ i : Fin nc, ContDiffAt ℝ 1 (c i) (x t))
    {i : Fin nc} (hi : c i (x t) = 0) :
    ⟪gradient (c i) (x t), v⟫_ℝ = 0 := by
  have hmin : IsLocalMin (fun s ↦ c i (x s)) t := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    have hcs : 0 ≤ c i (x s) := (mem_feasibleSet_iff.1 (hfeas s hs)) i
    linarith
  have hcomp : HasDerivAt (fun s ↦ c i (x s)) (fderiv ℝ (c i) (x t) v) t :=
    ((hc i).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hderiv
  have h0 : fderiv ℝ (c i) (x t) v = 0 := hmin.hasDerivAt_eq_zero hcomp
  rwa [inner_gradient_eq_fderiv]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma feasible_Icc_of_ae_feasible_Ioo {c : Fin nc → H → ℝ} {T : ℝ} {x : ℝ → H}
    (hT : 0 < T) (hc : ∀ i : Fin nc, Continuous (c i)) (hcont : ContinuousOn x (Icc 0 T))
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), x t ∈ feasibleSet c) :
    ∀ t ∈ Icc 0 T, x t ∈ feasibleSet c := by
  set S : Set ℝ := {s ∈ Ioo 0 T | x s ∈ feasibleSet c}
  have hcl : ∀ t ∈ Icc 0 T, t ∈ closure S := by
    intro t ht
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hUopen : IsOpen (Metric.ball t ε ∩ Ioo 0 T) := Metric.isOpen_ball.inter isOpen_Ioo
    have hUne : (Metric.ball t ε ∩ Ioo 0 T).Nonempty := by
      have ht_cl : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo hT.ne]
      exact mem_closure_iff.1 ht_cl (Metric.ball t ε) Metric.isOpen_ball
        (Metric.mem_ball_self hε)
    have hpos : 0 < volume (Metric.ball t ε ∩ Ioo 0 T) := hUopen.measure_pos volume hUne
    have hnull : volume ({s ∈ Ioo 0 T | x s ∉ feasibleSet c}) = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo] at hae
      have hEq :
          {s ∈ Ioo 0 T | x s ∉ feasibleSet c} =
            {s | ¬ (s ∈ Ioo 0 T → x s ∈ feasibleSet c)} := by
        ext s
        simp only [mem_ofPred_eq, not_imp]
      rw [hEq]
      exact hae
    by_contra hnone
    push Not at hnone
    have hsub : Metric.ball t ε ∩ Ioo 0 T ⊆ {s ∈ Ioo 0 T | x s ∉ feasibleSet c} := by
      intro s ⟨hsb, hso⟩
      refine ⟨hso, fun hsf ↦ ?_⟩
      have hdist : dist t s < ε := by simpa [Metric.mem_ball, dist_comm] using hsb
      exact not_lt_of_ge (hnone s ⟨hso, hsf⟩) hdist
    have hzero : volume (Metric.ball t ε ∩ Ioo 0 T) ≤ 0 := by
      calc volume (Metric.ball t ε ∩ Ioo 0 T)
          ≤ volume {s ∈ Ioo 0 T | x s ∉ feasibleSet c} := measure_mono hsub
        _ = 0 := hnull
    exact not_lt_of_ge hzero hpos
  intro t ht
  have hSsub : S ⊆ Icc 0 T := fun s hs ↦ Ioo_subset_Icc_self hs.1
  have hnebot : (𝓝[S] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl t ht)
  have htend : Tendsto x (𝓝[S] t) (𝓝 (x t)) :=
    (hcont t ht).mono_left (nhdsWithin_mono t hSsub)
  have hev : ∀ᶠ s in 𝓝[S] t, x s ∈ feasibleSet c :=
    eventually_nhdsWithin_of_forall fun _ hs ↦ hs.2
  exact (isClosed_feasibleSet hc).mem_of_tendsto htend hev

/-- Equivalence of PDS trajectories and minimum-norm FOSwP trajectories on `[0, T]` (`0 < T`)
under `C¹` constraints satisfying LICQ everywhere on the feasible set. -/
theorem isPDSTrajectory_iff_isMinNormFOSwPTrajectory {c : Fin nc → H → ℝ} {f : H → H} {T : ℝ}
    {x : ℝ → H} (hT : 0 < T) (hc : ∀ i : Fin nc, ContDiff ℝ 1 (c i))
    (hlicq : ∀ y ∈ feasibleSet c, HasLICQAt c y) :
    IsPDSTrajectory c f T x ↔ IsMinNormFOSwPTrajectory c f T x := by
  rw [isPDSTrajectory_def, isMinNormFOSwPTrajectory_def]
  constructor
  · rintro ⟨hcont, hfeas, hae⟩
    refine ⟨hcont, ?_⟩
    filter_upwards [hae] with t ⟨v, hderiv, hpds⟩
    have hx : x t ∈ feasibleSet c := (isPDSVelocity_iff.1 hpds).1
    exact ⟨v, hderiv,
      (isPDSVelocity_iff_isMinNormSweepingVelocity hx (fun i ↦ (hc i).contDiffAt)
        (hlicq (x t) hx)).1 hpds⟩
  · rintro ⟨hcont, hae⟩
    have hae_feas : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), x t ∈ feasibleSet c := by
      filter_upwards [hae] with t ⟨v, _, hsweep⟩
      obtain ⟨⟨n, hn, _⟩, _⟩ := isMinNormSweepingVelocity_iff.1 hsweep
      exact (mem_regularNormalCone_iff.1 hn).1
    have hfeas : ∀ t ∈ Icc 0 T, x t ∈ feasibleSet c :=
      feasible_Icc_of_ae_feasible_Ioo hT (fun i ↦ (hc i).continuous) hcont hae_feas
    refine ⟨hcont, hfeas, ?_⟩
    filter_upwards [hae] with t ⟨v, hderiv, hsweep⟩
    obtain ⟨⟨n, hn, _⟩, _⟩ := isMinNormSweepingVelocity_iff.1 hsweep
    have hx : x t ∈ feasibleSet c := (mem_regularNormalCone_iff.1 hn).1
    exact ⟨v, hderiv,
      (isPDSVelocity_iff_isMinNormSweepingVelocity hx (fun i ↦ (hc i).contDiffAt)
        (hlicq (x t) hx)).2 hsweep⟩

/-- Equivalence of PDS trajectories and DCS trajectories on `[0, T]` under `C¹` constraints
satisfying LICQ everywhere on the feasible set. -/
theorem isPDSTrajectory_iff_exists_isDCSTrajectory {c : Fin nc → H → ℝ} {f : H → H} {T : ℝ}
    {x : ℝ → H} (hc : ∀ i : Fin nc, ContDiff ℝ 1 (c i))
    (hlicq : ∀ y ∈ feasibleSet c, HasLICQAt c y) :
    IsPDSTrajectory c f T x ↔ ∃ lam : ℝ → Fin nc → ℝ, IsDCSTrajectory c f T x lam := by
  classical
  rw [isPDSTrajectory_def]
  constructor
  · rintro ⟨hcont, hfeas, hae⟩
    let P : ℝ → Prop := fun t ↦
      t ∈ Ioo 0 T ∧ ∃ v, HasDerivAt x v t ∧ IsPDSVelocity c f (x t) v
    have hchoose : ∀ t, P t →
        ∃ lam_t : Fin nc → ℝ,
          (∀ i : Fin nc, complementarity (c i (x t)) (lam_t i)) ∧
            HasDerivAt x (f (x t) + gradSum c (x t) lam_t) t := by
      intro t ⟨ht, v, hderiv, hpds⟩
      have hx : x t ∈ feasibleSet c := hfeas t (Ioo_subset_Icc_self ht)
      have htang : ∀ i : Fin nc, c i (x t) = 0 → ⟪gradient (c i) (x t), v⟫_ℝ = 0 :=
        fun i hi ↦ inner_gradient_eq_zero_of_feasible_trajectory hfeas ht hderiv
          (fun j ↦ (hc j).contDiffAt) hi
      obtain ⟨lam_t, hdcs⟩ :=
        (isPDSVelocity_iff_exists_isDCSVelocity_of_tangent hx (fun i ↦ (hc i).contDiffAt)
          (hlicq (x t) hx) htang).1 hpds
      obtain ⟨hv_eq, hcomp⟩ := isDCSVelocity_iff.1 hdcs
      exact ⟨lam_t, hcomp, hv_eq ▸ hderiv⟩
    let lam : ℝ → Fin nc → ℝ := fun t ↦
      if h : P t then Classical.choose (hchoose t h) else 0
    refine ⟨lam, ?_⟩
    rw [isDCSTrajectory_def]
    refine ⟨hcont, ?_, ?_⟩
    · intro t ht i
      by_cases hPt : P t
      · simp only [lam, hPt, ↓reduceDIte]
        exact (Classical.choose_spec (hchoose t hPt)).1 i
      · simp only [lam, hPt, ↓reduceDIte, Pi.zero_apply, complementarity_iff]
        exact ⟨(mem_feasibleSet_iff.1 (hfeas t ht)) i, le_rfl, mul_zero _⟩
    · have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), t ∈ Ioo 0 T :=
        ae_restrict_mem measurableSet_Ioo
      filter_upwards [hae_Ioo, hae] with t ht ⟨v, hderiv, hpds⟩
      have hPt : P t := ⟨ht, v, hderiv, hpds⟩
      simp only [lam, hPt, ↓reduceDIte]
      exact (Classical.choose_spec (hchoose t hPt)).2
  · rintro ⟨lam, hdcs⟩
    rw [isDCSTrajectory_def] at hdcs
    obtain ⟨hcont, hcomp, hae⟩ := hdcs
    have hfeas : ∀ t ∈ Icc 0 T, x t ∈ feasibleSet c := by
      intro t ht
      rw [mem_feasibleSet_iff]
      exact fun i ↦ (complementarity_iff.1 (hcomp t ht i)).1
    refine ⟨hcont, hfeas, ?_⟩
    have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), t ∈ Ioo 0 T :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [hae_Ioo, hae] with t ht hderiv
    have hx : x t ∈ feasibleSet c := hfeas t (Ioo_subset_Icc_self ht)
    have htang :
        ∀ i : Fin nc, c i (x t) = 0 →
          ⟪gradient (c i) (x t), f (x t) + gradSum c (x t) (lam t)⟫_ℝ = 0 :=
      fun i hi ↦ inner_gradient_eq_zero_of_feasible_trajectory hfeas ht hderiv
        (fun j ↦ (hc j).contDiffAt) hi
    have hpds : IsPDSVelocity c f (x t) (f (x t) + gradSum c (x t) (lam t)) :=
      (isPDSVelocity_iff_exists_isDCSVelocity_of_tangent hx (fun i ↦ (hc i).contDiffAt)
        (hlicq (x t) hx) htang).2
        ⟨lam t, isDCSVelocity_iff.2 ⟨rfl, hcomp t (Ioo_subset_Icc_self ht)⟩⟩
    exact ⟨f (x t) + gradSum c (x t) (lam t), hderiv, hpds⟩

/-- Trajectory-level equivalence of PDS with both minimum-norm FOSwP and DCS on `[0, T]`
(`0 < T`) under `C¹` constraints satisfying LICQ everywhere on the feasible set. -/
theorem pds_minNormFOSwP_dcs_equiv {c : Fin nc → H → ℝ} {f : H → H} {T : ℝ} {x : ℝ → H}
    (hT : 0 < T) (hc : ∀ i : Fin nc, ContDiff ℝ 1 (c i))
    (hlicq : ∀ y ∈ feasibleSet c, HasLICQAt c y) :
    (IsPDSTrajectory c f T x ↔ IsMinNormFOSwPTrajectory c f T x) ∧
      (IsPDSTrajectory c f T x ↔ ∃ lam : ℝ → Fin nc → ℝ, IsDCSTrajectory c f T x lam) :=
  ⟨isPDSTrajectory_iff_isMinNormFOSwPTrajectory hT hc hlicq,
    isPDSTrajectory_iff_exists_isDCSTrajectory hc hlicq⟩

/-- Three-way `List.TFAE` equivalence between PDS, minimum-norm FOSwP, and DCS trajectories on
`[0, T]` (`0 < T`) under `C¹` constraints satisfying LICQ everywhere on the feasible set. -/
theorem prop1_systems_tfae {c : Fin nc → H → ℝ} {f : H → H} {T : ℝ} {x : ℝ → H}
    (hT : 0 < T) (hc : ∀ i : Fin nc, ContDiff ℝ 1 (c i))
    (hlicq : ∀ y ∈ feasibleSet c, HasLICQAt c y) :
    List.TFAE [
      IsPDSTrajectory c f T x,
      IsMinNormFOSwPTrajectory c f T x,
      ∃ lam : ℝ → Fin nc → ℝ, IsDCSTrajectory c f T x lam
    ] := by
  have h12 := isPDSTrajectory_iff_isMinNormFOSwPTrajectory (f := f) (x := x) hT hc hlicq
  have h13 := isPDSTrajectory_iff_exists_isDCSTrajectory (f := f) (T := T) (x := x) hc hlicq
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_finish

end HilbertEquivalence

end Papers.arxiv_2404_05367
