module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2410_09214.PolytopeBoundary
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.BoundedVariation.DensityEstimates
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Cauchy's Tetrahedron Argument for Classical Balance Laws

This module formalizes Cauchy's classical tetrahedron argument for integral balance laws on open
domains `Ω ⊆ ℝⁿ`. Given a bounded production `p ∈ L^∞(Ω)` and a flux density `f(x, ν)`
that is continuous in position `x ∈ Ω` for each unit normal `ν` (without assuming any a priori
continuity or regularity of `f` in `ν`) and satisfies the balance law

`∫_U p(x) dx = ∫_{∂U} f(x, ν_U(x)) dH^{n-1}(x)`

on every nonempty bounded open polytope `U Subset Ω` with interior unit normal `ν_U`, there exists a
unique continuous vector field `F: ℝⁿ → ℝⁿ` on `Ω` such that `f(x, ν) = ⟪F(x), ν⟫` for all
`x ∈ Ω` and all unit vectors `ν`. The polytope boundary geometry and converse Gauss–Green formula
for `C¹` vector fields live in `Papers.arxiv_2410_09214.PolytopeBoundary`.

## Main declarations

* `cauchy_flux_density_neg`: pillbox action-reaction law
  `f(x, -u) = -f(x, u)`.
* `cauchy_tetrahedron` and
  `cauchy_tetrahedron_unique`: existence and uniqueness on `Ω` of
  the continuous Cauchy flux vector field `F` representing `f(x, ν) = ⟪F(x), ν⟫`.
* `polynomialFluxFieldFinTwo` and
  `exists_nonconstant_cauchy_tetrahedron_witness_finTwo`: concrete
  non-constant smooth witness inhabiting all hypotheses of `cauchy_tetrahedron` on the open unit
  disk in `ℝ²`.

## Source correspondence

* Section 6.1: classical balance law Eq. (6.2)
   modeled via `IsOpenPolytopeIn` and `interiorUnitNormal`.
* Theorem 6.1: `cauchy_tetrahedron` and `cauchy_tetrahedron_unique`, proved via
  `cauchy_flux_density_neg` and simplex balance estimates.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_09214

open MeasureTheory

open Filter Metric Module Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Cauchy's pillbox, simplex balance, and tetrahedron theorem -/

section CauchyTetrahedronProof

/-- Any open polytope `U` has finite `(n - 1)`-dimensional Hausdorff measure on its frontier. -/
private lemma measure_frontier_openPolytope_lt_top {n : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpenPolytopeIn Ω U) :
    μHE[n - 1] (frontier U) < ∞ := by
  have hmap := hU.map_variationMeasure_eq_restrict_frontier
  have hu : LocallyIntegrableOn
      (U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) ⊤ volume :=
    ((locallyIntegrable_const (1 : ℝ)).indicator hU.isOpen.measurableSet).locallyIntegrableOn ⊤
  have hfin : ∀ K, IsCompact K →
      K ⊆ ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) →
      ∃ V : Opens (EuclideanSpace ℝ (Fin n)),
        K ⊆ (V : Set (EuclideanSpace ℝ (Fin n))) ∧
        TauCeti.totalVariationOn volume V
          (U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) ≠ ∞ :=
    fun K _ _ ↦ ⟨⊤, subset_univ K, by rw [← TauCeti.perimeter_def]; exact hU.perimeter_lt_top.ne⟩
  have h1 := congrArg (fun m ↦ m univ) hmap
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    TauCeti.variationMeasure_univ hu hfin, ← TauCeti.perimeter_def,
    Measure.restrict_apply_univ] at h1
  exact h1 ▸ hU.perimeter_lt_top

/-- Volume bound for `p ∈ L^∞(Ω)` on any open polytope `IsOpenPolytopeIn Ω U`. -/
private lemma abs_setIntegral_le_eLpNormEssSup_mul_volume {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : MemLp p ∞ (volume.restrict Ω))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpenPolytopeIn Ω U) :
    |∫ x in U, p x| ≤ (eLpNorm p ∞ (volume.restrict Ω)).toReal * volume.real U := by
  set M := (eLpNorm p ∞ (volume.restrict Ω)).toReal
  have htop : eLpNormEssSup p (volume.restrict Ω) < ∞ := by
    have h := hp.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top hp.aestronglyMeasurable] at h
  have haeΩ : ∀ᵐ x ∂volume.restrict Ω, ‖p x‖ ≤ M := by
    have hM_eq : M = (eLpNormEssSup p (volume.restrict Ω)).toReal := by
      dsimp only [M]
      rw [eLpNorm_exponent_top hp.aestronglyMeasurable]
    rw [hM_eq]
    filter_upwards [ae_le_eLpNormEssSup (f := p) (μ := volume.restrict Ω)] with x hx
    rw [← ENNReal.ofReal_le_iff_le_toReal htop.ne, ofReal_norm]
    exact hx
  have haeU : ∀ᵐ x ∂volume.restrict U, ‖p x‖ ≤ M :=
    ae_restrict_of_ae_restrict_of_subset hU.subset haeΩ
  have hvol_lt : volume U < ∞ :=
    lt_of_le_of_lt (measure_mono subset_closure) hU.isCompact_closure.measure_lt_top
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const_ae hvol_lt haeU

/-- Surface average continuity estimate: if `g` is continuous on `Ω` and `x₀ ∈ Ω`, then as a
measurable set `S` with `0 < μHE[n - 1] S < ∞` shrinks into small balls around `x₀`, the average
`(μHE[n - 1]).real S ⁻¹ * ∫ x in S, g x ∂μHE[n - 1]` tends to `g x₀`. -/
private lemma abs_div_setIntegral_sub_le_of_subset_ball {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {δ η : ℝ}
    (hg : ∀ x ∈ ball x₀ δ, |g x - g x₀| ≤ η)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSm : MeasurableSet S)
    (hS_sub : S ⊆ ball x₀ δ) (hS_cont : ContinuousOn g S)
    (hS_pos : 0 < μHE[n - 1] S) (hS_lt : μHE[n - 1] S < ∞) :
    |(∫ x in S, g x ∂μHE[n - 1]) / (μHE[n - 1]).real S - g x₀| ≤ η := by
  have hreal_pos : 0 < (μHE[n - 1]).real S := ENNReal.toReal_pos hS_pos.ne' hS_lt.ne
  have hint_g : IntegrableOn g S μHE[n - 1] :=
    ⟨hS_cont.aestronglyMeasurable hSm, .restrict_of_bounded (|g x₀| + η) hS_lt (by
      filter_upwards [ae_restrict_mem hSm] with x hx
      rw [Real.norm_eq_abs]
      have := hg x (hS_sub hx)
      linarith [abs_sub_abs_le_abs_sub (g x) (g x₀)])⟩
  have hint_c : IntegrableOn (fun _ ↦ g x₀) S μHE[n - 1] :=
    integrableOn_const hS_lt.ne
  have hdiff : (∫ x in S, g x ∂μHE[n - 1]) / (μHE[n - 1]).real S - g x₀ =
      (∫ x in S, (g x - g x₀) ∂μHE[n - 1]) / (μHE[n - 1]).real S := by
    rw [integral_sub hint_g hint_c, setIntegral_const, smul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hreal_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hreal_pos, div_le_iff₀ hreal_pos, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hS_lt fun x hx ↦ by
    rw [Real.norm_eq_abs]
    exact hg x (hS_sub hx)

/-- **Cauchy's pillbox action-reaction law (`f(x, -u) = -f(x, u)`).** Under the hypotheses of
Cauchy's tetrahedron theorem, shrinking a thin coordinate cylinder centered at `x₀ ∈ Ω`
aligned with any unit vector `u` (`‖u‖ = 1`) with thickness `h = r²` and lateral half-width `r`
yields `f x₀ (-u) = -f x₀ u`. -/
theorem cauchy_flux_density_neg {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : MemLp p ∞ (volume.restrict Ω))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ∀ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → ContinuousOn (fun x ↦ f x ν) Ω)
    (hbal : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpenPolytopeIn Ω U →
      ∫ x in U, p x = ∫ x in frontier U, f x (interiorUnitNormal U x) ∂μHE[n - 1])
    {x₀ u : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hu : ‖u‖ = 1) :
    f x₀ (-u) = -f x₀ u := by
  classical
  have hn0 : 0 < n := by
    by_contra h0
    have hn_zero : n = 0 := by omega
    subst hn_zero
    have hu0 : u = 0 := Subsingleton.elim u 0
    simp [hu0] at hu
  let i₀ : Fin n := ⟨0, hn0⟩
  have horth : Orthonormal ℝ
      (({i₀} : Set (Fin n)).domRestrict (fun _ : Fin n ↦ u)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j, hj⟩ ⟨k, hk⟩
    rw [mem_singleton_iff] at hj hk
    subst hj hk
    simp [hu]
  obtain ⟨b, hb0⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hbu : b i₀ = u := hb0 i₀ (mem_singleton i₀)
  obtain ⟨R₀, hR₀_pos, hball_Ω⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  set K₀ := closedBall x₀ (R₀ / 2)
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall x₀ (R₀ / 2)
  have hK₀_sub : K₀ ⊆ Ω := (closedBall_subset_ball (half_lt_self hR₀_pos)).trans hball_Ω
  have hB_ex (ν : EuclideanSpace ℝ (Fin n)) (hν : ‖ν‖ = 1) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K₀, |f x ν| ≤ C := by
    obtain ⟨C, hC⟩ := hK₀_comp.exists_bound_of_continuousOn ((hf_cont ν hν).mono hK₀_sub)
    refine ⟨max C 0, le_max_right C 0, fun x hx ↦ ?_⟩
    exact (Real.norm_eq_abs _ ▸ hC x hx).trans (le_max_left C 0)
  choose C_pos hC_pos0 hC_pos using fun j : Fin n ↦ hB_ex (b j) (b.norm_eq_one j)
  choose C_neg hC_neg0 hC_neg using fun j : Fin n ↦ hB_ex (-b j) (by simp [b.norm_eq_one j])
  set B : ℝ := ∑ j : Fin n, (C_pos j + C_neg j)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ add_nonneg (hC_pos0 j) (hC_neg0 j)
  set M_p : ℝ := (eLpNorm p ∞ (volume.restrict Ω)).toReal
  have hMp_nonneg : 0 ≤ M_p := ENNReal.toReal_nonneg
  suffices hzero : f x₀ u + f x₀ (-u) = 0 by linarith
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq, sub_zero]
  have hfu_cont : ContinuousAt (fun x ↦ f x u) x₀ :=
    (hf_cont u hu).continuousAt (Ω.isOpen.mem_nhds hx₀)
  have hfnu_cont : ContinuousAt (fun x ↦ f x (-u)) x₀ :=
    (hf_cont (-u) (by simpa using hu)).continuousAt (Ω.isOpen.mem_nhds hx₀)
  obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousAt_iff.mp hfu_cont (ε / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuousAt_iff.mp hfnu_cont (ε / 4) (by positivity)
  set δ₀ := min (R₀ / 2) (min δ₁ δ₂)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hR₀_pos) (lt_min hδ₁ hδ₂)
  set r : ℝ := min (min (1 / 2) (δ₀ / (2 * (n : ℝ))))
    ((ε / 4) / (M_p + (2 * (n : ℝ) * B) + 1))
  have hr_pos : 0 < r := by
    refine lt_min (lt_min (by norm_num) ?_) ?_
    · exact div_pos hδ₀_pos (by positivity)
    · exact div_pos (by positivity) (by positivity)
  have hr_lt_half : r ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_δ₀ : r ≤ δ₀ / (2 * (n : ℝ)) := (min_le_left _ _).trans (min_le_right _ _)
  have hr_err : r * (M_p + 2 * (n : ℝ) * B + 1) ≤ ε / 4 := by
    have hle : r ≤ (ε / 4) / (M_p + (2 * (n : ℝ) * B) + 1) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  set h : ℝ := r ^ 2
  have hh_pos : 0 < h := sq_pos_of_pos hr_pos
  have hhr : h ≤ r := by nlinarith
  let e2n : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
    (finCongr (two_mul n)).trans finSumFinEquiv.symm
  let w : Fin n → ℝ := fun j ↦ if j = i₀ then h else r
  have hw_pos (j : Fin n) : 0 < w j := by by_cases hj : j = i₀ <;> simp [w, hj, hh_pos, hr_pos]
  have hw_le_r (j : Fin n) : w j ≤ r := by by_cases hj : j = i₀ <;> simp [w, hj, hhr]
  let νP : Fin (2 * n) → EuclideanSpace ℝ (Fin n) := fun k ↦
    match e2n k with
    | Sum.inl j => b j
    | Sum.inr j => -b j
  let cP : Fin (2 * n) → ℝ := fun k ↦
    match e2n k with
    | Sum.inl j => ⟪x₀, b j⟫ - w j
    | Sum.inr j => -⟪x₀, b j⟫ - w j
  have hνP_norm (k : Fin (2 * n)) : ‖νP k‖ = 1 := by
    rcases hk : e2n k with j | j <;> simp [νP, hk, b.norm_eq_one j]
  set P : Set (EuclideanSpace ℝ (Fin n)) := ⋂ k : Fin (2 * n), {x | cP k < ⟪x, νP k⟫}
  have hP_mem_iff (x : EuclideanSpace ℝ (Fin n)) :
      x ∈ P ↔ ∀ j : Fin n, |⟪x - x₀, b j⟫| < w j := by
    simp only [P, mem_iInter, mem_ofPred_eq]
    refine ⟨fun hx j ↦ abs_lt.mpr ⟨?_, ?_⟩, fun hx k ↦ ?_⟩
    · have h1 := hx (e2n.symm (Sum.inl j))
      simp only [νP, cP, Equiv.apply_symm_apply, inner_sub_left] at h1 ⊢
      linarith
    · have h2 := hx (e2n.symm (Sum.inr j))
      simp only [νP, cP, Equiv.apply_symm_apply, inner_neg_right, inner_sub_left] at h2 ⊢
      linarith
    · rcases hk : e2n k with j | j
      · have hj := (abs_lt.mp (hx j)).1
        simp only [νP, cP, hk, inner_sub_left] at hj ⊢
        linarith
      · have hj := (abs_lt.mp (hx j)).2
        simp only [νP, cP, hk, inner_neg_right, inner_sub_left] at hj ⊢
        linarith
  have hx₀P : x₀ ∈ P := (hP_mem_iff x₀).mpr fun j ↦ by simp [hw_pos j]
  have hclosP_iff (x : EuclideanSpace ℝ (Fin n)) :
      x ∈ closure P ↔ ∀ j : Fin n, |⟪x - x₀, b j⟫| ≤ w j := by
    rw [closure_iInter_halfSpace_eq νP cP ⟨x₀, hx₀P⟩]
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun hx j ↦ abs_le.mpr ⟨?_, ?_⟩, fun hx k ↦ ?_⟩
    · have h1 := hx (e2n.symm (Sum.inl j))
      simp only [νP, cP, Equiv.apply_symm_apply, inner_sub_left] at h1 ⊢; linarith
    · have h2 := hx (e2n.symm (Sum.inr j))
      simp only [νP, cP, Equiv.apply_symm_apply, inner_neg_right, inner_sub_left] at h2 ⊢; linarith
    · rcases hk : e2n k with j | j
      · have hj := (abs_le.mp (hx j)).1
        simp only [νP, cP, hk, inner_sub_left] at hj ⊢; linarith
      · have hj := (abs_le.mp (hx j)).2
        simp only [νP, cP, hk, inner_neg_right, inner_sub_left] at hj ⊢; linarith
  have hclosP_dist (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closure P) :
      dist x x₀ < δ₀ := by
    rw [dist_eq_norm]
    have h1 : ‖x - x₀‖ ≤ ∑ j : Fin n, |⟪b j, x - x₀⟫| := by
      conv_lhs => rw [← b.sum_repr' (x - x₀)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      simp [norm_smul, b.norm_eq_one j]
    have h2 : ∑ j : Fin n, |⟪b j, x - x₀⟫| ≤ (n : ℝ) * r := by
      calc ∑ j : Fin n, |⟪b j, x - x₀⟫|
          ≤ ∑ _j : Fin n, r := Finset.sum_le_sum fun j _ ↦ by
            rw [real_inner_comm]
            exact ((hclosP_iff x).mp hx j).trans (hw_le_r j)
        _ = (n : ℝ) * r := by simp
    have h3 : (n : ℝ) * r < δ₀ := by
      have : (n : ℝ) * r ≤ δ₀ / 2 := by
        have := mul_le_mul_of_nonneg_left hr_δ₀ (Nat.cast_nonneg n)
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
        calc (n : ℝ) * r ≤ (n : ℝ) * (δ₀ / (2 * (n : ℝ))) := this
          _ = δ₀ / 2 := by field_simp
      linarith
    exact (h1.trans h2).trans_lt h3
  have hclosP_K₀ : closure P ⊆ K₀ := fun x hx ↦
    ball_subset_closedBall ((hclosP_dist x hx).trans_le (min_le_left _ _))
  have hP_poly : IsOpenPolytopeIn Ω P :=
    isOpenPolytopeIn_iff.mpr
      ⟨⟨x₀, hx₀P⟩, isBounded_closedBall.subset (subset_closure.trans hclosP_K₀),
        hclosP_K₀.trans hK₀_sub, 2 * n, νP, cP, hνP_norm, rfl⟩
  have hpairP : Pairwise fun k₁ k₂ ↦ (νP k₁, cP k₁) ≠ (νP k₂, cP k₂) := by
    intro k₁ k₂ hk hEq
    have hνeq : νP k₁ = νP k₂ := congrArg Prod.fst hEq
    apply hk; apply e2n.injective
    rcases h1 : e2n k₁ with j₁ | j₁ <;> rcases h2 : e2n k₂ with j₂ | j₂
    · simp only [νP, h1, h2] at hνeq
      exact congrArg Sum.inl (b.toBasis.injective hνeq)
    · simp only [νP, h1, h2] at hνeq
      have hip : ⟪b j₁, b j₂⟫ = -1 := by
        calc ⟪b j₁, b j₂⟫ = ⟪-b j₂, b j₂⟫ := by rw [hνeq]
          _ = -1 := by rw [inner_neg_left, real_inner_self_eq_norm_sq, b.norm_eq_one]; ring
      by_cases hj : j₁ = j₂
      · subst hj; rw [real_inner_self_eq_norm_sq, b.norm_eq_one] at hip; norm_num at hip
      · rw [b.inner_eq_zero hj] at hip; norm_num at hip
    · simp only [νP, h1, h2] at hνeq
      have hip : ⟪b j₁, b j₂⟫ = -1 := by
        calc ⟪b j₁, b j₂⟫ = ⟪b j₁, -b j₁⟫ := by rw [← hνeq]
          _ = -1 := by rw [inner_neg_right, real_inner_self_eq_norm_sq, b.norm_eq_one]; ring
      by_cases hj : j₁ = j₂
      · subst hj; rw [real_inner_self_eq_norm_sq, b.norm_eq_one] at hip; norm_num at hip
      · rw [b.inner_eq_zero hj] at hip; norm_num at hip
    · simp only [νP, h1, h2, neg_inj] at hνeq
      exact congrArg Sum.inr (b.toBasis.injective hνeq)
  have hsplit := (map_variationMeasure_and_setIntegral_frontier_of_pairwise_ne
    hP_poly νP cP hνP_norm rfl hpairP).2
  set F_cl : Fin (2 * n) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ closure P ∩ {x | ⟪x, νP k⟫ = cP k}
  have hFcl_lt (k : Fin (2 * n)) : μHE[n - 1] (F_cl k) < ∞ := by
    have hfront : F_cl k ⊆ frontier P := by
      rw [frontier_iInter_halfSpace_eq νP cP ⟨x₀, hx₀P⟩]
      exact subset_iUnion F_cl k
    exact lt_of_le_of_lt (measure_mono hfront) (measure_frontier_openPolytope_lt_top hP_poly)
  have hArea_eq (j : Fin n) :
      (μHE[n - 1]).real (F_cl (e2n.symm (Sum.inl j))) =
        (μHE[n - 1]).real (F_cl (e2n.symm (Sum.inr j))) := by
    have hGG := setIntegral_neg_trace_fderiv_eq_frontier_openPolytope
      (F := fun _ ↦ b j) contDiffOn_const hP_poly
    have hGG_zero : ∫ _x in P, (-LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ b j) _x : _ →ₗ[ℝ] _)) = 0 := by
      simp [fderiv_const_apply]
    rw [hGG_zero] at hGG
    rw [hsplit (fun _ ν ↦ ⟪b j, ν⟫) (fun k ↦ integrableOn_const (hFcl_lt k).ne)] at hGG
    rw [← e2n.symm.sum_comp] at hGG
    simp only [Fintype.sum_sum_type] at hGG
    have hsum1 : ∑ i : Fin n, ∫ _x in F_cl (e2n.symm (Sum.inl i)),
        ⟪b j, νP (e2n.symm (Sum.inl i))⟫ ∂μHE[n - 1] =
        (μHE[n - 1]).real (F_cl (e2n.symm (Sum.inl j))) := by
      rw [Finset.sum_eq_single j]
      · simp [νP, b.norm_eq_one]
      · intro i _ hij
        simp [νP, b.inner_eq_zero (Ne.symm hij)]
      · simp
    have hsum2 : ∑ i : Fin n, ∫ _x in F_cl (e2n.symm (Sum.inr i)),
        ⟪b j, νP (e2n.symm (Sum.inr i))⟫ ∂μHE[n - 1] =
        -(μHE[n - 1]).real (F_cl (e2n.symm (Sum.inr j))) := by
      rw [Finset.sum_eq_single j]
      · simp [νP, inner_neg_right, b.norm_eq_one]
      · intro i _ hij
        simp [νP, inner_neg_right, b.inner_eq_zero (Ne.symm hij)]
      · simp
    change (0 : ℝ) =
        (∑ a : Fin n, ∫ x in F_cl (e2n.symm (Sum.inl a)),
          ⟪b j, νP (e2n.symm (Sum.inl a))⟫ ∂μHE[n - 1]) +
        (∑ a : Fin n, ∫ x in F_cl (e2n.symm (Sum.inr a)),
          ⟪b j, νP (e2n.symm (Sum.inr a))⟫ ∂μHE[n - 1]) at hGG
    rw [hsum1, hsum2] at hGG
    linarith
  have hArea_vol (j : Fin n) :
      2 * w j * (μHE[n - 1]).real (F_cl (e2n.symm (Sum.inl j))) = volume.real P := by
    let L_j : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (ContinuousLinearMap.toSpanSingleton ℝ (b j)).comp (innerSL ℝ (b j))
    let G_j : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ L_j (x - x₀)
    have hGj_diff (x : EuclideanSpace ℝ (Fin n)) : HasFDerivAt G_j L_j x := by
      have h1 : HasFDerivAt (fun y ↦ L_j (y - x₀))
          (L_j.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
        L_j.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
      simpa [G_j] using h1
    have htr_Lj : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (L_j : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = 1 := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
      simp only [Matrix.trace, Matrix.diag]
      rw [Finset.sum_eq_single j]
      · have hLbj : L_j (b j) = b j := by
          simp [L_j, b.norm_eq_one]
        simp [LinearMap.toMatrix_apply, hLbj]
      · intro i _ hij
        have hLbi : L_j (b i) = 0 := by
          simp [L_j, b.inner_eq_zero hij.symm]
        simp [LinearMap.toMatrix_apply, hLbi]
      · simp
    have hGj_contDiff : ContDiff ℝ 1 G_j :=
      L_j.contDiff.comp (contDiff_id.sub contDiff_const)
    have hGG := setIntegral_neg_trace_fderiv_eq_frontier_openPolytope
      hGj_contDiff.contDiffOn hP_poly
    have hLHS : ∫ _x in P, (-LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ G_j _x : _ →ₗ[ℝ] _)) = -volume.real P := by
      have h1 : ∀ x, fderiv ℝ G_j x = L_j := fun x ↦ (hGj_diff x).fderiv
      simp [h1, htr_Lj]
    have hGj_int (k : Fin (2 * n)) :
        IntegrableOn (fun x ↦ ⟪G_j x, νP k⟫) (F_cl k) μHE[n - 1] := by
      have hcomp : IsCompact (F_cl k) :=
        hP_poly.isCompact_closure.inter_right (isClosed_eq (by fun_prop) continuous_const)
      have hcont_k : Continuous (fun x ↦ ⟪G_j x, νP k⟫) :=
        hGj_contDiff.continuous.inner continuous_const
      obtain ⟨C_G, hC_G⟩ := hcomp.exists_bound_of_continuousOn hcont_k.continuousOn
      exact ⟨hcont_k.continuousOn.aestronglyMeasurable hcomp.measurableSet,
        .restrict_of_bounded C_G (hFcl_lt k) (by
          filter_upwards [ae_restrict_mem hcomp.measurableSet] with x hx
          exact hC_G x hx)⟩
    rw [hLHS, hsplit (fun x ν ↦ ⟪G_j x, ν⟫) hGj_int, ← e2n.symm.sum_comp] at hGG
    simp only [Fintype.sum_sum_type] at hGG
    have hsum_inl : ∑ i : Fin n, ∫ x in F_cl (e2n.symm (Sum.inl i)),
        ⟪G_j x, νP (e2n.symm (Sum.inl i))⟫ ∂μHE[n - 1] =
        -w j * (μHE[n - 1]).real (F_cl (e2n.symm (Sum.inl j))) := by
      rw [Finset.sum_eq_single j]
      · have hcongr : ∫ x in F_cl (e2n.symm (Sum.inl j)),
            ⟪G_j x, νP (e2n.symm (Sum.inl j))⟫ ∂μHE[n - 1] =
            ∫ _x in F_cl (e2n.symm (Sum.inl j)), (-w j) ∂μHE[n - 1] := by
          refine setIntegral_congr_fun
            (isClosed_closure.measurableSet.inter
              (measurableSet_eq_fun (by fun_prop) measurable_const)) fun x hx ↦ ?_
          have hxk : ⟪x, b j⟫ = ⟪x₀, b j⟫ - w j := by
            simpa [F_cl, νP, cP] using hx.2
          have hsub : ⟪b j, x - x₀⟫ = -w j := by
            rw [real_inner_comm, inner_sub_left, hxk]; ring
          have hGb : ⟪G_j x, νP (e2n.symm (Sum.inl j))⟫ = -w j := by
            simp only [G_j, L_j, νP, Equiv.apply_symm_apply, ContinuousLinearMap.coe_comp,
              Function.comp_apply, innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply,
              hsub, real_inner_smul_left]
            rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
          exact hGb
        rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
      · intro i _ hij
        have hzero : ∀ x, ⟪G_j x, νP (e2n.symm (Sum.inl i))⟫ = 0 := fun x ↦ by
          simp [G_j, L_j, νP, inner_smul_left, b.inner_eq_zero (Ne.symm hij)]
        simp [hzero]
      · simp
    have hsum_inr : ∑ i : Fin n, ∫ x in F_cl (e2n.symm (Sum.inr i)),
        ⟪G_j x, νP (e2n.symm (Sum.inr i))⟫ ∂μHE[n - 1] =
        -w j * (μHE[n - 1]).real (F_cl (e2n.symm (Sum.inr j))) := by
      rw [Finset.sum_eq_single j]
      · have hcongr : ∫ x in F_cl (e2n.symm (Sum.inr j)),
            ⟪G_j x, νP (e2n.symm (Sum.inr j))⟫ ∂μHE[n - 1] =
            ∫ _x in F_cl (e2n.symm (Sum.inr j)), (-w j) ∂μHE[n - 1] := by
          refine setIntegral_congr_fun
            (isClosed_closure.measurableSet.inter
              (measurableSet_eq_fun (by fun_prop) measurable_const)) fun x hx ↦ ?_
          have hxk : -⟪x, b j⟫ = -⟪x₀, b j⟫ - w j := by
            simpa [F_cl, νP, cP, inner_neg_right] using hx.2
          have hsub : ⟪b j, x - x₀⟫ = w j := by
            rw [real_inner_comm, inner_sub_left]; linarith
          have hGb : ⟪G_j x, νP (e2n.symm (Sum.inr j))⟫ = -w j := by
            simp only [G_j, L_j, νP, Equiv.apply_symm_apply, ContinuousLinearMap.coe_comp,
              Function.comp_apply, innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply,
              hsub, inner_neg_right, real_inner_smul_left]
            rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
          exact hGb
        rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
      · intro i _ hij
        have hzero : ∀ x, ⟪G_j x, νP (e2n.symm (Sum.inr i))⟫ = 0 := fun x ↦ by
          simp [G_j, L_j, νP, inner_neg_right, inner_smul_left, b.inner_eq_zero (Ne.symm hij)]
        simp [hzero]
      · simp
    change -volume.real P =
        (∑ a : Fin n, ∫ x in F_cl (e2n.symm (Sum.inl a)),
          ⟪G_j x, νP (e2n.symm (Sum.inl a))⟫ ∂μHE[n - 1]) +
        (∑ a : Fin n, ∫ x in F_cl (e2n.symm (Sum.inr a)),
          ⟪G_j x, νP (e2n.symm (Sum.inr a))⟫ ∂μHE[n - 1]) at hGG
    rw [hsum_inl, hsum_inr, ← hArea_eq j] at hGG
    linarith
  have hvolP_pos : 0 < volume.real P :=
    ENNReal.toReal_pos (hP_poly.isOpen.measure_ne_zero volume ⟨x₀, hx₀P⟩)
      (lt_of_le_of_lt (measure_mono subset_closure) hP_poly.isCompact_closure.measure_lt_top).ne
  set A₀ := (μHE[n - 1]).real (F_cl (e2n.symm (Sum.inl i₀)))
  have hA₀_vol : 2 * h * A₀ = volume.real P := by
    simpa [A₀, w] using hArea_vol i₀
  have hA₀_pos : 0 < A₀ := by
    by_contra hle; push Not at hle
    have : 2 * h * A₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  have hf_int (k : Fin (2 * n)) :
      IntegrableOn (fun x ↦ f x (νP k)) (F_cl k) μHE[n - 1] := by
    have hcomp : IsCompact (F_cl k) :=
      hP_poly.isCompact_closure.inter_right (isClosed_eq (by fun_prop) continuous_const)
    have hcont_k : ContinuousOn (fun x ↦ f x (νP k)) (F_cl k) :=
      (hf_cont (νP k) (hνP_norm k)).mono (inter_subset_left.trans hP_poly.closure_subset)
    obtain ⟨C_f, hC_f⟩ := hcomp.exists_bound_of_continuousOn hcont_k
    exact ⟨hcont_k.aestronglyMeasurable hcomp.measurableSet,
      .restrict_of_bounded C_f (hFcl_lt k) (by
        filter_upwards [ae_restrict_mem hcomp.measurableSet] with x hx
        exact hC_f x hx)⟩
  have hbalP := hbal P hP_poly
  rw [hsplit f hf_int, ← e2n.symm.sum_comp] at hbalP
  simp only [Fintype.sum_sum_type] at hbalP
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hbalP
  set I_pos := ∫ x in F_cl (e2n.symm (Sum.inl i₀)), f x u ∂μHE[n - 1]
  set I_neg := ∫ x in F_cl (e2n.symm (Sum.inr i₀)), f x (-u) ∂μHE[n - 1]
  have hI_pos_eq : ∫ x in F_cl (e2n.symm (Sum.inl i₀)),
      f x (νP (e2n.symm (Sum.inl i₀))) ∂μHE[n - 1] = I_pos := by
    simp [I_pos, νP, hbu]
  have hI_neg_eq : ∫ x in F_cl (e2n.symm (Sum.inr i₀)),
      f x (νP (e2n.symm (Sum.inr i₀))) ∂μHE[n - 1] = I_neg := by
    simp [I_neg, νP, hbu]
  change ∫ x in P, p x =
      (∫ x in F_cl (e2n.symm (Sum.inl i₀)), f x (νP (e2n.symm (Sum.inl i₀))) ∂μHE[n - 1]) +
      (∑ j ∈ Finset.univ.erase i₀,
        ∫ x in F_cl (e2n.symm (Sum.inl j)), f x (νP (e2n.symm (Sum.inl j))) ∂μHE[n - 1]) +
      ((∫ x in F_cl (e2n.symm (Sum.inr i₀)), f x (νP (e2n.symm (Sum.inr i₀))) ∂μHE[n - 1]) +
      ∑ j ∈ Finset.univ.erase i₀,
        ∫ x in F_cl (e2n.symm (Sum.inr j)), f x (νP (e2n.symm (Sum.inr j))) ∂μHE[n - 1]) at hbalP
  rw [hI_pos_eq, hI_neg_eq] at hbalP
  have hArea_lat (j : Fin n) (hj : j ≠ i₀) :
      (μHE[n - 1]).real (F_cl (e2n.symm (Sum.inl j))) = r * A₀ := by
    have h1 := hArea_vol j
    simp only [w, ite_eq_right_iff.mpr (fun h ↦ absurd h hj)] at h1
    rw [← hA₀_vol] at h1
    have hr_ne : 2 * r ≠ 0 := by positivity
    have : 2 * r * (μHE[n - 1]).real (F_cl (e2n.symm (Sum.inl j))) = 2 * r * (r * A₀) := by
      rw [h1]; ring
    exact mul_left_cancel₀ hr_ne this
  have hlat_pos_le : |∑ j ∈ Finset.univ.erase i₀,
      ∫ x in F_cl (e2n.symm (Sum.inl j)), f x (νP (e2n.symm (Sum.inl j))) ∂μHE[n - 1]| ≤
      (∑ j : Fin n, C_pos j) * (r * A₀) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.univ.erase i₀,
          |∫ x in F_cl (e2n.symm (Sum.inl j)), f x (νP (e2n.symm (Sum.inl j))) ∂μHE[n - 1]|
        ≤ ∑ j ∈ Finset.univ.erase i₀, C_pos j * (r * A₀) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [← hArea_lat j (Finset.mem_erase.mp hj).1, ← Real.norm_eq_abs]
          refine norm_setIntegral_le_of_norm_le_const (hFcl_lt _) fun x hx ↦ ?_
          simp only [νP, Equiv.apply_symm_apply, Real.norm_eq_abs]
          exact hC_pos j x (hclosP_K₀ hx.1)
      _ ≤ ∑ j : Fin n, C_pos j * (r * A₀) :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (hC_pos0 j) (by positivity)
      _ = (∑ j : Fin n, C_pos j) * (r * A₀) := (Finset.sum_mul _ _ _).symm
  have hlat_neg_le : |∑ j ∈ Finset.univ.erase i₀,
      ∫ x in F_cl (e2n.symm (Sum.inr j)), f x (νP (e2n.symm (Sum.inr j))) ∂μHE[n - 1]| ≤
      (∑ j : Fin n, C_neg j) * (r * A₀) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.univ.erase i₀,
          |∫ x in F_cl (e2n.symm (Sum.inr j)), f x (νP (e2n.symm (Sum.inr j))) ∂μHE[n - 1]|
        ≤ ∑ j ∈ Finset.univ.erase i₀, C_neg j * (r * A₀) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [← hArea_lat j (Finset.mem_erase.mp hj).1, hArea_eq j, ← Real.norm_eq_abs]
          refine norm_setIntegral_le_of_norm_le_const (hFcl_lt _) fun x hx ↦ ?_
          simp only [νP, Equiv.apply_symm_apply, Real.norm_eq_abs]
          exact hC_neg j x (hclosP_K₀ hx.1)
      _ ≤ ∑ j : Fin n, C_neg j * (r * A₀) :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (hC_neg0 j) (by positivity)
      _ = (∑ j : Fin n, C_neg j) * (r * A₀) := (Finset.sum_mul _ _ _).symm
  have hbulk_le : |∫ x in P, p x| ≤ M_p * (r * A₀) := by
    refine (abs_setIntegral_le_eLpNormEssSup_mul_volume hp hP_poly).trans ?_
    rw [← hA₀_vol]
    have h2h : 2 * h ≤ r := by nlinarith
    calc M_p * (2 * h * A₀) = M_p * ((2 * h) * A₀) := by ring
      _ ≤ M_p * (r * A₀) := by gcongr
  have hsum_div_le : |(I_pos + I_neg) / A₀| ≤ ε / 4 := by
    have hEq : I_pos + I_neg = (∫ x in P, p x) -
        (∑ j ∈ Finset.univ.erase i₀,
          ∫ x in F_cl (e2n.symm (Sum.inl j)), f x (νP (e2n.symm (Sum.inl j))) ∂μHE[n - 1]) -
        (∑ j ∈ Finset.univ.erase i₀,
          ∫ x in F_cl (e2n.symm (Sum.inr j)), f x (νP (e2n.symm (Sum.inr j))) ∂μHE[n - 1]) := by
      linarith
    have habs : |I_pos + I_neg| ≤ (M_p + B) * (r * A₀) := by
      rw [hEq]
      have hB_eq : (∑ j : Fin n, C_pos j) + (∑ j : Fin n, C_neg j) = B :=
        (Finset.sum_add_distrib).symm
      calc |(∫ x in P, p x) - _ - _|
          ≤ |∫ x in P, p x| +
            |∑ j ∈ Finset.univ.erase i₀,
              ∫ x in F_cl (e2n.symm (Sum.inl j)), f x (νP (e2n.symm (Sum.inl j))) ∂μHE[n - 1]| +
            |∑ j ∈ Finset.univ.erase i₀,
              ∫ x in F_cl (e2n.symm (Sum.inr j)), f x (νP (e2n.symm (Sum.inr j))) ∂μHE[n - 1]| := by
            linarith [abs_sub (∫ x in P, p x)
              (∑ j ∈ Finset.univ.erase i₀,
                ∫ x in F_cl (e2n.symm (Sum.inl j)), f x (νP (e2n.symm (Sum.inl j))) ∂μHE[n - 1]),
              abs_sub ((∫ x in P, p x) - ∑ j ∈ Finset.univ.erase i₀,
                ∫ x in F_cl (e2n.symm (Sum.inl j)), f x (νP (e2n.symm (Sum.inl j))) ∂μHE[n - 1])
              (∑ j ∈ Finset.univ.erase i₀,
                ∫ x in F_cl (e2n.symm (Sum.inr j)), f x (νP (e2n.symm (Sum.inr j))) ∂μHE[n - 1])]
        _ ≤ M_p * (r * A₀) + (∑ j : Fin n, C_pos j) * (r * A₀) +
            (∑ j : Fin n, C_neg j) * (r * A₀) :=
          add_le_add (add_le_add hbulk_le hlat_pos_le) hlat_neg_le
        _ = (M_p + B) * (r * A₀) := by rw [← hB_eq]; ring
    rw [abs_div, abs_of_pos hA₀_pos, div_le_iff₀ hA₀_pos]
    calc |I_pos + I_neg| ≤ (M_p + B) * (r * A₀) := habs
      _ = (r * (M_p + B)) * A₀ := by ring
      _ ≤ (r * (M_p + 2 * (n : ℝ) * B + 1)) * A₀ := by
          have hn1 : 1 ≤ 2 * (n : ℝ) := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
            linarith
          have hB_le : B ≤ 2 * (n : ℝ) * B := le_mul_of_one_le_left hB_nonneg hn1
          have hlin : M_p + B ≤ M_p + 2 * (n : ℝ) * B + 1 := by linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlin hr_pos.le) hA₀_pos.le
      _ ≤ (ε / 4) * A₀ := by gcongr
  have hA₀_inr : (μHE[n - 1]).real (F_cl (e2n.symm (Sum.inr i₀))) = A₀ :=
    (hArea_eq i₀).symm
  have hF_inl_pos : 0 < μHE[n - 1] (F_cl (e2n.symm (Sum.inl i₀))) := by
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0
    simp [A₀, Measure.real_def, h0] at hA₀_pos
  have hF_inr_pos : 0 < μHE[n - 1] (F_cl (e2n.symm (Sum.inr i₀))) := by
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0
    have : A₀ = 0 := by rw [← hA₀_inr, Measure.real_def, h0, ENNReal.toReal_zero]
    linarith
  have havg_pos : |I_pos / A₀ - f x₀ u| ≤ ε / 4 := by
    refine abs_div_setIntegral_sub_le_of_subset_ball
      (fun x hx ↦ (Real.dist_eq _ _ ▸ (hd₁ hx).le))
      (isClosed_closure.measurableSet.inter (measurableSet_eq_fun (by fun_prop) measurable_const))
      (fun x hx ↦ (hclosP_dist x hx.1).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      ((hf_cont u hu).mono (inter_subset_left.trans hP_poly.closure_subset))
      hF_inl_pos (hFcl_lt _)
  have havg_neg : |I_neg / A₀ - f x₀ (-u)| ≤ ε / 4 := by
    rw [← hA₀_inr]
    refine abs_div_setIntegral_sub_le_of_subset_ball
      (fun x hx ↦ (Real.dist_eq _ _ ▸ (hd₂ hx).le))
      (isClosed_closure.measurableSet.inter (measurableSet_eq_fun (by fun_prop) measurable_const))
      (fun x hx ↦ (hclosP_dist x hx.1).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      ((hf_cont (-u) (by simpa using hu)).mono (inter_subset_left.trans hP_poly.closure_subset))
      hF_inr_pos (hFcl_lt _)
  have hsplit_div : f x₀ u + f x₀ (-u) =
      (I_pos + I_neg) / A₀ - (I_pos / A₀ - f x₀ u) - (I_neg / A₀ - f x₀ (-u)) := by ring
  rw [hsplit_div]
  linarith [abs_sub ((I_pos + I_neg) / A₀) (I_pos / A₀ - f x₀ u),
    abs_sub ((I_pos + I_neg) / A₀ - (I_pos / A₀ - f x₀ u)) (I_neg / A₀ - f x₀ (-u))]

/-- **Cauchy simplex linearity along non-coordinate normals.** Suppose `b` is an orthonormal basis
and `ν` is a unit vector with `0 < ⟪ν, b j⟫` for every `j : Fin n`. Then under the balance law
hypotheses at `x₀ ∈ Ω` (`n ≥ 1`), `f x₀ ν = ∑ j : Fin n, ⟪ν, b j⟫ * f x₀ (b j)`. -/
private lemma cauchy_simplex_pos_orthant {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : MemLp p ∞ (volume.restrict Ω))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 → ContinuousOn (fun x ↦ f x w) Ω)
    (hbal : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpenPolytopeIn Ω U →
      ∫ x in U, p x = ∫ x in frontier U, f x (interiorUnitNormal U x) ∂μHE[n - 1])
    {x₀ ν : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hν : ‖ν‖ = 1)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hpos : ∀ j : Fin n, 0 < ⟪ν, b j⟫) :
    f x₀ ν = ∑ j : Fin n, ⟪ν, b j⟫ * f x₀ (b j) := by
  classical
  have hn0 : 0 < n := by omega
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  set m_min : ℝ := Finset.univ.inf' huniv_ne fun j ↦ ⟪ν, b j⟫
  have hm_pos : 0 < m_min := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hpos j
  have hm_le (j : Fin n) : m_min ≤ ⟪ν, b j⟫ := Finset.inf'_le _ (Finset.mem_univ j)
  obtain ⟨R₀, hR₀_pos, hball_Ω⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  set M_p : ℝ := (eLpNorm p ∞ (volume.restrict Ω)).toReal
  have hMp_nonneg : 0 ≤ M_p := ENNReal.toReal_nonneg
  refine eq_of_forall_dist_le fun η hη ↦ ?_
  rw [Real.dist_eq]
  have hfν_cont : ContinuousAt (fun x ↦ f x (-ν)) x₀ :=
    (hf_cont (-ν) (by simpa using hν)).continuousAt (Ω.isOpen.mem_nhds hx₀)
  have hfb_cont (j : Fin n) : ContinuousAt (fun x ↦ f x (b j)) x₀ :=
    (hf_cont (b j) (b.norm_eq_one j)).continuousAt (Ω.isOpen.mem_nhds hx₀)
  obtain ⟨δ_ν, hδ_ν, hd_ν⟩ := Metric.continuousAt_iff.mp hfν_cont (η / 3) (by positivity)
  choose δ_b hδ_b hd_b using fun j : Fin n ↦
    Metric.continuousAt_iff.mp (hfb_cont j) (η / (3 * (n : ℝ))) (by positivity)
  set δ₀ : ℝ := min (R₀ / 2) (min δ_ν (Finset.univ.inf' huniv_ne δ_b))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (half_pos hR₀_pos) (lt_min hδ_ν ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_b j))
  set ε : ℝ := min (m_min * δ₀ / 2) ((η / 3) * (n : ℝ) / (M_p + 1))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_diam : ε / m_min < δ₀ := by
    rw [div_lt_iff₀ hm_pos]
    have : ε ≤ m_min * δ₀ / 2 := min_le_left _ _
    linarith [mul_pos hm_pos hδ₀_pos]
  have hε_bulk : M_p * (ε / (n : ℝ)) ≤ η / 3 := by
    have hle : ε ≤ (η / 3) * (n : ℝ) / (M_p + 1) := min_le_right _ _
    calc M_p * (ε / (n : ℝ))
        ≤ (M_p + 1) * (ε / (n : ℝ)) := by gcongr; linarith
      _ = ((M_p + 1) / (n : ℝ)) * ε := by ring
      _ ≤ ((M_p + 1) / (n : ℝ)) * ((η / 3) * (n : ℝ) / (M_p + 1)) := by gcongr
      _ = η / 3 := by
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
          field_simp
  let νT : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
    Fin.lastCases (-ν) b
  let cT : Fin (n + 1) → ℝ :=
    Fin.lastCases (-⟪x₀, ν⟫ - ε) (fun j ↦ ⟪x₀, b j⟫)
  have hνT_norm (k : Fin (n + 1)) : ‖νT k‖ = 1 := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [νT, hν]
    · simp [νT, b.norm_eq_one j]
  set T : Set (EuclideanSpace ℝ (Fin n)) := ⋂ k : Fin (n + 1), {x | cT k < ⟪x, νT k⟫}
  have hT_mem_iff (x : EuclideanSpace ℝ (Fin n)) :
      x ∈ T ↔ (∀ j : Fin n, 0 < ⟪x - x₀, b j⟫) ∧ ⟪x - x₀, ν⟫ < ε := by
    simp only [T, mem_iInter, mem_ofPred_eq, Fin.forall_fin_succ']
    refine ⟨fun ⟨hcast, hlast⟩ ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨hj, hνx⟩ ↦ ⟨fun j ↦ ?_, ?_⟩⟩
    · have := hcast j; simp only [νT, cT, Fin.lastCases_castSucc, inner_sub_left] at this ⊢
      linarith
    · simp only [νT, cT, Fin.lastCases_last, inner_neg_right, inner_sub_left] at hlast ⊢
      linarith
    · have := hj j; simp only [νT, cT, Fin.lastCases_castSucc, inner_sub_left] at this ⊢
      linarith
    · simp only [νT, cT, Fin.lastCases_last, inner_neg_right, inner_sub_left] at hνx ⊢
      linarith
  set S_sum : ℝ := ∑ j : Fin n, ⟪ν, b j⟫
  have hS_pos : 0 < S_sum := Finset.sum_pos (fun j _ ↦ hpos j) huniv_ne
  let x_int : EuclideanSpace ℝ (Fin n) :=
    x₀ + ((ε / (2 * S_sum)) • ∑ j : Fin n, b j)
  have hx_int_T : x_int ∈ T := by
    rw [hT_mem_iff]
    have hdiff : x_int - x₀ = (ε / (2 * S_sum)) • ∑ j : Fin n, b j := add_sub_cancel_left _ _
    rw [hdiff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [real_inner_smul_left, sum_inner, Finset.sum_eq_single j]
      · rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
        positivity
      · intro i _ hij; exact b.inner_eq_zero hij
      · simp
    · rw [real_inner_smul_left, sum_inner]
      have h1 : ∑ i : Fin n, ⟪b i, ν⟫ = S_sum :=
        Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
      rw [h1, div_mul_eq_mul_div, mul_div_mul_right _ _ hS_pos.ne']
      linarith
  have hclosT_iff (x : EuclideanSpace ℝ (Fin n)) :
      x ∈ closure T ↔ (∀ j : Fin n, 0 ≤ ⟪x - x₀, b j⟫) ∧ ⟪x - x₀, ν⟫ ≤ ε := by
    rw [closure_iInter_halfSpace_eq νT cT ⟨x_int, hx_int_T⟩]
    simp only [mem_iInter, mem_ofPred_eq, Fin.forall_fin_succ']
    refine ⟨fun ⟨hcast, hlast⟩ ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨hj, hνx⟩ ↦ ⟨fun j ↦ ?_, ?_⟩⟩
    · have := hcast j; simp only [νT, cT, Fin.lastCases_castSucc, inner_sub_left] at this ⊢
      linarith
    · simp only [νT, cT, Fin.lastCases_last, inner_neg_right, inner_sub_left] at hlast ⊢
      linarith
    · have := hj j; simp only [νT, cT, Fin.lastCases_castSucc, inner_sub_left] at this ⊢
      linarith
    · simp only [νT, cT, Fin.lastCases_last, inner_neg_right, inner_sub_left] at hνx ⊢
      linarith
  have hclosT_dist (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closure T) :
      dist x x₀ < δ₀ := by
    obtain ⟨hx_nonneg, hx_le⟩ := (hclosT_iff x).mp hx
    rw [dist_eq_norm]
    have hnorm_le : ‖x - x₀‖ ≤ ∑ j : Fin n, ⟪x - x₀, b j⟫ := by
      conv_lhs => rw [← b.sum_repr' (x - x₀)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, b.norm_eq_one j, mul_one, Real.norm_eq_abs, real_inner_comm,
        abs_of_nonneg (hx_nonneg j)]
    have hsum_le : m_min * (∑ j : Fin n, ⟪x - x₀, b j⟫) ≤ ε := by
      calc m_min * (∑ j : Fin n, ⟪x - x₀, b j⟫)
          = ∑ j : Fin n, m_min * ⟪x - x₀, b j⟫ := Finset.mul_sum _ _ _
        _ ≤ ∑ j : Fin n, ⟪ν, b j⟫ * ⟪x - x₀, b j⟫ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hm_le j) (hx_nonneg j)
        _ = ⟪x - x₀, ν⟫ := by
            conv_rhs => rw [← b.sum_repr' ν]
            rw [inner_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [real_inner_smul_right, real_inner_comm (b j) ν, mul_comm]
        _ ≤ ε := hx_le
    have hle_div : ∑ j : Fin n, ⟪x - x₀, b j⟫ ≤ ε / m_min :=
      (le_div_iff₀ hm_pos).mpr (by linarith)
    exact (hnorm_le.trans hle_div).trans_lt hε_diam
  have hclosT_sub : closure T ⊆ closedBall x₀ (R₀ / 2) := fun x hx ↦
    ball_subset_closedBall ((hclosT_dist x hx).trans_le (min_le_left _ _))
  have hT_poly : IsOpenPolytopeIn Ω T :=
    isOpenPolytopeIn_iff.mpr
      ⟨⟨x_int, hx_int_T⟩, isBounded_closedBall.subset (subset_closure.trans hclosT_sub),
        hclosT_sub.trans ((closedBall_subset_ball (half_lt_self hR₀_pos)).trans hball_Ω),
        n + 1, νT, cT, hνT_norm, rfl⟩
  have hpairT : Pairwise fun k₁ k₂ ↦ (νT k₁, cT k₁) ≠ (νT k₂, cT k₂) := by
    intro k₁ k₂ hk hEq
    have hνeq : νT k₁ = νT k₂ := congrArg Prod.fst hEq
    apply hk
    revert hνeq
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) k₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) k₂ <;>
      intro hνeq
    · rfl
    · simp only [νT, Fin.lastCases_last, Fin.lastCases_castSucc] at hνeq
      have heq : ⟪ν, b j₂⟫ = -1 := by
        calc ⟪ν, b j₂⟫ = -⟪-ν, b j₂⟫ := by rw [inner_neg_left, neg_neg]
          _ = -1 := by rw [hνeq, real_inner_self_eq_norm_sq, b.norm_eq_one]; ring
      linarith [hpos j₂]
    · simp only [νT, Fin.lastCases_castSucc, Fin.lastCases_last] at hνeq
      have heq : ⟪ν, b j₁⟫ = -1 := by
        calc ⟪ν, b j₁⟫ = -⟪b j₁, -ν⟫ := by rw [inner_neg_right, neg_neg, real_inner_comm]
          _ = -1 := by rw [← hνeq, real_inner_self_eq_norm_sq, b.norm_eq_one]; ring
      linarith [hpos j₁]
    · simp only [νT, Fin.lastCases_castSucc] at hνeq
      exact congrArg Fin.castSucc (b.toBasis.injective hνeq)
  have hsplit := (map_variationMeasure_and_setIntegral_frontier_of_pairwise_ne
    hT_poly νT cT hνT_norm rfl hpairT).2
  set F_cl : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ closure T ∩ {x | ⟪x, νT k⟫ = cT k}
  have hFcl_lt (k : Fin (n + 1)) : μHE[n - 1] (F_cl k) < ∞ := by
    have hfront : F_cl k ⊆ frontier T := by
      rw [frontier_iInter_halfSpace_eq νT cT ⟨x_int, hx_int_T⟩]
      exact subset_iUnion F_cl k
    exact lt_of_le_of_lt (measure_mono hfront) (measure_frontier_openPolytope_lt_top hT_poly)
  set A_ν : ℝ := (μHE[n - 1]).real (F_cl (Fin.last n))
  have hArea_j (j : Fin n) :
      (μHE[n - 1]).real (F_cl j.castSucc) = ⟪ν, b j⟫ * A_ν := by
    have hGG := setIntegral_neg_trace_fderiv_eq_frontier_openPolytope
      (F := fun _ ↦ b j) contDiffOn_const hT_poly
    have hGG_zero : ∫ _x in T, (-LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ b j) _x : _ →ₗ[ℝ] _)) = 0 := by
      simp [fderiv_const_apply]
    rw [hGG_zero] at hGG
    rw [hsplit (fun _ w ↦ ⟪b j, w⟫) (fun k ↦ integrableOn_const (hFcl_lt k).ne),
      Fin.sum_univ_castSucc] at hGG
    have hsum_b : ∑ i : Fin n, ∫ _x in F_cl i.castSucc, ⟪b j, νT i.castSucc⟫ ∂μHE[n - 1] =
        (μHE[n - 1]).real (F_cl j.castSucc) := by
      rw [Finset.sum_eq_single j]
      · simp [νT, b.norm_eq_one]
      · intro i _ hij
        simp [νT, b.inner_eq_zero (Ne.symm hij)]
      · simp
    have hlast : ∫ _x in F_cl (Fin.last n), ⟪b j, νT (Fin.last n)⟫ ∂μHE[n - 1] =
        -⟪ν, b j⟫ * A_ν := by
      simp only [νT, Fin.lastCases_last, inner_neg_right, real_inner_comm (b j) ν,
        setIntegral_const, smul_eq_mul, A_ν]
      ring
    change (0 : ℝ) =
        (∑ i : Fin n, ∫ x in F_cl i.castSucc, ⟪b j, νT i.castSucc⟫ ∂μHE[n - 1]) +
        ∫ x in F_cl (Fin.last n), ⟪b j, νT (Fin.last n)⟫ ∂μHE[n - 1] at hGG
    rw [hsum_b, hlast] at hGG
    linarith
  have hVol_T : ε * A_ν = (n : ℝ) * volume.real T := by
    let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ x - x₀
    have hG_diff (x : EuclideanSpace ℝ (Fin n)) :
        HasFDerivAt G (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
      (hasFDerivAt_id x).sub_const x₀
    have hG_contDiff : ContDiff ℝ 1 G := contDiff_id.sub contDiff_const
    have hGG := setIntegral_neg_trace_fderiv_eq_frontier_openPolytope hG_contDiff.contDiffOn hT_poly
    have hLHS : ∫ _x in T, (-LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ G _x : _ →ₗ[ℝ] _)) = -(n : ℝ) * volume.real T := by
      have h1 : ∀ x, fderiv ℝ G x = ContinuousLinearMap.id ℝ _ := fun x ↦ (hG_diff x).fderiv
      simp [h1, LinearMap.trace_id, mul_comm]
    have hG_int (k : Fin (n + 1)) :
        IntegrableOn (fun x ↦ ⟪G x, νT k⟫) (F_cl k) μHE[n - 1] := by
      have hcomp : IsCompact (F_cl k) :=
        hT_poly.isCompact_closure.inter_right (isClosed_eq (by fun_prop) continuous_const)
      have hcont_k : Continuous (fun x ↦ ⟪G x, νT k⟫) :=
        hG_contDiff.continuous.inner continuous_const
      obtain ⟨C_G, hC_G⟩ := hcomp.exists_bound_of_continuousOn hcont_k.continuousOn
      exact ⟨hcont_k.continuousOn.aestronglyMeasurable hcomp.measurableSet,
        .restrict_of_bounded C_G (hFcl_lt k) (by
          filter_upwards [ae_restrict_mem hcomp.measurableSet] with x hx
          exact hC_G x hx)⟩
    rw [hLHS, hsplit (fun x w ↦ ⟪G x, w⟫) hG_int, Fin.sum_univ_castSucc] at hGG
    have hsum_zero : ∑ i : Fin n, ∫ x in F_cl i.castSucc, ⟪G x, νT i.castSucc⟫ ∂μHE[n - 1] = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hcongr : ∫ x in F_cl i.castSucc, ⟪G x, νT i.castSucc⟫ ∂μHE[n - 1] =
          ∫ _x in F_cl i.castSucc, (0 : ℝ) ∂μHE[n - 1] := by
        refine setIntegral_congr_fun
          (isClosed_closure.measurableSet.inter
            (measurableSet_eq_fun (by fun_prop) measurable_const)) fun x hx ↦ ?_
        have hxi : ⟪x, b i⟫ = ⟪x₀, b i⟫ := by simpa [F_cl, νT, cT] using hx.2
        simp [G, νT, inner_sub_left, hxi]
      rw [hcongr, integral_zero]
    have hlast : ∫ x in F_cl (Fin.last n), ⟪G x, νT (Fin.last n)⟫ ∂μHE[n - 1] = -ε * A_ν := by
      have hcongr : ∫ x in F_cl (Fin.last n), ⟪G x, νT (Fin.last n)⟫ ∂μHE[n - 1] =
          ∫ _x in F_cl (Fin.last n), (-ε) ∂μHE[n - 1] := by
        refine setIntegral_congr_fun
          (isClosed_closure.measurableSet.inter
            (measurableSet_eq_fun (by fun_prop) measurable_const)) fun x hx ↦ ?_
        have hxlast : -⟪x, ν⟫ = -⟪x₀, ν⟫ - ε := by
          simpa [F_cl, νT, cT, inner_neg_right] using hx.2
        simp only [G, νT, Fin.lastCases_last, inner_neg_right, inner_sub_left]
        linarith
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
    change -(n : ℝ) * volume.real T =
        (∑ i : Fin n, ∫ x in F_cl i.castSucc, ⟪G x, νT i.castSucc⟫ ∂μHE[n - 1]) +
        ∫ x in F_cl (Fin.last n), ⟪G x, νT (Fin.last n)⟫ ∂μHE[n - 1] at hGG
    rw [hsum_zero, zero_add, hlast] at hGG
    linarith
  have hvolT_pos : 0 < volume.real T :=
    ENNReal.toReal_pos (hT_poly.isOpen.measure_ne_zero volume ⟨x_int, hx_int_T⟩)
      (lt_of_le_of_lt (measure_mono subset_closure) hT_poly.isCompact_closure.measure_lt_top).ne
  have hAν_pos : 0 < A_ν := by
    by_contra hle; push Not at hle
    have : ε * A_ν ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hle
    have : 0 < (n : ℝ) * volume.real T := by positivity
    linarith
  have hf_int (k : Fin (n + 1)) :
      IntegrableOn (fun x ↦ f x (νT k)) (F_cl k) μHE[n - 1] := by
    have hcomp : IsCompact (F_cl k) :=
      hT_poly.isCompact_closure.inter_right (isClosed_eq (by fun_prop) continuous_const)
    have hcont_k : ContinuousOn (fun x ↦ f x (νT k)) (F_cl k) :=
      (hf_cont (νT k) (hνT_norm k)).mono (inter_subset_left.trans hT_poly.closure_subset)
    obtain ⟨C_f, hC_f⟩ := hcomp.exists_bound_of_continuousOn hcont_k
    exact ⟨hcont_k.aestronglyMeasurable hcomp.measurableSet,
      .restrict_of_bounded C_f (hFcl_lt k) (by
        filter_upwards [ae_restrict_mem hcomp.measurableSet] with x hx
        exact hC_f x hx)⟩
  have hbalT := hbal T hT_poly
  rw [hsplit f hf_int, Fin.sum_univ_castSucc] at hbalT
  simp only [νT, Fin.lastCases_castSucc, Fin.lastCases_last] at hbalT
  have hf_neg_ν : f x₀ (-ν) = -f x₀ ν :=
    cauchy_flux_density_neg hp hf_cont hbal hx₀ hν
  have hbulk_div : |(∫ x in T, p x) / A_ν| ≤ η / 3 := by
    rw [abs_div, abs_of_pos hAν_pos, div_le_iff₀ hAν_pos]
    have h1 := abs_setIntegral_le_eLpNormEssSup_mul_volume hp hT_poly
    have hvol_eq : volume.real T = (ε / (n : ℝ)) * A_ν := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
      rw [div_mul_eq_mul_div, eq_div_iff hn_ne, hVol_T, mul_comm]
    calc |∫ x in T, p x| ≤ M_p * volume.real T := h1
      _ = (M_p * (ε / (n : ℝ))) * A_ν := by rw [hvol_eq]; ring
      _ ≤ (η / 3) * A_ν := by gcongr
  have hF_last_pos : 0 < μHE[n - 1] (F_cl (Fin.last n)) := by
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0
    simp [A_ν, Measure.real_def, h0] at hAν_pos
  have havg_last :
      |(∫ x in F_cl (Fin.last n), f x (-ν) ∂μHE[n - 1]) / A_ν - f x₀ (-ν)| ≤ η / 3 := by
    refine abs_div_setIntegral_sub_le_of_subset_ball
      (fun x hx ↦ (Real.dist_eq _ _ ▸ (hd_ν hx).le))
      (isClosed_closure.measurableSet.inter (measurableSet_eq_fun (by fun_prop) measurable_const))
      (fun x hx ↦ (hclosT_dist x hx.1).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      ((hf_cont (-ν) (by simpa using hν)).mono (inter_subset_left.trans hT_poly.closure_subset))
      hF_last_pos (hFcl_lt _)
  have havg_coord :
      |∑ j : Fin n, ((∫ x in F_cl j.castSucc, f x (b j) ∂μHE[n - 1]) / A_ν -
        ⟪ν, b j⟫ * f x₀ (b j))| ≤ η / 3 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin n, |(∫ x in F_cl j.castSucc, f x (b j) ∂μHE[n - 1]) / A_ν -
            ⟪ν, b j⟫ * f x₀ (b j)|
        ≤ ∑ _j : Fin n, (η / (3 * (n : ℝ))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hAj_pos : 0 < (μHE[n - 1]).real (F_cl j.castSucc) := by
            rw [hArea_j j]; exact mul_pos (hpos j) hAν_pos
          have hFj_pos : 0 < μHE[n - 1] (F_cl j.castSucc) := by
            by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0
            simp [Measure.real_def, h0] at hAj_pos
          have hrew : (∫ x in F_cl j.castSucc, f x (b j) ∂μHE[n - 1]) / A_ν -
              ⟪ν, b j⟫ * f x₀ (b j) =
              ⟪ν, b j⟫ * ((∫ x in F_cl j.castSucc, f x (b j) ∂μHE[n - 1]) /
                (μHE[n - 1]).real (F_cl j.castSucc) - f x₀ (b j)) := by
            have h1 := hArea_j j
            have hpos_ne : (⟪ν, b j⟫) ≠ 0 := (hpos j).ne'
            rw [h1]
            field_simp [hpos_ne, hAν_pos.ne']
          rw [hrew, abs_mul, abs_of_pos (hpos j)]
          have hinner_le_one : ⟪ν, b j⟫ ≤ 1 := by
            calc ⟪ν, b j⟫ ≤ |⟪ν, b j⟫| := le_abs_self _
              _ ≤ ‖ν‖ * ‖b j‖ := abs_real_inner_le_norm ν (b j)
              _ = 1 := by rw [hν, b.norm_eq_one j, mul_one]
          have havg_j : |(∫ x in F_cl j.castSucc, f x (b j) ∂μHE[n - 1]) /
              (μHE[n - 1]).real (F_cl j.castSucc) - f x₀ (b j)| ≤ η / (3 * (n : ℝ)) := by
            refine abs_div_setIntegral_sub_le_of_subset_ball
              (fun x hx ↦ (Real.dist_eq _ _ ▸ (hd_b j hx).le))
              (isClosed_closure.measurableSet.inter
                (measurableSet_eq_fun (by fun_prop) measurable_const))
              (fun x hx ↦ (hclosT_dist x hx.1).trans_le
                (((min_le_right _ _).trans (min_le_right _ _)).trans
                  (Finset.inf'_le _ (Finset.mem_univ j))))
              ((hf_cont (b j) (b.norm_eq_one j)).mono
                (inter_subset_left.trans hT_poly.closure_subset))
              hFj_pos (hFcl_lt _)
          exact (mul_le_of_le_one_left (abs_nonneg _) hinner_le_one).trans havg_j
      _ = η / 3 := by
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rw [nsmul_eq_mul]
          field_simp
  have hbal_div : (∫ x in T, p x) / A_ν =
      (∑ j : Fin n, (∫ x in F_cl j.castSucc, f x (b j) ∂μHE[n - 1]) / A_ν) +
      (∫ x in F_cl (Fin.last n), f x (-ν) ∂μHE[n - 1]) / A_ν := by
    have hbalT' : ∫ x in T, p x =
        (∑ j : Fin n, ∫ x in F_cl j.castSucc, f x (b j) ∂μHE[n - 1]) +
        ∫ x in F_cl (Fin.last n), f x (-ν) ∂μHE[n - 1] := by
      simpa [F_cl, νT] using hbalT
    rw [hbalT', add_div, Finset.sum_div]
  have hident : f x₀ ν - ∑ j : Fin n, ⟪ν, b j⟫ * f x₀ (b j) =
      -((∫ x in T, p x) / A_ν) +
      (∑ j : Fin n, ((∫ x in F_cl j.castSucc, f x (b j) ∂μHE[n - 1]) / A_ν -
        ⟪ν, b j⟫ * f x₀ (b j))) +
      ((∫ x in F_cl (Fin.last n), f x (-ν) ∂μHE[n - 1]) / A_ν - f x₀ (-ν)) := by
    rw [Finset.sum_sub_distrib, hf_neg_ν, hbal_div]
    ring
  rw [hident]
  have h1 := abs_add_le
    (-((∫ x in T, p x) / A_ν) +
      ∑ j : Fin n, ((∫ x in F_cl j.castSucc, f x (b j) ∂μHE[n - 1]) / A_ν -
        ⟪ν, b j⟫ * f x₀ (b j)))
    ((∫ x in F_cl (Fin.last n), f x (-ν) ∂μHE[n - 1]) / A_ν - f x₀ (-ν))
  have h2 := abs_add_le
    (-((∫ x in T, p x) / A_ν))
    (∑ j : Fin n, ((∫ x in F_cl j.castSucc, f x (b j) ∂μHE[n - 1]) / A_ν -
      ⟪ν, b j⟫ * f x₀ (b j)))
  rw [abs_neg] at h2
  linarith

/-- Sign-flipping any orthonormal basis `b` along `s : Fin n → ℝ` with `|s j| = 1` produces a new
orthonormal basis; combined with `cauchy_flux_density_neg` and `cauchy_simplex_pos_orthant`, any
orthonormal basis `b` such that `∀ j, ⟪ν, b j⟫ ≠ 0` satisfies
`f x₀ ν = ∑ j, ⟪ν, b j⟫ * f x₀ (b j)`. -/
private lemma cauchy_simplex_of_forall_inner_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : MemLp p ∞ (volume.restrict Ω))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 → ContinuousOn (fun x ↦ f x w) Ω)
    (hbal : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpenPolytopeIn Ω U →
      ∫ x in U, p x = ∫ x in frontier U, f x (interiorUnitNormal U x) ∂μHE[n - 1])
    {x₀ ν : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hν : ‖ν‖ = 1)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hne : ∀ j : Fin n, ⟪ν, b j⟫ ≠ 0) :
    f x₀ ν = ∑ j : Fin n, ⟪ν, b j⟫ * f x₀ (b j) := by
  classical
  let s : Fin n → ℝ := fun j ↦ if 0 < ⟪ν, b j⟫ then 1 else -1
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ s j • b j
  have hs_sq (j : Fin n) : s j * s j = 1 := by
    by_cases hj : 0 < ⟪ν, b j⟫ <;> simp [s, hj]
  have horth_v : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [v, real_inner_smul_left, real_inner_smul_right]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), real_inner_self_eq_norm_sq,
        b.norm_eq_one, one_pow, mul_one, hs_sq]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), b.inner_eq_zero hij, mul_zero, mul_zero]
  have hspan_v : ⊤ ≤ Submodule.span ℝ (range v) := by
    rw [← b.toBasis.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have hbj : b.toBasis j = s j • v j := by simp [v, smul_smul, hs_sq j]
    rw [hbj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let b' : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk horth_v hspan_v
  have hb'_apply (j : Fin n) : b' j = s j • b j := by simp [b', v]
  have hpos' (j : Fin n) : 0 < ⟪ν, b' j⟫ := by
    rw [hb'_apply, real_inner_smul_right]
    rcases lt_or_gt_of_ne (hne j) with hlt | hgt
    · have : ¬ 0 < ⟪ν, b j⟫ := not_lt_of_gt hlt
      simp only [s, ite_eq_right_iff.mpr (fun h ↦ absurd h this), neg_one_mul, Left.neg_pos_iff]
      exact hlt
    · simp [s, ite_eq_left_iff.mpr (fun h ↦ absurd hgt h), hgt]
  rw [cauchy_simplex_pos_orthant hn hp hf_cont hbal hx₀ hν b' hpos']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hb'_apply]
  by_cases hj : 0 < ⟪ν, b j⟫
  · simp [s, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
  · simp only [s, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), neg_one_smul, inner_neg_right,
      cauchy_flux_density_neg hp hf_cont hbal hx₀ (b.norm_eq_one j)]
    ring

/-- **Generic orthonormal basis avoidance.** In any finite-dimensional real inner product space `V`
of dimension `m ≥ 1`, given a finite family of nonzero vectors `w : κ → V`, there exists an
orthonormal basis `b : OrthonormalBasis (Fin m) ℝ V` such that `⟪w k, b i⟫ ≠ 0` for all `k` and
`i`. -/
private lemma exists_orthonormalBasis_forall_inner_ne_zero :
    ∀ (m : ℕ), 1 ≤ m → ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V], finrank ℝ V = m →
      ∀ {κ : Type*} [Finite κ] (w : κ → V), (∀ k, w k ≠ 0) →
      ∃ b : OrthonormalBasis (Fin m) ℝ V, ∀ k i, ⟪w k, b i⟫ ≠ 0
  | 0, hm, _, _, _, _, _, _, _, _, _ => absurd hm (by omega)
  | 1, _, V, _, _, _, hdim, κ, _, w, hw => by
      let b : OrthonormalBasis (Fin 1) ℝ V :=
        (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
      refine ⟨b, fun k i ↦ ?_⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      intro h0
      apply hw k
      rw [← b.sum_repr' (w k), Fin.sum_univ_one, real_inner_comm, h0, zero_smul]
  | m + 2, _, V, _, _, _, hdim, κ, _, w, hw => by
      classical
      let p : Option (κ ⊕ κ) → Submodule ℝ V := fun o ↦
        match o with
        | none => ⊥
        | some (Sum.inl k) => (ℝ ∙ w k)ᗮ
        | some (Sum.inr k) => ℝ ∙ w k
      have hp_ne_top : ∀ idx : Option (κ ⊕ κ), p idx ≠ ⊤ := by
        rintro (_ | (k | k))
        · intro htop
          have h0 : finrank ℝ (⊥ : Submodule ℝ V) = 0 := finrank_bot ℝ V
          have htop' : (⊥ : Submodule ℝ V) = ⊤ := htop
          rw [htop', finrank_top, hdim] at h0
          omega
        · simp only [p]
          intro htop
          have hmem : w k ∈ (ℝ ∙ w k)ᗮ := htop ▸ Submodule.mem_top
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_self_eq_zero] at hmem
          exact hw k hmem
        · simp only [p]
          intro htop
          have h1 : finrank ℝ (ℝ ∙ w k) = 1 := finrank_span_singleton (hw k)
          rw [htop, finrank_top, hdim] at h1
          omega
      obtain ⟨v₀, hv₀⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp_ne_top
      have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hv₀ none (by simp [p, h0])
      set u₀ : V := ‖v₀‖⁻¹ • v₀
      have hu₀_norm : ‖u₀‖ = 1 := norm_smul_inv_norm hv₀_ne
      have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
      have hu₀_inner_ne (k : κ) : ⟪w k, u₀⟫ ≠ 0 := by
        rw [real_inner_smul_right]
        refine mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv₀_ne)) ?_
        intro h0
        apply hv₀ (some (Sum.inl k))
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
        exact h0
      let W : Submodule ℝ V := (ℝ ∙ u₀)ᗮ
      have hW_dim : finrank ℝ W = m + 1 := by
        have hsum := (ℝ ∙ u₀).finrank_add_finrank_orthogonal
        rw [finrank_span_singleton hu₀_ne, hdim] at hsum
        exact Nat.add_left_cancel (hsum.trans (by ring))
      let w' : κ → W := fun k ↦ ⟨w k - ⟪w k, u₀⟫ • u₀, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀_norm]
        ring⟩
      have hw'_ne (k : κ) : w' k ≠ 0 := by
        intro h0
        have hwk : w k = ⟪w k, u₀⟫ • u₀ := sub_eq_zero.mp (congrArg Subtype.val h0)
        have hc_ne : ⟪w k, u₀⟫ ≠ 0 := hu₀_inner_ne k
        have hv_mem : v₀ ∈ ℝ ∙ w k := by
          have hu_mem : u₀ ∈ ℝ ∙ w k := by
            have : u₀ = (⟪w k, u₀⟫)⁻¹ • w k := by
              conv_rhs => rhs; rw [hwk]
              rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
            rw [this]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
          have hv_eq : v₀ = ‖v₀‖ • u₀ := by
            simp [u₀, smul_smul, norm_ne_zero_iff.mpr hv₀_ne]
          rw [hv_eq]
          exact Submodule.smul_mem _ _ hu_mem
        exact hv₀ (some (Sum.inr k)) hv_mem
      obtain ⟨bW, hbW⟩ := exists_orthonormalBasis_forall_inner_ne_zero (m + 1) (by omega)
        hW_dim w' hw'_ne
      let b : Fin (m + 2) → V := Fin.lastCases u₀ (fun i ↦ (bW i : V))
      have horth_b : Orthonormal ℝ b := by
        rw [orthonormal_iff_ite]
        intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [b, hu₀_norm]
        · simp only [b, Fin.lastCases_last, Fin.lastCases_castSucc,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.castSucc_ne_last j').symm)]
          exact real_inner_comm (bW j' : V) u₀ ▸
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW j').2
        · simp only [b, Fin.lastCases_castSucc, Fin.lastCases_last,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.castSucc_ne_last i'))]
          exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW i').2
        · simp only [b, Fin.lastCases_castSucc, Fin.castSucc_inj]
          simpa [Submodule.coe_inner] using (orthonormal_iff_ite.mp bW.orthonormal i' j')
      have hspan_b : (Submodule.span ℝ (range b))ᗮ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro z hz
        have hzu₀ : ⟪z, u₀⟫ = 0 := by
          have hm0 : u₀ ∈ Submodule.span ℝ (range b) :=
            Submodule.subset_span ⟨Fin.last (m + 1), by simp [b]⟩
          simpa [real_inner_comm] using hz u₀ hm0
        have hzW : z ∈ W := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hzu₀
        let z' : W := ⟨z, hzW⟩
        have hz'_zero : z' = 0 := by
          rw [← bW.sum_repr' z']
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hbi_mem : (bW i : V) ∈ Submodule.span ℝ (range b) :=
            Submodule.subset_span ⟨i.castSucc, by simp [b]⟩
          have hzi : ⟪(bW i : W), z'⟫ = 0 := by
            rw [Submodule.coe_inner]
            exact hz (bW i : V) hbi_mem
          rw [hzi, zero_smul]
        exact congrArg Subtype.val hz'_zero
      refine ⟨OrthonormalBasis.mkOfOrthogonalEqBot horth_b hspan_b, fun k i ↦ ?_⟩
      rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simpa [b] using hu₀_inner_ne k
      · simp only [b, Fin.lastCases_castSucc]
        have h1 := hbW k i'
        have h2 : ⟪w' k, bW i'⟫ = ⟪w k, (bW i' : V)⟫ := by
          rw [Submodule.coe_inner]
          have horth : ⟪u₀, (bW i' : V)⟫ = 0 :=
            real_inner_comm (bW i' : V) u₀ ▸
              Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW i').2
          simp [w', inner_sub_left, real_inner_smul_left, horth]
        rwa [← h2]

/-- **Cauchy's tetrahedron theorem (Theorem 6.1, existence).** Let `Ω ⊆ ℝⁿ` be open,
`p ∈ L^∞(Ω)` a bounded production term, and `f : ℝⁿ → ℝⁿ → ℝ` a flux density such that `x ↦ f x ν`
is continuous on `Ω` for every unit vector `ν` (`‖ν‖ = 1`) and the classical balance law
`∫_U p = ∫_{∂U} f(x, ν_U(x)) dH^{n-1}` holds on every nonempty bounded open polytope `U` compactly
contained in `Ω` (`IsOpenPolytopeIn Ω U`). Then there exists a vector field `F : ℝⁿ → ℝⁿ`,
continuous on `Ω`, such that `f x ν = ⟪F x, ν⟫` for all `x ∈ Ω` and all unit vectors `ν`. -/
theorem cauchy_tetrahedron {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : MemLp p ∞ (volume.restrict Ω))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ∀ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → ContinuousOn (fun x ↦ f x ν) Ω)
    (hbal : ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpenPolytopeIn Ω U →
      ∫ x in U, p x = ∫ x in frontier U, f x (interiorUnitNormal U x) ∂μHE[n - 1]) :
    ∃ F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn F Ω ∧
      ∀ x ∈ Ω, ∀ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → f x ν = ⟪F x, ν⟫ := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ ∑ i : Fin n, f x (e i) • e i
  have hF_cont : ContinuousOn F Ω :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      (hf_cont (e i) (e.norm_eq_one i)).smul continuousOn_const
  refine ⟨F, hF_cont, fun x₀ hx₀ ν hν ↦ ?_⟩
  have hν_ne : ν ≠ 0 := fun h0 ↦ by simp [h0] at hν
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn_zero : n = 0 := by omega
    subst hn_zero
    exact hν_ne (Subsingleton.elim ν 0)
  let w : Option (Fin n) → EuclideanSpace ℝ (Fin n) := fun o ↦
    match o with
    | none => ν
    | some i => e i
  have hw_ne : ∀ o : Option (Fin n), w o ≠ 0 := by
    rintro (_ | i)
    · exact hν_ne
    · exact fun h0 ↦ by simpa [w, h0] using e.norm_eq_one i
  obtain ⟨b, hb_ne⟩ := exists_orthonormalBasis_forall_inner_ne_zero n hn1
    finrank_euclideanSpace_fin w hw_ne
  have hf_ν : f x₀ ν = ∑ j : Fin n, ⟪ν, b j⟫ * f x₀ (b j) :=
    cauchy_simplex_of_forall_inner_ne_zero hn1 hp hf_cont hbal hx₀ hν b (hb_ne none)
  have hf_ei (i : Fin n) : f x₀ (e i) = ∑ j : Fin n, ⟪e i, b j⟫ * f x₀ (b j) :=
    cauchy_simplex_of_forall_inner_ne_zero hn1 hp hf_cont hbal hx₀ (e.norm_eq_one i) b
      (hb_ne (some i))
  calc f x₀ ν
      = ∑ j : Fin n, ⟪ν, b j⟫ * f x₀ (b j) := hf_ν
    _ = ∑ j : Fin n, (∑ i : Fin n, ⟪e i, ν⟫ * ⟪e i, b j⟫) * f x₀ (b j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← e.sum_inner_mul_inner ν (b j)]
        have h1 : ∑ i : Fin n, ⟪ν, e i⟫ * ⟪e i, b j⟫ = ∑ i : Fin n, ⟪e i, ν⟫ * ⟪e i, b j⟫ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm ν (e i)]
        rw [h1]
    _ = ∑ i : Fin n, ⟪e i, ν⟫ * (∑ j : Fin n, ⟪e i, b j⟫ * f x₀ (b j)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = ∑ i : Fin n, ⟪e i, ν⟫ * f x₀ (e i) := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hf_ei i]
    _ = ⟪F x₀, ν⟫ := by
        simp only [F, sum_inner, real_inner_smul_left]
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Uniqueness of the Cauchy flux vector field on `Ω` (Theorem 6.1, uniqueness).** Any two vector
fields `F₁, F₂` satisfying `⟪F₁ x, ν⟫ = f x ν = ⟪F₂ x, ν⟫` for all `x ∈ Ω` and all unit vectors `ν`
agree everywhere on `Ω`. -/
theorem cauchy_tetrahedron_unique {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {F₁ F₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF₁ : ∀ x ∈ Ω, ∀ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → f x ν = ⟪F₁ x, ν⟫)
    (hF₂ : ∀ x ∈ Ω, ∀ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → f x ν = ⟪F₂ x, ν⟫) :
    EqOn F₁ F₂ Ω := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  intro x hx
  rw [← e.sum_repr' (F₁ x), ← e.sum_repr' (F₂ x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : ⟪e i, F₁ x⟫ = ⟪e i, F₂ x⟫ := by
    rw [real_inner_comm (F₁ x) (e i), real_inner_comm (F₂ x) (e i)]
    rw [← hF₁ x hx (e i) (e.norm_eq_one i), ← hF₂ x hx (e i) (e.norm_eq_one i)]
  rw [heq]

end CauchyTetrahedronProof

/-! ### Non-vacuity witness on the open unit disk in `ℝ²` -/

section NonVacuityWitness

/-- Concrete non-constant smooth polynomial vector field `F(x) = (x₀² - x₁, 2 x₀ x₁ + x₁²)` on
`ℝ²`, used to witness non-vacuity of all hypotheses of `cauchy_tetrahedron` on the open unit
disk. -/
noncomputable def polynomialFluxFieldFinTwo (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0 ^ 2 - x 1, 2 * x 0 * x 1 + x 1 ^ 2]

theorem polynomialFluxFieldFinTwo_def (x : EuclideanSpace ℝ (Fin 2)) :
    polynomialFluxFieldFinTwo x = !₂[x 0 ^ 2 - x 1, 2 * x 0 * x 1 + x 1 ^ 2] := by
  rfl

@[simp, grind =]
theorem polynomialFluxFieldFinTwo_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    polynomialFluxFieldFinTwo x 0 = x 0 ^ 2 - x 1 := by
  simp [polynomialFluxFieldFinTwo]

@[simp, grind =]
theorem polynomialFluxFieldFinTwo_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    polynomialFluxFieldFinTwo x 1 = 2 * x 0 * x 1 + x 1 ^ 2 := by
  simp [polynomialFluxFieldFinTwo]

/-- `polynomialFluxFieldFinTwo` is smooth (`C^∞`) on `ℝ²` and non-constant on the open unit disk. -/
theorem contDiff_polynomialFluxFieldFinTwo :
    ContDiff ℝ (⊤ : ℕ∞) polynomialFluxFieldFinTwo := by
  rw [contDiff_piLp]
  intro i
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  fin_cases i
  · dsimp only [Fin.zero_eta]
    simp_rw [polynomialFluxFieldFinTwo_apply_zero]
    exact (π₀.contDiff.pow 2).sub π₁.contDiff
  · dsimp only [Fin.mk_one]
    simp_rw [polynomialFluxFieldFinTwo_apply_one]
    exact ((contDiff_const.mul π₀.contDiff).mul π₁.contDiff).add (π₁.contDiff.pow 2)

/-- Non-vacuity theorem: on the open unit disk `Ω = ball 0 1 ⊆ ℝ²`, `polynomialFluxFieldFinTwo`
provides a non-constant vector field whose divergence production `p = -div F` and flux density
`f(x, ν) = ⟪F x, ν⟫` simultaneously inhabit all hypotheses of `cauchy_tetrahedron`, with `Ω`
containing nonempty open polytopes. -/
theorem exists_nonconstant_cauchy_tetrahedron_witness_finTwo :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let F := polynomialFluxFieldFinTwo
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (fderiv ℝ F x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun x ν ↦ ⟪F x, ν⟫
    (∃ x₁ ∈ Ω, ∃ x₂ ∈ Ω, F x₁ ≠ F x₂) ∧
    (∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpenPolytopeIn Ω U) ∧
    MemLp p ∞ (volume.restrict Ω) ∧
    (∀ ν : EuclideanSpace ℝ (Fin 2), ‖ν‖ = 1 → ContinuousOn (fun x ↦ f x ν) Ω) ∧
    (∀ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpenPolytopeIn Ω U →
      ∫ x in U, p x = ∫ x in frontier U, f x (interiorUnitNormal U x) ∂μHE[2 - 1]) := by
  intro Ω F p f
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_polynomialFluxFieldFinTwo
  have hF_c1 : ContDiff ℝ 1 F := hF_smooth.of_le (by simp)
  have hnonconst : ∃ x₁ ∈ Ω, ∃ x₂ ∈ Ω, F x₁ ≠ F x₂ := by
    refine ⟨0, mem_ball_self one_pos, !₂[0, (1 : ℝ) / 2], ?_, ?_⟩
    · rw [Opens.mem_mk, mem_ball_zero_iff, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one,
        Real.norm_eq_abs, zero_pow (by decide : 2 ≠ 0), zero_add, sq_abs]
      rw [Real.sqrt_sq (by norm_num)]
      norm_num
    · intro hEq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
      simp [F] at h0
  have hpoly_ex : ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpenPolytopeIn Ω U := by
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let ν : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e 0, -e 0, e 1, -e 1]
    let c : Fin 4 → ℝ := fun _ ↦ -(1 : ℝ) / 4
    set U : Set (EuclideanSpace ℝ (Fin 2)) := ⋂ k : Fin 4, {x | c k < ⟪x, ν k⟫}
    have h0U : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U := by
      rw [mem_iInter]; intro k; simp [c]
      norm_num
    have hν_norm (k : Fin 4) : ‖ν k‖ = 1 := by
      fin_cases k <;> simp [ν, e.norm_eq_one]
    have hcl_sub : closure U ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
      rw [closure_iInter_halfSpace_eq ν c ⟨0, h0U⟩]
      intro x hx
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      have hx_coord (k : Fin 4) : -(1 : ℝ) / 4 ≤ ⟪x, ν k⟫ := mem_iInter.mp hx k
      have he0 : ⟪x, e 0⟫ = x 0 :=
        EuclideanSpace.inner_basisFun_real (Fin 2) x 0
      have he1 : ⟪x, e 1⟫ = x 1 :=
        EuclideanSpace.inner_basisFun_real (Fin 2) x 1
      have hx0_lo : -(1 : ℝ) / 4 ≤ x 0 := by
        have h := hx_coord 0
        simpa [ν, he0] using h
      have hx0_hi : x 0 ≤ (1 : ℝ) / 4 := by
        have h := hx_coord 1
        simp only [ν, Matrix.cons_val_one, Matrix.cons_val_zero, inner_neg_right, he0] at h
        linarith
      have hx1_lo : -(1 : ℝ) / 4 ≤ x 1 := by
        have h := hx_coord 2
        simpa [ν, he1] using h
      have hx1_hi : x 1 ≤ (1 : ℝ) / 4 := by
        have h := hx_coord 3
        have hν3 : ν 3 = -e 1 := rfl
        rw [hν3, inner_neg_right, he1] at h
        linarith
      rw [Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith
    refine ⟨U, isOpenPolytopeIn_iff.mpr ⟨⟨0, h0U⟩,
      isBounded_closedBall.subset (subset_closure.trans hcl_sub),
      hcl_sub.trans (closedBall_subset_ball (by norm_num)), 4, ν, c, hν_norm, rfl⟩⟩
  have hp_cont : Continuous p := by
    have hfderiv_cont : Continuous (fderiv ℝ F) := hF_smooth.continuous_fderiv (by simp)
    let trL : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ :=
      (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))).comp
        (ContinuousLinearMap.coeLM ℝ :
          (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    exact (trL.toContinuousLinearMap.continuous.comp hfderiv_cont).neg
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn
    hp_cont.continuousOn
  have hp_memLp : MemLp p ∞ (volume.restrict Ω) := by
    refine memLp_top_of_bound hp_cont.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hC x (ball_subset_closedBall hx)
  obtain ⟨_, hf_c, hbal_c⟩ := classical_balance_law_of_contDiffOn hF_c1.contDiffOn hp_memLp
  exact ⟨hnonconst, hpoly_ex, hp_memLp, hf_c, hbal_c⟩

end NonVacuityWitness

end Papers.arxiv_2410_09214
