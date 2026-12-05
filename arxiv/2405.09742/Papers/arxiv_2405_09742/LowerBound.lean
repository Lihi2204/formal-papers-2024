module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Ashok Cutkosky, "Random
   Scaling and Momentum for Non-smooth Non-convex Optimization", arXiv:2405.09742 (v1),
   https://arxiv.org/abs/2405.09742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ZeroChainExt
public import Papers.arxiv_2405_09742.CriterionReduction
public import Papers.arxiv_2405_09742.LowerBoundOracle

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lower Bound for Finding `(c, ε)`-Stationary Points (`Corollary \ref{cor:lower-bound}`)

Proves the repaired minimax lower bound for finding `(c, ε)`-stationary points
(`Corollary \ref{cor:lower-bound}`, `lower.tex:15-18`) unconditionally under standard Lean axioms:
1. **`SO(n)` equal-coordinate second moment and stabilizer lifting**: for any stabilizer-invariant
   measurable map `v : SO(d) → ℝ^d` with `‖v U‖ ≤ R`, the second moment along rotated chain
   direction `j'` (`j'.val < d - m`) satisfies `𝔼_U[⟪v U, L_U e_{j'}⟫^2] ≤ R^2 / (d - m)`.
2. **Randomized first-order algorithms and decoupled trajectories**: uses the canonical
   `Optimization.RandFirstOrderAlg` and `Optimization.algQueryZero` rollout together with
   `truncCount`, `algHistTrunc`, and `algQueryAt` for stabilizer invariance up to
   `truncCount zExt t` and trajectory coupling whenever all active chain coordinates remain in
   `[-1 / 2, 1 / 2]`.
3. **Minimax lower bound (`lower_bound_cor`, `lower_bound_cor_from`)**: Markov on
   `truncCount zExt K < T`, Chebyshev + union bound over `(t, j)`, and Tonelli/Fubini yield the
   explicit constant `lowerBoundConst = 1 / 120000000000000000` and hard instance
   `(F, gradEst, μZ)` defeating any `K`-query randomized first-order algorithm when
   `K ≤ C_lb * FStar * G^2 * c^(1/2) * ε^(-7/2)`, both from `0` (`lower_bound_cor`) and from
   any initial point `x₀` (`lower_bound_cor_from`), together with the joint-hypothesis witness
   `lower_bound_witness`.

## Main declarations

- `integral_inner_stabilizer_inv_sq_le`
- `truncCount`, `lowerBoundConst`
- `lower_bound_cor`, `lower_bound_cor_from`, `lower_bound_witness`

## Source correspondence

- `lower.tex`: `Section \ref{sec:lower}`, `Corollary \ref{cor:lower-bound}` (repaired quantifier
  order and small-`ε` regime; see `Errata.lean` and `Papers/arxiv-2405.09742/README.md`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2405_09742

/-! ### 1. `SO(n)` Second Moment and Stabilizer Lifting -/

section HaarSecondMoment

private lemma norm_euclideanSpace_single_one {n : ℕ} (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

private def sphereSingle {n : ℕ} (i : Fin n) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨EuclideanSpace.single i (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, norm_euclideanSpace_single_one]⟩

private lemma so_exists_map_single_eq {n : ℕ} (hn : 2 ≤ n) (j₁ j₂ : Fin n) :
    ∃ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv g
        (EuclideanSpace.single j₂ (1 : ℝ)) = EuclideanSpace.single j₁ (1 : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨g₁, hg₁⟩ :=
    Matrix.SpecialOrthogonalGroup.exists_actSphere_northPole_eq (d := n) hn (sphereSingle j₁)
  obtain ⟨g₂, hg₂⟩ :=
    Matrix.SpecialOrthogonalGroup.exists_actSphere_northPole_eq (d := n) hn (sphereSingle j₂)
  refine ⟨g₁ * g₂⁻¹, ?_⟩
  have hact : Matrix.SpecialOrthogonalGroup.actSphere (g₁ * g₂⁻¹) (sphereSingle j₂) =
      sphereSingle j₁ := by
    rw [Matrix.SpecialOrthogonalGroup.actSphere_mul, ← hg₂,
      Matrix.SpecialOrthogonalGroup.actSphere_inv_actSphere, hg₁]
  have hcoe := congrArg Subtype.val hact
  simpa [Matrix.SpecialOrthogonalGroup.coe_actSphere, sphereSingle] using hcoe

private lemma continuous_toLinearIsometryEquiv_single {n : ℕ} (j : Fin n) :
    Continuous (fun h : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv h (EuclideanSpace.single j (1 : ℝ))) := by
  have heq :
      (fun h : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
        Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv h
          (EuclideanSpace.single j (1 : ℝ))) =
      fun h : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
        WithLp.toLp 2 ((h : Matrix (Fin n) (Fin n) ℝ).col j) := by
    ext h k
    rw [Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_single]
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun k ↦ continuous_subtype_val.matrix_elem k j)

private lemma continuous_inner_toLinearIsometryEquiv_single {n : ℕ}
    (w : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    Continuous (fun h : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
      ⟪w, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv h
        (EuclideanSpace.single j (1 : ℝ))⟫_ℝ) :=
  continuous_const.inner (continuous_toLinearIsometryEquiv_single j)

private lemma integral_inner_toLinearIsometryEquiv_single_sq {n : ℕ} (hn : 2 ≤ n)
    (w : EuclideanSpace ℝ (Fin n)) (j₀ : Fin n) :
    ∫ h : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ⟪w, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv h
        (EuclideanSpace.single j₀ (1 : ℝ))⟫_ℝ ^ 2
      ∂(Matrix.SpecialOrthogonalGroup.haarProbMeasure n) = ‖w‖ ^ 2 / (n : ℝ) := by
  let μ := Matrix.SpecialOrthogonalGroup.haarProbMeasure n
  let L := @Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv n
  let f : Fin n → Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ :=
    fun k h ↦ ⟪w, L h (EuclideanSpace.single k (1 : ℝ))⟫_ℝ ^ 2
  have hint : ∀ k : Fin n, Integrable (f k) μ := fun k ↦ by
    refine (integrable_const (‖w‖ ^ 2)).mono'
      (((continuous_inner_toLinearIsometryEquiv_single w k).pow 2).measurable.aestronglyMeasurable)
      (Eventually.of_forall fun h ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs := (abs_real_inner_le_norm w (L h (EuclideanSpace.single k (1 : ℝ)))).trans_eq (by
      rw [(L h).norm_map, norm_euclideanSpace_single_one, mul_one])
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact hcs)
  have heq_k : ∀ k : Fin n, ∫ h, f k h ∂μ = ∫ h, f j₀ h ∂μ := fun k ↦ by
    obtain ⟨g, hg⟩ := so_exists_map_single_eq hn j₀ k
    have hcongr : (fun h ↦ f k (h * g)) = f j₀ := funext fun h ↦ by
      dsimp only [f]
      rw [map_mul, LinearIsometryEquiv.mul_def, LinearIsometryEquiv.trans_apply, hg]
    rw [← integral_mul_right_eq_self (μ := μ) (f k) g, hcongr]
  have hparseval : ∀ h : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∑ k : Fin n, f k h = ‖w‖ ^ 2 := fun h ↦ by
    have hterm : ∀ k : Fin n, f k h = ((L h).symm w).ofLp k ^ 2 := fun k ↦ by
      dsimp only [f]
      have hadj : ⟪w, L h (EuclideanSpace.single k (1 : ℝ))⟫_ℝ =
          ⟪(L h).symm w, EuclideanSpace.single k (1 : ℝ)⟫_ℝ := by
        calc ⟪w, L h (EuclideanSpace.single k (1 : ℝ))⟫_ℝ
            = ⟪L h ((L h).symm w), L h (EuclideanSpace.single k (1 : ℝ))⟫_ℝ := by
                rw [LinearIsometryEquiv.apply_symm_apply]
          _ = ⟪(L h).symm w, EuclideanSpace.single k (1 : ℝ)⟫_ℝ := (L h).inner_map_map _ _
      rw [hadj]
      simp [EuclideanSpace.inner_single_right]
    simp_rw [hterm]
    rw [← LinearIsometryEquiv.norm_map (L h).symm w, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hsum : ∑ k : Fin n, ∫ h, f k h ∂μ = ‖w‖ ^ 2 := by
    rw [← integral_finsetSum _ fun k _ ↦ hint k]
    simp_rw [hparseval]
    rw [integral_const, probReal_univ, one_smul]
  simp_rw [heq_k] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact eq_div_of_mul_eq hn_pos.ne' (by linarith)

private def projSub (d m : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d - m)) :=
  WithLp.toLp 2 (fun i : Fin (d - m) ↦ u.ofLp (Fin.castLE (Nat.sub_le d m) i))

private lemma norm_projSub_sq_le (d m : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    ‖projSub d m u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, projSub, WithLp.ofLp_toLp]
  have hinj : Function.Injective (Fin.castLE (Nat.sub_le d m)) := Fin.castLE_injective _
  rw [← Finset.sum_image (f := fun r : Fin d ↦ (u.ofLp r) ^ 2)
    (g := Fin.castLE (Nat.sub_le d m)) fun _ _ _ _ heq ↦ hinj heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

private lemma inner_stabilizerEmb_single {d m : ℕ}
    (h : Matrix.specialOrthogonalGroup (Fin (d - m)) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {j' : Fin d} (hj' : j'.val < d - m) :
    ⟪u, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv
        (Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m) h)
        (EuclideanSpace.single j' (1 : ℝ))⟫_ℝ =
      ⟪projSub d m u, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv h
        (EuclideanSpace.single ⟨j'.val, hj'⟩ (1 : ℝ))⟫_ℝ := by
  let hmd := Nat.sub_le d m
  rw [Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_single,
    Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_single,
    PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp, Matrix.col_apply,
    projSub]
  have hinj : Function.Injective (Fin.castLE hmd) := Fin.castLE_injective _
  have hsplit := Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hmd)))
    (f := fun r : Fin d ↦
      (Matrix.SpecialOrthogonalGroup.stabilizerEmb hmd h : Matrix (Fin d) (Fin d) ℝ) r j' *
        u.ofLp r)
    fun r _ hr ↦ by
      have hge : d - m ≤ r.val := by
        by_contra hlt
        push Not at hlt
        exact hr (Finset.mem_image.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      have hne : r ≠ j' := by
        intro hEq; subst hEq; omega
      rw [Matrix.SpecialOrthogonalGroup.stabilizerEmb_apply_of_le_left hmd h hge j',
        ite_eq_right hne, zero_mul]
  rw [← hsplit, Finset.sum_image fun _ _ _ _ heq ↦ hinj heq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hj'_eq : j' = Fin.castLE hmd ⟨j'.val, hj'⟩ := rfl
  conv_lhs => rw [hj'_eq, Matrix.SpecialOrthogonalGroup.stabilizerEmb_castLE]

theorem integral_inner_stabilizer_inv_sq_le {d m : ℕ} (hm2 : 2 ≤ d - m) {R : ℝ} (hR : 0 ≤ R)
    (v : Matrix.specialOrthogonalGroup (Fin d) ℝ → EuclideanSpace ℝ (Fin d))
    (hmeas : Measurable v)
    (hbd : ∀ U : Matrix.specialOrthogonalGroup (Fin d) ℝ, ‖v U‖ ≤ R)
    (hinv : ∀ (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
      (h : Matrix.specialOrthogonalGroup (Fin (d - m)) ℝ),
      v (U * Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m) h) = v U)
    {j' : Fin d} (hj' : j'.val < d - m) :
    ∫ U : Matrix.specialOrthogonalGroup (Fin d) ℝ,
      ⟪v U, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
        (EuclideanSpace.single j' (1 : ℝ))⟫_ℝ ^ 2
      ∂(Matrix.SpecialOrthogonalGroup.haarProbMeasure d) ≤ R ^ 2 / ((d - m : ℕ) : ℝ) := by
  let μd := Matrix.SpecialOrthogonalGroup.haarProbMeasure d
  let μm := Matrix.SpecialOrthogonalGroup.haarProbMeasure (d - m)
  let S := Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m)
  let L := @Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv d
  let F : Matrix.specialOrthogonalGroup (Fin d) ℝ → ℝ :=
    fun U ↦ ⟪v U, L U (EuclideanSpace.single j' (1 : ℝ))⟫_ℝ ^ 2
  let G : Matrix.specialOrthogonalGroup (Fin d) ℝ ×
      Matrix.specialOrthogonalGroup (Fin (d - m)) ℝ → ℝ :=
    fun p ↦ F (p.1 * S p.2)
  have hmeasF : Measurable F :=
    (continuous_inner.measurable.comp
      (hmeas.prodMk (continuous_toLinearIsometryEquiv_single j').measurable)).pow_const 2
  have hmeasMul : Measurable (fun p : Matrix.specialOrthogonalGroup (Fin d) ℝ ×
      Matrix.specialOrthogonalGroup (Fin (d - m)) ℝ ↦ p.1 * S p.2) :=
    measurable_fst.mul
      ((Matrix.SpecialOrthogonalGroup.measurable_stabilizerEmb _).comp measurable_snd)
  have hmeasG : Measurable G := hmeasF.comp hmeasMul
  have hbdF : ∀ U : Matrix.specialOrthogonalGroup (Fin d) ℝ, ‖F U‖ ≤ R ^ 2 := fun U ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |⟪v U, L U (EuclideanSpace.single j' (1 : ℝ))⟫_ℝ| ≤ R :=
      (abs_real_inner_le_norm _ _).trans
        (by rw [(L U).norm_map, norm_euclideanSpace_single_one, mul_one]; exact hbd U)
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hR]; exact h1)
  have hintG : Integrable G (μd.prod μm) :=
    (integrable_const (R ^ 2)).mono' hmeasG.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hbdF (p.1 * S p.2))
  have hlhs : ∫ h : Matrix.specialOrthogonalGroup (Fin (d - m)) ℝ,
      ∫ U : Matrix.specialOrthogonalGroup (Fin d) ℝ, G (U, h) ∂μd ∂μm =
      ∫ U : Matrix.specialOrthogonalGroup (Fin d) ℝ, F U ∂μd := by
    have hin : ∀ h, ∫ U, G (U, h) ∂μd = ∫ U, F U ∂μd := fun h ↦
      integral_mul_right_eq_self (μ := μd) F (S h)
    simp_rw [hin, integral_const, probReal_univ, one_smul]
  have hswap_eq : ∫ U, ∫ h, G (U, h) ∂μm ∂μd = ∫ U, F U ∂μd := by
    rw [← hlhs]
    dsimp only [G]
    exact integral_integral_swap (μ := μd) (ν := μm)
      (f := fun U h ↦ F (U * S h)) hintG
  have hrhs_pw : ∀ U : Matrix.specialOrthogonalGroup (Fin d) ℝ,
      ∫ h : Matrix.specialOrthogonalGroup (Fin (d - m)) ℝ, G (U, h) ∂μm ≤
        R ^ 2 / ((d - m : ℕ) : ℝ) := fun U ↦ by
    let w : EuclideanSpace ℝ (Fin (d - m)) := projSub d m ((L U).symm (v U))
    have heq_h : (fun h : Matrix.specialOrthogonalGroup (Fin (d - m)) ℝ ↦ G (U, h)) =
        fun h ↦ ⟪w, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv h
          (EuclideanSpace.single ⟨j'.val, hj'⟩ (1 : ℝ))⟫_ℝ ^ 2 := funext fun h ↦ by
      dsimp only [G, F, w]
      rw [hinv U h, map_mul, LinearIsometryEquiv.mul_def, LinearIsometryEquiv.trans_apply]
      have hadj : ⟪v U, L U (L (S h) (EuclideanSpace.single j' (1 : ℝ)))⟫_ℝ =
          ⟪(L U).symm (v U), L (S h) (EuclideanSpace.single j' (1 : ℝ))⟫_ℝ := by
        calc ⟪v U, L U (L (S h) (EuclideanSpace.single j' (1 : ℝ)))⟫_ℝ
            = ⟪L U ((L U).symm (v U)),
                L U (L (S h) (EuclideanSpace.single j' (1 : ℝ)))⟫_ℝ := by
                rw [LinearIsometryEquiv.apply_symm_apply]
          _ = ⟪(L U).symm (v U), L (S h) (EuclideanSpace.single j' (1 : ℝ))⟫_ℝ :=
                (L U).inner_map_map _ _
      rw [hadj, inner_stabilizerEmb_single h ((L U).symm (v U)) hj']
    rw [heq_h, integral_inner_toLinearIsometryEquiv_single_sq hm2 w ⟨j'.val, hj'⟩]
    have hw_norm : ‖w‖ ^ 2 ≤ R ^ 2 := by
      calc ‖w‖ ^ 2 ≤ ‖(L U).symm (v U)‖ ^ 2 := norm_projSub_sq_le d m ((L U).symm (v U))
        _ = ‖v U‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ R ^ 2 := sq_le_sq.mpr
            (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR]; exact hbd U)
    exact div_le_div_of_nonneg_right hw_norm (Nat.cast_nonneg _)
  have hintU : Integrable (fun U ↦ ∫ h, G (U, h) ∂μm) μd := by
    refine (integrable_const (R ^ 2)).mono' ?_ (Eventually.of_forall fun U ↦ ?_)
    · have hsm : StronglyMeasurable
          (Function.uncurry fun U h ↦ F (U * S h)) := hmeasG.stronglyMeasurable
      exact hsm.integral_prod_right.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact (hrhs_pw U).trans (div_le_self (sq_nonneg R) (by exact_mod_cast (by omega : 1 ≤ d - m)))
  calc ∫ U, F U ∂μd
      = ∫ U, ∫ h, G (U, h) ∂μm ∂μd := hswap_eq.symm
    _ ≤ ∫ _U, R ^ 2 / ((d - m : ℕ) : ℝ) ∂μd :=
        integral_mono hintU (integrable_const _) hrhs_pw
    _ = R ^ 2 / ((d - m : ℕ) : ℝ) := by rw [integral_const, probReal_univ, one_smul]

end HaarSecondMoment

/-! ### 2. Randomized First-Order Algorithms and Decoupled Trajectories -/

section Algorithms

/-- Cumulative number of `true` coin flips among the first `t` queries. -/
def truncCount (zExt : ℕ → Bool) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, if zExt i then 1 else 0

/-- Definitional unfolding of `truncCount`. -/
theorem truncCount_def (zExt : ℕ → Bool) (t : ℕ) :
    truncCount zExt t = ∑ i ∈ Finset.range t, if zExt i then 1 else 0 := by
  unfold truncCount; rfl

@[simp]
theorem truncCount_zero (zExt : ℕ → Bool) : truncCount zExt 0 = 0 := by
  simp [truncCount]

theorem truncCount_succ (zExt : ℕ → Bool) (t : ℕ) :
    truncCount zExt (t + 1) = truncCount zExt t + if zExt t then 1 else 0 := by
  dsimp only [truncCount]
  rw [Finset.sum_range_succ]

theorem truncCount_mono (zExt : ℕ → Bool) {s t : ℕ} (hst : s ≤ t) :
    truncCount zExt s ≤ truncCount zExt t := by
  dsimp only [truncCount]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hst)

/-- Decoupled trajectory oracle history using `penalizedGradEstTrunc` at truncation budget
`truncCount zExt t`. -/
private def algHistTrunc {d T : ℕ} (hTd : T ≤ d) (lam H0 p : ℝ)
    (alg : Optimization.RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (r : alg.Seed) (zExt : ℕ → Bool) : (t : ℕ) → Fin t → EuclideanSpace ℝ (Fin d)
  | 0 => Fin.elim0
  | t + 1 =>
      let prev := algHistTrunc hTd lam H0 p alg U r zExt t
      let x := alg.step t r prev
      let g := penalizedGradEstTrunc U T hTd lam H0 p (truncCount zExt t) x (zExt t)
      Fin.snoc prev g

/-- Uniform query/output point along the decoupled trajectory (`t < K` gives query `t`, `t = K`
gives final output). -/
private def algQueryAt {d T K : ℕ} (hTd : T ≤ d) (lam H0 p : ℝ)
    (alg : Optimization.RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (r : alg.Seed) (zExt : ℕ → Bool) (t : Fin (K + 1)) : EuclideanSpace ℝ (Fin d) :=
  alg.step t.val r (algHistTrunc hTd lam H0 p alg U r zExt t.val)

private lemma algHistTrunc_mul_stabilizerEmb {d T m : ℕ} (hTd : T ≤ d) (lam H0 p : ℝ)
    (alg : Optimization.RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (h : Matrix.specialOrthogonalGroup (Fin (d - m)) ℝ)
    (r : alg.Seed) (zExt : ℕ → Bool) :
    ∀ s : ℕ, truncCount zExt s ≤ m →
      algHistTrunc hTd lam H0 p alg
          (U * Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m) h) r zExt s =
        algHistTrunc hTd lam H0 p alg U r zExt s
  | 0, _ => rfl
  | s + 1, hm => by
      have hs_le : truncCount zExt s ≤ m :=
        (truncCount_mono zExt (Nat.le_succ s)).trans hm
      have hprev := algHistTrunc_mul_stabilizerEmb hTd lam H0 p alg U h r zExt s hs_le
      have hbm : truncCount zExt s + (if zExt s then 1 else 0) ≤ m := by
        rwa [← truncCount_succ]
      have hg := penalizedGradEstTrunc_mul_stabilizerEmb hTd U h lam H0 p
        (alg.step s r (algHistTrunc hTd lam H0 p alg U r zExt s)) (zExt s) hbm
      dsimp only [algHistTrunc]
      rw [hprev, hg]

private lemma algQueryAt_mul_stabilizerEmb {d T K : ℕ} (hTd : T ≤ d) (lam H0 p : ℝ)
    (alg : Optimization.RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (r : alg.Seed) (zExt : ℕ → Bool)
    (t : Fin (K + 1)) (h : Matrix.specialOrthogonalGroup (Fin (d - truncCount zExt t.val)) ℝ) :
    algQueryAt hTd lam H0 p alg
        (U * Matrix.SpecialOrthogonalGroup.stabilizerEmb
          (Nat.sub_le d (truncCount zExt t.val)) h) r zExt t =
      algQueryAt hTd lam H0 p alg U r zExt t := by
  dsimp only [algQueryAt]
  rw [algHistTrunc_mul_stabilizerEmb hTd lam H0 p alg U h r zExt t.val le_rfl]

private lemma measurable_algHistTrunc_prod {d T : ℕ} (hTd : T ≤ d) (lam H0 p : ℝ)
    (alg : Optimization.RandFirstOrderAlg (EuclideanSpace ℝ (Fin d))) (zExt : ℕ → Bool) :
    ∀ t : ℕ, Measurable (fun q : Matrix.specialOrthogonalGroup (Fin d) ℝ × alg.Seed ↦
      algHistTrunc hTd lam H0 p alg q.1 q.2 zExt t)
  | 0 => by
      dsimp only [algHistTrunc]
      exact measurable_const
  | t + 1 => by
      have ih := measurable_algHistTrunc_prod hTd lam H0 p alg zExt t
      have hx : Measurable (fun q : Matrix.specialOrthogonalGroup (Fin d) ℝ × alg.Seed ↦
          alg.step t q.2 (algHistTrunc hTd lam H0 p alg q.1 q.2 zExt t)) :=
        (alg.measurable_step t).comp (measurable_snd.prodMk ih)
      have hg : Measurable (fun q : Matrix.specialOrthogonalGroup (Fin d) ℝ × alg.Seed ↦
          penalizedGradEstTrunc q.1 T hTd lam H0 p (truncCount zExt t)
            (alg.step t q.2 (algHistTrunc hTd lam H0 p alg q.1 q.2 zExt t)) (zExt t)) :=
        (measurable_penalizedGradEstTrunc_prod hTd lam H0 p (truncCount zExt t) (zExt t)).comp
          (measurable_fst.prodMk hx)
      rw [measurable_pi_iff]
      intro i
      refine Fin.lastCases ?_ ?_ i
      · have heq : (fun q : Matrix.specialOrthogonalGroup (Fin d) ℝ × alg.Seed ↦
            algHistTrunc hTd lam H0 p alg q.1 q.2 zExt (t + 1) (Fin.last t)) =
            fun q ↦ penalizedGradEstTrunc q.1 T hTd lam H0 p (truncCount zExt t)
              (alg.step t q.2 (algHistTrunc hTd lam H0 p alg q.1 q.2 zExt t)) (zExt t) :=
          funext fun q ↦ by dsimp only [algHistTrunc]; exact Fin.snoc_last _ _
        rw [heq]
        exact hg
      · intro j
        have heq : (fun q : Matrix.specialOrthogonalGroup (Fin d) ℝ × alg.Seed ↦
            algHistTrunc hTd lam H0 p alg q.1 q.2 zExt (t + 1) j.castSucc) =
            fun q ↦ algHistTrunc hTd lam H0 p alg q.1 q.2 zExt t j :=
          funext fun q ↦ by dsimp only [algHistTrunc]; exact Fin.snoc_castSucc _ _ _
        rw [heq]
        exact (measurable_pi_apply j).comp ih

private lemma measurable_algQueryAt_prod {d T K : ℕ} (hTd : T ≤ d) (lam H0 p : ℝ)
    (alg : Optimization.RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    (zExt : ℕ → Bool) (t : Fin (K + 1)) :
    Measurable (fun q : Matrix.specialOrthogonalGroup (Fin d) ℝ × alg.Seed ↦
      algQueryAt hTd lam H0 p alg q.1 q.2 zExt t) :=
  (alg.measurable_step t.val).comp
    (measurable_snd.prodMk (measurable_algHistTrunc_prod hTd lam H0 p alg zExt t.val))

private lemma algHistTrunc_eq_algHist {d T K : ℕ} (hTd : T ≤ d) {lam H0 p : ℝ} (hlam : lam ≠ 0)
    (alg : Optimization.RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (r : alg.Seed) (zExt : ℕ → Bool)
    (htr : truncCount zExt K < T)
    (hgood : ∀ (t : Fin (K + 1)) (j : Fin T), truncCount zExt t.val ≤ j.val →
      |yHatCoord U T hTd lam (algQueryAt hTd lam H0 p alg U r zExt t) j.val| ≤ 1 / 2) :
    ∀ s : ℕ, s ≤ K →
      algHistTrunc hTd lam H0 p alg U r zExt s =
        fun i : Fin s ↦
          penalizedGradEst U T hTd lam H0 p
            (Optimization.algQueryZero alg (penalizedGradEst U T hTd lam H0 p) r zExt i.val)
            (zExt i.val)
  | 0, _ => Subsingleton.elim _ _
  | s + 1, hs => by
      have hsK : s < K := by omega
      have hprev := algHistTrunc_eq_algHist hTd hlam alg U r zExt htr hgood s hsK.le
      have hm_lt : truncCount zExt s < T :=
        lt_of_le_of_lt (truncCount_mono zExt hsK.le) htr
      have hcoord : ∀ j : ℕ, truncCount zExt s ≤ j → j < T →
          |yHatCoord U T hTd lam (alg.step s r
            (algHistTrunc hTd lam H0 p alg U r zExt s)) j| ≤ 1 / 2 := by
        intro j hj1 hj2
        exact hgood ⟨s, Nat.lt_succ_of_lt hsK⟩ ⟨j, hj2⟩ hj1
      have hge := penalizedGradEstTrunc_eq hTd hm_lt U hlam H0 p _ (zExt s) hcoord
      have hstep_eq : alg.step s r (algHistTrunc hTd lam H0 p alg U r zExt s) =
          Optimization.algQueryZero alg (penalizedGradEst U T hTd lam H0 p) r zExt s := by
        rw [hprev, ← Optimization.algQueryZero_eq]
      ext i
      refine Fin.lastCases ?_ ?_ i
      · dsimp only [algHistTrunc]
        rw [Fin.snoc_last, hge, hstep_eq]
        rfl
      · intro j
        dsimp only [algHistTrunc]
        rw [Fin.snoc_castSucc, hprev]
        rfl

private lemma stationarityNorm_gt_two_mul_eps_of_good {d T K : ℕ} (hTd : T ≤ d)
    {lam H0 p c ε : ℝ} (hlam : 0 < lam) (hH0 : 0 ≤ H0) (hc : 0 < c) (hε : 0 < ε)
    (hH_sq : (Real.sqrt (c * ε)) ^ 2 / ε = c)
    (hHL : 96 * H0 ≤ Real.sqrt (c * ε)) (hgap : 150 * ε ≤ H0 * lam)
    (alg : Optimization.RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    (U : Matrix.specialOrthogonalGroup (Fin d) ℝ) (r : alg.Seed) (zExt : ℕ → Bool)
    (htr : truncCount zExt K < T)
    (hgood : ∀ (t : Fin (K + 1)) (j : Fin T), truncCount zExt t.val ≤ j.val →
      |yHatCoord U T hTd lam (algQueryAt hTd lam H0 p alg U r zExt t) j.val| ≤ 1 / 2) :
    2 * ε < stationarityNorm (smoothHardObjective U T lam H0) c
      (Optimization.algQueryZero alg (penalizedGradEst U T hTd lam H0 p) r zExt K) := by
  have heq_K := algHistTrunc_eq_algHist hTd hlam.ne' alg U r zExt htr hgood K le_rfl
  have hout :
      Optimization.algQueryZero alg (penalizedGradEst U T hTd lam H0 p) r zExt K =
        algQueryAt hTd lam H0 p alg U r zExt ⟨K, Nat.lt_succ_self K⟩ := by
    rw [Optimization.algQueryZero_eq, ← heq_K]
    rfl
  rw [hout]
  have hy := hgood ⟨K, Nat.lt_succ_self K⟩ ⟨truncCount zExt K, htr⟩ le_rfl
  rw [yHatCoord_eq_ofLp hTd U lam _ htr] at hy
  have hnorm_grad : ((1 : ℝ) / 60) * H0 * lam ≤
      ‖gradient (smoothHardObjective U T lam H0)
        (algQueryAt hTd lam H0 p alg U r zExt ⟨K, Nat.lt_succ_self K⟩)‖ := by
    refine norm_gradient_smoothHardObjective_ge U hTd hlam hH0 ?_
    refine ⟨truncCount zExt K, htr, ?_⟩
    rwa [revEquiv_apply_ofLp, ← revChainIdx_def hTd htr] at hy
  have hLip : TauCeti.HasLipschitzGrad (Real.sqrt (c * ε)) (smoothHardObjective U T lam H0)
      (gradient (smoothHardObjective U T lam H0)) := by
    have h0 := hasLipschitzGrad_smoothHardObjective U T hlam hH0
    exact ⟨by positivity, h0.hasFDerivAt, fun x y ↦
      (h0.lipschitz x y).trans (mul_le_mul_of_nonneg_right hHL (norm_nonneg _))⟩
  have hred := norm_gradient_le_stationarityNorm_add_quarter_of_hasLipschitzGrad
    (x := algQueryAt hTd lam H0 p alg U r zExt ⟨K, Nat.lt_succ_self K⟩) hLip hε
  rw [hH_sq] at hred
  linarith

end Algorithms

/-! ### 3. Probabilistic Bounds and Minimax Lower Bound (`Corollary \ref{cor:lower-bound}`) -/

section MinimaxLowerBound

private lemma prob_truncCount_ge_le {K T : ℕ} (hT : 0 < T) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hKpT : (K : ℝ) * p ≤ (T : ℝ) / 4) :
    let μZ : Measure (Fin K → Bool) := Measure.pi fun _ : Fin K ↦ bernoulliBoolMeasure p
    let zExt : (Fin K → Bool) → ℕ → Bool := fun z k ↦ if hk : k < K then z ⟨k, hk⟩ else false
    μZ {z | T ≤ truncCount (zExt z) K} ≤ (1 / 4 : ℝ≥0∞) := by
  intro μZ zExt
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  have : ∀ _ : Fin K, IsProbabilityMeasure (bernoulliBoolMeasure p) := fun _ ↦ inferInstance
  let f : Fin K → (Fin K → Bool) → ℝ := fun i z ↦ if z i then 1 else 0
  let F : (Fin K → Bool) → ℝ := fun z ↦ ∑ i : Fin K, f i z
  have hF_eq : ∀ z : Fin K → Bool, (truncCount (zExt z) K : ℝ) = F z := fun z ↦ by
    have hsum : truncCount (zExt z) K = ∑ i : Fin K, if z i then 1 else 0 := by
      dsimp only [truncCount, zExt]
      rw [← Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ if (if hk : k < K then z ⟨k, hk⟩ else false) then 1 else 0)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.isLt]
    rw [hsum]
    simp [F, f]
  have hint_i : ∀ i : Fin K, Integrable (f i) μZ := fun i ↦
    (integrable_const (1 : ℝ)).mono'
      (((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (measurable_pi_apply i)).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by dsimp only [f]; split_ifs <;> norm_num)
  have hint_F : Integrable F μZ := integrable_finsetSum Finset.univ fun i _ ↦ hint_i i
  have hmean_i : ∀ i : Fin K, ∫ z : Fin K → Bool, f i z ∂μZ = p := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin K ↦ bernoulliBoolMeasure p) i
    have hmeas_b : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) :=
      Measurable.of_discrete
    have hcomp : ∫ z : Fin K → Bool, f i z ∂μZ =
        ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂(bernoulliBoolMeasure p) := by
      calc ∫ z : Fin K → Bool, f i z ∂μZ
          = ∫ z : Fin K → Bool,
              (fun b : Bool ↦ if b then (1 : ℝ) else 0) (Function.eval i z) ∂μZ := rfl
        _ = ∫ b : Bool, (if b then (1 : ℝ) else 0)
              ∂(Measure.map (Function.eval i) μZ) :=
            (integral_map (μ := μZ) (φ := Function.eval i)
              (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)
              (measurable_pi_apply i).aemeasurable hmeas_b.aestronglyMeasurable).symm
        _ = ∫ b : Bool, (if b then (1 : ℝ) else 0) ∂(bernoulliBoolMeasure p) := by
            rw [hmp.map_eq]
    rw [hcomp, integral_bernoulliBoolMeasure hp0 hp1]
    simp
  have hmean_F : ∫ z : Fin K → Bool, F z ∂μZ = (K : ℝ) * p := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    simp_rw [hmean_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnn : 0 ≤ᵐ[μZ] F := Eventually.of_forall fun z ↦ by
    dsimp only [F]; exact Finset.sum_nonneg fun i _ ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hmk := mul_meas_ge_le_integral_of_nonneg hnn hint_F (T : ℝ)
  rw [hmean_F] at hmk
  have hset : {z : Fin K → Bool | T ≤ truncCount (zExt z) K} = {z | (T : ℝ) ≤ F z} := by
    ext z; simp only [Set.mem_ofPred_eq, ← hF_eq]; exact Nat.cast_le.symm
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hreal_le : μZ.real {z | T ≤ truncCount (zExt z) K} ≤ 1 / 4 := by
    rw [hset]
    have hdiv : μZ.real {z | (T : ℝ) ≤ F z} ≤ ((K : ℝ) * p) / (T : ℝ) :=
      (le_div_iff₀' hT_pos).mpr hmk
    exact hdiv.trans ((div_le_iff₀ hT_pos).mpr (by linarith))
  rw [← ofReal_measureReal (μ := μZ) (s := {z | T ≤ truncCount (zExt z) K})]
  calc ENNReal.ofReal (μZ.real {z | T ≤ truncCount (zExt z) K})
      ≤ ENNReal.ofReal (1 / 4 : ℝ) := ENNReal.ofReal_le_ofReal hreal_le
    _ = (1 / 4 : ℝ≥0∞) := by simp

private lemma badCoord_haar_le {d T K K_max : ℕ} (hTd : T ≤ d) (hT : 0 < T) (hKK : K ≤ K_max)
    (hd_eq : d ≥ T + 8 * 16000000 * (K_max + 1) * T ^ 2 + 2) (lam H0 p : ℝ)
    (alg : Optimization.RandFirstOrderAlg (EuclideanSpace ℝ (Fin d)))
    (r : alg.Seed) (zExt : ℕ → Bool) (htr : truncCount zExt K < T) :
    let μd := Matrix.SpecialOrthogonalGroup.haarProbMeasure d
    μd {U | ∃ (t : Fin (K + 1)) (j : Fin T), truncCount zExt t.val ≤ j.val ∧
        (1 / 2 : ℝ) < |yHatCoord U T hTd lam (algQueryAt hTd lam H0 p alg U r zExt t) j.val|} ≤
      (1 / 8 : ℝ≥0∞) := by
  intro μd
  let R := chainBallRadius T
  have hRpos : 0 < R := chainBallRadius_pos hT
  let badPair : Fin (K + 1) → Fin T → Set (Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
    fun t j ↦
      if truncCount zExt t.val ≤ j.val then
        {U | (1 / 2 : ℝ) <
          |yHatCoord U T hTd lam (algQueryAt hTd lam H0 p alg U r zExt t) j.val|}
      else ∅
  have hsub : {U : Matrix.specialOrthogonalGroup (Fin d) ℝ |
      ∃ (t : Fin (K + 1)) (j : Fin T), truncCount zExt t.val ≤ j.val ∧
        (1 / 2 : ℝ) < |yHatCoord U T hTd lam (algQueryAt hTd lam H0 p alg U r zExt t) j.val|} ⊆
      ⋃ t : Fin (K + 1), ⋃ j : Fin T, badPair t j := by
    intro U ⟨t, j, hle, hgt⟩
    refine Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
    dsimp only [badPair]
    rw [ite_eq_left hle]
    exact hgt
  have hpair_le : ∀ (t : Fin (K + 1)) (j : Fin T),
      μd (badPair t j) ≤ ENNReal.ofReal (1 / (8 * ((K_max : ℝ) + 1) * (T : ℝ))) := fun t j ↦ by
    by_cases hle : truncCount zExt t.val ≤ j.val
    · dsimp only [badPair]
      rw [ite_eq_left hle]
      let m := truncCount zExt t.val
      have hmT : m < T := lt_of_le_of_lt (truncCount_mono zExt (Nat.lt_succ_iff.mp t.isLt)) htr
      have hm2 : 2 ≤ d - m := by omega
      let j' : Fin d := revChainIdx hTd j.isLt
      have hj' : j'.val < d - m := by
        rw [revChainIdx_val]; dsimp only [m]; omega
      let v : Matrix.specialOrthogonalGroup (Fin d) ℝ → EuclideanSpace ℝ (Fin d) :=
        fun U ↦ ballMap R (lam⁻¹ • algQueryAt hTd lam H0 p alg U r zExt t)
      have hv_meas : Measurable v := by
        have hq : Measurable (fun U ↦ algQueryAt hTd lam H0 p alg U r zExt t) :=
          (measurable_algQueryAt_prod hTd lam H0 p alg zExt t).comp
            (measurable_id.prodMk measurable_const)
        exact (continuous_ballMap R).measurable.comp
          ((continuous_const_smul lam⁻¹ :
            Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ lam⁻¹ • y).measurable.comp hq)
      have hv_bd : ∀ U, ‖v U‖ ≤ R := fun U ↦ norm_ballMap_le hRpos _
      have hv_inv : ∀ U (h : Matrix.specialOrthogonalGroup (Fin (d - m)) ℝ),
          v (U * Matrix.SpecialOrthogonalGroup.stabilizerEmb (Nat.sub_le d m) h) = v U :=
        fun U h ↦ by
          dsimp only [v]
          rw [algQueryAt_mul_stabilizerEmb]
      have hmom := integral_inner_stabilizer_inv_sq_le hm2 hRpos.le v hv_meas hv_bd hv_inv hj'
      have hy_eq : ∀ U, yHatCoord U T hTd lam (algQueryAt hTd lam H0 p alg U r zExt t) j.val =
          ⟪v U, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
            (EuclideanSpace.single j' (1 : ℝ))⟫_ℝ := fun U ↦ by
        rw [yHatCoord_def, dite_eq_left j.isLt, revBasisVec_def]
      let g : Matrix.specialOrthogonalGroup (Fin d) ℝ → ℝ := fun U ↦
        ⟪v U, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
          (EuclideanSpace.single j' (1 : ℝ))⟫_ℝ ^ 2
      have hg_meas : Measurable g :=
        (continuous_inner.measurable.comp
          (hv_meas.prodMk (continuous_toLinearIsometryEquiv_single j').measurable)).pow_const 2
      have hg_int : Integrable g μd :=
        (integrable_const (R ^ 2)).mono' hg_meas.aestronglyMeasurable
          (Eventually.of_forall fun U ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hcs := (abs_real_inner_le_norm (v U)
              (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
                (EuclideanSpace.single j' (1 : ℝ)))).trans_eq (by
              rw [LinearIsometryEquiv.norm_map, norm_euclideanSpace_single_one, mul_one])
            exact sq_le_sq.mpr (by rw [abs_of_nonneg hRpos.le]; exact hcs.trans (hv_bd U)))
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun U ↦ sq_nonneg _) hg_int (1 / 4 : ℝ)
      have hset_sub : {U | (1 / 2 : ℝ) <
          |yHatCoord U T hTd lam (algQueryAt hTd lam H0 p alg U r zExt t) j.val|} ⊆
          {U | (1 / 4 : ℝ) ≤ g U} := fun U hU ↦ by
        rw [Set.mem_ofPred_eq, hy_eq] at hU
        rw [Set.mem_ofPred_eq]
        have hsq : (1 / 2 : ℝ) ^ 2 < g U := by
          dsimp only [g]
          nlinarith [abs_nonneg ⟪v U, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
            (EuclideanSpace.single j' (1 : ℝ))⟫_ℝ, sq_abs ⟪v U,
              Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv U
                (EuclideanSpace.single j' (1 : ℝ))⟫_ℝ]
        linarith
      have hreal_bd : μd.real {U | (1 / 2 : ℝ) <
          |yHatCoord U T hTd lam (algQueryAt hTd lam H0 p alg U r zExt t) j.val|} ≤
          1 / (8 * ((K_max : ℝ) + 1) * (T : ℝ)) := by
        have hm1 : μd.real {U | (1 / 4 : ℝ) ≤ g U} ≤ 4 * (R ^ 2 / ((d - m : ℕ) : ℝ)) := by
          linarith
        have hR2 : R ^ 2 = 4000000 * (T : ℝ) := by
          dsimp only [R]
          rw [chainBallRadius_def, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
          norm_num
        have hdm_ge : (8 : ℝ) * 16000000 * ((K_max : ℝ) + 1) * (T : ℝ) ^ 2 ≤ ((d - m : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 8 * 16000000 * (K_max + 1) * T ^ 2 ≤ d - m)
        have hdm_pos : (0 : ℝ) < ((d - m : ℕ) : ℝ) := by
          have : (0 : ℝ) < 8 * 16000000 * ((K_max : ℝ) + 1) * (T : ℝ) ^ 2 := by positivity
          linarith
        have hm_mono : μd.real {U | (1 / 2 : ℝ) <
            |yHatCoord U T hTd lam (algQueryAt hTd lam H0 p alg U r zExt t) j.val|} ≤
            μd.real {U | (1 / 4 : ℝ) ≤ g U} :=
          measureReal_mono hset_sub
        calc μd.real {U | (1 / 2 : ℝ) <
              |yHatCoord U T hTd lam (algQueryAt hTd lam H0 p alg U r zExt t) j.val|}
            ≤ 4 * (R ^ 2 / ((d - m : ℕ) : ℝ)) := hm_mono.trans hm1
          _ = (16000000 * (T : ℝ)) / ((d - m : ℕ) : ℝ) := by rw [hR2]; ring
          _ ≤ (16000000 * (T : ℝ)) / (8 * 16000000 * ((K_max : ℝ) + 1) * (T : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hdm_ge
          _ = 1 / (8 * ((K_max : ℝ) + 1) * (T : ℝ)) := by
              have hTne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
              field_simp [hTne]
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hreal_bd
    · dsimp only [badPair]
      rw [ite_eq_right hle, measure_empty]
      exact zero_le
  calc μd {U | ∃ (t : Fin (K + 1)) (j : Fin T), truncCount zExt t.val ≤ j.val ∧
        (1 / 2 : ℝ) < |yHatCoord U T hTd lam (algQueryAt hTd lam H0 p alg U r zExt t) j.val|}
      ≤ μd (⋃ t : Fin (K + 1), ⋃ j : Fin T, badPair t j) := measure_mono hsub
    _ ≤ ∑ t : Fin (K + 1), μd (⋃ j : Fin T, badPair t j) := by
        simpa using measure_biUnion_finset_le (μ := μd) Finset.univ
          fun t : Fin (K + 1) ↦ ⋃ j : Fin T, badPair t j
    _ ≤ ∑ t : Fin (K + 1), ∑ j : Fin T, μd (badPair t j) :=
        Finset.sum_le_sum fun t _ ↦ by
          simpa using measure_biUnion_finset_le (μ := μd) Finset.univ (badPair t)
    _ ≤ ∑ _t : Fin (K + 1), ∑ _j : Fin T, ENNReal.ofReal (1 / (8 * ((K_max : ℝ) + 1) * (T : ℝ))) :=
        Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_le t j
    _ = ENNReal.ofReal (((K + 1 : ℕ) : ℝ) * (T : ℝ) * (1 / (8 * ((K_max : ℝ) + 1) * (T : ℝ)))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast (K + 1), ← ENNReal.ofReal_natCast T,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        push_cast; ring_nf
    _ ≤ ENNReal.ofReal (1 / 8 : ℝ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hK1 : ((K + 1 : ℕ) : ℝ) ≤ (K_max : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_succ hKK
        have hTne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
        calc ((K + 1 : ℕ) : ℝ) * (T : ℝ) * (1 / (8 * ((K_max : ℝ) + 1) * (T : ℝ)))
            ≤ ((K_max : ℝ) + 1) * (T : ℝ) * (1 / (8 * ((K_max : ℝ) + 1) * (T : ℝ))) := by
              gcongr
          _ = 1 / 8 := by field_simp [hTne]
    _ = (1 / 8 : ℝ≥0∞) := by simp

/-- Explicit universal constant `C_lb = 1 / 120000000000000000` in
`Corollary \ref{cor:lower-bound}`. -/
def lowerBoundConst : ℝ := 1 / 120000000000000000

/-- Definitional unfolding of `lowerBoundConst`. -/
theorem lowerBoundConst_def : lowerBoundConst = 1 / 120000000000000000 := by
  unfold lowerBoundConst; rfl

/-- Positivity of `lowerBoundConst`. -/
theorem lowerBoundConst_pos : 0 < lowerBoundConst := by
  rw [lowerBoundConst_def]; norm_num

/-- **Corollary 5.1 (`\label{cor:lower-bound}`, `lower.tex:15-18`) with explicit universal
constant `lowerBoundConst = 1 / 120000000000000000`:**
Universe-polymorphic in the algorithm's seed universe `v`, proving that `lowerBoundConst` is
independent of `v`. -/
theorem lower_bound_cor_const.{v}
    {FStar c ε G : ℝ}
    (hFStar : 0 < FStar) (hc : 0 < c) (hε : 0 < ε)
    (hG : Real.sqrt FStar * (c * ε) ^ ((1 : ℝ) / 4) ≤ G)
    (hregime : (25000000 : ℝ) * ε ^ 2 ≤ FStar * Real.sqrt (c * ε)) :
    ∃ d : ℕ, 0 < d ∧
      ∀ (K : ℕ),
        (K : ℝ) ≤ lowerBoundConst * FStar * G ^ 2 * c ^ ((1 : ℝ) / 2) * ε ^ (-(7 : ℝ) / 2) →
        ∀ (alg : Optimization.RandFirstOrderAlg.{0, v} (EuclideanSpace ℝ (Fin d))),
          ∃ (F : EuclideanSpace ℝ (Fin d) → ℝ)
            (gradEst : EuclideanSpace ℝ (Fin d) → Bool → EuclideanSpace ℝ (Fin d))
            (μZ : Measure Bool),
            Differentiable ℝ F ∧
              TauCeti.HasLipschitzGrad (Real.sqrt (c * ε)) F (gradient F) ∧
              IsLipschitzObjective G F ∧
              HasBoundedSuboptimality F 0 FStar ∧
              HasStochasticGradOracle F gradEst μZ G ∧
              (∀ x : EuclideanSpace ℝ (Fin d), ∫ b : Bool, ‖gradEst x b‖ ^ 2 ∂μZ ≤ 2 * G ^ 2) ∧
              let μAll := alg.seedMeasure.prod (Measure.pi fun _ : Fin K ↦ μZ)
              let zExt := fun (z : Fin K → Bool) (k : ℕ) ↦ if hk : k < K then z ⟨k, hk⟩ else false
              μAll {q | IsCStationary F c (2 * ε)
                (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K)} < 1 / 2 ∧
              ε < ∫ q, stationarityNorm F c
                (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K) ∂μAll := by
  let H : ℝ := Real.sqrt (c * ε)
  let H0 : ℝ := H / 1000
  let lam : ℝ := 150000 * ε / H
  let T : ℕ := Nat.floor (FStar / (H0 * lam ^ 2))
  let B : ℝ := 5 * H0 * lam
  let C_lb : ℝ := lowerBoundConst
  let K_max : ℕ := Nat.floor (C_lb * FStar * G ^ 2 * c ^ ((1 : ℝ) / 2) * ε ^ (-(7 : ℝ) / 2))
  let d : ℕ := T + 8 * 16000000 * (K_max + 1) * T ^ 2 + 2
  have hH_pos : 0 < H := Real.sqrt_pos.mpr (mul_pos hc hε)
  have hH0_pos : 0 < H0 := div_pos hH_pos (by norm_num)
  have hlam_pos : 0 < lam := div_pos (mul_pos (by norm_num) hε) hH_pos
  have hH0lam_eq : H0 * lam = 150 * ε := by
    dsimp only [H0, lam]; field_simp [hH_pos.ne']; ring
  have hH0lam2_eq : H0 * lam ^ 2 = 22500000 * ε ^ 2 / H := by
    dsimp only [H0, lam]; field_simp [hH_pos.ne']; ring
  have hT_arg_ge : 1 ≤ FStar / (H0 * lam ^ 2) := by
    rw [hH0lam2_eq, one_le_div (by positivity)]
    exact (div_le_iff₀ hH_pos).mpr (by dsimp only [H]; linarith [sq_nonneg ε])
  have hT_ge1 : 1 ≤ T := Nat.le_floor (by simpa using hT_arg_ge)
  have hT_pos : 0 < T := hT_ge1
  have hT_le_arg : (T : ℝ) ≤ FStar / (H0 * lam ^ 2) := Nat.floor_le (by positivity)
  have hT_ge_half : FStar / (2 * (H0 * lam ^ 2)) ≤ (T : ℝ) := by
    have hlt : FStar / (H0 * lam ^ 2) < (T : ℝ) + 1 := Nat.lt_floor_add_one _
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge1
    have h2 : FStar / (H0 * lam ^ 2) < 2 * (T : ℝ) := by linarith
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < H0 * lam ^ 2)).mp h2
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hFH_le_G2 : FStar * H ≤ G ^ 2 := by
    have h4 : (c * ε) ^ ((1 : ℝ) / 4) = Real.sqrt H := by
      dsimp only [H]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hc hε).le]; norm_num
    rw [h4] at hG
    have hsq : (Real.sqrt FStar * Real.sqrt H) ^ 2 ≤ G ^ 2 :=
      pow_le_pow_left₀ (by positivity) hG 2
    rw [mul_pow, Real.sq_sqrt hFStar.le, Real.sq_sqrt hH_pos.le] at hsq
    exact hsq
  have hG_pos : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hTd : T ≤ d := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hd_pos : 0 < d := Nat.succ_pos _
  have hsub_bd : H0 * lam ^ 2 * (T : ℝ) ≤ FStar := by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < H0 * lam ^ 2)).mp hT_le_arg
    linarith
  have hlip_bd : 30 * H0 * lam * Real.sqrt T ≤ G := by
    have hsq : (30 * H0 * lam * Real.sqrt T) ^ 2 ≤ G ^ 2 := by
      calc (30 * H0 * lam * Real.sqrt T) ^ 2
          = 900 * H0 * (H0 * lam ^ 2 * (T : ℝ)) := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]; ring
        _ ≤ 900 * H0 * FStar := mul_le_mul_of_nonneg_left hsub_bd (by positivity)
        _ = (9 / 10 : ℝ) * (FStar * H) := by dsimp only [H0]; ring
        _ ≤ 1 * G ^ 2 := mul_le_mul (by norm_num) hFH_le_G2 (by positivity) zero_le_one
        _ = G ^ 2 := one_mul _
    exact (sq_le_sq₀ (by positivity) hG_pos.le).mp hsq
  let p : ℝ := (B / G) ^ 2
  have hB_eq : B = 750 * ε := by dsimp only [B]; linarith [hH0lam_eq]
  have hB_le_G : B ≤ G := by
    have hsqT : 1 ≤ Real.sqrt T := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hT_ge1)
    have h30 : 5 * H0 * lam ≤ 30 * H0 * lam := by linarith [mul_pos hH0_pos hlam_pos]
    exact (by nlinarith : B ≤ 30 * H0 * lam * Real.sqrt T).trans hlip_bd
  have hp0 : 0 < p :=
    sq_pos_of_pos (div_pos (mul_pos (mul_pos (by norm_num) hH0_pos) hlam_pos) hG_pos)
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_pow, div_le_one (sq_pos_of_pos hG_pos)]
    exact (sq_le_sq₀ (by dsimp only [B]; positivity) hG_pos.le).mpr hB_le_G
  have hvar_bd : (5 * H0 * lam) ^ 2 / p ≤ G ^ 2 := by
    dsimp only [p, B]; field_simp [hG_pos.ne', hlam_pos.ne', hH0_pos.ne']; rfl
  have hH_sq : H ^ 2 / ε = c := by
    dsimp only [H]; rw [Real.sq_sqrt (mul_pos hc hε).le]; field_simp [hε.ne']
  have hHL : 96 * H0 ≤ H := by dsimp only [H0]; linarith
  have hgap : 150 * ε ≤ H0 * lam := by linarith [hH0lam_eq]
  refine ⟨d, hd_pos, fun K hK alg ↦ ?_⟩
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0.le hp1
  have : ∀ _ : Fin K, IsProbabilityMeasure (bernoulliBoolMeasure p) := fun _ ↦ inferInstance
  let μZ := bernoulliBoolMeasure p
  let μZFin : Measure (Fin K → Bool) := Measure.pi fun _ : Fin K ↦ μZ
  let μAll : Measure (alg.Seed × (Fin K → Bool)) := alg.seedMeasure.prod μZFin
  let zExt : (Fin K → Bool) → ℕ → Bool := fun z k ↦ if hk : k < K then z ⟨k, hk⟩ else false
  let μd := Matrix.SpecialOrthogonalGroup.haarProbMeasure d
  have hKK : K ≤ K_max := Nat.le_floor hK
  have hKpT : (K : ℝ) * p ≤ (T : ℝ) / 4 := by
    have hKc : (K : ℝ) ≤ C_lb * FStar * G ^ 2 * c ^ ((1 : ℝ) / 2) * ε ^ (-(7 : ℝ) / 2) := hK
    have hp_eq : p = 562500 * ε ^ 2 / G ^ 2 := by
      dsimp only [p]; rw [hB_eq]; ring
    have hT_pow :
        (1 / 45000000 : ℝ) * FStar * c ^ ((1 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2) ≤ (T : ℝ) := by
      have hr : FStar / (2 * (H0 * lam ^ 2)) =
          (1 / 45000000 : ℝ) * FStar * c ^ ((1 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2) := by
        rw [hH0lam2_eq]
        have hH_pow : H = c ^ ((1 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2) := by
          dsimp only [H]; rw [Real.sqrt_eq_rpow, Real.mul_rpow hc.le hε.le]
        rw [hH_pow]
        have hε_id : ε ^ ((1 : ℝ) / 2) / ε ^ 2 = ε ^ (-(3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast ε 2, ← Real.rpow_sub hε]; norm_num
        calc FStar / (2 * (22500000 * ε ^ 2 / (c ^ ((1 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2))))
            = (1 / 45000000 : ℝ) * FStar * c ^ ((1 : ℝ) / 2) *
                (ε ^ ((1 : ℝ) / 2) / ε ^ 2) := by
              field_simp; ring
          _ = _ := by rw [hε_id]
      linarith
    have hε_combine : ε ^ (-(7 : ℝ) / 2) * ε ^ 2 = ε ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε]; norm_num
    calc (K : ℝ) * p
        ≤ (C_lb * FStar * G ^ 2 * c ^ ((1 : ℝ) / 2) * ε ^ (-(7 : ℝ) / 2)) *
            (562500 * ε ^ 2 / G ^ 2) := by
          rw [← hp_eq]; exact mul_le_mul_of_nonneg_right hKc hp0.le
      _ = (562500 * C_lb) * FStar * c ^ ((1 : ℝ) / 2) * (ε ^ (-(7 : ℝ) / 2) * ε ^ 2) := by
          field_simp [hG_pos.ne']
      _ = (562500 * C_lb) * FStar * c ^ ((1 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2) := by
          rw [hε_combine]
      _ ≤ (1 / 180000000 : ℝ) * FStar * c ^ ((1 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2) := by
          have hCnum : 562500 * C_lb ≤ 1 / 180000000 := by
            dsimp only [C_lb]; rw [lowerBoundConst_def]; norm_num
          gcongr
      _ = (1 / 4 : ℝ) * ((1 / 45000000 : ℝ) * FStar * c ^ ((1 : ℝ) / 2) * ε ^ (-(3 : ℝ) / 2)) := by
          ring
      _ ≤ (T : ℝ) / 4 := by linarith
  have hbadZ_le : μZFin {z | T ≤ truncCount (zExt z) K} ≤ (1 / 4 : ℝ≥0∞) :=
    prob_truncCount_ge_le hT_pos hp0.le hp1 hKpT
  let badZ : Set (alg.Seed × (Fin K → Bool)) := {q | T ≤ truncCount (zExt q.2) K}
  have hmeas_badZ : MeasurableSet badZ :=
    measurable_snd (MeasurableSet.of_discrete :
      MeasurableSet {z : Fin K → Bool | T ≤ truncCount (zExt z) K})
  have hbadZ_all : μAll badZ ≤ (1 / 4 : ℝ≥0∞) := by
    have hmp := measurePreserving_snd (μ := alg.seedMeasure) (ν := μZFin)
    have hpre : badZ = Prod.snd ⁻¹' {z : Fin K → Bool | T ≤ truncCount (zExt z) K} := rfl
    rw [hpre, hmp.measure_preimage
      (MeasurableSet.of_discrete :
        MeasurableSet {z : Fin K → Bool | T ≤ truncCount (zExt z) K}).nullMeasurableSet]
    exact hbadZ_le
  let badCoord : Set (Matrix.specialOrthogonalGroup (Fin d) ℝ × (alg.Seed × (Fin K → Bool))) :=
    {q | truncCount (zExt q.2.2) K < T ∧
      ∃ (t : Fin (K + 1)) (j : Fin T), truncCount (zExt q.2.2) t.val ≤ j.val ∧
        (1 / 2 : ℝ) < |yHatCoord q.1 T hTd lam
          (algQueryAt hTd lam H0 p alg q.1 q.2.1 (zExt q.2.2) t) j.val|}
  have hmeas_badCoord : MeasurableSet badCoord := by
    let slice : (Fin K → Bool) → Fin (K + 1) → Fin T →
        Set (Matrix.specialOrthogonalGroup (Fin d) ℝ × (alg.Seed × (Fin K → Bool))) :=
      fun z t j ↦
        if truncCount (zExt z) K < T ∧ truncCount (zExt z) t.val ≤ j.val then
          {q | q.2.2 = z} ∩
            {q | (1 / 2 : ℝ) < |yHatCoord q.1 T hTd lam
              (algQueryAt hTd lam H0 p alg q.1 q.2.1 (zExt z) t) j.val|}
        else ∅
    have heq_u : badCoord = ⋃ z : Fin K → Bool, ⋃ t : Fin (K + 1), ⋃ j : Fin T, slice z t j := by
      ext q
      simp only [Set.mem_iUnion, badCoord, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨htr, t, j, hle, hgt⟩
        refine ⟨q.2.2, t, j, ?_⟩
        dsimp only [slice]
        rw [ite_eq_left ⟨htr, hle⟩]
        exact ⟨rfl, hgt⟩
      · rintro ⟨z, t, j, hmem⟩
        dsimp only [slice] at hmem
        by_cases hc : truncCount (zExt z) K < T ∧ truncCount (zExt z) t.val ≤ j.val
        · rw [ite_eq_left hc] at hmem
          rcases hmem with ⟨hz, hgt⟩
          dsimp only [Set.mem_ofPred_eq] at hz hgt
          subst hz
          exact ⟨hc.1, t, j, hc.2, hgt⟩
        · rw [ite_eq_right hc] at hmem
          exact absurd hmem (Set.notMem_empty _)
    rw [heq_u]
    refine MeasurableSet.iUnion fun z ↦ MeasurableSet.iUnion fun t ↦
      MeasurableSet.iUnion fun j ↦ ?_
    by_cases hc : truncCount (zExt z) K < T ∧ truncCount (zExt z) t.val ≤ j.val
    · dsimp only [slice]
      rw [ite_eq_left hc]
      refine MeasurableSet.inter (measurable_snd (measurable_snd (measurableSet_singleton z))) ?_
      have hq : Measurable
          (fun q : Matrix.specialOrthogonalGroup (Fin d) ℝ × (alg.Seed × (Fin K → Bool)) ↦
            (q.1, algQueryAt hTd lam H0 p alg q.1 q.2.1 (zExt z) t)) :=
        measurable_fst.prodMk
          ((measurable_algQueryAt_prod hTd lam H0 p alg (zExt z) t).comp
            (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      exact measurableSet_lt measurable_const
        ((continuous_yHatCoord_prod hTd lam j.val).abs.measurable.comp hq)
    · dsimp only [slice]; rw [ite_eq_right hc]; exact MeasurableSet.empty
  have hbadCoord_le : (μd.prod μAll) badCoord ≤ (1 / 8 : ℝ≥0∞) := by
    rw [Measure.prod_apply_symm hmeas_badCoord]
    calc ∫⁻ q : alg.Seed × (Fin K → Bool), μd ((fun U ↦ (U, q)) ⁻¹' badCoord) ∂μAll
        ≤ ∫⁻ _q : alg.Seed × (Fin K → Bool), (1 / 8 : ℝ≥0∞) ∂μAll := by
          refine lintegral_mono fun ⟨r, z⟩ ↦ ?_
          by_cases htr : truncCount (zExt z) K < T
          · have hsub : (fun U ↦ (U, (r, z))) ⁻¹' badCoord ⊆
                {U | ∃ (t : Fin (K + 1)) (j : Fin T), truncCount (zExt z) t.val ≤ j.val ∧
                  (1 / 2 : ℝ) < |yHatCoord U T hTd lam
                    (algQueryAt hTd lam H0 p alg U r (zExt z) t) j.val|} := fun U hU ↦ hU.2
            exact (measure_mono hsub).trans
              (badCoord_haar_le hTd hT_pos hKK (by dsimp only [d]; omega) lam H0 p
                alg r (zExt z) htr)
          · have heq_empty : (fun U ↦ (U, (r, z))) ⁻¹' badCoord = ∅ := by
              ext U
              simp only [Set.mem_preimage, badCoord, Set.mem_ofPred_eq,
                Set.mem_empty_iff_false, iff_false, not_and]
              intro h; exact absurd h htr
            rw [heq_empty, measure_empty]
            exact zero_le
      _ = (1 / 8 : ℝ≥0∞) := by simp [measure_univ]
  let goodSet : Set (Matrix.specialOrthogonalGroup (Fin d) ℝ × (alg.Seed × (Fin K → Bool))) :=
    {q | q.2 ∉ badZ} ∩ badCoordᶜ
  have hmeas_good : MeasurableSet goodSet :=
    (measurable_snd hmeas_badZ.compl).inter hmeas_badCoord.compl
  have hgood_comp : goodSetᶜ ⊆ {q | q.2 ∈ badZ} ∪ badCoord := by
    intro q hq
    simp only [goodSet, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      not_and, not_not] at hq
    by_cases hz : q.2 ∈ badZ
    · exact Or.inl hz
    · exact Or.inr (by by_contra hn; exact hn (hq hz))
  have hcomp_le : (μd.prod μAll) goodSetᶜ ≤ ENNReal.ofReal (3 / 8 : ℝ) := by
    have hz_le : (μd.prod μAll) {q | q.2 ∈ badZ} ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
      have hmp := measurePreserving_snd (μ := μd) (ν := μAll)
      rw [show ({q : Matrix.specialOrthogonalGroup (Fin d) ℝ × (alg.Seed × (Fin K → Bool)) |
            q.2 ∈ badZ}) = Prod.snd ⁻¹' badZ from rfl,
        hmp.measure_preimage hmeas_badZ.nullMeasurableSet]
      simpa using hbadZ_all
    have hbc_le : (μd.prod μAll) badCoord ≤ ENNReal.ofReal (1 / 8 : ℝ) := by
      simpa using hbadCoord_le
    calc (μd.prod μAll) goodSetᶜ
        ≤ (μd.prod μAll) ({q | q.2 ∈ badZ} ∪ badCoord) := measure_mono hgood_comp
      _ ≤ (μd.prod μAll) {q | q.2 ∈ badZ} + (μd.prod μAll) badCoord := measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 4 : ℝ) + ENNReal.ofReal (1 / 8 : ℝ) := add_le_add hz_le hbc_le
      _ = ENNReal.ofReal (3 / 8 : ℝ) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have hgood_ge : ENNReal.ofReal (5 / 8 : ℝ) ≤ (μd.prod μAll) goodSet := by
    have hsum : (μd.prod μAll) goodSet + (μd.prod μAll) goodSetᶜ = 1 :=
      measure_add_measure_compl hmeas_good |>.trans measure_univ
    have hne : (μd.prod μAll) goodSetᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcomp_le
    calc ENNReal.ofReal (5 / 8 : ℝ)
        = ENNReal.ofReal 1 - ENNReal.ofReal (3 / 8 : ℝ) := by
          rw [← ENNReal.ofReal_sub 1 (by norm_num)]
          norm_num
      _ = 1 - ENNReal.ofReal (3 / 8 : ℝ) := by simp
      _ ≤ 1 - (μd.prod μAll) goodSetᶜ := tsub_le_tsub_left hcomp_le 1
      _ = (μd.prod μAll) goodSet := by
          rw [← hsum, ENNReal.add_sub_cancel_right hne]
  rw [Measure.prod_apply hmeas_good] at hgood_ge
  have hexU : ∃ U : Matrix.specialOrthogonalGroup (Fin d) ℝ,
      (1 / 2 : ℝ≥0∞) < μAll (Prod.mk U ⁻¹' goodSet) := by
    by_contra hno
    push Not at hno
    have hle : ∫⁻ U, μAll (Prod.mk U ⁻¹' goodSet) ∂μd ≤ (1 / 2 : ℝ≥0∞) := by
      calc ∫⁻ U, μAll (Prod.mk U ⁻¹' goodSet) ∂μd
          ≤ ∫⁻ _U, (1 / 2 : ℝ≥0∞) ∂μd := lintegral_mono hno
        _ = (1 / 2 : ℝ≥0∞) := by simp [measure_univ]
    have h58 : ENNReal.ofReal (5 / 8 : ℝ) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
      calc ENNReal.ofReal (5 / 8 : ℝ) ≤ ∫⁻ U, μAll (Prod.mk U ⁻¹' goodSet) ∂μd := hgood_ge
        _ ≤ (1 / 2 : ℝ≥0∞) := hle
        _ = ENNReal.ofReal (1 / 2 : ℝ) := by simp
    have hfalse : (5 / 8 : ℝ) ≤ 1 / 2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h58
    norm_num at hfalse
  rcases hexU with ⟨U, hU_good⟩
  let F := smoothHardObjective U T lam H0
  let gradEst := penalizedGradEst U T hTd lam H0 p
  have hF_diff : Differentiable ℝ F := differentiable_smoothHardObjective U T hlam_pos.ne' H0
  have hlip_F : IsLipschitzObjective G F := by
    have h0 := isLipschitzObjective_smoothHardObjective U T hlam_pos hH0_pos.le
    rw [isLipschitzObjective_def] at h0 ⊢
    exact ⟨hG_pos.le, fun x y ↦
      (h0.2 x y).trans (mul_le_mul_of_nonneg_right hlip_bd (norm_nonneg _))⟩
  have hσ_le : 5 * H0 * lam / Real.sqrt p ≤ G := by
    have hsq : (5 * H0 * lam / Real.sqrt p) ^ 2 ≤ G ^ 2 := by
      rw [div_pow, Real.sq_sqrt hp0.le]
      exact hvar_bd
    exact (sq_le_sq₀ (by positivity) hG_pos.le).mp hsq
  have hor : HasStochasticGradOracle F gradEst μZ G :=
    (hasStochasticGradOracle_penalizedGradEst hTd U hlam_pos hH0_pos.le hp0 hp1).mono hσ_le
  have hgood_gt : ∀ q ∈ Prod.mk U ⁻¹' goodSet,
      2 * ε < stationarityNorm F c
        (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K) := fun q hq ↦ by
    have htr : truncCount (zExt q.2) K < T := lt_of_not_ge hq.1
    have hcoord : ∀ (t : Fin (K + 1)) (j : Fin T), truncCount (zExt q.2) t.val ≤ j.val →
        |yHatCoord U T hTd lam (algQueryAt hTd lam H0 p alg U q.1 (zExt q.2) t) j.val| ≤ 1 / 2 :=
      fun t j hle ↦ by
        by_contra hgt; push Not at hgt
        exact hq.2 ⟨htr, t, j, hle, hgt⟩
    exact stationarityNorm_gt_two_mul_eps_of_good hTd hlam_pos hH0_pos.le hc hε hH_sq hHL hgap
      alg U q.1 (zExt q.2) htr hcoord
  have hmeas_slice : MeasurableSet (Prod.mk U ⁻¹' goodSet) :=
    hmeas_good.preimage measurable_prodMk_left
  refine ⟨F, gradEst, μZ, hF_diff, ?_, hlip_F, ?_, hor, fun x ↦ ?_, ?_, ?_⟩
  · have h0 := hasLipschitzGrad_smoothHardObjective U T hlam_pos hH0_pos.le
    exact ⟨hH_pos.le, h0.hasFDerivAt, fun x y ↦
      (h0.lipschitz x y).trans (mul_le_mul_of_nonneg_right hHL (norm_nonneg _))⟩
  · exact (hasBoundedSuboptimality_def _ _ _).mpr fun x ↦
      ((hasBoundedSuboptimality_def _ _ _).mp
        (hasBoundedSuboptimality_smoothHardObjective U T hlam_pos hH0_pos.le) x).trans hsub_bd
  · exact (hor.integral_norm_sq_le hF_diff hlip_F x).2.trans (by linarith)
  · have hsub_stat : {q | IsCStationary F c (2 * ε)
        (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K)} ⊆
        (Prod.mk U ⁻¹' goodSet)ᶜ := fun q hq hmem ↦ by
      rw [Set.mem_ofPred_eq, isCStationary_def] at hq
      linarith [hgood_gt q hmem, hq.2]
    have hcomp_lt : μAll (Prod.mk U ⁻¹' goodSet)ᶜ < 1 / 2 := by
      have hsum := measure_add_measure_compl hmeas_slice (μ := μAll)
      rw [measure_univ] at hsum
      by_contra hge; push Not at hge
      have hsum_gt :
          (1 : ℝ≥0∞) < μAll (Prod.mk U ⁻¹' goodSet) + μAll (Prod.mk U ⁻¹' goodSet)ᶜ :=
        calc (1 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) := by
              rw [one_div, ENNReal.inv_two_add_inv_two]
          _ < μAll (Prod.mk U ⁻¹' goodSet) + (1 / 2 : ℝ≥0∞) :=
              ENNReal.add_lt_add_right (by norm_num) hU_good
          _ ≤ μAll (Prod.mk U ⁻¹' goodSet) + μAll (Prod.mk U ⁻¹' goodSet)ᶜ :=
              add_le_add le_rfl hge
      rw [hsum] at hsum_gt; exact lt_irrefl 1 hsum_gt
    exact (measure_mono hsub_stat).trans_lt hcomp_lt
  · have hor' := hor; rw [hasStochasticGradOracle_def] at hor'
    have hzExt_meas : Measurable zExt := Measurable.of_eval fun k ↦ by
      dsimp only [zExt]
      split_ifs with hk
      · exact measurable_pi_apply (⟨k, hk⟩ : Fin K)
      · exact measurable_const
    have hm_out : Measurable (fun q : alg.Seed × (Fin K → Bool) ↦
        Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K) :=
      (Optimization.measurable_algQueryZero alg hor'.2.2.1 K).comp
        (measurable_fst.prodMk (hzExt_meas.comp measurable_snd))
    have haesm : AEStronglyMeasurable (fun q : alg.Seed × (Fin K → Bool) ↦
        stationarityNorm F c (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K)) μAll :=
      ((measurable_stationarityNorm hF_diff hlip_F hc.le).comp hm_out).aestronglyMeasurable
    have hint_stat : Integrable (fun q : alg.Seed × (Fin K → Bool) ↦
        stationarityNorm F c (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K)) μAll := by
      refine (integrable_const G).mono' haesm (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (stationarityNorm_nonneg F hc.le _)]
      exact (stationarityNorm_le_norm_gradient F hc.le _).trans (hlip_F.norm_gradient_le hF_diff _)
    have hint_ind : Integrable ((Prod.mk U ⁻¹' goodSet).indicator (fun _ ↦ 2 * ε)) μAll :=
      (integrable_const (2 * ε)).indicator hmeas_slice
    have hle_ind : ∀ q : alg.Seed × (Fin K → Bool),
        (Prod.mk U ⁻¹' goodSet).indicator (fun _ ↦ 2 * ε) q ≤
          stationarityNorm F c (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K) :=
            fun q ↦ by
      by_cases hq : q ∈ Prod.mk U ⁻¹' goodSet
      · rw [Set.indicator_of_mem hq]; exact (hgood_gt q hq).le
      · rw [Set.indicator_of_notMem hq]; exact stationarityNorm_nonneg F hc.le _
    have hmono := integral_mono hint_ind hint_stat hle_ind
    rw [integral_indicator hmeas_slice, setIntegral_const, smul_eq_mul] at hmono
    have hreal_gt : (1 / 2 : ℝ) < μAll.real (Prod.mk U ⁻¹' goodSet) := by
      rw [Measure.real, show (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0∞)).toReal by norm_num]
      exact (ENNReal.toReal_lt_toReal (by norm_num) (measure_ne_top _ _)).mpr hU_good
    nlinarith [hε]

/-- **Corollary 5.1 (`\label{cor:lower-bound}`, `lower.tex:15-18`, repaired quantifier order and
small-`ε` regime):**
There exists an absolute constant `C_lb > 0` (`lowerBoundConst = 1 / 120000000000000000`,
independent of seed universe `v`) such that for any `FStar, c, ε > 0`,
`G ≥ √FStar * (c * ε)^(1/4)`, and `25000000 * ε^2 ≤ FStar * √(c * ε)`, there exists dimension
`d > 0` such that for any query budget `K ≤ C_lb * FStar * G^2 * c^(1/2) * ε^(-7/2)` and any
`K`-query randomized first-order algorithm `alg : Optimization.RandFirstOrderAlg.{0, v} ...`,
there exists a `√(c * ε)`-smooth, `G`-Lipschitz objective `F` on `EuclideanSpace ℝ (Fin d)` with
`F(0) - F(x) ≤ FStar` and stochastic gradient oracle `gradEst` with variance `≤ G^2`
(`𝔼‖gradEst x z‖^2 ≤ 2 * G^2`), such that `alg` finds a `(c, 2 * ε)`-stationary point with
probability `< 1 / 2` and `ε < 𝔼[‖∇F(x_out)‖_c]`. -/
theorem lower_bound_cor.{v} :
    ∃ C_lb : ℝ, 0 < C_lb ∧
      ∀ {FStar c ε G : ℝ},
        0 < FStar → 0 < c → 0 < ε →
        Real.sqrt FStar * (c * ε) ^ ((1 : ℝ) / 4) ≤ G →
        (25000000 : ℝ) * ε ^ 2 ≤ FStar * Real.sqrt (c * ε) →
        ∃ d : ℕ, 0 < d ∧
          ∀ (K : ℕ),
            (K : ℝ) ≤ C_lb * FStar * G ^ 2 * c ^ ((1 : ℝ) / 2) * ε ^ (-(7 : ℝ) / 2) →
            ∀ (alg : Optimization.RandFirstOrderAlg.{0, v} (EuclideanSpace ℝ (Fin d))),
              ∃ (F : EuclideanSpace ℝ (Fin d) → ℝ)
                (gradEst : EuclideanSpace ℝ (Fin d) → Bool → EuclideanSpace ℝ (Fin d))
                (μZ : Measure Bool),
                Differentiable ℝ F ∧
                  TauCeti.HasLipschitzGrad (Real.sqrt (c * ε)) F (gradient F) ∧
                  IsLipschitzObjective G F ∧
                  HasBoundedSuboptimality F 0 FStar ∧
                  HasStochasticGradOracle F gradEst μZ G ∧
                  (∀ x : EuclideanSpace ℝ (Fin d), ∫ b : Bool, ‖gradEst x b‖ ^ 2 ∂μZ ≤ 2 * G ^ 2) ∧
                  let μAll := alg.seedMeasure.prod (Measure.pi fun _ : Fin K ↦ μZ)
                  let zExt : (Fin K → Bool) → ℕ → Bool :=
                    fun z k ↦ if hk : k < K then z ⟨k, hk⟩ else false
                  μAll {q | IsCStationary F c (2 * ε)
                    (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K)} < 1 / 2 ∧
                  ε < ∫ q, stationarityNorm F c
                    (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K) ∂μAll :=
  ⟨lowerBoundConst, lowerBoundConst_pos, fun hFStar hc hε hG hregime ↦
    lower_bound_cor_const.{v} hFStar hc hε hG hregime⟩

private lemma gradient_comp_sub_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {F₀ : E → ℝ} (hF₀ : Differentiable ℝ F₀) (x₀ x : E) :
    gradient (fun z : E ↦ F₀ (z - x₀)) x = gradient F₀ (x - x₀) := by
  have hfd₀ : HasFDerivAt F₀
      (InnerProductSpace.toDual ℝ E (gradient F₀ (x - x₀))) (x - x₀) :=
    (hF₀ (x - x₀)).hasGradientAt.hasFDerivAt
  have hsub : HasFDerivAt (fun z : E ↦ z - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hcomp : HasGradientAt (fun z : E ↦ F₀ (z - x₀)) (gradient F₀ (x - x₀)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]; simpa [Function.comp_def] using hfd₀.comp x hsub
  exact hcomp.gradient

private lemma stationarityNorm_comp_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F₀ : E → ℝ} (hF₀ : Differentiable ℝ F₀) {c : ℝ} (hc : 0 ≤ c) (x₀ y : E) :
    stationarityNorm (fun z : E ↦ F₀ (z - x₀)) c (y + x₀) ≤ stationarityNorm F₀ c y := by
  let F : E → ℝ := fun z ↦ F₀ (z - x₀)
  have hF : Differentiable ℝ F := hF₀.comp (differentiable_id.sub_const x₀)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rcases exists_measure_of_stationarityNorm_lt
      (lt_add_of_pos_right (stationarityNorm F₀ c y) hδ) with
    ⟨P, hP, hid, hg, hvar, hmean, hobj⟩
  let φ : E → E := fun z ↦ z + x₀
  have hφ : Measurable φ := (continuous_id.add continuous_const).measurable
  let Q : Measure E := P.map φ
  have hQ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hid_fun : Integrable (fun z : E ↦ z) P := hid
  have hidQ : Integrable id Q :=
    (integrable_map_measure aestronglyMeasurable_id hφ.aemeasurable).mpr
      (hid_fun.add (integrable_const x₀))
  have hgrad_meas : Measurable (gradient F) := gradient_measurable_of_differentiable hF
  have hgrad_shift : gradient F ∘ φ = gradient F₀ := by
    ext z; dsimp only [Function.comp_apply, φ, F]
    rw [gradient_comp_sub_const hF₀ x₀, add_sub_cancel_right]
  have hgQ : Integrable (gradient F) Q :=
    (integrable_map_measure hgrad_meas.aestronglyMeasurable hφ.aemeasurable).mpr (hgrad_shift ▸ hg)
  have hvar_meas : AEStronglyMeasurable (fun w : E ↦ ‖w - (y + x₀)‖ ^ 2) Q :=
    ((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable
  have hvar_shift : (fun w : E ↦ ‖w - (y + x₀)‖ ^ 2) ∘ φ = fun z : E ↦ ‖z - y‖ ^ 2 := by
    ext z; simp [φ, add_sub_add_right_eq_sub]
  have hvarQ : Integrable (fun w : E ↦ ‖w - (y + x₀)‖ ^ 2) Q :=
    (integrable_map_measure hvar_meas hφ.aemeasurable).mpr (hvar_shift ▸ hvar)
  have hmeanQ : (∫ w : E, w ∂Q) = y + x₀ := by
    change (∫ w : E, id w ∂P.map φ) = y + x₀
    rw [integral_map hφ.aemeasurable aestronglyMeasurable_id]
    change (∫ z : E, (z + x₀) ∂P) = y + x₀
    simp [integral_add hid_fun (integrable_const x₀), hmean]
  have hint_grad : (∫ w : E, gradient F w ∂Q) = ∫ z : E, gradient F₀ z ∂P := by
    rw [integral_map hφ.aemeasurable hgrad_meas.aestronglyMeasurable]
    exact hgrad_shift ▸ rfl
  have hint_var : (∫ w : E, ‖w - (y + x₀)‖ ^ 2 ∂Q) = ∫ z : E, ‖z - y‖ ^ 2 ∂P := by
    rw [integral_map hφ.aemeasurable hvar_meas]
    exact hvar_shift ▸ rfl
  have hle := stationarityNorm_le_of_measure hc hQ hidQ hgQ hvarQ hmeanQ
  rw [hint_grad, hint_var] at hle; linarith

private lemma stationarityNorm_comp_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F₀ : E → ℝ} (hF₀ : Differentiable ℝ F₀) {c : ℝ} (hc : 0 ≤ c) (x₀ y : E) :
    stationarityNorm (fun z : E ↦ F₀ (z - x₀)) c (y + x₀) = stationarityNorm F₀ c y := by
  refine le_antisymm (stationarityNorm_comp_sub_le hF₀ hc x₀ y) ?_
  have hF₁ : Differentiable ℝ (fun z : E ↦ F₀ (z - x₀)) :=
    hF₀.comp (differentiable_id.sub_const x₀)
  have hrev := stationarityNorm_comp_sub_le hF₁ hc (-x₀) (y + x₀)
  simpa [sub_neg_eq_add] using hrev

private lemma algQueryZero_shift.{v} {d : ℕ}
    (alg : Optimization.RandFirstOrderAlg.{0, v} (EuclideanSpace ℝ (Fin d)))
    (gradEst₀ : EuclideanSpace ℝ (Fin d) → Bool → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (r : alg.Seed) (ξ : ℕ → Bool) :
    ∀ n : ℕ,
      Optimization.algQueryZero alg (fun x b ↦ gradEst₀ (x - x₀) b) r ξ n =
        Optimization.algQueryZero
          { Seed := alg.Seed, measurableSeed := alg.measurableSeed
            seedMeasure := alg.seedMeasure, isProbSeed := alg.isProbSeed
            step := fun m s hist ↦ alg.step m s hist - x₀
            measurable_step := fun m ↦ (alg.measurable_step m).sub measurable_const }
          gradEst₀ r ξ n + x₀ := by
  intro n
  let alg₀ : Optimization.RandFirstOrderAlg.{0, v} (EuclideanSpace ℝ (Fin d)) :=
    { Seed := alg.Seed, measurableSeed := alg.measurableSeed
      seedMeasure := alg.seedMeasure, isProbSeed := alg.isProbSeed
      step := fun m s hist ↦ alg.step m s hist - x₀
      measurable_step := fun m ↦ (alg.measurable_step m).sub measurable_const }
  change Optimization.algQueryZero alg (fun x b ↦ gradEst₀ (x - x₀) b) r ξ n =
    Optimization.algQueryZero alg₀ gradEst₀ r ξ n + x₀
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rw [Optimization.algQueryZero_eq alg₀, Optimization.algQueryZero_eq alg]
      dsimp only [alg₀]
      have hhist :
          (fun i : Fin n ↦
            gradEst₀ (Optimization.algQueryZero alg₀ gradEst₀ r ξ i.val) (ξ i.val)) =
          (fun i : Fin n ↦
            gradEst₀ (Optimization.algQueryZero alg (fun x b ↦ gradEst₀ (x - x₀) b)
              r ξ i.val - x₀) (ξ i.val)) := by
        ext i
        rw [ih i.val i.isLt, add_sub_cancel_right]
      rw [hhist, sub_add_cancel]

private lemma shift_instance_props {d : ℕ} {H G FStar : ℝ}
    {F₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradEst₀ : EuclideanSpace ℝ (Fin d) → Bool → EuclideanSpace ℝ (Fin d)}
    {μZ : Measure Bool}
    (hF₀ : Differentiable ℝ F₀)
    (hH₀ : TauCeti.HasLipschitzGrad H F₀ (gradient F₀))
    (hG₀ : IsLipschitzObjective G F₀)
    (hbdd₀ : HasBoundedSuboptimality F₀ 0 FStar)
    (hor₀ : HasStochasticGradOracle F₀ gradEst₀ μZ G)
    (h2nd₀ : ∀ x : EuclideanSpace ℝ (Fin d), ∫ b : Bool, ‖gradEst₀ x b‖ ^ 2 ∂μZ ≤ 2 * G ^ 2)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ F₀ (x - x₀)
    let gradEst : EuclideanSpace ℝ (Fin d) → Bool → EuclideanSpace ℝ (Fin d) :=
      fun x b ↦ gradEst₀ (x - x₀) b
    Differentiable ℝ F ∧
      TauCeti.HasLipschitzGrad H F (gradient F) ∧
      IsLipschitzObjective G F ∧
      HasBoundedSuboptimality F x₀ FStar ∧
      HasStochasticGradOracle F gradEst μZ G ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∫ b : Bool, ‖gradEst x b‖ ^ 2 ∂μZ ≤ 2 * G ^ 2) := by
  intro F gradEst
  have hF : Differentiable ℝ F := hF₀.comp (differentiable_id.sub_const x₀)
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin d), gradient F x = gradient F₀ (x - x₀) :=
    gradient_comp_sub_const hF₀ x₀
  refine ⟨hF, ?_, ?_, ?_, ?_, fun x ↦ h2nd₀ (x - x₀)⟩
  · refine ⟨hH₀.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
        (hasFDerivAt_id x).sub_const x₀
      have hcomp := (hH₀.hasFDerivAt (x - x₀)).comp x hsub
      rw [ContinuousLinearMap.comp_id, ← hgrad x] at hcomp
      exact hcomp
    · rw [hgrad x, hgrad y]
      simpa [sub_sub_sub_cancel_right] using hH₀.lipschitz (x - x₀) (y - x₀)
  · rw [isLipschitzObjective_iff_norm_gradient_le hF]
    refine ⟨hG₀.nonneg, fun x ↦ ?_⟩
    rw [hgrad x]
    exact hG₀.norm_gradient_le hF₀ (x - x₀)
  · rw [hasBoundedSuboptimality_def]
    intro x
    have h0 := (hasBoundedSuboptimality_def F₀ 0 FStar).mp hbdd₀ (x - x₀)
    simpa [F, sub_self] using h0
  · rw [hasStochasticGradOracle_def] at hor₀ ⊢
    rcases hor₀ with ⟨hσ₀, hμZ₀, hmeas₀, hint₀_b, hunb₀, hvar_int₀, hvar₀⟩
    refine ⟨hσ₀, hμZ₀, ?_, fun x ↦ hint₀_b (x - x₀), fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · have hpair : Measurable
          (fun q : EuclideanSpace ℝ (Fin d) × Bool ↦ (q.1 - x₀, q.2)) :=
        (measurable_fst.sub measurable_const).prodMk measurable_snd
      exact hmeas₀.comp hpair
    · rw [hgrad x]
      exact hunb₀ (x - x₀)
    · rw [hgrad x]
      exact hvar_int₀ (x - x₀)
    · rw [hgrad x]
      exact hvar₀ (x - x₀)

/-- **Corollary 5.1 (`\label{cor:lower-bound}`) for arbitrary initial point `x₀ : ℝ^d`:**
Generalizes `lower_bound_cor` from initialization at `0` to any initial point `x₀` by
translating the algorithm and hard objective by `x₀`. -/
theorem lower_bound_cor_from.{v} :
    ∃ C_lb : ℝ, 0 < C_lb ∧
      ∀ {FStar c ε G : ℝ},
        0 < FStar → 0 < c → 0 < ε →
        Real.sqrt FStar * (c * ε) ^ ((1 : ℝ) / 4) ≤ G →
        (25000000 : ℝ) * ε ^ 2 ≤ FStar * Real.sqrt (c * ε) →
        ∃ d : ℕ, 0 < d ∧
          ∀ (K : ℕ),
            (K : ℝ) ≤ C_lb * FStar * G ^ 2 * c ^ ((1 : ℝ) / 2) * ε ^ (-(7 : ℝ) / 2) →
            ∀ (x₀ : EuclideanSpace ℝ (Fin d))
              (alg : Optimization.RandFirstOrderAlg.{0, v} (EuclideanSpace ℝ (Fin d))),
              ∃ (F : EuclideanSpace ℝ (Fin d) → ℝ)
                (gradEst : EuclideanSpace ℝ (Fin d) → Bool → EuclideanSpace ℝ (Fin d))
                (μZ : Measure Bool),
                Differentiable ℝ F ∧
                  TauCeti.HasLipschitzGrad (Real.sqrt (c * ε)) F (gradient F) ∧
                  IsLipschitzObjective G F ∧
                  HasBoundedSuboptimality F x₀ FStar ∧
                  HasStochasticGradOracle F gradEst μZ G ∧
                  (∀ x : EuclideanSpace ℝ (Fin d), ∫ b : Bool, ‖gradEst x b‖ ^ 2 ∂μZ ≤ 2 * G ^ 2) ∧
                  let μAll := alg.seedMeasure.prod (Measure.pi fun _ : Fin K ↦ μZ)
                  let zExt : (Fin K → Bool) → ℕ → Bool :=
                    fun z k ↦ if hk : k < K then z ⟨k, hk⟩ else false
                  μAll {q | IsCStationary F c (2 * ε)
                    (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K)} < 1 / 2 ∧
                  ε < ∫ q, stationarityNorm F c
                    (Optimization.algQueryZero alg gradEst q.1 (zExt q.2) K) ∂μAll := by
  rcases lower_bound_cor.{v} with ⟨C_lb, hC_lb, hcor⟩
  refine ⟨C_lb, hC_lb, fun {FStar c ε G} hFStar hc hε hG hregime ↦ ?_⟩
  rcases hcor hFStar hc hε hG hregime with ⟨d, hd, hK_all⟩
  refine ⟨d, hd, fun K hK x₀ alg ↦ ?_⟩
  let alg₀ : Optimization.RandFirstOrderAlg.{0, v} (EuclideanSpace ℝ (Fin d)) :=
    { Seed := alg.Seed, measurableSeed := alg.measurableSeed
      seedMeasure := alg.seedMeasure, isProbSeed := alg.isProbSeed
      step := fun n r hist ↦ alg.step n r hist - x₀
      measurable_step := fun n ↦ (alg.measurable_step n).sub measurable_const }
  rcases hK_all K hK alg₀ with
    ⟨F₀, gradEst₀, μZ, hF₀, hH₀, hG₀, hbdd₀, hor₀, h2nd₀, hprob₀, hint₀⟩
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ F₀ (x - x₀)
  let gradEst : EuclideanSpace ℝ (Fin d) → Bool → EuclideanSpace ℝ (Fin d) :=
    fun x b ↦ gradEst₀ (x - x₀) b
  rcases shift_instance_props hF₀ hH₀ hG₀ hbdd₀ hor₀ h2nd₀ x₀ with
    ⟨hF, hH, hG_lip, hbdd, hor, h2nd⟩
  refine ⟨F, gradEst, μZ, hF, hH, hG_lip, hbdd, hor, h2nd, ?_, ?_⟩
  · dsimp only
    have hset_eq :
        {q : alg.Seed × (Fin K → Bool) | IsCStationary F c (2 * ε)
          (Optimization.algQueryZero alg gradEst q.1
            (fun k ↦ if hk : k < K then q.2 ⟨k, hk⟩ else false) K)} =
        {q : alg₀.Seed × (Fin K → Bool) | IsCStationary F₀ c (2 * ε)
          (Optimization.algQueryZero alg₀ gradEst₀ q.1
            (fun k ↦ if hk : k < K then q.2 ⟨k, hk⟩ else false) K)} := by
      ext q
      simp only [Set.mem_ofPred_eq, isCStationary_def]
      rw [algQueryZero_shift alg gradEst₀ x₀ q.1 _ K]
      change 0 ≤ c ∧ stationarityNorm F c
          (Optimization.algQueryZero alg₀ gradEst₀ q.1 _ K + x₀) ≤ 2 * ε ↔
        0 ≤ c ∧ stationarityNorm F₀ c
          (Optimization.algQueryZero alg₀ gradEst₀ q.1 _ K) ≤ 2 * ε
      rw [stationarityNorm_comp_sub hF₀ hc.le x₀]
    rwa [hset_eq]
  · dsimp only
    have hfun_eq :
        (fun q : alg.Seed × (Fin K → Bool) ↦ stationarityNorm F c
          (Optimization.algQueryZero alg gradEst q.1
            (fun k ↦ if hk : k < K then q.2 ⟨k, hk⟩ else false) K)) =
        (fun q : alg₀.Seed × (Fin K → Bool) ↦ stationarityNorm F₀ c
          (Optimization.algQueryZero alg₀ gradEst₀ q.1
            (fun k ↦ if hk : k < K then q.2 ⟨k, hk⟩ else false) K)) := by
      ext q
      rw [algQueryZero_shift alg gradEst₀ x₀ q.1 _ K]
      exact stationarityNorm_comp_sub hF₀ hc.le x₀ _
    rwa [hfun_eq]

private def witnessStep (d : ℕ) (hd : 0 < d) :
    (n : ℕ) → Bool → (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)
  | 0, _, _ => EuclideanSpace.single ⟨0, hd⟩ 1
  | 1, _, hist => hist 0
  | _ + 2, _, _ => 0

private lemma measurable_witnessStep (d : ℕ) (hd : 0 < d) (n : ℕ) :
    Measurable (fun p : Bool × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      witnessStep d hd n p.1 p.2) := by
  match n with
  | 0 => exact measurable_const
  | 1 => exact (measurable_pi_apply (0 : Fin 1)).comp measurable_snd
  | _ + 2 => exact measurable_const

private def witnessAlg (d : ℕ) (hd : 0 < d) :
    Optimization.RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)) where
  Seed := Bool
  seedMeasure := bernoulliBoolMeasure (1 / 2)
  isProbSeed := isProbabilityMeasure_bernoulliBoolMeasure (by norm_num) (by norm_num)
  step := witnessStep d hd
  measurable_step := measurable_witnessStep d hd

/-- Unconditional non-degenerate joint-hypothesis witness inhabiting the parameter regime,
query-budget inequality, initial point, and adaptive `Optimization.RandFirstOrderAlg` hypotheses
of `lower_bound_cor` and `lower_bound_cor_from` at `(FStar, c, ε, G, K) =
  (2, 1, 1 / 100000, 1, 1)`. -/
theorem lower_bound_witness :
    let FStar : ℝ := 2
    let c : ℝ := 1
    let ε : ℝ := 1 / 100000
    let G : ℝ := 1
    let K : ℕ := 1
    0 < FStar ∧ 0 < c ∧ 0 < ε ∧ 0 < K ∧
      Real.sqrt FStar * (c * ε) ^ ((1 : ℝ) / 4) ≤ G ∧
      (25000000 : ℝ) * ε ^ 2 ≤ FStar * Real.sqrt (c * ε) ∧
      (K : ℝ) ≤ lowerBoundConst * FStar * G ^ 2 * c ^ ((1 : ℝ) / 2) * ε ^ (-(7 : ℝ) / 2) ∧
      ∃ (d : ℕ) (hd : 0 < d),
        ∃ (x₀ : EuclideanSpace ℝ (Fin d))
          (alg : Optimization.RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d))),
          x₀ ≠ 0 ∧
          (∀ r : alg.Seed,
            alg.step 0 r Fin.elim0 = EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) ∧
          (∀ (r : alg.Seed) (hist : Fin 1 → EuclideanSpace ℝ (Fin d)),
            alg.step 1 r hist = hist 0) ∧
          ∃ (F : EuclideanSpace ℝ (Fin d) → ℝ)
            (gradEst : EuclideanSpace ℝ (Fin d) → Bool → EuclideanSpace ℝ (Fin d))
            (μZ : Measure Bool),
            Differentiable ℝ F ∧
              TauCeti.HasLipschitzGrad (Real.sqrt (c * ε)) F (gradient F) ∧
              IsLipschitzObjective G F ∧
              HasBoundedSuboptimality F x₀ FStar ∧
              HasStochasticGradOracle F gradEst μZ G ∧
              (∀ x : EuclideanSpace ℝ (Fin d),
                ∫ b : Bool, ‖gradEst x b‖ ^ 2 ∂μZ ≤ 2 * G ^ 2) := by
  intro FStar c ε G K
  have hFStar : 0 < FStar := by norm_num
  have hc : 0 < c := by norm_num
  have hε : 0 < ε := by norm_num
  have hKpos : 0 < K := by norm_num
  have hG : Real.sqrt FStar * (c * ε) ^ ((1 : ℝ) / 4) ≤ G := by
    have hsq2 : Real.sqrt FStar ≤ 3 / 2 := by
      dsimp only [FStar]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h4 : (c * ε) ^ ((1 : ℝ) / 4) ≤ 1 / 10 := by
      dsimp only [c, ε]
      rw [one_mul, show (1 / 100000 : ℝ) = (1 / 10 : ℝ) ^ (5 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]
      have h10 : (1 / 10 : ℝ) ^ ((5 : ℝ) * (1 / 4 : ℝ)) ≤ (1 / 10 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      simpa using h10
    dsimp only [G]
    calc Real.sqrt FStar * (c * ε) ^ ((1 : ℝ) / 4)
        ≤ (3 / 2) * (1 / 10) := mul_le_mul hsq2 h4 (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  have hregime : (25000000 : ℝ) * ε ^ 2 ≤ FStar * Real.sqrt (c * ε) := by
    have hsqrt_ge : (1 / 800 : ℝ) ≤ Real.sqrt (c * ε) := by
      dsimp only [c, ε]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 800)]
      exact Real.sqrt_le_sqrt (by norm_num)
    dsimp only [FStar, ε]; linarith
  have hK : (K : ℝ) ≤ lowerBoundConst * FStar * G ^ 2 * c ^ ((1 : ℝ) / 2) * ε ^ (-(7 : ℝ) / 2) := by
    have hpow : (300000000000000000 : ℝ) ≤ ε ^ (-(7 : ℝ) / 2) := by
      dsimp only [ε]
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        show -(-(7 : ℝ) / 2) = (7 : ℝ) * (1 / 2 : ℝ) by norm_num,
        Real.rpow_mul (by norm_num), show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 300000000000000000)]
      exact Real.sqrt_le_sqrt (by norm_num)
    dsimp only [K, FStar, G, c]; rw [lowerBoundConst_def]
    simp only [Nat.cast_one, one_pow, mul_one, Real.one_rpow]; linarith
  refine ⟨hFStar, hc, hε, hKpos, hG, hregime, hK, ?_⟩
  rcases lower_bound_cor_const.{0} hFStar hc hε hG hregime with ⟨d, hd, hK_all⟩
  let x₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let alg : Optimization.RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)) := witnessAlg d hd
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ by
    have hnorm := congrArg norm h0
    rw [norm_euclideanSpace_single_one, norm_zero] at hnorm; norm_num at hnorm
  let alg₀ : Optimization.RandFirstOrderAlg.{0, 0} (EuclideanSpace ℝ (Fin d)) :=
    { Seed := alg.Seed, measurableSeed := alg.measurableSeed
      seedMeasure := alg.seedMeasure, isProbSeed := alg.isProbSeed
      step := fun n r hist ↦ alg.step n r hist - x₀
      measurable_step := fun n ↦ (alg.measurable_step n).sub measurable_const }
  rcases hK_all K hK alg₀ with
    ⟨F₀, gradEst₀, μZ, hF₀, hH₀, hG₀, hbdd₀, hor₀, h2nd₀, _, _⟩
  rcases shift_instance_props hF₀ hH₀ hG₀ hbdd₀ hor₀ h2nd₀ x₀ with
    ⟨hF, hH, hG_lip, hbdd, hor, h2nd⟩
  exact ⟨d, hd, x₀, alg, hx₀, fun _ ↦ rfl, fun _ _ ↦ rfl,
    fun x ↦ F₀ (x - x₀), fun x b ↦ gradEst₀ (x - x₀) b, μZ, hF, hH, hG_lip, hbdd, hor, h2nd⟩

end MinimaxLowerBound

end Papers.arxiv_2405_09742

end

end
