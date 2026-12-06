module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, Bahman Gharesifard, Christian
   Ebenbauer, "Inferring Global Exponential Stability Properties using Lie-bracket
   Approximations", arXiv:2409.03871, https://arxiv.org/abs/2409.03871. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03871.AuxiliaryBounds
public import Papers.arxiv_2409_03871.FunctionalExpansion

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Finite-Horizon Trajectory Approximation and Global Exponential Stability

Proves finite-horizon trajectory approximation and global
uniform exponential stability for
`arXiv:2409.03871v1` (*Inferring Global Exponential Stability Properties using Lie-bracket
Approximations (Extended Version)*, Marc Weber, Bahman Gharesifard, Christian Ebenbauer) under
standard Lean axioms.

## Main declarations

* **Finite-horizon trajectory approximation**:
  `Papers.arxiv_2409_03871.trajectory_approximation_of_gt_omegaStar`,
  `Papers.arxiv_2409_03871.norm_esTrajectory_sub_lbsTrajectory_le`,
  `Papers.arxiv_2409_03871.trajectory_approximation`,
  `Papers.arxiv_2409_03871.trajectory_approximation_subQuadratic`.
* **Global uniform exponential stability**:
  `Papers.arxiv_2409_03871.gesAlpha`, `Papers.arxiv_2409_03871.gesAlpha_def`,
  `Papers.arxiv_2409_03871.gesBeta`, `Papers.arxiv_2409_03871.gesBeta_def`,
  `Papers.arxiv_2409_03871.one_lt_gesAlpha`, `Papers.arxiv_2409_03871.gesBeta_pos`,
  `Papers.arxiv_2409_03871.global_exponential_stability_explicit`,
  `Papers.arxiv_2409_03871.global_exponential_stability`,
  `Papers.arxiv_2409_03871.global_exponential_stability_subQuadratic`.

## Source correspondence

* `src/lemmata/trajectory-approximation.tex`:
  `\label{lemma:approximation-lemma}`,
  `\label{eqn:lemma:approximation-lemma:approximation}`.
* `src/lemmata/global-exponential-stability-result.tex`:
  `\label{lemma:global-exponential-stability-result}`.
* `src/sections/proofs/00--proofs.extended.tex`:
  `\label{proof:approximation-lemma}`, `\label{eqn:fb1:choice-of-tf-and-d}`.

## Formalization Notes

* When triples satisfy $p_i + p_j + p_m \ge 2$, non-decaying third-order Lie-bracket drift can
  appear in `(S)` without appearing in `(LBS)`; both the general `ThirdOrderCondition` statements
  and the `HasSubQuadraticTriplePowers` specializations ($p_i + p_j + p_m < 2$ for all $i, j, m$)
  are proved, using the repaired threshold frequency `omegaStar`. See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_03871

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

/-! ### 1. Finite-horizon trajectory approximation -/

private lemma continuous_comp_of_lip {n : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ}
    (hcont : ∀ x, Continuous (fun t ↦ g t x))
    (hlip : ∀ t x y, ‖g t x - g t y‖ ≤ K * ‖x - y‖)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : Continuous γ) :
    Continuous (fun t ↦ g t (γ t)) := by
  rw [continuous_iff_continuousAt]; intro t
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun s ↦ (norm_sub_le_norm_sub_add_norm_sub (g s (γ s)) (g s (γ t)) (g t (γ t))).trans
      (add_le_add (hlip s (γ s) (γ t)) le_rfl)) ?_
  simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hγ.continuousAt).const_mul K).add
    (tendsto_iff_norm_sub_tendsto_zero.mp (hcont (γ t)).continuousAt)

private lemma continuous_sum_apply {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {g : ι → α → β} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s hni ih =>
      simp_rw [Finset.sum_insert hni]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_of_continuous {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, Continuous (g i)) (a b : ℝ) :
    (∫ θ in a..b, ∑ i ∈ s, g i θ) = ∑ i ∈ s, ∫ θ in a..b, g i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hnj ih =>
      have hg_s : ∀ i ∈ s, Continuous (g i) := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert hnj]
      rw [intervalIntegral.integral_add ((hg j (Finset.mem_insert_self j s)).intervalIntegrable a b)
          ((continuous_sum_apply s hg_s).intervalIntegrable a b),
        ih hg_s]

private lemma esTrajectory_eq_lbsTrajectory_of_zero {n : ℕ}
    {f : Fin 1 → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin 0 → ℝ → ℝ} {p : Fin 0 → ℝ} {ω : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f) (hpi : AssumptionPi f u p)
    (hω : 0 < ω) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    esTrajectory f u p ω t₀ x₀ = lbsTrajectory f u p t₀ x₀ := by
  have hvf : esVectorField f u p ω = lbsVectorField f u p := by
    ext s x
    have hu0 : upperPairs 0 = ∅ := by ext ij; simp [upperPairs_def]
    rw [esVectorField_def, lbsVectorField_def, hu0]; simp
  have htraj := isGlobalTrajectory_esTrajectory p hu hf hω t₀ x₀
  rw [hvf] at htraj
  exact eq_lbsTrajectory_of_isGlobalTrajectory hu hf hpi htraj

section ApproxAndStability

variable {n l : ℕ}
  {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}

private lemma norm_trajectory_diff_raw_le {L t₀ t₁ ω Lambda1 : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hu : AssumptionUi u) (hf : AssumptionFiWith f L) (hpi : AssumptionPi f u p)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω Lambda1 x₀) :
    ‖esTrajectory f u p ω t₀ x₀ t₁ - lbsTrajectory f u p t₀ x₀ t₁‖ ≤
      (∫ θ in t₀..t₁, ‖termJ0 f u p ω t₀ x₀ θ‖) +
      (∑ ij ∈ upperPairs l, ∫ θ in t₀..t₁, ‖termJij f u p ω t₀ x₀ ij.1 ij.2 θ‖) +
      (∑ q ∈ Finset.range (periodCount t₀ t₁ ω),
        ‖termR f u p ω t₀ x₀ (gridTime t₀ ω q) (gridTime t₀ ω (q + 1))‖) +
      ‖termR f u p ω t₀ x₀ (gridTime t₀ ω (periodCount t₀ t₁ ω)) t₁‖ +
      ‖termRT1 f u p ω t₀ x₀ t₁‖ := by
  have hω : 0 < ω := hfe.ω₁_pos
  have hf_ex : AssumptionFi f := ⟨L, hf⟩
  have ht01 : t₀ ≤ t₁ := hfe.t₀_lt_t₁.le
  have hx_cont := continuous_esTrajectory p hu hf_ex hω t₀ x₀
  have hxb_cont := continuous_lbsTrajectory hu hf_ex hpi t₀ x₀
  have hbr_cont : ∀ (i j : Fin l) (y : EuclideanSpace ℝ (Fin n)),
      Continuous (fun s ↦ lieBracketField (f i.succ) (f j.succ) s y) := fun i j y ↦ by
    simp_rw [lieBracketField_def]
    exact (hf.cont_lie1 j.succ i.succ y).sub (hf.cont_lie1 i.succ j.succ y)
  let g₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦
    f 0 θ (esTrajectory f u p ω t₀ x₀ θ) + ∑ ij ∈ upperPairs l,
      gammaCoeff u p ij.1 ij.2 ω •
        lieBracketField (f ij.1.succ) (f ij.2.succ) θ (esTrajectory f u p ω t₀ x₀ θ)
  let g₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦
    lbsVectorField f u p θ (lbsTrajectory f u p t₀ x₀ θ)
  have hg₁_cont : Continuous g₁ :=
    (continuous_comp_of_lip (hf.cont_f 0) (hf.lip_f 0) hx_cont).add
      (continuous_sum_apply _ fun ij _ ↦
        (continuous_comp_of_lip (hbr_cont ij.1 ij.2)
          (hf.lip_lieBracket ij.1.succ ij.2.succ) hx_cont).const_smul
          (gammaCoeff u p ij.1 ij.2 ω))
  have hg₂_int : IntervalIntegrable g₂ volume t₀ t₁ :=
    (isGlobalTrajectory_lbsTrajectory hu hf_ex hpi t₀ x₀).2.1 t₀ t₁
  have hJ0_cont : Continuous (termJ0 f u p ω t₀ x₀) := by
    rw [funext (termJ0_def f u p ω t₀ x₀)]
    exact (continuous_comp_of_lip (hf.cont_f 0) (hf.lip_f 0) hx_cont).sub
      (continuous_comp_of_lip (hf.cont_f 0) (hf.lip_f 0) hxb_cont)
  have hJij_cont : ∀ i j : Fin l, Continuous (termJij f u p ω t₀ x₀ i j) := fun i j ↦ by
    rw [funext (termJij_def f u p ω t₀ x₀ i j)]
    have hc1 : Continuous (fun θ ↦ gammaCoeff u p i j ω •
        lieBracketField (f i.succ) (f j.succ) θ (esTrajectory f u p ω t₀ x₀ θ)) :=
      (continuous_comp_of_lip (hbr_cont i j) (hf.lip_lieBracket i.succ j.succ) hx_cont).const_smul
        (gammaCoeff u p i j ω)
    have hc2 : Continuous (fun θ ↦
        lbsBracketTerm f u p i j θ (lbsTrajectory f u p t₀ x₀ θ)) := by
      rcases lt_trichotomy (p i + p j) 1 with hlt | heq | hgt
      · simp_rw [(lbsBracketTerm_of_lt_one hlt _ _).2]; exact continuous_const
      · simp_rw [(lbsBracketTerm_of_eq_one heq _ _).2]
        exact (continuous_comp_of_lip (hbr_cont i j)
          (hf.lip_lieBracket i.succ j.succ) hxb_cont).const_smul (unitPeriodIteratedIntegral u i j)
      · simp_rw [(hpi.lbsBracketTerm_of_gt_one hgt _ _).2.2]; exact continuous_const
    exact hc1.sub hc2
  have hg_sub : ∀ θ : ℝ, g₁ θ - g₂ θ =
      termJ0 f u p ω t₀ x₀ θ + ∑ ij ∈ upperPairs l, termJij f u p ω t₀ x₀ ij.1 ij.2 θ := by
    intro θ; dsimp only [g₁, g₂]; rw [lbsVectorField_def, termJ0_def]
    simp_rw [termJij_def]; rw [Finset.sum_sub_distrib]; abel
  have hint_sub : (∫ θ in t₀..t₁, g₁ θ) - (∫ θ in t₀..t₁, g₂ θ) =
      ∫ θ in t₀..t₁, (termJ0 f u p ω t₀ x₀ θ +
        ∑ ij ∈ upperPairs l, termJij f u p ω t₀ x₀ ij.1 ij.2 θ) := by
    rw [← intervalIntegral.integral_sub (hg₁_cont.intervalIntegrable t₀ t₁) hg₂_int]
    exact intervalIntegral.integral_congr fun θ _ ↦ hg_sub θ
  have hdiff_eq : esTrajectory f u p ω t₀ x₀ t₁ - lbsTrajectory f u p t₀ x₀ t₁ =
      (∫ θ in t₀..t₁, (termJ0 f u p ω t₀ x₀ θ +
        ∑ ij ∈ upperPairs l, termJij f u p ω t₀ x₀ ij.1 ij.2 θ)) +
      (∑ q ∈ Finset.range (periodCount t₀ t₁ ω),
        termR f u p ω t₀ x₀ (gridTime t₀ ω q) (gridTime t₀ ω (q + 1))) +
      termR f u p ω t₀ x₀ (gridTime t₀ ω (periodCount t₀ t₁ ω)) t₁ +
      termRT1 f u p ω t₀ x₀ t₁ := by
    rw [functional_expansion hu hf_ex hfe,
      lbsTrajectory_eq_add_intervalIntegral hu hf_ex hpi t₀ x₀ t₁]
    dsimp only [g₁, g₂] at hint_sub; rw [← hint_sub]; abel
  have hsum_cont : Continuous (fun θ ↦ ‖termJ0 f u p ω t₀ x₀ θ‖ +
      ∑ ij ∈ upperPairs l, ‖termJij f u p ω t₀ x₀ ij.1 ij.2 θ‖) :=
    hJ0_cont.norm.add (continuous_sum_apply _ fun ij _ ↦ (hJij_cont ij.1 ij.2).norm)
  have hint_le : ‖∫ θ in t₀..t₁, (termJ0 f u p ω t₀ x₀ θ +
        ∑ ij ∈ upperPairs l, termJij f u p ω t₀ x₀ ij.1 ij.2 θ)‖ ≤
      (∫ θ in t₀..t₁, ‖termJ0 f u p ω t₀ x₀ θ‖) +
        ∑ ij ∈ upperPairs l, ∫ θ in t₀..t₁, ‖termJij f u p ω t₀ x₀ ij.1 ij.2 θ‖ := by
    have hpt : ∀ θ ∈ Ioc t₀ t₁,
        ‖termJ0 f u p ω t₀ x₀ θ +
            ∑ ij ∈ upperPairs l, termJij f u p ω t₀ x₀ ij.1 ij.2 θ‖ ≤
          ‖termJ0 f u p ω t₀ x₀ θ‖ +
            ∑ ij ∈ upperPairs l, ‖termJij f u p ω t₀ x₀ ij.1 ij.2 θ‖ :=
      fun θ _ ↦ (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht01
      (Filter.Eventually.of_forall hpt) (hsum_cont.intervalIntegrable t₀ t₁)
    rw [intervalIntegral.integral_add (hJ0_cont.norm.intervalIntegrable t₀ t₁)
        ((continuous_sum_apply _ fun ij _ ↦
          (hJij_cont ij.1 ij.2).norm).intervalIntegrable t₀ t₁),
      intervalIntegral_sum_of_continuous _
        (fun ij _ ↦ (hJij_cont ij.1 ij.2).norm) t₀ t₁] at hle
    exact hle
  rw [hdiff_eq]
  set I_J := ∫ θ in t₀..t₁, (termJ0 f u p ω t₀ x₀ θ +
    ∑ ij ∈ upperPairs l, termJij f u p ω t₀ x₀ ij.1 ij.2 θ)
  set S_R := ∑ q ∈ Finset.range (periodCount t₀ t₁ ω),
    termR f u p ω t₀ x₀ (gridTime t₀ ω q) (gridTime t₀ ω (q + 1))
  set T_R := termR f u p ω t₀ x₀ (gridTime t₀ ω (periodCount t₀ t₁ ω)) t₁
  set T_RT1 := termRT1 f u p ω t₀ x₀ t₁
  linarith [norm_add_le (I_J + S_R + T_R) T_RT1, norm_add_le (I_J + S_R) T_R,
    norm_add_le I_J S_R, norm_sum_le (Finset.range (periodCount t₀ t₁ ω))
      (fun q ↦ termR f u p ω t₀ x₀ (gridTime t₀ ω q) (gridTime t₀ ω (q + 1)))]

private lemma norm_trajectory_diff_gronwall_bound {L t₀ t₁ ω Lambda1 : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hl : 1 ≤ l) (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hpi : AssumptionPi f u p)
    (h3 : ThirdOrderCondition f p)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω Lambda1 x₀) :
    ‖esTrajectory f u p ω t₀ x₀ t₁ - lbsTrajectory f u p t₀ x₀ t₁‖ ≤
      Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * max L 1 ^ 2 * Lambda1 * ω ^ (-pStar p) * ‖x₀‖ *
          (10 * (t₁ - t₀) + 12 + 8 * Real.pi) +
        ∫ θ in t₀..t₁,
          (2 * Real.pi * (l : ℝ) ^ 2 * L) *
            ‖esTrajectory f u p ω t₀ x₀ θ - lbsTrajectory f u p t₀ x₀ θ‖ := by
  have hω : 0 < ω := hfe.ω₁_pos
  have ht01 : t₀ ≤ t₁ := hfe.t₀_lt_t₁.le
  have hLam_nn : 0 ≤ Lambda1 := zero_le_one.trans hfe.one_le_Lambda1
  have hraw := norm_trajectory_diff_raw_le hu hf hpi hfe
  set Ierr : ℝ := ∫ θ in t₀..t₁, ‖esTrajectory f u p ω t₀ x₀ θ - lbsTrajectory f u p t₀ x₀ θ‖
  have hIerr_nn : 0 ≤ Ierr := intervalIntegral.integral_nonneg ht01 fun _ _ ↦ norm_nonneg _
  set K₀ : ℝ :=
    Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * max L 1 ^ 2 * Lambda1 * ω ^ (-pStar p) * ‖x₀‖
  have hK₀_nn : 0 ≤ K₀ := by
    have := (Real.rpow_pos_of_pos hω (-pStar p)).le; dsimp only [K₀]; positivity
  have hL_le_sq : L ≤ max L 1 ^ 2 := by nlinarith [le_max_right L 1, le_max_left L 1]
  have hmaxL_le_sq : max L (L ^ 2) ≤ max L 1 ^ 2 :=
    max_le hL_le_sq (pow_le_pow_left₀ hf.L_pos.le (le_max_left L 1) 2)
  have hrp1 : ω ^ (pPrime p - 1) ≤ ω ^ (-pStar p) :=
    Real.rpow_le_rpow_of_exponent_le hfe.one_le_ω₁ (by linarith [pStar_le_one_sub_pPrime p])
  have hrp2 : ω ^ (pDoublePrime p - 1) ≤ ω ^ (-pStar p) :=
    Real.rpow_le_rpow_of_exponent_le hfe.one_le_ω₁
      (by linarith [pStar_le_one_sub_pDoublePrime p])
  have hcard_two : 2 * ((upperPairs l).card : ℝ) ≤ (l : ℝ) * ((l : ℝ) - 1) := by
    have hnat : 2 * (upperPairs l).card ≤ l * (l - 1) := by
      rw [card_upperPairs]; exact Nat.mul_div_le (l * (l - 1)) 2
    have hcast : (2 : ℝ) * ((upperPairs l).card : ℝ) ≤ (l : ℝ) * ((l - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub hl, Nat.cast_one] at hcast
  have hb_J0 : (∫ θ in t₀..t₁, ‖termJ0 f u p ω t₀ x₀ θ‖) ≤ L * Ierr :=
    integral_norm_termJ0_le hu hf hpi hω t₀ x₀ ht01
  have hb_Jij : (∑ ij ∈ upperPairs l, ∫ θ in t₀..t₁, ‖termJij f u p ω t₀ x₀ ij.1 ij.2 θ‖) ≤
      ((l : ℝ) * ((l : ℝ) - 1) * Real.pi * L) * Ierr + (t₁ - t₀) * K₀ := by
    have hsum : (∑ ij ∈ upperPairs l, ∫ θ in t₀..t₁, ‖termJij f u p ω t₀ x₀ ij.1 ij.2 θ‖) ≤
        ((upperPairs l).card : ℝ) * (2 * Real.pi * L * Ierr +
          2 * Real.pi * L * Lambda1 * ‖x₀‖ * ω ^ (pDoublePrime p - 1) * (t₁ - t₀)) :=
      (Finset.sum_le_sum fun ij _ ↦
        integral_norm_termJij_le hu hf hpi hfe ij.1 ij.2 le_rfl ht01 le_rfl).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hc1 : ((upperPairs l).card : ℝ) * (2 * Real.pi * L * Ierr) ≤
        ((l : ℝ) * ((l : ℝ) - 1) * Real.pi * L) * Ierr :=
      (by ring : ((upperPairs l).card : ℝ) * (2 * Real.pi * L * Ierr) =
        (2 * ((upperPairs l).card : ℝ)) * (Real.pi * L * Ierr)).le.trans
        ((mul_le_mul_of_nonneg_right hcard_two
          (mul_nonneg (mul_nonneg Real.pi_pos.le hf.L_pos.le) hIerr_nn)).trans_eq (by ring))
    have hl_nn : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hl_cube : (l : ℝ) * ((l : ℝ) - 1) ≤ ((l : ℝ) + 1) ^ 3 := by
      nlinarith [sq_nonneg (l : ℝ)]
    have hpoly : (2 * ((upperPairs l).card : ℝ)) * Real.pi ≤ Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 :=
      (mul_le_mul_of_nonneg_right hcard_two Real.pi_pos.le).trans
        ((mul_le_mul hl_cube (by nlinarith [Real.pi_gt_three] : Real.pi ≤ Real.pi ^ 2)
          Real.pi_pos.le (by positivity)).trans_eq (by ring))
    have hfac : L * Lambda1 * ‖x₀‖ * ω ^ (pDoublePrime p - 1) * (t₁ - t₀) ≤
        max L 1 ^ 2 * Lambda1 * ω ^ (-pStar p) * ‖x₀‖ * (t₁ - t₀) := by
      have hdt : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht01
      have h1 := mul_le_mul hL_le_sq hrp2 (Real.rpow_pos_of_pos hω _).le (by positivity)
      exact (by ring : L * Lambda1 * ‖x₀‖ * ω ^ (pDoublePrime p - 1) * (t₁ - t₀) =
        (L * ω ^ (pDoublePrime p - 1)) * (Lambda1 * ‖x₀‖ * (t₁ - t₀))).le.trans
        ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring))
    have hc2 : ((upperPairs l).card : ℝ) *
        (2 * Real.pi * L * Lambda1 * ‖x₀‖ * ω ^ (pDoublePrime p - 1) * (t₁ - t₀)) ≤
        (t₁ - t₀) * K₀ := by
      have hfac_nn : 0 ≤ L * Lambda1 * ‖x₀‖ * ω ^ (pDoublePrime p - 1) * (t₁ - t₀) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hf.L_pos.le hLam_nn) (norm_nonneg _))
          (Real.rpow_pos_of_pos hω _).le) (sub_nonneg.mpr ht01)
      exact (by ring : _ = ((2 * ((upperPairs l).card : ℝ)) * Real.pi) *
        (L * Lambda1 * ‖x₀‖ * ω ^ (pDoublePrime p - 1) * (t₁ - t₀))).le.trans
        ((mul_le_mul hpoly hfac hfac_nn (by positivity)).trans_eq (by dsimp only [K₀]; ring))
    linarith
  have hT_pos : 0 < ditherPeriod ω := ditherPeriod_pos hω
  have hb_Rsum : (∑ q ∈ Finset.range (periodCount t₀ t₁ ω),
      ‖termR f u p ω t₀ x₀ (gridTime t₀ ω q) (gridTime t₀ ω (q + 1))‖) ≤ (t₁ - t₀) * K₀ := by
    have hq_le : ∀ q ∈ Finset.range (periodCount t₀ t₁ ω),
        ‖termR f u p ω t₀ x₀ (gridTime t₀ ω q) (gridTime t₀ ω (q + 1))‖ ≤
          ditherPeriod ω * K₀ := fun q hq ↦ by
      have hq_lt : q < periodCount t₀ t₁ ω := Finset.mem_range.mp hq
      have ha := (gridTime_mem_Icc ht01 hω hq_lt.le).1
      have hb := (gridTime_mem_Icc ht01 hω (Nat.succ_le_of_lt hq_lt)).2
      have hab : gridTime t₀ ω q ≤ gridTime t₀ ω (q + 1) := by
        linarith [gridTime_sub_gridTime t₀ ω q, hT_pos]
      refine (norm_termR_le_rpow_neg_pStar hu hf hp h3 hfe ha hab hb
        (gridTime_sub_gridTime t₀ ω q).le).trans ?_
      have h23 : (2 / 3 : ℝ) * L ≤ max L 1 ^ 2 := by nlinarith
      have hpos : 0 ≤ Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * Lambda1 * ‖x₀‖ * ω ^ (-pStar p) *
          ditherPeriod ω := by
        have := (Real.rpow_pos_of_pos hω (-pStar p)).le; positivity
      exact (by ring : _ = ((2 / 3 : ℝ) * L) *
        (Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * Lambda1 * ‖x₀‖ *
          ω ^ (-pStar p) * ditherPeriod ω)).le.trans
        ((mul_le_mul_of_nonneg_right h23 hpos).trans_eq (by dsimp only [K₀]; ring))
    exact (Finset.sum_le_sum hq_le).trans ((by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc] :
        _ = ((periodCount t₀ t₁ ω : ℝ) * ditherPeriod ω) * K₀).le.trans
      (mul_le_mul_of_nonneg_right (periodCount_mul_ditherPeriod_le ht01 hω) hK₀_nn))
  have hb_Rtail : ‖termR f u p ω t₀ x₀ (gridTime t₀ ω (periodCount t₀ t₁ ω)) t₁‖ ≤
      (2 * Real.pi) * K₀ := by
    have htr0 := (gridTime_mem_Icc ht01 hω le_rfl).1
    have htr1 := gridTime_periodCount_le ht01 hω
    have htrT := (sub_gridTime_periodCount_lt_ditherPeriod (t₀ := t₀) (t₁ := t₁) hω).le
    refine (norm_termR_le_rpow_neg_pStar hu hf hp h3 hfe htr0 htr1 le_rfl htrT).trans ?_
    have h23 : (2 / 3 : ℝ) * L ≤ max L 1 ^ 2 := by nlinarith
    have h1 := mul_le_mul h23 hfe.ditherPeriod_le_two_pi hT_pos.le (by positivity)
    have hpos : 0 ≤ Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * Lambda1 * ‖x₀‖ * ω ^ (-pStar p) := by
      have := (Real.rpow_pos_of_pos hω (-pStar p)).le; positivity
    exact (by ring : _ = (((2 / 3 : ℝ) * L) * ditherPeriod ω) *
      (Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * Lambda1 * ‖x₀‖ * ω ^ (-pStar p))).le.trans
      ((mul_le_mul_of_nonneg_right h1 hpos).trans_eq (by dsimp only [K₀]; ring))
  have hb_RT1 : ‖termRT1 f u p ω t₀ x₀ t₁‖ ≤ (8 * (t₁ - t₀) + 12 + 6 * Real.pi) * K₀ := by
    refine (norm_termRT1_le hu hf hp hpi hfe).trans ?_
    have h1 := mul_le_mul hmaxL_le_sq hrp1 (Real.rpow_pos_of_pos hω _).le (by positivity)
    have hdt : 0 ≤ 8 * (t₁ - t₀) + 12 + 6 * Real.pi := by have := sub_nonneg.mpr ht01; positivity
    have hpos : 0 ≤ Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * Lambda1 * ‖x₀‖ *
        (8 * (t₁ - t₀) + 12 + 6 * Real.pi) := by positivity
    exact (by ring : _ = (max L (L ^ 2) * ω ^ (pPrime p - 1)) *
      (Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * Lambda1 * ‖x₀‖ *
        (8 * (t₁ - t₀) + 12 + 6 * Real.pi))).le.trans
      ((mul_le_mul_of_nonneg_right h1 hpos).trans_eq (by dsimp only [K₀]; ring))
  have hker : (L + (l : ℝ) * ((l : ℝ) - 1) * Real.pi * L) * Ierr ≤
      (2 * Real.pi * (l : ℝ) ^ 2 * L) * Ierr := by
    have hl_one : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hcoef : 1 + (l : ℝ) * ((l : ℝ) - 1) * Real.pi ≤ 2 * Real.pi * (l : ℝ) ^ 2 := by
      nlinarith [Real.pi_gt_three, sq_nonneg ((l : ℝ) - 1)]
    exact (by ring : _ = (1 + (l : ℝ) * ((l : ℝ) - 1) * Real.pi) * (L * Ierr)).le.trans
      ((mul_le_mul_of_nonneg_right hcoef (mul_nonneg hf.L_pos.le hIerr_nn)).trans_eq (by ring))
  rw [intervalIntegral.integral_const_mul]
  change ‖esTrajectory f u p ω t₀ x₀ t₁ - lbsTrajectory f u p t₀ x₀ t₁‖ ≤
    K₀ * (10 * (t₁ - t₀) + 12 + 8 * Real.pi) + (2 * Real.pi * (l : ℝ) ^ 2 * L) * Ierr
  linarith

/-- Explicit finite-horizon trajectory approximation: for every frequency exceeding
`omegaStar p L barLambda D tf` and every nonzero initial state `x₀ ≠ 0`, the trajectory of `(S)`
stays strictly within `D * ‖x₀‖` of the `(LBS)` trajectory across `[t₀, t₀ + tf]`. -/
theorem trajectory_approximation_of_gt_omegaStar {L barLambda D tf : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hpi : AssumptionPi f u p)
    (h3 : ThirdOrderCondition f p) (htf : 0 < tf) (hLam : 1 ≤ barLambda)
    (hlbs : ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      t ∈ Icc t₀ (t₀ + tf) → ‖lbsTrajectory f u p t₀ x₀ t‖ ≤ barLambda * ‖x₀‖)
    (hD : 0 < D) {ω : ℝ} (hω : omegaStar p L barLambda D tf < ω)
    (t₀ : ℝ) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0)
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + tf)) :
    ‖esTrajectory f u p ω t₀ x₀ t - lbsTrajectory f u p t₀ x₀ t‖ < D * ‖x₀‖ := by
  have hω_one : 1 < ω := (one_le_omegaStar p L barLambda D tf).trans_lt hω
  have hω_pos : 0 < ω := zero_lt_one.trans hω_one
  have hf_ex : AssumptionFi f := ⟨L, hf⟩
  have hDx₀_pos : 0 < D * ‖x₀‖ := mul_pos hD (norm_pos_iff.mpr hx₀)
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · rw [esTrajectory_eq_lbsTrajectory_of_zero hu hf_ex hpi hω_pos t₀ x₀, sub_self, norm_zero]
    exact hDx₀_pos
  · by_contra hnot_lt
    push Not at hnot_lt
    let e : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun s ↦ esTrajectory f u p ω t₀ x₀ s - lbsTrajectory f u p t₀ x₀ s
    have he_cont : Continuous e :=
      (continuous_esTrajectory p hu hf_ex hω_pos t₀ x₀).sub
        (continuous_lbsTrajectory hu hf_ex hpi t₀ x₀)
    have he_init : e t₀ = 0 := by
      dsimp only [e]
      rw [esTrajectory_init p hu hf_ex hω_pos t₀ x₀, lbsTrajectory_init hu hf_ex hpi t₀ x₀,
        sub_self]
    let S : Set ℝ := Icc t₀ t ∩ {s | D * ‖x₀‖ ≤ ‖e s‖}
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const he_cont.norm)
    have hS_bdd : BddBelow S := ⟨t₀, fun s hs ↦ hs.1.1⟩
    set t₂ : ℝ := sInf S
    have ht₂_mem : t₂ ∈ S := hS_closed.csInf_mem ⟨t, right_mem_Icc.mpr ht.1, hnot_lt⟩ hS_bdd
    have ht₀_lt_t₂ : t₀ < t₂ := by
      refine lt_of_le_of_ne ht₂_mem.1.1 fun heq ↦ ?_
      have hge : D * ‖x₀‖ ≤ ‖e t₀‖ := heq ▸ ht₂_mem.2
      rw [he_init, norm_zero] at hge; linarith
    have ht₂_le_tf : t₂ - t₀ ≤ tf := by linarith [ht₂_mem.1.2, ht.2]
    have he_le_Icc : ∀ s ∈ Icc t₀ t₂, ‖e s‖ ≤ D * ‖x₀‖ := by
      have hsub : Ico t₀ t₂ ⊆ {s | ‖e s‖ ≤ D * ‖x₀‖} := fun s hs ↦ by
        change ‖e s‖ ≤ D * ‖x₀‖
        by_contra hgt
        have hmem : s ∈ S :=
          ⟨⟨hs.1, hs.2.le.trans ht₂_mem.1.2⟩, show D * ‖x₀‖ ≤ ‖e s‖ from (not_le.mp hgt).le⟩
        exact hs.2.not_ge (csInf_le hS_bdd hmem)
      have hcl : Icc t₀ t₂ ⊆ {s | ‖e s‖ ≤ D * ‖x₀‖} := by
        rw [← closure_Ico ht₀_lt_t₂.ne]
        exact closure_minimal hsub (isClosed_le he_cont.norm continuous_const)
      exact fun s hs ↦ hcl hs
    set C₂ : ℝ :=
      Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * max L 1 ^ 2 * (barLambda + D) * ω ^ (-pStar p) * ‖x₀‖ *
        (10 * (t₂ - t₀) + 12 + 8 * Real.pi)
    have hC₂_nn : 0 ≤ C₂ := by
      have := (Real.rpow_pos_of_pos hω_pos (-pStar p)).le
      have : 0 ≤ t₂ - t₀ := sub_nonneg.mpr ht₀_lt_t₂.le
      dsimp only [C₂]; positivity
    set K_gr : ℝ := 2 * Real.pi * (l : ℝ) ^ 2 * L
    have hK_gr_nn : 0 ≤ K_gr := by have := hf.L_pos.le; dsimp only [K_gr]; positivity
    have hle_int : ∀ t₁ ∈ Icc t₀ t₂, ‖e t₁‖ ≤ C₂ + ∫ θ in t₀..t₁, K_gr * ‖e θ‖ := by
      intro t₁ ht₁
      rcases eq_or_lt_of_le ht₁.1 with rfl | ht₀_lt_t₁
      · rw [he_init, norm_zero, intervalIntegral.integral_same, add_zero]; exact hC₂_nn
      · have hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω (barLambda + D) x₀ := by
          refine ⟨ht₀_lt_t₁, hω_one.le, by linarith, fun s hs ↦ ?_⟩
          have hs_t₂ : s ∈ Icc t₀ t₂ := ⟨hs.1, hs.2.trans ht₁.2⟩
          have hs_tf : s ∈ Icc t₀ (t₀ + tf) := ⟨hs.1, hs_t₂.2.trans (ht₂_mem.1.2.trans ht.2)⟩
          calc ‖esTrajectory f u p ω t₀ x₀ s‖
            _ = ‖e s + lbsTrajectory f u p t₀ x₀ s‖ := by dsimp only [e]; congr 1; abel
            _ ≤ ‖e s‖ + ‖lbsTrajectory f u p t₀ x₀ s‖ := norm_add_le _ _
            _ ≤ D * ‖x₀‖ + barLambda * ‖x₀‖ := add_le_add (he_le_Icc s hs_t₂) (hlbs t₀ x₀ s hs_tf)
            _ = (barLambda + D) * ‖x₀‖ := by ring
        have hC_mono :
            Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * max L 1 ^ 2 * (barLambda + D) * ω ^ (-pStar p) *
                ‖x₀‖ * (10 * (t₁ - t₀) + 12 + 8 * Real.pi) ≤ C₂ := by
          dsimp only [C₂]; have := (Real.rpow_pos_of_pos hω_pos (-pStar p)).le; gcongr
          exact ht₁.2
        exact (norm_trajectory_diff_gronwall_bound hl_pos hu hf hp hpi h3 hfe).trans
          (add_le_add hC_mono le_rfl)
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 he_cont.norm.continuousOn
      (integrableOn_const (C := K_gr) measure_Icc_lt_top.ne)
      (Filter.Eventually.of_forall fun _ ↦ hK_gr_nn) hle_int t₂
      (right_mem_Icc.mpr ht₀_lt_t₂.le)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t₂ - t₀) K_gr] at hgr
    set A : ℝ := Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * max L 1 ^ 2 * ((barLambda + D) / D) *
      (10 * tf + 12 + 8 * Real.pi) * Real.exp (2 * Real.pi * (l : ℝ) ^ 2 * L * tf)
    have hA_pos : 0 < A := by have := hf.L_pos; dsimp only [A]; positivity
    have hpStar_pos : 0 < pStar p := pStar_pos hp
    have hω_gt_A : A ^ (pStar p)⁻¹ < ω := by
      rw [omegaStar_def] at hω; exact (le_max_right _ _).trans_lt hω
    have hA_lt_rpow : A < ω ^ pStar p := by
      have hr := Real.rpow_lt_rpow (Real.rpow_nonneg hA_pos.le _) hω_gt_A hpStar_pos
      rwa [← Real.rpow_mul hA_pos.le, inv_mul_cancel₀ hpStar_pos.ne', Real.rpow_one] at hr
    have hprod_lt_one : A * ω ^ (-pStar p) < 1 :=
      (mul_lt_mul_of_pos_right hA_lt_rpow (Real.rpow_pos_of_pos hω_pos _)).trans_eq
        (by rw [← Real.rpow_add hω_pos, add_neg_cancel, Real.rpow_zero])
    have hAD : A * D = Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * max L 1 ^ 2 * (barLambda + D) *
        (10 * tf + 12 + 8 * Real.pi) * Real.exp (K_gr * tf) := by
      dsimp only [A, K_gr]; field_simp [hD.ne']
    have hC₂_exp_le : C₂ * Real.exp (K_gr * (t₂ - t₀)) ≤
        (A * ω ^ (-pStar p)) * (D * ‖x₀‖) := by
      have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₂_le_tf hK_gr_nn)
      have hlin_le : 10 * (t₂ - t₀) + 12 + 8 * Real.pi ≤ 10 * tf + 12 + 8 * Real.pi := by linarith
      have hbase_nn : 0 ≤ Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * max L 1 ^ 2 * (barLambda + D) *
          ω ^ (-pStar p) * ‖x₀‖ := by
        have := (Real.rpow_pos_of_pos hω_pos (-pStar p)).le; positivity
      calc C₂ * Real.exp (K_gr * (t₂ - t₀))
        _ ≤ (Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * max L 1 ^ 2 * (barLambda + D) *
              ω ^ (-pStar p) * ‖x₀‖ * (10 * tf + 12 + 8 * Real.pi)) *
              Real.exp (K_gr * tf) := by
            dsimp only [C₂]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlin_le hbase_nn)
              hexp_le (Real.exp_pos _).le (by positivity)
        _ = (A * D) * ω ^ (-pStar p) * ‖x₀‖ := by rw [hAD]; ring
        _ = (A * ω ^ (-pStar p)) * (D * ‖x₀‖) := by ring
    have hlt_Dx₀ : ‖e t₂‖ < D * ‖x₀‖ :=
      (hgr.trans hC₂_exp_le).trans_lt
        (by simpa only [one_mul] using mul_lt_mul_of_pos_right hprod_lt_one hDx₀_pos)
    have hge_Dx₀ : D * ‖x₀‖ ≤ ‖e t₂‖ := ht₂_mem.2
    exact hlt_Dx₀.not_ge hge_Dx₀

/-- Non-strict finite-horizon trajectory approximation valid for all initial states `x₀` (including
`x₀ = 0`). -/
theorem norm_esTrajectory_sub_lbsTrajectory_le {L barLambda D tf : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hpi : AssumptionPi f u p)
    (h3 : ThirdOrderCondition f p) (htf : 0 < tf) (hLam : 1 ≤ barLambda)
    (hlbs : ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      t ∈ Icc t₀ (t₀ + tf) → ‖lbsTrajectory f u p t₀ x₀ t‖ ≤ barLambda * ‖x₀‖)
    (hD : 0 < D) {ω : ℝ} (hω : omegaStar p L barLambda D tf < ω)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + tf)) :
    ‖esTrajectory f u p ω t₀ x₀ t - lbsTrajectory f u p t₀ x₀ t‖ ≤ D * ‖x₀‖ := by
  by_cases hx₀ : x₀ = 0
  · subst hx₀
    have hω_pos : 0 < ω := (omegaStar_pos p L barLambda D tf).trans hω
    rw [esTrajectory_zero p hu ⟨L, hf⟩ hω_pos t₀ t,
      lbsTrajectory_zero hu ⟨L, hf⟩ hpi t₀ t, sub_self, norm_zero, mul_zero]
  · exact (trajectory_approximation_of_gt_omegaStar hu hf hp hpi h3 htf hLam hlbs hD hω
      t₀ hx₀ ht).le

/-- Existential finite-horizon trajectory approximation: if the associated `(LBS)` trajectories are
uniformly bounded by `barLambda * ‖x₀‖` over `[t₀, t₀ + tf]`, then for every `D > 0` there exists
`ωStar > 0` such that all frequencies `ω > ωStar` yield error strictly below `D * ‖x₀‖` for every
`x₀ ≠ 0`. -/
theorem trajectory_approximation {barLambda D tf : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hpi : AssumptionPi f u p)
    (h3 : ThirdOrderCondition f p) (htf : 0 < tf) (hLam : 1 ≤ barLambda)
    (hlbs : ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      t ∈ Icc t₀ (t₀ + tf) → ‖lbsTrajectory f u p t₀ x₀ t‖ ≤ barLambda * ‖x₀‖)
    (hD : 0 < D) :
    ∃ ωStar > 0, ∀ ω > ωStar, ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)), x₀ ≠ 0 →
      ∀ t ∈ Icc t₀ (t₀ + tf),
        ‖esTrajectory f u p ω t₀ x₀ t - lbsTrajectory f u p t₀ x₀ t‖ < D * ‖x₀‖ := by
  rw [assumptionFi_def] at hf; obtain ⟨L, hfL⟩ := hf
  exact ⟨omegaStar p L barLambda D tf, omegaStar_pos p L barLambda D tf,
    fun ω hω t₀ x₀ hx₀ t ht ↦
      trajectory_approximation_of_gt_omegaStar hu hfL hp hpi h3 htf hLam hlbs hD hω t₀ hx₀ ht⟩

/-- Finite-horizon trajectory approximation under the sub-quadratic triple-power hypothesis
`HasSubQuadraticTriplePowers p` ($p_i + p_j + p_m < 2$ for all $i, j, m$). -/
theorem trajectory_approximation_subQuadratic {barLambda D tf : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hpi : AssumptionPi f u p)
    (hp₃ : HasSubQuadraticTriplePowers p) (htf : 0 < tf) (hLam : 1 ≤ barLambda)
    (hlbs : ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      t ∈ Icc t₀ (t₀ + tf) → ‖lbsTrajectory f u p t₀ x₀ t‖ ≤ barLambda * ‖x₀‖)
    (hD : 0 < D) :
    ∃ ωStar > 0, ∀ ω > ωStar, ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)), x₀ ≠ 0 →
      ∀ t ∈ Icc t₀ (t₀ + tf),
        ‖esTrajectory f u p ω t₀ x₀ t - lbsTrajectory f u p t₀ x₀ t‖ < D * ‖x₀‖ :=
  trajectory_approximation hu hf hp hpi (hp₃.thirdOrderCondition f) htf hLam hlbs hD

end ApproxAndStability

/-! ### 2. Global uniform exponential stability -/

/-- Overshoot factor $\alpha = \frac{\bar{\alpha} + D}{\bar{\alpha} e^{-\bar{\beta} t_f} + D}$ for
global uniform exponential stability of `(S)`. -/
def gesAlpha (barAlpha D barBeta tf : ℝ) : ℝ :=
  (barAlpha + D) / (barAlpha * Real.exp (-barBeta * tf) + D)

/-- Definitional expansion of `gesAlpha`. -/
theorem gesAlpha_def (barAlpha D barBeta tf : ℝ) :
    gesAlpha barAlpha D barBeta tf =
      (barAlpha + D) / (barAlpha * Real.exp (-barBeta * tf) + D) := rfl

/-- Decay rate $\beta = -\frac{1}{t_f} \ln(\bar{\alpha} e^{-\bar{\beta} t_f} + D)$ for global
uniform exponential stability of `(S)`. -/
def gesBeta (barAlpha D barBeta tf : ℝ) : ℝ :=
  -(1 / tf) * Real.log (barAlpha * Real.exp (-barBeta * tf) + D)

/-- Definitional expansion of `gesBeta`. -/
theorem gesBeta_def (barAlpha D barBeta tf : ℝ) :
    gesBeta barAlpha D barBeta tf =
      -(1 / tf) * Real.log (barAlpha * Real.exp (-barBeta * tf) + D) := rfl

/-- Strict lower bound `1 < gesAlpha barAlpha D barBeta tf` whenever $\bar{\alpha} \ge 1$,
$\bar{\beta} > 0$, $t_f > 0$, and $D > 0$. -/
theorem one_lt_gesAlpha {barAlpha D barBeta tf : ℝ}
    (hAlpha : 1 ≤ barAlpha) (hBeta : 0 < barBeta) (htf : 0 < tf) (hD : 0 < D) :
    1 < gesAlpha barAlpha D barBeta tf := by
  rw [gesAlpha_def]
  have hAlpha_pos : 0 < barAlpha := zero_lt_one.trans_le hAlpha
  have hden_pos : 0 < barAlpha * Real.exp (-barBeta * tf) + D := by positivity
  have hexp_lt : Real.exp (-barBeta * tf) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [one_lt_div hden_pos]
  linarith [mul_lt_mul_of_pos_left hexp_lt hAlpha_pos]

/-- Positivity `0 < gesBeta barAlpha D barBeta tf` whenever $\bar{\alpha} \ge 1$, $t_f > 0$,
$D > 0$, and $\bar{\alpha} e^{-\bar{\beta} t_f} + D < 1$. -/
theorem gesBeta_pos {barAlpha D barBeta tf : ℝ}
    (hAlpha : 1 ≤ barAlpha) (htf : 0 < tf) (hD : 0 < D)
    (hq : barAlpha * Real.exp (-barBeta * tf) + D < 1) :
    0 < gesBeta barAlpha D barBeta tf := by
  rw [gesBeta_def]
  have hAlpha_pos : 0 < barAlpha := zero_lt_one.trans_le hAlpha
  have hlog_neg := Real.log_neg (by positivity) hq
  have hinv_pos : 0 < 1 / tf := one_div_pos.mpr htf
  nlinarith

section GESProofs

variable {n l : ℕ}
  {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}

/-- Single-step contraction bound for `esTrajectory` on `[s₀, s₀ + tf]` when `(LBS)` decays
exponentially with constants `(barAlpha, barBeta)` and `ω` exceeds `omegaStar`. -/
theorem norm_esTrajectory_step_le {L barAlpha barBeta D tf ω : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hpi : AssumptionPi f u p)
    (h3 : ThirdOrderCondition f p)
    (hAlpha : 1 ≤ barAlpha) (hBeta : 0 < barBeta)
    (hlbs : ∀ (s₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) (s : ℝ), s₀ ≤ s →
      ‖lbsTrajectory f u p s₀ y₀ s‖ ≤ barAlpha * ‖y₀‖ * Real.exp (-barBeta * (s - s₀)))
    (htf : 0 < tf) (hD : 0 < D) (hω : omegaStar p L barAlpha D tf < ω)
    (s₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : s ∈ Icc s₀ (s₀ + tf)) :
    ‖esTrajectory f u p ω s₀ y₀ s‖ ≤
      (barAlpha * Real.exp (-barBeta * (s - s₀)) + D) * ‖y₀‖ := by
  have hlbs_bdd : ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      t ∈ Icc t₀ (t₀ + tf) → ‖lbsTrajectory f u p t₀ x₀ t‖ ≤ barAlpha * ‖x₀‖ :=
    fun t₀ x₀ t ht ↦ by
      have hexp : Real.exp (-barBeta * (t - t₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      exact (hlbs t₀ x₀ t ht.1).trans
        ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _))
  have herr := norm_esTrajectory_sub_lbsTrajectory_le hu hf hp hpi h3 htf hAlpha hlbs_bdd hD hω
    s₀ y₀ hs
  calc ‖esTrajectory f u p ω s₀ y₀ s‖
    _ = ‖(esTrajectory f u p ω s₀ y₀ s - lbsTrajectory f u p s₀ y₀ s) +
          lbsTrajectory f u p s₀ y₀ s‖ := by congr 1; abel
    _ ≤ D * ‖y₀‖ + barAlpha * ‖y₀‖ * Real.exp (-barBeta * (s - s₀)) :=
        (norm_add_le _ _).trans (add_le_add herr (hlbs s₀ y₀ s hs.1))
    _ = (barAlpha * Real.exp (-barBeta * (s - s₀)) + D) * ‖y₀‖ := by ring

/-- Explicit quantitative global uniform exponential stability of `(S)` with constants `gesAlpha`
and `gesBeta` for every frequency exceeding `omegaStar p L barAlpha D tf`. -/
theorem global_exponential_stability_explicit {L barAlpha barBeta D tf : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hpi : AssumptionPi f u p)
    (h3 : ThirdOrderCondition f p)
    (hAlpha : 1 ≤ barAlpha) (hBeta : 0 < barBeta)
    (hlbs : ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ), t₀ ≤ t →
      ‖lbsTrajectory f u p t₀ x₀ t‖ ≤ barAlpha * ‖x₀‖ * Real.exp (-barBeta * (t - t₀)))
    (htf : 0 < tf) (hD : 0 < D) (hq : barAlpha * Real.exp (-barBeta * tf) + D < 1)
    {ω : ℝ} (hω : omegaStar p L barAlpha D tf < ω)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t₀ ≤ t) :
    ‖esTrajectory f u p ω t₀ x₀ t‖ ≤
      gesAlpha barAlpha D barBeta tf * ‖x₀‖ *
        Real.exp (-gesBeta barAlpha D barBeta tf * (t - t₀)) := by
  have hω_pos : 0 < ω := (omegaStar_pos p L barAlpha D tf).trans hω
  have hf_ex : AssumptionFi f := ⟨L, hf⟩
  have hAlpha_pos : 0 < barAlpha := zero_lt_one.trans_le hAlpha
  set q : ℝ := barAlpha * Real.exp (-barBeta * tf) + D
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hind : ∀ m : ℕ, ‖esTrajectory f u p ω t₀ x₀ (t₀ + (m : ℝ) * tf)‖ ≤ q ^ m * ‖x₀‖ := by
    intro m; induction m with
    | zero => simp [esTrajectory_init p hu hf_ex hω_pos t₀ x₀]
    | succ m ih =>
        set tm : ℝ := t₀ + (m : ℝ) * tf
        have htm1 : t₀ + ((m + 1 : ℕ) : ℝ) * tf = tm + tf := by
          dsimp only [tm]; push_cast; ring
        rw [htm1, ← esTrajectory_trans p hu hf_ex hω_pos t₀ tm x₀ (tm + tf)]
        have hstep := norm_esTrajectory_step_le hu hf hp hpi h3 hAlpha hBeta hlbs htf hD hω
          tm (esTrajectory f u p ω t₀ x₀ tm) ⟨by linarith, le_rfl⟩
        rw [add_sub_cancel_left] at hstep
        exact hstep.trans ((mul_le_mul_of_nonneg_left ih hq_pos.le).trans_eq
          (by rw [pow_succ', mul_assoc]))
  set m : ℕ := ⌊(t - t₀) / tf⌋₊
  set tm : ℝ := t₀ + (m : ℝ) * tf
  have hm_le : (m : ℝ) ≤ (t - t₀) / tf := Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) htf.le)
  have hlt_m1 : (t - t₀) / tf < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have htm_le_t : tm ≤ t := by have := (le_div_iff₀ htf).mp hm_le; dsimp only [tm]; linarith
  have ht_le_tm_tf : t ≤ tm + tf := by
    have := (div_lt_iff₀ htf).mp hlt_m1; dsimp only [tm]; linarith
  rw [← esTrajectory_trans p hu hf_ex hω_pos t₀ tm x₀ t]
  have hstep := norm_esTrajectory_step_le hu hf hp hpi h3 hAlpha hBeta hlbs htf hD hω
    tm (esTrajectory f u p ω t₀ x₀ tm) ⟨htm_le_t, ht_le_tm_tf⟩
  have hexp_tau : Real.exp (-barBeta * (t - tm)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hfac_le : barAlpha * Real.exp (-barBeta * (t - tm)) + D ≤ barAlpha + D := by
    linarith [mul_le_mul_of_nonneg_left hexp_tau hAlpha_pos.le]
  have hqm1_le : q ^ (m + 1) ≤ Real.exp (-gesBeta barAlpha D barBeta tf * (t - t₀)) := by
    have hlog_neg : Real.log q < 0 := Real.log_neg hq_pos hq
    have hpow_eq : q ^ (m + 1) = Real.exp (Real.log q * ((m : ℝ) + 1)) := by
      rw [← Real.rpow_natCast q (m + 1), Real.rpow_def_of_pos hq_pos]; push_cast; rfl
    have harg_eq : -gesBeta barAlpha D barBeta tf * (t - t₀) =
        Real.log q * ((t - t₀) / tf) := by
      rw [gesBeta_def]; dsimp only [q]; field_simp [htf.ne']
    rw [hpow_eq, harg_eq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlt_m1.le hlog_neg.le)
  calc ‖esTrajectory f u p ω tm (esTrajectory f u p ω t₀ x₀ tm) t‖
    _ ≤ (barAlpha + D) * (q ^ m * ‖x₀‖) :=
        hstep.trans (mul_le_mul hfac_le (hind m) (norm_nonneg _) (by positivity))
    _ = gesAlpha barAlpha D barBeta tf * ‖x₀‖ * q ^ (m + 1) := by
        rw [gesAlpha_def, pow_succ']; dsimp only [q]; field_simp [hq_pos.ne']
    _ ≤ gesAlpha barAlpha D barBeta tf * ‖x₀‖ *
          Real.exp (-gesBeta barAlpha D barBeta tf * (t - t₀)) :=
        mul_le_mul_of_nonneg_left hqm1_le
          (mul_nonneg (zero_le_one.trans (one_lt_gesAlpha hAlpha hBeta htf hD).le)
            (norm_nonneg _))

/-- Global uniform exponential stability of `(S)` inferred from global uniform exponential
stability of the associated Lie-bracket system `(LBS)`. -/
theorem global_exponential_stability {barAlpha barBeta : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hpi : AssumptionPi f u p)
    (h3 : ThirdOrderCondition f p)
    (hAlpha : 1 ≤ barAlpha) (hBeta : 0 < barBeta)
    (hlbs : ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ), t₀ ≤ t →
      ‖lbsTrajectory f u p t₀ x₀ t‖ ≤ barAlpha * ‖x₀‖ * Real.exp (-barBeta * (t - t₀))) :
    ∃ ωStar > 0, ∃ α ≥ 1, ∃ β > 0, ∀ ω > ωStar,
      ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ), t₀ ≤ t →
        ‖esTrajectory f u p ω t₀ x₀ t‖ ≤ α * ‖x₀‖ * Real.exp (-β * (t - t₀)) := by
  rw [assumptionFi_def] at hf; obtain ⟨L, hfL⟩ := hf
  have hAlpha_pos : 0 < barAlpha := zero_lt_one.trans_le hAlpha
  have hlog_nn : 0 ≤ Real.log (2 * barAlpha) := Real.log_nonneg (by linarith)
  set tf : ℝ := (Real.log (2 * barAlpha) + 1) / barBeta
  have htf : 0 < tf := div_pos (by linarith) hBeta
  have hexp_lt : barAlpha * Real.exp (-barBeta * tf) < 1 := by
    have hbtf : -barBeta * tf = -(Real.log (2 * barAlpha) + 1) := by
      dsimp only [tf]; field_simp [hBeta.ne']
    have hexp1 : Real.exp (-barBeta * tf) < (2 * barAlpha)⁻¹ := by
      have hlt_log : -(Real.log (2 * barAlpha) + 1) < -Real.log (2 * barAlpha) := by linarith
      rw [hbtf]
      exact (Real.exp_lt_exp.mpr hlt_log).trans_eq
        (by rw [Real.exp_neg, Real.exp_log (by positivity)])
    exact (mul_lt_mul_of_pos_left hexp1 hAlpha_pos).trans
      ((by field_simp [hAlpha_pos.ne'] : barAlpha * (2 * barAlpha)⁻¹ = 1 / 2).trans_lt
        (by norm_num))
  set D : ℝ := (1 - barAlpha * Real.exp (-barBeta * tf)) / 2
  have hD : 0 < D := by dsimp only [D]; linarith
  have hq : barAlpha * Real.exp (-barBeta * tf) + D < 1 := by dsimp only [D]; linarith
  exact ⟨omegaStar p L barAlpha D tf, omegaStar_pos p L barAlpha D tf,
    gesAlpha barAlpha D barBeta tf, (one_lt_gesAlpha hAlpha hBeta htf hD).le,
    gesBeta barAlpha D barBeta tf, gesBeta_pos hAlpha htf hD hq,
    fun ω hω t₀ x₀ t ht ↦
      global_exponential_stability_explicit hu hfL hp hpi h3 hAlpha hBeta hlbs htf hD hq hω
        t₀ x₀ ht⟩

/-- Global uniform exponential stability of `(S)` under `HasSubQuadraticTriplePowers p`. -/
theorem global_exponential_stability_subQuadratic {barAlpha barBeta : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFi f)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hpi : AssumptionPi f u p)
    (hp₃ : HasSubQuadraticTriplePowers p)
    (hAlpha : 1 ≤ barAlpha) (hBeta : 0 < barBeta)
    (hlbs : ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ), t₀ ≤ t →
      ‖lbsTrajectory f u p t₀ x₀ t‖ ≤ barAlpha * ‖x₀‖ * Real.exp (-barBeta * (t - t₀))) :
    ∃ ωStar > 0, ∃ α ≥ 1, ∃ β > 0, ∀ ω > ωStar,
      ∀ (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ), t₀ ≤ t →
        ‖esTrajectory f u p ω t₀ x₀ t‖ ≤ α * ‖x₀‖ * Real.exp (-β * (t - t₀)) :=
  global_exponential_stability hu hf hp hpi (hp₃.thirdOrderCondition f) hAlpha hBeta hlbs

end GESProofs

end

end Papers.arxiv_2409_03871
