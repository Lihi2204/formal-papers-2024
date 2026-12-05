module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Cirelli, Pablo Groisman, Ruojun
   Huang, Hernán Vivas, "Scaling Limit of the Kuramoto Model on Random Geometric Graphs",
   arXiv:2402.15311, https://arxiv.org/abs/2402.15311, DOI: https://doi.org/10.1137/24m1641518.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15311.DiscretizationTail
public import Papers.arxiv_2402_15311.IntegralLipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Convergence of the Microscopic Kuramoto Model on Torus RGGs to the Nonlocal Integral Equation

Formalizes Section 3 of `arXiv:2402.15311`:
1. Deterministic discrete-vs-integral Gronwall / maximum-principle comparison estimate
   (`deterministic_kuramoto_sub_integralSol_le`, `main_black.tex`, lines 1113--1182): whenever the
   spatial discretization error is uniformly bounded by `B_bound` on `[0, T]`, the initial error is
   bounded by `U0_bound`, `L * ε ≤ 1 / 20`, and `T * B_bound + U0_bound < δ < 3 / 4`, the discrete
   Kuramoto trajectory stays within `δ` of `integralSol` on `[0, T]`.
2. Non-asymptotic finite-$n$ concentration bound (`kuramoto_sub_integralSol_nonasymp_bound`,
line 1198): combines the uniform spatial/time Lipschitz bounds for
   `integralSol` (`IntegralLipschitz.lean`) with the uniform discretization tail bound
   `rggDiscretizationErr_sup_tail_bound` (`DiscretizationTail.lean`) and the deterministic
   comparison estimate, yielding constants `C₁, C₂ > 0` uniform across `δ ∈ (0, 1)`, `n : ℕ`, and
   `ε ∈ (0, ε₀)`.
3. Almost-sure convergence (`kuramoto_tendsto_integralSol_ae`, lines
   956--965 & 1200--1210): under `IsScalingRegime d ε` and summable initial-data tail
   probabilities, `sup_{t ∈ [0, T], i} |u^n(t, i) - u^{I, ε}(t, x_i)| → 0` almost surely.

## Main declarations

- `kuramoto_sub_integralSol_nonasymp_bound`: uniform-in-`δ` non-asymptotic finite-$n$ tail bound.
- `kuramoto_tendsto_integralSol_ae`: almost-sure convergence of the discrete Kuramoto model on
  the torus random geometric graph to `integralSol`.

## Source correspondence (`main_black.tex`)

- Lines 956--965, 1200--1210: `kuramoto_tendsto_integralSol_ae`.
- Lines 1113--1182: `deterministic_kuramoto_sub_integralSol_le`.
- Lines 1183--1198: `kuramoto_sub_integralSol_nonasymp_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2402_15311

/-! ### Deterministic discrete-vs-integral comparison (`main_black.tex`, lines 1113--1182) -/

section DeterministicComparison

private noncomputable def sinSecant (α β : ℝ) : ℝ :=
  if α = β then Real.cos β else (Real.sin α - Real.sin β) / (α - β)

private lemma sin_sub_sin_eq_sinSecant_mul (α β : ℝ) :
    Real.sin α - Real.sin β = sinSecant α β * (α - β) := by
  dsimp only [sinSecant]
  split_ifs with h
  · simp [h]
  · exact (div_mul_cancel₀ _ (sub_ne_zero.mpr h)).symm

private lemma sinSecant_nonneg {α β : ℝ} (hα : |α| ≤ Real.pi / 2) (hβ : |β| ≤ Real.pi / 2) :
    0 ≤ sinSecant α β := by
  dsimp only [sinSecant]
  split_ifs with h
  · exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [(abs_le.mp hβ).1], by linarith [(abs_le.mp hβ).2]⟩
  · rcases lt_or_gt_of_ne h with hab | hba
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hab
        Real.continuous_sin.continuousOn (fun r _ ↦ Real.hasDerivAt_sin r)
      have hslope : (Real.sin α - Real.sin β) / (α - β) = Real.cos ξ := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub, hξ_eq]
      rw [hslope]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [(abs_le.mp hα).1, hξ_mem.1],
         by linarith [(abs_le.mp hβ).2, hξ_mem.2]⟩
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hba
        Real.continuous_sin.continuousOn (fun r _ ↦ Real.hasDerivAt_sin r)
      rw [← hξ_eq]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [(abs_le.mp hβ).1, hξ_mem.1],
         by linarith [(abs_le.mp hα).2, hξ_mem.2]⟩

private lemma deterministic_kuramoto_sub_integralSol_le {n d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {T ε L : ℝ} (hT : 0 < T) (hε : 0 < ε) (hL : 0 ≤ L)
    (hLip : ∀ t ∈ Set.Icc 0 T, LipschitzWith ⟨L, hL⟩ (integralSol d K ε u₀ t))
    (hLε : L * ε ≤ 1 / 20)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 (3 / 4 : ℝ))
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (h_dist_ne : ∀ i j : Fin n, dist (torusQuot d (x i)) (torusQuot d (x j)) ≠ ε)
    {u₀_vec : Fin n → ℝ} {B_bound U0_bound : ℝ} (hB_nn : 0 ≤ B_bound)
    (hB : ∀ i : Fin n, ∀ t ∈ Set.Icc 0 T,
      |rggDiscretizationErr d K ε x (integralSol d K ε u₀ t) i| ≤ B_bound)
    (hU0 : ∀ i : Fin n, |u₀_vec i - u₀ (x i)| ≤ U0_bound)
    (h_small : T * B_bound + U0_bound < δ) :
    ∀ t ∈ Set.Icc 0 T, ∀ i : Fin n,
      |kuramotoSol (rggWeight K ε x) u₀_vec t i - integralSol d K ε u₀ t (x i)| ≤ δ := by
  let uI : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := integralSol d K ε u₀
  let uK : ℝ → Fin n → ℝ := kuramotoSol (rggWeight K ε x) u₀_vec
  let e : ℝ → Fin n → ℝ := fun t i ↦ uK t i - uI t (x i)
  have he0_le : ∀ i : Fin n, |e 0 i| ≤ U0_bound := fun i ↦ by
    simpa [e, uK, uI, kuramotoSol_zero, integralSol_zero] using hU0 i
  have he0_lt : ∀ i : Fin n, |e 0 i| < δ := fun i ↦
    (he0_le i).trans_lt (by nlinarith [hT.le, hB_nn])
  have he_cont : ∀ i : Fin n, ContinuousOn (fun t ↦ e t i) (Set.Ici 0) := by
    intro i
    have huK_cont : Continuous fun t ↦ uK t i :=
      (continuous_pi_iff.mp (continuous_kuramotoSol (rggWeight K ε x) u₀_vec)) i
    have huI_cont : ContinuousOn (fun t ↦ uI t (x i)) (Set.Ici 0) :=
      (continuous_uncurry_integralSol hK hε hu₀_per hu₀_c1).comp
        (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨ht, trivial⟩
    exact huK_cont.continuousOn.sub huI_cont
  by_contra hneg
  push Not at hneg
  rcases hneg with ⟨t₀, ht₀, i₀, hi₀⟩
  let E_bad : Set ℝ := {t ∈ Set.Icc 0 T | ∃ i : Fin n, δ < |e t i|}
  have hE_ne : E_bad.Nonempty := ⟨t₀, ht₀, i₀, hi₀⟩
  have hE_bdd : BddBelow E_bad := ⟨0, fun _ ht ↦ ht.1.1⟩
  let τ : ℝ := sInf E_bad
  have hτ_ge0 : 0 ≤ τ := le_csInf hE_ne fun _ ht ↦ ht.1.1
  have hτ_le_T : τ ≤ T := (csInf_le hE_bdd ⟨ht₀, i₀, hi₀⟩).trans ht₀.2
  have he_Ico : ∀ t ∈ Set.Ico 0 τ, ∀ i : Fin n, |e t i| ≤ δ := by
    intro t ht i
    by_contra hgt; push Not at hgt
    exact not_le_of_gt ht.2 (csInf_le hE_bdd ⟨⟨ht.1, ht.2.le.trans hτ_le_T⟩, i, hgt⟩)
  choose seq hseq_mem hseq_lt using fun m : ℕ ↦
    exists_lt_of_csInf_lt hE_ne
      (lt_add_of_pos_right τ (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
  have hseq_tendsto : Tendsto seq atTop (𝓝 τ) := by
    have hupper := (tendsto_const_nhds (x := τ)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hupper
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun m ↦ csInf_le hE_bdd (hseq_mem m)) (fun m ↦ (hseq_lt m).le)
  choose idx hidx using fun m : ℕ ↦ (hseq_mem m).2
  obtain ⟨i_star, hi_star_inf⟩ := Finite.exists_infinite_fiber idx
  have hfreq : ∃ᶠ m : ℕ in atTop, idx m = i_star := by
    rw [Filter.frequently_atTop]; intro N
    obtain ⟨m, hm_mem, hm_gt⟩ := (Set.infinite_coe_iff.mp hi_star_inf).exists_gt N
    exact ⟨m, hm_gt.le, hm_mem⟩
  have he_star_ge : δ ≤ |e τ i_star| := by
    have hcont_star : Tendsto (fun m ↦ |e (seq m) i_star|) atTop (𝓝 |e τ i_star|) :=
      ((he_cont i_star).norm τ hτ_ge0).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hseq_tendsto, Eventually.of_forall fun m ↦ (hseq_mem m).1.1⟩)
    refine ge_of_tendsto_of_frequently hcont_star (hfreq.mono fun m hm ↦ ?_)
    have hlt := hidx m; rw [hm] at hlt; exact hlt.le
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_ge0 fun h ↦ by
    have h0_star := he0_lt i_star; rw [h] at h0_star; linarith
  have he_tau : ∀ i : Fin n, |e τ i| ≤ δ := fun i ↦ by
    have hne_bot : (𝓝[Set.Ico 0 τ] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ico hτ_pos.ne]; exact ⟨hτ_pos.le, le_rfl⟩)
    have hsub : Set.Ico 0 τ ⊆ Set.Ici 0 := fun _ ht ↦ ht.1
    exact le_of_tendsto (((he_cont i).norm τ hτ_ge0).mono hsub)
      (eventually_mem_nhdsWithin.mono fun t ht ↦ he_Ico t ht i)
  have he_Icc : ∀ t ∈ Set.Icc 0 τ, ∀ i : Fin n, |e t i| ≤ δ := fun t ht i ↦
    (eq_or_lt_of_le ht.2).elim (fun h ↦ h ▸ he_tau i) (fun hlt ↦ he_Ico t ⟨ht.1, hlt⟩ i)
  let m : Fin n → Fin n → Fin d → ℤ := fun i j ℓ ↦ round ((x i ℓ - x j ℓ) / (2 * Real.pi))
  let shift : Fin n → Fin n → ℝ := fun i j ↦
    2 * Real.pi * ∑ ℓ : Fin d, (k ℓ : ℝ) * (m i j ℓ : ℝ)
  have hcopy_eq : ∀ i j : Fin n, closestCopy (x i) (x j) = x j + periodShift (m i j) := fun i j ↦ by
    ext ℓ; simp [closestCopy_apply, periodShift_apply, m]
  have huI_copy : ∀ {t : ℝ}, 0 ≤ t → ∀ i j : Fin n,
      uI t (closestCopy (x i) (x j)) = uI t (x j) + shift i j := fun ht i j ↦ by
    rw [hcopy_eq i j]
    exact (isPseudoPeriodicWith_integralSol hK hε hu₀_per hu₀_c1 ht).apply_add_periodShift
      (x j) (m i j)
  have hsin_shift : ∀ (t : ℝ) (i j : Fin n),
      Real.sin ((uK t j + shift i j) - uK t i) = Real.sin (uK t j - uK t i) := fun t i j ↦ by
    have hrew : (uK t j + shift i j) - uK t i =
        (uK t j - uK t i) + ((∑ ℓ : Fin d, k ℓ * m i j ℓ : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [shift]; push_cast; ring
    rw [hrew, Real.sin_add_int_mul_two_pi]
  let ψ : ℝ → Fin n → Fin n → ℝ := fun t i j ↦
    sinSecant ((uK t j + shift i j) - uK t i) (uI t (closestCopy (x i) (x j)) - uI t (x i))
  have hψ_nonneg : ∀ t ∈ Set.Icc 0 τ, ∀ i : Fin n, ∀ j ∈ rggNeighbors ε x i, 0 ≤ ψ t i j := by
    intro t ht i j hj
    have htT : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.trans hτ_le_T⟩
    have hnorm_copy : ‖closestCopy (x i) (x j) - x i‖ ≤ ε := by
      rw [norm_sub_rev, norm_sub_closestCopy_eq_dist]; exact (mem_rggNeighbors_iff.mp hj).2.le
    have hβ_abs : |uI t (closestCopy (x i) (x j)) - uI t (x i)| ≤ 1 / 20 := by
      have hlip_j : |uI t (closestCopy (x i) (x j)) - uI t (x i)| ≤
          L * ‖closestCopy (x i) (x j) - x i‖ := by
        have h1 := (hLip t htT).dist_le_mul (closestCopy (x i) (x j)) (x i)
        exact h1
      exact hlip_j.trans ((mul_le_mul_of_nonneg_left hnorm_copy hL).trans hLε)
    have hdiff_eq : ((uK t j + shift i j) - uK t i) -
        (uI t (closestCopy (x i) (x j)) - uI t (x i)) = e t j - e t i := by
      rw [huI_copy ht.1 i j]; dsimp only [e]; ring
    have hα_abs : |(uK t j + shift i j) - uK t i| ≤ Real.pi / 2 := by
      have htr := abs_add_le (uI t (closestCopy (x i) (x j)) - uI t (x i)) (e t j - e t i)
      have hsum_eq : (uI t (closestCopy (x i) (x j)) - uI t (x i)) + (e t j - e t i) =
          (uK t j + shift i j) - uK t i := by rw [← hdiff_eq]; ring
      rw [hsum_eq] at htr
      have h2 : |e t j - e t i| ≤ 2 * δ :=
        (abs_sub _ _).trans (by linarith [he_Icc t ht j, he_Icc t ht i])
      have hδ_lt : δ < 3 / 4 := hδ.2
      linarith [Real.pi_gt_d2]
    exact sinSecant_nonneg hα_abs (hβ_abs.trans (by linarith [Real.pi_gt_d2]))
  let a : ℝ → Fin n → Fin n → ℝ := fun t i j ↦
    if j ∈ rggNeighbors ε x i ∧ 0 < rggDegree ε x i then
      (ε ^ 2 * (rggDegree ε x i : ℝ))⁻¹ *
        K (ε⁻¹ • (closestCopy (x i) (x j) - x i)) * ψ t i j
    else 0
  have ha_nonneg : ∀ t ∈ Set.Icc 0 τ, ∀ i j : Fin n, 0 ≤ a t i j := fun t ht i j ↦ by
    dsimp only [a]; split_ifs with hcond
    · have hdeg_pos : (0 : ℝ) < rggDegree ε x i := Nat.cast_pos.mpr hcond.2
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) (hK.nonneg _))
        (hψ_nonneg t ht i j hcond.1)
    · exact le_rfl
  have h_ode_id : ∀ t ∈ Set.Icc 0 τ, ∀ i : Fin n,
      kuramotoField (rggWeight K ε x) (uK t) i - nonlocalSinOp d K ε (uI t) (x i) =
        (∑ j : Fin n, a t i j * (e t j - e t i)) + rggDiscretizationErr d K ε x (uI t) i := by
    intro t ht i
    have hsplit : kuramotoField (rggWeight K ε x) (uK t) i - nonlocalSinOp d K ε (uI t) (x i) =
        (kuramotoField (rggWeight K ε x) (uK t) i -
          kuramotoField (rggWeight K ε x) (fun j ↦ uI t (x j)) i) +
        rggDiscretizationErr d K ε x (uI t) i := by
      rw [rggDiscretizationErr_def, nonlocalSinOp_apply]; ring
    rw [hsplit]; congr 1
    rw [kuramotoField_rggWeight_eq_of_dist_ne hK hε x (uK t) i (h_dist_ne i),
      kuramotoField_rggWeight_eq_of_dist_ne hK hε x (fun j ↦ uI t (x j)) i (h_dist_ne i)]
    by_cases hdeg : rggDegree ε x i = 0
    · simp [Finset.card_eq_zero.mp hdeg, a, hdeg]
    · have hdeg_pos : 0 < rggDegree ε x i := Nat.pos_of_ne_zero hdeg
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]; symm
      rw [← Finset.sum_subset (Finset.subset_univ (rggNeighbors ε x i))]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hcond : j ∈ rggNeighbors ε x i ∧ 0 < rggDegree ε x i := ⟨hj, hdeg_pos⟩
        dsimp only [a]
        simp only [hcond, and_self, ite_true]
        rw [← hsin_shift t i j,
          ← (isPseudoPeriodicWith_integralSol hK hε hu₀_per hu₀_c1 ht.1).sin_sub_closestCopy
            (x i) (x j),
          ← sub_mul, sin_sub_sin_eq_sinSecant_mul]
        have hdiff_eq : ((uK t j + shift i j) - uK t i) -
            (uI t (closestCopy (x i) (x j)) - uI t (x i)) = e t j - e t i := by
          rw [huI_copy ht.1 i j]; dsimp only [e]; ring
        rw [hdiff_eq]; dsimp only [ψ]; ring
      · intro j _ hj_not
        dsimp only [a]
        simp only [hj_not, false_and, ↓reduceIte, zero_mul]
  have hcomp_bound : ∀ η > 0, ∀ t ∈ Set.Icc 0 τ, ∀ i : Fin n,
      |e t i| ≤ (B_bound + η) * t + U0_bound := by
    intro η hη
    let u_bar : ℝ → Fin n → ℝ := fun t _ ↦ (B_bound + η) * t + U0_bound
    let u_bar' : ℝ → Fin n → ℝ := fun _ _ ↦ B_bound + η
    have hu_cont : ∀ i : Fin n, ContinuousOn (fun t ↦ u_bar t i) (Set.Icc 0 τ) := fun _ ↦
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
    have hu_deriv : ∀ t ∈ Set.Ico 0 τ, ∀ i : Fin n,
        HasDerivWithinAt (fun s ↦ u_bar s i) (u_bar' t i) (Set.Icc 0 τ) t := by
      intro t _ _
      have hd : HasDerivAt (fun s : ℝ ↦ (B_bound + η) * s + U0_bound) (B_bound + η) t := by
        simpa using ((hasDerivAt_id t).const_mul (B_bound + η)).add_const U0_bound
      exact hd.hasDerivWithinAt
    have he_deriv : ∀ t ∈ Set.Ico 0 τ, ∀ i : Fin n,
        HasDerivWithinAt (fun s ↦ e s i)
          (kuramotoField (rggWeight K ε x) (uK t) i - nonlocalSinOp d K ε (uI t) (x i))
          (Set.Icc 0 τ) t := fun t ht i ↦ by
      have h1 : HasDerivWithinAt (fun s ↦ uK s i)
          (kuramotoField (rggWeight K ε x) (uK t) i) (Set.Icc 0 τ) t := by
        simpa [kuramotoField_apply, uK] using
          (hasDerivAt_kuramotoSol (rggWeight K ε x) u₀_vec t i).hasDerivWithinAt
      exact h1.sub
        ((hasDerivWithinAt_integralSol hK hε hu₀_per hu₀_c1 ht.1 (x i)).mono
          Set.Icc_subset_Ici_self)
    have h_pos : ∀ t ∈ Set.Icc 0 τ, ∀ i : Fin n, e t i ≤ u_bar t i := by
      refine discrete_comparison_principle hτ_pos.le ha_nonneg hu_cont
        (fun i ↦ (he_cont i).mono Set.Icc_subset_Ici_self) hu_deriv he_deriv ?_ ?_
      · intro t ht i
        rw [h_ode_id t (Set.Ico_subset_Icc_self ht) i,
          show ∑ j : Fin n, a t i j * (u_bar t j - u_bar t i) = 0 by simp [u_bar]]
        have herr_le := (le_abs_self _).trans (hB i t ⟨ht.1, ht.2.le.trans hτ_le_T⟩)
        dsimp only [u_bar']; linarith
      · intro i; dsimp only [u_bar]; rw [mul_zero, zero_add]
        exact (le_abs_self _).trans (he0_le i)
    have h_neg : ∀ t ∈ Set.Icc 0 τ, ∀ i : Fin n, -e t i ≤ u_bar t i := by
      refine discrete_comparison_principle hτ_pos.le ha_nonneg hu_cont
        (fun i ↦ ((he_cont i).mono Set.Icc_subset_Ici_self).neg) hu_deriv
        (fun t ht i ↦ (he_deriv t ht i).neg) ?_ ?_
      · intro t ht i
        rw [h_ode_id t (Set.Ico_subset_Icc_self ht) i,
          show ∑ j : Fin n, a t i j * (u_bar t j - u_bar t i) = 0 by simp [u_bar]]
        have hsum_neg : ∑ j : Fin n, a t i j * (-e t j - -e t i) =
            -(∑ j : Fin n, a t i j * (e t j - e t i)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_neg]
        have herr_le := (neg_le_abs _).trans (hB i t ⟨ht.1, ht.2.le.trans hτ_le_T⟩)
        dsimp only [u_bar']; linarith
      · intro i; dsimp only [u_bar]; rw [mul_zero, zero_add]
        exact (neg_le_abs _).trans (he0_le i)
    exact fun t ht i ↦ abs_le.mpr ⟨by linarith [h_neg t ht i], h_pos t ht i⟩
  have h_tau_le : |e τ i_star| ≤ B_bound * τ + U0_bound := by
    refine le_of_forall_pos_le_add fun r hr ↦ ?_
    have h := hcomp_bound (r / τ) (div_pos hr hτ_pos) τ ⟨hτ_pos.le, le_rfl⟩ i_star
    have hrew : (B_bound + r / τ) * τ + U0_bound = B_bound * τ + U0_bound + r := by
      field_simp [hτ_pos.ne']; ring
    linarith
  have h_tau_lt : |e τ i_star| < δ := by
    have h1 : B_bound * τ + U0_bound ≤ B_bound * T + U0_bound := by gcongr
    linarith [mul_comm B_bound T]
  linarith

end DeterministicComparison

/-! ### Uniform finite-$n$ concentration bound -/

section NonasymptoticBound

/-- **Non-asymptotic finite-$n$ concentration bound** (`\label{summable}`, `main_black.tex`,
line 1198): for `d ≥ 1`, bounded interaction kernel `K`, pseudo-periodic initial datum
`u₀ ∈ C^1(ℝ^d)`, and finite horizon `T > 0`, there exist `ε₀ ∈ (0, 1)` and constants `C₁, C₂ > 0`
(uniform across `δ ∈ (0, 1)`, `n : ℕ`, `ε ∈ (0, ε₀)`, and `u0n`) bounding the uniform space-time
deviation probability over `[0, T] × Fin n`. -/
theorem kuramoto_sub_integralSol_nonasymp_bound {d : ℕ} (hd : 1 ≤ d)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {M : ℝ} (hM : 1 ≤ M) (hMK : ∀ z, |K z| ≤ M)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {T : ℝ} (hT : 0 < T) :
    ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
      ∀ {n : ℕ},
      ∀ {ε : ℝ}, ε ∈ Set.Ioo 0 ε₀ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)},
        iIndepFun X P →
        (∀ i : Fin n, Measure.map (X i) P = uniformTorusBoxMeasure d) →
        ∀ u0n : Ω → Fin n → ℝ,
          P.real {ω | ∃ (i : Fin n) (t : Set.Icc 0 T),
            δ < |kuramotoSol (rggWeight K ε (fun j ↦ X j ω)) (u0n ω) t.1 i -
              integralSol d K ε u₀ t.1 (X i ω)|} ≤
          C₁ * (n : ℝ) ^ 3 *
            (Real.exp (-C₂ * ε ^ (d + 2) * (n : ℝ) * δ ^ 2) +
              Real.exp (-C₂ * ε ^ d * (n : ℝ))) +
          2 * P.real {ω | ∃ i : Fin n, δ / 4 < |u0n ω i - u₀ (X i ω)|} := by
  obtain ⟨ε_lip, hε_lip_pos, C_T, hCT_nn, hLip_CT⟩ :=
    exists_uniform_lipschitz_integralSol hK hu₀_per hu₀_c1 hT
  let L : ℝ := max C_T 1
  have hL_ge1 : 1 ≤ L := le_max_right _ _
  have hL_nn : 0 ≤ L := zero_le_one.trans hL_ge1
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
  let ε₀ : ℝ := min (min ε_lip (1 / (20 * L))) (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min hε_lip_pos (by positivity)) (by norm_num)
  have hε₀_lt1 : ε₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hLip_unif : ∀ {ε : ℝ}, ε ∈ Set.Ioo 0 ε₀ → ∀ t ∈ Set.Icc 0 T,
      LipschitzWith ⟨L, hL_nn⟩ (integralSol d K ε u₀ t) := fun {ε} hε t ht ↦
    (hLip_CT ε ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩ t ht).weaken
      (le_max_left C_T 1)
  have hLε_unif : ∀ {ε : ℝ}, ε ∈ Set.Ioo 0 ε₀ → L * ε ≤ 1 / 20 := fun {ε} hε ↦ by
    have hε_le : ε ≤ 1 / (20 * L) :=
      hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left hε_le hL_nn).trans_eq (by field_simp [hL_pos.ne'])
  obtain ⟨C_err, C_exp, hC_err_pos, hC_exp_pos, h_tail⟩ :=
    rggDiscretizationErr_sup_tail_bound hd hT hK hM hMK hL_ge1
  let C₂ : ℝ := min (C_exp / (16 * T ^ 2)) C_exp
  have hC₂_pos : 0 < C₂ := lt_min (div_pos hC_exp_pos (by positivity)) hC_exp_pos
  refine ⟨ε₀, ⟨hε₀_pos, hε₀_lt1⟩, C_err, C₂, hC_err_pos, hC₂_pos, ?_⟩
  intro δ hδ n ε hε Ω _ P X h_indep h_law u0n
  cases n with
  | zero =>
    have hE : {ω : Ω | ∃ (i : Fin 0) (t : Set.Icc 0 T),
        δ < |kuramotoSol (rggWeight K ε (fun j ↦ X j ω)) (u0n ω) t.1 i -
          integralSol d K ε u₀ t.1 (X i ω)|} = ∅ := by ext ω; simp
    rw [hE, measureReal_empty]
    simp only [Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul, zero_add]
    exact mul_nonneg (by norm_num) measureReal_nonneg
  | succ n =>
    have : Nonempty (Fin (n + 1)) := ⟨0⟩
    have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
    have hδ'_pos : 0 < δ / (4 * T) := div_pos hδ.1 (by positivity)
    have hδ_stop : (3 / 4 : ℝ) * δ ∈ Set.Ioo 0 (3 / 4 : ℝ) :=
      ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    let E_bad : Set Ω :=
      {ω | ∃ (i : Fin (n + 1)) (t : Set.Icc 0 T),
        δ < |kuramotoSol (rggWeight K ε (fun j ↦ X j ω)) (u0n ω) t.1 i -
          integralSol d K ε u₀ t.1 (X i ω)|}
    let E_err : Set Ω :=
      {ω | ∃ (i : Fin (n + 1)) (t : Set.Icc 0 T),
        δ / (4 * T) ≤
          |rggDiscretizationErr d K ε (fun j ↦ X j ω) (integralSol d K ε u₀ t.1) i|}
    let E_init : Set Ω := {ω | ∃ i : Fin (n + 1), δ / 4 < |u0n ω i - u₀ (X i ω)|}
    let E_coll : Set Ω :=
      {ω | ¬ ∀ i j : Fin (n + 1), dist (torusQuot d (X i ω)) (torusQuot d (X j ω)) ≠ ε}
    have hsub_union : E_bad ⊆ E_err ∪ E_init ∪ E_coll := by
      intro ω hω_bad
      by_cases hω_coll : ω ∈ E_coll
      · exact Or.inr hω_coll
      by_cases hω_init : ω ∈ E_init
      · exact Or.inl (Or.inr hω_init)
      by_cases hω_err : ω ∈ E_err
      · exact Or.inl (Or.inl hω_err)
      exfalso
      have h_dist_ne : ∀ i j : Fin (n + 1),
          dist (torusQuot d (X i ω)) (torusQuot d (X j ω)) ≠ ε := by
        simpa [E_coll] using hω_coll
      have h_init_le : ∀ i : Fin (n + 1), |u0n ω i - u₀ (X i ω)| ≤ δ / 4 := fun i ↦ by
        by_contra hgt; push Not at hgt; exact hω_init ⟨i, hgt⟩
      have h_err_le : ∀ i : Fin (n + 1), ∀ t ∈ Set.Icc 0 T,
          |rggDiscretizationErr d K ε (fun j ↦ X j ω) (integralSol d K ε u₀ t) i| ≤
            δ / (4 * T) :=
        fun i t ht ↦ by by_contra hgt; push Not at hgt; exact hω_err ⟨i, ⟨t, ht⟩, hgt.le⟩
      have h_small : T * (δ / (4 * T)) + δ / 4 < (3 / 4 : ℝ) * δ := by
        have hmul : T * (δ / (4 * T)) = δ / 4 := by field_simp [hT.ne']
        linarith [hδ.1]
      have h_det := deterministic_kuramoto_sub_integralSol_le hK hu₀_per hu₀_c1
        hT hε.1 hL_nn (hLip_unif hε) (hLε_unif hε) hδ_stop h_dist_ne
        hδ'_pos.le h_err_le h_init_le h_small
      rcases hω_bad with ⟨i, ⟨t, ht⟩, hgt⟩
      linarith [h_det t ht i, hδ.1]
    have hP_coll : P E_coll = 0 := ae_iff.mp (ae_dist_torusQuot_ne hd hε.1 h_indep h_law)
    have hP_le : P E_bad ≤ P E_err + P E_init := by
      calc
        P E_bad ≤ P (E_err ∪ E_init ∪ E_coll) := measure_mono hsub_union
        _ ≤ P (E_err ∪ E_init) + P E_coll := measure_union_le _ _
        _ ≤ P E_err + P E_init + P E_coll := add_le_add_left (measure_union_le _ _) _
        _ = P E_err + P E_init := by rw [hP_coll, add_zero]
    have hPreal_le : P.real E_bad ≤ P.real E_err + 2 * P.real E_init := by
      have h1 : P.real E_bad ≤ P.real E_err + P.real E_init := by
        rw [measureReal_def, measureReal_def, measureReal_def,
          ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩) hP_le
      linarith [measureReal_nonneg (μ := P) (s := E_init)]
    have hε0 : 0 ≤ ε := hε.1.le
    have hexp1_le :
        Real.exp (-C_exp * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * (δ / (4 * T)) ^ 2) ≤
          Real.exp (-C₂ * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hC₂_le : C₂ ≤ C_exp / (16 * T ^ 2) := min_le_left _ _
      have h1 : C₂ * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2 ≤
          (C_exp / (16 * T ^ 2)) * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2 := by gcongr
      have h2 : (C_exp / (16 * T ^ 2)) * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2 =
          C_exp * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * (δ / (4 * T)) ^ 2 := by
        field_simp [hT.ne']; ring
      linarith
    have hexp2_le :
        Real.exp (-C_exp * ε ^ d * ((n + 1 : ℕ) : ℝ)) ≤
          Real.exp (-C₂ * ε ^ d * ((n + 1 : ℕ) : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hC₂_le : C₂ ≤ C_exp := min_le_right _ _
      have h1 : C₂ * ε ^ d * ((n + 1 : ℕ) : ℝ) ≤ C_exp * ε ^ d * ((n + 1 : ℕ) : ℝ) := by gcongr
      linarith
    have h_tail_raw := h_tail ⟨hε.1, hε.2.trans hε₀_lt1⟩ hδ'_pos
      (fun t ht ↦ isPseudoPeriodicWith_integralSol hK hε.1 hu₀_per hu₀_c1 ht.1)
      (fun t ht ↦ hLip_unif hε t ht)
      (fun t₁ ht₁ t₂ ht₂ y ↦
        abs_integralSol_sub_le hK hε.1 hu₀_per hu₀_c1 hL_nn (hLip_unif hε) ht₁ ht₂ y)
      h_indep h_law
    have htail_bound :
        P.real E_err ≤ C_err * ((n + 1 : ℕ) : ℝ) ^ 3 *
          (Real.exp (-C₂ * ε ^ (d + 2) * ((n + 1 : ℕ) : ℝ) * δ ^ 2) +
            Real.exp (-C₂ * ε ^ d * ((n + 1 : ℕ) : ℝ))) :=
      h_tail_raw.trans (by gcongr)
    linarith

end NonasymptoticBound

/-! ### Almost-sure convergence on `[0, T] × V_n` -/

section AlmostSureConvergence

/-- **Almost-sure microscopic-to-integral convergence** (`\label{ppn:kur-to-int}`,
`main_black.tex`, lines 956--965 & 1200--1210): for `d ≥ 1`, bounded interaction kernel `K`,
pseudo-periodic initial datum `u₀ ∈ C^1(ℝ^d)`, finite horizon `T > 0`, scaling regime
`IsScalingRegime d ε`, i.i.d. uniform torus point clouds `X n`, and initial conditions `u0n n`
whose sup-norm tail probabilities `P {ω | ∃ i, δ < |u0n n ω i - u₀ (X n i ω)|}` are summable in
`n` for every `δ > 0`, the discrete Kuramoto trajectories `kuramotoSol` converge almost surely
to `integralSol` uniformly on `[0, T] × Fin n`. -/
theorem kuramoto_tendsto_integralSol_ae {d : ℕ} (hd : 1 ≤ d)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {M : ℝ} (hM : 1 ≤ M) (hMK : ∀ z, |K z| ≤ M)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {T : ℝ} (hT : 0 < T)
    {ε : ℕ → ℝ} (hε_reg : IsScalingRegime d ε)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : (n : ℕ) → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : ∀ n, iIndepFun (X n) P)
    (h_law : ∀ n (i : Fin n), Measure.map (X n i) P = uniformTorusBoxMeasure d)
    {u0n : (n : ℕ) → Ω → Fin n → ℝ}
    (hu₀_init : ∀ δ > 0, Summable fun n : ℕ ↦
      P.real {ω | ∃ i : Fin n, δ < |u0n n ω i - u₀ (X n i ω)|}) :
    ∀ᵐ ω ∂P, ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (i : Fin n) (t : Set.Icc 0 T),
      |kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω)) (u0n n ω) t.1 i -
        integralSol d K (ε n) u₀ t.1 (X n i ω)| ≤ δ := by
  obtain ⟨ε₀, hε₀, C₁, C₂, hC₁_pos, hC₂_pos, hnonasymp⟩ :=
    kuramoto_sub_integralSol_nonasymp_bound hd hK hM hMK hu₀_per hu₀_c1 hT
  let δ_seq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  have hδ_seq_mem : ∀ m : ℕ, δ_seq m ∈ Set.Ioo 0 1 := fun m ↦ by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  let B : ℕ → ℕ → Set Ω := fun m n ↦
    {ω | ∃ (i : Fin n) (t : Set.Icc 0 T),
      δ_seq m < |kuramotoSol (rggWeight K (ε n) (fun j ↦ X n j ω)) (u0n n ω) t.1 i -
        integralSol d K (ε n) u₀ t.1 (X n i ω)|}
  have hae_m : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ B m n := by
    intro m
    have hδm_pos : 0 < δ_seq m := (hδ_seq_mem m).1
    have hsum_real : Summable (fun n : ℕ ↦ P.real (B m n)) := by
      let rhs : ℕ → ℝ := fun n ↦
        C₁ * ((n : ℝ) ^ 3 *
          Real.exp (-(C₂ * (δ_seq m) ^ 2) * (ε n) ^ (d + 2) * (n : ℝ))) +
        C₁ * ((n : ℝ) ^ 3 * Real.exp (-C₂ * (ε n) ^ d * (n : ℝ))) +
        2 * P.real {ω | ∃ i : Fin n, δ_seq m / 4 < |u0n n ω i - u₀ (X n i ω)|}
      have hrhs_sum : Summable rhs :=
        ((hε_reg.summable_poly_mul_exp_neg (by positivity) 3).mul_left C₁).add
          ((hε_reg.summable_poly_mul_exp_neg_d hC₂_pos 3).mul_left C₁) |>.add
          ((hu₀_init (δ_seq m / 4) (by positivity)).mul_left 2)
      have hev_le : ∀ᶠ n : ℕ in atTop, P.real (B m n) ≤ rhs n := by
        filter_upwards [hε_reg.tendsto_zero.eventually (gt_mem_nhds hε₀.1)] with n hn_ε
        have hstep :=
          hnonasymp (hδ_seq_mem m) ⟨hε_reg.pos n, hn_ε⟩ (h_indep n) (h_law n) (u0n n)
        refine hstep.trans_eq ?_
        dsimp only [rhs]
        rw [show -C₂ * (ε n) ^ (d + 2) * (n : ℝ) * (δ_seq m) ^ 2 =
            -(C₂ * (δ_seq m) ^ 2) * (ε n) ^ (d + 2) * (n : ℝ) by ring]
        ring
      exact Summable.of_norm_bounded_eventually hrhs_sum
        (Nat.cofinite_eq_atTop ▸ hev_le.mono fun n hn ↦ by
          rwa [Real.norm_of_nonneg measureReal_nonneg])
    have htsum_ne_top : (∑' n : ℕ, P (B m n)) ≠ ⊤ := by
      have heq : (fun n : ℕ ↦ P (B m n)) = fun n : ℕ ↦ ENNReal.ofReal (P.real (B m n)) :=
        funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P (B m n))).symm
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
      exact ENNReal.ofReal_ne_top
    exact MeasureTheory.ae_eventually_notMem htsum_ne_top
  filter_upwards [ae_all_iff.mpr hae_m] with ω hω δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω m)
  refine ⟨N, fun n hn i t ↦ ?_⟩
  have hnot_mem := hN n hn
  simp only [B, Set.mem_ofPred_eq, not_exists, not_lt] at hnot_mem
  have hle : δ_seq m ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact (hnot_mem i t).trans (hle.trans hm.le)

end AlmostSureConvergence

end Papers.arxiv_2402_15311
