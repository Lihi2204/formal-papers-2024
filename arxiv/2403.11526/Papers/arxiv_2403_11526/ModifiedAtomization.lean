module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "On the continuum limit of the Follow-the-Leader model and its stability",
   arXiv:2403.11526, https://arxiv.org/abs/2403.11526, DOI:
   https://doi.org/10.3934/dcds.2024132. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11526.AtomizationSchemes

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Algebra.Support

/-!
# Oscillating Modified Atomization Scheme and Bonzani--Mussone Velocity Analysis

This module formalizes Proposition 4.6 and Remark 4.7 of Ancona, Bentaibi, and Rossi:
* the modified oscillating atomization scheme `modifiedDfrInitialPos`,
  whose initial Eulerian discrete density converges weak-star in $L^\infty(\mathbb{R})$ to
  $\bar{\rho}$ while failing to converge in $L^1(\mathbb{R})$ along any subsequence and exhibiting
  unbounded discrete total variation along every subsequence;
* the analytical properties of the Bonzani--Mussone exponential velocity profile
  `bonzaniMussoneVel`, including its derivative formula on $\mathbb{R}$,
  inflection of $\rho \mapsto \rho v'(\rho)$ at $\frac{\sqrt{5}-1}{2}$, violation of `(V2)`, and
  non-concavity of the associated LWR flux;
* a joint non-vacuity witness $\bar{\rho} = \frac{1}{2}\mathbf{1}_{[1/2, 5/2]}$ satisfying all
  hypotheses of Propositions 4.4 and 4.6 simultaneously.

## Main declarations

* `Papers.arxiv_2403_11526.modifiedDfrInitialPos_isInitialVehicleConfig`,
  `Papers.arxiv_2403_11526.tendstoWeakStarLInf_modifiedDfr`,
  `Papers.arxiv_2403_11526.l1_modifiedDfr_sub_dfr_gt`,
  `Papers.arxiv_2403_11526.not_tendsto_l1_subseq_modifiedDfr`,
  `Papers.arxiv_2403_11526.not_bddAbove_tv_subseq_modifiedDfr`,
  `Papers.arxiv_2403_11526.not_bddAbove_tv_modifiedDfr`,
  `Papers.arxiv_2403_11526.modifiedDfr_props`: structural admissibility, weak-star $L^\infty$
  convergence, quantitative $L^1$ separation $> 1 / 8$ for $N > 2$, failure of subsequence $L^1$
  convergence, and unboundedness of discrete total variation for `modifiedDfrInitialPos`.
* `Papers.arxiv_2403_11526.bonzaniMussoneVel_hasDerivAt`,
  `Papers.arxiv_2403_11526.bonzaniMussoneVel_hasDerivAt_one`,
  `Papers.arxiv_2403_11526.bonzaniMussoneVel_mul_deriv_eq`,
  `Papers.arxiv_2403_11526.bonzaniMussoneVel_inflection_anti`,
  `Papers.arxiv_2403_11526.bonzaniMussoneVel_inflection_mono`,
  `Papers.arxiv_2403_11526.not_isVelocityV2_bonzaniMussoneVel`,
  `Papers.arxiv_2403_11526.not_concaveOn_lwrFlux_bonzaniMussoneVel`,
  `Papers.arxiv_2403_11526.not_strictConcaveOn_lwrFlux_bonzaniMussoneVel`: Remark 4.7 derivative
  identities, monotonicity split at $\frac{\sqrt{5}-1}{2}$, failure of `IsVelocityV2`, and failure
  of concavity of `lwrFlux bonzaniMussoneVel` on $[0, 1]$.
* `Papers.arxiv_2403_11526.exists_lipschitz_compact_integral_sub_le`,
  `Papers.arxiv_2403_11526.abs_integral_mul_eulerian_sub_riemann`: $L^1(\mathbb{R})$ density of
  compactly supported Lipschitz test functions and Riemann-sum error bound for Eulerian densities.
* `Papers.arxiv_2403_11526.dfr_modifiedDfr_joint_witness`: concrete initial density
  $\bar{\rho} = \frac{1}{2}\mathbf{1}_{[1/2, 5/2]}$ witnessing Propositions 4.4 and 4.6.

## Source correspondence (`arXiv:2403.11526v1`)

* Proposition 4.6.
* Remark 4.7.

## Formalization Notes

* In the proof of Proposition 4.6(ii), the text integrates over
  $[\tilde{x}_{2j+1}^N(0), \tilde{x}_{2j+2}^N(0)]$ while writing
  $\tilde{x}_{2j+2}^N(0) - \tilde{x}_{2j+1}^N(0) = \frac{1}{2}(x_{2j+2}^N(0) - x_{2j+1}^N(0))$,
  reflecting an earlier right-shifted convention for odd $\tilde{x}_j^N(0)$. Under the compiled
  definition Eq. (4.30) (`main.tex:2460`) with
  $\tilde{x}_{2j+1}^N(0) = \frac{1}{2}(x_{2j}^N(0) + x_{2j+1}^N(0))$, the half-width cells where
  $\tilde{\rho}^{E,N}(0) = 2 \rho^{E,N}(0)$ are $[\tilde{x}_{2j}^N(0), \tilde{x}_{2j+1}^N(0))$ for
  $2j + 1 < N$, each contributing $\frac{1}{2N}$ to
  $\|\tilde{\rho}^{E,N}(0) - \rho^{E,N}(0)\|_{L^1}$ and establishing the exact stated lower bound
  $> \frac{1}{8}$ for all $N > 2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11526

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology

/-! ### Proposition 4.6: modified oscillating atomization scheme -/

private lemma exists_mem_Ico_mod {N : ℕ} {a : Fin (N + 1) → ℝ} (ha : StrictMono a) {z : ℝ}
    (hz : z ∈ Ico (a 0) (a (Fin.last N))) :
    ∃ j : Fin N, z ∈ Ico (a j.castSucc) (a j.succ) := by
  induction N with
  | zero => exact absurd hz.1 (not_le_of_gt hz.2)
  | succ m ih =>
    rcases lt_or_ge z (a (Fin.last m).castSucc) with hlt | hge
    · obtain ⟨j, hj⟩ := ih (fun i k hik ↦ ha (Fin.castSucc_lt_castSucc_iff.mpr hik)) ⟨hz.1, hlt⟩
      exact ⟨j.castSucc, by simpa [Fin.castSucc_succ] using hj⟩
    · exact ⟨Fin.last m, hge, hz.2⟩

private lemma integrable_finset_sum_mod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) : Integrable (fun ξ ↦ ∑ i ∈ s, f i ξ) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfn : (fun ξ ↦ ∑ j ∈ insert i s, f j ξ) = fun ξ ↦ f i ξ + ∑ j ∈ s, f j ξ :=
      funext fun _ ↦ Finset.sum_insert hi
    rw [hfn]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_mod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ ξ, ∑ i ∈ s, f i ξ) = ∑ i ∈ s, ∫ ξ, f i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfn : (fun ξ ↦ ∑ j ∈ insert i s, f j ξ) = fun ξ ↦ f i ξ + ∑ j ∈ s, f j ξ :=
      funext fun _ ↦ Finset.sum_insert hi
    rw [hfn, integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_mod s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

/-- Structural admissibility of `modifiedDfrInitialPos` when
$\bar{\rho} \le 1 / 2$: endpoint preservation, strict monotonicity, `IsInitialVehicleConfig`, and
`HasUniformBoundedInitialSupport`. -/
theorem modifiedDfrInitialPos_isInitialVehicleConfig {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 (1 / 2)) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) :
    let S := Measure.support (densityMeasure barRho)
    (∀ N : ℕ, 0 < N →
      modifiedDfrInitialPos barRho N 0 = sInf S ∧
      modifiedDfrInitialPos barRho N (Fin.last N) = sSup S ∧
      StrictMono (modifiedDfrInitialPos barRho N) ∧
      IsInitialVehicleConfig N (modifiedDfrInitialPos barRho N)) ∧
    HasUniformBoundedInitialSupport (fun M _ ↦ modifiedDfrInitialPos barRho M)
      (Icc (sInf S) (sSup S)) := by
  have hmem1 : ∀ x, barRho x ∈ Icc 0 1 := fun x ↦ ⟨(hmem x).1, (hmem x).2.trans (by norm_num)⟩
  have hint := integrable_of_compact_bounds hmeas hmem1 hsupp
  obtain ⟨_, _, _, hprops⟩ := dfrInitialPos_props hmeas hmem1 hsupp hmass
  have h2gap : ∀ N : ℕ, 0 < N → ∀ j : Fin N,
      (2 : ℝ) / N ≤ dfrInitialPos barRho N j.succ - dfrInitialPos barRho N j.castSucc := by
    intro N hN j
    obtain ⟨_, _, hmono, _, _, hcell⟩ := hprops N hN
    have hle := (hmono (Fin.castSucc_lt_succ (i := j))).le
    have hint_le : ∫ y in Icc (dfrInitialPos barRho N j.castSucc) (dfrInitialPos barRho N j.succ),
        barRho y ≤
          (dfrInitialPos barRho N j.succ - dfrInitialPos barRho N j.castSucc) * (1 / 2) := by
      calc
        _ ≤ ∫ _ in Icc (dfrInitialPos barRho N j.castSucc) (dfrInitialPos barRho N j.succ),
              (1 / 2 : ℝ) :=
            setIntegral_mono_on hint.integrableOn
              (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
              fun y _ ↦ (hmem y).2
        _ = (dfrInitialPos barRho N j.succ - dfrInitialPos barRho N j.castSucc) * (1 / 2) := by
            rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hle),
              smul_eq_mul]
    have h2_eq : (2 : ℝ) / N = 2 * ((1 : ℝ) / N) := by ring
    rw [hcell j] at hint_le; linarith
  have hcfg_all : ∀ N : ℕ, 0 < N → IsInitialVehicleConfig N (modifiedDfrInitialPos barRho N) := by
    intro N hN; rw [isInitialVehicleConfig_iff]; intro j
    have hg := h2gap N hN
    have h2_eq : (2 : ℝ) / N = 2 * ((1 : ℝ) / N) := by ring
    have h1N_pos : (0 : ℝ) < (1 : ℝ) / N := by positivity
    have hj_cs_val : j.castSucc.val = j.val := Fin.val_castSucc j
    rw [modifiedDfrInitialPos_apply, modifiedDfrInitialPos_apply]
    by_cases hj_even : Even j.val
    · have hj_cs_even : Even j.castSucc.val := hj_cs_val.symm ▸ hj_even
      have hj1_odd : ¬ Even j.succ.val := by
        simpa [Fin.val_succ, Nat.even_add_one] using hj_even
      by_cases hj1_last : j.succ.val = N
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hj_cs_even) h,
          ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hj1_last) h]
        linarith [hg j, h2_eq, h1N_pos]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hj_cs_even) h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hj1_odd, hj1_last⟩)]
        have hpred : (⟨j.succ.val - 1, by omega⟩ : Fin (N + 1)) = j.castSucc := Fin.ext (by simp)
        rw [hpred]; linarith [hg j, h2_eq, h1N_pos]
    · have hj_cs_odd : ¬ Even j.castSucc.val := hj_cs_val.symm ▸ hj_even
      have hj1_even : Even j.succ.val := by
        simpa [Fin.val_succ, Nat.even_add_one] using hj_even
      have hj_ne_N : j.castSucc.val ≠ N := by simp; omega
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦ hj_even (h0 ▸ Even.zero)
      let j_prev : Fin N := ⟨j.val - 1, by omega⟩
      have hp1 : j_prev.castSucc = (⟨j.castSucc.val - 1, by omega⟩ : Fin (N + 1)) := Fin.ext rfl
      have hp2 : j_prev.succ = j.castSucc := Fin.ext (by simp [j_prev]; omega)
      have hgp := hg j_prev
      rw [hp2] at hgp
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hj_cs_odd, hj_ne_N⟩),
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hj1_even) h, ← hp1]
      linarith [hgp, hg j, h2_eq, h1N_pos]
  refine ⟨fun N hN ↦ ?_, (hasUniformBoundedInitialSupport_iff _ _).mpr
      ⟨Metric.isBounded_Icc _ _, fun N hN i ↦ ?_⟩⟩
  · obtain ⟨h0, hlast, _, _, _, _⟩ := hprops N hN
    have hcfg := hcfg_all N hN
    refine ⟨?_, ?_, hcfg.strictMono hN, hcfg⟩
    · simp [modifiedDfrInitialPos_apply, h0]
    · simp [modifiedDfrInitialPos_apply, hlast]
  · obtain ⟨_, _, _, _, hubis, _⟩ := hprops N hN
    have him := ((hasUniformBoundedInitialSupport_iff _ _).mp hubis).2 N hN
    rw [modifiedDfrInitialPos_apply]; split_ifs
    · exact him i
    · have h1 := him ⟨i.val - 1, by omega⟩; have h2 := him i
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- Compactly supported Lipschitz functions are dense in $L^1(\mathbb{R})$. -/
theorem exists_lipschitz_compact_integral_sub_le {φ : ℝ → ℝ} (hφ : Integrable φ volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : ℝ → ℝ) (K : ℝ≥0),
      LipschitzWith K ψ ∧ HasCompactSupport ψ ∧ ∫ ξ, |φ ξ - ψ ξ| ≤ ε := by
  obtain ⟨g, hg_supp, hg_le, hg_cont, hg_int⟩ :=
    hφ.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let a := -(max R 0 + 1); let b := max R 0 + 1
  have hab : a < b := by dsimp [a, b]; linarith [le_max_right R 0]
  have hzero_out : ∀ x ∉ Ioo a b, g x = 0 := fun x hx ↦ by
    by_contra hne
    have hm := hR (subset_tsupport g (Function.mem_support.mpr hne))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hm
    exact hx ⟨by linarith [le_max_left R 0, hm.1], by linarith [le_max_left R 0, hm.2]⟩
  have hlen : 0 < b - a := sub_pos.mpr hab
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn)
    ((ε / 2) / (b - a)) (div_pos (half_pos hε) hlen)
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (div_pos hδ_pos hlen)
  let M : ℕ := M₀ + 2; let h : ℝ := (b - a) / M
  have hM_pos : (0 : ℝ) < M := by positivity
  have hh_pos : 0 < h := div_pos hlen hM_pos
  have hh_lt_δ : h < δ := by
    have h1 : 1 / (M : ℝ) < δ / (b - a) :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (by omega : M₀ + 1 ≤ M))).trans_lt hM₀
    have := mul_lt_mul_of_pos_right h1 hlen; rw [div_mul_cancel₀ _ hlen.ne'] at this
    simpa [h, mul_comm, div_eq_mul_inv] using this
  let p : ℕ → ℝ := fun k ↦ a + k * h
  have hp0 : p 0 = a := by simp [p]
  have hpM : p M = b := by dsimp [p, h]; field_simp; ring
  have hp_mono : StrictMono p := fun i j hij ↦ by dsimp [p]; gcongr
  let hat : ℕ → ℝ → ℝ := fun k x ↦ max 0 (1 - |x - p k| / h)
  let ψ : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.Ico 1 M, g (p k) * hat k x
  have hhat_lip : ∀ k, LipschitzWith (Real.toNNReal (1 / h)) (hat k) := fun k ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.coe_toNNReal (1 / h) (by positivity), Real.dist_eq, Real.dist_eq]
      have hmax0 : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := fun u v ↦ by
        rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
        · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
        · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
        · rw [max_eq_right hu, max_eq_right hv]
      refine (hmax0 (1 - |x - p k| / h) (1 - |y - p k| / h)).trans ?_
      rw [show (1 - |x - p k| / h) - (1 - |y - p k| / h) =
          (|y - p k| - |x - p k|) / h by ring,
        abs_div, abs_of_pos hh_pos, div_eq_mul_inv, mul_comm (1 / h), one_div]
      have habs : |(|y - p k| - |x - p k|)| ≤ |x - y| := by
        calc
          |(|y - p k| - |x - p k|)|
            ≤ |(y - p k) - (x - p k)| := abs_abs_sub_abs_le _ _
          _ = |y - x| := by ring_nf
          _ = |x - y| := abs_sub_comm y x
      exact mul_le_mul_of_nonneg_right habs (inv_nonneg.mpr hh_pos.le)
  let Ck : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (|g (p k)| / h)
  have hK_lip : LipschitzWith (∑ k ∈ Finset.Ico 1 M, Ck k) ψ :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq,
        show ψ x - ψ y = ∑ k ∈ Finset.Ico 1 M, g (p k) * (hat k x - hat k y) by
          dsimp only [ψ]; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [NNReal.coe_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk := (hhat_lip k).dist_le_mul x y
      rw [Real.coe_toNNReal (1 / h) (by positivity), Real.dist_eq, Real.dist_eq] at hk
      rw [abs_mul]; dsimp only [Ck]
      rw [Real.coe_toNNReal (|g (p k)| / h) (by positivity)]
      exact (mul_le_mul_of_nonneg_left hk (abs_nonneg _)).trans_eq (by ring)
  have hψ_zero_out : ∀ x ∉ Ioo a b, ψ x = 0 := fun x hx ↦ by
    dsimp only [ψ]; refine Finset.sum_eq_zero fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hk_lt : (k : ℝ) + 1 ≤ M := by exact_mod_cast hk.2
    have hkM : (k : ℝ) ≤ (M : ℝ) - 1 := by linarith
    have hge_h : h ≤ |x - p k| := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx; rcases hx with hxa | hbx
      · rw [abs_of_nonpos (by dsimp [p]; nlinarith), neg_sub]; dsimp [p]; nlinarith
      · have hpM' : p M = b := hpM; dsimp [p] at hpM' ⊢
        rw [abs_of_nonneg (by nlinarith [show a + k * h ≤ a + (M : ℝ) * h by gcongr; linarith])]
        nlinarith
    dsimp only [hat]
    rw [max_eq_left (sub_nonpos.mpr ((one_le_div hh_pos).mpr hge_h)), mul_zero]
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
      Ioo_subset_Icc_self (by by_contra hno; exact hx (hψ_zero_out x hno))
  have hψ_unif : ∀ x ∈ Ioo a b, |g x - ψ x| ≤ (ε / 2) / (b - a) := fun x hx ↦ by
    obtain ⟨j, hj⟩ := exists_mem_Ico_mod (z := x) (fun (i k : Fin (M + 1)) hik ↦ hp_mono hik)
      ⟨hp0.symm ▸ hx.1.le, hpM.symm ▸ hx.2⟩
    simp only [Fin.val_castSucc, Fin.val_succ] at hj
    have hzero_other : ∀ k ∈ Finset.Ico 1 M, k ≠ j.val → k ≠ j.val + 1 → hat k x = 0 :=
      fun k hk hne1 hne2 ↦ by
        rw [Finset.mem_Ico] at hk
        have hge : h ≤ |x - p k| := by
          rcases lt_or_gt_of_ne hne1 with hlt | hgt
          · have hstep : p (k + 1) - p k = h := by dsimp [p]; push_cast; ring
            have hle := (hp_mono.monotone (by omega : k + 1 ≤ j.val)).trans hj.1
            rw [abs_of_nonneg (by linarith [hp_mono.monotone (by omega : k ≤ k + 1)])]; linarith
          · have hstep : p (j.val + 2) - p (j.val + 1) = h := by dsimp [p]; push_cast; ring
            have hle : p (j.val + 2) ≤ p k := hp_mono.monotone (by omega)
            rw [abs_of_nonpos (by linarith [hj.2]), neg_sub]; linarith [hj.2]
        exact max_eq_left (sub_nonpos.mpr ((one_le_div hh_pos).mpr hge))
    let t := (x - p j.val) / h
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hj.1) hh_pos.le
    have hstep : p (j.val + 1) - p j.val = h := by dsimp [p]; push_cast; ring
    have ht1 : t < 1 := (div_lt_one hh_pos).mpr (by linarith [hj.2, hstep])
    have hhat_j : hat j.val x = 1 - t := by
      dsimp only [hat, t]
      rw [abs_of_nonneg (sub_nonneg.mpr hj.1), max_eq_right (sub_nonneg.mpr ht1.le)]
    have hhat_j1 : hat (j.val + 1) x = t := by
      dsimp only [hat, t]
      have hrel : (p (j.val + 1) - x) / h = 1 - (x - p j.val) / h := by
        field_simp [hh_pos.ne']; linarith [hstep]
      rw [abs_of_nonpos (by linarith [hj.2]), neg_sub, hrel, sub_sub_cancel, max_eq_right ht0]
    have hψ_eval : ψ x = (1 - t) * g (p j.val) + t * g (p (j.val + 1)) := by
      dsimp only [ψ]
      have hsum_full : (∑ k ∈ Finset.Ico 1 M, g (p k) * hat k x) =
          (∑ k ∈ Finset.Ico 0 (M + 1), g (p k) * hat k x) := by
        have hg0 : g (p 0) = 0 := hzero_out (p 0) (by rw [hp0]; exact fun h ↦ lt_irrefl a h.1)
        have hgM : g (p M) = 0 := hzero_out (p M) (by rw [hpM]; exact fun h ↦ lt_irrefl b h.2)
        conv_rhs =>
          rw [Finset.sum_Ico_succ_top (by omega : 0 ≤ M), hgM, zero_mul, add_zero,
            Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M), hg0, zero_mul, zero_add]
      rw [hsum_full, Finset.sum_eq_add (s := Finset.Ico 0 (M + 1)) j.val (j.val + 1) (by omega)
        (fun k hk hk_ne ↦ by
          rw [Finset.mem_Ico] at hk
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · rw [hzero_out (p 0) (by rw [hp0]; exact fun h ↦ lt_irrefl a h.1), zero_mul]
          · rcases (by omega : k ≤ M).eq_or_lt with rfl | hkM
            · rw [hzero_out (p M) (by rw [hpM]; exact fun h ↦ lt_irrefl b h.2), zero_mul]
            · rw [hzero_other k (Finset.mem_Ico.mpr ⟨hk_pos, hkM⟩) hk_ne.1 hk_ne.2, mul_zero])
        (fun h ↦ absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h)
        (fun h ↦ absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h),
        hhat_j, hhat_j1]; ring
    have hd1 := hδ x (Ioo_subset_Icc_self hx) (p j.val)
      ⟨hp0 ▸ hp_mono.monotone (Nat.zero_le _), hpM ▸ hp_mono.monotone (by omega)⟩
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hj.1)]; linarith [hj.2, hstep, hh_lt_δ])
    have hd2 := hδ x (Ioo_subset_Icc_self hx) (p (j.val + 1))
      ⟨hp0 ▸ hp_mono.monotone (Nat.zero_le _), hpM ▸ hp_mono.monotone (by omega)⟩
      (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hj.2.le), neg_sub]
        linarith [hj.1, hstep, hh_lt_δ])
    rw [Real.dist_eq] at hd1 hd2
    rw [hψ_eval, show g x - ((1 - t) * g (p j.val) + t * g (p (j.val + 1))) =
        (1 - t) * (g x - g (p j.val)) + t * (g x - g (p (j.val + 1))) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1.le), abs_of_nonneg ht0]
    nlinarith [hd1.le, hd2.le]
  have hint_g_ψ : ∫ ξ, |g ξ - ψ ξ| ≤ ε / 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
      rw [hzero_out ξ hξ, hψ_zero_out ξ hξ, sub_self, abs_zero]]
    calc
      ∫ ξ in Ioo a b, |g ξ - ψ ξ| ≤ ∫ _ in Ioo a b, ((ε / 2) / (b - a)) :=
        setIntegral_mono_on
          ((hg_cont.sub hK_lip.continuous).abs.continuousOn.integrableOn_Icc.mono_set
            Ioo_subset_Icc_self)
          (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo hψ_unif
      _ = ε / 2 := by
        rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left hlen.le, smul_eq_mul,
          mul_div_cancel₀ _ hlen.ne']
  refine ⟨ψ, ∑ k ∈ Finset.Ico 1 M, Ck k, hK_lip, hψ_supp, ?_⟩
  have hint1 : Integrable (fun ξ ↦ |φ ξ - g ξ|) volume := (hφ.sub hg_int).abs
  have hint2 : Integrable (fun ξ ↦ |g ξ - ψ ξ|) volume :=
    (hg_int.sub (hK_lip.continuous.integrable_of_hasCompactSupport hψ_supp)).abs
  calc
    ∫ ξ, |φ ξ - ψ ξ| ≤ ∫ ξ, (|φ ξ - g ξ| + |g ξ - ψ ξ|) :=
      integral_mono (hφ.sub (hK_lip.continuous.integrable_of_hasCompactSupport hψ_supp)).abs
        (hint1.add hint2) fun ξ ↦ by simpa [Real.dist_eq] using abs_sub_le (φ ξ) (g ξ) (ψ ξ)
    _ = (∫ ξ, |φ ξ - g ξ|) + ∫ ξ, |g ξ - ψ ξ| := integral_add hint1 hint2
    _ ≤ ε / 2 + ε / 2 := add_le_add (by simpa [Real.norm_eq_abs] using hg_le) hint_g_ψ
    _ = ε := add_halves ε

private lemma sum_tele_fin {N : ℕ} (a : Fin (N + 1) → ℝ) :
    ∑ j : Fin N, (a j.succ - a j.castSucc) = a (Fin.last N) - a 0 := by
  induction N with
  | zero => simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i ↦ a i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hprev
    rw [hprev, Fin.succ_last]; ring

/-- Quantitative $O(1 / N)$ Riemann-sum bound between $\int \psi \, \rho^{E,N}(0)$ and
$\frac{1}{N} \sum_{j=0}^{N-1} \psi(a_j)$ for a $K$-Lipschitz test function $\psi$. -/
theorem abs_integral_mul_eulerian_sub_riemann {N : ℕ} (hN : 0 < N)
    {a : Fin (N + 1) → ℝ} (hmono : StrictMono a) {ψ : ℝ → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K ψ) :
    |(∫ ξ, ψ ξ * eulerianDensity N (fun _ ↦ a) 0 ξ) -
        ∑ j : Fin N, ((1 : ℝ) / N) * ψ (a j.castSucc)| ≤
      (K : ℝ) * (a (Fin.last N) - a 0) / N := by
  let cellTerm : Fin N → ℝ → ℝ := fun j ξ ↦
    indicator (Ico (a j.castSucc) (a j.succ))
      (fun y ↦ ψ y * discreteDensity N (fun _ ↦ a) 0 j) ξ
  have hcell_int : ∀ j : Fin N, Integrable (cellTerm j) volume := fun j ↦
    ((hLip.continuous.continuousOn.mul continuousOn_const).integrableOn_Icc.mono_set
      Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have hfn_eq : (fun ξ ↦ ψ ξ * eulerianDensity N (fun _ ↦ a) 0 ξ) =
      fun ξ ↦ ∑ j : Fin N, cellTerm j ξ := funext fun ξ ↦ by
    rw [eulerianDensity_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [cellTerm]
    by_cases hξ : ξ ∈ Ico (a j.castSucc) (a j.succ) <;> simp [hξ]
  rw [hfn_eq, integral_finset_sum_mod Finset.univ (fun j _ ↦ hcell_int j), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm_le : ∀ j : Fin N,
      |(∫ ξ, cellTerm j ξ) - ((1 : ℝ) / N) * ψ (a j.castSucc)| ≤
        ((K : ℝ) / N) * (a j.succ - a j.castSucc) := fun j ↦ by
    have hlt : a j.castSucc < a j.succ := hmono Fin.castSucc_lt_succ
    have hgap : 0 < a j.succ - a j.castSucc := sub_pos.mpr hlt
    have hd_pos : 0 < discreteDensity N (fun _ ↦ a) 0 j := discreteDensity_pos hN hmono j
    have hint_c : IntegrableOn (fun _ : ℝ ↦ ψ (a j.castSucc) * discreteDensity N (fun _ ↦ a) 0 j)
        (Ico (a j.castSucc) (a j.succ)) volume :=
      integrableOn_const measure_Ico_lt_top.ne
    have hconst_int : ((1 : ℝ) / N) * ψ (a j.castSucc) =
        ∫ ξ in Ico (a j.castSucc) (a j.succ),
          ψ (a j.castSucc) * discreteDensity N (fun _ ↦ a) 0 j := by
      rw [setIntegral_const, Real.volume_real_Ico, max_eq_left hgap.le, smul_eq_mul,
        discreteDensity_apply]
      field_simp [hgap.ne']
    have hcell_eq : ∫ ξ, cellTerm j ξ =
        ∫ ξ in Ico (a j.castSucc) (a j.succ), ψ ξ * discreteDensity N (fun _ ↦ a) 0 j :=
      integral_indicator measurableSet_Ico
    have hint_ψ : IntegrableOn (fun ξ ↦ ψ ξ * discreteDensity N (fun _ ↦ a) 0 j)
        (Ico (a j.castSucc) (a j.succ)) volume :=
      (integrable_indicator_iff measurableSet_Ico).mp (hcell_int j)
    rw [hcell_eq, hconst_int, ← integral_sub hint_ψ hint_c]
    calc
      |∫ ξ in Ico (a j.castSucc) (a j.succ),
          (ψ ξ * discreteDensity N (fun _ ↦ a) 0 j -
            ψ (a j.castSucc) * discreteDensity N (fun _ ↦ a) 0 j)|
        ≤ ∫ ξ in Ico (a j.castSucc) (a j.succ),
            |ψ ξ * discreteDensity N (fun _ ↦ a) 0 j -
              ψ (a j.castSucc) * discreteDensity N (fun _ ↦ a) 0 j| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ico (a j.castSucc) (a j.succ),
            ((K : ℝ) * (a j.succ - a j.castSucc) * discreteDensity N (fun _ ↦ a) 0 j) := by
          refine setIntegral_mono_on (hint_ψ.sub hint_c).abs
            (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico fun ξ hξ ↦ ?_
          rw [← sub_mul, abs_mul, abs_of_pos hd_pos]
          have hlip_ξ := hLip.dist_le_mul ξ (a j.castSucc)
          rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hξ.1)] at hlip_ξ
          have hξ_le : ξ - a j.castSucc ≤ a j.succ - a j.castSucc := by linarith [hξ.2]
          exact mul_le_mul_of_nonneg_right
            (hlip_ξ.trans (mul_le_mul_of_nonneg_left hξ_le (NNReal.coe_nonneg K))) hd_pos.le
      _ = ((K : ℝ) / N) * (a j.succ - a j.castSucc) := by
          rw [setIntegral_const, Real.volume_real_Ico, max_eq_left hgap.le, smul_eq_mul,
            discreteDensity_apply]
          field_simp [hgap.ne']
  calc
    ∑ j : Fin N, |(∫ ξ, cellTerm j ξ) - ((1 : ℝ) / N) * ψ (a j.castSucc)|
      ≤ ∑ j : Fin N, ((K : ℝ) / N) * (a j.succ - a j.castSucc) :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ = ((K : ℝ) / N) * ∑ j : Fin N, (a j.succ - a j.castSucc) := (Finset.mul_sum _ _ _).symm
    _ = (K : ℝ) * (a (Fin.last N) - a 0) / N := by rw [sum_tele_fin]; ring

private lemma measurable_eulerianDensity_zero (N : ℕ) (a : Fin (N + 1) → ℝ) :
    Measurable (eulerianDensity N (fun _ ↦ a) 0) := by
  have heq : eulerianDensity N (fun _ ↦ a) 0 = fun ξ ↦
      ∑ j : Fin N,
        indicator (Ico (a j.castSucc) (a j.succ)) (fun _ ↦ discreteDensity N (fun _ ↦ a) 0 j) ξ :=
    funext (eulerianDensity_apply N (fun _ ↦ a) 0)
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.indicator measurableSet_Ico

/-- Proposition 4.6(i): the initial Eulerian discrete density
associated with `modifiedDfrInitialPos` converges weak-star in $L^\infty(\mathbb{R})$ to
$\bar{\rho}$. -/
theorem tendstoWeakStarLInf_modifiedDfr {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 (1 / 2)) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) :
    TendstoWeakStarLInf
      (fun N ξ ↦ eulerianDensity N (fun _ ↦ modifiedDfrInitialPos barRho N) 0 ξ) barRho := by
  have hmem1 : ∀ x, barRho x ∈ Icc 0 1 := fun x ↦ ⟨(hmem x).1, (hmem x).2.trans (by norm_num)⟩
  have hint_bar := integrable_of_compact_bounds hmeas hmem1 hsupp
  obtain ⟨_, _, _, hprops⟩ := dfrInitialPos_props hmeas hmem1 hsupp hmass
  obtain ⟨hmod_props, _⟩ := modifiedDfrInitialPos_isInitialVehicleConfig hmeas hmem hsupp hmass
  let S := Measure.support (densityMeasure barRho)
  let a₀ := sInf S; let b₀ := sSup S
  let ρMod : ℕ → ℝ → ℝ := fun N ↦ eulerianDensity N (fun _ ↦ modifiedDfrInitialPos barRho N) 0
  let ρDfr : ℕ → ℝ → ℝ := fun N ↦ eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0
  rw [tendstoWeakStarLInf_iff]
  refine ⟨eventually_atTop.mpr ⟨1, fun N hN ↦ memLp_top_of_bounds
      (measurable_eulerianDensity_zero N _)
      (fun ξ ↦ eulerianDensity_mem_Icc hN (hmod_props N hN).2.2.2 ξ)⟩,
    memLp_top_of_bounds hmeas hmem1, fun φ hφ ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ψ, K, hK_lip, hψ_cs, hφ_ψ⟩ :=
    exists_lipschitz_compact_integral_sub_le hφ (by positivity : 0 < ε / 4)
  obtain ⟨M₀, hM₀⟩ := hψ_cs.exists_bound_of_continuous hK_lip.continuous
  let Mψ : ℝ := max M₀ 0 + 1
  have hMψ_pos : 0 < Mψ := by dsimp only [Mψ]; positivity
  have hψ_bdd : ∀ ξ, |ψ ξ| ≤ Mψ := fun ξ ↦
    (Real.norm_eq_abs (ψ ξ) ▸ hM₀ ξ).trans ((le_max_left M₀ 0).trans (by dsimp [Mψ]; linarith))
  have hψ_int : Integrable ψ volume :=
    hK_lip.continuous.integrable_of_hasCompactSupport hψ_cs
  have hl1_dfr := dfr_eulerianDensity_tendsto_l1 hmeas hmem1 hsupp hmass
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hl1_dfr ((ε / 4) / Mψ)
    (div_pos (by positivity) hMψ_pos)
  have hriem_lim : Tendsto (fun N : ℕ ↦ 3 * (K : ℝ) * (b₀ - a₀) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hriem_lim (ε / 4) (by positivity)
  refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := (le_max_left 1 _).trans hN
  have hN1 : N₁ ≤ N := ((le_max_left N₁ N₂).trans (le_max_right 1 _)).trans hN
  have hN2 : N₂ ≤ N := ((le_max_right N₁ N₂).trans (le_max_right 1 _)).trans hN
  obtain ⟨h0_d, hlast_d, hmono_d, hcfg_d, _, _⟩ := hprops N hN_pos
  obtain ⟨h0_m, hlast_m, hmono_m, hcfg_m⟩ := hmod_props N hN_pos
  have hmod_b : ∀ ξ, ρMod N ξ ∈ Icc 0 1 := fun ξ ↦ eulerianDensity_mem_Icc hN_pos hcfg_m ξ
  have hint_mul_bdd : ∀ {f g : ℝ → ℝ}, Integrable f volume → Measurable g →
      (∀ ξ, g ξ ∈ Icc 0 1) → Integrable (fun ξ ↦ f ξ * g ξ) volume :=
    fun {f g} hf hg hgb ↦ hf.mono (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hgb ξ).1]
        exact mul_le_of_le_one_right (abs_nonneg (f ξ)) (hgb ξ).2)
  have hi_φ_m := hint_mul_bdd hφ (measurable_eulerianDensity_zero N _) hmod_b
  have hi_ψ_m := hint_mul_bdd hψ_int (measurable_eulerianDensity_zero N _) hmod_b
  have hi_φ_b := hint_mul_bdd hφ hmeas hmem1
  have hi_ψ_b := hint_mul_bdd hψ_int hmeas hmem1
  have hi_ψ_d := hint_mul_bdd hψ_int (measurable_eulerianDensity_zero N _)
    (fun ξ ↦ eulerianDensity_mem_Icc hN_pos hcfg_d ξ)
  have herr1 : |(∫ ξ, φ ξ * ρMod N ξ) - ∫ ξ, ψ ξ * ρMod N ξ| ≤ ε / 4 := by
    rw [← integral_sub hi_φ_m hi_ψ_m]
    refine (abs_integral_le_integral_abs.trans ?_).trans hφ_ψ
    refine integral_mono (hi_φ_m.sub hi_ψ_m).abs (hφ.sub hψ_int).abs fun ξ ↦ ?_
    dsimp only [Pi.sub_apply]
    rw [← sub_mul, abs_mul, abs_of_nonneg (hmod_b ξ).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hmod_b ξ).2
  have herr4 : |(∫ ξ, ψ ξ * barRho ξ) - ∫ ξ, φ ξ * barRho ξ| ≤ ε / 4 := by
    rw [← integral_sub hi_ψ_b hi_φ_b]
    refine (abs_integral_le_integral_abs.trans ?_).trans hφ_ψ
    refine integral_mono (hi_ψ_b.sub hi_φ_b).abs (hφ.sub hψ_int).abs fun ξ ↦ ?_
    dsimp only [Pi.sub_apply]
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (hmem1 ξ).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hmem1 ξ).2
  have herr3 : |(∫ ξ, ψ ξ * ρDfr N ξ) - ∫ ξ, ψ ξ * barRho ξ| < ε / 4 := by
    rw [← integral_sub hi_ψ_d hi_ψ_b]
    have hle : |∫ ξ, (ψ ξ * ρDfr N ξ - ψ ξ * barRho ξ)| ≤
        Mψ * ∫ ξ, |ρDfr N ξ - barRho ξ| := by
      calc
        |∫ ξ, (ψ ξ * ρDfr N ξ - ψ ξ * barRho ξ)|
          ≤ ∫ ξ, |ψ ξ * ρDfr N ξ - ψ ξ * barRho ξ| := abs_integral_le_integral_abs
        _ ≤ ∫ ξ, Mψ * |ρDfr N ξ - barRho ξ| := by
            refine integral_mono (hi_ψ_d.sub hi_ψ_b).abs
              (((integrable_eulerianDensity N _ 0).sub hint_bar).abs.const_mul Mψ) fun ξ ↦ ?_
            dsimp only [Pi.sub_apply]; rw [← mul_sub, abs_mul]
            exact mul_le_mul_of_nonneg_right (hψ_bdd ξ) (abs_nonneg _)
        _ = Mψ * ∫ ξ, |ρDfr N ξ - barRho ξ| := integral_const_mul _ _
    have hd := hN₁ N hN1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hd
    exact hle.trans_lt ((mul_lt_mul_of_pos_left hd hMψ_pos).trans_eq
      (mul_div_cancel₀ _ hMψ_pos.ne'))
  have hshift_sum : ∑ j : Fin N,
      |modifiedDfrInitialPos barRho N j.castSucc - dfrInitialPos barRho N j.castSucc| ≤
        b₀ - a₀ := by
    rcases N with _ | m
    · exact absurd hN_pos (lt_irrefl 0)
    · rw [Fin.sum_univ_succ]
      have h0_diff : |modifiedDfrInitialPos barRho (m + 1) (0 : Fin (m + 1)).castSucc -
          dfrInitialPos barRho (m + 1) (0 : Fin (m + 1)).castSucc| = 0 := by
        simp [modifiedDfrInitialPos_apply]
      rw [h0_diff, zero_add]
      have hstep_le : ∀ i : Fin m,
          |modifiedDfrInitialPos barRho (m + 1) i.succ.castSucc -
              dfrInitialPos barRho (m + 1) i.succ.castSucc| ≤
            dfrInitialPos barRho (m + 1) i.castSucc.succ -
              dfrInitialPos barRho (m + 1) i.castSucc.castSucc := fun i ↦ by
        have hgap := (hmono_d (Fin.castSucc_lt_succ (i := i.castSucc))).le
        rw [modifiedDfrInitialPos_apply]; split_ifs
        · rw [sub_self, abs_zero]; linarith
        · have hp1 : (⟨i.succ.castSucc.val - 1, by omega⟩ : Fin (m + 2)) =
              i.castSucc.castSucc := Fin.ext (by simp)
          have hp2 : i.succ.castSucc = i.castSucc.succ := Fin.ext (by simp)
          rw [hp1, hp2, show (dfrInitialPos barRho (m + 1) i.castSucc.castSucc +
                dfrInitialPos barRho (m + 1) i.castSucc.succ) / 2 -
              dfrInitialPos barRho (m + 1) i.castSucc.succ =
            -(dfrInitialPos barRho (m + 1) i.castSucc.succ -
                dfrInitialPos barRho (m + 1) i.castSucc.castSucc) / 2 by ring,
            abs_div, abs_neg, abs_of_nonneg (sub_nonneg.mpr hgap), abs_of_pos zero_lt_two]
          linarith
      refine (Finset.sum_le_sum fun i _ ↦ hstep_le i).trans ?_
      have htele := sum_tele_fin (fun k : Fin (m + 1) ↦ dfrInitialPos barRho (m + 1) k.castSucc)
      simp only [Fin.castSucc_zero, Fin.castSucc_succ] at htele
      rw [htele]
      have hle_last : dfrInitialPos barRho (m + 1) (Fin.last m).castSucc ≤
          dfrInitialPos barRho (m + 1) (Fin.last (m + 1)) :=
        hmono_d.monotone (Fin.le_last _)
      linarith [h0_d, hlast_d]
  have hriem_diff : |(∑ j : Fin N, ((1 : ℝ) / N) * ψ (modifiedDfrInitialPos barRho N j.castSucc)) -
      ∑ j : Fin N, ((1 : ℝ) / N) * ψ (dfrInitialPos barRho N j.castSucc)| ≤
        (K : ℝ) * (b₀ - a₀) / N := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j : Fin N,
        |((1 : ℝ) / N) * ψ (modifiedDfrInitialPos barRho N j.castSucc) -
            ((1 : ℝ) / N) * ψ (dfrInitialPos barRho N j.castSucc)| ≤
          ((K : ℝ) / N) *
            |modifiedDfrInitialPos barRho N j.castSucc - dfrInitialPos barRho N j.castSucc| :=
      fun j ↦ by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 : ℝ) / N)]
        have hl := hK_lip.dist_le_mul (modifiedDfrInitialPos barRho N j.castSucc)
          (dfrInitialPos barRho N j.castSucc)
        rw [Real.dist_eq, Real.dist_eq] at hl
        exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by ring)
    calc
      ∑ j : Fin N, |((1 : ℝ) / N) * ψ (modifiedDfrInitialPos barRho N j.castSucc) -
          ((1 : ℝ) / N) * ψ (dfrInitialPos barRho N j.castSucc)|
        ≤ ∑ j : Fin N, ((K : ℝ) / N) *
            |modifiedDfrInitialPos barRho N j.castSucc - dfrInitialPos barRho N j.castSucc| :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ((K : ℝ) / N) * ∑ j : Fin N,
            |modifiedDfrInitialPos barRho N j.castSucc - dfrInitialPos barRho N j.castSucc| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((K : ℝ) / N) * (b₀ - a₀) :=
          mul_le_mul_of_nonneg_left hshift_sum (by positivity)
      _ = (K : ℝ) * (b₀ - a₀) / N := by ring
  have herr2 : |(∫ ξ, ψ ξ * ρMod N ξ) - ∫ ξ, ψ ξ * ρDfr N ξ| < ε / 4 := by
    have hb1 := abs_integral_mul_eulerian_sub_riemann hN_pos hmono_m hK_lip
    rw [h0_m, hlast_m] at hb1
    have hb2 := abs_integral_mul_eulerian_sub_riemann hN_pos hmono_d hK_lip
    rw [h0_d, hlast_d] at hb2
    let R_m := ∑ j : Fin N, ((1 : ℝ) / N) * ψ (modifiedDfrInitialPos barRho N j.castSucc)
    let R_d := ∑ j : Fin N, ((1 : ℝ) / N) * ψ (dfrInitialPos barRho N j.castSucc)
    have htri1 := abs_sub_le (∫ ξ, ψ ξ * ρMod N ξ) R_m (∫ ξ, ψ ξ * ρDfr N ξ)
    have htri2 := abs_sub_le R_m R_d (∫ ξ, ψ ξ * ρDfr N ξ)
    rw [abs_sub_comm R_d] at htri2
    have hle_3 : |(∫ ξ, ψ ξ * ρMod N ξ) - ∫ ξ, ψ ξ * ρDfr N ξ| ≤
        3 * (K : ℝ) * (b₀ - a₀) / N := by
      have hsum3 : (K : ℝ) * (b₀ - a₀) / N + (K : ℝ) * (b₀ - a₀) / N +
          (K : ℝ) * (b₀ - a₀) / N = 3 * (K : ℝ) * (b₀ - a₀) / N := by ring
      linarith
    have hd2 := hN₂ N hN2
    have hlt_S := (densityMeasure_support_props hmeas hmem1 hsupp hmass).2.2.2.1
    have hnn_3 : 0 ≤ 3 * (K : ℝ) * (b₀ - a₀) / N :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (NNReal.coe_nonneg K))
        (sub_pos.mpr hlt_S).le) (Nat.cast_nonneg N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_3] at hd2
    exact hle_3.trans_lt hd2
  rw [Real.dist_eq]
  have ht1 := abs_sub_le (∫ ξ, φ ξ * ρMod N ξ) (∫ ξ, ψ ξ * ρMod N ξ) (∫ ξ, φ ξ * barRho ξ)
  have ht2 := abs_sub_le (∫ ξ, ψ ξ * ρMod N ξ) (∫ ξ, ψ ξ * ρDfr N ξ) (∫ ξ, φ ξ * barRho ξ)
  have ht3 := abs_sub_le (∫ ξ, ψ ξ * ρDfr N ξ) (∫ ξ, ψ ξ * barRho ξ) (∫ ξ, φ ξ * barRho ξ)
  linarith

/-- Quantitative $L^1(\mathbb{R})$ separation: for every $N > 2$,
$\|\tilde{\rho}^{E,N}(0) - \rho^{E,N}(0)\|_{L^1(\mathbb{R})} > 1 / 8$. -/
theorem l1_modifiedDfr_sub_dfr_gt {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 (1 / 2)) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) {N : ℕ} (hN : 2 < N) :
    (1 : ℝ) / 8 <
      ∫ ξ, |eulerianDensity N (fun _ ↦ modifiedDfrInitialPos barRho N) 0 ξ -
        eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0 ξ| := by
  have hN_pos : 0 < N := by omega
  have hmem1 : ∀ x, barRho x ∈ Icc 0 1 := fun x ↦ ⟨(hmem x).1, (hmem x).2.trans (by norm_num)⟩
  obtain ⟨_, _, _, hprops⟩ := dfrInitialPos_props hmeas hmem1 hsupp hmass
  obtain ⟨hmod_props, _⟩ := modifiedDfrInitialPos_isInitialVehicleConfig hmeas hmem hsupp hmass
  obtain ⟨_, _, hmono_d, _, _, _⟩ := hprops N hN_pos
  obtain ⟨_, _, hmono_m, _⟩ := hmod_props N hN_pos
  let x₀ := dfrInitialPos barRho N
  let xMod := modifiedDfrInitialPos barRho N
  let diff : ℝ → ℝ := fun ξ ↦
    |eulerianDensity N (fun _ ↦ xMod) 0 ξ - eulerianDensity N (fun _ ↦ x₀) 0 ξ|
  have hdiff_int : Integrable diff volume :=
    ((integrable_eulerianDensity N _ 0).sub (integrable_eulerianDensity N _ 0)).abs
  let m : ℕ := N / 2
  let jEven : Fin m → Fin N := fun k ↦ ⟨2 * k.val, by omega⟩
  let J : Fin m → Set ℝ := fun k ↦ Ico (xMod (jEven k).castSucc) (xMod (jEven k).succ)
  have hJ_endpoints : ∀ k : Fin m,
      xMod (jEven k).castSucc = x₀ (jEven k).castSucc ∧
      xMod (jEven k).succ = (x₀ (jEven k).castSucc + x₀ (jEven k).succ) / 2 := fun k ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [xMod, x₀]
      rw [modifiedDfrInitialPos_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨k.val, by simp [jEven]; ring⟩) h]
    · have hodd : ¬ Even (jEven k).succ.val := by
        rw [Nat.even_iff]; simp only [jEven, Fin.val_succ]; omega
      have hneN : (jEven k).succ.val ≠ N := by
        simp only [jEven, Fin.val_succ]; omega
      dsimp only [xMod, x₀]
      rw [modifiedDfrInitialPos_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hodd, hneN⟩)]
      have hpred : (⟨(jEven k).succ.val - 1, by omega⟩ : Fin (N + 1)) = (jEven k).castSucc :=
        Fin.ext (by simp [jEven])
      rw [hpred]
  have hJ_sub : ∀ k : Fin m, J k ⊆ Ico (x₀ (jEven k).castSucc) (x₀ (jEven k).succ) :=
    fun k ξ hξ ↦ by
      obtain ⟨he1, he2⟩ := hJ_endpoints k
      have hlt : x₀ (jEven k).castSucc < x₀ (jEven k).succ := hmono_d Fin.castSucc_lt_succ
      exact ⟨he1 ▸ hξ.1, (he2 ▸ hξ.2).trans (by linarith)⟩
  have hJ_disj : Pairwise (Disjoint on J) := fun k₁ k₂ hk ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
    have hs1 := hJ_sub k₁ h1; have hs2 := hJ_sub k₂ h2
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hle : x₀ (jEven k₁).succ ≤ x₀ (jEven k₂).castSucc :=
        hmono_d.monotone (Fin.mk_le_mk.mpr (by dsimp [jEven]; omega))
      linarith [hs1.2, hs2.1]
    · have hle : x₀ (jEven k₂).succ ≤ x₀ (jEven k₁).castSucc :=
        hmono_d.monotone (Fin.mk_le_mk.mpr (by dsimp [jEven]; omega))
      linarith [hs2.2, hs1.1]
  have hJ_int : ∀ k : Fin m, ∫ ξ in J k, diff ξ = 1 / (2 * (N : ℝ)) := fun k ↦ by
    obtain ⟨he1, he2⟩ := hJ_endpoints k
    have hlt_d : x₀ (jEven k).castSucc < x₀ (jEven k).succ := hmono_d Fin.castSucc_lt_succ
    have hgap_d : 0 < x₀ (jEven k).succ - x₀ (jEven k).castSucc := sub_pos.mpr hlt_d
    have hlen_m : xMod (jEven k).succ - xMod (jEven k).castSucc =
        (x₀ (jEven k).succ - x₀ (jEven k).castSucc) / 2 := by rw [he1, he2]; ring
    have hval : ∀ ξ ∈ J k, diff ξ = ((1 : ℝ) / N) /
        (x₀ (jEven k).succ - x₀ (jEven k).castSucc) := fun ξ hξ ↦ by
      dsimp only [diff]
      rw [eulerianDensity_of_mem_Ico (x := fun _ ↦ xMod) (t := 0) hmono_m hξ,
        eulerianDensity_of_mem_Ico (x := fun _ ↦ x₀) (t := 0) hmono_d (hJ_sub k hξ),
        discreteDensity_apply, discreteDensity_apply, hlen_m,
        show ((1 : ℝ) / N) / ((x₀ (jEven k).succ - x₀ (jEven k).castSucc) / 2) -
            ((1 : ℝ) / N) / (x₀ (jEven k).succ - x₀ (jEven k).castSucc) =
          ((1 : ℝ) / N) / (x₀ (jEven k).succ - x₀ (jEven k).castSucc) by
          field_simp [hgap_d.ne']; ring,
        abs_of_pos (div_pos (by positivity) hgap_d)]
    rw [setIntegral_congr_fun measurableSet_Ico hval, setIntegral_const, Real.volume_real_Ico,
      hlen_m, max_eq_left (half_pos hgap_d).le, smul_eq_mul]
    field_simp [hgap_d.ne', (Nat.cast_pos.mpr hN_pos : (0 : ℝ) < N).ne']
  have hsum_le : (∑ k : Fin m, ∫ ξ in J k, diff ξ) ≤ ∫ ξ, diff ξ := by
    rw [← integral_iUnion_fintype (fun _ ↦ measurableSet_Ico) hJ_disj
      (fun _ ↦ hdiff_int.integrableOn)]
    exact setIntegral_le_integral (s := ⋃ k : Fin m, J k) hdiff_int
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hsum_val : (∑ k : Fin m, ∫ ξ in J k, diff ξ) = (m : ℝ) / (2 * (N : ℝ)) := by
    simp only [hJ_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hm_ge : ((N : ℝ) - 1) / 2 ≤ (m : ℝ) := by
    have hnat : N ≤ 2 * m + 1 := by dsimp [m]; omega
    have hreal : (N : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hgt : (1 : ℝ) / 8 < (m : ℝ) / (2 * (N : ℝ)) := by
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hN_pos_r : (0 : ℝ) < 2 * N := by positivity
    calc
      (1 : ℝ) / 8 < ((N : ℝ) - 1) / (4 * (N : ℝ)) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      _ = (((N : ℝ) - 1) / 2) / (2 * (N : ℝ)) := by ring
      _ ≤ (m : ℝ) / (2 * (N : ℝ)) := div_le_div_of_nonneg_right hm_ge hN_pos_r.le
  exact hgt.trans_le (hsum_val ▸ hsum_le)

/-- Proposition 4.6(ii): along every strictly increasing
subsequence $N_k$, the modified Eulerian discrete density $\tilde{\rho}^{E,N_k}(0)$ fails to
converge to $\bar{\rho}$ in $L^1(\mathbb{R})$. -/
theorem not_tendsto_l1_subseq_modifiedDfr {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 (1 / 2)) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ¬ Tendsto (fun k ↦ ∫ ξ,
        |eulerianDensity (φ k) (fun _ ↦ modifiedDfrInitialPos barRho (φ k)) 0 ξ - barRho ξ|)
      atTop (𝓝 0) := by
  intro hconv_mod
  have hmem1 : ∀ x, barRho x ∈ Icc 0 1 := fun x ↦ ⟨(hmem x).1, (hmem x).2.trans (by norm_num)⟩
  have hint_bar := integrable_of_compact_bounds hmeas hmem1 hsupp
  have hconv_dfr := (dfr_eulerianDensity_tendsto_l1 hmeas hmem1 hsupp hmass).comp hφ.tendsto_atTop
  have hsum_conv : Tendsto (fun k ↦
      (∫ ξ, |eulerianDensity (φ k) (fun _ ↦ modifiedDfrInitialPos barRho (φ k)) 0 ξ - barRho ξ|) +
      ∫ ξ, |eulerianDensity (φ k) (fun _ ↦ dfrInitialPos barRho (φ k)) 0 ξ - barRho ξ|)
      atTop (𝓝 0) := by
    simpa using hconv_mod.add hconv_dfr
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hsum_conv (1 / 8) (by norm_num)
  let k := max K₀ 3
  have hk_gt2 : 2 < φ k := lt_of_lt_of_le (by omega : 2 < k) (hφ.id_le k)
  have hsep := l1_modifiedDfr_sub_dfr_gt hmeas hmem hsupp hmass hk_gt2
  have hi1 : Integrable (fun ξ ↦
      |eulerianDensity (φ k) (fun _ ↦ modifiedDfrInitialPos barRho (φ k)) 0 ξ - barRho ξ|)
      volume := ((integrable_eulerianDensity _ _ 0).sub hint_bar).abs
  have hi2 : Integrable (fun ξ ↦
      |eulerianDensity (φ k) (fun _ ↦ dfrInitialPos barRho (φ k)) 0 ξ - barRho ξ|) volume :=
    ((integrable_eulerianDensity _ _ 0).sub hint_bar).abs
  have htri : ∫ ξ,
      |eulerianDensity (φ k) (fun _ ↦ modifiedDfrInitialPos barRho (φ k)) 0 ξ -
        eulerianDensity (φ k) (fun _ ↦ dfrInitialPos barRho (φ k)) 0 ξ| ≤
      (∫ ξ, |eulerianDensity (φ k) (fun _ ↦ modifiedDfrInitialPos barRho (φ k)) 0 ξ - barRho ξ|) +
      ∫ ξ, |eulerianDensity (φ k) (fun _ ↦ dfrInitialPos barRho (φ k)) 0 ξ - barRho ξ| := by
    rw [← integral_add hi1 hi2]
    refine integral_mono
      (((integrable_eulerianDensity _ _ 0).sub (integrable_eulerianDensity _ _ 0)).abs)
      (hi1.add hi2) fun ξ ↦ ?_
    dsimp only [Pi.add_apply]
    have h := abs_sub_le (eulerianDensity (φ k) (fun _ ↦ modifiedDfrInitialPos barRho (φ k)) 0 ξ)
      (barRho ξ) (eulerianDensity (φ k) (fun _ ↦ dfrInitialPos barRho (φ k)) 0 ξ)
    rwa [abs_sub_comm (barRho ξ)] at h
  have hlt := hK₀ k (le_max_left K₀ 3)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
    (integral_nonneg fun _ ↦ abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _))] at hlt
  linarith

/-- Subsequence-strong form of Proposition 4.6(iii): along every
strictly increasing subsequence $N_k$, the discrete total variation of $\tilde{\rho}^{E,N_k}(0)$ is
unbounded above. -/
theorem not_bddAbove_tv_subseq_modifiedDfr {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 (1 / 2)) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ¬ BddAbove (range fun k ↦
        discreteTotalVariation (φ k) (fun _ ↦ modifiedDfrInitialPos barRho (φ k)) 0) := by
  rintro ⟨C, hC⟩
  have hmem1 : ∀ x, barRho x ∈ Icc 0 1 := fun x ↦ ⟨(hmem x).1, (hmem x).2.trans (by norm_num)⟩
  obtain ⟨hmod_props, _⟩ := modifiedDfrInitialPos_isInitialVehicleConfig hmeas hmem hsupp hmass
  have hws := (tendstoWeakStarLInf_iff _ _).mp
    (tendstoWeakStarLInf_modifiedDfr hmeas hmem hsupp hmass) |>.2.2
  have hae_out := ae_zero_compl_Icc_support hmeas hmem1 hsupp hmass
  let S := Measure.support (densityMeasure barRho)
  let a₀ := sInf S; let b₀ := sSup S
  let φ1 : ℕ → ℕ := fun k ↦ φ (k + 1)
  have hφ1_mono : StrictMono φ1 := hφ.comp (fun _ _ hab ↦ Nat.add_lt_add_right hab 1)
  have hφ1_pos : ∀ k, 0 < φ1 k := fun k ↦ lt_of_lt_of_le (Nat.succ_pos k) (hφ.id_le (k + 1))
  let f : ℕ → ℝ → ℝ := fun k ↦
    eulerianDensity (φ1 k) (fun _ ↦ modifiedDfrInitialPos barRho (φ1 k)) 0
  have hf_b : ∀ k ξ, f k ξ ∈ Icc 0 1 :=
    fun k ξ ↦ eulerianDensity_mem_Icc (hφ1_pos k) (hmod_props (φ1 k) (hφ1_pos k)).2.2.2 ξ
  have hf_out : ∀ k, ∀ ξ ∉ Icc a₀ b₀, f k ξ = 0 := fun k ξ hξ ↦ by
    obtain ⟨h0, hlast, hmono, _⟩ := hmod_props (φ1 k) (hφ1_pos k)
    have h0_a : modifiedDfrInitialPos barRho (φ1 k) 0 = a₀ := h0
    have hlast_b : modifiedDfrInitialPos barRho (φ1 k) (Fin.last (φ1 k)) = b₀ := hlast
    exact eulerianDensity_of_notMem_Ico
      (x := fun _ ↦ modifiedDfrInitialPos barRho (φ1 k)) (t := 0) hmono
      fun hm ↦ hξ ⟨h0_a ▸ hm.1, hlast_b ▸ hm.2.le⟩
  let V : ℝ≥0 := Real.toNNReal (max C 0)
  have hM0 : ∀ k, ‖f k 0‖ ≤ (1 : ℝ) := fun k ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_b k 0).1]; exact (hf_b k 0).2
  have hV_le : ∀ k, eVariationOn (f k) univ ≤ V := fun k ↦ by
    obtain ⟨_, _, hmono, _⟩ := hmod_props (φ1 k) (hφ1_pos k)
    have hmono_x : StrictMono ((fun _ : ℝ ↦ modifiedDfrInitialPos barRho (φ1 k)) 0) := hmono
    dsimp only [f]
    rw [eVariationOn_eulerianDensity_univ (hφ1_pos k) hmono_x,
      ← discreteTotalVariation_of_pos (hφ1_pos k)]
    have hCk : discreteTotalVariation (φ1 k)
        (fun _ ↦ modifiedDfrInitialPos barRho (φ1 k)) 0 ≤ max C 0 :=
      (hC ⟨k + 1, rfl⟩).trans (le_max_left C 0)
    exact ENNReal.ofReal_le_ofReal hCk
  obtain ⟨ψ, g, hψ_mono, _, hconv_pt, _, _⟩ :=
    BoundedVariationOn.exists_subseq_tendsto_univ (x₀ := 0) hM0 hV_le
  have hg_meas : Measurable g := measurable_of_tendsto_metrizable
    (fun m ↦ measurable_eulerianDensity_zero (φ1 (ψ m)) _) (tendsto_pi_nhds.mpr hconv_pt)
  have hg_b : ∀ ξ, g ξ ∈ Icc 0 1 := fun ξ ↦
    isClosed_Icc.mem_of_tendsto (hconv_pt ξ) (Eventually.of_forall fun m ↦ hf_b (ψ m) ξ)
  have hg_out : ∀ ξ ∉ Icc a₀ b₀, g ξ = 0 := fun ξ hξ ↦
    tendsto_nhds_unique (hconv_pt ξ)
      (tendsto_const_nhds.congr fun m ↦ (hf_out (ψ m) ξ hξ).symm)
  have hg_int : Integrable g volume := integrable_of_compact_bounds hg_meas hg_b
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
      by_contra fun hni ↦ hx (hg_out x hni))
  let dom : ℝ → ℝ := indicator (Icc a₀ b₀) (fun _ ↦ (1 : ℝ))
  have hdom_int : Integrable dom volume :=
    (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  have hl1_g : Tendsto (fun m ↦ ∫ ξ, |f (ψ m) ξ - g ξ|) atTop (𝓝 0) := by
    have hmeas_F : ∀ m, AEStronglyMeasurable (fun ξ ↦ |f (ψ m) ξ - g ξ|) volume := fun m ↦
      (continuous_abs.measurable.comp
        ((measurable_eulerianDensity_zero _ _).sub hg_meas)).aestronglyMeasurable
    have h_bd : ∀ m, ∀ᵐ ξ ∂volume, ‖|f (ψ m) ξ - g ξ|‖ ≤ dom ξ := fun m ↦
      Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        by_cases hξ : ξ ∈ Icc a₀ b₀
        · rw [show dom ξ = 1 from indicator_of_mem hξ _]
          exact abs_sub_le_iff.mpr
            ⟨by linarith [(hf_b (ψ m) ξ).2, (hg_b ξ).1],
             by linarith [(hg_b ξ).2, (hf_b (ψ m) ξ).1]⟩
        · rw [show dom ξ = 0 from indicator_of_notMem hξ _, hf_out (ψ m) ξ hξ,
            hg_out ξ hξ, sub_self, abs_zero]
    have h_lim : ∀ᵐ ξ ∂volume, Tendsto (fun m ↦ |f (ψ m) ξ - g ξ|) atTop (𝓝 0) :=
      Eventually.of_forall fun ξ ↦ by
        simpa [sub_self, abs_zero] using ((hconv_pt ξ).sub (tendsto_const_nhds (x := g ξ))).abs
    simpa using tendsto_integral_of_dominated_convergence dom hmeas_F hdom_int h_bd h_lim
  let θ : ℝ → ℝ := indicator (Icc a₀ b₀) (fun ξ ↦ if barRho ξ ≤ g ξ then (1 : ℝ) else -1)
  have hθ_meas : Measurable θ :=
    (Measurable.ite (measurableSet_le hmeas hg_meas) measurable_const measurable_const).indicator
      measurableSet_Icc
  have hθ_abs : ∀ ξ, |θ ξ| ≤ 1 := fun ξ ↦ by
    dsimp only [θ]
    by_cases hξ : ξ ∈ Icc a₀ b₀
    · rw [indicator_of_mem hξ]; split_ifs <;> norm_num
    · rw [indicator_of_notMem hξ, abs_zero]; norm_num
  have hθ_int : Integrable θ volume := hdom_int.mono' hθ_meas.aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      dsimp only [θ, dom]
      by_cases hξ : ξ ∈ Icc a₀ b₀
      · rw [indicator_of_mem hξ, indicator_of_mem hξ, Real.norm_eq_abs]; split_ifs <;> norm_num
      · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, norm_zero])
  have hθ_lim1 : Tendsto (fun m ↦ ∫ ξ, θ ξ * f (ψ m) ξ) atTop (𝓝 (∫ ξ, θ ξ * barRho ξ)) :=
    (hws θ hθ_int).comp (hφ1_mono.comp hψ_mono).tendsto_atTop
  have hθ_lim2 : Tendsto (fun m ↦ ∫ ξ, θ ξ * f (ψ m) ξ) atTop (𝓝 (∫ ξ, θ ξ * g ξ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hl1_g ε hε
    refine eventually_atTop.mpr ⟨M₀, fun m hm ↦ ?_⟩
    have hi_f : Integrable (fun ξ ↦ θ ξ * f (ψ m) ξ) volume :=
      hθ_int.mono (hθ_meas.mul (measurable_eulerianDensity_zero _ _)).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hf_b (ψ m) ξ).1]
          exact mul_le_of_le_one_right (abs_nonneg (θ ξ)) (hf_b (ψ m) ξ).2)
    have hi_g : Integrable (fun ξ ↦ θ ξ * g ξ) volume :=
      hθ_int.mono (hθ_meas.mul hg_meas).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hg_b ξ).1]
          exact mul_le_of_le_one_right (abs_nonneg (θ ξ)) (hg_b ξ).2)
    rw [Real.dist_eq, ← integral_sub hi_f hi_g]
    have hle : |∫ ξ, (θ ξ * f (ψ m) ξ - θ ξ * g ξ)| ≤ ∫ ξ, |f (ψ m) ξ - g ξ| := by
      refine abs_integral_le_integral_abs.trans (integral_mono (hi_f.sub hi_g).abs
        (((integrable_eulerianDensity _ _ 0).sub hg_int).abs) fun ξ ↦ ?_)
      dsimp only [Pi.sub_apply]; rw [← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hθ_abs ξ) (abs_nonneg _)).trans_eq (one_mul _)
    have hd := hM₀ m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hd
    exact hle.trans_lt hd
  have hθ_eq : ∫ ξ, θ ξ * g ξ = ∫ ξ, θ ξ * barRho ξ := tendsto_nhds_unique hθ_lim2 hθ_lim1
  have hint_bar := integrable_of_compact_bounds hmeas hmem1 hsupp
  have hg_bar_zero : ∫ ξ, |g ξ - barRho ξ| = 0 := by
    have hi_θg : Integrable (fun ξ ↦ θ ξ * g ξ) volume :=
      hθ_int.mono (hθ_meas.mul hg_meas).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hg_b ξ).1]
          exact mul_le_of_le_one_right (abs_nonneg (θ ξ)) (hg_b ξ).2)
    have hi_θb : Integrable (fun ξ ↦ θ ξ * barRho ξ) volume :=
      hθ_int.mono (hθ_meas.mul hmeas).aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hmem1 ξ).1]
          exact mul_le_of_le_one_right (abs_nonneg (θ ξ)) (hmem1 ξ).2)
    have hae_congr : (fun ξ ↦ |g ξ - barRho ξ|) =ᵐ[volume]
        fun ξ ↦ θ ξ * g ξ - θ ξ * barRho ξ := by
      filter_upwards [hae_out] with ξ hξ_out
      dsimp only [θ]
      by_cases hξ : ξ ∈ Icc a₀ b₀
      · rw [indicator_of_mem hξ]; split_ifs with hle
        · rw [one_mul, one_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
        · rw [neg_one_mul, neg_one_mul, abs_of_nonpos (sub_nonpos.mpr (not_le.mp hle).le)]
          ring
      · rw [indicator_of_notMem hξ, hg_out ξ hξ, hξ_out hξ]; simp
    rw [integral_congr_ae hae_congr, integral_sub hi_θg hi_θb, hθ_eq, sub_self]
  have hl1_bar : Tendsto (fun m ↦ ∫ ξ, |f (ψ m) ξ - barRho ξ|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hl1_g
    have htri : ∫ ξ, |f (ψ m) ξ - barRho ξ| ≤
        (∫ ξ, |f (ψ m) ξ - g ξ|) + ∫ ξ, |g ξ - barRho ξ| := by
      have hf_int : Integrable (f (ψ m)) volume := integrable_eulerianDensity (φ1 (ψ m)) _ 0
      have hi1 : Integrable (fun ξ ↦ |f (ψ m) ξ - g ξ|) volume := (hf_int.sub hg_int).abs
      have hi2 : Integrable (fun ξ ↦ |g ξ - barRho ξ|) volume := (hg_int.sub hint_bar).abs
      have hi3 : Integrable (fun ξ ↦ |f (ψ m) ξ - barRho ξ|) volume := (hf_int.sub hint_bar).abs
      rw [← integral_add hi1 hi2]
      refine integral_mono hi3 (hi1.add hi2) fun ξ ↦ ?_
      dsimp only [Pi.add_apply]
      exact abs_sub_le (f (ψ m) ξ) (g ξ) (barRho ξ)
    linarith [hg_bar_zero]
  exact not_tendsto_l1_subseq_modifiedDfr hmeas hmem hsupp hmass
    (φ1 ∘ ψ) (hφ1_mono.comp hψ_mono) hl1_bar

/-- Proposition 4.6(iii): the sequence of initial discrete total
variations $\mathrm{TV}(\tilde{\rho}^{E,N}(0); \mathbb{R})$ is unbounded above. -/
theorem not_bddAbove_tv_modifiedDfr {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 (1 / 2)) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) :
    ¬ BddAbove (range fun N ↦
        discreteTotalVariation N (fun _ ↦ modifiedDfrInitialPos barRho N) 0) :=
  not_bddAbove_tv_subseq_modifiedDfr hmeas hmem hsupp hmass id strictMono_id

/-- Proposition 4.6: bundled weak-star $L^\infty$ convergence,
subsequence $L^1$ non-convergence, and unbounded discrete total variation for
`modifiedDfrInitialPos`. -/
theorem modifiedDfr_props {barRho : ℝ → ℝ} (hmeas : Measurable barRho)
    (hmem : ∀ x, barRho x ∈ Icc 0 (1 / 2)) (hsupp : HasCompactSupport barRho)
    (hmass : ∫ x, barRho x = 1) :
    TendstoWeakStarLInf
        (fun N ξ ↦ eulerianDensity N (fun _ ↦ modifiedDfrInitialPos barRho N) 0 ξ) barRho ∧
      (∀ φ : ℕ → ℕ, StrictMono φ →
        ¬ Tendsto (fun k ↦ ∫ ξ,
            |eulerianDensity (φ k) (fun _ ↦ modifiedDfrInitialPos barRho (φ k)) 0 ξ - barRho ξ|)
          atTop (𝓝 0)) ∧
      ¬ BddAbove (range fun N ↦
          discreteTotalVariation N (fun _ ↦ modifiedDfrInitialPos barRho N) 0) :=
  ⟨tendstoWeakStarLInf_modifiedDfr hmeas hmem hsupp hmass,
    not_tendsto_l1_subseq_modifiedDfr hmeas hmem hsupp hmass,
    not_bddAbove_tv_modifiedDfr hmeas hmem hsupp hmass⟩

/-! ### Remark 4.7: Bonzani--Mussone exponential velocity analysis -/

/-- Exact derivative of `bonzaniMussoneVel` for $\rho < 1$:
$v'(\rho) = -v(\rho) / (1 - \rho)^2$. -/
theorem bonzaniMussoneVel_hasDerivAt {ρ : ℝ} (hρ : ρ < 1) :
    HasDerivAt bonzaniMussoneVel (-bonzaniMussoneVel ρ / (1 - ρ) ^ 2) ρ := by
  have hne : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ.ne
  have hquot : HasDerivAt (fun x : ℝ ↦ x / (x - 1)) (-1 / (ρ - 1) ^ 2) ρ := by
    have hd := (hasDerivAt_id' ρ).div ((hasDerivAt_id' ρ).sub_const 1) hne
    exact hd.congr_deriv (by ring)
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x / (x - 1)))
      (-bonzaniMussoneVel ρ / (1 - ρ) ^ 2) ρ := by
    have hd := hquot.exp
    refine hd.congr_deriv ?_
    rw [bonzaniMussoneVel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hρ h]
    ring
  have hev : (fun x : ℝ ↦ Real.exp (x / (x - 1))) =ᶠ[𝓝 ρ] bonzaniMussoneVel := by
    filter_upwards [Iio_mem_nhds hρ] with x (hx : x < 1)
    rw [bonzaniMussoneVel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  exact hexp.congr_of_eventuallyEq hev.symm

/-- Exact derivative $v'(1) = 0$ of `bonzaniMussoneVel` at the jam density $\rho = 1$. -/
theorem bonzaniMussoneVel_hasDerivAt_one :
    HasDerivAt bonzaniMussoneVel 0 1 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hsq : ∀ t : ℝ, ‖t⁻¹ • (bonzaniMussoneVel (1 + t) - bonzaniMussoneVel 1)‖ ≤
      2 * Real.exp 1 * |t| := fun t ↦ by
    rw [smul_eq_mul, bonzaniMussoneVel_apply (ρ := 1),
      ite_eq_right_iff.mpr fun h : (1 : ℝ) < 1 ↦ False.elim (lt_irrefl 1 h), sub_zero,
      Real.norm_eq_abs, abs_mul, abs_inv]
    by_cases ht : t < 0
    · have h1t : 1 + t < 1 := by linarith
      rw [bonzaniMussoneVel_apply, ite_eq_left_iff.mpr fun h ↦ absurd h1t h,
        abs_of_pos (Real.exp_pos _)]
      let u : ℝ := -1 / t
      have hu_pos : 0 < u := div_pos_of_neg_of_neg neg_one_lt_zero ht
      have harg : (1 + t) / (1 + t - 1) = 1 - u := by
        dsimp only [u]; field_simp [ht.ne]; ring
      have hexp_ge : u ^ 2 / 2 ≤ Real.exp u := by
        have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
          pow_zero, pow_one, div_one, zero_add] at hsum
        linarith
      have hbd : Real.exp (1 - u) ≤ 2 * Real.exp 1 * t ^ 2 := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
        calc
          Real.exp 1 * (Real.exp u)⁻¹
            ≤ Real.exp 1 * (u ^ 2 / 2)⁻¹ :=
              mul_le_mul_of_nonneg_left
                (inv_anti₀ (by positivity) hexp_ge) (Real.exp_pos 1).le
          _ = 2 * Real.exp 1 * t ^ 2 := by
              dsimp only [u]; field_simp [ht.ne]
      have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht.ne
      calc
        |t|⁻¹ * Real.exp ((1 + t) / (1 + t - 1))
          = |t|⁻¹ * Real.exp (1 - u) := by rw [harg]
        _ ≤ |t|⁻¹ * (2 * Real.exp 1 * t ^ 2) :=
            mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (abs_nonneg t))
        _ = 2 * Real.exp 1 * |t| := by
            rw [← sq_abs t]; field_simp [ht_abs]
    · have h1t : ¬ 1 + t < 1 := by linarith
      rw [bonzaniMussoneVel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1t, abs_zero, mul_zero]
      positivity
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hlim : Tendsto (fun t : ℝ ↦ 2 * Real.exp 1 * |t|) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ 2 * Real.exp 1 * |t|) :=
      continuous_const.mul continuous_abs
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with t ht
  rw [dist_zero_right] at ht ⊢
  rw [Real.norm_of_nonneg (by positivity)] at ht
  exact (hsq t).trans_lt ht

/-- Identity $\rho v'(\rho) = -\rho v(\rho) / (1 - \rho)^2$ on $[0, 1]$ (Eq. (4.35),
`main.tex:2665`, Remark 4.7; at $\rho = 1$ both sides vanish). -/
theorem bonzaniMussoneVel_mul_deriv_eq {ρ : ℝ} (hρ : ρ ≤ 1) :
    ρ * deriv bonzaniMussoneVel ρ = -ρ * bonzaniMussoneVel ρ / (1 - ρ) ^ 2 := by
  rcases hρ.eq_or_lt with rfl | hlt
  · rw [bonzaniMussoneVel_hasDerivAt_one.deriv, mul_zero, sub_self, zero_pow two_ne_zero, div_zero]
  · rw [(bonzaniMussoneVel_hasDerivAt hlt).deriv]; ring

private lemma hasDerivAt_mul_deriv_bonzaniMussone {ρ : ℝ} (hρ : ρ < 1) :
    HasDerivAt (fun x ↦ x * deriv bonzaniMussoneVel x)
      ((ρ ^ 2 + ρ - 1) * Real.exp (ρ / (ρ - 1)) / (1 - ρ) ^ 4) ρ := by
  have h1m : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.ne'
  have hm1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ.ne
  have hev : (fun x : ℝ ↦ (-x / (1 - x) ^ 2) * Real.exp (x / (x - 1))) =ᶠ[𝓝 ρ]
      fun x ↦ x * deriv bonzaniMussoneVel x := by
    filter_upwards [Iio_mem_nhds hρ] with x (hx : x < 1)
    rw [(bonzaniMussoneVel_hasDerivAt hx).deriv, bonzaniMussoneVel_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    ring
  have hd_rat : HasDerivAt (fun x : ℝ ↦ -x / (1 - x) ^ 2)
      (-(1 + ρ) / (1 - ρ) ^ 3) ρ := by
    have hsub1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - ρ) * (-1)) ρ :=
      (((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id' ρ)).pow 2).congr_deriv
        (by dsimp only [Pi.sub_apply]; ring)
    have hd := (hasDerivAt_id' ρ).neg.div hsub1 (pow_ne_zero 2 h1m)
    refine hd.congr_deriv ?_
    dsimp only [Pi.neg_apply]; field_simp [h1m]; ring
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (x / (x - 1)))
      (-Real.exp (ρ / (ρ - 1)) / (1 - ρ) ^ 2) ρ := by
    have hq := ((hasDerivAt_id' ρ).div ((hasDerivAt_id' ρ).sub_const 1) hm1).exp
    refine hq.congr_deriv ?_
    dsimp only [Pi.div_apply]; field_simp [h1m, hm1]; ring
  have hd_prod := hd_rat.mul hd_exp
  refine (hd_prod.congr_deriv ?_).congr_of_eventuallyEq hev.symm
  field_simp [h1m]; ring

/-- Remark 4.7: $\rho \mapsto \rho v'(\rho)$ is strictly
decreasing (hence non-increasing) on $[0, \frac{\sqrt{5}-1}{2}]$. -/
theorem bonzaniMussoneVel_inflection_anti :
    AntitoneOn (fun ρ ↦ ρ * deriv bonzaniMussoneVel ρ)
      (Icc 0 ((Real.sqrt 5 - 1) / 2)) := by
  let φ_gold : ℝ := (Real.sqrt 5 - 1) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_lt1 : φ_gold < 1 := by
    have hs5 : Real.sqrt 5 < 3 := by
      nlinarith [hsq5, Real.sqrt_nonneg 5]
    dsimp [φ_gold]; linarith
  have hdiff : DifferentiableOn ℝ (fun ρ ↦ ρ * deriv bonzaniMussoneVel ρ) (Icc 0 φ_gold) :=
    fun ρ hρ ↦ by
      have hd := hasDerivAt_mul_deriv_bonzaniMussone (hρ.2.trans_lt hφ_lt1)
      exact hd.differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 φ_gold) hdiff.continuousOn
    (hdiff.mono interior_subset) fun ρ hρ ↦ ?_
  rw [interior_Icc] at hρ
  have hρ_lt1 : ρ < 1 := hρ.2.trans hφ_lt1
  rw [(hasDerivAt_mul_deriv_bonzaniMussone hρ_lt1).deriv]
  have hquad_neg : ρ ^ 2 + ρ - 1 ≤ 0 := by
    have hfac : ρ ^ 2 + ρ - 1 = (ρ - φ_gold) * (ρ + (Real.sqrt 5 + 1) / 2) := by
      dsimp only [φ_gold]; nlinarith [hsq5]
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hρ.2])
      (by linarith [Real.sqrt_nonneg 5, hρ.1])
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hquad_neg (Real.exp_pos _).le) (by positivity)

/-- Remark 4.7: $\rho \mapsto \rho v'(\rho)$ is strictly
increasing on $[\frac{\sqrt{5}-1}{2}, 1]$. -/
theorem bonzaniMussoneVel_inflection_mono :
    StrictMonoOn (fun ρ ↦ ρ * deriv bonzaniMussoneVel ρ)
      (Icc ((Real.sqrt 5 - 1) / 2) 1) := by
  let φ_gold : ℝ := (Real.sqrt 5 - 1) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_pos : 0 < φ_gold := by
    have hs5 : 2 < Real.sqrt 5 := by nlinarith [hsq5, Real.sqrt_nonneg 5]
    dsimp [φ_gold]; linarith
  have hmono_Ico : StrictMonoOn (fun ρ ↦ ρ * deriv bonzaniMussoneVel ρ) (Ico φ_gold 1) := by
    have hdiff : DifferentiableOn ℝ (fun ρ ↦ ρ * deriv bonzaniMussoneVel ρ) (Ico φ_gold 1) :=
      fun ρ hρ ↦ (hasDerivAt_mul_deriv_bonzaniMussone hρ.2).differentiableAt.differentiableWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Ico φ_gold 1) hdiff.continuousOn fun ρ hρ ↦ ?_
    rw [interior_Ico] at hρ
    rw [(hasDerivAt_mul_deriv_bonzaniMussone hρ.2).deriv]
    have hquad_pos : 0 < ρ ^ 2 + ρ - 1 := by
      have hfac : ρ ^ 2 + ρ - 1 = (ρ - φ_gold) * (ρ + (Real.sqrt 5 + 1) / 2) := by
        dsimp only [φ_gold]; nlinarith [hsq5]
      rw [hfac]
      exact mul_pos (sub_pos.mpr hρ.1) (by linarith [hφ_pos, hρ.1, Real.sqrt_nonneg 5])
    exact div_pos (mul_pos hquad_pos (Real.exp_pos _))
      (pow_pos (sub_pos.mpr hρ.2) 4)
  intro a ha b hb hab
  rcases hb.2.eq_or_lt with rfl | hb_lt1
  · dsimp only
    rw [bonzaniMussoneVel_hasDerivAt_one.deriv, mul_zero]
    have ha_lt1 : a < 1 := hab
    have ha_pos : 0 < a := hφ_pos.trans_le ha.1
    rw [(bonzaniMussoneVel_hasDerivAt ha_lt1).deriv, bonzaniMussoneVel_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd ha_lt1 h]
    exact mul_neg_of_pos_of_neg ha_pos
      (div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) (pow_pos (sub_pos.mpr ha_lt1) 2))
  · exact hmono_Ico ⟨ha.1, hab.trans hb_lt1⟩ ⟨hb.1, hb_lt1⟩ hab

/-- Remark 4.7: `bonzaniMussoneVel` violates `IsVelocityV2`.
-/
theorem not_isVelocityV2_bonzaniMussoneVel :
    ¬ IsVelocityV2 bonzaniMussoneVel := by
  intro hv2
  obtain ⟨g, hg_anti, hg_ae⟩ := (isVelocityV2_iff _).mp hv2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_lt : (Real.sqrt 5 - 1) / 2 < 7 / 10 := by
    have hs5 : Real.sqrt 5 < 12 / 5 := by nlinarith [hsq5, Real.sqrt_nonneg 5]
    linarith
  have hsub1 : Ioo (7 / 10 : ℝ) (3 / 4) ⊆ Icc 0 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hvol1 : 0 < volume.restrict (Icc (0 : ℝ) 1) (Ioo (7 / 10) (3 / 4)) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub1, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hsub2 : Ioo (4 / 5 : ℝ) (9 / 10) ⊆ Icc 0 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hvol2 : 0 < volume.restrict (Icc (0 : ℝ) 1) (Ioo (4 / 5) (9 / 10)) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub2, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hex1 : (Ioo (7 / 10 : ℝ) (3 / 4) ∩
      {ρ : ℝ | ρ * deriv bonzaniMussoneVel ρ = g ρ}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hnull : volume.restrict (Icc (0 : ℝ) 1) (Ioo (7 / 10) (3 / 4)) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (mem_ae_iff.mp hg_ae)
      intro hxeq; exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hxeq⟩
    exact hvol1.ne' hnull
  have hex2 : (Ioo (4 / 5 : ℝ) (9 / 10) ∩
      {ρ : ℝ | ρ * deriv bonzaniMussoneVel ρ = g ρ}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hnull : volume.restrict (Icc (0 : ℝ) 1) (Ioo (4 / 5) (9 / 10)) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (mem_ae_iff.mp hg_ae)
      intro hxeq; exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hxeq⟩
    exact hvol2.ne' hnull
  obtain ⟨ρ₁, hρ₁_oo, hρ₁_eq⟩ := hex1
  obtain ⟨ρ₂, hρ₂_oo, hρ₂_eq⟩ := hex2
  have hlt_12 : ρ₁ < ρ₂ := by linarith [hρ₁_oo.2, hρ₂_oo.1]
  have hanti_le := hg_anti ⟨by linarith [hρ₁_oo.1], by linarith [hρ₁_oo.2]⟩
    ⟨by linarith [hρ₂_oo.1], by linarith [hρ₂_oo.2]⟩ hlt_12.le
  have hmono_lt := bonzaniMussoneVel_inflection_mono
    ⟨by linarith [hφ_lt, hρ₁_oo.1], by linarith [hρ₁_oo.2]⟩
    ⟨by linarith [hφ_lt, hρ₂_oo.1], by linarith [hρ₂_oo.2]⟩ hlt_12
  change ρ₁ * deriv bonzaniMussoneVel ρ₁ = g ρ₁ at hρ₁_eq
  change ρ₂ * deriv bonzaniMussoneVel ρ₂ = g ρ₂ at hρ₂_eq
  change ρ₁ * deriv bonzaniMussoneVel ρ₁ < ρ₂ * deriv bonzaniMussoneVel ρ₂ at hmono_lt
  linarith

/-- Remark 4.7: the LWR flux $\rho \mapsto \rho v(\rho)$
associated with `bonzaniMussoneVel` is not concave on $[0, 1]$. -/
theorem not_concaveOn_lwrFlux_bonzaniMussoneVel :
    ¬ ConcaveOn ℝ (Icc 0 1) (lwrFlux bonzaniMussoneVel) := by
  intro hconc
  have hmid := hconc.2 (by norm_num : (3 / 4 : ℝ) ∈ Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Icc 0 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * (3 / 4) + (1 / 2) * 1 = 7 / 8 by norm_num,
    lwrFlux_apply, bonzaniMussoneVel_apply] at hmid
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (3 / 4 : ℝ) < 1) h,
    ite_eq_right_iff.mpr fun h : (1 : ℝ) < 1 ↦ False.elim (lt_irrefl 1 h),
    ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (7 / 8 : ℝ) < 1) h,
    show (3 / 4 : ℝ) / (3 / 4 - 1) = -3 by norm_num,
    show (7 / 8 : ℝ) / (7 / 8 - 1) = -7 by norm_num] at hmid
  have hmul := mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ 8 * Real.exp 7)
  have h_lhs : 8 * Real.exp 7 * ((1 / 2 : ℝ) * ((3 / 4) * Real.exp (-3)) + (1 / 2) * (1 * 0)) =
      3 * Real.exp 4 := by
    calc
      8 * Real.exp 7 * ((1 / 2 : ℝ) * ((3 / 4) * Real.exp (-3)) + (1 / 2) * (1 * 0))
        = 3 * (Real.exp 7 * Real.exp (-3)) := by ring
      _ = 3 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
  have h_rhs : 8 * Real.exp 7 * ((7 / 8 : ℝ) * Real.exp (-7)) = 7 := by
    calc
      8 * Real.exp 7 * ((7 / 8 : ℝ) * Real.exp (-7))
        = 7 * (Real.exp 7 * Real.exp (-7)) := by ring
      _ = 7 := by rw [← Real.exp_add]; simp
  rw [h_lhs, h_rhs] at hmul
  linarith [Real.add_one_le_exp (4 : ℝ)]

/-- Remark 4.7: the LWR flux associated with
`bonzaniMussoneVel` is not strictly concave on $[0, 1]$. -/
theorem not_strictConcaveOn_lwrFlux_bonzaniMussoneVel :
    ¬ StrictConcaveOn ℝ (Icc 0 1) (lwrFlux bonzaniMussoneVel) :=
  fun hsc ↦ not_concaveOn_lwrFlux_bonzaniMussoneVel hsc.concaveOn

/-! ### Joint non-vacuity witness for Propositions 4.4 and 4.6 -/

/-- Concrete initial density $\bar{\rho}(x) = \frac{1}{2}\mathbf{1}_{[1/2, 5/2]}(x)$ from
Remark 4.7 satisfying all hypotheses of both
Proposition 4.4 (`dfr_eulerianDensity_props`) and Proposition 4.6 (`modifiedDfr_props`). -/
theorem dfr_modifiedDfr_joint_witness :
    ∃ barRho : ℝ → ℝ,
      Measurable barRho ∧
      (∀ x, barRho x ∈ Icc 0 (1 / 2)) ∧
      HasCompactSupport barRho ∧
      ∫ x, barRho x = 1 ∧
      BoundedVariationOn barRho univ := by
  let xBar : Fin 2 → ℝ := fun i ↦ if i.val = 0 then (1 / 2 : ℝ) else 5 / 2
  have hx0 : xBar 0 = 1 / 2 := rfl
  have hx1 : xBar (Fin.last 1) = 5 / 2 := rfl
  have hmono : StrictMono xBar := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [xBar] at hij ⊢; norm_num
  let barRho : ℝ → ℝ := eulerianDensity 1 (fun _ ↦ xBar) 0
  have hmeas : Measurable barRho := measurable_eulerianDensity_zero 1 _
  have hmem : ∀ x, barRho x ∈ Icc 0 (1 / 2) := fun x ↦ by
    dsimp only [barRho]
    by_cases hx : x ∈ Ico (1 / 2 : ℝ) (5 / 2)
    · have hj : x ∈ Ico (xBar (0 : Fin 1).castSucc) (xBar (0 : Fin 1).succ) := hx
      rw [eulerianDensity_of_mem_Ico (x := fun _ ↦ xBar) (t := 0) hmono hj,
        discreteDensity_apply]
      change ((1 : ℝ) / ↑(1 : ℕ)) / ((5 / 2 : ℝ) - 1 / 2) ∈ Icc 0 (1 / 2)
      norm_num
    · have hj : x ∉ Ico (xBar 0) (xBar (Fin.last 1)) := hx
      rw [eulerianDensity_of_notMem_Ico (x := fun _ ↦ xBar) (t := 0) hmono hj]
      exact ⟨le_rfl, by norm_num⟩
  have hsupp : HasCompactSupport barRho :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 5 / 2))
      fun x hx ↦ by_contra fun hni ↦ hx <|
        eulerianDensity_of_notMem_Ico (x := fun _ ↦ xBar) (t := 0) hmono
          fun hm ↦ hni ⟨hm.1, hm.2.le⟩
  have hmass : ∫ x, barRho x = 1 :=
    integral_eulerianDensity_eq_one zero_lt_one (x := fun _ ↦ xBar) (t := 0) hmono
  have hbv : BoundedVariationOn barRho univ :=
    boundedVariationOn_eulerianDensity zero_lt_one (x := fun _ ↦ xBar) (t := 0) hmono
  exact ⟨barRho, hmeas, hmem, hsupp, hmass, hbv⟩

end Papers.arxiv_2403_11526
