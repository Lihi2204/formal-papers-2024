module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2411_09430.AbstractFramework
public import Papers.arxiv_2411_09430.DropProperty

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Approximative Compactness, Drop Property, and `H(weak)` + Reflexivity

Appendix B Theorem B.1 (`main.tex` lines 2548--2555) of `arXiv:2411.09430`: equivalence between
the Rolewicz drop property (`HasDropProperty`), approximative compactness
(`IsApproximativelyCompact`), and `HasAbstractKadecKlee X (weakTop X)` together with reflexivity
(`approximative_compactness_tfae`), plus `lp 2` and `lp 1` boundary witnesses.
-/

public section

namespace Papers.arxiv_2411_09430

open Filter Metric Set TopologicalSpace Topology

/-! ### 1. Theorem B.1: Approximative Compactness, Drop Property, and `H(weak)` + Reflexivity -/

section TheoremB1

private lemma extract_subseq_nat' {P : ℕ → Prop} (h : ∀ N, ∃ n ≥ N, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  choose step hge hp using h
  let φ : ℕ → ℕ := Nat.rec (step 0) fun _ prev ↦ step (prev + 1)
  exact ⟨φ, strictMono_nat_of_lt_succ fun k ↦ hge (φ k + 1),
    fun k ↦ by cases k with | zero => exact hp 0 | succ k => exact hp (φ k + 1)⟩

private lemma isApproximativelyCompact_imp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hAC : IsApproximativelyCompact X) :
    HasAbstractKadecKlee X (weakTop X) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  constructor
  · rw [hasAbstractKadecKlee_iff]; intro u x hu1 hx1 hu_w
    obtain ⟨f, hfn, hfx⟩ := exists_dual_vector ℝ x (by simp [hx1])
    rw [hx1] at hfx
    let C : Set X := {z : X | f z = 1}
    have hinf : Metric.infDist (0 : X) C = 1 := le_antisymm
      ((Metric.infDist_le_dist_of_mem hfx).trans_eq (by simp [dist_zero_left, hx1]))
      ((Metric.le_infDist ⟨x, hfx⟩).mpr fun z hz ↦ by
        simpa [dist_zero_left] using le_norm_of_apply_eq_one hfn hz)
    let _ : TopologicalSpace X := UniformSpace.toTopologicalSpace
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hf_lim : Tendsto (fun k ↦ f (u (ns k))) atTop (𝓝 1) := by
      simpa [Function.comp_def, hfx] using (tendsto_weakTop_iff_forall_dual.mp hu_w f).comp hns
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hf_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    let v : ℕ → X := fun k ↦ (f (u (ns (k + N))))⁻¹ • u (ns (k + N))
    have hpos : ∀ k, 0 < f (u (ns (k + N))) := fun k ↦
      lt_trans (by norm_num) (hN (k + N) (Nat.le_add_left N k))
    have hv_mem : ∀ k, v k ∈ C := fun k ↦ by
      change f (v k) = 1; dsimp [v]; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hpos k).ne']
    have hv_norm : Tendsto (fun k ↦ ‖0 - v k‖) atTop (𝓝 (Metric.infDist 0 C)) := by
      rw [hinf]
      have hlim' : Tendsto (fun k ↦ (f (u (ns (k + N))))⁻¹) atTop (𝓝 1) := by
        simpa using (hf_lim.comp (tendsto_add_atTop_nat N)).inv₀ one_ne_zero
      refine hlim'.congr fun k ↦ ?_
      rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos k).le),
        hu1 (ns (k + N)), mul_one]
    obtain ⟨φ, hφ, hcauchy⟩ := (isApproximativelyCompactSet_iff.mp
      (isApproximativelyCompact_iff.mp hAC C ⟨x, hfx⟩
        (isClosed_eq f.continuous continuous_const) (convex_hyperplane_eq_one f))).2
      0 v hv_mem hv_norm
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hu_sub : Tendsto (fun k ↦ u (ns (φ k + N))) atTop (𝓝 z) := by
      have hf1 : Tendsto (fun k ↦ f (u (ns (φ k + N)))) atTop (𝓝 1) :=
        hf_lim.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
      refine (by simpa using hf1.smul hz : Tendsto (fun k ↦ f (u (ns (φ k + N))) • v (φ k))
        atTop (𝓝 z)).congr fun k ↦ ?_
      dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (hpos (φ k)).ne', one_smul]
    have hzx : z = x := by
      have hw1 := (isLinearCoarserTopology_weakTop X).tendsto_of_norm hu_sub
      have hw2 := hu_w.comp (hns.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop))
      let _ : TopologicalSpace X := weakTop X
      have _ : T2Space X :=
        (isLinearCoarserTopology_iff.mp (isLinearCoarserTopology_weakTop X)).2.2.1
      exact tendsto_nhds_unique hw1 hw2
    exact ⟨fun k ↦ φ k + N, hzx ▸ hu_sub⟩
  · by_contra hnot
    obtain ⟨S, hS_cl, g', hg'_norm, hg'_lt⟩ := exists_nonAttaining_unit_dual hnot
    have _ : CompleteSpace S := hS_cl.completeSpace_coe
    let C : Set S := {z : S | g' z = 1}
    choose u hu_norm hu_gt using fun n : ℕ ↦
      exists_closedBall_apply_gt hg'_norm
        (sub_lt_self 1 (by positivity : (0 : ℝ) < 1 / (n + 2 : ℝ)))
    have hu_pos : ∀ n, 0 < g' (u n) := fun n ↦ by
      have : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith [hu_gt n]
    let x : ℕ → S := fun n ↦ (g' (u n))⁻¹ • u n
    have hx_mem : ∀ n, x n ∈ C := fun n ↦ by
      change g' (x n) = 1; dsimp [x]; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hu_pos n).ne']
    have hx_bd : ∀ n, ‖x n‖ ≤ (1 - 1 / (n + 2 : ℝ))⁻¹ := fun n ↦ by
      dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hu_pos n).le)]
      have h1pos : 0 < 1 - 1 / (n + 2 : ℝ) := by
        have : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      exact (mul_le_of_le_one_right (inv_nonneg.mpr (hu_pos n).le) (hu_norm n)).trans
        (inv_anti₀ h1pos (hu_gt n).le)
    have hinv_lim : Tendsto (fun n : ℕ ↦ (1 - 1 / (n + 2 : ℝ))⁻¹) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n + 2 : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)).congr fun n ↦ by
              dsimp only [Function.comp_def]; push_cast; ring_nf)
      simpa using hsub.inv₀ one_ne_zero
    have hinf : Metric.infDist (0 : S) C = 1 := le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds hinv_lim fun n ↦
        (Metric.infDist_le_dist_of_mem (hx_mem n)).trans (by simpa [dist_zero_left] using hx_bd n))
      ((Metric.le_infDist ⟨x 0, hx_mem 0⟩).mpr fun z hz ↦ by
        simpa [dist_zero_left] using le_norm_of_apply_eq_one hg'_norm hz)
    have hx_norm : Tendsto (fun n ↦ ‖0 - x n‖) atTop (𝓝 (Metric.infDist (0 : S) C)) := by
      rw [hinf]; simp_rw [zero_sub, norm_neg]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_lim
        (fun n ↦ le_norm_of_apply_eq_one hg'_norm (hx_mem n)) hx_bd
    obtain ⟨φ, hφ, hcauchy⟩ := (isApproximativelyCompactSet_iff.mp
      (isApproximativelyCompact_iff.mp (isApproximativelyCompact_submodule S hS_cl hAC)
        C ⟨x 0, hx_mem 0⟩ (isClosed_eq g'.continuous continuous_const)
        (convex_hyperplane_eq_one g'))).2 0 x hx_mem hx_norm
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hz_mem : z ∈ C := (isClosed_eq g'.continuous continuous_const).mem_of_tendsto hz
      (Eventually.of_forall fun k ↦ hx_mem (φ k))
    have hz_norm : ‖z‖ = 1 := tendsto_nhds_unique hz.norm
      ((hinf ▸ (hx_norm.comp hφ.tendsto_atTop)).congr fun _ ↦ by simp)
    have hlt := hg'_lt z (mem_closedBall_zero_iff.mpr hz_norm.le)
    rw [show g' z = 1 from hz_mem] at hlt; norm_num at hlt

private lemma isApproximativelyCompact_of_kadecKlee_of_reflexive {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hKK : HasAbstractKadecKlee X (weakTop X))
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    IsApproximativelyCompact X := by
  rw [isApproximativelyCompact_iff]; intro C hC_ne hC_cl hC_cv
  rw [isApproximativelyCompactSet_iff]; refine ⟨hC_ne, fun y x hx hlim ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (lt_add_one (Metric.infDist y C))))
  let R : ℝ := ‖y‖ + max (Metric.infDist y C + 1)
    ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun n ↦ ‖y - x n‖)
  have hx_bd : ∀ n, x n ∈ Metric.closedBall (0 : X) R := fun n ↦ by
    rw [mem_closedBall_zero_iff]
    have hyx : ‖y - x n‖ ≤ R - ‖y‖ := by
      dsimp only [R]; rw [add_sub_cancel_left]
      rcases lt_or_ge n (N + 1) with hn | hn
      · exact (Finset.le_sup' (fun k ↦ ‖y - x k‖) (Finset.mem_range.mpr hn)).trans
          (le_max_right _ _)
      · exact (hN n (by omega)).le.trans (le_max_left _ _)
    calc ‖x n‖ = ‖y - (y - x n)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖y‖ + ‖y - x n‖ := norm_sub_le _ _
      _ ≤ R := by linarith
  have hseq_cpt : IsSeqCompact (toWeakSpace ℝ X '' Metric.closedBall (0 : X) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hRefl 0 R)
  obtain ⟨w, _, φ, hφ, hw_lim⟩ := hseq_cpt fun n ↦ ⟨x n, hx_bd n, rfl⟩
  let z : X := (toWeakSpace ℝ X).symm w
  have hz_w : Tendsto (fun k ↦ toWeakSpace ℝ X (x (φ k))) atTop (𝓝 (toWeakSpace ℝ X z)) := by
    simpa [Function.comp_def, z] using hw_lim
  have hz_mem : z ∈ C := hC_cv.mem_of_tendsto_weak hC_cl (fun k ↦ hx (φ k)) hz_w
  have hsub_w : Tendsto (fun k ↦ toWeakSpace ℝ X (y - x (φ k))) atTop
      (𝓝 (toWeakSpace ℝ X (y - z))) := by
    simpa [map_sub] using tendsto_const_nhds.sub hz_w
  have hlim_sub : Tendsto (fun k ↦ ‖y - x (φ k)‖) atTop (𝓝 (Metric.infDist y C)) :=
    hlim.comp hφ.tendsto_atTop
  have hyz_eq : ‖y - z‖ = Metric.infDist y C := le_antisymm
    ((NormedSpace.norm_le_liminf_of_tendsto_weak hsub_w).trans_eq hlim_sub.liminf_eq)
    (by simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hz_mem)
  have hkk_eq := (hasAbstractKadecKlee_iff_tendsto_norm (isLinearCoarserTopology_weakTop X)).mp hKK
  have hsub_norm := hkk_eq (tendsto_weakTop_iff.mpr hsub_w) (hyz_eq ▸ hlim_sub)
  exact ⟨φ, hφ, (by simpa using (tendsto_const_nhds (x := y)).sub hsub_norm :
    Tendsto (fun k ↦ x (φ k)) atTop (𝓝 z)).cauchySeq⟩

private lemma hasDropProperty_imp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hDrop : HasDropProperty X) :
    HasAbstractKadecKlee X (weakTop X) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  constructor
  · rw [hasAbstractKadecKlee_iff]; intro u x hu1 hx1 hu_w
    by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨δ, hδ_pos, hbad⟩ := hnot
    obtain ⟨φ, hφ, hφ_ge⟩ := extract_subseq_nat' fun N ↦ by
      obtain ⟨n, hn, hd⟩ := hbad N; rw [dist_eq_norm] at hd; exact ⟨n, hn, hd⟩
    let v : ℕ → X := fun k ↦ u (φ k)
    have hv1 : ∀ k, ‖v k‖ = 1 := fun k ↦ hu1 (φ k)
    have hv_w : Tendsto v atTop (@nhds X (weakTop X) x) := hu_w.comp hφ.tendsto_atTop
    obtain ⟨f, hfn, hfx⟩ := exists_dual_vector ℝ x (by simp [hx1])
    rw [hx1] at hfx
    have hf_lim : Tendsto (fun k ↦ f (v k)) atTop (𝓝 1) := by
      simpa [hfx] using tendsto_weakTop_iff_forall_dual.mp hv_w f
    have hstep_ex : ∀ (n : ℕ) (y : X), 1 < f y →
        ∃ k ≥ n, 1 - (f y - 1) / (2 * (n + 2 : ℝ)) < f (v k) := fun n y hy ↦ by
      have hlt : 1 - (f y - 1) / (2 * (n + 2 : ℝ)) < 1 :=
        sub_lt_self 1 (div_pos (sub_pos.mpr hy) (by positivity))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hf_lim.eventually (Ioi_mem_nhds hlt))
      exact ⟨max N n, le_max_right _ _, hN _ (le_max_left _ _)⟩
    let step : ∀ n : ℕ, {p : X × ℕ // 1 < f p.1 ∧ (n = 0 ∨ n - 1 ≤ p.2) ∧
        ‖p.1‖ ≤ 1 + 1 / (n + 1 : ℝ)} :=
      Nat.rec ⟨((2 : ℝ) • x, 0), by simp [hfx], .inl rfl, by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two, hx1]; norm_num⟩ fun n prev ↦
        let k := Classical.choose (hstep_ex n prev.1.1 prev.2.1)
        let hk := Classical.choose_spec (hstep_ex n prev.1.1 prev.2.1)
        let wn : X := (1 / (n + 2 : ℝ)) • prev.1.1 + ((n + 1 : ℝ) / (n + 2 : ℝ)) • v k
        have h1 : 1 < f wn := by
          dsimp [wn]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          have hlt := mul_lt_mul_of_pos_left hk.2
            (by positivity : (0 : ℝ) < (n + 1 : ℝ) / (n + 2 : ℝ))
          have h2 : (n + 1 : ℝ) / (n + 2 : ℝ) * ((f prev.1.1 - 1) / (2 * (n + 2 : ℝ))) <
              (1 / (n + 2 : ℝ)) * (f prev.1.1 - 1) := by
            have : (n + 1 : ℝ) / (2 * (n + 2 : ℝ)) < 1 :=
              (div_lt_one (by positivity)).mpr (by linarith)
            calc (n + 1 : ℝ) / (n + 2 : ℝ) * ((f prev.1.1 - 1) / (2 * (n + 2 : ℝ)))
                = ((n + 1 : ℝ) / (2 * (n + 2 : ℝ))) *
                    ((1 / (n + 2 : ℝ)) * (f prev.1.1 - 1)) := by ring
              _ < 1 * ((1 / (n + 2 : ℝ)) * (f prev.1.1 - 1)) :=
                  mul_lt_mul_of_pos_right this (mul_pos (by positivity) (sub_pos.mpr prev.2.1))
              _ = _ := one_mul _
          have : (0 : ℝ) < n + 2 := by positivity
          have h12 : (1 : ℝ) / (n + 2 : ℝ) + (n + 1 : ℝ) / (n + 2 : ℝ) = 1 := by field_simp; ring
          linarith
        have hnorm : ‖wn‖ ≤ 1 + 1 / (n + 2 : ℝ) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity), hv1 k]
          have hle := add_le_add_right
            (mul_le_mul_of_nonneg_left prev.2.2.2 (by positivity : (0 : ℝ) ≤ 1 / (n + 2 : ℝ)))
            (((n + 1 : ℝ) / (n + 2 : ℝ)) * 1)
          have hn1 : (0 : ℝ) < n + 1 := by positivity
          have hn2 : (0 : ℝ) < n + 2 := by positivity
          have heq : (1 / (n + 2 : ℝ)) * (1 + 1 / (n + 1 : ℝ)) +
              (n + 1 : ℝ) / (n + 2 : ℝ) * 1 = 1 + 1 / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
            field_simp; ring
          have hinv : 1 / ((n + 1 : ℝ) * (n + 2 : ℝ)) ≤ 1 / (n + 2 : ℝ) := by
            gcongr; exact le_mul_of_one_le_left (by positivity) (by linarith)
          linarith
        ⟨(wn, k), h1, .inr (by simpa using hk.1),
          by rw [show ((n + 1 : ℕ) + 1 : ℝ) = (n : ℝ) + 2 by push_cast; ring]; exact hnorm⟩
    let w : ℕ → X := fun n ↦ (step n).1.1
    let idx : ℕ → ℕ := fun n ↦ (step n).1.2
    have hw_gt1 : ∀ n, 1 < f (w n) := fun n ↦ (step n).2.1
    have hw_norm2 : ∀ n, ‖w n‖ ≤ 2 := fun n ↦ ((step n).2.2.2).trans (by
      have : 1 / (n + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith)
    have hidx_ge : ∀ n, n ≤ idx (n + 1) := fun n ↦ by
      rcases (step (n + 1)).2.2.1 with h0 | hle
      · exact absurd h0 (Nat.succ_ne_zero n)
      · simpa only [Nat.add_sub_cancel] using hle
    have hw_step : ∀ n, w (n + 1) =
        (1 / (n + 2 : ℝ)) • w n + ((n + 1 : ℝ) / (n + 2 : ℝ)) • v (idx (n + 1)) := fun _ ↦ rfl
    have hw_anti : ∀ n, f (w (n + 1)) < f (w n) := fun n ↦ by
      rw [hw_step n, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hfv : f (v (idx (n + 1))) ≤ 1 :=
        (le_abs_self _).trans ((f.le_opNorm _).trans_eq (by rw [hfn, hv1 _, mul_one]))
      have : (0 : ℝ) < n + 2 := by positivity
      have hsum : (1 : ℝ) / (n + 2 : ℝ) + (n + 1 : ℝ) / (n + 2 : ℝ) = 1 := by field_simp; ring
      have hlt := mul_lt_mul_of_pos_left (hfv.trans_lt (hw_gt1 n))
        (by positivity : (0 : ℝ) < (n + 1 : ℝ) / (n + 2 : ℝ))
      have hlin : (1 / (n + 2 : ℝ)) * f (w n) + ((n + 1 : ℝ) / (n + 2 : ℝ)) * f (w n) =
          f (w n) := by rw [← add_mul, hsum, one_mul]
      linarith
    have hw_drop : ∀ n, w (n + 1) ∈ drop (w n) := fun n ↦ by
      refine mem_drop_iff.mpr ⟨1 / (n + 2 : ℝ), ⟨by positivity,
        (div_le_one (by positivity)).mpr (by linarith)⟩, v (idx (n + 1)),
        mem_closedBall_zero_iff.mpr (hv1 _).le, ?_⟩
      have : (0 : ℝ) < n + 2 := by positivity
      rw [hw_step n, show 1 - 1 / (n + 2 : ℝ) = (n + 1 : ℝ) / (n + 2 : ℝ) by field_simp; ring]
    have hw_w : Tendsto w atTop (@nhds X (weakTop X) x) := by
      rw [tendsto_weakTop_iff_forall_dual]; intro g
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
        (tendsto_weakTop_iff_forall_dual.mp hv_w g) (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (6 * ‖g‖ / ε)
      refine ⟨max N₁ N₂ + 1, fun m hm ↦ ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hn1 : N₁ ≤ idx (n + 1) := (by omega : N₁ ≤ n).trans (hidx_ge n)
      have hn2 : 3 * ‖g‖ / (n + 2 : ℝ) < ε / 2 := by
        have hlt : 6 * ‖g‖ / ε < n + 2 := hN₂.trans_le (mod_cast by omega)
        rw [div_lt_iff₀ hε] at hlt
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hdiff : g (w (n + 1)) - g x = (1 / (n + 2 : ℝ)) * (g (w n) - g x) +
          ((n + 1 : ℝ) / (n + 2 : ℝ)) * (g (v (idx (n + 1))) - g x) := by
        rw [hw_step n, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have : (0 : ℝ) < n + 2 := by positivity
        field_simp; ring
      have hbd1 : |(1 / (n + 2 : ℝ)) * (g (w n) - g x)| ≤ 3 * ‖g‖ / (n + 2 : ℝ) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 2 : ℝ)), one_div_mul_eq_div,
          ← map_sub]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hwx3 : ‖w n - x‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith [hw_norm2 n, hx1])
        calc |g (w n - x)| = ‖g (w n - x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖g‖ * ‖w n - x‖ := g.le_opNorm _
          _ ≤ ‖g‖ * 3 := mul_le_mul_of_nonneg_left hwx3 (norm_nonneg g)
          _ = 3 * ‖g‖ := mul_comm _ _
      have hbd2 : |((n + 1 : ℝ) / (n + 2 : ℝ)) * (g (v (idx (n + 1))) - g x)| < ε / 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hle1 : (n + 1 : ℝ) / (n + 2 : ℝ) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        have hd := hN₁ (idx (n + 1)) hn1
        rw [Real.dist_eq] at hd
        exact (mul_le_of_le_one_left (abs_nonneg _) hle1).trans_lt hd
      rw [Real.dist_eq, hdiff]; exact (abs_add_le _ _).trans_lt (by linarith)
    have hw_sep : ∀ᶠ n in atTop, δ / 2 ≤ ‖w n - x‖ := by
      obtain ⟨N, hN⟩ := exists_nat_gt (12 / δ)
      refine eventually_atTop.mpr ⟨max N 2 + 1, fun m hm ↦ ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have heq : w (n + 1) - x = ((n + 1 : ℝ) / (n + 2 : ℝ)) • (v (idx (n + 1)) - x) +
          (1 / (n + 2 : ℝ)) • (w n - x) := by
        rw [hw_step n]
        have : (0 : ℝ) < n + 2 := by positivity
        have hsum : (n + 1 : ℝ) / (n + 2 : ℝ) + 1 / (n + 2 : ℝ) = 1 := by field_simp; ring
        calc (1 / (n + 2 : ℝ)) • w n + ((n + 1 : ℝ) / (n + 2 : ℝ)) • v (idx (n + 1)) - x
            = (1 / (n + 2 : ℝ)) • w n + ((n + 1 : ℝ) / (n + 2 : ℝ)) • v (idx (n + 1)) -
                ((n + 1 : ℝ) / (n + 2 : ℝ) + 1 / (n + 2 : ℝ)) • x := by rw [hsum, one_smul]
          _ = _ := by module
      have htri := norm_sub_norm_le (((n + 1 : ℝ) / (n + 2 : ℝ)) • (v (idx (n + 1)) - x))
        (-((1 / (n + 2 : ℝ)) • (w n - x)))
      rw [sub_neg_eq_add, ← heq, norm_neg, norm_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at htri
      have hn3 : 3 / (n + 2 : ℝ) < δ / 4 := by
        have hlt : 12 / δ < n + 2 := hN.trans_le (mod_cast by omega)
        rw [div_lt_iff₀ hδ_pos] at hlt
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hn4 : (3 : ℝ) / 4 ≤ (n + 1 : ℝ) / (n + 2 : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have : (2 : ℝ) ≤ n := mod_cast (by omega : 2 ≤ n)
        linarith
      have hwx : ‖w n - x‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith [hw_norm2 n, hx1])
      have h1 : (3 : ℝ) / 4 * δ ≤ ((n + 1 : ℝ) / (n + 2 : ℝ)) * ‖v (idx (n + 1)) - x‖ :=
        (mul_le_mul_of_nonneg_right hn4 hδ_pos.le).trans
          (mul_le_mul_of_nonneg_left (hφ_ge _) (by positivity))
      have h2 : (1 / (n + 2 : ℝ)) * ‖w n - x‖ ≤ 3 / (n + 2 : ℝ) := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hwx (by positivity)
      linarith
    have hC_cl : IsClosed (Set.range w) :=
      isClosed_range_of_no_subseq_limit fun z ψ hψ_mono hsub ↦ by
        have hzx : z = x := by
          have hw1 := (isLinearCoarserTopology_weakTop X).tendsto_of_norm hsub
          have hw2 := hw_w.comp hψ_mono.tendsto_atTop
          let _ : TopologicalSpace X := weakTop X
          have _ : T2Space X :=
            (isLinearCoarserTopology_iff.mp (isLinearCoarserTopology_weakTop X)).2.2.1
          exact tendsto_nhds_unique hw1 hw2
        obtain ⟨K, hK⟩ := eventually_atTop.mp hw_sep
        obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (hzx ▸ hsub) (δ / 2) (by linarith)
        have h1 := hK (ψ (max k K)) ((le_max_right k K).trans (hψ_mono.id_le _))
        have h2 := hk (max k K) (le_max_left k K)
        rw [dist_eq_norm] at h2; linarith
    have hC_disj : Disjoint (Set.range w) (Metric.closedBall (0 : X) 1) := by
      rw [Set.disjoint_left]; rintro _ ⟨n, rfl⟩ hn
      have hle1 : f (w n) ≤ 1 := calc
        f (w n) ≤ |f (w n)| := le_abs_self _
        _ ≤ ‖f‖ * ‖w n‖ := f.le_opNorm (w n)
        _ ≤ 1 * 1 := mul_le_mul hfn.le (mem_closedBall_zero_iff.mp hn) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
      linarith [hw_gt1 n]
    obtain ⟨_, ⟨n, rfl⟩, hx_drop⟩ :=
      hasDropProperty_iff.mp hDrop (Set.range w) ⟨w 0, ⟨0, rfl⟩⟩ hC_cl hC_disj
    have hmem : w (n + 1) ∈ drop (w n) ∩ Set.range w := ⟨hw_drop n, ⟨n + 1, rfl⟩⟩
    rw [hx_drop, Set.mem_singleton_iff] at hmem
    exact (hw_anti n).ne (congrArg f hmem)
  · by_contra hnot
    obtain ⟨S, hS_cl, g', hg'_norm, hg'_lt⟩ := exists_nonAttaining_unit_dual hnot
    have _ : CompleteSpace S := hS_cl.completeSpace_coe
    choose b hb_norm hb_gt using fun n : ℕ ↦
      exists_closedBall_apply_gt hg'_norm
        (sub_lt_self 1 (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 1)))
    let w : ℕ → S := Nat.rec ((2 : ℝ) • b 0) fun n prev ↦
      ((n + 1 : ℝ) / (n + 2 : ℝ)) • prev + (1 / (n + 2 : ℝ)) • b (n + 1)
    have hw_gap : ∀ n : ℕ, (1 / 4 : ℝ) + (1 / 4 : ℝ) ^ (n + 1) < (n + 1 : ℝ) * (g' (w n) - 1) := by
      intro n; induction n with
      | zero =>
        have h0 := hb_gt 0
        have hw0 : g' (w 0) = 2 * g' (b 0) := by dsimp [w]; rw [map_smul, smul_eq_mul]
        norm_num at h0 ⊢; linarith
      | succ n ih =>
        have hstep : w (n + 1) =
            ((n + 1 : ℝ) / (n + 2 : ℝ)) • w n + (1 / (n + 2 : ℝ)) • b (n + 1) := rfl
        have heq : (n + 2 : ℝ) * (g' (w (n + 1)) - 1) =
            (n + 1 : ℝ) * (g' (w n) - 1) + (g' (b (n + 1)) - 1) := by
          rw [hstep, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          have : (0 : ℝ) < n + 2 := by positivity
          field_simp; ring
        have hbn := hb_gt (n + 1)
        have hpow : (1 / 4 : ℝ) ^ (n + 1) - (1 / 4 : ℝ) ^ (n + 2) = 3 * (1 / 4 : ℝ) ^ (n + 2) := by
          rw [pow_succ]; ring
        have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (n + 2) := by positivity
        have hlt : (1 / 4 : ℝ) + (1 / 4 : ℝ) ^ (n + 2) <
            (n + 1 : ℝ) * (g' (w n) - 1) + (g' (b (n + 1)) - 1) := by linarith
        rwa [← heq, show (n + 2 : ℝ) = ((n + 1 : ℕ) + 1 : ℝ) by push_cast; ring] at hlt
    have hw_gt1 : ∀ n, 1 < g' (w n) := fun n ↦ by
      have hpos : (0 : ℝ) < n + 1 := by positivity
      have h : (0 : ℝ) < (n + 1 : ℝ) * (g' (w n) - 1) := lt_trans (by positivity) (hw_gap n)
      nlinarith
    have hw_anti : ∀ n, g' (w (n + 1)) < g' (w n) := fun n ↦ by
      have hstep : w (n + 1) =
          ((n + 1 : ℝ) / (n + 2 : ℝ)) • w n + (1 / (n + 2 : ℝ)) • b (n + 1) := rfl
      rw [hstep, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hbn : g' (b (n + 1)) < 1 :=
        (le_abs_self _).trans_lt (hg'_lt _ (mem_closedBall_zero_iff.mpr (hb_norm (n + 1))))
      have : (0 : ℝ) < n + 2 := by positivity
      have hsum : (n + 1 : ℝ) / (n + 2 : ℝ) + 1 / (n + 2 : ℝ) = 1 := by field_simp; ring
      have hlt := mul_lt_mul_of_pos_left (hbn.trans (hw_gt1 n))
        (by positivity : (0 : ℝ) < 1 / (n + 2 : ℝ))
      have hlin : ((n + 1 : ℝ) / (n + 2 : ℝ)) * g' (w n) + (1 / (n + 2 : ℝ)) * g' (w n) =
          g' (w n) := by rw [← add_mul, hsum, one_mul]
      linarith
    have hw_norm : ∀ n, ‖w n‖ ≤ 1 + 1 / (n + 1 : ℝ) := by
      intro n; induction n with
      | zero =>
        calc ‖w 0‖ = 2 * ‖b 0‖ := by dsimp [w]; rw [norm_smul, Real.norm_of_nonneg zero_le_two]
          _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (hb_norm 0) zero_le_two
          _ = 1 + 1 / ((0 : ℕ) + 1 : ℝ) := by norm_num
      | succ n ih =>
        have hstep : w (n + 1) =
            ((n + 1 : ℝ) / (n + 2 : ℝ)) • w n + (1 / (n + 2 : ℝ)) • b (n + 1) := rfl
        rw [hstep]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
        have h1 := add_le_add
          (mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) / (n + 2 : ℝ)))
          (mul_le_mul_of_nonneg_left (hb_norm (n + 1))
            (by positivity : (0 : ℝ) ≤ 1 / (n + 2 : ℝ)))
        have hn1 : (0 : ℝ) < n + 1 := by positivity
        have hn2 : (0 : ℝ) < n + 2 := by positivity
        have heq : ((n + 1 : ℝ) / (n + 2 : ℝ)) * (1 + 1 / (n + 1 : ℝ)) +
            (1 / (n + 2 : ℝ)) * 1 = 1 + 1 / (n + 2 : ℝ) := by field_simp; ring
        have hcast : ((n + 1 : ℕ) + 1 : ℝ) = (n : ℝ) + 2 := by push_cast; ring
        rw [hcast]; linarith
    have hw_drop : ∀ n, w (n + 1) ∈ drop (w n) := fun n ↦ by
      refine mem_drop_iff.mpr ⟨(n + 1 : ℝ) / (n + 2 : ℝ), ⟨by positivity,
        (div_le_one (by positivity)).mpr (by linarith)⟩, b (n + 1),
        mem_closedBall_zero_iff.mpr (hb_norm (n + 1)), ?_⟩
      have : (0 : ℝ) < n + 2 := by positivity
      rw [show 1 - (n + 1 : ℝ) / (n + 2 : ℝ) = 1 / (n + 2 : ℝ) by field_simp; ring]
    have hC_cl : IsClosed (Set.range w) :=
      isClosed_range_of_no_subseq_limit fun z ψ hψ_mono hsub ↦ by
        have hz_norm : ‖z‖ ≤ 1 := by
          have hlim1 : Tendsto (fun k ↦ 1 + 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.add
              ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ_mono.tendsto_atTop)
          exact le_of_tendsto_of_tendsto' hsub.norm hlim1 fun k ↦ hw_norm (ψ k)
        have hgz_ge : 1 ≤ g' z := ge_of_tendsto
          (by simpa [Function.comp_def] using (g'.continuous.tendsto z).comp hsub)
          (Eventually.of_forall fun k ↦ (hw_gt1 (ψ k)).le)
        exact (lt_irrefl 1) (hgz_ge.trans_lt
          ((le_abs_self _).trans_lt (hg'_lt z (mem_closedBall_zero_iff.mpr hz_norm))))
    have hC_disj : Disjoint (Set.range w) (Metric.closedBall (0 : S) 1) := by
      rw [Set.disjoint_left]; rintro _ ⟨n, rfl⟩ hn
      have hle1 : g' (w n) ≤ 1 := calc
        g' (w n) ≤ |g' (w n)| := le_abs_self _
        _ ≤ ‖g'‖ * ‖w n‖ := g'.le_opNorm (w n)
        _ ≤ 1 * 1 := mul_le_mul hg'_norm.le (mem_closedBall_zero_iff.mp hn)
            (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
      linarith [hw_gt1 n]
    obtain ⟨_, ⟨n, rfl⟩, hx_drop⟩ :=
      hasDropProperty_iff.mp (hasDropProperty_submodule S hS_cl hDrop)
        (Set.range w) ⟨w 0, ⟨0, rfl⟩⟩ hC_cl hC_disj
    have hmem : w (n + 1) ∈ drop (w n) ∩ Set.range w := ⟨hw_drop n, ⟨n + 1, rfl⟩⟩
    rw [hx_drop, Set.mem_singleton_iff] at hmem
    exact (hw_anti n).ne (congrArg g' hmem)

private lemma hasDropProperty_of_kadecKlee_of_reflexive {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hKK : HasAbstractKadecKlee X (weakTop X))
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    HasDropProperty X := by
  rw [hasDropProperty_iff]; intro C hC_ne hC_cl hC_disj
  obtain ⟨x₀, hx₀⟩ := hC_ne
  have hdisj_gt1 : ∀ z ∈ C, 1 < ‖z‖ := fun z hz ↦ by
    by_contra! hle; exact Set.disjoint_left.mp hC_disj hz (mem_closedBall_zero_iff.mpr hle)
  let chooseNext : ∀ (n : ℕ) (p : {z : X // z ∈ C}),
      {y : X // y ∈ drop p.1 ∩ C ∧ ‖y‖ < Metric.infDist 0 (drop p.1 ∩ C) + 1 / (n + 1 : ℝ)} :=
    fun n p ↦
      let S := drop p.1 ∩ C
      have hSne : S.Nonempty := ⟨p.1, self_mem_drop _, p.2⟩
      have hex : ∃ y ∈ S, ‖y‖ < Metric.infDist 0 S + 1 / (n + 1 : ℝ) := by
        simpa [dist_zero_left] using (Metric.infDist_lt_iff (x := (0 : X)) hSne).mp
          (lt_add_of_pos_right _ (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
      ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let step : ∀ n : ℕ, {z : X // z ∈ C} := Nat.rec ⟨x₀, hx₀⟩ fun n prev ↦
    ⟨(chooseNext n prev).1, (chooseNext n prev).2.1.2⟩
  let x : ℕ → X := fun n ↦ (step n).1
  let d : ℕ → ℝ := fun n ↦ Metric.infDist 0 (drop (x n) ∩ C)
  have hx_mem : ∀ n, x n ∈ C := fun n ↦ (step n).2
  have hx_step : ∀ n, x (n + 1) ∈ drop (x n) ∩ C ∧
      ‖x (n + 1)‖ < d n + 1 / (n + 1 : ℝ) := fun n ↦ (chooseNext n (step n)).2
  have hx_drop : ∀ {m n}, m ≤ n → x n ∈ drop (x m) := fun {m n} hmn ↦ by
    induction hmn with
    | refl => exact self_mem_drop _
    | @step k _ ih => exact drop_subset_drop_of_mem ih (hx_step k).1.1
  have hd_mono : Monotone d := fun m n hmn ↦
    Metric.infDist_le_infDist_of_subset
      (Set.inter_subset_inter_left C (drop_subset_drop_of_mem (hx_drop hmn)))
      ⟨x n, self_mem_drop _, hx_mem n⟩
  have hd_le_norm : ∀ n, d n ≤ ‖x n‖ := fun n ↦
    (Metric.infDist_le_dist_of_mem (s := drop (x n) ∩ C)
      ⟨self_mem_drop (x n), hx_mem n⟩).trans_eq (dist_zero_left (x n))
  have hd_ge1 : ∀ n, 1 ≤ d n := fun n ↦
    (Metric.le_infDist (s := drop (x n) ∩ C) ⟨x n, self_mem_drop _, hx_mem n⟩).mpr fun z hz ↦
      (dist_zero_left z).symm ▸ (hdisj_gt1 z hz.2).le
  have hnorm_bd : ∀ n, ‖x n‖ ≤ max ‖x₀‖ 1 := fun n ↦
    norm_le_of_mem_drop (hx_drop (Nat.zero_le n))
  have hd_bdd : BddAbove (Set.range d) := ⟨max ‖x₀‖ 1, by
    rintro _ ⟨n, rfl⟩; exact (hd_le_norm n).trans (hnorm_bd n)⟩
  let α : ℝ := ⨆ n, d n
  have hd_lim : Tendsto d atTop (𝓝 α) := tendsto_atTop_ciSup hd_mono hd_bdd
  have hx_norm_lim : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 α) := (tendsto_add_atTop_iff_nat 1).mp <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le hd_lim
      (by simpa using hd_lim.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n ↦ (hd_mono (Nat.le_succ n)).trans (hd_le_norm (n + 1)))
      (fun n ↦ (hx_step n).2.le)
  rcases eq_or_lt_of_le ((hd_ge1 0).trans (le_ciSup hd_bdd 0)) with hα1 | hα_gt1
  · choose f hf_norm hf_val using fun n : ℕ ↦
      exists_dual_vector ℝ (x n) (by linarith [hdisj_gt1 (x n) (hx_mem n)])
    have hf_gt1 : ∀ m n, m ≤ n → 1 < f n (x m) := fun m n hmn ↦ by
      obtain ⟨t, ht, b, hb, hxn⟩ := mem_drop_iff.mp (hx_drop hmn)
      have h1 : 1 < ‖x n‖ := hdisj_gt1 (x n) (hx_mem n)
      have h2 : f n (x n) = t * f n (x m) + (1 - t) * f n b := by
        rw [hxn, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hfb : f n b ≤ 1 := (le_abs_self _).trans ((f n).le_opNorm b |>.trans
        (by rw [hf_norm n, one_mul]; exact mem_closedBall_zero_iff.mp hb))
      rw [hf_val n] at h2; simp only [RCLike.ofReal_real_eq_id, id_eq] at h2
      by_contra! hm
      have htm := mul_le_of_le_one_right ht.1 hm
      have htb := mul_le_of_le_one_right (sub_nonneg.mpr ht.2) hfb
      linarith
    have hseq_dual : IsSeqCompact
        (toWeakSpace ℝ (StrongDual ℝ X) '' Metric.closedBall (0 : StrongDual ℝ X) 1) :=
      TauCeti.isSeqCompact_toWeakSpace_of_isCompact (TauCeti.isCompact_toWeakSpace_closedBall
        (TauCeti.surjective_inclusionInDoubleDual_strongDual hRefl) 0 1)
    obtain ⟨w, hw_mem, σ, hσ, hw_lim⟩ := hseq_dual fun n ↦
      ⟨f n, mem_closedBall_zero_iff.mpr (hf_norm n).le, rfl⟩
    let f₀ : StrongDual ℝ X := (toWeakSpace ℝ (StrongDual ℝ X)).symm w
    have hf₀_norm : ‖f₀‖ ≤ 1 := by
      rcases hw_mem with ⟨g, hg, rfl⟩
      simpa [f₀] using mem_closedBall_zero_iff.mp hg
    have hf₀_w : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ X) (f (σ k))) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) f₀)) := by
      simpa [Function.comp_def, f₀] using hw_lim
    have hf₀_lim : ∀ m, Tendsto (fun k ↦ f (σ k) (x m)) atTop (𝓝 (f₀ (x m))) := fun m ↦ by
      simpa only [Function.comp_def, NormedSpace.dual_def ℝ X (x m)] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hf₀_w
          (NormedSpace.inclusionInDoubleDual ℝ X (x m))
    have hf₀_ge1 : ∀ m, 1 ≤ f₀ (x m) := fun m ↦ ge_of_tendsto (hf₀_lim m)
      (eventually_atTop.mpr ⟨m, fun k hk ↦ (hf_gt1 m (σ k) (hk.trans (hσ.id_le k))).le⟩)
    have hseq_X : IsSeqCompact (toWeakSpace ℝ X '' Metric.closedBall (0 : X) (max ‖x₀‖ 1)) :=
      TauCeti.isSeqCompact_toWeakSpace_of_isCompact
        (TauCeti.isCompact_toWeakSpace_closedBall hRefl 0 (max ‖x₀‖ 1))
    obtain ⟨wz, _, ψ, hψ, hwz_lim⟩ := hseq_X fun n ↦
      ⟨x n, mem_closedBall_zero_iff.mpr (hnorm_bd n), rfl⟩
    let z : X := (toWeakSpace ℝ X).symm wz
    have hz_w : Tendsto (fun j ↦ toWeakSpace ℝ X (x (ψ j))) atTop (𝓝 (toWeakSpace ℝ X z)) := by
      simpa [Function.comp_def, z] using hwz_lim
    have hz_lim : Tendsto (fun j ↦ f₀ (x (ψ j))) atTop (𝓝 (f₀ z)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz_w f₀
    have hz_ge1 : 1 ≤ f₀ z := ge_of_tendsto hz_lim (Eventually.of_forall fun j ↦ hf₀_ge1 (ψ j))
    have hz_norm_ge1 : 1 ≤ ‖z‖ := hz_ge1.trans ((le_abs_self _).trans
      ((f₀.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) hf₀_norm)))
    have hx_sub_norm : Tendsto (fun j ↦ ‖x (ψ j)‖) atTop (𝓝 1) := by
      have hα_eq : α = 1 := hα1.symm
      rw [← hα_eq]; exact hx_norm_lim.comp hψ.tendsto_atTop
    have hz_norm1 : ‖z‖ = 1 := le_antisymm
      ((NormedSpace.norm_le_liminf_of_tendsto_weak hz_w).trans_eq hx_sub_norm.liminf_eq)
      hz_norm_ge1
    have hkk_eq :=
      (hasAbstractKadecKlee_iff_tendsto_norm (isLinearCoarserTopology_weakTop X)).mp hKK
    have hz_lim := hkk_eq (tendsto_weakTop_iff.mpr hz_w) (hz_norm1 ▸ hx_sub_norm)
    have hz_mem : z ∈ C := hC_cl.mem_of_tendsto hz_lim (Eventually.of_forall fun j ↦ hx_mem (ψ j))
    exact absurd (hdisj_gt1 z hz_mem) (by rw [hz_norm1]; exact lt_irrefl 1)
  · change 1 < α at hα_gt1
    have hx_cauchy : CauchySeq x := by
      let δ := (α - 1) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (hx_norm_lim.eventually (Ioi_mem_nhds (by dsimp only [δ]; linarith : 1 + δ < α)))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hx_norm_lim.eventually (Iio_mem_nhds (lt_add_one α)))
      let K : ℝ := (α + 2) / δ
      have hK : 0 < K := by positivity
      have hbound : ∀ {m n}, max N₁ N₂ ≤ m → m ≤ n → ‖x m - x n‖ ≤ K * (‖x m‖ - ‖x n‖) := by
        intro m n hm hmn
        obtain ⟨t, ht, b, hb, hxn⟩ := mem_drop_iff.mp (hx_drop hmn)
        have htri : ‖x n‖ ≤ t * ‖x m‖ + (1 - t) := by
          rw [hxn]; refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
            Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
          nlinarith [mem_closedBall_zero_iff.mp hb, ht.2]
        have h1t : (1 - t) * δ ≤ ‖x m‖ - ‖x n‖ := by
          have := mul_le_mul_of_nonneg_left (by linarith [hN₁ m ((le_max_left N₁ N₂).trans hm)] :
            δ ≤ ‖x m‖ - 1) (sub_nonneg.mpr ht.2)
          linarith
        have hdiff : x m - x n = (1 - t) • (x m - b) := by rw [hxn]; module
        calc ‖x m - x n‖ = (1 - t) * ‖x m - b‖ := by
              rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
          _ ≤ (1 - t) * (α + 2) := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
              (by linarith [mem_closedBall_zero_iff.mp hb,
                hN₂ m ((le_max_right N₁ N₂).trans hm)])) (sub_nonneg.mpr ht.2)
          _ = K * ((1 - t) * δ) := by dsimp [K]; field_simp [hδ.ne']
          _ ≤ K * (‖x m‖ - ‖x n‖) := mul_le_mul_of_nonneg_left h1t hK.le
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N₃, hN₃⟩ := Metric.cauchySeq_iff.mp hx_norm_lim.cauchySeq (ε / K) (div_pos hε hK)
      refine ⟨max (max N₁ N₂) N₃, fun m hm n hn ↦ ?_⟩
      rcases le_total m n with hmn | hnm
      · rw [dist_eq_norm]
        have hd := hN₃ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
        rw [Real.dist_eq] at hd
        refine (hbound ((le_max_left _ _).trans hm) hmn).trans_lt ?_
        calc K * (‖x m‖ - ‖x n‖) ≤ K * |‖x m‖ - ‖x n‖| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hK.le
          _ < K * (ε / K) := mul_lt_mul_of_pos_left hd hK
          _ = ε := mul_div_cancel₀ ε hK.ne'
      · rw [dist_comm, dist_eq_norm]
        have hd := hN₃ n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm)
        rw [Real.dist_eq] at hd
        refine (hbound ((le_max_left _ _).trans hn) hnm).trans_lt ?_
        calc K * (‖x n‖ - ‖x m‖) ≤ K * |‖x n‖ - ‖x m‖| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hK.le
          _ < K * (ε / K) := mul_lt_mul_of_pos_left hd hK
          _ = ε := mul_div_cancel₀ ε hK.ne'
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    have hy_mem : y ∈ C := hC_cl.mem_of_tendsto hy (Eventually.of_forall hx_mem)
    have hy_drop : ∀ m, y ∈ drop (x m) := fun m ↦ (isClosed_drop (x m)).mem_of_tendsto hy
      (eventually_atTop.mpr ⟨m, fun n hmn ↦ hx_drop hmn⟩)
    have hy_norm : ‖y‖ = α := tendsto_nhds_unique hy.norm hx_norm_lim
    refine ⟨y, hy_mem, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨self_mem_drop y, hy_mem⟩, ?_⟩⟩
    rintro z ⟨hz_drop, hz_mem⟩
    have hz_ge : α ≤ ‖z‖ := le_of_tendsto hd_lim (Eventually.of_forall fun m ↦ by
      have hzm : z ∈ drop (x m) ∩ C := ⟨drop_subset_drop_of_mem (hy_drop m) hz_drop, hz_mem⟩
      exact (Metric.infDist_le_dist_of_mem hzm).trans_eq (dist_zero_left z))
    obtain ⟨t, ht, b, hb, rfl⟩ := mem_drop_iff.mp hz_drop
    have htri : α ≤ t * α + (1 - t) := by
      refine hz_ge.trans ((norm_add_le _ _).trans ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
        hy_norm]
      nlinarith [mem_closedBall_zero_iff.mp hb, ht.2]
    have ht1 : t = 1 := by nlinarith [ht.1, ht.2, hα_gt1]
    simp [ht1]

/-- **Theorem B.1** (`main.tex` L2548--2555): for any real Banach space `X`, the Rolewicz drop
property, approximative compactness, and `H(weak)` together with reflexivity are equivalent. -/
theorem approximative_compactness_tfae (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] : List.TFAE
      [HasDropProperty X, IsApproximativelyCompact X,
        HasAbstractKadecKlee X (weakTop X) ∧
          Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)] := by
  tfae_have 1 → 3 := hasDropProperty_imp
  tfae_have 3 → 1 := fun h ↦ hasDropProperty_of_kadecKlee_of_reflexive h.1 h.2
  tfae_have 3 → 2 := fun h ↦ isApproximativelyCompact_of_kadecKlee_of_reflexive h.1 h.2
  tfae_have 2 → 3 := isApproximativelyCompact_imp
  tfae_finish

theorem hasDropProperty_iff_isApproximativelyCompact (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] : HasDropProperty X ↔ IsApproximativelyCompact X :=
  (approximative_compactness_tfae X).out 1 2

theorem hasDropProperty_iff_kadecKlee_and_reflexive (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] : HasDropProperty X ↔
      HasAbstractKadecKlee X (weakTop X) ∧
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
  (approximative_compactness_tfae X).out 1 3

theorem isApproximativelyCompact_iff_kadecKlee_and_reflexive (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] : IsApproximativelyCompact X ↔
      HasAbstractKadecKlee X (weakTop X) ∧
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
  (approximative_compactness_tfae X).out 2 3

end TheoremB1

/-! ### 2. Non-Vacuity and Boundary Witnesses -/

section Witnesses

private lemma hasAbstractKadecKlee_weakTop_lp_two (ι : Type*) :
    HasAbstractKadecKlee (lp (fun _ : ι ↦ ℝ) 2) (weakTop (lp (fun _ : ι ↦ ℝ) 2)) :=
  hasAbstractKadecKlee_weakTop_iff.mpr inferInstance

theorem hasDropProperty_lp_two (ι : Type*) : HasDropProperty (lp (fun _ : ι ↦ ℝ) 2) :=
  (hasDropProperty_iff_kadecKlee_and_reflexive _).mpr
    ⟨hasAbstractKadecKlee_weakTop_lp_two ι,
      lp.surjective_inclusionInDoubleDual (by norm_num) ENNReal.coe_ne_top⟩

theorem isApproximativelyCompact_lp_two (ι : Type*) :
    IsApproximativelyCompact (lp (fun _ : ι ↦ ℝ) 2) :=
  (hasDropProperty_iff_isApproximativelyCompact _).mp (hasDropProperty_lp_two ι)

theorem continuous_chebyshevProj_lp_two (ι : Type*) {C : Set (lp (fun _ : ι ↦ ℝ) 2)}
    (hne : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) :
    Continuous (NormedSpace.chebyshevProj
      ((isApproximativelyCompact_lp_two ι).isChebyshev hne hcl hcv)) :=
  (isApproximativelyCompact_lp_two ι).continuous_chebyshevProj hne hcl hcv

theorem not_hasDropProperty_lp_one : ¬ HasDropProperty (lp (fun _ : ℕ ↦ ℝ) 1) := fun h ↦
  lp.not_surjective_inclusionInDoubleDual_one
    ((hasDropProperty_iff_kadecKlee_and_reflexive _).mp h).2

end Witnesses

end Papers.arxiv_2411_09430
