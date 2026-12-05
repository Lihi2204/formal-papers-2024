module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "A Refined Proximal Algorithm for Nonconvex
   Multiobjective Optimization in Hilbert Spaces", arXiv:2403.09922,
   https://arxiv.org/abs/2403.09922. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2403.09922/README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.VariationalAnalysis.HilbertMordukhovich
public import Papers.arxiv_2403_09922.ProximalSubproblem

import PaperLib.Optimization.VariationalAnalysis.VariationalPrinciple
import Papers.arxiv_2403_09922.DistanceSubdifferential
import Papers.arxiv_2403_09922.MaxSubdifferential
import Papers.arxiv_2403_09922.ParetoCriticality
import Papers.arxiv_2403_09922.SubdifferentialCalculus
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Necessary Fritz–John Optimality Conditions for Weak Pareto Solutions

Formalization of Theorem 3 (`\label{teoCO}`, `main.tex` lines 258–333) for G. C. Bento,
J. X. Cruz Neto, J. O. Lopes, B. S. Mordukhovich, and P. R. Silva Filho, *A Refined Proximal
Algorithm for Nonconvex Multiobjective Optimization in Hilbert Spaces*, `arXiv:2403.09922v1`
(https://arxiv.org/abs/2403.09922; CC0 1.0 Public Domain Dedication,
https://creativecommons.org/publicdomain/zero/1.0/).

## Main declarations (`namespace Papers.«arxiv-2403.09922»`)

- `mem_hilbertMordukhovichSubdiffReal_of_pos_smul`: positive scalar rescaling invariance of the
  primal Mordukhovich subdifferential.
- `exists_fritzJohn_multipliers_of_isWeaklyEfficient`: Theorem 3 (`\label{teoCO}`), necessary
  Fritz–John multipliers `τ > 0`, `α_i ≥ 0`, `β_j ≥ 0`, `∑ α_i + ∑ β_j = 1`, `β_j * g_j(x^*) = 0`,
  and `0 ∈ ∑ α_i ∂^M f_i(x^*) + ∑ β_j ∂^M g_j(x^*) + τ ∂^M d_C(x^*)`.
- `exists_fritzJohn_normalCone_of_isWeaklyEfficient_of_convex`: convex normal-cone form via
  Theorem 4 (`hilbertMordukhovichSubdiffReal_infDist_subset`).
- `exists_fritzJohn_multipliers_of_isWeaklyEfficient_fin`: `Fin m` / `Fin p` specialization.

## Source correspondence

- `main.tex` lines 258–333 (`\label{teoCO}`, Theorem 3):
  `exists_fritzJohn_multipliers_of_isWeaklyEfficient`,
  `exists_fritzJohn_normalCone_of_isWeaklyEfficient_of_convex`,
  `exists_fritzJohn_multipliers_of_isWeaklyEfficient_fin`.
-/

@[expose] public section

namespace Papers.arxiv_2403_09922

open Filter Function Metric Set Topology Multiobjective VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. Positive scalar rescaling of primal Mordukhovich subdifferentials -/

section Rescaling

/-- If `0 < c` and `w ∈ hilbertMordukhovichSubdiffReal (fun z ↦ c * h z) x`, then
`c⁻¹ • w ∈ hilbertMordukhovichSubdiffReal h x`. -/
theorem mem_hilbertMordukhovichSubdiffReal_of_pos_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {h : H → ℝ} {x w : H} {c : ℝ} (hc : 0 < c)
    (hw : w ∈ hilbertMordukhovichSubdiffReal (fun z ↦ c * h z) x) :
    c⁻¹ • w ∈ hilbertMordukhovichSubdiffReal h x := by
  rcases mem_hilbertMordukhovichSubdiffReal_iff.1 hw with
    ⟨aSeq, bSeq, hbSeq, haSeq, hcaSeq, hbWeak⟩
  refine mem_hilbertMordukhovichSubdiffReal_iff.2
    ⟨aSeq, fun m ↦ c⁻¹ • bSeq m, fun m ↦ ?_, haSeq, ?_, ?_⟩
  · rw [mem_hilbertFrechetSubdiffReal_iff_eventually]; intro ε hε
    obtain ⟨δ', hδ', hb'⟩ := Metric.eventually_nhds_iff.1
      ((mem_hilbertFrechetSubdiffReal_iff_eventually.1 (hbSeq m)) (c * ε) (by positivity))
    refine Metric.eventually_nhds_iff.2 ⟨δ', hδ', fun z hz ↦ ?_⟩
    have h1 := hb' hz
    have hdiv := (div_le_div_iff_of_pos_right hc).2 h1
    have heq : (c * h (aSeq m) + ⟪bSeq m, z - aSeq m⟫_ℝ - c * ε * ‖z - aSeq m‖) / c =
        h (aSeq m) + ⟪c⁻¹ • bSeq m, z - aSeq m⟫_ℝ - ε * ‖z - aSeq m‖ := by
      rw [real_inner_smul_left]; field_simp [hc.ne']
    have heq2 : (c * h z) / c = h z := mul_div_cancel_left₀ _ hc.ne'
    rwa [heq, heq2] at hdiv
  · have hdiv_lim : Tendsto (fun m ↦ (c * h (aSeq m)) / c) atTop (𝓝 ((c * h x) / c)) :=
      hcaSeq.div_const c
    simpa only [mul_div_cancel_left₀ _ hc.ne'] using hdiv_lim
  · refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun L ↦ ?_
    simpa only [map_smul, smul_eq_mul] using
      (tendsto_const_nhds (x := c⁻¹)).mul
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hbWeak L)

end Rescaling

/-! ### 2. Necessary Fritz–John optimality conditions (Theorem 3, `\label{teoCO}`) -/

section FritzJohn

private lemma tendsto_fintype_sum_local {γ M : Type*} [Fintype γ] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {f : γ → ℕ → M} {a : γ → M}
    (hf : ∀ c, Tendsto (f c) atTop (𝓝 (a c))) :
    Tendsto (fun n ↦ ∑ c, f c n) atTop (𝓝 (∑ c, a c)) := by
  classical
  suffices h : ∀ s : Finset γ, Tendsto (fun n ↦ ∑ c ∈ s, f c n) atTop (𝓝 (∑ c ∈ s, a c)) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert c s hc ih =>
    simp only [Finset.sum_insert hc]
    exact (hf c).add ih

/-- **Necessary Fritz–John optimality conditions for weak Pareto solutions** (Theorem 3,
`\label{teoCO}`, `main.tex` line 258): let `C ⊆ H` be closed (`[CompleteSpace H]`), and let
`xStar ∈ ineqConstraintSet C g = {x ∈ C | ∀ j, g j x ≤ 0}` be weakly Pareto efficient for `F` on
`ineqConstraintSet C g`, where each `F · i` (`i : ι`) and `g j` (`j : κ`) is locally Lipschitz
around `xStar`. Then there exist `τ > 0`, `α : ι → ℝ` (`0 ≤ α i`), `β : κ → ℝ` (`0 ≤ β j`),
`u : ι → H`, `v : κ → H`, and `w : H` such that:
- `∑ i, α i + ∑ j, β j = 1` and `∀ j, β j * g j xStar = 0`;
- `u i ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xStar`,
  `v j ∈ hilbertMordukhovichSubdiffReal (g j) xStar`, and
  `w ∈ hilbertMordukhovichSubdiffReal (fun x ↦ Metric.infDist x C) xStar`;
- `∑ i, α i • u i + ∑ j, β j • v j + τ • w = 0`. -/
theorem exists_fritzJohn_multipliers_of_isWeaklyEfficient {H ι κ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Fintype ι] [Nonempty ι] [Fintype κ]
    {C : Set H} {F : H → ι → ℝ} {g : κ → H → ℝ} {xStar : H}
    (hC : IsClosed C) (hxStar : xStar ∈ ineqConstraintSet C g)
    (hF_lip : ∀ i, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xStar ∧ LipschitzOnWith K (fun x ↦ F x i) U)
    (hg_lip : ∀ j, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xStar ∧ LipschitzOnWith K (g j) U)
    (hW : IsWeaklyEfficient (ineqConstraintSet C g) F xStar) :
    ∃ (τ : ℝ) (α : ι → ℝ) (β : κ → ℝ) (u : ι → H) (v : κ → H) (w : H),
      0 < τ ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) ∧
      ∑ i, α i + ∑ j, β j = 1 ∧ (∀ j, β j * g j xStar = 0) ∧
      (∀ i, u i ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xStar) ∧
      (∀ j, v j ∈ hilbertMordukhovichSubdiffReal (g j) xStar) ∧
      w ∈ hilbertMordukhovichSubdiffReal (fun x ↦ Metric.infDist x C) xStar ∧
      ∑ i, α i • u i + ∑ j, β j • v j + τ • w = 0 := by
  classical
  let sAll : Finset (ι ⊕ κ) := Finset.univ
  have hsAll_ne : sAll.Nonempty := ⟨Sum.inl (Classical.arbitrary ι), Finset.mem_univ _⟩
  let fnAll : ι ⊕ κ → H → ℝ
    | Sum.inl i => fun x ↦ F x i
    | Sum.inr j => g j
  have hfnAll_lip : ∀ s : ι ⊕ κ,
      ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xStar ∧ LipschitzOnWith K (fnAll s) U
    | Sum.inl i => hF_lip i
    | Sum.inr j => hg_lip j
  choose K_fn U_fn hU_fn hLip_fn using hfnAll_lip
  have hball_ex : ∀ s : ι ⊕ κ, ∃ r > 0, Metric.closedBall xStar r ⊆ U_fn s := fun s ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (hU_fn s)
    exact ⟨r / 2, half_pos hr,
      fun z hz ↦ hsub ((Metric.mem_closedBall.1 hz).trans_lt (half_lt_self hr))⟩
  let r₀ : ℝ := sAll.inf' hsAll_ne fun s ↦ Classical.choose (hball_ex s)
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff hsAll_ne).2 fun s _ ↦
    (Classical.choose_spec (hball_ex s)).1
  let K : ℝ≥0 := sAll.sup' hsAll_ne K_fn
  have hLip_all : ∀ s : ι ⊕ κ, LipschitzOnWith K (fnAll s) (Metric.closedBall xStar r₀) := fun s ↦
    ((hLip_fn s).mono ((Metric.closedBall_subset_closedBall
      (Finset.inf'_le _ (Finset.mem_univ s))).trans
      (Classical.choose_spec (hball_ex s)).2)).weaken (Finset.le_sup' _ (Finset.mem_univ s))
  have hLip_F : ∀ i, LipschitzOnWith K (fun x ↦ F x i) (Metric.closedBall xStar r₀) :=
    fun i ↦ hLip_all (Sum.inl i)
  have hLip_g : ∀ j, LipschitzOnWith K (g j) (Metric.closedBall xStar r₀) :=
    fun j ↦ hLip_all (Sum.inr j)
  let r₁ : ℝ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  let ε : ℕ → ℝ := fun l ↦ min (1 / ((l : ℝ) + 1)) ((r₁ / 2) ^ 2)
  have hε_pos : ∀ l, 0 < ε l := fun _ ↦ lt_min (by positivity) (by positivity)
  have hε_le_one : ∀ l, ε l ≤ 1 := fun l ↦ by
    refine (min_le_left _ _).trans ?_
    rw [div_le_one (by positivity)]; linarith
  have hsqrt_le : ∀ l, Real.sqrt (ε l) ≤ r₁ / 2 := fun l ↦ by
    calc Real.sqrt (ε l) ≤ Real.sqrt ((r₁ / 2) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = r₁ / 2 := Real.sqrt_sq (by positivity)
  have hsqrt_le_one : ∀ l, Real.sqrt (ε l) ≤ 1 := fun l ↦
    (Real.sqrt_le_sqrt (hε_le_one l)).trans_eq Real.sqrt_one
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun l ↦ (hε_pos l).le) (fun l ↦ min_le_left _ _)
  let S : Set H := C ∩ Metric.closedBall xStar r₀
  have hS_closed : IsClosed S := hC.inter Metric.isClosed_closedBall
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hxStar_S : xStar ∈ S := ⟨hxStar.1, Metric.mem_closedBall_self hr₀.le⟩
  have hstep_l : ∀ l : ℕ, ∃ (z : H) (α : ι → ℝ) (β : κ → ℝ) (u : ι → H) (v : κ → H) (d : H),
      ‖z - xStar‖ ≤ Real.sqrt (ε l) ∧
      0 ≤ maxPenalizedObj F g xStar (ε l) z ∧
      maxPenalizedObj F g xStar (ε l) z ≤ ε l ∧
      (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) ∧ ∑ i, α i + ∑ j, β j = 1 ∧
      (∀ j, β j * (g j z - maxPenalizedObj F g xStar (ε l) z) = 0) ∧
      (∀ i, u i ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) z) ∧
      (∀ j, v j ∈ hilbertMordukhovichSubdiffReal (g j) z) ∧
      d ∈ hilbertMordukhovichSubdiffReal (fun x ↦ Metric.infDist x C) z ∧
      ‖d‖ ≤ 1 ∧
      ‖∑ i, α i • u i + ∑ j, β j • v j + ((K : ℝ) + 1) • d‖ ≤ Real.sqrt (ε l) := fun l ↦ by
    let φS : S → ℝ := fun c ↦ maxPenalizedObj F g xStar (ε l) (c : H)
    have hφS_cont : Continuous φS :=
      (lipschitzOnWith_maxPenalizedObj hLip_F hLip_g).continuousOn.comp_continuous
        continuous_subtype_val fun c ↦ c.2.2
    have hφS_nn : ∀ c : S, 0 ≤ φS c := fun c ↦
      (maxPenalizedObj_pos_of_isWeaklyEfficient hW (hε_pos l) c.2.1).le
    have hφS_xStar : φS ⟨xStar, hxStar_S⟩ ≤ 0 + ε l := by
      rw [zero_add]; exact (maxPenalizedObj_self_eq hxStar (hε_pos l).le).le
    have hsqrt_pos : 0 < Real.sqrt (ε l) := Real.sqrt_pos.2 (hε_pos l)
    obtain ⟨z_sub, hz_ekel, hz_rad, hz_strict, _⟩ :=
      exists_ekeland_two_param hφS_cont.lowerSemicontinuous hφS_nn (hε_pos l) hsqrt_pos hφS_xStar
    have hdiv_sqrt : ε l / Real.sqrt (ε l) = Real.sqrt (ε l) := by
      rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt (hε_pos l).le]
    rw [hdiv_sqrt] at hz_ekel hz_strict
    let z : H := (z_sub : H)
    have hz_xStar : ‖z - xStar‖ ≤ Real.sqrt (ε l) := by
      simpa [z, Subtype.dist_eq, dist_eq_norm] using hz_rad
    have hval_self : maxPenalizedObj F g xStar (ε l) xStar = ε l :=
      maxPenalizedObj_self_eq hxStar (hε_pos l).le
    have hval_nn : 0 ≤ maxPenalizedObj F g xStar (ε l) z := hφS_nn z_sub
    have hval_le : maxPenalizedObj F g xStar (ε l) z ≤ ε l := by
      have h1 : φS z_sub + Real.sqrt (ε l) * dist z_sub ⟨xStar, hxStar_S⟩ ≤ φS ⟨xStar, hxStar_S⟩ :=
        hz_ekel
      dsimp [φS] at h1
      rw [hval_self] at h1
      nlinarith [dist_nonneg (x := z_sub) (y := ⟨xStar, hxStar_S⟩)]
    have hmin_C : ∀ x ∈ C,
        maxPenalizedObj F g xStar (ε l) z + Real.sqrt (ε l) * ‖z - z‖ ≤
          maxPenalizedObj F g xStar (ε l) x + Real.sqrt (ε l) * ‖x - z‖ := fun x hxC ↦ by
      rw [sub_self, norm_zero, mul_zero, add_zero]
      by_cases hx_ball : x ∈ Metric.closedBall xStar r₀
      · by_cases hxeq : (⟨x, ⟨hxC, hx_ball⟩⟩ : S) = z_sub
        · have hx_eq_z : x = z := congrArg Subtype.val hxeq
          subst hx_eq_z; simp
        · have h1 := (hz_strict ⟨x, ⟨hxC, hx_ball⟩⟩ hxeq).le
          simpa [φS, z, Subtype.dist_eq, dist_eq_norm] using h1
      · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx_ball
        have htri : ‖x - xStar‖ ≤ ‖x - z‖ + ‖z - xStar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hxz_ge : Real.sqrt (ε l) ≤ ‖x - z‖ := by
          have : r₁ / 2 ≤ r₀ / 2 := by dsimp [r₁]; linarith
          linarith [hsqrt_le l]
        have hmul : ε l ≤ Real.sqrt (ε l) * ‖x - z‖ := by
          calc ε l = Real.sqrt (ε l) * Real.sqrt (ε l) :=
                (Real.mul_self_sqrt (hε_pos l).le).symm
            _ ≤ Real.sqrt (ε l) * ‖x - z‖ := mul_le_mul_of_nonneg_left hxz_ge hsqrt_pos.le
        linarith [maxPenalizedObj_pos_of_isWeaklyEfficient hW (hε_pos l) hxC]
    have hball_sub : Metric.ball z r₁ ⊆ Metric.closedBall xStar r₀ := fun x hx ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      rw [Metric.mem_closedBall, dist_eq_norm]
      have htri : ‖x - xStar‖ ≤ ‖x - z‖ + ‖z - xStar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have : r₁ + r₁ / 2 ≤ r₀ := by dsimp [r₁]; linarith
      linarith [hsqrt_le l]
    let objPen : H → ℝ := fun x ↦ maxPenalizedObj F g xStar (ε l) x + Real.sqrt (ε l) * ‖x - z‖
    have hobjPen_lip : LipschitzOnWith (K + 1) objPen (Metric.ball z r₁) := by
      refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
      rw [NNReal.coe_add, NNReal.coe_one, add_mul, one_mul, Real.dist_eq, abs_sub_le_iff]
      have hdir : ∀ x y, x ∈ Metric.ball z r₁ → y ∈ Metric.ball z r₁ →
          objPen x - objPen y ≤ (K : ℝ) * dist x y + dist x y := fun x y hx hy ↦ by
        have hd1 := (lipschitzOnWith_iff_dist_le_mul.mp
          ((lipschitzOnWith_maxPenalizedObj (xStar := xStar) (ε := ε l) hLip_F hLip_g).mono
            hball_sub)) x hx y hy
        rw [Real.dist_eq] at hd1
        have h1 : maxPenalizedObj F g xStar (ε l) x - maxPenalizedObj F g xStar (ε l) y ≤
            (K : ℝ) * dist x y := (le_abs_self _).trans hd1
        have h2 : Real.sqrt (ε l) * ‖x - z‖ - Real.sqrt (ε l) * ‖y - z‖ ≤ dist x y := by
          have hsub : ‖x - z‖ - ‖y - z‖ ≤ dist x y := by
            rw [dist_eq_norm]
            simpa only [sub_sub_sub_cancel_right] using norm_sub_norm_le (x - z) (y - z)
          have hmul1 : Real.sqrt (ε l) * (‖x - z‖ - ‖y - z‖) ≤ dist x y := by
            by_cases hnn : 0 ≤ ‖x - z‖ - ‖y - z‖
            · exact (mul_le_mul_of_nonneg_right (hsqrt_le_one l) hnn).trans (by linarith)
            · push Not at hnn
              have hle0 : Real.sqrt (ε l) * (‖x - z‖ - ‖y - z‖) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos hsqrt_pos.le hnn.le
              exact hle0.trans dist_nonneg
          linarith
        dsimp [objPen]; linarith
      exact ⟨hdir a b ha hb, by rw [dist_comm a b]; exact hdir b a hb ha⟩
    have hlocMin : IsLocalMin
        (fun x ↦ objPen x + (((K + 1 : ℝ≥0) : ℝ) * Metric.infDist x C)) z :=
      isLocalMin_add_mul_infDist_of_isMinOn_lipschitzOnWith z_sub.2.1 hr₁ hobjPen_lip hmin_C
    have hzero_mord : (0 : H) ∈ hilbertMordukhovichSubdiffReal
        (fun x ↦ objPen x + ((K : ℝ) + 1) * Metric.infDist x C) z := by
      have h1 := hilbertFrechetSubdiffReal_subset_hilbertMordukhovichSubdiffReal _ z
        (zero_mem_hilbertFrechetSubdiffReal_of_isLocalMin hlocMin)
      simpa only [NNReal.coe_add, NNReal.coe_one] using h1
    have hdist_cont : ∀ᶠ x in 𝓝 z,
        LowerSemicontinuousAt (fun y ↦ ((K : ℝ) + 1) * Metric.infDist y C) x :=
      Eventually.of_forall fun _ ↦
        (continuous_const.mul (Metric.continuous_infDist_pt C)).continuousAt.lowerSemicontinuousAt
    rcases hilbertMordukhovichSubdiffReal_add_subset (Metric.ball_mem_nhds z hr₁) hobjPen_lip
      hdist_cont hzero_mord with ⟨w_pen, hw_pen, v_tilde, hv_tilde, hsum_zero1⟩
    have hnorm_cont : ∀ᶠ x in 𝓝 z,
        LowerSemicontinuousAt (fun y ↦ Real.sqrt (ε l) * ‖y - z‖) x :=
      Eventually.of_forall fun _ ↦
        (continuous_const.mul
          (continuous_id.sub continuous_const).norm).continuousAt.lowerSemicontinuousAt
    rcases hilbertMordukhovichSubdiffReal_add_subset (Metric.ball_mem_nhds z hr₁)
      ((lipschitzOnWith_maxPenalizedObj hLip_F hLip_g).mono hball_sub) hnorm_cont hw_pen with
      ⟨ω, hω, u_tilde, hu_tilde, rfl⟩
    have hu_tilde_norm : ‖u_tilde‖ ≤ Real.sqrt (ε l) := by
      have hLip_norm : LipschitzOnWith (Real.toNNReal (Real.sqrt (ε l)))
          (fun y : H ↦ Real.sqrt (ε l) * ‖y - z‖) Set.univ := by
        refine (LipschitzWith.of_dist_le_mul fun a b ↦ ?_).lipschitzOnWith
        rw [Real.coe_toNNReal _ hsqrt_pos.le, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_nonneg hsqrt_pos.le, dist_eq_norm]
        have htri_ab : |‖a - z‖ - ‖b - z‖| ≤ ‖a - b‖ := by
          simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (a - z) (b - z)
        exact mul_le_mul_of_nonneg_left htri_ab hsqrt_pos.le
      simpa only [Real.coe_toNNReal _ hsqrt_pos.le] using
        norm_le_of_mem_hilbertMordukhovichSubdiffReal Filter.univ_mem hLip_norm hu_tilde
    have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    let d : H := ((K : ℝ) + 1)⁻¹ • v_tilde
    have hd_mem : d ∈ hilbertMordukhovichSubdiffReal (fun x ↦ Metric.infDist x C) z :=
      mem_hilbertMordukhovichSubdiffReal_of_pos_smul hK1_pos hv_tilde
    have hd_norm : ‖d‖ ≤ 1 := by
      have h1 := hilbertMordukhovichSubdiffReal_infDist_subset_closedBall C z hd_mem
      rwa [Metric.mem_closedBall, dist_zero_right] at h1
    have hd_smul : ((K : ℝ) + 1) • d = v_tilde := smul_inv_smul₀ hK1_pos.ne' v_tilde
    -- Decompose `ω ∈ ∂^M (maxPenalizedObj F g xStar (ε l)) z` via `sup'_subset`
    obtain ⟨μ, sub, hμ_nn, hμ_sum, hμ_slack, hsub_mem, hω_eq⟩ :=
      hilbertMordukhovichSubdiffReal_sup'_subset Finset.univ Finset.univ_nonempty
        (fun s _ ↦ by
          cases s with
          | inl i =>
            refine ⟨K, Metric.ball xStar r₀, Metric.isOpen_ball.mem_nhds
              (Metric.mem_ball.2 (by
                rw [dist_eq_norm]
                exact (hz_xStar.trans (hsqrt_le l)).trans_lt (by dsimp [r₁]; linarith))), ?_⟩
            refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
            have hd := (lipschitzOnWith_iff_dist_le_mul.mp (hLip_F i)) a
              (Metric.ball_subset_closedBall ha) b (Metric.ball_subset_closedBall hb)
            simpa only [maxPenalizedTerm_inl, Real.dist_eq, add_sub_add_right_eq_sub,
              sub_sub_sub_cancel_right] using hd
          | inr j =>
            refine ⟨K, Metric.ball xStar r₀, Metric.isOpen_ball.mem_nhds
              (Metric.mem_ball.2 (by
                rw [dist_eq_norm]
                exact (hz_xStar.trans (hsqrt_le l)).trans_lt (by dsimp [r₁]; linarith))), ?_⟩
            exact (hLip_g j).mono Metric.ball_subset_closedBall) hω
    let α : ι → ℝ := fun i ↦ μ (Sum.inl i)
    let β : κ → ℝ := fun j ↦ μ (Sum.inr j)
    let u : ι → H := fun i ↦ sub (Sum.inl i)
    let v : κ → H := fun j ↦ sub (Sum.inr j)
    have hαβ_sum : ∑ i, α i + ∑ j, β j = 1 := by
      simpa only [α, β, Fintype.sum_sum_type] using hμ_sum
    have hu_mem : ∀ i, u i ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) z := fun i ↦ by
      have h1 := hsub_mem (Sum.inl i) (Finset.mem_univ _)
      dsimp [u] at h1
      have hfun : (fun x ↦ F x i - F xStar i + ε l) = fun x ↦ F x i - (F xStar i - ε l) := by
        ext x; ring
      rw [hfun, hilbertMordukhovichSubdiffReal_sub_const] at h1
      exact h1
    have hcomb_ω : ∑ i, α i • u i + ∑ j, β j • v j = ω := by
      simpa only [α, β, u, v, Fintype.sum_sum_type] using hω_eq
    have hres_norm : ‖∑ i, α i • u i + ∑ j, β j • v j + ((K : ℝ) + 1) • d‖ ≤ Real.sqrt (ε l) := by
      rw [hcomb_ω, hd_smul]
      have heq : ω + v_tilde = -u_tilde := by
        have : ω + u_tilde + v_tilde = 0 := hsum_zero1
        calc ω + v_tilde = (ω + u_tilde + v_tilde) - u_tilde := by abel
          _ = -u_tilde := by rw [this, zero_sub]
      rw [heq, norm_neg]
      exact hu_tilde_norm
    exact ⟨z, α, β, u, v, d, hz_xStar, hval_nn, hval_le,
      fun i ↦ hμ_nn _ (Finset.mem_univ _), fun j ↦ hμ_nn _ (Finset.mem_univ _),
      hαβ_sum, fun j ↦ hμ_slack (Sum.inr j) (Finset.mem_univ _),
      hu_mem, fun j ↦ hsub_mem (Sum.inr j) (Finset.mem_univ _),
      hd_mem, hd_norm, hres_norm⟩
  choose zSeq αSeq βSeq uSeq vSeq dSeq hz_xStar hval_nn hval_le hα_nn hβ_nn hαβ_sum
    hβ_slack hu_mem hv_mem hd_mem hd_norm hres_norm using hstep_l
  -- Uniform norm bounds on `uSeq l i` and `vSeq l j`
  have hz_ball_r₁ : ∀ l, zSeq l ∈ Metric.ball xStar r₁ := fun l ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hz_xStar l).trans_lt ((hsqrt_le l).trans_lt (half_lt_self hr₁))
  have hu_norm : ∀ l i, ‖uSeq l i‖ ≤ K := fun l i ↦
    norm_le_of_mem_hilbertMordukhovichSubdiffReal
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (hz_ball_r₁ l))
        (fun x hx ↦ Metric.closedBall_subset_closedBall (half_le_self hr₀.le)
          (Metric.ball_subset_closedBall hx)))
      (hLip_F i) (hu_mem l i)
  have hv_norm : ∀ l j, ‖vSeq l j‖ ≤ K := fun l j ↦
    norm_le_of_mem_hilbertMordukhovichSubdiffReal
      (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (hz_ball_r₁ l))
        (fun x hx ↦ Metric.closedBall_subset_closedBall (half_le_self hr₀.le)
          (Metric.ball_subset_closedBall hx)))
      (hLip_g j) (hv_mem l j)
  -- Extract jointly convergent subsequences in `[0, 1]^{ι ⊕ κ}` and weakly in `H^{ι ⊕ κ ⊕ Unit}`
  let μSeq : ℕ → ι ⊕ κ → ℝ := fun l s ↦ Sum.elim (αSeq l) (βSeq l) s
  obtain ⟨φ₁, μ, hφ₁, hμ_nn, _, hμ_lim⟩ :=
    exists_subseq_tendsto_Icc_finset (s := (Finset.univ : Finset (ι ⊕ κ))) (μ := μSeq)
      (fun l s _ ↦ by cases s with | inl i => exact hα_nn l i | inr j => exact hβ_nn l j)
      (fun l s _ ↦ by
        dsimp [μSeq]
        cases s with
        | inl i =>
          simp only [Sum.elim_inl]
          have h1 := Finset.single_le_sum (fun i' _ ↦ hα_nn l i') (Finset.mem_univ i)
          have h2 := Finset.sum_nonneg (fun j' (_ : j' ∈ Finset.univ) ↦ hβ_nn l j')
          linarith [hαβ_sum l]
        | inr j =>
          simp only [Sum.elim_inr]
          have h1 := Finset.single_le_sum (fun j' _ ↦ hβ_nn l j') (Finset.mem_univ j)
          have h2 := Finset.sum_nonneg (fun i' (_ : i' ∈ Finset.univ) ↦ hα_nn l i')
          linarith [hαβ_sum l])
  let C_vec : ℝ := (K : ℝ) + 1
  have hC_vec : 0 ≤ C_vec := by positivity
  let vecSeq : ℕ → (ι ⊕ κ) ⊕ Unit → H := fun l q ↦ match q with
    | Sum.inl (Sum.inl i) => uSeq (φ₁ l) i
    | Sum.inl (Sum.inr j) => vSeq (φ₁ l) j
    | Sum.inr () => dSeq (φ₁ l)
  obtain ⟨φ₂, vec, hφ₂, _, hvec_weak⟩ :=
    exists_subseq_tendsto_weak_finset (s := (Finset.univ : Finset ((ι ⊕ κ) ⊕ Unit)))
      (u := vecSeq) hC_vec fun l q _ ↦ by
      dsimp [vecSeq, C_vec]
      rcases q with (i | j) | ⟨⟩
      · linarith [hu_norm (φ₁ l) i]
      · linarith [hv_norm (φ₁ l) j]
      · linarith [hd_norm (φ₁ l), K.coe_nonneg]
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hsqrt_tendsto : Tendsto (fun l ↦ Real.sqrt (ε l)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hε_tendsto
  have hz_lim : Tendsto (fun n ↦ zSeq (φ n)) atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hz_xStar (φ n))
      (hsqrt_tendsto.comp hφ.tendsto_atTop)
  let α : ι → ℝ := fun i ↦ μ (Sum.inl i)
  let β : κ → ℝ := fun j ↦ μ (Sum.inr j)
  let u : ι → H := fun i ↦ vec (Sum.inl (Sum.inl i))
  let v : κ → H := fun j ↦ vec (Sum.inl (Sum.inr j))
  let w : H := vec (Sum.inr ())
  have hα_lim : ∀ i, Tendsto (fun n ↦ αSeq (φ n) i) atTop (𝓝 (α i)) := fun i ↦
    (hμ_lim (Sum.inl i) (Finset.mem_univ _)).comp hφ₂.tendsto_atTop
  have hβ_lim : ∀ j, Tendsto (fun n ↦ βSeq (φ n) j) atTop (𝓝 (β j)) := fun j ↦
    (hμ_lim (Sum.inr j) (Finset.mem_univ _)).comp hφ₂.tendsto_atTop
  have hu_weak : ∀ i, Tendsto (fun n ↦ toWeakSpace ℝ H (uSeq (φ n) i)) atTop
      (𝓝 (toWeakSpace ℝ H (u i))) := fun i ↦
    hvec_weak (Sum.inl (Sum.inl i)) (Finset.mem_univ _)
  have hv_weak : ∀ j, Tendsto (fun n ↦ toWeakSpace ℝ H (vSeq (φ n) j)) atTop
      (𝓝 (toWeakSpace ℝ H (v j))) := fun j ↦
    hvec_weak (Sum.inl (Sum.inr j)) (Finset.mem_univ _)
  have hw_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (dSeq (φ n))) atTop
      (𝓝 (toWeakSpace ℝ H w)) :=
    hvec_weak (Sum.inr ()) (Finset.mem_univ _)
  have hαβ_lim_sum : ∑ i, α i + ∑ j, β j = 1 := by
    have hlim : Tendsto (fun n ↦ ∑ i, αSeq (φ n) i + ∑ j, βSeq (φ n) j) atTop
        (𝓝 (∑ i, α i + ∑ j, β j)) :=
      (tendsto_fintype_sum_local hα_lim).add (tendsto_fintype_sum_local hβ_lim)
    have hconst : (fun n ↦ ∑ i, αSeq (φ n) i + ∑ j, βSeq (φ n) j) = fun _ ↦ (1 : ℝ) :=
      funext fun n ↦ hαβ_sum (φ n)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hβ_lim_slack : ∀ j, β j * g j xStar = 0 := fun j ↦ by
    have hg_cont : ContinuousAt (g j) xStar :=
      (hLip_g j).continuousOn.continuousAt (Metric.closedBall_mem_nhds xStar hr₀)
    have hval_lim : Tendsto (fun n ↦ maxPenalizedObj F g xStar (ε (φ n)) (zSeq (φ n)))
        atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ hval_nn (φ n)) (fun n ↦ hval_le (φ n))
        (hε_tendsto.comp hφ.tendsto_atTop)
    have hlim : Tendsto
        (fun n ↦ βSeq (φ n) j *
          (g j (zSeq (φ n)) - maxPenalizedObj F g xStar (ε (φ n)) (zSeq (φ n))))
        atTop (𝓝 (β j * (g j xStar - 0))) :=
      (hβ_lim j).mul ((hg_cont.tendsto.comp hz_lim).sub hval_lim)
    have hzero :
        (fun n ↦ βSeq (φ n) j *
          (g j (zSeq (φ n)) - maxPenalizedObj F g xStar (ε (φ n)) (zSeq (φ n)))) =
        fun _ ↦ (0 : ℝ) := funext fun n ↦ hβ_slack (φ n) j
    rw [hzero, sub_zero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hu_lim_mem : ∀ i, u i ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xStar := fun i ↦
    mem_hilbertMordukhovichSubdiffReal_of_tendsto_norm_weak
      (Metric.closedBall_mem_nhds xStar hr₀) (hLip_F i) hz_lim
      (fun n ↦ hu_mem (φ n) i) (hu_weak i)
  have hv_lim_mem : ∀ j, v j ∈ hilbertMordukhovichSubdiffReal (g j) xStar := fun j ↦
    mem_hilbertMordukhovichSubdiffReal_of_tendsto_norm_weak
      (Metric.closedBall_mem_nhds xStar hr₀) (hLip_g j) hz_lim
      (fun n ↦ hv_mem (φ n) j) (hv_weak j)
  have hw_lim_mem : w ∈ hilbertMordukhovichSubdiffReal (fun x ↦ Metric.infDist x C) xStar := by
    have hLip_dist : LipschitzOnWith 1 (fun x : H ↦ Metric.infDist x C) Set.univ := by
      refine (LipschitzWith.of_dist_le_mul fun a b ↦ ?_).lipschitzOnWith
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
      exact ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := a) (y := b) (s := C)],
        by rw [dist_comm a b]
           linarith [Metric.infDist_le_infDist_add_dist (x := b) (y := a) (s := C)]⟩
    exact mem_hilbertMordukhovichSubdiffReal_of_tendsto_norm_weak Filter.univ_mem hLip_dist hz_lim
      (fun n ↦ hd_mem (φ n)) hw_weak
  have hcomb_lim : ∑ i, α i • u i + ∑ j, β j • v j + ((K : ℝ) + 1) • w = 0 := by
    let resSeq : ℕ → H := fun n ↦
      ∑ i, αSeq (φ n) i • uSeq (φ n) i + ∑ j, βSeq (φ n) j • vSeq (φ n) j +
        ((K : ℝ) + 1) • dSeq (φ n)
    have hres_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (resSeq n)) atTop
        (𝓝 (toWeakSpace ℝ H (∑ i, α i • u i + ∑ j, β j • v j + ((K : ℝ) + 1) • w))) := by
      simp only [resSeq, map_add, map_sum, map_smul]
      exact ((tendsto_fintype_sum_local fun i ↦ (hα_lim i).smul (hu_weak i)).add
        (tendsto_fintype_sum_local fun j ↦ (hβ_lim j).smul (hv_weak j))).add
        (tendsto_const_nhds.smul hw_weak)
    have hres_zero : Tendsto (fun n ↦ toWeakSpace ℝ H (resSeq n)) atTop
        (𝓝 (toWeakSpace ℝ H 0)) := by
      have hnorm0 : Tendsto resSeq atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2
          (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hres_norm (φ n))
            (hsqrt_tendsto.comp hφ.tendsto_atTop))
      refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun L ↦ ?_
      simpa only [Function.comp_def, map_zero] using (L.continuous.tendsto 0).comp hnorm0
    exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hres_weak hres_zero)
  exact ⟨(K : ℝ) + 1, α, β, u, v, w, by positivity,
    fun i ↦ hμ_nn (Sum.inl i) (Finset.mem_univ _),
    fun j ↦ hμ_nn (Sum.inr j) (Finset.mem_univ _),
    hαβ_lim_sum, hβ_lim_slack, hu_lim_mem, hv_lim_mem, hw_lim_mem, hcomb_lim⟩

/-- **Normal-cone specialization of Theorem 3**: for any closed set `C ⊆ H`, Theorem 4
(`hilbertMordukhovichSubdiffReal_infDist_subset`) converts `τ • w` into a Mordukhovich normal
vector `-(∑ i, α i • u i + ∑ j, β j • v j) ∈ hilbertMordukhovichNormalCone C xStar`. -/
theorem exists_fritzJohn_normalCone_of_isWeaklyEfficient {H ι κ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Fintype ι] [Nonempty ι] [Fintype κ]
    {C : Set H} {F : H → ι → ℝ} {g : κ → H → ℝ} {xStar : H}
    (hC_closed : IsClosed C) (hxStar : xStar ∈ ineqConstraintSet C g)
    (hF_lip : ∀ i, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xStar ∧ LipschitzOnWith K (fun x ↦ F x i) U)
    (hg_lip : ∀ j, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xStar ∧ LipschitzOnWith K (g j) U)
    (hW : IsWeaklyEfficient (ineqConstraintSet C g) F xStar) :
    ∃ (α : ι → ℝ) (β : κ → ℝ) (u : ι → H) (v : κ → H),
      (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) ∧
      ∑ i, α i + ∑ j, β j = 1 ∧ (∀ j, β j * g j xStar = 0) ∧
      (∀ i, u i ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xStar) ∧
      (∀ j, v j ∈ hilbertMordukhovichSubdiffReal (g j) xStar) ∧
      -(∑ i, α i • u i + ∑ j, β j • v j) ∈ hilbertMordukhovichNormalCone C xStar := by
  obtain ⟨τ, α, β, u, v, w, hτ, hα, hβ, hsum, hslack, hu, hv, hw, hcomb⟩ :=
    exists_fritzJohn_multipliers_of_isWeaklyEfficient hC_closed hxStar hF_lip hg_lip hW
  have hneg_eq : -(∑ i, α i • u i + ∑ j, β j • v j) = τ • w := by
    calc -(∑ i, α i • u i + ∑ j, β j • v j)
        = -(∑ i, α i • u i + ∑ j, β j • v j + τ • w) + τ • w := by abel
      _ = τ • w := by rw [hcomb, neg_zero, zero_add]
  refine ⟨α, β, u, v, hα, hβ, hsum, hslack, hu, hv, ?_⟩
  rw [hneg_eq, hilbertMordukhovichNormalCone_eq_iUnion_smul_subdiff_infDist
    ⟨xStar, hxStar.1⟩ hC_closed hxStar.1]
  exact Set.mem_iUnion.2 ⟨τ, Set.mem_iUnion.2 ⟨hτ, Set.smul_mem_smul_set hw⟩⟩

/-- **Convex normal-cone specialization of Theorem 3**: when `C ⊆ H` is closed and convex,
`-(∑ i, α i • u i + ∑ j, β j • v j)` lies in the convex normal cone
`convexNormalCone C xStar` (`main.tex` line 322). -/
theorem exists_fritzJohn_convexNormalCone_of_isWeaklyEfficient {H ι κ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Fintype ι] [Nonempty ι] [Fintype κ]
    {C : Set H} {F : H → ι → ℝ} {g : κ → H → ℝ} {xStar : H}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hxStar : xStar ∈ ineqConstraintSet C g)
    (hF_lip : ∀ i, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xStar ∧ LipschitzOnWith K (fun x ↦ F x i) U)
    (hg_lip : ∀ j, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xStar ∧ LipschitzOnWith K (g j) U)
    (hW : IsWeaklyEfficient (ineqConstraintSet C g) F xStar) :
    ∃ (α : ι → ℝ) (β : κ → ℝ) (u : ι → H) (v : κ → H),
      (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) ∧
      ∑ i, α i + ∑ j, β j = 1 ∧ (∀ j, β j * g j xStar = 0) ∧
      (∀ i, u i ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xStar) ∧
      (∀ j, v j ∈ hilbertMordukhovichSubdiffReal (g j) xStar) ∧
      -(∑ i, α i • u i + ∑ j, β j • v j) ∈ convexNormalCone C xStar := by
  obtain ⟨α, β, u, v, hα, hβ, hsum, hslack, hu, hv, hnc⟩ :=
    exists_fritzJohn_normalCone_of_isWeaklyEfficient hC_closed hxStar hF_lip hg_lip hW
  rw [hilbertMordukhovichNormalCone_eq_convexNormalCone hC_conv] at hnc
  exact ⟨α, β, u, v, hα, hβ, hsum, hslack, hu, hv, hnc⟩

/-- `Fin m` / `Fin p` specialization of `exists_fritzJohn_multipliers_of_isWeaklyEfficient`
(`main.tex` line 258). -/
theorem exists_fritzJohn_multipliers_of_isWeaklyEfficient_fin {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {m p : ℕ} [NeZero m] {C : Set H} {F : H → Fin m → ℝ} {g : Fin p → H → ℝ} {xStar : H}
    (hC : IsClosed C) (hxStar : xStar ∈ ineqConstraintSet C g)
    (hF_lip : ∀ i, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xStar ∧ LipschitzOnWith K (fun x ↦ F x i) U)
    (hg_lip : ∀ j, ∃ (K : ℝ≥0) (U : Set H), U ∈ 𝓝 xStar ∧ LipschitzOnWith K (g j) U)
    (hW : IsWeaklyEfficient (ineqConstraintSet C g) F xStar) :
    ∃ (τ : ℝ) (α : Fin m → ℝ) (β : Fin p → ℝ) (u : Fin m → H) (v : Fin p → H) (w : H),
      0 < τ ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) ∧
      ∑ i, α i + ∑ j, β j = 1 ∧ (∀ j, β j * g j xStar = 0) ∧
      (∀ i, u i ∈ hilbertMordukhovichSubdiffReal (fun x ↦ F x i) xStar) ∧
      (∀ j, v j ∈ hilbertMordukhovichSubdiffReal (g j) xStar) ∧
      w ∈ hilbertMordukhovichSubdiffReal (fun x ↦ Metric.infDist x C) xStar ∧
      ∑ i, α i • u i + ∑ j, β j • v j + τ • w = 0 :=
  exists_fritzJohn_multipliers_of_isWeaklyEfficient hC hxStar hF_lip hg_lip hW

end FritzJohn

end Papers.arxiv_2403_09922
