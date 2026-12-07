module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Debankur Mukherjee, Adam
   Wierman, "Optimal Decentralized Smoothed Online Convex Optimization", arXiv:2411.08355 (v2),
   https://arxiv.org/abs/2411.08355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08355.LpcSpatialDecay

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Algebra.Order.Chebyshev

/-!
# Uniform-in-`N` and Sub-Diameter Competitive Ratio Bounds for `LPC(k, r)`

This module deduces uniform-in-horizon and uniform-in-`N` competitive-ratio upper bounds for
Local Predictive Control `IsLpcSeq` valid in the strict sub-diameter regime `r < diam(G)`, from
the spatial perturbation decay proved in `Papers.arxiv_2411_08355.LpcSpatialDecay`.

## Main declarations

* `lpc_uniform_cr_le_of_ball_card`: uniform-in-horizon `LPC(k, r)` competitive-ratio upper bound
  valid for `r < diam(G)` whenever `(rHopBall G r j).card ≤ B` and
  `lpcSpatialDecayFactor μ β l G.maxDegree r * B ≤ (μ / (2 * (1 + μ))) ^ 2`.
* `lpc_cycleGraph_uniform_cr_le`: uniform-in-`N` and uniform-in-`T` `LPC(k, r)` competitive-ratio
  upper bound on `cycleGraph N` (`3 ≤ N`) for all `r ≥ R₁` (including `r < diam(cycleGraph N)`).
* `lpc_cycleGraph_strict_subdiam_witness`: non-vacuity witness showing the strict sub-diameter
  regime `2 ≤ r < diam(cycleGraph N)` is inhabited simultaneously with all standing hypotheses.
* `exists_isLpcSeq_of_strongConvexOn`: unconditional existence of `IsLpcSeq` trajectories for all
  `0 < μ`, `0 ≤ β`, and strongly convex hitting costs.
* `lpc_cycleGraph_uniform_cr_nonvacuous`: end-to-end non-vacuity witness for
  `lpc_cycleGraph_uniform_cr_le` in the strict sub-diameter regime `2 ≤ r < diam(cycleGraph N)`
  with `0 < optTotalCost` and an explicit `IsLpcSeq` trajectory.

## Source correspondence

From `main.tex` (`arXiv:2411.08355v2`):

* Section 4 (`main.tex:300, 308-310`, Corollary 4.1):
  `N`-independent sub-diameter competitive-ratio bounds strengthening the fixed-graph comparison in
  `LpcSuboptimality.lean`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2411_08355

/-- Uniform-in-horizon `LPC(k, r)` competitive-ratio upper bound valid even for `r < diam(G)`
whenever every `r`-hop neighborhood has cardinality at most `B` and the spatial decay factor
satisfies `lpcSpatialDecayFactor μ β l G.maxDegree r * B ≤ (μ / (2 * (1 + μ))) ^ 2`. -/
theorem lpc_uniform_cr_le_of_ball_card {T N d rDim B : ℕ} {E : Type*} [Fintype E]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N)
    (hG : G.IsGraphOrientation src tgt) {m l : ℝ} (hl : 0 ≤ l)
    (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ Lf β : ℝ}
    (hμ : 0 < μ) (hLf : 0 ≤ Lf)
    (hf_sc : ∀ t i, StrongConvexOn Set.univ μ (f t i))
    (hf_sm : ∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i)))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hβ : 0 ≤ β) {k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r)
    (hB : ∀ j : Fin N, (rHopBall G r j).card ≤ B)
    (hsp : lpcSpatialDecayFactor μ β l G.maxDegree r * (B : ℝ) ≤ (μ / (2 * (1 + μ))) ^ 2)
    {x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : IsLpcSeq G f A src tgt β r k 0 x) :
    totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 x ≤
      (1 + 4 * mpcCrCoeff μ Lf β l G.maxDegree * (robdQ μ) ^ (2 * k) +
          4 * (Lf + 2 * β * l * (G.maxDegree : ℝ) + 4) * ((1 + μ) / μ) ^ 2 *
            (k : ℝ) * lpcSpatialDecayFactor μ β l G.maxDegree r * (B : ℝ)) *
        optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 := by
  have hsc_tot := strongConvexOn_totalCost hf_sc hβ A src tgt (0 : Fin N → EuclideanSpace ℝ (Fin d))
  obtain ⟨XOpt, hXOpt_min, _⟩ :=
    PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn hμ hsc_tot
  let xOpt : Fin T → Fin N → EuclideanSpace ℝ (Fin d) := fun t i ↦ XOpt t i
  have hxOpt_min : IsMinOn (totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0) Set.univ
      xOpt := fun z _ ↦ by
    simpa [xOpt] using hXOpt_min (mem_univ (WithLp.toLp 2 fun t ↦ WithLp.toLp 2 (z t)))
  have hopt_eq : optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 =
      totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt := by
    refine le_antisymm
      (optTotalCost_le_totalCost (bddBelow_range_totalCost hf_nn _ _ _ hβ 0) xOpt) ?_
    rw [optTotalCost_def]
    exact le_csInf (Set.range_nonempty _) (Set.forall_mem_range.2 fun z ↦ hxOpt_min (mem_univ z))
  have hdesc := totalCost_sub_opt_le hG hf_sm hβ hl hA 0 hxOpt_min (x := x)
  have hmpc_ex : ∀ t : Fin T,
      ∃ yMpc : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d),
        IsMinOn (mpcWindowObj f A src tgt β t k (prevAction x 0 t)) Set.univ yMpc := fun t ↦ by
    let obj : TrajSpace (min k (T - t.val)) N d → ℝ := fun Y ↦
      mpcWindowObj f A src tgt β t k (prevAction x 0 t) (fun τ j ↦ Y τ j)
    let fWin : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun τ ↦ f ⟨t.val + τ.val, by omega⟩
    have hobj_eq : obj = fun Y : TrajSpace (min k (T - t.val)) N d ↦
        totalCost fWin (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β (prevAction x 0 t)
          (fun τ j ↦ Y τ j) := by
      funext Y; simp only [obj, totalCost_def, mpcWindowObj_def, fWin]
    have hsc_win : StrongConvexOn Set.univ μ obj := by
      rw [hobj_eq]
      exact strongConvexOn_totalCost (fun τ j ↦ hf_sc ⟨t.val + τ.val, by omega⟩ j) hβ A src tgt _
    obtain ⟨YStar, hY_min, _⟩ :=
      PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn hμ hsc_win
    refine ⟨fun τ j ↦ YStar τ j, fun z _ ↦ ?_⟩
    simpa [obj] using hY_min (mem_univ (WithLp.toLp 2 fun τ ↦ WithLp.toLp 2 (z τ)))
  let yMpc : ∀ t : Fin T, Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ Classical.choose (hmpc_ex t)
  have hyMpc_min : ∀ t : Fin T,
      IsMinOn (mpcWindowObj f A src tgt β t k (prevAction x 0 t)) Set.univ (yMpc t) :=
    fun t ↦ Classical.choose_spec (hmpc_ex t)
  let a : Fin T → ℝ := fun t ↦ ‖WithLp.toLp 2 (x t) - WithLp.toLp 2 (xOpt t)‖
  let aPrev : Fin T → ℝ := fun t ↦
    ‖WithLp.toLp 2 (prevAction x 0 t) - WithLp.toLp 2 (prevAction xOpt 0 t)‖
  let e : Fin T → ℝ := fun t ↦
    ‖WithLp.toLp 2 (x t) - WithLp.toLp 2 (yMpc t ⟨0, lt_min hk (Nat.sub_pos_of_lt t.isLt)⟩)‖
  let s : Fin T → ℝ := fun t ↦
    if htk : t.val + k < T then
      ‖WithLp.toLp 2 (xOpt ⟨t.val + k, htk⟩) - WithLp.toLp 2 (xOpt ⟨t.val + k - 1, by omega⟩)‖
    else 0
  let γ : ℝ := 1 / (1 + μ)
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h1γ : 1 - γ = μ / (1 + μ) := by
    dsimp only [γ]; field_simp [(by linarith : 1 + μ ≠ 0)]; ring
  have h1γ_pos : 0 < 1 - γ := sub_pos.2 hγ1
  have hstep_sq : ∀ t : Fin T,
      a t ^ 2 ≤ γ * aPrev t ^ 2 +
        (2 * (1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) * s t ^ 2 + 2 * e t ^ 2) / (1 - γ) :=
    fun t ↦ by
      have hmpc_step := norm_mpcWindow_min_sub_opt_step hμ hf_sc hf_sm hβ A src tgt 0 hxOpt_min
        hk t (hyMpc_min t)
      have htri : a t ≤ ‖WithLp.toLp 2 (yMpc t ⟨0, lt_min hk (Nat.sub_pos_of_lt t.isLt)⟩) -
          WithLp.toLp 2 (xOpt t)‖ + e t := by
        dsimp only [a, e]
        calc ‖WithLp.toLp 2 (x t) - WithLp.toLp 2 (xOpt t)‖
            = ‖(WithLp.toLp 2 (yMpc t ⟨0, _⟩) - WithLp.toLp 2 (xOpt t)) +
                (WithLp.toLp 2 (x t) - WithLp.toLp 2 (yMpc t ⟨0, _⟩))‖ := by
                congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have hcomb : a t ≤ γ * aPrev t + ((1 + robdQ μ) * (robdQ μ) ^ k * s t + e t) := by
        dsimp only [γ, aPrev] at *; linarith
      have hsq1 : a t ^ 2 ≤ (γ * aPrev t + ((1 + robdQ μ) * (robdQ μ) ^ k * s t + e t)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcomb 2
      have hsq2 := sq_contraction_add_le hγ0 hγ1 (a := aPrev t)
        (b := (1 + robdQ μ) * (robdQ μ) ^ k * s t + e t)
      have hsq_b : ((1 + robdQ μ) * (robdQ μ) ^ k * s t + e t) ^ 2 ≤
          2 * (1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) * s t ^ 2 + 2 * e t ^ 2 := by
        have h1 : ((1 + robdQ μ) * (robdQ μ) ^ k * s t + e t) ^ 2 ≤
            2 * ((1 + robdQ μ) * (robdQ μ) ^ k * s t) ^ 2 + 2 * e t ^ 2 := by
          nlinarith [sq_nonneg ((1 + robdQ μ) * (robdQ μ) ^ k * s t - e t)]
        have hpow : ((1 + robdQ μ) * (robdQ μ) ^ k * s t) ^ 2 =
            (1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) * s t ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2]
        linarith
      exact hsq1.trans (hsq2.trans (add_le_add le_rfl
        (div_le_div_of_nonneg_right hsq_b h1γ_pos.le)))
  have hprev_sum : ∑ t : Fin T, aPrev t ^ 2 ≤ ∑ t : Fin T, a t ^ 2 := by
    have hprev_eq : ∀ t : Fin T, aPrev t ^ 2 =
        if t.val = 0 then (0 : ℝ) else a ⟨t.val - 1, by omega⟩ ^ 2 := fun t ↦ by
      by_cases ht0 : t.val = 0
      · simp [aPrev, prevAction_def, ht0]
      · simp [aPrev, a, prevAction_def, ht0]
    simp_rw [hprev_eq]
    exact sum_prevAction_shift_le (fun t ↦ a t ^ 2) fun _ ↦ sq_nonneg _
  have hsum_s : ∑ t : Fin T, s t ^ 2 ≤
      2 * totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt := by
    let S : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ t.val + k < T
    have hsplit : ∑ t : Fin T, s t ^ 2 = ∑ t ∈ S, s t ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T ↦ t.val + k < T)]
      have hz : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ ¬ t.val + k < T), s t ^ 2 = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          have hnt : ¬ t.val + k < T := (Finset.mem_filter.1 ht).2
          simp [s, hnt]
      rw [hz, add_zero]
    let g : Fin T → ℝ := fun τ ↦ 2 * roundSwitchingCost (prevAction xOpt 0 τ) (xOpt τ)
    let φ : Fin T → Fin T := fun t ↦ if htk : t.val + k < T then ⟨t.val + k, htk⟩ else t
    have hst_eq : ∀ (t : Fin T) (ht : t ∈ S), s t ^ 2 = g (φ t) := by
      intro t ht
      have htk : t.val + k < T := (Finset.mem_filter.1 ht).2
      have hpos : t.val + k ≠ 0 := by omega
      have hprev : prevAction xOpt 0 ⟨t.val + k, htk⟩ = xOpt ⟨t.val + k - 1, by omega⟩ := by
        rw [prevAction_def]; simp only [hpos, ↓reduceIte]
      have hs_sq : s t ^ 2 =
          ∑ i : Fin N, ‖xOpt ⟨t.val + k, htk⟩ i - xOpt ⟨t.val + k - 1, by omega⟩ i‖ ^ 2 := by
        dsimp only [s]; simp only [htk, ↓reduceDIte]; rw [PiLp.norm_sq_eq_of_L2]; rfl
      have hφ : φ t = ⟨t.val + k, htk⟩ := by simp only [φ, htk, ↓reduceDIte]
      rw [hφ, hs_sq]; dsimp only [g]; rw [roundSwitchingCost_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hprev]; ring
    have hinj : ∀ t₁ ∈ S, ∀ t₂ ∈ S, φ t₁ = φ t₂ → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1' := (Finset.mem_filter.1 ht₁).2
      have h2' := (Finset.mem_filter.1 ht₂).2
      have hval := congrArg Fin.val heq
      simp only [φ, h1', h2', ↓reduceDIte] at hval
      exact Fin.ext (by omega)
    have hsum_S : ∑ t ∈ S, s t ^ 2 ≤ ∑ τ : Fin T, g τ := by
      calc ∑ t ∈ S, s t ^ 2 = ∑ t ∈ S, g (φ t) := Finset.sum_congr rfl hst_eq
        _ = ∑ τ ∈ S.image φ, g τ := (Finset.sum_image hinj).symm
        _ ≤ ∑ τ : Fin T, g τ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun τ _ _ ↦ by dsimp only [g]; rw [roundSwitchingCost_def]; positivity
    have htot_ge : ∑ τ : Fin T, g τ ≤
        2 * totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt := by
      rw [totalCost_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun τ _ ↦ ?_
      dsimp only [g]
      linarith [roundHittingPlusDissim_nonneg (hf_nn τ) hβ (xOpt τ)
        (A := A) (src := src) (tgt := tgt)]
    linarith
  let κ : ℝ := lpcSpatialDecayFactor μ β l G.maxDegree r * (B : ℝ)
  have hκ_nn : 0 ≤ κ := mul_nonneg (lpcSpatialDecayFactor_nonneg hμ hβ hl G.maxDegree r)
    (Nat.cast_nonneg B)
  have hmpc_obj_le : ∀ t : Fin T,
      mpcWindowObj f A src tgt β t k (prevAction x 0 t) (yMpc t) ≤
        2 * (∑ τ : Fin (min k (T - t.val)),
            (roundHittingPlusDissim (f ⟨t.val + τ.val, by omega⟩) A src tgt β
              (xOpt ⟨t.val + τ.val, by omega⟩) +
            roundSwitchingCost (prevAction xOpt 0 ⟨t.val + τ.val, by omega⟩)
              (xOpt ⟨t.val + τ.val, by omega⟩))) + aPrev t ^ 2 := fun t ↦ by
    let z : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d) :=
      fun τ ↦ xOpt ⟨t.val + τ.val, by omega⟩
    have hmin := (hyMpc_min t) (mem_univ z)
    have hbd : mpcWindowObj f A src tgt β t k (prevAction x 0 t) z ≤
        2 * (∑ τ : Fin (min k (T - t.val)),
            (roundHittingPlusDissim (f ⟨t.val + τ.val, by omega⟩) A src tgt β (z τ) +
            roundSwitchingCost (prevAction xOpt 0 ⟨t.val + τ.val, by omega⟩) (z τ))) +
          aPrev t ^ 2 := by
      rw [mpcWindowObj_def]
      have hsw_τ : ∀ τ : Fin (min k (T - t.val)),
          roundSwitchingCost (prevAction z (prevAction x 0 t) τ) (z τ) ≤
            2 * roundSwitchingCost (prevAction xOpt 0 ⟨t.val + τ.val, by omega⟩) (z τ) +
              if τ.val = 0 then aPrev t ^ 2 else 0 := fun τ ↦ by
        by_cases hτ0 : τ.val = 0
        · have hpz : prevAction z (prevAction x 0 t) τ = prevAction x 0 t := by
            rw [prevAction_def]; simp only [hτ0, ↓reduceIte]
          have hpo : prevAction xOpt 0 ⟨t.val + τ.val, by omega⟩ = prevAction xOpt 0 t := by
            congr 1; exact Fin.ext (by dsimp; omega)
          have ha_sq : aPrev t ^ 2 =
              ∑ i : Fin N, ‖prevAction x 0 t i - prevAction xOpt 0 t i‖ ^ 2 := by
            dsimp only [aPrev]; rw [PiLp.norm_sq_eq_of_L2]; rfl
          rw [hpo]
          simp only [hτ0, ↓reduceIte, roundSwitchingCost_def, hpz]
          rw [ha_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hid : z τ i - prevAction x 0 t i =
              (z τ i - prevAction xOpt 0 t i) - (prevAction x 0 t i - prevAction xOpt 0 t i) := by
            abel
          rw [hid]
          have hs1 := norm_sub_sq_real (z τ i - prevAction xOpt 0 t i)
            (prevAction x 0 t i - prevAction xOpt 0 t i)
          have hs2 := norm_add_sq_real (z τ i - prevAction xOpt 0 t i)
            (prevAction x 0 t i - prevAction xOpt 0 t i)
          linarith [sq_nonneg ‖(z τ i - prevAction xOpt 0 t i) +
            (prevAction x 0 t i - prevAction xOpt 0 t i)‖]
        · simp only [hτ0, ↓reduceIte]
          have hp1 : prevAction z (prevAction x 0 t) τ = xOpt ⟨t.val + (τ.val - 1), by omega⟩ := by
            simp [prevAction_def, hτ0, z]
          have hp2 : prevAction xOpt 0 ⟨t.val + τ.val, by omega⟩ =
              xOpt ⟨t.val + (τ.val - 1), by omega⟩ := by
            have hpos : t.val + τ.val ≠ 0 := by omega
            simp only [prevAction_def, hpos, ↓reduceIte]
            congr 1; ext; dsimp; omega
          rw [hp1, hp2]
          linarith [roundSwitchingCost_nonneg (xOpt ⟨t.val + (τ.val - 1), by omega⟩) (z τ)]
      have hterm : ∀ τ : Fin (min k (T - t.val)),
          roundHittingPlusDissim (f ⟨t.val + τ.val, by omega⟩) A src tgt β (z τ) +
              roundSwitchingCost (prevAction z (prevAction x 0 t) τ) (z τ) ≤
            2 * (roundHittingPlusDissim (f ⟨t.val + τ.val, by omega⟩) A src tgt β (z τ) +
              roundSwitchingCost (prevAction xOpt 0 ⟨t.val + τ.val, by omega⟩) (z τ)) +
              if τ.val = 0 then aPrev t ^ 2 else 0 := fun τ ↦ by
        have hhd := roundHittingPlusDissim_nonneg (hf_nn ⟨t.val + τ.val, by omega⟩) hβ (z τ)
          (A := A) (src := src) (tgt := tgt)
        linarith [hsw_τ τ]
      have h0_sum : (∑ τ : Fin (min k (T - t.val)), if τ.val = 0 then aPrev t ^ 2 else 0) =
          aPrev t ^ 2 := by
        let h0 : Fin (min k (T - t.val)) := ⟨0, lt_min hk (Nat.sub_pos_of_lt t.isLt)⟩
        have hite : ∀ τ : Fin (min k (T - t.val)),
            (if τ.val = 0 then aPrev t ^ 2 else 0) = if τ = h0 then aPrev t ^ 2 else 0 :=
          fun τ ↦ by congr 1; simp [Fin.ext_iff, h0]
        simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc ∑ τ : Fin (min k (T - t.val)),
            (roundHittingPlusDissim (f ⟨t.val + τ.val, by omega⟩) A src tgt β (z τ) +
              roundSwitchingCost (prevAction z (prevAction x 0 t) τ) (z τ))
          ≤ ∑ τ : Fin (min k (T - t.val)),
              (2 * (roundHittingPlusDissim (f ⟨t.val + τ.val, by omega⟩) A src tgt β (z τ) +
                roundSwitchingCost (prevAction xOpt 0 ⟨t.val + τ.val, by omega⟩) (z τ)) +
                if τ.val = 0 then aPrev t ^ 2 else 0) :=
              Finset.sum_le_sum fun τ _ ↦ hterm τ
        _ = 2 * ∑ τ : Fin (min k (T - t.val)),
              (roundHittingPlusDissim (f ⟨t.val + τ.val, by omega⟩) A src tgt β (z τ) +
                roundSwitchingCost (prevAction xOpt 0 ⟨t.val + τ.val, by omega⟩) (z τ)) +
              ∑ τ : Fin (min k (T - t.val)), if τ.val = 0 then aPrev t ^ 2 else 0 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = _ := by rw [h0_sum]
    exact hmin.trans hbd
  have hsum_mpc_obj : ∑ t : Fin T, mpcWindowObj f A src tgt β t k (prevAction x 0 t) (yMpc t) ≤
      2 * (k : ℝ) * totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt +
        ∑ t : Fin T, a t ^ 2 := by
    let rc : Fin T → ℝ := fun s ↦
      roundHittingPlusDissim (f s) A src tgt β (xOpt s) +
        roundSwitchingCost (prevAction xOpt 0 s) (xOpt s)
    have hrc_nn : ∀ s : Fin T, 0 ≤ rc s := fun s ↦
      add_nonneg (roundHittingPlusDissim_nonneg (hf_nn s) hβ (xOpt s))
        (roundSwitchingCost_nonneg _ _)
    have hwin_le : ∀ t : Fin T,
        (∑ τ : Fin (min k (T - t.val)), rc ⟨t.val + τ.val, by omega⟩) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ t.val ≤ s.val ∧ s.val < t.val + k), rc s :=
      fun t ↦ by
        refine Finset.sum_bij (fun τ _ ↦ ⟨t.val + τ.val, by omega⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro τ _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
        · intro τ₁ _ τ₂ _ heq; exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        · intro s hs
          have hst := (Finset.mem_filter.1 hs).2
          exact ⟨⟨s.val - t.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    have hdouble : ∑ t : Fin T, ∑ τ : Fin (min k (T - t.val)), rc ⟨t.val + τ.val, by omega⟩ ≤
        (k : ℝ) * ∑ s : Fin T, rc s := by
      simp_rw [hwin_le, Finset.sum_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard_s : (Finset.univ.filter fun t : Fin T ↦ t.val ≤ s.val ∧ s.val < t.val + k).card ≤
          k := by
        have hsub : Finset.univ.filter (fun t : Fin T ↦ t.val ≤ s.val ∧ s.val < t.val + k) ⊆
            (Finset.Icc (s.val + 1 - k) s.val).image
              (fun n : ℕ ↦ if hn : n < T then ⟨n, hn⟩ else s) := by
          intro t ht
          have hts := (Finset.mem_filter.1 ht).2
          refine Finset.mem_image.2 ⟨t.val, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
          simp [t.isLt]
        have hcard_icc : ((Finset.Icc (s.val + 1 - k) s.val).image
            (fun n : ℕ ↦ if hn : n < T then ⟨n, hn⟩ else s)).card ≤ k :=
          Finset.card_image_le.trans (by simp [Nat.card_Icc]; omega)
        exact (Finset.card_le_card hsub).trans hcard_icc
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard_s) (hrc_nn s)
    have hsum1 : ∑ t : Fin T, mpcWindowObj f A src tgt β t k (prevAction x 0 t) (yMpc t) ≤
        2 * ∑ t : Fin T, ∑ τ : Fin (min k (T - t.val)), rc ⟨t.val + τ.val, by omega⟩ +
          ∑ t : Fin T, aPrev t ^ 2 := by
      calc ∑ t : Fin T, mpcWindowObj f A src tgt β t k (prevAction x 0 t) (yMpc t)
          ≤ ∑ t : Fin T,
              (2 * ∑ τ : Fin (min k (T - t.val)), rc ⟨t.val + τ.val, by omega⟩ + aPrev t ^ 2) :=
            Finset.sum_le_sum fun t _ ↦ hmpc_obj_le t
        _ = 2 * ∑ t : Fin T, ∑ τ : Fin (min k (T - t.val)), rc ⟨t.val + τ.val, by omega⟩ +
              ∑ t : Fin T, aPrev t ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have htot_rc : ∑ s : Fin T, rc s =
        totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt := by
      rw [totalCost_def]
    have h2k : 2 * ∑ t : Fin T, ∑ τ : Fin (min k (T - t.val)), rc ⟨t.val + τ.val, by omega⟩ ≤
        2 * (k : ℝ) * totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt := by
      calc 2 * ∑ t : Fin T, ∑ τ : Fin (min k (T - t.val)), rc ⟨t.val + τ.val, by omega⟩
          ≤ 2 * ((k : ℝ) * ∑ s : Fin T, rc s) := mul_le_mul_of_nonneg_left hdouble zero_le_two
        _ = _ := by rw [htot_rc]; ring
    linarith [hsum1, hprev_sum, h2k]
  have hsum_e : ∑ t : Fin T, e t ^ 2 ≤
      κ * (2 * (k : ℝ) * totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt +
        ∑ t : Fin T, a t ^ 2) := by
    have het : ∀ t : Fin T, e t ^ 2 =
        ∑ i : Fin N, ‖x t i - yMpc t ⟨0, lt_min hk (Nat.sub_pos_of_lt t.isLt)⟩ i‖ ^ 2 :=
      fun t ↦ by dsimp only [e]; rw [PiLp.norm_sq_eq_of_L2]; rfl
    simp_rw [het]
    have hsum_t := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦
      lpc_spatial_decay_sum G A src tgt hG hl hA hμ hf_sc hf_sm hf_nn hβ hk hr hB hx t
        (hyMpc_min t)
    rw [← Finset.mul_sum] at hsum_t
    exact hsum_t.trans (mul_le_mul_of_nonneg_left hsum_mpc_obj hκ_nn)
  have hsum_a : ∑ t : Fin T, a t ^ 2 ≤
      8 * ((1 + μ) / μ) ^ 2 *
        ((1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) + κ * (k : ℝ)) *
        totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt := by
    have hq_nn : 0 ≤ robdQ μ := (robdQ_pos hμ).le
    have hsum1 : ∑ t : Fin T, a t ^ 2 ≤ γ * ∑ t : Fin T, aPrev t ^ 2 +
        (2 * (1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) * ∑ t : Fin T, s t ^ 2 +
          2 * ∑ t : Fin T, e t ^ 2) / (1 - γ) := by
      have h0 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hstep_sq t
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum] at h0
      exact h0
    have hγ_mul := mul_le_mul_of_nonneg_left hprev_sum hγ0
    have h2γ : (2 * (1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) * ∑ t : Fin T, s t ^ 2 +
          2 * ∑ t : Fin T, e t ^ 2) / (1 - γ) ≤
        (2 * (1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) *
            (2 * totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt) +
          2 * (κ * (2 * (k : ℝ) * totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt +
            ∑ t : Fin T, a t ^ 2))) / (1 - γ) := by
      refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) h1γ_pos.le
      · exact mul_le_mul_of_nonneg_left hsum_s (by positivity)
      · exact mul_le_mul_of_nonneg_left hsum_e zero_le_two
    have hκ_bd : (2 * κ) / (1 - γ) ≤ (1 - γ) / 2 := by
      have hsp' : κ ≤ (1 - γ) ^ 2 / 4 := by
        rw [h1γ]
        refine hsp.trans_eq ?_
        field_simp; ring
      rw [div_le_div_iff₀ h1γ_pos zero_lt_two]
      linarith [sq (1 - γ)]
    have hcomb1 : (1 - γ) * ∑ t : Fin T, a t ^ 2 ≤
        ((4 * (1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) + 4 * κ * (k : ℝ)) / (1 - γ)) *
          totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt +
        ((2 * κ) / (1 - γ)) * ∑ t : Fin T, a t ^ 2 := by
      have hle : (1 - γ) * ∑ t : Fin T, a t ^ 2 ≤
          (2 * (1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) *
              (2 * totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt) +
            2 * (κ * (2 * (k : ℝ) * totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt +
              ∑ t : Fin T, a t ^ 2))) / (1 - γ) := by
        linarith
      refine hle.trans_eq ?_; ring
    have ha_nn : 0 ≤ ∑ t : Fin T, a t ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcomb2 : ((1 - γ) / 2) * ∑ t : Fin T, a t ^ 2 ≤
        ((4 * (1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) + 4 * κ * (k : ℝ)) / (1 - γ)) *
          totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt := by
      have hmul_a := mul_le_mul_of_nonneg_right hκ_bd ha_nn
      linarith
    have hdiv := (le_div_iff₀' (by positivity : 0 < (1 - γ) / 2)).2 hcomb2
    refine hdiv.trans_eq ?_
    rw [h1γ]; field_simp [hμ.ne']; ring
  have ha_norm : ∑ t : Fin T, ∑ i : Fin N, ‖x t i - xOpt t i‖ ^ 2 = ∑ t : Fin T, a t ^ 2 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change ∑ i : Fin N, ‖x t i - xOpt t i‖ ^ 2 =
      ‖WithLp.toLp 2 (x t) - WithLp.toLp 2 (xOpt t)‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2]; rfl
  have hL_nn : 0 ≤ (Lf + 2 * β * l * (G.maxDegree : ℝ) + 4) / 2 := by positivity
  have hfin : totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 x -
      totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt ≤
      (4 * mpcCrCoeff μ Lf β l G.maxDegree * (robdQ μ) ^ (2 * k) +
          4 * (Lf + 2 * β * l * (G.maxDegree : ℝ) + 4) * ((1 + μ) / μ) ^ 2 *
            (k : ℝ) * κ) *
        totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt := by
    calc totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 x -
          totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt
          ≤ ((Lf + 2 * β * l * (G.maxDegree : ℝ) + 4) / 2) * ∑ t : Fin T, a t ^ 2 := by
              rwa [← ha_norm]
      _ ≤ ((Lf + 2 * β * l * (G.maxDegree : ℝ) + 4) / 2) *
            (8 * ((1 + μ) / μ) ^ 2 *
              ((1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) + κ * (k : ℝ)) *
              totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt) :=
          mul_le_mul_of_nonneg_left hsum_a hL_nn
      _ = _ := by rw [mpcCrCoeff_def]; ring
  rw [← hopt_eq] at hfin
  dsimp only [κ] at hfin
  have hfin' : totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 x -
      optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 ≤
      (4 * mpcCrCoeff μ Lf β l G.maxDegree * (robdQ μ) ^ (2 * k) +
          4 * (Lf + 2 * β * l * (G.maxDegree : ℝ) + 4) * ((1 + μ) / μ) ^ 2 *
            (k : ℝ) * lpcSpatialDecayFactor μ β l G.maxDegree r * (B : ℝ)) *
        optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 := by
    refine hfin.trans_eq ?_; ring
  linarith

/-- Uniform-in-`N` and uniform-in-`T` `LPC(k, r)` competitive-ratio upper bound on cycle graphs
`SimpleGraph.cycleGraph N` (`3 ≤ N`): there exists an `N`-independent radius threshold `R₁ ≥ 2`
(depending only on `μ, β, l`) such that for all `N ≥ 3`, all `T`, all `1 ≤ k`, and all `r ≥ R₁`
(including the strict sub-diameter regime `r < N / 2 = diam(cycleGraph N)`), `IsLpcSeq`
satisfies an explicit competitive ratio bound whose spatial error decays exponentially to `0` as
`r → ∞` uniformly in `N` and `T`. -/
theorem lpc_cycleGraph_uniform_cr_le {μ Lf β l : ℝ} (hμ : 0 < μ) (hLf : 0 ≤ Lf) (hβ : 0 ≤ β)
    (hl : 0 ≤ l) :
    ∃ R₁ : ℕ, 2 ≤ R₁ ∧
      (∀ (T N d rDim : ℕ), 3 ≤ N → ∀ {E : Type*} [Fintype E]
          (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N),
          (SimpleGraph.cycleGraph N).IsGraphOrientation src tgt → ∀ {m : ℝ},
          (∀ e, IsDissimilarityMatrix m l (A e)) →
          ∀ (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
          (∀ t i, StrongConvexOn Set.univ μ (f t i)) →
          (∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i))) →
          (∀ t i y, 0 ≤ f t i y) → ∀ {k r : ℕ}, 1 ≤ k → R₁ ≤ r →
          ∀ {x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)},
          IsLpcSeq (SimpleGraph.cycleGraph N) f A src tgt β r k 0 x →
          totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 x ≤
            (1 + 4 * mpcCrCoeff μ Lf β l 2 * (robdQ μ) ^ (2 * k) +
                4 * (Lf + 4 * β * l + 4) * ((1 + μ) / μ) ^ 2 *
                  (k : ℝ) * lpcSpatialDecayFactor μ β l 2 r * (2 * (r : ℝ) + 1)) *
              optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0) ∧
      Tendsto (fun r : ℕ ↦ lpcSpatialDecayFactor μ β l 2 r * (2 * (r : ℝ) + 1)) atTop (𝓝 0) := by
  have hlim := tendsto_lpcSpatialDecayFactor_mul_linear hμ hβ hl 2
  have hpos : 0 < (μ / (2 * (1 + μ))) ^ 2 := by positivity
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hpos))
  refine ⟨max 2 R₀, le_max_left _ _, fun T N d rDim hN E _ A src tgt hG m hA f hf_sc hf_sm
      hf_nn k r hk hr x hx ↦ ?_, hlim⟩
  have hneN : NeZero N := ⟨by omega⟩
  classical
  have hreg := isRegularOfDegree_cycleGraph (N := N) hN
  have hmax : (SimpleGraph.cycleGraph N).maxDegree = 2 := hreg.maxDegree_eq
  have hB : ∀ j : Fin N, (rHopBall (SimpleGraph.cycleGraph N) r j).card ≤ 2 * r + 1 := fun j ↦ by
    rw [card_rHopBall_cycleGraph hN r j]; exact min_le_right _ _
  have hsp : lpcSpatialDecayFactor μ β l (SimpleGraph.cycleGraph N).maxDegree r *
      ((2 * r + 1 : ℕ) : ℝ) ≤ (μ / (2 * (1 + μ))) ^ 2 := by
    rw [hmax]
    have hR := (hR₀ r ((le_max_right 2 R₀).trans hr)).le
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hR
  have hbound := lpc_uniform_cr_le_of_ball_card (SimpleGraph.cycleGraph N) A src tgt hG hl hA hμ
    hLf hf_sc hf_sm hf_nn hβ hk ((le_max_left 2 R₀).trans hr) hB hsp hx
  rw [hmax] at hbound
  refine hbound.trans_eq ?_
  congr 1; push_cast; ring

/-- Non-vacuity witness showing that the strict sub-diameter regime `2 ≤ r < diam(cycleGraph N)`
is simultaneously inhabited with `G.Connected`, `G.maxDegree = 2`, `IsGraphOrientation`, and
`IsDissimilarityMatrix 1 4` (for `N = 20, r = 2 < 10 = diam(cycleGraph 20)`). -/
theorem lpc_cycleGraph_strict_subdiam_witness :
    ∃ (src tgt : (SimpleGraph.cycleGraph 20).edgeFinset → Fin 20)
      (A : (SimpleGraph.cycleGraph 20).edgeFinset → Matrix (Fin 3) (Fin 2) ℝ),
      (SimpleGraph.cycleGraph 20).Connected ∧
      (SimpleGraph.cycleGraph 20).maxDegree = 2 ∧
      (SimpleGraph.cycleGraph 20).IsGraphOrientation src tgt ∧
      (∀ e, IsDissimilarityMatrix 1 4 (A e)) ∧
      (∀ i j : Fin 20, (SimpleGraph.cycleGraph 20).dist i j ≤ 10) ∧
      (∃ i j : Fin 20, 2 < (SimpleGraph.cycleGraph 20).dist i j) := by
  obtain ⟨src, tgt, hG⟩ := (SimpleGraph.cycleGraph 20).exists_isGraphOrientation
  have hreg := isRegularOfDegree_cycleGraph (N := 20) (by omega)
  obtain ⟨hdiam_le, i₀, j₀, hdiam_eq⟩ := cycleGraph_diam_eq_div (N := 20) (by omega)
  refine ⟨src, tgt, fun _ ↦ Matrix.of ![![(2 : ℝ), 0], ![0, 1], ![0, 0]],
    SimpleGraph.connected_cycleGraph_add_one, hreg.maxDegree_eq, hG,
    fun _ ↦ isDissimilarityMatrix_rect_witness, hdiam_le, ⟨i₀, j₀, by omega⟩⟩

private lemma norm_sq_convex_comb_lpc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : H) {a b : ℝ} (hab : a + b = 1) :
    ‖a • p + b • q‖ ^ 2 = a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 - a * b * ‖p - q‖ ^ 2 := by
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, inner_smul_right]
  rw [norm_sub_sq_real]
  obtain rfl := eq_sub_of_add_eq hab
  ring

private lemma sum_norm_sq_le_card_sq_mul_diff {W : ℕ} {H : Type*} [NormedAddCommGroup H]
    (d : Fin W → H) :
    ∑ τ : Fin W, ‖d τ‖ ^ 2 ≤
      (W : ℝ) ^ 2 *
        ∑ τ : Fin W, ‖d τ - if h : τ.val = 0 then 0 else d ⟨τ.val - 1, by omega⟩‖ ^ 2 := by
  let d' : Fin W → H := fun τ ↦ d τ - if h : τ.val = 0 then 0 else d ⟨τ.val - 1, by omega⟩
  have hrec : ∀ m (hm : m < W),
      d ⟨m, hm⟩ = ∑ s ∈ Finset.univ.filter (fun s : Fin W ↦ s.val ≤ m), d' s := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hf : Finset.univ.filter (fun s : Fin W ↦ s.val ≤ 0) = {⟨0, hm⟩} := by
        ext s; simp [Fin.ext_iff]
      rw [hf, Finset.sum_singleton]
      simp [d']
    | succ m ih =>
      intro hm
      have hmem : (⟨m + 1, hm⟩ : Fin W) ∉
          Finset.univ.filter (fun s : Fin W ↦ s.val ≤ m) := by
        simp
      have hf : Finset.univ.filter (fun s : Fin W ↦ s.val ≤ m + 1) =
          insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun s : Fin W ↦ s.val ≤ m)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      rw [hf, Finset.sum_insert hmem, ← ih (by omega)]
      simp only [d', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      abel
  have hτ : ∀ τ : Fin W, ‖d τ‖ ^ 2 ≤ (W : ℝ) * ∑ s : Fin W, ‖d' s‖ ^ 2 := fun τ ↦ by
    have hnorm : ‖d τ‖ ≤ ∑ s : Fin W, ‖d' s‖ := by
      have heq : d τ = d ⟨τ.val, τ.isLt⟩ := rfl
      rw [heq, hrec τ.val τ.isLt]
      refine (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ norm_nonneg _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin W)))
      (f := fun s ↦ ‖d' s‖)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    exact hsq.trans hcs
  calc ∑ τ : Fin W, ‖d τ‖ ^ 2
      ≤ ∑ _τ : Fin W, (W : ℝ) * ∑ s : Fin W, ‖d' s‖ ^ 2 := Finset.sum_le_sum fun τ _ ↦ hτ τ
    _ = (W : ℝ) ^ 2 * ∑ s : Fin W, ‖d' s‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma lpcWindow_min_exists {T N d rDim : ℕ} {E : Type*} [Fintype E]
    (G : SimpleGraph (Fin N)) (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) {β μ : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 < μ) (hf_sc : ∀ t i, StrongConvexOn Set.univ μ (f t i))
    (r : ℕ) (i : Fin N) (t : Fin T) (k : ℕ)
    (prevX : Fin N → EuclideanSpace ℝ (Fin d)) (hk : 0 < min k (T - t.val)) :
    ∃ yStar : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d),
      (∀ τ j, j ∉ rHopBall G r i → yStar τ j = 0) ∧
      IsMinOn (lpcWindowObj G f A src tgt β r i t k prevX)
        { y | ∀ τ j, j ∉ rHopBall G r i → y τ j = 0 } yStar := by
  classical
  let W : ℕ := min k (T - t.val)
  let proj : TrajSpace W N d → Fin W → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun Y τ j ↦ if j ∈ rHopBall G r i then Y τ j else 0
  let hitFn : TrajSpace W N d → ℝ := fun U ↦
    ∑ τ : Fin W, ∑ j ∈ rHopBall G (r - 1) i, f ⟨t.val + τ.val, by omega⟩ j (proj U τ j)
  let disFn : TrajSpace W N d → ℝ := fun U ↦
    ∑ τ : Fin W, (β / 2) * ∑ e ∈ Finset.univ.filter
      (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i),
      ‖(A e).toEuclideanLin (proj U τ (src e)) -
        (A e).toEuclideanLin (proj U τ (tgt e))‖ ^ 2
  let swInFn : TrajSpace W N d → ℝ := fun U ↦
    ∑ τ : Fin W, ∑ j ∈ rHopBall G r i,
      (1 / 2 : ℝ) * ‖proj U τ j - prevAction (proj U) prevX τ j‖ ^ 2
  let swOutFn : TrajSpace W N d → ℝ := fun U ↦
    ∑ τ : Fin W, ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ rHopBall G r i),
      (1 / 2 : ℝ) * ‖U τ j‖ ^ 2
  let obj : TrajSpace W N d → ℝ := fun Y ↦
    lpcWindowObj G f A src tgt β r i t k prevX (proj Y) + swOutFn Y
  have hobj_split : ∀ U : TrajSpace W N d,
      obj U = hitFn U + disFn U + swInFn U + swOutFn U := fun U ↦ by
    dsimp only [obj, hitFn, disFn, swInFn, swOutFn]
    rw [lpcWindowObj_def, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hW_ge_one : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hk
  have hW_sq_pos : (0 : ℝ) < (W : ℝ) ^ 2 := by
    have : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hk
    positivity
  have hsc : StrongConvexOn Set.univ (1 / (W : ℝ) ^ 2) obj := by
    refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    let Z : TrajSpace W N d := a • X + b • Y
    have hZ_apply : ∀ τ j, Z τ j = a • X τ j + b • Y τ j := fun _ _ ↦ rfl
    have hhit : hitFn Z ≤ a * hitFn X + b * hitFn Y := by
      dsimp only [hitFn]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun τ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjr : j ∈ rHopBall G r i := rHopBall_mono G (Nat.sub_le r 1) i hj
      simp only [proj, hjr, ↓reduceIte, hZ_apply]
      have hsc_f := (hf_sc ⟨t.val + τ.val, by omega⟩ j).2 (mem_univ (X τ j)) (mem_univ (Y τ j))
        ha hb hab
      simp only [smul_eq_mul] at hsc_f
      have hnonneg : 0 ≤ a * b * (μ / 2 * ‖X τ j - Y τ j‖ ^ 2) := by positivity
      linarith only [hsc_f, hnonneg]
    have hdis : disFn Z ≤ a * disFn X + b * disFn Y := by
      dsimp only [disFn]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun τ _ ↦ ?_
      have hedge : ∑ e ∈ Finset.univ.filter
            (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i),
            ‖(A e).toEuclideanLin (proj Z τ (src e)) -
              (A e).toEuclideanLin (proj Z τ (tgt e))‖ ^ 2 ≤
          a * ∑ e ∈ Finset.univ.filter
            (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i),
            ‖(A e).toEuclideanLin (proj X τ (src e)) -
              (A e).toEuclideanLin (proj X τ (tgt e))‖ ^ 2 +
          b * ∑ e ∈ Finset.univ.filter
            (fun e ↦ src e ∈ rHopBall G r i ∧ tgt e ∈ rHopBall G r i),
            ‖(A e).toEuclideanLin (proj Y τ (src e)) -
              (A e).toEuclideanLin (proj Y τ (tgt e))‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e he ↦ ?_
        have hsrc : src e ∈ rHopBall G r i := (Finset.mem_filter.1 he).2.1
        have htgt : tgt e ∈ rHopBall G r i := (Finset.mem_filter.1 he).2.2
        simp only [proj, hsrc, htgt, ↓reduceIte, hZ_apply]
        set p := (A e).toEuclideanLin (X τ (src e)) - (A e).toEuclideanLin (X τ (tgt e))
        set q := (A e).toEuclideanLin (Y τ (src e)) - (A e).toEuclideanLin (Y τ (tgt e))
        have hcomb : (A e).toEuclideanLin (a • X τ (src e) + b • Y τ (src e)) -
            (A e).toEuclideanLin (a • X τ (tgt e) + b • Y τ (tgt e)) = a • p + b • q := by
          simp only [map_add, map_smul, p, q]; module
        have hns : 0 ≤ a * b * ‖p - q‖ ^ 2 := by positivity
        have hsq := norm_sq_convex_comb_lpc p q hab
        rw [hcomb]
        linarith only [hsq, hns]
      have hmul := mul_le_mul_of_nonneg_left hedge (div_nonneg hβ zero_le_two)
      linarith only [hmul]
    have hsw_in : swInFn Z ≤ a * swInFn X + b * swInFn Y -
        ((1 / (W : ℝ) ^ 2) / 2) * a * b *
          ∑ τ : Fin W, ∑ j ∈ rHopBall G r i, ‖X τ j - Y τ j‖ ^ 2 := by
      have hproj_sw : ∀ (U : TrajSpace W N d) (τ : Fin W) (j : Fin N),
          j ∈ rHopBall G r i →
          proj U τ j - prevAction (proj U) prevX τ j =
            U τ j - prevAction (fun s m ↦ U s m) prevX τ j := fun U τ j hj ↦ by
        by_cases hτ0 : τ.val = 0
        · simp only [proj, hj, ↓reduceIte, prevAction_def, hτ0]
        · simp only [proj, hj, ↓reduceIte, prevAction_def, hτ0]
      have hrewrite : ∀ (U : TrajSpace W N d),
          swInFn U = ∑ j ∈ rHopBall G r i, ∑ τ : Fin W,
            (1 / 2 : ℝ) * ‖U τ j - prevAction (fun s m ↦ U s m) prevX τ j‖ ^ 2 := fun U ↦ by
        dsimp only [swInFn]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [hproj_sw U τ j hj]
      rw [hrewrite Z, hrewrite X, hrewrite Y]
      have hcomm_xy : (∑ τ : Fin W, ∑ j ∈ rHopBall G r i, ‖X τ j - Y τ j‖ ^ 2) =
          ∑ j ∈ rHopBall G r i, ∑ τ : Fin W, ‖X τ j - Y τ j‖ ^ 2 := Finset.sum_comm
      rw [hcomm_xy, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      let p : Fin W → EuclideanSpace ℝ (Fin d) :=
        fun τ ↦ X τ j - prevAction (fun s m ↦ X s m) prevX τ j
      let q : Fin W → EuclideanSpace ℝ (Fin d) :=
        fun τ ↦ Y τ j - prevAction (fun s m ↦ Y s m) prevX τ j
      have hterm : ∀ τ : Fin W,
          (1 / 2 : ℝ) * ‖Z τ j - prevAction (fun s m ↦ Z s m) prevX τ j‖ ^ 2 =
          a * ((1 / 2 : ℝ) * ‖p τ‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖q τ‖ ^ 2) -
            (1 / 2 : ℝ) * a * b * ‖p τ - q τ‖ ^ 2 := fun τ ↦ by
        have hpz : prevAction (fun s m ↦ Z s m) prevX τ j =
            a • prevAction (fun s m ↦ X s m) prevX τ j +
              b • prevAction (fun s m ↦ Y s m) prevX τ j := by
          by_cases hτ0 : τ.val = 0
          · simp [prevAction_def, hτ0, ← add_smul, hab]
          · simp [prevAction_def, hτ0, hZ_apply]
        have hcomb : Z τ j - prevAction (fun s m ↦ Z s m) prevX τ j = a • p τ + b • q τ := by
          rw [hZ_apply, hpz]; simp only [p, q]; module
        rw [hcomb, norm_sq_convex_comb_lpc (p τ) (q τ) hab]; ring
      have hpq_diff : ∀ τ : Fin W, p τ - q τ = (X τ j - Y τ j) -
          if h : τ.val = 0 then 0 else (X ⟨τ.val - 1, by omega⟩ j - Y ⟨τ.val - 1, by omega⟩ j) :=
        fun τ ↦ by
          by_cases hτ0 : τ.val = 0
          · simp [p, q, prevAction_def, hτ0]
          · simp [p, q, prevAction_def, hτ0]; abel
      have hsum_τ :
          ∑ τ : Fin W, (1 / 2 : ℝ) * ‖Z τ j - prevAction (fun s m ↦ Z s m) prevX τ j‖ ^ 2 =
          a * (∑ τ : Fin W, (1 / 2 : ℝ) * ‖p τ‖ ^ 2) +
          b * (∑ τ : Fin W, (1 / 2 : ℝ) * ‖q τ‖ ^ 2) -
          (1 / 2 : ℝ) * a * b * ∑ τ : Fin W, ‖p τ - q τ‖ ^ 2 := by
        calc ∑ τ : Fin W, (1 / 2 : ℝ) * ‖Z τ j - prevAction (fun s m ↦ Z s m) prevX τ j‖ ^ 2
            = ∑ τ : Fin W, (a * ((1 / 2 : ℝ) * ‖p τ‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖q τ‖ ^ 2) -
                (1 / 2 : ℝ) * a * b * ‖p τ - q τ‖ ^ 2) := Finset.sum_congr rfl fun τ _ ↦ hterm τ
          _ = _ := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
              simp_rw [← Finset.mul_sum]
      have hpoinc := sum_norm_sq_le_card_sq_mul_diff (fun τ : Fin W ↦ X τ j - Y τ j)
      have hdiff_eq : (∑ τ : Fin W, ‖p τ - q τ‖ ^ 2) =
          ∑ τ : Fin W, ‖(X τ j - Y τ j) - if h : τ.val = 0 then 0 else
            (X ⟨τ.val - 1, by omega⟩ j - Y ⟨τ.val - 1, by omega⟩ j)‖ ^ 2 :=
        Finset.sum_congr rfl fun τ _ ↦ by rw [hpq_diff τ]
      have hinv : (1 / (W : ℝ) ^ 2) * ∑ τ : Fin W, ‖X τ j - Y τ j‖ ^ 2 ≤
          ∑ τ : Fin W, ‖p τ - q τ‖ ^ 2 := by
        rw [hdiff_eq, one_div, inv_mul_le_iff₀ hW_sq_pos]
        exact hpoinc
      have hmul_ab := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (1 / 2 : ℝ) * a * b)
      linarith only [hsum_τ, hmul_ab]
    have hsw_out : swOutFn Z ≤ a * swOutFn X + b * swOutFn Y -
        ((1 / (W : ℝ) ^ 2) / 2) * a * b *
          ∑ τ : Fin W, ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ rHopBall G r i),
            ‖X τ j - Y τ j‖ ^ 2 := by
      dsimp only [swOutFn]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun τ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsq := norm_sq_convex_comb_lpc (X τ j) (Y τ j) hab
      have hinv_le : (1 / (W : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one hW_sq_pos]
        exact one_le_pow₀ hW_ge_one
      have hnn : 0 ≤ a * b * ‖X τ j - Y τ j‖ ^ 2 := by positivity
      have h1 : (1 / 2 : ℝ) * ‖a • X τ j + b • Y τ j‖ ^ 2 =
          a * ((1 / 2 : ℝ) * ‖X τ j‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖Y τ j‖ ^ 2) -
            (1 / 2 : ℝ) * (a * b * ‖X τ j - Y τ j‖ ^ 2) := by
        rw [hsq]; ring
      have h2 : ((1 / (W : ℝ) ^ 2) / 2) * a * b * ‖X τ j - Y τ j‖ ^ 2 ≤
          (1 / 2 : ℝ) * (a * b * ‖X τ j - Y τ j‖ ^ 2) := by
        rw [show ((1 / (W : ℝ) ^ 2) / 2) * a * b * ‖X τ j - Y τ j‖ ^ 2 =
          ((1 / (W : ℝ) ^ 2) / 2) * (a * b * ‖X τ j - Y τ j‖ ^ 2) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith only [hinv_le]) hnn
      rw [hZ_apply, h1]
      linarith only [h2]
    have hnorm_split : ‖X - Y‖ ^ 2 =
        (∑ τ : Fin W, ∑ j ∈ rHopBall G r i, ‖X τ j - Y τ j‖ ^ 2) +
        (∑ τ : Fin W, ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ rHopBall G r i),
          ‖X τ j - Y τ j‖ ^ 2) := by
      have h1 : ‖X - Y‖ ^ 2 = ∑ τ : Fin W, ∑ j : Fin N, ‖X τ j - Y τ j‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        change ‖X τ - Y τ‖ ^ 2 = _
        rw [PiLp.norm_sq_eq_of_L2]; rfl
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ rHopBall G r i)]
      congr 1
      refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    rw [hobj_split Z, hobj_split X, hobj_split Y, hnorm_split]
    linarith only [hhit, hdis, hsw_in, hsw_out]
  obtain ⟨YStar, hYStar_min, _⟩ :=
    PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn
      (by positivity : 0 < 1 / (W : ℝ) ^ 2) hsc
  refine ⟨proj YStar, fun τ j hj ↦ by simp only [proj, hj, ↓reduceIte], fun y hy ↦ ?_⟩
  have hpen_nn : 0 ≤ swOutFn YStar :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  let Y : TrajSpace W N d := WithLp.toLp 2 fun τ ↦ WithLp.toLp 2 (y τ)
  have hproj_Y : proj Y = y := by
    funext τ j
    by_cases hj : j ∈ rHopBall G r i
    · simp only [proj, hj, ↓reduceIte, Y]
    · simp only [proj, hj, ↓reduceIte, (hy τ j hj).symm]
  have hobj_Y_eq : obj Y = lpcWindowObj G f A src tgt β r i t k prevX y := by
    dsimp only [obj]
    rw [hproj_Y]
    have hz : swOutFn Y = 0 :=
      Finset.sum_eq_zero fun τ _ ↦ Finset.sum_eq_zero fun j hj ↦ by
        have hY : Y τ j = 0 := hy τ j (Finset.mem_filter.1 hj).2
        simp [hY]
    rw [hz, add_zero]
  have hmin_Y : obj YStar ≤ obj Y := hYStar_min (mem_univ Y)
  rw [hobj_Y_eq] at hmin_Y
  dsimp only [obj] at hmin_Y
  change lpcWindowObj G f A src tgt β r i t k prevX (proj YStar) ≤
    lpcWindowObj G f A src tgt β r i t k prevX y
  linarith only [hmin_Y, hpen_nn]

/-- Unconditional existence of an `IsLpcSeq` trajectory `x` for any graph `G`, horizon `T`,
window `k`, radius `r`, dissimilarity matrices `A`, `β ≥ 0`, and strongly convex hitting
costs `f t i` (`0 < μ`). -/
theorem exists_isLpcSeq_of_strongConvexOn {T N d rDim : ℕ} {E : Type*} [Fintype E]
    (G : SimpleGraph (Fin N))
    (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) {β μ : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 < μ)
    (hf_sc : ∀ t i, StrongConvexOn Set.univ μ (f t i))
    (r k : ℕ) (x0 : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ x : Fin T → Fin N → EuclideanSpace ℝ (Fin d),
      IsLpcSeq G f A src tgt β r k x0 x := by
  let step : ℕ → (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun n prev i ↦
      if hn : n < T then
        if hk : 0 < min k (T - n) then
          Classical.choose (lpcWindow_min_exists G f A src tgt hβ hμ hf_sc r i ⟨n, hn⟩ k prev hk)
            ⟨0, hk⟩ i
        else 0
      else 0
  let seq : ℕ → Fin N → EuclideanSpace ℝ (Fin d) := Nat.rec x0 step
  let x : Fin T → Fin N → EuclideanSpace ℝ (Fin d) := fun t ↦ seq (t.val + 1)
  have hprev : ∀ t : Fin T, prevAction x x0 t = seq t.val := fun t ↦ by
    by_cases ht0 : t.val = 0
    · simp only [prevAction_def, ht0, ↓reduceIte]; rfl
    · simp only [prevAction_def, ht0, ↓reduceIte]
      change seq ((t.val - 1) + 1) = seq t.val
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)]
  refine ⟨x, isLpcSeq_iff.2 fun t i ↦ ?_⟩
  by_cases hk : 0 < min k (T - t.val)
  · refine ⟨Classical.choose
        (lpcWindow_min_exists G f A src tgt hβ hμ hf_sc r i t k (prevAction x x0 t) hk),
      (Classical.choose_spec
        (lpcWindow_min_exists G f A src tgt hβ hμ hf_sc r i t k (prevAction x x0 t) hk)).1,
      (Classical.choose_spec
        (lpcWindow_min_exists G f A src tgt hβ hμ hf_sc r i t k (prevAction x x0 t) hk)).2,
      fun hk' ↦ ?_⟩
    have hx_eq : x t i = step t.val (seq t.val) i := rfl
    rw [hx_eq, hprev t]
    simp only [step, t.isLt, ↓reduceDIte, hk, Fin.eta]
  · have hzero : min k (T - t.val) = 0 := Nat.eq_zero_of_not_pos hk
    refine ⟨0, fun τ _ _ ↦ by exact absurd τ.isLt (by omega), fun y _ ↦ ?_,
      fun hk' ↦ absurd hk' hk⟩
    have hobj0 : ∀ z : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d),
        lpcWindowObj G f A src tgt β r i t k (prevAction x x0 t) z = 0 := fun z ↦ by
      rw [lpcWindowObj_def]
      exact Finset.sum_eq_zero fun τ _ ↦ absurd τ.isLt (by omega)
    change lpcWindowObj G f A src tgt β r i t k (prevAction x x0 t) 0 ≤
      lpcWindowObj G f A src tgt β r i t k (prevAction x x0 t) y
    rw [hobj0 0, hobj0 y]

private lemma quad_strongConvex_unit {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - v‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : (a • x + b • y) - v = a • (x - v) + b • (y - v) := calc
    (a • x + b • y) - v = a • x + b • y - (a + b) • v := by rw [hab, one_smul]
    _ = a • (x - v) + b • (y - v) := by rw [add_smul]; module
  have h2 : x - y = (x - v) - (y - v) := by module
  rw [h1, norm_sq_convex_comb_lpc (x - v) (y - v) hab, ← h2]
  linarith

private lemma quad_hasLipschitzGrad_unit {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad 1
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - v‖ ^ 2)
      (gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - v‖ ^ 2)) := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y - v‖ ^ 2
  have hd : ∀ y, HasFDerivAt φ (innerSL ℝ (y - v)) y := fun y ↦ by
    have hnsq := ((hasFDerivAt_id y).sub_const v).norm_sq.const_mul (1 / 2 : ℝ)
    refine hnsq.congr_fderiv ?_
    ext w
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      id_eq, innerSL_apply_apply, smul_eq_mul]
    ring
  have hgrad : ∀ y, gradient φ y = y - v := fun y ↦
    (PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.2 (hd y)).gradient
  refine TauCeti.hasLipschitzGrad_iff.2 ⟨zero_le_one, fun y ↦ ?_, fun x y ↦ ?_⟩
  · simpa only [φ, hgrad y] using hd y
  · rw [show gradient (fun z ↦ (1 / 2 : ℝ) * ‖z - v‖ ^ 2) x = gradient φ x from rfl,
      show gradient (fun z ↦ (1 / 2 : ℝ) * ‖z - v‖ ^ 2) y = gradient φ y from rfl,
      hgrad x, hgrad y, show (x - v) - (y - v) = x - y by module, one_mul]

/-- End-to-end non-vacuity witness for `lpc_cycleGraph_uniform_cr_le` in the strict sub-diameter
regime `2 ≤ r < diam(cycleGraph N)`: simultaneously produces `N = 2 * R₁ + 4 ≥ 7`, `r = R₁`
with `2 ≤ r < N / 2 = diam(cycleGraph N)`, positive optimal cost `0 < optTotalCost`, an inhabited
`IsLpcSeq` trajectory `x`, and the explicit `lpc_cycleGraph_uniform_cr_le` inequality holding
without collapse to `MPC(k)` or `0 = 0`. -/
theorem lpc_cycleGraph_uniform_cr_nonvacuous :
    ∃ (R₁ N r : ℕ), 2 ≤ R₁ ∧ 3 ≤ N ∧ R₁ ≤ r ∧ r < N / 2 ∧
      (∀ i j : Fin N, (SimpleGraph.cycleGraph N).dist i j ≤ N / 2) ∧
      (∃ i j : Fin N, r < (SimpleGraph.cycleGraph N).dist i j) ∧
      ∃ (src tgt : (SimpleGraph.cycleGraph N).edgeFinset → Fin N)
        (A : (SimpleGraph.cycleGraph N).edgeFinset → Matrix (Fin 3) (Fin 2) ℝ)
        (f : Fin 1 → Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
        (x : Fin 1 → Fin N → EuclideanSpace ℝ (Fin 2)),
        (SimpleGraph.cycleGraph N).IsGraphOrientation src tgt ∧
        (∀ e, IsDissimilarityMatrix 1 4 (A e)) ∧
        (∀ t i, StrongConvexOn Set.univ 1 (f t i)) ∧
        (∀ t i, TauCeti.HasLipschitzGrad 1 (f t i) (gradient (f t i))) ∧
        (∀ t i y, 0 ≤ f t i y) ∧
        IsLpcSeq (SimpleGraph.cycleGraph N) f A src tgt 1 r 1 0 x ∧
        0 < optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) 1 0 ∧
        totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) 1 0 x ≤
          (1 + 4 * mpcCrCoeff 1 1 1 4 2 * (robdQ 1) ^ 2 +
              4 * (1 + 4 * 1 * 4 + 4) * ((1 + 1) / 1) ^ 2 *
                1 * lpcSpatialDecayFactor 1 1 4 2 r * (2 * (r : ℝ) + 1)) *
            optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) 1 0 := by
  obtain ⟨R₁, hR₁, hbound, _⟩ :=
    lpc_cycleGraph_uniform_cr_le (μ := 1) (Lf := 1) (β := 1) (l := 4)
      zero_lt_one zero_le_one zero_le_one (by norm_num)
  let N : ℕ := 2 * R₁ + 4
  have hN : 3 ≤ N := by omega
  obtain ⟨hdiam_le, i₀, j₀, hdiam_eq⟩ := cycleGraph_diam_eq_div (N := N) hN
  obtain ⟨src, tgt, hG⟩ := (SimpleGraph.cycleGraph N).exists_isGraphOrientation
  let A : (SimpleGraph.cycleGraph N).edgeFinset → Matrix (Fin 3) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of ![![(2 : ℝ), 0], ![0, 1], ![0, 0]]
  have hA : ∀ e, IsDissimilarityMatrix 1 4 (A e) := fun _ ↦ isDissimilarityMatrix_rect_witness
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hv0_norm : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [v₀]
    nlinarith [norm_nonneg v₀]
  let f : Fin 1 → Fin N → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ _ y ↦ (1 / 2 : ℝ) * ‖y - v₀‖ ^ 2
  have hf_sc : ∀ t i, StrongConvexOn Set.univ 1 (f t i) := fun _ _ ↦ quad_strongConvex_unit v₀
  have hf_sm : ∀ t i, TauCeti.HasLipschitzGrad 1 (f t i) (gradient (f t i)) :=
    fun _ _ ↦ quad_hasLipschitzGrad_unit v₀
  have hf_nn : ∀ t i y, 0 ≤ f t i y := fun _ _ _ ↦ by positivity
  obtain ⟨x, hx⟩ := exists_isLpcSeq_of_strongConvexOn (SimpleGraph.cycleGraph N) f A src tgt
    zero_le_one zero_lt_one hf_sc R₁ 1 0
  have hopt_pos : 0 < optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) 1 0 := by
    have hquarter : (1 / 4 : ℝ) ≤ optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) 1 0 := by
      rw [optTotalCost_def]
      refine le_csInf (Set.range_nonempty _) (Set.forall_mem_range.2 fun z ↦ ?_)
      rw [totalCost_def, Fin.sum_univ_one]
      have h0 : (1 / 4 : ℝ) ≤ f 0 0 (z 0 0) + (1 / 2 : ℝ) * ‖z 0 0 - 0‖ ^ 2 := by
        have htri : (1 : ℝ) ≤ ‖z 0 0 - v₀‖ + ‖z 0 0‖ := by
          have hv : v₀ = z 0 0 - (z 0 0 - v₀) := by abel
          calc (1 : ℝ) = ‖v₀‖ := hv0_norm.symm
            _ = ‖z 0 0 - (z 0 0 - v₀)‖ := by rw [← hv]
            _ ≤ ‖z 0 0‖ + ‖z 0 0 - v₀‖ := norm_sub_le _ _
            _ = ‖z 0 0 - v₀‖ + ‖z 0 0‖ := add_comm _ _
        have hsq : (1 : ℝ) ≤ 2 * ‖z 0 0 - v₀‖ ^ 2 + 2 * ‖z 0 0‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ zero_le_one htri 2
          nlinarith [sq_nonneg (‖z 0 0 - v₀‖ - ‖z 0 0‖)]
        simp only [f, sub_zero]
        linarith
      have hhit_ge : (1 / 2 : ℝ) * ‖z 0 0 - v₀‖ ^ 2 ≤
          roundHittingPlusDissim (f 0) A src tgt 1 (z 0) := by
        rw [roundHittingPlusDissim_def]
        have hdis_nn : 0 ≤ roundDissimCost A src tgt 1 (z 0) := by
          rw [roundDissimCost_def]; positivity
        have hsum_ge : f 0 0 (z 0 0) ≤ ∑ i : Fin N, f 0 i (z 0 i) :=
          Finset.single_le_sum (fun i _ ↦ hf_nn 0 i (z 0 i)) (Finset.mem_univ (0 : Fin N))
        dsimp only [f] at hsum_ge
        linarith
      have hsw_ge : (1 / 2 : ℝ) * ‖z 0 0 - 0‖ ^ 2 ≤
          roundSwitchingCost (prevAction z 0 0) (z 0) := by
        rw [roundSwitchingCost_def]
        have hp : prevAction z 0 0 = 0 := by simp [prevAction_def]
        rw [hp]
        exact Finset.single_le_sum (f := fun i : Fin N ↦ (1 / 2 : ℝ) * ‖z 0 i - 0‖ ^ 2)
          (fun i _ ↦ by positivity) (Finset.mem_univ (0 : Fin N))
      dsimp only [f] at h0
      linarith
    linarith
  have hcr := hbound 1 N 2 3 hN A src tgt hG hA f hf_sc hf_sm hf_nn le_rfl le_rfl hx
  refine ⟨R₁, N, R₁, hR₁, hN, le_rfl, by omega, hdiam_le, ⟨i₀, j₀, by omega⟩,
    src, tgt, A, f, x, hG, hA, hf_sc, hf_sm, hf_nn, hx, hopt_pos, ?_⟩
  refine hcr.trans_eq ?_
  congr 1; push_cast; ring

end Papers.arxiv_2411_08355

end
