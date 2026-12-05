module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.SemijetBridge

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Monotone Analytic Rescaling Invariance

Smooth strictly increasing sigmoid rescaling and preservation of viscosity sub- and
supersolutions (`theta_comp_invariance`, `\cite{Mercier}`) for Kuniyasu Misu, *"A game-theoretic
approach to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
equation"* (`arXiv:2403.00358`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Matrix Metric Set Topology
open scoped MatrixOrder Pointwise RealInnerProductSpace

/-! ### Part 3: Rescaling Invariance and Geometric Uniqueness (`\cite{Mercier}`) -/

/-- Smooth strictly increasing sigmoid rescaling `r ↦ L + (U - L) / (1 + exp (-A * (r - r₀)))`. -/
def sigmoidRescale (L U A r₀ r : ℝ) : ℝ :=
  L + (U - L) / (1 + Real.exp (-A * (r - r₀)))

theorem sigmoidRescale_def (L U A r₀ r : ℝ) :
    sigmoidRescale L U A r₀ r = L + (U - L) / (1 + Real.exp (-A * (r - r₀))) := by
  rw [sigmoidRescale]

theorem sigmoidRescale_gt_left {L U : ℝ} (hLU : L < U) (A r₀ r : ℝ) :
    L < sigmoidRescale L U A r₀ r := by
  rw [sigmoidRescale_def]
  have h1 : 0 < (U - L) / (1 + Real.exp (-A * (r - r₀))) :=
    div_pos (sub_pos.mpr hLU) (by positivity)
  linarith

theorem sigmoidRescale_lt_right {L U : ℝ} (hLU : L < U) (A r₀ r : ℝ) :
    sigmoidRescale L U A r₀ r < U := by
  rw [sigmoidRescale_def]
  have hexp : 0 < Real.exp (-A * (r - r₀)) := Real.exp_pos _
  have hdiv : (U - L) / (1 + Real.exp (-A * (r - r₀))) < U - L := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [sub_pos.mpr hLU]
  linarith

theorem contDiff_sigmoidRescale (L U A r₀ : ℝ) :
    ContDiff ℝ ⊤ (sigmoidRescale L U A r₀) := by
  have hfn : sigmoidRescale L U A r₀ =
      fun r ↦ L + (U - L) / (1 + Real.exp (-A * (r - r₀))) := funext (sigmoidRescale_def L U A r₀)
  rw [hfn]
  refine contDiff_const.add (contDiff_const.div ?_ fun r ↦ by positivity)
  exact contDiff_const.add
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem deriv_sigmoidRescale_pos {L U A : ℝ} (hLU : L < U) (hA : 0 < A) (r₀ r : ℝ) :
    0 < deriv (sigmoidRescale L U A r₀) r := by
  have hfn : sigmoidRescale L U A r₀ =
      fun t ↦ L + (U - L) / (1 + Real.exp (-A * (t - r₀))) := funext (sigmoidRescale_def L U A r₀)
  rw [hfn]
  have h1 : HasDerivAt (fun t ↦ -A * (t - r₀)) (-A) r :=
    (((hasDerivAt_id' r).sub_const r₀).const_mul (-A)).congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun t ↦ 1 + Real.exp (-A * (t - r₀)))
      (Real.exp (-A * (r - r₀)) * (-A)) r := h1.exp.const_add 1
  have h3 := (hasDerivAt_const r (U - L)).div h2 (by positivity)
  change HasDerivAt (fun t ↦ (U - L) / (1 + Real.exp (-A * (t - r₀)))) _ r at h3
  rw [(h3.const_add L).deriv]
  have hexp : 0 < Real.exp (-A * (r - r₀)) := Real.exp_pos _
  have hUL : 0 < U - L := sub_pos.mpr hLU
  have hnum :
      0 < 0 * (1 + Real.exp (-A * (r - r₀))) - (U - L) * (Real.exp (-A * (r - r₀)) * -A) := by
    have hprod : 0 < (U - L) * Real.exp (-A * (r - r₀)) * A := mul_pos (mul_pos hUL hexp) hA
    linarith
  exact div_pos hnum (sq_pos_of_pos (by positivity))

private lemma exp_two_gt_three : (3 : ℝ) < Real.exp 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

/-- Upper bound `sigmoidRescale < L + (U - L) / 4` when `-A * (r - r₀) ≥ 2`. -/
theorem sigmoidRescale_lt_quarter {L U A r₀ r : ℝ} (hLU : L < U)
    (h : 2 ≤ -A * (r - r₀)) : sigmoidRescale L U A r₀ r < L + (U - L) / 4 := by
  rw [sigmoidRescale_def]
  have hexp : (3 : ℝ) < Real.exp (-A * (r - r₀)) :=
    exp_two_gt_three.trans_le (Real.exp_le_exp.mpr h)
  have hdiv : (U - L) / (1 + Real.exp (-A * (r - r₀))) < (U - L) / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sub_pos.mpr hLU]
  linarith

/-- Lower bound `L + 3 * (U - L) / 4 < sigmoidRescale` when `-A * (r - r₀) ≤ -2`. -/
theorem sigmoidRescale_gt_three_quarters {L U A r₀ r : ℝ} (hLU : L < U)
    (h : -A * (r - r₀) ≤ -2) : L + 3 * (U - L) / 4 < sigmoidRescale L U A r₀ r := by
  rw [sigmoidRescale_def]
  have hpos : Real.exp 2 ≤ Real.exp (A * (r - r₀)) := Real.exp_le_exp.mpr (by linarith)
  have hexp_lt : Real.exp (-A * (r - r₀)) < 1 / 3 := by
    rw [show -A * (r - r₀) = -(A * (r - r₀)) by ring, Real.exp_neg,
      ← one_div, one_div_lt (by positivity) (by norm_num : (0 : ℝ) < 1 / 3)]
    norm_num
    exact exp_two_gt_three.trans_le hpos
  have hdiv : 3 * (U - L) / 4 < (U - L) / (1 + Real.exp (-A * (r - r₀))) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sub_pos.mpr hLU]
  linarith

private lemma timeUscEnv_comp_of_continuous_mono {d : ℕ} {θ : ℝ → ℝ}
    (hθ_cont : Continuous θ) (hθ_mono : Monotone θ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_bdd : IsLocallyBoundedOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    timeUscEnv (fun y s ↦ θ (u y s)) x t = θ (timeUscEnv u x t) := by
  rw [timeUscEnv_def, timeUscEnv_def]
  let s : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Set.univ ×ˢ Set.Ici (0 : ℝ)
  let f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := Function.uncurry u
  have hp : (x, t) ∈ s := ⟨trivial, ht⟩
  have hcomp_usc : UpperSemicontinuousOn (fun q ↦ θ (uscEnvelope s f q)) s := by
    intro q hq c hc
    change θ (uscEnvelope s f q) < c at hc
    set r₀ := uscEnvelope s f q
    obtain ⟨δ, hδ, hθ_ball⟩ := Metric.continuousAt_iff.mp (hθ_cont.continuousAt (x := r₀))
      (c - θ r₀) (sub_pos.mpr hc)
    have hlt_c : ∀ r, r < r₀ + δ → θ r < c := fun r hr ↦ by
      rcases le_or_gt r r₀ with hle | hgt
      · exact (hθ_mono hle).trans_lt hc
      · have hdist : dist r r₀ < δ := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]; linarith
        linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hθ_ball hdist)).2]
    exact (upperSemicontinuousOn_uscEnvelope hu_bdd q hq (r₀ + δ) (by linarith)).mono
      fun y hy ↦ hlt_c (uscEnvelope s f y) hy
  refine le_antisymm (uscEnvelope_le_of_upperSemicontinuousOn hcomp_usc
    (fun y hy ↦ hθ_mono (le_uscEnvelope hu_bdd hy)) hp) ?_
  obtain ⟨W, hW_nhds, M, hM_bd⟩ := isLocallyBoundedOn_real_iff.mp hu_bdd (x, t) hp
  obtain ⟨U₀, hU₀_sub, hU₀_open, hpU₀⟩ := _root_.mem_nhds_iff.mp hW_nhds
  have hθ_bd : BddAbove ((fun q ↦ θ (f q)) '' (U₀ ∩ s)) := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).bddAbove_image hθ_cont.continuousOn
    exact ⟨B, fun _ ⟨q, ⟨hqU₀, hqs⟩, hqeq⟩ ↦
      hqeq ▸ hB ⟨f q, abs_le.mp (hM_bd q ⟨hU₀_sub hqU₀, hqs⟩), rfl⟩⟩
  have hne : ((fun V ↦ sSup ((fun q ↦ θ (f q)) '' (V ∩ s))) ''
      uscNbhdSet s (fun q ↦ θ (f q)) (x, t)).Nonempty :=
    ⟨_, U₀, ⟨hU₀_open, hpU₀, hθ_bd⟩, rfl⟩
  rw [uscEnvelope_apply]
  refine le_csInf hne ?_
  rintro r ⟨V, ⟨hV_open, hpV, hV_bdd⟩, rfl⟩
  have hU_bdd : BddAbove (f '' ((V ∩ U₀) ∩ s)) :=
    ⟨M, fun _ ⟨q, ⟨⟨_, hqU₀⟩, hqs⟩, hqeq⟩ ↦ hqeq ▸ (abs_le.mp (hM_bd q ⟨hU₀_sub hqU₀, hqs⟩)).2⟩
  refine (hθ_mono (uscEnvelope_le_sSup hp
    ⟨hV_open.inter hU₀_open, ⟨hpV, hpU₀⟩, hU_bdd⟩)).trans (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  set S_U := sSup (f '' ((V ∩ U₀) ∩ s))
  obtain ⟨δ, hδ, hθ_ball⟩ := Metric.continuousAt_iff.mp (hθ_cont.continuousAt (x := S_U)) ε hε
  have hne_U : (f '' ((V ∩ U₀) ∩ s)).Nonempty :=
    ⟨f (x, t), (x, t), ⟨⟨hpV, hpU₀⟩, hp⟩, rfl⟩
  obtain ⟨z, ⟨q, ⟨⟨hqV, hqU₀⟩, hqs⟩, rfl⟩, hz_gt⟩ :=
    exists_lt_of_lt_csSup hne_U (sub_lt_self S_U hδ)
  have hdist : dist (f q) S_U < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [le_csSup hU_bdd ⟨q, ⟨⟨hqV, hqU₀⟩, hqs⟩, rfl⟩]⟩
  have hle_sSup : θ (f q) ≤ sSup ((Function.uncurry fun y s ↦ θ (u y s)) '' (V ∩ s)) :=
    le_csSup hV_bdd ⟨q, ⟨hqV, hqs⟩, rfl⟩
  linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hθ_ball hdist)).1]

private lemma timeLscEnv_comp_of_continuous_mono {d : ℕ} {θ : ℝ → ℝ}
    (hθ_cont : Continuous θ) (hθ_mono : Monotone θ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_bdd : IsLocallyBoundedOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    timeLscEnv (fun y s ↦ θ (u y s)) x t = θ (timeLscEnv u x t) := by
  let θ' : ℝ → ℝ := fun r ↦ -θ (-r)
  have hθ'_cont : Continuous θ' := (hθ_cont.comp continuous_neg).neg
  have hθ'_mono : Monotone θ' := fun _ _ hab ↦ neg_le_neg (hθ_mono (neg_le_neg hab))
  have hfn : Function.uncurry (fun y s ↦ -u y s) = -Function.uncurry u := by ext ⟨y, s⟩; rfl
  have hneg_bdd : IsLocallyBoundedOn (Function.uncurry (fun y s ↦ -u y s))
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by rw [hfn]; exact hu_bdd.neg
  have h := timeUscEnv_comp_of_continuous_mono hθ'_cont hθ'_mono hneg_bdd x ht
  have hL : timeUscEnv (fun y s ↦ θ' (-u y s)) x t = -timeLscEnv (fun y s ↦ θ (u y s)) x t := by
    simpa only [θ', neg_neg] using timeUscEnv_neg (fun y s ↦ θ (u y s)) x t
  have hR : θ' (timeUscEnv (fun y s ↦ -u y s) x t) = -θ (timeLscEnv u x t) := by
    rw [timeUscEnv_neg]; simp [θ']
  rw [hL, hR] at h; linarith

private lemma mcfOpLower_smul_add_outer {d : ℕ} {c : ℝ} (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin d)) (X : Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) :
    mcfOpLower (c • p) (c • X + μ • Matrix.vecMulVec p.ofLp p.ofLp) = c * mcfOpLower p X := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [mcfOpLower_d0, mcfOpLower_d0, mul_zero]
  · by_cases hp : p = 0
    · subst hp
      have hvec : Matrix.vecMulVec (0 : EuclideanSpace ℝ (Fin d)).ofLp
          (0 : EuclideanSpace ℝ (Fin d)).ofLp = 0 := by ext i j; simp [Matrix.vecMulVec_apply]
      rw [smul_zero, hvec, smul_zero, add_zero, mcfOpLower_zero_eq_sInf hd,
        mcfOpLower_zero_eq_sInf hd]
      let g : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun ξ ↦ -((1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * X).trace
      have himg : ((fun ξ : EuclideanSpace ℝ (Fin d) ↦
            -((1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * (c • X)).trace) '' {ξ | ‖ξ‖ = 1}) =
          c • (g '' {ξ | ‖ξ‖ = 1}) := by
        ext r
        simp only [Set.mem_smul_set, Set.mem_image, g, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul]
        exact ⟨fun ⟨ξ, hξ, hr⟩ ↦ ⟨_, ⟨ξ, hξ, rfl⟩, by linarith⟩,
          fun ⟨_, ⟨ξ, hξ, hr1⟩, hr2⟩ ↦ ⟨ξ, hξ, by rw [← hr1] at hr2; linarith⟩⟩
      rw [himg, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]
    · have hcp : c • p ≠ 0 := smul_ne_zero hc.ne' hp
      rw [mcfOpLower_of_ne_zero hcp, mcfOpLower_of_ne_zero hp, mcfOp_eq_unit hcp, mcfOp_eq_unit hp]
      have hunit : ‖c • p‖⁻¹ • (c • p) = ‖p‖⁻¹ • p := by
        rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
        congr 1; field_simp [hc.ne']
      rw [hunit, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      set e := ‖p‖⁻¹ • p
      have houter : ((1 - Matrix.vecMulVec e.ofLp e.ofLp) *
          Matrix.vecMulVec p.ofLp p.ofLp).trace = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.vecMulVec_mul_vecMulVec,
          Matrix.trace_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul]
        have he_dot : e.ofLp ⬝ᵥ p.ofLp = ‖p‖ := by
          rw [show e.ofLp ⬝ᵥ p.ofLp = ⟪e, p⟫ by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]]
          simp only [e, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
          field_simp [norm_ne_zero_iff.mpr hp]
        have hp_dot : p.ofLp ⬝ᵥ p.ofLp = ‖p‖ ^ 2 := by
          rw [show p.ofLp ⬝ᵥ p.ofLp = ⟪p, p⟫ by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]]
          exact real_inner_self_eq_norm_sq p
        rw [he_dot, hp_dot]; ring
      rw [houter, mul_zero, add_zero]; ring

private lemma wPerturb_props {r : ℝ} (hr : 0 < r) :
    let w : ℝ → ℝ := fun s ↦ r * (1 - 2 / (1 + Real.exp (2 * (s + s ^ 2) / r)))
    ContDiff ℝ ⊤ w ∧ (∀ s, |w s| < r) ∧ w 0 = 0 ∧ HasDerivAt w 1 0 ∧
      ∃ η > 0, ∀ s, |s| < η → s ≤ w s := by
  intro w
  let z : ℝ → ℝ := fun s ↦ (2 : ℝ) * (s + s ^ 2) / r
  let E : ℝ → ℝ := fun s ↦ Real.exp (z s)
  let w' : ℝ → ℝ := fun s ↦ (4 : ℝ) * (1 + (2 : ℝ) * s) * E s / (1 + E s) ^ 2
  have hcd_w : ContDiff ℝ ⊤ w :=
    contDiff_const.mul (contDiff_const.sub (contDiff_const.div
      (contDiff_const.add (Real.contDiff_exp.comp
        ((contDiff_const.mul (contDiff_id.add (contDiff_id.pow 2))).div_const r)))
      fun s ↦ by positivity))
  have hbd : ∀ s, |w s| < r := fun s ↦ by
    have hexp : 0 < E s := Real.exp_pos _
    have hdiv_pos : 0 < (2 : ℝ) / (1 + E s) := div_pos two_pos (by positivity)
    have hdiv_lt : (2 : ℝ) / (1 + E s) < 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have habs : |1 - (2 : ℝ) / (1 + E s)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [show w s = r * (1 - 2 / (1 + E s)) from rfl, abs_mul, abs_of_pos hr]; nlinarith
  have hw0 : w 0 = 0 := by simp [w]; norm_num
  have hw_deriv : ∀ s, HasDerivAt w (w' s) s := fun s ↦ by
    have hz : HasDerivAt z ((2 : ℝ) * (1 + 2 * s) / r) s :=
      ((((hasDerivAt_id' s).add (hasDerivAt_pow 2 s)).const_mul (2 : ℝ)).div_const r).congr_deriv
        (by simp [mul_add])
    have hden : HasDerivAt (fun t ↦ 1 + E t) (E s * ((2 : ℝ) * (1 + 2 * s) / r)) s :=
      hz.exp.const_add 1
    have hmain := ((hasDerivAt_const s 1).sub
      ((hasDerivAt_const s (2 : ℝ)).div hden (by positivity))).const_mul r
    refine hmain.congr_deriv ?_
    have hEpos : 0 < E s := Real.exp_pos _
    dsimp only [w']; field_simp [hr.ne', (show (1 + E s) ≠ 0 by positivity)]; ring
  have hw'0 : w' 0 = 1 := by simp [w', E, z]; norm_num
  have hw'' : HasDerivAt w' 2 0 := by
    have hE0 : E 0 = 1 := by simp [E, z]
    have hz_d : HasDerivAt z ((2 : ℝ) / r) 0 :=
      ((((hasDerivAt_id' 0).add (hasDerivAt_pow 2 0)).const_mul (2 : ℝ)).div_const r).congr_deriv
        (by simp)
    have hE_d : HasDerivAt E ((2 : ℝ) / r) 0 := by
      change HasDerivAt (fun s ↦ Real.exp (z s)) ((2 : ℝ) / r) 0
      exact hz_d.exp.congr_deriv (by change E 0 * (2 / r) = 2 / r; rw [hE0, one_mul])
    have hnum_d : HasDerivAt (fun s ↦ (4 : ℝ) * (1 + 2 * s) * E s) (8 + 4 * ((2 : ℝ) / r)) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (4 : ℝ) * (1 + 2 * s)) 8 0 :=
        ((((hasDerivAt_id' 0).const_mul (2 : ℝ)).const_add 1).const_mul (4 : ℝ)).congr_deriv
          (by ring)
      change HasDerivAt ((fun s : ℝ ↦ (4 : ℝ) * (1 + 2 * s)) * E) (8 + 4 * ((2 : ℝ) / r)) 0
      exact (hlin.mul hE_d).congr_deriv (by simp [hE0])
    have hden_d : HasDerivAt (fun s ↦ (1 + E s) ^ 2) ((2 : ℝ) * (1 + 1) * (2 / r)) 0 := by
      change HasDerivAt ((fun s ↦ 1 + E s) ^ 2) ((2 : ℝ) * (1 + 1) * (2 / r)) 0
      exact ((hE_d.const_add 1).pow 2).congr_deriv (by simp [hE0])
    refine (hnum_d.div hden_d (by simp [hE0])).congr_deriv ?_
    simp only [hE0, mul_one, mul_zero, add_zero]; field_simp [hr.ne']; ring
  obtain ⟨η, hη, hbd_deriv⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO_nhds_zero.mp hw'').bound zero_lt_one)
  refine ⟨hcd_w, hbd, hw0, hw'0 ▸ hw_deriv 0, η, hη, fun s hs ↦ ?_⟩
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ w t - t) (fun t ↦ w' t - 1)
      hlt (hcd_w.continuous.sub continuous_id).continuousOn fun t _ ↦
        (hw_deriv t).sub (hasDerivAt_id' t)
    have hc_lt : w' c - 1 < 0 := by
      have hd := hbd_deriv (by
        rw [Real.dist_eq, sub_zero, abs_of_neg hc.2]; linarith [(abs_lt.mp hs).1, hc.1])
      rw [zero_add, hw'0, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_neg hc.2] at hd
      linarith [(abs_le.mp hd).2, hc.2]
    have hsl := (div_eq_iff (sub_pos.mpr hlt).ne').mp hslope.symm
    have hneg : (w' c - 1) * (0 - s) < 0 := mul_neg_of_neg_of_pos hc_lt (sub_pos.mpr hlt)
    linarith [hw0]
  · simp [hw0]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ w t - t) (fun t ↦ w' t - 1)
      hgt (hcd_w.continuous.sub continuous_id).continuousOn fun t _ ↦
        (hw_deriv t).sub (hasDerivAt_id' t)
    have hc_pos : 0 < w' c - 1 := by
      have hc_dist : dist c 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc.2.trans (abs_lt.mp hs).2
      have hd := hbd_deriv hc_dist
      rw [zero_add, hw'0, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_pos hc.1] at hd
      linarith [(abs_le.mp hd).1, hc.1]
    have hsl := (div_eq_iff (sub_pos.mpr hgt).ne').mp hslope.symm
    have hpos : 0 < (w' c - 1) * (s - 0) := mul_pos hc_pos (sub_pos.mpr hgt)
    linarith [hw0]

private lemma second_order_comp_derivs {d : ℕ} {h : ℝ → ℝ} (hh_cd : ContDiff ℝ ⊤ h)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hφ_cd : ContDiff ℝ ⊤ (Function.uncurry φ))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) :
    let Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ h (φ x t - φ x₀ t₀)
    ContDiff ℝ ⊤ (Function.uncurry Φ) ∧
    deriv (fun s ↦ Φ x₀ s) t₀ = deriv h 0 * deriv (fun s ↦ φ x₀ s) t₀ ∧
    gradient (fun y ↦ Φ y t₀) x₀ = deriv h 0 • gradient (fun y ↦ φ y t₀) x₀ ∧
    spaceHess Φ x₀ t₀ =
      deriv h 0 • spaceHess φ x₀ t₀ +
        deriv (deriv h) 0 •
          Matrix.vecMulVec (gradient (fun y ↦ φ y t₀) x₀).ofLp
            (gradient (fun y ↦ φ y t₀) x₀).ofLp := by
  intro Φ
  have hΦ_cd : ContDiff ℝ ⊤ (Function.uncurry Φ) := hh_cd.comp (hφ_cd.sub contDiff_const)
  have hφt : DifferentiableAt ℝ (fun s ↦ φ x₀ s) t₀ :=
    (hφ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t₀
  have hdt : deriv (fun s ↦ Φ x₀ s) t₀ = deriv h 0 * deriv (fun s ↦ φ x₀ s) t₀ := by
    have hh0 : HasDerivAt h (deriv h 0) (φ x₀ t₀ - φ x₀ t₀) := by
      simpa only [sub_self] using (hh_cd.differentiable (by simp) 0).hasDerivAt
    have hφ0 : HasDerivAt (fun s ↦ φ x₀ s - φ x₀ t₀) (deriv (fun s ↦ φ x₀ s) t₀) t₀ :=
      (hφt.hasDerivAt.sub_const _).congr_deriv rfl
    exact (hh0.comp t₀ hφ0).deriv
  have hφ_x_cd : ContDiff ℝ ⊤ (fun y ↦ φ y t₀) :=
    hφ_cd.comp (contDiff_id.prodMk contDiff_const)
  have hgrad_all : ∀ y, gradient (fun z ↦ Φ z t₀) y =
      deriv h (φ y t₀ - φ x₀ t₀) • gradient (fun z ↦ φ z t₀) y := fun y ↦ by
    have hh_d : HasDerivAt h (deriv h (φ y t₀ - φ x₀ t₀)) (φ y t₀ - φ x₀ t₀) :=
      (hh_cd.differentiable (by simp) _).hasDerivAt
    have hφ_d : HasFDerivAt (fun z ↦ φ z t₀ - φ x₀ t₀) (fderiv ℝ (fun z ↦ φ z t₀) y) y :=
      (hφ_x_cd.differentiable (by simp) y).hasFDerivAt.sub_const _
    have hcomp : HasFDerivAt (fun z ↦ h (φ z t₀ - φ x₀ t₀))
        (deriv h (φ y t₀ - φ x₀ t₀) • fderiv ℝ (fun z ↦ φ z t₀) y) y :=
      hh_d.comp_hasFDerivAt y hφ_d
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (fun z ↦ h (φ z t₀ - φ x₀ t₀)) y) =
      deriv h (φ y t₀ - φ x₀ t₀) • gradient (fun z ↦ φ z t₀) y
    rw [hcomp.fderiv, map_smul, gradient]
  have hgrad_x₀ : gradient (fun y ↦ Φ y t₀) x₀ = deriv h 0 • gradient (fun y ↦ φ y t₀) x₀ := by
    simpa only [sub_self] using hgrad_all x₀
  refine ⟨hΦ_cd, hdt, hgrad_x₀, ?_⟩
  set p := gradient (fun y ↦ φ y t₀) x₀
  rw [spaceHess_def, spaceHess_def, ← TauCeti.fderiv_gradient]
  have hgrad_fn : gradient (fun y ↦ Φ y t₀) =
      (fun y ↦ deriv h (φ y t₀ - φ x₀ t₀)) • gradient (fun z ↦ φ z t₀) := funext hgrad_all
  have hsc_d : HasFDerivAt (fun y ↦ deriv h (φ y t₀ - φ x₀ t₀))
      (deriv (deriv h) 0 • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p) x₀ := by
    have h1 : HasDerivAt (deriv h) (deriv (deriv h) 0) (φ x₀ t₀ - φ x₀ t₀) := by
      simpa only [sub_self] using
        (((hh_cd.of_le (le_top : ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ ⊤)).deriv').differentiable
          one_ne_zero 0).hasDerivAt
    have h2 : HasFDerivAt (fun y ↦ φ y t₀ - φ x₀ t₀)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p) x₀ := by
      have hfd := (hφ_x_cd.differentiable (by simp) x₀).hasFDerivAt.sub_const (φ x₀ t₀)
      rwa [show fderiv ℝ (fun y ↦ φ y t₀) x₀ =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) p by
        simp only [p, gradient, LinearIsometryEquiv.apply_symm_apply]] at hfd
    exact h1.comp_hasFDerivAt x₀ h2
  have hgr_d : HasFDerivAt (gradient (fun z ↦ φ z t₀))
      (TauCeti.hessianOperator (fun y ↦ φ y t₀) x₀) x₀ :=
    (hφ_x_cd.contDiffAt.of_le (by simp)).hasFDerivAt_gradient
  have h_op : fderiv ℝ (gradient (fun y ↦ Φ y t₀)) x₀ =
      deriv h 0 • TauCeti.hessianOperator (fun y ↦ φ y t₀) x₀ +
        deriv (deriv h) 0 • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.vecMulVec p.ofLp p.ofLp) := by
    rw [hgrad_fn, (hsc_d.smul hgr_d).fderiv]
    ext v i
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
      vecMulVec_toEuclideanCLM, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub_self,
      add_comm]
    ring
  rw [h_op, map_add, map_smul, map_smul, (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply]

private lemma isLocallyBoundedOn_comp_continuous {d : ℕ} {θ : ℝ → ℝ}
    (hθ_cont : Continuous θ) {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_bdd : IsLocallyBoundedOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ))) :
    IsLocallyBoundedOn (Function.uncurry (fun x t ↦ θ (u x t)))
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  rw [isLocallyBoundedOn_real_iff] at hu_bdd ⊢
  intro q hq
  obtain ⟨U, hU, M, hM⟩ := hu_bdd q hq
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hθ_cont.continuousOn
  refine ⟨U, hU, B, fun z hz ↦ ?_⟩
  simpa [Real.norm_eq_abs, Function.uncurry] using hB (u z.1 z.2) (abs_le.mp (hM z hz))

/-- Strictly increasing analytic rescaling preserves `IsViscositySubsol` (`\cite{Mercier}`). -/
theorem theta_comp_invariance_subsol {d : ℕ} {ν : ℝ} {θ : ℝ → ℝ}
    (hθ_cd : ContDiff ℝ ⊤ θ) (hθ_pos : ∀ r, 0 < deriv θ r)
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_bdd : IsLocallyBoundedOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hu_sub : IsViscositySubsol ν ψMinus ψPlus u0 0 u) :
    IsViscositySubsol ν (fun x ↦ θ (ψMinus x)) (fun x ↦ θ (ψPlus x)) (fun x ↦ θ (u0 x)) 0
      (fun x t ↦ θ (u x t)) := by
  have hθ_strict : StrictMono θ := strictMono_of_deriv_pos hθ_pos
  have hθ_mono : Monotone θ := hθ_strict.monotone
  have h_env : ∀ x, ∀ t ≥ 0, timeUscEnv (fun y s ↦ θ (u y s)) x t = θ (timeUscEnv u x t) :=
    fun x t ht ↦ timeUscEnv_comp_of_continuous_mono hθ_cd.continuous hθ_mono hu_bdd x ht
  rw [isViscositySubsol_iff]
  refine ⟨isLocallyBoundedOn_comp_continuous hθ_cd.continuous hu_bdd, fun x t ht ↦ ?_,
    fun x ↦ ?_, fun φ hφ_cd x₀ t₀ ht₀ hmax hstrict ↦ ?_⟩
  · rw [h_env x t ht.le]
    obtain ⟨h1, h2⟩ := (isViscositySubsol_iff.mp hu_sub).2.1 x t ht
    exact ⟨hθ_mono h1, hθ_mono h2⟩
  · rw [h_env x 0 le_rfl]
    exact hθ_mono ((isViscositySubsol_iff.mp hu_sub).2.2.1 x)
  · rw [h_env x₀ t₀ ht₀.le] at hstrict
    have hstr_u : ψMinus x₀ < timeUscEnv u x₀ t₀ := hθ_strict.lt_iff_lt.mp hstrict
    set y₀ : ℝ := timeUscEnv u x₀ t₀; set z₀ : ℝ := θ y₀; set c : ℝ := deriv θ y₀
    have hc : 0 < c := hθ_pos y₀
    let e : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun r ↦ c * r, invFun := fun r ↦ c⁻¹ * r,
        left_inv := fun r ↦ by field_simp [hc.ne'],
        right_inv := fun r ↦ by field_simp [hc.ne'],
        map_add' := fun r₁ r₂ ↦ by ring,
        map_smul' := fun a r ↦ by simp only [RingHom.id_apply, smul_eq_mul]; ring,
        continuous_toFun := continuous_const.mul continuous_id,
        continuous_invFun := continuous_const.mul continuous_id }
    have he_fderiv : HasFDerivAt θ (e : ℝ →L[ℝ] ℝ) y₀ :=
      ((hθ_cd.differentiable (by simp) y₀).hasDerivAt.hasFDerivAt).congr_fderiv
        (by ext; simp [e]; rfl)
    have hθ_at := hθ_cd.contDiffAt (x := y₀)
    let g : ℝ → ℝ := hθ_at.localInverse he_fderiv (by simp)
    have hg_cd : ContDiffAt ℝ ⊤ g z₀ := hθ_at.to_localInverse (n := ⊤) he_fderiv (by simp)
    have hg_z₀ : g z₀ = y₀ := hθ_at.localInverse_apply_image he_fderiv (by simp)
    have hg_rinv : ∀ᶠ z in 𝓝 z₀, θ (g z) = z :=
      (hθ_at.hasStrictFDerivAt he_fderiv (by simp)).eventually_right_inverse
    have hg_deriv : HasDerivAt g c⁻¹ z₀ := by
      have hf :=
        (hθ_at.hasStrictFDerivAt he_fderiv (by simp)).to_localInverse.hasFDerivAt.hasDerivAt
      exact hf.congr_deriv (by
        change e.symm 1 = c⁻¹
        have he1 : e.symm 1 = c⁻¹ * 1 := rfl
        rw [he1, mul_one])
    obtain ⟨U, hU_nhds, hg_on⟩ := hg_cd.contDiffOn le_rfl (by simp)
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU_nhds hg_rinv)
    let w : ℝ → ℝ := fun s ↦ (δ / 2) * (1 - 2 / (1 + Real.exp (2 * (s + s ^ 2) / (δ / 2))))
    obtain ⟨hw_cd, hw_bd, hw0, hw_deriv0, η, hη, hw_ge⟩ := wPerturb_props (half_pos hδ)
    change ContDiff ℝ ⊤ w at hw_cd
    change ∀ s, |w s| < δ / 2 at hw_bd
    change w 0 = 0 at hw0
    change HasDerivAt w 1 0 at hw_deriv0
    change ∀ s, |s| < η → s ≤ w s at hw_ge
    let h : ℝ → ℝ := fun s ↦ g (z₀ + w s)
    have hmaps : ∀ s, z₀ + w s ∈ U := fun s ↦ (hball_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs]
      exact (hw_bd s).trans (half_lt_self hδ))).1
    have hh_cd : ContDiff ℝ ⊤ h := hg_on.comp_contDiff (contDiff_const.add hw_cd) hmaps
    have hh_deriv0 : deriv h 0 = c⁻¹ := by
      have hc1 : HasDerivAt (fun s ↦ z₀ + w s) 1 0 := hw_deriv0.const_add z₀
      have hg0 : HasDerivAt g c⁻¹ (z₀ + w 0) := by simpa only [hw0, add_zero] using hg_deriv
      dsimp only [h]
      simpa only [Function.comp_def, mul_one] using (hg0.comp 0 hc1).deriv
    let Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ h (φ x t - φ x₀ t₀)
    obtain ⟨hΦ_cd, hΦ_t, hΦ_grad, hΦ_hess⟩ := second_order_comp_derivs hh_cd hφ_cd x₀ t₀
    have hmax_Φ : IsLocalMaxOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        timeUscEnv u q.1 q.2 - Φ q.1 q.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (x₀, t₀) := by
      rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax ⊢
      have hφ_lim : Tendsto (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ |φ q.1 q.2 - φ x₀ t₀|)
          (𝓝 (x₀, t₀)) (𝓝 0) := by
        have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ |φ q.1 q.2 - φ x₀ t₀|) :=
          (hφ_cd.continuous.sub continuous_const).abs
        simpa only [sub_self, abs_zero] using (hcont.continuousAt (x := (x₀, t₀))).tendsto
      have hφ_ev : ∀ᶠ q : EuclideanSpace ℝ (Fin d) × ℝ in 𝓝 (x₀, t₀),
          |φ q.1 q.2 - φ x₀ t₀| < η := hφ_lim.eventually (Iio_mem_nhds hη)
      refine (hmax.and hφ_ev).mono fun q ⟨hq_max, hq_η⟩ hq_dom ↦ ?_
      have hq1 := hq_max hq_dom
      rw [h_env q.1 q.2 hq_dom.2.le, h_env x₀ t₀ ht₀.le] at hq1
      have hθ_le : θ (timeUscEnv u q.1 q.2) ≤ z₀ + (φ q.1 q.2 - φ x₀ t₀) := by
        dsimp only [z₀, y₀]; linarith
      have hw_le := add_le_add_right (hw_ge _ hq_η) z₀
      have hθg : θ (Φ q.1 q.2) = z₀ + w (φ q.1 q.2 - φ x₀ t₀) := (hball_sub (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs]
        exact (hw_bd _).trans (half_lt_self hδ))).2
      have hu_le_Φ : timeUscEnv u q.1 q.2 ≤ Φ q.1 q.2 :=
        hθ_strict.le_iff_le.mp (hθ_le.trans (hw_le.trans_eq hθg.symm))
      have hΦ0 : Φ x₀ t₀ = y₀ := by dsimp only [Φ, h]; rw [sub_self, hw0, add_zero, hg_z₀]
      change timeUscEnv u q.1 q.2 - Φ q.1 q.2 ≤ timeUscEnv u x₀ t₀ - Φ x₀ t₀; linarith
    have hineq := (isViscositySubsol_iff.mp hu_sub).2.2.2 Φ hΦ_cd x₀ t₀ ht₀ hmax_Φ hstr_u
    rw [hΦ_t, hΦ_grad, hΦ_hess, hh_deriv0, fUscEnv_zero, norm_smul, Real.norm_of_nonneg
      (inv_pos.mpr hc).le, mcfOpLower_smul_add_outer (inv_pos.mpr hc)] at hineq
    have hmul := mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hineq) hc.le
    have hrew : c * (c⁻¹ * deriv (fun s ↦ φ x₀ s) t₀ -
        ν * (c⁻¹ * ‖gradient (fun y ↦ φ y t₀) x₀‖) +
        c⁻¹ * mcfOpLower (gradient (fun y ↦ φ y t₀) x₀) (spaceHess φ x₀ t₀)) =
        deriv (fun s ↦ φ x₀ s) t₀ - ν * ‖gradient (fun y ↦ φ y t₀) x₀‖ +
          mcfOpLower (gradient (fun y ↦ φ y t₀) x₀) (spaceHess φ x₀ t₀) := by
      field_simp [hc.ne']
    rw [hrew, mul_zero] at hmul
    rw [fUscEnv_zero]
    exact hmul

/-- Strictly increasing analytic rescaling preserves `IsViscositySupersol` (`\cite{Mercier}`). -/
theorem theta_comp_invariance_supersol {d : ℕ} {ν : ℝ} {θ : ℝ → ℝ}
    (hθ_cd : ContDiff ℝ ⊤ θ) (hθ_pos : ∀ r, 0 < deriv θ r)
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_bdd : IsLocallyBoundedOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hu_sup : IsViscositySupersol ν ψMinus ψPlus u0 0 u) :
    IsViscositySupersol ν (fun x ↦ θ (ψMinus x)) (fun x ↦ θ (ψPlus x)) (fun x ↦ θ (u0 x)) 0
      (fun x t ↦ θ (u x t)) := by
  let θ' : ℝ → ℝ := fun r ↦ -θ (-r)
  have hθ'_cd : ContDiff ℝ ⊤ θ' := (hθ_cd.comp contDiff_neg).neg
  have hθ'_pos : ∀ r, 0 < deriv θ' r := fun r ↦ by
    have h1 : HasDerivAt (fun s ↦ -θ (-s)) (-(deriv θ (-r) * -1)) r :=
      ((hθ_cd.differentiable (by simp) (-r)).hasDerivAt.comp r (hasDerivAt_neg r)).neg
    change 0 < deriv (fun s ↦ -θ (-s)) r
    rw [h1.deriv]; simpa using hθ_pos (-r)
  have hneg_sub := isViscositySupersol_iff_neg.mp hu_sup
  rw [neg_zero] at hneg_sub
  have hfn : Function.uncurry (fun y s ↦ -u y s) = -Function.uncurry u := by ext ⟨y, s⟩; rfl
  have hneg_bdd : IsLocallyBoundedOn (Function.uncurry (fun y s ↦ -u y s))
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by rw [hfn]; exact hu_bdd.neg
  refine isViscositySupersol_iff_neg.mpr ?_
  simpa only [θ', Pi.neg_def, Pi.neg_apply, neg_neg, neg_zero] using
    theta_comp_invariance_subsol hθ'_cd hθ'_pos hneg_bdd hneg_sub

/-- Strictly increasing analytic rescaling preserves `IsViscositySol` (`\cite{Mercier}`). -/
theorem theta_comp_invariance {d : ℕ} {ν : ℝ} {θ : ℝ → ℝ}
    (hθ_cd : ContDiff ℝ ⊤ θ) (hθ_pos : ∀ r, 0 < deriv θ r)
    {ψMinus ψPlus u0 : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hu_bdd : IsLocallyBoundedOn (Function.uncurry u) (Set.univ ×ˢ Set.Ici (0 : ℝ)))
    (hu_sol : IsViscositySol ν ψMinus ψPlus u0 0 u) :
    IsViscositySol ν (fun x ↦ θ (ψMinus x)) (fun x ↦ θ (ψPlus x)) (fun x ↦ θ (u0 x)) 0
      (fun x t ↦ θ (u x t)) :=
  isViscositySol_iff.mpr
    ⟨theta_comp_invariance_subsol hθ_cd hθ_pos hu_bdd (isViscositySol_iff.mp hu_sol).1,
      theta_comp_invariance_supersol hθ_cd hθ_pos hu_bdd (isViscositySol_iff.mp hu_sol).2⟩

end Papers.arxiv_2403_00358
