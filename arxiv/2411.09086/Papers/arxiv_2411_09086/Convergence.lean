module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.CompositeWave
public import Papers.arxiv_2411_09086.Continuation
public import Papers.arxiv_2411_09086.GlimmPotential
public import Papers.arxiv_2411_09086.HellySelection
public import Papers.arxiv_2411_09086.MovingJump
public import Papers.arxiv_2411_09086.MultiRarefaction
public import Papers.arxiv_2411_09086.WaveSpeed
public import Papers.arxiv_2411_09086.WeakStar

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Convergence of the Modified Front Tracking Scheme

Initial residual estimate, wave-sequence residual estimate
(`\label{lem:RG}`, `\eqref{residG}`), counterexamples to the $BV$-norm Nemytskii/convergence claim,
$L^1_{\mathrm{loc}}$-Lipschitzness from Gelfand time derivatives, and compactness/convergence of
the modified front tracking (mFT) scheme to a $BV$-weak* solution (`\label{thm:conv}`,
`\eqref{convAss}`, `\eqref{VMbd}`) from Section 7 of Manas Bhatnagar and Robin Young, *Weak\*
solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`), formalized on
`EuclideanSpace ℝ (Fin N)` under standard Lean axioms. The concrete `mftApprox` convergence theorem
and Sobolev $H^{-b}$ ($b > 1/2$) corollary reside in
`Papers/arxiv_2411_09086/SobolevConvergence.lean`.

## Formalization Notes

* In the proof of `\label{thm:conv}` (`scheme-1.6.tex:8009-8015`), the authors write
  `‖f(U^{ε_i}(·, t)) - f(U(·, t))‖_{BV} ≤ sup_{u ∈ U} |Df(u)| ‖U^{ε_i}(·, t) - U(·, t)‖_{BV} → 0`
  uniformly in `t` (and similarly for `q`), treating `BV` as a norm in which weak* convergence
  implies norm convergence and in which $C^2$ Nemytskii composition `u ↦ f ∘ u` is
  `BV`-Lipschitz. Both assertions fail:
  1. Moving step discontinuities `U^ε(x) = H(x - ε)` converge to `H(x)` in $L^1_{\mathrm{loc}}$ and
     weakly* in $BV_{\mathrm{loc}}$, yet `V(U^ε - H) = 2` for every `ε > 0`
     (`heavisideShift_bv_norm_gap`).
  2. For `f(u) = u^2` on `[0, 1]`, `u(x) = x` and `v(x) = x + ε` (`0 < ε < 1`) satisfy
     `V_{[0,1]}(v - u) = 0` and `‖v - u‖_{BV([0,1])} = ε`, whereas
     `V_{[0,1]}(f ∘ v - f ∘ u) = 2ε > 0` and
     `‖f ∘ v - f ∘ u‖_{BV([0,1])} = 3ε + ε^2 > 2(1 + ε)ε = (sup_{[0, 1+ε]} |f'|) ‖v - u‖_{BV}`
     (`quadratic_nemytskii_bv_counterexample`).
  `mft_subsequence_bvWeakStarSolution` instead extracts a pointwise-a.e. convergent subsequence via
  Helly's selection theorem (`bv_exists_subseq_tendsto_univ`) and time-continuity /
  diagonalization, passing to the limit directly in the integral weak* formulation via dominated
  convergence.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal RealInnerProductSpace BesselPotentialSpace

/-! ### 1. Initial and Wave-Sequence Residual Estimates (`lem:initRes`, `lem:RG`) -/

section ResidualEstimates

variable {N : ℕ}

private lemma sum_abs_cube_le_sq_mul_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ} {η : ℝ}
    (ha : ∀ i ∈ s, |a i| ≤ η) : ∑ i ∈ s, |a i| ^ 3 ≤ η ^ 2 * ∑ i ∈ s, |a i| := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
  calc |a i| ^ 3 = |a i| ^ 2 * |a i| := by ring
    _ ≤ η ^ 2 * |a i| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha i hi) 2) (abs_nonneg _)

/-- **Initial residual bound (`lem:initRes`)**: if each initial wave in $\Gamma^{0+}$ is either an
exact Rankine–Hugoniot jump (shock or contact) or a weak simple wave of strength $|\zeta_j| \le
\varepsilon^{e_s}$ with least-squares speed, then for all $t$ before the first interaction,
$\lVert \mathcal{R}(\Gamma^{0+})(t) \rVert_M \le C_0 \mathcal{V}(\Gamma^{0+})
\varepsilon^{2 e_s}$. -/
theorem initial_residual_bound (L : ConservationLaw N) (W : WaveCurveFamily L)
    (Γ : WaveSequence N) {S : Set (EuclideanSpace ℝ (Fin N))}
    {Mr Mq Mnl Lnl Lq cq KA KAinv eps es t : ℝ}
    (hMr0 : 0 ≤ Mr) (hMq0 : 0 ≤ Mq) (hMnl0 : 0 ≤ Mnl) (hLnl0 : 0 ≤ Lnl) (hLq0 : 0 ≤ Lq)
    (hcq0 : 0 < cq) (hKA0 : 0 < KA) (hKAinv0 : 0 < KAinv) (heps0 : 0 ≤ eps)
    (hMr : ∀ k, ∀ u ∈ S, ‖L.eigenvec k u‖ ≤ Mr)
    (hMq : ∀ k, ∀ u ∈ S, ‖fderiv ℝ L.conserved u (L.eigenvec k u)‖ ≤ Mq)
    (hMnl : ∀ k, ∀ u ∈ S, |L.charNonlinearity k u| ≤ Mnl)
    (hLnl : ∀ k, ∀ u ∈ S, ∀ v ∈ S, |L.charNonlinearity k u - L.charNonlinearity k v| ≤
      Lnl * ‖u - v‖)
    (hLq : ∀ k, ∀ u ∈ S, ∀ v ∈ S,
      ‖fderiv ℝ L.conserved u (L.eigenvec k u) - fderiv ℝ L.conserved v (L.eigenvec k v)‖ ≤
        Lq * ‖u - v‖)
    (hA : ∀ j : Fin Γ.count, ‖(Γ.waves j).precond‖ ≤ KA)
    (hwaves : ∀ j : Fin Γ.count,
      let γ := Γ.waves j
      L.HasRankineHugoniot γ.leftLevel γ.rightLevel γ.speed ∨
      (∃ (A : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N)),
        (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) = γ.precond ∧
        ‖(A.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ≤ KAinv ∧
        γ.leftLevel ∈ L.domain ∧ γ.strength ∈ W.simpleDomain γ.family γ.leftLevel ∧
        γ.rightLevel = W.simpleCurve γ.family γ.leftLevel γ.strength ∧
        (∀ τ ∈ uIcc (-γ.strength / 2) (γ.strength / 2),
          W.simpleCurve γ.family γ.leftLevel (γ.strength / 2 + τ) ∈ S) ∧
        cq ≤ ‖fderiv ℝ L.conserved (W.simpleCurve γ.family γ.leftLevel (γ.strength / 2))
          (L.eigenvec γ.family (W.simpleCurve γ.family γ.leftLevel (γ.strength / 2)))‖ ∧
        Lq * Mr * |γ.strength| ≤ cq ∧
        (γ.strength ≠ 0 →
          γ.speed = leastSquaresSpeedVec
            (γ.precond (L.conserved γ.rightLevel - L.conserved γ.leftLevel))
            (γ.precond (L.flux γ.rightLevel - L.flux γ.leftLevel))) ∧
        |γ.strength| ≤ eps ^ es)) :
    let C0 := KA * (Mr * (Lnl * Mq + Mnl * Lq) / 4)
    (Γ.residual L t).variation.real Set.univ ≤ C0 * Γ.variation * eps ^ (2 * es) := by
  classical
  intro C0; have hC0_nn : 0 ≤ C0 := by dsimp only [C0]; positivity
  let simpleStr : Fin Γ.count → ℝ := fun j ↦
    if L.HasRankineHugoniot (Γ.waves j).leftLevel (Γ.waves j).rightLevel (Γ.waves j).speed
    then 0 else |(Γ.waves j).strength|
  have hwave_bd' : ∀ j : Fin Γ.count,
      ‖(Γ.waves j).vectorResidual L‖ ≤ C0 * simpleStr j ^ 3 := fun j ↦ by
    dsimp only [simpleStr]; split_ifs with hrh
    · rw [WaveFront.vectorResidual_apply, jumpResidualVec_eq_zero_of_hasRankineHugoniot hrh,
        map_zero, norm_zero]; exact mul_nonneg hC0_nn (by norm_num)
    · rcases hwaves j with hrh' | ⟨A, hAeq, hAinv, huL, hdom, hR, hS, hcq, hsm, hspd, _⟩
      · exact False.elim (hrh hrh')
      · have hlsq := simpleWave_leastSquares_bounds W huL hdom hS hMr0 hMq0 hMnl0 hLnl0 hLq0
          hcq0 hKA0 hKAinv0 (hMr (Γ.waves j).family) (hMq (Γ.waves j).family)
          (hMnl (Γ.waves j).family) (hLnl (Γ.waves j).family) (hLq (Γ.waves j).family)
          hcq hsm A (hAeq ▸ hA j) hAinv
        by_cases hζ0 : (Γ.waves j).strength = 0
        · rw [WaveFront.vectorResidual_apply,
            show (Γ.waves j).rightLevel = (Γ.waves j).leftLevel by
              rw [hR, hζ0, W.simpleCurve_zero _ _ huL],
            jumpResidualVec_self, map_zero, norm_zero, hζ0, abs_zero, zero_pow (by norm_num),
            mul_zero]
        · rw [show (Γ.waves j).vectorResidual L =
              orthProjComplement (A (L.conserved (W.simpleCurve (Γ.waves j).family
                (Γ.waves j).leftLevel (Γ.waves j).strength) - L.conserved (Γ.waves j).leftLevel))
                (A (L.flux (W.simpleCurve (Γ.waves j).family (Γ.waves j).leftLevel
                  (Γ.waves j).strength) - L.flux (Γ.waves j).leftLevel)) by
              rw [WaveFront.vectorResidual_apply, jumpResidualVec_def, map_sub, map_smul,
                orthProjComplement_def, hspd hζ0, ← hAeq, hR]; rfl]
          exact hlsq.2.2.2.1 hζ0
  have hstr_le : ∀ j ∈ (Finset.univ : Finset (Fin Γ.count)), |simpleStr j| ≤ eps ^ es :=
    fun j _ ↦ by
      dsimp only [simpleStr]; split_ifs with hrh
      · simpa only [abs_zero] using Real.rpow_nonneg heps0 es
      · rcases hwaves j with hrh' | ⟨_, _, _, _, _, _, _, _, _, _, hstr⟩
        · exact False.elim (hrh hrh')
        · rwa [abs_abs]
  have hsimple_le_var : ∑ j : Fin Γ.count, simpleStr j ≤ Γ.variation := by
    rw [WaveSequence.variation_def]; exact Finset.sum_le_sum fun j _ ↦ by
      dsimp only [simpleStr]; split_ifs <;> [exact abs_nonneg _; exact le_rfl]
  have hcube_sum : ∑ j : Fin Γ.count, simpleStr j ^ 3 ≤ (eps ^ es) ^ 2 * Γ.variation := by
    have h1 := sum_abs_cube_le_sq_mul_sum Finset.univ hstr_le
    have hnn : ∀ j, 0 ≤ simpleStr j := fun j ↦ by
      dsimp only [simpleStr]; split_ifs <;> [exact le_rfl; exact abs_nonneg _]
    simp_rw [abs_of_nonneg (hnn _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hsimple_le_var (sq_nonneg _))
  have hrpow_sq : (eps ^ es) ^ 2 = eps ^ (2 * es) := by
    rw [← Real.rpow_natCast (eps ^ es) 2, ← Real.rpow_mul heps0]; norm_num [mul_comm]
  calc (Γ.residual L t).variation.real Set.univ
      ≤ ∑ j : Fin Γ.count, ‖(Γ.waves j).vectorResidual L‖ := Γ.residual_variation_le L t
    _ ≤ C0 * ∑ j : Fin Γ.count, simpleStr j ^ 3 :=
        (Finset.sum_le_sum fun j _ ↦ hwave_bd' j).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ C0 * ((eps ^ es) ^ 2 * Γ.variation) := mul_le_mul_of_nonneg_left hcube_sum hC0_nn
    _ = C0 * Γ.variation * eps ^ (2 * es) := by rw [hrpow_sq]; ring

private lemma sum_abs_finset_le_sqrt {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ∑ i ∈ s, |a i| ≤ Real.sqrt s.card * Real.sqrt (∑ i ∈ s, (a i) ^ 2) := by
  let e := s.equivFin
  have h1 : ∀ f : ι → ℝ, ∑ i ∈ s, f i = ∑ k : Fin s.card, f (e.symm k) := fun f ↦ by
    rw [← Finset.sum_attach s f]
    exact Fintype.sum_equiv e (fun x ↦ f x.1) (fun k ↦ f (e.symm k)) fun x ↦ by simp [e]
  rw [h1 (fun i ↦ |a i|), h1 (fun i ↦ (a i) ^ 2)]
  exact sum_abs_le_sqrt_mul_norm (fun k : Fin s.card ↦ a (e.symm k))

/-- **Carrier-group vector residual bound (`lem:RG`, `\eqref{residG}`)**: for a wave sequence
$\Gamma$ partitioned by a carrier assignment $j \mapsto b_j$ where each passenger moves at its
carrier's speed, unbalanced composites move at their base speed `sBase b`, and balanced composites
move at a least-squares minimizing speed, summing the combined group residual norms over all base
waves yields $\sum_{b} \lVert \sum_{b_j = b} R_j \rVert \le \mathcal{V}(\Gamma) (K_s
\varepsilon^{2 e_s} + K_p Q) + K_{hp} W_H(\Gamma, \varepsilon)$ with $K_p = N K_{\mathrm{pass}}$
and $K_{hp} = \sqrt{N} K_{\mathrm{pass}}$. -/
theorem waveSequence_group_vectorResidual_bound (L : ConservationLaw N) (Γ : WaveSequence N)
    (carrier : Fin Γ.count → Fin Γ.count) (sBase : Fin Γ.count → ℝ)
    {eps es Q Ks Kpass : ℝ} (hQ0 : 0 ≤ Q) (hKs0 : 0 ≤ Ks) (hKpass0 : 0 ≤ Kpass)
    (heps_pow0 : 0 ≤ eps ^ (2 * es))
    (hca : IsCarrierAssignment eps (fun j ↦ (Γ.waves j).strength) carrier)
    (hfam_inj : ∀ j₁ j₂ : Fin Γ.count, carrier j₁ = carrier j₂ →
      (Γ.waves j₁).family = (Γ.waves j₂).family → j₁ = j₂)
    (hspd_eq : ∀ j : Fin Γ.count, (Γ.waves j).speed = (Γ.waves (carrier j)).speed)
    (hbase_bd : ∀ b : Fin Γ.count, carrier b = b →
      ‖(Γ.waves b).precond (jumpResidualVec L.conserved L.flux
        (Γ.waves b).leftLevel (Γ.waves b).rightLevel (sBase b))‖ ≤
        Ks * |(Γ.waves b).strength| * eps ^ (2 * es))
    (hpass_bd : ∀ j : Fin Γ.count, carrier j ≠ j →
      ‖(Γ.waves j).precond (jumpResidualVec L.conserved L.flux
        (Γ.waves j).leftLevel (Γ.waves j).rightLevel (sBase (carrier j)))‖ ≤
        Kpass * |(Γ.waves j).strength|)
    (hunbal_spd : ∀ b : Fin Γ.count,
      IsUnbalancedComposite Q (fun i ↦ (Γ.waves i).strength) carrier b →
        (Γ.waves b).speed = sBase b)
    (hbal_lsq : ∀ b : Fin Γ.count,
      IsBalancedComposite Q (fun i ↦ (Γ.waves i).strength) carrier b → ∀ s : ℝ,
        ‖∑ j ∈ Finset.univ.filter (fun j : Fin Γ.count ↦ carrier j = b),
          (Γ.waves j).precond (jumpResidualVec L.conserved L.flux
            (Γ.waves j).leftLevel (Γ.waves j).rightLevel (Γ.waves b).speed)‖ ≤
        ‖∑ j ∈ Finset.univ.filter (fun j : Fin Γ.count ↦ carrier j = b),
          (Γ.waves j).precond (jumpResidualVec L.conserved L.flux
            (Γ.waves j).leftLevel (Γ.waves j).rightLevel s)‖) :
    let ζ : Fin Γ.count → ℝ := fun j ↦ (Γ.waves j).strength
    let Kp := (N : ℝ) * Kpass
    let Khp := Real.sqrt N * Kpass
    ∑ b ∈ Finset.univ.filter (fun b : Fin Γ.count ↦ carrier b = b),
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin Γ.count ↦ carrier j = b),
        (Γ.waves j).vectorResidual L‖ ≤
      Γ.variation * (Ks * eps ^ (2 * es) + Kp * Q) + Khp * heavyPassengerWeight Q ζ carrier := by
  classical
  intro ζ Kp Khp
  have hca_idem : ∀ j, carrier (carrier j) = carrier j :=
    ((isCarrierAssignment_iff _ _ _).mp hca).2.1
  let B := Finset.univ.filter fun b : Fin Γ.count ↦ carrier b = b
  let BH := Finset.univ.filter fun b : Fin Γ.count ↦
    ∃ h : Fin Γ.count, carrier h = b ∧ IsHeavyPassenger Q ζ carrier h
  have hBH_sub : BH ⊆ B := fun b hb ↦ by
    obtain ⟨h, hhb, _⟩ := (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhb ▸ hca_idem h⟩
  have hfib_card : ∀ b : Fin Γ.count,
      ((Finset.univ.filter fun j : Fin Γ.count ↦ carrier j = b).card : ℝ) ≤ N := fun b ↦ by
    have hinj : Set.InjOn (fun j : Fin Γ.count ↦ (Γ.waves j).family)
        (Finset.univ.filter fun j : Fin Γ.count ↦ carrier j = b) := fun j₁ hj₁ j₂ hj₂ hfam ↦
      hfam_inj j₁ j₂ ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm) hfam
    have hc := Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj
    simp only [Finset.card_univ, Fintype.card_fin] at hc; exact_mod_cast hc
  have hgrp_bd : ∀ b ∈ B,
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin Γ.count ↦ carrier j = b),
        (Γ.waves j).vectorResidual L‖ ≤
      |ζ b| * (Ks * eps ^ (2 * es) + Kp * Q) +
        if b ∈ BH then Khp * Real.sqrt (∑ h ∈ Finset.univ.filter (fun h : Fin Γ.count ↦
          carrier h = b ∧ IsHeavyPassenger Q ζ carrier h), (ζ h) ^ 2) else 0 := fun b hb ↦ by
    have hbB : carrier b = b := (Finset.mem_filter.mp hb).2
    let fib_b := Finset.univ.filter fun j : Fin Γ.count ↦ carrier j = b
    let fibP := fib_b.erase b
    let fibH := Finset.univ.filter fun h : Fin Γ.count ↦
      carrier h = b ∧ IsHeavyPassenger Q ζ carrier h
    let fibL := fibP.filter fun j : Fin Γ.count ↦ ¬ IsHeavyPassenger Q ζ carrier j
    let resAt : Fin Γ.count → ℝ → EuclideanSpace ℝ (Fin N) := fun j s ↦
      (Γ.waves j).precond (jumpResidualVec L.conserved L.flux
        (Γ.waves j).leftLevel (Γ.waves j).rightLevel s)
    have hlsq_le : ‖∑ j ∈ fib_b, (Γ.waves j).vectorResidual L‖ ≤
        ‖∑ j ∈ fib_b, resAt j (sBase b)‖ := by
      rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [WaveFront.vectorResidual_apply, hspd_eq j, (Finset.mem_filter.mp hj).2]]
      rcases (balanced_or_unbalanced_of_carrier hca hbB).1 with hbal | hunbal
      · exact hbal_lsq b hbal (sBase b)
      · rw [hunbal_spd b hunbal]
    have hfibH_eq : fibH = fibP.filter fun j ↦ IsHeavyPassenger Q ζ carrier j := by
      ext j; simp only [fibH, fibP, fib_b, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun hjb ↦
          ((isHeavyPassenger_iff Q ζ carrier j).mp h2).1 (hjb ▸ h1), h1⟩, h2⟩,
        fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
    have htri : ‖∑ j ∈ fib_b, resAt j (sBase b)‖ ≤
        ‖resAt b (sBase b)‖ + (∑ j ∈ fibL, ‖resAt j (sBase b)‖) +
          ∑ h ∈ fibH, ‖resAt h (sBase b)‖ := by
      refine (norm_sum_le fib_b _).trans_eq ?_
      rw [← Finset.add_sum_erase fib_b (fun j ↦ ‖resAt j (sBase b)‖)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbB⟩), hfibH_eq,
        ← Finset.sum_filter_not_add_sum_filter fibP (fun j ↦ IsHeavyPassenger Q ζ carrier j),
        add_assoc]
    have hlight : ∑ j ∈ fibL, ‖resAt j (sBase b)‖ ≤ |ζ b| * (Kp * Q) := by
      have hcard_le : (fibL.card : ℝ) ≤ N := (Nat.cast_le.mpr (Finset.card_le_card
        ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)))).trans (hfib_card b)
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
        ((by rw [Finset.sum_const, nsmul_eq_mul] :
          (∑ _ ∈ fibL, Kpass * (Q * |ζ b|)) = (fibL.card : ℝ) * (Kpass * (Q * |ζ b|))).trans_le <|
          (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans_eq (by dsimp [Kp]; ring))
      have hjP := (Finset.mem_filter.mp hj).1
      have hjb : carrier j = b := (Finset.mem_filter.mp (Finset.mem_erase.mp hjP).2).2
      have hcj_ne : carrier j ≠ j := by rw [hjb]; exact (Finset.mem_erase.mp hjP).1.symm
      have hle_q : |ζ j| ≤ Q * |ζ b| := (light_or_heavy_of_passenger hca hcj_ne).elim
        (fun hlp ↦ by simpa [hjb] using ((isLightPassenger_iff Q ζ carrier j).mp hlp).2)
        fun hhp ↦ False.elim ((Finset.mem_filter.mp hj).2 hhp)
      have hp := hpass_bd j hcj_ne; rw [hjb] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left hle_q hKpass0)
    have hheavy : ∑ h ∈ fibH, ‖resAt h (sBase b)‖ ≤
        if b ∈ BH then Khp * Real.sqrt (∑ h ∈ fibH, (ζ h) ^ 2) else 0 := by
      split_ifs with hbH
      · have hsum_le : ∑ h ∈ fibH, ‖resAt h (sBase b)‖ ≤ Kpass * ∑ h ∈ fibH, |ζ h| := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h hh ↦ ?_
          have hp := hpass_bd h ((isHeavyPassenger_iff Q ζ carrier h).mp
            (Finset.mem_filter.mp hh).2.2).1
          rwa [(Finset.mem_filter.mp hh).2.1] at hp
        have hcard_le : (fibH.card : ℝ) ≤ N := (Nat.cast_le.mpr (Finset.card_le_card
          (hfibH_eq ▸ (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)))).trans
          (hfib_card b)
        calc ∑ h ∈ fibH, ‖resAt h (sBase b)‖ ≤ Kpass * ∑ h ∈ fibH, |ζ h| := hsum_le
          _ ≤ Kpass * (Real.sqrt fibH.card * Real.sqrt (∑ h ∈ fibH, (ζ h) ^ 2)) :=
              mul_le_mul_of_nonneg_left (sum_abs_finset_le_sqrt fibH ζ) hKpass0
          _ ≤ Kpass * (Real.sqrt N * Real.sqrt (∑ h ∈ fibH, (ζ h) ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcard_le) (Real.sqrt_nonneg _))
                hKpass0
          _ = Khp * Real.sqrt (∑ h ∈ fibH, (ζ h) ^ 2) := by dsimp [Khp]; ring
      · have hempty : fibH = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun h hh ↦
          hbH (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h, (Finset.mem_filter.mp hh).2⟩)
        simp [hempty]
    have := hlsq_le.trans htri; have := hbase_bd b hbB; linarith
  have hB_var : (∑ b ∈ B, |ζ b|) ≤ Γ.variation := by
    rw [WaveSequence.variation_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have hBH_sum : (∑ b ∈ B, if b ∈ BH then Khp * Real.sqrt (∑ h ∈ Finset.univ.filter
        (fun h : Fin Γ.count ↦ carrier h = b ∧ IsHeavyPassenger Q ζ carrier h), (ζ h) ^ 2) else 0) =
      Khp * heavyPassengerWeight Q ζ carrier := by
    rw [← Finset.sum_filter, show B.filter (fun b ↦ b ∈ BH) = BH from
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hBH_sub),
      heavyPassengerWeight_def, Finset.mul_sum]
  calc ∑ b ∈ B, ‖∑ j ∈ Finset.univ.filter (fun j : Fin Γ.count ↦ carrier j = b),
          (Γ.waves j).vectorResidual L‖
      ≤ ∑ b ∈ B, (|ζ b| * (Ks * eps ^ (2 * es) + Kp * Q) + if b ∈ BH then
          Khp * Real.sqrt (∑ h ∈ Finset.univ.filter (fun h : Fin Γ.count ↦
            carrier h = b ∧ IsHeavyPassenger Q ζ carrier h), (ζ h) ^ 2) else 0) :=
        Finset.sum_le_sum hgrp_bd
    _ = (∑ b ∈ B, |ζ b|) * (Ks * eps ^ (2 * es) + Kp * Q) +
          Khp * heavyPassengerWeight Q ζ carrier := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hBH_sum]
    _ ≤ Γ.variation * (Ks * eps ^ (2 * es) + Kp * Q) + Khp * heavyPassengerWeight Q ζ carrier :=
        add_le_add (mul_le_mul_of_nonneg_right hB_var (by dsimp [Kp]; positivity)) le_rfl

private lemma sum_vectorMeasure_dirac {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (a : ℝ) (v : ι → E) :
    (∑ j ∈ s, VectorMeasure.dirac a (v j)) = VectorMeasure.dirac a (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ih]
    ext A hA; by_cases ha : a ∈ A <;>
      simp [VectorMeasure.dirac_apply_of_mem, VectorMeasure.dirac_apply_of_notMem, hA, ha]

/-- **Wave-sequence residual estimate (`lem:RG`, `\eqref{residG}`)**: for a wave sequence $\Gamma$
partitioned via a carrier assignment $j \mapsto b_j$ whose passengers are co-located with and
propagate at the speed of their carrier, with unbalanced composites using their base speed and
balanced composites using a least-squares minimizing speed,
$\lVert \mathcal{R}(\Gamma)(t) \rVert_M \le \mathcal{V}(\Gamma) (K_s \varepsilon^{2 e_s} +
K_p Q(\varepsilon)) + K_{hp} W_H(\Gamma, \varepsilon)$. -/
theorem waveSequence_residual_bound (L : ConservationLaw N) (Γ : WaveSequence N)
    (carrier : Fin Γ.count → Fin Γ.count) (sBase : Fin Γ.count → ℝ)
    {eps es Q Ks Kpass t : ℝ} (hQ0 : 0 ≤ Q) (hKs0 : 0 ≤ Ks) (hKpass0 : 0 ≤ Kpass)
    (heps_pow0 : 0 ≤ eps ^ (2 * es))
    (hca : IsCarrierAssignment eps (fun j ↦ (Γ.waves j).strength) carrier)
    (hfam_inj : ∀ j₁ j₂ : Fin Γ.count, carrier j₁ = carrier j₂ →
      (Γ.waves j₁).family = (Γ.waves j₂).family → j₁ = j₂)
    (hspd_eq : ∀ j : Fin Γ.count, (Γ.waves j).speed = (Γ.waves (carrier j)).speed)
    (hpos_eq : ∀ j : Fin Γ.count, (Γ.waves j).pos t = (Γ.waves (carrier j)).pos t)
    (hbase_bd : ∀ b : Fin Γ.count, carrier b = b →
      ‖(Γ.waves b).precond (jumpResidualVec L.conserved L.flux
        (Γ.waves b).leftLevel (Γ.waves b).rightLevel (sBase b))‖ ≤
        Ks * |(Γ.waves b).strength| * eps ^ (2 * es))
    (hpass_bd : ∀ j : Fin Γ.count, carrier j ≠ j →
      ‖(Γ.waves j).precond (jumpResidualVec L.conserved L.flux
        (Γ.waves j).leftLevel (Γ.waves j).rightLevel (sBase (carrier j)))‖ ≤
        Kpass * |(Γ.waves j).strength|)
    (hunbal_spd : ∀ b : Fin Γ.count,
      IsUnbalancedComposite Q (fun i ↦ (Γ.waves i).strength) carrier b →
        (Γ.waves b).speed = sBase b)
    (hbal_lsq : ∀ b : Fin Γ.count,
      IsBalancedComposite Q (fun i ↦ (Γ.waves i).strength) carrier b → ∀ s : ℝ,
        ‖∑ j ∈ Finset.univ.filter (fun j : Fin Γ.count ↦ carrier j = b),
          (Γ.waves j).precond (jumpResidualVec L.conserved L.flux
            (Γ.waves j).leftLevel (Γ.waves j).rightLevel (Γ.waves b).speed)‖ ≤
        ‖∑ j ∈ Finset.univ.filter (fun j : Fin Γ.count ↦ carrier j = b),
          (Γ.waves j).precond (jumpResidualVec L.conserved L.flux
            (Γ.waves j).leftLevel (Γ.waves j).rightLevel s)‖) :
    let ζ : Fin Γ.count → ℝ := fun j ↦ (Γ.waves j).strength
    let Kp := (N : ℝ) * Kpass
    let Khp := Real.sqrt N * Kpass
    (Γ.residual L t).variation.real Set.univ ≤
      Γ.variation * (Ks * eps ^ (2 * es) + Kp * Q) + Khp * heavyPassengerWeight Q ζ carrier := by
  classical
  have hca_idem : ∀ j, carrier (carrier j) = carrier j :=
    ((isCarrierAssignment_iff _ _ _).mp hca).2.1
  let B := Finset.univ.filter fun b : Fin Γ.count ↦ carrier b = b
  let mass : Fin Γ.count → EuclideanSpace ℝ (Fin N) := fun b ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin Γ.count ↦ carrier j = b), (Γ.waves j).vectorResidual L
  have hres_eq : Γ.residual L t = ∑ b ∈ B, VectorMeasure.dirac ((Γ.waves b).pos t) (mass b) := by
    rw [WaveSequence.residual_def, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := B)
      (g := carrier) (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca_idem j⟩)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hpos_eq j, (Finset.mem_filter.mp hj).2],
      sum_vectorMeasure_dirac]
  have hvar_le : (Γ.residual L t).variation.real Set.univ ≤ ∑ b ∈ B, ‖mass b‖ := by
    let e := B.equivFin
    have hsum_e : ∑ b ∈ B, VectorMeasure.dirac ((Γ.waves b).pos t) (mass b) =
        ∑ k : Fin B.card, VectorMeasure.dirac ((Γ.waves (e.symm k).1).pos t)
          (mass (e.symm k).1) := by
      rw [← Finset.sum_attach B]; exact Fintype.sum_equiv e _ _ fun x ↦ by simp [e]
    have hnorm_e : ∑ b ∈ B, ‖mass b‖ = ∑ k : Fin B.card, ‖mass (e.symm k).1‖ := by
      rw [← Finset.sum_attach B]; exact Fintype.sum_equiv e _ _ fun x ↦ by simp [e]
    have hle := variation_sum_dirac_le (fun k : Fin B.card ↦ (Γ.waves (e.symm k).1).pos t)
      (fun k : Fin B.card ↦ mass (e.symm k).1)
    have hfin : (∑ k : Fin B.card, ‖mass (e.symm k).1‖ₑ) ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun k _ ↦ eNorm_lt_top (x := mass (e.symm k).1)).ne
    rw [Measure.real_def, hres_eq, hsum_e, hnorm_e]
    exact (ENNReal.toReal_mono hfin hle).trans_eq
      ((ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top).trans
        (Finset.sum_congr rfl fun _ _ ↦ toReal_eNorm _))
  exact hvar_le.trans (waveSequence_group_vectorResidual_bound L Γ carrier sBase hQ0 hKs0 hKpass0
    heps_pow0 hca hfam_inj hspd_eq hbase_bd hpass_bd hunbal_spd hbal_lsq)

/-- **Non-vacuity witness for `waveSequence_residual_bound`**: on the $2 \times 2$ diagonal
conservation law with characteristic speeds $(-1, 1)$, for every $\varepsilon > 0$, $e_s \in
\mathbb{R}$, and $t \in \mathbb{R}$, there is a genuine two-front balanced composite wave
(carrier `0`, heavy passenger `1`, strengths $\varepsilon / 2$, least-squares speed $0$, $Q = 1/2$,
$K_{\mathrm{pass}} = 2$, $K_{hp} = 2\sqrt{2} > 0$) satisfying every hypothesis of
`waveSequence_residual_bound` with `IsBalancedComposite` nonempty and strictly positive
`heavyPassengerWeight`. -/
theorem balancedComposite_residual_bound_witness {eps : ℝ} (heps : 0 < eps) (es t : ℝ) :
    let hμ : StrictMono (![-1, 1] : Fin 2 → ℝ) := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i; norm_num
    let L := diagonalConservationLaw (![-1, 1] : Fin 2 → ℝ) hμ
    ∃ (Γ : WaveSequence 2) (carrier : Fin Γ.count → Fin Γ.count) (b : Fin Γ.count),
      IsBalancedComposite (1 / 2 : ℝ) (fun j ↦ (Γ.waves j).strength) carrier b ∧
      0 < heavyPassengerWeight (1 / 2 : ℝ) (fun j ↦ (Γ.waves j).strength) carrier ∧
      (Γ.residual L t).variation.real Set.univ ≤
        Γ.variation * (0 * eps ^ (2 * es) + ((2 : ℕ) : ℝ) * 2 * (1 / 2)) +
          (Real.sqrt 2 * 2) *
            heavyPassengerWeight (1 / 2 : ℝ) (fun j ↦ (Γ.waves j).strength) carrier := by
  classical
  intro hμ L
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let w0 : WaveFront 2 := ⟨eps / 2, 0, 0, (eps / 2) • e0, 0, 0, 0, 0, 0, 0, ⊤, .id ℝ _⟩
  let w1 : WaveFront 2 := ⟨eps / 2, 1, (eps / 2) • e0, (eps / 2) • e0 + (eps / 2) • e1, 0, 0, 0,
    0, 0, 0, ⊤, .id ℝ _⟩
  let Γ : WaveSequence 2 := ⟨2, ![w0, w1]⟩
  let carrier : Fin 2 → Fin 2 := fun _ ↦ 0; let sBase : Fin 2 → ℝ := fun _ ↦ -1
  let ζ : Fin 2 → ℝ := fun j ↦ (Γ.waves j).strength
  have hζ_val : ∀ j : Fin 2, ζ j = eps / 2 := fun j ↦ by fin_cases j <;> rfl
  have hζ_abs : ∀ j : Fin 2, |ζ j| = eps / 2 := fun j ↦ by rw [hζ_val j, abs_of_pos (by positivity)]
  have hcons : ∀ u : EuclideanSpace ℝ (Fin 2), L.conserved u = u := fun u ↦
    congrFun (diagonalConservationLaw_conserved _ hμ) u
  have hflux : ∀ (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      (L.flux u).ofLp i = (![-1, 1] : Fin 2 → ℝ) i * u.ofLp i := fun u i ↦ by
    dsimp only [L]; rw [diagonalConservationLaw_flux]
    exact Matrix.mulVec_diagonal (![-1, 1] : Fin 2 → ℝ) u.ofLp i
  have hres0 : ∀ s : ℝ,
      (w0.precond (jumpResidualVec L.conserved L.flux w0.leftLevel w0.rightLevel s)).ofLp 0 =
        -(1 + s) * (eps / 2) ∧
      (w0.precond (jumpResidualVec L.conserved L.flux w0.leftLevel w0.rightLevel s)).ofLp 1 = 0 :=
    fun s ↦ by
      simp only [w0, e0, ContinuousLinearMap.id_apply, jumpResidualVec_def, hcons, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, hflux, PiLp.zero_apply]
      change (-1 : ℝ) * (eps / 2 * 1) - (-1) * 0 - s * (eps / 2 * 1 - 0) = _ ∧
        (1 : ℝ) * (eps / 2 * 0) - 1 * 0 - s * (eps / 2 * 0 - 0) = 0; constructor <;> ring
  have hres1 : ∀ s : ℝ,
      (w1.precond (jumpResidualVec L.conserved L.flux w1.leftLevel w1.rightLevel s)).ofLp 0 = 0 ∧
      (w1.precond (jumpResidualVec L.conserved L.flux w1.leftLevel w1.rightLevel s)).ofLp 1 =
        (1 - s) * (eps / 2) := fun s ↦ by
      simp only [w1, e0, e1, ContinuousLinearMap.id_apply, jumpResidualVec_def, hcons,
        PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hflux]
      change (-1 : ℝ) * (eps / 2 * 1 + eps / 2 * 0) - (-1) * (eps / 2 * 1) -
          s * (eps / 2 * 1 + eps / 2 * 0 - eps / 2 * 1) = 0 ∧
        (1 : ℝ) * (eps / 2 * 0 + eps / 2 * 1) - 1 * (eps / 2 * 0) -
          s * (eps / 2 * 0 + eps / 2 * 1 - eps / 2 * 0) = _; constructor <;> ring
  have hca : IsCarrierAssignment eps ζ carrier := (isCarrierAssignment_iff _ _ _).mpr
    ⟨fun j ↦ by simp [hζ_abs], fun _ ↦ rfl, fun j hj ↦ by rw [hζ_abs j] at hj; linarith,
      fun j j' hj' hle ↦ by
        fin_cases j <;> fin_cases j' <;> first
          | (solve | simp [carrier] at hj' hle ⊢)
          | (simp only [carrier, Fin.mk_one, Fin.isValue, and_true] at hj' hle ⊢
             rw [hζ_abs 1]; linarith),
      fun j j' _ hlt ↦ by fin_cases j <;> fin_cases j' <;> simp [carrier] at hlt⟩
  have hheavy1 : IsHeavyPassenger (1 / 2 : ℝ) ζ carrier 1 := (isHeavyPassenger_iff _ _ _ _).mpr
    ⟨Fin.zero_ne_one, by simp only [carrier, hζ_abs]; linarith, by simp only [carrier, hζ_abs]; rfl⟩
  have hbal0 : IsBalancedComposite (1 / 2 : ℝ) ζ carrier 0 :=
    (isBalancedComposite_iff _ _ _ _).mpr ⟨rfl, 1, rfl, hheavy1⟩
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  have hW_pos : 0 < heavyPassengerWeight (1 / 2 : ℝ) ζ carrier := by
    rw [heavyPassengerWeight_def]
    have hB_eq : (Finset.univ.filter fun b : Fin 2 ↦
        ∃ h : Fin 2, carrier h = b ∧ IsHeavyPassenger (1 / 2 : ℝ) ζ carrier h) = {0} := by
      ext b; rcases hfin2 b with rfl | rfl
      · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          iff_true] using ⟨(1 : Fin 2), rfl, hheavy1⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.reduceEq, iff_false, not_exists, not_and]; intro h hh _; exact Fin.zero_ne_one hh
    have hH_eq : (Finset.univ.filter fun h : Fin 2 ↦
        carrier h = 0 ∧ IsHeavyPassenger (1 / 2 : ℝ) ζ carrier h) = {1} := by
      ext h; rcases hfin2 h with rfl | rfl
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.reduceEq, iff_false, not_and]
        intro _ hh; exact ((isHeavyPassenger_iff _ _ _ _).mp hh).1 rfl
      · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          iff_true] using ⟨rfl, hheavy1⟩
    rw [hB_eq, Finset.sum_singleton, hH_eq, Finset.sum_singleton, hζ_val 1,
      Real.sqrt_sq (by positivity)]; positivity
  refine ⟨Γ, carrier, 0, hbal0, hW_pos, waveSequence_residual_bound L Γ carrier sBase
    (by norm_num) le_rfl (by norm_num) (Real.rpow_nonneg heps.le _) hca
    (fun j₁ j₂ _ hfam ↦ by fin_cases j₁ <;> fin_cases j₂ <;> simp [Γ, w0, w1] at hfam ⊢)
    (fun j ↦ by fin_cases j <;> rfl)
    (fun j ↦ by rcases hfin2 j with rfl | rfl <;> simp [Γ, w0, w1, carrier, WaveFront.pos_apply])
    (fun b hb ↦ by
      rcases hfin2 b with rfl | rfl
      · have hz : w0.precond (jumpResidualVec L.conserved L.flux w0.leftLevel w0.rightLevel (-1)) =
            0 := by ext i; rcases hfin2 i with rfl | rfl <;>
          [simpa using (hres0 (-1)).1; simpa using (hres0 (-1)).2]
        change ‖w0.precond (jumpResidualVec L.conserved L.flux w0.leftLevel w0.rightLevel (-1))‖ ≤ _
        rw [hz, norm_zero, zero_mul, zero_mul]
      · exact False.elim (Fin.zero_ne_one hb))
    (fun j hj ↦ by
      rcases hfin2 j with rfl | rfl
      · exact absurd rfl hj
      · have hnorm :
            ‖w1.precond (jumpResidualVec L.conserved L.flux w1.leftLevel w1.rightLevel (-1))‖ =
            eps := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, (hres1 (-1)).1, (hres1 (-1)).2]
          simp only [norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs]
          rw [show (1 - (-1 : ℝ)) * (eps / 2) = eps by ring, Real.sqrt_sq heps.le]
        change ‖w1.precond (jumpResidualVec L.conserved L.flux w1.leftLevel w1.rightLevel (-1))‖ ≤
          2 * |ζ 1|
        rw [hnorm, hζ_abs 1]; linarith)
    (fun b hb ↦ by
      rcases hfin2 b with rfl | rfl
      · exact False.elim ((balanced_or_unbalanced_of_carrier hca rfl).2 ⟨hbal0, hb⟩)
      · exact False.elim (Fin.zero_ne_one ((isUnbalancedComposite_iff _ _ _ _).mp hb).1))
    (fun b hb s ↦ by
      rcases hfin2 b with rfl | rfl
      · rw [show (Finset.univ.filter fun j : Fin 2 ↦ carrier j = 0) = Finset.univ by
            ext j; simp [carrier], Fin.sum_univ_two, Fin.sum_univ_two]
        change ‖w0.precond (jumpResidualVec L.conserved L.flux w0.leftLevel w0.rightLevel 0) +
            w1.precond (jumpResidualVec L.conserved L.flux w1.leftLevel w1.rightLevel 0)‖ ≤
          ‖w0.precond (jumpResidualVec L.conserved L.flux w0.leftLevel w0.rightLevel s) +
            w1.precond (jumpResidualVec L.conserved L.flux w1.leftLevel w1.rightLevel s)‖
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [PiLp.add_apply, (hres0 0).1, (hres0 0).2, (hres1 0).1, (hres1 0).2,
          (hres0 s).1, (hres0 s).2, (hres1 s).1, (hres1 s).2, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (s * (eps / 2))]
      · exact False.elim (Fin.zero_ne_one ((isBalancedComposite_iff _ _ _ _).mp hb).1))⟩

end ResidualEstimates

/-! ### 2. Counterexamples to the $BV$-Norm Nemytskii/Convergence Claim (`thm:conv`) -/

section BVNormCounterexamples

/-- **Counterexample 1 to $BV$-norm convergence**: shifting the Heaviside step function by
`eps > 0` converges to `heavisideMidpoint` pointwise a.e. and in $L^1_{\mathrm{loc}}(\mathbb{R})$,
yet `eVariationOn (fun x ↦ heavisideMidpoint (x - eps) - heavisideMidpoint x) Set.univ = 2` for
every `eps > 0`. -/
theorem heavisideShift_bv_norm_gap :
    (∀ x : ℝ, x ≠ 0 →
      Tendsto (fun eps : ℝ ↦ heavisideMidpoint (x - eps)) (𝓝[>] (0 : ℝ))
        (𝓝 (heavisideMidpoint x))) ∧
    (∀ (K : Set ℝ), IsCompact K →
      Tendsto (fun eps : ℝ ↦ ∫ x in K, |heavisideMidpoint (x - eps) - heavisideMidpoint x|)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    ∀ {eps : ℝ}, 0 < eps →
      eVariationOn (fun x ↦ heavisideMidpoint (x - eps) - heavisideMidpoint x) Set.univ = 2 := by
  have hpt : ∀ x : ℝ, x ≠ 0 → Tendsto (fun eps : ℝ ↦ heavisideMidpoint (x - eps))
      (𝓝[>] (0 : ℝ)) (𝓝 (heavisideMidpoint x)) := fun x hx ↦ by
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · exact tendsto_const_nhds.congr' <|
        Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun eps ⟨_, _⟩ ↦ by
          dsimp only; rw [heavisideMidpoint_of_neg hx_neg, heavisideMidpoint_of_neg (by linarith)]
    · exact tendsto_const_nhds.congr' <|
        Filter.eventually_of_mem (Ioo_mem_nhdsGT hx_pos) fun eps ⟨_, heps⟩ ↦ by
          dsimp only; rw [heavisideMidpoint_of_pos (sub_pos.mpr heps),
            heavisideMidpoint_of_pos hx_pos]
  refine ⟨hpt, fun K hK ↦ ?_, fun {eps} heps ↦ ?_⟩
  · have hH_bd : ∀ y : ℝ, |heavisideMidpoint y| ≤ 1 := fun y ↦ by
      rcases lt_trichotomy y 0 with h | rfl | h
      · simp [heavisideMidpoint_of_neg h]
      · norm_num [heavisideMidpoint_zero]
      · simp [heavisideMidpoint_of_pos h]
    have hmeas : ∀ eps : ℝ, AEStronglyMeasurable
        (fun x ↦ |heavisideMidpoint (x - eps) - heavisideMidpoint x|) (volume.restrict K) :=
      fun _ ↦ (continuous_abs.measurable.comp ((monotone_heavisideMidpoint.measurable.comp
        (measurable_id.sub measurable_const)).sub
        monotone_heavisideMidpoint.measurable)).aestronglyMeasurable
    have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (Eventually.of_forall hmeas) (Eventually.of_forall fun eps ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (by linarith [hH_bd (x - eps), hH_bd x]))
      (integrableOn_const hK.measure_lt_top.ne) (ae_restrict_of_ae <| by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
        simpa only [sub_self, abs_zero] using
          ((hpt x hx).sub (tendsto_const_nhds (x := heavisideMidpoint x))).abs)
    rwa [integral_zero] at hlim
  · let uLevel : Fin 3 → ℝ := fun i ↦ if i = 1 then -1 else 0
    let ξ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else eps
    have hξ : StrictMono ξ := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i; simpa [ξ] using heps
    have hfun : (fun x ↦ heavisideMidpoint (x - eps) - heavisideMidpoint x) =
        piecewiseFromLevels uLevel ξ := funext fun x ↦ by
      rw [piecewiseFromLevels_def, Fin.sum_univ_two]; simp [uLevel, ξ]; ring
    rw [hfun, eVariationOn_piecewiseFromLevels uLevel hξ, Fin.sum_univ_two]; simp [uLevel]; norm_num

/-- **Counterexample 2 to $C^2$ Nemytskii $BV$-Lipschitzness**: for $f(u) = u^2$ on $[0, 1]$,
$u(x) = x$ and $v(x) = x + \varepsilon$ ($0 < \varepsilon < 1$) satisfy $V_{[0,1]}(v - u) = 0$ and
$\lVert v - u \rVert_{BV([0,1])} = \varepsilon$, whereas $V_{[0,1]}(f \circ v - f \circ u) =
2\varepsilon > 0$ and $\lVert f \circ v - f \circ u \rVert_{BV([0,1])} = 3\varepsilon +
\varepsilon^2 > 2(1 + \varepsilon)\varepsilon = (\sup_{y \in [0, 1+\varepsilon]} |f'(y)|)
\lVert v - u \rVert_{BV([0,1])}$. -/
theorem quadratic_nemytskii_bv_counterexample {eps : ℝ} (heps : 0 < eps) (heps1 : eps < 1) :
    let f : ℝ → ℝ := fun y ↦ y ^ 2
    let u : ℝ → ℝ := fun x ↦ x
    let v : ℝ → ℝ := fun x ↦ x + eps
    eVariationOn (v - u) (Icc 0 1) = 0 ∧
    (∫ x in (0 : ℝ)..1, |v x - u x|) + (eVariationOn (v - u) (Icc 0 1)).toReal = eps ∧
    eVariationOn (f ∘ v - f ∘ u) (Icc 0 1) = ENNReal.ofReal (2 * eps) ∧
    (∫ x in (0 : ℝ)..1, |(f ∘ v - f ∘ u) x|) +
      (eVariationOn (f ∘ v - f ∘ u) (Icc 0 1)).toReal = 3 * eps + eps ^ 2 ∧
    (2 * (1 + eps)) *
        ((∫ x in (0 : ℝ)..1, |v x - u x|) + (eVariationOn (v - u) (Icc 0 1)).toReal) <
      (∫ x in (0 : ℝ)..1, |(f ∘ v - f ∘ u) x|) +
        (eVariationOn (f ∘ v - f ∘ u) (Icc 0 1)).toReal := by
  intro f u v
  have hvar_vu : eVariationOn (v - u) (Icc 0 1) = 0 := (eVariationOn.constant_on (by
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩; dsimp [v, u]; ring)).le.antisymm bot_le
  have hint_vu : ∫ x in (0 : ℝ)..1, |v x - u x| = eps := by
    simp [show (fun x ↦ |v x - u x|) = fun _ ↦ eps from
      funext fun x ↦ by dsimp [v, u]; rw [add_sub_cancel_left, abs_of_pos heps]]
  have hfv_eq : (f ∘ v - f ∘ u) = fun x ↦ 2 * eps * x + eps ^ 2 := funext fun x ↦ by
    dsimp [f, v, u]; ring
  have hfv_mono : MonotoneOn (f ∘ v - f ∘ u) (Icc 0 1) := by
    rw [hfv_eq]; intro x _ y _ hxy; nlinarith
  have hvar_fv : eVariationOn (f ∘ v - f ∘ u) (Icc 0 1) = ENNReal.ofReal (2 * eps) := by
    rw [← inter_self (Icc (0 : ℝ) 1),
      hfv_mono.eVariationOn_eq (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one),
      hfv_eq]; simp only [mul_zero, zero_add, mul_one]; ring_nf
  have hint_fv : ∫ x in (0 : ℝ)..1, |(f ∘ v - f ∘ u) x| = eps + eps ^ 2 := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ 2 * eps * x + eps ^ 2) fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx; rw [hfv_eq, abs_of_nonneg (by nlinarith [hx.1])],
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ ↦ 2 * eps * x).intervalIntegrable 0 1)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const]; norm_num; ring
  refine ⟨hvar_vu, ?_, hvar_fv, ?_, ?_⟩
  · rw [hint_vu, hvar_vu, ENNReal.toReal_zero, add_zero]
  · rw [hint_fv, hvar_fv, ENNReal.toReal_ofReal (by positivity)]; ring
  · rw [hint_vu, hvar_vu, ENNReal.toReal_zero, add_zero, hint_fv, hvar_fv,
      ENNReal.toReal_ofReal (by positivity)]; nlinarith

end BVNormCounterexamples

/-! ### 3. Compactness and Convergence of the mFT Scheme (`thm:conv`, `cor:main`) -/

section ConvergenceTheorems

variable {N : ℕ}

private lemma compact_lipschitz_of_contDiffOn {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {U K : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {f : EuclideanSpace ℝ (Fin N) → E'} (hf : ContDiffOn ℝ 1 f U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  have hloc : LocallyLipschitzOn K f := fun x hx ↦ by
    obtain ⟨C, t, ht, hlip⟩ :=
      ((hf x (hKU hx)).contDiffAt (hU.mem_nhds (hKU hx))).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩
  obtain ⟨C, hC⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  exact ⟨C, C.2, fun x hx y hy ↦ by
    simpa only [dist_eq_norm, NNReal.coe_mul] using hC.dist_le_mul x hx y hy⟩

private lemma bv_norm_bound {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : BoundedVariationOn g Set.univ) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖g x‖ ≤ C := by
  refine ⟨max (‖g 0‖ + (eVariationOn g Set.univ).toReal) 1, by positivity, fun x ↦ ?_⟩
  have hd := hg.dist_le (mem_univ (0 : ℝ)) (mem_univ x); rw [dist_comm, dist_eq_norm_sub] at hd
  exact (norm_le_norm_add_norm_sub' _ _).trans ((by linarith : _ ≤
    ‖g 0‖ + _).trans (le_max_left _ _))

private lemma bv_of_eVariationOn_le {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {V : ℝ≥0}
    (hf : eVariationOn f Set.univ ≤ V) : BoundedVariationOn f Set.univ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top hf

private lemma integrableOn_norm_sub_Icc {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → E} {V : ℝ≥0} (hf : eVariationOn f Set.univ ≤ V) (hg : eVariationOn g Set.univ ≤ V)
    {C : ℝ} (hf_bd : ∀ x, ‖f x‖ ≤ C) (hg_bd : ∀ x, ‖g x‖ ≤ C) (a b : ℝ) :
    IntegrableOn (fun x ↦ ‖f x - g x‖) (Icc a b) volume := by
  have hlip : LipschitzOnWith (1 : ℝ≥0) (norm : E → ℝ) Set.univ :=
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  have hbv : BoundedVariationOn (fun x ↦ ‖f x - g x‖) Set.univ :=
    ne_top_of_le_ne_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
      ((bv_of_eVariationOn_le hf).sub (bv_of_eVariationOn_le hg)).lt_top).ne
      (hlip.comp_eVariationOn_le (g := f - g) (fun _ _ ↦ mem_univ _))
  exact (integrableOn_const (measure_Icc_lt_top (a := a) (b := b)).ne (C := 2 * C)).mono'
    hbv.stronglyMeasurable.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_norm]; linarith [norm_sub_le (f x) (g x), hf_bd x, hg_bd x])

private lemma integral_norm_sub_triangle_Icc {E : Type*} [NormedAddCommGroup E]
    {f₁ f₂ f₃ f₄ : ℝ → E} {V : ℝ≥0}
    (h1 : eVariationOn f₁ Set.univ ≤ V) (h2 : eVariationOn f₂ Set.univ ≤ V)
    (h3 : eVariationOn f₃ Set.univ ≤ V) (h4 : eVariationOn f₄ Set.univ ≤ V)
    {C : ℝ} (hb1 : ∀ x, ‖f₁ x‖ ≤ C) (hb2 : ∀ x, ‖f₂ x‖ ≤ C)
    (hb3 : ∀ x, ‖f₃ x‖ ≤ C) (hb4 : ∀ x, ‖f₄ x‖ ≤ C) (a b : ℝ) :
    ∫ x in Icc a b, ‖f₁ x - f₄ x‖ ≤
      (∫ x in Icc a b, ‖f₁ x - f₂ x‖) + (∫ x in Icc a b, ‖f₂ x - f₃ x‖) +
        ∫ x in Icc a b, ‖f₃ x - f₄ x‖ := by
  have hi12 := integrableOn_norm_sub_Icc h1 h2 hb1 hb2 a b
  have hi23 := integrableOn_norm_sub_Icc h2 h3 hb2 hb3 a b
  have hi34 := integrableOn_norm_sub_Icc h3 h4 hb3 hb4 a b
  have hle : ∫ x in Icc a b, ‖f₁ x - f₄ x‖ ≤
      ∫ x in Icc a b, (‖f₁ x - f₂ x‖ + ‖f₂ x - f₃ x‖ + ‖f₃ x - f₄ x‖) :=
    integral_mono (integrableOn_norm_sub_Icc h1 h4 hb1 hb4 a b) ((hi12.add hi23).add hi34) fun x ↦
      by linarith [norm_sub_le_norm_sub_add_norm_sub (f₁ x) (f₂ x) (f₄ x),
        norm_sub_le_norm_sub_add_norm_sub (f₂ x) (f₃ x) (f₄ x)]
  have hadd1 := integral_add hi12 hi23; have hadd2 := integral_add (hi12.add hi23) hi34
  dsimp only [Pi.add_apply] at hadd1 hadd2
  exact hle.trans_eq (hadd2.trans (congrArg (· + _) hadd1))

/-- **$L^1_{\mathrm{loc}}$-Lipschitz estimate from Gelfand time derivative**: if `u` has Gelfand
time derivative `u'` on `[0, T]` with uniform total-variation bound `(u' s).variation.real univ ≤
M_U` and each slice `u t` has bounded variation on `ℝ`, then for all `t₁, t₂ ∈ [0, T]` and
`M > 0`, `∫ x in Icc (-M) M, ‖u t₂ x - u t₁ x‖ ≤ M_U * |t₂ - t₁|`. -/
theorem l1Loc_lipschitz_of_hasGelfandTimeDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T M_U : ℝ} {u : ℝ → ℝ → E}
    {u' : ℝ → VectorMeasure ℝ E} (hu' : HasGelfandTimeDeriv u (Icc 0 T) u')
    (hvar : ∀ s ∈ Icc 0 T, (u' s).variation.real Set.univ ≤ M_U)
    (hbv : ∀ t ∈ Icc 0 T, BoundedVariationOn (u t) Set.univ)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) {M : ℝ} (_hM : 0 < M) :
    ∫ x in Icc (-M) M, ‖u t₂ x - u t₁ x‖ ≤ M_U * |t₂ - t₁| := by
  wlog ht12 : t₁ ≤ t₂ with H
  · have hswap := H hu' hvar hbv ht₂ ht₁ _hM (le_of_not_ge ht12)
    rw [abs_sub_comm] at hswap; simpa only [norm_sub_rev] using hswap
  rw [abs_of_nonneg (sub_nonneg.mpr ht12)]
  let g : ℝ → E := fun x ↦ u t₂ x - u t₁ x
  have hg_bv : BoundedVariationOn g Set.univ := (hbv t₂ ht₂).sub (hbv t₁ ht₁)
  have hg_sm : StronglyMeasurable g := hg_bv.stronglyMeasurable
  obtain ⟨Cg, hCg_pos, hCg⟩ := bv_norm_bound hg_bv
  let φ₀ : ℝ → E := (Icc (-M) M).indicator fun x ↦ ‖g x‖⁻¹ • g x
  have hφ₀_sm : StronglyMeasurable φ₀ :=
    (hg_sm.norm.measurable.inv.stronglyMeasurable.smul hg_sm).indicator measurableSet_Icc
  have hφ₀_bd : ∀ x : ℝ, ‖φ₀ x‖ ≤ 1 := fun x ↦ by
    dsimp only [φ₀]; by_cases hx : x ∈ Icc (-M) M
    · rw [indicator_of_mem hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      by_cases hgx : ‖g x‖ = 0 <;> simp [hgx]
    · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one
  have hφ₀_int : Integrable φ₀ volume :=
    ((integrableOn_const (measure_Icc_lt_top (a := -M) (b := M)).ne (C :=
      (1 : ℝ))).integrable_indicator measurableSet_Icc).mono' hφ₀_sm.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        have hbd := hφ₀_bd x; dsimp only [φ₀] at hbd ⊢; by_cases hx : x ∈ Icc (-M) M
        · rw [indicator_of_mem hx] at hbd ⊢
          exact hbd.trans_eq (indicator_of_mem hx (fun _ ↦ (1 : ℝ))).symm
        · rw [indicator_of_notMem hx, norm_zero, indicator_of_notMem hx])
  have hint_eq : ∫ x in Icc (-M) M, ‖g x‖ = ∫ x, ⟪g x, φ₀ x⟫ := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only [φ₀]
    by_cases hx : x ∈ Icc (-M) M
    · rw [indicator_of_mem hx, indicator_of_mem hx, inner_smul_right, real_inner_self_eq_norm_sq]
      by_cases hgx : ‖g x‖ = 0 <;> [simp [hgx]; field_simp [hgx]]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, inner_zero_right]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨ψ, hψ_supp, hψ_l1, hψ_cont, _⟩ :=
    hφ₀_int.exists_hasCompactSupport_integral_sub_le (div_pos hε (by positivity : (0 : ℝ) < 2 * Cg))
  let φ : ℝ → E := fun x ↦ (max 1 ‖ψ x‖)⁻¹ • ψ x
  have hφ_cont : Continuous φ := ((continuous_const.max hψ_cont.norm).inv₀ fun x ↦
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne').smul hψ_cont
  have hφ_supp : HasCompactSupport φ := hψ_supp.smul_left
  have hφ_bd : ∀ x : ℝ, ‖φ x‖ ≤ 1 := fun x ↦ by
    dsimp only [φ]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_left 1 _)))]
    exact inv_mul_le_one_of_le₀ (le_max_right 1 _) (le_trans zero_le_one (le_max_left 1 _))
  have hφ_diff : ∀ x : ℝ, ‖φ₀ x - φ x‖ ≤ 2 * ‖φ₀ x - ψ x‖ := fun x ↦ by
    by_cases hψ1 : ‖ψ x‖ ≤ 1
    · rw [show φ x = ψ x by simp [φ, max_eq_left hψ1]]; linarith [norm_nonneg (φ₀ x - ψ x)]
    · have h1lt : 1 < ‖ψ x‖ := lt_of_not_ge hψ1
      have hproj : ‖ψ x - φ x‖ = ‖ψ x‖ - 1 := by
        rw [show φ x = ‖ψ x‖⁻¹ • ψ x by simp [φ, max_eq_right h1lt.le],
          show ψ x - ‖ψ x‖⁻¹ • ψ x = (1 - ‖ψ x‖⁻¹) • ψ x by rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1lt.le)),
          sub_mul, one_mul, inv_mul_cancel₀ (by positivity)]
      have h2 : ‖ψ x‖ - ‖φ₀ x‖ ≤ ‖φ₀ x - ψ x‖ := norm_sub_rev (ψ x) (φ₀ x) ▸ norm_sub_norm_le _ _
      linarith [norm_sub_le_norm_sub_add_norm_sub (φ₀ x) (ψ x) (φ x), hφ₀_bd x]
  have hint_inner : ∀ {f : ℝ → E}, Integrable f volume → Integrable (fun x ↦ ⟪g x, f x⟫) volume :=
    fun {f} hf ↦ (hf.norm.const_mul Cg).mono' (hg_sm.aestronglyMeasurable.inner hf.1)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hCg x) (norm_nonneg _)))
  have hgφ₀_int := hint_inner hφ₀_int
  have hgφ_int := hint_inner (hφ_cont.integrable_of_hasCompactSupport hφ_supp)
  have happrox : (∫ x, ⟪g x, φ₀ x⟫) - ∫ x, ⟪g x, φ x⟫ ≤ ε := by
    rw [← integral_sub hgφ₀_int hgφ_int]
    calc ∫ x, (⟪g x, φ₀ x⟫ - ⟪g x, φ x⟫) ≤ ∫ x, 2 * Cg * ‖φ₀ x - ψ x‖ :=
          integral_mono (hgφ₀_int.sub hgφ_int)
            (((hφ₀_int.sub (hψ_cont.integrable_of_hasCompactSupport hψ_supp)).norm).const_mul _)
            fun x ↦ by
              rw [← inner_sub_right]
              exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
                ((mul_le_mul (hCg x) (hφ_diff x) (norm_nonneg _) hCg_pos.le).trans_eq (by ring)))
      _ = 2 * Cg * ∫ x, ‖φ₀ x - ψ x‖ := integral_const_mul _ _
      _ ≤ 2 * Cg * (ε / (2 * Cg)) := mul_le_mul_of_nonneg_left hψ_l1 (by positivity)
      _ = ε := by field_simp [hCg_pos.ne']
  have hpair_eq := (hu'.2 φ hφ_cont hφ_supp t₁ ht₁ t₂ ht₂ ht12).2
  have htime_bd : ∫ s in t₁..t₂, measurePair (u' s) φ ≤ M_U * (t₂ - t₁) := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
      (f := fun s ↦ measurePair (u' s) φ) (C := M_U) fun s hs ↦ by
        rw [uIoc_of_le ht12] at hs
        have hsI : s ∈ Icc 0 T := ⟨ht₁.1.trans hs.1.le, hs.2.trans ht₂.2⟩
        have : IsFiniteMeasure (u' s).variation := hu'.isFiniteMeasure_variation hsI
        rw [measurePair_def]
        exact (VectorMeasure.norm_integral_le_of_norm_le_const (μ := u' s) (B := innerSL ℝ)
          (C := 1) (Eventually.of_forall hφ_bd)).trans (by
            calc 1 * ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ * (u' s).variation.real Set.univ
                ≤ 1 * 1 * (u' s).variation.real Set.univ := by gcongr; exact norm_innerSL_le ℝ
              _ ≤ M_U := by simpa using hvar s hsI)
    simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht12)] at hn
    exact (le_abs_self _).trans hn
  rw [hint_eq]; linarith

private noncomputable def localSteklovAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ) (φ : ℝ → E) (x : ℝ) : E := h⁻¹ • ∫ y in x..(x + h), φ y

private lemma contDiff_one_localSteklovAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h : ℝ} {φ : ℝ → E} (hφ : Continuous φ) :
    ContDiff ℝ 1 (localSteklovAvg h φ) := by
  have hd : ∀ x, HasDerivAt (localSteklovAvg h φ) (h⁻¹ • (φ (x + h) - φ x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..(t + h), φ y) (φ (x + h)) x := by
      simpa only [Function.comp_def, id_eq, one_smul] using
        (intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x + h)
          (hφ.intervalIntegrable _ _) hφ.stronglyMeasurable.stronglyMeasurableAtFilter
          hφ.continuousAt).scomp x ((hasDerivAt_id x).add_const h)
    have h2 := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x)
      (hφ.intervalIntegrable _ _) hφ.stronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt
    have heq : ((fun t ↦ ∫ y in (0 : ℝ)..(t + h), φ y) - fun t ↦ ∫ y in (0 : ℝ)..t, φ y) =
        fun t ↦ ∫ y in t..(t + h), φ y := funext fun t ↦ (Pi.sub_apply _ _ t).trans <|
      intervalIntegral.integral_interval_sub_left (hφ.intervalIntegrable _ _)
        (hφ.intervalIntegrable _ _)
    exact (heq ▸ h1.sub h2).const_smul h⁻¹
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  rw [show deriv (localSteklovAvg h φ) = fun x ↦ h⁻¹ • (φ (x + h) - φ x) from
    funext fun x ↦ (hd x).deriv]
  exact continuous_const.smul ((hφ.comp (continuous_id.add continuous_const)).sub hφ)

private lemma hasCompactSupport_localSteklovAvg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) {φ : ℝ → E}
    (hsupp : HasCompactSupport φ) : HasCompactSupport (localSteklovAvg h φ) := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(max R 0 + 1)) (b := max R 0 + 1)) fun x hx ↦ ?_
  by_contra hxK; apply hx
  rw [localSteklovAvg, intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      image_eq_zero_of_notMem_tsupport fun hy' ↦ hxK ⟨?_, ?_⟩, smul_zero]
  · linarith [hy.2, (abs_le.mp (by simpa [Real.dist_eq] using hR hy')).1, le_max_left R 0]
  · linarith [hy.1, (abs_le.mp (by simpa [Real.dist_eq] using hR hy')).2, le_max_left R 0]

private lemma tendstoUniformly_localSteklovAvg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : ℝ → E} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) :
    TendstoUniformly (fun h x ↦ localSteklovAvg h φ x) φ (𝓝[>] (0 : ℝ)) := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (hsupp.uniformContinuous_of_continuous hφ) (ε / 2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with h ⟨hh0, _⟩ x
  rw [dist_comm, dist_eq_norm, localSteklovAvg,
    show φ x = h⁻¹ • ∫ _ in x..(x + h), φ x by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_smul,
        inv_mul_cancel₀ hh0.ne', one_smul],
    ← smul_sub, ← intervalIntegral.integral_sub (hφ.intervalIntegrable _ _)
      intervalIntegrable_const, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh0.le)]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + h) (C := ε / 2)
    fun y hy ↦ by
      rw [uIoc_of_le (by linarith)] at hy
      exact (dist_eq_norm (φ y) (φ x) ▸ huc (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]; linarith [hy.2])).le
  rw [add_sub_cancel_left, abs_of_pos hh0] at hbd
  calc h⁻¹ * ‖∫ y in x..(x + h), (φ y - φ x)‖ ≤ h⁻¹ * (ε / 2 * h) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hh0.le)
    _ = ε / 2 := by field_simp [hh0.ne']
    _ < ε := by linarith

private lemma integrable_flux_inner_deriv (L : ConservationLaw N)
    {K : Set (EuclideanSpace ℝ (Fin N))} (_hK : IsCompact K) (_hKL : K ⊆ L.domain)
    {BLf : ℝ} (hBLf0 : 0 ≤ BLf) (hBLf : ∀ x ∈ K, ∀ y ∈ K, ‖L.flux x - L.flux y‖ ≤ BLf * ‖x - y‖)
    {V : ℝ≥0} {u : ℝ → EuclideanSpace ℝ (Fin N)} (huK : ∀ x, u x ∈ K)
    (huV : eVariationOn u Set.univ ≤ V) {ψ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hψ : ContDiff ℝ 1 ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun x ↦ ⟪L.flux (u x), deriv ψ x⟫) volume := by
  have hlip_f : LipschitzOnWith ⟨BLf, hBLf0⟩ L.flux K :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hBLf x hx y hy
  have hbv : BoundedVariationOn (L.flux ∘ u) Set.univ := bv_of_eVariationOn_le
    ((hlip_f.comp_eVariationOn_le (fun x _ ↦ huK x)).trans (mul_le_mul_of_nonneg_left huV bot_le))
  obtain ⟨Cf, _, hCf⟩ := bv_norm_bound hbv
  exact (((hψ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcψ.deriv).norm.const_mul
    Cf).mono' (hbv.stronglyMeasurable.aestronglyMeasurable.inner
      (hψ.continuous_deriv le_rfl).aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hCf x) (norm_nonneg _)))

private lemma abs_integral_flux_sub_le (L : ConservationLaw N)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKL : K ⊆ L.domain)
    {BLf : ℝ} (hBLf0 : 0 ≤ BLf) (hBLf : ∀ x ∈ K, ∀ y ∈ K, ‖L.flux x - L.flux y‖ ≤ BLf * ‖x - y‖)
    {V : ℝ≥0} {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu₁K : ∀ x, u₁ x ∈ K) (hu₂K : ∀ x, u₂ x ∈ K)
    (hu₁V : eVariationOn u₁ Set.univ ≤ V) (hu₂V : eVariationOn u₂ Set.univ ≤ V)
    {uK : ℝ} (huK_bd : ∀ x ∈ K, ‖x‖ ≤ uK)
    {ψ : ℝ → EuclideanSpace ℝ (Fin N)} (hψ : ContDiff ℝ 1 ψ) (hcψ : HasCompactSupport ψ)
    {M Md : ℝ} (hsupp_Icc : ∀ x : ℝ, x ∉ Icc (-M) M → deriv ψ x = 0)
    (hMd : ∀ x : ℝ, ‖deriv ψ x‖ ≤ Md) :
    |(∫ x, ⟪L.flux (u₁ x), deriv ψ x⟫) - ∫ x, ⟪L.flux (u₂ x), deriv ψ x⟫| ≤
      (BLf * Md) * ∫ x in Icc (-M) M, ‖u₁ x - u₂ x‖ := by
  have hint1 := integrable_flux_inner_deriv L hK hKL hBLf0 hBLf hu₁K hu₁V hψ hcψ
  have hint2 := integrable_flux_inner_deriv L hK hKL hBLf0 hBLf hu₂K hu₂V hψ hcψ
  have hIcc_int : Integrable (fun x ↦ (Icc (-M) M).indicator
      (fun y ↦ (BLf * Md) * ‖u₁ y - u₂ y‖) x) volume :=
    IntegrableOn.integrable_indicator
      ((integrableOn_norm_sub_Icc hu₁V hu₂V (fun x ↦ (huK_bd _ (hu₁K x)).trans (le_max_left _ 0))
        (fun x ↦ (huK_bd _ (hu₂K x)).trans (le_max_left _ 0)) (-M) M).const_mul (BLf * Md))
      measurableSet_Icc
  rw [← integral_sub hint1 hint2]
  refine (norm_integral_le_integral_norm _).trans <|
    (integral_mono (hint1.sub hint2).norm hIcc_int fun x ↦ ?_).trans_eq
      (by rw [integral_indicator measurableSet_Icc, integral_const_mul])
  rw [Pi.sub_apply, Real.norm_eq_abs, ← inner_sub_left]
  by_cases hx : x ∈ Icc (-M) M
  · rw [indicator_of_mem hx]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hBLf _ (hu₁K x) _ (hu₂K x)) (hMd x) (norm_nonneg _)
        (mul_nonneg hBLf0 (norm_nonneg _))).trans_eq (by ring))
  · rw [indicator_of_notMem hx, hsupp_Icc x hx, inner_zero_right, abs_zero]

private lemma continuousOn_integral_flux_deriv (L : ConservationLaw N)
    {T : ℝ} {u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKL : K ⊆ L.domain)
    {BLf : ℝ} (hBLf0 : 0 ≤ BLf) (hBLf : ∀ x ∈ K, ∀ y ∈ K, ‖L.flux x - L.flux y‖ ≤ BLf * ‖x - y‖)
    {uK : ℝ} (huK_bd : ∀ x ∈ K, ‖x‖ ≤ uK)
    (huK : ∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x ∈ K)
    {V : ℝ≥0} (hVu : ∀ t ∈ Icc 0 T, eVariationOn (u t) Set.univ ≤ V)
    (hu_cont : ∀ M : ℝ, 0 < M → ∀ η > 0, ∃ δ > 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      |t₁ - t₂| < δ → ∫ x in Icc (-M) M, ‖u t₁ x - u t₂ x‖ ≤ η)
    {ψ : ℝ → EuclideanSpace ℝ (Fin N)} (hψ : ContDiff ℝ 1 ψ) (hcψ : HasCompactSupport ψ) :
    ContinuousOn (fun s ↦ ∫ x, ⟪L.flux (u s x), deriv ψ x⟫) (Icc 0 T) := by
  obtain ⟨R₀, hR₀⟩ := hcψ.deriv.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R₀ 1
  have hsupp_Icc : ∀ x : ℝ, x ∉ Icc (-M) M → deriv ψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hx' ↦ hx <| by
      have h1 := abs_le.mp (by simpa [Real.dist_eq] using hR₀ hx')
      exact ⟨by linarith [h1.1, le_max_left R₀ 1], by linarith [h1.2, le_max_left R₀ 1]⟩
  obtain ⟨Md, hMd⟩ := (hψ.continuous_deriv le_rfl).bounded_above_of_compact_support hcψ.deriv
  have hMd0 : 0 ≤ Md := (norm_nonneg _).trans (hMd 0)
  rw [Metric.continuousOn_iff]; intro s₁ hs₁ ε hε
  obtain ⟨δ, hδ, hL1⟩ :=
    hu_cont M (by positivity) (ε / (BLf * Md + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun s₂ hs₂ hs12 ↦ ?_⟩; rw [Real.dist_eq] at hs12 ⊢
  have hle := (abs_integral_flux_sub_le L hK hKL hBLf0 hBLf (huK s₂ hs₂) (huK s₁ hs₁)
    (hVu s₂ hs₂) (hVu s₁ hs₁) huK_bd hψ hcψ hsupp_Icc hMd).trans
    (mul_le_mul_of_nonneg_left (hL1 s₂ hs₂ s₁ hs₁ hs12) (mul_nonneg hBLf0 hMd0))
  exact hle.trans_lt <| (by ring : (BLf * Md) * (ε / (BLf * Md + 1)) =
    ε * ((BLf * Md) / (BLf * Md + 1))) ▸
    mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).mpr (lt_add_one _))

/-- Continuity on `[0, T]` of `s ↦ fluxDerivPair (L.flux ∘ u s) φ` under uniform spatial $BV$
bounds and $L^1_{\mathrm{loc}}$ time continuity of `u`. -/
theorem continuousOn_fluxDerivPair_of_l1Loc_cont (L : ConservationLaw N)
    {T : ℝ} {u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKL : K ⊆ L.domain)
    (huK : ∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x ∈ K)
    {V : ℝ≥0} (hVu : ∀ t ∈ Icc 0 T, eVariationOn (u t) Set.univ ≤ V)
    (hu_cont : ∀ M : ℝ, 0 < M → ∀ η > 0, ∃ δ > 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      |t₁ - t₂| < δ → ∫ x in Icc (-M) M, ‖u t₁ x - u t₂ x‖ ≤ η)
    {φ : ℝ → EuclideanSpace ℝ (Fin N)} (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    ContinuousOn (fun s ↦ fluxDerivPair (L.flux ∘ u s) φ) (Icc 0 T) := by
  obtain ⟨uK, huK_bd⟩ := hK.isBounded.exists_norm_le
  obtain ⟨BLf, hBLf0, hBLf⟩ :=
    compact_lipschitz_of_contDiffOn L.isOpen_domain hK hKL (L.contDiffOn_flux.of_le (by norm_num))
  let bf : ℝ≥0 := ⟨BLf, hBLf0⟩; let Vf : ℝ≥0 := bf * V
  have hlip_f : LipschitzOnWith bf L.flux K := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hBLf x hx y hy
  have hVf : ∀ s ∈ Icc 0 T, eVariationOn (L.flux ∘ u s) Set.univ ≤ (Vf : ℝ≥0∞) := fun s hs ↦ by
    dsimp only [Vf]; rw [ENNReal.coe_mul]
    exact (hlip_f.comp_eVariationOn_le (fun x _ ↦ huK s hs x)).trans
      (mul_le_mul_of_nonneg_left (hVu s hs) bot_le)
  have hc1_cont : ∀ ψ : ℝ → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ContinuousOn (fun s ↦ fluxDerivPair (L.flux ∘ u s) ψ) (Icc 0 T) := fun ψ hψ hcψ ↦
    ContinuousOn.congr (ContinuousOn.neg (continuousOn_integral_flux_deriv L hK hKL hBLf0 hBLf
      huK_bd huK hVu hu_cont hψ hcψ)) fun s hs ↦ by
      have hbv := bv_of_eVariationOn_le (hVf s hs)
      rw [fluxDerivPair_of_bv hbv, measurePair_vectorMeasure_eq_neg_integral_deriv hbv hψ hcψ]; rfl
  have hunif_st : TendstoUniformlyOn
      (fun (n : ℕ) (s : ℝ) ↦ fluxDerivPair (L.flux ∘ u s) (localSteklovAvg (1 / ((n : ℝ) + 1)) φ))
      (fun s ↦ fluxDerivPair (L.flux ∘ u s) φ) atTop (Icc 0 T) := by
    have hr_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop),
        Eventually.of_forall fun n : ℕ ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity⟩
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; let Vf_r : ℝ := (Vf : ℝ)
    filter_upwards [hr_lim.eventually (Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_localSteklovAvg hφ hcφ) (ε / (Vf_r + 1)) (div_pos hε (by positivity))),
      Eventually.of_forall fun n : ℕ ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity,
      Eventually.of_forall fun n : ℕ ↦ (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)]
      with n hn hn0 hn1 s hs
    have hbv := bv_of_eVariationOn_le (hVf s hs)
    have hvar_r : hbv.vectorMeasure.variation.real Set.univ ≤ Vf_r := by
      rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        (hbv.variation_vectorMeasure_univ_le.trans
          (by simpa [Vf_r, ENNReal.ofReal_coe_nnreal] using hVf s hs))
    rw [dist_comm, Real.dist_eq, fluxDerivPair_of_bv hbv, fluxDerivPair_of_bv hbv,
      measurePair_def, measurePair_def, ← VectorMeasure.integral_sub
        (by obtain ⟨C, hC⟩ :=
            (contDiff_one_localSteklovAvg hφ).continuous.bounded_above_of_compact_support
              (hasCompactSupport_localSteklovAvg hn0 hn1 hcφ)
            exact MeasureTheory.Integrable.of_bound
              (contDiff_one_localSteklovAvg hφ).continuous.aestronglyMeasurable C
              (Eventually.of_forall hC))
        (by obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hcφ
            exact MeasureTheory.Integrable.of_bound hφ.aestronglyMeasurable C
              (Eventually.of_forall hC))]
    have hnorm := VectorMeasure.norm_integral_le_of_norm_le_const (μ := hbv.vectorMeasure)
      (B := innerSL ℝ) (C := ε / (Vf_r + 1)) (Eventually.of_forall fun x ↦ by
        have hx := hn x; rw [dist_comm, dist_eq_norm] at hx; exact hx.le)
    calc ‖∫ᵛ x, (localSteklovAvg (1 / ((n : ℝ) + 1)) φ - φ) x ∂[innerSL ℝ; hbv.vectorMeasure]‖
        ≤ (ε / (Vf_r + 1)) * 1 * Vf_r := hnorm.trans (by gcongr; exact norm_innerSL_le ℝ)
      _ = ε * (Vf_r / (Vf_r + 1)) := by ring
      _ < ε * 1 := by gcongr; exact (div_lt_one (by positivity)).mpr (lt_add_one _)
      _ = ε := mul_one ε
  refine hunif_st.continuousOn (Eventually.of_forall fun n ↦ ?_).frequently
  exact hc1_cont _ (contDiff_one_localSteklovAvg hφ) (hasCompactSupport_localSteklovAvg
    (by positivity) ((div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])) hcφ)

private noncomputable def diagIndexSeq (K_seq : ℕ → ℕ) : ℕ → ℕ
  | 0 => K_seq 0
  | m + 1 => max (diagIndexSeq K_seq m + 1) (K_seq (m + 1))

private lemma diagIndexSeq_strictMono (K_seq : ℕ → ℕ) : StrictMono (diagIndexSeq K_seq) :=
  strictMono_nat_of_lt_succ fun _ ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma le_diagIndexSeq (K_seq : ℕ → ℕ) (m : ℕ) : K_seq m ≤ diagIndexSeq K_seq m := by
  cases m with | zero => exact le_rfl | succ m => exact le_max_right _ _

private lemma uniform_l1Loc_cauchy_of_dense_conv {E : Type*} [NormedAddCommGroup E]
    {T uK : ℝ} (_hT : 0 < T) {V : ℝ≥0} {W : ℕ → ℝ → ℝ → E}
    (hW_bd : ∀ k, ∀ t ∈ Icc 0 T, ∀ x, ‖W k t x‖ ≤ uK)
    (hW_V : ∀ k, ∀ t ∈ Icc 0 T, eVariationOn (W k t) Set.univ ≤ V)
    (hcont : ∀ M : ℝ, 0 < M → ∀ η > 0, ∃ δ > 0, ∀ k : ℕ,
      ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, |t₁ - t₂| < δ →
        ∫ x in Icc (-M) M, ‖W k t₁ x - W k t₂ x‖ < η)
    {qEnum : ℕ → ℝ} (hq_mem : ∀ n, qEnum n ∈ Icc 0 T)
    (hq_dense : ∀ t ∈ Icc 0 T, ∀ ε > 0, ∃ n, |t - qEnum n| < ε)
    {gQ : ℕ → ℝ → E} (hgQ_bd : ∀ n x, ‖gQ n x‖ ≤ uK)
    (hgQ_V : ∀ n, eVariationOn (gQ n) Set.univ ≤ V)
    (hgQ_conv : ∀ n x, Tendsto (fun k ↦ W k (qEnum n) x) atTop (𝓝 (gQ n x)))
    {M : ℝ} (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ r ≥ K₀, ∀ t ∈ Icc 0 T,
      ∫ x in Icc (-M) M, ‖W k t x - W r t x‖ < η := by
  obtain ⟨δ, hδ, hW_equi⟩ := hcont M hM (η / 3) (by positivity)
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun n ↦ Metric.ball (qEnum n) δ)
    (fun _ ↦ Metric.isOpen_ball) fun t ht ↦ by
      obtain ⟨n, hn⟩ := hq_dense t ht δ hδ; exact mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr hn⟩
  have hq_cauchy : ∀ n : ℕ, ∃ Kn : ℕ, ∀ k ≥ Kn, ∀ r ≥ Kn,
      ∫ x in Icc (-M) M, ‖W k (qEnum n) x - W r (qEnum n) x‖ < η / 3 := fun n ↦ by
    have hconv_L1 : Tendsto (fun k ↦ ∫ x in Icc (-M) M, ‖W k (qEnum n) x - gQ n x‖) atTop (𝓝 0) :=
      (show (0 : ℝ) = ∫ _ in Icc (-M) M, (0 : ℝ) by simp) ▸
        tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * uK)
          (fun k ↦ ((bv_of_eVariationOn_le (hW_V k _ (hq_mem n))).stronglyMeasurable.sub
            (bv_of_eVariationOn_le (hgQ_V n)).stronglyMeasurable).norm.aestronglyMeasurable)
          (integrableOn_const measure_Icc_lt_top.ne)
          (fun k ↦ Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_norm]
            linarith [norm_sub_le (W k (qEnum n) x) (gQ n x), hW_bd k _ (hq_mem n) x, hgQ_bd n x])
          (Eventually.of_forall fun x ↦ by
            simpa only [sub_self, norm_zero] using (hgQ_conv n x).sub_const (gQ n x) |>.norm)
    obtain ⟨Kn, hKn⟩ := Metric.tendsto_atTop.mp hconv_L1 (η / 6) (by positivity)
    refine ⟨Kn, fun k hk r hr ↦ ?_⟩
    have h1 : ∫ x in Icc (-M) M, ‖W k (qEnum n) x - gQ n x‖ < η / 6 := by
      have hk' := hKn k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hk'
    have h2 : ∫ x in Icc (-M) M, ‖W r (qEnum n) x - gQ n x‖ < η / 6 := by
      have hr' := hKn r hr
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hr'
    have hi1 := integrableOn_norm_sub_Icc (hW_V k _ (hq_mem n)) (hgQ_V n)
      (hW_bd k _ (hq_mem n)) (hgQ_bd n) (-M) M
    have hi2 := integrableOn_norm_sub_Icc (hW_V r _ (hq_mem n)) (hgQ_V n)
      (hW_bd r _ (hq_mem n)) (hgQ_bd n) (-M) M
    have htri := (integral_mono (integrableOn_norm_sub_Icc (hW_V k _ (hq_mem n))
        (hW_V r _ (hq_mem n)) (hW_bd k _ (hq_mem n)) (hW_bd r _ (hq_mem n)) (-M) M)
        (hi1.add hi2) fun x ↦ by
          simp only [Pi.add_apply]
          exact (norm_sub_le_norm_sub_add_norm_sub _ (gQ n x) _).trans_eq
            (by rw [norm_sub_rev (gQ n x)])).trans_eq (integral_add hi1 hi2)
    linarith
  choose Kn hKn using hq_cauchy
  refine ⟨F.sup Kn, fun k hk r hr t ht ↦ ?_⟩
  obtain ⟨n, hnF, htn⟩ := mem_iUnion₂.mp (hF ht)
  have hdist : |t - qEnum n| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp htn
  linarith [hW_equi k t ht (qEnum n) (hq_mem n) hdist,
    hKn n k ((Finset.le_sup hnF).trans hk) r ((Finset.le_sup hnF).trans hr),
    hW_equi r (qEnum n) (hq_mem n) t ht (by rwa [abs_sub_comm]),
    integral_norm_sub_triangle_Icc (hW_V k t ht) (hW_V k (qEnum n) (hq_mem n))
      (hW_V r (qEnum n) (hq_mem n)) (hW_V r t ht) (hW_bd k t ht) (hW_bd k (qEnum n) (hq_mem n))
      (hW_bd r (qEnum n) (hq_mem n)) (hW_bd r t ht) (-M) M]

private lemma ae_tendsto_of_l1Loc_geom_err {E : Type*} [NormedAddCommGroup E]
    {V : ℝ≥0} {uK : ℝ} {W : ℕ → ℝ → E} {v : ℝ → E}
    (hW_V : ∀ k, eVariationOn (W k) Set.univ ≤ V) (hv_V : eVariationOn v Set.univ ≤ V)
    (hW_bd : ∀ k x, ‖W k x‖ ≤ uK) (hv_bd : ∀ x, ‖v x‖ ≤ uK)
    (hL1 : ∀ m : ℕ, ∫ x in Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1), ‖W m x - v x‖ ≤ (1 / 2 : ℝ) ^ m) :
    ∀ᵐ x ∂volume, Tendsto (fun k ↦ W k x) atTop (𝓝 (v x)) := by
  have hae_m : ∀ m : ℕ, ∀ᵐ x ∂(volume.restrict (Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1))),
      Tendsto (fun k ↦ W k x) atTop (𝓝 (v x)) := fun m ↦ by
    let S : Set ℝ := Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1)
    have hmeas : ∀ k : ℕ, AEMeasurable (fun x ↦ ‖W (k + m) x - v x‖ₑ) (volume.restrict S) :=
      fun k ↦ ((bv_of_eVariationOn_le (hW_V (k + m))).stronglyMeasurable.sub
        (bv_of_eVariationOn_le hv_V).stronglyMeasurable).eNorm.aemeasurable
    have htsum_lt : (∫⁻ x in S, ∑' k : ℕ, ‖W (k + m) x - v x‖ₑ) < ⊤ := by
      rw [lintegral_tsum hmeas]
      have hterm : ∀ k : ℕ, ∫⁻ x in S, ‖W (k + m) x - v x‖ₑ ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + m)) := fun k ↦ by
        dsimp only [S]; simp_rw [← ofReal_norm]
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_sub_Icc (hW_V (k + m)) hv_V
          (hW_bd (k + m)) hv_bd (-((m : ℝ) + 1)) ((m : ℝ) + 1))
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]
        have hsub : Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) ⊆
            Icc (-(((k + m : ℕ) : ℝ) + 1)) (((k + m : ℕ) : ℝ) + 1) :=
          Icc_subset_Icc (by push_cast; linarith) (by push_cast; linarith)
        exact ENNReal.ofReal_le_ofReal <| (setIntegral_mono_set
          (integrableOn_norm_sub_Icc (hW_V (k + m)) hv_V (hW_bd (k + m)) hv_bd
            (-(((k + m : ℕ) : ℝ) + 1)) (((k + m : ℕ) : ℝ) + 1))
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ hx ↦ hsub hx)).trans (hL1 (k + m))
      have hsum_geom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + m)) := by
        simpa [Function.comp_def] using summable_geometric_two.comp_injective (add_left_injective m)
      calc ∑' k : ℕ, ∫⁻ x in S, ‖W (k + m) x - v x‖ₑ
          ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + m)) := tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + m)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_geom).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) htsum_lt.ne] with x hx_lt
    have hsumm : Summable (fun k : ℕ ↦ ‖W (k + m) x - v x‖) := NNReal.summable_coe.mpr <|
      ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [eNorm_eq_nnNorm] using hx_lt.ne)
    rw [← tendsto_add_atTop_iff_nat m]
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hsumm.tendsto_atTop_zero
  have hunion : (Set.univ : Set ℝ) = ⋃ m : ℕ, Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := by
    ext x; simp only [mem_univ, mem_iUnion, mem_Icc, true_iff]; obtain ⟨m, hm⟩ := exists_nat_ge |x|
    exact ⟨m, by linarith [abs_le.mp (hm.trans (le_add_of_nonneg_right zero_le_one))],
      by linarith [abs_le.mp (hm.trans (le_add_of_nonneg_right zero_le_one))]⟩
  rw [← Measure.restrict_univ (μ := volume), hunion, ae_restrict_iUnion_iff]; exact hae_m

private lemma mft_extract_subseq_and_limit {T : ℝ} (hT : 0 < T)
    (u₀ : ℝ → EuclideanSpace ℝ (Fin N)) (U : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin N))
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    (hmemK : ∀ eps > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, U eps t x ∈ K)
    (hu₀K : ∀ x : ℝ, u₀ x ∈ K)
    {V : ℝ≥0} (hV : ∀ eps > 0, ∀ t ∈ Icc 0 T, eVariationOn (U eps t) Set.univ ≤ V)
    (hu₀V : eVariationOn u₀ Set.univ ≤ V)
    (hinit : ∀ M : ℝ, 0 < M →
      Tendsto (fun eps : ℝ ↦ ∫ x in Icc (-M) M, ‖U eps 0 x - u₀ x‖) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hcont_U : ∀ M : ℝ, 0 < M → ∀ η > 0, ∃ δ > 0, ∀ eps > 0,
      ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, |t₁ - t₂| < δ →
        ∫ x in Icc (-M) M, ‖U eps t₁ x - U eps t₂ x‖ < η) :
    ∃ (epsSub : ℕ → ℝ) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)),
      (∀ k, 0 < epsSub k) ∧ Tendsto epsSub atTop (𝓝[>] (0 : ℝ)) ∧
      u 0 = u₀ ∧ (∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x ∈ K) ∧
      (∀ t ∈ Icc 0 T, eVariationOn (u t) Set.univ ≤ V) ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume, Tendsto (fun k ↦ U (epsSub k) t x) atTop (𝓝 (u t x))) ∧
      (∀ M : ℝ, 0 < M → ∀ η > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ t ∈ Icc 0 T,
        ∫ x in Icc (-M) M, ‖U (epsSub k) t x - u t x‖ < η) ∧
      (∀ M : ℝ, 0 < M → ∀ η > 0, ∃ δ > 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
        |t₁ - t₂| < δ → ∫ x in Icc (-M) M, ‖u t₁ x - u t₂ x‖ ≤ η) := by
  classical
  obtain ⟨uK, huK_bd⟩ := hK.isBounded.exists_norm_le
  have hu_bd : ∀ eps > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, ‖U eps t x‖ ≤ max uK 0 := fun eps heps t ht x ↦
    (huK_bd _ (hmemK eps heps t ht x)).trans (le_max_left _ _)
  let Q_T : Set ℝ := {t ∈ Icc 0 T | t ∈ Set.range (Rat.cast : ℚ → ℝ)}
  have : Countable Q_T :=
    ((Set.countable_range (Rat.cast : ℚ → ℝ)).mono fun _ (hx : _ ∈ Q_T) ↦ hx.2).to_subtype
  have : Nonempty Q_T := ⟨⟨0, left_mem_Icc.mpr hT.le, 0, Rat.cast_zero⟩⟩
  obtain ⟨qEnumSub, hqEnum_surj⟩ := exists_surjective_nat Q_T
  let qEnum : ℕ → ℝ := fun n ↦ (qEnumSub n).1
  have hqEnum_mem : ∀ n : ℕ, qEnum n ∈ Icc 0 T := fun n ↦ (qEnumSub n).2.1
  have hq_dense : ∀ t ∈ Icc 0 T, ∀ ε > 0, ∃ n : ℕ, |t - qEnum n| < ε := fun t ht ε hε ↦ by
    obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn (show max 0 (t - ε) < min T (t + ε) by
      refine lt_min ?_ ?_ <;> refine max_lt ?_ ?_ <;> linarith [ht.1, ht.2])
    obtain ⟨n, hn⟩ := hqEnum_surj ⟨(q : ℝ),
      ⟨(le_max_left 0 _).trans hqt.le, hq_lt.le.trans (min_le_left T _)⟩, q, rfl⟩
    refine ⟨n, ?_⟩; rw [show qEnum n = (q : ℝ) from congrArg Subtype.val hn]
    exact abs_lt.mpr ⟨by linarith [min_le_right T (t + ε), hq_lt],
      by linarith [le_max_right 0 (t - ε), hqt]⟩
  let eps0 : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have heps0_pos : ∀ k : ℕ, 0 < eps0 k := fun k ↦ by positivity
  obtain ⟨φDiag, gQ, hφDiag_mono, hgQ_conv, hgQV⟩ := bv_exists_subseq_tendsto_countable_univ
    (f := fun k n ↦ U (eps0 k) (qEnum n)) (x₀ := 0) (M := max uK 0) (V := V)
    (fun k n ↦ hu_bd _ (heps0_pos k) _ (hqEnum_mem n) 0)
    (fun k n ↦ hV _ (heps0_pos k) _ (hqEnum_mem n))
  let epsSeq : ℕ → ℝ := fun k ↦ eps0 (φDiag k)
  have hepsSeq_pos : ∀ k, 0 < epsSeq k := fun k ↦ heps0_pos _
  have hepsSeq_lim : Tendsto epsSeq atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).comp
      hφDiag_mono.tendsto_atTop, Eventually.of_forall hepsSeq_pos⟩
  have hgQK : ∀ n x, gQ n x ∈ K := fun n x ↦ hK.isClosed.mem_of_tendsto (hgQ_conv n x)
    (Eventually.of_forall fun k ↦ hmemK _ (hepsSeq_pos k) _ (hqEnum_mem n) x)
  choose K_seq hK_seq using fun m : ℕ ↦ uniform_l1Loc_cauchy_of_dense_conv hT
    (fun k t ht x ↦ hu_bd _ (hepsSeq_pos k) t ht x) (fun k t ht ↦ hV _ (hepsSeq_pos k) t ht)
    (fun M hM η hη ↦ by
      obtain ⟨δ, hδ, h⟩ := hcont_U M hM η hη; exact ⟨δ, hδ, fun k ↦ h _ (hepsSeq_pos k)⟩)
    hqEnum_mem hq_dense (fun n x ↦ (huK_bd _ (hgQK n x)).trans (le_max_left _ _)) hgQV hgQ_conv
    (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by positivity : (0 : ℝ) < (1 / 2) ^ m)
  let ψ : ℕ → ℕ := diagIndexSeq K_seq; let epsSub : ℕ → ℝ := fun k ↦ epsSeq (ψ k)
  have hψ_mono : StrictMono ψ := diagIndexSeq_strictMono K_seq
  have hepsSub_pos : ∀ k, 0 < epsSub k := fun k ↦ hepsSeq_pos (ψ k)
  have hepsSub_lim : Tendsto epsSub atTop (𝓝[>] (0 : ℝ)) := hepsSeq_lim.comp hψ_mono.tendsto_atTop
  have hψ_cauchy : ∀ m : ℕ, ∀ k ≥ m, ∀ r ≥ m, ∀ t ∈ Icc 0 T,
      ∫ x in Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1), ‖U (epsSub k) t x - U (epsSub r) t x‖ <
        (1 / 2 : ℝ) ^ m := fun m k hk r hr t ht ↦
    hK_seq m (ψ k) ((le_diagIndexSeq K_seq m).trans (hψ_mono.monotone hk)) (ψ r)
      ((le_diagIndexSeq K_seq m).trans (hψ_mono.monotone hr)) t ht
  have hex_helly : ∀ t ∈ Icc 0 T, ∃ (w : ℝ → EuclideanSpace ℝ (Fin N)) (χ : ℕ → ℕ),
      StrictMono χ ∧ (∀ x, w x ∈ K) ∧ eVariationOn w Set.univ ≤ V ∧
      ∀ x, Tendsto (fun r ↦ U (epsSub (χ r)) t x) atTop (𝓝 (w x)) := fun t ht ↦ by
    obtain ⟨χ, w, hχ, hw_conv, hw_var⟩ := bv_exists_subseq_tendsto_univ
      (f := fun k ↦ U (epsSub k) t) (x₀ := 0) (M := max uK 0) (V := V)
      (fun k ↦ hu_bd _ (hepsSub_pos k) t ht 0) (fun k ↦ hV _ (hepsSub_pos k) t ht)
    exact ⟨w, χ, hχ, fun x ↦ hK.isClosed.mem_of_tendsto (hw_conv x)
      (Eventually.of_forall fun k ↦ hmemK _ (hepsSub_pos (χ k)) t ht x), hw_var, hw_conv⟩
  let u : ℝ → ℝ → EuclideanSpace ℝ (Fin N) := fun t x ↦
    if ht : t ∈ Icc 0 T then if t = 0 then u₀ x else (hex_helly t ht).choose x else 0
  have hu0 : u 0 = u₀ := funext fun x ↦ by simp [u, hT.le]
  have huK : ∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x ∈ K := fun t ht x ↦ by
    dsimp only [u]; rw [dite_eq_left ht]; split_ifs
    · exact hu₀K x
    · exact (hex_helly t ht).choose_spec.choose_spec.2.1 x
  have huV : ∀ t ∈ Icc 0 T, eVariationOn (u t) Set.univ ≤ V := fun t ht ↦ by
    have hfun : u t = if t = 0 then u₀ else (hex_helly t ht).choose := by
      ext x; dsimp only [u]; rw [dite_eq_left ht]; split_ifs <;> rfl
    rw [hfun]; split_ifs
    · exact hu₀V
    · exact (hex_helly t ht).choose_spec.choose_spec.2.2.1
  have hu_bd' : ∀ t ∈ Icc 0 T, ∀ x : ℝ, ‖u t x‖ ≤ max uK 0 := fun t ht x ↦
    (huK_bd _ (huK t ht x)).trans (le_max_left _ _)
  have hL1_err : ∀ m : ℕ, ∀ k ≥ m, ∀ t ∈ Icc 0 T,
      ∫ x in Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1), ‖U (epsSub k) t x - u t x‖ ≤ (1 / 2 : ℝ) ^ m := by
    intro m k hk t ht; by_cases ht0 : t = 0
    · subst ht0
      have h0I : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
      have hlim0 : Tendsto (fun r ↦ (1 / 2 : ℝ) ^ m +
            ∫ x in Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1), ‖U (epsSub r) 0 x - u₀ x‖)
          atTop (𝓝 ((1 / 2 : ℝ) ^ m)) := by
        simpa only [add_zero, Function.comp_def] using
          tendsto_const_nhds.add ((hinit ((m : ℝ) + 1) (by positivity)).comp hepsSub_lim)
      refine ge_of_tendsto hlim0 ((Filter.eventually_ge_atTop m).mono fun r hr ↦ ?_)
      have hi1 := integrableOn_norm_sub_Icc (hV _ (hepsSub_pos k) 0 h0I)
        (hV _ (hepsSub_pos r) 0 h0I) (hu_bd _ (hepsSub_pos k) 0 h0I)
        (hu_bd _ (hepsSub_pos r) 0 h0I) (-((m : ℝ) + 1)) ((m : ℝ) + 1)
      have hi2 := integrableOn_norm_sub_Icc (hV _ (hepsSub_pos r) 0 h0I) hu₀V
        (hu_bd _ (hepsSub_pos r) 0 h0I) (fun x ↦ (huK_bd _ (hu₀K x)).trans (le_max_left _ _))
        (-((m : ℝ) + 1)) ((m : ℝ) + 1)
      have htri := (integral_mono (integrableOn_norm_sub_Icc (hV _ (hepsSub_pos k) 0 h0I) hu₀V
          (hu_bd _ (hepsSub_pos k) 0 h0I) (fun x ↦ (huK_bd _ (hu₀K x)).trans (le_max_left _ _))
          (-((m : ℝ) + 1)) ((m : ℝ) + 1)) (hi1.add hi2) fun x ↦
          norm_sub_le_norm_sub_add_norm_sub _ (U (epsSub r) 0 x) _).trans_eq (integral_add hi1 hi2)
      rw [hu0]; linarith [hψ_cauchy m k hk r hr 0 h0I]
    · let χ := (hex_helly t ht).choose_spec.choose
      have hχ := (hex_helly t ht).choose_spec.choose_spec.1
      have hconv := (hex_helly t ht).choose_spec.choose_spec.2.2.2
      have hu_eq : ∀ x, u t x = (hex_helly t ht).choose x := fun x ↦ by
        dsimp only [u]; rw [dite_eq_left ht, ite_eq_right ht0]
      have hlim_int : Tendsto (fun r ↦ ∫ x in Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1),
            ‖U (epsSub k) t x - U (epsSub (χ r)) t x‖)
          atTop (𝓝 (∫ x in Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1), ‖U (epsSub k) t x - u t x‖)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * max uK 0)
          (fun r ↦ ((bv_of_eVariationOn_le (hV _ (hepsSub_pos k) t ht)).stronglyMeasurable.sub
            (bv_of_eVariationOn_le
              (hV _ (hepsSub_pos (χ r)) t ht)).stronglyMeasurable).norm.aestronglyMeasurable)
          (integrableOn_const measure_Icc_lt_top.ne)
          (fun r ↦ Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_norm]
            linarith [norm_sub_le (U (epsSub k) t x) (U (epsSub (χ r)) t x),
              hu_bd _ (hepsSub_pos k) t ht x, hu_bd _ (hepsSub_pos (χ r)) t ht x])
          (Eventually.of_forall fun x ↦ by
            rw [hu_eq x]; exact (tendsto_const_nhds.sub (hconv x)).norm)
      exact le_of_tendsto hlim_int ((Filter.eventually_ge_atTop m).mono fun r hr ↦
        (hψ_cauchy m k hk (χ r) (hr.trans (hχ.id_le r)) t ht).le)
  have hae_conv : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume,
      Tendsto (fun k ↦ U (epsSub k) t x) atTop (𝓝 (u t x)) := fun t ht ↦
    ae_tendsto_of_l1Loc_geom_err (fun k ↦ hV _ (hepsSub_pos k) t ht) (huV t ht)
      (fun k ↦ hu_bd _ (hepsSub_pos k) t ht) (hu_bd' t ht) (fun m ↦ hL1_err m m le_rfl t ht)
  have hL1_unif : ∀ M : ℝ, 0 < M → ∀ η > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ t ∈ Icc 0 T,
      ∫ x in Icc (-M) M, ‖U (epsSub k) t x - u t x‖ < η := fun M _ η hη ↦ by
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge M; obtain ⟨m₁, hm₁⟩ := exists_nat_ge (1 / η)
    let m : ℕ := max m₀ (m₁ + 1); refine ⟨m, fun k hk t ht ↦ ?_⟩
    have hm_ge_M : M ≤ (m : ℝ) := hm₀.trans (by exact_mod_cast le_max_left m₀ (m₁ + 1))
    have hsub : Icc (-M) M ⊆ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hpow_lt : (1 / 2 : ℝ) ^ m < η := by
      have hm1 : (m₁ : ℝ) + 1 ≤ m := by exact_mod_cast le_max_right m₀ (m₁ + 1)
      have h1 : 1 / η < 2 ^ m := hm₁.trans_lt (((lt_add_one (m₁ : ℝ)).trans_le hm1).trans
        (by exact_mod_cast Nat.lt_two_pow_self (n := m)))
      rw [one_div, inv_pow, inv_lt_comm₀ (by positivity) hη]; simpa [one_div] using h1
    exact ((setIntegral_mono_set (integrableOn_norm_sub_Icc (hV _ (hepsSub_pos k) t ht) (huV t ht)
      (hu_bd _ (hepsSub_pos k) t ht) (hu_bd' t ht) (-((m : ℝ) + 1)) ((m : ℝ) + 1))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ hx ↦ hsub hx)).trans
      (hL1_err m k hk t ht)).trans_lt hpow_lt
  have hu_cont : ∀ M : ℝ, 0 < M → ∀ η > 0, ∃ δ > 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      |t₁ - t₂| < δ → ∫ x in Icc (-M) M, ‖u t₁ x - u t₂ x‖ ≤ η := fun M hM η hη ↦ by
    obtain ⟨δ, hδ, hU_equi⟩ := hcont_U M hM (η / 3) (by positivity)
    obtain ⟨K₀, hK₀⟩ := hL1_unif M hM (η / 3) (by positivity)
    refine ⟨δ, hδ, fun t₁ ht₁ t₂ ht₂ ht12 ↦ ?_⟩
    have h1 : ∫ x in Icc (-M) M, ‖u t₁ x - U (epsSub K₀) t₁ x‖ < η / 3 := by
      simpa only [norm_sub_rev] using hK₀ K₀ le_rfl t₁ ht₁
    linarith [integral_norm_sub_triangle_Icc (huV t₁ ht₁) (hV _ (hepsSub_pos K₀) t₁ ht₁)
      (hV _ (hepsSub_pos K₀) t₂ ht₂) (huV t₂ ht₂) (hu_bd' t₁ ht₁) (hu_bd _ (hepsSub_pos K₀) t₁ ht₁)
      (hu_bd _ (hepsSub_pos K₀) t₂ ht₂) (hu_bd' t₂ ht₂) (-M) M,
      hU_equi (epsSub K₀) (hepsSub_pos K₀) t₁ ht₁ t₂ ht₂ ht12, hK₀ K₀ le_rfl t₂ ht₂]
  exact ⟨epsSub, u, hepsSub_pos, hepsSub_lim, hu0, huK, huV, hae_conv, hL1_unif, hu_cont⟩

/-- **Convergence of the modified front tracking scheme (`thm:conv`, `\eqref{convAss}`)**:
under a uniform spatial total-variation bound $V$, compact state-domain confinement,
$L^1_{\mathrm{loc}}$-converging initial data $U^\varepsilon(0, \cdot) \to u_0$,
$L^1_{\mathrm{loc}}$ time equicontinuity of $U^\varepsilon$, and vanishing weak* residual error, a
subsequence $U^{\varepsilon_k}$ converges pointwise a.e. at every $t \in [0, T]$ to a $BV$-weak*
solution `IsBVWeakStarSolution` on $[0, T]$. -/
theorem mft_subsequence_bvWeakStarSolution (L : ConservationLaw N)
    {T : ℝ} (hT : 0 < T) (u₀ : ℝ → EuclideanSpace ℝ (Fin N))
    (U : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin N))
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKL : K ⊆ L.domain)
    (hmemK : ∀ eps > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, U eps t x ∈ K)
    (hu₀K : ∀ x : ℝ, u₀ x ∈ K)
    {V : ℝ≥0} (hV : ∀ eps > 0, ∀ t ∈ Icc 0 T, eVariationOn (U eps t) Set.univ ≤ V)
    (hu₀V : eVariationOn u₀ Set.univ ≤ V)
    (hinit : ∀ M : ℝ, 0 < M →
      Tendsto (fun eps : ℝ ↦ ∫ x in Icc (-M) M, ‖U eps 0 x - u₀ x‖) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hcont_U : ∀ M : ℝ, 0 < M → ∀ η > 0, ∃ δ > 0, ∀ eps > 0,
      ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, |t₁ - t₂| < δ →
        ∫ x in Icc (-M) M, ‖U eps t₁ x - U eps t₂ x‖ < η)
    (hres : ∀ t ∈ Icc 0 T, ∀ φ : ℝ → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 1 φ → HasCompactSupport φ →
      Tendsto (fun eps : ℝ ↦
        (∫ x, ⟪L.conserved (U eps t x) - L.conserved (U eps 0 x), φ x⟫) -
          ∫ s in (0 : ℝ)..t, ∫ x, ⟪L.flux (U eps s x), deriv φ x⟫)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ (epsSeq : ℕ → ℝ) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)),
      (∀ k, 0 < epsSeq k) ∧ Tendsto epsSeq atTop (𝓝[>] (0 : ℝ)) ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume, Tendsto (fun k ↦ U (epsSeq k) t x) atTop (𝓝 (u t x))) ∧
      (∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x ∈ K) ∧
      IsBVWeakStarSolution L.conserved L.flux (Icc 0 T) u₀ u := by
  classical
  obtain ⟨uK, huK_bd⟩ := hK.isBounded.exists_norm_le
  obtain ⟨BLq, hBLq0, hBLq⟩ := compact_lipschitz_of_contDiffOn L.isOpen_domain hK hKL
    (L.contDiffOn_conserved.of_le (by norm_num))
  obtain ⟨BLf, hBLf0, hBLf⟩ := compact_lipschitz_of_contDiffOn L.isOpen_domain hK hKL
    (L.contDiffOn_flux.of_le (by norm_num))
  obtain ⟨Cq, hCq⟩ := hK.exists_bound_of_continuousOn (L.contDiffOn_conserved.continuousOn.mono hKL)
  let bq : ℝ≥0 := ⟨BLq, hBLq0⟩; let bf : ℝ≥0 := ⟨BLf, hBLf0⟩
  have hlip_var : ∀ {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {b : ℝ≥0}
      {f : ℝ → EuclideanSpace ℝ (Fin N)}, (∀ x ∈ K, ∀ y ∈ K, ‖g x - g y‖ ≤ (b : ℝ) * ‖x - y‖) →
      (∀ x, f x ∈ K) → eVariationOn f Set.univ ≤ V →
      eVariationOn (g ∘ f) Set.univ ≤ ((b * V : ℝ≥0) : ℝ≥0∞) := fun hg hf hVf ↦ by
    rw [ENNReal.coe_mul]
    exact ((LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hg x hx y hy).comp_eVariationOn_le
      (fun x _ ↦ hf x)).trans (mul_le_mul_of_nonneg_left hVf bot_le)
  obtain ⟨epsSub, u, hepsSub_pos, hepsSub_lim, hu0, huK, huV, hae_conv, hL1_unif, hu_cont⟩ :=
    mft_extract_subseq_and_limit hT u₀ U hK hmemK hu₀K hV hu₀V hinit hcont_U
  have hf_int : ∀ t ∈ Icc 0 T, 0 ≤ t → ∀ φ : ℝ → EuclideanSpace ℝ (Fin N),
      Continuous φ → HasCompactSupport φ →
      IntervalIntegrable (fun s ↦ fluxDerivPair (L.flux ∘ u s) φ) volume 0 t :=
    fun t ht ht0 φ hφ hcφ ↦
      ((continuousOn_fluxDerivPair_of_l1Loc_cont L hK hKL huK huV hu_cont hφ hcφ).mono
        (uIcc_of_le ht0 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
  refine ⟨epsSub, u, hepsSub_pos, hepsSub_lim, hae_conv, huK, ?_⟩
  rw [isBVWeakStarSolution_iff_forall_contDiff_one
    ⟨bf * V, fun s hs ↦ hlip_var (b := bf) hBLf (huK s hs) (huV s hs)⟩
    ⟨bq * V, fun t ht ↦ hlip_var (b := bq) hBLq (huK t ht) (huV t ht)⟩ hu0
    (fun t ht _ ↦ Icc_subset_Icc_right ht.2) hf_int]
  intro t ht ht0 φ hφ hcφ
  have hres_sub := (hres t ht φ hφ hcφ).comp hepsSub_lim
  have h0I : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hterm1 : Tendsto
      (fun k ↦ ∫ x, ⟪L.conserved (U (epsSub k) t x) - L.conserved (U (epsSub k) 0 x), φ x⟫)
      atTop (𝓝 (∫ x, ⟪L.conserved (u t x) - L.conserved (u₀ x), φ x⟫)) := by
    have hbv_q : ∀ (k : ℕ) (s : ℝ), s ∈ Icc 0 T →
        BoundedVariationOn (L.conserved ∘ U (epsSub k) s) Set.univ := fun k s hs ↦
      bv_of_eVariationOn_le
        (hlip_var (b := bq) hBLq (hmemK _ (hepsSub_pos k) s hs) (hV _ (hepsSub_pos k) s hs))
    have hq_tend : ∀ s ∈ Icc 0 T, ∀ {x}, Tendsto (fun k ↦ U (epsSub k) s x) atTop (𝓝 (u s x)) →
        Tendsto (fun k ↦ L.conserved (U (epsSub k) s x)) atTop (𝓝 (L.conserved (u s x))) :=
      fun s hs {x} hx ↦ ((L.contDiffOn_conserved.continuousOn.mono hKL) (u s x)
        (huK s hs x)).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx
          (Eventually.of_forall fun k ↦ hmemK _ (hepsSub_pos k) s hs x))
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * Cq) * ‖φ x‖)
      (fun k ↦ ((hbv_q k t ht).sub (hbv_q k 0 h0I)).stronglyMeasurable.aestronglyMeasurable.inner
        hφ.continuous.aestronglyMeasurable)
      ((hφ.continuous.integrable_of_hasCompactSupport hcφ).norm.const_mul (2 * Cq))
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        have hsub : ‖L.conserved (U (epsSub k) t x) - L.conserved (U (epsSub k) 0 x)‖ ≤ 2 * Cq :=
          (norm_sub_le _ _).trans <| by
            linarith [hCq _ (hmemK _ (hepsSub_pos k) t ht x),
              hCq _ (hmemK _ (hepsSub_pos k) 0 h0I x)]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hsub (norm_nonneg _)))
      (by
        filter_upwards [hae_conv t ht, hae_conv 0 h0I] with x hxt hx0
        have hqx0 := hq_tend 0 h0I hx0; rw [hu0] at hqx0
        exact ((hq_tend t ht hxt).sub hqx0).inner tendsto_const_nhds)
  have hterm2 : Tendsto
      (fun k ↦ ∫ s in (0 : ℝ)..t, ∫ x, ⟪L.flux (U (epsSub k) s x), deriv φ x⟫)
      atTop (𝓝 (∫ s in (0 : ℝ)..t, ∫ x, ⟪L.flux (u s x), deriv φ x⟫)) := by
    obtain ⟨R₀, hR₀⟩ := hcφ.deriv.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let M : ℝ := max R₀ 1
    have hsupp_Icc : ∀ x : ℝ, x ∉ Icc (-M) M → deriv φ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hx' ↦ hx <| by
        have h1 := abs_le.mp (by simpa [Real.dist_eq] using hR₀ hx')
        exact ⟨by linarith [h1.1, le_max_left R₀ 1], by linarith [h1.2, le_max_left R₀ 1]⟩
    obtain ⟨Md, hMd⟩ := (hφ.continuous_deriv le_rfl).bounded_above_of_compact_support hcφ.deriv
    have hMd0 : 0 ≤ Md := (norm_nonneg _).trans (hMd 0)
    have hcont_U_s : ∀ k : ℕ, ContinuousOn
        (fun s ↦ ∫ x, ⟪L.flux (U (epsSub k) s x), deriv φ x⟫) (Icc 0 T) := fun k ↦
      continuousOn_integral_flux_deriv L hK hKL hBLf0 hBLf huK_bd
        (hmemK _ (hepsSub_pos k)) (hV _ (hepsSub_pos k)) (fun M hM η hη ↦ by
          obtain ⟨δ, hδ, h⟩ := hcont_U M hM η hη
          exact ⟨δ, hδ, fun t₁ ht₁ t₂ ht₂ h12 ↦ (h _ (hepsSub_pos k) t₁ ht₁ t₂ ht₂ h12).le⟩) hφ hcφ
    have hcont_u_s : ContinuousOn (fun s ↦ ∫ x, ⟪L.flux (u s x), deriv φ x⟫) (Icc 0 T) :=
      continuousOn_integral_flux_deriv L hK hKL hBLf0 hBLf huK_bd huK huV hu_cont hφ hcφ
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K₀, hK₀⟩ :=
      hL1_unif M (by positivity) (ε / ((BLf * Md + 1) * (T + 1))) (div_pos hε (by positivity))
    refine ⟨K₀, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      ((hcont_U_s k).mono (uIcc_of_le ht0 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
      (hcont_u_s.mono (uIcc_of_le ht0 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable]
    have hbd_s : ∀ s ∈ uIoc 0 t,
        ‖(∫ x, ⟪L.flux (U (epsSub k) s x), deriv φ x⟫) - ∫ x, ⟪L.flux (u s x), deriv φ x⟫‖ ≤
          (BLf * Md) * (ε / ((BLf * Md + 1) * (T + 1))) := fun s hs ↦ by
      rw [uIoc_of_le ht0] at hs; have hsI : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [Real.norm_eq_abs]
      exact (abs_integral_flux_sub_le L hK hKL hBLf0 hBLf (hmemK _ (hepsSub_pos k) s hsI)
        (huK s hsI) (hV _ (hepsSub_pos k) s hsI) (huV s hsI) huK_bd hφ hcφ hsupp_Icc hMd).trans
        (mul_le_mul_of_nonneg_left (hK₀ k hk s hsI).le (mul_nonneg hBLf0 hMd0))
    have hnbd := intervalIntegral.norm_integral_le_of_norm_le_const hbd_s
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht0] at hnbd
    calc |∫ s in (0 : ℝ)..t, ((∫ x, ⟪L.flux (U (epsSub k) s x), deriv φ x⟫) -
            ∫ x, ⟪L.flux (u s x), deriv φ x⟫)|
        ≤ (BLf * Md) * (ε / ((BLf * Md + 1) * (T + 1))) * T :=
          hnbd.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
      _ = ε * ((BLf * Md) / (BLf * Md + 1)) * (T / (T + 1)) := by field_simp
      _ < ε * 1 * 1 := by gcongr <;> exact (div_lt_one (by positivity)).mpr (lt_add_one _)
      _ = ε := by ring
  exact tendsto_nhds_unique (hterm1.sub hterm2) hres_sub

end ConvergenceTheorems

end Papers.arxiv_2411_09086
