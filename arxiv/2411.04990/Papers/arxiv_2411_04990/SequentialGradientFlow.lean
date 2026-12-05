module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04990.SequentialGradientPrefix

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inductive Convergence of Causal Sequential Gradient-Like Prefix Flows

Proves the core inductive step `inductive_prefix_convergence` for `Lemma \ref{lemma:convergence}`
(Section 5.2, proved in Section `\ref{sec:proof_lemma_convergence}`) of Karagodin, Polyanskiy,
and Rigollet (`arXiv:2411.04990v1`), establishing almost-everywhere exponential convergence of all
$m$-particle prefix flows (`m ≤ n`) to strongly stable equilibria.

## Main declarations

- `Papers.«arxiv-2411.04990».inductive_prefix_convergence`: induction on prefix length `m ≤ n`
  combining prefix flow agreement (`prefix_flow_agree`), Barbalat's lemma
  (`tendsto_zero_of_lipschitz_sq_integral_bdd`), one-dimensional critical trapping
  (`tendsto_last_coord_of_deriv_tendsto_zero`), unstable basin nullity
  (`volume_tendsto_unstable_eq_zero`), and exponential stability
  (`exponential_convergence_of_tendsto_stronglyStable`).

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2411.04990v1`),
Section `\ref{sec:proof_lemma_convergence}` (lines 1618–1679).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_04990

open Filter MeasureTheory Metric Polynomial Real Set Topology
open scoped BigOperators ContDiff ENNReal Matrix NNReal

/-! ### Inductive Convergence Proof of `Lemma \ref{lemma:convergence}` -/

section ConvergenceInduction

/-- Inductive prefix convergence for causal sequential gradient-like flows: for every prefix
length `m ≤ n`, Lebesgue-almost every initial configuration `u₀ : Fin m → ℝ` converges
exponentially fast along `TauCeti.flowOfLipschitz (seqGradPrefixField E Z m hm)` to a strongly
stable equilibrium `p : Fin m → ℝ`. -/
theorem inductive_prefix_convergence {n : ℕ} {E Z : Fin n → (Fin n → ℝ) → ℝ}
    {c_low C_high : ℝ}
    (hE_per : ∀ (k i : Fin n) (φ : Fin n → ℝ),
      E k (Function.update φ i (φ i + 2 * Real.pi)) = E k φ)
    (hZ_per : ∀ (k i : Fin n) (φ : Fin n → ℝ),
      Z k (Function.update φ i (φ i + 2 * Real.pi)) = Z k φ)
    (hE_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      E k φ = E k ψ)
    (hZ_causal : ∀ (k : Fin n) (φ ψ : Fin n → ℝ), (∀ j : Fin n, j ≤ k → φ j = ψ j) →
      Z k φ = Z k ψ)
    (hE_reg : ∀ k : Fin n, ContDiff ℝ 2 (E k))
    (hZ_reg : ∀ k : Fin n, ContDiff ℝ 1 (Z k))
    (hc_pos : 0 < c_low)
    (hZ_bounds : ∀ (k : Fin n) (φ : Fin n → ℝ), c_low < Z k φ ∧ Z k φ < C_high)
    (h_isol : ∀ (k : Fin n) (φ : Fin n → ℝ) (ψ : ℝ),
      deriv (fun s : ℝ ↦ E k (Function.update φ k s)) ψ = 0 →
      ∃ δ > 0, ∀ ψ' : ℝ, |ψ' - ψ| < δ →
        deriv (fun s : ℝ ↦ E k (Function.update φ k s)) ψ' = 0 → ψ' = ψ)
    (h_dich : ∀ (m : ℕ) (hm : m ≤ n) (p : Fin m → ℝ),
      seqGradPrefixField E Z m hm p = 0 →
      IsStronglyStableCritPt (seqGradPrefixField E Z m hm) p ∨
        IsStronglyUnstableCritPt (seqGradPrefixField E Z m hm) p) :
    ∀ (m : ℕ) (hm : m ≤ n),
      ∀ᵐ u₀ : Fin m → ℝ ∂(volume : Measure (Fin m → ℝ)),
        ∃ p : Fin m → ℝ,
          IsStronglyStableCritPt (seqGradPrefixField E Z m hm) p ∧
          ∃ C > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t →
            ∀ (K_m : ℝ≥0) (hLip : LipschitzWith K_m (seqGradPrefixField E Z m hm)),
              ‖TauCeti.flowOfLipschitz (seqGradPrefixField E Z m hm) hLip t u₀ - p‖ ≤
                C * Real.exp (-α * t) := by
  intro m
  induction m with
  | zero =>
    intro hm
    filter_upwards with u₀
    have hp0 : seqGradPrefixField E Z 0 hm u₀ = 0 := Subsingleton.elim _ _
    have hstab : IsStronglyStableCritPt (seqGradPrefixField E Z 0 hm) u₀ := by
      rw [isStronglyStableCritPt_iff]
      refine ⟨hp0, fun z hz ↦ ?_⟩
      have hdeg : ((fderiv ℝ (seqGradPrefixField E Z 0 hm) u₀ :
          (Fin 0 → ℝ) →L[ℝ] (Fin 0 → ℝ)) : (Fin 0 → ℝ) →ₗ[ℝ] (Fin 0 → ℝ)).charpoly = 1 := by
        have hlin : ((fderiv ℝ (seqGradPrefixField E Z 0 hm) u₀ :
            (Fin 0 → ℝ) →L[ℝ] (Fin 0 → ℝ)) : (Fin 0 → ℝ) →ₗ[ℝ] (Fin 0 → ℝ)) = 0 :=
          Subsingleton.elim _ _
        simp [hlin]
      rw [hdeg, map_one] at hz
      exact False.elim (one_ne_zero hz)
    refine ⟨u₀, hstab, 1, zero_lt_one, 1, zero_lt_one, fun t _ K_0 hLip ↦ ?_⟩
    have hzero : TauCeti.flowOfLipschitz (seqGradPrefixField E Z 0 hm) hLip t u₀ - u₀ = 0 :=
      Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity
  | succ m ih =>
    intro hm
    have hm_le : m ≤ n := Nat.le_of_succ_le hm
    have hF_cd : ContDiff ℝ 1 (seqGradPrefixField E Z (m + 1) hm) :=
      contDiff_one_seqGradPrefixField hE_reg hZ_reg hc_pos hZ_bounds (m + 1) hm
    have hF_per : ∀ (i : Fin (m + 1)) (u : Fin (m + 1) → ℝ),
        seqGradPrefixField E Z (m + 1) hm (Function.update u i (u i + 2 * Real.pi)) =
          seqGradPrefixField E Z (m + 1) hm u :=
      periodic_seqGradPrefixField hE_per hZ_per hE_causal hZ_causal (m + 1) hm
    obtain ⟨K_mp, hLip_mp⟩ := lipschitzWith_of_contDiff_one_periodic hF_cd hF_per
    have hF_m_cd : ContDiff ℝ 1 (seqGradPrefixField E Z m hm_le) :=
      contDiff_one_seqGradPrefixField hE_reg hZ_reg hc_pos hZ_bounds m hm_le
    have hF_m_per : ∀ (i : Fin m) (u : Fin m → ℝ),
        seqGradPrefixField E Z m hm_le (Function.update u i (u i + 2 * Real.pi)) =
          seqGradPrefixField E Z m hm_le u :=
      periodic_seqGradPrefixField hE_per hZ_per hE_causal hZ_causal m hm_le
    obtain ⟨K_m, hLip_m⟩ := lipschitzWith_of_contDiff_one_periodic hF_m_cd hF_m_per
    let e_split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
    have h_split_mp : MeasurePreserving e_split (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
    have h_init_qmp : QuasiMeasurePreserving (Fin.init : (Fin (m + 1) → ℝ) → Fin m → ℝ)
        (volume : Measure (Fin (m + 1) → ℝ)) (volume : Measure (Fin m → ℝ)) := by
      have hcomp_eq : (Fin.init : (Fin (m + 1) → ℝ) → Fin m → ℝ) = fun u ↦ (e_split u).2 := by
        ext u j
        simp [e_split, Fin.init]
      rw [hcomp_eq]
      exact MeasureTheory.Measure.quasiMeasurePreserving_snd.comp h_split_mp.quasiMeasurePreserving
    have h_ae_init := h_init_qmp.ae (ih hm_le)
    let k_last : Fin n := ⟨m, hm⟩
    let Φ_mp := TauCeti.flowOfLipschitz (seqGradPrefixField E Z (m + 1) hm) hLip_mp
    let S_unstab : Set (Fin (m + 1) → ℝ) :=
      {p : Fin (m + 1) → ℝ | IsStronglyUnstableCritPt (seqGradPrefixField E Z (m + 1) hm) p}
    have hS_unstab_count : S_unstab.Countable :=
      (countable_critPts_prefix hE_reg hE_causal hZ_causal hc_pos hZ_bounds h_isol (m + 1)
        hm).mono fun p hp ↦ (isStronglyUnstableCritPt_iff _ _ |>.mp hp).1
    have h_unstab_null :
        ∀ᵐ u₀ : Fin (m + 1) → ℝ ∂(volume : Measure (Fin (m + 1) → ℝ)),
          ∀ p ∈ S_unstab, ¬ Filter.Tendsto (fun t : ℝ ↦ Φ_mp t u₀) Filter.atTop (𝓝 p) := by
      rw [ae_iff]
      let U : Set (Fin (m + 1) → ℝ) :=
        ⋃ p ∈ S_unstab, {u₀ : Fin (m + 1) → ℝ | Filter.Tendsto (fun t ↦ Φ_mp t u₀) atTop (𝓝 p)}
      have hU_sub : {u₀ : Fin (m + 1) → ℝ | ¬ ∀ p ∈ S_unstab,
          ¬ Filter.Tendsto (fun t ↦ Φ_mp t u₀) atTop (𝓝 p)} ⊆ U := by
        intro u₀ hu₀
        simp only [mem_ofPred_eq, not_forall, not_not] at hu₀
        rcases hu₀ with ⟨p, hpS, htend⟩
        exact mem_biUnion hpS htend
      refine measure_mono_null hU_sub
        ((measure_biUnion_null_iff hS_unstab_count).mpr fun p hpS ↦ ?_)
      exact volume_tendsto_unstable_eq_zero hF_cd hLip_mp hpS
    filter_upwards [h_ae_init, h_unstab_null] with u₀ hu₀_init hu₀_not_unstab
    rcases hu₀_init with ⟨q_star, hq_stab, C_prev, hC_prev, α_prev, hα_prev, hexp_prev⟩
    have hq_crit : seqGradPrefixField E Z m hm_le q_star = 0 :=
      (isStronglyStableCritPt_iff _ _ |>.mp hq_stab).1
    let u : ℝ → Fin (m + 1) → ℝ := fun t ↦ Φ_mp t u₀
    have hu_init : ∀ t : ℝ, Fin.init (u t) =
        TauCeti.flowOfLipschitz (seqGradPrefixField E Z m hm_le) hLip_m t (Fin.init u₀) :=
      prefix_flow_agree hE_causal hZ_causal hm hLip_m hLip_mp u₀
    have hu_init_exp : ∀ t : ℝ, 0 ≤ t →
        ‖Fin.init (u t) - q_star‖ ≤ C_prev * Real.exp (-α_prev * t) := fun t ht ↦ by
      rw [hu_init t]
      exact hexp_prev t ht K_m hLip_m
    have h_coord_exp : ∀ (j : Fin m) (t : ℝ), 0 ≤ t →
        |u t j.castSucc - q_star j| ≤ C_prev * Real.exp (-α_prev * t) := by
      intro j t ht
      calc
        |u t j.castSucc - q_star j| = ‖(Fin.init (u t) - q_star) j‖ := rfl
        _ ≤ ‖Fin.init (u t) - q_star‖ := norm_le_pi_norm _ j
        _ ≤ C_prev * Real.exp (-α_prev * t) := hu_init_exp t ht
    have h_deriv_exp : ∀ (j : Fin m) (t : ℝ), 0 ≤ t →
        |seqGradPrefixField E Z (m + 1) hm (u t) j.castSucc| ≤
          (K_m : ℝ) * C_prev * Real.exp (-α_prev * t) := by
      intro j t ht
      have h_eq_prev : seqGradPrefixField E Z (m + 1) hm (u t) j.castSucc =
          seqGradPrefixField E Z m hm_le (Fin.init (u t)) j := by
        have hd1 := hasDerivAt_pi.mp (TauCeti.hasDerivAt_flowOfLipschitz hLip_mp u₀ t) j.castSucc
        have hd2 := hasDerivAt_pi.mp
          (TauCeti.hasDerivAt_flowOfLipschitz hLip_m (Fin.init u₀) t) j
        have hfn_eq : (fun s : ℝ ↦ u s j.castSucc) =
            fun s : ℝ ↦ TauCeti.flowOfLipschitz (seqGradPrefixField E Z m hm_le)
              hLip_m s (Fin.init u₀) j := by
          ext s
          exact congr_fun (hu_init s) j
        rw [← hfn_eq] at hd2
        have h_uniq := hd1.unique hd2
        rw [← hu_init t] at h_uniq
        exact h_uniq
      rw [h_eq_prev]
      have hq0 : seqGradPrefixField E Z m hm_le q_star j = 0 := congr_fun hq_crit j
      rw [← sub_zero (seqGradPrefixField E Z m hm_le (Fin.init (u t)) j), ← hq0]
      have hlip_d := hLip_m.dist_le_mul (Fin.init (u t)) q_star
      calc
        |seqGradPrefixField E Z m hm_le (Fin.init (u t)) j -
            seqGradPrefixField E Z m hm_le q_star j|
            ≤ ‖seqGradPrefixField E Z m hm_le (Fin.init (u t)) -
              seqGradPrefixField E Z m hm_le q_star‖ := by
          have hle := norm_le_pi_norm (seqGradPrefixField E Z m hm_le (Fin.init (u t)) -
            seqGradPrefixField E Z m hm_le q_star) j
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using hle
        _ = dist (seqGradPrefixField E Z m hm_le (Fin.init (u t)))
              (seqGradPrefixField E Z m hm_le q_star) := (dist_eq_norm _ _).symm
        _ ≤ (K_m : ℝ) * dist (Fin.init (u t)) q_star := hlip_d
        _ = (K_m : ℝ) * ‖Fin.init (u t) - q_star‖ := by rw [dist_eq_norm]
        _ ≤ (K_m : ℝ) * (C_prev * Real.exp (-α_prev * t)) :=
          mul_le_mul_of_nonneg_left (hu_init_exp t ht) (NNReal.coe_nonneg K_m)
        _ = (K_m : ℝ) * C_prev * Real.exp (-α_prev * t) := by ring
    let E_last : (Fin (m + 1) → ℝ) → ℝ := fun v ↦ E k_last (extendByZero v)
    have hE_last_cd : ContDiff ℝ 2 E_last := by
      have heq : E_last = fun v ↦ E k_last (extendByZeroCLM (m + 1) n v) :=
        funext fun v ↦ by simp [E_last]
      rw [heq]
      exact (hE_reg k_last).comp (extendByZeroCLM (m + 1) n).contDiff
    have hE_last_per : ∀ (i : Fin (m + 1)) (v : Fin (m + 1) → ℝ),
        E_last (Function.update v i (v i + 2 * Real.pi)) = E_last v := by
      intro i v
      dsimp [E_last]
      let i' : Fin n := ⟨i.val, i.isLt.trans_le hm⟩
      have hext : extendByZero (n := n) (Function.update v i (v i + 2 * Real.pi)) =
          Function.update (extendByZero (n := n) v) i'
            (extendByZero (n := n) v i' + 2 * Real.pi) := by
        ext j
        by_cases hji : j = i'
        · subst hji
          rw [extendByZero_lt (i := i') _ i.isLt, extendByZero_lt (i := i') v i.isLt,
            Function.update_self, Function.update_self]
        · by_cases hjm : j.val < m + 1
          · have hj_ne : (⟨j.val, hjm⟩ : Fin (m + 1)) ≠ i := fun h ↦
              hji (Fin.ext (congrArg (Fin.val (n := m + 1)) h))
            simp [hji, extendByZero_lt _ hjm, hj_ne]
          · simp [hji, extendByZero_ge _ (not_lt.mp hjm)]
      rw [hext, hE_per k_last i']
    obtain ⟨M_E, hM_E⟩ := exists_nnnorm_le_of_continuous_periodic hE_last_cd.continuous hE_last_per
    have hfderiv_E_per : ∀ (i : Fin (m + 1)) (v : Fin (m + 1) → ℝ),
        fderiv ℝ E_last (Function.update v i (v i + 2 * Real.pi)) = fderiv ℝ E_last v := by
      intro i v
      have hshift : ∀ w : Fin (m + 1) → ℝ,
          Function.update w i (w i + 2 * Real.pi) = w + Pi.single i (2 * Real.pi) := by
        intro w; ext j; by_cases hj : j = i <;> simp [hj]
      have hfun : (fun w ↦ E_last (w + Pi.single i (2 * Real.pi))) = E_last := by
        ext w; rw [← hshift w, hE_last_per i w]
      have hfd : fderiv ℝ (fun w ↦ E_last (w + Pi.single i (2 * Real.pi))) v =
          fderiv ℝ E_last (v + Pi.single i (2 * Real.pi)) := by
        have h1 : HasFDerivAt (fun w : Fin (m + 1) → ℝ ↦ w + Pi.single i (2 * Real.pi))
            (ContinuousLinearMap.id ℝ (Fin (m + 1) → ℝ)) v :=
          (hasFDerivAt_id v).add_const _
        have h2 := ((hE_last_cd.differentiable (by norm_num))
          (v + Pi.single i (2 * Real.pi))).hasFDerivAt.comp v h1
        simpa [Function.comp_def] using h2.fderiv
      rw [hshift v, ← hfd, hfun]
    obtain ⟨M_dE, hM_dE⟩ := exists_nnnorm_le_of_continuous_periodic
      (hE_last_cd.continuous_fderiv (by norm_num)) hfderiv_E_per
    let g_deriv : ℝ → ℝ := fun t ↦
      ∑ j : Fin m, fderiv ℝ E_last (u t) (Pi.single j.castSucc 1) *
        seqGradPrefixField E Z (m + 1) hm (u t) j.castSucc
    let h_last : ℝ → ℝ := fun t ↦ seqGradPrefixField E Z (m + 1) hm (u t) (Fin.last m)
    let Z_traj : ℝ → ℝ := fun t ↦ Z k_last (extendByZero (u t))
    have hE_chain : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ E_last (u s))
        (g_deriv t - Z_traj t * (h_last t) ^ 2) t := by
      intro t
      have hu_deriv : HasDerivAt u (seqGradPrefixField E Z (m + 1) hm (u t)) t :=
        TauCeti.hasDerivAt_flowOfLipschitz hLip_mp u₀ t
      have hchain := ((hE_last_cd.differentiable (by norm_num) (u t)).hasFDerivAt).comp_hasDerivAt
        t hu_deriv
      refine hchain.congr_deriv ?_
      have hvec_decomp : seqGradPrefixField E Z (m + 1) hm (u t) =
          (∑ j : Fin m, seqGradPrefixField E Z (m + 1) hm (u t) j.castSucc •
            Pi.single j.castSucc (1 : ℝ)) +
          h_last t • Pi.single (Fin.last m) (1 : ℝ) := by
        ext i
        rw [Pi.add_apply, Finset.sum_apply]
        have hsum_cast : ∀ i' : Fin (m + 1), (∑ j : Fin m,
            (seqGradPrefixField E Z (m + 1) hm (u t) j.castSucc •
              Pi.single j.castSucc (1 : ℝ)) i') =
            if h : i'.val < m then seqGradPrefixField E Z (m + 1) hm (u t) i' else 0 := by
          intro i'
          by_cases hlt : i'.val < m
          · have hd : (if h : i'.val < m then seqGradPrefixField E Z (m + 1) hm (u t) i' else 0) =
                seqGradPrefixField E Z (m + 1) hm (u t) i' := by simp [hlt]
            rw [hd]
            let j₀ : Fin m := ⟨i'.val, hlt⟩
            have hj₀_cast : j₀.castSucc = i' := Fin.ext rfl
            rw [Finset.sum_eq_single j₀]
            · simp [j₀, hj₀_cast]
            · intro j _ hne
              have hj_ne : j.castSucc ≠ i' := fun h ↦
                hne (Fin.ext (congrArg (Fin.val (n := m + 1)) h))
              simp [hj_ne]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
          · have hd : (if h : i'.val < m then seqGradPrefixField E Z (m + 1) hm (u t) i' else 0) =
                0 := by simp [hlt]
            rw [hd]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hj_ne : j.castSucc ≠ i' := fun h ↦ hlt (h ▸ j.isLt)
            simp [hj_ne]
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [hsum_cast (Fin.last m)]
          simp [h_last]
        · rw [hsum_cast j.castSucc]
          simp [j.isLt, Fin.castSucc_ne_last]
      rw [hvec_decomp, map_add, map_sum]
      simp_rw [map_smul, smul_eq_mul, mul_comm (seqGradPrefixField E Z (m + 1) hm (u t) _)]
      have hlast_part : fderiv ℝ E_last (u t) (Pi.single (Fin.last m) 1) =
          -Z_traj t * h_last t := by
        have hde : fderiv ℝ E_last (u t) (Pi.single (Fin.last m) 1) =
            deriv (fun s : ℝ ↦ E_last (Function.update (u t) (Fin.last m) s))
              (u t (Fin.last m)) :=
          (deriv_update_eq_fderiv_single
            ((hE_last_cd.differentiable (by norm_num)) (u t)) (Fin.last m)).symm
        have hext_upd_last : (fun s : ℝ ↦ E_last (Function.update (u t) (Fin.last m) s)) =
            fun s : ℝ ↦ E k_last (Function.update (extendByZero (u t)) k_last s) := by
          ext s
          dsimp [E_last]
          congr 1
          ext j
          by_cases hjk : j = k_last
          · subst hjk
            rw [extendByZero_lt (i := k_last) _ (Fin.last m).isLt]
            rw [show (⟨k_last.val, (Fin.last m).isLt⟩ : Fin (m + 1)) = Fin.last m from rfl]
            simp
          · by_cases hjm : j.val < m + 1
            · have hj_ne : (⟨j.val, hjm⟩ : Fin (m + 1)) ≠ Fin.last m := fun h ↦
                hjk (Fin.ext (congrArg (Fin.val (n := m + 1)) h))
              simp [hjk, extendByZero_lt _ hjm, hj_ne]
            · simp [hjk, extendByZero_ge _ (not_lt.mp hjm)]
        have hZ_ne : Z_traj t ≠ 0 := (hc_pos.trans (hZ_bounds k_last _).1).ne'
        have h_eval : u t (Fin.last m) = extendByZero (n := n) (u t) k_last := by
          rw [extendByZero_lt (i := k_last) (u t) (Fin.last m).isLt]
          rfl
        have h_eq_field : h_last t = -(Z_traj t)⁻¹ *
            deriv (fun s : ℝ ↦ E k_last (Function.update (extendByZero (u t)) k_last s))
              (extendByZero (n := n) (u t) k_last) := by
          simp only [h_last, seqGradPrefixField_apply, seqGradField_apply]
          rfl
        rw [hde, hext_upd_last, h_eval, h_eq_field]
        field_simp [hZ_ne]
      rw [hlast_part]
      dsimp only [g_deriv]
      ring
    have hg_bound : ∀ t : ℝ, 0 ≤ t →
        |g_deriv t| ≤ (m : ℝ) * (M_dE : ℝ) * ((K_m : ℝ) * C_prev) * Real.exp (-α_prev * t) := by
      intro t ht
      calc
        |g_deriv t| ≤ ∑ j : Fin m,
            |fderiv ℝ E_last (u t) (Pi.single j.castSucc 1) *
              seqGradPrefixField E Z (m + 1) hm (u t) j.castSucc| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin m, (M_dE : ℝ) * ((K_m : ℝ) * C_prev * Real.exp (-α_prev * t)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have h1 : |fderiv ℝ E_last (u t) (Pi.single j.castSucc 1)| ≤ (M_dE : ℝ) := by
            calc
              ‖fderiv ℝ E_last (u t) (Pi.single j.castSucc 1)‖
                  ≤ ‖fderiv ℝ E_last (u t)‖ *
                    ‖(Pi.single j.castSucc (1 : ℝ) : Fin (m + 1) → ℝ)‖ :=
                ContinuousLinearMap.le_opNorm _ _
              _ ≤ (M_dE : ℝ) * 1 := by
                refine mul_le_mul (hM_dE (u t)) ?_ (norm_nonneg _) (NNReal.coe_nonneg M_dE)
                have hsn : ‖(Pi.single j.castSucc (1 : ℝ) : Fin (m + 1) → ℝ)‖ ≤ 1 := by
                  rw [pi_norm_le_iff_of_nonneg zero_le_one]
                  intro i
                  by_cases hi : i = j.castSucc <;> simp [hi]
                exact hsn
              _ = (M_dE : ℝ) := mul_one _
          exact mul_le_mul h1 (h_deriv_exp j t ht) (abs_nonneg _) (NNReal.coe_nonneg M_dE)
        _ = (m : ℝ) * (M_dE : ℝ) * ((K_m : ℝ) * C_prev) * Real.exp (-α_prev * t) := by
          simp
          ring
    let K_g : ℝ := (m : ℝ) * (M_dE : ℝ) * ((K_m : ℝ) * C_prev)
    let B : ℝ := (2 * (M_E : ℝ) + K_g / α_prev) / c_low
    have h_int_bdd : ∀ T : ℝ, 0 ≤ T → ∫ t in (0 : ℝ)..T, (h_last t) ^ 2 ≤ B := by
      intro T hT
      have hu_cont : Continuous u :=
        (TauCeti.flowOfLipschitz (seqGradPrefixField E Z (m + 1) hm) hLip_mp).continuous
          continuous_id continuous_const
      have hZ_cont : Continuous Z_traj := by
        have heq : Z_traj = fun t ↦ Z k_last (extendByZeroCLM (m + 1) n (u t)) :=
          funext fun t ↦ by simp [Z_traj]
        rw [heq]
        exact (hZ_reg k_last).continuous.comp ((extendByZeroCLM (m + 1) n).continuous.comp hu_cont)
      have hE_cont_deriv : Continuous (fun t ↦ g_deriv t - Z_traj t * (h_last t) ^ 2) := by
        have hg_cont : Continuous g_deriv := by
          refine continuous_finsetSum _ fun j _ ↦ ?_
          have h1 : Continuous (fun t ↦ fderiv ℝ E_last (u t) (Pi.single j.castSucc 1)) :=
            ((hE_last_cd.continuous_fderiv (by norm_num)).comp hu_cont).clm_apply continuous_const
          have h2 : Continuous (fun t ↦ seqGradPrefixField E Z (m + 1) hm (u t) j.castSucc) :=
            (continuous_apply j.castSucc).comp (hLip_mp.continuous.comp hu_cont)
          exact h1.mul h2
        have hh_cont : Continuous h_last :=
          (continuous_apply (Fin.last m)).comp (hLip_mp.continuous.comp hu_cont)
        exact hg_cont.sub (hZ_cont.mul (hh_cont.pow 2))
      have h_ftc : ∫ t in (0 : ℝ)..T, (g_deriv t - Z_traj t * (h_last t) ^ 2) =
          E_last (u T) - E_last (u 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hE_chain t)
          (hE_cont_deriv.intervalIntegrable 0 T)
      have h_Zh_int : IntervalIntegrable (fun t ↦ Z_traj t * (h_last t) ^ 2) volume 0 T := by
        have hh_cont : Continuous h_last :=
          (continuous_apply (Fin.last m)).comp (hLip_mp.continuous.comp hu_cont)
        exact (hZ_cont.mul (hh_cont.pow 2)).intervalIntegrable 0 T
      have hg_int : IntervalIntegrable g_deriv volume 0 T := by
        have hg_cont : Continuous g_deriv := by
          refine continuous_finsetSum _ fun j _ ↦ ?_
          have h1 : Continuous (fun t ↦ fderiv ℝ E_last (u t) (Pi.single j.castSucc 1)) :=
            ((hE_last_cd.continuous_fderiv (by norm_num)).comp hu_cont).clm_apply continuous_const
          have h2 : Continuous (fun t ↦ seqGradPrefixField E Z (m + 1) hm (u t) j.castSucc) :=
            (continuous_apply j.castSucc).comp (hLip_mp.continuous.comp hu_cont)
          exact h1.mul h2
        exact hg_cont.intervalIntegrable 0 T
      have h_split : ∫ t in (0 : ℝ)..T, Z_traj t * (h_last t) ^ 2 =
          E_last (u 0) - E_last (u T) + ∫ t in (0 : ℝ)..T, g_deriv t := by
        have hsub := intervalIntegral.integral_sub hg_int h_Zh_int
        linarith
      have hc_int : ∫ t in (0 : ℝ)..T, c_low * (h_last t) ^ 2 ≤
          ∫ t in (0 : ℝ)..T, Z_traj t * (h_last t) ^ 2 := by
        refine intervalIntegral.integral_mono_on hT ?_ h_Zh_int fun t _ ↦ ?_
        · have hh_cont : Continuous h_last :=
            (continuous_apply (Fin.last m)).comp (hLip_mp.continuous.comp hu_cont)
          exact (continuous_const.mul (hh_cont.pow 2)).intervalIntegrable 0 T
        · exact mul_le_mul_of_nonneg_right (hZ_bounds k_last _).1.le (sq_nonneg _)
      have hE_diff_le : E_last (u 0) - E_last (u T) ≤ 2 * (M_E : ℝ) := by
        have h1 : |E_last (u 0)| ≤ (M_E : ℝ) := hM_E (u 0)
        have h2 : |E_last (u T)| ≤ (M_E : ℝ) := hM_E (u T)
        linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
      have hg_int_le : ∫ t in (0 : ℝ)..T, g_deriv t ≤ K_g / α_prev := by
        have h_exp_cont : Continuous (fun t : ℝ ↦ K_g * Real.exp (-α_prev * t)) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        have hexp_int : ∫ t in (0 : ℝ)..T, K_g * Real.exp (-α_prev * t) =
            (K_g / α_prev) * (1 - Real.exp (-α_prev * T)) := by
          have hderiv_exp : ∀ t : ℝ,
              HasDerivAt (fun s : ℝ ↦ -(K_g / α_prev) * Real.exp (-α_prev * s))
                (K_g * Real.exp (-α_prev * t)) t := fun t ↦ by
            have h1 := ((hasDerivAt_id t).const_mul (-α_prev)).exp
            simp only [id_eq] at h1
            refine (h1.const_mul (-(K_g / α_prev))).congr_deriv ?_
            field_simp [hα_prev.ne']
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_exp t)
            (h_exp_cont.intervalIntegrable 0 T)]
          simp only [mul_zero, Real.exp_zero, mul_one]
          ring
        have hmono_g : ∫ t in (0 : ℝ)..T, g_deriv t ≤
            ∫ t in (0 : ℝ)..T, K_g * Real.exp (-α_prev * t) := by
          refine intervalIntegral.integral_mono_on hT hg_int (h_exp_cont.intervalIntegrable 0 T)
            fun t ht ↦ ?_
          exact (le_abs_self _).trans (hg_bound t ht.1)
        have hexp_pos : 0 < Real.exp (-α_prev * T) := Real.exp_pos _
        have hK_g_nonneg : 0 ≤ K_g := by positivity
        nlinarith [div_nonneg hK_g_nonneg hα_prev.le]
      rw [intervalIntegral.integral_const_mul] at hc_int
      have hmul_le : c_low * ∫ t in (0 : ℝ)..T, (h_last t) ^ 2 ≤ 2 * (M_E : ℝ) + K_g / α_prev :=
        by linarith
      exact (le_div_iff₀' hc_pos).mpr hmul_le
    obtain ⟨M_f, hM_f⟩ := exists_nnnorm_le_of_continuous_periodic hF_cd.continuous hF_per
    have h_last_lip : ∀ t s : ℝ, |h_last t - h_last s| ≤
        max ((K_mp : ℝ) * (M_f : ℝ)) 1 * |t - s| := by
      intro t s
      have h1 : |h_last t - h_last s| ≤ (K_mp : ℝ) * ‖u t - u s‖ := by
        calc
          |h_last t - h_last s| ≤ ‖seqGradPrefixField E Z (m + 1) hm (u t) -
              seqGradPrefixField E Z (m + 1) hm (u s)‖ := by
            have hle := norm_le_pi_norm (seqGradPrefixField E Z (m + 1) hm (u t) -
              seqGradPrefixField E Z (m + 1) hm (u s)) (Fin.last m)
            simpa only [Pi.sub_apply, Real.norm_eq_abs] using hle
          _ = dist (seqGradPrefixField E Z (m + 1) hm (u t))
              (seqGradPrefixField E Z (m + 1) hm (u s)) := (dist_eq_norm _ _).symm
          _ ≤ (K_mp : ℝ) * dist (u t) (u s) := hLip_mp.dist_le_mul (u t) (u s)
          _ = (K_mp : ℝ) * ‖u t - u s‖ := by rw [dist_eq_norm]
      have h2 : ‖u t - u s‖ ≤ (M_f : ℝ) * |t - s| := by
        have hderiv_bdd : ∀ r : ℝ, ‖seqGradPrefixField E Z (m + 1) hm (u r)‖ ≤ (M_f : ℝ) :=
          fun r ↦ hM_f (u r)
        rcases le_total t s with hts | hst
        · have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
            (fun r _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hLip_mp u₀ r).differentiableAt)
            (fun r _ ↦ by
              rw [(TauCeti.hasDerivAt_flowOfLipschitz hLip_mp u₀ r).deriv]
              exact hderiv_bdd r)
            (convex_Icc t s) (left_mem_Icc.mpr hts) (right_mem_Icc.mpr hts)
          rw [norm_sub_rev, Real.norm_eq_abs, abs_sub_comm] at hmv
          exact hmv
        · have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
            (fun r _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hLip_mp u₀ r).differentiableAt)
            (fun r _ ↦ by
              rw [(TauCeti.hasDerivAt_flowOfLipschitz hLip_mp u₀ r).deriv]
              exact hderiv_bdd r)
            (convex_Icc s t) (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
          rw [Real.norm_eq_abs] at hmv
          exact hmv
      calc
        |h_last t - h_last s| ≤ (K_mp : ℝ) * ((M_f : ℝ) * |t - s|) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg K_mp))
        _ = ((K_mp : ℝ) * (M_f : ℝ)) * |t - s| := by ring
        _ ≤ max ((K_mp : ℝ) * (M_f : ℝ)) 1 * |t - s| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have hh_tend : Filter.Tendsto h_last Filter.atTop (𝓝 0) :=
      tendsto_zero_of_lipschitz_sq_integral_bdd
        (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) h_last_lip h_int_bdd
    let Ψ : (Fin m → ℝ) × ℝ → ℝ := fun ⟨v, ψ⟩ ↦
      seqGradPrefixField E Z (m + 1) hm (Fin.snoc v ψ) (Fin.last m)
    have hΨ_cont : Continuous Ψ :=
      (continuous_apply (Fin.last m)).comp (hF_cd.continuous.comp
        (continuous_pi fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa using continuous_snd
          · have hc : Continuous (fun a : (Fin m → ℝ) × ℝ ↦ a.1 j) :=
              (continuous_apply j).comp continuous_fst
            simpa only [Fin.snoc_castSucc] using hc))
    have hΨ_per : ∀ (v : Fin m → ℝ) (s : ℝ), Ψ (v, s + 2 * Real.pi) = Ψ (v, s) := by
      intro v s
      dsimp [Ψ]
      have hupd : Fin.snoc (α := fun _ ↦ ℝ) v (s + 2 * Real.pi) =
          Function.update (Fin.snoc (α := fun _ ↦ ℝ) v s) (Fin.last m)
            ((Fin.snoc (α := fun _ ↦ ℝ) v s) (Fin.last m) + 2 * Real.pi) := by
        ext i
        refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.castSucc_ne_last]) i
      rw [hupd, hF_per (Fin.last m)]
    have hΨ_isol : ∀ ψ : ℝ, Ψ (q_star, ψ) = 0 →
        ∃ δ > 0, ∀ ψ' : ℝ, |ψ' - ψ| < δ → Ψ (q_star, ψ') = 0 → ψ' = ψ := by
      intro ψ hψ0
      let φ_q : Fin n → ℝ := extendByZero (n := n) (Fin.snoc q_star (0 : ℝ))
      have h_eq_d : ∀ r : ℝ, Ψ (q_star, r) = 0 ↔
          deriv (fun s : ℝ ↦ E k_last (Function.update φ_q k_last s)) r = 0 := by
        intro r
        have hext_r : extendByZero (n := n) (Fin.snoc q_star r) =
            Function.update φ_q k_last r := by
          ext j
          by_cases hjk : j = k_last
          · subst hjk
            simp only [Function.update_self, k_last]
            rw [extendByZero_lt _ (by omega : m < m + 1)]
            change Fin.snoc (α := fun _ ↦ ℝ) q_star r (Fin.last m) = r
            simp
          · by_cases hjm : j.val < m + 1
            · have hjm' : j.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hjm)
                (fun h ↦ hjk (Fin.ext h))
              rw [extendByZero_lt _ hjm, Function.update_of_ne hjk]
              dsimp [φ_q]
              rw [extendByZero_lt _ hjm]
              change Fin.snoc (α := fun _ ↦ ℝ) q_star r (Fin.castSucc ⟨j.val, hjm'⟩) =
                Fin.snoc (α := fun _ ↦ ℝ) q_star 0 (Fin.castSucc ⟨j.val, hjm'⟩)
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            · simp [φ_q, hjk, extendByZero_ge _ (not_lt.mp hjm)]
        have hZ_ne : -(Z k_last (extendByZero (Fin.snoc q_star r)))⁻¹ ≠ 0 :=
          neg_ne_zero.mpr (inv_ne_zero (hc_pos.trans (hZ_bounds k_last _).1).ne')
        have hline_r : (fun s : ℝ ↦ E k_last (Function.update
            (extendByZero (n := n) (Fin.snoc q_star r)) k_last s)) =
            fun s : ℝ ↦ E k_last (Function.update φ_q k_last s) := by
          ext s
          rw [hext_r, Function.update_idem]
        have h_at : extendByZero (n := n) (Fin.snoc q_star r) k_last = r := by
          rw [hext_r, Function.update_self]
        dsimp [Ψ]
        simp only [seqGradPrefixField_apply, seqGradField_apply]
        change -(Z k_last (extendByZero (Fin.snoc q_star r)))⁻¹ *
            deriv (fun s : ℝ ↦ E k_last (Function.update
              (extendByZero (n := n) (Fin.snoc q_star r)) k_last s))
              (extendByZero (n := n) (Fin.snoc q_star r) k_last) = 0 ↔ _
        rw [hline_r, h_at, mul_eq_zero]
        exact ⟨fun h ↦ h.resolve_left hZ_ne, fun h ↦ Or.inr h⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := h_isol k_last φ_q ψ ((h_eq_d ψ).mp hψ0)
      exact ⟨δ, hδ_pos, fun ψ' hlt hψ'0 ↦ hδ ψ' hlt ((h_eq_d ψ').mp hψ'0)⟩
    have hv_tend : Filter.Tendsto (fun t : ℝ ↦ Fin.init (u t)) Filter.atTop (𝓝 q_star) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hu_init_exp t ht⟩) ?_
      have h0 : Filter.Tendsto (fun t : ℝ ↦ C_prev * Real.exp (-α_prev * t))
          Filter.atTop (𝓝 (C_prev * 0)) :=
        tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_prev)))
      simpa only [mul_zero] using h0
    have hy_cont : Continuous (fun t : ℝ ↦ u t (Fin.last m)) :=
      (continuous_apply (Fin.last m)).comp
        (Φ_mp.continuous continuous_id continuous_const)
    have hΨ_traj_eq : (fun t : ℝ ↦ Ψ (Fin.init (u t), u t (Fin.last m))) = h_last := by
      ext t
      dsimp [Ψ, h_last]
      rw [Fin.snoc_init_self]
    obtain ⟨y_star, hy_star0, hy_tend⟩ := tendsto_last_coord_of_deriv_tendsto_zero
      hΨ_cont hΨ_per hΨ_isol hy_cont hv_tend (hΨ_traj_eq ▸ hh_tend)
    let p : Fin (m + 1) → ℝ := Fin.snoc q_star y_star
    have hu_tend_p : Filter.Tendsto u Filter.atTop (𝓝 p) := by
      rw [tendsto_pi_nhds]
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [p] using hy_tend
      · simpa [p, Fin.init] using (tendsto_pi_nhds.mp hv_tend) j
    have hp0 : seqGradPrefixField E Z (m + 1) hm p = 0 := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact hy_star0
      · have heq := causal_seqGradPrefixField hE_causal hZ_causal (m + 1) hm j.castSucc
          p (Fin.snoc q_star 0) fun r hr ↦ by
            have hr_lt : r.val < m := lt_of_le_of_lt hr j.isLt
            have hr_eq : r = (⟨r.val, hr_lt⟩ : Fin m).castSucc := Fin.ext rfl
            dsimp [p]
            rw [hr_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
        have h_as_init : seqGradPrefixField E Z (m + 1) hm (Fin.snoc q_star 0) j.castSucc =
            seqGradPrefixField E Z m hm_le q_star j := by
          simp only [seqGradPrefixField_apply, seqGradField_apply]
          let j1 : Fin n := ⟨j.val, j.isLt.trans_le hm_le⟩
          let j2 : Fin n := ⟨(j.castSucc).val, (j.castSucc).isLt.trans_le hm⟩
          have hj12 : j1 = j2 := Fin.ext rfl
          have hpref : ∀ r : Fin n, r ≤ j1 →
              extendByZero (n := n) (Fin.snoc q_star (0 : ℝ)) r =
                extendByZero (n := n) q_star r := by
            intro r hr
            have hr_m : r.val < m := lt_of_le_of_lt hr j.isLt
            have hr_m1 : r.val < m + 1 := hr_m.trans (Nat.lt_succ_self m)
            rw [extendByZero_lt _ hr_m1, extendByZero_lt _ hr_m]
            change Fin.snoc (α := fun _ ↦ ℝ) q_star 0 (Fin.castSucc ⟨r.val, hr_m⟩) =
              q_star ⟨r.val, hr_m⟩
            rw [Fin.snoc_castSucc]
          have hZ_eq := hZ_causal j1 _ _ hpref
          have hE_eq : (fun s : ℝ ↦
              E j1 (Function.update (extendByZero (Fin.snoc q_star (0 : ℝ))) j1 s)) =
              fun s : ℝ ↦ E j1 (Function.update (extendByZero q_star) j1 s) := by
            ext s; apply hE_causal j1; intro r hr
            by_cases hrj : r = j1
            · subst hrj; simp
            · simp only [Function.update_of_ne hrj]; exact hpref r hr
          have hv_eq := hpref j1 le_rfl
          change -(Z j2 (extendByZero (Fin.snoc q_star 0)))⁻¹ *
              deriv (fun s : ℝ ↦
                E j2 (Function.update (extendByZero (Fin.snoc q_star 0)) j2 s))
                (extendByZero (n := n) (Fin.snoc q_star 0) j2) =
            -(Z j1 (extendByZero q_star))⁻¹ *
              deriv (fun s : ℝ ↦ E j1 (Function.update (extendByZero q_star) j1 s))
                (extendByZero (n := n) q_star j1)
          rw [← hj12, hZ_eq, hE_eq, hv_eq]
        exact (heq.trans h_as_init).trans (congr_fun hq_crit j)
    have hp_stab : IsStronglyStableCritPt (seqGradPrefixField E Z (m + 1) hm) p := by
      rcases h_dich (m + 1) hm p hp0 with hst | hunst
      · exact hst
      · exact False.elim (hu₀_not_unstab p hunst hu_tend_p)
    obtain ⟨C_fin, hC_fin, α_fin, hα_fin, hexp_fin⟩ :=
      exponential_convergence_of_tendsto_stronglyStable hF_cd hLip_mp hp_stab hu_tend_p
    refine ⟨p, hp_stab, C_fin, hC_fin, α_fin, hα_fin, fun t ht K_alt hLip_alt ↦ ?_⟩
    rw [TauCeti.flowOfLipschitz_congr hLip_alt hLip_mp]
    exact hexp_fin t ht

end ConvergenceInduction

end Papers.arxiv_2411_04990
